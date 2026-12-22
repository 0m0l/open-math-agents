import OMAStatements.S_mo_52552
import Mathlib

namespace MO52552

noncomputable section
open AddEquiv renaming apply_symm_apply->lc,ofBijective->ld,symm_apply_apply->lf,coe_toAddMonoidHom->lg
open AddHom renaming coe_mk->lh
open AddMonoidHom renaming ext->li,toMultiplicative->lj,id->lk,ker->ll,comp_apply->ln,range->lq,mem_range->lr,mem_ker->ls,coe_mk->lu
open AddSubgroup renaming mem_zmultiples->lv,zmultiples->lw,index_eq_card->lx,card_mul_index->ly,zero_mem->lz,mem_sup->lA,mem_bot->lB
open Additive renaming ofMul->lC
open Algebra renaming smul_def->lD
open Classical renaming propDecidable->lE
open DFunLike renaming congr_fun->lF
open DirectSum renaming of->lG,of_eq_same->lH,of_eq_of_ne->lI,add_apply->lJ,zero_apply->lK,toAddMonoid_of->lL,toAddMonoid->lM
open Equiv renaming sum_comp->lN,mulLeft->lO,mulRight->lP,addRight->lQ
open Fin renaming contractNth->lR,elim0->lS,cons->lT,ext->lU,val_zero->lV,sum_univ_two->lW,eq_zero->lX,val_one->lY,val_succ->lZ,last->m3,val_castSucc->m4,sum_univ_one->m5,cases->m6,val_last->m7,sum_univ_castSucc->m8,val->m9,sum_univ_succ->ma,cons_succ->mb,sum_univ_add->mc,val_two->md,sum_univ_three->me,sum_univ_eq_sum_range->mf,succ_castSucc->mg,isValue->mh
open Finite renaming of_equiv->mi,of_injective->mj,of_surjective->ml,of_subsingleton->mm
open Finset renaming sum_congr->mn,sum_insert->mo,mem_univ->mq,sum_eq_single->mr,sum_add_distrib->mu,induction_on->mw,Icc->mx,range->my,sum_eq_zero->mz,univ->mA,mul_sum->mC,smul_sum->mD,mem_Icc->mE,sum_apply->mG,sum_comm->mH,card_univ->mI,sum_const->mJ,sum_smul->mK,prod_eq_one->mL,sum_range_succ->mM,le_sup->mN,prod_mul_distrib->mO,prod_insert->mP,sum_range_one->mQ,sum_neg_distrib->mR,sum_mul->mS,prod_inv_distrib->mT,prod_eq_single->mU,mem_insert_self->mV,mem_insert_of_mem->mW,mem_insert->mX,sum_sub_distrib->mY,sum_empty->mZ,prod_congr->n0,notMem_empty->n1,mem_filter->n2,card_insert_le->n3
open Finsupp renaming single->C,induction_linear->n5,smul_single->n6,linearCombination_single->n7,linearCombination->n8,finsetSum_apply->n9,single_apply->na,mapDomain_single->nb,lmapDomain->nc,coe_smul->nd,smul_apply->nf,single_eq_same->ng,mapDomain_zero->nh,mapDomain->ni,lmapDomain_apply->nj
open Fintype renaming card->nk,ofFinite->nl,card_units->nm,card_fin->nn,card_fun->no,card_pi->np,card_le_of_injective->nq,bijective_iff_injective_and_card->nr,sum_prod_type->ns,card_prod->nt
open Function renaming Surjective->nu,Injective->nv,Bijective->nw,update->nx,update_of_ne->ny,update_self->nz,update_comm->nA,surjective_id->nB,injective_id->nC
open GaloisField renaming card->nD
open Int renaming toNat_of_nonneg->nE,emod_nonneg->nF,emod_lt_of_pos->nG,castAddHom->nH,mul_ediv_add_emod->nI,natAbs_eq->nJ,emod_add_mul_ediv->nK,dvd_of_emod_eq_zero->nL
open LinearEquiv renaming ofBijective->nM
open LinearMap renaming smul_apply->nN,range->nO,add_apply->nP,sum_apply->nQ,zero_apply->nR,comp_apply->nS,sub_apply->nT,id->nU,coe_mk->nV
open Matrix renaming det_fin_two->nW,mul_apply->nX,SpecialLinearGroup->nY,of->nZ,one_apply->o0,of_apply->o1,mulVec->o2,cons_val_zero->o3,cons_val_one->o4,cons_val_fin_one->o5,cons_val'->o6
open Module renaming finrank->o7,Basis->o8,finBasis->o9,card_eq_pow_finrank->oa
open MonoidHom renaming fst->ob,id->oc,prodMap->od,snd->oe,inr->og,ext->oh
open MulEquiv renaming ext->oi
open Multiplicative renaming ofAdd->oj,toAdd->ok
open Nat renaming card->ol,card_eq_fintype_card->om,card_congr->oo,sub_add_cancel->oq,gcdA->os,card_pos->ot,Coprime->ou,gcdB->ov,le_of_lt_succ->ow,cast_smul_eq_nsmul->ox,mod_eq_of_lt->oy,cast_one->oz,pos_of_ne_zero->oA,one_le_pow->oB,pow_le_pow_right->oC,gcd->oD,cast_pow->oE,le_of_dvd->oF,exists_eq_succ_of_ne_zero->oG,cast_mul->oH,find_spec->oI,div_add_mod->oJ,cast_add->oK,find_min->oL,find->oM,mod_lt->oN,gcd_eq_gcd_ab->oO,gcd_dvd_right->oP,gcd_dvd_left->oQ,card_unique->oR,sub_sub_self->oS,strong_induction_on->oT,mul_dvd_mul_iff_left->oU,eq_one_of_dvd_one->oV,dvd_sub->oW,add_mod->oX,mul_le_mul_left->oY,mod_self->oZ,mod_mod->p0,le_succ->p3,dvd_gcd->p4,cast_zero->p5,prime_dvd_prime_iff_eq->p6,pow_right_injective->p7,pow_lt_pow_right->p8,mul_pos->p9,even_add_one->pa,card_prod->pb,zero_mod->pc,zero_lt_two->pd,zero_lt_one->pe,rec->pf,pow_dvd_pow->pg,one_lt_two->ph,not_lt_zero->pj,mul_mod_right->pk,mul_le_mul->pl,lt_of_mul_lt_mul_left->pm,le_of_mul_le_mul_right->pn,coprime_primes->po,coprime_comm->pp,card_le_card_of_surjective->pq,add_sub_cancel'->pr,add_mod_right->ps,add_mod_mod->pt,ModEq->pu
open Pi renaming single->pw,smul_apply->px,add_apply->py,single_eq_of_ne->pA,mul_apply->pB,single_apply->pC,finite->pD,single_smul->pE,single_eq_same->pF,single_add->pG,mulSingle->pH
open Prod renaming ext->pI,fst->pJ,snd->pL,ext_iff->pM,snd_mul->pN
open QuotientAddGroup renaming mk'->pO,eq_zero_iff->pP,mk'_surjective->pQ,mk'_apply->pR,mk->pS,lift->pT,induction_on->pU,quotientKerEquivOfSurjective->pW,eq->pX
open QuotientGroup renaming quotientKerEquivOfSurjective->pY,fintype->pZ
open RingHom renaming id_apply->q0
open Subgroup renaming card_eq_card_quotient_mul_card_subgroup->q1
open Submodule renaming projectionOnto_apply_left->q2,mkQ->q3,projectionOnto_apply_right->q4,projectionOnto->q5,exists_isCompl->q6,mkQ_surjective->q7
open Subsingleton renaming elim->q8
open Subtype renaming ext->U,val->qa,val_injective->qb,finite->qd,ext_iff->qe
open Units renaming val_pow_eq_pow_val->qg,val_one->qh,val_mul->qi,ext->qj,mul_inv->qk,mk0->ql
open ZMod renaming natCast_zmod_val->qm,natCast_eq_zero_iff->qn,natCast_self->qo,val_natCast_of_lt->qp,card->qq,castHom->qr,val_add->qs,val_one->qt,val_eq_zero->qu,val_zero->qv,val_natCast->qw,pow_card->qx,val->qy
open _root_ renaming Nat->T,Int->I,Multiplicative->B,Subsingleton->qC,AddCommGroup->qD,CommRing->qF,Submodule->qG,Subgroup->qH,AddSubgroup->qI,DirectSum->qJ,Fintype->qK,Finite->qL,Finset->qM,ZMod->W,Group->J,AddCommMonoid->qP,Field->qQ,Module->qR,NeZero->qS,Fact->qT,Fin->O,Matrix->qW,GaloisField->qX,DecidableEq->qY,congrArg->qZ,congrFun->r0,inferInstance->r4,algebraMap->r5,nsmulAddMonoidHom->r6,map_add->r7,map_zero->r8,map_mul->r9,map_one->ra,map_sub->rb,map_neg->rc,map_sum->rd,map_smul->rf,map_nsmul->rg,map_zsmul->rh,zero_add->ri,add_zero->rj,sub_self->rk,sub_zero->rl,neg_zero->rm,zero_smul->rn,smul_zero->ro,smul_add->rp,one_smul->rq,mul_smul->rr,one_nsmul->rs,add_nsmul->rt,mul_nsmul'->ru,succ_nsmul->rv,add_assoc->rx,mul_assoc->ry,mul_comm->rz,add_comm->rA,inv_one->rB,inv_inv->rC,pow_zero->rD,pow_one->rE,pow_succ->rF,pow_succ'->rG,pow_add->rH,le_rfl->rI,sub_eq_zero->rJ,mul_one->rK,one_mul->rL,mul_zero->rM,zero_mul->rN,neg_smul->rO,neg_zsmul->rP,one_zsmul->rQ,add_neg_cancel->rR,sub_eq_add_neg->rS,smul_eq_mul->rT,dif_pos->rU,dif_neg->rV,if_pos->rW,if_neg->rX,lt_irrefl->rY,absurd->rZ,mul_inv_cancel->s2,inv_mul_cancel->s3,mul_inv_cancel_left->s4,dvd_refl->s5,mul_pow->s6,smul_smul->s7,add_zsmul->s8,mul_zsmul->s9,neg_neg->sb,add_sub_cancel_right->sd,pow_mul->se,neg_add_cancel->sf,nsmul_eq_mul->sg,pow_ne_zero->sh,natCast_zsmul->sk,mul_add->sl,add_mul->sn,add_smul->sp,dvd_pow_self->sr,zpow_natCast->ss,one_lt_pow₀->st
lemma su{α}{x y:Multiplicative α}(h:x.toAdd=y.toAdd):x=y:=Multiplicative.toAdd.injective h
abbrev sv(p:T):=qT p.Prime
open CategoryTheory
structure dp where
 obj:T->Type
 addCommGroup:∀n,qD (obj n)
 d:∀n,obj n →+ obj (n+1)
 c3:∀n x,d (n+1) (d n x)=0
instance jP(K:dp)(n:T):qD (K.obj n):=K.addCommGroup n
def dW(K:dp)(n:T):qI (K.obj n):=(K.d n).ker
def jr(K:dp)(n:T):K.obj n →+ dW K (n+1) where
 toFun x:=⟨K.d n x,K.c3 n x⟩
 map_zero':=U (K.d n).map_zero
 map_add' x y:=U ((K.d n).map_add x y)
def eR(K:dp):∀n,qI (dW K n)
 | 0=>⊥
 | n+1=>(jr K n).range
def iC(K:dp)(n:T):Type:=dW K n⧸eR K n
instance kA(K:dp)(n:T):qD (iC K n):=QuotientAddGroup.Quotient.addCommGroup (eR K n)
def bw{K:dp}{n:T}:dW K n →+ iC K n:=pO (eR K n)
lemma aN{K:dp}{n:T}:nu (@bw K n):=pQ (eR K n)
lemma aj{K:dp}(z:dW K 0):bw z=0↔z.1=0:=by{change pO (eR K 0) z=0↔z.1=0;rw[pR,pP];change z∈(⊥ : qI (dW K 0))↔z.1=0;rw[lB,qe];rfl}
lemma ai{K:dp}{n:T}(z:dW K (n+1)):bw z=0↔∃b:K.obj n,K.d n b=z.1:=by{change pO (eR K (n+1)) z=0↔_;rw[pR,pP];simp[eR,jr,qe]}
def b6(K:dp):iC K 0 ≃+ dW K 0:=AddEquiv.symm
 {toFun:=bw,invFun:=pT (eR K 0) (lk _) (by{intro x hx;simp[eR] at hx;exact hx}),left_inv:=fun _=>rfl,right_inv:=fun x=>by{obtain⟨z,rfl⟩:=aN x;rfl},map_add':=fun _ _=>r7 bw _ _}
structure dy(K K2:dp) where
 f:∀n,K.obj n →+ K2.obj n
 comm:∀n x,K2.d n (f n x)=f (n+1) (K.d n x)
def dy.id(K:dp):dy K K where
 f _:=lk _
 comm _ _:=rfl
def dy.comp{K o M:dp}(ψ:dy o M)(φ:dy K o):dy K M where
 f n:=(ψ.f n).comp (φ.f n)
 comm n x:=by simp[ψ.comm,φ.comm]
def dW.map{K o:dp}(φ:dy K o)(n:T):dW K n →+ dW o n where
 toFun z:=⟨φ.f n z.1,by
  change o.d n (φ.f n z.1)=0
  rw[φ.comm,z.2,(φ.f (n+1)).map_zero]⟩
 map_zero':=U (φ.f n).map_zero
 map_add' x y:=U ((φ.f n).map_add x.1 y.1)
def bv{K o:dp}(φ:dy K o)(n:T):iC K n →+ iC o n:=pT (eR K n) (bw.comp (dW.map φ n)) (by{intro z hz;cases n with|zero=>{simp[eR] at hz;subst hz;simp}|succ m=>{simp only[eR,lr] at hz;obtain⟨b,rfl⟩:=hz;change bw (dW.map φ (m+1) (jr K m b))=0;rw[ai];exact⟨φ.f m b,φ.comm m b⟩}})
@[simp]
lemma bo{K o:dp}(φ:dy K o)(n:T)(z:dW K n):bv φ n (bw z)=bw (dW.map φ n z):=rfl
lemma br(K:dp)(n:T):bv (dy.id K) n=lk (iC K n):=by{ext x;obtain⟨z,rfl⟩:=aN x;rfl}
lemma bh{K o M:dp}(ψ:dy o M)(φ:dy K o)(n:T):bv (ψ.comp φ) n=(bv ψ n).comp (bv φ n):=by{ext x;obtain⟨z,rfl⟩:=aN x;rfl}
structure iH{K K2:dp}(φ ψ:dy K K2) where
 h:∀n,K.obj (n+1) →+ K2.obj n
 h₀:∀x,φ.f 0 x-ψ.f 0 x=h 0 (K.d 0 x)
 cU:∀n x,φ.f (n+1) x-ψ.f (n+1) x=K2.d n (h n x)+h (n+1) (K.d (n+1) x)
lemma ao{K o:dp}{φ ψ:dy K o}(S:iH φ ψ)(n:T):bv φ n=bv ψ n:=by{ext x;obtain⟨z,rfl⟩:=aN x;rw[bo,bo,<-rJ,<-rb];cases n with|zero=>{rw[aj];change φ.f 0 z.1-ψ.f 0 z.1=0;rw[S.h₀,z.2,(S.h 0).map_zero]}|succ m=>{rw[ai];refine⟨S.h m z.1,?_⟩;change o.d m (S.h m z.1)=φ.f (m+1) z.1-ψ.f (m+1) z.1;rw[S.cU,z.2,(S.h (m+1)).map_zero,rj]}}
structure dL(A A2 A3:dp) where
 i:dy A A2
 p:dy A2 A3
 i_inj:∀n,nv (i.f n)
 p_surj:∀n,nu (p.f n)
 exact:∀n x,p.f n x=0↔∃a,i.f n a=x
lemma dL.cI{A an o:dp}(S:dL A an o)(n:T)(a:A.obj n):S.p.f n (S.i.f n a)=0:=(S.exact n (S.i.f n a)).2 ⟨a,rfl⟩
lemma dL.bI{A o an:dp}(S:dL A o an)(n:T)(z:dW an n):∃(b:o.obj n) (a:dW A (n+1)),S.p.f n b=z.1/\S.i.f (n+1) a.1=o.d n b:=by{obtain⟨b,hb⟩:=S.p_surj n z.1;have b0:S.p.f (n+1) (o.d n b)=0:=by{rw[<-S.p.comm,hb,z.2]};obtain⟨a,ha⟩:=(S.exact (n+1) (o.d n b)).1 b0;have b1:A.d (n+1) a=0:=by{apply S.i_inj (n+2);rw[<-S.i.comm,ha,o.c3,(S.i.f (n+2)).map_zero]};exact⟨b,⟨a,b1⟩,hb,ha⟩}
def dL.bO{A an o:dp}(S:dL A an o)(n:T):iC o n →+ iC A (n+1):=by
 let g:dW o n->iC A (n+1):=fun z=>bw (S.bI n z).choose_spec.choose;have b0:∀z (b:an.obj n) (a:dW A (n+1)),S.p.f n b=z.1->S.i.f (n+1) a.1=an.d n b->g z=bw a:=by{intro z b a hb ha;set b1:=(S.bI n z).choose;set e0:=(S.bI n z).choose_spec.choose;have c2:=(S.bI n z).choose_spec.choose_spec;rw[<-rJ,<-rb,ai];have cr:S.p.f n (b1-b)=0:=by{rw[rb,c2.1,hb,rk]};obtain⟨u,hu⟩:=(S.exact n (b1-b)).1 cr;refine⟨u,?_⟩;apply S.i_inj (n+1);change S.i.f (n+1) (A.d n u)=S.i.f (n+1) (e0.1-a.1);rw[<-S.i.comm,hu,rb,rb,c2.2,ha]};let cu:dW o n →+ iC A (n+1):={toFun:=g,map_zero':=b0 0 0 0 (S.p.f n).map_zero (by simp),map_add':=fun c1 c0=>by{obtain⟨cw,cy,cb,cf⟩:=S.bI n c1;obtain⟨cv,cx,ca,cc⟩:=S.bI n c0;rw[b0 c1 cw cy cb cf,b0 c0 cv cx ca cc,<-r7];exact b0 (c1+c0) (cw+cv) (cy+cx) (by simp[cb,ca]) (by simp[cf,cc])}}
 refine pT (eR o n) cu ?_
 intro z hz;cases n with|zero=>{simp[eR] at hz;subst hz;exact cu.map_zero}|succ m=>{simp only[eR,lr] at hz;obtain⟨c,rfl⟩:=hz;obtain⟨b1,cz⟩:=S.p_surj m c;exact b0 (jr o m c) (an.d m b1) 0 (by rw[<-S.p.comm,cz];rfl) (by simp[an.c3])}
lemma dL.bX{A o an:dp}(S:dL A o an){n:T}{z:dW an n}{b:o.obj n}{a:dW A (n+1)}(hb:S.p.f n b=z.1)(ha:S.i.f (n+1) a.1=o.d n b):S.bO n (bw z)=bw a:=by{change bw (S.bI n z).choose_spec.choose=_;set c0:=(S.bI n z).choose;set c1:=(S.bI n z).choose_spec.choose;have b0:=(S.bI n z).choose_spec.choose_spec;rw[<-rJ,<-rb,ai];have b1:S.p.f n (c0-b)=0:=by{rw[rb,b0.1,hb,rk]};obtain⟨u,hu⟩:=(S.exact n (c0-b)).1 b1;refine⟨u,?_⟩;apply S.i_inj (n+1);change S.i.f (n+1) (A.d n u)=S.i.f (n+1) (c1.1-a.1);rw[<-S.i.comm,hu,rb,rb,b0.2,ha]}
lemma dL.bU{A an o:dp}(S:dL A an o):nv (bv S.i 0):=by{rw[injective_iff_map_eq_zero];intro x hx;obtain⟨z,rfl⟩:=aN x;rw[bo,aj] at hx;rw[aj];exact S.i_inj 0 (hx.trans (S.i.f 0).map_zero.symm)}
lemma dL.ck{A o an:dp}(S:dL A o an)(n:T)(x:iC o n):bv S.p n x=0↔∃y:iC A n,bv S.i n y=x:=by{obtain⟨z,rfl⟩:=aN x;constructor;{intro hx;rw[bo] at hx;cases n with|zero=>{rw[aj] at hx;obtain⟨a,ha⟩:=(S.exact 0 z.1).1 hx;have b0:A.d 0 a=0:=S.i_inj 1 (by rw[<-S.i.comm,ha,z.2,r8]);refine⟨bw ⟨a,b0⟩,?_⟩;rw[bo];exact qZ bw (U ha)}|succ m=>{rw[ai] at hx;obtain⟨c,hc⟩:=hx;obtain⟨b,hb⟩:=S.p_surj m c;have c0:an.d m c=S.p.f (m+1) z.1:=hc;have b1:S.p.f (m+1) (z.1-o.d m b)=0:=by{rw[rb,<-S.p.comm,hb,c0,rk]};obtain⟨a,ha⟩:=(S.exact (m+1) (z.1-o.d m b)).1 b1;have b0:A.d (m+1) a=0:=by{apply S.i_inj (m+2);rw[<-S.i.comm,ha,rb,z.2,o.c3,rk,r8]};refine⟨bw ⟨a,b0⟩,?_⟩;rw[bo,<-rJ,<-rb,ai];refine⟨-b,?_⟩;change o.d m (-b)=S.i.f (m+1) a-z.1;rw[rc,ha];abel}};{rintro⟨y,hy⟩;rw[<-hy];obtain⟨a,rfl⟩:=aN y;rw[bo,bo];have h0:dW.map S.p n (dW.map S.i n a)=0:=U (S.cI n a.1);rw[h0,r8]}}
lemma dL.cj{A o an:dp}(S:dL A o an)(n:T)(x:iC an n):S.bO n x=0↔∃y:iC o n,bv S.p n y=x:=by{obtain⟨z,rfl⟩:=aN x;obtain⟨b,a,hb,ha⟩:=S.bI n z;rw[S.bX hb ha];constructor;{intro h0;rw[ai] at h0;obtain⟨u,hu⟩:=h0;have b0:o.d n (b-S.i.f n u)=0:=by{rw[rb,S.i.comm,hu,ha,rk]};refine⟨bw ⟨b-S.i.f n u,b0⟩,?_⟩;rw[bo];apply qZ bw;apply U;change S.p.f n (b-S.i.f n u)=z.1;rw[rb,hb,S.cI,rl]};{rintro⟨y,hy⟩;obtain⟨b',rfl⟩:=aN y;rw[bo] at hy;rw[<-S.bX hb ha,<-hy];exact S.bX (b:=b'.1) (a:=0) rfl (by{change S.i.f (n+1) 0=_;rw[r8,b'.2]})}}
lemma dL.c7{A an o:dp}(S:dL A an o)(n:T)(x:iC A (n+1)):bv S.i (n+1) x=0↔∃y:iC o n,S.bO n y=x:=by{obtain⟨a,rfl⟩:=aN x;constructor;{intro hx;rw[bo,ai] at hx;obtain⟨b,hb⟩:=hx;have b0:an.d n b=S.i.f (n+1) a.1:=hb;have c0:o.d n (S.p.f n b)=0:=by{rw[S.p.comm,b0,S.cI]};refine⟨bw ⟨S.p.f n b,c0⟩,?_⟩;exact S.bX rfl b0.symm};{rintro⟨y,hy⟩;rw[<-hy];obtain⟨z,rfl⟩:=aN y;obtain⟨b,a',hb,b1⟩:=S.bI n z;rw[S.bX hb b1,bo,ai];exact⟨b,b1.symm⟩}}
lemma dL.bR{A an o A' B' C':dp}(S:dL A an o)(S':dL A' B' C')(fA:dy A A')(fB:dy an B')(fC:dy o C')(h1:∀n x,fB.f n (S.i.f n x)=S'.i.f n (fA.f n x))(h2:∀n x,fC.f n (S.p.f n x)=S'.p.f n (fB.f n x))(n:T)(x:iC o n):bv fA (n+1) (S.bO n x)=S'.bO n (bv fC n x):=by{obtain⟨z,rfl⟩:=aN x;obtain⟨b,a,hb,ha⟩:=S.bI n z;rw[S.bX hb ha,bo,bo];symm;apply S'.bX (b:=fB.f n b) (a:=dW.map fA (n+1) a);{rw[<-h2,hb];rfl};{change S'.i.f (n+1) (fA.f (n+1) a.1)=B'.d n (fB.f n b);rw[<-h1,ha,fB.comm]}}
def dL.cm{A o an:dp}(S:dL A o an)(n:T)(b1:qC (iC o n))(b0:qC (iC o (n+1))):iC an n ≃+ iC A (n+1):=ld (S.bO n)
 ⟨by
  rw[injective_iff_map_eq_zero];intro x hx;obtain⟨y,rfl⟩:=(S.cj n x).1 hx
  rw[q8 y 0,r8],
  by
  intro x
  exact(S.c7 n x).1 (q8 _ _)⟩
lemma fK{X Y Z:Type}[qD X][qD Y][qD Z](f:X →+ Y)(g:Y →+ Z)(ca:∀y,g y=0↔∃x,f x=y)[qL X][qL Z]:qL Y/\ol Y<=ol X*ol Z:=by{have o:g.ker=f.range:=by{ext y;exact ca y};have an:qL g.ker:=by{rw[o];exact ml f.rangeRestrict f.rangeRestrict_surjective};have c1:qL g.range:=qd;have b0:(Y⧸g.ker) ≃+ g.range:=QuotientAddGroup.quotientKerEquivRange g;have S:qL (Y⧸g.ker):=mi g.range b0.symm.toEquiv;have b1:ol Y=ol g.ker*ol (Y⧸g.ker):=by{have h1:=ly g.ker;rw[lx] at h1;linarith};have c0:qL Y:=by{have c2:0 < ol Y:=by{rw[b1];exact p9 (@ot _ ⟨0⟩ an) (@ot _ ⟨0⟩ S)};exact Nat.finite_of_card_ne_zero c2.ne'};refine⟨c0,?_⟩;rw[b1];have h1:ol g.ker<=ol X:=by{rw[o];exact pq f.rangeRestrict f.rangeRestrict_surjective};have h2:ol (Y⧸g.ker)<=ol Z:=by{rw[oo b0.toEquiv];exact Nat.card_le_card_of_injective qa qb};exact pl h1 h2}
lemma fj{X Y Z:Type}[qD X][qD Y][qD Z](f:X →+ Y)(g:Y →+ Z)(hf:nv f)(hg:nu g)(b1:∀y,g y=0↔∃x,f x=y)[qL X][qL Z]:qL Y/\ol Y=ol X*ol Z:=by{have b0:qL Y:=(fK f g b1).1;have o:g.ker=f.range:=by{ext y;exact b1 y};have S:nw f.rangeRestrict:=⟨fun a b h=>hf (qZ qa h),f.rangeRestrict_surjective⟩;let e1:X ≃+ g.ker:=(ld f.rangeRestrict S).trans (AddEquiv.addSubgroupCongr o.symm);let e2:(Y⧸g.ker) ≃+ Z:=pW g hg;have an:ol Y=ol g.ker*ol (Y⧸g.ker):=by{have h1:=ly g.ker;rw[lx] at h1;linarith};refine⟨b0,?_⟩;rw[an,oo e1.symm.toEquiv,oo e2.toEquiv]}
lemma gp{A S o:Type}[qD A][qD S][qD o](f:A →+ S)(g:S →+ o)(hf:nv f)(hg:nu g)(an:∀b,g b=0↔∃a,f a=b)[qL S]:qL A/\qL o/\ol S=ol A*ol o:=by{have hA:qL A:=mj f hf;have hC:qL o:=ml g hg;exact⟨hA,hC,(fj f g hf hg an).2⟩}
structure ds(G:Type)[J G] where
 c:Type
 addCommGroup:qD c
 s:G->c->c
 s1:∀v,s 1 v=v
 sm:∀g h v,s (g*h) v=s g (s h v)
 sa:∀g u v,s g (u+v)=s g u+s g v
 sz:∀g,s g 0=0
instance kx{G:Type}[J G](M:ds G):qD M.c:=M.addCommGroup
lemma ds.smul_neg{G:Type}[J G](M:ds G)(g:G)(v:M.c):M.s g (-v)=-M.s g v:=by{apply eq_neg_of_add_eq_zero_left;rw[<-M.sa,sf,M.sz]}
lemma ds.smul_sub{G:Type}[J G](M:ds G)(g:G)(u v:M.c):M.s g (u-v)=M.s g u-M.s g v:=by rw[rS,M.sa,M.smul_neg,<-rS]
lemma ds.smul_nsmul{G:Type}[J G](M:ds G)(g:G)(n:T)(v:M.c):M.s g (n•v)=n•M.s g v:=by induction n with|zero=>simp[M.sz]|succ k o=>rw[rv,M.sa,o,rv]
lemma ds.smul_zsmul{G:Type}[J G](M:ds G)(g:G)(n:I)(v:M.c):M.s g (n•v)=n•M.s g v:=by{cases n with|ofNat k=>{simpa[Int.ofNat_eq_natCast,sk] using M.smul_nsmul g k v}|negSucc k=>{rw[negSucc_zsmul,negSucc_zsmul,M.smul_neg,M.smul_nsmul]}}
lemma ds.smul_sum{G:Type}[J G](M:ds G)(g:G){ι:Type*}(s:qM ι)(f:ι->M.c):M.s g (∑i∈s,f i)=∑i∈s,M.s g (f i):=by{let φ:M.c →+ M.c:={toFun:=M.s g,map_zero':=M.sz g,map_add':=M.sa g};exact rd φ f s}
structure d6{G:Type}[J G](M N:ds G) where
 a:M.c →+ N.c
 ms:∀g v,a (M.s g v)=N.s g (a v)
def bq{G:Type}[J G](M:ds G):d6 M M where
 a:=lk _
 ms _ _:=rfl
def d6.comp{G:Type}[J G]{M N P:ds G}(ψ:d6 N P)(φ:d6 M N):d6 M P where
 a:=ψ.a.comp φ.a
 ms g v:=by simp[φ.ms,ψ.ms]
abbrev L(G:Type)[J G](A:Type)[qD A]:ds G where
 c:=A
 addCommGroup:=r4
 s _ v:=v
 s1 _:=rfl
 sm _ _ _:=rfl
 sa _ _ _:=rfl
 sz _:=rfl
abbrev d9{o G:Type}[J o][J G](φ:o →* G)(M:ds G):ds o where
 c:=M.c
 addCommGroup:=M.addCommGroup
 s g v:=M.s (φ g) v
 s1 v:=by simp[M.s1]
 sm g h v:=by simp[M.sm]
 sa g u v:=M.sa (φ g) u v
 sz g:=M.sz (φ g)
def ds.bC{G:Type}[J G](M:ds G):qI M.c where
 carrier:={v | ∀g:G,M.s g v=v}
 zero_mem' g:=M.sz g
 add_mem' hu hv g:=by rw[M.sa,hu g,hv g]
 neg_mem' hv g:=by rw[M.smul_neg,hv g]
def ds.cY{G:Type}[J G](M:ds G):Rep I G:=Rep.of
 {toFun:=fun g=>
   {toFun:=M.s g,map_add':=M.sa g,map_smul':=fun n v=>M.smul_zsmul g n v},
  map_one':=by{ext v;exact M.s1 v},map_mul':=fun g h=>by{ext v;exact M.sm g h v}}
def d1(G:Type)[J G](M:ds G):dp where
 obj n:=(O n->G)->M.c
 addCommGroup _:=r4
 d n:=
  {toFun:=fun f g=>
    M.s (g 0) (f (fun i=>g i.succ)) +∑j:O (n+1),(-1:I)^(j.val+1)•f (lR j (·*·) g),
   map_zero':=by{funext g;simp[M.sz]},map_add':=fun f₁ f₂=>by{funext g;simp only[py,M.sa,rp,mu];abel}}
 c3 n f:=by{have o:=(groupCohomology.inhomogeneousCochains M.cY).d_comp_d n (n+1) (n+2);rw[groupCohomology.inhomogeneousCochains.d_def,groupCohomology.inhomogeneousCochains.d_def] at o;have S:=r0 (qZ (fun φ=>(φ.hom:_->_)) o) f;exact S}
abbrev F(G:Type)[J G](M:ds G)(n:T):Type:=iC (d1 G M) n
@[simp]
lemma di{G:Type}[J G](M:ds G)(n:T)(f:(d1 G M).obj n)(g:O (n+1)->G):(d1 G M).d n f g =M.s (g 0) (f (fun i=>g i.succ)) +∑j:O (n+1),(-1:I)^(j.val+1)•f (lR j (·*·) g):=rfl
def b9(G:Type)[J G](M:ds G):F G M 0 ≃+ M.bC:=(b6 (d1 G M)).trans
 {toFun:=fun z=>⟨z.1 lS,fun g=>by
   have h0:=r0 z.2 (fun _=>g);change M.s g (z.1 (fun i=>(fun _=>g) i.succ)) +∑j:O 1,(-1:I)^(j.val+1)•z.1 (lR j (·*·) (fun _=>g))=0 at h0;have h1:(fun i:O 0=>(fun _:O 1=>g) i.succ)=lS:=funext (fun i=>lS i);have h2:(0:O 1).contractNth (·*·) (fun _:O 1=>g)=lS:=funext (fun i=>lS i);rw[m5,h1,h2] at h0;simp only[lV,ri,rE,rO,rQ] at h0
   exact sub_eq_zero.mp (by simpa[rS] using h0)⟩,
  invFun:=fun v=>⟨fun _=>v.1,by
   funext g;change M.s (g 0) v.1+∑j:O 1,(-1:I)^(j.val+1)•v.1=0;rw[m5,v.2 (g 0)]
   simp⟩,
  left_inv:=fun z=>by{apply U;funext u;exact qZ z.1 (funext (fun i=>lS i))},right_inv:=fun _=>U rfl,map_add':=fun _ _=>U rfl}
def dd{G' G:Type}[J G'][J G](φ:G' →* G){M:ds G}{N:ds G'}(ψ:d6 (d9 φ M) N):dy (d1 G M) (d1 G' N) where
 f n:={toFun:=fun c g=>ψ.a (c (φ ∘ g)),map_zero':=by{funext g;exact r8 ψ.a},map_add':=fun S o=>by{funext g;exact r7 ψ.a (S (φ ∘ g)) (o (φ ∘ g))}}
 comm n c:=by{funext g;change N.s (g 0) (ψ.a (c (fun i=>φ (g i.succ)))) +∑j:O (n+1),(-1:I)^(j.val+1)•ψ.a (c (φ ∘ lR j (·*·) g)) =ψ.a (M.s (φ (g 0)) (c (fun i=>φ (g i.succ))) +∑j:O (n+1),(-1:I)^(j.val+1)•c (lR j (·*·) (φ ∘ g)));rw[r7,rd,<-ψ.ms (g 0)];congr 1;apply mn rfl;intro j _;rw[rh];congr 1;exact qZ ψ.a (qZ c (by{funext i;simp only[Function.comp_apply,lR];split_ifs <;> simp}))}
def bt{o G:Type}[J o][J G](φ:o →* G){M:ds G}{N:ds o}(ψ:d6 (d9 φ M) N)(n:T):F G M n →+ F o N n:=bv (dd φ ψ) n
def b7{G:Type}[J G]{M N:ds G}(ψ:d6 M N)(n:T):F G M n →+ F G N n:=bt (oc G) ψ n
def b5{o G:Type}[J o][J G](φ:o →* G)(M:ds G)(n:T):F G M n →+ F o (d9 φ M) n:=bt φ (bq (d9 φ M)) n
lemma bj{G:Type}[J G](M:ds G)(n:T):bt (oc G) (bq M) n=lk (F G M n):=br (d1 G M) n
lemma b4{an G' G:Type}[J an][J G'][J G](o:an →* G')(S:G' →* G){M:ds G}{N:ds G'}{P:ds an}(ψ₂:d6 (d9 S M) N)(ψ₁:d6 (d9 o N) P)(n:T):bt (S.comp o) ({a:=ψ₁.a.comp ψ₂.a,ms:=fun g v=>by{change ψ₁.a (ψ₂.a ((d9 S M).s (o g) v))=_;rw[ψ₂.ms (o g) v];exact ψ₁.ms g (ψ₂.a v)}}:d6 (d9 (S.comp o) M) P) n =
  (bt o ψ₁ n).comp (bt S ψ₂ n):=by
 change bv _ n=(bv _ n).comp (bv _ n);rw[<-bh];rfl
lemma aS{G:Type}[J G](M:ds G)(n:T):b7 (bq M) n=lk (F G M n):=bj M n
lemma aJ{G:Type}[J G]{M N P:ds G}(ψ:d6 N P)(φ:d6 M N)(n:T):b7 (ψ.comp φ) n=(b7 ψ n).comp (b7 φ n):=by exact b4 (oc G) (oc G) φ ψ n
structure eE{G:Type}[J G](A A2 A3:ds G) where
 i:d6 A A2
 p:d6 A2 A3
 i_inj:nv i.a
 p_surj:nu p.a
 exact:∀b,p.a b=0↔∃a,i.a a=b
def eE.bA{G:Type}[J G]{A an o:ds G}(S:eE A an o):dL (d1 G A) (d1 G an) (d1 G o) where
 i:=dd (oc G) S.i
 p:=dd (oc G) S.p
 i_inj n:=by{intro f₁ f₂ h;funext g;exact S.i_inj (r0 h g)}
 p_surj n:=by{intro c;choose b hb using fun g=>S.p_surj (c g);exact⟨b,funext hb⟩}
 exact n f:=by{constructor;{intro hf;have b0:∀g,∃a,S.i.a a=f g:=fun g=>(S.exact (f g)).1 (r0 hf g);choose a ha using b0;exact⟨a,funext ha⟩};{rintro⟨a,rfl⟩;funext g;exact(S.exact _).2 ⟨a g,rfl⟩}}
abbrev eE.bO{G:Type}[J G]{A an o:ds G}(S:eE A an o)(n:T):F G o n →+ F G A (n+1):=S.bA.bO n
lemma eE.bR{G' G:Type}[J G'][J G](φ:G' →* G){A an o:ds G}{A' B' C':ds G'}(S:eE A an o)(S':eE A' B' C')(fA:d6 (d9 φ A) A')(fB:d6 (d9 φ an) B')(fC:d6 (d9 φ o) C')(h1:∀a,fB.a (S.i.a a)=S'.i.a (fA.a a))(h2:∀b,fC.a (S.p.a b)=S'.p.a (fB.a b))(n:T)(x:F G o n):bt φ fA (n+1) (S.bO n x)=S'.bO n (bt φ fC n x):=dL.bR S.bA S'.bA
 (dd φ fA) (dd φ fB) (dd φ fC)
 (fun _ _=>funext (fun _=>h1 _))
 (fun _ _=>funext (fun _=>h2 _))
 n x
def eE.res{G' G:Type}[J G'][J G](φ:G' →* G){A an o:ds G}(S:eE A an o):eE (d9 φ A) (d9 φ an) (d9 φ o) where
 i:={a:=S.i.a,ms:=fun g v=>S.i.ms (φ g) v}
 p:={a:=S.p.a,ms:=fun g v=>S.p.ms (φ g) v}
 i_inj:=S.i_inj
 p_surj:=S.p_surj
 exact:=S.exact
def ds.quotient{G:Type}[J G](M:ds G)(S:qI M.c)(o:∀g v,v∈S->M.s g v∈S):ds G where
 c:=M.c⧸S
 addCommGroup:=r4
 s g:=pT S ((pO S).comp
  {toFun:=M.s g,map_zero':=M.sz g,map_add':=M.sa g})
  (fun v hv=>by{change pO S (M.s g v)=0;rw[pR,pP];exact o g v hv})
 s1 x:=by induction x using pU with|H v=>exact qZ (pO S) (M.s1 v)
 sm g h x:=by induction x using pU with|H v=>exact qZ (pO S) (M.sm g h v)
 sa g u v:=by{induction u using pU with|H a=>{induction v using pU with|H b=>exact qZ (pO S) (M.sa g a b)}}
 sz g:=qZ (pO S) (M.sz g)
def ds.mkQ{G:Type}[J G](M:ds G)(S:qI M.c)(o:∀g v,v∈S->M.s g v∈S):d6 M (M.quotient S o) where
 a:=pO S
 ms _ _:=rfl
abbrev ed(G:Type)[J G](M:ds G):ds G where
 c:=G->M.c
 addCommGroup:=r4
 s h f g:=f (g*h)
 s1 f:=by{funext g;simp}
 sm h₁ h₂ f:=by{funext g;simp[ry]}
 sa _ _ _:=rfl
 sz _:=rfl
def iy{G:Type}[J G](M:ds G):d6 M (ed G M) where
 a:={toFun:=fun v g=>M.s g v,map_zero':=by{funext g;exact M.sz g},map_add':=fun u v=>by{funext g;exact M.sa g u v}}
 ms h v:=by{funext g;exact(M.sm g h v).symm}
lemma iV{G:Type}[J G](M:ds G):nv (iy M).a:=by{intro u v h;have h1:=r0 h 1;change M.s 1 u=M.s 1 v at h1;rwa[M.s1,M.s1] at h1}
def e8(G:Type)[J G](M:ds G):ds G:=(ed G M).quotient (iy M).a.range (by{rintro g _ ⟨v,rfl⟩;exact⟨M.s g v,(iy M).ms g v⟩})
def js{G:Type}[J G](M:ds G):eE M (ed G M) (e8 G M) where
 i:=iy M
 p:=ds.mkQ (ed G M) _ _
 i_inj:=iV M
 p_surj:=pQ _
 exact b:=by{change pO _ b=0↔_;rw[pR,pP];rfl}
lemma gw{G:Type}[Mul G]{n:T}(x:G)(g:O (n+1)->G):(0:O (n+2)).contractNth (·*·) (lT x g) = lT (x*g 0) (fun i=>g i.succ):=by{funext i;cases i using m6 with|zero=>simp[lR]|succ k=>simp[lR]}
lemma gx{G:Type}[Mul G]{n:T}(x:G)(g:O (n+1)->G)(j:O (n+1)):j.succ.contractNth (·*·) (lT x g) = lT x (lR j (·*·) g):=by{funext i;cases i using m6 with|zero=>{simp[lR]}|succ k=>{simp only[lR,mb];by_cases S:(k:T) < j.val;{have h1:k.succ.val < j.succ.val:=Nat.succ_lt_succ S;simp only[h1,S,↓reduceIte,<-mg,mb]};{by_cases o:(k:T)=j.val;{have h2:k.succ.val=j.succ.val:=by{rw[lZ,lZ];omega};simp only[h2,o,rY,↓reduceIte,<-mg,mb]};{have h1:¬(k.succ.val < j.succ.val):=by{rw[lZ,lZ];omega};have h2:¬(k.succ.val=j.succ.val):=by{rw[lZ,lZ];omega};simp only[h1,h2,S,o,↓reduceIte]}}}}
lemma gl{H E:Type}[J H][J E](φ:H →* E)(ca:nv φ)(A:Type)[qD A](n:T):qC (F H (d9 φ
   {c:=E->A,addCommGroup:=r4,s:=fun e f x=>f (x*e),s1:=fun f=>by{funext x;simp},sm:=fun e₁ e₂ f=>by{funext x;simp[ry]},sa:=fun _ _ _=>rfl,
    sz:=fun _=>rfl}) (n+1)):=by
 let S:Setoid E:=
  {r:=fun x y=>∃h:H,x*φ h=y
   iseqv:=⟨fun x=>⟨1,by simp⟩,fun⟨h,hh⟩=>⟨h⁻¹,by rw[<-hh,ry,<-r9,s2,ra,rK]⟩,fun⟨h₁,c1⟩ ⟨h₂,c0⟩=>⟨h₁*h₂,by rw[r9,<-ry,c1,c0]⟩⟩}
 let q:E->Quotient S:=Quotient.mk S;choose rep hrep using fun c:Quotient S=>Quotient.exists_rep c;have c2:∀x:E,∃h:H,rep (q x)*φ h=x:=fun x=>Quotient.exact (hrep (q x));choose coord hcoord using c2
 have an:∀(x:E) (h:H),q (x*φ h)=q x:=fun x h=>Quotient.sound ⟨h⁻¹,by rw[ry,<-r9,s2,ra,rK]⟩
 have o:∀(x:E) (h:H),coord (x*φ h)=coord x*h:=by
  intro x h;apply ca;apply mul_left_cancel (a:=rep (q x))
  calc
    rep (q x)*φ (coord (x*φ h))
        = rep (q (x*φ h))*φ (coord (x*φ h)):=by rw[an]
    _=x*φ h:=hcoord (x*φ h)
    _=rep (q x)*φ (coord x)*φ h:=by rw[hcoord x]
    _=rep (q x)*φ (coord x*h):=by rw[r9,ry]
 refine⟨fun u v=>?_⟩;rw[<-rJ];obtain⟨z,hz⟩:=aN (u-v);rw[<-hz,ai]
 let b:(d1 H (d9 φ
   {c:=E->A,addCommGroup:=r4,s:=fun e f x=>f (x*e),s1:=fun f=>by{funext x;simp},sm:=fun e₁ e₂ f=>by{funext x;simp[ry]},sa:=fun _ _ _=>rfl,sz:=fun _=>rfl})).obj n:=
  fun g x=>z.1 (lT (coord x) g) (rep (q x))
 refine⟨b,?_⟩;funext g x;have b0:((d1 H _).d (n+1) z.1 (lT (coord x) g)) (rep (q x))=0:=r0 (r0 z.2 (lT (coord x) g)) (rep (q x));rw[di] at b0;simp only[py,mG,px,Fin.cons_zero,mb] at b0;rw[hcoord x,ma] at b0;simp only[lV,ri,rE,rO,rQ,gw] at b0;have b1 :∑j:O (n+1),(-1:I)^(j.succ.val+1)•z.1 (j.succ.contractNth (·*·) (lT (coord x) g)) (rep (q x)) = -(∑j:O (n+1),(-1:I)^(j.val+1)•z.1 (lT (coord x) (lR j (·*·) g)) (rep (q x))):=by{rw[<-mR];apply mn rfl;intro j _;rw[gx,lZ,rF,mul_neg_one,rO]};rw[b1] at b0;rw[di];dsimp only[b];simp only[py,mG,px];rw[an,o]
 exact eq_of_sub_eq_zero (by
  rw[<-neg_eq_zero,neg_sub]
  calc
    z.1 g x-(z.1 (lT (coord x*g 0) (fun i=>g i.succ)) (rep (q x)) +
        ∑j:O (n+1),(-1:I)^(j.val+1)•
          z.1 (lT (coord x) (lR j (·*·) g)) (rep (q x)))
        = z.1 (fun i=>g i) x +
            (-z.1 (lT (coord x*g 0) (fun i=>g i.succ)) (rep (q x)) +
              -(∑j:O (n+1),(-1:I)^(j.val+1)•
                z.1 (lT (coord x) (lR j (·*·) g)) (rep (q x)))):=by abel
    _=0:=b0)
lemma g4{G:Type}[J G](M:ds G)(n:T):qC (F G (ed G M) (n+1)):=gl (oc G) nC M.c n
lemma eL{H G:Type}[J H][J G](φ:H →* G)(o:nv φ)(M:ds G)(n:T):qC (F H (d9 φ (ed G M)) (n+1)):=gl φ o M.c n
def fU{G:Type}[J G][qL G](H:qH G)(M:ds G):(d9 H.subtype M).bC →+ M.bC:=by
 classical
 letI:qK G:=nl G;letI:qK (G⧸H):=pZ H;choose rep hrep using fun q:G⧸H=>Quotient.exists_rep q
 have o:∀(g:G) (q:G⧸H),∃h:H,g*rep q=rep (g•q)*(h:G):=by
  intro g q
  have b1:(↑(g*rep q):G⧸H)=g•q:=by{conv_rhs=>{rw[<-hrep q]};rfl}
  have b0:(↑(rep (g•q)):G⧸H)=g•q:=hrep (g•q);have an:(rep (g•q))⁻¹*(g*rep q)∈H:=QuotientGroup.eq.mp (by rw[b0,b1])
  exact⟨⟨(rep (g•q))⁻¹*(g*rep q),an⟩,by simp⟩
 refine
  {toFun:=fun v=>
    ⟨∑q:G⧸H,M.s (rep q) v.1,fun g=>by{rw[M.smul_sum];have S:∀q:G⧸H,M.s g (M.s (rep q) v.1)=M.s (rep (g•q)) v.1:=by{intro q;obtain⟨h,hh⟩:=o g q;rw[<-M.sm,hh,M.sm];have hv:M.s (h:G) v.1=v.1:=v.2 h;rw[hv]};simp_rw[S];exact lN (MulAction.toPerm g) (fun q:G⧸H=>M.s (rep q) v.1)}⟩,
   map_zero':=U (by{change ∑q:G⧸H,M.s (rep q) 0=0;simp_rw[M.sz,Finset.sum_const_zero]}),map_add':=fun u v=>U (by{change ∑q:G⧸H,M.s (rep q) (u.1+v.1) =(∑q:G⧸H,M.s (rep q) u.1)+(∑q:G⧸H,M.s (rep q) v.1);simp_rw[M.sa,mu]})}
lemma jY{G:Type}[J G][qL G](H:qH G){M N:ds G}(f:d6 M N)(v:(d9 H.subtype M).bC):(fU H N ⟨f.a v.1,fun h=>by
  change N.s (h:G) (f.a v.1)=_;rw[<-f.ms (h:G) v.1];have hv:M.s (h:G) v.1=v.1:=v.2 h
  rw[hv]⟩).1 =
  f.a (fU H M v).1:=by
 classical
 simp only[fU,lu,ZeroHom.coe_mk,rd];apply mn rfl;intro q _;exact(f.ms _ v.1).symm
lemma ii{G:Type}[J G][qL G](H:qH G)(M:ds G)(v:M.bC):(fU H M ⟨v.1,fun h=>v.2 h⟩).1=H.index•v.1:=by
 classical
 let _:qK G:=nl G;let _:qK (G⧸H):=pZ H;change ∑q:G⧸H,M.s _ v.1=_;have o:∀q:G⧸H,M.s (Quotient.exists_rep q).choose v.1=v.1:=fun q=>v.2 _;simp_rw[o];rw[mJ,mI,Subgroup.index_eq_card,om]
lemma gY{G:Type}[J G][qL G](H:qH G):∀(n:T) (M:ds G),∃fg:F H (d9 H.subtype M) n →+ F G M n, ∀x:F G M n,fg (b5 H.subtype M n x)=H.index•x:=by{intro n;induction n with|zero=>{intro M;let e0:F H (d9 H.subtype M) 0 →+ F G M 0:=(b9 G M).symm.toAddMonoidHom.comp ((fU H M).comp (b9 H (d9 H.subtype M)).toAddMonoidHom);refine⟨e0,fun x=>?_⟩;apply(b9 G M).injective;apply U;have c1:(b9 H (d9 H.subtype M) (b5 H.subtype M 0 x)).1 =(b9 G M x).1:=by{obtain⟨z,rfl⟩:=aN x;exact qZ z.1 (funext (fun i=>lS i))};have cu:b9 H (d9 H.subtype M) (b5 H.subtype M 0 x) =⟨(b9 G M x).1,fun h=>(b9 G M x).2 h⟩:=U c1;change(fU H M (b9 H (d9 H.subtype M) (b5 H.subtype M 0 x))).1=_;rw[cu,ii,rg];rfl}|succ m ih=>{intro M;let S:=js M;let SH:=S.res H.subtype;have e2:qC (F G (ed G M) (m+1)):=g4 M m;have e1:qC (F H (d9 H.subtype (ed G M)) (m+1)):=eL H.subtype qb M m;cases m with|zero=>{have cc:nu (SH.bO 0):=fun y=>(SH.bA.c7 0 y).1 (q8 _ _);let ca:=b9 H (d9 H.subtype (e8 G M));let an:=b9 G (e8 G M);let f0:F H (d9 H.subtype (e8 G M)) 0 →+ F G M 1:=(S.bO 0).comp (an.symm.toAddMonoidHom.comp ((fU H (e8 G M)).comp ca.toAddMonoidHom));have cf:(SH.bO 0).ker<=f0.ker:=by{intro u hu;rw[ls] at hu ⊢;obtain⟨y,hy⟩:=(SH.bA.cj 0 u).1 hu;change S.bA.bO 0 (an.symm (fU H (e8 G M) (ca u)))=0;rw[S.bA.cj 0];let y':(d9 H.subtype (ed G M)).bC:=b9 H (d9 H.subtype (ed G M)) y;refine⟨(b9 G (ed G M)).symm (fU H (ed G M) y'),?_⟩;apply an.injective;rw[lc];apply U;have cb:(ca u).1=S.p.a y'.1:=by{rw[<-hy];obtain⟨z,rfl⟩:=aN y;rfl};have cw:(an (bv S.bA.p 0 ((b9 G (ed G M)).symm (fU H (ed G M) y')))).1 =S.p.a (fU H (ed G M) y').1:=rfl;rw[cw,<-jY H S.p y'];exact qZ (fun w=>(fU H (e8 G M) w).1) (U cb.symm)};let o:=pW (SH.bO 0) cc;let cr:F H (d9 H.subtype M) 1 →+ F G M 1:=(pT (SH.bO 0).ker f0 cf).comp o.symm.toAddMonoidHom;refine⟨cr,fun x=>?_⟩;obtain⟨u,rfl⟩:=(S.bA.c7 0 x).1 (q8 _ _);have c2:b5 H.subtype M 1 (S.bO 0 u) =SH.bO 0 (b5 H.subtype (e8 G M) 0 u):=eE.bR H.subtype S SH (bq _) (bq _) (bq _) (fun _=>rfl) (fun _=>rfl) 0 u;change cr (b5 H.subtype M 1 (S.bO 0 u))=_;rw[c2];have hq:o.symm (SH.bO 0 (b5 H.subtype (e8 G M) 0 u)) =pS (b5 H.subtype (e8 G M) 0 u):=by{apply o.injective;rw[lc];rfl};change pT (SH.bO 0).ker f0 cf (o.symm (SH.bO 0 (b5 H.subtype (e8 G M) 0 u)))=_;rw[hq];change S.bO 0 (an.symm (fU H (e8 G M) (ca (b5 H.subtype (e8 G M) 0 u))))=_;rw[<-rg];congr 1;apply an.injective;rw[lc];apply U;have c1:ca (b5 H.subtype (e8 G M) 0 u) =⟨(an u).1,fun h=>(an u).2 h⟩:=by{apply U;obtain⟨z,rfl⟩:=aN u;exact qZ z.1 (funext (fun i=>lS i))};rw[c1,ii,rg];rfl}|succ k=>{have cy:qC (F G (ed G M) (k+1)):=g4 M k;have cx:qC (F H (d9 H.subtype (ed G M)) (k+1)):=eL H.subtype qb M k;let dG:F G (e8 G M) (k+1) ≃+ F G M (k+2):=S.bA.cm (k+1) cy e2;let dH:F H (d9 H.subtype (e8 G M)) (k+1) ≃+ F H (d9 H.subtype M) (k+2):=SH.bA.cm (k+1) cx e1;obtain⟨b0,b1⟩:=ih (e8 G M);refine⟨dG.toAddMonoidHom.comp (b0.comp dH.symm.toAddMonoidHom),fun x=>?_⟩;obtain⟨u,rfl⟩:=dG.surjective x;have c2:b5 H.subtype M (k+2) (dG u) =dH (b5 H.subtype (e8 G M) (k+1) u):=eE.bR H.subtype S SH (bq _) (bq _) (bq _) (fun _=>rfl) (fun _=>rfl) (k+1) u;change dG (b0 (dH.symm (b5 H.subtype M (k+2) (dG u))))=_;rw[c2,lf,b1,rg]}}}
lemma a2{G:Type}[J G][qL G](H:qH G)(M:ds G)(n:T)(o:∀x:F G M n,H.index•x=0->x=0):nv (b5 H.subtype M n):=by{obtain⟨an,S⟩:=gY H n M;rw[injective_iff_map_eq_zero];intro x hx;apply o;rw[<-S x,hx,r8]}
lemma ah{G:Type}[J G][qL G](M:ds G)(n:T)(x:F G M (n+1)):ol G•x=0:=by
 obtain⟨cv,c2⟩:=gY (⊥ : qH G) (n+1) M
 have cf:qC (F (⊥ : qH G) (d9 (⊥ : qH G).subtype M) (n+1)):=by
  refine⟨fun u v=>?_⟩;rw[<-rJ];obtain⟨z,hz⟩:=aN (u-v);rw[<-hz,ai];let b0:(d1 (⊥ : qH G) (d9 (⊥ : qH G).subtype M)).obj n:=fun _=>z.1 (fun _=>1);refine⟨b0,?_⟩;funext g;have cb:g=fun _=>1:=funext (fun i=>U (Subgroup.mem_bot.mp (g i).2));rw[cb];have S:=r0 z.2 (fun _=>1);change M.s 1 (z.1 (fun _=>1)) +∑j:O (n+2),(-1:I)^(j.val+1)•z.1 (lR j (·*·) (fun _=>1))=0 at S;have b1:∀(m:T) (j:O (m+1)),lR j (·*·) (fun _:O (m+1)=>(1:(⊥ : qH G)))=fun _=>1:=by{intro m j;funext i;simp[lR]}
  have c0:∀(m:T) (a:M.c),a+∑j:O (m+1),(-1:I)^(j.val+1)•a =(if Even m then (0:M.c) else a):=by{intro m a;induction m with|zero=>simp|succ k ih=>{rw[m8,<-rx];simp only[m4,m7];rw[ih];by_cases hk:Even k;{have hodd:¬Even (k+1):=by{simpa[pa] using hk};rw[rW hk,rX hodd,ri];obtain⟨r,rfl⟩:=hk;have o:(-1:I)^(r+r+1+1)=1:=by{have : r+r+1+1=2*(r+1):=by{omega};rw[this,se];norm_num};rw[o,rQ]};{have cc:Even (k+1):=by{simpa[pa] using hk};rw[rX hk,rW cc];have an:Odd k:=Nat.not_even_iff_odd.mp hk;obtain⟨r,rfl⟩:=an;have o:(-1:I)^(2*r+1+1+1)=-1:=by{have : 2*r+1+1+1=2*(r+1)+1:=by{omega};rw[this,rF,se];norm_num};rw[o,rO,rQ,rR]}}}
  simp_rw[b1,M.s1] at S;rw[di];dsimp only[b0];change M.s 1 (z.1 (fun _=>1))+∑j:O (n+1),(-1:I)^(j.val+1)•z.1 (fun _=>1)=_;rw[M.s1];rw[c0 (n+1) (z.1 (fun _=>1))] at S;rw[c0 n (z.1 (fun _=>1))];by_cases hn:Even n;{have hodd:¬Even (n+1):=by{simpa[pa] using hn};rw[rX hodd] at S;rw[rW hn,S]};{rw[rX hn]}
 have c1:(⊥ : qH G).index=ol G:=Subgroup.index_bot;rw[<-c1,<-c2 x,q8 (b5 (⊥ : qH G).subtype M (n+1) x) 0,r8]
def fF{G:Type}[J G](a:G):G →* G where
 toFun g:=a*g*a⁻¹
 map_one':=by simp
 map_mul' x y:=by group
def gC{G:Type}[J G](a:G)(M:ds G):d6 (d9 (fF a) M) M where
 a:={toFun:=fun v=>M.s a⁻¹ v,map_zero':=M.sz a⁻¹,map_add':=M.sa a⁻¹}
 ms g v:=by{change M.s a⁻¹ (M.s (a*g*a⁻¹) v)=M.s g (M.s a⁻¹ v);rw[<-M.sm,<-M.sm];congr 1;group}
lemma aV{G:Type}[J G](a:G):∀(n:T) (M:ds G), bt (fF a) (gC a M) n=lk (F G M n):=by{intro n;induction n with|zero=>{intro M;ext x;apply(b9 G M).injective;apply U;obtain⟨z,rfl⟩:=aN x;have h0:z.1 (fF a ∘ lS)=z.1 lS:=qZ z.1 (funext (fun i=>lS i));change M.s a⁻¹ (z.1 (fF a ∘ lS))=_;rw[h0];exact(b9 G M (bw z)).2 a⁻¹}|succ m ih=>{intro M;let S:=js M;have b0:qC (F G (ed G M) (m+1)):=g4 M m;have o:∀x:F G (e8 G M) m,bt (fF a) (gC a M) (m+1) (S.bO m x) =S.bO m (bt (fF a) (gC a (e8 G M)) m x):=by{intro x;exact eE.bR (fF a) S S (gC a M) (gC a (ed G M)) (gC a (e8 G M)) (fun v=>(S.i.ms a⁻¹ v).symm) (fun b=>(S.p.ms a⁻¹ b).symm) m x};ext y;obtain⟨x,rfl⟩:=(S.bA.c7 m y).1 (q8 _ _);rw[o x,ih (e8 G M)];rfl}}
open CategoryTheory
def ee:Type:=ℚ⧸(nH ℚ).range
instance ku:qD ee:=QuotientAddGroup.Quotient.addCommGroup (nH ℚ).range
def ee.mk:ℚ →+ ee:=pO (nH ℚ).range
lemma ee.co:nu ee.mk:=pQ _
lemma av(q:ℚ):ee.mk q=0↔∃z:I,(z:ℚ)=q:=by{change pO (nH ℚ).range q=0↔_;rw[pR,pP];rfl}
lemma b2(n:T)(S:n≠0)(x:ee):∃y:ee,n•y=x:=by{obtain⟨q,rfl⟩:=ee.co x;refine⟨ee.mk (q/(n:ℚ)),?_⟩;rw[<-rg];congr 1;have o:(n:ℚ)≠0:=Nat.cast_ne_zero.mpr S;rw[sg,mul_div_cancel₀ _ o]}
lemma ag{M:Type}[qD M]{x:M}(hx:x≠0):∃ φ:M →+ ee,φ x≠0:=by
 classical
 let cu:qI M:=lw x
 have tp:∃cf:cu →+ ee,cf ⟨x,lv x⟩≠0:=by
  by_cases cb:∃k:T,0 < k/\k•x=0
  {let m:=oM cb
   have cv:0 < m/\m•x=0:=oI cb;have t2:∀k:T,0 < k->k < m->k•x≠0:=fun k hk r1 h0=>(oL cb r1) ⟨hk,h0⟩;have u2:2<=m:=by{by_contra r1;have uc:m=1:=by{omega};have : (1:T)•x=0:=uc ▸ cv.2;simp at this;exact hx this}
   have r3:∀n:I,n•x=0↔(m:I) ∣ n:=by{intro n;constructor;{intro hn;have m0:(n%(m:I))•x=0:=by{have tv:n=(m:I)*(n/m)+n%m:=(nI n m).symm;have tl:(m:I)•x=0:=by{simpa using cv.2};have heq:n%(m:I)=n + -((n/m)*(m:I)):=by{linarith};rw[heq,s8,rP,s9,hn,tl,ro,rm,rj]};have tk:0<=n%(m:I):=nF n (by omega);have um:n%(m:I) < (m:I):=nG n (by omega);let r:T:=(n%(m:I)).toNat;have p1:(r:I)=n%(m:I):=nE tk;have tf:r < m:=by{omega};have tu:r•x=0:=by{have : (r:I)•x=0:=by{rw[p1];exact m0};simpa using this};have ul:r=0:=by{by_contra hne;exact t2 r (oA hne) tf tu};exact nL (by omega)};{rintro⟨t,rfl⟩;rw[rz,s9];have tl:(m:I)•x=0:=by{simpa using cv.2};rw[tl,ro]}}
   let f:I →+ ee:={toFun:=fun n=>ee.mk ((n:ℚ)/(m:ℚ)),map_zero':=by{simp},map_add':=fun a b=>by{rw[<-r7];congr 1;push_cast;ring}};let g:I →+ cu:={toFun:=fun n=>⟨n•x,⟨n,rfl⟩⟩,map_zero':=U (zero_zsmul x),map_add':=fun a b=>U (s8 x a b)};have r2:nu g:=fun⟨y,n,hn⟩=>⟨n,U hn⟩;have t9:g.ker<=f.ker:=by{intro n hn;rw[ls] at hn ⊢;have u9:n•x=0:=qZ qa hn;obtain⟨t,rfl⟩:=(r3 n).1 u9;change ee.mk (((m*t:I):ℚ)/(m:ℚ))=0;rw[av];refine⟨t,?_⟩;have tm:(m:ℚ)≠0:=by{positivity};push_cast;field_simp [tm]};let qE:=pW g r2;refine⟨(pT g.ker f t9).comp qE.symm.toAddMonoidHom,?_⟩;have u8:qE.symm ⟨x,lv x⟩=pS 1:=by{apply qE.injective;rw[lc];apply U;change x=(1:I)•x;simp};change pT g.ker f t9 (qE.symm ⟨x,lv x⟩)≠0;rw[u8];intro h0;change ee.mk ((1:ℚ)/(m:ℚ))=0 at h0;rw[av] at h0;obtain⟨z,hz⟩:=h0;have u7:(z:ℚ)*(m:ℚ)=1:=by{have tm:(m:ℚ)≠0:=by{positivity};rw[hz];field_simp [tm]};have uk:z*(m:I)=1:=by exact_mod_cast u7
   have h1:(m:I) ∣ 1:=⟨z,by linarith⟩
   have h2:(m:I)<=1:=Int.le_of_dvd (by norm_num) h1
   omega}
  {have tn:∀n:I,n•x=0->n=0:=by
    intro n hn;by_contra hne;have pz:0 < n.natAbs:=Int.natAbs_pos.mpr hne;apply cb ⟨n.natAbs,pz,?_⟩;cases nJ n with|inl h=>{have : (n.natAbs:I)•x=0:=by{rw[<-h];exact hn};simpa using this}|inr h=>{have : (-(n.natAbs:I))•x=0:=by{rw[<-h];exact hn};rw[rP,neg_eq_zero] at this;simpa using this}
   let ty:I →+ cu:={toFun:=fun n=>⟨n•x,⟨n,rfl⟩⟩,map_zero':=U (zero_zsmul x),map_add':=fun a b=>U (s8 x a b)}
   let g:I ≃+ cu:=ld ty
     ⟨by
      rw[injective_iff_map_eq_zero];intro n hn
      exact tn n (qZ qa hn),fun⟨y,n,hn⟩=>⟨n,U hn⟩⟩
   let f:I →+ ee:={toFun:=fun n=>ee.mk ((n:ℚ)/2),map_zero':=by{simp},map_add':=fun a b=>by{rw[<-r7];congr 1;push_cast;ring}};refine⟨f.comp g.symm.toAddMonoidHom,?_⟩;have ud:g.symm ⟨x,lv x⟩=1:=by{apply g.injective;rw[lc];apply U;change x=(1:I)•x;simp};change f (g.symm ⟨x,lv x⟩)≠0;rw[ud];intro h0;change ee.mk ((1:ℚ)/2)=0 at h0;rw[av] at h0;obtain⟨z,hz⟩:=h0;have h2:(2:I)*z=1:=by{have : (2:ℚ)*(z:ℚ)=1:=by{rw[hz];norm_num};exact_mod_cast this}
   omega}
 obtain⟨cf,sj⟩:=tp
 let S:Set (Σ H:qI M,(H →+ ee)):=
  {p | ∃cz:cu<=p.1,∀(a:cu),p.2 ⟨a.1,cz a.2⟩=cf a}
 let hd:S->S->Prop:=fun p q=>∃cz:p.1.1<=q.1.1,∀(a:p.1.1),q.1.2 ⟨a.1,cz a.2⟩=p.1.2 a;have te:∀p:S,hd p p:=fun _=>⟨rI,fun _=>rfl⟩;have so:∀ {p q r:S},hd p q->hd q r->hd p r:=by{rintro p q r ⟨h1,e1⟩ ⟨h2,e2⟩;exact⟨h1.trans h2,fun a=>by{rw[e2 ⟨a.1,h1 a.2⟩,e1 a]}⟩};have hr:∀ {p q:S},hd p q->hd q p->p=q:=by{rintro⟨⟨u0,u5⟩,h₁⟩ ⟨⟨tz,u4⟩,h₂⟩ ⟨uh,ui⟩ ⟨ug,_⟩;have hH:u0=tz:=le_antisymm uh ug;subst hH;apply U;refine Sigma.ext rfl (heq_of_eq ?_);ext a;exact(ui a).symm};let _:PartialOrder S:={le:=hd,le_refl:=te,le_trans:=fun _ _ _=>so,le_antisymm:=fun _ _=>hr}
 have t5:∀c:Set S,IsChain (·<=·) c->c.Nonempty->∃ub:S,∀p∈c,p<=ub:=by
  intro c hc hne;let cy:qI M:=⨆ p:c,p.1.1.1
  have o:∀m:M,m∈cy↔∃p∈c,m∈p.1.1:=by
   intro m;constructor
   {intro hm
    have tw:Directed (·<=·) (fun p:c=>p.1.1.1):=by
     intro p q;by_cases fg:p.1=q.1
     {exact⟨p,rI,by simp[fg]⟩}
     {rcases hc p.2 q.2 fg with h | h;{exact⟨q,h.1,rI⟩};{exact⟨p,rI,h.1⟩}}
    have : Nonempty c:=hne.to_subtype;rw[AddSubgroup.mem_iSup_of_directed tw] at hm;obtain⟨⟨p,hp⟩,th⟩:=hm
    exact⟨p,hp,th⟩}
   {rintro⟨p,hp,th⟩;exact le_iSup (fun q:c=>q.1.1.1) ⟨p,hp⟩ th}
  have t6:∀(p q:S),p∈c->q∈c->∀(m:M) (hp:m∈p.1.1) (hq:m∈q.1.1),p.1.2 ⟨m,hp⟩=q.1.2 ⟨m,hq⟩:=by{intro p q qc t1 m hp hq;by_cases fg:p=q;{subst fg;rfl};{rcases hc qc t1 fg with ⟨cz,heq⟩ | ⟨cz,heq⟩;{exact(heq ⟨m,hp⟩).symm};{exact heq ⟨m,hq⟩}}}
  let val:cy->ee:=fun a=>
   let h:=(o a.1).1 a.2
   h.choose.1.2 ⟨a.1,h.choose_spec.2⟩
  have ca:∀(p:S) (hp:p∈c) (a:M) (ha:a∈p.1.1),val ⟨a,(o a).2 ⟨p,hp,ha⟩⟩=p.1.2 ⟨a,ha⟩:=by{intro p hp a ha;let h:=(o a).1 ((o a).2 ⟨p,hp,ha⟩);exact t6 h.choose p h.choose_spec.1 hp a h.choose_spec.2 ha}
  let ta:cy →+ ee:=
   {toFun:=val,map_zero':=by{obtain⟨p,hp⟩:=hne;rw[show(0:cy)=⟨0,(o 0).2 ⟨p,hp,p.1.1.zero_mem⟩⟩ from rfl];rw[ca p hp 0 p.1.1.zero_mem];exact p.1.2.map_zero},
    map_add':=fun a b=>by
     obtain⟨p,qc,tj⟩:=(o a.1).1 a.2;obtain⟨q,t1,tg⟩:=(o b.1).1 b.2
     have ti:∃r∈c,a.1∈r.1.1/\b.1∈r.1.1:=by{by_cases fg:p=q;{subst fg;exact⟨p,qc,tj,tg⟩};{rcases hc qc t1 fg with ⟨cz,_⟩ | ⟨cz,_⟩;{exact⟨q,t1,cz tj,tg⟩};{exact⟨p,qc,tj,cz tg⟩}}}
     obtain⟨r,f2,m2,m1⟩:=ti;have h1:a=⟨a.1,(o a.1).2 ⟨r,f2,m2⟩⟩:=rfl;have h2:b=⟨b.1,(o b.1).2 ⟨r,f2,m1⟩⟩:=rfl;have h3:a+b=⟨a.1+b.1,(o (a.1+b.1)).2 ⟨r,f2,r.1.1.add_mem m2 m1⟩⟩:=rfl;rw[h3,ca r f2 _ (r.1.1.add_mem m2 m1)];conv_rhs=>{rw[h1,h2]};rw[ca r f2 _ m2,ca r f2 _ m1]
     exact r.1.2.map_add ⟨a.1,m2⟩ ⟨b.1,m1⟩}
  obtain⟨cx,p2⟩:=hne;have k3:cu<=cy:=cx.2.1.trans (le_iSup (fun q:c=>q.1.1.1) ⟨cx,p2⟩);let ub:S:=⟨⟨cy,ta⟩,⟨k3,fun a=>by{have ha:a.1∈cx.1.1:=cx.2.1 a.2;change val ⟨a.1,k3 a.2⟩=cf a;rw[ca cx p2 a.1 ha,cx.2.2 a]}⟩⟩;refine⟨ub,fun p hp=>⟨le_iSup (fun q:c=>q.1.1.1) ⟨p,hp⟩,fun a=>?_⟩⟩;exact ca p hp a.1 a.2
 let tr:S:=⟨⟨cu,cf⟩,⟨rI,fun _=>rfl⟩⟩
 have s0:∀c:Set S,IsChain (·<=·) c->∃ub:S,∀p∈c,p<=ub:=by{intro c hc;by_cases hne:c.Nonempty;{exact t5 c hc hne};{rw[Set.not_nonempty_iff_eq_empty] at hne;subst hne;exact⟨tr,fun _ h=>False.elim h⟩}}
 obtain⟨m,hm⟩:=zorn_le s0
 have t7:m.1.1=⊤:=by
  by_contra hne;have ue:∃y:M,y∉m.1.1:=by{by_contra hall;push Not at hall;exact hne (eq_top_iff.mpr (fun y _=>hall y))};obtain⟨y,hy⟩:=ue;let H:=m.1.1;let φ:=m.1.2;let H':qI M:=H ⊔ lw y;have cr:H<=H':=le_sup_left
  have b0:∀z:M,z∈H'↔∃(h:M),h∈H/\∃n:I,h+n•y=z:=by{intro z;rw[lA];constructor;{rintro⟨h,hh,w,⟨n,rfl⟩,rfl⟩;exact⟨h,hh,n,rfl⟩};{rintro⟨h,hh,n,rfl⟩;exact⟨h,hh,n•y,⟨n,rfl⟩,rfl⟩}}
  have hf:∃q:ee,∀(n:I) (hn:n•y∈H),φ ⟨n•y,hn⟩=n•q:=by
   by_cases cb:∃k:T,0 < k/\k•y∈H;{let d:=oM cb;have cc:0 < d/\d•y∈H:=oI cb;have t4:∀k:T,0 < k->k < d->k•y∉H:=fun k hk r1 ht=>(oL cb r1) ⟨hk,ht⟩;obtain⟨q,hq⟩:=b2 d (Nat.pos_iff_ne_zero.mp cc.1) (φ ⟨d•y,cc.2⟩);refine⟨q,fun n hn=>?_⟩;have m0:(n%(d:I))•y∈H:=by{have tv:n=(d:I)*(n/d)+n%d:=(nI n d).symm;have h1:(n%(d:I))•y=n•y-(n/d)•(d•y):=by{have heq:n%(d:I)=n + -((n/d)*(d:I)):=by{linarith};rw[heq,s8,rP,s9,<-rS,sk]};rw[h1];exact H.sub_mem hn (H.zsmul_mem cc.2 _)};have tk:0<=n%(d:I):=nF n (by omega);have r1:n%(d:I) < (d:I):=nG n (by omega);let r:T:=(n%(d:I)).toNat;have f2:(r:I)=n%(d:I):=nE tk;have t0:r•y∈H:=by{have : (r:I)•y∈H:=by{rw[f2];exact m0};simpa using this};have tu:r=0:=by{by_contra hrne;exact t4 r (oA hrne) (by omega) t0};have r3:(d:I) ∣ n:=nL (by omega);obtain⟨t,rfl⟩:=r3;have tt:(⟨((d:I)*t)•y,hn⟩:H)=t•⟨d•y,cc.2⟩:=by{apply U;change((d:I)*t)•y=t•(d•y);rw[rz,s9,sk]};rw[tt,rh,<-hq,rz,s9,sk]}
   {refine⟨0,fun n hn=>?_⟩
    have ua:n=0:=by{by_contra hne0;have pz:0 < n.natAbs:=Int.natAbs_pos.mpr hne0;apply cb ⟨n.natAbs,pz,?_⟩;cases nJ n with|inl h=>{have h1:(n.natAbs:I)•y∈H:=by{rw[<-h];exact hn};rwa[sk] at h1}|inr h=>{have h1:(-(n.natAbs:I))•y∈H:=by{rw[<-h];exact hn};rw[rP] at h1;have h2:=H.neg_mem h1;rw[sb] at h2;rwa[sk] at h2}}
    subst ua;have h0:(⟨(0:I)•y,hn⟩:H)=0:=U (zero_zsmul y)
    rw[h0,r8,ro]}
  obtain⟨q,hq⟩:=hf
  have td:∀(h₁ h₂:M) (b1:h₁∈H) (c1:h₂∈H) (c0 an:I),h₁+c0•y=h₂+an•y->φ ⟨h₁,b1⟩+c0•q=φ ⟨h₂,c1⟩+an•q:=by
   intro h₁ h₂ b1 c1 c0 an heq
   have t8:(c0-an)•y=h₂-h₁:=by
    rw[sub_zsmul]
    calc
      c0•y + -(an•y)=(h₁+c0•y)-an•y-h₁:=by abel
      _=(h₂+an•y)-an•y-h₁:=by rw[heq]
      _=h₂-h₁:=by abel
   have ht:(c0-an)•y∈H:=by{rw[t8];exact H.sub_mem c1 b1};have h1:=hq (c0-an) ht;have h2:(⟨(c0-an)•y,ht⟩:H)=⟨h₂,c1⟩-⟨h₁,b1⟩:=U t8;rw[h2,rb,sub_zsmul] at h1
   calc
     φ ⟨h₁,b1⟩+c0•q=φ ⟨h₁,b1⟩+(c0•q + -(an•q))+an•q:=by abel
     _=φ ⟨h₁,b1⟩+(φ ⟨h₂,c1⟩-φ ⟨h₁,b1⟩)+an•q:=by rw[<-h1]
     _=φ ⟨h₂,c1⟩+an•q:=by abel
  let hs:H'->ee:=fun z=>
   let h:=(b0 z.1).1 z.2
   φ ⟨h.choose,h.choose_spec.1⟩+h.choose_spec.2.choose•q
  have c2:∀(h:M) (hh:h∈H) (n:I),hs ⟨h+n•y,(b0 _).2 ⟨h,hh,n,rfl⟩⟩=φ ⟨h,hh⟩+n•q:=by{intro h hh n;let hw:=(b0 (h+n•y)).1 ((b0 _).2 ⟨h,hh,n,rfl⟩);exact td hw.choose h hw.choose_spec.1 hh hw.choose_spec.2.choose n hw.choose_spec.2.choose_spec}
  let u6:H' →+ ee:=
   {toFun:=hs,
    map_zero':=by
     have h0:(0:H')=⟨0+(0:I)•y,(b0 _).2 ⟨0,H.zero_mem,0,by simp⟩⟩:=U (by simp)
     rw[h0,c2 0 H.zero_mem 0];change φ 0+(0:I)•q=0
     simp,
    map_add':=fun f1 f0=>by{obtain⟨h₁,b1,c0,k2⟩:=(b0 f1.1).1 f1.2;obtain⟨h₂,c1,an,k1⟩:=(b0 f0.1).1 f0.2;have tc:f1=⟨h₁+c0•y,(b0 _).2 ⟨h₁,b1,c0,rfl⟩⟩:=U k2.symm;have tb:f0=⟨h₂+an•y,(b0 _).2 ⟨h₂,c1,an,rfl⟩⟩:=U k1.symm;have ts:f1+f0=⟨(h₁+h₂)+(c0+an)•y,(b0 _).2 ⟨h₁+h₂,H.add_mem b1 c1,c0+an,rfl⟩⟩:=by{apply U;change f1.1+f0.1=h₁+h₂+(c0+an)•y;rw[<-k2,<-k1,s8];abel};rw[ts,c2 (h₁+h₂) (H.add_mem b1 c1) (c0+an)];conv_rhs=>{rw[tc,tb]};rw[c2 h₁ b1 c0,c2 h₂ c1 an];have tx:(⟨h₁+h₂,H.add_mem b1 c1⟩:H)=⟨h₁,b1⟩+⟨h₂,c1⟩:=rfl;rw[tx,r7,s8];abel}}
  let m':S:=⟨⟨H',u6⟩,⟨m.2.1.trans cr,fun a=>by
   have h1:(⟨a.1,(m.2.1.trans cr) a.2⟩:H') =⟨a.1+(0:I)•y,(b0 _).2 ⟨a.1,m.2.1 a.2,0,by simp⟩⟩:=U (by simp)
   change hs ⟨a.1,(m.2.1.trans cr) a.2⟩=cf a;rw[h1,c2 a.1 (m.2.1 a.2) 0,zero_zsmul,rj]
   exact m.2.2 a⟩⟩
  have hl:m<=m':=by
   refine⟨cr,fun a=>?_⟩
   have h1:(⟨a.1,cr a.2⟩:H') =⟨a.1+(0:I)•y,(b0 _).2 ⟨a.1,a.2,0,by simp⟩⟩:=U (by simp)
   change hs ⟨a.1,cr a.2⟩=φ a;rw[h1,c2 a.1 a.2 0,zero_zsmul,rj]
  have hg:m'<=m:=hm hl;have lm:y∈H':=(le_sup_right:lw y<=H') (lv y);exact hy (hg.1 lm)
 refine⟨m.1.2.comp
  {toFun:=fun a=>⟨a,by rw[t7];trivial⟩,map_zero':=rfl,map_add':=fun _ _=>rfl},?_⟩
 change m.1.2 ⟨x,_⟩≠0
 have uf:(⟨x,by rw[t7];trivial⟩:m.1.1)=⟨x,m.2.1 (lv x)⟩:=rfl
 rw[uf,m.2.2 ⟨x,lv x⟩];exact sj
def jk(p:T):qI ee where
 carrier:={x | ∃k:T,p^k•x=0}
 zero_mem':=⟨0,by simp⟩
 add_mem':=by{rintro x y ⟨k,hk⟩ ⟨l,o⟩;refine⟨k+l,?_⟩;rw[rp,rH,rz (p^k),ru,hk,ro,ri];rw[rz (p^l),ru,o,ro]}
 neg_mem':=by
  rintro x ⟨k,hk⟩
  exact⟨k,by rw[smul_neg,hk,rm]⟩
abbrev Tp(p:T):Type:=jk p
abbrev sw(G:Type)[J G](p:T):=L G (Tp p)
abbrev sx(G:Type)[J G](p:T):=F G (sw G p)
abbrev sy(G:Type)[J G](p:T):=L G (W p)
abbrev sA(G:Type)[J G](p:T):=F G (sy G p)
def bm(p m:T):Tp p →+ Tp p where
 toFun x:=m•x
 map_zero':=ro m
 map_add' x y:=rp m x y
lemma b3(p:T)[sv p]:nu (bm p p):=by{intro ⟨x,k,hk⟩;obtain⟨y,hy⟩:=b2 p (Fact.out:p.Prime).ne_zero x;have o:y∈jk p:=by{refine⟨k+1,?_⟩;rw[rF,ru,hy,hk]};exact⟨⟨y,o⟩,U hy⟩}
lemma au(p m:T)(hm:ou m p):nw (bm p m):=by
 constructor
 {rw[injective_iff_map_eq_zero]
  intro ⟨x,k,hk⟩ hmx;have b0:m•x=0:=qZ qa hmx;have o:ou m (p^k):=hm.pow_right k;have S:(os m (p^k))*(m:I)+(ov m (p^k))*((p^k:T):I)=1:=by{have h:=oO m (p^k);rw[o.gcd_eq_one,oz] at h;linarith};apply U
  calc
    x=(1:I)•x:=(rQ x).symm
    _=((os m (p^k))*(m:I)+(ov m (p^k))*((p^k:T):I))•x:=by
      rw[S]
    _=(os m (p^k))•((m:I)•x) +
          (ov m (p^k))•(((p^k:T):I)•x):=by
      rw[s8,s9,s9]
    _=0:=by
      have h1:(m:I)•x=0:=by{rw[sk];exact b0};have h2:((p^k:T):I)•x=0:=by{rw[sk];exact hk}
      rw[h1,h2,ro,ro,rj]}
 {intro ⟨x,k,hk⟩
  have o:ou m (p^k):=hm.pow_right k;have S:(os m (p^k))*(m:I)+(ov m (p^k))*((p^k:T):I)=1:=by{have h:=oO m (p^k);rw[o.gcd_eq_one,oz] at h;linarith};let y:Tp p:=os m (p^k)•⟨x,k,hk⟩;refine⟨y,?_⟩;apply U;change m•(os m (p^k)•x)=x;have h1:m•(os m (p^k)•x)=((m:I)*os m (p^k))•x:=by{rw[<-sk,s9]};rw[h1];have h2:((p^k:T):I)•x=0:=by{rw[sk];exact hk};have an:((ov m (p^k))*((p^k:T):I))•x=0:=by rw[s9,h2,ro]
  calc
    ((m:I)*os m (p^k))•x
        = ((os m (p^k))*(m:I)+(ov m (p^k))*((p^k:T):I))•x:=by
      rw[s8,an,rj,rz]
    _=(1:I)•x:=by rw[S]
    _=x:=rQ x}
def bg(p:T)[sv p](e:T):W (p^e) →+ Tp p where
 toFun a:=
  ⟨ee.mk ((a.val:ℚ)/((p^e:T):ℚ)),⟨e,by
   rw[<-rg,av];refine⟨(a.val:I),?_⟩;have o:((p^e:T):ℚ)≠0:=by{exact_mod_cast sh e (Fact.out:p.Prime).ne_zero};rw[sg,mul_div_cancel₀ _ o]
   simp⟩⟩
 map_zero':=by{apply U;have h0:(0:W (p^e)).val=0:=qv;simp[h0]}
 map_add' a b:=by{apply U;change ee.mk ((((a+b).val:T):ℚ)/((p^e:T):ℚ)) =ee.mk ((a.val:ℚ)/((p^e:T):ℚ))+ee.mk ((b.val:ℚ)/((p^e:T):ℚ));rw[<-r7,<-rJ,<-rb,av];have : qS (p^e):=⟨sh e (Fact.out:p.Prime).ne_zero⟩;have an:(a+b).val=(a.val+b.val)%(p^e):=qs a b;have b0:(a.val+b.val)=(p^e)*((a.val+b.val)/(p^e))+(a.val+b.val)%(p^e):=(oJ (a.val+b.val) (p^e)).symm;refine⟨-(((a.val+b.val)/(p^e):T):I),?_⟩;have o:((p^e:T):ℚ)≠0:=by{exact_mod_cast sh e (Fact.out:p.Prime).ne_zero};rw[an];have b1:((a.val:ℚ)+(b.val:ℚ)) =((p^e:T):ℚ)*(((a.val+b.val)/(p^e):T):ℚ) +(((a.val+b.val)%(p^e):T):ℚ):=by{exact_mod_cast b0};have S:(((a.val+b.val)%(p^e):T):ℚ)-((a.val:ℚ)+(b.val:ℚ)) = -(((p^e:T):ℚ)*(((a.val+b.val)/(p^e):T):ℚ)):=by{linarith};rw[<-add_div,<-sub_div,S,neg_div,mul_div_cancel_left₀ _ o,Int.cast_neg,Int.cast_natCast]}
lemma al(p:T)[sv p](e:T):nv (bg p e):=by{have : qS (p^e):=⟨sh e (Fact.out:p.Prime).ne_zero⟩;rw[injective_iff_map_eq_zero];intro a ha;have h0:ee.mk ((a.val:ℚ)/((p^e:T):ℚ))=0:=qZ qa ha;rw[av] at h0;obtain⟨z,hz⟩:=h0;have o:(0:ℚ) < ((p^e:T):ℚ):=by{exact_mod_cast oA (sh e (Fact.out:p.Prime).ne_zero)};have h1:(z:ℚ)*((p^e:T):ℚ)=(a.val:ℚ):=by{rw[hz,div_mul_cancel₀ _ (ne_of_gt o)]};have c2:(a.val:ℚ) < ((p^e:T):ℚ):=by{exact_mod_cast a.val_lt};have c1:(0:ℚ)<=(a.val:ℚ):=by{positivity};have c0:z=0:=by{have an:(0:ℚ)<=(z:ℚ):=by{nlinarith};have S:(z:ℚ) < 1:=by{nlinarith};have b1:(0:I)<=z:=by{exact_mod_cast an};have b0:z < 1:=by{exact_mod_cast S};omega};subst c0;have ha0:a.val=0:=by{rw[Int.cast_zero,rN] at h1;exact_mod_cast h1.symm};exact(qu a).mp ha0}
lemma aa(p:T)[sv p](e:T)(x:Tp p):p^e•x=0↔∃a:W (p^e),bg p e a=x:=by{have : qS (p^e):=⟨sh e (Fact.out:p.Prime).ne_zero⟩;constructor;{intro hx;obtain⟨q,hq⟩:=ee.co x.1;have S:ee.mk ((p^e:T)*q)=0:=by{have : p^e•ee.mk q=0:=by{rw[hq];exact qZ qa hx};rwa[<-rg,sg] at this};rw[av] at S;obtain⟨z,hz⟩:=S;refine⟨(z:W (p^e)),?_⟩;apply U;rw[<-hq];change ee.mk ((((z:W (p^e)).val:T):ℚ)/((p^e:T):ℚ))=_;rw[<-rJ,<-rb,av];have o:((p^e:T):ℚ)≠0:=by{exact_mod_cast sh e (Fact.out:p.Prime).ne_zero};have an:q=(z:ℚ)/((p^e:T):ℚ):=eq_div_of_mul_eq o (by rw[rz];exact hz.symm);have c0:(((z:W (p^e)).val:I))=z%((p^e:T):I):=ZMod.val_intCast z;have c1:z=((p^e:T):I)*(z/((p^e:T):I))+z%((p^e:T):I):=(nI z (p^e)).symm;refine⟨-(z/((p^e:T):I)),?_⟩;rw[an];have b0:(((z:W (p^e)).val:T):ℚ)=((z%((p^e:T):I):I):ℚ):=by{exact_mod_cast c0};have c2:(z:ℚ)=((p^e:T):ℚ)*((z/((p^e:T):I):I):ℚ) +((z%((p^e:T):I):I):ℚ):=by{exact_mod_cast c1};rw[b0,<-sub_div];have b1:((z%((p^e:T):I):I):ℚ)-(z:ℚ) = -(((p^e:T):ℚ)*((z/((p^e:T):I):I):ℚ)):=by{linarith};rw[b1,neg_div,mul_div_cancel_left₀ _ o];simp};{rintro⟨a,rfl⟩;apply U;change p^e•ee.mk ((a.val:ℚ)/((p^e:T):ℚ))=0;rw[<-rg,av];refine⟨(a.val:I),?_⟩;have o:((p^e:T):ℚ)≠0:=by{exact_mod_cast sh e (Fact.out:p.Prime).ne_zero};rw[sg,mul_div_cancel₀ _ o];simp}}
def bf(G:Type)[J G](p:T)[sv p](e:T):eE (L G (W (p^e))) (sw G p) (sw G p) where
 i:={a:=bg p e,ms:=fun _ _=>rfl}
 p:={a:=bm p (p^e),ms:=fun _ _=>rfl}
 i_inj:=al p e
 p_surj:=by
  induction e with
  | zero=>intro x;exact⟨x,by simp[bm]⟩
  | succ k o=>
   intro x;obtain⟨y,hy⟩:=b3 p x;obtain⟨z,hz⟩:=o y;refine⟨z,?_⟩;change p^(k+1)•z=x;rw[rG,ru];exact(qZ (bm p p) hz).trans hy
 exact x:=aa p e x
lemma ax{G:Type}[J G]{A:Type}[qD A](m n:T)(x:F G (L G A) n):b7 (
 {a:={toFun:=fun a=>m•a,map_zero':=ro m,map_add':=rp m},
  ms:=fun _ _=>rfl}:d6 (L G A) (L G A)) n x=m•x:=by
 obtain⟨z,rfl⟩:=aN x;change bv _ n (bw z)=_;rw[bo,<-rg];rfl
lemma a8{G:Type}[J G][qL G](p:T)[sv p](n:T):qL (sx G p (n+1))/\ ∃e:T,∀x:sx G p (n+1),p^e•x=0:=by
 have hp:p.Prime:=Fact.out;let a:=padicValNat p (ol G);have cu:0 < ol G:=ot;have cv:p^a ∣ ol G:=pow_padicValNat_dvd;obtain⟨m,hm⟩:=cv
 have c1:ou m p:=by
  rw[pp,hp.coprime_iff_not_dvd];intro cx
  have cr:p^(a+1) ∣ ol G:=by
   obtain⟨r,rfl⟩:=cx
   exact⟨r,by rw[hm,rF];ring⟩
  have e2:a+1<=a:=(padicValNat_dvd_iff_le cu.ne').mp cr;omega
 have c2:nw (bm p m):=au p m c1;let eM:Tp p ≃+ Tp p:=ld (bm p m) c2;let an:d6 (sw G p) (sw G p):={a:=eM.symm.toAddMonoidHom,ms:=fun _ _=>rfl};let o:d6 (sw G p) (sw G p):={a:=bm p m,ms:=fun _ _=>rfl};have b1:∀x:sx G p (n+1),b7 o (n+1) x=m•x:=ax m (n+1)
 have b0:∀x:sx G p (n+1),b7 an (n+1) (b7 o (n+1) x)=x:=by
  intro x;change((b7 an (n+1)).comp (b7 o (n+1))) x=x;rw[<-aJ]
  have cy:an.comp o=bq (sw G p):=by{change({a:=eM.symm.toAddMonoidHom.comp (bm p m),ms:=_} :d6 (sw G p) (sw G p))=bq (sw G p);congr 1;ext v;exact qZ qa (eM.symm_apply_apply v)}
  rw[cy,aS];rfl
 have ca:∀x:sx G p (n+1),p^a•x=0:=by{intro x;have h0:ol G•x=0:=ah (sw G p) n x;rw[hm,rz,ru] at h0;have h1:=b0 (p^a•x);rw[b1,h0,r8] at h1;exact h1.symm};let S:=bf G p a;have cb:nu (b7 S.i (n+1)):=by{intro x;have cw:b7 S.p (n+1) x=0:=by{have h1:b7 S.p (n+1) x=p^a•x:=ax (p^a) (n+1) x;rw[h1,ca x]};exact(S.bA.ck (n+1) x).1 cw};have : qS (p^a):=⟨sh a hp.ne_zero⟩;have c0:qL ((d1 G (L G (W (p^a)))).obj (n+1)):=pD;have cc:qL (dW (d1 G (L G (W (p^a)))) (n+1)):=@qd _ c0 _;have cf:qL (F G (L G (W (p^a))) (n+1)):=@ml _ _ cc bw aN;exact⟨@ml _ _ cf _ cb,a,ca⟩
lemma ac{G:Type}[J G][qL G](p:T)[sv p](u:T):(∀i,1<=i->i<=u->qC (sx G p i))↔ (∀i,1<=i->i<=u->qC (sA G p i)):=by
 let S:=bf G p 1;let e1:W (p^1) ≃+ W p:=(ZMod.ringEquivCongr (rE p)).toAddEquiv;let an:d6 (L G (W (p^1))) (sy G p):={a:=e1.toAddMonoidHom,ms:=fun _ _=>rfl};let o:d6 (sy G p) (L G (W (p^1))):={a:=e1.symm.toAddMonoidHom,ms:=fun _ _=>rfl}
 have b0:∀i,qC (F G (L G (W (p^1))) i)↔qC (sA G p i):=by
  intro i
  have hl:∀x,b7 o i (b7 an i x)=x:=fun x=>by
   change((b7 o i).comp (b7 an i)) x=x;rw[<-aJ]
   have cb:o.comp an=bq _:=by{change({a:=e1.symm.toAddMonoidHom.comp e1.toAddMonoidHom,ms:=_} :d6 (L G (W (p^1))) (L G (W (p^1))))=bq _;congr 1;ext v;exact e1.symm_apply_apply v}
   rw[cb,aS];rfl
  have hr:∀y,b7 an i (b7 o i y)=y:=fun y=>by
   change((b7 an i).comp (b7 o i)) y=y;rw[<-aJ]
   have cb:an.comp o=bq _:=by{change({a:=e1.toAddMonoidHom.comp e1.symm.toAddMonoidHom,ms:=_} :d6 (sy G p) (sy G p))=bq _;congr 1;ext v;exact e1.apply_symm_apply v}
   rw[cb,aS];rfl
  exact⟨fun _=>⟨fun a b=>by{rw[<-hr a,<-hr b,q8 (b7 o i a) _]}⟩,fun _=>⟨fun a b=>by{rw[<-hl a,<-hl b,q8 (b7 an i a) _]}⟩⟩
 constructor;{intro hT i ca c2;rw[<-b0 i];cases i with|zero=>omega|succ m=>{refine⟨fun a b=>?_⟩;rw[<-rJ];set x:=a-b;have e0:qC (sx G p (m+1)):=hT (m+1) ca c2;obtain⟨y,hy⟩:=(S.bA.c7 m x).1 (q8 _ _);cases m with|zero=>{rw[<-hy];apply(S.bA.cj 0 y).2;let y0:=b9 G (sw G p) y;obtain⟨w,hw⟩:=S.p_surj y0.1;refine⟨(b9 G (sw G p)).symm ⟨w,fun _=>rfl⟩,?_⟩;apply(b9 G (sw G p)).injective;apply U;exact hw}|succ k=>{have cz:qC (sx G p (k+1)):=hT (k+1) (by omega) (by omega);rw[<-hy,q8 y 0,r8]}}};{intro hK i ca c2;cases i with|zero=>omega|succ m=>{have e2:qC (F G (L G (W (p^1))) (m+1)):=(b0 (m+1)).2 (hK (m+1) ca c2);obtain⟨_,e,he⟩:=a8 (G:=G) p m;have b1:∀x:sx G p (m+1),p•x=0->x=0:=by{intro x cf;have cc:b7 S.p (m+1) x=0:=by{have h1:b7 S.p (m+1) x=p^1•x:=ax (p^1) (m+1) x;rw[h1,rE];exact cf};obtain⟨y,rfl⟩:=(S.bA.ck (m+1) x).1 cc;rw[q8 y 0,r8]};refine⟨fun a b=>?_⟩;rw[<-rJ];have c1:p^e•(a-b)=0:=he (a-b);clear he;induction e with|zero=>simpa using c1|succ k ih=>{apply ih;apply b1;rwa[<-ru,<-rG]}}}
lemma a4{G:Type}[J G][qL G](p:T)[sv p](u:T)(hK:∀i,1<=i->i<=u->qC (sA G p i)):∀(V:Type) [qD V] [qL V],(∀v:V,∃k:T,p^k•v=0)-> ∀i,1<=i->i<=u->qC (F G (L G V) i):=by
 classical
 intro V _ _ b0;have hp:p.Prime:=Fact.out
 suffices hmain:∀n:T,∀(V:Type) [qD V] [qL V],ol V=n->(∀v:V,∃k:T,p^k•v=0)->
   ∀i,1<=i->i<=u->qC (F G (L G V) i) by
  exact hmain (ol V) V rfl b0
 intro n
 induction n using oT with
 | h n ih=>
  intro V _ _ cr b0 i cy cx;by_cases cu:qC V;{refine⟨fun a b=>?_⟩;obtain⟨za,rfl⟩:=aN a;obtain⟨zb,rfl⟩:=aN b;congr 1;apply U;funext g;exact q8 _ _}
  {have hne:∃v:V,v≠0:=by
    by_contra h;push Not at h;exact cu ⟨fun a b=>by{rw[h a,h b]}⟩
   obtain⟨v,hv⟩:=hne;obtain⟨k,hk⟩:=b0 v;have cf:∃m:T,p^m•v=0:=⟨k,hk⟩;let m:=oM cf;have cw:p^m•v=0:=oI cf;have c2:0 < m:=by{by_contra h0;have fg:m=0:=by{omega};have : p^0•v=0:=fg ▸ cw;simp at this;exact hv this};let o:V:=p^(m-1)•v;have c0:o≠0:=oL cf (by omega);have b1:p•o=0:=by{rw[<-ru,<-rG,oq c2];exact cw}
   let ι:W p →+ V:=
    {toFun:=fun a=>a.val•o,map_zero':=by{simp},
     map_add':=fun a b=>by
      have : qS p:=⟨hp.ne_zero⟩;rw[qs];have cz:a.val+b.val=p*((a.val+b.val)/p)+(a.val+b.val)%p:=(oJ (a.val+b.val) p).symm
      have h1:(a.val+b.val)•o=((a.val+b.val)%p)•o:=by{conv_lhs=>{rw[cz]};rw[rt,rz,ru,b1,ro,ri]}
      rw[<-h1,rt]}
   have an:nv ι:=by
    rw[injective_iff_map_eq_zero];intro a ha;by_contra ha0;have e0:ou a.val p:=by{rw[pp,hp.coprime_iff_not_dvd];intro hd;have hl:a.val < p:=a.val_lt;have cb:0 < a.val:=oA (fun h=>ha0 ((qu a).mp h));exact rZ (oF cb hd) (by omega)};have e2:(os a.val p)*(a.val:I)+(ov a.val p)*(p:I)=1:=by{have h:=oO a.val p;rw[e0.gcd_eq_one,oz] at h;linarith};apply c0
    calc
      o=(1:I)•o:=(rQ o).symm
      _=((os a.val p)*(a.val:I)+(ov a.val p)*(p:I))•o:=by rw[e2]
      _=(os a.val p)•((a.val:I)•o)+(ov a.val p)•((p:I)•o):=by
        rw[s8,s9,s9]
      _=0:=by
        have h1:(a.val:I)•o=0:=by{rw[sk];exact ha};have h2:(p:I)•o=0:=by{rw[sk];exact b1};rw[h1,h2,ro,ro,rj]
   let Q:=V⧸ι.range;have cc:qL Q:=ml _ (pQ _)
   have ca:∀q:Q,∃k:T,p^k•q=0:=by
    intro q;obtain⟨w,rfl⟩:=pQ _ q;obtain⟨k,hk⟩:=b0 w
    exact⟨k,by rw[<-rg,hk,r8]⟩
   have c1:ol Q < n:=by{rw[<-cr];have cv:ol V=ol ι.range*ol Q:=by{have h1:=ly ι.range;rw[lx] at h1;linarith};have h3:ol ι.range=p:=by{have e1:nw ι.rangeRestrict:=⟨fun a b h=>an (qZ qa h),ι.rangeRestrict_surjective⟩;let e:=ld ι.rangeRestrict e1;rw[<-oo e.toEquiv,om,qq]};rw[cv,h3];have hf:0 < ol Q:=@ot _ ⟨0⟩ cc;have hh:2<=p:=hp.two_le;nlinarith};have f0:qC (F G (L G Q) i):=ih (ol Q) c1 Q rfl ca i cy cx;have f1:qC (sA G p i):=hK i cy cx;let S:eE (sy G p) (L G V) (L G Q):={i:={a:=ι,ms:=fun _ _=>rfl},p:={a:=pO ι.range,ms:=fun _ _=>rfl},i_inj:=an,p_surj:=pQ _,exact:=fun x=>by{rw[pR,pP];rfl}};refine⟨fun a b=>?_⟩;rw[<-rJ];obtain⟨y,hy⟩:=(S.bA.ck i (a-b)).1 (q8 _ _)
   rw[<-hy,q8 y 0,r8]}
lemma a6{G:Type}[J G][qL G](n:T)(hf:∀p:T,[sv p]->qC (sx G p (n+1))):qC (F G (L G ee) (n+1)):=by
 classical
 let _:qK G:=nl G
 have cx:∀D:T,0 < D->∀z:dW (d1 G (L G ee)) (n+1),(∀g,D•z.1 g=0)->bw z=0:=by
  intro D
  induction D using oT with
  | h D ih=>
   intro hD z ca;by_cases fg:D=1;{subst fg;have cb:z=0:=U (funext (fun g=>by{have hg:=ca g;rw[rs] at hg;exact hg}));rw[cb,r8]}
   {let p:=D.minFac
    have hp:p.Prime:=Nat.minFac_prime fg;have : qT p.Prime:=⟨hp⟩;let a:=padicValNat p D;obtain⟨m,hm⟩:=(pow_padicValNat_dvd:p^a ∣ D);have cf:0 < a:=by{have : 1<=a:=(padicValNat_dvd_iff_le hD.ne').mp (by rw[rE];exact Nat.minFac_dvd D);omega};have cc:0 < m:=by{by_contra h0;have : m=0:=by{omega};subst this;simp at hm;omega}
    have f0:ou (p^a) m:=by
     apply Nat.Coprime.pow_left;rw[hp.coprime_iff_not_dvd];intro hd;obtain⟨r,rfl⟩:=hd
     have e0:p^(a+1) ∣ D:=⟨r,by rw[hm,rF];ring⟩
     have ht:a+1<=a:=(padicValNat_dvd_iff_le hD.ne').mp e0;omega
    have f2:(os (p^a) m)*((p^a:T):I)+(ov (p^a) m)*(m:I)=1:=by{have h:=oO (p^a) m;rw[f0.gcd_eq_one,oz] at h;linarith};let zp:dW (d1 G (L G ee)) (n+1):=((ov (p^a) m)*(m:I))•z;let zm:dW (d1 G (L G ee)) (n+1):=((os (p^a) m)*((p^a:T):I))•z;have cy:(ov (p^a) m)*(m:I)+(os (p^a) m)*(p:I)^a=1:=by{push_cast at f2;linarith};have cv:z=zp+zm:=by{dsimp[zp,zm];rw[<-s8,cy,rQ]};have c0:∀g,zp.1 g∈jk p:=by{intro g;refine⟨a,?_⟩;change p^a•(((ov (p^a) m)*(m:I))•z.1 g)=0;have h1:p^a•(((ov (p^a) m)*(m:I))•z.1 g) =(ov (p^a) m)•((D:I)•z.1 g):=by{rw[<-sk,<-s9,<-s9,hm];congr 1;push_cast;ring};rw[h1];have c2:(D:I)•z.1 g=0:=by{rw[sk];exact ca g};rw[c2,ro]};have c1:∀g,m•zm.1 g=0:=by{intro g;change m•(((os (p^a) m)*((p^a:T):I))•z.1 g)=0;have h1:m•(((os (p^a) m)*((p^a:T):I))•z.1 g) =(os (p^a) m)•((D:I)•z.1 g):=by{rw[<-sk,<-s9,<-s9,hm];congr 1;push_cast;ring};rw[h1];have c2:(D:I)•z.1 g=0:=by{rw[sk];exact ca g};rw[c2,ro]}
    have S:bw zp=0:=by
     let o:(d1 G (sw G p)).obj (n+1):=fun g=>⟨zp.1 g,c0 g⟩
     let b1:dW (d1 G (sw G p)) (n+1):=
      ⟨o,by
       funext g;apply U;rw[di];have h0:=r0 zp.2 g;rw[di] at h0;change(zp.1 (fun i=>g i.succ)) +∑j:O (n+2),(-1:I)^(j.val+1)•zp.1 (lR j (·*·) g)=0 at h0;change(o (fun i=>g i.succ)).1 +(∑j:O (n+2),(-1:I)^(j.val+1)•o (lR j (·*·) g)).1=0;rw[AddSubgroup.val_finsetSum]
       simpa[o] using h0⟩
     have hh:qC (sx G p (n+1)):=hf p;have cb:bw b1=0:=q8 _ _;rw[ai] at cb ⊢;obtain⟨b,hb⟩:=cb;let b':(d1 G (L G ee)).obj n:=fun g=>(b g).1;refine⟨b',?_⟩;funext g;rw[di];have f1:=qZ qa (r0 hb g);rw[di] at f1;simpa[b',b1,o] using f1
    have cw:m < D:=by
     rw[hm]
     have hs:2<=p^a:=by
      calc 2<=p:=hp.two_le
      _=p^1:=(rE p).symm
      _<=p^a:=oC hp.pos cf
     nlinarith
    have an:bw zm=0:=ih m cw cc zm c1
    rw[cv,r7,S,an,rj]}
 refine⟨fun a b=>?_⟩;rw[<-rJ];obtain⟨z,hz⟩:=aN (a-b);rw[<-hz];have b0:∀g:O (n+1)->G,∃d:T,0 < d/\d•z.1 g=0:=by{intro g;obtain⟨q,hq⟩:=ee.co (z.1 g);refine⟨q.den,q.pos,?_⟩;rw[<-hq,<-rg,av];refine⟨q.num,?_⟩;rw[sg,rz,Rat.mul_den_eq_num]};choose dg hdg_pos hdg_eq using b0;let D:T:=∏g:O (n+1)->G,dg g;have cr:0 < D:=Finset.prod_pos (fun g _=>hdg_pos g);have ca:∀g,D•z.1 g=0:=by{intro g;have e2:dg g ∣ D:=Finset.dvd_prod_of_mem dg (mq g);obtain⟨k,hk⟩:=e2;rw[hk,rz,ru,hdg_eq g,ro]};exact cx D cr z ca
lemma fJ{G:Type}[J G](n:T)(hQ:qC (F G (L G ee) (n+1))):qC (groupHomology (Rep.trivial I G I) (n+1)):=by
 let K:=groupHomology.inhomogeneousChains (Rep.trivial I G I);rw[<-ModuleCat.isZero_iff_subsingleton];change Limits.IsZero (K.homology (n+1));rw[<-HomologicalComplex.exactAt_iff_isZero_homology];rw[HomologicalComplex.exactAt_iff' K (n+2) (n+1) n (by simp) (by simp)];rw[ShortComplex.moduleCat_exact_iff];intro c hc;let f:ModuleCat.of I ((O (n+2)->G) →₀ I) ⟶ ModuleCat.of I ((O (n+1)->G) →₀ I):=(K.sc' (n+2) (n+1) n).f;let g:ModuleCat.of I ((O (n+1)->G) →₀ I) ⟶ ModuleCat.of I ((O n->G) →₀ I):=(K.sc' (n+2) (n+1) n).g;let c':(O (n+1)->G) →₀ I:=c;change ∃o,f.hom o=c';have cz:g.hom c'=0:=hc;by_contra hnot;let R:qI ((O (n+1)->G) →₀ I):=f.hom.toAddMonoidHom.range;have c2:c'∉R:=by{rintro⟨o,cr⟩;exact hnot ⟨o,cr⟩};let qc:((O (n+1)->G) →₀ I)⧸R:=pO R c';have c1:qc≠0:=by{intro h0;change pO R c'=0 at h0;rw[pR,pP] at h0;exact c2 h0};obtain⟨η,cy⟩:=ag c1;let φ:((O (n+1)->G) →₀ I) →+ ee:=η.comp (pO R);have cf:φ c'≠0:=cy;have cc:∀o,φ (f.hom o)=0:=by{intro o;change η (pO R (f.hom o))=0;have h0:pO R (f.hom o)=0:=by{rw[pR,pP];exact⟨o,rfl⟩};rw[h0,r8]};let u:(d1 G (L G ee)).obj (n+1):=fun t=>φ (C t (1:I));have b1:∀t:O (n+2)->G,f.hom (C t (1:I)) =C (fun i=>t i.succ) (1:I) +∑j:O (n+2),(-1:I)^(j.val+1)•C (lR j (·*·) t) (1:I):=by{intro t;have h1:f=groupHomology.inhomogeneousChains.d (Rep.trivial I G I) (n+1):=by{change(groupHomology.inhomogeneousChains (Rep.trivial I G I)).d (n+2) (n+1)=_;simp only[groupHomology.inhomogeneousChains];exact ChainComplex.of_d _ _ (n+1)};rw[h1];simpa[Rep.trivial] using groupHomology.inhomogeneousChains.d_single (A:=Rep.trivial I G I) (n+1) t (1:I)};have b0:∀t:O (n+1)->G,g.hom (C t (1:I)) =C (fun i=>t i.succ) (1:I) +∑j:O (n+1),(-1:I)^(j.val+1)•C (lR j (·*·) t) (1:I):=by{intro t;have h1:g=groupHomology.inhomogeneousChains.d (Rep.trivial I G I) n:=by{change(groupHomology.inhomogeneousChains (Rep.trivial I G I)).d (n+1) n=_;simp[groupHomology.inhomogeneousChains]};rw[h1];simpa[Rep.trivial] using groupHomology.inhomogeneousChains.d_single (A:=Rep.trivial I G I) n t (1:I)};have e0:(d1 G (L G ee)).d (n+1) u=0:=by{funext t;rw[di];have h0:=cc (C t (1:I));rw[b1 t,r7,rd] at h0;have an:∀j:O (n+2),φ ((-1:I)^(j.val+1)•C (lR j (·*·) t) (1:I)) =(-1:I)^(j.val+1)•u (lR j (·*·) t):=fun j=>rh φ ((-1:I)^(j.val+1)) (C (lR j (·*·) t) (1:I));simp_rw[an] at h0;exact h0};let z:dW (d1 G (L G ee)) (n+1):=⟨u,e0⟩;have cw:bw z=0:=q8 _ _;rw[ai] at cw;obtain⟨b,hb⟩:=cw
 let ψ:((O n->G) →₀ I) →+ ee:=Finsupp.liftAddHom (fun t=>
   {toFun:=fun k=>k•b t,map_zero':=zero_zsmul _,map_add':=fun cv cu=>s8 (b t) cv cu})
 have c0:φ=ψ.comp g.hom.toAddMonoidHom:=by
  apply Finsupp.addHom_ext;intro t k;have h1:φ (C t k)=k•φ (C t (1:I)):=by{have : C t k=k•C t (1:I):=by{simp[n6]};rw[this,rh]};have h2:(ψ.comp g.hom.toAddMonoidHom) (C t k) =k•ψ (g.hom (C t (1:I))):=by{have : C t k=k•C t (1:I):=by{simp[n6]};rw[this,rh];rfl};rw[h1,h2];congr 1;have cx:=r0 hb t;rw[di] at cx;rw[b0 t,r7,rd];have S:∀s:O n->G,ψ (C s (1:I))=b s:=by{intro s;simp[ψ]}
  have an:∀j:O (n+1),ψ ((-1:I)^(j.val+1)•C (lR j (·*·) t) (1:I)) =
    (-1:I)^(j.val+1)•b (lR j (·*·) t):=fun j=>by
   rw[rh,S]
  simp_rw[an,S];exact cx.symm
 have cb:φ c'=0:=by{rw[c0];change ψ (g.hom c')=0;rw[cz,r8]};exact cf cb
lemma fT{G:Type}[J G][qL G](n:T)(o:∀p:T,[sv p]->qC (sx G p (n+1))):qC (groupHomology (Rep.trivial I G I) (n+1)):=fJ n (a6 n o)
structure de(X X2 H:Type)[J X][J X2][J H] where
 ι:X →* X2
 ρ:X2 →* H
 ι_inj:nv ι
 ρ_surj:nu ρ
 exact:∀e:X2,ρ e=1↔∃x:X,ι x=e
variable {X E H:Type} [J X] [J E] [J H]
def de.lift(S:de X E H)(h:H):E:=(S.ρ_surj h).choose
lemma de.bT(S:de X E H)(h:H):S.ρ (S.lift h)=h:=(S.ρ_surj h).choose_spec
lemma de.c4(S:de X E H)(x:X):S.ρ (S.ι x)=1:=(S.exact (S.ι x)).2 ⟨x,rfl⟩
lemma de.bQ(S:de X E H){e₁ e₂:E}(h:S.ρ e₁=S.ρ e₂):∃x:X,e₁=e₂*S.ι x:=by
 have h1:S.ρ (e₂⁻¹*e₁)=1:=by{rw[r9,map_inv,h,s3]};obtain⟨x,hx⟩:=(S.exact (e₂⁻¹*e₁)).1 h1
 exact⟨x,by rw[hx,s4]⟩
def de.bN(S:de X E H)(e:E):X →* X where
 toFun x:=((S.exact (e⁻¹*S.ι x*e)).1 (by simp[S.c4])).choose
 map_one':=by{apply S.ι_inj;have h:=((S.exact (e⁻¹*S.ι 1*e)).1 (by simp)).choose_spec;simpa using h}
 map_mul' x y:=by
  apply S.ι_inj;have hx:=((S.exact (e⁻¹*S.ι x*e)).1 (by simp[S.c4])).choose_spec;have hy:=((S.exact (e⁻¹*S.ι y*e)).1 (by simp[S.c4])).choose_spec;have o:=((S.exact (e⁻¹*S.ι (x*y)*e)).1 (by simp[S.c4])).choose_spec
  calc
    S.ι ((S.exact (e⁻¹*S.ι (x*y)*e)).1 (by simp[S.c4])).choose
        = e⁻¹*S.ι (x*y)*e:=o
    _=(e⁻¹*S.ι x*e)*(e⁻¹*S.ι y*e):=by{rw[r9];group}
    _=S.ι ((S.exact (e⁻¹*S.ι x*e)).1 (by simp[S.c4])).choose *
          S.ι ((S.exact (e⁻¹*S.ι y*e)).1 (by simp[S.c4])).choose:=by rw[hx,hy]
    _=S.ι (((S.exact (e⁻¹*S.ι x*e)).1 (by simp[S.c4])).choose *
          ((S.exact (e⁻¹*S.ι y*e)).1 (by simp[S.c4])).choose):=(r9 S.ι _ _).symm
lemma de.c6(S:de X E H)(e:E)(x:X):S.ι (S.bN e x)=e⁻¹*S.ι x*e:=((S.exact (e⁻¹*S.ι x*e)).1 (by simp[S.c4])).choose_spec
lemma de.cR(S:de X E H):S.bN 1=oc X:=by{ext x;apply S.ι_inj;simp[S.c6]}
lemma de.cS(S:de X E H)(e₁ e₂:E):S.bN (e₁*e₂)=(S.bN e₂).comp (S.bN e₁):=by{ext x;apply S.ι_inj;simp only[MonoidHom.comp_apply,S.c6];group}
lemma de.cX(S:de X E H)(x:X):S.bN (S.ι x)=fF x⁻¹:=by{ext y;apply S.ι_inj;simp only[S.c6,fF,MonoidHom.coe_mk,OneHom.coe_mk,r9,map_inv,rC]}
def de.c9(S:de X E H)(V:ds E)(e:E):d6 (d9 (S.bN e) (d9 S.ι V)) (d9 S.ι V) where
 a:={toFun:=fun v=>V.s e v,map_zero':=V.sz e,map_add':=V.sa e}
 ms x v:=by{change V.s e (V.s (S.ι (S.bN e x)) v)=V.s (S.ι x) (V.s e v);rw[S.c6,<-V.sm,<-V.sm];congr 1;group}
def de.cB(S:de X E H)(V:ds E)(j:T)(e:E):F X (d9 S.ι V) j →+ F X (d9 S.ι V) j:=bt (S.bN e) (S.c9 V e) j
lemma de.cW(S:de X E H)(V:ds E)(j:T)(z:F X (d9 S.ι V) j):S.cB V j 1 z=z:=by{have h1:S.bN 1=oc X:=S.cR;obtain⟨c,rfl⟩:=aN z;change bw (dW.map (dd (S.bN 1) (S.c9 V 1)) j c)=_;congr 1;apply U;funext g;change V.s 1 (c.1 (S.bN 1 ∘ g))=c.1 g;rw[V.s1,h1];rfl}
lemma de.cJ(S:de X E H)(V:ds E)(j:T)(e₁ e₂:E)(z:F X (d9 S.ι V) j):S.cB V j (e₁*e₂) z=S.cB V j e₁ (S.cB V j e₂ z):=by{obtain⟨c,rfl⟩:=aN z;change bw _=bw _;congr 1;apply U;funext g;change V.s (e₁*e₂) (c.1 (S.bN (e₁*e₂) ∘ g)) =V.s e₁ (V.s e₂ (c.1 (S.bN e₂ ∘ (S.bN e₁ ∘ g))));rw[V.sm,S.cS];rfl}
lemma de.cV(S:de X E H)(V:ds E)(j:T)(x:X)(z:F X (d9 S.ι V) j):S.cB V j (S.ι x) z=z:=by{have h:=lF (aV x⁻¹ j (d9 S.ι V)) z;have o:S.cB V j (S.ι x) z=bt (fF x⁻¹) (gC x⁻¹ (d9 S.ι V)) j z:=by{obtain⟨c,rfl⟩:=aN z;change bw _=bw _;congr 1;apply U;funext g;change V.s (S.ι x) (c.1 (S.bN (S.ι x) ∘ g))=V.s (S.ι x⁻¹⁻¹) (c.1 (fF x⁻¹ ∘ g));rw[rC,S.cX]};rw[o];exact h}
lemma de.ch(S:de X E H)(V:ds E)(j:T){e₁ e₂:E}(h:S.ρ e₁=S.ρ e₂)(z:F X (d9 S.ι V) j):S.cB V j e₁ z=S.cB V j e₂ z:=by{obtain⟨x,rfl⟩:=S.bQ h;rw[S.cJ,S.cV]}
def de.bz(S:de X E H)(V:ds E)(j:T):ds H where
 c:=F X (d9 S.ι V) j
 addCommGroup:=r4
 s h z:=S.cB V j (S.lift h) z
 s1 z:=by rw[S.ch V j (e₁:=S.lift 1) (e₂:=1) (by rw[S.bT,ra]),S.cW]
 sm h₁ h₂ z:=by rw[S.ch V j (e₁:=S.lift (h₁*h₂)) (e₂:=S.lift h₁*S.lift h₂) (by rw[S.bT,r9,S.bT,S.bT]),S.cJ]
 sa h u v:=(S.cB V j (S.lift h)).map_add u v
 sz h:=(S.cB V j (S.lift h)).map_zero
def de.ct(S:de X E H)(V:ds E)(o:qI V.c)(b0:∀x:X,∀v∈o,V.s (S.ι x) v=v)(an:∀e:E,∀v∈o,V.s e v∈o):ds H where
 c:=o
 addCommGroup:=r4
 s h v:=⟨V.s (S.lift h) v.1,an (S.lift h) v.1 v.2⟩
 s1 v:=U (by{obtain⟨x,hx⟩:=S.bQ (e₁:=S.lift 1) (e₂:=1) (by rw[S.bT,ra]);change V.s (S.lift 1) v.1=v.1;rw[hx,rL,b0 x v.1 v.2]})
 sm h₁ h₂ v:=U (by{obtain⟨x,hx⟩:=S.bQ (e₁:=S.lift (h₁*h₂)) (e₂:=S.lift h₁*S.lift h₂) (by rw[S.bT,r9,S.bT,S.bT]);change V.s (S.lift (h₁*h₂)) v.1=_;rw[hx,V.sm,b0 x v.1 v.2,V.sm]})
 sa h u v:=U (V.sa (S.lift h) u.1 v.1)
 sz h:=U (V.sz (S.lift h))
abbrev de.bD(S:de X E H)(V:ds E):ds H:=S.ct V (d9 S.ι V).bC
 (fun x _ hv=>hv x)
 (fun e v hv x=>by{change V.s (S.ι x) (V.s e v)=_;have h1:S.ι x*e=e*S.ι (S.bN e x):=by{rw[S.c6];group};rw[<-V.sm,h1,V.sm];have hx:V.s (S.ι (S.bN e x)) v=v:=hv (S.bN e x);rw[hx]})
lemma de.cD(S:de X E H)(V:ds E)(o:qI V.c)(b0:∀x:X,∀v∈o,V.s (S.ι x) v=v)(an:∀e:E,∀v∈o,V.s e v∈o)(e:E)(v:o):((S.ct V o b0 an).s (S.ρ e) v).1=V.s e v.1:=by{obtain⟨x,hx⟩:=S.bQ (e₁:=S.lift (S.ρ e)) (e₂:=e) (S.bT (S.ρ e));change V.s (S.lift (S.ρ e)) v.1=_;rw[hx,V.sm,b0 x v.1 v.2]}
def de.bJ(S:de X E H)(V:ds E)(o:qI V.c)(b0:∀x:X,∀v∈o,V.s (S.ι x) v=v)(an:∀e:E,∀v∈o,V.s e v∈o):dy (d1 H (S.ct V o b0 an)) (d1 E V):=dd S.ρ
 {a:=o.subtype,ms:=fun e v=>S.cD V o b0 an e v}
lemma de.cA(S:de X E H)(V:ds E)(o:qI V.c)(b0:∀x:X,∀v∈o,V.s (S.ι x) v=v)(an:∀e:E,∀v∈o,V.s e v∈o)(n:T):nv ((S.bJ V o b0 an).f n):=by{intro c2 c1 hc;funext h;apply U;have c0:=r0 hc (fun i=>S.lift (h i));have b1:S.ρ ∘ (fun i=>S.lift (h i))=h:=funext (fun i=>S.bT (h i));change(c2 (S.ρ ∘ fun i=>S.lift (h i))).1=(c1 (S.ρ ∘ fun i=>S.lift (h i))).1 at c0;rwa[b1] at c0}
def de.bB(S:de X E H)(V:ds E)(i:T):F H (S.bD V) i →+ F E V i:=bv (S.bJ V (d9 S.ι V).bC _ _) i
def de.cK(S:de X E H)(V:ds E)(o:qI V.c)(b0:∀x:X,∀v∈o,V.s (S.ι x) v=v)(an:∀e:E,∀v∈o,V.s e v∈o):dp where
 obj n:=(d1 E V).obj n⧸((S.bJ V o b0 an).f n).range
 addCommGroup _:=r4
 d n:=pT ((S.bJ V o b0 an).f n).range ((pO _).comp ((d1 E V).d n)) (by{rintro _ ⟨c,rfl⟩;change pO _ ((d1 E V).d n ((S.bJ V o b0 an).f n c))=0;rw[pR,pP];exact⟨(d1 H (S.ct V o b0 an)).d n c,((S.bJ V o b0 an).comm n c).symm⟩})
 c3 n x:=by{induction x using pU with|H f=>{change pO _ ((d1 E V).d (n+1) ((d1 E V).d n f))=0;rw[(d1 E V).c3,r8]}}
def de.D(S:de X E H)(V:ds E):dp:=S.cK V (d9 S.ι V).bC
 (fun x _ hv=>hv x)
 (fun e v hv x=>by{change V.s (S.ι x) (V.s e v)=_;have h1:S.ι x*e=e*S.ι (S.bN e x):=by{rw[S.c6];group};rw[<-V.sm,h1,V.sm];have hx:V.s (S.ι (S.bN e x)) v=v:=hv (S.bN e x);rw[hx]})
def de.cO(S:de X E H)(V:ds E):dL (d1 H (S.bD V)) (d1 E V) (S.D V) where
 i:=S.bJ V (d9 S.ι V).bC _ _
 p:={f:=fun n=>pO _,comm:=fun _ _=>rfl}
 i_inj:=S.cA V (d9 S.ι V).bC _ _
 p_surj _:=pQ _
 exact n x:=by{change pO _ x=0↔_;rw[pR,pP];rfl}
lemma de.ci(S:de X E H)(V:ds E):qC (iC (S.D V) 0):=by{refine⟨fun u v=>?_⟩;rw[<-rJ];obtain⟨z,hz⟩:=aN (u-v);rw[<-hz,aj];obtain⟨f,hf⟩:=(S.cO V).p_surj 0 z.1;rw[<-hf];change pO _ f=0;rw[pR,pP];have c0:(S.cO V).p.f 1 ((d1 E V).d 0 f)=0:=by{rw[<-(S.cO V).p.comm,hf,z.2]};obtain⟨c,hc⟩:=((S.cO V).exact 1 ((d1 E V).d 0 f)).1 c0;have o:f lS∈(d9 S.ι V).bC:=by{intro x;have h1:=r0 hc (fun _:O 1=>S.ι x);have h2:=r0 hc (fun _:O 1=>(1:E));have an:S.ρ ∘ (fun _:O 1=>S.ι x)=S.ρ ∘ (fun _:O 1=>(1:E)):=by{funext _;simp[S.c4]};have heq:(d1 E V).d 0 f (fun _=>S.ι x)=(d1 E V).d 0 f (fun _=>1):=by{rw[<-h1,<-h2];change(c (S.ρ ∘ fun _=>S.ι x)).1=(c (S.ρ ∘ fun _=>1)).1;rw[an]};rw[di,di] at heq;have b1:(fun i:O 0=>(fun _:O 1=>S.ι x) i.succ)=lS:=funext (fun i=>lS i);have b0:(fun i:O 0=>(fun _:O 1=>(1:E)) i.succ)=lS:=funext (fun i=>lS i);have c2:(0:O 1).contractNth (·*·) (fun _:O 1=>S.ι x)=lS:=funext (fun i=>lS i);have c1:(0:O 1).contractNth (·*·) (fun _:O 1=>(1:E))=lS:=funext (fun i=>lS i);rw[m5,m5,b1,b0,c2,c1,V.s1] at heq;exact add_right_cancel heq};refine⟨fun _=>⟨f lS,o⟩,?_⟩;funext u;exact qZ f (funext (fun i=>lS i))}
lemma de.cg(S:de X E H)(V:ds E)(i:T):qC (iC (S.D (ed E V)) i):=by
 let o:=ed E V
 cases i with
 | zero=>exact S.ci o
 | succ m=>
  have cr:qC (F E o (m+1)):=g4 V m;let c2:ds H:={c:=H->V.c,addCommGroup:=r4,s:=fun h f x=>f (x*h),s1:=fun f=>by{funext x;simp},sm:=fun h₁ h₂ f=>by{funext x;simp[ry]},sa:=fun _ _ _=>rfl,sz:=fun _=>rfl};have b1:∀k,qC (F H c2 (k+1)):=fun k=>gl (oc H) nC V.c k
  let b0:d6 (S.bD o) c2:=
   {a:=
     {toFun:=fun f h=>f.1 (S.lift h),map_zero':=rfl,map_add':=fun _ _=>rfl},
    ms:=fun h f=>by{funext x;change f.1 (S.lift x*S.lift h)=f.1 (S.lift (x*h));obtain⟨y,hy⟩:=S.bQ (e₁:=S.lift (x*h)) (e₂:=S.lift x*S.lift h) (by rw[S.bT,r9,S.bT,S.bT]);rw[hy];exact(r0 (f.2 y) (S.lift x*S.lift h)).symm}}
  let an:d6 c2 (S.bD o):=
   {a:=
     {toFun:=fun f=>⟨fun e=>f (S.ρ e),fun x=>by
       funext e;change f (S.ρ (e*S.ι x))=_
       rw[r9,S.c4,rK]⟩,
      map_zero':=U rfl,map_add':=fun _ _=>U rfl},
    ms:=fun h f=>by{apply U;funext e;change f (S.ρ e*h)=f (S.ρ (e*S.lift h));rw[r9,S.bT]}}
  have cc:∀f:(S.bD o).c,an.a (b0.a f)=f:=by{intro f;apply U;funext e;change f.1 (S.lift (S.ρ e))=f.1 e;obtain⟨x,hx⟩:=S.bQ (e₁:=S.lift (S.ρ e)) (e₂:=e) (S.bT (S.ρ e));rw[hx];exact r0 (f.2 x) e}
  have c0:∀k,qC (F H (S.bD o) (k+1)):=by
   intro k;have cf:=b1 k;refine⟨fun a b=>?_⟩
   have ca:∀z:F H (S.bD o) (k+1),b7 an (k+1) (b7 b0 (k+1) z)=z:=by
    intro z;change((b7 an (k+1)).comp (b7 b0 (k+1))) z=z;rw[<-aJ]
    have c1:an.comp b0=bq (S.bD o):=by{change({a:=an.a.comp b0.a,ms:=_} :d6 (S.bD o) (S.bD o))=bq (S.bD o);congr 1;ext f;exact cc f}
    rw[c1,aS];rfl
   rw[<-ca a,<-ca b,q8 (b7 b0 (k+1) a) _]
  have cb:qC (F H (S.bD o) (m+2)):=c0 (m+1);let cC:=S.cO o;refine⟨fun a b=>?_⟩;rw[<-rJ];obtain⟨y,hy⟩:=(cC.cj (m+1) (a-b)).1 (q8 _ _);rw[<-hy,q8 y 0,r8]
lemma de.cT(S:de X E H):∀(i:T) (V:ds E),(∀j∈mx 1 i,qL (F H (S.bz V j) (i-j)))->qL (iC (S.D V) i)/\ ol (iC (S.D V) i)<= ∏j∈mx 1 i,ol (F H (S.bz V j) (i-j)):=by
 intro i
 induction i with
 | zero=>
  intro V _;have hr:=S.ci V;have ht:qL (iC (S.D V) 0):=mm;refine⟨ht,?_⟩;have h1:ol (iC (S.D V) 0)=1:=oR;rw[h1];simp
 | succ m ih=>
  intro V ht;let an:=ed E V;let o:=e8 E V;let SV:eE V an o:=js V;let b0:qI o.c:=(SV.p.a.comp (d9 S.ι an).bC.subtype).range;have cf:∀x:X,∀u∈b0,o.s (S.ι x) u=u:=by{rintro x _ ⟨f,rfl⟩;change o.s (S.ι x) (SV.p.a f.1)=_;rw[<-SV.p.ms (S.ι x) f.1];exact qZ SV.p.a (f.2 x)};have c2:∀e:E,∀u∈b0,o.s e u∈b0:=by{rintro e _ ⟨f,rfl⟩;have tq:an.s e f.1∈(d9 S.ι an).bC:=by{intro x;change an.s (S.ι x) (an.s e f.1)=_;have h1:S.ι x*e=e*S.ι (S.bN e x):=by{rw[S.c6];group};rw[<-an.sm,h1,an.sm];have hx:an.s (S.ι (S.bN e x)) f.1=f.1:=f.2 (S.bN e x);rw[hx]};exact⟨⟨an.s e f.1,tq⟩,(SV.p.ms e f.1).symm⟩};have k2:b0<=(d9 S.ι o).bC:=fun u hu x=>cf x u hu;let P:dp:=S.cK o b0 cf c2
  let tb:dy (S.D V) (S.D an):=
   {f:=fun n=>
     pT _ ((pO _).comp ((dd (oc E) SV.i).f n)) (by{rintro _ ⟨c,rfl⟩;change pO _ ((dd (oc E) SV.i).f n ((S.bJ V (d9 S.ι V).bC _ _).f n c))=0;rw[pR,pP];refine⟨fun h=>⟨SV.i.a (c h).1,fun x=>by{change an.s (S.ι x) (SV.i.a (c h).1)=SV.i.a (c h).1;rw[<-SV.i.ms (S.ι x),(c h).2 x]}⟩,?_⟩;funext g;rfl}),
    comm:=fun n x=>by{induction x using pU with|H c=>{change pO _ ((d1 E an).d n ((dd (oc E) SV.i).f n c)) =pO _ ((dd (oc E) SV.i).f (n+1) ((d1 E V).d n c));rw[(dd (oc E) SV.i).comm]}}}
  let ta:dy (S.D an) P:=
   {f:=fun n=>
     pT _ ((pO _).comp ((dd (oc E) SV.p).f n)) (by{rintro _ ⟨c,rfl⟩;change pO _ ((dd (oc E) SV.p).f n ((S.bJ an (d9 S.ι an).bC _ _).f n c))=0;rw[pR,pP];refine⟨fun h=>⟨SV.p.a (c h).1,⟨c h,rfl⟩⟩,?_⟩;funext g;rfl}),
    comm:=fun n x=>by{induction x using pU with|H c=>{change pO _ ((d1 E o).d n (SV.bA.p.f n c)) =pO _ (SV.bA.p.f (n+1) ((d1 E an).d n c));rw[SV.bA.p.comm]}}}
  let t9:dL (S.D V) (S.D an) P:=
   {i:=tb,p:=ta,i_inj:=fun n=>by{rw[injective_iff_map_eq_zero];intro x hx;induction x using pU with|H c=>{change pO _ ((dd (oc E) SV.i).f n c)=0 at hx;rw[pR,pP] at hx;obtain⟨d,hd⟩:=hx;change pO _ c=0;rw[pR,pP];have cx:∀h:O n->H,∃v:V.c,SV.i.a v=(d h).1:=by{intro h;refine⟨c (fun k=>S.lift (h k)),?_⟩;have cw:=r0 hd (fun k=>S.lift (h k));have hm:S.ρ ∘ (fun k=>S.lift (h k))=h:=funext (fun k=>S.bT (h k));change(d (S.ρ ∘ fun k=>S.lift (h k))).1=SV.i.a (c (fun k=>S.lift (h k))) at cw;rw[hm] at cw;exact cw.symm};choose v hv using cx;refine⟨fun h=>⟨v h,fun x=>SV.i_inj (by{rw[SV.i.ms (S.ι x),hv h];exact(d h).2 x})⟩,?_⟩;funext g;apply SV.i_inj;have cw:=r0 hd g;change(d (S.ρ ∘ g)).1=SV.i.a (c g) at cw;change SV.i.a (v (S.ρ ∘ g))=SV.i.a (c g);rw[hv (S.ρ ∘ g),cw]}},p_surj:=fun n y=>by{induction y using pU with|H c=>{obtain⟨b,hb⟩:=SV.bA.p_surj n c;exact⟨pO _ b,qZ (pO _) hb⟩}},exact:=fun n x=>by{induction x using pU with|H c=>{constructor;{intro hx;change pO _ ((dd (oc E) SV.p).f n c)=0 at hx;rw[pR,pP] at hx;obtain⟨d,hd⟩:=hx;have m1:∀h:O n->H,∃w:(d9 S.ι an).bC,SV.p.a w.1=(d h).1:=fun h=>(d h).2;choose w hw using m1;have pz:∀g:O n->E,SV.p.a (c g-(w (S.ρ ∘ g)).1)=0:=by{intro g;rw[rb,hw (S.ρ ∘ g)];have cw:=r0 hd g;change(d (S.ρ ∘ g)).1=SV.p.a (c g) at cw;rw[cw,rk]};choose a ha using fun g=>(SV.exact (c g-(w (S.ρ ∘ g)).1)).1 (pz g);refine⟨pO _ a,?_⟩;change pO _ ((dd (oc E) SV.i).f n a) =pO _ c;rw[<-rJ,<-rb,pR,pP];refine⟨fun h=>-(w h),?_⟩;funext g;change -(w (S.ρ ∘ g)).1=SV.i.a (a g)-c g;rw[ha g];abel};{rintro⟨a,ha⟩;induction a using pU with|H p2=>{rw[<-ha];change pO _ ((dd (oc E) SV.p).f n ((dd (oc E) SV.i).f n p2))=0;have h0:(dd (oc E) SV.p).f n ((dd (oc E) SV.i).f n p2)=0:=by{funext g;exact(SV.exact _).2 ⟨p2 g,rfl⟩};rw[h0,r8]}}}}}
  have t8:qC (iC (S.D an) m):=S.cg V m;have t0:qC (iC (S.D an) (m+1)):=S.cg V (m+1);let th:iC P m ≃+ iC (S.D V) (m+1):=t9.cm m t8 t0
  let b1:qI (S.bD o).c:=
   {carrier:={u | u.1∈b0}
    zero_mem':=b0.zero_mem
    add_mem':=fun ha hb=>b0.add_mem ha hb
    neg_mem':=fun ha=>b0.neg_mem ha}
  have cu:∀(h:H),∀u∈b1,(S.bD o).s h u∈b1:=fun h u hu=>c2 (S.lift h) u.1 hu;have e0:∀(x:X),∀v∈(d9 S.ι o).bC,o.s (S.ι x) v=v:=fun x _ hv=>hv x;have cb:∀(e:E),∀v∈(d9 S.ι o).bC,o.s e v∈(d9 S.ι o).bC:=fun e v hv x=>by{have h1:S.ι x*e=e*S.ι (S.bN e x):=by{rw[S.c6];group};rw[<-o.sm,h1,o.sm,hv (S.bN e x)]};let c0:ds H:=(S.bD o).quotient b1 cu
  let tl:dy (d1 H c0) P:=
   {f:=fun n=>
     {toFun:=fun c=>
       let cr:(O n->H)->(S.bD o).c:=fun h=>(pQ b1 (c h)).choose
       pO ((S.bJ o b0 cf c2).f n).range ((S.bJ o (d9 S.ι o).bC e0 cb).f n cr),
      map_zero':=by{change pO ((S.bJ o b0 cf c2).f n).range _=0;rw[pR,pP];have cx:∀h:O n->H,((pQ b1 (0:c0.c)).choose).1∈b0:=by{intro h;have tc:pO b1 (pQ b1 (0:c0.c)).choose =(0:(S.bD o).c⧸b1):=(pQ b1 (0:c0.c)).choose_spec;rw[pR,pP] at tc;exact tc};exact⟨fun h=>⟨_,cx h⟩,rfl⟩},map_add':=fun hf h3=>by{let N:=((S.bJ o b0 cf c2).f n).range;change pO N _=pO N _+pO N _;rw[<-r7,<-rJ,<-rb,pR,pP];have cx:∀h:O n->H,((pQ b1 (hf h+h3 h)).choose -((pQ b1 (hf h)).choose +(pQ b1 (h3 h)).choose)).1∈b0:=by{intro h;have hs:=(pQ b1 (hf h+h3 h)).choose_spec;have tp:=(pQ b1 (hf h)).choose_spec;have tn:=(pQ b1 (h3 h)).choose_spec;have hq:pO b1 ((pQ b1 (hf h+h3 h)).choose -((pQ b1 (hf h)).choose +(pQ b1 (h3 h)).choose))=0:=by{rw[rb,r7,hs,tp,tn];exact rk _};rw[pR,pP] at hq;exact hq};refine⟨fun h=>⟨_,cx h⟩,?_⟩;funext g;rfl}},
    comm:=fun n c=>by{let N1:=((S.bJ o b0 cf c2).f (n+1)).range;change pO N1 _=pO N1 _;rw[<-rJ,<-rb,pR,pP];let cr:(O n->H)->(S.bD o).c:=fun h=>(pQ b1 (c h)).choose;let e1:(O (n+1)->H)->(S.bD o).c:=fun h=>(pQ b1 ((d1 H c0).d n c h)).choose;have cx:∀h:O (n+1)->H,((d1 H (S.bD o)).d n cr h-e1 h).1∈b0:=by{intro h;have hq:pO b1 ((d1 H (S.bD o)).d n cr h-e1 h)=0:=by{rw[rb];have h1:pO b1 ((d1 H (S.bD o)).d n cr h) =(d1 H c0).d n c h:=by{have t7:=(dd (oc H) (ds.mkQ (S.bD o) b1 cu)).comm n cr;have cw:=r0 t7 h;have t4:(dd (oc H) (ds.mkQ (S.bD o) b1 cu)).f n cr=c:=funext (fun k=>(pQ b1 (c k)).choose_spec);rw[t4] at cw;exact cw.symm};have h2:pO b1 (e1 h)=(d1 H c0).d n c h:=(pQ b1 ((d1 H c0).d n c h)).choose_spec;rw[h1,h2];exact rk _};rw[pR,pP] at hq;exact hq};refine⟨fun h=>⟨_,cx h⟩,?_⟩;funext g;have hc:=r0 ((S.bJ o (d9 S.ι o).bC e0 cb).comm n cr) g;change((d1 H (S.bD o)).d n cr (S.ρ ∘ g)-e1 (S.ρ ∘ g)).1 =(d1 E o).d n ((S.bJ o (d9 S.ι o).bC e0 cb).f n cr) g -(e1 (S.ρ ∘ g)).1;rw[hc];rfl}}
  let tk:dy P (S.D o):=
   {f:=fun n=>
     pT _ (pO ((S.bJ o (d9 S.ι o).bC e0 cb).f n).range) (by{rintro _ ⟨c,rfl⟩;change pO ((S.bJ o (d9 S.ι o).bC e0 cb).f n).range _=0;rw[pR,pP];exact⟨fun h=>⟨(c h).1,k2 (c h).2⟩,rfl⟩}),
    comm:=fun n x=>by{induction x using pU with|H _=>rfl}}
  let k3:dL (d1 H c0) P (S.D o):=
   {i:=tl,p:=tk,i_inj:=fun n=>by{rw[injective_iff_map_eq_zero];intro c hc;let NB:=((S.bJ o b0 cf c2).f n).range;change pO NB _=0 at hc;rw[pR,pP] at hc;obtain⟨d,hd⟩:=hc;funext h;have t3:=(pQ b1 (c h)).choose_spec;rw[<-t3];change pO b1 _=(0:(S.bD o).c⧸b1);rw[pR,pP];have cw:=r0 hd (fun k=>S.lift (h k));have hm:S.ρ ∘ (fun k=>S.lift (h k))=h:=funext (fun k=>S.bT (h k));change(d (S.ρ ∘ fun k=>S.lift (h k))).1 =((pQ b1 (c (S.ρ ∘ fun k=>S.lift (h k)))).choose).1 at cw;rw[hm] at cw;change((pQ b1 (c h)).choose).1∈b0;rw[<-cw];exact(d h).2},p_surj:=fun n y=>by{induction y using pU with|H c=>exact⟨pO _ c,rfl⟩},exact:=fun n x=>by{let NB:=((S.bJ o b0 cf c2).f n).range;let NU:=((S.bJ o (d9 S.ι o).bC e0 cb).f n).range;induction x using pU with|H c=>{constructor;{intro hx;change pO NU c=0 at hx;rw[pR,pP] at hx;obtain⟨d,hd⟩:=hx;refine⟨fun h=>pO b1 (d h),?_⟩;change pO NB _=pO NB c;rw[<-rJ,<-rb,pR,pP];have cx:∀h:O n->H,((pQ b1 (pO b1 (d h))).choose-d h).1∈b0:=by{intro h;have hq:pO b1 ((pQ b1 (pO b1 (d h))).choose-d h) =(0:(S.bD o).c⧸b1):=by{rw[rb,(pQ b1 _).choose_spec,rk]};rw[pR,pP] at hq;exact hq};refine⟨fun h=>⟨_,cx h⟩,?_⟩;funext g;have cw:(d (S.ρ ∘ g)).1=c g:=r0 hd g;change((pQ b1 (pO b1 (d (S.ρ ∘ g)))).choose).1 -(d (S.ρ ∘ g)).1 =((pQ b1 (pO b1 (d (S.ρ ∘ g)))).choose).1-c g;rw[cw]};{rintro⟨a,ha⟩;rw[<-ha];change pO NU _=0;rw[pR,pP];exact⟨fun h=>(pQ b1 (a h)).choose,rfl⟩}}}}
  let SX:=SV.res S.ι;have tr:qC (F X (d9 S.ι an) 1):=eL S.ι S.ι_inj V 0;have lm:nu (SX.bO 0):=fun y=>(SX.bA.c7 0 y).1 (q8 _ _);let ca:F X (d9 S.ι o) 0 ≃+ (d9 S.ι o).bC:=b9 X (d9 S.ι o);let f1:(S.bD o).c →+ F X (d9 S.ι V) 1:=(SX.bO 0).comp ca.symm.toAddMonoidHom
  have t5:b1=f1.ker:=by{ext u;change u.1∈b0↔SX.bO 0 (ca.symm u)=0;rw[SX.bA.cj 0];constructor;{rintro⟨w,hw⟩;refine⟨(b9 X (d9 S.ι an)).symm w,?_⟩;apply ca.injective;let u':(d9 S.ι o).bC:=u;change ca (bv SX.bA.p 0 ((b9 X (d9 S.ι an)).symm w))=ca (ca.symm u');rw[ca.apply_symm_apply];apply U;exact hw};{rintro⟨y,hy⟩;refine⟨b9 X (d9 S.ι an) y,?_⟩;let u':(d9 S.ι o).bC:=u;have t1:(ca (bv SX.bA.p 0 y)).1=(ca (ca.symm u')).1:=qZ (fun z=>(ca z).1) hy;rw[ca.apply_symm_apply] at t1;obtain⟨z,rfl⟩:=aN y;exact t1}}
  have k1:nu f1:=fun y=>by{obtain⟨z,rfl⟩:=lm y;refine⟨ca z,?_⟩;change SX.bO 0 (ca.symm (ca z))=_;rw[ca.symm_apply_apply]};let c1:c0.c ≃+ (S.bz V 1).c:=(QuotientAddGroup.quotientAddEquivOfEq t5).trans (pW f1 k1)
  have fg:∀(h:H) (u:c0.c),c1 (c0.s h u)=(S.bz V 1).s h (c1 u):=by{intro h u;induction u using pU with|H w=>{have tf:c1 (c0.s h (pS w)) =SX.bO 0 (ca.symm ((S.bD o).s h w)):=rfl;have te:(S.bz V 1).s h (c1 (pS w)) =bt (S.bN (S.lift h)) (S.c9 V (S.lift h)) 1 (SX.bO 0 (ca.symm w)):=rfl;rw[tf,te];have td:=eE.bR (S.bN (S.lift h)) SX SX (S.c9 V (S.lift h)) (S.c9 an (S.lift h)) (S.c9 o (S.lift h)) (fun a=>(SV.i.ms (S.lift h) a).symm) (fun b=>(SV.p.ms (S.lift h) b).symm) 0 (ca.symm w);rw[td];congr 1}}
  let f2:d6 c0 (S.bz V 1):={a:=c1.toAddMonoidHom,ms:=fg};let cv:d6 (S.bz V 1) c0:={a:=c1.symm.toAddMonoidHom,ms:=fun h z=>c1.injective (by{change c1 (c1.symm ((S.bz V 1).s h z))=c1 (c0.s h (c1.symm z));rw[c1.apply_symm_apply,fg,c1.apply_symm_apply]})}
  have f0:F H c0 m ≃+ F H (S.bz V 1) m:=ld (b7 f2 m) (Function.bijective_iff_has_inverse.mpr ⟨b7 cv m,
     fun z=>by
      change((b7 cv m).comp (b7 f2 m)) z=z;rw[<-aJ]
      have hn:cv.comp f2=bq c0:=by{change({a:=c1.symm.toAddMonoidHom.comp c1.toAddMonoidHom,ms:=_} :d6 c0 c0)=bq c0;congr 1;ext a;exact c1.symm_apply_apply a}
      rw[hn,aS];rfl,
     fun z=>by
      change((b7 f2 m).comp (b7 cv m)) z=z;rw[<-aJ]
      have hn:f2.comp cv=bq (S.bz V 1):=by{change({a:=c1.toAddMonoidHom.comp c1.symm.toAddMonoidHom,ms:=_} :d6 (S.bz V 1) (S.bz V 1))=bq (S.bz V 1);congr 1;ext a;exact c1.apply_symm_apply a}
      rw[hn,aS];rfl⟩)
  have e2:∀(j:T) (k:T),F H (S.bz o (j+1)) k ≃+ F H (S.bz V (j+2)) k:=by
   intro j k;have so:qC (F X (d9 S.ι an) (j+1)):=eL S.ι S.ι_inj V j;have sj:qC (F X (d9 S.ι an) (j+2)):=eL S.ι S.ι_inj V (j+1);let cz:(S.bz o (j+1)).c ≃+ (S.bz V (j+2)).c:=SX.bA.cm (j+1) so sj;have hh:∀(h:H) (z:(S.bz o (j+1)).c),cz ((S.bz o (j+1)).s h z)=(S.bz V (j+2)).s h (cz z):=by{intro h z;exact(eE.bR (S.bN (S.lift h)) SX SX (S.c9 V (S.lift h)) (S.c9 an (S.lift h)) (S.c9 o (S.lift h)) (fun a=>(SV.i.ms (S.lift h) a).symm) (fun b=>(SV.p.ms (S.lift h) b).symm) (j+1) z).symm};let hl:d6 (S.bz o (j+1)) (S.bz V (j+2)):={a:=cz.toAddMonoidHom,ms:=hh};let cy:d6 (S.bz V (j+2)) (S.bz o (j+1)):={a:=cz.symm.toAddMonoidHom,ms:=fun h z=>cz.injective (by{change cz (cz.symm ((S.bz V (j+2)).s h z)) =cz ((S.bz o (j+1)).s h (cz.symm z));rw[cz.apply_symm_apply,hh,cz.apply_symm_apply]})}
   exact ld (b7 hl k) (Function.bijective_iff_has_inverse.mpr ⟨b7 cy k,
     fun z=>by
      change((b7 cy k).comp (b7 hl k)) z=z;rw[<-aJ]
      have hn:cy.comp hl=bq _:=by{change({a:=cz.symm.toAddMonoidHom.comp cz.toAddMonoidHom,ms:=_} :d6 (S.bz o (j+1)) (S.bz o (j+1)))=bq _;congr 1;ext a;exact cz.symm_apply_apply a}
      rw[hn,aS];rfl,
     fun z=>by
      change((b7 hl k).comp (b7 cy k)) z=z;rw[<-aJ]
      have hn:hl.comp cy=bq _:=by{change({a:=cz.toAddMonoidHom.comp cz.symm.toAddMonoidHom,ms:=_} :d6 (S.bz V (j+2)) (S.bz V (j+2)))=bq _;congr 1;ext a;exact cz.apply_symm_apply a}
      rw[hn,aS];rfl⟩)
  have t6:∀j∈mx 1 m,qL (F H (S.bz o j) (m-j)):=by
   intro j hj;rw[mE] at hj
   cases j with
   | zero=>omega
   | succ k=>
    have cx:k+2∈mx 1 (m+1):=Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have m0:=ht (k+2) cx;have hr:m+1-(k+2)=m-(k+1):=by{omega};rw[hr] at m0;exact @mi _ _ m0 (e2 k (m-(k+1))).symm.toEquiv
  obtain⟨r3,p1⟩:=ih o t6
  have s0:qL (F H (S.bz V 1) m):=ht 1 (Finset.mem_Icc.mpr ⟨rI,by omega⟩)
  have qc:qL (F H c0 m):=@mi _ _ s0 f0.symm.toEquiv;obtain⟨r1,m2⟩:=@fK _ _ _ _ _ _ (bv k3.i m) (bv k3.p m) (k3.ck m) qc r3;have r2:qL (iC (S.D V) (m+1)):=@mi _ _ r1 th.toEquiv;refine⟨r2,?_⟩;rw[<-oo th.toEquiv];have sc:ol (F H c0 m)=ol (F H (S.bz V 1) m):=oo f0.toEquiv
  have hg :∏j∈mx 1 (m+1),ol (F H (S.bz V j) (m+1-j)) =ol (F H (S.bz V 1) m) *∏j∈mx 1 m,ol (F H (S.bz o j) (m-j)):=by
   have tg:mx 1 (m+1)=insert 1 ((mx 1 m).image (· + 1)):=by
    ext k;simp only[mE,mX,Finset.mem_image];constructor
    {intro ⟨h1,h2⟩
     by_cases hk:k=1;{exact Or.inl hk}
     {exact Or.inr ⟨k-1,⟨by omega,by omega⟩,by omega⟩}}
    {rintro (rfl | ⟨a,⟨ty,tx⟩,rfl⟩) <;> omega}
   rw[tg,mP (by simp)];congr 1;rw[Finset.prod_image (fun a _ b _ h=>by{omega})];apply n0 rfl;intro j hj;rw[mE] at hj;cases j with|zero=>omega|succ k=>{have hr:m+1-(k+1+1)=m-(k+1):=by{omega};rw[hr];exact(oo (e2 k (m-(k+1))).toEquiv).symm}
  rw[hg,<-sc];exact m2.trans (oY _ p1)
lemma de.bG(S:de X E H)(V:ds E)(i:T)(c0:∀j∈mx 1 i,qL (F H (S.bz V j) (i-j))):qL (F E V i⧸(S.bB V i).range)/\ qL (S.bB V (i+1)).ker/\ ol (F E V i⧸(S.bB V i).range)*ol (S.bB V (i+1)).ker<= ∏j∈mx 1 i,ol (F H (S.bz V j) (i-j)):=by
 obtain⟨b1,b0⟩:=S.cT i V c0;let cC:=S.cO V;let f:(F E V i⧸(S.bB V i).range) →+ iC (S.D V) i:=pT (S.bB V i).range (bv cC.p i) (by{rintro _ ⟨y,rfl⟩;exact(cC.ck i _).2 ⟨y,rfl⟩})
 have an:nv f:=by{rw[injective_iff_map_eq_zero];intro x hx;induction x using pU with|H a=>{change bv cC.p i a=0 at hx;obtain⟨y,hy⟩:=(cC.ck i a).1 hx;change pO (S.bB V i).range a=0;rw[pR,pP];exact⟨y,hy⟩}}
 let g:iC (S.D V) i →+ (S.bB V (i+1)).ker:={toFun:=fun d=>⟨cC.bO i d,(cC.c7 i _).2 ⟨d,rfl⟩⟩,map_zero':=U (cC.bO i).map_zero,map_add':=fun a b=>U ((cC.bO i).map_add a b)};have o:nu g:=by{rintro⟨y,hy⟩;obtain⟨d,hd⟩:=(cC.c7 i y).1 hy;exact⟨d,U hd⟩}
 have c1:∀d:iC (S.D V) i,g d=0↔∃x,f x=d:=by{intro d;constructor;{intro hd;have h0:cC.bO i d=0:=qZ qa hd;obtain⟨a,ha⟩:=(cC.cj i d).1 h0;exact⟨pS a,ha⟩};{rintro⟨x,rfl⟩;induction x using pU with|H a=>{apply U;exact(cC.cj i _).2 ⟨a,rfl⟩}}}
 obtain⟨hA,hC,ca⟩:=@gp _ _ _ _ _ _ f g an o c1 b1;exact⟨hA,hC,ca ▸ b0⟩
lemma de.cE(S:de X E H)(V:ds E)(i:T)(cu:∀j∈my (i+1),qL (F H (S.bz V j) (i-j))):qL (F E V i)/\ ol (F E V i)<= ∏j∈my (i+1),ol (F H (S.bz V j) (i-j)):=by
 let o:(S.bz V 0).c ≃+ (S.bD V).c:=b9 X (d9 S.ι V);have b1:∀(h:H) (z:(S.bz V 0).c),o ((S.bz V 0).s h z)=(S.bD V).s h (o z):=by{intro h z;obtain⟨c,rfl⟩:=aN z;apply U;change V.s (S.lift h) (c.1 (S.bN (S.lift h) ∘ lS))=_;congr 1;exact qZ c.1 (funext (fun k=>lS k))};let b0:d6 (S.bz V 0) (S.bD V):={a:=o.toAddMonoidHom,ms:=b1};let an:d6 (S.bD V) (S.bz V 0):={a:=o.symm.toAddMonoidHom,ms:=fun h v=>o.injective (by{change o (o.symm ((S.bD V).s h v))=o ((S.bz V 0).s h (o.symm v));rw[lc,b1,lc]})}
 have c0:F H (S.bz V 0) i ≃+ F H (S.bD V) i:=ld (b7 b0 i) (Function.bijective_iff_has_inverse.mpr ⟨b7 an i,
  fun z=>by
   change((b7 an i).comp (b7 b0 i)) z=z;rw[<-aJ]
   have cy:an.comp b0=bq _:=by{change({a:=o.symm.toAddMonoidHom.comp o.toAddMonoidHom,ms:=_} :d6 (S.bz V 0) (S.bz V 0))=bq _;congr 1;ext a;exact o.symm_apply_apply a}
   rw[cy,aS];rfl,
  fun z=>by{change((b7 b0 i).comp (b7 an i)) z=z;rw[<-aJ];have cy:b0.comp an=bq _:=rfl;rw[cy,aS];rfl}⟩)
 have cc:qL (F H (S.bD V) i):=@mi _ _ (cu 0 (Finset.mem_range.mpr (Nat.zero_lt_succ i))) c0.toEquiv;have c2:∀j∈mx 1 i,qL (F H (S.bz V j) (i-j)):=by{intro j hj;rw[mE] at hj;exact cu j (Finset.mem_range.mpr (by omega))};obtain⟨c1,cb,cf⟩:=S.bG V i c2;have ca:qL (S.bB V i).range:=@ml _ _ cc (S.bB V i).rangeRestrict (S.bB V i).rangeRestrict_surjective;obtain⟨cx,cr⟩:=@fj _ _ _ _ _ _ (S.bB V i).range.subtype (pO (S.bB V i).range) qb (pQ _) (fun y=>by{rw[pR,pP];exact⟨fun hy=>⟨⟨y,hy⟩,rfl⟩,fun⟨z,hz⟩=>hz ▸ z.2⟩}) ca c1;refine⟨cx,?_⟩;rw[cr];have h1:ol (S.bB V i).range<=ol (F H (S.bz V 0) i):=by{rw[oo c0.toEquiv];exact @pq _ _ cc (S.bB V i).rangeRestrict (S.bB V i).rangeRestrict_surjective};have h2:ol (F E V i⧸(S.bB V i).range)<=∏j∈mx 1 i,ol (F H (S.bz V j) (i-j)):=by{have cw:1<=ol (S.bB V (i+1)).ker:=@ot _ ⟨0⟩ cb;exact(Nat.le_mul_of_pos_right _ cw).trans cf};have cv :∏j∈my (i+1),ol (F H (S.bz V j) (i-j)) =ol (F H (S.bz V 0) i) *∏j∈mx 1 i,ol (F H (S.bz V j) (i-j)):=by{have cz:my (i+1)=insert 0 (mx 1 i):=by{ext k;simp only[Finset.mem_range,mX,mE];omega};rw[cz,mP (by simp)];simp};rw[cv];exact pl h1 h2
lemma de.bP(S:de X E H)(V:ds E)(u:T)(hX:∀j,1<=j->j<=u->qC (F X (d9 S.ι V) j)):(∀i ≤ u,nw (S.bB V i))/\nv (S.bB V (u+1)):=by{have an:∀i ≤ u,ol (F E V i⧸(S.bB V i).range)*ol (S.bB V (i+1)).ker<=1/\ qL (F E V i⧸(S.bB V i).range)/\qL (S.bB V (i+1)).ker:=by{intro i hi;have c2:∀j∈mx 1 i,qC (F H (S.bz V j) (i-j)):=by{intro j hj;rw[mE] at hj;have cx:qC (F X (d9 S.ι V) j):=hX j hj.1 (hj.2.trans hi);refine⟨fun a b=>?_⟩;obtain⟨za,rfl⟩:=aN a;obtain⟨zb,rfl⟩:=aN b;congr 1;apply U;funext g;exact @q8 _ cx _ _};have cu:∀j∈mx 1 i,qL (F H (S.bz V j) (i-j)):=fun j hj=>@mm _ (c2 j hj);obtain⟨b1,b0,c1⟩:=S.bG V i cu;have c0:∏j∈mx 1 i,ol (F H (S.bz V j) (i-j))=1:=by{apply mL;intro j hj;let _:Unique (F H (S.bz V j) (i-j)):=⟨⟨0⟩,fun x=>@q8 _ (c2 j hj) x 0⟩;exact oR};rw[c0] at c1;exact⟨c1,b1,b0⟩};have o:∀i ≤ u,nv (S.bB V (i+1)):=by{intro i hi;obtain⟨c1,b1,b0⟩:=an i hi;have cr:1<=ol (F E V i⧸(S.bB V i).range):=@ot _ ⟨0⟩ b1;have cf:1<=ol (S.bB V (i+1)).ker:=@ot _ ⟨0⟩ b0;have cv:ol (S.bB V (i+1)).ker=1:=by{nlinarith};have cb:qC (S.bB V (i+1)).ker:=Nat.card_eq_one_iff_unique.mp cv |>.1;rw[injective_iff_map_eq_zero];intro x hx;exact qZ qa (@q8 _ cb ⟨x,hx⟩ 0)};have ca:∀i ≤ u,nu (S.bB V i):=by{intro i hi;obtain⟨c1,b1,b0⟩:=an i hi;have cr:1<=ol (F E V i⧸(S.bB V i).range):=@ot _ ⟨0⟩ b1;have cf:1<=ol (S.bB V (i+1)).ker:=@ot _ ⟨0⟩ b0;have cw:ol (F E V i⧸(S.bB V i).range)=1:=by{nlinarith};have cc:qC (F E V i⧸(S.bB V i).range):=Nat.card_eq_one_iff_unique.mp cw |>.1;intro y;have h0:pO (S.bB V i).range y=0:=@q8 _ cc _ 0;rw[pR,pP] at h0;exact h0};refine⟨fun i hi=>⟨?_,ca i hi⟩,o u rI⟩;cases i with|zero=>exact(S.cO V).bU|succ k=>exact o k (by omega)}
lemma de.bV(S:de X E H)(V:ds E)(i:T)(an:∀j ≤ i,qC (F H (S.bz V j) (i-j))):qC (F E V i):=by{have b1:∀j∈my (i+1),qL (F H (S.bz V j) (i-j)):=by{intro j hj;exact @mm _ (an j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))};obtain⟨b0,c0⟩:=S.cE V i b1;have o:∏j∈my (i+1),ol (F H (S.bz V j) (i-j))=1:=by{apply mL;intro j hj;let _:Unique (F H (S.bz V j) (i-j)):=⟨⟨0⟩,fun x=>@q8 _ (an j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) x 0⟩;exact oR};rw[o] at c0;have c1:1<=ol (F E V i):=@ot _ ⟨0⟩ b0;exact(Nat.card_eq_one_iff_unique.mp (by omega)).1}
lemma de.bM(S:de X E H)[qL X](V:ds E)(c0:∀v:V.c,ol X•v=0->v=0)(b1:∀v:V.c,∃w:V.c,ol X•w=v)(i:T):nw (S.bB V i):=by
 have hX:∀j,1<=j->j<=i->qC (F X (d9 S.ι V) j):=by
  intro j hj _
  cases j with
  | zero=>omega
  | succ k=>
   have c2:nw ({toFun:=fun v:V.c=>ol X•v,map_zero':=ro _,map_add':=rp _}:V.c →+ V.c):=⟨(injective_iff_map_eq_zero _).mpr c0,b1⟩;let eX:V.c ≃+ V.c:=ld _ c2;let o:d6 (d9 S.ι V) (d9 S.ι V):={a:=eX.toAddMonoidHom,ms:=fun x v=>(V.smul_nsmul (S.ι x) (ol X) v).symm};let b0:d6 (d9 S.ι V) (d9 S.ι V):={a:=eX.symm.toAddMonoidHom,ms:=fun x v=>eX.injective (by{change eX (eX.symm (V.s (S.ι x) v))=eX (V.s (S.ι x) (eX.symm v));rw[eX.apply_symm_apply];change V.s (S.ι x) v=ol X•V.s (S.ι x) (eX.symm v);rw[<-V.smul_nsmul];exact qZ (V.s (S.ι x)) (eX.apply_symm_apply v).symm})};refine⟨fun a b=>?_⟩;rw[<-rJ];set z:=a-b;have h0:ol X•z=0:=ah (d9 S.ι V) k z;have c1:b7 o (k+1) z=ol X•z:=by{obtain⟨c,hc⟩:=aN z;rw[<-hc];change bv _ (k+1) (bw c)=_;rw[bo,<-rg];rfl}
   have hid:b7 b0 (k+1) (b7 o (k+1) z)=z:=by
    change((b7 b0 (k+1)).comp (b7 o (k+1))) z=z;rw[<-aJ]
    have ca:b0.comp o=bq (d9 S.ι V):=by{change({a:=eX.symm.toAddMonoidHom.comp eX.toAddMonoidHom,ms:=_} :d6 (d9 S.ι V) (d9 S.ι V))=bq _;congr 1;ext v;exact eX.symm_apply_apply v}
    rw[ca,aS];rfl
   rw[<-hid,c1,h0,r8]
 exact(S.bP V i hX).1 i rI
lemma e6{α:Type}{n:T}(op:α->α->α)(j:O (n+1))(x:O (n+1)->α)(l:O n)(h:l.1 < j.1):lR j op x l=x ⟨l.1,by omega⟩:=by{simp only[lR,rW h];rfl}
lemma eD{α:Type}{n:T}(op:α->α->α)(j:O (n+1))(x:O (n+1)->α)(l:O n)(h:l.1=j.1):lR j op x l=op (x ⟨l.1,by omega⟩) (x ⟨l.1+1,by omega⟩):=by{have h1:¬l.1 < j.1:=by{omega};simp only[lR,rX h1,rW h];rfl}
lemma em{α:Type}{n:T}(op:α->α->α)(j:O (n+1))(x:O (n+1)->α)(l:O n)(h:j.1 < l.1):lR j op x l=x ⟨l.1+1,by omega⟩:=by{have h1:¬l.1 < j.1:=by{omega};have h2:¬l.1=j.1:=by{omega};simp only[lR,rX h1,rX h2];rfl}
lemma ix{α:Type}{a m:T}(op:α->α->α)(ha:a<=m)(i:O a)(x:O (m+1)->α)(r:O a):(⟨i.1,by omega⟩:O (m+1)).contractNth op x ⟨r.1,by omega⟩ = i.castSucc.contractNth op (fun t:O (a+1)=>x ⟨t.1,by omega⟩) r:=by{rcases lt_trichotomy r.1 i.1 with o | heq | hgt;{rw[e6 op _ x _ o,e6 op _ _ _ o]};{rw[eD op _ x _ heq,eD op _ _ _ heq]};{rw[em op _ x _ hgt,em op _ _ _ hgt]}}
lemma gR{α:Type}{a b m:T}(op:α->α->α)(hm:a+b=m)(i:O a)(x:O (m+1)->α)(s:O b):(⟨i.1,by omega⟩:O (m+1)).contractNth op x ⟨a+s.1,by omega⟩ = x ⟨a+1+s.1,by omega⟩:=by{rw[em op _ x _ (by show i.1 < a+s.1;omega)];congr 1;apply lU;dsimp;omega}
lemma gT{α:Type}{a b m:T}(op:α->α->α)(hm:a+b=m)(k:O (b+1))(x:O (m+1)->α)(r:O a):(⟨a+k.1,by omega⟩:O (m+1)).contractNth op x ⟨r.1,by omega⟩ = x ⟨r.1,by omega⟩:=by{rw[e6 op _ x _ (by show r.1 < a+k.1;omega)]}
lemma gS{α:Type}{a b m:T}(op:α->α->α)(hm:a+b=m)(k:O (b+1))(x:O (m+1)->α)(s:O b):(⟨a+k.1,by omega⟩:O (m+1)).contractNth op x ⟨a+s.1,by omega⟩ = lR k op (fun t:O (b+1)=>x ⟨a+t.1,by omega⟩) s:=by
 rcases lt_trichotomy s.1 k.1 with S | heq | hgt;{rw[e6 op _ x _ (by show a+s.1 < a+k.1;omega),e6 op _ _ _ S]}
 {rw[eD op _ x _ (by show a+s.1=a+k.1;omega),eD op _ _ _ heq]
  have o:(⟨a+s.1+1,by omega⟩:O (m+1))=⟨a+(s.1+1),by omega⟩:=by{apply lU;dsimp;omega}
  rw[o]}
 {rw[em op _ x _ (by show a+k.1 < a+s.1;omega),em op _ _ _ hgt]
  have o:(⟨a+s.1+1,by omega⟩:O (m+1))=⟨a+(s.1+1),by omega⟩:=by{apply lU;dsimp;omega}
  rw[o]}
def e9{G R:Type}[J G][qF R]{a b:T}(f:(O a->G)->R)(g:(O b->G)->R):(O (a+b)->G)->R:=fun x=>f (fun i=>x ⟨i.1,by omega⟩)*g (fun j=>x ⟨a+j.1,by omega⟩)
lemma fo{G R:Type}[J G][qF R](a b m:T)(hm:a+b=m)(f:(O a->G)->R)(g:(O b->G)->R)(x:O (m+1)->G):(d1 G (L G R)).d m (fun y=>f (fun i=>y ⟨i.1,by omega⟩)*g (fun j=>y ⟨a+j.1,by omega⟩)) x =(d1 G (L G R)).d a f (fun i=>x ⟨i.1,by omega⟩) *g (fun j=>x ⟨a+1+j.1,by omega⟩) +(-1:I)^a•(f (fun i=>x ⟨i.1,by omega⟩) *
   (d1 G (L G R)).d b g (fun j=>x ⟨a+j.1,by omega⟩)):=by
 change(f (fun i=>x ⟨i.1+1,by omega⟩)*g (fun j=>x ⟨a+j.1+1,by omega⟩)) +∑j:O (m+1),(-1:I)^(j.val+1)•(f (fun i=>lR j (·*·) x ⟨i.1,by omega⟩) *g (fun l=>lR j (·*·) x ⟨a+l.1,by omega⟩)) =(f (fun i=>x ⟨i.1+1,by omega⟩) +∑j:O (a+1),(-1:I)^(j.val+1)•f (lR j (·*·) (fun t:O (a+1)=>x ⟨t.1,by omega⟩))) *g (fun j=>x ⟨a+1+j.1,by omega⟩) +(-1:I)^a•(f (fun i=>x ⟨i.1,by omega⟩) *(g (fun j=>x ⟨a+(j.1+1),by omega⟩) +∑k:O (b+1),(-1:I)^(k.val+1)•g (lR k (·*·) (fun t:O (b+1)=>x ⟨a+t.1,by omega⟩))))
 have o :∑j:O (m+1),(-1:I)^(j.val+1)•(f (fun i=>lR j (·*·) x ⟨i.1,by omega⟩) *g (fun l=>lR j (·*·) x ⟨a+l.1,by omega⟩)) =(∑i:O a,(-1:I)^(i.val+1)•(f (fun r=>(⟨i.1,by omega⟩:O (m+1)).contractNth (·*·) x ⟨r.1,by omega⟩) *g (fun s=>(⟨i.1,by omega⟩:O (m+1)).contractNth (·*·) x ⟨a+s.1,by omega⟩))) +(∑k:O (b+1),(-1:I)^((a+k.val)+1)•(f (fun r=>(⟨a+k.1,by omega⟩:O (m+1)).contractNth (·*·) x ⟨r.1,by omega⟩) *g (fun s=>(⟨a+k.1,by omega⟩:O (m+1)).contractNth (·*·) x ⟨a+s.1,by omega⟩))):=by{have heq:m+1=a+(b+1):=by{omega};rw[<-lN (finCongr heq.symm)];rw[mc];rfl}
 rw[o]
 have b1 :(∑i:O a,(-1:I)^(i.val+1)•(f (fun r=>(⟨i.1,by omega⟩:O (m+1)).contractNth (·*·) x ⟨r.1,by omega⟩) *g (fun s=>(⟨i.1,by omega⟩:O (m+1)).contractNth (·*·) x ⟨a+s.1,by omega⟩))) =(∑i:O a,(-1:I)^(i.val+1)•f (i.castSucc.contractNth (·*·) (fun t:O (a+1)=>x ⟨t.1,by omega⟩))) *g (fun j=>x ⟨a+1+j.1,by omega⟩):=by
  rw[mS]
  refine mn rfl fun i _=>?_
  have hp:(fun r:O a=>(⟨i.1,by omega⟩:O (m+1)).contractNth (·*·) x ⟨r.1,by omega⟩) =i.castSucc.contractNth (·*·) (fun t:O (a+1)=>x ⟨t.1,by omega⟩):=funext fun r=>ix (·*·) (by omega) i x r
  have hs:(fun s:O b=>(⟨i.1,by omega⟩:O (m+1)).contractNth (·*·) x ⟨a+s.1,by omega⟩) =(fun s:O b=>x ⟨a+1+s.1,by omega⟩):=funext fun s=>gR (·*·) hm i x s
  rw[hp,hs,smul_mul_assoc]
 have b0 :(∑k:O (b+1),(-1:I)^((a+k.val)+1)•(f (fun r=>(⟨a+k.1,by omega⟩:O (m+1)).contractNth (·*·) x ⟨r.1,by omega⟩) *g (fun s=>(⟨a+k.1,by omega⟩:O (m+1)).contractNth (·*·) x ⟨a+s.1,by omega⟩))) =(-1:I)^a•(f (fun i=>x ⟨i.1,by omega⟩) *∑k:O (b+1),(-1:I)^(k.val+1)•g (lR k (·*·) (fun t:O (b+1)=>x ⟨a+t.1,by omega⟩))):=by
  rw[mC,mD]
  refine mn rfl fun k _=>?_
  have hp:(fun r:O a=>(⟨a+k.1,by omega⟩:O (m+1)).contractNth (·*·) x ⟨r.1,by omega⟩) =(fun r:O a=>x ⟨r.1,by omega⟩):=funext fun r=>gT (·*·) hm k x r
  have hs:(fun s:O b=>(⟨a+k.1,by omega⟩:O (m+1)).contractNth (·*·) x ⟨a+s.1,by omega⟩) =lR k (·*·) (fun t:O (b+1)=>x ⟨a+t.1,by omega⟩):=funext fun s=>gS (·*·) hm k x s
  rw[hp,hs,mul_smul_comm,<-s9];congr 1
  rw[show a+k.val+1=a+(k.val+1) by omega,rH]
 have c0 :(m3 a).contractNth (·*·) (fun t:O (a+1)=>x ⟨t.1,by omega⟩) =(fun r:O a=>x ⟨r.1,by omega⟩):=by{funext r;rw[e6 (·*·) _ _ _ r.2]}
 have cf:(fun j:O b=>x ⟨a+j.1+1,by omega⟩)=(fun j:O b=>x ⟨a+1+j.1,by omega⟩):=by{funext j;congr 1;apply lU;dsimp;omega}
 have cc:(fun j:O b=>x ⟨a+(j.1+1),by omega⟩)=(fun j:O b=>x ⟨a+1+j.1,by omega⟩):=by{funext j;congr 1;apply lU;dsimp;omega}
 have c1 :∑j:O (a+1),(-1:I)^(j.val+1)•f (lR j (·*·) (fun t:O (a+1)=>x ⟨t.1,by omega⟩)) =(∑i:O a,(-1:I)^(i.val+1)•f (i.castSucc.contractNth (·*·) (fun t:O (a+1)=>x ⟨t.1,by omega⟩))) +(-1:I)^(a+1)•f (fun r:O a=>x ⟨r.1,by omega⟩):=by{rw[m8,c0];rfl}
 rw[b1,b0,cf,cc,c1];simp only[sn,sl,rp,smul_mul_assoc]
 have an :(-1:I)^(a+1)•(f (fun i=>x ⟨i.1,by omega⟩)*g (fun j=>x ⟨a+1+j.1,by omega⟩)) +(-1:I)^a•(f (fun i=>x ⟨i.1,by omega⟩)*g (fun j=>x ⟨a+1+j.1,by omega⟩))=0:=by{rw[<-s8,rF];have : (-1:I)^a * -1+(-1:I)^a=0:=by{ring};rw[this,zero_zsmul]}
 have S :f (fun i=>x ⟨i.1+1,by omega⟩)*g (fun j=>x ⟨a+1+j.1,by omega⟩) +((∑i:O a,(-1:I)^(i.val+1)•f (i.castSucc.contractNth (·*·) (fun t:O (a+1)=>x ⟨t.1,by omega⟩))) *g (fun j=>x ⟨a+1+j.1,by omega⟩) +(-1:I)^a•(f (fun i=>x ⟨i.1,by omega⟩) *∑k:O (b+1),(-1:I)^(k.val+1)•g (lR k (·*·) (fun t:O (b+1)=>x ⟨a+t.1,by omega⟩)))) +((-1:I)^(a+1)•(f (fun i=>x ⟨i.1,by omega⟩)*g (fun j=>x ⟨a+1+j.1,by omega⟩)) +(-1:I)^a•(f (fun i=>x ⟨i.1,by omega⟩)*g (fun j=>x ⟨a+1+j.1,by omega⟩))) =f (fun i=>x ⟨i.1+1,by omega⟩)*g (fun j=>x ⟨a+1+j.1,by omega⟩) +((∑i:O a,(-1:I)^(i.val+1)•f (i.castSucc.contractNth (·*·) (fun t:O (a+1)=>x ⟨t.1,by omega⟩))) *g (fun j=>x ⟨a+1+j.1,by omega⟩) +(-1:I)^(a+1)•(f (fun i=>x ⟨i.1,by omega⟩)*g (fun j=>x ⟨a+1+j.1,by omega⟩))) +((-1:I)^a•(f (fun i=>x ⟨i.1,by omega⟩)*g (fun j=>x ⟨a+1+j.1,by omega⟩)) +(-1:I)^a•(f (fun i=>x ⟨i.1,by omega⟩) *∑k:O (b+1),(-1:I)^(k.val+1)•g (lR k (·*·) (fun t:O (b+1)=>x ⟨a+t.1,by omega⟩)))):=by abel
 rw[an,rj] at S;exact S
def be{G R:Type}[J G][qF R](r:R)(n:T):F G (L G R) n →+ F G (L G R) n:=b7
 {a:=
   {toFun:=fun x=>r*x,map_zero':=rM r,map_add':=sl r},
  ms:=fun _ _=>rfl} n
instance kE{G R:Type}[J G][qF R](n:T):qR R (F G (L G R) n) where
 smul r z:=be r n z
 one_smul z:=by{obtain⟨c,rfl⟩:=aN z;change bw _=_;congr 1;apply U;funext g;exact rL (c.1 g)}
 mul_smul r s z:=by{obtain⟨c,rfl⟩:=aN z;change bw _=bw _;congr 1;apply U;funext g;exact ry r s (c.1 g)}
 smul_zero r:=r8 (be r n)
 smul_add r x y:=r7 (be r n) x y
 add_smul r s z:=by{obtain⟨c,rfl⟩:=aN z;change bw _=bw _+bw _;rw[<-r7];congr 1;apply U;funext g;exact sn r s (c.1 g)}
 zero_smul z:=by{obtain⟨c,rfl⟩:=aN z;change bw _=0;rw[<-r8 (bw:dW (d1 G (L G R)) n →+ F G (L G R) n)];congr 1;apply U;funext g;exact rN (c.1 g)}
lemma b8{G R:Type}[J G][qF R]{n:T}(r:R)(c:dW (d1 G (L G R)) n):r•bw c =bw ⟨((dd (oc G)
 (
 {a:={toFun:=fun x=>r*x,map_zero':=rM r,map_add':=sl r},
  ms:=fun _ _=>rfl}:d6 (L G R) (L G R))).f n) c.1,by
 change(d1 G (L G R)).d n _=0
 rw[(dd (oc G) ({a:={toFun:=fun x=>r*x,map_zero':=rM r,map_add':=sl r},ms:=fun _ _=>rfl}:d6 (L G R) (L G R))).comm n c.1,c.2,r8]⟩:=rfl
lemma eS{G R:Type}[J G][qF R]{a b:T}(f:dW (d1 G (L G R)) a)(g:dW (d1 G (L G R)) b):(d1 G (L G R)).d (a+b) (e9 (R:=R) f.1 g.1)=0:=by{funext x;have h:=fo (R:=R) a b (a+b) rfl f.1 g.1 x;have S:∀y,(d1 G (L G R)).d a f.1 y=0:=fun y=>r0 f.2 y;have o:∀y,(d1 G (L G R)).d b g.1 y=0:=fun y=>r0 g.2 y;change(d1 G (L G R)).d (a+b) (e9 (R:=R) f.1 g.1) x=0;unfold e9;rw[h,S,o];simp}
lemma ij{G R:Type}[J G][qF R]{a b:T}(f:dW (d1 G (L G R)) a)(hf:f∈eR (d1 G (L G R)) a)(g:dW (d1 G (L G R)) b):(⟨e9 f.1 g.1,eS f g⟩:dW (d1 G (L G R)) (a+b))∈ eR (d1 G (L G R)) (a+b):=by
 have S:∀y,(d1 G (L G R)).d b g.1 y=0:=fun y=>r0 g.2 y
 cases a with
 | zero=>
  change f=0 at hf;have h0:(⟨e9 f.1 g.1,eS f g⟩ :dW (d1 G (L G R)) (0+b))=0:=by{apply U;funext x;have an:∀t,f.1 t=0:=fun t=>r0 (qZ qa hf) t;change f.1 _*g.1 _=0;rw[an,rN]};rw[h0];exact lz _
 | succ a'=>
  obtain⟨u,hu⟩:=hf;have o:∀y,(d1 G (L G R)).d a' u y=f.1 y:=fun y=>r0 (qZ qa hu) y
  cases b with
  | zero=>
   refine⟨fun(y:O a'->G)=>u (fun i=>y ⟨i.1,by omega⟩)*g.1 (fun j=>y ⟨a'+j.1,by omega⟩),?_⟩
   apply U;funext x;have h:=fo a' 0 a' rfl u g.1 x;change(d1 G (L G R)).d a' _ x=_;rw[h,o,S];simp[e9]
  | succ b'=>
   refine⟨fun(y:O ((a'+1)+b')->G)=>u (fun i=>y ⟨i.1,by omega⟩)*g.1 (fun j=>y ⟨a'+j.1,by omega⟩),?_⟩
   apply U;funext x;have h:=fo a' (b'+1) ((a'+1)+b') (by omega) u g.1 x;change(d1 G (L G R)).d ((a'+1)+b') _ x=_;rw[h,o,S];simp[e9]
lemma i4{G R:Type}[J G][qF R]{a b:T}(f:dW (d1 G (L G R)) a)(g:dW (d1 G (L G R)) b)(hg:g∈eR (d1 G (L G R)) b):(⟨e9 f.1 g.1,eS f g⟩:dW (d1 G (L G R)) (a+b))∈ eR (d1 G (L G R)) (a+b):=by
 have c0:∀y,(d1 G (L G R)).d a f.1 y=0:=fun y=>r0 f.2 y
 cases b with
 | zero=>
  change g=0 at hg;have h0:(⟨e9 f.1 g.1,eS f g⟩ :dW (d1 G (L G R)) (a+0))=0:=by{apply U;funext x;have b0:∀t,g.1 t=0:=fun t=>r0 (qZ qa hg) t;change f.1 _*g.1 _=0;rw[b0,rM]};rw[h0];exact lz _
 | succ b'=>
  obtain⟨v,hv⟩:=hg;have S:∀y,(d1 G (L G R)).d b' v y=g.1 y:=fun y=>r0 (qZ qa hv) y
  let w:(d1 G (L G R)).obj (a+b'):=fun(y:O (a+b')->G)=>(f.1 (fun i=>y ⟨i.1,by omega⟩):R)*(v (fun j=>y ⟨a+j.1,by omega⟩):R)
  refine⟨(-1:I)^a•w,?_⟩;apply U;funext x;have o:=r0 (rh ((d1 G (L G R)).d (a+b')) ((-1:I)^a) w) x;change(d1 G (L G R)).d (a+b') ((-1:I)^a•w) x=e9 (R:=R) f.1 g.1 x;rw[o];change(-1:I)^a•(d1 G (L G R)).d (a+b') w x=e9 (R:=R) f.1 g.1 x;rw[fo (R:=R) a b' (a+b') rfl f.1 v x,c0,S];simp only[rN,ri,<-s9,<-pow_two];have an:((-1:I)^a)^2=1:=by{rw[<-se,rz,se];norm_num};rw[an,rQ];rfl
def aE{G R:Type}[J G][qF R]{a b:T}(f:dW (d1 G (L G R)) a):F G (L G R) b →+ F G (L G R) (a+b):=pT (eR (d1 G (L G R)) b)
 {toFun:=fun g=>bw (⟨e9 (R:=R) f.1 g.1,eS f g⟩ :dW (d1 G (L G R)) (a+b)),
  map_zero':=by
   have h0:(⟨e9 (R:=R) f.1 (0:dW (d1 G (L G R)) b).1,
     eS f 0⟩:dW (d1 G (L G R)) (a+b))=0:=by
    apply U;funext t;change f.1 _*(0:R)=0;exact rM _
   rw[h0,r8],
  map_add':=fun g₁ g₂=>by{rw[<-r7];congr 1;apply U;funext t;exact sl _ _ _}}
 (fun g o=>(pP _).mpr (i4 f g o))
def bu{G R:Type}[J G][qF R]{a b:T}(x:F G (L G R) a)(y:F G (L G R) b):F G (L G R) (a+b):=pT (eR (d1 G (L G R)) a)
 {toFun:=fun f=>aE f y,
  map_zero':=by
   obtain⟨g,rfl⟩:=aN y;change bw _=0
   have h0:(⟨e9 (R:=R) (0:dW (d1 G (L G R)) a).1 g.1,
     eS 0 g⟩:dW (d1 G (L G R)) (a+b))=0:=by
    apply U;funext t;change(0:R)*g.1 _=0;exact rN _
   rw[h0,r8],
  map_add':=fun f₁ f₂=>by{obtain⟨g,rfl⟩:=aN y;change bw _=bw _+bw _;rw[<-r7];congr 1;apply U;funext t;exact sn _ _ _}}
 (fun f o=>by{obtain⟨g,rfl⟩:=aN y;exact(pP _).mpr (ij f o g)}) x
lemma bn{G R:Type}[J G][qF R]{a b:T}(f:dW (d1 G (L G R)) a)(g:dW (d1 G (L G R)) b):bu (bw f) (bw g)=bw ⟨e9 f.1 g.1,eS f g⟩:=rfl
lemma aK{G R:Type}[J G][qF R]{a b:T}(y:F G (L G R) b):bu (0:F G (L G R) a) y=0:=r8 _
lemma aP{G R:Type}[J G][qF R]{a b:T}(S o:F G (L G R) a)(y:F G (L G R) b):bu (S+o) y=bu S y+bu o y:=r7 _ S o
lemma aD{G R:Type}[J G][qF R]{a b:T}(x:F G (L G R) a):bu x (0:F G (L G R) b)=0:=by{obtain⟨f,rfl⟩:=aN x;exact r8 (aE f)}
lemma aH{G R:Type}[J G][qF R]{a b:T}(x:F G (L G R) a)(S o:F G (L G R) b):bu x (S+o)=bu x S+bu x o:=by{obtain⟨f,rfl⟩:=aN x;exact r7 (aE f) S o}
lemma aI{G R:Type}[J G][qF R]{a b:T}(r:R)(x:F G (L G R) a)(y:F G (L G R) b):bu (r•x) y=r•bu x y:=by{obtain⟨f,rfl⟩:=aN x;obtain⟨g,rfl⟩:=aN y;rw[b8,bn,bn,b8];congr 1;apply U;funext t;exact ry r _ _}
lemma aA{G R:Type}[J G][qF R]{a b:T}(r:R)(x:F G (L G R) a)(y:F G (L G R) b):bu x (r•y)=r•bu x y:=by{obtain⟨f,rfl⟩:=aN x;obtain⟨g,rfl⟩:=aN y;rw[b8,bn,bn,b8];congr 1;apply U;funext t;change f.1 _*(r*g.1 _)=r*(f.1 _*g.1 _);simp only[MonoidHom.coe_id,Function.id_comp];ring}
lemma aQ{G₁ G₂ R:Type}[J G₁][J G₂][qF R](φ:G₁ →* G₂){a b:T}(x:F G₂ (L G₂ R) a)(y:F G₂ (L G₂ R) b):b5 φ (L G₂ R) (a+b) (bu x y) = bu (b5 φ (L G₂ R) a x) (b5 φ (L G₂ R) b y):=by{obtain⟨f,rfl⟩:=aN x;obtain⟨g,rfl⟩:=aN y;rfl}
lemma aL{G₁ G₂ R:Type}[J G₁][J G₂][qF R](φ:G₁ →* G₂)(n:T)(r:R)(x:F G₂ (L G₂ R) n):b5 φ (L G₂ R) n (r•x)=r•b5 φ (L G₂ R) n x:=by{obtain⟨f,rfl⟩:=aN x;rfl}
lemma ad{G R S:Type}[J G][qF R][qF S](ψ:R →+* S){a b:T}(x:F G (L G R) a)(y:F G (L G R) b):b7 ({a:=ψ.toAddMonoidHom,ms:=fun _ _=>rfl} :d6 (L G R) (L G S)) (a+b) (bu x y) =bu
  (b7 ({a:=ψ.toAddMonoidHom,ms:=fun _ _=>rfl} :d6 (L G R) (L G S)) a x)
  (b7 ({a:=ψ.toAddMonoidHom,ms:=fun _ _=>rfl} :
   d6 (L G R) (L G S)) b y):=by
 obtain⟨f,rfl⟩:=aN x;obtain⟨g,rfl⟩:=aN y;change bw _=bw _;congr 1;apply U;funext t;exact r9 ψ _ _
lemma a9{G R:Type}[J G][qF R]{a:T}(x:F G (L G R) a)(y:F G (L G R) 0):bu x y=(b9 G (L G R) y).1•x:=by
 obtain⟨f,rfl⟩:=aN x;obtain⟨g,rfl⟩:=aN y;rw[bn,b8];congr 1;apply U;funext t
 change f.1 (fun i=>t ⟨i.1,by omega⟩)*g.1 (fun j=>t ⟨a+j.1,by omega⟩) =g.1 lS*f.1 t
 have h1:(fun i:O a=>t ⟨i.1,by omega⟩)=t:=funext fun i=>rfl
 have h2:(fun j:O 0=>t ⟨a+j.1,by omega⟩)=lS:=funext fun j=>lS j
 rw[h1,h2,rz]
lemma aF{G₁ G₂ R:Type}[J G₁][J G₂][qF R](φ:G₁ →* G₂)(y:F G₂ (L G₂ R) 0):(b9 G₁ (L G₁ R) (b5 φ (L G₂ R) 0 y)).1 = (b9 G₂ (L G₂ R) y).1:=by{obtain⟨g,rfl⟩:=aN y;change g.1 (φ ∘ lS)=_;exact qZ g.1 (funext fun i=>lS i)}
def bs(G:Type)[J G](p:T)[sv p]:eE (sy G p) (sw G p) (sw G p):=let e:W p ≃+ W (p^1):=by rw[rE]
 let o:=bf G p 1
 {i:={a:=o.i.a.comp e.toAddMonoidHom,ms:=fun _ _=>rfl},p:=o.p,i_inj:=o.i_inj.comp e.injective,p_surj:=o.p_surj,
  exact:=fun y=>by
   rw[o.exact y];constructor
   {rintro⟨a,rfl⟩
    exact⟨e.symm a,by simp⟩}
   {rintro⟨a,rfl⟩;exact⟨e a,rfl⟩}}
def bd(G:Type)[J G](p:T)[sv p]:sx G p 1 →+ sA G p 2:=(bs G p).bO 1
lemma ar{G₁ G₂:Type}[J G₁][J G₂](p:T)[sv p](φ:G₁ →* G₂)(z:F G₂ (L G₂ (Tp p)) 1):b5 φ (L G₂ (W p)) 2 (bd G₂ p z) = bd G₁ p (b5 φ (L G₂ (Tp p)) 1 z):=by{let S₁:=bs G₁ p;let S₂:=bs G₂ p;have o:=(S₂.bA).bR S₁.bA (dd φ (bq (L G₁ (W p)))) (dd φ (bq (L G₁ (Tp p)))) (dd φ (bq (L G₁ (Tp p)))) (fun _ _=>rfl) (fun _ _=>rfl) 1;exact o z}
inductive dn (G:Type) [J G] (p:T) [sv p] :
  ∀n,sA G p n->Prop
 | deg0 (x:sA G p 0):dn G p 0 x
 | deg1 (x:sA G p 1):dn G p 1 x
 | deg2 (z:sx G p 1):dn G p 2 (bd G p z)
 | add {n} {x y}:dn G p n x->dn G p n y->dn G p n (x+y)
 | cup {a b} {x y}:dn G p a x->dn G p b y->dn G p (a+b) (bu x y)
lemma dn.zero{G:Type}[J G](p:T)[sv p](n:T):dn G p n 0:=by{induction n with|zero=>exact dn.deg0 0|succ m o=>{have h0:(0:sA G p (m+1)) =bu (0:sA G p m) (0:sA G p 1):=(aK _).symm;rw[h0];exact dn.cup o (dn.deg1 0)}}
lemma dn.cH{G₁ G₂:Type}[J G₁][J G₂](p:T)[sv p](φ:G₁ →* G₂){n:T}{x:F G₂ (L G₂ (W p)) n}(hx:dn G₂ p n x):dn G₁ p n (b5 φ (L G₂ (W p)) n x):=by{induction hx with|deg0 x=>exact dn.deg0 _|deg1 x=>exact dn.deg1 _|deg2 z=>{rw[ar];exact dn.deg2 _}|add _ _ S o=>{rw[r7];exact dn.add S o}|cup _ _ S o=>{rw[aQ];exact dn.cup S o}}
lemma dn.of_subsingleton{G:Type}[J G][qC G](p:T)[sv p](n:T)(x:sA G p n):dn G p n x:=by{cases n with|zero=>exact dn.deg0 x|succ m=>{have o:ol G=1:=Nat.card_eq_one_iff_unique.mpr ⟨r4,⟨1⟩⟩;have h0:x=0:=by{have h1:=ah (sy G p) m x;rwa[o,rs] at h1};rw[h0];exact dn.zero p (m+1)}}
abbrev d7(G k o:Type)[qF k]:Type:=(G×o) →₀ k
def d5{G k o:Type}[J G][qF k](g:G):d7 G k o →ₗ[k] d7 G k o:=nc k k (fun p:G×o=>(g*p.1,p.2))
@[simp]
lemma df{G k o:Type}[J G][qF k](g h:G)(b:o)(c:k):d5 g (C (h,b) c)=C (g*h,b) c:=by simp[d5,nj,nb]
lemma dr{G k o:Type}[J G][qF k](x:d7 G k o):d5 (1:G) x=x:=by induction x using n5 with|zero=>simp|add x y hx hy=>rw[r7,hx,hy]|single p c=>rw[df,rL]
lemma dY{G k o:Type}[J G][qF k](g h:G)(x:d7 G k o):d5 (g*h) x=d5 g (d5 h x):=by induction x using n5 with|zero=>simp|add x y hx hy=>rw[r7,r7,r7,hx,hy]|single p c=>rw[df,df,df,ry]
def dq{G k o M:Type}[J G][qF k][qP M][qR k M](S:G->M →ₗ[k] M)(f:o->M):d7 G k o →ₗ[k] M:=n8 k (fun p:G×o=>S p.1 (f p.2))
@[simp]
lemma d8{G k o M:Type}[J G][qF k][qP M][qR k M](S:G->M →ₗ[k] M)(f:o->M)(g:G)(b:o)(c:k):dq S f (C (g,b) c)=c•S g (f b):=by simp[dq,n7]
lemma dC{G k o M:Type}[J G][qF k][qP M][qR k M](S:G->M →ₗ[k] M)(an:∀g h v,S (g*h) v=S g (S h v))(f:o->M)(g:G)(x:d7 G k o):dq S f (d5 g x)=S g (dq S f x):=by{induction x using n5 with|zero=>simp|add x y hx hy=>rw[r7,r7,r7,r7,hx,hy]|single p c=>{rw[df,d8,d8,rf,an]}}
lemma ei{G k o M:Type}[J G][qF k][qP M][qR k M](an:G->M →ₗ[k] M)(φ ψ:d7 G k o →ₗ[k] M)(b1:∀g x,φ (d5 g x)=an g (φ x))(b0:∀g x,ψ (d5 g x)=an g (ψ x))(S:∀b:o,φ (C (1,b) 1)=ψ (C (1,b) 1)):φ=ψ:=by{ext p;rcases p with ⟨g,b⟩;change φ (C (g,b) (1:k))=ψ (C (g,b) (1:k));have hs:(C (g,b) (1:k):d7 G k o) =d5 g (C (1,b) (1:k)):=by{rw[df,rK]};rw[hs,b1,b0,S]}
def d4{G k o:Type}[J G][qF k](f:o->k):d7 G k o →ₗ[k] k:=n8 k (fun p:G×o=>f p.2)
@[simp]
lemma d3{G k o:Type}[J G][qF k](f:o->k)(g:G)(b:o)(c:k):d4 f (C (g,b) c)=c*f b:=by simp[d4,n7]
lemma gb{G k o:Type}[J G][qF k](x:d7 G k o):d4 (0:o->k) x=0:=by{induction x using n5 with|zero=>simp|add x y hx hy=>rw[r7,hx,hy,rj]|single p c=>rw[d3];simp}
lemma fn{G k o:Type}[J G][qF k](α S:o->k)(x:d7 G k o):d4 (α+S) x=d4 α x+d4 S x:=by{induction x using n5 with|zero=>simp|add x y hx hy=>rw[r7,r7,r7,hx,hy];abel|single p c=>rw[d3,d3,d3,py,sl]}
lemma dZ{G k o:Type}[J G][qF k](f:o->k)(g:G)(x:d7 G k o):d4 f (d5 g x)=d4 f x:=by induction x using n5 with|zero=>simp|add x y hx hy=>rw[r7,r7,r7,hx,hy]|single p c=>rw[df,d3,d3]
lemma e3{G k o S:Type}[J G][qF k](φ:d7 G k o →ₗ[k] d7 G k S)(an:∀g x,φ (d5 g x)=d5 g (φ x))(α:S->k)(x:d7 G k o):d4 α (φ x)=d4 (fun b=>d4 α (φ (C (1,b) 1))) x:=by{induction x using n5 with|zero=>simp|add x y hx hy=>rw[r7,r7,r7,hx,hy]|single p c=>{rcases p with ⟨g,b⟩;have hs:(C (g,b) c:d7 G k o) =c•d5 g (C (1,b) (1:k)):=by{rw[df,rK,n6,rT,rK]};rw[hs,rf,rf,an,dZ,rf,dZ,d3,rL]}}
structure es(G k:Type)[J G][qF k] where
 basis:T->Type
 d:∀n,d7 G k (basis (n+1)) →ₗ[k] d7 G k (basis n)
 bW:∀n (g:G) x,d n (d5 g x)=d5 g (d n x)
 c3:∀n x,d n (d (n+1) x)=0
 aug:d7 G k (basis 0) →ₗ[k] k
 cs:∀(g:G) x,aug (d5 g x)=aug x
 cG:∀x,aug (d 0 x)=0
 cq:∃x₀:d7 G k (basis 0),aug x₀=1
 cl:∀x,aug x=0->∃y,d 0 y=x
 ce:∀n x,d n x=0->∃y,d (n+1) y=x
structure dz{G k:Type}[J G][qF k](P Q:es G k) where
 f:∀n,d7 G k (P.basis n) →ₗ[k] d7 G k (Q.basis n)
 bZ:∀n (g:G) x,f n (d5 g x)=d5 g (f n x)
 comm:∀n x,Q.d n (f (n+1) x)=f n (P.d n x)
 c8:∀x,Q.aug (f 0 x)=P.aug x
def dz.id{G k:Type}[J G][qF k](P:es G k):dz P P where
 f _:=nU
 bZ _ _ _:=rfl
 comm _ _:=rfl
 c8 _:=rfl
def dz.comp{G k:Type}[J G][qF k]{P Q R:es G k}(g:dz Q R)(f:dz P Q):dz P R where
 f n:=(g.f n).comp (f.f n)
 bZ n x v:=by simp[f.bZ,g.bZ]
 comm n v:=by simp[g.comm,f.comm]
 c8 v:=by simp[g.c8,f.c8]
structure gF{G k:Type}[J G][qF k]{P Q:es G k}
  (f₁ f₂:dz P Q) where
 s:∀n,d7 G k (P.basis n) →ₗ[k] d7 G k (Q.basis (n+1))
 cQ:∀n (g:G) x,s n (d5 g x)=d5 g (s n x)
 cL:∀x,Q.d 0 (s 0 x)=f₁.f 0 x-f₂.f 0 x
 cM:∀n x,Q.d (n+1) (s (n+1) x)+s n (P.d n x)=f₁.f (n+1) x-f₂.f (n+1) x
def er{G k:Type}[J G][qF k](P Q:es G k):∀n, {p:d7 G k (P.basis n) →ₗ[k] d7 G k (Q.basis n) //
  ∀g x,p (d5 g x)=d5 g (p x)}:=
 pf (⟨dq d5 (fun b=>P.aug (C (1,b) 1)•Q.cq.choose),dC d5 dY _⟩) (fun n o=>
  ⟨dq d5 (fun b=>
    @dite _ (∃y,Q.d n y=o.1 (P.d n (C (1,b) 1))) (lE _) (fun h=>h.choose) (fun _=>0)),
   dC d5 dY _⟩)
lemma iW{G k:Type}[J G][qF k](P Q:es G k):(er P Q 0).1 =dq d5 (fun b=>P.aug (C (1,b) 1)•Q.cq.choose):=rfl
lemma gO{G k:Type}[J G][qF k](P Q:es G k)(n:T):(er P Q (n+1)).1 =dq d5 (fun b=>@dite _ (∃y,Q.d n y=(er P Q n).1 (P.d n (C (1,b) 1))) (lE _) (fun h=>h.choose) (fun _=>0)):=rfl
lemma az{G k:Type}[J G][qF k](P Q:es G k):Nonempty (dz P Q):=by
 let f:∀n,d7 G k (P.basis n) →ₗ[k] d7 G k (Q.basis n):=fun n=>(er P Q n).1;have heq:∀n g x,f n (d5 g x)=d5 g (f n x):=fun n=>(er P Q n).2;have an:∀x,Q.aug (f 0 x)=P.aug x:=by{intro x;have S:Q.aug.comp (f 0)=P.aug:=ei (fun _=>nU) (Q.aug.comp (f 0)) P.aug (fun g v=>by{simp[heq 0,Q.cs]}) (fun g v=>P.cs g v) (fun b=>by{show Q.aug ((er P Q 0).1 (C (1,b) 1))=_;rw[iW,d8,rq,dr,rf,Q.cq.choose_spec,rT,rK]});exact lF S x}
 have b0:∀n x,Q.d n (f (n+1) x)=f n (P.d n x):=by{intro n;induction n with|zero=>{intro x;have S:(Q.d 0).comp (f 1)=(f 0).comp (P.d 0):=ei d5 ((Q.d 0).comp (f 1)) ((f 0).comp (P.d 0)) (fun g v=>by{simp[heq 1,Q.bW]}) (fun g v=>by{simp[P.bW,heq 0]}) (fun b=>by{have o:∃y,Q.d 0 y=(er P Q 0).1 (P.d 0 (C (1,b) 1)):=by{apply Q.cl;exact(an _).trans (P.cG _)};show Q.d 0 ((er P Q 1).1 (C (1,b) 1))=_;rw[gO,d8,rq,dr,rU o];exact o.choose_spec});exact lF S x}|succ m ih=>{intro x;have S:(Q.d (m+1)).comp (f (m+2))=(f (m+1)).comp (P.d (m+1)):=ei d5 ((Q.d (m+1)).comp (f (m+2))) ((f (m+1)).comp (P.d (m+1))) (fun g v=>by{simp[heq (m+2),Q.bW]}) (fun g v=>by{simp[P.bW,heq (m+1)]}) (fun b=>by{have o:∃y,Q.d (m+1) y =(er P Q (m+1)).1 (P.d (m+1) (C (1,b) 1)):=by{apply Q.ce m;rw[ih,P.c3,r8]};show Q.d (m+1) ((er P Q (m+2)).1 (C (1,b) 1))=_;rw[gO,d8,rq,dr,rU o];exact o.choose_spec});exact lF S x}}
 exact⟨{f:=f,bZ:=heq,comm:=b0,c8:=an}⟩
def dD{G k:Type}[J G][qF k]{P Q:es G k}(f₁ f₂:dz P Q):∀n, {s:d7 G k (P.basis n) →ₗ[k] d7 G k (Q.basis (n+1)) //
   ∀g x,s (d5 g x)=d5 g (s x)}:=
 pf (⟨dq d5 (fun b=>
    @dite _ (∃y,Q.d 0 y =f₁.f 0 (C (1,b) 1)-f₂.f 0 (C (1,b) 1)) (lE _) (fun h=>h.choose) (fun _=>0)),
   dC d5 dY _⟩)
  (fun n o=>⟨dq d5 (fun b=>@dite _ (∃y,Q.d (n+1) y =f₁.f (n+1) (C (1,b) 1)-f₂.f (n+1) (C (1,b) 1) -o.1 (P.d n (C (1,b) 1))) (lE _) (fun h=>h.choose) (fun _=>0)),dC d5 dY _⟩)
lemma hO{G k:Type}[J G][qF k]{P Q:es G k}(f₁ f₂:dz P Q):(dD f₁ f₂ 0).1 =dq d5 (fun b=>@dite _ (∃y,Q.d 0 y =f₁.f 0 (C (1,b) 1)-f₂.f 0 (C (1,b) 1)) (lE _) (fun h=>h.choose) (fun _=>0)):=rfl
lemma fZ{G k:Type}[J G][qF k]{P Q:es G k}(f₁ f₂:dz P Q)(n:T):(dD f₁ f₂ (n+1)).1 =dq d5 (fun b=>@dite _ (∃y,Q.d (n+1) y =f₁.f (n+1) (C (1,b) 1)-f₂.f (n+1) (C (1,b) 1) -(dD f₁ f₂ n).1 (P.d n (C (1,b) 1))) (lE _) (fun h=>h.choose) (fun _=>0)):=rfl
lemma ae{G k:Type}[J G][qF k]{P Q:es G k}(f₁ f₂:dz P Q):Nonempty (gF f₁ f₂):=by
 let s:∀n,d7 G k (P.basis n) →ₗ[k] d7 G k (Q.basis (n+1)):=fun n=>(dD f₁ f₂ n).1;have heq:∀n g x,s n (d5 g x)=d5 g (s n x):=fun n=>(dD f₁ f₂ n).2;have S:∀x,Q.d 0 (s 0 x)=f₁.f 0 x-f₂.f 0 x:=by{intro x;have b0:(Q.d 0).comp (s 0)=f₁.f 0-f₂.f 0:=ei d5 ((Q.d 0).comp (s 0)) (f₁.f 0-f₂.f 0) (fun g v=>by{simp[heq 0,Q.bW]}) (fun g v=>by{simp[f₁.bZ,f₂.bZ,rb]}) (fun b=>by{have o:∃y,Q.d 0 y =f₁.f 0 (C (1,b) 1)-f₂.f 0 (C (1,b) 1):=by{apply Q.cl;rw[rb,f₁.c8,f₂.c8,rk]};show Q.d 0 ((dD f₁ f₂ 0).1 (C (1,b) 1))=_;rw[hO,d8,rq,dr,rU o];exact o.choose_spec});exact lF b0 x}
 have b1:∀n x,Q.d (n+1) (s (n+1) x)+s n (P.d n x)=f₁.f (n+1) x-f₂.f (n+1) x:=by{intro n;induction n with|zero=>{intro x;have b0:(Q.d 1).comp (s 1)+(s 0).comp (P.d 0)=f₁.f 1-f₂.f 1:=ei d5 ((Q.d 1).comp (s 1)+(s 0).comp (P.d 0)) (f₁.f 1-f₂.f 1) (fun g v=>by{simp[heq 1,Q.bW,P.bW,heq 0,r7]}) (fun g v=>by{simp[f₁.bZ,f₂.bZ,rb]}) (fun b=>by{have o:∃y,Q.d 1 y =f₁.f 1 (C (1,b) 1)-f₂.f 1 (C (1,b) 1) -(dD f₁ f₂ 0).1 (P.d 0 (C (1,b) 1)):=by{apply Q.ce 0;rw[rb,rb,f₁.comm,f₂.comm,S];abel};show Q.d 1 ((dD f₁ f₂ 1).1 (C (1,b) 1)) +(dD f₁ f₂ 0).1 (P.d 0 (C (1,b) 1)) =(f₁.f 1-f₂.f 1) (C (1,b) 1);rw[fZ,d8,rq,dr,rU o,o.choose_spec,nT];abel});exact lF b0 x}|succ m ih=>{intro x;have b0:(Q.d (m+2)).comp (s (m+2))+(s (m+1)).comp (P.d (m+1)) =f₁.f (m+2)-f₂.f (m+2):=ei d5 ((Q.d (m+2)).comp (s (m+2))+(s (m+1)).comp (P.d (m+1))) (f₁.f (m+2)-f₂.f (m+2)) (fun g v=>by{simp[heq (m+2),Q.bW,P.bW,heq (m+1),r7]}) (fun g v=>by{simp[f₁.bZ,f₂.bZ,rb]}) (fun b=>by{have o:∃y,Q.d (m+2) y =f₁.f (m+2) (C (1,b) 1)-f₂.f (m+2) (C (1,b) 1) -(dD f₁ f₂ (m+1)).1 (P.d (m+1) (C (1,b) 1)):=by{apply Q.ce (m+1);rw[rb,rb,f₁.comm,f₂.comm];have an:=ih (P.d (m+1) (C (1,b) 1));rw[P.c3,r8,rj] at an;rw[an];abel};show Q.d (m+2) ((dD f₁ f₂ (m+2)).1 (C (1,b) 1)) +(dD f₁ f₂ (m+1)).1 (P.d (m+1) (C (1,b) 1)) =(f₁.f (m+2)-f₂.f (m+2)) (C (1,b) 1);rw[fZ,d8,rq,dr,rU o,o.choose_spec,nT];abel});exact lF b0 x}}
 exact⟨{s:=s,cQ:=heq,cL:=S,cM:=b1}⟩
def es.bE{G k:Type}[J G][qF k](P:es G k):dp where
 obj n:=P.basis n->k
 addCommGroup _:=r4
 d n:={toFun:=fun α b=>d4 α (P.d n (C (1,b) 1)),map_zero':=by{funext b;exact gb _},map_add':=fun α o=>by{funext b;exact fn α o _}}
 c3 n α:=by{funext b;change d4 (fun b'=>d4 α (P.d n (C (1,b') 1))) (P.d (n+1) (C (1,b) 1))=0;rw[<-e3 (P.d n) (P.bW n) α,P.c3,r8]}
def dz.dual{G k:Type}[J G][qF k]{P Q:es G k}(f:dz P Q):dy Q.bE P.bE where
 f n:={toFun:=fun β b=>d4 β (f.f n (C (1,b) 1)),map_zero':=by{funext b;exact gb _},map_add':=fun S o=>by{funext b;exact fn S o _}}
 comm n β:=by{funext b;change d4 (fun b'=>d4 β (f.f n (C (1,b') 1))) (P.d n (C (1,b) 1)) =d4 (fun b'=>d4 β (Q.d n (C (1,b') 1))) (f.f (n+1) (C (1,b) 1));rw[<-e3 (f.f n) (f.bZ n) β,<-e3 (Q.d n) (Q.bW n) β,f.comm]}
lemma ay{G k:Type}[J G][qF k](P:es G k):(dz.id P).dual=dy.id P.bE:=by{have o:(dz.id P).dual.f=(dy.id P.bE).f:=by{funext n;apply li;intro S;funext b;exact(d3 (S:P.basis n->k) 1 b 1).trans (rL _)};cases h1:(dz.id P).dual;cases h2:dy.id P.bE;rw[h1,h2] at o;dsimp at o;subst o;rfl}
lemma aq{G k:Type}[J G][qF k]{P Q R:es G k}(g:dz Q R)(f:dz P Q):(g.comp f).dual=f.dual.comp g.dual:=by{have o:(g.comp f).dual.f=(f.dual.comp g.dual).f:=by{funext n;apply li;intro S;funext b;exact e3 (g.f n) (g.bZ n) S _};cases h1:(g.comp f).dual;cases h2:f.dual.comp g.dual;rw[h1,h2] at o;dsimp at o;subst o;rfl}
def gF.dual{G k:Type}[J G][qF k]{P Q:es G k}{f₁ f₂:dz P Q}(h:gF f₁ f₂):iH f₁.dual f₂.dual where
 h n:={toFun:=fun o b=>d4 o (h.s n (C (1,b) 1)),map_zero':=by{funext b;exact gb _},map_add':=fun an S=>by{funext b;exact fn an S _}}
 h₀ o:=by{funext b;change d4 o (f₁.f 0 (C (1,b) 1)) -d4 o (f₂.f 0 (C (1,b) 1)) =d4 (fun b'=>d4 o (Q.d 0 (C (1,b') 1))) (h.s 0 (C (1,b) 1));rw[<-e3 (Q.d 0) (Q.bW 0) o,h.cL,rb]}
 cU n o:=by{funext b;change d4 o (f₁.f (n+1) (C (1,b) 1)) -d4 o (f₂.f (n+1) (C (1,b) 1)) =d4 (fun b'=>d4 o (h.s n (C (1,b') 1))) (P.d n (C (1,b) 1)) +d4 (fun b'=>d4 o (Q.d (n+1) (C (1,b') 1))) (h.s (n+1) (C (1,b) 1));rw[<-e3 (h.s n) (h.cQ n) o,<-e3 (Q.d (n+1)) (Q.bW (n+1)) o,<-r7,rA (h.s n (P.d n (C (1,b) 1))),h.cM,rb]}
lemma dz.dual_bijective{G k:Type}[J G][qF k]{P Q:es G k}(f:dz P Q)(n:T):nw (bv f.dual n):=by{obtain⟨g⟩:=az Q P;obtain⟨h1⟩:=ae (g.comp f) (dz.id P);obtain⟨h2⟩:=ae (f.comp g) (dz.id Q);refine Function.bijective_iff_has_inverse.mpr ⟨bv g.dual n,?_,?_⟩;{intro x;have S:=bh g.dual f.dual n;have o:=ao h2.dual n;rw[aq,ay,br] at o;exact lF (S.symm.trans o) x};{intro x;have S:=bh f.dual g.dual n;have o:=ao h1.dual n;rw[aq,ay,br] at o;exact lF (S.symm.trans o) x}}
def fV(G k:Type)[J G][qF k](n:T)(t:O (n+1)->G):d7 G k (O n->G):=C (t 0,fun i=>t i.succ) (1:k) +∑j:O (n+1),((-1:k)^(j.val+1))•C (1,lR j (·*·) t) (1:k)
def e7(G k:Type)[J G][qF k](n:T):d7 G k (O (n+1)->G) →ₗ[k] d7 G k (O n->G):=dq d5 (fV G k n)
lemma fs(G k:Type)[J G][qF k](n:T)(g:G)(x:d7 G k (O (n+1)->G)):e7 G k n (d5 g x)=d5 g (e7 G k n x):=dC d5 dY (fV G k n) g x
def fH(G k:Type)[J G][qF k]:d7 G k (O 0->G) →ₗ[k] k:=d4 (fun _=>(1:k))
def fG(G k:Type)[J G][qF k](n:T):d7 G k (O n->G) →ₗ[k] d7 G k (O (n+1)->G):=n8 k (fun p:G×(O n->G)=>C ((1:G),lT p.1 p.2) (1:k))
lemma fu(G k:Type)[J G][qF k](x:d7 G k (O 0->G)):e7 G k 0 (fG G k 0 x)=x-fH G k x•C (1,lS) (1:k):=by{induction x using n5 with|zero=>simp|add x y hx hy=>{rw[r7,r7,r7,hx,hy,sp];abel}|single p c=>{rcases p with ⟨g,t⟩;have o:t=lS:=funext fun i=>lS i;subst o;simp only[fG,n7,rf,e7,d8,rq,dr,fV,fH,d3,rK];rw[ma];simp only[Finset.univ_eq_empty,mZ,rj,lV,ri,rE,rO,rq];have h0:lT (α:=fun _=>G) g (lS:O 0->G) 0=g:=rfl;have h1:(fun i:O 0=>lT (α:=fun _=>G) g (lS:O 0->G) i.succ)=lS:=funext fun i=>lS i;have h2:(0:O 1).contractNth (·*·) (lT (α:=fun _=>G) g (lS:O 0->G))=lS:=funext fun i=>lS i;rw[h0,h1,h2,rp,smul_neg,n6,n6,rT,rK,rS]}}
lemma eo(G k:Type)[J G][qF k](n:T)(x:d7 G k (O (n+1)->G)):e7 G k (n+1) (fG G k (n+1) x)+fG G k n (e7 G k n x)=x:=by
 induction x using n5 with
 | zero=>simp
 | add x y hx hy=>
  rw[r7,r7,r7,r7];have : e7 G k (n+1) (fG G k (n+1) x)+e7 G k (n+1) (fG G k (n+1) y) +(fG G k n (e7 G k n x)+fG G k n (e7 G k n y)) =(e7 G k (n+1) (fG G k (n+1) x)+fG G k n (e7 G k n x)) +(e7 G k (n+1) (fG G k (n+1) y)+fG G k n (e7 G k n y)):=by{abel};rw[this,hx,hy]
 | single p c=>
  rcases p with ⟨g,t⟩;simp only[fG,n7,rf,e7,d8,rq,fV,r7,rd,df,rK];rw[ma];have h0:lT (α:=fun _=>G) g t 0=g:=rfl;have hs:(fun i:O (n+1)=>lT (α:=fun _=>G) g t i.succ)=t:=funext fun _=>rfl;have b0:(0:O (n+2)).contractNth (·*·) (lT g t) =lT (g*t 0) (fun i=>t i.succ):=gw g t;have an:∀j:O (n+1),j.succ.contractNth (·*·) (lT g t)=lT g (lR j (·*·) t):=fun j=>gx g t j;rw[h0,hs,b0];simp only[lV,ri,rE,rO,rq,lZ,an]
  have o :(∑j:O (n+1),(-1:k)^(j.val+1+1)•C ((1:G),(lT g (lR j (·*·) t):O (n+1)->G)) (1:k)) +(∑j:O (n+1),(-1:k)^(j.val+1)•C ((1:G),(lT g (lR j (·*·) t):O (n+1)->G)) (1:k))=0:=by
   rw[<-mu]
   refine mz fun j _=>?_
   rw[<-sp,rF];have : (-1:k)^(j.val+1) * -1+(-1:k)^(j.val+1)=0:=by{ring};rw[this,rn]
  rw[<-rp];have S :C (g,t) (1:k) +(-C ((1:G),(lT (g*t 0) (fun i=>t i.succ):O (n+1)->G)) (1:k) +∑j:O (n+1),(-1:k)^(j.val+1+1)•C ((1:G),(lT g (lR j (·*·) t):O (n+1)->G)) (1:k)) +(C ((1:G),(lT (g*t 0) (fun i=>t i.succ):O (n+1)->G)) (1:k) +∑j:O (n+1),(-1:k)^(j.val+1)•C ((1:G),(lT g (lR j (·*·) t):O (n+1)->G)) (1:k)) =C (g,t) (1:k) +((∑j:O (n+1),(-1:k)^(j.val+1+1)•C ((1:G),(lT g (lR j (·*·) t):O (n+1)->G)) (1:k)) +(∑j:O (n+1),(-1:k)^(j.val+1)•C ((1:G),(lT g (lR j (·*·) t):O (n+1)->G)) (1:k))):=by{abel};rw[rL,S,o,rj,n6,rT,rK]
def l7(G k:Type)[J G][qF k]:ds G where
 c:=G →₀ k
 addCommGroup:=r4
 s g v:=ni (g * ·) v
 s1 v:=by{have h:((1:G) * ·)=id:=funext rL;rw[h,Finsupp.mapDomain_id]}
 sm g h v:=by{rw[<-Finsupp.mapDomain_comp];congr 1;funext x;exact ry g h x}
 sa g u v:=Finsupp.mapDomain_add
 sz g:=nh
lemma gD(G k:Type)[J G][qF k](n:T)(x:d7 G k (O (n+2)->G)):e7 G k n (e7 G k (n+1) x)=0:=by
 classical
 let M:=l7 G k;let o:G->(G →₀ k) →ₗ[k] (G →₀ k):=fun g=>nc k k (g * ·);have an:∀g h v,o (g*h) v=o g (o h v):=fun g h v=>M.sm g h v;let toFun:∀m,(d1 G M).obj m->((O m->G)->(G →₀ k)):=fun _ f=>f;let eval:∀m,(d1 G M).obj m->d7 G k (O m->G) →ₗ[k] (G →₀ k):=fun m f=>dq o (toFun m f)
 have S:∀m (f:(d1 G M).obj m) (y:d7 G k (O (m+1)->G)),eval m f (e7 G k m y)=eval (m+1) ((d1 G M).d m f) y:=by
  intro m f y
  have cb:(eval m f).comp (e7 G k m)=eval (m+1) ((d1 G M).d m f):=ei o _ _ (fun g v=>by{change dq o (toFun m f) (e7 G k m (d5 g v)) =o g (dq o (toFun m f) (e7 G k m v));rw[fs,dC o an]}) (fun g v=>dC o an (toFun (m+1) ((d1 G M).d m f)) g v)
   (fun t=>by
    change dq o (toFun m f) (e7 G k m (C (1,t) 1))=_;rw[e7,d8,rq,dr,fV,r7,rd,d8,d8,rq,rq];have cc:o 1 (toFun (m+1) ((d1 G M).d m f) t) =toFun (m+1) ((d1 G M).d m f) t:=M.s1 _;rw[cc];change o (t 0) (toFun m f (fun i=>t i.succ)) +∑j:O (m+1),dq o (toFun m f) ((-1:k)^(j.val+1)•C (1,lR j (·*·) t) 1) =(d1 G M).d m f t;rw[di];change o (t 0) (toFun m f (fun i=>t i.succ)) +∑j:O (m+1),dq o (toFun m f) ((-1:k)^(j.val+1)•C (1,lR j (·*·) t) 1) =o (t 0) (toFun m f (fun i=>t i.succ)) +∑j:O (m+1),(-1:I)^(j.val+1)•toFun m f (lR j (·*·) t);congr 1
    refine mn rfl fun j _=>?_
    rw[rf,d8,rq];have h1:o 1 (toFun m f (lR j (·*·) t)) =toFun m f (lR j (·*·) t):=M.s1 _;rw[h1];ext a
    simp[zsmul_eq_mul])
  exact lF cb y
 ext ⟨g,u⟩;let b0:(d1 G M).obj n:=fun v=>if v=u then C (1:G) (1:k) else 0;have c0:eval n b0 (e7 G k n (e7 G k (n+1) x))=0:=by{rw[S n b0,S (n+1) ((d1 G M).d n b0),(d1 G M).c3];have h0:toFun (n+2) (0:(d1 G M).obj (n+2))=0:=rfl;have ca:eval (n+2) (0:(d1 G M).obj (n+2))=0:=by{ext ⟨a,b⟩ c;simp[eval,h0,dq]};exact lF ca x}
 have b1:∀(y:d7 G k (O n->G)),(eval n b0 y) g=y (g,u):=by{intro y;induction y using n5 with|zero=>simp|add cr cf h₁ h₂=>simp[r7,h₁,h₂]|single p c=>{rcases p with ⟨h,v⟩;rw[d8];change c*(ni (h * ·) (if v=u then C (1:G) (1:k) else 0)) g=_;by_cases c1:v=u;{subst c1;rw[rW rfl,nb,rK,na,na];by_cases c2:h=g;{subst c2;simp};{have hne:(h,v)≠(g,v):=fun heq=>c2 (qZ pJ heq);rw[rX c2,rX hne,rM]}};{rw[rX c1,nh,Finsupp.zero_apply,rM,na];have hne:(h,v)≠(g,u):=fun heq=>c1 (qZ pL heq);rw[rX hne]}}}
 rw[<-b1,c0];rfl
def g2(G k:Type)[J G][qF k]:es G k where
 basis n:=O n->G
 d:=e7 G k
 bW:=fs G k
 c3:=gD G k
 aug:=fH G k
 cs:=dZ _
 cG x:=by{induction x using n5 with|zero=>simp|add x y hx hy=>rw[r7,r7,hx,hy,rj]|single p c=>{rcases p with ⟨g,t⟩;simp only[e7,d8,rf,fH,dZ,fV,r7,rd,d3,rK];rw[ma];simp}}
 cq:=⟨C (1,lS) (1:k),by simp[fH]⟩
 cl x hx:=⟨fG G k 0 x,by rw[fu,hx,rn,rl]⟩
 ce n x hx:=⟨fG G k (n+1) x,by
  have h:=eo G k n x;rw[hx,r8,rj] at h
  exact h⟩
def aB(G k:Type)[J G][qF k]:dy (g2 G k).bE (d1 G (L G k)) where
 f n:=
  {toFun:=fun(α:(g2 G k).bE.obj n)=>
    (fun t=>α t:(d1 G (L G k)).obj n),
   map_zero':=rfl,map_add':=fun _ _=>rfl}
 comm n α:=by
  funext t;let o:(O n->G)->k:=fun u=>α u;change(d1 G (L G k)).d n o t=d4 o (e7 G k n (C (1,t) 1));simp only[e7,d8,rq,dr,fV];rw[r7,rd,d3,rL];change o (fun i=>t i.succ) +∑j:O (n+1),(-1:I)^(j.val+1)•o (lR j (·*·) t) =o (fun i=>t i.succ) +∑j:O (n+1),d4 o (((-1:k)^(j.val+1))•C ((1:G),lR j (·*·) t) (1:k));congr 1
  refine mn rfl fun j _=>?_
  rw[rf,d3,rL,rT,zsmul_eq_mul];push_cast;rfl
def aG(G k:Type)[J G][qF k]:dy (d1 G (L G k)) (g2 G k).bE where
 f n:=
  {toFun:=fun(α:(d1 G (L G k)).obj n)=>
    (fun t=>α t:(g2 G k).bE.obj n),
   map_zero':=rfl,map_add':=fun _ _=>rfl}
 comm n α:=((aB G k).comm n α).symm
def aR(G k:Type)[J G][qF k](n:T):iC (g2 G k).bE n ≃+ F G (L G k) n:=ld (bv (aB G k) n)
 (Function.bijective_iff_has_inverse.mpr ⟨bv (aG G k) n,fun x=>by{obtain⟨c,rfl⟩:=aN x;change bw _=_;congr 1},fun x=>by{obtain⟨c,rfl⟩:=aN x;change bw _=_;congr 1}⟩)
lemma aC(G k:Type)[J G][qF k]{n:T}(c:dW (g2 G k).bE n):aR G k n (bw c) =bw (dW.map (aB G k) n c):=rfl
abbrev kR(n:T):Type:={ab:T×T // ab.1+ab.2=n}
abbrev dh(G₁ G₂:Type)(n:T):Type:=Σ idx:kR n,(O idx.1.1->G₁)×(O idx.1.2->G₂)
def dl{G₁ G₂ k:Type}[J G₁][J G₂][qF k]{a b n:T}(h:a+b=n):d7 G₁ k (O a->G₁) →ₗ[k] d7 G₂ k (O b->G₂) →ₗ[k] d7 (G₁×G₂) k (dh G₁ G₂ n):=n8 k (fun p₁:G₁×(O a->G₁)=>n8 k (fun p₂:G₂×(O b->G₂)=>C ((p₁.1,p₂.1),(⟨⟨(a,b),h⟩,p₁.2,p₂.2⟩:dh G₁ G₂ n)) (1:k)))
lemma dw{G₁ G₂ k:Type}[J G₁][J G₂][qF k]{a b n:T}(h:a+b=n)(g₁:G₁)(u:O a->G₁)(S:k)(g₂:G₂)(v:O b->G₂)(o:k):dl h (C (g₁,u) S) (C (g₂,v) o) = C ((g₁,g₂),(⟨⟨(a,b),h⟩,u,v⟩:dh G₁ G₂ n)) (S*o):=by simp[dl,n7,n6,rT,rK]
lemma gZ{G₁ G₂ k:Type}[J G₁][J G₂][qF k]{a b n:T}(h:a+b=n)(g₁:G₁)(g₂:G₂)(x:d7 G₁ k (O a->G₁))(y:d7 G₂ k (O b->G₂)):d5 (g₁,g₂) (dl h x y)=dl h (d5 g₁ x) (d5 g₂ y):=by{induction x using n5 with|zero=>simp|add c2 c1 b0 an=>simp[r7,b0,an]|single p₁ cb=>{induction y using n5 with|zero=>simp|add c0 b1 S o=>simp[r7,S,o]|single p₂ ca=>{rcases p₁ with ⟨h₁,u⟩;rcases p₂ with ⟨h₂,v⟩;rw[dw,df,df,df,dw];rfl}}}
def fN(G₁ G₂ k:Type)[J G₁][J G₂][qF k](n:T):dh G₁ G₂ (n+1)->d7 (G₁×G₂) k (dh G₁ G₂ n)
 | ⟨⟨(0,b'+1),o⟩,u,v⟩=>
  dl (by dsimp at o;omega:0+b'=n) (C (1,u) (1:k)) (e7 G₂ k b' (C (1,v) 1))
 | ⟨⟨(a'+1,0),o⟩,u,v⟩=>
  dl (by dsimp at o;omega:a'+0=n) (e7 G₁ k a' (C (1,u) 1)) (C (1,v) (1:k))
 | ⟨⟨(a'+1,b'+1),o⟩,u,v⟩=>
  dl (by dsimp at o;omega:a'+(b'+1)=n) (e7 G₁ k a' (C (1,u) 1))
   (C (1,v) (1:k)) +
   ((-1:k)^(a'+1))•dl (by dsimp at o;omega:(a'+1)+b'=n) (C (1,u) (1:k))
    (e7 G₂ k b' (C (1,v) 1))
 | ⟨⟨(0,0),o⟩,_,_⟩=>rZ o (by dsimp;omega)
def dV(G₁ G₂ k:Type)[J G₁][J G₂][qF k](n:T):d7 (G₁×G₂) k (dh G₁ G₂ (n+1)) →ₗ[k] d7 (G₁×G₂) k (dh G₁ G₂ n):=dq d5 (fN G₁ G₂ k n)
lemma j7(G₁ G₂ k:Type)[J G₁][J G₂][qF k](n:T)(g:G₁×G₂)(x:d7 (G₁×G₂) k (dh G₁ G₂ (n+1))):dV G₁ G₂ k n (d5 g x)=d5 g (dV G₁ G₂ k n x):=dC d5 dY (fN G₁ G₂ k n) g x
lemma dI{G₁ G₂ k:Type}[J G₁][J G₂][qF k]{b' n:T}(h:0+(b'+1)=n+1)(x:d7 G₁ k (O 0->G₁))(y:d7 G₂ k (O (b'+1)->G₂)):dV G₁ G₂ k n (dl h x y)=dl (by omega:0+b'=n) x (e7 G₂ k b' y):=by{induction x using n5 with|zero=>simp|add cf cc c0 b1=>simp[r7,c0,b1]|single p₁ S=>{induction y using n5 with|zero=>simp|add cb ca b0 an=>simp[r7,b0,an]|single p₂ o=>{rcases p₁ with ⟨g₁,u⟩;rcases p₂ with ⟨g₂,v⟩;rw[dw,dV,d8,fN,gZ,df,rK,<-fs,df,rK];have c2:(C (g₁,u) S:d7 G₁ k (O 0->G₁)) =S•C (g₁,u) (1:k):=by{rw[n6,rT,rK]};have c1:(C (g₂,v) o:d7 G₂ k (O (b'+1)->G₂)) =o•C (g₂,v) (1:k):=by{rw[n6,rT,rK]};rw[c2,c1,rf,rf,rf,nN,s7,rz S o]}}}
lemma dt{G₁ G₂ k:Type}[J G₁][J G₂][qF k]{a' n:T}(h:(a'+1)+0=n+1)(x:d7 G₁ k (O (a'+1)->G₁))(y:d7 G₂ k (O 0->G₂)):dV G₁ G₂ k n (dl h x y)=dl (by omega:a'+0=n) (e7 G₁ k a' x) y:=by{induction x using n5 with|zero=>simp|add cf cc c0 b1=>simp[r7,c0,b1]|single p₁ S=>{induction y using n5 with|zero=>simp|add cb ca b0 an=>simp[r7,b0,an]|single p₂ o=>{rcases p₁ with ⟨g₁,u⟩;rcases p₂ with ⟨g₂,v⟩;rw[dw,dV,d8,fN,gZ,df,rK,<-fs,df,rK];have c2:(C (g₁,u) S:d7 G₁ k (O (a'+1)->G₁)) =S•C (g₁,u) (1:k):=by{rw[n6,rT,rK]};have c1:(C (g₂,v) o:d7 G₂ k (O 0->G₂)) =o•C (g₂,v) (1:k):=by{rw[n6,rT,rK]};rw[c2,c1,rf,rf,rf,nN,s7,rz S o]}}}
lemma dk{G₁ G₂ k:Type}[J G₁][J G₂][qF k]{a' b' n:T}(h:(a'+1)+(b'+1)=n+1)(x:d7 G₁ k (O (a'+1)->G₁))(y:d7 G₂ k (O (b'+1)->G₂)):dV G₁ G₂ k n (dl h x y) =dl (by omega:a'+(b'+1)=n) (e7 G₁ k a' x) y + ((-1:k)^(a'+1))•dl (by omega:(a'+1)+b'=n) x (e7 G₂ k b' y):=by{induction x using n5 with|zero=>simp|add cf cc c0 b1=>{simp only[r7,nP,c0,b1,rp];abel}|single p₁ S=>{induction y using n5 with|zero=>simp|add cb ca b0 an=>{simp only[r7,b0,an,rp];abel}|single p₂ o=>{rcases p₁ with ⟨g₁,u⟩;rcases p₂ with ⟨g₂,v⟩;rw[dw,dV,d8,fN,r7,rf,gZ,gZ,df,df,rK,rK,<-fs,<-fs,df,df,rK,rK];have c2:(C (g₁,u) S:d7 G₁ k (O (a'+1)->G₁)) =S•C (g₁,u) (1:k):=by{rw[n6,rT,rK]};have c1:(C (g₂,v) o:d7 G₂ k (O (b'+1)->G₂)) =o•C (g₂,v) (1:k):=by{rw[n6,rT,rK]};rw[c2,c1];simp only[rf,nN,rp,s7];congr 1;{rw[rz S o]};{congr 1;ring}}}}
lemma ko(G₁ G₂ k:Type)[J G₁][J G₂][qF k](n:T)(x:d7 (G₁×G₂) k (dh G₁ G₂ (n+2))):dV G₁ G₂ k n (dV G₁ G₂ k (n+1) x)=0:=by
 induction x using n5 with
 | zero=>simp
 | add c0 b1 b0 an=>rw[r7,r7,b0,an,rj]
 | single p c=>
  rcases p with ⟨⟨g₁,g₂⟩,⟨⟨⟨a,b⟩,o⟩,u,v⟩⟩;have hs:C ((g₁,g₂),(⟨⟨(a,b),o⟩,u,v⟩:dh G₁ G₂ (n+2))) c =dl o (C (g₁,u) c) (C (g₂,v) 1):=by{rw[dw,rK]};rw[hs]
  match a,b,o with
  | 0,b'+2,o=>
   rw[dI o,dI (by omega),gD,r8]
  | a'+2,0,o=>
   rw[dt o,dt (by omega),gD,r8,nR]
  | 1,1,o=>
   rw[dk o,r7,rf,dI (by omega),dt (by omega)];simp only[ri,rE,rO,rq,rR]
  | 1,b'+2,o=>
   rw[dk o,r7,rf,dI (by omega),dk (by omega),gD,r8,ro,rj];simp only[ri,rE,rO,rq,rR]
  | a'+2,1,o=>
   rw[dk o,r7,rf,dk (by omega),dt (by omega),gD,r8,nR,ri,<-sp]
   have S:(-1:k)^(a'+1)+(-1:k)^(a'+2)=0:=by
    rw[show a'+2=(a'+1)+1 by omega,rF];ring
   rw[S,rn]
  | a'+2,b'+2,o=>
   rw[dk o,r7,rf,dk (by omega),dk (by omega),gD,gD,r8,r8,nR,ro,rj,ri,<-sp]
   have S:(-1:k)^(a'+1)+(-1:k)^(a'+2)=0:=by
    rw[show a'+2=(a'+1)+1 by omega,rF];ring
   rw[S,rn]
def gA(G₁ G₂ k:Type)[J G₁][J G₂][qF k]:d7 (G₁×G₂) k (dh G₁ G₂ 0) →ₗ[k] k:=d4 (fun _=>(1:k))
lemma gj{G₁ G₂ k:Type}[J G₁][J G₂][qF k](h:0+0=0)(x:d7 G₁ k (O 0->G₁))(y:d7 G₂ k (O 0->G₂)):gA G₁ G₂ k (dl h x y)=fH G₁ k x*fH G₂ k y:=by{induction x using n5 with|zero=>simp|add c2 c1 b0 an=>simp[r7,b0,an,sn]|single p₁ cb=>{induction y using n5 with|zero=>simp|add c0 b1 S o=>simp[r7,S,o,sl]|single p₂ ca=>{rcases p₁ with ⟨g₁,u⟩;rcases p₂ with ⟨g₂,v⟩;rw[dw,gA,d3,fH,fH,d3,d3,rK,rK,rK]}}}
def fk(G₁ G₂ k:Type)[J G₁][J G₂][qF k](n:T):d7 (G₁×G₂) k (dh G₁ G₂ n) →ₗ[k] d7 (G₁×G₂) k (dh G₁ G₂ (n+1)):=n8 k (fun p:(G₁×G₂)×dh G₁ G₂ n=>
 match p.2 with
 | ⟨⟨(0,b),o⟩,u,v⟩=>
  dl (by omega:1+b=n+1) (fG G₁ k 0 (C (p.1.1,u) 1)) (C (p.1.2,v) 1) +
  dl (by omega:0+(b+1)=n+1) (C (1,lS) 1)
   (fG G₂ k b (C (p.1.2,v) 1))
 | ⟨⟨(a'+1,b),o⟩,u,v⟩=>
  dl (by omega:(a'+2)+b=n+1) (fG G₁ k (a'+1) (C (p.1.1,u) 1))
   (C (p.1.2,v) 1))
lemma f5{G₁ G₂ k:Type}[J G₁][J G₂][qF k]{b n:T}(h:0+b=n)(x:d7 G₁ k (O 0->G₁))(y:d7 G₂ k (O b->G₂)):fk G₁ G₂ k n (dl h x y) =dl (by omega:1+b=n+1) (fG G₁ k 0 x) y + fH G₁ k x•dl (by omega:0+(b+1)=n+1) (C (1,lS) 1) (fG G₂ k b y):=by{induction x using n5 with|zero=>simp|add cf cc c0 b1=>{simp only[r7,nP,c0,b1,sp];abel}|single p₁ S=>{induction y using n5 with|zero=>simp|add cb ca b0 an=>{simp only[r7,b0,an,rp];abel}|single p₂ o=>{rcases p₁ with ⟨g₁,u⟩;rcases p₂ with ⟨g₂,v⟩;rw[dw,fk,n7];have c2:(C (g₁,u) S:d7 G₁ k (O 0->G₁)) =S•C (g₁,u) (1:k):=by{rw[n6,rT,rK]};have c1:(C (g₂,v) o:d7 G₂ k (O b->G₂)) =o•C (g₂,v) (1:k):=by{rw[n6,rT,rK]};rw[c2,c1];simp only[rf,nN,fH,d3,rK,rp,s7,rT,rz S o]}}}
lemma ec{G₁ G₂ k:Type}[J G₁][J G₂][qF k]{a' b n:T}(h:(a'+1)+b=n)(x:d7 G₁ k (O (a'+1)->G₁))(y:d7 G₂ k (O b->G₂)):fk G₁ G₂ k n (dl h x y) = dl (by omega:(a'+2)+b=n+1) (fG G₁ k (a'+1) x) y:=by{induction x using n5 with|zero=>simp|add cf cc c0 b1=>simp[r7,c0,b1]|single p₁ S=>{induction y using n5 with|zero=>simp|add cb ca b0 an=>simp[r7,b0,an]|single p₂ o=>{rcases p₁ with ⟨g₁,u⟩;rcases p₂ with ⟨g₂,v⟩;rw[dw,fk,n7];have c2:(C (g₁,u) S:d7 G₁ k (O (a'+1)->G₁)) =S•C (g₁,u) (1:k):=by{rw[n6,rT,rK]};have c1:(C (g₂,v) o:d7 G₂ k (O b->G₂)) =o•C (g₂,v) (1:k):=by{rw[n6,rT,rK]};rw[c2,c1];simp only[rf,nN,s7,rz S o]}}}
def dJ(G₁ G₂ k:Type)[J G₁][J G₂][qF k]:es (G₁×G₂) k where
 basis:=dh G₁ G₂
 d:=dV G₁ G₂ k
 bW:=j7 G₁ G₂ k
 c3:=ko G₁ G₂ k
 aug:=gA G₁ G₂ k
 cs:=dZ _
 cG x:=by
  induction x using n5 with
  | zero=>simp
  | add cu cr h₁ h₂=>rw[r7,r7,h₁,h₂,rj]
  | single p c=>
   rcases p with ⟨⟨g₁,g₂⟩,⟨⟨⟨a,b⟩,o⟩,u,v⟩⟩;have hs:C ((g₁,g₂),(⟨⟨(a,b),o⟩,u,v⟩:dh G₁ G₂ 1)) c =dl o (C (g₁,u) c) (C (g₂,v) 1):=by{rw[dw,rK]};rw[hs]
   match a,b,o with
   | 0,1,o=>
    rw[dI o,gj rfl];have h0:fH G₂ k (e7 G₂ k 0 (C (g₂,v) 1))=0:=(g2 G₂ k).cG _;rw[h0,rM]
   | 1,0,o=>
    rw[dt o,gj rfl];have h0:fH G₁ k (e7 G₁ k 0 (C (g₁,u) c))=0:=(g2 G₁ k).cG _;rw[h0,rN]
   | 0,0,o=>exact rZ o (by dsimp;omega)
   | 0,_+2,o=>exact rZ o (by dsimp;omega)
   | 1,_+1,o=>exact rZ o (by dsimp;omega)
   | _+2,_,o=>exact rZ o (by dsimp;omega)
 cq:=⟨C ((1,1),⟨⟨(0,0),rfl⟩,lS,lS⟩) (1:k),by
  simp[gA]⟩
 cl x hx:=by
  refine⟨fk G₁ G₂ k 0 x,?_⟩
  have S:∀z:d7 (G₁×G₂) k (dh G₁ G₂ 0),dV G₁ G₂ k 0 (fk G₁ G₂ k 0 z) =z-gA G₁ G₂ k z•dl (rfl:0+0=0) (C (1,lS) 1) (C (1,lS) 1):=by
   intro z
   induction z using n5 with
   | zero=>simp
   | add b1 b0 h₁ h₂=>rw[r7,r7,r7,h₁,h₂,sp];abel
   | single p c=>
    rcases p with ⟨⟨g₁,g₂⟩,⟨⟨⟨a,b⟩,o⟩,u,v⟩⟩
    match a,b,o with
    | 0,0,o=>
     have hs:C ((g₁,g₂),(⟨⟨(0,0),o⟩,u,v⟩:dh G₁ G₂ 0)) c =dl o (C (g₁,u) c) (C (g₂,v) 1):=by{rw[dw,rK]};rw[hs,f5 o,r7,rf,dt (by omega),dI (by omega),fu,fu,gj o];simp only[rb,nT,rf,nN,smul_sub,s7];abel
    | 0,_+1,o=>exact rZ o (by dsimp;omega)
    | _+1,_,o=>exact rZ o (by dsimp;omega)
  rw[S x,hx,rn,rl]
 ce n x hx:=by
  refine⟨fk G₁ G₂ k (n+1) x,?_⟩
  have S:∀z:d7 (G₁×G₂) k (dh G₁ G₂ (n+1)),dV G₁ G₂ k (n+1) (fk G₁ G₂ k (n+1) z) +fk G₁ G₂ k n (dV G₁ G₂ k n z)=z:=by
   intro z
   induction z using n5 with
   | zero=>simp
   | add b1 b0 h₁ h₂=>
    rw[r7,r7,r7,r7];have : dV G₁ G₂ k (n+1) (fk G₁ G₂ k (n+1) b1) +dV G₁ G₂ k (n+1) (fk G₁ G₂ k (n+1) b0) +(fk G₁ G₂ k n (dV G₁ G₂ k n b1)+fk G₁ G₂ k n (dV G₁ G₂ k n b0)) =(dV G₁ G₂ k (n+1) (fk G₁ G₂ k (n+1) b1)+fk G₁ G₂ k n (dV G₁ G₂ k n b1)) +(dV G₁ G₂ k (n+1) (fk G₁ G₂ k (n+1) b0)+fk G₁ G₂ k n (dV G₁ G₂ k n b0)):=by{abel};rw[this,h₁,h₂]
   | single p c=>
    rcases p with ⟨⟨g₁,g₂⟩,⟨⟨⟨a,b⟩,o⟩,u,v⟩⟩;have hs:C ((g₁,g₂),(⟨⟨(a,b),o⟩,u,v⟩:dh G₁ G₂ (n+1))) c =dl o (C (g₁,u) c) (C (g₂,v) 1):=by{rw[dw,rK]};rw[hs]
    match a,b,o with
    | 0,b'+1,o=>
     rw[f5 o,r7,rf,dk (by omega),dI (by omega),dI o,f5 (by omega),fu];have ca:=eo G₂ k b' (C (g₂,v) (1:k));have cb:e7 G₂ k (b'+1) (fG G₂ k (b'+1) (C (g₂,v) (1:k))) =C (g₂,v) (1:k)-fG G₂ k b' (e7 G₂ k b' (C (g₂,v) (1:k))):=eq_sub_of_add_eq ca;rw[cb];simp only[ri,rE,rO,rq,rb,nT,rf,nN,smul_sub];abel
    | 1,0,o=>
     have c0:fH G₁ k (e7 G₁ k 0 (C (g₁,u) c))=0:=(g2 G₁ k).cG _;have an:=eo G₁ k 0 (C (g₁,u) c);rw[ec o,dt (by dsimp at o;omega),dt o,f5 (by dsimp at o;omega),c0,rn];have cf :dl o (fG G₁ k 0 (e7 G₁ k 0 (C (g₁,u) c))) (C (g₂,v) 1)+0 =dl o (fG G₁ k 0 (e7 G₁ k 0 (C (g₁,u) c))) (C (g₂,v) 1):=rj _;rw[cf,<-nP,<-r7,an]
    | 1,b'+1,o=>
     have c0:fH G₁ k (e7 G₁ k 0 (C (g₁,u) c))=0:=(g2 G₁ k).cG _;rw[ec o,dk (by omega),dk o,r7,rf,f5 (by omega),ec (by omega),c0,rn,rj];have an:=eo G₁ k 0 (C (g₁,u) c);have h1:dl o (e7 G₁ k 1 (fG G₁ k 1 (C (g₁,u) c))) (C (g₂,v) 1) +dl o (fG G₁ k 0 (e7 G₁ k 0 (C (g₁,u) c))) (C (g₂,v) 1) =dl o (C (g₁,u) c) (C (g₂,v) 1):=by rw[<-nP,<-r7,an]
     simp only[ri,rE,rO,rq,show(-1:k)^(1+1)=1 by ring]
     rw[<-h1];abel
    | a'+2,0,o=>
     rw[ec o,dt (by omega),dt o,ec (by omega),<-nP,<-r7,eo]
    | a'+2,b'+1,o=>
     rw[ec o,dk (by dsimp at o;omega),dk o,r7,rf,ec (by dsimp at o;omega),ec (by dsimp at o;omega)];have an:=eo G₁ k (a'+1) (C (g₁,u) c);have h1:dl o (e7 G₁ k (a'+2) (fG G₁ k (a'+2) (C (g₁,u) c))) (C (g₂,v) 1) +dl o (fG G₁ k (a'+1) (e7 G₁ k (a'+1) (C (g₁,u) c))) (C (g₂,v) 1) =dl o (C (g₁,u) c) (C (g₂,v) 1):=by rw[<-nP,<-r7,an]
     have c2:(-1:k)^(a'+2+1)+(-1:k)^(a'+1+1)=0:=by
      rw[show a'+2+1=(a'+1+1)+1 by omega,rF];ring
     have c1 :((-1:k)^(a'+2+1))•dl (by dsimp at o;omega:(a'+3)+b'=n+1)
        (fG G₁ k (a'+2) (C (g₁,u) c)) (e7 G₂ k b' (C (g₂,v) 1)) +
       ((-1:k)^(a'+1+1))•dl (by dsimp at o;omega:(a'+3)+b'=n+1)
        (fG G₁ k (a'+2) (C (g₁,u) c)) (e7 G₂ k b' (C (g₂,v) 1))=0:=by
      rw[<-sp,c2,rn]
     calc
       dl o (e7 G₁ k (a'+2) (fG G₁ k (a'+2) (C (g₁,u) c))) (C (g₂,v) 1) +
           (-1:k)^(a'+2+1)•
             dl (by dsimp at o;omega:(a'+3)+b'=n+1)
               (fG G₁ k (a'+2) (C (g₁,u) c)) (e7 G₂ k b' (C (g₂,v) 1)) +
         (dl o (fG G₁ k (a'+1) (e7 G₁ k (a'+1) (C (g₁,u) c))) (C (g₂,v) 1) +
           (-1:k)^(a'+1+1)•
             dl (by dsimp at o;omega:(a'+3)+b'=n+1)
               (fG G₁ k (a'+2) (C (g₁,u) c)) (e7 G₂ k b' (C (g₂,v) 1)))
         = (dl o (e7 G₁ k (a'+2) (fG G₁ k (a'+2) (C (g₁,u) c))) (C (g₂,v) 1) +
             dl o (fG G₁ k (a'+1) (e7 G₁ k (a'+1) (C (g₁,u) c))) (C (g₂,v) 1)) +
           ((-1:k)^(a'+2+1)•
             dl (by dsimp at o;omega:(a'+3)+b'=n+1)
               (fG G₁ k (a'+2) (C (g₁,u) c)) (e7 G₂ k b' (C (g₂,v) 1)) +
            (-1:k)^(a'+1+1)•
             dl (by dsimp at o;omega:(a'+3)+b'=n+1)
               (fG G₁ k (a'+2) (C (g₁,u) c)) (e7 G₂ k b' (C (g₂,v) 1))):=by
           abel
       _=dl o (C (g₁,u) c) (C (g₂,v) 1):=by
           rw[h1,c1,rj]
  have h:=S x;rw[hx,r8,rj] at h;exact h
def dF{G:Type}[J G]{m:T}(t:O m->G)(p:T)(hp:p<=m):G:=(List.ofFn (fun i:O p=>t ⟨i.1,by omega⟩)).prod
lemma g5{G:Type}[J G]{m:T}(t:O m->G)(p:T)(o:p+1<=m):dF t (p+1) o=dF t p (by omega)*t ⟨p,by omega⟩:=by{unfold dF;rw[List.ofFn_succ',List.prod_concat];rfl}
lemma jU{G:Type}[J G]{m:T}(t:O (m+1)->G)(q:T)(hq:q+1<=m+1):dF t (q+1) hq=t 0*dF (fun i:O m=>t i.succ) q (by omega):=by{unfold dF;rw[List.ofFn_succ,List.prod_cons];rfl}
lemma fW{G:Type}[J G]{m:T}(t:O (m+1)->G)(j:O (m+1))(q:T)(hq:q<=m)(S:q<=j.1):dF (lR j (·*·) t) q hq=dF t q (by omega):=by{unfold dF;congr 1;congr 1;funext i;have o:i.1 < j.1:=by{omega};simp only[lR,rW o];rfl}
lemma hJ{G:Type}[J G]{m:T}(t:O (m+1)->G)(j:O (m+1))(q:T)(hq:q<=m)(c0:j.1 < q):dF (lR j (·*·) t) q hq=dF t (q+1) (by omega):=by
 induction q with
 | zero=>omega
 | succ r ih=>
  rw[g5,g5];rcases lt_trichotomy j.1 r with S | heq | hgt
  {rw[ih (by omega) S]
   have an:¬r < j.1:=by{omega};have hne:¬r=j.1:=by omega
   have o:lR j (·*·) t ⟨r,by omega⟩=t ⟨r+1,by omega⟩:=by{simp only[lR,rX an,rX hne];rfl}
   rw[o]}
  {subst heq
   rw[fW t j j.1 (by omega) rI]
   have o:lR j (·*·) t ⟨j.1,by omega⟩=t ⟨j.1,by omega⟩*t ⟨j.1+1,by omega⟩:=by{have b0:¬j.1 < j.1:=by{omega};simp only[lR,rX b0];rfl}
   rw[o,<-ry,<-g5 t j.1 (by omega)]}
  {omega}
def jz(G₁ G₂ k:Type)[J G₁][J G₂][qF k](n:T)(t:O n->G₁×G₂):d7 (G₁×G₂) k (dh G₁ G₂ n):=∑p:O (n+1),C
 (((1:G₁),dF (fun i=>(t i).2) p.1 (ow p.2)),(⟨⟨(p.1,n-p.1),by omega⟩,(fun i:O p.1=>(t ⟨i.1,by omega⟩).1),(fun j:O (n-p.1)=>(t ⟨p.1+j.1,by omega⟩).2)⟩:dh G₁ G₂ n))
 (1:k)
def AW(G₁ G₂ k:Type)[J G₁][J G₂][qF k]:dz (g2 (G₁×G₂) k) (dJ G₁ G₂ k) where
 f n:=dq d5 (jz G₁ G₂ k n)
 bZ n:=dC d5 dY (jz G₁ G₂ k n)
 c8 x:=by{induction x using n5 with|zero=>simp|add t2 t1 h₁ h₂=>rw[r7,r7,r7,h₁,h₂]|single p c=>{rcases p with ⟨g,t⟩;let t0:O 0->G₁×G₂:=t;change gA G₁ G₂ k (dq d5 (jz G₁ G₂ k 0) (C (g,t0) c)) =fH (G₁×G₂) k (C (g,t0) c);rw[d8,gA,fH,rf,dZ,jz,m5];simp[d3]}}
 comm n x:=by
  have s0:(dV G₁ G₂ k n).comp (dq d5 (jz G₁ G₂ k (n+1))) =(dq d5 (jz G₁ G₂ k n)).comp (e7 (G₁×G₂) k n):=by
   apply ei d5;{intro g v;simp[j7,dC d5 dY]};{intro g v;simp[fs,dC d5 dY]}
   {intro t
    simp only[nS,d8,rq,dr,e7,fV,r7,rd,rf,jz];let o:∀p:T,p<=n+1->G₂:=fun p hp=>dF (fun i=>(t i).2) p hp
    let A:∀p:T,p<=n+1->(O p->G₁):=fun p hp i=>(t ⟨i.1,by omega⟩).1
    let S:∀p:T,p<=n+1->(O (n+1-p)->G₂):=fun p hp j=>(t ⟨p+j.1,by omega⟩).2
    let b0:O (n+1)->d7 (G₁×G₂) k (dh G₁ G₂ n):=fun q=>
     dl (by omega:q.1+(n-q.1)=n)
      (e7 G₁ k q.1 (C (1,A (q.1+1) (by omega)) 1))
      (C (o (q.1+1) (by omega),fun j=>(t ⟨q.1+1+j.1,by omega⟩).2) 1)
    let an:O (n+1)->d7 (G₁×G₂) k (dh G₁ G₂ n):=fun q=>
     ((-1:k)^q.1)•dl (by omega:q.1+(n-q.1)=n)
       (C (1,A q.1 (by omega)) 1)
       (e7 G₂ k (n-q.1) (C (o q.1 (by omega),fun j=>(t ⟨q.1+j.1,by omega⟩).2) 1))
    have p1 :∑p:O (n+2),dV G₁ G₂ k n (C (((1:G₁),o p.1 (ow p.2)),(⟨⟨(p.1,n+1-p.1),by omega⟩,A p.1 (ow p.2),S p.1 (ow p.2)⟩:dh G₁ G₂ (n+1))) (1:k)) =(∑q:O (n+1),b0 q)+(∑q:O (n+1),an q):=by
     have hg:∀p:O (n+2),dV G₁ G₂ k n (C (((1:G₁),o p.1 (ow p.2)),(⟨⟨(p.1,n+1-p.1),by omega⟩,A p.1 (ow p.2),S p.1 (ow p.2)⟩:dh G₁ G₂ (n+1))) (1:k)) =(if h0:p.1=0 then 0 else b0 ⟨p.1-1,by omega⟩) +(if cy:p.1=n+1 then 0 else an ⟨p.1,by omega⟩):=by
      intro p
      have hs:C (((1:G₁),o p.1 (ow p.2)),(⟨⟨(p.1,n+1-p.1),by omega⟩,A p.1 (ow p.2),S p.1 (ow p.2)⟩:dh G₁ G₂ (n+1))) (1:k) =dl (by omega:p.1+(n+1-p.1)=n+1)
         (C (1,A p.1 (ow p.2)) 1)
         (C (o p.1 (ow p.2),S p.1 (ow p.2)) 1):=by
       rw[dw,rK]
      rw[hs];by_cases cb:p.1=0
      {have k1:p.1≠n+1:=by omega
       rw[rU cb,rV k1,ri];rcases p with ⟨pv,f2⟩;dsimp at cb;subst cb;dsimp only[an,A,o,S];rw[rD,rq]
       exact dI (b':=n) (n:=n) (by omega) (C (1,fun i:O 0=>(t ⟨i.1,by omega⟩).1) (1:k))
        (C (dF (fun i=>(t i).2) 0 (by omega),fun j:O (n+1)=>(t ⟨0+j.1,by omega⟩).2) (1:k))}
      {by_cases b1:p.1=n+1
       {rw[rV cb,rU b1,rj]
        rcases p with ⟨pv,f2⟩;dsimp at b1;subst b1;dsimp only[b0,A,o,S]
        have cz:∀(r1 r2:T) (cr:0=r1) (hr2:0=r2),dV G₁ G₂ k n (dl (by omega:(n+1)+r1=n+1)
            (C (1,fun i:O (n+1)=>(t ⟨i.1,by omega⟩).1) (1:k))
            (C (dF (fun i=>(t i).2) (n+1) (by omega),fun j:O r1=>(t ⟨n+1+j.1,by omega⟩).2) (1:k))) =
          dl (by omega:n+r2=n) (e7 G₁ k n (C (1,fun i:O (n+1)=>(t ⟨i.1,by omega⟩).1) 1))
           (C (dF (fun i=>(t i).2) (n+1) (by omega),
            fun j:O r2=>(t ⟨n+1+j.1,by omega⟩).2) 1):=by
         intro r1 r2 cr hr2;cases cr;cases hr2;exact dt (a':=n) (n:=n) (by omega) _ _
        exact cz (n+1-(n+1)) (n-n) (by omega) (by omega)}
       {rw[rV cb,rV b1]
        obtain⟨a',m2⟩:∃a',p.1=a'+1:=oG cb;obtain⟨b',qc⟩:∃b',n+1-p.1=b'+1:=oG (by omega);rcases p with ⟨pv,f2⟩;dsimp at m2 qc;subst m2
        have hn:∀(m:T) (hm:m=n) (t':O (m+1)->G₁×G₂) (p2:HEq t' t) (h1:a'+1+(b'+1)=m+1),dV G₁ G₂ k m (dl (by omega:(a'+1)+(m+1-(a'+1))=m+1)
            (C (1,fun i:O (a'+1)=>(t' ⟨i.1,by omega⟩).1) (1:k))
            (C (dF (fun i=>(t' i).2) (a'+1) (by omega),fun j:O (m+1-(a'+1))=>(t' ⟨a'+1+j.1,by omega⟩).2) (1:k))) =
          dl (by omega:a'+(m-a')=m)
           (e7 G₁ k a' (C (1,fun i:O (a'+1)=>(t' ⟨i.1,by omega⟩).1) 1))
           (C (dF (fun i=>(t' i).2) (a'+1) (by omega),fun j:O (m-a')=>(t' ⟨a'+1+j.1,by omega⟩).2) 1) +
          ((-1:k)^(a'+1))•dl (by omega:(a'+1)+(m-(a'+1))=m)
            (C (1,fun i:O (a'+1)=>(t' ⟨i.1,by omega⟩).1) 1)
            (e7 G₂ k (m-(a'+1)) (C (dF (fun i=>(t' i).2) (a'+1) (by omega),
             fun j:O (m-(a'+1)+1)=>(t' ⟨a'+1+j.1,by omega⟩).2) 1)):=by
         intro m hm t' p2 h1;have hh:m=a'+b'+1:=by{omega};subst hh;have hf:b'+1=a'+b'+1+1-(a'+1):=by{omega};have hd:b'+1=a'+b'+1-a':=by{omega};have h3:b'=a'+b'+1-(a'+1):=by omega
         have cz:∀(r1 r2 r3:T) (cr:b'+1=r1) (hr2:b'+1=r2) (hw:b'=r3),dV G₁ G₂ k (a'+b'+1) (dl (by omega:(a'+1)+r1=a'+b'+1+1)
             (C (1,fun i:O (a'+1)=>(t' ⟨i.1,by omega⟩).1) (1:k))
             (C (dF (fun i=>(t' i).2) (a'+1) (by omega),fun j:O r1=>(t' ⟨a'+1+j.1,by omega⟩).2) (1:k))) =
           dl (by omega:a'+r2=a'+b'+1) (e7 G₁ k a' (C (1,fun i:O (a'+1)=>(t' ⟨i.1,by omega⟩).1) 1))
            (C (dF (fun i=>(t' i).2) (a'+1) (by omega),fun j:O r2=>(t' ⟨a'+1+j.1,by omega⟩).2) 1) +
           ((-1:k)^(a'+1))•dl (by omega:(a'+1)+r3=a'+b'+1)
             (C (1,fun i:O (a'+1)=>(t' ⟨i.1,by omega⟩).1) 1)
             (e7 G₂ k r3 (C (dF (fun i=>(t' i).2) (a'+1) (by omega),
              fun j:O (r3+1)=>(t' ⟨a'+1+j.1,by omega⟩).2) 1)):=by
          intro r1 r2 r3 cr hr2 hw;cases cr;cases hr2;cases hw
          exact dk (a':=a') (b':=b') (n:=a'+b'+1) (by omega) (C (1,fun i:O (a'+1)=>(t' ⟨i.1,by omega⟩).1) (1:k))
           (C (dF (fun i=>(t' i).2) (a'+1) (by omega),fun j:O (b'+1)=>(t' ⟨a'+1+j.1,by omega⟩).2) (1:k))
         exact cz _ _ _ hf hd h3
        exact hn n rfl t HEq.rfl (by omega)}}
     simp_rw[hg,mu];congr 1;{rw[ma];simp};{rw[m8];have hne:∀x:O (n+1),x.1≠n+1:=fun x=>by{omega};simp[hne]}
    have cf:∀q:O (n+1),b0 q =C (((t 0).1,o (q.1+1) (by omega)),(⟨⟨(q.1,n-q.1),by omega⟩,(fun i:O q.1=>(t ⟨i.1+1,by omega⟩).1),(fun j:O (n-q.1)=>(t ⟨q.1+1+j.1,by omega⟩).2)⟩:dh G₁ G₂ n)) (1:k) +(∑i:O q.1,((-1:k)^(i.1+1))•C
         (((1:G₁),o (q.1+1) (by omega)),(⟨⟨(q.1,n-q.1),by omega⟩,i.castSucc.contractNth (·*·) (A (q.1+1) (by omega)),(fun j:O (n-q.1)=>(t ⟨q.1+1+j.1,by omega⟩).2)⟩:dh G₁ G₂ n)) (1:k)) +
       ((-1:k)^(q.1+1))•C (((1:G₁),o (q.1+1) (by omega)),(⟨⟨(q.1,n-q.1),by omega⟩,A q.1 (by omega),
           (fun j:O (n-q.1)=>(t ⟨q.1+1+j.1,by omega⟩).2)⟩:dh G₁ G₂ n)) (1:k):=by
     intro q;dsimp only[b0];rw[e7,d8,rq,dr,fV,r7,nP,dw,rK,rd,nQ,m8];simp only[rf,nN,dw,rK,m4,m7];have cy:(m3 q.1).contractNth (·*·) (A (q.1+1) (by omega))=A q.1 (by omega):=by{funext r;simp only[lR,m7,rW r.2];rfl};rw[cy,rx];dsimp only[A];rfl
    have cc:∀q:O (n+1),an q =((-1:k)^q.1)•C (((1:G₁),o (q.1+1) (by omega)),(⟨⟨(q.1,n-q.1),by omega⟩,A q.1 (by omega),(fun j:O (n-q.1)=>(t ⟨q.1+1+j.1,by omega⟩).2)⟩:dh G₁ G₂ n)) (1:k) +(∑r:O (n-q.1+1),((-1:k)^((q.1+r.1)+1))•C
         (((1:G₁),o q.1 (by omega)),(⟨⟨(q.1,n-q.1),by omega⟩,A q.1 (by omega),lR r (·*·) (fun j:O (n-q.1+1)=>(t ⟨q.1+j.1,by omega⟩).2)⟩ :
            dh G₁ G₂ n)) (1:k)):=by
     intro q;dsimp only[an];rw[e7,d8,rq,fV,r7,rd,r7,rd,df,dw,rK,rp,mD]
     have f1:o q.1 (by omega)*(t ⟨q.1+0,by omega⟩).2=o (q.1+1) (by omega):=by simpa[o] using (g5 (fun i=>(t i).2) q.1 (by omega)).symm
     have fg:(fun j:O (n-q.1)=>(t ⟨q.1+j.succ.1,by omega⟩).2) =(fun j:O (n-q.1)=>(t ⟨q.1+1+j.1,by omega⟩).2):=by{funext j;exact qZ (fun idx=>(t idx).2) (lU (by dsimp;omega))}
     simp only[lV];rw[f1,fg];congr 1
     refine mn rfl fun r _=>?_
     rw[rf,df,rK,rf,dw,rK,s7];congr 1;simp only[rH];ring
    have c1 :(∑q:O (n+1),d5 (t 0) (C (((1:G₁),dF (fun i:O n=>(t i.succ).2) q.1 (ow q.2)),(⟨⟨(q.1,n-q.1),by omega⟩,(fun i:O q.1=>(t (⟨i.1,by omega⟩:O n).succ).1),(fun j:O (n-q.1)=>(t (⟨q.1+j.1,by omega⟩:O n).succ).2)⟩:dh G₁ G₂ n)) (1:k))) =∑q:O (n+1),C
        (((t 0).1,o (q.1+1) (by omega)),(⟨⟨(q.1,n-q.1),by omega⟩,(fun i:O q.1=>(t ⟨i.1+1,by omega⟩).1),
          (fun j:O (n-q.1)=>(t ⟨q.1+1+j.1,by omega⟩).2)⟩:dh G₁ G₂ n)) (1:k):=by
     refine mn rfl fun q _=>?_
     rw[df];congr 1
     refine pI (pI (rK _) (jU (fun i=>(t i).2) q.1 (by omega)).symm) ?_
     refine Sigma.ext rfl (heq_of_eq (pI ?_ ?_));{funext i;rfl};{funext j;exact qZ (fun idx=>(t idx).2) (lU (by dsimp;omega))}
    have c2 :∑j:O (n+1),((-1:k)^(j.1+1))•(∑q:O (n+1),C (((1:G₁),dF (fun i=>(lR j (·*·) t i).2) q.1 (ow q.2)),(⟨⟨(q.1,n-q.1),by omega⟩,(fun i:O q.1=>(lR j (·*·) t ⟨i.1,by omega⟩).1),(fun l:O (n-q.1)=>(lR j (·*·) t ⟨q.1+l.1,by omega⟩).2)⟩:dh G₁ G₂ n)) (1:k)) =(∑q:O (n+1),(∑i:O q.1,((-1:k)^(i.1+1))•C
         (((1:G₁),o (q.1+1) (by omega)),(⟨⟨(q.1,n-q.1),by omega⟩,i.castSucc.contractNth (·*·) (A (q.1+1) (by omega)),(fun j:O (n-q.1)=>(t ⟨q.1+1+j.1,by omega⟩).2)⟩:dh G₁ G₂ n)) (1:k))) +
      (∑q:O (n+1),(∑r:O (n-q.1+1),((-1:k)^((q.1+r.1)+1))•C (((1:G₁),o q.1 (by omega)),(⟨⟨(q.1,n-q.1),by omega⟩,A q.1 (by omega),lR r (·*·) (fun j:O (n-q.1+1)=>(t ⟨q.1+j.1,by omega⟩).2)⟩ :
            dh G₁ G₂ n)) (1:k))):=by
     simp_rw[mD];rw[mH,<-mu]
     refine mn rfl fun q _=>?_
     have heq:n+1=q.1+(n-q.1+1):=by{omega};rw[<-lN (finCongr heq.symm),mc];congr 1
     {refine mn rfl fun i _=>?_
      have ca:(fun l:O n=>(((⟨i.1,by omega⟩:O (n+1)).contractNth (·*·) t) l).2) =(⟨i.1,by omega⟩:O (n+1)).contractNth (·*·) (fun l=>(t l).2):=by{funext l;simp only[lR];split_ifs <;> rfl}
      have m0:(fun l:O n=>(((⟨i.1,by omega⟩:O (n+1)).contractNth (·*·) t) l).1) =(⟨i.1,by omega⟩:O (n+1)).contractNth (·*·) (fun l=>(t l).1):=by{funext l;simp only[lR];split_ifs <;> rfl}
      have hB:dF (fun l=>(((⟨i.1,by omega⟩:O (n+1)).contractNth (·*·) t) l).2) q.1 (by omega) =o (q.1+1) (by omega):=by
       rw[ca]
       exact hJ (fun l=>(t l).2) ⟨i.1,by omega⟩ q.1 (by omega) i.2
      have hA:(fun r:O q.1=>(((⟨i.1,by omega⟩:O (n+1)).contractNth (·*·) t) ⟨r.1,by omega⟩).1) =i.castSucc.contractNth (·*·) (A (q.1+1) (by omega)):=by
       funext r
       have h1:=r0 m0 ⟨r.1,by omega⟩
       rw[h1];rcases lt_trichotomy r.1 i.1 with cx | e0 | hgt;{simp only[lR,m4,rW cx];rfl};{have cw:¬r.1 < i.1:=by{omega};simp only[lR,m4,rX cw,rW e0];rfl};{have cw:¬r.1 < i.1:=by{omega};have hne:¬r.1=i.1:=by{omega};simp only[lR,m4,rX cw,rX hne];rfl}
      have hC:(fun l:O (n-q.1)=>(((⟨i.1,by omega⟩:O (n+1)).contractNth (·*·) t) ⟨q.1+l.1,by omega⟩).2) =(fun l:O (n-q.1)=>(t ⟨q.1+1+l.1,by omega⟩).2):=by{funext l;have cw:¬q.1+l.1 < i.1:=by{omega};have hne:¬q.1+l.1=i.1:=by{omega};simp only[lR,rX cw,rX hne];exact qZ (fun idx=>(t idx).2) (lU (by dsimp;omega))}
      congr 1;congr 1;refine pI (pI rfl hB) ?_
      exact Sigma.ext rfl (heq_of_eq (pI hA hC))}
     {refine mn rfl fun r _=>?_
      have ca:(fun l:O n=>(((⟨q.1+r.1,by omega⟩:O (n+1)).contractNth (·*·) t) l).2) =(⟨q.1+r.1,by omega⟩:O (n+1)).contractNth (·*·) (fun l=>(t l).2):=by{funext l;simp only[lR];split_ifs <;> rfl}
      have hB:dF (fun l=>(((⟨q.1+r.1,by omega⟩:O (n+1)).contractNth (·*·) t) l).2) q.1 (by omega) =o q.1 (by omega):=by
       rw[ca]
       exact fW (fun l=>(t l).2) ⟨q.1+r.1,by omega⟩ q.1 (by omega)
        (by show q.1<=q.1+r.1;omega)
      have hA:(fun i:O q.1=>(((⟨q.1+r.1,by omega⟩:O (n+1)).contractNth (·*·) t) ⟨i.1,by omega⟩).1) =A q.1 (by omega):=by{funext i;have cx:i.1 < q.1+r.1:=by{omega};simp only[lR,rW cx];rfl}
      have hC:(fun l:O (n-q.1)=>(((⟨q.1+r.1,by omega⟩:O (n+1)).contractNth (·*·) t) ⟨q.1+l.1,by omega⟩).2) =lR r (·*·) (fun j:O (n-q.1+1)=>(t ⟨q.1+j.1,by omega⟩).2):=by
       funext l
       have h1:=r0 ca ⟨q.1+l.1,by omega⟩
       rw[h1];rcases lt_trichotomy l.1 r.1 with cx | e0 | hgt;{have lm:q.1+l.1 < q.1+r.1:=by{omega};simp only[lR,rW lm,rW cx];rfl};{have cv:¬q.1+l.1 < q.1+r.1:=by{omega};have cu:¬l.1 < r.1:=by{omega};have hl:q.1+l.1=q.1+r.1:=by{omega};simp only[lR,rX cv,rW hl,rX cu,rW e0];exact congrArg₂ (·*·) rfl (qZ (fun idx=>(t idx).2) (lU (by dsimp;omega)))};{have cv:¬q.1+l.1 < q.1+r.1:=by{omega};have k3:¬q.1+l.1=q.1+r.1:=by{omega};have cu:¬l.1 < r.1:=by{omega};have k2:¬l.1=r.1:=by{omega};simp only[lR,rX cv,rX k3,rX cu,rX k2];exact qZ (fun idx=>(t idx).2) (lU (by dsimp;omega))}
      congr 1;congr 1;refine pI (pI rfl hB) ?_
      exact Sigma.ext rfl (heq_of_eq (pI hA hC))}
    have hr :∑p:O (n+2),dV G₁ G₂ k n (C (((1:G₁),dF (fun i=>(t i).2) p.1 (ow p.2)),(⟨⟨(p.1,n+1-p.1),by omega⟩,(fun i:O p.1=>(t ⟨i.1,by omega⟩).1),(fun j:O (n+1-p.1)=>(t ⟨p.1+j.1,by omega⟩).2)⟩:dh G₁ G₂ (n+1))) (1:k)) =(∑q:O (n+1),b0 q)+(∑q:O (n+1),an q):=p1
    rw[hr,c1,c2];simp_rw[cf,cc,mu]
    have e1 :(∑q:O (n+1),((-1:k)^(q.1+1))•C (((1:G₁),o (q.1+1) (by omega)),(⟨⟨(q.1,n-q.1),by omega⟩,A q.1 (by omega),(fun j:O (n-q.1)=>(t ⟨q.1+1+j.1,by omega⟩).2)⟩:dh G₁ G₂ n)) (1:k)) +(∑q:O (n+1),((-1:k)^q.1)•C
         (((1:G₁),o (q.1+1) (by omega)),(⟨⟨(q.1,n-q.1),by omega⟩,A q.1 (by omega),
           (fun j:O (n-q.1)=>(t ⟨q.1+1+j.1,by omega⟩).2)⟩:dh G₁ G₂ n)) (1:k))=0:=by
     rw[<-mu]
     refine mz fun q _=>?_
     rw[<-sp,rF];have : (-1:k)^q.1 * -1+(-1:k)^q.1=0:=by{ring};rw[this,rn]
    have m1:∀a b c d e:d7 (G₁×G₂) k (dh G₁ G₂ n),
      c+d=0->(a+b+c)+(d+e)=a+(b+e):=fun a b c d e h=>by
     calc (a+b+c)+(d+e)=(a+(b+e))+(c+d):=by abel
       _=a+(b+e):=by rw[h,rj]
    exact m1 _ _ _ _ _ e1}
  exact lF s0 x
lemma gM{k:Type}[qQ k](V:T->Type)[∀n,qD (V n)][∀n,qR k (V n)](d:∀n,V n →ₗ[k] V (n+1))(hd:∀n x,d (n+1) (d n x)=0):∃(p:∀n,V n →ₗ[k] V n) (s:∀n,V (n+1) →ₗ[k] V n),(∀n x,d n (p n x)=0)/\ (∀n x,p (n+1) (d n x)=0)/\ (∀x,s 0 (d 0 x)=x-p 0 x)/\ (∀n x,d n (s n x)+s (n+1) (d (n+1) x)=x-p (n+1) x):=by
 classical
 let Z:∀n,qG k (V n):=fun n=>LinearMap.ker (d n);let o:∀n,qG k (V n):=fun n=>match n with | 0=>⊥ | m+1=>nO (d m)
 have hf:∀n,o n<=Z n:=by
  intro n;cases n with
  | zero=>exact bot_le
  | succ m=>
   rintro _ ⟨x,rfl⟩;exact hd m x
 let E:∀n,qG k (V n):=fun n=>(q6 (Z n)).choose;have cc:∀n,IsCompl (Z n) (E n):=fun n=>(q6 (Z n)).choose_spec;let c0:∀n,qG k (Z n):=fun n=>(o n).comap (Z n).subtype;let c2:∀n,qG k (Z n):=fun n=>(q6 (c0 n)).choose;have cr:∀n,IsCompl (c0 n) (c2 n):=fun n=>(q6 (c0 n)).choose_spec;let S:∀n,V n →ₗ[k] Z n:=fun n=>q5 (Z n) (E n) (cc n);let b1:∀n,V n →ₗ[k] E n:=fun n=>q5 (E n) (Z n) (cc n).symm;let an:∀n,Z n →ₗ[k] c0 n:=fun n=>q5 (c0 n) (c2 n) (cr n);let b0:∀n,Z n →ₗ[k] c2 n:=fun n=>q5 (c2 n) (c0 n) (cr n).symm;have ca:∀n (x:V n),(S n x:V n)+(b1 n x:V n)=x:=by{intro n x;have hx:x∈Z n ⊔ E n:=by{rw[(cc n).sup_eq_top];trivial};rcases Submodule.mem_sup.mp hx with ⟨u,hu,v,hv,rfl⟩;have hz:S n (u+v)=⟨u,hu⟩:=by{rw[r7];dsimp only[S];rw[q2 (cc n) ⟨u,hu⟩,q4 (cc n) ⟨v,hv⟩,rj]};have he:b1 n (u+v)=⟨v,hv⟩:=by{rw[r7];dsimp only[b1];rw[q4 (cc n).symm ⟨u,hu⟩,q2 (cc n).symm ⟨v,hv⟩,ri]};rw[hz,he]};have cu:∀n (z:Z n),(an n z:Z n)+(b0 n z:Z n)=z:=by{intro n z;have hz:z∈c0 n ⊔ c2 n:=by{rw[(cr n).sup_eq_top];trivial};rcases Submodule.mem_sup.mp hz with ⟨u,hu,v,hv,rfl⟩;have hb:an n (u+v)=⟨u,hu⟩:=by{rw[r7];dsimp only[an];rw[q2 (cr n) ⟨u,hu⟩,q4 (cr n) ⟨v,hv⟩,rj]};have hh:b0 n (u+v)=⟨v,hv⟩:=by{rw[r7];dsimp only[b0];rw[q4 (cr n).symm ⟨u,hu⟩,q2 (cr n).symm ⟨v,hv⟩,ri]};rw[hb,hh]};let p:∀n,V n →ₗ[k] V n:=fun n=>(Z n).subtype.comp ((c2 n).subtype.comp ((b0 n).comp (S n)));let dE:∀n,E n →ₗ[k] o (n+1):=fun n=>(d n).codRestrict (o (n+1)) (fun x=>⟨x,rfl⟩) |>.comp (E n).subtype
 have cb:∀n,nw (dE n):=by{intro n;constructor;{rw[injective_iff_map_eq_zero];intro e he;have h0:d n e.1=0:=qZ qa he;have e0:e.1∈Z n ⊓ E n:=⟨h0,e.2⟩;rw[(cc n).inf_eq_bot] at e0;exact U e0};{rintro⟨_,⟨x,rfl⟩⟩;refine⟨b1 n x,U ?_⟩;change d n (b1 n x).1=d n x;have hx:=ca n x;have hz:d n (S n x).1=0:=(S n x).2;conv_rhs=>{rw[<-hx]};rw[r7,hz,ri]}}
 let cw:∀n,o (n+1) →ₗ[k] E n:=fun n=>(nM (dE n) (cb n)).symm.toLinearMap;let cF:∀n,V (n+1) →ₗ[k] o (n+1):=fun n=>{toFun:=fun x=>⟨((an (n+1) (S (n+1) x):Z (n+1)):V (n+1)),(an (n+1) (S (n+1) x)).2⟩,map_add':=fun x y=>U (by simp),map_smul':=fun c x=>U (by simp)};let s:∀n,V (n+1) →ₗ[k] V n:=fun n=>(E n).subtype.comp ((cw n).comp (cF n))
 have cz:∀n (x:V n),s n (d n x)=(b1 n x:V n):=by
  intro n x;have c1:d n x∈Z (n+1):=hd n x;have cf:S (n+1) (d n x)=⟨d n x,c1⟩:=q2 (cc (n+1)) ⟨d n x,c1⟩;have cv:(⟨d n x,c1⟩:Z (n+1))∈c0 (n+1):=⟨x,rfl⟩
  have cy:cF n (d n x)=dE n (b1 n x):=by{apply U;change((an (n+1) (S (n+1) (d n x)):Z (n+1)):V (n+1))=d n (b1 n x).1;rw[cf];dsimp only[an];rw[q2 (cr (n+1)) ⟨⟨d n x,c1⟩,cv⟩];have hx:=ca n x;have hz:d n (S n x).1=0:=(S n x).2;change d n x=_;conv_lhs=>{rw[<-hx]};rw[r7,hz,ri]}
  change(cw n (cF n (d n x)):V n)=_;rw[cy];exact qZ qa ((nM (dE n) (cb n)).symm_apply_apply (b1 n x))
 have e2:∀n (x:V (n+1)),d n (s n x)=(cF n x:V (n+1)):=by{intro n x;have h:=(nM (dE n) (cb n)).apply_symm_apply (cF n x);exact qZ qa h};refine⟨p,s,?_,?_,?_,?_⟩;{intro n x;exact((b0 n (S n x):Z n)).2};{intro n x;have c1:d n x∈Z (n+1):=hd n x;have cf:S (n+1) (d n x)=⟨d n x,c1⟩:=q2 (cc (n+1)) ⟨d n x,c1⟩;have cv:(⟨d n x,c1⟩:Z (n+1))∈c0 (n+1):=⟨x,rfl⟩;change((b0 (n+1) (S (n+1) (d n x)):Z (n+1)):V (n+1))=0;rw[cf];dsimp only[b0];rw[q4 (cr (n+1)).symm ⟨⟨d n x,c1⟩,cv⟩];rfl};{intro x;rw[cz 0 x];have h0:an 0 (S 0 x)=0:=by{apply U;apply U;exact(an 0 (S 0 x)).2};have cx:=qZ qa (cu 0 (S 0 x));change((an 0 (S 0 x):Z 0):V 0)+p 0 x=(S 0 x:V 0) at cx;rw[h0] at cx;have f2:p 0 x=(S 0 x:V 0):=by{simpa using cx};rw[f2,eq_sub_iff_add_eq,rA];exact ca 0 x}
 {intro n x
  rw[e2 n x,cz (n+1) x];have e1:=qZ qa (cu (n+1) (S (n+1) x));change(cF n x:V (n+1))+p (n+1) x=(S (n+1) x:V (n+1)) at e1;have f0:=ca (n+1) x;rw[eq_sub_iff_add_eq]
  calc (cF n x:V (n+1))+(b1 (n+1) x:V (n+1))+p (n+1) x
      = ((cF n x:V (n+1))+p (n+1) x)+(b1 (n+1) x:V (n+1)):=by abel
    _=(S (n+1) x:V (n+1))+(b1 (n+1) x:V (n+1)):=by rw[e1]
    _=x:=f0}
inductive et {G₁ G₂ k:Type} [J G₁] [J G₂] [qQ k] :
  ∀n,F (G₁×G₂) (L (G₁×G₂) k) n->Prop
 | zero {n}:et n 0
 | add {n} {x y}:et n x->et n y->et n (x+y)
 | cup {a b} (α:F G₁ (L G₁ k) a) (β:F G₂ (L G₂ k) b) :
   et (a+b)
    (bu
     (b5 (ob G₁ G₂) (L G₁ k) a α)
     (b5 (oe G₁ G₂) (L G₂ k) b β))
lemma aY{G₁ G₂ k:Type}[J G₁][J G₂][qQ k]{ι:Type}(s:qM ι)(n:T)(f:ι->F (G₁×G₂) (L (G₁×G₂) k) n)(o:∀i∈s,et n (f i)):et n (∑i∈s,f i):=by
 classical
 induction s using mw with|empty=>simpa using et.zero|insert a s ha S=>{rw[mo ha];exact et.add (o a (mV a s)) (S fun i hi=>o i (mW hi))}
lemma ep{k an c1 c0 b1:Type}[qF k][qK an][qY an](o:(an->k) →ₗ[k] (c0->k))(S:(c1->k) →ₗ[k] (b1->k))(γ:an->c1->k)(u':c0)(v':b1):o (fun u=>S (fun v=>γ u v) v') u'=S (fun v=>o (fun u=>γ u v) u') v':=by
 have b0:∀(f:an->k),f=∑a:an,f a•pw a (1:k):=by{intro f;funext x;simp[mG,pC]}
 have hT:∀(f:an->k),o f u'=∑a:an,f a*o (pw a 1) u':=by
  intro f;conv_lhs=>{rw[b0 f]};rw[rd,mG]
  refine mn rfl fun a _=>?_
  rw[rf,px,rT]
 rw[hT]
 have hU:(fun v=>o (fun u=>γ u v) u') =∑a:an,o (pw a 1) u'•(fun v=>γ a v):=by
  funext v;rw[hT,mG]
  refine mn rfl fun a _=>?_
  rw[px,rT,rz]
 rw[hU,rd,mG]
 refine mn rfl fun a _=>?_
 rw[rf,px,rT,rz]
lemma fz{G₁ G₂ k:Type}[J G₁][J G₂][qL G₁][qL G₂][qQ k](n:T)(z:F (G₁×G₂) (L (G₁×G₂) k) n):et n z:=by
 classical
 have _:qK G₁:=nl G₁;have _:qK G₂:=nl G₂;let d₁:∀m,((O m->G₁)->k) →ₗ[k] ((O (m+1)->G₁)->k):=fun m=>{toFun:=fun α u=>d4 α (e7 G₁ k m (C (1,u) 1)),map_add':=fun α β=>funext fun u=>fn α β _,map_smul':=fun c α=>by{funext u;have sj:∀x:d7 G₁ k (O m->G₁),d4 (c•α) x=c*d4 α x:=by{intro x;induction x using n5 with|zero=>simp|add hs hr h₁ h₂=>rw[r7,r7,h₁,h₂,sl]|single p r=>rw[d3,d3,px,rT];ring};exact sj _}};let d₂:∀m,((O m->G₂)->k) →ₗ[k] ((O (m+1)->G₂)->k):=fun m=>{toFun:=fun β v=>d4 β (e7 G₂ k m (C (1,v) 1)),map_add':=fun α β=>funext fun v=>fn α β _,map_smul':=fun c β=>by{funext v;have sj:∀x:d7 G₂ k (O m->G₂),d4 (c•β) x=c*d4 β x:=by{intro x;induction x using n5 with|zero=>simp|add hs hr h₁ h₂=>rw[r7,r7,h₁,h₂,sl]|single p r=>rw[d3,d3,px,rT];ring};exact sj _}};have hn:∀m α,d₁ (m+1) (d₁ m α)=0:=fun m α=>(g2 G₁ k).bE.c3 m α;have hl:∀m β,d₂ (m+1) (d₂ m β)=0:=fun m β=>(g2 G₂ k).bE.c3 m β;obtain⟨p₁,s₁,cr,k2,hg,cy⟩:=gM _ d₁ hn;obtain⟨p₂,s₂,e2,tg,hd,cx⟩:=gM _ d₂ hl
 have c2:∀(m b':T) (h:0+(b'+1)=m+1) (γ:(dJ G₁ G₂ k).bE.obj m) (u:O 0->G₁) (v:O (b'+1)->G₂),(dJ G₁ G₂ k).bE.d m γ ⟨⟨(0,b'+1),h⟩,u,v⟩ =d₂ b' (fun v'=>γ ⟨⟨(0,b'),by omega⟩,u,v'⟩) v:=by
  intro m b' h γ u v;let cf:dh G₁ G₂ m->k:=fun x=>γ x;change d4 cf (dV G₁ G₂ k m (C (1,⟨⟨(0,b'+1),h⟩,u,v⟩) 1))=_;rw[dV,d8,rq,dr,fN]
  have f0:∀y:d7 G₂ k (O b'->G₂),d4 cf (dl (by omega:0+b'=m) (C (1,u) 1) y) =d4 (fun v'=>cf ⟨⟨(0,b'),by omega⟩,u,v'⟩) y:=by{intro y;induction y using n5 with|zero=>simp|add t5 t4 h₁ h₂=>rw[r7,r7,r7,h₁,h₂]|single p c=>{rcases p with ⟨g₂,v'⟩;rw[dw,rL,d3,d3]}}
  exact f0 _
 have ca:∀(m a':T) (h:(a'+1)+0=m+1) (γ:(dJ G₁ G₂ k).bE.obj m) (u:O (a'+1)->G₁) (v:O 0->G₂),(dJ G₁ G₂ k).bE.d m γ ⟨⟨(a'+1,0),h⟩,u,v⟩ =d₁ a' (fun S=>γ ⟨⟨(a',0),by omega⟩,S,v⟩) u:=by
  intro m a' h γ u v;let cf:dh G₁ G₂ m->k:=fun x=>γ x;change d4 cf (dV G₁ G₂ k m (C (1,⟨⟨(a'+1,0),h⟩,u,v⟩) 1))=_;rw[dV,d8,rq,dr,fN]
  have f0:∀x:d7 G₁ k (O a'->G₁),d4 cf (dl (by omega:a'+0=m) x (C (1,v) 1)) =d4 (fun S=>cf ⟨⟨(a',0),by omega⟩,S,v⟩) x:=by{intro x;induction x using n5 with|zero=>simp|add hs hr h₁ h₂=>rw[r7,nP,r7,r7,h₁,h₂]|single p c=>{rcases p with ⟨g₁,S⟩;rw[dw,rK,d3,d3]}}
  exact f0 _
 have cb:∀(m a' b':T) (h:(a'+1)+(b'+1)=m+1) (γ:(dJ G₁ G₂ k).bE.obj m) (u:O (a'+1)->G₁) (v:O (b'+1)->G₂),(dJ G₁ G₂ k).bE.d m γ ⟨⟨(a'+1,b'+1),h⟩,u,v⟩ =d₁ a' (fun S=>γ ⟨⟨(a',b'+1),by omega⟩,S,v⟩) u +(-1:k)^(a'+1)*d₂ b' (fun v'=>γ ⟨⟨(a'+1,b'),by omega⟩,u,v'⟩) v:=by
  intro m a' b' h γ u v;let cf:dh G₁ G₂ m->k:=fun x=>γ x;change d4 cf (dV G₁ G₂ k m (C (1,⟨⟨(a'+1,b'+1),h⟩,u,v⟩) 1))=_;rw[dV,d8,rq,dr,fN,r7,rf,rT];congr 1
  {have f0:∀x:d7 G₁ k (O a'->G₁),d4 cf (dl (by omega:a'+(b'+1)=m) x (C (1,v) 1)) =
      d4 (fun S=>cf ⟨⟨(a',b'+1),by omega⟩,S,v⟩) x:=by
    intro x;induction x using n5 with|zero=>simp|add hs hr h₁ h₂=>rw[r7,nP,r7,r7,h₁,h₂]|single p c=>{rcases p with ⟨g₁,S⟩;rw[dw,rK,d3,d3]}
   exact f0 _}
  {congr 1
   have f0:∀y:d7 G₂ k (O b'->G₂),d4 cf (dl (by omega:(a'+1)+b'=m) (C (1,u) 1) y) =d4 (fun v'=>cf ⟨⟨(a'+1,b'),by omega⟩,u,v'⟩) y:=by{intro y;induction y using n5 with|zero=>simp|add t5 t4 h₁ h₂=>rw[r7,r7,r7,h₁,h₂]|single p c=>{rcases p with ⟨g₂,v'⟩;rw[dw,rL,d3,d3]}}
   exact f0 _}
 let t3:iC (g2 (G₁×G₂) k).bE n:=(aR (G₁×G₂) k n).symm z;obtain⟨zT,tm⟩:=((AW G₁ G₂ k).dual_bijective n).2 t3;obtain⟨γ,rfl⟩:=aN zT;let cc:∀m,(dJ G₁ G₂ k).bE.obj m->(dJ G₁ G₂ k).bE.obj m:=fun m η ⟨⟨(a,b),o⟩,u,v⟩=>p₁ a (fun S=>p₂ b (fun v'=>η ⟨⟨(a,b),o⟩,S,v'⟩) v) u
 have cu:∀m η,(dJ G₁ G₂ k).bE.d m (cc m η)=0:=by
  intro m η;funext ⟨⟨⟨a,b⟩,o⟩,u,v⟩
  match a,b,o with
  | 0,b'+1,o=>
   rw[c2 m b' o];rw[<-ep (p₁ 0) (d₂ b')]
   have h0:(fun S=>d₂ b' (p₂ b' (fun b0=>η ⟨⟨(0,b'),by omega⟩,S,b0⟩)) v)=0:=by{funext S;rw[e2];rfl}
   rw[h0,r8];rfl
  | a'+1,0,o=>
   rw[ca m a' o]
   change d₁ a' (p₁ a' (fun S=>p₂ 0 (fun v'=>η ⟨⟨(a',0),by omega⟩,S,v'⟩) v)) u=0
   rw[cr];rfl
  | a'+1,b'+1,o=>
   rw[cb m a' b' o]
   have h1:d₁ a' (p₁ a' (fun S=>p₂ (b'+1) (fun v'=>η ⟨⟨(a',b'+1),by omega⟩,S,v'⟩) v)) u=0:=by{rw[cr];rfl}
   have h2:d₂ b' (fun v'=>p₁ (a'+1) (fun S=>p₂ b' (fun b0=>η ⟨⟨(a'+1,b'),by omega⟩,S,b0⟩) v') u) v=0:=by
    rw[<-ep (p₁ (a'+1)) (d₂ b')]
    have h0:(fun S=>d₂ b' (p₂ b' (fun b0=>η ⟨⟨(a'+1,b'),by omega⟩,S,b0⟩)) v)=0:=by{funext S;rw[e2];rfl}
    rw[h0,r8];rfl
   change d₁ a' (p₁ a' _) u+(-1:k)^(a'+1)*d₂ b' (fun v'=>p₁ (a'+1) _ u) v=0;rw[h1,h2,rM,rj]
 let f2:∀m,(dJ G₁ G₂ k).bE.obj (m+1)->(dJ G₁ G₂ k).bE.obj m:=fun m η ⟨⟨(a,b),o⟩,u,v⟩=>
   s₁ a (fun S=>η ⟨⟨(a+1,b),by omega⟩,S,v⟩) u +
   (-1:k)^a*p₁ a (fun S=>s₂ b (fun v'=>η ⟨⟨(a,b+1),by omega⟩,S,v'⟩) v) u
 have h3:bw γ=bw (⟨cc n γ.1,cu n γ.1⟩:dW (dJ G₁ G₂ k).bE n):=by
  rw[<-rJ,<-rb]
  cases n with
  | zero=>
   rw[aj];funext ⟨⟨⟨a,b⟩,o⟩,u,v⟩
   match a,b,o with
   | 0,0,o=>
    have tj:(dJ G₁ G₂ k).bE.d 0 γ.1=0:=γ.2;have th:∀(S:O 1->G₁) (v':O 0->G₂),d₁ 0 (fun c0=>γ.1 ⟨⟨(0,0),rfl⟩,c0,v'⟩) S=0:=by{intro S v';have h:=r0 tj ⟨⟨(1,0),rfl⟩,S,v'⟩;rwa[ca 0 0 rfl] at h};have ti:∀(S:O 0->G₁) (v':O 1->G₂),d₂ 0 (fun b0=>γ.1 ⟨⟨(0,0),rfl⟩,S,b0⟩) v'=0:=by{intro S v';have h:=r0 tj ⟨⟨(0,1),rfl⟩,S,v'⟩;rwa[c2 0 0 rfl] at h};have h1:(fun S=>γ.1 ⟨⟨(0,0),rfl⟩,S,v⟩)-p₁ 0 (fun S=>γ.1 ⟨⟨(0,0),rfl⟩,S,v⟩)=0:=by{rw[<-hg];have : d₁ 0 (fun S=>γ.1 ⟨⟨(0,0),rfl⟩,S,v⟩)=0:=funext fun S=>th S v;rw[this,r8]};have h2:∀S,(fun v'=>γ.1 ⟨⟨(0,0),rfl⟩,S,v'⟩)-p₂ 0 (fun v'=>γ.1 ⟨⟨(0,0),rfl⟩,S,v'⟩)=0:=by{intro S;rw[<-hd];have : d₂ 0 (fun v'=>γ.1 ⟨⟨(0,0),rfl⟩,S,v'⟩)=0:=funext fun v'=>ti S v';rw[this,r8]};change γ.1 ⟨⟨(0,0),rfl⟩,u,v⟩-p₁ 0 (fun S=>p₂ 0 (fun v'=>γ.1 ⟨⟨(0,0),rfl⟩,S,v'⟩) v) u=0;have m2:(fun S=>p₂ 0 (fun v'=>γ.1 ⟨⟨(0,0),rfl⟩,S,v'⟩) v) =(fun S=>γ.1 ⟨⟨(0,0),rfl⟩,S,v⟩):=by{funext S;exact(sub_eq_zero.mp (r0 (h2 S) v)).symm};rw[m2];exact r0 h1 u
   | 0,_+1,o=>exact rZ o (by dsimp;omega)
   | _+1,_,o=>exact rZ o (by dsimp;omega)
  | succ m=>
   rw[ai];refine⟨f2 m γ.1,?_⟩;funext ⟨⟨⟨a,b⟩,o⟩,u,v⟩;have tp:(dJ G₁ G₂ k).bE.d (m+1) γ.1=0:=γ.2;have qc:f2 (m+1) ((dJ G₁ G₂ k).bE.d (m+1) γ.1) ⟨⟨(a,b),o⟩,u,v⟩=0:=by{rw[tp];have ta:s₂ b (0:(O (b+1)->G₂)->k)=0:=r8 _;have tc:p₁ a (0:(O a->G₁)->k)=0:=r8 _;have tb:s₁ a (0:(O (a+1)->G₁)->k)=0:=r8 _;change s₁ a 0 u+(-1:k)^a*p₁ a (fun _=>s₂ b 0 v) u=0;rw[tb,ta];change 0+(-1:k)^a*p₁ a 0 u=0;rw[tc];simp}
   have pz :(dJ G₁ G₂ k).bE.d m (f2 m γ.1) ⟨⟨(a,b),o⟩,u,v⟩ +f2 (m+1) ((dJ G₁ G₂ k).bE.d (m+1) γ.1) ⟨⟨(a,b),o⟩,u,v⟩ =γ.1 ⟨⟨(a,b),o⟩,u,v⟩-cc (m+1) γ.1 ⟨⟨(a,b),o⟩,u,v⟩:=by
    clear qc
    have p1 :f2 (m+1) ((dJ G₁ G₂ k).bE.d (m+1) γ.1) ⟨⟨(a,b),o⟩,u,v⟩ =s₁ a (d₁ a (fun S=>γ.1 ⟨⟨(a,b),o⟩,S,v⟩)) u +
       (match b,o with
        | 0,_=>0
        | b'+1,tl=>(-1:k)^(a+1) *s₁ a (fun S=>d₂ b' (fun v'=>γ.1 ⟨⟨(a+1,b'),by omega⟩,S,v'⟩) v) u) +
       p₁ a (fun S=>s₂ b (d₂ b (fun v'=>γ.1 ⟨⟨(a,b),o⟩,S,v'⟩)) v) u:=by
     dsimp only[f2]
     have m1 :s₁ a (fun S=>(dJ G₁ G₂ k).bE.d (m+1) γ.1 ⟨⟨(a+1,b),by omega⟩,S,v⟩) u =s₁ a (d₁ a (fun S=>γ.1 ⟨⟨(a,b),o⟩,S,v⟩)) u +
       (match b,o with
        | 0,_=>0
        | b'+1,tl=>(-1:k)^(a+1) *
          s₁ a (fun S=>d₂ b' (fun v'=>γ.1 ⟨⟨(a+1,b'),by omega⟩,S,v'⟩) v) u):=by
      cases b with
      | zero=>
       simp_rw[ca (m+1) a (by omega)];simp
      | succ b'=>
       simp_rw[cb (m+1) a b' (by omega)]
       have hh:(fun S=>d₁ a (fun c0=>γ.1 ⟨⟨(a,b'+1),o⟩,c0,v⟩) S +(-1:k)^(a+1)*d₂ b' (fun v'=>γ.1 ⟨⟨(a+1,b'),by omega⟩,S,v'⟩) v) =d₁ a (fun c0=>γ.1 ⟨⟨(a,b'+1),o⟩,c0,v⟩) +((-1:k)^(a+1))•(fun S=>d₂ b' (fun v'=>γ.1 ⟨⟨(a+1,b'),by omega⟩,S,v'⟩) v):=rfl
       rw[hh,r7,rf];rfl
     have m0 :(-1:k)^a *p₁ a (fun S=>s₂ b (fun v'=>(dJ G₁ G₂ k).bE.d (m+1) γ.1 ⟨⟨(a,b+1),by omega⟩,S,v'⟩) v) u =p₁ a (fun S=>s₂ b (d₂ b (fun v'=>γ.1 ⟨⟨(a,b),o⟩,S,v'⟩)) v) u:=by
      cases a with
      | zero=>
       simp_rw[c2 (m+1) b (by omega)];simp
      | succ a'=>
       simp_rw[cb (m+1) a' b (by omega)]
       have te:(fun S=>s₂ b (fun v'=>
         d₁ a' (fun c0=>γ.1 ⟨⟨(a',b+1),by omega⟩,c0,v'⟩) S +
         (-1:k)^(a'+1)*d₂ b (fun b0=>γ.1 ⟨⟨(a'+1,b),o⟩,S,b0⟩) v') v) =
        (fun S=>d₁ a' (fun c0=>s₂ b (fun v'=>γ.1 ⟨⟨(a',b+1),by omega⟩,c0,v'⟩) v) S) +
        ((-1:k)^(a'+1))•(fun S=>s₂ b (d₂ b (fun b0=>γ.1 ⟨⟨(a'+1,b),o⟩,S,b0⟩)) v):=by
        funext S
        have tk:(fun v'=>d₁ a' (fun c0=>γ.1 ⟨⟨(a',b+1),by omega⟩,c0,v'⟩) S +(-1:k)^(a'+1)*d₂ b (fun b0=>γ.1 ⟨⟨(a'+1,b),o⟩,S,b0⟩) v') =(fun v'=>d₁ a' (fun c0=>γ.1 ⟨⟨(a',b+1),by omega⟩,c0,v'⟩) S) +((-1:k)^(a'+1))•d₂ b (fun b0=>γ.1 ⟨⟨(a'+1,b),o⟩,S,b0⟩):=rfl
        rw[tk,r7,rf,py,px,rT,<-ep (d₁ a') (s₂ b)];rfl
       rw[te,r7,rf,k2];simp only[ri,px,rT,<-ry,<-pow_two];have sc:((-1:k)^(a'+1))^2=1:=by{rw[<-se,rz,se];norm_num};rw[sc,rL]
     rw[m1,m0]
    rw[p1]
    match a,b,o,u,v with
    | 0,0,o,_,_=>exact rZ o (by dsimp;omega)
    | 0,b'+1,o,u,v=>
     rw[c2 m b' o];dsimp only[f2]
     have hh:(fun v'=>s₁ 0 (fun S=>γ.1 ⟨⟨(1,b'),by omega⟩,S,v'⟩) u +(-1:k)^0*p₁ 0 (fun S=>s₂ b' (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩) v') u) =(fun v'=>s₁ 0 (fun S=>γ.1 ⟨⟨(1,b'),by omega⟩,S,v'⟩) u) +(fun v'=>p₁ 0 (fun S=>s₂ b' (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩) v') u):=by{funext v';simp}
     rw[hh,r7,py,<-ep (s₁ 0) (d₂ b'),<-ep (p₁ 0) (d₂ b')];have e1:=r0 (hg (fun S=>γ.1 ⟨⟨(0,b'+1),o⟩,S,v⟩)) u;have e0:∀S,d₂ b' (s₂ b' (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩)) v +s₂ (b'+1) (d₂ (b'+1) (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩)) v =γ.1 ⟨⟨(0,b'+1),o⟩,S,v⟩-p₂ (b'+1) (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩) v:=fun S=>r0 (cx b' (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩)) v;have cw :p₁ 0 (fun S=>d₂ b' (s₂ b' (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩)) v) u +p₁ 0 (fun S=>s₂ (b'+1) (d₂ (b'+1) (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩)) v) u =p₁ 0 (fun S=>γ.1 ⟨⟨(0,b'+1),o⟩,S,v⟩) u -cc (m+1) γ.1 ⟨⟨(0,b'+1),o⟩,u,v⟩:=by{rw[<-py,<-r7];have hf:(fun S=>d₂ b' (s₂ b' (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩)) v) +(fun S=>s₂ (b'+1) (d₂ (b'+1) (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩)) v) =(fun S=>γ.1 ⟨⟨(0,b'+1),o⟩,S,v⟩) -(fun S=>p₂ (b'+1) (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩) v):=by{funext S;exact e0 S};rw[hf,rb];rfl};simp only[ri,rE,neg_mul,rL]
     calc
       s₁ 0 (fun S=>d₂ b' (fun v'=>γ.1 ⟨⟨(1,b'),by omega⟩,S,v'⟩) v) u +
           p₁ 0 (fun S=>d₂ b' (s₂ b' (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩)) v) u +
         (s₁ 0 (d₁ 0 (fun S=>γ.1 ⟨⟨(0,b'+1),o⟩,S,v⟩)) u +
           -(s₁ 0 (fun S=>d₂ b' (fun v'=>γ.1 ⟨⟨(1,b'),by omega⟩,S,v'⟩) v) u) +
           p₁ 0 (fun S=>s₂ (b'+1) (d₂ (b'+1) (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩)) v) u)
         = s₁ 0 (d₁ 0 (fun S=>γ.1 ⟨⟨(0,b'+1),o⟩,S,v⟩)) u +
           (p₁ 0 (fun S=>d₂ b' (s₂ b' (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩)) v) u +
            p₁ 0 (fun S=>s₂ (b'+1) (d₂ (b'+1) (fun b0=>γ.1 ⟨⟨(0,b'+1),o⟩,S,b0⟩)) v) u):=by
           abel
       _=(γ.1 ⟨⟨(0,b'+1),o⟩,u,v⟩-p₁ 0 (fun S=>γ.1 ⟨⟨(0,b'+1),o⟩,S,v⟩) u) +
           (p₁ 0 (fun S=>γ.1 ⟨⟨(0,b'+1),o⟩,S,v⟩) u-cc (m+1) γ.1 ⟨⟨(0,b'+1),o⟩,u,v⟩):=
           congrArg₂ (·+·) e1 cw
       _=γ.1 ⟨⟨(0,b'+1),o⟩,u,v⟩-cc (m+1) γ.1 ⟨⟨(0,b'+1),o⟩,u,v⟩:=by
           abel
    | a'+1,0,o,u,v=>
     rw[ca m a' o];dsimp only[f2]
     have hh:(fun S=>s₁ a' (fun c0=>γ.1 ⟨⟨(a'+1,0),o⟩,c0,v⟩) S +(-1:k)^a'*p₁ a' (fun c0=>s₂ 0 (fun v'=>γ.1 ⟨⟨(a',1),by omega⟩,c0,v'⟩) v) S) =s₁ a' (fun c0=>γ.1 ⟨⟨(a'+1,0),o⟩,c0,v⟩) +((-1:k)^a')•p₁ a' (fun c0=>s₂ 0 (fun v'=>γ.1 ⟨⟨(a',1),by omega⟩,c0,v'⟩) v):=rfl
     rw[hh,r7,rf,cr,ro,rj];have e1:=r0 (cy a' (fun c0=>γ.1 ⟨⟨(a'+1,0),o⟩,c0,v⟩)) u;have e0:∀S,s₂ 0 (d₂ 0 (fun v'=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v'⟩)) v =γ.1 ⟨⟨(a'+1,0),o⟩,S,v⟩-p₂ 0 (fun v'=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v'⟩) v:=fun S=>r0 (hd (fun v'=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v'⟩)) v;have t0 :p₁ (a'+1) (fun S=>s₂ 0 (d₂ 0 (fun v'=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v'⟩)) v) u =p₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v⟩) u-cc (m+1) γ.1 ⟨⟨(a'+1,0),o⟩,u,v⟩:=by{have hf:(fun S=>s₂ 0 (d₂ 0 (fun v'=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v'⟩)) v) =(fun S=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v⟩) -(fun S=>p₂ 0 (fun v'=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v'⟩) v):=by{funext S;exact e0 S};rw[hf,rb];rfl};rw[rj,t0]
     calc
       d₁ a' (s₁ a' (fun c0=>γ.1 ⟨⟨(a'+1,0),o⟩,c0,v⟩)) u +
         (s₁ (a'+1) (d₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v⟩)) u +
           (p₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v⟩) u-cc (m+1) γ.1 ⟨⟨(a'+1,0),o⟩,u,v⟩))
         = (d₁ a' (s₁ a' (fun c0=>γ.1 ⟨⟨(a'+1,0),o⟩,c0,v⟩)) u +
             s₁ (a'+1) (d₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v⟩)) u) +
           (p₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v⟩) u-cc (m+1) γ.1 ⟨⟨(a'+1,0),o⟩,u,v⟩):=by
           abel
       _=(γ.1 ⟨⟨(a'+1,0),o⟩,u,v⟩-p₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v⟩) u) +
           (p₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+1,0),o⟩,S,v⟩) u-cc (m+1) γ.1 ⟨⟨(a'+1,0),o⟩,u,v⟩):=
           qZ (· + _) e1
       _=γ.1 ⟨⟨(a'+1,0),o⟩,u,v⟩-cc (m+1) γ.1 ⟨⟨(a'+1,0),o⟩,u,v⟩:=by
           abel
    | a'+1,b'+1,o,u,v=>
     rw[cb m a' b' o];dsimp only[f2]
     have t2:(fun S=>s₁ a' (fun c0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,c0,v⟩) S +(-1:k)^a'*p₁ a' (fun c0=>s₂ (b'+1) (fun v'=>γ.1 ⟨⟨(a',b'+2),by omega⟩,c0,v'⟩) v) S) =s₁ a' (fun c0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,c0,v⟩) +((-1:k)^a')•p₁ a' (fun c0=>s₂ (b'+1) (fun v'=>γ.1 ⟨⟨(a',b'+2),by omega⟩,c0,v'⟩) v):=rfl
     rw[t2,r7,rf,cr,ro,rj]
     have t1:(fun v'=>s₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+2,b'),by omega⟩,S,v'⟩) u +(-1:k)^(a'+1)*p₁ (a'+1) (fun S=>s₂ b' (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩) v') u) =(fun v'=>s₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+2,b'),by omega⟩,S,v'⟩) u) +((-1:k)^(a'+1))•(fun v'=>p₁ (a'+1) (fun S=>s₂ b' (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩) v') u):=rfl
     rw[t1,r7,rf,py,px,rT,<-ep (s₁ (a'+1)) (d₂ b'),<-ep (p₁ (a'+1)) (d₂ b'),sl,<-ry,<-pow_two];have sc:((-1:k)^(a'+1))^2=1:=by{rw[<-se,rz,se];norm_num};rw[sc,rL];have so:(-1:k)^(a'+1)+(-1:k)^(a'+1+1)=0:=by{rw[rF];ring}
     have k3 :(-1:k)^(a'+1)*s₁ (a'+1) (fun S=>d₂ b' (fun v'=>γ.1 ⟨⟨(a'+2,b'),by omega⟩,S,v'⟩) v) u +(-1:k)^(a'+1+1)*s₁ (a'+1) (fun S=>d₂ b' (fun v'=>γ.1 ⟨⟨(a'+2,b'),by omega⟩,S,v'⟩) v) u=0:=by rw[<-sn,so,rN]
     have e1:=r0 (cy a' (fun c0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,c0,v⟩)) u;have e0:∀S,d₂ b' (s₂ b' (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩)) v +s₂ (b'+1) (d₂ (b'+1) (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩)) v =γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,v⟩-p₂ (b'+1) (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩) v:=fun S=>r0 (cx b' (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩)) v;have cw :p₁ (a'+1) (fun S=>d₂ b' (s₂ b' (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩)) v) u +p₁ (a'+1) (fun S=>s₂ (b'+1) (d₂ (b'+1) (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩)) v) u =p₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,v⟩) u -cc (m+1) γ.1 ⟨⟨(a'+1,b'+1),o⟩,u,v⟩:=by{rw[<-py,<-r7];have hf:(fun S=>d₂ b' (s₂ b' (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩)) v) +(fun S=>s₂ (b'+1) (d₂ (b'+1) (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩)) v) =(fun S=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,v⟩) -(fun S=>p₂ (b'+1) (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩) v):=by{funext S;exact e0 S};rw[hf,rb];rfl}
     calc
       d₁ a' (s₁ a' (fun c0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,c0,v⟩)) u +
           ((-1:k)^(a'+1)*s₁ (a'+1) (fun S=>d₂ b' (fun v'=>γ.1 ⟨⟨(a'+2,b'),by omega⟩,S,v'⟩) v) u +
             p₁ (a'+1) (fun S=>d₂ b' (s₂ b' (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩)) v) u) +
         (s₁ (a'+1) (d₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,v⟩)) u +
           (-1:k)^(a'+1+1)*s₁ (a'+1) (fun S=>d₂ b' (fun v'=>γ.1 ⟨⟨(a'+2,b'),by omega⟩,S,v'⟩) v) u +
           p₁ (a'+1) (fun S=>s₂ (b'+1) (d₂ (b'+1) (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩)) v) u)
         = (d₁ a' (s₁ a' (fun c0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,c0,v⟩)) u +
             s₁ (a'+1) (d₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,v⟩)) u) +
           ((-1:k)^(a'+1)*s₁ (a'+1) (fun S=>d₂ b' (fun v'=>γ.1 ⟨⟨(a'+2,b'),by omega⟩,S,v'⟩) v) u +
             (-1:k)^(a'+1+1)*s₁ (a'+1) (fun S=>d₂ b' (fun v'=>γ.1 ⟨⟨(a'+2,b'),by omega⟩,S,v'⟩) v) u) +
           (p₁ (a'+1) (fun S=>d₂ b' (s₂ b' (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩)) v) u +
             p₁ (a'+1) (fun S=>s₂ (b'+1) (d₂ (b'+1) (fun b0=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,b0⟩)) v) u):=by
           abel
       _=(γ.1 ⟨⟨(a'+1,b'+1),o⟩,u,v⟩-p₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,v⟩) u) +
           0 +
           (p₁ (a'+1) (fun S=>γ.1 ⟨⟨(a'+1,b'+1),o⟩,S,v⟩) u-cc (m+1) γ.1 ⟨⟨(a'+1,b'+1),o⟩,u,v⟩):=
           congrArg₂ (·+·) (congrArg₂ (·+·) e1 k3) cw
       _=γ.1 ⟨⟨(a'+1,b'+1),o⟩,u,v⟩-cc (m+1) γ.1 ⟨⟨(a'+1,b'+1),o⟩,u,v⟩:=by
           abel
   rw[qc,rj] at pz;exact pz
 have s0:z=aR (G₁×G₂) k n (bv (AW G₁ G₂ k).dual n (bw ⟨cc n γ.1,cu n γ.1⟩)):=by{rw[<-h3,tm];exact((aR (G₁×G₂) k n).apply_symm_apply z).symm};rw[s0];let cf:dh G₁ G₂ n->k:=fun x=>γ.1 x;let r1:dh G₁ G₂ n->k:=fun x=>cc n γ.1 x
 have lm:∀(t:O n->G₁×G₂),((AW G₁ G₂ k).dual.f n (cc n γ.1)) t =∑p:O (n+1),∑c1:O p.1->G₁,p₁ p.1 (pw c1 1) (fun i=>(t ⟨i.1,by omega⟩).1) *p₂ (n-p.1) (fun fg=>cf ⟨⟨(p.1,n-p.1),by omega⟩,c1,fg⟩) (fun j=>(t ⟨p.1+j.1,by omega⟩).2):=by
  intro t;change d4 r1 (dq d5 (jz G₁ G₂ k n) (C (1,t) 1))=_;rw[d8,rq,dr,jz,rd]
  refine mn rfl fun p _=>?_
  rw[d3,rL];dsimp only[r1,cc];have k1:∀(f:(O p.1->G₁)->k),f=∑c1:O p.1->G₁,f c1•pw c1 (1:k):=by{intro f;funext x;simp[mG,pC]}
  have tn:=k1 (fun S=>p₂ (n-p.1) (fun v'=>cf ⟨⟨(p.1,n-p.1),by omega⟩,S,v'⟩)
   (fun j=>(t ⟨p.1+j.1,by omega⟩).2))
  rw[tn,rd,mG]
  refine mn rfl fun c1 _=>?_
  rw[rf,px,rT,rz]
 let cv:∀(p:O (n+1)),(O p.1->G₁)->dW (d1 (G₁×G₂) (L (G₁×G₂) k)) n:=fun p c1=>
   let α:dW (d1 G₁ (L G₁ k)) p.1:=
    ⟨p₁ p.1 (pw c1 1),by
     have h:=(aB G₁ k).comm p.1 (p₁ p.1 (pw c1 1))
     exact h.trans (cr p.1 (pw c1 1))⟩
   let β:dW (d1 G₂ (L G₂ k)) (n-p.1):=
    ⟨p₂ (n-p.1) (fun fg=>cf ⟨⟨(p.1,n-p.1),by omega⟩,c1,fg⟩),by
     have h:=(aB G₂ k).comm (n-p.1) (p₂ (n-p.1) (fun fg=>cf ⟨⟨(p.1,n-p.1),by omega⟩,c1,fg⟩))
     exact h.trans (e2 (n-p.1) _)⟩
   ⟨fun t=>
     α.1 (fun i=>(t ⟨i.1,by omega⟩).1)*β.1 (fun j=>(t ⟨p.1+j.1,by omega⟩).2),by
    funext x;let r3:(O p.1->G₁)->k:=fun u=>α.1 u;let r2:(O (n-p.1)->G₂)->k:=fun v=>β.1 v;have h:=fo (R:=k) p.1 (n-p.1) n (by omega) (fun u=>r3 (fun i=>(u i).1)) (fun v=>r2 (fun j=>(v j).2)) x;have t9:∀y,(d1 (G₁×G₂) (L (G₁×G₂) k)).d p.1 (fun u=>r3 (fun i=>(u i).1)) y=0:=by{intro y;have hc:=r0 ((dd (ob G₁ G₂) (bq (L (G₁×G₂) k))).comm p.1 α.1) y;have t8:(d1 G₁ (L G₁ k)).d p.1 α.1 (fun i=>(y i).1)=0:=r0 α.2 (fun i=>(y i).1);exact hc.trans t8};have t7:∀y,(d1 (G₁×G₂) (L (G₁×G₂) k)).d (n-p.1) (fun v=>r2 (fun j=>(v j).2)) y=0:=by{intro y;have hc:=r0 ((dd (oe G₁ G₂) (bq (L (G₁×G₂) k))).comm (n-p.1) β.1) y;have t6:(d1 G₂ (L G₂ k)).d (n-p.1) β.1 (fun j=>(y j).2)=0:=r0 β.2 (fun j=>(y j).2);exact hc.trans t6}
    change(d1 (G₁×G₂) (L (G₁×G₂) k)).d n (fun t=>r3 (fun i=>(t ⟨i.1,by omega⟩).1)*r2 (fun j=>(t ⟨p.1+j.1,by omega⟩).2)) x=0
    rw[h,t9,t7];simp⟩
 let p2:∀(p:O (n+1)),(O p.1->G₁)->F (G₁×G₂) (L (G₁×G₂) k) n:=fun p c1=>bw (cv p c1)
 have ht :aR (G₁×G₂) k n (bv (AW G₁ G₂ k).dual n (bw (⟨cc n γ.1,cu n γ.1⟩ :dW (dJ G₁ G₂ k).bE n))) =∑p:O (n+1),∑c1:O p.1->G₁,p2 p c1:=by
  rw[bo,aC];have hw:∀(p:O (n+1)),∑c1:O p.1->G₁,p2 p c1=bw (∑c1:O p.1->G₁,cv p c1):=fun p=>(rd bw (fun c1=>cv p c1) mA).symm;simp_rw[hw];rw[<-rd];congr 1;apply U;funext t;change((AW G₁ G₂ k).dual.f n (cc n γ.1)) t=_;rw[lm t]
  have f1:∀ {ι:Type} (s:qM ι) (f:ι->dW (d1 (G₁×G₂) (L (G₁×G₂) k)) n),(∑i∈s,f i).1 t=∑i∈s,(f i).1 t:=by{intro ι s f;induction s using mw with|empty=>rfl|insert a s ha ih=>{rw[mo ha,mo ha];exact qZ (fun w=>(f a).1 t+w) ih}}
  rw[f1]
  refine mn rfl fun p _=>?_
  rw[f1]
 rw[ht];apply aY;intro p _;apply aY;intro c1 _
 have td:∀(a b m:T) (hm:a+b=m) (α:dW (d1 G₁ (L G₁ k)) a) (β:dW (d1 G₂ (L G₂ k)) b) (hz:(d1 (G₁×G₂) (L (G₁×G₂) k)).d m (fun t=>α.1 (fun i=>(t ⟨i.1,by omega⟩).1)*β.1 (fun j=>(t ⟨a+j.1,by omega⟩).2))=0),et m (bw ⟨fun t=> α.1 (fun i=>(t ⟨i.1,by omega⟩).1)*β.1 (fun j=>(t ⟨a+j.1,by omega⟩).2),hz⟩):=by
  intro a b m hm;subst hm;intro α β hz
  have tq :(bw ⟨fun t=>α.1 (fun i=>(t ⟨i.1,by omega⟩).1)*β.1 (fun j=>(t ⟨a+j.1,by omega⟩).2),hz⟩ :F (G₁×G₂) (L (G₁×G₂) k) (a+b)) =bu
     (b5 (ob G₁ G₂) (L G₁ k) a (bw α))
     (b5 (oe G₁ G₂) (L G₂ k) b (bw β)):=by
   rw[b5,b5,bt,bt,bo,bo,bn];congr 1
  rw[tq];exact et.cup (bw α) (bw β)
 exact td p.1 (n-p.1) n (by omega) _ _ _
lemma gP{G₁ G₂:Type}[J G₁][J G₂](p:T)[sv p](e:G₁ ≃* G₂)(h₂:∀n x,dn G₂ p n x):∀n x,dn G₁ p n x:=by{intro n x;have o:x=b5 e.toMonoidHom (L G₂ (W p)) n (b5 e.symm.toMonoidHom (L G₁ (W p)) n x):=by{obtain⟨c,rfl⟩:=aN x;change bw c=bw _;congr 1;apply U;funext g;let S:(O n->G₁)->W p:=fun t=>c.1 t;change S g=S (e.symm.toMonoidHom ∘ (e.toMonoidHom ∘ g));exact qZ S (funext fun i=>(e.symm_apply_apply (g i)).symm)};rw[o];exact dn.cH p e.toMonoidHom (h₂ n _)}
lemma kl{G₁ G₂:Type}[J G₁][J G₂][qL G₁][qL G₂](p:T)[sv p](h₁:∀n x,dn G₁ p n x)(h₂:∀n y,dn G₂ p n y):∀n z,dn (G₁×G₂) p n z:=by{intro n z;have hk:=fz (k:=W p) n z;induction hk with|zero=>exact dn.zero p _|add _ _ S o=>exact dn.add S o|cup α β=>{exact dn.cup (dn.cH p (ob G₁ G₂) (h₁ _ α)) (dn.cH p (oe G₁ G₂) (h₂ _ β))}}
def dS(m:T):B (W m):=oj (1:W m)
def f9(m:T)(k:Type)[qF k]:d7 (B (W m)) k Unit →ₗ[k] d7 (B (W m)) k Unit:=dq d5 (fun _=>C (dS m,()) (1:k)-C (1,()) (1:k))
def fE(m:T)[qS m](k:Type)[qF k]:d7 (B (W m)) k Unit →ₗ[k] d7 (B (W m)) k Unit:=dq d5 (fun _=>∑g:B (W m),C (g,()) (1:k))
lemma ja(m:T)(k:Type)[qF k](g:B (W m)) x :f9 m k (d5 g x)=d5 g (f9 m k x):=dC d5 dY _ g x
lemma jb(m:T)[qS m](k:Type)[qF k](g:B (W m)) x :fE m k (d5 g x)=d5 g (fE m k x):=dC d5 dY _ g x
lemma je(m:T)[qS m](k:Type)[qF k](g:B (W m)):d5 g (∑h:B (W m),C (h,()) (1:k)) = ∑h:B (W m),C (h,()) (1:k):=by{rw[rd];simp_rw[df];exact lN (lO g) (fun h:B (W m)=>C (h,()) (1:k))}
lemma gH(m:T)[qS m](k:Type)[qF k](x:d7 (B (W m)) k Unit):fE m k x =d4 (fun _:Unit=>(1:k)) x• (∑h:B (W m),C (h,()) (1:k)):=by{induction x using n5 with|zero=>simp|add S o h₁ h₂=>rw[r7,r7,sp,h₁,h₂]|single p c=>{rcases p with ⟨g,u⟩;cases u;rw[fE,d8,je,d3,rK]}}
lemma ft(m:T)[qS m](k:Type)[qF k](x:d7 (B (W m)) k Unit)(a:W m):f9 m k x (oj a,()) = x (oj (a-1),())-x (oj a,()):=by
 induction x using n5 with
 | zero=>simp
 | add an S h₁ h₂=>simp[r7,h₁,h₂];abel
 | single p c=>
  rcases p with ⟨g,u⟩;cases u;rw[f9,d8,rb,df,df,rK,smul_sub,n6,n6,rT,rK];simp only[Finsupp.coe_sub,Pi.sub_apply,na];congr 1
  {have o:(g*dS m,())=(oj a,())↔
     (g,())=(oj (a-1),()):=by
    simp only[Prod.mk.injEq,and_true];constructor;{intro h;have ha:ok g+1=a:=by{have:=qZ ok h;simpa[dS] using this};apply su;simp[<-ha]};{intro h;rw[h];apply su;simp[dS]}
   by_cases h:(g,())=(oj (a-1),());{rw[rW (o.mpr h),rW h]}
   {rw[rX (mt o.mp h),rX h]}}
lemma iU(m:T)[qS m](k:Type)[qF k](x:d7 (B (W m)) k Unit):fE m k (f9 m k x)=0:=by
 rw[gH]
 have o:d4 (fun _:Unit=>(1:k)) (f9 m k x)=0:=by{induction x using n5 with|zero=>simp|add an S h₁ h₂=>rw[r7,r7,h₁,h₂,rj]|single p c=>{rcases p with ⟨g,u⟩;cases u;rw[f9,d8,rf,dZ,rb,d3,d3,rk,ro]}}
 rw[o,rn]
lemma iT(m:T)[qS m](k:Type)[qF k](x:d7 (B (W m)) k Unit):f9 m k (fE m k x)=0:=by
 rw[gH,rf]
 have h0:f9 m k (∑h:B (W m),C (h,()) (1:k))=0:=by
  ext ⟨g,u⟩;cases u;obtain⟨a,rfl⟩:∃a:W m,oj a=g:=⟨g.toAdd,rfl⟩;rw[ft]
  have o:∀b:W m,(∑h:B (W m),C (h,()) (1:k)) (oj b,())=1:=by{intro b;rw[n9];rw[mr (oj b)];{simp};{intro h _ hne;have : (h,())≠(oj b,()):=fun heq=>hne (qZ pJ heq);simp[this]};{intro h;exact rZ (mq _) h}}
  rw[o (a-1),o a,rk];rfl
 rw[h0,ro]
lemma gz(m:T)[qS m]:((-1:W m)).val=m-1:=by{obtain⟨S,o⟩:=oG (NeZero.ne m);subst o;exact ZMod.val_neg_one S}
lemma fY(m:T)[qS m](k:Type)[qF k](x:d7 (B (W m)) k Unit):d4 (fun _:Unit=>(1:k)) x=∑a:W m,x (oj a,()):=by
 induction x using n5 with
 | zero=>simp
 | add S o h₁ h₂=>rw[r7,h₁,h₂,<-mu];rfl
 | single p c=>
  rcases p with ⟨g,u⟩;cases u;rw[d3,rK,mr g.toAdd];{simp}
  {intro a _ hne
   have : (g,())≠(oj a,()):=fun heq=>hne (by have:=qZ (ok ∘ pJ) heq;simpa using this.symm)
   simp[this]}
  {intro h;exact rZ (mq _) h}
lemma gu(m:T)[qS m]{k:Type}[qP k](f:W m->k):∑i∈my m,f (i:W m)=∑a:W m,f a:=by{rw[<-mf (fun i=>f (i:W m)) m];let e:O m ≃ W m:={toFun:=fun i=>(i.1:W m),invFun:=fun a=>⟨a.val,a.val_lt⟩,left_inv:=fun i=>lU (qp i.2),right_inv:=fun a=>qm a};exact lN e f}
def fy(m:T)[qS m](k:Type)[qF k]:es (B (W m)) k where
 basis _:=Unit
 d n:=if n%2=0 then f9 m k else fE m k
 bW n g x:=by{split_ifs;{exact ja m k g x};{exact jb m k g x}}
 c3 n x:=by{by_cases h:n%2=0;{have h1:(n+1)%2≠0:=by{omega};simp only[rW h,rX h1];exact iT m k x};{have h1:(n+1)%2=0:=by{omega};simp only[rX h,rW h1];exact iU m k x}}
 aug:=d4 (fun _:Unit=>(1:k))
 cs:=dZ _
 cG x:=by{simp only[pc,↓reduceIte];induction x using n5 with|zero=>simp|add cv cu h₁ h₂=>rw[r7,r7,h₁,h₂,rj]|single p c=>{rcases p with ⟨g,u⟩;cases u;rw[f9,d8,rf,dZ,rb,d3,d3,rk,ro]}}
 cq:=⟨C (1,()) (1:k),by simp⟩
 cl x hx:=by
  simp only[pc,↓reduceIte];let S:T->k:=fun r=>∑i∈my r,x (oj (i:W m),());have cf:S m=0:=by{dsimp only[S];rw[gu m (fun a=>x (oj a,())),<-fY m k x];exact hx};let y:d7 (B (W m)) k Unit:=∑a:W m,C (oj a,()) (- S (a.val+1))
  have o:∀a:W m,y (oj a,())=- S (a.val+1):=by
   intro a;rw[n9,mr a];{simp}
   {intro b _ hne
    have : (oj b,())≠(oj a,()):=fun heq=>hne (by have:=qZ (ok ∘ pJ) heq;simpa using this)
    simp[this]}
   {intro h;exact rZ (mq _) h}
  refine⟨y,?_⟩;ext ⟨g,u⟩;cases u;obtain⟨a,rfl⟩:∃a:W m,oj a=g:=⟨g.toAdd,rfl⟩;rw[ft,o (a-1),o a];have b0:0 < m:=oA (NeZero.ne m);by_cases ha0:a.val=0;{have ca:a=0:=(qu a).mp ha0;subst ca;have c2:((0:W m)-1).val=m-1:=by{rw[zero_sub];exact gz m};rw[c2,oq b0,cf,ha0,ri];simp only[S,mQ,p5,rm,zero_sub,sb]};{have an:0 < a.val:=oA ha0;have c1:(a-1).val=a.val-1:=by{have h1:a=((a.val-1:T):W m)+(1:W m):=by{have : (((a.val-1)+1:T):W m)=a:=by{rw[oq an,qm]};simpa[oK,oz] using this.symm};have b1:a-1=((a.val-1:T):W m):=(eq_sub_of_add_eq h1.symm).symm;rw[b1,qp (by have:=a.val_lt;omega)]};rw[c1,oq an];have c0:S (a.val+1)=S a.val+x (oj a,()):=by{dsimp only[S];rw[mM,qm]};rw[c0];abel}
 ce n x hx:=by
  by_cases h:n%2=0
  {have h1:(n+1)%2≠0:=by omega
   simp only[rW h] at hx;simp only[rX h1]
   have cb:∀r:T,x (oj (r:W m),())=x (1,()):=by{intro r;induction r with|zero=>simp|succ r ih=>{have h0:f9 m k x (oj ((r+1:T):W m),())=0:=by{rw[hx];rfl};rw[ft] at h0;have b1:(((r+1:T):W m)-1)=(r:W m):=by{push_cast;ring};rw[b1,rJ] at h0;rw[<-h0,ih]}}
   refine⟨C (1,()) (x (1,())),?_⟩;rw[gH,d3,rK];ext ⟨g,u⟩;cases u;obtain⟨a,rfl⟩:∃a:W m,oj a=g:=⟨g.toAdd,rfl⟩;rw[nd,px,rT,n9,mr (oj a)];{simp only[ng,rK];have hc:=cb a.val;rw[qm] at hc;exact hc.symm};{intro h' _ hne;have : (h',())≠(oj a,()):=fun heq=>hne (qZ pJ heq);simp[this]}
   {intro h';exact rZ (mq _) h'}}
  {have h1:(n+1)%2=0:=by omega
   simp only[rX h] at hx;simp only[rW h1];rw[gH] at hx
   have cc:d4 (fun _:Unit=>(1:k)) x=0:=by{have cr:=qZ (fun f:d7 (B (W m)) k Unit=>f (1,())) hx;rw[nd,px,rT,n9,mr (1:B (W m))] at cr;{simpa using cr};{intro h' _ hne;have : (h',())≠((1:B (W m)),()):=fun heq=>hne (qZ pJ heq);simp[this]};{intro h';exact rZ (mq _) h'}}
   let S:T->k:=fun r=>∑i∈my r,x (oj (i:W m),());have cf:S m=0:=by{dsimp only[S];rw[gu m (fun a=>x (oj a,())),<-fY m k x];exact cc};let y:d7 (B (W m)) k Unit:=∑a:W m,C (oj a,()) (- S (a.val+1))
   have o:∀a:W m,y (oj a,())=- S (a.val+1):=by
    intro a;rw[n9,mr a];{simp}
    {intro b _ hne
     have : (oj b,())≠(oj a,()):=fun heq=>hne (by have:=qZ (ok ∘ pJ) heq;simpa using this)
     simp[this]}
    {intro h';exact rZ (mq _) h'}
   refine⟨y,?_⟩;ext ⟨g,u⟩;cases u;obtain⟨a,rfl⟩:∃a:W m,oj a=g:=⟨g.toAdd,rfl⟩;rw[ft,o (a-1),o a];have b0:0 < m:=oA (NeZero.ne m);by_cases ha0:a.val=0;{have ca:a=0:=(qu a).mp ha0;subst ca;have c2:((0:W m)-1).val=m-1:=by{rw[zero_sub];exact gz m};rw[c2,oq b0,cf,ha0,ri];simp only[S,mQ,p5,rm,zero_sub,sb]}
   {have an:0 < a.val:=oA ha0;have c1:(a-1).val=a.val-1:=by{have h1:a=((a.val-1:T):W m)+(1:W m):=by{have : (((a.val-1)+1:T):W m)=a:=by{rw[oq an,qm]};simpa[oK,oz] using this.symm};have b1:a-1=((a.val-1:T):W m):=(eq_sub_of_add_eq h1.symm).symm;rw[b1,qp (by have:=a.val_lt;omega)]};rw[c1,oq an];have c0:S (a.val+1)=S a.val+x (oj a,()):=by{dsimp only[S];rw[mM,qm]};rw[c0];abel}}
def ez{α:Type}{n:T}(t:O n->α)(S o:α):O (n+2)->α:=fun i=>if h1:i.1 < n then t ⟨i.1,h1⟩ else if i.1=n then S else o
def iM{α:Type}{n:T}(t:O n->α)(u:α):O (n+1)->α:=fun i=>if h1:i.1 < n then t ⟨i.1,h1⟩ else u
def h8(o k:Type)[J o][qF k](n:T)(an S:o):d7 o k (O n->o) →ₗ[k] d7 o k (O (n+2)->o):=nc k k (fun p:o×(O n->o)=>(p.1,ez p.2 an S))
lemma fp(o k:Type)[J o][qF k](n:T)(an S g:o)(t:O n->o)(c:k):h8 o k n an S (C (g,t) c)=C (g,ez t an S) c:=by simp[h8,nj,nb]
lemma jG(o k:Type)[J o][qF k](n:T)(an S g:o)(x:d7 o k (O n->o)):h8 o k n an S (d5 g x)=d5 g (h8 o k n an S x):=by induction x using n5 with|zero=>simp|add b1 b0 h₁ h₂=>rw[r7,r7,r7,r7,h₁,h₂]|single p c=>rw[df,fp,fp,df]
def eZ(m:T)[qS m](k:Type)[qF k](n:T):d7 (B (W m)) k (O n->B (W m)) →ₗ[k] d7 (B (W m)) k (O (n+2)->B (W m)):=∑a:W m,h8 (B (W m)) k n (oj a) (dS m)
lemma gV(m:T)[qS m](k:Type)[qF k](n:T)(g:B (W m))(x:d7 (B (W m)) k (O n->B (W m))):eZ m k n (d5 g x)=d5 g (eZ m k n x):=by{simp only[eZ,nQ,rd];refine mn rfl fun a _=>jG _ _ _ _ _ _ _}
lemma ka(m:T)[qS m](k:Type)[qF k](n:T)(x:d7 (B (W m)) k (O (n+1)->B (W m))):e7 (B (W m)) k (n+2) (eZ m k (n+1) x) = eZ m k n (e7 (B (W m)) k n x):=by
 let o:=B (W m)
 have cc:(e7 o k (n+2)).comp (eZ m k (n+1)) =(eZ m k n).comp (e7 o k n):=by
  apply ei d5;{intro g v;rw[nS,gV,fs];rfl};{intro g v;rw[nS,fs,gV];rfl}
  {intro t
   simp only[nS,eZ,nQ,fp,rd,e7,d8,rq,dr,fV,r7,rf]
   have b1:∀a:W m,∑j:O (n+3),((-1:k)^(j.val+1))•C ((1:o),lR j (·*·) (ez t (oj a) (dS m))) (1:k) =(∑j:O n,((-1:k)^(j.val+1))•C ((1:o),ez (j.castSucc.contractNth (·*·) t) (oj a) (dS m)) (1:k)) +((-1:k)^(n+1))•C ((1:o),ez ((m3 n).contractNth (·*·) t) (t (m3 n)*oj a) (dS m)) (1:k) +((-1:k)^(n+2))•C ((1:o),iM t (oj a*dS m)) (1:k) +((-1:k)^(n+3))•C ((1:o),iM t (oj a)) (1:k):=by
    intro a;rw[m8,m8,m8];simp only[m4,m7];congr 1;congr 1;congr 1
    {refine mn rfl fun j _=>?_
     congr 2;congr 1;funext l;simp only[lR,ez,m4,lZ]
     split_ifs <;> first | rfl | omega}
    {congr 2;congr 1;funext l;simp only[lR,ez,m4,lZ,m7];split_ifs <;> first | rfl | omega | (congr 1;congr 1;apply lU;dsimp;omega)};{congr 2;congr 1;funext l;simp only[lR,ez,iM,m4,lZ,m7];split_ifs <;> first | rfl | omega};{congr 2;congr 1;funext l;simp only[lR,ez,iM,m4,lZ,m7];split_ifs <;> first | rfl | omega}
   have c1:∀a:W m,C (ez t (oj a) (dS m) 0,fun i:O (n+2)=>ez t (oj a) (dS m) i.succ) (1:k) =C (t 0,ez (fun i:O n=>t i.succ) (oj a) (dS m)) (1:k):=by
    intro a
    congr 1;refine pI ?_ ?_
    {simp[ez]};{funext i;simp only[ez,lZ];split_ifs <;> first | rfl | omega}
   have S:∀a:W m,C (ez t (oj a) (dS m) 0,fun i:O (n+2)=>ez t (oj a) (dS m) i.succ) (1:k) +∑j:O (n+3),((-1:k)^(j.val+1))•C (1,lR j (·*·) (ez t (oj a) (dS m))) (1:k) =C (t 0,ez (fun i:O n=>t i.succ) (oj a) (dS m)) (1:k) +((∑j:O n,((-1:k)^(j.val+1))•C ((1:o),ez (j.castSucc.contractNth (·*·) t) (oj a) (dS m)) (1:k)) +((-1:k)^(n+1))•C ((1:o),ez ((m3 n).contractNth (·*·) t) (t (m3 n)*oj a) (dS m)) (1:k) +((-1:k)^(n+2))•C ((1:o),iM t (oj a*dS m)) (1:k) +((-1:k)^(n+3))•C ((1:o),iM t (oj a)) (1:k)):=fun a=>congrArg₂ (·+·) (c1 a) (b1 a);rw[mn rfl fun a _=>S a];simp_rw[mu]
   have b0 :(∑a:W m,((-1:k)^(n+2))•C ((1:o),iM t (oj a*dS m)) (1:k)) +(∑a:W m,((-1:k)^(n+3))•C ((1:o),iM t (oj a)) (1:k))=0:=by
    have c0 :(∑a:W m,((-1:k)^(n+2))•C ((1:o),iM t (oj a*dS m)) (1:k)) =(∑a:W m,((-1:k)^(n+2))•C ((1:o),iM t (oj a)) (1:k)):=by{have h1:∀a:W m,oj a*dS m=oj (a+1):=fun _=>rfl;simp_rw[h1];exact lN (lQ (1:W m)) (fun a:W m=>((-1:k)^(n+2))•C ((1:o),iM t (oj a)) (1:k))};rw[c0,<-mu]
    refine mz fun a _=>?_
    rw[<-sp]
    have c2:(-1:k)^(n+2)+(-1:k)^(n+3)=0:=by
     rw[show n+3=(n+2)+1 by omega,rF];ring
    rw[c2,rn]
   have an :(∑a:W m,((-1:k)^(n+1))•C ((1:o),ez ((m3 n).contractNth (·*·) t) (t (m3 n)*oj a) (dS m)) (1:k)) =(∑a:W m,((-1:k)^(n+1))•C ((1:o),ez ((m3 n).contractNth (·*·) t) (oj a) (dS m)) (1:k)):=by{have h1:∀a:W m,t (m3 n)*oj a =oj ((t (m3 n)).toAdd+a):=fun _=>rfl;simp_rw[h1];exact lN (Equiv.addLeft (t (m3 n)).toAdd) (fun a:W m=>((-1:k)^(n+1))•C ((1:o),ez ((m3 n).contractNth (·*·) t) (oj a) (dS m)) (1:k))};have cb :(∑j:O (n+1),((-1:k)^(j.val+1))•∑a:W m,C ((1:o),ez (lR j (·*·) t) (oj a) (dS m)) (1:k)) =(∑a:W m,∑j:O n,((-1:k)^(j.val+1))•C ((1:o),ez (j.castSucc.contractNth (·*·) t) (oj a) (dS m)) (1:k)) +(∑a:W m,((-1:k)^(n+1))•C ((1:o),ez ((m3 n).contractNth (·*·) t) (oj a) (dS m)) (1:k)):=by{simp_rw[mD];rw[m8];simp only[m4,m7];rw[mH]};rw[cb,<-an]
   have ca:∀a b c d e:d7 o k (O (n+2)->o),
     d+e=0->a+(((b+c)+d)+e)=a+(b+c):=fun a b c d e h=>by
    calc a+(((b+c)+d)+e)=a+(b+c)+(d+e):=by abel
      _=a+(b+c):=by rw[h,rj]
   exact ca _ _ _ _ _ b0}
 exact lF cc x
def dO(m:T)[qS m](k:Type)[qF k]:∀n,d7 (B (W m)) k (O n->B (W m))
 | 0=>C (1,lS) (1:k)
 | 1=>C (1,fun _=>dS m) (1:k)
 | n+2=>eZ m k n (dO m k n)
def kq(m:T)[qS m](k:Type)[qF k]:dz (fy m k) (g2 (B (W m)) k) where
 f n:=dq d5 (fun _=>dO m k n)
 bZ n:=dC d5 dY _
 c8 x:=by{induction x using n5 with|zero=>simp|add cu cr h₁ h₂=>rw[r7,r7,r7,h₁,h₂]|single p c=>{rcases p with ⟨g,u⟩;cases u;change fH (B (W m)) k (dq d5 (fun _:Unit=>dO m k 0) (C (g,()) c)) =d4 (fun _:Unit=>(1:k)) (C (g,()) c);rw[d8,fH,rf,dZ,dO,d3,d3,rK,rT]}}
 comm n x:=by
  let o:=B (W m)
  have cf:(e7 o k n).comp (dq d5 (fun _:Unit=>dO m k (n+1))) =(dq d5 (fun _:Unit=>dO m k n)).comp ((fy m k).d n):=by
   apply ei d5;{intro g v;rw[nS,dC d5 dY,fs];rfl};{intro g v;change dq d5 (fun _:Unit=>dO m k n) ((if n%2=0 then f9 m k else fE m k) (d5 g v)) =d5 g (dq d5 (fun _:Unit=>dO m k n) ((if n%2=0 then f9 m k else fE m k) v));split_ifs;{rw[ja,dC d5 dY]};{rw[jb,dC d5 dY]}}
   {intro u;cases u
    have c0:∀r,e7 o k r (dO m k (r+1)) =dq d5 (fun _:Unit=>dO m k r) ((fy m k).d r (C (1,()) 1)):=by
     intro r
     induction r using oT with
     | h r ih=>
      match r with
      | 0=>
       change e7 o k 0 (dO m k 1) =dq d5 (fun _:Unit=>dO m k 0) (f9 m k (C (1,()) 1));rw[f9,d8,rq,dr,rb,d8,d8,rq,rq,dr,dO,dO,df,rK,e7,d8,rq,dr,fV,m5];simp only[lV,ri,rE,rO,rq,rS];have h1:(fun i:O 0=>(fun _:O 1=>dS m) i.succ)=lS:=funext fun i=>lS i;have h2:(0:O 1).contractNth (·*·) (fun _:O 1=>dS m)=lS:=funext fun i=>lS i;rw[h1,h2]
      | 1=>
       change e7 o k 1 (dO m k 2) =dq d5 (fun _:Unit=>dO m k 1) (fE m k (C (1,()) 1));rw[fE,d8,rq,dr,rd];simp only[d8,rq,dO,eZ,nQ,fp,rd,e7,dr,fV];have b0:∀a:W m,C (ez (lS:O 0->o) (oj a) (dS m) 0,fun i:O 1=>ez (lS:O 0->o) (oj a) (dS m) i.succ) (1:k) =C (oj a,fun _:O 1=>dS m) (1:k):=fun a=>qZ (fun p=>C p (1:k)) (pI (by simp[ez]) (funext fun i=>by{simp[ez,lX i]}));have cb:∀a:W m,(0:O 2).contractNth (·*·) (ez (lS:O 0->o) (oj a) (dS m)) =fun _=>oj (a+1):=by{intro a;funext i;rw[lX i];simp[lR,ez,dS]};have ca:∀a:W m,(1:O 2).contractNth (·*·) (ez (lS:O 0->o) (oj a) (dS m)) =fun _=>oj a:=by{intro a;funext i;rw[lX i];simp[lR,ez]};have b1:∀a:W m,C (ez (lS:O 0->o) (oj a) (dS m) 0,fun i:O 1=>ez (lS:O 0->o) (oj a) (dS m) i.succ) (1:k) +∑j:O 2,((-1:k)^(j.val+1))•C ((1:o),lR j (·*·) (ez (lS:O 0->o) (oj a) (dS m))) (1:k) =C (oj a,fun _:O 1=>dS m) (1:k) +(((-1:k)^(0+1))•C ((1:o),(fun _:O 1=>oj (a+1))) (1:k) +((-1:k)^(1+1))•C ((1:o),(fun _:O 1=>oj a)) (1:k)):=by{intro a;rw[lW,lV,lY,b0 a,cb a,ca a]};rw[mn rfl fun a _=>b1 a];simp_rw[mu]
       have an :(∑a:W m,((-1:k)^(0+1))•C ((1:o),(fun _:O 1=>oj (a+1))) (1:k)) +(∑a:W m,((-1:k)^(1+1))•C ((1:o),(fun _:O 1=>oj a)) (1:k))=0:=by
        have cc :(∑a:W m,((-1:k)^(0+1))•C ((1:o),(fun _:O 1=>oj (a+1))) (1:k)) =(∑a:W m,((-1:k)^(0+1))•C ((1:o),(fun _:O 1=>oj a)) (1:k)):=lN (lQ (1:W m)) (fun a:W m=>((-1:k)^(0+1))•C ((1:o),(fun _:O 1=>oj a)) (1:k));rw[cc,<-mu]
        refine mz fun a _=>?_
        rw[<-sp];have : (-1:k)^(0+1)+(-1:k)^(1+1)=0:=by{ring};rw[this,rn]
       rw[an,rj];simp_rw[df,rK];exact lN oj (fun g:o=>C (g,fun _:O 1=>dS m) (1:k))
      | r'+2=>
       change e7 o k (r'+2) (eZ m k (r'+1) (dO m k (r'+1)))=_;rw[ka,ih r' (by omega)];have c2:(r'+2)%2=r'%2:=by{omega};have c1:(fy m k).d (r'+2)=(fy m k).d r':=by{change(if (r'+2)%2=0 then f9 m k else fE m k) =(if r'%2=0 then f9 m k else fE m k);rw[c2]};rw[c1]
       have S:∀v:d7 o k Unit,eZ m k r' (dq d5 (fun _:Unit=>dO m k r') v) =dq d5 (fun _:Unit=>eZ m k r' (dO m k r')) v:=by{intro v;induction v using n5 with|zero=>simp|add v₁ v₂ h₁ h₂=>rw[r7,r7,r7,h₁,h₂]|single p c=>{rcases p with ⟨g,u'⟩;cases u';rw[d8,d8,rf,gV]}}
       exact S _
    change e7 o k n (dq d5 (fun _:Unit=>dO m k (n+1)) (C (1,()) 1))=_;rw[d8,rq,dr]
    exact c0 n}
  exact lF cf x
def en(p d:T):(O 2->B (W (p^d)))->W p:=fun t=>if (t 0).toAdd.val+(t 1).toAdd.val < p^d then 0 else 1
lemma hM(p d:T)[sv p](_hd:1<=d):∃(z:F (B (W (p^d))) (L (B (W (p^d))) (Tp p)) 1) (hy:(d1 (B (W (p^d)))
    (L (B (W (p^d))) (W p))).d 2 (en p d)=0),
   bd (B (W (p^d))) p z=bw ⟨en p d,hy⟩:=by
 let m:=p^d;let o:=B (W m);have an:0 < p:=(Fact.out:p.Prime).pos;have c1:0 < m:=pow_pos an d;have _:qS m:=⟨c1.ne'⟩;have _:qS (p^(d+1)):=⟨(pow_pos an (d+1)).ne'⟩;have _:qS p:=⟨an.ne'⟩;let χ:(d1 o (sw o p)).obj 1:=fun t=>bg p d (t 0).toAdd;have c2:(d1 o (sw o p)).d 1 χ=0:=by{funext t;rw[di];change bg p d (t 1).toAdd +∑j:O 2,(-1:I)^(j.val+1)•bg p d (lR j (·*·) t 0).toAdd=0;rw[lW];simp only[lV,ri,rE,rO,rQ,lY];have h0:(0:O 2).contractNth (·*·) t 0=t 0*t 1:=by{simp[lR]};have h1:(1:O 2).contractNth (·*·) t 0=t 0:=by{simp[lR]};rw[h0,h1];have e2:(t 0*t 1).toAdd=(t 0).toAdd+(t 1).toAdd:=rfl;rw[e2,r7];have h2:((-1:I)^2)•bg p d (t 0).toAdd=bg p d (t 0).toAdd:=by{norm_num};rw[h2];abel};let b0:(d1 o (sw o p)).obj 1:=fun t=>bg p (d+1) ((t 0).toAdd.val:W (p^(d+1)));let S:=(bs o p).bA;have cb:S.p.f 1 b0=χ:=by{funext t;change p^1•bg p (d+1) ((t 0).toAdd.val:W (p^(d+1)))=_;apply U;have cf:(t 0).toAdd.val < p^(d+1):=by{have h1:(t 0).toAdd.val < p^d:=(t 0).toAdd.val_lt;have h2:p^d<=p^(d+1):=oC an (p3 d);omega};change p^1•ee.mk ((((t 0).toAdd.val:W (p^(d+1))).val:ℚ)/((p^(d+1):T):ℚ))=_;rw[qp cf,rE,<-rg];congr 1;rw[sg,rG,oH];have cv:(p:ℚ)≠0:=by{exact_mod_cast an.ne'};field_simp [cv]};let cc:(d1 o (sy o p)).obj 2:=en p d
 have c0:S.i.f 2 cc=(d1 o (sw o p)).d 1 b0:=by
  funext t;rw[di,lW];have h0:(0:O 2).contractNth (·*·) t=fun _=>t 0*t 1:=funext fun i=>by{rw[lX i];simp[lR]};have h1:(1:O 2).contractNth (·*·) t=fun _=>t 0:=funext fun i=>by{rw[lX i];simp[lR]};rw[h0,h1];simp only[lV,ri,rE,rO,rQ,lY];have h2:((-1:I)^2)•b0 (fun _=>t 0)=b0 (fun _=>t 0):=by{norm_num};rw[h2];set a:=(t 0).toAdd;set b:=(t 1).toAdd;have cx:a.val < p^(d+1):=lt_of_lt_of_le a.val_lt (oC an (p3 d));have cw:b.val < p^(d+1):=lt_of_lt_of_le b.val_lt (oC an (p3 d));have cr:(a+b).val < p^(d+1):=lt_of_lt_of_le (a+b).val_lt (oC an (p3 d));apply U;have cv:(p:ℚ)≠0:=by{exact_mod_cast an.ne'};have e0:((p^d:T):ℚ)≠0:=by{exact_mod_cast c1.ne'};have f2:((p^(d+1):T):ℚ)≠0:=by exact_mod_cast (pow_pos an (d+1)).ne'
  change ee.mk ((((by rw[rE]:W p ≃+ W (p^1)) (en p d t)).val:ℚ)/((p^1:T):ℚ)) =ee.mk ((((b.val:W (p^(d+1))).val:ℚ)/((p^(d+1):T):ℚ))) +(-ee.mk (((((a+b).val:W (p^(d+1))).val:ℚ)/((p^(d+1):T):ℚ))) +ee.mk ((((a.val:W (p^(d+1))).val:ℚ)/((p^(d+1):T):ℚ))))
  rw[qp cx,qp cw,qp cr,<-rc,<-r7,<-r7];by_cases cf:a.val+b.val < p^d
  {have b1:(a+b).val=a.val+b.val:=by
    rw[qs,oy cf]
   have cy:en p d t=0:=rW cf;rw[cy,r8,qv,b1];congr 1;push_cast
   ring}
  {have b1:(a+b).val+p^d=a.val+b.val:=by
    have hd:a.val+b.val < 2*p^d:=by{have:=a.val_lt;have:=b.val_lt;dsimp only[m] at *;omega};have cz:(a+b).val=(a.val+b.val)%(p^d):=qs a b;have h3:(a.val+b.val)%(p^d)=a.val+b.val-p^d:=by{rw[Nat.mod_eq_sub_mod (by omega),oy (by omega)]};omega
   have cy:en p d t=1:=rX cf;rw[cy]
   have e1:((by rw[rE]:W p ≃+ W (p^1)) (1:W p)).val=1:=by{have f0:∀(q:T) (hq:p=q),((by rw[<-hq]:W p ≃+ W q) (1:W p)).val=1:=by{rintro q rfl;exact qt p};exact f0 (p^1) (rE p).symm}
   rw[e1];congr 1;have cu:((a+b).val:ℚ)+((p^d:T):ℚ)=(a.val:ℚ)+(b.val:ℚ):=by{exact_mod_cast b1};rw[rE,rF,oH];field_simp [cv,e0];push_cast at cu ⊢
   linarith}
 have ca:(d1 o (sy o p)).d 2 cc=0:=by{apply S.i_inj 3;rw[<-S.i.comm 2 cc,c0,(d1 o (sw o p)).c3,r8]};refine⟨bw ⟨χ,c2⟩,ca,?_⟩;exact S.bX cb c0
lemma k0(p d:T)[sv p](hd:1<=d):∀n x,dn (B (W (p^d))) p n x:=by
 let m:=p^d;let o:=B (W m);have c1:0 < p:=(Fact.out:p.Prime).pos;have f1:0 < m:=pow_pos c1 d;have _:qS m:=⟨f1.ne'⟩;have _:qS p:=⟨c1.ne'⟩;obtain⟨zB,cu,hg⟩:=hM p d hd;let cr:dW (d1 o (sy o p)) 2:=⟨en p d,cu⟩;let S:sA o p 2:=bw cr;have e0:dn o p 2 S:=by{dsimp only[S,cr];rw[<-hg];exact dn.deg2 zB}
 have an:∀r (α:(fy m (W p)).bE.obj r),(fy m (W p)).bE.d r α=0:=by{intro r α;funext u;cases u;let cf:Unit->W p:=fun v=>α v;change d4 cf ((if r%2=0 then f9 m (W p) else fE m (W p)) (C (1,()) 1))=0;by_cases hr:r%2=0;{rw[rW hr,f9,d8,rq,dr,rb,d3,d3,rk]};{rw[rX hr,fE,d8,rq,dr,rd];simp only[d3,rL,mJ,mI,sg];have hf:nk o=m:=by{rw[Fintype.card_congr ok,qq]};rw[hf];have f0:p ∣ m:=sr p (by omega);have ht:(m:W p)=0:=(qn m p).mpr f0;rw[ht,rN]}}
 have c0:∑a:W m,en p d (fun i:O 2=>if i.1=0 then oj a else dS m)=1:=by{have f2:1 < m:=st (Fact.out:p.Prime).one_lt (by omega);have cz:(1:W m).val=1:=by{have : qT (1 < m):=⟨f2⟩;exact qt m};have cv:(-1:W m).val=m-1:=gz m;rw[mr (-1:W m)];{simp only[en,lV,↓reduceIte,lY,one_ne_zero];change(if (-1:W m).val+(1:W m).val < m then (0:W p) else 1)=1;rw[cv,cz,rX (by omega)]};{intro a _ hne;simp only[en,lV,↓reduceIte,lY,one_ne_zero];change(if a.val+(1:W m).val < m then (0:W p) else 1)=0;rw[cz,rW];have hm:a.val≠m-1:=by{intro heq;apply hne;apply ZMod.val_injective m;rw[heq,cv]};have:=a.val_lt;omega};{intro h;exact rZ (mq _) h}}
 have c2:∀(r:T) (α:(O r->o)->W p),d4 (e9 α (en p d)) (dO m (W p) (r+2)) =d4 α (dO m (W p) r):=by
  intro r α
  have hp:∀(x:d7 o (W p) (O r->o)),d4 (e9 α (en p d)) (eZ m (W p) r x) =d4 α x:=by
   intro x
   induction x using n5 with
   | zero=>simp
   | add k2 k1 h₁ h₂=>rw[r7,r7,r7,h₁,h₂]
   | single hh c=>
    rcases hh with ⟨g,t⟩;simp only[eZ,nQ,fp,rd,d3,e9]
    have h3:∀a:W m,(fun i:O r=>ez t (oj a) (dS m) ⟨i.1,by omega⟩)=t:=by{intro a;funext i;simp[ez,i.2]}
    have e2:∀a:W m,(fun j:O 2=>ez t (oj a) (dS m) ⟨r+j.1,by omega⟩) =(fun j:O 2=>if j.1=0 then oj a else dS m):=by{intro a;funext j;fin_cases j;{simp[ez]};{simp[ez]}}
    simp_rw[h3,e2,<-ry,<-mC,c0,rK]
  exact hp _
 intro n
 induction n using oT with
 | h n ih=>
  match n with
  | 0=>intro x;exact dn.deg0 x
  | 1=>intro x;exact dn.deg1 x
  | r+2=>
   intro z;let cc:∀q,sA o p q →+ iC (fy m (W p)).bE q:=fun q=>(bv (kq m (W p)).dual q).comp (aR o (W p) q).symm.toAddMonoidHom;have b1:∀q,nw (cc q):=fun q=>((kq m (W p)).dual_bijective q).comp (aR o (W p) q).symm.bijective;obtain⟨cZ,hw⟩:=aN (cc (r+2) z);have cb:(fy m (W p)).bE.d r cZ.1=0:=an r cZ.1;obtain⟨x,hx⟩:=(b1 r).2 (bw ⟨cZ.1,cb⟩)
   have cx:cc (r+2) (bu x S)=cc (r+2) z:=by
    obtain⟨α,rfl⟩:=aN x;have b0:∀q (c:dW (d1 o (sy o p)) q),(aR o (W p) q).symm (bw c) =bw (⟨fun t=>c.1 t,((aG o (W p)).comm q c.1).trans c.2⟩ :dW (g2 o (W p)).bE q):=by{intro q c;apply(aR o (W p) q).injective;rw[lc,aC];congr 1};have ca :cc (r+2) (bu (bw α) S) =bw ⟨fun _=>d4 (e9 α.1 (en p d)) (dO m (W p) (r+2)),an (r+2) _⟩:=by{dsimp only[S];rw[bn];change bv (kq m (W p)).dual (r+2) ((aR o (W p) (r+2)).symm (bw _))=_;rw[b0 (r+2),bo];congr 1;apply U;funext u;cases u;let cf:(O r->o)->W p:=fun t=>α.1 t;change d4 (e9 cf (en p d)) (dq d5 (fun _:Unit=>dO m (W p) (r+2)) (C (1,()) 1))=_;rw[d8,rq,dr]};have e1 :cc r (bw α) =bw ⟨fun _=>d4 α.1 (dO m (W p) r),an r _⟩:=by{change bv (kq m (W p)).dual r ((aR o (W p) r).symm (bw α))=_;rw[b0 r α,bo];congr 1;apply U;funext u;cases u;let cf:(O r->o)->W p:=fun t=>α.1 t;change d4 cf (dq d5 (fun _:Unit=>dO m (W p) r) (C (1,()) 1))=_;rw[d8,rq,dr]}
    have cw:∀q (a b:dW (fy m (W p)).bE q),bw a=bw b->a.1=b.1:=by{intro q a b cy;rw[<-rJ,<-rb] at cy;cases q with|zero=>{rw[aj] at cy;exact sub_eq_zero.mp cy}|succ q'=>{rw[ai] at cy;obtain⟨u,hu⟩:=cy;have h0:(fy m (W p)).bE.d q' u=0:=an q' u;have hl:a.1-b.1=0:=hu.symm.trans h0;exact sub_eq_zero.mp hl}}
    have hn:(fun _:Unit=>d4 α.1 (dO m (W p) r))=cZ.1:=cw r _ _ (e1.symm.trans hx);rw[ca,<-hw];congr 1;apply U;funext u;cases u;rw[c2 r α.1];exact r0 hn ()
   have fg:z=bu x S:=((b1 (r+2)).1 cx).symm;rw[fg];exact dn.cup (ih r (by omega) x) e0
lemma gs{V:Type}[qD V][qL V](p:T)[sv p](f1:∀v:V,∃k:T,p^k•v=0):∀n x,dn (B V) p n x:=by
 classical
 obtain⟨ι,ca,q,S,e,⟨eV⟩⟩:=AddCommGroup.equiv_directSum_zmod_of_finite V;let _:qK ι:=ca;have cc:∀i:ι,1<=e i->q i=p:=by{intro i cf;have cb:0 < q i:=(S i).pos;have f2:1 < q i^e i:=st (S i).one_lt (by omega);have _:qS (q i^e i):=⟨(pow_pos cb (e i)).ne'⟩;let v:V:=eV.symm (lG (fun j=>W (q j^e j)) i 1);obtain⟨k,hk⟩:=f1 v;have h0:p^k•(1:W (q i^e i))=0:=by{have c0:=qZ (fun x=>(eV x) i) hk;simp only[rg,r8,lK,v,lc] at c0;rw[<-rg (lG (fun j=>W (q j^e j)) i),lH] at c0;exact c0};rw[sg,rK] at h0;have cw:q i^e i ∣ p^k:=(qn (p^k) (q i^e i)).mp h0;have b1:q i ∣ p^k:=(sr (q i) (by omega)).trans cw;exact((p6 (S i) Fact.out).mp ((S i).dvd_of_dvd_pow b1))};let o:ι->Type:=fun i=>B (W (q i^e i))
 have c2:∀i:ι,∀n x,dn (o i) p n x:=by{intro i;by_cases cf:e i=0;{have h3:qC (W (q i^e i)):=by{rw[cf,rD];infer_instance};have e2:qC (o i):=Equiv.subsingleton ok;exact dn.of_subsingleton p};{have hge:1<=e i:=oA cf;have f0:q i=p:=cc i hge;have cv:∀(q':T),p=q'->∀n x,dn (B (W (q'^e i))) p n x:=by{rintro q' rfl;exact k0 p (e i) hge};exact cv (q i) f0.symm}}
 have c1:∀s:qM ι,∀n x,dn (∀i:s,o i) p n x:=by
  intro s
  induction s using mw with
  | empty=>
   have : qC (∀i:(∅ : qM ι),o i):=⟨fun a b=>funext fun i=>False.elim (n1 i.1 i.2)⟩;exact dn.of_subsingleton p
  | insert a s ha ih=>
   have cr:(∀i:(insert a s:qM ι),o i) ≃* (o a×(∀i:s,o i)):=
    {toFun:=fun f=>(f ⟨a,mV a s⟩,fun i=>f ⟨i.1,mW i.2⟩),invFun:=fun fg i=>
      if h:i.1=a then cast (qZ o h.symm) fg.1
      else fg.2 ⟨i.1,(Finset.mem_insert.mp i.2).resolve_left h⟩,
     left_inv:=fun f=>by{funext ⟨i,hi⟩;by_cases cu:i=a;{subst cu;simp};{simp[cu]}},
     right_inv:=fun⟨x,g⟩=>by
      refine pI (by simp) ?_
      funext ⟨i,hi⟩;have hne:i≠a:=fun heq=>ha (heq ▸ hi)
      simp[hne],
     map_mul':=fun f₁ f₂=>rfl}
   have cz:qL (o a):=by{have _:qS (q a^e a):=⟨sh (e a) (S a).ne_zero⟩;exact mi (W (q a^e a)) oj};have cy:qL (∀i:s,o i):=by{have : ∀i:s,qL (o i):=fun i=>by{have _:qS (q i.1^e i.1):=⟨sh (e i.1) (S i.1).ne_zero⟩;exact mi (W (q i.1^e i.1)) oj};exact pD};exact gP p cr (kl p (c2 a) ih)
 have an:∀(s:qM ι) (g:ι->qJ ι fun k=>W (q k^e k)) (j:ι),(∑i∈s,g i) j=∑i∈s,g i j:=by{intro s g j;induction s using mw with|empty=>simp|insert a s ha ih=>{rw[mo ha,mo ha,lJ,ih]}}
 let cx:B V ≃* (∀i:(mA:qM ι),o i):=
  {toFun:=fun v i=>oj (eV v.toAdd i.1),invFun:=fun f=>
    oj (eV.symm (∑i:ι,lG (fun j=>W (q j^e j)) i (f ⟨i,mq i⟩).toAdd)),
   left_inv:=fun v=>by{apply su;change eV.symm (∑i:ι,lG (fun j=>W (q j^e j)) i (eV v.toAdd i))=_;apply eV.injective;rw[lc];ext j;rw[an,mr j];{exact lH _ _};{intro i _ hne;exact lI _ _ _ (Ne.symm hne)};{intro h;exact rZ (mq _) h}},
   right_inv:=fun f=>by{funext ⟨j,hj⟩;apply su;change(eV (eV.symm (∑i:ι,lG (fun k=>W (q k^e k)) i (f ⟨i,mq i⟩).toAdd))) j =(f ⟨j,hj⟩).toAdd;rw[lc,an,mr j];{exact lH _ _};{intro i _ hne;exact lI _ _ _ (Ne.symm hne)};{intro h;exact rZ (mq _) h}},
   map_mul':=fun v₁ v₂=>by{funext i;change oj (eV (v₁.toAdd+v₂.toAdd) i.1) =oj (eV v₁.toAdd i.1+eV v₂.toAdd i.1);rw[r7,lJ]}}
 exact gP p cx (c1 mA)
lemma iq{K:Type}[qQ K][qK K][qY K](w:I)(h:∃o:Kˣ,(o:K)^w≠1):∑t:Kˣ,(t:K)^w=0:=by{obtain⟨o,an⟩:=h;have b1:(o:K)^w*∑t:Kˣ,(t:K)^w=∑t:Kˣ,(t:K)^w:=by{rw[mC];have S:∀t:Kˣ,(o:K)^w*(t:K)^w=((o*t:Kˣ):K)^w:=fun t=>by{rw[qi,mul_zpow]};simp_rw[S];exact lN (lO o) (fun t:Kˣ=>(t:K)^w)};have b0:((o:K)^w-1)*∑t:Kˣ,(t:K)^w=0:=by{rw[sub_mul,rL,b1,rk]};exact(mul_eq_zero.mp b0).resolve_left (sub_ne_zero.mpr an)}
lemma iS{p f d j:T}{c:I}(hp:2<=p)(hf:1<=f)(hc:c≠0)(hr:1<=d)(hl:d<=j)(fg:c.natAbs*j < f*(p-1))(a:O d->T):¬((p^f-1) ∣ c.natAbs*∑o:O d,p^(a o%f)):=by
 intro f1;set m:=p^f-1;have e2:1 < p^f:=st (by omega) (by omega);have cr:0 < m:=by{omega};have c1:p^f ≡ 1 [MOD m]:=by{rw[pu];have h1:p^f=m+1:=by{omega};rw[h1,oX,oZ,ri,p0]};have an:∀(n u:T),p^((n+u)%f) ≡ p^(n%f)*p^u [MOD m]:=by{intro n u;have hq:∀r:T,p^(f*r) ≡ 1 [MOD m]:=by{intro r;rw[se];simpa using c1.pow r};have h1:p^(n%f+u)=p^(f*((n%f+u)/f))*p^((n%f+u)%f):=by{rw[<-rH,oJ]};have ca:(n+u)%f=(n%f+u)%f:=by{rw[oX n u,oX (n%f) u,p0]};rw[ca,<-rH];have cb:p^(n%f+u) ≡ 1*p^((n%f+u)%f) [MOD m]:=by{rw[h1];exact(hq _).mul_right _};rw[rL] at cb;exact cb.symm};let S:O f->T:=fun u=>c.natAbs*∑o:O d,p^((a o+u.1)%f)
 have cw:∀u:O f,0 < S u:=by
  intro u;have e0:0 < c.natAbs:=Int.natAbs_pos.mpr hc
  have b0:0 < ∑o:O d,p^((a o+u.1)%f):=by
   have h0:(⟨0,by omega⟩:O d)∈mA:=mq _
   exact Finset.sum_pos' (fun _ _=>Nat.zero_le _) ⟨⟨0,by omega⟩,h0,pow_pos (by omega) _⟩
  exact p9 e0 b0
 have cx:∀u:O f,m ∣ S u:=by
  intro u
  have cf:S ⟨0,by omega⟩ ≡ 0 [MOD m]:=by{rw[Nat.modEq_zero_iff_dvd];simpa[S] using f1}
  have cc:S u ≡ S ⟨0,by omega⟩*p^u.1 [MOD m]:=by
   dsimp only[S];rw[ry,mS];apply Nat.ModEq.mul_left
   have f0:∀s:qM (O d),(∑o∈s,p^((a o+u.1)%f)) ≡ (∑o∈s,p^(a o%f)*p^u.1) [MOD m]:=by
    intro s
    classical
    induction s using mw with|empty=>simp[pu]|insert x s hx ih=>{rw[mo hx,mo hx];exact(an (a x) u.1).add ih}
   simpa using f0 mA
  have h0:S u ≡ 0 [MOD m]:=cc.trans (by simpa using cf.mul_right (p^u.1))
  exact Nat.modEq_zero_iff_dvd.mp h0
 have e1:∀u:O f,m<=S u:=fun u=>oF (cw u) (cx u)
 have b1:f*m<=∑u:O f,S u:=by
  calc f*m=∑ _:O f,m:=by simp
    _<=∑u:O f,S u:=Finset.sum_le_sum fun u _=>e1 u
 have c0:∑u:O f,S u=c.natAbs*d*∑u:O f,p^u.1:=by
  dsimp only[S];rw[<-mC,mH]
  have cu:∀o:O d,∑u:O f,p^((a o+u.1)%f)=∑u:O f,p^u.1:=by
   intro o;let e:O f ≃ O f:={toFun:=fun u=>⟨(a o+u.1)%f,oN _ (by omega)⟩,invFun:=fun u=>⟨(f-a o%f+u.1)%f,oN _ (by omega)⟩,left_inv:=fun u=>lU (by{dsimp only;rw[pt,<-rx,oX (f-a o%f+a o) u.1];have h1:f-a o%f+a o=f*(a o/f+1):=by{rw[sl,rK];have hh:=oJ (a o) f;have hd:=oN (a o) (by omega:0 < f);omega};rw[h1,pk,ri,p0,oy u.2]}),right_inv:=fun u=>lU (by{dsimp only;rw[pt,<-rx,oX (a o+(f-a o%f)) u.1];have h1:a o+(f-a o%f)=f*(a o/f+1):=by{rw[sl,rK];have hh:=oJ (a o) f;have hd:=oN (a o) (by omega:0 < f);omega};rw[h1,pk,ri,p0,oy u.2]})};have cv:∀u:O f,(e u).1=(a o+u.1)%f:=fun _=>rfl
   calc ∑u:O f,p^((a o+u.1)%f)
       = ∑u:O f,p^(e u).1:=mn rfl fun u _=>by rw[cv u]
     _=∑u:O f,p^u.1:=lN e (fun u:O f=>p^u.1)
  simp_rw[cu,mJ,mI,nn,rT];ring
 have cz:(p-1)*∑u:O f,p^u.1=m:=by
  have h1:∑u:O f,p^u.1=∑u∈my f,p^u:=mf (fun u=>p^u) f;rw[h1]
  have cy:∀r:T,(p-1)*∑u∈my r,p^u=p^r-1:=by{intro r;induction r with|zero=>simp|succ r ih=>{rw[mM,sl,ih];have hn:1<=p^r:=oB r p (by omega);have hm:(p-1)*p^r+p^r=p*p^r:=by{rw[<-Nat.add_one_mul,oq (by omega)]};rw[rG];omega}}
  exact cy f
 have c2:f*(p-1)*m<=c.natAbs*d*m:=by
  calc f*(p-1)*m=(p-1)*(f*m):=by ring
    _<=(p-1)*(∑u:O f,S u):=oY (p-1) b1
    _=c.natAbs*d*((p-1)*∑u:O f,p^u.1):=by{rw[c0];ring}
    _=c.natAbs*d*m:=by rw[cz]
 have f2:f*(p-1)<=c.natAbs*d:=pn c2 cr;have hg:c.natAbs*d<=c.natAbs*j:=oY c.natAbs hl;omega
lemma ia{p f d j:T}[sv p]{c:I}(hf:1<=f)(hc:c≠0)(cu:1<=d)(cr:d<=j)(c2:c.natAbs*j < f*(p-1))(a:O d->T):∃o:(qX p f)ˣ, (o:qX p f)^(c*∑S:O d,(p^(a S%f):I))≠1:=by
 classical
 let K:=qX p f;have _:qK K:=nl K;have c1:nk K=p^f:=by{rw[<-om];exact nD p f (by omega)};have c0:nk Kˣ=p^f-1:=by{rw[nm,c1]};obtain⟨o,ca⟩:=IsCyclic.exists_generator (α:=Kˣ);refine⟨o,?_⟩;intro heq;have cf:orderOf o=p^f-1:=by{rw[orderOf_eq_card_of_forall_mem_zpowers ca,om,c0]};have cb:o^(c*∑S:O d,(p^(a S%f):I))=1:=by{apply qj;simpa[Units.val_zpow_eq_zpow_val] using heq};have b0:(orderOf o:I) ∣ (c*∑S:O d,(p^(a S%f):I)):=orderOf_dvd_iff_zpow_eq_one.mpr cb;rw[cf] at b0;have b1:(p^f-1) ∣ (c*∑S:O d,(p^(a S%f):I)).natAbs:=Int.natCast_dvd.mp b0;have an:(c*∑S:O d,(p^(a S%f):I)).natAbs =c.natAbs*∑S:O d,p^(a S%f):=by{rw[Int.natAbs_mul];congr 1;have cc:(∑S:O d,(p^(a S%f):I))=((∑S:O d,p^(a S%f):T):I):=by{push_cast;rfl};rw[cc,Int.natAbs_natCast]};rw[an] at b1;exact iS (Fact.out:p.Prime).two_le hf hc cu cr c2 a b1
lemma gh(p f:T)[sv p](hf:1<=f)(φ:qX p f →ₗ[W p] qX p f):∃hl:O f->qX p f, ∀x:qX p f,φ x=∑a:O f,hl a*x^(p^a.1):=by
 classical
 let K:=qX p f;have _:qK K:=nl K;have cu:nk K=p^f:=by{rw[<-om];exact nD p f (by omega)};have s0:CharP K p:=r4;let o:O f->(K →ₗ[W p] K):=fun a=>{toFun:=fun x=>x^(p^a.1),map_add':=fun x y=>add_pow_char_pow x y p a.1,map_smul':=fun c x=>by{simp only[q0];rw[lD,lD,s6,<-map_pow];have hw:∀r:T,c^(p^r)=c:=by{intro r;induction r with|zero=>simp|succ r ih=>rw[rF,se,ih,qx]};rw[hw a.1]}}
 have hh:nv o:=by{intro a b t0;by_contra hne;obtain⟨an,hp⟩:=IsCyclic.exists_generator (α:=Kˣ);have m2:orderOf an=p^f-1:=by{rw[orderOf_eq_card_of_forall_mem_zpowers hp,om,nm,cu]};have e1:(an:K)^(p^a.1)=(an:K)^(p^b.1):=lF t0 (an:K);have t4:2<=p:=(Fact.out:p.Prime).two_le;have cb:∀u v:O f,u.1 < v.1->(an:K)^(p^u.1)≠(an:K)^(p^v.1):=by{intro u v so t1;have c2:p^u.1 < p^v.1:=p8 (by omega) so;have hn:an^(p^v.1-p^u.1)=1:=by{apply qj;have p1:(an:K)^(p^u.1)*(an:K)^(p^v.1-p^u.1)=(an:K)^(p^u.1)*1:=by{rw[<-rH,pr c2.le,rK,t1]};exact mul_left_cancel₀ (sh (p^u.1) an.ne_zero) (by simpa[qg] using p1)};have p2:(p^f-1) ∣ (p^v.1-p^u.1):=by{rw[<-m2];exact orderOf_dvd_of_pow_eq_one hn};have m1:0 < p^v.1-p^u.1:=Nat.sub_pos_of_lt c2;have t5:p^f-1<=p^v.1-p^u.1:=oF m1 p2;have sj:p^v.1 < p^f:=p8 (by omega) v.2;have r3:1<=p^u.1:=oB _ _ (by omega);omega};rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with ht | hgt;{exact cb a b ht e1};{exact cb b a hgt e1.symm}}
 have b1:LinearIndependent K o:=by
  rw[Fintype.linearIndependent_iff];intro g hg;by_contra hne;let P:T->Prop:=fun k=>∃c:O f->K,(∑a:O f,c a•o a)=0/\(Finset.univ.filter (fun a=>c a≠0)).card=k/\0 < k;have k1:∃k,P k:=by{refine⟨(Finset.univ.filter (fun a=>g a≠0)).card,g,hg,rfl,?_⟩;rw[Finset.card_pos];by_contra hempty;rw[Finset.not_nonempty_iff_eq_empty] at hempty;apply hne;intro a;by_contra hga;have ca:a∈Finset.univ.filter (fun a=>g a≠0):=Finset.mem_filter.mpr ⟨mq a,hga⟩;rw[hempty] at ca;exact rZ ca (by simp)};let hm:=oM k1;obtain⟨c,c1,cc,fg⟩:=oI k1;set S:=Finset.univ.filter (fun a=>c a≠0);have lm:S.Nonempty:=Finset.card_pos.mp (cc.symm ▸ fg);obtain⟨b0,cr⟩:=lm;have qc:c b0≠0:=(Finset.mem_filter.mp cr).2;by_cases f2:S.card=1;{obtain⟨b,hb⟩:=Finset.card_eq_one.mp f2;have h3:b0=b:=Finset.mem_singleton.mp (hb ▸ cr);subst h3;have cw:=lF c1 (1:K);simp only[nQ,nN,nR,rT,o,nV,lh,one_pow,rK] at cw;rw[mr b0] at cw;{exact qc cw};{intro a _ e0;by_contra k2;have ca:a∈S:=Finset.mem_filter.mpr ⟨mq a,k2⟩;rw[hb,Finset.mem_singleton] at ca;exact e0 ca};{intro h;exact rZ (mq _) h}}
  {have f1:1 < S.card:=by omega
   obtain⟨c0,k3,hs⟩:∃c0∈S,c0≠b0:=Finset.exists_mem_ne f1 b0;have pz:c c0≠0:=(Finset.mem_filter.mp k3).2;have r1:o c0≠o b0:=fun heq=>hs (hh heq);obtain⟨y,hy⟩:∃y:K,y^(p^c0.1)≠y^(p^b0.1):=by{by_contra hall;push Not at hall;apply r1;ext x;exact hall x};let c':O f->K:=fun a=>c a*(y^(p^a.1)-y^(p^b0.1))
   have e2:(∑a:O f,c' a•o a)=0:=by
    ext x;have h1:=lF c1 (y*x);have h2:=qZ (y^(p^b0.1) * ·) (lF c1 x);simp only[nQ,nN,nR,rT,o,nV,lh,rM] at h1 h2 ⊢;rw[mC] at h2
    calc ∑a:O f,c' a*x^(p^a.1)
        = (∑a:O f,c a*(y*x)^(p^a.1)) -
          (∑a:O f,y^(p^b0.1)*(c a*x^(p^a.1))):=by
          rw[<-mY]
          refine mn rfl fun a _=>?_
          dsimp only[c'];rw[s6];ring
      _=0-0:=by rw[h1,h2]
      _=0:=rk 0
   set S':=Finset.univ.filter (fun a=>c' a≠0)
   have cz:S' ⊂ S:=by{rw[Finset.ssubset_iff_of_subset];{refine⟨b0,cr,?_⟩;simp[S',c']};{intro a ha;have e0:=(Finset.mem_filter.mp ha).2;refine Finset.mem_filter.mpr ⟨mq a,?_⟩;intro k2;apply e0;simp[c',k2]}}
   have hd:S'.Nonempty:=by{refine⟨c0,Finset.mem_filter.mpr ⟨mq c0,?_⟩⟩;exact mul_ne_zero pz (sub_ne_zero.mpr hy)};have ht:S'.card < hm:=by{dsimp only[hm];rw[<-cc];exact Finset.card_lt_card cz}
   exact oL k1 ht ⟨c',e2,rfl,Finset.card_pos.mpr hd⟩}
 have f0:o7 (W p) K=f:=by{have cy:p^o7 (W p) K=p^f:=by{have h1:=oa (K:=W p) (V:=K);rw[qq,cu] at h1;exact h1.symm};exact p7 (Fact.out:p.Prime).one_lt cy};let bK:o8 (O f) (W p) K:=(o9 (W p) K).reindex (finCongr f0);let r2:(K →ₗ[W p] K) ≃ₗ[K] (O f->K):={toFun:=fun ψ i=>ψ (bK i),invFun:=fun v=>bK.constr (W p) v,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,left_inv:=fun ψ=>by{apply bK.ext;intro i;simp},right_inv:=fun v=>by{funext i;simp}};have cx:o7 K (K →ₗ[W p] K)=f:=by{rw[LinearEquiv.finrank_eq r2,Module.finrank_fin_fun]};have cf:Submodule.span K (Set.range o)=⊤:=by{apply Submodule.eq_top_of_finrank_eq;rw[finrank_span_eq_card b1,nn,cx]};let cv:o8 (O f) K (K →ₗ[W p] K):=Module.Basis.mk b1 (le_of_eq cf.symm);refine⟨fun a=>cv.repr φ a,fun x=>?_⟩;have hr:∑a:O f,(cv.repr φ a)•o a=φ:=by{have h1:=cv.sum_repr φ;simpa[cv,Module.Basis.coe_mk] using h1};have cw:=lF hr x;simp only[nQ,nN,rT,o,nV,lh] at cw;exact cw.symm
lemma a1{G:Type}[J G](p f:T)[sv p](n:T):nv (b7 ({a:=(qr (s5 p) (qX p f)).toAddMonoidHom,ms:=fun _ _=>rfl} :
  d6 (sy G p) (L G (qX p f))) n):=by
 let K:=qX p f;let ι:W p →ₗ[W p] K:=Algebra.linearMap (W p) K;have b0:nv ι:=(r5 (W p) K).injective;obtain⟨o,hW⟩:=q6 (nO ι);let proj:K →ₗ[W p] nO ι:=q5 (nO ι) o hW;let b1:W p ≃ₗ[W p] nO ι:=LinearEquiv.ofInjective ι b0;let π:K →ₗ[W p] W p:=b1.symm.toLinearMap.comp proj;have c1:∀a:W p,π (ι a)=a:=by{intro a;change b1.symm (proj (ι a))=a;have c0:ι a∈nO ι:=⟨a,rfl⟩;have hp:proj (ι a)=⟨ι a,c0⟩:=q2 hW ⟨ι a,c0⟩;rw[hp];exact b1.symm_apply_apply a};let an:d6 (sy G p) (L G K):={a:=(qr (s5 p) K).toAddMonoidHom,ms:=fun _ _=>rfl};let S:d6 (L G K) (sy G p):={a:=π.toAddMonoidHom,ms:=fun _ _=>rfl};have c2:S.comp an=bq (sy G p):=by{have ca:S.a.comp an.a=lk (W p):=by{ext a;have heq:(qr (s5 p) K) a=ι a:=by{rw[<-qm a,map_natCast];change(a.val:K)=r5 (W p) K (a.val:W p);rw[map_natCast]};change π (qr (s5 p) K a)=a;rw[heq,c1]};cases h1:S.comp an;cases h2:bq (sy G p);have : (S.comp an).a=(bq (sy G p)).a:=ca;rw[h1,h2] at this;dsimp at this;subst this;rfl};intro x y cc;have h1:=qZ (b7 S n) cc;change((b7 S n).comp (b7 an n)) x =((b7 S n).comp (b7 an n)) y at h1;rw[<-aJ,c2,aS] at h1;exact h1
lemma jO(p n:T)[sv p][qS n](w:Tp p)(hw:n•w=0):∃ ψ:W n →+ Tp p,ψ 1=w:=by{refine⟨{toFun:=fun a=>a.val•w,map_zero':=by{simp[qv]},map_add':=fun a b=>by{rw[qs];have o:=oJ (a.val+b.val) n;have h1:(a.val+b.val)•w=(((a.val+b.val)/n)*n+(a.val+b.val)%n)•w:=by{rw[rz,o]};rw[rt,rt,ru,hw,ro,ri] at h1;exact h1.symm}},?_⟩;by_cases an:n=1;{subst an;have S:w=0:=by{simpa using hw};change(1:W 1).val•w=w;rw[S,ro]};{have hgt:1 < n:=by{have:=NeZero.pos n;omega};have : qT (1 < n):=⟨hgt⟩;simp[qt]}}
lemma fX{G:Type}[J G](p n:T)[sv p](x:sx G p n):b7 (bs G p).p n x=p•x:=by{obtain⟨S,rfl⟩:=aN x;rw[<-rg];apply qZ bw;apply U;funext t;have o:∀(m:T) (c:dW (d1 G (sw G p)) n),(m•c).1 t=m•c.1 t:=by{intro m c;induction m with|zero=>simp;rfl|succ m ih=>rw[rv,rv];exact qZ (· + c.1 t) ih};change(p^1)•S.1 t=_;rw[rE];exact(o p S).symm}
def eC{V A:Type}[qD V][qD A]:(V →+ A) →+ F (B V) (L (B V) A) 1 where
 toFun φ:=bw ⟨fun t=>φ (t 0).toAdd,by
  funext t;let f:(d1 (B V) (L (B V) A)).obj 1:=fun u=>φ (u 0).toAdd;change(d1 (B V) (L (B V) A)).d 1 f t=0;rw[di,lW];have h0:(0:O 2).contractNth (·*·) t 0=t 0*t 1:=by{simp[lR]};have h1:(1:O 2).contractNth (·*·) t 0=t 0:=by{simp[lR]};dsimp only[f];rw[h0,h1];simp only[lV,ri,rE,rO,rQ,lY];have h2:((-1:I)^2)•φ (t 0).toAdd=φ (t 0).toAdd:=by{norm_num};have o:(Fin.succ (0:O 1):O 2)=1:=rfl;rw[h2,o,show(t 0*t 1).toAdd=(t 0).toAdd+(t 1).toAdd from rfl,r7]
  abel⟩
 map_zero':=by{rw[<-r8 (bw:dW (d1 (B V) (L (B V) A)) 1 →+ _)];exact qZ bw (U (funext fun _=>rfl))}
 map_add' _ _:=by{rw[<-r7];exact qZ bw (U (funext fun _=>rfl))}
lemma iE{V A:Type}[qD V][qD A]:nu (eC (V:=V) (A:=A)):=by{intro x;obtain⟨o,rfl⟩:=aN x;let G:=B V;let φ:V →+ A:={toFun:=fun v=>o.1 (fun _=>oj v),map_zero':=by{have S:=r0 o.2 (fun _=>(1:G));rw[di,lW] at S;have h0:(0:O 2).contractNth (·*·) (fun _:O 2=>(1:G))=fun _=>(1:G):=by{funext i;simp[lR]};have h1:(1:O 2).contractNth (·*·) (fun _:O 2=>(1:G))=fun _=>(1:G):=by{funext i;simp[lR]};rw[h0,h1] at S;simp only[lV,ri,rE,rO,rQ,lY] at S;have h2:((-1:I)^2)•o.1 (fun _=>(1:G))=o.1 (fun _=>(1:G)):=by{norm_num};rw[h2] at S;change o.1 (fun _=>1)+(-o.1 (fun _=>1)+o.1 (fun _=>1))=0 at S;simpa using S},map_add':=fun v w=>by{have S:=r0 o.2 (fun i:O 2=>if i.1=0 then oj v else oj w);rw[di,lW] at S;have an:(fun i:O 1=>(fun j:O 2=>if j.1=0 then oj v else oj w) i.succ) =fun _=>oj w:=funext fun i=>by{rw[lX i];rfl};have h0:(0:O 2).contractNth (·*·) (fun j:O 2=>if j.1=0 then oj v else oj w) =fun _=>oj (v+w):=funext fun i=>by{rw[lX i];simp[lR]};have h1:(1:O 2).contractNth (·*·) (fun j:O 2=>if j.1=0 then oj v else oj w) =fun _=>oj v:=funext fun i=>by{rw[lX i];simp[lR]};rw[an,h0,h1] at S;simp only[lV,ri,rE,rO,rQ,lY] at S;have h2:((-1:I)^2)•o.1 (fun _=>oj v)=o.1 (fun _=>oj v):=by{norm_num};rw[h2] at S;change o.1 (fun _=>oj w) +(-o.1 (fun _=>oj (v+w))+o.1 (fun _=>oj v))=0 at S;rw[<-rJ];have : o.1 (fun _=>oj (v+w)) -(o.1 (fun _=>oj v)+o.1 (fun _=>oj w)) = -(o.1 (fun _=>oj w) +(-o.1 (fun _=>oj (v+w))+o.1 (fun _=>oj v))):=by{abel};rw[this,S,rm]}};refine⟨φ,?_⟩;change bw _=_;apply qZ bw;apply U;funext t;let cf:(O 1->G)->A:=o.1;change cf (fun _=>t 0)=cf t;exact qZ cf (funext fun i=>by{rw[lX i]})}
lemma iQ{V:Type}[qD V][qL V](p:T)[sv p](r1:∀v:V,∃k:T,p^k•v=0):let Vp:=ll (r6 p:V →+ V)
  let eP:W p ≃+ W (p^1):=by{rw[rE]};let iP:W p →+ Tp p:=(bg p 1).comp eP.toAddMonoidHom
  ∃cy:(V →+ Tp p) →+ (Vp →+ W p),(∀(φ:V →+ Tp p) (v:Vp),iP (cy φ v)=φ v.1)/\ nu cy/\
   (∀ φ:V →+ Tp p,cy φ=0->∃ ψ:V →+ Tp p,p•ψ=φ):=by
 classical
 let Vp:=ll (r6 p:V →+ V);have f0:0 < p:=(Fact.out:p.Prime).pos;have _:qS p:=⟨f0.ne'⟩;let eP:W p ≃+ W (p^1):=by{rw[rE]};let iP:W p →+ Tp p:=(bg p 1).comp eP.toAddMonoidHom;have cb:nv iP:=(al p 1).comp eP.injective
 have S:∀x:Tp p,p•x=0↔∃a:W p,iP a=x:=by
  intro x;have h1:=aa p 1 x
  rw[show p•x=p^1•x by rw[rE],h1]
  exact⟨fun⟨a,ha⟩=>⟨eP.symm a,by simpa[iP] using ha⟩,fun⟨a,ha⟩=>⟨eP a,ha⟩⟩
 have an:∀(φ:V →+ Tp p) (v:Vp),p•φ v.1=0:=fun φ v=>by rw[<-rg,show p•v.1=0 from v.2,r8]
 let cy:(V →+ Tp p) →+ (Vp →+ W p):=
  {toFun:=fun φ=>
    {toFun:=fun v=>((S (φ v.1)).mp (an φ v)).choose,map_zero':=cb (by{rw[r8];exact((S (φ 0)).mp (by rw[r8,ro])).choose_spec.trans (r8 φ)}),map_add':=fun v₁ v₂=>cb (by{rw[r7];have h1:=((S (φ v₁.1)).mp (an φ v₁)).choose_spec;have h2:=((S (φ v₂.1)).mp (an φ v₂)).choose_spec;have hr:=((S (φ (v₁+v₂).1)).mp (an φ (v₁+v₂))).choose_spec;rw[h1,h2,hr];exact r7 φ v₁.1 v₂.1})},
   map_zero':=by{apply li;intro v;apply cb;change iP ((S ((0:V →+ Tp p) v.1)).mp (an 0 v)).choose=iP 0;rw[r8];exact((S ((0:V →+ Tp p) v.1)).mp (an 0 v)).choose_spec},map_add':=fun c2 c1=>by{apply li;intro v;apply cb;change iP ((S ((c2+c1) v.1)).mp (an (c2+c1) v)).choose =iP (((S (c2 v.1)).mp (an c2 v)).choose +((S (c1 v.1)).mp (an c1 v)).choose);rw[r7];have h1:=((S (c2 v.1)).mp (an c2 v)).choose_spec;have h2:=((S (c1 v.1)).mp (an c1 v)).choose_spec;have hr:=((S ((c2+c1) v.1)).mp (an (c2+c1) v)).choose_spec;rw[h1,h2,hr];rfl}}
 have ca:∀(φ:V →+ Tp p) (v:Vp),iP (cy φ v)=φ v.1:=fun φ v=>((S (φ v.1)).mp (an φ v)).choose_spec;obtain⟨cr,k2,qV,b0,o,⟨eV⟩⟩:=AddCommGroup.equiv_directSum_zmod_of_finite V;let _:qK cr:=k2;have e2:∀i:cr,1<=o i->qV i=p:=by{intro i fg;have _:qS (qV i^o i):=⟨sh _ (b0 i).ne_zero⟩;obtain⟨k,hk⟩:=r1 (eV.symm (lG (fun j=>W (qV j^o j)) i 1));have h0:p^k•(1:W (qV i^o i))=0:=by{have cw:=qZ (fun x=>(eV x) i) hk;simp only[rg,r8,lK,lc] at cw;rw[<-rg (lG (fun j=>W (qV j^o j)) i),lH] at cw;exact cw};rw[sg,rK] at h0;have m0:qV i ∣ p^k:=(sr (qV i) (by omega)).trans ((qn (p^k) (qV i^o i)).mp h0);exact(p6 (b0 i) Fact.out).mp ((b0 i).dvd_of_dvd_pow m0)}
 have hh:∀(s:qM cr) (g:cr->qJ cr fun j=>W (qV j^o j)) (j:cr),(∑i∈s,g i) j=∑i∈s,g i j:=by{intro s g j;induction s using mw with|empty=>simp|insert a s ha ih=>{rw[mo ha,mo ha,lJ,ih]}}
 have b1:∀v:V,v=∑i:cr,eV.symm (lG (fun j=>W (qV j^o j)) i (eV v i)):=by{intro v;apply eV.injective;rw[rd];ext j;simp only[lc];rw[hh,mr j];{rw[lH]};{intro i _ hne;exact lI _ _ _ (Ne.symm hne)};{intro h;exact rZ (mq _) h}}
 refine⟨cy,ca,?_,?_⟩
 {intro α
  have hcoord:∀i:cr,∃ ψ:W (qV i^o i) →+ Tp p,∀a:W (qV i^o i),(h:p•eV.symm (lG _ i a)=0)->ψ a=iP (α ⟨eV.symm (lG _ i a),h⟩):=by
   intro i;by_cases fg:o i=0;{refine⟨0,fun a h=>?_⟩;have ha0:a=0:=by{have : qC (W (qV i^o i)):=by{rw[fg,rD];infer_instance};exact q8 a 0};subst ha0;have h0:(⟨eV.symm (lG _ i 0),h⟩:Vp)=0:=by{apply U;simp};rw[h0,r8,r8];simp}
   {have hge:1<=o i:=oA fg
    have f2:qV i=p:=e2 i hge;have _:qS (qV i^o i):=⟨sh _ (b0 i).ne_zero⟩;let cc:V:=eV.symm (lG (fun j=>W (qV j^o j)) i 1)
    have cu:p•(p^(o i-1)•cc)=0:=by{rw[<-ru,<-rG,oq hge];apply eV.injective;rw[rg,r8];simp only[cc,lc,<-rg (lG (fun j=>W (qV j^o j)) i)];ext j;by_cases e0:j=i;{subst e0;rw[lH,sg,rK,<-f2,qo];rfl};{rw[lI _ _ _ e0];rfl}}
    let cz:Tp p:=iP (α ⟨p^(o i-1)•cc,cu⟩);obtain⟨w,hw⟩:=(bf (B V) p (o i-1)).p_surj cz;have hf:p^(o i-1)•w=cz:=hw
    have e1:(qV i^o i)•w=0:=by
     rw[f2,show o i=(o i-1)+1 by omega,rG,ru,hf]
     exact(S cz).mpr ⟨α ⟨p^(o i-1)•cc,cu⟩,rfl⟩
    obtain⟨ψ,hd⟩:=jO p (qV i^o i) w e1;refine⟨ψ,fun a h=>?_⟩;have qc:p•a=0:=by{have cw:=qZ (fun x=>(eV x) i) h;simp only[rg,r8,lK,lc] at cw;rw[<-rg (lG (fun j=>W (qV j^o j)) i),lH] at cw;exact cw};rw[sg] at qc;have p1:p^o i ∣ p*a.val:=by{have hp:((p*a.val:T):W (qV i^o i))=0:=by{push_cast;rwa[qm]};have m1:qV i^o i ∣ p*a.val:=(qn (p*a.val) (qV i^o i)).mp hp;have lm:qV i^o i=p^o i:=qZ (· ^ o i) f2;exact lm ▸ m1};have h3:p^(o i-1) ∣ a.val:=by{have h1:p*p^(o i-1) ∣ p*a.val:=by{rwa[<-rG,oq hge]};exact(oU f0).mp h1};obtain⟨k,hk⟩:=h3;have cx:a=(k*p^(o i-1))•(1:W (qV i^o i)):=by{rw[sg,rK,rz,<-hk,qm]};have hm:(⟨eV.symm (lG _ i a),h⟩:Vp)=k•⟨p^(o i-1)•cc,cu⟩:=by{apply U;change eV.symm (lG _ i a)=k•(p^(o i-1)•cc);rw[<-ru,cx];simp only[cc,<-rg]}
    rw[hm,rg,rg,cx,rg,hd,ru,hf]}
  let φ:V →+ Tp p:=(lM (fun i=>(hcoord i).choose)).comp eV.toAddMonoidHom;refine⟨φ,?_⟩;apply li;intro v;apply cb;rw[ca]
  have cv:∀i:cr,p•eV.symm (lG (fun j=>W (qV j^o j)) i (eV v.1 i))=0:=by
   intro i;apply eV.injective;rw[rg,r8,lc,<-rg (lG (fun j=>W (qV j^o j)) i)];ext j;by_cases e0:j=i
   {subst e0
    have pz:p•(eV v.1 j)=0:=by
     have p2:p•v.1=0:=v.2;have h1:=qZ (fun x=>(eV x) j) p2;rw[rg,r8] at h1
     have r3:∀(n:T) (x:qJ cr fun k=>W (qV k^o k)),(n•x) j=n•x j:=by
      intro n x;induction n with
      | zero=>simp
      | succ n ih=>rw[rv,rv,lJ,ih]
     rwa[r3] at h1
    rw[lH,pz];rfl}
   {rw[lI _ _ _ e0];rfl}
  have hn:v=∑i:cr,⟨eV.symm (lG (fun j=>W (qV j^o j)) i (eV v.1 i)),cv i⟩:=by
   apply U
   have m2:∀(s:qM cr) (f:cr->Vp),(∑i∈s,f i).1=∑i∈s,(f i).1:=by
    intro s f;induction s using mw with
    | empty=>rfl
    | insert a s ha ih=>rw[mo ha,mo ha];exact qZ ((f a).1 + ·) ih
   rw[m2];exact b1 v.1
  conv_lhs=>{rw[b1 v.1]};conv_rhs=>{rw[hn]};rw[rd,rd,rd]
  refine mn rfl fun i _=>?_
  dsimp only[φ];rw[ln,lg,lc,lL]
  exact(hcoord i).choose_spec (eV v.1 i) (cv i)}
 {intro φ k1
  have hcoord:∀i:cr,∃ ψ:W (qV i^o i) →+ Tp p,∀a,p•ψ a=φ (eV.symm (lG _ i a)):=by
   intro i;by_cases fg:o i=0;{refine⟨0,fun a=>?_⟩;have ha0:a=0:=by{have : qC (W (qV i^o i)):=by{rw[fg,rD];infer_instance};exact q8 a 0};subst ha0;simp}
   {have hge:1<=o i:=oA fg
    have f2:qV i=p:=e2 i hge;have _:qS (qV i^o i):=⟨sh _ (b0 i).ne_zero⟩;let cc:V:=eV.symm (lG (fun j=>W (qV j^o j)) i 1);obtain⟨w,hw⟩:=b3 p (φ cc);change p•w=φ cc at hw
    have e1:(qV i^o i)•w=0:=by
     rw[f2,show o i=(o i-1)+1 by omega,rF,ru,hw,<-rg]
     have cu:p•(p^(o i-1)•cc)=0:=by{rw[<-ru,<-rG,oq hge];apply eV.injective;rw[rg,r8];simp only[cc,lc,<-rg (lG (fun j=>W (qV j^o j)) i)];ext j;by_cases e0:j=i;{subst e0;rw[lH,sg,rK,<-f2,qo];rfl};{rw[lI _ _ _ e0];rfl}}
     have hg:=ca φ ⟨p^(o i-1)•cc,cu⟩;rw[k1] at hg;exact hg.symm.trans (r8 iP)
    obtain⟨ψ,hd⟩:=jO p (qV i^o i) w e1;refine⟨ψ,fun a=>?_⟩;have cx:a=a.val•(1:W (qV i^o i)):=by{rw[sg,rK,qm]};conv_lhs=>{rw[cx]};conv_rhs=>{rw[cx]};rw[rg,hd,smul_comm,hw];have r2:eV.symm (lG (fun j=>W (qV j^o j)) i (a.val•1))=a.val•cc:=by{apply eV.injective;dsimp only[cc];rw[lc,rg eV,lc,<-rg (lG (fun j=>W (qV j^o j)) i)]}
    rw[r2,rg]}
  let ψ:V →+ Tp p:=(lM (fun i=>(hcoord i).choose)).comp eV.toAddMonoidHom;refine⟨ψ,?_⟩;apply li;intro v;change p•ψ v=φ v;conv_lhs=>{rw[b1 v]};conv_rhs=>{rw[b1 v]};rw[rd,rd,mD]
  refine mn rfl fun i _=>?_
  dsimp only[ψ];rw[ln,lg,lc,lL]
  exact(hcoord i).choose_spec (eV v i)}
lemma fv{V:Type}[qD V][qL V]{p f:T}[sv p](hf:1<=f){c:I}(hc:c≠0)(un:∀v:V,∃k:T,p^k•v=0)(p2:(qX p f)ˣ->(V →+ V)){cw e0:Type}[qK cw][qK e0](e₁:(V⧸(lq (r6 p:V →+ V))) ≃+ (cw->qX p f))(ud:∀(t:(qX p f)ˣ) (v:V) (i:cw),e₁ (pS (p2 t v)) i=(t:qX p f)^c*e₁ (pS v) i)(e₂:(ll (r6 p:V →+ V)) ≃+ (e0->qX p f))(uc:∀(t:(qX p f)ˣ) (v:ll (r6 p:V →+ V)) (i:e0),
   e₂ ⟨p2 t v.1,by
    change p•p2 t v.1=0
    rw[<-rg,show p•v.1=0 from v.2,r8]⟩ i =
    (t:qX p f)^c*e₂ v i)
  {j:T} (uw:0 < j) (tw:c.natAbs*j < f*(p-1))
  (z:F (B V) (L (B V) (W p)) j)
  (ur:∀t:(qX p f)ˣ,b5 (lj (p2 t)) (L (B V) (W p)) j z=z) :
  z=0:=by
 classical
 let K:=qX p f;have _:qK K:=nl K;let G:=B V;let cy:Kˣ->(G →* G):=fun t=>lj (p2 t);have cu:∀ {α A o:Type} [qP A] [qP o] (s:qM α) (f:α->(A →+ o)) (x:A),(∑r∈s,f r) x=∑r∈s,f r x:=by{intro α A o _ _ s f x;induction s using mw with|empty=>simp|insert a s ha ih=>rw[mo ha,mo ha,AddMonoidHom.add_apply,ih]};let an:W p →+* K:=qr (s5 p) K;let b0:d6 (sy G p) (L G K):={a:=an.toAddMonoidHom,ms:=fun _ _=>rfl};let c1:∀n,F G (L G K) n->Prop:=fun n x=>∃(S:qM T) (f1:T->F G (L G K) n),x=∑r∈S,f1 r/\ ∀r∈S,(n=0/\∀t:Kˣ,b5 (cy t) (L G K) n (f1 r)=f1 r)\/ (∃(d:T) (tn:1<=d) (hdn:d<=n) (a:O d->T),∀t:Kˣ,b5 (cy t) (L G K) n (f1 r) =(t:K)^(c*∑ ν:O d,(p^(a ν%f):I))•f1 r)
 have f0:∀ {n} {x y},c1 n x->c1 n y->c1 n (x+y):=by
  intro n x y ⟨S₁,t₁,hx,h1⟩ ⟨S₂,t₂,hy,h2⟩;let f2:T:=(S₁.sup id)+1;let tq:qM T:=S₂.image (· + f2);have uf:Disjoint S₁ tq:=by{rw[Finset.disjoint_left];intro r tr hr2;obtain⟨s,hs,rfl⟩:=Finset.mem_image.mp hr2;have uq:s+f2<=S₁.sup id:=mN (f:=id) tr;omega};refine⟨S₁ ∪ tq,fun r=>if r∈S₁ then t₁ r else t₂ (r-f2),?_,?_⟩
  {rw[Finset.sum_union uf,hx,hy]
   congr 1;{refine mn rfl fun r hr=>(rW hr).symm}
   {rw[Finset.sum_image (fun _ _ _ _ h=>by{omega})]
    refine mn rfl fun s hs=>?_
    have hnot:s+f2∉S₁:=by{intro tk;have uq:s+f2<=S₁.sup id:=mN (f:=id) tk;omega}
    simp[hnot]}}
  {intro r hr;dsimp only;rcases Finset.mem_union.mp hr with tr | hr2;{rw[rW tr];exact h1 r tr};{obtain⟨s,hs,rfl⟩:=Finset.mem_image.mp hr2;have hnot:s+f2∉S₁:=by{intro tk;have uq:s+f2<=S₁.sup id:=mN (f:=id) tk;omega};rw[rX hnot,Nat.add_sub_cancel];exact h2 s hs}}
 have hn:∀n,c1 n 0:=fun n=>⟨∅,fun _=>0,by simp,fun _ h=>rZ h (by simp)⟩
 have cc:∀ {n} (x:F G (L G K) n),((n=0/\∀t:Kˣ,b5 (cy t) (L G K) n x=x)\/ (∃(d:T) (tn:1<=d) (hdn:d<=n) (a:O d->T),∀t:Kˣ,b5 (cy t) (L G K) n x =(t:K)^(c*∑ ν:O d,(p^(a ν%f):I))•x))->c1 n x:=fun x hx=>⟨{0},fun _=>x,by simp,fun r hr=>by{simpa[Finset.mem_singleton.mp hr] using hx}⟩
 have ca:∀ {α:Type} (s:qM α) {n:T} (g:α->F G (L G K) n),(∀i∈s,c1 n (g i))->c1 n (∑i∈s,g i):=by{intro α s n g hg;induction s using mw with|empty=>simpa using hn n|insert a s ha ih=>{rw[mo ha];exact f0 (hg a (mV a s)) (ih fun i hi=>hg i (mW hi))}}
 have k2:∀ {a b} {x:F G (L G K) a} {y:F G (L G K) b},c1 a x->c1 b y->c1 (a+b) (bu x y):=by
  intro a b x y ⟨S₁,t₁,hx,h1⟩ ⟨S₂,t₂,hy,h2⟩;rw[hx,hy];have u8:∀(s:qM T) (w:F G (L G K) b),bu (∑r∈s,t₁ r) w=∑r∈s,bu (t₁ r) w:=by{intro s w;induction s using mw with|empty=>simp[aK]|insert u s hu ih=>rw[mo hu,mo hu,aP,ih]};have u7:∀(u:F G (L G K) a) (s:qM T),bu u (∑r∈s,t₂ r)=∑r∈s,bu u (t₂ r):=by{intro u s;induction s using mw with|empty=>simp[aD]|insert v s hv ih=>rw[mo hv,mo hv,aH,ih]};rw[u8];apply ca;intro uk ua;rw[u7];apply ca;intro tz th;apply cc;rcases h1 uk ua with ⟨ha0,tf⟩ | ⟨d₁,tn,vc,u0,tf⟩
  {rcases h2 tz th with ⟨v6,s0⟩ | ⟨d₂,ut,v4,tp,s0⟩
   {left;refine⟨by omega,fun t=>?_⟩
    rw[aQ,tf t,s0 t]}
   {right;refine⟨d₂,ut,by omega,tp,fun t=>?_⟩
    rw[aQ,tf t,s0 t,aA]}}
  {rcases h2 tz th with ⟨v6,s0⟩ | ⟨d₂,ut,v4,tp,s0⟩
   {right;refine⟨d₁,tn,by omega,u0,fun t=>?_⟩
    rw[aQ,tf t,s0 t,aI]}
   {right
    let uv:O (d₁+d₂)->T:=Fin.append u0 tp
    refine⟨d₁+d₂,by omega,by omega,uv,fun t=>?_⟩
    rw[aQ,tf t,s0 t,aI,aA,s7];congr 1;rw[<-zpow_add₀ t.ne_zero,<-sl];congr 1
    simp only[uv,mc,Fin.append_left,Fin.append_right]}}
 have uh:∀x:sA G p 1,c1 1 (b7 b0 1 x):=by
  intro x;obtain⟨φ,rfl⟩:=iE x;let u1:=lq (r6 p:V →+ V);let uj:(V⧸u1) →+ W p:=pT u1 φ (by{rintro _ ⟨v,rfl⟩;change φ (p•v)=0;rw[rg,sg,qo,rN]});let ψ:(cw->K) →+ K:=an.toAddMonoidHom.comp (uj.comp e₁.symm.toAddMonoidHom);let t9:∀i:cw,K →ₗ[W p] K:=fun i=>{toFun:=fun u=>ψ (pw i u),map_add':=fun ty tx=>by{rw[pG,r7]},map_smul':=fun r u=>by{change ψ (pw i (r•u))=r•ψ (pw i u);have m2:∀(n:T) (w:cw->K),ψ ((n:W p)•w)=(n:W p)•ψ w:=by{intro n w;have h1:(n:W p)•w=n•w:=by{simp[ox]};have h2:(n:W p)•ψ w=n•ψ w:=by{simp[ox]};rw[h1,h2,rg]};have hr:=qm r;rw[<-hr,pE,m2]}};have hh:∀i:cw,∃p1:O f->K,∀u:K,t9 i u=∑a:O f,p1 a*u^(p^a.1):=fun i=>gh p f hf (t9 i);let hm:cw->O f->(V →+ K):=fun i a=>{toFun:=fun v=>(hh i).choose a*(e₁ (pS v) i)^(p^a.1),map_zero':=by{have h0:e₁ (pS (0:V)) i=0:=by{change e₁ 0 i=0;rw[r8];rfl};rw[h0,zero_pow (sh _ (Fact.out:p.Prime).ne_zero),rM]},map_add':=fun v₁ v₂=>by{have qc:e₁ (pS (v₁+v₂)) i =e₁ (pS v₁) i+e₁ (pS v₂) i:=by{change e₁ (pS v₁+pS v₂) i=_;rw[r7];rfl};rw[qc,add_pow_char_pow _ _ p a.1,sl]}};let r1:cw->O f->F G (L G K) 1:=fun i a=>eC (hm i a)
  have tm:b7 b0 1 (eC φ)=∑i:cw,∑a:O f,r1 i a:=by
   have tg:∑i:cw,∑a:O f,r1 i a=eC (∑i:cw,∑a:O f,hm i a):=by{dsimp only[r1];rw[rd];refine mn rfl fun i _=>(rd eC _ _).symm};rw[tg];change bw _=_;apply qZ bw;apply U;funext t;set v:=(t 0).toAdd;have t1:an (φ v)=ψ (e₁ (pS v)):=by{change an (φ v)=an (uj (e₁.symm (e₁ (pS v))));rw[lf];rfl};have te:e₁ (pS v)=∑i:cw,pw i (e₁ (pS v) i):=by{funext j;simp[mG,pC]};change an (φ v)=(∑i:cw,∑a:O f,hm i a) v;rw[cu];simp_rw[cu];rw[t1];conv_lhs=>{rw[te]};rw[rd]
   refine mn rfl fun i _=>?_
   exact(hh i).choose_spec (e₁ (pS v) i)
  rw[tm];apply ca;intro i _;apply ca;intro a _;apply cc;right;refine⟨1,rI,rI,fun _=>a.1,fun t=>?_⟩;change b5 (cy t) (L G K) 1 (bw _) =(t:K)^(c*∑ _:O 1,(p^(a.1%f):I))•bw _;rw[b8];change bw _=bw _;apply qZ bw;apply U;funext u;change(hh i).choose a*(e₁ (pS (p2 t (u 0).toAdd)) i)^(p^a.1) =(t:K)^(c*∑ _:O 1,(p^(a.1%f):I)) *((hh i).choose a*(e₁ (pS (u 0).toAdd) i)^(p^a.1));rw[ud t (u 0).toAdd i,s6,m5,oy a.2];have r2:((t:K)^c)^(p^a.1)=(t:K)^(c*(p^a.1:I)):=by{rw[<-ss ((t:K)^c),<-zpow_mul,oE]};rw[r2];ring
 have ug:∀ta:sx G p 1,c1 2 (b7 b0 2 (bd G p ta)):=by
  intro ta;let Vp:=ll (r6 p:V →+ V);let eP:W p ≃+ W (p^1):=by{rw[rE]};let iP:W p →+ Tp p:=(bg p 1).comp eP.toAddMonoidHom;have tl:nv iP:=(al p 1).comp eP.injective;obtain⟨hp,ht,cb,so⟩:=iQ p un;have fg:∀ φ:V →+ Tp p,hp φ=0->bd G p (eC φ)=0:=by{intro φ ul;obtain⟨ψ,uz⟩:=so φ ul;rw[<-uz,rg];have uo:p•eC ψ=(b7 (bs G p).p 1) (eC ψ):=(fX p 1 (eC ψ)).symm;rw[uo];exact((bs G p).bA.cj 1 _).2 ⟨eC ψ,rfl⟩};let b1:(Vp →+ W p) →+ sA G p 2:={toFun:=fun α=>bd G p (eC (cb α).choose),map_zero':=fg _ (cb 0).choose_spec,map_add':=fun uy ux=>by{rw[<-r7,<-r7,<-rJ,<-rb,<-rb];apply fg;rw[rb,r7,(cb _).choose_spec,(cb _).choose_spec,(cb _).choose_spec,rk]}};have e2:∀ φ:V →+ Tp p,b1 (hp φ)=bd G p (eC φ):=by{intro φ;rw[<-rJ];change bd G p (eC (cb (hp φ)).choose)-bd G p (eC φ)=0;rw[<-rb,<-rb];apply fg;rw[rb,(cb (hp φ)).choose_spec,rk]}
  let hd:Kˣ->(Vp →+ Vp):=fun t=>
   {toFun:=fun v=>⟨p2 t v.1,by
     change p•p2 t v.1=0
     rw[<-rg,show p•v.1=0 from v.2,r8]⟩,
    map_zero':=U (r8 _),map_add':=fun _ _=>U (r7 _ _ _)}
  have k1:∀(t:Kˣ) (α:Vp →+ W p),b5 (cy t) (sy G p) 2 (b1 α)=b1 (α.comp (hd t)):=by{intro t α;obtain⟨φ,rfl⟩:=cb α;rw[e2,ar];have sj:(hp φ).comp (hd t)=hp (φ.comp (p2 t)):=by{apply li;intro v;apply tl;change iP (hp φ (hd t v))=_;rw[ht,ht];rfl};rw[sj,e2];congr 1};let bK:o8 (Module.Basis.ofVectorSpaceIndex (W p) K) (W p) K:=Module.Basis.ofVectorSpace (W p) K;have _:qK (Module.Basis.ofVectorSpaceIndex (W p) K):=nl _
  let e1:(Vp →+ K) →+ F G (L G K) 2:=
   {toFun:=fun ψ=>
     ∑r,bK r•b7 b0 2 (b1 ((bK.coord r).toAddMonoidHom.comp ψ)),
    map_zero':=by
     refine mz fun r _=>?_
     have h0:(bK.coord r).toAddMonoidHom.comp (0:Vp →+ K)=0:=by{apply li;intro v;exact r8 (bK.coord r)}
     rw[h0,r8,r8,ro],
    map_add':=fun ψ₁ ψ₂=>by
     rw[<-mu]
     refine mn rfl fun r _=>?_
     have qc:(bK.coord r).toAddMonoidHom.comp (ψ₁+ψ₂) =(bK.coord r).toAddMonoidHom.comp ψ₁+(bK.coord r).toAddMonoidHom.comp ψ₂:=by{apply li;intro v;exact r7 (bK.coord r) (ψ₁ v) (ψ₂ v)}
     rw[qc,r7,r7,rp]}
  have hw:∀(t:Kˣ) (ψ:Vp →+ K),b5 (cy t) (L G K) 2 (e1 ψ)=e1 (ψ.comp (hd t)):=by
   intro t ψ;change b5 (cy t) (L G K) 2 (∑r,bK r•b7 b0 2 (b1 ((bK.coord r).toAddMonoidHom.comp ψ)))=_;rw[rd]
   refine mn rfl fun r _=>?_
   rw[aL];congr 1;have t0:b5 (cy t) (L G K) 2 (b7 b0 2 (b1 ((bK.coord r).toAddMonoidHom.comp ψ))) =b7 b0 2 (b5 (cy t) (sy G p) 2 (b1 ((bK.coord r).toAddMonoidHom.comp ψ))):=by{obtain⟨c2,v5⟩:=aN (b1 ((bK.coord r).toAddMonoidHom.comp ψ));rw[<-v5];rfl};rw[t0,k1];rfl
  have k3:∀a:W p,an a=r5 (W p) K a:=fun a=>by{rw[<-qm a,map_natCast,map_natCast]};let cr:K->(Vp →+ K)->(Vp →+ K):=fun s f=>{toFun:=fun v=>s*f v,map_zero':=by{rw[r8,rM]},map_add':=fun ty tx=>by{rw[r7,sl]}}
  have lm:∀(s:K) (ψ:Vp →+ K),e1 (cr s ψ)=s•e1 ψ:=by
   have ti:∀(b:K) (α:Vp →+ W p),e1 (cr b (an.toAddMonoidHom.comp α)) =b•b7 b0 2 (b1 α):=by
    intro b α;have h3:∀r,((bK.coord r).toAddMonoidHom.comp (cr b (an.toAddMonoidHom.comp α))) =(bK.coord r b).val•α:=by{intro r;apply li;intro v;change bK.coord r (b*an (α v))=(bK.coord r b).val•α v;have m2:b*an (α v)=(α v)•b:=by{rw[rz,k3,lD]};rw[m2,rf,rT,sg,qm,rz]};have sc:∀r,bK r•b7 b0 2 (b1 ((bK.coord r b).val•α)) =((bK.coord r b)•bK r)•b7 b0 2 (b1 α):=by{intro r;rw[rg,rg,smul_comm,<-ox K];rw[lD,rr];congr 1;have h1:(((bK.coord r b).val:T):K)=r5 (W p) K (bK.coord r b):=by{rw[<-map_natCast (r5 (W p) K),qm]};exact h1}
    calc ∑r,bK r•b7 b0 2 (b1 ((bK.coord r).toAddMonoidHom.comp _))
        = ∑r,bK r•b7 b0 2 (b1 ((bK.coord r b).val•α)):=
          mn rfl fun r _=>by rw[h3 r]
      _=∑r,((bK.coord r b)•bK r)•b7 b0 2 (b1 α):=
          mn rfl fun r _=>sc r
      _=(∑r,(bK.coord r b)•bK r)•b7 b0 2 (b1 α):=by
          rw[mK]
      _=b•b7 b0 2 (b1 α):=by
          simp_rw[Module.Basis.coord_apply];rw[bK.sum_repr b]
   intro s ψ
   have tc:ψ=∑r,cr (bK r) (an.toAddMonoidHom.comp ((bK.coord r).toAddMonoidHom.comp ψ)):=by
    apply li;intro v;rw[cu];change ψ v=∑r,bK r*an (bK.coord r (ψ v));conv_lhs=>{rw[<-bK.sum_repr (ψ v)]}
    refine mn rfl fun r _=>?_
    rw[lD,rz,k3,Module.Basis.coord_apply]
   have t2:cr s ψ =∑r,cr (s*bK r) (an.toAddMonoidHom.comp ((bK.coord r).toAddMonoidHom.comp ψ)):=by
    apply li;intro v;rw[cu];change s*ψ v=∑r,(s*bK r)*an (bK.coord r (ψ v));conv_lhs=>{rw[<-bK.sum_repr (ψ v)]};rw[mC]
    refine mn rfl fun r _=>?_
    rw[lD,rz (r5 (W p) K _),ry,k3,Module.Basis.coord_apply]
   conv_lhs=>{rw[t2]};conv_rhs=>{rw[tc]};rw[rd,rd,mD]
   refine mn rfl fun r _=>?_
   rw[ti (s*bK r) ((bK.coord r).toAddMonoidHom.comp ψ),ti (bK r) ((bK.coord r).toAddMonoidHom.comp ψ),rr]
  obtain⟨φ,rfl⟩:=iE ta;let α:Vp →+ W p:=hp φ
  have td:b7 b0 2 (bd G p (eC φ)) =e1 (an.toAddMonoidHom.comp α):=by
   rw[<-e2 φ];have h1:an.toAddMonoidHom.comp α=cr (1:K) (an.toAddMonoidHom.comp α):=by{apply li;intro v;exact(rL _).symm};rw[h1]
   have tt:e1 (cr (1:K) (an.toAddMonoidHom.comp α)) =(1:K)•b7 b0 2 (b1 α):=by
    have h3:∀r,((bK.coord r).toAddMonoidHom.comp (cr (1:K) (an.toAddMonoidHom.comp α))) =(bK.coord r 1).val•α:=by{intro r;apply li;intro v;change bK.coord r (1*an (α v))=(bK.coord r 1).val•α v;have m2:(1:K)*an (α v)=(α v)•(1:K):=by{rw[rL,k3,lD,rK]};rw[m2,rf,rT,sg,qm,rz]}
    calc ∑r,bK r•b7 b0 2 (b1 ((bK.coord r).toAddMonoidHom.comp _))
        = ∑r,bK r•b7 b0 2 (b1 ((bK.coord r 1).val•α)):=
          mn rfl fun r _=>by rw[h3 r]
      _=∑r,((bK.coord r 1)•bK r)•b7 b0 2 (b1 α):=
          mn rfl fun r _=>by
            rw[rg,rg,smul_comm,<-ox K,
              lD,rr]
            congr 1;have ui:(((bK.coord r 1).val:T):K)=r5 (W p) K (bK.coord r 1):=by{rw[<-map_natCast (r5 (W p) K),qm]};exact ui
      _=(∑r,(bK.coord r 1)•bK r)•b7 b0 2 (b1 α):=by rw[mK]
      _=(1:K)•b7 b0 2 (b1 α):=by
          simp_rw[Module.Basis.coord_apply];rw[bK.sum_repr 1]
   rw[tt,rq]
  rw[td];let ψ₂:(e0->K) →+ K:=(an.toAddMonoidHom.comp α).comp e₂.symm.toAddMonoidHom;let m0:∀i:e0,K →ₗ[W p] K:=fun i=>{toFun:=fun u=>ψ₂ (pw i u),map_add':=fun ty tx=>by{rw[pG,r7]},map_smul':=fun r u=>by{change ψ₂ (pw i (r•u))=r•ψ₂ (pw i u);have m2:∀(n:T) (w:e0->K),ψ₂ ((n:W p)•w)=(n:W p)•ψ₂ w:=by{intro n w;have h1:(n:W p)•w=n•w:=by{simp[ox]};have h2:(n:W p)•ψ₂ w=n•ψ₂ w:=by{simp[ox]};rw[h1,h2,rg]};rw[<-qm r,pE,m2]}};have cx:∀i:e0,∃p1:O f->K,∀u:K,m0 i u=∑a:O f,p1 a*u^(p^a.1):=fun i=>gh p f hf (m0 i);let hl:e0->O f->(Vp →+ K):=fun i a=>{toFun:=fun v=>(cx i).choose a*(e₂ v i)^(p^a.1),map_zero':=by{have h0:e₂ 0 i=0:=by{rw[r8];rfl};rw[h0,zero_pow (sh _ (Fact.out:p.Prime).ne_zero),rM]},map_add':=fun v₁ v₂=>by{have qc:e₂ (v₁+v₂) i=e₂ v₁ i+e₂ v₂ i:=by{rw[r7];rfl};rw[qc,add_pow_char_pow _ _ p a.1,sl]}}
  have tb:an.toAddMonoidHom.comp α=∑i:e0,∑a:O f,hl i a:=by
   apply li;intro v;rw[cu];simp_rw[cu];have ue:an (α v)=ψ₂ (e₂ v):=by{change an (α v)=an (α (e₂.symm (e₂ v)));rw[lf]};have te:e₂ v=∑i:e0,pw i (e₂ v i):=by{funext j;simp[mG,pC]};change an (α v)=∑i:e0,∑a:O f,(cx i).choose a*(e₂ v i)^(p^a.1);rw[ue];conv_lhs=>{rw[te]};rw[rd]
   refine mn rfl fun i _=>?_
   exact(cx i).choose_spec (e₂ v i)
  rw[tb,rd];apply ca;intro i _;rw[rd];apply ca;intro a _;apply cc;right
  refine⟨1,rI,by omega,fun _=>a.1,fun t=>?_⟩
  rw[hw];have t4:(hl i a).comp (hd t) =cr ((t:K)^(c*∑ _:O 1,(p^(a.1%f):I))) (hl i a):=by{ext v;change(cx i).choose a*(e₂ (hd t v) i)^(p^a.1) =(t:K)^(c*∑ _:O 1,(p^(a.1%f):I)) *((cx i).choose a*(e₂ v i)^(p^a.1));have v2:e₂ (hd t v) i=(t:K)^c*e₂ v i:=uc t v i;rw[v2,s6,m5,oy a.2];have r2:((t:K)^c)^(p^a.1)=(t:K)^(c*(p^a.1:I)):=by{rw[<-ss ((t:K)^c),<-zpow_mul,oE]};rw[r2];ring};rw[t4,lm]
 have t3:∀ {n:T} (y:sA G p n),dn G p n y->c1 n (b7 b0 n y):=by{intro n y uu;induction uu with|deg0 x=>{apply cc;left;refine⟨rfl,fun t=>?_⟩;obtain⟨c0,rfl⟩:=aN x;change bw _=_;apply qZ bw;apply U;funext u;let cf:(O 0->G)->W p:=c0.1;change an (cf (cy t ∘ u))=_;exact qZ an (qZ cf (funext fun i=>lS i))}|deg1 x=>exact uh x|deg2 w=>exact ug w|add _ _ u4 u3=>rw[r7];exact f0 u4 u3|cup _ _ u4 u3=>{rw[ad an];exact k2 u4 u3}}
 have tu:c1 j (b7 b0 j z):=t3 z (gs p un j z);have ub:∀t:Kˣ,b5 (cy t) (L G K) j (b7 b0 j z) =b7 b0 j z:=by{intro t;have t0:b5 (cy t) (L G K) j (b7 b0 j z) =b7 b0 j (b5 (cy t) (sy G p) j z):=by{obtain⟨cz,rfl⟩:=aN z;rfl};rw[t0,ur t]};have t7:∑t:Kˣ,b5 (cy t) (L G K) j (b7 b0 j z) =((nk Kˣ:T):K)•b7 b0 j z:=by{simp_rw[ub];rw[mJ,mI,<-ox K]};obtain⟨S,f1,r3,m1⟩:=tu
 have t6:(∑t:Kˣ,b5 (cy t) (L G K) j (b7 b0 j z) :F G (L G K) j)=0:=by
  let P:Kˣ->(F G (L G K) j →+ F G (L G K) j):=fun t=>b5 (cy t) (L G K) j;change ∑t:Kˣ,P t (b7 b0 j z)=0;simp_rw[r3,rd];rw[mH]
  refine mz fun r hr=>?_
  rcases m1 r hr with ⟨vb,_⟩ | ⟨d,tn,v3,a,us⟩;{omega};{simp_rw[show ∀t:Kˣ,P t (f1 r)=(t:K)^(c*∑ ν:O d,(p^(a ν%f):I))•f1 r from us,<-mK];have u9:∑t:Kˣ,(t:K)^(c*∑ ν:O d,(p^(a ν%f):I))=0:=iq _ (ia hf hc tn v3 tw a);rw[u9,rn]}
 have t5:((nk Kˣ:T):K)≠0:=by{have tv:nk K=p^f:=by{rw[<-om];exact nD p f (by omega)};rw[nm,tv];have tj:1<=p^f:=oB f p (Fact.out:p.Prime).pos;have h1:(((p^f-1:T):K))+1=((p^f:T):K):=by{simpa using qZ (Nat.cast:T->K) (oq tj)};have um:((p^f:T):K)=0:=by{rw[oE,CharP.cast_eq_zero K p,zero_pow (by omega)]};rw[um] at h1;intro h0;rw[h0,ri] at h1;exact one_ne_zero h1};have u6:b7 b0 j z=0:=by{have m2:((nk Kˣ:T):K)•b7 b0 j z=0:=t7.symm.trans t6;have pz:=qZ ((((nk Kˣ:T):K)⁻¹)•·) m2;rw[s7,inv_mul_cancel₀ t5,rq,ro] at pz;exact pz};exact a1 p f j (u6.trans (r8 _).symm)
lemma gm{G₁ G₂ Δ:Type}[J G₁][J G₂][J Δ][qL G₁][qL G₂][qL Δ]{p:T}[sv p](f1:ou (ol Δ) p)(o:Δ →* MulAut G₂){j:T}(e0:∀v,1<=v->v<=j->∀y:F G₂ (L G₂ (W p)) v,(∀S:Δ,b5 (o S).toMonoidHom (L G₂ (W p)) v y=y)->y=0)(z:F (G₁×G₂) (L (G₁×G₂) (W p)) j)(f0:∀S:Δ,b5 (od (oc G₁) (o S).toMonoidHom)
    (L (G₁×G₂) (W p)) j z=z) :
  ∃a:F G₁ (L G₁ (W p)) j,
   b5 (ob G₁ G₂) (L G₁ (W p)) j a=z:=by
 classical
 have _:qK Δ:=nl Δ;let b0:Δ->(G₁×G₂ →* G₁×G₂):=fun S=>od (oc G₁) (o S).toMonoidHom
 have c1:∀ {m:T} (hm:m<=j) {w:F (G₁×G₂) (L (G₁×G₂) (W p)) m},et m w->∃a:F G₁ (L G₁ (W p)) m,b5 (ob G₁ G₂) (L G₁ (W p)) m a =∑S:Δ,b5 (b0 S) (L (G₁×G₂) (W p)) m w:=by{intro m hm w hw;induction hw with|zero=>{refine⟨0,?_⟩;simp[r8]}|add _ _ hg hf=>{obtain⟨h3,cx⟩:=hg hm;obtain⟨fg,cw⟩:=hf hm;refine⟨h3+fg,?_⟩;simp only[r7,mu,cx,cw]}|@cup a b α β=>{have cu:∀S:Δ,b5 (b0 S) (L (G₁×G₂) (W p)) a (b5 (ob G₁ G₂) (L G₁ (W p)) a α) =b5 (ob G₁ G₂) (L G₁ (W p)) a α:=by{intro S;obtain⟨hs,rfl⟩:=aN α;rfl};have cr:∀S:Δ,b5 (b0 S) (L (G₁×G₂) (W p)) b (b5 (oe G₁ G₂) (L G₂ (W p)) b β) =b5 (oe G₁ G₂) (L G₂ (W p)) b (b5 (o S).toMonoidHom (L G₂ (W p)) b β):=by{intro S;obtain⟨f2,rfl⟩:=aN β;rfl};have b1 :∑S:Δ,b5 (b0 S) (L (G₁×G₂) (W p)) (a+b) (bu (b5 (ob G₁ G₂) (L G₁ (W p)) a α) (b5 (oe G₁ G₂) (L G₂ (W p)) b β)) =bu (b5 (ob G₁ G₂) (L G₁ (W p)) a α) (b5 (oe G₁ G₂) (L G₂ (W p)) b (∑S:Δ,b5 (o S).toMonoidHom (L G₂ (W p)) b β)):=by{simp_rw[aQ,cu,cr,rd];have e2:∀(s:qM Δ) (u:F (G₁×G₂) (L (G₁×G₂) (W p)) a) (f:Δ->F (G₁×G₂) (L (G₁×G₂) (W p)) b),(∑S∈s,bu u (f S))=bu u (∑S∈s,f S):=by{intro s u f;induction s using mw with|empty=>simp[aD]|insert d s hd ih=>rw[mo hd,mo hd,ih,aH]};exact e2 mA _ _};rw[b1];cases b with|zero=>{let y0:F G₂ (L G₂ (W p)) 0:=∑S:Δ,b5 (o S).toMonoidHom (L G₂ (W p)) 0 β;let r:W p:=(b9 G₂ (L G₂ (W p)) y0).1;refine⟨r•α,?_⟩;rw[a9,aF,aL];dsimp only[r,y0];rfl}|succ b'=>{let y:F G₂ (L G₂ (W p)) (b'+1):=∑S:Δ,b5 (o S).toMonoidHom (L G₂ (W p)) (b'+1) β;have cb:∀ γ:Δ,b5 (o γ).toMonoidHom (L G₂ (W p)) (b'+1) y=y:=by{intro γ;dsimp only[y];rw[rd];have e1:∀S:Δ,b5 (o γ).toMonoidHom (L G₂ (W p)) (b'+1) (b5 (o S).toMonoidHom (L G₂ (W p)) (b'+1) β) =b5 (o (S*γ)).toMonoidHom (L G₂ (W p)) (b'+1) β:=by{intro S;obtain⟨f2,rfl⟩:=aN β;apply qZ bw;apply U;funext t;let cf:(O (b'+1)->G₂)->W p:=f2.1;exact qZ cf (funext fun i=>by{simp[r9]})};simp_rw[e1];let cz:Δ->F G₂ (L G₂ (W p)) (b'+1):=fun S=>b5 (o S).toMonoidHom (L G₂ (W p)) (b'+1) β;exact lN (lP γ) cz};have hy0:y=0:=e0 (b'+1) (by omega) (by omega) y cb;refine⟨0,?_⟩;change b5 (ob G₁ G₂) (L G₁ (W p)) (a+(b'+1)) 0 =bu (b5 (ob G₁ G₂) (L G₁ (W p)) a α) (b5 (oe G₁ G₂) (L G₂ (W p)) (b'+1) y);rw[hy0,r8,r8,aD]}}}
 obtain⟨a,ha⟩:=c1 rI (fz j z);have cc:∑S:Δ,b5 (b0 S) (L (G₁×G₂) (W p)) j z =((nk Δ:T):W p)•z:=by{have ca:∀S:Δ,b5 (b0 S) (L (G₁×G₂) (W p)) j z=z:=f0;simp_rw[ca];rw[mJ,mI,<-ox (W p)]};rw[cc] at ha;have c0:((nk Δ:T):W p)≠0:=by{intro h0;have cv:p ∣ nk Δ:=(qn (nk Δ) p).mp h0;rw[<-om] at cv;have h1:p ∣ oD (ol Δ) p:=p4 cv (s5 p);rw[f1.gcd_eq_one] at h1;exact(Fact.out:p.Prime).not_dvd_one h1};refine⟨(((nk Δ:T):W p)⁻¹)•a,?_⟩;rw[aL,ha,s7,inv_mul_cancel₀ c0,rq]
lemma gB{G₁ G₂ Δ:Type}[J G₁][J G₂][J Δ][qL G₁][qL G₂][qL Δ]{p:T}[sv p](hn:ou (ol Δ) p)(b1:Δ →* MulAut G₂){j:T}(hj:1<=j)(k3:∀v,1<=v->v<=j->∀y:F G₂ (L G₂ (W p)) v,(∀ δ:Δ,b5 (b1 δ).toMonoidHom (L G₂ (W p)) v y=y)->y=0)(z:F (G₁×G₂) (L (G₁×G₂) (Tp p)) j)(m1:∀ δ:Δ,b5 (od (oc G₁) (b1 δ).toMonoidHom)
    (L (G₁×G₂) (Tp p)) j z=z) :
  ∃a:F G₁ (L G₁ (Tp p)) j,
   b5 (ob G₁ G₂) (L G₁ (Tp p)) j a=z:=by
 classical
 have _:qK Δ:=nl Δ;let c0:G₁ →* G₁×G₂:=MonoidHom.inl G₁ G₂;let o:Δ->(G₁×G₂ →* G₁×G₂):=fun δ=>od (oc G₁) (b1 δ).toMonoidHom;let cw:F G₁ (L G₁ (Tp p)) j:=b5 c0 (L (G₁×G₂) (Tp p)) j z;let z':F (G₁×G₂) (L (G₁×G₂) (Tp p)) j:=z-b5 (ob G₁ G₂) (L G₁ (Tp p)) j cw;have e2:∀ δ:Δ,b5 (o δ) (L (G₁×G₂) (Tp p)) j z'=z':=by{intro δ;dsimp only[z'];rw[rb,m1 δ];congr 1;obtain⟨ca,pz⟩:=aN cw;rw[<-pz];rfl};have e1:b5 c0 (L (G₁×G₂) (Tp p)) j z'=0:=by{dsimp only[z',cw];rw[rb];have f0:∀x:F G₁ (L G₁ (Tp p)) j,b5 c0 (L (G₁×G₂) (Tp p)) j (b5 (ob G₁ G₂) (L G₁ (Tp p)) j x)=x:=by{intro x;obtain⟨cx,rfl⟩:=aN x;rfl};rw[f0,rk]};suffices hz'0:z'=0 by{exact⟨cw,(sub_eq_zero.mp hz'0).symm⟩};by_contra hne;obtain⟨k,hk⟩:=j.exists_eq_succ_of_ne_zero (by omega);subst hk;obtain⟨_,e,f2⟩:=a8 (G:=G₁×G₂) p k;have hg:∃m:T,p^m•z'=0:=⟨e,f2 z'⟩;let e0:=oM hg;have cr:0 < e0:=by{by_contra h0;have p2:e0=0:=by{omega};have m2:p^0•z'=0:=p2 ▸ oI hg;exact hne (by simpa using m2)};let w:F (G₁×G₂) (L (G₁×G₂) (Tp p)) (k+1):=p^(e0-1)•z';have hr:w≠0:=oL hg (by omega);have hh:p•w=0:=by{dsimp only[w];rw[<-ru,<-rG,oq cr];exact oI hg};have hf:∀ δ:Δ,b5 (o δ) (L (G₁×G₂) (Tp p)) (k+1) w=w:=by{intro δ;dsimp only[w];rw[rg,e2 δ]};have hd:b5 c0 (L (G₁×G₂) (Tp p)) (k+1) w=0:=by{dsimp only[w];rw[rg,e1,ro]};let S:=bs (G₁×G₂) p;have f1:b7 S.p (k+1) w=0:=(fX p (k+1) w).trans hh;obtain⟨u,hu⟩:=(S.bA.ck (k+1) w).mp f1;change b7 S.i (k+1) u=w at hu;have cz:((nk Δ:T):W p)≠0:=by{intro h0;have hl:p ∣ nk Δ:=(qn (nk Δ) p).mp h0;rw[<-om] at hl;have h1:p ∣ oD (ol Δ) p:=p4 hl (s5 p);rw[hn.gcd_eq_one] at h1;exact(Fact.out:p.Prime).not_dvd_one h1};let c1:F (G₁×G₂) (L (G₁×G₂) (W p)) (k+1):=(((nk Δ:T):W p)⁻¹)•∑ δ:Δ,b5 (o δ) (L (G₁×G₂) (W p)) (k+1) u;have cc:∀ γ:Δ,b5 (o γ) (L (G₁×G₂) (W p)) (k+1) c1=c1:=by{intro γ;dsimp only[c1];rw[aL,rd];congr 1;have lm:∀ δ:Δ,b5 (o γ) (L (G₁×G₂) (W p)) (k+1) (b5 (o δ) (L (G₁×G₂) (W p)) (k+1) u) =b5 (o (δ*γ)) (L (G₁×G₂) (W p)) (k+1) u:=by{intro δ;obtain⟨cu,rfl⟩:=aN u;apply qZ bw;apply U;funext t;let cf:(O (k+1)->G₁×G₂)->W p:=cu.1;exact qZ cf (funext fun i=>by{apply pI <;> simp[o,r9]})};simp_rw[lm];let k2:Δ->F (G₁×G₂) (L (G₁×G₂) (W p)) (k+1):=fun δ=>b5 (o δ) (L (G₁×G₂) (W p)) (k+1) u;exact lN (lP γ) k2}
 have fg:b7 S.i (k+1) c1=w:=by
  have cy:b7 S.i (k+1) (∑ δ:Δ,b5 (o δ) (L (G₁×G₂) (W p)) (k+1) u) =(nk Δ)•w:=by{rw[rd];have hs:∀ δ:Δ,b7 S.i (k+1) (b5 (o δ) (L (G₁×G₂) (W p)) (k+1) u)=w:=by{intro δ;have hc:b7 S.i (k+1) (b5 (o δ) (L (G₁×G₂) (W p)) (k+1) u) =b5 (o δ) (L (G₁×G₂) (Tp p)) (k+1) (b7 S.i (k+1) u):=by{obtain⟨cu,rfl⟩:=aN u;rfl};rw[hc,hu,hf δ]};simp_rw[hs];rw[mJ,mI]};set cv:W p:=((nk Δ:T):W p)⁻¹
  have p1:∀(c:W p) (x:F (G₁×G₂) (L (G₁×G₂) (W p)) (k+1)),b7 S.i (k+1) (c•x)=c.val•b7 S.i (k+1) x:=by{intro c x;conv_lhs=>{rw[<-qm c]};rw[ox,rg]}
  dsimp only[c1];rw[p1 cv,cy,<-ru];have _:qT (1 < p):=⟨(Fact.out:p.Prime).one_lt⟩;have m0:(cv.val*nk Δ)%p=1:=by{have ht:((cv.val*nk Δ:T):W p)=1:=by{push_cast;rw[qm,inv_mul_cancel₀ cz]};have:=qZ qy ht;rw[qw,qt] at this;exact this};have hm:=oJ (cv.val*nk Δ) p;rw[m0,rz p] at hm;rw[<-hm,rt,ru,hh,ro,ri,rs]
 obtain⟨hp,hw⟩:=gm hn b1 k3 c1 cc;have c2:∃b:F G₁ (L G₁ (Tp p)) (k+1),b5 (ob G₁ G₂) (L G₁ (Tp p)) (k+1) b=w:=by{refine⟨b7 (bs G₁ p).i (k+1) hp,?_⟩;rw[<-fg,<-hw];obtain⟨ca,rfl⟩:=aN hp;rfl};obtain⟨b,hb⟩:=c2;have qc:b=0:=by{have f0:b5 c0 (L (G₁×G₂) (Tp p)) (k+1) (b5 (ob G₁ G₂) (L G₁ (Tp p)) (k+1) b)=b:=by{obtain⟨cb,rfl⟩:=aN b;rfl};rw[<-f0,hb,hd]};rw[qc,r8] at hb;exact hr hb.symm
def f7(G:Type)[J G]:Prop:=∀(A:Type) [CommGroup A] (φ:G →* A) (g:G),φ g=1
lemma f7.cP{G M:Type}[J G][qD M](hP:f7 G):qC (F G (L G M) 1):=by{refine⟨fun u v=>?_⟩;rw[<-rJ];obtain⟨c,hc⟩:=aN (u-v);rw[<-hc];let φ:G →* B M:={toFun:=fun g=>oj (c.1 (fun _=>g)),map_one':=by{have o:=r0 c.2 (fun _:O 2=>(1:G));rw[di,lW] at o;have h0:(0:O 2).contractNth (·*·) (fun _:O 2=>(1:G))=fun _=>(1:G):=by{funext i;simp[lR]};have h1:(1:O 2).contractNth (·*·) (fun _:O 2=>(1:G))=fun _=>(1:G):=by{funext i;simp[lR]};rw[h0,h1] at o;simp only[lV,ri,rE,rO,rQ,lY] at o;have h2:((-1:I)^2)•c.1 (fun _=>(1:G))=c.1 (fun _=>(1:G)):=by{norm_num};rw[h2] at o;change c.1 (fun _=>1)+(-c.1 (fun _=>1)+c.1 (fun _=>1))=0 at o;have S:c.1 (fun _=>1)=0:=by{simpa using o};exact qZ oj S},map_mul':=fun g₁ g₂=>by{have o:=r0 c.2 (fun i:O 2=>if i.1=0 then g₁ else g₂);rw[di,lW] at o;have b0:(fun i:O 1=>(fun j:O 2=>if j.1=0 then g₁ else g₂) i.succ) =fun _=>g₂:=funext fun i=>by{rw[lX i];rfl};have h0:(0:O 2).contractNth (·*·) (fun j:O 2=>if j.1=0 then g₁ else g₂) =fun _=>g₁*g₂:=funext fun i=>by{rw[lX i];simp[lR]};have h1:(1:O 2).contractNth (·*·) (fun j:O 2=>if j.1=0 then g₁ else g₂) =fun _=>g₁:=funext fun i=>by{rw[lX i];simp[lR]};rw[b0,h0,h1] at o;simp only[lV,ri,rE,rO,rQ,lY] at o;have h2:((-1:I)^2)•c.1 (fun _=>g₁)=c.1 (fun _=>g₁):=by{norm_num};rw[h2] at o;change c.1 (fun _=>g₂)+(-c.1 (fun _=>g₁*g₂)+c.1 (fun _=>g₁))=0 at o;have an:c.1 (fun _=>g₁*g₂)=c.1 (fun _=>g₁)+c.1 (fun _=>g₂):=by{rw[<-rJ];have : c.1 (fun _=>g₁*g₂)-(c.1 (fun _=>g₁)+c.1 (fun _=>g₂)) = -(c.1 (fun _=>g₂)+(-c.1 (fun _=>g₁*g₂)+c.1 (fun _=>g₁))):=by{abel};rw[this,o,rm]};exact qZ oj an}};have b1:c=0:=by{apply U;funext t;have heq:t=fun _=>t 0:=funext fun i=>by{rw[lX i]};rw[heq];have h1:oj (c.1 (fun _=>t 0))=1:=hP (B M) φ (t 0);exact Multiplicative.ofAdd.injective h1};rw[b1,r8]}
lemma aO{ι:Type}[qK ι][qY ι]{o:ι->Type}[∀i,J (o i)](hF:∀i,f7 (o i)):f7 (∀i:ι,o i):=by
 intro A _ φ f
 have an:∀(s:qM ι) (g:∀i,o i),(∀i∉s,g i=1)->φ g=1:=by
  intro s
  induction s using mw with
  | empty=>
   intro g hg;have c1:g=1:=funext fun i=>hg i (n1 i);rw[c1,ra]
  | insert a s ha ih=>
   intro g hg;let g':∀i,o i:=nx g a 1
   have S:g=pH a (g a)*g':=by{funext j;by_cases c0:j=a;{subst c0;simp[g']};{simp[g',c0]}}
   have h1:φ (pH a (g a))=1:=hF a A (φ.comp (MonoidHom.mulSingle o a)) (g a)
   have h2:φ g'=1:=ih g' fun i hi=>by
    by_cases b0:i=a;{subst b0;simp[g']}
    {simp only[g',ny b0]
     exact hg i (fun hm=>by{rcases Finset.mem_insert.mp hm with rfl | hms;{exact b0 rfl};{exact hi hms}})}
   rw[S,r9,h1,h2,rK]
 exact an mA f (fun i h=>rZ (mq i) h)
lemma a7{G₁ G₂ A:Type}[J G₁][J G₂][qD A](e:G₁ ≃* G₂)(n:T)(h₂:qC (F G₂ (L G₂ A) n)):qC (F G₁ (L G₁ A) n):=by{refine⟨fun u v=>?_⟩;have S:nv (b5 e.symm.toMonoidHom (L G₁ A) n):=by{intro x y an;have o:∀z:F G₁ (L G₁ A) n,b5 e.toMonoidHom (L G₂ A) n (b5 e.symm.toMonoidHom (L G₁ A) n z)=z:=by{intro z;obtain⟨cz,rfl⟩:=aN z;change bw _=_;congr 1;apply U;funext g;let cf:(O n->G₁)->A:=cz.1;exact qZ cf (funext fun i=>e.symm_apply_apply (g i))};rw[<-o x,<-o y,an]};exact S (q8 _ _)}
lemma af{G₁ G₂:Type}[J G₁][J G₂][qL G₁][qL G₂]{p N:T}[sv p](h₁:∀i,1<=i->i<=N->qC (F G₁ (L G₁ (W p)) i))(h₂:∀i,1<=i->i<=N->qC (F G₂ (L G₂ (W p)) i)):∀i,1<=i->i<=N->qC (F (G₁×G₂) (L (G₁×G₂) (W p)) i):=by
 intro i c2 c1;refine⟨fun u v=>?_⟩;rw[<-rJ]
 have hmain:∀ {m:T} (S:1<=m) (o:m<=N)
   {z:F (G₁×G₂) (L (G₁×G₂) (W p)) m},
   et m z->z=0:=by
  intro m S o z hz;induction hz with|zero=>rfl|add _ _ c0 b1=>rw[c0 S o,b1 S o,rj]|@cup a b α β=>{by_cases ha:1<=a;{have b0:α=0:=@q8 _ (h₁ a ha (by omega)) α 0;rw[b0,r8,aK]};{have hb:1<=b:=by{omega};have an:β=0:=@q8 _ (h₂ b hb (by omega)) β 0;rw[an,r8,aD]}}
 exact hmain c2 c1 (fz i (u-v))
lemma am{G:Type}[J G][qL G]{p N:T}[sv p](hG:∀i,1<=i->i<=N->qC (sA G p i)):∀m i,1<=i->i<=N->qC (F (O m->G) (L (O m->G) (W p)) i):=by
 intro m
 induction m with
 | zero=>
  intro i S _;refine⟨fun u v=>?_⟩;rw[<-rJ];have o:ol (O 0->G)=1:=Nat.card_eq_one_iff_unique.mpr ⟨r4,⟨lS⟩⟩;obtain⟨k,rfl⟩:=oG (by omega:i≠0);have h1:=ah (L (O 0->G) (W p)) k (u-v);rw[o,rs] at h1;exact h1
 | succ m ih=>
  let e:(O (m+1)->G) ≃* (G×(O m->G)):={toFun:=fun f=>(f 0,fun j=>f j.succ),invFun:=fun fg=>lT fg.1 fg.2,left_inv:=fun f=>by{funext i;refine m6 ?_ ?_ i;{rfl};{intro j;rfl}},right_inv:=fun⟨a,g⟩=>pI rfl (funext fun j=>rfl),map_mul':=fun f₁ f₂=>rfl}
  intro i S an;exact a7 e i (af hG ih i S an)
def da(p N:T):T:=if 2*N+1 < p then 1 else 2*N+1
lemma dQ(p N:T):1<=da p N:=by{unfold da;split_ifs <;> omega}
lemma fc(p N:T)[sv p](_hN:1<=N):2*N < da p N*(p-1):=by
 have o:2<=p:=(Fact.out:p.Prime).two_le;unfold da;split_ifs with h;{omega}
 {have h1:1<=p-1:=by omega
  calc 2*N < 2*N+1:=by omega
    _=(2*N+1)*1:=(rK _).symm
    _<=(2*N+1)*(p-1):=oY _ h1}
lemma j3(p N:T)[sv p](hN:1<=N):3 < p^da p N:=by
 have c0:=fc p N hN;have c1:2<=p:=(Fact.out:p.Prime).two_le;have b1:1<=da p N:=dQ p N;by_cases hp:p=2
 {subst hp
  have an:3<=da 2 N:=by omega
  calc 3 < 2^3:=by norm_num
    _<=2^da 2 N:=oC (by omega) an}
 {by_cases S:p=3
  {subst S
   have b0:2<=da 3 N:=by omega
   calc 3 < 3^2:=by norm_num
     _<=3^da 3 N:=oC (by omega) b0}
  {have o:4<=p:=by omega
   calc 3 < 4:=by norm_num
     _<=p^1:=by simpa using o
     _<=p^da p N:=oC (by omega) b1}}
abbrev dm(p N:T)[sv p]:Type:=qX p (da p N)
abbrev fI(p N:T)[sv p]:Type:=nY (O 2) (dm p N)
def ff{K:Type}[qF K](x:K):nY (O 2) K:=⟨!![1,x;0,1],by simp[nW]⟩
def g0{K:Type}[qF K](x:K):nY (O 2) K:=⟨!![1,0;x,1],by simp[nW]⟩
def gg{K:Type}[qF K](t:Kˣ):nY (O 2) K:=⟨!![(t:K),0;0,((t⁻¹:Kˣ):K)],by simp[nW]⟩
lemma jM{K:Type}[qF K]:ff (0:K)=1:=by{apply U;ext i j;fin_cases i <;> fin_cases j <;> simp[ff]}
lemma jd{K:Type}[qF K](x y:K):ff (x+y)=ff x*ff y:=by{apply U;ext i j;change(!![1,x+y;0,1]:qW (O 2) (O 2) K) i j =((!![1,x;0,1]:qW (O 2) (O 2) K) * !![1,y;0,1]) i j;fin_cases i <;> fin_cases j <;> simp[nX,lW,rA]}
lemma kB{K:Type}[qF K](x:K):(ff x)⁻¹=ff (-x):=(eq_inv_of_mul_eq_one_left (by rw[<-jd,sf,jM])).symm
lemma kw{K:Type}[qF K]:g0 (0:K)=1:=by{apply U;ext i j;fin_cases i <;> fin_cases j <;> simp[g0]}
lemma k8{K:Type}[qF K](x y:K):g0 (x+y)=g0 x*g0 y:=by{apply U;ext i j;change(!![1,0;x+y,1]:qW (O 2) (O 2) K) i j =((!![1,0;x,1]:qW (O 2) (O 2) K) * !![1,0;y,1]) i j;fin_cases i <;> fin_cases j <;> simp[nX,lW,rA]}
lemma kD{K:Type}[qF K](x:K):(g0 x)⁻¹=g0 (-x):=(eq_inv_of_mul_eq_one_left (by rw[<-k8,sf,kw])).symm
lemma kN{K:Type}[qF K](t₁ t₂:Kˣ):gg (t₁*t₂)=gg t₁*gg t₂:=by{apply U;ext i j;change(!![((t₁*t₂:Kˣ):K),0;0,(((t₁*t₂)⁻¹:Kˣ):K)]:qW (O 2) (O 2) K) i j =((!![(t₁:K),0;0,((t₁⁻¹:Kˣ):K)]:qW (O 2) (O 2) K) *!![(t₂:K),0;0,((t₂⁻¹:Kˣ):K)]) i j;fin_cases i <;> fin_cases j <;> simp[nX,lW,rz]}
lemma kM{K:Type}[qF K]:gg (1:Kˣ)=1:=by{apply U;ext i j;fin_cases i <;> fin_cases j <;> simp[gg]}
lemma km{K:Type}[qF K](t:Kˣ):(gg t)⁻¹=gg t⁻¹:=(eq_inv_of_mul_eq_one_left (by rw[<-kN,s3,kM])).symm
lemma hY{K:Type}[qQ K](t:Kˣ)(x:K):gg t*ff x*(gg t)⁻¹=ff ((t:K)^2*x):=by
 rw[km];apply U;ext i j;change(((!![(t:K),0;0,((t⁻¹:Kˣ):K)]:qW (O 2) (O 2) K) *!![1,x;0,1]) * !![((t⁻¹:Kˣ):K),0;0,(t:K)]) i j =(!![1,(t:K)^2*x;0,1]:qW (O 2) (O 2) K) i j
 fin_cases i <;> fin_cases j <;>
  simp[nX,lW,sq]
 ring
lemma jq{K:Type}[qQ K](t:Kˣ)(x:K):gg t*g0 x*(gg t)⁻¹=g0 (((t⁻¹:Kˣ):K)^2*x):=by
 rw[km];apply U;ext i j;change(((!![(t:K),0;0,((t⁻¹:Kˣ):K)]:qW (O 2) (O 2) K) *!![1,0;x,1]) * !![((t⁻¹:Kˣ):K),0;0,(t:K)]) i j =(!![1,0;((t⁻¹:Kˣ):K)^2*x,1]:qW (O 2) (O 2) K) i j
 fin_cases i <;> fin_cases j <;>
  simp[nX,lW,sq]
 ring
lemma kc(p N:T)[sv p]:Nontrivial (fI p N):=⟨⟨ff (1:dm p N),ff 0,fun h=>by{have o:=qZ (fun g:fI p N=>g.1 0 1) h;simp[ff] at o}⟩⟩
lemma jS(p N:T)[sv p](hN:1<=N):f7 (fI p N):=by
 classical
 let K:=dm p N;have _:qK K:=nl K;have c2:nk K=p^da p N:=by{rw[<-om];exact nD p (da p N) (by have:=dQ p N;omega)};have e1:3 < nk K:=by{rw[c2];exact j3 p N hN}
 obtain⟨o,c1⟩:∃o:Kˣ,(o:K)^2≠1:=by
  by_contra hall;push Not at hall
  have cw:(mA:qM K) ⊆ {0,1,-1}:=by{intro x _;by_cases cv:x=0;{simp[cv]};{have cy:x^2=1:=hall (ql x cv);have cx:(x-1)*(x+1)=0:=by{linear_combination cy};rcases mul_eq_zero.mp cx with h1 | h2;{have : x=1:=sub_eq_zero.mp h1;simp[this]};{have : x=-1:=eq_neg_of_add_eq_zero_left h2;simp[this]}}}
  have e2:nk K<=({0,1,-1}:qM K).card:=Finset.card_le_card cw
  have e0:({0,1,-1}:qM K).card<=3:=by
   calc ({0,1,-1}:qM K).card
       <=({1,-1}:qM K).card+1:=n3 _ _
     _<=({-1}:qM K).card+1+1:=by{linarith [n3 (1:K) {-1}]}
     _=3:=by simp
  omega
 have cf:(o:K)^2-1≠0:=sub_ne_zero.mpr c1;have cc:((o⁻¹:Kˣ):K)^2-1≠0:=by{intro h0;have h1:((o⁻¹:Kˣ):K)^2=1:=sub_eq_zero.mp h0;have h2:(o:K)^2=1:=by{have hm:(o:K)^2*((o⁻¹:Kˣ):K)^2=1:=by{rw[<-s6,qk,one_pow]};rw[h1,rK] at hm;exact hm};exact c1 h2};intro A _ φ;have an:∀y:K,φ (ff y)=1:=by{intro y;let x:=((o:K)^2-1)⁻¹*y;have b1:gg o*ff x*(gg o)⁻¹*(ff x)⁻¹=ff y:=by{rw[hY,kB,<-jd];congr 1;dsimp only[x];have : (o:K)^2*(((o:K)^2-1)⁻¹*y) + -(((o:K)^2-1)⁻¹*y) =(((o:K)^2-1)*((o:K)^2-1)⁻¹)*y:=by{ring};rw[this,mul_inv_cancel₀ cf,rL]};rw[<-b1,r9,r9,r9,map_inv,map_inv,mul_right_comm _ (φ (ff x)),s2,rL,s2]};have c0:∀y:K,φ (g0 y)=1:=by{intro y;let x:=(((o⁻¹:Kˣ):K)^2-1)⁻¹*y;have b1:gg o*g0 x*(gg o)⁻¹*(g0 x)⁻¹=g0 y:=by{rw[jq,kD,<-k8];congr 1;dsimp only[x];have : ((o⁻¹:Kˣ):K)^2*((((o⁻¹:Kˣ):K)^2-1)⁻¹*y) + -((((o⁻¹:Kˣ):K)^2-1)⁻¹*y) =((((o⁻¹:Kˣ):K)^2-1)*(((o⁻¹:Kˣ):K)^2-1)⁻¹)*y:=by{ring};rw[this,mul_inv_cancel₀ cc,rL]};rw[<-b1,r9,r9,r9,map_inv,map_inv,mul_right_comm _ (φ (g0 x)),s2,rL,s2]}
 have S:∀g:fI p N,g.1 1 0≠0->φ g=1:=by
  intro g hc;let a:=g.1 0 0;let b:=g.1 0 1;let c:=g.1 1 0;let d:=g.1 1 1;have b0:a*d-b*c=1:=by{have:=g.2;rwa[nW] at this};let u:=(1-a)/c;let y:=b+u*d
  have cr:g0 (-c)*(ff u*g)=ff y:=by
   apply U;ext i j;change((!![1,0;-c,1]:qW (O 2) (O 2) K) *((!![1,u;0,1]:qW (O 2) (O 2) K)*g.1)) i j =(!![1,y;0,1]:qW (O 2) (O 2) K) i j
   fin_cases i <;> fin_cases j <;>
    simp only[nX,lW,mh,o1,o6,o3,o4,o5]
   {change 1*(1*a+u*c)+0*(0*a+1*c)=1;dsimp only[u];rw[div_mul_cancel₀ _ hc];ring};{change 1*(1*b+u*d)+0*(0*b+1*d)=y;dsimp only[y];ring};{change -c*(1*a+u*c)+1*(0*a+1*c)=0;dsimp only[u];rw[div_mul_cancel₀ _ hc];ring}
   {change -c*(1*b+u*d)+1*(0*b+1*d)=1
    dsimp only[u]
    have h1 : -c*(1*b+(1-a)/c*d)+1*(0*b+1*d) =a*d-b*c:=by
     have : c*((1-a)/c)=1-a:=mul_div_cancel₀ _ hc
     linear_combination -d*this
    rw[h1,b0]}
  have cu:=qZ φ cr;rw[r9,r9,c0,an,an,rL,rL] at cu;exact cu
 intro g;by_cases hc:g.1 1 0≠0;{exact S g hc};{push Not at hc;have b0:g.1 0 0*g.1 1 1-g.1 0 1*g.1 1 0=1:=by{have:=g.2;rwa[nW] at this};rw[hc,rM,rl] at b0;have ha:g.1 0 0≠0:=fun h0=>by{rw[h0,rN] at b0;exact zero_ne_one b0};let w:fI p N:=ff (-1)*g0 1*ff (-1);have cb:φ w=1:=by{simp[w,an,c0]};have ca:(w*g).1 1 0=g.1 0 0:=by{change((((!![1,-1;0,1]:qW (O 2) (O 2) K) * !![1,0;1,1]) *!![1,-1;0,1])*g.1:qW (O 2) (O 2) K) 1 0=g.1 0 0;simp only[nX,lW,mh,o1,o6,o3,o4,o5,hc];ring};have h1:φ (w*g)=1:=S (w*g) (by rw[ca];exact ha);rw[r9,cb,rL] at h1;exact h1}
lemma kd(p N:T)[sv p]:ol (fI p N)=p^da p N*(p^(2*da p N)-1):=by
 classical
 let K:=dm p N;have _:qK K:=nl K;have b1:nk K=p^da p N:=by{rw[<-om];exact nD p (da p N) (by have:=dQ p N;omega)};let o:={v:K×K // v≠(0,0)}
 let toFun:fI p N->o×K:=fun g=>
  (⟨(g.1 0 0,g.1 1 0),by
   intro h0;have h1:g.1 0 0=0:=qZ pJ h0;have h2:g.1 1 0=0:=qZ pL h0;have S:=g.2;rw[nW,h1,h2] at S
   simp at S⟩,if g.1 0 0≠0 then g.1 0 1 else g.1 1 1)
 let invFun:o×K->fI p N:=fun⟨⟨⟨a,c⟩,hne⟩,x⟩=>
  if ha:a≠0 then
   ⟨!![a,x;c,(1+x*c)/a],by
    rw[nW];change a*((1+x*c)/a)-x*c=1
    rw[mul_div_cancel₀ _ ha,sd]⟩
  else
   have hc:c≠0:=fun c2=>hne (pI (not_not.mp ha) c2)
   ⟨!![0,-1/c;c,x],by
    rw[nW];change 0*x-(-1/c)*c=1
    rw[rN,zero_sub,div_mul_cancel₀ _ hc,sb]⟩
 have an:∀(a c:K) (hne:(a,c)≠(0,0)) (x:K) (ha:a≠0) (hd:(!![a,x;c,(1+x*c)/a]:qW (O 2) (O 2) K).det=1),invFun (⟨(a,c),hne⟩,x)=⟨!![a,x;c,(1+x*c)/a],hd⟩:=fun _ _ _ _ ha _=>rU ha;have b0:∀(a c:K) (hne:(a,c)≠(0,0)) (x:K) (ha:¬a≠0) (hd:(!![0,-1/c;c,x]:qW (O 2) (O 2) K).det=1),invFun (⟨(a,c),hne⟩,x)=⟨!![0,-1/c;c,x],hd⟩:=fun _ _ _ _ ha _=>rV ha
 let e:fI p N ≃ o×K:=
  {toFun:=toFun,invFun:=invFun,
   left_inv:=fun g=>by
    have S:g.1 0 0*g.1 1 1-g.1 0 1*g.1 1 0=1:=by{have:=g.2;rwa[nW] at this};have hne:(g.1 0 0,g.1 1 0)≠(0,0):=(toFun g).1.2;by_cases ha:g.1 0 0≠0;{have ca:toFun g=(⟨(g.1 0 0,g.1 1 0),hne⟩,g.1 0 1):=pI rfl (rW ha);have hd:(!![g.1 0 0,g.1 0 1;g.1 1 0,(1+g.1 0 1*g.1 1 0)/g.1 0 0] :qW (O 2) (O 2) K).det=1:=by{rw[nW];change g.1 0 0*((1+g.1 0 1*g.1 1 0)/g.1 0 0)-g.1 0 1*g.1 1 0=1;rw[mul_div_cancel₀ _ ha,sd]};rw[ca,an _ _ hne _ ha hd];apply U;ext i j;fin_cases i <;> fin_cases j <;> simp;rw[div_eq_iff ha];linear_combination -S}
    {have ha0:g.1 0 0=0:=not_not.mp ha
     have hc:g.1 1 0≠0:=fun c2=>by{rw[ha0,c2,rN,rM,rk] at S;exact zero_ne_one S};have ca:toFun g=(⟨(g.1 0 0,g.1 1 0),hne⟩,g.1 1 1):=pI rfl (rX ha);have hd:(!![0,-1/g.1 1 0;g.1 1 0,g.1 1 1] :qW (O 2) (O 2) K).det=1:=by{rw[nW];change 0*g.1 1 1-(-1/g.1 1 0)*g.1 1 0=1;rw[rN,zero_sub,div_mul_cancel₀ _ hc,sb]};rw[ca,b0 _ _ hne _ ha hd];apply U;ext i j;fin_cases i <;> fin_cases j <;> simp[ha0];rw[div_eq_iff hc];rw[ha0,rN,zero_sub] at S
     linear_combination S},
   right_inv:=fun⟨⟨⟨a,c⟩,hne⟩,x⟩=>by
    by_cases ha:a≠0
    {have hd:(!![a,x;c,(1+x*c)/a]:qW (O 2) (O 2) K).det=1:=by
      rw[nW];change a*((1+x*c)/a)-x*c=1;rw[mul_div_cancel₀ _ ha,sd]
     rw[an a c hne x ha hd]
     refine pI (U (pI rfl rfl)) ?_
     exact rW ha}
    {have ha0:a=0:=not_not.mp ha
     have hc:c≠0:=fun c2=>hne (pI ha0 c2);have hd:(!![0,-1/c;c,x]:qW (O 2) (O 2) K).det=1:=by{rw[nW];change 0*x-(-1/c)*c=1;rw[rN,zero_sub,div_mul_cancel₀ _ hc,sb]};rw[b0 a c hne x ha hd]
     refine pI (U (pI ha0.symm rfl)) ?_
     change(if (0:K)≠0 then -1/c else x)=x
     simp}}
 rw[oo e,pb,om,om,b1]
 have c1:nk o=(p^da p N)^2-1:=by
  have cb:nk o+1=nk (K×K):=by{have h1:=Fintype.card_subtype_compl (fun v:K×K=>v=(0,0));have h2:nk {v:K×K // v=(0,0)}=1:=Fintype.card_unique;have cc:1<=nk (K×K):=by{rw[nt,b1];have h3:=oB (da p N) p (Fact.out:p.Prime).pos;nlinarith};rw[h1,h2];omega}
  rw[nt,b1,<-sq] at cb;omega
 rw[c1,<-se,rz (da p N) 2,rz]
lemma kk(p N:T)[sv p](hN:1<=N):∀i,1<=i->i<=N->qC (F (fI p N) (L (fI p N) (W p)) i):=by
 classical
 let K:=dm p N;let S:=fI p N;have _:qK K:=nl K;have cx:ol K=p^da p N:=nD p (da p N) (by have:=dQ p N;omega);let o:B K →* S:={toFun:=fun x=>ff x.toAdd,map_one':=jM,map_mul':=fun x y=>jd x.toAdd y.toAdd};have b0:nv o:=fun x y hn=>by{have hl:(o x).1 0 1=(o y).1 0 1:=qZ (fun g:S=>g.1 0 1) hn;change x.toAdd=y.toAdd at hl;exact su hl};let U0:qH S:=o.range;let eU:B K ≃* U0:=MulEquiv.ofBijective o.rangeRestrict ⟨fun x y h=>b0 (qZ qa h),o.rangeRestrict_surjective⟩;have cr:ol U0=p^da p N:=by{rw[<-oo eU.toEquiv,oo ok,cx]};have cv:U0.index=p^(2*da p N)-1:=by{have cy:=U0.index_mul_card;rw[kd p N,cr,rz (p^da p N)] at cy;exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out:p.Prime).pos _) cy};have hh:ou U0.index p:=by{rw[cv];have h1:1<=p^(2*da p N):=oB _ _ (Fact.out:p.Prime).pos;have hf:oD (p^(2*da p N)-1) p ∣ 1:=by{have hs:oD (p^(2*da p N)-1) p ∣ p^(2*da p N)-1:=oQ _ _;have hr:oD (p^(2*da p N)-1) p ∣ p^(2*da p N):=(oP _ _).trans (sr p (by have:=dQ p N;omega));have hd:=oW hr hs;rwa[oS h1] at hd};exact oV hf};intro i k2 k1;refine⟨fun u v=>?_⟩;rw[<-rJ];set z:=u-v;have ca:nv (b5 U0.subtype (sy S p) i):=by{apply a2 U0 (sy S p) i;intro x hx;have hne:(U0.index:W p)≠0:=by{intro h0;have hg:p ∣ U0.index:=(qn U0.index p).mp h0;exact(Fact.out:p.Prime).not_dvd_one (hh.gcd_eq_one ▸ p4 hg (s5 p))};have hp:(U0.index:W p)•x=0:=by{rwa[ox]};have e0:=qZ ((U0.index:W p)⁻¹•·) hp;rw[s7,inv_mul_cancel₀ hne,rq,ro] at e0;exact e0};let zK:F (B K) (L (B K) (W p)) i:=b5 o (sy S p) i z;let b1:Kˣ->(K →+ K):=fun t=>{toFun:=fun x=>(t:K)^2*x,map_zero':=rM _,map_add':=fun x y=>sl _ x y}
 have cb:∀t:Kˣ,b5 (lj (b1 t)) (L (B K) (W p)) i zK=zK:=by
  intro t;have f0:b5 (fF (gg t)) (sy S p) i z=z:=by{exact lF (aV (gg t) i (sy S p)) z};have c0:(fF (gg t)).comp o =o.comp (lj (b1 t)):=by{apply oh;intro x;exact hY t x.toAdd}
  calc b5 (lj (b1 t))
          (L (B K) (W p)) i zK
      = b5 (o.comp (lj (b1 t)))
          (sy S p) i z:=by
        dsimp only[zK];obtain⟨cz,cc⟩:=aN z;rw[<-cc];rfl
    _=b5 ((fF (gg t)).comp o) (sy S p) i z:=by
        rw[c0]
    _=b5 o (sy S p) i
          (b5 (fF (gg t)) (sy S p) i z):=by
        obtain⟨cz,cc⟩:=aN z;rw[<-cc];rfl
    _=zK:=by rw[f0]
 have e2:∀x:K,p•x=0:=fun x=>by{rw[<-ox K,CharP.cast_eq_zero K p,rn]};let c2:=lq (r6 p:K →+ K)
 have c1:c2=⊥:=by
  ext x;simp only[c2,lr,nsmulAddMonoidHom_apply,lB]
  exact⟨fun⟨y,hy⟩=>by rw[e2] at hy;exact hy.symm,fun hx=>⟨0,by simp[hx]⟩⟩
 let e₁:(K⧸c2) ≃+ (Unit->K):={toFun:=pT c2 ({toFun:=fun x _=>x,map_zero':=rfl,map_add':=fun _ _=>rfl}:K →+ (Unit->K)) (fun x hx=>by{rw[c1] at hx;subst hx;rfl}),invFun:=fun f=>pS (f ()),left_inv:=fun q=>pU q (fun x=>rfl),right_inv:=fun f=>funext fun u=>by{cases u;rfl},map_add':=fun fg f2=>r7 _ fg f2};let e₂:(ll (r6 p:K →+ K)) ≃+ (Unit->K):={toFun:=fun x _=>x.1,invFun:=fun f=>⟨f (),e2 (f ())⟩,left_inv:=fun _=>U rfl,right_inv:=fun f=>funext fun u=>by{cases u;rfl},map_add':=fun _ _=>rfl}
 have h3:zK=0:=fv (V:=K) (p:=p) (f:=da p N) (dQ p N) (c:=2) (by decide) (fun x=>⟨1,by simp[e2 x]⟩) b1
  e₁ (fun t v _=>by{change(t:K)^2*v=(t:K)^(2:I)*v;norm_cast})
  e₂ (fun t v _=>by{change(t:K)^2*v.1=(t:K)^(2:I)*v.1;norm_cast})
  (by omega) (by have:=fc p N hN;change 2*i < _;omega)
  zK cb
 have e1:b5 U0.subtype (sy S p) i z=0:=by{have c0:b5 eU.toMonoidHom (sy U0 p) i (b5 U0.subtype (sy S p) i z)=zK:=by{dsimp only[zK];obtain⟨cz,cc⟩:=aN z;rw[<-cc];rfl};have f1:b5 eU.symm.toMonoidHom (L (B K) (W p)) i zK =b5 U0.subtype (sy S p) i z:=by{rw[<-c0];obtain⟨cw,ht⟩:=aN (b5 U0.subtype (sy S p) i z);rw[<-ht];apply qZ bw;apply U;funext g;let cf:(O i->U0)->W p:=cw.1;exact qZ cf (funext fun j=>eU.apply_symm_apply (g j))};rw[<-f1,h3,r8]};exact ca (e1.trans (r8 _).symm)
instance l2(p N:T)[sv p]:qK (fI p N):=nl _
def k6(p N:T)[sv p]:(fI p N->(dm p N)ˣ) →* (dm p N)ˣ where
 toFun v:=∏s:fI p N,v s
 map_one':=by simp
 map_mul' _ _:=mO
def du(p N:T)[sv p]:Type:=
 {v:fI p N->(dm p N)ˣ // ∏s:fI p N,v s=1}
def du.mk{p N:T}[sv p](v:fI p N->(dm p N)ˣ)(h:∏s:fI p N,v s=1):du p N:=⟨v,h⟩
def du.val{p N:T}[sv p](d:du p N):fI p N->(dm p N)ˣ:=qa d
@[simp] lemma du.val_mk {p N:T} [sv p] (v:fI p N->(dm p N)ˣ)
 (h:∏s:fI p N,v s=1):(du.mk v h).val=v:=rfl
lemma du.prod_eq_one{p N:T}[sv p](d:du p N):∏s:fI p N,d.val s=1:=Subtype.property d
lemma du.ext{p N:T}[sv p]{x y:du p N}(h:x.val=y.val):x=y:=U h
instance kz(p N:T)[sv p]:CommGroup (du p N) where
 mul x y:=du.mk (x.val*y.val) (by simp[mO,x.prod_eq_one,y.prod_eq_one])
 one:=du.mk 1 (by simp)
 inv x:=du.mk x.val⁻¹ (by simp[mT,x.prod_eq_one])
 mul_assoc _ _ _:=du.ext (ry _ _ _)
 one_mul _:=du.ext (rL _)
 mul_one _:=du.ext (rK _)
 inv_mul_cancel _:=du.ext (s3 _)
 mul_comm _ _:=du.ext (rz _ _)
instance kK(p N:T)[sv p]:qL (du p N):=by{have _:qL (fI p N->(dm p N)ˣ):=r4;exact mj du.val (fun _ _ h=>du.ext h)}
def fq{p N:T}[sv p](s:fI p N)(d:du p N):du p N:=du.mk (fun x=>d.val (s⁻¹*x)) (by{change ∏x:fI p N,d.val ((lO s⁻¹) x)=1;rw[Equiv.prod_comp (lO s⁻¹) (fun x=>d.val x)];exact d.prod_eq_one})
lemma jJ{p N:T}[sv p](d:du p N):fq 1 d=d:=by{apply du.ext;funext x;simp[fq]}
lemma kQ{p N:T}[sv p](s₁ s₂:fI p N)(d:du p N):fq (s₁*s₂) d=fq s₁ (fq s₂ d):=by{apply du.ext;funext x;simp[fq,ry]}
lemma jQ{p N:T}[sv p](s:fI p N)(d₁ d₂:du p N):fq s (d₁*d₂)=fq s d₁*fq s d₂:=by{apply du.ext;funext x;rfl}
lemma gi{p N:T}[sv p](s:fI p N):fq s (1:du p N)=1:=by{apply du.ext;funext x;rfl}
def dc(p N:T)[sv p]:Type:=du p N×fI p N
def dc.mk{p N:T}[sv p](d:du p N)(s:fI p N):dc p N:=(d,s)
def dc.d{p N:T}[sv p](x:dc p N):du p N:=pJ x
def dc.s{p N:T}[sv p](x:dc p N):fI p N:=pL x
@[simp] lemma dc.d_mk {p N:T} [sv p] (d:du p N) (s:fI p N) :(dc.mk d s).d=d:=rfl
@[simp] lemma dc.s_mk {p N:T} [sv p] (d:du p N) (s:fI p N) :(dc.mk d s).s=s:=rfl
lemma dc.ext_iff{p N:T}[sv p]{x y:dc p N}:x=y↔x.d=y.d/\x.s=y.s:=pM
instance kU(p N:T)[sv p]:J (dc p N) where
 mul x y:=dc.mk (x.d*fq x.s y.d) (x.s*y.s)
 one:=dc.mk 1 1
 inv x:=dc.mk (fq x.s⁻¹ x.d⁻¹) x.s⁻¹
 mul_assoc x y z:=by{rw[dc.ext_iff];refine⟨?_,ry x.s y.s z.s⟩;change(x.d*fq x.s y.d)*fq (x.s*y.s) z.d=x.d*fq x.s (y.d*fq y.s z.d);rw[jQ,kQ,ry]}
 one_mul x:=by{rw[dc.ext_iff];refine⟨?_,rL x.s⟩;change 1*fq 1 x.d=x.d;rw[jJ,rL]}
 mul_one x:=by{rw[dc.ext_iff];refine⟨?_,rK x.s⟩;change x.d*fq x.s 1=x.d;rw[gi,rK]}
 inv_mul_cancel x:=by{rw[dc.ext_iff];refine⟨?_,s3 x.s⟩;change fq x.s⁻¹ x.d⁻¹*fq x.s⁻¹ x.d=1;rw[<-jQ,s3,gi]}
@[simp] lemma dc.d_mul {p N:T} [sv p] (x y:dc p N) :(x*y).d=x.d*fq x.s y.d:=rfl
@[simp] lemma dc.s_mul {p N:T} [sv p] (x y:dc p N) :(x*y).s=x.s*y.s:=rfl
@[simp] lemma dc.d_one {p N:T} [sv p] :(1:dc p N).d=1:=rfl
@[simp] lemma dc.s_one {p N:T} [sv p] :(1:dc p N).s=1:=rfl
@[simp] lemma dc.d_inv {p N:T} [sv p] (x:dc p N) :x⁻¹.d=fq x.s⁻¹ x.d⁻¹:=rfl
@[simp] lemma dc.s_inv {p N:T} [sv p] (x:dc p N) :x⁻¹.s=x.s⁻¹:=rfl
instance kL(p N:T)[sv p]:qL (dc p N):=by
 have _:qL (du p N):=r4;have _:qL (fI p N):=r4
 exact mi (du p N×fI p N)
  {toFun:=fun⟨d,s⟩=>dc.mk d s,invFun:=fun x=>(x.d,x.s),left_inv:=fun⟨_,_⟩=>rfl,right_inv:=fun⟨_,_⟩=>rfl}
lemma jy(p N:T)[sv p]:Nontrivial (dc p N):=by{obtain⟨s₁,s₂,hne⟩:=kc p N;exact⟨⟨dc.mk 1 s₁,dc.mk 1 s₂,fun h=>hne (qZ dc.s h)⟩⟩}
def bl(p N:T)[sv p]:du p N →* dc p N where
 toFun d:=dc.mk d 1
 map_one':=rfl
 map_mul' d₁ d₂:=by rw[dc.ext_iff];exact⟨by simp[jJ],by simp⟩
def bi(p N:T)[sv p]:fI p N →* dc p N where
 toFun s:=dc.mk 1 s
 map_one':=rfl
 map_mul' s₁ s₂:=by rw[dc.ext_iff];exact⟨by simp[gi],by simp⟩
def bb(p N:T)[sv p]:dc p N →* fI p N where
 toFun x:=x.s
 map_one':=rfl
 map_mul' _ _:=rfl
def dc.cC(p N:T)[sv p]:de (du p N) (dc p N) (fI p N) where
 ι:=bl p N
 ρ:=bb p N
 ι_inj d₁ d₂ h:=qZ dc.d h
 ρ_surj s:=⟨dc.mk 1 s,rfl⟩
 exact x:=by
  constructor
  {intro o;exact⟨x.d,by rw[dc.ext_iff];exact⟨rfl,o.symm⟩⟩}
  {rintro⟨d,rfl⟩;rfl}
lemma kf(p N:T)[sv p](hN:1<=N):f7 (dc p N):=by
 classical
 let K:=dm p N;let S:=fI p N;intro A _ φ;have cy:∀s:S,φ (dc.mk 1 s)=1:=fun s=>jS p N hN A (φ.comp (bi p N)) s
 have cr:∀(g:S) (d:du p N),φ (dc.mk (fq g d) 1)=φ (dc.mk d 1):=by
  intro g d
  have heq:dc.mk (fq g d) 1=dc.mk 1 g*dc.mk d 1*(dc.mk 1 g)⁻¹:=by
   have h1:(dc.mk 1 g)⁻¹=dc.mk 1 g⁻¹:=by
    rw[dc.ext_iff];exact⟨by simp[gi],by simp⟩
   rw[h1,dc.ext_iff]
   exact⟨by simp[gi],by simp⟩
  rw[heq,r9,r9,map_inv,cy g,rL,rB,rK]
 let o:S->Kˣ->(S->Kˣ):=fun s t x=>if x=s then t else 1
 let an:S->Kˣ->du p N:=fun g t=>
  du.mk (fun x=>o g t x*(o 1 t x)⁻¹) (by
   rw[mO,mT]
   have ca:∀s:S,∏x:S,o s t x=t:=fun s=>by{rw[mU s];{simp[o]};{intro x _ hne;simp[o,hne]};{intro h;exact rZ (mq _) h}}
   rw[ca g,ca 1,s2])
 have b1:∀(g h:S) (t:Kˣ),an (g*h) t=an g t*fq g (an h t):=by
  intro g h t;apply du.ext;funext x;change o (g*h) t x*(o 1 t x)⁻¹ =(o g t x*(o 1 t x)⁻¹)*(o h t (g⁻¹*x)*(o 1 t (g⁻¹*x))⁻¹)
  have h1:o h t (g⁻¹*x)=o (g*h) t x:=by
   simp only[o]
   have c0:g⁻¹*x=h↔x=g*h:=by{constructor;{intro hx;rw[<-hx,s4]};{intro hx;rw[hx,inv_mul_cancel_left]}}
   by_cases b0:x=g*h;{rw[rW (c0.mpr b0),rW b0]};{rw[rX (mt c0.mp b0),rX b0]}
  have h2:o 1 t (g⁻¹*x)=o g t x:=by
   simp only[o]
   have c0:g⁻¹*x=1↔x=g:=by{constructor;{intro hx;rw[<-rK g,<-hx,s4]};{intro hx;rw[hx,s3]}}
   by_cases b0:x=g;{rw[rW (c0.mpr b0),rW b0]};{rw[rX (mt c0.mp b0),rX b0]}
  rw[h1,h2]
  calc o (g*h) t x*(o 1 t x)⁻¹
      = o (g*h) t x*(o 1 t x)⁻¹*(o g t x*(o g t x)⁻¹):=by
        rw[s2,rK]
    _=(o g t x*(o 1 t x)⁻¹)*(o (g*h) t x*(o g t x)⁻¹):=by ac_rfl
 have c1:∀(g:S) (t:Kˣ),φ (dc.mk (an g t) 1)=1:=by
  intro g t
  let ψ:S →* A:=
   {toFun:=fun s=>φ (dc.mk (an s t) 1),map_one':=by{have h1:an 1 t=1:=by{apply du.ext;funext x;change o 1 t x*(o 1 t x)⁻¹=1;exact s2 _};rw[h1];exact ra φ},
    map_mul':=fun s₁ s₂=>by
     rw[b1 s₁ s₂ t]
     have hm:dc.mk (an s₁ t*fq s₁ (an s₂ t)) 1 =dc.mk (an s₁ t) 1*dc.mk (fq s₁ (an s₂ t)) 1:=by
      rw[dc.ext_iff];exact⟨by simp[jJ],by simp⟩
     rw[hm,r9,cr s₁ (an s₂ t)]}
  exact jS p N hN A ψ g
 have cz:∀d:du p N,φ (dc.mk d 1)=1:=by
  intro d
  have cb:d=∏g:S,an g (d.val g):=by
   apply du.ext;funext x
   have cv:(∏g:S,an g (d.val g)).val x=∏g:S,(an g (d.val g)).val x:=by
    have cx:∀(s:qM S) (f:S->du p N),(∏g∈s,f g).val x=∏g∈s,(f g).val x:=by{intro s f;induction s using mw with|empty=>rfl|insert a s ha ih=>{rw[mP ha,mP ha];exact qZ ((f a).val x * ·) ih}}
    exact cx mA _
   rw[cv];simp only[an,du.val_mk,mO,mT]
   have cf:∏g:S,o g (d.val g) x=d.val x:=by{rw[mU x];{simp[o]};{intro g _ hne;simp[o,Ne.symm hne]};{intro h;exact rZ (mq _) h}}
   have c2:∏g:S,o 1 (d.val g) x=1:=by
    by_cases cu:x=1;{subst cu;simp only[o,↓reduceIte];exact d.prod_eq_one}
    {refine mL fun g _=>?_
     simp[o,cu]}
   rw[cf,c2,rB,rK]
  rw[cb];have cw:(φ.comp (bl p N)) (∏g:S,an g (d.val g)) =∏g:S,(φ.comp (bl p N)) (an g (d.val g)):=map_prod (φ.comp (bl p N)) _ _;change(φ.comp (bl p N)) (∏g:S,an g (d.val g))=1;rw[cw];exact mL fun g _=>c1 g (d.val g)
 intro x
 have cc:x=dc.mk x.d 1*dc.mk 1 x.s:=by
  rw[dc.ext_iff];exact⟨by simp[gi],by simp⟩
 rw[cc,r9,cz x.d,cy x.s,rL]
def ji(p N:T)[sv p]:(dm p N)ˣ →* du p N where
 toFun t:=du.mk (fun _=>t) (by
  classical
  have _:qK (dm p N):=nl _;rw[Finset.prod_const,mI,<-om,kd p N];have o:nk (dm p N)ˣ=p^da p N-1:=by{rw[nm,<-om,nD p (da p N) (by have:=dQ p N;omega)]}
  have an:(p^da p N-1) ∣ (p^da p N*(p^(2*da p N)-1)):=by
   have b0:p^(2*da p N)-1=(p^da p N-1)*(p^da p N+1):=by
    have h1:1<=p^da p N:=oB _ _ (Fact.out:p.Prime).pos;have h2:p^(2*da p N)=p^da p N*p^da p N:=by{rw[two_mul,rH]};have S:1<=p^da p N*p^da p N:=p9 h1 h1;rw[h2]
    zify [h1,S]
    ring
   rw[b0];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain⟨k,hk⟩:=an
  rw[hk,se,<-o,pow_card_eq_one,one_pow])
 map_one':=by{apply du.ext;rfl}
 map_mul' _ _:=by{apply du.ext;rfl}
def dK(p N:T)[sv p]:(dm p N)ˣ →* dc p N:=(bl p N).comp (ji p N)
lemma jF(p N:T)[sv p]:nv (dK p N):=by{intro t₁ t₂ h;have o:(ji p N t₁).val 1=(ji p N t₂).val 1:=qZ (fun x:dc p N=>x.d.val 1) h;exact o}
lemma k9(p N:T)[sv p](t:(dm p N)ˣ)(x:dc p N):dK p N t*x=x*dK p N t:=by
 rw[dc.ext_iff]
 refine⟨?_,by simp[dK,bl]⟩
 apply du.ext;funext s;change t*x.d.val (1⁻¹*s)=_;rw[rB,rL];exact rz t (x.d.val s)
lemma iG(p N:T)[sv p]:ol (du p N) ∣ (p^da p N-1)^ol (fI p N):=by
 classical
 have _:qK (dm p N):=nl _;let S:du p N ≃ (k6 p N).ker:={toFun:=fun d=>⟨d.val,d.prod_eq_one⟩,invFun:=fun d=>du.mk d.1 d.2,left_inv:=fun _=>du.ext rfl,right_inv:=fun _=>U rfl};have o:ol (du p N) ∣ ol (fI p N->(dm p N)ˣ):=by{rw[oo S];exact Subgroup.card_subgroup_dvd_card (k6 p N).ker};have an:ol (fI p N->(dm p N)ˣ)=(p^da p N-1)^ol (fI p N):=by{rw[om,no,nm,<-om (α:=dm p N),nD p (da p N) (by have:=dQ p N;omega),<-om]};rwa[an] at o
lemma j5(p N:T)[sv p]:ou (ol (du p N)) p:=by{have h1:ou (p^da p N-1) p:=by{have hge:1<=p^da p N:=oB _ _ (Fact.out:p.Prime).pos;have b1:1<=da p N:=dQ p N;have b0:da p N≠0:=by{omega};have an:oD (p^da p N-1) p ∣ 1:=by{have c1:=oQ (p^da p N-1) p;have c0:=(oP (p^da p N-1) p).trans (sr p b0);have o:=oW c0 c1;rwa[oS hge] at o};exact oV an};have S:ou ((p^da p N-1)^ol (fI p N)) p:=h1.pow_left _;exact S.coprime_dvd_left (iG p N)}
lemma ip(p N:T)[sv p](hN:1<=N):∀i,1<=i->i<=N->qC (F (dc p N) (L (dc p N) (W p)) i):=by
 intro i cc cb;have c2:=j5 p N;have hne:((ol (du p N):T):W p)≠0:=by{intro h0;have c1:p ∣ ol (du p N):=(qn _ p).mp h0;exact(Fact.out:p.Prime).not_dvd_one (c2.gcd_eq_one ▸ p4 c1 (s5 p))}
 have b1:=(dc.cC p N).bM (L (dc p N) (W p)) (fun v hv=>by{have c0:(ol (du p N):W p)*v=0:=by{simpa[sg] using hv};exact(mul_eq_zero.mp c0).resolve_left hne})
  (fun v=>⟨(ol (du p N):W p)⁻¹*v,by
   rw[sg,<-ry,mul_inv_cancel₀ hne,rL]⟩) i
 let b0:d6 ((dc.cC p N).bD (L (dc p N) (W p))) (L (fI p N) (W p)):={a:={toFun:=fun v=>v.1,map_zero':=rfl,map_add':=fun _ _=>rfl},ms:=fun _ _=>rfl}
 let o:d6 (L (fI p N) (W p)) ((dc.cC p N).bD (L (dc p N) (W p))):=
  {a:=
    {toFun:=fun v=>⟨v,fun _=>rfl⟩,map_zero':=U rfl,map_add':=fun _ _=>U rfl},
   ms:=fun _ _=>U rfl}
 have S:qC (F (fI p N) ((dc.cC p N).bD (L (dc p N) (W p))) i):=by{refine⟨fun u v=>?_⟩;have heq:b7 b0 i u=b7 b0 i v:=@q8 _ (kk p N hN i cc cb) _ _;have an:∀w:F (fI p N) ((dc.cC p N).bD (L (dc p N) (W p))) i,b7 o i (b7 b0 i w)=w:=by{intro w;obtain⟨cw,rfl⟩:=aN w;rfl};rw[<-an u,<-an v,heq]};exact⟨fun u v=>by{obtain⟨u',ca⟩:=b1.2 u;obtain⟨v',c0⟩:=b1.2 v;rw[<-ca,<-c0,@q8 _ S u' v']}⟩
abbrev dU(p N:T)[sv p]:Type:=O N->dc p N
lemma jl(p N:T)[sv p](hN:1<=N):Nontrivial (dU p N):=by
 obtain⟨S,o,hne⟩:=jy p N
 exact⟨⟨fun _=>S,fun _=>o,fun h=>hne (r0 h ⟨0,by omega⟩)⟩⟩
lemma k4(p N:T)[sv p](o:1<=N):f7 (dU p N):=aO (fun _=>kf p N o)
lemma jx(p N:T)[sv p](o:1<=N):∀i,1<=i->i<=N->qC (F (dU p N) (L (dU p N) (W p)) i):=am (ip p N o) N
lemma j6(p N:T)[sv p](hN:1<=N)(hp:2*N+1 < p):∀q:T,q.Prime->q ∣ ol (dU p N)->q<=p:=by
 classical
 have _:qK (dc p N):=nl _;intro q hq b1;have cb:da p N=1:=rW hp;have o:ol (dU p N)=(ol (dc p N))^N:=by{rw[om,no,nn,om]};rw[o] at b1;have c1:q ∣ ol (dc p N):=hq.dvd_of_dvd_pow b1
 have b0:ol (dc p N)=ol (du p N)*ol (fI p N):=by{let eB:dc p N ≃ du p N×fI p N:={toFun:=fun x=>(x.d,x.s),invFun:=fun⟨d,s⟩=>dc.mk d s,left_inv:=fun⟨_,_⟩=>rfl,right_inv:=fun⟨_,_⟩=>rfl};rw[oo eB,pb]}
 rw[b0] at c1;rcases hq.dvd_mul.mp c1 with cu | hqS;{have S:q ∣ (p^da p N-1)^ol (fI p N):=cu.trans (iG p N);have an:q ∣ p-1:=by{have:=hq.dvd_of_dvd_pow S;rwa[cb,rE] at this};have cx:q<=p-1:=oF (by omega) an;omega}
 {rw[kd p N,cb,rE,rK] at hqS
  rcases hq.dvd_mul.mp hqS with cf | hqsq;{exact oF (by omega) cf}
  {have ca:p^2-1=(p-1)*(p+1):=by
    zify [show 1<=p by omega,show 1<=p^2 by nlinarith]
    ring
   rw[ca] at hqsq;rcases hq.dvd_mul.mp hqsq with cr | hqp1
   {have:=oF (by omega) cr;omega}
   {
    have cc:p%2=1:=by{have c2:p≠2:=by{omega};rcases (Fact.out:p.Prime).eq_two_or_odd with h2 | hodd;{exact rZ h2 c2};{exact hodd}}
    have c0:p+1=2*((p+1)/2):=by{omega};rw[c0] at hqp1;rcases hq.dvd_mul.mp hqp1 with cv | hqhalf
    {have:=oF (by omega) cv;omega}
    {have:=oF (by omega) hqhalf;omega}}}}
def ew(p N:T)[sv p]:o8 (O (da p N)) (W p) (dm p N):=by
 classical
 have _:qK (dm p N):=nl _;have S:o7 (W p) (dm p N)=da p N:=by{have o:nk (dm p N)=p^da p N:=by{rw[<-om];exact nD p (da p N) (by have:=dQ p N;omega)};have h1:=oa (K:=W p) (V:=dm p N);rw[qq,o] at h1;exact p7 (Fact.out:p.Prime).one_lt h1.symm};exact(o9 (W p) (dm p N)).reindex (finCongr S)
def fi(p N:T)[sv p](x:dm p N):qW (O (da p N)) (O (da p N)) (W p):=nZ fun i j=>(ew p N).repr (x*ew p N j) i
lemma kh(p N:T)[sv p](x u:dm p N)(i:O (da p N)):(fi p N x).mulVec ((ew p N).repr u) i=(ew p N).repr (x*u) i:=by
 have hu:u=∑j:O (da p N),(ew p N).repr u j•ew p N j:=((ew p N).sum_repr u).symm;conv_rhs=>{rw[hu]};rw[mC,rd,n9];change ∑j:O (da p N),(ew p N).repr (x*ew p N j) i*(ew p N).repr u j=_
 refine mn rfl fun j _=>?_
 rw[mul_smul_comm,rf,nd,px,rT,rz]
lemma jg(p N:T)[sv p]:fi p N 1=1:=by{ext i j;change(ew p N).repr (1*ew p N j) i=_;rw[rL,Module.Basis.repr_self,na,o0];by_cases h:j=i;{subst h;simp};{simp[h,Ne.symm h]}}
lemma k7(p N:T)[sv p](x y:dm p N):fi p N (x*y)=fi p N x*fi p N y:=by{ext i j;change(ew p N).repr ((x*y)*ew p N j) i=_;have h:=kh p N x (y*ew p N j) i;rw[ry];exact h.symm}
lemma jf(p N:T)[sv p](x:dm p N)(k:T):fi p N (x^k)=(fi p N x)^k:=by induction k with|zero=>rw[rD,rD,jg]|succ k o=>rw[rF,rF,k7,o]
def eI(p e:T)(he:1<=e):W (p^e) →+* W p:=qr (sr p (by omega)) (W p)
lemma fm(p e:T)(he:1<=e)(n:T):eI p e he (n:W (p^e))=(n:W p):=by simp[eI]
lemma eh(p e:T)[sv p](he:1<=e)(a:W p):eI p e he (a.val:W (p^e))=a:=by{have _:qS p:=⟨(Fact.out:p.Prime).ne_zero⟩;rw[fm,qm]}
lemma iw{p e:T}[sv p](he:1<=e){u:W (p^e)}(hu:eI p e he u≠0):IsUnit u:=by
 have _:qS (p^e):=⟨sh e (Fact.out:p.Prime).ne_zero⟩
 have o:¬p ∣ u.val:=by
  intro S;apply hu;have h1:(u.val:W p)=0:=(qn u.val p).mpr S
  have h2:eI p e he u=(u.val:W p):=by{conv_lhs=>{rw[<-qm u]};exact fm p e he u.val}
  exact h2.trans h1
 have an:ou u.val (p^e):=((Fact.out:p.Prime).coprime_iff_not_dvd.mpr o).symm.pow_right e;have b0:IsUnit (u.val:W (p^e)):=(ZMod.isUnit_iff_coprime u.val (p^e)).mpr an;rwa[qm] at b0
lemma dN{p e:T}[sv p](he:1<=e){u:W (p^e)}(hu:eI p e he u=0):∃v:W (p^e),u=(p:W (p^e))*v:=by{have _:qS (p^e):=⟨sh e (Fact.out:p.Prime).ne_zero⟩;have o:(u.val:W p)=0:=by{rw[<-fm p e he u.val,qm];exact hu};have S:p ∣ u.val:=(qn u.val p).mp o;obtain⟨k,hk⟩:=S;refine⟨(k:W (p^e)),?_⟩;conv_lhs=>{rw[<-qm u]};rw[hk,oH]}
lemma iv{n p e:T}[sv p]{s:T}(hs:1<=s)(A:qW (O n) (O n) (W (p^e))):∃A':qW (O n) (O n) (W (p^e)), (1+(p^s:W (p^e))•A)^p=1+(p^(s+1):W (p^e))•A':=by
 let R:=W (p^e);have c0:(1+(p^s:R)•A)^p =∑k∈my (p+1),(((p^s:R)•A)^k*(1:qW (O n) (O n) R)^(p-k)) *((p.choose k:T):qW (O n) (O n) R):=by{rw[rA];exact(Commute.one_right ((p^s:R)•A)).add_pow p};rw[c0,Finset.sum_range_succ'];simp only[rD,rL,one_pow,Nat.choose_zero_right];rw[oz]
 have b0:∀j∈my p,∃o:qW (O n) (O n) R,((p^s:R)•A)^(j+1)*((p.choose (j+1):T):qW (O n) (O n) R) =(p^(s+1):R)•o:=by
  intro j _;have S:((p^s:R)•A)^(j+1)=((p^s:R)^(j+1))•(A^(j+1)):=by rw[smul_pow]
  have an:∀(m:T) (M:qW (O n) (O n) R),M*(m:qW (O n) (O n) R)=(m:R)•M:=by{intro m M;induction m with|zero=>rw[p5,rM,p5,rn]|succ m ih=>{rw[oK,oz,sl,rK,ih,oK,oz,sp,rq]}}
  rw[an,S,s7];cases j with|zero=>{refine⟨A^1,?_⟩;congr 1;rw[Nat.choose_one_right,rE,rG]}|succ j'=>{have c1:s+1<=s*(j'+2):=by{nlinarith};refine⟨((p.choose (j'+2):R)*(p^(s*(j'+2)-(s+1)):R))•A^(j'+2),?_⟩;rw[s7];congr 1;rw[<-se,<-ry,rz (p^(s+1):R) (p.choose (j'+2):R),ry,<-rH,pr c1]}
 classical
 refine⟨∑j∈my p,if h:j∈my p then (b0 j h).choose else 0,?_⟩;rw[rA,mD];congr 1
 refine mn rfl fun j hj=>?_
 rw[rU hj,rK];exact(b0 j hj).choose_spec
lemma ib(p N e:T)[sv p](he:1<=e):∃ φ:(dm p N)ˣ →* (qW (O (da p N)) (O (da p N)) (W (p^e)))ˣ, ∀t:(dm p N)ˣ,(eI p e he).mapMatrix (φ t).1=fi p N (t:dm p N):=by
 classical
 let f:=da p N;let K:=dm p N;let R:=W (p^e);have hf:1<=f:=dQ p N;have _:qK K:=nl K;have _:qS (p^e):=⟨sh e (Fact.out:p.Prime).ne_zero⟩;have f0:nk K=p^f:=by{rw[<-om];exact nD p f (by omega)};let m:=p^f-1;have hp:0 < m:=by{have : 1 < p^f:=st (Fact.out:p.Prime).one_lt (by omega);omega};obtain⟨an,cy⟩:=IsCyclic.exists_generator (α:=Kˣ);have cu:orderOf an=m:=by{rw[orderOf_eq_card_of_forall_mem_zpowers cy,om,nm,f0]};let c1:qW (O f) (O f) (W p):=fi p N (an:K);let M:qW (O f) (O f) R:=nZ fun i j=>((c1 i j).val:R);have cf:(eI p e he).mapMatrix M=c1:=by{ext i j;exact eh p e he (c1 i j)};have cr:c1.det≠0:=by{have hh:c1*fi p N ((an⁻¹:Kˣ):K)=1:=by{rw[<-k7,qk,jg]};have cw:=qZ Matrix.det hh;rw[Matrix.det_mul,Matrix.det_one] at cw;exact left_ne_zero_of_mul_eq_one cw};have b0:IsUnit M.det:=by{apply iw he;have cw:eI p e he M.det=((eI p e he).mapMatrix M).det:=RingHom.map_det (eI p e he) M;rw[cw,cf];exact cr};let f2:R:=((b0.unit⁻¹:Rˣ):R);have e2:f2*M.det=1:=by exact Units.inv_mul b0.unit
 let g:(qW (O f) (O f) R)ˣ:=
  {val:=M,inv:=f2•M.adjugate
   val_inv:=by rw[Matrix.mul_smul,Matrix.mul_adjugate,s7,e2,rq]
   inv_val:=by{rw[Matrix.smul_mul,Matrix.adjugate_mul,s7,e2,rq]}}
 have e0:(eI p e he).mapMatrix (g^m).1=1:=by{rw[qg,map_pow,cf,<-jf];have cz:(an:K)^m=1:=by{rw[<-qg,<-cu,pow_orderOf_eq_one,qh]};rw[cz,jg]};have cx:∃hn:qW (O f) (O f) R,(g^m).1=1+(p^1:R)•hn:=by{have c0:∀i j:O f,∃v:R,((g^m).1-1) i j=(p:R)*v:=by{intro i j;apply dN he;have hl:=r0 (r0 e0 i) j;change eI p e he ((g^m).1 i j)=(1:qW (O f) (O f) (W p)) i j at hl;have h1:eI p e he ((1:qW (O f) (O f) R) i j) =(1:qW (O f) (O f) (W p)) i j:=by{simp[o0]};rw[Matrix.sub_apply,rb,hl,h1,rk]};refine⟨nZ fun i j=>(c0 i j).choose,?_⟩;ext i j;have h:(g^m).1 i j-(1:qW (O f) (O f) R) i j=(p:R)*(c0 i j).choose:=(c0 i j).choose_spec;change(g^m).1 i j=(1:qW (O f) (O f) R) i j+(p^1:R)*(c0 i j).choose;rw[rE,<-h,add_sub_cancel]}
 have e1:∀r:T,∃A:qW (O f) (O f) R,((g^m).1)^(p^r)=1+(p^(1+r):R)•A:=by{intro r;induction r with|zero=>simpa using cx|succ r ih=>{obtain⟨A,hA⟩:=ih;obtain⟨A',k2⟩:=iv (s:=1+r) (by omega) A;refine⟨A',?_⟩;rw[rF,se,hA,k2,rx]}}
 let o:(qW (O f) (O f) R)ˣ:=g^(p^(e*f));have ca:o^m=1:=by{apply qj;change((g^(p^(e*f)))^m).1=1;rw[<-se,rz (p^(e*f)) m,se,qg];obtain⟨A,hA⟩:=e1 (e*f);rw[hA];have hw:(p^(1+e*f):R)=0:=by{have hge:e<=1+e*f:=by{nlinarith};have cv:p^e ∣ p^(1+e*f):=pg p hge;have hg:((p^(1+e*f):T):R)=0:=(qn _ _).mpr cv;simpa using hg};rw[hw,rn,rj]}
 have c2:(eI p e he).mapMatrix o.1=c1:=by
  rw[qg,map_pow,cf,<-jf]
  have hm:∀r:T,(an:K)^(p^(r*f))=(an:K):=by{intro r;induction r with|zero=>simp|succ r ih=>{rw[sn,rL,rH,se,ih];have k1:p^f=m+1:=by{have : 1<=p^f:=oB f p (Fact.out:p.Prime).pos;omega};have cz:(an:K)^m=1:=by{rw[<-qg,<-cu,pow_orderOf_eq_one,qh]};rw[k1,rF,cz,rL]}}
  rw[hm e]
 have S:∀t:Kˣ,∃k:T,k < m/\an^k=t:=by
  intro t;obtain⟨z,hz⟩:=cy t;have hd:0<=z%(m:I):=nF z (by omega);let k:=(z%(m:I)).toNat
  have h3:k < m:=by
   have m1:=nG z (by omega:(0:I) < m)
   omega
  refine⟨k,h3,?_⟩;have fg:z=(m:I)*(z/(m:I))+(k:I):=by{have:=nK z (m:I);have hr:(k:I)=z%(m:I):=nE hd;omega};change an^z=t at hz;rw[<-hz,fg,zpow_add,zpow_mul,ss,<-cu,pow_orderOf_eq_one,one_zpow,rL,ss]
 have b1:∀cc cb:T,an^cc=an^cb->o^cc=o^cb:=by{intro cc cb hk;have cv:((orderOf an:T):I) ∣ (cc:I)-(cb:I):=orderOf_dvd_iff_zpow_eq_one.mpr (by rw[zpow_sub,ss,ss,hk,s2]);rw[cu] at cv;obtain⟨q,hq⟩:=cv;have f1:o^(cc:I)*(o^(cb:I))⁻¹=1:=by{rw[<-zpow_sub,hq,zpow_mul,ss,ca,one_zpow]};rw[ss,ss] at f1;exact mul_inv_eq_one.mp f1}
 refine⟨
 {
  toFun:=fun t=>o^(S t).choose,map_one':=by{have h:=(S 1).choose_spec.2;have h0:an^0=1:=rD an;exact(b1 _ 0 (h.trans h0.symm)).trans (rD o)},map_mul':=fun t₁ t₂=>by{have h1:=(S t₁).choose_spec.2;have h2:=(S t₂).choose_spec.2;have lm:=(S (t₁*t₂)).choose_spec.2;rw[<-rH];apply b1;rw[lm,rH,h1,h2]}
 },fun t=>?_⟩
 change(eI p e he).mapMatrix (o^(S t).choose).1=_;rw[qg,map_pow,c2,<-jf];have ht:=(S t).choose_spec.2;rw[<-qg,ht]
def dv(p N e:T)[sv p](he:1<=e):(dm p N)ˣ →* (qW (O (da p N)) (O (da p N)) (W (p^e)))ˣ:=(ib p N e he).choose
lemma gn(p N e:T)[sv p](he:1<=e)(t:(dm p N)ˣ):(eI p e he).mapMatrix (dv p N e he t).1=fi p N (t:dm p N):=(ib p N e he).choose_spec t
lemma jh(p N:T)[sv p]:∃pz:(O (da p N)->W p) ≃+ dm p N,∀(t:(dm p N)ˣ) (v:O (da p N)->W p),pz (fun j=>∑i,fi p N ((t⁻¹:(dm p N)ˣ):dm p N) i j*v i) = (t:dm p N)^(-1:I)*pz v:=by
 classical
 let f:=da p N;let K:=dm p N;have hf:1<=f:=dQ p N;have _:qK K:=nl K;have b1:nk K=p^f:=by{rw[<-om];exact nD p f (by omega)}
 have fg:∀x:K,x^(p^f)=x:=by{intro x;by_cases hx:x=0;{rw[hx,zero_pow (sh f (Fact.out:p.Prime).ne_zero)]};{have hh:nk Kˣ=p^f-1:=by{rw[nm,b1]};have hu:(ql x hx)^(p^f-1)=1:=by{rw[<-hh];exact pow_card_eq_one};have h1:x^(p^f-1)=1:=by{simpa[qg] using qZ Units.val hu};have r3:p^f=(p^f-1)+1:=by{have:=oB f p (Fact.out:p.Prime).pos;omega};rw[r3,rF,h1,rL]}}
 let S:K->K:=fun x=>∑a:O f,x^(p^a.1);have e1:∀x y:K,S (x+y)=S x+S y:=by{intro x y;dsimp only[S];rw[<-mu];exact mn rfl fun a _=>add_pow_char_pow x y p a.1}
 have cf:∀(c:W p) (x:K),S (c•x)=c•S x:=by
  intro c x;dsimp only[S];rw[mD]
  refine mn rfl fun a _=>?_
  rw[lD,lD,s6,<-map_pow];have hw:∀r:T,c^(p^r)=c:=fun r=>by{induction r with|zero=>simp|succ r ih=>rw[rF,se,ih,qx]};rw[hw a.1]
 have an:∀x:K,(S x)^p=S x:=by
  intro x
  have cr:∀(s:qM (O f)) (g:O f->K),(∑a∈s,g a)^p=∑a∈s,(g a)^p:=by{intro s g;induction s using mw with|empty=>simp[zero_pow (Fact.out:p.Prime).ne_zero]|insert a s ha ih=>{rw[mo ha,mo ha,add_pow_char,ih]}}
  dsimp only[S];rw[cr]
  have hs:∀a:O f,(x^(p^a.1))^p=x^(p^((a.1+1)%f)):=by{intro a;rw[<-se,<-rF];by_cases ht:a.1+1 < f;{rw[oy ht]};{have heq:a.1+1=f:=by{have:=a.2;omega};rw[heq,oZ,rD,rE,fg]}}
  simp_rw[hs]
  let e:O f ≃ O f:=
   {toFun:=fun a=>⟨(a.1+1)%f,oN _ (by omega)⟩,invFun:=fun a=>⟨(a.1+f-1)%f,oN _ (by omega)⟩,
    left_inv:=fun a=>by
     apply lU;change((a.1+1)%f+f-1)%f=a.1;by_cases m2:a.1+1 < f
     {rw[oy m2,show a.1+1+f-1=a.1+f by omega,ps,oy a.2]}
     {have heq:a.1+1=f:=by{have:=a.2;omega};rw[heq,oZ,ri,oy (by omega)];omega},
    right_inv:=fun a=>by
     apply lU;change((a.1+f-1)%f+1)%f=a.1;by_cases h0:a.1=0
     {have m1:f-1 < f:=by omega
      rw[h0,ri,oy m1,show f-1+1=f by omega,oZ]}
     {have m0:a.1-1 < f:=by{have:=a.2;omega}
      rw[show a.1+f-1=(a.1-1)+f by omega,ps,oy m0,show a.1-1+1=a.1 by omega,oy a.2]}}
  have hg:∀a:O f,(e a).1=(a.1+1)%f:=fun _=>rfl
  calc ∑a:O f,x^(p^((a.1+1)%f))
      = ∑a:O f,x^(p^(e a).1):=mn rfl fun a _=>by rw[hg a]
    _=∑a:O f,x^(p^a.1):=lN e (fun a:O f=>x^(p^a.1))
 have o:∀y:K,y^p=y->∃c:W p,r5 (W p) K c=y:=by
  let P:Polynomial K:=Polynomial.X^p-Polynomial.X;have h3:1 < p:=(Fact.out:p.Prime).one_lt
  have f0:P.natDegree=p:=by{dsimp only[P];rw[Polynomial.natDegree_sub_eq_left_of_natDegree_lt];{exact Polynomial.natDegree_X_pow p};{rw[Polynomial.natDegree_X,Polynomial.natDegree_X_pow];exact h3}}
  have hm:P≠0:=by{intro h0;have:=qZ Polynomial.natDegree h0;rw[f0,Polynomial.natDegree_zero] at this;omega};let b0:qM K:=Finset.univ.image (r5 (W p) K);have c0:b0.card=p:=by{rw[Finset.card_image_of_injective _ (r5 (W p) K).injective,mI,qq]};have cb:∀c∈b0,c∈P.roots:=by{intro c hc;obtain⟨a,_,rfl⟩:=Finset.mem_image.mp hc;rw[Polynomial.mem_roots hm,Polynomial.IsRoot.def];simp[P,<-map_pow,qx]};intro y hy;by_contra hnot;have f2:y∉b0:=fun lm=>by{obtain⟨a,_,ha⟩:=Finset.mem_image.mp lm;exact hnot ⟨a,ha⟩};have cz:y∈P.roots:=by{rw[Polynomial.mem_roots hm,Polynomial.IsRoot.def];simp[P,hy]}
  have e2:(insert y b0).val ⊆ P.roots:=by{intro z hz;rw[Finset.mem_val,mX] at hz;rcases hz with rfl | hz;{exact cz};{exact cb z hz}}
  have hd:(insert y b0).val.Nodup:=(insert y b0).nodup;have p1:(insert y b0).val<=P.roots:=(Multiset.le_iff_subset hd).mpr e2;have cu:(insert y b0).card<=P.roots.card:=Multiset.card_le_card p1;have ca:P.roots.card<=P.natDegree:=Polynomial.card_roots' P;rw[Finset.card_insert_of_notMem f2,c0] at cu;rw[f0] at ca;omega
 let cc:K →ₗ[W p] W p:={toFun:=fun x=>(o (S x) (an x)).choose,map_add':=fun x y=>(r5 (W p) K).injective (by{rw[r7,(o (S (x+y)) (an (x+y))).choose_spec,(o (S x) (an x)).choose_spec,(o (S y) (an y)).choose_spec,e1]}),map_smul':=fun c x=>(r5 (W p) K).injective (by{change r5 (W p) K ((o (S (c•x)) (an (c•x))).choose) =r5 (W p) K (c*(o (S x) (an x)).choose);rw[r9,(o (S (c•x)) (an (c•x))).choose_spec,(o (S x) (an x)).choose_spec,cf,lD]})};have c2:∀x:K,r5 (W p) K (cc x)=S x:=fun x=>(o (S x) (an x)).choose_spec
 obtain⟨cw,hp⟩:∃cw:K,cc cw≠0:=by
  by_contra hall;push Not at hall;let Q:Polynomial K:=∑a:O f,Polynomial.X^(p^a.1);have hl:∀x:K,Polynomial.eval x Q=0:=by{intro x;simp only[Q,Polynomial.eval_finsetSum,Polynomial.eval_pow,Polynomial.eval_X];have:=c2 x;rw[hall x,r8] at this;exact this.symm}
  have c1:Q.coeff (p^(f-1))=1:=by
   simp only[Q,Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow]
   rw[mr (⟨f-1,by omega⟩:O f)]
   {simp};{intro a _ hne;have e0:p^a.1≠p^(f-1):=fun h=>hne (lU (p7 (Fact.out:p.Prime).one_lt h));exact rX (Ne.symm e0)};{intro h;exact rZ (mq _) h}
  have p2:Q≠0:=fun h0=>by{rw[h0,Polynomial.coeff_zero] at c1;exact zero_ne_one c1};have k3:Q.natDegree<=p^(f-1):=Polynomial.natDegree_sum_le_of_forall_le mA _ fun a _=>by{rw[Polynomial.natDegree_X_pow];exact oC (Fact.out:p.Prime).pos (by have:=a.2;omega)};have e2:(mA:qM K).val<=Q.roots:=by{rw[Multiset.le_iff_subset (mA:qM K).nodup];intro x _;exact(Polynomial.mem_roots p2).mpr (hl x)}
  have p1:p^f<=p^(f-1):=by
   calc p^f=nk K:=b1.symm
     _=(mA:qM K).val.card:=rfl
     _<=Q.roots.card:=Multiset.card_le_card e2
     _<=Q.natDegree:=Polynomial.card_roots' Q
     _<=p^(f-1):=k3
  have m2:p^(f-1) < p^f:=p8 (Fact.out:p.Prime).one_lt (by omega);omega
 let Φ:K →+ (O f->W p):={toFun:=fun y i=>cc (y*ew p N i),map_zero':=by{funext i;simp},map_add':=fun sc s0=>by{funext i;simp[sn,r7]}}
 have cx:nv Φ:=by
  rw[injective_iff_map_eq_zero];intro y hy;by_contra hy0
  have k2:∀x:K,cc (y*x)=0:=by
   intro x;rw[<-(ew p N).sum_repr x,mC,rd]
   refine mz fun i _=>?_
   have r2:cc (y*ew p N i)=0:=r0 hy i;rw[mul_smul_comm,rf,r2,ro]
  exact hp (by simpa[mul_inv_cancel_left₀ hy0] using k2 (y⁻¹*cw))
 have cv:nk K=nk (O f->W p):=by{rw[b1,no,qq,nn]};have cy:nw Φ:=(nr Φ).mpr ⟨cx,cv⟩;let f1:K ≃+ (O f->W p):=ld Φ cy;refine⟨f1.symm,fun t v=>?_⟩;apply f1.injective;rw[lc];set y:=f1.symm v;have hn:v=f1 y:=(lc f1 v).symm;funext j;change ∑i:O f,fi p N ((t⁻¹:Kˣ):K) i j*v i =cc (((t:K)^(-1:I)*y)*ew p N j);rw[hn];have k1:((t⁻¹:Kˣ):K)*ew p N j =∑i:O f,fi p N ((t⁻¹:Kˣ):K) i j•ew p N i:=((ew p N).sum_repr (((t⁻¹:Kˣ):K)*ew p N j)).symm;have hr:(t:K)^(-1:I)=((t⁻¹:Kˣ):K):=by{simp};rw[hr,rz ((t⁻¹:Kˣ):K) y,ry,k1,mC,rd]
 refine mn rfl fun i _=>?_
 rw[mul_smul_comm,rf,rT];rfl
abbrev ea(p N e:T)[sv p]:Type:=fI p N->(O (da p N)->W (p^e))
def fe(p N e:T)[sv p](he:1<=e)(b:dc p N)(w:ea p N e):ea p N e:=fun s=>(dv p N e he (b.d.val s)).1.mulVec (w (b.s⁻¹*s))
lemma ik(p N e:T)[sv p](he:1<=e)(w:ea p N e):fe p N e he 1 w=w:=by{funext s i;change((dv p N e he 1).1.mulVec (w (1⁻¹*s))) i=w s i;rw[ra,qh,Matrix.one_mulVec,rB,rL]}
lemma j1(p N e:T)[sv p](he:1<=e)(o S:dc p N)(w:ea p N e):fe p N e he (o*S) w=fe p N e he o (fe p N e he S w):=by{funext s i;change((dv p N e he (o.d.val s*S.d.val (o.s⁻¹*s))).1.mulVec (w ((o.s*S.s)⁻¹*s))) i =((dv p N e he (o.d.val s)).1.mulVec ((dv p N e he (S.d.val (o.s⁻¹*s))).1.mulVec (w (S.s⁻¹*(o.s⁻¹*s))))) i;rw[r9,qi,Matrix.mulVec_mulVec,mul_inv_rev,ry]}
lemma kn(p N e:T)[sv p](he:1<=e)(b:dc p N)(w₁ w₂:ea p N e):fe p N e he b (w₁+w₂)=fe p N e he b w₁+fe p N e he b w₂:=by{funext s;exact Matrix.mulVec_add _ _ _}
lemma iA(p N e:T)[sv p](he:1<=e)(b:dc p N):fe p N e he b 0=0:=by{funext s;exact Matrix.mulVec_zero _}
lemma kb(p N e:T)[sv p](he:1<=e)(b:dc p N)(r:W (p^e))(w:ea p N e):fe p N e he b (r•w)=r•fe p N e he b w:=by{funext s i;simp only[fe,px,o2,dotProduct,rT,mC];refine mn rfl fun j _=>by{ring}}
def eO(p N e:T)[sv p](lam w:ea p N e):W (p^e):=∑s:fI p N,∑i:O (da p N),lam s i*w s i
lemma h7(p N e:T)[sv p](S o w:ea p N e):eO p N e (S+o) w=eO p N e S w+eO p N e o w:=by simp only[eO,py,sn,mu]
lemma jV(p N e:T)[sv p](l w₁ w₂:ea p N e):eO p N e l (w₁+w₂)=eO p N e l w₁+eO p N e l w₂:=by simp only[eO,py,sl,mu]
lemma g6(p N e:T)[sv p](w:ea p N e):eO p N e 0 w=0:=by simp[eO]
lemma i9(p N e:T)[sv p](l:ea p N e):eO p N e l 0=0:=by simp[eO]
lemma jA(p N e:T)[sv p](l:ea p N e)(r:W (p^e))(w:ea p N e):eO p N e l (r•w)=r*eO p N e l w:=by{simp only[eO,px,rT,mC];refine mn rfl fun s _=>mn rfl fun i _=>by{ring}}
def dT(p N e:T)[sv p](he:1<=e)(b:dc p N)(lam:ea p N e):ea p N e:=fun s j=>∑i:O (da p N),(dv p N e he (b.d.val s)⁻¹).1 i j*lam (b.s⁻¹*s) i
lemma eN(p N e:T)[sv p](he:1<=e)(b:dc p N)(lam w:ea p N e):eO p N e (dT p N e he b lam) w=eO p N e lam (fe p N e he b⁻¹ w):=by
 simp only[eO,dT,fe];have hL:∀s:fI p N,∑j:O (da p N),(∑i:O (da p N),(dv p N e he (b.d.val s)⁻¹).1 i j*lam (b.s⁻¹*s) i)*w s j =∑i:O (da p N),lam (b.s⁻¹*s) i*∑j:O (da p N),(dv p N e he (b.d.val s)⁻¹).1 i j*w s j:=by{intro s;simp_rw[mS,mC];rw[mH];refine mn rfl fun i _=>mn rfl fun j _=>by{ring}};simp_rw[hL];rw[<-lN (lO b.s)]
 refine mn rfl fun o _=>?_
 change ∑i:O (da p N),lam (b.s⁻¹*(b.s*o)) i*∑j:O (da p N),(dv p N e he (b.d.val (b.s*o))⁻¹).1 i j*w (b.s*o) j =∑i:O (da p N),lam o i*((dv p N e he ((b⁻¹).d.val o)).1.mulVec (w ((b⁻¹).s⁻¹*o))) i;simp only[inv_mul_cancel_left]
 refine mn rfl fun i _=>?_
 congr 1;have an:(b⁻¹).d.val o=(b.d.val (b.s*o))⁻¹:=by{change(fq b.s⁻¹ b.d⁻¹).val o=(b.d.val (b.s*o))⁻¹;simp[fq];rfl};have S:(b⁻¹).s⁻¹*o=b.s*o:=by{change(b.s⁻¹)⁻¹*o=b.s*o;rw[rC]};change ∑j:O (da p N),(dv p N e he (b.d.val (b.s*o))⁻¹).1 i j*w (b.s*o) j =∑j:O (da p N),(dv p N e he ((b⁻¹).d.val o)).1 i j*w ((b⁻¹).s⁻¹*o) j;rw[an,S]
lemma j0{p N e:T}[sv p]{S o:ea p N e}(h:∀w:ea p N e,eO p N e S w=eO p N e o w):S=o:=by
 classical
 funext s i;let w0:ea p N e:=fun s' i'=>if s'=s/\i'=i then 1 else 0;have hw:=h w0
 have an:∀l:ea p N e,eO p N e l w0=l s i:=by
  intro l;simp only[eO,w0];rw[mr s];{rw[mr i];{simp};{intro i' _ hne;simp[hne]};{intro hm;exact rZ (mq _) hm}}
  {intro s' _ hne
   refine mz fun i' _=>?_
   simp[hne]}
  {intro hm;exact rZ (mq _) hm}
 rwa[an S,an o] at hw
lemma jv(p N e:T)[sv p](he:1<=e)(lam:ea p N e):dT p N e he 1 lam=lam:=by{apply j0;intro w;rw[eN,rB,ik]}
lemma kr(p N e:T)[sv p](he:1<=e)(S o:dc p N)(lam:ea p N e):dT p N e he (S*o) lam=dT p N e he S (dT p N e he o lam):=by{apply j0;intro w;rw[eN,eN,eN,mul_inv_rev,j1]}
lemma gq(p N e:T)[sv p](he:1<=e)(b:dc p N)(S o:ea p N e):dT p N e he b (S+o)=dT p N e he b S+dT p N e he b o:=by{apply j0;intro w;rw[eN,h7,h7,eN,eN]}
lemma fb(p N e:T)[sv p](he:1<=e)(b:dc p N):dT p N e he b 0=0:=by{apply j0;intro w;rw[eN,g6,g6]}
lemma iN(p N e:T)[sv p](he:1<=e)(b:dc p N)(lam w:ea p N e):eO p N e (dT p N e he b lam) (fe p N e he b w)=eO p N e lam w:=by rw[eN,<-j1,s3,ik]
def db(p N e:T)[sv p](_he:1<=e):Type:=ea p N e×dc p N
def db.mk{p N e:T}[sv p]{he:1<=e}(lam:ea p N e)(b:dc p N):db p N e he:=(lam,b)
def db.lam{p N e:T}[sv p]{he:1<=e}(x:db p N e he):ea p N e:=pJ x
def db.b{p N e:T}[sv p]{he:1<=e}(x:db p N e he):dc p N:=pL x
@[simp] lemma db.lam_mk {p N e:T} [sv p] {he:1<=e}
 (lam:ea p N e) (b:dc p N):(db.mk (he:=he) lam b).lam=lam:=rfl
@[simp] lemma db.b_mk {p N e:T} [sv p] {he:1<=e}
 (lam:ea p N e) (b:dc p N):(db.mk (he:=he) lam b).b=b:=rfl
lemma db.ext_iff{p N e:T}[sv p]{he:1<=e}{x y:db p N e he}:x=y↔x.lam=y.lam/\x.b=y.b:=pM
instance kT(p N e:T)[sv p](he:1<=e):J (db p N e he) where
 mul x y:=db.mk (x.lam+dT p N e he x.b y.lam) (x.b*y.b)
 one:=db.mk 0 1
 inv x:=db.mk (-dT p N e he x.b⁻¹ x.lam) x.b⁻¹
 mul_assoc x y z:=by{rw[db.ext_iff];refine⟨?_,ry x.b y.b z.b⟩;change(x.lam+dT p N e he x.b y.lam)+dT p N e he (x.b*y.b) z.lam =x.lam+dT p N e he x.b (y.lam+dT p N e he y.b z.lam);rw[gq,kr,rx]}
 one_mul x:=by{rw[db.ext_iff];refine⟨?_,rL x.b⟩;change 0+dT p N e he 1 x.lam=x.lam;rw[jv,ri]}
 mul_one x:=by{rw[db.ext_iff];refine⟨?_,rK x.b⟩;change x.lam+dT p N e he x.b 0=x.lam;rw[fb,rj]}
 inv_mul_cancel x:=by{rw[db.ext_iff];refine⟨?_,s3 x.b⟩;exact sf _}
@[simp] lemma db.lam_mul {p N e:T} [sv p] {he:1<=e}
 (x y:db p N e he):(x*y).lam=x.lam+dT p N e he x.b y.lam:=rfl
@[simp] lemma db.b_mul {p N e:T} [sv p] {he:1<=e}
 (x y:db p N e he):(x*y).b=x.b*y.b:=rfl
@[simp] lemma db.lam_one {p N e:T} [sv p] {he:1<=e} :(1:db p N e he).lam=0:=rfl
@[simp] lemma db.b_one {p N e:T} [sv p] {he:1<=e} :(1:db p N e he).b=1:=rfl
@[simp] lemma db.lam_inv {p N e:T} [sv p] {he:1<=e}
 (x:db p N e he):x⁻¹.lam=-dT p N e he x.b⁻¹ x.lam:=rfl
@[simp] lemma db.b_inv {p N e:T} [sv p] {he:1<=e}
 (x:db p N e he):x⁻¹.b=x.b⁻¹:=rfl
instance kJ(p N e:T)[sv p](he:1<=e):qL (db p N e he):=by
 have _:qS (p^e):=⟨sh e (Fact.out:p.Prime).ne_zero⟩;have _:qL (ea p N e):=r4
 exact mi (ea p N e×dc p N)
  {toFun:=fun⟨l,b⟩=>db.mk l b,invFun:=fun x=>(x.lam,x.b),left_inv:=fun⟨_,_⟩=>rfl,right_inv:=fun⟨_,_⟩=>rfl}
def bk(p N e:T)[sv p](he:1<=e):B (ea p N e) →* db p N e he where
 toFun w:=db.mk w.toAdd 1
 map_one':=rfl
 map_mul' w₁ w₂:=by rw[db.ext_iff];exact⟨by simp[jv],by simp⟩
def bc(p N e:T)[sv p](he:1<=e):db p N e he →* dc p N where
 toFun x:=x.b
 map_one':=rfl
 map_mul' _ _:=rfl
def db.cC(p N e:T)[sv p](he:1<=e):de (B (ea p N e)) (db p N e he) (dc p N) where
 ι:=bk p N e he
 ρ:=bc p N e he
 ι_inj w₁ w₂ h:=su (qZ db.lam h)
 ρ_surj b:=⟨db.mk 0 b,rfl⟩
 exact x:=by
  constructor
  {intro hb;exact⟨oj x.lam,by rw[db.ext_iff];exact⟨rfl,hb.symm⟩⟩}
  {rintro⟨w,rfl⟩;rfl}
lemma iK(p N e:T)[sv p](hN:1<=N)(he:1<=e):∀j,1<=j->j<=N->∀z:F (B (ea p N e)) (L (B (ea p N e)) (W p)) j,(∀t:(dm p N)ˣ,b5 (lj
      ({toFun:=dT p N e he (dK p N t),map_zero':=fb p N e he _,map_add':=gq p N e he _}:ea p N e →+ ea p N e))
      (L (B (ea p N e)) (W p)) j z=z)->
    z=0:=by
 classical
 let K:=dm p N;let f:=da p N;let S:=fI p N;let R:=W (p^e);have _:qK S:=nl S;have _:qS (p^e):=⟨sh e (Fact.out:p.Prime).ne_zero⟩;have cc:0 < p:=(Fact.out:p.Prime).pos;have _:qS p:=⟨cc.ne'⟩;obtain⟨o,f2⟩:=jh p N;let c1:Kˣ->(ea p N e →+ ea p N e):=fun t=>{toFun:=dT p N e he (dK p N t),map_zero':=fb p N e he _,map_add':=gq p N e he _};have c0:∀(t:Kˣ) (w:ea p N e) (s:S) (j:O f),dT p N e he (dK p N t) w s j =∑i:O f,(dv p N e he t⁻¹).1 i j*w s i:=by{intro t w s j;change ∑i:O f,(dv p N e he ((ji p N t).val s)⁻¹).1 i j*w (1⁻¹*s) i=_;simp[ji]};let cx:=lq (r6 p:ea p N e →+ ea p N e);let cy:ea p N e →+ (S->K):={toFun:=fun w s=>o (fun i=>eI p e he (w s i)),map_zero':=by{funext s;have h0:(fun _:O f=>eI p e he 0)=0:=funext fun _=>r8 _;change o (fun _=>eI p e he 0)=0;rw[h0,r8]},map_add':=fun w₁ w₂=>by{funext s;change o (fun i=>eI p e he (w₁ s i+w₂ s i)) =o (fun i=>eI p e he (w₁ s i))+o (fun i=>eI p e he (w₂ s i));have e1:(fun i=>eI p e he (w₁ s i+w₂ s i)) =(fun i=>eI p e he (w₁ s i))+(fun i=>eI p e he (w₂ s i)):=by{funext i;exact r7 _ _ _};rw[e1,r7]}}
 have ca:∀w:ea p N e,cy w=0↔w∈cx:=by{intro w;constructor;{intro h0;have an:∀s i,∃v:R,w s i=(p:R)*v:=fun s i=>by{apply dN he;have hs:o (fun j=>eI p e he (w s j))=0:=r0 h0 s;have c2:(fun j=>eI p e he (w s j))=0:=o.injective (hs.trans (r8 o).symm);exact r0 c2 i};refine⟨fun s i=>(an s i).choose,?_⟩;funext s i;change p•(an s i).choose=w s i;rw[sg,<-(an s i).choose_spec]};{rintro⟨v,rfl⟩;funext s;have c2:(fun i=>eI p e he ((p•v) s i))=0:=by{funext i;change eI p e he (p•v s i)=0;rw[sg,r9,fm,qo,rN]};change o (fun i=>eI p e he ((p•v) s i))=0;rw[c2,r8]}}
 have cu:nu cy:=by{intro g;refine⟨fun s i=>((o.symm (g s) i).val:R),?_⟩;funext s;change o (fun i=>eI p e he ((o.symm (g s) i).val:R))=g s;have c2:(fun i=>eI p e he ((o.symm (g s) i).val:R))=o.symm (g s):=by{funext i;exact eh p e he _};rw[c2,lc]};let cr:(ea p N e⧸cx) →+ (S->K):=pT cx cy (fun w hw=>(ca w).mpr hw)
 have cb:nw cr:=by{constructor;{rw[injective_iff_map_eq_zero];intro q hq;induction q using pU with|H w=>{exact(pP w).mpr ((ca w).mp hq)}};{intro g;obtain⟨w,hw⟩:=cu g;exact⟨pS w,hw⟩}}
 let e₁:(ea p N e⧸cx) ≃+ (S->K):=ld cr cb;let Wp:=ll (r6 p:ea p N e →+ ea p N e)
 let b1:(S->K) →+ Wp:=
  {toFun:=fun g=>
    ⟨fun s i=>(p^(e-1):R)*((o.symm (g s) i).val:R),by
     funext s i;change p•((p^(e-1):R)*((o.symm (g s) i).val:R))=0;rw[sg,<-ry,<-rG,oq he];have cz:(p^e:R)=0:=by{rw[<-oE];exact qo (p^e)}
     rw[cz,rN]⟩,
   map_zero':=by{apply U;funext s i;change(p^(e-1):R)*((o.symm 0 i).val:R)=0;rw[r8];simp},map_add':=fun g₁ g₂=>by{apply U;funext s i;change(p^(e-1):R)*((o.symm (g₁ s+g₂ s) i).val:R) =(p^(e-1):R)*((o.symm (g₁ s) i).val:R) +(p^(e-1):R)*((o.symm (g₂ s) i).val:R);rw[r7,<-sl];set a:=o.symm (g₁ s) i;set b:=o.symm (g₂ s) i;have cv:eI p e he (((a+b).val:R)-((a.val:R)+(b.val:R)))=0:=by{rw[rb,r7,eh,eh,eh,rk]};obtain⟨q,hq⟩:=dN he cv;have heq:((a+b).val:R)=((a.val:R)+(b.val:R))+(p:R)*q:=eq_add_of_sub_eq' hq;change(p^(e-1):R)*((a+b).val:R)=_;rw[heq,sl,<-ry,<-rF,oq he];have cz:(p^e:R)=0:=by{rw[<-oE];exact qo (p^e)};rw[cz,rN,rj]}}
 have b0:nw b1:=by
  constructor;{rw[injective_iff_map_eq_zero];intro g hg;funext s;apply o.symm.injective;change o.symm (g s)=o.symm 0;rw[r8];funext i;have hi:(p^(e-1):R)*((o.symm (g s) i).val:R)=0:=r0 (r0 (qZ qa hg) s) i;have cw:(((p^(e-1)*(o.symm (g s) i).val:T)):W (p^e))=0:=by{rw[oH,oE];exact hi};have hn:p^e ∣ p^(e-1)*(o.symm (g s) i).val:=(qn _ _).mp cw;have f1:p ∣ (o.symm (g s) i).val:=by{have h1:p^(e-1)*p ∣ p^(e-1)*(o.symm (g s) i).val:=by{rwa[<-rF,oq he]};exact(oU (pow_pos cc (e-1))).mp h1};have h0:((o.symm (g s) i).val:W p)=0:=(qn _ _).mpr f1;rwa[qm] at h0}
  {intro v
   have an:∀s i,∃a:W p,(p^(e-1):R)*(a.val:R)=v.1 s i:=by{intro s i;have f0:p•v.1 s i=0:=r0 (r0 v.2 s) i;rw[sg] at f0;have cw:((p*(v.1 s i).val:T):W (p^e))=0:=by{rw[oH,qm];exact f0};have hn:p^e ∣ p*(v.1 s i).val:=(qn _ _).mp cw;have hl:p^(e-1) ∣ (v.1 s i).val:=by{have h1:p*p^(e-1) ∣ p*(v.1 s i).val:=by{rwa[<-rG,oq he]};exact(oU cc).mp h1};obtain⟨k,hk⟩:=hl;refine⟨(k:W p),?_⟩;have hm:k < p:=by{have h1:p^(e-1)*k < p^(e-1)*p:=by{rw[<-hk,<-rF,oq he];exact(v.1 s i).val_lt};exact pm h1};rw[qp hm];conv_rhs=>{rw[<-qm (v.1 s i),hk,oH]};push_cast;rfl}
   refine⟨fun s=>o (fun i=>(an s i).choose),?_⟩;apply U;funext s i;change(p^(e-1):R)*((o.symm (o (fun j=>(an s j).choose)) i).val:R)=_;rw[lf]
   exact(an s i).choose_spec}
 let e₂:Wp ≃+ (S->K):=(ld b1 b0).symm
 have hh:∀(t:Kˣ) (w:ea p N e) (s:S),e₁ (pS (c1 t w)) s=(t:K)^(-1:I)*e₁ (pS w) s:=by
  intro t w s;change o (fun j=>eI p e he (dT p N e he (dK p N t) w s j))=_
  have e1:(fun j=>eI p e he (dT p N e he (dK p N t) w s j)) =(fun j=>∑i:O f,fi p N ((t⁻¹:Kˣ):K) i j*eI p e he (w s i)):=by
   funext j;rw[c0,rd]
   refine mn rfl fun i _=>?_
   rw[r9];have e0:=r0 (r0 (gn p N e he t⁻¹) i) j;exact qZ (· * eI p e he (w s i)) e0
  rw[e1];exact f2 t (fun i=>eI p e he (w s i))
 have hf:∀(t:Kˣ) (v:Wp) (s:S),
   e₂ ⟨c1 t v.1,by
    change p•c1 t v.1=0
    rw[<-rg,show p•v.1=0 from v.2,r8]⟩ s =
    (t:K)^(-1:I)*e₂ v s:=by
  intro t v s;have fg:v=b1 (e₂ v):=(lc (ld b1 b0) v).symm
  have e2:(⟨c1 t v.1,by
    change p•c1 t v.1=0
    rw[<-rg,show p•v.1=0 from v.2,r8]⟩:Wp) =
    b1 (fun s'=>(t:K)^(-1:I)*e₂ v s'):=by
   apply U;funext s' j;have ht:∀i,v.1 s' i=(p^(e-1):R)*((o.symm (e₂ v s') i).val:R):=fun i=>r0 (r0 (qZ qa fg) s') i;change dT p N e he (dK p N t) v.1 s' j =(p^(e-1):R)*((o.symm ((t:K)^(-1:I)*e₂ v s') j).val:R);rw[c0];simp_rw[ht];have hd:∑i:O f,(dv p N e he t⁻¹).1 i j *((p^(e-1):R)*((o.symm (e₂ v s') i).val:R)) =(p^(e-1):R)*∑i:O f,(dv p N e he t⁻¹).1 i j*((o.symm (e₂ v s') i).val:R):=by{rw[mC];refine mn rfl fun i _=>by{ring}};rw[hd]
   have cv:eI p e he ((∑i:O f,(dv p N e he t⁻¹).1 i j*((o.symm (e₂ v s') i).val:R)) -((o.symm ((t:K)^(-1:I)*e₂ v s') j).val:R))=0:=by
    rw[rb,rd,eh];have c2:o (fun j'=>∑i:O f,fi p N ((t⁻¹:Kˣ):K) i j'*o.symm (e₂ v s') i) =(t:K)^(-1:I)*e₂ v s':=by{rw[f2,lc]};have f0:=r0 (o.injective (c2.trans (lc o _).symm)) j;rw[<-f0,rJ]
    refine mn rfl fun i _=>?_
    rw[r9,eh];have e0:=r0 (r0 (gn p N e he t⁻¹) i) j;exact qZ (· * o.symm (e₂ v s') i) e0
   obtain⟨q,hq⟩:=dN he cv;have heq:=eq_add_of_sub_eq' hq;rw[heq,sl,<-ry,<-rF,oq he];have cz:(p^e:R)=0:=by{rw[<-oE];exact qo (p^e)};rw[cz,rN,rj]
  rw[e2];have h3:e₂ (b1 (fun s'=>(t:K)^(-1:I)*e₂ v s')) =fun s'=>(t:K)^(-1:I)*e₂ v s':=lf (ld b1 b0) _;exact r0 h3 s
 intro j m0 lm z hz
 have k1:∀w:ea p N e,∃k:T,p^k•w=0:=fun w=>
  ⟨e,by
   funext s i;change p^e•w s i=0
   rw[sg,qo,rN]⟩
 exact fv (V:=ea p N e) (p:=p) (f:=f) (dQ p N) (c:=-1) (by decide) k1 c1 e₁ hh e₂ hf (by omega) (by have hm:=fc p N hN;change 1*j < da p N*(p-1);omega) z hz
lemma jL(p N e:T)[sv p](hN:1<=N)(he:1<=e):∀i,1<=i->i<=N-> qC (F (db p N e he) (L (db p N e he) (W p)) i):=by
 classical
 let K:=dm p N;let o:=db p N e he;let an:=dc p N;let S:=db.cC p N e he;have _:qK K:=nl K;have cf:nk K=p^da p N:=by{rw[<-om];exact nD p (da p N) (by have:=dQ p N;omega)};have h3:ou (ol Kˣ) p:=by{rw[om,nm,cf];have h1:1<=p^da p N:=oB _ _ (Fact.out:p.Prime).pos;have hm:da p N≠0:=by{have:=dQ p N;omega};have hl:oD (p^da p N-1) p ∣ 1:=by{have p1:=oQ (p^da p N-1) p;have m2:=(oP (p^da p N-1) p).trans (sr p hm);have hf:=oW m2 p1;rwa[oS h1] at hf};exact oV hl};let b0:qH an:=(dK p N).range
 have _:b0.Normal:=
  {conj_mem:=fun n hn g=>by
    obtain⟨t,rfl⟩:=hn
    exact⟨t,by rw[<-k9 p N t g,mul_inv_cancel_right]⟩}
 let c1:de Kˣ an (an⧸b0):={ι:=dK p N,ρ:=QuotientGroup.mk' b0,ι_inj:=jF p N,ρ_surj:=QuotientGroup.mk'_surjective b0,exact:=fun b=>by{change QuotientGroup.mk b=1↔∃t:Kˣ,dK p N t=b;rw[QuotientGroup.eq_one_iff];rfl}}
 have cu:∀(j u:T),1<=j->j<=N->qC (F an (S.bz (sy o p) j) u):=by
  intro j u lm k3;let V:ds an:=S.bz (sy o p) j;have hg:∀v:V.c,p•v=0:=fun v=>by{obtain⟨cv,rfl⟩:=aN v;change bw (p•cv)=0;have hr:p•cv=0:=by{apply U;funext g;change p•cv.1 g=0;rw[sg,qo,rN]};rw[hr,r8]};have f0:(os (ol Kˣ) p)*(ol Kˣ:I) +(ov (ol Kˣ) p)*(p:I)=1:=by{have h:=oO (ol Kˣ) p;rw[h3.gcd_eq_one,oz] at h;linarith}
  have b1:(∀v:V.c,ol Kˣ•v=0->v=0)/\ (∀v:V.c,∃w:V.c,ol Kˣ•w=v):=by{constructor;{intro v hv;have h1:(1:I)•v=(os (ol Kˣ) p)•((ol Kˣ:I)•v) +(ov (ol Kˣ) p)•((p:I)•v):=by{rw[s7,s7,<-sp,f0]};rw[rQ,sk,hv,ro,sk,hg v,ro,rj] at h1;exact h1};{intro v;refine⟨(os (ol Kˣ) p)•v,?_⟩;have h1:(1:I)•v=(ol Kˣ:I)•((os (ol Kˣ) p)•v) +(ov (ol Kˣ) p)•((p:I)•v):=by{rw[s7,s7,rz (ol Kˣ:I),<-sp,f0]};rw[rQ,sk,sk,hg v,ro,rj] at h1;exact h1.symm}}
  have e2:=c1.bM V b1.1 b1.2 u
  have c0:qC (c1.bD V).c:=by
   refine⟨fun x y=>U ?_⟩;rw[<-rJ];set z:F (B (ea p N e)) (L (B (ea p N e)) (W p)) j:=x.1-y.1
   have cc:∀t:Kˣ,b5 (lj ({toFun:=dT p N e he (dK p N t),map_zero':=fb p N e he _,map_add':=gq p N e he _}:ea p N e →+ ea p N e))
      (L (B (ea p N e)) (W p)) j z=z:=by
    intro t;have hp:V.s (dK p N t⁻¹) z=z:=by{have hx:V.s (dK p N t⁻¹) x.1=x.1:=x.2 t⁻¹;have hy:V.s (dK p N t⁻¹) y.1=y.1:=y.2 t⁻¹;dsimp only[z];rw[V.smul_sub,hx,hy]};have fg:S.cB (sy o p) j (S.lift (dK p N t⁻¹)) z =S.cB (sy o p) j (db.mk 0 (dK p N t⁻¹)) z:=by{have k2:S.ρ (S.lift (dK p N t⁻¹))=S.ρ (db.mk 0 (dK p N t⁻¹)):=S.bT (dK p N t⁻¹);obtain⟨w,hw⟩:=S.bQ k2;rw[hw,S.cJ,S.cV]}
    have hd:S.bN (db.mk 0 (dK p N t⁻¹)) =lj (
      {toFun:=dT p N e he (dK p N t),map_zero':=fb p N e he _,
       map_add':=gq p N e he _}:ea p N e →+ ea p N e):=by
     apply oh;intro w;apply S.ι_inj;rw[S.c6]
     have hh:(db.mk (he:=he) 0 (dK p N t⁻¹))⁻¹=db.mk 0 (dK p N t):=by
      rw[db.ext_iff]
      exact⟨by simp[fb],by simp[<-map_inv]⟩
     rw[hh,db.ext_iff]
     exact⟨by simp[S,db.cC,bk,fb],by simp[S,db.cC,bk]⟩
    have ht:S.cB (sy o p) j (db.mk 0 (dK p N t⁻¹)) z =b5 (S.bN (db.mk 0 (dK p N t⁻¹))) (L (B (ea p N e)) (W p)) j z:=by{obtain⟨cz,p2⟩:=aN z;rw[<-p2];rfl};rw[<-hd,<-ht,<-fg];exact hp
   exact iK p N e hN he j lm k3 z cc
  have cr:qC (F (an⧸b0) (c1.bD V) u):=by{refine⟨fun a b=>?_⟩;obtain⟨ca,rfl⟩:=aN a;obtain⟨cb,rfl⟩:=aN b;congr 1;apply U;funext g;exact @q8 _ c0 _ _};exact⟨fun a b=>by{obtain⟨a',qc⟩:=e2.2 a;obtain⟨b',pz⟩:=e2.2 b;rw[<-qc,<-pz,@q8 _ cr a' b']}⟩
 intro i m1 m0;apply S.bV (sy o p) i;intro j t0
 cases j with
 | zero=>
  let e0:d6 (S.bz (sy o p) 0) (sy an p):=
   {a:=
     {toFun:=fun x=>(b9 (B (ea p N e)) (d9 S.ι (sy o p)) x).1,map_zero':=qZ qa (r8 _),map_add':=fun x y=>qZ qa (r7 _ x y)},
    ms:=fun b x=>by{obtain⟨cx,rfl⟩:=aN x;change cx.1 (S.bN (S.lift b) ∘ lS)=_;exact qZ cx.1 (funext fun t=>lS t)}}
  let cy:d6 (sy an p) (S.bz (sy o p) 0):=
   {a:=
     {toFun:=fun c=>(b9 (B (ea p N e)) (d9 S.ι (sy o p))).symm ⟨c,fun _=>rfl⟩,map_zero':=by{have h0:(⟨0,fun _=>rfl⟩:ds.bC (d9 S.ι (sy o p)))=0:=rfl;rw[h0,r8];rfl},map_add':=fun f2 f1=>by{have hs:(⟨f2+f1,fun _=>rfl⟩:ds.bC (d9 S.ι (sy o p))) =⟨f2,fun _=>rfl⟩+⟨f1,fun _=>rfl⟩:=rfl;rw[hs,r7];rfl}},
    ms:=fun b c=>by{change(b9 (B (ea p N e)) (d9 S.ι (sy o p))).symm ⟨c,fun _=>rfl⟩=_;symm;apply(b9 (B (ea p N e)) (d9 S.ι (sy o p))).injective;rw[lc];apply U;let e1:ds.bC (d9 S.ι (sy o p)):=⟨c,fun _=>rfl⟩;exact(e0.ms b ((b9 (B (ea p N e)) (d9 S.ι (sy o p))).symm e1)).trans (qZ qa (lc _ e1))}}
  have r1:qC (sA an p i):=ip p N hN i m1 m0;refine⟨fun u v=>?_⟩;have heq:b7 e0 i u=b7 e0 i v:=@q8 _ r1 _ _;have c2:∀w:F an (S.bz (sy o p) 0) i,b7 cy i (b7 e0 i w)=w:=by{intro w;obtain⟨cw,rfl⟩:=aN w;change bw _=_;congr 1;apply U;funext g;exact(b9 _ _).symm_apply_apply (cw.1 g)};rw[<-c2 u,<-c2 v,heq]
 | succ j'=>
  exact cu (j'+1) (i-(j'+1)) (by omega) (by omega)
abbrev dM(p N e:T)[sv p](he:1<=e):Type:=O N->db p N e he
def dM.cd(p N e:T)[sv p](he:1<=e):dM p N e he →* dU p N where
 toFun a k:=(a k).b
 map_one':=rfl
 map_mul' _ _:=rfl
lemma dM.cn(p N e:T)[sv p](he:1<=e):nu (dM.cd p N e he):=fun b=>⟨fun k=>db.mk 0 (b k),rfl⟩
lemma dM.bY(p N e:T)[sv p](he:1<=e):∃r:T,ol (dM.cd p N e he).ker=p^r:=by
 classical
 have _:qS (p^e):=⟨sh e (Fact.out:p.Prime).ne_zero⟩;let o:(dM.cd p N e he).ker ≃ (O N->ea p N e):={toFun:=fun a k=>(a.1 k).lam,invFun:=fun f=>⟨fun k=>db.mk (f k) 1,funext fun _=>rfl⟩,left_inv:=fun⟨a,ha⟩=>by{apply U;funext k;rw[db.ext_iff];exact⟨rfl,(r0 ha k).symm⟩},right_inv:=fun _=>rfl};rw[oo o,om,no,nn];have S:nk (ea p N e)=p^(e*da p N*nk (fI p N)):=by{simp only[ea,no,qq,nn];rw[<-se,<-se,ry]};rw[S,<-se];exact⟨_,rfl⟩
lemma gG(p N e:T)[sv p](o:1<=N)(he:1<=e):∀i,1<=i->i<=N->qC (F (dM p N e he) (L (dM p N e he) (W p)) i):=am (jL p N e o he) N
abbrev fa(p N:T)[sv p]:Type:=Option (fI p N×O (da p N))
instance kG(p N:T)[sv p]:qY (fI p N):=Classical.decEq _
abbrev ke(p N:T)[sv p]:Type:=O N->fa p N
abbrev eu(p N:T)[sv p](Y:Type):Type:=ke p N->Y
def jj(p N e:T)[sv p](he:1<=e)(g:db p N e he)(u:W (p^e)×ea p N e):W (p^e)×ea p N e:=(u.1+eO p N e g.lam (fe p N e he g.b u.2),fe p N e he g.b u.2)
lemma l3(p N e:T)[sv p](he:1<=e)(u:W (p^e)×ea p N e):jj p N e he 1 u=u:=by{apply pI;{change u.1+eO p N e 0 (fe p N e he 1 u.2)=u.1;rw[g6,rj]};{exact ik p N e he u.2}}
lemma l4(p N e:T)[sv p](he:1<=e)(g₁ g₂:db p N e he)(u:W (p^e)×ea p N e):jj p N e he (g₁*g₂) u=jj p N e he g₁ (jj p N e he g₂ u):=by{apply pI;{change u.1+eO p N e (g₁.lam+dT p N e he g₁.b g₂.lam) (fe p N e he (g₁.b*g₂.b) u.2) =(u.1+eO p N e g₂.lam (fe p N e he g₂.b u.2)) +eO p N e g₁.lam (fe p N e he g₁.b (fe p N e he g₂.b u.2));rw[h7,j1,iN];ring};{exact j1 p N e he g₁.b g₂.b u.2}}
lemma l5(p N e:T)[sv p](he:1<=e)(g:db p N e he)(S o:W (p^e)×ea p N e):jj p N e he g (S+o)=jj p N e he g S+jj p N e he g o:=by{apply pI;{change(S.1+o.1)+eO p N e g.lam (fe p N e he g.b (S.2+o.2)) =(S.1+eO p N e g.lam (fe p N e he g.b S.2)) +(o.1+eO p N e g.lam (fe p N e he g.b o.2));rw[kn,jV];ring};{exact kn p N e he g.b S.2 o.2}}
lemma kO(p N e:T)[sv p](he:1<=e)(g:db p N e he):jj p N e he g 0=0:=by{apply pI;{change 0+eO p N e g.lam (fe p N e he g.b 0)=0;rw[iA,i9,rj]};{exact iA p N e he g.b}}
lemma kP(p N e:T)[sv p](he:1<=e)(g:db p N e he)(r:W (p^e))(u:W (p^e)×ea p N e):jj p N e he g (r•u)=r•jj p N e he g u:=by{apply pI;{change r*u.1+eO p N e g.lam (fe p N e he g.b (r•u.2)) =r*(u.1+eO p N e g.lam (fe p N e he g.b u.2));rw[kb,jA,sl]};{exact kb p N e he g.b r u.2}}
def gW(p N e:T)[sv p](y:fa p N):W (p^e)×ea p N e:=by
 classical
 exact match y with
 | none=>(1,0)
 | some (s,i)=>(0,fun o S=>if o=s/\S=i then 1 else 0)
def eW(p N e:T)[sv p](u:W (p^e)×ea p N e)(x:fa p N):W (p^e):=
 match x with
 | none=>u.1
 | some (s,i)=>u.2 s i
lemma i3(p N e:T)[sv p](x y:fa p N):eW p N e (gW p N e y) x=if x=y then 1 else 0:=by{cases x with|none=>{cases y with|none=>simp[eW,gW]|some si=>simp[eW,gW]}|some si=>{cases y with|none=>simp[eW,gW]|some o=>{rcases si with ⟨s,i⟩;rcases o with ⟨t,j⟩;simp[eW,gW]}}}
lemma ir(p N e:T)[sv p](u:W (p^e)×ea p N e):∑y:fa p N,eW p N e u y•gW p N e y=u:=by
 have o:∀x:fa p N,eW p N e (∑y:fa p N,eW p N e u y•gW p N e y) x=eW p N e u x:=by
  intro x
  have S:∀(s:qM (fa p N)) (f:fa p N->W (p^e)×ea p N e),eW p N e (∑y∈s,f y) x=∑y∈s,eW p N e (f y) x:=by{intro s f;induction s using mw with|empty=>cases x <;> simp[eW]|insert a s ha ih=>{rw[mo ha,mo ha];cases x with|none=>change(f a).1+eW p N e (∑y∈s,f y) none=_;rw[ih];rfl|some si=>change(f a).2 si.1 si.2+eW p N e (∑y∈s,f y) (some si)=_;rw[ih];rfl}}
  rw[S];have an:∀y:fa p N,eW p N e (eW p N e u y•gW p N e y) x =eW p N e u y*eW p N e (gW p N e y) x:=by{intro y;cases x <;> simp[eW]};simp_rw[an,i3];rw[mr x];{simp};{intro y _ hne;simp[Ne.symm hne]};{intro hm;exact rZ (mq _) hm}
 apply pI;{exact o none};{funext s i;exact o (some (s,i))}
def gL(p N e:T)[sv p](he:1<=e)(g:db p N e he)(x y:fa p N):W (p^e):=eW p N e (jj p N e he g (gW p N e y)) x
lemma ky(p N e:T)[sv p](he:1<=e)(g:db p N e he)(u:W (p^e)×ea p N e)(x:fa p N):eW p N e (jj p N e he g u) x=∑y:fa p N,gL p N e he g x y*eW p N e u y:=by
 conv_lhs=>{rw[<-ir p N e u]};have S:∀(s:qM (fa p N)) (f:fa p N->W (p^e)×ea p N e),jj p N e he g (∑y∈s,f y)=∑y∈s,jj p N e he g (f y):=by{intro s f;induction s using mw with|empty=>simp[kO]|insert a s ha ih=>rw[mo ha,mo ha,l5,ih]}
 have o:∀(s:qM (fa p N)) (f:fa p N->W (p^e)×ea p N e),eW p N e (∑y∈s,f y) x=∑y∈s,eW p N e (f y) x:=by{intro s f;induction s using mw with|empty=>cases x <;> simp[eW]|insert a s ha ih=>{rw[mo ha,mo ha];cases x with|none=>change(f a).1+eW p N e (∑y∈s,f y) none=_;rw[ih];rfl|some si=>change(f a).2 si.1 si.2+eW p N e (∑y∈s,f y) (some si)=_;rw[ih];rfl}}
 rw[S,o]
 refine mn rfl fun y _=>?_
 rw[kP];cases x <;> simp[eW,gL,rz]
lemma kZ(p N e:T)[sv p](he:1<=e)(x y:fa p N):gL p N e he 1 x y=if x=y then 1 else 0:=by rw[gL,l3,i3]
lemma l0(p N e:T)[sv p](he:1<=e)(g₁ g₂:db p N e he)(x z:fa p N):gL p N e he (g₁*g₂) x z=∑y:fa p N,gL p N e he g₁ x y*gL p N e he g₂ y z:=by{rw[gL,l4,ky];rfl}
lemma i1(p N e:T)[sv p](he:1<=e)(g:db p N e he)(x:fa p N):gL p N e he g x none=if x=none then 1 else 0:=by
 rw[gL]
 have h1:jj p N e he g (gW p N e none)=gW p N e none:=by{apply pI;{change 1+eO p N e g.lam (fe p N e he g.b 0)=1;rw[iA,i9,rj]};{exact iA p N e he g.b}}
 rw[h1,i3]
lemma gK(p N e:T)[sv p](he:1<=e)(t:(dm p N)ˣ)(x y:fa p N):gL p N e he (db.mk 0 (dK p N t)) x y = match x,y with
  | none,none=>1
  | none,some _=>0
  | some _,none=>0
  | some (s₁,S),some (s₂,o)=>
   if s₁=s₂ then (dv p N e he t).1 S o else 0:=by
 classical
 cases y with|none=>{rw[i1];cases x <;> rfl}|some sj=>{rcases sj with ⟨s₂,o⟩;cases x with|none=>{change 0+eO p N e 0 _=0;rw[g6,rj]}|some si=>{rcases si with ⟨s₁,S⟩;change((dv p N e he ((ji p N t).val s₁)).1.mulVec (fun j=>if 1⁻¹*s₁=s₂/\j=o then (1:W (p^e)) else 0)) S=_;simp only[ji,rB,rL,o2,dotProduct];by_cases hs:s₁=s₂;{subst hs;rw[rW rfl,mr o];{simp};{intro j _ hne;simp[hne]};{intro hm;exact rZ (mq _) hm}};{rw[rX hs];refine mz fun j _=>by{simp[hs]}}}}
lemma kC(p N e:T)[sv p](he:1<=e)(lam:ea p N e)(x y:fa p N):gL p N e he (db.mk lam 1) x y = match x,y with
  | none,none=>1
  | none,some (s,i)=>lam s i
  | some _,none=>0
  | some si,some tj=>if si=tj then 1 else 0:=by
 classical
 cases y with|none=>{rw[i1];cases x <;> rfl}|some tj=>{rcases tj with ⟨t,j⟩;cases x with|none=>{change 0+eO p N e lam (fe p N e he 1 (fun S o=>if S=t/\o=j then 1 else 0))=_;rw[ri,ik,eO];rw[mr t];{rw[mr j];{simp};{intro o _ hne;simp[hne]};{intro hm;exact rZ (mq _) hm}};{intro S _ hne;refine mz fun o _=>by{simp[hne]}};{intro hm;exact rZ (mq _) hm}}|some si=>{rcases si with ⟨s,i⟩;change(fe p N e he 1 (fun S o=>if S=t/\o=j then 1 else 0)) s i=_;rw[ik];simp}}
def dA(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](k:O N)(g:db p N e he)(φ:eu p N Y):eu p N Y:=fun x=>∑y:fa p N,gL p N e he g (x k) y•φ (nx x k y)
lemma jt(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](k:O N)(φ:eu p N Y):dA p N e he k 1 φ=φ:=by{funext x;simp only[dA,kZ];rw[mr (x k)];{simp[Function.update_eq_self]};{intro y _ hne;simp[Ne.symm hne]};{intro o;exact rZ (mq _) o}}
lemma ju(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](k:O N)(g₁ g₂:db p N e he)(φ:eu p N Y):dA p N e he k (g₁*g₂) φ = dA p N e he k g₁ (dA p N e he k g₂ φ):=by
 funext x;simp only[dA,l0,mK,mD];rw[mH]
 refine mn rfl fun y _=>mn rfl fun z _=>?_
 rw[nz,Function.update_idem,rr]
lemma kj(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y]{S o:O N}(hne:S≠o)(g₁ g₂:db p N e he)(φ:eu p N Y):dA p N e he S g₁ (dA p N e he o g₂ φ) = dA p N e he o g₂ (dA p N e he S g₁ φ):=by
 funext x;simp only[dA,mD];rw[mH]
 refine mn rfl fun b0 _=>mn rfl fun an _=>?_
 rw[ny hne.symm,ny hne,nA hne,smul_comm]
lemma iz(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](k:O N)(g:db p N e he)(S o:eu p N Y):dA p N e he k g (S+o)=dA p N e he k g S+dA p N e he k g o:=by{funext x;simp only[dA,py,rp,mu]}
lemma i5(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](k:O N)(g:db p N e he):dA p N e he k g (0:eu p N Y)=0:=by{funext x;simp[dA]}
lemma ki(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](k:O N)(g:db p N e he)(r:W (p^e))(φ:eu p N Y):dA p N e he k g (r•φ)=r•dA p N e he k g φ:=by{funext x;simp only[dA,px,mD];exact mn rfl fun y _=>smul_comm _ _ _}
def dj(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y]:(m:T)->m<=N->(O m->db p N e he)->eu p N Y->eu p N Y
 | 0,_,_,φ=>φ
 | m+1,hm,a,φ=>
  dA p N e he ⟨m,by omega⟩ (a ⟨m,by omega⟩)
   (dj p N e he m (by omega) (fun i=>a ⟨i.1,by omega⟩) φ)
lemma gy(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y]{m:T}(o:m<=N)(a:O m->db p N e he){k:O N}(hk:m<=k.1)(g:db p N e he)(φ:eu p N Y):dj p N e he m o a (dA p N e he k g φ) = dA p N e he k g (dj p N e he m o a φ):=by
 induction m with
 | zero=>rfl
 | succ m S=>
  dsimp only[dj]
  have hne:(⟨m,by omega⟩:O N)≠k:=fun h=>by{have hv:m=k.1:=qZ m9 h;omega}
  rw[S (by omega) _ (by omega),kj p N e he hne]
lemma fR(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](m:T)(S:m<=N)(φ:eu p N Y):dj p N e he m S 1 φ=φ:=by
 induction m with
 | zero=>rfl
 | succ m o=>
  dsimp only[dj]
  change dA p N e he ⟨m,by omega⟩ 1 (dj p N e he m (by omega) 1 φ)=φ
  rw[o,jt]
lemma gr(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](m:T)(hm:m<=N)(S o:O m->db p N e he)(φ:eu p N Y):dj p N e he m hm (S*o) φ = dj p N e he m hm S (dj p N e he m hm o φ):=by
 induction m with
 | zero=>rfl
 | succ m ih=>
  dsimp only[dj]
  have an:(fun i:O m=>(S*o) ⟨i.1,by omega⟩) =(fun i:O m=>S ⟨i.1,by omega⟩)*(fun i:O m=>o ⟨i.1,by omega⟩):=rfl
  rw[an,ih (by omega),pB,ju,<-gy p N e he (by omega) _ (by simp)]
lemma h9(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](m:T)(hm:m<=N)(a:O m->db p N e he)(S o:eu p N Y):dj p N e he m hm a (S+o) = dj p N e he m hm a S+dj p N e he m hm a o:=by{induction m with|zero=>rfl|succ m ih=>{dsimp only[dj];rw[ih (by omega),iz]}}
lemma gX(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](m:T)(S:m<=N)(a:O m->db p N e he):dj p N e he m S a (0:eu p N Y)=0:=by{induction m with|zero=>rfl|succ m o=>{dsimp only[dj];rw[o (by omega),i5]}}
def jK(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](a:dM p N e he)(φ:eu p N Y):eu p N Y:=dj p N e he N rI a φ
def gE(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](a:dM p N e he):eu p N Y →+ eu p N Y where
 toFun:=jK p N e he a
 map_zero':=gX p N e he N rI a
 map_add':=h9 p N e he N rI a
lemma iX(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y]:gE p N e he (Y:=Y) 1=lk (eu p N Y):=by{apply li;intro φ;funext x;exact r0 (fR p N e he N rI φ) x}
lemma iY(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](S o:dM p N e he):gE p N e he (Y:=Y) (S*o) =
  (gE p N e he S).comp (gE p N e he o):=by
 apply li;intro φ;funext x;exact r0 (gr p N e he N rI S o φ) x
def g1(p N e:T)[sv p]{Y:Type}[qD Y][qR (W (p^e)) Y]:Y →ₗ[W (p^e)] eu p N Y:=by
 classical
 exact
  {toFun:=fun y x=>if x=fun _=>none then y else 0,map_add':=fun S o=>by{funext x;change(if x=fun _=>none then S+o else 0) =(if x=fun _=>none then S else 0)+(if x=fun _=>none then o else 0);split_ifs <;> simp},map_smul':=fun r y=>by{funext x;simp only[q0,px];split_ifs <;> simp}}
def jo(p N e:T)[sv p]{Y:Type}[qD Y][qR (W (p^e)) Y]:eu p N Y →ₗ[W (p^e)] Y where
 toFun φ:=φ (fun _=>none)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma jT(p N e:T)[sv p]{Y:Type}[qD Y][qR (W (p^e)) Y](y:Y):jo p N e (g1 p N e y)=y:=by
 classical
 simp[jo,g1]
lemma jZ(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](k:O N)(g:db p N e he)(y:Y):dA p N e he k g (g1 p N e y)=g1 p N e y:=by
 funext x;simp only[dA,g1,nV,lh];rw[mr (none:fa p N)]
 {rw[i1]
  by_cases o:x k=none
  {rw[rW o,rq]
   have S:nx x k none=x:=by{funext i;by_cases an:i=k;{subst an;simp[o]};{rw[ny an]}}
   rw[S]}
  {rw[rX o,rn];have hne:x≠fun _=>none:=fun h=>o (r0 h k);rw[rX hne]}}
 {intro u _ hu;have hne:nx x k u≠fun _=>none:=fun h=>hu (by{have:=r0 h k;rwa[nz] at this});rw[rX hne,ro]};{intro hm;exact rZ (mq _) hm}
lemma jR(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](a:dM p N e he)(y:Y):jK p N e he a (g1 p N e y)=g1 p N e y:=by
 have o:∀(m:T) (S:m<=N) (b:O m->db p N e he),dj p N e he m S b (g1 p N e y)=g1 p N e y:=by{intro m S b;induction m with|zero=>rfl|succ m ih=>{dsimp only[dj];rw[ih (by omega),jZ]}}
 exact o N rI a
def fM(P Z:Type)[qD P][qD Z](p j:T)[sv p]:qI (F (B P×B Z)
  (L (B P×B Z) (Tp p)) j):=
 (b5 (og (B P) (B Z)) (L (B P×B Z) (Tp p)) j).ker
def f6{S o Z:Type}[qD S][qD o][qD Z](p j:T)[sv p](f:S →+ o):fM o Z p j →+ fM S Z p j where
 toFun x:=⟨b5 (od (lj f) (oc (B Z)))
   (L (B o×B Z) (Tp p)) j x.1,by
  change b5 (og (B S) (B Z)) (L (B S×B Z) (Tp p)) j (b5 (od (lj f) (oc (B Z))) (L (B o×B Z) (Tp p)) j x.1)=0;have an:b5 (og (B S) (B Z)) (L (B S×B Z) (Tp p)) j (b5 (od (lj f) (oc (B Z))) (L (B o×B Z) (Tp p)) j x.1) =b5 (og (B o) (B Z)) (L (B o×B Z) (Tp p)) j x.1:=by{obtain⟨cx,b0⟩:=aN x.1;rw[<-b0];change bw _=bw _;apply qZ bw;apply U;funext t;let cf:(O j->B o×B Z)->Tp p:=cx.1;change cf _=cf _;exact qZ cf (funext fun i=>pI (ra (lj f)) rfl)};rw[an]
  exact x.2⟩
 map_zero':=U (r8 _)
 map_add' _ _:=U (r7 _ _ _)
lemma jw{P Z:Type}[qD P][qD Z](p j:T)[sv p](x:fM P Z p j):f6 p j (lk P) x=x:=by{apply U;obtain⟨S,o⟩:=aN x.1;change b5 _ _ j x.1=x.1;rw[<-o];change bw _=_;apply qZ bw;apply U;funext t;let cf:(O j->B P×B Z)->Tp p:=S.1;exact qZ cf (funext fun i=>by{apply pI <;> rfl})}
lemma el{an S o Z:Type}[qD an][qD S][qD o][qD Z](p j:T)[sv p](f:S →+ o)(g:an →+ S)(x:fM o Z p j):f6 p j (f.comp g) x=f6 p j g (f6 p j f x):=by{apply U;obtain⟨cx,b0⟩:=aN x.1;change b5 (od (lj (f.comp g)) (oc (B Z))) (L (B o×B Z) (Tp p)) j x.1 =b5 (od (lj g) (oc (B Z))) (L (B S×B Z) (Tp p)) j (b5 (od (lj f) (oc (B Z))) (L (B o×B Z) (Tp p)) j x.1);rw[<-b0];change bw _=bw _;apply qZ bw;apply U;funext t;rfl}
lemma kH{S o Z:Type}[qD S][qD o][qD Z](p j:T)[sv p](x:fM o Z p j):f6 p j (0:S →+ o) x=0:=by{apply U;have an:b5 (od (lj (0:S →+ o)) (oc (B Z))) (L (B o×B Z) (Tp p)) j x.1 =b5 (oe (B S) (B Z)) (L (B Z) (Tp p)) j (b5 (og (B o) (B Z)) (L (B o×B Z) (Tp p)) j x.1):=by{obtain⟨cx,b1⟩:=aN x.1;rw[<-b1];apply qZ bw;apply U;funext t;rfl};change b5 (od (lj (0:S →+ o)) (oc (B Z))) (L (B o×B Z) (Tp p)) j x.1=0;have b0:b5 (og (B o) (B Z)) (L (B o×B Z) (Tp p)) j x.1=0:=x.2;rw[an,b0];exact r8 _}
def hI(G:Type)[J G]{P:Type}[qD P](o:G->(P →+ P))(h1:o 1=lk P)(S:∀g₁ g₂:G,o (g₁*g₂)=(o g₁).comp (o g₂))(Z:Type)[qD Z](p j:T)[sv p]:ds G where
 c:=fM P Z p j
 addCommGroup:=r4
 s g x:=f6 p j (o g⁻¹) x
 s1 x:=by rw[rB,h1,jw]
 sm g₁ g₂ x:=by rw[mul_inv_rev,S,el]
 sa g x y:=r7 _ x y
 sz g:=r8 _
def fL(p N e:T)[sv p](he:1<=e){V:Type}[qD V][qR (W (p^e)) V](t:(dm p N)ˣ):((fI p N×O (da p N))->V) →+ ((fI p N×O (da p N))->V) where
 toFun ψ si:=∑j:O (da p N),(dv p N e he t).1 si.2 j•ψ (si.1,j)
 map_zero':=by{funext si;simp}
 map_add' ψ₁ ψ₂:=by{funext si;simp[rp,mu]}
lemma jH(p N e:T)[sv p](he:1<=e){V:Type}[qD V][qR (W (p^e)) V](ψ:(fI p N×O (da p N))->V):fL p N e he 1 ψ=ψ:=by{funext ⟨s,i⟩;change ∑j:O (da p N),(dv p N e he 1).1 i j•ψ (s,j)=_;rw[ra,qh];rw[mr i];{simp};{intro j _ hne;simp[Ne.symm hne]};{intro o;exact rZ (mq _) o}}
lemma jI(p N e:T)[sv p](he:1<=e){V:Type}[qD V][qR (W (p^e)) V](t₁ t₂:(dm p N)ˣ)(ψ:(fI p N×O (da p N))->V):fL p N e he (t₁*t₂) ψ=fL p N e he t₁ (fL p N e he t₂ ψ):=by{funext ⟨s,i⟩;change ∑k:O (da p N),(dv p N e he (t₁*t₂)).1 i k•ψ (s,k) =∑j:O (da p N),(dv p N e he t₁).1 i j•∑k:O (da p N),(dv p N e he t₂).1 j k•ψ (s,k);rw[r9,qi];simp only[nX,mK,mD,rr];rw[mH]}
lemma fD(p:T)[sv p](V:Type)[qD V][qL V](cw:∀x:V,∃k:T,p^k•x=0):∃(ι:Type) (_:qK ι) (d:ι->T) (_:∀S,1<=d S), Nonempty (V ≃+ ∀S:ι,W (p^d S)):=by
 classical
 obtain⟨cu,e0,qV,b1,o,⟨eV⟩⟩:=AddCommGroup.equiv_directSum_zmod_of_finite V;let _:qK cu:=e0;have ca:∀S:cu,1<=o S->qV S=p:=by{intro S f1;have _:qS (qV S^o S):=⟨sh _ (b1 S).ne_zero⟩;obtain⟨k,h0⟩:=cw (eV.symm (lG (fun μ=>W (qV μ^o μ)) S 1));have cv:=qZ (fun x=>(eV x) S) h0;simp only[rg,r8,lK,lc] at cv;rw[<-rg (lG (fun μ=>W (qV μ^o μ)) S),lH,sg,rK] at cv;have e1:qV S ∣ p^k:=(sr (qV S) (by omega)).trans ((qn (p^k) (qV S^o S)).mp cv);exact(p6 (b1 S) Fact.out).mp ((b1 S).dvd_of_dvd_pow e1)};let b0:={S:cu // 1<=o S};let d:b0->T:=fun S=>o S.1;have cx:∀S:b0,1<=d S:=fun S=>S.2;have an:∀S:b0,W (qV S.1^o S.1)=W (p^d S):=fun S=>by{dsimp only[d];rw[ca S.1 S.2]};let c2:V →+ (∀S:b0,W (p^d S)):={toFun:=fun x S=>cast (an S) ((eV x) S.1),map_zero':=by{funext S;rw[r8,lK];have hq:qV S.1=p:=ca S.1 S.2;generalize h:an S=h';subst hq;rfl},map_add':=fun x y=>by{funext S;rw[r7,lJ];have hq:qV S.1=p:=ca S.1 S.2;generalize h:an S=h';subst hq;rfl}};let c0:(∀S:b0,W (p^d S))->V:=fun f=>eV.symm (∑S:b0,lG (fun μ=>W (qV μ^o μ)) S.1 (cast (an S).symm (f S)));have cb:∀(s:qM b0) (g:b0->qJ cu fun μ=>W (qV μ^o μ)) (μ:cu),(∑S∈s,g S) μ=∑S∈s,g S μ:=by{intro s g μ;induction s using mw with|empty=>simp|insert a s ha ih=>rw[mo ha,mo ha,lJ,ih]}
 have cf:Function.LeftInverse c2 c0:=by{intro f;funext S;change cast (an S) ((eV (eV.symm _)) S.1)=f S;rw[lc,cb,mr S];{rw[lH,cast_cast,cast_eq]};{intro μ _ hne;exact lI _ _ _ (fun h=>hne (U h.symm))};{intro hm;exact rZ (mq _) hm}}
 have cr:Function.RightInverse c2 c0:=by{intro x;apply eV.injective;dsimp only[c0];rw[lc];ext μ;rw[cb];by_cases cz:1<=o μ;{rw[mr ⟨μ,cz⟩];{rw[lH];change cast (an ⟨μ,cz⟩).symm (cast (an ⟨μ,cz⟩) ((eV x) μ))=_;rw[cast_cast,cast_eq]};{intro S _ hne;exact lI _ _ _ (fun h=>hne (U h.symm))};{intro hm;exact rZ (mq _) hm}};{have h0:o μ=0:=by{omega};have : qC (W (qV μ^o μ)):=by{rw[h0,rD];infer_instance};exact q8 _ _}}
 exact⟨b0,r4,d,cx,⟨
 {
  toFun:=c2,invFun:=c0,left_inv:=cr,right_inv:=cf,map_add':=c2.map_add'}⟩⟩
def go(p N:T)[sv p]:(O (da p N)->W p) ≃+ dm p N where
 toFun v:=∑i:O (da p N),v i•ew p N i
 invFun x i:=(ew p N).repr x i
 left_inv v:=by
  funext i;change((ew p N).repr (∑j:O (da p N),v j•ew p N j)) i=v i;rw[rd]
  have S:∀(o:qM (O (da p N))) (g:O (da p N)->(O (da p N) →₀ W p)),(∑j∈o,g j) i=∑j∈o,g j i:=by
   intro o g;induction o using mw with
   | empty=>simp
   | insert a o ha ih=>rw[mo ha,mo ha,Finsupp.add_apply,ih]
  rw[S,mr i];{rw[rf,nf,Module.Basis.repr_self,ng,rT,rK]};{intro j _ hne;rw[rf,nf,Module.Basis.repr_self,Finsupp.single_eq_of_ne (Ne.symm hne),ro]};{intro hm;exact rZ (mq _) hm}
 right_inv x:=(ew p N).sum_repr x
 map_add' v₁ v₂:=by simp[sp,mu]
lemma gv(p N:T)[sv p](t:(dm p N)ˣ)(v:O (da p N)->W p):go p N (fun i=>∑j:O (da p N),fi p N (t:dm p N) i j*v j) = (t:dm p N)^(1:I)*go p N v:=by
 rw[zpow_one];change ∑i:O (da p N),(∑j:O (da p N),fi p N (t:dm p N) i j*v j)•ew p N i =(t:dm p N)*∑j:O (da p N),v j•ew p N j;simp_rw[mK,rz (fi p N (t:dm p N) _ _),rr];rw[mH,mC]
 refine mn rfl fun j _=>?_
 rw[<-mD,mul_smul_comm];congr 1;exact(ew p N).sum_repr ((t:dm p N)*ew p N j)
lemma i2(p N e:T)[sv p](he:1<=e){V b0:Type}[qD V][qR (W (p^e)) V][qK b0](d:b0->T)(o:∀ ν,1<=d ν)(c1:V ≃+ ∀ ν:b0,W (p^d ν)):let WV:=(fI p N×O (da p N))->V
  let cx:=lq (r6 p:WV →+ WV)
  ∃e₁:(WV⧸cx) ≃+ (b0×fI p N->dm p N),∀(t:(dm p N)ˣ) (ψ:WV) (b1:b0×fI p N),e₁ (pS (fL p N e he t ψ)) b1 =
    (t:dm p N)^(1:I)*e₁ (pS ψ) b1:=by
 classical
 let K:=dm p N;let f:=da p N;let S:=fI p N;let R:=W (p^e);let WV:=(S×O f)->V;have _:qS (p^e):=⟨sh e (Fact.out:p.Prime).ne_zero⟩;have _:qS p:=⟨(Fact.out:p.Prime).ne_zero⟩;have cb:∀ ν:b0,qS (p^d ν):=fun ν=>⟨sh _ (Fact.out:p.Prime).ne_zero⟩;let c0:WV ≃+ (∀ ν:b0,S->O f->W (p^d ν)):={toFun:=fun ψ ν s i=>c1 (ψ (s,i)) ν,invFun:=fun g si=>c1.symm (fun ν=>g ν si.1 si.2),left_inv:=fun ψ=>by{funext ⟨s,i⟩;exact c1.symm_apply_apply (ψ (s,i))},right_inv:=fun g=>by{funext ν s i;exact r0 (c1.apply_symm_apply _) ν},map_add':=fun ψ₁ ψ₂=>by{funext ν s i;exact r0 (r7 c1 _ _) ν}}
 have cu:∀(r:R) (v:V) (ν:b0),c1 (r•v) ν=r.val•c1 v ν:=by
  intro r v ν
  have h1:r•v=r.val•v:=by{conv_lhs=>{rw[<-qm r]};exact ox R r.val v}
  rw[h1,rg];rfl
 have e0:∀(t:Kˣ) (ψ:WV) (ν:b0) (s:S) (i:O f),c0 (fL p N e he t ψ) ν s i =∑j:O f,((dv p N e he t).1 i j).val•c0 ψ ν s j:=by
  intro t ψ ν s i;change c1 (∑j:O f,(dv p N e he t).1 i j•ψ (s,j)) ν=_;rw[rd]
  have hf:∀(s0:qM (O f)) (g:O f->(∀ μ:b0,W (p^d μ))),(∑j∈s0,g j) ν=∑j∈s0,g j ν:=by
   intro s0 g;induction s0 using mw with
   | empty=>simp
   | insert a s0 ha ih=>rw[mo ha,mo ha,py,ih]
  rw[hf];refine mn rfl fun j _=>cu _ _ ν
 let eK:(O f->W p) ≃+ K:=go p N;let cx:=lq (r6 p:WV →+ WV);let cy:WV →+ (b0×S->K):={toFun:=fun ψ b1=>eK (fun i=>eI p (d b1.1) (o b1.1) (c0 ψ b1.1 b1.2 i)),map_zero':=by{funext b1;have h0:(fun i=>eI p (d b1.1) (o b1.1) (c0 0 b1.1 b1.2 i))=0:=by{funext i;rw[r8];exact r8 _};change eK _=0;rw[h0,r8]},map_add':=fun ψ₁ ψ₂=>by{funext b1;have h3:(fun i=>eI p (d b1.1) (o b1.1) (c0 (ψ₁+ψ₂) b1.1 b1.2 i)) =(fun i=>eI p (d b1.1) (o b1.1) (c0 ψ₁ b1.1 b1.2 i)) +(fun i=>eI p (d b1.1) (o b1.1) (c0 ψ₂ b1.1 b1.2 i)):=by{funext i;rw[r7];exact r7 _ _ _};change eK _=eK _+eK _;rw[h3,r7]}}
 have c2:∀ ψ:WV,cy ψ=0↔ψ∈cx:=by{intro ψ;constructor;{intro h0;have cr:∀(ν:b0) (s:S) (i:O f),∃u:W (p^d ν),c0 ψ ν s i=(p:W (p^d ν))*u:=by{intro ν s i;have _:=cb ν;apply dN (o ν);have f1:=r0 h0 (ν,s);have cw:=eK.injective (f1.trans (r8 eK).symm);exact r0 cw i};refine⟨c0.symm (fun ν s i=>(cr ν s i).choose),?_⟩;apply c0.injective;rw[show(r6 p:WV →+ WV) _=p•_ from rfl,rg,lc];funext ν s i;change p•(cr ν s i).choose=_;rw[sg,<-(cr ν s i).choose_spec]};{rintro⟨η,rfl⟩;funext ⟨ν,s⟩;have _:=cb ν;have cw:(fun i=>eI p (d ν) (o ν) (c0 (p•η) ν s i))=0:=by{funext i;rw[rg];change eI p (d ν) (o ν) (p•c0 η ν s i)=0;rw[sg,r9,fm,qo,rN]};change eK (fun i=>eI p (d ν) (o ν) (c0 (p•η) ν s i))=0;rw[cw,r8]}}
 have cf:nu cy:=by{intro g;refine⟨c0.symm (fun ν s i=>((eK.symm (g (ν,s)) i).val:W (p^d ν))),?_⟩;funext ⟨ν,s⟩;have _:=cb ν;change eK (fun i=>eI p (d ν) (o ν) (c0 (c0.symm _) ν s i))=_;rw[lc];have cw:(fun i=>eI p (d ν) (o ν) ((eK.symm (g (ν,s)) i).val:W (p^d ν))) =eK.symm (g (ν,s)):=by{funext i;exact eh p (d ν) (o ν) _};rw[cw,lc]};let cv:(WV⧸cx) →+ (b0×S->K):=pT cx cy (fun ψ e2=>(c2 ψ).mpr e2)
 have cc:nw cv:=by{constructor;{rw[injective_iff_map_eq_zero];intro q hq;induction q using pU with|H ψ=>exact(pP ψ).mpr ((c2 ψ).mp hq)};{intro g;obtain⟨ψ,e2⟩:=cf g;exact⟨pS ψ,e2⟩}}
 refine⟨ld cv cc,?_⟩
 have ca:∀(ν:b0) (r:R) (a:W (p^d ν)),eI p (d ν) (o ν) (r.val•a)=eI p e he r*eI p (d ν) (o ν) a:=by{intro ν r a;have _:=cb ν;rw[rg,sg];congr 1;conv_rhs=>{rw[<-qm r,fm]}}
 intro t ψ ⟨ν,s⟩;have _:=cb ν;change eK (fun i=>eI p (d ν) (o ν) (c0 (fL p N e he t ψ) ν s i))=_
 have fg:(fun i=>eI p (d ν) (o ν) (c0 (fL p N e he t ψ) ν s i)) =(fun i=>∑j:O f,fi p N (t:K) i j*eI p (d ν) (o ν) (c0 ψ ν s j)):=by
  funext i;rw[e0,rd]
  refine mn rfl fun j _=>?_
  rw[ca];have f2:=r0 (r0 (gn p N e he t) i) j;exact qZ (· * eI p (d ν) (o ν) (c0 ψ ν s j)) f2
 rw[fg];exact gv p N t _
lemma gU(p N e:T)[sv p](he:1<=e){V b1:Type}[qD V][qR (W (p^e)) V][qK b1](d:b1->T)(c0:∀o,1<=d o)(c1:V ≃+ ∀o:b1,W (p^d o)):let WV:=(fI p N×O (da p N))->V
  let cr:=ll (r6 p:WV →+ WV)
  ∃e₂:cr ≃+ (b1×fI p N->dm p N),∀(t:(dm p N)ˣ) (x:cr) (cy:b1×fI p N),
    e₂ ⟨fL p N e he t x.1,by
     change p•fL p N e he t x.1=0;have e0:p•x.1=0:=x.2
     rw[<-rg,e0,r8]⟩ cy =
     (t:dm p N)^(1:I)*e₂ x cy:=by
 classical
 let K:=dm p N;let f:=da p N;let S:=fI p N;let R:=W (p^e);let WV:=(S×O f)->V;have _:qS (p^e):=⟨sh e (Fact.out:p.Prime).ne_zero⟩;have cc:0 < p:=(Fact.out:p.Prime).pos;have _:qS p:=⟨cc.ne'⟩;have cb:∀o:b1,qS (p^d o):=fun o=>⟨sh _ (Fact.out:p.Prime).ne_zero⟩;let an:WV ≃+ (∀o:b1,S->O f->W (p^d o)):={toFun:=fun ψ o s i=>c1 (ψ (s,i)) o,invFun:=fun g si=>c1.symm (fun o=>g o si.1 si.2),left_inv:=fun ψ=>by{funext ⟨s,i⟩;exact c1.symm_apply_apply (ψ (s,i))},right_inv:=fun g=>by{funext o s i;exact r0 (c1.apply_symm_apply _) o},map_add':=fun ψ₁ ψ₂=>by{funext o s i;exact r0 (r7 c1 _ _) o}}
 have cf:∀(r:R) (v:V) (o:b1),c1 (r•v) o=r.val•c1 v o:=by
  intro r v o
  have h1:r•v=r.val•v:=by{conv_lhs=>{rw[<-qm r]};exact ox R r.val v}
  rw[h1,rg];rfl
 have cz:∀(t:Kˣ) (ψ:WV) (o:b1) (s:S) (i:O f),an (fL p N e he t ψ) o s i =∑j:O f,((dv p N e he t).1 i j).val•an ψ o s j:=by
  intro t ψ o s i;change c1 (∑j:O f,(dv p N e he t).1 i j•ψ (s,j)) o=_;rw[rd]
  have ht:∀(s0:qM (O f)) (g:O f->(∀ μ:b1,W (p^d μ))),(∑j∈s0,g j) o=∑j∈s0,g j o:=by
   intro s0 g;induction s0 using mw with
   | empty=>simp
   | insert a s0 ha ih=>rw[mo ha,mo ha,py,ih]
  rw[ht];refine mn rfl fun j _=>cf _ _ o
 let eK:(O f->W p) ≃+ K:=go p N;let cr:=ll (r6 p:WV →+ WV)
 let ca:(b1×S->K) →+ cr:=
  {toFun:=fun g=>
    ⟨an.symm (fun o s i=>(p^(d o-1):W (p^d o))*((eK.symm (g (o,s)) i).val:W (p^d o))),by
     change p•an.symm _=0;apply an.injective;rw[rg,r8,lc];funext o s i;have _:=cb o;change p•((p^(d o-1):W (p^d o))*((eK.symm (g (o,s)) i).val:W (p^d o)))=0;rw[sg,<-ry,<-rG,oq (c0 o)];have e1:(p^d o:W (p^d o))=0:=by{rw[<-oE];exact qo (p^d o)}
     rw[e1,rN]⟩,
   map_zero':=by{apply U;apply an.injective;change an (an.symm _)=an 0;rw[r8,lc];funext o s i;change(p^(d o-1):W (p^d o))*((eK.symm 0 i).val:W (p^d o))=0;rw[r8];simp},map_add':=fun g₁ g₂=>by{apply U;apply an.injective;change an (an.symm _)=an (an.symm _+an.symm _);rw[r7,lc,lc,lc];funext o s i;have _:=cb o;change(p^(d o-1):W (p^d o))*((eK.symm (g₁ (o,s)+g₂ (o,s)) i).val:W (p^d o)) =(p^(d o-1):W (p^d o))*((eK.symm (g₁ (o,s)) i).val:W (p^d o)) +(p^(d o-1):W (p^d o))*((eK.symm (g₂ (o,s)) i).val:W (p^d o));rw[r7,<-sl];set a:=eK.symm (g₁ (o,s)) i;set b:=eK.symm (g₂ (o,s)) i;have cv:eI p (d o) (c0 o) (((a+b).val:W (p^d o))-((a.val:W (p^d o))+(b.val:W (p^d o))))=0:=by{rw[rb,r7,eh,eh,eh,rk]};obtain⟨q,hq⟩:=dN (c0 o) cv;have heq:=eq_add_of_sub_eq' hq;change(p^(d o-1):W (p^d o))*((a+b).val:W (p^d o))=_;rw[heq,sl,<-ry,<-rF,oq (c0 o)];have e1:(p^d o:W (p^d o))=0:=by{rw[<-oE];exact qo (p^d o)};rw[e1,rN,rj]}}
 have cu:nw ca:=by
  constructor;{rw[injective_iff_map_eq_zero];intro g hg;funext ⟨o,s⟩;have _:=cb o;apply eK.symm.injective;change eK.symm (g (o,s))=eK.symm 0;rw[r8];funext i;have h1:=qZ (fun x:cr=>an x.1 o s i) hg;simp only[ca,lu,ZeroHom.coe_mk,lc,ZeroMemClass.coe_zero,r8,Pi.zero_apply] at h1;have cw:(((p^(d o-1)*(eK.symm (g (o,s)) i).val:T)):W (p^d o))=0:=by{rw[oH,oE];exact h1};have hp:p^d o ∣ p^(d o-1)*(eK.symm (g (o,s)) i).val:=(qn _ _).mp cw;have f2:p ∣ (eK.symm (g (o,s)) i).val:=by{have h2:p^(d o-1)*p ∣ p^(d o-1)*(eK.symm (g (o,s)) i).val:=by{rwa[<-rF,oq (c0 o)]};exact(oU (pow_pos cc (d o-1))).mp h2};have h0:((eK.symm (g (o,s)) i).val:W p)=0:=(qn _ _).mpr f2;rwa[qm] at h0}
  {intro x
   have cx:∀(o:b1) (s:S) (i:O f),∃a:W p,(p^(d o-1):W (p^d o))*(a.val:W (p^d o))=an x.1 o s i:=by{intro o s i;have _:=cb o;have f1:p•an x.1 o s i=0:=by{have e0:p•x.1=0:=x.2;have h1:=qZ (fun u=>an u o s i) e0;rwa[rg,r8] at h1};rw[sg] at f1;have cw:((p*(an x.1 o s i).val:T):W (p^d o))=0:=by{rw[oH,qm];exact f1};have hp:p^d o ∣ p*(an x.1 o s i).val:=(qn _ _).mp cw;have hd:p^(d o-1) ∣ (an x.1 o s i).val:=by{have h1:p*p^(d o-1) ∣ p*(an x.1 o s i).val:=by{rwa[<-rG,oq (c0 o)]};exact(oU cc).mp h1};obtain⟨k,hk⟩:=hd;refine⟨(k:W p),?_⟩;have hw:k < p:=by{have h1:p^(d o-1)*k < p^(d o-1)*p:=by{rw[<-hk,<-rF,oq (c0 o)];exact(an x.1 o s i).val_lt};exact pm h1};rw[qp hw];conv_rhs=>{rw[<-qm (an x.1 o s i),hk,oH]};push_cast;rfl}
   refine⟨fun cy=>eK (fun i=>(cx cy.1 cy.2 i).choose),?_⟩;apply U;apply an.injective;change an (an.symm _)=_;rw[lc];funext o s i;rw[lf]
   exact(cx o s i).choose_spec}
 let b0:(b1×S->K) ≃+ cr:=ld ca cu;refine⟨b0.symm,fun t x cy=>?_⟩;have fg:x=ca (b0.symm x):=(b0.apply_symm_apply x).symm;have f0:fL p N e he t x.1∈cr:=by{change p•fL p N e he t x.1=0;have e0:p•x.1=0:=x.2;rw[<-rg,e0,r8]}
 have e2:(⟨fL p N e he t x.1,f0⟩:cr) =b0 (fun hh=>(t:K)^(1:I)*b0.symm x hh):=by
  apply U;apply an.injective;change an (fL p N e he t x.1)=an (an.symm _);rw[lc];funext o s i;have _:=cb o
  have hs:∀j,an x.1 o s j =
    (p^(d o-1):W (p^d o))*((eK.symm (b0.symm x (o,s)) j).val:W (p^d o)):=fun j=>by
   have:=qZ (fun u:cr=>an u.1 o s j) fg;simpa[ca] using this
  rw[cz];simp_rw[hs,sg];have h3:∑j:O f,(((dv p N e he t).1 i j).val:W (p^d o)) *((p^(d o-1):W (p^d o))*((eK.symm (b0.symm x (o,s)) j).val:W (p^d o))) =(p^(d o-1):W (p^d o))*∑j:O f,(((dv p N e he t).1 i j).val:W (p^d o)) *((eK.symm (b0.symm x (o,s)) j).val:W (p^d o)):=by{rw[mC];refine mn rfl fun j _=>by{ring}};rw[h3]
  have cv:eI p (d o) (c0 o) ((∑j:O f,(((dv p N e he t).1 i j).val:W (p^d o)) *((eK.symm (b0.symm x (o,s)) j).val:W (p^d o))) -((eK.symm ((t:K)^(1:I)*b0.symm x (o,s)) i).val:W (p^d o)))=0:=by
   rw[rb,rd,eh];have hm:eK (fun i'=>∑j:O f,fi p N (t:K) i' j*eK.symm (b0.symm x (o,s)) j) =(t:K)^(1:I)*b0.symm x (o,s):=by{rw[gv,lc]};have f1:=r0 (eK.injective (hm.trans (lc eK _).symm)) i;rw[<-f1,rJ]
   refine mn rfl fun j _=>?_
   rw[r9,eh,fm]
   have hr:((((dv p N e he t).1 i j).val:T):W p)=fi p N (t:K) i j:=by
    have hn:=r0 (r0 (gn p N e he t) i) j
    have h1:eI p e he ((dv p N e he t).1 i j) =((((dv p N e he t).1 i j).val:T):W p):=by{conv_lhs=>{rw[<-qm ((dv p N e he t).1 i j),fm]}}
    exact h1.symm.trans hn
   rw[hr]
  obtain⟨q,hq⟩:=dN (c0 o) cv;have heq:=eq_add_of_sub_eq' hq;rw[heq,sl,<-ry,<-rF,oq (c0 o)];have e1:(p^d o:W (p^d o))=0:=by{rw[<-oE];exact qo (p^d o)};rw[e1,rN,rj]
 rw[e2,b0.symm_apply_apply]
lemma iJ(p N e:T)[sv p](hN:1<=N)(he:1<=e){V:Type}[qD V][qR (W (p^e)) V][qL V]:∀v,1<=v->v<=N->∀y:F (B ((fI p N×O (da p N))->V)) (L (B ((fI p N×O (da p N))->V)) (W p)) v,(∀t:(dm p N)ˣ,b5 (lj (fL p N e he t))
   (L (B ((fI p N×O (da p N))->V)) (W p)) v y=y)->
  y=0:=by
 classical
 let WV:=(fI p N×O (da p N))->V;have S:∀x:V,p^e•x=0:=fun x=>by{rw[<-ox (W (p^e)),qo,rn]};obtain⟨b1,b0,d,o,⟨an⟩⟩:=fD p V (fun x=>⟨e,S x⟩);let _:qK b1:=b0;obtain⟨e₁,c1⟩:=i2 p N e he d o an;obtain⟨e₂,c0⟩:=gU p N e he d o an;intro v cc cb y hy
 have c2:∀ ψ:WV,∃k:T,p^k•ψ=0:=fun ψ=>⟨e,by funext si;exact S (ψ si)⟩
 exact fv (V:=WV) (p:=p) (f:=da p N) (dQ p N) (c:=1) (by decide) c2 (fL p N e he) e₁ c1 e₂ c0 (by omega) (by have cf:=fc p N hN;change 1*v < da p N*(p-1);omega) y hy
lemma la(p N e:T)[sv p](hN:1<=N)(he:1<=e){V Z:Type}[qD V][qR (W (p^e)) V][qL V][qD Z][qL Z]{j:T}(hs:1<=j)(hr:j<=N):let an:(dm p N)ˣ->((fa p N->V) →+ (fa p N->V)):=fun t=>
   {toFun:=fun φ x=>
     ∑y:fa p N,gL p N e he (db.mk 0 (dK p N t)) x y•φ y,
    map_zero':=by{funext x;simp},map_add':=fun cy cw=>by{funext x;simp[rp,mu]}}
  let b0:(fa p N->V) →+ V:={toFun:=fun φ=>φ none,map_zero':=rfl,map_add':=fun _ _=>rfl}
  ∀x:fM (fa p N->V) Z p j,(∀t:(dm p N)ˣ,f6 p j (an t) x=x)->
   ∃y:fM V Z p j,f6 p j b0 y=x:=by
 classical
 let K:=dm p N;let f:=da p N;let S:=fI p N;let WV:=(S×O f)->V;have _:qK K:=nl K;have cr:nk K=p^f:=by{rw[<-om];exact nD p f (by have:=dQ p N;omega)};have f0:ou (ol Kˣ) p:=by{rw[om,nm,cr];have h1:1<=p^f:=oB _ _ (Fact.out:p.Prime).pos;have hg:f≠0:=by{have:=dQ p N;omega};have hf:oD (p^f-1) p ∣ 1:=by{have hw:=oQ (p^f-1) p;have ht:=(oP (p^f-1) p).trans (sr p hg);have fg:=oW ht hw;rwa[oS h1] at fg};exact oV hf};intro an b0 x h3;let G₁:=B V×B Z;let G₂:=B WV;let G:=B (fa p N->V)×B Z
 let eG:G ≃* G₁×G₂:=
  {toFun:=fun⟨φ,z⟩=>
    ((oj (φ.toAdd none),z),oj (fun si=>φ.toAdd (some si))),
   invFun:=fun⟨⟨v,z⟩,ψ⟩=>(oj (fun u=>match u with | none=>v.toAdd | some si=>ψ.toAdd si),z),left_inv:=fun⟨φ,z⟩=>by{dsimp only;refine pI ?_ rfl;apply su;funext u;cases u <;> rfl},right_inv:=fun⟨⟨v,z⟩,ψ⟩=>rfl,map_mul':=fun⟨cy,k3⟩ ⟨cw,k2⟩=>rfl}
 let o:Kˣ →* MulAut G₂:=
  {toFun:=fun t=>
    {toFun:=lj (fL p N e he t),invFun:=lj (fL p N e he t⁻¹),left_inv:=fun ψ=>by{apply su;change fL p N e he t⁻¹ (fL p N e he t ψ.toAdd)=_;rw[<-jI,s3,jH]},right_inv:=fun ψ=>by{apply su;change fL p N e he t (fL p N e he t⁻¹ ψ.toAdd)=_;rw[<-jI,s2,jH]},map_mul':=(lj (fL p N e he t)).map_mul'},
   map_one':=by{apply oi;intro ψ;apply su;exact jH p N e he ψ.toAdd},map_mul':=fun t₁ t₂=>by{apply oi;intro ψ;apply su;exact jI p N e he t₁ t₂ ψ.toAdd}}
 have c1:∀(t:Kˣ) (g:G₁×G₂),od (lj (an t)) (oc (B Z)) (eG.symm g) =eG.symm (od (oc G₁) (o t).toMonoidHom g):=by
  intro t ⟨⟨v,z⟩,ψ⟩;refine pI ?_ rfl;apply su;funext u
  cases u with
  | none=>
   change ∑y:fa p N,gL p N e he (db.mk 0 (dK p N t)) none y•(match y with | none=>v.toAdd | some si=>ψ.toAdd si)=v.toAdd;rw[mr (none:fa p N)];{rw[gK];simp}
   {intro y _ hy;cases y with
    | none=>exact rZ rfl hy
    | some si=>rw[gK];simp}
   {intro hm;exact rZ (mq _) hm}
  | some si=>
   rcases si with ⟨s,i⟩;change ∑y:fa p N,gL p N e he (db.mk 0 (dK p N t)) (some (s,i)) y•(match y with | none=>v.toAdd | some tj=>ψ.toAdd tj) =∑j:O f,(dv p N e he t).1 i j•ψ.toAdd (s,j);have c2:∑y:fa p N,gL p N e he (db.mk 0 (dK p N t)) (some (s,i)) y•(match y with | none=>v.toAdd | some tj=>ψ.toAdd tj) =gL p N e he (db.mk 0 (dK p N t)) (some (s,i)) none•v.toAdd +∑tj:S×O f,gL p N e he (db.mk 0 (dK p N t)) (some (s,i)) (some tj)•ψ.toAdd tj:=Fintype.sum_option _;rw[c2,gK,rn,ri,ns];rw[mr s]
   {refine mn rfl fun j _=>?_
    have e1:gL p N e he (db.mk 0 (dK p N t)) (some (s,i)) (some (s,j)) =(dv p N e he t).1 i j:=by{rw[gK];exact rW rfl}
    rw[e1]}
   {intro s' _ hne
    refine mz fun j _=>?_
    have e1:gL p N e he (db.mk 0 (dK p N t)) (some (s,i)) (some (s',j))=0:=by{rw[gK];exact rX (Ne.symm hne)}
    rw[e1,rn]}
   {intro hm;exact rZ (mq _) hm}
 let x':F (G₁×G₂) (L (G₁×G₂) (Tp p)) j:=b5 eG.symm.toMonoidHom (sw G p) j x.1;have c0:∀t:Kˣ,b5 (od (oc G₁) (o t).toMonoidHom) (L (G₁×G₂) (Tp p)) j x'=x':=by{intro t;have e0:b5 (od (oc G₁) (o t).toMonoidHom) (L (G₁×G₂) (Tp p)) j x' =b5 eG.symm.toMonoidHom (sw G p) j (f6 p j (an t) x).1:=by{obtain⟨cx,e2⟩:=aN x.1;dsimp only[x'];change b5 (od (oc G₁) (o t).toMonoidHom) (L (G₁×G₂) (Tp p)) j (b5 eG.symm.toMonoidHom (sw G p) j x.1) =b5 eG.symm.toMonoidHom (sw G p) j (b5 (od (lj (an t)) (oc (B Z))) (sw G p) j x.1);rw[<-e2];change bw _=bw _;apply qZ bw;apply U;funext u;let cf:(O j->G)->Tp p:=cx.1;change cf _=cf _;exact qZ cf (funext fun r=>(c1 t (u r)).symm)};rw[e0,h3 t]};have f2:∀v,1<=v->v<=j->∀y:F G₂ (L G₂ (W p)) v,(∀t:Kˣ,b5 (o t).toMonoidHom (L G₂ (W p)) v y=y)->y=0:=fun v hn hl y hy=>iJ p N e hN he v hn (hl.trans hr) y hy;obtain⟨a,ha⟩:=gB f0 o hs f2 x' c0;have b1:b5 (od (lj b0) (oc (B Z))) (L G₁ (Tp p)) j a=x.1:=by{have cc:b5 eG.toMonoidHom (L (G₁×G₂) (Tp p)) j (b5 (ob G₁ G₂) (L G₁ (Tp p)) j a) =b5 (od (lj b0) (oc (B Z))) (L G₁ (Tp p)) j a:=by{obtain⟨ca,rfl⟩:=aN a;rfl};have cb:b5 eG.toMonoidHom (L (G₁×G₂) (Tp p)) j x'=x.1:=by{obtain⟨cx,e2⟩:=aN x.1;dsimp only[x'];rw[<-e2];apply qZ bw;apply U;funext u;let cf:(O j->G)->Tp p:=cx.1;exact qZ cf (funext fun r=>eG.symm_apply_apply (u r))};rw[<-cc,ha,cb]};have cu:a∈fM V Z p j:=by{change b5 (og (B V) (B Z)) (L G₁ (Tp p)) j a=0;have hd:b5 (og (B V) (B Z)) (L G₁ (Tp p)) j a =b5 (og (B (fa p N->V)) (B Z)) (sw G p) j (b5 (od (lj b0) (oc (B Z))) (L G₁ (Tp p)) j a):=by{obtain⟨ca,rfl⟩:=aN a;rfl};rw[hd,b1];exact x.2};exact⟨⟨a,cu⟩,U b1⟩
abbrev l9(p N:T)[sv p](k:O N):Type:=
 {i:O N // i≠k}->fa p N
abbrev k5(p N:T)[sv p](k:O N)(Y:Type):Type:=l9 p N k->Y
lemma ap{G:Type}[J G]{o S:ds G}(f g:d6 o S)(v:T)(z:F G o v):b7 ({a:=f.a+g.a,ms:=fun h m=>by{change f.a (o.s h m)+g.a (o.s h m) =S.s h (f.a m+g.a m);rw[f.ms,g.ms,S.sa]}}:d6 o S) v z =
  b7 f v z+b7 g v z:=by
 obtain⟨cz,rfl⟩:=aN z;change bw _=bw _+bw _;rw[<-r7];exact qZ bw (U (funext fun _=>rfl))
def ey(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](a:T)(ha:a<=N)(g:O a->db p N e he):eu p N Y →+ eu p N Y where
 toFun:=dj p N e he a ha g
 map_zero':=gX p N e he a ha g
 map_add':=h9 p N e he a ha g
lemma f3(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](a:T)(ha:a<=N):ey p N e he (Y:=Y) a ha 1=lk (eu p N Y):=by{apply li;intro φ;funext x;exact r0 (fR p N e he a ha φ) x}
lemma f4(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](a:T)(ha:a<=N)(g₁ g₂:O a->db p N e he):ey p N e he (Y:=Y) a ha (g₁*g₂) =
  (ey p N e he a ha g₁).comp (ey p N e he a ha g₂):=by
 apply li;intro φ;funext x;exact r0 (gr p N e he a ha g₁ g₂ φ) x
lemma d6.ext_toAdd{G:Type}[J G]{S o:ds G}{f g:d6 S o}(h:f.a=g.a):f=g:=by{cases f;cases g;simp only[mk.injEq];exact h}
lemma eb{S o Z:Type}[qD S][qD o][qD Z]{p j:T}[sv p]{f g:S →+ o}(h:f=g)(x:fM o Z p j):f6 p j f x=f6 p j g x:=by rw[h]
def ex(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](k:O N)(g:db p N e he):eu p N Y →+ eu p N Y where
 toFun:=dA p N e he k g
 map_zero':=i5 p N e he k g
 map_add':=iz p N e he k g
def g7(p N e:T)[sv p](he:1<=e){Y Z:Type}[qD Y][qR (W (p^e)) Y][qL Y][qD Z][qL Z](j a:T)(ha:a+1<=N)(g:db p N e he):d6 (hI (O a->db p N e he) (P:=eu p N Y)
    (ey p N e he a (by omega))
    (f3 p N e he a (by omega))
    (f4 p N e he a (by omega)) Z p j)
   (hI (O a->db p N e he) (P:=eu p N Y) (ey p N e he a (by omega)) (f3 p N e he a (by omega))
    (f4 p N e he a (by omega)) Z p j) where
 a:=f6 p j (ex p N e he ⟨a,by omega⟩ g)
 ms:=fun b m=>by
  let f1:eu p N Y →+ eu p N Y:=ex p N e he ⟨a,by omega⟩ g
  let S:eu p N Y →+ eu p N Y:=ey p N e he a (by omega) b⁻¹;let m':fM (eu p N Y) Z p j:=m
  have o:S.comp f1=f1.comp S:=by
   apply li;intro φ;funext u
   exact r0 (gy p N e he (by omega) b⁻¹ (k:=⟨a,by omega⟩) rI g φ) u
  exact(el p j S f1 m').symm.trans ((eb o m').trans (el p j f1 S m'))
lemma j4(p N e:T)[sv p](hN:1<=N)(he:1<=e){Y Z:Type}[qD Y][qR (W (p^e)) Y][qL Y][qD Z][qL Z]{j:T}(cy:1<=j)(cx:j<=N)(k:O N)(S:fM (eu p N Y) Z p j)(c0:∀t:(dm p N)ˣ,f6 p j (ex p N e he k (db.mk 0 (dK p N t))) S=S):let π:eu p N Y →+ k5 p N k Y:=
   {toFun:=fun φ r=>φ (fun i=>if h:i=k then none else r ⟨i,h⟩),map_zero':=rfl,map_add':=fun _ _=>rfl}
  let an:k5 p N k Y →+ eu p N Y:={toFun:=fun w x=>if x k=none then w (fun i=>x i.1) else 0,map_zero':=by{funext x;split_ifs <;> rfl},map_add':=fun w₁ w₂=>by{funext x;change(if x k=none then w₁ _+w₂ _ else 0) =(if x k=none then w₁ _ else 0)+(if x k=none then w₂ _ else 0);split_ifs <;> simp}}
  f6 p j π (f6 p j an S)=S:=by
 classical
 let K:=dm p N;let V:=k5 p N k Y;intro π an
 let o:eu p N Y ≃+ (fa p N->V):={toFun:=fun φ u r=>φ (fun i=>if h:i=k then u else r ⟨i,h⟩),invFun:=fun ψ x=>ψ (x k) (fun i=>x i.1),left_inv:=fun φ=>by{funext x;refine qZ φ (funext fun i=>?_);by_cases cv:i=k;{subst cv;simp};{simp[cv]}},right_inv:=fun ψ=>by{funext u r;have h1:(fun i:O N=>if h:i=k then u else r ⟨i,h⟩) k=u:=by{simp};have h2:(fun i:{j:O N // j≠k}=> (fun j:O N=>if h:j=k then u else r ⟨j,h⟩) i.1)=r:=by{funext ⟨j,hj⟩;simp[hj]};change ψ ((fun i:O N=>if h:i=k then u else r ⟨i,h⟩) k) (fun i=>(fun j:O N=>if h:j=k then u else r ⟨j,h⟩) i.1)=ψ u r;rw[h1,h2]},map_add':=fun _ _=>rfl}
 let b0:Kˣ->((fa p N->V) →+ (fa p N->V)):=fun t=>{toFun:=fun ψ u=>∑y:fa p N,gL p N e he (db.mk 0 (dK p N t)) u y•ψ y,map_zero':=by{funext u;simp},map_add':=fun ψ₁ ψ₂=>by{funext u;simp[rp,mu]}};let cf:(fa p N->V) →+ V:={toFun:=fun ψ=>ψ none,map_zero':=rfl,map_add':=fun _ _=>rfl};let m':fM (fa p N->V) Z p j:=f6 p j o.symm.toAddMonoidHom S
 have b1:∀t:Kˣ,f6 p j (b0 t) m'=m':=by
  intro t;dsimp only[m']
  have cc:o.symm.toAddMonoidHom.comp (b0 t) =(ex p N e he k (db.mk 0 (dK p N t))).comp o.symm.toAddMonoidHom:=by
   apply li;intro ψ;funext x;change(∑y:fa p N,gL p N e he (db.mk 0 (dK p N t)) (x k) y•ψ y) (fun i=>x i.1) =∑y:fa p N,gL p N e he (db.mk 0 (dK p N t)) (x k) y•ψ (nx x k y k) (fun i=>nx x k y i.1)
   have cw:∀(s0:qM (fa p N)) (g:fa p N->V),(∑y∈s0,g y) (fun i=>x i.1)=∑y∈s0,g y (fun i=>x i.1):=by
    intro s0 g;induction s0 using mw with
    | empty=>rfl
    | insert a s0 ha ih=>rw[mo ha,mo ha,py,ih]
   rw[cw]
   refine mn rfl fun y _=>?_
   rw[nz];have cb:(fun i:{i:O N // i≠k}=>nx x k y i.1)=fun i=>x i.1:=by{funext ⟨i,hi⟩;exact ny hi y x};rw[cb];rfl
  exact(el p j o.symm.toAddMonoidHom (b0 t) S).symm.trans ((eb cc S).trans ((el p j _ o.symm.toAddMonoidHom S).trans (qZ (f6 p j o.symm.toAddMonoidHom) (c0 t))))
 obtain⟨u,hu⟩:=la p N e hN he cy cx m' b1;have ca:f6 p j π u=S:=by{have h1:π=cf.comp o.toAddMonoidHom:=by{apply li;intro φ;funext r;rfl};rw[h1,el,hu];dsimp only[m'];have hid:o.symm.toAddMonoidHom.comp o.toAddMonoidHom=lk (eu p N Y):=by{apply li;intro φ;funext x;exact r0 (o.symm_apply_apply φ) x};exact(el p j o.symm.toAddMonoidHom o.toAddMonoidHom S).symm.trans ((eb hid S).trans (jw p j S))}
 have c2:π.comp an=lk V:=by
  apply li;intro w;funext r
  change(if (fun i=>if h:i=k then none else r ⟨i,h⟩) k=none then
   w (fun i=>(fun j=>if h:j=k then none else r ⟨j,h⟩) i.1) else 0)=w r
  dsimp only;rw[rW (rU rfl)];exact qZ w (funext fun i=>rV i.2)
 rw[<-ca];exact qZ (f6 p j π) ((el p j π an u).symm.trans ((eb c2 u).trans (jw p j u)))
lemma iO(p N e:T)[sv p](hN:1<=N)(he:1<=e){Y Z:Type}[qD Y][qR (W (p^e)) Y][qL Y][qD Z][qL Z]{j:T}(th:1<=j)(tg:j<=N)(a:T)(ha:a+1<=N)(v:T)(cu:T)(hd:∀(x:fM (eu p N Y) Z p j),(cu*ol (dm p N)ˣ)•x=x)(z:F (O a->db p N e he)
   (hI (O a->db p N e he) (P:=eu p N Y) (ey p N e he a (by omega)) (f3 p N e he a (by omega)) (f4 p N e he a (by omega)) Z p j) v)
  (hz_fix:∀g:db p N e he,b7 (g7 p N e he (Y:=Y) (Z:=Z) j a ha g) v z=z) :
  z=0:=by
 classical
 let K:=dm p N;let o:=db p N e he;let Aa:=O a->o
 let k:O N:=⟨a,by omega⟩
 have _:qK K:=nl K;have m1:nk Kˣ=ol Kˣ:=(om).symm;let S:=ey p N e he (Y:=Y) a (by omega);let b1:ds Aa:=hI Aa (P:=eu p N Y) S (f3 p N e he a (by omega)) (f4 p N e he a (by omega)) Z p j;let cb:o->d6 b1 b1:=g7 p N e he j a ha;let V:=k5 p N k Y;let π:eu p N Y →+ V:={toFun:=fun φ r=>φ (fun i=>if h:i=k then none else r ⟨i,h⟩),map_zero':=rfl,map_add':=fun _ _=>rfl};let an:V →+ eu p N Y:={toFun:=fun w x=>if x k=none then w (fun i=>x i.1) else 0,map_zero':=by{funext x;split_ifs <;> rfl},map_add':=fun w₁ w₂=>by{funext x;change(if x k=none then w₁ _+w₂ _ else 0) =(if x k=none then w₁ _ else 0)+(if x k=none then w₂ _ else 0);split_ifs <;> simp}};let c0:fa p N:=some (1,⟨0,dQ p N⟩);let ι:V →+ eu p N Y:={toFun:=fun w x=>if x k=c0 then w (fun i=>x i.1) else 0,map_zero':=by{funext x;split_ifs <;> rfl},map_add':=fun w₁ w₂=>by{funext x;change(if x k=c0 then w₁ _+w₂ _ else 0) =(if x k=c0 then w₁ _ else 0)+(if x k=c0 then w₂ _ else 0);split_ifs <;> simp}}
 have k3:∀(b:Aa) (φ:eu p N Y),π (S b φ)=π (S b (an (π φ))):=by
  have t9:∀(m:T) (hm:m<=a) (b:O m->o) (hg hf:eu p N Y) (u:fa p N),(∀x:ke p N,x k=u->hg x=hf x)->∀x:ke p N,x k=u->dj p N e he m (by omega) b hg x=dj p N e he m (by omega) b hf x:=by
   intro m hm b hg hf u sj
   induction m with
   | zero=>exact sj
   | succ m k2=>
    intro x c1;dsimp only[dj];simp only[dA]
    refine mn rfl fun y _=>?_
    congr 1;apply k2 (by omega) _
    have hne:(⟨m,by omega⟩:O N)≠k:=fun h=>by{have hv:m=a:=qZ m9 h;omega}
    rw[ny hne.symm];exact c1
  intro b φ;funext r;apply t9 a rI b φ (an (π φ)) none;{intro x c1;change φ x=if x k=none then φ (fun i=>if h:i=k then none else x i) else 0;rw[rW c1];congr 1;funext i;by_cases cy:i=k;{rw[rU cy,cy,c1]};{rw[rV cy]}};{simp}
 have cv:∀(b:Aa) (w:V),S b (an w)=an (π (S b (an w))):=by
  have hn:∀(m:T) (hm:m<=a) (b:O m->o) (φ:eu p N Y) (u:fa p N),(∀x:ke p N,x k≠u->φ x=0)->∀x:ke p N,x k≠u->dj p N e he m (by omega) b φ x=0:=by
   intro m hm b φ u h0
   induction m with
   | zero=>exact h0
   | succ m k2=>
    intro x c1;dsimp only[dj];simp only[dA]
    refine mz fun y _=>?_
    have hne:(⟨m,by omega⟩:O N)≠k:=fun h=>by{have hv:m=a:=qZ m9 h;omega}
    rw[k2 (by omega) _ _ (by rw[ny hne.symm];exact c1),ro]
  intro b w;funext x;by_cases c1:x k=none;{change S b (an w) x=if x k=none then S b (an w) (fun i=>if h:i=k then none else x i) else 0;rw[rW c1];refine qZ (S b (an w)) (funext fun i=>?_);by_cases cy:i=k;{rw[rU cy,cy,c1]};{rw[rV cy]}};{change S b (an w) x=if x k=none then _ else 0;rw[rX c1];exact hn a rI b (an w) none (fun y hy=>rX hy) x c1}
 have lm:∀(b:Aa) (w:V),S b (ι w)=ι (π (S b (an w))):=by
  have r2:∀(m:T) (hm:m<=a) (b:O m->o) (w:V) (x:ke p N),dj p N e he m (by omega) b (ι w) x =if x k=c0 then dj p N e he m (by omega) b (an w) (nx x k none) else 0:=by
   intro m hm b w
   induction m with
   | zero=>
    intro x;dsimp only[dj];by_cases c1:x k=c0;{rw[rW c1];change(if x k=c0 then w (fun i=>x i.1) else 0) =if nx x k none k=none then w (fun i=>nx x k none i.1) else 0;rw[rW c1,nz,rW rfl];congr 1;funext i;exact(ny i.2 none x).symm};{rw[rX c1];exact rX c1}
   | succ m k2=>
    intro x;dsimp only[dj];simp only[dA]
    have e0:(⟨m,by omega⟩:O N)≠k:=fun h=>by{have hv:m=a:=qZ m9 h;omega}
    by_cases c1:x k=c0
    {rw[rW c1,ny e0]
     refine mn rfl fun y _=>?_
     congr 1
     rw[k2 (by omega),ny e0.symm,rW c1,nA e0]}
    {rw[rX c1]
     refine mz fun y _=>?_
     rw[k2 (by omega),ny e0.symm,rX c1,ro]}
  intro b w;funext x;change dj p N e he a (by omega) b (ι w) x=_;rw[r2 a rI b w x];by_cases c1:x k=c0;{rw[rW c1];change S b (an w) (nx x k none) =if x k=c0 then S b (an w) (fun i=>if h:i=k then none else x i) else 0;rw[rW c1];refine qZ (S b (an w)) (funext fun i=>?_);by_cases cy:i=k;{rw[rU cy,cy,nz]};{rw[rV cy,ny cy]}};{rw[rX c1];exact(rX c1).symm}
 let cc:Aa->(V →+ V):=fun b=>π.comp ((S b).comp an)
 have hp:cc 1=lk V:=by
  apply li;intro w;funext r;change(S 1 (an w)) (fun i=>if h:i=k then none else r ⟨i,h⟩)=w r;rw[show S 1 (an w)=an w from fR p N e he a (by omega) (an w)]
  change(if (fun i=>if h:i=k then none else r ⟨i,h⟩) k=none then
   w (fun i=>(fun j=>if h:j=k then none else r ⟨j,h⟩) i.1) else 0)=w r
  dsimp only;rw[rW (rU rfl)];exact qZ w (funext fun i=>rV i.2)
 have hr:∀f2 e2:Aa,cc (f2*e2)=(cc f2).comp (cc e2):=by{intro f2 e2;apply li;intro w;funext r;change π (S (f2*e2) (an w)) r=π (S f2 (an (π (S e2 (an w))))) r;rw[<-cv e2 w];exact r0 (qZ π (gr p N e he a (by omega) f2 e2 (an w))) r};let MV:ds Aa:=hI Aa (P:=V) cc hp hr Z p j;let cf:d6 MV b1:={a:=f6 p j π,ms:=fun b m=>by{let m':fM V Z p j:=m;have cr:(cc b⁻¹).comp π=π.comp (S b⁻¹):=by{apply li;intro φ;funext r;exact(r0 (k3 b⁻¹ φ) r).symm};exact(el p j (cc b⁻¹) π m').symm.trans ((eb cr m').trans (el p j π (S b⁻¹) m'))}};let cx:d6 b1 MV:={a:=f6 p j an,ms:=fun b m=>by{let m':fM (eu p N Y) Z p j:=m;have cr:(S b⁻¹).comp an=an.comp (cc b⁻¹):=by{apply li;intro w;funext x;exact r0 (cv b⁻¹ w) x};exact(el p j (S b⁻¹) an m').symm.trans ((eb cr m').trans (el p j an (cc b⁻¹) m'))}};let fg:d6 b1 MV:={a:=f6 p j ι,ms:=fun b m=>by{let m':fM (eu p N Y) Z p j:=m;have cr:(S b⁻¹).comp ι=ι.comp (cc b⁻¹):=by{apply li;intro w;funext x;exact r0 (lm b⁻¹ w) x};exact(el p j (S b⁻¹) ι m').symm.trans ((eb cr m').trans (el p j ι (cc b⁻¹) m'))}};let b0:Kˣ->d6 b1 b1:=fun t=>cb (db.mk 0 (dK p N t))
 let c2:d6 b1 b1:=
  {a:=
    {toFun:=fun m=>cu•∑t:Kˣ,(b0 t).a m,map_zero':=by{simp},map_add':=fun t0 m₂=>by{simp[mu,rp]}},
   ms:=fun b m=>by{change cu•∑t:Kˣ,(b0 t).a (b1.s b m) =b1.s b (cu•∑t:Kˣ,(b0 t).a m);rw[ds.smul_nsmul,ds.smul_sum];congr 1;refine mn rfl fun t _=>(b0 t).ms b m}}
 have sc:b7 c2 v z=z:=by
  have h3:∀(s:qM Kˣ) (h:d6 b1 b1),(∀m,h.a m=∑t∈s,(b0 t).a m)->b7 h v z=∑t∈s,b7 (b0 t) v z:=by
   intro s
   induction s using mw with
   | empty=>
    intro h hh;simp only[mZ] at hh ⊢;obtain⟨cz,qc⟩:=aN z;rw[<-qc,<-r8 (bw:dW _ v →+ _)];apply qZ bw;apply U;funext u;exact hh (cz.1 u)
   | insert hs s p1 ih=>
    intro h hh
    let e1:d6 b1 b1:=
     {a:=
       {toFun:=fun m=>∑t∈s,(b0 t).a m,map_zero':=by{simp},map_add':=fun t0 m₂=>by{simp[mu]}},
      ms:=fun b m=>by{change ∑t∈s,(b0 t).a (b1.s b m) =b1.s b (∑t∈s,(b0 t).a m);rw[ds.smul_sum];exact mn rfl fun t _=>(b0 t).ms b m}}
    have tj:h=({a:=(b0 hs).a+e1.a,ms:=fun b m=>by{change(b0 hs).a (b1.s b m) +e1.a (b1.s b m) =b1.s b ((b0 hs).a m+e1.a m);rw[(b0 hs).ms,e1.ms,ds.sa]}} :d6 b1 b1):=d6.ext_toAdd (li fun m=>(hh m).trans (mo p1));rw[tj,ap,mo p1,ih e1 (fun _=>rfl)]
  let ht:d6 b1 b1:=
   {a:=
     {toFun:=fun m=>∑t:Kˣ,(b0 t).a m,map_zero':=by{simp},map_add':=fun t0 m₂=>by{simp[mu]}},
    ms:=fun b m=>by{change ∑t:Kˣ,(b0 t).a (b1.s b m) =b1.s b (∑t:Kˣ,(b0 t).a m);rw[ds.smul_sum];exact mn rfl fun t _=>(b0 t).ms b m}}
  have t1:∀(n:T) (c:dW (d1 Aa b1) v) (u:O v->Aa),(n•c).1 u=n•c.1 u:=by
   intro n c u;induction n with
   | zero=>simp;rfl
   | succ n td=>rw[rv,rv];exact qZ (· + c.1 u) td
  have tf:b7 c2 v z=cu•b7 ht v z:=by{obtain⟨cz,qc⟩:=aN z;rw[<-qc];change bw _=cu•bw _;rw[<-rg (bw:dW (d1 Aa b1) v →+ _)];apply qZ bw;apply U;funext u;rw[t1];rfl};rw[tf,h3 mA ht (fun _=>rfl)];have s0:∀t:Kˣ,b7 (b0 t) v z=z:=fun t=>hz_fix (db.mk 0 (dK p N t));simp_rw[s0];rw[mJ,mI,m1,<-ru];obtain⟨cz,qc⟩:=aN z;rw[<-qc,<-rg (bw:dW (d1 Aa b1) v →+ _)];apply qZ bw;apply U;funext u;rw[t1];exact hd (cz.1 u)
 have p2:∀m:b1.c,cf.a (cx.a (c2.a m))=c2.a m:=by
  intro m;let m2:fM (eu p N Y) Z p j:=c2.a m
  have r3:∀t:Kˣ,f6 p j (ex p N e he k (db.mk 0 (dK p N t))) m2=m2:=by
   intro t;change(b0 t).a (cu•∑s:Kˣ,(b0 s).a m) =cu•∑s:Kˣ,(b0 s).a m;rw[rg,rd]
   refine qZ (cu•·) ?_
   have cr:∀s:Kˣ,(b0 t).a ((b0 s).a m) =(b0 (s*t)).a m:=by
    intro s;let m0:fM (eu p N Y) Z p j:=m
    have tk:(ex p N e he (Y:=Y) k (db.mk 0 (dK p N s))).comp (ex p N e he k (db.mk 0 (dK p N t))) =
      ex p N e he k (db.mk 0 (dK p N (s*t))):=by
     apply li;intro φ;funext x;change dA p N e he k (db.mk 0 (dK p N s)) (dA p N e he k (db.mk 0 (dK p N t)) φ) x =dA p N e he k (db.mk 0 (dK p N (s*t))) φ x;rw[<-ju]
     have t4:db.mk (he:=he) 0 (dK p N s)*db.mk 0 (dK p N t) =
       db.mk 0 (dK p N (s*t)):=by
      rw[db.ext_iff]
      exact⟨by simp[fb],(r9 (dK p N) s t).symm⟩
     rw[t4]
    exact(el p j _ _ m0).symm.trans (eb tk m0)
   simp_rw[cr];exact lN (lP t) (fun s:Kˣ=>(b0 s).a m)
  exact j4 p N e hN he th tg k m2 r3
 let w:F Aa MV v:=b7 (cx.comp c2) v z;have hl:b7 cf v w=z:=by{dsimp only[w];rw[<-ln,<-aJ];have pz:cf.comp (cx.comp c2)=c2:=d6.ext_toAdd (li fun m=>p2 m);rw[pz,sc]};let hw:ea p N e:=fun s i=>if s=1/\i=⟨0,dQ p N⟩ then 1 else 0;let ca:o:=db.mk hw 1;have t3:π.comp ι=0:=by{apply li;intro w;funext r;change(if (fun i=>if h:i=k then none else r ⟨i,h⟩) k=c0 then _ else 0)=0;simp[c0]}
 have r1:π.comp ((ex p N e he k ca).comp ι)=lk V:=by{apply li;intro w;funext r;let x0:ke p N:=fun i=>if h:i=k then none else r ⟨i,h⟩;change ∑y:fa p N,gL p N e he ca (x0 k) y•ι w (nx x0 k y)=w r;have t7:x0 k=none:=by{simp[x0]};rw[t7,mr c0];{rw[kC];have t8:hw 1 ⟨0,dQ p N⟩=1:=by{simp[hw]};change hw 1 ⟨0,dQ p N⟩•(if nx x0 k c0 k=c0 then w (fun i=>nx x0 k c0 i.1) else 0)=w r;rw[t8,rq,nz,rW rfl];congr 1;funext ⟨j,hj⟩;rw[ny hj];simp[x0,hj]};{intro y _ hy;change gL p N e he ca none y•(if nx x0 k y k=c0 then _ else 0)=0;rw[nz,rX hy,ro]};{intro hm;exact rZ (mq _) hm}}
 have t6:b7 fg v (b7 cf v w)=0:=by{rw[<-ln,<-aJ];have hn:∀m,(fg.comp cf).a m=0:=fun m=>by{let m':fM V Z p j:=m;exact(el p j π ι m').symm.trans ((eb t3 m').trans (kH p j m'))};obtain⟨cw,ti⟩:=aN w;rw[<-ti,<-r8 (bw:dW _ v →+ _)];apply qZ bw;apply U;funext u;exact hn (cw.1 u)};have te:w=0:=by{have h1:b7 fg v (b7 (cb ca) v (b7 cf v w))=w:=by{rw[<-ln,<-aJ,<-ln,<-aJ];have hid:(fg.comp (cb ca)).comp cf=bq MV:=d6.ext_toAdd (li fun m=>by{let m':fM V Z p j:=m;let t2:=ex p N e he (Y:=Y) k ca;exact(qZ (f6 p j ι) (el p j π t2 m').symm).trans ((el p j (π.comp t2) ι m').symm.trans ((eb (by rw[AddMonoidHom.comp_assoc];exact r1) m').trans (jw p j m')))});rw[hid,aS];rfl};rw[<-h1,hl,hz_fix ca,<-hl,t6]};rw[<-hl,te,r8]
lemma jB(p N e:T)[sv p](hN:1<=N)(he:1<=e){Y Z:Type}[qD Y][qR (W (p^e)) Y][qL Y][qD Z][qL Z]{j:T}(t1:1<=j)(t0:j<=N):∀(a:T) (ha:a<=N) (i:T),i < a->qC (F (O a->db p N e he)
    (hI (O a->db p N e he) (P:=eu p N Y) (ey p N e he (Y:=Y) a ha) (f3 p N e he (Y:=Y) a ha) (f4 p N e he (Y:=Y) a ha)
     Z p j) i):=by
 classical
 let K:=dm p N;let f:=da p N;let o:=db p N e he;have _:qK K:=nl K;have _:qS (p^e):=⟨sh e (Fact.out:p.Prime).ne_zero⟩;have hs:nk K=p^f:=by{rw[<-om];exact nD p f (by have:=dQ p N;omega)};have k2:ou (ol Kˣ) p:=by{rw[om,nm,hs];have h1:1<=p^f:=oB _ _ (Fact.out:p.Prime).pos;have qc:f≠0:=by{have:=dQ p N;omega};have pz:oD (p^f-1) p ∣ 1:=by{have t3:=oQ (p^f-1) p;have t2:=(oP (p^f-1) p).trans (sr p qc);have m2:=oW t2 t3;rwa[oS h1] at m2};exact oV pz};obtain⟨r2,p2⟩:=j.exists_eq_succ_of_ne_zero (by omega);have f0:∃E:T,∀x:fM (eu p N Y) Z p j,p^E•x=0:=by{obtain⟨_,E,hE⟩:=a8 (G:=B (eu p N Y)×B Z) p r2;refine⟨E,fun x=>U ?_⟩;subst p2;exact hE x.1};obtain⟨E,cr⟩:=f0;have hp:ou (ol Kˣ) (p^E):=k2.pow_right E;have _:qS (p^E):=⟨sh E (Fact.out:p.Prime).ne_zero⟩;let cw:(W (p^E))ˣ:=ZMod.unitOfCoprime (ol Kˣ) hp;let c2:T:=(cw⁻¹:(W (p^E))ˣ).val.val;have e1:(c2*ol Kˣ)%(p^E)=1%(p^E):=by{have lm:((c2*ol Kˣ:T):W (p^E))=1:=by{rw[oH];have h1:(c2:W (p^E))=((cw⁻¹:(W (p^E))ˣ):W (p^E)):=qm _;have h2:((ol Kˣ:T):W (p^E))=(cw:W (p^E)):=rfl;rw[h1,h2,<-qi,s3,qh]};have ht:=qZ qy lm;rw[qw] at ht;have t5:(1:W (p^E)).val=1%p^E:=by{rw[<-oz,qw]};exact ht.trans t5}
 have cc:∀(x:fM (eu p N Y) Z p j),(c2*ol Kˣ)•x=x:=by{intro x;have hd:=oJ (c2*ol Kˣ) (p^E);rw[e1,rz (p^E)] at hd;by_cases r1:E=0;{subst r1;have sc:x=0:=by{simpa using cr x};rw[sc,ro]};{have hgt:1 < p^E:=st (Fact.out:p.Prime).one_lt r1;rw[oy hgt] at hd;rw[<-hd,rt,ru,cr x,ro,ri,rs]}}
 intro a
 induction a with
 | zero=>intro _ i hi;omega
 | succ a ih=>
  intro ha i hi
  let k:O N:=⟨a,by omega⟩
  let Aa:=O a->o;let f1:=O (a+1)->o;let c0:=ey p N e he (Y:=Y) a (by omega);let an:=ey p N e he (Y:=Y) (a+1) ha;let Ma:ds Aa:=hI Aa (P:=eu p N Y) c0 (f3 p N e he a (by omega)) (f4 p N e he a (by omega)) Z p j;let b1:ds f1:=hI f1 (P:=eu p N Y) an (f3 p N e he (a+1) ha) (f4 p N e he (a+1) ha) Z p j;let b0:Aa →* f1:={toFun:=fun g r=>if h:r.1 < a then g ⟨r.1,h⟩ else 1,map_one':=by{funext r;split_ifs <;> rfl},map_mul':=fun g₁ g₂=>by{funext r;change(if h:r.1 < a then g₁ ⟨r.1,h⟩*g₂ ⟨r.1,h⟩ else 1) =(if h:r.1 < a then g₁ ⟨r.1,h⟩ else 1)*(if h:r.1 < a then g₂ ⟨r.1,h⟩ else 1);split_ifs <;> simp}}
  let hn:f1 →* o:={toFun:=fun g=>g ⟨a,by omega⟩,map_one':=rfl,map_mul':=fun _ _=>rfl}
  let S:de Aa f1 o:=
   {ι:=b0,ρ:=hn,
    ι_inj:=fun g₁ g₂ h=>by
     funext r
     have hr:=r0 h ⟨r.1,by omega⟩
     simpa[b0,r.2] using hr,
    ρ_surj:=fun g=>⟨fun r=>if r.1=a then g else 1,by simp[hn]⟩,
    exact:=fun g=>by
     constructor
     {intro hg
      refine⟨fun r=>g ⟨r.1,by omega⟩,?_⟩
      funext r;by_cases hr:r.1 < a;{simp[b0,hr]}
      {have so:r=⟨a,by omega⟩:=lU (show r.1=a by have:=r.2;omega)
       rw[so]
       change(if h:a < a then _ else 1)=g ⟨a,by omega⟩
       rw[rV (rY a)]
       exact hg.symm}}
     {rintro⟨t7,rfl⟩;simp[hn,b0]}}
  have cf:∀g:Aa,an (b0 g)=c0 g:=by
   intro g;apply li;intro φ;funext x
   change dA p N e he k (b0 g ⟨a,by omega⟩)
    (dj p N e he a (by omega) (fun r=>b0 g ⟨r.1,by omega⟩) φ) x =
    dj p N e he a (by omega) g φ x
   have e0:b0 g ⟨a,by omega⟩=1:=by simp[b0]
   have f2:(fun r:O a=>b0 g ⟨r.1,by omega⟩)=g:=by{funext r;simp[b0,r.2]}
   rw[e0,f2,jt]
  let ca:d6 (d9 S.ι b1) Ma:={a:=lk _,ms:=fun g x=>by{change f6 p j (an (b0 g)⁻¹) x=f6 p j (c0 g⁻¹) x;rw[<-map_inv,cf]}};let cv:d6 Ma (d9 S.ι b1):={a:=lk _,ms:=fun g x=>by{change f6 p j (c0 g⁻¹) x=f6 p j (an (b0 g)⁻¹) x;rw[<-map_inv,cf]}};apply S.bV b1 i;intro v ta;by_cases sj:v < a;{have t4:=ih (by omega) v sj;have cb:qC (F Aa (d9 S.ι b1) v):=by{refine⟨fun x y=>?_⟩;have hf:∀u:F Aa (d9 S.ι b1) v,b7 cv v (b7 ca v u)=u:=by{intro u;obtain⟨cu,rfl⟩:=aN u;rfl};rw[<-hf x,<-hf y,@q8 _ t4 (b7 ca v x) (b7 ca v y)]};refine⟨fun x y=>?_⟩;obtain⟨cx,rfl⟩:=aN x;obtain⟨cy,rfl⟩:=aN y;apply qZ bw;apply U;funext t;exact @q8 _ cb _ _}
  {have hw:i-v=0:=by omega
   rw[hw];refine⟨fun x y=>?_⟩;rw[<-rJ];apply(b9 o (S.bz b1 v)).injective;rw[r8];apply U;set z0:F Aa (d9 S.ι b1) v:=(b9 o (S.bz b1 v) (x-y)).1;have e2:∀g:o,(S.bz b1 v).s g z0=z0:=(b9 o (S.bz b1 v) (x-y)).2;let eJ:o->f1:=fun g r=>if r.1=a then g else 1
   have hh:∀(g:o),an (eJ g) =
     {toFun:=dA p N e he k g,map_zero':=i5 p N e he k g,
      map_add':=iz p N e he k g}:=by
    intro g;apply li;intro φ;funext x
    change dA p N e he k (eJ g ⟨a,by omega⟩)
     (dj p N e he a (by omega) (fun r=>eJ g ⟨r.1,by omega⟩) φ) x =
     dA p N e he k g φ x
    have e0:eJ g ⟨a,by omega⟩=g:=by simp[eJ]
    have f2:(fun r:O a=>eJ g ⟨r.1,by omega⟩)=1:=by
     funext r;change eJ g ⟨r.1,by omega⟩=1
     dsimp only[eJ];exact rX (Nat.ne_of_lt r.2)
    rw[e0,f2,fR]
   let z:F Aa Ma v:=b7 ca v z0
   have hz_fix:∀g:o,b7 (g7 p N e he (Y:=Y) (Z:=Z) j a ha g) v z=z:=by
    intro g;have h1:=e2 g⁻¹;change S.cB b1 v (S.lift g⁻¹) z0=z0 at h1;have r3:S.ρ (S.lift g⁻¹)=S.ρ (eJ g⁻¹):=by{rw[S.bT];simp[S,hn,eJ]};rw[S.ch b1 v r3] at h1
    have k3:S.bN (eJ g⁻¹)=oc Aa:=by{apply oh;intro b;apply S.ι_inj;rw[S.c6];funext q;change(eJ g⁻¹ q)⁻¹*(b0 b q)*(eJ g⁻¹ q)=b0 b q;dsimp only[eJ,b0];by_cases p1:q.1=a;{simp[p1]};{simp[p1]}}
    have h3:b7 ca v (S.cB b1 v (eJ g⁻¹) z0) =b7 (g7 p N e he (Y:=Y) (Z:=Z) j a ha g) v z:=by
     obtain⟨cz,k1⟩:=aN z0;dsimp only[z];rw[<-k1];change bw _=_;apply qZ bw;apply U;funext u;change f6 p j (an (eJ g⁻¹)⁻¹) (cz.1 (S.bN (eJ g⁻¹) ∘ u))=_
     have fg:(eJ g⁻¹)⁻¹=eJ g:=by{funext r;change(eJ g⁻¹ r)⁻¹=eJ g r;by_cases hr:r.1=a;{simp only[eJ,hr,↓reduceIte];exact rC g};{simp[eJ,hr]}}
     rw[k3,fg,hh];rfl
    have h2:=qZ (b7 ca v) h1;exact h3.symm.trans h2
   have s0:z=0:=iO p N e hN he t1 t0 a ha v c2 cc z hz_fix;have m0:b7 cv v z=z0:=by{dsimp only[z];obtain⟨cz,k1⟩:=aN z0;rw[<-k1];rfl};change z0=0
   rw[<-m0,s0,r8]}
lemma kI(p N e:T)[sv p](hN:1<=N)(he:1<=e){Y Z:Type}[qD Y][qR (W (p^e)) Y][qL Y][qD Z][qL Z]{i j:T}(hi:i < N)(S:1<=j)(o:j<=N):qC (F (dM p N e he)
  (hI (dM p N e he) (P:=eu p N Y) (gE p N e he (Y:=Y)) (iX p N e he (Y:=Y)) (iY p N e he (Y:=Y)) Z p j) i):=
 jB p N e hN he S o N rI i hi
lemma aU(p:T)[sv p]:∀n:T,n≠0->∀a:Tp p,∃b:Tp p,n•b=a:=by{intro n;induction n using oT with|h n ih=>{intro hn a;by_cases o:p ∣ n;{obtain⟨k,rfl⟩:=o;have an:k≠0:=fun h0=>hn (by simp[h0]);have S:k < p*k:=by{have c1:2<=p:=(Fact.out:p.Prime).two_le;have b1:1<=k:=oA an;nlinarith};obtain⟨c,hc⟩:=b3 p a;obtain⟨b,hb⟩:=ih k S an c;refine⟨b,?_⟩;rw[ru,hb];exact hc};{have b0:ou n p:=((Fact.out:p.Prime).coprime_iff_not_dvd.mpr o).symm;exact(au p n b0).2 a}}}
lemma e4{G:Type}[J G](M:ds G)(b:(d1 G M).obj 1)(o g₁:G):(d1 G M).d 1 b (fun i:O 2=>if i.1=0 then o else g₁) = M.s o (b (fun _=>g₁))-b (fun _=>o*g₁)+b (fun _=>o):=by{rw[di,lW];have S:(fun i:O 1=>(fun j:O 2=>if j.1=0 then o else g₁) i.succ)=fun _=>g₁:=funext fun i=>by{rw[lX i];rfl};have b0:(0:O 2).contractNth (·*·) (fun j:O 2=>if j.1=0 then o else g₁) =fun _=>o*g₁:=funext fun i=>by{rw[lX i];simp[lR]};have an:(1:O 2).contractNth (·*·) (fun j:O 2=>if j.1=0 then o else g₁) =fun _=>o:=funext fun i=>by{rw[lX i];simp[lR]};rw[S,b0,an];simp only[lV,ri,rE,rO,rQ,lY];have h2:((-1:I)^2)•b (fun _=>o)=b (fun _=>o):=by{norm_num};rw[h2];change M.s o (b (fun _=>g₁))+(-b (fun _=>o*g₁)+b (fun _=>o))=_;abel}
lemma gN{G:Type}[J G](M:ds G)(f:(d1 G M).obj 2)(o g₁ g₂:G):let S:G->G->(O 2->G):=fun a b i=>if i.1=0 then a else b
  let an:G->G->G->(O 3->G):=fun a b c i=>if i.1=0 then a else if i.1=1 then b else c
  (d1 G M).d 2 f (an o g₁ g₂) =
   M.s o (f (S g₁ g₂))-f (S (o*g₁) g₂)+f (S o (g₁*g₂))-f (S o g₁):=by
 intro S an;rw[di,me];have b0:(fun i:O 2=>an o g₁ g₂ i.succ)=S g₁ g₂:=funext fun i=>by{fin_cases i <;> rfl};have c1:(0:O 3).contractNth (·*·) (an o g₁ g₂)=S (o*g₁) g₂:=funext fun i=>by{fin_cases i <;> simp[lR,S,an]};have c0:(1:O 3).contractNth (·*·) (an o g₁ g₂)=S o (g₁*g₂):=funext fun i=>by{fin_cases i <;> simp[lR,S,an]};have b1:(2:O 3).contractNth (·*·) (an o g₁ g₂)=S o g₁:=funext fun i=>by{fin_cases i <;> simp[lR,S,an]};rw[b0,c1,c0,b1];have h1:((-1:I)^(0+1))•f (S (o*g₁) g₂)=-f (S (o*g₁) g₂):=by{norm_num};have h2:((-1:I)^(1+1))•f (S o (g₁*g₂))=f (S o (g₁*g₂)):=by{norm_num};have h3:((-1:I)^(2+1))•f (S o g₁)=-f (S o g₁):=by{norm_num};simp only[lV,lY,md];rw[h1,h2,h3];change M.s o (f (S g₁ g₂))+(-f (S (o*g₁) g₂)+f (S o (g₁*g₂)) + -f (S o g₁))=_;abel
lemma eY{H:Type}[J H](X:ds H)(α:F H X 2):∃(f:H->H->X.c),(∀h,f 1 h=0)/\(∀h,f h 1=0)/\ (∀h₁ h₂ S,X.s h₁ (f h₂ S)-f (h₁*h₂) S+f h₁ (h₂*S)-f h₁ h₂=0)/\ ∃z:dW (d1 H X) 2, (∀t:O 2->H,z.1 t=f (t 0) (t 1))/\bw z=α:=by
 obtain⟨c,hc⟩:=aN α;let o:H->H->(O 2->H):=fun a b i=>if i.1=0 then a else b
 have c2:∀t:O 2->H,o (t 0) (t 1)=t:=fun t=>
  funext fun i=>by{fin_cases i <;> rfl}
 let b1:(d1 H X).obj 1:=fun _=>c.1 (o 1 1);let z:dW (d1 H X) 2:=c-jr (d1 H X) 1 b1;have cb:bw z=α:=by{rw[<-hc];rw[rb,sub_eq_self];exact(ai _).mpr ⟨b1,rfl⟩};let f:H->H->X.c:=fun h₁ h₂=>z.1 (o h₁ h₂);have c0:∀h₁ h₂,f h₁ h₂=c.1 (o h₁ h₂)-X.s h₁ (c.1 (o 1 1)):=by{intro h₁ h₂;change c.1 (o h₁ h₂)-(d1 H X).d 1 b1 (o h₁ h₂)=_;rw[e4];dsimp only[b1];abel};have c1:∀h₁ h₂ S,X.s h₁ (c.1 (o h₂ S))-c.1 (o (h₁*h₂) S)+c.1 (o h₁ (h₂*S))-c.1 (o h₁ h₂)=0:=by{intro h₁ h₂ S;have hd:=r0 c.2 (fun i:O 3=>if i.1=0 then h₁ else if i.1=1 then h₂ else S);rwa[gN] at hd};have b0:∀h,f 1 h=0:=by{intro h;rw[c0,X.s1];have h0:=c1 1 1 h;rw[X.s1,rL,rL] at h0;have heq:c.1 (o 1 h)-c.1 (o 1 1) =c.1 (o 1 h)-c.1 (o 1 h)+c.1 (o 1 h)-c.1 (o 1 1):=by{abel};rw[heq,h0]};have an:∀h,f h 1=0:=by{intro h;rw[c0];have h0:=c1 h 1 1;rw[rK,rK] at h0;have heq:c.1 (o h 1)-X.s h (c.1 (o 1 1)) = -(X.s h (c.1 (o 1 1))-c.1 (o h 1)+c.1 (o h 1)-c.1 (o h 1)):=by{abel};rw[heq,h0,rm]};have ca:∀h₁ h₂ S,X.s h₁ (f h₂ S)-f (h₁*h₂) S+f h₁ (h₂*S)-f h₁ h₂=0:=by{intro h₁ h₂ S;have hd:=r0 z.2 (fun i:O 3=>if i.1=0 then h₁ else if i.1=1 then h₂ else S);rwa[gN] at hd};exact⟨f,b0,an,ca,z,fun t=>by{rw[<-c2 t];rfl},cb⟩
structure ej{H:Type}[J H](X:ds H) where
 f:H->H->X.c
 cp:∀h,f 1 h=0
 one_right:∀h,f h 1=0
 cN:∀h₁ h₂ h₃,X.s h₁ (f h₂ h₃)-f (h₁*h₂) h₃+f h₁ (h₂*h₃)-f h₁ h₂=0
def ef{H:Type}[J H]{X:ds H}(_c:ej X):Type:=X.c×H
def ef.mk{H:Type}[J H]{X:ds H}{c:ej X}(x:X.c)(h:H):ef c:=(x,h)
def ef.x{H:Type}[J H]{X:ds H}{c:ej X}(e:ef c):X.c:=pJ e
def ef.h{H:Type}[J H]{X:ds H}{c:ej X}(e:ef c):H:=pL e
lemma ef.ext_iff{H:Type}[J H]{X:ds H}{c:ej X}{e₁ e₂:ef c}:e₁=e₂↔e₁.x=e₂.x/\e₁.h=e₂.h:=pM
instance l1{H:Type}[J H]{X:ds H}(c:ej X):J (ef c) where
 mul e₁ e₂:=ef.mk (e₁.x+X.s e₁.h e₂.x+c.f e₁.h e₂.h) (e₁.h*e₂.h)
 one:=ef.mk 0 1
 inv e:=ef.mk (-(X.s e.h⁻¹ (e.x+c.f e.h e.h⁻¹))) e.h⁻¹
 mul_assoc e₁ e₂ e₃:=by{rw[ef.ext_iff];refine⟨?_,ry e₁.h e₂.h e₃.h⟩;change(e₁.x+X.s e₁.h e₂.x+c.f e₁.h e₂.h)+X.s (e₁.h*e₂.h) e₃.x+c.f (e₁.h*e₂.h) e₃.h =e₁.x+X.s e₁.h (e₂.x+X.s e₂.h e₃.x+c.f e₂.h e₃.h)+c.f e₁.h (e₂.h*e₃.h);rw[X.sm,X.sa,X.sa];have o:=c.cN e₁.h e₂.h e₃.h;rw[<-rJ];have S:(e₁.x+X.s e₁.h e₂.x+c.f e₁.h e₂.h+X.s e₁.h (X.s e₂.h e₃.x)+c.f (e₁.h*e₂.h) e₃.h) -(e₁.x+(X.s e₁.h e₂.x+X.s e₁.h (X.s e₂.h e₃.x)+X.s e₁.h (c.f e₂.h e₃.h))+c.f e₁.h (e₂.h*e₃.h)) = -(X.s e₁.h (c.f e₂.h e₃.h)-c.f (e₁.h*e₂.h) e₃.h+c.f e₁.h (e₂.h*e₃.h)-c.f e₁.h e₂.h):=by{abel};rw[S,o,rm]}
 one_mul e:=by{rw[ef.ext_iff];refine⟨?_,rL e.h⟩;change 0+X.s 1 e.x+c.f 1 e.h=e.x;rw[ri,X.s1,c.cp,rj]}
 mul_one e:=by{rw[ef.ext_iff];refine⟨?_,rK e.h⟩;change e.x+X.s e.h 0+c.f e.h 1=e.x;rw[X.sz,rj,c.one_right,rj]}
 inv_mul_cancel e:=by{rw[ef.ext_iff];refine⟨?_,s3 e.h⟩;change -(X.s e.h⁻¹ (e.x+c.f e.h e.h⁻¹))+X.s e.h⁻¹ e.x+c.f e.h⁻¹ e.h=0;rw[X.sa];have o:=c.cN e.h⁻¹ e.h e.h⁻¹;rw[s3,s2,c.cp,c.one_right] at o;have S : -(X.s e.h⁻¹ e.x+X.s e.h⁻¹ (c.f e.h e.h⁻¹))+X.s e.h⁻¹ e.x+c.f e.h⁻¹ e.h = -(X.s e.h⁻¹ (c.f e.h e.h⁻¹)-0+0-c.f e.h⁻¹ e.h):=by{abel};rw[S,o,rm]}
instance kV{H:Type}[J H][qL H]{X:ds H}[qL X.c](c:ej X):qL (ef c):=inferInstanceAs (qL (X.c×H))
def ef.inl{H:Type}[J H]{X:ds H}(c:ej X):B X.c →* ef c where
 toFun v:=ef.mk v.toAdd 1
 map_one':=rfl
 map_mul' v₁ v₂:=by{rw[ef.ext_iff];refine⟨?_,(rK 1).symm⟩;change v₁.toAdd+v₂.toAdd=v₁.toAdd+X.s 1 v₂.toAdd+c.f 1 1;rw[X.s1,c.cp,rj]}
def bp{H:Type}[J H]{X:ds H}(c:ej X):ef c →* H where
 toFun e:=e.h
 map_one':=rfl
 map_mul' _ _:=rfl
def ef.cC{H:Type}[J H]{X:ds H}(c:ej X):de (B X.c) (ef c) H where
 ι:=ef.inl c
 ρ:=bp c
 ι_inj v₁ v₂ h:=su (qZ ef.x h)
 ρ_surj h:=⟨ef.mk 0 h,rfl⟩
 exact e:=by
  constructor
  {intro o;exact⟨oj e.x,by rw[ef.ext_iff];exact⟨rfl,o.symm⟩⟩}
  {rintro⟨v,rfl⟩;rfl}
lemma aX{H:Type}[J H]{X:ds H}(c:ej X)(e:ef c)(v:B X.c):((ef.cC c).bN e v).toAdd=X.s e.h⁻¹ v.toAdd:=by{have S:=(ef.cC c).c6 e v;have hx:=qZ ef.x S;change((ef.cC c).bN e v).toAdd=(e⁻¹*ef.mk v.toAdd 1*e).x at hx;rw[hx];have h1:ef.mk (c:=c) v.toAdd 1*e=ef.mk (v.toAdd+e.x) e.h:=by{rw[ef.ext_iff];refine⟨?_,rL e.h⟩;change v.toAdd+X.s 1 e.x+c.f 1 e.h=v.toAdd+e.x;rw[X.s1,c.cp,rj]};rw[ry,h1];change -(X.s e.h⁻¹ (e.x+c.f e.h e.h⁻¹))+X.s e.h⁻¹ (v.toAdd+e.x)+c.f e.h⁻¹ e.h=_;rw[X.sa,X.sa];have o:=c.cN e.h⁻¹ e.h e.h⁻¹;rw[s3,s2,c.cp,c.one_right] at o;rw[<-rJ];have an : -(X.s e.h⁻¹ e.x+X.s e.h⁻¹ (c.f e.h e.h⁻¹)) +(X.s e.h⁻¹ v.toAdd+X.s e.h⁻¹ e.x)+c.f e.h⁻¹ e.h-X.s e.h⁻¹ v.toAdd = -(X.s e.h⁻¹ (c.f e.h e.h⁻¹)-0+0-c.f e.h⁻¹ e.h):=by{abel};rw[an,o,rm]}
lemma ak{H:Type}[J H]{X:ds H}(c:ej X)(z:dW (d1 H X) 2)(hz:∀t:O 2->H,z.1 t=c.f (t 0) (t 1)):b5 (bp c) X 2 (bw z)=0:=by{change bw _=0;rw[ai];let S:(d1 (ef c) (d9 (bp c) X)).obj 1:=fun t=>-(t 0).x;refine⟨S,?_⟩;funext t;have o:t=fun i:O 2=>if i.1=0 then t 0 else t 1:=funext fun i=>by{fin_cases i <;> rfl};conv_lhs=>{rw[o]};rw[e4];change X.s (t 0).h (-(t 1).x) - -((t 0*t 1).x) + -(t 0).x=z.1 (bp c ∘ t);rw[hz,X.smul_neg,sub_neg_eq_add];change -(X.s (t 0).h (t 1).x)+((t 0).x+X.s (t 0).h (t 1).x+c.f (t 0).h (t 1).h) + -(t 0).x =c.f (t 0).h (t 1).h;abel}
lemma il(p m:T)[sv p][qS m]:qC (F (B (W m)) (L (B (W m)) (Tp p)) 2):=by
 have cf:0 < m:=oA (NeZero.ne m);let G:=B (W m);refine⟨fun u v=>?_⟩;rw[<-rJ];obtain⟨f,cr,e1,cy,z,c1,cu⟩:=eY (sw G p) (u-v);rw[<-cu];by_cases fg:m=1
 {have hg:qC G:=by
   refine⟨fun a b=>su ?_⟩;have : qC (W m):=by{subst fg;infer_instance};exact q8 _ _
  have f1:z=0:=by{apply U;funext t;rw[c1,q8 (t 0) 1,cr];rfl}
  rw[f1,r8]}
 {have hl:2<=m:=by omega
  let g:G:=oj (1:W m)
  have o:∀k:T,(g^k).toAdd=(k:W m):=by
   intro k;induction k with
   | zero=>simp
   | succ k ih=>
    rw[rF,toAdd_mul,ih];change(k:W m)+1=_;rw[oK,oz]
  have h3:g^m=1:=by{apply su;rw[o,qo];rfl};obtain⟨c0,hd⟩:=aU p m (NeZero.ne m) (∑r∈my m,f (g^r) g);let b:(d1 G (sw G p)).obj 1:=fun t=>(t 0).toAdd.val•c0 - ∑r∈my (t 0).toAdd.val,f (g^r) g;let f':G->G->Tp p:=fun x y=>f x y-(b (fun _=>y)-b (fun _=>x*y)+b (fun _=>x));have S:∀k:T,k < m->b (fun _=>g^k)=k•c0 - ∑r∈my k,f (g^r) g:=by{intro k hk;change(g^k).toAdd.val•c0-_=_;rw[o,qp hk]};have e2:b (fun _=>1)=0:=by{have h:=S 0 cf;simpa using h};have hf:b (fun _=>g)=c0:=by{have h:=S 1 (by omega);simp only[rE,rs,mQ,rD,cr,rl] at h;exact h}
  have cz:∀k:T,k < m->f' (g^k) g=0:=by{intro k hk;dsimp only[f'];rw[hf,S k hk];by_cases cw:k+1 < m;{rw[<-rF,S (k+1) cw,rv,mM];abel};{have cx:k+1=m:=by{omega};rw[<-rF,cx,h3,e2,rl];have e0:∑r∈my m,f (g^r) g =(∑r∈my k,f (g^r) g)+f (g^k) g:=by{rw[<-mM (fun r=>f (g^r) g) k];exact qZ (fun n=>∑r∈my n,f (g^r) g) cx.symm};have f2:m•c0=(k•c0)+c0:=by{rw[<-cx,rv]};have cv:f (g^k) g-(c0+(k•c0 - ∑r∈my k,f (g^r) g)) =((∑r∈my k,f (g^r) g)+f (g^k) g)-((k•c0)+c0):=by{abel};rw[cv,<-e0,<-f2,hd,rk]}}
  have an:∀x:G,f' x g=0:=by{intro x;have hx:x=g^x.toAdd.val:=by{apply su;rw[o,qm]};rw[hx];exact cz x.toAdd.val x.toAdd.val_lt};have cb:∀x y w:G,f' y w-f' (x*y) w+f' x (y*w)-f' x y=0:=by{intro x y w;have h0:=cy x y w;dsimp only[f',L] at h0 ⊢;have cv:(f y w-(b (fun _=>w)-b (fun _=>y*w)+b (fun _=>y))) -(f (x*y) w-(b (fun _=>w)-b (fun _=>x*y*w)+b (fun _=>x*y))) +(f x (y*w)-(b (fun _=>y*w)-b (fun _=>x*(y*w))+b (fun _=>x))) -(f x y-(b (fun _=>y)-b (fun _=>x*y)+b (fun _=>x))) =(f y w-f (x*y) w+f x (y*w)-f x y):=by{rw[ry];abel};rw[cv];exact h0};have ca:∀x:G,f' x 1=0:=by{intro x;dsimp only[f'];rw[e1,e2,rK];abel}
  have c2:∀(j:T) (x:G),f' x (g^j)=0:=by{intro j;induction j with|zero=>intro x;rw[rD];exact ca x|succ j ih=>{intro x;have h:=cb x (g^j) g;rw[an (g^j),an (x*g^j),ih x,<-rF] at h;simpa using h}}
  have b0:∀x y:G,f' x y=0:=by{intro x y;have hy:y=g^y.toAdd.val:=by{apply su;rw[o,qm]};rw[hy];exact c2 y.toAdd.val x};rw[ai];refine⟨b,?_⟩;funext t;have ht:t=fun i:O 2=>if i.1=0 then t 0 else t 1:=funext fun i=>by{fin_cases i <;> rfl};conv_lhs=>{rw[ht]};rw[e4,c1];have h0:=b0 (t 0) (t 1);dsimp only[f',L] at h0 ⊢
  exact(sub_eq_zero.mp h0).symm}
lemma io{X:Type}[qD X][qL X]{p:T}[sv p](c:ej (L (B X) (Tp p)))(r3:∀u v:X,c.f (oj u) (oj v) =c.f (oj v) (oj u)):∃b:(O 1->B X)->Tp p,∀u v:X,b (fun _=>oj v)-b (fun _=>oj (u+v)) + b (fun _=>oj u)=c.f (oj u) (oj v):=by
 classical
 let E:=Additive (ef c)
 have p2:∀e₁ e₂:ef c,e₁*e₂=e₂*e₁:=by{intro e₁ e₂;rw[ef.ext_iff];refine⟨?_,?_⟩;{change e₁.x+e₂.x+c.f e₁.h e₂.h=e₂.x+e₁.x+c.f e₂.h e₁.h;have t9:c.f e₁.h e₂.h=c.f e₂.h e₁.h:=r3 e₁.h.toAdd e₂.h.toAdd;rw[rA e₁.x e₂.x,t9]};{apply su;exact rA _ _}}
 let r1:qD E:=
  {(r4:AddGroup E) with
   add_comm:=fun a b=>qZ lC (p2 a.toMul b.toMul)}
 let cw:E →+ X:={toFun:=fun e=>e.toMul.h.toAdd,map_zero':=rfl,map_add':=fun _ _=>rfl};let f1:Tp p →+ E:={toFun:=fun a=>lC (ef.mk a 1),map_zero':=rfl,map_add':=fun a b=>qZ lC (by{rw[ef.ext_iff];refine⟨?_,(rK 1).symm⟩;change a+b=a+b+c.f 1 1;rw[c.cp,rj]})};have f0:∀a:Tp p,cw (f1 a)=0:=fun _=>rfl;have t0:∀e:E,cw e=0->e=f1 e.toMul.x:=by{intro e he;apply Additive.toMul.injective;rw[ef.ext_iff];exact⟨rfl,su he⟩}
 have hf:∀(k:T) (S:qI X) (s:S →+ E),(∀u:S,cw (s u)=u.1)->ol X-ol S<=k->∃ca:X →+ E,∀x:X,cw (ca x)=x:=by
  intro k
  induction k with
  | zero=>
   intro S s hs t8;have qc:ol S<=ol X:=by{have _:qK X:=nl X;have _:qK S:=nl S;rw[om,om];exact nq qa qb};have cv:ol S=ol X:=by{omega};have hall:∀x:X,x∈S:=by{have _:qK X:=nl X;have _:qK S:=nl S;rw[om,om] at cv;have hl:nw (qa:S->X):=(nr _).mpr ⟨qb,cv⟩;intro x;obtain⟨⟨y,hy⟩,rfl⟩:=hl.2 x;exact hy};exact⟨{toFun:=fun x=>s ⟨x,hall x⟩,map_zero':=s.map_zero,map_add':=fun x y=>s.map_add ⟨x,hall x⟩ ⟨y,hall y⟩},fun x=>hs ⟨x,hall x⟩⟩
  | succ k ih=>
   intro S s hs t8;by_cases cu:∀x:X,x∈S;{exact⟨{toFun:=fun x=>s ⟨x,cu x⟩,map_zero':=s.map_zero,map_add':=fun x y=>s.map_add ⟨x,cu x⟩ ⟨y,cu y⟩},fun x=>hs ⟨x,cu x⟩⟩}
   {push Not at cu
    obtain⟨an,m0⟩:=cu
    have cx:∃m:T,0 < m/\m•an∈S:=by
     have cc:¬nv (fun n:T=>n•an):=fun e2=>by{have _:qL T:=mj _ e2;exact not_finite T};rw[nv] at cc;push Not at cc;obtain⟨a,b,t2,hne⟩:=cc;rcases lt_or_gt_of_ne hne with so | hgt
     {refine⟨b-a,by omega,?_⟩
      have h0:(b-a)•an=0:=by rw[<-add_right_cancel_iff (a:=a•an),<-rt,oq (by omega),t2,ri]
      rw[h0];exact S.zero_mem}
     {refine⟨a-b,by omega,?_⟩
      have h0:(a-b)•an=0:=by rw[<-add_right_cancel_iff (a:=b•an),<-rt,oq (by omega),t2,ri]
      rw[h0];exact S.zero_mem}
    let m:T:=oM cx;have k1:0 < m:=(oI cx).1;have cb:m•an∈S:=(oI cx).2;have k2:∀r:T,0 < r->r < m->r•an∉S:=fun r hr so=>fun sj=>oL cx so ⟨hr,sj⟩;let cy:E:=lC (ef.mk 0 (oj an));have fg:cw cy=an:=rfl;have k3:cw (m•cy-s ⟨m•an,cb⟩)=0:=by{rw[rb,rg,fg,hs,rk]};obtain⟨b0,ta⟩:=aU p m k1.ne' (m•cy-s ⟨m•an,cb⟩).toMul.x;let y:E:=cy-f1 b0;have h3:cw y=an:=by{rw[rb,fg,f0,rl]};have hp:m•y=s ⟨m•an,cb⟩:=by{have s0:m•cy-s ⟨m•an,cb⟩=m•f1 b0:=by{rw[<-rg f1,ta];exact t0 _ k3};rw[smul_sub,<-s0,sub_sub_cancel]};let S':qI X:=S ⊔ lw an;have o:∀z:S',∃(u:S) (q:I),z.1=u.1+q•an:=by{intro ⟨z,hz⟩;rw[lA] at hz;obtain⟨u,hu,v,hv,rfl⟩:=hz;obtain⟨q,rfl⟩:=AddSubgroup.mem_zmultiples_iff.mp hv;exact⟨⟨u,hu⟩,q,rfl⟩}
    have r2:∀(c2 c1:S) (c0 b1:I),c2.1+c0•an=c1.1+b1•an->s c2+c0•y=s c1+b1•y:=by
     intro c2 c1 c0 b1 heq;have hh:(c0-b1)•an=c1.1-c2.1:=by{rw[sub_zsmul,<-rS,<-rJ];have h1:c0•an-b1•an-(c1.1-c2.1)=(c2.1+c0•an)-(c1.1+b1•an):=by{abel};rw[h1,heq,rk]};have e0:(c0-b1)•an∈S:=by{rw[hh];exact S.sub_mem c1.2 c2.2};let r:T:=((c0-b1)%(m:I)).toNat;have cz:0<=(c0-b1)%(m:I):=nF _ (by omega)
     have m2:r < m:=by
      have:=nG (c0-b1) (by omega:(0:I) < m);omega
     have hg:c0-b1=(m:I)*((c0-b1)/(m:I))+(r:I):=by{have:=nK (c0-b1) (m:I);have tf:(r:I)=(c0-b1)%(m:I):=nE cz;omega};have hw:r•an∈S:=by{have h1:(r:I)•an=(c0-b1)•an-((c0-b1)/(m:I))•((m:I)•an):=by{rw[<-s9,rz _ (m:I),rS,<-rP,<-s8];congr 1;omega};rw[<-sk,h1];exact S.sub_mem e0 (S.zsmul_mem (by rw[sk];exact cb) _)};have t6:r=0:=by{by_contra hrne;exact k2 r (by omega) m2 hw};have lm:c0-b1=((c0-b1)/(m:I))*(m:I):=by{have t5:(r:I)=0:=by{exact_mod_cast t6};linarith [hg,t5]};have e1:(c0-b1)•y=s c1-s c2:=by{rw[lm,s9,sk,hp,<-rh];have ht:((c0-b1)/(m:I))•(⟨m•an,cb⟩:S)=c1-c2:=by{apply U;change((c0-b1)/(m:I))•(m•an)=c1.1-c2.1;rw[<-sk,<-s9,<-lm,hh]};rw[ht,rb]};rw[sub_zsmul,<-rS] at e1;have t1:(s c2+c0•y)-(s c1+b1•y)=(c0•y-b1•y)-(s c1-s c2):=by{abel};rw[<-rJ,t1,e1,rk]
    let s':S' →+ E:=
     {toFun:=fun z=>s (o z).choose+(o z).choose_spec.choose•y,
      map_zero':=by
       have h0:=r2 (o 0).choose 0 (o 0).choose_spec.choose 0 (by simpa using (o 0).choose_spec.choose_spec.symm)
       simpa using h0,
      map_add':=fun cr cf=>by{let c2:=(o cr).choose;let c0:=(o cr).choose_spec.choose;let c1:=(o cf).choose;let b1:=(o cf).choose_spec.choose;have h1:=(o cr).choose_spec.choose_spec;have h2:=(o cf).choose_spec.choose_spec;have tb:=(o (cr+cf)).choose_spec.choose_spec;have heq:=r2 (o (cr+cf)).choose (c2+c1) (o (cr+cf)).choose_spec.choose (c0+b1) (by{change(o (cr+cf)).choose.1+_=c2.1+c1.1+(c0+b1)•an;rw[<-tb,s8];change cr.1+cf.1=_;rw[h1,h2];abel});rw[heq,r7,s8];abel}}
    have t4:∀z:S',cw (s' z)=z.1:=by{intro z;change cw (s (o z).choose+(o z).choose_spec.choose•y)=z.1;rw[r7,rh,hs,h3,<-(o z).choose_spec.choose_spec]};have pz:ol S < ol S':=by{have _:qK S:=nl S;have _:qK S':=nl S';rw[om,om];let f2:S->S':=fun u=>⟨u.1,AddSubgroup.mem_sup_left u.2⟩;have e2:nv f2:=fun a b h=>U (qZ (qa:S'->X) h);have t7:=nq f2 e2;by_contra hge;have p1:nk S=nk S':=by{omega};have hl:=(nr f2).mpr ⟨e2,p1⟩;obtain⟨u,hu⟩:=hl.2 ⟨an,AddSubgroup.mem_sup_right (lv an)⟩;have t3:u.1=an:=qZ (qa:S'->X) hu;exact m0 (t3 ▸ u.2)}
    exact ih S' s' t4 (by omega)}
 obtain⟨ca,m1⟩:=hf (ol X) ⊥ 0 (fun u=>by simp[AddSubgroup.mem_bot.mp u.2]) (by omega)
 refine⟨fun t=>-(ca (t 0).toAdd).toMul.x,fun u v=>?_⟩;have hm:=qZ (fun e:E=>e.toMul.x) (ca.map_add u v);have hd:∀w:X,(ca w).toMul.h=oj w:=fun w=>su (m1 w);change(ca (u+v)).toMul.x =(ca u).toMul.x+(ca v).toMul.x+c.f (ca u).toMul.h (ca v).toMul.h at hm;rw[hd u,hd v] at hm;change -(ca v).toMul.x - -(ca (u+v)).toMul.x + -(ca u).toMul.x=_;rw[hm];abel
lemma iL{X:Type}[qD X][qL X]{p:T}[sv p](α:F (B X) (L (B X) (Tp p)) 2)(cu :b5 (oe (B X) (B X))
    (L (B X) (Tp p)) 2 α -
   b5 ({toFun:=fun g:B X×B X=>g.1*g.2,map_one':=rK 1,map_mul':=fun g₁ g₂=>by{apply su;change(g₁.1.toAdd+g₂.1.toAdd)+(g₁.2.toAdd+g₂.2.toAdd) =(g₁.1.toAdd+g₁.2.toAdd)+(g₂.1.toAdd+g₂.2.toAdd);abel}}:B X×B X →* B X) (L (B X) (Tp p)) 2 α +
   b5 (ob (B X) (B X)) (L (B X) (Tp p)) 2 α=0) :
  α=0:=by
 obtain⟨f,ca,c2,cw,z,o,cv⟩:=eY (L (B X) (Tp p)) α;rw[<-cv] at cu ⊢;let S:B X×B X →* B X:={toFun:=fun g=>g.1*g.2,map_one':=rK 1,map_mul':=fun g₁ g₂=>by{apply su;change(g₁.1.toAdd+g₂.1.toAdd)+(g₁.2.toAdd+g₂.2.toAdd) =(g₁.1.toAdd+g₁.2.toAdd)+(g₂.1.toAdd+g₂.2.toAdd);abel}};let c0:dW (d1 (B X×B X) (L (B X×B X) (Tp p))) 2:=dW.map (dd (oe _ _) (bq _)) 2 z -dW.map (dd S (bq _)) 2 z +dW.map (dd (ob _ _) (bq _)) 2 z;have c1:bw c0=0:=by{rw[r7,rb];exact cu};obtain⟨b,hb⟩:=(ai c0).mp c1;have cx:∀u v:X,f (oj u) (oj v) =f (oj v) (oj u):=by{intro u v;let p1:B X×B X:=(oj u,1);let p2:B X×B X:=(1,oj v);have cc:p1*p2=p2*p1:=pI (by simp[p1,p2]) (by simp[p1,p2]);have cb:∀(a b':B X×B X),c0.1 (fun i:O 2=>if i.1=0 then a else b') =b (fun _=>b')-b (fun _=>a*b')+b (fun _=>a):=by{intro a b';have h1:=r0 hb (fun i:O 2=>if i.1=0 then a else b');rw[e4] at h1;exact h1.symm};have e1:=cb p1 p2;have e0:=cb p2 p1;have cr:c0.1 (fun i:O 2=>if i.1=0 then p1 else p2) =-f (oj u) (oj v):=by{change z.1 (oe _ _ ∘ _)-z.1 (S ∘ _)+z.1 (ob _ _ ∘ _)=_;rw[o,o,o];change f 1 (oj v) -f (oj u*1) (1*oj v) +f (oj u) 1=_;rw[ca,c2,rK,rL];abel};have cf:c0.1 (fun i:O 2=>if i.1=0 then p2 else p1) =-f (oj v) (oj u):=by{change z.1 (oe _ _ ∘ _)-z.1 (S ∘ _)+z.1 (ob _ _ ∘ _)=_;rw[o,o,o];change f (oj v) 1 -f (1*oj v) (oj u*1) +f 1 (oj u)=_;rw[ca,c2,rK,rL];abel};rw[cr] at e1;rw[cf] at e0;have cz:b (fun _=>p2)-b (fun _=>p1*p2)+b (fun _=>p1) =b (fun _=>p1)-b (fun _=>p2*p1)+b (fun _=>p2):=by{rw[cc];abel};have cy : -f (oj u) (oj v) = -f (oj v) (oj u):=e1.trans (cz.trans e0.symm);exact neg_inj.mp cy};let c:ej (L (B X) (Tp p)):=⟨f,ca,c2,cw⟩;obtain⟨b0,e2⟩:=io c cx;rw[ai];let f0:(d1 (B X) (L (B X) (Tp p))).obj 1:=b0;refine⟨f0,?_⟩;funext t;have ht:t=fun i:O 2=>if i.1=0 then t 0 else t 1:=funext fun i=>by{fin_cases i <;> rfl};conv_lhs=>{rw[ht]};rw[e4,o];exact e2 (t 0).toAdd (t 1).toAdd
lemma jc{X E H:Type}[J X][J E][J H][qL X][qL E][qL H](S:de X E H)(p n:T)[sv p](hn:2<=n)(cx:∀i,1<=i->i<=n-1->qC (sx H p i))(ca:∀u j,1<=j->u+j<=n-1->¬(j=1/\u=n-2)->qC (F H (S.bz (sw E p) j) u))(b0:qL (F H (S.bz (sw E p) 1) (n-2)))(cz:ol (S.bB (sw E p) n).ker =ol (F H (S.bz (sw E p) 1) (n-2)))(c2:∀u j,1<=j->u+j=n->qC (F H (S.bz (sw E p) j) u)):(∀i,1<=i->i<=n-1->qC (sx E p i))/\ nu (S.bB (sw E p) n):=by
 let V:=sw E p;let e2:d6 (S.bD V) (sw H p):={a:={toFun:=fun v=>v.1,map_zero':=rfl,map_add':=fun _ _=>rfl},ms:=fun _ _=>rfl}
 let f2:d6 (sw H p) (S.bD V):=
  {a:=
    {toFun:=fun v=>⟨v,fun _=>rfl⟩,map_zero':=U rfl,map_add':=fun _ _=>U rfl},
   ms:=fun _ _=>U rfl}
 have b1:∀i,1<=i->i<=n-1->qC (F H (S.bD V) i):=by
  intro i f1 hi;refine⟨fun a b=>?_⟩
  have e0:∀w:F H (S.bD V) i,
    b7 f2 i (b7 e2 i w)=w:=fun w=>by
   obtain⟨cw,rfl⟩:=aN w;rfl
  rw[<-e0 a,<-e0 b,@q8 _ (cx i f1 hi) (b7 e2 i a) (b7 e2 i b)]
 constructor
 {intro i f1 hi
  by_cases hl:i<=n-2
  {have cc:∀j∈mx 1 i,qL (F H (S.bz V j) (i-j)):=by
    intro j hj;rw[mE] at hj;have _:=ca (i-j) j hj.1 (by omega) (by omega);infer_instance
   obtain⟨o,_,cr⟩:=S.bG V i cc
   have c0:∏j∈mx 1 i,ol (F H (S.bz V j) (i-j))=1:=by
    refine mL fun j hj=>?_
    rw[mE] at hj;have _:=ca (i-j) j hj.1 (by omega) (by omega);exact oR
   rw[c0] at cr;have c1:ol (F E V i⧸(S.bB V i).range)=1:=by{have cy:0 < ol (F E V i⧸(S.bB V i).range):=by{have _:=o;exact ot};have cu:0 < ol (S.bB V (i+1)).ker:=by{obtain⟨_,hf,_⟩:=S.bG V i cc;exact ot};nlinarith};have an:qC (F E V i⧸(S.bB V i).range):=(Nat.card_eq_one_iff_unique.mp c1).1;refine⟨fun a b=>?_⟩;have hq:(pS a:F E V i⧸(S.bB V i).range) =pS b:=q8 _ _;rw[pX] at hq;obtain⟨y,hy⟩:=hq;have hy0:y=0:=@q8 _ (b1 i f1 hi) y 0;rw[hy0,r8] at hy
   exact(neg_add_eq_zero.mp hy.symm)}
  {have f0:i=n-1:=by omega
   subst f0
   have cv:∀j∈mx 1 (n-1),qL (F H (S.bz V j) (n-1-j)):=by
    intro j hj;rw[mE] at hj;by_cases hh:j=1
    {subst hh;simpa[show n-1-1=n-2 by omega] using b0}
    {have _:=ca (n-1-j) j hj.1 (by omega) (by omega);infer_instance}
   obtain⟨o,fg,cr⟩:=S.bG V (n-1) cv
   have cf:∏j∈mx 1 (n-1),ol (F H (S.bz V j) (n-1-j)) =ol (F H (S.bz V 1) (n-2)):=by
    rw[mU 1]
    {rw[show n-1-1=n-2 by omega]}
    {intro j hj hne;rw[mE] at hj;have _:=ca (n-1-j) j hj.1 (by omega) (by omega);exact oR}
    {intro h;exact rZ (Finset.mem_Icc.mpr ⟨rI,by omega⟩) h}
   rw[cf,show n-1+1=n by omega,cz] at cr
   have cy:0 < ol (F H (S.bz V 1) (n-2)):=by{have _:=b0;exact ot};have hg:ol (F E V (n-1)⧸(S.bB V (n-1)).range)<=1:=by{have hd:ol (F E V (n-1)⧸(S.bB V (n-1)).range) *ol (F H (S.bz V 1) (n-2))<=1*ol (F H (S.bz V 1) (n-2)):=by{simpa[V] using cr};exact pn hd cy};have h3:0 < ol (F E V (n-1)⧸(S.bB V (n-1)).range):=by{have _:=o;exact ot};have e1:ol (F E V (n-1)⧸(S.bB V (n-1)).range)=1:=by{omega};have an:qC (F E V (n-1)⧸(S.bB V (n-1)).range):=(Nat.card_eq_one_iff_unique.mp e1).1;refine⟨fun a b=>?_⟩;have hq:(pS a:F E V (n-1)⧸(S.bB V (n-1)).range) =pS b:=q8 _ _;rw[pX] at hq;obtain⟨y,hy⟩:=hq;have hy0:y=0:=@q8 _ (b1 (n-1) (by omega) rI) y 0;rw[hy0,r8] at hy
   exact(neg_add_eq_zero.mp hy.symm)}}
 {
  have cb:∀j∈mx 1 n,qL (F H (S.bz V j) (n-j)):=by{intro j hj;rw[mE] at hj;have _:=c2 (n-j) j hj.1 (by omega);infer_instance};obtain⟨o,_,cr⟩:=S.bG V n cb
  have c0:∏j∈mx 1 n,ol (F H (S.bz V j) (n-j))=1:=by
   refine mL fun j hj=>?_
   rw[mE] at hj;have _:=c2 (n-j) j hj.1 (by omega);exact oR
  rw[c0] at cr;have c1:ol (F E V n⧸(S.bB V n).range)=1:=by{have cy:0 < ol (F E V n⧸(S.bB V n).range):=by{have _:=o;exact ot};have cu:0 < ol (S.bB V (n+1)).ker:=by{have _:qL (S.bB V (n+1)).ker:=by{obtain⟨_,hf,_⟩:=S.bG V n cb;exact hf};exact ot};nlinarith};have an:qC (F E V n⧸(S.bB V n).range):=(Nat.card_eq_one_iff_unique.mp c1).1;intro y;have hq:(pS y:F E V n⧸(S.bB V n).range)=0:=q8 _ _
  exact(pP y).mp hq}
lemma kg(p:T)[sv p]:∀(k:T) (Q:Type) [J Q] [qL Q],qC (sx Q p 1)->ol (sx Q p 2)<=k->∃(E:Type) (_:J E) (_:qL E) (ρ:E →* Q),nu ρ/\ (∃r:T,ol ρ.ker=p^r)/\ qC (sx E p 1)/\ qC (sx E p 2):=by
 classical
 intro k
 induction k with
 | zero=>
  intro Q _ _ h1 uu;obtain⟨td,_,_⟩:=a8 (G:=Q) p 1;have v6:0 < ol (sx Q p 2):=ot;omega
 | succ k ih=>
  intro Q _ _ h1 uu;obtain⟨td,_,t6⟩:=a8 (G:=Q) p 1;by_cases t4:qC (sx Q p 2);{refine⟨Q,r4,r4,oc Q,nB,?_,h1,t4⟩;refine⟨0,?_⟩;rw[rD];exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b=>U (a.2.trans b.2.symm)⟩,⟨1⟩⟩}
  {
   have th:∃ β:sx Q p 2,β≠0:=by{by_contra hall;push Not at hall;exact t4 ⟨fun a b=>by{rw[hall a,hall b]}⟩};obtain⟨β,tr⟩:=th;have e1:∃a:T,p^a•β=0:=⟨_,t6 β⟩;let a:T:=oM e1;have hl:p^a•β=0:=oI e1;have ti:1<=a:=by{by_contra h0;have ha0:a=0:=by{omega};rw[ha0,rD,rs] at hl;exact tr hl};have _:qS (p^a):=⟨sh a (Fact.out:p.Prime).ne_zero⟩;let hm:=bf Q p a
   have t8:b7 hm.p 2 β=0:=by
    have h1:b7 hm.p 2 β=p^a•β:=by
     obtain⟨um,rfl⟩:=aN β;rw[<-rg (bw:dW (d1 Q (sw Q p)) 2 →+ _)];apply qZ bw;apply U;funext t
     have us:∀(m:T) (c:dW (d1 Q (sw Q p)) 2),(m•c).1 t=m•c.1 t:=by
      intro m c;induction m with
      | zero=>simp;rfl
      | succ m so=>rw[rv,rv];exact qZ (· + c.1 t) so
     exact(us (p^a) um).symm
    rw[h1,hl]
   obtain⟨α,u3⟩:=(hm.bA.ck 2 β).mp t8;change b7 hm.i 2 α=β at u3;obtain⟨f,ud,uc,tw,un,t2,t1⟩:=eY (L Q (W (p^a))) α;let c:ej (L Q (W (p^a))):=⟨f,ud,uc,tw⟩;let o:=ef c;let S₁:=ef.cC c;have pz:b5 S₁.ρ (L Q (W (p^a))) 2 α=0:=by{rw[<-t1];exact ak c un t2}
   have p2:S₁.bB (L o (Tp p)) 2 (b7 ({a:={toFun:=fun v=>⟨v,fun _=>rfl⟩,map_zero':=U rfl,map_add':=fun _ _=>U rfl},ms:=fun _ _=>U rfl}:d6 (sw Q p) (S₁.bD (L o (Tp p))))
      2 β)=0:=by
    have u6:b5 S₁.ρ (sw Q p) 2 β=0:=by{rw[<-u3];have tz:b5 S₁.ρ (sw Q p) 2 (b7 hm.i 2 α) =b7 (bf o p a).i 2 (b5 S₁.ρ (L Q (W (p^a))) 2 α):=by{obtain⟨vg,rfl⟩:=aN α;rfl};rw[tz,pz,r8]}
    have ta:S₁.bB (L o (Tp p)) 2 (b7 ({a:={toFun:=fun v=>⟨v,fun _=>rfl⟩,map_zero':=U rfl,map_add':=fun _ _=>U rfl},ms:=fun _ _=>U rfl}:d6 (sw Q p) (S₁.bD (L o (Tp p))))
       2 β)=b5 S₁.ρ (sw Q p) 2 β:=by
     obtain⟨um,rfl⟩:=aN β;rfl
    rw[ta];exact u6
   have u0:qC (F (B (W (p^a))) (d9 S₁.ι (L o (Tp p))) 2):=il p (p^a);let S:d6 (sw Q p) (S₁.bD (L o (Tp p))):={a:={toFun:=fun v=>⟨v,fun _=>rfl⟩,map_zero':=U rfl,map_add':=fun _ _=>U rfl},ms:=fun _ _=>U rfl};let c0:d6 (S₁.bD (L o (Tp p))) (sw Q p):={a:={toFun:=fun v=>v.1,map_zero':=rfl,map_add':=fun _ _=>rfl},ms:=fun _ _=>rfl}
   have m0:nv (b7 S 2):=fun x y uo=>by
    have hc:∀w:sx Q p 2,
      b7 c0 2 (b7 S 2 w)=w:=fun w=>by
     obtain⟨cw,rfl⟩:=aN w;rfl
    rw[<-hc x,<-hc y,uo]
   have hr:∀m:T,0 < m->m < p^a->m•β≠0:=by{intro m ut v8 h0;have qc:oD m (p^a) ∣ p^a:=oP m (p^a);obtain⟨b,ve,cz⟩:=(Nat.dvd_prime_pow (Fact.out:p.Prime)).mp qc;have ug:b < a:=by{by_contra hge;have uh:b=a:=by{omega};rw[uh] at cz;have ue:p^a ∣ m:=cz ▸ oQ m (p^a);exact rZ (oF ut ue) (by omega)};have tp:(oD m (p^a):I)•β=0:=by{rw[oO m (p^a),s8,rz (m:I),s9,rz ((p^a:T):I),s9,sk,sk,h0,hl,ro,ro,rj]};rw[cz,sk] at tp;exact oL e1 ug tp}
   have u9:p^a<=ol (S₁.bB (L o (Tp p)) 2).ker:=by
    have u1:qL (S₁.bB (L o (Tp p)) 2).ker:=by
     have _:qL (F Q (S₁.bD (L o (Tp p))) 2):=
      mj (b7 c0 2) (fun x y h=>by
       have hc:∀w:F Q (S₁.bD (L o (Tp p))) 2,
         b7 S 2 (b7 c0 2 w)=w:=fun w=>by
        obtain⟨cw,rfl⟩:=aN w;rfl
       rw[<-hc x,<-hc y,h])
     exact qd
    let ul:O (p^a)->(S₁.bB (L o (Tp p)) 2).ker:=fun j=>
     ⟨j.1•b7 S 2 β,by
      change S₁.bB (L o (Tp p)) 2 (j.1•b7 S 2 β)=0
      rw[rg,p2,ro]⟩
    have r2:nv ul:=by{intro hp hn v1;have f2:hp.1•b7 S 2 β=hn.1•b7 S 2 β:=qZ qa v1;rw[<-rg,<-rg] at f2;have t0:=m0 f2;apply lU;by_contra hne;rcases lt_or_gt_of_ne hne with vc | hgt;{apply hr (hn.1-hp.1) (by omega) (by have:=hn.2;omega);rw[<-add_right_cancel_iff (a:=hp.1•β),<-rt,oq (by omega),ri,t0]};{apply hr (hp.1-hn.1) (by omega) (by have:=hp.2;omega);rw[<-add_right_cancel_iff (a:=hn.1•β),<-rt,oq (by omega),ri,t0]}}
    have _:qK (S₁.bB (L o (Tp p)) 2).ker:=nl _;rw[om]
    calc p^a=nk (O (p^a)):=(nn (p^a)).symm
      _<=nk (S₁.bB (L o (Tp p)) 2).ker:=
          nq ul r2
   have fg:ol (F Q (S₁.bz (L o (Tp p)) 1) 0)<=p^a/\ qL (F Q (S₁.bz (L o (Tp p)) 1) 0):=by
    let X₁:=B (W (p^a))
    let e2:F X₁ (L X₁ (Tp p)) 1 →+ Tp p:=pT (eR (d1 X₁ (L X₁ (Tp p))) 1)
      {toFun:=fun c=>c.1 (fun _=>oj 1),map_zero':=rfl,map_add':=fun _ _=>rfl}
      (by{rintro c ⟨b,rfl⟩;change(d1 X₁ (L X₁ (Tp p))).d 0 b (fun _=>oj 1)=0;rw[di,m5];have h1:(fun i:O 0=>(fun _:O 1=>oj (1:W (p^a))) i.succ) =lS:=funext fun i=>lS i;have h2:(0:O 1).contractNth (·*·) (fun _:O 1=>oj (1:W (p^a))) =lS:=funext fun i=>lS i;rw[h1,h2];simp})
    have lm:nv e2:=by
     rw[injective_iff_map_eq_zero];intro u hu;obtain⟨cu,rfl⟩:=aN u;have h1:cu.1 (fun _=>oj 1)=0:=hu;have k1:∀x y:X₁,cu.1 (fun _=>x*y)=cu.1 (fun _=>x)+cu.1 (fun _=>y):=by{intro x y;have hd:=r0 cu.2 (fun i:O 2=>if i.1=0 then x else y);rw[e4] at hd;change cu.1 (fun _=>y)-cu.1 (fun _=>x*y)+cu.1 (fun _=>x)=0 at hd;rw[<-rJ];have tt:cu.1 (fun _=>x*y)-(cu.1 (fun _=>x)+cu.1 (fun _=>y)) = -(cu.1 (fun _=>y)-cu.1 (fun _=>x*y)+cu.1 (fun _=>x)):=by{abel};rw[tt,hd,rm]};have hg:cu.1 (fun _=>1)=0:=by{have:=k1 1 1;rw[rK] at this;have t5:0=cu.1 (fun _=>1):=by{simpa using qZ (· - cu.1 (fun _=>1)) this};exact t5.symm}
     have t7:∀m:T,cu.1 (fun _=>(oj (1:W (p^a)))^m)=0:=by
      intro m;induction m with
      | zero=>simpa using hg
      | succ m so=>rw[rF,k1,so,h1,rj]
     have uf:cu=0:=by
      apply U;funext t;have ht:t=fun _=>t 0:=funext fun i=>by{rw[lX i]};rw[ht]
      have hx:t 0=(oj (1:W (p^a)))^(t 0).toAdd.val:=by
       apply su
       have f2:∀n:T,((oj (1:W (p^a)))^n).toAdd=(n:W (p^a)):=by
        intro n;induction n with
        | zero=>simp
        | succ n tq=>
         rw[rF,toAdd_mul,tq];change(n:W (p^a))+(1:W (p^a))=_;rw[oK,oz]
       rw[f2,qm]
      rw[hx];exact t7 _
     rw[uf,r8]
    have b0:∀u:F X₁ (L X₁ (Tp p)) 1,p^a•e2 u=0:=by
     intro u;obtain⟨cu,rfl⟩:=aN u;have k1:∀x y:X₁,cu.1 (fun _=>x*y)=cu.1 (fun _=>x)+cu.1 (fun _=>y):=by{intro x y;have hd:=r0 cu.2 (fun i:O 2=>if i.1=0 then x else y);rw[e4] at hd;change cu.1 (fun _=>y)-cu.1 (fun _=>x*y)+cu.1 (fun _=>x)=0 at hd;rw[<-rJ];have tt:cu.1 (fun _=>x*y)-(cu.1 (fun _=>x)+cu.1 (fun _=>y)) = -(cu.1 (fun _=>y)-cu.1 (fun _=>x*y)+cu.1 (fun _=>x)):=by{abel};rw[tt,hd,rm]};have hg:cu.1 (fun _=>1)=0:=by{have:=k1 1 1;rw[rK] at this;have t5:0=cu.1 (fun _=>1):=by{simpa using qZ (· - cu.1 (fun _=>1)) this};exact t5.symm}
     have t7:∀m:T,cu.1 (fun _=>(oj (1:W (p^a)))^m) =m•cu.1 (fun _=>oj 1):=by
      intro m;induction m with
      | zero=>simpa using hg
      | succ m so=>rw[rF,k1,so,rv]
     have u5:(oj (1:W (p^a)))^(p^a)=1:=by
      apply su
      have f2:∀n:T,((oj (1:W (p^a)))^n).toAdd=(n:W (p^a)):=by
       intro n;induction n with
       | zero=>simp
       | succ n tq=>
        rw[rF,toAdd_mul,tq];change(n:W (p^a))+(1:W (p^a))=_;rw[oK,oz]
      rw[f2,qo];rfl
     have h:=t7 (p^a);rw[u5,hg] at h;exact h.symm
    let h3:F X₁ (L X₁ (Tp p)) 1->W (p^a):=fun u=>((aa p a (e2 u)).mp (b0 u)).choose;have ca:nv h3:=fun tl tk h=>by{apply lm;have h1:=((aa p a (e2 tl)).mp (b0 tl)).choose_spec;have h2:=((aa p a (e2 tk)).mp (b0 tk)).choose_spec;rw[<-h1,<-h2];exact qZ (bg p a) h};have tb:qL (F X₁ (L X₁ (Tp p)) 1):=mj h3 ca;have r1:qL (S₁.bz (L o (Tp p)) 1).bC:=@mj _ _ tb qa qb;have tc:qL (F Q (S₁.bz (L o (Tp p)) 1) 0):=@mi _ _ r1 (b9 Q (S₁.bz (L o (Tp p)) 1)).toEquiv.symm;have _:qK (F Q (S₁.bz (L o (Tp p)) 1) 0):=nl _;refine⟨?_,tc⟩;rw[om];let te:F Q (S₁.bz (L o (Tp p)) 1) 0->W (p^a):=fun w=>h3 (b9 Q (S₁.bz (L o (Tp p)) 1) w).1;have m1:nv te:=fun w₁ w₂ h=>(b9 Q _).injective (U (ca h))
    calc nk (F Q (S₁.bz (L o (Tp p)) 1) 0)
        <=nk (W (p^a)):=nq te m1
      _=p^a:=qq (p^a)
   have e0:∀j∈mx 1 1,qL (F Q (S₁.bz (L o (Tp p)) j) (1-j)):=by{intro j hj;rw[mE] at hj;have tu:j=1:=by{omega};subst tu;exact fg.2};obtain⟨_,_,u8⟩:=S₁.bG (L o (Tp p)) 1 e0;rw[Finset.Icc_self,Finset.prod_singleton,Nat.sub_self] at u8;have tn:ol (S₁.bB (L o (Tp p)) 2).ker<=ol (F Q (S₁.bz (L o (Tp p)) 1) 0):=by{have u2:0 < ol (F o (L o (Tp p)) 1⧸(S₁.bB (L o (Tp p)) 1).range):=by{obtain⟨vd,_,_⟩:=S₁.bG (L o (Tp p)) 1 e0;exact ot};nlinarith};have t9:ol (S₁.bB (L o (Tp p)) 2).ker =ol (F Q (S₁.bz (L o (Tp p)) 1) 0):=by omega
   have sc:qC (F Q (S₁.bz (L o (Tp p)) 1) 1):=by
    have t3:∀(q:Q) (u:(S₁.bz (L o (Tp p)) 1).c),(S₁.bz (L o (Tp p)) 1).s q u=u:=by{intro q u;have r3:S₁.bN (S₁.lift q)=oc _:=by{apply oh;intro v;apply su;exact aX c (S₁.lift q) v};obtain⟨cu,rfl⟩:=aN u;apply qZ bw;apply U;funext t;rw[r3];rfl};let c1:d6 (S₁.bz (L o (Tp p)) 1) (L Q (S₁.bz (L o (Tp p)) 1).c):={a:=lk _,ms:=fun q u=>t3 q u};let k2:d6 (L Q (S₁.bz (L o (Tp p)) 1).c) (S₁.bz (L o (Tp p)) 1):={a:=lk _,ms:=fun q u=>(t3 q u).symm};have tj:qC (sA Q p 1):=(ac (G:=Q) p 1).mp (fun i ua hi=>by{have cr:i=1:=by{omega};subst cr;exact h1}) 1 rI rI;have ub:qL (S₁.bz (L o (Tp p)) 1).c:=by{obtain⟨hf,_,_⟩:=a8 (G:=B (W (p^a))) p 0;exact hf};have tf:∀u:(S₁.bz (L o (Tp p)) 1).c,∃E0:T,p^E0•u=0:=by{obtain⟨_,E0,v0⟩:=a8 (G:=B (W (p^a))) p 0;exact fun u=>⟨E0,v0 u⟩}
    have k3:qC (F Q (L Q (S₁.bz (L o (Tp p)) 1).c) 1):=
     a4 (G:=Q) p 1 (fun i ua hi=>by
      have cr:i=1:=(by omega);subst cr;exact tj)
      (S₁.bz (L o (Tp p)) 1).c tf 1 rI rI
    refine⟨fun u v=>?_⟩
    have hc:∀w:F Q (S₁.bz (L o (Tp p)) 1) 1,
      b7 k2 1 (b7 c1 1 w)=w:=fun w=>by
     obtain⟨cw,rfl⟩:=aN w;rfl
    rw[<-hc u,<-hc v,@q8 _ k3 (b7 c1 1 u) (b7 c1 1 v)]
   obtain⟨p1,sj⟩:=jc S₁ p 2 rI (fun i ua hi=>by have cr:i=1:=(by omega);subst cr;exact h1)
    (fun u j tu u4 hne=>by{omega})
    fg.2 t9
    (fun u j tu u4=>by{by_cases hj:j=1;{subst hj;have hu:u=1:=(by omega);subst hu;exact sc};{have uv:j=2:=by{omega};have uq:u=0:=by{omega};subst uv;subst uq;refine⟨fun x y=>?_⟩;obtain⟨cx,rfl⟩:=aN x;obtain⟨cy,rfl⟩:=aN y;apply qZ bw;apply U;funext t;exact @q8 _ u0 _ _}})
   have s0:ol (F o (L o (Tp p)) 2)<=k:=by
    let cc:=(S₁.bB (L o (Tp p)) 2).comp (b7 S 2);have hw:nu cc:=fun y=>by{obtain⟨x,hx⟩:=sj y;refine⟨b7 c0 2 x,?_⟩;change S₁.bB (L o (Tp p)) 2 (b7 S 2 (b7 c0 2 x))=y;have hc:b7 S 2 (b7 c0 2 x)=x:=by{obtain⟨cx,rfl⟩:=aN x;rfl};rw[hc,hx]}
    have f0:ol cc.ker=ol (S₁.bB (L o (Tp p)) 2).ker:=by
     let eK:cc.ker ≃ (S₁.bB (L o (Tp p)) 2).ker:=
      {toFun:=fun u=>⟨b7 S 2 u.1,u.2⟩,
       invFun:=fun v=>⟨b7 c0 2 v.1,by
        change S₁.bB _ 2 (b7 S 2 (b7 c0 2 v.1))=0;have hc:b7 S 2 (b7 c0 2 v.1)=v.1:=by{obtain⟨cv,ty⟩:=aN v.1;rw[<-ty];rfl}
        rw[hc];exact v.2⟩,
       left_inv:=fun u=>U (by{obtain⟨cu,uw⟩:=aN u.1;change b7 c0 2 (b7 S 2 u.1)=u.1;rw[<-uw];rfl}),right_inv:=fun v=>U (by{obtain⟨cv,ty⟩:=aN v.1;change b7 S 2 (b7 c0 2 v.1)=v.1;rw[<-ty];rfl})}
     exact oo eK
    have u7:ol cc.ker*ol (F o (L o (Tp p)) 2) =ol (sx Q p 2):=by
     have tv:qL cc.ker:=@mj _ _ td qa qb;obtain⟨tg,_,_⟩:=a8 (G:=o) p 1
     obtain⟨_,uz⟩:=@fj cc.ker _ _ _ _ _ cc.ker.subtype cc qb hw (fun y=>⟨fun hy=>⟨⟨y,hy⟩,rfl⟩,by rintro⟨⟨_,hy⟩,rfl⟩;exact hy⟩)
      tv tg
     exact uz.symm
    rw[f0] at u7
    have v7:2<=p^a:=by
     have ur:2<=p:=(Fact.out:p.Prime).two_le
     calc 2<=p^1:=by simpa using ur
       _<=p^a:=oC (by omega) ti
    have uk:0 < ol (F o (L o (Tp p)) 2):=by{obtain⟨hf,_,_⟩:=a8 (G:=o) p 1;exact ot};nlinarith
   obtain⟨E,ux,uy,b1,c2,⟨tm,ts⟩,uj,ui⟩:=ih o (p1 1 rI rI) s0;refine⟨E,ux,uy,S₁.ρ.comp b1,S₁.ρ_surj.comp c2,?_,uj,ui⟩;let cb:(S₁.ρ.comp b1).ker →* S₁.ρ.ker:={toFun:=fun g=>⟨b1 g.1,g.2⟩,map_one':=U (ra b1),map_mul':=fun x y=>U (r9 b1 x.1 y.1)};have hh:nu cb:=by{rintro⟨y,hy⟩;obtain⟨x,rfl⟩:=c2 y;exact⟨⟨x,hy⟩,rfl⟩}
   have hs:ol cb.ker=p^tm:=by
    let v3:cb.ker ≃ b1.ker:={toFun:=fun u=>⟨u.1.1,qZ qa u.2⟩,invFun:=fun v=>⟨⟨v.1,by change S₁.ρ (b1 v.1)=1;rw[v.2,ra]⟩,U v.2⟩,left_inv:=fun _=>U (U rfl),right_inv:=fun _=>U rfl}
    rw[oo v3,ts]
   have f1:ol S₁.ρ.ker=p^a:=by{let v2:B (W (p^a)) ≃ S₁.ρ.ker:={toFun:=fun v=>⟨S₁.ι v,(S₁.exact _).mpr ⟨v,rfl⟩⟩,invFun:=fun u=>((S₁.exact u.1).mp u.2).choose,left_inv:=fun v=>S₁.ι_inj ((S₁.exact (S₁.ι v)).mp ((S₁.exact _).mpr ⟨v,rfl⟩)).choose_spec,right_inv:=fun u=>U ((S₁.exact u.1).mp u.2).choose_spec};rw[<-oo v2,oo ok,om,qq]}
   have m2:ol (S₁.ρ.comp b1).ker=ol cb.ker*ol S₁.ρ.ker:=by{have hq:=q1 cb.ker;rw[oo (pY cb hh).toEquiv] at hq;rw[rz];exact hq}
   exact⟨tm+a,by rw[m2,hs,f1,rH]⟩}
lemma fx{b1 an b0:Type}[J b1][J an][J b0][qL b1][qL an][qL b0]{p:T}(f:b1 →* an)(g:an →* b0)(hf:nu f)(c2:∃a:T,ol f.ker=p^a)(c1:∃b:T,ol g.ker=p^b):∃c:T,ol (g.comp f).ker=p^c:=by
 obtain⟨a,ha⟩:=c2;obtain⟨b,hb⟩:=c1;let proj:(g.comp f).ker →* g.ker:={toFun:=fun x=>⟨f x.1,x.2⟩,map_one':=U (ra f),map_mul':=fun x y=>U (r9 f x.1 y.1)};have o:nu proj:=by{rintro⟨y,hy⟩;obtain⟨x,rfl⟩:=hf y;exact⟨⟨x,hy⟩,rfl⟩}
 have S:ol proj.ker=p^a:=by
  let eK:proj.ker ≃ f.ker:={toFun:=fun u=>⟨u.1.1,qZ qa u.2⟩,invFun:=fun v=>⟨⟨v.1,by change g (f v.1)=1;rw[v.2,ra]⟩,U v.2⟩,left_inv:=fun _=>U (U rfl),right_inv:=fun _=>U rfl}
  rw[oo eK,ha]
 have c0:ol (g.comp f).ker=ol proj.ker*ol g.ker:=by{have hq:=q1 proj.ker;rw[oo (pY proj o).toEquiv] at hq;rw[rz];exact hq}
 exact⟨a+b,by rw[c0,S,hb,rH]⟩
def aT(G₁ G₂:Type)[J G₁][J G₂]:de G₂ (G₁×G₂) G₁ where
 ι:=og G₁ G₂
 ρ:=ob G₁ G₂
 ι_inj _ _ h:=qZ pL h
 ρ_surj g₁:=⟨(g₁,1),rfl⟩
 exact g:=⟨fun h=>⟨g.2,pI h.symm rfl⟩,by rintro⟨g₂,rfl⟩;rfl⟩
lemma a0{G₁ G₂:Type}[J G₁][J G₂][qL G₁][qL G₂]{p u:T}[sv p](c0:∀j,1<=j->j<=u->qC (F G₂ (L G₂ (W p)) j))(M:ds G₁)[qL M.c](ca:∃E:T,∀m:M.c,p^E•m=0):∀i ≤ u,nw (b5 (ob G₁ G₂) M i):=by
 let S:=aT G₁ G₂;let V:ds (G₁×G₂):=d9 (ob G₁ G₂) M
 have hX:∀j,1<=j->j<=u->qC (F G₂ (d9 S.ι V) j):=by
  intro j cc cb;obtain⟨E,hE⟩:=ca;have c1:=a4 (G:=G₂) p u c0 M.c (fun m=>⟨E,hE m⟩) j cc cb;refine⟨fun a b=>?_⟩;let eF:d6 (d9 S.ι V) (L G₂ M.c):={a:=lk M.c,ms:=fun _ v=>M.s1 v};let eB:d6 (L G₂ M.c) (d9 S.ι V):={a:=lk M.c,ms:=fun _ v=>(M.s1 v).symm}
  have b0:∀w:F G₂ (d9 S.ι V) j,
    b7 eB j (b7 eF j w)=w:=fun w=>by
   obtain⟨cw,rfl⟩:=aN w;rfl
  rw[<-b0 a,<-b0 b,@q8 _ c1 (b7 eF j a) (b7 eF j b)]
 have c2:=(S.bP V u hX).1
 let b1:d6 M (S.bD V):=
  {a:=
    {toFun:=fun m=>⟨m,fun _=>M.s1 m⟩,map_zero':=U rfl,map_add':=fun _ _=>U rfl},
   ms:=fun g m=>U (by{change M.s g m=M.s (S.lift g).1 m;have h1:(S.lift g).1=g:=S.bT g;rw[h1]})}
 let o:d6 (S.bD V) M:={a:={toFun:=fun v=>v.1,map_zero':=rfl,map_add':=fun _ _=>rfl},ms:=fun g v=>by{change M.s (S.lift g).1 v.1=M.s g v.1;have h1:(S.lift g).1=g:=S.bT g;rw[h1]}};intro i hi;have cr:b5 (ob G₁ G₂) M i =(S.bB V i).comp (b7 b1 i):=by{apply li;intro x;obtain⟨cx,rfl⟩:=aN x;rfl};rw[cr]
 have an:nw (b7 b1 i):=by
  refine⟨fun a b cf=>?_,fun y=>⟨b7 o i y,?_⟩⟩
  {have hc:∀w:F G₁ M i,b7 o i (b7 b1 i w)=w:=fun w=>by
    obtain⟨cw,rfl⟩:=aN w;rfl
   rw[<-hc a,<-hc b,cf]}
  {obtain⟨cy,rfl⟩:=aN y;rfl}
 exact(c2 i hi).comp an
lemma a5{G₁ G₂:Type}[J G₁][J G₂][qL G₁][qL G₂]{p u:T}[sv p](c0:∀j,1<=j->j<=u->qC (F G₂ (L G₂ (W p)) j)):∀i ≤ u,nw (b5 (ob G₁ G₂) (L G₁ (Tp p)) i):=by
 let S:=aT G₁ G₂;let V:ds (G₁×G₂):=L (G₁×G₂) (Tp p);have b0:∀j,1<=j->j<=u->qC (F G₂ (L G₂ (Tp p)) j):=(ac (G:=G₂) p u).mpr c0;have c1:=(S.bP V u b0).1
 let b1:d6 (L G₁ (Tp p)) (S.bD V):=
  {a:=
    {toFun:=fun m=>⟨m,fun _=>rfl⟩,map_zero':=U rfl,map_add':=fun _ _=>U rfl},
   ms:=fun _ _=>U rfl}
 let o:d6 (S.bD V) (L G₁ (Tp p)):={a:={toFun:=fun v=>v.1,map_zero':=rfl,map_add':=fun _ _=>rfl},ms:=fun _ _=>rfl};intro i hi;have ca:b5 (ob G₁ G₂) (L G₁ (Tp p)) i =(S.bB V i).comp (b7 b1 i):=by{apply li;intro x;obtain⟨cx,rfl⟩:=aN x;rfl};rw[ca]
 have an:nw (b7 b1 i):=by
  refine⟨fun a b c2=>?_,fun y=>⟨b7 o i y,?_⟩⟩
  {have hc:∀w:F G₁ (L G₁ (Tp p)) i,
     b7 o i (b7 b1 i w)=w:=fun w=>by
    obtain⟨cw,rfl⟩:=aN w;rfl
   rw[<-hc a,<-hc b,c2]}
  {obtain⟨cy,rfl⟩:=aN y;rfl}
 exact(c1 i hi).comp an
lemma aw(p N:T)[sv p](o:1<=N)(r:T):∀i,1<=i->i<=N->qC (F (O r->dU p N) (L (O r->dU p N) (W p)) i):=am (jx p N o) r
structure dx(R G:Type)[qF R][J G] where
 c:Type
 bL:qD c
 bS:qR R c
 c5:qL c
 s:G->c →ₗ[R] c
 s1:∀x,s 1 x=x
 sm:∀g₁ g₂ x,s (g₁*g₂) x=s g₁ (s g₂ x)
instance kt{R G:Type}[qF R][J G](X:dx R G):qD X.c:=X.bL
instance kS{R G:Type}[qF R][J G](X:dx R G):qR R X.c:=X.bS
instance kW{R G:Type}[qF R][J G](X:dx R G):qL X.c:=X.c5
def dx.bH{R G:Type}[qF R][J G](X:dx R G):ds G where
 c:=X.c
 addCommGroup:=X.bL
 s g x:=X.s g x
 s1:=X.s1
 sm:=X.sm
 sa g x y:=(X.s g).map_add x y
 sz g:=(X.s g).map_zero
def dx.res{R G₁ G₂:Type}[qF R][J G₁][J G₂](φ:G₁ →* G₂)(X:dx R G₂):dx R G₁ where
 c:=X.c
 bL:=X.bL
 bS:=X.bS
 c5:=X.c5
 s g:=X.s (φ g)
 s1 x:=by rw[ra,X.s1]
 sm g₁ g₂ x:=by rw[r9,X.sm]
def dx.bF{R G:Type}[qF R][J G](X:dx R G)(m:T):dx R G where
 c:=O m->X.c
 bL:=@Pi.addCommGroup (O m) (fun _=>X.c) (fun _=>X.bL)
 bS:=@Pi.module (O m) (fun _=>X.c) R _ (fun _=>X.bL.toAddCommMonoid) (fun _=>X.bS)
 c5:=@pD (O m) (fun _=>X.c) _ (fun _=>X.c5)
 s g:=letI:qD X.c:=X.bL
  letI:qR R X.c:=X.bS
  {toFun:=fun f i=>X.s g (f i),map_add':=fun f₁ f₂=>funext fun i=>(X.s g).map_add (f₁ i) (f₂ i),map_smul':=fun r f=>funext fun i=>(X.s g).map_smul r (f i)}
 s1 f:=funext fun i=>X.s1 (f i)
 sm g₁ g₂ f:=funext fun i=>X.sm g₁ g₂ (f i)
def dx.prod{R G:Type}[qF R][J G](X₁ X₂:dx R G):dx R G where
 c:=X₁.c×X₂.c
 bL:=@Prod.instAddCommGroup X₁.c X₂.c X₁.bL X₂.bL
 bS:=@Prod.instModule R X₁.c X₂.c _ X₁.bL.toAddCommMonoid X₂.bL.toAddCommMonoid X₁.bS X₂.bS
 c5:=r4
 s g:=letI:=X₁.bL;letI:=X₂.bL;letI:=X₁.bS;letI:=X₂.bS
  {toFun:=fun x=>(X₁.s g x.1,X₂.s g x.2),map_add':=fun x y=>pI ((X₁.s g).map_add x.1 y.1) ((X₂.s g).map_add x.2 y.2),map_smul':=fun r x=>pI ((X₁.s g).map_smul r x.1) ((X₂.s g).map_smul r x.2)}
 s1 x:=pI (X₁.s1 x.1) (X₂.s1 x.2)
 sm g₁ g₂ x:=pI (X₁.sm g₁ g₂ x.1) (X₂.sm g₁ g₂ x.2)
def dx.bx{R G:Type}[qF R][J G](X:dx R G)(p j:T)[sv p]:ds G:=letI:=X.bL
 {c:=F (B X.c) (L (B X.c) (Tp p)) j,addCommGroup:=r4,s:=fun g α=>
   b5 (lj (X.s g⁻¹).toAddMonoidHom) (L (B X.c) (Tp p)) j α,
  s1:=fun α=>by{obtain⟨c,rfl⟩:=aN α;apply qZ bw;apply U;funext t;let o:(O j->B X.c)->Tp p:=c.1;exact qZ o (funext fun i=>su (by{change X.s (1:G)⁻¹ (t i).toAdd=(t i).toAdd;rw[rB,X.s1]}))},sm:=fun g₁ g₂ α=>by{obtain⟨c,rfl⟩:=aN α;change bw _=bw _;apply qZ bw;apply U;funext t;let o:(O j->B X.c)->Tp p:=c.1;change o _=o _;exact qZ o (funext fun i=>su (by{change X.s (g₁*g₂)⁻¹ (t i).toAdd=X.s g₂⁻¹ (X.s g₁⁻¹ (t i).toAdd);rw[mul_inv_rev,X.sm]}))},sa:=fun g α S=>r7 _ α S,sz:=fun g=>r8 _}
def aM{R G:Type}[qF R][J G]{X₁ X₂:dx R G}(p j:T)[sv p](f : @AddMonoidHom X₁.c X₂.c X₁.bL.toAddZeroClass.toAddZero X₂.bL.toAddZeroClass.toAddZero)(o:∀g x,f (X₁.s g x)=X₂.s g (f x)):d6 (X₂.bx p j) (X₁.bx p j):=letI:=X₁.bL;letI:=X₂.bL
 {a:=b5 (lj f) (L (B X₂.c) (Tp p)) j,ms:=fun g α=>by{obtain⟨c,rfl⟩:=aN α;apply qZ bw;apply U;funext t;let S:(O j->B X₂.c)->Tp p:=c.1;exact qZ S (funext fun i=>su (by{exact(o g⁻¹ (t i).toAdd).symm}))}}
def hV(M:Type)[qD M](p:T)[sv p]:F (B M) (L (B M) (Tp p)) 1 ≃+ (M →+ Tp p):=by
 let S:dW (d1 (B M) (L (B M) (Tp p))) 1 →+ (M →+ Tp p):=
  {toFun:=fun c=>
    {toFun:=fun m=>c.1 (fun _=>oj m),map_zero':=by{have o:=r0 c.2 (fun i:O 2=>if i.1=0 then (1:B M) else 1);rw[e4] at o;change c.1 (fun _=>1)-c.1 (fun _=>1*1)+c.1 (fun _=>1)=0 at o;simpa using o},map_add':=fun x y=>by{have o:=r0 c.2 (fun i:O 2=>if i.1=0 then oj x else oj y);rw[e4] at o;change c.1 (fun _=>oj y) -c.1 (fun _=>oj x*oj y) +c.1 (fun _=>oj x)=0 at o;rw[<-ofAdd_add] at o;rw[<-rJ];have ca:c.1 (fun _=>oj (x+y)) -(c.1 (fun _=>oj x)+c.1 (fun _=>oj y)) = -(c.1 (fun _=>oj y) -c.1 (fun _=>oj (x+y)) +c.1 (fun _=>oj x)):=by{abel};rw[ca,o,rm]}},
   map_zero':=li fun _=>rfl,map_add':=fun _ _=>li fun _=>rfl}
 have an:eR (d1 (B M) (L (B M) (Tp p))) 1<=S.ker:=by{rintro c ⟨b,rfl⟩;apply li;intro m;change(d1 (B M) (L (B M) (Tp p))).d 0 b (fun _=>oj m)=0;rw[di,m5];have h1:(fun i:O 0=>(fun _:O 1=>oj m) i.succ) =lS:=funext fun i=>lS i;have h2:(0:O 1).contractNth (·*·) (fun _:O 1=>oj m) =lS:=funext fun i=>lS i;rw[h1,h2];simp};let b0:F (B M) (L (B M) (Tp p)) 1 →+ (M →+ Tp p):=pT _ S an
 let cb:(M →+ Tp p) →+ F (B M) (L (B M) (Tp p)) 1:=
  {toFun:=fun φ=>bw ⟨(fun t=>φ (t 0).toAdd:(d1 (B M) (L (B M) (Tp p))).obj 1),by
    let b1:(d1 (B M) (L (B M) (Tp p))).obj 1:=fun t=>φ (t 0).toAdd;change(d1 (B M) (L (B M) (Tp p))).d 1 b1=0;funext t;have ht:t=fun i:O 2=>if i.1=0 then t 0 else t 1:=funext fun i=>by{fin_cases i <;> rfl};rw[ht,e4];change φ (t 1).toAdd-φ ((t 0*t 1).toAdd)+φ (t 0).toAdd=0
    rw[toAdd_mul,r7];abel⟩,
   map_zero':=by{rw[<-r8 bw];apply qZ bw;apply U;funext _;rfl},map_add':=fun c1 c0=>by{rw[<-r7 bw];apply qZ bw;apply U;funext _;rfl}}
 exact
  {toFun:=b0,invFun:=cb,left_inv:=fun u=>by{obtain⟨c,rfl⟩:=aN u;apply qZ bw;apply U;funext t;have ht:t=fun _=>t 0:=funext fun i=>by{rw[lX i]};conv_rhs=>{rw[ht]};rfl},right_inv:=fun φ=>li fun m=>rfl,map_add':=b0.map_add}
def aZ{R G:Type}[qF R][J G](p:T)[sv p]{X P V:dx R G}(ι:X.c →ₗ[R] P.c)(π:P.c →ₗ[R] V.c)(cu:P.c →ₗ[R] X.c)(b1:V.c →ₗ[R] P.c)(ca:∀g x,ι (X.s g x)=P.s g (ι x))(c2:∀g u,π (P.s g u)=V.s g (π u))(cx:∀x,cu (ι x)=x)(cc:∀v,π (b1 v)=v)(an:∀u,π u=0↔∃x,ι x=u):eE (V.bx p 1) (P.bx p 1) (X.bx p 1):=by
 let eX:(X.bx p 1).c ≃+ (X.c →+ Tp p):=hV X.c p;let eP:(P.bx p 1).c ≃+ (P.c →+ Tp p):=hV P.c p;let eV:(V.bx p 1).c ≃+ (V.c →+ Tp p):=hV V.c p;have c1:∀g x,ι.toAddMonoidHom (X.s g x)=P.s g (ι.toAddMonoidHom x):=ca;have c0:∀g u,π.toAddMonoidHom (P.s g u)=V.s g (π.toAddMonoidHom u):=c2;let e0:d6 (P.bx p 1) (X.bx p 1):=aM p 1 ι.toAddMonoidHom c1;let cz:d6 (V.bx p 1) (P.bx p 1):=aM p 1 π.toAddMonoidHom c0;have S:∀ α:(P.bx p 1).c,eX (e0.a α)=(eP α).comp ι.toAddMonoidHom:=by{intro α;obtain⟨c,rfl⟩:=aN α;apply li;intro a;rfl};have o:∀ α:(V.bx p 1).c,eP (cz.a α)=(eV α).comp π.toAddMonoidHom:=by{intro α;obtain⟨c,rfl⟩:=aN α;apply li;intro a;rfl}
 refine
  {i:=cz,p:=e0,i_inj:=fun cr cf h=>by{apply eV.injective;apply li;intro v;have h':=qZ (fun u=>eP u (b1 v)) h;rw[o cr,o cf] at h';simpa[cc v] using h'},p_surj:=fun β=>by{refine⟨eP.symm ((eX β).comp cu.toAddMonoidHom),?_⟩;apply eX.injective;rw[S,eP.apply_symm_apply];apply li;intro x;change eX β (cu (ι x))=eX β x;rw[cx x]},exact:=fun γ=>by{constructor;{intro f1;have cw:(eP γ).comp ι.toAddMonoidHom=0:=by{have:=qZ eX f1;rw[S γ,r8] at this;exact this};refine⟨eV.symm ((eP γ).comp b1.toAddMonoidHom),?_⟩;apply eP.injective;rw[o,eV.apply_symm_apply];apply li;intro u;have cy:π (u-b1 (π u))=0:=by{rw[rb,cc,rk]};obtain⟨x,hx⟩:=(an _).mp cy;have hu:u=b1 (π u)+ι x:=by{rw[hx];abel};conv_rhs=>{rw[hu]};rw[r7];have h0:eP γ (ι x)=0:=qZ (fun f:X.c →+ Tp p=>f x) cw;rw[h0,rj];rfl};{rintro⟨α,rfl⟩;apply eX.injective;rw[S,o,r8];apply li;intro x;change eV α (π (ι x))=0;rw[(an (ι x)).mpr ⟨x,rfl⟩,r8]}}}
lemma iB(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y](o:Y →ₗ[W (p^e)] Y):∀(m:T) (S:m<=N) (b:O m->db p N e he) (φ:eu p N Y) (x:ke p N), dj p N e he m S b (fun u=>o (φ u)) x=o (dj p N e he m S b φ x):=by
 intro m
 induction m with
 | zero=>intro _ _ _ _;rfl
 | succ m ih=>
  intro S b φ x;dsimp only[dj];simp only[dA,rd,rf]
  refine mn rfl fun y _=>?_
  rw[ih (by omega)]
def iZ(p N e:T)[sv p](he:1<=e){H:Type}[J H](Y:dx (W (p^e)) H):dx (W (p^e)) (H×dM p N e he):=letI:=Y.bL;letI:=Y.bS;letI:=Y.c5
 {c:=eu p N Y.c,bL:=r4,bS:=r4,c5:=r4,s:=fun ha=>
   {toFun:=fun φ=>jK p N e he ha.2 (fun x=>Y.s ha.1 (φ x)),map_add':=fun S o=>by{have b1:(fun x=>Y.s ha.1 ((S+o) x)) =(fun x=>Y.s ha.1 (S x))+(fun x=>Y.s ha.1 (o x)):=funext fun x=>(Y.s ha.1).map_add (S x) (o x);rw[b1];exact h9 p N e he N rI ha.2 _ _},
    map_smul':=fun r φ=>by
     have c0:(fun x=>Y.s ha.1 ((r•φ) x))=r•(fun x=>Y.s ha.1 (φ x)):=funext fun x=>(Y.s ha.1).map_smul r (φ x);rw[c0,q0]
     have b0:∀(m:T) (hm:m<=N) (b:O m->db p N e he) (ψ:eu p N Y.c),dj p N e he m hm b (r•ψ)=r•dj p N e he m hm b ψ:=by{intro m hm b ψ;induction m with|zero=>rfl|succ m ih=>{dsimp only[dj];rw[ih (by omega),ki]}}
     exact b0 N rI ha.2 _},
  s1:=fun φ=>by{change jK p N e he 1 (fun x=>Y.s 1 (φ x))=φ;have h1:(fun x=>Y.s 1 (φ x))=φ:=funext fun x=>Y.s1 (φ x);rw[h1];exact fR p N e he N rI φ},sm:=fun g₁ g₂ φ=>by{change jK p N e he (g₁.2*g₂.2) (fun x=>Y.s (g₁.1*g₂.1) (φ x)) =jK p N e he g₁.2 (fun x=>Y.s g₁.1 (jK p N e he g₂.2 (fun u=>Y.s g₂.1 (φ u)) x));have an:(fun x=>Y.s g₁.1 (jK p N e he g₂.2 (fun u=>Y.s g₂.1 (φ u)) x)) =jK p N e he g₂.2 (fun u=>Y.s (g₁.1*g₂.1) (φ u)):=by{funext x;change Y.s g₁.1 (dj p N e he N rI g₂.2 (fun u=>Y.s g₂.1 (φ u)) x) =dj p N e he N rI g₂.2 (fun u=>Y.s (g₁.1*g₂.1) (φ u)) x;rw[<-iB p N e he (Y.s g₁.1) N rI g₂.2];congr 1;funext u;exact(Y.sm g₁.1 g₂.1 (φ u)).symm};rw[an];exact gr p N e he N rI g₁.2 g₂.2 _}}
lemma h6{A P₀ Z₀:Type}[J A][qD P₀][qD Z₀](φ:A->(P₀ →+ P₀))(h1:φ 1=lk P₀)(cb:∀a b,φ (a*b)=(φ a).comp (φ b))(p w j:T)[sv p](cw:qC (F A (hI A φ h1 cb Z₀ p j) w))(b0:F (B (P₀×Z₀)) (L (B (P₀×Z₀)) (Tp p)) j →+F (B Z₀) (L (B Z₀) (Tp p)) j)(c0:∀ α,b0 α =b5
    ({toFun:=fun z:B Z₀=>oj ((0:P₀),z.toAdd),map_one':=rfl,map_mul':=fun _ _=>qZ oj (pI (rj (0:P₀)).symm rfl)} :B Z₀ →* B (P₀×Z₀))
    (L (B (P₀×Z₀)) (Tp p)) j α)
  (K:ds A)
  (hK_car:K.c=b0.ker)
  (hK_add:∀x y:K.c,(cast hK_car (x+y):b0.ker).1 =(cast hK_car x:b0.ker).1+(cast hK_car y:b0.ker).1)
  (hK_smul:∀(a:A) (x:K.c),(cast hK_car (K.s a x):b0.ker).1 =b5 ({toFun:=fun pz:B (P₀×Z₀)=>oj (φ a⁻¹ pz.toAdd.1,pz.toAdd.2),map_one':=qZ oj (pI (r8 (φ a⁻¹)) rfl),map_mul':=fun _ _=>qZ oj (pI (r7 (φ a⁻¹) _ _) rfl)} :B (P₀×Z₀) →* B (P₀×Z₀)) (L (B (P₀×Z₀)) (Tp p)) j (cast hK_car x:b0.ker).1) :
  qC (F A K w):=by
 let cy:=hI A φ h1 cb Z₀ p j;let an:B P₀×B Z₀ ≃* B (P₀×Z₀):={toFun:=fun ab=>oj (ab.1.toAdd,ab.2.toAdd),invFun:=fun pz=>(oj pz.toAdd.1,oj pz.toAdd.2),left_inv:=fun _=>pI rfl rfl,right_inv:=fun _=>rfl,map_mul':=fun _ _=>rfl};let o:K.c->b0.ker:=fun x=>cast hK_car x;let S:b0.ker->K.c:=fun y=>cast hK_car.symm y;have c2:∀y,o (S y)=y:=fun y=>cast_cast hK_car.symm hK_car y;have ca:∀x,S (o x)=x:=fun x=>cast_cast hK_car hK_car.symm x;have c1:(o 0).1=0:=by{have h0:=hK_add 0 0;rw[rj] at h0;have h1:=qZ (fun u=>u-(o 0).1) h0;simpa using h1.symm}
 let eF:d6 K cy:=
  {a:=
    {toFun:=fun x=>
      ⟨b5 an.toMonoidHom (L (B (P₀×Z₀)) (Tp p)) j (o x).1,by
       have b1:b5 (og (B P₀) (B Z₀)) (sw _ p) j (b5 an.toMonoidHom (L (B (P₀×Z₀)) (Tp p)) j (o x).1) =b0 (o x).1:=by{rw[c0];obtain⟨c,hc⟩:=aN (o x).1;rw[<-hc];rfl}
       exact b1.trans (o x).2⟩,
     map_zero':=U (by{change b5 an.toMonoidHom (L (B (P₀×Z₀)) (Tp p)) j (o 0).1=0;rw[c1,r8]}),map_add':=fun x y=>U (by{change b5 an.toMonoidHom (L (B (P₀×Z₀)) (Tp p)) j (o (x+y)).1 =b5 an.toMonoidHom (L (B (P₀×Z₀)) (Tp p)) j (o x).1 +b5 an.toMonoidHom (L (B (P₀×Z₀)) (Tp p)) j (o y).1;rw[hK_add x y,r7]})},
   ms:=fun a x=>by
    apply U;have cz:=hK_smul a x;obtain⟨c,hc⟩:=aN (o x).1
    let y:fM P₀ Z₀ p j:=
     ⟨b5 an.toMonoidHom (L (B (P₀×Z₀)) (Tp p)) j (o x).1,by
      have b1:b5 (og (B P₀) (B Z₀)) (sw _ p) j (b5 an.toMonoidHom (L (B (P₀×Z₀)) (Tp p)) j (o x).1) =b0 (o x).1:=by{rw[c0,<-hc];rfl}
      exact b1.trans (o x).2⟩
    have hy:y.1=b5 an.toMonoidHom (L (B (P₀×Z₀)) (Tp p)) j (bw c):=qZ (b5 an.toMonoidHom (L (B (P₀×Z₀)) (Tp p)) j) hc.symm;change b5 an.toMonoidHom (L (B (P₀×Z₀)) (Tp p)) j (o (K.s a x)).1 =(f6 p j (φ a⁻¹) y).1;rw[show(o (K.s a x)).1=_ from cz,<-hc]
    have e1:f6 p j (φ a⁻¹) y =f6 p j (φ a⁻¹) ⟨b5 an.toMonoidHom (L (B (P₀×Z₀)) (Tp p)) j (bw c),by rw[<-hy];exact y.2⟩:=qZ (f6 p j (φ a⁻¹)) (U hy)
    rw[e1];rfl}
 let eB:d6 cy K:=
  {a:=
    {toFun:=fun y=>
      S ⟨b5 an.symm.toMonoidHom (sw _ p) j y.1,by
       have b1:b0 (b5 an.symm.toMonoidHom (sw _ p) j y.1) =b5 (og (B P₀) (B Z₀)) (sw _ p) j y.1:=by{rw[c0];obtain⟨c,hc⟩:=aN y.1;rw[<-hc];rfl}
       exact b1.trans y.2⟩,
     map_zero':=by{apply Function.LeftInverse.injective ca;change o (S _)=o 0;rw[c2];apply U;change b5 an.symm.toMonoidHom (sw _ p) j (0:F _ _ j)=(o 0).1;rw[r8,c1]},map_add':=fun cf cc=>by{apply Function.LeftInverse.injective ca;change o (S _)=o (S _+S _);rw[c2];apply U;change b5 an.symm.toMonoidHom (sw _ p) j (cf.1+cc.1) =(cast hK_car (S _+S _)).1;rw[hK_add];dsimp only[S];rw[cast_cast,cast_cast,cast_eq,cast_eq,r7]}},
   ms:=fun a y=>by{apply Function.LeftInverse.injective ca;change o (S _)=o (K.s a (S _));rw[c2];apply U;change b5 an.symm.toMonoidHom (sw _ p) j (f6 p j (φ a⁻¹) y).1 =(cast hK_car (K.s a (S _))).1;rw[hK_smul];dsimp only[S];rw[cast_cast];rcases y with ⟨y,hy⟩;obtain⟨c,rfl⟩:=aN y;rfl}}
 refine⟨fun x y=>?_⟩;have hc:∀u:F A K w,b7 eB w (b7 eF w u)=u:=fun u=>by{obtain⟨cu,rfl⟩:=aN u;change bw _=bw cu;apply qZ bw;apply U;funext g;apply Function.LeftInverse.injective ca;change o (S _)=o (cu.1 g);rw[c2];apply U;obtain⟨cr,e0⟩:=aN (o (cu.1 g)).1;change b5 an.symm.toMonoidHom _ j (b5 an.toMonoidHom _ j (o (cu.1 g)).1) =(o (cu.1 g)).1;rw[<-e0];rfl};rw[<-hc x,<-hc y,@q8 _ cw (b7 eF w x) (b7 eF w y)]
lemma ic(p N e:T)[sv p](hN:1<=N)(he:1<=e){H:Type}[J H][qL H](Y Z:dx (W (p^e)) H){v j:T}(hv:v < N)(e2:1<=j)(e1:j<=N):let P:=iZ p N e he Y
  let Z':=Z.res (ob H (dM p N e he))
  let an:d6 (d9 (ob H (dM p N e he)) (Z.bx p j)) ((P.prod Z').bx p j):=aM (X₁:=P.prod Z') (X₂:=Z') p j
    {toFun:=fun pz=>pz.2,map_zero':=rfl,map_add':=fun _ _=>rfl}
    (fun _ _=>rfl)
  nw
   ((b7 an v).comp (b5 (ob H (dM p N e he)) (Z.bx p j) v)):=by
 let A:=dM p N e he;let P:=iZ p N e he Y;let Z':=Z.res (ob H A)
 let an:d6 (d9 (ob H A) (Z.bx p j)) ((P.prod Z').bx p j):=aM (X₁:=P.prod Z') (X₂:=Z') p j
   {toFun:=fun pz=>pz.2,map_zero':=rfl,map_add':=fun _ _=>rfl}
   (fun _ _=>rfl)
 let o:d6 ((P.prod Z').bx p j) (d9 (ob H A) (Z.bx p j)):=aM (X₁:=Z') (X₂:=P.prod Z') p j
   {toFun:=fun z=>(0,z),map_zero':=rfl,map_add':=fun _ _=>pI (rj 0).symm rfl}
   (fun g z=>pI (by{change(0:eu p N Y.c)=dj p N e he N rI g.2 (fun _=>Y.s g.1 0);have h0:(fun _:ke p N=>Y.s g.1 0)=0:=funext fun _=>(Y.s g.1).map_zero;rw[h0,gX]}) rfl)
 have cw:o.comp an=bq _:=by{have cr:(o.comp an).a=(bq _).a:=by{apply li;intro α;obtain⟨c,rfl⟩:=aN α;rfl};cases hc:o.comp an;cases hid:bq (d9 (ob H A) (Z.bx p j));rw[hc,hid] at cr;simp only[d6.mk.injEq];exact cr}
 let b0:ds (H×A):=
  {c:=o.a.ker,addCommGroup:=r4,s:=fun g α=>
    ⟨((P.prod Z').bx p j).s g α.1,by
     change o.a (((P.prod Z').bx p j).s g α.1)=0;rw[o.ms];have h0:o.a α.1=0:=α.2
     rw[h0,ds.sz]⟩,
   s1:=fun α=>U (((P.prod Z').bx p j).s1 α.1),sm:=fun g₁ g₂ α=>U (((P.prod Z').bx p j).sm g₁ g₂ α.1),sa:=fun g α β=>U (((P.prod Z').bx p j).sa g α.1 β.1),sz:=fun g=>U (((P.prod Z').bx p j).sz g)}
 let S:=aT H A
 have c0:∀w < N,qC (F A (d9 S.ι b0) w):=by
  intro w hw
  exact h6 (A:=A) (P₀:=eu p N Y.c) (Z₀:=Z.c) (gE p N e he (Y:=Y.c)) (iX p N e he) (iY p N e he) p w j (kI p N e hN he (Y:=Y.c) (Z:=Z.c) hw e2 e1) o.a (fun α=>by{obtain⟨c,rfl⟩:=aN α;rfl}) (d9 S.ι b0) rfl (fun _ _=>rfl) (fun a x=>by{rcases x with ⟨x,hx⟩;obtain⟨c,rfl⟩:=aN x;apply qZ bw;apply U;funext t;let cf:(O j->B (eu p N Y.c×Z.c))->Tp p:=c.1;refine qZ cf (funext fun r=>su (pI ?_ ?_));{change jK p N e he a⁻¹ (fun u=>Y.s (1:H)⁻¹ ((t r).toAdd.1 u)) =jK p N e he a⁻¹ (t r).toAdd.1;have h1:(fun u=>Y.s (1:H)⁻¹ ((t r).toAdd.1 u))=(t r).toAdd.1:=funext fun u=>by{rw[rB,Y.s1]};rw[h1]};{change Z.s (1:H)⁻¹ (t r).toAdd.2=(t r).toAdd.2;rw[rB];exact Z.s1 _}})
 have c2:qC (F (H×A) b0 v):=by{apply S.bV b0 v;intro w hw;have hA:=c0 w (by omega);refine⟨fun x y=>?_⟩;obtain⟨cx,rfl⟩:=aN x;obtain⟨cy,rfl⟩:=aN y;apply qZ bw;apply U;funext t;exact @q8 _ hA _ _}
 have c1:nw (b7 an v):=by
  refine⟨fun x y e0=>?_,fun y=>⟨b7 o v y,?_⟩⟩;{have h1:=qZ (b7 o v) e0;rw[<-ln,<-aJ,<-ln,<-aJ,cw,aS] at h1;exact h1}
  {rw[<-rJ]
   let cb:d6 ((P.prod Z').bx p j) b0:=
    {a:=
      {toFun:=fun α=>⟨an.a (o.a α)-α,by
        change o.a (an.a (o.a α)-α)=0;rw[rb];have h1:o.a (an.a (o.a α)) =o.a α:=qZ (fun h:d6 _ _=>h.a (o.a α)) cw
        rw[h1,rk]⟩,
       map_zero':=U (by change an.a (o.a 0)-0=0;simp),
       map_add':=fun a b=>U (by{change an.a (o.a (a+b))-(a+b) =(an.a (o.a a)-a) +(an.a (o.a b)-b);rw[r7,r7];abel})},
     ms:=fun g α=>U (by{change an.a (o.a (((P.prod Z').bx p j).s g α)) -((P.prod Z').bx p j).s g α =((P.prod Z').bx p j).s g (an.a (o.a α)-α);rw[o.ms,an.ms,ds.smul_sub]})}
   let cc:d6 b0 ((P.prod Z').bx p j):={a:=o.a.ker.subtype,ms:=fun _ _=>rfl};have cv:b7 an v (b7 o v y)-y =b7 cc v (b7 cb v y):=by{obtain⟨cy,rfl⟩:=aN y;change bw _-bw cy=_;rw[<-rb];apply qZ bw;apply U;funext t;rfl}
   rw[cv,@q8 _ c2 (b7 cb v y) 0,r8]}
 obtain⟨k,rfl⟩:=oG (by omega:j≠0);obtain⟨cu,EZ,f0⟩:=a8 (G:=B Z.c) p k;have _:qL (Z.bx p (k+1)).c:=cu;have ca:nw (b5 (ob H A) (Z.bx p (k+1)) v):=a0 (G₁:=H) (G₂:=A) (p:=p) (u:=N) (gG p N e hN he) (Z.bx p (k+1)) ⟨EZ,f0⟩ v (by omega);exact c1.comp ca
lemma iI(p N e:T)[sv p](hN:1<=N)(he:1<=e){H:Type}[J H][qL H](Y:dx (W (p^e)) H){v j:T}(hv:v < N)(cc:1<=j)(c2:j<=N):qC (F (H×dM p N e he) ((iZ p N e he Y).bx p j) v):=by
 let Z0:dx (W (p^e)) H:={c:=PUnit,bL:=r4,bS:=r4,c5:=r4,s:=fun _=>0,s1:=fun _=>rfl,sm:=fun _ _ _=>rfl};have b1:=ic p N e hN he Y Z0 hv cc c2;obtain⟨k,rfl⟩:=oG (by omega:j≠0);have S:qC (Z0.bx p (k+1)).c:=by{refine⟨fun a b=>?_⟩;rw[<-rJ];let d:F (B PUnit) (L (B PUnit) (Tp p)) (k+1):=a-b;have h1:ol (B PUnit)•d=0:=ah (L (B PUnit) (Tp p)) k d;have c0:ol (B PUnit)=1:=Nat.card_eq_one_iff_unique.mpr ⟨⟨fun _ _=>rfl⟩,⟨1⟩⟩;rw[c0,rs] at h1;exact h1};have o:qC (F H (Z0.bx p (k+1)) v):=by{refine⟨fun a b=>?_⟩;obtain⟨ca,rfl⟩:=aN a;obtain⟨cb,rfl⟩:=aN b;apply qZ bw;apply U;funext t;exact @q8 _ S _ _};let P:=iZ p N e he Y;let b0:=Z0.res (ob H (dM p N e he));have an:qC (F (H×dM p N e he) ((P.prod b0).bx p (k+1)) v):=by{refine⟨fun a b=>?_⟩;obtain⟨a',rfl⟩:=b1.2 a;obtain⟨b',rfl⟩:=b1.2 b;rw[@q8 _ o a' b']}
 let e1:d6 (P.bx p (k+1)) ((P.prod b0).bx p (k+1)):=aM (X₁:=P.prod b0) (X₂:=P) p (k+1)
   {toFun:=fun pz=>pz.1,map_zero':=rfl,map_add':=fun _ _=>rfl} (fun _ _=>rfl)
 let e2:d6 ((P.prod b0).bx p (k+1)) (P.bx p (k+1)):=aM (X₁:=P) (X₂:=P.prod b0) p (k+1)
   {toFun:=fun x=>(x,PUnit.unit),map_zero':=rfl,map_add':=fun _ _=>rfl} (fun _ _=>rfl)
 refine⟨fun a b=>?_⟩
 have hc:∀w:F (H×dM p N e he) (P.bx p (k+1)) v,
   b7 e2 v (b7 e1 v w)=w:=fun w=>by
  obtain⟨cw,rfl⟩:=aN w;apply qZ bw;apply U;funext g;obtain⟨cr,cf⟩:=aN (cw.1 g);change b5 _ _ (k+1) (b5 _ _ (k+1) (cw.1 g))=cw.1 g;rw[<-cf];rfl
 rw[<-hc a,<-hc b,@q8 _ an (b7 e1 v a) (b7 e1 v b)]
def ek(Q:Type)[J Q](p N e:T)[sv p](he:1<=e):T->Type
 | 0=>Q
 | a+1=>ek Q p N e he a×dM p N e he
instance jW(Q:Type)[J Q](p N e:T)[sv p](he:1<=e):∀a:T,J (ek Q p N e he a)
 | 0=>inferInstanceAs (J Q)
 | a+1=>@Prod.instGroup _ _ (jW Q p N e he a) r4
instance jD(Q:Type)[J Q][qL Q](p N e:T)[sv p](he:1<=e):∀a:T,qL (ek Q p N e he a)
 | 0=>inferInstanceAs (qL Q)
 | a+1=>by{have _:=jD Q p N e he a;exact inferInstanceAs (qL (_×_))}
def aW{Q:Type}[J Q]{p N e:T}[sv p]{he:1<=e}(a:T):ek Q p N e he (a+1) →* ek Q p N e he a:=ob (ek Q p N e he a) (dM p N e he)
def ba{Q:Type}[J Q]{p N e:T}[sv p]{he:1<=e}:∀a:T,ek Q p N e he a →* Q
 | 0=>oc Q
 | a+1=>(ba a).comp (aW a)
def gd{Q o:Type}[J Q][J o](a:T):(Q×(O a->o))×o ≃* Q×(O (a+1)->o) where
 toFun p:=(p.1.1,fun i=>if h:i.1 < a then p.1.2 ⟨i.1,h⟩ else p.2)
 invFun qf:=((qf.1,fun i=>qf.2 ⟨i.1,by omega⟩),qf.2 ⟨a,by omega⟩)
 left_inv p:=pI (pI rfl (funext fun i=>rU i.2)) (rV (rY a))
 right_inv qf:=
  pI rfl (funext fun i=>by
   dsimp only;by_cases h:i.1 < a;{exact rU h}
   {have hi:i=⟨a,by omega⟩:=lU (show i.1=a by have:=i.2;omega)
    rw[rV h,hi]})
 map_mul' p₁ p₂:=pI rfl (funext fun i=>by{dsimp only[pN,pB];split_ifs <;> rfl})
def ek.cd{Q:Type}[J Q]{p N e:T}[sv p]{he:1<=e}:∀a:T,ek Q p N e he a →* Q×(O a->dU p N)
 | 0=>
  {toFun:=fun q=>(q,lS),map_one':=pI rfl (funext fun i=>lS i),map_mul':=fun _ _=>pI rfl (funext fun i=>lS i)}
 | a+1=>
  (gd a).toMonoidHom.comp ((ek.cd a).prodMap (dM.cd p N e he))
lemma ek.cn{Q:Type}[J Q]{p N e:T}[sv p]{he:1<=e}:∀a:T,nu (ek.cd (Q:=Q) (p:=p) (N:=N) (e:=e) (he:=he) a)
 | 0=>fun⟨q,_⟩=>⟨q,pI rfl (funext fun i=>lS i)⟩
 | a+1=>
  (gd a).surjective.comp ((ek.cn (Q:=Q) (p:=p) (N:=N) (e:=e) (he:=he) a).prodMap (dM.cn p N e he))
lemma ek.bY{Q:Type}[J Q][qL Q]{p N e:T}[sv p]{he:1<=e}:∀a:T,∃r:T,ol (ek.cd (Q:=Q) (p:=p) (N:=N) (e:=e) (he:=he) a).ker=p^r
 | 0=>⟨0,by
  rw[rD]
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y=>U (by{have hx:(x.1:Q)=1:=qZ pJ (show(x.1,lS)=(1,(1:O 0->dU p N)) from x.2);have hy:(y.1:Q)=1:=qZ pJ (show(y.1,lS)=(1,(1:O 0->dU p N)) from y.2);exact hx.trans hy.symm})⟩,⟨1⟩⟩⟩
 | a+1=>by
  obtain⟨b1,an⟩:=ek.bY (Q:=Q) (p:=p) (N:=N) (e:=e) (he:=he) a;obtain⟨b0,S⟩:=dM.bY p N e he;let f:=ek.cd (Q:=Q) (p:=p) (N:=N) (e:=e) (he:=he) a;let g:=dM.cd p N e he
  let eK:(ek.cd (Q:=Q) (p:=p) (N:=N) (e:=e) (he:=he) (a+1)).ker ≃ f.ker×g.ker:=
   {toFun:=fun x=>
     let c0:(f.prodMap g) x.1=1:=(gd a).injective (by{have hx:(gd a) ((f.prodMap g) x.1)=1:=x.2;rw[ra];exact hx})
     (⟨x.1.1,qZ pJ c0⟩,⟨x.1.2,qZ pL c0⟩),
    invFun:=fun o=>
     ⟨(o.1.1,o.2.1),by
      change(gd a) (f o.1.1,g o.2.1)=1;have h1:f o.1.1=1:=o.1.2;have h2:g o.2.1=1:=o.2.2
      rw[h1,h2];exact ra (gd a)⟩,
    left_inv:=fun _=>U rfl,right_inv:=fun _=>pI (U rfl) (U rfl)}
  exact⟨b1+b0,by rw[oo eK,pb,an,S,rH]⟩
lemma a3{Q:Type}[J Q][qL Q](p N e:T)[sv p](hN:1<=N)(he:1<=e):∀(a i:T),i<=N->nw (b5 (ba (Q:=Q) (p:=p) (N:=N) (e:=e) (he:=he) a)
    (sw Q p) i):=by
 intro a
 induction a with
 | zero=>
  intro i _
  have hid:b5 (ba (Q:=Q) (p:=p) (N:=N) (e:=e) (he:=he) 0)
    (sw Q p) i=lk _:=by
   apply li;intro x;obtain⟨cx,rfl⟩:=aN x;rfl
  rw[hid];exact Function.bijective_id
 | succ a S=>
  intro i hi
  have o:b5 (ba (Q:=Q) (p:=p) (N:=N) (e:=e) (he:=he) (a+1)) (sw Q p) i =(b5 (aW a) (L (ek Q p N e he a) (Tp p)) i).comp
     (b5 (ba a) (sw Q p) i):=by
   apply li;intro x;obtain⟨cx,rfl⟩:=aN x;rfl
  rw[o];exact(a5 (G₁:=ek Q p N e he a) (G₂:=dM p N e he) (gG p N e hN he) i hi).comp (S i hi)
def ho{R H:Type}[qF R][J H][qL H](X:dx R H):dx R H:=letI:=X.bL;letI:=X.bS;letI:=X.c5
 {c:=H->X.c,bL:=r4,bS:=r4,c5:=r4,s:=fun h=>
   {toFun:=fun f g=>f (g*h),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl},
  s1:=fun f=>funext fun g=>by{simp},sm:=fun h₁ h₂ f=>funext fun g=>by{simp[ry]}}
def fS(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H):dx (W (p^e)) (H×dM p N e he):=iZ p N e he (ho X)
def eg(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H):X.c →ₗ[W (p^e)] (fS p N e he X).c:=let u:X.c →ₗ[W (p^e)] (H->X.c):=
  {toFun:=fun z g=>X.s g z,map_add':=fun S o=>funext fun g=>(X.s g).map_add S o,map_smul':=fun r z=>funext fun g=>(X.s g).map_smul r z}
 (g1 p N e (Y:=H->X.c)).comp u
lemma fd(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(g:H×dM p N e he)(z:X.c):eg p N e he X (X.s g.1 z)=(fS p N e he X).s g (eg p N e he X z):=by
 have o:(fun x:ke p N=>(ho X).s g.1 (eg p N e he X z x)) =eg p N e he X (X.s g.1 z):=by{funext x h;change(if x=(fun _=>none) then (fun k=>X.s k z) else (0:H->X.c)) (h*g.1) =(if x=(fun _=>none) then (fun k=>X.s k (X.s g.1 z)) else (0:H->X.c)) h;split_ifs;{exact X.sm h g.1 z};{rfl}}
 change eg p N e he X (X.s g.1 z) =jK p N e he g.2 (fun x=>(ho X).s g.1 (eg p N e he X z x));rw[o];exact(jR p N e he g.2 _).symm
def fO(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H):(fS p N e he X).c →ₗ[W (p^e)] X.c where
 toFun φ:=jo p N e φ 1
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma fl(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(z:X.c):fO p N e he X (eg p N e he X z)=z:=by{change jo p N e (g1 p N e (fun g=>X.s g z)) 1=z;rw[jT];exact X.s1 z}
def hZ(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H):dx (W (p^e)) (H×dM p N e he):=let P:=fS p N e he X
 let K:qG (W (p^e)) P.c:=nO (eg p N e he X);have o:∀g:H×dM p N e he,K<=K.comap (P.s g):=by{intro g u hu;obtain⟨z,rfl⟩:=hu;exact⟨X.s g.1 z,fd p N e he X g z⟩}
 {c:=P.c⧸K,bL:=r4,bS:=r4,c5:=ml (q3 K) (q7 K),s:=fun g=>Submodule.mapQ K K (P.s g) (o g),s1:=fun q=>by{obtain⟨u,rfl⟩:=q7 K q;change q3 K (P.s 1 u)=q3 K u;rw[P.s1]},sm:=fun g₁ g₂ q=>by{obtain⟨u,rfl⟩:=q7 K q;change q3 K (P.s (g₁*g₂) u)=q3 K (P.s g₁ (P.s g₂ u));rw[P.sm]}}
def gk(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H):(fS p N e he X).c →ₗ[W (p^e)] (hZ p N e he X).c:=q3 (nO (eg p N e he X))
lemma fQ(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(g:H×dM p N e he)(u:(fS p N e he X).c):gk p N e he X ((fS p N e he X).s g u) =(hZ p N e he X).s g (gk p N e he X u):=rfl
lemma j8(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H):nu (gk p N e he X):=q7 _
lemma fP(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(u:(fS p N e he X).c):gk p N e he X u=0↔∃z:X.c,eg p N e he X z=u:=by{change q3 (nO (eg p N e he X)) u=0↔_;rw[Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero];rfl}
def kp(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H):(hZ p N e he X).c →ₗ[W (p^e)] (fS p N e he X).c:=let f:(fS p N e he X).c →ₗ[W (p^e)] (fS p N e he X).c:=nU-(eg p N e he X).comp (fO p N e he X)
 Submodule.liftQ (nO (eg p N e he X)) f (by{rintro u ⟨z,rfl⟩;change eg p N e he X z-eg p N e he X (fO p N e he X (eg p N e he X z))=0;rw[fl,rk]})
lemma jn(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(v:(hZ p N e he X).c):gk p N e he X (kp p N e he X v)=v:=by{obtain⟨u,rfl⟩:=j8 p N e he X v;change gk p N e he X (u-eg p N e he X (fO p N e he X u))=_;rw[rb,(fP p N e he X _).mpr ⟨_,rfl⟩,rl]}
def kv(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H):eE (d9 (ob H (dM p N e he)) X.bH) (fS p N e he X).bH (hZ p N e he X).bH where
 i:={a:=(eg p N e he X).toAddMonoidHom,ms:=fun g z=>fd p N e he X g z}
 p:={a:=(gk p N e he X).toAddMonoidHom,ms:=fun g u=>fQ p N e he X g u}
 i_inj:=fun S o h=>by{have h1:=fl p N e he X S;have h2:=fl p N e he X o;exact h1.symm.trans ((qZ (fO p N e he X) h).trans h2)}
 p_surj:=j8 p N e he X
 exact:=fP p N e he X
def g3{Q:Type}[J Q][qL Q](p N e:T)[sv p](he:1<=e)(o:dx (W (p^e)) Q):∀a:T,dx (W (p^e)) (ek Q p N e he a)
 | 0=>o
 | a+1=>hZ p N e he (g3 p N e he o a)
variable {R G:Type} [qF R] [J G]
def l6{P V:dx R G}(o:P.c →ₗ[R] V.c)(t:T):qG R (O (t+1)->P.c) where
 carrier:={u | ∀k:O (t+1),o (u k)=o (u 0)}
 add_mem' {u v} hu hv k:=by{change o (u k+v k)=o (u 0+v 0);rw[r7,r7,hu k,hv k]}
 zero_mem' k:=by simp
 smul_mem' r {u} hu k:=by{change o (r•u k)=o (r•u 0);rw[rf,rf,hu k]}
def dB{P V:dx R G}(S:P.c →ₗ[R] V.c)(o:∀g u,S (P.s g u)=V.s g (S u))(t:T):dx R G where
 c:=l6 S t
 bL:=r4
 bS:=r4
 c5:=r4
 s g:=
  {toFun:=fun u=>⟨fun k=>P.s g (u.1 k),fun k=>by
    rw[o,o,u.2 k]⟩,
   map_add':=fun u v=>U (funext fun k=>(P.s g).map_add (u.1 k) (v.1 k)),map_smul':=fun r u=>U (funext fun k=>(P.s g).map_smul r (u.1 k))}
 s1 u:=U (funext fun k=>P.s1 (u.1 k))
 sm g₁ g₂ u:=U (funext fun k=>P.sm g₁ g₂ (u.1 k))
def e5{P V:dx R G}(S:P.c →ₗ[R] V.c)(o:∀g u,S (P.s g u)=V.s g (S u))(t:T)(i:O (t+2)):(dB S o (t+1)).c →+ (dB S o t).c where
 toFun u:=⟨fun k=>u.1 (i.succAbove k),fun k=>by{rw[u.2 (i.succAbove k),u.2 (i.succAbove 0)]}⟩
 map_zero':=U (funext fun _=>rfl)
 map_add' _ _:=U (funext fun _=>rfl)
lemma dP{P V:dx R G}(S:P.c →ₗ[R] V.c)(o:∀g u,S (P.s g u)=V.s g (S u))(t:T)(i:O (t+2))(g:G)(u:(dB S o (t+1)).c):e5 S o t i ((dB S o (t+1)).s g u) =(dB S o t).s g (e5 S o t i u):=rfl
def fh{P V:dx R G}(S:P.c →ₗ[R] V.c)(o:∀g u,S (P.s g u)=V.s g (S u))(p j:T)[sv p](t:T):d6 ((dB S o t).bx p j) ((dB S o (t+1)).bx p j) where
 a:={toFun:=fun α=>∑i:O (t+2),(-1:I)^i.1•(aM p j (e5 S o t i) (dP S o t i)).a α,map_zero':=by{simp},map_add':=fun a b=>by{simp[r7,rp,mu]}}
 ms g α:=by
  change ∑i:O (t+2),(-1:I)^i.1•(aM p j (e5 S o t i) (dP S o t i)).a (((dB S o t).bx p j).s g α) =((dB S o (t+1)).bx p j).s g (∑i:O (t+2),(-1:I)^i.1•(aM p j (e5 S o t i) (dP S o t i)).a α);rw[ds.smul_sum]
  refine mn rfl fun i _=>?_
  rw[ds.smul_zsmul,(aM p j (e5 S o t i) (dP S o t i)).ms]
def gJ{P V:dx R G}(S:P.c →ₗ[R] V.c)(o:∀g u,S (P.s g u)=V.s g (S u))(p j:T)[sv p]:d6 (V.bx p j) ((dB S o 0).bx p j):=aM (X₁:=dB S o 0) (X₂:=V) p j
 {toFun:=fun u=>S (u.1 0),map_zero':=r8 S,map_add':=fun u v=>r7 S (u.1 0) (v.1 0)}
 (fun g u=>o g (u.1 0))
lemma iD{P V:dx R G}(S:P.c →ₗ[R] V.c)(o:∀g u,S (P.s g u)=V.s g (S u))(p j:T)[sv p](α:(V.bx p j).c):(fh S o p j 0).a ((gJ S o p j).a α)=0:=by{change ∑i:O 2,(-1:I)^i.1•_=0;rw[lW];simp only[lV,rD,rQ,lY,rE,rO];rw[add_neg_eq_zero];obtain⟨c,rfl⟩:=aN α;apply qZ bw;apply U;funext u;let cf:(O j->B V.c)->Tp p:=c.1;refine qZ cf (funext fun r=>su ?_);change S ((u r).toAdd.1 1)=_;exact(u r).toAdd.2 1}
lemma jp{n:T}(i:O (n+1))(k:O n):(i.succAbove k).1=if k.1 < i.1 then k.1 else k.1+1:=by{simp only[Fin.succAbove,Fin.lt_def,m4];split_ifs <;> rfl}
lemma iu{t:T}{a:O (t+3)}{b:O (t+2)}(o:a.1<=b.1)(k:O (t+1)):a.succAbove (b.succAbove k)=b.succ.succAbove ((⟨a.1,by omega⟩:O (t+2)).succAbove k):=by{apply lU;simp only[jp,lZ];split_ifs <;> omega}
lemma jN{P V:dx R G}(S:P.c →ₗ[R] V.c)(o:∀g u,S (P.s g u)=V.s g (S u))(p j:T)[sv p](t:T)(α:((dB S o t).bx p j).c):(fh S o p j (t+1)).a ((fh S o p j t).a α)=0:=by
 let f:O (t+3)->O (t+2)->((dB S o (t+2)).bx p j).c:=fun a b=>(-1:I)^(a.1+b.1)•(aM p j (e5 S o (t+1) a) (dP S o (t+1) a)).a ((aM p j (e5 S o t b) (dP S o t b)).a α)
 have cv:(fh S o p j (t+1)).a ((fh S o p j t).a α) =∑ab:O (t+3)×O (t+2),f ab.1 ab.2:=by
  rw[ns];change ∑a:O (t+3),(-1:I)^a.1•(aM p j _ _).a (∑b:O (t+2),(-1:I)^b.1•(aM p j _ _).a α)=_
  refine mn rfl fun a _=>?_
  rw[rd,mD]
  refine mn rfl fun b _=>?_
  rw[rh,<-s9,<-rH]
 rw[cv];let c2:qM (O (t+3)×O (t+2)):=Finset.univ.filter fun ab=>ab.1.1<=ab.2.1;let ca:qM (O (t+3)×O (t+2)):=Finset.univ.filter fun ab=>¬ab.1.1<=ab.2.1;have cb:∑ab:O (t+3)×O (t+2),f ab.1 ab.2 =(∑ab∈c2,f ab.1 ab.2)+∑ab∈ca,f ab.1 ab.2:=by{rw[<-Finset.sum_filter_add_sum_filter_not mA (fun ab:O (t+3)×O (t+2)=>ab.1.1<=ab.2.1)]};rw[cb]
 have cu:∑ab∈ca,f ab.1 ab.2=∑ab∈c2,-f ab.1 ab.2:=by
  symm
  refine Finset.sum_bij (fun ab b1=>
   (ab.2.succ,(⟨ab.1.1,by
    have cw:ab.1.1<=ab.2.1:=(Finset.mem_filter.mp b1).2
    have hb:=ab.2.2;omega⟩:O (t+2)))) ?_ ?_ ?_ ?_
  {intro ab b1;have cw:ab.1.1<=ab.2.1:=(Finset.mem_filter.mp b1).2;simp only[ca,n2,mq,true_and,lZ];omega};{intro c1 h₁ c0 h₂ heq;have h1:c1.2.succ=c0.2.succ:=qZ pJ heq;have h2:c1.1.1=c0.1.1:=qZ (fun p=>p.2.1) heq;exact pI (lU h2) (Fin.succ_injective _ h1)}
  {intro an b0
   have hgt:¬an.1.1<=an.2.1:=(Finset.mem_filter.mp b0).2;have cz:=an.1.2;have cy:=an.2.2
   refine⟨(an.2.castSucc,⟨an.1.1-1,by omega⟩),?_,?_⟩
   {simp only[c2,n2,mq,true_and,m4];omega}
   {apply pI;{apply lU;change(an.1.1-1)+1=an.1.1;omega};{apply lU;rfl}}}
  {intro ab b1
   have b0:ab.1.1<=ab.2.1:=(Finset.mem_filter.mp b1).2;have hb:=ab.2.2;dsimp only[f]
   have cc:(aM p j (e5 S o (t+1) ab.2.succ) (dP S o (t+1) ab.2.succ)).a ((aM p j (e5 S o t ⟨ab.1.1,by omega⟩)
      (dP S o t ⟨ab.1.1,by omega⟩)).a α) =
     (aM p j (e5 S o (t+1) ab.1) (dP S o (t+1) ab.1)).a
     ((aM p j (e5 S o t ab.2)
      (dP S o t ab.2)).a α):=by
    obtain⟨c,rfl⟩:=aN α;apply qZ bw;apply U;funext u;let cf:(O j->B (dB S o t).c)->Tp p:=c.1;change cf _=cf _;refine qZ cf (funext fun r=>su (U (funext fun k=>?_)))
    change(u r).toAdd.1 (ab.2.succ.succAbove ((⟨ab.1.1,by omega⟩:O (t+2)).succAbove k)) =(u r).toAdd.1 (ab.1.succAbove (ab.2.succAbove k))
    rw[iu b0]
   rw[cc];have cr:(-1:I)^(ab.2.succ.1+ab.1.1)=-((-1:I)^(ab.1.1+ab.2.1)):=by{have h1:ab.2.succ.1+ab.1.1=(ab.1.1+ab.2.1)+1:=by{simp;omega};rw[h1,rF];ring}
   rw[cr,rP]}
 rw[cu,mR,rR]
def kX{P V:dx R G}(π:P.c →ₗ[R] V.c)(S:∀g u,π (P.s g u)=V.s g (π u))(o:V.c →ₗ[R] P.c)(b0:∀v,π (o v)=v)(t:T):(dB π S t).c →+ (dB π S (t+1)).c where
 toFun u:=⟨m6 (o (π (u.1 0))) u.1,fun k=>by{refine m6 ?_ ?_ k;{rfl};{intro l;change π (u.1 l)=π (o (π (u.1 0)));rw[b0,u.2 l]}}⟩
 map_zero':=U (funext fun k=>by{refine m6 ?_ (fun _=>rfl) k;change o (π 0)=0;rw[r8,r8]})
 map_add' u v:=U (funext fun k=>by{refine m6 ?_ ?_ k;{change o (π (u.1 0+v.1 0))=o (π (u.1 0))+o (π (v.1 0));rw[r7,r7]};{intro l;rfl}})
lemma g8{P V:dx R G}(S:P.c →ₗ[R] V.c)(o:∀g u,S (P.s g u)=V.s g (S u))(an:V.c →ₗ[R] P.c)(c2:∀v,S (an v)=v)(p j:T)[sv p]:nv (gJ S o p j).a/\ (∀x,(fh S o p j 0).a x=0↔∃a,(gJ S o p j).a a=x)/\ (∀t x,(fh S o p j (t+1)).a x=0↔
   ∃a,(fh S o p j t).a a=x):=by
 let cc:V.c →+ (dB S o 0).c:={toFun:=fun v=>⟨fun _=>an v,fun _=>rfl⟩,map_zero':=U (funext fun _=>r8 an),map_add':=fun v₁ v₂=>U (funext fun _=>r7 an v₁ v₂)};let h0:((dB S o 0).bx p j).c →+ (V.bx p j).c:=b5 (lj cc) _ j;let h:∀t:T,((dB S o (t+1)).bx p j).c →+ ((dB S o t).bx p j).c:=fun t=>b5 (lj (kX S o an c2 t)) _ j;have b0:∀a,h0 ((gJ S o p j).a a)=a:=fun a=>by{obtain⟨c,rfl⟩:=aN a;apply qZ bw;apply U;funext u;let cf:(O j->B V.c)->Tp p:=c.1;exact qZ cf (funext fun r=>su (c2 (u r).toAdd))}
 have b1:∀x,h 0 ((fh S o p j 0).a x) +
   (gJ S o p j).a (h0 x)=x:=fun x=>by
  change h 0 (∑i:O 2,(-1:I)^i.1•(aM p j _ _).a x)+_=x;rw[lW,r7];simp only[lV,rD,rQ,lY,rE,rO,rc];have cw:h 0 ((aM p j (e5 S o 0 0) (dP S o 0 0)).a x)=x:=by{obtain⟨c,rfl⟩:=aN x;apply qZ bw;apply U;funext u;let cf:(O j->B (dB S o 0).c)->Tp p:=c.1;exact qZ cf (funext fun r=>su (U (funext fun k=>by{rw[lX k]})))};have cv:h 0 ((aM p j (e5 S o 0 1) (dP S o 0 1)).a x) =(gJ S o p j).a (h0 x):=by{obtain⟨c,rfl⟩:=aN x;apply qZ bw;apply U;funext u;let cf:(O j->B (dB S o 0).c)->Tp p:=c.1;exact qZ cf (funext fun r=>su (U (funext fun k=>by{rw[lX k];rfl})))};rw[cw,cv];abel
 have cb:∀t x,h (t+1) ((fh S o p j (t+1)).a x) +
   (fh S o p j t).a (h t x)=x:=fun t x=>by
  change h (t+1) (∑i:O (t+3),(-1:I)^i.1•(aM p j _ _).a x) +∑k:O (t+2),(-1:I)^k.1•(aM p j _ _).a (h t x)=x;rw[ma,r7,rd];simp only[lV,rD,rQ,lZ];have c0:h (t+1) ((aM p j (e5 S o (t+1) 0) (dP S o (t+1) 0)).a x)=x:=by{obtain⟨c,rfl⟩:=aN x;apply qZ bw;apply U;funext u;let cf:(O j->B (dB S o (t+1)).c)->Tp p:=c.1;exact qZ cf (funext fun r=>su (U (funext fun k=>rfl)))}
  have ca:∀k:O (t+2),h (t+1) ((-1:I)^(k.1+1)•(aM p j (e5 S o (t+1) k.succ) (dP S o (t+1) k.succ)).a x) = -((-1:I)^k.1•(aM p j (e5 S o t k) (dP S o t k)).a (h t x)):=by{intro k;rw[rh,rF,mul_neg_one,rP];congr 2;obtain⟨c,rfl⟩:=aN x;apply qZ bw;apply U;funext u;let cf:(O j->B (dB S o (t+1)).c)->Tp p:=c.1;refine qZ cf (funext fun r=>su (U (funext fun l=>?_)));refine m6 ?_ ?_ l;{change an (S ((u r).toAdd.1 0))=an (S ((u r).toAdd.1 (k.succAbove 0)));rw[(u r).toAdd.2 (k.succAbove 0)]};{intro l';change m6 (an (S ((u r).toAdd.1 0))) (u r).toAdd.1 (k.succ.succAbove l'.succ) =(u r).toAdd.1 (k.succAbove l');rw[Fin.succ_succAbove_succ];rfl}}
  rw[c0];simp_rw[ca];rw[mR];abel
 refine⟨fun cu cr ha=>by{rw[<-b0 cu,<-b0 cr,ha]},fun x=>?_,fun t x=>?_⟩;{constructor;{intro hx;refine⟨h0 x,?_⟩;have:=b1 x;rwa[hx,r8,ri] at this};{rintro⟨a,rfl⟩;exact iD S o p j a}};{constructor;{intro hx;refine⟨h t x,?_⟩;have:=cb t x;rwa[hx,r8,ri] at this};{rintro⟨a,rfl⟩;exact jN S o p j t a}}
def i6{P V:dx R G}(S:P.c →ₗ[R] V.c)(o:∀g u,S (P.s g u)=V.s g (S u))(p j:T)[sv p](t:T):ds G where
 c:=(fh S o p j t).a.ker
 addCommGroup:=r4
 s g x:=
  ⟨((dB S o t).bx p j).s g x.1,by
   change(fh S o p j t).a (((dB S o t).bx p j).s g x.1)=0
   rw[(fh S o p j t).ms,x.2,ds.sz]⟩
 s1 x:=U (((dB S o t).bx p j).s1 x.1)
 sm g₁ g₂ x:=U (((dB S o t).bx p j).sm g₁ g₂ x.1)
 sa g x y:=U (((dB S o t).bx p j).sa g x.1 y.1)
 sz g:=U (((dB S o t).bx p j).sz g)
def i7{P V:dx R G}(S:P.c →ₗ[R] V.c)(o:∀g u,S (P.s g u)=V.s g (S u))(an:V.c →ₗ[R] P.c)(b0:∀v,S (an v)=v)(p j:T)[sv p](t:T):eE (i6 S o p j t) ((dB S o t).bx p j) (i6 S o p j (t+1)) where
 i:={a:=(fh S o p j t).a.ker.subtype,ms:=fun _ _=>rfl}
 p:=
  {a:=
    {toFun:=fun x=>⟨(fh S o p j t).a x,jN S o p j t x⟩,map_zero':=U (r8 _),map_add':=fun a b=>U (r7 _ a b)},
   ms:=fun g x=>U ((fh S o p j t).ms g x)}
 i_inj:=qb
 p_surj:=fun⟨y,hy⟩=>by{obtain⟨x,hx⟩:=((g8 S o an b0 p j).2.2 t y).mp hy;exact⟨x,U hx⟩}
 exact x:=⟨fun hx=>⟨⟨x,qZ qa hx⟩,rfl⟩,by rintro⟨⟨_,hx⟩,rfl⟩;exact U hx⟩
def gI{X P V:dx R G}(_ι:X.c →ₗ[R] P.c)(π:P.c →ₗ[R] V.c)(o:P.c →ₗ[R] X.c)(S:∀g u,π (P.s g u)=V.s g (π u))(t:T):(dB π S t).c →+ (P.prod (X.bF t)).c where
 toFun u:=(u.1 0,fun l:O t=>o (u.1 l.succ-u.1 l.castSucc))
 map_zero':=pI rfl (funext fun _=>by{change o (0-0)=0;simp})
 map_add' u v:=pI rfl (funext fun l=>by{change o ((u.1 l.succ+v.1 l.succ)-(u.1 l.castSucc+v.1 l.castSucc)) =o (u.1 l.succ-u.1 l.castSucc)+o (v.1 l.succ-v.1 l.castSucc);have b0:(u.1 l.succ+v.1 l.succ)-(u.1 l.castSucc+v.1 l.castSucc) =(u.1 l.succ-u.1 l.castSucc)+(v.1 l.succ-v.1 l.castSucc):=by{abel};rw[b0,r7]})
def gf{X P V:dx R G}(ι:X.c →ₗ[R] P.c)(π:P.c →ₗ[R] V.c)(o:∀g u,π (P.s g u)=V.s g (π u))(an:∀u,π u=0↔∃x,ι x=u)(t:T):(P.prod (X.bF t)).c →+ (dB π o t).c where
 toFun pv:=
  ⟨fun k:O (t+1)=>pv.1+∑l:O t,if l.1 < k.1 then ι (pv.2 l) else 0,fun k=>by
   rw[r7,rd]
   have h0:∑l:O t,π (if l.1 < k.1 then ι (pv.2 l) else 0)=0:=mz fun l _=>by{split_ifs;{exact(an _).mpr ⟨pv.2 l,rfl⟩};{exact r8 π}}
   have b1:∑l:O t,π (if l.1 < (0:O (t+1)).1 then ι (pv.2 l) else 0)=0:=mz fun l _=>by simp
   rw[h0,r7,rd,b1]⟩
 map_zero':=U (funext fun k=>by{change(0:P.c)+∑l:O t,(if l.1 < k.1 then ι 0 else 0)=0;simp})
 map_add' pv₁ pv₂:=U (funext fun k=>by{change(pv₁.1+pv₂.1)+∑l:O t,(if l.1 < k.1 then ι (pv₁.2 l+pv₂.2 l) else 0) =(pv₁.1+∑l:O t,if l.1 < k.1 then ι (pv₁.2 l) else 0) +(pv₂.1+∑l:O t,if l.1 < k.1 then ι (pv₂.2 l) else 0);have S:(∑l:O t,if l.1 < k.1 then ι (pv₁.2 l+pv₂.2 l) else 0) =(∑l:O t,if l.1 < k.1 then ι (pv₁.2 l) else 0) +∑l:O t,if l.1 < k.1 then ι (pv₂.2 l) else 0:=by{rw[<-mu];refine mn rfl fun l _=>by{split_ifs <;> simp[r7]}};rw[S];abel})
lemma f8{X P V:dx R G}(ι:X.c →ₗ[R] P.c)(π:P.c →ₗ[R] V.c)(S:P.c →ₗ[R] X.c)(an:∀g x,ι (X.s g x)=P.s g (ι x))(o:∀g u,π (P.s g u)=V.s g (π u))(c0:∀x,S (ι x)=x)(b0:∀u,π u=0↔∃x,ι x=u)(t:T)(g:G)(u:(dB π o t).c):gI ι π S o t ((dB π o t).s g u) = (P.prod (X.bF t)).s g (gI ι π S o t u):=by{refine pI rfl (funext fun l=>?_);have c1:π (u.1 l.succ-u.1 l.castSucc)=0:=by{rw[rb,u.2 l.succ,u.2 l.castSucc,rk]};obtain⟨x,hx⟩:=(b0 _).mp c1;change S (P.s g (u.1 l.succ)-P.s g (u.1 l.castSucc)) =X.s g (S (u.1 l.succ-u.1 l.castSucc));rw[<-(P.s g).map_sub,<-hx,<-an,c0,c0]}
lemma ig{X P V:dx R G}(ι:X.c →ₗ[R] P.c)(π:P.c →ₗ[R] V.c)(an:∀g x,ι (X.s g x)=P.s g (ι x))(o:∀g u,π (P.s g u)=V.s g (π u))(S:∀u,π u=0↔∃x,ι x=u)(t:T)(g:G)(pv:(P.prod (X.bF t)).c):gf ι π o S t ((P.prod (X.bF t)).s g pv) = (dB π o t).s g (gf ι π o S t pv):=by
 apply U;funext k;change P.s g pv.1+∑l:O t,(if l.1 < k.1 then ι (X.s g (pv.2 l)) else 0) =P.s g (pv.1+∑l:O t,if l.1 < k.1 then ι (pv.2 l) else 0);rw[r7,rd]
 congr 1;refine mn rfl fun l _=>?_
 split_ifs;{exact an g (pv.2 l)};{exact(r8 (P.s g)).symm}
lemma ie{X P V:dx R G}(ι:X.c →ₗ[R] P.c)(π:P.c →ₗ[R] V.c)(an:P.c →ₗ[R] X.c)(o:∀g u,π (P.s g u)=V.s g (π u))(c2:∀x,an (ι x)=x)(S:∀u,π u=0↔∃x,ι x=u)(t:T)(u:(dB π o t).c):gf ι π o S t (gI ι π an o t u)=u:=by
 apply U;funext k;have c0:∀l:O t,ι (an (u.1 l.succ-u.1 l.castSucc))=u.1 l.succ-u.1 l.castSucc:=by{intro l;have cb:π (u.1 l.succ-u.1 l.castSucc)=0:=by{rw[rb,u.2 l.succ,u.2 l.castSucc,rk]};obtain⟨x,hx⟩:=(S _).mp cb;rw[<-hx,c2]};change u.1 0+∑l:O t,(if l.1 < k.1 then ι (an (u.1 l.succ-u.1 l.castSucc)) else 0)=u.1 k;simp_rw[c0]
 have c1:∀(m:T) (hm:m<=t),u.1 0+∑l:O t,(if l.1 < m then u.1 l.succ-u.1 l.castSucc else 0)=u.1 ⟨m,by omega⟩:=by
  intro m hm
  induction m with
  | zero=>simp
  | succ m ih=>
   let lm:O t:=⟨m,by omega⟩
   have b0:(∑l:O t,if l.1 < m+1 then u.1 l.succ-u.1 l.castSucc else 0) =(∑l:O t,if l.1 < m then u.1 l.succ-u.1 l.castSucc else 0) +(u.1 ⟨m+1,by omega⟩-u.1 ⟨m,by omega⟩):=by
    have cf:∀l:O t,(if l.1 < m+1 then u.1 l.succ-u.1 l.castSucc else 0) =(if l.1 < m then u.1 l.succ-u.1 l.castSucc else 0) +(if l=lm then u.1 ⟨m+1,by omega⟩-u.1 ⟨m,by omega⟩ else 0):=by
     intro l;by_cases ca:l.1 < m;{have hne:l≠lm:=fun h=>by{have:=qZ m9 h;change l.1=m at this;omega};rw[rW (by omega),rW ca,rX hne,rj]}
     {by_cases heq:l=lm
      {subst heq;change(if m < m+1 then _ else _)=(if m < m then _ else _)+_;rw[rW (Nat.lt_succ_self m),rX (rY m),ri,rW rfl];rfl}
      {have hnot:¬l.1 < m+1:=fun cv=>heq (lU (show l.1=m by omega))
       rw[rX hnot,rX ca,rX heq,rj]}}
    simp_rw[cf,mu];congr 1
    rw[Finset.sum_ite_eq' mA lm (fun _=>u.1 ⟨m+1,by omega⟩-u.1 ⟨m,by omega⟩)]
    simp
   rw[b0,<-rx,ih (by omega)];abel
 exact c1 k.1 (by omega)
lemma i8{X P V:dx R G}(ι:X.c →ₗ[R] P.c)(π:P.c →ₗ[R] V.c)(an:P.c →ₗ[R] X.c)(o:∀g u,π (P.s g u)=V.s g (π u))(c1:∀x,an (ι x)=x)(S:∀u,π u=0↔∃x,ι x=u)(t:T)(pv:(P.prod (X.bF t)).c):gI ι π an o t (gf ι π o S t pv)=pv:=by
 apply pI;{change pv.1+∑l:O t,(if l.1 < 0 then ι (pv.2 l) else 0)=pv.1;simp}
 {funext l
  change an ((pv.1+∑r:O t,if r.1 < l.1+1 then ι (pv.2 r) else 0) -(pv.1+∑r:O t,if r.1 < l.1 then ι (pv.2 r) else 0))=pv.2 l
  have b0:(pv.1+∑r:O t,if r.1 < l.1+1 then ι (pv.2 r) else 0) -(pv.1+∑r:O t,if r.1 < l.1 then ι (pv.2 r) else 0)=ι (pv.2 l):=by{rw[add_sub_add_left_eq_sub,<-mY];rw[mr l];{simp};{intro r _ hne;by_cases c0:r.1 < l.1;{rw[rW (by omega),rW c0,rk]};{have hnot:¬r.1 < l.1+1:=fun ca=>hne (lU (by omega));rw[rX hnot,rX c0,rk]}};{intro hm;exact rZ (mq _) hm}}
  rw[b0,c1]}
lemma iF(p N e:T)[sv p](he:1<=e){Y:Type}[qD Y][qR (W (p^e)) Y]{m:T}(i:O m):∀(k:T) (hk:k<=N) (b:O k->db p N e he) (φ:eu p N (O m->Y)) (x:ke p N), dj p N e he k hk b φ x i=dj p N e he k hk b (fun u=>φ u i) x:=by
 intro k
 induction k with
 | zero=>intro _ _ _ _;rfl
 | succ k o=>
  intro hk b φ x;dsimp only[dj,dA];rw[mG]
  refine mn rfl fun y _=>?_
  dsimp only[px];rw[o (by omega)]
lemma fw{R H:Type}[qF R][J H](X:dx R H)(p j m u v:T)[sv p](h:qC (F H ((X.bF (m*u)).bx p j) v)):qC (F H (((X.bF m).bF u).bx p j) v):=by
 let o:(X.bF (m*u)).c ≃+ ((X.bF m).bF u).c:={toFun:=fun f r i=>f (finProdFinEquiv (i,r)),invFun:=fun g k=>g (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1,left_inv:=fun f=>funext fun k=>qZ f (finProdFinEquiv.apply_symm_apply k),right_inv:=fun g=>funext fun r=>funext fun i=>by{simp},map_add':=fun _ _=>rfl};let S:d6 (((X.bF m).bF u).bx p j) ((X.bF (m*u)).bx p j):=aM p j o.toAddMonoidHom (fun _ _=>rfl);let mB:d6 ((X.bF (m*u)).bx p j) (((X.bF m).bF u).bx p j):=aM p j o.symm.toAddMonoidHom (fun _ _=>rfl);refine⟨fun a b=>?_⟩
 have hc:∀w:F H (((X.bF m).bF u).bx p j) v,
   b7 mB v (b7 S v w)=w:=fun w=>by
  obtain⟨cw,rfl⟩:=aN w;apply qZ bw;apply U;funext g;obtain⟨cr,an⟩:=aN (cw.1 g);change mB.a (S.a (cw.1 g))=cw.1 g;rw[<-an];change bw _=bw cr;apply qZ bw;apply U;funext s;let cf:(O j->B ((X.bF m).bF u).c)->Tp p:=cr.1;exact qZ cf (funext fun r=>su (o.apply_symm_apply (s r).toAdd))
 rw[<-hc a,<-hc b,@q8 _ h (b7 S v a) (b7 S v b)]
def ga(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(m:T):((X.bF m).res (ob H (dM p N e he))).c →ₗ[W (p^e)] ((fS p N e he X).bF m).c where
 toFun f i:=eg p N e he X (f i)
 map_add' f₁ f₂:=funext fun i=>r7 _ (f₁ i) (f₂ i)
 map_smul' r f:=funext fun i=>rf _ r (f i)
def gc(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(m:T):((fS p N e he X).bF m).c →ₗ[W (p^e)] ((hZ p N e he X).bF m).c where
 toFun f i:=gk p N e he X (f i)
 map_add' f₁ f₂:=funext fun i=>r7 _ (f₁ i) (f₂ i)
 map_smul' r f:=funext fun i=>rf _ r (f i)
def h4(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(m:T):((fS p N e he X).bF m).c →ₗ[W (p^e)] ((X.bF m).res (ob H (dM p N e he))).c where
 toFun f i:=fO p N e he X (f i)
 map_add' f₁ f₂:=funext fun i=>r7 _ (f₁ i) (f₂ i)
 map_smul' r f:=funext fun i=>rf _ r (f i)
def jm(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(m:T):((hZ p N e he X).bF m).c →ₗ[W (p^e)] ((fS p N e he X).bF m).c where
 toFun f i:=kp p N e he X (f i)
 map_add' f₁ f₂:=funext fun i=>r7 _ (f₁ i) (f₂ i)
 map_smul' r f:=funext fun i=>rf _ r (f i)
lemma j9(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(m:T)(g:H×dM p N e he)(f:((X.bF m).res (ob H (dM p N e he))).c):ga p N e he X m (((X.bF m).res (ob H (dM p N e he))).s g f) =((fS p N e he X).bF m).s g (ga p N e he X m f):=funext fun i=>fd p N e he X g (f i)
lemma h5(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(m:T)(g:H×dM p N e he)(f:((fS p N e he X).bF m).c):gc p N e he X m (((fS p N e he X).bF m).s g f) =((hZ p N e he X).bF m).s g (gc p N e he X m f):=funext fun i=>fQ p N e he X g (f i)
lemma g9(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(m:T)(f:((X.bF m).res (ob H (dM p N e he))).c):h4 p N e he X m (ga p N e he X m f)=f:=funext fun i=>fl p N e he X (f i)
lemma i0(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(m:T)(f:((hZ p N e he X).bF m).c):gc p N e he X m (jm p N e he X m f)=f:=funext fun i=>jn p N e he X (f i)
lemma gQ(p N e:T)[sv p](he:1<=e){H:Type}[J H][qL H](X:dx (W (p^e)) H)(m:T)(f:((fS p N e he X).bF m).c):gc p N e he X m f=0↔∃z,ga p N e he X m z=f:=by{constructor;{intro S;have o:∀i,∃z,eg p N e he X z=f i:=fun i=>(fP p N e he X (f i)).mp (r0 S i);exact⟨fun i=>(o i).choose,funext fun i=>(o i).choose_spec⟩};{rintro⟨z,rfl⟩;funext i;exact(fP p N e he X _).mpr ⟨z i,rfl⟩}}
lemma iR{H:Type}[J H][qL H](p N e:T)[sv p](hN:1<=N)(he:1<=e)(X:dx (W (p^e)) H)(j m:T)(sj:1<=j)(sc:j<=N):let an:=gc p N e he X m
  let o:=h5 p N e he X m;let S:=h4 p N e he X m;let A:=dM p N e he;let Zm:T->dx (W (p^e)) H:=fun t=>(X.bF m).bF t
  (∀(t v:T),v < N->∃(e2:F H ((Zm t).bx p j) v →+ F (H×A) ((dB an o t).bx p j) v),nw e2/\ ∀x,e2 x =b7 (aM (X₁:=dB an o t) (X₂:=(Zm t).res (ob H A)) p j
      {toFun:=fun w l=>S (w.1 l.succ-w.1 l.castSucc),map_zero':=funext fun _=>by{change S (0-0)=0;simp},map_add':=fun w₁ w₂=>funext fun l=>by{change S ((w₁.1 l.succ+w₂.1 l.succ)-(w₁.1 l.castSucc+w₂.1 l.castSucc)) =S (w₁.1 l.succ-w₁.1 l.castSucc)+S (w₂.1 l.succ-w₂.1 l.castSucc);have h3:(w₁.1 l.succ+w₂.1 l.succ)-(w₁.1 l.castSucc+w₂.1 l.castSucc) =(w₁.1 l.succ-w₁.1 l.castSucc)+(w₂.1 l.succ-w₂.1 l.castSucc):=by{abel};rw[h3,r7]}}
      (fun g w=>qZ pL (f8 (ga p N e he X m) an S (j9 p N e he X m) o (g9 p N e he X m) (gQ p N e he X m) t g w))) v
      (b5 (ob H A) ((Zm t).bx p j) v x))/\
  (∀v < N,qC (F (H×A) ((dB an o 0).bx p j) v))/\
  (∀w,qC (F (H×A) (i6 an o p j 0) w)->
   qC (F (H×A) (((hZ p N e he X).bF m).bx p j) w)):=by
 let A:=dM p N e he;let Ha:=H×A;let Pa:=fS p N e he X;let Xa:=hZ p N e he X;let Xm:dx (W (p^e)) Ha:=(X.bF m).res (ob H A);let Pm:dx (W (p^e)) Ha:=Pa.bF m;let Vm:dx (W (p^e)) Ha:=Xa.bF m;let e1:=ga p N e he X m;let an:=gc p N e he X m;let S:=h4 p N e he X m;let hm:=jm p N e he X m;have c0:=j9 p N e he X m;have o:=h5 p N e he X m;have c2:=g9 p N e he X m;have fg:=i0 p N e he X m;have b0:=gQ p N e he X m;let Ym:dx (W (p^e)) H:=(ho X).bF m;let Zm:T->dx (W (p^e)) H:=fun t=>(X.bF m).bF t
 have cc:∀(t v:T),v < N->∃(e2:F H ((Zm t).bx p j) v →+ F Ha ((dB an o t).bx p j) v),nw e2/\ ∀x,e2 x =b7 (aM (X₁:=dB an o t) (X₂:=(Zm t).res (ob H A)) p j
      {toFun:=fun w l=>S (w.1 l.succ-w.1 l.castSucc),map_zero':=funext fun _=>by{change S (0-0)=0;simp},map_add':=fun w₁ w₂=>funext fun l=>by{change S ((w₁.1 l.succ+w₂.1 l.succ)-(w₁.1 l.castSucc+w₂.1 l.castSucc)) =S (w₁.1 l.succ-w₁.1 l.castSucc)+S (w₂.1 l.succ-w₂.1 l.castSucc);have h3:(w₁.1 l.succ+w₂.1 l.succ)-(w₁.1 l.castSucc+w₂.1 l.castSucc) =(w₁.1 l.succ-w₁.1 l.castSucc)+(w₂.1 l.succ-w₂.1 l.castSucc):=by{abel};rw[h3,r7]}}
      (fun g w=>qZ pL (f8 e1 an S c0 o c2 b0 t g w))) v
      (b5 (ob H A) ((Zm t).bx p j) v x):=by
  intro t v hv;have t0:=ic p N e hN he Ym (Zm t) hv sj sc;let k1:(Pm.prod (Xm.bF t)).c →+ ((iZ p N e he Ym).prod ((Zm t).res (ob H A))).c:={toFun:=fun pz=>(fun x i=>pz.1 i x,pz.2),map_zero':=rfl,map_add':=fun _ _=>rfl};let hg:((iZ p N e he Ym).prod ((Zm t).res (ob H A))).c →+ (Pm.prod (Xm.bF t)).c:={toFun:=fun pz=>(fun i x=>pz.1 x i,pz.2),map_zero':=rfl,map_add':=fun _ _=>rfl};let m1:d6 (((iZ p N e he Ym).prod ((Zm t).res (ob H A))).bx p j) ((Pm.prod (Xm.bF t)).bx p j):=aM p j k1 (fun g pz=>pI (funext fun x=>funext fun i=>(iF p N e he i N rI g.2 (fun u k=>(ho X).s g.1 (pz.1 k u)) x).symm) rfl);let cz:d6 ((Pm.prod (Xm.bF t)).bx p j) (((iZ p N e he Ym).prod ((Zm t).res (ob H A))).bx p j):=aM p j hg (fun g pz=>pI (funext fun i=>funext fun x=>iF p N e he i N rI g.2 (fun u k=>(ho X).s g.1 (pz.1 u k)) x) rfl);let m2:d6 ((Pm.prod (Xm.bF t)).bx p j) ((dB an o t).bx p j):=aM p j (gI e1 an S o t) (f8 e1 an S c0 o c2 b0 t);let cv:d6 ((dB an o t).bx p j) ((Pm.prod (Xm.bF t)).bx p j):=aM p j (gf e1 an o b0 t) (ig e1 an c0 o b0 t)
  have hf:nw (b7 m1 v):=by
   refine⟨fun a b hw=>?_,fun y=>⟨b7 cz v y,?_⟩⟩
   {have hc:∀w,b7 cz v (b7 m1 v w)=w:=fun w=>by
     obtain⟨cw,rfl⟩:=aN w;apply qZ bw;apply U;funext u;obtain⟨cr,e0⟩:=aN (cw.1 u);change cz.a (m1.a (cw.1 u))=cw.1 u;rw[<-e0];rfl
    rw[<-hc a,<-hc b,hw]}
   {obtain⟨cy,rfl⟩:=aN y;apply qZ bw;apply U;funext u;obtain⟨cr,e0⟩:=aN (cy.1 u);change m1.a (cz.a (cy.1 u))=cy.1 u;rw[<-e0];rfl}
  have hd:nw (b7 m2 v):=by
   refine⟨fun a b hw=>?_,fun y=>⟨b7 cv v y,?_⟩⟩
   {have hc:∀w,b7 cv v (b7 m2 v w)=w:=fun w=>by
     obtain⟨cw,rfl⟩:=aN w;apply qZ bw;apply U;funext u;obtain⟨cr,e0⟩:=aN (cw.1 u);change cv.a (m2.a (cw.1 u))=cw.1 u;rw[<-e0];change bw _=bw cr;apply qZ bw;apply U;funext s;let cf:(O j->B (Pm.prod (Xm.bF t)).c)->Tp p:=cr.1;exact qZ cf (funext fun q=>su (i8 e1 an S o c2 b0 t (s q).toAdd))
    rw[<-hc a,<-hc b,hw]}
   {obtain⟨cy,rfl⟩:=aN y;apply qZ bw;apply U;funext u;obtain⟨cr,e0⟩:=aN (cy.1 u);change m2.a (cv.a (cy.1 u))=cy.1 u;rw[<-e0];change bw _=bw cr;apply qZ bw;apply U;funext s;let cf:(O j->B (dB an o t).c)->Tp p:=cr.1;change cf _=cf s;exact qZ cf (funext fun q=>su (ie e1 an S o c2 b0 t (s q).toAdd))}
  let f2:d6 (d9 (ob H A) ((Zm t).bx p j)) (((iZ p N e he Ym).prod ((Zm t).res (ob H A))).bx p j):=aM (X₁:=(iZ p N e he Ym).prod ((Zm t).res (ob H A))) (X₂:=(Zm t).res (ob H A)) p j
    {toFun:=fun pz=>pz.2,map_zero':=rfl,map_add':=fun _ _=>rfl}
    (fun _ _=>rfl)
  let hh:d6 (d9 (ob H A) ((Zm t).bx p j)) ((dB an o t).bx p j):=aM (X₁:=dB an o t) (X₂:=(Zm t).res (ob H A)) p j
    {toFun:=fun w l=>S (w.1 l.succ-w.1 l.castSucc),map_zero':=funext fun _=>by{change S (0-0)=0;simp},map_add':=fun w₁ w₂=>funext fun l=>by{change S ((w₁.1 l.succ+w₂.1 l.succ)-(w₁.1 l.castSucc+w₂.1 l.castSucc)) =S (w₁.1 l.succ-w₁.1 l.castSucc)+S (w₂.1 l.succ-w₂.1 l.castSucc);have h3:(w₁.1 l.succ+w₂.1 l.succ)-(w₁.1 l.castSucc+w₂.1 l.castSucc) =(w₁.1 l.succ-w₁.1 l.castSucc)+(w₂.1 l.succ-w₂.1 l.castSucc):=by{abel};rw[h3,r7]}}
    (fun g w=>qZ pL (f8 e1 an S c0 o c2 b0 t g w))
  refine⟨(b7 m2 v).comp ((b7 m1 v).comp ((b7 f2 v).comp (b5 (ob H A) ((Zm t).bx p j) v))),hd.comp (hf.comp t0),fun x=>?_⟩;obtain⟨cx,rfl⟩:=aN x;change bw _=bw _;apply qZ bw;apply U;funext g;obtain⟨cr,e0⟩:=aN (cx.1 (ob H A ∘ g));change m2.a (m1.a (f2.a (cx.1 (ob H A ∘ g)))) =hh.a (cx.1 (ob H A ∘ g));rw[<-e0];rfl
 refine⟨cc,?_,?_⟩;{intro v hv;obtain⟨e2,hn,_⟩:=cc 0 v hv;have so:qC (F H ((Zm 0).bx p j) v):=by{obtain⟨k,rfl⟩:=oG (by omega:j≠0);have hs:qC ((Zm 0).bx p (k+1)).c:=by{refine⟨fun a b=>?_⟩;rw[<-rJ];have h1:=ah (L (B (Zm 0).c) (Tp p)) k (a-b);have ht:ol (B (Zm 0).c)=1:=Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y=>su (funext fun i=>lS i)⟩,⟨1⟩⟩;rw[ht] at h1;exact(rs (a-b)).symm.trans h1};refine⟨fun a b=>?_⟩;obtain⟨ca,rfl⟩:=aN a;obtain⟨cb,rfl⟩:=aN b;apply qZ bw;apply U;funext g;exact @q8 _ hs _ _};exact⟨fun a b=>by{obtain⟨a',rfl⟩:=hn.2 a;obtain⟨b',rfl⟩:=hn.2 b;rw[@q8 _ so a' b']}⟩}
 {intro w hr
  let b1:d6 (Vm.bx p j) (i6 an o p j 0):=
   {a:=
     {toFun:=fun α=>⟨(gJ an o p j).a α,iD an o p j α⟩,map_zero':=U (r8 _),map_add':=fun a b=>U (r7 _ a b)},
    ms:=fun g α=>U ((gJ an o p j).ms g α)}
  have f0:nw b1.a:=by{refine⟨fun a b h=>(g8 an o hm fg p j).1 (qZ qa h),fun⟨y,hy⟩=>?_⟩;obtain⟨a,ha⟩:=((g8 an o hm fg p j).2.1 y).mp hy;exact⟨a,U ha⟩};let c1:=ld b1.a f0;let hl:d6 (i6 an o p j 0) (Vm.bx p j):={a:=c1.symm.toAddMonoidHom,ms:=fun g z=>c1.injective (by{change c1 (c1.symm ((i6 an o p j 0).s g z)) =b1.a ((Vm.bx p j).s g (c1.symm z));rw[c1.apply_symm_apply,b1.ms];exact qZ ((i6 an o p j 0).s g) (c1.apply_symm_apply z).symm})};refine⟨fun a b=>?_⟩;have hc:∀x:F Ha (Vm.bx p j) w,b7 hl w (b7 b1 w x)=x:=fun x=>by{obtain⟨cx,rfl⟩:=aN x;change bw _=_;apply qZ bw;apply U;funext g;exact c1.symm_apply_apply (cx.1 g)}
  rw[<-hc a,<-hc b,@q8 _ hr (b7 b1 w a) (b7 b1 w b)]}
lemma hR{G₁ G₂:Type}[J G₁][J G₂](ρ:G₂ →* G₁){o:ds G₁}{S:ds G₂}(f:d6 (d9 ρ o) S)(w:F G₁ o 0):(b9 G₂ S (b7 f 0 (b5 ρ o 0 w))).1 = f.a (b9 G₁ o w).1:=by{obtain⟨cw,rfl⟩:=aN w;exact qZ f.a (qZ cw.1 (funext fun i=>lS i))}
lemma j2{R G:Type}[qF R][J G]{p:T}[sv p]{X P V:dx R G}(ι:X.c →ₗ[R] P.c)(π:P.c →ₗ[R] V.c)(cr:P.c →ₗ[R] X.c)(o:∀g u,π (P.s g u)=V.s g (π u))(cc:∀x,cr (ι x)=x)(cw:∀u,π u=0↔∃x,ι x=u)(an:(dB π o 1).c →+ X.c)(c0:∀w,an w=cr (w.1 1-w.1 0))(α:F (B X.c) (L (B X.c) (Tp p)) 2)(fg:(fh π o p 2 1).a
   (b5 (lj an) (L (B X.c) (Tp p)) 2 α)=0) :
  α=0:=by
 let β:((dB π o 1).bx p 2).c:=b5 (lj an) (L (B X.c) (Tp p)) 2 α;let b0:(X.c×X.c) ≃+ (X.bF 2).c:={toFun:=fun xy i=>if i.1=0 then xy.1 else xy.2,invFun:=fun f=>(f 0,f 1),left_inv:=fun _=>rfl,right_inv:=fun f=>funext fun i=>by{fin_cases i <;> rfl},map_add':=fun _ _=>funext fun i=>by{fin_cases i <;> rfl}}
 let ca:(X.c×X.c) →+ (dB π o 2).c:=(gf ι π o cw 2).comp
   {toFun:=fun xy=>(0,b0 xy),map_zero':=pI rfl (r8 b0),map_add':=fun a b=>pI (rj 0).symm (r7 b0 a b)}
 let cu:B X.c×B X.c →*B (dB π o 2).c:={toFun:=fun g=>oj (ca (g.1.toAdd,g.2.toAdd)),map_one':=qZ oj (r8 ca),map_mul':=fun g₁ g₂=>qZ oj (r7 ca (g₁.1.toAdd,g₁.2.toAdd) (g₂.1.toAdd,g₂.2.toAdd))};let S:((dB π o (1+1)).bx p 2).c →+F (B X.c×B X.c) (L (B X.c×B X.c) (Tp p)) 2:=b5 cu (L (B (dB π o 2).c) (Tp p)) 2;have c1:S ((fh π o p 2 1).a β)=0:=(qZ S fg).trans (r8 S);change S (∑i:O 3,(-1:I)^i.1•(aM p 2 (e5 π o 1 i) (dP π o 1 i)).a β)=0 at c1;rw[me,r7,r7,rh,rh,rh] at c1;simp only[lV,rD,rQ,lY,rE,rO,md] at c1;have cy:(-1:I)^2=1:=by{norm_num};rw[cy,rQ] at c1
 have f2:∀xy:X.c×X.c,
   an (e5 π o 1 0 (ca xy))=xy.2:=fun xy=>by
  rw[c0];change cr (((0:P.c)+∑r:O 2,if r.1 < 2 then ι (b0 xy r) else 0) -((0:P.c)+∑r:O 2,if r.1 < 1 then ι (b0 xy r) else 0))=xy.2;rw[lW,lW];simp only[lV,lY,pd,ph,pe,lt_self_iff_false,↓reduceIte,ri,rj,add_sub_cancel_left];exact cc xy.2
 have f1:∀xy:X.c×X.c,
   an (e5 π o 1 1 (ca xy))=xy.1+xy.2:=fun xy=>by
  rw[c0];change cr (((0:P.c)+∑r:O 2,if r.1 < 2 then ι (b0 xy r) else 0)-((0:P.c)+∑r:O 2,if r.1 < 0 then ι (b0 xy r) else 0))=_;rw[lW,lW];simp only[lV,lY,pd,ph,pj,↓reduceIte,ri,rj,rl,r7];rw[cc,cc];rfl
 have f0:∀xy:X.c×X.c,
   an (e5 π o 1 2 (ca xy))=xy.1:=fun xy=>by
  rw[c0];change cr (((0:P.c)+∑r:O 2,if r.1 < 1 then ι (b0 xy r) else 0) -((0:P.c)+∑r:O 2,if r.1 < 0 then ι (b0 xy r) else 0))=xy.1;rw[lW,lW];simp only[lV,lY,pe,lt_self_iff_false,pj,↓reduceIte,ri,rj,rl];exact cc xy.1
 let cb:B X.c×B X.c →* B X.c:={toFun:=fun g=>g.1*g.2,map_one':=rK 1,map_mul':=fun g₁ g₂=>by{apply su;change(g₁.1.toAdd+g₂.1.toAdd)+(g₁.2.toAdd+g₂.2.toAdd) =(g₁.1.toAdd+g₁.2.toAdd)+(g₂.1.toAdd+g₂.2.toAdd);abel}};have e1:S ((aM p 2 (e5 π o 1 0) (dP π o 1 0)).a β) =b5 (oe (B X.c) (B X.c)) _ 2 α:=by{obtain⟨cv,rfl⟩:=aN α;dsimp only[β,S];change bw _=bw _;apply qZ bw;apply U;funext t;let cf:(O 2->B X.c)->Tp p:=cv.1;exact qZ cf (funext fun r=>su (f2 ((t r).1.toAdd,(t r).2.toAdd)))};have e0:S ((aM p 2 (e5 π o 1 1) (dP π o 1 1)).a β) =b5 cb _ 2 α:=by{obtain⟨cv,rfl⟩:=aN α;dsimp only[β,S];change bw _=bw _;apply qZ bw;apply U;funext t;let cf:(O 2->B X.c)->Tp p:=cv.1;exact qZ cf (funext fun r=>su (f1 ((t r).1.toAdd,(t r).2.toAdd)))};have cz:S ((aM p 2 (e5 π o 1 2) (dP π o 1 2)).a β) =b5 (ob (B X.c) (B X.c)) _ 2 α:=by{obtain⟨cv,rfl⟩:=aN α;dsimp only[β,S];change bw _=bw _;apply qZ bw;apply U;funext t;let cf:(O 2->B X.c)->Tp p:=cv.1;exact qZ cf (funext fun r=>su (f0 ((t r).1.toAdd,(t r).2.toAdd)))};rw[e1,e0,cz] at c1;exact iL α (by simpa[rS,cb] using c1)
lemma jE{H:Type}[J H][qL H](p N e:T)[sv p](hN:1<=N)(he:1<=e)(X:dx (W (p^e)) H){u j m:T}(r3:2<=j)(m2:j<=N)(sc:1 < N)(r2:u < 1\/(u=1/\j=2)):qC (F (H×dM p N e he) (((hZ p N e he X).bF m).bx p j) u):=by
 let A:=dM p N e he;let Ha:=H×A;let k2:=ga p N e he X m;let S:=gc p N e he X m;let cb:=h4 p N e he X m;let cr:=jm p N e he X m;have o:=h5 p N e he X m;have h3:=g9 p N e he X m;have b1:=i0 p N e he X m;have cx:=gQ p N e he X m;let Zm:T->dx (W (p^e)) H:=fun t=>(X.bF m).bF t;obtain⟨c1,b0,c0⟩:=iR p N e hN he X j m (by omega) m2;apply c0 u;by_cases m0:u=0;{subst m0;let S0:=i7 S o cr b1 p j 0;have pz:=b0 0 (by omega);exact⟨fun x y=>S0.bA.bU (@q8 _ pz (bv S0.bA.i 0 x) (bv S0.bA.i 0 y))⟩}
 {have lm:u=1:=by omega
  have e1:j=2:=by{omega};subst lm;subst e1;let S0:=i7 S o cr b1 p 2 0;have hg:=b0 1 (by omega);have cv:nu (S0.bO 0):=fun y=>(S0.bA.c7 0 y).mp (@q8 _ hg (bv S0.bA.i 1 y) 0);suffices hZ1_0:qC (F Ha (i6 S o p 2 1) 0) by{exact⟨fun x y=>by{obtain⟨x',rfl⟩:=cv x;obtain⟨y',rfl⟩:=cv y;rw[@q8 _ hZ1_0 x' y']}⟩};let S1:=i7 S o cr b1 p 2 1;obtain⟨ca,hd,fg⟩:=c1 1 0 (by omega);let cy:=(X.bF m).res (ob H A);let c2:cy.c ≃+ (Zm 1).c:={toFun:=fun x _=>x,invFun:=fun f=>f 0,left_inv:=fun _=>rfl,right_inv:=fun f=>funext fun i=>by{rw[lX i]},map_add':=fun _ _=>rfl};refine⟨fun x y=>?_⟩;rw[<-rJ];set z:=x-y;have hp:b7 (fh S o p 2 1) 0 (b7 S1.i 0 z)=0:=by{obtain⟨cz,p1⟩:=aN z;rw[<-p1,<-r8 bw];apply qZ bw;apply U;funext g;exact(cz.1 g).2};obtain⟨w1,hn⟩:=hd.2 (b7 S1.i 0 z);let cc:((Zm 1).bx p 2).c:=(b9 H ((Zm 1).bx p 2) w1).1;let α:F (B cy.c) (L (B cy.c) (Tp p)) 2:=b5 (lj c2.toAddMonoidHom) _ 2 cc
  have hr:(fh S o p 2 1).a ((b9 Ha ((dB S o 1).bx p 2) (ca w1)).1)=0:=by
   have h1:=qZ (fun u=>(b9 Ha ((dB S o 2).bx p 2) u).1) (by rw[hn];exact hp:b7 (fh S o p 2 1) 0 (ca w1)=0)
   obtain⟨cw,p2⟩:=aN (ca w1);rw[<-p2] at h1 ⊢;exact h1
  let an:(dB S o 1).c →+ cy.c:={toFun:=fun w=>cb (w.1 1-w.1 0),map_zero':=by{change cb (0-0)=0;simp},map_add':=fun w₁ w₂=>by{change cb ((w₁.1 1+w₂.1 1)-(w₁.1 0+w₂.1 0))=_;have m1:(w₁.1 1+w₂.1 1)-(w₁.1 0+w₂.1 0) =(w₁.1 1-w₁.1 0)+(w₂.1 1-w₂.1 0):=by{abel};rw[m1,r7]}}
  have cu:(b9 Ha ((dB S o 1).bx p 2) (ca w1)).1 =b5 (lj an) (L (B cy.c) (Tp p)) 2 α:=by
   rw[fg w1]
   refine(hR (ob H A) _ w1).trans ?_
   obtain⟨e2,f1⟩:=aN cc;dsimp only[α,cc] at f1 ⊢;rw[<-f1];apply qZ bw;apply U;funext t;let cf:(O 2->B (Zm 1).c)->Tp p:=e2.1;refine qZ cf (funext fun r=>su (funext fun l=>?_));rw[lX l];rfl
  rw[cu] at hr;have hm:α=0:=j2 k2 S cb o h3 cx an (fun _=>rfl) α hr;have e0:cc=0:=by{have hf:b5 (lj c2.symm.toAddMonoidHom) _ 2 α=cc:=by{obtain⟨e2,k3⟩:=aN cc;dsimp only[α];rw[<-k3];change bw _=bw e2;apply qZ bw;apply U;funext t;let cf:(O 2->B (Zm 1).c)->Tp p:=e2.1;change cf _=cf t;exact qZ cf (funext fun r=>su (c2.apply_symm_apply (t r).toAdd))};rw[<-hf,hm,r8];rfl};have f2:w1=0:=(b9 H ((Zm 1).bx p 2)).injective (U e0);have hs:b7 S1.i 0 z=0:=by rw[<-hn,f2,r8]
  exact S1.bA.bU hs}
lemma jX{H:Type}[J H][qL H](p N e:T)[sv p](hN:1<=N)(he:1<=e)(X:dx (W (p^e)) H){a' u j m:T}(hf:1<=a')(hr:a'+1 < N)(hp:2<=j)(f0:j<=N)(e1:u < a'+1\/(u=a'+1/\j=2))(ih:∀(u' m':T),(u' < a'\/(u'=a'/\j=2))->qC (F H ((X.bF m').bx p j) u')):qC (F (H×dM p N e he) (((hZ p N e he X).bF m).bx p j) u):=by
 let A:=dM p N e he;let Ha:=H×A;let b1:=gc p N e he X m;let cf:=jm p N e he X m;have o:=h5 p N e he X m;have c2:=i0 p N e he X m;let Zm:T->dx (W (p^e)) H:=fun t=>(X.bF m).bF t;obtain⟨an,cc,b0⟩:=iR p N e hN he X j m (by omega) f0;apply b0 u
 have cu:∀k ≤ u,qC (F Ha (i6 b1 o p j (u-k)) k):=by
  intro k
  induction k with
  | zero=>
   intro _;let Su:=i7 b1 o cf c2 p j u;obtain⟨fg,ca,_⟩:=an u 0 (by omega);have S:qC (F H ((Zm u).bx p j) 0):=fw X p j m u 0 (ih 0 (m*u) (Or.inl (by omega)));have cx:qC (F Ha ((dB b1 o u).bx p j) 0):=⟨fun a b=>by{obtain⟨a',rfl⟩:=ca.2 a;obtain⟨b',rfl⟩:=ca.2 b;rw[@q8 _ S a' b']}⟩;exact⟨fun a b=>Su.bA.bU (@q8 _ cx (bv Su.bA.i 0 a) (bv Su.bA.i 0 b))⟩
  | succ k' e0=>
   intro hk;let t:=u-(k'+1);have c1:t+1=u-k':=by{omega};let St:=i7 b1 o cf c2 p j t;have cr:qC (F Ha (i6 b1 o p j (t+1)) k'):=by{rw[c1];exact e0 (by omega)}
   have f1:qC (F Ha ((dB b1 o t).bx p j) (k'+1)):=by
    by_cases e2:t=0;{rw[e2];exact cc (k'+1) (by omega)}
    {obtain⟨h3,cb,_⟩:=an t (k'+1) (by omega)
     have cv:(k'+1 < a')\/(k'+1=a'/\j=2):=by
      rcases e1 with hn | ⟨heq,cw⟩;{left;omega}
      {by_cases hm:t=1
       {right;exact⟨by omega,cw⟩}
       {left;omega}}
     have S:qC (F H ((Zm t).bx p j) (k'+1)):=fw X p j m t (k'+1) (ih (k'+1) (m*t) cv)
     exact⟨fun a b=>by{obtain⟨a',rfl⟩:=cb.2 a;obtain⟨b',rfl⟩:=cb.2 b;rw[@q8 _ S a' b']}⟩}
   refine⟨fun a b=>?_⟩;rw[<-rJ];obtain⟨c,hc⟩:=(St.bA.c7 k' (a-b)).mp (@q8 _ f1 (bv St.bA.i (k'+1) (a-b)) 0);rw[<-hc,@q8 _ cr c 0,r8]
 simpa using cu u rI
lemma lb{Q:Type}[J Q][qL Q](p N e:T)[sv p](hN:1<=N)(he:1<=e)(o:dx (W (p^e)) Q):∀(a:T),1<=a->a < N->∀(u j m:T),2<=j->j<=N->(u < a\/(u=a/\j=2))->qC (F (ek Q p N e he a)
  (((g3 p N e he o a).bF m).bx p j) u):=by
 intro a;induction a with|zero=>intro h1;omega|succ a' ih=>{intro _ b1 u j m an S b0;cases a' with|zero=>exact jE p N e hN he o an S b1 b0|succ c1=>{exact jX p N e hN he (g3 p N e he o (c1+1)) (by omega) b1 an S b0 (fun u' m' c0=>ih (by omega) (by omega) u' j m' an S c0)}}
lemma l8{Q:Type}[J Q][qL Q](p N e:T)[sv p](hN:1<=N)(he:1<=e)(o:dx (W (p^e)) Q)(an:∀q x,o.s q x=x)(hh:qC (sx Q p 1)):∀(a:T),a < N->(∀i < a,qC (F (ek Q p N e he a) ((g3 p N e he o a).bx p 1) i))/\ Nonempty (F (ek Q p N e he a) ((g3 p N e he o a).bx p 1) a ≃+ (o.c →+ Tp p))/\ (a+1 < N->qC (F (ek Q p N e he a) ((g3 p N e he o a).bx p 1) (a+1))):=by
 intro a
 induction a with
 | zero=>
  intro _;refine⟨fun i hi=>by{omega},?_,?_⟩;{let e0:=b9 Q (o.bx p 1);let e1:=hV o.c p;have b1:∀(q:Q) (α:(o.bx p 1).c),(o.bx p 1).s q α=α:=fun q α=>by{obtain⟨c,rfl⟩:=aN α;apply qZ bw;apply U;funext t;let cf:(O 1->B o.c)->Tp p:=c.1;change cf _=cf t;exact qZ cf (funext fun r=>su (an q⁻¹ (t r).toAdd))};let f2:(o.bx p 1).bC ≃+ (o.bx p 1).c:={toFun:=qa,invFun:=fun α=>⟨α,fun q=>b1 q α⟩,left_inv:=fun _=>U rfl,right_inv:=fun _=>rfl,map_add':=fun _ _=>rfl};exact⟨(e0.trans f2).trans e1⟩}
  {intro _
   have b1:∀(q:Q) (α:(o.bx p 1).c),(o.bx p 1).s q α=α:=fun q α=>by{obtain⟨c,rfl⟩:=aN α;apply qZ bw;apply U;funext t;let cf:(O 1->B o.c)->Tp p:=c.1;exact qZ cf (funext fun r=>su (an q⁻¹ (t r).toAdd))};obtain⟨cy,E0,hn⟩:=a8 (G:=B o.c) p 0;have _:qL (o.bx p 1).c:=cy;have f0:qC (sA Q p 1):=(ac (G:=Q) p 1).mp (fun i hf hi=>by{have ca:i=1:=(by omega);subst ca;exact hh}) 1 rI rI
   have cx:=a4 (G:=Q) p 1 (fun i hf hi=>by have ca:i=1:=(by omega);subst ca;exact f0)
    (o.bx p 1).c (fun u=>⟨E0,hn u⟩) 1 rI rI
   let eF:d6 (o.bx p 1) (L Q (o.bx p 1).c):={a:=lk _,ms:=fun q α=>b1 q α};let eB:d6 (L Q (o.bx p 1).c) (o.bx p 1):={a:=lk _,ms:=fun q α=>(b1 q α).symm};refine⟨fun x y=>?_⟩;have hc:∀w:F Q (o.bx p 1) 1,b7 eB 1 (b7 eF 1 w)=w:=fun w=>by{obtain⟨cw,rfl⟩:=aN w;rfl}
   rw[<-hc x,<-hc y,@q8 _ cx (b7 eF 1 x) (b7 eF 1 y)]}
 | succ a' ih=>
  intro hg;obtain⟨cr,⟨cv⟩,cu⟩:=ih (by omega);let c1:=ek Q p N e he a';let A:=dM p N e he;let Ha:=ek Q p N e he (a'+1);let S:=g3 p N e he o a';let Pa:=fS p N e he S;let Xa:=g3 p N e he o (a'+1);let cb:=aZ p (X:=S.res (ob c1 A)) (P:=Pa) (V:=Xa) (eg p N e he S) (gk p N e he S) (fO p N e he S) (kp p N e he S) (fd p N e he S) (fQ p N e he S) (fl p N e he S) (jn p N e he S) (fP p N e he S);have b0:∀v < N,qC (F Ha (Pa.bx p 1) v):=fun v hv=>iI p N e hN he (ho S) hv rI hN;obtain⟨cc,hw,f1⟩:=a8 (G:=B S.c) p 0;have _:qL (S.bx p 1).c:=cc;have c2:∀v ≤ N,nw (b5 (ob c1 A) (S.bx p 1) v):=a0 (G₁:=c1) (G₂:=A) (p:=p) (u:=N) (gG p N e hN he) (S.bx p 1) ⟨hw,f1⟩;have c0:∀(m:T),m+1 < N->Nonempty (F c1 (S.bx p 1) m ≃+ F Ha (Xa.bx p 1) (m+1)):=by{intro m hd;let e1:F c1 (S.bx p 1) m ≃+ F Ha ((S.res (ob c1 A)).bx p 1) m:=ld (b5 (ob c1 A) (S.bx p 1) m) (c2 m (by omega));let e2:F Ha ((S.res (ob c1 A)).bx p 1) m ≃+ F Ha (Xa.bx p 1) (m+1):=cb.bA.cm m (b0 m (by omega)) (b0 (m+1) hd);exact⟨e1.trans e2⟩};refine⟨?_,?_,?_⟩;{intro i hi;cases i with|zero=>{have hl:=b0 0 (by omega);exact⟨fun x y=>cb.bA.bU (@q8 _ hl _ _)⟩}|succ m=>{obtain⟨eM⟩:=c0 m (by omega);exact⟨fun x y=>eM.symm.injective (@q8 _ (cr m (by omega)) _ _)⟩}};{obtain⟨eA⟩:=c0 a' hg;exact⟨eA.symm.trans cv⟩};{intro cz;obtain⟨hr⟩:=c0 (a'+1) cz;exact⟨fun x y=>hr.symm.injective (@q8 _ (cu (by omega)) _ _)⟩}
lemma kY(p N n:T)[sv p](vu:2<=n)(u5:n<=N)(Q:Type)[J Q][qL Q](hQ:∀i,1<=i->i < n->qC (sx Q p i)):∃(E:Type) (_:J E) (_:qL E) (ρ:E →* Q×(O (n-2)->dU p N)),nu ρ/\ (∃s:T,ol ρ.ker=p^s)/\ (∀i,1<=i->i<=n->qC (sx E p i)):=by
 classical
 have hN:1<=N:=by{omega};by_cases tl:n=2;{subst tl;obtain⟨E,vz,w1,t2,f0,r2,wl,wk⟩:=kg p (ol (sx Q p 2)) Q (hQ 1 rI (by omega)) rI;let e0:Q ≃* (Q×(O 0->dU p N)):={toFun:=fun q=>(q,lS),invFun:=pJ,left_inv:=fun _=>rfl,right_inv:=fun⟨_,f⟩=>pI rfl (funext fun i=>lS i),map_mul':=fun _ _=>pI rfl (funext fun i=>lS i)};refine⟨E,vz,w1,e0.toMonoidHom.comp t2,e0.surjective.comp f0,?_,?_⟩;{refine fx t2 e0.toMonoidHom f0 r2 ⟨0,?_⟩;rw[rD];exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y=>U (e0.injective (x.2.trans y.2.symm))⟩,⟨1⟩⟩};{intro i hs wj;have : i=1\/i=2:=by{omega};rcases this with rfl | rfl <;> assumption}};have wi:3<=n:=by{omega};let r:=n-2;have vr:1<=r:=by{omega};by_cases v5:qC (sx Q p n)
 {have ts:∀i,1<=i->i<=n->qC (sx Q p i):=fun i hs te=>by
   by_cases tc:i < n;{exact hQ i hs tc};{have m1:i=n:=(by omega);subst m1;exact v5}
  have vy:∀i,1<=i->i<=n->qC (sA Q p i):=(ac (G:=Q) p n).mp ts;have v7:∀i,1<=i->i<=n->qC (F (O r->dU p N) (L (O r->dU p N) (W p)) i):=fun i hs te=>aw p N hN r i hs (te.trans u5);have w4:∀i,1<=i->i<=n->qC (F (Q×(O r->dU p N)) (sy _ p) i):=af vy v7;refine⟨Q×(O r->dU p N),r4,r4,oc _,nB,⟨0,?_⟩,(ac p n).mpr w4⟩;rw[rD]
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y=>U (x.2.trans y.2.symm)⟩,⟨1⟩⟩}
 obtain⟨tf,En,w3⟩:=a8 (G:=Q) p (n-1);have hr:(n-1)+1=n:=by{omega};have tk:∀x:sx Q p n,∃k,p^k•x=0:=by{rw[<-hr];exact fun x=>⟨En,w3 x⟩};have ui:qL (sx Q p n):=by{rw[<-hr];exact tf};obtain⟨ι,uc,d,r1,⟨eH⟩⟩:=fD p (sx Q p n) tk;let _:qK ι:=uc;have ub:Nonempty ι:=by{by_contra hEmpty;apply v5;refine⟨fun x y=>eH.injective (funext fun o=>rZ ⟨o⟩ hEmpty)⟩};let e:T:=Finset.univ.sup d;have v3:∀o:ι,d o<=e:=fun o=>mN (mq o);have he:1<=e:=by{obtain⟨t3⟩:=ub;exact(r1 t3).trans (v3 t3)};have _:∀o:ι,qS (p^d o):=fun o=>⟨sh (d o) (Fact.out:p.Prime).ne_zero⟩;have _:qS (p^e):=⟨sh e (Fact.out:p.Prime).ne_zero⟩;let _:∀o:ι,qR (W (p^e)) (W (p^d o)):=fun o=>Module.compHom (W (p^d o)) (qr (pg p (v3 o)) (W (p^d o)));let M:Type:=∀o:ι,W (p^d o);let an:dx (W (p^e)) Q:={c:=M,bL:=r4,bS:=r4,c5:=r4,s:=fun _=>nU,s1:=fun _=>rfl,sm:=fun _ _ _=>rfl};have k2:∀q x,an.s q x=x:=fun _ _=>rfl
 have c0:∀o:ι,∃tz:dW (d1 Q (L Q (W (p^d o)))) n,b7 (bf Q p (d o)).i n (bw tz)=eH.symm (pw o 1):=by
  intro o;let hp:=eH.symm (pw o 1);let t4:=bf Q p (d o)
  have u6:b7 t4.p n hp=0:=by
   have h1:b7 t4.p n hp=p^d o•hp:=by
    obtain⟨vb,v4⟩:=aN hp;rw[<-v4];rw[<-rg (bw:dW (d1 Q (sw Q p)) n →+ _)];apply qZ bw;apply U;funext t
    have vt:∀(k:T) (c:dW (d1 Q (sw Q p)) n),(k•c).1 t=k•c.1 t:=by
     intro k c;induction k with
     | zero=>simp;rfl
     | succ k vk=>rw[rv,rv];exact qZ (· + c.1 t) vk
    exact(vt (p^d o) vb).symm
   rw[h1];apply eH.injective;rw[rg,r8,eH.apply_symm_apply];funext c2;by_cases t7:c2=o;{subst t7;simp};{simp[pA t7]}
  obtain⟨uk,u1⟩:=(t4.bA.ck n hp).mp u6;obtain⟨tz,uo⟩:=aN uk
  exact⟨tz,by rw[uo];exact u1⟩
 let ul:dW (d1 Q an.bH) n:=
  ⟨fun t o=>(c0 o).choose.1 t,by
   funext t o;have hcoord:=r0 (c0 o).choose.2 t;rw[di] at hcoord;have h1:=r0 (di (G:=Q) (M:=an.bH) n (fun u c2=>(c0 c2).choose.1 u) t) o
   have f2:∀(s:qM (O (n+1))) (g:O (n+1)->M),(∑j∈s,g j) o=∑j∈s,g j o:=by
    intro s g;induction s using mw with
    | empty=>rfl
    | insert a s ha t5=>rw[mo ha,mo ha,py,t5]
   rw[h1];change(an.bH.s (t 0) (fun c2=>(c0 c2).choose.1 (fun i=>t i.succ)) o) +(∑j:O (n+1),(-1:I)^(j.1+1)•(fun c2=>(c0 c2).choose.1 (lR j (·*·) t))) o=0;rw[f2]
   exact hcoord⟩
 let fg:F Q an.bH n:=bw ul
 have m0:∀ {E:Type} [J E] (ρ:E →* Q),b5 ρ an.bH n fg=0->∀ β:sx Q p n,b5 ρ (sw Q p) n β=0:=by
  intro E _ ρ vo β
  have th:β=∑o:ι,(eH β o).val•eH.symm (pw o 1):=by
   apply eH.injective;rw[rd];funext c2
   have f2:∀(s:qM ι) (g:ι->M),(∑o∈s,g o) c2=∑o∈s,g o c2:=by
    intro s g;induction s using mw with
    | empty=>rfl
    | insert a s ha t5=>rw[mo ha,mo ha,py,t5]
   rw[f2,mr c2];{rw[rg,eH.apply_symm_apply,px,pF,sg,rK,qm]};{intro o _ hne;rw[rg,eH.apply_symm_apply,px,pA (Ne.symm hne),ro]};{intro hm;exact rZ (mq _) hm}
  rw[th,rd]
  refine mz fun o _=>?_
  rw[rg]
  have u0:b5 ρ (sw Q p) n (eH.symm (pw o 1))=0:=by
   let ue:d6 an.bH (sw Q p):=
    {a:=(bf Q p (d o)).i.a.comp
      {toFun:=fun v:M=>v o,map_zero':=rfl,map_add':=fun _ _=>rfl},
     ms:=fun _ _=>rfl}
   let w8:d6 (d9 ρ an.bH) (sw E p):={a:=ue.a,ms:=fun _ _=>rfl};have tr:b7 ue n fg=eH.symm (pw o 1):=by{rw[<-(c0 o).choose_spec];rfl};rw[<-tr];have u9:b5 ρ (sw Q p) n (b7 ue n fg) =b7 w8 n (b5 ρ an.bH n fg):=rfl;rw[u9,vo,r8]
  rw[u0,ro]
 have m2:∀a:T,a<=r->∃x:F (ek Q p N e he a) (g3 p N e he an a).bH (n-a),∀ {E:Type} [J E] (ρ:E →* ek Q p N e he a),b5 ρ (g3 p N e he an a).bH (n-a) x=0->b5 ((ba a).comp ρ) an.bH n fg=0:=by
  intro a
  induction a with
  | zero=>
   intro _;refine⟨fg,fun ρ hx=>hx⟩
  | succ a' ih=>
   intro ha;obtain⟨hf,uq⟩:=ih (by omega);let c1:=ek Q p N e he a';let A:=dM p N e he;let Ha:=ek Q p N e he (a'+1);let b0:=g3 p N e he an a';let S:=kv p N e he b0
   have ta:b7 S.i (n-a') (b5 (ob c1 A) b0.bH (n-a') hf)=0:=by
    let tw:d6 b0.bH (ed c1 b0.bH):=(js b0.bH).i;have vq:b7 tw (n-a') hf=0:=by{obtain⟨k,hk⟩:=oG (by omega:n-a'≠0);have uu:qC (F c1 (ed c1 b0.bH) (n-a')):=by{rw[hk];exact g4 b0.bH k};exact @q8 _ uu _ _}
    let tt:d6 (d9 (ob c1 A) (ed c1 b0.bH)) (fS p N e he b0).bH:=
     {a:=(g1 p N e (Y:=(ho b0).c)).toAddMonoidHom,
      ms:=fun g f=>by
       let f':(ho b0).c:=f;change g1 p N e (Y:=(ho b0).c) (fun h=>f' (h*g.1)) =jK p N e he g.2 (fun x=>(ho b0).s g.1 (g1 p N e (Y:=(ho b0).c) f' x))
       have te:(fun x=>(ho b0).s g.1 (g1 p N e (Y:=(ho b0).c) f' x)) =
         g1 p N e (Y:=(ho b0).c) (fun h=>f' (h*g.1)):=by
        funext x h;change(if x=fun _=>none then f' else (0:c1->b0.c)) (h*g.1) =(if x=fun _=>none then (fun k=>f' (k*g.1)) else (0:c1->b0.c)) h;by_cases hx:x=fun _=>none <;> simp[hx]
       rw[te]
       exact(jR p N e he g.2 (fun h=>f' (h*g.1))).symm}
    have uz:b7 S.i (n-a') (b5 (ob c1 A) b0.bH (n-a') hf) =b7 tt (n-a') (b5 (ob c1 A) (ed c1 b0.bH) (n-a') (b7 tw (n-a') hf)):=by{obtain⟨cx,rfl⟩:=aN hf;rfl};rw[uz,vq,r8,r8]
   have tg:(n-(a'+1))+1=n-a':=by{omega};have ut:∀ {cb m₂:T} (h:cb=m₂) (y:F Ha (d9 (ob c1 A) b0.bH) m₂),b7 S.i m₂ y=0->b7 S.i cb (h ▸ y)=0:=by{rintro cb _ rfl y hy;exact hy};obtain⟨xa,vn⟩:=(S.bA.c7 (n-(a'+1)) (tg ▸ b5 (ob c1 A) b0.bH (n-a') hf)).mp (ut tg _ ta);refine⟨xa,fun {E} _ ρ t6=>?_⟩;apply uq ((aW a').comp ρ);have tb:=eE.bR ρ S (S.res ρ) (bq _) (bq _) (bq _) (fun _=>rfl) (fun _=>rfl) (n-(a'+1)) xa;change b5 ρ (d9 (ob c1 A) b0.bH) ((n-(a'+1))+1) (S.bO (n-(a'+1)) xa) =(S.res ρ).bO (n-(a'+1)) (b5 ρ (g3 p N e he an (a'+1)).bH (n-(a'+1)) xa) at tb;rw[t6] at tb;have w7:(S.res ρ).bO (n-(a'+1)) 0=0:=r8 _;have u4:b5 ρ (d9 (ob c1 A) b0.bH) ((n-(a'+1))+1) (S.bO (n-(a'+1)) xa)=0:=tb.trans w7
   have hl:b5 ρ (d9 (ob c1 A) b0.bH) (n-a') (b5 (ob c1 A) b0.bH (n-a') hf)=0:=by{have h1:b5 ρ (d9 (ob c1 A) b0.bH) ((n-(a'+1))+1) (S.bO (n-(a'+1)) xa)=0:=u4;rw[vn] at h1;have us:∀ {cb m₂:T} (h:cb=m₂) (y:F Ha (d9 (ob c1 A) b0.bH) m₂),b5 ρ (d9 (ob c1 A) b0.bH) cb (h ▸ y)=0->b5 ρ (d9 (ob c1 A) b0.bH) m₂ y=0:=by{rintro cb _ rfl y hy;exact hy};exact us tg _ h1}
   have k1:b5 ((aW a').comp ρ) b0.bH (n-a') hf =b5 ρ (d9 (ob c1 A) b0.bH) (n-a') (b5 (ob c1 A) b0.bH (n-a') hf):=by{obtain⟨cx,rfl⟩:=aN hf;rfl};rw[k1];exact hl
 obtain⟨xr,vm⟩:=m2 r rI;have qc:n-r=2:=by{omega};let um:F (ek Q p N e he r) (g3 p N e he an r).bH 2:=qc ▸ xr;obtain⟨f,v1,v0,u7,vi,t9,t8⟩:=eY (g3 p N e he an r).bH um;let c:ej (g3 p N e he an r).bH:=⟨f,v1,v0,u7⟩;let E:=ef c;let SE:=ef.cC c;let Hr:=ek Q p N e he r;let Xr:=g3 p N e he an r
 have r3:b5 SE.ρ Xr.bH (n-r) xr=0:=by{have h2:b5 SE.ρ Xr.bH 2 um=0:=by{rw[<-t8];exact ak c vi t9};have ur:∀ {cb m₂:T} (h:cb=m₂) (y:F Hr Xr.bH cb),b5 SE.ρ Xr.bH m₂ (h ▸ y)=0->b5 SE.ρ Xr.bH cb y=0:=by{rintro cb _ rfl y hy;exact hy};exact ur qc xr h2}
 have s0:b5 ((ba r).comp SE.ρ) an.bH n fg=0:=vm SE.ρ r3;have sc:∀ β:sx Q p n,b5 ((ba r).comp SE.ρ) (sw Q p) n β=0:=m0 _ s0;have f1:=a3 (Q:=Q) p N e hN he r;have p2:∀i,1<=i->i<=n-1->qC (sx Hr p i):=fun i hs hi=>by{refine⟨fun a b=>?_⟩;obtain⟨a',rfl⟩:=(f1 i (by omega)).2 a;obtain⟨b',rfl⟩:=(f1 i (by omega)).2 b;rw[@q8 _ (hQ i hs (by omega)) a' b']}
 have ca:∀w,SE.bB (sw E p) n w=0:=by{intro w;let lm:d6 (SE.bD (sw E p)) (sw Hr p):={a:={toFun:=fun v=>v.1,map_zero':=rfl,map_add':=fun _ _=>rfl},ms:=fun _ _=>rfl};obtain⟨β,vl⟩:=(f1 n u5).2 (b7 lm n w);have h1:SE.bB (sw E p) n w =b5 ((ba r).comp SE.ρ) (sw Q p) n β:=by{have h2:SE.bB (sw E p) n w =b5 SE.ρ (sw Hr p) n (b7 lm n w):=by{obtain⟨cw,rfl⟩:=aN w;rfl};rw[h2,<-vl];obtain⟨vb,rfl⟩:=aN β;rfl};rw[h1,sc β]}
 have hg:∀j,∃(eF:d6 (SE.bz (sw E p) j) (Xr.bx p j)) (eB:d6 (Xr.bx p j) (SE.bz (sw E p) j)),(∀x,eB.a (eF.a x)=x)/\ (∀y,eF.a (eB.a y)=y):=by
  intro j
  refine⟨{a:=lk _,ms:=fun h α=>by{obtain⟨ug,rfl⟩:=aN α;change bw _=bw _;apply qZ bw;apply U;funext t;let cf:(O j->B Xr.c)->Tp p:=ug.1;change cf (SE.bN (SE.lift h) ∘ t)=cf _;refine qZ cf (funext fun q=>su ?_);change(SE.bN (SE.lift h) (t q)).toAdd=Xr.s h⁻¹ (t q).toAdd;have t6:(SE.lift h).h=h:=SE.bT h;rw[aX c (SE.lift h) (t q)];change Xr.s (SE.lift h).h⁻¹ (t q).toAdd=Xr.s h⁻¹ (t q).toAdd;rw[t6]}},
      {a:=lk _,ms:=fun h α=>by{obtain⟨ug,rfl⟩:=aN α;change bw _=bw _;apply qZ bw;apply U;funext t;let cf:(O j->B Xr.c)->Tp p:=ug.1;change cf _=cf (SE.bN (SE.lift h) ∘ t);refine qZ cf (funext fun q=>su ?_);change Xr.s h⁻¹ (t q).toAdd=(SE.bN (SE.lift h) (t q)).toAdd;have t6:(SE.lift h).h=h:=SE.bT h;rw[aX c (SE.lift h) (t q)];change Xr.s h⁻¹ (t q).toAdd=Xr.s (SE.lift h).h⁻¹ (t q).toAdd;rw[t6]}},fun _=>rfl,fun _=>rfl⟩
 have h3:∀u j,Nonempty (F Hr (SE.bz (sw E p) j) u ≃+F Hr (Xr.bx p j) u):=by{intro u j;obtain⟨eF,eB,w5,w2⟩:=hg j;exact⟨{toFun:=b7 eF u,invFun:=b7 eB u,left_inv:=fun x=>by{obtain⟨cx,rfl⟩:=aN x;change bw _=bw cx;apply qZ bw;apply U;funext g;exact w5 (cx.1 g)},right_inv:=fun y=>by{obtain⟨cy,rfl⟩:=aN y;change bw _=bw cy;apply qZ bw;apply U;funext g;exact w2 (cy.1 g)},map_add':=(b7 eF u).map_add}⟩}
 obtain⟨tn,⟨pz⟩,tp⟩:=l8 p N e hN he an k2 (hQ 1 rI (by omega)) r (by omega)
 have cc:ol (an.c →+ Tp p)=ol (sx Q p n)/\ qL (an.c →+ Tp p):=by
  have cu:∀(φ:M →+ Tp p) (o:ι),p^d o•φ (pw o 1)=0:=fun φ o=>by
   rw[<-rg]
   have h0:p^d o•(pw o (1:W (p^d o)):M)=0:=by{funext c2;by_cases t7:c2=o;{subst t7;simp};{simp[pA t7]}}
   rw[h0,r8]
  let un:(M →+ Tp p) →+ M:={toFun:=fun φ o=>((aa p (d o) (φ (pw o 1))).mp (cu φ o)).choose,map_zero':=funext fun o=>al p (d o) (by{change bg p (d o) (((aa p (d o) (0:Tp p)).mp (cu 0 o)).choose) =bg p (d o) 0;rw[r8];exact((aa p (d o) (0:Tp p)).mp (cu 0 o)).choose_spec}),map_add':=fun cz cv=>funext fun o=>al p (d o) (by{have w6:=((aa p (d o) ((cz+cv) (pw o 1))).mp (cu (cz+cv) o)).choose_spec;have h1:=((aa p (d o) (cz (pw o 1))).mp (cu cz o)).choose_spec;have h2:=((aa p (d o) (cv (pw o 1))).mp (cu cv o)).choose_spec;change bg p (d o) _=bg p (d o) (_+_);rw[r7,w6,h1,h2];rfl})}
  let hd:M →+ (M →+ Tp p):=
   {toFun:=fun v=>
     {toFun:=fun w=>∑o:ι,(w o).val•bg p (d o) (v o),map_zero':=mz fun o _=>by{change(0:W (p^d o)).val•bg p (d o) (v o)=0;simp},
      map_add':=fun w₁ w₂=>by
       rw[<-mu]
       refine mn rfl fun o _=>?_
       rw[<-rt];have uw:((w₁ o+w₂ o).val:T)%p^d o=((w₁ o).val+(w₂ o).val)%p^d o:=by{have h1:(((w₁ o+w₂ o).val:T):W (p^d o))=(((w₁ o).val+(w₂ o).val:T):W (p^d o)):=by{rw[qm,oK,qm,qm]};exact(ZMod.natCast_eq_natCast_iff' _ _ _).mp h1}
       have v2:∀a b:T,a%p^d o=b%p^d o->a•bg p (d o) (v o)=b•bg p (d o) (v o):=by
        intro a b vx
        have ht:∀k:T,k•bg p (d o) (v o)=(k%p^d o)•bg p (d o) (v o):=by{intro k;have h:=Nat.mod_add_div k (p^d o);conv_lhs=>{rw[<-h,rt,ru]};have h0:p^d o•bg p (d o) (v o)=0:=(aa p (d o) _).mpr ⟨v o,rfl⟩;rw[smul_comm (p^d o) (k/p^d o),h0,ro,rj]}
        rw[ht a,ht b,vx]
       exact v2 _ _ uw},
    map_zero':=li fun w=>mz fun o _=>by{change(w o).val•bg p (d o) 0=0;rw[r8,ro]},map_add':=fun v₁ v₂=>li fun w=>by{change ∑o,(w o).val•bg p (d o) (v₁ o+v₂ o) =(∑o,(w o).val•bg p (d o) (v₁ o))+∑o,(w o).val•bg p (d o) (v₂ o);rw[<-mu];refine mn rfl fun o _=>by{rw[r7,rp]}}}
  have ua:nw un:=by
   refine⟨fun cz cv h=>li fun w=>?_,fun v=>⟨hd v,funext fun o=>?_⟩⟩
   {have hw:w=∑o:ι,(w o).val•(pw o 1:M):=by
     funext c2
     have f2:∀(s:qM ι) (g:ι->M),(∑o∈s,g o) c2=∑o∈s,g o c2:=by
      intro s g;induction s using mw with
      | empty=>rfl
      | insert a s ha t5=>rw[mo ha,mo ha,py,t5]
     rw[f2,mr c2];{simp};{intro o _ hne;simp[pA (Ne.symm hne)]};{intro hm;exact rZ (mq _) hm}
    rw[hw,rd,rd]
    refine mn rfl fun o _=>?_
    rw[rg,rg];congr 1;have h1:=((aa p (d o) (cz (pw o 1))).mp (cu cz o)).choose_spec;have h2:=((aa p (d o) (cv (pw o 1))).mp (cu cv o)).choose_spec;rw[<-h1,<-h2]
    exact qZ (bg p (d o)) (r0 h o)}
   {apply al p (d o)
    have h:=((aa p (d o) (hd v (pw o 1))).mp (cu (hd v) o)).choose_spec;change bg p (d o) (((aa p (d o) (hd v (pw o 1))).mp (cu (hd v) o)).choose)=_;rw[h];change ∑c2:ι,((pw o (1:W (p^d o)):M) c2).val•bg p (d c2) (v c2)=_;rw[mr o]
    {rw[pF]
     have wb:1 < p^d o:=by
      have vs:2<=p:=(Fact.out:p.Prime).two_le
      calc 1 < 2:=by omega
        _<=p^1:=by simpa using vs
        _<=p^d o:=oC (by omega) (r1 o)
     have u2:(1:W (p^d o)).val=1:=ZMod.val_one'' (by omega)
     rw[u2,rs]}
    {intro c2 _ hne;rw[pA hne];simp}
    {intro hm;exact rZ (mq _) hm}}
  let ti:=ld un ua
  exact⟨by rw[oo ti.toEquiv,oo eH.toEquiv.symm],mi M ti.toEquiv.symm⟩
 have _:qL (an.c →+ Tp p):=cc.2;obtain⟨tx⟩:=h3 (n-2) 1;have so:qL (F Hr (SE.bz (sw E p) 1) (n-2)):=mi (an.c →+ Tp p) (tx.trans pz).toEquiv.symm
 have td:ol (SE.bB (sw E p) n).ker =ol (F Hr (SE.bz (sw E p) 1) (n-2)):=by
  have sj:ol (SE.bB (sw E p) n).ker =ol (F Hr (SE.bD (sw E p)) n):=by{let v8:(SE.bB (sw E p) n).ker ≃ F Hr (SE.bD (sw E p)) n:={toFun:=qa,invFun:=fun w=>⟨w,ca w⟩,left_inv:=fun _=>U rfl,right_inv:=fun _=>rfl};exact oo v8}
  let lm:d6 (SE.bD (sw E p)) (sw Hr p):={a:={toFun:=fun v=>v.1,map_zero':=rfl,map_add':=fun _ _=>rfl},ms:=fun _ _=>rfl};let uf:d6 (sw Hr p) (SE.bD (sw E p)):={a:={toFun:=fun v=>⟨v,fun _=>rfl⟩,map_zero':=U rfl,map_add':=fun _ _=>U rfl},ms:=fun _ _=>U rfl};let tu:F Hr (SE.bD (sw E p)) n ≃+ sx Hr p n:={toFun:=b7 lm n,invFun:=b7 uf n,left_inv:=fun w=>by{obtain⟨cw,rfl⟩:=aN w;rfl},right_inv:=fun w=>by{obtain⟨cw,rfl⟩:=aN w;rfl},map_add':=(b7 lm n).map_add};let v9:sx Q p n ≃+ sx Hr p n:=ld _ (f1 n u5);rw[sj,oo tu.toEquiv,oo v9.toEquiv.symm,oo (tx.trans pz).toEquiv,cc.1]
 have hh:∀u j,1<=j->u+j<=n->¬(j=1/\u=n-2)->qC (F Hr (SE.bz (sw E p) j) u):=by
  intro u j tq f2 hne;obtain⟨eT⟩:=h3 u j;suffices hXr:qC (F Hr (Xr.bx p j) u) by{exact⟨fun a b=>eT.injective (@q8 _ hXr _ _)⟩};by_cases tm:j=1;{subst tm;by_cases tc:u < r;{exact tn u tc};{have u3:u=r+1:=by{omega};subst u3;exact tp (by omega)}}
  {have vv:2<=j:=by omega
   have u8:u < r\/(u=r/\j=2):=by
    by_cases uy:j=2
    {by_cases vp:u < r
     {exact Or.inl vp}
     {exact Or.inr ⟨by omega,uy⟩}}
    {exact Or.inl (by omega)}
   have h1:=lb p N e hN he an r vr (by omega) u j 1 vv (by omega) u8;let e1:Xr.c ≃+ (Xr.bF 1).c:={toFun:=fun x _=>x,invFun:=fun f=>f 0,left_inv:=fun _=>rfl,right_inv:=fun f=>funext fun i=>by{rw[lX i]},map_add':=fun _ _=>rfl};let mF:d6 ((Xr.bF 1).bx p j) (Xr.bx p j):=aM p j e1.toAddMonoidHom (fun _ _=>rfl);let mB:d6 (Xr.bx p j) ((Xr.bF 1).bx p j):=aM p j e1.symm.toAddMonoidHom (fun _ _=>rfl);refine⟨fun a b=>?_⟩;have hc:∀w:F Hr (Xr.bx p j) u,b7 mF u (b7 mB u w)=w:=fun w=>by{obtain⟨cw,rfl⟩:=aN w;apply qZ bw;apply U;funext g;obtain⟨cr,vw⟩:=aN (cw.1 g);change mF.a (mB.a (cw.1 g))=cw.1 g;rw[<-vw];change bw _=bw cr;apply qZ bw;apply U;funext s;let cf:(O j->B Xr.c)->Tp p:=cr.1;exact qZ cf (funext fun q=>su rfl)}
   rw[<-hc a,<-hc b,@q8 _ h1 (b7 mB u a) (b7 mB u b)]}
 have _:qL (B Xr.bH.c):=mi Xr.c oj
 have _:qL (ef c):=mi (Xr.c×Hr)
   {toFun:=fun p=>ef.mk p.1 p.2,invFun:=fun e=>(e.x,e.h),left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
 obtain⟨t0,k3⟩:=jc SE p n vu p2 (fun u j tq f2 hne=>hh u j tq (by omega) hne) so td (fun u j tq f2=>hh u j tq (by omega) (by omega));have v6:qC (sx E p n):=⟨fun a b=>by{obtain⟨a',rfl⟩:=k3 a;obtain⟨b',rfl⟩:=k3 b;rw[ca a',ca b']}⟩
 have p1:∃s:T,ol SE.ρ.ker=p^s:=by
  let eK:B Xr.c ≃ SE.ρ.ker:={toFun:=fun v=>⟨SE.ι v,(SE.exact _).mpr ⟨v,rfl⟩⟩,invFun:=fun u=>((SE.exact u.1).mp u.2).choose,left_inv:=fun v=>SE.ι_inj ((SE.exact (SE.ι v)).mp ((SE.exact _).mpr ⟨v,rfl⟩)).choose_spec,right_inv:=fun u=>U ((SE.exact u.1).mp u.2).choose_spec}
  have uv:∀x:Xr.c,∃k,p^k•x=0:=fun x=>⟨e,by
   rw[<-ox (W (p^e)),qo,rn]⟩
  obtain⟨ty,w0,dX,_,⟨eX⟩⟩:=fD p Xr.c uv;let _:qK ty:=w0;have _:∀i:ty,qS (p^dX i):=fun i=>⟨sh (dX i) (Fact.out:p.Prime).ne_zero⟩;refine⟨∑i:ty,dX i,?_⟩;rw[<-oo eK,oo ok,oo eX.toEquiv,om,np];simp only[qq,Finset.prod_pow_eq_pow_sum]
 refine⟨E,r4,r4,(ek.cd r).comp SE.ρ,(ek.cn r).comp SE.ρ_surj,fx SE.ρ (ek.cd r) SE.ρ_surj p1 (ek.bY r),?_⟩;intro i hs te;by_cases tc:i<=n-1;{exact t0 i hs tc};{have m1:i=n:=(by omega);subst m1;exact v6}
abbrev dR(c:T):Type:={p:T // p.Prime/\p<=c}
instance ks{c:T}(p:dR c):qT p.1.Prime:=⟨p.2.1⟩
instance kF(c:T):qL (dR c):=by{let f:dR c->O (c+1):=fun p=>⟨p.1,Nat.lt_succ_of_le p.2.2⟩;exact mj f (fun a b h=>U (qZ m9 h))}
def ev:T->T
 | 0=>0
 | 1=>0
 | 2=>0
 | k+1=>ev k+(k-1)
lemma jC(p N:T)[sv p](_hN:1<=N)(S:Type)[J S][qL S](cw:qC (F S (L S (Tp p)) 1)):∀k:T,1<=k->k<=N->∃(E:Type) (_:J E) (_:qL E) (ρ:E →* S×(O (ev k)->dU p N)),nu ρ/\ (∃s:T,ol ρ.ker=p^s)/\ (∀i,1<=i->i<=k->qC (sx E p i)):=by
 intro k
 induction k with
 | zero=>intro h1;omega
 | succ k' ih=>
  intro _ hf;by_cases hg:k'=0;{subst hg;let e0:S ≃* (S×(O (ev 1)->dU p N)):={toFun:=fun q=>(q,lS),invFun:=pJ,left_inv:=fun _=>rfl,right_inv:=fun⟨_,f⟩=>pI rfl (funext fun i=>lS i),map_mul':=fun _ _=>pI rfl (funext fun i=>lS i)};refine⟨S,r4,r4,e0.toMonoidHom,e0.surjective,⟨0,?_⟩,?_⟩;{rw[rD];exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y=>U (e0.injective (x.2.trans y.2.symm))⟩,⟨1⟩⟩};{intro i f1 hi;have : i=1:=by{omega};subst this;exact cw}}
  {
   obtain⟨cz,fg,h3,cv,c0,cf,cb⟩:=ih (by omega) (by omega);obtain⟨f2,cx,cy,c2,o,cc,ca⟩:=kY p N (k'+1) (by omega) hf cz (fun i f1 hi=>cb i f1 (by omega))
   have f0:ev (k'+1)=ev k'+(k'+1-2):=by{cases k' with|zero=>omega|succ hd=>{cases hd with|zero=>rfl|succ m=>rfl}}
   let c1:((S×(O (ev k')->dU p N))×(O (k'+1-2)->dU p N)) ≃*(S×(O (ev (k'+1))->dU p N)):=
    {toFun:=fun x=>
      (x.1.1,fun i=>if h:i.1 < ev k' then x.1.2 ⟨i.1,h⟩ else x.2 ⟨i.1-ev k',by omega⟩),
     invFun:=fun y=>((y.1,fun i=>y.2 ⟨i.1,by omega⟩),fun j=>y.2 ⟨ev k'+j.1,by omega⟩),
     left_inv:=fun⟨⟨q,f₁⟩,f₂⟩=>pI (pI rfl (funext fun i=>by dsimp only;exact rU i.2)) (funext fun j=>by{dsimp only;have hnot:¬ev k'+j.1 < ev k':=by{omega};rw[rV hnot];congr 1;apply lU;change ev k'+j.1-ev k'=j.1;omega}),
     right_inv:=fun⟨q,f⟩=>pI rfl (funext fun i=>by{dsimp only;by_cases h:i.1 < ev k';{exact rU h};{rw[rV h];congr 1;apply lU;change ev k'+(i.1-ev k')=i.1;omega}}),
     map_mul':=fun x y=>pI rfl (funext fun i=>by{dsimp only[pN,pB];split_ifs <;> rfl})}
   let b0:cz×(O (k'+1-2)->dU p N) →*(S×(O (ev k')->dU p N))×(O (k'+1-2)->dU p N):=od cv (oc _);have an:nu b0:=fun⟨a,b⟩=>by{obtain⟨e,rfl⟩:=c0 a;exact⟨(e,b),rfl⟩}
   have cu:∃s:T,ol b0.ker=p^s:=by
    obtain⟨s₁,e2⟩:=cf;let eK:b0.ker ≃ cv.ker:={toFun:=fun u=>⟨u.1.1,qZ pJ u.2⟩,invFun:=fun v=>⟨(v.1,1),pI v.2 rfl⟩,left_inv:=fun⟨⟨x,y⟩,h⟩=>U (pI rfl (qZ pL h).symm),right_inv:=fun _=>U rfl}
    exact⟨s₁,by rw[oo eK,e2]⟩
   let ρ:=c1.toMonoidHom.comp (b0.comp c2);have cr:nu ρ:=c1.surjective.comp (an.comp o);have e1:∃s:T,ol ρ.ker=p^s:=by{have hh:=fx c2 b0 o cc cu;refine fx (b0.comp c2) c1.toMonoidHom (an.comp o) hh ⟨0,?_⟩;rw[rD];exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y=>U (c1.injective (x.2.trans y.2.symm))⟩,⟨1⟩⟩}
   exact⟨f2,cx,cy,ρ,cr,e1,ca⟩}
lemma fr(cx:T):∃(G:Type) (_:J G) (_:qL G),Nontrivial G/\ ∀(p:T) [sv p] (i:T),1<=i->i<=cx-> qC (sx G p i):=by
 classical
 let N:=max cx 3;have tg:3<=N:=le_max_right cx 3;have hp:1<=N:=by{omega};have th:cx<=N:=le_max_left cx 3;have _:qK (dR (2*N+1)):=nl _;let c:T:=max (2*N+1) (Finset.univ.sup fun p:dR (2*N+1)=>ol (dU p.1 N));have tf:2*N+1<=c:=le_max_left _ _
 have f2:∀(p:dR c) (q:T),q.Prime->q ∣ ol (dU p.1 N)->q<=c:=by{intro p q hq e1;by_cases s0:p.1<=2*N+1;{let p':dR (2*N+1):=⟨p.1,p.2.1,s0⟩;have r3:0 < ol (dU p.1 N):=ot;have cu:q<=ol (dU p.1 N):=oF r3 e1;have f1:ol (dU p'.1 N)<=c:=(mN (f:=fun r:dR (2*N+1)=>ol (dU r.1 N)) (mq p')).trans (le_max_right _ _);exact cu.trans f1};{have hl:2*N+1 < p.1:=by{omega};exact(j6 p.1 N hp hl q hq e1).trans p.2.2}}
 let m:T:=ev N
 have tt:1<=m:=by
  have hge:∀k,3<=k->1<=ev k:=by{intro k hk;cases k with|zero=>omega|succ k1=>{cases k1 with|zero=>omega|succ k2=>{cases k2 with|zero=>omega|succ k3=>{change 1<=ev (k3+2)+(k3+1);omega}}}}
  exact hge N tg
 have _:qK (dR c):=nl _;let c2:Type:=∀p:dR c,O m->dU p.1 N
 have b0:∀p:dR c,∃(Ep:Type) (_:J Ep) (_:qL Ep) (an:Ep →* c2),nu an/\ (∃s:T,ol an.ker=p.1^s)/\ (∀i,1<=i->i<=N->qC (F Ep (L Ep (Tp p.1)) i)):=by
  intro p;let Qp:Type:=∀q:{q:dR c // q≠p},O m->dU q.1.1 N;have fg:f7 Qp:=aO fun q=>aO fun _=>k4 q.1.1 N hp;have sj:qC (F Qp (L Qp (Tp p.1)) 1):=fg.cP;obtain⟨Ep,ti,tj,hf,ca,f0,cb⟩:=jC p.1 N hp Qp sj N hp rI
  let eQ:(Qp×(O m->dU p.1 N)) ≃* c2:={toFun:=fun xy q=>if h:q=p then h ▸ xy.2 else xy.1 ⟨q,h⟩,invFun:=fun f=>(fun q=>f q.1,f p),left_inv:=fun⟨x,y⟩=>pI (funext fun q=>by simp[q.2]) (by simp),right_inv:=fun f=>funext fun q=>by{dsimp only;by_cases h:q=p;{subst h;simp only[↓reduceDIte]};{simp only[rV h]}},map_mul':=fun x y=>funext fun q=>by{by_cases h:q=p;{subst h;rw[pB];simp only[↓reduceDIte];rfl};{rw[pB];simp only[rV h];rfl}}}
  refine⟨Ep,ti,tj,eQ.toMonoidHom.comp hf,eQ.surjective.comp ca,?_,cb⟩;refine fx hf eQ.toMonoidHom ca f0 ⟨0,?_⟩;rw[rD];exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y=>U (eQ.injective (x.2.trans y.2.symm))⟩,⟨1⟩⟩
 let Ep:dR c->Type:=fun p=>(b0 p).choose;let _:∀p:dR c,J (Ep p):=fun p=>(b0 p).choose_spec.choose;let _:∀p:dR c,qL (Ep p):=fun p=>(b0 p).choose_spec.choose_spec.choose;let an:∀p:dR c,Ep p →* c2:=fun p=>(b0 p).choose_spec.choose_spec.choose_spec.choose;have o:∀p:dR c,nu (an p):=fun p=>(b0 p).choose_spec.choose_spec.choose_spec.choose_spec.1;have e0:∀p:dR c,∃s:T,ol (an p).ker=p.1^s:=fun p=>(b0 p).choose_spec.choose_spec.choose_spec.choose_spec.2.1;have cb:∀(p:dR c) (i:T),1<=i->i<=N->qC (F (Ep p) (L (Ep p) (Tp p.1)) i):=fun p=>(b0 p).choose_spec.choose_spec.choose_spec.choose_spec.2.2;let t4:qH (∀p:dR c,Ep p):={carrier:={g | ∀p₁ p₂:dR c,an p₁ (g p₁)=an p₂ (g p₂)},mul_mem':=fun {a b} ha hb p₁ p₂=>by{change an p₁ (a p₁*b p₁)=an p₂ (a p₂*b p₂);rw[r9,r9,ha p₁ p₂,hb p₁ p₂]},one_mem':=fun p₁ p₂=>by{change an p₁ 1=an p₂ 1;rw[ra,ra]},inv_mem':=fun {a} ha p₁ p₂=>by{change an p₁ (a p₁)⁻¹=an p₂ (a p₂)⁻¹;rw[map_inv,map_inv,ha p₁ p₂]}};let G:Type:=t4
 have hm:(2:T).Prime/\2<=c:=⟨Nat.prime_two,by omega⟩
 let p2:dR c:=⟨2,hm⟩;let e2:G →* c2:={toFun:=fun g=>an p2 (g.1 p2),map_one':=ra (an p2),map_mul':=fun a b=>r9 (an p2) (a.1 p2) (b.1 p2)};have c1:nu e2:=fun q=>⟨⟨fun p=>(o p q).choose,fun p₁ p₂=>by{rw[(o p₁ q).choose_spec,(o p₂ q).choose_spec]}⟩,(o p2 q).choose_spec⟩
 have cv:Nontrivial G:=by
  obtain⟨t1,t0,hne⟩:=jl 2 N hp;let c0:c2:=fun p i=>if h:p=p2 then h ▸ t1 else 1;let b1:c2:=fun p i=>if h:p=p2 then h ▸ t0 else 1
  have m0:c0≠b1:=fun h=>hne (by
   have:=r0 (r0 h p2) ⟨0,by omega⟩
   simpa[c0,b1] using this)
  obtain⟨g₁,pz⟩:=c1 c0;obtain⟨g₂,p1⟩:=c1 b1;exact⟨⟨g₁,g₂,fun h=>m0 (by rw[<-pz,<-p1,h])⟩⟩
 refine⟨G,r4,r4,cv,fun p _ i td te=>?_⟩;have tc:i<=N:=te.trans th;by_cases ta:p<=c
 {
  let S:dR c:=⟨p,Fact.out,ta⟩;let cc:G →* Ep S:={toFun:=fun g=>g.1 S,map_one':=rfl,map_mul':=fun _ _=>rfl}
  have cy:nu cc:=fun x=>⟨⟨fun q=>if h:q=S then h ▸ x else (o q (an S x)).choose,fun c0 b1=>by{by_cases h1:c0=S <;> by_cases h2:b1=S;{subst h1;subst h2;rfl};{subst h1;simp only[↓reduceDIte,rV h2];exact((o b1 _).choose_spec).symm};{subst h2;simp only[rV h1,↓reduceDIte];exact(o c0 _).choose_spec};{simp only[rV h1,rV h2];rw[(o c0 _).choose_spec,(o b1 _).choose_spec]}}⟩,by simp[cc]⟩
  let so:cc.ker ≃ ∀q:{q:dR c // q≠S},(an q.1).ker:=
   {toFun:=fun g q=>⟨g.1.1 q.1,by
     change an q.1 (g.1.1 q.1)=1;have heq:=g.1.2 q.1 S;have m1:g.1.1 S=1:=g.2
     rw[heq,m1,ra]⟩,
    invFun:=fun f=>
     ⟨⟨fun q=>if h:q=S then 1 else (f ⟨q,h⟩).1,fun c0 b1=>by
      have hq:∀q:dR c,an q (if h:q=S then 1 else (f ⟨q,h⟩).1)=1:=fun q=>by{by_cases h:q=S;{rw[rU h,ra]};{rw[rV h];exact(f ⟨q,h⟩).2}}
      rw[hq c0,hq b1]⟩,by simp[cc]⟩,
    left_inv:=fun⟨⟨g,hg⟩,m1⟩=>U (U (funext fun q=>by{by_cases h:q=S;{subst h;simp only[↓reduceDIte];exact m1.symm};{simp[h]}})),
    right_inv:=fun f=>funext fun⟨q,hq⟩=>U (by simp[hq])}
  have cf:ou (ol cc.ker) p:=by
   have _:qK {q:dR c // q≠S}:=nl _;have _:∀q:{q:dR c // q≠S},qK (an q.1).ker:=fun _=>nl _;rw[oo so,om,np]
   refine Nat.Coprime.prod_left fun q _=>?_
   obtain⟨s,hs⟩:=e0 q.1;rw[<-om,hs]
   refine Nat.Coprime.pow_left s ?_
   have hne:q.1.1≠p:=fun h=>q.2 (U h);exact(po q.1.2.1 (Fact.out:p.Prime)).mpr hne
  let Sp:de cc.ker G (Ep S):={ι:=cc.ker.subtype,ρ:=cc,ι_inj:=qb,ρ_surj:=cy,exact:=fun g=>⟨fun hg=>⟨⟨g,hg⟩,rfl⟩,by rintro⟨⟨_,hg⟩,rfl⟩;exact hg⟩}
  have lm:=Sp.bM (sw G p) (fun v hv=>(au p (ol cc.ker) cf).1 (by rwa[r8])) (fun v=>(au p (ol cc.ker) cf).2 v) i;let hr:d6 (Sp.bD (sw G p)) (L (Ep S) (Tp p)):={a:={toFun:=fun v=>v.1,map_zero':=rfl,map_add':=fun _ _=>rfl},ms:=fun _ _=>rfl};let r2:d6 (L (Ep S) (Tp p)) (Sp.bD (sw G p)):={a:={toFun:=fun v=>⟨v,fun _=>rfl⟩,map_zero':=U rfl,map_add':=fun _ _=>U rfl},ms:=fun _ _=>U rfl}
  have h3:qC (F (Ep S) (Sp.bD (sw G p)) i):=by
   refine⟨fun a b=>?_⟩
   have hc:∀w:F (Ep S) (Sp.bD (sw G p)) i,
     b7 r2 i (b7 hr i w)=w:=fun w=>by
    obtain⟨cw,rfl⟩:=aN w;rfl
   rw[<-hc a,<-hc b,@q8 _ (cb S i td tc) (b7 hr i a) (b7 hr i b)]
  exact⟨fun a b=>by{obtain⟨a',rfl⟩:=lm.2 a;obtain⟨b',rfl⟩:=lm.2 b;rw[@q8 _ h3 a' b']}⟩}
 {
  have hl:c < p:=by omega
  have hw:ou (ol G) p:=by
   have hn:ol G=ol c2*ol e2.ker:=by{have hq:=q1 e2.ker;rw[oo (pY e2 c1).toEquiv] at hq;exact hq}
   have m2:ol e2.ker=∏q:dR c,ol (an q).ker:=by
    let tk:e2.ker ≃ ∀q:dR c,(an q).ker:=
     {toFun:=fun g q=>⟨g.1.1 q,by change an q (g.1.1 q)=1;rw[g.1.2 q p2];exact g.2⟩,invFun:=fun f=>
       ⟨⟨fun q=>(f q).1,fun c0 b1=>by{rw[(f c0).2,(f b1).2]}⟩,(f p2).2⟩,
      left_inv:=fun _=>U (U rfl),right_inv:=fun _=>funext fun _=>U rfl}
    have _:∀q:dR c,qK (an q).ker:=fun _=>nl _;rw[oo tk,om,np];exact n0 rfl fun q _=>(om).symm
   rw[hn,m2]
   refine Nat.Coprime.mul_left ?_ ?_
   {have _:∀q:dR c,qK (dU q.1 N):=fun _=>nl _
    rw[om,np]
    refine Nat.Coprime.prod_left fun q _=>?_
    rw[no,nn,<-om]
    refine Nat.Coprime.pow_left m ?_
    exact((Fact.out:p.Prime).coprime_iff_not_dvd.mpr fun e1=>rZ (f2 q p Fact.out e1) (by omega)).symm}
   {refine Nat.Coprime.prod_left fun q _=>?_
    obtain⟨s,hs⟩:=e0 q;rw[hs]
    refine Nat.Coprime.pow_left s ?_
    have hne:q.1≠p:=by{have:=q.2.2;omega}
    exact(po q.2.1 (Fact.out:p.Prime)).mpr hne}
  obtain⟨k,rfl⟩:=oG (by omega:i≠0);refine⟨fun a b=>?_⟩;rw[<-rJ];set z:=a-b;have h0:ol G•z=0:=ah (sw G p) k z;let hh:Tp p →+ Tp p:={toFun:=fun v=>ol G•v,map_zero':=ro (ol G),map_add':=fun u v=>rp (ol G) u v};let ht:=ld hh (au p (ol G) hw);let mF:d6 (sw G p) (sw G p):={a:=ht.toAddMonoidHom,ms:=fun _ _=>rfl};let mB:d6 (sw G p) (sw G p):={a:=ht.symm.toAddMonoidHom,ms:=fun _ _=>rfl}
  have sc:b7 mF (k+1) z=ol G•z:=by
   obtain⟨cz,qc⟩:=aN z;rw[<-qc];change bw _=_;rw[<-rg (bw:dW _ (k+1) →+ _)];apply qZ bw;apply U;funext t
   have tb:∀(r:T) (c:dW (d1 G (sw G p)) (k+1)),(r•c).1 t=r•c.1 t:=by
    intro r c;induction r with
    | zero=>simp;rfl
    | succ r t8=>rw[rv,rv];exact qZ (· + c.1 t) t8
   exact(tb (ol G) cz).symm
  have r1:b7 mB (k+1) (b7 mF (k+1) z)=z:=by{obtain⟨cz,qc⟩:=aN z;rw[<-qc];change bw _=bw cz;apply qZ bw;apply U;funext t;exact ht.symm_apply_apply (cz.1 t)}
  rw[<-r1,sc,h0,r8]}
lemma mo_52552_disproof :¬(∃N:T,0 < N/\∀(G:Type) [J G] [qL G],(∀i:T,1<=i->i<=N->qC (groupHomology (Rep.trivial I G I) i))->
  qC G):=by
 rintro⟨N,_,hN⟩;obtain⟨G,c2,ca,an,b0⟩:=fr N;have S:∀i:T,1<=i->i<=N->qC (groupHomology (Rep.trivial I G I) i):=by{intro i c0 b1;obtain⟨k,rfl⟩:=oG (by omega:i≠0);exact fT k (fun p _=>b0 p (k+1) c0 b1)};have o:qC G:=hN G S;exact rZ o (not_subsingleton_iff_nontrivial.mpr an)
end
end MO52552

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_52552.main) := MO52552.mo_52552_disproof
