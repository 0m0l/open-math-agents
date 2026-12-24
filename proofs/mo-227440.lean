import OMAStatements.S_mo_227440
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.Matrix
open OMA.S_mo_227440 ValuativeRel
open AddMonoidHom renaming id->fD
open AddSubgroup renaming card_eq_card_quotient_mul_card_addSubgroup->cK,inclusion->d2,isOpen_of_mem_nhds->jz
open Bool renaming bne_false->ba,false_eq_true->bg,false_bne->cQ,not_eq_false'->dA,eq_true_of_not_eq_false->eA,false_ne_true->eK,eq_false_iff->fP,not_eq_true->f4,not_eq_true'->it
open CharP renaming cast_eq_zero->cm,char_is_prime_or_zero->cE,char_ne_one->ie
open Complex renaming I->gp,exp->i8
open Continuous renaming subtype_mk->aB,matrix_det->co
open ContinuousAt renaming comp->jv
open DFunLike renaming congr_fun->gT
open Eq renaming trans->fC
open Equiv renaming sum_comp->cO,addRight->fm,coe_addRight->fE,ofInjective->ic
open Filter renaming eventually_atTop->d0,mem_map->eE,atTop->fH,Tendsto->gg,eventually_all->gJ
open Filter.Eventually renaming of_forall->i0
open Fin renaming succ_ne_zero->b8,lt_def->dk,succEmb->dz,ext->d1,rev_rev->d9,val_ne_of_ne->fd,rev_lt_rev->fv,mk->fw,succ_inj->fU,le_def->gx,prod_univ_castSucc->gZ,sum_univ_succ->iI,cases->iZ,rev_eq_iff->je,last->jf,val->jm,ne_of_gt->jn,ext_iff->ju
open Finite renaming card_le_one_iff_subsingleton->fu,of_equiv->f3
open FiniteField renaming card->gI
open Finset renaming mem_univ->ae,sum_congr->aj,univ->an,sum_eq_single->ap,mem_filter->aw,sum_eq_zero->aL,mul_sum->aS,sum_add_distrib->bc,add_sum_erase->bf,mem_erase->bv,le_sup->b7,sum_sub_distrib->cc,sum_insert->ch,induction_on->cF,mem_insert_self->cW,sum_ite_eq'->c6,prod_eq_one->c7,sum_comm->c9,mem_insert->db,mem_insert_of_mem->dh,sum_fiberwise_of_maps_to->di,sum_mul->dq,mem_image->dr,card_insert_of_notMem->dy,sum_const_zero->dG,prod_congr->d7,not_nonempty_iff_eq_empty->d8,sum_empty->ei,sum_const->ej,card_univ->ek,subset_univ->eD,mem_singleton_self->eJ,sum_subset->eM,card_empty->eN,card_erase_of_mem->eR,sum_image->eZ,prod_ne_zero_iff->e6,card_pair->e7,sum_neg_distrib->fb,prod_filter_mul_prod_filter_not->fj,mem_singleton->fk,card_le_card->fp,univ_unique->fz,prod_insert->fA,Icc->fB,card_le_card_of_injOn->f2,sum_map->gd,filter_eq_empty_iff->gf,prod_update_of_mem->gk,mem_of_mem_erase->gv,mem_image_of_mem->gw,disjoint_filter->gC,sum_singleton->gS,notMem_empty->gY,sum_ite_eq->h5,mem_union->ia,mem_range->ib,card_map->iq,card_bij->ir,mem_map->iE,mem_Ioo->iF,mem_Icc->iG,ext_iff->iH,range->i6,image->i7,Ioo->jj
open Fintype renaming ofFinite->ar,card->bl,one_lt_card->er,card_units->ft,card_unique->gQ,card_fin->hZ
open Function renaming update->aa,update_self->ax,Surjective->aO,update_of_ne->aY,Injective->bG,update_apply->cf,update_idem->cj,iterate_succ_apply'->fO,RightInverse->gu,LeftInverse->gB
open Function.Bijective renaming sum_comp->iD
open Int renaming not_odd_iff_even->aK,even_or_odd->dg,toNat_of_nonneg->dt,even_iff->fT,toNat->f9,emod_nonneg->gj,emod_lt_of_pos->ip,self_le_toNat->iC
open IsAlgClosed renaming splits->jy
open IsCyclic renaming exists_generator->eC
open IsLocalRing renaming residue->ai,residue_eq_zero_iff->aX,residue_surjective->bh,maximalIdeal->c8,mem_maximalIdeal->jx
open IsNonarchimedeanLocalField renaming valueGroupWithZeroIsoInt->aq
open IsSquare renaming zero->io,one->iB
open IsTopologicalAddGroup renaming rightUniformSpace->hY
open IsValuativeTopology renaming hasBasis_nhds_zero->eB,mem_nhds_zero_iff->il
open LinearEquiv renaming ext->cw,ofLinearMap->fZ,congr_fun->gc,coe_coe->go,ofEq->jw
open LinearMap renaming ext->bB,congr_fun->bU,ker->cs,sub_apply->df,mem_ker->dx,smul_apply->dK,zero_apply->fc,comp_smul->gA
open List renaming idxOf_lt_length_of_mem->aE,prod_cons->aU,map_cons->a7,finRange->bw,mem_cons_of_mem->bM,mem_cons_self->cn,mem_map->cH,nodup_cons->dd,mem_cons->dj,nodup_finRange->ds,map_append->dF,ofFn->dJ,not_mem_nil->dT,mem_finRange->ee,prod_append->en,map_ofFn->gz,map_map->gP,map_congr_left->hK,filterMap_cons->hO,mem_filterMap->h9,reverse_cons->ij,prod_eq_zero->ik,mem_filter->iY,sum_cons->jc,prod_nil->jd,map_nil->jh,get_mem->ji
open Matrix renaming GeneralLinearGroup->ad,fromBlocks_multiply->af,single_apply->ah,one_apply->ak,symplecticGroup->am,diagonal->ao,mul_apply->au,add_apply->av,mul_assoc->az,one_apply_ne->aA,transpose_smul->aG,single->aH,transpose_mul->aQ,of_apply->aT,fromBlocks->aW,transpose_apply->aZ,one_apply_eq->a0,J->a8,mulVec->bb,transpose_transpose->br,smul_apply->bs,diagonal_transpose->bt,mul_one->bu,fromBlocks_one->bz,mul_nonsing_inv->bD,transpose_neg->bE,mul_diagonal->bI,nonsing_inv_mul->bJ,of->bK,one_mul->bP,diagonal_mul->bV,diagonal_mul_diagonal->bY,transpose_one->ca,det_transpose->cb,sub_apply->cd,dotProduct_mulVec->ce,det_of_isLowerTriangular->ck,mulVec_mulVec->cl,mulVec_single_one->cA,inv_eq_right_inv->cR,transpose_nonsing_inv->cS,mul_zero->cT,mul_neg->cZ,det_one->c5,det_neg->dp,diagonal_apply->dD,adjugate_apply->dE,zero_apply->dH,mulVec_sub->dI,det_mul->dO,zero_mul->dY,updateRow_apply->d3,neg_mul->d4,inv_eq_left_inv->d5,add_mulVec->d6,fromBlocks_inj->eg,fromBlocks_mulVec->eP,diagonal_apply_ne->eQ,transpose->eX,neg_apply->eY,transpose_sub->fg,transpose_add->fh,mul_add->fi,det_diagonal->fo,det_eq_sum_mul_adjugate_col->fy,neg_mulVec->fF,mulVec_add->fG,det_of_isUpperTriangular->fK,smul_mul->fX,mul_smul->fY,fromBlocks_transpose->f8,det->gb,vecMul_transpose->gr,updateRow_self->gF,transpose_zero->gG,vecMul_vecMul->gM,vecMul_mulVec->gN,transpose_inj->gO,updateRow_ne->gX,one_mulVec->hJ,det_apply->h7,J_squared->h8,sub_mul->iy,inv_def->iz,add_mul->iA,ext->jg
open Matrix.GeneralLinearGroup renaming val_mk''->bO,mk''->cU,map->gH
open Module renaming End->bH,finrank->bZ,finrank_pos->cY,nontrivial_of_finrank_pos->da,Dual->jb
open Module.Basis renaming span_apply->js,span->jt
open Module.End renaming mul_apply->aJ,one_apply->b0
open MonoidHom renaming mem_ker->bN,coe_mk->cB,ext->h6
open MulEquiv renaming ext->ix
open MulOpposite renaming continuous_op->dM
open Multiplicative renaming toAdd->eO
open Multiset renaming prod_cons->gL,map_cons->gW
open MvPolynomial renaming eval->bL,X->el,C->eV,funext->gi
open Nat renaming card->ay,lt_of_lt_of_le->a9,card_eq_fintype_card->bj,succ_le_of_lt->bp,lt_succ_self->cJ,strong_induction_on->du,cast_zero->dL,card_congr->ef,le_of_dvd->eo,sub_zero->eH,lt_irrefl->fa,choose_zero_right->fl,zero_le->fs,sub_add_cancel->fJ,cast_one->fS,cast_ne_zero->f6,Prime->f7,not_lt_zero->gh,finite_of_card_ne_zero->gq,eq_of_mul_eq_mul_left->gy,lt_succ_iff_lt_or_eq->gE,even_mul_pred_self->gU,cast_pow->gV,choose_one_right->hE,add_sub_cancel->ii,gcd_eq_gcd_ab->iw,le_induction->iX,le_of_lt->jl,cast_le->jq,Coprime->jr
open Ne renaming symm->bA
open OneHom renaming coe_mk->cX
open Or renaming inl->cq,inr->cI
open Pi renaming single->bo,single_apply->cg,single_eq_of_ne->dB,one_apply->eh,add_apply->ff,single_eq_same->iW
open Polynomial renaming X->bi,C->bq,aeval->cV,coeff_C_mul->dl,derivative->eU,coeff_mul_X->ga,coeff_add->gn,C_1->g8
open Prod renaming mk_mul_mk->bx,inv_mk->cP,ext->eI,snd->i5,pow_mk->jk
open Quotient renaming out->ab,out_eq->bn,mk->iV
open QuotientAddGroup renaming mk->aD,mk_surjective->aR,eq->bk,quotientKerEquivOfSurjective->bX,map->cp,eq_zero_iff->de,quotientAddEquivOfEq->dv,mk'->fN,lift->i4
open Real renaming pi->gK
open Ring renaming inverse_eq_inv'->g7
open RingHom renaming map_det->dW
open SemidirectProduct renaming inr->bW,inl->b9,right_inr->iK,right_inl->iL,right->iM,mul_right->iN,mul_left->iO,lift_inr->iP,lift_inl->iQ,lift->iR,left_inr->iS,left_inl->iT,inl_left_mul_inr_right->iU
open Set renaming range->bR,mem_preimage->f5,mem_singleton_iff->g6,disjoint_left->iv,univ->ja
open SubNegMonoid renaming zsmul_succ'->fM,zsmul_neg'->fR
open Subgroup renaming subset_closure->aC,closure->aV,center->bm,closure_induction->bC,mem_zpowers_iff->cz,mem_center_iff->cC,mem_top->dN,list_prod_mem->gm,closure_le->gD,coe_mul->g5
open Submodule renaming nontrivial_iff_ne_bot->ci,mem_span_singleton_self->cD,finrank_lt_finrank_of_lt->dU,mem_iInf->et,mem_bot->fr,mem_span_singleton->fI,span->fQ,subset_span->gl
open Submodule.Quotient renaming mk->bQ,mk_eq_zero->dV,mk_surjective->eT,mk_add->iu
open Submonoid renaming coe_mul->be
open SubmonoidClass renaming coe_pow->fL
open Subsingleton renaming elim->jp
open Subtype renaming ext->ac,val->aI,mk->i9
open Sum renaming inl->aF,inr->aM,elim->g9
open SymplecticGroup renaming mem_iff->cr,transpose_mem->dZ,coe_inv->es
open TopologicalSpace renaming induced->i3
open Topology renaming IsInducing->dS
open Topology.IsInducing renaming subtypeVal->e9,of_comp->ig
open Units renaming mk0->ag,val_inv_eq_inv_val->al,val_mul->aN,ext->aP,val_neg->bd,val_one->bF,val_pow_eq_pow_val->bT,val->cG,isInducing_embedProduct->cN,continuous_val->dP,val_mk0->dX,mkOfMulEqOne->eG,smul_def->iJ
open Valuation renaming map_neg->cL,map_add->dw,ne_zero_iff->e8,map_sub->fq,map_add_eq_of_lt_left->fx,mem_integer_iff->fW
open ValuativeRel renaming valuation->fV,valuation_surjective->jo
open WithZero renaming coe_unzero->dQ,exp->eS,exp_lt_exp->fe,coe_inj->g0
open _root_ renaming mul_assoc->jC,dotProduct->jD,Complex->jE,Fin->jF,Continuous->jH,congrArg->jI,map_mul->jM,TopologicalSpace->jO,Int->jP,if_neg->jS,one_mul->jT,mul_zero->jV,mul_one->jW,ringChar->jY,continuous_subtype_val->jZ,mul_inv_cancel->j1,add_zero->j2,continuous_const->j6,Matrix->j7,continuous_apply_apply->j9,continuous_matrix->kh,congrFun->ki,mul_comm->kq,zero_add->kv,zero_mul->ky,IsNonarchimedeanLocalField->kz,map_one->kD,if_pos->kE,Nat->kK,map_inv->kO,inv_eq_of_mul_eq_one_right->kQ,add_comm->k0,IsTopologicalGroup->k1,CommRing->k2,AddCommGroup->k6,Finset->ld,le_max_right->lh,Fintype->ll,sub_eq_add_neg->lr,add_mul->ly,pow_succ->lC,le_max_left->lH,eq_mul_of_mul_inv_eq->lI,IsSquare->lJ,mul_sub->lL,mul_add->lM,add_neg_cancel->lO,absurd->lV,sub_self->lX,neg_add_cancel->lY,inv_mul_cancel₀->lZ,mul_ne_zero->l7,mul_inv_rev->l8,lt_of_le_of_lt->mb,inv_ne_zero->me,ValuativeRel->mh,mul_left_cancel->mo,neg_neg->mF,smul_eq_mul->mJ,mul_inv_cancel_left->mS,map_pow->mU,bne_self_eq_false->mV,map_zero->m0,eq_or_ne->m4,eq_of_mul_inv_eq_one->nc,le_rfl->nf,zpow_add->nl,lt_or_gt_of_ne->nm,IsTopologicalRing->nn,sub_mul->nx,inv_inv->ny,one_smul->nz,le_trans->nA,mul_left_comm->nK,IsCoveringMap->nM,Field->nQ,mul_inv_cancel₀->n1,continuous_iff_continuousAt->od,List->oe,smul_smul->oo,Submodule->oq,Nontrivial->ox,neg_zero->oG,eq_of_sub_eq_zero->oH,Group->oI,pow_mul->o3,mul_right_cancel->o7,inv_mul_cancel->o8,dotProduct_sub->o9,Module->pa,IsUnit->pb,one_pow->pt,pow_zero->pE,Subgroup->pF,inv_one->pO,decide_eq_true_eq->pP,one_ne_zero->p4,map_smul->p5,inv_mul_cancel_right->p6,orderOf_eq_card_of_forall_mem_zpowers->qh,MvPolynomial->qi,lt_trichotomy->qA,zpow_eq_zpow_iff_modEq->rl,lt_of_le_of_ne->rm,if_true->rn,dotProduct_add->ro,dif_pos->rp,continuous_snd->rq,continuous_fst->rr,Infinite->rs,zero_smul->r7,smul_zero->r8,continuous_of_discreteTopology->r9,add_assoc->sc,pow_add->se,neg_mul->sf,mul_pow->sg,map_sub->sh,neg_mul_neg->sm,add_smul->sn,Finite->sQ,smul_left_injective->sS,mul_right_cancel₀->sV,dif_neg->tm,mul_left_cancel₀->tM,conj_pow->tN,Polynomial->tO,pow_ne_zero->t9,mul_neg->ua,map_add->ub,map_list_prod->uN,zero_mem->vd,pow_succ'->ve,AlgebraicClosure->vf,mul_inv_cancel_left₀->vy,inv_pow->vz,continuousOn_iff_continuous_domRestrict->we,zpow_add₀->wM,sub_add_cancel->wN,continuous_inv->wO,and_self->wP,eq_comm->wY,max_le->yq,isUnit_iff_ne_zero->yr,true_and->yH,sub_zero->yI,not_true_eq_false->yJ,not_false_eq_true->yK,neg_one_pow_eq_or->yL,and_comm->yM,T2Space->yN,Subsingleton->yO,Commute->yP,zpow_zero->zR,DiscreteTopology->zS,ContinuousInv₀->zT,neg_one_mul->zU,le_antisymm->zV,AddSubgroup->zW,ite_mul->Bl,instTopologicalSpaceSubtype->Bo,eq_neg_of_add_eq_zero_right->Bp,zpow_mul->Ck,lt_or_eq_of_le->Cl,eq_top_iff->Cm,eq_neg_of_add_eq_zero_left->Cn,add_dotProduct->Co,IsOpen->Cp,isUnit_of_mul_isUnit_left->De,ZMod->Ee,mul_inv_cancel_right₀->Em,decide_eq_false_iff_not->En,and_false->Eo,zpow_natCast->GD,mul_ite->GE,map_neg->GF,inv_mul_cancel_left₀->GG,T1Space->GH,ContinuousOn->GI,uniqueOfSubsingleton->IH,mul_inv_eq_of_eq_mul->II,mul_inv_cancel_right->IJ,le_of_lt->IK,inv_mul_cancel_left->Jy,map_inv₀->Mh,algebraMap->Mi,abs_nonneg->Mj,pow_one->ME,orderOf->MF,ne_eq->MG,LinearIndependent->MH,dvd_trans->P7,mem_of_mem_nhds->QH,add_left_cancel->QI,Set->QJ,neg_smul->T9,mul_smul->Ua,decide_eq_true->Ub,Unique->Uc,MulAut->Ud
open ValuativeRel renaming valuation->jB,ValueGroupWithZero->l5
open OMA.S_mo_227440 renaming innerIdx->jX,heisenbergSubgroup->j3,spEmbedMatrix->kY,jacobiSubgroup->k5,IsMetaplecticCover->pu,IsHeisenbergAction->tP
namespace Q1
universe u v
open ValuativeRel
open scoped WithZero
section S3
variable (K:Type u) [nQ K][mh K][jO K]
 [kz K]
noncomputable def jU (x:Kˣ):jP:=-eO
 ((aq K (jB K (x:K))).unzero
  (by simp))
@[simp] lemma qV:jU K 1=0:=by
 have h0:aq K (jB K ((1:Kˣ):K))≠0:=by simp
 have h1:(aq K (jB K ((1:Kˣ):K))).unzero h0=1:=by rw[<-g0,dQ h0];simp
 simp only[jU,h1,toAdd_one,oG]
@[simp] lemma kT (x y:Kˣ):jU K (x*y)=jU K x+jU K y:=by
 have hx:aq K (jB K (x:K))≠0:=by simp
 have hy:aq K (jB K (y:K))≠0:=by simp
 have tR:aq K (jB K ((x*y:Kˣ):K))≠0:=by simp
 have hm:(aq K (jB K ((x*y:Kˣ):K))).unzero tR=(aq K (jB K (x:K))).unzero hx*(aq K (jB K (y:K))).unzero hy:=by rw[<-g0];simp[jM]
 simp only[jU,hm,toAdd_mul];omega
@[simp] lemma oC (x:Kˣ):jU K x⁻¹ = -jU K x:=by have:=kT K x x⁻¹;rw[j1,qV] at this;omega
@[simp] lemma rN (x:Kˣ) (n:kK):jU K (x^n)=(n:jP)*jU K x:=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[lC,kT,ih];push_cast;ring
@[simp] lemma k4 (x:Kˣ) (n:jP):jU K (x^n)=n*jU K x:=by
 cases n with
 | ofNat k=>simp
 | negSucc k=>rw[zpow_negSucc,oC,rN,Int.negSucc_eq];push_cast;ring
@[simp] lemma zd:jU K (-1:Kˣ)=0:=by
 have h:jU K ((-1:Kˣ)*(-1:Kˣ))=jU K (-1)+jU K (-1):=kT K _ _;have h1:(-1:Kˣ)*(-1:Kˣ)=1:=by ext;simp
 rw[h1,qV] at h;omega
@[simp] lemma MJ (x:Kˣ):jU K (-x)=jU K x:=by rw[show (-x:Kˣ)=(-1)*x by ext;simp,kT,zd,kv]
lemma oE (x:Kˣ):aq K (jB K (x:K))=eS (-jU K x):=by
 have hx:aq K (jB K (x:K))≠0:=by simp
 simp only[jU,mF];exact (dQ hx).symm
lemma kI {x y:Kˣ} :
  jB K (x:K)<=jB K (y:K)↔jU K y<=jU K x:=by
 rw[<-map_le_map_iff (aq K),oE,oE,WithZero.exp_le_exp];omega
lemma o4 {x y:Kˣ} :
  jB K (x:K) < jB K (y:K)↔jU K y < jU K x:=by
 rw[<-map_lt_map_iff (aq K),oE,oE,fe];omega
lemma jN (x:Kˣ):jB K (x:K)<=1↔0<=jU K x:=by simpa using kI K (x:=x) (y:=1)
lemma kZ (x:Kˣ):jB K (x:K) < 1↔1<=jU K x:=by have h:=o4 K (x:=x) (y:=1);simp only[bF,kD,qV] at h;exact h.trans (by omega)
lemma kM (x:Kˣ):jB K (x:K)=1↔jU K x=0:=by rw[le_antisymm_iff,jN];have h:=kI K (x:=1) (y:=x);simp only[bF,kD,qV] at h;rw[h];omega
lemma n4:∃ o:Kˣ,jU K o=1:=by
 let a:l5 K:=(aq K).symm (eS (-1:jP))
 obtain⟨x,EF⟩:=jo a;have ha:aq K (jB K x)=eS (-1:jP):=by simp[EF,a]
 have hx:x≠0:=fun h=>by rw[h,m0,m0] at ha;exact WithZero.exp_ne_zero ha.symm
 refine⟨ag x hx,?_⟩;have h1:=oE K (ag x hx);rw[dX,ha,WithZero.exp_inj] at h1;omega
omit [mh K][jO K][kz K] in
lemma mR (kf:2 < jY K):f7 (jY K)/\Odd (jY K)/\(2:K)≠0:=by
 have hp:f7 (jY K):=by
  rcases cE K (jY K) with h | h
  · exact h
  · omega
 have lj:Odd (jY K):=hp.odd_of_ne_two (by omega);have h2:(2:K)≠0:=by intro h0;have AP:jY K∣2:=(ringChar.spec K 2).mp h0;have sN:=eo (by norm_num) AP;omega
 exact⟨hp,lj,h2⟩
lemma ok:rs K:=by obtain⟨o,jK⟩:=n4 K;refine Infinite.of_injective (fun k:kK=>((o ^ k:Kˣ):K)) ?_;intro a b nO;have h':o ^ a=o ^ b:=aP nO;have hv:=jI (jU K) h';simp[jK] at hv;exact hv
lemma qF (kf:2 < jY K) {m:kK} (hm:1<=m) (hmK:(m:K)≠0)
   {h:K} (hh:jB K h < 1):∃ y:K,y^m=1+h:=by
 by_cases OE:h=0
 · exact⟨1,by simp[OE]⟩
 let _:UniformSpace K:=hY K
 have _:IsUniformAddGroup K:=isUniformAddGroup_of_addCommGroup (G:=K);have _:CompleteSpace K:=inferInstance;have xq:∀ k:kK,jB K (k:K)<=1:=fun k=>by
   induction k with
   | zero=>simp
   | succ k ih=>push_cast;exact nA (dw _ _ _) (yq ih (by simp))
 have HZ:∀ k:jP,jB K (k:K)<=1:=fun k=>by
   cases k with
   | ofNat j=>simpa using xq j
   | negSucc j=>rw[Int.cast_negSucc,cL];exact_mod_cast xq (j+1)
 have hvm:jB K (m:K)=1:=by
   have sN:jB K (m:K)<=1:=xq m;rcases Cl sN with oz | mT
   ·
     have oN:¬(jY K∣m):=fun hd=>hmK ((ringChar.spec K m).mpr hd);rcases cE K (jY K) with hp | hz
     · have Lf:jr m (jY K):=(hp.coprime_iff_not_dvd.mpr oN).symm
       have Gc:=iw m (jY K);rw[Lf.gcd_eq_one] at Gc;have h1:(1:K)=(m:K)*(Nat.gcdA m (jY K):K):=by
        have:=jI (Int.cast (R:=K)) Gc
        simp at this;exact this
       have zm:(1:l5 K)<=jB K (m:K):=by
        calc (1:l5 K)=jB K (1:K):=(kD (jB K)).symm
          _ = jB K (m:K)*jB K (Nat.gcdA m (jY K):K):=by rw[h1,jM]
          _ <= jB K (m:K)*1 :=
              mul_le_mul_right (HZ _) _
          _ = jB K (m:K):=jW _
       exact lV oz (not_lt_of_ge zm)
     · omega
   · exact mT
 let a:K:=1+h
 let xB:K->K:=fun y=>y-(y^m-a)*((m:K)*y^(m-1))⁻¹
 let y:kK->K:=fun k=>xB^[k] 1
 let r:=jB K h
 have Ky:0 < r:=by simpa[r,zero_lt_iff] using OE
 have yv:r < 1:=hh;have sC:∀(z:K) (n:kK),1<=n->jB K (z-1) < 1->jB K (z^m-a)<=r^n->jB K (xB z-z)<=r^n/\jB K (xB z-1) < 1/\jB K ((xB z)^m-a)<=r^(n+1):=by
   intro z n hn Hf hza;have Uj:jB K z=1:=by
     have:z=1+(z-1):=by ring
     rw[this,k0,Valuation.map_add_eq_of_lt_right _ (by simpa using Hf),kD]
   have Nc:jB K ((m:K)*z^(m-1))=1:=by rw[jM,hvm,mU,Uj,pt,jW]
   let d:K:=-((z^m-a)*((m:K)*z^(m-1))⁻¹)
   have Ry:xB z=z+d:=by simp[xB,d,lr]
   have BA:jB K d<=r^n:=by
     rw[show jB K d=jB K (z^m-a)*(jB K ((m:K)*z^(m-1)))⁻¹ by
       dsimp only[d];rw[cL,jM,Mh],Nc,pO,jW];exact hza
   have Kr:r^n < 1:=pow_lt_one₀ (IK Ky) yv (by omega);have Rx:jB K (xB z-1) < 1:=by
     have:xB z-1=(z-1)+d:=by rw[Ry];ring
     rw[this];exact mb (dw _ _ _) (max_lt Hf (mb BA Kr))
   have Qh:(m:K)*z^(m-1)*d = -(z^m-a):=by
     have oN:(m:K)*z^(m-1)≠0:=fun h0=>by simp[h0] at Nc
     calc (m:K)*z^(m-1)*d = -((z^m-a)*(((m:K)*z^(m-1))⁻¹*((m:K)*z^(m-1)))):=by
           simp only[d];ring
       _ = -(z^m-a):=by rw[lZ oN,jW]
   have LA:(z+d)^m-a = ∑ k∈fB 2 m,(m.choose k:K)*z^(m-k)*d^k:=by
     rw[k0 z d,add_pow];rcases eq_or_lt_of_le hm with rfl | Qi
     · have Sf:d = -(z-a):=by simpa using Qh
       have hI:(fB 2 1:ld kK) = ∅ := by simp
       rw[hI,ei,Finset.sum_range_succ,Finset.sum_range_one];simp only[fl,hE,fS,pE,ME,jW,jT];linear_combination Sf
     · have tx:i6 (m+1)=insert 0 (insert 1 (fB 2 m)):=by
        ext k;simp only[ib,db,iG];omega
       rw[tx,ch (by simp),ch (by simp)];simp only[pE,eH,jT,fl,fS,ME,hE];have KO:d*z^(m-1)*(m:K)+z^m-a=0:=by
        have:d*z^(m-1)*(m:K)=(m:K)*z^(m-1)*d:=by ring
        rw[this,Qh];ring
       have zq:∑ x∈fB 2 m,d^x*z^(m-x)*(m.choose x:K) = ∑ k∈fB 2 m,(m.choose k:K)*z^(m-k)*d^k:=aj rfl fun k _ => by ring
       rw[zq];linear_combination KO
   have Kt:jB K ((xB z)^m-a)<=r^(n+1):=by
     rw[Ry,LA];have Hp:∀(S:ld kK) (f:kK->K) (B:l5 K),(∀ k∈S,jB K (f k)<=B)->jB K (∑ k∈S,f k)<=B:=by
       intro S f B hB;classical
       induction S using cF with
       | empty=>simp
       | insert a S ha ih =>
        rw[ch ha];exact nA (dw _ _ _) (yq (hB a (cW a S)) (ih fun k hk=>hB k (dh hk)))
     refine Hp _ _ _ fun k hk => ?_;have Mr:2<=k:=(iG.mp hk).1;rw[jM,jM,mU,Uj,pt,jW,mU]
     calc jB K (m.choose k:K)*jB K d^k
         <= 1*(r^n)^k:=mul_le_mul' (xq _) (pow_le_pow_left' BA k)
       _ = r^(n*k):=by rw[jT,<-o3]
       _ <= r^(n+1):=by
           have sN:n+1<=n*k:=by nlinarith
           have yE:∀{p q:kK},p<=q->r^q<=r^p:=fun {p q} hpq=>by
             induction q,hpq using iX with
             | base=>exact nf
             | succ q _ ih=>rw[lC];exact nA (mul_le_of_le_one_right' (IK yv)) ih
           exact yE sN
   refine⟨?_,Rx,Kt⟩;simpa[Ry] using BA
 have sl:∀ k:kK,jB K (y k-1) < 1/\jB K ((y k)^m-a)<=r^(k+1)/\jB K (y (k+1)-y k)<=r^(k+1):=by
   intro k
   induction k with
   | zero =>
     have h1:jB K (y 0-1) < 1:=by simp[y]
     have h2:jB K ((y 0)^m-a)<=r^1:=by
       have:(y 0)^m-a = -h:=by simp[y,a]
       simp[this,r]
     obtain⟨Bj,_,_⟩:=sC (y 0) 1 nf h1 h2;exact⟨h1,h2,Bj⟩
   | succ k ih =>
     obtain⟨h1,h2,_⟩:=ih;obtain⟨_,GN,RM⟩:=sC (y k) (k+1) (Nat.succ_le_succ (fs _)) h1 h2;have hsy:xB (y k)=y (k+1):=by simp[y,fO]
     rw[hsy] at GN RM;obtain⟨Ka,_,_⟩:=sC (y (k+1)) (k+2) (by omega) GN RM;have Rz:xB (y (k+1))=y (k+2):=by simp[y,fO]
     rw[Rz] at Ka;exact⟨GN,RM,Ka⟩
 have CK:∀ γ:(l5 K)ˣ,∃ N:kK,∀ k ≥ N,r^(k+1) < (γ:l5 K):=by
   intro γ;let JD:=aq K
   have E7:JD r≠0:=by simp[r,OE]
   have zi:JD (γ:l5 K)≠0:=by simp
   let kr:jP:=eO ((JD r).unzero E7)
   let kγ:jP:=eO ((JD (γ:l5 K)).unzero zi)
   have hkr:kr < 0:=by
     have:JD r < 1:=by simpa using (map_lt_map_iff JD).mpr yv
     rw[<-dQ E7] at this;exact fe.mp this
   refine⟨f9 (-kγ+1),fun k hk => ?_⟩;rw[<-(map_lt_map_iff JD),mU,<-dQ E7,<-dQ zi];change (eS kr)^(k+1) < eS kγ;rw[<-WithZero.exp_nsmul,fe];have hk1:(f9 (-kγ+1):jP)<=k:=by exact_mod_cast hk
   have Mr:-kγ+1<=(k:jP):=nA (iC _) hk1;have hkr1:kr <= -1:=by omega
   have wr:(0:jP)<=(k:jP)+1:=by omega
   change ((k+1:kK):jP)*kr < kγ;push_cast;nlinarith
 have xN:∀ i j:kK,i<=j -> ∀ γ:(l5 K)ˣ,(∀ k ≥ i,r^(k+1) < (γ:l5 K))->jB K (y j-y i) < (γ:l5 K):=by
   intro i j kc γ Ml
   induction j,kc using iX with
   | base=>simp
   | succ j kc ih =>
     have:y (j+1)-y i=(y (j+1)-y j)+(y j-y i):=by ring
     rw[this];exact mb (dw _ _ _) (max_lt (mb (sl j).2.2 (Ml j kc)) ih)
 have Im:CauchySeq y:=by
   rw[CauchySeq,cauchy_iff];refine⟨inferInstance,fun V hV => ?_⟩;rw[uniformity_eq_comap_nhds_zero K] at hV;rcases hV with ⟨U,hU,hUV⟩;have htb:gg (fun p:kK×kK=>y p.1-y p.2) fH (nhds 0):=by
     rw[(eB K).tendsto_right_iff];intro γ _;obtain⟨N,hN⟩:=CK γ;rw[d0];refine⟨(N,N),fun ⟨i,j⟩ ⟨hi,hj⟩ => ?_⟩;rcases le_total j i with tB | kc
     · exact xN j i tB γ (fun k hk=>hN k (nA hj hk))
     · have ht:=xN i j kc γ (fun k hk=>hN k (nA hi hk))
       change jB K (y i-y j) < (γ:l5 K);rwa[<-neg_sub (y j) (y i),cL]
   have o0:∀ᶠ p:kK×kK in fH,y p.1-y p.2∈U:=htb.eventually hU;rw[d0] at o0;obtain⟨⟨oy,tl⟩,hN⟩:=o0;refine⟨bR (fun k:kK=>y (k+max oy tl)),?_,?_⟩
   · rw[eE]
     refine d0.mpr ?_;exact⟨max oy tl,fun k hk=>⟨k-max oy tl,by simp[fJ hk]⟩⟩
   · rintro⟨ln,l9⟩ ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
     exact hUV (hN (j+max oy tl,i+max oy tl) ⟨by omega,by omega⟩)
 obtain⟨L,hL⟩:=cauchySeq_tendsto_of_complete Im;refine⟨L,?_⟩;have Fe:gg (fun k=>(y k)^m-a) fH (nhds (L^m-a)):=(hL.pow m).sub tendsto_const_nhds;have s7:gg (fun k=>(y k)^m-a) fH (nhds 0):=by rw[(eB K).tendsto_right_iff];intro γ _;obtain⟨N,hN⟩:=CK γ;rw[d0];exact⟨N,fun k hk=>mb (sl k).2.1 (hN k hk)⟩
 have mT:L^m-a=0:=tendsto_nhds_unique Fe s7;exact sub_eq_zero.mp mT
lemma qN (kf:2 < jY K) {h:K} (hh:jB K h < 1) :
  lJ (1+h):=by
 obtain⟨_,_,h2⟩:=mR K kf;obtain⟨y,hy⟩:=qF K kf (m:=2) (by norm_num) (by simpa using h2) hh;exact⟨y,by simpa[sq] using hy.symm⟩
lemma th (kf:2 < jY K) {h:K} (hh:jB K h < 1) :
  ∃ y:K,y^4=1+h:=by
 obtain⟨_,_,h2⟩:=mR K kf;have h4:((4:kK):K)≠0:=by
  have:((4:kK):K)=(2:K)*(2:K):=by norm_num
  rw[this];exact l7 h2 h2
 exact qF K kf (m:=4) (by norm_num) h4 hh
lemma lA (a : 𝒪[K]):a∈c8 𝒪[K]↔jB K (a:K) < 1:=by
 rw[jx,mem_nonunits_iff];constructor
 · intro hnu
   have ha2:jB K (a:K)<=1:=a.2;rcases Cl ha2 with oz | mT
   · exact oz
   · exfalso;apply hnu
     have wD:(a:K)≠0:=fun h0=>by simp[h0] at mT
     have oF:jB K (a:K)⁻¹ <= 1:=by rw[Mh,mT,pO]
     exact⟨⟨a,⟨(a:K)⁻¹,oF⟩,ac (n1 wD),ac (lZ wD)⟩,rfl⟩
 · rintro oz ⟨u,hu⟩
   have h1:jB K (((u*u⁻¹:(𝒪[K])ˣ) : 𝒪[K]):K)=1:=by rw[j1];exact kD _
   have h2:jB K (((u*u⁻¹:(𝒪[K])ˣ) : 𝒪[K]):K) < 1:=by have Ov:jB K (((u⁻¹:(𝒪[K])ˣ) : 𝒪[K]):K)<=1:=((u⁻¹:(𝒪[K])ˣ) : 𝒪[K]).2;change jB K (((u : 𝒪[K]):K)*(((u⁻¹:(𝒪[K])ˣ) : 𝒪[K]):K)) < 1;rw[jM,hu];exact mb (mul_le_of_le_one_right' Ov) oz
   exact ne_of_lt h2 h1
noncomputable def jJ {u:Kˣ} (hu:jU K u=0):(𝓀[K])ˣ where
 val:=ai 𝒪[K] ⟨(u:K),(jN K u).mpr (by omega)⟩
 inv:=ai 𝒪[K] ⟨((u⁻¹:Kˣ):K),(jN K u⁻¹).mpr (by simp[hu])⟩
 val_inv:=by
  rw[<-jM]
  have:(⟨(u:K),(jN K u).mpr (by omega)⟩ : 𝒪[K]) *
    ⟨((u⁻¹:Kˣ):K),(jN K u⁻¹).mpr (by simp[hu])⟩=1:=by
   ext;simp
  rw[this,kD]
 inv_val:=by
  rw[<-jM]
  have:(⟨((u⁻¹:Kˣ):K),(jN K u⁻¹).mpr (by simp[hu])⟩ : 𝒪[K]) *
    ⟨(u:K),(jN K u).mpr (by omega)⟩=1:=by
   ext;simp
  rw[this,kD]
lemma mg (kf:2 < jY K) {u:Kˣ} (hu:jU K u=0) :
   lJ u↔lJ (jJ K hu):=by
 constructor
 · rintro⟨y,rfl⟩
   have hy:jU K y=0:=by
    have:jU K (y*y)=jU K y+jU K y:=kT K y y
    omega
   refine⟨jJ K hy,?_⟩;ext;simp only[jJ,aN,<-jM];rfl
 · rintro⟨r,hr⟩
   obtain⟨a,ha⟩:=bh r.val;have te:(a:K)≠0:=by
    intro h0
    have:a=0:=ac h0
    subst this;simp at ha;exact r.ne_zero ha.symm
   have hva:jU K (ag (a:K) te)=0:=by
    have sN:0<=jU K (ag (a:K) te):=(jN K _).mp a.2;by_contra oN
    have oz:jB K (a:K) < 1:=(kZ K (ag (a:K) te)).mpr (by omega);have o0:a∈c8 𝒪[K]:=(lA K a).mpr oz;have uz:ai 𝒪[K] a=0:=(aX a).mpr o0;rw[ha] at uz;exact r.ne_zero uz
   have zt:ai 𝒪[K] (a*a)=ai 𝒪[K] ⟨(u:K),(jN K u).mpr (by omega)⟩:=by rw[jM,ha];exact (jI cG hr).symm
   have pG:(⟨(u:K),(jN K u).mpr (by omega)⟩ : 𝒪[K])-a*a ∈
     c8 𝒪[K]:=by
    rw[<-aX,sh,zt,lX]
   have oz:jB K ((u:K)-(a:K)*(a:K)) < 1:=(lA K _).mp pG;let h:K:=(u:K)*((a:K)*(a:K))⁻¹ - 1
   have Re:jB K h < 1:=by
    have mT:h=((u:K)-(a:K)*(a:K))*((a:K)*(a:K))⁻¹:=by have UO:(a:K)*(a:K)≠0:=l7 te te;simp only[h];field_simp
    have Rf:jB K (a:K)=1:=(kM K (ag (a:K) te)).mpr hva;rw[mT,jM,Mh,jM,Rf,jW,pO,jW];exact oz
   obtain⟨s,hs⟩:=qN K kf Re;have NN:s≠0:=by
    intro h0;have U5:1+h=0:=by rw[hs,h0,jV]
    have h1:1+h=(u:K)*((a:K)*(a:K))⁻¹:=by simp[h]
    rw[h1] at U5;exact l7 u.ne_zero (me (l7 te te)) U5
   refine⟨ag (a:K) te*ag s NN,?_⟩;ext;have UO:(a:K)*(a:K)≠0:=l7 te te;have h1:(s*s)*((a:K)*(a:K))=(u:K):=by rw[<-hs];dsimp only[h];rw[show (1:K)+((u:K)*((a:K)*(a:K))⁻¹ - 1)=(u:K)*((a:K)*(a:K))⁻¹ by ring,inv_mul_cancel_right₀ UO (u:K)]
   change (u:K)=((a:K)*s)*((a:K)*s);linear_combination -h1
lemma pw (kf:2 < jY K):(2 : 𝓀[K])≠0/\Odd (ay 𝓀[K]):=by
 let:ll 𝓀[K]:=ar 𝓀[K]
 obtain⟨hp,lj,h2K⟩:=mR K kf;have DF:((jY K:kK) : 𝒪[K])=0:=ac (by push_cast;exact cm K (jY K));have NZ:((jY K:kK) : 𝓀[K])=0:=by rw[<-map_natCast (ai 𝒪[K]),DF,m0]
 have AP:jY 𝓀[K]∣jY K:=(ringChar.spec 𝓀[K] _).mp NZ;have ph:jY 𝓀[K]=jY K:=by
  rcases hp.eq_one_or_self_of_dvd _ AP with h1 | hs
  · exfalso
    have:=ie 𝓀[K] (jY 𝓀[K])
    exact this h1
  · exact hs
 have h2:(2 : 𝓀[K])≠0:=by
  intro h0;have O6:jY 𝓀[K]∣2:=(ringChar.spec 𝓀[K] 2).mp h0
  have:=eo (by norm_num) O6
  omega
 have _:CharP 𝓀[K] (jY 𝓀[K]):=ringChar.charP 𝓀[K];obtain⟨n,_,kp⟩:=gI 𝓀[K] (jY 𝓀[K]);rw[bj,kp,ph];exact⟨h2,lj.pow⟩
noncomputable def kd (x:(𝓀[K])ˣ):Bool:=let:Decidable (lJ x):=Classical.propDecidable _
 !decide (lJ x)
lemma mQ (kf:2 < jY K) (x y:(𝓀[K])ˣ):kd K (x*y)=bne (kd K x) (kd K y):=by
 classical
 let _:ll 𝓀[K]:=ar _
 let _:ll (𝓀[K])ˣ:=ar _
 obtain⟨g,hg⟩:=eC (α:=(𝓀[K])ˣ);obtain⟨a,rfl⟩:=cz.mp (hg x);obtain⟨b,rfl⟩:=cz.mp (hg y);obtain⟨h2,lj⟩:=pw K kf;have B7:Even (bl (𝓀[K])ˣ):=by
   let _:ll 𝓀[K]:=ar _
   have w6:bl (𝓀[K])ˣ=bl 𝓀[K]-1:=by convert ft (α := 𝓀[K])
   rw[w6];rw[bj] at lj;rcases lj with ⟨k,hk⟩
   have:1 < bl 𝓀[K]:=er
   exact⟨k,by omega⟩
 have BP:MF g=bl (𝓀[K])ˣ:=(qh hg).trans bj;have Hu:∀ n:jP,lJ (g^n)↔Even n:=by
   intro n;constructor
   · rintro⟨w,hw⟩
     obtain⟨c,rfl⟩:=cz.mp (hg w);rw[<-nl,rl] at hw;rw[BP] at hw;rcases B7 with ⟨m,hm⟩;have AP:(↑(bl (𝓀[K])ˣ):jP)∣((c+c)-n):=hw.dvd;rw[hm] at AP;rcases AP with ⟨t,ht⟩;refine⟨c-m*t,?_⟩;push_cast at ht;linarith
   · rintro⟨c,rfl⟩
     exact⟨g^c,by rw[<-nl]⟩
 have w4:∀ n:jP,kd K (g^n) = !decide (Even n):=by intro n;simp only[kd,Hu]
 rw[<-nl,w4,w4,w4];by_cases ha:Even a<;>by_cases hb:Even b
 · have:Even (a+b):=ha.add hb;simp[ha,hb,this]
 · have:¬Even (a+b):=fun h=>hb (by obtain⟨r,hr⟩:=ha;obtain⟨s,hs⟩:=h;exact⟨s-r,by omega⟩)
   simp[ha,hb,this]
 · have:¬Even (a+b):=fun h=>ha (by obtain⟨r,hr⟩:=hb;obtain⟨s,hs⟩:=h;exact⟨s-r,by omega⟩)
   simp[ha,hb,this]
 · have:Even (a+b):=by
     rw[Int.not_even_iff_odd] at ha hb;exact ha.add_odd hb
   simp[ha,hb,this]
lemma uK (kf:2 < jY K):∃ r:(𝓀[K])ˣ,kd K r=true:=by
 classical
 let _:ll 𝓀[K]:=ar _
 let _:ll (𝓀[K])ˣ:=ar _
 obtain⟨g,hg⟩:=eC (α:=(𝓀[K])ˣ);refine⟨g,?_⟩;simp only[kd,it,En];rintro⟨w,hw⟩;obtain⟨c,rfl⟩:=cz.mp (hg w);have h1:g^(1:jP)=g^(2*c):=by simpa[two_mul,nl] using hw
 rw[rl] at h1;rw[qh hg,bj] at h1;obtain⟨_,lj⟩:=pw K kf;let _:ll 𝓀[K]:=ar _
 rw[bj] at lj;have hce:(2:jP)∣(bl (𝓀[K])ˣ:jP):=by
  have w6:bl (𝓀[K])ˣ=bl 𝓀[K]-1:=by convert ft (α := 𝓀[K])
  rw[w6];rcases lj with ⟨k,hk⟩
  have:1 < bl 𝓀[K]:=er
  exact⟨(k:jP),by omega⟩
 have:(2:jP)∣(2*c-1):=P7 hce h1.dvd
 omega
lemma n6 (kf:2 < jY K):∃(Z:Kˣ) (IQ:jU K Z=0),kd K (jJ K IQ)=true /\ ¬lJ Z:=by
 obtain⟨r,hr⟩:=uK K kf;obtain⟨a,ha⟩:=bh r.val;have te:(a:K)≠0:=by intro h0;apply r.ne_zero;rw[<-ha,show a=0 from ac h0,m0]
 let Z:Kˣ:=ag (a:K) te
 have hv:jU K Z=0:=by
  have sN:0<=jU K Z:=(jN K Z).mp a.2;by_contra oN
  have o0:a∈c8 𝒪[K]:=(lA K a).mpr ((kZ K Z).mpr (by omega));exact r.ne_zero (ha ▸ (aX a).mpr o0)
 have JZ:jJ K hv=r:=by ext;exact ha
 have I4:¬lJ Z:=by rw[mg K kf hv,JZ];simp only[kd,it,En] at hr;exact hr
 exact⟨Z,hv,by rw[JZ,hr],I4⟩
noncomputable def mz (o:Kˣ) (jK:jU K o=1) (a b:Kˣ):Bool :=
 let va:=jU K a
 let vb:=jU K b
 have Bi:jU K (a*o ^ (-va))=0:=by simp[va,jK]
 have CF:jU K (b*o ^ (-vb))=0:=by simp[vb,jK]
 let s1:Bool:=decide (Odd va) && decide (Odd vb) && kd K (-1)
 let s2:Bool:=decide (Odd vb) && kd K (jJ K Bi)
 let s3:Bool:=decide (Odd va) && kd K (jJ K CF)
 bne (bne s1 s2) s3
lemma GA (a b:jP):decide (Odd (a+b))=bne (decide (Odd a)) (decide (Odd b)):=by
 by_cases ha:Odd a<;>by_cases hb:Odd b
 · simp[ha,hb,aK.mpr (ha.add_odd hb)]
 · simp[ha,hb,ha.add_even (aK.mp hb)]
 · simp[ha,hb,(aK.mp ha).add_odd hb]
 · simp[ha,hb,aK.mpr ((aK.mp ha).add (aK.mp hb))]
lemma qc (o:Kˣ) (jK:jU K o=1) (a b:Kˣ):mz K o jK a b=mz K o jK b a:=by
 simp only[mz]
 cases decide (Odd (jU K a))<;>cases decide (Odd (jU K b)) <;>
  cases kd K (-1) <;>
  cases kd K (jJ K (u:=a*o ^ (-jU K a)) (by simp[jK])) <;>
  cases kd K (jJ K (u:=b*o ^ (-jU K b)) (by simp[jK]))<;>rfl
lemma nS (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1) (sP sO b:Kˣ):mz K o jK (sP*sO) b=bne (mz K o jK sP b) (mz K o jK sO b):=by
 have vB:jU K (sP*o ^ (-jU K sP))=0:=by simp[jK]
 have Rm:jU K (sO*o ^ (-jU K sO))=0:=by simp[jK]
 have Nq:jU K (sP*sO*o ^ (-jU K (sP*sO)))=0:=by simp[jK]
 have E6:jJ K Nq=jJ K vB*jJ K Rm:=by
  have mT:sP*sO*o ^ (-jU K (sP*sO))=(sP*o ^ (-jU K sP))*(sO*o ^ (-jU K sO)):=by rw[kT K,neg_add,nl];simp[jC,nK]
  ext;simp only[jJ,aN,<-jM];congr 1;ext;simpa using jI cG mT
 have NR:kd K (jJ K Nq)=bne (kd K (jJ K vB)) (kd K (jJ K Rm)):=by rw[E6,mQ K kf]
 dsimp only[mz];rw[NR];simp only[kT K,GA]
 generalize decide (Odd (jU K sP))=x1
 generalize decide (Odd (jU K sO))=x2
 generalize decide (Odd (jU K b))=y1
 generalize kd K (-1)=m1
 generalize kd K (jJ K vB)=r1
 generalize kd K (jJ K Rm)=r2
 generalize kd K (jJ K (u:=b*o ^ (-jU K b)) _)=rb;cases x1<;>cases x2<;>cases y1<;>cases m1<;>cases r1<;>cases r2<;>cases rb<;>rfl
lemma mr (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1) (a wa v9:Kˣ):mz K o jK a (wa*v9)=bne (mz K o jK a wa) (mz K o jK a v9):=by rw[qc,nS K kf,qc K o jK wa a,qc K o jK v9 a]
lemma pB (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1) (a b:Kˣ):mz K o jK (a^2) b=false:=by rw[sq,nS K kf,mV]
lemma nR (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1) (a b:Kˣ):mz K o jK a (b^2)=false:=by rw[sq,mr K kf,mV]
lemma rC (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1) (a b:Kˣ) (hb:lJ (b:K)):mz K o jK a b=false:=by
 rcases hb with ⟨s,hs⟩;have Eg:s≠0:=by intro h0;simp[h0] at hs
 have:b=(ag s Eg)^2:=by ext;simp[sq,hs]
 rw[this,nR K kf]
lemma pA (o:Kˣ) (jK:jU K o=1) {u:Kˣ} (hu:jU K u=0) :
  mz K o jK u o=kd K (jJ K hu):=by
 have Dr:jU K (u*o ^ (-jU K u))=0:=by simp[jK]
 have mT:jJ K Dr=jJ K hu:=by ext;simp[jJ,hu]
 have h1:kd K (jJ K (u:=o*o ^ (-jU K o)) (by simp[jK]))=false:=by
  have:jJ K (u:=o*o ^ (-jU K o)) (by simp[jK])=1:=by ext;change ai 𝒪[K] _ = 1;rw[<-kD (ai 𝒪[K])];congr 1;ext;simp[jK]
  rw[this];simp[kd]
 dsimp only[mz];rw[mT,h1];simp[hu,jK]
lemma xZ (o:Kˣ) (jK:jU K o=1):mz K o jK o o=kd K (-1):=by
 have h1:kd K (jJ K (u:=o*o ^ (-jU K o)) (by simp[jK]))=false:=by
  have:jJ K (u:=o*o ^ (-jU K o)) (by simp[jK])=1:=by ext;change ai 𝒪[K] _ = 1;rw[<-kD (ai 𝒪[K])];congr 1;ext;simp[jK]
  rw[this];simp[kd]
 dsimp only[mz];rw[h1];simp[jK]
lemma rW (o:Kˣ) (jK:jU K o=1) {u w:Kˣ}
  (hu:jU K u=0) (hw:jU K w=0) :
  mz K o jK u w=false:=by
 simp[mz,hu,hw]
lemma ms (F:Type*) [nQ F][ll F] (lj:Odd (bl F)):∃ x:Fˣ,¬lJ x /\ ∃ hx:(1-(x:F))≠0,¬lJ (ag (1-(x:F)) hx):=by
 classical
 by_contra n9
 push Not at n9;let S:ld F:=an.filter (fun a:F=>a≠0/\lJ a)
 let N:ld F:=an.filter (fun a:F=>¬lJ a)
 have Fr:i7 (fun a:F=>1-a) N ⊆ S.erase 1:=by intro b hb;rcases dr.mp hb with ⟨a,ha,rfl⟩;have Ts:¬lJ a:=(aw.mp ha).2;have wD:a≠0:=fun h0=>Ts (h0 ▸ io);have GS:a≠1:=fun h1=>Ts (h1 ▸ iB);have I4:¬lJ (ag a wD):=fun ⟨u,hu⟩=>Ts ⟨(u:F),by simpa using jI cG hu⟩;have MB:1-a≠0:=sub_ne_zero.mpr GS.symm;have uW:=n9 (ag a wD) I4 MB;refine bv.mpr ⟨by simpa using wD,aw.mpr ⟨ae _,MB,?_⟩⟩;rcases uW with ⟨w,hw⟩;exact⟨(w:F),by simpa using jI cG hw⟩
 have wx:Set.InjOn (fun a:F=>1-a) N:=fun a _ b _ h=>by linear_combination -h
 have U2:(1:F)∈S:=aw.mpr ⟨ae _,p4,iB⟩;have zA:N.card<=S.card-1:=by
  calc N.card=(i7 (fun a:F=>1-a) N).card:=(Finset.card_image_of_injOn wx).symm
    _ <= (S.erase 1).card:=fp Fr
    _ = S.card-1:=eR U2
 have I3:S.card+N.card=bl F-1:=by
  have FU:Disjoint S N:=gC.mpr fun _ _ h1 h2=>h2 h1.2;have J2:S ∪ N=an.erase 0:=by
   ext a;simp only[S,N,ia,aw,ae,yH,bv,MG];by_cases ha:a=0
   · subst ha;simp[io]
   · by_cases hs:lJ a<;>simp[ha,hs]
  rw[<-Finset.card_union_of_disjoint FU,J2,eR (ae 0),ek]
 have Mb:(2:F)≠0:=by
  intro h2;have Lp:jY F=2:=by have hd:=(ringChar.spec F 2).mp h2;have zw:=ie F (jY F);exact ((Nat.prime_two.dvd_iff_eq zw).mp hd).symm
  have _:CharP F 2:=Lp ▸ ringChar.charP F;obtain⟨n,hn,hc⟩:=gI F 2;rw[hc] at lj;have h2e:Even (2:kK):=⟨1,rfl⟩;exact Nat.not_even_iff_odd.mpr lj (h2e.pow_of_ne_zero (PNat.ne_zero n))
 have h2S:2*S.card<=(an.erase (0:F)).card:=by
  have KZ:∀ b∈S,2<=(an.filter (fun s:F=>s*s=b)).card:=by
   intro b hb;obtain⟨Mz,⟨s,rfl⟩⟩:=(aw.mp hb).2;have Eg:s≠0:=fun h0=>Mz (by simp[h0])
   have oN:s ≠ -s:=fun h=>Mb (by
     have:(2:F)*s=0:=by linear_combination h
     exact (mul_eq_zero.mp this).resolve_right Eg)
   have pT:({s,-s}:ld F) ⊆ an.filter (fun t:F=>t*t=s*s):=by intro t ht;simp only[db,fk] at ht;rcases ht with rfl | rfl<;>simp
   calc 2=({s,-s}:ld F).card:=(e7 oN).symm
     _ <= _ := fp pT
  calc 2*S.card = ∑ _b∈S,2:=by simp[kq]
    _ <= ∑ b∈S,(an.filter (fun s:F=>s*s=b)).card:=Finset.sum_le_sum KZ
    _ = (S.biUnion (fun b=>an.filter (fun s:F=>s*s=b))).card:=by rw[Finset.card_biUnion];intro wa _ v9 _ oN;exact gC.mpr fun s _ h1 h2=>oN (h1.symm.trans h2)
    _ <= (an.erase (0:F)).card:=by refine fp fun s hs => ?_;rcases Finset.mem_biUnion.mp hs with ⟨b,hb,hsb⟩;have Mz:=(aw.mp hb).2.1;have NF:s*s=b:=(aw.mp hsb).2;exact bv.mpr ⟨fun h0=>Mz (by simp[<-NF,h0]),ae _⟩
 rw[eR (ae 0),ek] at h2S;have US:1<=S.card:=Finset.card_pos.mpr ⟨1,U2⟩;omega
lemma qY (F:Type*) [nQ F][ll F] (lj:Odd (bl F)) (f:Fˣ->Bool) (GP:f 1=false) (SD:∀ x z:Fˣ,f (x*z^4)=f x) (ON:∀(x:Fˣ) (hx:(1-(x:F))≠0),f (x*ag (1-(x:F)) hx)=bne (f x) (f (ag (1-(x:F)) hx))):∀ y:Fˣ,f (y^2)=false:=by
 classical
 obtain⟨g,hg⟩:=eC (α:=Fˣ);have BP:MF g=bl F-1:=by exact ((qh hg).trans bj).trans (ft (α:=F))
 suffices FJ:f (g^2)=false by
  intro y;obtain⟨k,rfl⟩:=cz.mp (hg y);have h4:∀ n:jP,f (g^(n+4))=f (g^n):=by
    intro n
    have:g^(n+4)=g^n*g^(4:kK):=by rw[nl];rfl
    rw[this,SD]
  have Sd:∀ n:jP,f (g^n)=f (g^(n % 4)):=by
    intro n;have Id:n=n % 4+4*(n/4):=(Int.emod_add_mul_ediv n 4).symm
    conv_lhs=>rw[Id]
    have:∀ q:jP,f (g^(n % 4+4*q))=f (g^(n % 4)):=by
      intro q
      induction q using Int.induction_on with
      | zero=>simp
      | succ q ih =>
        have:n % 4+4*(q+1)=(n % 4+4*q)+4:=by ring
        rw[this,h4,ih]
      | pred q ih =>
        have hq:n % 4+4*(-(q:jP)-1)+4=n % 4+4*(-(q:jP)):=by ring
        rw[<-ih,<-h4 (n % 4+4*(-(q:jP)-1)),hq]
    exact this (n/4)
  have:(g^k)^2=g^(2*k):=by rw[sq,<-nl,<-two_mul]
  rw[this,Sd (2*k)];have Kt:(2*k) % 4=0\/(2*k) % 4=2:=by omega
  rcases Kt with h0 | h2
  · rw[h0,zR,GP]
  · rw[h2];exact FJ
 let M:kK:=bl F-1
 have IA:2∣M:=by rcases lj with ⟨k,hk⟩;have:=er (α:=F);exact⟨k,by omega⟩
 by_cases hM4:4∣M
 ·
  have h4:∀ n:jP,f (g^n)=f (g^(n % 4)):=by
    intro n
    have:g^n=g^(n % 4)*(g^(n/4))^4:=by rw[<-GD (g^(n/4)) 4,<-Ck,<-nl];congr 1;push_cast;omega
    rw[this,SD]
  have FT:∀ u:Fˣ,∃! r:jF 4,∃ k:jP,u=g^k/\k % 4=(r.val:jP):=by
    intro u;obtain⟨k,rfl⟩:=cz.mp (hg u);have KS:0<=k % 4:=gj k (by norm_num);have hk4:k % 4 < 4:=ip k (by norm_num);have Rq:((k % 4).toNat:jP)=k % 4:=dt KS;have Si:(k % 4).toNat < 4:=by omega
    refine⟨⟨(k % 4).toNat,Si⟩,⟨k,rfl,Rq.symm⟩,?_⟩;rintro⟨s,hs⟩ ⟨k',Ss,hs'⟩;ext;rw[rl] at Ss;rw[BP] at Ss;have h4M:(4:jP)∣(M:jP):=by exact_mod_cast hM4
    have hd4:(4:jP)∣(k' - k):=P7 h4M Ss.dvd;rcases hd4 with ⟨q,hq⟩;have hs'':k' % 4=(s:jP):=hs';change s=(k % 4).toNat;omega
  let rE:Fˣ->jF 4:=fun u=>(FT u).choose
  have uZ:∀ u:Fˣ,∃ k:jP,u=g^k/\k % 4=((rE u).val:jP):=fun u=>(FT u).choose_spec.1;have AJ:∀ k:jP,(k % 4).toNat < 4:=fun k=>by have h0:0<=k % 4:=gj k (by norm_num);have h1:k % 4 < 4:=ip k (by norm_num);omega
  have u0:∀ k:jP,rE (g^k)=⟨(k % 4).toNat,AJ k⟩:=by
    intro k;have h0:0<=k % 4:=gj k (by norm_num)
    exact ((FT (g^k)).choose_spec.2 ⟨(k % 4).toNat,AJ k⟩
      ⟨k,rfl,(dt h0).symm⟩).symm
  have rZ:∀ u w:Fˣ,rE (u*w)=rE u+rE w:=by intro u w;obtain⟨ku,rfl,hku⟩:=uZ u;obtain⟨kw,rfl,hkw⟩:=uZ w;rw[<-nl,u0];ext;simp only[Fin.val_add];omega
  have yd:∀ u:Fˣ,rE u⁻¹ = -rE u:=by
    intro u
    have:=rZ u u⁻¹
    have h1:rE 1=0:=by simpa using u0 0
    rw[j1,h1] at this;exact Bp this.symm
  have BX:∀ u:Fˣ,f u=f (g^(rE u).val):=by intro u;obtain⟨k,rfl,hk⟩:=uZ u;rw[h4 k,hk,GD]
  have C2:∀ u:Fˣ,¬lJ u↔rE u=1\/rE u=3:=by
    intro u;obtain⟨k,rfl,hk⟩:=uZ u;have uW:lJ (g^k)↔Even k:=by
      constructor
      · rintro⟨w,hw⟩
        obtain⟨c,rfl⟩:=cz.mp (hg w);rw[<-nl,rl] at hw;rw[BP] at hw;have h2M:(2:jP)∣(M:jP):=by exact_mod_cast IA
        have:(2:jP)∣((c+c)-k):=P7 h2M hw.dvd
        rcases this with ⟨t,ht⟩;exact⟨c-t,by omega⟩
      · rintro⟨c,rfl⟩;exact⟨g^c,by rw[<-nl]⟩
    rw[uW];rcases h:rE (g^k) with ⟨rv,hrv⟩;rw[h] at hk
    have:rv=0\/rv=1\/rv=2\/rv=3:=by omega
    rcases this with rfl | rfl | rfl | rfl
    · constructor
      · intro oN;exfalso;exact oN (fT.mpr (by dsimp at hk;omega))
      · rintro (h0 | h0)<;>(have hv:=jI jm h0;simp at hv)
    · exact⟨fun _ => cq rfl,fun _ oN=>by have:=fT.mp oN;dsimp at hk;omega⟩
    · constructor
      · intro oN;exfalso;exact oN (fT.mpr (by dsimp at hk;omega))
      · rintro (h0 | h0)<;>(have hv:=jI jm h0;simp at hv)
    · exact⟨fun _ => cI rfl,fun _ oN=>by have:=fT.mp oN;dsimp at hk;omega⟩
  have ta:∀(u:Fˣ) (hu:(1-(u:F))≠0),f (g^((rE u+rE (ag (1-(u:F)) hu)).val))=bne (f (g^(rE u).val)) (f (g^(rE (ag (1-(u:F)) hu)).val)):=by
    intro u hu
    have:=ON u hu
    rw[BX,BX u,BX (ag _ hu),rZ] at this;exact this
  have Fo:rE (-1)=0\/rE (-1)=2:=by
    have:(-1:Fˣ)=g^((M/2:kK):jP):=by
      have uW:(g^(M/2))^2=1:=by rw[<-o3,show M/2*2=M by omega,show M=MF g from BP.symm,pow_orderOf_eq_one]
      have oN:g^(M/2)≠1:=by
        intro h1;have hd:=orderOf_dvd_of_pow_eq_one h1;rw[BP] at hd;have wr:0 < M:=by have:=er (α:=F);omega
        have:=eo (by omega) hd;omega
      have:((g^(M/2):Fˣ):F)^2=1:=by rw[<-bT,uW,bF]
      rcases sq_eq_one_iff.mp this with h | h
      · exact lV (aP h) oN
      · exact (aP h).symm
    rw[this,u0]
    have:((M/2:kK):jP) % 4=0\/((M/2:kK):jP) % 4=2:=by omega
    rcases this with h | h
    · left;ext;change (((M/2:kK):jP) % 4).toNat=0;omega
    · right;ext;change (((M/2:kK):jP) % 4).toNat=2;omega
  have rL:∀(u:Fˣ) (hu:(1-(u:F))≠0),∃ Dr:(1-((u⁻¹:Fˣ):F))≠0,ag (1-((u⁻¹:Fˣ):F)) Dr=(-1)*u⁻¹*ag (1-(u:F)) hu:=by
    intro u hu;have mT:1-((u⁻¹:Fˣ):F) = -(u:F)⁻¹*(1-(u:F)):=by have yV:(u:F)≠0:=u.ne_zero;rw[al];field_simp;ring
    have Dr:1-((u⁻¹:Fˣ):F)≠0:=by rw[mT];exact l7 (neg_ne_zero.mpr (me u.ne_zero)) hu
    exact⟨Dr,aP (by change 1-((u⁻¹:Fˣ):F) = _;rw[mT];simp[al])⟩
  obtain⟨x,Q7,Hg,PW⟩:=ms F lj;have SU:=(C2 x).mp Q7;have Lx:=(C2 _).mp PW;by_cases Av:rE x=rE (ag (1-(x:F)) Hg)
  · have hs:=ta x Hg
    rw[<-Av,mV] at hs;rcases SU with h1 | h3
    · rw[h1] at hs;exact hs
    · rw[h3] at hs;exact hs
  ·
    have OQ:f (g^1)=f (g^3):=by
      have hs:=ta x Hg;have UC:f (g^0)=false:=by simpa using GP
      rcases SU with h1 | h3<;>rcases Lx with Jw | UZ
      · exact lV (h1.trans Jw.symm) Av
      · rw[h1,UZ] at hs;change f (g^0)=bne (f (g^1)) (f (g^3)) at hs
        rw[UC] at hs;exact (bne_eq_false_iff_eq.mp hs.symm)
      · rw[h3,Jw] at hs;change f (g^0)=bne (f (g^3)) (f (g^1)) at hs
        rw[UC] at hs;exact (bne_eq_false_iff_eq.mp hs.symm).symm
      · exact lV (h3.trans UZ.symm) Av
    rcases Fo with hn0 | hn2
    ·
      obtain⟨u,vB,w6,Ti⟩:∃(u:Fˣ) (hu:(1-(u:F))≠0),rE u=1/\rE (ag (1-(u:F)) hu)=3:=by
        rcases SU with h1 | h3
        · exact⟨x,Hg,h1,Lx.resolve_left (fun h=>Av (h1.trans h.symm))⟩
        · let y:=ag (1-(x:F)) Hg
          have ys:(1-(y:F))≠0:=by simp[y]
          have hyx:ag (1-(y:F)) ys=x:=by ext;simp[y]
          exact⟨y,ys,Lx.resolve_right (fun h=>Av (h3.trans h.symm)),by rw[hyx];exact h3⟩
      obtain⟨Dr,SJ⟩:=rL u vB;have hs:=ta u⁻¹ Dr;have Pa:rE u⁻¹=3:=by rw[yd,w6];rfl
      have Pf:rE (ag (1-((u⁻¹:Fˣ):F)) Dr)=2:=by rw[SJ,rZ,rZ,hn0,Pa,Ti];rfl
      rw[Pa,Pf] at hs;change f (g^1)=bne (f (g^3)) (f (g^2)) at hs;rw[OQ] at hs
      revert hs;generalize f (g^3)=b3;generalize f (g^2)=b2;cases b3<;>cases b2<;>simp
    ·
      by_cases OU:∃(u:Fˣ) (hu:(1-(u:F))≠0),rE u=1/\(rE (ag (1-(u:F)) hu)=1\/rE (ag (1-(u:F)) hu)=2)
      · obtain⟨u,hu,w6,h1 | h2⟩:=OU
        · have hs:=ta u hu;rw[w6,h1,mV] at hs;exact hs
        · have hs:=ta u hu;rw[w6,h2] at hs
          change f (g^3)=bne (f (g^1)) (f (g^2)) at hs;rw[OQ] at hs
          revert hs;generalize f (g^3)=b3;generalize f (g^2)=b2;cases b3<;>cases b2<;>simp
      ·
        exfalso;let C1:ld Fˣ:=an.filter (fun u=>rE u=1)
        let P6:ld Fˣ:=an.filter (fun u=>rE u=0/\u≠1)
        have pp:∀ u∈C1,(1-(u:F))≠0:=by
          intro u hu h0
          have:u=1:=aP (sub_eq_zero.mp h0).symm
          have w6:rE u=1:=(aw.mp hu).2;rw[this,show rE 1=0 by simpa using u0 0] at w6;exact lV w6 nofun
        let Φ:Fˣ->Fˣ:=fun u =>
          if h:u∈C1 then
            let w:=ag (1-(u:F)) (pp u h)
            if rE w=0 then w
            else ag (1-((u⁻¹:Fˣ):F)) (rL u (pp u h)).1
          else 1
        have xJ:∀ u (h:u∈C1),
            let w:=ag (1-(u:F)) (pp u h)
            rE w=0\/rE w=3:=by
          intro u h;have w6:rE u=1:=(aw.mp h).2;have t0:¬(rE (ag (1-(u:F)) (pp u h))=1\/rE (ag (1-(u:F)) (pp u h))=2):=fun R4=>OU ⟨u,pp u h,w6,R4⟩;rcases hc:rE (ag (1-(u:F)) (pp u h)) with ⟨rv,hrv⟩
          have:rv=0\/rv=1\/rv=2\/rv=3:=by omega
          rcases this with rfl | rfl | rfl | rfl
          · exact cq hc
          · exfalso;exact t0 (cq hc)
          · exfalso;exact t0 (cI hc)
          · exact cI hc
        have tr:∀ u∈C1,Φ u∈P6:=by
          intro u hu;have w6:rE u=1:=(aw.mp hu).2;rcases xJ u hu with h0 | h3
          · have Bw:Φ u=ag (1-(u:F)) (pp u hu):=by simp[Φ,hu,h0]
            rw[Bw];refine aw.mpr ⟨ae _,h0,fun h1 => ?_⟩
            have:(1-(u:F))=1:=jI cG h1
            exact u.ne_zero (by linear_combination -this)
          · have DH:rE (ag (1-(u:F)) (pp u hu))≠0:=by rw[h3];exact nofun
            have Bw:Φ u=ag (1-((u⁻¹:Fˣ):F)) (rL u (pp u hu)).1:=by simp[Φ,hu,DH]
            rw[Bw];have hc:rE (ag (1-((u⁻¹:Fˣ):F)) (rL u (pp u hu)).1)=0:=by rw[(rL u (pp u hu)).2,rZ,rZ,hn2,yd,w6,h3];rfl
            refine aw.mpr ⟨ae _,hc,fun h1 => ?_⟩
            have:(1-((u⁻¹:Fˣ):F))=1:=jI cG h1
            exact (u⁻¹).ne_zero (by linear_combination -this)
        have Hc:Set.InjOn Φ C1:=by
          intro ln qC l9 sB mT
          have ps:∀ u (hu:u∈C1),
              let z:=Φ u
              have hz:(1-(z:F))≠0:=by
               intro h0;exact (aw.mp (tr u hu)).2.2
                (aP (sub_eq_zero.mp h0).symm)
              (rE (ag (1-(u:F)) (pp u hu))=0->ag (1-(z:F)) hz=u/\rE (ag (1-(z:F)) hz)=1) /\
              (rE (ag (1-(u:F)) (pp u hu))=3->ag (1-(z:F)) hz=u⁻¹ /\ rE (ag (1-(z:F)) hz)=3):=by
            intro u hu;have w6:rE u=1:=(aw.mp hu).2;have hz:(1-((Φ u:Fˣ):F))≠0:=fun h0=>(aw.mp (tr u hu)).2.2 (aP (sub_eq_zero.mp h0).symm);constructor
            · intro h0
              have Bw:Φ u=ag (1-(u:F)) (pp u hu):=by simp[Φ,hu,h0]
              have he:ag (1-((Φ u:Fˣ):F)) hz=u:=by ext;simp[Bw]
              exact⟨he,he.symm ▸ w6⟩
            · intro h3
              have DH:rE (ag (1-(u:F)) (pp u hu))≠0:=by rw[h3];exact nofun
              have Bw:Φ u=ag (1-((u⁻¹:Fˣ):F)) (rL u (pp u hu)).1:=by simp[Φ,hu,DH]
              have he:ag (1-((Φ u:Fˣ):F)) hz=u⁻¹:=by ext;simp[Bw]
              exact⟨he,by rw[he,yd,w6];rfl⟩
          rcases xJ ln qC with U4 | U3<;>rcases xJ l9 sB with QD | U0
          · have e1:=((ps ln qC).1 U4).1
            have e2:=((ps l9 sB).1 QD).1
            exact aP (by
              have:(1-((Φ ln:Fˣ):F))=(1-((Φ l9:Fˣ):F)):=by rw[mT]
              have v1:1-((Φ ln:Fˣ):F)=ln:=jI cG e1;have v2:1-((Φ l9:Fˣ):F)=l9:=jI cG e2;rw[<-v1,<-v2,this])
          · exfalso
            have c1:=((ps ln qC).1 U4).2;have c2:=((ps l9 sB).2 U0).2
            have:ag (1-((Φ ln:Fˣ):F)) (by
               intro h0;exact (aw.mp (tr ln qC)).2.2
                (aP (sub_eq_zero.mp h0).symm)) =
              ag (1-((Φ l9:Fˣ):F)) (by
               intro h0;exact (aw.mp (tr l9 sB)).2.2
                (aP (sub_eq_zero.mp h0).symm)):=by ext;simp[mT]
            rw[this,c2] at c1;exact lV c1 nofun
          · exfalso
            have c1:=((ps ln qC).2 U3).2;have c2:=((ps l9 sB).1 QD).2
            have:ag (1-((Φ ln:Fˣ):F)) (by
               intro h0;exact (aw.mp (tr ln qC)).2.2
                (aP (sub_eq_zero.mp h0).symm)) =
              ag (1-((Φ l9:Fˣ):F)) (by
               intro h0;exact (aw.mp (tr l9 sB)).2.2
                (aP (sub_eq_zero.mp h0).symm)):=by ext;simp[mT]
            rw[this,c2] at c1;exact lV c1 nofun
          · have e1:=((ps ln qC).2 U3).1
            have e2:=((ps l9 sB).2 U0).1
            have xt:ln⁻¹=l9⁻¹:=aP (by
              have v1:1-((Φ ln:Fˣ):F)=((ln⁻¹:Fˣ):F):=jI cG e1;have v2:1-((Φ l9:Fˣ):F)=((l9⁻¹:Fˣ):F):=jI cG e2;rw[<-v1,<-v2,mT])
            exact inv_injective xt
        have sN:C1.card<=P6.card:=f2 Φ tr Hc;let C0:ld Fˣ:=an.filter (fun u=>rE u=0)
        have TZ:P6.card+1=C0.card:=by
          have h1:(1:Fˣ)∈C0:=aw.mpr ⟨ae _,by simpa using u0 0⟩
          have:P6=C0.erase 1:=by ext u;simp[P6,C0,yM]
          rw[this,Finset.card_erase_add_one h1]
        have TY:C0.card<=C1.card:=by
          refine f2 (fun u=>u*g) (fun u hu => ?_) (fun a _ b _ h=>o7 h);have w6:rE u=0:=(aw.mp hu).2;have hcg:rE g=1:=by simpa using u0 1
          exact aw.mpr ⟨ae _,by rw[rZ,w6,hcg];rfl⟩
        omega
 ·
  have ID:Odd (M/2):=by rw[Nat.odd_iff];omega
  rcases ID with ⟨t,ht⟩;have hM:M=4*t+2:=by omega
  have:g^2=1*(g^(t+1))^4:=by
    rw[jT,<-o3,show (t+1)*4=M+2 by omega,se,
      show M=MF g from BP.symm,pow_orderOf_eq_one,jT]
  rw[this,SD,GP]
theorem rQ (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1) (c:Kˣ->Kˣ->Bool) (vv:∀ x,c 1 x=false) (vY:∀ x,c x 1=false) (tF:∀ x y z,bne (c x y) (c (x*y) z)=bne (c y z) (c x (y*z))) (yf:∀ x y,c x y=c y⁻¹ x) (B5:∀ x y,c x y=c x (-x*y)) (Il : ∀(x:Kˣ) (hx:(1-(x:K))≠0) (y:Kˣ),c x y=c x (ag (1-(x:K)) hx*y)) (nT:∀ a b,c (a^2) b=bne (c a b) (c b a)) (qr:∀ a b d,c (a^2) (b*d)=bne (c (a^2) b) (c (a^2) d)):(∀ a b,c a b=false)\/(∀ a b,c a b=mz K o jK a b):=by
 have Lw:∀ x b,c (x^4) b=false:=by
   intro x b;have h1:c (x^4) b=bne (c (x^2) b) (c b (x^2)):=by
     have:x^4=(x^2)^2:=by group
     rw[this,nT]
   rw[h1,yf b (x^2)];have oF:(x^2)⁻¹=(x⁻¹)^2:=by group
   rw[oF];have hc:=tF (x^2) ((x⁻¹)^2) b;have nu:x^2*(x⁻¹)^2=1:=by group
   rw[nu,vv,ba,qr x ((x⁻¹)^2) b] at hc
   revert hc;generalize c (x^2) ((x⁻¹)^2)=b1;generalize c (x^2) b=b2;generalize c ((x⁻¹)^2) b=b3;cases b1<;>cases b2<;>cases b3<;>simp
 have hc4r:∀ b x,c b (x^4)=false:=by intro b x;rw[yf,show (x^4)⁻¹=(x⁻¹)^4 by group,Lw]
 have xU:∀ a x b,c (a*x^4) b=c a b:=by intro a x b;have hc:=tF (x^4) a b;rw[Lw,Lw,kq (x^4) a] at hc;simpa using hc
 have Sc:∀ a b x,c a (b*x^4)=c a b:=by intro a b x;rw[yf,l8,show (x^4)⁻¹=(x⁻¹)^4 by group,kq,xU,<-yf]
 have Dn:∀{ln l9:Kˣ} (qC:jU K ln=0) (sB:jU K l9=0),jJ K qC=jJ K sB->c ln o=c l9 o:=by
   intro ln l9 qC sB E6
   have pG:ai 𝒪[K] (⟨(ln:K),(jN K ln).mpr (by omega)⟩ -
        ⟨(l9:K),(jN K l9).mpr (by omega)⟩)=0:=by
     rw[sh,sub_eq_zero];exact jI cG E6
   have oz:jB K ((ln:K)-(l9:K)) < 1:=(lA K _).mp ((aX _).mp pG);let h:K:=(ln:K)*((l9⁻¹:Kˣ):K)-1
   have Re:jB K h < 1:=by
     have:h=((ln:K)-(l9:K))*((l9⁻¹:Kˣ):K):=by simp only[h,al];field_simp
     rw[this,jM,(kM K l9⁻¹).mpr (by simp[sB]),jW];exact oz
   obtain⟨s,hs⟩:=th K kf Re;have Eg:s≠0:=by
     intro h0
     have:1+h=0:=by simp[<-hs,h0]
     have wT:(ln:K)*((l9⁻¹:Kˣ):K)=0:=by dsimp[h] at this;linear_combination this
     exact l7 ln.ne_zero l9⁻¹.ne_zero wT
   have mT:ln=l9*(ag s Eg)^4:=by ext;change (ln:K)=(l9:K)*s^4;rw[hs];dsimp only[h];rw[add_sub_cancel,al];have:=l9.ne_zero;field_simp
   rw[mT,xU]
 have wU:∀ r:(𝓀[K])ˣ,∃(u:Kˣ) (hu:jU K u=0),jJ K hu=r:=by
   intro r;obtain⟨a,ha⟩:=bh r.val;have wD:(a:K)≠0:=fun h0=>r.ne_zero (ha ▸ (show a=0 from ac h0) ▸ m0 _);have hv:jU K (ag (a:K) wD)=0:=by
     have sN:=(jN K (ag (a:K) wD)).mp a.2;by_contra oN
     exact r.ne_zero (ha ▸ (aX a).mpr
       ((lA K a).mpr ((kZ K (ag (a:K) wD)).mpr (by omega))))
   exact⟨ag (a:K) wD,hv,aP ha⟩
 classical
 let _:ll 𝓀[K]:=ar _
 obtain⟨_,uX⟩:=pw K kf;rw[bj] at uX;let f:(𝓀[K])ˣ->Bool:=fun r=>c (wU r).choose o
 have td:∀{u:Kˣ} (hu:jU K u=0),f (jJ K hu)=c u o:=fun hu=>Dn (wU _).choose_spec.1 hu (wU _).choose_spec.2;have Je:∀ y:(𝓀[K])ˣ,f (y^2)=false:=by
   refine qY 𝓀[K] uX f ?_ ?_ ?_
   · have h1r:jJ K (qV K)=1:=by ext;exact kD (ai 𝒪[K])
     rw[<-h1r,td (qV K),vv]
   · intro x z
     obtain⟨u,hu,rfl⟩:=wU x;obtain⟨w,hw,rfl⟩:=wU z;have Nm:jU K (u*w^4)=0:=by simp[hu,hw]
     have E6:jJ K hu*jJ K hw^4=jJ K Nm:=by ext;simp only[jJ,aN,bT,<-mU,<-jM];rfl
     rw[E6,td Nm,td hu,xU]
   · intro x hx
     obtain⟨u,hu,rfl⟩:=wU x;have vB:(1-(u:K))≠0:=by
       intro h0;apply hx
       have:(u:K)=1:=(sub_eq_zero.mp h0).symm
       change 1-ai 𝒪[K] ⟨(u:K),_⟩=0;have h1:(⟨(u:K),(jN K u).mpr (by omega)⟩ : 𝒪[K])=1:=ac this;rw[h1,kD,lX]
     have Hl:jU K (ag (1-(u:K)) vB)=0:=by
       have sN:jB K (1-(u:K))<=1:=nA (fq _ _ _) (yq (by simp) ((jN K u).mpr (by omega)));have H4:0<=jU K (ag (1-(u:K)) vB):=(jN K _).mp sN;by_contra oN
       have oz:jB K (1-(u:K)) < 1:=(kZ K (ag (1-(u:K)) vB)).mpr (by omega);have uz:ai 𝒪[K] ⟨1-(u:K),sN⟩=0:=(aX _).mpr ((lA K _).mpr oz);apply hx;have pT:(⟨1-(u:K),sN⟩ : 𝒪[K])=1-⟨(u:K),(jN K u).mpr (by omega)⟩:=rfl;rw[pT,sh,kD] at uz;exact uz
     have EJ:jU K (u*ag (1-(u:K)) vB)=0:=by simp[hu,Hl]
     have yv:ag (1-(jJ K hu : 𝓀[K])) hx=jJ K Hl:=by ext;change 1-ai 𝒪[K] _ = ai 𝒪[K] _;rw[<-kD (ai 𝒪[K]),<-sh];rfl
     have Uo:jJ K hu*jJ K Hl=jJ K EJ:=by ext;simp[jJ,<-jM];rfl
     rw[yv,Uo,td EJ,td hu,td Hl];have hc:=tF u (ag (1-(u:K)) vB) o;have zD:c u (ag (1-(u:K)) vB)=false:=by have:=Il u vB 1;rw[jW,vY] at this;exact this.symm
     rw[zD,cQ,<-Il u vB o] at hc;rw[hc,bne_comm]
 obtain⟨Z,nh,ur,_⟩:=n6 K kf;have u7:∀ x:Kˣ,∃(ea ep:Bool) (s:Kˣ),x=(if ea then Z else 1)*(if ep then o else 1)*s^2:=by
   intro x;let ep:=decide (Odd (jU K x))
   let k:jP:=(jU K x-if ep then 1 else 0)/2
   have hvk:jU K x=(if ep then 1 else 0)+2*k:=by
     by_cases ho:Odd (jU K x)
     · simp only[ep,ho,decide_true,↓reduceIte]
       have GQ:ep=true:=Ub ho;have Sr:k=(jU K x-1)/2:=by simp[k,GQ]
       rcases ho with ⟨m,hm⟩;omega
     · have GQ:ep=false:=decide_eq_false ho
       have Sr:k=jU K x/2:=by simp[k,GQ]
       simp only[GQ,bg,↓reduceIte,kv];rcases aK.mp ho with ⟨m,hm⟩;omega
   let u:Kˣ:=x*(if ep then o⁻¹ else 1)*(o ^ (-k))^2
   have hu:jU K u=0:=by
     have h1:jU K u=jU K x+jU K (if ep then o⁻¹ else 1)+2*(-k):=by simp only[u,kT K,rN K,k4 K,jK,jW];ring
     rw[h1,hvk];by_cases GQ:ep=true<;>simp[GQ,jK]
   let ea:=kd K (jJ K hu)
   let u':Kˣ:=u*(if ea then Z⁻¹ else 1)
   have Dr:jU K u'=0:=by rw[kT K,hu,kv];by_cases h:ea=true<;>simp[h,nh]
   have uW:lJ u':=by
     rw[mg K kf Dr];have w4:kd K (jJ K Dr)=false:=by
       by_cases h:kd K (jJ K hu)=true
       · have mT:jJ K Dr=jJ K hu*(jJ K nh)⁻¹:=by
           ext;simp[u',ea,h,jJ,<-jM];rfl
         have oF:kd K (jJ K nh)⁻¹=true:=by
           have:=mQ K kf (jJ K nh) (jJ K nh)⁻¹
           rw[j1,show kd K 1=false by simp[kd],ur] at this
           revert this;generalize kd K (jJ K nh)⁻¹=b;cases b<;>simp
         rw[mT,mQ K kf,h,oF];rfl
       · simp only[f4] at h
         have mT:jJ K Dr=jJ K hu:=by ext;simp[u',ea,h,jJ]
         rw[mT,h]
     simp only[kd,dA,pP] at w4;exact w4
   rcases uW with ⟨w,hw⟩;refine⟨ea,ep,w*o ^ k,?_⟩;have J7:u'=w^2:=by rwa[sq]
   have:x=(if ea then Z else 1)*(if ep then o else 1)*(u'*(o ^ k)^2):=by
     have RY:(o ^ (-k))^2*(o ^ k)^2=1:=by rw[<-sg,<-nl,lY,zR,pt]
     dsimp only[u',u];have u1:∀ a b:Kˣ,a*(b*a⁻¹)=b:=fun a b=>by rw[kq b,mS]
     have AV:∀ a:Kˣ,a*((o ^ (-k))^2*((o ^ k)^2*Z⁻¹))=a*Z⁻¹:=fun a=>by rw[<-jC ((o ^ (-k))^2),RY,jT]
     by_cases h1:ea=true<;>by_cases h2:ep=true <;>
       simp only[h1,h2,bg,↓reduceIte,jW,jT]
     · rw[jC (x*o⁻¹*(o ^ (-k))^2) Z⁻¹,kq Z⁻¹,jC (x*o⁻¹),AV,jC Z o,<-jC o (x*o⁻¹),u1 Z,show o*(x*o⁻¹)=x by rw[kq x,mS]]
     · rw[jC (x*(o ^ (-k))^2) Z⁻¹,kq Z⁻¹,jC x,AV,u1 Z]
     · rw[jC (x*o⁻¹),RY,jW,show o*(x*o⁻¹)=x by rw[kq x,mS]]
     · rw[jC x,RY,jW]
   rw[this,J7,sg]
 have yh:c (Z ^ 2) o=false:=by
   have hv:jU K (Z ^ 2)=0:=by simp[sq,nh]
   have hr:jJ K hv=(jJ K nh)^2:=by ext;simp[sq,jJ,<-jM];rfl
   rw[<-td hv,hr,Je]
 have K0:∀{ln l9:Kˣ} (qC:jU K ln=0) (sB:jU K l9=0),c (ln*l9) o=bne (c ln o) (c l9 o):=by
   intro ln l9 qC sB;have Au:∀{w:Kˣ} (hw:jU K w=0) (a:Kˣ),jU K a=0->c (a*w^2) o=c a o:=by
     intro w hw a ha;have O9:∀ z:Kˣ,jU K z=0->c (w^2) z=false:=by
       intro z hz;obtain⟨ez,epz,s,rfl⟩:=u7 z;have SK:epz=false:=by
         by_cases hp:epz=true
         · simp only[hp,↓reduceIte,kT K,rN K,jK] at hz
           cases ez<;>simp[nh] at hz<;>omega
         · exact fP.mpr hp
       subst SK;rw[qr,show c (w^2) (s^2)=false by rw[sq s,qr,mV],ba];obtain⟨ew,epw,t,rfl⟩:=u7 w;have SM:epw=false:=by
         by_cases hp:epw=true
         · simp only[hp,↓reduceIte,kT K,rN K,jK] at hw
           cases ew<;>simp[nh] at hw<;>omega
         · exact fP.mpr hp
       subst SM;simp only[bg,↓reduceIte,jW]
       have:((if ew then Z else 1)*t^2)^2=(if ew then Z else 1)^2*t^4:=by rw[sg,<-o3]
       rw[this,xU];cases ew<;>cases ez<;>simp[vv,vY,nT]
     have hc:=tF (w^2) a o;have O8:c (w^2) o=false:=by
       have IU:jU K (w^2)=0:=by simp[sq,hw]
       have hr:jJ K IU=(jJ K hw)^2:=by ext;simp[sq,jJ,<-jM];rfl
       rw[<-td IU,hr,Je]
     rw[O9 a ha,cQ,qr,O9 a ha,O8,cQ,ba,kq (w^2) a] at hc;exact hc
   have yU:∀ u:Kˣ,jU K u=0 -> ∃(e:Bool) (s:Kˣ),jU K s=0/\u=(if e then Z else 1)*s^2:=by
     intro u hu;obtain⟨e,ep,s,hs⟩:=u7 u;have GQ:ep=false:=by
       by_cases hp:ep=true
       · have hv:=jI (jU K) hs
         simp only[hu,hp,↓reduceIte,kT K,rN K,jK] at hv;cases e<;>simp[nh] at hv<;>omega
       · exact fP.mpr hp
     subst GQ;have hvs:jU K s=0:=by have hv:=jI (jU K) hs;cases e<;>simp[hu,nh] at hv<;>omega
     exact⟨e,s,hvs,by simpa using hs⟩
   obtain⟨e1,s1,Bj,rfl⟩:=yU ln qC;obtain⟨e2,s2,GN,rfl⟩:=yU l9 sB;have Ek:jU K (if e1 then Z else 1)=0:=by cases e1<;>simp[nh]
   have GR:jU K (if e2 then Z else 1)=0:=by cases e2<;>simp[nh]
   rw[Au Bj _ Ek,Au GN _ GR]
   have:(if e1 then Z else 1)*s1^2*((if e2 then Z else 1)*s2^2) =
       ((if e1 then Z else 1)*(if e2 then Z else 1))*(s1*s2)^2:=by rw[sg];simp[jC,nK,kq]
   rw[this,Au (by rw[kT K,Bj,GN,j2]) _ (by rw[kT K,Ek,GR,j2])];cases e1<;>cases e2<;>simp[vv,<-sq,yh]
 have B8:c (o ^ 2) Z=false:=by
   rw[nT,yf Z o];have hc:=tF o o⁻¹ Z;rw[j1,vv,ba] at hc;have CY:c o⁻¹ Z=bne (c o o⁻¹) (c o (o⁻¹ * Z)):=by revert hc;generalize c o o⁻¹=b1;generalize c o⁻¹ Z=b2;generalize c o (o⁻¹ * Z)=b3;cases b1<;>cases b2<;>cases b3<;>simp
   rw[CY];have Jl:c o o⁻¹=c o (-1):=by have:=B5 o o⁻¹;rwa[show -o*o⁻¹ = -1 by ext;simp] at this
   have hb2:c o (o⁻¹ * Z)=c o (-Z):=by have:=B5 o (o⁻¹ * Z);rwa[show -o*(o⁻¹ * Z) = -Z by ext;simp[<-jC]] at this
   rw[Jl,hb2,yf o Z,yf o (-1),yf o (-Z)];have DG:(-Z)⁻¹=(-1)⁻¹ * Z⁻¹:=by ext;simp
   rw[DG,K0 (by simp) (by simp[nh])];cases c Z⁻¹ o <;> cases c (-1)⁻¹ o <;> rfl
 have nZ:∀ a b:Kˣ,c (a^2) b=false:=by
   intro a b;have RS:∀ x y:Kˣ,c (x^2) y=false:=by
     intro x y;obtain⟨ey,epy,sy,rfl⟩:=u7 y
     rw[qr,show c (x^2) (sy^2)=false by rw[sq sy,qr,mV],
       ba,qr]
     suffices Jk:∀ z,z=Z\/z=o -> c (x^2) z=false by
       have h1:c (x^2) (if ey then Z else 1)=false:=by cases ey;exact vY _;exact Jk Z (cq rfl)
       have h2:c (x^2) (if epy then o else 1)=false:=by cases epy;exact vY _;exact Jk o (cI rfl)
       rw[h1,h2];rfl
     intro z hz;obtain⟨ex,epx,sx,rfl⟩:=u7 x
     have T2:((if ex then Z else 1)*(if epx then o else 1)*sx^2)^2 =
         ((if ex then Z else 1)*(if epx then o else 1))^2*sx^4:=by rw[sg,<-o3]
     rw[T2,xU];have HP:∀ u w t:Kˣ,c ((u*w)^2) t=bne (c (u^2) t) (c (w^2) t):=by
       intro u w t
       have:(u*w)^2=u^2*w^2:=sg u w 2
       rw[this];have hc:=tF (u^2) (w^2) t;have Nm:c (u^2) (w^2)=false:=by rw[sq w,qr,mV]
       rw[Nm,cQ,qr,Nm,cQ] at hc;rw[hc,bne_comm]
     rw[HP];have SN:c (Z ^ 2) Z=false:=by rw[nT,mV]
     have RW:c (o ^ 2) o=false:=by rw[nT,mV]
     rcases hz with rfl | rfl<;>cases ex<;>cases epx <;>
       simp[vv,SN,RW,yh,B8]
   exact RS a b
 have qt:∀ a b,c a b=c b a:=by
   intro a b
   have:=nT a b;rw[nZ] at this;exact bne_eq_false_iff_eq.mp this.symm
 have qS:∀ a b d,c a (b*d)=bne (c a b) (c a d):=by
   intro a b d;have rG:∀ z x y,c (z^2*x) y=c x y:=by intro z x y;have hc:=tF (z^2) x y;rw[nZ,nZ,cQ,ba] at hc;exact hc
   have vP:∀ x y z,c x (z^2*y)=c x y:=by intro x y z;rw[qt,rG,qt]
   have AY:c Z Z=false:=by
     obtain⟨r,NQ,yv,Jv⟩:=ms 𝓀[K] uX;obtain⟨u,hu,HD⟩:=wU r;have vB:(1-(u:K))≠0:=by
       intro h0;apply yv
       have:(u:K)=1:=(sub_eq_zero.mp h0).symm
       rw[<-HD];change 1-ai 𝒪[K] _ = 0;have h1:(⟨(u:K),(jN K u).mpr (by omega)⟩ : 𝒪[K])=1:=ac this;rw[h1,kD,lX]
     have zm:jU K (ag (1-(u:K)) vB)=0:=by
       have sN:jB K (1-(u:K))<=1:=nA (fq _ _ _) (yq (by simp) ((jN K u).mpr (by omega)));have H4:=(jN K (ag (1-(u:K)) vB)).mp sN;by_contra oN
       apply yv
       have uz:=(aX (⟨1-(u:K),sN⟩ : 𝒪[K])).mpr
         ((lA K _).mpr ((kZ K (ag (1-(u:K)) vB)).mpr (by omega)))
       rw[<-HD];have pT:(⟨1-(u:K),sN⟩ : 𝒪[K])=1-⟨(u:K),(jN K u).mpr (by omega)⟩:=rfl;rw[pT,sh,kD] at uz;exact uz
     have RD:lJ (u*Z⁻¹):=by
       rw[mg K kf (by simp[hu,nh])];have w4:kd K (jJ K (u:=u*Z⁻¹) (by simp[hu,nh]))=false:=by
         have mT:jJ K (u:=u*Z⁻¹) (by simp[hu,nh])=r*(jJ K nh)⁻¹:=by rw[<-HD];ext;simp[jJ,<-jM];rfl
         have Kw:kd K r=true:=by simp[kd,NQ]
         have FR:kd K (jJ K nh)⁻¹=true:=by
           have:=mQ K kf (jJ K nh) (jJ K nh)⁻¹
           rw[j1,show kd K 1=false by simp[kd],ur] at this
           revert this;generalize kd K (jJ K nh)⁻¹=b;cases b<;>simp
         rw[mT,mQ K kf,Kw,FR];rfl
       simp only[kd,dA,pP] at w4;exact w4
     have RC:lJ (ag (1-(u:K)) vB*Z⁻¹):=by
       rw[mg K kf (by simp[zm,nh])];have w4:kd K (jJ K (u:=ag (1-(u:K)) vB*Z⁻¹) (by simp[zm,nh]))=false:=by
         have BK:jJ K zm=ag (1-(r : 𝓀[K])) yv:=by ext;change ai 𝒪[K] _ = 1-(r : 𝓀[K]);rw[<-HD];change ai 𝒪[K] _ = 1-ai 𝒪[K] _;rw[<-kD (ai 𝒪[K]),<-sh];rfl
         have mT:jJ K (u:=ag (1-(u:K)) vB*Z⁻¹) (by simp[zm,nh]) =
            ag (1-(r : 𝓀[K])) yv*(jJ K nh)⁻¹:=by
           rw[<-BK];ext;change ai 𝒪[K] _ = ai 𝒪[K] _ * ai 𝒪[K] _;rw[<-jM];rfl
         have Kw:kd K (ag (1-(r : 𝓀[K])) yv)=true:=by simp[kd,Jv]
         have FR:kd K (jJ K nh)⁻¹=true:=by
           have:=mQ K kf (jJ K nh) (jJ K nh)⁻¹
           rw[j1,show kd K 1=false by simp[kd],ur] at this
           revert this;generalize kd K (jJ K nh)⁻¹=b;cases b<;>simp
         rw[mT,mQ K kf,Kw,FR];rfl
       simp only[kd,dA,pP] at w4;exact w4
     rcases RD with ⟨s1,Bj⟩;rcases RC with ⟨s2,GN⟩;have Np:u=s1^2*Z:=by rw[sq,<-Bj,p6]
     have Mc:ag (1-(u:K)) vB=s2^2*Z:=by rw[sq,<-GN,p6]
     have zD:c u (ag (1-(u:K)) vB)=false:=by have:=Il u vB 1;rw[jW,vY] at this;exact this.symm
     rw[Mc,vP,Np,rG] at zD;exact zD
   have C4:c (Z*o) o=bne (c Z o) (c o o):=by
     have hc:=tF Z o o;rw[<-sq o,qt Z (o ^ 2),nZ,ba] at hc
     revert hc;generalize c Z o=b1;generalize c (Z*o) o=b2;generalize c o o=b3;cases b1<;>cases b2<;>cases b3<;>simp
   have zC:c (Z*o) Z=c Z o:=by
     have hc:=tF o Z Z;rw[<-sq Z,qt o (Z ^ 2),nZ,ba,kq o Z,AY,qt o Z] at hc
     revert hc;generalize c Z o=b1;generalize c (Z*o) Z=b2;cases b1<;>cases b2<;>simp
   have Gb:c (Z*o) (Z*o)=c o o:=by
     have hc:=tF (Z*o) Z o
     have:Z*o*Z=Z ^ 2*o:=by rw[sq];simp[nK,kq]
     rw[this,rG,zC] at hc
     revert hc;generalize c Z o=b1;generalize c o o=b2;generalize c (Z*o) (Z*o)=b3;cases b1<;>cases b2<;>cases b3<;>simp
   obtain⟨ea,epa,sa,rfl⟩:=u7 a;obtain⟨eb,epb,sb,rfl⟩:=u7 b;obtain⟨ed,epd,sd,rfl⟩:=u7 d;have Ca:∀ x s y,c (x*s^2) y=c x y:=fun x s y=>by rw[kq x,rG]
   have B9:∀ x y s,c x (y*s^2)=c x y:=fun x y s=>by rw[kq y,vP]
   rw[Ca,Ca,Ca,B9,B9]
   have hbd:(if eb then Z else 1)*(if epb then o else 1)*sb^2*((if ed then Z else 1)*(if epd then o else 1)*sd^2) =
       ((if bne eb ed then Z else 1)*(if bne epb epd then o else 1)) *
       ((if eb && ed then Z else 1)*(if epb && epd then o else 1)*sb*sd)^2:=by
     cases eb<;>cases ed<;>cases epb<;>cases epd<;>simp only[bg,↓reduceIte,Bool.and_self,Bool.and_false,Bool.false_and,mV,ba,cQ,jW,jT,sg]<;>simp[sq,nK,kq]
   rw[hbd,B9];have R2:c o Z=c Z o:=qt o Z;have N5:c o (Z*o)=bne (c Z o) (c o o):=(qt _ _).trans C4;have O0:c Z (Z*o)=c Z o:=(qt _ _).trans zC
   cases ea<;>cases epa<;>cases eb<;>cases epb<;>cases ed<;>cases epd <;>
     simp[vv,vY,AY,R2,C4,N5,zC,O0,Gb,<-sq] <;>
     cases c Z o <;> cases c o o <;> rfl
 have vX:∀ a b d,c (a*b) d=bne (c a d) (c b d):=fun a b d=>by rw[qt,qS,qt d a,qt d b]
 have Ji:c o o=if kd K (-1) then c Z o else false:=by
   have:c o o=c o (-1):=by
     have hb:=B5 o 1;rw[jW,vY] at hb;have DG:(-o:Kˣ)=(-1)*o:=by ext;simp
     rw[DG,qS] at hb;exact (bne_eq_false_iff_eq.mp hb.symm).symm
   rw[this];have h1:jU K (-1:Kˣ)=0:=by simp
   have JZ:jJ K h1 = -1:=by ext;change ai 𝒪[K] (-1 : 𝒪[K]) = -1;rw[GF,kD]
   by_cases w4:kd K (-1)=true
   · simp only[w4,↓reduceIte]
     have uW:lJ ((-1:Kˣ)*Z⁻¹):=by
       rw[mg K kf (by simp[nh])];have NS:kd K (jJ K (u:=(-1:Kˣ)*Z⁻¹) (by simp[nh]))=false:=by
         have mT:jJ K (u:=(-1:Kˣ)*Z⁻¹) (by simp[nh])=(-1)*(jJ K nh)⁻¹:=by ext;change ai 𝒪[K] _ = (-1)*ai 𝒪[K] _;rw[<-kD (ai 𝒪[K]),<-GF (ai 𝒪[K]),<-jM];rfl
         have FR:kd K (jJ K nh)⁻¹=true:=by
           have:=mQ K kf (jJ K nh) (jJ K nh)⁻¹
           rw[j1,show kd K 1=false by simp[kd],ur] at this
           revert this;generalize kd K (jJ K nh)⁻¹=b;cases b<;>simp
         rw[mT,mQ K kf,w4,FR];rfl
       simp only[kd,dA,pP] at NS;exact NS
     rcases uW with ⟨s,hs⟩
     have:(-1:Kˣ)=Z*s^2:=by rw[kq,sq,<-hs,p6]
     rw[this,qS,qt o (s^2),nZ,ba,qt]
   · simp only[f4] at w4
     simp only[w4,bg,↓reduceIte];have uW:lJ (-1:Kˣ):=by rw[mg K kf h1,JZ];simp only[kd,dA,pP] at w4;exact w4
     rcases uW with ⟨s,hs⟩;rw[hs,<-sq,qt,nZ]
 have AY:c Z Z=false:=by
   obtain⟨r,NQ,yv,Jv⟩:=ms 𝓀[K] uX;obtain⟨u,hu,HD⟩:=wU r;have vB:(1-(u:K))≠0:=by
     intro h0;apply yv;rw[<-HD]
     have J6:(⟨(u:K),(jN K u).mpr (by omega)⟩ : 𝒪[K])=1 :=
       ac (sub_eq_zero.mp h0).symm
     change 1-ai 𝒪[K] _ = 0;rw[J6,kD,lX]
   have zm:jU K (ag (1-(u:K)) vB)=0:=by
     have sN:jB K (1-(u:K))<=1:=nA (fq _ _ _) (yq (by simp) ((jN K u).mpr (by omega)));have H4:=(jN K (ag (1-(u:K)) vB)).mp sN;by_contra oN;apply yv
     have uz:=(aX (⟨1-(u:K),sN⟩ : 𝒪[K])).mpr
       ((lA K _).mpr ((kZ K (ag (1-(u:K)) vB)).mpr (by omega)))
     rw[<-HD];have pT:(⟨1-(u:K),sN⟩ : 𝒪[K])=1-⟨(u:K),(jN K u).mpr (by omega)⟩:=rfl;rw[pT,sh,kD] at uz;exact uz
   have Fi:∀{w:Kˣ} (hw:jU K w=0),¬lJ (jJ K hw) -> ∃ s:Kˣ,w=Z*s^2:=by
     intro w hw hnw;have uW:lJ (w*Z⁻¹):=by
       rw[mg K kf (by simp[hw,nh])];have w4:kd K (jJ K (u:=w*Z⁻¹) (by simp[hw,nh]))=false:=by
         have mT:jJ K (u:=w*Z⁻¹) (by simp[hw,nh]) =
            jJ K hw*(jJ K nh)⁻¹:=by ext;simp[jJ,<-jM];rfl
         have Ka:kd K (jJ K hw)=true:=by simp[kd,hnw]
         have J9:kd K (jJ K nh)⁻¹=true:=by
           have:=mQ K kf (jJ K nh) (jJ K nh)⁻¹
           rw[j1,show kd K 1=false by simp[kd],ur] at this
           revert this;generalize kd K (jJ K nh)⁻¹=b;cases b<;>simp
         rw[mT,mQ K kf,Ka,J9];rfl
       simp only[kd,dA,pP] at w4;exact w4
     rcases uW with ⟨s,hs⟩;exact⟨s,by rw[kq,sq,<-hs,p6]⟩
   obtain⟨s1,Bj⟩:=Fi hu (by rwa[HD]);have BK:jJ K zm=ag (1-(r : 𝓀[K])) yv:=by ext;change ai 𝒪[K] _ = 1-(r : 𝓀[K]);rw[<-HD];change ai 𝒪[K] _ = 1-ai 𝒪[K] _;rw[<-kD (ai 𝒪[K]),<-sh];rfl
   obtain⟨s2,GN⟩:=Fi zm (by rwa[BK]);have zD:c u (ag (1-(u:K)) vB)=false:=by have:=Il u vB 1;rw[jW,vY] at this;exact this.symm
   rw[GN,qS,qt u (s2^2),nZ,ba,Bj,vX,nZ,ba] at zD;exact zD
 by_cases Pc:c Z o=false
 · left
   intro a b;obtain⟨ea,epa,sa,rfl⟩:=u7 a;obtain⟨eb,epb,sb,rfl⟩:=u7 b;rw[vX,nZ,ba,qS,qt _ (sb^2),nZ,ba,vX,qS,qS]
   cases ea<;>cases epa<;>cases eb<;>cases epb <;>
     simp[vv,vY,AY,Pc,qt o Z,Ji]
 · right
   have F4:c Z o=true:=eA Pc;have OD:mz K o jK Z Z=false:=rW K o jK nh nh;have Jc:mz K o jK Z o=true:=(pA K o jK nh).trans ur;have OB:mz K o jK o o=kd K (-1):=xZ K o jK;intro a b;obtain⟨ea,epa,sa,rfl⟩:=u7 a;obtain⟨eb,epb,sb,rfl⟩:=u7 b;rw[vX,nZ,ba,qS,qt _ (sb^2),nZ,ba,vX,qS,qS,nS K kf,pB K kf,ba,mr K kf,nR K kf,ba,nS K kf,mr K kf,mr K kf];have R2:c o Z=true:=(qt o Z).trans F4;have OC:mz K o jK o Z=true:=(qc K o jK o Z).trans Jc;have SY:c o o=kd K (-1):=by rw[Ji,F4];cases kd K (-1)<;>rfl
   cases ea<;>cases epa<;>cases eb<;>cases epb <;>
     simp[vv,vY,AY,F4,R2,SY,OD,Jc,OC,OB,show ∀ x,mz K o jK 1 x=false from fun x=>by simpa using pB K kf o jK 1 x,
       show ∀ x,mz K o jK x 1=false from fun x=>by simpa using nR K kf o jK x 1]
end S3
section S4
lemma mA {L:Type v}[nQ L]
  {W:Type v}[k6 W][pa L W][FiniteDimensional L W][ox W]
  {ι:Type*} (T:ι -> bH L W)
  (nT:∀ i j,T i*T j=T j*T i)
  (CD:∀ i,∃ k:kK,(T i-1)^k=0) :
  ∃ w:W,w≠0 /\ ∀ i,T i w=w:=by
 suffices ∀(n:kK) (U:oq L W),bZ L U=n->(0:kK) < n->(∀ i,∀ u∈U,T i u∈U) -> ∃ w∈U,w≠0 /\ ∀ i,T i w=w by have wr:0 < bZ L W:=cY;obtain⟨w,_,Ef,AL⟩:=this (bZ L W) ⊤ (finrank_top L W) wr (fun _ _ _ => trivial);exact⟨w,Ef,AL⟩
 intro n
 induction n using du with
 | h n ih =>
  intro U zz wr oF;by_cases n9:∀ i,∀ u∈U,T i u=u
  · have _:ox U:=da (zz ▸ wr)
    obtain⟨⟨u,hu⟩,oN⟩:=exists_ne (0:U);exact⟨u,hu,fun h0=>oN (ac h0),fun i=>n9 i u hu⟩
  · push Not at n9
    obtain⟨nW,Bq,IW,Fm⟩:=n9;let K₀:oq L W:=U.comap (T nW-1) ⊓ cs (T nW-1) ⊓ U
    let U':oq L W:=cs (T nW-1) ⊓ U
    have LM:U'<=U:=inf_le_right;have Cc:U' < U:=rm LM fun mT=>by
     have:Bq∈U':=mT ▸ IW
     have h0:(T nW-1) Bq=0:=this.1;exact Fm (sub_eq_zero.mp (by simpa using h0))
    obtain⟨k,hk⟩:=CD nW;have Iu:∃ z∈U',z≠0:=by
     have Fd:∀ r:kK,((T nW-1)^r) Bq∈U:=by
      intro r;induction r with
      | zero=>simpa using IW
      | succ r ihr =>
       rw[ve,aJ,df,b0];exact U.sub_mem (oF nW _ ihr) ihr
     have OI:∀ m:kK,((T nW-1)^m) Bq=0 -> ∃ z∈U',z≠0:=by
      intro m;induction m with
      | zero=>intro h0;simp at h0;exact lV (by simp[h0]) Fm
      | succ m ihm =>
       intro hm;by_cases qE:((T nW-1)^m) Bq=0
       · exact ihm qE
       · refine⟨((T nW-1)^m) Bq,⟨?_,Fd m⟩,qE⟩
         change (T nW-1) (((T nW-1)^m) Bq)=0;rw[<-aJ,<-ve];exact hm
     exact OI k (by simp[hk])
    have zH:∀ j,∀ u∈U',T j u∈U':=by
     intro j u ⟨w5,huU⟩;refine⟨?_,oF j u huU⟩;change (T nW-1) u=0 at w5;change (T nW-1) (T j u)=0;have hc:(T nW-1)*T j=T j*(T nW-1):=by rw[nx,lL,nT nW j,jT,jW]
     calc (T nW-1) (T j u)=((T nW-1)*T j) u:=rfl
       _ = (T j*(T nW-1)) u:=by rw[hc]
       _ = T j ((T nW-1) u):=rfl
       _ = 0:=by rw[w5,m0]
    have HS:bZ L U' < n:=zz ▸ dU Cc;have N2:0 < bZ L U':=by
     obtain⟨z,hz,JN⟩:=Iu
     have:ox U':=⟨⟨⟨z,hz⟩,0,fun h=>JN (jI aI h)⟩⟩
     exact cY
    obtain⟨w,hw,Ef,hf⟩:=ih (bZ L U') HS U' rfl N2 zH;exact⟨w,hw.2,Ef,hf⟩
lemma pk {L:Type v}[nQ L]
  {W:Type v}[k6 W][pa L W][FiniteDimensional L W]
  {ι:Type*} (T:ι -> bH L W)
  (nT:∀ i j,T i*T j=T j*T i)
  (CD:∀ i,∃ k:kK,(T i-1)^k=0) :
  ∀(m:kK),bZ L W=m -> ∀(Ad:jF m -> ι),(dJ (fun r:jF m=>T (Ad r)-1)).prod=0:=by
 intro m
 induction m generalizing W with
 | zero =>
  intro h0 _
  have:yO W:=Module.finrank_zero_iff.mp h0
  ext w;exact jp _ _
 | succ m ih =>
  intro zz Ad;have _:ox W:=da (by rw[zz];exact Nat.succ_pos m);obtain⟨GV,MY,AL⟩:=mA T nT CD;let S:oq L W:=fQ L {GV}
  have Cd:∀ i,∀ s∈S,T i s∈S:=by intro i s hs;rw[fI] at hs ⊢;rcases hs with ⟨c,rfl⟩;exact⟨c,by rw[p5,AL i]⟩
  let T':ι -> bH L (W ⧸ S):=fun i=>Submodule.mapQ S S (T i) (fun s hs=>Cd i s hs)
  have yY:∀ i (w:W),(T' i-1) (bQ w)=bQ ((T i-1) w):=fun _ _ => rfl;have Ll : ∀ i j,T' i*T' j=T' j*T' i:=by intro i j;refine bB fun x => ?_;obtain⟨w,rfl⟩:=eT S x;change bQ ((T i*T j) w)=bQ ((T j*T i) w);rw[nT i j]
  have J1 : ∀ i,∃ k:kK,(T' i-1)^k=0:=by
   intro i;obtain⟨k,hk⟩:=CD i;refine⟨k,?_⟩;refine bB fun x => ?_;obtain⟨w,rfl⟩:=eT S x;have NU:∀ r:kK,((T' i-1)^r) (bQ w)=bQ (p:=S) (((T i-1)^r) w):=by
    intro r;induction r with
    | zero=>rfl
    | succ r ihr=>rw[ve,aJ,ihr,yY,<-aJ,<-ve]
   rw[NU,hk];rfl
  have UG:bZ L S=1:=finrank_span_singleton MY;have O1:bZ L (W ⧸ S)=m:=by
   have:=Submodule.finrank_quotient_add_finrank S
   omega
  have KC:=ih T' Ll J1 O1 (fun r:jF m=>Ad r.castSucc);have Fw:dJ (fun r:jF (m+1)=>T (Ad r)-1)=dJ (fun r:jF m=>T (Ad r.castSucc)-1) ++ [T (Ad (jf m))-1]:=by exact (List.ofFn_succ' (fun r:jF (m+1)=>T (Ad r)-1)).trans (List.concat_eq_append ..)
  have D5:∀ i j,(T i-1)*(T j-1)=(T j-1)*(T i-1):=by intro i j;simp only[nx,lL,jT,jW,nT i j];abel
  have BM:∀(l:oe (bH L W)) (a:bH L W),(∀ b∈l,a*b=b*a)->(l ++ [a]).prod=a*l.prod:=by
   intro l a hl;induction l with
   | nil=>simp
   | cons b l ihl =>
    simp only[List.cons_append,aU];rw[ihl (fun c hc=>hl c (bM _ hc)),<-jC,<-hl b (dj.mpr (cq rfl)),jC]
  rw[Fw,BM _ _ (fun b hb=>by
   obtain⟨r,rfl⟩:=List.mem_ofFn.mp hb;exact D5 _ _)]
  have NW:∀(l:oe ι) (w:W),bQ (p:=S) ((l.map (fun i=>T i-1)).prod w)=(l.map (fun i=>T' i-1)).prod (bQ w):=by
   intro l;induction l with
   | nil=>intro w;rfl
   | cons i l ihl =>
    intro w;simp only[a7,aU,aJ];rw[<-yY,ihl w]
  ext w;have I6:(dJ (fun r:jF m=>T (Ad r.castSucc)-1)).prod w∈S:=by
   rw[<-dV];have h1:dJ (fun r:jF m=>T (Ad r.castSucc)-1)=(dJ (fun r:jF m=>Ad r.castSucc)).map (fun i=>T i-1):=by rw[gz];rfl
   have h2:(dJ (fun r:jF m=>Ad r.castSucc)).map (fun i=>T' i-1)=dJ (fun r:jF m=>T' (Ad r.castSucc)-1):=by rw[gz];rfl
   rw[h1,NW,h2,KC];rfl
  rw[fI] at I6;simp only[aJ,fc];rcases I6 with ⟨c,hc⟩;rw[<-hc,p5,df,AL,b0,lX,r8]
lemma pH {L:Type v}[nQ L][IsAlgClosed L]
  {W:Type v}[k6 W][pa L W][FiniteDimensional L W][ox W]
  {ι:Type*} (T:ι -> bH L W)
  (nT:∀ i j,T i*T j=T j*T i) :
  ∃(w:W) (χ:ι -> L),w≠0 /\ ∀ i,T i w=χ i•w:=by
 suffices ∀(n:kK) (U:oq L W),bZ L U=n->0 < n->(∀ i,∀ u∈U,T i u∈U) -> ∃ w∈U,∃ χ:ι -> L,w≠0 /\ ∀ i,T i w=χ i•w by obtain⟨w,_,χ,hw,G3⟩:=this (bZ L W) ⊤ (finrank_top L W) cY (fun _ _ _ => trivial);exact⟨w,χ,hw,G3⟩
 intro n
 induction n using du with
 | h n ih =>
  intro U zz wr oF
  have:ox U:=da (zz ▸ wr)
  by_cases zr:∀ i,∃ c:L,∀ u∈U,T i u=c•u
  · choose χ G3 using zr
    obtain⟨⟨u,hu⟩,oN⟩:=exists_ne (0:U);exact⟨u,hu,χ,fun h0=>oN (ac h0),fun i=>G3 i u hu⟩
  · push Not at zr
    obtain⟨nW,t0⟩:=zr;let tH:bH L U:=(T nW).restrict (fun u hu=>oF nW u hu)
    obtain⟨μ,QT⟩:=Module.End.exists_eigenvalue tH;obtain⟨⟨ln,qC⟩,Ar⟩:=QT.exists_hasEigenvector;have EN:tH ⟨ln,qC⟩=μ • ⟨ln,qC⟩:=Ar.apply_eq_smul;have EM:(⟨ln,qC⟩:U)≠0:=Ar.2;let U':oq L W:=cs (T nW - μ • 1) ⊓ U
    have Cc:U' < U:=rm inf_le_right fun mT=>by obtain⟨u,hu,J3⟩:=t0 μ;have h0:(T nW - μ • 1) u=0:=(mT ▸ hu:u∈U').1;exact J3 (oH (by simpa using h0))
    have Iv:ln∈U':=⟨by
     change (T nW - μ • 1) ln=0;rw[df,dK,b0]
     have:T nW ln=μ • ln:=jI aI EN
     exact sub_eq_zero.mpr this,qC⟩
    have zH:∀ j,∀ u∈U',T j u∈U':=by
     intro j u ⟨hk,hu⟩;refine⟨?_,oF j u hu⟩;change (T nW - μ • 1) u=0 at hk;change (T nW - μ • 1) (T j u)=0;have hc:(T nW - μ • 1)*T j=T j*(T nW - μ • 1):=by simp[nx,lL,nT nW j]
     change ((T nW - μ • 1)*T j) u=0;rw[hc,aJ,hk,m0]
    have _:ox U':=⟨⟨⟨ln,Iv⟩,0,fun h=>EM (ac (by simpa using jI aI h))⟩⟩;obtain⟨w,hw,χ,Ef,G3⟩:=ih (bZ L U') (zz ▸ dU Cc) U' rfl cY zH;exact⟨w,hw.2,χ,Ef,G3⟩
def lo {A B:Type*}[AddCommMonoid A][k6 B]
  (Λ:A->B) (k:kK) (x:A) (h:jF k->A):B :=
 ∑ S:ld (jF k),(-1:jP)^(k-S.card) • Λ (x + ∑ i∈S,h i)
lemma tI {A B:Type*}[AddCommMonoid A][k6 B]
  (Λ:A->B) (k:kK) (x:A) (h:jF (k+1)->A) :
  lo Λ (k+1) x h =
    lo Λ k (x+h 0) (fun i=>h i.succ)-lo Λ k x (fun i=>h i.succ):=by
 simp only[lo,<-cc]
 have I3:(an:ld (ld (jF (k+1))))=(an:ld (ld (jF k))).image (fun T=>insert 0 (T.map (dz k))) ∪
    (an:ld (ld (jF k))).image (fun T=>T.map (dz k)):=by
  ext S;simp only[ae,ia,dr,yH,true_iff];let T:ld (jF k):=an.filter (fun i=>i.succ∈S)
  by_cases h0:(0:jF (k+1))∈S
  · left;refine⟨T,?_⟩
    ext j;cases j using iZ with
    | zero=>simp[h0]
    | succ i=>simp[T]
  · right;refine⟨T,?_⟩
    ext j;cases j using iZ with
    | zero=>simp[h0]
    | succ i=>simp[T]
 have FU:Disjoint
    ((an:ld (ld (jF k))).image (fun T=>insert 0 (T.map (dz k))))
    ((an:ld (ld (jF k))).image (fun T=>T.map (dz k))):=by
  refine Finset.disjoint_left.mpr fun S h1 h2 => ?_;rcases dr.mp h1 with ⟨tK,_,rfl⟩;rcases dr.mp h2 with ⟨t4,_,mT⟩
  have:(0:jF (k+1))∈t4.map (dz k):=mT ▸ cW 0 _
  simp at this
 have Ox:bG (fun T:ld (jF k)=>insert (0:jF (k+1)) (T.map (dz k))):=by
  intro tK t4 mT;ext i
  have:=iH.mp mT i.succ
  simpa using this
 have Ow:bG (fun T:ld (jF k)=>T.map (dz k)):=by
  intro tK t4 mT;ext i
  have:=iH.mp mT i.succ
  simpa using this
 rw[I3,Finset.sum_union FU,eZ (fun _ _ _ _ h=>Ox h),eZ (fun _ _ _ _ h=>Ow h),<-bc];refine aj rfl fun T _ => ?_;have Jx:(0:jF (k+1))∉T.map (dz k):=by simp
 have zA:(insert (0:jF (k+1)) (T.map (dz k))).card=T.card+1:=by rw[dy Jx,iq]
 have Lt:(T.map (dz k)).card=T.card:=iq _;have sN:T.card<=k:=by simpa using Finset.card_le_univ T
 have NE:k+1-(T.card+1)=k-T.card:=by omega
 have ND:k+1-T.card=(k-T.card)+1:=by omega
 rw[zA,Lt,NE,ND,ch Jx,gd,lC,mul_neg_one,T9,<-lr,<-sc]
 rfl
lemma v4 {A L W:Type*}[AddCommMonoid A][nQ L][k6 W][pa L W]
  (E:A->bH L W) (D6:∀ a b,E (a+b)=E a*E b)
  (k:kK) (x:A) (h:jF k->A) (w:W) :
  lo (fun a=>E a w) k x h =
   ((dJ (fun i:jF k=>E (h i)-1)).prod) (E x w):=by
 induction k generalizing x with
 | zero=>simp[lo,fz,show (default:ld (jF 0)) = ∅ from rfl]
 | succ k ih =>
  rw[tI,ih,ih,List.ofFn_succ,aU,D6 x (h 0)];have nT:∀(l:oe A) (a:A),(l.map (fun b=>E b-1)).prod*E a=E a*(l.map (fun b=>E b-1)).prod:=by
   intro l a;induction l with
   | nil=>simp
   | cons b l ihl =>
    have nO:(E b-1)*E a=E a*(E b-1):=by simp[nx,lL,<-D6,k0]
    simp only[a7,aU];rw[jC,ihl,<-jC,nO,jC]
  have Ej:dJ (fun i:jF k=>E (h i.succ)-1)=(dJ (fun i:jF k=>h i.succ)).map (fun b=>E b-1):=by rw[gz];rfl
  rw[Ej];change _-_ = ((E (h 0)-1)*((dJ fun i:jF k=>h i.succ).map fun b=>E b-1).prod) (E x w);rw[nx,jT,df,<-nT,aJ,aJ,<-aJ (E (h 0)),<-D6,k0 (h 0) x,D6,aJ]
lemma tY
  (K:Type u) [nQ K][mh K][jO K][kz K]
  (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1)
  {k7:Type v}[nQ k7] (QC:(2:k7)≠0)
  (t6:Kˣ->k7) (vK:∀ a:Kˣ,t6 a≠0)
  (uq:∀ a b:Kˣ,t6 (a*b)=(if mz K o jK a b then (-1:k7) else 1)*t6 a*t6 b)
  (mD:K->k7)
  (s6:∀(y:K) (hy:y≠0),mD y=t6 (ag (-y⁻¹) (neg_ne_zero.mpr (me hy))))
  {m:kK} (BQ:0 < m) (zj:∀(x:K) (hs:jF m->K),lo mD m x hs=0) :
  False:=by
 obtain⟨Z,nh,ur,_⟩:=n6 K kf;have rY:mz K o jK Z o=true:=(pA K o jK nh).trans ur;have He:∃(x:K) (hs:jF 1->K),lo mD 1 x hs≠0:=by
  by_contra n9;push Not at n9;have m8:∀ y:K,mD y=mD (-1):=by intro y;have h0:=n9 (-1) (fun _ => y-(-1));rw[show (1:kK)=0+1 from rfl,tI] at h0;simp only[lo,fz,show (default:ld (jF 0)) = ∅ from rfl,gS,eN,eH,pE,nz,ei,j2,add_sub_cancel] at h0;exact sub_eq_zero.mp h0
  have wj:∀ b:Kˣ,t6 b=mD (-1):=by
    intro b
    have:=m8 (-(b:K)⁻¹)
    rw[s6 _ (neg_ne_zero.mpr (me b.ne_zero))] at this
    convert this using 2;ext;simp
  have hc:=uq Z o;simp only[rY,↓reduceIte,wj] at hc;have h1:mD (-1)=t6 1:=by simpa using (wj 1).symm
  have oN:mD (-1)≠0:=h1.symm ▸ vK 1;have h2:(2:k7)*(mD (-1)*mD (-1))=0:=by
    have:mD (-1) = -(mD (-1)*mD (-1)):=by simpa[sf] using hc
    have wd:=uq 1 1;have Sy:mz K o jK 1 1=false:=rW K o jK (qV K) (qV K);simp only[Sy,bg,↓reduceIte,jT,wj] at wd;linear_combination this-wd
  exact (mul_eq_zero.mp h2).elim QC (l7 oN oN)
 have OS:∃ N:kK,1<=N/\(∃ x hs,lo mD N x hs≠0) /\ ∀ x hs,lo mD (N+1) x hs=0:=by
  have:∀ k:kK,1<=k->(∀ x hs,lo mD k x hs=0) -> ∃ N:kK,1<=N/\(∃ x hs,lo mD N x hs≠0) /\ ∀ x hs,lo mD (N+1) x hs=0:=by
    intro k;induction k with
    | zero=>omega
    | succ k ihk =>
      intro hk s7;by_cases KS:k=0
      · subst KS;obtain⟨x,hs,oN⟩:=He;exact lV (s7 x hs) oN
      · by_cases qE:∃ x hs,lo mD k x hs≠0
        · exact⟨k,by omega,qE,s7⟩
        · push Not at qE;exact ihk (by omega) qE
  exact this m BQ zj
 obtain⟨N,hN1,⟨kW,qD,PR⟩,hΔ_succ⟩:=OS;have wy:∀ mY nG (hs:jF N->K),lo mD N mY hs=lo mD N nG hs:=by
  intro mY nG hs
  have:=hΔ_succ nG (Fin.cons (mY-nG) hs)
  rw[tI] at this;simp only[Fin.cons_zero,Fin.cons_succ,add_sub_cancel] at this;exact sub_eq_zero.mp this
 have ts:∀(c:Kˣ) {z:K} (hz:z≠0),mD ((c:K)*z) =
      (if mz K o jK c⁻¹ (ag (-z⁻¹) (neg_ne_zero.mpr (me hz)))
        then (-1:k7) else 1)*t6 c⁻¹ * mD z:=by
  intro c z hz;have UH:(c:K)*z≠0:=l7 c.ne_zero hz;rw[s6 _ UH,s6 _ hz];have mT:ag (-((c:K)*z)⁻¹) (neg_ne_zero.mpr (me UH))=c⁻¹*ag (-z⁻¹) (neg_ne_zero.mpr (me hz)):=by ext;simp[kq]
  rw[mT,uq]
 have OR:∃ R:kK,∀ i:jF N,jB K (((o ^ R:Kˣ):K)^2*qD i) < 1:=by
  have:∀ i:jF N,∃ r:kK,jB K (((o ^ r:Kˣ):K)^2*qD i) < 1:=by
    intro i;by_cases h0:qD i=0
    · exact⟨0,by simp[h0]⟩
    · let ui:=ag (qD i) h0
      refine⟨f9 (-jU K ui)+1,?_⟩;have hu:((o ^ (f9 (-jU K ui)+1):Kˣ):K)^2*qD i=(((o ^ (f9 (-jU K ui)+1))^2*ui:Kˣ):K):=by simp[ui]
      rw[hu,kZ K];simp only[kT K,rN K,jK];push_cast
      have:=iC (-jU K ui)
      omega
  choose rf hrf using this
  let R:=an.sup rf
  refine⟨R,fun i => ?_⟩;by_cases h0:qD i=0
  · simp[h0]
  · have sN:rf i<=R:=b7 (ae i)
    have vV:((o ^ R:Kˣ):K)^2*qD i=((o ^ (R-rf i):Kˣ):K)^2*(((o ^ rf i:Kˣ):K)^2*qD i):=by simp only[bT];rw[<-jC,<-sg,<-se,show R-rf i+rf i=R by omega]
    rw[vV,jM];have h1:jB K (((o ^ (R-rf i):Kˣ):K)^2)<=1:=by
      have:((o ^ (R-rf i):Kˣ):K)^2=(((o ^ (R-rf i))^2:Kˣ):K):=by simp
      rw[this,jN K];simp only[rN K,jK];positivity
    exact mb (mul_le_of_le_one_left' h1) (hrf i)
 obtain⟨R,hR⟩:=OR;let gs:jF N->K:=fun i=>((o ^ R:Kˣ):K)^2*qD i
 have _:rs K:=ok K;classical
 obtain⟨mY,MU⟩:=Infinite.exists_notMem_finset
  ((an:ld (ld (jF N))).image (fun S=>-∑ i∈S,qD i))
 have Ai:∀ S:ld (jF N),mY + ∑ i∈S,qD i≠0:=fun S h0=>MU (dr.mpr ⟨S,ae _,neg_eq_iff_eq_neg.mpr (Bp h0)⟩);let qg:k7:=lo mD N kW gs
 have Gy:qg≠0:=by
  have mT:qg=t6 ((o ^ R)^2)⁻¹*lo mD N mY qD:=by
    calc qg=lo mD N (((o ^ R:Kˣ):K)^2*mY) gs:=wy _ _ gs
      _ = ∑ S:ld (jF N),(-1:jP)^(N-S.card)•(t6 ((o ^ R)^2)⁻¹ * mD (mY + ∑ i∈S,qD i)):=by
          refine aj rfl fun S _ => ?_;congr 1;have s9:((o ^ R:Kˣ):K)^2*mY + ∑ i∈S,gs i=(((o ^ R)^2:Kˣ):K)*(mY + ∑ i∈S,qD i):=by change ((o ^ R:Kˣ):K)^2*mY + ∑ i∈S,((o ^ R:Kˣ):K)^2*qD i = _;rw[bT (((o ^ R):Kˣ)) 2,lM,aS]
          have ET:mz K o jK ((o ^ R)^2)⁻¹
              (ag (-(mY + ∑ i∈S,qD i)⁻¹)
                (neg_ne_zero.mpr (me (Ai S))))=false:=by
            rw[show ((o ^ R)^2)⁻¹=((o ^ R)⁻¹)^2 by group,pB K kf]
          simp only[s9,ts ((o ^ R)^2) (Ai S),ET,bg,↓reduceIte,jT]
      _ = t6 ((o ^ R)^2)⁻¹*lo mD N mY qD:=by simp only[lo,aS,zsmul_eq_mul];congr 1;ext S;ring
  rw[mT,wy mY kW qD];exact l7 (vK _) PR
 let pgs:jF N->K:=fun i=>(o:K)*gs i
 have xl:∀ S:ld (jF N),jB K (∑ i∈S,gs i) < 1:=by
  intro S;by_cases hS:S.Nonempty
  · have zp:∀(T:ld (jF N)) (fn:jF N->K),(∀ i∈T,jB K (fn i) < 1)->jB K (∑ i∈T,fn i) < 1:=by
      intro T;induction T using cF with
      | empty=>intro _ _;simp
      | insert c T hc ihT =>
        intro fn Ej;rw[ch hc];exact mb (dw _ _ _) (max_lt (Ej c (cW c T)) (ihT fn fun i hi=>Ej i (dh hi)))
    exact zp S gs fun i _ => hR i
  · rw[d8.mp hS,ei,m0];exact zero_lt_one
 have M0:lo mD N kW pgs=t6 o⁻¹*qg:=by
  calc lo mD N kW pgs=lo mD N ((o:K)*(-1)) pgs:=wy _ _ pgs
    _ = ∑ S:ld (jF N),(-1:jP)^(N-S.card)•(t6 o⁻¹ * mD (-1 + ∑ i∈S,gs i)):=by
        refine aj rfl fun S _ => ?_;congr 1;let z:=-1 + ∑ i∈S,gs i
        have Mo:-z=1+(-(∑ i∈S,gs i)):=by simp[z];ring
        have Kh:lJ (-z):=by rw[Mo];exact qN K kf (by rw[cL];exact xl S)
        have hz:z≠0:=by
          intro h0
          have:jB K (∑ i∈S,gs i)=1:=by
            have:∑ i∈S,gs i=1:=by linear_combination h0
            simp[this]
          exact ne_of_lt (xl S) this
        have Ht:lJ (-z⁻¹):=by rcases Kh with ⟨t,ht⟩;exact⟨t⁻¹,by rw[<-mul_inv,<-ht,neg_inv]⟩
        have OE:mz K o jK o⁻¹ (ag (-z⁻¹) (neg_ne_zero.mpr (me hz)))=false:=rC K kf o jK o⁻¹ _ Ht;have nu:(o:K)*(-1) + ∑ i∈S,pgs i=(o:K)*z:=by change (o:K)*(-1) + ∑ i∈S,(o:K)*gs i=(o:K)*(-1 + ∑ i∈S,gs i);rw[lM,aS]
        simp only[nu,ts o hz,OE,bg,↓reduceIte,jT];rfl
    _ = t6 o⁻¹*lo mD N (-1) gs:=by simp only[lo,aS,zsmul_eq_mul];congr 1;ext S;ring
    _ = t6 o⁻¹*qg:=by rw[wy (-1) kW gs]
 have MZ:lo mD N kW pgs = -(t6 o⁻¹*qg):=by
  have Rd:jB K (Z:K)=1:=(kM K Z).mpr nh;have M9:jB K ((Z⁻¹:Kˣ):K)=1:=(kM K Z⁻¹).mpr (by simp[nh])
  calc lo mD N kW pgs=lo mD N ((o:K)*(-(Z:K))) pgs:=wy _ _ pgs
    _ = ∑ S:ld (jF N),(-1:jP)^(N-S.card)•((-1:k7)*t6 o⁻¹ * mD (-(Z:K) + ∑ i∈S,gs i)):=by
        refine aj rfl fun S _ => ?_;congr 1;let z:=-(Z:K) + ∑ i∈S,gs i
        let u:K:=1+(-(Z⁻¹:Kˣ) * ∑ i∈S,gs i)
        have Og:jB K (-(Z⁻¹:Kˣ) * ∑ i∈S,gs i) < 1:=by rw[jM,cL,M9,jT];exact xl S
        have Au:lJ u:=qN K kf Og;have Mo:-z=(Z:K)*u:=by simp only[z,u,al];have Ue:(Z:K)≠0:=Z.ne_zero;field_simp;ring
        have hz:z≠0:=by
          intro h0
          have:jB K (∑ i∈S,gs i)=1:=by
            have:∑ i∈S,gs i=(Z:K):=by linear_combination h0
            rw[this,Rd]
          exact ne_of_lt (xl S) this
        have ES:lJ u⁻¹:=by rcases Au with ⟨t,ht⟩;exact⟨t⁻¹,by rw[<-mul_inv,<-ht]⟩
        have yV:u≠0:=fun h0=>neg_ne_zero.mpr hz (by rw[Mo,h0,jV]);have FP:ag (-z⁻¹) (neg_ne_zero.mpr (me hz))=Z⁻¹*ag u⁻¹ (me yV):=by ext;simp only[dX,aN,al];rw[neg_eq_iff_eq_neg.mp Mo,neg_inv,mF,l8,kq]
        have Ei:mz K o jK o⁻¹ (ag (-z⁻¹) (neg_ne_zero.mpr (me hz)))=true:=by
          rw[FP,mr K kf,rC K kf o jK o⁻¹ (ag u⁻¹ (me yV)) (by simpa using ES),ba];have h1:mz K o jK o⁻¹ Z⁻¹=mz K o jK o Z:=by
            have ha:o⁻¹ = o*(o⁻¹)^2:=by rw[sq,<-jC,j1,jT]
            have hb:Z⁻¹ = Z*(Z⁻¹)^2:=by rw[sq,<-jC,j1,jT]
            rw[ha,hb,nS K kf,pB K kf,ba,mr K kf,nR K kf,ba]
          rw[h1,qc,rY]
        have nu:(o:K)*(-(Z:K)) + ∑ i∈S,pgs i=(o:K)*z:=by change (o:K)*(-(Z:K)) + ∑ i∈S,(o:K)*gs i=(o:K)*(-(Z:K) + ∑ i∈S,gs i);rw[lM,aS]
        simp only[nu,ts o hz,Ei,↓reduceIte];rfl
    _ = -(t6 o⁻¹*lo mD N (-(Z:K)) gs):=by simp only[lo,aS,zsmul_eq_mul,<-fb];congr 1;ext S;ring
    _ = -(t6 o⁻¹*qg):=by rw[wy (-(Z:K)) kW gs]
 have Ma:(2:k7)*(t6 o⁻¹*qg)=0:=by linear_combination M0.symm.trans MZ
 exact (mul_eq_zero.mp Ma).elim QC (l7 (vK o⁻¹) Gy)
theorem qX
  (K:Type u) [nQ K][mh K][jO K][kz K]
  (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1)
  {G:Type*}[oI G] (ζ:G) (pY:ζ≠1) (sK:ζ ^ 2=1)
  (q1:∀ g:G,ζ*g=g*ζ)
  (up um:K->G)
  (mK:∀ x y,up (x+y)=up x*up y)
  (n5:∀ x y,um (x+y)=um x*um y)
  (BB:up 1≠1)
  (w:Kˣ->G) (hw:∀ b:Kˣ,w b=up (b:K)*um (-(b:K)⁻¹)*up (b:K))
  (h:Kˣ->G) (hh:∀ a:Kˣ,h a=w a*(w 1)⁻¹)
  (BU:∀ a b:Kˣ,h a*h b=(if mz K o jK a b then ζ else 1)*h (a*b))
  (vk:∀(a:Kˣ) (x:K),h a*up x*(h a)⁻¹=up ((a:K)^2*x))
  (sz:∀ a:Kˣ,(w 1)⁻¹*h a*w 1=h a⁻¹)
  (zE:∀ g∈aV ({ζ} ∪ bR up ∪ bR um),∃(e:Bool) (x y:K) (a:Kˣ) (z:K),g=(if e then ζ else 1)*up x*um y*h a*up z)
  (k7:Type v) [nQ k7][IsAlgClosed k7] (d:kK)
  (Cq:G →* ad (jF d) k7) :
  ¬bG Cq:=by
 intro Oy;obtain⟨hp,uB,h2K⟩:=mR K kf;let p:=jY K
 have yD:up 0=1:=by have:=mK 0 0;rw[j2] at this;exact mo (this.symm.trans (jW _).symm)
 have Dq:um 0=1:=by have:=n5 0 0;rw[j2] at this;exact mo (this.symm.trans (jW _).symm)
 have vN:∀ x:K,up x^p=1:=by
  intro x
  have:∀ k:kK,up x^k=up ((k:K)*x):=by
    intro k;induction k with
    | zero=>simp[yD]
    | succ k ih=>rw[lC,ih,<-mK];congr 1;push_cast;ring
  rw[this p,cm K p,ky,yD]
 have zn:∀ x:K,um x^p=1:=by
  intro x
  have:∀ k:kK,um x^k=um ((k:K)*x):=by
    intro k;induction k with
    | zero=>simp[Dq]
    | succ k ih=>rw[lC,ih,<-n5];congr 1;push_cast;ring
  rw[this p,cm K p,ky,Dq]
 let kU:G->bH k7 (jF d->k7):=fun g=>Matrix.toLin' (Cq g).1
 have nH:∀ o6 pK,kU (o6*pK)=kU o6*kU pK:=fun o6 pK=>by simp only[kU,jM,aN,Matrix.toLin'_mul];rfl
 have qP:kU 1=1:=by simp only[kU,kD,bF,Matrix.toLin'_one];rfl
 have yW:∀{g},g≠1->kU g≠1:=by
  intro g hg mT;apply hg;apply Oy;apply aP;ext i j
  have:=ki (bU mT (bo j 1)) i
  rw[kD];change (Cq g).1 i j=(1:j7 (jF d) (jF d) k7) i j;have h1:(kU g) (bo j 1) i=(Cq g).1 i j:=by simp[kU]
  rw[<-h1,this,b0,cg,ak]
 by_cases Qe:(p:k7)≠0
 ·
  have AN:∃(v:jF d->k7) (χ:K->k7),v≠0/\χ 1≠1 /\ ∀ x:K,kU (up x) v=χ x•v:=by
    have zw:kU (up 1)≠1:=yW BB;have K3:∃ μ:k7,μ≠1/\cs (kU (up 1) - μ • 1) ≠ ⊥ := by
      by_contra n9
      push Not at n9;let P:tO k7:=bi^p-1
      have Gm:cV (kU (up 1)) P=0:=by
        simp only[P,sh,mU,Polynomial.aeval_X,kD]
        have:kU (up 1)^p=kU (up 1^p):=by
          induction p with
          | zero=>simp[qP]
          | succ k ih=>rw[lC,lC,ih,nH]
        rw[this,vN,qP,lX]
      have PD:P≠0:=by simpa[P] using Polynomial.X_pow_sub_C_ne_zero (R:=k7) hp.pos (1:k7)
      have PE:P=(P.roots.map (fun μ=>bi-bq μ)).prod:=by
        have DL:P.leadingCoeff=1:=by simpa[P] using (Polynomial.monic_X_pow_sub_C (1:k7) hp.ne_zero).leadingCoeff
        have mT:=(jy P).eq_prod_roots;rw[DL,g8,jT] at mT;exact mT
      have Fl:P.roots.Nodup:=by
        refine Polynomial.nodup_roots ?_;change IsCoprime P (eU P);have SQ:eU P=bq (p:k7)*bi^(p-1):=by change eU (bi^p-1) = _;rw[Polynomial.derivative_sub,Polynomial.derivative_X_pow,Polynomial.derivative_one,yI,Polynomial.C_eq_natCast]
        rw[SQ];refine⟨-1,bq (p:k7)⁻¹*bi,?_⟩;have hxp:bi*bi^(p-1)=(bi:tO k7)^p:=by rw[<-ve,fJ hp.pos]
        calc (-1:tO k7)*(bi^p-1) +
              bq (p:k7)⁻¹*bi*(bq (p:k7)*bi^(p-1))
            = -(bi^p)+1+(bq (p:k7)⁻¹*bq (p:k7))*(bi*bi^(p-1)):=by ring
          _ = 1:=by rw[<-Polynomial.C_mul,lZ Qe,g8,jT,hxp];ring
      have Cf:(1:k7)∈P.roots:=(Polynomial.mem_roots PD).mpr (by
          change Polynomial.eval 1 (bi^p-1)=0;rw[Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,pt,lX])
      obtain⟨Q,hQ⟩:=Multiset.exists_cons_of_mem Cf;rw[hQ,Multiset.nodup_cons] at Fl;have Om:∀ w:jF d->k7,(kU (up 1)-1) w=0:=by
        intro w;have h0:(cV (kU (up 1)) P) w=0:=by rw[Gm];rfl
        have FZ:(kU (up 1)-1)*cV (kU (up 1)) (Q.map (fun μ=>bi-bq μ)).prod=cV (kU (up 1)) (Q.map (fun μ=>bi-bq μ)).prod*(kU (up 1)-1):=by
          have FN:kU (up 1)-1=cV (kU (up 1)) (bi-bq (1:k7)):=by simp
          rw[FN,<-jM,<-jM,kq]
        have FN:cV (kU (up 1)) (bi-bq (1:k7))=kU (up 1)-1:=by simp
        rw[PE,hQ,gW,gL,jM,FN,FZ,aJ] at h0;have u1:∀(R:Multiset k7),(∀ μ∈R,μ≠1) -> ∀ u,(cV (kU (up 1)) (R.map (fun μ=>bi-bq μ)).prod) u=0->u=0:=by
          intro R;induction R using Multiset.induction_on with
          | empty=>simp
          | cons μ R ihr =>
            intro hR u hu;rw[gW,gL,jM,aJ] at hu;have JK:μ≠1:=hR μ (Multiset.mem_cons_self μ R);have Oc:(cV (kU (up 1)) (R.map (fun ν=>bi-bq ν)).prod) u∈cs (kU (up 1) - μ • 1):=by rw[dx];simpa[Algebra.algebraMap_eq_smul_one] using hu
            rw[n9 μ JK,fr] at Oc;exact ihr (fun ν hν=>hR ν (Multiset.mem_cons_of_mem hν)) u Oc
        exact u1 Q (fun μ QT h1=>Fl.1 (h1 ▸ QT)) _ h0
      apply zw;apply bB;intro w;exact oH (Om w)
    obtain⟨μ,JK,HW⟩:=K3;let U:=cs (kU (up 1) - μ • 1)
    have LK:∀ x:K,∀ u∈U,kU (up x) u∈U:=by
      intro x u hu;change (kU (up 1) - μ • 1) u=0 at hu;change (kU (up 1) - μ • 1) (kU (up x) u)=0;have hc:kU (up 1)*kU (up x)=kU (up x)*kU (up 1):=by rw[<-nH,<-nH,<-mK,<-mK,k0]
      have hc':(kU (up 1) - μ • 1)*kU (up x)=kU (up x)*(kU (up 1) - μ • 1):=by simp[nx,lL,hc]
      change ((kU (up 1) - μ • 1)*kU (up x)) u=0;rw[hc',aJ,hu,m0]
    have:ox U:=ci.mpr HW
    let Tup:K->bH k7 U:=fun x=>(kU (up x)).restrict (LK x)
    have Lk:∀ x y,Tup x*Tup y=Tup y*Tup x:=by intro x y;apply bB;rintro⟨u,hu⟩;apply ac;change (kU (up x)*kU (up y)) u=(kU (up y)*kU (up x)) u;rw[<-nH,<-nH,<-mK,<-mK,k0]
    obtain⟨⟨v,hv⟩,χ,EK,G3⟩:=pH Tup Lk;have Aq:v≠0:=fun h0=>EK (ac h0);have Ae:∀ x,kU (up x) v=χ x•v:=fun x=>jI aI (G3 x);have JH:χ 1=μ:=by have h1:kU (up 1) v=μ • v:=oH (by simpa using dx.mp hv);rw[Ae 1] at h1;exact sS k7 Aq h1
    exact⟨v,χ,Aq,JH.symm ▸ JK,Ae⟩
  obtain⟨uh,χ,EI,JH,Ae⟩:=AN;have Ct:∀ x y,χ (x+y)=χ x*χ y:=by intro x y;have h1:kU (up (x+y)) uh=χ (x+y)•uh:=Ae (x+y);rw[mK,nH,aJ,Ae y,p5,Ae x,oo,kq (χ y)] at h1;exact sS k7 EI h1.symm
  let zX:jF (d+1)->(K->k7):=fun k x=>χ (((o ^ k.val:Kˣ):K)^2*x)
  let vs:jF (d+1)->(jF d->k7):=fun k=>kU ((h (o ^ k.val))⁻¹) uh
  have JW:∀ k,vs k≠0:=by
    intro k h0;apply EI
    have:kU (h (o ^ k.val)) (vs k)=uh:=by simp only[vs,<-aJ,<-nH,j1,qP,b0]
    rw[h0,m0] at this;exact this.symm
  have Hj:∀ k x,kU (up x) (vs k)=zX k x•vs k:=by
    intro k x;have AT:up x*(h (o ^ k.val))⁻¹=(h (o ^ k.val))⁻¹*up (((o ^ k.val:Kˣ):K)^2*x):=by
      have:=vk (o ^ k.val) x
      rw[<-this];group
    calc kU (up x) (vs k)=kU (up x*(h (o ^ k.val))⁻¹) uh:=by
          rw[nH];rfl
      _ = kU ((h (o ^ k.val))⁻¹*up (((o ^ k.val:Kˣ):K)^2*x)) uh:=by rw[AT]
      _ = kU ((h (o ^ k.val))⁻¹) (kU (up (((o ^ k.val:Kˣ):K)^2*x)) uh):=by rw[nH];rfl
      _ = zX k x•vs k:=by rw[Ae,p5]
  have AF:¬bG zX:=by
    intro G1;have I9:∀(s:ld (jF (d+1))) (c:jF (d+1)->k7),∑ k∈s,c k•vs k=0 -> ∀ k∈s,c k=0:=by
      classical
      intro s;refine cF s (fun _ _ k hk=>lV hk (gY k)) ?_;intro a s ha ihs c s9;by_cases hs:∀ k∈s,c k=0
      · have:c a•vs a=0:=by
          rw[ch ha,aL (fun k hk=>by simp[hs k hk]),j2] at s9;exact s9
        intro k hk;rcases db.mp hk with rfl | So
        · exact (smul_eq_zero.mp this).resolve_right (JW k)
        · exact hs k So
      · push Not at hs
        obtain⟨b,hb,B5⟩:=hs;have KF:zX a≠zX b:=fun h=>ha (G1 h ▸ hb);obtain⟨kW,Cx⟩:∃ kW,zX a kW≠zX b kW:=Function.ne_iff.mp KF;have NA:∑ k∈insert a s,(c k*zX k kW)•vs k=0:=by
          have:=jI (kU (up kW)) s9
          rw[m0,map_sum] at this;simpa[p5,Hj,oo,kq] using this
        have Nz:∑ k∈s,(c k*(zX k kW - zX a kW))•vs k=0:=by
          have pG:∑ k∈insert a s,(c k*zX k kW)•vs k - zX a kW • ∑ k∈insert a s,c k•vs k=0:=by simp[s9,NA]
          rw[Finset.smul_sum,<-cc,ch ha] at pG;have wD:(c a*zX a kW)•vs a - zX a kW•c a•vs a=0:=by rw[oo,kq (zX a kW),lX]
          rw[wD,kv] at pG;refine fC (aj rfl fun k _ => ?_) pG;rw[lL,sub_smul,oo,kq (c k) (zX a kW)]
        have Mz:=ihs _ Nz b hb;exfalso;exact (mul_eq_zero.mp Mz).elim B5 (fun h=>Cx (sub_eq_zero.mp h).symm)
    have KO:MH k7 vs:=Fintype.linearIndependent_iff.mpr fun c hc k=>I9 an c hc k (ae k);have sN:=KO.fintype_card_le_finrank;simp[Module.finrank_fintype_fun_eq_card] at sN
  simp only[bG,not_forall] at AF;obtain⟨i,j,kc,oN⟩:=AF
  wlog oz:i.val < j.val generalizing i j
  · exact this j i kc.symm (bA oN) (rm (not_lt.mp oz) (fun h=>oN (d1 h.symm)))
  let r:kK:=2*(j.val-i.val)
  have RU:0 < r:=by omega
  have G4:((o ^ r:Kˣ):K)≠1:=by intro h1;have hv:=jI (jU K) (aP h1:o ^ r=1);simp[jK] at hv;omega
  have Hq:((o ^ r:Kˣ):K)-1≠0:=sub_ne_zero.mpr G4;let y:K:=(((o ^ r:Kˣ):K)-1)⁻¹
  let x:K:=(((o ^ i.val:Kˣ):K)^2)⁻¹*y
  have mT:=ki kc x;have h1x:((o ^ i.val:Kˣ):K)^2*x=y:=by simp[x]
  have h2x:((o ^ j.val:Kˣ):K)^2*x=y+1:=by
    have Fe:((o ^ j.val:Kˣ):K)^2*(((o ^ i.val:Kˣ):K)^2)⁻¹=((o ^ r:Kˣ):K):=by
      push_cast;rw[<-o3,<-o3,kq i.val 2,kq j.val 2];have sN:2*i.val<=2*j.val:=by omega
      have:(o:K)^(2*j.val)=(o:K)^r*(o:K)^(2*i.val):=by rw[<-se];congr 1;omega
      rw[this,Em (t9 _ o.ne_zero)]
    calc ((o ^ j.val:Kˣ):K)^2*x
        = (((o ^ j.val:Kˣ):K)^2*(((o ^ i.val:Kˣ):K)^2)⁻¹)*y:=by simp[x,jC]
      _ = ((o ^ r:Kˣ):K)*y:=by rw[Fe]
      _ = ((((o ^ r:Kˣ):K)-1)+1)*y:=by ring
      _ = 1+y:=by rw[ly,jT,n1 Hq]
      _ = y+1:=k0 _ _
  simp only[zX,h1x,h2x,Ct] at mT;have G0:χ y≠0:=by
    intro h0
    have:χ 0=χ y*χ (-y):=by rw[<-Ct,lO]
    rw[h0,ky] at this;have QQ:χ 0=1:=by have h1:kU (up 0) uh=χ 0•uh:=Ae 0;rw[yD,qP,b0] at h1;exact sS k7 EI (by change χ 0•uh=(1:k7)•uh;rw[<-h1,nz])
    exact p4 (QQ.symm.trans this)
  exact JH (tM G0 (by rw[<-mT,jW]))
 ·
  push Not at Qe;have QC:(2:k7)≠0:=by
    intro QD
    have Lf:jr 2 p:=(hp.coprime_iff_not_dvd.mpr (by
      intro hd;have:=eo (by norm_num) hd;have:=hp.two_le;omega)).symm
    have Gc:=iw 2 p;rw[Lf.gcd_eq_one] at Gc;have h1:(1:k7)=0:=by
      have:=jI (Int.cast (R:=k7)) Gc
      simp[QD,Qe] at this
    exact p4 h1
  let M:pF G:=aV ({ζ} ∪ bR up ∪ bR um)
  have xh:ζ∈M:=aC (cq (cq rfl));have uT:∀ x,up x∈M:=fun x=>aC (cq (cI ⟨x,rfl⟩));have uU:∀ y,um y∈M:=fun y=>aC (cI ⟨y,rfl⟩);have pZ:∀ b,w b∈M:=fun b=>by rw[hw];exact M.mul_mem (M.mul_mem (uT _) (uU _)) (uT _)
  have x3:∀ a,h a∈M:=fun a=>by rw[hh];exact M.mul_mem (pZ a) (M.inv_mem (pZ 1))
  let Vm:oq k7 (jF d->k7):=cs (kU ζ+1)
  have LJ:Vm ≠ ⊥ := by
    intro Lz;apply yW pY;apply bB;intro u;have uW:(kU ζ+1) ((kU ζ - 1) u)=0:=by
      change ((kU ζ+1)*(kU ζ - 1)) u=0
      have:(kU ζ+1)*(kU ζ - 1)=kU (ζ ^ 2)-1:=by rw[sq,nH,ly,lL,jT,jW];abel
      rw[this,sK,qP,lX];rfl
    have o0:(kU ζ - 1) u∈Vm:=uW;rw[Lz] at o0;rw[fr] at o0;exact oH (by simpa using o0)
  have It:∀ g:G,∀ u∈Vm,kU g u∈Vm:=by
    intro g u hu;change (kU ζ+1) u=0 at hu;change (kU ζ+1) (kU g u)=0
    have:(kU ζ+1) (kU g u)=kU g ((kU ζ+1) u):=by simp only[LinearMap.add_apply,b0,ub,<-aJ,<-nH,q1 g,jT]
    rw[this,hu,m0]
  have H7:∃ pN:oq k7 (jF d->k7),pN<=Vm/\pN ≠ ⊥ /\ (∀ g∈M,∀ u∈pN,kU g u∈pN) /\ ∀ p3:oq k7 (jF d->k7),p3<=pN->p3 ≠ ⊥ -> (∀ g∈M,∀ u∈p3,kU g u∈p3)->p3=pN:=by
    let P:kK->Prop:=fun n=>∃ U:oq k7 (jF d->k7),U<=Vm/\0 < n/\bZ k7 U=n /\ ∀ g∈M,∀ u∈U,kU g u∈U
    have hP:∃ n,P n:=by
      have:ox Vm:=ci.mpr LJ
      exact⟨bZ k7 Vm,Vm,nf,cY,rfl,fun g _ => It g⟩
    classical
    let QL:=Nat.find hP
    obtain⟨pN,sN,wr,zz,oF⟩:=Nat.find_spec hP
    have:ox pN:=da (zz ▸ wr)
    refine⟨pN,sN,(ci.mp inferInstance),oF,?_⟩;intro p3 U1 Mb PU;by_contra oN
    have:ox p3:=ci.mpr Mb
    have oz:bZ k7 p3 < QL:=by have:=dU (rm U1 oN);omega
    exact Nat.find_min hP oz ⟨p3,nA U1 sN,cY,rfl,PU⟩
  obtain⟨W,Py,Px,LI,LH⟩:=H7
  have:ox W:=ci.mpr Px
  let σ:M->bH k7 W:=fun g=>(kU g.1).restrict (LI g.1 g.2)
  have pe:∀ o6 pK:M,σ (o6*pK)=σ o6*σ pK:=fun o6 pK=>by apply bB;rintro⟨u,hu⟩;apply ac;change kU (o6.1*pK.1) u=kU o6.1 (kU pK.1 u);rw[nH];rfl
  have uP:σ 1=1:=by apply bB;rintro⟨u,hu⟩;apply ac;change kU 1 u=u;rw[qP];rfl
  have Et:σ ⟨ζ,xh⟩ = -1:=by apply bB;rintro⟨u,hu⟩;apply ac;have h0:kU ζ u+u=0:=dx.mp (Py hu);exact Cn h0
  let r4:K->bH k7 W:=fun x=>σ ⟨up x,uT x⟩
  let Eum:K->bH k7 W:=fun y=>σ ⟨um y,uU y⟩
  let Eh:Kˣ->bH k7 W:=fun a=>σ ⟨h a,x3 a⟩
  let Ew:Kˣ->bH k7 W:=fun b=>σ ⟨w b,pZ b⟩
  have A7:∀ x y,r4 (x+y)=r4 x*r4 y:=fun x y=>by simp only[r4,<-pe];congr 1;exact ac (mK x y)
  have yk:∀ x y,Eum (x+y)=Eum x*Eum y:=fun x y=>by simp only[Eum,<-pe];congr 1;exact ac (n5 x y)
  have xM:∀ E:bH k7 W,E^p=1->(E-1)^p=0:=by
    intro E hEp;have nT:yP E (-1:bH k7 W):=show E*(-1:bH k7 W)=(-1)*E by apply bB;intro w;simp
    have pT:E-1=E+(-1:bH k7 W):=lr E 1;rw[pT,nT.add_pow];have tx:i6 (p+1)=insert 0 (insert p (jj 0 p)):=by
      ext k;simp only[ib,db,iF]
      have:=hp.two_le;omega
    have DF:0≠p:=hp.ne_zero.symm;rw[tx,ch (by simp[DF]),ch (by simp)];have xV:∑ k∈jj 0 p,E^k*(-1:bH k7 W)^(p-k)*(p.choose k:bH k7 W)=0:=by
      refine aL fun k hk => ?_;obtain⟨KS,Sq⟩:=iF.mp hk;obtain⟨c,hc⟩:=hp.dvd_choose_self KS.ne' Sq;have h0:((p.choose k:kK):k7)=0:=by rw[hc,Nat.cast_mul,Qe,ky]
      have:(p.choose k:bH k7 W)=((p.choose k:kK):k7)•1 :=
        Nat.cast_smul_eq_nsmul k7 _ 1 |>.symm
      simp[this,h0]
    rw[xV,j2];have N7:(-1:bH k7 W)^p = -1:=by
      have:(-1:bH k7 W)=(-1:k7)•(1:bH k7 W) :=
        (neg_one_smul k7 (1:bH k7 W)).symm
      rw[this,smul_pow,pt,uB.neg_one_pow]
    simp only[pE,jT,eH,N7,fl,fS,jW,hEp,Nat.sub_self,Nat.choose_self];exact lY (1:bH k7 W)
  have za:∀ x,∃ k:kK,(r4 x-1)^k=0:=fun x=>⟨p,xM _ (by
    have:∀ k:kK,r4 x^k=σ ⟨up x^k,M.pow_mem (uT x) k⟩:=by
      intro k;induction k with
      | zero=>simp only[pE];exact uP.symm
      | succ k ih=>rw[lC,ih];exact (pe _ _).symm.trans (jI σ (ac (lC _ _).symm))
    rw[this p];exact (jI σ (ac (vN x))).trans uP)⟩
  have Eb:∀ y,∃ k:kK,(Eum y-1)^k=0:=fun y=>⟨p,xM _ (by
    have:∀ k:kK,Eum y^k=σ ⟨um y^k,M.pow_mem (uU y) k⟩:=by
      intro k;induction k with
      | zero=>simp only[pE];exact uP.symm
      | succ k ih=>rw[lC,ih];exact (pe _ _).symm.trans (jI σ (ac (lC _ _).symm))
    rw[this p];exact (jI σ (ac (zn y))).trans uP)⟩
  have zc:∀ x y,r4 x*r4 y=r4 y*r4 x:=fun x y=>by rw[<-A7,<-A7,k0]
  have Ec:∀ x y,Eum x*Eum y=Eum y*Eum x:=fun x y=>by rw[<-yk,<-yk,k0]
  let F:oq k7 W := ⨅ x:K,cs (r4 x-1)
  have PN:F ≠ ⊥ := by
    obtain⟨u,hu,AL⟩:=mA r4 zc za;intro Lz;apply hu
    have:u∈F:=et (fun x=>cs (r4 x-1)) |>.mpr fun x=>sub_eq_zero.mpr (AL x)
    rwa[Lz] at this
  have L5:∀ a:Kˣ,∀ u∈F,Eh a u∈F:=by
    intro a u hu;refine (et (fun x=>cs (r4 x-1))).mpr fun x => ?_;rw[dx,df,b0];have AT:up x*h a=h a*up (((a⁻¹:Kˣ):K)^2*x):=by
      have:=vk a (((a⁻¹:Kˣ):K)^2*x)
      have h1:(a:K)^2*(((a⁻¹:Kˣ):K)^2*x)=x:=by simp only[al];field_simp
      rw[h1] at this;rw[<-this];group
    have AL:r4 (((a⁻¹:Kˣ):K)^2*x) u=u:=oH (dx.mp ((et (fun x=>cs (r4 x-1))).mp hu _))
    have:r4 x (Eh a u)=Eh a (r4 (((a⁻¹:Kˣ):K)^2*x) u):=by change (r4 x*Eh a) u=(Eh a*r4 _) u;simp only[r4,Eh,<-pe];congr 2;exact ac AT
    rw[this,AL,lX]
  have xx:∀ a b:Kˣ,Eh a*Eh b=(if mz K o jK a b then (-1:k7) else 1)•Eh (a*b):=by
    intro a b
    have:Eh a*Eh b=σ ⟨(if mz K o jK a b then ζ else 1)*h (a*b),M.mul_mem (by cases mz K o jK a b;exact M.one_mem;exact xh) (x3 _)⟩:=by rw[<-pe];congr 1;exact ac (BU a b)
    rw[this];by_cases hb:mz K o jK a b=true
    · simp only[hb,↓reduceIte]
      have RF:(-1:k7)•Eh (a*b) = -Eh (a*b):=neg_one_smul k7 (Eh (a*b));change σ (⟨ζ,xh⟩*⟨h (a*b),x3 _⟩)=(-1:k7)•Eh (a*b);rw[RF,pe,Et];apply bB;intro w;rfl
    · simp only[f4] at hb
      simp only[hb,bg,↓reduceIte,nz];congr 1;exact ac (jT _)
  have Gu:∀ a b:Kˣ,Eh a*Eh b=Eh b*Eh a:=by intro a b;rw[xx,xx,qc,kq a b]
  have:ox F:=ci.mpr PN
  let Th:Kˣ->bH k7 F:=fun a=>(Eh a).restrict (L5 a)
  have Gi:∀ a b,Th a*Th b=Th b*Th a:=fun a b=>by apply bB;rintro⟨u,hu⟩;apply ac;exact ki (jI DFunLike.coe (Gu a b)) u
  obtain⟨⟨v,hvF⟩,χ,EK,G3⟩:=pH (L:=k7) (W:=F) Th Gi;have Aq:v≠0:=fun h0=>EK (ac h0);have IV:∀ x:K,r4 x v=v:=fun x=>oH (dx.mp ((et (fun x=>cs (r4 x-1))).mp hvF x));have EL:∀ a:Kˣ,Eh a v=χ a•v:=fun a=>jI aI (G3 a);have JG:∀ a:Kˣ,χ a≠0:=by
    intro a h0;have oF:Eh a⁻¹ (Eh a v)=((if mz K o jK a⁻¹ a then (-1:k7) else 1)•Eh 1) v:=by change (Eh a⁻¹*Eh a) v = _;rw[xx,o8]
    have h1:Eh 1=1:=by have Ei:(⟨h 1,x3 1⟩:M)=1:=ac (show h 1=1 by rw[hh,j1]);exact (jI σ Ei).trans uP
    rw[EL,h0,r7,m0,h1,dK,b0] at oF;have zw:(if mz K o jK a⁻¹ a then (-1:k7) else 1)≠0:=by cases mz K o jK a⁻¹ a<;>simp
    exact (smul_eq_zero.mp oF.symm).elim zw Aq
  have G2:∀ a b:Kˣ,χ a*χ b=(if mz K o jK a b then (-1:k7) else 1)*χ (a*b):=by
    intro a b;have h1:(Eh a*Eh b) v=(χ a*χ b)•v:=by simp[aJ,EL,oo,kq]
    rw[xx,dK,EL,oo] at h1;exact sS k7 Aq h1.symm
  let vm:W:=Ew 1 v
  let t6:Kˣ->k7:=fun a=>χ a⁻¹
  have vK:∀ a,t6 a≠0:=fun a=>JG a⁻¹;have DQ:∀ a b:Kˣ,mz K o jK a⁻¹ b⁻¹=mz K o jK a b:=fun a b=>by
    have ha:a⁻¹=a*(a⁻¹)^2:=by rw[sq,<-jC,j1,jT]
    have hb:b⁻¹=b*(b⁻¹)^2:=by rw[sq,<-jC,j1,jT]
    rw[ha,hb,nS K kf,pB K kf,ba,mr K kf,nR K kf,ba]
  have uq:∀ a b:Kˣ,t6 (a*b)=(if mz K o jK a b then (-1:k7) else 1)*t6 a*t6 b:=by
    intro a b;have hc:=G2 a⁻¹ b⁻¹;have nO:a⁻¹*b⁻¹=(a*b)⁻¹:=by rw[l8,kq]
    rw[nO,DQ] at hc;have uW:(if mz K o jK a b then (-1:k7) else 1)*(if mz K o jK a b then (-1:k7) else 1)=1:=by cases mz K o jK a b<;>simp
    dsimp only[t6];set s:k7:=if mz K o jK a b then -1 else 1;have yu:s*s=1:=uW;have F6:χ a⁻¹ * χ b⁻¹=s*χ (a*b)⁻¹:=hc
    calc χ (a*b)⁻¹=(s*s)*χ (a*b)⁻¹:=by rw[yu,jT]
      _ = s*(s*χ (a*b)⁻¹):=by ring
      _ = s*(χ a⁻¹ * χ b⁻¹):=by rw[<-F6]
      _ = s*χ a⁻¹ * χ b⁻¹:=by ring
  have Nb:∀ a:Kˣ,Eh a vm=t6 a•vm:=by
    intro a;have AT:h a*w 1=w 1*h a⁻¹:=by have:=sz a;rw[<-this];group
    calc Eh a (Ew 1 v)=(Eh a*Ew 1) v:=rfl
      _ = (Ew 1*Eh a⁻¹) v:=by simp only[Eh,Ew,<-pe];congr 2;exact ac AT
      _ = Ew 1 (χ a⁻¹ • v):=by rw[aJ,EL]
      _ = t6 a•vm:=p5 _ _ _
  have PO:∀ b:Kˣ,Ew b v=t6 b•vm:=by
    intro b
    have:w b=h b*w 1:=by rw[hh];group
    have he:Ew b=Eh b*Ew 1:=by simp only[Ew,Eh,<-pe];congr 1;exact ac this
    rw[he,aJ,Nb]
  let r3:K->bH k7 (jb k7 W):=fun x=>(r4 x).dualMap
  have BZ:∀ x y,r3 x*r3 y=r3 y*r3 x:=by intro x y;ext f w;exact jI f (bU (zc y x) w)
  have BY:∀ x,∃ k:kK,(r3 x-1)^k=0:=by
    intro x;obtain⟨k,hk⟩:=za x;refine⟨k,?_⟩;ext f w;have SO:∀ r:kK,∀ g:jb k7 W,(((r3 x-1)^r) g) w=g (((r4 x-1)^r) w):=by
      intro r;induction r with
      | zero=>intro g;rfl
      | succ r ihr =>
        intro g;rw[lC,aJ,ihr];change g ((r4 x) (((r4 x-1)^r) w))-g (((r4 x-1)^r) w) = _;rw[<-sh];exact jI g (by rw[ve,aJ,df,b0])
    rw[SO k f,hk,fc,m0];rfl
  obtain⟨ℓ,hℓ_ne,hℓ_fix⟩:=mA r3 BZ BY;have hℓ_up:∀(x:K) (u:W),ℓ (r4 x u) = ℓ u:=fun x u=>bU (hℓ_fix x) u;let Λ:K->k7:=fun y => ℓ (Eum y v)
  have EA:∀(y:K) (hy:y≠0),Λ y=t6 (ag (-y⁻¹) (neg_ne_zero.mpr (me hy))) * ℓ vm:=by
    intro y hy;let b:Kˣ:=ag (-y⁻¹) (neg_ne_zero.mpr (me hy))
    have hby:-(b:K)⁻¹=y:=by simp[b]
    have hwb:Ew b v=r4 (b:K) (Eum y v):=by
      have:w b=up (b:K)*um y*up (b:K):=by rw[hw,hby]
      have he:Ew b=r4 (b:K)*Eum y*r4 (b:K):=by simp only[Ew,r4,Eum,<-pe];congr 1;exact ac this
      rw[he,aJ,IV,aJ]
    calc Λ y = ℓ (r4 (b:K) (Eum y v)):=(hℓ_up (b:K) _).symm
      _ = ℓ (Ew b v):=by rw[<-hwb]
      _ = ℓ (t6 b•vm):=by rw[PO]
      _ = t6 b * ℓ vm:=by simp
  let m:=bZ k7 W
  have BQ:0 < m:=cY;have MQ:∀(x:K) (hs:jF m->K),lo Λ m x hs=0:=by
    intro x hs;have Fr:lo Λ m x hs = ℓ (lo (fun y=>Eum y v) m x hs):=by simp only[lo,Λ,map_sum,map_zsmul]
    rw[Fr,v4 Eum yk,pk Eum Ec Eb m rfl hs,fc,m0]
  have hℓ_vm : ℓ vm≠0:=by
    intro h0;have Ah:∀ y:K,y≠0 -> Λ y=0:=fun y hy=>by rw[EA y hy,h0,jV]
    have QY:Λ 0=0:=by
      have Ib:=MQ 0 (fun r:jF m=>((o ^ (r.val+1):Kˣ):K));simp only[lo,kv] at Ib;rw[ap ∅] at Ib
      · simp only[eN,eH,ei] at Ib
        rcases Int.units_eq_one_or ⟨(-1:jP)^m,(-1:jP)^m,by
            rw[<-sg];simp,by rw[<-sg];simp⟩ with h1 | Mq
        · have:(-1:jP)^m=1:=jI cG h1;simpa[this] using Ib
        · have:(-1:jP)^m = -1:=jI cG Mq;simpa[this] using Ib
      · intro S _ LO
        suffices Ho:∑ i∈S,((o ^ (i.val+1):Kˣ):K)≠0 by rw[Ah _ Ho,r8]
        let nW:=S.min' (Finset.nonempty_iff_ne_empty.mpr LO)
        have FB:nW∈S:=Finset.min'_mem S _;rw[<-bf _ _ FB]
        have HR:jB K (∑ i∈S.erase nW,((o ^ (i.val+1):Kˣ):K)) <
            jB K ((o ^ (nW.val+1):Kˣ):K):=by
          by_cases he:(S.erase nW).Nonempty
          · have zp:∀(T:ld (jF m)) (hT:T.Nonempty) (fn:jF m->K),jB K (∑ i∈T,fn i)<=T.sup' hT (fun i=>jB K (fn i)):=by
             intro T;induction T using cF with
             | empty=>intro hT;exact lV rfl hT.ne_empty
             | insert c T hc ihT =>
              intro _ fn;rw[ch hc];by_cases Tw:T.Nonempty
              · exact nA (dw _ _ _) (yq (Finset.le_sup' (fun i=>jB K (fn i)) (cW c T)) (nA (ihT Tw fn) (Finset.sup'_mono _ (Finset.subset_insert c T) Tw)))
              · simp[d8.mp Tw]
            refine mb (zp _ he _) ?_
            obtain⟨j,hj,KH⟩:=(S.erase nW).exists_max_image
             (fun i=>jB K ((o ^ (i.val+1):Kˣ):K)) he
            refine mb (Finset.sup'_le he _ fun i hi=>KH i hi) ?_;have hjS:j∈S:=gv hj;have N8:j≠nW:=Finset.ne_of_mem_erase hj;have Sh:nW.val < j.val:=rm (Finset.min'_le S j hjS) (fd N8.symm);rw[o4 K];simp[jK];omega
          · rw[d8.mp he,ei,m0,zero_lt_iff]
            exact (e8 (jB K)).mpr (o ^ (nW.val+1)).ne_zero
        intro Ps;have hv:=fx (jB K) HR;rw[Ps,m0] at hv;exact (o ^ (nW.val+1)).ne_zero ((Valuation.zero_iff (jB K)).mp hv.symm)
      · intro h;exact lV (ae ∅) h
    have Hd:∀ y:K,Λ y=0:=fun y=>by by_cases hy:y=0;exact hy ▸ QY;exact Ah y hy
    have hℓ_orb:∀ g:M,ℓ (σ g v)=0:=by
      intro g;obtain⟨e,x,y,a,z,hg⟩:=zE g.1 g.2;have H4:σ g=(if e then (-1:k7) else 1)•(r4 x*Eum y*Eh a*r4 z):=by
        cases e
        · simp only[bg,↓reduceIte,jT] at hg
          simp only[bg,↓reduceIte,nz,r4,Eum,Eh,<-pe];congr 1;exact ac hg
        · simp only[↓reduceIte] at hg
          simp only[↓reduceIte]
          have:g=⟨ζ,xh⟩*(⟨up x,uT x⟩*⟨um y,uU y⟩*⟨h a,x3 a⟩*⟨up z,uT z⟩) :=
            ac (show g.1=ζ*(up x*um y*h a*up z) by simpa[jC] using hg)
          rw[this,pe,Et];simp only[r4,Eum,Eh,<-pe];apply bB;intro w;simp
      rw[H4,dK,p5,aJ,IV,aJ,EL,p5,p5,aJ,hℓ_up];change (if e then (-1:k7) else 1)•(χ a • Λ y)=0;rw[Hd y,r8,r8]
    have hℓ_zero:∀ u:W,ℓ u=0:=by
      let S:oq k7 W:=fQ k7 (bR (fun g:M=>σ g v))
      let Orb:oq k7 (jF d->k7):=S.map W.subtype
      have Ix:Orb<=W:=Submodule.map_subtype_le W S;have h1v:(σ 1) v=v:=by rw[uP];rfl
      have Iw:Orb ≠ ⊥ := fun hb=>Aq (ac
        ((fr k7).mp (hb ▸ (⟨v,gl ⟨1,h1v⟩,rfl⟩:v.1∈Orb))))
      have Cd:∀(g:M) {w':W},w'∈S->(σ g) w'∈S:=fun g {w'} M8=>by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ M8
        · rintro _ ⟨g',rfl⟩
          have hm:(σ g) ((σ g') v)=(σ (g*g')) v:=by rw[pe];rfl
          exact hm ▸ gl ⟨g*g',rfl⟩
        · rw[m0];exact S.zero_mem
        · intro a b _ _ ha hb;rw[ub];exact S.add_mem ha hb
        · intro c a _ ha;rw[p5];exact S.smul_mem c ha
      have Gn:∀ g∈M,∀ u∈Orb,kU g u∈Orb:=by rintro g hg _ ⟨w',M8,rfl⟩;exact⟨(σ ⟨g,hg⟩) w',Cd ⟨g,hg⟩ M8,rfl⟩
      have Iy:Orb=W:=LH Orb Ix Iw Gn;have LP:S<=cs ℓ := Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩;exact hℓ_orb g);intro u;obtain⟨w',M8,OW⟩:u.1∈Orb:=Iy.symm ▸ u.2;exact (show w'=u from ac OW) ▸ LP M8
    exact hℓ_ne (bB hℓ_zero)
  let mD:K->k7:=fun y=>Λ y*(ℓ vm)⁻¹
  have s6:∀(y:K) (hy:y≠0),mD y=t6 (ag (-y⁻¹) (neg_ne_zero.mpr (me hy))):=fun y hy=>by simp[mD,EA y hy,Em hℓ_vm]
  have zj:∀(x:K) (hs:jF m->K),lo mD m x hs=0:=by
    intro x hs
    have:lo mD m x hs=lo Λ m x hs*(ℓ vm)⁻¹:=by simp only[lo,mD,dq,zsmul_eq_mul,jC]
    rw[this,MQ,ky]
  exact tY K kf o jK QC t6 vK uq mD s6 BQ zj
end S4
theorem u5
  (K:Type u) [nQ K][mh K][jO K][kz K]
  (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1)
  {G:Type*}[oI G] (ζ:G) (pY:ζ≠1) (sK:ζ ^ 2=1)
  (q1:∀ g:G,ζ*g=g*ζ)
  (up um:K->G)
  (mK:∀ x y,up (x+y)=up x*up y)
  (n5:∀ x y,um (x+y)=um x*um y)
  (BB:up 1≠1)
  (w:Kˣ->G) (hw:∀ b:Kˣ,w b=up (b:K)*um (-(b:K)⁻¹)*up (b:K))
  (h:Kˣ->G) (hh:∀ a:Kˣ,h a=w a*(w 1)⁻¹)
  (BU:∀ a b:Kˣ,h a*h b=(if mz K o jK a b then ζ else 1)*h (a*b))
  (vk:∀(a:Kˣ) (x:K),h a*up x*(h a)⁻¹=up ((a:K)^2*x))
  (sz:∀ a:Kˣ,(w 1)⁻¹*h a*w 1=h a⁻¹)
  (zE:∀ g∈aV ({ζ} ∪ bR up ∪ bR um),∃(e:Bool) (x y:K) (a:Kˣ) (z:K),g=(if e then ζ else 1)*up x*um y*h a*up z)
  (L:Type v) [nQ L] (d:kK)
  (ρ:G →* ad (jF d) L) :
  ¬bG ρ:=by
 intro wx;let GU:L →+* vf L:=Mi L (vf L)
 refine qX K kf o jK ζ pY sK q1 up um mK n5
  BB w hw h hh BU vk sz zE (vf L) d
  ((gH (n:=jF d) GU).comp ρ) ?_
 intro o6 pK hg;apply wx;apply aP;ext i j;exact GU.injective (jI (fun M:ad (jF d) (vf L)=>M.1 i j) hg)
lemma ru (K:Type u) [nQ K] (kf:2 < jY K):(2:K)≠0:=by
 intro h2;have AP:jY K∣2:=by simpa using (ringChar.spec K 2).mp h2
 have sN:=eo (by omega) AP;omega
lemma oW (K:Type u) [nQ K][mh K][jO K][kz K] (kf:2 < jY K):(2 : 𝓀[K])≠0:=by exact (pw K kf).1
lemma yB (K:Type u) [nQ K][mh K][jO K][kz K]{ln l9:Kˣ} (h₁:jU K ln=0) (h₂:jU K l9=0) :
  jJ K (show jU K (ln*l9)=0 by rw[kT K,h₁,h₂,j2]) =
   jJ K h₁*jJ K h₂:=by
 have Mq:(ln:K) ∈ 𝒪[K]:=(fW _ _).mpr (le_of_eq ((kM K ln).mpr h₁));have Qi:(l9:K) ∈ 𝒪[K]:=(fW _ _).mpr (le_of_eq ((kM K l9).mpr h₂));ext;exact jM (ai 𝒪[K]) ⟨(ln:K),Mq⟩ ⟨(l9:K),Qi⟩
lemma mG (K:Type u) [nQ K][mh K][jO K][kz K] (x : 𝓀[K]ˣ):kd K x=false↔lJ x:=by simp[kd]
end Q1
namespace Q3
universe u
open scoped Matrix
lemma qf {G Mp:Type*}[oI G][oI Mp]
  (Ω:QJ G) (qW:∀ g,g∈Ω -> Mp)
  {ι:Type*} (n0:ι -> G) (ql:ι -> Mp)
  (u7:aV (bR n0) = ⊤)
  (oF:∀(i:ι) (g:G) (hg:g∈Ω) (rX:n0 i*g∈Ω),qW (n0 i*g) rX=ql i*qW g hg)
  (LD:∀(l:oe G),∃ y:G,∀ g∈l,g*y∈Ω)
  (vL:∀(g:G) (hg:g∈Ω),(g,qW g hg)∈aV (bR (fun i=>(n0 i,ql i)))) :
  ∃ s:G →* Mp,(∀ i:ι,s (n0 i)=ql i)/\(∀(g:G) (hg:g∈Ω),s g=qW g hg):=by
 let R:pF (G×Mp):=aV (bR (fun i=>(n0 i,ql i)))
 have EH:∀ p∈R,∃ w:oe (ι × Bool),p=(w.map (fun q=>if q.2 then (n0 q.1,ql q.1) else (n0 q.1,ql q.1)⁻¹)).prod:=by
  intro p hp
  induction hp using bC with
  | mem _ hm =>
    rcases hm with ⟨i,rfl⟩;exact⟨[(i,true)],by simp⟩
  | one=>exact⟨[],by simp⟩
  | mul _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨JA,rfl⟩;rcases ih2 with ⟨Jz,rfl⟩;exact⟨JA ++ Jz,by rw[dF,en]⟩
  | inv _ _ ih =>
    rcases ih with ⟨w,rfl⟩;refine⟨w.reverse.map (fun q=>(q.1,!q.2)),?_⟩
    have RR:∀ u:oe (ι × Bool),(u.map (fun q=>if q.2 then (n0 q.1,ql q.1) else (n0 q.1,ql q.1)⁻¹)).prod⁻¹ =
       ((u.reverse.map (fun q=>(q.1,!q.2))).map
        (fun q=>if q.2 then (n0 q.1,ql q.1) else (n0 q.1,ql q.1)⁻¹)).prod:=by
      intro u;induction u with
      | nil=>simp
      | cons q u ihu =>
       rw[a7,aU,l8,ihu,ij,dF,dF,en];rcases q with ⟨i,b⟩;cases b<;>simp
    exact RR w
 let oK:ι × Bool->G:=fun q=>if q.2 then n0 q.1 else (n0 q.1)⁻¹
 let yQ:ι × Bool->Mp:=fun q=>if q.2 then ql q.1 else (ql q.1)⁻¹
 let z7:oe (ι × Bool)->oe G:=fun w=>1 :: w.tails.map fun t=>(t.map oK).prod
 have Dv:∀ w,(1:G)∈z7 w:=fun _ => cn;have BD:∀(w:oe (ι × Bool)) (y:G) (n9:∀ t∈w.tails,(t.map oK).prod*y∈Ω) (hy:y∈Ω) (Dj:(w.map oK).prod*y∈Ω),qW ((w.map oK).prod*y) Dj=(w.map yQ).prod*qW y hy:=by
  intro w;induction w with
  | nil =>
    intro y _ hy Dj;simp only[jh,jd,jT]
  | cons q w ih =>
    intro y n9 hy Dj;have Jm : ∀ t∈w.tails,(t.map oK).prod*y∈Ω:=fun t ht=>n9 t (bM _ ht);have xV:(w.map oK).prod*y∈Ω:=Jm w (by cases w<;>exact cn)
    have NT:=ih y Jm hy xV;simp only[a7,aU];rcases q with ⟨i,b⟩;cases b
    · dsimp only[oK,yQ]
      simp only[bg];have h1:(n0 i)⁻¹*(w.map oK).prod*y∈Ω:=by simpa[oK,jC] using Dj
      have nu:n0 i*((n0 i)⁻¹*(w.map oK).prod*y)∈Ω:=by simpa[jC] using xV
      have sC:=oF i ((n0 i)⁻¹*(w.map oK).prod*y) h1 nu;have K6:qW (n0 i*((n0 i)⁻¹*(w.map oK).prod*y)) nu=qW ((w.map oK).prod*y) xV:=by congr 1;group
      have K5:qW (((n0 i)⁻¹*(w.map oK).prod)*y) Dj=qW ((n0 i)⁻¹*(w.map oK).prod*y) h1:=rfl;rw[K6,NT] at sC;exact K5.trans ((eq_inv_mul_of_mul_eq sC.symm).trans (jC _ _ _).symm)
    · dsimp only[oK,yQ]
      simp only[rn];have nu:n0 i*((w.map oK).prod*y)∈Ω:=by simpa[oK,jC] using Dj
      have sC:=oF i ((w.map oK).prod*y) xV nu;have mT:qW ((n0 i*(w.map oK).prod)*y) Dj=qW (n0 i*((w.map oK).prod*y)) nu:=by congr 1;group
      rw[mT,sC,NT,jC]
 have w5:∀ m:Mp,((1:G),m)∈R->m=1:=by
  intro m hm;obtain⟨w,hw⟩:=EH (1,m) hm;have BV:(w.map oK).prod=1:=by
    have h1:=jI Prod.fst hw
    have hmf:∀ u:oe (ι × Bool),((u.map fun q:ι × Bool=>if q.2 then (n0 q.1,ql q.1) else (n0 q.1,ql q.1)⁻¹).prod).1 =
        (u.map oK).prod:=fun u=>by
      induction u with
      | nil=>rfl
      | cons q u ih =>
       rcases q with ⟨i,b⟩;cases b <;>
        rw[a7,aU,Prod.fst_mul,ih,a7,aU];congr 1;simp[oK]
    exact (h1.trans (hmf w)).symm
  have Ki:(w.map yQ).prod=m:=by
    have h1:=jI i5 hw
    have hms:∀ u:oe (ι × Bool),((u.map fun q:ι × Bool=>if q.2 then (n0 q.1,ql q.1) else (n0 q.1,ql q.1)⁻¹).prod).2 =
        (u.map yQ).prod:=fun u=>by
      induction u with
      | nil=>rfl
      | cons q u ih =>
       rcases q with ⟨i,b⟩;cases b <;>
        rw[a7,aU,Prod.snd_mul,ih,a7,aU];congr 1;simp[yQ]
    exact (h1.trans (hms w)).symm
  obtain⟨y,ED⟩:=LD (z7 w);have hy:y∈Ω:=by simpa using ED 1 (Dv w)
  have Dj:(w.map oK).prod*y∈Ω:=by simpa[BV] using hy
  have FO:=BD w y
    (fun t ht=>ED _ (bM 1 (cH.mpr ⟨t,ht,rfl⟩))) hy Dj
  have mT:qW ((w.map oK).prod*y) Dj=qW y hy:=by congr 1;rw[BV,jT]
  rw[mT,Ki] at FO;exact o7 (FO.symm.trans (jT _).symm)
 have km:∀ g:G,∃ m:Mp,(g,m)∈R:=by
  intro g;have hg:g∈aV (bR n0):=u7.symm ▸ dN g
  induction hg using bC with
  | mem _ hm=>rcases hm with ⟨i,rfl⟩;exact⟨ql i,aC ⟨i,rfl⟩⟩
  | one=>exact⟨1,R.one_mem⟩
  | mul _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨Ab,h1⟩;rcases ih2 with ⟨Aa,h2⟩;exact⟨Ab*Aa,R.mul_mem h1 h2⟩
  | inv _ _ ih=>rcases ih with ⟨m,hm⟩;exact⟨m⁻¹,R.inv_mem hm⟩
 have CC:∀{g:G}{Ab Aa:Mp},(g,Ab)∈R->(g,Aa)∈R->Ab=Aa:=by
  intro g Ab Aa h1 h2;have o0:((1:G),Ab*Aa⁻¹)∈R:=by
    simpa using R.mul_mem (R.inv_mem h2) h1|>fun _ => by
      have:=R.mul_mem h1 (R.inv_mem h2)
      have hp:(g,Ab)*(g,Aa)⁻¹=(g*g⁻¹,Ab*Aa⁻¹):=rfl;rw[hp,j1] at this;exact this
  exact nc (w5 _ o0)
 let s:G →* Mp :=
  { toFun:=fun g=>(km g).choose
    map_one':=CC (km 1).choose_spec R.one_mem
    map_mul':=fun a b=>CC (km (a*b)).choose_spec
      (R.mul_mem (km a).choose_spec (km b).choose_spec)}
 exact⟨s,fun i=>CC (km (n0 i)).choose_spec (aC ⟨i,rfl⟩),fun g hg=>CC (km g).choose_spec (vL g hg)⟩
lemma nV {G Mp:Type*}[oI G][jO G]
  [k1 G][oI Mp][jO Mp][k1 Mp]
  (s:G →* Mp) {Ω:QJ G} (hΩ_open:Cp Ω) (hΩ_ne:Ω.Nonempty)
  (AQ:GI s Ω):jH s:=by
 obtain⟨kW,Cx⟩:=hΩ_ne;rw[od];intro nb;have Fq:nb*(nb⁻¹*kW)∈Ω:=by simpa using Cx
 have yf:ContinuousAt (fun g:G=>s (g*(nb⁻¹*kW))*(s (nb⁻¹*kW))⁻¹) nb:=(jv (g:=s) (f:=fun g:G=>g*(nb⁻¹*kW)) (AQ.continuousAt (hΩ_open.mem_nhds Fq)) (continuous_id.mul j6).continuousAt).mul continuousAt_const;exact yf.congr (i0 fun g=>by simp[jM,jC])
theorem uj {K:Type u}[nQ K]{Mp:Type*}[oI Mp]
  (ζ:Mp) (pY:ζ≠1) (sK:ζ ^ 2=1) (q1:∀ g:Mp,ζ*g=g*ζ)
  (up um:K->Mp)
  (mK:∀ x y,up (x+y)=up x*up y)
  (n5:∀ x y,um (x+y)=um x*um y)
  (w:Kˣ->Mp) (hw:∀ a:Kˣ,w a=up (a:K)*um (-(a:K)⁻¹)*up (a:K))
  (wl:∀ a:Kˣ,w a=um (-(a:K)⁻¹)*up (a:K)*um (-(a:K)⁻¹))
  (Aj:∀(a:Kˣ) (x:K),w a*up x*(w a)⁻¹=um (-((a⁻¹:Kˣ):K)^2*x))
  (vi:∀(a:Kˣ) (y:K),w a*um y*(w a)⁻¹=up (-(a:K)^2*y))
  (HQ:∀(a:Kˣ) (ha:(1-(a:K))≠0) (z:Kˣ),
   let t:Kˣ:=ag (1-(a:K)) ha
   w (-a*z*t⁻¹)*w (z*t⁻¹)=w z*w (-z*a⁻¹))
  (h:Kˣ->Mp) (hh:∀ a:Kˣ,h a=w a*(w 1)⁻¹)
  (DT:∀ a b:Kˣ,∃ e:Bool,h a*h b=(if e then ζ else 1)*h (a*b)) :
  ∃ c:Kˣ->Kˣ->Bool,(∀ a b,h a*h b=(if c a b then ζ else 1)*h (a*b))/\(∀ a x,h a*up x*(h a)⁻¹=up ((a:K)^2*x))/\(∀ a y,h a*um y*(h a)⁻¹=um (((a⁻¹:Kˣ):K)^2*y))/\(∀ a,(w 1)⁻¹*h a*w 1=h a⁻¹)/\(∀ x,c 1 x=false)/\(∀ x,c x 1=false)/\(∀ x y z,bne (c x y) (c (x*y) z)=bne (c y z) (c x (y*z)))/\(∀ x y,c x y=c y⁻¹ x)/\(∀ x y,c x y=c x (-x*y))/\(∀(x:Kˣ) (hx:(1-(x:K))≠0) (y:Kˣ),c x y=c x (ag (1-(x:K)) hx*y))/\(∀ a b,c (a^2) b=bne (c a b) (c b a))/\(∀ a b d,c (a^2) (b*d)=bne (c (a^2) b) (c (a^2) d)):=by
 let zB:Bool->Mp:=fun e=>if e then ζ else 1
 have vM:∀ e g,zB e*g=g*zB e:=fun e g=>by cases e;simp[zB];exact q1 g
 have sw:∀ v6 v5,zB v6*zB v5=zB (bne v6 v5):=fun v6 v5=>by cases v6 <;> cases v5 <;> simp[zB,<-sq,sK]
 have pn:∀{v6 v5} (g:Mp),zB v6*g=zB v5*g->v6=v5:=by intro v6 v5 g h0;have he:=o7 h0;cases v6 <;> cases v5 <;> simp[zB,pY,pY.symm] at he ⊢
 have yD:up 0=1:=mo ((mK 0 0).symm.trans (by rw[j2,jW]));have Dq:um 0=1:=mo ((n5 0 0).symm.trans (by rw[j2,jW]));have Hm:∀ x,(up x)⁻¹=up (-x):=fun x=>kQ (by rw[<-mK,lO,yD]);have Hn:∀ y,(um y)⁻¹=um (-y):=fun y=>kQ (by rw[<-n5,lO,Dq]);have tt:∀ a:Kˣ,(w a)⁻¹=w (-a):=fun a=>by rw[hw a,l8,l8,Hm,Hn,hw (-a)];simp[bd,jC]
 have uQ:∀ a b:Kˣ,w a*w b*(w a)⁻¹=w (a^2*b⁻¹):=fun a b=>by
  have Tg:∀ g x y z:Mp,g*(x*y*z)*g⁻¹=(g*x*g⁻¹)*(g*y*g⁻¹)*(g*z*g⁻¹):=fun _ _ _ _ => by group
  have wD:=a.ne_zero;have Mz:=b.ne_zero;have e1:-((a⁻¹:Kˣ):K)^2*(b:K) = -(((a^2*b⁻¹:Kˣ):K))⁻¹:=by simp only[aN,bT,al];field_simp
  have e2:-(a:K)^2 * -(b:K)⁻¹=((a^2*b⁻¹:Kˣ):K):=by simp only[aN,bT,al];field_simp
  rw[hw b,Tg,Aj,vi,e1,e2,<-wl (a^2*b⁻¹)]
 have Ei:h 1=1:=by rw[hh,j1]
 have JV:(w 1*w 1)⁻¹=h (-1):=by rw[l8,hh (-1),tt 1]
 have vk:∀(a:Kˣ) (x:K),h a*up x*(h a)⁻¹=up ((a:K)^2*x):=fun a x=>by
  have h1:(w 1)⁻¹*up x*w 1=um (-x):=by have:=Aj (-1) x;rw[<-tt 1,ny] at this;simpa using this
  calc h a*up x*(h a)⁻¹=w a*((w 1)⁻¹*up x*w 1)*(w a)⁻¹:=by rw[hh];group
    _ = up ((a:K)^2*x):=by rw[h1,vi];congr 1;ring
 have FH:∀(a:Kˣ) (y:K),h a*um y*(h a)⁻¹=um (((a⁻¹:Kˣ):K)^2*y):=fun a y=>by
  have h1:(w 1)⁻¹*um y*w 1=up (-y):=by have:=vi (-1) y;rw[<-tt 1,ny] at this;simpa using this
  calc h a*um y*(h a)⁻¹=w a*((w 1)⁻¹*um y*w 1)*(w a)⁻¹:=by rw[hh];group
    _ = um (((a⁻¹:Kˣ):K)^2*y):=by rw[h1,Aj];congr 1;ring
 have An:∀ a:Kˣ,w 1*h a*(w 1)⁻¹=h a⁻¹:=fun a=>by
  have h1:=uQ 1 a;simp only[pt,jT] at h1
  calc w 1*h a*(w 1)⁻¹=(w 1*w a*(w 1)⁻¹)*(w 1)⁻¹:=by rw[hh];group
    _ = h a⁻¹:=by rw[h1,hh]
 have sz:∀ a:Kˣ,(w 1)⁻¹*h a*w 1=h a⁻¹:=fun a=>by
  have:=An a⁻¹;rw[ny] at this
  calc (w 1)⁻¹*h a*w 1=(w 1)⁻¹*(w 1*h a⁻¹*(w 1)⁻¹)*w 1:=by rw[this]
    _ = h a⁻¹:=by group
 have yZ:∀ a b:Kˣ,h a*w b*(h a)⁻¹=w (a^2*b):=fun a b=>by
  have h1:(w 1)⁻¹*w b*w 1=w b⁻¹:=by have:=uQ (-1) b;simp only[even_two.neg_one_pow,jT] at this;rwa[<-tt 1,ny] at this
  calc h a*w b*(h a)⁻¹=w a*((w 1)⁻¹*w b*w 1)*(w a)⁻¹:=by rw[hh];group
    _ = w (a^2*b):=by rw[h1,uQ,ny]
 choose c hc using DT
 change ∀ a b,h a*h b=zB (c a b)*h (a*b) at hc;have vv:∀ x,c 1 x=false:=fun x=>pn (h x) (by simpa[Ei,zB] using (hc 1 x).symm);have vY:∀ x,c x 1=false:=fun x=>pn (h x) (by simpa[Ei,zB] using (hc x 1).symm);have tF:∀ x y z,bne (c x y) (c (x*y) z)=bne (c y z) (c x (y*z)):=fun x y z=>by
  have hL:h x*h y*h z=zB (bne (c x y) (c (x*y) z))*h (x*y*z):=by rw[hc x y,jC,hc (x*y) z,<-jC,sw]
  have hR:h x*(h y*h z)=zB (bne (c y z) (c x (y*z)))*h (x*y*z):=by rw[hc y z,<-jC,<-vM (c y z) (h x),jC,hc x (y*z),<-jC,sw,jC x y z]
  exact pn _ (hL.symm.trans ((jC _ _ _).trans hR))
 have hW:∀ u v:Kˣ,w u*w v*(w 1*w 1)⁻¹=zB (c u v⁻¹)*h (u*v⁻¹):=fun u v=>by
  have P9:w u=h u*w 1:=by rw[hh];group
  have hwv:w v=h v*w 1:=by rw[hh];group
  calc w u*w v*(w 1*w 1)⁻¹=h u*(w 1*h v*(w 1)⁻¹):=by rw[P9,hwv];group
    _ = zB (c u v⁻¹)*h (u*v⁻¹):=by rw[An,hc u v⁻¹]
 have A1:∀ ln qy l9 qj:Kˣ,ln*qy⁻¹=l9*qj⁻¹ -> w ln*w qy=w l9*w qj->c ln qy⁻¹=c l9 qj⁻¹:=fun ln qy l9 qj Ri IU=>by have mT:=jI (· * (w 1*w 1)⁻¹) IU;rw[hW ln qy,hW l9 qj,Ri] at mT;exact pn _ mT
 have LL:∀ a b,c a⁻¹ b⁻¹=c a b:=fun a b=>by
  have h1:(w 1)⁻¹*(h a*h b)*w 1=zB (c a⁻¹ b⁻¹)*h (a*b)⁻¹:=by
   rw[show (w 1)⁻¹*(h a*h b)*w 1=((w 1)⁻¹*h a*w 1)*((w 1)⁻¹*h b*w 1) by group,
    sz,sz,hc a⁻¹ b⁻¹,show a⁻¹*b⁻¹=(a*b)⁻¹ by rw[l8,kq]]
  have h2:(w 1)⁻¹*(h a*h b)*w 1=zB (c a b)*h (a*b)⁻¹:=by rw[hc a b,<-jC,<-vM (c a b) (w 1)⁻¹,jC,<-sz];simp[jC]
  exact pn _ (h1.symm.trans h2)
 have UQ:∀ x u:Kˣ,c x u=c (x^2*u) x⁻¹:=fun x u=>by
  have mT:w x*w u⁻¹=w (x^2*u)*w x:=by have:=uQ x u⁻¹;rw[ny] at this;rw[<-this];group
  simpa using A1 x u⁻¹ (x^2*u) x
   (by rw[ny,sq];simp[nK,kq]) mT
 have CZ:∀ a b:Kˣ,c b (a^2)=bne (c a b) (c b a):=fun a b=>by
  have h1:h a*h b*(h a)⁻¹=zB (bne (c a b) (c b a))*h b:=by
   have nO:h a*h b=zB (bne (c a b) (c b a))*(h b*h a):=by rw[hc a b,hc b a,kq b a,<-jC,sw];congr 2;generalize c a b=x;generalize c b a=y;cases x<;>cases y<;>rfl
   rw[nO];group
  have h2:(h a*h b*(h a)⁻¹)*h (a^2)=h (a^2*b):=by
   calc (h a*h b*(h a)⁻¹)*h (a^2)
       = (h a*w b*(h a)⁻¹)*(h a*w 1*(h a)⁻¹)⁻¹*h (a^2):=by rw[hh b];group
     _ = w (a^2*b)*(w (a^2))⁻¹*(w (a^2)*(w 1)⁻¹):=by rw[yZ,yZ,jW,hh (a^2)]
     _ = h (a^2*b):=by rw[hh (a^2*b)];group
  rw[h1,jC,hc b (a^2),<-jC,sw,kq b (a^2)] at h2;have hb:bne (bne (c a b) (c b a)) (c b (a^2))=false:=pn _ (h2.trans (jT _).symm);exact (bne_eq_false_iff_eq.mp hb).symm
 have wp:∀ a b d:Kˣ,c (b*d) (a^2)=bne (c b (a^2)) (c d (a^2)):=fun a b d=>by
  have Tc:∀ u,h a*h u*(h a)⁻¹=zB (c u (a^2))*h u:=fun u=>by
   rw[CZ a u]
   have:h a*h u=zB (bne (c a u) (c u a))*(h u*h a):=by rw[hc a u,hc u a,kq u a,<-jC,sw];congr 2;generalize c a u=x;generalize c u a=y;cases x<;>cases y<;>rfl
   rw[this];group
  have hL:h a*(h b*h d)*(h a)⁻¹=zB (bne (c b d) (c (b*d) (a^2)))*h (b*d):=by
   rw[hc b d,<-jC,<-vM (c b d) (h a),show zB (c b d)*h a*h (b*d)*(h a)⁻¹=zB (c b d)*(h a*h (b*d)*(h a)⁻¹) by group,
    Tc (b*d),<-jC,sw]
  have hR:h a*(h b*h d)*(h a)⁻¹=zB (bne (bne (c b (a^2)) (c d (a^2))) (c b d))*h (b*d):=by
   rw[show h a*(h b*h d)*(h a)⁻¹=(h a*h b*(h a)⁻¹)*(h a*h d*(h a)⁻¹) by group,
    Tc b,Tc d,jC (zB _),<-jC (h b),<-vM (c d (a^2)),
    jC (zB _),hc b d,<-jC,<-jC,sw,sw]
  have hb:=pn _ (hL.symm.trans hR)
  revert hb;generalize c b d=e1;generalize c (b*d) (a^2)=e2
  generalize c b (a^2)=e3;generalize c d (a^2)=e4;cases e1<;>cases e2<;>cases e3<;>cases e4<;>simp
 have yf:∀ x y:Kˣ,c x y=c y⁻¹ x:=fun x y=>by
  have h1:c x y=c y (x⁻¹*(y⁻¹)^2):=by
   have:=UQ y (x⁻¹*(y⁻¹)^2)
   rw[show y^2*(x⁻¹*(y⁻¹)^2)=x⁻¹ by
    rw[nK,<-sg,j1,pt,jW]] at this
   exact (LL x y).symm.trans this.symm
  have h0:c y ((y⁻¹)^2)=false:=by
   have:=UQ y ((y⁻¹)^2)
   rw[show y^2*(y⁻¹)^2=1 by rw[<-sg,j1,pt],vv] at this;exact this
  have hk:=tF y x⁻¹ ((y⁻¹)^2);rw[wp y⁻¹ y x⁻¹,h0,cQ] at hk;have h2:c y (x⁻¹*(y⁻¹)^2)=c y x⁻¹:=by
   revert hk;generalize c y x⁻¹=e1;generalize c x⁻¹ ((y⁻¹)^2)=e2
   generalize c y (x⁻¹*(y⁻¹)^2)=e3;cases e1<;>cases e2<;>cases e3<;>simp
  rw[h1,h2,<-LL y x⁻¹,ny]
 have yg:∀ x:Kˣ,c x (-x⁻¹)=false:=fun x=>by
  have mT:(w 1*w 1)⁻¹=w x*w (-x)*(w 1*w 1)⁻¹:=by rw[<-tt x,j1,jT]
  have Qf:(-x)⁻¹ = -x⁻¹:=by ext;simp
  have GO:x * -x⁻¹ = -1:=by ext;simp
  rw[hW x (-x),Qf,GO,JV] at mT;exact pn (h (-1)) (by simpa[zB] using mT.symm)
 have B5:∀ x y:Kˣ,c x y=c x (-x*y):=fun x y=>by
  have hk:=tF (-x⁻¹*y⁻¹) x y;have e1:-x⁻¹*y⁻¹*x = -y⁻¹:=by ext;simp[al,kq]
  have e2:x*y = -((-x⁻¹*y⁻¹)⁻¹):=by ext;simp[kq]
  have z1:c (-y⁻¹) y=false:=by have:=yg (-y⁻¹);rwa[show -(-y⁻¹)⁻¹=y by ext;simp] at this
  have z2:c (-x⁻¹*y⁻¹) (x*y)=false:=by rw[e2];exact yg _
  rw[e1,z1,z2,ba,ba] at hk;rw[<-hk,yf (-x⁻¹*y⁻¹) x,<-LL x⁻¹ (-x⁻¹*y⁻¹),ny];congr 1;ext;simp[kq]
 have hMc:∀(a:Kˣ) (ha:(1-(a:K))≠0) (z:Kˣ),
   let t:Kˣ:=ag (1-(a:K)) ha
   c (-a*z*t⁻¹) (t*z⁻¹)=c z (-a*z⁻¹):=fun a ha z=>by
  intro t;have hm:=HQ a ha z;dsimp only at hm;have i1:(z*t⁻¹)⁻¹=t*z⁻¹:=by rw[l8,ny]
  have i2:(-z*a⁻¹)⁻¹ = -a*z⁻¹:=by ext;simp[al,kq]
  have p1:-a*z*t⁻¹*(t*z⁻¹) = -a:=by
   ext;have:=z.ne_zero;have:=t.ne_zero
   simp only[aN,bd,al];field_simp
  have p2:z*(-a*z⁻¹) = -a:=by
   ext;have:=z.ne_zero
   simp only[aN,bd,al];field_simp
  have:=A1 _ _ _ _ (by rw[i1,i2,p1,p2]) hm
  rwa[i1,i2] at this
 have F6:∀(x:Kˣ) (hx:(1-(x:K))≠0) (y:Kˣ),c x y=c x (ag (1-(x:K)) hx*y):=fun x hx y=>by
  let u:Kˣ:=ag (1-(x:K)) hx
  have ha:(1-((x⁻¹:Kˣ):K))≠0:=by
   have EG:=x.ne_zero;intro h0;apply hx;rw[al] at h0
   have:(x:K)=1:=inv_eq_one.mp (sub_eq_zero.mp h0).symm
   rw[this,lX]
  let t:Kˣ:=ag (1-((x⁻¹:Kˣ):K)) ha
  have hm:=hMc x⁻¹ ha (u*y);change c (-x⁻¹*(u*y)*t⁻¹) (t*(u*y)⁻¹)=c (u*y) (-x⁻¹*(u*y)⁻¹) at hm;have ht:(t:K) = -((u:K)*(x:K)⁻¹):=by have EG:=x.ne_zero;simp only[t,u,dX,al];field_simp;ring
  have e1:-x⁻¹*(u*y)*t⁻¹=y:=by ext;have EG:=x.ne_zero;have yV:(u:K)≠0:=hx;have Rw:(t:K)≠0:=ha;simp only[aN,bd,al,ht];field_simp
  rw[e1,B5 y (t*(u*y)⁻¹),B5 (u*y) (-x⁻¹*(u*y)⁻¹)] at hm;have e2:-y*(t*(u*y)⁻¹)=x⁻¹:=by ext;have EG:=x.ne_zero;have yV:(u:K)≠0:=hx;have hy0:=y.ne_zero;simp only[aN,bd,al,ht];field_simp
  have e3:-(u*y)*(-x⁻¹*(u*y)⁻¹)=x⁻¹:=by ext;have h0:=(u*y).ne_zero;simp only[aN,bd,al];field_simp
  rw[e2,e3,yf y x⁻¹,yf (u*y) x⁻¹,ny] at hm;exact hm
 have Dw:∀ a b:Kˣ,c b⁻¹ (a^2)=c b (a^2):=fun a b=>by have:=wp a b b⁻¹;rw[j1,vv] at this;exact (bne_eq_false_iff_eq.mp this.symm).symm
 have nT:∀ a b,c (a^2) b=bne (c a b) (c b a):=fun a b=>by rw[yf (a^2) b,Dw a b,CZ a b]
 have qr:∀ a b d,c (a^2) (b*d)=bne (c (a^2) b) (c (a^2) d):=fun a b d=>by
  rw[yf (a^2) (b*d),show (b*d)⁻¹=b⁻¹*d⁻¹ by rw[l8,kq],
   wp a b⁻¹ d⁻¹,<-yf (a^2) b,<-yf (a^2) d]
 exact⟨c,hc,vk,FH,sz,vv,vY,tF,yf,B5,F6,nT,qr⟩
section S7
variable {K:Type u}[nQ K]{n:kK}
abbrev Sp (n:kK) (K:Type u) [k2 K]:=am (jF n) K
abbrev lB (n:kK) (K:Type u) [k2 K]:={ B:j7 (jF n) (jF n) K // Bᵀ=B}
instance:k6 (lB n K) where
 zero:=⟨0,gG⟩
 add A B:=⟨A.1+B.1,by rw[fh,A.2,B.2]⟩
 neg A:=⟨-A.1,by rw[bE,A.2]⟩
 sub A B:=⟨A.1-B.1,by rw[fg,A.2,B.2]⟩
 nsmul k A:=⟨k•A.1,by ext i j;change k•A.1 j i=k•A.1 i j;rw[show A.1 j i=A.1 i j from ki (ki A.2 i) j]⟩
 zsmul k A:=⟨k•A.1,by ext i j;change k•A.1 j i=k•A.1 i j;rw[show A.1 j i=A.1 i j from ki (ki A.2 i) j]⟩
 add_assoc _ _ _ := ac (sc _ _ _)
 zero_add _ := ac (kv _)
 add_zero _ := ac (j2 _)
 add_comm _ _ := ac (k0 _ _)
 neg_add_cancel _ := ac (lY _)
 sub_eq_add_neg _ _ := ac (lr _ _)
 nsmul_zero _ := ac (r7 _ _)
 nsmul_succ _ _ := ac (succ_nsmul _ _)
 zsmul_zero' _ := ac (r7 _ _)
 zsmul_succ' _ _ := ac (fM _ _)
 zsmul_neg' _ _ := ac (fR _ _)
lemma nD {A B C D:j7 (jF n) (jF n) K}
  (h1:A*Dᵀ-B*Cᵀ=1) (h2:A*Bᵀ=B*Aᵀ) (h3:C*Dᵀ=D*Cᵀ) :
  aW A B C D∈am (jF n) K:=by
 rw[cr,a8,f8,af,af];have Jw:B*Cᵀ-A*Dᵀ = -1:=by
  calc B*Cᵀ-A*Dᵀ = -(A*Dᵀ-B*Cᵀ):=by abel
    _ = -1:=by rw[h1]
 have h4:D*Aᵀ-C*Bᵀ=1:=by simpa[fg,aQ] using jI eX h1
 simp[h2,h3,<-lr,Jw,h4]
def kL (g:Sp n K):j7 (jF n) (jF n) K:=g.1.toBlocks₁₁
def pM (g:Sp n K):j7 (jF n) (jF n) K:=g.1.toBlocks₁₂
def jL (g:Sp n K):j7 (jF n) (jF n) K:=g.1.toBlocks₂₁
def kx (g:Sp n K):j7 (jF n) (jF n) K:=g.1.toBlocks₂₂
lemma l3 (g:Sp n K):g.1=aW (kL g) (pM g) (jL g) (kx g):=(Matrix.fromBlocks_toBlocks g.1).symm
lemma qR (g:Sp n K):(kL g*(kx g)ᵀ-pM g*(jL g)ᵀ=1)/\(kL g*(pM g)ᵀ=pM g*(kL g)ᵀ)/\(jL g*(kx g)ᵀ=kx g*(jL g)ᵀ)/\((kL g)ᵀ*kx g-(jL g)ᵀ*pM g=1)/\((kL g)ᵀ*jL g=(jL g)ᵀ*kL g)/\((pM g)ᵀ*kx g=(kx g)ᵀ*pM g):=by
 have h1:g.1*a8 (jF n) K*g.1ᵀ=a8 (jF n) K:=cr.mp g.2;have h2:g.1ᵀ*a8 (jF n) K*g.1=a8 (jF n) K:=by
  have:=cr.mp (dZ g.2)
  rwa[br] at this
 rw[l3 g,a8,f8,af,af] at h1 h2;simp only[cT,cZ,bu,j2,kv,d4] at h1 h2;have e11:=jI Matrix.toBlocks₁₁ h1;have e12:=jI Matrix.toBlocks₁₂ h1;have e22:=jI Matrix.toBlocks₂₂ h1;have f11:=jI Matrix.toBlocks₁₁ h2;have f12:=jI Matrix.toBlocks₁₂ h2;have f22:=jI Matrix.toBlocks₂₂ h2;have sub1:∀ X Y:j7 (jF n) (jF n) K,Y + -X=0->X=Y:=fun X Y h=>(oH (by rwa[lr])).symm;have sub2:∀ X Y:j7 (jF n) (jF n) K,Y + -X = -1->X-Y=1:=fun X Y h=>by rw[<-mF (1:j7 (jF n) (jF n) K),<-h];abel
 simp only[Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₂] at e11 e12 e22 f11 f12 f22;exact⟨sub2 _ _ e12,sub1 _ _ e11,sub1 _ _ e22,sub2 _ _ f12,sub1 _ _ f11,sub1 _ _ f22⟩
def mP (B:j7 (jF n) (jF n) K) (hB:Bᵀ=B):Sp n K:=⟨aW 1 B 0 1,nD (by simp) (by simp[hB]) (by simp)⟩
@[simp] lemma MK:mP (0:j7 (jF n) (jF n) K) gG=1:=by apply ac;exact bz
lemma vH {r6 r5:j7 (jF n) (jF n) K} (h₁:r6ᵀ=r6) (h₂:r5ᵀ=r5) :
  mP (r6+r5) (by rw[fh,h₁,h₂])=mP r6 h₁*mP r5 h₂:=by
 apply ac;change aW 1 (r6+r5) 0 1=aW 1 r6 0 1*aW 1 r5 0 1;simp[af,k0]
lemma GX {B:j7 (jF n) (jF n) K} (hB:Bᵀ=B) (k:kK) :
  (mP B hB)^k=mP ((k:K)•B) (by rw[aG,hB]):=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw[lC,ih,<-vH];congr 1;push_cast;rw[sn,nz]
lemma lF {B:j7 (jF n) (jF n) K} (hB:Bᵀ=B) :
  (mP B hB)^jY K=1:=by
 rw[GX,cm K (jY K)];simp
def mm:ad (jF n) K →* Sp n K where
 toFun A:=⟨aW A.1 0 0 ((A⁻¹).1ᵀ),nD (by simp) (by simp) (by simp)⟩
 map_one':=ac (by simp[bz])
 map_mul' A B:=ac (by
  change aW (A.1*B.1) 0 0 (((A*B)⁻¹).1ᵀ)=aW A.1 0 0 ((A⁻¹).1ᵀ)*aW B.1 0 0 ((B⁻¹).1ᵀ);simp[af,l8,aQ])
lemma vI (A:ad (jF n) K)
  {B:j7 (jF n) (jF n) K} (hB:Bᵀ=B) :
  mm A*mP B hB*(mm A)⁻¹ =
   mP (A.1*B*A.1ᵀ) (by rw[aQ,aQ,
    br,hB,az]):=by
 rw[<-kO mm];apply ac;change aW A.1 0 0 ((A⁻¹).1ᵀ)*aW 1 B 0 1*aW (A⁻¹).1 0 0 (A.1ᵀ)=aW 1 (A.1*B*A.1ᵀ) 0 1;simp only[af,cT,dY,bu,j2,kv];have h1:A.1*(A⁻¹).1=1:=jI (fun u:ad (jF n) K=>u.1) (j1 A);have h2:(A⁻¹).1ᵀ*A.1ᵀ=1:=by rw[<-aQ,h1,ca]
 simp only[h1,h2,az]
def jR (j:jF n):j7 (jF n) (jF n) K:=aH j j 1
lemma kk (j:jF n):(jR (K:=K) j)ᵀ=jR j:=by ext r c;simp only[jR,aZ,ah,yM]
lemma kR (j:jF n):jR (K:=K) j*jR j=jR j:=by simp[jR]
lemma oi {i j:jF n} (h:i≠j):jR (K:=K) i*jR j=0:=by simp[jR,h]
def nw (j:jF n):Sp n K:=⟨aW (1-jR j) (jR j) (-jR j) (1-jR j),nD
 (by simp[kk,nx,lL,kR])
 (by simp[kk,nx,lL,kR])
 (by simp[kk,nx,lL,kR])⟩
def ls:Sp n K:=⟨aW 0 1 (-1) 0,nD (by simp) (by simp) (by simp)⟩
lemma pv:ls (K:=K) (n:=n)=((bw n).map (nw (K:=K))).prod:=by
 have pT:∀(l:oe (jF n)),l.Nodup ->
    let E:j7 (jF n) (jF n) K:=(l.map (jR (K:=K))).sum
    ((l.map (nw (K:=K))).prod).1=aW (1-E) E (-E) (1-E):=by
  intro l;induction l with
  | nil=>intro _;simp[bz]
  | cons j l ih =>
    intro DI;obtain⟨hj,yF⟩:=dd.mp DI;have hEl:∀ m:oe (jF n),(∀ i∈m,j≠i)->jR (K:=K) j*(m.map (jR (K:=K))).sum=0:=by
     intro m;induction m with
     | nil=>intro _;simp
     | cons i m ihm =>
      intro hm;simp[lM,oi (hm i cn),ihm (fun r hr=>hm r (bM i hr))]
    have hEr:∀ m:oe (jF n),(∀ i∈m,i≠j)->(m.map (jR (K:=K))).sum*jR (K:=K) j=0:=by
     intro m;induction m with
     | nil=>intro _;simp
     | cons i m ihm =>
      intro hm;simp[ly,oi (hm i cn),ihm (fun r hr=>hm r (bM i hr))]
    have h1:=hEl l (fun i hi h=>hj (h ▸ hi));have h2:=hEr l (fun i hi h=>hj (h.symm ▸ hi));simp only[a7,aU,jc,be,ih yF,nw,af]
    ext (r | r) (c | c) <;>
     simp[nx,lL,h1]<;>abel
 apply ac;rw[pT _ (ds n)];have s9:((bw n).map (jR (K:=K))).sum=1:=by
  ext r c
  have:∀ l:oe (jF n),(l.map (jR (K:=K))).sum r c =
     (l.map (fun j=>jR (K:=K) j r c)).sum:=fun l=>by
    induction l with | nil=>simp | cons j l ih=>simp[ih]
  rw[this];change (∑ j:jF n,jR (K:=K) j r c)=(1:j7 (jF n) (jF n) K) r c;simp only[jR,aH,ak];by_cases ph:r=c
  · subst ph;rw[ap r]<;>simp[wY]
  · rw[jS ph];exact aL fun j _ => jS fun h:j=r/\j=c=>ph (h.1.symm.trans h.2)
 simp[ls,s9]
def mj (j:jF n) (x:K):Sp n K:=mP (x•jR j) (by rw[aG,kk])
def lW (j:jF n) (y:K):Sp n K:=⟨aW 1 0 (y•jR j) 1,nD (by simp) (by simp) (by simp[kk])⟩
noncomputable def kP (j:jF n) (a:Kˣ):ad (jF n) K:=cU (ao (aa (1:jF n->K) j (a:K))) (by rw[fo];simp[gk])
@[simp] lemma yn (j:jF n) (a b:Kˣ):kP j a*kP j b=kP j (a*b):=by
 apply aP;ext r c;change (ao (aa 1 j (a:K))*ao (aa 1 j (b:K))) r c=ao (aa 1 j ((a*b:Kˣ):K)) r c;rw[bY];by_cases hc:r=c
 · subst hc;by_cases hj:r=j<;>simp[hj]
 · simp[eQ _ hc]
lemma tJ (j:jF n) (a:Kˣ):(kP j a)⁻¹=kP j a⁻¹:=by apply kQ;apply aP;change ao _ * ao _ = 1;rw[bY];ext r c;simp only[dD,ak,cf];split_ifs<;>simp
def qJ (j:jF n) (a:Kˣ):Sp n K:=mj j (a:K)*lW j (-(a:K)⁻¹)*mj j (a:K)
lemma pQ (j:jF n) (a:Kˣ):(qJ j a).1=aW (1-jR j) ((a:K)•jR j) (-(a:K)⁻¹ • jR j) (1-jR j):=by
 have ha:=a.ne_zero;simp only[qJ,mj,mP,lW,be,af]
 ext (r | r) (c | c) <;>
  (simp[ly,kR,oo,lr];try ring)
lemma oB (j:jF n):qJ (K:=K) j 1=nw j:=by apply ac;rw[pQ];simp[nw]
lemma MI (j:jF n) (a:Kˣ):qJ j a=lW j (-(a:K)⁻¹)*mj j (a:K)*lW j (-(a:K)⁻¹):=by
 have ha:=a.ne_zero;apply ac;rw[pQ];simp only[mj,mP,lW,be,af]
 ext (r | r) (c | c) <;>
  (simp[ly,kR,oo,lr];try ring)
lemma ue (j:jF n) (a:Kˣ):(qJ j a)⁻¹=qJ j (-a):=by apply kQ;apply ac;have ha:=a.ne_zero;rw[be,pQ,pQ,af];simp[bd,nx,lL,kR,oo,bz]
lemma oP (j:jF n) (a:Kˣ) (x:K):qJ j a*mj j x*(qJ j a)⁻¹=lW j (-((a⁻¹:Kˣ):K)^2*x):=by
 rw[ue];apply ac;have Hf:(1-jR (K:=K) j)*jR j=0:=by simp[nx,kR]
 have hz2:jR (K:=K) j*(1-jR j)=0:=by simp[lL,kR]
 have Bj:(1-jR (K:=K) j)*(1-jR j)=1-jR j:=by simp[nx,lL,kR]
 simp only[be,pQ,mj,mP,lW,af,bd,al];have ha:=a.ne_zero
 ext (r | r) (c | c) <;>
  (by_cases h:jR (K:=K) j r c=0<;>(simp[ly,lL,kR,Hf,Bj,oo,vz,ha,h];try ring))
lemma vE (j:jF n) (a:Kˣ) (y:K):qJ j a*lW j y*(qJ j a)⁻¹=mj j (-(a:K)^2*y):=by
 rw[ue];apply ac;have Hf:(1-jR (K:=K) j)*jR j=0:=by simp[nx,kR]
 have hz2:jR (K:=K) j*(1-jR j)=0:=by simp[lL,kR]
 have Bj:(1-jR (K:=K) j)*(1-jR j)=1-jR j:=by simp[nx,lL,kR]
 have ha:=a.ne_zero;simp only[be,pQ,mj,mP,lW,af,bd]
 ext (r | r) (c | c) <;>
  (by_cases h:jR (K:=K) j r c=0<;>(simp[ly,lL,kR,Hf,Bj,oo,ha,h];try ring))
lemma mW (j:jF n) (a:Kˣ):qJ j a*(nw j)⁻¹=mm (kP j a):=by
 have oF:(nw (K:=K) j)⁻¹=qJ j (-1):=by rw[<-oB,ue]
 rw[oF];apply ac;rw[be,pQ,pQ,af];have h1:(1-jR (K:=K) j)+(a:K)•jR j=(kP j a).1:=by
  ext r c;simp only[av,cd,ak,bs,jR,ah,mJ,kP,bO,dD,cf,eh];by_cases ph:r=c
  · subst ph;by_cases nY:r=j
    · subst nY;simp
    · simp[nY,bA nY]
  · simp[ph,show ¬(j=r/\j=c) from fun ⟨e1,e2⟩=>ph (e1.symm.trans e2)]
 have h2:(1-jR (K:=K) j)+(a:K)⁻¹ • jR j=((kP j a)⁻¹).1ᵀ:=by
  rw[tJ];ext r c;simp only[av,cd,ak,bs,jR,ah,mJ,kP,bO,aZ,dD,cf,eh,al];by_cases ph:r=c
  · subst ph;by_cases nY:r=j
    · subst nY;simp
    · simp[nY,bA nY]
  · simp[ph,bA ph,show ¬(j=r/\j=c) from fun ⟨e1,e2⟩=>ph (e1.symm.trans e2)]
 have Jw:(a:K)•jR j+(1-jR j)=(kP j a).1:=by rw[k0,h1]
 have T6:(a:K)⁻¹ • jR j+(1-jR j)=((kP j a)⁻¹).1ᵀ:=by rw[k0,h2]
 simp[nx,lL,kR,mm,h1,T6]
lemma w7 {Mp:Type*}[oI Mp] (up um:K->Mp)
  (mK:∀ x y,up (x+y)=up x*up y)
  (n5:∀ x y,um (x+y)=um x*um y)
  (w:Kˣ->Mp) (hw:∀ a:Kˣ,w a=up (a:K)*um (-(a:K)⁻¹)*up (a:K))
  (wl:∀ a:Kˣ,w a=um (-(a:K)⁻¹)*up (a:K)*um (-(a:K)⁻¹))
  (vi:∀(b:Kˣ) (y:K),w b*um y*(w b)⁻¹=up (-(b:K)^2*y))
  (a:Kˣ) (ha:(1-(a:K))≠0) (z:Kˣ) :
  let t:Kˣ:=ag (1-(a:K)) ha
  w (-a*z*t⁻¹)*w (z*t⁻¹)=w z*w (-z*a⁻¹):=by
 intro t;have wD:=a.ne_zero;have EC:=z.ne_zero;have Rw:(t:K)≠0:=ha;have zo:(t:K)=1-(a:K):=rfl;have yD:up 0=1:=mo ((mK 0 0).symm.trans (by rw[j2,jW]));have Dq:um 0=1:=mo ((n5 0 0).symm.trans (by rw[j2,jW]));have tt:∀ b:Kˣ,(w b)⁻¹=w (-b):=fun b=>by have h1:∀ x,(up x)⁻¹=up (-x):=fun x=>kQ (by rw[<-mK,lO,yD]);have h2:∀ y,(um y)⁻¹=um (-y):=fun y=>kQ (by rw[<-n5,lO,Dq]);rw[hw b,l8,l8,h1,h2,hw (-b)];simp[bd,jC]
 have I2:∀(b:Kˣ) (y:K),um y*w b=w b*up (-(b:K)^2*y):=fun b y=>by
  have:=vi (-b) y;simp only[bd,even_two.neg_pow] at this;rw[<-tt b,ny] at this
  calc um y*w b=w b*((w b)⁻¹*um y*w b):=by group
    _ = w b*up (-(b:K)^2*y):=by rw[this]
 have Qd:∀(b:Kˣ) (y:K),w b*um y=up (-(b:K)^2*y)*w b:=fun b y=>lI (vi b y);let ln:K:=(t:K)*((a:K)*(z:K))⁻¹
 let ze:K:=-((t:K)*(z:K)⁻¹)
 let wg:K:=-((z:K)*(a:K)⁻¹)
 have hL:w (-a*z*t⁻¹)*w (z*t⁻¹)=um ln*up (z:K)*um ze*up wg:=by
  have e1:-((-a*z*t⁻¹:Kˣ):K)⁻¹=ln:=by simp only[ln,aN,bd,al];field_simp
  have e2:((-a*z*t⁻¹:Kˣ):K)+((z*t⁻¹:Kˣ):K)=(z:K):=by simp only[aN,bd,al];field_simp;rw[zo];ring
  have e3:-((z*t⁻¹:Kˣ):K)⁻¹=ze:=by simp only[ze,aN,al];field_simp
  have e4:((z*t⁻¹:Kˣ):K) + -((z*t⁻¹:Kˣ):K)^2*ln=wg:=by simp only[ln,wg,aN,al];field_simp;rw[zo];ring
  calc w (-a*z*t⁻¹)*w (z*t⁻¹)
      = um ln*up ((-a*z*t⁻¹:Kˣ):K)*(um ln*w (z*t⁻¹)):=by rw[wl (-a*z*t⁻¹),e1];group
    _ = um ln*up ((-a*z*t⁻¹:Kˣ):K)*(up ((z*t⁻¹:Kˣ):K)*um ze*up ((z*t⁻¹:Kˣ):K)*up (-((z*t⁻¹:Kˣ):K)^2*ln)):=by rw[I2 (z*t⁻¹) ln,hw (z*t⁻¹),e3]
    _ = um ln*up (z:K)*um ze*up wg:=by rw[<-e2,<-e4,mK,mK];simp only[jC]
 have hR:w z*w (-z*a⁻¹)=um ln*up (z:K)*um ze*up wg:=by
  have g1:-((z:K)^2)*ln = -((t:K)*(z:K)*(a:K)⁻¹):=by simp only[ln];field_simp
  have g3:-(z:K)⁻¹ + -((-z*a⁻¹:Kˣ):K)⁻¹=ze:=by simp only[ze,aN,bd,al];field_simp;rw[zo];ring
  have g4:((-z*a⁻¹:Kˣ):K)=wg:=by simp only[wg,aN,bd,al,sf]
  have he:-((t:K)*(z:K)*(a:K)⁻¹) + -(z:K)=wg:=by simp only[wg];field_simp;rw[zo];ring
  calc w z*w (-z*a⁻¹)
      = (w z*up (-((z:K)^2)*ln))*up (-(z:K))*um (-((-z*a⁻¹:Kˣ):K)⁻¹)*up wg:=by
          have hu4:up wg=up (-((z:K)^2)*ln)*up (-(z:K)):=by rw[<-mK,g1,he]
          rw[hw (-z*a⁻¹),g4]
          conv_lhs=>enter [2,1,1];rw[hu4]
          simp only[jC]
    _ = um ln*(up (z:K)*um (-(z:K)⁻¹)*up (z:K))*up (-(z:K))*um (-((-z*a⁻¹:Kˣ):K)⁻¹)*up wg:=by rw[<-I2 z ln,hw z]
    _ = um ln*up (z:K)*um ze*up wg:=by simp only[jC,<-mK,lO,yD,jT,<-n5,g3]
 exact hL.trans hR.symm
def j4 (n:kK) (K:Type u) [nQ K]:QJ (Sp n K) :=
 { g | pb (jL g).det}
lemma uo [jO K][nn K][GH K]:Cp (j4 n K):=by
 have AQ:jH (fun g:Sp n K=>(jL g).det):=co (kh fun r c=>(j9 (aM r) (aF c)).comp jZ);have mT:j4 n K=(fun g:Sp n K=>(jL g).det) ⁻¹' ({0}ᶜ):=by ext g;simp[j4,yr]
 rw[mT];exact isOpen_compl_singleton.preimage AQ
lemma kA:ls (K:=K) (n:=n)∈j4 n K:=by change pb ((-1:j7 (jF n) (jF n) K).det);rw[dp,c5];simp[yr]
noncomputable def PZ (g:Sp n K) (hg:g∈j4 n K):ad (jF n) K:=cU (jL g) hg
noncomputable def md (g:Sp n K) (hg:g∈j4 n K):ad (jF n) K:=cU (-((jL g)⁻¹)ᵀ) (by
 rw[dp,cb,Matrix.det_nonsing_inv];exact ((isUnit_one.neg).pow (bl (jF n))).mul hg.ringInverse)
lemma k8 {g:Sp n K} (hg:g∈j4 n K) :
  (kL g*(jL g)⁻¹)ᵀ=kL g*(jL g)⁻¹:=by
 obtain⟨_,_,_,_,UY,_⟩:=qR g;have xy:pb (jL g).det:=hg;rw[aQ,cS]
 calc ((jL g)ᵀ)⁻¹*(kL g)ᵀ
     = ((jL g)ᵀ)⁻¹*((kL g)ᵀ*jL g)*(jL g)⁻¹:=by simp[az,bD _ xy]
   _ = ((jL g)ᵀ)⁻¹*((jL g)ᵀ*kL g)*(jL g)⁻¹:=by rw[UY]
   _ = kL g*(jL g)⁻¹:=by rw[<-az,bJ _ (by rwa[cb]),bP]
lemma kX {g:Sp n K} (hg:g∈j4 n K) :
  ((jL g)⁻¹*kx g)ᵀ=(jL g)⁻¹*kx g:=by
 obtain⟨_,_,hCD,_,_,_⟩:=qR g;have xy:pb (jL g).det:=hg;have L6:pb (jL g)ᵀ.det:=by rwa[cb]
 rw[aQ,cS]
 calc (kx g)ᵀ*((jL g)ᵀ)⁻¹
     = (jL g)⁻¹*(jL g*(kx g)ᵀ)*((jL g)ᵀ)⁻¹:=by rw[<-az,bJ _ xy,bP]
   _ = (jL g)⁻¹*(kx g*(jL g)ᵀ)*((jL g)ᵀ)⁻¹:=by rw[hCD]
   _ = (jL g)⁻¹*kx g:=by simp[az,bD _ L6]
lemma na {g:Sp n K} (hg:g∈j4 n K) :
  g=mP (kL g*(jL g)⁻¹) (k8 hg)*mm (md g hg)*ls*mP ((jL g)⁻¹*kx g) (kX hg):=by
 obtain⟨UX,_,_,_,_,_⟩:=qR g;have xy:pb (jL g).det:=hg;have L6:pb (jL g)ᵀ.det:=by rwa[cb]
 have y8:((md g hg)⁻¹).1ᵀ = -jL g:=by
  have:(md g hg).1*(-(jL g)ᵀ)=1:=by change (-((jL g)⁻¹)ᵀ)*(-(jL g)ᵀ)=1;rw[sm,<-aQ,bD _ xy,ca]
  have oF:((md g hg)⁻¹).1 = -(jL g)ᵀ:=by have hm:=jI (((md g hg)⁻¹).1 * ·) this;have I9:((md g hg)⁻¹).1*(md g hg).1=1:=(md g hg).inv_val;simpa[<-az,I9] using hm.symm
  rw[oF,bE,br]
 apply ac
 conv_lhs=>rw[l3 g]
 simp only[be,mP,mm,cB,cX,ls,y8,af];have MA:(md g hg).1 = -((jL g)⁻¹)ᵀ:=rfl;simp only[MA,cT,dY,bu,bP,cZ,mF,j2,kv];have hA:kL g*(jL g)⁻¹*jL g=kL g:=by rw[az,bJ _ xy,bu]
 have hD:jL g*((jL g)⁻¹*kx g)=kx g:=by rw[<-az,bD _ xy,bP]
 have hB:-((jL g)⁻¹)ᵀ+kL g*(jL g)⁻¹*jL g*((jL g)⁻¹*kx g)=pM g:=by
  have T1:kL g*(kx g)ᵀ=1+pM g*(jL g)ᵀ:=eq_add_of_sub_eq UX
  calc -((jL g)⁻¹)ᵀ+kL g*(jL g)⁻¹*jL g*((jL g)⁻¹*kx g)
      = -((jL g)⁻¹)ᵀ+kL g*((jL g)⁻¹*kx g)ᵀ:=by rw[hA,kX hg]
    _ = -((jL g)⁻¹)ᵀ+(kL g*(kx g)ᵀ)*((jL g)ᵀ)⁻¹:=by rw[aQ,cS,az]
    _ = pM g:=by rw[T1,iA,bP,az,bD _ L6,bu,cS,neg_add_cancel_left]
 simp only[hA,hD,j2,oG];rw[k0,<-hA,hB]
lemma pL [rs K] (gs:oe (Sp n K)):∃ t:jF n->K,∀ g∈gs,g*mP (ao t) (bt t)*ls∈j4 n K:=by
 classical
 let rO:Sp n K->qi (jF n) K:=fun g =>
  let C':=(jL g).map (eV:K →+* qi (jF n) K)
  let D':=(kx g).map (eV:K →+* qi (jF n) K)
  (C'*ao el+D').det
 have Ff:∀ g:Sp n K,rO g≠0:=by
  intro g;let C:=jL g;let D:=kx g
  let Indep:ld (jF n)->Prop:=fun R=>∀ u:jF n->K,(∀ j,j∉R->u j=0)->C.mulVec u=0->u=0
  have SF:∃ R:ld (jF n),Indep R /\ ∀ k,k∉R -> ¬Indep (insert k R):=by
   let S:=(an:ld (ld (jF n))).filter Indep
   have LO:S.Nonempty:=⟨∅,aw.mpr ⟨ae _,fun u hu _ => funext fun j=>hu j (gY j)⟩⟩;obtain⟨R,hRS,KH⟩:=S.exists_max_image Finset.card LO;refine⟨R,(aw.mp hRS).2,fun k hk sl => ?_⟩;have sN:=KH (insert k R) (aw.mpr ⟨ae _,sl⟩);rw[dy hk] at sN;omega
  obtain⟨R,Jr,PC⟩:=SF;have FA:∀ k,k∉R -> ∃ w:jF n->K,C.mulVec w=0/\w k=1 /\ ∀ m,m∉R->m≠k->w m=0:=by
   intro k hk;have Qf:=PC k hk;simp only[Indep,not_forall] at Qf;obtain⟨u,q2,UW,J3⟩:=Qf;have huk:u k≠0:=fun h0=>J3 (Jr u (fun j hj=>by
     by_cases BR:j=k;exact BR ▸ h0;exact q2 j (by simp[hj,BR])) UW)
   refine⟨(u k)⁻¹ • u,by rw[Matrix.mulVec_smul,UW,r8],
     by simp[lZ huk],fun m hm Se=>by
       simp[q2 m (by simp[hm,Se])]⟩
  let MR:j7 (jF n) (jF n) K:=bK fun i j=>if j∈R then C i j else D i j
  have IB:MR.det≠0:=by
   intro Qr;obtain⟨z,JN,hz⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr Qr;refine JN ?_
   · let u:jF n->K:=fun j=>if j∈R then z j else 0
     let v:jF n->K:=fun j=>if j∈R then 0 else z j
     have L8:C.mulVec u+D.mulVec v=0:=by rw[<-hz];ext i;simp only[ff,bb,jD,MR,aT,u,v,<-bc];refine aj rfl fun j _ => ?_;by_cases hj:j∈R<;>simp[hj]
     have Aq:v=0:=by
       ext k;change v k=0;by_cases hk:k∈R
       · simp[v,hk]
       · obtain⟨w,TT,hwk,Dk⟩:=FA k hk
         obtain⟨_,_,_,UX,UY,hBD⟩:=qR g;have Fg:jD v w=0:=by
          have t8:g.1ᵀ*a8 (jF n) K*g.1=a8 (jF n) K:=by
            have:=cr.mp (dZ g.2)
            rwa[br] at this
          let x1:jF n⊕jF n->K:=g9 u v
          let x2:jF n⊕jF n->K:=g9 w 0
          have CT:g.1.mulVec x1=g9 ((kL g).mulVec u+(pM g).mulVec v) 0:=by
            conv_lhs=>rw[l3 g]
            rw[eP];simp[x1,C,D,L8]
          have FJ:g.1.mulVec x2=g9 ((kL g).mulVec w) 0:=by
            conv_lhs=>rw[l3 g]
            rw[eP];simp[x2,C,TT]
          have mT:jD (g.1.mulVec x1) ((a8 (jF n) K).mulVec (g.1.mulVec x2))=jD x1 ((a8 (jF n) K).mulVec x2):=by rw[ce,gN,ce,gM,ce,t8]
          rw[CT,FJ] at mT;simp[a8,eP,x1,x2] at mT;exact mT.symm
         have hvw:jD v w=v k:=by
          simp only[jD];rw[ap k,hwk,jW]
          · intro m _ Se
            by_cases hm:m∈R
            · simp[v,hm]
            · rw[Dk m hm Se,jV]
          · intro h;exact lV (ae k) h
         rwa[hvw] at Fg
     rw[Aq,Matrix.mulVec_zero,j2] at L8;have yV:u=0:=Jr u (fun j hj=>by simp[u,hj]) L8;ext j;by_cases hj:j∈R
     · simpa[u,hj] using ki yV j
     · simpa[v,hj] using ki Aq j
  intro DF;let φ:qi (jF n) K →+* tO K:=MvPolynomial.eval₂Hom bq (fun j=>if j∈R then bi else 0)
  have QR:φ (rO g)=0:=by rw[DF,m0]
  let MP:j7 (jF n) (jF n) (tO K):=bK fun i j=>if j∈R then bq (C i j)*bi else bq (D i j)
  let MX:j7 (jF n) (jF n) (tO K):=C.map bq*ao (fun j=>if j∈R then (bi:tO K) else 0)+D.map bq
  have JI:φ (rO g)=MX.det:=by dsimp only[rO];rw[dW];apply jI gb;ext i j;simp[MX,C,D,bI,φ,MvPolynomial.eval₂_X]
  have F3:(φ (rO g)).coeff R.card=MR.det:=by
   rw[JI,h7,Polynomial.finsetSum_coeff,h7];refine aj rfl fun σ _ => ?_;have Ns:(∏ i:jF n,MX (σ i) i)=(∏ i∈an.filter (· ∈ R),(bq (C (σ i) i)*bi+bq (D (σ i) i)))*(∏ i∈an.filter (· ∉ R),bq (D (σ i) i)):=by
     rw[<-fj an (· ∈ R)];congr 1
     · exact d7 rfl fun i hi=>by have hR:=(aw.mp hi).2;simp[MX,bI,hR]
     · exact d7 rfl fun i hi=>by have hR:=(aw.mp hi).2;simp[MX,bI,hR]
   have Rp:∀(T:ld (jF n)),(∏ i∈T,(bq (C (σ i) i)*bi+bq (D (σ i) i))).coeff T.card = ∏ i∈T,C (σ i) i:=by
     intro T;induction T using cF with
     | empty=>simp
     | insert a T ha ih =>
       rw[fA ha,dy ha,fA ha];have SR:∀(U:ld (jF n)) {k:kK},U.card < k->(∏ i∈U,(bq (C (σ i) i)*bi+bq (D (σ i) i))).coeff k=0:=by
         intro U;induction U using cF with
         | empty =>
          intro k hk;rw[Finset.prod_empty,Polynomial.coeff_one];have KS:k≠0:=by simp at hk;omega
          exact jS KS
         | insert b U hb ihU =>
          intro k hk;rw[dy hb] at hk;rw[fA hb];cases k with
          | zero=>omega
          | succ k =>
            rw[ly,gn,jC,kq bi,<-jC,ga,dl,dl,ihU (by omega),ihU (by omega),jV,jV,j2]
       rw[ly,gn,jC,kq bi,<-jC,ga,dl,dl,ih,SR T (cJ _),jV,j2]
   have UE:an.filter (· ∈ R)=R:=by ext i;simp
   have m8:∏ i∈an.filter (· ∉ R),bq (D (σ i) i)=bq (∏ i∈an.filter (· ∉ R),D (σ i) i):=by rw[map_prod]
   have HH:∏ i:jF n,MR (σ i) i=(∏ i∈R,C (σ i) i)*(∏ i∈an.filter (· ∉ R),D (σ i) i):=by
     rw[<-fj an (· ∈ R),UE];congr 1
     · exact d7 rfl fun i hi=>by simp[MR,hi]
     · exact d7 rfl fun i hi=>by simp[MR,(aw.mp hi).2]
   rw[Ns,UE,m8,kq,iJ,Polynomial.coeff_smul,dl,Rp R,kq,<-HH,iJ]
  rw[QR,Polynomial.coeff_zero] at F3;exact IB F3.symm
 have Fa:(gs.map rO).prod≠0:=by
  induction gs with
  | nil=>simp
  | cons g gs ih=>simp only[a7,aU];exact l7 (Ff g) ih
 obtain⟨t,ht⟩:=not_forall.mp fun n9=>Fa (gi fun x=>by simpa using n9 x);refine⟨t,fun g hg => ?_⟩
 have t8:bL t (rO g)≠0:=fun h0=>ht (by
  rw[uN (bL t) (gs.map rO)];exact ik (cH.mpr ⟨rO g,cH.mpr ⟨g,hg,rfl⟩,h0⟩))
 have FO:bL t (rO g)=(jL g*ao t+kx g).det:=by dsimp only[rO];rw[dW];apply jI gb;ext i j;simp[bI]
 rw[FO] at t8;change pb (jL (g*mP (ao t) (bt t)*ls)).det;have zF:jL (g*mP (ao t) (bt t)*ls) = -(jL g*ao t+kx g):=by
  have:(g*mP (ao t) (bt t)*ls).1 =
     g.1*aW 1 (ao t) 0 1*aW 0 1 (-1) 0:=rfl
  change ((g*mP (ao t) (bt t)*ls).1).toBlocks₂₁ = _;rw[this];conv_lhs=>rw[l3 g]
  simp[af,neg_add_rev,k0]
 rw[zF,dp];exact ((isUnit_one.neg).pow (bl (jF n))).mul (isUnit_iff_ne_zero.mpr t8)
def nI {i j:jF n} (kc:i≠j) (t:K):ad (jF n) K :=
 eG (1+t•aH i j 1) (1+(-t)•aH i j 1)
  (by simp[ly,lM,kc.symm])
lemma lN {i j:jF n} (kc:i≠j) (t:K) :
  (nI kc t).1=1+aH i j t:=by
 change 1+t•aH i j 1=1+aH i j t;simp
lemma v8 {i j:jF n} (kc:i≠j) (s t:K) :
  nI kc (s+t)=nI kc s*nI kc t:=by
 apply aP;simp only[aN,lN];simp[ly,lM,kc.symm,Matrix.single_add,sc]
@[simp] lemma Ba {i j:jF n} (kc:i≠j):nI kc (0:K)=1:=by apply aP;simp[lN]
lemma zL {i j:jF n} (kc:i≠j) (t:K):(nI kc t)⁻¹=nI kc (-t) :=
 kQ (by rw[<-v8,lO,Ba])
lemma om {i j:jF n} (kc:i≠j) (t:K):(nI kc t)^jY K=1:=by
 have:∀ k:kK,(nI kc t)^k=nI kc ((k:K)*t):=fun k=>by
  induction k with
  | zero=>simp
  | succ k ih=>rw[lC,ih,<-v8];congr 1;push_cast;ring
 rw[this,cm K,ky,Ba]
def n7 {i j:jF n} (_:i≠j) (t:K):j7 (jF n) (jF n) K :=
 t•(aH i j 1+aH j i 1)
lemma lz {i j:jF n} (kc:i≠j) (t:K) :
  (n7 kc t)ᵀ=n7 kc t:=by
 ext r c;simp only[n7,aZ,bs,av,ah,yM,k0]
lemma qI {i j:jF n} (kc:i≠j) (t:K) :
  nw j*mm (nI kc t)*(nw j)⁻¹=mP (-n7 kc t) (by rw[bE,lz]):=by
 rw[<-oB,ue];apply ac;have OZ:((nI kc t)⁻¹).1ᵀ=1+aH j i (-t):=by
  rw[zL,lN];ext r c;simp only[aZ,av,ak,ah];by_cases h:c=r
  · subst h;simp[yM]
  · simp[h,bA h,yM]
 simp only[be,mm,cB,cX,pQ,mP,lN,OZ,af,bd,bF,pO,nz,neg_one_smul];have e1:jR (K:=K) j*aH i j t=0:=by simp[jR,kc.symm]
 have e2:aH i j t*jR j=aH i j t:=by simp[jR]
 have e3:jR (K:=K) j*aH j i (-t)=aH j i (-t):=by simp[jR]
 have e4:aH j i (-t)*jR j=0:=by simp[jR,kc]
 ext (r | r) (c | c) <;>
  simp only[Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,nx,lL,ly,lM,kR,bu,bP,cT,dY,cZ,d4,j2,kv,n7,av,cd,eY,bs,dH,mul_smul_comm,kR,e1,e2,e3,e4,ah,ak,mJ] <;>
  (try split_ifs)<;>ring
lemma nP:aV
    ({ g:ad (jF n) K | ∃(j:jF n) (a:Kˣ),g=kP j a} ∪
     { g | ∃(i j:jF n) (kc:i≠j) (t:K),g=nI kc t}) = ⊤ := by
 let H:=aV
  ({ g:ad (jF n) K | ∃(j:jF n) (a:Kˣ),g=kP j a} ∪
   { g | ∃(i j:jF n) (kc:i≠j) (t:K),g=nI kc t})
 have hd:∀ j a,kP j a∈H:=fun j a=>aC (cq ⟨j,a,rfl⟩)
 have he:∀{i j} (kc:i≠j) t,nI kc t∈H :=
  fun kc t=>aC (cI ⟨_,_,kc,t,rfl⟩)
 rw[Cm];intro A _;have F0:∀ k ≤ n,∃ h∈H,∀(r c:jF n),c.val < k->(h*A).1 r c=(1:j7 _ _ K) r c:=by
  intro k;induction k with
  | zero=>intro _;exact⟨1,H.one_mem,fun _ _ hc=>lV hc (gh _)⟩
  | succ k ih =>
    intro hk;obtain⟨rh,FG,qE⟩:=ih (by omega);let j8:jF n:=⟨k,hk⟩
    let B:=rh*A
    have RZ:∃ tn:jF n,k<=tn.val/\B.1 tn j8≠0:=by
      by_contra n9;push Not at n9
      let v:jF n->K:=fun j =>
        if j=j8 then 1 else if j.val < k then -B.1 j j8 else 0
      have Aq:B.1.mulVec v=0:=by
        ext r;simp only[bb,jD,Pi.zero_apply];have tx:∑ j:jF n,B.1 r j*v j=B.1 r j8 + ∑ j∈an.filter (fun j:jF n=>j.val < k),B.1 r j*(-B.1 j j8):=by
          rw[<-bf _ _ (ae j8)];have Rg:v j8=1:=by simp[v]
          rw[Rg,jW];congr 1;rw[<-Finset.sum_filter_add_sum_filter_not (an.erase j8) (fun j:jF n=>j.val < k)];have hz:∑ j∈(an.erase j8).filter (fun j:jF n=>¬j.val < k),B.1 r j*v j=0:=aL fun j hj=>by have h1:=aw.mp hj;have oN:j≠j8:=(bv.mp h1.1).1;simp[v,oN,h1.2]
          rw[hz,j2];have BW:(an.erase j8).filter (fun j:jF n=>j.val < k)=an.filter (fun j:jF n=>j.val < k):=by ext j;simp only[aw,bv,ae,yH];exact⟨fun h=>h.2,fun hj=>⟨⟨fun h:j=j8=>fa k (show j8.val < k from h ▸ hj),trivial⟩,hj⟩⟩
          rw[BW];refine aj rfl fun j hj => ?_;have oz:=(aw.mp hj).2;have oN:j≠j8:=fun h=>by subst h;exact fa k oz
          simp[v,oN,oz]
        rw[tx];by_cases RQ:r.val < k
        · have s9:∑ j∈an.filter (fun j:jF n=>j.val < k),B.1 r j*(-B.1 j j8) = -B.1 r j8:=by
            rw[ap r]
            · rw[qE r r RQ,a0,jT]
            · intro j hj Op;rw[qE r j (aw.mp hj).2,Matrix.one_apply_ne' Op,ky]
            · intro h;exact lV (aw.mpr ⟨ae r,RQ⟩) h
          rw[s9,lO]
        · have s9:∑ j∈an.filter (fun j:jF n=>j.val < k),B.1 r j*(-B.1 j j8)=0:=aL fun j hj=>by
              have oz:=(aw.mp hj).2;have oN:r≠j:=fun h=>by subst h;exact RQ oz
              rw[qE r j oz,aA oN,ky]
          rw[s9,j2,n9 r (by omega)]
      have Nd:v=0:=by
        have:=jI (B⁻¹).1.mulVec Aq
        simpa[cl] using this
      have:(1:K)=0:=by simpa[v] using ki Nd j8
      exact p4 this
    obtain⟨tn,RN,AA⟩:=RZ;obtain⟨h₁,OA,AC,CN⟩:∃ h₁∈H,(∀ r c:jF n,c.val < k->(h₁*A).1 r c=(1:j7 _ _ K) r c)/\(h₁*A).1 j8 j8≠0:=by
      by_cases ph:tn=j8
      · exact⟨rh,FG,qE,ph ▸ AA⟩
      · by_cases F6:B.1 j8 j8≠0
        · exact⟨rh,FG,qE,F6⟩
        · push Not at F6
          have oN:j8≠tn:=bA ph;refine⟨nI oN 1*rh,H.mul_mem (he oN 1) FG,fun r c hc => ?_,?_⟩
          · have NV:B.1 tn c=0:=by
              rw[qE tn c hc,aA (fun h=>by subst h;omega)]
            have mT:(nI oN 1*rh*A).1=(nI oN 1).1*B.1:=by change (nI oN 1).1*rh.1*A.1=(nI oN 1).1*(rh.1*A.1);rw[az]
            rw[mT,lN,ly,jT,av,au,qE r c hc];have hz:∑ s:jF n,aH j8 tn (1:K) r s*B.1 s c=0:=aL fun s _ => by
               by_cases hs:j8=r/\tn=s
               · rcases hs with ⟨rfl,rfl⟩;simp[NV]
               · simp[hs]
            rw[hz,j2]
          · have mT:(nI oN 1*rh*A).1=(nI oN 1).1*B.1:=by
              change (nI oN 1).1*rh.1*A.1=(nI oN 1).1*(rh.1*A.1);rw[az]
            rw[mT,lN,ly,jT,av,F6,kv,au,ap tn]
            · simpa using AA
            · intro s _ hs;simp[hs.symm]
            · intro h;exact lV (ae tn) h
    let u:=ag ((h₁*A).1 j8 j8) CN
    let h₂:=kP j8 u⁻¹*h₁
    have Oz:h₂∈H:=H.mul_mem (hd j8 u⁻¹) OA;have Fc:∀ r c:jF n,c.val < k->(h₂*A).1 r c=(1:j7 _ _ K) r c:=by
      intro r c hc
      have:h₂*A=kP j8 u⁻¹*(h₁*A):=jC _ _ _
      rw[this];change ((kP j8 u⁻¹).1*(h₁*A).1) r c = _;simp only[kP,bO,bV,cf,eh];by_cases hr:r=j8
      · subst hr
        have oN:j8≠c:=fun h=>by subst h;exact fa k hc
        rw[kE rfl,AC j8 c hc,aA oN,jV]
      · rw[jS hr,jT,AC r c hc]
    have HJ:(h₂*A).1 j8 j8=1:=by
      have:h₂*A=kP j8 u⁻¹*(h₁*A):=jC _ _ _
      rw[this];change ((kP j8 u⁻¹).1*(h₁*A).1) j8 j8=1;simp only[kP,bO,bV,ax,al];exact lZ CN
    let clearList:oe (jF n):=(bw n).filter (· ≠ j8)
    have Lo:∀(l:oe (jF n)),(∀ r∈l,r≠j8)->l.Nodup -> ∃ qp∈H,(∀ r c:jF n,c.val < k->(qp*A).1 r c=(1:j7 _ _ K) r c)/\(qp*A).1 j8 j8=1/\(∀ r∈l,(qp*A).1 r j8=0):=by
      intro l;induction l with
      | nil=>intro _ _;exact⟨h₂,Oz,Fc,HJ,fun _ h=>lV h dT⟩
      | cons tn l ihl =>
        intro I5 DI;obtain⟨Kq,yF⟩:=dd.mp DI;obtain⟨qp,FF,CM,CX,EB⟩:=ihl (fun r hr=>I5 r (bM _ hr)) yF;have BI:tn≠j8:=I5 tn cn;let e:=nI BI (-(qp*A).1 tn j8)
        have vT:∀ r c:jF n,((e*qp)*A).1 r c=(qp*A).1 r c+(if r=tn then -(qp*A).1 tn j8*(qp*A).1 j8 c else 0):=by
          intro r c;have mT:((e*qp)*A).1=e.1*(qp*A).1:=by simp[jC]
          rw[mT];simp only[e,lN,ly,av,au,ah,Bl,ky];rw[bc,show ∑ x:jF n,(1:j7 (jF n) (jF n) K) r x*(qp*A).1 x c=(qp*A).1 r c by simp[ak]];congr 1;by_cases hr:r=tn
          · subst hr;rw[ap j8]
            · rw[kE ⟨rfl,rfl⟩,kE rfl]
            · intro s _ hs;exact jS (fun h:r=r/\j8=s=>hs h.2.symm)
            · intro h;exact lV (ae j8) h
          · rw[jS hr];exact aL fun s _ => jS (fun h:tn=r/\j8=s=>hr h.1.symm)
        refine⟨e*qp,H.mul_mem (he BI _) FF,fun r c hc => ?_,?_,?_⟩
        · rw[vT]
          have h0:(qp*A).1 j8 c=0:=by rw[CM j8 c hc,aA (fun h=>by subst h;exact fa k hc)]
          simp[h0,CM r c hc]
        · rw[vT,jS BI.symm,j2,CX]
        · intro r hr;rcases dj.mp hr with rfl | w4
          · rw[vT,kE rfl,CX,jW,lO]
          · rw[vT,jS (fun h=>Kq (by subst h;exact w4)),j2,EB r w4]
    obtain⟨qp,FF,CM,CX,EB⟩:=Lo clearList
      (fun r hr=>by simpa using (iY.mp hr).2)
      ((ds n).filter _)
    refine⟨qp,FF,fun r c hc => ?_⟩;rcases gE.mp hc with oz | mT
    · exact CM r c oz
    · have F6:c=j8:=d1 mT;subst F6
      by_cases ph:r=j8
      · subst ph;rw[CX,a0]
      · rw[EB r (iY.mpr ⟨ee r,Ub ph⟩),aA ph]
 obtain⟨h,hh,n9⟩:=F0 n nf;have hhA:h*A=1:=aP (jg fun r c=>n9 r c c.2);have hA:A=h⁻¹:=eq_inv_of_mul_eq_one_right hhA;rw[hA];exact H.inv_mem hh
lemma oJ [rs K]:aV
    ({ g:Sp n K | ∃(B:j7 (jF n) (jF n) K) (hB:Bᵀ=B),g=mP B hB} ∪
     { g:Sp n K | ∃ j:jF n,g=nw j}) = ⊤ := by
 let qw:=aV
  ({ g:Sp n K | ∃(B:j7 (jF n) (jF n) K) (hB:Bᵀ=B),g=mP B hB} ∪
   { g:Sp n K | ∃ j:jF n,g=nw j})
 have hn:∀ B hB,mP B hB∈qw:=fun B hB=>aC (cq ⟨B,hB,rfl⟩);have hw:∀ j,nw j∈qw:=fun j=>aC (cI ⟨j,rfl⟩);have IT:ls∈qw:=by
  rw[pv];exact qw.list_prod_mem fun x hx=>by rcases cH.mp hx with ⟨j,_,rfl⟩;exact hw j
 have Dm:∀ j x,mj j x∈qw:=fun j x=>hn _ _;have No:∀ j y,lW j y∈qw:=fun j y=>by
  have:lW j y=nw j*mj j (-y)*(nw j)⁻¹:=by simpa[oB] using (oP j 1 (-y)).symm
  rw[this];exact qw.mul_mem (qw.mul_mem (hw j) (Dm j _)) (qw.inv_mem (hw j))
 have hm:∀ A:ad (jF n) K,mm A∈qw:=by
  intro A
  have o0:A∈aV
      ({ g:ad (jF n) K | ∃(j:jF n) (a:Kˣ),g=kP j a} ∪
       { g | ∃(i j:jF n) (kc:i≠j) (t:K),g=nI kc t}):=by
    rw[nP];trivial
  induction o0 using bC with
  | mem _ hx =>
    rcases hx with ⟨j,a,rfl⟩ | ⟨i,j,kc,t,rfl⟩
    · rw[<-mW,qJ]
      exact qw.mul_mem (qw.mul_mem (qw.mul_mem (Dm j _) (No j _)) (Dm j _)) (qw.inv_mem (hw j))
    · have Ku:=qI kc t
      have:mm (nI kc t)=(nw j)⁻¹*mP (-n7 kc t) (by rw[bE,lz])*nw j:=by rw[<-Ku];group
      rw[this];exact qw.mul_mem (qw.mul_mem (qw.inv_mem (hw j)) (hn _ _)) (hw j)
  | one=>rw[kD];exact qw.one_mem
  | mul _ _ _ _ h1 h2=>rw[jM];exact qw.mul_mem h1 h2
  | inv _ _ h1=>rw[kO];exact qw.inv_mem h1
 have Tl:∀ g,g∈j4 n K->g∈qw:=fun g hg=>by rw[na hg];exact qw.mul_mem (qw.mul_mem (qw.mul_mem (hn _ _) (hm _)) IT) (hn _ _)
 rw[Cm];intro g _;obtain⟨t,ht⟩:=pL [g];have Mw:g*mP (ao t) (bt t)*ls∈qw:=Tl _ (ht g (by simp))
 have:g=(g*mP (ao t) (bt t)*ls)*ls⁻¹*(mP (ao t) (bt t))⁻¹:=by group
 rw[this];exact qw.mul_mem (qw.mul_mem Mw (qw.inv_mem IT)) (qw.inv_mem (hn _ _))
lemma wh {Mp:Type u}[oI Mp]
   (j5:Mp →* Sp n K) (_:j5.ker<=bm Mp) (_:ay j5.ker=2)
   (ζ:Mp) (xi:ζ∈j5.ker) (w5:∀ z∈j5.ker,z=1\/z=ζ)
   (j:jF n) (up um:K->Mp)
   (CB:∀ x,j5 (up x)=mj j x) (CE:∀ y,j5 (um y)=lW j y)
   (w:Kˣ->Mp) (hw:∀ a:Kˣ,w a=up (a:K)*um (-(a:K)⁻¹)*up (a:K))
   (h:Kˣ->Mp) (hh:∀ a:Kˣ,h a=w a*(w 1)⁻¹) :
   ∀ g∈aV ({ζ} ∪ bR up ∪ bR um),∃(e:Bool) (x y:K) (a:Kˣ) (z:K),g=(if e then ζ else 1)*up x*um y*h a*up z:=by
 let m7:K->K->K->K->j7 (jF n⊕jF n) (jF n⊕jF n) K:=fun α β γ δ=>aW (1+(α - 1)•jR j) (β • jR j) (γ • jR j) (1+(δ - 1)•jR j)
 have q3:∀ sP wa m6 zN sO v9 xb zM:K,m7 sP wa m6 zN*m7 sO v9 xb zM=m7 (sP*sO+wa*xb) (sP*v9+wa*zM) (m6*sO+zN*xb) (m6*v9+zN*zM):=fun _ _ _ _ _ _ _ _ => by
   simp only[m7,af]
   ext (r | r) (c | c) <;>
     simp[ly,lM,kR,oo]<;>ring
 have DC:∀ g∈aV ({ζ} ∪ bR up ∪ bR um),∃ α β γ δ:K,α*δ - β*γ=1/\(j5 g).1=m7 α β γ δ:=by
   intro g hg;induction hg using bC with
   | mem _ hm =>
     rcases hm with (rfl | ⟨x,rfl⟩) | ⟨y,rfl⟩
     · exact⟨1,0,0,1,by ring,by rw[bN.mp xi];simp[m7,bz]⟩
     · exact⟨1,x,0,1,by ring,by rw[CB];simp[m7,mj,mP]⟩
     · exact⟨1,0,y,1,by ring,by rw[CE];simp[m7,lW]⟩
   | one=>exact⟨1,0,0,1,by ring,by rw[kD];simp[m7,bz]⟩
   | mul u v _ _ ih1 ih2 =>
     obtain⟨sP,wa,m6,zN,hd1,Ek⟩:=ih1;obtain⟨sO,v9,xb,zM,O6,GR⟩:=ih2;refine⟨sP*sO+wa*xb,sP*v9+wa*zM,m6*sO+zN*xb,m6*v9+zN*zM,?_,?_⟩
     · calc (sP*sO+wa*xb)*(m6*v9+zN*zM) -
               (sP*v9+wa*zM)*(m6*sO+zN*xb)
             = (sP*zN-wa*m6)*(sO*zM-v9*xb):=by ring
           _ = 1:=by rw[hd1,O6,jW]
     · rw[jM,be,Ek,GR,q3]
   | inv u _ ih =>
     obtain⟨α,β,γ,δ,u8,he⟩:=ih;refine⟨δ,-β,-γ,α,by linear_combination u8,?_⟩;have nu:(j5 u).1*m7 δ (-β) (-γ) α=1:=by
       rw[he,q3];have e1:α*δ+β * -γ=1:=by linear_combination u8
       have e2:α * -β+β*α=0:=by ring
       have e3:γ*δ+δ * -γ=0:=by ring
       have e4:γ * -β+δ*α=1:=by linear_combination u8
       rw[e1,e2,e3,e4];simp[m7,bz]
     have Ot:(j5 u⁻¹).1*(j5 u).1=1:=by rw[<-be,<-jM,o8,kD];rfl
     calc (j5 u⁻¹).1=(j5 u⁻¹).1*((j5 u).1*m7 δ (-β) (-γ) α):=by rw[nu,bu]
       _ = ((j5 u⁻¹).1*(j5 u).1)*m7 δ (-β) (-γ) α:=by rw[az]
       _ = m7 δ (-β) (-γ) α:=by rw[Ot,bP]
 have DS:∀ a:Kˣ,(j5 (h a)).1=m7 (a:K) 0 0 ((a:K)⁻¹):=fun a=>by
   have Uh:∀ b:Kˣ,j5 (w b)=qJ j b:=fun b=>by rw[hw,jM,jM,CB,CE];rfl
   rw[hh,jM,kO,Uh a,Uh 1,oB,mW];simp only[mm,cB,cX,m7,r7];congr 1
   · ext r c;simp only[kP,bO,dD,cf,eh,av,ak,bs,jR,ah,mJ]
     by_cases ph:r=c
     · subst ph;by_cases nY:r=j
       · subst nY;simp
       · simp[nY,bA nY]
     · simp[ph,show ¬(j=r/\j=c) from fun ⟨e1,e2⟩=>ph (e1.symm.trans e2)]
   · rw[tJ];ext r c
     simp only[kP,bO,aZ,dD,cf,eh,al,av,ak,bs,jR,ah,mJ];by_cases ph:r=c
     · subst ph;by_cases nY:r=j
       · subst nY;simp
       · simp[nY,bA nY]
     · simp[ph,bA ph,show ¬(j=r/\j=c) from fun ⟨e1,e2⟩=>ph (e1.symm.trans e2)]
 intro g hg;obtain⟨α,β,γ,δ,u8,HK⟩:=DC g hg;obtain⟨x,y,a,z,vV⟩:∃(x y:K) (a:Kˣ) (z:K),(j5 (up x*um y*h a*up z)).1=m7 α β γ δ:=by
   by_cases P8:α≠0
   · refine⟨0,γ*α⁻¹,ag α P8,α⁻¹ * β,?_⟩
     simp only[jM,be,CB,CE,DS];have h0:(mj j (0:K)).1=m7 1 0 0 1:=by simp[mj,mP,m7]
     have h1:(lW j (γ*α⁻¹)).1=m7 1 0 (γ*α⁻¹) 1:=by simp[lW,m7]
     have h2:(mj j (α⁻¹ * β)).1=m7 1 (α⁻¹ * β) 0 1:=by simp[mj,mP,m7]
     rw[h0,h1,h2,q3,q3,q3];congr 1<;>simp only[dX,ky,jV,jT,jW,j2,kv]<;>field_simp
     linear_combination -u8
   · push Not at P8;subst P8
     have Ml:γ≠0:=fun h0=>by simp[h0] at u8
     have QX:β = -γ⁻¹:=by apply sV Ml;rw[sf,lZ Ml];linear_combination -u8
     refine⟨-γ⁻¹,γ,1,γ⁻¹*(δ - 1),?_⟩;simp only[jM,be,CB,CE,DS,bF,pO];have h0:(mj j (-γ⁻¹)).1=m7 1 (-γ⁻¹) 0 1:=by simp[mj,mP,m7]
     have h1:(lW j γ).1=m7 1 0 γ 1:=by simp[lW,m7]
     have h2:(mj j (γ⁻¹*(δ - 1))).1=m7 1 (γ⁻¹*(δ - 1)) 0 1:=by simp[mj,mP,m7]
     rw[h0,h1,h2,q3,q3,q3,QX];congr 1<;>(field_simp;ring)
 let u:=up x*um y*h a*up z
 have hgk:g*u⁻¹∈j5.ker:=by rw[bN,jM,kO,mul_inv_eq_one];exact ac (HK.trans vV.symm)
 rcases w5 _ hgk with h1 | hζ
 · exact⟨false,x,y,a,z,by simp[jC,nc h1,u]⟩
 · exact⟨true,x,y,a,z,by simp[jC,lI hζ,u]⟩
end S7
section S5
variable {G Mp:Type u}[oI G][oI Mp] (j5:Mp →* G)
lemma pS (kp:ay j5.ker=2) {k:Mp} (hk:k∈j5.ker) :
  k^2=1:=by
 have:sQ j5.ker:=gq (by omega)
 let _:ll j5.ker:=ar _
 have h:(⟨k,hk⟩:j5.ker)^bl j5.ker=1:=pow_card_eq_one;rw[<-bj,kp] at h;simpa using jI aI h
lemma oV (km:aO j5) (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2)
  {p:kK} (hp:Odd p) {g:G} (hg:g^p=1) :
  ∃! x:Mp,j5 x=g/\x^p=1:=by
 obtain⟨y,rfl⟩:=km g;have JO:(y^p)^2=1:=pS j5 kp (by rw[bN,mU,hg]);rcases hp with ⟨r,rfl⟩;let x:Mp:=y^(2*r+2)
 have Cy:j5 x=j5 y:=by change j5 (y^((2*r+1)+1))=j5 y;rw[lC,jM,mU,hg,jT]
 have EE:x^(2*r+1)=1:=by
  simp only[x];rw[<-o3,show (2*r+2)*(2*r+1)=(2*r+1)*2*(r+1) by ring,
   o3,o3,JO,pt]
 refine⟨x,⟨Cy,EE⟩,fun x' ⟨Q9,Q8⟩ => ?_⟩;have hk:x'*x⁻¹∈j5.ker:=by rw[bN,jM,kO,Q9,Cy,j1]
 have Mr:(x'*x⁻¹)^2=1:=pS j5 kp hk;have nT:yP x' x⁻¹:=by
  have hc:(x'*x⁻¹)*x=x*(x'*x⁻¹):=(cC.mp (kt hk) x).symm;have Q6:x'*x=x*x':=by simpa[jC] using jI (· * x) hc
  exact (show yP x' x from Q6).inv_right
 have Sq:(x'*x⁻¹)^(2*r+1)=1:=by rw[nT.mul_pow,Q8,vz,EE,pO,jW]
 exact nc (calc
  x'*x⁻¹=((x'*x⁻¹)^(2*r))⁻¹*(x'*x⁻¹)^(2*r+1):=by rw[lC];group
  _ = 1:=by rw[Sq,jW,o3,Mr,pt,pO])
noncomputable def mf (km:aO j5) (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2)
  {p:kK} (hp:Odd p) (g:G) (hg:g^p=1):Mp :=
 (oV j5 km kt kp hp hg).choose
lemma lT (km:aO j5) (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2)
  {p:kK} (hp:Odd p) (g:G) (hg:g^p=1) :
  j5 (mf j5 km kt kp hp g hg)=g :=
 (oV j5 km kt kp hp hg).choose_spec.1.1
lemma px (km:aO j5) (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2)
  {p:kK} (hp:Odd p) (g:G) (hg:g^p=1) :
  (mf j5 km kt kp hp g hg)^p=1 :=
 (oV j5 km kt kp hp hg).choose_spec.1.2
lemma lG (km:aO j5) (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2)
  {p:kK} (hp:Odd p) {g:G} (hg:g^p=1) {x:Mp}
  (Hg:j5 x=g) (hx2:x^p=1) :
  x=mf j5 km kt kp hp g hg :=
 (oV j5 km kt kp hp hg).choose_spec.2 x ⟨Hg,hx2⟩
lemma vJ (km:aO j5) (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2)
  {p:kK} (hp:Odd p) {g:G} (hg:g^p=1) {y:Mp} (hy:j5 y=g) :
  mf j5 km kt kp hp g hg=y^(p+1):=by
 symm;refine lG j5 km kt kp hp hg
  (by rw[lC,jM,mU,hy,hg,jT]) ?_
 have uW:(y^p)^2=1:=pS j5 kp (by rw[bN,mU,hy,hg]);rcases hp with ⟨r,rfl⟩
 rw[<-o3,show (2*r+1+1)*(2*r+1)=(2*r+1)*2*(r+1) by ring,
  o3,o3,uW,pt]
lemma lb (km:aO j5) (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2)
  {p:kK} (hp:Odd p) (m:Mp) {g g':G} (hg:g^p=1) (Mw:g' ^ p=1)
  (mT:j5 m*g*(j5 m)⁻¹=g') :
  m*mf j5 km kt kp hp g hg*m⁻¹ =
   mf j5 km kt kp hp g' Mw :=
 lG j5 km kt kp hp Mw
  (by rw[jM,jM,kO,lT,mT])
  (by rw[tN,px,jW,j1])
lemma nE (km:aO j5) (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2)
  {p:kK} (hp:Odd p) {o6 pK g₁₂:G}
  (h₁:o6^p=1) (h₂:pK^p=1) (Cs:g₁₂^p=1)
  (nT:o6*pK=pK*o6) (nu:o6*pK=g₁₂) :
  mf j5 km kt kp hp o6 h₁*mf j5 km kt kp hp pK h₂ =
   mf j5 km kt kp hp g₁₂ Cs:=by
 set mY:=mf j5 km kt kp hp o6 h₁;set nG:=mf j5 km kt kp hp pK h₂;have Ga:nG*mY*nG⁻¹*mY⁻¹∈j5.ker:=by simp[bN,mY,nG,lT,<-nT]
 have Io:yP (nG*mY*nG⁻¹*mY⁻¹) mY:=(cC.mp (kt Ga) mY).symm;have CY:(nG*mY*nG⁻¹*mY⁻¹)^p=1:=by
  have h1:(nG*mY*nG⁻¹)^p=1:=by rw[tN,px,jW,j1]
  rw[show nG*mY*nG⁻¹=(nG*mY*nG⁻¹*mY⁻¹)*mY by group,
   Io.mul_pow,px,jW] at h1
  exact h1
 have Pe:(nG*mY*nG⁻¹*mY⁻¹)^2=1:=pS j5 kp Ga;have wd:nG*mY*nG⁻¹*mY⁻¹=1:=by
  rcases hp with ⟨r,rfl⟩
  calc _ = ((nG*mY*nG⁻¹*mY⁻¹)^(2*r))⁻¹*(nG*mY*nG⁻¹*mY⁻¹)^(2*r+1):=by
        rw[lC];group
    _ = 1:=by rw[CY,jW,o3,Pe,pt,pO]
 have JR:yP mY nG:=by
  have:nG*mY=mY*nG:=by simpa[jC] using jI (· * (mY*nG)) wd
  exact this.symm
 exact lG j5 km kt kp hp Cs
  (by rw[jM,lT,lT,nu])
  (by rw[JR.mul_pow,px,px,jW])
lemma pD [jO G][jO Mp][k1 Mp] (t1:nM j5) (km:aO j5) (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2)
   {p:kK} (hp:Odd p) {X:Type*}[jO X]
   (f:X->G) (hf:jH f) (Qm:∀ x,(f x)^p=1) :
   jH (fun x=>mf j5 km kt kp hp (f x) (Qm x)):=by
 rw[continuous_def];intro U hU;rw[isOpen_iff_forall_mem_open];intro kW Cx;obtain⟨oj,rS⟩:=km (f kW);obtain⟨_,qg,wH,Ce,_,H,hH⟩:=t1 (f kW);let xa:j5 ⁻¹' {f kW}:=(H ⟨oj,by change j5 oj∈qg;rwa[rS]⟩).2;let Gz:f ⁻¹' qg->Mp:=fun x=>(H.symm (⟨f x.1,x.2⟩,xa)).1^(p+1)
 have zy:jH Gz:=(continuous_subtype_val.comp (H.symm.continuous.comp
    ((aB (hf.comp jZ) _).prodMk j6))).pow (p+1)
 have wV:∀ x:f ⁻¹' qg,Gz x=mf j5 km kt kp hp (f x.1) (Qm x.1):=fun x=>(vJ j5 km kt kp hp (Qm x.1) (by
    have:=(hH (H.symm (⟨f x.1,x.2⟩,xa))).symm;rwa[H.apply_symm_apply] at this)).symm
 obtain⟨W,Is,A1⟩:=isOpen_induced_iff.mp (hU.preimage zy);refine⟨W ∩ f ⁻¹' qg,fun x ⟨hxW,Uf⟩ => ?_,Is.inter (Ce.preimage hf),?_,wH⟩
 · have Ug:(⟨x,Uf⟩:f ⁻¹' qg)∈Gz ⁻¹' U:=A1 ▸ hxW
   change mf j5 km kt kp hp (f x) (Qm x)∈U;rwa[<-wV ⟨x,Uf⟩]
 · have Ug:(⟨kW,wH⟩:f ⁻¹' qg)∈Gz ⁻¹' U:=by
    change Gz ⟨kW,wH⟩∈U;rwa[wV]
   rwa[<-A1] at Ug
lemma oR {G H:Type u}[oI G][oI H]
  (j5:G →* H) (km:aO j5)
  (kt:j5.ker<=bm G) (kp:ay j5.ker=2)
  {p:kK} (lj:Odd p) {x y:H} (hx:x^p=1) (hy:y^p=1) (hc:x*y=y*x) :
  mf j5 km kt kp lj x hx*mf j5 km kt kp lj y hy =
   mf j5 km kt kp lj y hy*mf j5 km kt kp lj x hx:=by
 set lx:=mf j5 km kt kp lj x hx;have h1:j5 lx*y*(j5 lx)⁻¹=y:=by rw[lT j5 km kt kp lj x hx,hc,IJ]
 exact lI (lb j5 km kt kp lj lx hy hy h1)
end S5
section S6
variable {K:Type u}[nQ K]
def mC (n:kK) (K:Type u) [nQ K]:pF (ad (jF n) K) where
 carrier:={ A | (∀ i:jF n,A.1 i i=1)/\(∀ i j:jF n,i < j->A.1 i j=0)}
 one_mem':=⟨fun _ => a0 _,fun _ _ h=>aA h.ne⟩
 mul_mem' {a b} ha hb:=⟨fun i=>by
  change ∑ k:jF n,a.1 i k*b.1 k i=1;rw[ap i,ha.1 i,hb.1 i,jW]
  · intro k _ Qj
    rcases nm Qj with oz | t8
    · rw[hb.2 k i oz,jV]
    · rw[ha.2 i k t8,ky]
  · intro h;exact lV (ae i) h,
  fun i j kc=>by
    change ∑ k:jF n,a.1 i k*b.1 k j=0;refine aL fun k _ => ?_;by_cases Uy:i < k
    · rw[ha.2 i k Uy,ky]
    · have hkj:k < j:=mb (not_lt.mp Uy) kc
      rw[hb.2 k j hkj,jV]⟩
 inv_mem' {a} ha:=by
  have NP:∀ m:kK,∀ i:jF n,i.val=m->(a⁻¹).1 i i=1 /\ ∀ j:jF n,i < j->(a⁻¹).1 i j=0:=by
    intro m;induction m using du with
    | h m ih =>
      intro i Sw;have s7:∀ j:jF n,i≠j->(∀ k:jF n,k < i->(a⁻¹).1 k j=0)->(a⁻¹).1 i j=0:=by
       intro j kc qE;have nu:∑ k:jF n,a.1 i k*(a⁻¹).1 k j=0:=by
        have h1:(a.1*(a⁻¹).1) i j=(1:j7 (jF n) (jF n) K) i j :=
         ki (ki (jI (fun u:ad (jF n) K=>u.1) (j1 a)) i) j
        rwa[au,aA kc] at h1
       rw[<-bf _ _ (ae i),ha.1 i,jT] at nu;have AB:∑ k∈an.erase i,a.1 i k*(a⁻¹).1 k j=0:=aL fun k hk=>by
         rcases nm (bv.mp hk).1 with oz | t8
         · rw[qE k oz,jV]
         · rw[ha.2 i k t8,ky]
       rwa[AB,j2] at nu
      have N6 : ∀ j:jF n,i < j->(a⁻¹).1 i j=0:=fun j kc=>s7 j kc.ne fun k Qj=>(ih k.val (Sw ▸ Qj) k rfl).2 j (lt_trans Qj kc);have vl:(a⁻¹).1 i i=1:=by
       have nu:∑ k:jF n,a.1 i k*(a⁻¹).1 k i=1:=by
        have h1:(a.1*(a⁻¹).1) i i=(1:j7 (jF n) (jF n) K) i i :=
         ki (ki (jI (fun u:ad (jF n) K=>u.1) (j1 a)) i) i
        rwa[au,a0] at h1
       rw[<-bf _ _ (ae i),ha.1 i,jT] at nu;have AB:∑ k∈an.erase i,a.1 i k*(a⁻¹).1 k i=0:=aL fun k hk=>by
         rcases nm (bv.mp hk).1 with oz | t8
         · rw[(ih k.val (Sw ▸ oz) k rfl).2 i oz,jV]
         · rw[ha.2 i k t8,ky]
       rwa[AB,j2] at nu
      exact⟨vl,N6⟩
  exact⟨fun i=>(NP i.val i rfl).1,fun i j kc=>(NP i.val i rfl).2 j kc⟩
def kB {n:kK} (c:jF n) (v:jF n->K) (hv:∀ i:jF n,i<=c->v i=0) :
  ad (jF n) K :=
 eG
  (1+bK fun i j=>if j=c then v i else 0)
  (1+bK fun i j=>if j=c then -v i else 0)
  (by
   have uW:(bK fun i j:jF n=>if j=c then v i else 0)*(bK fun i j:jF n=>if j=c then -v i else 0)=0:=by ext r s;simp[au,hv c nf]
   ext r s;simp only[ly,lM,jW,jT,uW,j2,av,aT];split_ifs<;>ring)
lemma nF {n:kK} (c:jF n) (v:jF n->K) (hv:∀ i,i<=c->v i=0) :
   kB c v hv∈mC n K :=
 ⟨fun i=>by
    change (1:j7 (jF n) (jF n) K) i i+(if i=c then v i else 0)=1;rw[a0];by_cases h:i=c<;>simp[h,hv c nf],
  fun i j kc=>by
    change (1:j7 (jF n) (jF n) K) i j+(if j=c then v i else 0)=0;rw[aA kc.ne,kv];by_cases h:j=c
    · rw[kE h];exact hv i (h ▸ kc.le)
    · exact jS h⟩
lemma on {n:kK} (c:jF n) (qy qj:jF n->K)
  (h₁:∀ i,i<=c->qy i=0) (h₂:∀ i,i<=c->qj i=0) :
  kB c (qy+qj) (fun i hi=>by simp[h₁ i hi,h₂ i hi]) =
   kB c qy h₁*kB c qj h₂:=by
 apply aP;have uW:(bK fun i j:jF n=>if j=c then qy i else 0)*(bK fun i j:jF n=>if j=c then qj i else 0)=0:=by ext r s;simp[au,h₂ c nf]
 ext r s;simp[kB,ly,lM,uW];split_ifs<;>ring
lemma pg {n:kK} (c:jF n) (v:jF n->K) (hv:∀ i,i<=c->v i=0) :
  (kB c v hv)^jY K=1:=by
 have:∀ k:kK,(kB c v hv)^k =
   kB c ((k:K)•v) (fun i hi=>by simp[hv i hi]):=fun k=>by
  induction k with
  | zero=>apply aP;ext r s;simp[kB]
  | succ k ih =>
   rw[lC,ih,<-on];apply aP;ext r s;simp[kB];split_ifs<;>ring
 rw[this];apply aP;ext r s;simp[kB]
lemma ti {n:kK}[jO K][nn K] (lj:Odd (jY K))
  {Mp:Type u}[oI Mp][jO Mp][k1 Mp]
  (j5:Mp →* Sp n K) (t1:nM j5) (km:aO j5)
  (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2) :
  ∃ sL:mC n K →* Mp,jH sL/\(∀ L:mC n K,j5 (sL L)=mm L.1)/\(∀(L:mC n K) (GT:(mm L.1)^jY K=1),sL L=mf j5 km kt kp lj (mm L.1) GT):=by
 let p:=jY K
 let mu:kK->pF (ad (jF n) K):=fun k =>
  { carrier:={ L | L∈mC n K /\ ∀ i j:jF n,j < i->j.val < k->L.1 i j=0}
    one_mem':=⟨(mC n K).one_mem,fun i j tB _ => aA tB.ne'⟩
    mul_mem':=fun {a b} ha hb=>⟨(mC n K).mul_mem ha.1 hb.1,fun i j tB BR=>by
     change ∑ r:jF n,a.1 i r*b.1 r j=0;refine aL fun r _ => ?_;rcases qA r j with nY | nY | Op
     · rw[hb.1.2 r j nY,jV]
     · rw[nY,ha.2 i j tB BR,ky]
     · rcases qA i r with hir | rfl | tz
       · rw[ha.1.2 i r hir,ky]
       · rw[hb.2 i j tB BR,jV]
       · rw[hb.2 r j Op BR,jV]⟩
    inv_mem':=fun {a} ha=>⟨(mC n K).inv_mem ha.1,fun i j tB BR=>by
     have Ux:=(mC n K).inv_mem ha.1;have nu:∑ r:jF n,(a⁻¹).1 i r*a.1 r j=0:=by
       have h0:(a⁻¹.1*a.1) i j=(1:j7 (jF n) (jF n) K) i j:=by change (a.inv*a.val) _ _ = _;rw[a.inv_val]
       rwa[au,aA tB.ne'] at h0
     rw[<-bf _ _ (ae j),ha.1.1 j,jW] at nu;have AB:∑ r∈an.erase j,(a⁻¹).1 i r*a.1 r j=0:=aL fun r hr=>by
         rcases nm (bv.mp hr).1 with oz | t8
         · rw[ha.1.2 r j oz,jV]
         · rw[ha.2 r j t8 BR,jV]
     rwa[AB,j2] at nu⟩}
 have sl:∀ d:kK,∀ k:kK,k<=n->n-k=d -> ∃ s:mu k →* Mp,jH s/\(∀ L:mu k,j5 (s L)=mm L.1)/\(∀(g:Mp) (A:ad (jF n) K),j5 g=mm A -> ∀(L L':mu k),A*L.1*A⁻¹=L'.1->(∀ r:kK,k<=r -> ∀ X∈mu r,A*X*A⁻¹∈mu r)->g*s L*g⁻¹=s L')/\(∀ L:mu k,∃ l:oe (mC n K),L.1=(l.map aI).prod/\(∀ X∈l,X.1^p=1)/\s L=(l.map (fun X=>by classical exact if hX:(mm X.1)^p=1 then mf j5 km kt kp lj (mm X.1) hX else 1)).prod):=by
  intro d;induction d with
  | zero =>
    intro k hk hd;have h1:∀ L:mu k,L.1=1:=fun L=>aP (jg fun i j=>by
     rcases qA i j with kc | rfl | tB
     · change L.1.1 i j=(1:j7 _ _ K) i j;rw[L.2.1.2 i j kc,aA kc.ne]
     · change L.1.1 i i=(1:j7 _ _ K) i i;rw[L.2.1.1 i,a0]
     · change L.1.1 i j=(1:j7 _ _ K) i j;rw[L.2.2 i j tB (by omega),aA tB.ne'])
    refine⟨1,j6,fun L=>by change j5 1=mm L.1;rw[kD,h1 L,kD],fun g _ _ _ _ _ _ => by change g*1*g⁻¹=1;group,fun L=>⟨[],by simp[h1 L],by simp,rfl⟩⟩
  | succ d ih =>
    intro k hk hd;have oz:k < n:=by omega
    obtain⟨s',E3,Az,E4,HC⟩:=ih (k+1) (by omega) (by omega);let j8:jF n:=⟨k,oz⟩
    let mM:mu k->(jF n->K):=fun L i=>if j8 < i then L.1.1 i j8 else 0
    have ri:∀ L i,i<=j8->mM L i=0:=fun L i hi=>by simp[mM,not_lt.mpr hi]
    let ni:mu k->ad (jF n) K:=fun L=>kB j8 (mM L) (ri L)
    have vW:∀ L:mu k,ni L∈mu k:=fun L=>⟨nF j8 _ _,fun i j tB BR=>by
       have KT:j≠j8:=fun h=>by subst h;exact fa k BR
       change (1:j7 _ _ K) i j+(if j=j8 then mM L i else 0)=0;rw[aA tB.ne',jS KT,j2]⟩
    have DB:∀ L:mu k,(ni L)⁻¹*L.1∈mu (k+1):=fun L=>by
     have Uu:(ni L)⁻¹*L.1∈mu k:=(mu k).mul_mem ((mu k).inv_mem (vW L)) L.2;refine⟨Uu.1,fun i j tB St => ?_⟩;rcases gE.mp St with BR | Su
     · exact Uu.2 i j tB BR
     · have KT:j=j8:=d1 Su;subst KT
       change ∑ r:jF n,((ni L)⁻¹).1 i r*L.1.1 r j8=0
       have Pb:(ni L)⁻¹=kB j8 (-mM L) (fun r hr=>by simp[ri L r hr]) :=
         kQ (by
           rw[<-on];apply aP;ext r s;simp[kB])
       rw[Pb]
       have:∑ r:jF n,(kB j8 (-mM L) (fun r hr=>by simp[ri L r hr])).1 i r*L.1.1 r j8 =
           L.1.1 i j8+(-mM L i)*L.1.1 j8 j8:=by
         simp[kB,ly,bc,ak]
       rw[this,L.2.1.1 j8,jW];simp[mM,tB]
    have rM:∀(R:mu (k+1)) (v:jF n->K) (hv:∀ i,i<=j8->v i=0),∃ JY:(∀ i,i<=j8->(R.1.1.mulVec v) i=0),R.1*kB j8 v hv*R.1⁻¹=kB j8 (R.1.1.mulVec v) JY:=by
     intro R v hv;have JY : ∀ i,i<=j8->(R.1.1.mulVec v) i=0:=fun i hi=>by
       change ∑ r:jF n,R.1.1 i r*v r=0;refine aL fun r _ => ?_;by_cases ph:r<=j8
       · rw[hv r ph,jV]
       · rw[R.2.1.2 i r (mb hi (not_le.mp ph)),ky]
     refine⟨JY,aP ?_⟩;have Qy:∀ r s:jF n,(if r=j8 then v r else v r)|>fun _ => (if r=j8 then (R.1⁻¹).1 r s else 0)=if r=j8/\s=j8 then 1 else 0:=by
       intro r s;have LQ:=(mu (k+1)).inv_mem R.2;by_cases ph:r=j8
       · subst ph
         rcases qA j8 s with oz | rfl | t8
         · simp[LQ.1.2 j8 s oz,oz.ne']
         · simp[LQ.1.1 j8]
         · simp[t8.ne,LQ.2 j8 s t8 (lt_trans t8 (cJ k))]
       · simp[ph]
     have LQ:=(mu (k+1)).inv_mem R.2
     have hM:R.1.1*(bK fun i j=>if j=j8 then v i else 0)*(R.1⁻¹).1 =
         bK fun i j=>if j=j8 then (R.1.1.mulVec v) i else 0:=by
       ext i s
       have h1:(R.1.1*(bK fun a b=>if b=j8 then v a else 0)*(R.1⁻¹).1) i s =
           (R.1.1.mulVec v) i*(R.1⁻¹).1 j8 s:=by
         simp[au,bb,jD,dq]
       rw[h1];rcases qA j8 s with oz | rfl | t8
       · simp[LQ.1.2 j8 s oz,oz.ne']
       · simp[LQ.1.1 j8]
       · have yu:s.val < k+1:=Nat.lt_succ_of_le (IK t8)
         simp[t8.ne,LQ.2 j8 s t8 yu]
     change R.1.1*(1 + _)*(R.1⁻¹).1=1 + _;rw[lM,jW,ly,show R.1.1*(R.1⁻¹).1=1 from jI (fun u:ad (jF n) K=>u.1) (j1 R.1),hM]
    have CY:∀(v:jF n->K) (hv:∀ i,i<=j8->v i=0),(mm (kB j8 v hv))^p=1:=fun v hv=>by rw[<-mU,pg,kD]
    let u3:∀(v:jF n->K) (hv:∀ i,i<=j8->v i=0),Mp:=fun v hv=>mf j5 km kt kp lj (mm (kB j8 v hv)) (CY v hv)
    have Dz:∀ qy qj h₁ h₂,u3 (qy+qj) (fun i hi=>by simp[h₁ i hi,h₂ i hi])=u3 qy h₁*u3 qj h₂:=by
     intro qy qj h₁ h₂;symm;refine nE j5 km kt kp lj (CY qy h₁) (CY qj h₂) _ ?_ ?_
     · rw[<-jM,<-jM,<-on,<-on]
       congr 2;exact k0 qy qj
     · rw[<-jM,<-on]
    have BH:∀(R:mu (k+1)) v hv,s' R*u3 v hv*(s' R)⁻¹=u3 (R.1.1.mulVec v) (rM R v hv).1:=by
     intro R v hv
     exact lb j5 km kt kp lj (s' R) (CY v hv) _
       (by rw[Az R,<-kO,<-jM,<-jM,(rM R v hv).2])
    let k9:mu k->mu (k+1):=fun L=>⟨(ni L)⁻¹*L.1,DB L⟩
    have AI:∀ lU mn:mu k,mM (lU*mn)=mM lU+(k9 lU).1.1.mulVec (mM mn):=by
     intro lU mn;have OP:lU.1=ni lU*(k9 lU).1:=by simp[k9]
     have OO:mn.1=ni mn*(k9 mn).1:=by simp[k9]
     obtain⟨JY,qe⟩:=rM (k9 lU) (mM mn) (ri mn)
     have tS:(lU*mn).1=kB j8 (mM lU+(k9 lU).1.1.mulVec (mM mn)) (fun i hi=>by simp[ri lU i hi,JY i hi]) *
         ((k9 lU).1*(k9 mn).1):=by
       change lU.1*mn.1 = _;rw[on (h₁:=ri lU) (h₂:=JY),<-qe]
       conv_lhs=>rw[OP,OO]
       dsimp only[ni];group
     have LS:(k9 lU).1*(k9 mn).1∈mu (k+1):=(mu (k+1)).mul_mem (k9 lU).2 (k9 mn).2;ext i;by_cases hi:j8 < i
     · have he:=ki (ki (jI (fun u:ad (jF n) K=>u.1) tS) i) j8
       change (lU*mn).1.1 i j8 = ∑ r:jF n,_ * ((k9 lU).1*(k9 mn).1).1 r j8 at he;rw[ap j8] at he
       · rw[LS.1.1 j8,jW] at he
         change (if j8 < i then (lU*mn).1.1 i j8 else 0)=mM lU i + _;rw[kE hi,he];change (1:j7 _ _ K) i j8+(if j8=j8 then _ else 0) = _;simp[aA hi.ne']
       · intro r _ ph
         rcases nm ph with oz | t8
         · rw[LS.1.2 r j8 oz,jV]
         · rw[LS.2 r j8 t8 (cJ k),jV]
       · intro h;exact lV (ae j8) h
     · simp[mM,hi,JY i (not_lt.mp hi)]
    have DJ:∀ lU mn:mu k,k9 (lU*mn)=k9 lU*k9 mn:=by
     intro lU mn;apply ac;apply mo (a:=ni (lU*mn));change ni (lU*mn)*((ni (lU*mn))⁻¹*(lU.1*mn.1))=ni (lU*mn)*((k9 lU).1*(k9 mn).1);rw[mS];have hc:ni (lU*mn)=ni lU*((k9 lU).1*ni mn*(k9 lU).1⁻¹):=by
       dsimp only[ni]
       have:kB j8 (mM (lU*mn)) (ri (lU*mn)) =
           kB j8 (mM lU+(k9 lU).1.1.mulVec (mM mn))
            (fun i hi=>by simp[ri lU i hi,(rM (k9 lU) (mM mn) (ri mn)).1 i hi]):=by
         apply aP;ext r s;simp[kB,AI lU mn]
       rw[this,on (h₁:=ri lU) (h₂:=(rM (k9 lU) (mM mn) (ri mn)).1),<-(rM (k9 lU) (mM mn) (ri mn)).2]
     rw[hc];simp[k9,jC]
    let s:mu k →* Mp :=
     { toFun:=fun L=>u3 (mM L) (ri L)*s' (k9 L)
       map_one':=by
         have wd:mm (ni 1)=1:=by
           have Ly:ni 1=1:=by apply aP;ext r s;simp[ni,kB,mM];rintro rfl D1;exact aA D1.ne'
           rw[Ly,kD]
         have h1:u3 (mM 1) (ri 1)=1:=(lG j5 km kt kp lj _ (by rw[kD,wd]) (pt p)).symm
         have yv:k9 1=1:=ac (by
           have Ly:ni 1=1:=by apply aP;ext r s;simp[ni,kB,mM];rintro rfl D1;exact aA D1.ne'
           simp[k9,Ly])
         rw[h1,yv,kD,jT]
       map_mul':=fun lU mn=>by
         have yu:u3 (mM (lU*mn)) (ri (lU*mn))=u3 (mM lU) (ri lU)*(s' (k9 lU)*u3 (mM mn) (ri mn)*(s' (k9 lU))⁻¹):=by
           rw[BH,<-Dz]
           exact (lG j5 km kt kp lj _
            (by rw[lT];congr 1;apply aP;ext r s;simp[kB,AI lU mn])
            (px ..)).symm
         rw[yu,DJ,jM];group}
    have y4:∀{m:kK},jH (fun L:mu m=>L.1.1) :=
     dP.comp jZ
    have uI:∀{m:kK} (f:mu k->ad (jF n) K),(∀ L,f L∈mC n K)->jH (fun L=>(f L).1)->jH (fun L=>((f L)⁻¹).1):=by
     intro _ f hf OL;have LE:∀ L,((f L)⁻¹).1=(f L).1.adjugate:=fun L=>by
       have hd:(f L).1.det=1:=(ck (f L).1 (hf L).2).trans
           (c7 fun i _ => (hf L).1 i)
       have hm:=jI (((f L)⁻¹).1 * ·) (show (f L).1*(f L).1.adjugate=1 by
         rw[Matrix.mul_adjugate,hd,nz])
       simpa[<-az,(f L).inv_val] using hm.symm
     refine (kh fun r c => ?_).congr fun L=>(LE L).symm;simp only[dE];exact co (kh fun a b=>by
       by_cases ha:a=c
       · subst ha;refine (j6:jH fun _:mu k=>(bo r (1:K):jF n->K) b).congr fun L => ?_
         exact (ki (gF (M:=(f L).1) (i:=a) (b:=(bo r (1:K):jF n->K))) b).symm
       · refine ((j9 a b).comp OL).congr fun L => ?_
         exact (ki (gX (M:=(f L).1) (b:=(bo r (1:K):jF n->K)) ha) b).symm)
    have vn:jH (fun L:mu k=>(ni L).1):=kh fun r c=>by
       change jH (fun L:mu k=>(1:j7 _ _ K) r c+if c=j8 then mM L r else 0);refine continuous_const.add ?_;by_cases hc:c=j8
       · by_cases hr:j8 < r
         · simp only[hc,hr,rn,mM];exact (j9 r j8).comp y4
         · simp only[hc,hr,rn,mM];exact j6
       · simp only[hc];exact j6
    have vo:jH (fun L:mu k=>((ni L)⁻¹).1):=uI (m:=k) ni (fun L=>(vW L).1) vn;have yG:jH (fun L:mu k=>mm (ni L)):=aB (kh fun r c=>by
       cases r with
       | inl r=>cases c with
         | inl c=>exact (j9 r c).comp vn
         | inr c=>exact j6
       | inr r=>cases c with
         | inl c=>exact j6
         | inr c=>exact (j9 c r).comp vo) _
    have B1:jH (fun L:mu k=>u3 (mM L) (ri L)):=pD j5 t1 km kt kp lj _ yG (fun L=>CY _ _);have B2:jH k9:=by refine aB ?_ _;have h1:jH (fun L:mu k=>(k9 L).1.1):=vo.matrix_mul y4;have h2:jH (fun L:mu k=>((k9 L).1⁻¹).1):=uI (m:=k) (fun L=>(k9 L).1) (fun L=>(k9 L).2.1) h1;exact (@cN (j7 (jF n) (jF n) K) _ _).continuous_iff.mpr (h1.prodMk (dM.comp h2))
    have vQ:jH s:=B1.mul (E3.comp B2);have xm:∀ L:mu k,j5 (s L)=mm L.1:=fun L=>by change j5 (u3 (mM L) (ri L)*s' (k9 L))=mm L.1;rw[jM,lT,Az];dsimp only[k9,ni];rw[jM,kO];group
    have Ko:∀ L:mu k,∃ l:oe (mC n K),L.1=(l.map aI).prod/\(∀ X∈l,X.1^p=1)/\s L=(l.map (fun X=>by classical exact if hX:(mm X.1)^p=1 then mf j5 km kt kp lj (mm X.1) hX else 1)).prod:=by
     intro L;obtain⟨l',KR,Sm,Sl⟩:=HC (k9 L);let IE:mC n K:=⟨ni L,(vW L).1⟩
     have LF:IE.1^p=1:=pg j8 (mM L) (ri L);have Ir:(mm IE.1)^p=1:=CY (mM L) (ri L);refine⟨IE :: l',?_,?_,?_⟩
     · simp only[a7,aU,<-KR,IE,k9,mS]
     · intro X hX;rcases dj.mp hX with rfl | h;exact LF;exact Sm X h
     · simp only[a7,aU,rp Ir,<-Sl];rfl
    have Hx:∀(g:Mp) (A:ad (jF n) K),j5 g=mm A -> ∀(L L':mu k),A*L.1*A⁻¹=L'.1->(∀ r:kK,k<=r -> ∀ X∈mu r,A*X*A⁻¹∈mu r)->g*s L*g⁻¹=s L':=by
     intro g A hg L L' L1 AG;have L7:A*ni L*A⁻¹∈mu k:=AG k nf _ (vW L);have wE:A*(k9 L).1*A⁻¹∈mu (k+1):=AG (k+1) (by omega) _ (k9 L).2;let C':mu k:=⟨A*ni L*A⁻¹,L7⟩
     let R':mu k:=⟨A*(k9 L).1*A⁻¹,⟨wE.1,fun i j tB BR=>wE.2 i j tB (by omega)⟩⟩
     have L2:L'=C'*R':=ac (by
       rw[<-L1];change A*L.1*A⁻¹=(A*ni L*A⁻¹)*(A*(k9 L).1*A⁻¹)
       have:L.1=ni L*(k9 L).1:=by simp[k9]
       (conv_lhs=>rw[this]);group)
     have RI:s R'=s' ⟨A*(k9 L).1*A⁻¹,wE⟩:=by
       change u3 (mM R') (ri R')*s' (k9 R') = _;have Aq:mM R'=0:=by
         ext i;by_cases hi:j8 < i
         · simp[mM,hi,R',wE.2 i j8 hi (cJ k)]
         · simp[mM,hi]
       have wd:ni R'=1:=by apply aP;ext r c;simp[ni,kB,Aq]
       have h1:u3 (mM R') (ri R')=1:=(lG j5 km kt kp lj _
           (by rw[kD];change 1=mm (ni R');rw[wd,kD]) (pt p)).symm
       have hr:k9 R'=⟨A*(k9 L).1*A⁻¹,wE⟩:=ac (by
         dsimp only[k9];rw[wd,pO,jT])
       rw[h1,jT,hr]
     have TU:(mm C'.1)^p=1:=by change (mm (A*ni L*A⁻¹))^p=1;rw[jM,jM,kO,tN,CY,jW,j1]
     have L9:C' ^ p=1:=ac (by
       change (A*ni L*A⁻¹)^p=1;rw[tN,pg,jW,j1])
     have RK:s C'=mf j5 km kt kp lj (mm C'.1) TU:=lG j5 km kt kp lj TU (xm C') (by rw[<-mU,L9,kD]);have Li:g*u3 (mM L) (ri L)*g⁻¹=s C':=by
       rw[RK]
       exact lb j5 km kt kp lj g (CY _ _) TU
         (by rw[hg,<-kO,<-jM,<-jM])
     have Lg:g*s' (k9 L)*g⁻¹=s R':=by rw[RI];exact E4 g A hg (k9 L) ⟨_,wE⟩ rfl (fun r hr=>AG r (by omega))
     rw[L2,jM,<-Li,<-Lg];change g*(u3 (mM L) (ri L)*s' (k9 L))*g⁻¹ = _;group
    exact⟨s,vQ,xm,Hx,Ko⟩
 obtain⟨s0,E2,E1,_,Qb⟩:=sl n 0 (fs n) (eH n)
 let GU:mC n K →* mu 0 :=
  { toFun:=fun L=>⟨L.1,L.2,fun _ _ _ h=>lV h (gh _)⟩
    map_one':=rfl
    map_mul':=fun _ _ => rfl}
 have DY:jH GU:=aB jZ _;let sL:mC n K →* Mp:=s0.comp GU
 have rU:∀ L,j5 (sL L)=mm L.1:=fun L=>E1 (GU L);have o2:∀(L:mC n K) (GT:(mm L.1)^p=1),sL L=mf j5 km kt kp lj (mm L.1) GT:=by
  intro L GT
  have PM:L^p=1:=ac (by
    have hm:mm (L.1^p)=1:=by rwa[mU]
    apply aP;ext r c;have h1:=ki (ki (jI aI hm) (aF r)) (aF c);change (L.1^p).1 r c=(1:j7 (jF n⊕jF n) (jF n⊕jF n) K) (aF r) (aF c) at h1;change (L.1^p).1 r c=(1:j7 (jF n) (jF n) K) r c;by_cases ph:r=c<;>(simp only[ak,aF.injEq,ph] at h1 ⊢;exact h1))
  exact lG j5 km kt kp lj GT (rU L) (by rw[<-mU,PM,kD])
 exact⟨sL,E2.comp DY,rU,o2⟩
lemma pj {n:kK} (L:mC n K) :
  ∃ l:oe (Σ c:jF n,{ v:jF n->K // ∀ i,i<=c->v i=0}),L.1=(l.map fun x=>kB x.1 x.2.1 x.2.2).prod /\ ∀ x∈l,∀ i:jF n,x.1.val+1=i.val->x.2.1 i=L.1 i x.1:=by
 have sl:∀ d k:kK,k<=n->n-k=d -> ∀ M:mC n K,(∀ i j:jF n,j < i->j.val < k->M.1 i j=0) -> ∃ l:oe (Σ c:jF n,{ v:jF n->K // ∀ i,i<=c->v i=0}),M.1=(l.map fun x=>kB x.1 x.2.1 x.2.2).prod/\(∀ x∈l,k<=x.1.val /\ ∀ i:jF n,x.1.val+1=i.val->x.2.1 i=M.1 i x.1):=by
  intro d;induction d with
  | zero =>
   intro k Ut hnk M hM;have hk:k=n:=by omega
   have h1:M.1=1:=by
     apply aP;ext i j;rcases qA i j with h | rfl | h
     · change M.1.1 i j=(1:j7 _ _ K) i j;rw[M.2.2 i j h,aA h.ne]
     · change M.1.1 i i=(1:j7 _ _ K) i i;rw[M.2.1 i,a0]
     · change M.1.1 i j=(1:j7 _ _ K) i j;rw[hM i j h (hk ▸ j.2),aA h.ne']
   exact⟨[],by simp[h1],fun _ h=>lV h (dT)⟩
  | succ d ih =>
   intro k _ hnk M hM;have Ut:k < n:=by omega
   let j8:jF n:=⟨k,Ut⟩
   let v:jF n->K:=fun i=>if j8 < i then M.1 i j8 else 0
   have hv:∀ i:jF n,i<=j8->v i=0:=fun i hi=>jS (not_lt.mpr hi);let C:=kB j8 v hv
   have Gv:C⁻¹=kB j8 (-v) (fun i hi=>by simp[hv i hi]) :=
     kQ (by rw[<-on];apply aP;ext r s;simp[kB])
   let R:mC n K:=⟨C⁻¹*M.1,(mC n K).mul_mem ((mC n K).inv_mem (nF j8 v hv)) M.2⟩
   have Gj:∀ i j:jF n,j8 < j->R.1 i j=M.1 i j:=by intro i j hj;change ((C⁻¹).1*M.1.1) i j=M.1 i j;rw[Gv];change ∑ r:jF n,((1:j7 _ _ K) i r+if r=j8 then -v i else 0)*M.1 r j=M.1 i j;simp[ly,bc,ak,M.2.2 j8 j hj]
   have hRk:∀ i j:jF n,j < i->j.val < k+1->R.1 i j=0:=by
     intro i j tB BR;rcases Cl (Nat.lt_succ_iff.mp BR) with oz | mT
     · change ((C⁻¹).1*M.1.1) i j=0;rw[Gv]
       have qe:j < j8:=oz;change ∑ r:jF n,((1:j7 _ _ K) i r+if r=j8 then -v i else 0)*M.1 r j=0;simp[ly,bc,ak,hM i j tB oz,hM j8 j qe oz]
     · have KT:j=j8:=d1 mT;subst KT
       change ((C⁻¹).1*M.1.1) i j8=0;rw[Gv];change ∑ r:jF n,((1:j7 _ _ K) i r+if r=j8 then -v i else 0)*M.1 r j8=0;simp[ly,bc,ak,M.2.1 j8,v,tB]
   obtain⟨l',KR,Sn⟩:=ih (k+1) (by omega) (by omega) R hRk;refine⟨⟨j8,⟨v,hv⟩⟩ :: l',?_,?_⟩
   · simp only[a7,aU,<-KR];exact (mS C M.1).symm
   · intro x hx
     rcases dj.mp hx with rfl | hx'
     · refine⟨nf,fun i hi => ?_⟩
       have oz:j8 < i:=dk.mpr (by change k < i.val;dsimp[j8] at hi;omega)
       simp[v,oz]
     · obtain⟨hkx,K7⟩:=Sn x hx'
       have oz:j8 < x.1:=show k < x.1.val by omega
       exact⟨by omega,fun i hi=>(K7 i hi).trans (Gj i x.1 oz)⟩
 obtain⟨l,HV,HU⟩:=sl n 0 (fs n) (eH n) L
  (fun _ _ _ h=>lV h (gh _))
 exact⟨l,HV,fun x hx=>(HU x hx).2⟩
lemma ul {n:kK} (lj:Odd (jY K))
  {Mp:Type u}[oI Mp][jO Mp][k1 Mp]
  (j5:Mp →* Sp n K) (km:aO j5)
  (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2)
  (sL:mC n K →* Mp)
  (o2:∀(L:mC n K) (GT:(mm L.1)^jY K=1),sL L=mf j5 km kt kp lj (mm L.1) GT)
  (g:Mp) (A:ad (jF n) K) (hg:j5 g=mm A)
  (L L':mC n K) (L1:A*L.1*A⁻¹=L'.1)
  (AG:∀(c:jF n) (v:jF n->K) (hv:∀ i,i<=c->v i=0),(∀ i:jF n,c.val+1=i.val->v i=L.1 i c)->A*kB c v hv*A⁻¹∈mC n K) :
  g*sL L*g⁻¹=sL L':=by
 obtain⟨l,HV,HU⟩:=pj L;have sC:∀(r:oe (Σ c:jF n,{ v:jF n->K // ∀ i,i<=c->v i=0})),(∀ x∈r,A*kB x.1 x.2.1 x.2.2*A⁻¹∈mC n K) -> ∀(M M':mC n K),M.1=(r.map fun x=>kB x.1 x.2.1 x.2.2).prod->A*M.1*A⁻¹=M'.1->g*sL M*g⁻¹=sL M':=by
  intro r;induction r with
  | nil =>
   intro _ M M' hM IC;have MA:M=1:=ac (by simpa using hM);have TJ:M'=1:=ac (by rw[<-IC,MA];simp)
   simp[MA,TJ]
  | cons x r ihr =>
   intro hr M M' hM IC;let X:mC n K:=⟨kB x.1 x.2.1 x.2.2,nF _ _ _⟩
   let X':mC n K:=⟨A*X.1*A⁻¹,hr x cn⟩
   have LV:(r.map fun y=>kB y.1 y.2.1 y.2.2).prod∈mC n K:=gm _ fun _ hy=>by rcases cH.mp hy with ⟨y,_,rfl⟩;exact nF _ _ _
   let N:mC n K:=⟨_,LV⟩
   have Iz:A*N.1*A⁻¹∈mC n K:=by
    have:A*N.1*A⁻¹=(X'.1)⁻¹*M'.1:=by rw[<-IC,hM];simp[X,X',N,jC]
    rw[this];exact (mC n K).mul_mem ((mC n K).inv_mem X'.2) M'.2
   let N':mC n K:=⟨A*N.1*A⁻¹,Iz⟩
   have UV:M=X*N:=ac (by simpa[X,N] using hM)
   have PL:M'=X'*N':=ac (by
    rw[<-IC,show M.1=X.1*N.1 from jI aI UV];simp[X',N',jC])
   have Tt:(mm X.1)^jY K=1:=by rw[<-mU,pg,kD]
   have Pw:(mm X'.1)^jY K=1:=by change (mm (A*X.1*A⁻¹))^jY K=1;rw[jM,jM,kO,tN,Tt,jW,j1]
   have hcX:g*sL X*g⁻¹=sL X':=by
    rw[o2 X Tt,o2 X' Pw]
    exact lb j5 km kt kp lj g Tt Pw
     (by rw[hg,<-kO,<-jM,<-jM])
   have hcN:=ihr (fun y hy=>hr y (bM x hy)) N N' rfl rfl;rw[UV,PL,jM,jM,<-hcX,<-hcN];group
 exact sC l (fun x hx=>AG x.1 x.2.1 x.2.2 (HU x hx)) L L' HV L1
def vx (n:kK) (K:Type u) [nQ K]:pF (ad (jF n) K) where
 carrier:={ U | (∀ i:jF n,U.1 i i=1)/\(∀ i j:jF n,j < i->U.1 i j=0)}
 one_mem':=⟨fun _ => a0 _,fun _ _ h=>aA h.ne'⟩
 mul_mem':=fun {a b} ha hb=>⟨fun i=>by
   change ∑ r:jF n,a.1 i r*b.1 r i=1;rw[ap i]
   · rw[ha.1 i,hb.1 i,jW]
   · intro r _ tz
     rcases nm tz with h | h
     · rw[ha.2 i r h,ky]
     · rw[hb.2 r i h,jV]
   · intro h;exact lV (ae i) h,
  fun i j tB=>by
   change ∑ r:jF n,a.1 i r*b.1 r j=0;refine aL fun r _ => ?_;by_cases tz:r < i
   · rw[ha.2 i r tz,ky]
   · rw[hb.2 r j (lt_of_lt_of_le tB (not_lt.mp tz)),jV]⟩
 inv_mem':=fun {a} ha=>by
  have vl:∀ i:jF n,(a⁻¹).1 i i=1 /\ ∀ j:jF n,j < i->(a⁻¹).1 i j=0:=by
   intro i;have sl:∀ d:kK,∀ r:jF n,r.val=d->(∀ j:jF n,j < r->(a⁻¹).1 r j=0)/\(a⁻¹).1 r r=1:=by
     intro d;induction d using du with
     | h d ih =>
       intro r hrd;have HT:∀ j:jF n,j < r->(a⁻¹).1 r j=0:=by
         intro j Op;have hjs:∀ s:jF n,s.val<=j.val->s < r->(a⁻¹).1 r s=0:=by
           intro s Qa
           induction So:s.val generalizing s with
           | zero =>
            intro GM;have hm:∑ x:jF n,(a⁻¹).1 r x*a.1 x s=0:=by
              have h0:(a.inv*a.val) r s=(1:j7 (jF n) (jF n) K) r s:=by rw[a.inv_val]
              rwa[au,aA GM.ne'] at h0
            rw[ap s] at hm
            · rwa[ha.1 s,jW] at hm
            · intro t _ Rn
              have Kg:s < t:=rm (show s.val<=t.val by omega) Rn.symm;rw[ha.2 t s Kg,jV]
            · intro h;exact lV (ae s) h
           | succ m ihm =>
            intro GM;have hm:∑ x:jF n,(a⁻¹).1 r x*a.1 x s=0:=by
              have h0:((a⁻¹).1*a.1) r s=(1:j7 (jF n) (jF n) K) r s:=by change (a.inv*a.val) _ _ = _;rw[a.inv_val]
              rwa[au,aA GM.ne'] at h0
            rw[<-bf _ _ (ae s),ha.1 s,jW] at hm;have h0:∑ t∈an.erase s,(a⁻¹).1 r t*a.1 t s=0:=aL fun t ht=>by
               rcases nm (bv.mp ht).1 with oz | t8
               · have htm:t.val < m+1:=So ▸ oz
                 have qE:∀ q:kK,q<=m -> ∀ u:jF n,u.val=q->u < r->(a⁻¹).1 r u=0:=by
                  intro q;induction q using du with
                  | h q ihq =>
                   intro hqm u huq JZ;have Us:∑ x:jF n,(a⁻¹).1 r x*a.1 x u=0:=by
                    have h0:((a⁻¹).1*a.1) r u=(1:j7 (jF n) (jF n) K) r u:=by change (a.inv*a.val) _ _ = _;rw[a.inv_val]
                    rwa[au,aA JZ.ne'] at h0
                   rw[<-bf _ _ (ae u),ha.1 u,jW] at Us;have h0u:∑ w∈an.erase u,(a⁻¹).1 r w*a.1 w u=0:=aL fun w hw=>by
                     rcases nm (bv.mp hw).1 with h1 | h2
                     · rw[ihq w.val (huq ▸ h1) (by omega) w rfl (lt_trans h1 JZ),ky]
                     · rw[ha.2 w u h2,jV]
                   rwa[h0u,j2] at Us
                 rw[qE t.val (by omega) t rfl (lt_trans oz GM),ky]
               · rw[ha.2 t s t8,jV]
            rwa[h0,j2] at hm
         exact hjs j nf Op
       refine⟨HT,?_⟩;have hm:∑ x:jF n,(a⁻¹).1 r x*a.1 x r=1:=by
         have h0:((a⁻¹).1*a.1) r r=(1:j7 (jF n) (jF n) K) r r:=by change (a.inv*a.val) _ _ = _;rw[a.inv_val]
         rwa[au,a0] at h0
       rw[ap r] at hm
       · rwa[ha.1 r,jW] at hm
       · intro t _ J8
         rcases nm J8 with oz | t8
         · rw[HT t oz,ky]
         · rw[ha.2 t r t8,jV]
       · intro h;exact lV (ae r) h
   exact⟨(sl i.val i rfl).2,(sl i.val i rfl).1⟩
  exact⟨fun i=>(vl i).1,fun i j h=>(vl i).2 j h⟩
def lS (n:kK) (K:Type u) [nQ K]:ad (jF n) K where
 val:=bK fun i j:jF n=>if i=j.rev then 1 else 0
 inv:=bK fun i j:jF n=>if i=j.rev then 1 else 0
 val_inv:=by
  ext i j;simp only[au,aT,ak];rw[ap i.rev]
  · simp[je]
  · intro r _ hr;have:i≠r.rev:=fun h=>hr (by rw[h,d9]);simp[this]
  · intro h;exact lV (ae _) h
 inv_val:=by
  ext i j;simp only[au,aT,ak];rw[ap i.rev]
  · simp[je]
  · intro r _ hr;have:i≠r.rev:=fun h=>hr (by rw[h,d9]);simp[this]
  · intro h;exact lV (ae _) h
lemma Mk (n:kK) (K:Type u) [nQ K]:(lS n K)⁻¹=lS n K:=rfl
lemma qK {n:kK} (A:ad (jF n) K) (i j:jF n) :
   (lS n K*A*(lS n K)⁻¹).1 i j=A.1 i.rev j.rev:=by
 change ((lS n K).1*A.1*(lS n K).1) i j=A.1 i.rev j.rev;simp only[au,lS,aT];rw[ap j.rev]
 · simp only[rn,jW]
   rw[ap i.rev]
   · simp[d9]
   · intro r _ hr;have:i≠r.rev:=fun h=>hr (by rw[h,d9]);simp[this]
   · intro h;exact lV (ae _) h
 · intro r _ hr;simp[hr]
 · intro h;exact lV (ae _) h
lemma ry {n:kK} (U:vx n K) :
  lS n K*U.1*(lS n K)⁻¹∈mC n K :=
 have hU:(∀ i,U.1.1 i i=1)/\(∀ i j,j < i->U.1.1 i j=0):=U.2
 ⟨fun i=>by rw[qK];exact hU.1 i.rev,fun i j kc=>by rw[qK];exact hU.2 i.rev j.rev (fv.mpr kc)⟩
lemma w9 {n:kK}[jO K][nn K] (lj:Odd (jY K))
   {Mp:Type u}[oI Mp][jO Mp][k1 Mp]
   (j5:Mp →* Sp n K) (t1:nM j5) (km:aO j5)
   (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2) :
   ∃ sU:vx n K →* Mp,jH sU/\(∀ U:vx n K,j5 (sU U)=mm U.1)/\(∀(U:vx n K) (Qv:(mm U.1)^jY K=1),sU U=mf j5 km kt kp lj (mm U.1) Qv):=by
 obtain⟨sL,xR,rU,o2⟩:=ti (K:=K) (n:=n) lj j5 t1 km kt kp;obtain⟨gR,UB⟩:=km (mm (lS n K))
 let JB:vx n K →* mC n K :=
   { toFun:=fun U=>⟨lS n K*U.1*(lS n K)⁻¹,ry U⟩
     map_one':=ac (by simp)
     map_mul':=fun a b=>ac (by simp[jC])}
 have Ds:jH JB:=aB ((continuous_const.mul jZ).mul j6) _
 let sU:vx n K →* Mp :=
   { toFun:=fun U=>gR*sL (JB U)*gR⁻¹
     map_one':=by simp
     map_mul':=fun a b=>by simp[jM,jC]}
 have HE:lS n K*lS n K=1:=j1 (lS n K);have yb:∀ U:vx n K,lS n K*(JB U).1*(lS n K)⁻¹=U.1:=fun U=>by
   have oF:(lS n K)⁻¹=lS n K:=rfl;change lS n K*(lS n K*U.1*(lS n K)⁻¹)*(lS n K)⁻¹=U.1
   rw[oF];calc lS n K*(lS n K*U.1*lS n K)*lS n K=(lS n K*lS n K)*U.1*(lS n K*lS n K):=by group
     _ = U.1:=by rw[HE,jT,jW]
 refine⟨sU,(continuous_const.mul (xR.comp Ds)).mul j6,fun U => ?_,fun U Qv => ?_⟩
 · change j5 (gR*sL (JB U)*gR⁻¹)=mm U.1
   rw[jM,jM,kO,UB,rU,<-kO,<-jM,<-jM,yb]
 · have GT:(mm (JB U).1)^jY K=1:=by
     change (mm (lS n K*U.1*(lS n K)⁻¹))^jY K=1;rw[jM,jM,kO,tN,Qv,jW,j1]
   change gR*sL (JB U)*gR⁻¹ = _;rw[o2 (JB U) GT]
   exact lb j5 km kt kp lj gR GT Qv
     (by rw[UB,<-kO,<-jM,<-jM,yb])
lemma uM {n:kK} (c:jF n) (v:jF n->K) (hv:∀ i,i<=c->v i=0) :
   ∃ l:oe (Σ i:jF n,Σ' (_:i≠c),K),(∀ x∈l,c < x.1)/\kB c v hv=(l.map fun x=>nI x.2.1 x.2.2).prod:=by
 have nT:∀(GZ GY:jF n) (h₁:GZ≠c) (h₂:GY≠c) (z6 z5:K),aH GZ c z6*aH GY c z5=0:=fun GZ GY h₁ h₂ z6 z5=>by
   ext r s;simp only[au,ah,dH];refine aL fun k _ => ?_;by_cases h:c=k
   · rw[jS (fun g:GY=k/\c=s=>h₂ (g.1.trans h.symm)),jV]
   · rw[jS (fun g:GZ=r/\c=k=>h g.2),ky]
 have OK:∀(S:ld (jF n)),(∀ i∈S,c < i) -> ∃ l:oe (Σ i:jF n,Σ' (_:i≠c),K),(∀ x∈l,c < x.1)/\(l.map fun x=>nI x.2.1 x.2.2).prod.1=1+bK fun i j:jF n=>if j=c/\i∈S then v i else 0:=by
   classical
   intro S;refine cF S ?_ ?_
   · intro _;refine⟨[],fun _ h=>lV h dT,?_⟩
     ext r s;simp
   · intro a S haS ih hS
     have UN:c < a:=hS a (cW a S);obtain⟨l,HV,HU⟩:=ih (fun i hi=>hS i (dh hi));refine⟨⟨a,⟨UN.ne',v a⟩⟩ :: l,?_,?_⟩
     · intro x hx;rcases dj.mp hx with rfl | h;exact UN;exact HV x h
     · simp only[a7,aU,aN,HU,lN]
       have s7:aH a c (v a)*(bK fun i j:jF n=>if j=c/\i∈S then v i else 0)=0:=by
         ext r s;rw[au];refine aL fun k _ => ?_;simp only[ah,aT];by_cases Qk:c=k
         · subst Qk;have hnc:c∉S:=fun h=>lt_irrefl c (hS c (dh h));rw[jS (fun g:s=c/\c∈S=>hnc g.2),jV]
         · rw[jS (fun g:a=r/\c=k=>Qk g.2),ky]
       rw[ly,jT,lM,jW,s7,j2,sc];congr 1;ext r s;simp only[av,aH,aT,db];by_cases yu:s=c
       · subst yu;by_cases Kv:r=a
         · subst Kv;simp[haS]
         · simp[Kv,bA Kv]
       · simp[yu,bA yu]
 classical
 let S:=an.filter (fun i:jF n=>c < i)
 obtain⟨l,HV,HU⟩:=OK S (fun i hi=>(aw.mp hi).2);refine⟨l,HV,aP ?_⟩;rw[HU];ext r s;simp only[kB,av,aT,S,aw,ae,yH];by_cases yu:s=c
 · refine jI ((1:j7 (jF n) (jF n) K) r s + ·) ?_
   change (if s=c then v r else 0)=(if s=c/\c < r then v r else 0);symm;by_cases D1:c < r
   · rw[kE ⟨yu,D1⟩,kE yu]
   · rw[jS (fun h=>D1 h.2),kE yu,hv r (not_lt.mp D1)]
 · simp[yu]
lemma w1 {n:kK} (U:vx n K) :
  ∃ l:oe (Σ i:jF n,Σ j:jF n,Σ' (_:i≠j),K),(∀ x∈l,x.1 < x.2.1)/\U.1=(l.map fun x=>nI x.2.2.1 x.2.2.2).prod:=by
 let L:mC n K:=⟨lS n K*U.1*(lS n K)⁻¹,ry U⟩
 obtain⟨lc,DL,_⟩:=pj L;have E5:∀(i c:jF n) (h:c < i) (t:K),lS n K*nI h.ne' t*(lS n K)⁻¹=nI (fv.mpr h).ne t:=fun i c h t=>by
  apply aP;ext r s;rw[qK,lN,lN];simp only[av,ak,aH,Fin.rev_inj]
  change (if r=s then (1:K) else 0)+(if i=r.rev/\c=s.rev then t else 0) =
    (if r=s then 1 else 0)+(if i.rev=r/\c.rev=s then t else 0)
  congr 1
  have h1:(i=r.rev/\c=s.rev)↔(i.rev=r/\c.rev=s):=⟨fun ⟨a,b⟩=>⟨by rw[a,d9],by rw[b,d9]⟩,
     fun ⟨a,b⟩=>⟨by rw[<-a,d9],by rw[<-b,d9]⟩⟩
  by_cases h2:i.rev=r/\c.rev=s
  · rw[kE (h1.mpr h2),kE h2]
  · rw[jS (mt h1.mp h2),jS h2]
 have Fw:∀(r:oe (Σ c:jF n,{ v:jF n->K // ∀ i,i<=c->v i=0})),∃ l:oe (Σ i:jF n,Σ j:jF n,Σ' (_:i≠j),K),(∀ x∈l,x.1 < x.2.1)/\lS n K*(r.map fun x=>kB x.1 x.2.1 x.2.2).prod*(lS n K)⁻¹ =
       (l.map fun x=>nI x.2.2.1 x.2.2.2).prod:=by
  intro r;induction r with
  | nil=>exact⟨[],fun _ h=>lV h dT,by simp⟩
  | cons x r ihr =>
    obtain⟨QN,Fu,Fv⟩:=uM x.1 x.2.1 x.2.2;obtain⟨QM,Fs,Ft⟩:=ihr;have Lj:∀(m:oe (Σ i:jF n,Σ' (_:i≠x.1),K)),(∀ y∈m,x.1 < y.1) -> ∃ lm:oe (Σ i:jF n,Σ j:jF n,Σ' (_:i≠j),K),(∀ z∈lm,z.1 < z.2.1)/\lS n K*(m.map fun y=>nI y.2.1 y.2.2).prod*(lS n K)⁻¹=(lm.map fun z=>nI z.2.2.1 z.2.2.2).prod:=by
      intro m;induction m with
      | nil=>exact fun _ => ⟨[],fun _ h=>lV h dT,by simp⟩
      | cons y m ihm =>
       intro hm;have hy:x.1 < y.1:=hm y cn;obtain⟨lm,KN,KM⟩:=ihm (fun z hz=>hm z (bM y hz));refine⟨⟨y.1.rev,x.1.rev,(fv.mpr hy).ne,y.2.2⟩ :: lm,?_,?_⟩
       · intro z hz;rcases dj.mp hz with rfl | h
         · exact fv.mpr hy
         · exact KN z h
       · simp only[a7,aU,<-KM,<-E5 y.1 x.1 hy y.2.2]
         group
    obtain⟨lm,KN,KM⟩:=Lj QN Fu;refine⟨lm ++ QM,fun z hz=>(List.mem_append.mp hz).elim (KN z) (Fs z),?_⟩;simp only[a7,aU,dF,en,Fv,<-KM,<-Ft];group
 obtain⟨l,HV,HU⟩:=Fw lc;refine⟨l,HV,?_⟩;rw[<-HU,<-DL];have uW:lS n K*lS n K=1:=j1 (lS n K);have oF:(lS n K)⁻¹=lS n K:=rfl;symm;change lS n K*(lS n K*U.1*(lS n K)⁻¹)*(lS n K)⁻¹=U.1
 rw[oF];calc lS n K*(lS n K*U.1*lS n K)*lS n K=(lS n K*lS n K)*U.1*(lS n K*lS n K):=by group
  _ = U.1:=by rw[uW,jT,jW]
def kN {n:kK}:(jF n->Kˣ) →* ad (jF n) K where
 toFun u :=
  { val:=ao fun i=>(u i:K)
    inv:=ao fun i=>((u i)⁻¹:K)
    val_inv:=by simp[bY]
    inv_val:=by simp[bY]}
 map_one':=by apply aP;simp
 map_mul' u v:=by apply aP;simp[bY]
lemma t3 {n:kK} (u:jF n->Kˣ) :
  kN u=((bw n).map fun i=>kP i (u i)).prod:=by
 apply aP
 have:∀(l:oe (jF n)),l.Nodup->((l.map fun i=>kP i (u i)).prod).1 =
   ao (fun j=>if j∈l then (u j:K) else 1):=by
  intro l;induction l with
  | nil=>intro _;simp
  | cons a l ih =>
   intro DI;rcases dd.mp DI with ⟨ha,yF⟩;rw[a7,aU,aN,ih yF];change ao (aa 1 a (u a:K)) * _ = _;rw[bY];congr 1;ext j;by_cases Uv:j=a
   · subst Uv;simp[ha]
   · simp[Uv]
 rw[this (bw n) (ds n)];simp[kN,ee]
def lu {n:kK} (M:j7 (jF n) (jF n) K) (k:jF n) :
  j7 (jF (k.val+1)) (jF (k.val+1)) K :=
 fun i j=>M ⟨i.val,a9 i.2 (bp k.2)⟩
   ⟨j.val,a9 j.2 (bp k.2)⟩
lemma un {n:kK} (L M:j7 (jF n) (jF n) K)
  (hL:∀ i j:jF n,i < j->L i j=0) (k:jF n) :
  lu (L*M) k=lu L k*lu M k:=by
 ext i j;simp only[lu,au];symm;have tx:∀ r:jF n,¬(r.val < k.val+1)->L ⟨i.val,a9 i.2 (bp k.2)⟩ r*M r ⟨j.val,a9 j.2 (bp k.2)⟩=0:=fun r hr=>by rw[hL _ r (show i.val < r.val by omega),ky]
 let GU:jF (k.val+1) ↪ jF n:=⟨fun r=>⟨r.val,a9 r.2 (bp k.2)⟩,fun a b h=>d1 (fw.inj h)⟩
 refine fC (gd an GU (fun r=>L ⟨i.val,a9 i.2 (bp k.2)⟩ r*M r ⟨j.val,a9 j.2 (bp k.2)⟩)).symm ?_;refine eM (eD _) fun r _ hr=>tx r fun oz=>hr (iE.mpr ⟨⟨r.val,oz⟩,ae _,rfl⟩)
lemma pl {n:kK} (M U:j7 (jF n) (jF n) K)
  (hU:∀ i j:jF n,j < i->U i j=0) (k:jF n) :
  lu (M*U) k=lu M k*lu U k:=by
 ext i j;simp only[lu,au];let GU:jF (k.val+1) ↪ jF n:=⟨fun r=>⟨r.val,a9 r.2 (bp k.2)⟩,fun a b h=>d1 (fw.inj h)⟩
 symm;refine fC (gd an GU (fun r=>M ⟨i.val,a9 i.2 (bp k.2)⟩ r*U r ⟨j.val,a9 j.2 (bp k.2)⟩)).symm ?_;refine eM (eD _) fun r _ hr => ?_;have oz:¬(r.val < k.val+1):=fun h=>hr (iE.mpr ⟨⟨r.val,h⟩,ae _,rfl⟩);rw[hU r _ (show j.val < r.val by omega),jV]
def mN (n:kK) (K:Type u) [nQ K]:QJ (ad (jF n) K) :=
 { A | ∀ k:jF n,pb (lu A.1 k).det}
lemma yC {n:kK}[jO K][nn K][GH K] :
  Cp (mN n K):=by
 have:mN n K = ⋂ k:jF n,{ A:ad (jF n) K | (lu A.1 k).det≠0}:=by ext A;simp[mN,yr]
 rw[this];refine isOpen_iInter_of_finite fun k=>isOpen_ne.preimage ?_;exact co (kh fun i j=>(j9 _ _).comp (continuous_fst.comp (@cN (j7 (jF n) (jF n) K) _ _).continuous))
lemma Df {n:kK}{lU mn:mC n K}{ln l9:jF n->Kˣ}{pN p3:vx n K}
  (h:lU.1*kN ln*pN.1=mn.1*kN l9*p3.1) :
  lU=mn/\ln=l9/\pN=p3:=by
 have mT:(mn⁻¹*lU).1=kN l9*(p3*pN⁻¹).1*(kN ln)⁻¹:=by
  change mn.1⁻¹*lU.1=kN l9*(p3.1*pN.1⁻¹)*(kN ln)⁻¹
  have:lU.1=mn.1*kN l9*p3.1*pN.1⁻¹*(kN ln)⁻¹:=by rw[<-h];group
  rw[this];group
 have TP:mn⁻¹*lU=1:=by
  apply ac;apply aP;ext i j;rcases qA i j with oz | rfl | t8
  · change (mn⁻¹*lU).1.1 i j=(1:j7 _ _ K) i j
    rw[(mn⁻¹*lU).2.2 i j oz,aA oz.ne]
  · change (mn⁻¹*lU).1.1 i i=(1:j7 _ _ K) i i
    rw[(mn⁻¹*lU).2.1 i,a0]
  · have h0:=ki (ki (jI (fun u:ad (jF n) K=>u.1) mT) i) j
    have hU0:(p3*pN⁻¹).1.1 i j=0:=(p3*pN⁻¹).2.2 i j t8;change (mn⁻¹*lU).1.1 i j=(1:j7 _ _ K) i j;rw[aA t8.ne'];change (mn⁻¹*lU).1.1 i j=(ao (fun r=>(l9 r:K))*(p3*pN⁻¹).1.1*ao (fun r=>((ln r)⁻¹:K))) i j at h0;rw[h0];have hd:(ao (fun r=>(l9 r:K))*(p3*pN⁻¹).1.1*ao (fun r=>((ln r)⁻¹:K))) i j=(l9 i:K)*(p3*pN⁻¹).1.1 i j*((ln j)⁻¹:K):=by rw[bI,bV]
    rw[hd,hU0,jV,ky]
 have TL:lU=mn:=(inv_mul_eq_one.mp TP).symm;subst TL;have h2:kN (l9⁻¹*ln)=(p3*pN⁻¹).1:=by
  have SO:kN ln*pN.1=kN l9*p3.1:=mo (a:=lU.1) (by simpa[jC] using h);rw[jM,kO];change (kN l9)⁻¹*kN ln=p3.1*pN.1⁻¹
  calc (kN l9)⁻¹*kN ln
      = (kN l9)⁻¹*(kN ln*pN.1)*pN.1⁻¹:=by group
    _ = (kN l9)⁻¹*(kN l9*p3.1)*pN.1⁻¹:=by rw[SO]
    _ = p3.1*pN.1⁻¹:=by group
 have Rl:ln=l9:=by
  funext i;apply aP;have h0:=ki (ki (jI (fun u:ad (jF n) K=>u.1) h2) i) i;have LL:(p3*pN⁻¹).1.1 i i=1:=(p3*pN⁻¹).2.1 i
  have h1:(l9 i)⁻¹*ln i=1:=aP (by
    change (ao (fun r=>((l9⁻¹*ln) r:K))) i i=(p3*pN⁻¹).1.1 i i at h0;rwa[Matrix.diagonal_apply_eq,LL] at h0)
  exact jI cG (inv_mul_eq_one.mp h1).symm
 subst Rl;have Tv:pN=p3:=by have:p3*pN⁻¹=1:=ac (by change (p3*pN⁻¹).1=1;rw[<-h2,o8,kD]);exact (mul_inv_eq_one.mp this).symm
 exact⟨rfl,rfl,Tv⟩
def z9 {n:kK} (r:jF n) (w:jF n->K) (hw:∀ j:jF n,j<=r->w j=0) :
  ad (jF n) K where
 val:=1+bK fun i j=>if i=r then w j else 0
 inv:=1+bK fun i j=>if i=r then -w j else 0
 val_inv:=by
  have h0:(bK fun i j:jF n=>if i=r then w j else 0)*(bK fun i j:jF n=>if i=r then -w j else 0)=0:=by ext a b;simp[au,hw r nf]
  ext a b;simp[ly,lM,h0];split_ifs<;>ring
 inv_val:=by
  have h0:(bK fun i j:jF n=>if i=r then -w j else 0)*(bK fun i j:jF n=>if i=r then w j else 0)=0:=by ext a b;simp[au,hw r nf]
  ext a b;simp[ly,lM,h0];split_ifs<;>ring
lemma wi {n:kK} (r:jF n) (w:jF n->K) (hw:∀ j,j<=r->w j=0) :
   z9 r w hw∈vx n K :=
 ⟨fun i=>by
    change (1:j7 (jF n) (jF n) K) i i+(if i=r then w i else 0)=1;rw[a0];by_cases h:i=r
    · subst h;rw[kE rfl,hw i nf,j2]
    · rw[jS h,j2],
  fun i j tB=>by
    change (1:j7 (jF n) (jF n) K) i j+(if i=r then w j else 0)=0;rw[aA tB.ne',kv];by_cases h:i=r
    · rw[kE h];exact hw j (h ▸ tB.le)
    · exact jS h⟩
lemma uL {n:kK}[jO K][nn K][zT K] :
  ∃(IN:mN n K->mC n K) (IP:mN n K->(jF n->Kˣ)) (IM:mN n K->vx n K),jH IN/\jH IP/\jH IM /\ ∀ A:mN n K,A.1=(IN A).1*kN (IP A)*(IM A).1:=by
 have AK:∀{X:Type u}[jO X] (f:X->ad (jF n) K),jH (fun x=>(f x).1)->jH (fun x=>((f x)⁻¹).1)->jH f :=
  fun _ h1 h2=>(cN).continuous_iff.mpr (h1.prodMk (dM.comp h2))
 have sl:∀(m:kK) (Od:m<=n),∃(Lm:mN n K->mC n K) (Um:mN n K->vx n K) (dm:mN n K->jF m->Kˣ),jH Lm/\jH Um/\jH dm /\ ∀ A:mN n K,
        let B:=((Lm A).1⁻¹*A.1*(Um A).1⁻¹).1
        (∀ r:jF m,B ⟨r.val,a9 r.2 Od⟩
              ⟨r.val,a9 r.2 Od⟩=(dm A r:K)) /\
        (∀ i j:jF n,i≠j->(i.val < m\/j.val < m)->B i j=0):=by
  intro m;induction m with
  | zero =>
    intro _;refine⟨fun _ => 1,fun _ => 1,fun _ => Fin.elim0,j6,j6,continuous_pi fun r=>r.elim0,fun A => ?_⟩;exact⟨fun r=>r.elim0,fun _ _ _ h=>by omega⟩
  | succ m ih =>
    intro Qg;have Oe:m<=n:=Nat.le_of_succ_le Qg;obtain⟨Lm,Um,dm,QB,Qw,SS,CG⟩:=ih Oe;let c:jF n:=⟨m,Qg⟩
    let Bm:mN n K->j7 (jF n) (jF n) K:=fun A=>((Lm A).1⁻¹*A.1*(Um A).1⁻¹).1
    have yl:jH Bm:=(((dP.comp (continuous_inv.comp (continuous_subtype_val.comp QB))).matrix_mul
        (dP.comp jZ)).matrix_mul
        (dP.comp (continuous_inv.comp (continuous_subtype_val.comp Qw))))
    have A8:∀ A:mN n K,pb (Bm A c c):=by
      intro A;obtain⟨vl,AE⟩:=CG A;have pT:lu (Bm A) c=lu ((Lm A).1⁻¹).1 c*lu A.1.1 c*lu ((Um A).1⁻¹).1 c:=by change lu (((Lm A).1⁻¹).1*A.1.1*((Um A).1⁻¹).1) c = _;rw[pl _ _ ((vx n K).inv_mem (Um A).2).2,un _ _ ((mC n K).inv_mem (Lm A).2).2]
      have O3:(lu ((Lm A).1⁻¹).1 c).det=1:=(ck _ fun i j kc=>((mC n K).inv_mem (Lm A).2).2 _ _ kc).trans
          (c7 fun i _ => ((mC n K).inv_mem (Lm A).2).1 _)
      have O2:(lu ((Um A).1⁻¹).1 c).det=1:=by rw[<-cb,ck (lu ((Um A).1⁻¹).1 c)ᵀ (fun i j kc=>((vx n K).inv_mem (Um A).2).2 _ _ (dk.mpr (show i.val < j.val from kc)))];exact c7 fun i _ => ((vx n K).inv_mem (Um A).2).1 _
      have O4:(lu (Bm A) c).det=(∏ r:jF m,(dm A r:K))*Bm A c c:=by
        rw[<-cb,ck (lu (Bm A) c)ᵀ (fun i j kc=>show Bm A _ _ = 0 from
            AE _ _ (jn (dk.mpr (show i.val < j.val from kc)))
             (cI (show i.val < m by have hj2:j.val < m+1:=j.2;have hij':i.val < j.val:=kc;omega)))]
        rw[gZ];congr 1;exact d7 rfl fun r _ => vl r
      have Ic:(lu (Bm A) c).det=(lu A.1.1 c).det:=by rw[pT,dO,dO,O3,O2,jT,jW]
      have hu:pb ((∏ r:jF m,(dm A r:K))*Bm A c c):=O4 ▸ Ic ▸ A.2 c;exact isUnit_of_mul_isUnit_right hu
    let dc:mN n K->Kˣ:=fun A=>(A8 A).unit
    have xw:jH (fun A=>(dc A:K)):=(j9 c c).comp yl;have FW:jH dc:=(@cN K _ _).continuous_iff.mpr (xw.prodMk (dM.comp ((xw.inv₀ fun A=>(dc A).ne_zero).congr fun A=>(al (dc A)).symm)));let vC:mN n K->jF n->K:=fun A i=>if c < i then ((dc A)⁻¹:K)*Bm A i c else 0
    have Ni:∀ A i,i<=c->vC A i=0:=fun A i hi=>jS (not_lt.mpr hi);let wR:mN n K->jF n->K:=fun A j=>if c < j then ((dc A)⁻¹:K)*Bm A c j else 0
    have M5:∀ A j,j<=c->wR A j=0:=fun A j hj=>jS (not_lt.mpr hj);let CA:mN n K->mC n K:=fun A=>⟨kB c (vC A) (Ni A),nF _ _ _⟩
    let RA:mN n K->vx n K:=fun A=>⟨z9 c (wR A) (M5 A),wi _ _ _⟩
    have Ao:∀ i,jH (fun A=>vC A i):=fun i=>by
      by_cases h:c < i
      · dsimp only[vC];simp only[kE h]
        exact (xw.inv₀ fun A=>(dc A).ne_zero).mul
          ((j9 i c).comp yl)
      · dsimp only[vC];simp only[jS h];exact j6
    have Ak:∀ j,jH (fun A=>wR A j):=fun j=>by
      by_cases h:c < j
      · dsimp only[wR];simp only[kE h]
        exact (xw.inv₀ fun A=>(dc A).ne_zero).mul
          ((j9 c j).comp yl)
      · dsimp only[wR];simp only[jS h];exact j6
    have Gx:jH CA:=aB (AK _
      (kh fun i j=>continuous_const.add
        (by dsimp[aT];split_ifs;exacts [Ao i,j6]))
      (kh fun i j=>continuous_const.add
        (by dsimp[aT];split_ifs;exacts [(Ao i).neg,j6]))) _
    have Gk:jH RA:=aB (AK _
      (kh fun i j=>continuous_const.add
        (by dsimp[aT];split_ifs;exacts [Ak j,j6]))
      (kh fun i j=>continuous_const.add
        (by dsimp[aT];split_ifs;exacts [(Ak j).neg,j6]))) _
    let QF:mN n K->mC n K:=fun A=>Lm A*CA A
    let QE:mN n K->vx n K:=fun A=>RA A*Um A
    let MC:mN n K->jF (m+1)->Kˣ:=fun A r =>
      if hr:r.val < m then dm A ⟨r.val,hr⟩ else dc A
    have D0:jH MC:=continuous_pi fun r=>by
      by_cases hr:r.val < m
      · simp only[MC,hr,↓reduceDIte];exact (continuous_apply _).comp SS
      · simp only[MC,hr,↓reduceDIte];exact FW
    refine⟨QF,QE,MC,QB.mul Gx,Gk.mul Qw,D0,fun A => ?_⟩;obtain⟨vl,AE⟩:=CG A;have A9:∀ i j:jF n,(((QF A).1⁻¹*A.1*(QE A).1⁻¹).1) i j=Bm A i j-vC A i*Bm A c j-Bm A i c*wR A j+vC A i*Bm A c c*wR A j:=by
      intro i j;have vV:((QF A).1⁻¹*A.1*(QE A).1⁻¹).1=((CA A).1⁻¹).1*Bm A*((RA A).1⁻¹).1:=by simp only[QF,QE,Bm,g5,l8,aN,jC]
      rw[vV];have h1:∀ a b:jF n,(((CA A).1⁻¹).1*Bm A) a b=Bm A a b-vC A a*Bm A c b:=by intro a b;change ∑ s:jF n,((1:j7 _ _ K) a s+if s=c then -vC A a else 0)*Bm A s b = _;simp[ly,bc,ak,lr]
      change ∑ s:jF n,(((CA A).1⁻¹).1*Bm A) i s*((1:j7 _ _ K) s j+if s=c then -wR A j else 0) = _;simp only[h1,lM,bc];simp[GE,ak,lr];ring
    have B0:Bm A c c=(dc A:K):=rfl;refine⟨fun r => ?_,fun i j kc R4 => ?_⟩
    · rw[A9]
      by_cases hr:r.val < m
      · have sN:(⟨r.val,a9 r.2 Qg⟩:jF n)<=c:=show r.val<=m by omega
        simp[MC,hr,Ni A _ sN,M5 A _ sN];exact vl ⟨r.val,hr⟩
      · have Mm:r.val=m:=by omega
        have SI:(⟨r.val,a9 r.2 Qg⟩:jF n)=c:=d1 Mm;simp[MC,hr,SI,Ni A c nf,M5 A c nf,B0]
    · rw[A9]
      by_cases hi:i.val < m
      · have DP:i≠c:=Fin.ne_of_lt (dk.mpr hi)
        have h1:=Ni A i (gx.mpr (jl hi));have e1:Bm A i j=0:=AE i j kc (cq hi);have e2:Bm A i c=0:=AE i c DP (cq hi);rw[h1,e1,e2];ring
      · by_cases hj:j.val < m
        · have qe:c≠j:=jn (dk.mpr hj)
          have h1:=M5 A j (gx.mpr (jl hj));have e1:Bm A i j=0:=AE i j kc (cI hj);have e2:Bm A c j=0:=AE c j qe (cI hj);rw[h1,e1,e2];ring
        · rcases R4 with Sw | hjm
          · have DP:i=c:=d1 (show i.val=m by omega)
            have qe:c < j:=dk.mpr (show m < j.val by have:i.val≠j.val:=fun h=>kc (d1 h);omega)
            subst DP;simp only[Ni A c nf,ky,yI,j2,wR,kE qe,B0,vy (dc A).ne_zero,lX]
          · have KT:j=c:=d1 (show j.val=m by omega)
            have ye:c < i:=dk.mpr (show m < i.val by have:i.val≠j.val:=fun h=>kc (d1 h);omega)
            subst KT;simp only[M5 A c nf,jV,yI,j2,vC,kE ye,B0];rw[kq (((dc A:K))⁻¹),jC,lZ (dc A).ne_zero,jW,lX]
 obtain⟨Ln,Un,dn,QB,Qw,SS,CG⟩:=sl n nf;refine⟨Ln,dn,Un,QB,SS,Qw,fun A => ?_⟩;obtain⟨vl,AE⟩:=CG A;have hBn:(Ln A).1⁻¹*A.1*(Un A).1⁻¹=kN (dn A):=by
  apply aP;ext i j;by_cases kc:i=j
  · subst kc;simpa[kN] using vl i
  · simpa[kN,kc] using AE i j kc (cq i.2)
 calc A.1=(Ln A).1*((Ln A).1⁻¹*A.1*(Un A).1⁻¹)*(Un A).1:=by group
   _ = (Ln A).1*kN (dn A)*(Un A).1:=by rw[hBn]
lemma u9 {n:kK}[rs K]
  (As:oe (ad (jF n) K)) :
  ∃ Y:ad (jF n) K,∀ A∈As,A*Y∈mN n K:=by
 classical
 let Cj:j7 (jF n) (jF n) (qi (jF n×jF n) K):=fun i j=>el (i,j)
 let JC:j7 (jF n) (jF n) K->j7 (jF n) (jF n) (qi (jF n×jF n) K):=fun M i j=>eV (M i j)
 have y2:∀(zO:j7 (jF n) (jF n) K) (M:j7 (jF n) (jF n) K),((JC M*Cj).map (bL fun p=>zO p.1 p.2))=M*zO:=fun zO M=>by ext i j;change bL _ (∑ r,eV (M i r)*el (r,j)) = ∑ r,M i r*zO r j;simp[map_sum]
 let P0:qi (jF n×jF n) K:=Cj.det
 have hP0:P0≠0:=by
  intro h0;let ev:=bL (fun p:jF n×jF n=>(1:j7 (jF n) (jF n) K) p.1 p.2)
  have h1:ev Cj.det=0:=by simpa[P0] using jI ev h0
  have Fr:ev.mapMatrix Cj=1:=by ext i j;change ev (el (i,j)) = _;simp[ev]
  rw[dW ev Cj,Fr,c5] at h1;exact p4 h1
 let PA:ad (jF n) K->qi (jF n×jF n) K:=fun A=>∏ k:jF n,((JC A.1*Cj).submatrix
   (fun i:jF (k.val+1)=>⟨i.val,a9 i.2 (bp k.2)⟩)
   (fun j:jF (k.val+1)=>⟨j.val,a9 j.2 (bp k.2)⟩)).det
 have hPA:∀ A:ad (jF n) K,PA A≠0:=fun A=>e6.mpr fun k _ h0=>by
   let ev:=bL (fun p:jF n×jF n=>(A⁻¹).1 p.1 p.2)
   have:=jI ev h0
   rw[m0,dW ev] at this
   have RF:ev.mapMatrix ((JC A.1*Cj).submatrix
     (fun i:jF (k.val+1)=>⟨i.val,a9 i.2 (bp k.2)⟩)
     (fun j:jF (k.val+1)=>⟨j.val,a9 j.2 (bp k.2)⟩))=1:=by
    ext i j;have h1:=ki (ki (y2 (A⁻¹).1 A.1) ⟨i.val,a9 i.2 (bp k.2)⟩) ⟨j.val,a9 j.2 (bp k.2)⟩;have nu:A.1*(A⁻¹).1=1:=jI (fun u:ad (jF n) K=>u.1) (j1 A);rw[nu] at h1;exact h1.trans (by simp[ak,ju])
   rw[RF,c5] at this;exact p4 this
 have tS:P0*(As.map PA).prod≠0:=l7 hP0 (by
   induction As with
   | nil=>simp
   | cons A As ih=>simp only[a7,aU];exact l7 (hPA A) ih)
 obtain⟨y,hy⟩:∃ y,bL y (P0*(As.map PA).prod)≠0:=not_forall.mp fun n9=>tS (gi fun x=>by simpa using n9 x);rw[jM] at hy;let zO:j7 (jF n) (jF n) K:=fun i j=>y (i,j)
 have Pv:pb zO.det:=by
  refine isUnit_iff_ne_zero.mpr ?_
  have:bL y P0=zO.det:=by dsimp only[P0];rw[dW (bL y)];congr 1;ext i j;change bL y (el (i,j))=y (i,j);simp
  exact this ▸ left_ne_zero_of_mul hy
 refine⟨cU zO Pv,fun A hA k=>isUnit_iff_ne_zero.mpr ?_⟩;have o0:bL y (PA A)≠0:=by have GO:bL y (As.map PA).prod≠0:=right_ne_zero_of_mul hy;rw[uN] at GO;exact fun h0=>GO (ik (cH.mpr ⟨_,cH.mpr ⟨A,hA,rfl⟩,h0⟩))
 rw[map_prod] at o0;have hk:bL y _ ≠ 0:=(e6.mp o0) k (ae k);rw[dW (bL y)] at hk
 convert hk using 2
 ext i j;have h1:=ki (ki (y2 zO A.1) ⟨i.val,a9 i.2 (bp k.2)⟩) ⟨j.val,a9 j.2 (bp k.2)⟩;exact h1.symm
def qx {n:kK}{i j:jF n} (kc:i≠j) (a:Kˣ):ad (jF n) K :=
 nI kc (a:K)*nI kc.symm (-(a:K)⁻¹)*nI kc (a:K)
lemma xg {n:kK}{i j:jF n} (kc:i≠j) (a:Kˣ) :
  (qx kc a).1=1-jR i-jR j+aH i j (a:K)+aH j i (-(a:K)⁻¹):=by
 have ha:=a.ne_zero;have v3:∀ x y:K,aH i j x*aH i j y=0:=fun x y=>by
  ext r c;simp only[au,ah,dH];refine aL fun k _ => ?_;by_cases h:j=k
  · rw[jS (fun g:i=k/\j=c=>kc (g.1.trans h.symm)),jV]
  · rw[jS (fun g:i=r/\j=k=>h g.2),ky]
 simp only[qx,aN,lN,jR,ly,lM,bu,bP,Matrix.single_mul_single_same,v3];ext r c;simp only[av,cd,ak,ah]
 by_cases tz:i=r<;>by_cases nY:j=r <;>
  by_cases ye:i=c<;>by_cases qe:j=c <;>
  (simp_all;try field_simp)
lemma li {n:kK}{i j:jF n} (kc:i≠j) (a:Kˣ)
   (M:j7 (jF n) (jF n) K) (r c:jF n) :
   ((qx kc a).1*M) r c =
     if r=i then (a:K)*M j c else if r=j then -(a:K)⁻¹*M i c else M r c:=by
 rw[xg];simp only[au,av,cd,ak,jR,ah,ly,nx,Bl,jT,ky,bc,cc]
 have hs:∀(p q:jF n) (v:K),(∑ x:jF n,if p=r/\q=x then v*M x c else 0) =
     if p=r then v*M q c else 0:=fun p q v=>by
   by_cases hp:p=r
   · subst hp;exact (ap q (fun b _ hb=>jS (fun g=>hb g.2.symm)) (fun h=>lV (ae q) h)).trans (by simp)
   · simp[hp]
 simp only[hs,h5,ae];by_cases tz:r=i
 · subst tz;simp[kc.symm]
 · by_cases nY:r=j
   · subst nY;simp[kc,kc.symm]
   · simp[tz,nY,bA tz,bA nY]
lemma uO {n:kK}{i j:jF n} (kc:i≠j) (a:Kˣ) :
   (qx kc a)⁻¹=qx kc (-a):=by
 apply kQ;apply aP;ext r c;have ha:=a.ne_zero;rw[aN,li,xg];simp only[av,cd,ak,jR,ah,bd,neg_inv,mF];change _ = (1:j7 (jF n) (jF n) K) r c;rw[ak];by_cases tz:r=i
 · subst tz;simp[kc,ha]
 · by_cases nY:r=j
   · subst nY;simp[kc.symm,ha]
   · simp[tz,nY,bA tz,bA nY]
lemma pR {n:kK}{i j:jF n} (kc:i≠j) (a:Kˣ)
   (M:j7 (jF n) (jF n) K) (r c:jF n) :
   (M*(qx kc a).1) r c =
     if c=i then -(a:K)⁻¹*M r j else if c=j then (a:K)*M r i else M r c:=by
 rw[xg];simp only[au,av,cd,ak,jR,ah,lM,lL,GE,jW,jV,bc,cc]
 have hs:∀(p q:jF n) (v:K),(∑ x:jF n,if p=x/\q=c then M r x*v else 0) =
     if q=c then v*M r p else 0:=fun p q v=>by
   by_cases hq:q=c
   · subst hq;exact (ap p (fun b _ hb=>jS (fun g=>hb g.1.symm)) (fun h=>lV (ae p) h)).trans (by simp[kq])
   · simp[hq]
 simp only[hs,c6,ae];by_cases ye:c=i
 · subst ye;simp[kc.symm]
 · by_cases qe:c=j
   · subst qe;simp[kc,kc.symm]
   · simp[ye,qe,bA ye,bA qe]
lemma sp {n:kK}{i j:jF n} (kc:i≠j) (a:Kˣ) (t:K) :
  qx kc a*nI kc.symm t*(qx kc a)⁻¹=nI kc (-(a:K)^2*t):=by
 rw[uO];apply aP;ext r c;have ha:=a.ne_zero;rw[aN,aN,pR,li,li,li];simp only[lN,av,ak,ah,bd,neg_inv,mF]
 by_cases tz:r=i<;>by_cases nY:r=j <;>
  by_cases ye:c=i<;>by_cases qe:c=j <;>
  (simp_all[wY];try field_simp;try ring)
lemma so {n:kK}{i j:jF n} (kc:i≠j) :
  ((qx (K:=K) kc 1)⁻¹).1ᵀ=(qx kc 1).1:=by
 rw[uO];ext r c;simp only[aZ,xg,av,cd,ak,jR,ah,bd,bF,pO]
 by_cases tz:i=r<;>by_cases nY:j=r <;>
  by_cases ye:i=c<;>by_cases qe:j=c<;>(simp_all[wY];try ring)
lemma vg {n:kK}{i j:jF n} (kc:i≠j) (x:K) :
  mm (qx kc 1)*mj i x*(mm (qx kc 1))⁻¹=mj j x:=by
 simp only[mj,vI];congr 1;ext r c;have hT:(qx (K:=K) kc 1).1ᵀ=(qx kc (-1)).1:=by rw[<-uO,<-gO,br,so]
 rw[hT,pR,li,li,li];simp only[bs,jR,ah,mJ,bF,bd,pO]
 by_cases tz:i=r<;>by_cases nY:j=r <;>
  by_cases ye:i=c<;>by_cases qe:j=c<;>(simp_all[wY];try ring)
lemma vh {n:kK}{i j:jF n} (kc:i≠j) (y:K) :
  mm (qx kc 1)*lW i y*(mm (qx kc 1))⁻¹=lW j y:=by
 have Tx:=so (K:=K) kc;have xt:((qx (K:=K) kc 1)⁻¹).1=(qx kc 1).1ᵀ:=by rw[<-gO,Tx,br]
 have hT2:((qx (K:=K) kc 1)⁻¹⁻¹).1ᵀ=((qx kc 1)⁻¹).1:=by rw[ny,xt]
 have h1:(qx (K:=K) kc 1).1*((qx kc 1)⁻¹).1=1:=(qx kc 1).val_inv;have h2:(qx (K:=K) kc 1).1*(y•jR i)*((qx kc 1)⁻¹).1=y•jR j:=by
  rw[uO];ext r c;rw[pR,li,li,li];simp only[bs,mJ,jR,ah,bF,bd,pO,inv_neg,mF,jT,zU];rcases m4 r i with rfl | tz
  · rcases m4 c r with rfl | ye
    · simp[kc,kc.symm]
    · rcases m4 c j with rfl | qe
      · simp[kc,kc.symm]
      · simp[kc.symm,ye,qe,bA ye,bA qe]
  · rcases m4 r j with rfl | nY
    · rcases m4 c r with rfl | qe
      · simp[tz]
      · rcases m4 c i with rfl | ye
        · simp[qe,tz]
        · simp[qe,tz,ye,qe.symm,ye.symm]
    · rcases m4 c j with rfl | qe
      · simp[kc,tz,nY,bA tz,bA nY]
      · simp[tz,nY,qe,bA tz,bA nY]
 rw[<-kO mm];apply ac;simp only[mm,lW,cB,cX,be,af];have Jw:(qx (K:=K) kc 1).1*((qx kc 1).1)ᵀ=1:=by rwa[<-xt]
 have hvi:((qx (K:=K) kc 1).1)⁻¹=((qx kc 1)⁻¹).1:=cR h1;have T6:y•((qx (K:=K) kc 1).1*jR i*((qx kc 1)⁻¹).1)=y•jR j:=by rw[<-h2,fY,fX]
 have h4:y•(((qx (K:=K) kc 1)⁻¹).1ᵀ*jR i*((qx kc 1)⁻¹).1)=y•jR j:=by rw[Tx,T6]
 have h4':(((qx (K:=K) kc 1)⁻¹).1ᵀ*(y•jR i))*((qx kc 1)⁻¹).1=y•jR j:=by rw[fY,fX];exact h4
 have h5':((qx (K:=K) kc 1)⁻¹).1ᵀ*(((qx kc 1)⁻¹)⁻¹).1ᵀ=1:=by rw[Tx,hT2];exact h1
 rw[eg];exact⟨by simp,by simp,by simpa using h4',by simpa using h5'⟩
lemma wX {n:kK}{i j:jF n} (kc:i < j) (t:K) :
   nI kc.ne t∈vx n K :=
 ⟨fun r=>by simp only[lN,av,a0,ah,
    jS (fun h:i=r/\j=r=>kc.ne (h.1.trans h.2.symm)),j2],
  fun r c D1=>by simp only[lN,av,aA D1.ne',kv,
    ah,jS (fun h:i=r/\j=c=>not_lt.mpr kc.le (h.1.symm ▸ h.2.symm ▸ D1))]⟩
lemma ug {n:kK} (k:jF (n-1))
  {A:GL (jF n) K}{L:mC n K}{u:jF n->Kˣ}{U:vx n K}
  (vV:A=L.1*kN u*U.1)
  (Jd:qx (show (⟨k.val,by omega⟩:jF n)≠⟨k.val+1,by omega⟩ by
   intro h;have:=fw.inj h;omega) 1*A∈mN n K) :
  L.1 ⟨k.val+1,by omega⟩ ⟨k.val,by omega⟩≠0:=by
 let j8:jF n:=⟨k.val,by omega⟩
 let m6:jF n:=⟨k.val+1,by omega⟩
 have oN:j8≠m6:=fun h=>by have:=fw.inj h;omega
 let sk:GL (jF n) K:=qx oN 1
 have pT:lu (sk*A).1 j8=lu (sk*L.1).1 j8*lu (kN u).1 j8*lu U.1.1 j8:=by
  have ha:(sk*A).1=(sk*L.1).1*((kN u).1*U.1.1):=by rw[vV];simp[jC]
  have UR : ∀ r c:jF n,c < r->U.1.1 r c=0:=fun r c h=>U.2.2 r c h;have TS : ∀ r c:jF n,c < r->(kN u).1 r c=0:=fun r c h=>eQ _ h.ne';have TR : ∀ r c:jF n,c < r->((kN u).1*U.1.1) r c=0:=fun r c h=>by
   rw[au];refine aL fun t _ => ?_;rcases lt_or_ge c t with hct | Rt
   · rw[UR t c hct,jV]
   · rw[TS r t (mb Rt h),ky]
  rw[ha,pl _ _ TR j8,pl _ _ UR j8,az]
 have u8:=jI gb pT;rw[dO,dO] at u8;have LL:(lu U.1.1 j8).det=1:=by rw[fK (M:=lu U.1.1 j8) fun i j (kc:j < i)=>U.2.2 ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ (dk.mpr kc)];exact c7 fun r _ => U.2.1 _
 have hD_u:pb (lu (kN u).1 j8).det:=by
  rw[show lu (kN u).1 j8=ao (fun r:jF (j8.val+1)=>(u ⟨r.val,by omega⟩:K)) by
     ext i j;by_cases h:i=j
     · subst h;simp[lu,kN]
     · simp[lu,kN,h,fd h],fo]
  exact IsUnit.mk0 _ (e6.mpr fun r _ => (u _).ne_zero)
 have L0:(lu (sk*L.1).1 j8).det=L.1 m6 j8:=by
  have HT:Matrix.BlockTriangular (lu (sk*L.1).1 j8) OrderDual.toDual:=fun i j kc=>by
   have RP:(i:jF (j8.val+1)).val < (j:jF (j8.val+1)).val:=kc;change (sk.1*L.1.1) _ _ = 0;rw[li];have hj2:(j:jF (j8.val+1)).val < k.val+1:=j.2;have Mt:(⟨(i:jF (j8.val+1)).val,by omega⟩:jF n)≠j8:=fun h=>by have h':(i:jF (j8.val+1)).val=k.val:=fw.inj h;omega
   have KW:(⟨(i:jF (j8.val+1)).val,by omega⟩:jF n)≠m6:=fun h=>by have h':(i:jF (j8.val+1)).val=k.val+1:=fw.inj h;omega
   rw[jS Mt,jS KW];exact L.2.2 _ _ (dk.mpr RP)
  rw[ck _ HT,gZ];have RV:∏ r:jF j8.val,lu (sk*L.1).1 j8 r.castSucc r.castSucc=1:=c7 fun r _ => by
     change (sk.1*L.1.1) _ _ = 1;rw[li];have Uo:r.val < k.val:=r.2;have I8:r.castSucc.val < n:=mb (Nat.le_of_lt_succ r.castSucc.2) j8.2;have h1:(⟨r.castSucc.val,I8⟩:jF n)≠j8:=fun h=>by have h':r.val=k.val:=fw.inj h;omega
     have h2:(⟨r.castSucc.val,I8⟩:jF n)≠m6:=fun h=>by have h':r.val=k.val+1:=fw.inj h;omega
     rw[jS h1,jS h2];exact L.2.1 _
  rw[RV,jT];have hc:lu (sk*L.1).1 j8 (jf j8.val) (jf j8.val)=(sk.1*L.1.1) j8 j8:=rfl;rw[hc];dsimp only[sk];rw[li,kE rfl];simp
 rw[L0,LL,jW] at u8;intro h0;rw[h0,ky] at u8;exact (isUnit_iff_ne_zero.mp (Jd j8)) u8
lemma sr {n:kK} (k:jF (n-1)) (lU:mC n K)
  (h0:lU.1 ⟨k.val+1,by omega⟩ ⟨k.val,by omega⟩=0) :
  let sk:=qx (K:=K) (show (⟨k.val,by omega⟩:jF n)≠⟨k.val+1,by omega⟩ by
   intro h;have:=fw.inj h;omega) 1
  sk*lU.1*sk⁻¹∈mC n K:=by
 let j8:jF n:=⟨k.val,by omega⟩
 let m6:jF n:=⟨k.val+1,by omega⟩
 have v3:j8 < m6:=dk.mpr (cJ k.val);have kc:j8≠m6:=v3.ne;let sk:=qx (K:=K) kc 1
 have F0:∀(c:jF n) (v:jF n->K) (hv:∀ i,i<=c->v i=0),(∀ i:jF n,c.val+1=i.val->v i=lU.1 i c)->sk*kB c v hv*sk⁻¹∈mC n K:=fun c v hv pT=>by
  have zl:∀ i j:jF n,i<=j->(((sk.1*(kB c v hv).1:j7 (jF n) (jF n) K)*(qx (K:=K) kc (-1)).1) i j)=if i=j then 1 else 0:=by
   intro i j wz;rw[pR,li,li,li];have hcs:∀ a b:jF n,(kB c v hv).1 a b=(if a=b then (1:K) else 0)+(if b=c then v a else 0):=fun a b=>by simp[kB,av,ak,aT]
   have Rh:c=j8->v m6=0:=fun hc=>by subst hc;rw[pT m6 rfl,h0]
   have s8:∀ a b:jF n,a<=b->(if b=c then v a else 0)=0:=fun a b nO=>by
     split_ifs with hbc
     · subst hbc;exact hv a nO
     · rfl
   simp only[hcs,bF,bd,pO,inv_neg,mF,jT,zU];have Pg:m6.val=j8.val+1:=rfl;have Ap:(if j8=c then v m6 else 0)=0:=by
     split_ifs with hc
     · exact Rh hc.symm
     · rfl
   rcases m4 i j8 with rfl | Mt
   · rcases m4 j j8 with rfl | HX
     · repeat (first | rw[kE rfl] | rw[rn] | rw[jS kc] | rw[jS kc.symm] | rw[Ap] | rw[s8 m6 m6 nf] | rw[s8 j8 m6 v3.le] | rw[s8 j8 j8 nf] | rw[Ap] | rw[mF] | rw[j2] | rw[kv] | rw[oG])
     · rcases m4 j m6 with rfl | Jb
       · repeat (first | rw[kE rfl] | rw[rn] | rw[jS kc] | rw[jS kc.symm] | rw[Ap] | rw[s8 m6 m6 nf] | rw[s8 j8 m6 v3.le] | rw[s8 j8 j8 nf] | rw[Ap] | rw[mF] | rw[j2] | rw[kv] | rw[oG])
       · have oz:m6<=j:=gx.mpr (by have h1:k.val<=j.val:=wz;have h2:j.val≠k.val:=fd HX;change k.val+1<=j.val;omega)
         repeat (first | rw[kE rfl] | rw[rn] | rw[jS HX] | rw[jS Jb] | rw[jS HX.symm] | rw[jS Jb.symm] | rw[jS kc] | rw[jS kc.symm] | rw[s8 m6 j oz] | rw[mF] | rw[kv] | rw[j2] | rw[oG])
   · rcases m4 i m6 with rfl | KW
     · have HX:j≠j8:=fun h=>by subst h;have h1:k.val+1<=k.val:=wz;omega
       rcases m4 j m6 with rfl | Jb
       · repeat (first | rw[kE rfl] | rw[rn] | rw[jS kc] | rw[jS kc.symm] | rw[s8 j8 j8 nf] | rw[Ap] | rw[j2] | rw[kv] | rw[mF] | rw[oG])
       · repeat (first | rw[kE rfl] | rw[rn] | rw[jS HX] | rw[jS Jb] | rw[jS HX.symm] | rw[jS Jb.symm] | rw[jS kc] | rw[jS kc.symm] | rw[s8 j8 j (nA v3.le wz)] | rw[mF] | rw[kv] | rw[j2] | rw[oG])
     · rcases m4 j j8 with rfl | HX
       · repeat (first | rw[kE rfl] | rw[rn] | rw[jS Mt] | rw[jS KW] | rw[jS kc] | rw[jS kc.symm] | rw[s8 i m6 (nA wz v3.le)] | rw[kv] | rw[j2] | rw[oG])
       · rcases m4 j m6 with rfl | Jb
         · have Sk:i<=j8:=gx.mpr (by have h1:i.val<=k.val+1:=wz;have h2:i.val≠k.val+1:=fd KW;change i.val<=k.val;omega)
           repeat (first | rw[kE rfl] | rw[rn] | rw[jS Mt] | rw[jS KW] | rw[jS kc] | rw[jS kc.symm] | rw[s8 i j8 Sk] | rw[kv] | rw[j2] | rw[oG])
         · rcases m4 i j with rfl | he
           · repeat (first | rw[kE rfl] | rw[rn] | rw[jS Mt] | rw[jS KW] | rw[s8 i i nf] | rw[j2] | rw[kv])
           · repeat (first | rw[jS Mt] | rw[jS KW] | rw[jS HX] | rw[jS Jb] | rw[jS HX.symm] | rw[jS Jb.symm] | rw[jS he] | rw[s8 i j wz] | rw[kv] | rw[j2])
  have mT:(sk*kB c v hv*sk⁻¹).1=((sk.1*(kB c v hv).1:j7 (jF n) (jF n) K)*(qx (K:=K) kc (-1)).1):=by dsimp only[sk];rw[uO];rfl
  exact⟨fun i=>by rw[mT,zl i i nf,kE rfl],
        fun i j oz=>by rw[mT,zl i j oz.le,jS oz.ne]⟩
 obtain⟨lc,DL,pT⟩:=pj lU;have GO:sk*lU.1*sk⁻¹=(lc.map fun x=>sk*kB x.1 x.2.1 x.2.2*sk⁻¹).prod:=by
  rw[DL];clear DL pT
  induction lc with
  | nil=>simp
  | cons x lc ih=>simp only[a7,aU];rw[<-ih];group
 change sk*lU.1*sk⁻¹∈mC n K;rw[GO];exact gm _ fun _ hy=>by rcases cH.mp hy with ⟨x,hx,rfl⟩;exact F0 x.1 x.2.1 x.2.2 (pT x hx)
lemma v7 {n:kK}{i j:jF n} (tB:j < i) (t:K) :
   nI tB.ne' t∈mC n K :=
 ⟨fun r=>by simp only[lN,av,a0,ah,
    jS (fun h:i=r/\j=r=>tB.ne' (h.1.trans h.2.symm)),j2],
  fun r c ph=>by simp only[lN,av,aA ph.ne,kv,
    ah,jS (fun h:i=r/\j=c=>not_lt.mpr tB.le (h.1.symm ▸ h.2.symm ▸ ph))]⟩
lemma ym {n:kK}[jO K][nn K][zT K][GH K][rs K]
  (lj:Odd (jY K))
  {Mp:Type u}[oI Mp][jO Mp][k1 Mp]
  (j5:Mp →* Sp n K) (t1:nM j5) (km:aO j5)
  (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2)
  (hL:jF n->Kˣ →* Mp)
  (x4:∀ j,jH (hL j))
  (uG:∀ j a,j5 (hL j a)=mm (kP j a))
  (vU:∀ i j a b,hL i a*hL j b=hL j b*hL i a)
  (ut:∀{i j:jF n} (kc:i≠j) (a:Kˣ),
    let eL:∀{r s:jF n} (_:r≠s),K->Mp:=fun {r s} h t=>mf j5 km kt kp lj (mm (nI h t))
        (by rw[<-mU,om,kD])
    let wG:=eL kc 1*eL kc.symm (-1)*eL kc 1
    wG*hL i a*wG⁻¹=hL j a) :
  ∃ sM:ad (jF n) K →* Mp,jH sM/\(∀ A,j5 (sM A)=mm A)/\(∀ j a,sM (kP j a)=hL j a)/\(∀{i j:jF n} (kc:i≠j) (t:K),sM (nI kc t)=mf j5 km kt kp lj (mm (nI kc t))
        (by rw[<-mU,om,kD])):=by
 let p:=jY K
 obtain⟨sL,xR,rU,o2⟩:=ti (K:=K) (n:=n) lj j5 t1 km kt kp;obtain⟨sU,EY,EX,Dy⟩:=w9 (K:=K) (n:=n) lj j5 t1 km kt kp
 have o5:∀{i j:jF n} (kc:i≠j) (t:K),(mm (nI kc t))^p=1 :=
  fun kc t=>by rw[<-mU,om,kD]
 let eL:∀{i j:jF n},i≠j->K->Mp:=fun kc t=>mf j5 km kt kp lj (mm (nI kc t)) (o5 kc t)
 have FS:∀{i j:jF n} (kc:i≠j) (t:K),j5 (eL kc t)=mm (nI kc t) :=
  fun kc t=>lT ..
 have xv:∀{i j:jF n} (kc:i≠j) (s t:K),eL kc (s+t)=eL kc s*eL kc t :=
  fun kc s t=>(nE j5 km kt kp lj (o5 kc s) (o5 kc t) _
    (by rw[<-jM,<-jM,<-v8,<-v8,k0])
    (by rw[<-jM,<-v8])).symm
 have x7:∀{i j:jF n} (kc:i≠j),eL kc 0=1:=fun kc=>mo ((xv kc 0 0).symm.trans (by rw[j2,jW]));have xp:∀{i j:jF n} (tB:j < i) (t:K),sL ⟨nI tB.ne' t,⟨fun r=>by
        simp only[lN,av,a0,ah,jS (fun h:i=r/\j=r=>tB.ne' (h.1.trans h.2.symm)),j2],
      fun r s I0=>by
        simp only[lN,av,aA I0.ne,kv,ah,jS (fun h:i=r/\j=s=>not_lt.mpr tB.le (h.1.symm ▸ h.2.symm ▸ I0))]⟩⟩ =
      eL tB.ne' t:=fun tB t=>o2 _ (o5 tB.ne' t)
 have xn:∀{i j:jF n} (kc:i < j) (t:K),sU ⟨nI kc.ne t,⟨fun r=>by
        simp only[lN,av,a0,ah,jS (fun h:i=r/\j=r=>kc.ne (h.1.trans h.2.symm)),j2],
      fun r s GM=>by
        simp only[lN,av,aA GM.ne',kv,ah,jS (fun h:i=r/\j=s=>not_lt.mpr kc.le (h.1.symm ▸ h.2.symm ▸ GM))]⟩⟩ =
      eL kc.ne t:=fun kc t=>Dy _ (o5 kc.ne t)
 let sD:(jF n->Kˣ) →* Mp :=
  { toFun:=fun u=>((bw n).map fun j=>hL j (u j)).prod
    map_one':=by
      have:∀ l:oe (jF n),(l.map fun j=>hL j 1).prod=1:=fun l=>by induction l with | nil=>rfl | cons j l ih=>rw[a7,aU,ih,jW,kD]
      exact this _
    map_mul':=fun u v=>by
      have B4:∀(i:jF n) (a:Kˣ) (l:oe (jF n)),hL i a*(l.map fun j=>hL j (u j)).prod=(l.map fun j=>hL j (u j)).prod*hL i a:=fun i a l=>by
        induction l with
        | nil=>simp
        | cons j l ih =>
          simp only[a7,aU,<-jC,vU i j a (u j)];simp only[jC,ih]
      have:∀ l:oe (jF n),(l.map fun j=>hL j (u j*v j)).prod =
          (l.map fun j=>hL j (u j)).prod*(l.map fun j=>hL j (v j)).prod:=fun l=>by
        induction l with
        | nil=>simp
        | cons j l ih =>
          rw[a7,aU,a7,aU,a7,aU,jM,ih]
          calc hL j (u j)*hL j (v j)*((l.map fun r=>hL r (u r)).prod*(l.map fun r=>hL r (v r)).prod)
              = hL j (u j)*((hL j (v j)*(l.map fun r=>hL r (u r)).prod)*(l.map fun r=>hL r (v r)).prod):=by group
            _ = hL j (u j)*(((l.map fun r=>hL r (u r)).prod*hL j (v j))*(l.map fun r=>hL r (v r)).prod):=by rw[B4]
            _ = _ := by group
      exact this _}
 have E0:jH sD:=by
  have:∀ l:oe (jF n),jH (fun u:jF n->Kˣ=>(l.map fun j=>hL j (u j)).prod) :=
    fun l=>by
      induction l with
      | nil=>exact j6
      | cons j l ih=>exact ((x4 j).comp (continuous_apply j)).mul ih
  exact this _
 have vS:∀ u:jF n->Kˣ,j5 (sD u)=mm (kN u):=fun u=>by
  change j5 ((bw n).map fun j=>hL j (u j)).prod=mm (kN u);rw[uN,gP,t3,uN,gP]
  have:((bw n).map ((j5 ∘ fun j=>hL j (u j)))).prod =
      ((bw n).map fun j=>mm (kP j (u j))).prod:=by
    congr 1;apply hK;intro j _;exact uG j (u j)
  rw[this];rfl
 have vt:∀(j:jF n) (a:Kˣ),sD (aa 1 j a)=hL j a:=fun j a=>by
  have:∀ l:oe (jF n),l.Nodup->(l.map fun r=>hL r (aa (1:jF n->Kˣ) j a r)).prod =
        if j∈l then hL j a else 1:=fun l=>by
    induction l with
    | nil=>intro _;simp
    | cons r l ih =>
      intro DI;obtain⟨hr,yF⟩:=dd.mp DI;simp only[a7,aU,ih yF,dj];by_cases nY:r=j
      · subst nY;simp[hr]
      · simp[nY,bA nY]
  have h0:=this (bw n) (ds n);rwa[kE (ee j)] at h0
 let l6:∀{i j:jF n},i≠j->Kˣ->Mp:=fun kc a=>eL kc (a:K)*eL kc.symm (-(a:K)⁻¹)*eL kc (a:K)
 have pz:∀{i j:jF n} (kc:i≠j) (a:Kˣ),j5 (l6 kc a)=mm (qx kc a):=fun kc a=>by simp only[l6,qx,jM,FS]
 have Am:∀{i j:jF n} (kc:i≠j) (a:Kˣ),l6 kc a=eL kc.symm (-(a:K)⁻¹)*eL kc (a:K)*eL kc.symm (-(a:K)⁻¹) :=
  fun kc a=>by
    have ha:=a.ne_zero;have qe:l6 kc a*eL kc.symm (a:K)⁻¹*(l6 kc a)⁻¹=eL kc (-(a:K)):=lb j5 km kt kp lj (l6 kc a) (o5 kc.symm _) (o5 kc _) (by rw[pz,<-kO,<-jM,<-jM,sp];congr 2;field_simp);have h2:eL kc (-(a:K))*l6 kc a=eL kc.symm (-(a:K)⁻¹)*eL kc (a:K):=by simp only[l6,<-jC,<-xv,lY,x7,jT]
    have h3:l6 kc a*eL kc.symm (a:K)⁻¹=eL kc.symm (-(a:K)⁻¹)*eL kc (a:K):=(lI qe).trans h2;have h4:l6 kc a=l6 kc a*(eL kc.symm (a:K)⁻¹*eL kc.symm (-(a:K)⁻¹)):=by rw[<-xv,lO,x7,jW]
    rw[h4,<-jC,h3]
 have sE:∀{i j:jF n} (kc:i≠j) (a:Kˣ) (t:K),hL i a*eL kc t*(hL i a)⁻¹=eL kc ((a:K)*t)/\hL i a*eL kc.symm t*(hL i a)⁻¹=eL kc.symm ((a:K)⁻¹*t):=fun {i j} kc a t=>by
  have h1:kP i a*nI kc t*(kP i a)⁻¹=nI kc ((a:K)*t):=by
    rw[tJ];apply aP;ext r c;change (ao (aa (1:jF n->K) i (a:K))*(nI kc t).1*ao (aa (1:jF n->K) i ((a⁻¹:Kˣ):K))) r c = _;simp only[bV,bI,lN,av,ak,ah,cf,eh,al];by_cases ph:r=c
    · subst ph
      rw[jS (show ¬(i=r/\j=r) from fun h=>kc (h.1.trans h.2.symm)),j2,kE rfl];by_cases tz:r=i
      · subst tz;rw[jS (fun h:r=r/\j=r=>kc h.2.symm)];simp
      · simp[tz,bA tz]
    · rw[jS ph,kv]
      by_cases h:i=r/\j=c
      · rcases h with ⟨rfl,rfl⟩;simp[kc.symm]
      · simp only[jS h,jV,ky,j2]
  have h2:kP i a*nI kc.symm t*(kP i a)⁻¹=nI kc.symm ((a:K)⁻¹*t):=by
    rw[tJ];apply aP;ext r c;change (ao (aa (1:jF n->K) i (a:K))*(nI kc.symm t).1*ao (aa (1:jF n->K) i ((a⁻¹:Kˣ):K))) r c = _;simp only[bV,bI,lN,av,ak,ah,cf,eh,al];by_cases ph:r=c
    · subst ph
      rw[jS (show ¬(j=r/\i=r) from fun h=>kc (h.2.trans h.1.symm)),j2,kE rfl];by_cases tz:r=i
      · subst tz;rw[jS (fun h:j=r/\r=r=>kc h.1.symm)];simp
      · simp[tz,bA tz]
    · rw[jS ph,kv]
      by_cases h:j=r/\i=c
      · rcases h with ⟨rfl,rfl⟩;simp[kc.symm,kq]
      · simp only[jS h,jV,ky,j2]
  exact⟨lb j5 km kt kp lj (hL i a) (o5 kc t) (o5 kc _) (by rw[uG,<-kO,<-jM,<-jM,h1]),
    lb j5 km kt kp lj (hL i a) (o5 kc.symm t) (o5 kc.symm _)
      (by rw[uG,<-kO,<-jM,<-jM,h2])⟩
 have Bz:∀{i j:jF n} (kc:i≠j) (α:Kˣ),l6 kc 1*eL kc.symm (α:K) =
      eL kc.symm (-(α:K)⁻¹)*(hL i α*hL j α⁻¹)*eL kc ((α:K)⁻¹):=fun {i j} kc α=>by
  have Ik:∀ a:Kˣ,hL i a*l6 kc 1*(hL i a)⁻¹=l6 kc a:=fun a=>by
    have Tg:∀ g x y z:Mp,g*(x*y*z)*g⁻¹=(g*x*g⁻¹)*(g*y*g⁻¹)*(g*z*g⁻¹):=fun _ _ _ _ => by group
    simp only[l6,bF,pO,Tg,(sE kc a 1).1,(sE kc a (-1)).2,jW,ua]
  have If:∀ a:Kˣ,l6 kc a=hL i a*hL j a⁻¹*l6 kc 1:=fun a=>by
    rw[<-Ik a];have hsw:l6 kc 1*hL i a⁻¹*(l6 kc 1)⁻¹=hL j a⁻¹:=by
      have GK:l6 kc 1=eL kc 1*eL kc.symm (-1)*eL kc 1:=by dsimp only[l6];simp
      rw[GK];exact ut kc a⁻¹
    rw[<-hsw,kO (hL i)];group
  have h1:=(If α⁻¹).symm.trans (Am kc α⁻¹);simp only[ny,al] at h1;have h2:l6 kc 1*eL kc.symm (α:K)=(hL i α*hL j α⁻¹)*eL kc.symm (-(α:K))*eL kc ((α:K)⁻¹):=by
    have nu:(hL i α*hL j α⁻¹)*(hL i α⁻¹*hL j α)=1:=by rw[jC,<-jC (hL j α⁻¹),vU j i α⁻¹ α⁻¹,jC,<-jM (hL j),o8,kD,jW,<-jM (hL i),j1,kD]
    calc l6 kc 1*eL kc.symm (α:K)
        = (hL i α*hL j α⁻¹)*((hL i α⁻¹*hL j α*l6 kc 1)*eL kc.symm (α:K)):=by simp only[<-jC,nu,jT]
      _ = (hL i α*hL j α⁻¹)*eL kc.symm (-(α:K))*eL kc ((α:K)⁻¹):=by rw[h1,jC (eL kc.symm _ * eL kc _),<-xv,lY,x7,jW];group
  have h3:(hL i α*hL j α⁻¹)*eL kc.symm (-(α:K))*(hL i α*hL j α⁻¹)⁻¹=eL kc.symm (-(α:K)⁻¹):=by
    calc (hL i α*hL j α⁻¹)*eL kc.symm (-(α:K))*(hL i α*hL j α⁻¹)⁻¹
        = hL i α*(hL j α⁻¹*eL kc.symm (-(α:K))*(hL j α⁻¹)⁻¹)*(hL i α)⁻¹:=by group
      _ = eL kc.symm (-(α:K)⁻¹):=by rw[(sE kc.symm α⁻¹ (-(α:K))).1,(sE kc α _).2];congr 1;simp only[al];have:=α.ne_zero;field_simp
  rw[h2,<-h3];group
 obtain⟨IN,IP,IM,KK,KL,KJ,zx⟩:=uL (K:=K) (n:=n);let xC:∀ A,A∈mN n K->Mp:=fun A hA=>sL (IN ⟨A,hA⟩)*sD (IP ⟨A,hA⟩)*sU (IM ⟨A,hA⟩)
 have wq:∀(A:ad (jF n) K) (hA:A∈mN n K) (L:mC n K) (u:jF n->Kˣ) (U:vx n K),A=L.1*kN u*U.1->xC A hA=sL L*sD u*sU U:=by
  intro A hA L u U vV;obtain⟨rfl,rfl,rfl⟩:=Df ((zx ⟨A,hA⟩).symm.trans vV)
  rfl
 have x9:∀(u:jF n->Kˣ) (c:jF n) (v:jF n->K) (hv:∀ i,i<=c->v i=0),kN u*kB c v hv*(kN u)⁻¹∈mC n K:=fun u c v hv=>by
  refine⟨fun i => ?_,fun i j kc => ?_⟩
  · show (ao (fun r=>(u r:K))*(kB c v hv).1*ao (fun r=>((u r)⁻¹:K))) i i=1
    rw[bI,bV]
    have:(kB c v hv).1 i i=1:=by
      change (1:j7 (jF n) (jF n) K) i i+(if i=c then v i else 0)=1;rw[a0];by_cases h:i=c
      · subst h;rw[kE rfl,hv i nf,j2]
      · rw[jS h,j2]
    rw[this,jW,n1 (u i).ne_zero]
  · show (ao (fun r=>(u r:K))*(kB c v hv).1*ao (fun r=>((u r)⁻¹:K))) i j=0
    rw[bI,bV]
    have:(kB c v hv).1 i j=0:=by
      change (1:j7 (jF n) (jF n) K) i j+(if j=c then v i else 0)=0;rw[aA kc.ne,kv];by_cases h:j=c
      · subst h;rw[kE rfl,hv i kc.le]
      · rw[jS h]
    rw[this,jV,ky]
 have tT:∀(u:jF n->Kˣ) (L:mC n K),kN u*L.1*(kN u)⁻¹∈mC n K:=fun u L=>⟨fun i=>by
    change (ao (fun r=>(u r:K))*L.1.1*ao (fun r=>((u r)⁻¹:K))) i i=1;simp[bV,bI,L.2.1 i],
   fun i j kc=>by
    change (ao (fun r=>(u r:K))*L.1.1*ao (fun r=>((u r)⁻¹:K))) i j=0;simp[bV,bI,L.2.2 i j kc]⟩
 have FV:∀(u:jF n->Kˣ) (U:vx n K),kN u*U.1*(kN u)⁻¹∈vx n K:=fun u U=>⟨fun i=>by
    change (ao (fun r=>(u r:K))*U.1.1*ao (fun r=>((u r)⁻¹:K))) i i=1;simp[bV,bI,U.2.1 i],
   fun i j tB=>by
    change (ao (fun r=>(u r:K))*U.1.1*ao (fun r=>((u r)⁻¹:K))) i j=0;simp[bV,bI,U.2.2 i j tB]⟩
 have Ay:∀(u:jF n->Kˣ) (L:mC n K),sD u*sL L*(sD u)⁻¹=sL ⟨kN u*L.1*(kN u)⁻¹,tT u L⟩:=fun u L=>ul lj j5 km kt kp sL o2
    (sD u) (kN u) (vS u) L _ rfl (fun c v hv _ => x9 u c v hv)
 let QG:=mC n K⊕(jF n->Kˣ)⊕jF (n-1)
 let wJ:jF (n-1)->jF n:=fun k=>⟨k.val,by omega⟩
 let wb:jF (n-1)->jF n:=fun k=>⟨k.val+1,by omega⟩
 have mq:∀ k:jF (n-1),wJ k≠wb k:=fun k h=>by have:=fw.inj h;omega
 let n0:QG->ad (jF n) K
  | aF L=>L.1
  | aM (aF u)=>kN u
  | aM (aM k)=>qx (mq k) 1
 let ql:QG->Mp
  | aF L=>sL L
  | aM (aF u)=>sD u
  | aM (aM k)=>l6 (mq k) 1
 let R:pF (ad (jF n) K×Mp):=aV (bR fun g=>(n0 g,ql g))
 have tb:∀ g:QG,(n0 g,ql g)∈R:=fun g=>aC ⟨g,rfl⟩;have x8:∀{i j:jF n} (kc:i≠j) (t:K),(nI kc t,eL kc t)∈R:=by
  intro i j kc t;rcases nm kc with oz | t8
  ·
    have sl:∀ d:kK,1<=d -> ∀(a b:jF n) (nO:a < b),b.val-a.val=d -> ∀ s:K,(nI nO.ne s,eL nO.ne s)∈R:=by
      intro d;induction d with
      | zero=>intro h;omega
      | succ d ih =>
        intro _ a b nO pG s;by_cases Qr:d=0
        · subst Qr
          let k:jF (n-1):=⟨a.val,by omega⟩
          have wD:a=wJ k:=d1 rfl;have Jl:b=wb k:=d1 (by change b.val=a.val+1;omega)
          have h1:(qx (mq k) 1,l6 (mq k) 1)∈R:=tb (aM (aM k));have Po:wJ k < wb k:=cJ k.val
          let Lm:mC n K:=⟨nI (mq k).symm (-s),⟨fun r=>by simp only[lN,av,a0,ah,
               jS (fun h:wb k=r/\wJ k=r=>(mq k).symm (h.1.trans h.2.symm)),j2],
            fun r c ph=>by
              simp only[lN,av,aA ph.ne,kv,ah,jS (fun h:wb k=r/\wJ k=c=>not_lt.mpr Po.le (h.1.symm ▸ h.2.symm ▸ ph))]⟩⟩
          have h2:(nI (mq k).symm (-s),eL (mq k).symm (-s))∈R:=by rw[<-xp Po (-s)];exact tb (aF Lm)
          have GO:=R.mul_mem (R.mul_mem h1 h2) (R.inv_mem h1);have CT:qx (mq k) 1*nI (mq k).symm (-s)*(qx (mq k) 1)⁻¹=nI (mq k) s:=by rw[sp];congr 1;simp
          have FJ:l6 (mq k) 1*eL (mq k).symm (-s)*(l6 (mq k) 1)⁻¹=eL (mq k) s:=lb j5 km kt kp lj _ (o5 _ _) (o5 _ _) (by rw[pz,<-kO,<-jM,<-jM,CT]);have tc:(nI (mq k) s,eL (mq k) s)∈R:=by simpa only[bx,cP,CT,FJ] using GO
          have u7:∀(x y:jF n) (tR:x≠y),x=wJ k->y=wb k->(nI tR s,eL tR s)∈R:=by rintro _ _ _ rfl rfl;exact tc
          exact u7 a b nO.ne wD Jl
        · let k:jF (n-1):=⟨b.val-1,by omega⟩
          have Jl:b=wb k:=d1 (by change b.val=b.val-1+1;omega)
          have D7:a < wJ k:=show a.val < b.val-1 by omega
          have h1:(qx (mq k) 1,l6 (mq k) 1)∈R:=tb (aM (aM k));have h2:(nI D7.ne (-s),eL D7.ne (-s))∈R:=ih (by omega) a (wJ k) D7 (by change b.val-1-a.val=d;omega) (-s)
          have GO:=R.mul_mem (R.mul_mem h1 h2) (R.inv_mem h1);have CT:qx (mq k) 1*nI D7.ne (-s)*(qx (mq k) 1)⁻¹=nI nO.ne s:=by
           rw[uO];apply aP;ext r c;rw[aN,aN,pR,li,li,li];have GS:a≠wb k:=Jl ▸ nO.ne;have wD:a≠wJ k:=D7.ne;have v3:wJ k≠wb k:=mq k;simp only[lN,av,ak,ah,bd,bF,pO,Jl];rcases m4 r (wJ k) with rfl | Ky<;>rcases m4 c (wJ k) with rfl | zD
           · simp[v3,v3.symm,wD,GS]
           · rcases m4 c (wb k) with rfl | wd
             · simp[v3,v3.symm,wD,GS]
             · simp[zD,wd,bA zD,bA wd,wD,GS]
           · rcases m4 r (wb k) with rfl | yv
             · simp[v3,v3.symm,wD,GS]
             · simp[Ky,yv,v3,v3.symm]
           · rcases m4 r (wb k) with rfl | yv<;>rcases m4 c (wb k) with rfl | wd
             · simp[v3.symm,wD,GS]
             · simp[v3.symm,zD,wd,bA zD,bA wd,wD,GS]
             · simp[Ky,yv,v3.symm]
             · simp[Ky,yv,zD,wd,bA zD,bA wd]
          have FJ:l6 (mq k) 1*eL D7.ne (-s)*(l6 (mq k) 1)⁻¹=eL nO.ne s:=lb j5 km kt kp lj _ (o5 _ _) (o5 _ _) (by rw[pz,<-kO,<-jM,<-jM,CT]);simpa only[bx,cP,CT,FJ] using GO
    exact sl (j.val-i.val) (by omega) i j oz rfl t
  · let Lm:mC n K:=⟨nI t8.ne' t,⟨fun r=>by simp only[lN,av,a0,ah,jS (fun h:i=r/\j=r=>t8.ne' (h.1.trans h.2.symm)),j2],fun r c ph=>by simp only[lN,av,aA ph.ne,kv,ah,jS (fun h:i=r/\j=c=>not_lt.mpr t8.le (h.1.symm ▸ h.2.symm ▸ ph))]⟩⟩
    rw[<-xp t8 t];exact tb (aF Lm)
 have Cb:∀ U:vx n K,(U.1,sU U)∈R:=fun U=>by
  obtain⟨l,Ok,Ol⟩:=w1 U;have tS:∀(m:oe (Σ i:jF n,Σ j:jF n,Σ' (_:i≠j),K)),(∀ x∈m,x.1 < x.2.1) -> ∀ V:vx n K,V.1=(m.map fun x=>nI x.2.2.1 x.2.2.2).prod->(V.1,sU V)∈R:=by
    intro m;induction m with
    | nil =>
      intro _ V hV;have hV1:V=1:=ac (by simpa using hV);subst hV1;simp only[kD];exact R.one_mem
    | cons x m ihm =>
      intro hm V hV;have hx:x.1 < x.2.1:=hm x cn;let E:vx n K:=⟨nI hx.ne x.2.2.2,⟨fun r=>by simp only[lN,av,a0,ah,jS (fun h:x.1=r/\x.2.1=r=>hx.ne (h.1.trans h.2.symm)),j2],fun r s GM=>by simp only[lN,av,aA GM.ne',kv,ah,jS (fun h:x.1=r/\x.2.1=s=>not_lt.mpr hx.le (h.1.symm ▸ h.2.symm ▸ GM))]⟩⟩
      have LG:(m.map fun y=>nI y.2.2.1 y.2.2.2).prod∈vx n K:=by
        have:(m.map fun y=>nI y.2.2.1 y.2.2.2).prod=E.1⁻¹*V.1:=by
          have FO:E.1*(m.map fun y=>nI y.2.2.1 y.2.2.2).prod=V.1:=by rw[hV];rfl
          rw[<-FO];group
        rw[this];exact (vx n K).mul_mem ((vx n K).inv_mem E.2) V.2
      let W:vx n K:=⟨_,LG⟩
      have Tu:V=E*W:=ac (by simpa[E,W] using hV);rw[Tu,jM,g5,<-bx];refine R.mul_mem ?_ (ihm (fun y hy=>hm y (bM x hy)) W rfl);rw[xn hx x.2.2.2];exact x8 hx.ne x.2.2.2
  exact tS l Ok U Ol
 have uH:aV (bR n0) = ⊤ := by
  rw[Cm,<-nP,gD];rintro _ (⟨j,a,rfl⟩ | ⟨i,j,kc,t,rfl⟩)
  · have:kP j a=kN (aa 1 j a):=by
      apply aP;ext r c;rcases m4 r c with rfl | ph
      · rcases m4 r j with rfl | nY<;>simp[kP,kN,cf, *]
      · simp[kP,kN,eQ _ ph]
    rw[this];exact aC ⟨aM (aF _),rfl⟩
  · have hR:=x8 kc t
    have BV:∀ p∈R,p.1∈aV (bR n0):=fun p hp=>bC (by rintro _ ⟨g,rfl⟩;exact aC ⟨g,rfl⟩)
        (Subgroup.one_mem _) (fun _ _ _ _ => Subgroup.mul_mem _)
        (fun _ _ => Subgroup.inv_mem _) hp
    exact BV _ hR
 have vL:∀ A (hA:A∈mN n K),(A,xC A hA)∈R:=fun A hA=>by have hf:=zx ⟨A,hA⟩;have KD:(A,xC A hA)=((IN ⟨A,hA⟩).1,sL (IN ⟨A,hA⟩))*(kN (IP ⟨A,hA⟩),sD (IP ⟨A,hA⟩))*((IM ⟨A,hA⟩).1,sU (IM ⟨A,hA⟩)):=eI hf rfl;rw[KD];exact R.mul_mem (R.mul_mem (tb (aF _)) (tb (aM (aF _)))) (Cb _)
 have oF:∀(g:QG) (A:ad (jF n) K) (hA:A∈mN n K) (Jd:n0 g*A∈mN n K),xC (n0 g*A) Jd=ql g*xC A hA:=by
  intro g A hA Jd;set L:=IN ⟨A,hA⟩;set u:=IP ⟨A,hA⟩;set U:=IM ⟨A,hA⟩;have vV:A=L.1*kN u*U.1:=zx ⟨A,hA⟩;have RL:xC A hA=sL L*sD u*sU U:=rfl;rcases g with Me | (v | k)
  ·
    have K2:Me.1*A=(Me*L).1*kN u*U.1:=by rw[vV];simp[jC]
    rw[wq _ Jd (Me*L) u U K2,RL];simp[ql,jM,jC]
  ·
    let L':mC n K:=⟨kN v*L.1*(kN v)⁻¹,tT v L⟩
    have K2:kN v*A=L'.1*kN (v*u)*U.1:=by rw[vV,jM];simp[L',jC]
    rw[wq _ Jd L' (v*u) U K2,RL];change sL L'*sD (v*u)*sU U=sD v*(sL L*sD u*sU U);rw[<-Ay v L,jM];group
  ·
    let j8:=wJ k;let m6:=wb k;have kc:j8≠m6:=mq k;have v3:j8 < m6:=cJ k.val;let sk:=qx (K:=K) kc 1
    have vr:L.1 m6 j8≠0:=ug k vV Jd;let α:Kˣ:=ag (L.1 m6 j8) vr
    let GB:mC n K:=⟨nI (mq k).symm (α:K),v7 (show j8 < m6 from dk.mpr (cJ k.val)) (α:K)⟩
    let lU:mC n K:=L*GB⁻¹
    have yj:lU.1 m6 j8=0:=by
      have Ou:(GB⁻¹:mC n K).1=nI kc.symm (-(α:K)):=by apply aP;rw[show (GB⁻¹:mC n K).1=GB.1⁻¹ from rfl,zL]
      change (L.1*(GB⁻¹:mC n K).1).1 m6 j8=0;rw[Ou];change (L.1.1*(nI kc.symm (-(α:K))).1) m6 j8=0;rw[lN,fi,bu,av];simp only[au,ah];rw[ap m6 (fun b _ hb=>by simp[hb.symm]) (by simp)];simp[L.2.1 m6,α]
    have Ea:sk*lU.1*sk⁻¹∈mC n K:=sr k lU yj;let mn:mC n K:=⟨sk*lU.1*sk⁻¹,Ea⟩
    have B3:l6 kc 1*sL lU*(l6 kc 1)⁻¹=sL mn:=ul lj j5 km kt kp sL o2
        (l6 kc 1) sk (pz kc 1) lU mn rfl fun c v hv pT=>by
          have h0x:(kB c v hv:GL (jF n) K).1 m6 j8=0:=by
           change ((1:j7 (jF n) (jF n) K)+bK fun a b=>if b=c then v a else 0) m6 j8=0;simp only[av,aA kc.symm,kv,aT];split_ifs with hc
           · subst hc;rw[pT m6 rfl,yj]
           · rfl
          exact sr k ⟨kB c v hv,nF c v hv⟩ h0x
    let xf:mC n K:=⟨nI kc.symm (-(α:K)⁻¹),v7 (show j8 < m6 from dk.mpr (cJ k.val)) _⟩
    let r4:vx n K:=⟨nI kc ((α:K)⁻¹),wX v3 _⟩
    let El:jF n->Kˣ:=aa (1:jF n->Kˣ) j8 α*aa (1:jF n->Kˣ) m6 α⁻¹
    have HB:sD El=hL j8 α*hL m6 α⁻¹:=by rw[jM,vt,vt]
    let tU:K:=((u j8)⁻¹:K)*(u m6:K)*(α:K)⁻¹
    let xe:vx n K:=⟨nI kc tU,wX v3 tU⟩
    have zb:(kN u)⁻¹*r4.1*kN u=xe.1:=by
      rw[<-kO kN];apply aP;ext r c;change ((ao (fun i=>((u⁻¹ i:Kˣ):K))*(nI kc (α:K)⁻¹).1:j7 (jF n) (jF n) K)*ao (fun i=>(u i:K))) r c=(nI kc tU).1 r c;simp only[bV,bI,lN,av,ak,ah,Pi.inv_apply,al,tU];by_cases ph:r=c
      · subst ph;rw[jS (fun h:j8=r/\m6=r=>kc (h.1.trans h.2.symm)),jS (fun h:j8=r/\m6=r=>kc (h.1.trans h.2.symm))]
        simp
      · by_cases h:j8=r/\m6=c
        · rcases h with ⟨rfl,rfl⟩;simp[ph];ring
        · simp[ph,jS h]
    have zs:(sD u)⁻¹*sU r4*sD u=sU xe:=by rw[xn v3,xn v3,<-kO sD];have hc:=lb j5 km kt kp lj (sD u⁻¹) (o5 kc (α:K)⁻¹) (o5 kc tU) (by rw[vS,kO kN,<-kO mm,ny,<-jM mm,<-jM mm,zb]);rwa[kO sD,ny,<-kO sD] at hc
    have C5:l6 kc 1*sL GB=sL xf*sD El*sU r4:=by rw[xp v3,xp v3,HB,xn v3];exact Bz kc α
    have Ip:sk*GB.1=xf.1*kN El*r4.1:=by have hm:=jI j5 C5;simp only[jM,pz,rU,vS,EX] at hm;simp only[<-jM mm] at hm;apply aP;ext r c;exact ki (ki (jI aI hm) (aF r)) (aF c)
    have A5:L=lU*GB:=by simp[lU]
    have K2:sk*A=(mn*xf).1*kN (El*u)*(xe*U).1:=by
      have hLE:L.1=lU.1*GB.1:=jI aI A5;have hEU:r4.1*kN u=kN u*xe.1:=by rw[<-zb];group
      calc sk*A=(sk*lU.1*sk⁻¹)*(sk*GB.1)*kN u*U.1:=by
            rw[vV,hLE];group
        _ = mn.1*xf.1*kN El*(r4.1*kN u)*U.1:=by rw[Ip];simp only[mn,jC]
        _ = (mn*xf).1*kN (El*u)*(xe*U).1:=by have TO:(mn*xf).1=mn.1*xf.1:=rfl;have TQ:(xe*U).1=xe.1*U.1:=rfl;rw[TO,TQ,jM kN,hEU];simp only[El,jM kN,jC]
    rw[wq _ Jd (mn*xf) (El*u) (xe*U) K2,RL];change sL (mn*xf)*sD (El*u)*sU (xe*U)=l6 kc 1*(sL L*sD u*sU U);have RJ:sU r4*sD u=sD u*sU xe:=by rw[<-zs];group
    calc sL (mn*xf)*sD (El*u)*sU (xe*U)
        = sL mn*sL xf*sD El*(sD u*sU xe)*sU U:=by simp only[jM,jC]
      _ = sL mn*(sL xf*sD El*sU r4)*sD u*sU U:=by rw[<-RJ];group
      _ = (l6 kc 1*sL lU*(l6 kc 1)⁻¹)*(l6 kc 1*sL GB)*sD u*sU U:=by rw[<-B3,<-C5]
      _ = l6 kc 1*(sL L*sD u*sU U):=by
            conv_rhs=>rw[A5,jM]
            group
 obtain⟨sM,CI,EZ⟩ :=
  qf (mN n K) xC n0 ql uH oF
    (fun As=>u9 As) vL
 have BG:GI sM (mN n K):=by rw[we];have h1:jH (fun A:mN n K=>sL (IN A)*sD (IP A)*sU (IM A)):=((xR.comp KK).mul (E0.comp KL)).mul (EY.comp KJ);exact h1.congr fun A=>(EZ A.1 A.2).symm
 have Cf:(1:ad (jF n) K)∈mN n K:=fun k=>by
  have:lu (1:j7 (jF n) (jF n) K) k=1:=by ext i j;simp[lu,ak,ju]
  change pb (lu (1:j7 (jF n) (jF n) K) k).det;rw[this,c5];exact isUnit_one
 have xQ:jH sM:=nV sM yC ⟨1,Cf⟩ BG;have q4:∀ A,j5 (sM A)=mm A:=by
  have mT:j5.comp sM=mm:=by
    apply MonoidHom.ext_iff.mpr;intro A;have o0:A∈aV (bR n0):=uH.symm ▸ dN A
    refine bC ?_ (by simp)
      (fun x y _ _ hx hy=>by simp[jM,hx,hy])
      (fun x _ hx=>by simp[kO,hx]) o0
    rintro _ ⟨g,rfl⟩;change j5 (sM (n0 g))=mm (n0 g);rw[CI];rcases g with L | (u | k)
    · exact rU L
    · exact vS u
    · exact pz (mq k) 1
  exact fun A=>gT mT A
 have ty:∀ j a,sM (kP j a)=hL j a:=fun j a=>by
  have hda:kP j a=n0 (aM (aF (aa (1:jF n->Kˣ) j a))):=by
    apply aP;ext r c;change ao _ r c=ao _ r c;by_cases ph:r=c
    · subst ph;by_cases nY:r=j<;>simp[nY]
    · simp[ph]
  rw[hda,CI (aM (aF (aa (1:jF n->Kˣ) j a)))];exact vt j a
 have xo:∀{i j:jF n} (kc:i≠j) (t:K),sM (nI kc t)=eL kc t:=fun kc t=>lG j5 km kt kp lj (o5 kc t) (q4 _)
    (by rw[<-mU,om,kD])
 exact⟨sM,xQ,q4,ty,xo⟩
lemma qG {n:kK}{g:Sp n K} (hg:g∈j4 n K)
  {S R:j7 (jF n) (jF n) K} (hS:Sᵀ=S) (hR:Rᵀ=R)
  {M:ad (jF n) K}
  (mT:mP S hS*mm M*ls*mP R hR=g) :
  S=kL g*(jL g)⁻¹ /\ M=md g hg/\R=(jL g)⁻¹*kx g:=by
 have zF:aW (-S*(M⁻¹).1ᵀ) (M.1-S*(M⁻¹).1ᵀ*R) (-(M⁻¹).1ᵀ) (-(M⁻¹).1ᵀ*R)=g.1:=by rw[<-mT];simp only[mP,mm,cB,cX,ls,be,af];simp[az,lr,k0]
 have hC:-(M⁻¹).1ᵀ=jL g:=by have:=jI Matrix.toBlocks₂₁ zF;simpa[jL] using this
 have hA:S*jL g=kL g:=by
  have:=jI Matrix.toBlocks₁₁ zF
  rw[show -S*(M⁻¹).1ᵀ=S * -(M⁻¹).1ᵀ by simp,hC] at this;simpa[kL] using this
 have hD:jL g*R=kx g:=by have:=jI Matrix.toBlocks₂₂ zF;rw[hC] at this;simpa[kx] using this
 have xy:pb (jL g).det:=hg
 refine⟨by rw[<-hA,az,bD _ xy,bu],?_,
  by rw[<-hD,<-az,bJ _ xy,bP]⟩
 have y8:(M⁻¹).1 = -(jL g)ᵀ:=by
  have:=jI eX (jI Neg.neg hC)
  simpa using this
 have nu:(M⁻¹).1*(-((jL g)⁻¹)ᵀ)=1:=by rw[y8,sm,cS,bD _ (by rwa[cb])]
 apply aP;have h0:=jI (M.1 * ·) nu;rw[<-az,show M.1*(M⁻¹).1=1 from M.val_inv,bP,bu] at h0;exact h0.symm
lemma uc {n:kK}{g:Sp n K} (hg:g∈j4 n K)
  (j:jF n) (rX:nw j*g∈j4 n K) :
  (kL g*(jL g)⁻¹) j j≠0:=by
 let C:=jL g
 let S:=kL g*C⁻¹
 have PQ:jL (nw j*g)=((1-jR j)-jR j*S)*C:=by
  have zF:jL (nw j*g) = -jR j*kL g+(1-jR j)*C:=by
    have Ob:(nw j*g).1=(nw j).1*aW (kL g) (pM g) (jL g) (kx g):=by change (nw j).1*g.1 = _;rw[<-l3 g]
    change (nw j*g).1.toBlocks₂₁ = -jR j*kL g+(1-jR j)*jL g;rw[Ob];simp[nw,af]
  have TV:C⁻¹*C=1:=bJ C hg;have hSC:jR j*S*C=jR j*kL g:=by dsimp only[S];rw[az,az,TV,bu]
  rw[zF,show ((1-jR j)-jR j*S)*C=(1-jR j)*C-jR j*S*C from iy _ _ _,hSC,sf];abel
 have CW:((1-jR j)-jR j*S).det = -S j j:=by
  let Q:=(1-jR j)-jR j*S
  rw[fy Q j,ap j]
  · have TC:Q j j = -S j j:=by simp[Q,jR]
    have LE:Q.adjugate j j=1:=by
     rw[dE];have Dm:Q.updateRow j (bo j 1)=1:=by
      ext r c;simp only[d3,cg,ak];by_cases nY:r=j
      · subst nY;simp[wY]
      · simp[nY,bA nY,Q,jR,au,ak]
     rw[Dm,c5]
    rw[TC,LE,jW]
  · intro r _ nY
    have:Q r j=0:=by simp[Q,nY,bA nY,jR,au]
    rw[this,ky]
  · intro h;exact lV (ae j) h
 have Uw:pb (jL (nw j*g)).det:=rX;rw[PQ,dO,CW] at Uw;exact neg_ne_zero.mp (De Uw).ne_zero
theorem sJ {n:kK}
  [jO K][nn K][zT K][GH K][rs K]
  (lj:Odd (jY K))
  {Mp:Type u}[oI Mp][jO Mp][k1 Mp]
  (j5:Mp →* Sp n K) (t1:nM j5) (km:aO j5)
  (kt:j5.ker<=bm Mp) (kp:ay j5.ker=2)
  (H0:∀(j:jF n) (a b:Kˣ),
    let mc:=fun x:K=>mf j5 km kt kp lj (mj j x) (lF _)
    let m5:=fun y:K=>mf j5 km kt kp lj (lW j y) (by
     have:∀ k:kK,(lW j y)^k=lW j ((k:K)*y):=fun k=>by
       induction k with
       | zero=>apply ac;simp[lW,bz]
       | succ k ih =>
         rw[lC,ih];apply ac;simp[lW,af,ly,sn,k0]
     rw[this,cm K,ky];apply ac;simp[lW,bz])
    let mv:=fun c:Kˣ=>mc (c:K)*m5 (-(c:K)⁻¹)*mc (c:K)
    let sF:=fun c:Kˣ=>mv c*(mv 1)⁻¹
    sF a*sF b=sF (a*b)) :
  ∃ s:Sp n K →* Mp,jH s /\ ∀ g:Sp n K,j5 (s g)=g:=by
 let p:=jY K
 have qb:∀(j:jF n) (x y:K),lW j (x+y)=lW j x*lW j y:=fun j x y=>ac (by simp[lW,af,sn,k0]);have tw:∀(j:jF n) (y:K),(lW j y)^p=1:=fun j y=>by
  have:∀ k:kK,(lW j y)^k=lW j ((k:K)*y):=fun k=>by
    induction k with
    | zero=>apply ac;simp[lW,bz]
    | succ k ih=>rw[lC,ih,<-qb];congr 1;push_cast;ring
  rw[this,cm K,ky];apply ac;simp[lW,bz]
 let nL:lB n K->Mp:=fun B=>mf j5 km kt kp lj (mP B.1 B.2) (lF B.2)
 have uE:∀ B,j5 (nL B)=mP B.1 B.2:=fun _ => lT ..
 have tA:∀ r6 r5:lB n K,nL (r6+r5)=nL r6*nL r5:=fun r6 r5=>(nE j5 km kt kp lj (lF r6.2) (lF r5.2) _
    (by rw[<-vH,<-vH];congr 1;exact k0 r6.1 r5.1)
    (by rw[<-vH];rfl)).symm
 have AH:nL 0=1:=mo ((tA 0 0).symm.trans (by rw[j2,jW]))
 have xT:∀{X:Type u}[jO X] (f:X->lB n K),jH (fun x=>(f x).1)->jH (fun x=>nL (f x)):=fun f OL=>pD j5 t1 km kt kp lj _
    (aB (kh fun r c=>by
     cases r<;>cases c
     · exact j6
     · rename_i r1 c1;exact (j9 r1 c1).comp OL
     · exact j6
     · exact j6) _) _
 let mc:jF n->K->Mp:=fun j x=>mf j5 km kt kp lj (mj j x) (lF _)
 let m5:jF n->K->Mp:=fun j y=>mf j5 km kt kp lj (lW j y) (tw j y)
 let qM:jF n->K->lB n K:=fun j x=>⟨x•jR j,by rw[aG,kk]⟩
 have po:∀ j x,mc j x=nL (qM j x):=fun _ _ => rfl;have uv:∀ j x y,mc j (x+y)=mc j x*mc j y:=fun j x y=>by rw[po,po,po,<-tA];congr 1;exact ac (sn x y (jR j))
 have At:∀ j x y,m5 j (x+y)=m5 j x*m5 j y:=fun j x y=>(nE j5 km kt kp lj (tw j x) (tw j y) _
    (by rw[<-qb,<-qb,k0]) (by rw[<-qb])).symm
 have Do:∀ j,m5 j 0=1:=fun j=>mo ((At j 0 0).symm.trans (by rw[j2,jW]));have yT:∀ j,jH (mc j):=fun j=>xT (qM j) (kh fun r c=>continuous_id.mul j6)
 have Dp:∀ j,jH (m5 j):=fun j=>pD j5 t1 km kt kp lj _
    (aB (kh fun r c=>by
     cases r<;>cases c
     · exact j6
     · exact j6
     · exact continuous_id.mul j6
     · exact j6) _) _
 let mv:jF n->Kˣ->Mp:=fun j a=>mc j (a:K)*m5 j (-(a:K)⁻¹)*mc j (a:K)
 let wL:jF n->Mp:=fun j=>mv j 1
 have uR:∀ j a,j5 (mv j a)=qJ j a:=fun j a=>by dsimp only[mv,qJ];rw[jM,jM,po,uE,lT];rfl
 have rT:∀ j,j5 (wL j)=nw j:=fun j=>(uR j 1).trans (oB j)
 have qq:∀ j a x,mv j a*mc j x*(mv j a)⁻¹=m5 j (-((a⁻¹:Kˣ):K)^2*x):=fun j a x=>lb j5 km kt kp lj (mv j a) _ _
    (by rw[uR,oP])
 have tu:∀ j a y,mv j a*m5 j y*(mv j a)⁻¹=mc j (-(a:K)^2*y):=fun j a y=>lb j5 km kt kp lj (mv j a) _ _
    (by rw[uR,vE])
 let hL:jF n->Kˣ →* Mp:=fun j =>
  { toFun:=fun a=>mv j a*(wL j)⁻¹
    map_one':=j1 _
    map_mul':=fun a b=>by
     have ht:=H0 j a b;dsimp only at ht;dsimp only[wL,mv,mc,m5];exact ht.symm}
 have x4:∀ j,jH (hL j):=fun j=>by have SV:jH (fun a:Kˣ=>(a:K)):=dP;have ye:jH (fun a:Kˣ=>-(a:K)⁻¹):=(SV.inv₀ fun a=>a.ne_zero).neg;have Qs:jH (mv j):=(((yT j).comp SV).mul ((Dp j).comp ye)).mul ((yT j).comp SV);exact Qs.mul j6
 have uG:∀ j a,j5 (hL j a)=mm (kP j a):=fun j a=>by change j5 (mv j a*(wL j)⁻¹)=mm (kP j a);rw[jM,kO,uR,rT,mW]
 have AD:∀{i j:jF n},i≠j->(∀ x y,mc i x*mc j y=mc j y*mc i x)/\(∀ x y,mc i x*m5 j y=m5 j y*mc i x)/\(∀ x y,m5 i x*mc j y=mc j y*m5 i x)/\(∀ x y,m5 i x*m5 j y=m5 j y*m5 i x):=fun {i j} kc=>⟨fun x y=>oR j5 km kt kp lj
     (lF (by rw[aG,kk]))
     (lF (by rw[aG,kk]))
     (by apply ac;simp[mP,af,k0]),
   fun x y=>oR j5 km kt kp lj
     (lF (by rw[aG,kk])) (tw j y)
     (by apply ac;simp[mP,lW,af,oi kc,oi kc.symm]),
   fun x y=>oR j5 km kt kp lj
     (tw i x) (lF (by rw[aG,kk]))
     (by apply ac;simp[mP,lW,af,oi kc,oi kc.symm]),
   fun x y=>oR j5 km kt kp lj (tw i x) (tw j y)
     (by apply ac;simp[lW,af,k0])⟩
 have uS:∀{i j:jF n},i≠j -> ∀ a b,mv i a*mv j b=mv j b*mv i a :=
  fun {i j} kc a b=>by
    obtain⟨c1,c2,c3,c4⟩:=AD kc;have P9:∀ y,mv i a*mc j y=mc j y*mv i a:=fun y=>by
     calc mc i a*m5 i (-(a:K)⁻¹)*mc i a*mc j y
         = mc i a*m5 i (-(a:K)⁻¹)*(mc i a*mc j y):=by group
       _ = mc i a*(m5 i (-(a:K)⁻¹)*mc j y)*mc i a:=by rw[c1];group
       _ = (mc i a*mc j y)*m5 i (-(a:K)⁻¹)*mc i a:=by rw[c3];group
       _ = mc j y*(mc i a*m5 i (-(a:K)⁻¹)*mc i a):=by rw[c1];group
    have Dk:∀ y,mv i a*m5 j y=m5 j y*mv i a:=fun y=>by
     calc mc i a*m5 i (-(a:K)⁻¹)*mc i a*m5 j y
         = mc i a*m5 i (-(a:K)⁻¹)*(mc i a*m5 j y):=by group
       _ = mc i a*(m5 i (-(a:K)⁻¹)*m5 j y)*mc i a:=by rw[c2];group
       _ = (mc i a*m5 j y)*m5 i (-(a:K)⁻¹)*mc i a:=by rw[c4];group
       _ = m5 j y*(mc i a*m5 i (-(a:K)⁻¹)*mc i a):=by rw[c2];group
    change mv i a*(mc j b*m5 j (-(b:K)⁻¹)*mc j b)=(mc j b*m5 j (-(b:K)⁻¹)*mc j b)*mv i a
    calc mv i a*(mc j b*m5 j (-(b:K)⁻¹)*mc j b)
        = (mv i a*mc j b)*m5 j (-(b:K)⁻¹)*mc j b:=by group
      _ = mc j b*(mv i a*m5 j (-(b:K)⁻¹))*mc j b:=by rw[P9];group
      _ = mc j b*m5 j (-(b:K)⁻¹)*(mv i a*mc j b):=by rw[Dk];group
      _ = (mc j b*m5 j (-(b:K)⁻¹)*mc j b)*mv i a:=by rw[P9];group
 have vU:∀ i j a b,hL i a*hL j b=hL j b*hL i a:=fun i j a b=>by
  by_cases kc:i=j
  · subst kc;rw[<-jM,<-jM,kq]
  · have c1:=uS kc a b
    have c2:mv i a*(wL j)⁻¹=(wL j)⁻¹*mv i a:=by
     have:=uS kc a 1;change mv i a*wL j=wL j*mv i a at this
     calc mv i a*(wL j)⁻¹=(wL j)⁻¹*(wL j*mv i a)*(wL j)⁻¹:=by group
       _ = (wL j)⁻¹*mv i a:=by rw[<-this];group
    have c3:(wL i)⁻¹*mv j b=mv j b*(wL i)⁻¹:=by
     have:=uS kc 1 b;change wL i*mv j b=mv j b*wL i at this
     calc (wL i)⁻¹*mv j b=(wL i)⁻¹*(mv j b*wL i)*(wL i)⁻¹:=by group
       _ = mv j b*(wL i)⁻¹:=by rw[<-this];group
    have c4:(wL i)⁻¹*(wL j)⁻¹=(wL j)⁻¹*(wL i)⁻¹:=by have:=uS kc 1 1;change wL i*wL j=wL j*wL i at this;rw[<-l8,<-l8,this]
    change (mv i a*(wL i)⁻¹)*(mv j b*(wL j)⁻¹)=(mv j b*(wL j)⁻¹)*(mv i a*(wL i)⁻¹)
    calc mv i a*(wL i)⁻¹*(mv j b*(wL j)⁻¹)
        = mv i a*((wL i)⁻¹*mv j b)*(wL j)⁻¹:=by group
      _ = (mv i a*mv j b)*((wL i)⁻¹*(wL j)⁻¹):=by rw[c3];group
      _ = mv j b*(mv i a*(wL j)⁻¹)*(wL i)⁻¹:=by rw[c1,c4];group
      _ = mv j b*(wL j)⁻¹*(mv i a*(wL i)⁻¹):=by rw[c2];group
 have ut:∀{i j:jF n} (kc:i≠j) (a:Kˣ),
    let eL:∀{r s:jF n} (h:r≠s),K->Mp:=fun {r s} h t=>mf j5 km kt kp lj (mm (nI h t)) (by rw[<-mU,om,kD])
    let wG:=eL kc 1*eL kc.symm (-1)*eL kc 1
    wG*hL i a*wG⁻¹=hL j a:=fun {i j} kc a=>by
  intro eL wG;have IS:j5 wG=mm (qx kc 1):=by simp only[wG,eL,qx,jM,lT,bF,pO]
  have Dm:∀ x,wG*mc i x*wG⁻¹=mc j x:=fun x=>lb j5 km kt kp lj wG _ _ (by rw[IS,vg]);have No:∀ y,wG*m5 i y*wG⁻¹=m5 j y:=fun y=>lb j5 km kt kp lj wG _ _ (by rw[IS,vh]);have hw:∀ c,wG*mv i c*wG⁻¹=mv j c:=fun c=>by simp only[mv,<-Dm,<-No];group
  change wG*(mv i a*(mv i 1)⁻¹)*wG⁻¹=mv j a*(mv j 1)⁻¹;rw[<-hw a,<-hw 1];group
 obtain⟨sM,xQ,q4,ty,xo⟩:=ym (K:=K) (n:=n) lj j5 t1 km kt kp
    hL x4 uG vU ut
 have Aw:∀(A:ad (jF n) K) (B:lB n K),sM A*nL B*(sM A)⁻¹=nL ⟨A.1*B.1*A.1ᵀ,by
     rw[aQ,aQ,br,B.2,az]⟩ :=
  fun A B=>lb j5 km kt kp lj (sM A) _ _
    (by rw[q4,vI])
 have JU:∀(j:jF n) (α:Kˣ),wL j*mc j (α:K)=mc j (-(α:K)⁻¹)*hL j (-α⁻¹)*m5 j ((α:K)⁻¹):=fun j α=>by
  have P8:(α:K)≠0:=α.ne_zero;have EC:mc j 0=1:=by rw[po,show qM j 0=(0:lB n K) from ac (r7 K (jR j)),AH]
  have M1:∀ c:Kˣ,m5 j (-(c:K)⁻¹)*mc j (c:K)*m5 j (-(c:K)⁻¹)=mv j c:=fun c=>by
    have ha:mv j c*mc j (-(c:K))=mc j (c:K)*m5 j (-(c:K)⁻¹):=by dsimp only[mv];rw[jC,<-uv,lO,EC,jW]
    have hb:m5 j (-(c:K)⁻¹)*mv j c=mv j c*mc j (c:K):=by
     have wd:=qq j c (c:K);have hs:-((c⁻¹:Kˣ):K)^2*(c:K) = -(c:K)⁻¹:=by have:=c.ne_zero;simp only[al];field_simp
     rw[hs] at wd;rw[<-wd];group
    calc m5 j (-(c:K)⁻¹)*mc j (c:K)*m5 j (-(c:K)⁻¹)
        = (m5 j (-(c:K)⁻¹)*mv j c)*mc j (-(c:K)):=by rw[jC,<-ha,<-jC]
      _ = mv j c:=by rw[hb,jC,<-uv,lO,EC,jW]
  have Cz:(wL j)⁻¹=mv j (-1):=kQ (by
    have N1:wL j=mc j 1*m5 j (-1)*mc j 1:=by dsimp only[wL,mv];simp
    have Fo:mv j (-1)=mc j (-1)*m5 j 1*mc j (-1):=by dsimp only[mv];simp
    rw[N1,Fo]
    calc (mc j 1*m5 j (-1)*mc j 1)*(mc j (-1)*m5 j 1*mc j (-1))
        = mc j 1*m5 j (-1)*(mc j 1*mc j (-1))*m5 j 1*mc j (-1):=by group
      _ = mc j 1*(m5 j (-1)*m5 j 1)*mc j (-1):=by rw[<-uv,lO,EC,jW,jC (mc j 1)]
      _ = 1:=by rw[<-At,lY,Do,jW,<-uv,lO,EC])
  have FH:hL j (-α⁻¹)*m5 j ((α:K)⁻¹)*(hL j (-α⁻¹))⁻¹=m5 j (α:K):=by
    have he:(mv j (-α⁻¹)*(wL j)⁻¹)*m5 j ((α:K)⁻¹)*(mv j (-α⁻¹)*(wL j)⁻¹)⁻¹=mv j (-α⁻¹)*(mv j (-1)*m5 j ((α:K)⁻¹)*(mv j (-1))⁻¹)*(mv j (-α⁻¹))⁻¹:=by rw[<-Cz];group
    change (mv j (-α⁻¹)*(wL j)⁻¹)*m5 j ((α:K)⁻¹)*(mv j (-α⁻¹)*(wL j)⁻¹)⁻¹ = _;rw[he,tu,qq];congr 1;simp only[bd,bF,inv_neg,ny];field_simp
  have vk:hL j (-α)*mc j ((α:K)⁻¹)*(hL j (-α))⁻¹=mc j (α:K):=by
    have he:(mv j (-α)*(wL j)⁻¹)*mc j ((α:K)⁻¹)*(mv j (-α)*(wL j)⁻¹)⁻¹=mv j (-α)*(mv j (-1)*mc j ((α:K)⁻¹)*(mv j (-1))⁻¹)*(mv j (-α))⁻¹:=by rw[<-Cz];group
    change (mv j (-α)*(wL j)⁻¹)*mc j ((α:K)⁻¹)*(mv j (-α)*(wL j)⁻¹)⁻¹ = _;rw[he,qq,tu];congr 1;simp only[bd,bF,al,inv_neg];field_simp
  have Dl:wL j*hL j (-α)*(wL j)⁻¹=hL j (-α⁻¹):=by
    have Rc:wL j*mv j (-α)*(wL j)⁻¹=mv j (-α⁻¹):=by
     have hd:wL j*(mc j ((-α:Kˣ):K)*m5 j (-((-α:Kˣ):K)⁻¹)*mc j ((-α:Kˣ):K))*(wL j)⁻¹=(wL j*mc j ((-α:Kˣ):K)*(wL j)⁻¹)*(wL j*m5 j (-((-α:Kˣ):K)⁻¹)*(wL j)⁻¹)*(wL j*mc j ((-α:Kˣ):K)*(wL j)⁻¹):=by group
     change wL j*(mc j _ * m5 j _ * mc j _)*(wL j)⁻¹ = _;rw[hd,show wL j*mc j ((-α:Kˣ):K)*(wL j)⁻¹=m5 j (-((1⁻¹:Kˣ):K)^2*((-α:Kˣ):K)) from qq j 1 _,show wL j*m5 j (-((-α:Kˣ):K)⁻¹)*(wL j)⁻¹=mc j (-((1:Kˣ):K)^2 * -((-α:Kˣ):K)⁻¹) from tu j 1 _];have e1:-((1⁻¹:Kˣ):K)^2*((-α:Kˣ):K) = -((-α⁻¹:Kˣ):K)⁻¹:=by simp
     have e2:-((1:Kˣ):K)^2 * -((-α:Kˣ):K)⁻¹=((-α⁻¹:Kˣ):K):=by simp
     exact (congrArg₂ (fun u v=>m5 j u*mc j v*m5 j u) e1 e2).trans (M1 (-α⁻¹))
    change wL j*(mv j (-α)*(wL j)⁻¹)*(wL j)⁻¹=mv j (-α⁻¹)*(wL j)⁻¹;rw[<-Rc];group
  have J0:mc j (-(α:K)⁻¹)*m5 j (α:K)=mv j (-α⁻¹)*mc j ((α:K)⁻¹):=by
    have:mv j (-α⁻¹)=mc j (-(α:K)⁻¹)*m5 j (α:K)*mc j (-(α:K)⁻¹):=by dsimp only[mv];simp
    rw[this,jC,<-uv,lY,EC,jW]
  have nT:hL j (-α⁻¹)*wL j=wL j*hL j (-α):=by rw[<-Dl];group
  have he:hL j (-α⁻¹)=(hL j (-α))⁻¹:=by rw[<-kO (hL j),show (-α)⁻¹ = -α⁻¹ by ext;simp]
  symm
  calc mc j (-(α:K)⁻¹)*hL j (-α⁻¹)*m5 j ((α:K)⁻¹)
      = mc j (-(α:K)⁻¹)*(hL j (-α⁻¹)*m5 j ((α:K)⁻¹)*(hL j (-α⁻¹))⁻¹)*hL j (-α⁻¹):=by group
    _ = (mc j (-(α:K)⁻¹)*m5 j (α:K))*hL j (-α⁻¹):=by rw[FH]
    _ = (mv j (-α⁻¹)*(wL j)⁻¹)*wL j*mc j ((α:K)⁻¹)*hL j (-α⁻¹):=by rw[J0];group
    _ = (hL j (-α⁻¹)*wL j)*mc j ((α:K)⁻¹)*hL j (-α⁻¹):=rfl
    _ = wL j*(hL j (-α)*mc j ((α:K)⁻¹)*(hL j (-α))⁻¹):=by rw[nT,he];group
    _ = wL j*mc j (α:K):=by rw[vk]
 let qU:Mp:=((bw n).map wL).prod
 have uu:j5 qU=ls:=by simp only[qU,uN,gP];rw[pv];congr 1;apply hK;intro j _;exact rT j
 let qW:∀ g,g∈j4 n K->Mp:=fun g hg=>nL ⟨kL g*(jL g)⁻¹,k8 hg⟩*sM (md g hg)*qU*nL ⟨(jL g)⁻¹*kx g,kX hg⟩
 have BC:∀ g hg,j5 (qW g hg)=g:=fun g hg=>by dsimp only[qW];rw[jM,jM,jM,uE,q4,uu,uE];exact (na hg).symm
 let n0:lB n K⊕jF n->Sp n K
  | aF B=>mP B.1 B.2
  | aM j=>nw j
 let ql:lB n K⊕jF n->Mp
  | aF B=>nL B
  | aM j=>wL j
 have uH:aV (bR n0) = ⊤ := by
  rw[Cm,<-oJ,gD];rintro _ (⟨B,hB,rfl⟩ | ⟨j,rfl⟩)
  · exact aC ⟨aF ⟨B,hB⟩,rfl⟩
  · exact aC ⟨aM j,rfl⟩
 let R:pF (Sp n K×Mp):=aV (bR fun i=>(n0 i,ql i))
 have rj:∀ B:lB n K,(mP B.1 B.2,nL B)∈R:=fun B=>aC ⟨aF B,rfl⟩;have pZ:∀ j:jF n,(nw j,wL j)∈R:=fun j=>aC ⟨aM j,rfl⟩;have uU:∀ j y,(lW j y,m5 j y)∈R:=fun j y=>by
  have h1:nw j*mj j (-y)*(nw j)⁻¹=lW j y:=by rw[<-oB,oP];simp
  have h2:wL j*mc j (-y)*(wL j)⁻¹=m5 j y:=by change mv j 1*mc j (-y)*(mv j 1)⁻¹=m5 j y;rw[qq];simp
  have Bk:=R.mul_mem (R.mul_mem (pZ j) (rj ⟨(-y)•jR j,by rw[aG,kk]⟩)) (R.inv_mem (pZ j))
  have:((nw j*mj j (-y)*(nw j)⁻¹),(wL j*nL (qM j (-y))*(wL j)⁻¹))=(lW j y,m5 j y):=eI h1 (by rw[<-po,h2])
  rwa[<-this]
 have KI:∀ A:ad (jF n) K,(mm A,sM A)∈R:=fun A=>by
  have hA:A∈aV
     ({ g | ∃(j:jF n) (a:Kˣ),g=kP j a} ∪
      { g | ∃(i j:jF n) (kc:i≠j) (t:K),g=nI kc t}):=by
    rw[nP];exact dN A
  refine bC ?_ (by rw[kD,kD];exact R.one_mem)
    (fun x y _ _ hx hy=>by simpa only[jM,<-bx] using R.mul_mem hx hy)
    (fun x _ hx=>by simpa only[kO,<-cP] using R.inv_mem hx) hA
  rintro _ (⟨j,a,rfl⟩ | ⟨i,j,kc,t,rfl⟩)
  · rw[<-mW,ty]
    change (qJ j a*(nw j)⁻¹,mv j a*(wL j)⁻¹)∈R;rw[<-bx,<-cP];have IX:∀ x,(mj j x,mc j x)∈R:=fun x=>rj ⟨x•jR j,by rw[aG,kk]⟩;have M7:(qJ j a,mv j a)∈R:=by simp only[qJ,mv,<-bx];exact R.mul_mem (R.mul_mem (IX _) (uU j _)) (IX _)
    exact R.mul_mem M7 (R.inv_mem (pZ j))
  · have h1:=qI kc t
    let Bn:lB n K:=⟨-n7 kc t,by rw[bE,lz]⟩
    have CT:mm (nI kc t)=(nw j)⁻¹*mP Bn.1 Bn.2*nw j:=by rw[<-h1];group
    have FJ:sM (nI kc t)=(wL j)⁻¹*nL Bn*wL j:=by
     rw[xo];have DL:=lb j5 km kt kp lj (wL j)⁻¹ (lF Bn.2) (by rw[<-mU mm,om kc t,kD]) (by rw[kO,rT,ny,<-h1];group)
     rw[ny] at DL;exact DL.symm
    rw[CT,FJ,<-bx,<-bx,<-cP];exact R.mul_mem (R.mul_mem (R.inv_mem (pZ j)) (rj Bn)) (pZ j)
 have wm:(ls,qU)∈R:=by
  rw[pv];dsimp only[qU]
  have:∀ l:oe (jF n),((l.map nw).prod,(l.map wL).prod)∈R:=fun l=>by
    induction l with
    | nil=>exact R.one_mem
    | cons j l ih =>
     simp only[a7,aU,<-bx];exact R.mul_mem (pZ j) ih
  exact this _
 have vL:∀ g (hg:g∈j4 n K),(g,qW g hg)∈R:=fun g hg=>by have KD:(g,qW g hg)=(mP _ (k8 hg),nL ⟨_,k8 hg⟩)*(mm (md g hg),sM (md g hg))*(ls,qU)*(mP _ (kX hg),nL ⟨_,kX hg⟩):=eI (na hg) rfl;rw[KD];exact R.mul_mem (R.mul_mem (R.mul_mem (rj ⟨_,k8 hg⟩) (KI _)) wm) (rj ⟨_,kX hg⟩)
 have oF:∀(i:lB n K⊕jF n) (g:Sp n K) (hg:g∈j4 n K) (rX:n0 i*g∈j4 n K),qW (n0 i*g) rX=ql i*qW g hg:=by
  intro i g hg rX;rcases i with qg | j
  ·
    have tS:mP (qg.1+kL g*(jL g)⁻¹) (by
         rw[fh,qg.2,k8 hg]) *
       mm (md g hg)*ls *
       mP ((jL g)⁻¹*kx g) (kX hg)=mP qg.1 qg.2*g:=by
     rw[vH qg.2 (k8 hg)];simp only[jC];congr 1;simpa only[jC] using (na hg).symm
    obtain⟨hS,hM,hR⟩:=qG rX _ _ tS;dsimp only[qW,ql];have Qx:(⟨kL (mP qg.1 qg.2*g)*(jL (mP qg.1 qg.2*g))⁻¹,k8 rX⟩:lB n K)=qg+⟨kL g*(jL g)⁻¹,k8 hg⟩:=ac hS.symm;have Qz:(⟨(jL (mP qg.1 qg.2*g))⁻¹*kx (mP qg.1 qg.2*g),kX rX⟩:lB n K)=⟨(jL g)⁻¹*kx g,kX hg⟩:=ac hR.symm;dsimp only[n0] at Qx Qz hM ⊢;rw[Qx,tA,<-hM,Qz];simp only[jC]
  ·
    let C:=jL g
    have xy:pb C.det:=hg;let S:=kL g*C⁻¹
    have rk:Sᵀ=S:=k8 hg;let tk:=C⁻¹*kx g
    have tf:tkᵀ=tk:=kX hg;let M:=md g hg
    have vr:S j j≠0:=uc hg j rX;let α:Kˣ:=ag (S j j) vr
    have xj:(α:K)=S j j:=rfl
    let rI:lB n K:=⟨bK fun r c=>S r c-(α:K)⁻¹*S r j*S j c,by
     ext r c;simp only[aZ,aT];have h1:S c r=S r c:=ki (ki rk r) c;have h2:S c j=S j c:=ki (ki rk j) c;have h3:S j r=S r j:=ki (ki rk r) j;rw[h1,h2,h3];ring⟩
    have C9:∀ r,rI.1 r j=0/\rI.1 j r=0:=fun r=>by simp only[rI,aT,<-xj];exact⟨by field_simp[α.ne_zero];ring,by field_simp[α.ne_zero];ring⟩
    let Ac:oe { r:jF n // r≠j} :=
     (bw n).filterMap fun r=>if h:r≠j then some ⟨r,h⟩ else none
    have Fy:(Ac.map aI).Nodup:=by
     have pT:∀ l:oe (jF n),l.Nodup->((l.filterMap fun r=>if h:r≠j then some (⟨r,h⟩:{ r:jF n // r≠j}) else none).map aI).Nodup:=by
       intro l;induction l with
       | nil=>simp
       | cons a l ih =>
         intro DI;obtain⟨ha,hl⟩:=dd.mp DI;by_cases UM:a≠j
         · simp only[hO,rp UM,a7,dd]
           refine⟨fun hm=>ha ?_,ih hl⟩;rcases cH.mp hm with ⟨x,hx,rfl⟩;rcases h9.mp hx with ⟨b,hb,Tj⟩;by_cases UJ:b≠j
           · rw[rp UJ,Option.some.injEq] at Tj;subst Tj;exact hb
           · simp[UJ] at Tj
         · simp only[hO,tm UM];exact ih hl
     exact pT _ (ds n)
    have DM:∀(r:jF n) (hr:r≠j),(⟨r,hr⟩:{ r:jF n // r≠j})∈Ac :=
     fun r hr=>h9.mpr ⟨r,ee r,by simp[hr]⟩
    let L3:ad (jF n) K:=(Ac.map fun r=>nI r.2 ((α:K)⁻¹*S r.1 j)).prod
    have Db:L3.1=1+bK fun r c=>if c=j/\r≠j then (α:K)⁻¹*S r j else 0:=by
     have pT:∀(m:oe { r:jF n // r≠j}),(m.map aI).Nodup->(m.map fun r=>nI r.2 ((α:K)⁻¹*S r.1 j)).prod.1 =
           1+bK fun r c=>if c=j/\r∈m.map aI then (α:K)⁻¹*S r j else 0:=by
       intro m;induction m with
       | nil=>intro _;ext r c;simp
       | cons a m ih =>
         intro DI;obtain⟨ha,R8⟩:=dd.mp DI;simp only[a7,aU,aN,ih R8,lN];have hz:aH a.1 j ((α:K)⁻¹*S a.1 j)*(bK fun r c=>if c=j/\r∈m.map aI then (α:K)⁻¹*S r j else 0)=0:=by
           ext r c;simp only[au,ah,aT];refine aL fun t _ => ?_;by_cases Du:t=j
           · have Oq:j∉m.map aI:=by
               rintro h;rcases cH.mp h with ⟨x,_,hx⟩;exact x.2 hx
             rw[Du,jS (fun h:c=j/\j∈m.map aI=>Oq h.2),jV]
           · rw[jS (fun h:a.1=r/\j=t=>Du h.2.symm),ky]
         rw[ly,jT,lM,jW,hz,j2,sc];congr 1;ext r c;simp only[av,ah,aT,dj];by_cases qe:c=j
         · rw[qe];by_cases Kv:r=a.1
           · rw[Kv,jS (fun h:j=j/\a.1∈m.map aI=>ha h.2),kE (⟨rfl,rfl⟩:a.1=a.1/\j=j),kE (⟨rfl,cq rfl⟩:j=j/\(a.1=a.1\/a.1∈m.map aI)),kv]
           · rw[jS (fun h:a.1=r/\j=j=>Kv h.1.symm),j2]
             by_cases Mm:r∈m.map aI
             · rw[kE ⟨rfl,Mm⟩,kE ⟨rfl,cI Mm⟩]
             · rw[jS (fun h=>Mm h.2),jS (fun h=>h.2.elim Kv Mm)]
         · rw[jS (fun h:a.1=r/\j=c=>qe h.2.symm),jS (fun h:c=j /\ _ => qe h.1),jS (fun h:c=j /\ _ => qe h.1),j2]
     rw[pT Ac Fy];congr 1;ext r c;simp only[aT];by_cases qe:c=j
     · rw[qe];by_cases nY:r=j
       · have t0:j∉Ac.map aI:=by
           intro h;rcases cH.mp h with ⟨x,_,hx⟩;exact x.2 hx
         rw[nY,jS (fun h=>t0 h.2),jS (fun h=>h.2 rfl)]
       · have o0:r∈Ac.map aI:=cH.mpr ⟨⟨r,nY⟩,DM r nY,rfl⟩
         rw[kE ⟨rfl,o0⟩,kE ⟨rfl,nY⟩]
     · rw[jS (fun h=>qe h.1),jS (fun h=>qe h.1)]
    have D8:(⟨S,rk⟩:lB n K)=rI+⟨L3.1*((α:K)•jR j)*L3.1ᵀ,by
         rw[aQ,aQ,br,aG,kk,az]⟩:=by
     apply ac;ext r c;let P:j7 (jF n) (jF n) K:=L3.1*((α:K)•jR j)*(L3.1)ᵀ
     have E9:P r c=(α:K)*L3.1 r j*L3.1 c j:=by
       simp only[P,au,bs,jR,ah,aZ,mJ];rw[ap j (fun b _ hb=>by
         refine mul_eq_zero_of_left (aL fun a _ => ?_) _;rw[jS (fun h:j=a/\j=b=>hb h.2.symm),jV,jV]) (by simp)]
       rw[ap j (fun a _ ha=>by
         rw[jS (fun h:j=a/\j=j=>ha h.1.symm),jV,jV]) (by simp)]
       rw[kE ⟨rfl,rfl⟩,jW];ring
     change S r c=rI.1 r c+P r c;rw[E9,Db];simp only[rI,aT,av,ak];have Ag:(α:K)≠0:=α.ne_zero;have C3:S c j=S j c:=ki (ki rk j) c;by_cases nY:r=j<;>by_cases qe:c=j
     · rw[nY,qe,<-xj];simp only[↓reduceIte,MG,yJ,Eo,j2]
       field_simp[Ag];ring
     · rw[nY,C3,<-xj];simp only[↓reduceIte,MG,yJ,Eo,j2,qe,yK,wP,kv]
       field_simp[Ag];ring
     · rw[qe,<-xj];simp only[↓reduceIte,nY,MG,yK,wP,kv,yJ,Eo,j2]
       field_simp[Ag];ring
     · rw[C3];simp only[↓reduceIte,nY,qe,MG,yK,wP,kv]
       field_simp[Ag];ring
    have Hh:wL j*nL rI=nL rI*wL j:=lI (lb j5 km kt kp lj (wL j) _ _ (by
       rw[rT];apply o7 (b:=nw j);rw[p6];apply ac;have Ek:jR j*rI.1=0:=by
         ext r c;simp only[au,jR,ah,dH];refine aL fun t _ => ?_;by_cases Du:t=j
         · rw[Du,(C9 c).2,jV]
         · rw[jS (fun h:j=r/\j=t=>Du h.2.symm),ky]
       have GR:rI.1*jR j=0:=by
         ext r c;simp only[au,jR,ah,dH];refine aL fun t _ => ?_;by_cases Du:t=j
         · rw[Du,(C9 r).1,ky]
         · rw[jS (fun h:j=t/\j=c=>Du h.1.symm),jV]
       simp[nw,mP,af,nx,lL,Ek,GR,k0]))
    have By:∀(r:jF n) (hr:r≠j) (t:K),nw j*mm (nI hr t)*(nw j)⁻¹=mP (n7 hr (-t)) (lz hr (-t)):=by
     intro r hr t;have Os:(nw (K:=K) j)⁻¹=qJ j (-1):=by rw[<-oB,ue]
     rw[Os];apply ac;have K8:((nI hr t)⁻¹).1ᵀ=1+aH j r (-t):=by rw[zL,lN];ext a b;simp[aZ,ak,ah,wY,yM]
     simp only[nw,mm,cB,cX,pQ,mP,be,af,lN,K8,bd,bF];have h1:jR (K:=K) j*aH r j t=0:=by simp[jR,hr.symm]
     have h2:aH r j t*jR (K:=K) j=aH r j t:=by simp[jR]
     have h3:jR (K:=K) j*aH j r (-t)=aH j r (-t):=by simp[jR]
     have h4:aH j r (-t)*jR (K:=K) j=0:=by simp[jR,hr]
     have Pm:(1-jR (K:=K) j)*(1+aH r j t)*(1-jR j)+jR j*(1+aH j r (-t))*jR j=1:=by simp only[lM,ly,nx,lL,jW,jT,ky,kR,h1,h2,h3,h4];abel
     have Pl:(1-jR (K:=K) j)*(1+aH r j t)*(-jR j)+jR j*(1+aH j r (-t))*(1-jR j)=n7 hr (-t):=by
       have mT:-aH r j t+aH j r (-t)=n7 hr (-t):=by ext a b;simp only[n7,av,eY,bs,ah,mJ];split_ifs<;>ring
       rw[<-mT];simp only[ua,lM,ly,nx,lL,jW,jT,ky,kR,h1,h2,h3,h4];abel
     have Pk:(-jR (K:=K) j)*(1+aH r j t)*(1-jR j)+(1-jR j)*(1+aH j r (-t))*jR j=0:=by simp only[sf,lM,ly,nx,lL,jW,jT,ky,kR,h1,h3,h4];abel
     have Pj:(-jR (K:=K) j)*(1+aH r j t)*(-jR j)+(1-jR j)*(1+aH j r (-t))*(1-jR j)=1:=by simp only[sf,ua,lM,ly,nx,lL,jW,jT,ky,kR,h1,h3,h4];abel
     rw[eg]
     exact⟨by simpa[az] using Pm,by simpa[az] using Pl,
       by simpa[az] using Pk,by simpa[az] using Pj⟩
    let Be:lB n K:=(Ac.map fun r=>(⟨n7 r.2 (-((α:K)⁻¹*S r.1 j)),lz _ _⟩:lB n K)).sum
    have M4:wL j*sM L3*(wL j)⁻¹=nL Be:=by
     have:∀ m:oe { r:jF n // r≠j},wL j*sM (m.map fun r=>nI r.2 ((α:K)⁻¹*S r.1 j)).prod*(wL j)⁻¹ =
           nL (m.map fun r=>(⟨n7 r.2 (-((α:K)⁻¹*S r.1 j)),lz _ _⟩:lB n K)).sum:=by
       intro m;induction m with
       | nil=>simp[AH]
       | cons r m ih =>
         simp only[a7,aU,jc,jM,tA];have h1:wL j*sM (nI r.2 ((α:K)⁻¹*S r.1 j))*(wL j)⁻¹=nL ⟨n7 r.2 (-((α:K)⁻¹*S r.1 j)),lz _ _⟩:=by
           rw[xo]
           exact lb j5 km kt kp lj (wL j) _ _
             (by rw[rT,By])
         rw[<-h1,<-ih];group
     exact this Ac
    have J4:m5 j ((α:K)⁻¹)*sM L3⁻¹=sM L3⁻¹*m5 j ((α:K)⁻¹):=by
     symm;apply lI;refine lb j5 km kt kp lj (sM L3⁻¹) _ _ ?_;rw[q4,<-kO mm,ny];apply ac
     have MB:(L3⁻¹).1*L3.1=1 :=
       jI (fun u:ad (jF n) K=>u.1) (o8 L3)
     have h1b:(L3.1)ᵀ*((L3⁻¹).1)ᵀ=1:=by rw[<-aQ,MB,ca]
     have UF:jR j*L3.1=jR j:=by
       rw[Db,lM,jW];suffices hz:jR j*(bK fun r c=>if c=j/\r≠j then (α:K)⁻¹*S r j else 0)=0 by rw[hz,j2]
       ext a b;simp only[au,jR,ah,aT,dH];refine aL fun t _ => ?_;by_cases Du:t=j
       · rw[Du,jS (fun h:b=j/\j≠j=>h.2 rfl),jV]
       · rw[jS (fun h:j=a/\j=t=>Du h.2.symm),ky]
     have hLe:(L3.1)ᵀ*jR j=jR j:=by
       have:=jI eX UF
       simpa only[aQ,kk] using this
     have h2:(L3.1)ᵀ*((α:K)⁻¹ • jR j)*L3.1=(α:K)⁻¹ • jR j:=by rw[fY,fX,hLe,UF]
     have hvi1:((L3⁻¹).1)⁻¹=L3.1:=cR MB;have hvi2:(L3.1)⁻¹=(L3⁻¹).1:=d5 MB;simp only[mm,cB,cX,lW,be,af,ny];rw[eg]
     exact⟨by simp,by simp,
       by simp only[cT,bu,j2,kv];exact h2,
       by simp only[cT,bu,kv];exact h1b⟩
    let dR:lB n K:=⟨bK fun r c=>-((α:K)⁻¹*C⁻¹ r j*C⁻¹ c j),by
     ext r c;simp only[aZ,aT];ring⟩
    have EO:m5 j ((α:K)⁻¹)*(sM M*qU)=(sM M*qU)*nL dR:=by
     have FX:(mm M*ls)*mP dR.1 dR.2*(mm M*ls)⁻¹=lW j ((α:K)⁻¹):=by
       have tt:(ls (K:=K) (n:=n))⁻¹=⟨aW 0 (-1) 1 0,nD (by simp) (by simp) (by simp)⟩ :=
         kQ (ac (by
           simp[ls,af,bz]))
       rw[l8,<-kO mm,tt];apply ac;have Gr:(M⁻¹).1ᵀ = -C:=by
         have nu:(-(Cᵀ))*M.1=1:=by change (-(Cᵀ))*(-((C⁻¹)ᵀ))=1;rw[sm,<-aQ,bJ C xy,ca]
         have Sz:(eG (-(Cᵀ)) M.1 nu)*M=1:=aP nu;have hi:(M⁻¹).1 = -(Cᵀ):=(jI (fun u:ad (jF n) K=>u.1) (mul_eq_one_iff_eq_inv.mp Sz)).symm;rw[hi,bE,br]
       have y8:(M⁻¹).1 = -(Cᵀ):=by have:=jI eX Gr;simpa using this
       have MA:M.1*(M⁻¹).1=1:=jI (fun u:ad (jF n) K=>u.1) (j1 M);have hM2:((M⁻¹).1)ᵀ*(M.1)ᵀ=1:=by rw[<-aQ,MA,ca]
       have Lb:(M⁻¹).1ᵀ*(-dR.1)*(M⁻¹).1=(α:K)⁻¹ • jR j:=by
         rw[Gr,y8];have Ta:C*C⁻¹=1:=bD C xy;ext r c;have h1:∀ a,∑ s:jF n,C a s*C⁻¹ s j=if a=j then 1 else 0:=fun a=>by simpa[au,ak] using ki (ki Ta a) j
         simp only[au,eY,aZ,dR,aT,mF,bs,jR,ah,mJ]
         have AX:∑ t:jF n,(∑ s:jF n,-C r s*((α:K)⁻¹*C⁻¹ s j*C⁻¹ t j)) * -C c t =
             (α:K)⁻¹*(∑ s:jF n,C r s*C⁻¹ s j)*(∑ t:jF n,C c t*C⁻¹ t j):=by
           simp only[aS,dq];refine aj rfl fun t _ => aj rfl fun s _ => by ring
         rw[AX,h1 r,h1 c]
         by_cases nY:r=j<;>by_cases qe:c=j
         · subst nY;subst qe;simp
         · simp[nY,qe,bA qe]
         · simp[nY,bA nY,qe]
         · simp[nY,bA nY,qe]
       simp only[mm,cB,cX,ls,mP,lW,be,af];rw[eg];refine⟨by simp,by simp,?_,?_⟩
       · simp only[cT,dY,bu,bP,cZ,d4,j2,kv]
         simpa only[cZ,d4,az] using Lb
       · simp only[cT,dY,bu,bP,cZ,d4,mF,j2,kv]
         exact hM2
     have qe:(sM M*qU)*nL dR*(sM M*qU)⁻¹=m5 j ((α:K)⁻¹):=lb j5 km kt kp lj (sM M*qU) _ _
         (by rw[jM,q4,uu,FX])
     rw[<-qe];group
    let vp:lB n K:=rI+Be+⟨(-(α:K)⁻¹)•jR j,by rw[aG,kk]⟩
    let Dd:ad (jF n) K:=kP j (-α⁻¹)*L3⁻¹*M
    let yo:lB n K:=dR+⟨tk,tf⟩
    have AW:wL j*qW g hg=nL vp*sM Dd*qU*nL yo:=by
     have hnS:nL ⟨S,rk⟩=nL rI*(sM L3*mc j (α:K)*(sM L3)⁻¹):=by rw[D8,tA,po,Aw]
     have xV:wL j*(nL rI*(sM L3*mc j (α:K)*(sM L3)⁻¹))=nL vp*sM (kP j (-α⁻¹)*L3⁻¹)*m5 j ((α:K)⁻¹):=by
       calc wL j*(nL rI*(sM L3*mc j (α:K)*(sM L3)⁻¹))
           = nL rI*(wL j*sM L3*(wL j)⁻¹)*(wL j*mc j (α:K))*sM L3⁻¹:=by rw[<-jC,Hh,kO sM];group
         _ = nL rI*nL Be*(mc j (-(α:K)⁻¹)*hL j (-α⁻¹))*(m5 j ((α:K)⁻¹)*sM L3⁻¹):=by rw[M4,JU];group
         _ = nL vp*sM (kP j (-α⁻¹)*L3⁻¹)*m5 j ((α:K)⁻¹):=by
               rw[J4,po,<-ty,show nL rI*nL Be*(nL (qM j (-(α:K)⁻¹))*sM (kP j (-α⁻¹)))*(sM L3⁻¹*m5 j ((α:K)⁻¹)) =
                   (nL rI*nL Be*nL (qM j (-(α:K)⁻¹))) *
                   (sM (kP j (-α⁻¹))*sM L3⁻¹)*m5 j ((α:K)⁻¹) by group,
                 <-jM sM]
               simp only[vp,qM,tA,jC]
     dsimp only[qW];change wL j*(nL ⟨S,rk⟩*sM M*qU*nL ⟨tk,tf⟩) = _
     calc wL j*(nL ⟨S,rk⟩*sM M*qU*nL ⟨tk,tf⟩)
         = (wL j*nL ⟨S,rk⟩)*(sM M*qU)*nL ⟨tk,tf⟩:=by group
       _ = nL vp*sM (kP j (-α⁻¹)*L3⁻¹)*(m5 j ((α:K)⁻¹)*(sM M*qU))*nL ⟨tk,tf⟩:=by rw[hnS,xV];group
       _ = nL vp*sM Dd*qU*nL yo:=by rw[EO];simp only[Dd,yo,jM,tA,jC]
    have Fb:mP vp.1 vp.2*mm Dd*ls*mP yo.1 yo.2=nw j*g:=by
     have:=jI j5 AW
     simpa only[jM,rT,BC,uE,q4,uu] using this.symm
    obtain⟨hSe,hMe,hRe⟩:=qG rX vp.2 yo.2 Fb
    rw[show ql (aM j)=wL j from rfl,AW]
    dsimp only[qW]
    rw[show vp=⟨kL (nw j*g)*(jL (nw j*g))⁻¹,k8 rX⟩
         from ac hSe,
       hMe,
       show yo=⟨(jL (nw j*g))⁻¹*kx (nw j*g),kX rX⟩
         from ac hRe]
 let _:k1 (Sp n K) :=
  { continuous_mul:=continuous_induced_rng.mpr
     ((continuous_subtype_val.comp rr).mul (continuous_subtype_val.comp rq))
    continuous_inv:=continuous_induced_rng.mpr (by
     have he:(fun g:Sp n K=>(g⁻¹:Sp n K).1)=fun g=>-(a8 (jF n) K)*g.1ᵀ*a8 (jF n) K:=funext fun g=>by
       have hgJ:g.1*a8 (jF n) K*g.1ᵀ=a8 (jF n) K:=g.2;have hJJ:a8 (jF n) K*a8 (jF n) K = -1:=h8 (jF n) K;have nu:g.1*(-(a8 (jF n) K)*g.1ᵀ*a8 (jF n) K)=1:=by simp only[cZ,d4,<-az,hgJ,hJJ,mF]
       have OH:g.1*(g⁻¹:Sp n K).1=1:=jI aI (j1 g);exact (cR OH).symm.trans (cR nu)
     change jH fun g:Sp n K=>(g⁻¹:Sp n K).1;rw[he];exact (continuous_const.mul continuous_subtype_val.matrix_transpose).mul j6)}
 obtain⟨s,Kn,Hy⟩ :=
  qf (j4 n K) qW n0 ql uH oF
    (fun gs=>by obtain⟨t,ht⟩:=pL gs;exact⟨mP (ao t) (bt t)*ls,fun g hg=>by rw[<-jC];exact ht g hg⟩) vL
 have vu:jH (fun g:j4 n K=>(jL g.1)⁻¹):=by
  have Jj:jH (fun g:j4 n K=>jL g.1):=kh fun r c=>(j9 (aM r) (aF c)).comp ((jZ:jH (aI:Sp n K -> _)).comp (jZ:jH (aI:j4 n K->Sp n K)));have F5:jH (fun g:j4 n K=>((jL g.1).det)⁻¹):=(co Jj).inv₀ fun g=>isUnit_iff_ne_zero.mp g.2;have F8:jH (fun g:j4 n K=>(jL g.1).adjugate):=kh fun r c=>by
     simp only[dE];exact (co (kh fun a b=>by
       by_cases ha:a=c
       · simp[d3,ha];exact j6
       · simp[d3,ha];exact (j9 a b).comp Jj))
  refine (kh fun r c=>F5.mul ((j9 r c).comp F8)).congr fun g => ?_;ext r c;simp only[iz,g7,bs,mJ];rfl
 have Ij:jH (fun g:j4 n K=>kL g.1):=kh fun r c=>(j9 (aF r) (aF c)).comp ((jZ:jH (aI:Sp n K -> _)).comp (jZ:jH (aI:j4 n K->Sp n K)));have Ii:jH (fun g:j4 n K=>jL g.1):=kh fun r c=>(j9 (aM r) (aF c)).comp ((jZ:jH (aI:Sp n K -> _)).comp (jZ:jH (aI:j4 n K->Sp n K)));have Ih:jH (fun g:j4 n K=>kx g.1):=kh fun r c=>(j9 (aM r) (aM c)).comp ((jZ:jH (aI:Sp n K -> _)).comp (jZ:jH (aI:j4 n K->Sp n K)));have Ig:jH (fun g:j4 n K=>md g.1 g.2):=by
  refine (@cN (j7 (jF n) (jF n) K) _ _).continuous_iff.mpr ((vu.matrix_transpose.neg).prodMk (?_));refine dM.comp ?_;refine Ii.matrix_transpose.neg.congr fun g => ?_;have nu:(md g.1 g.2).1*(-(jL g.1)ᵀ)=1:=by change (-((jL g.1)⁻¹)ᵀ)*(-(jL g.1)ᵀ)=1;rw[sm,<-aQ,bD _ g.2,ca]
  exact (cR nu).symm
 have Dx:GI s (j4 n K):=by
  rw[we]
  refine ((((xT (fun g:j4 n K=>⟨kL g.1*(jL g.1)⁻¹,k8 g.2⟩) (Ij.matrix_mul vu)).mul (xQ.comp Ig)).mul j6).mul
    (xT (fun g:j4 n K=>⟨(jL g.1)⁻¹*kx g.1,kX g.2⟩)
     (vu.matrix_mul Ih))).congr fun g=>(Hy g.1 g.2).symm
 have vQ:jH s:=nV s uo ⟨ls,kA⟩ Dx;have xm:∀ g:Sp n K,j5 (s g)=g:=fun g=>by
  have o0:g∈aV (bR n0):=uH.symm ▸ dN g
  refine bC ?_ (by simp)
    (fun x y _ _ hx hy=>by simp[jM,hx,hy])
    (fun x _ hx=>by simp[kO,hx]) o0
  rintro _ ⟨i,rfl⟩;rw[Kn];rcases i with B | j;exact uE B;exact rT j
 exact⟨s,vQ,xm⟩
end S6
open Q1 ValuativeRel
section S8
open scoped Classical
section S0
variable (K:Type u) [nQ K][mh K][jO K]
 [kz K]
lemma t2 (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1):∃ O:K->jE,O 0=1/\(∀ x y:K,O (x+y)=O x*O y)/\(∀ x:K,O x≠0)/\(∀ x:K,star (O x)=O (-x))/\(∀ x:K,jB K x<=1 -> O x=1)/\O ((o⁻¹:Kˣ):K)≠1/\(∀ x:K,¬jB K x<=1 -> ∃ y:K,jB K y<=1/\O (x*y)≠1):=by
 let p:=jY K
 have hp:f7 p:=(cE K p).resolve_right (by omega);have _:Fact (f7 p):=⟨hp⟩;let _:Algebra (Ee p) K:=ZMod.algebra K p
 let Md:oq (Ee p) K :=
  { carrier:={ x:K | jB K x<=1}
    add_mem':=fun {a b} ha hb=>by dsimp at ha hb ⊢;exact (map_add_le_max (jB K) a b).trans (yq ha hb)
    zero_mem':=by simp
    smul_mem':=fun c x hx=>by
     change jB K ((Mi (Ee p) K) c*x)<=1;rw[jM];have hc:jB K ((Mi (Ee p) K) c)<=1:=by
      have R9:∀ m:kK,jB K (m:K)<=1:=fun m=>by
       induction m with
       | zero=>simp
       | succ m ih=>simpa using (map_add_le_max (jB K) (m:K) 1).trans (yq ih (by simp))
      change jB K (c.cast:K)<=1;rw[ZMod.cast_eq_val];exact R9 c.val
     exact mul_le_one' hc hx}
 let Q:=K ⧸ Md
 let qπ:Q:=bQ ((o⁻¹:Kˣ):K)
 have G5:¬jB K ((o⁻¹:Kˣ):K)<=1:=by rw[jN K,oC K,jK];omega
 have HG:qπ≠0:=fun h0=>G5 ((dV Md).mp h0);let Sπ:oq (Ee p) Q:=fQ (Ee p) {qπ}
 obtain⟨Tπ,Jo⟩:=Sπ.exists_isCompl;let projS:=Sπ.projectionOnto Tπ Jo
 obtain⟨ℓ₀,hℓ₀⟩:∃ f:Sπ →ₗ[Ee p] Ee p,f ⟨qπ,cD qπ⟩=1:=by
  have I9:MH (Ee p) (fun _:Unit=>qπ):=linearIndependent_unique_iff.mpr HG;let bS:Module.Basis Unit (Ee p) Sπ:=jt I9 |>.map (jw _ _ (by simp[Sπ]))
  refine⟨bS.coord (),?_⟩;have hb:bS ()=⟨qπ,cD qπ⟩:=by apply ac;simp[bS,js]
  rw[<-hb,bS.coord_apply,bS.repr_self,Finsupp.single_eq_same]
 let ℓ : Q →ₗ[Ee p] Ee p := ℓ₀.comp projS
 have hℓ : ℓ qπ=1:=by change ℓ₀ (projS (⟨qπ,cD qπ⟩:Sπ))=1;have hp:projS (⟨qπ,cD qπ⟩:Sπ)=⟨qπ,cD qπ⟩:=Submodule.projectionOnto_apply_left (p:=Sπ) (q:=Tπ) Jo _;rw[hp,hℓ₀]
 let θ : ℝ := 2*gK/(p : ℝ)
 let ζ:jE:=i8 ((θ:jE)*gp)
 have G8:ζ ^ p=1:=by
  rw[<-Complex.exp_nat_mul]
  have:(p:jE)*((θ:jE)*gp)=2*gK*gp:=by have DF:(p:jE)≠0:=f6.mpr hp.ne_zero;simp only[θ];push_cast;field_simp
  rw[this,Complex.exp_two_pi_mul_I]
 have G9:ζ≠1:=by
  rw[Ne,Complex.exp_eq_one_iff];rintro⟨m,hm⟩;have nu:(θ:jE)=(m:jE)*(2*gK):=sV Complex.I_ne_zero (by simpa[jC] using hm);have hre:θ=(m : ℝ)*(2*gK):=by have:=jI Complex.re nu;simpa using this
  have T3:(0 : ℝ) < 2*gK:=by positivity
  have N4:(1 : ℝ) < (p : ℝ):=by exact_mod_cast hp.one_lt
  have I7:(m : ℝ)=1/(p : ℝ):=sV T3.ne' (by rw[<-hre];simp[θ];ring)
  have h0:(0 : ℝ) < (m : ℝ):=by rw[I7];positivity
  have h1:(m : ℝ) < 1:=by rw[I7,div_lt_one (by positivity)];exact N4
  have Sg:(0:jP) < m:=by exact_mod_cast h0
  have Mq:m < (1:jP):=by exact_mod_cast h1
  omega
 have Ha:∀ k:kK,ζ ^ (k % p)=ζ ^ k:=fun k=>by conv_rhs=>rw[<-Nat.div_add_mod k p,se,o3,G8,pt,jT]
 let O:K->jE:=fun x=>ζ ^ (ℓ (bQ x)).val
 have oX:O 0=1:=by simp[O]
 have kb:∀ x y,O (x+y)=O x*O y:=fun x y=>by simp only[O,iu,ub,ZMod.val_add,Ha,se]
 have Es:∀ x,O x≠0:=fun x=>t9 _ (Complex.exp_ne_zero _);have mO:∀ x,star (O x)=O (-x):=fun x=>by
  have Ev:star ζ=ζ⁻¹:=by change (starRingEnd jE) (i8 ((θ:jE)*gp)) = _;rw[<-Complex.exp_conj,jM,Complex.conj_ofReal,Complex.conj_I,ua,Complex.exp_neg]
  have oF:O x*O (-x)=1:=by rw[<-kb,lO,oX]
  have h1:star (O x)=(O x)⁻¹:=by dsimp only[O];rw[star_pow,Ev,vz]
  exact h1.trans (kQ oF)
 have kn:∀ x,jB K x<=1 -> O x=1:=fun x hx=>by have h0:(bQ x:Q)=0:=(dV Md).mpr hx;simp[O,h0]
 have n8:O ((o⁻¹:Kˣ):K)≠1:=by change ζ ^ (ℓ qπ).val≠1;rw[hℓ,ZMod.val_one p,ME];exact G9
 refine⟨O,oX,kb,Es,mO,kn,n8,fun x hx => ?_⟩;have EG:x≠0:=fun h=>hx (by simp[h]);let ux:=ag x EG
 have hvx:jU K ux < 0:=by have:=mt (jN K ux).mpr hx;omega
 let uy:Kˣ:=ux⁻¹ * o⁻¹
 refine⟨(uy:K),(jN K uy).mpr (by
  rw[kT K,oC K,oC K,jK];omega),?_⟩
 have tR:x*(uy:K)=((o⁻¹:Kˣ):K):=by change ((ux*(ux⁻¹ * o⁻¹):Kˣ):K) = _;simp
 rwa[tR]
def jA (o:Kˣ) (r:jP):zW K where
 carrier:={ x:K | jB K x<=jB K ((o ^ r:Kˣ):K)}
 zero_mem':=by simp
 add_mem':=fun {a b} ha hb=>by dsimp at ha hb ⊢;exact (map_add_le_max (jB K) a b).trans (yq ha hb)
 neg_mem':=fun {a} ha=>by dsimp at ha ⊢;rwa[cL]
omit [jO K][kz K] in
lemma kH (o:Kˣ) (x:K):x∈jA K o 0↔jB K x<=1:=by simp[jA]
lemma jG (o:Kˣ) (jK:jU K o=1) {r s:jP} (I0:r<=s) :
  jA K o s<=jA K o r:=fun x hx =>
 nA (show jB K x <= _ from hx) ((kI K).mpr (show jU K (o ^ r)<=jU K (o ^ s) by rw[k4 K,k4 K,jK];omega))
lemma lR (o:Kˣ) (jK:jU K o=1) {a b:kK} (h:a<=b) :
 jA K o (b:jP)<=jA K o (a:jP):=jG K o jK (jq.mpr h)
lemma m9 (o:Kˣ) (jK:jU K o=1) {a b:kK} (h:a<=b) :
 jA K o (-(a:jP))<=jA K o (-(b:jP)):=jG K o jK (neg_le_neg (jq.mpr h))
lemma l2 (o:Kˣ) (jK:jU K o=1) (a:Kˣ) (r:jP) (x:K):(a:K)*x∈jA K o (r+jU K a)↔x∈jA K o r:=by
 change jB K ((a:K)*x)<=jB K ((o ^ (r+jU K a):Kˣ):K)↔jB K x<=jB K ((o ^ r:Kˣ):K)
 have JX:jB K (a:K)=jB K ((o ^ (jU K a):Kˣ):K):=zV ((kI K).mpr (by simp[k4 K,jK]))
  ((kI K).mpr (by simp[k4 K,jK]))
 rw[jM,nl,aN,jM,kq (jB K ((o ^ r:Kˣ):K)),JX];have wr:0 < jB K ((o ^ (jU K a):Kˣ):K):=zero_lt_iff.mpr ((e8 _).mpr (o ^ jU K a).ne_zero);exact mul_le_mul_iff_right₀ wr
lemma jQ (o:Kˣ) (_hπ:jU K o=1) {r s:jP}{x y:K}
  (hx:x∈jA K o r) (hy:y∈jA K o s) :
  x*y∈jA K o (r+s):=by
 change jB K (x*y)<=jB K ((o ^ (r+s):Kˣ):K);rw[jM,nl,aN,jM];exact mul_le_mul' hx hy
lemma qn (o:Kˣ) (r:jP):Cp ((jA K o r:zW K):QJ K):=by
 refine jz (jA K o r) (g:=0) ?_;let γ:=ag (jB K ((o ^ r:Kˣ):K)) ((e8 _).mpr (o ^ r).ne_zero)
 rw[il];exact⟨γ,fun x (hx:jB K x < γ)=>IK hx⟩
abbrev kg (o:Kˣ) (r s:jP):Type u:=(jA K o r) ⧸ (jA K o s).comap (jA K o r).subtype
lemma kJ (o:Kˣ) (jK:jU K o=1) {r s:jP} (I0:r<=s) :
  sQ (kg K o r s)/\ay (kg K o r s)=(ay 𝓀[K])^(s-r).toNat:=by
 have Kf:∀ t:jP,Nonempty (kg K o t (t+1) ≃+ 𝓀[K]):=fun t=>by
  have tc:∀ x:jA K o t,((o ^ (-t):Kˣ):K)*x.1 ∈ 𝒪[K]:=fun x=>by
   change jB K _ <= 1;rw[<-kH]
   have:=(l2 K o jK (o ^ (-t)) t x.1).mpr x.2
   simpa[k4 K,jK] using this
  let φ:jA K o t →+ 𝓀[K] :=
   { toFun:=fun x=>ai 𝒪[K] ⟨_,tc x⟩
     map_zero':=by
       have:(⟨_,tc 0⟩ : 𝒪[K])=0:=ac (by simp)
       rw[this,m0]
     map_add':=fun x y=>by
       have:(⟨_,tc (x+y)⟩ : 𝒪[K])=⟨_,tc x⟩+⟨_,tc y⟩ :=
        ac (by simp[lM])
       rw[this,ub]}
  have km:aO φ:=fun u=>by
   obtain⟨a,rfl⟩:=bh u;have hx:((o ^ t:Kˣ):K)*a.1∈jA K o t:=by
     have wD:a.1∈jA K o 0:=(kH K o a.1).mpr a.2
     have:=(l2 K o jK (o ^ t) 0 a.1).mpr wD
     simpa[k4 K,jK] using this
   refine⟨⟨_,hx⟩,?_⟩;change ai 𝒪[K] _ = ai 𝒪[K] a;congr 1;apply ac
   have:((o ^ (-t):Kˣ):K)*((o ^ t:Kˣ):K)=1:=by rw[<-aN,<-nl,lY,zR,bF]
   change ((o ^ (-t):Kˣ):K)*(((o ^ t:Kˣ):K)*a.1)=a.1;rw[<-jC,this,jT]
  have w5:φ.ker=(jA K o (t+1)).comap (jA K o t).subtype:=by
   ext x;change ai 𝒪[K] ⟨_,tc x⟩=0↔x.1∈jA K o (t+1);rw[aX,lA K];change jB K (((o ^ (-t):Kˣ):K)*x.1) < 1↔x.1∈jA K o (t+1);by_cases EG:x.1=0
   · simp[EG,(jA K o (t+1)).zero_mem]
   · let ux:=ag x.1 EG
     have Ek:((o ^ (-t):Kˣ):K)*x.1=((o ^ (-t)*ux:Kˣ):K):=rfl;rw[Ek,kZ K];change 0 < jU K (o ^ (-t)*ux)↔jB K (ux:K)<=jB K ((o ^ (t+1):Kˣ):K);rw[kI K,kT K,k4 K,k4 K,jK];omega
  exact⟨(dv w5).symm.trans (bX φ km)⟩
 have sl:∀ d:kK,∀ a b:jP,a<=b->(b-a).toNat=d->sQ (kg K o a b)/\ay (kg K o a b)=(ay 𝓀[K])^d:=by
  intro d;induction d with
  | zero =>
   intro a b nO hd;have Tq:a=b:=by omega
   subst Tq;have pT:yO (kg K o a a):=⟨fun Bu Bt=>by
     obtain⟨mY,rfl⟩:=aR Bu;obtain⟨nG,rfl⟩:=aR Bt;exact bk.mpr ((jA K o a).add_mem ((jA K o a).neg_mem mY.2) nG.2)⟩
   have _:Uc (kg K o a a):=⟨⟨0⟩,fun q=>pT.elim q 0⟩;exact⟨Finite.of_subsingleton,by simp⟩
  | succ d ih =>
   intro a b nO hd;have UL:a<=b-1:=by omega
   obtain⟨UD,zA⟩:=ih a (b-1) UL (by omega);obtain⟨e1⟩:=Kf (b-1);have OY:b-1+1=b:=by omega
   let H_b:zW (jA K o a):=(jA K o b).comap (jA K o a).subtype
   let H_m:zW (jA K o a):=(jA K o (b-1)).comap (jA K o a).subtype
   have sN:H_b<=H_m:=fun x hx=>jG K o jK (by omega) hx;let j5:kg K o a b →+ kg K o a (b-1):=cp H_b H_m (fD _) sN
   have BL:aO j5:=fun q=>by obtain⟨x,rfl⟩:=aR q;exact⟨aD x,rfl⟩
   have xY:jA K o (b-1)<=jA K o a:=jG K o jK UL;let ι0:jA K o (b-1) →+ kg K o a b:=(fN H_b).comp (d2 xY)
   have Cu:ι0.ker=(jA K o b).comap (jA K o (b-1)).subtype:=by ext x;change fN H_b ⟨x.1,xY x.2⟩=0↔x.1∈jA K o b;exact de _
   let ι:kg K o (b-1) b →+ kg K o a b:=i4 _ ι0 fun x hx=>Cu.symm ▸ hx
   have sv:bG ι:=fun Bu Bt h=>by
     obtain⟨mY,rfl⟩:=aR Bu;obtain⟨nG,rfl⟩:=aR Bt
     have:mY-nG∈ι0.ker:=by change ι0 (mY-nG)=0;rw[sh];exact sub_eq_zero.mpr h
     rw[Cu] at this;have h1:mY.1-nG.1∈jA K o b:=this;refine bk.mpr ?_;change -mY.1+nG.1∈jA K o b
     convert (jA K o b).neg_mem h1 using 1;ring
   have yR:ι.range=j5.ker:=by
     ext q;constructor
     · rintro⟨q0,rfl⟩
       obtain⟨x,rfl⟩:=aR q0;exact (de _).mpr x.2
     · intro hq
       obtain⟨x,rfl⟩:=aR q;have hxm:x.1∈jA K o (b-1):=(de (N:=H_m) x).mp hq;exact⟨aD ⟨x.1,hxm⟩,rfl⟩
   have SC:sQ 𝓀[K]:=inferInstance;have U6:kg K o (b-1) b ≃+ 𝓀[K]:=(dv (by rw[OY])).trans e1;have Mx:sQ (kg K o (b-1) b):=f3 𝓀[K] U6.symm.toEquiv;have B6:ay (kg K o (b-1) b)=ay 𝓀[K]:=ef U6.toEquiv;have pX:ay j5.ker=ay 𝓀[K]:=by rw[<-yR,<-B6];exact (ef (ic ι sv)).symm
   have OJ:sQ j5.ker:=by rw[<-yR];exact f3 _ (ic ι sv)
   have wS:(kg K o a b ⧸ j5.ker) ≃+ kg K o a (b-1):=bX j5 BL;have My:sQ (kg K o a b ⧸ j5.ker):=f3 _ wS.symm.toEquiv;have H6:sQ (kg K o a b):=by
     let fbij:(kg K o a b ⧸ j5.ker)×j5.ker->kg K o a b:=fun p=>ab p.1+p.2.1
     refine Finite.of_surjective fbij fun z => ?_;let q:kg K o a b ⧸ j5.ker:=aD z
     exact⟨(q,⟨-ab q+z,bk.mp (bn q)⟩),by simp[fbij]⟩
   have F7:ay (kg K o a b)=(ay 𝓀[K])^(d+1):=by rw[cK j5.ker,ef wS.toEquiv,zA,pX,lC]
   exact⟨H6,F7⟩
 exact sl (s-r).toNat r s I0 rfl
lemma qk (o:Kˣ) (jK:jU K o=1)
   {O:K->jE} (kb:∀ a b,O (a+b)=O a*O b)
   (kn:∀ a,jB K a<=1 -> O a=1)
   (lw:∀ a,¬jB K a<=1 -> ∃ y,jB K y<=1/\O (a*y)≠1)
   {r s:jP} (I0:r<=s) {x:K} (hx:x∈jA K o (-s)) :
   have _:sQ (kg K o r s):=(kJ K o jK I0).1;let _:ll (kg K o r s):=ar _
   ∑ c:kg K o r s,O (x*(ab c).1) =
    if x∈jA K o (-r) then ((ay 𝓀[K]:jE)^(s-r).toNat) else 0:=by
 classical
 have ⟨OK,kp⟩:=kJ K o jK I0;let _:ll (kg K o r s):=ar _
 have hwd:∀ mE mi:jA K o r,mE.1-mi.1∈jA K o s -> O (x*mE.1)=O (x*mi.1):=by
   intro mE mi pG;have h0:x*(mE.1-mi.1)∈jA K o 0:=by simpa using jQ K o jK hx pG
   have h1:O (x*(mE.1-mi.1))=1:=kn _ ((kH K o _).mp h0);have tx:x*mE.1=x*(mE.1-mi.1)+x*mi.1:=by ring
   rw[tx,kb,h1,jT]
 by_cases GJ:x∈jA K o (-r)
 · rw[kE GJ]
   have n9:∀ c:kg K o r s,O (x*(ab c).1)=1:=fun c=>kn _ ((kH K o _).mp
     (by simpa using jQ K o jK GJ (ab c).2))
   simp only[n9,ej,ek,<-bj,kp,nsmul_eq_mul,jW,gV]
 · rw[jS GJ]
   have Fk:¬jB K (((o ^ r:Kˣ):K)*x)<=1:=by
    rw[<-kH];intro hm
    have:=(l2 K o jK (o ^ r) (-r) x).mp (by simpa[k4 K,jK] using hm)
    exact GJ this
   obtain⟨oj,rS,zw⟩:=lw _ Fk;have Di:((o ^ r:Kˣ):K)*oj∈jA K o r:=by
    have:=(l2 K o jK (o ^ r) 0 oj).mpr ((kH K o oj).mpr rS)
    simpa[k4 K,jK] using this
   let oO:jA K o r:=⟨_,Di⟩
   let j8:kg K o r s:=aD oO
   let S:=∑ c:kg K o r s,O (x*(ab c).1)
   have BE:S=O (x*oO.1)*S:=by
    dsimp only[S];rw[aS,<-cO (fm j8)];refine aj rfl fun c _ => ?_;dsimp only[fE];have pG:(ab (c+j8)).1-((ab c).1+oO.1)∈jA K o s:=by
     have mT:(aD (ab (c+j8)):kg K o r s)=aD (ab c+oO):=(bn (c+j8)).trans (by change c+j8=aD (ab c)+j8;exact jI (· + j8) (bn c).symm)
     have:=bk.mp mT
     change -(ab (c+j8)).1+((ab c).1+oO.1)∈jA K o s at this;simpa[lr,k0] using (jA K o s).neg_mem this
    rw[hwd (ab (c+j8)) (ab c+oO) pG];change O (x*((ab c).1+oO.1)) = _;rw[lM,kb,kq]
   have wT:(O (x*oO.1)-1)*S=0:=by linear_combination -BE
   have oN:O (x*oO.1)-1≠0:=sub_ne_zero.mpr (by
    simpa[oO,kq,nK] using zw)
   exact (mul_eq_zero.mp wT).resolve_left oN
lemma ss:0 < ay 𝓀[K]:=Nat.card_pos
lemma nB:(ay 𝓀[K]:jE)≠0:=f6.mpr (ss K).ne'
noncomputable def kC (o:Kˣ) (jK:jU K o=1) (M N:kK) (f:K->jE):jE :=
 have _:sQ (kg K o (-(M:jP)) (N:jP)):=(kJ K o jK (by omega)).1;let _:ll (kg K o (-(M:jP)) (N:jP)):=ar _
 ((ay 𝓀[K]:jE)⁻¹)^N * ∑ c:kg K o (-(M:jP)) (N:jP),f (ab c).1
lemma l1 (o:Kˣ) (jK:jU K o=1) (M N:kK) {f g:K->jE}
  (hfg:∀ x∈jA K o (-(M:jP)),f x=g x) :
  kC K o jK M N f=kC K o jK M N g:=by
 simp only[kC];congr 1;exact aj rfl fun c _ => hfg _ (ab c).2
lemma xG (o:Kˣ) (jK:jU K o=1) (M N:kK) (f g:K->jE):kC K o jK M N (fun x=>f x+g x)=kC K o jK M N f+kC K o jK M N g:=by simp only[kC,bc,lM]
lemma nX (o:Kˣ) (jK:jU K o=1) (M N:kK) (a:jE) (f:K->jE):kC K o jK M N (fun x=>a*f x)=a*kC K o jK M N f:=by simp only[kC,<-aS,nK]
lemma qO (o:Kˣ) (jK:jU K o=1) (M N:kK) {f:K->jE}
  (m8:∀ x y:K,x∈jA K o (-(M:jP))->y∈jA K o (-(M:jP))->x-y∈jA K o (N:jP)->f x=f y)
  {t:K} (ht:t∈jA K o (-(M:jP))) :
  kC K o jK M N (fun x=>f (x+t))=kC K o jK M N f:=by
 have ⟨_,_⟩:=kJ K o jK (show (-(M:jP))<=(N:jP) by omega);let _:ll (kg K o (-(M:jP)) (N:jP)):=ar _
 let j8:kg K o (-(M:jP)) (N:jP):=aD ⟨t,ht⟩
 simp only[kC];congr 1
 rw[<-cO (fm j8)
  (fun d:kg K o (-(M:jP)) (N:jP)=>f (ab d).1)]
 refine aj rfl fun c _ => (m8 _ _ (ab (c+j8)).2
  ((jA K o (-(M:jP))).add_mem (ab c).2 ht) ?_).symm
 have mT:(aD (ab (c+j8)):kg K o (-(M:jP)) (N:jP))=aD (ab c+⟨t,ht⟩):=by exact (bn (c+j8)).trans (by change c+j8=aD (ab c)+j8;exact jI (· + j8) (bn c).symm)
 have h1:-(ab (c+j8)).1+((ab c).1+t)∈jA K o (N:jP):=(bk (s:=(jA K o (N:jP)).comap _)).mp mT
 convert (jA K o (N:jP)).neg_mem h1 using 1;ring
lemma pU (o:Kˣ) (jK:jU K o=1) (M:kK) {N N':kK} (hN:N<=N')
  {f:K->jE}
  (m8:∀ x y:K,x∈jA K o (-(M:jP))->y∈jA K o (-(M:jP))->x-y∈jA K o (N:jP)->f x=f y) :
  kC K o jK M N' f=kC K o jK M N f:=by
 classical
 have ⟨GP,wd⟩:=kJ K o jK (show (-(M:jP))<=(N:jP) by omega);have ⟨Qo,Pe⟩:=kJ K o jK (show (-(M:jP))<=(N':jP) by omega);let _:ll (kg K o (-(M:jP)) (N:jP)):=ar _
 let _:ll (kg K o (-(M:jP)) (N':jP)):=ar _
 let H1:=(jA K o (N:jP)).comap (jA K o (-(M:jP))).subtype
 let H2:=(jA K o (N':jP)).comap (jA K o (-(M:jP))).subtype
 have sN:H2<=H1:=fun x hx=>jG K o jK (by omega) hx;let j5:kg K o (-(M:jP)) (N':jP) →+ kg K o (-(M:jP)) (N:jP):=cp H2 H1 (fD _) sN
 have km:aO j5:=fun q=>by obtain⟨x,rfl⟩:=aR q;exact⟨aD x,rfl⟩
 have ww:ay j5.ker=(ay 𝓀[K])^(N' - N):=by
  have nu:=cK j5.ker
  rw[ef (bX j5 km).toEquiv,wd,Pe,show ((N':jP) - -(M:jP)).toNat=((N:jP) - -(M:jP)).toNat+(N' - N) by omega,
   se] at nu
  exact gy (pow_pos (ss K) _) nu.symm
 have DV:∀ d:kg K o (-(M:jP)) (N:jP),(an.filter fun c=>j5 c=d).card=(ay 𝓀[K])^(N' - N):=fun d=>by
  obtain⟨j8,rfl⟩:=km d;rw[<-ww,bj]
  refine ir (fun (k:j5.ker) _ => j8+k.1) (fun k _ => aw.mpr ⟨ae _,by rw[ub,show j5 k.1=0 from k.2,j2]⟩)
   (fun QP _ QO _ h=>ac (QI h))
   (fun c hc=>⟨⟨-j8+c,by simp[ub,(aw.mp hc).2]⟩,
    ae _,by simp⟩)|>Eq.symm
 have zl:∀ c:kg K o (-(M:jP)) (N':jP),f (ab c).1=f (ab (j5 c)).1:=fun c=>by
  refine m8 _ _ (ab c).2 (ab (j5 c)).2 ?_;have mT:(aD (ab c):kg K o (-(M:jP)) (N:jP))=aD (ab (j5 c)):=by have h0:j5 (aD (ab c))=j5 c:=jI j5 (bn c);exact h0.trans (bn (j5 c)).symm
  have h1:-(ab c).1+(ab (j5 c)).1∈jA K o (N:jP):=(bk (s:=(jA K o (N:jP)).comap (jA K o (-(M:jP))).subtype)).mp mT
  convert (jA K o (N:jP)).neg_mem h1 using 1;ring
 have s9:∑ c:kg K o (-(M:jP)) (N':jP),f (ab c).1=((ay 𝓀[K]:jE)^(N' - N)) * ∑ d:kg K o (-(M:jP)) (N:jP),f (ab d).1:=by
  rw[<-di (g:=j5) (t:=an)
   (fun _ _ => ae _),aS]
  refine aj rfl fun d _ => ?_
  have:∑ c∈an.filter (fun c=>j5 c=d),f (ab c).1 =
    ∑ _c∈an.filter (fun c=>j5 c=d),f (ab d).1 :=
   aj rfl fun c hc=>(zl c).trans (by rw[(aw.mp hc).2])
  rw[this,ej,DV d,nsmul_eq_mul,gV]
 change ((ay 𝓀[K]:jE)⁻¹)^N' * ∑ c:kg K o (-(M:jP)) (N':jP),f (ab c).1=((ay 𝓀[K]:jE)⁻¹)^N * ∑ d:kg K o (-(M:jP)) (N:jP),f (ab d).1;rw[s9,<-jC];congr 1;have NX:=nB K;have LW:N'=N+(N' - N):=by omega
 calc ((ay 𝓀[K]:jE)⁻¹)^N'*(ay 𝓀[K]:jE)^(N' - N)
     = ((ay 𝓀[K]:jE)⁻¹)^N*(((ay 𝓀[K]:jE)^(N' - N))⁻¹*(ay 𝓀[K]:jE)^(N' - N)):=by
         conv_lhs=>arg 1;rw[LW,se]
         rw[jC,vz,vz]
   _ = ((ay 𝓀[K]:jE)⁻¹)^N:=by rw[lZ (t9 _ NX),jW]
lemma rg (o:Kˣ) (jK:jU K o=1) {M M':kK} (hM:M<=M') (N:kK)
   {f:K->jE} (q2:∀ x:K,x∉jA K o (-(M:jP))->f x=0)
   (m8:∀ x y:K,x-y∈jA K o (N:jP)->f x=f y) :
   kC K o jK M' N f=kC K o jK M N f:=by
 classical
 have ⟨GP,_⟩:=kJ K o jK (show (-(M:jP))<=(N:jP) by omega);have ⟨Qo,_⟩:=kJ K o jK (show (-(M':jP))<=(N:jP) by omega);let _:ll (kg K o (-(M:jP)) (N:jP)):=ar _
 let _:ll (kg K o (-(M':jP)) (N:jP)):=ar _
 have xY:jA K o (-(M:jP))<=jA K o (-(M':jP)):=jG K o jK (by omega);let ι:kg K o (-(M:jP)) (N:jP) →+ kg K o (-(M':jP)) (N:jP):=cp _ _ (d2 xY) (fun _ h=>h)
 have sv:bG ι:=fun Bu Bt h=>by obtain⟨mY,rfl⟩:=aR Bu;obtain⟨nG,rfl⟩:=aR Bt;have h1:-mY.1+nG.1∈jA K o (N:jP):=(bk (s:=(jA K o (N:jP)).comap _)).mp h;exact (bk (s:=(jA K o (N:jP)).comap _)).mpr h1
 change ((ay 𝓀[K]:jE)⁻¹)^N * _ = ((ay 𝓀[K]:jE)⁻¹)^N * _;congr 1;symm
 refine fC (aj rfl fun c _ => ?_) (fC (eZ (f:=fun d=>f (ab d).1) (g:=ι) (fun _ _ _ _ h=>sv h)).symm
    (eM (eD _) fun d _ hd => ?_))
 · refine m8 _ _ ?_
   have mT:(aD ⟨(ab c).1,xY (ab c).2⟩:kg K o (-(M':jP)) (N:jP))=aD (ab (ι c)):=(jI ι (bn c)).trans (bn (ι c)).symm;have o0:-(ab c).1+(ab (ι c)).1∈jA K o (N:jP):=(bk (s:=(jA K o (N:jP)).comap _)).mp mT
   have:=(jA K o (N:jP)).neg_mem o0
   simpa[lr,k0] using this
 · refine q2 _ fun hm=>hd (dr.mpr ⟨aD ⟨_,hm⟩,ae _,?_⟩)
   change aD (ab d)=d;exact bn d
noncomputable def l4 (o:Kˣ) (jK:jU K o=1) (n M N:kK) (f:(jF n->K)->jE):jE :=
 have _:sQ (kg K o (-(M:jP)) (N:jP)):=(kJ K o jK (by omega)).1;let _:ll (kg K o (-(M:jP)) (N:jP)):=ar _
 ((ay 𝓀[K]:jE)⁻¹)^(n*N) * ∑ c:jF n->kg K o (-(M:jP)) (N:jP),f (fun i=>(ab (c i)).1)
lemma rz (o:Kˣ) (jK:jU K o=1) {n:kK} (j:jF n) (M N:kK)
  (f:(jF n->K)->jE) :
  have _:sQ (kg K o (-(M:jP)) (N:jP)):=(kJ K o jK (by omega)).1;let _:ll (kg K o (-(M:jP)) (N:jP)):=ar _
  l4 K o jK n M N f =
    ((ay 𝓀[K]:jE)⁻¹)^((n-1)*N) * ∑ c' : { i:jF n // i≠j}->kg K o (-(M:jP)) (N:jP),kC K o jK M N (fun t=>f (fun i=>if h:i=j then t else (ab (c' ⟨i,h⟩)).1)):=by
 classical
 have ⟨hf,_⟩:=kJ K o jK (show (-(M:jP))<=(N:jP) by omega);let α:=kg K o (-(M:jP)) (N:jP)
 let _:ll α:=ar α
 let e:(({ i:jF n // i≠j} -> α) × α) ≃ (jF n -> α) :=
  { toFun:=fun p i=>if h:i=j then p.2 else p.1 ⟨i,h⟩
    invFun:=fun c=>(fun i=>c i.1,c j)
    left_inv:=fun ⟨c',a⟩=>eI (funext fun ⟨i,hi⟩=>tm hi) (rp rfl)
    right_inv:=fun c=>funext fun i=>by by_cases h:i=j<;>simp[h]}
 have N9:n*N=(n-1)*N+N:=by
  have h1:1<=n:=bp (Nat.lt_of_le_of_lt (fs _) j.2)
  calc n*N=(n-1+1)*N:=by rw[fJ h1]
    _ = (n-1)*N+N:=by ring
 have zq:(∑ c:jF n -> α,f (fun i=>(ab (c i)).1)) = ∑ p:({ i:jF n // i≠j} -> α) × α,f (fun i=>(ab (e p i)).1) :=
  (cO e (fun c:jF n -> α=>f (fun i=>(ab (c i)).1))).symm
 have TN:l4 K o jK n M N f=((ay 𝓀[K]:jE)⁻¹)^(n*N) * ∑ c:jF n -> α,f (fun i=>(ab (c i)).1):=by unfold l4;dsimp only
 rw[TN,zq,Fintype.sum_prod_type,N9,se,jC];congr 1;rw[aS];refine aj rfl fun c' _ => ?_
 have Tz:kC K o jK M N (fun t=>f (fun i=>if h:i=j then t else (ab (c' ⟨i,h⟩)).1)) =
    ((ay 𝓀[K]:jE)⁻¹)^N * ∑ a:α,f (fun i=>if h:i=j then (ab a).1 else (ab (c' ⟨i,h⟩)).1):=by
  unfold kC;dsimp only
 rw[Tz];congr 1;refine aj rfl fun a _ => ?_;congr 1;ext i;by_cases h:i=j<;>simp[e,h]
lemma og (o:Kˣ) (jK:jU K o=1) (n M:kK) {N N':kK} (hN:N<=N')
  {f:(jF n->K)->jE}
  (m8:∀ x y:jF n->K,(∀ i,x i-y i∈jA K o (N:jP))->f x=f y) :
  l4 K o jK n M N' f=l4 K o jK n M N f:=by
 classical
 have ⟨GP,wd⟩:=kJ K o jK (show (-(M:jP))<=(N:jP) by omega);have ⟨Qo,Pe⟩:=kJ K o jK (show (-(M:jP))<=(N':jP) by omega);let _:ll (kg K o (-(M:jP)) (N:jP)):=ar _
 let _:ll (kg K o (-(M:jP)) (N':jP)):=ar _
 let j5:kg K o (-(M:jP)) (N':jP) →+ kg K o (-(M:jP)) (N:jP):=cp _ _ (fD _) (fun _ hx=>jG K o jK (by omega) hx)
 have km:aO j5:=fun q=>by obtain⟨x,rfl⟩:=aR q;exact⟨aD x,rfl⟩
 have ww:ay j5.ker=(ay 𝓀[K])^(N' - N):=by
  have nu:=cK j5.ker
  rw[ef (bX j5 km).toEquiv,wd,Pe,show ((N':jP) - -(M:jP)).toNat=((N:jP) - -(M:jP)).toNat+(N' - N) by omega,
   se] at nu
  exact gy (pow_pos (ss K) _) nu.symm
 let P:(jF n->kg K o (-(M:jP)) (N':jP))->(jF n->kg K o (-(M:jP)) (N:jP)):=fun c i=>j5 (c i)
 have KZ:∀ d,(an.filter fun c=>P c=d).card=(ay 𝓀[K])^(n*(N' - N)):=fun d=>by
  choose j8 Jh using fun i=>km (d i)
  have Qk:bl (jF n->j5.ker)=(ay 𝓀[K])^(n*(N' - N)):=by rw[Fintype.card_fun,hZ,<-bj,ww,<-o3,kq]
  rw[<-Qk];symm;refine ir (fun (k:jF n->j5.ker) _ i=>j8 i+(k i).1) (fun k _ => aw.mpr ⟨ae _,funext fun i=>by
    change j5 (j8 i+(k i).1)=d i;rw[ub,Jh,show j5 (k i).1=0 from (k i).2,j2]⟩)
   (fun QP _ QO _ h=>funext fun i=>ac (QI (ki h i)))
   (fun c hc=>⟨fun i=>⟨-j8 i+c i,by
     change j5 (-j8 i+c i)=0;rw[ub,GF,Jh,show j5 (c i)=d i from ki (aw.mp hc).2 i,lY]⟩,
    ae _,funext fun i=>by simp⟩)
 have s9:∑ c:jF n->kg K o (-(M:jP)) (N':jP),f (fun i=>(ab (c i)).1)=((ay 𝓀[K]:jE)^(n*(N' - N))) * ∑ d:jF n->kg K o (-(M:jP)) (N:jP),f (fun i=>(ab (d i)).1):=by
  rw[<-di (g:=P) (t:=an)
   (fun _ _ => ae _),aS]
  refine aj rfl fun d _ => ?_
  have:∑ c∈an.filter (fun c=>P c=d),f (fun i=>(ab (c i)).1) =
    ∑ _c∈an.filter (fun c=>P c=d),f (fun i=>(ab (d i)).1) :=
   aj rfl fun c hc=>m8 _ _ fun i=>by
    have ye:j5 (c i)=d i:=ki (aw.mp hc).2 i;have mT:(aD (ab (c i)):kg K o (-(M:jP)) (N:jP))=aD (ab (d i)):=by exact (jI j5 (bn (c i))).trans (ye.trans (bn (d i)).symm)
    have h1:-(ab (c i)).1+(ab (d i)).1∈jA K o (N:jP):=(bk (s:=(jA K o (N:jP)).comap _)).mp mT
    convert (jA K o (N:jP)).neg_mem h1 using 1;ring
  rw[this,ej,KZ d,nsmul_eq_mul,gV]
 change ((ay 𝓀[K]:jE)⁻¹)^(n*N') * _ = ((ay 𝓀[K]:jE)⁻¹)^(n*N) * _;rw[s9,<-jC];congr 1;have LW:n*N'=n*N+n*(N' - N):=by rw[<-Nat.mul_add];congr 1;omega
 calc ((ay 𝓀[K]:jE)⁻¹)^(n*N')*(ay 𝓀[K]:jE)^(n*(N' - N))
     = ((ay 𝓀[K]:jE)⁻¹)^(n*N)*(((ay 𝓀[K]:jE)^(n*(N' - N)))⁻¹*(ay 𝓀[K]:jE)^(n*(N' - N))):=by
         have he:n*N'=n*N+n*(N' - N):=LW
         conv_lhs=>arg 1;rw[he,se]
         rw[jC,vz,vz]
   _ = ((ay 𝓀[K]:jE)⁻¹)^(n*N):=by rw[lZ (t9 _ (nB K)),jW]
lemma tQ (o:Kˣ) (jK:jU K o=1) (n:kK) {M M':kK} (hM:M<=M') (N:kK)
   {f:(jF n->K)->jE}
   (q2:∀ x:jF n->K,(∃ i,x i∉jA K o (-(M:jP)))->f x=0)
   (m8:∀ x y:jF n->K,(∀ i,x i-y i∈jA K o (N:jP))->f x=f y) :
   l4 K o jK n M' N f=l4 K o jK n M N f:=by
 classical
 have ⟨GP,_⟩:=kJ K o jK (show (-(M:jP))<=(N:jP) by omega);have ⟨Qo,_⟩:=kJ K o jK (show (-(M':jP))<=(N:jP) by omega);let _:ll (kg K o (-(M:jP)) (N:jP)):=ar _
 let _:ll (kg K o (-(M':jP)) (N:jP)):=ar _
 have xY:jA K o (-(M:jP))<=jA K o (-(M':jP)):=jG K o jK (by omega);let ι:kg K o (-(M:jP)) (N:jP) →+ kg K o (-(M':jP)) (N:jP):=cp _ _ (d2 xY) (fun _ h=>h)
 have sv:bG ι:=fun Bu Bt h=>by obtain⟨mY,rfl⟩:=aR Bu;obtain⟨nG,rfl⟩:=aR Bt;have h1:-mY.1+nG.1∈jA K o (N:jP):=(bk (s:=(jA K o (N:jP)).comap _)).mp h;exact (bk (s:=(jA K o (N:jP)).comap _)).mpr h1
 let I:(jF n->kg K o (-(M:jP)) (N:jP))->(jF n->kg K o (-(M':jP)) (N:jP)):=fun c i=>ι (c i)
 have L4:bG I:=fun m6 xb h=>funext fun i=>sv (ki h i);change ((ay 𝓀[K]:jE)⁻¹)^(n*N) * _ = ((ay 𝓀[K]:jE)⁻¹)^(n*N) * _;congr 1;symm
 refine fC (aj rfl fun c _ => m8 _ _ fun i => ?_) (fC (eZ (f:=fun d=>f (fun i=>(ab (d i)).1)) (g:=I) (fun _ _ _ _ h=>L4 h)).symm
    (eM (eD _) fun d _ hd => ?_))
 · have mT:(aD ⟨(ab (c i)).1,xY (ab (c i)).2⟩:kg K o (-(M':jP)) (N:jP))=aD (ab (ι (c i))):=(jI ι (bn (c i))).trans (bn (ι (c i))).symm
   have o0:-(ab (c i)).1+(ab (ι (c i))).1∈jA K o (N:jP):=(bk (s:=(jA K o (N:jP)).comap _)).mp mT
   have:=(jA K o (N:jP)).neg_mem o0
   simpa[lr,k0] using this
 · refine q2 _ ?_
   by_contra n9;push Not at n9;exact hd (dr.mpr ⟨fun i=>aD ⟨_,n9 i⟩,ae _,funext fun i=>bn (d i)⟩)
lemma tg (o:Kˣ) (jK:jU K o=1)
  {O:K->jE} (kb:∀ a b,O (a+b)=O a*O b)
  (kn:∀ a,jB K a<=1 -> O a=1)
  (lw:∀ a,¬jB K a<=1 -> ∃ y,jB K y<=1/\O (a*y)≠1)
  (M:kK) {N oy:kK} (hNN:N<=oy) {f:K->jE}
  (m8:∀ z6 z5,z6-z5∈jA K o (N:jP)->f z6=f z5)
  {ξ:K} (G7:ξ∈jA K o (-(oy:jP))) (QS:ξ∉jA K o (-(N:jP))) :
  kC K o jK M oy (fun t=>O (ξ*t)*f t)=0:=by
 have Fk:¬jB K (((o ^ (N:jP):Kˣ):K)*ξ)<=1:=by
  rw[<-kH];intro hm
  exact QS ((l2 K o jK (o ^ (N:jP)) (-(N:jP)) ξ).mp
   (by simpa[k4 K,jK] using hm))
 obtain⟨oj,rS,zw⟩:=lw _ Fk;let h:K:=((o ^ (N:jP):Kˣ):K)*oj
 have Uz:h∈jA K o (N:jP):=by
  simpa[h,k4 K,jK] using
   (l2 K o jK (o ^ (N:jP)) 0 oj).mpr ((kH K o oj).mpr rS)
 have wd:∀ a b:K,a∈jA K o (-(M:jP))->b∈jA K o (-(M:jP))->a-b∈jA K o (oy:jP) -> O (ξ*a)*f a=O (ξ*b)*f b:=fun a b _ _ nO=>by
  rw[m8 a b (jG K o jK (by omega) nO)];congr 1;have h0:ξ*(a-b)∈jA K o 0:=by simpa using jQ K o jK G7 nO
  rw[show ξ*a=ξ*(a-b)+ξ*b by ring,kb,
   kn _ ((kH K o _).mp h0),jT]
 let I:=kC K o jK M oy (fun t=>O (ξ*t)*f t)
 have EU:I=O (ξ*h)*I:=by
  calc I=kC K o jK M oy (fun t=>O (ξ*(t+h))*f (t+h)) :=
        (qO K o jK M oy wd (jG K o jK (by omega) Uz)).symm
    _ = kC K o jK M oy (fun t=>O (ξ*h)*(O (ξ*t)*f t)) :=
        l1 K o jK M oy fun t _ => by rw[m8 (t+h) t (by simpa using Uz),lM,kb];ring
    _ = O (ξ*h)*I:=nX ..
 have wT:(O (ξ*h)-1)*I=0:=by linear_combination -EU
 refine (mul_eq_zero.mp wT).resolve_left (sub_ne_zero.mpr ?_);simpa[h,kq,nK] using zw
noncomputable def ke (_:Kˣ) (x:K):kK:=if h:x=0 then 0 else (-jU K (ag x h)).toNat
lemma j0 (o:Kˣ) (jK:jU K o=1) (x:K):x∈jA K o (-(ke K o x:jP)):=by
 by_cases h:x=0
 · simp[h,(jA K o _).zero_mem]
 · dsimp only[ke];rw[tm h]
   exact (kI K).mpr (show jU K (o ^ (-((-jU K (ag x h)).toNat:jP)))<=jU K (ag x h) by rw[k4 K,jK];omega)
def qH (o:Kˣ) (f:K->jE):Prop:=(∃ M:kK,∀ x,x∉jA K o (-(M:jP))->f x=0)/\(∃ N:kK,∀ x y,x-y∈jA K o (N:jP)->f x=f y)
noncomputable def pm (o:Kˣ) (jK:jU K o=1) (f:K->jE) (hf:qH K o f):jE:=kC K o jK hf.1.choose hf.2.choose f
lemma oS (o:Kˣ) (jK:jU K o=1) {f:K->jE} (hf:qH K o f) (M N:kK)
  (q2:∀ x,x∉jA K o (-(M:jP))->f x=0)
  (m8:∀ x y,x-y∈jA K o (N:jP)->f x=f y) :
  pm K o jK f hf=kC K o jK M N f:=by
 dsimp only[pm];let zP:=hf.1.choose;have Gp:=hf.1.choose_spec;let yp:=hf.2.choose;have A2:=hf.2.choose_spec
 calc kC K o jK zP yp f
     = kC K o jK zP (max yp N) f :=
         (pU K o jK zP (lH _ _) fun x y _ _ h=>A2 x y h).symm
   _ = kC K o jK (max zP M) (max yp N) f :=
         (rg K o jK (lH _ _) _ Gp
           fun x y h=>A2 x y (jG K o jK (by exact_mod_cast lH yp N) h)).symm
   _ = kC K o jK M (max yp N) f :=
         rg K o jK (lh _ _) _ q2
           fun x y h=>m8 x y (jG K o jK (by exact_mod_cast lh yp N) h)
   _ = kC K o jK M N f :=
         pU K o jK M (lh _ _) fun x y _ _ h=>m8 x y h
lemma oA (o:Kˣ) (jK:jU K o=1)
   {O:K->jE} (kb:∀ a b,O (a+b)=O a*O b)
   (kn:∀ a,jB K a<=1 -> O a=1)
   (lw:∀ a,¬jB K a<=1 -> ∃ y,jB K y<=1/\O (a*y)≠1)
   (M N:kK) {f:K->jE}
   (q2:∀ t,t∉jA K o (-(M:jP))->f t=0)
   (m8:∀ z6 z5,z6-z5∈jA K o (N:jP)->f z6=f z5) :
   have DL:∀ ξ:K,qH K o (fun t=>O (ξ*t)*f t):=fun ξ=>⟨⟨M,fun t ht=>by dsimp only;rw[q2 t ht,jV]⟩,⟨max N (ke K o ξ),fun a b nO=>by
      dsimp only;rw[m8 a b (jG K o jK (by omega) nO)];congr 1
      have Af:ξ∈jA K o (-(max N (ke K o ξ):jP)):=jG K o jK (by omega)
         (j0 K o jK ξ)
      have h0:ξ*(a-b)∈jA K o 0:=by simpa using jQ K o jK Af nO
      rw[show ξ*a=ξ*(a-b)+ξ*b by ring,kb,
        kn _ ((kH K o _).mp h0),jT]⟩⟩
   let g:K->jE:=fun ξ=>pm K o jK (fun t=>O (ξ*t)*f t) (DL ξ)
   (∀ ξ,ξ∉jA K o (-(N:jP))->g ξ=0) /\
   (∀ sX sW,sX - sW∈jA K o (M:jP)->g sX=g sW) /\
   (∀ x:K,kC K o jK N (max M (ke K o x)) (fun ξ=>O (-x*ξ)*g ξ)=f x):=by
 classical
 intro DL g
 have CS:∀(ξ:K) (lq oy:kK),M<=lq->N<=oy -> ξ∈jA K o (-(oy:jP))->g ξ=kC K o jK lq oy (fun t=>O (ξ*t)*f t):=fun ξ lq oy A3 Go Af=>oS K o jK (DL ξ) lq oy
    (fun t ht=>by rw[q2 t fun hm=>ht (jG K o jK (by omega) hm),jV])
    (fun a b nO=>by
     rw[m8 a b (jG K o jK (by omega) nO)];congr 1;have h0:ξ*(a-b)∈jA K o 0:=by simpa using jQ K o jK Af nO
     rw[show ξ*a=ξ*(a-b)+ξ*b by ring,kb,
       kn _ ((kH K o _).mp h0),jT])
 have H5:∀ ξ,ξ∉jA K o (-(N:jP))->g ξ=0:=fun ξ Af=>by
   let oy:=max N (ke K o ξ)
   have G7:ξ∈jA K o (-(oy:jP)):=jG K o jK (by omega)
     (j0 K o jK ξ)
   rw[CS ξ M oy nf (lH _ _) G7];exact tg K o jK kb kn lw M (lH _ _) m8 G7 Af
 have FI:∀ sX sW,sX - sW∈jA K o (M:jP)->g sX=g sW:=fun sX sW pG=>by
   let oy:=max N (max (ke K o sX) (ke K o sW))
   have h1:sX∈jA K o (-(oy:jP)):=jG K o jK (by omega) (j0 K o jK sX);have h2:sW∈jA K o (-(oy:jP)):=jG K o jK (by omega) (j0 K o jK sW);rw[CS sX M oy nf (lH _ _) h1,CS sW M oy nf (lH _ _) h2];refine l1 K o jK M oy fun t ht => ?_;congr 1;have h0:(sX - sW)*t∈jA K o 0:=by simpa using jQ K o jK pG ht
   rw[show sX*t=(sX - sW)*t+sW*t by ring,kb,
    kn _ ((kH K o _).mp h0),jT]
 refine⟨H5,FI,fun x => ?_⟩;let lq:=max M (ke K o x)
 have zk:x∈jA K o (-(lq:jP)):=jG K o jK (by omega) (j0 K o jK x);have ⟨hfξ,_⟩:=kJ K o jK (show (-(N:jP))<=(lq:jP) by omega);have ⟨hft,_⟩:=kJ K o jK (show (-(lq:jP))<=(N:jP) by omega);let _:ll (kg K o (-(N:jP)) (lq:jP)):=ar _
 let _:ll (kg K o (-(lq:jP)) (N:jP)):=ar _
 have BJ:kC K o jK N lq (fun ξ=>O (-x*ξ)*g ξ)=((ay 𝓀[K]:jE)⁻¹)^lq*((ay 𝓀[K]:jE)⁻¹)^N * ∑ ct:kg K o (-(lq:jP)) (N:jP),f (ab ct).1 * ∑ cξ:kg K o (-(N:jP)) (lq:jP),O (((ab ct).1-x)*(ab cξ).1):=by
   have sC:∀ ξ∈jA K o (-(N:jP)),g ξ=kC K o jK lq N (fun t=>O (ξ*t)*f t):=fun ξ Af=>CS ξ lq N (lH _ _) nf Af;change ((ay 𝓀[K]:jE)⁻¹)^lq * ∑ cξ:kg K o (-(N:jP)) (lq:jP),O (-x*(ab cξ).1)*g (ab cξ).1 = _;have NB:∑ cξ:kg K o (-(N:jP)) (lq:jP),O (-x*(ab cξ).1)*g (ab cξ).1=((ay 𝓀[K]:jE)⁻¹)^N * ∑ cξ:kg K o (-(N:jP)) (lq:jP),∑ ct:kg K o (-(lq:jP)) (N:jP),f (ab ct).1*O (((ab ct).1-x)*(ab cξ).1):=by
    rw[aS];refine aj rfl fun cξ _ => ?_;rw[sC _ (ab cξ).2];change O (-x*(ab cξ).1)*(((ay 𝓀[K]:jE)⁻¹)^N * ∑ ct:kg K o (-(lq:jP)) (N:jP),O ((ab cξ).1*(ab ct).1)*f (ab ct).1) = _;rw[<-jC,kq (O _),jC,aS];congr 1;refine aj rfl fun ct _ => ?_
    rw[show ((ab ct).1-x)*(ab cξ).1 =
     -x*(ab cξ).1+(ab cξ).1*(ab ct).1 by ring,kb]
    ring
   rw[NB,<-jC,c9];congr 1;refine aj rfl fun ct _ => (aS ..).symm
 rw[BJ];let cx:kg K o (-(lq:jP)) (N:jP):=aD ⟨x,zk⟩
 rw[ap cx]
 · have pG:(ab cx).1-x∈jA K o (N:jP):=by
    have mT:(aD (ab cx):kg K o (-(lq:jP)) (N:jP))=aD ⟨x,zk⟩:=bn cx;have h1:-(ab cx).1+x∈jA K o (N:jP):=(bk (s:=(jA K o (N:jP)).comap _)).mp mT
    convert (jA K o (N:jP)).neg_mem h1 using 1;ring
   have Ib:(ab cx).1-x∈jA K o (-(lq:jP)):=(jA K o (-(lq:jP))).sub_mem (ab cx).2 zk
   have vj:=qk K o jK kb kn lw
    (r:=-(N:jP)) (s:=(lq:jP)) (by omega) Ib
   have hdn:(ab cx).1-x∈jA K o (-(-(N:jP))):=by rwa[mF]
   rw[kE hdn] at vj;have Rq:((lq:jP) - -(N:jP)).toNat=lq+N:=by omega
   rw[vj,Rq,m8 _ x pG];have NX:=nB K;rw[<-se,vz,<-jC,kq _ (f x),jC,lZ (t9 _ NX),jW]
 · intro ct _ oN
   have Ib:(ab ct).1-x∈jA K o (-(lq:jP)):=(jA K o (-(lq:jP))).sub_mem (ab ct).2 zk
   have t0:(ab ct).1-x∉jA K o (N:jP):=fun hd=>oN (by
    rw[<-bn ct];refine bk.mpr ?_;change -(ab ct).1+x∈jA K o (N:jP)
    convert (jA K o (N:jP)).neg_mem hd using 1;ring)
   have vj:=qk K o jK kb kn lw
    (r:=-(N:jP)) (s:=(lq:jP)) (by omega) Ib
   rw[mF,jS t0] at vj;rw[vj,jV]
 · intro h;exact lV (ae cx) h
noncomputable def pc:jE:=((Real.sqrt (ay 𝓀[K] : ℝ) : ℝ):jE)
lemma oL:pc K≠0:=by simp only[pc,MG,Complex.ofReal_eq_zero];exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ss K))).ne'
lemma Br:(pc K)^2=(ay 𝓀[K]:jE):=by simp only[pc];norm_cast;exact Real.sq_sqrt (Nat.cast_nonneg _)
noncomputable def mH (o:Kˣ) (O:K->jE) (u : 𝓀[K]):jE:=O (((o⁻¹:Kˣ):K)*((bh (R := 𝒪[K]) u).choose:K))
lemma oM (o:Kˣ) (jK:jU K o=1) {O:K->jE}
  (kb:∀ a b,O (a+b)=O a*O b)
  (kn:∀ a,jB K a<=1 -> O a=1)
  (a : 𝒪[K]) :
  mH K o O (ai 𝒪[K] a)=O (((o⁻¹:Kˣ):K)*(a:K)):=by
 dsimp only[mH];set b:=(bh (ai 𝒪[K] a)).choose;have hb:ai 𝒪[K] b=ai 𝒪[K] a:=(bh (ai 𝒪[K] a)).choose_spec;have o0:b-a∈c8 𝒪[K]:=by rw[<-aX,sh,hb,lX]
 have oz:jB K ((b:K)-(a:K)) < 1:=(lA K _).mp o0;have sN:jB K (((o⁻¹:Kˣ):K)*((b:K)-(a:K)))<=1:=by
  by_cases h0:(b:K)-(a:K)=0
  · simp[h0]
  · let ud:=ag ((b:K)-(a:K)) h0
    have Nc:0 < jU K ud:=(kZ K ud).mp oz
    exact (jN K (o⁻¹*ud)).mpr
     (by rw[kT K,oC K,jK];omega)
 rw[show ((o⁻¹:Kˣ):K)*(b:K) =
    ((o⁻¹:Kˣ):K)*((b:K)-(a:K))+((o⁻¹:Kˣ):K)*(a:K) by ring,
  kb,kn _ sN,jT]
noncomputable def nd (o:Kˣ) (O:K->jE):jE :=
 have _:ll 𝓀[K]:=ar 𝓀[K]
 (pc K)⁻¹ * ∑ u : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*u^2)
lemma rH (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1)
  {O:K->jE} (oX:O 0=1) (kb:∀ a b,O (a+b)=O a*O b)
  (mO:∀ a,star (O a)=O (-a))
  (kn:∀ a,jB K a<=1 -> O a=1)
  (n8:O ((o⁻¹:Kˣ):K)≠1) :
  have _:ll 𝓀[K]:=ar 𝓀[K]
  (∀ c : 𝓀[K]ˣ,(pc K)⁻¹ * ∑ u : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*(c : 𝓀[K])*u^2) =
    (if kd K c then (-1:jE) else 1)*nd K o O) /\
  nd K o O≠0 /\
  (nd K o O)^2=(if kd K (-1) then (-1:jE) else 1):=by
 classical
 let _:ll 𝓀[K]:=ar 𝓀[K]
 have T4:(2 : 𝓀[K])≠0:=oW K kf;have DF:mH K o O 0=1:=by rw[<-m0 (ai 𝒪[K]),oM K o jK kb kn];simpa using oX
 have BO:∀ u v,mH K o O (u+v)=mH K o O u*mH K o O v:=fun u v=>by obtain⟨a,rfl⟩:=bh u;obtain⟨b,rfl⟩:=bh v;rw[<-ub,oM K o jK kb kn,oM K o jK kb kn,oM K o jK kb kn];change O (_ * ((a:K)+(b:K))) = _;rw[lM,kb]
 have CO:∀ u,star (mH K o O u)=mH K o O (-u):=fun u=>by obtain⟨a,rfl⟩:=bh u;rw[<-GF,oM K o jK kb kn,oM K o jK kb kn,mO];congr 1;change -(_ * (a:K)) = _ * -(a:K);ring
 have Bk:mH K o O 1≠1:=by rw[<-kD (ai 𝒪[K]),oM K o jK kb kn];simpa using n8
 have Fh:∀ w : 𝓀[K],∑ v : 𝓀[K],mH K o O (w*v)=if w=0 then (ay 𝓀[K]:jE) else 0:=fun w=>by
  by_cases hw:w=0
  · subst hw;simp[DF,bj]
  · rw[jS hw]
    let S:=∑ v : 𝓀[K],mH K o O (w*v)
    have EU:S=mH K o O 1*S:=by dsimp only[S];rw[aS,<-cO (fm w⁻¹)];refine aj rfl fun v _ => ?_;dsimp only[fE];rw[lM,n1 hw,BO,kq]
    exact (mul_eq_zero.mp (show (mH K o O 1-1)*S=0 by linear_combination -EU)).resolve_left
      (sub_ne_zero.mpr Bk)
 have EW:∀ c : 𝓀[K]ˣ,(pc K)⁻¹ * ∑ u : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*(c : 𝓀[K])*u^2)=(if kd K c then (-1:jE) else 1)*nd K o O:=fun c=>by
  have wB:nd K o O=(pc K)⁻¹ * ∑ u : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*u^2):=by rfl
  rw[wB];by_cases KQ:kd K c=false
  · rw[KQ,jS eK,jT];congr 1
    have uW:lJ c:=by have:=mt (mG K c).mpr;push Not at this;exact (mG K c).mp KQ
    obtain⟨d,rfl⟩:=uW
    have Tk:Function.Bijective (fun u : 𝓀[K]=>(d⁻¹ : 𝓀[K]ˣ)*u):=⟨fun a b h=>by simpa using jI ((d : 𝓀[K]) * ·) h,
       fun b=>⟨(d : 𝓀[K])*b,by simp⟩⟩
    rw[<-iD Tk];refine aj rfl fun u _ => ?_;congr 1;simp only[aN,al];have Qr:=d.ne_zero;field_simp
  · have oz:kd K c=true:=eA KQ
    rw[oz,kE rfl,zU,<-ua];congr 1;apply Cn;let fn : 𝓀[K]->jE:=fun s=>mH K o O ((2 : 𝓀[K])⁻¹*s)
    have SZ:∀ s : 𝓀[K],(an.filter fun u : 𝓀[K]=>u^2=s).card+(an.filter fun u : 𝓀[K]=>(c : 𝓀[K])*u^2=s).card=2:=fun s=>by
      have AU:∀ t : 𝓀[K],t≠0->lJ t->(an.filter fun u : 𝓀[K]=>u^2=t).card=2:=fun t ht ⟨r,hr⟩=>by
        have Ky:r≠0:=fun h=>ht (by rw[hr,h,jV]);have Kk:(an.filter fun u : 𝓀[K]=>u^2=t)={r,-r}:=by ext u;simp only[aw,ae,yH,db,fk,hr,<-sq,sq_eq_sq_iff_eq_or_eq_neg]
        have oN:r ≠ -r:=fun h=>T4 (by
          have:(2 : 𝓀[K])*r=0:=by linear_combination h
          exact (mul_eq_zero.mp this).resolve_right Ky)
        rw[Kk,e7 oN]
      by_cases Eg:s=0
      · subst Eg
        have e1:(an.filter fun u : 𝓀[K]=>u^2=0)={0}:=by ext u;simp
        have e2:(an.filter fun u : 𝓀[K]=>(c : 𝓀[K])*u^2=0)={0}:=by ext u;simp[c.ne_zero]
        rw[e1,e2];simp
      · let us:=ag s Eg
        by_cases NF:kd K us=false
        · have NG:lJ s:=by
           obtain⟨d,hd⟩:=(mG K us).mp NF;exact⟨(d : 𝓀[K]),by simpa[us] using jI cG hd⟩
          have GR:(an.filter fun u : 𝓀[K]=>(c : 𝓀[K])*u^2=s) = ∅ := by
           rw[gf];intro u _ w6;have yV:u≠0:=fun h=>Eg (by rw[<-w6,h];ring)
           have hus:us=c*(ag u yV)^2:=by ext;simpa[us] using w6.symm
           have:=mQ K kf c ((ag u yV)^2)
           rw[<-hus,NF,oz,(mG K _).mpr ⟨_,sq _⟩] at this;exact eK this
          rw[AU s Eg NG,GR,eN]
        · have Kg:kd K us=true:=eA NF
          have Ek:(an.filter fun u : 𝓀[K]=>u^2=s) = ∅ := by
           rw[gf];intro u _ hu;have yV:u≠0:=fun h=>Eg (by rw[<-hu,h];ring)
           have:kd K us=false:=(mG K us).mpr
            ⟨ag u yV,by ext;simpa[us,sq] using hu.symm⟩
           exact eK (this.symm.trans Kg)
          have Ld:lJ ((c⁻¹ : 𝓀[K]ˣ)*s):=by
           have hfl:kd K (c⁻¹*us)=false:=by
            have ye:kd K c⁻¹=true:=by
             have:=mQ K kf c c⁻¹
             rw[j1,(mG K 1).mpr ⟨1,by simp⟩,oz] at this
             revert this;cases kd K c⁻¹ <;> simp
            rw[mQ K kf,ye,Kg];rfl
           obtain⟨d,hd⟩:=(mG K _).mp hfl;exact⟨(d : 𝓀[K]),by simpa[us] using jI cG hd⟩
          have GR:(an.filter fun u : 𝓀[K]=>(c : 𝓀[K])*u^2=s)=(an.filter fun u : 𝓀[K]=>u^2=((c⁻¹ : 𝓀[K]ˣ) : 𝓀[K])*s):=by
           ext u;simp only[aw,ae,yH,al]
           exact⟨fun h=>by rw[<-h,GG c.ne_zero],
              fun h=>by rw[h,vy c.ne_zero]⟩
          rw[Ek,eN,kv,GR,AU _ (l7 (Units.ne_zero c⁻¹) Eg) Ld]
    have h1:∑ u : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*((c : 𝓀[K])*u^2)) = ∑ s : 𝓀[K],((an.filter fun u : 𝓀[K]=>(c : 𝓀[K])*u^2=s).card:jE)*fn s:=by
      rw[<-di (g:=fun u : 𝓀[K]=>(c : 𝓀[K])*u^2)
        (t:=an) (fun _ _ => ae _)]
      refine aj rfl fun s _ => ?_
      have:∑ u∈an.filter (fun u : 𝓀[K]=>(c : 𝓀[K])*u^2=s),fn ((c : 𝓀[K])*u^2) =
          ∑ _u∈an.filter (fun u : 𝓀[K]=>(c : 𝓀[K])*u^2=s),fn s :=
        aj rfl fun u hu=>by rw[(aw.mp hu).2]
      simpa[fn] using this
    have h2:∑ u : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*u^2) = ∑ s : 𝓀[K],((an.filter fun u : 𝓀[K]=>u^2=s).card:jE)*fn s:=by
      rw[<-di (g:=fun u : 𝓀[K]=>u^2)
        (t:=an) (fun _ _ => ae _)]
      refine aj rfl fun s _ => ?_
      have:∑ u∈an.filter (fun u : 𝓀[K]=>u^2=s),fn (u^2) =
          ∑ _u∈an.filter (fun u : 𝓀[K]=>u^2=s),fn s :=
        aj rfl fun u hu=>by rw[(aw.mp hu).2]
      simpa[fn] using this
    simp only[jC ((2 : 𝓀[K])⁻¹) (c : 𝓀[K])];rw[h1,h2,<-bc];have h3:∑ s : 𝓀[K],(((an.filter fun u : 𝓀[K]=>(c : 𝓀[K])*u^2=s).card:jE)*fn s+((an.filter fun u : 𝓀[K]=>u^2=s).card:jE)*fn s)=2 * ∑ s : 𝓀[K],fn s:=by rw[aS];refine aj rfl fun s _ => ?_;rw[<-ly,k0,<-Nat.cast_add,SZ s];norm_num
    rw[h3];dsimp only[fn];rw[Fh (2 : 𝓀[K])⁻¹,jS (me T4),jV]
 have Hr:star (nd K o O)=(if kd K (-1) then (-1:jE) else 1)*nd K o O:=by
  have wB:nd K o O=(pc K)⁻¹ * ∑ u : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*u^2):=by rfl
  have wo:star ((pc K)⁻¹)=(pc K)⁻¹:=by simp[pc]
  rw[wB,star_mul,wo,star_sum,kq _ (pc K)⁻¹]
  simp only[CO,show ∀ u : 𝓀[K],-((2 : 𝓀[K])⁻¹*u^2) =
    (2 : 𝓀[K])⁻¹*((-1 : 𝓀[K]ˣ) : 𝓀[K])*u^2 from fun u=>by simp[sf,ua]]
  rw[EW (-1),wB]
 have ws:nd K o O*star (nd K o O)=1:=by
  have wB:nd K o O=(pc K)⁻¹ * ∑ u : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*u^2):=by rfl
  have wo:star ((pc K)⁻¹)=(pc K)⁻¹:=by simp[pc]
  have DD:(∑ u : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*u^2))*(∑ v : 𝓀[K],mH K o O (-((2 : 𝓀[K])⁻¹*v^2)))=(ay 𝓀[K]:jE):=by
    rw[dq];simp only[aS,<-BO];rw[c9];have EU:∀ v : 𝓀[K],∑ u : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*u^2 + -((2 : 𝓀[K])⁻¹*v^2)) = ∑ w : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*w^2)*mH K o O (w*v):=fun v=>by rw[<-cO (fm v)];refine aj rfl fun w _ => ?_;dsimp only[fE];rw[<-BO];congr 1;field_simp[T4];ring
    simp only[EU];rw[c9];simp only[<-aS,Fh];rw[ap 0]
    · simp[DF]
    · intro w _ hw;simp[hw]
    · intro h;exact lV (ae 0) h
  rw[wB,star_mul,wo,star_sum,kq _ (pc K)⁻¹];simp only[CO]
  calc (pc K)⁻¹*(∑ u : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*u^2)) *
        ((pc K)⁻¹ * ∑ v : 𝓀[K],mH K o O (-((2 : 𝓀[K])⁻¹*v^2)))
      = ((pc K)^2)⁻¹*((∑ u,mH K o O ((2 : 𝓀[K])⁻¹*u^2)) * ∑ v,mH K o O (-((2 : 𝓀[K])⁻¹*v^2))):=by rw[sq,mul_inv];ring
    _ = 1:=by rw[Br,DD,lZ (nB K)]
 have NH:(nd K o O)^2=(if kd K (-1) then (-1:jE) else 1):=by
  rw[Hr] at ws;by_cases hr:kd K (-1)=true
  · rw[kE hr] at ws ⊢;linear_combination -ws
  · rw[jS hr] at ws ⊢;linear_combination ws
 exact⟨EW,left_ne_zero_of_mul_eq_one ws,NH⟩
noncomputable def lg (o:Kˣ) (jK:jU K o=1) (O:K->jE) (α:Kˣ):jE:=if Odd (jU K α) then (if kd K (jJ K (show jU K (α*o ^ (-jU K α))=0 by
  rw[kT K,k4 K,jK];omega)) then (-1:jE) else 1)*nd K o O
 else 1
lemma zJ (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1)
   {O:K->jE} (oX:O 0=1) (kb:∀ a b,O (a+b)=O a*O b)
   (mO:∀ a,star (O a)=O (-a))
   (kn:∀ a,jB K a<=1 -> O a=1)
   (n8:O ((o⁻¹:Kˣ):K)≠1) (a b:Kˣ) :
   lg K o jK O a*lg K o jK O b =
     (if mz K o jK a b then (-1:jE) else 1)*lg K o jK O (a*b):=by
 obtain⟨_,_,JM⟩:=rH K kf o jK oX kb mO kn n8;let z8:Bool->jE:=fun e=>if e then -1 else 1
 have xO:∀ v6 v5,z8 (bne v6 v5)=z8 v6*z8 v5:=fun v6 v5=>by cases v6 <;> cases v5 <;> simp[z8]
 have CH:∀ e,z8 e*z8 e=1:=fun e=>by cases e<;>simp[z8]
 let ra:=jU K a;let rb:=jU K b
 have Bi:jU K (a*o ^ (-ra))=0:=by rw[kT K,k4 K,jK];omega
 have CF:jU K (b*o ^ (-rb))=0:=by rw[kT K,k4 K,jK];omega
 have J5:jU K (a*b*o ^ (-jU K (a*b)))=0:=by rw[kT K,k4 K,jK];omega
 have HF:kd K (jJ K J5)=bne (kd K (jJ K Bi)) (kd K (jJ K CF)):=by
   have mT:a*b*o ^ (-jU K (a*b))=(a*o ^ (-ra))*(b*o ^ (-rb)):=by
     have hv:-jU K (a*b) = -ra + -rb:=by change -jU K (a*b) = -jU K a + -jU K b;rw[kT K];omega
     rw[hv,nl,jC a b,<-jC b,kq b (o ^ (-ra)),jC,<-jC a]
   have hr:jJ K J5=jJ K Bi*jJ K CF:=by rw[<-yB K Bi CF];congr 1
   rw[hr,mQ K kf]
 have Pu:a=(a*o ^ (-ra))*o ^ ra:=by simp[jC]
 have Pp:b=(b*o ^ (-rb))*o ^ rb:=by simp[jC]
 have tC:∀(x:Kˣ) (k:jP),mz K o jK x (o ^ k)=if Odd k then mz K o jK x o else false:=fun x k=>by
   rcases dg k with ⟨m,hm⟩ | ⟨m,hm⟩
   · have hk:¬Odd k:=aK.mpr ⟨m,hm⟩
     rw[jS hk,hm,show m+m=m*2 by omega,Ck,zpow_two,<-sq];exact nR K kf o jK x (o ^ m)
   · have hk:Odd k:=⟨m,hm⟩
     rw[kE hk,hm,show 2*m=m*2 by omega,nl,zpow_one,Ck,zpow_two,<-sq,
      mr K kf,nR K kf,cQ]
 have BT:mz K o jK a b=bne (if Odd rb then kd K (jJ K Bi) else false)
      (bne (if Odd ra then kd K (jJ K CF) else false)
       (if Odd ra/\Odd rb then kd K (-1) else false)):=by
   conv_lhs=>rw[Pu,Pp]
   rw[nS K kf,mr K kf o jK (a*o ^ (-ra)),mr K kf o jK (o ^ ra),rW K o jK Bi CF,cQ,tC (a*o ^ (-ra)) rb,pA K o jK Bi,qc K o jK (o ^ ra) (b*o ^ (-rb)),tC (b*o ^ (-rb)) ra,pA K o jK CF,tC (o ^ ra) rb,qc K o jK (o ^ ra) o,tC o ra,xZ K o jK];by_cases oa:Odd ra<;>by_cases ob:Odd rb<;>simp[oa,ob]
 simp only[lg]
 change (if Odd ra then z8 (kd K (jJ K Bi))*nd K o O else 1)*(if Odd rb then z8 (kd K (jJ K CF))*nd K o O else 1) =
   z8 (mz K o jK a b)*(if Odd (jU K (a*b)) then z8 (kd K (jJ K J5))*nd K o O else 1)
 have HM:∀(P Q:Prop) [Decidable P][Decidable Q] (x y:jE),(P↔Q)->(if P then x else y)=(if Q then x else y) :=
   fun P Q _ _ x y h=>by by_cases hQ:Q<;>[rw[kE (h.mpr hQ),kE hQ];rw[jS (mt h.mp hQ),jS hQ]]
 rw[HM (Odd (jU K (a*b))) (Odd (ra+rb)) _ _ (by rw[kT K]),HF,BT,xO,xO,xO];rcases dg ra with ea | oa<;>rcases dg rb with eb | ob
 · simp[aK.mpr ea,aK.mpr eb,aK.mpr (ea.add eb),z8]
 · simp only[aK.mpr ea,ob,ea.add_odd ob,↓reduceIte,false_and,jT]
   simp only[z8,bg,↓reduceIte,jW]
   have:=CH (kd K (jJ K Bi));dsimp only[z8] at this
   calc (if kd K (jJ K CF) then (-1:jE) else 1)*nd K o O
       = ((if kd K (jJ K Bi) then -1 else 1)*(if kd K (jJ K Bi) then -1 else 1))*(if kd K (jJ K CF) then -1 else 1)*nd K o O:=by rw[this,jT]
     _ = _ := by ring
 · simp only[oa,aK.mpr eb,oa.add_even eb,↓reduceIte,Eo,jW]
   simp only[z8,bg,↓reduceIte,jT,jW]
   have:=CH (kd K (jJ K CF));dsimp only[z8] at this
   calc (if kd K (jJ K Bi) then (-1:jE) else 1)*nd K o O
       = (if kd K (jJ K Bi) then -1 else 1)*((if kd K (jJ K CF) then -1 else 1)*(if kd K (jJ K CF) then -1 else 1))*nd K o O:=by rw[this,jW]
     _ = _ := by ring
 · simp only[oa,ob,aK.mpr (oa.add_odd ob),↓reduceIte,wP,jW]
   have:z8 (kd K (-1))=(nd K o O)^2:=JM.symm
   rw[this];ring
lemma wI (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1)
  {O:K->jE} (oX:O 0=1) (kb:∀ a b,O (a+b)=O a*O b)
  (mO:∀ a,star (O a)=O (-a))
  (kn:∀ a,jB K a<=1 -> O a=1)
  (n8:O ((o⁻¹:Kˣ):K)≠1) (α:Kˣ) :
  lg K o jK O α≠0:=by
 obtain⟨_,zi,_⟩:=rH K kf o jK oX kb mO kn n8;simp only[lg];split_ifs<;>simp[zi]
lemma su (o:Kˣ) (jK:jU K o=1) (k:jP) (M N M' N':kK) (hM:-(M':jP) = -(M:jP)-k) (hN:(N':jP)=(N:jP)-k) (f:K->jE) (m8:∀ a b:K,a∈jA K o (-(M':jP))->b∈jA K o (-(M':jP))->a-b∈jA K o (N':jP)->f a=f b):kC K o jK M N (fun z=>f (((o ^ (-k):Kˣ):K)*z))=((ay 𝓀[K]:jE)^(-k))*kC K o jK M' N' f:=by
 classical
 have ⟨GP,_⟩:=kJ K o jK (show (-(M:jP))<=(N:jP) by omega);have ⟨Qo,_⟩:=kJ K o jK (show (-(M':jP))<=(N':jP) by omega);let _:ll (kg K o (-(M:jP)) (N:jP)):=ar _
 let _:ll (kg K o (-(M':jP)) (N':jP)):=ar _
 have KY:∀ r r':jP,r'=r-k -> ∀ x∈jA K o r,((o ^ (-k):Kˣ):K)*x∈jA K o r':=fun r r' hr x hx=>by
  subst hr;have:=(l2 K o jK (o ^ (-k)) r x).mpr hx
  simpa[k4 K,jK,lr] using this
 have Ph:∀ r r':jP,r'=r-k -> ∀ y∈jA K o r',((o ^ k:Kˣ):K)*y∈jA K o r:=fun r r' hr y hy=>by
  subst hr;have:=(l2 K o jK (o ^ k) (r-k) y).mpr hy
  simpa[k4 K,jK] using this
 let IL:jA K o (-(M:jP)) →+ jA K o (-(M':jP)) :=
  { toFun:=fun x=>⟨_,KY _ _ hM x.1 x.2⟩
    map_zero':=ac (by simp)
    map_add':=fun a b=>ac (by simp[lM])}
 let t6:jA K o (-(M':jP)) →+ jA K o (-(M:jP)) :=
  { toFun:=fun y=>⟨_,Ph _ _ hM y.1 y.2⟩
    map_zero':=ac (by simp)
    map_add':=fun a b=>ac (by simp[lM])}
 let e:kg K o (-(M:jP)) (N:jP) ≃ kg K o (-(M':jP)) (N':jP) :=
  { toFun:=cp ((jA K o (N:jP)).comap (jA K o (-(M:jP))).subtype)
     ((jA K o (N':jP)).comap (jA K o (-(M':jP))).subtype) IL (fun x hx=>KY _ _ hN x.1 hx)
    invFun:=cp ((jA K o (N':jP)).comap (jA K o (-(M':jP))).subtype)
     ((jA K o (N:jP)).comap (jA K o (-(M:jP))).subtype) t6 (fun y hy=>Ph _ _ hN y.1 hy)
    left_inv:=fun q=>by
     obtain⟨x,rfl⟩:=aR q;apply jI aD;apply ac;have h1:((o ^ k:Kˣ):K)*((o ^ (-k):Kˣ):K)=1:=by rw[<-aN,<-nl,lO,zR,bF]
     change ((o ^ k:Kˣ):K)*(((o ^ (-k):Kˣ):K)*x.1)=x.1;rw[<-jC,h1,jT]
    right_inv:=fun q=>by
     obtain⟨y,rfl⟩:=aR q;apply jI aD;apply ac;have h1:((o ^ (-k):Kˣ):K)*((o ^ k:Kˣ):K)=1:=by rw[<-aN,<-nl,lY,zR,bF]
     change ((o ^ (-k):Kˣ):K)*(((o ^ k:Kˣ):K)*y.1)=y.1;rw[<-jC,h1,jT]}
 have s9:∑ c:kg K o (-(M:jP)) (N:jP),f (((o ^ (-k):Kˣ):K)*(ab c).1) = ∑ d:kg K o (-(M':jP)) (N':jP),f (ab d).1:=by
  rw[<-cO e];refine aj rfl fun c _ => ?_;refine m8 _ _ (KY _ _ hM _ (ab c).2) (ab (e c)).2 ?_;have mT:(aD (IL (ab c)):kg K o (-(M':jP)) (N':jP))=aD (ab (e c)):=(jI e (bn c)).trans (bn (e c)).symm;have h1:-(IL (ab c)).1+(ab (e c)).1∈jA K o (N':jP):=(bk (s:=(jA K o (N':jP)).comap _)).mp mT
  convert (jA K o (N':jP)).neg_mem h1 using 1;dsimp[IL];ring
 change ((ay 𝓀[K]:jE)⁻¹)^N * _ = ((ay 𝓀[K]:jE)^(-k))*(((ay 𝓀[K]:jE)⁻¹)^N' * _);rw[s9,<-jC];congr 1;have NX:=nB K;have hz:∀ m:kK,((ay 𝓀[K]:jE)⁻¹)^m=(ay 𝓀[K]:jE)^(-(m:jP)):=fun m=>by rw[zpow_neg,GD,vz]
 rw[hz N,hz N',<-wM NX];congr 1;omega
lemma sZ (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1)
  {O:K->jE} (oX:O 0=1) (kb:∀ a b,O (a+b)=O a*O b)
  (mO:∀ a,star (O a)=O (-a))
  (kn:∀ a,jB K a<=1 -> O a=1)
  (n8:O ((o⁻¹:Kˣ):K)≠1)
  (lw:∀ a,¬jB K a<=1 -> ∃ y,jB K y<=1/\O (a*y)≠1)
  (α:Kˣ) (β:K) (M N:kK)
  (UU:1 + |jU K α| <= (M:jP))
  (Da : -((α:K)⁻¹ * β)∈jA K o (-(M:jP)))
  (Jt:(M:jP)-jU K α+1<=(N:jP)) :
  kC K o jK M N (fun z=>O ((2:K)⁻¹*(α:K)*z^2+β*z)) =
   O (-(2:K)⁻¹*(α:K)⁻¹ * β ^ 2)*((pc K)^(jU K α))*lg K o jK O α:=by
 have h2:(2:K)≠0:=ru K kf;have Hk:jU K (ag (2:K) h2)=0:=by
  have Fx:jB K (2:K)<=1:=(by simpa[one_add_one_eq_two] using (map_add_le_max (jB K) 1 1).trans (by simp))
  have t0:¬jB K (2:K) < 1:=fun oz=>oW K kf ((aX _).mpr
    ((lA K ⟨2,Fx⟩).mpr oz))
  exact (kM K _).mp (zV Fx (not_lt.mp t0))
 have mI:(2:K)⁻¹∈jA K o 0:=(kH K o _).mpr
  ((jN K (ag 2 h2)⁻¹).mpr (by rw[oC K,Hk];omega))
 have Ey:β∈jA K o (-(M:jP)+jU K α):=by
  have:=(l2 K o jK α (-(M:jP)) ((α:K)⁻¹ * β)).mpr
   (by simpa using (jA K o (-(M:jP))).neg_mem Da)
  simpa[vy α.ne_zero] using this
 have Ez:(α:K)∈jA K o (jU K α):=by exact (kI K).mpr (show jU K (o ^ jU K α)<=jU K α by rw[k4 K,jK,jW])
 have qd:∀(γ:K) (rγ:jP),γ∈jA K o rγ -> ∀(P Q:kK),(P:jP)-rγ<=(Q:jP) -> ∀ a b:K,a∈jA K o (-(P:jP))->b∈jA K o (-(P:jP))->a-b∈jA K o (Q:jP) -> O ((2:K)⁻¹ * γ*a^2)=O ((2:K)⁻¹ * γ*b^2):=fun γ rγ Ml P Q hPQ a b ha hb nO=>by
   have pG:(2:K)⁻¹ * γ*a^2-(2:K)⁻¹ * γ*b^2=(2:K)⁻¹*(γ*((a+b)*(a-b))):=by ring
   have h0:(2:K)⁻¹*(γ*((a+b)*(a-b)))∈jA K o 0:=jG K o jK (by omega) (jQ K o jK mI
      (jQ K o jK Ml (jQ K o jK
        ((jA K o (-(P:jP))).add_mem ha hb) nO)))
   rw[show (2:K)⁻¹ * γ*a^2 =
      ((2:K)⁻¹ * γ*a^2-(2:K)⁻¹ * γ*b^2)+(2:K)⁻¹ * γ*b^2 by ring,
    kb,pG,kn _ ((kH K o _).mp h0),jT]
 have AR:∀ a b:K,a∈jA K o (-(M:jP))->b∈jA K o (-(M:jP))->a-b∈jA K o (N:jP) -> O ((2:K)⁻¹*(α:K)*a^2+β*a)=O ((2:K)⁻¹*(α:K)*b^2+β*b):=fun a b ha hb nO=>by
   rw[kb,kb,qd (α:K) (jU K α) Ez M N (by omega) a b ha hb nO];congr 1;have h0:β*(a-b)∈jA K o 0:=jG K o jK (by omega) (jQ K o jK Ey nO)
   rw[show β*a=β*(a-b)+β*b by ring,kb,
    kn _ ((kH K o _).mp h0),jT]
 have BE:kC K o jK M N (fun z=>O ((2:K)⁻¹*(α:K)*z^2+β*z))=O (-(2:K)⁻¹*(α:K)⁻¹ * β ^ 2)*kC K o jK M N (fun z=>O ((2:K)⁻¹*(α:K)*z^2)):=by rw[<-qO K o jK M N AR Da,<-nX];refine l1 K o jK M N fun z _ => ?_;rw[<-kb];congr 1;have Ag:=α.ne_zero;field_simp[h2,Ag];ring
 rw[BE,jC (O _)];congr 1;let rα:=jU K α
 let u:Kˣ:=α*o ^ (-rα)
 have yV:jU K u=0:=by rw[kT K,k4 K,jK];omega
 have IR:α=u*o ^ rα:=by simp[u,jC]
 have xk:(u:K)∈jA K o 0:=(kH K o _).mpr ((jN K u).mpr (by omega))
 have IY:∀(s:kK),s<=1 -> ∀(P Q:kK),1<=P->P+s<=Q ->
   let γ:Kˣ:=u*o ^ (-(s:jP))
   kC K o jK P Q (fun w=>O ((2:K)⁻¹*(γ:K)*w^2)) =
    kC K o jK 0 Q (fun w=>O ((2:K)⁻¹*(γ:K)*w^2)):=by
  classical
  intro s hs P Q hP hPQ γ;have Na:jU K γ = -(s:jP):=by rw[kT K,yV,k4 K,jK];omega
  have rR:(γ:K)∈jA K o (-(s:jP)):=by exact (kI K).mpr (show jU K (o ^ (-(s:jP)))<=jU K γ by rw[Na,k4 K,jK,jW])
  have Kj:∀ m:kK,m+1<=P->kC K o jK (m+1) Q (fun w=>O ((2:K)⁻¹*(γ:K)*w^2))=kC K o jK m Q (fun w=>O ((2:K)⁻¹*(γ:K)*w^2)):=fun m hm=>by
   let f:K->jE:=fun w=>O ((2:K)⁻¹*(γ:K)*w^2)
   let f0:K->jE:=fun w=>if w∈jA K o (-(m:jP)) then f w else 0
   let f1:K->jE:=fun w=>if w∈jA K o (-(m:jP)) then 0 else f w
   have Kd:kC K o jK (m+1) Q f=kC K o jK (m+1) Q f0+kC K o jK (m+1) Q f1:=by rw[<-xG];refine l1 K o jK (m+1) Q fun w _ => ?_;by_cases hw:w∈jA K o (-(m:jP))<;>simp[f0,f1,hw]
   have K1:kC K o jK (m+1) Q f0=kC K o jK m Q f:=by
    have Td:∀ a b:K,a-b∈jA K o (Q:jP)->f0 a=f0 b:=fun a b nO=>by
      have uF:a∈jA K o (-(m:jP))↔b∈jA K o (-(m:jP)):=by
        have Of:a-b∈jA K o (-(m:jP)):=jG K o jK (by omega) nO
        exact⟨fun ha=>by simpa using (jA K o (-(m:jP))).sub_mem ha Of,
              fun hb=>by simpa using (jA K o (-(m:jP))).add_mem Of hb⟩
      by_cases ha:a∈jA K o (-(m:jP))
      · have hb:=uF.mp ha;simp only[f0,kE ha,kE hb]
        exact qd (γ:K) (-(s:jP)) rR m Q (by omega) a b ha hb nO
      · simp[f0,ha,mt uF.mpr ha]
    rw[rg K o jK (show m<=m+1 by omega) Q
      (fun w hw=>jS hw) Td]
    exact l1 K o jK m Q fun w hw=>kE hw
   have FK:kC K o jK (m+1) Q f1=0:=by
    let t:jP:=(m:jP)+(s:jP)
    have ⟨hfA,_⟩:=kJ K o jK (show (-((m+1:kK):jP))<=(Q:jP) by omega);have ⟨hfB,_⟩:=kJ K o jK (show (-((m+1:kK):jP))<=t by omega);have ⟨hfK,_⟩:=kJ K o jK (show t<=(Q:jP) by omega);let _:ll (kg K o (-((m+1:kK):jP)) (Q:jP)):=ar _
    let _:ll (kg K o (-((m+1:kK):jP)) t):=ar _
    let _:ll (kg K o t (Q:jP)):=ar _
    have xY:jA K o t<=jA K o (-((m+1:kK):jP)):=jG K o jK (by omega);let ι:kg K o t (Q:jP) →+ kg K o (-((m+1:kK):jP)) (Q:jP):=cp _ _ (d2 xY) (fun _ h=>h)
    have DW:∀(w:K) (hw:w∈jA K o (-((m+1:kK):jP))) (h:K) (hh:h∈jA K o t),f1 (w+h)=f1 w*O ((γ:K)*w*h):=fun w hw h hh=>by
      have Mv:h∈jA K o (-(m:jP)):=jG K o jK (by omega) hh
      have uF:w+h∈jA K o (-(m:jP))↔w∈jA K o (-(m:jP)):=⟨fun hwh=>by simpa using (jA K o (-(m:jP))).sub_mem hwh Mv,
         fun Dk=>(jA K o (-(m:jP))).add_mem Dk Mv⟩
      by_cases Dk:w∈jA K o (-(m:jP))
      · simp[f1,Dk,uF.mpr Dk]
      · simp only[f1,jS Dk,jS (mt uF.mp Dk),f]
        have RE:(2:K)⁻¹*((γ:K)*(h*h))∈jA K o 0:=jG K o jK (by omega) (jQ K o jK mI
            (jQ K o jK rR (jQ K o jK hh hh)))
        rw[show (2:K)⁻¹*(γ:K)*(w+h)^2 =
            (2:K)⁻¹*(γ:K)*w^2+(γ:K)*w*h+(2:K)⁻¹*((γ:K)*(h*h)) by field_simp[h2];ring,
          kb,kb,kn _ ((kH K o _).mp RE),jW]
    have DX:∀ a b:K,a∈jA K o (-((m+1:kK):jP))->b∈jA K o (-((m+1:kK):jP))->a-b∈jA K o (Q:jP)->f1 a=f1 b:=fun a b ha hb nO=>by
        have Of:a-b∈jA K o (-(m:jP)):=jG K o jK (by omega) nO
        have uF:a∈jA K o (-(m:jP))↔b∈jA K o (-(m:jP)):=⟨fun h1=>by simpa using (jA K o (-(m:jP))).sub_mem h1 Of,
           fun h2=>by simpa using (jA K o (-(m:jP))).add_mem Of h2⟩
        by_cases h1:a∈jA K o (-(m:jP))
        · simp[f1,h1,uF.mp h1]
        · simp only[f1,jS h1,jS (mt uF.mpr h1)]
          exact qd (γ:K) (-(s:jP)) rR (m+1) Q (by omega) a b ha hb nO
    have Tn:∀ k:kg K o t (Q:jP),kC K o jK (m+1) Q f1=kC K o jK (m+1) Q (fun w=>f1 w*O ((γ:K)*w*(ab k).1)):=fun k=>by rw[<-qO K o jK (m+1) Q DX (xY (ab k).2)];exact l1 K o jK (m+1) Q fun w hw=>DW w hw _ (ab k).2
    have Ls:(bl (kg K o t (Q:jP)):jE)≠0:=f6.mpr Fintype.card_ne_zero;apply tM Ls;rw[jV]
    calc (bl (kg K o t (Q:jP)):jE)*kC K o jK (m+1) Q f1
        = ∑ k:kg K o t (Q:jP),kC K o jK (m+1) Q f1:=by simp
      _ = ∑ k:kg K o t (Q:jP),kC K o jK (m+1) Q (fun w=>f1 w*O ((γ:K)*w*(ab k).1)) :=
          aj rfl fun k _ => Tn k
      _ = ((ay 𝓀[K]:jE)⁻¹)^Q * ∑ c:kg K o (-((m+1:kK):jP)) (Q:jP),f1 (ab c).1 * ∑ k:kg K o t (Q:jP),O (((γ:K)*(ab c).1)*(ab k).1):=by simp only[kC,<-aS];congr 1;rw[c9];refine aj rfl fun c _ => (aS ..).symm
      _ = 0:=by
          suffices ∀ c:kg K o (-((m+1:kK):jP)) (Q:jP),f1 (ab c).1 * ∑ k:kg K o t (Q:jP),O (((γ:K)*(ab c).1)*(ab k).1)=0 by simp[this]
          intro c;set w:=(ab c).1;by_cases Dk:w∈jA K o (-(m:jP))
          · simp[f1,Dk]
          · have OF:(γ:K)*w∈jA K o (-(Q:jP)):=jG K o jK (by omega) (jQ K o jK rR (ab c).2)
            have H3:(γ:K)*w∉jA K o (-t):=fun o0=>Dk (by
              have:=(l2 K o jK γ (-(m:jP)) w).mp
                (by convert o0 using 2;rw[Na];omega)
              exact this)
            have vj:=qk K o jK kb kn lw
              (show t<=(Q:jP) by omega) OF
            simp only[jS H3] at vj;rw[vj,jV]
   rw[Kd,K1,FK,j2]
  have sl:∀ d:kK,d<=P->kC K o jK d Q (fun w=>O ((2:K)⁻¹*(γ:K)*w^2))=kC K o jK 0 Q (fun w=>O ((2:K)⁻¹*(γ:K)*w^2)):=fun d=>by
   induction d with
   | zero=>exact fun _ => rfl
   | succ d ih=>exact fun hd=>(Kj d hd).trans (ih (by omega))
  exact sl P nf
 have yX:∀ k:jP,(ay 𝓀[K]:jE)^k=(pc K)^(2*k):=fun k=>by rw[Ck,zpow_two,<-sq,Br]
 rcases dg rα with ⟨k,hk⟩ | ⟨k,hk⟩
 ·
  have Mr:rα=2*k:=by omega
  have Fj:¬Odd rα:=aK.mpr ⟨k,hk⟩;let M':kK:=((M:jP)-k).toNat
  let N':kK:=((N:jP)+k).toNat
  have To:-((M:jP)-1)<=rα/\rα<=(M:jP)-1:=abs_le.mp (by change |jU K α| <= _;omega)
  have PG:(M:jP)-rα+1<=(N:jP):=Jt;have hMk:(M':jP)=(M:jP)-k:=dt (by omega);have hNk:(N':jP)=(N:jP)+k:=dt (by omega);have TK : -(M':jP) = -(M:jP)-(-k):=by omega
  have LW:(N':jP)=(N:jP)-(-k):=by omega
  have BJ:∀ z:K,(2:K)⁻¹*(α:K)*z^2=(2:K)⁻¹*(u:K)*(((o ^ k:Kˣ):K)*z)^2:=fun z=>by
   have:(α:K)=(u:K)*((o ^ k:Kˣ):K)^2:=by rw[IR,Mr,kq 2 k,Ck,zpow_two,<-sq,aN,bT]
   rw[this];ring
  have yu:=su K o jK (-k) M N M' N' TK LW
   (fun w=>O ((2:K)⁻¹*(u:K)*w^2))
   (qd (u:K) 0 xk M' N' (by omega))
  simp only[mF] at yu;have Ej:(fun z=>O ((2:K)⁻¹*(α:K)*z^2))=(fun z=>O ((2:K)⁻¹*(u:K)*(((o ^ k:Kˣ):K)*z)^2)):=funext fun z=>jI O (BJ z);rw[Ej,yu]
  have Rw:=IY 0 (by omega) M' N' (by
    omega) (by omega)
  have Rv:kC K o jK M' N' (fun w=>O ((2:K)⁻¹*(u:K)*w^2))=kC K o jK 0 N' (fun w=>O ((2:K)⁻¹*(u:K)*w^2)):=by simpa using Rw
  rw[Rv,pU K o jK 0 (fs N')
   (fun a b ha hb _ => by
    have GS:O ((2:K)⁻¹*(u:K)*a^2)=1:=kn _ ((kH K o _).mp (by
      simpa[sq,jC] using jQ K o jK mI
        (jQ K o jK xk (jQ K o jK ha ha))))
    have Jl:O ((2:K)⁻¹*(u:K)*b^2)=1:=kn _ ((kH K o _).mp (by
      simpa[sq,jC] using jQ K o jK mI
        (jQ K o jK xk (jQ K o jK hb hb))))
    rw[GS,Jl])]
  have h00:kC K o jK 0 0 (fun w=>O ((2:K)⁻¹*(u:K)*w^2))=1:=by
   have ⟨SE,zD⟩:=kJ K o jK (show (-(0:jP))<=(0:jP) by omega);simp only[kC,pE,jT]
   have n9:∀ c:kg K o (-(0:jP)) (0:jP),O ((2:K)⁻¹*(u:K)*(ab c).1^2)=1:=fun c=>kn _ ((kH K o _).mp (by
      have hc:(ab c).1∈jA K o 0:=(ab c).2
      simpa[sq,jC] using jQ K o jK mI
        (jQ K o jK xk (jQ K o jK hc hc))))
   simp[n9,<-bj]
  rw[h00,jW,lg,jS Fj,jW,show jU K α=2*k from Mr,yX]
 ·
  let m:jP:=k+1
  have Qi:rα=2*m-1:=by omega
  have HL:Odd rα:=⟨k,hk⟩;let M':kK:=((M:jP)-m).toNat
  let N':kK:=((N:jP)+m).toNat
  have To:-((M:jP)-1)<=rα/\rα<=(M:jP)-1:=abs_le.mp (by change |jU K α| <= _;omega)
  have PG:(M:jP)-rα+1<=(N:jP):=Jt;have hMk:(M':jP)=(M:jP)-m:=dt (by omega);have hNk:(N':jP)=(N:jP)+m:=dt (by omega);have TK : -(M':jP) = -(M:jP)-(-m):=by omega
  have LW:(N':jP)=(N:jP)-(-m):=by omega
  let γ:Kˣ:=u*o ^ (-(1:jP))
  have rR:(γ:K)∈jA K o (-1):=by
   exact (kI K).mpr (show jU K (o ^ (-1:jP))<=jU K γ by
    rw[kT K,yV,k4 K,jK];omega)
  have BJ:∀ z:K,(2:K)⁻¹*(α:K)*z^2=(2:K)⁻¹*(γ:K)*(((o ^ m:Kˣ):K)*z)^2:=fun z=>by
   have:(α:K)=(γ:K)*((o ^ m:Kˣ):K)^2:=by
    have hu:α=γ*(o ^ m)^2:=by
      have h1:u*o ^ rα=u*o ^ (-1:jP)*(o ^ m)^2:=by rw[jC u,sq,<-nl o m m,<-nl o (-1)];exact jI (u * ·) (jI (o ^ ·) (show rα = -1+(m+m) by omega))
      exact IR.trans h1
    simpa[aN,bT] using jI cG hu
   rw[this];ring
  have yu:=su K o jK (-m) M N M' N' TK LW
   (fun w=>O ((2:K)⁻¹*(γ:K)*w^2))
   (qd (γ:K) (-1) rR M' N' (by omega))
  simp only[mF] at yu;have Ej:(fun z=>O ((2:K)⁻¹*(α:K)*z^2))=(fun z=>O ((2:K)⁻¹*(γ:K)*(((o ^ m:Kˣ):K)*z)^2)):=funext fun z=>jI O (BJ z);rw[Ej,yu];have Ka:=IY 1 nf M' N' (by omega) (by omega);simp only[fS] at Ka
  rw[Ka,pU K o jK 0 (show 1<=N' by omega)
   (qd (γ:K) (-1) rR 0 1 (by omega))]
  classical
  obtain⟨EV,_,_⟩:=rH K kf o jK oX kb mO kn n8;let _:ll 𝓀[K]:=ar 𝓀[K]
  have v3:kC K o jK 0 1 (fun w=>O ((2:K)⁻¹*(γ:K)*w^2))=((ay 𝓀[K]:jE)⁻¹) * ∑ t : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*(jJ K yV : 𝓀[K])*t^2):=by
   simp only[kC,ME];congr 1
   let IL:jA K o (-(0:jP)) →+ 𝓀[K] :=
    { toFun:=fun x=>ai 𝒪[K] ⟨x.1,(kH K o x.1).mp (by simpa only[oG] using x.2)⟩
      map_zero':=m0 _
      map_add':=fun a b=>ub (ai 𝒪[K]) ⟨a.1,_⟩ ⟨b.1,_⟩}
   have Kb:aO IL:=fun t=>by obtain⟨a,rfl⟩:=bh t;exact⟨⟨a.1,by rw[oG,kH];exact a.2⟩,rfl⟩
   have On:IL.ker=(jA K o (1:jP)).comap (jA K o (-(0:jP))).subtype:=by
    ext x;change ai 𝒪[K] _ = 0↔x.1∈jA K o 1;rw[aX,lA K];change jB K x.1 < 1↔jB K x.1<=jB K ((o ^ (1:jP):Kˣ):K);by_cases EG:x.1=0
    · simp[EG]
    · let ux:=ag x.1 EG
      change jB K (ux:K) < 1↔jB K (ux:K) <= _;rw[kZ K,kI K,k4 K,jK];omega
   have ⟨hf01,_⟩:=kJ K o jK (show (-(0:jP))<=(1:jP) by omega);let _ := ar (kg K o (-(0:jP)) (1:jP))
   let e0:kg K o (-(0:jP)) (1:jP) ≃ 𝓀[K]:=((dv On.symm).trans
      (bX IL Kb)).toEquiv
   rw[<-cO e0];refine aj rfl fun c _ => ?_;have Ui:(ab c).1 ∈ 𝒪[K]:=(kH K o _).mp (by simpa only[dL,oG] using (ab c).2);have hec:e0 c=ai 𝒪[K] ⟨(ab c).1,Ui⟩:=by
    conv_lhs=>rw[<-bn c]
    rfl
   have T5:(2:K)⁻¹ ∈ 𝒪[K]:=(kH K o _).mp mI;have huO:(u:K) ∈ 𝒪[K]:=(jN K u).mpr (by omega);have zt:(2 : 𝓀[K])⁻¹*(jJ K yV : 𝓀[K])*(e0 c)^2=ai 𝒪[K] (⟨(2:K)⁻¹,T5⟩*⟨(u:K),huO⟩*⟨(ab c).1,Ui⟩^2):=by
    rw[hec,jM,jM,mU];have h2r:ai 𝒪[K] ⟨(2:K)⁻¹,T5⟩=(2 : 𝓀[K])⁻¹:=by apply tM (oW K kf);rw[n1 (oW K kf)];have h12:(2 : 𝒪[K])*⟨(2:K)⁻¹,T5⟩=1:=ac (by change (2:K)*(2:K)⁻¹=1;exact n1 h2);rw[show (2 : 𝓀[K])=ai 𝒪[K] (2 : 𝒪[K]) from (map_ofNat _ 2).symm,<-jM,h12,kD]
    rw[h2r];rfl
   rw[zt,oM K o jK kb kn];congr 1;have QW:(γ:K)=(u:K)*((o⁻¹:Kˣ):K):=by dsimp only[γ];rw[aN,zpow_neg_one]
   change (2:K)⁻¹*(γ:K)*(ab c).1^2=((o⁻¹:Kˣ):K)*((2:K)⁻¹*(u:K)*(ab c).1^2);rw[QW];ring
  have NK:=EV (jJ K yV);have Kc:∑ t : 𝓀[K],mH K o O ((2 : 𝓀[K])⁻¹*(jJ K yV : 𝓀[K])*t^2)=pc K*((if kd K (jJ K yV) then (-1:jE) else 1)*nd K o O):=by rw[<-NK,<-jC,n1 (oL K),jT]
  rw[v3,Kc,lg,kE HL];have Kz:((ay 𝓀[K]:jE)⁻¹)*pc K=(pc K)⁻¹:=by rw[<-Br,sq,mul_inv,jC,lZ (oL K),jW]
  rw[<-jC ((ay 𝓀[K]:jE)⁻¹),Kz,<-jC,yX m,show (pc K)^(2*m)*(pc K)⁻¹=(pc K)^(jU K α) by
    rw[show (pc K)⁻¹=(pc K)^(-1:jP) from (zpow_neg_one _).symm,<-wM (oL K),show 2*m + -1=jU K α from Qi.symm]]
end S0
section S9
variable (K:Type u) [nQ K][mh K][jO K]
 [kz K]
def wK (o:Kˣ) (n:kK) (f:(jF n->K)->jE):Prop:=(∃ M:kK,∀ x:jF n->K,(∃ i,x i∉jA K o (-(M:jP)))->f x=0)/\(∃ N:kK,∀ x y:jF n->K,(∀ i,x i-y i∈jA K o (N:jP))->f x=f y)
abbrev SB (o:Kˣ) (n:kK):Type u:={ f:(jF n->K)->jE // wK K o n f}
abbrev kS (o:Kˣ) (jK:jU K o=1) (n:kK):k6 (SB K o n) where
 zero:=⟨0,⟨0,fun _ _ => rfl⟩,⟨0,fun _ _ _ => rfl⟩⟩
 add f g:=⟨f.1+g.1,⟨max f.2.1.choose g.2.1.choose,fun x ⟨i,hi⟩=>by
   change f.1 x+g.1 x=0
   rw[f.2.1.choose_spec x ⟨i,fun h=>hi (jG K o jK (by omega) h)⟩,
    g.2.1.choose_spec x ⟨i,fun h=>hi (jG K o jK (by omega) h)⟩,j2]⟩,
  ⟨max f.2.2.choose g.2.2.choose,fun x y tR=>by
   change f.1 x+g.1 x=f.1 y+g.1 y
   rw[f.2.2.choose_spec x y fun i=>jG K o jK (by omega) (tR i),
    g.2.2.choose_spec x y fun i=>jG K o jK (by omega) (tR i)]⟩⟩
 neg f:=⟨-f.1,⟨f.2.1.choose,fun x hx=>neg_eq_zero.mpr (f.2.1.choose_spec x hx)⟩,⟨f.2.2.choose,fun x y tR=>jI Neg.neg (f.2.2.choose_spec x y tR)⟩⟩
 sub f g:=⟨f.1-g.1,⟨max f.2.1.choose g.2.1.choose,fun x ⟨i,hi⟩=>by
   change f.1 x-g.1 x=0
   rw[f.2.1.choose_spec x ⟨i,fun h=>hi (jG K o jK (by omega) h)⟩,
    g.2.1.choose_spec x ⟨i,fun h=>hi (jG K o jK (by omega) h)⟩,yI]⟩,
  ⟨max f.2.2.choose g.2.2.choose,fun x y tR=>by
   change f.1 x-g.1 x=f.1 y-g.1 y
   rw[f.2.2.choose_spec x y fun i=>jG K o jK (by omega) (tR i),
    g.2.2.choose_spec x y fun i=>jG K o jK (by omega) (tR i)]⟩⟩
 nsmul k f:=⟨k•f.1,⟨f.2.1.choose,fun x hx=>by change k•f.1 x=0;rw[f.2.1.choose_spec x hx,r8]⟩,⟨f.2.2.choose,fun x y tR=>jI (k • ·) (f.2.2.choose_spec x y tR)⟩⟩
 zsmul k f:=⟨k•f.1,⟨f.2.1.choose,fun x hx=>by change k•f.1 x=0;rw[f.2.1.choose_spec x hx,r8]⟩,⟨f.2.2.choose,fun x y tR=>jI (k • ·) (f.2.2.choose_spec x y tR)⟩⟩
 add_assoc _ _ _ := ac (sc _ _ _)
 zero_add _ := ac (kv _)
 add_zero _ := ac (j2 _)
 add_comm _ _ := ac (k0 _ _)
 neg_add_cancel _ := ac (lY _)
 sub_eq_add_neg _ _ := ac (lr _ _)
 nsmul_zero _ := ac (r7 _ _)
 nsmul_succ _ _ := ac (succ_nsmul _ _)
 zsmul_zero' _ := ac (r7 _ _)
 zsmul_succ' _ _ := ac (fM _ _)
 zsmul_neg' _ _ := ac (fR _ _)
abbrev ml (o:Kˣ) (jK:jU K o=1) (n:kK) :
   let _ := kS K o jK n
   pa jE (SB K o n) :=
 let _ := kS K o jK n
 { smul c f:=⟨c•f.1,⟨f.2.1.choose,fun x hx=>by change c*f.1 x=0;rw[f.2.1.choose_spec x hx,jV]⟩,⟨f.2.2.choose,fun x y tR=>jI (c * ·) (f.2.2.choose_spec x y tR)⟩⟩
   one_smul _ := ac (nz _ _)
   mul_smul _ _ _ := ac (Ua _ _ _)
   smul_zero _ := ac (r8 _)
   smul_add _ _ _ := ac (smul_add _ _ _)
   add_smul _ _ _ := ac (sn _ _ _)
   zero_smul _ := ac (r7 _ _)}
noncomputable def lf (o:Kˣ) {n:kK} (A:j7 (jF n) (jF n) K):kK :=
 (an:ld (jF n×jF n)).sup fun p=>ke K o (A p.1 p.2)
lemma kj (o:Kˣ) (jK:jU K o=1) {n:kK}
  (A:j7 (jF n) (jF n) K) (i j:jF n) :
  A i j∈jA K o (-(lf K o A:jP)) :=
 jG K o jK (by
  have:ke K o (A i j)<=lf K o A :=
   b7 (f:=fun p:jF n×jF n=>ke K o (A p.1 p.2))
    (ae (i,j))
  omega) (j0 K o jK (A i j))
omit [jO K][kz K] in
lemma lp (o:Kˣ) {ι:Type*} (s:ld ι) (r:jP) (g:ι -> K)
  (hg:∀ i∈s,g i∈jA K o r):∑ i∈s,g i∈jA K o r:=by
 classical
 induction s using cF with
 | empty=>exact (jA K o r).zero_mem
 | insert a s ha ih =>
  rw[ch ha];exact (jA K o r).add_mem (hg a (cW a s)) (ih fun i hi=>hg i (dh hi))
lemma la (o:Kˣ) (jK:jU K o=1) {n:kK}
  {A:j7 (jF n) (jF n) K}{rA rx:jP} (hA:∀ i j,A i j∈jA K o rA)
  {x:jF n->K} (hx:∀ j,x j∈jA K o rx) (i:jF n) :
  (A.mulVec x) i∈jA K o (rA+rx) :=
 lp K o an _ _ fun j _ => jQ K o jK (hA i j) (hx j)
lemma l0 (o:Kˣ) (jK:jU K o=1) {n:kK}
  {B:j7 (jF n) (jF n) K}{rB:jP} (hB:∀ i j,B i j∈jA K o rB)
  {M N:jP}{x y:jF n->K}
  (hx:∀ i,x i∈jA K o (-M)) (hy:∀ i,y i∈jA K o (-M))
  (tR:∀ i,x i-y i∈jA K o N) :
  jD x (B.mulVec x)-jD y (B.mulVec y)∈jA K o (rB-M+N):=by
 have mT:jD x (B.mulVec x)-jD y (B.mulVec y) = ∑ i:jF n,∑ j:jF n,B i j*((x i-y i)*x j+y i*(x j-y j)):=by
  simp only[jD,bb,aS,<-cc];refine aj rfl fun i _ => aj rfl fun j _ => by ring
 rw[mT];refine lp K o _ _ _ fun i _ => lp K o _ _ _ fun j _ => ?_;have h1:(x i-y i)*x j∈jA K o (N + -M):=jQ K o jK (tR i) (hx j);have h2:y i*(x j-y j)∈jA K o (N + -M):=by rw[k0];exact jQ K o jK (hy i) (tR j)
 have h3:=jQ K o jK (hB i j) ((jA K o (N + -M)).add_mem h1 h2);simpa[show rB+(N + -M)=rB-M+N by omega] using h3
noncomputable def qz (o:Kˣ) (jK:jU K o=1) {n:kK}
  (f:(jF n->K)->jE) (hf:wK K o n f):jE :=
 l4 K o jK n hf.1.choose hf.2.choose f
lemma qo (o:Kˣ) (jK:jU K o=1) {n:kK}
  {f:(jF n->K)->jE} (hf:wK K o n f) (M N:kK)
  (q2:∀ x,(∃ i,x i∉jA K o (-(M:jP)))->f x=0)
  (m8:∀ x y,(∀ i,x i-y i∈jA K o (N:jP))->f x=f y) :
  qz K o jK f hf=l4 K o jK n M N f:=by
 dsimp only[qz];let zP:=hf.1.choose;have Gp:=hf.1.choose_spec;let yp:=hf.2.choose;have A2:=hf.2.choose_spec
 calc l4 K o jK n zP yp f
     = l4 K o jK n zP (max yp N) f :=
         (og K o jK n zP (lH _ _) A2).symm
   _ = l4 K o jK n (max zP M) (max yp N) f :=
         (tQ K o jK n (lH _ _) _ Gp
           fun x y h=>A2 x y fun i=>jG K o jK (by omega) (h i)).symm
   _ = l4 K o jK n M (max yp N) f :=
         tQ K o jK n (lh _ _) _ q2
           fun x y h=>m8 x y fun i=>jG K o jK (by omega) (h i)
   _ = l4 K o jK n M N f :=
         og K o jK n M (lh _ _) m8
end S9
section S1
abbrev q7 (V:Type u) [k6 V][pa jE V]:jO (V ≃ₗ[jE] V):=i3 (fun (T:V ≃ₗ[jE] V) (v:V)=>T v) (@Pi.topologicalSpace V (fun _ => V) (fun _ => ⊥))
lemma mB {V:Type u}[k6 V][pa jE V]
   (wc:V ≃ₗ[jE] V) (U:QJ (V ≃ₗ[jE] V)) :
   U ∈ @nhds (V ≃ₗ[jE] V) (q7 V) wc ↔ ∃ S:ld V,∀ T:V ≃ₗ[jE] V,(∀ v∈S,T v=wc v)->T∈U:=by
 let _:jO (V ≃ₗ[jE] V):=q7 V
 let tD:jO V := ⊥
 rw[nhds_induced,Filter.mem_comap];constructor
 · rintro⟨W,hW,hWU⟩
   rw[@nhds_pi V (fun _ => V) (fun _ => tD),Filter.mem_pi'] at hW;obtain⟨S,p,hp,hpW⟩:=hW;refine⟨S,fun T hT=>hWU (hpW fun v hv => ?_)⟩
   have:wc v∈p v := @QH V tD (wc v) (p v) (hp v)
   simpa[hT v hv] using this
 · rintro⟨S,hS⟩
   refine⟨(S:QJ V).pi (fun v=>{wc v}),?_,fun T hT=>hS T fun v hv=>hT v hv⟩;exact @set_pi_mem_nhds V (fun _ => V) (fun _ => tD) (S:QJ V) (fun v=>{wc v}) wc (Finset.finite_toSet S) fun v _ => @IsOpen.mem_nhds V tD _ _ trivial rfl
lemma tj (V:Type u) [k6 V][pa jE V] :
  let _:jO (V ≃ₗ[jE] V):=q7 V
  yN (V ≃ₗ[jE] V)/\k1 (V ≃ₗ[jE] V):=by
 classical
 let _:jO (V ≃ₗ[jE] V):=q7 V
 have J9:yN (V ≃ₗ[jE] V):=⟨fun tK t4 oN=>by
  have ⟨v,hv⟩:∃ v,tK v≠t4 v:=by by_contra h;push Not at h;exact oN (cw h)
  have ho:∀(uh GV:V),Cp { T:V ≃ₗ[jE] V | T uh=GV}:=fun uh GV=>by rw[isOpen_iff_mem_nhds];intro T hT;exact (mB (V:=V) T _).mpr ⟨{uh},fun T' h'=>(h' uh (eJ uh)).trans hT⟩
  exact⟨{ T | T v=tK v},{ T | T v=t4 v},ho v _,ho v _,rfl,rfl,iv.mpr fun T h1 h2=>hv (h1.symm.trans h2)⟩⟩
 have nu:jH (fun p:(V ≃ₗ[jE] V)×(V ≃ₗ[jE] V)=>p.1*p.2):=by
  rw[od];rintro⟨tK,t4⟩ U hU;obtain⟨S,hS⟩:=(mB (V:=V) (tK*t4) U).mp hU
  refine eE.mpr (mem_nhds_prod_iff.mpr
   ⟨{ A | ∀ v∈S.image t4,A v=tK v},(mB (V:=V) tK _).mpr ⟨S.image t4,fun A hA=>hA⟩,
    { B | ∀ v∈S,B v=t4 v},
    (mB (V:=V) t4 _).mpr ⟨S,fun B hB=>hB⟩,?_⟩)
  rintro⟨A,B⟩ ⟨hA,hB⟩;exact hS (A*B) fun v hv=>by change A (B v)=tK (t4 v);rw[hB v hv,hA (t4 v) (gw t4 hv)]
 have oF:jH (fun T:V ≃ₗ[jE] V=>T⁻¹):=by rw[od];intro wc U hU;obtain⟨S,hS⟩:=(mB (V:=V) wc⁻¹ U).mp hU;refine eE.mpr ((mB (V:=V) wc _).mpr ⟨S.image (fun x=>wc.symm x),fun T hT=>hS T⁻¹ fun v hv => ?_⟩);have h1:T (wc.symm v)=v:=(hT _ (gw _ hv)).trans (wc.apply_symm_apply v);change T.symm v=wc.symm v;exact T.symm_apply_eq.mpr h1.symm
 exact⟨J9,{ continuous_mul:=nu,continuous_inv:=oF}⟩
end S1
section S10
variable (K:Type u) [nQ K][mh K][jO K]
 [kz K]
lemma u2 {n:kK} (kf:2 < jY K)
  (h2:(2:K)≠0) (_:jU K (ag (2:K) h2)=0)
  (o:Kˣ) (jK:jU K o=1) (mI:(2:K)⁻¹∈jA K o 0)
  (O:K->jE) (oX:O 0=1) (kb:∀ x y,O (x+y)=O x*O y)
  (mO:∀ x,star (O x)=O (-x))
  (kn:∀ x,jB K x<=1 -> O x=1) (n8:O ((o⁻¹:Kˣ):K)≠1)
  (lw:∀ x,¬jB K x<=1 -> ∃ y,jB K y<=1/\O (x*y)≠1)
  (lv:∀ a b,a-b∈jA K o 0 -> O a=O b) :
  let _:k6 (SB K o n):=kS K o jK n
  let _:pa jE (SB K o n):=ml K o jK n
  let qB:jE:=nd K o O
  let ma:Kˣ->jE:=fun d=>(if Odd (jU K d) then qB else 1)*(pc K)^(jU K d)
  let kG:Sp n K->(jF n->K)->(jF n->K)->K:=fun g x y =>
    let C:=jL g
    (2:K)⁻¹*(jD x ((kL g*C⁻¹).mulVec x)-2*jD x ((C⁻¹)ᵀ.mulVec y)+jD y ((C⁻¹*kx g).mulVec y))
  ∀(_ : qB^2=if kd K (-1)=true then -1 else 1)
    (ka:∀(s:K) (j:jF n) (f:SB K o n) (x:jF n->K),qH K o (fun t=>O (s*x j*t)*f.1 (aa x j t)))
    (nN:jF n->(SB K o n ≃ₗ[jE] SB K o n))
    (_:∀ j f x,(nN j f).1 x=pm K o jK _ (ka 1 j f x))
    (ko:∀(g:Sp n K) (f:SB K o n) (x:jF n->K),wK K o n (fun y=>O (kG g x y)*f.1 y))
    (kF:∀ g,g∈j4 n K->(SB K o n →ₗ[jE] SB K o n))
    (_:∀ g hg f x,(kF g hg f).1 x =
      ma (ag (jL g).det (isUnit_iff_ne_zero.mp hg))*qz K o jK _ (ko g f x))
    (j:jF n) (g:Sp n K) (hg:g∈j4 n K) (rX:nw j*g∈j4 n K),
    ∃ Z:jE,(Z=1\/Z = -1)/\(nN j).toLinearMap.comp (kF g hg)=Z • kF (nw j*g) rX:=by
 intro _ _ qB ma kG rK ka nN nJ ko kF oU j g hg rX;let C:=jL g;have xy:pb C.det:=hg;let S:=kL g*C⁻¹;have rk:Sᵀ=S:=k8 hg;let R:=C⁻¹*kx g;have LR:Rᵀ=R:=kX hg;let Q:j7 (jF n) (jF n) K:=(1-jR j)-jR j*S
 have PQ:jL (nw j*g)=Q*C:=by
  have hb:jL (nw j*g) = -jR j*kL g+(1-jR j)*C:=by change ((nw j).1*g.1).toBlocks₂₁ = _;rw[l3 g];simp[nw,af,C]
  rw[hb];dsimp only[Q];rw[show ((1-jR j)-jR j*S)*C=(1-jR j)*C-(jR j*S)*C from iy _ _ _,az (jR j) S C,show S*C=kL g by dsimp only[S];rw[az,bJ C xy,bu],sf];abel
 have CW:Q.det = -S j j:=by
  rw[fy Q j,ap j]
  · have h1:Q j j = -S j j:=by simp[Q,jR]
    have h2:Q.adjugate j j=1:=by
      rw[dE];have Dm:Q.updateRow j (bo j 1)=1:=by
        ext r c;simp only[d3,cg,ak];by_cases nY:r=j
        · subst nY;simp[wY]
        · simp[nY,bA nY,Q,jR,au,ak]
      rw[Dm,c5]
    rw[h1,h2,jW]
  · intro r _ nY;simp[Q,nY,bA nY,jR,au]
  · intro h;exact lV (ae j) h
 have vr:S j j≠0:=by have hu:pb (jL (nw j*g)).det:=rX;rw[PQ,dO,CW] at hu;exact neg_ne_zero.mp (isUnit_iff_ne_zero.mp (De hu))
 let α:Kˣ:=ag (S j j) vr
 let dC:Kˣ:=ag C.det (isUnit_iff_ne_zero.mp xy)
 let PY:Kˣ:=ag (jL (nw j*g)).det (isUnit_iff_ne_zero.mp rX)
 have Ie:PY = -α*dC:=by ext;simp[PY,dC,α,PQ,CW]
 have tv:jU K PY=jU K α+jU K dC:=by
  rw[Ie,kT K,show jU K (-α)=jU K α by
    rw[show -α=(-1:Kˣ)*α by simp,kT K,
      (kM K (-1)).mp (by simp),kv]]
 have ⟨Z,IQ,Iq⟩:∃ Z:jE,(Z=1\/Z = -1)/\ma dC*(pc K)^(jU K α)*lg K o jK O α=Z*ma PY:=by
  have vO:(pc K)^(jU K dC)*(pc K)^(jU K α)=(pc K)^(jU K PY):=by rw[tv,k0,wM (oL K)]
  let sα:jE:=if kd K (jJ K (show jU K (α*o ^ (-jU K α))=0 by
      rw[kT K,k4 K,jK];omega)) then -1 else 1
  have Nv:sα=1\/sα = -1:=by dsimp only[sα];split_ifs<;>simp
  let s1:jE:=if kd K (-1) then -1 else 1
  have Bj:s1=1\/s1 = -1:=by dsimp only[s1];split_ifs<;>simp
  have HI:∀{a b:jE},(a=1\/a = -1)->(b=1\/b = -1)->(a*b=1\/a*b = -1):=by rintro a b (rfl | rfl) (rfl | rfl)<;>simp
  dsimp only[ma,lg]
  rcases dg (jU K dC) with ec | oc <;>
    rcases dg (jU K α) with ea | oa
  · refine⟨1,cq rfl,?_⟩
    rw[tv,jS (aK.mpr ec),jS (aK.mpr ea),jS (aK.mpr (ea.add ec)),jT,jW,jT,jT,vO,tv]
  · refine⟨sα,Nv,?_⟩
    change (if Odd (jU K dC) then qB else 1) * _ * _ * (if Odd (jU K α) then sα*qB else 1) = _;rw[tv,jS (aK.mpr ec),kE oa,kE (oa.add_even ec),jT,<-tv,<-vO];ring
  · refine⟨1,cq rfl,?_⟩
    rw[tv,kE oc,jS (aK.mpr ea),kE (ea.add_odd oc),jW,jT,<-tv,<-vO];ring
  · refine⟨sα*s1,HI Nv Bj,?_⟩
    change (if Odd (jU K dC) then qB else 1) * _ * _ * (if Odd (jU K α) then sα*qB else 1) = _;rw[tv,kE oc,kE oa,jS (aK.mpr (oa.add_odd oc))]
    calc qB*(pc K)^jU K dC*(pc K)^jU K α*(sα*qB)
        = sα*qB^2*((pc K)^jU K dC*(pc K)^jU K α):=by ring
      _ = sα*s1*(1*(pc K)^(jU K α+jU K dC)):=by rw[rK,<-tv,vO];change sα*s1 * _ = _;ring
 let q8:j7 (jF n) (jF n) K:=bK fun r c =>
    if r=j then -(α:K)⁻¹*(if c=j then 1 else S j c)
    else if r=c then 1 else 0
 have Gl:Q*q8=1:=by
  ext r c;simp only[au,Q,q8,cd,ak,jR,ah,aT];by_cases nY:r=j
  · subst nY
    have h1:∀ t,((if r=t then (1:K) else 0)-(if r=r/\t=r then 1 else 0) - ∑ s,(if r=r/\s=r then 1 else 0)*S s t) = -S r t:=fun t=>by
      rw[ap r (fun s _ hs=>by simp[hs]) (by simp)];by_cases RO:r=t
      · subst RO;simp
      · simp[RO,bA RO]
    have K6:∑ t:jF n,Q r t*q8 t c = ∑ t:jF n,(-S r t)*q8 t c:=aj rfl fun t _ => by
        dsimp only[Q];simp only[cd,ak,au,jR,ah]
        exact jI (· * q8 t c) (by
          have ht:=h1 t;simpa only[wY] using ht)
    calc _ = ∑ t:jF n,Q r t*q8 t c:=rfl
      _ = ∑ t:jF n,(-S r t)*q8 t c:=K6
      _ = if r=c then 1 else 0:=by
        dsimp only[q8];simp only[aT];by_cases qe:c=r
        · subst c;rw[ap r]
          · simp only[↓reduceIte,α,dX];field_simp[vr]
          · intro t _ J8;simp[J8]
          · intro h;exact lV (ae r) h
        · rw[<-bf _ _ (ae r),ap c (fun t ht Rt=>by
              have J8:t≠r:=(bv.mp ht).1;simp[J8,Rt])
            (fun h=>lV (bv.mpr ⟨qe,ae c⟩) h)]
          simp only[↓reduceIte,qe,bA qe,α,dX];field_simp[vr];ring
  · calc _ = ∑ t:jF n,(if r=t then (1:K) else 0)*q8 t c :=
            aj rfl fun t _ => jI (· * q8 t c) (by
              simp[bA nY])
        _ = if r=c then 1 else 0:=by
            rw[ap r (fun t _ J8=>by simp[J8.symm]) (by simp)];dsimp only[q8];simp only[↓reduceIte,jT,aT];by_cases ph:r=c
            · subst c;simp[nY]
            · simp[nY,ph]
 have y6:pb Q.det:=by have:=jI gb Gl;rw[dO,c5] at this;exact IsUnit.of_mul_eq_one _ this
 have y7:Q⁻¹=q8:=by rw[<-bP q8,<-bJ Q y6,az,Gl,bu]
 have zI:(jL (nw j*g))⁻¹=C⁻¹*q8:=by rw[PQ,Matrix.mul_inv_rev,y7]
 have hA':kL (nw j*g)=(1-jR j)*kL g+jR j*C:=by change ((nw j).1*g.1).toBlocks₁₁ = _;rw[l3 g];simp[nw,af];rfl
 have TS:kx (nw j*g) = -jR j*pM g+(1-jR j)*kx g:=by change ((nw j).1*g.1).toBlocks₂₂ = _;rw[l3 g];simp[nw,af]
 have Qx:kL (nw j*g)*(jL (nw j*g))⁻¹=((1-jR j)*S+jR j)*q8:=by
  rw[hA',zI,iA,ly];congr 1
  · simp only[S,az]
  · rw[<-az,az (jR j) C C⁻¹,bD C xy,bu]
 have Qz:(jL (nw j*g))⁻¹*kx (nw j*g)=R+bK fun r c=>-(α:K)⁻¹*C⁻¹ r j*C⁻¹ c j:=by
  have PS:pM g = -(C⁻¹)ᵀ+S*kx g:=by
    have OM:=jI Matrix.toBlocks₁₂ (jI aI (na hg));simp only[mP,mm,cB,cX,ls,md,bO,be,af] at OM;have y8:((md g hg)⁻¹).1ᵀ = -C:=by
      have hm:(-((C⁻¹)ᵀ))*(-(Cᵀ))=1:=by rw[sm,<-aQ,bD C xy,ca]
      have hi:(-(C⁻¹)ᵀ)⁻¹ = -(Cᵀ):=cR hm;change (-(C⁻¹)ᵀ)⁻¹ᵀ = -C;rw[hi,bE,br]
    have Ju:(md g hg).1 = -((C⁻¹)ᵀ):=rfl;have LY:(((md g hg)⁻¹).1)ᵀ = -C:=by
      have hm:(-(Cᵀ))*(md g hg).1=1:=by rw[Ju,sm,<-aQ,bJ C xy,ca]
      have Sz:eG (-(Cᵀ)) _ hm*md g hg=1:=aP hm;have hi:((md g hg)⁻¹).1 = -(Cᵀ):=(jI (fun u:ad (jF n) K=>u.1) (mul_eq_one_iff_eq_inv.mp Sz)).symm;rw[hi,bE,br]
    have hB2:pM g = -((C⁻¹)ᵀ)+(kL g*C⁻¹)*C*(C⁻¹*kx g):=by
      have:=jI Matrix.toBlocks₁₂ (jI aI (na hg))
      simp only[mP,mm,cB,cX,ls,be,af,Matrix.toBlocks_fromBlocks₁₂,Ju,LY,cZ,mF,cT,dY,bu,bP,j2,kv] at this;rw[show pM g=g.1.toBlocks₁₂ from rfl,this];simp only[C,az,k0]
    rw[hB2];dsimp only[S];simp only[az,bJ C xy,bP]
  rw[zI,TS,PS];have hQ1:q8*(-jR j*(-(C⁻¹)ᵀ)+(-jR j*(S*kx g)+(1-jR j)*kx g))=kx g+q8*(jR j*(C⁻¹)ᵀ):=by
    have hQD:-jR j*(S*kx g)+(1-jR j)*kx g=Q*kx g:=by simp[Q,nx,az];abel
    have LU:q8*Q=1:=by rw[<-y7];exact bJ Q y6
    rw[hQD,fi,<-az q8 Q,LU,bP,k0];simp
  rw[fi (-jR j),sc (-jR j * _),az C⁻¹,hQ1,fi];congr 1;ext r c;simp only[au,q8,jR,ah,aZ,aT]
  have KV:∀ s:jF n,(∑ t:jF n,(if s=j then -(α:K)⁻¹*if t=j then 1 else S j t else if s=t then 1 else 0) * ∑ u:jF n,(if j=t/\j=u then (1:K) else 0)*C⁻¹ c u) =
      if s=j then -(α:K)⁻¹*C⁻¹ c j else 0:=fun s=>by
    rw[ap j]
    · by_cases Qa:s=j<;>simp[Qa]
    · intro t _ Du;simp[bA Du]
    · intro h;exact lV (ae j) h
  simp only[KV];rw[ap j]
  · simp;ring
  · intro s _ Qa;simp[Qa]
  · intro h;exact lV (ae j) h
 have DE:∀(x y:jF n->K),
    let kW:=aa x j 0
    let β:=(S.mulVec kW) j-((C⁻¹)ᵀ.mulVec y) j+x j
    (∀ t:K,x j*t+kG g (aa x j t) y =
      ((2:K)⁻¹*(α:K)*t^2+β*t)+kG g kW y) /\
    (-(2:K)⁻¹*(α:K)⁻¹ * β ^ 2+kG g kW y=kG (nw j*g) x y):=fun x y=>by
  intro kW β;have Pz:∀ a b,S a b=S b a:=fun a b=>ki (ki rk b) a;have Rj:∀ t:K,aa x j t=kW+bo j t:=fun t=>by ext i;by_cases kc:i=j<;>simp[kW,kc]
  have hSj:∀ t:K,jD (kW+bo j t) (S.mulVec (kW+bo j t))=jD kW (S.mulVec kW)+2*(S.mulVec kW) j*t+(α:K)*t^2:=fun t=>by
    simp only[fG,ro,Co];have e1:jD kW (S.mulVec (bo j t))=(S.mulVec kW) j*t:=by
      simp only[jD,bb,cg,GE,jV,c6,ae,↓reduceIte];rw[dq];refine aj rfl fun i _ => by rw[show S i j=S j i from (ki (ki rk i) j).symm];ring
    have e2:jD (bo j t) (S.mulVec kW)=(S.mulVec kW) j*t:=by simp[jD,cg,kq]
    have e3:jD (bo j t) (S.mulVec (bo j t))=(α:K)*t^2:=by simp[jD,bb,cg,α,sq];ring
    rw[e1,e2,e3];ring
  have hCj:∀ t:K,jD (kW+bo j t) ((C⁻¹)ᵀ.mulVec y)=jD kW ((C⁻¹)ᵀ.mulVec y)+((C⁻¹)ᵀ.mulVec y) j*t:=fun t=>by rw[Co];congr 1;simp[jD,cg,kq]
  refine⟨fun t=>by
    dsimp only[kG,β];rw[Rj t,show kL g*(jL g)⁻¹=S from rfl,show jL g=C from rfl,show C⁻¹*kx g=R from rfl,hSj t,hCj t];have _ := h2;field_simp;ring,?_⟩
  have Ag:=α.ne_zero;have Q6:jD x ((kL (nw j*g)*(jL (nw j*g))⁻¹).mulVec x)=jD kW (S.mulVec kW)-(α:K)⁻¹*((S.mulVec kW) j)^2-2*(α:K)⁻¹*(S.mulVec kW) j*x j-(α:K)⁻¹*(x j)^2:=by
    rw[Qx]
    have hSx:∀ r,((((1-jR j)*S+jR j)*q8).mulVec x) r=if r=j then -(α:K)⁻¹*(x j+(S.mulVec kW) j)
        else (S.mulVec kW) r-(α:K)⁻¹*S r j*(x j+(S.mulVec kW) j):=fun r=>by
      rw[<-cl];have TB:∀ c,(q8.mulVec x) c=if c=j then -(α:K)⁻¹*(x j+(S.mulVec kW) j) else kW c:=fun c=>by
        simp only[bb,jD,q8,aT];by_cases qe:c=j
        · subst qe
          simp only[↓reduceIte,jC,<-aS];congr 1;rw[<-bf _ _ (ae c)];simp only[↓reduceIte,jT];congr 1;rw[<-bf _ _ (ae c)];simp only[kW,ax,jV,kv];exact aj rfl fun t ht=>by have oN:=(bv.mp ht).1;simp[oN]
        · simp[qe,kW]
      have LT:q8.mulVec x=kW+bo j (-(α:K)⁻¹*(x j+(S.mulVec kW) j)):=by ext c;rw[TB c];by_cases qe:c=j<;>simp[qe,kW]
      rw[LT,d6,<-cl];by_cases nY:r=j
      · subst nY
        have h1:((((1:j7 (jF n) (jF n) K)-jR r)*S).mulVec (kW+bo r (-(α:K)⁻¹*(x r+(S.mulVec kW) r)))) r=0:=by rw[<-cl];simp[bb,jD,jR,cd,ak,ah]
        have Jw:(((1:j7 (jF n) (jF n) K)-jR r).mulVec (S.mulVec (kW+bo r (-(α:K)⁻¹*(x r+(S.mulVec kW) r))))) r=0:=by rw[cl];exact h1
        rw[ff,Jw,kv];simp only[bb,jD];rw[ap r (fun b _ hb=>by simp[jR,hb.symm]) (by simp)];simp[jR,kW]
      · have h2:((jR j).mulVec (kW+bo j (-(α:K)⁻¹*(x j+(S.mulVec kW) j)))) r=0:=by
          simp[bb,jD,jR,bA nY]
        rw[ff,h2,j2];have h1:∀ v:jF n->K,(((1:j7 (jF n) (jF n) K)-jR j).mulVec v) r=v r:=fun v=>by simp[bb,jD,jR,cd,ak,bA nY]
        rw[h1,fG,ff];have h3:(S.mulVec (bo j (-(α:K)⁻¹*(x j+(S.mulVec kW) j)))) r = -(α:K)⁻¹*S r j*(x j+(S.mulVec kW) j):=by simp[bb,jD,cg];ring
        rw[h3,jS nY];ring
    change (∑ r,x r * _) = _;simp only[hSx];rw[<-bf _ _ (ae j)];simp only[↓reduceIte];have her:∑ r∈an.erase j,x r*((S.mulVec kW) r-(α:K)⁻¹*S r j*(x j+(S.mulVec kW) j))=jD kW (S.mulVec kW)-(α:K)⁻¹*(S.mulVec kW) j*(x j+(S.mulVec kW) j):=by
      have Ke:∀ r∈an.erase j,x r*((S.mulVec kW) r-(α:K)⁻¹*S r j*(x j+(S.mulVec kW) j))=kW r*(S.mulVec kW) r-(α:K)⁻¹*(S j r*kW r)*(x j+(S.mulVec kW) j):=fun r hr=>by have nY:=(bv.mp hr).1;simp only[kW,aY nY,Pz r j];ring
      rw[aj rfl Ke,cc];congr 1
      · simp only[jD];rw[<-bf _ _ (ae j)]
        simp[kW]
      · have:(S.mulVec kW) j = ∑ r∈an.erase j,S j r*kW r:=by
          simp only[bb,jD];rw[<-bf _ _ (ae j)];simp[kW]
        rw[this,aS,dq]
    rw[show (∑ r∈an.erase j,x r*if r=j then -(α:K)⁻¹*(x j+(S.mulVec kW) j) else (S.mulVec kW) r-(α:K)⁻¹*S r j*(x j+(S.mulVec kW) j)) = ∑ r∈an.erase j,x r*((S.mulVec kW) r-(α:K)⁻¹*S r j*(x j+(S.mulVec kW) j)) from aj rfl fun r hr=>by rw[jS (bv.mp hr).1],her];ring
  have tR:jD x (((jL (nw j*g))⁻¹)ᵀ.mulVec y)=jD kW ((C⁻¹)ᵀ.mulVec y)-(α:K)⁻¹*(x j+(S.mulVec kW) j)*((C⁻¹)ᵀ.mulVec y) j:=by
    rw[zI,aQ,<-cl,ce,gr];have TB:q8.mulVec x=kW+bo j (-(α:K)⁻¹*(x j+(S.mulVec kW) j)):=by
      ext c;simp only[bb,jD,q8,aT,ff,cg];by_cases qe:c=j
      · subst qe;simp only[↓reduceIte,kW,ax,kv,jC,<-aS]
        congr 1;rw[<-bf _ _ (ae c)];simp only[↓reduceIte,jT];congr 1;rw[<-bf _ _ (ae c)];simp only[ax,jV,kv];exact aj rfl fun t ht=>by have oN:=(bv.mp ht).1;simp[oN]
      · simp[qe,kW]
    rw[TB,Co];simp[jD,cg];ring
  have hyy:jD y (((jL (nw j*g))⁻¹*kx (nw j*g)).mulVec y)=jD y (R.mulVec y)-(α:K)⁻¹*(((C⁻¹)ᵀ.mulVec y) j)^2:=by
    rw[Qz,d6,ro];suffices jD y ((bK fun r c=>-(α:K)⁻¹*C⁻¹ r j*C⁻¹ c j).mulVec y) = -((α:K)⁻¹*(((C⁻¹)ᵀ.mulVec y) j)^2) by rw[this];ring
    simp only[jD,bb,aT,aZ,sq,aS,dq,<-fb];exact aj rfl fun r _ => aj rfl fun c _ => by ring
  simp only[kG,Q6,tR,hyy,β];field_simp[h2,Ag];ring
 refine⟨Z,IQ,bB fun f=>ac (funext fun x => ?_)⟩;obtain⟨⟨Mf,Gs⟩,⟨Nf,Js⟩⟩:=f.2;obtain⟨⟨Mg,QA⟩,_⟩:=(kF g hg f).2;let kW:=aa x j 0
 let mx:=(an:ld (jF n)).sup fun i=>ke K o (x i)
 let Bs:kK:=max (lf K o S+mx) (max (lf K o C⁻¹+Mf) mx)
 let yw:kK:=max Mg (max (1 + |jU K α|).toNat (Bs + |jU K α|.toNat))
 let Dc:kK:=max ((yw:jP)-jU K α+1).toNat
  (max ((kF g hg f).2.2.choose) (max mx (max (lf K o S+yw) (lf K o C⁻¹+Mf))))
 let MD:kK:=max Nf (max (lf K o R+Mf) (max (lf K o C⁻¹+max yw mx) (lf K o ((jL (nw j*g))⁻¹)+mx)))
 change (nN j (kF g hg f)).1 x=Z*(kF (nw j*g) rX f).1 x;rw[nJ,oU];have TP:pm K o jK _ (ka 1 j (kF g hg f) x)=kC K o jK yw Dc (fun t=>O (x j*t)*(kF g hg f).1 (aa x j t)):=by
  refine (oS K o jK _ yw Dc
    (fun t ht=>by
      rw[QA (aa x j t) ⟨j,by
        rw[ax];exact fun hm=>ht (jG K o jK (by have:Mg<=yw:=lH _ _;omega) hm)⟩,jV])
    (fun a b nO=>by
      rw[(kF g hg f).2.2.choose_spec (aa x j a) (aa x j b) fun i=>by
        have Tb:(kF g hg f).2.2.choose<=Dc:=nA (lH _ _) (lh _ _);by_cases kc:i=j
        · subst kc;simp only[ax];exact lR K o jK (by omega) nO
        · simp only[aY kc,lX];exact (jA K o _).zero_mem]
      simp only[jT];congr 1
      have MV:x j∈jA K o (-(Dc:jP)):=jG K o jK (by
        have:ke K o (x j)<=mx :=
          b7 (f:=fun i=>ke K o (x i)) (ae j)
        omega) (j0 K o jK (x j))
      exact lv _ _ (by rw[<-lL];simpa using jQ K o jK MV nO))).trans
    (l1 K o jK yw Dc fun t _ => by simp only[jT])
 have PK:∀ t∈jA K o (-(yw:jP)),(kF g hg f).1 (aa x j t)=ma dC*l4 K o jK n Mf MD (fun y=>O (kG g (aa x j t) y)*f.1 y):=fun t ht=>by
    rw[oU]
    congr 1;refine qo K o jK _ Mf MD
      (fun y hy=>by rw[Gs y hy,jV])
      (fun mE mi hy=>by
        by_cases ys:∀ i,mE i∈jA K o (-(Mf:jP))
        · have JP:∀ i,mi i∈jA K o (-(Mf:jP)):=fun i=>by
            simpa using (jA K o (-(Mf:jP))).sub_mem (ys i) (jG K o jK (by omega) (hy i))
          rw[Js mE mi fun i=>jG K o jK (by omega) (hy i)];congr 1;refine lv _ _ ?_;have hd:kG g (aa x j t) mE-kG g (aa x j t) mi = -jD (aa x j t) ((C⁻¹)ᵀ.mulVec (mE-mi))+(2:K)⁻¹*(jD mE (R.mulVec mE)-jD mi (R.mulVec mi)):=by simp only[kG,dI,o9];have _ := h2;field_simp;ring
          rw[hd];refine (jA K o 0).add_mem ((jA K o 0).neg_mem ?_) ?_
          · refine lp K o _ _ _ fun i _ => ?_
            have Q0:aa x j t i∈jA K o (-((max yw mx:kK):jP)):=by
              by_cases kc:i=j
              · subst kc;simpa using jG K o jK (by omega) ht
              · simp only[aY kc]
                exact jG K o jK (by
                 have:ke K o (x i)<=mx :=
                  b7 (f:=fun r=>ke K o (x r)) (ae i)
                 omega) (j0 K o jK (x i))
            exact jG K o jK (by omega) (jQ K o jK Q0
              (la K o jK (fun a b=>kj K o jK C⁻¹ b a) hy i))
          · exact jG K o jK (by omega) (jQ K o jK mI
              (l0 K o jK (kj K o jK R) ys JP hy))
        · push Not at ys;obtain⟨i,hi⟩:=ys
          have Bx:mi i∉jA K o (-(Mf:jP)):=fun h=>hi (by
            simpa using (jA K o (-(Mf:jP))).add_mem (jG K o jK (by omega) (hy i)) h)
          rw[Gs mE ⟨i,hi⟩,Gs mi ⟨i,Bx⟩,jV,jV])
 let R':=(jL (nw j*g))⁻¹*kx (nw j*g)
 let xd:=max MD (lf K o R'+Mf)
 have LZ : ∀ t∈jA K o (-(yw:jP)),(kF g hg f).1 (aa x j t)=ma dC*l4 K o jK n Mf xd (fun y=>O (kG g (aa x j t) y)*f.1 y):=fun t ht=>(PK t ht).trans (jI (ma dC * ·) (og K o jK n Mf (lH MD _) (by
      intro mE mi hy;by_cases ys:∀ i,mE i∈jA K o (-(Mf:jP))
      · have JP:∀ i,mi i∈jA K o (-(Mf:jP)):=fun i=>by
          simpa using (jA K o (-(Mf:jP))).sub_mem (ys i) (jG K o jK (by omega) (hy i))
        rw[Js mE mi fun i=>jG K o jK (by omega) (hy i)];congr 1;refine lv _ _ ?_;have hd:kG g (aa x j t) mE-kG g (aa x j t) mi = -jD (aa x j t) ((C⁻¹)ᵀ.mulVec (mE-mi))+(2:K)⁻¹*(jD mE (R.mulVec mE)-jD mi (R.mulVec mi)):=by simp only[kG,dI,o9];have _ := h2;field_simp;ring
        rw[hd];refine (jA K o 0).add_mem ((jA K o 0).neg_mem ?_) ?_
        · refine lp K o _ _ _ fun i _ => ?_
          have Q0:aa x j t i∈jA K o (-((max yw mx:kK):jP)):=by
            by_cases kc:i=j
            · subst kc;simpa using jG K o jK (by omega) ht
            · simp only[aY kc]
              exact jG K o jK (by
                have:ke K o (x i)<=mx :=
                 b7 (f:=fun r=>ke K o (x r)) (ae i)
                omega) (j0 K o jK (x i))
          exact jG K o jK (by omega) (jQ K o jK Q0
            (la K o jK (fun a b=>kj K o jK C⁻¹ b a) hy i))
        · exact jG K o jK (by omega) (jQ K o jK mI
            (l0 K o jK (kj K o jK R) ys JP hy))
      · push Not at ys;obtain⟨i,hi⟩:=ys
        have Bx:mi i∉jA K o (-(Mf:jP)):=fun h=>hi (by
          simpa using (jA K o (-(Mf:jP))).add_mem (jG K o jK (by omega) (hy i)) h)
        rw[Gs mE ⟨i,hi⟩,Gs mi ⟨i,Bx⟩,jV,jV])).symm)
 have hR1:qz K o jK _ (ko (nw j*g) f x)=l4 K o jK n Mf xd (fun y=>O (kG (nw j*g) x y)*f.1 y):=qo K o jK _ Mf xd
    (fun y hy=>by rw[Gs y hy,jV])
    (fun mE mi hy=>by
      by_cases ys:∀ i,mE i∈jA K o (-(Mf:jP))
      · have JP:∀ i,mi i∈jA K o (-(Mf:jP)):=fun i=>by
          simpa using (jA K o (-(Mf:jP))).sub_mem (ys i) (jG K o jK (by omega) (hy i))
        rw[Js mE mi fun i=>jG K o jK (by omega) (hy i)];congr 1;refine lv _ _ ?_;have hd:kG (nw j*g) x mE-kG (nw j*g) x mi = -jD x (((jL (nw j*g))⁻¹)ᵀ.mulVec (mE-mi))+(2:K)⁻¹*(jD mE (R'.mulVec mE)-jD mi (R'.mulVec mi)):=by simp only[kG,dI,o9];have _ := h2;field_simp;ring
        rw[hd];refine (jA K o 0).add_mem ((jA K o 0).neg_mem ?_) ?_
        · refine lp K o _ _ _ fun i _ => ?_
          have JQ:x i∈jA K o (-(mx:jP)):=jG K o jK (by
            have:ke K o (x i)<=mx :=
              b7 (f:=fun r=>ke K o (x r)) (ae i)
            omega) (j0 K o jK (x i))
          exact jG K o jK (by
            have h1:lf K o (jL (nw j*g))⁻¹+mx<=MD:=nA (lh _ _) (nA (lh _ _) (lh _ _));have h2:MD<=xd:=lH _ _;have h3:0 <= -(mx:jP)+(-(lf K o (jL (nw j*g))⁻¹:jP)+(xd:jP)):=by omega
            exact h3) (jQ K o jK JQ
            (la K o jK (fun a b=>kj K o jK _ b a) hy i))
        · exact jG K o jK (by omega) (jQ K o jK mI
            (l0 K o jK (kj K o jK R') ys JP hy))
      · push Not at ys;obtain⟨i,hi⟩:=ys
        have Bx:mi i∉jA K o (-(Mf:jP)):=fun h=>hi (by
          simpa using (jA K o (-(Mf:jP))).add_mem (jG K o jK (by omega) (hy i)) h)
        rw[Gs mE ⟨i,hi⟩,Gs mi ⟨i,Bx⟩,jV,jV])
 have NI:∀ y:jF n->K,(∀ i,y i∈jA K o (-(Mf:jP)))->kC K o jK yw Dc (fun t=>O (x j*t)*O (kG g (aa x j t) y))=(pc K)^(jU K α)*lg K o jK O α*O (kG (nw j*g) x y):=fun y hy=>by
  obtain⟨SX,SW⟩:=DE x y;let β:=(S.mulVec kW) j-((C⁻¹)ᵀ.mulVec y) j+x j
  have MO:β∈jA K o (-(Bs:jP)):=by
    have MW:∀ i,kW i∈jA K o (-(mx:jP)):=fun i=>by
      by_cases kc:i=j
      · subst kc;simp[kW,(jA K o _).zero_mem]
      · simp only[kW,aY kc]
        exact jG K o jK (by
          have:ke K o (x i)<=mx :=
            b7 (f:=fun r=>ke K o (x r)) (ae i)
          omega) (j0 K o jK (x i))
    have b1:(S.mulVec kW) j∈jA K o (-(Bs:jP)):=jG K o jK (by omega)
      (la K o jK (kj K o jK S) MW j)
    have b2:((C⁻¹)ᵀ.mulVec y) j∈jA K o (-(Bs:jP)):=jG K o jK (by omega)
      (la K o jK (fun a b=>kj K o jK C⁻¹ b a) hy j)
    have b3:x j∈jA K o (-(Bs:jP)):=jG K o jK (by
      have:ke K o (x j)<=mx :=
        b7 (f:=fun r=>ke K o (x r)) (ae j)
      omega) (j0 K o jK (x j))
    exact (jA K o _).add_mem ((jA K o _).sub_mem b1 b2) b3
  have Da : -((α:K)⁻¹ * β)∈jA K o (-(yw:jP)):=by
    refine (jA K o _).neg_mem (jG K o jK (show -(yw:jP) <= -(Bs:jP)+jU K α⁻¹ by
      have h1:Bs + |jU K α|.toNat<=yw:=nA (lh _ _) (lh _ _);have h2:=Mj (jU K α);have h3:=le_abs_self (jU K α);rw[oC K];omega) ?_)
    exact (l2 K o jK α⁻¹ (-(Bs:jP)) β).mpr MO
  have BJ:∀ t:K,O (x j*t)*O (kG g (aa x j t) y)=O (kG g kW y)*O ((2:K)⁻¹*(α:K)*t^2+β*t):=fun t=>by rw[<-kb,SX t,kb,kq]
  simp only[BJ,nX]
  rw[sZ K kf o jK oX kb mO kn n8 lw α β yw Dc
    (by omega) Da (by omega)]
  calc O (kG g kW y) *
        (O (-(2:K)⁻¹*(α:K)⁻¹ * β ^ 2)*(pc K)^jU K α*lg K o jK O α)
      = (pc K)^jU K α*lg K o jK O α*(O (-(2:K)⁻¹*(α:K)⁻¹ * β ^ 2)*O (kG g kW y)):=by ring
    _ = (pc K)^jU K α*lg K o jK O α*O (kG (nw j*g) x y):=by rw[<-kb,SW]
 rw[TP,hR1,<-jC Z,<-Iq];refine (l1 K o jK yw Dc fun t ht=>by rw[LZ t ht]).trans ?_;have ⟨hft,_⟩:=kJ K o jK (show (-(yw:jP))<=(Dc:jP) by omega);have ⟨hfy,_⟩:=kJ K o jK (show (-(Mf:jP))<=(xd:jP) by omega);let _:ll (kg K o (-(yw:jP)) (Dc:jP)):=ar _
 let _:ll (kg K o (-(Mf:jP)) (xd:jP)):=ar _
 let qNt:=((ay 𝓀[K]:jE)⁻¹)^Dc
 let qNy:=((ay 𝓀[K]:jE)⁻¹)^(n*xd)
 calc kC K o jK yw Dc (fun t=>O (x j*t)*(ma dC *
         l4 K o jK n Mf xd (fun y=>O (kG g (aa x j t) y)*f.1 y)))
     = ma dC*qNy * ∑ cy:jF n->kg K o (-(Mf:jP)) (xd:jP),f.1 (fun i=>(ab (cy i)).1)*kC K o jK yw Dc (fun t=>O (x j*t)*O (kG g (aa x j t) (fun i=>(ab (cy i)).1))):=by
       dsimp only[kC,l4,qNt,qNy];simp only[aS];rw[c9];exact aj rfl fun cy _ => aj rfl fun ct _ => by ring
   _ = ma dC*(pc K)^jU K α*lg K o jK O α*l4 K o jK n Mf xd (fun y=>O (kG (nw j*g) x y)*f.1 y):=by
       have hs:∀ cy:jF n->kg K o (-(Mf:jP)) (xd:jP),kC K o jK yw Dc (fun t=>O (x j*t)*O (kG g (aa x j t) (fun i=>(ab (cy i)).1)))=(pc K)^jU K α*lg K o jK O α*O (kG (nw j*g) x (fun i=>(ab (cy i)).1)):=fun cy=>NI _ fun i=>(ab (cy i)).2;simp only[hs,l4];change ma dC*qNy * ∑ cy,f.1 _ * ((pc K)^jU K α*lg K o jK O α*O _)=ma dC*(pc K)^jU K α*lg K o jK O α*(qNy * ∑ cy,O _ * f.1 _);simp only[aS];exact aj rfl fun cy _ => by ring
lemma wZ {n:kK}
   (h2:(2:K)≠0) (o:Kˣ) (jK:jU K o=1)
   (O:K->jE) (oX:O 0=1) (kb:∀ x y,O (x+y)=O x*O y)
   (lv:∀ a b,a-b∈jA K o 0 -> O a=O b) :
   let _:k6 (SB K o n):=kS K o jK n
   let _:pa jE (SB K o n):=ml K o jK n
   let qB:jE:=nd K o O
   let ma:Kˣ->jE:=fun d=>(if Odd (jU K d) then qB else 1)*(pc K)^(jU K d)
   let kG:Sp n K->(jF n->K)->(jF n->K)->K:=fun g x y =>
    let C:=jL g
    (2:K)⁻¹*(jD x ((kL g*C⁻¹).mulVec x)-2*jD x ((C⁻¹)ᵀ.mulVec y)+jD y ((C⁻¹*kx g).mulVec y))
   ∀(ka:∀(s:K) (j:jF n) (f:SB K o n) (x:jF n->K),qH K o (fun t=>O (s*x j*t)*f.1 (aa x j t)))
    (nN:jF n->(SB K o n ≃ₗ[jE] SB K o n))
    (_:∀ j f x,(nN j f).1 x=pm K o jK _ (ka 1 j f x))
    (ko:∀(g:Sp n K) (f:SB K o n) (x:jF n->K),wK K o n (fun y=>O (kG g x y)*f.1 y))
    (kF:∀ g,g∈j4 n K->(SB K o n →ₗ[jE] SB K o n))
    (_:∀ g hg f x,(kF g hg f).1 x =
     ma (ag (jL g).det (isUnit_iff_ne_zero.mp hg))*qz K o jK _ (ko g f x)),
    let os:SB K o n ≃ₗ[jE] SB K o n:=((bw n).map nN).prod
    ∃ Z:jE,(Z=1\/Z = -1)/\os.toLinearMap=Z • kF ls kA:=by
 intro _ _ qB ma kG ka nN nJ ko kF oU os
 have pT:∀(l:oe (jF n)),l.Nodup -> ∀(f:SB K o n) (x:jF n->K),(((l.map nN).prod) f).1 x=l4 K o jK l.length f.2.1.choose
         (max f.2.2.choose ((an:ld (jF n)).sup fun i=>ke K o (x i)))
         (fun t=>O (∑ r:jF l.length,x (l.get r)*t r)*f.1 (fun i=>if h:i∈l then t ⟨l.idxOf i,aE h⟩ else x i)):=by
   intro l;induction l with
   | nil =>
    intro _ f x;let N0:=max f.2.2.choose ((an:ld (jF n)).sup fun i=>ke K o (x i))
    have ⟨SE,_⟩:=kJ K o jK (show (-(f.2.1.choose:jP))<=(N0:jP) by omega);let _ := ar (kg K o (-(f.2.1.choose:jP)) (N0:jP))
    change f.1 x=l4 K o jK 0 f.2.1.choose N0 _;simp only[l4,ky,pE,jT,fz,gS,dT,↓reduceDIte]
    suffices hz:∀ z:K,z=0->f.1 x=O z*f.1 x from
     hz _ (aL fun r _ => Fin.elim0 r)
    rintro _ rfl;rw[oX,jT]
   | cons j l ih =>
    intro DI f x;obtain⟨hj,yF⟩:=dd.mp DI;let g1:SB K o n:=(l.map nN).prod f
    let M:=max f.2.1.choose g1.2.1.choose
    let mx:=(an:ld (jF n)).sup fun i=>ke K o (x i)
    let N:=max (max f.2.2.choose g1.2.2.choose) mx
    let N0:=max f.2.2.choose mx
    change (nN j g1).1 x = _;rw[nJ];change pm K o jK _ (ka 1 j g1 x)=l4 K o jK (l.length+1) f.2.1.choose N0 _
    have MV:x j∈jA K o (-(N:jP)):=jG K o jK (by
     have:ke K o (x j)<=mx :=
       b7 (f:=fun i=>ke K o (x i)) (ae j)
     omega) (j0 K o jK (x j))
    have Ek:=oS K o jK (ka 1 j g1 x) f.2.1.choose N
     (fun t ht=>by
       have hih:=ih yF f (aa x j t);change O _ * g1.1 (aa x j t)=0;rw[hih];dsimp only[l4];let Nx:=max f.2.2.choose ((an:ld (jF n)).sup fun i=>ke K o (aa x j t i))
       have hz:∀ c:jF l.length->kg K o (-(f.2.1.choose:jP)) (Nx:jP),f.1 (fun i=>if h:i∈l then (ab (c ⟨l.idxOf i,aE h⟩)).1
             else aa x j t i)=0:=fun c =>
         f.2.1.choose_spec _ ⟨j,by simpa[hj] using ht⟩
       have ⟨hfL',_⟩:=kJ K o jK (show (-(f.2.1.choose:jP))<=(Nx:jP) by omega);let _ := ar (kg K o (-(f.2.1.choose:jP)) (Nx:jP))
       have NC:(∑ c:jF l.length->kg K o (-(f.2.1.choose:jP)) (Nx:jP),O (∑ r:jF l.length,aa x j t (l.get r)*(ab (c r)).1)*f.1 (fun i=>if h:i∈l then (ab (c ⟨l.idxOf i,aE h⟩)).1
             else aa x j t i))=0 :=
         aL fun c _ => by rw[hz c,jV]
       change O _ * (_ * ∑ c:jF l.length->kg K o (-(f.2.1.choose:jP)) (Nx:jP),_)=0;rw[NC,jV,jV])
     (fun a b nO=>by
       rw[g1.2.2.choose_spec (aa x j a) (aa x j b) fun i=>by
         by_cases kc:i=j
         · subst kc;simp only[ax];exact lR K o jK (by omega) nO
         · simp only[aY kc,lX,vd]]
       simp only[jT];congr 1;exact lv _ _ (by rw[<-lL];simpa using jQ K o jK MV nO))
    rw[Ek]
    have sC:∀ t:K,g1.1 (aa x j t)=l4 K o jK l.length f.2.1.choose N (fun u=>O (∑ r:jF l.length,x (l.get r)*u r)*f.1 (fun i=>if h:i∈l then u ⟨l.idxOf i,aE h⟩
             else if i=j then t else x i)):=fun t=>by
     rw[ih yF f (aa x j t)];let Nt:=max f.2.2.choose ((an:ld (jF n)).sup fun i=>ke K o (aa x j t i))
     let Nmax:=max N Nt
     have Ej:∀ u:jF l.length->K,O (∑ r:jF l.length,aa x j t (l.get r)*u r)*f.1 (fun i=>if h:i∈l then u ⟨l.idxOf i,aE h⟩
             else aa x j t i) =
         O (∑ r:jF l.length,x (l.get r)*u r)*f.1 (fun i=>if h:i∈l then u ⟨l.idxOf i,aE h⟩
             else if i=j then t else x i):=fun u=>by
       congr 2
       · exact aj rfl fun r _ => by rw[aY (fun h:l.get r=j=>hj (h ▸ ji l r))]
       · exact jI f.1 (funext fun i=>by by_cases hi:i∈l<;>by_cases kc:i=j<;>simp[hi,kc])
     have Tf:∀(Q:kK),N0<=Q -> ∀ ln l9:jF l.length->K,(∀ r,ln r-l9 r∈jA K o (Q:jP)) -> O (∑ r:jF l.length,x (l.get r)*ln r)*f.1 (fun i=>if h:i∈l then ln ⟨l.idxOf i,aE h⟩
             else if i=j then t else x i) =
         O (∑ r:jF l.length,x (l.get r)*l9 r)*f.1 (fun i=>if h:i∈l then l9 ⟨l.idxOf i,aE h⟩
             else if i=j then t else x i):=fun Q hQ ln l9 hu=>by
       have BW:=f.2.2.choose_spec (fun i=>if h:i∈l then ln ⟨(l).idxOf i,aE h⟩ else if i=j then t else x i) (fun i=>if h:i∈l then l9 ⟨(l).idxOf i,aE h⟩ else if i=j then t else x i) fun i:jF n=>by
           by_cases hi:i∈l
           · rw[rp hi,rp hi];exact lR K o jK (by omega) (hu _)
           · rw[tm hi,tm hi,lX];exact vd _
       rw[BW];congr 1;refine lv _ _ ?_;rw[<-cc];refine lp K o _ _ _ fun r _ => ?_;rw[<-lL]
       have GJ:x (l.get r)∈jA K o (-(Q:jP)):=jG K o jK (by
         have:ke K o (x (l.get r))<=mx :=
           b7 (f:=fun i=>ke K o (x i)) (ae (l.get r))
         omega) (j0 K o jK _)
       simpa using jQ K o jK GJ (hu r)
     simp only[Ej]
     calc l4 K o jK l.length f.2.1.choose Nt _
         = l4 K o jK l.length f.2.1.choose Nmax _ :=
             (og K o jK l.length f.2.1.choose (lh N Nt)
               (fun ln l9 hu=>by
                 have BW:=f.2.2.choose_spec (fun i=>if h:i∈l then ln ⟨(l).idxOf i,aE h⟩ else if i=j then t else x i) (fun i=>if h:i∈l then l9 ⟨(l).idxOf i,aE h⟩ else if i=j then t else x i) fun i:jF n=>by
                     by_cases hi:i∈l
                     · rw[rp hi,rp hi];exact lR K o jK (by omega) (hu _)
                     · rw[tm hi,tm hi,lX];exact vd _
                 rw[BW];congr 1;refine lv _ _ ?_;rw[<-cc];refine lp K o _ _ _ fun r _ => ?_;rw[<-lL];have oN:l.get r≠j:=fun h=>hj (h ▸ ji l r);have sN:ke K o (x (l.get r))<=Nt:=by have hs:=b7 (f:=fun i:jF n=>ke K o (aa x j t i)) (ae (l.get r));simp only[aY oN] at hs;exact nA hs (lh _ _)
                 have GJ:x (l.get r)∈jA K o (-(Nt:jP)):=jG K o jK (by omega) (j0 K o jK _);simpa using jQ K o jK GJ (hu r))).symm
       _ = l4 K o jK l.length f.2.1.choose N _ :=
             og K o jK l.length f.2.1.choose (lH N Nt) (Tf N (by omega))
    symm
    rw[<-og K o jK (l.length+1) f.2.1.choose (show N0<=N by omega) (by
     intro ln l9 hu;have BW:=f.2.2.choose_spec (fun i=>if h:i∈j :: l then ln ⟨(j :: l).idxOf i,aE h⟩ else x i) (fun i=>if h:i∈j :: l then l9 ⟨(j :: l).idxOf i,aE h⟩ else x i) fun i:jF n=>by
         by_cases hi:i∈j :: l
         · rw[rp hi,rp hi];exact lR K o jK (by omega) (hu _)
         · rw[tm hi,tm hi,lX];exact vd _
     rw[BW];congr 1;refine lv _ _ ?_;rw[<-cc];refine lp K o _ _ _ fun r _ => ?_;rw[<-lL]
     have GJ:x ((j :: l).get r)∈jA K o (-(N0:jP)):=jG K o jK (by
       have:ke K o (x ((j :: l).get r))<=mx :=
         b7 (f:=fun i=>ke K o (x i)) (ae _)
       omega) (j0 K o jK _)
     simpa using jQ K o jK GJ (hu r))]
    rw[rz K o jK (0:jF (l.length+1)) f.2.1.choose N];have ⟨Qn,_⟩:=kJ K o jK (show (-(f.2.1.choose:jP))<=(N:jP) by omega);let Bf:=kg K o (-(f.2.1.choose:jP)) (N:jP)
    let _:ll Bf:=ar Bf
    simp only[jT,sC,kC,l4,ii];change _ = ((ay 𝓀[K]:jE)⁻¹)^N * ∑ ct:Bf,O (x j*(ab ct).1)*(((ay 𝓀[K]:jE)⁻¹)^(l.length*N) * ∑ cu:jF l.length -> Bf,_)
    let zK:({ r:jF (l.length+1) // r≠0} -> Bf) ≃ (jF l.length -> Bf) :=
     { toFun:=fun c r=>c ⟨r.succ,b8 r⟩
       invFun:=fun c r=>c (r.1.pred r.2)
       left_inv:=fun c=>funext fun ⟨r,hr⟩=>by simp[Fin.succ_pred]
       right_inv:=fun c=>funext fun r=>by simp[Fin.pred_succ]}
    have yc:∀ ct:Bf,(∑ c:jF l.length -> Bf,O (∑ r:jF l.length,x (l.get r)*(ab (c r)).1)*f.1 (fun i=>if h:i∈l then (ab (c ⟨l.idxOf i,aE h⟩)).1 else if i=j then (ab ct).1 else x i)) = ∑ cu:{ r:jF (l.length+1) // r≠0} -> Bf,O (∑ r:jF l.length,x (l.get r)*(ab (zK cu r)).1)*f.1 (fun i=>if h:i∈l then (ab (zK cu ⟨l.idxOf i,aE h⟩)).1 else if i=j then (ab ct).1 else x i):=fun ct=>(cO zK _).symm;simp_rw[yc,aS];rw[c9];refine aj rfl fun ct _ => aj rfl fun cu _ => ?_
    have zu:O (∑ r:jF (l.length+1),x ((j :: l).get r)*(if h:r=0 then (ab ct).1 else (ab (cu ⟨r,h⟩)).1)) =
       O (x j*(ab ct).1)*O (∑ r:jF l.length,x (l.get r)*(ab (zK cu r)).1):=by
     rw[iI,kb];simp[zK]
    have td:f.1 (fun i=>if h:i∈j :: l then (if h0:(⟨(j :: l).idxOf i,aE h⟩:jF (l.length+1))=0
         then (ab ct).1
         else (ab (cu ⟨_,h0⟩)).1) else x i) =
       f.1 (fun i=>if h:i∈l then (ab (zK cu ⟨l.idxOf i,aE h⟩)).1
         else if i=j then (ab ct).1 else x i):=by
     refine jI f.1 (funext fun i => ?_);by_cases kc:i=j
     · subst kc;simp[hj,List.idxOf_cons_self]
     · have Sx:(j :: l).idxOf i=l.idxOf i+1:=List.idxOf_cons_ne l (bA kc)
       by_cases Ql:i∈l
       · have o0:i∈j :: l:=bM j Ql
         have DH:(⟨(j :: l).idxOf i,aE o0⟩:jF (l.length+1))≠0:=by intro h;have:(j :: l).idxOf i=0:=jI jm h;omega
         simp only[o0,Ql,↓reduceDIte,DH,zK];congr 3;ext;simp[Sx]
       · have hnm:i∉j :: l:=fun h=>(dj.mp h).elim kc Ql
         simp[hnm,Ql,kc]
    dsimp only[Bf] at zu td ⊢;set P1:=O (∑ r:jF (l.length+1),x ((j :: l).get r)*(if h:r=0 then (ab ct).1 else (ab (cu ⟨r,h⟩)).1));set P2:=O (x j*(ab ct).1);set P3:=O (∑ r:jF l.length,x (l.get r)*(ab (zK cu r)).1)
    set F1:=f.1 (fun i=>if h:i∈j :: l then (if h0:(⟨(j :: l).idxOf i,aE h⟩:jF (l.length+1))=0
       then (ab ct).1 else (ab (cu ⟨_,h0⟩)).1) else x i)
    set F2:=f.1 (fun i=>if h:i∈l then (ab (zK cu ⟨l.idxOf i,aE h⟩)).1
     else if i=j then (ab ct).1 else x i)
    change (ay 𝓀[K]:jE)⁻¹ ^ (l.length*N)*((ay 𝓀[K]:jE)⁻¹ ^ N*(P1*F1))=(ay 𝓀[K]:jE)⁻¹ ^ N*(P2*((ay 𝓀[K]:jE)⁻¹ ^ (l.length*N)*(P3*F2)));rw[zu,td];ring
 refine⟨1,cq rfl,bB fun f=>ac (funext fun x => ?_)⟩;simp only[nz];have h1:=pT (bw n) (ds n) f x;change (((bw n).map nN).prod f).1 x=(kF ls kA f).1 x;rw[oU]
 have Pr:ma (ag (jL (ls (K:=K) (n:=n))).det
    (isUnit_iff_ne_zero.mp kA))=1:=by
   have Aq:jU K (ag (jL (ls (K:=K) (n:=n))).det
     (isUnit_iff_ne_zero.mp kA))=0:=by
    apply (kM K _).mp;change jB K ((-1:j7 (jF n) (jF n) K).det)=1;rw[dp,c5,jW];rcases yL K (bl (jF n)) with h | h<;>(rw[h];simp)
   simp[ma,Aq]
 have I1:∀ y:jF n->K,kG ls x y=jD x y:=fun y=>by have hC:jL (ls (K:=K) (n:=n)) = -1:=rfl;have hA:kL (ls (K:=K) (n:=n))=0:=rfl;have hD:kx (ls (K:=K) (n:=n))=0:=rfl;have xy:(-1:j7 (jF n) (jF n) K)⁻¹ = -1:=d5 (by simp);simp[kG,hA,hC,hD,xy,fF,dotProduct_neg,<-jC,lZ h2]
 let N0:=max f.2.2.choose ((an:ld (jF n)).sup fun i=>ke K o (x i))
 rw[Pr,jT,h1,qo K o jK (ko ls f x) f.2.1.choose N0
   (fun y hy=>by rw[f.2.1.choose_spec y hy,jV])
   (fun mE mi hy=>by
    rw[f.2.2.choose_spec mE mi fun i=>jG K o jK (by omega) (hy i)];congr 1;simp only[I1];refine lv _ _ ?_;rw[<-o9];refine lp K o _ _ _ fun i _ => ?_
    have JQ:x i∈jA K o (-(N0:jP)):=jG K o jK (by
     have:ke K o (x i)<=(an:ld (jF n)).sup fun r=>ke K o (x r) :=
       b7 (f:=fun r=>ke K o (x r)) (ae i)
     omega) (j0 K o jK (x i))
    simpa using jQ K o jK JQ (hy i))]
 have KP:(bw n).length=n:=List.length_finRange;have ⟨Qn,_⟩:=kJ K o jK (show (-(f.2.1.choose:jP))<=(N0:jP) by omega);let Bf:=kg K o (-(f.2.1.choose:jP)) (N0:jP)
 let _:ll Bf:=ar Bf
 simp only[l4,I1];change ((ay 𝓀[K]:jE)⁻¹)^((bw n).length*N0) * _ = ((ay 𝓀[K]:jE)⁻¹)^(n*N0) * _;have Oh:(bw n).length*N0=n*N0:=by rw[KP]
 rw[Oh];congr 1;let eF:(jF (bw n).length -> Bf) ≃ (jF n -> Bf):=Equiv.arrowCongr (finCongr KP) (Equiv.refl Bf)
 rw[<-cO eF];refine aj rfl fun c _ => ?_;congr 1
 · congr 1;simp only[jD]
   rw[<-cO (finCongr KP)];refine aj rfl fun r _ => ?_;simp[eF,finCongr]
 · exact jI f.1 (funext fun i=>by simp[ee,eF,finCongr,List.idxOf_finRange];rfl)
lemma yA {n:kK} (kf:2 < jY K)
  (h2:(2:K)≠0) (_:jU K (ag (2:K) h2)=0)
  (o:Kˣ) (jK:jU K o=1) (mI:(2:K)⁻¹∈jA K o 0)
  (O:K->jE) (oX:O 0=1) (kb:∀ x y,O (x+y)=O x*O y)
  (mO:∀ x,star (O x)=O (-x))
  (kn:∀ x,jB K x<=1 -> O x=1) (n8:O ((o⁻¹:Kˣ):K)≠1)
  (lw:∀ x,¬jB K x<=1 -> ∃ y,jB K y<=1/\O (x*y)≠1)
  (lv:∀ a b,a-b∈jA K o 0 -> O a=O b) :
  let _:k6 (SB K o n):=kS K o jK n
  let _:pa jE (SB K o n):=ml K o jK n
  let lD:=SB K o n ≃ₗ[jE] SB K o n
  ∀(qL:lB n K->lD)
   (uC:∀ B f x,(qL B f).1 x=O ((2:K)⁻¹*jD x (B.1.mulVec x))*f.1 x)
   (ka:∀(s:K) (j:jF n) (f:SB K o n) (x:jF n->K),qH K o (fun t=>O (s*x j*t)*f.1 (aa x j t)))
   (nN:jF n->lD)
   (nJ:∀ j f x,(nN j f).1 x=pm K o jK _ (ka 1 j f x))
   (ol:∀ j f x,((nN j)⁻¹ f).1 x=pm K o jK _ (ka (-1) j f x)),
   let t7:jF n->K->lD:=fun j x=>qL ⟨x•jR j,by rw[aG,kk]⟩
   let Bg:jF n->K->lD:=fun j y=>nN j*t7 j (-y)*(nN j)⁻¹
   let Cr:jF n->Kˣ->lD:=fun j a=>t7 j a*Bg j (-(a:K)⁻¹)*t7 j a
   let hW:jF n->Kˣ->lD:=fun j a=>Cr j a*(nN j)⁻¹
   ∀(j:jF n) (a:Kˣ) (f:SB K o n) (x:jF n->K),(hW j a f).1 x=(pc K)^(-jU K a)*lg K o jK O a⁻¹*f.1 (aa x j ((a:K)*x j)):=by
 intro _ _ lD qL uC ka nN nJ ol t7 Bg Cr hW j a f x;suffices hww:∀ g:SB K o n,(Cr j a g).1 x=(pc K)^(-jU K a)*lg K o jK O a⁻¹*(nN j g).1 (aa x j ((a:K)*x j)) by change (Cr j a ((nN j)⁻¹ f)).1 x = _;rw[hww];have JS:nN j ((nN j)⁻¹ f)=f:=(nN j).apply_symm_apply f;rw[JS]
 intro g;let o6:SB K o n:=t7 j (a:K) g
 let pK:SB K o n:=(nN j)⁻¹ o6
 let Ed:SB K o n:=t7 j ((a:K)⁻¹) pK
 have OV:(Cr j a g).1 x=O ((2:K)⁻¹*(a:K)*(x j)^2)*(nN j Ed).1 x:=by
  change (t7 j (a:K) (nN j (t7 j (- -(a:K)⁻¹) pK))).1 x = _;rw[mF];have N9:=uC ⟨(a:K)•jR j,by rw[aG,kk]⟩ (nN j Ed) x
  rw[show (t7 j (a:K) (nN j (t7 j (a:K)⁻¹ pK))).1 x =
   O ((2:K)⁻¹*jD x (((a:K)•jR j).mulVec x))*(nN j Ed).1 x from N9]
  congr 2;rw[jD,ap j (fun r _ hr=>by simp[bb,jD,jR,hr.symm]) (by simp)];simp only[bb,jD,bs,mJ];rw[ap j (fun r _ hr=>by simp[jR,hr.symm]) (by simp)];simp only[jR,ah,wP,↓reduceIte,jW];ring
 rw[OV];obtain⟨⟨lq,A3⟩,⟨oy,Go⟩⟩:=o6.2;obtain⟨⟨P5,PI⟩,⟨P4,PF⟩⟩:=Ed.2;let Bs:=max (ke K o (x j)) lq
 obtain⟨Mu,hMu1,hMu2,hMu3,TI⟩:∃ Mu:kK,P5<=Mu/\oy<=Mu/\(1 + |jU K a⁻¹|).toNat<=Mu/\Bs + |jU K a⁻¹|.toNat<=Mu:=⟨max P5 (max oy (max (1 + |jU K a⁻¹|).toNat (Bs + |jU K a⁻¹|.toNat))),lH _ _,(lH _ _).trans (lh _ _),(lH _ _).trans ((lh _ _).trans (lh _ _)),(lh _ _).trans ((lh _ _).trans (lh _ _))⟩;obtain⟨Nu,hNu1,hNu2,hNu3,hNu4,TG,TF,TE,TD⟩:∃ Nu:kK,P4<=Nu/\lq<=Nu/\ke K o (x j)<=Nu/\((Mu:jP)-jU K a⁻¹+1).toNat<=Nu/\ke K o ((a:K)*x j)<=Nu/\Mu<=Nu/\oy<=Nu/\lq + |jU K a|.toNat<=Nu:=⟨max (max (max P4 lq) (max (ke K o (x j)) ((Mu:jP)-jU K a⁻¹+1).toNat)) (max (max (ke K o ((a:K)*x j)) Mu) (max oy (lq + |jU K a|.toNat))),by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
 have hL:(nN j Ed).1 x=kC K o jK Mu Nu
   (fun u=>O (x j*u)*(O ((2:K)⁻¹*(a:K)⁻¹*u^2)*kC K o jK lq Nu (fun v=>O (-u*v)*o6.1 (aa x j v)))):=by
  rw[nJ]
  refine (oS K o jK _ Mu Nu
   (fun u hu=>by rw[PI (aa x j u) ⟨j,by rw[ax];exact fun h=>hu (m9 K o jK (by omega) h)⟩,jV])
   (fun ln l9 hu=>by
    rw[PF (aa x j _) (aa x j _) fun i=>by
      by_cases kc:i=j
      · subst kc;simp only[ax];exact lR K o jK (by omega) hu
      · simp only[aY kc,lX,vd]]
    simp only[jT];congr 1;have MV:x j∈jA K o (-(Nu:jP)):=jG K o jK (by omega) (j0 K o jK (x j));exact lv _ _ (by rw[<-lL];simpa using jQ K o jK MV hu))).trans
   (l1 K o jK Mu Nu fun u hu => ?_)
  simp only[jT];congr 1;have E8:jD (aa x j u) (((a:K)⁻¹ • jR j).mulVec (aa x j u))=(a:K)⁻¹*u^2:=by rw[jD,ap j (fun r _ hr=>by simp[bb,jD,jR,hr.symm]) (by simp)];simp only[bb,jD,bs,mJ];rw[ap j (fun r _ hr=>by simp[jR,hr.symm]) (by simp)];simp only[jR,ah,wP,↓reduceIte,jW];(try simp only[ax]);ring
  have hn3:Ed.1 (aa x j u)=O ((2:K)⁻¹*jD (aa x j u) (((a:K)⁻¹ • jR j).mulVec (aa x j u)))*pK.1 (aa x j u):=uC ⟨(a:K)⁻¹ • jR j,by rw[aG,kk]⟩ pK (aa x j u);have IU:pK.1 (aa x j u)=pm K o jK _ (ka (-1) j o6 (aa x j u)):=ol j o6 (aa x j u);rw[hn3,IU];rw[E8,<-jC];congr 1
  refine (oS K o jK _ lq Nu
   (fun v hv=>by rw[A3 _ ⟨j,by simpa using hv⟩,jV])
   (fun qy qj hv=>by
    simp only[cj];rw[Go (aa x j qy) (aa x j qj) fun i=>by
      by_cases kc:i=j
      · subst kc;simp only[ax];exact lR K o jK (by omega) hv
      · simp only[aY kc,lX,vd]]
    simp only[ax,zU];congr 1;have Rk:-u∈jA K o (-(Nu:jP)):=(jA K o (-(Nu:jP))).neg_mem (m9 K o jK TF hu);exact lv _ _ (by rw[<-lL];simpa using jQ K o jK Rk hv))).trans
   (l1 K o jK lq Nu fun v _ => by simp[cj])
 have NJ:∀ v∈jA K o (-(lq:jP)),kC K o jK Mu Nu (fun u=>O ((2:K)⁻¹*((a⁻¹:Kˣ):K)*u^2+(x j-v)*u))=O (-(2:K)⁻¹*(a:K)*(x j-v)^2)*(pc K)^(-jU K a)*lg K o jK O a⁻¹:=fun v hv=>by
   have QX:x j-v∈jA K o (-(Bs:jP)):=(jA K o _).sub_mem
    (jG K o jK (by omega) (j0 K o jK (x j)))
    (jG K o jK (by omega) hv)
   have TH : -(((a⁻¹:Kˣ):K)⁻¹*(x j-v))∈jA K o (-(Mu:jP)):=by
    simp only[al,ny];refine (jA K o _).neg_mem (jG K o jK (show -(Mu:jP) <= -(Bs:jP)+jU K a by
      have sN:Bs + |jU K a⁻¹|.toNat<=Mu:=TI;have wD:=Mj (jU K a⁻¹);have Ur:-jU K a <= |jU K a⁻¹| := by rw[oC K,abs_neg];exact neg_le_abs (jU K a)
      omega)
      ((l2 K o jK a (-(Bs:jP)) (x j-v)).mpr QX))
   simpa[oC K] using
    sZ K kf o jK oX kb mO kn n8 lw
      a⁻¹ (x j-v) Mu Nu (by omega) TH (by omega)
 have hR:(nN j g).1 (aa x j ((a:K)*x j))=kC K o jK lq Nu (fun v=>O ((a:K)*x j*v)*g.1 (aa x j v)):=by
  have x5:∀ v:K,g.1 (aa x j v)=O (-(2:K)⁻¹*(a:K)*v^2)*o6.1 (aa x j v):=fun v=>by
   have N9:o6.1 (aa x j v)=O ((2:K)⁻¹*jD (aa x j v) (((a:K)•jR j).mulVec (aa x j v)))*g.1 (aa x j v):=uC ⟨(a:K)•jR j,by rw[aG,kk]⟩ g (aa x j v);rw[N9,<-jC,<-kb]
   have:-(2:K)⁻¹*(a:K)*v^2+(2:K)⁻¹*jD (aa x j v) (((a:K)•jR j).mulVec (aa x j v))=0:=by rw[jD,ap j (fun r _ hr=>by simp[bb,jD,jR,hr.symm]) (by simp)];simp only[bb,jD,bs,mJ];rw[ap j (fun r _ hr=>by simp[jR,hr.symm]) (by simp)];simp only[jR,ah,wP,↓reduceIte,jW];(try simp only[ax]);ring
   rw[this,oX,jT]
  let Ng:=max g.2.2.choose Nu
  rw[nJ]
  refine (oS K o jK _ lq Nu
   (fun v hv=>by rw[ax,cj,x5 v,A3 _ ⟨j,by simpa using hv⟩,jV,jV])
   (fun qy qj hv=>by
    simp only[ax,cj,jT];have hax:(a:K)*x j∈jA K o (-(Nu:jP)):=m9 K o jK TG (j0 K o jK _);have R0:O ((a:K)*x j*qy)=O ((a:K)*x j*qj):=lv _ _ (by rw[<-lL];simpa using jQ K o jK hax hv);by_cases zm:qy∈jA K o (-(lq:jP))
    · have Hk:qj∈jA K o (-(lq:jP)):=by
        simpa using (jA K o (-(lq:jP))).sub_mem zm (jG K o jK (by omega) hv)
      have Tr:(a:K)∈jA K o (jU K a):=by change jB K (a:K)<=jB K ((o ^ (jU K a):Kˣ):K);rw[kI K,k4 K,jK];simp
      have hq:O (-(2:K)⁻¹*(a:K)*qy^2)=O (-(2:K)⁻¹*(a:K)*qj^2):=lv _ _ (by
          rw[show -(2:K)⁻¹*(a:K)*qy^2 - -(2:K)⁻¹*(a:K)*qj^2 =
           -((2:K)⁻¹*((a:K)*((qy+qj)*(qy-qj)))) by ring]
          refine (jA K o 0).neg_mem (jG K o jK
           (by
          have h1:lq + |jU K a|.toNat<=Nu:=TD;have h2:=Mj (jU K a);have h3:=neg_le_abs (jU K a);have h4:(0:jP)<=0+(jU K a+(-(lq:jP)+(Nu:jP))):=by omega
          exact h4) (jQ K o jK mI (jQ K o jK Tr
            (jQ K o jK ((jA K o _).add_mem zm Hk) hv)))))
      rw[R0,x5 qy,x5 qj,hq,Go (aa x j qy) (aa x j qj) fun i=>by
        by_cases kc:i=j
        · subst kc;simp only[ax]
          exact lR K o jK TE hv
        · simp only[aY kc,lX];exact (jA K o _).zero_mem]
    · have Hk:qj∉jA K o (-(lq:jP)):=fun h=>zm (by
        simpa using (jA K o (-(lq:jP))).add_mem (jG K o jK (by omega) hv) h)
      rw[x5 qy,x5 qj,A3 _ ⟨j,by simpa using zm⟩,A3 _ ⟨j,by simpa using Hk⟩]
      simp)).trans (l1 K o jK lq Nu fun v _ => by simp[cj])
 rw[hL,hR];have ⟨hfu,_⟩:=kJ K o jK (show (-(Mu:jP))<=(Nu:jP) by omega);have ⟨hfv,_⟩:=kJ K o jK (show (-(lq:jP))<=(Nu:jP) by omega);let _:ll (kg K o (-(Mu:jP)) (Nu:jP)):=ar _
 let _:ll (kg K o (-(lq:jP)) (Nu:jP)):=ar _
 have Nw:kC K o jK Mu Nu (fun u=>O (x j*u)*(O ((2:K)⁻¹*(a:K)⁻¹*u^2)*kC K o jK lq Nu (fun v=>O (-u*v)*o6.1 (aa x j v))))=kC K o jK lq Nu (fun v=>o6.1 (aa x j v)*kC K o jK Mu Nu (fun u=>O ((2:K)⁻¹*((a⁻¹:Kˣ):K)*u^2+(x j-v)*u))):=by
  simp only[kC,al];have Mn:∀ u v:K,O (x j*u)*O ((2:K)⁻¹*(a:K)⁻¹*u^2)*O (-u*v)=O ((2:K)⁻¹*(a:K)⁻¹*u^2+(x j-v)*u):=fun u v=>by rw[<-kb,<-kb];congr 1;ring
  simp only[aS];rw[c9];refine aj rfl fun cv _ => aj rfl fun cu _ => ?_;rw[<-Mn];ring
 rw[Nw,<-nX,<-nX];refine l1 K o jK lq Nu fun v hv => ?_;rw[NJ v hv];have Sa:o6.1 (aa x j v)=O ((2:K)⁻¹*jD (aa x j v) (((a:K)•jR j).mulVec (aa x j v)))*g.1 (aa x j v):=uC ⟨(a:K)•jR j,by rw[aG,kk]⟩ g (aa x j v);rw[Sa];have u1:O ((2:K)⁻¹*(a:K)*(x j)^2)*O ((2:K)⁻¹*jD (aa x j v) (((a:K)•jR j).mulVec (aa x j v)))*O (-(2:K)⁻¹*(a:K)*(x j-v)^2)=O ((a:K)*x j*v):=by
  rw[<-kb,<-kb];congr 1;have hdv:jD (aa x j v) (((a:K)•jR j).mulVec (aa x j v))=(a:K)*v^2:=by rw[jD,ap j (fun r _ hr=>by simp[bb,jD,jR,hr.symm]) (by simp)];simp only[bb,jD,bs,mJ,ax];rw[ap j (fun r _ hr=>by simp[jR,hr.symm]) (by simp)];simp[jR];ring
  rw[hdv];have _ := h2;field_simp;ring
 calc O ((2:K)⁻¹*(a:K)*x j^2) *
       (O ((2:K)⁻¹*jD (aa x j v) (((a:K)•jR j).mulVec (aa x j v)))*g.1 (aa x j v)*(O (-(2:K)⁻¹*(a:K)*(x j-v)^2)*(pc K)^(-jU K a)*lg K o jK O a⁻¹))
     = (pc K)^(-jU K a)*lg K o jK O a⁻¹*((O ((2:K)⁻¹*(a:K)*x j^2)*O ((2:K)⁻¹*jD (aa x j v) (((a:K)•jR j).mulVec (aa x j v)))*O (-(2:K)⁻¹*(a:K)*(x j-v)^2))*g.1 (aa x j v)):=by ring
   _ = _ := by rw[u1]
lemma xc {n:kK}[jO (Sp n K)][k1 (Sp n K)]
  (y5:jH (fun g:j4 n K=>g.1.1)) :
  jH (fun g:j4 n K=>(jL g.1)⁻¹):=by
 have Jj:jH (fun g:j4 n K=>jL g.1):=kh fun r c=>(j9 (aM r) (aF c)).comp y5;have F5:jH (fun g:j4 n K=>((jL g.1).det)⁻¹):=(co Jj).inv₀ fun g=>isUnit_iff_ne_zero.mp g.2;have F8:jH (fun g:j4 n K=>(jL g.1).adjugate):=kh fun r c=>by
   simp only[dE];refine co (kh fun a b => ?_);by_cases ha:a=c
   · simp only[ha,gF];exact j6
   · simp only[gX ha];exact ((j9 a b).comp Jj:jH fun g:j4 n K=>jL g.1 a b)
 refine (kh fun r c=>F5.mul ((j9 r c).comp F8)).congr fun g => ?_;ext r c;simp only[iz,g7,bs,mJ];rfl
lemma xD {n:kK} (h2:(2:K)≠0) (o:Kˣ) (jK:jU K o=1)
   (mI:(2:K)⁻¹∈jA K o 0) {M lq:kK}
   {IF rI IG tk Ci₁ Ci₀:j7 (jF n) (jF n) K}{x y:jF n->K}
   (hx:∀ i,x i∈jA K o (-(lq:jP))) (hy:∀ i,y i∈jA K o (-(M:jP)))
   (ST:∀ a b,IF a b-rI a b∈jA K o (2*(lq:jP)))
   (Qq:∀ a b,IG a b-tk a b∈jA K o (2*(M:jP)))
   (Lc:∀ a b,Ci₁ a b-Ci₀ a b∈jA K o ((lq:jP)+(M:jP))) :
   (2:K)⁻¹*(jD x (IF.mulVec x)-2*jD x (Ci₁ᵀ.mulVec y)+jD y (IG.mulVec y)) -
   (2:K)⁻¹*(jD x (rI.mulVec x)-2*jD x (Ci₀ᵀ.mulVec y)+jD y (tk.mulVec y)) ∈
   jA K o 0:=by
 have pG:(2:K)⁻¹*(jD x (IF.mulVec x)-2*jD x (Ci₁ᵀ.mulVec y)+jD y (IG.mulVec y))-(2:K)⁻¹*(jD x (rI.mulVec x)-2*jD x (Ci₀ᵀ.mulVec y)+jD y (tk.mulVec y))=(2:K)⁻¹*(jD x ((IF-rI).mulVec x)+jD y ((IG-tk).mulVec y))-jD x ((Ci₁-Ci₀)ᵀ.mulVec y):=by simp only[Matrix.sub_mulVec,o9,fg];field_simp;ring
 rw[pG];refine (jA K o 0).sub_mem (jQ K o jK mI ((jA K o 0).add_mem ?_ ?_)) ?_
 · have e:-(lq:jP)+(2*(lq:jP) + -(lq:jP))=0:=by ring
   exact lp K o _ _ _ fun i _ => e ▸ jQ K o jK (hx i) (la K o jK ST hx i)
 · have e:-(M:jP)+(2*(M:jP) + -(M:jP))=0:=by ring
   exact lp K o _ _ _ fun i _ => e ▸ jQ K o jK (hy i) (la K o jK Qq hy i)
 · have e:-(lq:jP)+(((lq:jP)+(M:jP)) + -(M:jP))=0:=by ring
   exact lp K o _ _ _ fun i _ => e ▸ jQ K o jK (hx i) (la K o jK (fun a b=>Lc b a) hy i)
lemma vD {n:kK}
  (h2:(2:K)≠0) (o:Kˣ) (jK:jU K o=1) (mI:(2:K)⁻¹∈jA K o 0)
  (O:K->jE) (lv:∀ a b,a-b∈jA K o 0 -> O a=O b) :
  let _:k6 (SB K o n):=kS K o jK n
  let _:pa jE (SB K o n):=ml K o jK n
  let lD:=SB K o n ≃ₗ[jE] SB K o n
  let qB:jE:=nd K o O
  let ma:Kˣ->jE:=fun d=>(if Odd (jU K d) then qB else 1)*(pc K)^(jU K d)
  let kG:Sp n K->(jF n->K)->(jF n->K)->K:=fun g x y =>
   let C:=jL g
   (2:K)⁻¹*(jD x ((kL g*C⁻¹).mulVec x)-2*jD x ((C⁻¹)ᵀ.mulVec y)+jD y ((C⁻¹*kx g).mulVec y))
  ∀(kl:pF (Sp n K×lD))
   (pW:kl →* Sp n K) (_:∀ z:kl,pW z=z.1.1)
   (_:aO pW)
   (_:pW.ker<=bm kl)
   (_:ay pW.ker=2)
   (_:¬ ∃ s:Sp n K →* kl,∀ g,pW (s g)=g)
   (my:lD) (_:my≠1) (_:∀ f,my f = -f)
   (wQ:kl) (_ : wQ.1=(1,my))
   (_:∀ z:kl,z∈pW.ker↔z=1\/z=wQ)
   (ko:∀(g:Sp n K) (f:SB K o n) (x:jF n->K),wK K o n (fun y=>O (kG g x y)*f.1 y))
   (_:∀(g:Sp n K),g∈j4 n K -> ∀(f:SB K o n) (M N sR lq:kK),(∀ y:jF n->K,(∃ i,y i∉jA K o (-(M:jP)))->f.1 y=0)->(∀ mE mi:jF n->K,(∀ i,mE i-mi i∈jA K o (N:jP))->f.1 mE=f.1 mi)->N<=sR->(∀ a b,((jL g)⁻¹*kx g) a b∈jA K o ((M:jP)-(sR:jP)))->(∀ a b,jL g a b∈jA K o ((sR:jP)-(lq:jP))) -> ∀ x:jF n->K,(∃ i,x i∉jA K o (-(lq:jP)))->qz K o jK (fun y=>O (kG g x y)*f.1 y) (ko g f x)=0)
   (kF:∀ g,g∈j4 n K->(SB K o n →ₗ[jE] SB K o n))
   (_:∀ g hg f x,(kF g hg f).1 x =
     ma (ag (jL g).det (isUnit_iff_ne_zero.mp hg))*qz K o jK _ (ko g f x))
   (lk:kK->SB K o n)
   (_:∀(g:Sp n K) (hg:g∈j4 n K),(kF g hg (lk (lf K o ((jL g)⁻¹*kx g)))).1 0≠0)
   (k3:∀ g,g∈j4 n K->lD)
   (_:∀ g hg,(g,k3 g hg)∈kl)
   (_:∀ g hg,(g,my*k3 g hg)∈kl)
   (_:∀ g hg,(k3 g hg).toLinearMap=kF g hg)
   (_:∀(g:Sp n K) (hg:g∈j4 n K) (T:lD),(g,T)∈kl->T=k3 g hg\/T=my*k3 g hg),
   ∃(Mp:Type u) (_:oI Mp) (_:jO Mp)
     (p:Mp →* am (jF n) K),
     yN Mp/\k1 Mp/\nM p /\
     aO p/\p.ker<=bm Mp /\
     ay p.ker=2 /\
     ¬ ∃ s:am (jF n) K →* Mp,jH s /\ ∀ g,p (s g)=g:=by
 intro _ _ lD qB ma kG kl pW zv oY oZ pq qs my rV Fn wQ xH pX ko ow kF oU lk nU k3 vZ wW v0 y9;have ht2K:yN K:=⟨fun x y tR=>by
  let d:Kˣ:=ag (x-y) (sub_ne_zero.mpr tR)
  let r:jP:=jU K d+1
  have t0:x-y∉jA K o r:=fun h=>by
   have h':jB K (d:K)<=jB K ((o ^ r:Kˣ):K):=h
   have:=(kI K).mp h';rw[k4 K,jK] at this;omega
  refine⟨(fun z=>z-x) ⁻¹' (jA K o r),(fun z=>z-y) ⁻¹' (jA K o r),(qn K o r).preimage (continuous_id.sub j6),(qn K o r).preimage (continuous_id.sub j6),by simp only[f5,lX];exact (jA K o r).zero_mem,by simp only[f5,lX];exact (jA K o r).zero_mem,iv.mpr fun z QZ hzy=>t0 (by
     have:=(jA K o r).sub_mem hzy QZ;rwa[show (z-y)-(z-x)=x-y by ring] at this)⟩⟩
 let _:jO (Sp n K):=Bo
 have _:k1 (Sp n K):={
  continuous_mul:=aB ((continuous_subtype_val.comp rr).mul (continuous_subtype_val.comp rq)) _
  continuous_inv:=aB (by
   have mT:(fun g:Sp n K=>(g⁻¹).1)=(fun g:Sp n K=>-(a8 (jF n) K)*(g.1)ᵀ*a8 (jF n) K):=funext es;change jH (fun g:Sp n K=>(g⁻¹).1);rw[mT];exact ((continuous_const.mul continuous_subtype_val.matrix_transpose).mul j6)) _}
 let _:jO lD:=q7 (SB K o n)
 have ⟨ht2A,htgA⟩:=tj (SB K o n);let tW:jO kl:=Bo
 have Ru:yN kl:=inferInstance
 have Rr:k1 kl:={
  continuous_mul:=aB ((continuous_subtype_val.comp rr).mul (continuous_subtype_val.comp rq)) _
  continuous_inv:=aB continuous_subtype_val.inv _}
 have Gt:jH (fun g:j4 n K=>k3 g.1 g.2):=by
  have Sj:∀(nb:j4 n K) (tH:SB K o n),∀ᶠ g:j4 n K in nhds nb,k3 g.1 g.2 tH=k3 nb.1 nb.2 tH:=by
   intro nb tH;have y5:jH (fun g:j4 n K=>g.1.1):=(jZ:jH (aI:Sp n K -> _)).comp jZ;have Jj:jH (fun g:j4 n K=>jL g.1):=kh fun r c=>(j9 (aM r) (aF c)).comp y5;have hcA:jH (fun g:j4 n K=>kL g.1):=kh fun r c=>(j9 (aF r) (aF c)).comp y5;have hcD:jH (fun g:j4 n K=>kx g.1):=kh fun r c=>(j9 (aM r) (aM c)).comp y5;have Lv:jH (fun g:j4 n K=>(jL g.1)⁻¹):=xc K y5;have hcS:jH (fun g:j4 n K=>kL g.1*(jL g.1)⁻¹):=hcA.matrix_mul Lv;have hcR:jH (fun g:j4 n K=>(jL g.1)⁻¹*kx g.1):=Lv.matrix_mul hcD
   have xr:∀(F:j4 n K->j7 (jF n) (jF n) K),jH F -> ∀ r:jP,∀ᶠ g:j4 n K in nhds nb,∀ a b:jF n,F g a b-F nb a b∈jA K o r:=fun F hFc r=>gJ.mpr fun a=>gJ.mpr fun b=>(((j9 a b).comp hFc).sub j6).continuousAt.preimage_mem_nhds
         ((qn K o r).mem_nhds (by change F nb a b-F nb a b ∈ _;rw[lX];exact (jA K o r).zero_mem))
   let xa:=ag (jL nb.1).det (isUnit_iff_ne_zero.mp nb.2)
   have H8:∀ᶠ g:j4 n K in nhds nb,jU K (ag (jL g.1).det (isUnit_iff_ne_zero.mp g.2))=jU K xa:=by
     have h1:∀ᶠ g:j4 n K in nhds nb,(jL g.1).det-(xa:K)∈jA K o (jU K xa+1):=((co Jj).sub j6).continuousAt.preimage_mem_nhds
         ((qn K o _).mem_nhds (by change (jL nb.1).det-(jL nb.1).det ∈ _;rw[lX];exact (jA K o _).zero_mem))
     refine h1.mono fun g hg => ?_;have oz:jB K ((jL g.1).det-(xa:K)) < jB K (xa:K):=by have Mw:jB K ((jL g.1).det-(xa:K))<=jB K ((o ^ (jU K xa+1):Kˣ):K):=hg;refine mb Mw ?_;rw[o4 K,k4 K,jK];omega
     have Jf:jB K (jL g.1).det=jB K (xa:K):=by
       have:=fx (jB K) oz
       simpa[wN] using this
     exact zV ((kI K).mp Jf.ge) ((kI K).mp Jf.le)
   obtain⟨⟨M,hM⟩,⟨N,hN⟩⟩:=tH.2;let Bd:=jL nb.1;let rI:=kL nb.1*Bd⁻¹;let tk:=Bd⁻¹*kx nb.1
   obtain⟨sR,PH,hNR2⟩:∃ sR:kK,N<=sR/\lf K o tk+M<=sR:=⟨max N (lf K o tk+M),lH _ _,lh _ _⟩;obtain⟨lq,PJ⟩:∃ lq:kK,lq=lf K o Bd+sR:=⟨_,rfl⟩;let K_S:jP:=2*(lq:jP)
   let T8:jP:=(lq:jP)+(M:jP)
   let K_R:jP:=max (2*(M:jP)) ((M:jP)-(sR:jP))
   let K_C:jP:=(sR:jP)-(lq:jP)
   filter_upwards [H8,xr _ hcS K_S,xr _ Lv T8,xr _ hcR K_R,xr _ Jj K_C] with g Nc ST Lc Qq hdC
   have K4:∀ x,(kF g.1 g.2 tH).1 x=(kF nb.1 nb.2 tH).1 x:=fun x=>by
     have hRb:∀ a b,((jL g.1)⁻¹*kx g.1) a b∈jA K o ((M:jP)-(sR:jP)):=fun a b=>by have h1:((jL g.1)⁻¹*kx g.1) a b-tk a b∈jA K o ((M:jP)-(sR:jP)):=jG K o jK (lh _ _) (Qq a b);have h2:tk a b∈jA K o ((M:jP)-(sR:jP)):=jG K o jK (by omega) (kj K o jK tk a b);have h3:=(jA K o ((M:jP)-(sR:jP))).add_mem h1 h2;rwa[wN] at h3
     have hCb:∀ a b,jL g.1 a b∈jA K o ((sR:jP)-(lq:jP)):=fun a b=>by have h2:Bd a b∈jA K o ((sR:jP)-(lq:jP)):=jG K o jK (by omega) (kj K o jK Bd a b);have h3:=(jA K o ((sR:jP)-(lq:jP))).add_mem (hdC a b) h2;dsimp only[Bd] at h3;rwa[wN] at h3
     by_cases hx:∀ i,x i∈jA K o (-(lq:jP))
     · have Gf:ma (ag (jL g.1).det (isUnit_iff_ne_zero.mp g.2))=ma xa:=by
         simp only[ma,Nc]
       rw[oU,oU,Gf];congr 1;congr 1;ext y;by_cases hy:∀ i,y i∈jA K o (-(M:jP))
       · exact jI (· * _) (lv _ _ (xD K h2 o jK mI hx hy ST (fun a b=>jG K o jK (lH _ _) (Qq a b)) Lc))
       · push Not at hy;rw[hM y hy,jV,jV]
     · push Not at hx
       have TA:∀ a b,tk a b∈jA K o ((M:jP)-(sR:jP)):=fun a b=>jG K o jK (by omega) (kj K o jK tk a b);have TX:∀ a b,Bd a b∈jA K o ((sR:jP)-(lq:jP)):=fun a b=>jG K o jK (by omega) (kj K o jK Bd a b);rw[oU,oU,ow g.1 g.2 tH M N sR lq hM hN PH hRb hCb x hx,ow nb.1 nb.2 tH M N sR lq hM hN PH TA TX x hx,jV,jV]
   apply ac;ext x;have e1:(k3 g.1 g.2 tH).1 x=(kF g.1 g.2 tH).1 x:=by rw[<-v0];rfl
   have e2:(k3 nb.1 nb.2 tH).1 x=(kF nb.1 nb.2 tH).1 x:=by rw[<-v0];rfl
   rw[e1,e2,K4]
  rw[od];intro nb U hU;obtain⟨S,hS⟩:=(mB (V:=SB K o n) (k3 nb.1 nb.2) U).mp hU;have n9:∀ᶠ g:j4 n K in nhds nb,∀ f∈S,k3 g.1 g.2 f=k3 nb.1 nb.2 f:=Filter.eventually_all_finset S |>.mpr fun f _ => Sj nb f;exact eE.mpr (n9.mono fun g hg=>hS _ hg)
 have t1:nM pW:=by
  intro nb;let rh:Sp n K:=ls*nb⁻¹
  obtain⟨oO,MS⟩:=oY rh;let U:QJ (Sp n K):=(fun g=>rh*g) ⁻¹' (j4 n K)
  have C6:Cp U:=uo.preimage (continuous_const.mul continuous_id);have tE:nb∈U:=by change rh*nb∈j4 n K;simp[rh,kA]
  let _:jO Bool := ⊥
  have _:zS Bool:=⟨rfl⟩;let pI:U->kl:=fun x=>oO⁻¹*⟨(rh*x.1,k3 (rh*x.1) x.2),vZ _ x.2⟩
  have xP:jH pI:=by
   have h1:jH (fun x:U=>(⟨rh*x.1,x.2⟩:j4 n K)):=aB (continuous_const.mul jZ) _
   refine continuous_const.mul (aB
     ((continuous_subtype_val.comp h1).prodMk (Gt.comp h1)) _)
  have KB:pW wQ=1:=by rw[zv,xH]
  have vR:∀ x:U,pW (pI x)=x.1:=fun x=>by dsimp only[pI];rw[jM,kO,MS,zv,Jy]
  let GW:pW ⁻¹' U->U×Bool:=fun y=>(⟨pW y.1,y.2⟩,if y.1=pI ⟨pW y.1,y.2⟩ then false else true)
  let w3:U×Bool->pW ⁻¹' U:=fun q=>⟨(if q.2 then wQ else 1)*pI q.1,by
     change pW _ ∈ U;cases q.2<;>simp only[bg,↓reduceIte,jT,jM,KB,vR,q.1.2]⟩
  have I9:gB w3 GW:=fun y=>by
   apply ac;dsimp only[GW,w3];by_cases hy:y.1=pI ⟨pW y.1,y.2⟩
   · rw[kE hy];exact (jT _).trans hy.symm
   · rw[jS hy,kE rfl]
     have hk:y.1*(pI ⟨pW y.1,y.2⟩)⁻¹∈pW.ker:=by rw[bN,jM,kO,vR,j1]
     rcases (pX _).mp hk with h1 | h2
     · exact lV (nc h1) hy
     · exact (lI h2).symm
  have tz:gu w3 GW:=fun ⟨x,b⟩=>by
   have Qc:(⟨pW (w3 (x,b)).1,(w3 (x,b)).2⟩:U)=x:=ac (by
     dsimp only[w3];cases b<;>simp only[bg,↓reduceIte,jT,jM,KB,vR])
   cases b
   · apply eI Qc;dsimp only[GW];rw[Qc]
     exact kE (by dsimp only[w3];rw[jS eK,jT])
   · apply eI Qc;dsimp only[GW];rw[Qc]
     refine jS fun mT => ?_;have h1:wQ*pI x=1*pI x:=by rw[jT];exact mT
     have h2:wQ.1.2=(1:lD):=jI (fun w:kl=>w.1.2) (o7 h1);rw[xH] at h2;exact rV h2
  have xS:jH pW:=by
   have:(pW:kl->Sp n K)=fun z=>z.1.1:=funext zv
   rw[this];exact continuous_fst.comp jZ
  have Dt:jH GW:=by
   refine (aB (xS.comp jZ) _).prodMk ?_;rw[od];intro oj;let kW:U:=⟨pW oj.1,oj.2⟩
   let N:=lf K o ((jL (rh*kW.1))⁻¹*kx (rh*kW.1))
   let n3:SB K o n:=lk N
   have DH:(k3 (rh*kW.1) kW.2 n3).1 0≠0:=by
     rw[show k3 (rh*kW.1) kW.2 n3=kF (rh*kW.1) kW.2 n3 from
       bU (v0 _ kW.2) n3]
     exact nU (rh*kW.1) kW.2
   have Km:jH (fun y:pW ⁻¹' U=>(oO*pI ⟨pW y.1,y.2⟩).1.2):=continuous_snd.comp (continuous_subtype_val.comp (continuous_const.mul
       (xP.comp (aB (xS.comp jZ) _))))
   have Q5:jH (fun y:pW ⁻¹' U=>(oO*y.1).1.2):=continuous_snd.comp (continuous_subtype_val.comp (continuous_const.mul jZ));have FN:∀ᶠ y:pW ⁻¹' U in nhds oj,(oO*pI ⟨pW y.1,y.2⟩).1.2 n3=(oO*pI kW).1.2 n3:=Km.continuousAt.preimage_mem_nhds ((mB (V:=SB K o n) _ _).mpr ⟨{n3},fun T hT=>hT n3 (eJ _)⟩);have SH:∀ᶠ y:pW ⁻¹' U in nhds oj,(oO*y.1).1.2 n3=(oO*oj.1).1.2 n3:=Q5.continuousAt.preimage_mem_nhds ((mB (V:=SB K o n) _ _).mpr ⟨{n3},fun T hT=>hT n3 (eJ _)⟩)
   have D4:∀ᶠ y:pW ⁻¹' U in nhds oj,(if y.1=pI ⟨pW y.1,y.2⟩ then false else true) =
       (if oj.1=pI kW then false else true):=by
     filter_upwards [FN,SH] with y h1 h2
     have Kl:∀ w:pW ⁻¹' U,(oO*pI ⟨pW w.1,w.2⟩).1.2=k3 (rh*pW w.1) w.2:=fun w=>by dsimp only[pI];rw[mS]
     have uF:y.1=pI ⟨pW y.1,y.2⟩↔oj.1=pI kW:=by
       have EQ : ∀(w:pW ⁻¹' U),((oO*pI ⟨pW w.1,w.2⟩).1.2 n3).1 0≠0->(w.1=pI ⟨pW w.1,w.2⟩↔(oO*w.1).1.2 n3=(oO*pI ⟨pW w.1,w.2⟩).1.2 n3):=fun w Mo=>by
         refine⟨fun h=>jI (fun u:kl=>(oO*u).1.2 n3) h,fun h => ?_⟩;by_contra oN
         have hk:w.1*(pI ⟨pW w.1,w.2⟩)⁻¹∈pW.ker:=by rw[bN,jM,kO,vR,j1]
         rcases (pX _).mp hk with e | e
         · exact oN (nc e)
         · have hzc:oO*wQ=wQ*oO:=cC.mp (oZ ((pX wQ).mpr (cI rfl))) oO
           have hw:oO*w.1=wQ*(oO*pI ⟨pW w.1,w.2⟩):=by
            have ew:w.1=wQ*pI ⟨pW w.1,w.2⟩:=lI e
            calc oO*w.1=oO*(wQ*pI ⟨pW w.1,w.2⟩):=jI (oO * ·) ew
              _ = wQ*(oO*pI ⟨pW w.1,w.2⟩):=by rw[<-jC,hzc,jC]
           have DG:(oO*w.1).1.2 n3 = -((oO*pI ⟨pW w.1,w.2⟩).1.2 n3):=by rw[hw];change (wQ.1.2*(oO*pI ⟨pW w.1,w.2⟩).1.2) n3 = _;rw[xH];exact Fn _
           rw[h] at DG
           have:=ki (jI aI DG) 0
           change ((oO*pI ⟨pW w.1,w.2⟩).1.2 n3).1 0 = -(((oO*pI ⟨pW w.1,w.2⟩).1.2 n3).1 0) at this;exact Mo (by linear_combination this/2)
       have R7:((oO*pI kW).1.2 n3).1 0≠0:=by rwa[Kl oj]
       have R6:((oO*pI ⟨pW y.1,y.2⟩).1.2 n3).1 0≠0:=by rwa[h1]
       rw[EQ y R6,EQ oj R7,h1,h2]
     by_cases h0:oj.1=pI kW
     · rw[kE h0,kE (uF.mpr h0)]
     · rw[jS h0,jS (mt uF.mp h0)]
   intro V hV;exact eE.mpr (D4.mono fun y hy=>by
     dsimp only;rw[hy];exact QH hV)
  have BS:jH w3:=by
   refine aB ?_ _
   have wd:jH (fun q:U×Bool=>if q.2 then wQ else 1) :=
     (r9 (f:=fun b:Bool=>if b then wQ else 1)).comp rq
   exact wd.mul (xP.comp rr)
  let Ci:pW ⁻¹' U ≃ₜ U×Bool :=
   { toFun:=GW,invFun:=w3,left_inv:=I9,right_inv:=tz,continuous_toFun:=Dt,continuous_invFun:=BS}
  have Jg:zS ↥(pW ⁻¹' {nb}):=discreteTopology_iff_forall_isOpen.mpr fun S=>by
   have wx:bG (fun z : ↥(pW ⁻¹' {nb})=>(Ci ⟨z.1,by change pW z.1∈U;rw[show pW z.1=nb from z.2];exact tE⟩).2):=fun a b nO=>ac (jI (fun u : ↥(pW ⁻¹' U)=>u.1) (Ci.injective (eI
       (ac (by change pW a.1=pW b.1;rw[show pW a.1=nb from a.2,show pW b.1=nb from b.2])) nO)))
   let _:sQ ↥(pW ⁻¹' {nb}):=Finite.of_injective _ wx
   have hc:IsClosed Sᶜ := Sᶜ.toFinite.isClosed;simpa only[compl_compl] using hc.isOpen_compl
  have tc:∀ z : ↥(pW ⁻¹' {nb}),pW z.1∈U:=fun z=>by rw[show pW z.1=nb from z.2];exact tE
  let PX:Bool ≃ₜ ↥(pW ⁻¹' {nb}) :=
   { toFun:=fun b=>⟨(w3 (⟨nb,tE⟩,b)).1,by
       change pW _ = nb;dsimp only[w3];cases b<;>simp only[bg,↓reduceIte,jT,jM,KB,vR]⟩
     invFun:=fun z=>(GW ⟨z.1,tc z⟩).2
     left_inv:=fun b=>jI i5 (tz (⟨nb,tE⟩,b))
     right_inv:=fun z=>ac (by
       have hu:(⟨nb,tE⟩:U)=⟨pW z.1,tc z⟩:=ac (show pW z.1=nb from z.2).symm;change (w3 (⟨nb,tE⟩,(GW ⟨z.1,tc z⟩).2)).1=z.1;rw[hu];exact jI (fun u : ↥(pW ⁻¹' U)=>u.1) (I9 ⟨z.1,tc z⟩))
     continuous_toFun:=r9
     continuous_invFun:=r9}
  exact⟨Jg,U,tE,C6,C6.preimage xS,Ci.trans ((Homeomorph.refl U).prodCongr PX),fun _ => rfl⟩
 exact⟨kl,inferInstance,tW,pW,Ru,Rr,t1,oY,oZ,pq,fun ⟨s,_,hs⟩=>qs ⟨s,hs⟩⟩
lemma zZ {n:kK} (o:Kˣ) (jK:jU K o=1)
 (O:K->jE) (kb:∀ x y,O (x+y)=O x*O y)
 (kn:∀ x,jB K x<=1 -> O x=1)
 (lw:∀ x,¬jB K x<=1 -> ∃ y,jB K y<=1/\O (x*y)≠1)
 (ka:∀(s:K) (j:jF n) (f:SB K o n) (x:jF n->K),qH K o (fun t=>O (s*x j*t)*f.1 (aa x j t)))
 (s:K) (hs:s=1\/s = -1) (j:jF n) (f:SB K o n) :
 wK K o n (fun x=>pm K o jK _ (ka s j f x)):=by
 obtain⟨⟨M,hM⟩,⟨N,hN⟩⟩:=f.2;have Hz:∀ x:K,s*x∈jA K o (-(N:jP))↔x∈jA K o (-(N:jP)):=fun x=>by
   rcases hs with rfl | rfl
   · simp
   · simp[(jA K o (-(N:jP))).neg_mem_iff]
 have Hw:∀ a b:K,a-b∈jA K o (M:jP)->s*a-s*b∈jA K o (M:jP):=fun a b h=>by
     rcases hs with rfl | rfl
     · simpa using h
     · simpa[lr,k0] using (jA K o (M:jP)).neg_mem h
 refine⟨⟨max M N,fun x ⟨i,hi⟩ => ?_⟩,⟨max M N,fun x y tR => ?_⟩⟩
 · by_cases kc:i=j
   · subst kc
     have t0:s*x i∉jA K o (-(N:jP)):=fun h=>hi (jG K o jK (by omega) ((Hz (x i)).mp h))
     have oF:=(oA K o jK kb kn lw M N
       (f:=fun t=>f.1 (aa x i t))
       (fun t ht=>hM _ ⟨i,by simpa using ht⟩)
       (fun a b nO=>hN _ _ fun r=>by
         by_cases tz:r=i
         · subst tz;simpa using nO
         · simp[tz,(jA K o _).zero_mem])).1
       (s*x i) t0
     exact oF
   · have s7:∀ t:K,O (s*x j*t)*f.1 (aa x j t)=0:=fun t=>by
       rw[hM _ ⟨i,by simp[kc];exact fun h=>hi (jG K o jK (by omega) h)⟩,jV]
     dsimp only;rw[oS K o jK _ 0 0 (fun t _ => s7 t) (fun a b _ => by rw[s7,s7])];simp[kC,s7]
 ·
   let z:=aa x j (y j)
   have h1:pm K o jK _ (ka s j f x)=pm K o jK _ (ka s j f z):=by
     have oF:=(oA K o jK kb kn lw M N
       (f:=fun t=>f.1 (aa x j t))
       (fun t ht=>hM _ ⟨j,by simpa using ht⟩)
       (fun a b nO=>hN _ _ fun r=>by
         by_cases nY:r=j
         · subst nY;simpa using nO
         · simp[nY,(jA K o _).zero_mem])).2.1
       (s*x j) (s*y j) (Hw _ _ (jG K o jK (by omega) (tR j)))
     simpa[z,cj] using oF
   have h2:pm K o jK _ (ka s j f z)=pm K o jK _ (ka s j f y):=by
     have Ej:(fun t=>O (s*z j*t)*f.1 (aa z j t))=(fun t=>O (s*y j*t)*f.1 (aa y j t)):=funext fun t=>by
       have hz:z j=y j:=ax j (y j) x;rw[hz];congr 1;refine hN _ _ fun r => ?_;by_cases nY:r=j
       · subst nY;simp[(jA K o _).zero_mem]
       · simpa[nY,z] using lR K o jK (lh M N) (tR r)
     simp only[Ej]
   exact h1.trans h2
lemma z0 {n:kK} (o:Kˣ) (jK:jU K o=1)
  (O:K->jE) (_ : O 0=1) (kb:∀ x y,O (x+y)=O x*O y)
  (kn:∀ x,jB K x<=1 -> O x=1) (_ : O ((o⁻¹:Kˣ):K)≠1)
  (lw:∀ x,¬jB K x<=1 -> ∃ y,jB K y<=1/\O (x*y)≠1)
  (lv:∀ a b,a-b∈jA K o 0 -> O a=O b) :
  let _:k6 (SB K o n):=kS K o jK n
  let _:pa jE (SB K o n):=ml K o jK n
  ∃(ka:∀(s:K) (j:jF n) (f:SB K o n) (x:jF n->K),qH K o (fun t=>O (s*x j*t)*f.1 (aa x j t)))
   (nN:jF n->(SB K o n ≃ₗ[jE] SB K o n)),
   (∀ j f x,(nN j f).1 x=pm K o jK _ (ka 1 j f x)) /\
   (∀ j f x,((nN j)⁻¹ f).1 x=pm K o jK _ (ka (-1) j f x)):=by
 intro _ _;let lD:Type u:=SB K o n ≃ₗ[jE] SB K o n
 have DP:∀(F G:K->jE) (hF:qH K o F) (hG:qH K o G),F=G->pm K o jK F hF=pm K o jK G hG:=fun F _ _ _ h=>by subst h;rfl
 have ka:∀(s:K) (j:jF n) (f:SB K o n) (x:jF n->K),qH K o (fun t=>O (s*x j*t)*f.1 (aa x j t)):=fun s j f x=>by
  obtain⟨⟨M,hM⟩,⟨N,hN⟩⟩:=f.2;refine⟨⟨M,fun t ht=>by
     dsimp only;rw[hM _ ⟨j,by simpa using ht⟩,jV]⟩,
   ⟨max N (ke K o (s*x j)),fun a b nO => ?_⟩⟩
  have td:f.1 (aa x j a)=f.1 (aa x j b):=hN (aa x j a) (aa x j b) fun i=>by
     by_cases kc:i=j
     · subst kc;simp only[ax];exact lR K o jK (by omega) nO
     · simp[kc,(jA K o _).zero_mem]
  dsimp only;rw[td];congr 1;have Af:s*x j∈jA K o (-(max N (ke K o (s*x j)):jP)):=jG K o jK (by omega) (j0 K o jK _);exact lv _ _ (by rw[<-lL];simpa using jQ K o jK Af nO)
 have Hi:=zZ K o jK O kb kn lw ka
 let sI:∀(s:K),(s=1\/s = -1)->jF n->(SB K o n →ₗ[jE] SB K o n):=fun s hs j =>
   { toFun:=fun f=>⟨fun x=>pm K o jK _ (ka s j f x),Hi s hs j f⟩
     map_add':=fun f g=>ac (funext fun x=>by
       obtain⟨⟨Mf,Gs⟩,⟨Nf,Js⟩⟩:=f.2;obtain⟨⟨Mg,QA⟩,⟨Ng,UT⟩⟩:=g.2;let M:=max Mf Mg
       let N:=max (max Nf Ng) (ke K o (s*x j))
       have Af:s*x j∈jA K o (-(N:jP)):=jG K o jK (by omega) (j0 K o jK _);have hc:∀(h:SB K o n) (Nh:kK),Nh<=N->(∀ u v,(∀ i,u i-v i∈jA K o (Nh:jP))->h.1 u=h.1 v) -> ∀ a b,a-b∈jA K o (N:jP) -> O (s*x j*a)*h.1 (aa x j a)=O (s*x j*b)*h.1 (aa x j b):=fun h Nh sN hNh a b nO=>by
         rw[hNh (aa x j a) (aa x j b) fun i=>by
           by_cases kc:i=j
           · subst kc;simp only[ax];exact lR K o jK (by omega) nO
           · simp only[aY kc,lX,vd]]
         congr 1;exact lv _ _ (by rw[<-lL];simpa using jQ K o jK Af nO)
       have e1:=oS K o jK (ka s j (f+g) x) M N
         (fun t ht=>by
           change O _ * (f.1 _ + g.1 _)=0
           rw[Gs (aa x j t) ⟨j,by rw[ax];exact fun h=>ht (m9 K o jK (by omega) h)⟩,
              QA (aa x j t) ⟨j,by rw[ax];exact fun h=>ht (m9 K o jK (by omega) h)⟩,j2,jV])
         (fun a b nO=>by
           change O _ * (f.1 _ + g.1 _)=O _ * (f.1 _ + g.1 _);rw[lM,lM,hc f Nf (by omega) Js a b nO,hc g Ng (by omega) UT a b nO])
       have e2:=oS K o jK (ka s j f x) M N
         (fun t ht=>by rw[Gs (aa x j t) ⟨j,by rw[ax];exact fun h=>ht (m9 K o jK (by omega) h)⟩,jV])
         (hc f Nf (by omega) Js)
       have e3:=oS K o jK (ka s j g x) M N
         (fun t ht=>by rw[QA (aa x j t) ⟨j,by rw[ax];exact fun h=>ht (m9 K o jK (by omega) h)⟩,jV])
         (hc g Ng (by omega) UT)
       change pm K o jK _ (ka s j (f+g) x)=pm K o jK _ (ka s j f x)+pm K o jK _ (ka s j g x);rw[e1,e2,e3,<-xG];exact l1 K o jK M N fun t _ => lM _ _ _)
     map_smul':=fun c f=>ac (funext fun x=>by
       obtain⟨⟨M,hM⟩,⟨Nf,Js⟩⟩:=f.2;let N:=max Nf (ke K o (s*x j))
       have Af:s*x j∈jA K o (-(N:jP)):=jG K o jK (by omega) (j0 K o jK _);have Qt:∀ a b,a-b∈jA K o (N:jP) -> O (s*x j*a)*f.1 (aa x j a)=O (s*x j*b)*f.1 (aa x j b):=fun a b nO=>by
         rw[Js (aa x j a) (aa x j b) fun i=>by
           by_cases kc:i=j
           · subst kc;simp only[ax];exact lR K o jK (by omega) nO
           · simp only[aY kc,lX,vd]]
         congr 1;exact lv _ _ (by rw[<-lL];simpa using jQ K o jK Af nO)
       change pm K o jK _ (ka s j (c•f) x)=c*pm K o jK _ (ka s j f x)
       rw[oS K o jK (ka s j (c•f) x) M N
           (fun t ht=>by change O _ * (c*f.1 _)=0;rw[hM _ ⟨j,by simpa using ht⟩,jV,jV])
           (fun a b nO=>by
             change O _ * (c*f.1 _)=O _ * (c*f.1 _);rw[nK,Qt a b nO,nK]),
         oS K o jK (ka s j f x) M N
           (fun t ht=>by rw[hM _ ⟨j,by simpa using ht⟩,jV]) Qt,
         <-nX]
       exact l1 K o jK M N fun t _ => by change O _ * (c*f.1 _) = _;ring)}
 have yS:∀(Ep:K->jE) (Jn : ∀ x y,Ep (x+y)=Ep x*Ep y) (EP : ∀ x,jB K x<=1 -> Ep x=1) (FY : ∀ x,¬jB K x<=1 -> ∃ y,jB K y<=1/\Ep (x*y)≠1) (ER : ∀ a b,a-b∈jA K o 0 -> Ep a=Ep b) (j:jF n) (f g1:SB K o n) (Oj:∀(x:jF n->K),qH K o (fun t=>Ep (x j*t)*f.1 (aa x j t))) (CT:∀ x,g1.1 x=pm K o jK _ (Oj x)) (DK:∀(x:jF n->K),qH K o (fun ξ=>Ep (-(x j)*ξ)*g1.1 (aa x j ξ))) (x:jF n->K),pm K o jK _ (DK x)=f.1 x:=fun Ep Jn EP FY ER j f g1 Oj CT DK x=>by
  obtain⟨⟨M,hM⟩,⟨N,hN⟩⟩:=f.2
  have ⟨h0,h1,h2⟩:=oA K o jK Jn EP FY M N
   (f:=fun t=>f.1 (aa x j t))
   (fun t ht=>hM _ ⟨j,by rwa[ax]⟩)
   (fun a b nO=>hN _ _ fun i=>by
     by_cases kc:i=j
     · subst kc;simpa only[ax] using nO
     · simp only[aY kc,lX];exact (jA K o _).zero_mem)
  have H4:∀ ξ,g1.1 (aa x j ξ)=pm K o jK (fun t=>Ep (ξ*t)*f.1 (aa x j t)) ⟨⟨M,fun t ht=>by dsimp only;rw[hM _ ⟨j,by rwa[ax]⟩,jV]⟩,
      ⟨max N (ke K o ξ),fun a b nO=>by
        dsimp only;rw[hN (aa x j a) (aa x j b) fun i=>by
          by_cases kc:i=j
          · subst kc;simp only[ax];exact lR K o jK (lH _ _) nO
          · simp only[aY kc,lX];exact (jA K o _).zero_mem]
        refine jI (· * _) (ER _ _ ?_);rw[<-lL];have Af:=m9 K o jK (lh N (ke K o ξ)) (j0 K o jK ξ);have hm:=jQ K o jK Af nO;rwa[lY] at hm⟩⟩:=fun ξ =>
   (CT _).trans (DP _ _ _ _ (funext fun t=>by simp only[ax,cj]))
  let Kx:=max M (ke K o (x j))
  rw[oS K o jK (DK x) N Kx
   (fun ξ Af=>by rw[(H4 ξ).trans (h0 ξ Af),jV])
   (fun a b nO=>by
     rw[(H4 a).trans ((h1 a b (lR K o jK (lH M _) nO)).trans (H4 b).symm)];refine jI (· * _) (ER _ _ ?_);rw[<-lL];have Hg:=(jA K o (-(Kx:jP))).neg_mem (m9 K o jK (lh _ _) (j0 K o jK (x j)));have hm:=jQ K o jK Hg nO;rwa[lY] at hm)]
  exact (l1 K o jK N Kx fun ξ _ => by rw[H4 ξ]).trans ((h2 (x j)).trans (jI f.1 (Function.update_eq_self j x)))
 have Al:∀(s:K) (hs:s=1\/s = -1) (I4:-s=1 \/ -s = -1) (j:jF n),(sI (-s) I4 j).comp (sI s hs j)=LinearMap.id:=fun s hs I4 j=>bB fun f=>ac (funext fun x=>by
   rcases hs with rfl | rfl
   · have DK:∀ y:jF n->K,qH K o (fun ξ=>O (-(y j)*ξ)*(sI 1 (cq rfl) j f).1 (aa y j ξ)):=fun y=>by simpa only[sf,jT] using ka (-1) j (sI 1 (cq rfl) j f) y
     exact (DP _ _ (ka (-1) j _ x) (DK x) (funext fun ξ=>by ring_nf)).trans
       (yS O kb kn lw lv j f (sI 1 (cq rfl) j f)
         (fun y=>by simpa only[jT] using ka 1 j f y)
         (fun y=>DP _ _ (ka 1 j f y) _ (funext fun t=>by rw[jT]))
         DK x)
   · have Ja : ∀ y:jF n->K,qH K o (fun ξ=>O (-(-(y j)*ξ))*(sI (-1) (cI rfl) j f).1 (aa y j ξ)):=fun y=>by simpa only[sf,mF,jT] using ka 1 j (sI (-1) (cI rfl) j f) y
     exact (DP _ _ (ka (- -1) j _ x) (Ja x) (funext fun ξ=>by ring_nf)).trans
       (yS (fun z=>O (-z)) (fun a b=>by rw[neg_add,kb])
         (fun z hz=>kn (-z) (by rwa[cL]))
         (fun z hz=>let ⟨y,hy,oN⟩:=lw z hz;⟨-y,by rwa[cL],by simpa only[ua,mF] using oN⟩)
         (fun a b nO=>lv (-a) (-b) (by have:=(jA K o 0).neg_mem nO;rwa[show -(a-b) = -a - -b by ring] at this))
         j f (sI (-1) (cI rfl) j f)
         (fun y=>by simpa only[sf,jT] using ka (-1) j f y)
         (fun y=>DP _ _ (ka (-1) j f y) _ (funext fun t=>by ring_nf))
         Ja x))
 let nN:jF n->lD:=fun j=>fZ (sI 1 (cq rfl) j) (sI (-1) (cI rfl) j) (by simpa using Al (-1) (cI rfl) (by simp) j)
   (Al 1 (cq rfl) (cI rfl) j)
 exact⟨ka,nN,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
lemma yy {n:kK} (h2:(2:K)≠0) (o:Kˣ) (jK:jU K o=1)
  (mI:(2:K)⁻¹∈jA K o 0) (O:K->jE) (kb:∀ a b,O (a+b)=O a*O b)
  (kn:∀ a,jB K a<=1 -> O a=1)
  (lw:∀ x,¬jB K x<=1 -> ∃ y,jB K y<=1/\O (x*y)≠1)
  (lv:∀ a b:K,a-b∈jA K o 0 -> O a=O b) (ma:Kˣ->jE)
  (kG:Sp n K->(jF n->K)->(jF n->K)->K)
  (HK:∀ g x y,kG g x y=(2:K)⁻¹*(jD x ((kL g*(jL g)⁻¹).mulVec x)-2*jD x (((jL g)⁻¹)ᵀ.mulVec y)+jD y (((jL g)⁻¹*kx g).mulVec y))) :
  let _:k6 (SB K o n):=kS K o jK n
  let _:pa jE (SB K o n):=ml K o jK n
  ∃(hk:∀(g:Sp n K) (f:SB K o n) (x:jF n->K),wK K o n (fun y=>O (kG g x y)*f.1 y))
    (_:∀(g:Sp n K),g∈j4 n K -> ∀(f:SB K o n) (M N sR lq:kK),(∀ y:jF n->K,(∃ i,y i∉jA K o (-(M:jP)))->f.1 y=0)->(∀ mE mi:jF n->K,(∀ i,mE i-mi i∈jA K o (N:jP))->f.1 mE=f.1 mi)->N<=sR->(∀ a b,((jL g)⁻¹*kx g) a b∈jA K o ((M:jP)-(sR:jP)))->(∀ a b,jL g a b∈jA K o ((sR:jP)-(lq:jP))) -> ∀ x:jF n->K,(∃ i,x i∉jA K o (-(lq:jP)))->qz K o jK (fun y=>O (kG g x y)*f.1 y) (hk g f x)=0)
    (Ms:∀ g,g∈j4 n K->(SB K o n →ₗ[jE] SB K o n)),
    ∀ g (hg:g∈j4 n K) f x,(Ms g hg f).1 x =
      ma (ag (jL g).det (isUnit_iff_ne_zero.mp hg))*qz K o jK _ (hk g f x):=by
 classical
 intro _ _;have ko:∀(g:Sp n K) (f:SB K o n) (x:jF n->K),wK K o n (fun y=>O (kG g x y)*f.1 y):=fun g f x=>by
  obtain⟨⟨M,hM⟩,⟨N,hN⟩⟩:=f.2;let C:=jL g;let R:=C⁻¹*kx g
  let mx:=(an:ld (jF n)).sup fun i=>ke K o (x i)
  let oy:=max N (max (lf K o R+M) (lf K o C⁻¹+mx))
  refine⟨⟨M,fun y hy=>by dsimp only;rw[hM y hy,jV]⟩,⟨oy,fun mE mi hy => ?_⟩⟩;by_cases h1:∀ i,mE i∈jA K o (-(M:jP))
  · have h2:∀ i,mi i∈jA K o (-(M:jP)):=fun i=>by
      have hd:mE i-mi i∈jA K o (-(M:jP)):=jG K o jK (by omega) (hy i);simpa using (jA K o (-(M:jP))).sub_mem (h1 i) hd
    dsimp only;rw[hN mE mi fun i=>jG K o jK (by omega) (hy i)];congr 1;refine lv _ _ ?_;have pG:kG g x mE-kG g x mi = -jD x ((C⁻¹)ᵀ.mulVec (mE-mi))+(2:K)⁻¹*(jD mE (R.mulVec mE)-jD mi (R.mulVec mi)):=by simp only[HK,dI,o9];have _ := h2;dsimp only[C,R];field_simp;ring
    rw[pG];refine (jA K o 0).add_mem ((jA K o 0).neg_mem ?_) ?_
    · refine lp K o _ _ _ fun i _ => ?_
      have JQ:x i∈jA K o (-(mx:jP)):=jG K o jK (by
        have:ke K o (x i)<=mx :=
          b7 (f:=fun r=>ke K o (x r)) (ae i)
        omega) (j0 K o jK (x i))
      have Sb:((C⁻¹)ᵀ.mulVec (mE-mi)) i∈jA K o (-(lf K o C⁻¹:jP)+(oy:jP)):=la K o jK (fun a b=>kj K o jK C⁻¹ b a) hy i;exact jG K o jK (by omega) (jQ K o jK JQ Sb)
    · exact jG K o jK (by omega) (jQ K o jK mI
        (l0 K o jK (kj K o jK R) h1 h2 hy))
  · push Not at h1;obtain⟨i,hi⟩:=h1
    have PV:mi i∉jA K o (-(M:jP)):=fun h=>hi (by
      simpa using (jA K o (-(M:jP))).add_mem (jG K o jK (by omega) (hy i)) h)
    dsimp only;rw[hM mE ⟨i,hi⟩,hM mi ⟨i,PV⟩,jV,jV]
 have ow:∀(g:Sp n K) (hg:g∈j4 n K) (f:SB K o n) (M N sR lq:kK),(∀ y,(∃ i,y i∉jA K o (-(M:jP)))->f.1 y=0)->(∀ mE mi,(∀ i,mE i-mi i∈jA K o (N:jP))->f.1 mE=f.1 mi)->N<=sR->(∀ a b,(((jL g)⁻¹*kx g) a b)∈jA K o ((M:jP)-(sR:jP)))->(∀ a b,(jL g) a b∈jA K o ((sR:jP)-(lq:jP))) -> ∀ x:jF n->K,(∃ i,x i∉jA K o (-(lq:jP)))->qz K o jK _ (ko g f x)=0:=by
  intro g hg f M N sR lq hM hN hNN Ty TW x ⟨nW,FB⟩;let C:=jL g;let R:=C⁻¹*kx g
  have LR:Rᵀ=R:=kX hg;have ⟨kV,Oo⟩:∃ kV,((C⁻¹).mulVec x) kV∉jA K o (-(sR:jP)):=by
    by_contra n9;push Not at n9;apply FB;have EF:x nW=(C.mulVec ((C⁻¹).mulVec x)) nW:=by rw[cl,bD C hg,hJ]
    rw[EF];have hm:=la K o jK TW n9 nW;rwa[show (sR:jP)-(lq:jP) + -(sR:jP) = -(lq:jP) by ring] at hm
  let mx:=(an:ld (jF n)).sup fun i=>ke K o (x i)
  let tl:=max sR (max (lf K o R+M) (lf K o C⁻¹+mx))
  have mT:=qo K o jK (ko g f x) M tl
    (fun y hy=>by rw[hM y hy,jV])
    (fun mE mi hy=>by
      by_cases h1:∀ i,mE i∈jA K o (-(M:jP))
      · have h2:∀ i,mi i∈jA K o (-(M:jP)):=fun i=>by
          simpa using (jA K o (-(M:jP))).sub_mem (h1 i) (jG K o jK (by omega) (hy i))
        rw[hN mE mi fun i=>jG K o jK (by omega) (hy i)];congr 1;refine lv _ _ ?_;have hd:kG g x mE-kG g x mi = -jD x ((C⁻¹)ᵀ.mulVec (mE-mi))+(2:K)⁻¹*(jD mE (R.mulVec mE)-jD mi (R.mulVec mi)):=by simp only[HK,dI,o9];have _ := h2;field_simp;ring
        rw[hd];refine (jA K o 0).add_mem ((jA K o 0).neg_mem ?_) ?_
        · refine lp K o _ _ _ fun i _ => ?_
          have JQ:x i∈jA K o (-(mx:jP)):=jG K o jK (by
            have:ke K o (x i)<=mx :=
              b7 (f:=fun r=>ke K o (x r)) (ae i)
            omega) (j0 K o jK (x i))
          exact jG K o jK (by omega) (jQ K o jK JQ
            (la K o jK (fun a b=>kj K o jK C⁻¹ b a) hy i))
        · exact jG K o jK (by omega) (jQ K o jK mI
            (l0 K o jK (kj K o jK R) h1 h2 hy))
      · push Not at h1;obtain⟨i,hi⟩:=h1
        have PV:mi i∉jA K o (-(M:jP)):=fun h=>hi (by
          simpa using (jA K o (-(M:jP))).add_mem (jG K o jK (by omega) (hy i)) h)
        rw[hM mE ⟨i,hi⟩,hM mi ⟨i,PV⟩,jV,jV])
  rw[mT,rz K o jK kV M tl];suffices ∀ c' : { i:jF n // i≠kV}->kg K o (-(M:jP)) (tl:jP),kC K o jK M tl (fun t=>O (kG g x (fun i=>if h:i=kV then t else (ab (c' ⟨i,h⟩)).1))*f.1 (fun i=>if h:i=kV then t else (ab (c' ⟨i,h⟩)).1))=0 by simp[this]
  intro c';let y0:jF n->K:=fun i=>if h:i=kV then 0 else (ab (c' ⟨i,h⟩)).1
  let ξ:K:=-((C⁻¹).mulVec x) kV
  have G6:ξ∉jA K o (-(sR:jP)):=fun h=>Oo (by simpa[ξ] using (jA K o (-(sR:jP))).neg_mem h);have ML:ξ∈jA K o (-(tl:jP)):=by
    refine (jA K o (-(tl:jP))).neg_mem (jG K o jK (show (-(lf K o C⁻¹:jP)) + -(mx:jP) >= -(tl:jP) by omega)
      (la K o jK (kj K o jK C⁻¹) (fun i => ?_) kV))
    exact jG K o jK (by
      have:ke K o (x i)<=mx :=
        b7 (f:=fun r=>ke K o (x r)) (ae i)
      omega) (j0 K o jK (x i))
  let yt:K->jF n->K:=fun t i=>if h:i=kV then t else (ab (c' ⟨i,h⟩)).1
  let fn:K->jE:=fun t =>
    if ht:t∈jA K o (-(M:jP)) then O ((2:K)⁻¹*(jD x ((kL g*C⁻¹).mulVec x)-2*jD x ((C⁻¹)ᵀ.mulVec y0)+jD (yt t) (R.mulVec (yt t))))*f.1 (yt t)
    else 0
  have DU:∀ a b:K,a-b∈jA K o (sR:jP)->fn a=fn b:=fun a b nO=>by
    have hm:a-b∈jA K o (-(M:jP)):=jG K o jK (by omega) nO
    have uF:a∈jA K o (-(M:jP))↔b∈jA K o (-(M:jP)):=⟨fun ha=>by simpa using (jA K o (-(M:jP))).sub_mem ha hm,
       fun hb=>by simpa using (jA K o (-(M:jP))).add_mem hm hb⟩
    by_cases ha:a∈jA K o (-(M:jP))
    · have hb:=uF.mp ha;simp only[fn,rp ha,rp hb]
      have hya:∀ i,yt a i∈jA K o (-(M:jP)):=fun i=>by
        by_cases h:i=kV
        · subst h;simpa[yt] using ha
        · dsimp only[yt];rw[tm h];exact (ab (c' ⟨i,h⟩)).2
      have hyb:∀ i,yt b i∈jA K o (-(M:jP)):=fun i=>by
        by_cases h:i=kV
        · subst h;simpa[yt] using hb
        · dsimp only[yt];rw[tm h];exact (ab (c' ⟨i,h⟩)).2
      have MT:∀ i,yt a i-yt b i∈jA K o (sR:jP):=fun i=>by
        by_cases h:i=kV
        · subst h;simpa[yt] using nO
        · simp[yt,h,(jA K o _).zero_mem]
      rw[hN _ _ fun i=>jG K o jK (by omega) (MT i)];congr 1;refine lv _ _ ?_;have hq:=l0 K o jK Ty hya hyb MT;have OX:(2:K)⁻¹*(jD x ((kL g*C⁻¹).mulVec x)-2*jD x ((C⁻¹)ᵀ.mulVec y0)+jD (yt a) (R.mulVec (yt a)))-(2:K)⁻¹*(jD x ((kL g*C⁻¹).mulVec x)-2*jD x ((C⁻¹)ᵀ.mulVec y0)+jD (yt b) (R.mulVec (yt b)))=(2:K)⁻¹*(jD (yt a) (R.mulVec (yt a))-jD (yt b) (R.mulVec (yt b))):=by ring
      rw[OX];exact jG K o jK (by omega) (jQ K o jK mI hq)
    · simp[fn,ha,mt uF.mpr ha]
  refine (l1 K o jK M tl (g:=fun t=>O (ξ*t)*fn t) fun t ht => ?_).trans
    (tg K o jK kb kn lw M (show sR<=tl by omega) DU ML G6)
  simp only[fn,rp ht,<-jC,<-kb];congr 2;have hyt:yt t=y0+bo kV t:=by ext i;by_cases h:i=kV <;> simp[yt,y0,h]
  have Le:jD x ((C⁻¹)ᵀ.mulVec (yt t))=jD x ((C⁻¹)ᵀ.mulVec y0)+((C⁻¹).mulVec x) kV*t:=by
    rw[hyt,fG,ro];congr 1;simp only[bb,jD,cg,GE,jV,c6,ae,↓reduceIte];rw[dq];refine aj rfl fun r _ => by change x r*(C⁻¹ kV r*t)=C⁻¹ kV r*x r*t;ring
  rw[HK];dsimp only[ξ];change (2:K)⁻¹*(_-2*jD x ((C⁻¹)ᵀ.mulVec (yt t)) + _) = _;rw[Le];field_simp[h2];ring
 have D9:∀(g:Sp n K) (hg:g∈j4 n K) (f:SB K o n),wK K o n (fun x=>ma (ag (jL g).det (isUnit_iff_ne_zero.mp hg))*qz K o jK _ (ko g f x)):=fun g hg f=>by
  obtain⟨⟨M,hM⟩,⟨N,hN⟩⟩:=f.2;let C:=jL g;let S:=kL g*C⁻¹;let R:=C⁻¹*kx g
  let sR:=max N (lf K o R+M)
  let lq:=lf K o C+sR
  have q2:∀ x,(∃ i,x i∉jA K o (-(lq:jP)))->qz K o jK _ (ko g f x)=0:=ow g hg f M N sR lq hM hN (lH _ _) (fun a b=>jG K o jK (by omega) (kj K o jK R a b))
      (fun a b=>jG K o jK (by omega) (kj K o jK C a b))
  let oy:=max (lf K o S+lq) (lf K o C⁻¹+M)
  refine⟨⟨lq,fun x hx=>by dsimp only;rw[q2 x hx,jV]⟩,⟨oy,fun mY nG hx => ?_⟩⟩;by_cases h1:∀ i,mY i∈jA K o (-(lq:jP))
  · have h2:∀ i,nG i∈jA K o (-(lq:jP)):=fun i=>by
      simpa using (jA K o (-(lq:jP))).sub_mem (h1 i) (jG K o jK (by omega) (hx i))
    let tl:=max N (max (lf K o R+M) (lf K o C⁻¹+lq))
    have FQ:∀ z:jF n->K,(∀ i,z i∈jA K o (-(lq:jP)))->qz K o jK _ (ko g f z)=l4 K o jK n M tl (fun y=>O (kG g z y)*f.1 y):=fun z hz=>qo K o jK (ko g f z) M tl
        (fun y hy=>by rw[hM y hy,jV])
        (fun mE mi hy=>by
          by_cases ys:∀ i,mE i∈jA K o (-(M:jP))
          · have JP:∀ i,mi i∈jA K o (-(M:jP)):=fun i=>by
              simpa using (jA K o (-(M:jP))).sub_mem (ys i) (jG K o jK (by omega) (hy i))
            rw[hN mE mi fun i=>jG K o jK (by omega) (hy i)];congr 1;refine lv _ _ ?_;have hd:kG g z mE-kG g z mi = -jD z ((C⁻¹)ᵀ.mulVec (mE-mi))+(2:K)⁻¹*(jD mE (R.mulVec mE)-jD mi (R.mulVec mi)):=by simp only[HK,dI,o9];have _ := h2;field_simp;ring
            rw[hd];refine (jA K o 0).add_mem ((jA K o 0).neg_mem ?_) ?_
            · exact lp K o _ _ _ fun i _ => jG K o jK (by omega)
               (jQ K o jK (hz i)
                (la K o jK (fun a b=>kj K o jK C⁻¹ b a) hy i))
            · exact jG K o jK (by omega) (jQ K o jK mI
               (l0 K o jK (kj K o jK R) ys JP hy))
          · push Not at ys;obtain⟨i,hi⟩:=ys
            have Bx:mi i∉jA K o (-(M:jP)):=fun h=>hi (by
              simpa using (jA K o (-(M:jP))).add_mem (jG K o jK (by omega) (hy i)) h)
            rw[hM mE ⟨i,hi⟩,hM mi ⟨i,Bx⟩,jV,jV])
    show ma (ag (jL g).det (isUnit_iff_ne_zero.mp hg))*qz K o jK _ (ko g f mY)=ma (ag (jL g).det (isUnit_iff_ne_zero.mp hg))*qz K o jK _ (ko g f nG)
    refine jI (ma (ag (jL g).det (isUnit_iff_ne_zero.mp hg)) * ·) ?_;rw[FQ mY h1,FQ nG h2];have ⟨Qn,_⟩:=kJ K o jK (show (-(M:jP))<=(tl:jP) by omega);let _ := ar (kg K o (-(M:jP)) (tl:jP))
    simp only[l4];congr 1;refine aj rfl fun c _ => ?_;congr 1;let y:jF n->K:=fun i=>(ab (c i)).1
    have hy:∀ i,y i∈jA K o (-(M:jP)):=fun i=>(ab (c i)).2;refine lv _ _ ?_;have hd:kG g mY y-kG g nG y=(2:K)⁻¹*(jD mY (S.mulVec mY)-jD nG (S.mulVec nG))-jD (mY-nG) ((C⁻¹)ᵀ.mulVec y):=by simp only[HK,sub_dotProduct];have _ := h2;dsimp only[C,S];field_simp;ring
    rw[hd]
    refine (jA K o 0).sub_mem
      (jG K o jK (by dsimp only[oy];push_cast;omega) (jQ K o jK mI
        (l0 K o jK (kj K o jK S) h1 h2 hx))) ?_
    refine lp K o _ _ _ fun i _ => jG K o jK (by dsimp only[oy];push_cast;omega)
        (jQ K o jK (hx i)
          (la K o jK (fun a b=>kj K o jK C⁻¹ b a) hy i))
  · push Not at h1;obtain⟨i,hi⟩:=h1
    have PV:nG i∉jA K o (-(lq:jP)):=fun h=>hi (by
      simpa using (jA K o (-(lq:jP))).add_mem (jG K o jK (by omega) (hx i)) h)
    change ma _ * qz K o jK _ _ = ma _ * qz K o jK _ _;rw[q2 mY ⟨i,hi⟩,q2 nG ⟨i,PV⟩,jV]
 let kF:∀ g,g∈j4 n K->(SB K o n →ₗ[jE] SB K o n):=fun g hg =>
  { toFun:=fun f=>⟨fun x=>ma (ag (jL g).det (isUnit_iff_ne_zero.mp hg))*qz K o jK _ (ko g f x),D9 g hg f⟩
    map_add':=fun Ch Cg=>ac (funext fun x=>by
      let M:=max (ko g Ch x).1.choose (max (ko g Cg x).1.choose (ko g (Ch+Cg) x).1.choose)
      let N:=max (ko g Ch x).2.choose (max (ko g Cg x).2.choose (ko g (Ch+Cg) x).2.choose)
      have he:∀ h:SB K o n,(ko g h x).1.choose<=M->(ko g h x).2.choose<=N->qz K o jK _ (ko g h x)=l4 K o jK n M N (fun y=>O (kG g x y)*h.1 y):=fun h h1 h2=>qo K o jK (ko g h x) M N
          (fun y ⟨i,hi⟩=>(ko g h x).1.choose_spec y ⟨i,fun hm=>hi (jG K o jK (by omega) hm)⟩)
          (fun a b nO=>(ko g h x).2.choose_spec a b fun i=>jG K o jK (by omega) (nO i))
      change ma _ * qz K o jK _ _ = ma _ * qz K o jK _ _ + ma _ * qz K o jK _ _
      rw[he (Ch+Cg) (by omega) (by omega),he Ch (by omega) (by omega),
        he Cg (by omega) (by omega),<-lM];congr 1
      have ⟨Qn,_⟩:=kJ K o jK (show (-(M:jP))<=(N:jP) by omega);let _ := ar (kg K o (-(M:jP)) (N:jP))
      simp only[l4];rw[<-lM,<-bc];exact jI (_ * ·) (aj rfl fun c _ => lM _ (Ch.1 _) (Cg.1 _)))
    map_smul':=fun a f=>ac (funext fun x=>by
      let M:=max (ko g f x).1.choose (ko g (a•f) x).1.choose
      let N:=max (ko g f x).2.choose (ko g (a•f) x).2.choose
      have he:∀ h:SB K o n,(ko g h x).1.choose<=M->(ko g h x).2.choose<=N->qz K o jK _ (ko g h x)=l4 K o jK n M N (fun y=>O (kG g x y)*h.1 y):=fun h h1 h2=>qo K o jK (ko g h x) M N
          (fun y ⟨i,hi⟩=>(ko g h x).1.choose_spec y ⟨i,fun hm=>hi (jG K o jK (by omega) hm)⟩)
          (fun u v Ri=>(ko g h x).2.choose_spec u v fun i=>jG K o jK (by omega) (Ri i))
      change ma _ * qz K o jK _ _ = a*(ma _ * qz K o jK _ _);rw[he (a•f) (by omega) (by omega),he f (by omega) (by omega)];have ⟨Qn,_⟩:=kJ K o jK (show (-(M:jP))<=(N:jP) by omega);let _ := ar (kg K o (-(M:jP)) (N:jP));simp only[l4]
      have:∑ c:jF n->kg K o (-(M:jP)) (N:jP),O (kG g x fun i=>(ab (c i)).1)*(a*f.1 fun i=>(ab (c i)).1) =
          a * ∑ c:jF n->kg K o (-(M:jP)) (N:jP),
          O (kG g x fun i=>(ab (c i)).1)*f.1 fun i=>(ab (c i)).1:=by
        rw[aS];exact aj rfl fun c _ => by ring
      change ma _ * (_ * ∑ c,O _ * (a*f.1 _)) = _;rw[this];ring)}
 exact⟨ko,ow,kF,fun _ _ _ _ => rfl⟩
lemma yz {n:kK} (kf:2 < jY K) (h2:(2:K)≠0)
  (o:Kˣ) (jK:jU K o=1) (O:K->jE) (oX:O 0=1)
  (kb:∀ a b,O (a+b)=O a*O b) (mO:∀ a,star (O a)=O (-a))
  (kn:∀ a,jB K a<=1 -> O a=1) (n8:O ((o⁻¹:Kˣ):K)≠1)
  (rK:(nd K o O)^2=(if kd K (-1) then (-1:jE) else 1)) :
  let _:k6 (SB K o n):=kS K o jK n
  let _:pa jE (SB K o n):=ml K o jK n
  let lD:Type u:=SB K o n ≃ₗ[jE] SB K o n
  let ma:Kˣ->jE:=fun d=>(if Odd (jU K d) then nd K o O else 1)*(pc K)^(jU K d)
  ∀(qL:lB n K->lD)
    (_:∀ B f x,(qL B f).1 x=O ((2:K)⁻¹*jD x (B.1.mulVec x))*f.1 x)
    (ka:∀(s:K) (j:jF n) (f:SB K o n) (x:jF n->K),qH K o (fun t=>O (s*x j*t)*f.1 (aa x j t)))
    (nN:jF n->lD)
    (_:∀ j f x,((nN j)⁻¹ f).1 x=pm K o jK _ (ka (-1) j f x))
    (kl:pF (Sp n K×lD))
    (_:∀ B,(mP B.1 B.2,qL B)∈kl) (_:∀ j,(nw j,nN j)∈kl)
    (hW:jF n->Kˣ->lD) (_:∀ j a,(mm (kP j a),hW j a)∈kl)
    (_:∀(j:jF n) (a:Kˣ) (f:SB K o n) (x:jF n->K),(hW j a f).1 x=(pc K)^(-jU K a)*lg K o jK O a⁻¹*f.1 (aa x j ((a:K)*x j)))
    (A:ad (jF n) K),
    ∃(T:lD) (c:jE),(mm A,T)∈kl/\c≠0/\(∀ f x,(T f).1 x=c*f.1 (A.1ᵀ.mulVec x))/\(∃ Z:jE,(Z=1\/Z = -1)/\c=Z*ma A.det⁻¹):=by
 classical
 have _:ll 𝓀[K]:=ar 𝓀[K];have _:rs K:=ok K;intro _ _ lD ma qL pV ka nN ol kl rj pZ hW uY pC
 have DZ:∀{i j:jF n} (kc:i≠j) (t:K),
    let eW:lD:=(nN j)⁻¹*qL ⟨-n7 kc t,by rw[bE,lz]⟩*nN j
    (mm (nI kc t),eW)∈kl /\
    ∀(f:SB K o n) (x:jF n->K),(eW f).1 x=f.1 ((nI kc t).1ᵀ.mulVec x):=by
  intro i j kc t eW;have hm:(mm (nI kc t),eW)∈kl:=by
    have hw:(nw j,nN j)∈kl:=pZ j
    have hn:(mP (-n7 kc t) (by rw[bE,lz]),
        qL ⟨-n7 kc t,by rw[bE,lz]⟩)∈kl :=
      rj ⟨-n7 kc t,by rw[bE,lz]⟩
    have hg:(nw j)⁻¹*mP (-n7 kc t) (by rw[bE,lz])*nw j =
        mm (nI kc t):=by rw[<-qI kc t];group
    simpa only[bx,cP,hg] using
      kl.mul_mem (kl.mul_mem (kl.inv_mem hw) hn) hw
  refine⟨hm,fun f x => ?_⟩;let g1:=nN j f
  let g2:=qL ⟨-n7 kc t,by rw[bE,lz]⟩ g1
  have E8:∀ u:K,(2:K)⁻¹*jD (aa x j u) ((-n7 kc t).mulVec (aa x j u)) = -(t*x i)*u:=fun u=>by
    simp only[jD,bb,eY,n7,bs,av,ah,mJ];rw[<-bf _ _ (ae i),<-bf _ _ (bv.mpr ⟨kc.symm,ae j⟩)]
    have hz:∑ r∈(an.erase i).erase j,aa x j u r * ∑ c,-(t*((if i=r/\j=c then 1 else 0)+if j=r/\i=c then 1 else 0))*aa x j u c=0 :=
      aL fun r hr=>by have h1:i≠r:=bA (bv.mp (gv hr)).1;have h2:j≠r:=bA (bv.mp hr).1;simp[h1,h2]
    rw[hz,j2];have si:∑ c,-(t*((if i=i/\j=c then 1 else 0)+if j=i/\i=c then 1 else 0))*aa x j u c = -(t*u):=by
      rw[ap j]
      · simp[kc.symm]
      · intro c _ qe;simp[bA qe,kc.symm]
      · intro h;exact lV (ae j) h
    have sj:∑ c,-(t*((if i=j/\j=c then 1 else 0)+if j=j/\i=c then 1 else 0))*aa x j u c = -(t*x i):=by
      rw[ap i]
      · simp[kc]
      · intro c _ ye;simp[bA ye,kc]
      · intro h;exact lV (ae i) h
    rw[si,sj];simp[kc];have _ := h2;field_simp;ring
  have EU:((nN j)⁻¹ g2).1 x=((nN j)⁻¹ g1).1 (aa x j (x j+t*x i)):=by
    rw[ol,ol];have DP:∀(F G:K->jE) hF hG,F=G->pm K o jK F hF=pm K o jK G hG:=fun F _ _ _ h=>by subst h;rfl
    refine DP _ _ _ _ (funext fun u => ?_);have SA:g2.1 (aa x j u)=O (-(t*x i)*u)*g1.1 (aa x j u):=by dsimp only[g2];rw[pV,E8 u]
    rw[SA,<-jC,<-kb,ax,cj];congr 2;ring
  have Sb:aa x j (x j+t*x i)=(nI kc t).1ᵀ.mulVec x:=by
    ext r;rw[lN];simp only[bb,jD,aZ];by_cases nY:r=j
    · subst r
      simp only[ax,av,ly,bc,ak,Bl,jT,ky,c6,ae,↓reduceIte];congr 1;rw[ap i (fun b _ hb=>by simp[hb.symm]) (by simp)];simp
    · simp only[aY nY,av,ly,bc,ak,Bl,jT,ky,c6,ae,↓reduceIte]
      suffices hz:∑ b:jF n,aH i j t b r*x b=0 by rw[hz,j2]
      exact aL fun b _ => by simp[bA nY]
  change ((nN j)⁻¹ g2).1 x = _;rw[EU];have JS:(nN j)⁻¹ (nN j f)=f:=(nN j).symm_apply_apply f;rw[JS,Sb]
 have wv:∀ A:ad (jF n) K,∃(T:lD) (c:jE),(mm A,T)∈kl/\c≠0/\(∀ f x,(T f).1 x=c*f.1 (A.1ᵀ.mulVec x))/\(∃ Z:jE,(Z=1\/Z = -1)/\c=Z*(ma A.det⁻¹)):=fun A=>by
  have A0:∀ u v:Kˣ,∃ Z:jE,(Z=1\/Z = -1)/\ma u*ma v=Z*ma (u*v):=fun u v=>by
    have uW:(pc K)^jU K u*(pc K)^jU K v=(pc K)^jU K (u*v):=by rw[kT K,wM (oL K)]
    dsimp only[ma]
    rcases dg (jU K u) with eu | ou <;>
      rcases dg (jU K v) with ev | ov
    · exact⟨1,cq rfl,by rw[jS (aK.mpr eu),jS (aK.mpr ev),
        kT K,jS (aK.mpr (eu.add ev)),<-kT K,<-uW];ring⟩
    · exact⟨1,cq rfl,by rw[jS (aK.mpr eu),kE ov,
        kT K,kE (eu.add_odd ov),<-kT K,<-uW];ring⟩
    · exact⟨1,cq rfl,by rw[kE ou,jS (aK.mpr ev),
        kT K,kE (ou.add_even ev),<-kT K,<-uW];ring⟩
    · refine⟨if kd K (-1) then -1 else 1,by split_ifs<;>simp,?_⟩
      rw[kE ou,kE ov,kT K,jS (aK.mpr (ou.add_odd ov)),<-kT K,<-uW,<-rK];ring
  have hA:A∈aV
      ({ g | ∃(j:jF n) (a:Kˣ),g=kP j a} ∪
       { g | ∃(i j:jF n) (kc:i≠j) (t:K),g=nI kc t}):=by
    rw[nP];exact dN A
  refine bC ?_
    ⟨1,1,by rw[kD];exact kl.one_mem,p4,fun f x=>by simp[bF];rfl,1,cq rfl,by simp[ma]⟩
    (fun vc GC _ _ ⟨tK,m6,Fp,y3,Ge,sY,wk,AM⟩ ⟨t4,xb,Oa,O7,Pq,zY,Bv,FL⟩=>by
      obtain⟨xz,zh,CU⟩:=A0 vc.det⁻¹ GC.det⁻¹
      refine⟨tK*t4,m6*xb,by simpa only[jM,<-bx] using kl.mul_mem Fp Oa,
        l7 y3 O7,fun f x => ?_,sY*zY*xz,
        by rcases wk with rfl | rfl<;>rcases Bv with rfl | rfl<;>rcases zh with rfl | rfl<;>simp,?_⟩
      · change (tK (t4 f)).1 x = _;rw[Ge,Pq,cl,<-aQ,aN,jC]
      · rw[AM,FL,show (vc*GC).det⁻¹=vc.det⁻¹*GC.det⁻¹ by rw[jM,l8,kq]]
        calc sY*ma vc.det⁻¹*(zY*ma GC.det⁻¹)=sY*zY*(ma vc.det⁻¹*ma GC.det⁻¹):=by ring
          _ = _ := by rw[CU];ring)
    (fun vc _ ⟨tK,m6,Fp,y3,Ge,sY,wk,AM⟩=>by
      obtain⟨xz,zh,CU⟩:=A0 vc.det⁻¹ vc.det;have R5:ma 1=1:=by simp[ma]
      rw[o8,R5,jW] at CU
      refine⟨tK⁻¹,m6⁻¹,by simpa only[kO,<-cP] using kl.inv_mem Fp,
        me y3,fun f x => ?_,sY*xz,
        by rcases wk with rfl | rfl<;>rcases zh with rfl | rfl<;>simp,?_⟩
      · have:=Ge (tK⁻¹ f) ((vc⁻¹).1ᵀ.mulVec x)
        have Rn:tK (tK⁻¹ f)=f:=tK.apply_symm_apply f;rw[Rn,cl,<-aQ,show (vc⁻¹).1*vc.1=1 from jI cG (o8 vc),ca,hJ] at this;rw[this,GG y3]
      · rw[kO,ny];apply tM y3
        rw[n1 y3,AM]
        rw[show sY*ma vc.det⁻¹*(sY*xz*ma vc.det) =
         (sY*sY)*(xz*(ma vc.det⁻¹*ma vc.det)) by ring,CU,
         show (sY*sY)*(xz*xz)=1 by
          rcases wk with rfl | rfl<;>rcases zh with rfl | rfl<;>norm_num]) hA
  rintro _ (⟨j,a,rfl⟩ | ⟨i,j,kc,t,rfl⟩)
  · have u8:(kP j a).det=a:=by
      ext;change (ao (aa (1:jF n->K) j (a:K))).det=(a:K);rw[fo];simp[gk]
    let sa:jE:=if Odd (jU K a⁻¹) then (if kd K (jJ K (show jU K (a⁻¹ * o ^ (-jU K a⁻¹))=0 by
        rw[kT K,k4 K,jK];omega)) then -1 else 1) else 1
    refine⟨hW j a,(pc K)^(-jU K a)*lg K o jK O a⁻¹,uY j a,l7 (zpow_ne_zero _ (oL K)) (wI K kf o jK oX kb mO kn n8 a⁻¹),fun f x => ?_,sa,by dsimp only[sa];split_ifs<;>simp,?_⟩
    · rw[pC];refine jI (_ * ·) (jI f.1 (funext fun r => ?_))
      change aa x j ((a:K)*x j) r=((ao (aa (1:jF n->K) j (a:K)))ᵀ.mulVec x) r;rw[bt,Matrix.mulVec_diagonal];by_cases nY:r=j<;>simp[nY]
    · rw[u8];dsimp only[ma,lg,sa]
      by_cases ho:Odd (jU K a⁻¹)
      · simp only[kE ho]
        set b:Bool:=kd K (jJ K (show jU K (a⁻¹ * o ^ (-jU K a⁻¹))=0 by
         rw[kT K,k4 K,jK];omega))
        cases b<;>simp only[bg,↓reduceIte,oC K]<;>ring
      · have ho' : ¬Odd (-jU K a):=by rwa[oC K] at ho
        simp only[oC K,jS ho',jT,jW]
  · obtain⟨hm,hap⟩:=DZ kc t
    have u8:(nI kc t).det=1:=by
      ext;change (nI kc t).1.det=1;rw[lN];rcases nm kc with oz | t8
      · rw[fK (fun r c (D1:c < r)=>by
         rw[av,aA D1.ne',kv,ah];exact jS fun h:i=r/\j=c=>not_lt.mpr oz.le (h.1 ▸ h.2 ▸ D1))]
        exact c7 fun r _ => by simp only[av,a0,ah,jS (fun h:i=r/\j=r=>kc (h.1.trans h.2.symm)),j2]
      · rw[ck _ (fun r c (ph:r < c)=>by
         rw[av,aA ph.ne,kv,ah];exact jS fun h:i=r/\j=c=>not_lt.mpr t8.le (h.1 ▸ h.2 ▸ ph))]
        exact c7 fun r _ => by simp only[av,a0,ah,jS (fun h:i=r/\j=r=>kc (h.1.trans h.2.symm)),j2]
    exact⟨_,1,hm,p4,fun f x=>by simp[hap],1,cq rfl,by simp[u8,ma]⟩
 exact wv
lemma wf {n:kK} (o:Kˣ) (jK:jU K o=1) (O:K->jE)
  (kb:∀ a b,O (a+b)=O a*O b) (kn:∀ a,jB K a<=1 -> O a=1)
  (lw:∀ x,¬jB K x<=1 -> ∃ y,jB K y<=1/\O (x*y)≠1)
  (n2:∀ z∈jA K o 0,O z=1) :
  let _:k6 (SB K o n):=kS K o jK n
  let _:pa jE (SB K o n):=ml K o jK n
  ∀(ka:∀(s:K) (j:jF n) (f:SB K o n) (x:jF n->K),qH K o (fun t=>O (s*x j*t)*f.1 (aa x j t)))
   (nN:jF n->(SB K o n ≃ₗ[jE] SB K o n))
   (_:∀ j f x,(nN j f).1 x=pm K o jK _ (ka 1 j f x))
   (ind0:SB K o n) (_:∀ y,ind0.1 y=if ∀ i,y i∈jA K o 0 then 1 else 0)
   (l:oe (jF n)),((l.map nN).prod) ind0=ind0:=by
 classical
 intro _ _ ka nN nJ ind0 xX;have GK:∀ l:oe (jF n),(((l.map nN).prod) (ind0))=ind0:=fun l=>by
  induction l with
  | nil=>rfl
  | cons j l ih =>
   change nN j ((l.map nN).prod (ind0)) = _;rw[ih];apply ac;ext z;rw[nJ,xX z];have OM:∀ a b:K,a-b∈jA K o 0->(a∈jA K o 0↔b∈jA K o 0):=fun a b nO=>⟨fun ha=>by have:=(jA K o 0).sub_mem ha nO;rwa[sub_sub_cancel] at this,fun hb=>by have:=(jA K o 0).add_mem nO hb;rwa[wN] at this⟩
   obtain⟨Bj,_,_⟩:=oA K o jK kb kn lw 0 0
     (f:=fun t=>(ind0).1 (aa z j t))
     (fun t ht=>(xX _).trans (jS fun n9=>ht (by simpa only[ax,dL,oG] using n9 j)))
     (fun a b nO=>by
       simp only[xX,dL] at nO ⊢;have he:(∀ i,aa z j a i∈jA K o 0)↔(∀ i,aa z j b i∈jA K o 0):=forall_congr' fun i=>by
           by_cases kc:i=j
           · subst kc;simpa only[ax] using OM a b nO
           · simp only[aY kc]
       by_cases ha:∀ i,aa z j a i∈jA K o 0
       · rw[kE ha,kE (he.mp ha)]
       · rw[jS ha,jS (mt he.mpr ha)])
   by_cases hz:∀ i,z i∈jA K o 0
   · rw[kE hz]
     have h1:∀ t,(ind0).1 (aa z j t)=if t∈jA K o 0 then 1 else 0:=fun t=>by
       rw[xX];by_cases ht:t∈jA K o 0
       · rw[kE ht];exact kE fun i=>by
           by_cases kc:i=j
           · subst kc;simpa only[ax] using ht
           · simpa only[aY kc] using hz i
       · rw[jS ht];exact jS fun h=>ht (by simpa only[ax] using h j)
     rw[oS K o jK _ 0 0
       (fun t ht=>by rw[h1 t,jS (by simpa only[dL,oG] using ht),jV])
       (fun a b nO=>by
         rw[jT,h1 a,h1 b];simp only[dL] at nO;have wT:∀ t∈jA K o 0,z j*t∈jA K o 0:=fun t ht=>by have:=jQ K o jK (hz j) ht;rwa[j2] at this
         by_cases ha:a∈jA K o 0
         · have hb:=(OM a b nO).mp ha
           rw[kE ha,kE hb,n2 _ (wT a ha),n2 _ (wT b hb)]
         · rw[jS ha,jS (mt (OM a b nO).mpr ha),jV,jV])]
     have ⟨SE,zD⟩:=kJ K o jK (show (-(0:jP))<=(0:jP) by omega);let _ := ar (kg K o (-(0:jP)) (0:jP))
     have _:yO (kg K o (-(0:jP)) (0:jP)):=fu.mp (by rw[zD];simp)
     have _:Inhabited (kg K o (-(0:jP)) (0:jP)):=⟨iV _ ⟨0,(jA K o 0).zero_mem⟩⟩;have _:Uc (kg K o (-(0:jP)) (0:jP)):=IH default;have Gg:∀ c:kg K o (-(0:jP)) (0:jP),O (1*z j*(ab c).1)*(ind0).1 (aa z j (ab c).1)=1:=fun c=>by have hc:(ab c).1∈jA K o 0:=(ab c).2;have Sg:=jQ K o jK (hz j) hc;rw[j2] at Sg;rw[jT,n2 _ Sg,jT,h1,kE hc]
     simp only[kC,pE,Gg,ej,ek,gQ,nz,jW]
   · rw[jS hz];push Not at hz;obtain⟨i,hi⟩:=hz
     by_cases kc:i=j
     · subst kc
       have DP:∀(F G:K->jE) hF hG,F=G->pm K o jK F hF=pm K o jK G hG:=fun F _ _ _ h=>by subst h;rfl
       exact (DP _ _ _ _ (funext fun t=>by rw[jT])).trans (Bj (z i) hi)
     · have EC:∀ t,O (1*z j*t)*(ind0).1 (aa z j t)=0:=fun t=>by
         rw[xX,jS fun h=>hi (by simpa only[aY kc] using h i),jV]
       rw[oS K o jK _ 0 0 (fun t _ => EC t) (fun a b _ => by rw[EC,EC])];simp only[kC,EC,dG,jV]
 exact GK
lemma z4 {n:kK} (o:Kˣ) (jK:jU K o=1) :
  let _:k6 (SB K o n):=kS K o jK n
  let _:pa jE (SB K o n):=ml K o jK n
  let lD:Type u:=SB K o n ≃ₗ[jE] SB K o n
  ∀(qL:lB n K->lD) (nN:jF n->lD)
    (n0:lB n K⊕jF n->Sp n K×lD)
    (kF:∀ g,g∈j4 n K->(SB K o n →ₗ[jE] SB K o n))
    (_:∀(B:lB n K) g (hg:g∈j4 n K) (rX:mP B.1 B.2*g∈j4 n K),(qL B).toLinearMap.comp (kF g hg)=kF (mP B.1 B.2*g) rX)
    (_:∃ Z:jE,(Z=1\/Z = -1)/\(((bw n).map nN).prod).toLinearMap=Z • kF ls kA)
    (_:∀(i:lB n K⊕jF n) (b:Bool) g (hg:g∈j4 n K)
     (rX:(if b then (n0 i).1 else ((n0 i).1)⁻¹)*g∈j4 n K),
     ∃ Z:jE,(Z=1\/Z = -1)/\(if b then (n0 i).2 else ((n0 i).2)⁻¹).toLinearMap.comp (kF g hg)=Z • kF _ rX)
    (my:lD) (_:∀ f,my f = -f) (T:lD),
    ((1:Sp n K),T)∈aV (bR n0)->T=1\/T=my:=by
 classical
 have _:rs K:=ok K;intro _ _ lD qL nN n0 kF oh sA wA my ot;let kl:pF (Sp n K×lD):=aV (bR n0)
 let os:lD:=((bw n).map nN).prod
 have qu:∀{o6 pK:Sp n K} (h:o6=pK) (h₁:o6∈j4 n K) (h₂:pK∈j4 n K),kF o6 h₁=kF pK h₂:=fun h _ _ => by cases h;rfl
 have xs:∀ T:lD,((1:Sp n K),T)∈kl->T=1\/T=my:=fun T hT=>by
  have EH:∀ p∈kl,∃ w:oe ((lB n K⊕jF n)×Bool),p=(w.map fun q=>if q.2 then n0 q.1 else (n0 q.1)⁻¹).prod:=fun p hp=>bC
     (by rintro _ ⟨i,rfl⟩;exact⟨[(i,true)],by simp⟩)
     ⟨[],by simp⟩
     (fun _ _ _ _ ⟨JA,h₁⟩ ⟨Jz,h₂⟩=>⟨JA ++ Jz,by rw[h₁,h₂,dF,en]⟩)
     (fun _ _ ⟨w,hw⟩=>⟨w.reverse.map fun q=>(q.1,!q.2),by
      rw[hw];clear hw hp
      induction w with
      | nil=>simp
      | cons q w ih =>
       rw[a7,aU,l8,ih,ij,dF,dF,en];congr 1;rcases q with ⟨i,b⟩;cases b
       · change (n0 i)⁻¹⁻¹=n0 i*1;rw[ny,jW]
       · change (n0 i)⁻¹=(n0 i)⁻¹*1;rw[jW]⟩) hp
  obtain⟨w,hw⟩:=EH (1,T) hT;let sG:(lB n K⊕jF n)×Bool->Sp n K:=fun q=>if q.2 then (n0 q.1).1 else ((n0 q.1).1)⁻¹
  let sT:(lB n K⊕jF n)×Bool->lD:=fun q=>if q.2 then (n0 q.1).2 else ((n0 q.1).2)⁻¹
  obtain⟨t,ht⟩:=pL (1 :: w.tails.map fun u=>(u.map sG).prod);let oj:Sp n K:=mP (ao t) (bt t)*ls
  have rS:oj∈j4 n K:=by simpa[oj] using ht 1 cn
  have AO:∀(u:oe ((lB n K⊕jF n)×Bool)),(∀ v∈u.tails,(v.map sG).prod*oj∈j4 n K) -> ∀(Nk:(u.map sG).prod*oj∈j4 n K),∃ Z:jE,(Z=1\/Z = -1)/\((u.map sT).prod).toLinearMap.comp (kF oj rS)=Z • kF _ Nk:=by
    intro u;induction u with
    | nil =>
     intro _ Nk;refine⟨1,cq rfl,?_⟩;simp only[jh,jd,nz];have he:(1:Sp n K)*oj=oj:=jT oj
     have:kF _ Nk=kF oj rS:=by exact qu he _ _
     ext f0 x0;exact ki (jI aI (bU this.symm f0)) x0
    | cons q u ih =>
     intro n9 Nk;have xV:(u.map sG).prod*oj∈j4 n K:=n9 u (bM _ (by cases u<;>exact cn))
     obtain⟨sY,wk,AM⟩:=ih (fun v hv=>n9 v (bM _ hv)) xV;have nu:sG q*((u.map sG).prod*oj)∈j4 n K:=by simpa[jC] using Nk
     obtain⟨zY,Bv,FL⟩:=wA q.1 q.2 _ xV nu;refine⟨sY*zY,by rcases wk with rfl | rfl<;>rcases Bv with rfl | rfl<;>simp,?_⟩
     simp only[a7,aU];have yc:((sT q*(u.map sT).prod).toLinearMap).comp (kF oj rS)=(sT q).toLinearMap.comp (((u.map sT).prod).toLinearMap.comp (kF oj rS)):=rfl;rw[yc,AM,gA,FL,oo];congr 1;have he:sG q*((u.map sG).prod*oj)=(sG q*(u.map sG).prod)*oj:=(jC ..).symm;exact qu he _ _
  have BV:(w.map sG).prod=1:=by
    have h1:=jI Prod.fst hw;have hm:∀ u:oe ((lB n K⊕jF n)×Bool),((u.map fun q:(lB n K⊕jF n)×Bool=>if q.2 then n0 q.1 else (n0 q.1)⁻¹).prod).1=(u.map sG).prod:=fun u=>by induction u with | nil=>rfl | cons q u ih=>rcases q with ⟨i,b⟩;cases b<;>simp[sG,ih]
    exact (h1.trans (hm w)).symm
  have Ki:(w.map sT).prod=T:=by
    have h1:=jI i5 hw;have hm:∀ u:oe ((lB n K⊕jF n)×Bool),((u.map fun q:(lB n K⊕jF n)×Bool=>if q.2 then n0 q.1 else (n0 q.1)⁻¹).prod).2=(u.map sT).prod:=fun u=>by induction u with | nil=>rfl | cons q u ih=>rcases q with ⟨i,b⟩;cases b<;>simp[sT,ih]
    exact (h1.trans (hm w)).symm
  have Dj:(w.map sG).prod*oj∈j4 n K:=by simpa[BV] using rS
  obtain⟨Z,IQ,FO⟩:=AO w
    (fun v hv=>by simpa[oj,jC] using ht _ (bM 1 (cH.mpr ⟨v,hv,rfl⟩))) Dj
  rw[Ki] at FO;have KG:kF _ Dj=kF oj rS:=by
    have he:(w.map sG).prod*oj=oj:=by rw[BV,jT]
    exact qu he _ _
  rw[KG] at FO;obtain⟨rt,xI,Ef⟩:=sA;have xK:aO (kF oj rS):=fun f=>by
    have Cw:rt*rt=1:=by rcases xI with rfl | rfl<;>norm_num
    let D:lB n K:=⟨ao t,bt t⟩
    refine⟨rt•(os⁻¹ ((qL D)⁻¹ f)),?_⟩;have hL:=oh D ls kA rS;change kF (mP D.1 D.2*ls) rS _ = f;rw[<-hL,p5,LinearMap.comp_apply,go];have GK:=bU Ef (os⁻¹ ((qL D)⁻¹ f));simp only[go,dK] at GK;have IU:kF ls kA (os⁻¹ ((qL D)⁻¹ f))=rt•(qL D)⁻¹ f:=by rw[<-nz jE (kF _ _ _),<-Cw,Ua,<-GK];exact jI (rt • ·) (os.apply_symm_apply _)
    rw[IU,p5,oo,Cw,nz];exact (qL D).apply_symm_apply f
  rcases IQ with rfl | rfl
  · left;apply cw;intro f
    obtain⟨tH,rfl⟩:=xK f;have h:=bU FO tH;simpa[ot] using h
  · right;apply cw;intro f
    obtain⟨tH,rfl⟩:=xK f;have h:=bU FO tH;simpa[ot] using h
 exact xs
lemma yx {n:kK} (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1)
  (O:K->jE) (oX:O 0=1) (kV:jF n) (vA:Kˣ) (rY:mz K o jK vA o=true) :
  let _:k6 (SB K o n):=kS K o jK n
  let _:pa jE (SB K o n):=ml K o jK n
  let lD:Type u:=SB K o n ≃ₗ[jE] SB K o n
  ∀(qL:lB n K->lD)
   (_:∀ B f x,(qL B f).1 x=O ((2:K)⁻¹*jD x (B.1.mulVec x))*f.1 x)
   (_:∀ r6 r5,qL (r6+r5)=qL r6*qL r5) (nN:jF n->lD)
   (kl:pF (Sp n K×lD)) (_:∀ B,(mP B.1 B.2,qL B)∈kl)
   (_:∀ j,(nw j,nN j)∈kl) (pW:kl →* Sp n K) (_:∀ z,pW z=z.1.1)
   (_:aO pW) (_:pW.ker<=bm kl) (_:ay pW.ker=2)
   (my:lD) (_:∀ f,my f = -f) (_:my≠1)
   (_:∀(j:jF n) (a b:Kˣ),
    let t7:=fun x:K=>qL ⟨x•jR j,by rw[aG,kk]⟩
    let Bg:=fun y:K=>nN j*t7 (-y)*(nN j)⁻¹
    let Qu:=fun c:Kˣ=>t7 (c:K)*Bg (-(c:K)⁻¹)*t7 (c:K)*(nN j)⁻¹
    Qu a*Qu b=if mz K o jK a b then my*Qu (a*b) else Qu (a*b))
   (_:∀(j:jF n) (a:Kˣ) (f:SB K o n) (x:jF n->K),
    let t7:=fun r:K=>qL ⟨r•jR j,by rw[aG,kk]⟩
    let Bg:=fun y:K=>nN j*t7 (-y)*(nN j)⁻¹
    ((t7 (a:K)*Bg (-(a:K)⁻¹)*t7 (a:K)*(nN j)⁻¹) f).1 x =
     (pc K)^(-jU K a)*lg K o jK O a⁻¹*f.1 (aa x j ((a:K)*x j))),
   ¬ ∃ s:Sp n K →* kl,∀ g,pW (s g)=g:=by
 classical
 intro _ _ lD qL pV uD nN kl rj pZ pW CQ oY oZ pq my ot rV xu pC;let t7:jF n->K->lD:=fun j x=>qL ⟨x•jR j,by rw[aG,kk]⟩
 let Bg:jF n->K->lD:=fun j y=>nN j*t7 j (-y)*(nN j)⁻¹
 let Cr:jF n->Kˣ->lD:=fun j a=>t7 j (a:K)*Bg j (-(a:K)⁻¹)*t7 j (a:K)
 let hW:jF n->Kˣ->lD:=fun j a=>Cr j a*(nN j)⁻¹
 have qs:¬ ∃ s:Sp n K →* kl,∀ g,pW (s g)=g:=by
  rintro⟨s,hs⟩;have uB:Odd (jY K):=by have hp:f7 (jY K):=(cE K (jY K)).resolve_right (by omega);exact hp.odd_of_ne_two (by omega)
  have vN:∀ x:K,(t7 kV x)^jY K=1:=fun x=>by
   have:∀ k:kK,(t7 kV x)^k=t7 kV ((k:K)*x):=fun k=>by
    induction k with
    | zero =>
     simp only[pE,dL,ky];exact cw fun f=>ac (funext fun z=>by dsimp only[t7];rw[pV];simp[oX])
    | succ k ih =>
     rw[lC,ih]
     have D6:=(uD ⟨((k:K)*x)•jR kV,by rw[aG,kk]⟩
      ⟨x•jR kV,by rw[aG,kk]⟩).symm
     refine D6.trans (jI qL (ac ?_));change ((k:K)*x)•jR kV+x•jR kV=(((k+1:kK):K)*x)•jR kV;push_cast;rw[ly,jT,sn]
   rw[this,cm K,ky];exact cw fun f=>ac (funext fun z=>by dsimp only[t7];rw[pV];simp[oX])
  have RB:∀ x:K,s (mj kV x)=⟨(mj kV x,t7 kV x),rj ⟨x•jR kV,by rw[aG,kk]⟩⟩ :=
   fun x=>by
    have Bk:(mj kV x)^jY K=1:=lF _;have e1:=lG pW oY oZ pq uB Bk (hs _) (by rw[<-mU,Bk,kD]);let ux:kl:=⟨(mj kV x,t7 kV x),rj ⟨x•jR kV,by rw[aG,kk]⟩⟩
    have Nl:ux^jY K=1:=ac (by
     rw[fL,jk,Bk,vN x];rfl)
    have e2:ux=mf pW oY oZ pq uB (mj kV x) Bk:=lG pW oY oZ pq uB Bk (CQ _) Nl;exact e1.trans e2.symm
  have s9:∀ y:K,s (lW kV y)=⟨(lW kV y,Bg kV y),by
    have hw:(nw kV,nN kV)∈kl:=pZ kV;have hu:(mj kV (-y),t7 kV (-y))∈kl:=rj ⟨(-y)•jR kV,by rw[aG,kk]⟩;have h1:nw kV*mj kV (-y)*(nw kV)⁻¹=lW kV y:=by rw[<-oB,oP];simp
    simpa only[bx,cP,h1] using
     kl.mul_mem (kl.mul_mem hw hu) (kl.inv_mem hw)⟩:=fun y=>by
   have h1:nw kV*mj kV (-y)*(nw kV)⁻¹=lW kV y:=by rw[<-oB,oP];simp
   have Bk:(lW kV y)^jY K=1:=by rw[<-h1,tN];dsimp only[mj];rw[lF,jW,j1]
   have e1:=lG pW oY oZ pq uB Bk (hs _) (by rw[<-mU,Bk,kD]);have zn:(Bg kV y)^jY K=1:=by dsimp only[Bg];rw[tN,vN,jW,j1]
   have Nn:(lW kV y,Bg kV y)∈kl:=by have hw:(nw kV,nN kV)∈kl:=pZ kV;have hu:(mj kV (-y),t7 kV (-y))∈kl:=rj ⟨(-y)•jR kV,by rw[aG,kk]⟩;simpa only[bx,cP,h1] using kl.mul_mem (kl.mul_mem hw hu) (kl.inv_mem hw)
   let uy:kl:=⟨(lW kV y,Bg kV y),Nn⟩
   have Nj:uy^jY K=1:=ac (by
    rw[fL,jk,Bk,zn];rfl)
   have e2:uy=mf pW oY oZ pq uB (lW kV y) Bk:=lG pW oY oZ pq uB Bk (CQ _) Nj;exact e1.trans e2.symm
  have Ny:∀ a:Kˣ,(s (qJ kV a)).1.2=Cr kV a:=fun a=>by simp only[qJ,jM,RB,s9];rfl
  have EU:∀ a:Kˣ,(s (mm (kP kV a))).1.2=hW kV a:=fun a=>by
   rw[<-mW,jM,kO,<-oB];change (s (qJ kV a)).1.2*((s (qJ kV 1)).1.2)⁻¹=Cr kV a*(nN kV)⁻¹;rw[Ny a,Ny 1];have h11:hW kV 1=1:=cw fun f=>ac (funext fun x=>by
    rw[pC];simp[lg])
   have GK:Cr kV 1=nN kV:=nc h11;rw[GK]
  have La:kP kV vA*kP kV o=kP kV (vA*o):=by apply aP;change ao _ * ao _ = ao _;rw[bY];congr 1;ext i;by_cases kc:i=kV <;> simp[kc]
  have IZ:(s (mm (kP kV vA))).1.2*(s (mm (kP kV o))).1.2=(s (mm (kP kV (vA*o)))).1.2:=by rw[<-La,jM,jM];rfl
  rw[EU,EU,EU,xu,rY,kE rfl] at IZ
  have:my=1:=by
   apply cw;intro f
   have:=gc IZ ((hW kV (vA*o))⁻¹ f)
   have JS:hW kV (vA*o) ((hW kV (vA*o))⁻¹ f)=f:=(hW kV (vA*o)).apply_symm_apply f;change my (hW kV (vA*o) ((hW kV (vA*o))⁻¹ f))=hW kV (vA*o) ((hW kV (vA*o))⁻¹ f) at this;rw[JS] at this;exact this
  exact rV this
 exact qs
lemma z3 {n:kK} (o:Kˣ) (jK:jU K o=1) (mI:(2:K)⁻¹∈jA K o 0)
  (O:K->jE) (oX:O 0=1) (kb:∀ a b,O (a+b)=O a*O b)
  (lv:∀ a b:K,a-b∈jA K o 0 -> O a=O b) :
  let _:k6 (SB K o n):=kS K o jK n
  let _:pa jE (SB K o n):=ml K o jK n
  ∃ qL:lB n K->(SB K o n ≃ₗ[jE] SB K o n),(∀ B f x,(qL B f).1 x=O ((2:K)⁻¹*jD x (B.1.mulVec x))*f.1 x)/\(∀ r6 r5,qL (r6+r5)=qL r6*qL r5):=by
 classical
 intro _ _;let lD:Type u:=SB K o n ≃ₗ[jE] SB K o n
 have HO:∀(B:j7 (jF n) (jF n) K) (f:SB K o n),wK K o n (fun x=>O ((2:K)⁻¹*jD x (B.mulVec x))*f.1 x):=fun B f=>by
  obtain⟨⟨M,hM⟩,⟨N,hN⟩⟩:=f.2;let rB:=lf K o B
  refine⟨⟨M,fun x hx=>by dsimp only;rw[hM x hx,jV]⟩,⟨max N (rB+M),fun x y tR => ?_⟩⟩;by_cases hx:∀ i,x i∈jA K o (-(M:jP))
  · have hy:∀ i,y i∈jA K o (-(M:jP)):=fun i=>by
     have hd:x i-y i∈jA K o (-(M:jP)):=jG K o jK (by omega) (tR i);simpa using (jA K o (-(M:jP))).sub_mem (hx i) hd
    dsimp only;rw[hN x y fun i=>jG K o jK (by omega) (tR i)];congr 1;refine lv _ _ ?_;rw[<-lL];have hqd:=l0 K o jK (kj K o jK B) hx hy tR;exact jG K o jK (by omega) (jQ K o jK mI hqd)
  · push Not at hx;obtain⟨i,hi⟩:=hx
    have Q4:y i∉jA K o (-(M:jP)):=fun Q4=>hi (by
     have hd:x i-y i∈jA K o (-(M:jP)):=jG K o jK (by omega) (tR i);simpa using (jA K o (-(M:jP))).add_mem hd Q4)
    dsimp only;rw[hM x ⟨i,hi⟩,hM y ⟨i,Q4⟩,jV,jV]
 let Er:j7 (jF n) (jF n) K->(SB K o n →ₗ[jE] SB K o n):=fun B =>
  { toFun:=fun f=>⟨fun x=>O ((2:K)⁻¹*jD x (B.mulVec x))*f.1 x,HO B f⟩
    map_add':=fun f g=>ac (funext fun x=>lM _ (f.1 x) (g.1 x))
    map_smul':=fun c f=>ac (funext fun x=>by
     change O _ * (c*f.1 x)=c*(O _ * f.1 x);ring)}
 let qL:lB n K->lD:=fun B=>fZ (Er B.1) (Er (-B.1)) (bB fun f=>ac (funext fun x=>by
     change O _ * (O _ * f.1 x)=f.1 x;rw[<-jC,<-kb];simp[fF,dotProduct_neg,ua,oX]))
    (bB fun f=>ac (funext fun x=>by
     change O _ * (O _ * f.1 x)=f.1 x;rw[<-jC,<-kb];simp[fF,dotProduct_neg,ua,oX]))
 have pV:∀ B f x,(qL B f).1 x=O ((2:K)⁻¹*jD x (B.1.mulVec x))*f.1 x:=fun _ _ _ => rfl;have uD:∀ r6 r5:lB n K,qL (r6+r5)=qL r6*qL r5:=fun r6 r5=>cw fun f=>ac (funext fun x=>by
    change O ((2:K)⁻¹*jD x ((r6.1+r5.1).mulVec x))*f.1 x=O _ * (O _ * f.1 x);rw[d6,ro,lM,kb,jC])
 exact⟨qL,pV,uD⟩
lemma w0 {n:kK} (o:Kˣ) (jK:jU K o=1) (mI:(2:K)⁻¹∈jA K o 0)
  (O:K->jE) (n2:∀ z∈jA K o 0,O z=1) (ma:Kˣ->jE) (yi:∀ d,ma d≠0)
  (kG:Sp n K->(jF n->K)->(jF n->K)->K)
  (HK:∀ g x y,kG g x y=(2:K)⁻¹*(jD x ((kL g*(jL g)⁻¹).mulVec x)-2*jD x (((jL g)⁻¹)ᵀ.mulVec y)+jD y (((jL g)⁻¹*kx g).mulVec y))) :
  let _:k6 (SB K o n):=kS K o jK n
  let _:pa jE (SB K o n):=ml K o jK n
  ∀(ko:∀(g:Sp n K) (f:SB K o n) (x:jF n->K),wK K o n (fun y=>O (kG g x y)*f.1 y))
    (kF:∀ g,g∈j4 n K->(SB K o n →ₗ[jE] SB K o n))
    (_:∀ g (hg:g∈j4 n K) f x,(kF g hg f).1 x =
      ma (ag (jL g).det (isUnit_iff_ne_zero.mp hg))*qz K o jK _ (ko g f x)),
    ∃ lk:kK->SB K o n,(∀(N:kK) x,(lk N).1 x=if ∀ i,x i∈jA K o (N:jP) then 1 else 0)/\(∀ g (hg:g∈j4 n K),(kF g hg (lk (lf K o ((jL g)⁻¹*kx g)))).1 0≠0):=by
 classical
 intro _ _ ko kF nk
 let lk:kK->SB K o n:=fun N=>⟨fun x=>if ∀ i,x i∈jA K o (N:jP) then 1 else 0,⟨0,fun x ⟨i,hi⟩=>jS fun n9=>hi (jG K o jK (by omega) (n9 i))⟩,
   ⟨N,fun x y tR=>by
     have uF:(∀ i,x i∈jA K o (N:jP))↔(∀ i,y i∈jA K o (N:jP)):=⟨fun hx i=>by simpa using (jA K o (N:jP)).sub_mem (hx i) (tR i),
        fun hy i=>by simpa using (jA K o (N:jP)).add_mem (tR i) (hy i)⟩
     by_cases hx:∀ i,x i∈jA K o (N:jP)<;>simp[hx,uF.mp,mt uF.mpr]⟩⟩
 have lK:∀(N:kK) x,(lk N).1 x=if ∀ i,x i∈jA K o (N:jP) then 1 else 0:=fun _ _ => rfl
 clear_value lk
 have nU:∀(g:Sp n K) (hg:g∈j4 n K),
    let N:=lf K o ((jL g)⁻¹*kx g)
    (kF g hg (lk N)).1 0≠0:=fun g hg=>by
  intro N;rw[nk];refine l7 (yi _) ?_;have zl:∀ y:jF n->K,O (kG g 0 y)*(lk N).1 y=(lk N).1 y:=fun y=>by
    by_cases hy:∀ i,y i∈jA K o (N:jP)
    · simp only[lK,kE hy,jW]
      refine n2 _ ?_;simp only[HK,zero_dotProduct,jV,yI,kv]
      refine jQ K o jK mI (lp K o _ _ _ fun i _ => jG K o jK (show (N:jP)+(-(lf K o ((jL g)⁻¹*kx g):jP)+(N:jP))>=0 by dsimp only[N];omega) (jQ K o jK (hy i)
         (la K o jK (kj K o jK _) hy i)))
    · simp[lK,jS hy]
  rw[qo K o jK (ko g (lk N) 0) 0 N
    (fun y ⟨i,hi⟩=>by rw[zl];rw[lK];exact jS fun h=>hi (jG K o jK (by omega) (h i)))
    (fun a b nO=>by
      rw[zl,zl,lK,lK];by_cases ha:∀ i,a i∈jA K o (N:jP)
      · rw[kE ha,kE fun i=>by simpa using (jA K o (N:jP)).sub_mem (ha i) (nO i)]
      · rw[jS ha,jS fun hb=>ha fun i=>by simpa using (jA K o (N:jP)).add_mem (nO i) (hb i)])]
  simp only[l4,zl];refine l7 (t9 _ (me (nB K))) ?_;have ⟨hfL0,_⟩:=kJ K o jK (show (-(0:jP))<=(N:jP) by omega);let _ := ar (kg K o (-(0:jP)) (N:jP))
  let c0:jF n->kg K o (-(0:jP)) (N:jP):=fun _ => 0
  change (∑ c:jF n->kg K o (-(0:jP)) (N:jP),_)≠0;rw[ap c0]
  · have h0:∀ i,(ab (c0 i)).1∈jA K o (N:jP):=fun i=>by
      have:=bk.mp (bn (c0 i))
      simpa using (jA K o (N:jP)).neg_mem this
    simp[lK,kE h0]
  · intro c _ oN
    have t0:¬ ∀ i,(ab (c i)).1∈jA K o (N:jP):=fun n9=>oN (funext fun i=>by
      rw[<-bn (c i)];exact (de _).mpr (n9 i))
    simp[lK,jS t0]
  · intro h;exact lV (ae c0) h
 exact⟨lk,lK,nU⟩
lemma xA {n:kK} (o:Kˣ) (jK:jU K o=1) (O:K->jE) (oX:O 0=1)
  (kb:∀ a b,O (a+b)=O a*O b) (kn:∀ a,jB K a<=1 -> O a=1)
  (lw:∀ x,¬jB K x<=1 -> ∃ y,jB K y<=1/\O (x*y)≠1)
  (n2:∀ z∈jA K o 0,O z=1) (ma:Kˣ->jE)
  (zG:ma (ag (jL (ls (K:=K) (n:=n))).det (isUnit_iff_ne_zero.mp kA))=1)
  (kG:Sp n K->(jF n->K)->(jF n->K)->K)
  (R1:∀ y,kG ls 0 y=0) :
  let _:k6 (SB K o n):=kS K o jK n
  let _:pa jE (SB K o n):=ml K o jK n
  ∀(ka:∀(s:K) (j:jF n) (f:SB K o n) (x:jF n->K),qH K o (fun t=>O (s*x j*t)*f.1 (aa x j t)))
   (nN:jF n->(SB K o n ≃ₗ[jE] SB K o n))
   (_:∀ j f x,(nN j f).1 x=pm K o jK _ (ka 1 j f x))
   (ko:∀(g:Sp n K) (f:SB K o n) (x:jF n->K),wK K o n (fun y=>O (kG g x y)*f.1 y))
   (kF:∀ g,g∈j4 n K->(SB K o n →ₗ[jE] SB K o n))
   (_:∀ g (hg:g∈j4 n K) f x,(kF g hg f).1 x =
     ma (ag (jL g).det (isUnit_iff_ne_zero.mp hg))*qz K o jK _ (ko g f x))
   (lk:kK->SB K o n)
   (_:∀(N:kK) x,(lk N).1 x=if ∀ i,x i∈jA K o (N:jP) then 1 else 0)
   (_:∀ g (hg:g∈j4 n K),(kF g hg (lk (lf K o ((jL g)⁻¹*kx g)))).1 0≠0)
   (rt:jE) (_ : rt=1\/rt = -1)
   (_:(((bw n).map nN).prod).toLinearMap=rt•kF ls kA),
   rt=1:=by
 classical
 intro _ _ ka nN nJ ko kF nk lk lK nU rt xI Ef;let os:=((bw n).map nN).prod
 have Ex:rt=1:=by
  have:=ki (jI aI (bU Ef (lk 0))) 0
  have wr:(kF ls kA (lk 0)).1 0≠0:=by
   have:=nU ls kA
   have hmb:lf K o ((jL (ls (K:=K) (n:=n)))⁻¹*kx ls)=0:=by
     have:kx (ls (K:=K) (n:=n))=0:=rfl
     simp[this,lf,ke]
   rwa[hmb] at this
  have hwl:(os (lk 0)).1 0=(kF ls kA (lk 0)).1 0:=by
   rcases xI with rfl | rfl
   · simpa using this
   · exfalso
     have Mq:(kF ls kA (lk 0)).1 0=1:=by
      rw[nk,zG,jT];have zm:∀ y,O (kG ls 0 y)*(lk 0).1 y=(lk 0).1 y:=fun y=>by rw[R1 y,oX,jT]
      rw[qo K o jK _ 0 0
       (fun y ⟨i,hi⟩=>by rw[zm];exact (lK 0 y).trans (jS fun h=>hi (by simpa using h i)))
       (fun a b nO=>by
        rw[zm,zm]
        have he:(∀ i,a i∈jA K o 0)↔(∀ i,b i∈jA K o 0):=⟨fun ha i=>by simpa using (jA K o 0).sub_mem (ha i) (nO i),
         fun hb i=>by simpa using (jA K o 0).add_mem (nO i) (hb i)⟩
        by_cases ha:∀ i,a i∈jA K o 0
        · rw[lK,lK];simp only[dL];rw[kE ha,kE (he.mp ha)]
        · rw[lK,lK];simp only[dL];rw[jS ha,jS (mt he.mpr ha)])]
      have ⟨SE,zD⟩:=kJ K o jK (show (-(0:jP))<=(0:jP) by omega);let _ := ar (kg K o (-(0:jP)) (0:jP))
      have Ul:yO (kg K o (-(0:jP)) (0:jP)):=fu.mp (by rw[zD];simp)
      simp only[l4,jV,pE,jT,zm];have Gg:∀ c:jF n->kg K o (-(0:jP)) (0:jP),(lk 0).1 (fun i=>(ab (c i)).1)=1:=fun c=>(lK 0 _).trans (kE fun i=>(ab (c i)).2);have _:Inhabited (kg K o (-(0:jP)) (0:jP)):=⟨iV _ ⟨0,(jA K o 0).zero_mem⟩⟩;have _:Uc (kg K o (-(0:jP)) (0:jP)):=IH default;have _:Uc (jF n->kg K o (-(0:jP)) (0:jP)):=Pi.unique;simp only[Gg,ej,ek,gQ,nz]
     have xX:∀ y,(lk 0).1 y=if ∀ i,y i∈jA K o 0 then 1 else 0:=lK 0;have GK:=wf K o jK O kb kn lw n2 ka nN nJ (lk 0) xX;have Ra:(os (lk 0)).1 0=1:=by rw[GK];exact (lK 0 0).trans (kE fun _ => (jA K o 0).zero_mem)
     simp only[T9,nz] at this;have HN:(-(kF ls kA (lk 0))).1 0 = -((kF ls kA (lk 0)).1 0):=rfl;change (os (lk 0)).1 0=(-(kF ls kA (lk 0))).1 0 at this;rw[HN] at this;rw[Ra,Mq] at this;norm_num at this
  change (os (lk 0)).1 0=rt*(kF ls kA (lk 0)).1 0 at this;rw[hwl] at this;exact sV wr (by simpa using this.symm)
 exact Ex
omit [mh K][jO K][kz K] in
lemma w2 {n:kK} (M:ad (jF n) K) :
  kL (mm M*ls)=0/\jL (mm M*ls) = -((M⁻¹).1)ᵀ/\kx (mm M*ls)=0:=by
 refine⟨?_,?_,?_⟩<;>simp[mm,ls,kL,jL,kx,af]
omit [mh K][jO K][kz K] in
lemma uk {n:kK} (B:lB n K) (g:Sp n K) :
  (jL (mP B.1 B.2*g)=jL g/\kx (mP B.1 B.2*g)=kx g/\kL (mP B.1 B.2*g)=kL g+B.1*jL g) /\
  (jL (g*mP B.1 B.2)=jL g/\kL (g*mP B.1 B.2)=kL g/\kx (g*mP B.1 B.2)=jL g*B.1+kx g):=by
 have hL:(mP B.1 B.2*g).1=(mP B.1 B.2).1*g.1:=rfl;have hR:(g*mP B.1 B.2).1=g.1*(mP B.1 B.2).1:=rfl;rw[l3 g] at hL hR;exact⟨⟨by dsimp only[jL];rw[hL];simp[mP,af];rfl,by dsimp only[kx];rw[hL];simp[mP,af];rfl,by dsimp only[kL];rw[hL];simp[mP,af];rfl⟩,⟨by dsimp only[jL];rw[hR];simp[mP,af];rfl,by dsimp only[kL];rw[hR];simp[mP,af];rfl,by dsimp only[kx];rw[hR];simp[mP,af];rfl⟩⟩
theorem q6 (kf:2 < jY K) {n:kK} (hn:1<=n) :
  ∃(Mp:Type u) (_:oI Mp) (_:jO Mp)
    (p:Mp →* am (jF n) K),
    yN Mp/\k1 Mp/\nM p/\aO p /\
    p.ker<=bm Mp/\ay p.ker=2 /\
    ¬ ∃ s:am (jF n) K →* Mp,jH s /\ ∀ g,p (s g)=g:=by
 classical
 have _:rs K:=ok K;have h2:(2:K)≠0:=ru K kf;have Hk:jU K (ag (2:K) h2)=0:=by
  have Fx:jB K (2:K)<=1:=(by simpa[one_add_one_eq_two] using (map_add_le_max (jB K) 1 1).trans (by simp))
  have t0:¬jB K (2:K) < 1:=fun oz=>oW K kf ((aX _).mpr
      ((lA K ⟨2,Fx⟩).mpr oz))
  exact (kM K _).mp (zV Fx (not_lt.mp t0))
 have mI:(2:K)⁻¹∈jA K (n4 K).choose 0:=(kH K _ _).mpr
    ((jN K (ag 2 h2)⁻¹).mpr (by rw[oC K,Hk];omega))
 set o:Kˣ:=(n4 K).choose;have jK:jU K o=1:=(n4 K).choose_spec;obtain⟨O,oX,kb,Es,mO,kn,n8,lw⟩:=t2 K kf o jK;have n2:∀ z∈jA K o 0,O z=1:=fun z hz=>kn z ((kH K o z).mp hz);have lv:∀ a b:K,a-b∈jA K o 0 -> O a=O b:=fun a b nO=>by rw[show a=(a-b)+b by ring,kb,n2 _ nO,jT]
 let _:k6 (SB K o n):=kS K o jK n
 let _:pa jE (SB K o n):=ml K o jK n
 let lD:Type u:=SB K o n ≃ₗ[jE] SB K o n
 obtain⟨qL,pV,uD⟩:=z3 K o jK mI O oX kb lv;obtain⟨ka,nN,nJ,ol⟩:=z0 (n:=n) K o jK O oX kb kn n8 lw lv
 let n0:lB n K⊕jF n->Sp n K×lD
  | aF B=>(mP B.1 B.2,qL B)
  | aM j=>(nw j,nN j)
 let kl:pF (Sp n K×lD):=aV (bR n0)
 let pW:kl →* Sp n K:=(MonoidHom.fst (Sp n K) lD).comp kl.subtype
 have oY:aO pW:=fun g=>by
  have hg:g∈aV
      ({ x:Sp n K | ∃(B:j7 (jF n) (jF n) K) (hB:Bᵀ=B),x=mP B hB} ∪
       { x | ∃ j:jF n,x=nw j}):=by
    rw[oJ];exact dN g
  refine bC ?_ ⟨1,rfl⟩
    (fun _ _ _ _ ⟨a,ha⟩ ⟨b,hb⟩=>⟨a*b,by rw[jM,ha,hb]⟩)
    (fun _ _ ⟨a,ha⟩=>⟨a⁻¹,by rw[kO,ha]⟩) hg
  rintro _ (⟨B,hB,rfl⟩ | ⟨j,rfl⟩)
  · exact⟨⟨n0 (aF ⟨B,hB⟩),aC ⟨aF ⟨B,hB⟩,rfl⟩⟩,rfl⟩
  · exact⟨⟨n0 (aM j),aC ⟨aM j,rfl⟩⟩,rfl⟩
 let qB:=nd K o O
 obtain⟨_,Dh,rK⟩:=rH K kf o jK oX kb mO kn n8;let ma:Kˣ->jE:=fun d=>(if Odd (jU K d) then qB else 1)*(pc K)^(jU K d)
 have yi:∀ d:Kˣ,ma d≠0:=fun d=>l7 (by split_ifs;exact Dh;exact p4) (zpow_ne_zero _ (oL K))
 let kG:Sp n K->(jF n->K)->(jF n->K)->K:=fun g x y =>
  let C:=jL g
  (2:K)⁻¹*(jD x ((kL g*C⁻¹).mulVec x)-2*jD x ((C⁻¹)ᵀ.mulVec y)+jD y ((C⁻¹*kx g).mulVec y))
 obtain⟨ko,ow,kF,nk⟩:=yy K h2 o jK mI O kb kn lw lv ma kG (fun _ _ _ => rfl);obtain⟨lk,lK,nU⟩:=w0 K o jK mI O n2 ma yi kG (fun _ _ _ => rfl) ko kF nk;have oh:∀(B:lB n K) (g:Sp n K) (hg:g∈j4 n K) (rX:mP B.1 B.2*g∈j4 n K),(qL B).toLinearMap.comp (kF g hg)=kF (mP B.1 B.2*g) rX:=fun B g hg rX=>by
  apply bB;intro f;apply ac;ext x;obtain⟨hC,hD,hA⟩:=(uk K B g).1;have Mn:∀ y,kG (mP B.1 B.2*g) x y=(2:K)⁻¹*jD x (B.1.mulVec x)+kG g x y:=fun y=>by simp only[kG,hC,hD,hA,ly,az,bD _ hg,bu,d6,ro];ring
  change (qL B (kF g hg f)).1 x=(kF _ rX f).1 x;rw[pV,nk,nk];have Gf:ma (ag (jL (mP B.1 B.2*g)).det (isUnit_iff_ne_zero.mp rX))=ma (ag (jL g).det (isUnit_iff_ne_zero.mp hg)):=by congr 1;ext;simp[hC]
  rw[Gf,<-jC,kq (O _),jC];congr 1;let M:=(ko g f x).1.choose;let N:=(ko g f x).2.choose
  rw[qo K o jK (ko g f x) M N (ko g f x).1.choose_spec (ko g f x).2.choose_spec,qo K o jK (ko (mP B.1 B.2*g) f x) M N
      (fun y hy=>by rw[Mn,kb,jC];have hz:O (kG g x y)*f.1 y=0:=(ko g f x).1.choose_spec y hy;rw[hz,jV])
      (fun a b nO=>by
        rw[Mn a,Mn b,kb,kb,jC,jC];exact jI (_ * ·) ((ko g f x).2.choose_spec a b nO))]
  simp only[l4];simp_rw[Mn,kb,jC,<-aS];ring
 have wF:∀(g:Sp n K) (hg:g∈j4 n K) (B:lB n K) (rX:g*mP B.1 B.2∈j4 n K),(kF g hg).comp (qL B).toLinearMap=kF (g*mP B.1 B.2) rX:=fun g hg B rX=>by
  apply bB;intro f;apply ac;ext x;obtain⟨hC,hA,hD⟩:=(uk K B g).2;have Gf:ma (ag (jL (g*mP B.1 B.2)).det (isUnit_iff_ne_zero.mp rX))=ma (ag (jL g).det (isUnit_iff_ne_zero.mp hg)):=by congr 1;ext;simp[hC]
  change (kF g hg (qL B f)).1 x=(kF _ rX f).1 x;rw[nk,nk];rw[Gf];congr 1;congr 1;ext y;rw[pV];rw[<-jC,<-kb];congr 2;simp only[kG,hA,hC,hD,lM,<-az,bJ _ hg,bP,d6,ro];ring
 have tV:∀(j:jF n) (g:Sp n K) (hg:g∈j4 n K) (rX:nw j*g∈j4 n K),∃ Z:jE,(Z=1\/Z = -1)/\(nN j).toLinearMap.comp (kF g hg)=Z • kF (nw j*g) rX:=u2 K kf h2 Hk o jK mI O oX kb mO kn n8 lw lv
    rK ka nN nJ ko kF nk
 let os:lD:=((bw n).map nN).prod
 have sA:∃ Z:jE,(Z=1\/Z = -1)/\os.toLinearMap=Z • kF ls kA:=wZ K h2 o jK O oX kb lv ka nN nJ
    ko kF nk
 have qu:∀{o6 pK:Sp n K} (h:o6=pK) (h₁:o6∈j4 n K) (h₂:pK∈j4 n K),kF o6 h₁=kF pK h₂:=fun h _ _ => by cases h;rfl
 have wA:∀(i:lB n K⊕jF n) (b:Bool) (g:Sp n K) (hg:g∈j4 n K) (rX:(if b then (n0 i).1 else ((n0 i).1)⁻¹)*g∈j4 n K),∃ Z:jE,(Z=1\/Z = -1)/\(if b then (n0 i).2 else ((n0 i).2)⁻¹).toLinearMap.comp (kF g hg) =
        Z • kF _ rX:=fun i b g hg rX=>by
  cases b
  · simp only[bg,↓reduceIte] at rX ⊢
    have AZ:(n0 i).1*((n0 i).1⁻¹*g)∈j4 n K:=by simpa[jC] using hg
    obtain⟨Z,IQ,Kg⟩:∃ Z:jE,(Z=1\/Z = -1)/\(n0 i).2.toLinearMap.comp (kF ((n0 i).1⁻¹*g) rX)=Z • kF _ AZ:=by
      rcases i with B | j
      · exact⟨1,cq rfl,by rw[nz];exact oh B ((mP B.1 B.2)⁻¹*g) rX AZ⟩
      · exact tV j _ rX AZ
    have KG:kF _ AZ=kF g hg:=by have he:(n0 i).1*((n0 i).1⁻¹*g)=g:=mS _ _;exact qu he AZ hg
    rw[KG] at Kg;have QV:Z*Z=1:=by rcases IQ with rfl | rfl<;>norm_num
    refine⟨Z,IQ,bB fun f => ?_⟩;apply (n0 i).2.injective;change ((n0 i).2.toLinearMap.comp (((n0 i).2⁻¹).toLinearMap.comp (kF g hg))) f=(n0 i).2 (Z • kF _ rX f);have h1:((n0 i).2.toLinearMap.comp (((n0 i).2⁻¹).toLinearMap.comp (kF g hg))) f=kF g hg f:=(n0 i).2.apply_symm_apply _;have h2:(n0 i).2 (kF _ rX f)=Z • kF g hg f:=bU Kg f;rw[h1,p5,h2,oo,QV,nz]
  · simp only[↓reduceIte] at rX ⊢
    rcases i with B | j
    · exact⟨1,cq rfl,by simpa using oh B g hg rX⟩
    · exact tV j g hg rX
 let my:lD :=
  { toFun:=fun f=>-f,invFun:=fun f=>-f
    map_add':=fun f g=>by rw[neg_add]
    map_smul':=fun c f=>by simp
    left_inv:=fun f=>mF f,right_inv:=fun f=>mF f}
 have ot:∀ f:SB K o n,my f = -f:=fun _ => rfl;have xs:=z4 K o jK qL nN n0 kF oh sA wA my ot;let t7:jF n->K->lD:=fun j x=>qL ⟨x•jR j,by rw[aG,kk]⟩
 let Bg:jF n->K->lD:=fun j y=>nN j*t7 j (-y)*(nN j)⁻¹
 let Cr:jF n->Kˣ->lD:=fun j a=>t7 j (a:K)*Bg j (-(a:K)⁻¹)*t7 j (a:K)
 let hW:jF n->Kˣ->lD:=fun j a=>Cr j a*(nN j)⁻¹
 have uY:∀ j a,(mm (kP j a),hW j a)∈kl:=fun j a=>by
  have Dm:∀ x,(mj j x,t7 j x)∈kl:=fun x=>aC ⟨aF ⟨_,by first | exact B.2 | (rw[aG,kk])⟩,rfl⟩;have hw:(nw j,nN j)∈kl:=aC ⟨aM j,rfl⟩;have No:∀ y,(lW j y,Bg j y)∈kl:=fun y=>by
    have h1:nw j*mj j (-y)*(nw j)⁻¹=lW j y:=by rw[<-oB,oP];simp
    simpa only[bx,cP,h1] using
      kl.mul_mem (kl.mul_mem hw (Dm (-y))) (kl.inv_mem hw)
  have hwA:(qJ j a,Cr j a)∈kl:=by
    simpa only[bx,qJ,Cr] using
      kl.mul_mem (kl.mul_mem (Dm a) (No (-(a:K)⁻¹))) (Dm a)
  simpa only[bx,cP,mW] using
    kl.mul_mem hwA (kl.inv_mem hw)
 have pC:∀(j:jF n) (a:Kˣ) (f:SB K o n) (x:jF n->K),(hW j a f).1 x=(pc K)^(-jU K a)*lg K o jK O a⁻¹*f.1 (aa x j ((a:K)*x j)):=yA K kf h2 Hk o jK mI O oX kb mO kn n8 lw lv
    qL pV ka nN nJ ol
 have xu:∀(j:jF n) (a b:Kˣ),hW j a*hW j b=if mz K o jK a b then my*hW j (a*b) else hW j (a*b):=fun j a b=>by
  have hhi:mz K o jK a⁻¹ b⁻¹=mz K o jK a b:=by
    have ha:a⁻¹=a*(a⁻¹)^2:=by group
    have hb:b⁻¹=b*(b⁻¹)^2:=by group
    rw[ha,hb,nS K kf,pB K kf,ba,mr K kf,nR K kf,ba]
  have UA:=zJ K kf o jK oX kb mO kn n8 a⁻¹ b⁻¹;rw[hhi,show a⁻¹*b⁻¹=(a*b)⁻¹ by rw[l8,kq]] at UA;apply cw;intro f;apply ac;ext x;change (hW j a (hW j b f)).1 x = _;rw[pC,pC];simp only[ax,cj,<-jC (b:K) (a:K),kq (b:K) (a:K)];have Hs:(pc K)^(-jU K a)*(pc K)^(-jU K b)=(pc K)^(-jU K (a*b)):=by rw[<-wM (oL K),kT K];congr 1;omega
  have tS:(pc K)^(-jU K a)*lg K o jK O a⁻¹*((pc K)^(-jU K b)*lg K o jK O b⁻¹*f.1 (aa x j (((a*b:Kˣ):K)*x j)))=(if mz K o jK a b then (-1:jE) else 1)*(hW j (a*b) f).1 x:=by
    rw[pC]
    calc (pc K)^(-jU K a)*lg K o jK O a⁻¹ *
          ((pc K)^(-jU K b)*lg K o jK O b⁻¹*f.1 _)
        = ((pc K)^(-jU K a)*(pc K)^(-jU K b))*(lg K o jK O a⁻¹*lg K o jK O b⁻¹)*f.1 _ := by ring
      _ = _ := by rw[Hs,UA];ring
  cases h:mz K o jK a b
  · rw[h] at tS;simpa using tS
  · rw[h] at tS
    have Ur:((my*hW j (a*b)) f).1 x = -((hW j (a*b) f).1 x):=rfl;simp only[↓reduceIte];rw[Ur];simpa using tS
 let kV:jF n:=⟨0,hn⟩
 obtain⟨vA,MN,Hb,_⟩:=n6 K kf;have rY:mz K o jK vA o=true:=(pA K o jK MN).trans Hb;have wu:((1:Sp n K),my)∈kl:=by
  have h1:=kl.mul_mem (kl.mul_mem (uY kV vA) (uY kV o)) (kl.inv_mem (uY kV (vA*o)));have CT:mm (kP kV vA)*mm (kP kV o)*(mm (kP kV (vA*o)))⁻¹=1:=by
    rw[<-kO,<-jM,<-jM]
    have:kP kV vA*kP kV o=kP kV (vA*o):=by apply aP;change ao _ * ao _ = ao _;rw[bY];congr 1;ext i;by_cases kc:i=kV <;> simp[kc]
    rw[this,j1,kD]
  have FJ:hW kV vA*hW kV o*(hW kV (vA*o))⁻¹=my:=by have hc:=xu kV vA o;rw[rY,kE rfl] at hc;rw[hc];apply cw;intro f;change -(hW kV (vA*o) ((hW kV (vA*o))⁻¹ f)) = -f;have JS:hW kV (vA*o) ((hW kV (vA*o))⁻¹ f)=f:=(hW kV (vA*o)).apply_symm_apply f;rw[JS]
  simpa only[bx,cP,CT,FJ] using h1
 let wQ:kl:=⟨(1,my),wu⟩
 have rV:my≠1:=fun h=>by
  have:=ki (jI aI (gc h (lk 0))) 0
  have h0:(lk 0).1 0=1:=(lK 0 0).trans (kE fun _ => (jA K o 0).zero_mem);change -((lk 0).1 0)=(lk 0).1 0 at this;rw[h0] at this;norm_num at this
 have pX:∀ z:kl,z∈pW.ker↔z=1\/z=wQ:=fun z=>by
  constructor
  · intro hz
    rcases z with ⟨⟨g,T⟩,o0⟩;change g=1 at hz;subst hz;rcases xs T o0 with rfl | rfl
    · exact cq rfl
    · exact cI rfl
  · rintro (rfl | rfl)<;>rfl
 have oZ:pW.ker<=bm kl:=fun z hz=>by
  rw[cC];intro g;rcases (pX z).mp hz with rfl | rfl
  · simp
  · apply ac;apply eI
    · change g.1.1*1=1*g.1.1;simp
    · apply cw;intro f
      exact GF g.1.2 f
 have pq:ay pW.ker=2:=by
  have Kk:(ja:QJ pW.ker)=({⟨1,pW.ker.one_mem⟩,⟨wQ,(pX wQ).mpr (cI rfl)⟩}:ld pW.ker):=by ext ⟨z,hz⟩;simp only[Set.mem_univ,Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,g6,i9.injEq,true_iff];exact (pX z).mp hz
  have oN:(⟨1,pW.ker.one_mem⟩:pW.ker)≠⟨wQ,(pX wQ).mpr (cI rfl)⟩:=fun h=>rV (jI (fun x:kl=>x.1.2) (i9.inj h)).symm;have K5:(ja:QJ pW.ker)=(({⟨1,pW.ker.one_mem⟩,⟨wQ,(pX wQ).mpr (cI rfl)⟩}:ld pW.ker):QJ pW.ker):=Kk;have In:ay (ja:QJ pW.ker)=ay pW.ker:=Nat.card_univ;rw[<-In,K5,Nat.card_coe_set_eq,Set.ncard_coe_finset,e7 oN]
 have qs:=yx K kf o jK O oX kV vA rY qL pV uD nN
  kl (fun B=>aC ⟨aF B,rfl⟩)
  (fun j=>aC ⟨aM j,rfl⟩) pW (fun _ => rfl) oY oZ pq
  my ot rV xu pC
 have wv:=yz K kf h2 o jK O oX kb mO kn n8 rK
  qL pV ka nN ol kl
  (fun B=>aC ⟨aF B,rfl⟩)
  (fun j=>aC ⟨aM j,rfl⟩) hW uY pC
 have qQ:∀(g:Sp n K) (hg:g∈j4 n K),∃ T:lD,(g,T)∈kl/\T.toLinearMap=kF g hg:=fun g hg=>by
  let S:lB n K:=⟨kL g*(jL g)⁻¹,k8 hg⟩
  let M:=md g hg
  let R:lB n K:=⟨(jL g)⁻¹*kx g,kX hg⟩
  obtain⟨TM,cM,hTM,_,LN,QK,QU,Lu⟩:=wv M;obtain⟨PT,Gw,PP⟩:=w2 K M;have tG:mm M*ls∈j4 n K:=by change pb (jL (mm M*ls)).det;rw[Gw,dp,cb];exact ((isUnit_one.neg).pow (bl (jF n))).mul (M⁻¹).det.isUnit
  have LX:(TM*os).toLinearMap=QK•kF (mm M*ls) tG:=by
    obtain⟨rt,xI,Ef⟩:=sA;apply bB;intro f;apply ac;ext x;change (TM (os f)).1 x=QK*(kF _ tG f).1 x;rw[nk];rw[LN];have M3:(os f).1 (M.1ᵀ.mulVec x)=rt*(kF ls kA f).1 (M.1ᵀ.mulVec x):=by have:=bU Ef f;exact ki (jI aI this) _
    have zG:ma (ag (jL (ls (K:=K) (n:=n))).det
        (isUnit_iff_ne_zero.mp kA))=1:=by
      have Aq:jU K (ag (jL (ls (K:=K) (n:=n))).det
         (isUnit_iff_ne_zero.mp kA))=0:=by
        apply (kM K _).mp;change jB K ((-1:j7 (jF n) (jF n) K).det)=1;rw[dp,c5,jW];rcases yL K (bl (jF n)) with h | h<;>(rw[h];simp)
      simp[ma,Aq]
    have O5:ma M.det⁻¹=ma (ag (jL (mm M*ls)).det (isUnit_iff_ne_zero.mp tG)):=by
      have hv:jU K (ag (jL (mm M*ls)).det (isUnit_iff_ne_zero.mp tG))=jU K M.det⁻¹:=by
        have zF:jL (mm M*ls) = -(M⁻¹).1ᵀ:=Gw;have hd:(-(M⁻¹).1ᵀ).det=(-1:K)^bl (jF n)*((M.det⁻¹:Kˣ):K):=by rw[dp,cb];congr 1
        have Qh:((M⁻¹).1).det=((M.det⁻¹:Kˣ):K):=by rw[<-kO];rfl
        have hu:ag (jL (mm M*ls)).det (isUnit_iff_ne_zero.mp tG)=(-1:Kˣ)^bl (jF n)*M.det⁻¹:=by ext;simp only[dX,aN,bT,bd,bF,zF,dp,cb,Qh,hZ]
        rw[hu,kT K,show jU K ((-1:Kˣ)^bl (jF n))=0 from
         (kM K _).mp (by
          simp only[bT,bd,bF];rcases yL K (bl (jF n)) with h | h<;>(rw[h];simp)),kv]
      simp only[ma,hv]
    have zu:∀ y,kG ls (M.1ᵀ.mulVec x) y=kG (mm M*ls) x y:=fun y=>by
      have hC:jL (mm M*ls) = -(M⁻¹).1ᵀ:=Gw;have hA:kL (mm M*ls)=0:=PT;have hD:kx (mm M*ls)=0:=PP
      have xy:(-((M.1)⁻¹)ᵀ)⁻¹ = -(M.1)ᵀ:=d5 (by
        rw[sm,<-aQ,show (M.1)⁻¹*M.1=1 from by simp,ca])
      have TT:(-1:j7 (jF n) (jF n) K)⁻¹ = -1:=d5 (by simp);simp[kG,hA,hC,hD,xy,show kL (ls (K:=K) (n:=n))=0 from rfl,show jL (ls (K:=K) (n:=n)) = -1 from rfl,show kx (ls (K:=K) (n:=n))=0 from rfl,TT,ce,gr]
    have Sv:(kF ls kA f).1 (M.1ᵀ.mulVec x)=qz K o jK _ (ko (mm M*ls) f x):=by rw[nk,zG,jT];congr 1;ext y;rw[zu]
    have Ex:=xA K o jK O oX kb kn lw n2 ma zG kG
      (fun y=>by simp[kG,ls,kL,kx]) ka nN nJ ko kF nk
      lk lK nU rt xI Ef
    rw[M3,Ex,jT,Sv,Lu,<-O5,jC]
  have wm:(ls,os)∈kl:=by
    rw[pv];dsimp only[os]
    have:∀ l:oe (jF n),((l.map nw).prod,(l.map nN).prod)∈kl:=fun l=>by
      induction l with
      | nil=>exact kl.one_mem
      | cons j l ih =>
        simpa only[a7,aU,<-bx] using
         kl.mul_mem (aC ⟨aM j,rfl⟩) ih
    exact this _
  let T0:lD:=qL S*(TM*os)*qL R
  have C7:(g,T0)∈kl:=by
    have h1:=kl.mul_mem (kl.mul_mem
      (aC ⟨aF S,rfl⟩)
      (kl.mul_mem hTM wm))
      (aC ⟨aF R,rfl⟩)
    have wV:mP S.1 S.2*(mm M*ls)*mP R.1 R.2=g:=by rw[<-jC (mP S.1 S.2) (mm M) ls];exact (na hg).symm
    simpa only[n0,bx,wV] using h1
  have PB:mP S.1 S.2*(mm M*ls)∈j4 n K:=by
    change pb (jL (mP S.1 S.2*(mm M*ls))).det
    have:jL (mP S.1 S.2*(mm M*ls))=jL (mm M*ls):=by change ((mP S.1 S.2).1*(mm M*ls).1).toBlocks₂₁ = _;rw[l3 (mm M*ls)];simp[mP,jL,af]
    rw[this];exact tG
  have Jq:mP S.1 S.2*(mm M*ls)*mP R.1 R.2∈j4 n K:=by
    have wV:mP S.1 S.2*(mm M*ls)*mP R.1 R.2=g:=by rw[<-jC (mP S.1 S.2) (mm M) ls];exact (na hg).symm
    rwa[wV]
  have C8:T0.toLinearMap=QK•kF g hg:=by
    have yc:T0.toLinearMap=((qL S).toLinearMap.comp (TM*os).toLinearMap).comp (qL R).toLinearMap:=rfl;rw[yc,LX,gA,LinearMap.smul_comp,oh S _ tG PB,wF _ PB R Jq];congr 1;have wV:mP S.1 S.2*(mm M*ls)*mP R.1 R.2=g:=by rw[<-jC (mP S.1 S.2) (mm M) ls];exact (na hg).symm
    revert Jq;rw[wV];intro;rfl
  rcases QU with rfl | rfl
  · exact⟨T0,C7,by rwa[nz] at C8⟩
  · refine⟨my*T0,?_,by
      apply bB;intro f;have hf:=bU C8 f;have K2:T0 f = -(kF g hg f):=by rw[show (T0 f:SB K o n)=T0.toLinearMap f from rfl,hf,T9,nz];rfl
      change (my (T0 f))=kF g hg f;rw[ot];rw[K2,mF]⟩
    simpa only[bx,jT] using kl.mul_mem wu C7
 let k3:∀ g,g∈j4 n K->lD:=fun g hg=>(qQ g hg).choose
 have vZ:∀ g hg,(g,k3 g hg)∈kl:=fun g hg=>(qQ g hg).choose_spec.1;have wW:∀ g hg,(g,my*k3 g hg)∈kl:=fun g hg=>by simpa only[bx,jT] using kl.mul_mem wu (vZ g hg)
 have v0:∀ g hg,(k3 g hg).toLinearMap=kF g hg:=fun g hg=>(qQ g hg).choose_spec.2;have y9:∀(g:Sp n K) (hg:g∈j4 n K) (T:lD),(g,T)∈kl->T=k3 g hg\/T=my*k3 g hg:=fun g hg T hT=>by
  have h1:((1:Sp n K),T*(k3 g hg)⁻¹)∈kl:=by
    simpa only[bx,cP,j1] using
      kl.mul_mem hT (kl.inv_mem (vZ g hg))
  rcases xs _ h1 with h | h
  · exact cq (nc h)
  · right;calc T=(T*(k3 g hg)⁻¹)*k3 g hg:=by group
      _ = my*k3 g hg:=by rw[h]
 exact vD K h2 o jK mI O lv
  kl pW (fun _ => rfl) oY oZ pq qs my rV (fun _ => rfl) wQ rfl pX
  ko ow kF nk lk nU k3 vZ wW v0 y9
end S10
end S8
end Q3
namespace Q2
open OMA.S_mo_227440 Q3
open scoped Matrix
universe u
lemma oT {m:kK}:bG (@jX m):=by intro a b h;cases a<;>cases b<;>simp[jX,fU] at h<;>simp[h]
@[simp] lemma lQ {m:kK} (s:jF m⊕jF m) :
  jX s≠aF (0:jF (m+1)):=by
 cases s<;>simp[jX,b8]
@[simp] lemma mX {m:kK} (s:jF m⊕jF m) :
  jX s≠aM (0:jF (m+1)):=by
 cases s<;>simp[jX,b8]
lemma mL {m:kK} (Ad:jF (m+1)⊕jF (m+1)) :
   Ad=aF 0\/Ad=aM 0 \/ ∃ s:jF m⊕jF m,Ad=jX s:=by
 rcases Ad with i | i<;>cases i using iZ
 · exact cq rfl
 · exact cI (cI ⟨aF _,rfl⟩)
 · exact cI (cq rfl)
 · exact cI (cI ⟨aM _,rfl⟩)
@[simp] lemma qa {K:Type u}[k2 K]{m:kK}
 (g:j7 (jF m⊕jF m) (jF m⊕jF m) K) :
 kY g (aF 0) (aF 0)=1:=rfl
@[simp] lemma p7 {K:Type u}[k2 K]{m:kK}
 (g:j7 (jF m⊕jF m) (jF m⊕jF m) K) :
 kY g (aM 0) (aM 0)=1:=rfl
@[simp] lemma p9 {K:Type u}[k2 K]{m:kK}
 (g:j7 (jF m⊕jF m) (jF m⊕jF m) K) :
 kY g (aF 0) (aM 0)=0:=rfl
@[simp] lemma p8 {K:Type u}[k2 K]{m:kK}
 (g:j7 (jF m⊕jF m) (jF m⊕jF m) K) :
 kY g (aM 0) (aF 0)=0:=rfl
@[simp] lemma nt {K:Type u}[k2 K]{m:kK}
 (g:j7 (jF m⊕jF m) (jF m⊕jF m) K) (s:jF m⊕jF m) :
 kY g (aF 0) (jX s)=0:=by cases s<;>rfl
@[simp] lemma nq {K:Type u}[k2 K]{m:kK}
 (g:j7 (jF m⊕jF m) (jF m⊕jF m) K) (s:jF m⊕jF m) :
 kY g (aM 0) (jX s)=0:=by cases s<;>rfl
@[simp] lemma ns {K:Type u}[k2 K]{m:kK}
 (g:j7 (jF m⊕jF m) (jF m⊕jF m) K) (s:jF m⊕jF m) :
 kY g (jX s) (aF 0)=0:=by cases s<;>rfl
@[simp] lemma nr {K:Type u}[k2 K]{m:kK}
 (g:j7 (jF m⊕jF m) (jF m⊕jF m) K) (s:jF m⊕jF m) :
 kY g (jX s) (aM 0)=0:=by cases s<;>rfl
@[simp] lemma ng {K:Type u}[k2 K]{m:kK}
 (g:j7 (jF m⊕jF m) (jF m⊕jF m) K) (r c:jF m⊕jF m) :
 kY g (jX r) (jX c)=g r c:=by cases r<;>cases c<;>rfl
lemma np {K:Type u}[AddCommMonoid K]{m:kK}
  (f:jF (m+1)⊕jF (m+1)->K) :
  ∑ x,f x=f (aF 0)+f (aM 0) + ∑ s:jF m⊕jF m,f (jX s):=by
 simp only[Fintype.sum_sum_type,iI,jX];abel
lemma vF {K:Type u}[k2 K]{m:kK} :
  kY (1:j7 (jF m⊕jF m) (jF m⊕jF m) K)=1:=by
 ext r c
 rcases mL r with rfl | rfl | ⟨r',rfl⟩ <;>
  rcases mL c with rfl | rfl | ⟨c',rfl⟩ <;>
  simp[ak,oT.eq_iff,lQ,mX,(lQ _).symm,(mX _).symm]
lemma vG {K:Type u}[k2 K]{m:kK}
  (a b:j7 (jF m⊕jF m) (jF m⊕jF m) K) :
  kY (a*b)=kY a*kY b:=by
 ext r c;simp only[au,np]
 rcases mL r with rfl | rfl | ⟨r',rfl⟩ <;>
  rcases mL c with rfl | rfl | ⟨c',rfl⟩ <;>
  simp[au]
lemma s4 {K:Type u}[k2 K]{m:kK}
  (a:j7 (jF m⊕jF m) (jF m⊕jF m) K) :
  (kY a)ᵀ=kY aᵀ:=by
 ext r c
 rcases mL r with rfl | rfl | ⟨r',rfl⟩ <;>
  rcases mL c with rfl | rfl | ⟨c',rfl⟩ <;>
  simp[aZ]
lemma rc {K:Type u}[k2 K]{m:kK} :
 a8 (jF (m+1)) K (aF 0) (aF 0)=0:=rfl
lemma Bb {K:Type u}[k2 K]{m:kK} :
 a8 (jF (m+1)) K (aM 0) (aM 0)=0:=rfl
lemma q9 {K:Type u}[k2 K]{m:kK} :
 a8 (jF (m+1)) K (aF 0) (aM 0) = -1:=by simp[a8]
lemma Bc {K:Type u}[k2 K]{m:kK} :
 a8 (jF (m+1)) K (aM 0) (aF 0)=1:=by simp[a8]
lemma qv {K:Type u}[k2 K]{m:kK} (s:jF m⊕jF m) :
  a8 (jF (m+1)) K (aF 0) (jX s)=0:=by
 cases s with | inl _ => rfl | inr i=>simp[jX,a8,(b8 i).symm]
lemma zQ {K:Type u}[k2 K]{m:kK} (s:jF m⊕jF m) :
  a8 (jF (m+1)) K (aM 0) (jX s)=0:=by
 cases s with | inl i=>simp[jX,a8,(b8 i).symm] | inr _ => rfl
lemma tL {K:Type u}[k2 K]{m:kK} (s:jF m⊕jF m) :
  a8 (jF (m+1)) K (jX s) (aF 0)=0:=by
 cases s with | inl _ => rfl | inr i=>simp[jX,a8,b8 i]
lemma rJ {K:Type u}[k2 K]{m:kK} (s:jF m⊕jF m) :
  a8 (jF (m+1)) K (jX s) (aM 0)=0:=by
 cases s with | inl i=>simp[jX,a8,b8 i] | inr _ => rfl
lemma qT {K:Type u}[k2 K]{m:kK} (r c:jF m⊕jF m) :
  a8 (jF (m+1)) K (jX r) (jX c)=a8 (jF m) K r c:=by
 cases r<;>cases c<;>simp[jX,a8,ak,fU]
lemma rd {K:Type u}[k2 K]{m:kK}
  (g:am (jF m) K) :
  kY g.1∈am (jF (m+1)) K:=by
 have hg:g.1*a8 (jF m) K*g.1ᵀ=a8 (jF m) K:=cr.mp g.2;rw[cr,s4];ext r c;simp only[au,np]
 rcases mL r with rfl | rfl | ⟨r',rfl⟩ <;>
  rcases mL c with rfl | rfl | ⟨c',rfl⟩ <;>
  simp only[qa,p7,p9,p8,nt,nq,ns,nr,ng,rc,Bb,q9,Bc,qv,zQ,tL,rJ,qT,jV,ky,jW,jT,j2,kv,dG]
 simpa[au] using ki (ki hg r') c'
def ks (K:Type u) [k2 K] (m:kK):am (jF m) K →* am (jF (m+1)) K where
 toFun g:=⟨kY g.1,rd g⟩
 map_one':=ac vF
 map_mul' a b:=ac (vG a.1 b.1)
lemma nv (K:Type u) [k2 K] (m:kK):bG (ks K m):=by intro a b h;ext r c;simpa[ks] using ki (ki (jI aI h) (jX r)) (jX c)
lemma lE {K:Type u}[k2 K]{m:kK}
  (g:am (jF m) K) :
  ks K m g∈k5 K m:=by
 change (kY g.1).mulVec (bo (aF 0) 1)=bo (aF 0) 1;ext r;rw[cA];change kY g.1 r (aF 0) = _;rcases mL r with rfl | rfl | ⟨r',rfl⟩<;>simp
lemma nj {K:Type u}[k2 K]{n:kK}
  (g:am (jF n) K) :
  g.1ᵀ*a8 (jF n) K*g.1=a8 (jF n) K:=by
 have oF:(g⁻¹).1 = -a8 (jF n) K*g.1ᵀ*a8 (jF n) K:=es g;have nu:(g⁻¹).1*g.1=1:=jI aI (o8 g);rw[oF] at nu
 have:=jI (a8 (jF n) K * ·) nu
 simp only[<-az,cZ,h8,mF,bP,bu] at this;exact this
def nC {K:Type u}[k2 K]{n:kK} (x y:jF n⊕jF n->K):K :=
 jD x ((a8 (jF n) K).mulVec y)
lemma u4 {K:Type u}[k2 K]{n:kK}
  (g:am (jF n) K) (x y:jF n⊕jF n->K) :
  nC (g.1.mulVec x) (g.1.mulVec y)=nC x y:=by
 have h1:jD (g.1.mulVec x) ((a8 (jF n) K).mulVec (g.1.mulVec y))=jD x ((g.1ᵀ*a8 (jF n) K*g.1).mulVec y):=by rw[ce,gN,ce,gM,ce]
 change jD (g.1.mulVec x) ((a8 (jF n) K).mulVec (g.1.mulVec y))=jD x ((a8 (jF n) K).mulVec y);rw[h1,nj g]
lemma vq {K:Type u}[k2 K]{n:kK} (x y:jF n⊕jF n->K) :
  nC x y = -nC y x:=by
 simp only[nC,jD,bb,aS,<-fb];rw[c9];refine aj rfl fun i _ => aj rfl fun j _ => ?_
 have:a8 (jF n) K i j = -a8 (jF n) K j i:=by
  have:=ki (ki (Matrix.J_transpose (jF n) K) j) i
  simpa[aZ] using this
 rw[this];ring
lemma xE {K:Type u}[k2 K]{n:kK} (h2:(2:K)≠0) [NoZeroDivisors K]
  (x:jF n⊕jF n->K):nC x x=0:=by
 have:=vq x x
 have h0:(2:K)*nC x x=0:=by linear_combination this
 exact (mul_eq_zero.mp h0).resolve_left h2
def mw {K:Type u}[k2 K]{m:kK}
  (A:j7 (jF (m+1)⊕jF (m+1)) (jF (m+1)⊕jF (m+1)) K) :
  j7 (jF m⊕jF m) (jF m⊕jF m) K :=
 bK fun r c=>A (jX r) (jX c)
lemma pd {K:Type u}[k2 K]{m:kK}
  {g:am (jF (m+1)) K} (hg:g∈k5 K m) :
  g.1 (aM 0) (aF 0)=0 /\
  g.1 (aM 0) (aM 0)=1 /\
  ∀ s:jF m⊕jF m,g.1 (aM 0) (jX s)=0:=by
 have Qp:g.1.mulVec (bo (aF 0) 1)=bo (aF 0) 1:=hg;have F0:∀ c,g.1 (aM 0) c = -nC (bo (aF 0) 1) (g.1.mulVec (bo c 1)):=by intro c;rw[nC,single_dotProduct,jT,cA,bb,jD,np,rc,q9,ky,kv];simp only[qv,ky,dG,j2,sf,jT,mF];rfl
 have AX:∀ c,g.1 (aM 0) c = -nC (bo (aF 0) 1) (bo c 1):=by
  intro c;rw[F0 c];conv_lhs=>rw[<-Qp]
  rw[u4 g]
 have AO:∀ c,-nC (bo (aF (0:jF (m+1))) (1:K)) (bo c 1) = -a8 (jF (m+1)) K (aF 0) c:=fun c=>by rw[nC,single_dotProduct,jT,cA];rfl
 exact⟨by rw[AX,AO,rc,oG],
   by rw[AX,AO,q9,mF],
   fun s=>by rw[AX,AO,qv,oG]⟩
lemma st {K:Type u}[k2 K]{m:kK}
   {g:am (jF (m+1)) K} (hg:g∈k5 K m) :
   g.1 (aF 0) (aF 0)=1 /\
   ∀ s:jF m⊕jF m,g.1 (jX s) (aF 0)=0:=by
 have Qp:g.1.mulVec (bo (aF 0) 1)=bo (aF 0) 1:=hg;refine⟨?_,fun s => ?_⟩
 · have:=ki Qp (aF 0);rwa[cA,iW] at this
 · have:=ki Qp (jX s)
   rwa[cA,dB (lQ s)] at this
lemma tX {K:Type u}[k2 K]{m:kK}
  {g:am (jF (m+1)) K} (hg:g∈k5 K m) :
  mw g.1∈am (jF m) K:=by
 have hT:(mw g.1)ᵀ*a8 (jF m) K*mw g.1=a8 (jF m) K:=by have hgT:=nj g;obtain⟨_,_,KU⟩:=pd hg;ext r c;have ph:=ki (ki hgT (jX r)) (jX c);rw[<-qT,<-ph];simp only[au,aZ,mw,aT,np,KU,rc,q9,qv,tL,rJ,qT,jV,ky,j2,kv,dG]
 have hAT:(mw g.1)ᵀ∈am (jF m) K:=by rw[cr,br];exact hT
 simpa using dZ hAT
def oD (K:Type u) [k2 K] (m:kK):k5 K m →* am (jF m) K where
 toFun g:=⟨mw g.1.1,tX g.2⟩
 map_one':=by ext r c;simp[mw,ak,oT.eq_iff]
 map_mul' a b:=by obtain⟨_,Pt⟩:=st a.2;obtain⟨_,_,LB⟩:=pd b.2;apply ac;ext r c;change (a.1.1*b.1.1) (jX r) (jX c)=(mw a.1.1*mw b.1.1) r c;rw[au,np,Pt,LB,ky,jV,j2,kv];simp[au,mw]
lemma oQ {K:Type u}[k2 K]{m:kK}
  (g:am (jF m) K) :
  oD K m ⟨ks K m g,lE g⟩=g:=by
 ext r c;simp[oD,mw,ks]
lemma lP {K:Type u}[k2 K]{m:kK}
   (g:am (jF (m+1)) K) :
   g∈j3 K m ↔ ∃ hg:g∈k5 K m,oD K m ⟨g,hg⟩=1:=by
 constructor
 · rintro⟨hg,hs⟩
   refine⟨hg,?_⟩;apply ac;ext r c;rcases hs c with ⟨d,hd⟩;have ph:=ki hd (jX r);have RT:(0:K)=g.1 (jX r) (jX c)-bo (M:=fun _ => K) (jX c) 1 (jX r):=by simpa[dB (lQ r),cA] using ph
   change g.1 (jX r) (jX c)=(1:j7 _ _ K) r c;have h1:bo (M:=fun _ => K) (jX c) (1:K) (jX r)=(1:j7 (jF m⊕jF m) (jF m⊕jF m) K) r c:=by simp[cg,ak,oT.eq_iff]
   rw[<-h1];linear_combination -RT
 · rintro⟨hg,h1⟩
   obtain⟨_,_,KU⟩:=pd hg;refine⟨hg,fun s=>⟨g.1 (aF 0) (jX s),?_⟩⟩;ext r;change bo (M:=fun _ => K) (aF 0) (g.1 (aF 0) (jX s)) r=(g.1.mulVec (bo (jX s) 1)) r-bo (M:=fun _ => K) (jX s) 1 r;rw[cA];rcases mL r with rfl | rfl | ⟨r',rfl⟩
   · rw[iW,dB (lQ s).symm];exact (yI _).symm
   · rw[dB (by simp),dB (mX s).symm];simp[KU s]
   · have hp:g.1 (jX r') (jX s)=(1:j7 _ _ K) r' s :=
      ki (ki (jI aI h1) r') s
     rw[dB (lQ r')];change (0:K)=g.1 (jX r') (jX s)-bo (M:=fun _ => K) (jX s) 1 (jX r');rw[hp];simp only[cg,ak,oT.eq_iff];split_ifs<;>simp_all
lemma rD {K:Type u}[k2 K]{m:kK}
  (g:am (jF m) K) (h:j3 K m) :
  ks K m g*h.1*(ks K m g)⁻¹∈j3 K m:=by
 rw[lP];obtain⟨KX,Ei⟩:=(lP h.1).mp h.2
 have o0:ks K m g*h.1*(ks K m g)⁻¹∈k5 K m:=(k5 K m).mul_mem
   ((k5 K m).mul_mem (lE g) KX)
   ((k5 K m).inv_mem (lE g))
 refine⟨o0,?_⟩;change oD K m (⟨ks K m g,lE g⟩*⟨h.1,KX⟩*⟨ks K m g,lE g⟩⁻¹)=1;rw[jM,jM,kO,oQ,Ei,jW,j1]
def rP (K:Type u) [k2 K] (m:kK):am (jF m) K →* Ud (j3 K m) where
 toFun g :=
  { toFun:=fun h=>⟨ks K m g*h.1*(ks K m g)⁻¹,rD g h⟩
    invFun:=fun h=>⟨ks K m g⁻¹*h.1*(ks K m g⁻¹)⁻¹,rD g⁻¹ h⟩
    left_inv:=fun h=>by apply ac;simp[kO,jC]
    right_inv:=fun h=>by apply ac;simp[kO,jC]
    map_mul':=fun h₁ h₂=>by apply ac;simp[jC]}
 map_one':=ix fun h=>ac (by simp)
 map_mul' o6 pK:=ix fun h=>ac (by simp[jM,jC])
lemma s5 (K:Type u) [k2 K] (m:kK):tP (rP K m):=fun g h=>by change (ks K m g*h.1*(ks K m g)⁻¹).1=kY g.1*h.1.1*kY (g⁻¹).1;rw[<-kO (ks K m) g];rfl
lemma tZ {K:Type u}[k2 K]{m:kK}
  {φ:am (jF m) K →* Ud (j3 K m)}
  (JJ:tP φ) (g:am (jF m) K) (h:j3 K m) :
  (φ g h).1=ks K m g*h.1*(ks K m g)⁻¹:=by
 apply ac;rw[JJ g h,<-kO (ks K m) g];rfl
lemma mZ {K:Type u}[nQ K]{m:kK}
   (kf:2 < jY K) :
   let p:=jY K
   (∀ h:j3 K m,h^p=1) /\
   (∀ h₁ h₂ qp:j3 K m,(h₁*h₂*h₁⁻¹*h₂⁻¹)*qp=qp*(h₁*h₂*h₁⁻¹*h₂⁻¹)):=by
 intro p;have h2:(2:K)≠0:=fun h0=>by have:=eo (by norm_num) ((ringChar.spec K 2).mp h0);omega
 let qZ:j3 K m->j7 (jF (m+1)⊕jF (m+1)) (jF (m+1)⊕jF (m+1)) K:=fun h=>h.1.1
 have xW:∀ x y,qZ (x*y)=qZ x*qZ y:=fun _ _ => rfl;have q5:qZ 1=1:=rfl;have x6:∀ h:j3 K m,qZ h (aF 0) (aF 0)=1/\qZ h (aM 0) (aM 0)=1/\qZ h (aM 0) (aF 0)=0/\(∀ s,qZ h (jX s) (aF 0)=0)/\(∀ s,qZ h (aM 0) (jX s)=0)/\(∀ r s,qZ h (jX r) (jX s)=(1:j7 _ _ K) r s):=by intro h;obtain⟨KX,Ei⟩:=(lP h.1).mp h.2;obtain⟨e1,e2⟩:=st KX;obtain⟨e3,e4,e5⟩:=pd KX;exact⟨e1,e4,e3,e2,e5,fun r s=>ki (ki (jI aI Ei) r) s⟩
 have p0:∀ h₁ h₂:j3 K m,(∀ s,qZ (h₁*h₂) (aF 0) (jX s)=qZ h₁ (aF 0) (jX s)+qZ h₂ (aF 0) (jX s))/\(∀ s,qZ (h₁*h₂) (jX s) (aM 0)=qZ h₁ (jX s) (aM 0)+qZ h₂ (jX s) (aM 0))/\qZ (h₁*h₂) (aF 0) (aM 0)=qZ h₁ (aF 0) (aM 0)+qZ h₂ (aF 0) (aM 0) + ∑ s,qZ h₁ (aF 0) (jX s)*qZ h₂ (jX s) (aM 0):=by
   intro h₁ h₂;obtain⟨a1,_,_,a4,_,a6⟩:=x6 h₁;obtain⟨_,b2,_,_,b5,b6⟩:=x6 h₂;refine⟨fun s => ?_,fun s => ?_,?_⟩
   · rw[xW,au,np,a1,b5,jT,jV,j2]
     simp only[b6,ak,GE,jW,jV,c6,ae,↓reduceIte];ring
   · rw[xW,au,np,a4,b2,ky,jW,kv]
     simp only[a6,ak,Bl,jT,ky,h5,ae,↓reduceIte]
   · rw[xW,au,np,a1,b2,jT,jW];ring
 have FM:∀ h₁ h₂:j3 K m,(∀ s,qZ h₁ (aF 0) (jX s)=qZ h₂ (aF 0) (jX s))->(∀ s,qZ h₁ (jX s) (aM 0)=qZ h₂ (jX s) (aM 0))->qZ h₁ (aF 0) (aM 0)=qZ h₂ (aF 0) (aM 0)->h₁=h₂:=by
   intro h₁ h₂ e1 e2 e3;obtain⟨a1,a2,a3,a4,a5,a6⟩:=x6 h₁;obtain⟨b1,b2,b3,b4,b5,b6⟩:=x6 h₂;apply ac;apply ac;ext r c;change qZ h₁ r c=qZ h₂ r c
   rcases mL r with rfl | rfl | ⟨r',rfl⟩ <;>
     rcases mL c with rfl | rfl | ⟨c',rfl⟩
   · rw[a1,b1]
   · exact e3
   · exact e1 c'
   · rw[a3,b3]
   · rw[a2,b2]
   · rw[a5,b5]
   · rw[a4,b4]
   · exact e2 r'
   · rw[a6,b6]
 have BF:∀ h:j3 K m,∑ s,qZ h (aF 0) (jX s)*qZ h (jX s) (aM 0)=0:=by
   intro h;obtain⟨_,a2,_,_,a5,a6⟩:=x6 h;have hT:=nj h.1;have Ku:∀ s,qZ h (aF 0) (jX s) = ∑ t,a8 (jF m) K s t*qZ h (jX t) (aM 0):=by intro s;have hs:=ki (ki hT (jX s)) (aM 0);change ((qZ h)ᵀ*a8 (jF (m+1)) K*qZ h) (jX s) (aM 0) = _ at hs;rw[rJ] at hs;simp only[au,aZ,np,a2,a5,a6,ak,rc,q9,qv,tL,rJ,qT,jV,ky,jW,jT,j2,kv,ua,Bl,c6,ae,↓reduceIte] at hs;linear_combination -hs
   have mT:∑ s,qZ h (aF 0) (jX s)*qZ h (jX s) (aM 0) =
      nC (fun s=>qZ h (jX s) (aM 0)) (fun s=>qZ h (jX s) (aM 0)):=by
     simp only[nC,jD,bb];refine aj rfl fun s _ => by rw[Ku s,kq]
   rw[mT,xE h2]
 refine⟨?_,?_⟩
 · intro h
   have Fe:∀ k:kK,(∀ s,qZ (h^k) (aF 0) (jX s)=(k:K)*qZ h (aF 0) (jX s))/\(∀ s,qZ (h^k) (jX s) (aM 0)=(k:K)*qZ h (jX s) (aM 0))/\qZ (h^k) (aF 0) (aM 0)=(k:K)*qZ h (aF 0) (aM 0):=by
     intro k;induction k with
     | zero =>
      refine⟨fun s=>by rw[pE,q5,ak,jS (lQ s).symm];simp,fun s=>by rw[pE,q5,ak,jS (mX s)];simp,by rw[pE,q5];simp⟩
     | succ k ih =>
      obtain⟨ih1,ih2,ih3⟩:=ih;obtain⟨m1,m2,m3⟩:=p0 (h^k) h;refine⟨fun s=>by rw[lC,m1,ih1];push_cast;ring,fun s=>by rw[lC,m2,ih2];push_cast;ring,?_⟩
      rw[lC,m3,ih3];have vj:∑ s,qZ (h^k) (aF 0) (jX s)*qZ h (jX s) (aM 0)=0:=by simp_rw[ih1,jC,<-aS,BF,jV]
      rw[vj];push_cast;ring
   obtain⟨e1,e2,e3⟩:=Fe p;have DF:(p:K)=0:=cm K p
   exact FM (h^p) 1
     (fun s=>by rw[e1 s,DF,ky,q5,ak,jS (lQ s).symm])
     (fun s=>by rw[e2 s,DF,ky,q5,ak,jS (mX s)])
     (by rw[e3,DF,ky,q5];rfl)
 · intro h₁ h₂ qp
   have Gh:∀ x s,qZ (x⁻¹) (aF 0) (jX s) = -qZ x (aF 0) (jX s):=fun x s=>by
     have:=(p0 x x⁻¹).1 s
     rw[j1,q5,ak,jS (lQ s).symm] at this;linear_combination -this
   have Gd:∀ x s,qZ (x⁻¹) (jX s) (aM 0) = -qZ x (jX s) (aM 0):=fun x s=>by
     have:=(p0 x x⁻¹).2.1 s
     rw[j1,q5,ak,jS (mX s)] at this;linear_combination -this
   let z:=h₁*h₂*h₁⁻¹*h₂⁻¹
   have UK:∀ s,qZ z (aF 0) (jX s)=0:=fun s=>by rw[(p0 (h₁*h₂*h₁⁻¹) h₂⁻¹).1,(p0 (h₁*h₂) h₁⁻¹).1,(p0 h₁ h₂).1,Gh h₁,Gh h₂];ring
   have UI:∀ s,qZ z (jX s) (aM 0)=0:=fun s=>by rw[(p0 (h₁*h₂*h₁⁻¹) h₂⁻¹).2.1,(p0 (h₁*h₂) h₁⁻¹).2.1,(p0 h₁ h₂).2.1,Gd h₁,Gd h₂];ring
   exact FM (z*qp) (qp*z) (fun s=>by rw[(p0 z qp).1,(p0 qp z).1,UK s,kv,j2])
     (fun s=>by rw[(p0 z qp).2.1,(p0 qp z).2.1,UI s,kv,j2])
     (by rw[(p0 z qp).2.2,(p0 qp z).2.2];simp only[UK,UI,ky,jV,dG,j2];exact k0 _ _)
section S5
variable {G Mp:Type u}[oI G][oI Mp] (j5:Mp →* G)
lemma rF {M:Type*}[oI M]{p:kK} (hp:Odd p)
  {a b:M} (ha:a^p=1) (hb:b^p=1)
  (yf:(b*a*b⁻¹*a⁻¹)*a=a*(b*a*b⁻¹*a⁻¹))
  (B5:(b*a*b⁻¹*a⁻¹)*b=b*(b*a*b⁻¹*a⁻¹)) :
  (a*b)^p=1:=by
 let c:=b*a*b⁻¹*a⁻¹
 have Po:b*a=c*a*b:=by simp[c,jC]
 have Pd:yP c a:=yf;have Te:yP c b:=B5;have Tm:∀ k:kK,b*a^k=c^k*a^k*b:=by
  intro k;induction k with
  | zero=>simp
  | succ k ih =>
   calc b*a^(k+1)=(b*a^k)*a:=by rw[lC,jC]
     _ = c^k*a^k*(b*a):=by rw[ih,jC]
     _ = c^k*a^k*(c*a*b):=by rw[Po]
     _ = c^k*(a^k*c)*a*b:=by group
     _ = c^(k+1)*a^(k+1)*b:=by rw[(Pd.pow_right k).symm.eq,<-jC (c^k) c,<-lC,jC (c^(k+1)) (a^k) a,<-lC]
 have CY:c^p=1:=by
  have:=Tm p
  rw[ha,jW,jW] at this;exact o7 (this.symm.trans (jT b).symm)
 have Tp:∀ k:kK,(a*b)^k=c^(k*(k-1)/2)*a^k*b^k:=by
  intro k;induction k with
  | zero=>simp
  | succ k ih =>
   have Pn:∀ r:kK,b^r*a=c^r*a*b^r:=fun r=>by
    induction r with
    | zero=>simp
    | succ j ihj =>
     calc b^(j+1)*a=b^j*(b*a):=by rw[lC,jC]
       _ = b^j*c*a*b:=by rw[Po];group
       _ = c*(b^j*a)*b:=by rw[(Te.pow_right j).symm.eq];group
       _ = c*(c^j*a*b^j)*b:=by rw[ihj]
       _ = c^(j+1)*a*b^(j+1):=by rw[ve c j,lC b j];group
   have Ro:k*(k-1)/2+k=(k+1)*k/2:=by
    cases k with
    | zero=>simp
    | succ j =>
     have hd:2∣(j+1)*j:=(gU (j+1)).two_dvd;have O6:2∣(j+2)*(j+1):=(gU (j+2)).two_dvd;rcases hd with ⟨u,hu⟩;rcases O6 with ⟨v,hv⟩;have hvu:v=u+(j+1):=by nlinarith
     simp[hu,hv,hvu]
   calc (a*b)^(k+1)=c^(k*(k-1)/2)*a^k*(b^k*a)*b:=by
         rw[lC,ih];group
     _ = c^(k*(k-1)/2)*(a^k*c^k)*a*(b^k*b):=by rw[Pn k];group
     _ = c^(k*(k-1)/2+k)*a^(k+1)*b^(k+1):=by rw[((Pd.pow_left k).pow_right k).symm.eq,<-jC (c ^ _) (c^k),<-se,jC (c ^ _) (a^k) a,<-lC,<-lC]
     _ = c^((k+1)*k/2)*a^(k+1)*b^(k+1):=by rw[Ro]
 rw[Tp p,ha,hb,jW,jW];rcases hp with ⟨r,rfl⟩;have SP:(2*r+1)*(2*r)/2=(2*r+1)*r:=by rw[show (2*r+1)*(2*r)=((2*r+1)*r)*2 by ring,Nat.mul_div_cancel _ (by norm_num)]
 rw[ii,SP,o3,CY,pt]
noncomputable def xF {K:Type u}[nQ K][jO K]
   (kf:2 < jY K) {m:kK}
   {Mp:Type u}[oI Mp][jO Mp]
   (p:Mp →* am (jF (m+1)) K)
   (pf:pu K (m+1) Mp p) :
   j3 K m →* Mp :=
 have pJ:Odd (jY K):=by
   rcases cE K (jY K) with hp | hz
   · exact hp.odd_of_ne_two (by omega)
   · omega
 have uA : ∀ h:j3 K m,h.1^jY K=1:=fun h=>jI aI ((mZ (K:=K) (m:=m) kf).1 h);have nT:=(mZ (K:=K) (m:=m) kf).2
 { toFun:=fun h=>mf p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 pJ h.1 (uA h)
   map_one':=(lG p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 pJ
     (uA 1) (kD p) (pt _)).symm
   map_mul':=fun h₁ h₂=>by
     symm;let a:=mf p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 pJ h₁.1 (uA h₁)
     let b:=mf p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 pJ h₂.1 (uA h₂)
     refine lG p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 pJ (uA (h₁*h₂)) ?_ ?_
     · simp[jM,lT]
     · refine rF pJ
         (px p _ _ _ pJ h₁.1 (uA h₁))
         (px p _ _ _ pJ h₂.1 (uA h₂)) ?_ ?_
       ·
         let c:=b*a*b⁻¹*a⁻¹
         have R3:p c=(h₂*h₁*h₂⁻¹*h₁⁻¹).1:=by simp[c,a,b,jM,kO,lT]
         have Lr:p c*h₁.1*(p c)⁻¹=h₁.1:=by
          rw[R3]
          have:=jI aI (nT h₂ h₁ h₁)
          exact II this
         exact lI (lb p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 pJ c (uA h₁) (uA h₁) Lr)
       · let c:=b*a*b⁻¹*a⁻¹
         have R3:p c=(h₂*h₁*h₂⁻¹*h₁⁻¹).1:=by simp[c,a,b,jM,kO,lT]
         have Lq:p c*h₂.1*(p c)⁻¹=h₂.1:=by
          rw[R3]
          have:=jI aI (nT h₂ h₁ h₂)
          exact II this
         exact lI (lb p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 pJ c (uA h₂) (uA h₂) Lq)}
lemma tq {E B A:Type*}[jO E][jO B]
  [jO A]{p:E->B} (hp:nM p) {i:A->B}
  (hi:dS i) (wx:bG i) :
  let E' := { e:E // p e∈bR i}
  ∃ q:E' -> A,(∀ e':E',i (q e')=p e'.1)/\nM q:=by
 classical
 intro E';have OU:∀ e':E',∃ a:A,i a=p e'.1:=fun e'=>e'.2;let q:E' -> A:=fun e'=>(OU e').choose
 have hq:∀ e':E',i (q e')=p e'.1:=fun e'=>(OU e').choose_spec;have CL:jH q:=by
  rw[hi.continuous_iff]
  have:i ∘ q=p ∘ aI:=funext hq
  rw[this];exact hp.continuous.comp jZ
 refine⟨q,hq,?_⟩;intro vw;obtain⟨Jg,V,LC,hVo,_,H,hH⟩:=hp (i vw);let U:QJ A:=i ⁻¹' V
 have UP:Cp U:=hVo.preimage hi.continuous
 let eFib:q ⁻¹' {vw} ≃ₜ p ⁻¹' {i vw} :=
  { toFun:=fun x=>⟨x.1.1,by change p x.1.1=i vw;rw[<-hq x.1,show q x.1=vw from x.2]⟩
    invFun:=fun y=>⟨⟨y.1,⟨vw,(show p y.1=i vw from y.2).symm⟩⟩,wx (by rw[hq];exact y.2)⟩
    left_inv:=fun _ => rfl
    right_inv:=fun _ => rfl
    continuous_toFun:=aB (continuous_subtype_val.comp jZ)
     (fun x=>by change p x.1.1=i vw;rw[<-hq x.1,show q x.1=vw from x.2])
    continuous_invFun:=aB
     (aB jZ (fun y=>⟨vw,(show p y.1=i vw from y.2).symm⟩))
     (fun y=>wx (by rw[hq];exact y.2))}
 have K9:zS (q ⁻¹' {vw}):=eFib.isEmbedding.discreteTopology;have CR:∀ x:q ⁻¹' U,x.1.1∈p ⁻¹' V:=fun x=>by change p x.1.1∈V;rw[<-hq x.1];exact x.2
 have FE:∀ uf:U×q ⁻¹' {vw},p (H.symm (⟨i uf.1.1,uf.1.2⟩,eFib uf.2)).1∈bR i:=by
  intro uf
  have:=(hH (H.symm (⟨i uf.1.1,uf.1.2⟩,eFib uf.2))).symm
  rw[H.apply_symm_apply] at this;exact⟨uf.1.1,this.symm⟩
 have FD:∀ uf:U×q ⁻¹' {vw},q ⟨(H.symm (⟨i uf.1.1,uf.1.2⟩,eFib uf.2)).1,FE uf⟩=uf.1.1:=fun uf=>wx (by
  rw[hq]
  have:=(hH (H.symm (⟨i uf.1.1,uf.1.2⟩,eFib uf.2))).symm
  rwa[H.apply_symm_apply] at this)
 let H':q ⁻¹' U ≃ₜ U×q ⁻¹' {vw} :=
  { toFun:=fun x=>(⟨q x.1,x.2⟩,eFib.symm (H ⟨x.1.1,CR x⟩).2)
    invFun:=fun uf=>⟨⟨(H.symm (⟨i uf.1.1,uf.1.2⟩,eFib uf.2)).1,FE uf⟩,by
     change q _ ∈ U;rw[FD uf];exact uf.1.2⟩
    left_inv:=fun x=>by apply ac;apply ac;simp only[eFib.apply_symm_apply];have GP:(⟨i (q x.1),x.2⟩:V)=(H ⟨x.1.1,CR x⟩).1:=ac ((hq x.1).trans (hH ⟨x.1.1,CR x⟩).symm);rw[GP,Prod.mk.eta,H.symm_apply_apply]
    right_inv:=fun uf=>by refine eI (ac (FD uf)) ?_;simp only[H.apply_symm_apply,eFib.symm_apply_apply]
    continuous_toFun :=
     (aB (CL.comp jZ) (fun x=>x.2)).prodMk
      (eFib.symm.continuous.comp (continuous_snd.comp (H.continuous.comp
       (aB (continuous_subtype_val.comp jZ) CR))))
    continuous_invFun :=
     aB (aB
      (continuous_subtype_val.comp (H.symm.continuous.comp
       ((aB (hi.continuous.comp (continuous_subtype_val.comp rr))
        (fun uf=>uf.1.2)).prodMk
        (eFib.continuous.comp rq)))) FE)
      (fun uf=>by change q _ ∈ U;rw[FD uf];exact uf.1.2)}
 exact⟨K9,U,LC,UP,UP.preimage CL,H',fun _ => rfl⟩
lemma tp (K:Type u) [nQ K][jO K][nn K] (kf:2 < jY K) (m:kK) (Mp:Type u) [oI Mp][jO Mp] (p:Mp →* am (jF (m+1)) K) (pf:pu K (m+1) Mp p) (DN:jH (ks K m)) (φ:am (jF m) K →* Ud (j3 K m)) (JJ:tP φ) (t5:Type u) [oI t5][jO t5] (p':t5 →* am (jF m) K) (ι:t5 →* Mp) (sv:bG ι) (Cv:dS ι) (Eu:∀ y:Mp,p y∈(ks K m).range -> ∃ x:t5,ι x=y) (pr:∀ x:t5,ks K m (p' x)=p (ι x)):∃(e:(j3 K m ⋊[φ.comp p'] t5) ≃* (k5 K m).comap p),jH (fun q:j3 K m×t5=>e (b9 q.1*bW q.2))/\jH (fun y:(k5 K m).comap p=>((e.symm y).left,(e.symm y).right)) /\ ∀(h:j3 K m) (x:t5),((p (e (b9 h*bW x)).1:am (jF (m+1)) K):j7 (jF (m+1)⊕jF (m+1)) (jF (m+1)⊕jF (m+1)) K)=(h.1:j7 _ _ K)*kY (p' x).1:=by
 have _:k1 Mp:=pf.1;have pJ:Odd (jY K):=by
  rcases cE K (jY K) with hp | hz
  · exact hp.odd_of_ne_two (by omega)
  · omega
 have A6:∀ h:j3 K m,h.1^jY K=1:=fun h=>jI aI ((mZ (K:=K) (m:=m) kf).1 h);let sH:j3 K m →* Mp:=xF kf p pf
 have Kp:∀ h:j3 K m,sH h=mf p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 pJ h.1 (A6 h):=fun _ => rfl;have uw:∀ h:j3 K m,p (sH h)=h.1:=fun h=>lT p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 pJ h.1 (A6 h);have HA:∀ h:j3 K m,(sH h)^jY K=1:=fun h=>px p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 pJ h.1 (A6 h)
 have Ax:jH sH:=pD p pf.2.2.1 pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 pJ
    (fun h:j3 K m=>h.1) jZ A6
 let Jp:=(k5 K m).comap p
 have CJ:∀ h:j3 K m,sH h∈Jp:=fun h=>by change p (sH h)∈k5 K m;rw[uw];exact h.2.1
 have A4:∀ x:t5,ι x∈Jp:=fun x=>by change p (ι x)∈k5 K m;rw[<-pr x];exact lE (p' x)
 let JF:j3 K m →* Jp :=
  { toFun:=fun h=>⟨sH h,CJ h⟩
    map_one':=ac sH.map_one
    map_mul':=fun a b=>ac (sH.map_mul a b)}
 let JE:t5 →* Jp :=
  { toFun:=fun x=>⟨ι x,A4 x⟩
    map_one':=ac ι.map_one
    map_mul':=fun a b=>ac (ι.map_mul a b)}
 have Lh:∀(x:t5) (h:j3 K m),JF ((φ.comp p') x h)=JE x*JF h*(JE x)⁻¹:=fun x h=>by
  apply ac;symm;change ι x*sH h*(ι x)⁻¹=sH (φ (p' x) h);rw[Kp (φ (p' x) h)];refine lG p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 pJ (A6 (φ (p' x) h)) ?_ ?_
  · rw[jM,jM,kO,uw,<-pr x,tZ JJ]
  · rw[tN,HA h,jW,j1]
 let Bh:(j3 K m ⋊[φ.comp p'] t5) →* Jp:=iR JF JE (fun x=>h6 (Lh x))
 have uV:∀(h:j3 K m) (x:t5),(Bh (b9 h*bW x)).1=sH h*ι x:=fun h x=>by rw[jM,iQ,iP];rfl
 let r0:Jp->j3 K m:=fun y =>
  let py:k5 K m:=⟨p y.1,y.2⟩
  let g:=oD K m py
  ⟨p y.1*(ks K m g)⁻¹,(lP _).mpr
    ⟨(k5 K m).mul_mem y.2 ((k5 K m).inv_mem (lE g)),by
     change oD K m (py*⟨ks K m g,lE g⟩⁻¹)=1;simp[jM,kO,oQ,g]⟩⟩
 have CV:∀ y:Jp,∃ x:t5,ι x=(sH (r0 y))⁻¹*y.1:=fun y=>Eu _ ⟨oD K m ⟨p y.1,y.2⟩,by
    simp[jM,kO,uw,r0,jC]⟩
 let extractM:Jp->t5:=fun y=>(CV y).choose
 have wC:∀ y:Jp,ι (extractM y)=(sH (r0 y))⁻¹*y.1:=fun y=>(CV y).choose_spec;let invJ:Jp->(j3 K m ⋊[φ.comp p'] t5):=fun y=>b9 (r0 y)*bW (extractM y)
 have Ks:gu invJ Bh:=fun y=>by apply ac;dsimp only[invJ];rw[uV,wC,mS]
 have Oi:gB invJ Bh:=fun z=>by
  have hz:z=b9 z.left*bW z.right:=(iU z).symm;have Uk:(Bh z).1=sH z.left*ι z.right:=by conv_lhs=>rw[hz];exact uV _ _
  have Up:p (Bh z).1=z.left.1*ks K m (p' z.right):=by rw[Uk,jM,uw,pr]
  have NY:oD K m ⟨p (Bh z).1,(Bh z).2⟩=p' z.right:=by obtain⟨KX,Ei⟩:=(lP z.left.1).mp z.left.2;have pT:(⟨p (Bh z).1,(Bh z).2⟩:k5 K m)=⟨z.left.1,KX⟩*⟨ks K m (p' z.right),lE _⟩:=ac Up;rw[pT,jM,Ei,jT,oQ]
  have OT:r0 (Bh z)=z.left:=by apply ac;change p (Bh z).1*(ks K m (oD K m ⟨p (Bh z).1,(Bh z).2⟩))⁻¹=z.left.1;rw[NY,Up,IJ]
  have SG:extractM (Bh z)=z.right:=sv (by
    rw[wC,OT,Uk,Jy])
  dsimp only[invJ];rw[OT,SG];exact hz.symm
 let e:(j3 K m ⋊[φ.comp p'] t5) ≃* Jp :=
  { Bh with invFun:=invJ,left_inv:=Oi,right_inv:=Ks}
 have D2:jH (fun q:j3 K m×t5=>e (b9 q.1*bW q.2)):=(aB
    ((Ax.comp rr).mul (Cv.continuous.comp rq))
    (fun q=>Jp.mul_mem (CJ q.1) (A4 q.2))).congr
    (fun q=>ac (uV q.1 q.2).symm)
 have uJ:jH r0:=by
  have CP:jH (fun y:Jp=>p y.1):=pf.2.2.1.continuous.comp jZ
  have zy:jH (fun y:Jp=>oD K m ⟨p y.1,y.2⟩):=aB (kh fun r c=>(j9 (jX r) (jX c)).comp
      ((jZ:jH (fun g:am (jF (m+1)) K=>g.1)).comp CP)) _
  have HY:jH (fun g:am (jF m) K=>g⁻¹):=aB
     (((continuous_const.matrix_mul continuous_subtype_val.matrix_transpose).matrix_mul
      j6).congr fun g=>(es g).symm) _
  have FC:jH (fun y:Jp=>(ks K m (oD K m ⟨p y.1,y.2⟩))⁻¹):=(DN.comp (HY.comp zy)).congr fun y=>kO (ks K m) _
  exact aB
    (aB
     ((continuous_subtype_val.comp CP).matrix_mul (continuous_subtype_val.comp FC)) _) _
 have ya:jH extractM:=by
  rw[Cv.continuous_iff]
  exact (((Ax.comp uJ).inv.mul jZ).congr
    fun y=>(wC y).symm)
 have D3:jH (fun y:Jp=>((e.symm y).left,(e.symm y).right)):=by refine (uJ.prodMk ya).congr fun y => ?_;change (r0 y,extractM y)=((invJ y).left,(invJ y).right);simp only[invJ,iO,iT,iS,kD,jW,iN,iL,iK,jT]
 exact⟨e,D2,D3,fun h x=>by
  change (p (Bh (b9 h*bW x)).1).1 = _;rw[uV,jM,uw,<-pr x];rfl⟩
theorem u6 (K:Type u) [nQ K][jO K][nn K] (kf:2 < jY K) (m:kK) (Mp:Type u) [oI Mp][jO Mp] (p:Mp →* am (jF (m+1)) K) (pf:pu K (m+1) Mp p) (φ:am (jF m) K →* Ud (j3 K m)) (JJ:tP φ) (wt:∀ s:am (jF m) K →* Mp,jH s->p.comp s≠ks K m):∃(t5:Type u) (_:oI t5) (_:jO t5) (p':t5 →* am (jF m) K) (_:pu K m t5 p') (e:(j3 K m ⋊[φ.comp p'] t5) ≃* (k5 K m).comap p),jH (fun q:j3 K m×t5=>e (b9 q.1*bW q.2))/\jH (fun y:(k5 K m).comap p=>((e.symm y).left,(e.symm y).right)) /\ ∀(h:j3 K m) (x:t5),((p (e (b9 h*bW x)).1:am (jF (m+1)) K):j7 (jF (m+1)⊕jF (m+1)) (jF (m+1)⊕jF (m+1)) K)=(h.1:j7 _ _ K)*kY (p' x).1:=by
 have:k1 Mp:=pf.1
 have:yN Mp:=pf.2.1
 let T7:pF (am (jF (m+1)) K):=(ks K m).range
 let Mp'sub:pF Mp:=T7.comap p
 let t5:Type u:=Mp'sub
 have sl:dS (ks K m):=by
  have AQ:jH (ks K m):=by
    refine aB (kh fun r c => ?_) _
    rcases mL r with rfl | rfl | ⟨r',rfl⟩ <;>
     rcases mL c with rfl | rfl | ⟨c',rfl⟩ <;>
     simp only[qa,p7,p9,p8,nt,nq,ns,nr,ng]
    all_goals try exact j6
    exact (j9 r' c').comp jZ
  let ret:am (jF (m+1)) K->j7 (jF m⊕jF m) (jF m⊕jF m) K:=fun g=>mw g.1
  have DA:jH ret:=kh fun r c=>by change jH (fun a:am (jF (m+1)) K=>a.1 (jX r) (jX c));exact (j9 (jX r) (jX c)).comp jZ
  have yc:(fun x:am (jF m) K=>ret (ks K m x))=aI:=by ext x r c;simp[ret,mw,ks]
  have DO:dS (ret ∘ ks K m):=by change dS (fun x=>ret (ks K m x));rw[yc];exact e9
  exact ig AQ DA DO
 obtain⟨q,hq,KA⟩:=tq pf.2.2.1 sl (nv K m)
 let p':t5 →* am (jF m) K :=
  { toFun:=fun x=>q ⟨x.1,x.2⟩
    map_one':=nv K m (by rw[hq ⟨(1:t5).1,(1:t5).2⟩,kD];exact kD p)
    map_mul':=fun a b=>nv K m (by
     rw[hq ⟨(a*b).1,(a*b).2⟩,jM,hq ⟨a.1,a.2⟩,hq ⟨b.1,b.2⟩];exact jM p a.1 b.1)}
 have KE:∀ x:t5,p' x=q ⟨x.1,x.2⟩:=fun _ => rfl;have pr:∀ x:t5,ks K m (p' x)=p x.1:=fun x=>hq ⟨x.1,x.2⟩;have Gq:pu K m t5 p':=by
  have N3:nM p':=by
    have:(p':t5 -> _)=fun x=>q ⟨x.1,x.2⟩:=funext KE
    rw[this];exact KA
  refine⟨inferInstance,inferInstance,N3,?_,?_,?_,?_⟩
  · intro g
    obtain⟨y,hy⟩:=pf.2.2.2.1 (ks K m g);have hym:y∈Mp'sub:=⟨g,hy.symm⟩;exact⟨⟨y,hym⟩,nv K m (by rw[pr,hy])⟩
  · intro x hx
    rw[cC];intro y;apply ac;have hxk:x.1∈p.ker:=by rw[bN,<-pr x,bN.mp hx,kD]
    exact cC.mp (pf.2.2.2.2.1 hxk) y.1
  · have Fz:p'.ker ≃ p.ker :=
     { toFun:=fun x=>⟨x.1.val,by
        rw[bN,<-pr x.1,bN.mp x.2,kD]⟩
       invFun:=fun k=>⟨⟨k.1,⟨1,by rw[kD,bN.mp k.2]⟩⟩,
        nv K m (by rw[pr,bN.mp k.2,kD])⟩
       left_inv:=fun _ => rfl
       right_inv:=fun _ => rfl}
    rw[ef Fz,pf.2.2.2.2.2.1]
  · rintro⟨s,vQ,NO⟩
    refine wt (Mp'sub.subtype.comp s) (continuous_subtype_val.comp vQ) ?_;ext1 g;change p (s g).1=ks K m g;rw[<-pr (s g)]
    have:p' (s g)=g:=gT NO g
    rw[this]
 obtain⟨e,Qt,B5,mT⟩:=tp K kf m Mp p pf sl.continuous φ JJ
  t5 p' Mp'sub.subtype Subtype.val_injective e9
  (fun y hy=>⟨⟨y,hy⟩,rfl⟩) pr
 exact⟨t5,inferInstance,inferInstance,p',Gq,e,Qt,B5,mT⟩
end S5
end Q2
section S2
open OMA.S_mo_227440 Q1 Q2 Q3
universe u v
lemma o1 {K:Type u}[nQ K]{n:kK} (j:jF n) (y:K) :
  (lW j y)^jY K=1:=by
 have hk:∀ k:kK,(lW j y)^k=lW j ((k:K)*y):=fun k=>by
  induction k with
  | zero=>apply ac;simp[lW,bz]
  | succ k ih =>
   rw[lC,ih];apply ac;simp[lW,af,ly,sn,k0]
 rw[hk,cm K,ky];apply ac;simp[lW,bz]
lemma w8 {G Mp:Type u}[oI G][oI Mp] (p:Mp →* G)
   (kt:p.ker<=bm Mp) (kp:ay p.ker=2) :
   ∃ ζ:Mp,ζ∈p.ker/\ζ≠1/\ζ ^ 2=1/\(∀ g:Mp,ζ*g=g*ζ)/\(∀ z∈p.ker,z=1\/z=ζ):=by
 have _:sQ p.ker:=gq (by omega);let _:ll p.ker:=ar _
 have OL:bl p.ker=2:=by rwa[<-bj]
 classical
 obtain⟨z,Hf⟩:∃ z:p.ker,z≠1:=Fintype.exists_ne_of_one_lt_card (α:=p.ker) (by omega) 1;have pY:z.1≠1:=fun h=>Hf (ac h);refine⟨z.1,z.2,pY,pS p kp z.2,fun g=>(cC.mp (kt z.2) g).symm,fun w hw => ?_⟩
 have Fg:({1,z}:ld p.ker)=an :=
   Finset.eq_univ_of_card _ (by rw[e7 Hf.symm,OL])
 have hm:(⟨w,hw⟩:p.ker)∈({1,z}:ld p.ker):=Fg.symm ▸ ae _;rcases db.mp hm with h | h
 · exact cq (jI aI h)
 · exact cI (jI aI (fk.mp h))
theorem qm (K:Type u) [nQ K][mh K][jO K][kz K] (kf:2 < jY K) (o:Kˣ) (jK:jU K o=1) {n:kK} (_:1<=n)
  (Mp:Type u) [oI Mp][jO Mp]
  (p:Mp →* am (jF n) K) (pf:pu K n Mp p) :
  have lj:Odd (jY K):=(mR K kf).2.1
  ∃ ζ:Mp,ζ∈p.ker/\ζ≠1/\ζ ^ 2=1/\(∀ g:Mp,ζ*g=g*ζ)/\(∀ z∈p.ker,z=1\/z=ζ) /\ ∀ j:jF n,
      let mc:=fun x:K=>mf p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1
       lj (mj j x) (lF _)
      let m5:=fun y:K=>mf p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1
       lj (lW j y) (o1 j y)
      let mv:=fun a:Kˣ=>mc (a:K)*m5 (-(a:K)⁻¹)*mc (a:K)
      let sF:=fun a:Kˣ=>mv a*(mv 1)⁻¹
      (∀ x y,mc (x+y)=mc x*mc y) /\
      (∀ x y,m5 (x+y)=m5 x*m5 y) /\
      mc 1≠1 /\
      (∀ a b,sF a*sF b=(if mz K o jK a b then ζ else 1)*sF (a*b)) /\
      (∀ a x,sF a*mc x*(sF a)⁻¹=mc ((a:K)^2*x)) /\
      (∀ a,(mv 1)⁻¹*sF a*mv 1=sF a⁻¹) /\
      (∀ g∈aV ({ζ} ∪ bR mc ∪ bR m5),∃(e:Bool) (x y:K) (a:Kˣ) (z:K),g=(if e then ζ else 1)*mc x*m5 y*sF a*mc z):=by
 obtain⟨Rs,J9,t1,km,kt,kp,wt⟩:=pf;have _ := Rs;have _ := J9;have _:rs K:=ok K;have lj:Odd (jY K):=(mR K kf).2.1;obtain⟨ζ,xi,pY,sK,q1,w5⟩:=w8 p kt kp;let mc:jF n->K->Mp:=fun j x=>mf p km kt kp lj (mj j x) (show mj j x^jY K=1 from lF _)
 let m5:jF n->K->Mp:=fun j y=>mf p km kt kp lj (lW j y) (o1 j y)
 let mv:jF n->Kˣ->Mp:=fun j a=>mc j (a:K)*m5 j (-(a:K)⁻¹)*mc j (a:K)
 let sF:jF n->Kˣ->Mp:=fun j a=>mv j a*(mv j 1)⁻¹
 have wn:∀(j:jF n) (x y:K),mj j (x+y)=mj j x*mj j y:=fun j x y=>by apply ac;simp[mj,mP,af,<-sn,k0]
 have mK:∀ j x y,mc j (x+y)=mc j x*mc j y:=fun j x y=>(nE p km kt kp lj (show mj j x^jY K=1 from lF _) (show mj j y^jY K=1 from lF _) _
    (by rw[<-wn,<-wn,k0 x y]) (by rw[<-wn])).symm
 have qb:∀(j:jF n) (x y:K),lW j (x+y)=lW j x*lW j y:=fun j x y=>by apply ac;simp[lW,af,<-sn,k0]
 have n5:∀ j x y,m5 j (x+y)=m5 j x*m5 j y:=fun j x y=>(nE p km kt kp lj (o1 j x) (o1 j y) _
    (by rw[<-qb,<-qb,k0]) (by rw[<-qb])).symm
 have JT:∀ j a,p (mv j a)=qJ j a:=fun j a=>by dsimp only[mv,mc,m5];rw[jM,jM,lT,lT];rfl
 have DS:∀ j a,p (sF j a)=mm (kP j a):=fun j a=>by simp[sF,JT,oB,mW]
 have Aj:∀ j (a:Kˣ) x,mv j a*mc j x*(mv j a)⁻¹=m5 j (-((a⁻¹:Kˣ):K)^2*x):=fun j a x=>lb p km kt kp lj (mv j a) _ _
    (by rw[JT,oP])
 have vi:∀ j (a:Kˣ) y,mv j a*m5 j y*(mv j a)⁻¹=mc j (-(a:K)^2*y):=fun j a y=>lb p km kt kp lj (mv j a) _ _
    (by rw[JT,vE])
 have wl:∀ j (a:Kˣ),mv j a=m5 j (-(a:K)⁻¹)*mc j (a:K)*m5 j (-(a:K)⁻¹):=fun j a=>by
    have ha:=a.ne_zero;have h0:m5 j 0=1:=mo ((n5 j 0 0).symm.trans (by rw[j2,jW]));have yD:mc j 0=1:=mo ((mK j 0 0).symm.trans (by rw[j2,jW]));have hc:mv j a*m5 j (a:K)⁻¹=m5 j (-(a:K)⁻¹)*mc j (a:K):=by have h1:=lI (vi j a (a:K)⁻¹);rw[show -(a:K)^2*(a:K)⁻¹ = -(a:K) by field_simp] at h1;rw[h1];simp only[mv,<-jC,<-mK,lY,yD,jT]
    calc mv j a=mv j a*(m5 j (a:K)⁻¹*m5 j (-(a:K)⁻¹)):=by
          rw[<-n5,lO,h0,jW]
      _ = m5 j (-(a:K)⁻¹)*mc j (a:K)*m5 j (-(a:K)⁻¹):=by rw[<-jC,hc]
 have BN:∀ j:jF n,(∀ a x,sF j a*mc j x*(sF j a)⁻¹=mc j ((a:K)^2*x))/\(∀ a,(mv j 1)⁻¹*sF j a*mv j 1=sF j a⁻¹)/\((∀ a b,sF j a*sF j b=sF j (a*b))\/(∀ a b,sF j a*sF j b=(if mz K o jK a b then ζ else 1)*sF j (a*b))):=fun j=>by
  obtain⟨c,F9,vk,_,M2,vv,vY,tF,yf,B5,F6,nT,uW⟩:=uj ζ pY sK q1 (mc j) (m5 j) (mK j) (n5 j) (mv j) (fun _ => rfl) (wl j) (Aj j) (vi j) (fun a ha z=>w7 (mc j) (m5 j) (mK j) (n5 j) (mv j) (fun _ => rfl) (wl j) (vi j) a ha z) (sF j) (fun _ => rfl) (fun a b=>by
       have hk:sF j a*sF j b*(sF j (a*b))⁻¹∈p.ker:=by rw[bN,jM,jM,kO,DS,DS,DS,<-jM,yn,j1]
       rcases w5 _ hk with h | h
       · exact⟨false,by simpa using nc h⟩
       · exact⟨true,by simpa using lI h⟩)
  refine⟨vk,M2,?_⟩;rcases rQ K kf o jK c vv vY tF yf B5 F6 nT uW with h0 | h1
  · exact cq fun a b=>by simpa[h0 a b] using F9 a b
  · exact cI fun a b=>by simpa[h1 a b] using F9 a b
 have AS:∀{i j:jF n},i≠j -> ∃ wG:Mp,(∀ a,wG*sF i a*wG⁻¹=sF j a):=fun {i j} kc=>by
  let e1:=mf p km kt kp lj (mm (nI kc 1)) (by rw[<-mU,om,kD])
  let e2:=mf p km kt kp lj (mm (nI kc.symm (-1))) (by rw[<-mU,om,kD])
  let wG:=e1*e2*e1
  have M6:p wG=mm (qx kc 1):=by simp[wG,e1,e2,lT,qx]
  have w6:∀ x,wG*mc i x*wG⁻¹=mc j x:=fun x=>lb p km kt kp lj wG _ _ (by rw[M6,vg]);have hcm:∀ y,wG*m5 i y*wG⁻¹=m5 j y:=fun y=>lb p km kt kp lj wG _ _ (by rw[M6,vh]);have Qs:∀ a,wG*mv i a*wG⁻¹=mv j a:=fun a=>by
    calc wG*mv i a*wG⁻¹=(wG*mc i a*wG⁻¹)*(wG*m5 i (-(a:K)⁻¹)*wG⁻¹) *
          (wG*mc i a*wG⁻¹):=by simp only[mv];group
      _ = mv j a:=by rw[w6,hcm]
  exact⟨wG,fun a=>by
    calc wG*sF i a*wG⁻¹=(wG*mv i a*wG⁻¹)*(wG*mv i 1*wG⁻¹)⁻¹:=by
          simp only[sF];group
      _ = sF j a:=by rw[Qs,Qs]⟩
 have DR:∀ j a b,sF j a*sF j b=(if mz K o jK a b then ζ else 1)*sF j (a*b):=by
  have xL:∀ i j:jF n,(∀ a b,sF i a*sF i b=sF i (a*b))->(∀ a b,sF j a*sF j b=sF j (a*b)):=fun i j hi a b=>by
    by_cases kc:i=j
    · exact kc ▸ hi a b
    · obtain⟨wG,Rb⟩:=AS kc
      rw[<-Rb a,<-Rb b,<-Rb (a*b),<-hi a b];group
  intro j;rcases (BN j).2.2 with Nr | OG
  · exfalso;apply wt
    have:GH K:=⟨fun x=>isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun y (hy:y≠x)=>by
      let r:jP:=jU K (ag (y-x) (sub_ne_zero.mpr hy))+1
      refine⟨(fun z=>z-y) ⁻¹' (jA K o r),fun z hz QZ => ?_,(qn K o r).preimage (continuous_id.sub j6),by simp only[f5,lX];exact (jA K o r).zero_mem⟩;rw[g6.mp QZ] at hz;have h0:y-x∈jA K o r:=by simpa only[neg_sub] using (jA K o r).neg_mem hz
      have h1:fV K (ag (y-x) (sub_ne_zero.mpr hy):K)<=fV K ((o ^ r:Kˣ):K):=h0
      have:=(kI K).mp h1;rw[k4 K,jK] at this;omega)⟩
    obtain⟨s,RH,Hv⟩:=sJ lj p t1 km kt kp
      (fun k a b=>xL j k Nr a b)
    exact⟨s,RH,h6 Hv⟩
  · exact OG
 refine⟨ζ,xi,pY,sK,q1,w5,fun j=>⟨mK j,n5 j,fun h1 => ?_,DR j,(BN j).1,(BN j).2.1,wh p kt kp ζ xi w5 j (mc j) (m5 j) (fun x=>lT ..) (fun y=>lT ..) (mv j) (fun _ => rfl) (sF j) (fun _ => rfl)⟩⟩;have Bk:mj (K:=K) j 1=1:=by have h2:p (mc j 1)=p 1:=jI p h1;dsimp only[mc] at h2;rwa[kD,lT] at h2
 have K7:=ki (ki (jI aI Bk) (aF j)) (aM j);simp[mj,mP,jR] at K7
lemma zf {K:Type u}[nQ K]{m:kK} (j:jF m) (x:K) :
   ks K m (mj j x)=mj j.succ x:=by
 apply ac;ext r c;change kY (mj j x).1 r c=(mj j.succ x).1 r c;rcases mL r with rfl | rfl | ⟨r',rfl⟩<;>rcases mL c with rfl | rfl | ⟨c',rfl⟩
 · simp[mj,mP]
 · simp[mj,mP,jR]
 · rw[nt];cases c' <;> simp[jX,mj,mP,jR,(b8 _).symm]
 · simp[mj,mP]
 · simp[mj,mP]
 · rw[nq];cases c' <;> simp[jX,mj,mP,(b8 _).symm]
 · rw[ns];cases r' <;> simp[jX,mj,mP,b8]
 · rw[nr];cases r' <;> simp[jX,mj,mP,jR]
 · rw[ng];cases r' <;> cases c' <;>
    simp[jX,mj,mP,jR,ak,ah,fU]
lemma zg {K:Type u}[nQ K]{m:kK} (j:jF m) (y:K) :
   ks K m (lW j y)=lW j.succ y:=by
 apply ac;ext r c;change kY (lW j y).1 r c=(lW j.succ y).1 r c;rcases mL r with rfl | rfl | ⟨r',rfl⟩<;>rcases mL c with rfl | rfl | ⟨c',rfl⟩
 · simp[lW]
 · simp[lW]
 · rw[nt];cases c' <;> simp[jX,lW,(b8 _).symm]
 · simp[lW,jR]
 · simp[lW]
 · rw[nq];cases c' <;> simp[jX,lW,jR,(b8 _).symm]
 · rw[ns];cases r' <;> simp[jX,lW,jR]
 · rw[nr];cases r' <;> simp[jX,lW,b8]
 · rw[ng];cases r' <;> cases c' <;>
    simp[jX,lW,jR,ak,ah,fU]
end S2
open Q1 Q2 Q3 in
theorem OMA.solution : type_of% @OMA.S_mo_227440.main := by
 intro K _ _ _ _ kf;obtain⟨o,jK⟩:=n4 K;refine⟨fun n hn=>⟨?_,⟨rP K n,s5 K n⟩,fun Mp _ _ p pf => ?_⟩,fun m hm Mp _ _ p pf φ JJ => ?_⟩
 · obtain⟨Mp,hG,hT,p,J9,Rs,t1,km,kt,kp,I4⟩:=q6 K kf hn
   exact⟨Mp,hG,hT,p,Rs,J9,t1,km,kt,kp,fun ⟨s,yu,hsp⟩=>I4 ⟨s,yu,fun g=>jI (· g) hsp⟩⟩
 · have Uq:¬IsLinearGroup Mp:=by
    rintro⟨L,_,d,ρ,wx⟩;obtain⟨ζ,_,pY,sK,MM,_,RX⟩:=qm K kf o jK hn Mp p pf;obtain⟨Bi,hma,Rk,Mv,hhu,hwc,hbr⟩:=RX ⟨0,hn⟩
    exact u5 K kf o jK ζ pY sK MM _ _
     Bi hma Rk _ (fun _ => rfl) _ (fun _ => rfl) Mv hhu hwc hbr L d ρ wx
   refine⟨Uq,fun φ _ ⟨L,hL,d,ρ,wx⟩=>Uq ⟨L,hL,d,ρ.comp bW,wx.comp fun a b h=>by simpa using jI iM h⟩⟩
 · refine u6 K kf m Mp p pf φ JJ fun s _ hps => ?_
   have lj:Odd (jY K):=(mR K kf).2.1;obtain⟨ζ,_,pY,_,_,_,RX⟩:=qm K kf o jK (Nat.le_add_left 1 m) Mp p pf;let kV:jF m:=⟨0,hm⟩
   let Dg:jF (m+1):=kV.succ
   obtain⟨_,_,_,Mv,_,_,_⟩:=RX Dg;have Hv:∀ g,p (s g)=ks K m g:=fun g=>jI (· g) hps;have H9:∀ x:K,ks K m (mj kV x)=mj Dg x:=zf kV;have Ia:∀ y:K,ks K m (lW kV y)=lW Dg y:=zg kV
   have NL:∀ x,s (mj kV x)=mf p pf.2.2.2.1 pf.2.2.2.2.1
     pf.2.2.2.2.2.1 lj (mj Dg x) (lF _):=fun x =>
    lG p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 lj _
     (by rw[Hv,H9]) (by rw[<-mU,show mj kV x^jY K=1 from lF _,kD])
   have NM:∀ y,s (lW kV y)=mf p pf.2.2.2.1 pf.2.2.2.2.1
     pf.2.2.2.2.2.1 lj (lW Dg y) (o1 Dg y):=fun y =>
    lG p pf.2.2.2.1 pf.2.2.2.2.1 pf.2.2.2.2.2.1 lj _
     (by rw[Hv,Ia]) (by rw[<-mU,o1,kD])
   have RG:∀ a:Kˣ,s (mm (kP kV a))=(s (mj kV a)*s (lW kV (-(a:K)⁻¹))*s (mj kV a))*(s (mj kV (1:Kˣ))*s (lW kV (-((1:Kˣ):K)⁻¹))*s (mj kV (1:Kˣ)))⁻¹:=fun a=>by simp only[<-jM,<-kO];congr 1;rw[<-mW,<-oB];rfl
   obtain⟨Z,nh,JL⟩:=n6 K kf;have GQ:mz K o jK Z o=true:=by rw[pA K o jK nh];exact JL.1
   have nu:s (mm (kP kV Z))*s (mm (kP kV o))=s (mm (kP kV (Z*o))):=by rw[<-jM,<-jM,yn]
   have tF:=Mv Z o;simp only[<-NL,<-NM,<-RG,GQ,rn] at tF;exact pY (o7 (tF.symm.trans (nu.trans (jT _).symm)))
