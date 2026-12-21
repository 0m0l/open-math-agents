import FormalConjectures.ErdosProblems.«98»
/-! Erdős 98 -/
noncomputable section
open _root_ renaming Finset->F0,Nat->N0,Complex->C0,Real->R0
open _root_ renaming mul_le_mul_of_nonneg_right->ml,mul_le_mul_of_nonneg_left->mm,mul_assoc->ma,congrArg->cA,le_trans->lT,sub_sub_sub_cancel_right->ss,mul_left_cancel₀->mc,mul_comm->mC,norm_nonneg->nN,smul_eq_mul->sm,map_mul->mM,mul_ne_zero->mn,sub_ne_zero->sn,lt_of_lt_of_le->lO,sub_eq_zero->sE,one_mul->oM,le_of_eq->lE,nsmul_eq_mul->nm,add_le_add->al,pow_le_pow_left₀->pl,pow_mul->pM,pow_pos->pP,add_zero->aZ,mul_right_cancel₀->mr,le_max_left->lM,le_max_right->lr,le_of_not_gt->ln,sub_eq_add_neg->sa,add_sub_cancel_right->aS,le_of_mul_le_mul_right->lL,zero_add->za,norm_sub_rev->nS,norm_mul->nM,div_mul_cancel₀->dm,div_le_div_of_nonneg_right->dL,mul_one->mo,le_rfl->lR,norm_sub_le->nL,le_of_mul_le_mul_left->Lm,div_le_iff₀->di,congrFun->cF,mul_add->mA,mul_le_mul->mL,sub_add_cancel->sA,sub_zero->sZ,map_sub->mS,mul_eq_zero->me,mul_pow->mP,sq_nonneg->sN,mul_div_assoc->md,mul_nonneg->mN,pow_succ->ps,le_div_iff₀->ld,lt_of_not_ge->lN,sub_self->sS,map_add->Ma,norm_sub_le_norm_sub_add_norm_sub->na,exists_between->eB,add_mul->aM,abs_le->aL,norm_le_norm_sub_add->nA,div_le_div_iff₀->dD,div_mul_eq_mul_div->de,Disjoint->Ds,add_right_cancel->ar,mul_mul_mul_comm->Mm,mul_div_cancel₀->mD,div_lt_iff₀->dI,exists_nat_gt->eG,div_eq_mul_inv->dE,lt_of_le_of_lt->Ll,mul_lt_mul_of_pos_right->mO,if_neg->iN,le_antisymm->la,pow_succ'->pS,add_left_cancel->aC,div_eq_iff->De,norm_pos_iff->nI,sub_left_inj->si,pow_add->pa,mul_left_comm->Ml,le_mul_of_one_le_right->LM,starRingEnd_self_apply->sR,le_add_of_nonneg_left->lA,add_comm->Ac,le_total->Lt,mul_right_comm->mR,sub_sub_cancel->sC,one_add_one_eq_two->oa,div_mul_div_comm->dM,pow_one->po,abs_of_nonneg->ao,le_add_of_nonneg_right->La,map_div₀->Md,map_zero->mz,max_le_iff->mx,min_le_right->Mr,add_sub_cancel_left->As,map_ne_zero->mZ,norm_add_le->nR,one_ne_zero->oz,pow_ne_zero->pn,zero_sub->zs,abs_of_pos->aO,not_le->nE,neg_sub->nG,max_eq_left->mE,max_le->mX,min_le_left->mf,norm_div->nd,sub_neg_eq_add->sb,zero_le_one->zl,dif_pos->dP,sub_nonneg->Sn,div_div_div_cancel_right₀->dc,mul_lt_mul_of_pos_left->Mo,add_assoc->aa,dotProduct_add->da,mul_le_of_le_one_left->MO,sq_sum_le_card_mul_sum_sq->Ss,and_congr_right->aR,div_sub_one->dS,add_sub_add_right_eq_sub->aA,dotProduct->dt,if_pos->ip,lt_trichotomy->lC,sub_right_inj->sI,mul_pos->Mp,add_sub_cancel->aD,map_ofNat->MN,map_natCast->Mn,add_nonneg->an,le_refl->Lr,map_neg->mg,map_one->MA,max_eq_right->Me,sub_div->sD,two_mul->tM,mul_ne_zero_iff->Mz,forall_congr'->rL,abs_nonneg->aN,div_eq_div_iff->dq,and_assoc->Aa,mul_div_mul_left->mv,mul_sub->mb,one_pos->oP,sq_eq_sq_iff_eq_or_eq_neg->Se,norm_neg->rm,abs_mul->ab,sub_mul->Sm,mul_div_cancel_right₀->Mc,add_div->Ad,distinctDistances->DD,max_lt->Mx,mul_inv_cancel₀->MI,mul_le_of_le_one_right->mF,sub_eq_iff_eq_add->Si,neg_neg->gn,inv_ne_zero->iz,le_abs_self->lb,neg_lt_zero->lZ,neg_ne_zero->gz,pow_zero->pz,starRingEnd->SR,neg_mul->nU,map_smul->MS,div_lt_div_iff₀->Dl,div_pos->Dp,min_eq_left->mq,zero_lt_one->zo,inv_le_iff_one_le_mul₀->iL,one_div_le_one_div_of_le->od,and_comm->AC,lt_trans->Ln,mul_lt_mul_iff_right₀->mh,mul_pos_iff_of_pos_left->Mf,mul_right_cancel->MR,norm_zero->rM,sub_sub_sub_cancel_left->sB,div_le_one->dO,div_one->Do,le_of_not_ge->lG,max_le_max->MX,one_div->Od,dotProduct_smul->DP,exists_lt_of_lt_csSup->eo,add_dotProduct->aP,and_iff_right_of_imp->aI,lt_min->lI,max_self->xl,not_lt->tT,eq_comm->Ec,smul_smul->SS,pow_le_pow_right₀->pL,lt_div_iff₀->lD,add_halves->ah,div_nonneg->dN,neg_le_neg->gL,sub_add_sub_cancel->SA,LinearIndependent->LI,abs_sub_comm->aB,dist_eq_norm->Dn,div_self->dV,inv_mul_cancel₀->iC,le_or_gt->Lg,min_eq_right->mQ,neg_pos->gs,neg_zero->gZ,one_smul->oS,norm_ne_zero_iff->rf,one_le_mul_of_one_le_of_one_le->oL,neg_eq_zero->eZ,neg_one_mul->gm,zero_ne_one->zn,dotProduct_comm->dC,one_pow->oN,sub_pos->Sp,tendsto_natCast_atTop_atTop->Tn,abs_zero->Az,le_csSup->Lc,lt_or_gt_of_ne->LG,norm_inv->rv,of_not_not->oF,zero_pow->zP,inv_injective->Ii,one_le_pow₀->Ol,pow_unbounded_of_one_lt->pU,zero_smul->zS,intermediate_value_Ioo->iV,inv_pos->Ip,le_mul_of_one_le_left->Lf,add_smul->AS,congrArg₂->cG,div_le_self->DL,half_pos->Hp,max_comm->xc,sq_eq_sq₀->sQ,sub_le_self->Sl,abs_div->AD,le_max_of_le_left->lX,not_false_eq_true->oT,sub_neg->SB,inv_smul_smul₀->IV,and_congr_left'->AL,le_iff_lt_or_eq->Li
open Classical renaming byContradiction->CB,choose_spec->CL,choose->ch
open Complex renaming normSq_eq_norm_sq->Cn,norm_real->Cr,abs_re_le_norm->Ca,normSq->CS,mul_conj->Cm,abs_im_le_norm->Ci,sub_im->Cs,exp_log->Ce,norm_ofNat->Co,sub_re->CR,ofReal_injective->CO,exp_sub->CE,norm_le_abs_re_add_abs_im->Cl,norm_conj->Cc,conj_eq_iff_real->CP,ofReal_ne_zero->Cz,mul_re->Cx,normSq_apply->cN,norm_log_one_add_half_le_self->Ch,conj_ofReal->cR,ofReal_one->Cf,ofReal_pow->Cw,exp->cx,ext->Ct,conj_re->Cj,orthonormalBasisOneI->cB,norm_exp_sub_one_le->cX,mul_im->Cu,I_sq->CQ,ofReal_inj->CJ,I_ne_zero->cZ,conj_im->cj,exp_add->CD,conj_I->cJ,log->mG
open EuclideanGeometry renaming InGeneralPosition->EG
open Filter renaming eventually_ge_atTop->Fg,eventually_gt_atTop->FE,atTop->FT,Tendsto->fL,inter_mem->iM,tendsto_id->ti,tendsto_atTop_mono->ta,eventually_all_finset->lv,univ_mem->um
open Filter.Eventually renaming of_forall->Eo
open Fin renaming sum_univ_succ->Fv,ext->iX
open Finset renaming mem_filter->Fm,mem_product->Fp,card_le_card->Fc,filter_subset->Ff,card_le_card_of_injOn->Fl,mem_image->Fi,card_product->FC,sum_le_sum->Fs,mem_union_left->Fu,mem_image_of_mem->FM,sum_card_fiberwise_eq_card_filter->Fe,mem_union_right->Fr,mem_offDiag->Fo,sum_const->FN,card_union_le->FU,mul_sum->fm,card_image_of_injective->FI,product_subset_product->fp,sum_add_distrib->Fd,card_filter_le->FF,sum_congr->fc,disjoint_left->FD,filter_subset_filter->ff,mem_biUnion->Fb,card_filter_add_card_filter_not->FA,card_pos->fC,sdiff_subset->fS,card_sdiff_add_card_eq_card->fa,mem_inter->fi,inter_subset_left->FL,filter_true_of_mem->FO,mem_sigma->fM,card_insert_of_notMem->fo,mem_union->fU,mem_range->FR,mem_insert->fN,card_filter->fF,card_image_le->fl,exists_max_image->fe,mem_erase->fE,image_subset_iff->ft,mem_insert_of_mem->fO,eq_empty_of_forall_notMem->Fq,sum_comm->fT,inter_subset_right->fR,mem_insert_self->mI,card_eq_sum_card_image->FQ,mem_singleton->fG,card_le_card_sdiff_add_card->fA,card_union_of_disjoint->fD,card_sdiff_of_subset->cS,sum_product->fP,card_image_of_injOn->cI,card_sigma->nT,insert_subset->FB,sum_le_sum_of_subset_of_nonneg->sL,card_range->cr,card_biUnion_le->fB,sum_filter->sf,sum_filter_add_sum_filter_not->sF,card_empty->cE,subset_union_right->sU,sum_le_sum_of_subset->sO,mem_powersetCard->Fw,erase_subset->es,univ->nV,sum_mul->sM,card_insert_le->cL,exists_min_image->ei,insert_erase->ie,mem_powerset->FW,union_subset->uS,mem_inv->iS,induction_on->iO,strongInductionOn->iE,mem_of_mem_erase->oe,offDiag_card->oD,card_sdiff_add_card_inter->ca,sum_fiberwise_of_maps_to->sT,image_subset_image->iI,card_le_one->nD,exists_mem_notMem_of_card_lt_card->eM,one_lt_card->oc,card->ir,two_lt_card_iff->fw,empty_subset->eS,filter_congr->iF,sum_div->iU,sum_eq_zero->Fz,sum_sdiff->tF,card_le_mul_card_image->cM,sum_nonneg->sg,mem_sdiff->tD,filter_mem_eq_inter->fQ,card_erase_le->ic,inter_eq_left->eL,sum_insert->FH,union_subset_union->uu,card_eq_zero->FZ,notMem_empty->tp,subset_union_left->nB,image->ia,sum_sub_distrib->tb,mem_Icc->FK,card_eq_sum_card_fiberwise->iA,card_singleton->iR,union_comm->uC,not_nonempty_iff_eq_empty->Fh,prod_le_prod'->Fj,subset_insert->ib,sum_range_sub->sG,card_le_univ->lu,exists_subset_card_eq->eE,singleton_subset_iff->fH,two_lt_card->fW,card_powersetCard->pC
open Finsupp renaming equivFunOnFinite->eF
open Fintype renaming card->Ft,card_fin->Fy,card_prod->cP,card_coe->cC,not_linearIndependent_iff->ny,card_fun->nY
open Function renaming comp_apply->Fa,Injective->fI,Involutive->nv,ne_iff->uc,comp_assoc->uN,comp_def->cD
open Int renaming lt_floor_add_one->Il,floor_le->If,le_floor->IL,card_Icc->IC,floor_lt->IF
open LinearMap renaming mem_ker->Lk
open Matrix renaming smul_apply->Ms,mul_apply->MM,mul_smul->MT,smul_mul->tx,mul_assoc->MC
open Multiset renaming toFinset_card_le->Mt,mem_toFinset->MF
open MvPolynomial renaming induction_on->MP,funext->Mv,aeval->MV
open Nat renaming mul_le_mul_left->Nm,mul_le_mul_right->Nl,pow_le_pow_left->Np,le_of_mul_le_mul_left->No,pow_le_pow_right->NL,mul_le_mul->NM,le_of_mul_le_mul_right->NO,add_le_add->Na,le_mul_of_pos_left->Nt,pos_of_mul_pos_left->Ns,le_self_pow->NS,le_mul_of_pos_right->Nr,succ_pos->Nc,add_le_add_left->NA,le_add_right->NR,lt_two_pow_self->Nf,add_le_add_right->Nd,mul_lt_mul_of_pos_right->nO,le_succ->NC,cast_mul->nc,zero_le->Nz,pow_log_le_self->Nw,zero_lt_of_lt->NZ,le_add_left->ND,cast_le->nC,mul_pos->nP,cast_nonneg->Nn,cast_ofNat->NN,le_of_lt_succ->nf,lt_succ_of_le->Nu,pos_of_ne_zero->nZ,sqrt->Nq,lt_pow_succ_log_self->NW,pos_of_mul_pos_right->Ng,cast_succ->NU,pow_lt_pow_right->Nh,cast_one->cO,eq_zero_or_pos->NQ,mul_div_le->Nv,mul_lt_mul_of_pos_left->nF,cast_sum->tc,cast_injective->Ni,log_mono_right->NH,log_pow->nw,sqrt_le'->nQ,succ_le_of_lt->ts,div_lt_iff_lt_mul->NI,le_div_iff_mul_le->NV,lt_succ_self->lS,succ_le_succ->tS,lt_floor_add_one->lF,pow_lt_pow_left->nW,cast_add->tC,lt_of_mul_lt_mul_left->tL,find_spec->tf,succ_ne_zero->tn,find->tN,log->tg,log_zero_right->nh,floor_le->tR,sqrt_pos->sP,sub_le->NB,find_min'->af,reduceSub->rS,cast_pos->tP,find_min->aT,div_le_of_le_mul->aV,log_lt_of_lt_pow->lP,lt_mul_div_succ->au,add_sub_cancel->tB,le_of_succ_le->aE,le_succ_of_le->aF,lt_succ_sqrt'->tq,choose_pos->nH,factorial->ct,le_floor->NK,div_pos->vs,odd_iff->oI
open Polynomial renaming eq_C_of_derivative_eq_zero->PC,derivative->Pd,eval_C->PE,eq_zero_of_natDegree_lt_card_of_eval_eq_zero->Pz,natDegree_add_le_of_degree_le->Pn,eval_mul->Pm,natDegree_mul_le->PN,derivative_mul->PM,card_roots'->Pc,mem_roots->PR,eval_X->PX
open Prod renaming fst->Pf,ext->Pe,snd->Ps,swap->Pr,ext_iff->pe
open Real renaming norm_of_nonneg->Rn,norm_eq_abs->Re,log->Rl,exp->RE,log_div->Rd,log_le_sub_one_of_pos->RL,log_mul->Rm,log_le_log->Rg,exp_le_exp->Rx,exp_log->Rp,exp_nat_mul->RN,exp_pos->RP,log_pow->rp,log_nonneg->RG,exp_add->Ra,log_one->Ro,log_nonpos->rN,one_le_exp_iff->RO,sq_sqrt->Rq,tendsto_log_atTop->RT
open RingEquiv renaming refl->Rr
open Set renaming InjOn->SI,mem_image_of_mem->So,univ->Su,Ioo->SO
open scoped Finset
private alias LE.le.t:=LE.le.trans
private alias Eq.s:=Eq.symm
private alias Eq.t:=Eq.trans
private alias Filter.Eventually.m:=Filter.Eventually.mono
private alias Filter.Tendsto.e:=Filter.Tendsto.eventually
private alias LT.lt.te:=LT.lt.trans_le
private alias LT.lt.ng:=LT.lt.not_ge
private alias LE.le.tl:=LE.le.trans_lt
private alias Finset.eN:=Finset.eq_empty_or_nonempty
private alias Or.rl:=Or.resolve_left
private alias LT.lt.t:=LT.lt.trans
private alias Filter.Tendsto.cp:=Filter.Tendsto.comp
private alias Ne.s:=Ne.symm
private alias Or.rr:=Or.resolve_right
private alias RingEquiv.j:=RingEquiv.injective
private alias Iff.t:=Iff.trans
private alias Finset.mi:=Finset.exists_max_image
open _root_ renaming abs_of_nonpos->bf,abs_sub->AU,abs_add_le->ba
private alias LE.le.tq:=LE.le.trans_eq
open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
namespace NY
section
open EuclideanGeometry
namespace Lnd
lemma G6 n:∃P:F0 ℝ²,#P=n/\EG (P:Set ℝ²):=by
 let g(k:ℕ):ℝ²:=!₂[k,k^2];refine⟨(range n).image g,by rw[FI _ λa b h=>by simpa[g] using congrArg (· 0) h];simp,?_,?_⟩
 ·intro x X y Y z Z xy yz xz H;let⟨a,_,e⟩:=Fi.1 X;let⟨b,_,f⟩:=Fi.1 Y;let⟨c,_,h⟩:=Fi.1 Z;subst e f h;let⟨v,h⟩:=(collinear_iff_of_mem (p₀:=g a) (by simp)).1 H;let⟨r,e⟩:=h _ (by simp:g b∈_);let⟨s,f⟩:=h _ (by simp:g c∈_);simp[g,PiLp.ext_iff,Fin.forall_fin_two] at e f;have:((b:ℝ)-a)*(c-a)*(c-b)=0:=by linear_combination ((c:ℝ)^2-a^2)*e.1+r*v 0*f.2-((b:ℝ)^2-a^2)*f.1-s*v 0*e.2
  simp[sub_eq_zero] at this;grind
 ·intro T s d ⟨o,R,E⟩;let⟨x,y,z,w,h1,h2,h3,h4,h5,h6,e⟩:=Set.ncard_eq_four.1 d;subst e;have K:∀{k},g k∈_->((k:ℝ)-o 0)^2+((k:ℝ)^2-o 1)^2=R^2:=λh=>by rw[<-E _ h,PiLp.dist_sq_eq_of_L2];simp[g,Real.dist_eq,sq_abs]
  let⟨a,_,e⟩:=Fi.1 (s (by simp:x∈_));let⟨b,_,f⟩:=Fi.1 (s (by simp:y∈_));let⟨c,_,u⟩:=Fi.1 (s (by simp:z∈_));let⟨q,_,l⟩:=Fi.1 (s (by simp:w∈_));subst e f u l;have:((a:ℝ)+b+c+q)*(((a:ℝ)-b)*(a-c)*(a-q)*(b-c)*(b-q)*(c-q))=0:=by linear_combination ((b:ℝ)-c)*(b-q)*(c-q)*K (by simp:g a∈_)-((a:ℝ)-c)*(a-q)*(c-q)*K (by simp:g b∈_)+((a:ℝ)-b)*(a-q)*(b-q)*K (by simp:g c∈_)-((a:ℝ)-b)*(a-c)*(b-c)*K (by simp:g q∈_)
  have D:∀{a b},g a≠g b->a≠b:=λh e=>h (e▸rfl);exact mul_ne_zero (by have:=D h1;norm_cast;omega) (by simp[sub_eq_zero,D h1,D h2,D h3,D h4,D h5,D h6]) this
end Lnd
end
section
open Real
namespace Wv
variable{ι W α β γ τ:Type}
section
structure SC(ι:Type) where
 U:Ultrafilter ι
 b4:ι->F0 ι
 M1:∀i j,j∈b4 i↔b4 i=b4 j
 n:ι->N0
 L:ι->R0
 cn:∀{i j},b4 i=b4 j->n i=n j
 cl:∀{i j},b4 i=b4 j->L i=L j
 np:∀ᶠ i in (U:Filter ι),0<n i
 lp:fL L (U:Filter ι) FT
abbrev SC.F(w:SC ι):=(w.U:Filter ι)
abbrev jn(x:ι->α)(y:ι->β) i:=(x i,y i)
variable{w:SC ι}{x:ι->α}{y:ι->β}{i j:ι}{s t:Set ι}{d a e b c:R0}
lemma a9{p:ι->Prop}(P:¬∀ᶠ i in w.F,p i):∀ᶠ i in w.F,¬p i:=Ultrafilter.eventually_not.2 P
lemma oZz(h:(w.b4 i).filter (x i=x ·)=(w.b4 j).filter (x j=x ·)):w.b4 i=w.b4 j/\x i=x j:=let⟨a,b⟩:=Fm.1 (h▸Fm.2 ⟨(w.M1 j j).2 rfl,rfl⟩:j∈(w.b4 i).filter (x i=x ·));⟨(w.M1 ..).1 a,b⟩
def SC.o0(w:SC ι)(x:ι->α):SC ι where
 U:=w.U;b4 i:=(w.b4 i).filter λj=>x i=x j;M1 i j:=by rw[Fm,w.M1];exact⟨λ⟨e,f⟩=>by rw[e,f],oZz⟩
 n:=w.n;L:=w.L;cn h:=w.cn (oZz h).1;cl h:=w.cl (oZz h).1;np:=w.np;lp:=w.lp
@[simp] lemma Oe:(w.o0 x).b4 i=(w.o0 x).b4 j↔w.b4 i=w.b4 j/\x i=x j:=by rw[<-(w.o0 x).M1];simp[SC.o0,w.M1]
lemma oj:w.o0 (jn x y)=(w.o0 x).o0 y:=by unfold SC.o0;congr;simp[jn,filter_filter]
def SC.ABx(w:SC ι)(p:ι->ι->Prop):Prop:=∃s∈w.F,∀i∈s,∀j∈s,w.b4 i=w.b4 j->p i j
def SC.Dy(w:SC ι)(x:ι->α):=w.ABx (λi j=>x i=x j)
lemma va(w:SC ι)(x:ι->α):(w.o0 x).Dy x:=⟨Su,um,λ_ _ _ _ h=>(Oe.1 h).2⟩
lemma DO(w:SC ι)(x:ι->α)(h:∀{i j},w.b4 i=w.b4 j->x i=x j):w.Dy x:=⟨Su,um,λ_ _ _ _=>h⟩
lemma SC.Dy.o0(h:w.Dy x)(y:ι->β):(w.o0 y).Dy x:=let⟨s,S,h⟩:=h;⟨s,S,λi a j b e=>h i a j b (Oe.1 e).1⟩
lemma SC.Dy.p0(h:w.Dy x)(g:w.Dy y):w.Dy (jn x y):=let⟨s,S,h⟩:=h;let⟨t,T,g⟩:=g;⟨s∩t,iM S T,λi a j b e=>Pe (h i a.1 j b.1 e) (g i a.2 j b.2 e)⟩
def SC.Pck(w:SC ι)(s:Set ι) i:=(w.b4 i).filter (·∈s)
def SC.b6(w:SC ι)(s:_)(x:ι->α) i:=(w.Pck s i).image x
@[simp] lemma Bk:j∈w.Pck s i↔w.b4 i=w.b4 j/\j∈s:=by simp[SC.Pck,w.M1]
lemma MB{u}:u∈w.b6 s x i↔∃j,(w.b4 i=w.b4 j/\j∈s)/\x j=u:=by simp[SC.b6]
lemma bV(e:t⊆s)(x:ι->α) i:w.b6 t x i⊆w.b6 s x i:=iI λ_ h=>Bk.2 ⟨(Bk.1 h).1,e (Bk.1 h).2⟩
def SC.aJ(w:SC ι) d a i:=exp (d*log (w.n i)+a*w.L i)
lemma ay(w:SC ι) d a i:0<w.aJ d a i:=RP _
lemma bx(h:w.b4 i=w.b4 j):w.aJ d a i=w.aJ d a j:=by rw[SC.aJ,SC.aJ,w.cn h,w.cl h]
lemma Ym:w.aJ (d+e) (a+b) i=w.aJ d a i*w.aJ e b i:=by simp[SC.aJ,<-Ra];ring_nf
@[simp] lemma ze(w:SC ι) i:w.aJ 0 0 i=1:=by simp[SC.aJ]
lemma SC.pos(w:SC ι):∀ᶠ i in w.F,0<w.L i:=w.lp.e (FE 0)
lemma SC.lt(w:SC ι){a b:R0}(h:a<b)(d:R0):∀ᶠ i in w.F,w.aJ d a i<w.aJ d b i:=w.pos.m λi H=>exp_lt_exp.2 (add_lt_add_right (mO h H) _)
lemma SC.S5(w:SC ι) d(h:a<b) c:∀ᶠ i in w.F,c*w.aJ d a i<w.aJ d b i:=by filter_upwards[w.lp.e (FE (c/(b-a)))] with i H;apply(mO (by linarith[Real.add_one_le_exp c]:c<exp c) (ay ..)).t;unfold SC.aJ;rw[<-Ra,exp_lt_exp];grind[(dI (by linarith:0<b-a)).1 H]
end
section
variable{w:SC ι}{v:SC W}{x:ι->α}{y:ι->β}{z:ι->γ}{i j k:ι}{s t:Set ι}{d a e b r c:R0}
def SC.Lo(w:SC ι)(x:ι->α)(d a:R0):=∀r<a,∀s∈w.F,∀ᶠ i in w.F,w.aJ d r i<=#(w.b6 s x i)
def SC.Hi(w:SC ι)(x:ι->α)(d a:R0):=∀r>a,∃s∈w.F,∀ᶠ i in w.F,(#(w.b6 s x i):R0)<=w.aJ d r i
structure SC.SZ(w:SC ι)(x:ι->α)(d a:R0):Prop where
 lo:w.Lo x d a
 hi:w.Hi x d a
lemma SC.Lo.le(h:w.Lo x d a)(g:w.Hi x d b):a<=b:=by by_contra! e;let⟨p,P,H⟩:=eB e;let⟨q,m,f⟩:=eB H;let⟨s,S,l⟩:=g p P;grind[((w.lt m d).and (l.and (h q f s S))).exists]
lemma SC.Hi.mo(h:w.Hi x d a)(e:a<=b):w.Hi x d b:=λ_ H=>h _ (e.tl H)
lemma yh(w:SC ι)(x:ι->α) d a:w.Lo x d a\/w.Hi x d a:=by refine or_iff_not_imp_left.2 λH b B=>?_;simp only[SC.Lo,not_forall] at H;let⟨r,f,s,S,h⟩:=H;exact⟨s,S,((a9 h).and (w.lt (f.t B) d)).m λi p=>(nE.1 p.1).le.t p.2.le⟩
lemma zW(h:w.Lo x d a)(g:w.Hi x d b):∃t,w.SZ x d t:=by let B:BddAbove {t|w.Lo x d t}:=⟨b,λ_ e=>e.le g⟩;exact⟨_,λr f=>let⟨u,T,H⟩:=eo ⟨a,h⟩ f;T r H,λr f=>let⟨u,T,H⟩:=eB f;(yh w x d u).rl (λh=>T.ng (Lc B h)) r H⟩
lemma zO(w:SC ι)(x:ι->α):w.Lo x 0 0:=by intro r h s S;filter_upwards[w.lt h 0,S] with i H u;exact H.le.t (by rw[ze];exact_mod_cast fC.2 ⟨_,MB.2 ⟨i,⟨rfl,u⟩,rfl⟩⟩)
abbrev SC.Hi.s3(h:w.Hi x 0 b):=zW (zO w x) h
lemma SC.Hi.nn(h:w.Hi x 0 b):0<=b:=(zO w x).le h
lemma SC.Dy.s3(h:w.Dy x):w.SZ x 0 0:=by let⟨s,t,h⟩:=h;refine⟨zO _ _,λr f=>⟨s,t,?_⟩⟩;filter_upwards[t,w.lt f 0] with i S H;rw[ze] at H;refine lT ?_ H.le;exact_mod_cast(Fc (t:={x i}) λa A=>let⟨j,⟨H,J⟩,e⟩:=MB.1 A;fG.2 (e.s.t (h j J i S H.s))).t (iR _).le
lemma ob:(w.o0 y).b6 s x i⊆w.b6 s x i:=iI λ_ h=>Bk.2 ⟨(Oe.1 (Bk.1 h).1).1,(Bk.1 h).2⟩
lemma SC.Lo.F5(h:(w.o0 y).Lo x d a):w.Lo x d a:=λr f s T=>(h r f s T).m λ_ t=>t.t (nC.2 (Fc ob))
lemma SC.Hi.o0(h:w.Hi x d a)(y:ι->β):(w.o0 y).Hi x d a:=λr f=>let⟨s,T,h⟩:=h r f;⟨s,T,h.m λ_ t=>lT (nC.2 (Fc ob)) t⟩
lemma bns(w:SC ι)(x:ι->α)(y:ι->β) s i:#(w.b6 s (jn x y) i)=∑u∈w.b6 s x i,#((w.b6 s (jn x y) i).filter (λp=>p.1=u)):=card_eq_sum_card_fiberwise λp h=>let⟨j,J,e⟩:=MB.1 h;MB.2 ⟨j,J,e▸rfl⟩
lemma bf(h:w.b4 i=w.b4 j):#((w.b6 s (jn x y) i).filter (λp=>p.1=x j))=#((w.o0 x).b6 s y j):=(cA card (by ext⟨u,v⟩;simp[MB,h];grind)).t (card_image_of_injective _ (Prod.mk_right_injective (x j)))
lemma SC.Hi.C2(h:w.Hi x d a)(g:(w.o0 x).Hi y e b):w.Hi (jn x y) (d+e) (a+b):=by
 intro r m;let p:=(r-(a+b))/2;let hp:0<p:=by grind
 let⟨s,S,h⟩:=h (a+p) (by linarith);let⟨t,T,g⟩:=g (b+p) (by linarith);let A:=s∩t∩{j|(#((w.o0 x).b6 t y j):R0)<=w.aJ e (b+p) j};refine⟨A,iM (iM S T) g,?_⟩;filter_upwards[h] with i K;rw[show r=a+p+(b+p) by grind,Ym,bns,Nat.cast_sum];refine(sum_le_card_nsmul _ _ (w.aJ e (b+p) i) λu k=>?_).t ?_
 ·obtain⟨j,⟨H,J⟩,rfl⟩:=MB.1 k;rw[bf H,bx H];exact lT (nC.2 (Fc (bV (s:=t) (λ_ l=>l.1.2) _ _))) J.2
 ·rw[nm];exact ml (lT (nC.2 (Fc (bV (λ_ J=>J.1.1) _ _))) K) (ay ..).le
lemma SC.Lo.C2(h:w.Lo x d a)(g:(w.o0 x).Lo y e b):w.Lo (Wv.jn x y) (d+e) (a+b):=by
 intro r l s T;let p:=(a+b-r)/2;let hp:0<p:=by grind
 let A:=s∩{j|w.aJ e (b-p) j<=(#((w.o0 x).b6 s y j):R0)};filter_upwards[h (a-p) (by linarith) A (iM T (g (b-p) (by linarith) s T))] with i S;rw[show r=a-p+(b-p) by grind,Ym,bns,Nat.cast_sum];refine lT ?_ ((card_nsmul_le_sum _ _ (w.aJ e (b-p) i) λu K=>?_).t (sL (bV (w:=w) (t:=A) (s:=s) (λ_ J=>J.1) x i) (λ_ _ _=>by simp)))
 ·simpa using ml S (ay ..).le
 ·obtain⟨j,⟨H,J⟩,rfl⟩:=MB.1 K;rw[bf H,bx H];exact J.2
lemma SC.Hi.mp(h:w.Hi x d a)(φ:α->β):w.Hi (φ∘x) d a:=λr m=>let⟨s,S,h⟩:=h r m;⟨s,S,h.m λ_ e=>lT (nC.2 (by rw[SC.b6,SC.b6,<-image_image];exact fl)) e⟩
lemma SC.Hi.g1(h:w.Hi x d a)(g:(w.o0 x).Dy y):w.Hi y d a:=by have:=(h.C2 g.s3.hi).mp Ps;rwa[aZ,aZ] at this
lemma pH(h:∀b,w.Lo x d b->b<=a):w.Hi x d a:=λr f=>let⟨b,B,H⟩:=eB f;(yh w x d b).rl (λg=>B.ng (h b g)) r H
lemma pV(h:∀b,w.Hi x d b->a<=b):w.Lo x d a:=λr f=>let⟨b,B,H⟩:=eB f;(yh w x d b).rr (λg=>H.ng (h b g)) r B
abbrev SC.Lo.g1(h:w.Lo y d a)(g:(w.o0 x).Dy y):=pV λ_ H=>h.le (H.g1 g)
abbrev SC.Hi.p0(h:w.Hi x d a)(g:w.Hi y e b):=h.C2 (g.o0 x)
lemma SC.Lo.RZ(h:w.Lo (jn x y) d a)(g:w.Hi x e b):(w.o0 x).Lo y (d-e) (a-b):=pV λt T=>by have p:=g.C2 T;rw[aD] at p;linarith only[h.le p]
lemma SC.Hi.RZ(h:w.Hi (jn x y) d a)(g:w.Lo x e b):(w.o0 x).Hi y (d-e) (a-b):=by exact pH λt T=>by have p:=g.C2 T;rw[aD] at p;linarith[p.le h]
lemma SC.Hi.f0(h:w.Hi (jn x y) d a):w.Hi x d a:=h.mp Pf
lemma SC.Hi.L8(h:w.Hi (jn x y) d a):w.Hi y d a:=h.mp Ps
lemma SC.Lo.sw(h:w.Lo (jn x y) d a):w.Lo (jn y x) d a:=h.g1 (DO _ _ λe=>cA Pr (Oe.1 e).2)
lemma SC.Hi.sw(h:w.Hi (jn x y) d a):w.Hi (jn y x) d a:=h.mp Pr
section
structure SC.L0(v:SC W)(w:SC ι)(p:W->ι):Prop where
 l5:fL p v.F w.F
 F4:∀i j,v.b4 i=v.b4 j↔w.b4 (p i)=w.b4 (p j)
 n:∀i,v.n i=w.n (p i)
 L:∀i,v.L i=w.L (p i)
variable{p:W->ι}{u:SC τ}{q:τ->W}
lemma SC.L0.aJ(h:v.L0 w p) d a i:v.aJ d a i=w.aJ d a (p i):=by rw[SC.aJ,SC.aJ,h.n,h.L]
lemma SC.L0.comp(h:v.L0 w p)(g:u.L0 v q):u.L0 w (p∘q):=⟨h.l5.cp g.l5,λi j=>(g.F4 i j).t (h.F4 _ _),λi=>(g.n i).t (h.n _),λi=>(g.L i).t (h.L _)⟩
lemma SC.L0.rq{q:W->ι}(h:v.L0 w p)(g:fL q v.F w.F)(e:∀i,w.b4 (p i)=w.b4 (q i)):v.L0 w q:=⟨g,λi j=>by rw[h.F4,e,e],λi=>(h.n i).t (w.cn (e i)),λi=>(h.L i).t (w.cl (e i))⟩
lemma SC.L0.o0(h:v.L0 w p)(x:ι->α):(v.o0 (x∘p)).L0 (w.o0 x) p:=⟨h.l5,λi j=>by rw[Oe,Oe,h.F4];rfl,h.n,h.L⟩
abbrev SC.L0.e8(h:v.L0 w p){s:ι->Prop}:=show _↔∀ᶠ j in w.F,s j by refine⟨λg=>?_,h.l5.e⟩;by_contra e;let⟨i,T,t⟩:=(g.and (h.l5.e (a9 e))).exists;exact t T
lemma SC.L0.b6(h:v.L0 w p) S(x:ι->α) i:v.b6 S (x∘p) i=w.b6 (p '' S) x (p i):=by ext;simp[MB,h.F4]
lemma SC.Dy.l0(X:w.Dy x)(h:v.L0 w p):v.Dy (x∘p):=let⟨s,S,g⟩:=X;⟨p ⁻¹' s,h.l5 S,λi hi j J H=>g _ hi _ J ((h.F4 i j).1 H)⟩
lemma SC.Lo.l0(X:w.Lo x d a)(h:v.L0 w p):v.Lo (x∘p) d a:=by intro r H s S;filter_upwards[h.l5.e (X _ H _ (h.e8.1 (mem_of_superset S λ_i hi=>So _ hi):p '' s∈w.F))] with i hi;rwa[h.b6,h.aJ]
lemma SC.Hi.l0(X:w.Hi x d a)(h:v.L0 w p):v.Hi (x∘p) d a:=λr H=>let⟨s,S,g⟩:=X r H;⟨p ⁻¹' s,h.l5 S,(h.l5.e g).m λi P=>by rw[h.b6,h.aJ];exact lT (nC.2 (Fc (bV (Set.image_preimage_subset ..) ..))) P⟩
lemma SC.SZ.l0(X:w.SZ x d a)(h:v.L0 w p):v.SZ (x∘p) d a:=⟨X.lo.l0 h,X.hi.l0 h⟩
abbrev SC.Hi.d6(h:v.Hi (x∘p) d a)(g:v.L0 w p):=pH λ_ lo=>(lo.l0 g).le h
lemma SC.Lo.uT(h:(w.o0 x).Lo y d a)(g:(w.o0 x).Dy z):(w.o0 z).Lo y d a:=by let⟨t,T,g⟩:=g;intro r f s S;filter_upwards[T,h r f (s∩t) (iM S T)] with i K e;exact e.t (nC.2 (Fc λu k=>let⟨j,⟨H,J⟩,E⟩:=MB.1 k;MB.2 ⟨j,⟨Oe.2 ⟨(Oe.1 H).1,g i K j J.2 H⟩,J.1⟩,E⟩))
abbrev SC.Hi.uT(h:(w.o0 z).Hi y d a)(g:(w.o0 x).Dy z):=pH λ_ lo=>(lo.uT g).le h
lemma SC.Lo.lV{x:W->α}(h:(v.o0 p).Lo x d a)(_g:v.L0 w p)(z:ι->γ):(v.o0 (z∘p)).Lo x d a:=h.uT (DO _ _ λH=>cA z (Oe.1 H).2)
end
section
abbrev ow(A:ι->F0 β):=Σ i:ι,↥(A i)
def up{A:ι->F0 β}(j:ow A):ι:=j.1
def GA{A:ι->F0 β}(j:ow A):β:=j.2.1
variable{A:ι->F0 β}{f:β->γ}{G:Filter β}{S T:Set (ow A)}
def sZc A(f:β->γ)(S:Set (ow A))(i:ι):=((A i).attach.filter λa=>Sigma.mk i a∈S).image λa=>f a.1
def LH(w:SC ι) A(f:β->γ)(d a:R0) S:=¬∀r<a,∀ᶠ i in w.F,w.aJ d r i<=#(sZc A f S i)
lemma LH.sub(h:LH w A f d a S)(e:T⊆S):LH w A f d a T:=λH=>h λr R=>(H r R).m λ_ g=>g.t (nC.2 (Fc (iI (monotone_filter_right _ λ_ _ h=>e h))))
lemma wg(h:∀ᶠ i in w.F,∀a,Sigma.mk i a∉S):LH w A f d a S:=λH=>by let⟨i,e,l⟩:=((H (a-1) (by linarith)).and h).exists;simp[sZc,l] at e;exact(ay ..).ng e
def b1(w:SC ι)(A:ι->F0 β)(i:ow A):=(w.b4 (up i)).sigma λk=>(A k).attach
lemma Ik{i j}:j∈b1 w A i↔w.b4 (up i)=w.b4 (up j):=by simp[b1,w.M1,up]
lemma bE{i j}:b1 w A i=b1 w A j↔w.b4 (up i)=w.b4 (up j):=⟨λh=>Ik.1 (h.s ▸ (Ik.2 rfl:j∈b1 w A j)),λh=>by simp[b1,h]⟩
def SC.Ub(w:SC ι)(U:Ultrafilter (ow A))(C:fL up (U:Filter (ow A)) w.F):SC (ow A):=⟨U,b1 w A,λ_ _=>Ik.t bE.symm,w.n∘up,w.L∘up,λg=>w.cn (bE.1 g),λg=>w.cl (bE.1 g),C.e w.np,w.lp.cp C⟩
lemma Ub.l{U:Ultrafilter (ow A)}(C:fL up (U:Filter (ow A)) w.F):(w.Ub U C).L0 w up:=⟨C,λ_ _=>bE,λ_=>rfl,λ_=>rfl⟩
lemma E9(h:∀r<a,∀s∈G,∀ᶠ i in w.F,w.aJ d r i<=#(((A i).filter (·∈s)).image f)):∃(W:Type)(v:SC W)(p:W->ι)(q:W->β),v.L0 w p/\fL q v.F G/\(∀j,q j∈A (p j))/\(v.o0 p).Lo (f∘q) d a:=by
 let F:Filter (ow A):=comk (LH w A f d a) (wg (Eo λ_ _ h=>h)) (λ_ h _ e=>h.sub e) (λS g T h H=>by
  let⟨r,n,g⟩:=not_forall₂.1 g;let⟨t,o,h⟩:=not_forall₂.1 h;let⟨u,s,m⟩:=eB (Mx n o);let⟨i,K,J,H,l,c⟩:=((a9 g).and ((a9 h).and ((H u m).and ((w.S5 d (Ll (lM ..) s) 2).and (w.S5 d (Ll (lr ..) s) 2))))).exists;have k:#(sZc A f (S∪T) i)<=#(sZc A f S i)+#(sZc A f T i):=by simp[sZc,filter_or,image_union];exact FU _ _
  have:=(nC (α:=R0)).2 k;push_cast at this;linarith[nE.1 K,nE.1 J])⊓G.comap GA;have:F.NeBot:=inf_neBot_iff.2 λs S t T=>by let⟨r,R,e⟩:=mem_comap.1 T;by_contra E;exact LH.sub S (λj J o=>E ⟨j,o,e J⟩:GA⁻¹' r⊆sᶜ) λb B=>(h b B r R).m λi H=>H.t (nC.2 (Fc λu X=>by simp_all[sZc,GA];grind))
 let U:=Ultrafilter.of F;have H:=Ultrafilter.of_le F;let C:fL up (U:Filter (ow A)) w.F:=λs c=>H (mem_inf_of_left (wg (mem_of_superset c λi S a e=>e S)));refine⟨_,w.Ub U C,up,GA,Ub.l C,tendsto_comap.mono_left (H.t inf_le_right),λj=>j.2.2,λr O s c=>?_⟩;by_contra T;exact Ultrafilter.compl_notMem_iff.2 c (H (mem_inf_of_left (LH.sub (λg=>T ((C.e (g r O)).m λj J=>J.t (nC.2 (Fc λu F=>let⟨a,X,e⟩:=Fi.1 F;MB.2 ⟨⟨up j,a⟩,⟨Oe.2 ⟨bE.2 rfl,rfl⟩,(Fm.1 X).2⟩,e⟩)))) λ_ e=>not_not.1 e)))
lemma smp{A:ι->F0 β}(h:∀r<a,∀ᶠ i in w.F,w.aJ d r i<=#(A i)):∃(W:Type)(v:SC W)(p:W->ι)(q:W->β),v.L0 w p/\(∀j,q j∈A (p j))/\(v.o0 p).Lo q d a:=let⟨W,v,p,q,g,_,B,l⟩:=E9 (G:=⊤) (f:=id) (w:=w) (a:=a) (d:=d) (A:=A) (by simp_all);⟨W,v,p,q,g,B,l⟩
end
section
abbrev BT(w:SC ι):=F0 {s:Set ι//s∈w.F}
structure SC.PK(v:SC W)(w:SC ι)(p:W->ι)(S:W->F0 ι):Prop where
 l0:v.L0 w p
 sJ:∀j,S j⊆w.b4 (p j)
 h4:∀s∈w.F,∀ᶠ j in v.F,(S j:Set ι)⊆s
 m9:∀{α:Type}(x:ι->α){d a:R0},w.Lo x d a->∀r<a,∀ᶠ j in v.F,v.aJ d r j<=#((S j).image x)
def A8(A:BT w):={i:ι|∀s∈A,i∈s.1}
lemma zU w:∃(W:Type)(v:SC W)(p:W->ι)(S:W->F0 ι),v.PK w p S:=by
 let B i:=(w.b4 i).powerset;let g (A:BT w)(i:ι):ow B:=⟨i,w.Pck (A8 A) i,FW.2 (Ff ..)⟩;let U:=(Ultrafilter.of (FT:Filter (BT w))).bind (λA=>w.U.map (g A));have H (P:ow B->Prop)(h:∀ᶠ A:BT w in FT,∀ᶠ i in w.F,P (g A i)):∀ᶠ j in (U:Filter (ow B)),P j:=Ultrafilter.of_le _ h;have q:fL up (U:Filter (ow B)) w.F:=λs Q=>H _ (.of_forall λA=>Q);refine⟨ow B,w.Ub U q,up,GA,Ub.l q,λj=>FW.1 j.2.2,λs Q=>H _ ?_,λx _ _ h r l=>H _ (.of_forall λA=>?_)⟩
 ·filter_upwards[Fg ({⟨s,Q⟩}:BT w)] with A h;exact .of_forall λ_ _ e=>(Bk.1 e).2 _ (fH.1 h)
 ·filter_upwards[h r l _ ((lv A).2 (λs _=>s.2))] with i u;rw[(Ub.l q).aJ];exact u
variable{p q:W->ι}{S:W->F0 ι}{l:SC τ}{T:τ->W}
lemma SC.PK.iZa(h:v.PK w p S)(f:∀i,q i∈S i):v.L0 w q:=h.l0.rq (λs P=>(h.h4 s P).m λi hi=>hi (f i)) λi=>(w.M1 ..).1 (h.sJ _ (f i))
lemma SC.PK.p5(h:v.PK w p S)(g:l.L0 v T):l.PK w (p∘T) (S∘T):=⟨h.l0.comp g,λ_=>h.sJ _,λ_ hs=>g.l5.e (h.h4 _ hs),λx _ _ X r H=>(g.l5.e (h.m9 x X _ H)).m λj J=>by rwa[g.aJ]⟩
end
def SC.RA(w:SC ι)(x:ι->α)(y:ι->β):=(w.o0 y).Hi x 0 0
def SC.iK(w:SC ι)(x:ι->α)(y:ι->β):=w.RA x y/\w.RA y x
lemma SC.Dy.rk(h:(w.o0 y).Dy x):w.RA x y:=h.s3.hi
lemma SC.Hi.a6(h:w.Hi y d a)(g:w.RA x y):w.Hi (jn y x) d a:=by simpa[aZ] using h.C2 g
abbrev SC.Hi.uz(h:w.Hi y d a)(g:w.RA x y):=(h.a6 g).L8
abbrev SC.Lo.uz(h:w.Lo x d a)(g:w.RA x y):=pV λ_ hi=>h.le (hi.uz g)
lemma SC.RA.l0(h:w.RA x y){p}(g:v.L0 w p):v.RA (x∘p) (y∘p):=SC.Hi.l0 h (g.o0 y)
lemma SC.RA.o0(h:w.RA x y)(z:ι->γ):(w.o0 z).RA x y:=by rw[SC.RA,<-oj];exact SC.Hi.uT h (DO _ _ λe=>cA Ps (Oe.1 e).2)
lemma SC.RA.trans(h:w.RA x y)(g:w.RA y z):w.RA x z:=SC.Hi.uz g (h.o0 z)
alias SC.RA.t:=SC.RA.trans
lemma SC.RA.p0(h:w.RA x z)(g:w.RA y z):w.RA (Wv.jn x y) z:=by simpa[SC.RA,aZ] using SC.Hi.p0 h g
lemma SC.RA.fst(h:w.RA (Wv.jn x y) z):w.RA x z:=SC.Hi.f0 h
lemma SC.RA.snd(h:w.RA (Wv.jn x y) z):w.RA y z:=SC.Hi.L8 h
lemma Sf(w:SC ι)(x:ι->α):w.RA x x:=(va w x).rk
lemma LR(w:SC ι)(x:ι->α)(y:ι->β):w.RA x (Wv.jn x y):=(Sf w _).fst
lemma rR(w:SC ι)(x:ι->α)(y:ι->β):w.RA y (Wv.jn x y):=(Sf w _).snd
lemma jL:w.RA x (jn x y):=LR _ _ _
lemma jU:w.RA y (jn x y):=rR _ _ _
lemma jF:w.RA x x:=Sf _ _
lemma SC.RA.C8(h:w.RA x y)(z:ι->γ):w.RA x (Wv.jn z y):=h.t jU
lemma SC.RA.S8(h:w.RA x y)(z:ι->γ):w.RA x (Wv.jn y z):=h.t jL
abbrev SC.Hi.C6(h:(w.o0 x).Hi z d a)(g:w.RA x y):=by simpa[za] using(SC.Hi.C2 g (by rw[<-oj];exact h.uT (DO _ _ λe=>cA Ps (Oe.1 e).2))).L8
abbrev SC.Lo.C6(h:(w.o0 y).Lo z d a)(g:w.RA x y):=pV λ_ hi=>h.le (hi.C6 g)
abbrev SC.Lo.HI(h:w.Lo y d a)(g:w.Hi x e b):=(h.uz (rR w x y)).RZ g
abbrev SC.Hi.wO(h:(w.o0 x).Hi y d a)(g:w.Hi x e b):=(g.C2 h).L8
lemma SC.Hi.Hd(h:w.Hi y d a)(g:(w.o0 x).Lo y e b)(H:w.RA x y):w.Hi x (d-e) (a-b):=pH λt T=>by let G:=(T.C2 g).uz (H.p0 (Sf w y));rw[sA] at G;linarith[G.le h]
lemma SC.Lo.yv(h:w.Lo x d a)(g:(w.o0 y).Hi x e b):w.Lo y (d-e) (a-b):=pV λt T=>by have G:=g.wO T;rw[sA] at G;linarith only[h.le G]
lemma SC.RA.To(h:w.RA x (jn z y)):(w.o0 z).RA x y:=by unfold SC.RA;rwa[<-oj]
lemma SC.RA.ofv(h:(w.o0 z).RA x y):w.RA x (jn z y):=by unfold SC.RA at*;rwa[oj]
section
variable{E F:Type}{p:W->ι}
section
def SC.R(w:SC ι) a i:=w.aJ 0 a i
lemma SC.RF(w:SC ι) a i:w.R a i=exp (a*w.L i):=by simp[SC.R,SC.aJ]
lemma SC.rP(w:SC ι) a i:0<w.R a i:=ay w ..
lemma SC.L0.R(h:v.L0 w p) a i:v.R a i=w.R a (p i):=h.aJ ..
lemma RB:w.R (a+b) i=w.R a i*w.R b i:=by rw[SC.RF,SC.RF,SC.RF,aM,Ra]
@[simp] lemma Rzr(w:SC ι) i:w.R 0 i=1:=ze ..
@[simp] lemma Rk(w:SC ι) a i:w.R (-a) i=(w.R a i)⁻¹:=by rw[SC.RF,SC.RF,nU,exp_neg]
lemma SC.VR(w:SC ι)(h:0<a)(b:R0):∀ᶠ i in w.F,b<w.R a i:=by filter_upwards[w.S5 0 h b] with i H;rwa[ze,mo] at H
lemma SC.YR(w:SC ι)(h:a<b):∀ᶠ i in w.F,w.R a i<w.R b i:=w.lt h 0
def SC.O(w:SC ι){E:Type}[Norm E](x:ι->E)(a:R0):=∀r>a,∀ᶠ i in w.F,‖x i‖<=w.R r i
def SC.I(w:SC ι){E:Type}[Norm E](x:ι->E) a:=∀r<a,∀ᶠ i in w.F,w.R r i<=‖x i‖
section
variable[Norm E][Norm F]{f:ι->E}{g:ι->F}
lemma SC.O.l0(h:w.O f a)(gl:v.L0 w p):v.O (f∘p) a:=λr H=>(gl.l5.e (h _ H)).m λj J=>by rwa[gl.R]
lemma SC.I.l0(h:w.I f a)(gl:v.L0 w p):v.I (f∘p) a:=λr H=>(gl.l5.e (h _ H)).m λj J=>by rwa[gl.R]
lemma SC.O.o0(h:w.O f a)(x:ι->α):(w.o0 x).O f a:=h
lemma SC.I.o0(h:w.I f a)(x:ι->α):(w.o0 x).I f a:=h
lemma SC.O.mono(h:w.O f a)(e:a<=b):w.O f b:=λ_ H=>h _ (e.tl H)
alias SC.O.mo:=SC.O.mono
lemma SC.I.mo(h:w.I f a)(e:b<=a):w.I f b:=λ_ H=>h _ (H.te e)
lemma SC.O.of_le(h:w.O f a)(e:∀ᶠ i in w.F,‖g i‖<=‖f i‖):w.O g a:=λ_ H=>(e.and (h _ H)).m λ_ e=>e.1.t e.2
lemma SC.I.of_le(h:w.I f a)(e:∀ᶠ i in w.F,‖f i‖<=‖g i‖):w.I g a:=λ_ H=>((h _ H).and e).m λ_ e=>e.1.t e.2
lemma SC.O.c1{F}(h:w.O f a)(e:f=ᶠ[w.F] F):w.O F a:=h.of_le (e.m λ_ e=>lE (cA _ e.s))
lemma SC.I.c1{F}(h:w.I f a)(e:f=ᶠ[w.F] F):w.I F a:=h.of_le (e.m λ_ e=>lE (cA _ e))
lemma SC.I.le(h:w.I f a)(g:w.O f b):a<=b:=by by_contra! e;let⟨r,m,H⟩:=eB e;let⟨s,T,l⟩:=eB H;grind[((w.YR T).and ((g r m).and (h s l))).exists]
lemma Km(w:SC ι)(f:ι->E) a:w.O f a\/w.I f a:=by refine or_iff_not_imp_left.2 λh t T=>?_;simp only[SC.O,not_forall] at h;let⟨r,H,m⟩:=h;filter_upwards[a9 m,w.YR (T.t H)] with i S l;grind
lemma bo(w:SC ι)(f:ι->E) a:(∃b<a,w.O f b)\/w.I f a:=by refine or_iff_not_imp_right.2 λh=>?_;simp only[SC.I,not_forall] at h;let⟨r,H,l⟩:=h;exact⟨r,H,λt T=>((a9 l).and (w.YR T)).m λ_ e=>(nE.1 e.1).le.t e.2.le⟩
lemma Oc(w:SC ι)(x:E):w.O (λ_=>x) 0:=λ_ H=>(w.VR H ‖x‖).m λ_ h=>h.le
lemma Of(h:∀ᶠ i in w.F,‖f i‖<=a):w.O f 0:=λ_ H=>(h.and (w.VR H a)).m λ_ e=>e.1.t e.2.le
lemma Oof(h:∀ᶠ i in w.F,‖f i‖<=b*w.R a i):w.O f a:=λ_ H=>(h.and (w.S5 0 H b)).m λ_ e=>e.1.t e.2.le
lemma OO(h:∀ᶠ i in w.F,‖f i‖<=w.R a i):w.O f a:=λ_ H=>(h.and (w.YR H)).m λ_ e=>e.1.t e.2.le
lemma IJ(h:∀ᶠ i in w.F,w.R a i<=‖f i‖):w.I f a:=λ_ H=>((w.YR H).and h).m λ_ e=>e.1.le.t e.2
end
section
variable[NormedAddCommGroup E]{f g:ι->E}
lemma Oz(w:SC ι) a:w.O (0:ι->E) a:=λ_ _=>Eo λi=>by simpa using(w.rP _ i).le
lemma SC.I.ne(h:w.I f a):∀ᶠ i in w.F,f i≠0:=(h (a-1) (by linarith)).m λi H=>nI.1 ((w.rP ..).te H)
lemma SC.O.neg(h:w.O f a):w.O (-f) a:=h.of_le (Eo λ_=>(rm _).le)
lemma SC.I.neg(h:w.I f a):w.I (-f) a:=h.of_le (Eo λ_=>(rm _).ge)
lemma SC.O.add(h:w.O f a)(G:w.O g a):w.O (f+g) a:=by intro r m;let⟨s,S,H⟩:=eB m;filter_upwards[h _ S,G _ S,w.S5 0 H 2] with i p J l;rw[tM] at l;exact(nR ..).t ((al p J).t l.le)
lemma SC.O.sub(h:w.O f a)(G:w.O g a):w.O (f-g) a:=by rw[sa];exact h.add G.neg
lemma SC.O.f1(h:w.O (f-g) a):w.O (g-f) a:=by simpa[nG] using h.neg
lemma SC.I.a7(h:w.I f a)(l:w.O (f-g) b)(e:b<a):w.I g a:=by exact(bo w g a).resolve_left λ⟨c,C,G⟩=>by have H:=(l.mo (lM b c)).add (G.mo (lr b c));rw[sA] at H;exact(Mx e C).ng (h.le H)
end
section
variable[NormedRing E]{f g S K:ι->E}
lemma SC.O.mul(h:w.O f a)(G:w.O g b):w.O (f*g) (a+b):=by
 intro r H;let t:=(r-(a+b))/2;let T:0<t:=by grind
 filter_upwards[h (a+t) (by linarith),G (b+t) (by linarith)] with i p J;rw[show r=a+t+(b+t) by ring,RB];exact(norm_mul_le ..).t (mL p J (nN _) (w.rP ..).le)
lemma SC.O.t3(h:w.O f a)(G:w.O g 0):w.O (f*g) a:=by simpa[aZ] using h.mul G
lemma SC.O.bL(h:w.O f 0)(G:w.O g a):w.O (f*g) a:=by simpa[za] using h.mul G
lemma SC.O.Xj(h:w.O (f-S) a)(k:w.O (g-K) a)(F:w.O S b)(G:w.O g b):w.O (f*g-S*K) (a+b):=by let H:=F.mul k;rw[Ac b a] at H;rw[show f*g-S*K=(f-S)*g+S*(g-K) by grind];exact(h.mul G).add H
end
section
variable[NormedField E]{f g:ι->E}
lemma SC.I.mul(h:w.I f a)(G:w.I g b):w.I (f*g) (a+b):=by
 intro r H;let t:=(a+b-r)/2;let T:0<t:=by grind
 filter_upwards[h (a-t) (by linarith),G (b-t) (by linarith)] with i p J;rw[show r=a-t+(b-t) by ring,RB,Pi.mul_apply,nM];exact mL p J (w.rP ..).le (nN _)
lemma SC.I.i2(h:w.I f a):w.O f⁻¹ (-a):=λr H=>(h (-r) (by linarith)).m λi p=>by rw[Rk] at p;rw[Pi.inv_apply,rv];exact(inv_le_comm₀ (lO (Ip.2 (w.rP ..)) p) (w.rP ..)).2 p
lemma SC.O.div(h:w.O f a)(G:w.I g b):w.O (f/g) (a-b):=by rw[dE,sa];exact h.mul G.i2
lemma SC.O.qB(h:w.O f a)(G:w.I g 0):w.O (f/g) a:=by simpa[sZ] using h.div G
lemma SC.O.d9(h:w.O (f*g) a)(G:w.I g b):w.O f (a-b):=by exact(h.div G).c1 (G.ne.m λi H=>Mc _ H)
lemma SC.O.c9(h:w.O (f*g) a)(G:w.I g 0):w.O f a:=by simpa[sZ] using h.d9 G
abbrev SC.I.c9(h:w.I (f*g) a)(G:w.O g b):=(bo w f (a-b)).resolve_left λ⟨t,T,H⟩=>by linarith[h.le (H.mul G)]
end
end
end
section
variable{f g:ι->C0}{u L:ι->R0}{m:ι->ℤ}{p:W->ι}
lemma Cst(h:w.O (λi=>(m i:R0)) a)(G:0<=a):w.Hi m 0 a:=by intro r K;let⟨b,H,l⟩:=eB K;refine⟨_,h b H,?_⟩;filter_upwards[w.VR (G.tl H) 1,w.S5 0 l 3] with i t s;let B:=⌊w.R b i⌋;let D:(B:R0)<=w.R b i:=If _;have:0<=B:=Int.floor_nonneg.2 (w.rP _ _).le;refine(nC.2 (Fc (t:=Icc (-B) B) λx X=>let⟨j,⟨n,J⟩,e⟩:=MB.1 X;e▸FK.2 (abs_le.1 (IL.2 (by simpa[SC.R,<-bx n] using J))))).t ?_;rw[Int.card_Icc,<-Int.cast_natCast,Int.toNat_of_nonneg (by omega)];push_cast;change 3*w.R b i<_ at s;linarith
def SC.d7(w:SC ι) a(u:ι->R0) i:=⌊u i*w.R a i⌋
def SC.c0(w:SC ι) a(f:ι->C0):=Wv.jn (w.d7 a (λi=>(f i).re)) (w.d7 a (λi=>(f i).im))
lemma XR(w:SC ι) a:w.O (w.R a) a:=OO (Eo λi=>by rw[Re,aO (w.rP ..)])
lemma U5(w:SC ι) a:w.I (w.R a) a:=IJ (Eo λi=>by grind[Re])
lemma QW(w:SC ι) a u:w.O ((λi=>(w.d7 a u i:R0))-u*w.R a) 0:=by apply Of (a:=1);exact Eo λi=>by simp[SC.d7,Pi.mul_apply,Re,aL];constructor<;>linarith[If (u i*w.R a i),Il (u i*w.R a i)]
lemma vi(h:w.O (u-L) b)(A:0<=b+a):w.Hi (w.d7 a u-w.d7 a L) 0 (b+a):=by apply Cst _ A;let g:=((QW w a u).sub (QW w a L)).mo A;let H:=g.add (h.mul (XR w a));apply H.c1;exact Eo λi=>by simp;ring
lemma QJ(h:w.O (f-g) b)(A:0<=b+a):w.Hi (w.c0 a f-w.c0 a g) 0 (2*(b+a)):=by let l:w.O ((λi=>(f i).im)-λi=>(g i).im) b:=h.of_le (Eo λi=>by simpa using Ci (f i-g i));let n:=(vi (h.of_le (Eo λi=>by simpa using Ca (f i-g i))) A).p0 (vi l A);rw[za,<-tM] at n;exact n
lemma SC.L0.c0(h:v.L0 w p) a f:v.c0 a (f∘p)=w.c0 a f∘p:=by ext j<;>simp[SC.c0,SC.d7,jn,h.R]
lemma SC.Dy.c0(h:w.Dy f) a:w.Dy (w.c0 a f):=let⟨s,S,h⟩:=h;⟨s,S,λi p j J H=>by simp[SC.c0,jn,SC.d7,SC.R,h i p j J H,bx H]⟩
lemma Br(h:w.c0 a f=ᶠ[w.F] w.c0 a g):w.O (f-g) (-a):=by
 apply Oof (b:=2);filter_upwards[h] with i p;let u {x y:R0}(n:⌊x*w.R a i⌋=⌊y*w.R a i⌋):|x-y|<=w.R (-a) i:=by have:=Int.abs_sub_lt_one_of_floor_eq_floor n;rw[<-Sm,ab,aO (w.rP a i)] at this;rw[Rk,<-Od,ld (w.rP ..)];exact this.le
 refine(Cl _).t ?_;rw[Pi.sub_apply,CR,Cs,tM];exact al (u (cA Pf p)) (u (cA Ps p))
end
section
variable{f g h:ι->C0}{p q:W->ι}
structure SC.pE(v:SC W)(w:SC ι)(p q:W->ι):Prop where
 ll:v.L0 w p
 right:v.L0 w q
 a2:∀i,w.b4 (p i)=w.b4 (q i)
alias SC.pE.r:=SC.pE.right
lemma SC.pE.sJ(h:v.pE w p q)(e:w.Dy x):x∘p=ᶠ[v.F] x∘q:=by let⟨s,T,g⟩:=e;exact((h.ll.l5.e T).and (h.r.l5.e T)).m λi t=>g _ t.1 _ t.2 (h.a2 i)
lemma SC.pE.eq(h:v.pE w p q)(e:w.c0 a f∘p=w.c0 a f∘q):v.O (f∘p-f∘q) (-a):=Br (by rw[h.ll.c0,h.r.c0,e])
lemma SC.pE.eR(h:v.pE w p q)(e:w.Dy (w.c0 a f)):v.O (f∘p-f∘q) (-a):=Br (by rw[h.ll.c0,h.r.c0];exact h.sJ e)
lemma dR(h:(w.o0 x).Lo y d a):∃(W:Type)(v:SC W)(p q:W->ι),v.pE w p q/\x∘p=x∘q/\(v.o0 p).Lo (y∘q) d a:=by let⟨W,v,p,q,gl,g,B,l⟩:=E9 (A:=(w.o0 x).b4) (G:=w.F) (f:=y) (w:=w) h;let H (j):=Oe.1 (((w.o0 x).M1 ..).1 (B j));exact⟨W,v,p,q,⟨gl,gl.rq g λj=>(H j).1,λj=>(H j).1⟩,funext λj=>(H j).2,l⟩
lemma D4(h:w.Lo x d a):∃(W:Type)(v:SC W)(p q:W->ι),v.pE w p q/\(v.o0 p).Lo (x∘q) d a:=let⟨W,v,p,q,g,_,l⟩:=dR (x:=λ_=>0) (by rwa[show w.o0 (λ_=>0)=w by cases w;simp[SC.o0]]);⟨W,v,p,q,g,l⟩
@[simp] lemma Ovr(w:SC ι)(x:ι->α):(w.o0 x).c0=w.c0:=rfl
abbrev Zv(F:w.O (f-g) b)(A:0<=b+a)(G:w.Dy (w.c0 a g)):=let⟨s,S,H⟩:=G;(QJ F A).g1 ⟨s,S,λi p j J e=>by let⟨e,g⟩:=Oe.1 e;rwa[Pi.sub_apply,Pi.sub_apply,H i p j J e,si] at g⟩
abbrev Ks(h:w.O f b)(A:0<=b+a):=Zv (g:=0) (by rwa[sZ]) A (DO _ _ λ_=>by simp[SC.c0,SC.d7])
lemma SC.O.rk(h:w.O (f-g) (-a)):w.RA (w.c0 a f) (w.c0 a g):=by let H:=Zv (h.o0 (w.c0 a g)) (a:=a) (by linarith) (va ..);rw[neg_add_cancel,mul_zero] at H;exact H
lemma dT(h:∀{W}{v:SC W}{p q},v.pE w p q->x∘p=x∘q->v.O (f∘p-f∘q) (-a)):w.RA (w.c0 a f) x:=pH λt T=>by let⟨W,v,p,q,r,X,l⟩:=dR T;let H:=(h r X).f1.rk;rw[r.ll.c0,r.r.c0] at H;exact l.le (H.uT (DO _ _ λe=>cA (w.c0 a f) (Oe.1 e).2))
lemma Hf(w:SC ι) f (A:a<=b):w.RA (w.c0 a f) (w.c0 b f):=dT λh e=>(h.eq e).mo (gL A)
lemma QK(w:SC ι) f (A:a<=b):(w.o0 (w.c0 a f)).Hi (w.c0 b f) 0 (2*(-a+b)):=pH λt T=>by let⟨W,v,p,q,r,m⟩:=D4 T;let F:=Zv ((r.eR (va ..)).f1.o0 p) (by linarith:0<=-a+b) (by change(v.o0 p).Dy (v.c0 b (f∘p));rw[r.ll.c0];exact DO _ _ λH=>cA (w.c0 b f) (Oe.1 H).2);change(v.o0 p).Hi (v.c0 b (f∘q)) _ _ at F;rw[r.r.c0] at F;exact m.le F
lemma oZ(h:w.O f 0):w.Hi (w.c0 0 f) 0 0:=by simpa using Ks (a:=0) h (by linarith)
lemma Db(h:w.O f 0)(A:0<=a):w.Hi (w.c0 a f) 0 (2*a):=by grind[Ks (a:=a) h (by linarith)]
abbrev Yo(h:w.RA (w.c0 b f) x)(e:a<=b):=(Hf w _ e).trans h
def SC.p0(w:SC ι) a f g:=Wv.jn (w.c0 a f) (w.c0 a g)
lemma SC.L0.p0(gl:v.L0 w p) a f g:v.p0 a (f∘p) (g∘p)=w.p0 a f g∘p:=by rw[SC.p0,gl.c0,gl.c0];rfl
abbrev SC.pE.p9(e:v.pE w p q)(h:w.p0 a f g∘p=w.p0 a f g∘q):=show _/\_ from⟨e.eq (funext λi=>cA Pf (cF h i)),e.eq (funext λi=>cA Ps (cF h i))⟩
lemma dA(F:w.RA (w.c0 a f) x)(G:w.RA (w.c0 a g) x):w.RA (w.c0 a (f+g)) x:=by refine SC.RA.trans (y:=Wv.jn _ _) (dT ?_) (F.p0 G);intro W v p q c h;let⟨A,B⟩:=c.p9 h;apply(A.add B).c1;exact Eo λi=>by simp;abel
lemma RX(F:w.RA (w.c0 a f) x):w.RA (w.c0 a (-f)) x:=by refine SC.RA.trans (dT ?_) F;intro W v p q c h;let H:=(c.eq h).neg;apply H.c1;exact Eo λi=>by simp[sa,Ac]
lemma rD(F:w.RA (w.c0 a f) x)(G:w.RA (w.c0 a g) x):w.RA (w.c0 a (f-g)) x:=by simpa[sa] using dA F (RX G)
lemma rU(F:w.RA (w.c0 (a+c) f) x)(G:w.RA (w.c0 (a+b) g) x)(P:w.O f b)(Q:w.O g c):w.RA (w.c0 a (f*g)) x:=by refine SC.RA.trans (y:=Wv.jn _ _) (dT ?_) (F.p0 G);intro W v p q e h;let l:=(e.eq (funext λi=>cA Pf (cF h i))).mul (Q.l0 e.ll);let H:=(P.l0 e.right).mul (e.eq (funext λi=>cA Ps (cF h i)));rw[show-(a+c)+c=-a by ring] at l;rw[show b+-(a+b)=-a by ring] at H;apply(l.add H).c1;exact Eo λi=>by simp[Fa,Pi.add_apply,Pi.mul_apply,Pi.sub_apply];ring
abbrev RM(hf:w.RA (w.c0 a f) x)(hg:w.RA (w.c0 a g) x)(fb:w.O f 0)(gc:w.O g 0):=rU (a:=a) (by rwa[aZ]) (by rwa[aZ]) fb gc
lemma Uv(F:w.RA (w.c0 a f) x)(P:w.RA (w.c0 a g) x)(Q:w.O f 0)(G:w.I g 0):w.RA (w.c0 a (f/g)) x:=by rw[dE];exact RM F (by refine SC.RA.trans (dT ?_) P;intro W v p q c h;have H:=(c.eq h).f1.qB (by simpa using(G.l0 c.ll).mul (G.l0 c.right));apply H.c1;filter_upwards[(G.l0 c.ll).ne,(G.l0 c.right).ne] with i u J;change(g (q i)-g (p i))/(g (p i)*g (q i))=(g (p i))⁻¹-(g (q i))⁻¹;grind) Q (by simpa[gZ] using G.i2)
lemma SC.Dy.kn(h:w.Dy f)(a:R0)(x:ι->α):w.RA (w.c0 a f) x:=((h.c0 a).o0 x).rk
abbrev rY(h:w.RA (w.c0 a f) x)(g':w.O (f-g) (-a)):=g'.f1.rk.trans h
lemma pQ(w:SC ι) f g (h:a<=b):w.RA (w.p0 a f g) (w.p0 b f g):=((Hf _ f h).S8 _).p0 ((Hf _ g h).C8 _)
lemma UW(F:w.O f 0)(G:w.O g 0)(A:0<=a):w.Hi (w.p0 a f g) 0 (4*a):=by simpa[SC.p0,za,show 2*a+2*a=4*a by ring] using(Db F A).p0 (Db G A)
lemma UX(w:SC ι) f g(A:a<=b):(w.o0 (w.p0 a f g)).Hi (w.p0 b f g) 0 (4*(b-a)):=by let H:=((QK w f A).C6 (LR _ _ _)).p0 ((QK w g A).C6 (rR _ _ _));rw[za,show 2*(-a+b)+2*(-a+b)=4*(b-a) by ring] at H;exact H
end
end
end Wv
end
section
namespace DG
section
abbrev P1:=C0×C0
def Gn P:=∀S⊆P,2<#S->∀a b c:C0,(∀z∈S,a*z+b*conj z+c=0)->a=0/\b=0/\c=0
def rE(P:F0 C0):=∀x:C0,∀r:R0,#(P.filter (λy=>‖y-x‖=r))<=3
structure MG where
 a:C0
 b:C0
 c:C0 deriving DecidableEq
instance:CoeFun MG (λ_=>C0->C0):=⟨λf z=>f.a*z+f.b*conj z+f.c⟩
namespace MG
def g2(f:MG)(P:F0 C0):=P.filter (λz=>f z∈P)
def aH(f:MG)(P:F0 C0)(o:P1):=P.filter (λz=>f z∈P/\‖f z-o.2‖=‖z-o.1‖)
lemma GH(f:MG) P:f.g2 P⊆P:=Ff ..
lemma Qb(f:MG) P o:f.aH P o⊆f.g2 P:=λz Z=>Fm.2 ⟨(Fm.1 Z).1,(Fm.1 Z).2.1⟩
end MG
def c7 P m(x:P1):=∃(f:MG)(o:P1),m<#(f.aH P o)/\f x.1=x.2
def eX(P:F0 C0) m:=(P×ˢ P).filter (c7 P m)
def eu(x y:P1):=‖x.1-y.1‖=‖x.2-y.2‖
end
end DG
end
section
open Matrix
namespace DG.JC
section
abbrev V:=Fin 3->C0
abbrev M:=Matrix (Fin 3) (Fin 3) C0
def p3(z:C0):V:=![z,conj z,1]
def vn(Q:M) z:=p3 z ⬝ᵥ Q*ᵥ p3 z=0
def p5 (F Q : M) : M := Fᵀ * Q * F
lemma uy{Q}(h:Q.IsSymm) F:(p5 F Q).IsSymm:=by show(p5 F Q)ᵀ=p5 F Q;rw[p5,transpose_mul,transpose_mul,transpose_transpose,h.eq,MC]
lemma Pv F Q(v w:V):v ⬝ᵥ (p5 F Q)*ᵥ w=F*ᵥ v ⬝ᵥ Q*ᵥ F*ᵥ w:=by rw[p5,<-mulVec_mulVec,<-mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
lemma HQ F Q:(p5 F Q).det=F.det^2*Q.det:=by rw[p5,det_mul,det_mul,det_transpose];ring
variable{P S:F0 C0}
lemma iZ(h:Gn P)(s:S⊆P)(c:2<#S)(u:V)(U:∀z∈S,u ⬝ᵥ p3 z=0):u=0:=by let⟨H,a,b⟩:=h S s c (u 0) (u 1) (u 2) (λz Z=>by simpa[dt,p3,Fv,aa] using U z Z);funext i;fin_cases i<;>assumption
lemma f9(h:Gn P)(hs:S⊆P)(C:2<#S):∃(F:M)(x:Fin 3->C0),IsUnit F.det/\(∀i,x i∈S)/\∀i j,F j i=p3 (x i) j:=by
 let⟨x,y,z,X,c,d,Y,Z,H⟩:=fw.1 C;let u:=![x,y,z];let F:=Matrix.of λj i=>p3 (u i) j;refine⟨F,u,?_,?_,λi j=>rfl⟩
 ·rw[<-isUnit_iff_isUnit_det,<-vecMul_injective_iff_isUnit];intro a b B;change a ᵥ*F=b ᵥ*F at B;let A (i:Fin 3):(a-b) ⬝ᵥ p3 (u i)=0:=cF (show(a-b) ᵥ*F=0 by rw[sub_vecMul,B,sS]) i;apply sE.1;apply iZ h (S:={x,y,z})
  ·grind
  ·simp[Y,Z,H]
  ·intro p q;simp[fG] at q;rcases q with rfl|rfl|rfl;exacts[A 0,A 1,A 2]
 ·intro i;fin_cases i<;>assumption
lemma Uj{Q F}{x:Fin 3->C0}(v:∀z∈S,vn Q z)(h:∀i,x i∈S)(p:∀i j,F j i=p3 (x i) j) i:p5 F Q i i=0:=by
 let e:F*ᵥ Pi.single i 1=p3 (x i):=by aesop
 let H:=Pv F Q (Pi.single i 1) (Pi.single i 1);rw[e,show p3 (x i) ⬝ᵥ Q*ᵥ p3 (x i)=0 from v _ (h i)] at H;simpa using H
lemma jX{A:M}(s:A.IsSymm)(z:∀i,A i i=0):A.det=2*A 0 1*A 0 2*A 1 2:=by rw[det_fin_three,z,z,z,s.apply 0 1,s.apply 0 2,s.apply 1 2];ring
lemma f6{A:M}(s:A.IsSymm)(z:∀i,A i i=0)(d:A.det=0):∃(u v:V),∀w:V,w ⬝ᵥ A*ᵥ w=(u ⬝ᵥ w)*(v ⬝ᵥ w):=by
 rw[jX s z] at d;rcases me.1 d with h|h
 ·rcases me.1 h with h|h
  ·refine⟨![0,0,2],![A 0 2,A 1 2,0],?_⟩;intro w;simp[mulVec,dt,Fv,z,s.apply 0 1,s.apply 0 2,s.apply 1 2,(me.1 h).rl (by simp)];ring
  ·refine⟨![0,2,0],![A 0 1,0,A 1 2],?_⟩;intro w;simp[mulVec,dt,Fv,z,s.apply 0 1,s.apply 0 2,s.apply 1 2,h];ring
 ·refine⟨![2,0,0],![0,A 0 1,A 0 2],?_⟩;intro w;simp[mulVec,dt,Fv,z,s.apply 0 1,s.apply 0 2,s.apply 1 2,h];ring
lemma qz{Q:M}(s:Q.IsSymm)(z:∀v:V,v ⬝ᵥ Q*ᵥ v=0):Q=0:=by ext i j;let p:=z (Pi.single i 1+Pi.single j 1);rw[mulVec_add,aP,da,da,z _,z _] at p;simp[s.apply i j] at p;exact p
lemma nln(h:Gn P)(p:S⊆P)(hc:4<#S)(u v:V)(U:∀z∈S,(u ⬝ᵥ p3 z)*(v ⬝ᵥ p3 z)=0):u=0\/v=0:=by
 let g:=λz=>u ⬝ᵥ p3 z=0;let d:=FA (s:=S) g;by_cases a:2<#(S.filter g)
 ·exact Or.inl (iZ h ((Ff ..).t p) a u (λz Z=>(Fm.1 Z).2))
 ·right;let H:2<#(S.filter (λz=>¬g z)):=by omega
  apply iZ h ((Ff _ _).t p) H;grind
lemma n7(h:Gn P)(j:S⊆P)(l:4<#S){Q:M}(q:Q.IsSymm)(J:∀z∈S,vn Q z)(n:Q≠0):Q.det≠0:=by
 let⟨F,x,T,X,t⟩:=f9 h j (by omega);intro d;let⟨u,v,H⟩:=f6 (uy q F) (Uj J X t) (by rw[HQ,d,mul_zero]);let e (w:V):w ⬝ᵥ Q*ᵥ w=((u ᵥ*F⁻¹) ⬝ᵥ w)*((v ᵥ*F⁻¹) ⬝ᵥ w):=by let a:=H (F⁻¹*ᵥ w);rw[Pv,mulVec_mulVec,mul_nonsing_inv F T,one_mulVec,dotProduct_mulVec u,dotProduct_mulVec v] at a;exact a
 let Z:=nln h j l _ _ (λz Z=>by rw[<-e];exact J z Z);apply n;apply qz q;intro w;rw[e];rcases Z with h|h<;>simp[h]
lemma oZa(h:Gn P)(s:S⊆P)(c:4<#S){F:M}{x:Fin 3->C0}(f:IsUnit F.det)(X:∀i,x i∈S)(p:∀i j,F j i=p3 (x i) j){Q:M}(q:Q.IsSymm)(v:∀z∈S,vn Q z)(n:Q≠0):p5 F Q 0 1≠0:=by
 let d:(p5 F Q).det≠0:=by rw[HQ];exact mn (pn _ f.ne_zero) (n7 h s c q v n)
 intro e;apply d;rw[jX (uy q F) (Uj v X p),e];ring
lemma Wa(h:Gn P)(j:S⊆P)(u:4<#S){Q R:M}(q:Q.IsSymm)(r:R.IsSymm)(J:∀z∈S,vn Q z)(l:∀z∈S,vn R z)(n:Q≠0):∃c:C0,R=c•Q:=by
 let⟨F,x,T,X,t⟩:=f9 h j (by omega);let e:=oZa h j u T X t q J n;let c:=p5 F R 0 1/p5 F Q 0 1;refine⟨c,sE.1 ?_⟩;let Z (z)(A:z∈S):vn (R-c•Q) z:=by let a:=J z A;unfold vn at*;simp_all[sub_mulVec,smul_mulVec,DP]
 by_contra H;apply oZa h j u T X t (r.sub (q.smul c)) Z H;let s:p5 F (R-c•Q)=p5 F R-c•p5 F Q:=by rw[p5,p5,p5,mb,MT,Sm,tx]
 rw[s,Matrix.sub_apply,Ms,sm,show c=_ from rfl,dm _ e,sS]
end
end DG.JC
end
section
namespace DG
section
abbrev U:Filter N0:=↑(Ultrafilter.of (FT:Filter N0))
lemma uJ:U<=FT:=Ultrafilter.of_le _
lemma UN{p:N0->Prop}:(¬∀ᶠ n in U,p n)↔∀ᶠ n in U,¬p n:=by simp
lemma uh{α:Type*}[Nonempty α]{R:N0->α->Prop}(h:∀ᶠ n in U,∃x,R n x):∃f:N0->α,∀ᶠ n in U,R n (f n):=⟨λn=>Classical.epsilon (R n),h.m λ_ e=>Classical.epsilon_spec e⟩
abbrev Ua{α}[Nonempty α]{R:N0->α->Prop}(h:∀f:N0->α,∀ᶠ n in U,R n (f n)):=by by_contra H;let⟨f,T⟩:=uh (R:=λn x=>¬R n x) ((UN.1 H).m (λ_ e=>not_forall.1 e));exact(UN.2 T) (h f)
end
section
lemma uX{z:C0}(h:‖z‖=1):z*conj z=1:=by rw[Cm,Cn,h,oN,Cf]
end
section
namespace MG
def sZa(f:MG):Prop:=(f.b=0/\‖f.a‖=1)\/(f.a=0/\‖f.b‖=1)
def xD(f:MG):=f.a≠0/\f.b≠0
def Zg(f:MG) P o:=(f.aH P o).image f
lemma Ta(f:MG) P o:f.Zg P o⊆P:=λy Y=>by obtain⟨x,h,rfl⟩:=Fi.1 Y;exact(Fm.1 h).2.1
end MG
end
end DG
end
section
open Matrix
namespace DG.JC
def l9(f:MG):M:=!![f.a,f.b,f.c;conj f.b,conj f.a,conj f.c;0,0,1]
def Be(z:C0):M:=!![0,1,-conj z;1,0,-z;-conj z,-z,2*z*conj z]
def jC(f:MG):=f.a*conj f.a-f.b*conj f.b
def s5(f:MG):=f.a*conj f.a+f.b*conj f.b
def s8(f:MG)(o:P1):M:=p5 (l9 f) (Be o.2)-Be o.1
def t6(f:MG)(o:P1):M:=p5 (l9 f).adjugate (Be o.1)-(jC f^2)•Be o.2
lemma L9 f z:l9 f*ᵥ p3 z=p3 (f z):=by funext i;fin_cases i<;>simp[dt,p3,l9,Fv]<;>ring
lemma wQ f:(l9 f).det=jC f:=by simp[det_fin_three,l9,jC]
lemma qj f:conj (jC f)=jC f:=by simp[jC,mM];ring
lemma jN{P}(h:Gn P){f}(j:f.xD)
{o}(u:2<#(f.Zg P o)):jC f≠0:=by intro d;apply j.2;let e:=h _ (f.Ta P o) u (conj f.a) (-f.b) (f.b*conj f.c-conj f.a*f.c) (by
 intro z Z;obtain⟨x,_,rfl⟩:=Fi.1 Z;simp;grind[jC]);grind
lemma Xv z w:p3 w ⬝ᵥ Be z*ᵥ p3 w=2*(‖w-z‖:C0)^2:=by
 let h:(w-z)*conj (w-z)=(‖w-z‖:C0)^2:=by rw[Cm,Cn,Cw]
 simp[p3,Be,dt,Fv];grind
lemma Ay z:(Be z).IsSymm:=by show(Be z)ᵀ=Be z;ext i j;fin_cases i<;>fin_cases j<;>rfl
lemma oy f o:(s8 f o).IsSymm:=(uy (Ay _) _).sub (Ay _)
lemma gy f o:(t6 f o).IsSymm:=(uy (Ay _) _).sub ((Ay _).smul _)
lemma pg f o:p5 (l9 f) (t6 f o)=-(jC f^2)•s8 f o:=by
 let a (F Q:M):p5 F _=F.det^2•Q:=by rw[(show p5 F (p5 F.adjugate Q)=p5 (F.adjugate*F) Q by simp[p5,MC]),adjugate_mul,p5,transpose_smul,transpose_one,tx,MT,Matrix.one_mul,Matrix.mul_one,SS,sq]
 let s (F Q R:M)(c:C0):p5 F (Q-c•R)=p5 F Q-c•p5 F R:=by rw[p5,p5,p5,mb,MT,Sm,tx]
 rw[t6,s,a,wQ,s8,neg_smul,smul_sub,nG]
lemma uv{f}{P}{o}{z}(h:z∈f.aH P o):vn (s8 f o) z:=by rw[vn,s8,sub_mulVec,dotProduct_sub,Pv,L9,Xv,Xv,(Fm.1 h).2.2,sS]
lemma Yv{f}{P}{o}{z}(Z:z∈f.Zg P o):vn (t6 f o) z:=by obtain⟨x,X,rfl⟩:=Fi.1 Z;unfold vn at*;rw[<-L9,<-Pv,pg,smul_mulVec,DP,(uv X),smul_zero]
lemma Ju f o:s8 f o 0 0=2*f.a*conj f.b:=by simp[s8,p5,l9,Be,MM,Fv];ring
lemma VJ f o:s8 f o 1 1=2*f.b*conj f.a:=by simp[s8,p5,l9,Be,MM,Fv];ring
lemma Ku f o:s8 f o 0 1=s5 f-1:=by simp[s8,p5,l9,Be,s5,MM,Fv];ring
lemma tK f o:t6 f o 1 1=-2*f.a*f.b:=by simp[t6,p5,l9,Be,adjugate_fin_three_of,MM,Fv];ring
lemma VP f o:t6 f o 0 1=s5 f-jC f^2:=by simp[t6,p5,l9,Be,adjugate_fin_three_of,s5,MM,Fv];ring
lemma uR f o:s8 f o 0 0*s8 f o 1 1=s5 f^2-jC f^2:=by rw[Ju,VJ,s5,jC];ring
lemma TX f o:t6 f o 0 0*t6 f o 1 1=s5 f^2-jC f^2:=by rw[(λf o=>(by simp[t6,p5,l9,Be,adjugate_fin_three_of,MM,Fv];ring:t6 f o 0 0=-2*conj f.a*conj f.b)),tK,s5,jC];ring
lemma Uo{f}(F:f.xD):s5 f^2-jC f^2≠0:=by rw[<-uR f (0,0),Ju,VJ];exact mn (mn (mn (by simp) F.1) ((mZ _).2 F.2)) (mn (mn (by simp) F.2) ((mZ _).2 F.1))
lemma Oo{f}(F:f.xD) o:s8 f o≠0:=λh=>by apply Uo F;rw[<-uR f o,h];simp
lemma DE{f}(d:jC f≠0) o:(t6 f o).det=-(jC f^4)*(s8 f o).det:=by let e:=cA Matrix.det (pg f o);rw[HQ,wQ,det_smul,Fy] at e;grind
section
private theorem cpl{a b d e:C0}(A:a≠0)(D:d≠0)(r:conj d=d)(j:conj e=e)(u:b^2=a^2)(q:b^3*d^4=a^3*e^4):b=a/\e^2=d^2:=by
 let⟨x,X⟩:=CP.1 r;let⟨y,Y⟩:=CP.1 j;rw[X,Y] at q⊢;rw[X] at D;let n:x≠0:=by aesop
 rcases Se.1 u with h|h
 ·rw[h] at q;let T:=mc (pn _ A) q;let t:x^4=y^4:=by exact_mod_cast T
  refine⟨h,?_⟩;let r:(x^2)^2=(y^2)^2:=by grind
  let j:=(sQ (sN x) (sN y)).1 r;exact_mod_cast j.s
 ·rw[h] at q;let T:(x:C0)^4=-(y:C0)^4:=by grind
  let t:x^4=-y^4:=by exact_mod_cast T
  let H:0<x^4:=by positivity
  linarith[show 0<=y^4 by positivity]
private theorem N1{a x y D:C0}(A:a≠0)(n:x^2-D≠0)(p:y^2-D=a^2*(x^2-D))(u:y-1=a*(x-1))(v:y-D=a*(x-D)):a=1:=by grind
structure SY(P:F0 C0)(f g:MG)(o p:P1):Prop where
 ll:f.xD
 right:g.xD
 dom:4<#(f.aH P o∩g.aH P p) ran:4<#(f.Zg P o∩g.Zg P p)
variable{P:F0 C0}{f g:MG}{o p:P1}
abbrev SY.jl(r:SY P f g o p) h:=jN h r.ll (o:=o) (lO (Ln (by decide:2<4) r.ran) (Fc FL))
lemma SY.n4(r:SY P f g o p)(h:Gn P):s8 g p=s8 f o/\t6 g p=t6 f o/\jC g^2=jC f^2:=by
 let S:f.aH P o∩g.aH P p⊆P:=FL.t ((f.Qb P o).t (f.GH P));let T:f.Zg P o∩g.Zg P p⊆P:=FL.t (f.Ta P o);let e:=jN h r.right (o:=p) (lO (Ln (by simp) r.ran) (Fc fR));let J:=λz (Z:z∈f.aH P o∩g.aH P p)=>uv (fi.1 Z).1;let n:=n7 h S r.dom (oy f o) J (Oo r.ll o);let i:=r.jl h;let⟨a,l⟩:=Wa h S r.dom (oy f o) (oy g p) J (λz Z=>uv (fi.1 Z).2) (Oo r.ll o);let⟨b,s⟩:=Wa h T r.ran (gy f o) (gy g p) (λz Z=>Yv (fi.1 Z).1) (λz Z=>Yv (fi.1 Z).2) λH=>mn (gz.2 (pn _ i)) n (by rw[<-DE i,H,det_zero]);let A:a≠0:=λe=>Oo r.right p (by rw[l,e,zS]);let c:=r.ll;let k:=n;let L:s5 g^2-jC g^2=a^2*(s5 f^2-jC f^2):=by rw[<-uR g p,<-uR f o,l,Ms,Ms,sm,sm];ring
 let m:b^2=a^2:=by apply mr (Uo c);rw[<-L,<-TX g p,<-TX f o,s,Ms,Ms,sm,sm];ring
 let t:=DE e p;rw[s,l,det_smul,det_smul,Fy,DE i] at t;obtain⟨rfl,j⟩:=cpl A i (qj f) (qj g) m (by grind);let K:s5 g-1=b*(s5 f-1):=by rw[<-Ku g p,<-Ku f o,l,Ms,sm]
 let J:s5 g-jC g^2=b*(s5 f-jC f^2):=by rw[<-VP g p,<-VP f o,s,Ms,sm]
 rw[j] at L J;let B:=N1 A (Uo c) L K J;rw[B,oS] at l s;exact⟨l,s,j⟩
lemma Npr(h:Gn P){S:F0 C0}(j:S⊆P)(u:2<#S)(Q:M)(q:Q.IsSymm)(n:Q.det≠0)(v:V)(J:v 2=0)(k:∀z∈S,(p3 z+v) ⬝ᵥ Q*ᵥ (p3 z+v)=p3 z ⬝ᵥ Q*ᵥ p3 z):v=0:=by
 let w:=Q*ᵥ v;let T (z)(Z:z∈S):2*(w ⬝ᵥ p3 z)+(w ⬝ᵥ v)=0:=by let H:=k z Z;rw[mulVec_add,aP,da,da,dotProduct_mulVec v,<-mulVec_transpose,q.eq,dC (p3 z) (Q*ᵥ v),dC v _] at H;grind
 let A:=h _ j u (2*w 0) (2*w 1) (2*w 2+w ⬝ᵥ v) (by intro z Z;let H:=T z Z;simp[dt,p3,Fv] at H⊢;linear_combination H);let⟨a,b,c⟩:=A;let d:=(me.1 a).rl (by simp);let e:=(me.1 b).rl (by simp);apply(mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det Q).2 (isUnit_iff_ne_zero.2 n)));rw[mulVec_zero];show w=0;funext i;fin_cases i<;>[exact d;exact e;simpa[dt,Fv,d,e,J] using c]
lemma SY.eq(r:SY P f g o p)(h:Gn P)(A:g.a=f.a):g=f:=by
 let⟨t,H,j⟩:=r.n4 h;have B:=by
  let X:-2*g.a*g.b=-2*f.a*f.b:=by rw[<-tK f o,<-tK g p,H]
  rw[A] at X;exact mc (mn (by simp) r.ll.1) X
 let d:(t6 f o).det≠0:=by rw[DE (r.jl h)];apply mn (gz.2 (pn _ (r.jl h)));apply n7 h ((f.Qb P o).t (f.GH P)) (lO r.dom (Fc FL)) (oy f o) (λ_ Z=>uv Z) (Oo r.ll o)
 let v:=![g.c-f.c,conj g.c-conj f.c,0];have Z:v=0:=by
  apply Npr h (f.Ta P o) (lO (Ln (by simp) r.ran) (Fc FL)) (t6 f o) (gy f o) d v rfl;intro z Z;obtain⟨x,_,rfl⟩:=Fi.1 Z;let T:p3 (f x)+v=p3 (g x):=by funext i;fin_cases i<;>simp[p3,v,A,B]
  rw[T,<-L9 g,<-L9 f,<-Pv,<-Pv,<-H,pg,H,pg,t,j]
 have e:=sE.1 (cF Z 0);cases f;cases g;simp_all
end
end DG.JC
end
section
namespace DG
section
variable{T S P:F0 C0}{a b:C0}
lemma OG(p:rE P)(j:S⊆P)(n:3<#S) r c e(i:conj r=r)(f:∀z∈S,r*z*conj z+c*z+conj c*conj z+e=0):r=0:=by
 by_contra h;let u:=-conj c/r;let T:r*u=-conj c:=mD _ h;let d:r*conj u=-c:=by simpa[mg,i] using cA (conj:C0->C0) T
 let t:∀z∈S,r*((z-u)*conj (z-u))=r*u*conj u-e:=by grind
 let⟨x,X⟩:=fC.1 (by omega:0<S.card);let g:S⊆P.filter (λz=>‖z-u‖=‖x-u‖):=by intro z Z;refine Fm.2 ⟨j Z,?_⟩;let heq:=mc h ((t z Z).t (t x X).s);rw[Cm,Cm,CJ,Cn,Cn] at heq;exact(sQ (nN _) (nN _)).1 heq
 exact n.ng ((Fc g).t (p _ _))
lemma MG.gX(f:MG)(p:rE P) o (n:3<#(f.aH P o)):f.sZa\/f.xD:=by
 by_cases m:f.xD
 ·grind
 left;let A:=f.a;let B:=f.b;let C:=f.c-o.2;have g:A*conj B=0:=by
  by_cases h:f.a=0
  ·simp[A,h]
  simp[B,by_contra (λd=>m ⟨h,d⟩)]
 let d:B*conj A=0:=by aesop
 let r:A*conj A+B*conj B-1=0:=by
  apply OG p (S:=f.aH P o) (Ff _ _) n _ (A*conj C+C*conj B+conj o.1) (C*conj C-o.1*conj o.1)
  ·simp[mC]
  intro z Z;let H:‖A*z+B*conj z+C‖=‖z-o.1‖:=by change ‖f.a*z+f.b*conj z+(f.c-o.2)‖=_;rw[<-add_sub_assoc];exact(Fm.1 Z).2.2
  let i:(A*z+B*conj z+C)*conj (A*z+B*conj z+C)=(z-o.1)*conj (z-o.1):=by rw[Cm,Cm,Cn,Cn,H]
  simp[mS,sR] at i⊢;linear_combination i-z^2*g-(conj z)^2*d
 let u (z:C0)(h:z*conj z=1):‖z‖=1:=by rw[Cm,<-Cf,CJ,Cn] at h;nlinarith[nN z]
 by_cases h:A=0
 ·exact Or.inr ⟨h,u B (by grind)⟩
 let e:B=0:=by grind
 exact Or.inl ⟨e,u A (by grind)⟩
end
section
instance:Inhabited MG:=⟨⟨0,0,0⟩⟩
def xP(P:F0 C0) m:=(P×ˢ P).filter (λx=>∃f:MG,∃o:P1,f.xD/\m<#(f.aH P o)/\f x.1=x.2)
end
end DG
end
section
open Matrix
namespace DG.JC
lemma YO{α β:Type*}[DecidableEq β]{S:F0 α}{U:F0 β}(B:α->F0 β)(s:∀i∈S,B i⊆U){A K:N0}(h:∀i∈S,#U<=A*#(B i))(k:∀x∈U,#(S.filter (λi=>x∈B i))<=K)(n:0<#U):#S<=A*K:=by apply lL _ n;calc _=∑ _∈S,#U:=by simp
 _<=∑i∈S,A*#(B i):=Fs h
 _=A*∑x∈U,#(S.filter _):=by
  rw[<-fm];congr 1;let e:∀i∈S,#(B i)=#(U.filter (λx=>x∈B i)):=by aesop
  rw[fc rfl e];simp only[fF];rw[fT]
 _<=A*∑ _∈U,K:=Nm _ (Fs k)
 _=_:=by simp;ring
lemma Vi{n m k r}(M:2*r<=m)(h:n<=k*m):n.choose r<=((2*k)^r*r.factorial)*m.choose r:=by calc _<=n^r:=Nat.choose_le_pow ..
 _<=((2*k)*(m+1-r))^r:=Np (by
  refine h.t ?_;calc k*m<=k*(2*(m+1-r)):=Nm _ (by omega)
   _=_:=by ring) _
 _<=(2*k)^r*m.descFactorial r:=by simp[mP,Nm,Nat.pow_sub_le_descFactorial]
 _=_:=by rw[Nat.descFactorial_eq_factorial_mul_choose,ma]
lemma wq{α}{S:F0 α}(z:α->C0)(h:∀i∈S,∀j∈S,(z i)^2=(z j)^2):#(S.image z)<=2:=by
 rcases S.eN with H|⟨i,hi⟩
 ·simp[H]
 let s:S.image z⊆{z i,-z i}:=by grind
 exact(Fc s).t (by grind)
lemma WJ{P}(h:Gn P){F}(o:MG->P1)(j:∀f∈F,∀g∈F,SY P f g (o f) (o g)):#F<=4:=by
 let D:=wq (S:=F) jC λf hf g hg=>((j g hg f hf).n4 h).2.2;suffices b:#F<=2*#(F.image jC) by omega
 apply cM;intro d _;let T:=F.filter λf=>jC f=d;let H (f)(hf:f∈T):=Fm.1 hf;let s:=λf hf g hg e=>(j g (H g hg).1 f (H f hf).1).eq h e;change #T<=2;rw[<-cI s];apply wq;intro f hf g hg;let a:=o g;let c:=o f;let i:=(j g (H g hg).1 f (H f hf).1);let k:=(H f hf).2.t (H g hg).2.s;let⟨j,t,_⟩:=i.n4 h;let e:s5 f-1=s5 g-1:=by rw[<-Ku g a,<-Ku f c,j]
 let B:f.b*conj f.b=g.b*conj g.b:=by unfold s5 at e;unfold jC at k;linear_combination (e-k)/2
 let x:2*f.a*conj f.b=2*g.a*conj g.b:=by rw[<-Ju g a,<-Ju f c,j]
 let y:-2*f.a*f.b=-2*g.a*g.b:=by rw[<-tK g a,<-tK f c,t]
 apply mr (mn i.ll.2 ((mZ (conj:C0→+*C0)).2 i.ll.2));calc _=-(2*f.a*conj f.b)*(-2*f.a*f.b)/4:=by grind
  _=_:=by grind
def xd k:=((2*(k*3))^5*ct 5)^2*4
end DG.JC
end
section
namespace SK
open DG DG.JC
lemma mps{P}(n:Gn P)(C:rE P){m k:N0}(M:30<=m)(K:#P<=k*m){F:F0 MG}(w:∀f∈F,∃o,f.xD/\m<#(f.aH P o)):#F<=xd k:=by
 rcases F.eN with h|⟨g,E⟩
 ·simp[h]
 choose! o O using w;let A (f:MG):=f.aH P (o f);let B (f:MG):=f.Zg P (o f);let p (f):A f⊆P:=(f.Qb P (o f)).t (f.GH P);let s (f):B f⊆P:=f.Ta P (o f);let i (f)(L:f∈F):m<#(A f):=(O f L).2;let y (f)(L:f∈F):m<3*#(B f):=(i f L).te (let z:=o f;by apply cM;intro y _;refine(Fc ?_).t (C z.1 ‖y-z.2‖);intro x X;obtain⟨m,rfl⟩:=Fm.1 X;obtain⟨Y,-,e⟩:=Fm.1 m;grind);let q:5<=#P:=by have:=(i g E).te (Fc (p g));omega
 let S (f:MG):=(A f).powersetCard 5×ˢ (B f).powersetCard 5;let U:=P.powersetCard 5×ˢ P.powersetCard 5;apply YO (U:=U) S
 ·grind
 ·intro f L;let J (d:N0)(D:m<3*d):P.card.choose 5<=((2*(k*3))^5*ct 5)*d.choose 5:=Vi (by omega) (by nlinarith);simp[U,S,pC];simpa[sq,Mm] using NM (J #(A f) (by grind)) (J #(B f) (y f L))
 ·intro x j;let⟨h,l⟩:=Fp.1 j;let u:=(Fw.1 h).2;let v:=(Fw.1 l).2;refine WJ n o λf L t T=>?_;let⟨L,X⟩:=Fm.1 L;let⟨T,e⟩:=Fm.1 T;let⟨a,b⟩:=Fp.1 X;let⟨H,c⟩:=Fp.1 e;exact⟨(O f L).1,(O t T).1,lO (by omega) (Fc (subset_inter (Fw.1 a).1 (Fw.1 H).1)),lO (by omega) (Fc (subset_inter (Fw.1 b).1 (Fw.1 c).1))⟩
 ·rw[show U=_ from rfl,FC,pC];exact nP (nH q) (nH q)
lemma xp{P}(n:Gn P)(j:rE P){m k}(M:30<=m)(K:#P<=k*m):#(xP P m)<=xd k*#P:=by
 let S:=xP P m;let H:∀x∈S,∃f:MG,∃o:P1,f.xD/\m<#(f.aH P o)/\f x.1=x.2:=λx h=>(Fm.1 h).2;choose! f o hf using H;let T:=mps n j M K (F:=S.image f) λg T=>by grind
 let t:=λy:MG×C0=>(y.2,y.1 y.2);let s:S⊆(S.image f×ˢ P).image t:=λx h=>Fi.2 ⟨(f x,x.1),Fp.2 ⟨FM f h,(Fp.1 (Fm.1 h).1).1⟩,Pe rfl (hf x h).2.2⟩;exact(Fc s).t (fl.trans (by rw[FC];exact Nl _ T))
end SK
end
section
namespace SK
variable{α:Type*}{A B S T U:F0 α}{C:F0 (F0 α)}
abbrev B7:=ZMod 2
lemma wc(x:B7):x+x=0:=by grind
def B6(p:Prop):B7:=if p then 1 else 0
abbrev bj{p q}(h:p↔q):=cA B6 (propext h)
def Bl(C:F0 (F0 α)):=∀a∈C,∀b∈C,a≠b->Ds a b
def bC(C:F0 (F0 α)):=C.biUnion id
@[simp] lemma bS{x}:x∈bC C↔∃a∈C,x∈a:=Fb
@[simp] lemma bI:bC (insert A C)=A∪bC C:=by ext x;simp
lemma Bl.rH(h:Bl (insert A C))(d:A∉C):Ds A (bC C):=by refine FD.2 ?_;intro x X c;let⟨b,a,H⟩:=bS.1 c;exact FD.1 (h A (mI ..) b (fO a) (λe=>d (e.s ▸ a))) X H
def TN(C:F0 (F0 α)):=(bC C).powerset.filter λT=>∀a∈C,#(a∩T)=1
@[simp] lemma er:T∈TN C↔T⊆bC C/\∀a∈C,#(a∩T)=1:=by simp[TN,FW]
lemma Tv(h:Bl C)(i:T∈TN C):#T=#C:=by
 let⟨t,f⟩:=er.1 i;let g:C.biUnion (λa=>a∩T)=T:=by ext x;simp;exact⟨λ⟨_,_,_,e⟩=>e,λX=>by grind[bS.1 (t X)]⟩
 calc #T=_:=cA card g.s
  _=∑a∈C,#(a∩T):=card_biUnion (λa H b c ne=>(h a H b c ne).mono FL FL)
  _=∑ _∈C,1:=fc rfl f
  _=_:=by simp
lemma TV(h:Ds A (bC C))(c:T∈TN C){x}(X:x∈A):insert x T∈TN (insert A C):=by
 let⟨t,b⟩:=er.1 c;refine er.2 ⟨?_,?_⟩
 ·simpa using FB (Fu _ X) (t.t sU)
 intro a H;rcases fN.1 H with rfl|H
 ·let S:a∩insert x T={x}:=by ext y;simp[fN];exact⟨λ⟨Y,e⟩=>e.rr (λk=>FD.1 h Y (t k)),by grind⟩
  rw[S,iR]
 ·let S:a∩insert x T=a∩T:=by ext y;simp only[fi,fN];exact aR λY=>or_iff_right (by rintro rfl;exact FD.1 h X (bS.2 ⟨a,H,Y⟩))
  rw[S,b _ H]
lemma JZ(h:Ds A (bC C))(f:F0 α->B7):∑S∈TN (insert A C),f S=∑T∈TN C,∑x∈A,f (insert x T):=by
 symm;rw[<-sum_product'];apply sum_bij _
 ·intro p s;exact TV h (Fp.1 s).1 (Fp.1 s).2
 ·rintro⟨T,x⟩ s ⟨U,y⟩ q e;let⟨t,X⟩:=Fp.1 s;let⟨J,Y⟩:=Fp.1 q;change insert x T=insert y U at e;let j:=λk=>FD.1 h X ((er.1 J).1 k);have ex:=(fN.1 (e ▸ mI x T:x∈insert y U)).rr j;subst y;let n:=λk=>FD.1 h X ((er.1 t).1 k);let b:=cA (λw:F0 α=>w.erase x) e;simp[erase_insert n,erase_insert j] at b;exact Pe b rfl
 ·intro S L;let⟨l,d⟩:=er.1 L;let⟨x,X⟩:=card_eq_one.1 (d _ (mI ..));let H:=fi.1 (show x∈A∩S by rw[X];simp);refine⟨(S.erase x,x),Fp.2 ⟨er.2 ⟨?_,?_⟩,H.1⟩,ie H.2⟩
  ·intro y Y;rw[bI] at l;refine(fU.1 (l (oe Y))).rl λK=>?_;exact(fE.1 Y).1 (fG.1 (X ▸ fi.2 ⟨K,oe Y⟩))
  ·intro a c;let j:=λk=>FD.1 h H.1 (bS.2 ⟨a,c,k⟩);let b:a∩S.erase x=a∩S:=by grind
   rw[b,d _ (fO c)]
 ·exact λ_ _=>rfl
def b9(U P:F0 α)(t:α->R0) x:=U.filter λy=>if t y<t x then y∉P else y∈P
def gG(S:F0 α) x:=if x∈S then S.erase x else insert x S
def pos(U:F0 α)(w:α->R0):=U.filter (λa=>0<w a)
def b3(C:F0 (F0 α)) P:=∀c∈C,2*#(c∩P)+1=#c
def jm(g:F0 α->B7)(P:F0 α)(x:α):B7:=g P+g (insert x P)
lemma pth g (a b:α->R0)(f:∀x∈U,b x≠0)(t:α->R0)(i:∀x∈U,a x+t x*b x=0)(hi:SI t (U:Set α)):∑x∈U,jm g (pos U (λy=>a y+t x*b y)) x=g (pos U (λy=>-b y))+g (pos U b):=by
 let P:=pos U (λy=>-b y);let l:pos U b=U \ P:=by grind[pos]
 let T:P⊆U:=Ff _ _;rw[l];change _=g P+g (U \ P);rw[<-(by
  let f (S:F0 α):=U.filter λy=>if y∈S then y∉P else y∈P;suffices o:∀S:F0 α,S⊆U->(∑x∈S,(g (f (S.filter λy=>t y<t x))+g _))=g P+g (f S) by
   let s:f U=U \ P:=by grind
   rw[<-s,<-o U (Subset.rfl)];apply fc rfl;intro x _;let m:b9 U P t x=f (U.filter λy=>t y<t x):=by ext y;simp only[b9,f,Fm];exact aR (λk=>by grind)
   rw[m]
  intro S h;induction S using iE with
  |_ S ih=>
   rcases S.eN with rfl|p
   ·let n:f ∅=P:=by ext y;simp only[f,Fm,if_false];exact aI λk=>T k
    simp[n,wc]
   let⟨x,X,max⟩:=S.mi t p;let H:S.filter (λy=>t y<t x)=S.erase x:=by ext y;simp[fE];exact⟨λ⟨Y,e⟩=>⟨ne_of_apply_ne t e.ne,Y⟩,λ⟨e,Y⟩=>⟨Y,(max y Y).lt_of_ne (λk=>e (hi (h Y) (h X) k))⟩⟩
   let d:gG (f (S.erase x)) x=f S:=by
    let J:=h X;ext y;by_cases K:y=x
    ·subst y;by_cases k:x∈P<;>simp[gG,f,k,J,X]
    unfold gG;split_ifs<;>simp[f,K]
   rw[<-S.add_sum_erase _ X,H,d];let i:(∑y∈S.erase x,(g (f (S.filter λz=>t z<t y))+g (gG (f (S.filter λz=>t z<t y)) y)))=g P+g (f (S.erase x)):=by
    rw[<-ih _ (erase_ssubset X) ((es x S).t h)];apply fc rfl;intro y Y;let j:=max y (oe Y);let e:S.filter (λz=>t z<t y)=(S.erase x).filter (λz=>t z<t y):=by grind
    rw[e]
   rw[i,show ∀a b c:B7,a+b+(c+a)=c+b from λa b c=>by calc _=c+b+(a+a):=by grind
     _=_:=by grind]:∑x∈U,(g (b9 U P t x)+g (gG (b9 U P t x) x))=g P+g (U \ P))];apply fc rfl;intro x X;let V:=pos U (λy=>a y+t x*b y);let d:(b9 U P t x).erase x=V:=by
  ext y;simp[b9,V,pos,P,fE,Fm,gs];by_cases h:y∈U
  ·by_cases K:y=x
   ·subst y;simp[i x X]
   let j:=i y h;let c:a y+t x*b y=(t x-t y)*b y:=by grind
   rcases LG (λk=>K (hi h X k)) with H|H
   ·simp[K,h,H,c,Mf (Sp.2 H),tT,Li,Ne.symm (f y h)]
   ·simp[K,H.not_gt,c,mul_pos_iff,SB.2 H,(SB.2 H).not_gt]
  ·simp[h]
 change jm g V x=g (b9 U P t x)+g (gG (b9 U P t x) x);rw[<-d];by_cases k:x∈b9 U P t x
 ·rw[jm,gG,ip k,ie k,Ac]
 ·simp[jm,gG,k]
def s9(C:F0 (F0 α)) A P:=B6 (b3 C P/\#A<2*#(A∩P))
lemma Qv{w}(h:∀x∈T,w x=0):pos (U \ T) w=pos U w:=by grind[pos]
lemma PO{w}(h:A⊆U):A∩pos U w=A.filter λx=>0<w x:=by grind[pos]
abbrev pj{w:α->R0} h(z:∀x∈A,w x=0↔x∈T):=show _+#(A∩T)=#A by
 let e:A.filter (λx=>w x=0)=A∩T:=by grind
 rw[<-e,(by
  rw[PO h,PO h];have b:A.filter (λx=>¬0<w x)=A.filter (λx=>0< -w x)∪A.filter (λx=>w x=0):=by grind
  rw[aa,<-fD (by refine FD.2 λx X y=>?_;grind),<-b,FA]:#(A∩pos U w)+#(A∩pos U (λx=>-w x))+#(A.filter λx=>w x=0)=#A)]
lemma bH{w}(b:bC C⊆U)(c:T∈TN C)(z:∀x∈bC C,w x=0↔x∈T):b3 C (pos U (λx=>-w x))↔b3 C (pos U w):=rL λa=>rL λH=>by let s:a⊆bC C:=λx h=>bS.2 ⟨a,H,h⟩;let e:=pj (s.t b) (w:=w) (T:=T) λx h=>z x (s h);rw[(er.1 c).2 a H] at e;omega
lemma Scr{w}(j:bC C⊆U)(a:A⊆U)(d:Ds A (bC C))(o:Odd #A)(t:T∈TN C)(z:∀x∈U,w x=0↔x∈T):s9 C A (pos U λx=>-w x)+s9 C A (pos U w)=B6 (b3 C (pos U w)):=by let e:=pj a (w:=w) (T:=T) λx X=>z x (a X);let H:=bH j t (w:=w) λx X=>z x (j X);rw[disjoint_iff_inter_eq_empty.1 (d.mono_right (er.1 t).1),cE] at e;grind[s9,B6]
lemma ru{P}{x:α}(hp:x∉P) B:#(B∩insert x P)=#(B∩P)+if x∈B then 1 else 0:=by grind
section
variable{d:N0}
section
abbrev V0 d:=Fin (d+1)->R0
abbrev ow d:=V0 d→ₗ[R0] R0
variable{F:α->ow d}
def reg(F:α->ow d) U:=∀S⊆U,#S<=d+1->∀g:α->R0,∃v,∀x∈S,F x v=g x
def O6(F:α->ow d)(S:F0 α):V0 d→ₗ[R0](↥S->R0):=LinearMap.pi λi=>F i.1
lemma ox(F:α->ow d)(s:#S<=d):∃v:V0 d,v≠0/\∀x∈S,F x v=0:=by let⟨v,V,n⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (by aesop) (f:=O6 F S));exact⟨v,n,λx X=>cF (Lk.1 V) ⟨x,X⟩⟩
lemma reg.unique(h:reg F U)(u:S⊆U)(j:#S=d+1)
{v w}(e:∀x∈S,F x v=F x w):v=w:=by exact(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp[V0,j])).2 (λg=>let⟨v,T⟩:=h S u j.le λx=>if k:x∈S then g ⟨x,k⟩ else 0;⟨v,funext λi=>(T _ i.2).t (dP i.2)⟩) (funext λi=>e i.1 i.2:O6 F S v=_)
def n4 F(S:F0 α):=if h:#S<=d then(ox F h).choose else 0
def e7(F:α->ow d) S x:=F x (n4 F S)
lemma nK(F:α->ow d)(s:#S<=d):n4 F S≠0/\∀x∈S,e7 F S x=0:=by grind[n4,e7]
lemma reg.zj(h:reg F U)(u:S⊆U)(s:#S=d){x:α}(X:x∈U):e7 F S x=0↔x∈S:=by
 refine⟨λz=>?_,λY=>(nK F s.le).2 _ Y⟩;by_contra n;apply(nK F s.le).1;apply h.unique (FB X u) (by grind);intro y Y;rw[mz];rcases fN.1 Y with rfl|k
 ·exact z
 ·exact(nK F s.le).2 _ k
def Pol(F:α->ow d) e S:=(e7 F S e)⁻¹•n4 F S
def aX(F:α->ow d) e S x:=F x (Pol F e S)
lemma AX(F:α->ow d) e S x:aX F e S x=(e7 F S e)⁻¹*e7 F S x:=by simp[aX,Pol,e7]
lemma reg.xZ(h:reg F U)(u:S⊆U)(s:#S=d)
{e}(H:e∈U)(E:e∉S){x}(X:x∈U):aX F e S x=0↔x∈S:=by simp[AX,h.zj u s H,h.zj u s X,E]
lemma reg.ZM(h:reg F U)(u:S⊆U)(s:#S=d){e}(H:e∈U)(E:e∉S):aX F e S e=1:=by rw[AX,iC ((h.zj u s H).not.2 E)]
end
section
variable{F:α->ow d}
section
def vS(C:F0 (F0 α)) w:=B6 (b3 C (pos (bC C) w))
lemma bc w(j:bC C⊆U):B6 (b3 C (pos U w))=vS C w:=bj (rL λa=>rL λh=>by grind[bC,PO])
lemma reg.SCL(h:reg F U)(u:S⊆U)(s:#S=d){e:α}(H:e∈U)(p:e∉S)(c:bC C⊆U)(a:T∈TN C)(z:∀x∈bC C,x∈S↔x∈T):vS C (aX F e S)=vS C (e7 F S):=by
 let n:=iz ((h.zj u s H).not.2 p);rcases n.lt_or_gt with n|n
 ·let E:pos (bC C) (aX F e S)=pos (bC C) (λx=>-e7 F S x):=by ext x;simp[pos,AX,mul_pos_iff,n,n.not_gt]
  unfold vS;rw[E];exact bj (bH (Subset.rfl) a λx X=>(h.zj u s (c X)).t (z x X))
 ·let E:pos (bC C) (aX F e S)=pos (bC C) (e7 F S):=by ext x;simp[pos,AX,Mf n]
  rw[vS,E];rfl
def e8(F:α->ow d) e S C A T x:=jm (s9 C A) (pos (A∪bC C) (aX F e (insert x (S∪T)))) x
variable{e:α}
lemma reg.lns(h:reg F U)(M:S⊆U)(u:A∪bC C⊆U)(E:#S+#C+1=d)(q:Ds S (A∪bC C))(m:e∈U)(en:e∉S)(ew:e∉A∪bC C)(w:Bl C)(r:Ds A (bC C))(O:Odd #A)(o:T∈TN C):∑x∈(A∪bC C) \ T,e8 F e S C A T x=vS C (e7 F (insert e S∪T)):=by
 let W:=A∪bC C;let J:T⊆W:=(er.1 o).1.t sU;let f:S∪T⊆U:=uS M (J.t u);let c:e∉S∪T:=λk=>(fU.1 k).elim en (λv=>ew (J v));let H:#(S∪T)+1=d:=by rw[fD (q.mono_right J),Tv w o,E]
 let D:Ds (W \ T) (S∪T):=by refine FD.2 λx X n=>?_;let⟨k,v⟩:=tD.1 X;exact FD.1 q.symm k ((fU.1 n).rr v)
 let s:(W \ T).Nonempty:=by let⟨k,K⟩:=O;let⟨x,X⟩:=fC.1 (show 0<#A by omega);exact⟨x,tD.2 ⟨Fu _ X,λv=>FD.1 r X ((er.1 o).1 v)⟩⟩
 let g:W \ T⊆U:=fS.t u;let B:=S∪T;let G:=W \ T;let I:=H;let N:=m;let P:=c;let Q:=s;let⟨a,t,L,p⟩:∃(a t:α->R0),SI t (G:Set α)/\∀x∈G,∀y,a y+t x*e7 F (insert e B) y=aX F e (insert x B) y:=(by
  let⟨r,i⟩:=Q;let H (x)(X:x∈G):#(insert x B)=d:=(fo (FD.1 D X)).t I;let c (x)(X:x∈G):e∉insert x B:=by grind
  let a:=aX F e (insert r B);let b:=e7 F (insert e B);let s:#(insert e B)=d:=(fo P).t I;let q (x)(X:x∈G):b x≠0:=(h.zj (FB N f) s (g X)).not.2 (by grind);let t (x:α):=-a x/b x;let heq (x)(X:x∈G)(y):a y+t x*b y=aX F e (insert x B) y:=by
   let J:Pol F e (insert r B)+t x•n4 F (insert e B)=Pol F e (insert x B):=by
    apply h.unique (FB N (FB (g X) f)) (by grind);intro z Z;rw[Ma,MS,sm];change a z+t x*b z=aX F e (insert x B) z;rcases fN.1 Z with rfl|Z
    ·let O:a z=1:=h.ZM (FB (g i) f) (H r i) N (c r i);let o:b z=0:=(nK F s.le).2 _ (mI ..);rw[O,o,h.ZM (FB (g X) f) (H x X) N (c x X),mul_zero,aZ]
    let l:=(h.xZ (FB (g X) f) (H x X) N (c x X) (FB (g X) f Z)).2 Z;rw[l];rcases fN.1 Z with rfl|Y
    ·grind
    let m:a z=0:=(h.xZ (FB (g i) f) (H r i) N (c r i) (f Y)).2 (fO Y);let o:b z=0:=(nK F s.le).2 _ (fO Y);rw[m,o,mul_zero,aZ]
   let j:=cA (F y) J;rw[Ma,MS,sm] at j;exact j
  refine⟨a,t,?_,heq⟩;intro x X y Y k;let m:=heq x X y;rw[k,heq y Y] at m;let n:=(h.xZ (FB (g Y) f) (H y Y) N (c y Y) (g Y)).2 (mI ..);let p:=(h.xZ (FB (g X) f) (H x X) N (c x X) (g Y)).1 (m.s.t n);exact((fN.1 p).rr (FD.1 D Y)).s);let b:=e7 F (insert e (S∪T));let l (x)(X:x∈W):b x=0↔x∈T:=by unfold b;rw[h.zj (FB m f) ((fo c).t H) (u X)];simp[show x≠e by rintro rfl;exact ew X,FD.1 q.symm X]
 let i (x)(X:x∈W \ T):a x+t x*b x=0:=by rw[show a x+t x*b x=aX F e (insert x (S∪T)) x from p x X x];exact(h.xZ (FB (g X) f) ((fo (FD.1 D X)).t H) m (by grind) (g X)).2 (mI ..)
 let j (x)(X:x∈W \ T)(y)(Y:y∈T):a y+t x*b y=0:=by let K:=(fo (FD.1 D X)).t H;rw[show a y+t x*b y=aX F e (insert x (S∪T)) y from p x X y];exact(h.xZ (FB (g X) f) K m (by grind) (u (J Y))).2 (fO (Fr _ Y))
 let n:=pth (s9 C A) a b (λx X=>(l x (tD.1 X).1).not.2 (tD.1 X).2) t i L;rw[Qv (T:=T) (λx X=>eZ.2 ((l x (J X)).2 X)),Qv (T:=T) (λx X=>(l x (J X)).2 X),Scr sU nB r O o l,bc _ sU] at n;rw[insert_union];refine Eq.trans ?_ n;apply fc rfl;intro x X;rw[Qv (T:=T) (j x X)];rw[(funext (p x X))];rfl
end
end
end
section
variable{d:N0}{F:α->ow d}{e x y:α}
lemma zy A(f:α->α->B7)(h:∀x∈A,∀y∈A,x≠y->f x y=f y x):∑x∈A,∑y∈A.erase x,f x y=0:=by
 let H:∑p∈((A×ˢ A).filter λp=>p.1≠p.2),f p.1 p.2=0:=by
  refine sum_involution (λp _=>(p.2,p.1)) ?_ ?_ ?_ ?_
  ·grind
  ·grind
  ·grind
  ·simp
 rw[<-H];rw[sf,fP];apply fc rfl;intro x _;rw[<-sf];congr 1;grind
lemma evn(P:Bl C)(i:Ds A (bC C))(b:B∈C)(X:x∈B)(Y:y∈B)(g:T∈TN (C.erase B))(D:Ds S (A∪bC C))(s:#S+#C+1=d)(ne:x≠y):e8 F e S C A (insert x T) y=e8 F e S C A (insert y T) x:=by
 let c:Ds B (bC (C.erase B)):=by simp_all[Bl.rH]
 let f:=by let h:=TV c g X;rwa[ie b] at h
 let q:=(er.1 f).1;let a:y∉insert x T:=λk=>FD.1 c Y ((er.1 g).1 ((fN.1 k).rl ne.s));let H:y∉S:=FD.1 D.symm (Fr A (bS.2 ⟨B,b,Y⟩));let J:=insert y (S∪insert x T);let j:#J=d:=by unfold J;rw[fo (by grind),fD (D.mono_right (q.t sU)),Tv P f,s]
 let Z (z)(h:z∈J):z∉pos (A∪bC C) (aX F e J):=by simp[pos,AX,(nK F j.le).2 z h,mul_zero,lt_self_iff_false,and_false,oT]
 let E:insert x (S∪insert y T)=J:=by ext z;simp[J];tauto
 unfold e8;rw[E];let l:=pos (A∪bC C) (aX F e (insert y (S∪insert x T)));let m:=Z y (mI ..);let p:=Z x (fO (Fr _ (mI ..)));let e (a:F0 α)(H:a∈C):#(a∩insert y l)=#(a∩insert x l):=by
  rw[ru m,ru p];by_cases h:B=a
  ·subst a;simp[Y,X]
  let c:=FD.1 (P B b a H h);simp[c Y,c X]
 let n:=FD.1 i.symm;let s:#(A∩insert y l)=#(A∩insert x l):=by rw[ru m,ru p,iN (n (bS.2 ⟨B,b,Y⟩)),iN (n (bS.2 ⟨B,b,X⟩))]
 unfold jm s9;rw[s];congr 1;apply bj;apply AL;unfold b3;exact rL (λa=>rL λH=>by rw[e a H])
lemma XG(F:α->ow d) e (u:Bl C)(c:Ds A (bC C))(D:Ds S (A∪bC C))(J:#S+#C+1=d):∑T∈TN C,∑x∈bC C \ T,e8 F e S C A T x=0:=by
 let f:=e8 F e S C A;let l (T:F0 α):bC C \ T=C.biUnion λB=>B \ T:=by aesop
 let h (T:F0 α):∑x∈bC C \ T,f T x=∑B∈C,∑x∈B \ T,f T x:=by rw[l];exact sum_biUnion (λa c b j k=>(u a c b j k).mono fS fS)
 change ∑T∈TN C,∑x∈bC C \ T,f T x=_;simp_rw[h];rw[fT];apply Fz;intro B H;let q:Ds B _:=by apply Bl.rH (C:=C.erase B) (A:=B) _ (by simp);rw[ie H];exact u
 let i:=JZ q λT=>∑y∈B \ T,f T y;rw[ie H] at i;rw[i];apply Fz;intro T t;let g (x:α):B \ insert x T=B.erase x:=by ext y;simp[fN];let n:y∈B->y∉T:=λY K=>FD.1 q Y ((er.1 t).1 K);tauto
 simp_rw[g];exact zy B _ λx X y Y k=>evn u c H X Y t D J k
end
section
variable{d:N0}{F:α->ow d}{e:α}
lemma reg.cnt(h:reg F U)(u:S⊆U)(w:A∪bC C⊆U)(s:#S+#C+1=d)(D:Ds S (A∪bC C))(l:e∈U)(E:e∉S)(P:e∉A∪bC C)(q:Bl C)(b:Ds A (bC C))(o:Odd #A)(j:T∈TN C){x:α}(X:x∈A):e8 F e S C A T x=vS (insert A C) (e7 F (S∪insert x T)):=by
 let V:=insert x T;have m:=TV b j X;let H:V⊆A∪bC C:=by aesop
 let c:#(S∪V)=d:=by rw[fD (D.mono_right H)];unfold V;rw[fo (λk=>FD.1 b X ((er.1 j).1 k)),Tv q j,<-aa,s]
 let p:=uS u (H.t w);let f:e∉S∪V:=λk=>(fU.1 k).elim E (λv=>P (H v));let z:∀a∈bC (insert A C),a∈S∪V↔a∈V:=by rw[bI];exact λa b=>fU.t (or_iff_right (FD.1 D.symm b))
 let Q:x∉pos (A∪bC C) (aX F e (S∪V)):=by let i:=(h.xZ p c l f (w (Fu _ X))).2 (Fr S (mI ..:x∈V));simp[pos,i]
 let heq:insert x (S∪T)=S∪V:=by grind
 unfold e8;rw[heq,(let g:=pos (A∪bC C) (aX F e (S∪V));(by
  let e:b3 C (insert x g)↔b3 C g:=rL λa=>rL λh=>by let n:x∉a:=λk=>FD.1 b X (bS.2 ⟨a,h,k⟩);grind
  let H:b3 (insert A C) g↔2*#(A∩g)+1=#A/\b3 C g:=by simp[b3]
  grind[jm,s9,B6]:jm (s9 C A) g x=B6 (b3 (insert A C) g)))];exact(bc _ (by simp)).t (h.SCL p c l f (by rw[bI];exact w) m z)
lemma reg.pY(h:reg F U)(L:S⊆U)(u:bC C⊆U)(J:#S+#C=d)(D:Ds S (bC C))(g:e∈U)(en:e∉S)(ew:e∉bC C)(M:Bl C)(o:∀A∈C,Odd #A):(∑T∈TN C,vS C (e7 F (S∪T)))=1:=by induction C using iO generalizing e S with
 |empty=>simp[(by ext S;simp[bC]:TN (∅:F0 (F0 α))={∅}),vS,B6,b3]|@insert A C hn ih=>
  rw[bI] at u D ew;rw[fo hn,<-aa] at J;let f:=M.rH hn;let H:Bl C:=λa H b c=>M a ((ib A C) H) b ((ib A C) c);let c:=o A (mI ..);let⟨k,K⟩:=c;let⟨x,X⟩:=fC.1 (show 0<#A by omega);rw[(let j:=g;let l:=o A (mI ..);show(∑T∈TN (insert A C),vS (insert A C) _)=∑T∈TN C,vS C _ by
   rw[JZ f];let g:=e8 F e S C A;let b (T)(t:T∈TN C):vS C (e7 F (insert e S∪T))=(∑x∈A,g T x)+∑x∈bC C \ T,g T x:=by
    rw[<-h.lns L u J D j en ew H f l t];let s:(A∪bC C) \ T=A∪(bC C \ T):=by ext x;simp[fU];let n:x∈A->x∉T:=λk m=>FD.1 f k ((er.1 t).1 m);tauto
    rw[s,sum_union (f.mono_right fS)]
   rw[fc rfl b,Fd,show(∑T∈TN C,∑x∈bC C \ T,g T x)=0 from XG F e H f D J,aZ];exact fc rfl λT t=>fc rfl λx X=>(h.cnt L u J D j en ew H f l t X).s)];apply ih (FB g L) (sU.t u) _ _ (u (Fu _ X))
  ·simp[show x≠e by rintro rfl;exact ew (Fu _ X),FD.1 D.symm (Fu (bC C) X)]
  ·exact FD.1 f X
  ·exact H
  ·grind
  ·rw[fo en];omega
  ·exact FD.2 λy Y b=>(fN.1 Y).elim (λk=>ew (Fr _ (k ▸ b))) (λk=>FD.1 D k (Fr _ b))
def BS(C:F0 (F0 α))(w:α->R0):=∀A∈C,2*#(A.filter λx=>0<w x)<=#A/\2*#(A.filter λx=>w x<0)<=#A
lemma A3(W:F0 (V0 d))(h:∀w∈W,w≠0)(R:ow d) ε (u:0<ε):∃L:ow d,(∀w∈W,L w≠0)/\∀v:V0 d,‖v‖=1->|L v-R v|<=ε:=by induction W using iO generalizing ε with
 |empty=>exact⟨R,by grind⟩
 |@insert w W hw ih=>
  let⟨L,l,f⟩:=ih (λz Z=>h _ (fO Z)) (ε/2) (Hp u);let⟨i,T⟩:=uc.1 (h w (mI ..));change w i≠0 at T;let⟨t,b,n⟩:=(Set.Ioo_infinite (Hp u)).exists_notMem_finset ((insert w W).image λx=>-L x/x i);let⟨H,a⟩:=b;refine⟨L+t•LinearMap.proj i,?_,?_⟩
  ·intro z Z c;let g:L z+t*z i=0:=c;by_cases k:z i=0
   ·grind
   apply n;exact Fi.2 ⟨z,Z,(De k).2 (by grind)⟩
  intro v S;let K:=by simpa[S] using norm_le_pi_norm v i
  change|L v+t*v i-R v|<=ε;let j:|t*v i|<=ε/2:=by rw[ab,aO H];exact(mF H.le K).t a.le
  rw[add_sub_right_comm];exact(abs_add_le ..).t (by linarith[f v S])
lemma G4(F:α->ow d) U ε(u:0<ε):∃G:α->ow d,reg G U/\∀x∈U,∀v:V0 d,‖v‖=1->|G x v-F x v|<=ε:=by induction U using iO with
 |empty=>refine⟨F,?_,by simp⟩;intro T h _ g;exact⟨0,λ_ X=>(tp _ (h X)).elim⟩
 |@insert x U X ih=>
  let⟨G,t,hc⟩:=ih;let H:=U.powerset.filter λT=>#T<=d;let c (T)(h:T∈H):#T<=d:=(Fm.1 h).2;let⟨L,f,l⟩:=A3 (H.image (n4 G)) (by intro w s;obtain⟨T,h,rfl⟩:=Fi.1 s;exact(nK _ (c T h)).1) (F x) ε u;let J (z:α):=if z=x then L else G z;refine⟨J,?_,?_⟩
  ·intro S j K g;let b:S.erase x⊆U:=λz Z=>(fN.1 (j (oe Z))).rl (fE.1 Z).1;let⟨v,A⟩:=t _ b ((ic ..).t K) g;by_cases B:x∈S
   ·let w:=n4 G (S.erase x);refine⟨v+((g x-L v)/L w)•w,λy Y=>?_⟩;rw[Ma,MS,sm];by_cases k:y=x
    ·grind
    let a:=fE.2 ⟨k,Y⟩;let s:G y w=0:=(nK G (c _ (by grind))).2 y a;simp[J,k,A _ a,s]
   refine⟨v,λy Y=>?_⟩;let n:y≠x:=λk=>B (k ▸ Y);simpa[J,n] using A y (fE.2 ⟨n,Y⟩)
  ·grind
end
end SK
end
section
open Topology
namespace SK
variable{α:Type*}{A B S T U:F0 α}{C:F0 (F0 α)}{d:N0}{F:α->ow d}{e:α}
lemma XQ w(g:N0->α->R0)(h:∀n,BS C (g n))(t:∀x∈bC C,fL (λn=>g n x) FT (𝓝 (w x))):BS C w:=by
 intro A a;let c:∀ᶠ n in FT,∀x∈A,(0<w x->0<g n x)/\(w x<0->g n x<0):=by
  refine(Finset.eventually_all _).2 ?_;intro x X;let q:=t x (bS.2 ⟨A,a,X⟩);rcases lC 0 (w x) with k|k|k
  ·exact(q.e (eventually_gt_nhds k)).m λ_ e=>⟨λ_=>e,λf=>(k.ng f.le).elim⟩
  ·simp_all
  ·exact(q.e (eventually_lt_nhds k)).m λ_ e=>⟨λf=>(k.ng f.le).elim,λ_=>e⟩
 let⟨n,b⟩:=c.exists;let H:=h n A a;exact⟨lT (Nm 2 (Fc λx X=>Fm.2 ⟨(Fm.1 X).1,(b x (Fm.1 X).1).1 (Fm.1 X).2⟩)) H.1,lT (Nm 2 (Fc λx X=>Fm.2 ⟨(Fm.1 X).1,(b x (Fm.1 X).1).2 (Fm.1 X).2⟩)) H.2⟩
lemma ODD[Infinite α](F:α->ow d)(L:#C=d)(M:Bl C)(o:∀A∈C,Odd #A):∃v:V0 d,v≠0/\BS C (λx=>F x v):=by
 let⟨e,j⟩:=(bC C).exists_notMem;let U:=insert e (bC C);let ε (n:N0):=1/((n:R0)+1);choose G hg k using λn=>G4 F U (ε n) (by bound);choose u hu i using λn=>(let m:=G n;let p:=ib _ _;show ∃v:V0 d,v≠0/\BS C (λx=>m x v) by
  let q:=(hg n).pY (eS _) p (by grind) (by simp) (mI ..) (by simp) j M o;simp at q;let X:∃T∈TN C,b3 C (pos (bC C) (e7 m T)):=by
   by_contra! o;let k:∑T∈TN C,vS C (e7 m T)=0:=Fz λT b=>by simp[vS,B6,o T b]
   exact zn (k.s.t q)
  let⟨T,b,i⟩:=X;let D:=(Tv M b).t L;refine⟨n4 m T,(nK m D.le).1,λA c=>?_⟩;let S:=i A c;let a:A⊆bC C:=λx f=>bS.2 ⟨A,c,f⟩;let z:=pj a (w:=e7 m T) (T:=T) λx f=>(hg n).zj ((er.1 b).1.t p) D (p (a f));rw[(er.1 b).2 A c,PO a,PO a] at z;simp[e7] at z;rw[PO a] at S;unfold e7 at S;let H:=z.t S.s;let E:=S.le;let le:=lT (NC _) E;refine⟨le,?_⟩;let s:=Nat.add_right_cancel H;rw[tM] at s;let g:=Nat.add_left_cancel s;exact lT (Nm 2 g.le) le);let v (n:N0):=‖u n‖⁻¹•u n;let S (n):0<‖u n‖:=nI.2 (hu n);let J (n):‖v n‖=1:=by rw[show v n=_ from rfl,norm_smul,Re,aO (Ip.2 (S n)),iC (S n).ne']
 let a (n):BS C (λx=>G n x (v n)):=by
  intro A g;let K (t:R0):‖u n‖⁻¹*t<0↔t<0:=by simpa using(mh (Ip.2 (S n)):‖u n‖⁻¹*t<‖u n‖⁻¹*0↔t<0)
  simpa[v,sm,Mf (Ip.2 (S n)),K] using i n A g
 let⟨z,Z,I,f,b⟩:=(isCompact_sphere (0:V0 d) 1).tendsto_subseq (x:=v) (λn=>by aesop);refine⟨z,(by aesop),XQ _ _ (λn=>a (I n)) ?_⟩;intro x X;let h:fL (λn=>G (I n) x (v (I n))-F x (v (I n))) FT (𝓝 0):=by rw[tendsto_iff_norm_sub_tendsto_zero];let l:fL ε FT (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat;refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (l.cp f.tendsto_atTop) (λn=>nN _) ?_;intro n;simpa using k (I n) x (fO X) (v (I n)) (J _)
 simpa using h.add (((F x).continuous_of_finiteDimensional.tendsto z).cp b)
def pad(A:F0 α):F0 (α ⊕ F0 α):=if Odd #A then A.image .inl else insert (.inr A) (A.image .inl)
@[simp] lemma PZ{x}:Sum.inl x∈pad A↔x∈A:=by grind[pad]
lemma zC(A:F0 α):Odd #(pad A)/\#(pad A)<=#A+1:=by let h:#(A.image (@Sum.inl α (F0 α)))=#A:=FI A Sum.inl_injective;grind[pad]
lemma XM[Infinite α](F:α->ow d)(j:#C=d)(u:Bl C):∃v:V0 d,v≠0/\BS C (λx=>F x v):=by
 let G:α ⊕ F0 α->ow d:=Sum.elim F (λ_=>0);let g:Bl (C.image pad):=by
  intro X a Y b y;obtain⟨A,c,rfl⟩:=Fi.1 a;obtain⟨B,f,rfl⟩:=Fi.1 b;refine FD.2 ?_;rintro(x|Z) a b
  ·exact FD.1 (u A c B f (ne_of_apply_ne pad y)) (PZ.1 a) (PZ.1 b)
  grind[pad]
 let o:∀X∈C.image pad,Odd #X:=by simp[zC]
 let⟨v,T,f⟩:=ODD G ((FI _ (by intro X Y e;ext x;rw[<-PZ,e,PZ])).t j) g o;refine⟨v,T,λA c=>?_⟩;let h:=f _ (FM pad c);let l (P:α ⊕ F0 α->Prop)[DecidablePred P](k:2*#((pad A).filter P)<=#(pad A)):2*#(A.filter λx=>P (.inl x))<=#A:=by
  let H:=(Nm 2 (by rw[<-FI _ (@Sum.inl_injective α (F0 α))];apply Fc;intro z Z;obtain⟨x,h,rfl⟩:=Fi.1 Z;exact Fm.2 ⟨PZ.2 (Fm.1 h).1,(Fm.1 h).2⟩:#(A.filter λx=>P (.inl x))<=#((pad A).filter P))).t k;by_cases t:Odd #A
  ·simpa[pad,ip t,FI _ (@Sum.inl_injective α (F0 α))] using H
  have:=H.t (zC A).2;rw[oI] at t;omega
 exact⟨l _ h.1,l _ h.2⟩
end SK
end
section
open MvPolynomial
namespace GK
section
abbrev V:=Fin 3->R0
abbrev P2:=MvPolynomial (Fin 3) R0
abbrev uK:=Polynomial R0
def d(v:V):Derivation R0 P2 P2:=MvPolynomial.mkDerivation R0 (λi=>C (v i))
@[simp] theorem d_X v i:d v (X i)=C (v i):=MvPolynomial.mkDerivation_X ..
@[simp] theorem d_C v r:d v (C r)=0:=(d v).map_algebraMap r
lemma D5 v p q:d v (p*q)=d v p*q+p*d v q:=by grind[Derivation.leibniz,sm]
@[simp] theorem dnt v(n:N0):d v n=0:=by simp_all
lemma wa v w p:d v (d w p)=d w (d v p):=by induction p using MP with
 |C a=>simp|add p q hp hq=>grind|mul_X p i hp=>simp[Ma,d_C,hp];ring
lemma D7 v w p:d (v+w) p=d v p+d w p:=by induction p using MP with
 |C a=>simp|add p q hp hq=>grind|mul_X p i hp=>simp[hp,Ma];ring
lemma dJ a v p:d (a•v) p=C a*d v p:=by induction p using MP with
 |C r=>simp|add p q hp hq=>grind|mul_X p i hp=>simp[hp,sm];ring
inductive B0:P2->N0->Prop|c2 (a:R0):B0 (C a) 0|c6 (i:Fin 3):B0 (X i) 1|add{p q:P2}{k:N0}:B0 p k->B0 q k->B0 (p+q) k|mul {p q:P2}{k l:N0}:B0 p k->B0 q l->B0 (p*q) (k+l)|mono {p:P2}{k l:N0}:B0 p k->k<=l->B0 p l
variable{p q:P2}{k l:N0}
lemma B0.zero k:B0 0 k:=by simpa using(B0.c2 0).mono (Nz k)
lemma B0.s5(P:B0 p k) a:B0 (C a*p) k:=by simpa using(B0.c2 a).mul P
lemma B0.N6(P:B0 p k)(n:N0):B0 ((n:P2)*p) k:=by simpa using P.s5 (n:R0)
lemma B0.neg(P:B0 p k):B0 (-p) k:=by simpa using P.s5 (-1)
lemma B0.sub(P:B0 p k)(h:B0 q k):B0 (p-q) k:=sa p q▸P.add h.neg
abbrev B0.zd(j:B0 p 0):=by suffices ∀{q:P2}{k:N0},B0 q k->k=0->∃a:R0,q=C a from this j rfl;intro q k h;induction h with
 |c2 a=>exact λ_=>⟨a,rfl⟩
 |c6 i=>simp|add _ _ c d=>intro e;obtain⟨a,rfl⟩:=c e;obtain⟨b,rfl⟩:=d e;exact⟨a+b,(Ma ..).s⟩
 |mul _ _ c d=>intro e;obtain⟨a,rfl⟩:=c (by omega);obtain⟨b,rfl⟩:=d (by omega);exact⟨a*b,(mM ..).s⟩
 |mono _ _ h=>exact λ_=>h (by omega)
lemma B0.drv v (j:B0 p k):B0 (d v p) (k-1):=by induction j with
 |c2 a=>rw[d_C];exact .zero _
 |c6 i=>rw[d_X];exact .c2 _
 |add _ _ c e=>rw[Ma];exact c.add e
 |@mul p q k l j hq c e=>
  rw[D5];apply B0.add
  ·by_cases T:k=0
   ·subst k;obtain⟨a,rfl⟩:=j.zd;rw[d_C,zero_mul];exact .zero _
   exact(c.mul hq).mono (by omega)
  ·by_cases T:l=0
   ·subst l;obtain⟨a,rfl⟩:=hq.zd;rw[d_C,mul_zero];exact .zero _
   exact(j.mul e).mono (by omega)
 |mono _ _ h=>exact h.mono (by omega)
lemma B0.d2(P:B0 p k) v:B0 (d v p) k:=(P.drv _).mono (NB ..)
def aG(o v:V):P2→ₐ[R0] uK:=MV (λi=>Polynomial.C (o i)+Polynomial.X*Polynomial.C (v i))
@[simp] theorem aln o v i:aG o v (X i)=Polynomial.C (o i)+Polynomial.X*Polynomial.C (v i):=MvPolynomial.aeval_X ..
@[simp] theorem VC o v a:aG o v (C a)=Polynomial.C a:=MvPolynomial.aeval_C ..
lemma B0.Ug(P:B0 p k) o v:(aG o v p).natDegree<=k:=by induction P with
 |c2 a=>simp|c6 i=>rw[aln];exact Pn (by simp) (PN.trans (by simp))
 |add _ _ c d=>rw[Ma];exact Pn c d
 |mul _ _ c d=>grind[PN.trans (Na c d)]
 |mono _ h h'=>grind
lemma Ev o v p t:(aG o v p).eval t=eval (o+t•v) p:=by induction p using MP with
 |C a=>simp|add p q hp hq=>simp[hp,hq]|mul_X p i hp=>simp;grind
lemma Zl o v p:aG o v (d v p)=Pd (aG o v p):=by induction p using MP with
 |C a=>simp|add p q hp hq=>simp[hp,hq]|mul_X p i hp=>simp[hp];ring
lemma AZ{o v}:aG o v p=0↔∀t:R0,eval (o+t•v) p=0:=by simp[<-Ev];exact⟨λh t=>by rw[h];simp,λh=>Polynomial.funext (λt=>by aesop)⟩
lemma zD{o v}(h:aG o v p=0):aG o v (d v p)=0:=by rw[Zl,h,mz]
lemma EA{o v}(h:aG o v p=0):eval o p=0:=by simpa using AZ.1 h 0
lemma AG{o v}(h:aG o v p=0)(t:R0):aG (o+t•v) v p=0:=AZ.2 λu=>by rw[aa,<-AS];exact AZ.1 h _
lemma gv{o v}(h:aG o v p=0)(a:R0):aG o (a•v) p=0:=by grind[AZ.2,SS,AZ.1]
end
section
structure cH where
 F:P2
 vQ:V
namespace cH
variable(J:cH)
def H:=d J.vQ J.F
def Tg v p:=J.H*d v p-d v J.F*d J.vQ p
def step v(k:N0) p:=J.H*J.Tg v p-(k:P2)*J.Tg v J.H*p
lemma Tng v p q:J.Tg v (p-q)=J.Tg v p-J.Tg v q:=by simp[Tg];ring
lemma tng v p q:J.Tg v (p*q)=J.Tg v p*q+p*J.Tg v q:=by simp[Tg];ring
lemma Tan v(k:N0):J.Tg v k=0:=by simp[Tg]
lemma VN v w p:J.H*(J.Tg v (J.Tg w p)-J.Tg w (J.Tg v p))=J.Tg v J.H*J.Tg w p-J.Tg w J.H*J.Tg v p:=by simp[Tg,H,wa w v,wa J.vQ v,wa J.vQ w];ring
lemma Om v w k p:J.step v (k+2) (J.step w k p)=J.step w (k+2) (J.step v k p):=by simp[step,Tng,tng,Tan,tC,NN];linear_combination J.H*J.VN v w p-(k:P2)*p*J.VN v w J.H
lemma Wp v k p q:J.step v k (p+q)=J.step v k p+J.step v k q:=by grind[step,Tg]
lemma STP v k p q:J.step v k (p-q)=J.step v k p-J.step v k q:=by simp[step,Tng];ring
lemma stp v k l p q:J.step v (k+l) (p*q)=J.step v k p*q+p*J.step v l q:=by simp[step,tng];ring
lemma STE v k(n:N0) p:J.step v k ((n:P2)*p)=(n:P2)*J.step v k p:=by simp[step,Tg,dnt];ring
lemma Ei v w k p:J.step (v+w) k p=J.step v k p+J.step w k p:=by simp[step,Tg,D7];ring
lemma Sx v a k p:J.step (a•v) k p=C a*J.step v k p:=by simp[step,Tg,dJ];ring
lemma vt k p:J.step J.vQ k p=0:=by simp only[step,Tg,H];ring
def f0 v:=-d v J.F
def snd v w:=J.step v 1 (J.f0 w)
def th u v w:=J.step u 3 (J.snd v w)
lemma XJ v w:J.snd v w=J.snd w v:=by simp[snd,step,f0,Tg,H,mg,cO,wa w v,wa J.vQ v,wa J.vQ w];ring
lemma TS u v w:J.th u v w=J.th v u w:=J.Om u v 1 _
lemma TD u v w:J.th u v w=J.th u w v:=by rw[th,J.XJ v w];rfl
variable{D k:N0}{p:P2}{o u v:V}
lemma Hb(h:B0 J.F D):B0 J.H D:=h.d2 _
lemma JU(h:B0 J.F D)(v:V)(P:B0 p k):B0 (J.Tg v p) (D+k):=((J.Hb h).mul (P.d2 v)).sub ((h.d2 v).mul (P.d2 _))
lemma Bb(h:B0 J.F D) v (j:B0 p (k*D)):B0 (J.step v k p) ((k+2)*D):=by
 apply B0.sub
 ·exact((J.Hb h).mul (J.JU h v j)).mono (by grind)
 ·exact(((J.JU h v (J.Hb h)).N6 k).mul j).mono (by grind)
lemma db(h:B0 J.F D) v w:B0 (J.snd v w) (3*D):=J.Bb h v (by rw[oM];exact(h.d2 w).neg)
lemma Tb(h:B0 J.F D) u v w:B0 (J.th u v w) (5*D):=J.Bb h u (J.db h v w)
lemma Bv:J.f0 J.vQ=-J.H:=rfl
lemma Kr u v:J.f0 (u+v)=J.f0 u+J.f0 v:=by simp[f0,D7];ring
lemma Ai u a:J.f0 (a•u)=C a*J.f0 u:=by simp only[f0,dJ];ring
lemma snd_add u v w:J.snd (u+v) w=J.snd u w+J.snd v w:=J.Ei ..
lemma Ya u w a:J.snd (a•u) w=C a*J.snd u w:=J.Sx ..
lemma JJ w:J.snd J.vQ w=0:=J.vt ..
lemma Tz u v w x:J.th (u+v) w x=J.th u w x+J.th v w x:=J.Ei ..
lemma TI u w x a:J.th (a•u) w x=C a*J.th u w x:=J.Sx ..
lemma tZ v w:J.th J.vQ v w=0:=J.vt ..
lemma oq(h:aG o v J.F=0) k p:aG o v (J.step v k p)=(aG o v J.H)^2*Pd (aG o v p)-(k:uK)*aG o v J.H*Pd (aG o v J.H)*aG o v p:=by simp[step,Tg,mM,Mn,zD h,Zl];ring
lemma AP(h:aG o v J.F=0) k(j:aG o v p=0):aG o v (J.step v k p)=0:=by grind[J.oq]
lemma AO(h:aG o v J.F=0):aG o v (J.f0 v)=0:=by rw[f0,mg,zD h,gZ]
lemma a5(h:aG o v J.F=0):aG o v (J.snd v v)=0:=J.AP h 1 (J.AO h)
lemma Ah(h:aG o v J.F=0):aG o v (J.th v v v)=0:=J.AP h 3 (J.a5 h)
end cH
def SW u v w:=∀x:V,∃a b c:R0,x=a•u+b•v+c•w
def WC F x v w:=aG x w F=0/\∀a:R0,w≠a•v
def uY F D o v:=aG o v F=0/\∀p:P2,B0 p (12*D)->(∀(t:R0)(w:V),WC F (o+t•v) v w->eval (o+t•v) p=0)->aG o v p=0
namespace cH
variable(J:cH)
def qx v w:=4*(J.th v v v*J.snd v w*J.snd v w)-6*(J.snd v v*J.th w v v*J.snd v w)+3*(J.snd v v*J.snd v v*J.th w w v)
lemma flx{D}(h:B0 J.F D) v w:B0 (J.qx v w) (11*D):=.add (.sub (by simpa using((((J.Tb h v v v).mul (J.db h v w)).mul (J.db h v w)).N6 4).mono (by omega)) (by simpa using((((J.db h v v).mul (J.Tb h w v v)).mul (J.db h v w)).N6 6).mono (by omega))) (by simpa using((((J.db h v v).mul (J.db h v v)).mul (J.Tb h w w v)).N6 3).mono (by omega))
lemma SND v w (a b c:R0):J.snd (a•v+b•w+c•J.vQ) (a•v+b•w+c•J.vQ)=C a^2*J.snd v v+2*C a*C b*J.snd v w+C b^2*J.snd w w:=by simp[snd_add,Ya];rw[J.XJ v (_+_),J.XJ w (_+_)];simp[snd_add,Ya,JJ,J.XJ w v];ring
lemma xO{D}(f:B0 J.F D){o v w:V}(s:SW v w J.vQ)(a:eval o J.H≠0)(b:uY J.F D o w):aG o w (J.qx v w)=0:=by
 let e:=by
  refine b.2 _ (((J.Hb f).mul (J.flx f v w)).mono (by omega)) ?_;intro t z Z;rw[mM];by_cases h:eval (o+t•w) J.H=0
  ·grind
  rw[(let x:=o+t•w;let W:=AG b.1 t;show eval x (J.qx v w)=0 by
   let⟨a,b,c,e⟩:=s z;let⟨d,f⟩:=Z;let A:a≠0:=by rintro rfl;let H:=EA (J.AO d);rw[e,zS,za,J.Kr,J.Ai,J.Ai,J.Bv,Ma,mM,mM,mg,eval_C,eval_C,EA (J.AO W),mul_zero,za] at H;exact f b (by aesop)
   let p:=EA (J.a5 d);let h:=EA (J.Ah d);rw[e,J.SND] at p;rw[e,(λv w a b c=>(by
    simp[Tz,TI];rw[J.TS v (_+_),J.TS w (_+_)];simp[Tz,TI,tZ];let h (u z:V):J.th u z (a•v+b•w+c•J.vQ)=C a*J.th v u z+C b*J.th w u z:=by rw[J.TD u z _,J.TS u (_+_)];simp only[Tz,TI,tZ];ring
    simp[h,J.TS v w,J.TD w v w,J.TD v v w];ring:J.th (a•v+b•w+c•J.vQ) (a•v+b•w+c•J.vQ) (a•v+b•w+c•J.vQ)=C a^3*J.th v v v+3*C a^2*C b*J.th w v v+3*C a*C b^2*J.th w w v+C b^3*J.th w w w))] at h;simp[mM,MN,EA (J.a5 W),EA (J.Ah W),mul_zero,aZ] at p h;let g:a*eval x (J.snd v v)+2*b*eval x (J.snd v w)=0:=by grind
   let i:a^2*eval x (J.th v v v)+3*a*b*eval x (J.th w v v)+3*b^2*eval x (J.th w w v)=0:=by grind
   simp[qx,mS,MN];apply mc (pn 2 A);linear_combination 4*(eval x (J.snd v w))^2*i+(-6*a*eval x (J.th w v v)*eval x (J.snd v w)+3*(a*eval x (J.snd v v)-2*b*eval x (J.snd v w))*eval x (J.th w w v))*g),mul_zero]
 rw[mM] at e;exact(me.1 e).rl (λh=>a (EA h))
end cH
namespace cH
variable(J:cH)
lemma ON{x:V} w {p:P2} k l q (h:eval x p=0):eval x (J.step w (k+l) (p*q))=eval x (J.step w k p)*eval x q:=by grind[J.stp]
lemma twt{x:V} w{p:P2} k l q (h:eval x p=0)(H:eval x (J.step w k p)=0):eval x (J.step w (k+l+2) (J.step w (k+l) (p*q)))=eval x (J.step w (k+2) (J.step w k p))*eval x q:=by
 rw[J.stp,J.Wp,Ma];conv_lhs=>lhs;rw[show k+l+2=k+2+l by omega,J.ON w (k+2) l q H]
 rw[show k+l+2=k+(l+2) by omega,J.ON w k (l+2) _ h,H];ring
lemma Stp w k(n:N0)[n.AtLeastTwo] p:J.step w k ((ofNat(n):P2)*p)=(ofNat(n):P2)*J.step w k p:=by simpa using J.STE w k (ofNat(n):N0) p
lemma xb v w:J.qx v w=4*(J.th v v v*(J.snd v w*J.snd v w))-6*(J.snd v v*(J.th w v v*J.snd v w))+3*(J.snd v v*(J.snd v v*J.th w w v)):=by simp[qx,ma]
lemma xF{o v w}(p:aG o v J.F=0)(W:aG o w J.F=0)(e:aG o w (J.qx v w)=0)(n:eval o (J.snd v w)≠0):2*eval o (J.step w 5 (J.th v v v))*eval o (J.snd v w)=3*(eval o (J.th w v v))^2:=by let h:=EA (J.AP W 11 e);let H:=EA (J.a5 p);simp[J.xb,J.Wp,J.STP,J.Stp,Ma,mS,mM,MN] at h;rw[J.ON w 5 6 _ (EA (J.Ah p)),J.ON w 3 8 _ H,J.ON w 3 8 _ H] at h;simp[H,show J.step w 3 _=J.th w v v from rfl] at h;apply mc (mn (show(2:R0)≠0 by simp) n);linear_combination h
lemma kO{o v w}(p:aG o v J.F=0)(W:aG o w J.F=0)(e:aG o w (J.qx v w)=0)(n:eval o (J.snd v w)≠0)(h:eval o (J.th w v v)=0):eval o (J.step w 7 (J.step w 5 (J.th v v v)))=0:=by
 let a:=EA (J.AP W 13 (J.AP W 11 e));let b:=EA (J.a5 p);let c:=EA (J.Ah p);let d:=by let H:=J.xF p W e n;rw[h,zP (by simp),mul_zero] at H;exact(me.1 ((me.1 H).rr n)).rl (by simp)
 simp[J.xb,J.Wp,J.STP,J.Stp,Ma,mS,mM,MN] at a;rw[J.twt w 5 6 _ c d,J.twt w 3 8 _ b h,J.twt w 3 8 _ b h] at a;grind
def wz v u:=2*(J.step v 5 (J.th v v u)*J.snd v u)-3*(J.th v v u*J.th v v u)
def ben v u:=J.step v 7 (J.step v 5 (J.th v u u))
lemma uW w v u:J.step w 5 (J.th v v u)=J.step v 5 (J.th v w u):=by rw[th,J.Om w v 3,J.TS v w u];rfl
abbrev Qu u v:=show J.step u 5 _=_ by rw[J.uW,J.TD v u v]
variable{o v w u:V}{a b:R0}
lemma xS(V:aG o v J.F=0)(e:w=u+a•v+b•J.vQ):eval o (J.snd v w)=eval o (J.snd v u):=by rw[J.XJ v w,e];simp[snd_add,Ya,JJ,Ma,mM,EA (J.a5 V),J.XJ u v,mul_zero,aZ]
lemma xh(V:aG o v J.F=0)(e:w=u+a•v+b•J.vQ):eval o (J.th w v v)=eval o (J.th v v u):=by rw[e];simp[Tz,TI,tZ,mM,EA (J.Ah V),J.TS u v,J.TD v u v,mul_zero,aZ]
lemma xA(V:aG o v J.F=0)(e:w=u+a•v+b•J.vQ):eval o (J.step w 5 (J.th v v v))=eval o (J.step v 5 (J.th v v u)):=by rw[e];simp[Ei,Sx,vt,Ma,mM,EA (J.AP V 5 (J.Ah V)),J.Qu u v,mul_zero,aZ]
lemma xV(V:aG o v J.F=0)(e:w=u+a•v+b•J.vQ)(t:aG o v (J.th v v u)=0):eval o (J.step w 7 (J.step w 5 (J.th v v v)))=eval o (J.ben v u):=by
 let c:=J.AP V 5 (J.Ah V);let h:eval o (J.step v 7 (J.step u 5 (J.th v v v)))=0:=by rw[J.Qu];exact EA (J.AP V 7 (J.AP V 5 t))
 let H:eval o (J.step u 7 _)=0:=by rw[J.Om u v 5];exact h
 rw[e];simp[Ei,Sx,vt,Wp,(λv k a p=>(by simp[step,Tg,d_C];ring:J.step v k (C a*p)=C a*J.step v k p)),Ma,mM,EA (J.AP V 7 c),h,H,(by rw[J.Qu,J.Om u v 5,J.uW];rfl:J.step u 7 (J.step u 5 (J.th v v v))=J.ben v u),mul_zero,aZ]
end cH
end
end GK
end
section
open Polynomial
namespace GK
variable{p q H:uK}
lemma Kn(d:q≠0)(e:Pd p*q-p*Pd q=0):∃c:R0,p=C c*q:=by
 let g:=gcd p q;let u:=p/g;let v:=q/g;let T:g≠0:=gcd_ne_zero_of_right d;let b:g*u=p:=EuclideanDomain.mul_div_cancel' T (gcd_dvd_left p q);let a:g*v=q:=EuclideanDomain.mul_div_cancel' T (gcd_dvd_right p q);let m:IsCoprime u v:=isCoprime_div_gcd_div_gcd d;let t:u.wronskian v=0:=by rw[<-b,<-a,PM,PM] at e;unfold Polynomial.wronskian;apply mc (pn 2 T);linear_combination-e
 let⟨S,s⟩:=m.wronskian_eq_zero_iff.1 t;let f:=PC S;let V:=PC s;let n:v.coeff 0≠0:=by grind
 refine⟨u.coeff 0/v.coeff 0,?_⟩;rw[<-b,<-a];conv_lhs=>rw[f]
 conv_rhs=>rhs;rw[V]
 rw[Ml,<-mM,dm _ n]
def dd(H:uK)(k:N0)(p:uK):uK:=H^2*Pd p-(k:uK)*H*Pd H*p
lemma Dds H k p q:dd H k (p-q)=dd H k p-dd H k q:=by simp[dd];ring
lemma XA H k p:dd H k (p*H^k)=Pd p*H^(k+2):=by cases k with
 |zero=>simp[dd,mC]|succ k=>rw[dd,PM,derivative_pow,tB,Mn,ps H k];ring
lemma DA(a:H≠0){k}(e:dd H k p=0):∃c:R0,p=C c*H^k:=by apply Kn (pn k a);apply mc (pn 2 a);let h:=XA H k 1;grind[dd,derivative_one]
lemma DQ(h:H≠0){k}(e:dd H (k+2) (dd H k p)=0):∃a b:R0,p=(C a*X+C b)*H^k:=by let⟨a,A⟩:=DA h e;grind[DA h (show dd H k (p-C a*X*H^k)=0 by rw[Dds,A,XA,derivative_C_mul,derivative_X];ring)]
lemma qI(h:H≠0){k}(e:dd H (k+2+2) (dd H (k+2) (dd H k p))=0):∃a b c:R0,p=(C a*X^2+C b*X+C c)*H^k:=by
 let⟨a,b,A⟩:=DQ h e;let Q:=C (a/2)*X^2+C b*X;let d:Pd Q=C a*X+C b:=by
  let T:(2:uK)*C (a/2)=C a:=by rw[<-MN C 2,<-mM];grind
  simp[Q,derivative_C_mul,derivative_X,rS,po,NN,MN];grind
 let⟨c,T⟩:=DA h (show dd H k (p-Q*H^k)=0 by rw[Dds,A,XA,d,sS]);grind
lemma ddr{u v}(V:v≠0)(h:dd H 3 u=v)(e:2*dd H 5 v*u=3*v^2):∃a:R0,(X-C a)*v+2*u*H^2=0:=by
 let R:=X*v+2*u*H^2;let w:Pd R*v-R*Pd v=0:=by simp[R,Ma,derivative_pow,rS,po,NN,MN,derivative_ofNat];grind[dd]
 let⟨a,A⟩:=Kn V w;grind
lemma ddX H p k(a:R0):dd H k ((X-C a)*p)=(X-C a)*dd H k p+H^2*p:=by rw[dd,PM,mS,derivative_X,derivative_C,dd];ring
lemma dds(d:H≠0)(f:dd H 1 p≠0)(g:2*dd H 5 (dd H 3 (dd H 1 p))*dd H 1 p=3*(dd H 3 (dd H 1 p))^2):∃a b c e:R0,a*e-b*c≠0/\C e*p-C b*H=X*(C a*H-C c*p)/\C a*H-C c*p≠0:=by
 by_cases q:dd H 3 (dd H 1 p)=0
 ·let⟨a,b,P⟩:=DQ d (k:=1) q;rw[po] at P;let A:a≠0:=by intro h;subst a;simp[zero_mul] at P;exact f (by rw[P,dd,derivative_C_mul,cO];ring)
  refine⟨a,b,0,1,by simpa,?_,?_⟩
  ·rw[P,MA,mz];ring
  ·simpa[zero_mul] using mn (C_ne_zero.2 A) d
 let⟨r,i⟩:=ddr q rfl g;let z:dd H 3 (dd H 1 ((X-C r)*p))=0:=by
  rw[ddX,show 3=1+2 by simp];let D (a b:uK):dd H (1+2) (a+b)=dd H (1+2) a+dd H (1+2) b:=by simp[dd];ring
  rw[D,ddX,(λH p k=>(by simp[dd,derivative_pow,po,MN,tC,NN];ring:dd H (k+2) (H^2*p)=H^2*dd H k p))];linear_combination i
 let⟨a,b,P⟩:=DQ d (k:=1) z;rw[po] at P;let n:C a*H-C 1*p≠0:=by intro h;rw[MA,oM,sE] at h;apply f;rw[<-h,dd,derivative_C_mul,cO];ring
 refine⟨a,b,1,-r,?_,?_,n⟩
 ·intro h;let B:b=-a*r:=by grind
  apply n;apply mc (X_sub_C_ne_zero r);rw[B,mM,mg] at P;rw[MA];linear_combination-P
 ·grind
end GK
end
section
open MvPolynomial
namespace GK
section
variable{D:N0}{F p:P2}{o v w u h:V}{T:F0 R0}{W:R0->V}
section
lemma i7{p}(P:B0 p D)(H:D<#T)(e:∀t∈T,eval (o+t•v) p=0):aG o v p=0:=by apply Pz _ (f:=λt:T=>(t:R0)) Subtype.val_injective (λt=>by rw[Ev];grind);rw[cC];exact(P.Ug o v).tl H
lemma yg(P:B0 p D)(b:aG o v p≠0)(T:F0 R0):∃S⊆T,#T<=#S+D/\∀t∈S,eval (o+t•v) p≠0:=by
 let S:=T.filter (λt=>eval (o+t•v) p≠0);let d:#(T \ S)<=D:=by grind[i7]
 grind
lemma uY.s5(b:uY F D o v){a:R0}(A:a≠0):uY F D o (a•v):=by
 refine⟨gv b.1 a,λp hp h=>gv (b.2 p hp λt z Z=>?_) a⟩;let e:o+t•v=o+(t/a)•a•v:=by rw[SS,dm _ A]
 rw[e] at Z⊢;exact h _ z ⟨Z.1,λc hc=>Z.2 (c*a) (by rwa[SS] at hc)⟩
structure Fan(F:P2)(D:N0)(o v:V)(T:F0 R0)(W:R0->V):Prop where
 bC:aG o v F=0
 m9:14*D<#T BY:∀t∈T,uY F D (o+t•v) (W t)
 o1:∀t∈T,∀a:R0,W t≠a•v
namespace cH
variable(J:cH)
lemma Nk(s:SW v u J.vQ)(V:aG o v J.F=0)(d:eval o J.H≠0)(W:WC J.F o v w):∃a b l:R0,l≠0/\l•w=u+a•v+b•J.vQ:=by
 let⟨a,b,c,e⟩:=s w;let B:b≠0:=by intro rfl;let H:=EA (J.AO W.1);rw[e,zS,aZ,J.Kr,J.Ai,J.Ai,J.Bv,Ma,mM,mM,mg,eval_C,eval_C,EA (J.AO V),mul_zero,za] at H;exact W.2 a (by aesop)
 refine⟨b⁻¹*a,b⁻¹*c,b⁻¹,iz B,?_⟩;rw[e,smul_add,smul_add,IV B,SS,SS];abel
lemma Je{k:N0}(f:B0 J.F D)(M:SW v u J.vQ)(m:Fan J.F D o v T W)(d:aG o v J.H≠0)(n:aG o v (J.snd v u)≠0)(C:B0 p k)(K:k<=10*D)(t7:∀(t a b:R0)(w:V),uY J.F D (o+t•v) w->SW v w J.vQ->w=u+a•v+b•J.vQ->eval (o+t•v) J.H≠0->eval (o+t•v) (J.snd v u)≠0->eval (o+t•v) p=0):aG o v p=0:=by
 let hg:=m.m9;let e:aG o v _=0:=by
  refine i7 (T:=T) (((J.Hb f).mul (J.db f v u)).mul C) (by omega) λt c=>?_;rw[mM,mM];by_cases S:eval (o+t•v) J.H=0
  ·simp[S]
  by_cases j:eval (o+t•v) (J.snd v u)=0
  ·simp[j]
  let⟨a,b,l,L,e⟩:=J.Nk M (AG m.bC t) S (w:=W t) ⟨(m.BY t c).1,m.o1 t c⟩;rw[t7 _ _ _ _ ((m.BY t c).s5 L) (by intro x;obtain⟨r,s,t,rfl⟩:=M x;exact⟨r-s*a,s,t-s*b,by rw[e];module⟩) e S j,mul_zero]
 rw[mM,mM] at e;exact(me.1 e).rl (mn d n)
abbrev Os(h:aG o v J.F=0) k p:=show _=dd _ k _ from J.oq h k p
abbrev kz f M (L:Fan J.F D o v T W) i n:=by let g:aG o v (J.wz v u)=0:=J.Je f M L i n (.sub (by simpa only[NN] using(((J.Bb f v (J.Tb f v v u)).mul (J.db f v u)).N6 2).mono (show(5+2)*D+3*D<=10*D by omega)) (by simpa only[NN] using(((J.Tb f v v u).mul (J.Tb f v v u)).N6 3).mono (by omega))) lR (λt _ _ _ B d m j k=>(let l:=AG L.bC t;by have h:=J.xF l B.1 (J.xO f d j B) ((J.xS l m).trans_ne k);rw[J.xA l m,J.xS l m,J.xh l m] at h;simp[wz,mM,MN];linear_combination h));rw[snd,J.Os L.bC] at n;apply dds i n;simp[wz,th,snd,mS,mM,MN,J.Os L.bC] at g;linear_combination g
abbrev fnb f b (L:Fan J.F D o v T W) g n l:=by let e:aG o v (J.ben v u)=0:=J.Je f b L g n (J.Bb f v (J.Bb f v (J.Tb f v u u))) (by omega) (λt _ _ _ B d M i j=>let m:=AG L.bC t;let p:=AG l t;by rw[<-J.xV m M p];exact J.kO m B.1 (J.xO f d i B) ((J.xS m M).trans_ne j) ((J.xh m M).t (EA p)));simp[ben,th,J.Os L.bC] at e;exact qI g (k:=3) e
end cH
end
end
section
variable{D:N0}{o v w u h:V}{T:F0 R0}{W:R0->V}
section
def Pb v(S:F0 R0)(W:R0->V):=∃x:V,x 0=0/\∀t∈S,∃l a:R0,l≠0/\l•W t=x+a•v
def QB v(S:F0 R0)(W:R0->V):=∃x y:V,x 0=0/\y 0=0/\∃A B C:R0,∀t∈S,∃l:R0,l≠0/\l•W t=x+(-(A*t^2+B*t+C)/2)•v+t•y
namespace cH
variable(J:cH)
lemma Jg(V:aG o v J.F=0)(W:aG o w J.F=0){a b:R0}(e:w=u+a•v+b•J.vQ):eval o (J.f0 u)=b*eval o J.H:=by let H:=EA (J.AO W);simp[e,Kr,Ai,Bv,Ma,mM,mg,eval_C,EA (J.AO V)] at H;grind
lemma q0(n:B0 J.F D)(F:SW v u J.vQ)(M:Fan J.F D o v T W)(i:aG o v J.H≠0)(E:u 0=0)(V:J.vQ 0=0)(hi:aG o v (J.f0 u)=Polynomial.X*aG o v J.H):∃S⊆T,#T<=#S+D/\QB v S W:=by
 let⟨k,p⟩:aG o v (J.snd v u)=(aG o v J.H)^3/\aG o v (J.th v v u)=0:=by
  let F:aG o v (J.snd v u)=(aG o v J.H)^3:=by rw[snd,J.Os M.bC,hi,dd,PM,Polynomial.derivative_X,cO];ring
  refine⟨F,?_⟩;rw[th,J.Os M.bC,F];simpa[zero_mul] using XA _ 3 1
 let⟨a,b,c,q⟩:=J.fnb n F M i (k.trans_ne (pn 3 i)) p;let⟨S,B,e,K⟩:=yg (J.Hb n) i T;refine⟨S,B,e,u,J.vQ,E,V,a,b,c,?_⟩;intro t f;let m:=B f;let A:=AG M.bC t;let⟨r,s,l,L,g⟩:=J.Nk F A (K t f) (w:=W t) ⟨(M.BY t m).1,M.o1 t m⟩;let C:=((M.BY t m).s5 L).1;let h:=J.Jg A C g;rw[<-Ev,hi,Pm,PX,Ev] at h;let j:t=s:=mr (K t f) h;let d:eval (o+t•v) (J.snd u u)+2*r*eval (o+t•v) (J.snd v u)=0:=by let H:=EA (J.a5 C);rw[show(l•W t)=(1:R0)•u+r•v+s•J.vQ by simpa using g,J.SND,J.XJ u v] at H;simp[mM,MN,EA (J.a5 A)] at H;linear_combination H
 simp[<-Ev,q,k,Pm,Polynomial.eval_add,Polynomial.eval_pow,PE,PX] at d;let x:r=-(a*t^2+b*t+c)/2:=by let H:=K t f;rw[<-Ev] at H;apply mr (pn 3 H);linear_combination d/2
 exact⟨l,L,by grind⟩
lemma dtc(f:B0 J.F D)(y:SW v u J.vQ)(M:Fan J.F D o v T W)(i:aG o v J.H≠0)(Y:u 0=0)(V:J.vQ 0=0):∃S⊆T,#T<=#S+D/\(Pb v S W\/QB v S W):=by
 by_cases A:aG o v (J.snd v u)=0
 ·rw[snd,J.Os M.bC] at A;let⟨c,C⟩:=DA i A;rw[po] at C;let⟨S,B,e,E⟩:=yg (J.Hb f) i T;refine⟨S,B,e,.inl ⟨u+c•J.vQ,by simp[Y,V],λt f=>?_⟩⟩;let m:=B f;let F:=AG M.bC t;let⟨a,b,l,L,g⟩:=J.Nk y F (E t f) (w:=W t) ⟨(M.BY t m).1,M.o1 t m⟩;let h:=J.Jg F ((M.BY t m).s5 L).1 g;rw[<-Ev,C,Pm,PE,Ev] at h;grind
 let⟨a,b,c,e,j,g,G⟩:∃a b c e:R0,a*e-b*c≠0/\let K:cH:=⟨J.F,c•u+a•J.vQ⟩;aG o v K.H≠0/\aG o v (K.f0 (e•u+b•J.vQ))=Polynomial.X*aG o v K.H:=by
  let⟨a,b,c,e,t,g,d⟩:=J.kz f y M i A;refine⟨a,b,c,e,t,?_⟩;let K:cH:=⟨J.F,c•u+a•J.vQ⟩;let k:aG o v K.H=Polynomial.C a*aG o v J.H-Polynomial.C c*aG o v (J.f0 u):=by simp[K,H,f0,D7,dJ,mM,Ma,mg,VC];ring
  change aG o v K.H≠0/\_;refine⟨k.trans_ne d,?_⟩;change aG o v (J.f0 (e•u+b•J.vQ))=Polynomial.X*aG o v K.H;rw[k,<-g,J.Kr,J.Ai,J.Ai,J.Bv,Ma,mM,mM,VC,VC,mg];ring
 let K:cH:=⟨J.F,c•u+a•J.vQ⟩;let⟨S,B,d,h⟩:=K.q0 f (by
  intro x;obtain⟨r,s,t,rfl⟩:=y x;let l:=(s*a-t*c)/(a*e-b*c);let m:=(t*e-s*b)/(a*e-b*c);let H:l*e+m*c=s:=by grind
  let d:l*b+m*a=t:=by grind
  exact⟨r,l,m,by rw[<-H,<-d];module⟩) M g
  (by aesop) (by aesop) G;exact⟨S,B,d,.inr h⟩
end cH
end
end
section
variable{m:N0}
section
abbrev B2 m:=Fin 3->Fin (m+1)
def E1(a:B2 m):=eF.symm (λi=>(a i).1)
lemma Ej:fI (E1 (m:=m)):=λa b h=>funext λi=>iX (cF (eF.symm.injective h) i)
lemma dW i(n:N0):B0 (X i^n) n:=by induction n with
 |zero=>simpa using B0.c2 1
 |succ n ih=>exact ih.mul (.c6 i)
lemma xN(a:B2 m) r:B0 (monomial (E1 a) r) (3*m):=by rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three];exact((((dW 0 (a 0)).mul (dW 1 (a 1))).mul (dW 2 (a 2))).s5 r).mono (by omega)
lemma B0.sum{ι}(s:_)(f:ι->P2)(h:∀i,B0 (f i) m):B0 (∑i∈s,f i) m:=by induction s using iO with
 |empty=>exact .zero _
 |@insert i s hi ih=>rw[FH hi];exact(h i).add ih
variable{ι:Type*}{L:F0 ι}
lemma gI(P Q:ι->V)(s3:#L*(3*m+1)<(m+1)^3):∃F:P2,F≠0/\B0 F (3*m)/\∀i∈L,aG (P i) (Q i) F=0:=by
 let R:=↥L×Fin (3*m+1);let x:R->V:=λt=>P t.1+((t.2.1:R0)•Q t.1);let f:B2 m->R->R0:=λa t=>eval (x t) (monomial (E1 a) 1);let n:¬LI R0 f:=by intro T;let S:=T.fintype_card_le_finrank;rw[Module.finrank_pi] at S;simp[nY,R,cC] at S;grind
 let⟨g,s,a,A⟩:=ny.1 n;let F:P2:=∑b:B2 m,monomial (E1 b) (g b);let B:B0 F (3*m):=B0.sum _ _ (λb=>xN b (g b));refine⟨F,(by intro h;let e:=cA (coeff (E1 a)) h;simp[F,coeff_sum,Ej.eq_iff,coeff_zero] at e;exact A (by grind)),B,?_⟩;intro i T;refine Pz _ (f:=λt:Fin (3*m+1)=>(t.1:R0)) ?_ ?_ ?_
 ·intro j k e;exact iX (Ni e)
 ·intro t;rw[Ev];simpa[F,eval_monomial,Pi.smul_apply,sm,Pi.zero_apply,f,x,oM] using(cF s (⟨i,T⟩,t))
 ·rw[Fy];exact Nu (B.Ug _ _)
def eJ:V:=![0,1,0]
def eK:V:=![0,0,1]
lemma JK{v}(V:v 0=1):SW v eJ eK:=by
 intro x;refine⟨x 0,x 1-x 0*v 1,x 2-x 0*v 2,?_⟩;ext i;simp;fin_cases i
 ·change x 0=x 0*v 0+_*(0:R0)+_*(0:R0);rw[V];ring
 ·change x 1=x 0*v 1+(x 1-x 0*v 1)*1+(x 2-x 0*v 2)*0;ring
 ·change x 2=x 0*v 2+(x 1-x 0*v 1)*0+(x 2-x 0*v 2)*1;ring
lemma zt{o v}{F}(V:v 0=1)(h:aG o v F=0)(H:d eJ F=0)(e:d eK F=0):F=0:=by
 apply Mv;intro x;let⟨a,b,c,X⟩:=JK V (x-o);let y:=o+a•v;let w:=b•eJ+c•eK;let W:d w F=0:=by unfold w;rw[D7,dJ,dJ,H,e];ring
 let z:Pd (aG y w F)=0:=by rw[<-Zl,W,mz]
 let t:x=y+(1:R0)•w:=by unfold y w;rw[oS,<-sA x o,X];abel
 let f:eval x F=eval (o+a•v) F:=by change eval x F=eval y F;let f:=Ev y w F 0;rw[zS,aZ] at f;rw[t,<-Ev,<-f,(PC z),PE,PE]
 rw[f,AZ.1 h,mz]
lemma JI(P Q:ι->V)(q:L.Nonempty)(M:∀i∈L,Q i 0=1)(s3:#L*(3*m+1)<(m+1)^3):∃(J:cH)(D:N0)(u:V)(i:ι),i∈L/\D<=3*m/\B0 J.F D/\(∀j∈L,aG (P j) (Q j) J.F=0)/\SW (Q i) u J.vQ/\u 0=0/\J.vQ 0=0/\aG (P i) (Q i) J.H≠0:=by
 let f:∃n,(λn=>∃F:P2,F≠0/\B0 F n/\∀j∈L,aG (P j) (Q j) F=0) n:=⟨3*m,gI P Q s3⟩;let D:=tN f;let k:=af f (gI P Q s3);let⟨F,b,B,l⟩:=tf f;let⟨T,a⟩:=q;let hp:0<D:=by by_contra! h;let g:=B.mono h;obtain⟨c,rfl⟩:=g.zd;let e:=l T a;rw[VC,Polynomial.C_eq_zero] at e;exact b (by grind)
 let o:∀w,d w F≠0->∃j∈L,aG (P j) (Q j) (d w F)≠0:=λw t=>by by_contra! H;exact aT f (by omega) ⟨_,t,B.drv w,H⟩
 by_cases h:d eK F=0
 ·let r:=λp=>b (zt (M T a) (l T a) p h);let⟨i,S,e⟩:=o _ r;exact⟨⟨F,eJ⟩,D,eK,i,S,k,B,l,(λx=>let⟨a,b,c,e⟩:=JK (M i S) x;⟨a,c,b,by grind⟩),rfl,rfl,e⟩
 ·let⟨i,S,e⟩:=o _ h;exact⟨⟨F,eK⟩,D,eJ,i,S,k,B,l,JK (M i S),rfl,rfl,e⟩
end
end
end GK
namespace SK
open GK
variable{A B S T U:F0 V}{W:F0 (F0 V)}{m:N0}{p q:P2}
lemma zQ(P:Bl W)(M:#W<(m+1)^3):∃p:P2,p≠0/\B0 p (3*m)/\BS W (λx=>eval x p):=by
 let I:=Fin (#W+1);let e:Ft I<=Ft (B2 m):=by aesop
 let⟨j⟩:=Function.Embedding.nonempty_of_card_le e;let g (i:I):=E1 (j i);let G:fI g:=Ej.comp j.injective;let a (x:V)(i:I):=eval x (monomial (g i) 1);let F (x:V):ow #W:=
  {toFun:=λv=>∑i:I,v i*a x i
   map_add':=λv w=>by simp[aM,Fd]
   map_smul':=λc v=>by simp[fm,ma]};let⟨v,q,b⟩:=XM F rfl P;let f:=∑i:I,monomial (g i) (v i);refine⟨f,?_,B0.sum _ _ (λi=>xN (j i) (v i)),?_⟩
 ·intro h;apply q;ext i;let H:=cA (coeff (g i)) h;simp[f,coeff_sum,G.eq_iff,coeff_zero] at H;rw[sum_eq_single i (λj _ J=>by grind) (by simp)] at H;simpa using H
 let heq:=by funext x;change eval x f=∑i:I,v i*a x i;simp[f,eval_monomial,a]
 rw[heq];exact b
section
structure ZC(A:F0 V)(W:F0 (F0 V))(p:P2)(N:N0):Prop where
 Kw:#W<=N
 s6:∀B∈W,#B*N<=#A sub:∀B∈W,B⊆A
 clear:∀x∈bC W,eval x p≠0
 xv:∀x∈A,eval x p≠0->x∈bC W
 sep:∀B∈W,∀T∈W,B≠T->∀(o v:V)(a b:R0),a<=b->o+a•v∈B->o+b•v∈T->∃t∈SO a b,eval (o+t•v) p=0
variable{N:N0}
def p9(q:P2)(B:F0 V):F0 (F0 V):={B.filter (λx=>0<eval x q),B.filter (λx=>eval x q<0)}
lemma pW(a:BS W (λx=>eval x q))(b:B∈W)(h:T∈p9 q B):2*#T<=#B/\T⊆B/\∀x∈T,eval x q≠0:=by let H:=a B b;grind[p9]
lemma ZC.step(h:ZC A W p N)(g:BS W (λx=>eval x q)):ZC A (W.biUnion (p9 q)) (p*q) (2*N) where
 Kw:=calc
  _<=∑B∈W,#(p9 q B):=fB
  _<=∑ _B∈W,2:=Fs λB _=>by grind[p9]
  _<=2*N:=by simpa[mC] using Nl 2 h.Kw
 s6:=by intro T c;let⟨B,H,d⟩:=Fb.1 c;rw[<-ma,mC _ 2];exact(Nl N (pW g H d).1).t (h.s6 B H)
 sub:=by intro T c;let⟨B,H,d⟩:=Fb.1 c;exact(pW g H d).2.1.t (h.sub B H)
 clear:=by intro x X;let⟨T,c,X⟩:=bS.1 X;let⟨B,H,d⟩:=Fb.1 c;let⟨_,J,n⟩:=pW g H d;rw[mM];exact mn (h.clear _ (bS.2 ⟨B,H,J X⟩)) (n x X)
 xv:=by
  intro x X n;rw[mM,Mz] at n;let⟨B,H,i⟩:=bS.1 (h.xv x X n.1);apply bS.2;rcases LG n.2 with e|e
  ·exact⟨B.filter (λy=>eval y q<0),Fb.2 ⟨B,H,by simp[p9]⟩,Fm.2 ⟨i,e⟩⟩
  exact⟨B.filter (λy=>0<eval y q),Fb.2 ⟨B,H,by simp[p9]⟩,Fm.2 ⟨i,e⟩⟩
 sep:=by
  intro T c U K n o v a b f r w;let⟨B,H,d⟩:=Fb.1 c;let⟨S,s,u⟩:=Fb.1 K;by_cases k:B=S
  ·subst S;let⟨t,c,e⟩:∃t∈SO a b,eval (o+t•v) q=0:=by
    let L:Continuous (λt:R0=>eval (o+t•v) q):=by simp_rw[<-Ev];exact(aG o v q).continuous
    simp[p9,fG] at d u;rcases d with rfl|rfl<;>rcases u with rfl|rfl
    ·exact(n rfl).elim
    ·exact intermediate_value_Ioo' f L.continuousOn ⟨(Fm.1 w).2,(Fm.1 r).2⟩
    ·exact iV f L.continuousOn ⟨(Fm.1 r).2,(Fm.1 w).2⟩
    ·exact(n rfl).elim
   exact⟨t,c,by grind⟩
  let j:=(pW g H d).2.1 r;let⟨t,c,e⟩:=h.sep B H S s k o v a b f j ((pW g s u).2.1 w);exact⟨t,c,by grind⟩
abbrev ZC.D3(h:ZC A W p N)(M:N<(m+1)^3):=show ∃(q:P2)(U:F0 (F0 V)),q≠0/\_/\ZC A U (p*q) (2*N) by let⟨q,e,b,H⟩:=zQ (λB b T a n=>FD.2 λx X y=>by grind[h.sep _ b _ a n x 0 0 0 lR (by simpa) (by simpa)]:Bl W) (h.Kw.tl M);exact⟨q,_,e,b,h.step H⟩
end
section
lemma Par A r:∃(W:F0 (F0 V))(p:P2),ZC A W p ((2^r)^3)/\p≠0/\B0 p (18*2^r):=by induction r with
 |zero=>refine⟨{A},1,?_,oz,by simpa using(B0.c2 1).mono (by simp)⟩;constructor<;>simp
 |succ r ih=>
  let⟨W,p,h,n,P⟩:=ih;let m:=2^r;let C:2*(2*m^3)<(2*m+1)^3:=by grind
  let⟨a,X,j,f,H⟩:=h.D3 (m:=2*m) (show m^3<(2*m+1)^3 from by omega);let⟨b,Y,k,g,d⟩:=H.D3 (m:=2*m) (show 2*m^3<(2*m+1)^3 from by omega);let⟨c,Z,C,i,e⟩:=d.D3 C;rw[ps 2 r,show(2^r*2)^3=2*(2*(2*(2^r)^3)) by ring];exact⟨Z,_,e,mn (mn (mn n j) k) C,(((P.mul f).mul g).mul i).mono (by omega)⟩
def vH o v(B:F0 V):=∃t:R0,o+t•v∈B
variable{N:N0}
lemma ZC.wU(h:ZC A W p N)(P:B0 p m) o v:#(W.filter (vH o v))<=m+1:=by
 let R:=(aG o v p).roots.toFinset;let r:=(Mt _).t ((Pc _).t (P.Ug o v));let H:=W.filter (vH o v);choose! f hf using show ∀B∈H,∃t:R0,o+t•v∈B from λ_ c=>(Fm.1 c).2;let j (B):=#(R.filter (λt=>t<f B));let i (B)(c:B∈H)(T)(d:T∈H)(n:B≠T)(k:f B<=f T):j B<j T:=by let b:=(Fm.1 c).1;let g:=(Fm.1 d).1;let q:=λa=>h.clear _ (bS.2 ⟨B,b,hf B c⟩) (AZ.1 a _);let⟨t,K,a⟩:=h.sep _ b _ g n o v _ _ k (hf B c) (hf T d);apply card_lt_card;apply(ssubset_iff_of_subset (λx X=>Fm.2 ⟨(Fm.1 X).1,lO (Fm.1 X).2 k⟩)).2;let M:=MF.2 ((PR q).2 (show(aG o v p).eval t=0 by rw[Ev,a]));exact⟨t,Fm.2 ⟨M,K.2⟩,λe=>lt_asymm K.1 (Fm.1 e).2⟩
 rw[<-cr (m+1)];refine Fl j (λB _=>FR.2 (Nu ((FF ..).t r))) ?_;intro B b T g a;by_contra d;rcases Lt (f B) (f T) with l|l
 ·grind
 exact(i T g B b (Ne.symm d) l).ne a.s
variable{ι:Type*}
def Tu(P Q:ι->V)(L:F0 ι) B:=L.filter λi=>vH (P i) (Q i) B
lemma ZC.bd(h:ZC A W p N)(H:B0 p m) P Q (L:F0 ι):∑B∈W,#(Tu P Q L B)<=#L*(m+1):=by simp only[Tu,fF];rw[fT];simpa[sm] using Fs (s:=L) (λi _=>show(∑B∈W,if vH (P i) (Q i) B then 1 else 0)<=m+1 by rw[<-fF];exact h.wU H ..)
end
section
variable{ι:Type*}{L J:F0 ι}{P Q:ι->V}{k:N0}
def tH(P Q:ι->V) x i:=∃t:R0,x=P i+t•Q i
def star P Q(L:F0 ι) x:=L.filter (tH P Q x)
def OD P Q(L:F0 ι):=∀x:V,∀i∈star P Q L x,∀j∈star P Q L x,∀k∈star P Q L x,i≠j->i≠k->j≠k->SW (Q i) (Q j) (Q k)
lemma OD.sub(h:OD P Q L)(s:J⊆L):OD P Q J:=λx i hi j H k K=>h x i (ff _ s hi) j (ff _ s H) k (ff _ s K)
lemma ons(h:OD P Q L)(u:B0 p m)(n:p≠0)(c:∀x∈A,eval x p=0):∑x∈A,(#(star P Q L x)-2)<=#L*m:=by induction m generalizing A p L with
 |zero=>let⟨a,e⟩:=u.zd;simp_all
 |succ m ih=>
  rcases A.eN with b|b
  ·simp[b]
  let⟨x,X⟩:=b;let⟨w,T⟩:∃w:V,d w p≠0:=by
   by_contra! h;apply n;apply Mv;intro y;let z:Pd (aG x (y-x) p)=0:=by rw[<-Zl,h,mz]
   let S:=PC z;let H:(aG x (y-x) p).eval 1=(aG x (y-x) p).eval 0:=by rw[S,PE,PE]
   simpa[Ev,(c x X)] using H
  let s (i:ι):=aG (P i) (Q i) p=0;let J:=L.filter s;let K:=L.filter (λi=>¬s i);let B:=A.filter λx=>2<#(star P Q J x);let f:∑x∈A,#(star P Q K x)<=#K*(m+1):=(let l:=m+1;let q:∀i∈K,aG (P i) (Q i) p≠0:=(λi hi=>(Fm.1 hi).2);by
    simp only[star,fF];rw[fT];suffices ∀i∈K,(∑x∈A,if tH P Q x i then 1 else 0)<=l by simpa using Fs this
    intro i hi;rw[<-fF];let g:=aG (P i) (Q i) p;let R:=g.roots.toFinset;refine lT (Fc (t:=R.image λt=>P i+t•Q i) ?_) (fl.trans ((Mt _).t ((Pc _).t (u.Ug _ _))));intro x X;obtain⟨h,t,rfl⟩:=Fm.1 X;exact Fi.2 ⟨t,MF.2 ((PR (q i hi)).2 (show g.eval t=0 by rw[show g=_ from rfl,Ev,c _ h])),rfl⟩);let j:∑x∈B,(#(star P Q J x)-2)<=#J*m:=ih (h.sub (Ff ..)) (u.drv w) T (λy Y=>(let q:∀i∈(filter s L),aG (P i) (Q i) p=0:=(λi hi=>(Fm.1 hi).2);by
     let zero (i)(hi:i∈star P Q (filter s L) y):eval y (d (Q i) p)=0:=by let⟨n,t,g⟩:=Fm.1 hi;rw[g];exact AZ.1 (zD (q i n)) t
     let⟨i,j,k,hi,l,K,H,e,f⟩:=fw.1 ((Fm.1 Y).2);let⟨a,b,c,g⟩:=(h.sub (Ff ..)) y i hi j l k K H e f w;rw[g,D7,D7,dJ,dJ,dJ];simp[mM,zero i hi,zero j l,zero k K,mul_zero,aZ]));let C (y:V):#(star P Q J y)+#(star P Q K y)=#(star P Q L y):=by simp only[star,K,fF];exact sF _ _ _
  let S:#J+#K=#L:=FA _;calc
   _<=∑y∈A,((if 2<#(star P Q J y) then #(star P Q J y)-2 else 0)+#(star P Q K y)):=Fs λy _=>by grind
   _<=#J*m+#K*(m+1):=by rw[Fd,<-sf];exact Na j f
   _<=#L*(m+1):=by rw[<-S,aM];gcongr;omega
def Uq P Q(L:F0 ι):=∀i∈L,∀j∈L,i≠j->∀x y,tH P Q x i->tH P Q x j->tH P Q y i->tH P Q y j->x=y
end
end SK
end
section
open MvPolynomial
namespace SK
open GK
variable{A B S T U:F0 V}{W:F0 (F0 V)}{m:N0}{p:P2}{ι:Type*}{L J:F0 ι}{P Q:ι->V}{k:N0}
def RH P Q(L:F0 ι)(A:F0 V) k:=∀x∈A,k<=#(star P Q L x)
lemma cll(h:Uq P Q L)(r:RH P Q L A k)(l:4*#(Tu P Q L A)<=k^2):#A*k<=2*#(Tu P Q L A):=by
 let J:=Tu P Q L A;let a (i):=#(A.filter λx=>tH P Q x i);let I:#A*k<=∑i∈J,a i:=by simp only[a,fF];rw[fT,<-sm,<-FN];refine Fs λx X=>(r x X).t ?_;rw[<-fF];refine Fc λi hi=>?_;let⟨l,t,e⟩:=Fm.1 hi;exact Fm.2 ⟨Fm.2 ⟨l,t,e▸X⟩,t,e⟩
 let S:∑i∈J,a i^2<=#A^2+∑i∈J,a i:=by
  let O:∑i∈J,#((A.filter λx=>tH P Q x i).offDiag)<=#A^2:=by
   rw[<-nT,sq,<-FC];refine Fl (λt=>t.2) (λt T=>?_) ?_
   ·aesop
   rintro⟨i,x,y⟩ T ⟨j,u,v⟩ U e;obtain⟨rfl,rfl⟩:=Prod.mk.inj e;let⟨I,T⟩:=fM.1 T;let⟨j',U⟩:=fM.1 U;let⟨X,Y,n⟩:=Fo.1 T;let⟨Z,W,_⟩:=Fo.1 U;have:i=j:=CB λc=>n (h i (Ff _ _ I) j (Ff _ _ j') c x y (Fm.1 X).2 (Fm.1 Z).2 (Fm.1 Y).2 (Fm.1 W).2);subst this;rfl
  let e (i):a i^2=#((A.filter λx=>tH P Q x i).offDiag)+a i:=by simp only[a];rw[oD,sq,Nat.sub_add_cancel (Nat.le_mul_self _)]
  rw[fc rfl λi _=>e i,Fd];omega
 let C:(∑i∈J,a i)^2<=#J*∑i∈J,a i^2:=by simpa using Ss (s:=J) (f:=a)
 have:3*(∑i∈J,a i)<=4*#J:=by nlinarith[Nm (#A^2) l,Np I 2]
 linarith
lemma bsc{b}(C:F0 (F0 b)):#(bC C)<=∑B∈C,#B:=fB
lemma vG{w:F0 V->N0}{N}(M:0<N)(K:0<k)(e:8*∑B∈W,w B<=N*k^2)(F:∀B∈W,#B*N<=#A)(G:∀B∈W,4*w B<=k^2->#B*k<=2*w B):2*(∑B∈W,#B)*k<=#A*k+4*(∑B∈W,w B):=by
 let g (B):=4*w B<=k^2;let H:=W.filter g;let D:=W.filter (λB=>¬g B);let h:(∑B∈H,#B)*k<=2*(∑B∈W,w B):=by rw[sM];refine lT (Fs (g:=λB=>2*w B) (λB b=>G B (Fm.1 b).1 (Fm.1 b).2)) ?_;rw[<-fm];exact Nm _ (sO (Ff ..))
 let S:#D*k^2<=4*∑B∈W,w B:=by rw[fm];exact(show #D*k^2<=∑B∈D,4*w B by simpa using Fs (s:=D) (λB b=>(nE.1 (show ¬4*w B<=k^2 from(Fm.1 b).2)).le)).t (sO (Ff ..))
 let f:2*#D<=N:=by nlinarith
 let a:2*(∑B∈D,#B)<=#A:=by
  apply NO _ M;rw[ma,sM];let d:=by simpa using Fs (s:=D) (λB b=>F B (Fm.1 b).1)
  exact(Nm 2 d).t (by rw[<-ma,mC #A];gcongr)
 let c:(∑B∈H,#B)+(∑B∈D,#B)=∑B∈W,#B:=sF _ _ _;rw[<-c];nlinarith only[h,Nl k a]
lemma OJ{N:N0}(h:OD P Q L)(u:Uq P Q L)(d:RH P Q L A k)(K:3<=k)(e:k<=N)(l:#L<=N^2):#A*k^2<=1016868*#L*N:=by
 let⟨r,H,a⟩:∃r:N0,13*N<=2^r*k/\2^r*k<=26*N:=⟨tg 2 (26*N/k),by have:=(NI (by omega)).1 (NW one_lt_two (26*N/k));simp only[Nat.succ_eq_add_one,ps] at this;linarith,(NV (by omega)).1 (Nw 2 (Nat.div_pos (by omega) (by omega)).ne')⟩;let b:#A*k<=184*#L*2^r:=by
  let o:=d;let⟨W,p,T,n,t⟩:=Par A r;let m:=2^r;let M:0< m:=by unfold m;positivity
  let w (B:F0 V):=#(Tu P Q L B);let c:∑B∈W,w B<=#L*(19*m):=by refine lT (T.bd t P Q L) (Nm _ ?_);change 18*m+1<=19*m;omega
  let a:8*∑B∈W,w B<=m^3*k^2:=by have:=Nm m (Np H 2);change m*(13*N)^2<=m*(m*k)^2 at this;linarith[Nm (152*m) l,Nz (m*N^2)]
  let f:=vG (by positivity) (show 0<k by omega) a T.s6 (λB d=>cll u (λx X=>o x ((T.sub B d) X)));let Z:=A.filter λx=>eval x p=0;let S:#Z*k<=3*(#L*(18*m)):=calc _=∑ _x∈Z,k:=by aesop
   _<=∑x∈Z,3*(#(star P Q L x)-2):=Fs λx X=>by have:=o x (Fm.1 X).1;omega
   _<=_:=by rw[<-fm];exact Nm _ (ons (A:=Z) h t n λ_ X=>(Fm.1 X).2)
  let e:#A<=#Z+∑B∈W,#B:=by
   let H:A⊆Z∪bC W:=by
    intro x X;by_cases s:eval x p=0
    ·exact Fu _ (Fm.2 ⟨X,s⟩)
    exact Fr _ (T.xv x X s)
   exact(Fc H).t ((FU ..).t (NA (bsc W) _))
  change #A*k<=184*#L*m;nlinarith only[Nl k e,S,f,c]
 linarith[Nl k b,Nm (184*#L) a,Nz (#L*N)]
end SK
namespace GK
variable{ι:Type*}{L:F0 ι}{m:N0}
section
def Mee(P Q:ι->V) i j(t:R0):=Q i≠Q j/\P i+t•Q i=P j+t•Q j
def My P Q(L:F0 ι) m:=∃i∈L,∃(S:F0 R0)(j:R0->ι),m<#S/\(∀t∈S,j t∈L/\Mee P Q i (j t) t)/\(Pb (Q i) S (λt=>Q (j t))\/QB (Q i) S (λt=>Q (j t)))
lemma yF P Q(v:L.Nonempty)(Y:∀i∈L,Q i 0=1)(s3:#L*(3*m+1)<(m+1)^3)(T:ι->F0 R0)(d:∀i∈L,42*m<#(T i))(g:∀i∈L,∀t∈T i,∃j∈L,Mee P Q i j t):My P Q L m:=by
 let⟨J,D,u,i,F,z,s,l,I,M,w,y⟩:=JI P Q v Y s3;let x:∀j∈L,uY J.F D (P j) (Q j):=by
  intro j b;refine⟨l _ b,λp X h=>i7 (T:=T j) X ?_ ?_⟩
  ·grind
  intro t H;let⟨k,K,e,o⟩:=g _ b t H;apply h t (Q k);refine⟨by rw[o];exact AG (l k K) _,?_⟩;intro a A;let W:=cF A 0;rw[Pi.smul_apply,sm,Y k K,Y j b,mo] at W;exact e (by rw[A,<-W,oS])
 let j:=λt=>if h:t∈T i then(g i F t h).choose else i;let b (t:R0)(H:t∈T i):j t∈L/\Mee P Q i (j t) t:=by grind
 let n:Fan J.F D (P i) (Q i) (T i) (λt=>Q (j t)):=by
  refine⟨l _ F,by have:=d i F;omega,?_,?_⟩
  ·intro t H;obtain⟨c,-,r⟩:=b _ H;rw[r];let C:=P (j t);let E:=Q (j t);let G:=t;refine⟨AG (x _ c).1 G,λp X h=>AG ((x _ c).2 p X ?_) G⟩;intro t z Z;let e:C+t•E=C+G•E+(t-G)•E:=by rw[aa,<-AS];ring_nf
   rw[e] at Z⊢;exact h _ z Z
  ·intro t H a A;obtain⟨c,e,-⟩:=b _ H;let W:=cF A 0;rw[Pi.smul_apply,sm,Y _ c,Y i F,mo] at W;exact e (by rw[A,<-W,oS])
 let⟨S,B,f,h⟩:=J.dtc s I n y M w;exact⟨i,F,S,j,by grind⟩
structure oG(L:F0 ι)(P Q:ι->V)(E:ι->ι->Prop)(a:ι->ι->R0)
:Prop where
 unit:∀i∈L,Q i 0=1
 symm:∀i∈L,∀j∈L,E i j->E j i
 meet:∀i∈L,∀j∈L,E i j->Mee P Q i j (a i j)
 inj:∀i∈L,∀j∈L,E i j->∀k∈L,E i k->a i j=a i k->j=k
def EC(L:F0 ι)(E:ι->ι->Prop):N0:=∑i∈L,#(L.filter (E i))
variable{P Q:ι->V}{E:ι->ι->Prop}{a:ι->ι->R0}
lemma oG.erase(h:oG L P Q E a){i}(p:i∈L):EC L E<=EC (L.erase i) E+2*#(L.filter (E i)):=by
 let S:=L.erase i;let s:=es i L;let c:∀j∈S,#(L.filter (E j))=#(S.filter (E j))+if E i j then 1 else 0:=by intro j J;let b:E j i↔E i j:=⟨h.symm j (s J) i p,h.symm i p j (s J)⟩;rw[(ie p).s,filter_insert];grind
 let H:#(S.filter (E i))<=#(L.filter (E i)):=Fc (ff _ s);unfold EC;rw[<-add_sum_erase L _ p];change(L.filter (E i)).card+(∑j∈S,#(L.filter (E j)))<=(∑j∈S,#(S.filter (E j)))+2*#(L.filter (E i));rw[fc rfl c,Fd];let f:(∑j∈S,if E i j then 1 else 0)<=#(L.filter (E i)):=by aesop
 omega
lemma kg(h:oG L P Q E a)(s3:4*#L<=m^2)(Kw:¬My P Q L m):EC L E<=84*m*#L:=by induction L using iE with
 |_ L ih=>
  by_cases s:L.Nonempty
  ·let e:#L*(3*m+1)<(m+1)^3:=by nlinarith[Nz (m^3)]
   let⟨i,C,d⟩:∃i∈L,#(L.filter (E i))<=42*m:=by
    by_contra! g;apply Kw;apply yF P Q s h.unit e _
    ·intro i C;let n:SI (a i) (L.filter (E i):Set ι):=by intro j b k d;let⟨H,J⟩:=Fm.1 b;let⟨c,K⟩:=Fm.1 d;exact h.inj _ C _ H J _ c K
     rw[cI n];exact g i C
    ·intro i C t T;obtain⟨j,b,rfl⟩:=Fi.1 T;let⟨H,e⟩:=Fm.1 b;exact⟨j,H,h.meet i C j H e⟩
   let b:=erase_ssubset C;let p:=L.erase i;let q:=b.1;let D:¬My P Q _ m:=by rintro⟨j,J,S,g,F,f,B⟩;exact Kw ⟨j,b.1 J,S,g,F,λt T=>⟨b.1 (f _ T).1,(f _ T).2⟩,B⟩
   let l:=ih _ b (⟨λi hi=>h.unit i (q hi),λi hi j J=>h.symm i (q hi) j (q J),λi hi j J=>h.meet i (q hi) j (q J),λi hi j J H k b=>h.inj i (q hi) j (q J) H k (q b)⟩) ((Nm 4 (Fc b.1)).t s3) D;let A:=h.erase C;rw[(card_erase_add_one C).s,mA,mo];omega
  ·simp[Fh.1 s,EC]
end
end GK
end
section
open Complex (I)
namespace DG
section
def m5(x:P1):C0:=(x.1+x.2)/2
def Tr(x:P1):C0:=I*(x.2-x.1)/2
def pos(x:P1):GK.V:=![0,(m5 x).re,(m5 x).im]
def vL(x:P1):GK.V:=![1,(Tr x).re,(Tr x).im]
def f5(x:GK.V):C0:=⟨x 1,x 2⟩
@[simp] theorem psz x:pos x 0=0:=rfl
@[simp] theorem V9 x:vL x 0=1:=rfl
@[simp] theorem Jl x:f5 (pos x)=m5 x:=rfl
@[simp] theorem vl x:f5 (vL x)=Tr x:=rfl
lemma Ga x y:f5 (x+y)=f5 x+f5 y:=rfl
lemma Bs(a:R0) x:f5 (a•x)=(a:C0)*f5 x:=by apply Ct<;>simp[f5]
lemma Hx{x y}(h:x 0=y 0)(e:f5 x=f5 y):x=y:=by ext i;fin_cases i;exacts[h,cA Complex.re e,cA Complex.im e]
lemma LY x:x.1=m5 x+I*Tr x:=by unfold m5 Tr;grind[CQ]
lemma gH x:x.2=m5 x-I*Tr x:=by unfold m5 Tr;grind[CQ]
abbrev GM:=GK.Mee pos vL
variable{x y:P1}{s t:R0}
abbrev qn(h:GM x y t):=by simpa[Ga,Bs,Jl,vl] using(cA f5 h.2)
lemma Wu(h:GM x y t):Tr y-Tr x≠0:=λe=>h.1 (Hx rfl (sE.1 e).s)
lemma BZ(h:GM x y t)(H:GM x y s):t=s:=by apply CO;apply mr (Wu h);linear_combination-(qn h)+(qn H)
lemma Ee(h:GM x y t):y.1-x.1=(-(t:C0)+I)*(Tr y-Tr x)/\y.2-x.2=(-(t:C0)-I)*(Tr y-Tr x):=by rw[LY y,LY x,gH y,gH x];constructor<;>linear_combination-(qn h)
lemma Qa(h:GM x y t):eu y x:=by let⟨H,a⟩:=Ee h;unfold eu;rw[H,a,nM,nM,<-(show conj (-(t:C0)+I)=-(t:C0)-I by simp[sa]),Cc]
lemma OM(h:m5 x+(t:C0)*Tr x=m5 y+(t:C0)*Tr y)(e:x≠y):GM x y t:=by refine⟨?_,Hx (by simp) (by simpa[Ga,Bs,vl] using h)⟩;intro H;let v:Tr x=Tr y:=cA f5 H;rw[v] at h;let m:=ar h;exact e (Pe (by rw[LY x,LY y,v,m]) (by rw[gH x,gH y,v,m]))
lemma IY{u}{l a:R0}(U:u 0=0)(h:l•vL y=u+a•vL x):(l:C0)*(Tr y-Tr x)=f5 u:=by let e:=cF h 0;simp[Pi.add_apply,V9,U,za] at e;subst a;let H:=cA f5 h;simp[Ga,Bs] at H;grind
lemma YD{S}(g:S.Nonempty){j:R0->P1}(h:∀t∈S,GM x (j t) t)(B:GK.Pb (vL x) S (λt=>vL (j t))):∃f:MG,∀t∈S,f (j t).1=(j t).2:=by
 let⟨u,U,s⟩:=B;let m:f5 u≠0:=by let⟨t,T⟩:=g;let⟨l,a,L,e⟩:=s t T;rw[<-IY U e];exact mn (Cz.2 L) (Wu (h t T))
 let b:=f5 u/conj (f5 u);let C:b*conj (f5 u)=f5 u:=dm _ (by aesop);refine⟨⟨0,b,x.2-b*conj x.1⟩,?_⟩;intro t T;let⟨l,a,L,e⟩:=s t T;let n:=IY U e;let⟨c,d⟩:=Ee (h t T);let i:(l:C0)*((j t).1-x.1)=(-(t:C0)+I)*f5 u:=by grind
 let k:(l:C0)*((j t).2-x.2)=(-(t:C0)-I)*f5 u:=by grind
 let H:=cA (conj:C0->C0) i;simp[mS,mg,cJ] at H;apply mc (Cz.2 L);linear_combination b*H-k+(-(t:C0)-I)*C
end
end DG
end
section
namespace DG
open Complex (I)
section
def Gs(S:F0 R0)(f:R0->C0):=∃A B C:C0,∀t∈S,f t=A*(t:C0)^2+B*t+C
lemma qo(p q r s:Fin 3->C0):∃a b c e:C0,(a≠0\/b≠0\/c≠0\/e≠0)/\∀i,a*p i+b*q i+c*r i+e*s i=0:=by
 let f:=![p,q,r,s];let h:¬LI C0 f:=λhi=>have C:=hi.fintype_card_le_finrank;by aesop
 let⟨g,G,i,hi⟩:=ny.1 h;refine⟨g 0,g 1,g 2,g 3,?_,?_⟩
 ·by_contra! h;apply hi;let⟨d,k,l,m⟩:=h;fin_cases i<;>assumption
 ·intro j;let H:=cF G j;rw[Fin.sum_univ_four] at H;simpa[f] using H
lemma xf{S}{p q r s}(P:Gs S p)(i:Gs S q)(j:Gs S r)(Q:Gs S s):∃a b c e:C0,(a≠0\/b≠0\/c≠0\/e≠0)/\∀t∈S,a*p t+b*q t+c*r t+e*s t=0:=by let⟨A,B,C,P⟩:=P;let⟨D,E,F,i⟩:=i;let⟨G,H,K,j⟩:=j;let⟨L,M,N,Q⟩:=Q;let⟨a,b,c,e,n,g⟩:=qo ![A,B,C] ![D,E,F] ![G,H,K] ![L,M,N];let h:a*A+b*D+c*G+e*L=0:=g 0;let d:a*B+b*E+c*H+e*M=0:=g 1;let f:a*C+b*F+c*K+e*N=0:=g 2;refine⟨a,b,c,e,n,λt T=>?_⟩;grind
variable{P:F0 C0}{S:F0 R0}{j:R0->P1}{x:P1}
lemma q2(p:Gn P)(H:∀t∈S,(j t).1∈P)(M:2<#(S.image (λt=>(j t).1)))(h:∀t∈S,GM x (j t) t)(i:GK.QB (vL x) S (λt=>vL (j t))):∃f:MG,∀t∈S,f (j t).1=(j t).2:=by
 let⟨u,v,J,K,A,B,C,D⟩:=i;let l:=λt:R0=>-(A*t^2+B*t+C)/2;let L:∀t∈S,l t≠0/\(l t:C0)*(Tr (j t)-Tr x)=f5 u+(t:C0)*f5 v:=by intro t T;let⟨z,Z,e⟩:=D t T;let E:=cF e 0;simp only[Pi.smul_apply,Pi.add_apply,sm,V9,J,K,za,aZ,mo,mul_zero] at E;change z=l t at E;subst z;refine⟨Z,?_⟩;let d:=cA f5 e;simp only[Ga,Bs,vl] at d;linear_combination d
 let g:Gs S (λt=>l t):=by refine⟨-(A:C0)/2,-(B:C0)/2,-(C:C0)/2,λt _=>?_⟩;unfold l;push_cast;ring
 let⟨a,b,c,e⟩:=g;refine(let q:∀t∈S,l t≠0:=(λt T=>(L t T).1);let r:Gs S _:=⟨a,b,c,e⟩;let s:Gs S (λt=>(l t:C0)*(j t).1):=(?_);let k:Gs S (λt=>(l t:C0)*(j t).2):=(?_);show ∃f:MG,∀t∈S,f (j t).1=(j t).2 by
  let⟨a,b,c,e,o,m⟩:=xf s (show Gs S (λt=>conj ((λt=>↑(l t)*(j t).1) t)) by let⟨A,B,C,e⟩:=s;exact⟨conj A,conj B,conj C,λt T=>by simp_all⟩) r k;let g:∀t∈S,a*(j t).1+b*conj (j t).1+c+e*(j t).2=0:=by intro t T;let h:=m _ T;simp[cR] at h;apply mc (Cz.2 (q t T));linear_combination h
  let n:e≠0:=by rintro rfl;let H:=ft.2 H;obtain⟨rfl,rfl,rfl⟩:=p _ H M a b c (by grind);simp at o
  refine⟨⟨-a/e,-b/e,-c/e⟩,λt T=>?_⟩;change-a/e*(j t).1+-b/e*conj (j t).1+-c/e=(j t).2;field_simp;linear_combination-(g t T))
 ·refine⟨a*x.1-f5 v,b*x.1-f5 u+I*f5 v,c*x.1+I*f5 u,λt T=>?_⟩;linear_combination (l t:C0)*(Ee (h t T)).1+(-(t:C0)+I)*(L t T).2+x.1*(e t T)
 ·refine⟨a*x.2-f5 v,b*x.2-f5 u-I*f5 v,c*x.2-I*f5 u,λt T=>?_⟩;linear_combination (l t:C0)*(Ee (h t T)).2+(-(t:C0)-I)*(L t T).2+x.2*(e t T)
end
end DG
end
section
open Complex (I)
namespace SK
open GK DG
variable{X:F0 C0}{L:F0 P1}{k m N:N0}{i j l:P1}{x y:V}
lemma Oi(hi:tH DG.pos vL x i):x=DG.pos i+x 0•vL i:=by obtain⟨t,rfl⟩:=hi;simp
lemma Og(H:tH DG.pos vL x i)(h:tH DG.pos vL x j)(n:i≠j):GM i j (x 0):=by apply OM _ n;simpa[Ga,Bs,vl] using cA f5 ((Oi H).s.t (Oi h))
lemma unique L:Uq DG.pos vL L:=λi _ j _ n x y hi h K J=>let e:=BZ (Og hi h n) (Og K J n);(Oi hi).t (by rw[e];exact(Oi K).s)
abbrev uF(p:tH DG.pos vL x i)(J:tH DG.pos vL x j)(n:i≠j):=let h:=Og p J n;Ne.symm (sn.1 ((Ee h).1.s ▸ mn (by intro e;have:=cA Complex.im e;simp at this) (Wu h)))
lemma Spn(h:(Tr j-Tr i).re*(Tr l-Tr i).im-(Tr j-Tr i).im*(Tr l-Tr i).re≠0):SW (vL i) (vL j) (vL l):=by
 simp[Cs] at h;let a:=(Tr j).re-(Tr i).re;let b:=(Tr j).im-(Tr i).im;let c:=(Tr l).re-(Tr i).re;let e:=(Tr l).im-(Tr i).im;let D:=a*e-b*c;let n:=h;intro v;let u:=v 1-v 0*(Tr i).re;let w:=v 2-v 0*(Tr i).im;let r:=(u*e-w*c)/D;let s:=(a*w-b*u)/D;let H:r*a+s*c=u:=by grind
 let d:r*b+s*e=w:=by grind
 refine⟨v 0-r-s,r,s,?_⟩;ext t;fin_cases t
 ·simp;ring
 ·change v 1=(v 0-r-s)*(Tr i).re+r*(Tr j).re+s*(Tr l).re;unfold a c u at H;linear_combination-H
 ·change v 2=(v 0-r-s)*(Tr i).im+r*(Tr j).im+s*(Tr l).im;unfold b e w at d;linear_combination-d
lemma nk(h:Gn X){a b c:C0}(A:a∈X)(o:b∈X)(hc:c∈X)(B:a≠b)(d:a≠c)(f:b≠c):(c-a)*conj (b-a)≠(b-a)*conj (c-a):=by
 intro g;let s:({a,b,c}:F0 C0)⊆X:=by grind
 grind[h _ s (by grind) (conj (b-a)) (-(b-a)) ((b-a)*conj a-a*conj (b-a)) (by grind)]
lemma dbl{A}(Z:RH DG.pos vL L A 2)(hl:#L<=N^2)(Q:¬My DG.pos vL L (2*N)):#A<=168*N*#L:=by
 let H (x)(r:x∈A):∃i j:P1,i∈L/\j∈L/\tH DG.pos vL x i/\tH DG.pos vL x j/\i≠j:=by let⟨i,s,j,J,w⟩:=oc.1 (Z x r);exact⟨i,j,(Fm.1 s).1,(Fm.1 J).1,(Fm.1 s).2,(Fm.1 J).2,w⟩
 choose! f g z using H;let E (i j:P1):=∃x∈A,(f x=i/\g x=j)\/(f x=j/\g x=i);choose! b B using(show ∀i j,E i j->∃x∈A,(f x=i/\g x=j)\/(f x=j/\g x=i) from λi j u=>u);let u (i j:P1)(h:E i j):i∈L/\j∈L/\tH DG.pos vL (b i j) i/\tH DG.pos vL (b i j) j/\i≠j:=by grind
 let C:oG L DG.pos vL E (λi j=>b i j 0):=by
  constructor
  ·exact λ_ _=>rfl
  ·grind
  ·intro i _ j _ e;let⟨_,_,s,J,w⟩:=u _ _ e;exact Og s J w
  ·intro i _ j _ e l _ d F;let c:=(u _ _ e).2.2.1;let n:=(u _ _ d).2.2.1;let I:b i j=b i l:=(Oi c).t (by rw[F];exact(Oi n).s);let S:=(B _ _ d).2;rw[<-I] at S;rcases(B _ _ e).2 with⟨s,J⟩|⟨J,s⟩<;>rcases S with⟨h,k⟩|⟨k,h⟩<;>grind
 let m:=kg C (by grind) Q;rw[show 84*(2*N)=168*N by ring] at m;let T:=L.sigma (λi=>L.filter (E i));let W:#T=EC L E:=by simp[T,EC];refine fc rfl λa _=>cA card ?_;ext;simp
 refine lT (b:=#T) ?_ (W.le.trans m);refine Fl (λx=>(⟨f x,g x⟩:(_:P1)×P1)) ?_ ?_
 ·intro x r;let⟨s,J,_⟩:=z x r;exact fM.2 ⟨s,Fm.2 ⟨J,⟨x,r,Or.inl ⟨rfl,rfl⟩⟩⟩⟩
 intro x r y P k;let⟨s,J,K,M,w⟩:=z x r;let v:=z y P;let D:f x=f y:=cA Sigma.fst k;let G:g x=g y:=cA (λt:(_:P1)×P1=>t.2) k;rw[<-D,<-G] at v;exact unique L _ s _ J w _ _ K M v.2.2.1 v.2.2.2.1
lemma xJ{A:F0 V}(h:Gn X)(u:∀t∈L,t.1∈X)(r:RH DG.pos vL L A k)(K:2<=k)(H:k<=N)(a:#L<=N^2)(M:¬My DG.pos vL L (2*N)):#A*k^2<=1016868*#L*N:=by
 rcases K.eq_or_lt with e|e
 ·subst k;have:=dbl r a M;grind
 exact OJ (by
  intro x i T j d l f J c e;let⟨T,H⟩:=Fm.1 T;let⟨d,a⟩:=Fm.1 d;let⟨f,b⟩:=Fm.1 f;let n:=nk h (u i T) (u j d) (u l f) (uF H a J) (uF H b c) (uF a b e);apply Spn;intro g;let S:(Tr l-Tr i)*conj (Tr j-Tr i)=(Tr j-Tr i)*conj (Tr l-Tr i):=by
   apply Ct
   ·simp[Cj];ring
   ·simp only[Cu,Cj,cj];linear_combination 2*g
  apply n;rw[(Ee (Og H a J)).1,(Ee (Og H b c)).1,mM,mM];linear_combination (-(x 0:C0)+I)*conj _*S:OD DG.pos vL L) (unique L) r e H a
section
structure Tw(τ:C0->C0):Prop where
 iso:∀z w,‖τ z-τ w‖=‖z-w‖
 p5:∀f:MG,∃g:MG,∀z:C0,f z=τ (g z)
variable{τ:C0->C0}
lemma Tw.inj(h:Tw τ):fI τ:=λz w e=>sE.1 (norm_eq_zero.1 (by rw[<-h.iso,e,sS,rM]))
lemma Vw:Tw id:=⟨λ_ _=>rfl,λf=>⟨f,λ_=>rfl⟩⟩
lemma wj:Tw (conj:C0->C0):=by
 constructor
 ·intro z w;rw[<-mS,Cc]
 intro f;refine⟨⟨conj f.b,conj f.a,conj f.c⟩,λz=>?_⟩;simp;ring
def T2(τ:C0->C0)(i:P1):P1:=(i.1,τ i.2)
lemma Tw.prn(h:Tw τ):fI (T2 τ):=λ_ _ e=>Pe (Prod.mk.inj e).1 (h.inj (Prod.mk.inj e).2)
lemma Tw.d9(_h:Tw τ)(hi:i∈L.image (T2 τ))(u:L⊆X×ˢ X):i.1∈X/\∃z∈X,τ z=i.2:=by obtain⟨t,h,rfl⟩:=Fi.1 hi;let⟨a,b⟩:=Fp.1 (u h);exact⟨a,t.2,b,rfl⟩
end
end SK
end
section
namespace DG
section
open Complex (I)
section
def yl z:=I*(z+1)/(z-1)
variable{z:C0}
abbrev yy(Z:‖z‖=1) e:=show _=yl z by apply Complex.conj_eq_iff_re.1;rw[yl,Md,mM,Ma,mS,MA,cJ];rw[dq (sn.2 (λh=>e (by simpa[h] using uX Z))) (sn.2 e)];linear_combination (-2*I)*uX Z
lemma cyl{w}(Z:z≠1)(W:w≠1)(h:yl z=yl w):z=w:=by rw[yl,yl,dq (sn.2 Z) (sn.2 W)] at h;apply mc cZ;grind
end
end
end DG
end
section
open Polynomial
namespace Sw
section
namespace Circle
abbrev Lb:=C0×R0
def Pa(u:Lb) z:=‖z-u.1‖=u.2
section
variable{u v:Lb}{x y:C0}
lemma cpr(h:Pa u x):(x-u.1)*conj (x-u.1)=((u.2:C0))^2:=by rw[Cm,Cn,show ‖x-u.1‖=u.2 from h];simp
lemma SCN(X:Pa u x)(Y:Pa u y)(k:Pa v x)(K:Pa v y)(h:x≠y):(u.1-v.1)*conj (x-u.1)=(conj u.1-conj v.1)*(y-u.1):=by grind[(cpr X).t (cpr Y).s,(cpr k).t (cpr K).s]
lemma wP{S}(ne:u≠v)(s:∀x∈S,Pa u x/\Pa v x):#S<=2:=by by_contra! h;let⟨x,X,y,Y,z,Z,p,q,r⟩:=fW.1 h;let⟨X,k⟩:=s _ X;let⟨Y,K⟩:=s _ Y;let⟨Z,b⟩:=s _ Z;let H:=SCN X Y k K p;let a:=SCN X Z k b q;exact r (si.1 (mc (sn.2 (λh=>(show u.1≠v.1 by grind[Pa]) (by simpa using cA (conj:C0->C0) h))) (H.s.t a)))
end
end Circle
namespace Q7
open Circle
section
variable{ι κ:Type*}(P:F0 ι)(U:F0 κ)(R:ι->κ->Prop)[DecidableEq ι][∀x u,Decidable (R x u)]{t:N0}(g:∀x∈P,∀y∈P,x≠y->#(U.filter λu=>R x u/\R y u)<=t)
include g
lemma jk:(∑x∈P,#(U.filter (R x)))^2<=#(U.filter λu=>∃x∈P,R x u)*((∑x∈P,#(U.filter (R x)))+t*#P^2):=by
 set U':=U.filter λu=>∃x∈P,R x u;have I:(∑u∈U',#(P.filter λx=>R x u))=∑x∈P,#(U.filter (R x)):=by rw[sum_filter_of_ne λu _ n=>by grind[fC.1 (nZ n)]];simp only[fF];exact fT
 have Q:(∑u∈U',#(P.filter λx=>R x u)^2)<=(∑x∈P,#(U.filter (R x)))+t*#P^2:=calc
  _=∑u∈U',#((P×ˢP).filter λz=>R z.1 u/\R z.2 u):=fc rfl λu _=>by rw[sq,<-FC,filter_product (p:=λx=>R x u) (q:=λx=>R x u)]
  _=∑z∈P×ˢP,#(U'.filter λu=>R z.1 u/\R z.2 u):=by simp only[fF];exact fT
  _<=∑z∈P×ˢP,((if z.1=z.2 then #(U.filter (R z.1)) else 0)+t):=Fs λz Z=>by
   let⟨x,y⟩:=Fp.1 Z;split_ifs with e
   ·rw[e];exact(Fc (λu c=>Fm.2 ⟨(Fm.1 (Fm.1 c).1).1,(Fm.1 c).2.2⟩)).trans (NR _ _)
   ·exact(Fc (ff _ (Ff _ _))).trans ((g _ x _ y e).trans (ND _ _))
  _=_:=by rw[Fd,fP];simp[sq,mC]
 grind[(Ss).trans (Nm _ (I▸Q))]
lemma jl{l}(h:∀x∈P,l<=#(U.filter (R x))):#P*l^2<=#(U.filter λu=>∃x∈P,R x u)*(l+t*#P):=by
 have E:=jk P U R g;have L:#P*l<=∑x∈P,#(U.filter (R x)):=by simpa using Fs h
 rcases NQ l with rfl|l0;·simp
 by_contra c;push_neg at c;have m:#(U.filter λu=>∃x∈P,R x u)<#P*l:=by by_contra d;push_neg at d;nlinarith[Nl l d,Nm #(U.filter λu=>∃x∈P,R x u) (NR l (t*#P))]
 have P0:0<#P:=nZ λz=>by rw[z] at c;simp at c
 obtain⟨e,f⟩:=Nat.exists_eq_add_of_le L;rw[f] at E;nlinarith[nF c P0,Nl e m.le]
lemma jg:2*∑x∈P,#(U.filter (R x))<=3*#(U.filter λu=>∃x∈P,R x u)+t*#P^2:=by
 have E:=jk P U R g;by_contra c;push_neg at c;generalize ∑x∈P,#(U.filter (R x))=I at E c;generalize #(U.filter λu=>∃x∈P,R x u)=M at E c;have h1:=Nm M c.le;have:M=0:=by zify at E h1;nlinarith[sN ((2:ℤ)*I-3*M)]
 subst this;simp at E;subst E;simp at c
end
def E(q:R0[X][X])(z:C0):=q.evalEval z.re z.im
def jp(a:C0)(r t:R0):C0:=⟨a.re+r*(1-t^2)/(1+t^2),a.im+r*(2*t)/(1+t^2)⟩
def jt(a:C0)(r:R0)(z:C0):=(z.im-a.im)/(z.re-a.re+r)
def jx(q:R0[X][X]) m:=q.natDegree<=m/\∀j,(q.coeff j).natDegree<=m
def jP m(q:R0[X][X])(a:C0)(r:R0):=∑j∈range (m+1),∑i∈range (m+1),C ((q.coeff j).coeff i)*(C (a.re+r)+C (a.re-r)*X^2)^i*(C a.im+C (2*r)*X+C a.im*X^2)^j*(1+X^2)^(2*m-i-j)
def jV q a r:=∀t,E q (jp a r t)=0
variable{a z:C0}{r t:R0}{q:R0[X][X]}{m n:N0}
lemma jd(h:Pa (a,r) z):(z.re-a.re)^2+(z.im-a.im)^2=r^2:=by rw[<-show ‖z-a‖=r from h,Complex.sq_norm,cN];simp;ring
lemma jo(h:0<r)(Z:Pa (a,r) z)(q:z.re≠a.re-r):jp a r (jt a r z)=z:=by
 have u:z.re-a.re+r≠0:=λe=>q (by linarith);apply Ct<;>simp only[jp,jt]<;>field_simp
 ·linear_combination (-(z.re-a.re+r))*jd Z
 ·linear_combination (-(z.im-a.im))*jd Z
lemma je(h:jx q m) x y:q.evalEval x y=∑j∈range (m+1),∑i∈range (m+1),(q.coeff j).coeff i*x^i*y^j:=by rw[evalEval,eval_eq_sum_range' (Nu h.1),eval_finsetSum];exact fc rfl λj _=>by rw[Pm,eval_pow,PE,eval_eq_sum_range' (Nu (h.2 j)),sM]
lemma jE(h:jx q m):(jP m q a r).eval t=(1+t^2)^(2*m)*E q (jp a r t):=by
 let w:(1:R0)+t^2≠0:=by positivity
 rw[E,je h,fm,jP,eval_finsetSum];refine fc rfl λj J=>?_;rw[eval_finsetSum,fm];refine fc rfl λi I=>?_;have:=mem_range_succ_iff.1 I;have:=mem_range_succ_iff.1 J;have hx:a.re+r*(1-t^2)/(1+t^2)=(a.re+r+(a.re-r)*t^2)/(1+t^2):=by field_simp;ring
 have hy:a.im+r*(2*t)/(1+t^2)=(a.im+2*r*t+a.im*t^2)/(1+t^2):=by field_simp;ring
 simp[Pm,PE,eval_add,eval_one,PX,jp,hx,hy,div_pow];rw[show 2*m-i-j=(m-i)+(m-j) by omega,pa,pow_sub₀ _ w (by omega:i<=m),pow_sub₀ _ w (by omega:j<=m)];field_simp;ring
lemma jD:(jP m q a r).natDegree<=4*m:=by
 let d:∀f:R0[X],f=C (a.re+r)+C (a.re-r)*X^2\/f=C a.im+C (2*r)*X+C a.im*X^2\/f=1+X^2->f.natDegree<=2:=by rintro f (rfl|rfl|rfl)<;>compute_degree!
 refine natDegree_sum_le_of_forall_le _ _ λj J=>natDegree_sum_le_of_forall_le _ _ λi I=>?_;have:=mem_range_succ_iff.1 I;have:=mem_range_succ_iff.1 J;refine(natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_C _).le (natDegree_pow_le_of_le i (d _ (.inl rfl)))) (natDegree_pow_le_of_le j (d _ (.inr (.inl rfl))))) (natDegree_pow_le_of_le _ (d _ (.inr (.inr rfl))))).trans (by omega)
lemma jv(h:jx q m):jV q a r↔jP m q a r=0:=⟨λv=>eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono λt _=>by simp[IsRoot,jE h,v t]),λe t=>(me.1 ((jE h).symm.trans (by rw[e,eval_zero]))).resolve_left (by positivity)⟩
lemma jq q:∃m,jx q m:=⟨_,le_add_right lR,λj=>by by_cases h:j∈q.support;exact le_add_left (le_sup (f:=λj=>(q.coeff j).natDegree) h);simp[notMem_support_iff.1 h]⟩
lemma jf(v:¬jV q a r):{t|E q (jp a r t)=0}.Finite:=let⟨_,b⟩:=jq q;(finite_setOfPred_isRoot (mt (jv b).2 v)).subset λt e=>by simp_all[IsRoot,jE b]
lemma jc(h:{t|E q (jp a r t)≠0}.Finite):jV q a r:=by by_contra v;exact Set.infinite_univ ((h.union (jf v)).subset λt _=>by grind[jp])
lemma jw(Z:Pa (a,r) z)(e:z.re=a.re-r):z=⟨a.re-r,a.im⟩:=by have:=jd Z;rw[e] at this;apply Ct<;>nlinarith
lemma jj(h:0<r):SI (jt a r) {z|Pa (a,r) z/\z.re≠a.re-r}:=λz Z w W e=>by grind[jo]
lemma j0(R:0<=r)(b:jx q m)(v:¬(0<r/\jV q a r))(T:F0 C0)(H:∀z∈T,Pa (a,r) z/\E q z=0):#T<=4*m+1:=by
 rcases R.lt_or_eq with h|h;on_goal 2=>exact(nD.2 λx X y Y=>by rw[sE.1 (norm_eq_zero.1 (h▸(H x X).1:‖x-a‖=0)),sE.1 (norm_eq_zero.1 (h▸(H y Y).1:‖y-a‖=0))]).trans (by omega)
 replace v:=λw=>v ⟨h,w⟩;rw[<-FA λz=>z.re=a.re-r];have P:=mt (jv b).2 v;have:#(T.filter λz=>¬z.re=a.re-r)<=4*m:=calc
  _=#((T.filter λz=>¬z.re=a.re-r).image (jt a r)):=(cI ((jj h).mono λz Z=>by simp at Z;exact⟨(H z Z.1).1,Z.2⟩)).symm
  _<=#(jP m q a r).roots.toFinset:=Fc λt T=>by obtain⟨z,Z,rfl⟩:=Fi.1 T;rw[Fm] at Z;simp[P,jE b,jo h (H z Z.1).1 Z.2,(H z Z.1).2]
  _<=_:=(Mt _).trans ((Pc _).trans jD);have:=((nD.2 λx X y Y=>by rw[Fm] at X Y;rw[jw ((λz Z=>(H z Z).1) x X.1) X.2,jw ((λz Z=>(H z Z).1) y Y.1) Y.2]:#(T.filter λz=>z.re=a.re-r)<=1));omega
def jQ(a:C0)(r:R0):=X^2-C (C (2*a.im))*X+C ((X-C a.re)^2+C (a.im^2-r^2))
lemma j2:E (jQ a r) z=(z.re-a.re)^2+(z.im-a.im)^2-r^2:=by simp[E,jQ,evalEval];ring
lemma jM:(jQ a r).Monic:=by unfold jQ;monicity!
lemma j3:(jQ a r).natDegree=2:=by unfold jQ;compute_degree!
lemma j4(h:0<r)(v:jV q a r):jQ a r∣q:=by
 rw[<-modByMonic_eq_zero_iff_dvd jM];have d:=natDegree_modByMonic_lt q jM λe=>by have:=j3 (a:=a) (r:=r);rw[e] at this;simp at this
 set g:=q%ₘjQ a r with G;have g1:g.natDegree<=1:=by rw[j3] at d;omega
 have k:∀x∈SO (a.re-r) (a.re+r),(g.coeff 0).eval x=0/\(g.coeff 1).eval x=0:=by
  intro x X;have s0:0<r^2-(x-a.re)^2:=by nlinarith[X.1,X.2]
  have e:∀y,(x-a.re)^2+(y-a.im)^2=r^2->(g.coeff 1).eval x*y+(g.coeff 0).eval x=0:=λy e=>by
   have Z:Pa (a,r) ⟨x,y⟩:=(sQ (nN _) h.le).1 (by rw[Complex.sq_norm,cN,<-e];simp;ring);have:=v (jt a r ⟨x,y⟩);rw[jo h Z (by simp;intro;linarith[X.1])] at this;have:E g ⟨x,y⟩=0:=by rw[<-this,E,E,G,<-sE,<-evalEval_sub,show q%ₘjQ a r-q=-(jQ a r*(q/ₘjQ a r)) by linear_combination modByMonic_add_div q (jQ a r),evalEval_neg,evalEval_mul,<-E,j2];simp[e]
   rw[E,eq_X_add_C_of_natDegree_le_one g1] at this;simpa[evalEval] using this
  have s:=Rq s0.le;have p:=Real.sqrt_pos.2 s0;have e1:=e (a.im+√(r^2-(x-a.re)^2)) (by nlinarith);have e2:=e (a.im-√(r^2-(x-a.re)^2)) (by nlinarith);have:(g.coeff 1).eval x=0:=by nlinarith
  exact⟨by rw[this] at e1;linarith,this⟩
 have z:∀i,i<2->g.coeff i=0:=λi I=>eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite (show a.re-r<a.re+r by linarith)).mono λx X=>by interval_cases i;exacts[(k x X).1,(k x X).2]);rw[eq_X_add_C_of_natDegree_le_one g1,z 0 (by omega),z 1 (by omega)];simp
lemma j5{a' r'}(h:0<r)(h':0<r')(v:jV (jQ a r) a' r'):(a,r)=(a',r'):=by
 have h0:=v 0;have h1:=v 1;have h2:=v (-1);simp only[j2,jp] at h0 h1 h2;norm_num at h0 h1 h2;have e:r'*(a'.im-a.im)=0:=by linarith
 have i1:=sE.1 ((mul_eq_zero.1 e).resolve_left h'.ne');have i2:=sE.1 ((mul_eq_zero.1 (by linarith:r'*(a'.re-a.re)=0)).resolve_left h'.ne');rw[i1,i2] at h1;have i3:=sE.1 ((mul_eq_zero.1 (by linarith:(r'-r)*(r'+r)=0)).resolve_right (by linarith));rw[Prod.mk.injEq];exact⟨Ct i2.symm i1.symm,i3.symm⟩
lemma jK(S:F0 Lb):∀q:R0[X][X],q≠0->(∀u∈S,0<u.2/\jV q u.1 u.2)->2*#S<=q.natDegree:=by induction S using iO with
 |empty=>simp
 |insert u S n ih=>
  intro q h H;let⟨P,Q⟩:=H u (mI ..);obtain⟨g,rfl⟩:=j4 P Q;let g0:g≠0:=by rintro rfl;simp at h
  rw[fo n,jM.natDegree_mul' g0,j3];have:=ih g g0 λw W=>⟨(H w (fO W)).1,jc ((jf (q:=jQ u.1 u.2) (a:=w.1) (r:=w.2) λc=>n (by have:=j5 P (H w (fO W)).1 c;simp at this;rwa[this])).subset λt e=>by have:=(H w (fO W)).2 t;rw[E,evalEval_mul,<-E,<-E] at this;exact(me.1 this).resolve_right e)⟩;omega
lemma jx.mul{p}(h:jx p m)(g:jx q n):jx (p*q) (m+n):=⟨natDegree_mul_le_of_le h.1 g.1,λj=>by rw[coeff_mul];exact natDegree_sum_le_of_forall_le _ _ λx _=>natDegree_mul_le_of_le (h.2 _) (g.2 _)⟩
lemma j6 q a r:Continuous λt=>E q (jp a r t):=by let⟨m,b⟩:=jq q;rw[show(λt=>E q _)=λt=>(jP m q a r).eval t/(1+t^2)^(2*m) from funext λt=>by rw[jE b];field_simp];exact(jP m q a r).continuous.div (by fun_prop) λt=>by positivity
variable{A:F0 C0}{W:F0 (F0 C0)}{p:R0[X][X]}{N:N0}
open SK in
lemma j7(P:Bl W)(M:#W<(m+1)^2):∃p:R0[X][X],p≠0/\jx p m/\BS W (E p):=by
 let⟨j⟩:=Function.Embedding.nonempty_of_card_le (show Ft (Fin (#W+1))<=Ft (Fin (m+1)×Fin (m+1)) by simp;nlinarith);let F (x:C0):ow #W:={toFun:=λv=>∑i:Fin (#W+1),v i*(x.re^((j i).1:N0)*x.im^((j i).2:N0)),map_add':=λv w=>by simp[aM,Fd],map_smul':=λc v=>by simp[fm,ma]};let⟨v,q,b⟩:=XM F rfl P;let f:=∑i:Fin (#W+1),monomial ((j i).2:N0) (monomial ((j i).1:N0) (v i));refine⟨f,λh=>q (funext λi=>?_),⟨natDegree_sum_le_of_forall_le _ _ λi _=>(natDegree_monomial_le _).trans (j i).2.is_le,λk=>by rw[finsetSum_coeff];exact natDegree_sum_le_of_forall_le _ _ λi _=>by rw[coeff_monomial];split_ifs;exacts[(natDegree_monomial_le _).trans (j i).1.is_le,by simp]⟩,?_⟩
 ·have:=cA (λf:R0[X][X]=>(f.coeff (j i).2).coeff (j i).1) h;simp only[f,finsetSum_coeff,coeff_monomial,coeff_zero] at this;rw[sum_eq_single i] at this;simpa using this
  ·intro k _ K;have:j k≠j i:=λe=>K (j.injective e);split_ifs with a
   ·rw[coeff_monomial,iN];exact λe=>this (Pe (iX e) (iX a))
   ·simp
  ·simp
 convert b using 2 with x;simp[f,E,evalEval,eval_finsetSum,F];exact fc rfl λi _=>by ring
structure jZ(A:F0 C0)(W:F0 (F0 C0))(p:R0[X][X])(N:N0):Prop where
 Kw:#W<=N
 s6:∀B∈W,#B*N<=#A sub:∀B∈W,B⊆A
 clear:∀x∈SK.bC W,E p x≠0
 xv:∀x∈A,E p x≠0->x∈SK.bC W
 sep:∀B∈W,∀T∈W,B≠T->∀a r s t,s<=t->jp a r s∈B->jp a r t∈T->∃τ∈SO s t,E p (jp a r τ)=0
def j8(q:R0[X][X])(B:F0 C0):F0 (F0 C0):={B.filter (λx=>0<E q x),B.filter (λx=>E q x<0)}
variable{B T:F0 C0}
lemma j9(a:SK.BS W (E q))(b:B∈W)(h:T∈j8 q B):2*#T<=#B/\T⊆B/\∀x∈T,E q x≠0:=by let H:=a B b;grind[j8]
lemma jZ.step(h:jZ A W p N)(g:SK.BS W (E q)):jZ A (W.biUnion (j8 q)) (p*q) (2*N) where
 Kw:=calc
  _<=∑B∈W,#(j8 q B):=fB
  _<=∑ _B∈W,2:=Fs λB _=>by grind[j8]
  _<=2*N:=by simpa[mC] using Nl 2 h.Kw
 s6:=by intro T c;let⟨B,H,d⟩:=Fb.1 c;rw[<-ma,mC _ 2];exact(Nl N (j9 g H d).1).trans (h.s6 B H)
 sub:=by intro T c;let⟨B,H,d⟩:=Fb.1 c;exact(j9 g H d).2.1.trans (h.sub B H)
 clear:=by intro x X;let⟨T,c,X⟩:=SK.bS.1 X;let⟨B,H,d⟩:=Fb.1 c;let⟨_,J,n⟩:=j9 g H d;rw[E,evalEval_mul];exact mn (h.clear _ (SK.bS.2 ⟨B,H,J X⟩)) (n x X)
 xv:=by
  intro x X n;rw[E,evalEval_mul,Mz] at n;let⟨B,H,i⟩:=SK.bS.1 (h.xv x X n.1);apply SK.bS.2;rcases LG n.2 with e|e
  ·exact⟨B.filter (λy=>E q y<0),Fb.2 ⟨B,H,by simp[j8]⟩,Fm.2 ⟨i,e⟩⟩
  exact⟨B.filter (λy=>0<E q y),Fb.2 ⟨B,H,by simp[j8]⟩,Fm.2 ⟨i,e⟩⟩
 sep:=by
  intro T c U K n a r s t f w y;let⟨B,H,d⟩:=Fb.1 c;let⟨S,u,o⟩:=Fb.1 K;by_cases k:B=S
  ·subst S;let⟨τ,c,e⟩:∃τ∈SO s t,E q (jp a r τ)=0:=by
    simp[j8] at d o;rcases d with rfl|rfl<;>rcases o with rfl|rfl
    ·exact(n rfl).elim
    ·exact intermediate_value_Ioo' f (j6 q a r).continuousOn ⟨(Fm.1 y).2,(Fm.1 w).2⟩
    ·exact iV f (j6 q a r).continuousOn ⟨(Fm.1 w).2,(Fm.1 y).2⟩
    ·exact(n rfl).elim
   exact⟨τ,c,by rw[E,evalEval_mul,<-E,<-E,e,mul_zero]⟩
  let⟨τ,c,e⟩:=h.sep B H S u k a r s t f ((j9 g H d).2.1 w) ((j9 g u o).2.1 y);exact⟨τ,c,by rw[E,evalEval_mul,<-E,<-E,e,zero_mul]⟩
lemma jZ.dj(h:jZ A W p N)(b:B∈W)(c:T∈W)(x)(y:x∈B)(z:x∈T):B=T:=by_contra λn=>let⟨_,H,_⟩:=h.sep _ b _ c n x 0 0 0 lR (by simpa[jp]) (by simpa[jp]);lt_irrefl _ (H.1.trans H.2)
lemma jZ.D(h:jZ A W p N)(M:N<(m+1)^2):∃q U,q≠0/\jx q m/\jZ A U (p*q) (2*N):=by let⟨q,e,b,H⟩:=j7 (W:=W) (λB b T a n=>FD.2 λx X y=>n (h.dj b a x X y)) (h.Kw.trans_lt M);exact⟨q,_,e,b,h.step H⟩
lemma jR A I:∃W p,jZ A W p ((2^I)^2)/\p≠0/\jx p (5*2^I/2):=by induction I with
 |zero=>refine⟨{A},1,⟨by simp,by simp,by simp,by simp[E],λx h _=>by simp[h],by simp⟩,oz,by grind[jx,coeff_one]⟩
 |succ I ih=>
  let⟨W,p,h,n,P⟩:=ih;rw[ps 2 I];generalize 2^I=s at*
  let⟨a,_,j,f,H⟩:=h.D (m:=s) (nW (lS s) two_ne_zero);let⟨b,Y,k,g,d⟩:=H.D (m:=s+s/2) (by rcases Nat.even_or_odd' s with⟨k,rfl|rfl⟩<;>[rw[show 2*k/2=k by omega];rw[show(2*k+1)/2=k by omega]]<;>nlinarith[Nz (k*k)]);exact⟨Y,_,by rw[show(s*2)^2=2*(2*s^2) by ring];exact d,mn (mn n j) k,(⟨((P.mul f).mul g).1.trans (by omega),λj=>(((P.mul f).mul g).2 j).trans (by omega)⟩)⟩
lemma jZ.vs(h:jZ A W p N)(b:jx p m)(a:C0)(R:0<=r):#(W.filter λB=>∃z∈B,Pa (a,r) z)<=4*m+2:=by
 have:#(W.filter λB=>∃z∈B,Pa (a,r) z/\z.re≠a.re-r)<=4*m+1:=by
  rcases R.lt_or_eq with R|R
  ·by_cases v:jV p a r
   ·exact(FZ.2 (filter_eq_empty_iff.2 λB c⟨z,Z,P,q⟩=>h.clear z (SK.bS.2 ⟨B,c,Z⟩) (by rw[<-jo R P q];exact v _))).le.trans (Nz _)
   set S:=W.filter λB=>∃z∈B,Pa (a,r) z/\z.re≠a.re-r;let Q:=(jP m p a r).roots.toFinset;choose! f F using λB(c:B∈S)=>(Fm.1 c).2;let j B:=#(Q.filter (·<jt a r (f B)));have i:∀B∈S,∀T∈S,B≠T->jt a r (f B)<=jt a r (f T)->j B<j T:=by intro B c T d n l;let⟨Y,P,q⟩:=F B c;let⟨Z,P',q'⟩:=F T d;let⟨τ,K,e⟩:=h.sep B (Fm.1 c).1 T (Fm.1 d).1 n a r _ _ l (by rwa[jo R P q]) (by rwa[jo R P' q']);exact card_lt_card ((ssubset_iff_of_subset λx X=>Fm.2 ⟨(Fm.1 X).1,(Fm.1 X).2.trans_le l⟩).2 ⟨τ,Fm.2 ⟨MF.2 ((PR (mt (jv b).2 v)).2 (by simp[IsRoot,jE b,e])),K.2⟩,λe=>lt_asymm K.1 (Fm.1 e).2⟩)
   calc #S<=#(range (#Q+1)):=Fl j (λB _=>FR.2 (Nu (FF _ _))) λB c T d e=>by_contra λn=>(Lt (jt a r (f B)) (jt a r (f T))).elim (λl=>(i B c T d n l).ne e) λl=>(i T d B c (Ne.s n) l).ne e.symm
    _<=_:=by rw[cr];exact tS ((Mt _).trans ((Pc _).trans jD))
  ·subst R;exact(FZ.2 (filter_eq_empty_iff.2 λB c⟨z,Z,P,q⟩=>q (by rw[sE.1 (norm_eq_zero.1 (show ‖z-a‖=0 from P))];simp))).le.trans (Nz _)
 calc
  _<=#((W.filter λB=>∃z∈B,Pa (a,r) z/\z.re≠a.re-r)∪W.filter λB=>⟨a.re-r,a.im⟩∈B):=Fc λB c=>by
   rcases Fm.1 c with⟨c,z,Z,P⟩;by_cases q:z.re=a.re-r
   ·exact Fr _ (Fm.2 ⟨c,jw P q▸Z⟩)
   exact Fu _ (Fm.2 ⟨c,z,Z,P,q⟩)
  _<=_:=(FU _ _).trans (al this (nD.2 λB c T d=>h.dj (Fm.1 c).1 (Fm.1 d).1 _ (Fm.1 c).2 (Fm.1 d).2))
lemma jh{b C z1 z2 K m s M l t:N0}(F1:b<=C+z1+z2)(F2:s^2*l^2*C<=(l*s^2+t*b)*(M*(4*m+2)))(F3:z1*l<=z1+M*(4*m+1))(F4:z2<=2*K^2)(F5:2*K<=m)(F6:m<=5*s/2)(s1:0<s)(F7:24*t*M<=s*l^2)(F8:s=1\/s*l^2<48*t*M)(F9:12*t<=l)(t1:0<t)(lM:l<=M):b*l^3<=(24*t)^2*(4*t*l^2*M+8*M^2):=by
 have l1:12<=l:=by omega
 have A:2*l*C<=24*M*s+b*l:=by have:=F2.trans (Nm (l*s^2+t*b) (Nm M (show 4*m+2<=12*s by omega)));have h2:=Nm (b*s) F7;refine No (?_:s^2*l*(2*l*C)<=s^2*l*(24*M*s+b*l)) (nP (pP s1 2) (by omega));linarith
 have B:11*(z1*l)<=132*(M*s):=by have:=Nm z1 l1;have:=Nm M (show 4*m+1<=11*s by omega);linarith
 have D:8*z2<=25*s^2:=by have:=NM F5 F5;have:=NM (show 2*m<=5*s by omega) (show 2*m<=5*s by omega);linarith
 have G:8*(b*l)<=384*(M*s)+50*(s^2*l):=by have:=Nl l F1;have:=Nl l D;linarith
 have H:8*(b*l^3)<=384*(M*s*l^2)+50*(s^2*l^3):=by have:=Nl (l^2) G;linarith
 rcases F8 with rfl|F8
 ·have:=Nm (l^2) lM;have:=Nl (l^2*M) (Nat.one_le_pow 3 t t1);have:=Nz (t^2*M^2);have:=Nz (l^2*M);linarith
 have I1:=Nm (384*t*M) F8.le;have I2:=((Nl (s^2*l^3) F9).trans (lE (by ring:l*(s^2*l^3)=(s*l^2)*(s*l^2)))).trans (Nat.mul_self_le_mul_self F8.le);have J:96*t*(b*l^3)<=96*t*(4608*t*M^2):=by have:=Nm t H;have:=Nz (t^2*M^2);linarith
 have:=No J (by positivity);have:=Nl (4608*M^2) (NS two_ne_zero t);have:=Nz (l^2*t^3*M);linarith
lemma jy{p}(U:F0 Lb)(R:∀u∈U,0<=u.2)(b:jx p m)(T:F0 C0)(H:∀x∈T,E p x=0):∑x∈T,#(U.filter λu=>Pa u x)<=#U*(4*m+1)+∑x∈T,#((U.filter λu=>0<u.2/\jV p u.1 u.2).filter λu=>Pa u x):=calc
 _<=∑x∈T,(#((U.filter λu=>¬(0<u.2/\jV p u.1 u.2)).filter λu=>Pa u x)+#((U.filter λu=>0<u.2/\jV p u.1 u.2).filter λu=>Pa u x)):=Fs λx _=>(Fc λu H=>by grind).trans (FU _ _)
 _=(∑u∈U.filter λu=>¬(0<u.2/\jV p u.1 u.2),#(T.filter (Pa u)))+_:=by rw[Fd];congr 1;simp only[fF];exact fT
 _<=_:=Nd ((sum_le_card_nsmul _ _ _ λu K=>j0 (R u (Fm.1 K).1) b (Fm.1 K).2 _ λz Z=>⟨(Fm.1 Z).2,H z (Fm.1 Z).1⟩).trans (by rw[sm];exact Nl _ (FF _ _))) _
lemma jI{l t:N0}(U:F0 Lb)(B:F0 C0)(R:∀u∈U,0<=u.2)(h:∀x∈B,l<=#(U.filter λu=>Pa u x))(g:∀x∈B,∀y∈B,x≠y->#(U.filter λu=>Pa u x/\Pa u y)<=t)(L:12*t<=l)(T:0<t):#B*l^3<=(24*t)^2*(4*t*l^2*#U+8*#U^2):=by
 rcases B.eq_empty_or_nonempty with rfl|⟨x0,X0⟩;·simp
 have lM:l<=#U:=(h x0 X0).trans (FF _ _);obtain⟨I,i1,i2⟩:∃I,24*t*#U<=2^I*l^2/\(I=0\/2^I*l^2<48*t*#U):=by
  have e:∃I,24*t*#U<=2^I*l^2:=⟨24*t*#U,(Nf).le.trans (Nr _ (by nlinarith))⟩;refine⟨tN e,tf e,?_⟩;rcases NQ (tN e) with z|z;·exact .inl z
  have:=aT e (show tN e-1<tN e by omega);push_neg at this;right;rw[show tN e=tN e-1+1 by omega,ps];linarith
 obtain⟨W,p,Z,p0,b⟩:=jR B I;have s1:=Nat.two_pow_pos I;have F8:2^I=1\/2^I*l^2<48*t*#U:=i2.imp (λe=>by simp[e]) id;generalize 2^I=s at i1 F8 Z b s1;set Uc:=U.filter λu=>0<u.2/\jV p u.1 u.2;set Zp:=B.filter λx=>E p x=0;refine jh (C:=∑c∈W,#c) (z1:=#(Zp.filter λx=>#(Uc.filter λu=>Pa u x)<2)) (z2:=#(Zp.filter λx=>¬#(Uc.filter λu=>Pa u x)<2)) (K:=#Uc) (m:=5*s/2) ?_ ?_ ?_ ?_ ?_ lR s1 i1 F8 L T lM
 ·rw[aa,FA];calc #B<=#(SK.bC W∪Zp):=Fc λx X=>by by_cases e:E p x=0;exacts[Fr _ (Fm.2 ⟨X,e⟩),Fu _ (Z.xv x X e)]
   _<=_:=(FU _ _).trans (Nd fB _)
 ·calc s^2*l^2*∑c∈W,#c=∑c∈W,s^2*(#c*l^2):=by rw[fm];exact fc rfl λc _=>by ring
   _<=∑c∈W,#(U.filter λu=>∃x∈c,Pa u x)*(l*s^2+t*#B):=Fs λc C=>by have:=jl c U (λx u=>Pa u x) (λx X y Y n=>g x (Z.sub c C X) y (Z.sub c C Y) n) (λx X=>h x (Z.sub c C X));have:=Nm (s^2) this;have:=Nm (#(U.filter λu=>∃x∈c,Pa u x)*t) (Z.s6 c C);linarith
   _=(l*s^2+t*#B)*∑u∈U,#(W.filter λc=>∃x∈c,Pa u x):=by rw[<-sM,mC];congr 1;simp only[fF];exact fT
   _<=_:=Nm _ (by simpa using Fs λu H=>Z.vs b u.1 (R u H))
 ·calc _<=∑x∈_,#(U.filter λu=>Pa u x):=by simpa[mC] using Fs λx X=>h x (Fm.1 (Fm.1 X).1).1
   _<=#U*(4*(5*s/2)+1)+∑x∈Zp.filter λx=>#(Uc.filter λu=>Pa u x)<2,1:=(jy U R b _ λx X=>(Fm.1 (Fm.1 X).1).2).trans (NA (Fs λx X=>nf (Fm.1 X).2) _)
   _=_:=by rw[FN,sm,mo,Ac]
 ·calc
   _<=#(Uc.offDiag.biUnion λv=>Zp.filter λx=>Pa v.1 x/\Pa v.2 x):=Fc λx X=>by obtain⟨u,U1,v,V1,n⟩:=oc.1 (tT.1 (Fm.1 X).2);exact Fb.2 ⟨(u,v),Fo.2 ⟨(Fm.1 U1).1,(Fm.1 V1).1,n⟩,Fm.2 ⟨(Fm.1 X).1,(Fm.1 U1).2,(Fm.1 V1).2⟩⟩
   _<=∑v∈Uc.offDiag,2:=fB.trans (Fs λv jV=>wP (Fo.1 jV).2.2 λx X=>(Fm.1 X).2)
   _<=_:=by rw[FN,oD,sm];have:=NB (#Uc*#Uc) #Uc;nlinarith
 ·exact(jK Uc p p0 λu H=>(Fm.1 H).2).trans b.1
lemma jJ{t:N0}(U:F0 Lb)(B:F0 C0)(R:∀u∈U,0<=u.2)(g:∀x∈B,∀y∈B,x≠y->#(U.filter λu=>Pa u x/\Pa u y)<=t)(I:N0):2*(2^I)^2*∑x∈B,#(U.filter λu=>Pa u x)<=(2^I)^2*(58*#U*2^I+3*#B+4*(2^I)^2)+t*#B^2:=by
 obtain⟨W,p,Z,p0,b⟩:=jR B I;have s1:=Nat.two_pow_pos I;generalize 2^I=s at Z b s1⊢;set Uc:=U.filter λu=>0<u.2/\jV p u.1 u.2;set Zp:=B.filter λx=>E p x=0;have S1:(∑x∈B,#(U.filter λu=>Pa u x))<=(∑c∈W,∑x∈c,#(U.filter λu=>Pa u x))+∑x∈Zp,#(U.filter λu=>Pa u x):=by have:=sum_biUnion (s:=W) (t:=id) (f:=λx=>#(U.filter λu=>Pa u x)) (λc C d D n=>FD.2 λx X Y=>n (Z.dj C D x X Y));simp only[id] at this;rw[<-this];calc _<=∑x∈W.biUnion id∪Zp,#(U.filter λu=>Pa u x):=sO λx X=>by by_cases e:E p x=0;exacts[Fr _ (Fm.2 ⟨X,e⟩),Fu _ (Z.xv x X e)]
   _<=_:=(NR _ _).trans (sum_union_inter).le
 have S2:2*s^2*(∑c∈W,∑x∈c,#(U.filter λu=>Pa u x))<=3*s^2*(#U*(4*(5*s/2)+2))+t*#B^2:=by
  have A:∀c∈W,2*∑x∈c,#(U.filter λu=>Pa u x)<=3*#(U.filter λu=>∃x∈c,Pa u x)+t*#c^2:=λc C=>jg c U (λx u=>Pa u x) λx X y Y n=>g x (Z.sub c C X) y (Z.sub c C Y) n;have H:(∑c∈W,#(U.filter λu=>∃x∈c,Pa u x))<=#U*(4*(5*s/2)+2):=by rw[show(∑c∈W,#(U.filter λu=>∃x∈c,Pa u x))=∑u∈U,#(W.filter λc=>∃x∈c,Pa u x) by simp only[fF];exact fT];simpa using Fs λu H=>Z.vs b u.1 (R u H)
  have Q:s^2*∑c∈W,#c^2<=#B^2:=by refine No (?_:s^2*(s^2*∑c∈W,#c^2)<=s^2*#B^2) (by positivity);calc _=∑c∈W,(#c*s^2)^2:=by rw[fm,fm];exact fc rfl λc _=>by ring
    _<=∑c∈W,#B^2:=Fs λc C=>Np (Z.s6 c C) 2
    _<=_:=by rw[FN,sm];exact Nl _ Z.Kw
  calc _=s^2*∑c∈W,2*∑x∈c,#(U.filter λu=>Pa u x):=by rw[<-fm];ring
   _<=s^2*∑c∈W,(3*#(U.filter λu=>∃x∈c,Pa u x)+t*#c^2):=Nm _ (Fs A)
   _=3*s^2*(∑c∈W,#(U.filter λu=>∃x∈c,Pa u x))+t*(s^2*∑c∈W,#c^2):=by rw[Fd,<-fm,<-fm];ring
   _<=_:=Na (Nm _ H) (Nm _ Q)
 have S3:2*∑x∈Zp,#(U.filter λu=>Pa u x)<=2*(#U*(4*(5*s/2)+1))+(3*#B+2*#Uc^2):=by
  have:∑x∈Zp,#(U.filter λu=>Pa u x)<=#U*(4*(5*s/2)+1)+∑x∈Zp,#(Uc.filter λu=>Pa u x):=jy U R b Zp λx X=>(Fm.1 X).2;have:2*∑x∈Zp,#(Uc.filter λu=>Pa u x)<=3*#B+2*#Uc^2:=by simp only[fF];rw[fT];simpa only[fF] using(jg Uc Zp (λu x=>Pa u x) (t:=2) λu _ v _ n=>wP n λx X=>(Fm.1 X).2).trans (Nd (Nm _ ((FF _ _).trans (FF _ _))) _)
  omega
 have K:=(jK Uc p p0 λu H=>(Fm.1 H).2).trans b.1;have Y:16*#Uc^2<=25*s^2:=by nlinarith[NM (show 2*(5*s/2)<=5*s by omega) (show 2*(5*s/2)<=5*s by omega),NM K K]
 calc 2*s^2*∑x∈B,#(U.filter λu=>Pa u x)<=2*s^2*((∑c∈W,∑x∈c,#(U.filter λu=>Pa u x))+∑x∈Zp,#(U.filter λu=>Pa u x)):=Nm _ S1
  _=2*s^2*(∑c∈W,∑x∈c,#(U.filter λu=>Pa u x))+s^2*(2*∑x∈Zp,#(U.filter λu=>Pa u x)):=by ring
  _<=(3*s^2*(#U*(4*(5*s/2)+2))+t*#B^2)+s^2*(2*(#U*(4*(5*s/2)+1))+(3*#B+2*#Uc^2)):=Na S2 (Nm _ S3)
  _<=_:=by have:=Nm (3*s^2*#U) (show 4*(5*s/2)+2<=12*s by omega);have:=Nm (2*s^2*#U) (show 4*(5*s/2)+1<=11*s by omega);have:=Nm (s^2) Y;have:=Nz (s^4);linarith
end Q7
open Sw.Circle
def cQ(A:F0 C0) t:=∀x y:C0,x≠y->#(A.filter λa=>‖x-a‖=‖y-a‖)<=t
def gh(A:F0 C0)(D:F0 R0)(x:C0):=A.filter λa=>‖x-a‖∈D
def d3 A D x:=#(gh A D x)
def Ru(D:F0 R0):=∀d∈D,0<=d
variable{A:F0 C0}{D:F0 R0}{t:N0}
namespace Q7
lemma dP A D x:d3 A D x=#((A×ˢD).filter λu=>Pa u x):=by unfold d3 gh;rw[fF,fF,fP];exact fc rfl λa _=>by simp[Pa,Ec]
lemma cP D(a:cQ A t){x y}(h:x≠y):#((A×ˢD).filter λu=>Pa u x/\Pa u y)<=t:=by
 refine lT (Fl Pf ?_ ?_) (a x y h)
 ·intro u j;let⟨j,X,Y⟩:=Fm.1 j;exact Fm.2 ⟨(Fp.1 j).1,Eq.t X (Eq.s Y)⟩
 ·intro u j v S e;grind[Pa]
end Q7
end
end Sw
end
section
namespace Sw
section
variable{A B:F0 C0}{D:F0 R0}{a n C h t l r k:N0}
lemma D9 A D x:d3 A D x<=#A:=FF ..
def bound t a C:=(24*t)^2*(4*t*a^2*(a*C)+8*(a*C)^2)
lemma Uh(T:0<t)(c:cQ A t)(d:Ru D)(H:#A<=a*n)(e:#D<=C*n)(L:12*t<=l)(b:∀x∈B,l<=d3 A D x):#B*l^3<=bound t a C*n^4:=by
 rcases B.eN with h|⟨x,X⟩
 ·simp[h]
 let h:=(b _ X).t ((D9 ..).t H);calc _<=(24*t)^2*(4*t*l^2*(#A*#D)+8*(#A*#D)^2):=by have:=Q7.jI (A×ˢD) B (λu j=>d _ (Fp.1 j).2) (λx X=>Q7.dP A D x▸b x X) (λx _ y _=>Q7.cP D c) L T;rwa[FC] at this
  _<=(24*t)^2*(4*t*(a*n)^2*(a*n*(C*n))+8*(a*n*(C*n))^2):=by gcongr
  _=_:=by unfold bound;ring
lemma rch(T:0<t)(f:cQ A t)(i:Ru D)(d:#A<=a*n)(e:#D<=C*n)(b:0<r)(m:12*t*r<=n)(g:∀x∈B,n<=r*d3 A D x):#B<=bound t a C*(2*r)^3*n:=by
 let k:=n/r;let H:r*k<=n:=Nv _ _;let c:n<=2*r*k:=by
  let j:n<r*(k+1):=by rw[mC];exact(NI b).1 (lS k)
  nlinarith
 let u:=Uh T f i d e ((NV b).2 m) (B:=B) (λx X=>Lm (H.t (g _ X)) b);apply lL _ (pP (show n>0 by nlinarith) 3);calc _<=#B*(2*r*k)^3:=by gcongr
  _=#B*k^3*(2*r)^3:=by ring
  _<=_:=Nl _ u
  _=_:=by ring
end
section
variable{ι J:Type*}
section
lemma swt S(T:_)(p:ι->J->Prop)[∀i j,Decidable (p i j)]:(∑i∈S,#(T.filter (p i)))=∑j∈T,#(S.filter λi=>p i j):=by simp only[fF];exact fT
lemma uw S(f:ι->N0){b}(h:∀i∈S,f i<=b):(∑i∈S,f i)<=#S*b:=by simpa using Fs h
lemma l7 S(f:ι->N0){b}(h:∀i∈S,b<=f i):#S*b<=∑i∈S,f i:=by simpa using Fs h
structure YJ(D:F0 R0)(n:N0)(A:F0 C0):Prop where
 s3:#A=n
 f5:cQ A 2
 c5:∀x∈A,∀y∈A,‖x-y‖∈D
def wJ(F:F0 ι)(X:ι->F0 C0) z:=#(F.filter λi=>z∈X i)
def Hv(F:F0 ι) X(U:F0 C0) r:=U.filter λz=>#F<=r*wJ F X z
variable{F:F0 ι}{X:ι->F0 C0}{U A:F0 C0}{D:F0 R0}{n h t r:N0}
lemma t5(F:F0 ι) X V:(∑z∈V,wJ F X z)=∑i∈F,#(X i∩V):=by unfold wJ;rw[swt V F _];exact fc rfl λi _=>by congr 1;grind
lemma yL(f:F.Nonempty)(x:∀i∈F,#(X i∩A)<=t)(w:∀z∈A,#F<=r*wJ F X z):#A<=r*t:=by apply lL _ (fC.2 f);calc _<=_:=l7 _ _ w
 _=r*∑i∈F,#(X i∩A):=by rw[<-fm,t5]
 _<=r*(#F*t):=Nm _ (uw _ _ x)
 _=_:=by ring
lemma Hs(f:F.Nonempty)(c:∀i∈F,YJ D n (X i)):#(Hv F X U r)<=r*n:=by apply yL f _ (λz Z=>(Fm.1 Z).2);exact λi hi=>(Fc FL).t (c i hi).s3.le
lemma vY(f:F.Nonempty)(c:∀i∈F,YJ D n (X i)):cQ (Hv F X U r) (2*r):=λx y e=>by rw[mC];apply yL f _ (λz Z=>(Fm.1 (Fm.1 Z).1).2);intro i h;refine lT (Fc ?_) ((c _ h).f5 _ _ e);grind
lemma ql(F:F0 ι) X U r:r*(∑z∈U \ Hv F X U r,wJ F X z)<=#U*#F:=by rw[fm];refine(uw _ _ (b:=#F) ?_).t (Nl _ (Fc fS));intro z Z;let⟨Z,e⟩:=tD.1 Z;exact ln λh=>e (Fm.2 ⟨Z,h.le⟩)
end
end
section
variable{ι:Type*}{F:F0 ι}{X:ι->F0 C0}{U A:F0 C0}{D:F0 R0}{a n C h t r:N0}
def f6 C:=29*C+6
lemma Hy(F:F0 ι) X(U:F0 C0)(h:r<=t):Hv F X U r⊆Hv F X U t:=by intro z Z;let⟨Z,e⟩:=Fm.1 Z;exact Fm.2 ⟨Z,e.t (Nl _ h)⟩
lemma yR(d:#D<=C*n)(b:Ru D)(hu:#U<=h^3*n)(J:F.Nonempty)(L:∀i∈F,YJ D n (X i))(c:0<h)(f:h<=n)(g:0<r)(H:A⊆Hv F X U (2*r))(M:∀x∈A,r*wJ F X x<=#F):(∑x∈A,wJ F X x*d3 U D x)<=2*f6 C*h^2*n^2*#F:=by
 let e:(∑x∈A,d3 U D x)<=f6 C*(2*r)*h^2*n^2:=by
  refine lT (sO H) ?_;let a:=Hv F X U (2*r);let t:#a<=2*r*n:=Hs J L;let u:cQ a (2*(2*r)):=vY J L;rw[(λa B D=>(by unfold d3 gh;rw[swt B a _];exact fc rfl λy _=>by simp_rw[nS y]:∑x∈B,d3 a D x=∑x∈a,d3 B D x))];simp only[Q7.dP];have i1:=Nw 2 (show h^2≠0 by positivity);have i2:h^2<2^tg 2 (h^2)*2:=by rw[<-ps];exact NW (by norm_num) _
  have q:=Q7.jJ (a×ˢD) U (λu j=>b _ (Fp.1 j).2) (λx _ y _=>Q7.cP D u) (tg 2 (h^2));rw[FC] at q;generalize 2^tg 2 (h^2)=s at i1 i2 q;have s0:0<s:=by omega
  refine No (q.trans ?_) (show 0<2*s^2 by positivity);have e1:#a*#D*s<=2*r*C*n^2*h^2:=(NM (NM t d) i1).trans (lE (by ring));have e5:=Nl (h^2*n^2) (show 1<=r from g);have e2:#U<=r*(h^2*n^2):=by have:=Nm (h^2*n) f;linarith
  have e3:s^2<=r*(h^2*n^2):=by have:=NM i1 i1;have:=Nm (h^2) (NM f f);linarith
  have e4:#U^2<=4*s^2*(h^2*n^2):=by have:=NM hu hu;have:=Nl (h^2*n^2) (NM i2.le i2.le);linarith
  have:=Nm (58*s^2) e1;have:=Nm (3*s^2) e2;have:=Nm (4*s^2) e3;have:=Nm (4*r) e4;have:=Nz (s^2*r*h^2*n^2);unfold f6;linarith
 apply Lm _ g;rw[fm];calc _<=∑x∈A,#F*d3 U D x:=Fs λx j=>by rw[<-ma];exact Nl _ (M _ j)
  _=#F*∑x∈A,d3 U D x:=(fm _ _ _).s
  _<=_:=Nm _ e
  _=_:=by ring
end
section
variable{a C h t r m j:N0}
def sto C j:=(40*f6 C*(12*j+12)+4)*(12*j+12)
def t9 C j:=(2^sto C j)^3
lemma ke(h:sto C j<=m):∃a< m,4*(3*m+2)*f6 C*(2^m)^2<=(2^a)^3/\(3*m+1)*j+(9*j+3)*a<=(9*j+3)*m:=by
 let r:=12*j+12;let v:=m/r;let c:0<r:=by omega
 let hv:40*f6 C*r+4<=v:=(NV c).2 h;let x:4<=v:=by omega
 let M:r*v<=m:=Nv _ _;let f:m<=2*r*v:=by nlinarith[(NI c).1 (lS v)]
 let H:4*(3*m+2)*f6 C<=2^v:=by
  refine lT ?_ (let g:=x;show v^2<=2^v by induction v,g using Nat.le_induction with
   |base=>simp|succ v hm ih=>rw[ps 2 v];nlinarith);let L:1<=m:=by nlinarith
  calc _<=20*m*f6 C:=Nl _ (by omega)
   _<=20*(2*r*v)*f6 C:=by gcongr
   _=40*f6 C*r*v:=by ring
   _<=v*v:=Nl _ (by omega)
   _=_:=by ring
 let a:=2*m/3+v;let b:a*3<=2*m+3*v:=by grind
 unfold r at M;refine⟨a,by nlinarith,?_,?_⟩
 ·rw[<-pM,<-pM];exact(Nl _ H).t ((pa 2 v (m*2)).ge.t (NL (by simp) (by omega)))
 ·nlinarith
end
section
variable{ι J:Type*}{F:F0 ι}{X:ι->F0 C0}{U A:F0 C0}{D:F0 R0}{a n C h t l r k m j:N0}
lemma pea(H:F.Nonempty)(f:ι->N0){b}(h:#F*b<=r*(∑i∈F,f i)):∃i∈F,b<=r*f i:=by let⟨i,p,e⟩:=F.mi f H;refine⟨i,p,Lm ?_ (fC.2 H)⟩;exact h.t ((Nm r (uw _ _ e)).t (lE (by ring)))
def Ov(X:ι->F0 C0)(z:ι×ι):=#(X z.1∩X z.2)
def pr(F:F0 ι) X n r:=(F×ˢ F).filter λz=>n<=r*Ov X z
lemma Px(H:0<n)(u:#U<=h*n)(L:∀i∈F,#(X i)<=n)(M:∀i∈F,n<=r*#(X i∩U)):#F^2<=2*(r^2*h)*#(pr F X n (2*(r^2*h))):=by
 rw[sq,<-FC];apply let a:=F×ˢ F;let d:=r^2*h;let g:=H;let j:=Ov X;λ(B:∀i∈a,j i<=n)(h:#a*n<=d*(∑i∈a,j i))=>by
  let G:=a.filter λi=>n<=2*d*j i;let H:G⊆a:=Ff _ _;let x:2*d*(∑i∈a \ G,j i)<=#a*n:=by rw[fm];refine(uw _ _ (b:=n) ?_).t (Nl _ (Fc fS));grind
  let y:2*d*(∑i∈G,j i)<=2*d*#G*n:=by rw[ma _ #G];exact Nm _ (uw _ _ (λi T=>B _ (H T)))
  rw[<-tF H] at h;change #a<=2*d*#G;exact lL (by grind) g
 ·intro p t;exact(Fc FL).t (L _ (Fp.1 t).1)
 let e:#F*n<=r*(∑z∈U,wJ F X z):=by rw[t5,fm];exact l7 _ _ M
 let Z:(∑z∈U,wJ F X z)^2<=#U*(∑z∈U,(wJ F X z)^2):=by simpa using Ss (s:=U) (f:=wJ F X)
 apply lL _ H;calc _=(#F*n)^2:=by rw[FC];ring
  _<=_:=Np e 2
  _<=r^2*(h*n*(∑p∈F×ˢ F,Ov X p)):=by rw[mP];exact Nm _ (Z.t (NM u (by
   let e (z):(wJ F X z)^2=#((F×ˢ F).filter λp=>z∈X p.1∩X p.2):=by rw[sq,wJ,<-FC];congr 1;ext p;simp[Fp];tauto
   simp_rw[e];rw[swt U _ _];exact Fs λp _=>Fc (λz Z=>(Fm.1 Z).2))))
  _=_:=by ring
def t6 C j:=2*(1^2*t9 C j)
lemma Ew(d:#D<=C*n)(b:Ru D)(u:∀i∈F,YJ D n (X i))(M:F.Nonempty)(f:∀i∈F,X i⊆U)(E:#U<=(2^m)^3*n)(H:2^m<=n)(j:N0):∃G⊆F,G.Nonempty/\#F^j<=2^((9*j+3)*m)*#G^j/\∃i∈G,#G<=t6 C j*#(G.filter λk=>n<=t6 C j*#(X i∩X k)):=by
 let⟨G,g,J,T,V,v,K⟩:=(let l:=d;let p:=b;let t:=H;show ∃G⊆F,G.Nonempty/\#F^j<=2^((9*j+3)*m)*#G^j/\∃V:F0 C0,#V<=t9 C j*n/\∀i∈G,X i⊆V by induction m using Nat.strong_induction_on generalizing F U with
  |h m ih=>
   by_cases h:sto C j<=m
   ·let⟨a,c,b,B⟩:=ke h;let w:=l;let y:=E;let I:=M;let N:=f;let⟨G,g,J,T,V,v,K⟩:∃G⊆F,G.Nonempty/\#F<=2^(3*m+1)*#G/\∃V:F0 C0,#V<=4*(3*m+2)*f6 C*(2^m)^2*n/\∀i∈G,X i⊆V:=(by
    let⟨z,Z,h⟩:∃z∈Hv F X U (2^(3*m+1)),d3 U D z<=4*(3*m+2)*f6 C*(2^m)^2*n:=by
     let V:=Hv F X U (2^(3*m+1));let f:#F*n<=2*∑z∈V,wJ F X z:=by unfold V;rw[pS,mC 3 m,pM];exact(let a:=(2^m)^3;let e:0<a:=(by aesop);show #F*n<=2*(∑z∈Hv F X U (2*a),wJ F X z) by
       let H:2*(∑z∈U \ Hv F X U (2*a),wJ F X z)<=#F*n:=by apply Lm _ e;calc
        _=2*a*(∑z∈U \ Hv F X U (2*a),wJ F X z):=by ring
        _<=_:=((ql F X U (2*a)).t (Nl _ y))
        _=_:=by ring
       let M:(∑z∈U \ Hv F X U (2*a),wJ F X z)+(∑z∈Hv F X U (2*a),wJ F X z)=#F*n:=(tF (Ff ..)).t (by rw[t5];exact(fc rfl (λi hi=>by rw[eL.2 (N _ hi),(u _ hi).s3])).t (by simp));omega)
     let a:=2^m;let g:0<a:=(by grind);let l:=3*m+1;let T:(∑x∈Hv F X U (2^l),wJ F X x*d3 U D x)<=(l+1)*(2*f6 C*a^2*n^2*#F):=by induction l with
      |zero=>rw[Nat.zero_add,oM,pz];exact yR w p y I u g t (r:=1) (by simp) (Hy _ _ _ (by simp)) (λx _=>by rw[oM];exact FF _ _)
      |succ l ih=>rw[pS,aM _ 1,oM];let N:=Hy F X U (show 2^l<=2*(2^l) by simp);rw[<-tF N,Ac];refine Na ih (yR w p y I u g t (by simp) fS ?_);intro x f;let⟨z,e⟩:=tD.1 f;exact ln λa=>e (Fm.2 ⟨(Fm.1 z).1,a.le⟩)
     let L:=4*(3*m+2)*f6 C*(2^m)^2*n;by_contra! h;let H:∑z∈V,wJ F X z*(L+1)<=∑z∈V,wJ F X z*d3 U D z:=Fs λz Z=>Nm _ (h z Z);rw[<-sM] at H;let p:#F*n*(L+1)<=#F*n*L:=by calc
       _<=_:=Nl _ f
       _=2*((∑z∈V,wJ F X z)*(L+1)):=by ring
       _<=_:=Nm 2 (H.t T)
       _=_:=by grind
     have:0<#F*n:=nP (fC.2 I) ((by positivity:0<2^m).te t);exact(Nat.not_succ_le_self L) (Lm p this)
    let M:=(Fm.1 Z).2;refine⟨F.filter _,Ff _ _,fC.1 (Ns (lO (fC.2 I) M)),M,gh U D z,h,?_⟩;intro i hi x H;let⟨hi,Z⟩:=Fm.1 hi;exact Fm.2 ⟨N i hi H,(u i hi).c5 _ Z _ H⟩);let⟨S,s,q,H,L⟩:=ih a c (λi hi=>u i (g hi)) J K (v.t (Nl n b)) ((NL (by simp) c.le).t t);refine⟨S,s.t g,q,?_,L⟩;calc _<=_:=Np T j
     _=2^((3*m+1)*j)*#G^j:=by rw[mP,pM]
     _<=_:=Nm _ H
     _=2^((3*m+1)*j+(9*j+3)*a)*#S^j:=by grind
     _<=_:=Nl _ (NL (by simp) B)
   ·refine⟨F,Subset.rfl,M,Nt _ (by simp),U,E.t ?_,f⟩;exact Nl _ (Np (NL (by simp) (nE.1 h).le) 3));refine⟨G,g,J,T,(let e:=t6 C j;let A:=(Px (X:=X) (r:=1) ((by positivity:0<2^m).te H) v (λi hi=>(u i (g hi)).s3.le) ?_);by rw[pr,fF,fP,sq] at A;unfold Ov at A;simp only[fF];exact pea J _ A)⟩;intro i hi;rw[oM,eL.2 (K i hi),(u i (g hi)).s3]
end
section
variable{ι:Type*}{F:F0 ι}{X Y:ι->F0 C0}{U A:F0 C0}{D:F0 R0}{a n C h t r j:N0}
def lnd t a C r:=bound t a C*(2*r)^3
lemma vJ(T:0<t)(H:0<a)(hc:0<C)(b:0<r):0<lnd t a C r:=by unfold lnd bound;positivity
lemma ja(T:0<t)(H:cQ A t)(e:Ru D)(c:#A<=a*n)(d:#D<=C*n)(g:0<r)(f:12*t*r<=n)(u:∀i∈F,YJ D n (Y i))(J:∀i∈F,n<=r*#(Y i∩A)):#(F.biUnion Y)<=lnd t a C r*n:=rch T H e c d g f λx b=>by let⟨i,S,b⟩:=Fb.1 b;refine(J i S).t (Nm _ (Fc ?_));intro z Z;let⟨Z,H⟩:=fi.1 Z;exact Fm.2 ⟨H,(u i S).c5 _ b _ Z⟩
def EB h C r:=lnd (2*(4*r*h)) (4*r*h) C (2*r)
def Xn h r:=12*(2*(4*r*h))*(2*r)
lemma Tra(e:0<h)(f:0<r)(c:Ru D)(d:#D<=C*n)(b:Xn h r<=n)(L:#U<=h*n)(J:F.Nonempty)(u:∀i∈F,YJ D n (X i))(M:∀i∈F,YJ D n (Y i))(x:∀i∈F,X i⊆U)(y:∀i∈F,n<=r*#(Y i∩X i)):∃G⊆F,#F<=2*#G/\#(G.biUnion Y)<=EB h C r*n:=by
 let H:0<n:=lO (by unfold Xn;positivity) b;let⟨G,g,T,h⟩:∃G⊆F,#F<=2*#G/\∀i∈G,n<=2*r*#(Y i∩Hv F X U (4*r*h)):=by
  let a:=H;let j:=e;let V:=Hv F X U (4*r*h);let G:=F.filter λi=>n<=2*r*#(Y i∩V);let b:G⊆F:=Ff _ _;refine⟨G,b,?_,λi hi=>(Fm.1 hi).2⟩;let d (i)(hi:i∈F \ G):n<=2*r*#(X i∩(U \ V)):=by
   let⟨hi,T⟩:=tD.1 hi;let u:#(Y i∩X i)<=#(Y i∩V)+#(X i∩(U \ V)):=by
    refine lT (Fc ?_) (FU _ _);intro z Z;let⟨y,Z⟩:=fi.1 Z;by_cases h:z∈V
    ·exact Fu _ (fi.2 ⟨y,h⟩)
    ·exact Fr _ (fi.2 ⟨Z,tD.2 ⟨x i hi Z,h⟩⟩)
   linarith only[(lN λh=>T (Fm.2 ⟨hi,h⟩)),(y i hi).t (Nm r u)]
  let c:=(ql F X U (4*r*h)).t (Nl _ L);let H:2*(2*r*(∑i∈F,#(X i∩(U \ V))))<=#F*n:=by apply Lm _ j;rw[<-t5];exact(lE (by grind)).t (c.t (lE (by ring)))
  let B:#(F \ G)*n<=2*r*(∑i∈F,#(X i∩(U \ V))):=by rw[fm];exact(l7 _ _ d).t (sO fS)
  let t:2*#(F \ G)<=#F:=lL (by grind) a;rw[cS b] at t;omega
 exact⟨G,g,T,ja (by aesop) (vY J u) c (Hs J u) d (by grind) b (λi hi=>M i (g hi)) h⟩
end
end Sw
namespace Sw.oo
section
abbrev M0:=C0×C0
def unit(g:M0):=‖g.1‖=1
def a0(g:M0) x:=g.1*x+g.2
def iJ g(P:F0 C0):=P.image (a0 g)
def s7(t:C0):M0:=(1,t)
def Tr(a c:C0):M0:=(a,c-a*c)
def i2(g:M0):M0:=(g.1⁻¹,-g.1⁻¹*g.2)
def comp(g f:M0):M0:=(g.1*f.1,g.1*f.2+g.2)
def Ht P g:=#(iJ g P∩P)
structure SP(P:F0 C0)(D:F0 R0)(n C:N0):Prop where
 basic:YJ D n P
 pos:Ru D
 s6:#D<=C*n
 pA:∀c:C0,∀d:R0,#(P.filter λx=>‖x-c‖=d)<=3
variable{P A B:F0 C0}{D:F0 R0}{a b t x y:C0}{f g:M0}{n:N0}
lemma unit.ne(h:unit g):g.1≠0:=rf.1 (by rw[show ‖g.1‖=1 from h];exact oz)
lemma unit.i2(h:unit g):unit (oo.i2 g):=by simp[unit,oo.i2,show ‖g.1‖=1 from h]
lemma unit.comp(h:unit g)(k:unit f):unit (oo.comp g f):=by unfold unit at*;simp[oo.comp,h,k]
@[simp] lemma Us t:unit (s7 t):=by simp[unit,s7]
@[simp] lemma Act t x:a0 (s7 t) x=x+t:=by simp[a0,s7]
@[simp] lemma Vo g f x:a0 (comp g f) x=a0 g (a0 f x):=by unfold a0 comp;dsimp;ring
lemma u9(h:unit g) x:a0 (i2 g) (a0 g x)=x:=by unfold a0 i2;dsimp;field_simp[h.ne];ring
lemma rZa(h:unit g) x:a0 g (a0 (i2 g) x)=x:=by unfold a0 i2;dsimp;field_simp[h.ne];ring
abbrev inj(h:unit g):=Function.LeftInverse.injective (u9 h)
lemma pv(h:unit g) x y:‖a0 g x-a0 g y‖=‖x-y‖:=by simp[a0,<-mb,show ‖g.1‖=1 from h]
lemma EO(e:x≠y)(p:a0 f x=a0 g x)(q:a0 f y=a0 g y):f=g:=by grind[a0]
@[simp] lemma gO g f P:iJ (comp g f) P=iJ g (iJ f P):=by unfold iJ;rw[image_image,show a0 _=a0 g∘a0 f from funext (Vo g f)]
lemma IK(h:unit g) P:#(iJ g P)=#P:=FI _ (inj h)
lemma iW(h:unit g) A B:#(iJ g A∩iJ g B)=#(A∩B):=by rw[<-IK h (A∩B)];unfold iJ;rw[image_inter _ _ (inj h)]
lemma h9(h:unit g) P:Ht P g=#(P.filter λx=>a0 g x∈P):=by rw[Ht,<-IK h (P.filter _)];congr 1;unfold iJ;grind
lemma cy(h:unit g)(u:YJ D n P):YJ D n (iJ g P):=by
 refine⟨(IK h P).t u.s3,?_,?_⟩
 ·intro x y j;refine lT (Fl _ ?_ (inj h.i2).injOn) (u.f5 _ _ ((inj h.i2).ne j));intro z Z;let⟨Z,d⟩:=Fm.1 Z;let⟨a,H,e⟩:=Fi.1 Z;exact Fm.2 ⟨by rw[<-e,u9 h];exact H,by rw[pv h.i2,pv h.i2,d]⟩
 ·intro x X y Y;obtain⟨a,H,rfl⟩:=Fi.1 X;obtain⟨b,i,rfl⟩:=Fi.1 Y;rw[pv h];exact u.c5 _ H _ i
end
end Sw.oo
end
section
open Complex (I)
namespace SK
open GK DG
variable{X:F0 C0}{L:F0 P1}{k m N:N0}{i j:P1}{x y:V}
open Sw.oo
variable{τ:C0->C0}{f g:M0}{F:F0 M0}
def tim(g:M0):=(yl g.1).re
def sit g:=DG.pos (0,g.2)+tim g•vL (0,g.2)
lemma Yz g:sit g 0=tim g:=by simp[sit]
lemma Yj(u:unit g)(n:g.1≠1)(h:a0 g i.1=i.2):tH DG.pos vL (sit g) i:=by refine⟨tim g,Hx (by simp[Yz]) ?_⟩;simp[sit,Ga,Bs,vl,tim,m5,DG.Tr];rw[yy u n,yl];rw[<-h];unfold a0;field_simp;ring_nf;simp
def hT(τ:C0->C0)(L:F0 P1) g:=L.filter λi=>a0 g i.1=τ i.2
lemma JH(h:Tw τ)(Q:rE X)(D:Gn X)(E:L⊆X×ˢ X)(U:∀i∈L,¬c7 X m i)(M:3<=m)(a:2*m<=N)(c:#L<=N^2)(K:2<=k)(e:k<=N)(P:∀g∈F,unit g)(n:∀g∈F,g.1≠1)(r:∀g∈F,k<=#(hT τ L g)):#F*k^2<=1016868*#L*N:=by
 let b:SI sit (F:Set M0):=λf hf g D h=>by let t:=cA (λx:V=>x 0) h;simp[Yz] at t;let b:=cA f5 h;simp[sit,Ga,Bs,Jl,vl,m5,DG.Tr,t] at b;refine Pe (by apply cyl (n _ hf) (n _ D);rw[<-yy (P _ hf) (n _ hf),<-yy (P _ D) (n _ D)];exact cA _ t) (mc (λe=>by have:=cA Complex.re e;simp at this:1+(tim g:C0)*I≠0) ?_);linear_combination 2*b
 let H:#(L.image (T2 τ))=#L:=FI _ h.prn;let s:RH DG.pos vL (L.image (T2 τ)) (F.image sit) k:=by intro z Z;obtain⟨g,D,rfl⟩:=Fi.1 Z;exact(r _ D).t (Fl (T2 τ) (λi s=>let⟨H,e⟩:=Fm.1 s;Fm.2 ⟨FM _ H,Yj (P g D) (n g D) e⟩) h.prn.injOn)
 simpa[H,cI b] using xJ D (λ_ d=>(h.d9 d E).1) s K e (H.le.trans c) (by
  rintro⟨i,s,S,a,n,b,e⟩;let⟨_,o,_,O⟩:=h.d9 s E;let G:=b;let B:#S<=3*#(S.image λt=>(a t).1):=by
   let A:SI a _:=by let k:∀t∈S,GM i (a t) t:=λt T=>(G t T).2;intro t T u U G;exact BZ (k t T) (G.s ▸ k u U)
   choose! g hg using λt T=>(h.d9 (G t T).1 E).2;apply cM;intro z _;refine(Fl g ?_ ?_).t (Q o ‖z-i.1‖)
   ·intro t T;let⟨H,b⟩:=Fm.1 T;exact Fm.2 ⟨(hg t H).1,by rw[<-b,<-h.iso,O,(hg t H).2];exact(Qa (G t H).2).s⟩
   ·intro t T s U f;let⟨H,b⟩:=Fm.1 T;let⟨d,c⟩:=Fm.1 U;exact A H d (Pe (b.t c.s) (by rw[<-(hg t H).2,<-(hg s d).2,f]))
  let c (t)(T:t∈S):=(b t T).2;let r:S.Nonempty:=fC.1 (by omega);let A:∃f:MG,∀t∈S,f (a t).1=(a t).2:=by
   rcases e with p|u
   ·exact YD r c p
   exact q2 D (λt T=>(h.d9 (b t T).1 E).1) (by omega) c u
  let⟨f,hf⟩:=A;let⟨g,D⟩:=h.p5 f;let P (t)(T:t∈S):τ (g (a t).1)=(a t).2:=(D _).s.t (hf t T);let C:S.image (λt=>(a t).1)⊆g.aH X (i.1,o):=by intro z Z;obtain⟨t,T,rfl⟩:=Fi.1 Z;let⟨v,y,w,q⟩:=h.d9 (b t T).1 E;refine Fm.2 ⟨v,h.inj (q.t (P t T).s) ▸ w,?_⟩;change ‖g (a t).1-o‖=‖(a t).1-i.1‖;rw[<-h.iso,O,P _ T];exact(Qa (c t T)).s
  let⟨t,T⟩:=r;let⟨j,J,d⟩:=Fi.1 (b t T).1;apply U j J;refine⟨g,(i.1,o),lO (by omega) (Fc C),h.inj ?_⟩;let H:=P t T;rw[<-d] at H;exact H)
lemma UH(h:Tw τ)(v:rE X)(u:Gn X)(C:L⊆X×ˢ X)(D:∀i∈L,¬c7 X m i)(M:3<=m)(o:2*m<=N)(p:#L<=N^2)(K:2<=k)(E:∀g∈F,unit g)(r:∀g∈F,k<=#(hT τ L g)):#F*k^2<=2033736*#L*N:=by
 rcases F.eN with q|⟨g,c⟩
 ·simp[q]
 let e:k<=N:=(r g c).t ((by
  by_contra! H;let⟨f,M,T⟩:∃f:MG,#(hT τ L g)<=#(f.aH X (0,f 0))/\∀i∈hT τ L g,f i.1=i.2:=by
   let⟨f,T⟩:=h.p5 ⟨g.1,0,g.2⟩;let e (z):a0 g z=τ (f z):=by aesop
   let H (i)(hi:i∈hT τ L g):f i.1=i.2:=h.inj ((e i.1).s.t (Fm.1 hi).2);refine⟨f,Fl Pf ?_ ?_,H⟩
   ·intro i hi;let⟨A,b⟩:=Fp.1 (C (Fm.1 hi).1);refine Fm.2 ⟨A,(H _ hi).s ▸ b,?_⟩;change ‖f i.1-f 0‖=‖i.1-0‖;rw[<-h.iso,<-e,<-e,pv (E g c)]
   ·intro i hi j J a;exact Pe a ((H _ hi).s.t ((cA (λz:C0=>f z) a).t (H _ J)))
  let⟨i,hi⟩:=fC.1 ((Nz _).tl H);exact D i (Fm.1 hi).1 ⟨f,(0,f 0),H.te M,T i hi⟩:#(hT τ L g)<=m).t (by omega));let A:=F.filter λf=>f.1≠1;let B:=F.filter λf=>¬f.1≠1;let H:#(B.image (-·))*k^2<=1016868*#L*N:=by
  refine JH (by
   constructor
   ·intro z w;rw[show-τ z- -τ w=τ w-τ z by ring,h.iso,nS]
   intro f;let⟨g,u⟩:=h.p5 ⟨-f.a,-f.b,-f.c⟩;refine⟨g,λz=>?_⟩;rw[<-u z];simp;ring) v u C D M o p K e ?_ ?_ ?_
  ·intro a b;obtain⟨f,T,rfl⟩:=Fi.1 b;simpa[unit] using E f (Fm.1 T).1
  ·intro a b;obtain⟨f,T,rfl⟩:=Fi.1 b;let s:=not_not.1 (Fm.1 T).2;norm_num[s]
  intro a b;obtain⟨f,T,rfl⟩:=Fi.1 b;refine(r _ (Fm.1 T).1).t (Fc ?_);intro i hi;let⟨hi,n⟩:=Fm.1 hi;exact Fm.2 ⟨hi,by change a0 (-f) i.1=-τ i.2;rw[<-n];simp[a0];ring⟩
 rw[FI _ neg_injective] at H;let n:#A+#B=#F:=FA _;rw[<-n,aM];exact(Na (JH h v u C D M o p K e (λf T=>E f (Fm.1 T).1) (λf T=>(Fm.1 T).2) (λf T=>r f (Fm.1 T).1)) H).t (lE (by ring))
lemma tru{r:N0}(h:Tw τ)(P:rE X)(G:Gn X)(s:L⊆X×ˢ X)(C:∀i∈L,¬c7 X m i)(M:3<=m)(n:2*m<=N)(d:#L<=N^2)(u:∀g∈F,unit g)(b:∀g∈F,#(hT τ L g)<=2^r):∑g∈F,#(hT τ L g).offDiag<=8134944*#L*N*r:=by induction r generalizing F with
 |zero=>rw[mul_zero];apply lE;apply Fz;intro g G;have:=b g G;rw[pz] at this;rw[oD];exact Nat.sub_eq_zero_of_le (by nlinarith)
 |succ r ih=>
  let p (g):=2^r<#(hT τ L g);let A:=F.filter p;let B:=F.filter (λg=>¬p g);let H:=ih (F:=B) (λg e=>u g (Fm.1 e).1) (λg e=>tT.1 (Fm.1 e).2);let a:=UH h P G s C M n d (by grind) (F:=A) (λg e=>u g (Fm.1 e).1) (λg e=>(Fm.1 e).2);let c:∑g∈A,#(hT τ L g).offDiag<=8134944*#L*N:=calc
   _<=∑ _g∈A,(2^(r+1))^2:=Fs λg e=>by rw[oD,<-sq];exact(NB ..).t (Np (b _ (Fm.1 e).1) _)
   _=4*(#A*(2^r)^2):=by simp[sm];ring
   _<=4*(#A*(2^r+1)^2):=by grind
   _<=4*(2033736*#L*N):=Nm _ a
   _=_:=by ring
  rw[<-sF F p];exact(Na c H).t (lE (by ring))
def M4 τ(L:F0 P1) J:=L.offDiag.filter λz=>∃g:M0,unit g/\z∈(hT τ L g).offDiag/\#(hT τ L g)<=J
end SK
end
section
open scoped Pointwise
namespace Products
variable{G:Type*}[Group G][DecidableEq G]
variable{X Y Z A B:F0 G}{n k:N0}{γ L K:R0}
def LK(X Y Z:F0 G):=(X×ˢ Y).filter λz=>z.1⁻¹*z.2∈Z
def eR(X Z:F0 G) y:=X.filter λx=>x⁻¹*y∈Z
def common(Y Z:F0 G) x u:=Y.filter λy=>x⁻¹*y∈Z/\u⁻¹*y∈Z
def bP Y Z γ(B:F0 G):=(B×ˢ B).filter λz=>(#(common Y Z z.1 z.2):R0)<γ
def pr Y Z γ(B:F0 G) x:=B.filter λu=>(#(common Y Z x u):R0)<γ
def clean Y Z γ(B:F0 G):=B.filter λx=>(#(pr Y Z γ B x):R0)<=#B/4
def gW(L:R0):=max 1 (1/((L/4)^2*((L/4)^3/4)^2))
lemma Dw(h:0<L)(H:0<n)(x:#X<=n)(y:#Y<=n)(z:#Z<=n)(d:L*(n:R0)^2<=#(LK X Y Z)):∃A⊆X,(L/4)*n<=(#A:R0)/\(#(A⁻¹*A):R0)<=gW L*#A:=by
 let r:=L/4;let s:=r^3/4*n;let⟨B,h,b,T⟩:∃B⊆X,2*r*n<=(#B:R0)/\(#(bP Y Z s B):R0)<=r^2/4*(n:R0)^2:=by
  by_contra! h;have q:0<=r^2/4*(n:R0):=by nlinarith
  let b (B)(o:B⊆X):r^2/4*n*(#B:R0)<=r^2/4*(2*r)*(n:R0)^2+(#(bP Y Z s B):R0):=by
   rcases lt_or_ge (#B:R0) (2*r*n) with l|l;·linarith[mm l.le q]
   ·grind[h _ o l,mm (show(#B:R0)<=n by exact_mod_cast(Fc o).t x) q,show 0<=r^2/4*(2*r)*(n:R0)^2 by aesop]
  let S:=Fs λy(_:y∈Y)=>b (eR X Z y) (Ff ..);let e:∑y∈Y,#(bP Y Z s (eR X Z y))=∑z∈bP Y Z s X,#(common Y Z z.1 z.2):=(fc rfl λy _=>cA ir (by ext;simp[bP,eR];tauto)).t (Sw.swt ..);rw[<-fm,(by norm_cast;unfold eR LK;simp only[fF,fP];exact fT:∑y∈Y,(#(eR X Z y):R0)=#(LK X Y Z)),Fd,FN,nm,<-tc,e,tc] at S;let k:=Fs (g:=λ_=>s) λz(h:z∈bP Y Z s X)=>le_of_lt (Fm.1 h).2;rw[FN,nm] at k;linarith[mm (by unfold r;linarith:2*(2*r)*(n:R0)^2<=#(LK X Y Z)) q,ml (show(#Y:R0)<=n by exact_mod_cast y) (show 0<=r^2/4*(2*r)*(n:R0)^2 by positivity),mO (by unfold s;nlinarith[show 0<r^3*n by aesop]:s<2*r*(r^2/4)*n) (show 0<(n:R0)^2 by positivity),ml (show(#(bP Y Z s X):R0)<=n*n by exact_mod_cast(Fc (Ff ..)).t ((FC ..).le.t (NM x x))) (by positivity:0<=s)]
 let l:r*n<=(#B:R0)/2:=by grind
 let q:∑x∈B,#(pr Y Z s B x)=#(bP Y Z s B):=by simp only[pr,bP,fF,fP]
 let A:=clean Y Z s B;let k:=Fs λx(_:x∈B)=>(by grind[clean]:(#B:R0)/4<=#(pr Y Z s B x)+if x∈A then(#B:R0)/4 else 0);rw[FN,nm,Fd,<-tc,q,<-sf,fQ,inter_eq_right.2 (show A⊆B from Ff ..),FN,nm] at k;let a:r*n<=(#A:R0):=l.t (by nlinarith[T.t (by have:=pl (by aesop) b 2;linarith:r^2/4*(n:R0)^2<=(#B:R0)^2/16)]);let D:(#(A⁻¹*A):R0)*((#B:R0)/2*s^2)<=(#Z:R0)^4:=by
  rw[<-nm,<-FN];refine lT (Fs (g:=λd=>(#((Z×ˢ Z×ˢ Z×ˢ Z).filter λt=>t.1*t.2.1⁻¹*t.2.2.1*t.2.2.2⁻¹=d):R0)) λd D=>?_) ?_
  ·obtain⟨x,H,u,o,rfl⟩:=mem_mul.1 D;obtain⟨v,J,rfl⟩:=iS.1 H;let K:=B\(pr Y Z s B v∪pr Y Z s B u);have:(#B:R0)/2*s^2<=#(K.sigma λz=>common Y Z v z×ˢ common Y Z u z):=by
    rw[nT,tc];refine lT (ml (by
     let b:(#B:R0)<=#K+((#(pr Y Z s B v):R0)+#(pr Y Z s B u)):=by norm_cast;grind
     linarith[(Fm.1 J).2,(Fm.1 o).2]:(#B:R0)/2<=#K) (sN s)) ?_;rw[<-nm,<-FN];refine Fs λz d=>?_;let⟨b,p⟩:=tD.1 d;rw[FC,nc,sq];exact mL (ln (λh=>p (fU.2 (.inl (Fm.2 ⟨b,h⟩))))) (ln (λh=>p (fU.2 (.inr (Fm.2 ⟨b,h⟩))))) (by positivity) (by simp)
   exact this.t (nC.2 (Fl (λq:Σ _:G,G×G=>(v⁻¹*q.2.1,q.1⁻¹*q.2.1,q.1⁻¹*q.2.2,u⁻¹*q.2.2)) (λq h=>let⟨_,j⟩:=fM.1 h;let⟨H,J⟩:=Fp.1 j;let⟨a,b⟩:=(Fm.1 H).2;let⟨K,d⟩:=(Fm.1 J).2;Fm.2 ⟨Fp.2 ⟨a,Fp.2 ⟨b,Fp.2 ⟨d,K⟩⟩⟩,by simp⟩) (by rintro⟨z,y,v⟩-⟨z',a,v'⟩-h;simp at h;let⟨rfl,H,_,rfl⟩:=h;rw[Ii (MR H)])))
  ·rw[<-tc];refine lT (nC.2 ((Fe ..).le.t (FF ..))) ?_;simp;exact lE (by ring)
 refine⟨A,(Ff ..).t h,a,lL ((lT (by gcongr) (D.t (by gcongr:(#Z:R0)^4<=(n:R0)^4))).t ?_) (show 0<r*n*s^2 by bound)⟩;calc _=(1/(r^2*(r^3/4)^2)*(r*n))*(r*n*s^2):=by unfold s r;field_simp
  _<=_:=by unfold gW;gcongr;apply lr
end Products
end
section
namespace Sw.oo
open Products
open scoped Pointwise
variable{ι J:Type*}{P A B:F0 C0}{D:F0 R0}{a b c t x y:C0}{f g:M0}{n C r j m u:N0}{F:F0 M0}
def sH(P:F0 C0) n r:=((P×ˢ P).image λp=>p.1-p.2).filter λt=>n<=r*Ht P (s7 t)
lemma Ih(d:0<n):t∈sH P n r↔n<=r*Ht P (s7 t):=⟨λh=>(Fm.1 h).2,λh=>Fm.2 ⟨let⟨z,Z⟩:=fC.1 (Ns (d.te h));let⟨Z,p⟩:=fi.1 Z;let⟨w,W,e⟩:=Fi.1 Z;Fi.2 ⟨(z,w),Fp.2 ⟨p,W⟩,by aesop⟩,h⟩⟩
def Sh P t:=iJ (s7 t) P
lemma OS P a b:#(Sh P a∩Sh P b)=Ht P (s7 (a-b)):=by rw[Ht,<-iW (Us b) (iJ _ P),<-gO,show comp (s7 b) _=s7 a by simp[comp,s7]];rfl
lemma Gh(u:SP P D n C)(d:2^m<=n)(J:#(A.biUnion (Sh P))<=(2^m)^3*n):#A<=2^(12*m)*t6 C 1*#(sH P n (t6 C 1)):=by
 rcases A.eN with h|h;·simp[h]
 let⟨G,_,_,H,i,S,k⟩:=Ew u.s6 u.pos (λi _=>cy (Us i) u.basic) h (λi S z Z=>Fb.2 ⟨i,S,Z⟩) J d 1;rw[po,po] at H;rw[ma];exact H.t (Nm _ (k.t (Nm _ (Fl (λt=>i-t) (λt T=>(Ih ((by simp:0<2^m).te d)).2 (OS P i t▸(Fm.1 T).2)) λs _ t _=>sI.1))))
lemma YT(C:N0):∃K:N0,∀ᶠ n:N0 in FT,∀(P:F0 C0)(D:F0 R0),SP P D n C->#(sH P n (t6 C 1))<=K:=by
 let r:=t6 C 1;have q:0<r:=by simp[r,t6,t9]
 let b:=2*(r^2*1);let L:=2^(12*lnd 2 1 C b);let d:0<b:=by aesop
 let T:=1/((r:R0)^2*b*(L*r+1)^2);let c:0<T:=by positivity
 let Q:=gW T;let⟨l,u⟩:=eG (2*Q^5);let B:=⌈Q^l⌉₊^l;let⟨N,f⟩:=eG ((B:R0)/(T/4));refine⟨N,?_⟩;filter_upwards[Fg (12*2*b),Fg _] with n k e P D t;let a:=t.basic;let S:=sH P n r;let Z:=sH P n b;let p:=Gh t e ((ja (by simp) a.f5 t.pos (by rw[a.s3,oM]) t.s6 d k (F:=Z) (λi _=>cy (Us i) a) (λi hi=>(Fm.1 hi).2)).t (Nl _ (Nf.le.t (NS (by simp) _))));let Y:0<n:=by omega
 change #S<=N;by_contra! h;let e:#P*#S<=r*∑x∈P,#(S.filter λt=>x+t∈P):=by rw[swt P S _,fm,mC,a.s3];exact l7 _ _ λt H=>by simpa[h9] using(Ih Y).1 H
 let⟨x,X,i⟩:=pea (fC.1 (a.s3▸Y)) _ e;let G:#S<=(L*r+1)*#S:=Nt _ (Nc _);let M:=(Fc (Ff (x+·∈P) S)).t G;let V:F0 (Multiplicative C0):=Z;obtain⟨A,e,o,i⟩:∃A:F0 C0,A⊆_/\_<=(#A:R0)/\(#(-A+A):R0)<=_:=Dw (G:=Multiplicative C0) (Z:=V) c (by omega) M M (p.t (Nl _ (NR ..))) (by rw[show T*(((L*r+1)*#S:N0):R0)^2=(#S:R0)^2/(r^2*b) by unfold T;push_cast;field_simp,div_le_iff₀' (by positivity)];simp only[<-Nat.cast_pow,<-Nat.cast_mul,Nat.cast_le];exact(Np i _).t (by rw[mP,ma];exact Nm _ ((Px (X:=Sh P) Y (by rw[oM,a.s3]) (λi _=>(cy (Us i) a).s3.le) (λi hi=>(Ih Y).1 (Ff _ _ hi))).t (Nm _ (Fc λz w=>let⟨w,hi⟩:=Fm.1 w;Fm.2 ⟨w,by change-z.1+z.2∈sH P n b;rw[neg_add_eq_sub,Ih Y,<-OS,inter_comm];exact hi⟩)))));rw[neg_add_eq_sub] at i;let E:B<#A:=by exact_mod_cast((div_lt_iff₀' (by positivity)).1 (f.te (nC.2 (by omega):(N:R0)<=((L*r+1)*#S:N0)))).te o
 let g:A.Nonempty:=fC.1 (by omega);let H:(0:R0)<#A:=tP.2 (by omega);let⟨v,V,R⟩:∃d:C0,d≠0/\∀j<l,j•d∈2•A-2•A:=by
  choose F hf t using λj:Fin l=>show ∃F:F0 C0,#F<=⌈Q^l⌉₊/\∀x∈A,∃t∈F,j.1•x-t∈A-A by
   let p:=NNRat.cast_mono (K:=R0) (pluennecke_ruzsa_inequality_nsmul_sub g A (j.1+1));push_cast at p;let e:(#((j.1•A)+A):R0)<=Q^l*#A:=by rw[<-succ_nsmul];exact p.t (ml ((pl (by positivity) ((di H).2 i) _).t (pL (lM _ _) j.2)) H.le)
   let⟨F,_,f,s⟩:=ruzsa_covering_add g e;exact⟨F,nC.1 (f.t (Nat.le_ceil _)),λx X=>let⟨t,T,u,U,H⟩:=mem_add.1 (s (nsmul_mem_nsmul X));⟨t,T,by grind⟩⟩
  choose! f m using t;let⟨x,X,y,Y,e,g⟩:=exists_ne_map_eq_of_card_lt_of_maps_to (t:=Fintype.piFinset F) (by rw[Fintype.card_piFinset];exact(Fj λj _=>hf j).tl (by simpa using E)) λx X=>Fintype.mem_piFinset.2 λj=>(m j x X).1;refine⟨x-y,sn.2 e,λi C=>?_⟩;rw[smul_sub,two_nsmul,<-sub_sub_sub_eq,<-ss _ _ (f ⟨i,C⟩ x)];exact sub_mem_sub (m ⟨i,C⟩ x X).2 (cF g ⟨i,C⟩▸(m ⟨i,C⟩ y Y).2)
 let c:(#A:R0)*l<=2*#(A+(2•A-2•A)):=by exact_mod_cast(by simpa[cr] using card_le_mul_card_image_of_maps_to (λt h=>add_mem_add (Fp.1 h).1 (R _ (FR.1 (Fp.1 h).2))) 2 (λw _=>lT (Fl (λq=>x+q.1) (λq h=>Fm.2 ⟨(Fm.1 (e (Fp.1 (Fm.1 h).1).1)).2,by rw[<-(Fm.1 h).2];simp[Complex.norm_eq_sqrt_sq_add_sq];ring_nf⟩) (by rintro⟨a,j⟩ h ⟨b,i⟩ c J;obtain rfl:=aC J;simpa[V] using(Fm.1 h).2.t (Fm.1 c).2.s)) (a.f5 (x+w+Complex.I*v) (x+w-Complex.I*v) λH=>mn (mn two_ne_zero cZ) V (by grind))))
 let M:=NNRat.cast_mono (K:=R0) (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub g A (2+1) 2);push_cast at M;rw[succ_nsmul',add_sub_assoc] at M;linarith[c.t (mm (M.t (ml (pl (by positivity) ((di H).2 i) 5) H.le)) (by simp)),Mo u H]
lemma cY{S}{T}[DecidableEq J]{k}(f:ι->J)(t:∀i∈S,f i∈T)(h:∀x∈T,#(S.filter λi=>f i=x)<=k):#S<=#T*k:=let e:=uw _ _ h;by rwa[Fe,FO t] at e
def delta a c g:=(1-a)*(a0 g c-c)
def C3 a c g:=Tr a (a0 g c)
def bz C r:=lnd 2 1 C r
def xE C r:=EB (bz C r) C r
def Iz C r:=EB (xE C r) C r
def tll C r:=12*2*r+Xn (bz C r) r+Xn (xE C r) r
lemma yI(M:SP P D n C)(o:0<C)(k:0<r)(i:tll C r<=n)(U:∀g∈F,unit g/\n<=r*Ht P g):∃Q A:F0 C0,SP Q D n C/\#F<=(24*r)*#A/\#(A.biUnion (Sh Q))<=(bz C r+Iz C r)*n:=by
 unfold tll at i;let d:12*2*r<=n:=by omega
 let⟨a,t,m,j⟩:=M;by_cases J:∀g∈F,g.1=1;·refine⟨P,ia Ps F,M,(cI λg H f L h=>Pe ((J _ H).t (J _ L).s) h).ge.t (Nt _ (by grind)),(ja (by simp) a.f5 t (by rw[a.s3,oM]) m k d (λi _=>cy (Us _) a) λz Z=>by obtain⟨g,H,rfl⟩:=Fi.1 Z;simp[show s7 g.2=g from Pe (J _ H).s rfl];exact(U g H).2).t (Nl _ (NR ..))⟩
 push Not at J;let⟨g,h,e⟩:=J;let⟨c,B⟩:∃c,g=Tr g.1 c:=by refine⟨g.2/(1-g.1),Pe rfl ?_⟩;simp[Tr];field_simp
 let E:=B ▸ U g h;let W:∀f,unit (C3 g.1 c f):=λ_=>E.1;let x:F.Nonempty:=⟨g,h⟩;let H:0<bz C r:=vJ (by simp) (by simp) o k;let B:=λg h=>cy (U g h).1 a;let l:=λg h=>cy (U g h).1 (cy E.1 a);let⟨S,s,K,p⟩:=Tra H k t m (by omega) (ja (by simp) a.f5 t (by rw[a.s3,oM]) m k (by omega) B (λg h=>(U g h).2)) x B l (λg U z h=>Fb.2 ⟨g,U,h⟩) (λg h=>by rw[iW (U g h).1];exact E.2);let⟨G,o,u,q⟩:=Tra (show 0<xE C r from vJ (by nlinarith) (by nlinarith) o (by grind)) k t m (by omega) p (fC.1 (Ns ((fC.2 x).te K))) (λg h=>l g (s h)) (λf h=>cy (W f) a) (λg U z h=>Fb.2 ⟨g,U,h⟩) (λf h=>by rw[<-gO,<-(by simp[C3,Tr,comp,a0,mC];ring:comp (C3 g.1 c f) f=comp f (Tr g.1 c)),gO,iW (W f),inter_comm];exact(U f (s h)).2);rw[<-(by ext x;simp only[Fb,Sh,(λa c g=>(by simp[C3,delta,Tr,comp,s7];ring:C3 a c g=comp (s7 (delta a c g)) (Tr a c))),gO];simp:(G.image (delta g.1 c)).biUnion (Sh (iJ (Tr g.1 c) P))=G.biUnion λf=>iJ (C3 g.1 c f) P)] at q;let Y:#G<=#(ia (delta g.1 c) G)*(6*r):=by
  refine cY _ (λg h=>FM _ h) λz Z=>?_;obtain⟨w,-,rfl⟩:=Fi.1 Z;let V:=P.erase c;let H:=λx g=>a0 g x∈P;let R:=G.filter λi=>delta g.1 c i=delta g.1 c w;let l (f)(u:f∈R):a0 f c=a0 w c:=si.1 (mc (sn.2 e.s) (Fm.1 u).2);let u (x)(X:x∈V):#(R.filter (H x))<=3:=lT (Fl (λg=>a0 g x) (λf d=>let⟨d,h⟩:=Fm.1 d;Fm.2 ⟨h,by rw[<-l f d,pv (U f (o.t s (Fm.1 d).1)).1]⟩) λf T g k e=>EO (fE.1 X).1 e ((l f (Fm.1 T).1).t (l g (Fm.1 k).1).s)) (j (a0 w c) ‖x-c‖);let K (g)(O:g∈R):n<=2*r*#(V.filter λx=>H x g):=by
   let⟨h,q⟩:=U g (o.t s (Fm.1 O).1);rw[h9 h] at q;let i:P.filter (λx=>a0 g x∈P)⊆insert c (V.filter λx=>H x g):=by grind
   linarith only[d,q.t (Nm r ((Fc i).t (cL _ _)))]
  exact lL ((l7 R _ K).t (by rw[<-fm,swt];exact(Nm _ ((uw _ _ u).t (Nl 3 ((Fc (es _ _)).t a.s3.le)))).t (lE (by ring)))) (by omega)
 exact⟨_,_,⟨cy E.1 a,t,m,λu d=>by rw[iJ,filter_image];exact fl.t ((lE (cA ir (iF λx _=>by rw[<-pv E.1 x,rZa E.1]))).t (j (a0 (i2 (Tr g.1 c)) u) d))⟩,by linarith,q.t (Nl _ (ND ..))⟩
def uZ P(F:F0 M0):=F.biUnion λg=>iJ g P
lemma gW(d:0<C)(J:0<j):∃K:N0,∀ᶠ n:N0 in FT,∀(P:F0 C0)(D:F0 R0),SP P D n C->∀F:F0 M0,(∀g∈F,unit g)->#F<=n^9->#F^j*n^(3*j+1)<=K*#(uZ P F)^(3*j+1):=by
 let r:=t6 C j;let⟨K,k⟩:=YT C;let w:=bz C r+Iz C r;let N:=(r*(24*r*(2^(12*w)*t6 C 1*K)))^j;refine⟨(N+1)*8^(3*j+1),?_⟩;filter_upwards[k,Fg (tll C r),Fg (2^w),Fg 1] with n y U V H P D T F t e;rcases F.eN with h|h;·simp[h,zP J.ne']
 let⟨m,S,o⟩:=(λu(h:n<=u)=>show ∃m:N0,u<=(2^m)^3*n/\(2^m)^3*n<=8*u by
  let e:∃m:N0,u<=(2^m)^3*n:=⟨u,Nf.le.t ((NS (by simp) _).t (Nr _ H))⟩;let m:=tN e;refine⟨m,tf e,?_⟩;rcases NQ m with z|z;·grind
  ·have l:=lN (aT e (show m-1< m by omega));rw[show 2^m=2^(m-1)*2 by rw[<-ps];congr;omega];linarith) #(uZ P F) (let⟨g,s⟩:=h;(cy (t g s) T.basic).s3.ge.t (Fc λ_ z=>Fb.2 ⟨g,s,z⟩));let i:#F^j<=2^((9*j+3)*m)*(N+1):=by
  rcases Lt (2^m) n with M|M
  ·let⟨G,l,_,q,i,B,x⟩:=Ew T.s6 T.pos (λi h=>cy (t i h) T.basic) h (λi B z Z=>Fb.2 ⟨i,B,Z⟩) S M j;let H:=t i (l B);let⟨Q,A,a,h,b⟩:=yI T d (by simp[r,t6,t9]) U (F:=ia (comp (i2 i)) (G.filter λk=>n<=r*#(iJ i P∩iJ k P))) (λz Z=>by obtain⟨k,e,rfl⟩:=Fi.1 Z;let⟨e,d⟩:=Fm.1 e;exact⟨H.i2.comp (t k (l e)),by rw[Ht,gO,<-iW H,(λP=>(by unfold iJ;rw[image_image,show a0 i∘a0 (i2 i)=id from funext (rZa H),image_id]:iJ i _=P)),inter_comm];exact d⟩);let e:=(Gh a V (b.t (Nl _ (Nf.le.t (NS three_ne_zero _))))).t (Nm _ (y _ _ a));let Z:=h.t (Nm _ e);rw[FI _ (λa b e=>by simp_all[comp,pe,H.i2.ne])] at Z;exact q.t (Nm _ ((Np (x.t (Nm _ Z)) _).t (NR ..)))
  exact(Np (e.t (Np M 9)) j).t (by rw[<-pM,<-pM];exact(NL (by simp) (by nlinarith)).t (Nr _ (Nc N)))
 calc _<=_:=Nl _ i
  _=(N+1)*((2^m)^3*n)^(3*j+1):=by ring
  _<=_:=by rw[ma,<-mP];gcongr
end Sw.oo
end
section
open Complex (I)
namespace SK
open GK DG
variable{X:F0 C0}{L:F0 P1}{k m N:N0}{i j:P1}{x y:V}
open Sw.oo
variable{τ:C0->C0}{f g:M0}{F:F0 M0}
open Sw
variable{D:F0 R0}{C n r K:N0}
def JO τ(X:F0 C0) m:=(X×ˢ X).filter λi=>∃g:M0,unit g/\a0 g i.1=τ i.2/\m<=#(iJ g X∩ia τ X)
lemma Ha{f:MG}(h:i∈X×ˢ X)(u:unit g)(e:∀z,a0 g z=τ (f z)){o}(M:m<#(f.aH X o))(hi:f i.1=i.2):i∈JO τ X m:=Fm.2 ⟨h,g,u,by rw[e,hi],M.le.t (Fl (a0 g) (λz Z=>let⟨H,a,_⟩:=Fm.1 Z;fi.2 ⟨FM _ H,Fi.2 ⟨_,a,(e _).s⟩⟩) (inj u).injOn)⟩
def G1 n C K:=∀(P:F0 C0)(D:F0 R0),SP P D n C->∀F:F0 M0,(∀g∈F,unit g)->#F<=n^9->#F*n^4<=K*#(uZ P F)^4
lemma Wo(h:Tw τ)(E:nv τ)(u:SP X D n C)(b:0<n)(A:G1 n C K)(M:30<=m)(s:n<=r*m):#(JO τ X m)<=K*(bound 2 1 C)^4*r^12*n:=by
 let v:=u.basic;let S:=JO τ X m;choose! f hf using λi(hi:i∈S)=>(Fm.1 hi).2;let F:=ia f S;let T (g)(A:g∈F):unit g/\m<=#(iJ g X∩ia τ X):=by grind
 let q:#(uZ X F)*m^3<=bound 2 1 C*n^4:=Uh (by simp) (λz w Z=>(Fl τ (λy H=>by let⟨M,e⟩:=Fm.1 H;obtain⟨x,a,rfl⟩:=Fi.1 M;exact Fm.2 ⟨by rwa[E],by rwa[h.iso,h.iso]⟩) h.inj.injOn).t (v.f5 _ _ (h.inj.ne Z))) u.pos (by rw[FI _ h.inj,v.s3,oM]) u.s6 (by omega) λx d=>let⟨g,A,d⟩:=Fb.1 d;(T g A).2.t (Fc λy o=>let⟨o,c⟩:=fi.1 o;Fm.2 ⟨c,(cy (T g A).1 v).c5 _ d _ o⟩);let p:#(uZ X F)<=bound 2 1 C*n*r^3:=NO ((Nm _ (Np s 3)).t ((lE (by ring)).t ((Nl (r^3) q).t (lE (by ring))))) (pP b 3);let a:#S<=#(F×ˢ X):=Fl (λi=>(f i,i.1)) (λi hi=>Fp.2 ⟨FM _ hi,(Fp.1 (Fm.1 hi).1).1⟩) λi hi j J k=>let⟨e,z⟩:=Prod.mk.inj k;Pe z (h.inj (by grind));rw[FC,v.s3] at a;exact a.t (Nl _ (NO ((A X D u F (λg A=>(T g A).1) (fl.t ((Fc (Ff ..)).t (by rw[FC,v.s3,<-sq];exact NL b (by simp))))).t ((Nm _ (Np p 4)).t (lE (by ring)))) (pP b 4)))
def Am K C:=JC.xd 1+2*K*(bound 2 1 C)^4
lemma YK(u:SP X D n C)(H:Gn X)(d:0<n)(v:G1 n C K)(M:30<=m)(c:n<=r*m):#(eX X m)<=Am K C*r^12*n:=by let h:=xp H u.pA M (u.basic.s3.le.t c);rw[u.basic.s3,(by unfold JC.xd;ring:JC.xd r=JC.xd 1*r^10)] at h;refine((Fc (λi T=>by
 let⟨t,f,o,h,S⟩:=Fm.1 T;rw[fU,fU];rcases f.gX u.pA o (by omega) with(⟨J,E⟩|⟨E,J⟩)|q;·exact .inl (.inr (Ha t (g:=(f.a,f.c)) E (λz=>by aesop) h S))
 ·exact .inr (Ha t (g:=(conj f.b,conj f.c)) (by simpa[unit] using J) (λz=>by aesop) h S)
 exact .inl (.inl (Fm.2 ⟨t,f,o,q,h,S⟩)):eX X m⊆xP X m∪JO id X m∪JO conj X m)).t ((FU ..).t (Nd ((FU ..).t (Na h (Wo Vw (λ_=>rfl) u d v M c))) _))).t ((NA (Wo wj (λ_=>sR _) u d v M c) _).t ?_);unfold Am;grind[Nl n (Nm (JC.xd 1) (NL (Ng (d.te c)) (by decide:10<=12)))]
def lst X m:=∀L⊆X×ˢ X,Ds L (eX X m)->∀N:N0,2*m<=N->#L<=N^2->∀τ:C0->C0,Tw τ->(∀k:N0,2<=k->∀F:F0 M0,(∀g∈F,unit g)->(∀g∈F,k<=#(hT τ L g))->#F*k^2<=2033736*#L*N)/\(∀J:N0,#(M4 τ L J)<=8134944*#L*N*(tg 2 J+1))
lemma LST(p:rE X)(H:Gn X)(M:3<=m):lst X m:=λL a d N b s τ h=>by let C:∀i∈L,¬c7 X m i:=λi hi e=>FD.1 d hi (Fm.2 ⟨a hi,e⟩);refine⟨λ_ c _ u o=>UH h p H a C M b s c u o,λJ=>?_⟩;choose! f hf using λz(Z:z∈M4 τ L J)=>(Fm.1 Z).2;exact(Fc (λz Z=>Fb.2 ⟨f z,FM _ Z,(hf z Z).2.1⟩)).t (fB.t (tru h p H a C M b s (by grind) λg u=>let⟨z,Z,e⟩:=Fi.1 u;e▸(hf z Z).2.2.t (NW one_lt_two J).le))
lemma wu(c:0<C):∃B:N0,∀ᶠ n:N0 in FT,∀(X:F0 C0)(D:F0 R0),SP X D n C->Gn X->∀m r:N0,30<=m->n<=r*m->#(eX X m)<=B*r^12*n/\lst X m:=by let⟨K,H⟩:=gW c zo;refine⟨Am K C,?_⟩;filter_upwards[H,Fg 1] with n h b X D T H m r M d;exact⟨YK T H b (λP D T F t e=>by simpa using h P D T F t e) M d,LST T.pA H (by omega)⟩
open EuclideanGeometry
def _root_.NY.Sw.Pln.spc(P:F0 ℝ²):=insert 0 (distanceSet P)
def c6:ℝ²≃ₗᵢ[ℝ] ℂ:=cB.repr.symm
def UY(X:F0 ℝ²):=X.image c6
lemma Xe{X}{z}(h:z∈UY X):c6.symm z∈X:=by obtain⟨x,H,rfl⟩:=Fi.1 h;simpa
lemma KO{X:F0 ℝ²}(g:EG (X:Set ℝ²)):Gn (UY X):=by
 intro S P G a b c f;let⟨x,p,y,v,z,w,d,Z,s⟩:=fW.1 G;let h (u)(U:u∈S):a*(u-x)+b*conj (u-x)=0:=by grind
 let U:=sn.2 d.s;let q:b=0:=by
  by_contra B;let J:conj ((z-x)/(y-x))=(z-x)/(y-x):=by rw[Md,dq ((mZ _).2 U) U];apply mc B;linear_combination (y-x)*h z w-(z-x)*h y v
  let⟨t,T⟩:=CP.1 J;let I:=c6.symm.injective;refine g.1 (Xe (P w)) (Xe (P p)) (Xe (P v)) (I.ne Z.s) (I.ne d) (I.ne s.s) (collinear_insert_of_mem_affineSpan_pair ?_);rw[<-sA z x,(De U).1 T,<-C0.real_smul,Ma,MS,mS];exact smul_vsub_vadd_mem_affineSpan_pair _ _ _
 grind
end SK
namespace Sw.oo
open Sw.Circle
variable{P B Q:F0 C0}{D:F0 R0}{x y:C0}{f g:M0}{l n C j k:N0}
def star C:=bound 2 1 C+24^3*2*C^2
lemma Jx(q:SP P D n C) j(L:2<=l)(k:∀x∈B,l<=d3 P D x)(o:∀x∈B,d3 P D x<2^j*l):l*(∑x∈B,(d3 P D x)^2)<=8*star C*n^4/\(∑x∈B,(d3 P D x)^3)<=8*star C*n^4*j/\(∑x∈B,(d3 P D x)^4)+16*star C*n^4*l<=16*star C*n^4*(2^j*l):=by induction j generalizing B l with
 |zero=>simp[Fq λx X=>(k x X).not_gt (by grind)]|succ j ih=>
  let T:=B.filter λx=>2*l<=d3 P D x;let S:T⊆B:=Ff ..;let⟨d,e,i⟩:=ih (B:=T) (l:=2*l) (by omega) (λx h=>(Fm.1 h).2) (λx h=>by grind);let H (s:N0):(∑x∈B \ T,(d3 P D x)^s)<=#B*(2*l)^s:=(uw _ _ λx X=>Np (by grind) _).t (Nl _ (Fc fS));let z:#B*l^3<=star C*n^4:=by
   by_cases h:12*2<=l
   ·exact(Uh (by simp) q.basic.f5 q.pos (a:=1) (by rw[oM,q.basic.s3]) q.s6 h k).t (Nl _ (NR _ _))
   let e:#B<=(n*#D)^2*2:=by let s (x)(X:x∈B):∃p∈(P×ˢ D).offDiag,Pa p.1 x/\Pa p.2 x:=let⟨a,d,b,H,h⟩:=oc.1 (L.t (k x X));⟨((a,‖x-a‖),(b,‖x-b‖)),Fo.2 ⟨Fp.2 (Fm.1 d),Fp.2 (Fm.1 H),λe=>h (cA Pf e)⟩,rfl,rfl⟩;choose! p hp hv using s;exact(cY p hp λq w=>wP (Fo.1 w).2.2 (by grind)).t (Nl _ (by rw[oD,FC,q.basic.s3,sq];omega))
   unfold star;linarith[NM e (Np (by omega:l<=24) 3),Np (Nm n q.s6) 2,Nz (bound 2 1 C*n^4)]
  simp[<-tF S,ps 2 j];and_intros<;>linarith only[d,e,i,z,Nm l z,Nm l (H 2),H 3,H 4]
def gS n:=tg 2 n+1
abbrev XY(J:SP P D n C) L e:=show _/\(∑x∈B,(d3 P D x)^3)<=8*star C*n^4*gS n/\(∑x∈B,(d3 P D x)^4)<=32*star C*n^4*2^tg 2 n by let i (t:N0)(h:2<=t)(x)(_:x∈B):d3 P D x<2^(tg 2 n)*t:=((D9 P D x).t J.basic.s3.le).tl ((NW one_lt_two n).te (Nm _ h));refine⟨(Jx J _ L e (i l L)).1,?_⟩;let⟨d,H⟩:=(Jx J _ (Lr 2) (λx X=>L.t (e x X)) (i 2 lR)).2;exact⟨d.t (Nm _ (NC _)),(NR _ _).t (H.t (lE (by ring)))⟩
abbrev P1:=C0×C0
abbrev JT:=P1×C0
abbrev QD:=JT×C0
def TR(P:F0 C0):=P.offDiag×ˢ P
def qd P:=TR P×ˢ P
def sj(g:M0)(s:P1):P1:=(a0 g s.1,a0 g s.2)
def Sv(g:M0)(s:JT):JT:=(sj g s.1,a0 g s.2)
def Js(g:M0)(s:QD):QD:=(Sv g s.1,a0 g s.2)
def s0(s:P1):=‖s.1-s.2‖
def P4(s t:P1):M0:=let a:=(t.1-t.2)/(s.1-s.2)
 (a,t.1-a*s.1)
def XZ(Q:F0 C0) s:=(Q.offDiag.filter λt=>s0 s=s0 t).image (P4 s)
def Af Q(s:JT):=(XZ Q s.1).filter λf=>a0 f s.2∈Q
def xe Q(s:QD):=(Af Q s.1).filter λf=>a0 f s.2∈Q
variable{p q:P1}{s:JT}{z:QD}{ι:Type*}
lemma Vd f g s:Sv (comp f g) s=Sv f (Sv g s):=by simp[Sv,sj]
lemma UG(h:unit g) s:Sv (i2 g) (Sv g s)=s:=by simp[Sv,sj,u9 h]
lemma Xl(h:p.1≠p.2) q:sj (P4 p q) p=q:=by grind[sj,P4,a0]
lemma PY(h:p.1≠p.2)(e:s0 p=s0 q):unit (P4 p q):=by unfold s0 at e;simp[unit,P4,<-e,rf.2 (sn.2 h)]
lemma Gv(h:p.1≠p.2):g∈XZ Q p↔unit g/\sj g p∈Q.offDiag:=by refine⟨λT=>?_,λ⟨T,H⟩=>Fi.2 ⟨sj g p,Fm.2 ⟨H,(pv T ..).s⟩,(let a:=Xl h _;EO h (cA Pf a) (cA Ps a))⟩⟩;obtain⟨q,H,rfl⟩:=Fi.1 T;simp_all[Xl,PY]
lemma Tq(h:s∈TR P):s.1.1≠s.1.2:=(Fo.1 (Fp.1 h).1).2.2
lemma Kf(h:s∈TR P):g∈Af Q s↔unit g/\Sv g s∈TR Q:=by rw[Af,Fm,Gv (Tq h),TR,Fp,Aa];rfl
lemma Yh(P:SP Q D n C) p:#(XZ Q p)<=3*n:=by refine fl.t ?_;rw[mC,<-P.basic.s3];exact cY Pf (λq H=>(Fo.1 (Fm.1 H).1).1) λx X=>lT (Fl Ps (λq H=>let⟨H,d⟩:=Fm.1 H;let⟨H,h⟩:=Fm.1 H;Fm.2 ⟨(Fo.1 H).2.1,by rw[h,s0,nS,d]⟩) λq H z Z e=>Pe ((Fm.1 H).2.t (Fm.1 Z).2.s) e) (P.pA x (s0 p))
lemma Off(P:F0 C0):#P.offDiag<=#P^2:=by simp[sq]
lemma OFF(h:p∈P.offDiag):2<=#P:=let⟨x,y,z⟩:=Fo.1 h;oc.2 ⟨_,x,_,y,z⟩
lemma Trl P:#(TR P)<=#P^3:=by rw[TR,FC,ps];exact Nl _ (Off _)
def b7 P z:=uZ P (ia i2 (xe P z))
lemma qE(u:SP P D n C)(Z:z∈qd P)(h:y∈b7 P z):z∈qd (gh P D y):=by let⟨g,T,h⟩:=Fb.1 h;obtain⟨f,t,rfl⟩:=Fi.1 T;let⟨t,e⟩:=Fm.1 t;let⟨t,S⟩:=(Kf (Fp.1 Z).1).1 t;let k:∀x∈P,a0 f x∈P->x∈gh P D y:=λx X e=>Fm.2 ⟨X,by obtain⟨v,T,rfl⟩:=Fi.1 h;rw[<-pv t,rZa t];exact u.basic.c5 _ T _ e⟩;simp_all[qd,TR,Sv,sj]
lemma inv_inj(h:unit f)(e:i2 f=i2 g):f=g:=by have:=h.ne;simp[i2] at e;grind
def wd P k:=(qd P).filter λz=>k<#(xe P z)
def RR[DecidableEq ι](S:F0 ι)(G:ι->F0 M0)(Snd:M0->ι->ι):=(S.sigma G).image λt=>Snd t.2 t.1
lemma Jp[DecidableEq ι](S:F0 ι)(G:ι->F0 M0) Snd (M:ι->F0 M0){k:N0}(L:∀x∈S,∀g∈G x,unit g)(v:∀x∈S,#(M x)<=k)(C:∀x∈S,∀g:M0,unit g->Snd g x∈S->g∈M x)(p:∀g f x,Snd (comp g f) x=Snd g (Snd f x))(o:∀{g},unit g->∀x,Snd (i2 g) (Snd g x)=x):(∑x∈S,#(G x))<=#(RR S G Snd)*k:=by
 rw[<-nT];refine cY _ (λi=>FM _) λy Y=>?_;obtain⟨⟨x,g⟩,X,rfl⟩:=Fi.1 Y;let⟨X,s⟩:=fM.1 X;let h:=L _ X _ s;refine lT (Fl (λt=>comp (i2 t.2) g) ?_ ?_) (v x X);·rintro⟨z,f⟩ T;obtain⟨T,l:Snd f z=Snd g x⟩:=Fm.1 T;let⟨Z,J⟩:=fM.1 T;exact C _ X _ ((L _ Z _ J).i2.comp h) (by grind)
 rintro⟨z,f⟩ T ⟨w,d⟩ j l;obtain⟨T,b:Snd f z=_⟩:=Fm.1 T;let⟨Z,J⟩:=fM.1 T;let H:=L _ Z _ J;let m (a):=cA (λu=>a0 u (a0 (i2 g) a)) l;simp[rZa h] at m;cases inv_inj H (EO zn (m 0) (m 1));rw[<-o H z,b.t (Fm.1 j).2.s,o H]
lemma OT S (H:C0->F0 ι)(d:C0->N0)
{k l}(h:∀t∈S,t.1∈H t.2/\l<=d t.2)(b:∀x,#(H x)<=(d x)^k):(∀x∈ia Ps S,l<=d x)/\#S<=∑x∈ia Ps S,(d x)^k:=⟨by grind,(FQ Ps S).le.t (Fs λx _=>lT (Fl Pf (λt T=>by grind) λs p t T e=>Pe e (by grind)) (b x))⟩
lemma Ge(p:SP P D n C)(h:unit f)(Y:y∈P)(X:x∈P)(e:a0 f x∈Q):a0 f x∈gh Q D (a0 f y):=Fm.2 ⟨e,by grind[pv,p.basic.c5]⟩
def cW P k:=(TR P).filter λz=>k<#(Af P z)
lemma th(d:0<C)(J:0<j):∃K:N0,0<K/\∀ᶠ n:N0 in FT,∀(P:F0 C0)(D:F0 R0),SP P D n C->∀r:N0,0<r->r^j*#(cW P (K*r^(4*j+1)*gS n))<=40*star C*n^3:=by
 let⟨K,u⟩:=gW d J;refine⟨K+1,Nc _,?_⟩;filter_upwards[u,Fg 3] with n w i P D t r o;let N:0<n:=by omega
 let Z b k:b*(#(cW P b)*n)<=8*star C*n^4*gS n*k+b*#(wd P k):=by
  let e:=FA (s:=cW P b×ˢ P) (λz=>#(xe P z)<=k);simp[t.basic.s3] at e;set S:=(cW P b×ˢ P).filter λz=>#(xe P z)<=k;let J:cW P b×ˢ P⊆qd P:=fp (Ff ..) lR;let j:S⊆qd P:=(Ff ..).t J;have:=OT (RR S (λz=>Af P z.1) Js) (λx=>TR (gh P D x)) (d3 P D) (l:=2) (λt d=>?_) (λx=>Trl _);·rw[<-e,wd];linarith[Nm b (Fc (ff _ J:_⊆wd P k)),Nm k (this.2.t (XY t (Lr 2) this.1).2.1),l7 S _ (λz Z=>(Fm.1 (Fp.1 (Fm.1 Z).1).1).2.le),Jp S (λz=>Af P z.1) Js (xe P) (λz Z f K=>((Kf (Fp.1 (j Z)).1).1 K).1) (λz Z=>(Fm.1 Z).2) (λz Z f K h=>Fm.2 ⟨(Kf (Fp.1 (j Z)).1).2 ⟨K,(Fp.1 (j h)).1⟩,(Fp.1 (j h)).2⟩) (λf g s=>by simp[Js,Vd]) (λh s=>by simp[Js,UG h,u9 h])]
  obtain⟨⟨z,f⟩,Z,rfl⟩:=Fi.1 d;let⟨Z,K⟩:=fM.1 Z;let⟨Z,Y⟩:=Fp.1 (j Z);let⟨h,K⟩:=(Kf Z).1 K;let L:Sv f z.1∈TR (gh P D (a0 f z.2)):=by clear w u;simp_all[TR,Sv,sj,Ge t h Y]
  exact⟨L,OFF (Fp.1 L).1⟩
 let A:=wd P ((K+1)*r^(3*j+1));let L (z)(Z:z∈A):r^j*n<=#(b7 P z):=by let⟨Z,v⟩:=Fm.1 Z;let S (f)(M:f∈xe P z):unit f:=((Kf (Fp.1 Z).1).1 (Fm.1 M).1).1;let k:=cI λ_ h _ g=>inv_inj (S _ h);let m:=w P D t _ (forall_mem_image.2 λf M=>(S f M).i2) (k.le.t ((FF ..).t ((FF ..).t ((Yh t _).t ((Nl n i).t ((sq n).ge.t (NL N (by simp))))))));rw[k] at m;by_contra! h;exact(nW v J.ne').ng (lL (m.t ((NM ((NC K).t (NS J.ne' _)) (Np h.le _)).t (lE (by rw[mP,mP,<-pM,<-pM,mC j,ma])))) (pP N _))
 let m:#A*(r^j*n)<=32*star C*n^4*n:=calc
  _<=_:=l7 _ _ L
  _=∑y∈A.biUnion (b7 P),wJ A (b7 P) y:=by rw[t5];exact fc rfl λz Z=>by rw[eL.2 λy Y=>Fb.2 ⟨z,Z,Y⟩]
  _<=_:=Fs λy _=>lT (Fc λz Z=>qE t (Fm.1 (Fm.1 Z).1).1 (Fm.1 Z).2) (by rw[qd,FC,ps];exact Nl _ (Trl _))
  _<=_:=(XY t (Lr 2) λy Y=>let⟨z,Z,h⟩:=Fb.1 Y;OFF (Fp.1 (Fp.1 (qE t (Fm.1 Z).1 h)).1).1).2.2
  _<=_:=Nm _ (Nw 2 (by omega));rw[show 4*j+1=3*j+1+j by omega,pa];have:0<gS n:=Nc _;apply lL _ (show 0<(K+1)*(r^(3*j+1)*r^j)*gS n*n*n by positivity);linarith[Nm (r^j*n) (Z ((K+1)*(r^(3*j+1)*r^j)*gS n) ((K+1)*r^(3*j+1))),Nm ((K+1)*(r^(3*j+1)*r^j)*gS n) m]
def BY P Q k p:=(XZ Q p).filter λf=>k<=#(iJ f P∩Q)
def LP P Q k:=∑p∈P.offDiag,#(BY P Q k p)
lemma prb(u:SP P D n C)(d:SP Q D n C)(K:2<=k) b:k*(LP P Q k*n)<=8*star C*n^4*b+k*(#(cW P b)*(3*n)):=by
 let e:=sF (s:=TR P) (λz=>b<#(Af P z)) λz=>#(BY P Q k z.1);rw[<-cW] at e;set S:=(TR P).filter λz=>¬b<#(Af P z);let J:S⊆TR P:=Ff ..;have:=OT (RR S (λz=>BY P Q k z.1) Sv) _ (d3 Q D) (l:=k) (λt i=>?_) (λx=>Off _);·rw[show LP P Q k*n=∑z∈TR P,#(BY P Q k z.1) by simp[TR,LP,fP,u.basic.s3,fm,mC],<-e];linarith[Nm b ((Nm k this.2).t (XY d K this.1).1),Nm k (uw (cW P b) (λz=>#(BY P Q k z.1)) λz _=>(FF ..).t (Yh d _)),Nm k (Jp S (λz=>BY P Q k z.1) Sv (Af P) (λz Z f L=>((Gv (Tq (J Z))).1 (Fm.1 L).1).1) (λz Z=>tT.1 (Fm.1 Z).2) (λz Z f L h=>(Kf (J Z)).2 ⟨L,J h⟩) Vd UG)]
 obtain⟨⟨z,f⟩,Z,rfl⟩:=Fi.1 i;let⟨Z,L⟩:=fM.1 Z;let⟨d,Y⟩:=Fp.1 (J Z);let⟨L,K⟩:=Fm.1 L;let⟨h,L⟩:=(Gv (Fo.1 d).2.2).1 L;exact⟨by simp_all[sj,Sv,Ge u h Y],K.t (Fc λz Z=>Fm.2 ⟨(fi.1 Z).2,(cy h u.basic).c5 _ (FM _ Y) _ (fi.1 Z).1⟩)⟩
lemma Yg(d:0<C)(J:0<j):∃K:N0,0<K/\∀ᶠ n:N0 in FT,∀(P Q:F0 C0)(D:F0 R0),SP P D n C->SP Q D n C->∀r k:N0,0<r->2<=k->K*r^(5*j+1)*gS n<=k->r^j*LP P Q k<=128*star C*n^3:=by let⟨K,e,i⟩:=th d J;refine⟨K,e,?_⟩;filter_upwards[i,Fg 1] with n o h P Q D p u r k v m L;rw[show 5*j+1=4*j+1+j by omega,pa] at L;apply lL _ (nP (by omega:0<k) h);linarith[Nm (r^j) (prb p u m (K*r^(4*j+1)*gS n)),Nm (8*star C*n^4) L,Nm (3*k*n) (o P D p r v)]
def S2(s:JT):=(s0 s.1,‖s.2-s.1.1‖,‖s.2-s.1.2‖)
end Sw.oo
end
section
namespace Lb
open Sw Sw.oo SK
open DG (eX eu Gn)
variable{X:F0 C0}{D:F0 R0}{C n r m N J B:N0}{E L U W:F0 P1}{i j:P1}
abbrev Tp:=P1×P1
def Ek(t:Tp):Tp:=((t.1.1,t.2.1),(t.1.2,t.2.2))
lemma kl:nv Ek:=λ_=>rfl
def a1(X:F0 C0)(t:Tp):=t.1∈X×ˢ X/\t.2∈X×ˢ X/\t.1.1≠t.2.1/\eu t.1 t.2
def jh X(U:F0 P1):=(U×ˢ (X×ˢ X)).filter λt=>eu t.1 t.2
lemma Iu(p:SP X D n C) U:#(jh X U)<=#U*(n*3):=by apply cY Pf (λ_ h=>(Fp.1 (Fm.1 h).1).1);intro x _;rw[<-p.basic.s3];refine cY (λt:Tp=>t.2.1) (λt h=>by grind) λy _=>(Fl (λt=>t.2.2) (λt h=>by grind[jh,eu,nS]) λt h s hs e=>by grind).t (p.pA x.2 ‖x.1-y‖)
def AU(X:F0 C0) J:=(X.offDiag.sigma (BY X X J)).image λt=>Ek (t.1,sj t.2 t.1)
def Vl X m J:=let Z:=jh X (eX X m);Z∪Z.image Pr∪AU X J
lemma xu(p:SP X D n C) m J:#(Vl X m J)<=6*#(eX X m)*n+LP X X J:=have:=Iu p (eX X m);(FU ..).t (Na (lT (FU ..) (by grind)) (fl.t (nT ..).le))
lemma uV(H:a1 X (i,j))(l:(i,j)∉Vl X m J):i∉eX X m/\j∉eX X m/\∃g:M0,unit g/\a0 g i.1=i.2/\a0 g j.1=j.2/\Ht X g<J:=by let⟨hi,b,a,H⟩:=H;refine⟨λh=>l (Fu _ (Fu _ (Fm.2 ⟨Fp.2 ⟨h,b⟩,H⟩))),λh=>l (Fu _ (Fr _ (Fi.2 ⟨(j,i),Fm.2 ⟨Fp.2 ⟨h,hi⟩,by grind[eu,nS]⟩,rfl⟩))),?_⟩;let p:=(i.1,j.1);let q:=(i.2,j.2);let T:unit (P4 p q):=PY a H;let t:sj (P4 p q) p=q:=Xl a q;refine⟨_,T,cA Pf t,cA Ps t,?_⟩;by_contra! d;exact l (Fr _ (Fi.2 ⟨⟨p,P4 p q⟩,fM.2 ⟨Fo.2 ⟨(Fp.1 hi).1,(Fp.1 b).1,a⟩,Fm.2 ⟨(Gv a).2 ⟨T,by rw[t];exact Fo.2 ⟨(Fp.1 hi).2,(Fp.1 b).2,λe=>a (inj T ((cA Pf t).t (e.t (cA Ps t).s)))⟩⟩,d⟩⟩,cA (λw=>Ek (p,w)) t⟩))
def U0 X m J t:=a1 X t/\t∉Vl X m J
def saf X m(L:F0 P1):=(L∩(X×ˢ X)) \ eX X m
lemma YN X m L:#(saf X m L)<=#L:=Fc (fS.t FL)
lemma IA(a:U0 X m J (i,j))(hi:i∈L)(l:j∈L):(i,j)∈M4 id (saf X m L) J:=let⟨b,c,g,T,h,H,o⟩:=uV a.1 a.2;let⟨x,y,f,_⟩:=a.1;let A:=tD.2 ⟨fi.2 ⟨hi,x⟩,b⟩;let d:=tD.2 ⟨fi.2 ⟨l,y⟩,c⟩;let t:=λe=>f (cA Pf e);Fm.2 ⟨Fo.2 ⟨A,d,t⟩,g,T,Fo.2 ⟨Fm.2 ⟨A,h⟩,Fm.2 ⟨d,H⟩,t⟩,(Fl Ps (λi hi=>let⟨l,e⟩:=Fm.1 hi;let⟨x,y⟩:=Fp.1 (fi.1 (tD.1 l).1).2;fi.2 ⟨Fi.2 ⟨i.1,x,e⟩,y⟩) λi hi j h e=>Pe (inj T ((Fm.1 hi).2.t (e.t (Fm.1 h).2.s))) e:#(hT id _ g)<=Ht X g).t o.le⟩
lemma yY(l:lst X m)(H:2*m<=N)(s:#L<=N^2):#(M4 id (saf X m L) J)<=8134944*#L*N*gS J:=((l _ (fS.t fR) sdiff_disjoint N H ((YN X m L).t s) _ Vw).2 J).t (by unfold gS;gcongr;grind)
lemma xv{α:Type*}{I:F0 α}(f:α->F0 P1){S:F0 Tp}(l:lst X m)(H:2*m<=N)(u:∀a∈I,#(f a)<=N^2)(M:∀t∈S,U0 X m J t)(d:∀t∈S,∃a∈I,t.1∈f a/\t.2∈f a):#S<=8134944*(∑a∈I,#(f a))*N*gS J:=by refine(Fc (λ⟨i,j⟩ T=>let⟨a,h,s,c⟩:=d _ T;Fb.2 ⟨a,h,IA (M _ T) s c⟩)).t (fB.t ?_);rw[fm,sM,sM];exact Fs λa h=>yY l H (u a h)
section
variable{α β:Type*}
def sJ[DecidableEq β](S:F0 α)(F:α->β):=(S×ˢ S).filter λz=>F z.1=F z.2
lemma cw[DecidableEq β] S (F:α->β):#S^2<=#(ia F S)*#(sJ S F):=by rw[FQ F S,iA (λz Z=>FM F (Fp.1 (Fm.1 Z).1).1:∀z∈sJ S F,F z.1∈ia F S)];refine(Ss ..).t (Nm _ (lE (fc rfl λb _=>?_)));rw[sq,<-FC];congr 1;ext;simp[sJ];grind
def RR[DecidableEq α] E(φ:P1->α):=(sJ E φ).image Ek
lemma CLL[DecidableEq α] E(φ:P1->α):#E^2<=#(E.image φ)*#(RR E φ):=by rw[RR,FI _ kl.injective];exact cw E φ
lemma AI{e f:P1}(h:e∈X.offDiag)(F:f∈X.offDiag)(H:s0 e=s0 f):a1 X (Ek (e,f)):=let⟨h,x,a⟩:=Fo.1 h;let⟨F,y,_⟩:=Fo.1 F;⟨Fp.2 ⟨h,F⟩,Fp.2 ⟨x,y⟩,a,H⟩
lemma qC(u:SP X D n C)(h:E⊆X.offDiag):#E^2<=C*n*#(sJ E s0):=(cw E s0).t (Nl _ ((Fc λd H=>let⟨e,a,f⟩:=Fi.1 H;let⟨x,y,_⟩:=Fo.1 (h a);f▸u.basic.c5 _ x _ y).t u.s6))
end
lemma gP n:0<gS n:=Nc _
lemma Lu a b:gS (a*b)<=gS a+gS b:=by
 apply ts;by_cases h:a*b=0;·rw[h,nh];exact(gP a).te (NR ..)
 apply lP h;rw[pa];exact Nat.mul_lt_mul_of_lt_of_lt (NW one_lt_two a) (NW one_lt_two b)
lemma Lw a{b}(H:0<b):gS (a^b)<=b*gS a:=by
 apply ts;by_cases h:a^b=0;·rw[h,nh];exact nP H (gP a)
 apply lP h;rw[mC,pM];exact nW (NW one_lt_two a) H.ne'
lemma i9(h:0<r)(H:r<=n):n<=r*(n/r+1)/\r*(n/r+1)<=2*n:=⟨(au n h).le,by rw[mA,mo];have:=Nv n r;omega⟩
structure Bg(X:F0 C0)(n r K m J:N0):Prop where
 L6:n<=r*m
 h0:r*m<=2*n
 vM:lst X m
 uo:gS J<=K+6*gS r+gS (gS n)
 DSC:r*#(Vl X m J)<=K*n^3
def SJ X n K:=∀r:N0,0<r->30*r^13<=n->∃m J,Bg X n r K m J
lemma IZ(g:0<C):∃B:N0,∀ᶠ n:N0 in FT,∀(X:F0 C0)(D:F0 R0),SP X D n C->Gn X->SJ X n B:=by
 let⟨a,A⟩:=wu g;let⟨b,_,e⟩:=Yg g zo;refine⟨6*a+128*oo.star C+gS (b+2),?_⟩;filter_upwards[A,e] with n A e X D t S r d q;let m:=n/r+1;let J:=(b+2)*r^6*gS n;have f:=(Nm 30 (NS (tn 12) r)).t q;let⟨h,c⟩:=i9 d (by omega:r<=n);have M:30<=m:=No (by rw[mC];exact f.t h) d;have l:2<=J:=(ND 2 b).t ((Nr _ (pP d 6)).t (Nr _ (gP n)));let⟨hc,p⟩:=A X D t S m r M h;refine⟨m,J,h,c,p,?_,?_⟩;·exact((Lu _ _).t (Nd ((Lu _ _).t (NA (Lw r (Nc 5)) _)) _)).t (by omega)
 linarith[e X X D t t r J d l (Nl _ (Nl _ (NR b 2))),Nm r (xu t m J),Nm (6*r*n) hc,Nm (6*a*n^2) (show r^13<=n by omega),Nz (gS (b+2)*n^3)]
section
variable{T:N0}{M d R p q:N0}{S:F0 Tp}
def Ao(U W:F0 P1)(t:Tp):=(t.1∈U/\t.2∈W)\/(t.1∈W/\t.2∈U)
lemma CHN(x:lst X m)(s:2*m<=N)(z:2*q<=N^2)(hu:#U<=q)(w:#W<=p*q)(F:∀t∈S,U0 X m J t)(l:∀t∈S,Ao U W t):#S<=8134944*(p*#U+#W)*N*gS J:=by induction p generalizing W S with|zero=>simp[Fq λt h=>by simpa[Ao,FZ.1 (by simpa using w)] using l t h]|succ p ih=>let⟨A,o,hc⟩:=eE (mf #W q);have e:=fa o;rw[aM,oM] at w;let V:=S.filter (Ao U A);have y:=FU U A;have a:#V<=8134944*(#U+#A)*N*gS J:=(Fc λ⟨i,j⟩ h=>let⟨h,K⟩:=Fm.1 h;IA (F _ h) (by grind[Ao]:i∈U∪A) (by grind[Ao])).t ((yY x s (by omega)).t (by gcongr));rw[<-e];linarith[fa (Ff ..:V⊆S),ih (S:=S\V) (by omega) (λt h=>F t (tD.1 h).1) λt h=>let⟨h,K⟩:=tD.1 h;(l _ h).imp (λ⟨T,H⟩=>⟨T,tD.2 ⟨H,λg=>K (Fm.2 ⟨h,.inl ⟨T,g⟩⟩)⟩⟩) λ⟨T,H⟩=>⟨tD.2 ⟨T,λf=>K (Fm.2 ⟨h,.inr ⟨f,H⟩⟩)⟩,H⟩]
lemma Jb(h:Bg X n (M*d) B m J)(c:0<d)(e:d<=M)(s:0<R)(o:R^2<=M)(y:R<=n)(H:0<T)(q:M*#U<=T*n^2)(Q:d*#W<=T*n^2)(K:∀t∈S,a1 X t)(A:∀t∈S,Ao U W t):R*d*#S<=(195238656*T^2*gS J+B)*n^3:=by
 let Z:=T*(n/R+1);have V:=i9 c e;have g:=i9 s y;have a:R<=M:=by nlinarith
 have z:n<=R*Z:=g.1.t (Nm _ (Nt _ H));have G:m<=2*Z:=No (by linarith[Nl m (a.t (Nr _ c)),h.h0]) s;have C:T*n^2<=M*Z^2:=by unfold Z;nlinarith[Np g.1 2,NS (show 2≠0 by decide) T,o]
 have v:#U<=Z^2:=No (q.t C) (c.te e);have w:#W<=(M/d+1)*Z^2:=No (by linarith[Nl (Z^2) V.1]) c;linarith[Nm (R*d) (CHN (N:=4*Z) (S:=S \ Vl X m J) h.vM (by omega) (by nlinarith) v w (λt H=>(tD.1 H).imp_left (K t)) (λt H=>A t (tD.1 H).1)),Nl (gS J) (NM (Nm 32539776 (by linarith[Nl #U V.2]:d*((M/d+1)*#U+#W)<=3*T*n^2)) (by unfold Z;linarith[Nm T g.2]:R*Z<=2*T*n)),Nm (R*d) (fA (s:=S) (t:=Vl X m J)),Nl #(Vl X m J) (Nl d a),h.DSC]
end
end Lb
open Real
namespace Wv
section
variable{ι κ α β γ τ:Type}{w:SC ι}{v:SC κ}{x:ι->α}{y:ι->β}{z:ι->γ}{i j k:ι}{s t:Set ι}{d a e b r c:R0}
section
open Sw Sw.oo SK
variable{P:ι->F0 C0}{p q:κ->ι}{X Y Z W:ι->C0}
lemma SC.Dy.map(h:w.Dy x)(f:α->β):w.Dy (f∘x):=let⟨s,S,g⟩:=h;⟨s,S,λ_ hi _ J e=>cA f (g _ hi _ J e)⟩
structure SC.JF(w:SC ι):Prop where
 gw:∀a,∀ᶠ i in w.F,w.R a i<=w.n i
 Ty:w.O (λi=>(gS (gS (w.n i)):R0)) 0
def SC.Mk(w:SC ι) P:=w.JF/\w.Dy P/\∃(C B:N0)(D:ι->F0 R0),w.Dy D/\∀ᶠ i in w.F,SP (P i) (D i) (w.n i) C/\Lb.SJ (P i) (w.n i) B
lemma WE(h:0<w.n i):w.aJ 1 0 i=w.n i:=by simp_all[SC.aJ,Rp]
lemma Kt(h:0<w.n i)(k:N0):w.aJ k a i=(w.n i:R0)^k*w.R a i:=by rw[SC.RF,SC.aJ,Ra,RN,Rp (by simpa)]
lemma h7{S}(g:w.Dy S)(m:∀ᶠ i in w.F,x i∈S i)(h:∀r>a,∀ᶠ i in w.F,(#(S i):R0)<=w.aJ d r i):w.Hi x d a:=let⟨s,T,hg⟩:=g;λr l=>⟨s∩{i|x i∈S i},iM T m,by filter_upwards[T,h _ l] with i hi f;exact lT (nC.2 (Fc λu t=>by grind[MB])) f⟩
abbrev gD(X Y:ι->C0) i:=‖X i-Y i‖
def SC.Yk(w:SC ι) a i:=⌊w.R a i⌋₊
lemma Tk(w:SC ι) a i:(w.Yk a i:R0)<=w.R a i:=tR (w.rP ..).le
lemma kp(h:0<w.L i)(e:0<=a):0<w.Yk a i:=Nat.floor_pos.2 (by rw[SC.RF];exact RO.2 (mN e h.le))
lemma Rtc(H:0<w.L i)(e:0<=a):w.R a i<=2*w.Yk a i:=by grind[show w.R a i<w.Yk a i+1 from lF _,show(1:R0)<=w.Yk a i by exact_mod_cast kp H e]
abbrev kd(w:SC ι) a b i:=show _<=w.Yk (a+b) i from NK (by rw[nc,RB];exact mL (Tk ..) (Tk ..) (Nn _) (w.rP ..).le)
lemma Rpw(w:SC ι) a i(k:N0):w.R a i^k=w.R (k*a) i:=by rw[SC.RF,SC.RF,ma,RN]
section
variable(m:w.Mk P)
include m
lemma SC.Mk.o0(x:ι->α):(w.o0 x).Mk P:=let⟨h,g,C,B,D,H,f⟩:=m;⟨⟨h.1,h.2⟩,g.o0 x,C,B,D,H.o0 x,f⟩
lemma SC.Mk.l0(g:v.L0 w p):v.Mk (P∘p):=let⟨h,e,C,B,D,H,f⟩:=m;⟨⟨λa=>(g.l5.e (h.gw a)).m λi q=>by rwa[g.R,g.n],(h.Ty.l0 g).c1 (Eo λi=>by simp[g.n])⟩,e.l0 g,C,B,D∘p,H.l0 g,(g.l5.e f).m λi q=>by rwa[g.n]⟩
lemma SC.Mk.cQ(f:∀ᶠ i in w.F,X i∈P i):w.Hi X 1 0:=let⟨_,g,C,B,D,_,h⟩:=m;h7 g f λr H=>(h.and (w.np.and (w.lt H 1))).m λi ⟨p,n,T⟩=>by rw[p.1.basic.s3,<-WE n];exact T.le
lemma SC.Mk.pA(u:∀ᶠ i in w.F,Y i∈P i) X:w.RA Y (jn X (gD X Y)):=let⟨_,⟨s,t,h⟩,C,B,D,A,l⟩:=m;h7 (S:=λi=>(P i).filter λz=>‖z-X i‖=gD X Y i) ⟨s,t,λi hi j J g=>by grind[Oe]⟩ (u.m λi hi=>Fm.2 ⟨hi,nS ..⟩) λr n=>(l.and (w.VR n 3)).m λi ⟨hi,T⟩=>lT (by exact_mod_cast hi.1.pA (X i) _) T.le
section
variable{u v':ι->P1}{f:ι->Lb.Tp}
lemma SC.Mk.aY(hb:0<=b)(ha:b<=a)(hu:w.Hi u 2 (-a))(hv:w.Hi v' 2 (-b))(hf:∀ᶠ i in w.F,Lb.a1 (P i) (f i))(hg:∀i,f i=(u i,v' i)\/f i=(v' i,u i)):w.Hi f 3 (-(a/2+b)):=λr hr=>by
 let⟨M,⟨s,k,g⟩,C,B,D,_,E⟩:=m;obtain⟨e,l,rfl⟩:∃e>0,r=-(a/2+b)+(e+e+e+e):=⟨(r+(a/2+b))/4,by linarith,by ring⟩;let⟨F,I,G⟩:=hu (-a+e) (by linarith);let⟨p,Q,V⟩:=hv (-b+e) (by linarith);let t:=(s∩{i|Lb.a1 (P i) (f i)})∩(F∩p);refine⟨t,iM (iM k hf) (iM I Q),?_⟩;filter_upwards[E,w.np,w.pos,w.VR oP 30,M.gw (1+(13:N0)*(a+b)),w.VR l (4000000000+4*B),((((Oc w (6:R0)).t3 ((show w.O w.L 0 from λr H=>by filter_upwards[w.pos,w.lp.e (Fg (2/r^2))] with i p h;rw[Rn p.le,SC.RF];refine lT ?_ (Real.pow_div_factorial_le_exp _ (Mp H p).le 2);linarith[ml ((di (by bound:0<r^2)).1 h) p.le]).t3 (Oc w ((a+b)/log 2)))).add (Oc w (B+6:R0))).add M.Ty) e l,k,G,V,M.gw (a/2)] with i M L q c h hw X T hu hv Y;rw[RB,SC.RF,SC.RF,ma,RN,<-SC.RF,<-SC.RF] at h;have Q k:w.aJ 2 k i=(w.n i:R0)^2*w.R k i/\w.aJ 3 k i=(w.n i:R0)^3*w.R k i:=⟨by simpa using Kt L 2,by simpa using Kt L 3⟩;have W(a:R0){k:N0}(h:k<=w.aJ 2 (-a+e) i):w.Yk a i*k<=2*w.Yk e i*w.n i^2:=by have:=mL (Tk w a i) h (Nn _) (w.rP _ _).le;rw[(Q _).1,RB,Rk,Ml,mul_inv_cancel_left₀ (w.rP a i).ne'] at this;rw[<-nC (α:=R0)];push_cast;linarith[ml (Rtc q l.le) (sN (w.n i:R0))]
 let S:=w.b6 t f i;have K:=kp q hb;have y:w.Yk b i<=w.Yk a i:=NK ((Tk ..).t (by simp[SC.RF];gcongr));let⟨m,J,z⟩:=M.2 _ (nP (K.te y) K) ((Nm _ (Np (kd ..) _)).t (by exact_mod_cast lT (mL c.le (pl (Nn _) (Tk ..) 13) (by bound) (w.rP _ _).le) h));have H:(gS J:R0)<=w.R e i:=by have o:=Rg (by positivity) (lT (by exact_mod_cast Nw 2 (kp q (by linarith)).ne':(2:R0)^(tg 2 _)<=w.Yk (a+b) i) (Tk ..));rw[rp,SC.RF,log_exp] at o;simp[Pi.add_apply,Pi.mul_apply] at X;refine(nC.2 (z.uo.t (Nd (NA (Nm _ (tS (NH (kd ..)))) _) _))).t (lT ?_ ((lb _).t X));push_cast;rw[<-md,mC (w.L i)];linarith[(ld (log_pos one_lt_two)).2 o]
 have d:=Lb.Jb (S:=S) z K y (kp q (by linarith)) (by simpa only[sq,ah] using kd w (a/2) (a/2) i) (nC.1 ((Tk ..).t Y)) (nP (by decide) (kp q l.le)) (W _ hu) (W _ hv) (λx hx=>by obtain⟨j,⟨h,H⟩,rfl⟩:=MB.1 hx;exact(g i T j H.1.1 h)▸H.1.2) λx hx=>by obtain⟨j,⟨h,H⟩,rfl⟩:=MB.1 hx;have:u j∈w.b6 F u i/\v' j∈w.b6 p v' i:=⟨MB.2 ⟨j,⟨h,H.2.1⟩,rfl⟩,MB.2 ⟨j,⟨h,H.2.2⟩,rfl⟩⟩;rcases hg j with e|e<;>simp[e,Lb.Ao,this]
 set E:=w.R e i;have hu:1<=E:=by linarith[Nn (α:=R0) B]
 rw[(Q _).2,RB,Rk,inv_mul_eq_div,<-md];refine(ld (w.rP _ _)).2 (calc
  _<=#S*(2*(w.Yk (a/2) i:R0)*(2*w.Yk b i)):=by rw[RB];have:=w.rP b i;gcongr<;>apply Rtc q<;>linarith
  _<=4*((195238656*(2*(w.Yk e i:R0))^2*gS J+B)*(w.n i:R0)^3):=by norm_cast;linarith
  _<=4*((195238656*(2*E)^2*E+B*(E^2*E))*(w.n i:R0)^3):=by have o:=LM (Nn B) (oL (Ol (n:=2) hu) hu);gcongr;exact Tk ..
  _=(w.n i:R0)^3*((3123818496+4*B)*(E^2*E)):=by ring
  _<=(w.n i:R0)^3*(E*(E^2*E)):=by gcongr;linarith
  _=_:=by simp only[RB,E];ring)
lemma SC.Mk.LST(U:w.Hi u 2 (-a))(v:w.Hi v' 2 (-b))(f:∀ᶠ i in w.F,Lb.a1 (P i) (u i,v' i)):w.Hi (jn u v') 3 (-(min (a/2+b) (b/2+a))):=by
 have c {u a}(U:w.Hi u 2 (-a))(h:∀ᶠ i in w.F,u i∈P i×ˢ P i):w.Hi u 2 (-(max a 0)):=by
  rcases Lt 0 a with A|A;·rwa[mE A]
  rw[Me A,gZ];simpa[oa] using(m.cQ (h.m λ_ e=>(Fp.1 e).1)).p0 (m.cQ (h.m λ_ e=>(Fp.1 e).2))
 have H:=c U (f.m λ_ e=>e.1);have g:=c v (f.m λ_ e=>e.2.1);rcases Lt b a with h|h;·exact(m.aY (lr b 0) (MX h lR) H g f (λ_=>.inl rfl)).mo (by grind)
 exact(m.aY (lr a 0) (MX h lR) g H f (λ_=>.inr rfl)).mo (by grind)
end
end
variable{f g k l:ι->C0}{H:R0}
lemma SC.pE.f2(gl:v.pE w p q)(h:(w.o0 x).Dy z)(e:x∘p=x∘q):z∘p=ᶠ[v.F] z∘q:=let⟨s,T,g⟩:=h;((gl.ll.l5.e T).and (gl.r.l5.e T)).m λi ⟨t,J⟩=>g _ t _ J (Oe.2 ⟨gl.a2 i,cF e i⟩)
lemma SC.pE.s8(_gl:v.pE w p q)(m:ι->τ):v.RA (m∘p) p:=((va _ p).map m).rk
abbrev SC.pE.Gp(gl:v.pE w p q)(P:x∘p=x∘q)(V:y∘p=y∘q)(h0:(v.o0 p).Lo (z∘q) 0 H)(h:∀r>0,∃t b,0<t/\t<=r/\b<H/\(w.o0 (jn x (jn y (w.p0 t f g)))).Hi z 0 b):=show _\/v.I _ 0 by
 rcases bo v (f∘p-f∘q) 0 with⟨d,D,S⟩|hu
 ·rcases bo v (g∘p-g∘q) 0 with⟨e,u,s⟩|hu
  ·let⟨t,b,_,T,B,A⟩:=h (-(max d e)) (by simp[D,u]);let n:=(S.mo (show d<=-t by grind)).f1.rk;let o:=(s.mo (show e<=-t by grind)).f1.rk;rw[gl.r.c0,gl.ll.c0] at n o;have n:v.RA ((jn x (jn y (w.p0 t f g)))∘q) p:=by change v.RA (jn (x∘q) (jn (y∘q) ((w.p0 t f g)∘q))) p;rw[<-P,<-V];exact((va v p).map x).rk.p0 (((va v p).map y).rk.p0 ((n.t (gl.s8 _)).p0 (o.t (gl.s8 _))))
   exact(B.ng (h0.le ((A.l0 (gl.r.o0 _)).C6 n))).elim
  ·exact Or.inr hu
 ·exact Or.inl hu
lemma GW(X Y:ι->C0):gD X Y=gD Y X:=funext λ_=>nS ..
def GD(X Y Z W:ι->C0):=Wv.jn (Wv.jn X Z) (Wv.jn Y W)
lemma SC.Hi.a4(H:w.Hi x d a)(f:w.Lo y 0 b)(h:w.RA y x):(w.o0 y).Hi x d (a-b):=by simpa[sZ] using(H.a6 h).sw.RZ f
structure SC.eH(w:SC ι)(P:ι->F0 C0)(X Y:ι->C0):Prop where
 MK:w.Mk P
 fst:∀ᶠ i in w.F,X i∈P i
 snd:∀ᶠ i in w.F,Y i∈P i
 f4:w.Lo (Wv.jn X Y) 2 0
section
variable(m:w.eH P X Y)
include m
lemma SC.eH.swap:w.eH P Y X:=⟨m.MK,m.snd,m.fst,m.f4.sw⟩
alias SC.eH.sw:=SC.eH.swap
abbrev SC.eH.hi:=m.MK.cQ m.fst
lemma SC.eH.g1:(w.o0 Y).Lo X 1 0:=by grind[m.f4.sw.RZ m.sw.hi]
lemma SC.eH.p3:w.SZ X 1 0:=⟨m.g1.F5,m.hi⟩
lemma SC.eH.Q:w.Hi (gD X Y) 1 0:=let⟨_,_,C,B,D,f,H⟩:=m.1;h7 f ((m.2.and (m.3.and H)).m λi ⟨a,b,h⟩=>h.1.basic.c5 _ a _ b) λr l=>(H.and (w.np.and (w.S5 1 l C))).m λi ⟨p,g,T⟩=>lT (by exact_mod_cast p.1.s6:((D i).card:R0)<=C*w.n i) (WE g▸T).le
lemma SC.eH.radius:(w.o0 X).SZ (gD X Y) 1 0:=⟨m.sw.g1.uz (m.MK.pA m.snd X).To,m.Q.o0 _⟩
lemma SC.eH.L5:w.SZ (gD X Y) 1 0:=⟨m.radius.lo.F5,m.Q⟩
lemma SC.eH.g5(A:w.Hi (jn x (gD X Y)) 1 c):∃(κ:Type)(v:SC κ)(p q:κ->ι),v.pE w p q/\x∘p=x∘q/\(∀ᶠ i in v.F,Lb.a1 (P (p i)) (GD (X∘p) (Y∘p) (X∘q) (Y∘q) i))/\v.Lo (GD (X∘p) (Y∘p) (X∘q) (Y∘q)) 3 (-c):=by
 let⟨κ,v,p,q,gl,n,u⟩:=dR (m.f4.HI A);refine⟨κ,v,p,q,gl,cA (Pf∘·) n,?_,?_⟩
 ·filter_upwards[gl.r.l5.e (m.fst.and m.snd),gl.ll.l5.e (m.fst.and (m.snd.and (show ∀ᶠ i in w.F,X i≠Y i by by_contra e;let⟨s,t,f⟩:=(show w.Dy (gD X Y) from⟨{i|X i=Y i},(a9 e).m λ_=>oF,λi hi j J _=>by simp_all[gD]⟩).s3.hi 1 oP;let⟨i,hi,c,H⟩:=((m.L5.1 (-1) (by norm_num) s t).and (f.and (show∀ᶠ i in w.F,w.R 1 i<w.aJ 1 (-1) i by filter_upwards[m.MK.1.gw 3,w.np,w.pos] with i f g q;simp[SC.aJ,SC.RF,exp_lt_exp] at f⊢;linarith[(le_log_iff_exp_le (by exact_mod_cast g)).2 f]))).exists;exact H.ng (hi.t c)))),gl.sJ m.MK.2.1] with i ⟨H,f⟩⟨g,l,D⟩ T;rw[<-show P (p i)=P (q i) from T] at H f;exact⟨Fp.2 ⟨g,H⟩,Fp.2 ⟨l,f⟩,D,cA Ps (cF n i)⟩
 let o:=(m.f4.l0 gl.ll).C2 (u.lV gl.ll _);norm_num at o;exact o.g1 ((va _ _).map Lb.Ek)
lemma SC.eH.Kw(H:w.Hi x 0 a)(f:w.Hi y 0 b)(g:w.Lo z 0 c)(r:w.RA z (gD X Y))(h:w.RA z (jn x y)):w.Hi (jn (jn x y) (gD X Y)) 1 (a+b-c):=by grind[(H.p0 f).C2 ((m.L5.hi.a4 g r).C6 h)]
lemma SC.eH.vO(rx:w.RA x X)(ry:w.RA y Y)(f:w.Hi x 0 r)(g:w.Hi y 0 r)(rz:w.RA z (gD X Y))(h:w.RA z (jn x y)):w.Hi z 0 (r/2):=by
 let⟨a,A⟩:=f.s3;let⟨b,B⟩:=g.s3;have l:w.Lo (jn (jn x y) (gD X Y)) 1 (min (a/2+b) (b/2+a)):=pV λc T=>by let⟨κ,v,p,q,⟨L,K,_⟩,f,t,l⟩:=m.g5 T;have G{α X Y}{x:ι->α}{a}(m:w.eH P X Y)(r:w.RA x X)(A:w.SZ x 0 a)(e:x∘p=x∘q):=(m.hi.l0 L).C2 (((m.hi.l0 K).a4 (A.lo.l0 L) (e▸r.l0 K)).C6 (r.l0 L));have h:=G m rx A (cA (Pf∘·) f);have H:=G m.sw ry B (cA (Ps∘·) f);norm_num at h H;grind[l.le ((m.MK.l0 L).LST h H t)]
 refine pH λc T=>?_;rcases min_choice (a/2+b) (b/2+a) with H|H<;>linarith[H,l.le (m.Kw A.hi B.hi T rz h),A.lo.le f,B.lo.le g]
end
structure Pu where
 points:F0 C0
 u:C0->C0
 v:C0->C0
 vO:R0->C0
def Pu.oC(C:Pu):=∀x∈C.points,∀y∈C.points,(C.u x-C.u y)*(C.v x-C.v y)=C.vO ‖x-y‖
abbrev YP(C:ι->Pu) i:=(C i).points
abbrev cu(C:ι->Pu)(X:ι->C0) i:=(C i).u (X i)
abbrev cv(C:ι->Pu)(X:ι->C0) i:=(C i).v (X i)
abbrev cd(C:ι->Pu) X Y:=(cu C X-cu C Y)*(cv C X-cv C Y)
abbrev SC.px(w:SC ι) C t X:=w.p0 t (cu C X) (cv C X)
abbrev SC.bD(w:SC ι) C t X Y:=w.c0 t (cd C X Y)
variable{F G:R0->R0}{C:ι->Pu}
def SC.Kj(w:SC ι)(x:ι->α):=∀⦃i j⦄,w.b4 i=w.b4 j->x i=x j
lemma SC.Kj.dep(h:w.Kj x):w.Dy x:=DO _ _ λe=>h e
lemma SC.Kj.o0(h:w.Kj x)(y:ι->β):(w.o0 y).Kj x:=λ_ _ e=>h (Oe.1 e).1
lemma SC.Kj.l0(h:w.Kj x)(g:v.L0 w p):v.Kj (x∘p):=λ_ _ e=>h ((g.F4 ..).1 e)
lemma SC.Kj.eq(h:w.Kj x)(g:v.pE w p q):x∘p=x∘q:=funext λi=>h (g.a2 i)
lemma SC.Lo.ZW(h:(w.o0 x).Lo y d a)(g:w.Hi y d a)(r:w.RA z y)(H:w.Lo z 0 b):(w.o0 x).Lo z 0 b:=by have G:=(g.a4 H r).C6 (rR w x z);rw[oj] at G;simpa using h.yv G
structure SC.PH(w:SC ι)(C:ι->Pu):Prop where
 MK:w.Mk (YP C)
 f2:w.Kj C
 g0:∀ᶠ i in w.F,(C i).oC
section
variable(h:w.PH C)
include h
lemma SC.PH.du X:(w.o0 X).Dy (cu C X):=DO _ _ λe=>cG Pu.u (h.f2 (Oe.1 e).1) (Oe.1 e).2
lemma SC.PH.dv X:(w.o0 X).Dy (cv C X):=DO _ _ λe=>cG Pu.v (h.f2 (Oe.1 e).1) (Oe.1 e).2
lemma SC.PH.px a X:w.RA (w.px C a X) X:=(((h.du X).c0 a).p0 ((h.dv X).c0 a)).rk
lemma SC.PH.bD(m:w.eH (YP C) X Y)(a:R0):w.RA (w.bD C a X Y) (gD X Y):=((show(w.o0 (gD X Y)).Dy (cd C X Y) from⟨_,h.g0.and (m.fst.and m.snd),λi p j J e=>(p.1 _ p.2.1 _ p.2.2).t ((cG _ (h.f2 (Oe.1 e).1) (Oe.1 e).2).t (J.1 _ J.2.1 _ J.2.2).s)⟩).c0 _).rk
lemma SC.PH.aQ(m:w.eH (YP C) X Y){f g}(A:0<=a)(F:w.RA (w.c0 a f) X)(G:w.RA (w.c0 a g) Y)(u:w.O f 0)(e:w.RA (w.c0 a (f+g)) (w.bD C b X Y)):w.Hi (w.c0 a f) 0 0:=by let⟨S,v,p,q,gl,l,E,o⟩:=m.g5 (m.L5.hi.a6 (e.t (h.bD m b))).sw;rw[gZ] at o;have⟨M,K,_⟩:=gl;have N:=m.MK.l0 M;have y:=N.cQ (E.m λ_ e=>(Fp.1 e.2.1).1);have z:=E.m λ_ e=>(Fp.1 e.2.1).2;have R:v.eH _ (X∘p) (X∘q):=⟨N,E.m λ_ e=>(Fp.1 e.1).1,E.m λ_ e=>(Fp.1 e.1).2,pV λt T=>o.le (by have:=((T.p0 y).a6 ((N.pA z (X∘q)).t (jL.snd.p0 (SC.Dy.rk ⟨_,E,λi hi j J h=>hi.2.2.2.symm.t ((cA (λz:P1×C0=>‖z.1.1-z.2‖) (Oe.1 h).2).t J.2.2.2)⟩)))).uz (jL.fst.p0 (jL.snd.p0 jU));norm_num at this;exact this)⟩;have h:=((Db u A).l0 M).p0 ((Db u A).l0 K);have A:=F.l0 M;have B:=F.l0 K;have C:=G.l0 M;have D:=G.l0 K;simp[<-M.c0,<-K.c0,za] at A B C D h;let⟨c,Q⟩:=(h.uz (rD jL jU)).s3;have U:=(R.hi.p0 R.sw.hi).a4 Q.lo (rD (A.S8 (X∘q)) (B.C8 (X∘p)));have V:=(y.p0 (N.cQ z)).a4 Q.lo (((gl.eq l).c1 (Eo λi=>by simp;ring)).rk.t (rD (D.C8 (Y∘p)) (C.S8 (Y∘q))));rw[oa,za,zs] at U V;have T:=(N.o0 _).LST U V E;have l:=o.HI Q.hi;rw[sZ] at l;rw[min_self] at T;have J:v.Hi _ 0 0:=Q.hi.mo (by linarith only[l.le T]);have n:=dA (Sf (v.o0 (X∘q)) (v.c0 a (f∘p-f∘q))) (SC.Hi.o0 B _);rw[sA] at n;have H:=(J.o0 _).uz n;rw[Ovr,M.c0] at H;refine pH λt L=>SC.Lo.le ?_ H;simpa using R.g1.ZW R.hi (F.l0 M) (L.l0 M)
end
structure SC.Pp(w:SC ι)(C:ι->Pu)(X:ι->C0)(F:R0->R0):Prop where
 pN:w.PH C
 Lv:∀ᶠ i in w.F,X i∈(C i).points
 f4:w.Lo X 1 0
 bu:w.O (cu C X) 0
 bv:w.O (cv C X) 0
 s3:∀a,0<=a->w.SZ (w.px C a X) 0 (F a)
structure SC.oU(w:SC ι)(C:ι->Pu)(X Y:ι->C0)(F G:R0->R0):Prop where
 ll:w.Pp C X F
 right:w.Pp C Y G
 f4:w.Lo (Wv.jn X Y) 2 0
alias SC.oU.r:=SC.oU.right
section
variable(h:w.Pp C X F)
include h
abbrev SC.Pp.hi:=h.pN.MK.cQ h.Lv
lemma SC.Pp.l0(e:v.L0 w p):v.Pp (C∘p) (X∘p) F:=⟨⟨h.pN.MK.l0 e,h.pN.f2.l0 e,e.l5.e h.pN.g0⟩,e.l5.e h.Lv,h.f4.l0 e,h.bu.l0 e,h.bv.l0 e,λa A=>by let T:=(h.s3 a A).l0 e;rwa[<-e.p0] at T⟩
lemma SC.Pp.o0(e:(w.o0 x).Lo X 1 0):(w.o0 x).Pp C X F:=⟨⟨h.pN.MK.o0 x,h.pN.f2.o0 x,h.pN.g0⟩,h.Lv,e,h.bu,h.bv,λa A=>⟨e.ZW h.hi (h.pN.px a X) (h.s3 a A).lo,(h.s3 a A).hi.o0 x⟩⟩
lemma SC.Pp.nn(A:0<=a):0<=F a:=(h.s3 a A).hi.nn
lemma SC.Pp.gN(A:0<=a)(e:a<=b):(w.o0 (w.px C a X)).SZ (w.px C b X) 0 (F b-F a):=let H:=h.s3 b (A.t e);let G:=h.s3 a A;⟨by grind[H.lo.HI G.hi],H.hi.a4 G.lo (pQ w _ _ e)⟩
abbrev SC.Pp.mo A(e:a<=b):=Sn.1 (h.gN A e).hi.nn
abbrev SC.Pp.wk A(e:a<=b):=(h.gN A e).lo.le (UX w _ _ e)
abbrev SC.Pp.top A:=(h.s3 a A).lo.le (UW h.bu h.bv A)
lemma SC.Pp.zero:F 0=0:=la (by simpa using h.top lR) (h.nn lR)
lemma SC.Pp.Zo:∃(κ:Type)(v:SC κ)(p q:κ->ι),v.pE w p q/\v.oU (C∘p) (X∘p) (X∘q) F F/\(v.o0 p).Lo (X∘q) 1 0:=let⟨κ,v,p,q,g,L⟩:=D4 h.f4;⟨κ,v,p,q,g,⟨h.l0 g.ll,h.pN.f2.eq g▸h.l0 g.r,by simpa[oa] using(h.f4.l0 g.ll).C2 (L.lV g.ll X)⟩,L⟩
end
section
variable(h:w.oU C X Y F G)
include h
lemma SC.oU.rH:w.eH (YP C) X Y:=⟨h.ll.pN.MK,h.ll.Lv,h.r.Lv,h.f4⟩
lemma SC.oU.sw:w.oU C Y X G F:=⟨h.r,h.ll,h.f4.sw⟩
lemma SC.oU.o0(e:(w.o0 x).Lo (jn X Y) 2 0):(w.o0 x).oU C X Y F G:=let H:(w.o0 x).eH (YP C) X Y:=⟨h.ll.pN.MK.o0 x,h.ll.Lv,h.r.Lv,e⟩;⟨h.ll.o0 H.p3.lo,h.r.o0 H.sw.p3.lo,e⟩
lemma SC.oU.b5(_ha:0<=a):w.RA (w.bD C a X Y) (jn (w.px C a X) (w.px C a Y)):=let H:=LR w _ _;have n:=rR w _ _;RM (rD H.fst n.fst) (rD H.snd n.snd) (h.ll.bu.sub h.r.bu) (h.ll.bv.sub h.r.bv)
abbrev SC.oU.l6 A e:=h.rH.vO (h.ll.pN.px a X) (h.ll.pN.px a Y) (h.ll.s3 a A).hi ((h.r.s3 a A).hi.mo e) (h.ll.pN.bD h.rH a) (h.b5 A)
end
lemma r7(w:SC ι) a f:∃g,(w.o0 (w.c0 a f)).Dy g/\w.O (f-g) (-a):=by let u:=w.o0 (w.c0 a f);let r i:=ch (⟨i,(u.M1 i i).2 rfl⟩:∃x,x∈u.b4 i);refine⟨f∘r,DO _ _ (λh=>cA f (by simp[r,u,h])),Br (Eo λi=>?_)⟩;let H:=Oe.1 ((u.M1 _ _).1 (CL _):u.b4 i=u.b4 (r i));apply H.2.t;simp[SC.c0,SC.d7,jn,SC.R,bx H.1]
lemma VI(n:∀{κ}{v:SC κ}{p q},v.pE w p q->v.O ((f∘p-f∘q)*(f∘p+f∘q)) (-b)->v.O (f∘p-f∘q) (-a)\/v.O (f∘p+f∘q) (-a)):w.RA (w.c0 a f) (w.c0 b (f*f)):=pH λr o=>by let⟨κ,v,p,q,g,G,L⟩:=dR o;let H:=g.s8 (w.c0 a f);rw[<-g.ll.c0] at H;rw[<-g.r.c0] at L;exact L.le ((n g ((g.eq G).c1 (Eo λi=>by simp;ring))).elim (λh=>h.f1.rk.t H) λh=>by rw[Ac,<-sb] at h;exact h.rk.t (RX H))
lemma qT(F:w.I f 0) a:w.RA (w.c0 a f) (w.c0 a (f*f)):=VI λ{_ v p q}g h=>by
 rcases bo v (f∘p+f∘q) 0 with⟨b,B,H⟩|hu;·rw[mC] at h;exact .inr (h.c9 ((bo v _ 0).elim (λ⟨c,C,n⟩=>((Mx B C).ng ((F.l0 g.ll).le ((((H.mo (lM b c)).add (n.mo (lr b c))).t3 (Oc v (1/2:C0))).c1 (Eo λi=>by simp;ring)))).elim) id))
 exact .inl (h.c9 hu)
lemma rK(h:w.RA (w.c0 a (f*g)) x)(G:w.RA (w.c0 a g) x)(p:w.I g 0)(o:w.O f 0)(H:w.O g 0):w.RA (w.c0 a f) x:=rY (Uv h G (o.t3 H) p) ((Oz w _).c1 (p.ne.m λi h=>(sE.2 (Mc _ h)).s))
lemma SC.Hi.zb(h:w.Hi x 0 0)(g:w.Hi y 0 0):w.Hi (jn x y) 0 0:=by simpa[za] using h.p0 g
lemma SC.Pp.Com(h:w.Pp C X F)(A:0<=a)(K:w.Dy k)(ik:w.I k 0)(ok:w.O k 0)(o:w.Hi (w.c0 c (cu C X-k*cv C X)) 0 0)(J:a<=c)(B:a+a<=c+b)(L:w.Hi (w.c0 b (cv C X)) 0 0):F a=0:=by
 let y:=jn (w.c0 c (cu C X-k*cv C X)) (w.c0 b (cv C X));obtain⟨κ,v,p,q,gl,m,_⟩:=(h.o0 (by simpa using h.f4.HI (o.zb L))).Zo;have u:v.Hi (v.c0 c ((cu C X-k*cv C X)∘p)) 0 0:=by rw[gl.ll.c0];exact((va w y).s3.hi.f0).l0 gl.ll
 have Q:=(K.o0 y).l0 gl.ll;have ok:=(ok.o0 y).l0 gl.ll;have V:=m.ll.pN.aQ m.rH A (m.ll.pN.px a _).snd (RX (m.ll.pN.px a _).snd) m.ll.bv (by rw[<-sa];have v:=m.ll.bv.sub m.r.bv;exact(VI λ_ H=>(Km _ _ (-a)).elim Or.inl λe=>.inr (by rw[mC] at H;simpa using H.d9 e)).t (rK ((((gl.eR ((va _ _).map Pf)).mul (gl.eR ((va _ _).map Ps))).mo (show-c+-b<=-(a+a) by linarith)).c1 (by filter_upwards[gl.sJ (K.o0 y)] with i S;change k (p i)=k (q i) at S;have H:C (p i)=C (q i):=cF ((h.pN.f2.o0 y).eq gl) i;simp[cd,Fa,Pi.sub_apply,Pi.mul_apply,cu,cv,H,S];ring)).f1.rk (Q.kn _ _) ((ik.o0 y).l0 gl.ll) (v.t3 v) ok));have n:=dA (LR v (v.c0 a (cu (C∘p) (X∘p)-(k∘p)*cv (C∘p) (X∘p))) _) (RM (Q.kn _ _) jU ok m.ll.bv);rw[sA] at n;exact la ((m.ll.s3 _ A).lo.le ((((u.uz (Hf v _ J)).zb V).uz n).zb V)) (m.ll.nn A)
end
section
open TrivSqZeroExt
variable{p q:κ->ι}
section
abbrev Jt:=DualNumber C0
def tj(f g:ι->C0)(i:ι):Jt:=inl (f i)+inr (g i)
def bC(f:ι->Jt) i:=fst (f i)
def d4(f:ι->Jt) i:=snd (f i)
variable{f g h:ι->Jt}
@[simp] lemma lj(f g:ι->C0):bC (tj f g)=f:=by ext i:1;simp[bC,tj]
@[simp] lemma LJ(f g:ι->C0):d4 (tj f g)=g:=by ext i:1;simp[d4,tj]
@[simp] lemma bB(f g:ι->Jt):bC (f+g)=bC f+bC g:=rfl
@[simp] lemma Zt(f g:ι->Jt):d4 (f+g)=d4 f+d4 g:=rfl
@[simp] lemma bb(f g:ι->Jt):bC (f-g)=bC f-bC g:=rfl
@[simp] lemma Dt(f g:ι->Jt):d4 (f-g)=d4 f-d4 g:=rfl
@[simp] lemma bA(f g:ι->Jt):bC (f*g)=bC f*bC g:=rfl
@[simp] lemma Zm(f g:ι->Jt):d4 (f*g)=bC f*d4 g+d4 f*bC g:=funext λ_=>DualNumber.snd_mul ..
@[simp] lemma ZP(f:ι->Jt):bC f⁻¹=(bC f)⁻¹:=rfl
@[simp] lemma XD(f:ι->Jt):d4 f⁻¹=-((bC f)⁻¹*d4 f*(bC f)⁻¹):=rfl
@[simp] lemma ZQ:bC (1:ι->Jt)=1:=rfl
lemma SC.O.b0(h:w.O f a):w.O (bC f) a:=h.of_le (Eo λi=>by simp[bC,norm_def])
lemma SC.O.d0(h:w.O f a):w.O (d4 f) a:=h.of_le (Eo λi=>by simp[d4,norm_def])
lemma Oj(F:w.O (bC f) a)(g:w.O (d4 f) a):w.O f a:=λr m=>by let⟨s,S,H⟩:=eB m;filter_upwards[F _ S,g _ S,w.S5 0 H 2] with i h J l;rw[tM] at l;rw[norm_def];exact(al h J).t l.le
lemma SC.O.ji(h:w.O f 0)(e:w.I (bC f) 0):w.O f⁻¹ 0:=let H:w.O _ 0:=by simpa[gZ] using e.i2
 Oj H ((H.t3 h.d0).t3 H).neg
lemma SC.I.jM(h:w.I (bC f) 0):f*f⁻¹=ᶠ[w.F] 1:=h.ne.m λ_=>TrivSqZeroExt.mul_inv_cancel
def SC.ob(w:SC ι) a f:=w.p0 a (bC f) (d4 f)
lemma SC.pE.ob(h:v.pE w p q)(e:w.ob a f∘p=w.ob a f∘q):v.O (f∘p-f∘q) (-a):=(h.p9 e).elim Oj
lemma SC.O.ob(h:w.O (f-g) (-a)):w.RA (w.ob a f) (w.ob a g):=(h.b0.rk.S8 _).p0 (h.d0.rk.C8 _)
lemma SC.L0.ob(h:v.L0 w p) a f:v.ob a (f∘p)=w.ob a f∘p:=h.p0 a (bC f) (d4 f)
abbrev SC.Hi.ob(h:w.Hi (w.ob a f) d b)(gl:v.L0 w p):=gl.ob a f▸h.l0 gl
lemma SC.Dy.ob(h:w.Dy f) a:w.Dy (w.ob a f):=((h.map fst).c0 a).p0 ((h.map snd).c0 a)
lemma kj(h:∀{κ}{v:SC κ}{p q},v.pE w p q->x∘p=x∘q->v.O (f∘p-f∘q) (-a)):w.RA (w.ob a f) x:=SC.RA.p0 (dT λc e=>(h c e).b0) (dT λc e=>(h c e).d0)
end
section
variable{f g h l m:ι->Jt}{H:R0}
lemma Ja(F:w.RA (w.ob a f) x)(G:w.RA (w.ob a g) x):w.RA (w.ob a (f+g)) x:=(dA F.fst G.fst).p0 (dA F.snd G.snd)
lemma dB(F:w.RA (w.ob a f) x)(G:w.RA (w.ob a g) x):w.RA (w.ob a (f-g)) x:=(rD F.fst G.fst).p0 (rD F.snd G.snd)
lemma Vb(F:w.RA (w.ob a f) x):w.RA (w.ob a (-f)) x:=(RX F.fst).p0 (RX F.snd)
lemma SC.Dy.op(h:w.Dy x)(g:w.Dy y)(f:α->β->γ):w.Dy (λi=>f (x i) (y i)):=(h.p0 g).map f.uncurry
structure SC.CV(w:SC ι)(f:ι->Jt):Prop where
 f2:w.Dy f
 rt:w.O f 0
lemma SC.CV.c2(w:SC ι) a:w.CV (λ_=>a):=⟨DO _ _ λ_=>rfl,Oc _ _⟩
lemma UU(e:f=ᶠ[w.F] g) a:w.iK (w.ob a f) (w.ob a g):=let h:=(Oz w _).c1 (e.m λ_ n=>(sE.2 n).s);⟨h.ob,h.f1.ob⟩
section
variable(F:w.CV f)
include F
lemma SC.CV.add(G:w.CV g):w.CV (f+g):=⟨F.f2.op G.f2 (·+·),F.rt.add G.rt⟩
lemma SC.CV.sub(G:w.CV g):w.CV (f-g):=⟨F.f2.op G.f2 (·-·),F.rt.sub G.rt⟩
lemma SC.CV.mul(G:w.CV g):w.CV (f*g):=⟨F.f2.op G.f2 (·*·),F.rt.t3 G.rt⟩
lemma SC.CV.neg:w.CV (-f):=⟨F.f2.map (-·),F.rt.neg⟩
lemma SC.CV.i2(n:w.I (bC f) 0):w.CV f⁻¹:=⟨F.f2.map (·⁻¹),F.rt.ji n⟩
lemma SC.CV.l0(g:v.L0 w p):v.CV (f∘p):=⟨F.f2.l0 g,F.rt.l0 g⟩
lemma SC.CV.rk(h:w.RA (w.ob a g) x):w.RA (w.ob a (f*g)) x:=(kj λr e=>((F.rt.l0 r.ll).bL (r.ob e)).c1 ((r.sJ F.f2).m λi H=>by simp_all[mb])).t h
lemma SC.CV.r8(n:w.I (bC f) 0)(h:w.RA (w.ob a (f*g)) x):w.RA (w.ob a g) x:=(UU (n.jM.m λi J=>by simp at J⊢;grind) a).1.t ((F.i2 n).rk h)
end
lemma Hd{l:ι->τ}(h:w.Hi y 0 (H+H))(X:w.RA x y)(Z:w.RA x z)(L:(w.o0 z).Lo l 0 H)(o:w.RA l (jn z y)):w.Hi x 0 H:=by grind[h.Hd ((L.uz o.To).C6 Z) X]
end
end
section
variable{p q:κ->ι}{X Y Z W:ι->C0}
section
variable{f g k l m:ι->C0}{F G:R0->R0}{C:ι->Pu}
lemma SC.I.qB(h:w.I f 0)(o:w.O g 0)(i:w.I g 0):w.I (f/g) 0:=by simpa using(h.c1 (i.ne.m λ_ e=>(dm _ e).s):w.I (f/g*g) 0).c9 o
lemma SC.Dy.mj(h:(w.o0 x).Dy z)(e:(w.o0 y).Dy x):(w.o0 y).Dy z:=let⟨s,S,g⟩:=h;let⟨t,T,u⟩:=e;⟨s∩t,iM S T,λi hi j J H=>g i hi.1 j J.1 (Oe.2 ⟨(Oe.1 H).1,u i hi.2 j J.2 H⟩)⟩
abbrev sl(C:ι->Pu) X Y:=(cu C X-cu C Y)/(cv C X-cv C Y)
abbrev IP(C:ι->Pu) X Y:=cu C X-sl C X Y*cv C X
abbrev SC.RY(w:SC ι) C a X Y:=w.c0 a (sl C X Y)
abbrev SC.l1(w:SC ι) C a X Y:=w.p0 a (sl C X Y) (IP C X Y)
lemma SC.L0.RY(e:v.L0 w p) C a X Y:v.RY (C∘p) a (X∘p) (Y∘p)=w.RY C a X Y∘p:=e.c0 a (sl C X Y)
def JR(F:R0->R0) a:=∀t>a,F a<F t
lemma SC.L0.px(e:v.L0 w p) C a X:v.px (C∘p) a (X∘p)=w.px C a X∘p:=e.p0 a (cu C X) (cv C X)
lemma SC.L0.bD(e:v.L0 w p) C a X Y:v.bD (C∘p) a (X∘p) (Y∘p)=w.bD C a X Y∘p:=e.c0 a (cd C X Y)
structure SC.Wd(w:SC ι)(C:ι->Pu)(X:ι->C0)(F:R0->R0):Prop extends w.Pp C X F where
 ux:∀a>0,¬w.Hi (w.c0 a (cu C X)) 0 0
 vx:∀a>0,¬w.Hi (w.c0 a (cv C X)) 0 0
structure SC.Ed(w:SC ι)(C:ι->Pu)(X Y:ι->C0)(F:R0->R0):Prop where
 ll:w.Wd C X F
 right:w.Wd C Y F
 f4:w.Lo (Wv.jn X Y) 2 0
alias SC.Ed.r:=SC.Ed.right
section
variable(h:w.Wd C X F)
include h
lemma SC.Wd.pos a(A:0<a):0<F a:=lN λe=>h.ux a A ((h.s3 a A.le).hi.f0.mo e)
lemma SC.Wd.l0(e:v.L0 w p):v.Wd (C∘p) (X∘p) F:=⟨h.toPp.l0 e,λa A H=>h.ux a A (.d6 (by rwa[<-e.c0]) e),λa A H=>h.vx a A (.d6 (by rwa[<-e.c0]) e)⟩
lemma SC.Wd.o0(e:(w.o0 x).Lo X 1 0):(w.o0 x).Wd C X F:=⟨h.toPp.o0 e,λa A H=>h.ux a A (pH λt L=>(e.ZW h.hi (h.pN.px a _).fst L).le H),λa A H=>h.vx a A (pH λt L=>(e.ZW h.hi (h.pN.px a _).snd L).le H)⟩
lemma SC.Wd.SEP(e:w.Dy f):w.I (cu C X-f) 0:=(bo w _ 0).rl λ⟨b,B,H⟩=>h.ux _ (gs.2 B) ((e.c0 (-b)).s3.hi.uz (O.rk (by rwa[gn])))
lemma SC.Wd.spv(e:w.Dy f):w.I (cv C X-f) 0:=(bo w _ 0).rl λ⟨b,B,H⟩=>h.vx _ (gs.2 B) ((e.c0 (-b)).s3.hi.uz (O.rk (by rwa[gn])))
lemma SC.Wd.AE(q:w.Dy f)(Q:w.Dy g)(v:w.Dy l)(V:w.Dy k)(W:w.I l 0)(P:w.I k 0)(o:w.O l 0)(K:w.O k 0):w.I ((cu C X-f)*k-(cv C X-g)*l) 0:=by have D:=v.op V (·/·);refine(bo w _ 0).rl λ⟨b,B,H⟩=>(h.pos (-b/2) ?_).ne' (h.Com ?_ D (W.qB K P) (o.qB P) (((q.op (D.op Q (·*·)) (·-·)).c0 (-b)).s3.hi.uz (O.rk (by rw[gn];exact(H.qB P).c1 (P.ne.m λi _=>by simp;grind)))) ?_ ?_ (oZ h.bv))<;>linarith
lemma SC.Wd.Zo:∃(κ:Type)(v:SC κ)(p q:κ->ι),v.pE w p q/\v.Ed (C∘p) (X∘p) (X∘q) F/\(v.o0 p).Lo (X∘q) 1 0:=let⟨κ,v,p,q,g,H,L⟩:=h.toPp.Zo;⟨κ,v,p,q,g,⟨h.l0 g.ll,h.pN.f2.eq g▸h.l0 g.r,H.f4⟩,L⟩
end
section
variable(h:w.oU C X Y F G)(iu:w.I (cu C X-cu C Y) 0)(iv:w.I (cv C X-cv C Y) 0)
include h iu iv
lemma SC.oU.gw(A:0<a)(n:F a=0)(u:G a=0):F (3/2*a)=0:=by
 obtain⟨f,t,S⟩:=r7 w a _;obtain⟨g,s,J⟩:=r7 w a _;let d:=w.o0 (jn (w.c0 a (cu C X-cu C Y)) (w.c0 a (cv C X-cv C Y)));have j:d.oU C X Y F G:=h.o0 (by simpa[n,u] using h.f4.HI (((h.ll.s3 a A.le).hi.p0 (h.r.s3 a A.le).hi).uz ((rD (LR w _ _).fst (rR w _ _).fst).p0 (rD (LR w _ _).snd (rR w _ _).snd))));have T:=(j.ll.s3 a A.le).hi.L8;rw[n] at T;have l:d.Dy f:=t.mj ((va _ _).map Pf);have m:d.Dy g:=s.mj ((va _ _).map Ps);have E:d.O f 0:=(by simpa using(j.ll.bu.sub j.r.bu).sub (S.mo (by linarith)));have I:d.O g 0:=(by simpa using(j.ll.bv.sub j.r.bv).sub (J.mo (by linarith)));have n:=iv.a7 J (lZ.2 A);have M:=(E.qB n).neg;have u:=j.ll.pN.px (a+a) X;have P:=j.ll.pN.px (a+a) Y;refine j.ll.Com ?_ (l.op m (λx y=>-(x/y))) ((iu.a7 S (lZ.2 A)).qB I n).neg M ((j.ll.pN.aQ j.rH ?_ (dA (RM u.fst (m.kn _ _) j.ll.bu I) (RM u.snd (l.kn _ _) j.ll.bv E)) (rD (RX (dA (RM P.fst (m.kn _ _) j.r.bu I) (RM P.snd (l.kn _ _) j.r.bv E))) ((l.op m (·*·)).kn _ Y)) ((j.ll.bu.t3 I).add (j.ll.bv.t3 E)) (O.rk ((S.mul J).neg.mo ?_|>.c1 ?_))).uz (rK (O.rk ((Oz d _).c1 ?_)) (m.kn _ _) n (j.ll.bu.sub (M.t3 j.ll.bv)) I)) ?_ ?_ T;all_goals try linarith
 ·exact Eo λi=>by simp[cd];ring
 exact n.ne.m λi _=>by simp;grind
lemma SC.oU.wL(L:∀a>0,0<F a\/0<G a)(e:∀a>0,∃t,0<t/\t<=a/\G t<=F t):w.Wd C X F:=by
 have S (t)(T:0<t)(B:G t<=F t)(P:w.RA (w.px C t X) (jn Y (w.bD C t X Y))):False:=by grind[((h.ll.o0 h.rH.g1).s3 t T.le).lo.le (((h.l6 T.le B).o0 Y).uz P.To),(L t T).elim id (·.te B)]
 have o:=h.ll.bu.sub h.r.bu;have O:=h.ll.bv.sub h.r.bv;refine⟨h.ll,λa A u=>?_,λa A u=>?_⟩<;>let⟨t,T,H,B⟩:=e a A<;>refine S t T B ?_<;>have M:=(u.uz (Hf _ _ H)).o0 (jn Y (w.bD C t X Y))<;>have J:=(h.ll.pN.px t Y).S8 (w.bD C t X Y);·exact RA.p0 M (by simpa only[sA] using dA (rK (by rw[mC];exact rR w Y _) (rD M J.fst) iu O o) J.snd)
 exact RA.p0 (by simpa only[sA] using dA (rK (rR w Y _) (rD M J.snd) iv o O) J.fst) M
lemma SC.oU.S3(B:0<=b)(u:0<F b):w.Wd C X F\/w.Wd C Y G:=by
 have H:=iu.neg;have n:=iv.neg;rw[nG] at H n;have S (a)(A:0<a):0<F a\/0<G a:=by
  by_contra! e;let⟨m,D⟩:=pU (b/a) (y:=3/2) (by norm_num);have:∀m:N0,F ((3/2)^m*a)=0/\G ((3/2)^m*a)=0:=λm=>m.rec (by simp[la e.1 (h.ll.nn A.le),la e.2 (h.r.nn A.le)]) λm ih=>by rw[pS,ma];exact⟨h.gw iu iv (by positivity) ih.1 ih.2,h.sw.gw H n (by positivity) ih.2 ih.1⟩
  grind[h.ll.mo B ((dI A).1 D).le,(this m).1]
 refine(em _).imp (h.wL iu iv S) λe=>?_;push Not at e;let⟨a,A,D⟩:=e;exact h.sw.wL H n (λt T=>(S t T).symm) λr o=>⟨min r a,lI o A,mf _ _,(D _ (lI o A) (Mr _ _)).le⟩
end
section
variable(h:w.Ed C X Y F)
include h
lemma SC.Ed.Zo:w.oU C X Y F F:=⟨h.ll.toPp,h.r.toPp,h.f4⟩
abbrev SC.Ed.rH:=h.Zo.rH
lemma SC.Ed.sw:w.Ed C Y X F:=⟨h.r,h.ll,h.f4.sw⟩
abbrev SC.Ed.O7:=h.ll.o0 h.rH.g1
lemma SC.Ed.iu:w.I (cu C X-cu C Y) 0:=h.O7.SEP (h.ll.pN.du _)
lemma SC.Ed.iv:w.I (cv C X-cv C Y) 0:=h.O7.spv (h.ll.pN.dv _)
lemma SC.Ed.ou:w.O (cu C X-cu C Y) 0:=h.ll.bu.sub h.r.bu
lemma SC.Ed.ov:w.O (cv C X-cv C Y) 0:=h.ll.bv.sub h.r.bv
lemma SC.Ed.l0(e:v.L0 w p):v.Ed (C∘p) (X∘p) (Y∘p) F:=⟨h.ll.l0 e,h.r.l0 e,h.f4.l0 e⟩
end
structure SC.Th(w:SC ι)(C:ι->Pu)(X Y Z:ι->C0)(F:R0->R0):Prop where
 e3:w.Ed C X Y F
 E3:w.Wd C Z F
 jn:(w.o0 (Wv.jn X Y)).Lo Z 1 0
section
variable(h:w.Th C X Y Z F)
include h
lemma SC.Th.sw:w.Th C Y X Z F:=⟨h.e3.sw,h.E3,h.jn.C6 (jU.p0 jL)⟩
abbrev SC.Th.xL:=show w.Lo _ 3 0 by let T:=h.e3.f4.C2 h.jn;norm_num at T;exact T
lemma SC.Th.r4:w.Th C Y Z X F:=by let H:=h.e3.r.f4.C2 (h.jn.C6 jU);let g:=(h.xL.uz ((jU.p0 jL.fst).p0 jL.snd)).RZ (h.e3.r.hi.p0 h.E3.hi);norm_num at H g;exact⟨⟨h.e3.r,h.E3,H⟩,h.e3.ll,g⟩
abbrev SC.Th.L8:=h.e3.ll.o0 h.r4.jn
lemma SC.Th.AE:w.I ((cu C X-cu C Y)*(cv C Z-cv C Y)-(cv C X-cv C Y)*(cu C Z-cu C Y)) 0:=by let p:=h.e3.ll.pN;have g:=h.r4.e3.sw;exact h.L8.AE (oj▸(p.du _).o0 _) (oj▸(p.dv _).o0 _) (((p.du _).mj (oj▸va _ _)).op (oj▸(p.du _).o0 _) (·-·)) (((p.dv _).mj (oj▸va _ _)).op (oj▸(p.dv _).o0 _) (·-·)) g.iu g.iv g.ou g.ov
abbrev SC.Th.i3(a:R0):=show(w.o0 (Wv.jn Y Z)).RA (w.px C a X) _ by apply RA.To;let r:=Wv.jn (Wv.jn Y Z) (Wv.jn (w.bD C a X Y) (w.bD C a X Z));have E:=Sf w r;have H:=(h.e3.ll.pN.px a Y).t E.fst.fst;have o:=(h.e3.ll.pN.px a Z).t E.fst.snd;let b:=cu C X-cu C Y;let c:=cv C X-cv C Y;let d:=cu C Z-cu C Y;let e:=cv C Z-cv C Y;have j:=h.e3.ou;have l:=h.e3.ov;have g:=h.r4.e3.sw;have m:=g.ou;have p:=g.ov;have q:=rD o.fst H.fst;have t:=rD o.snd H.snd;have u:=RM q t m p;have O:w.RA (w.c0 a (b*e+c*d)) r:=rY (dA (rD E.snd.fst E.snd.snd) u) ((Oz w _).c1 (Eo λi=>by simp[b,c,d,e];ring));have F:=j.t3 p;have G:=l.t3 m;have A:=F.add G;have T:=RM E.snd.fst u (j.t3 l) (m.t3 p);have B:w.RA (w.c0 a (b*e)) r:=rY (RM ((DO w _ λ_=>rfl).kn _ _) (dA O ((qT h.AE a).t (rY (rD (RM O O A A) (dA (dA T T) (dA T T))) ((Oz w _).c1 (Eo λi=>by simp[b,c,d,e];ring))))) (Oc w (1/2)) (A.add (F.sub G))) ((Oz w _).c1 (Eo λi=>by simp[b,c,d,e];ring));have n:=(dA (rK B t g.iv j p) H.fst).p0 (dA (rK (by simpa using rD O B) q g.iu l m) H.snd);rwa[sA,sA] at n
end
section
variable(h:w.Ed C X Y F)
include h
lemma SC.Ed.T8:∃(κ:Type)(v:SC κ)(p q:κ->ι),v.pE w p q/\X∘p=X∘q/\v.Th (C∘p) (X∘p) (Y∘p) (Y∘q) F/\(v.o0 p).Lo (Y∘q) 1 0:=let⟨κ,v,p,q,g,H,L⟩:=dR h.rH.sw.g1;⟨κ,v,p,q,g,H,⟨h.l0 g.ll,h.r.pN.f2.eq g▸h.r.l0 g.r,L.lV g.ll (jn X Y)⟩,L⟩
lemma SC.Ed.os:w.O (sl C X Y) 0:=h.ou.qB h.iv
section
variable(A:0<=a)
include A
lemma SC.Ed.Ki:w.SZ (w.bD C a X Y) 0 (F a/2):=by refine⟨pV λt T=>?_,h.Zo.l6 A lR⟩;let⟨κ,v,p,q,g,o,n,_⟩:=h.T8;let P:=T.l0 g.ll;let H:=T.l0 g.r;rw[<-g.ll.bD] at P;rw[<-g.r.bD,<-h.ll.pN.f2.eq g,<-o] at H;let G:=P.p0 H;rw[za] at G;linarith[(n.L8.s3 a A).lo.le ((G.o0 _).uz (n.i3 a))]
lemma SC.Ed.atp:(w.o0 X).SZ (w.bD C a X Y) 0 (F a/2):=⟨by let g:=(h.rH.L5.hi.a4 (h.Ki A).lo (h.ll.pN.bD h.rH a)).C6 (rR w X _);rw[oj] at g;simpa using h.rH.radius.lo.yv g,(h.Ki A).hi.o0 X⟩
lemma SC.Ed.Ui:(w.o0 Y).SZ (w.bD C a X Y) 0 (F a/2):=by grind[h.sw.atp]
abbrev SC.Ed.bY:=show(w.o0 Y).RA _ _ by apply SC.RA.To;refine(h.Zo.b5 A).t ?_;exact jU.p0 ((h.ll.pN.px a Y).S8 _)
lemma SC.Ed.Kz(e:a<=b):(w.o0 (Wv.jn Y (w.px C a X))).SZ (w.bD C b X Y) 0 ((F b-F a)/2):=by refine⟨pV λt T=>?_,by rw[oj,sD];exact((h.Ui (A.t e)).hi.a4 (h.Ui A).lo ((Hf w _ e).o0 Y)).C6 (h.bY A)⟩;let⟨κ,v,p,q,g,D,u,_⟩:=h.T8;rw[oj] at T;have Q:=T.l0 ((g.ll.o0 Y).o0 _);have o:=T.l0 ((g.r.o0 Y).o0 _);rw[<-g.ll.bD,<-g.ll.px,<-oj] at Q;rw[<-g.r.bD,<-g.r.px,<-h.ll.pN.f2.eq g,<-D,<-oj] at o;let B:=v.px (C∘p) a (X∘p);have E:=Sf v (jn (jn (Y∘p) (Y∘q)) B);have U:=(Q.C6 (E.fst.fst.p0 E.snd)).p0 (o.C6 (E.fst.snd.p0 E.snd));rw[oj,za] at U;linarith only[(u.L8.gN A e).lo.le (U.uz ((u.i3 b).o0 B))]
abbrev SC.Ed.cT(e:a<=b):=show(w.o0 Y).SZ (jn (w.px C a X) _) 0 _ by let T:=h.Kz A e;rw[oj] at T;let H:(w.o0 Y).SZ _ _ _:=let c:=h.O7.s3 a A;⟨c.lo.C2 T.lo,c.hi.C2 T.hi⟩;rwa[za,show F a+(F b-F a)/2=(F a+F b)/2 by ring] at H
end
abbrev SC.Ed.l7(A:0<=a):=show(w.o0 X).Lo _ 0 (F a/2) by apply pV;intro t T;let H:=T.p0 (h.atp A).hi;rw[za] at H;linarith[(h.sw.O7.s3 a A).lo.le (H.uz (show(w.o0 X).RA (w.px C a Y) _ by apply RA.To;let z:=jn (w.RY C a X Y) (w.bD C a X Y);have o:=(h.ll.pN.px a X).S8 z;have t:=(rR w X z).fst;have n:=(qT h.iv a).t (rK (((Oz w _).c1 (h.iv.ne.m λi S=>by simp at S⊢;grind):w.O _ (-a)).f1.rk.t (rR w X z).snd) t (h.iu.qB h.ov h.iv) (h.ov.t3 h.ov) h.os);exact RA.p0 (rY (rD o.fst (RM t n h.os h.ov)) ((Oz w _).c1 (h.iv.ne.m λi e=>by simp at e⊢;grind))) (by simpa using rD o.snd n)))]
lemma SC.Ed.rys a:w.RA (w.RY C a X Y) (jn (w.px C a X) (w.px C a Y)):=let H:=LR w _ _;let n:=rR w _ _;Uv (rD H.fst n.fst) (rD H.snd n.snd) h.ou h.iv
abbrev SC.Ed.Lns a:=show w.RA (w.l1 C a X Y) _ from let H:=LR w _ _;(h.rys a).p0 (rD H.fst (RM (h.rys a) H.snd h.os h.ll.bv))
abbrev SC.Ed.lnk a:=show(w.o0 X).iK (w.l1 C a X Y) _ by let T:=h.ll.pN.px a X;let H:=rR w X (w.RY C a X Y);exact⟨(H.p0 (rD (T.fst.S8 _) (RM H (T.snd.S8 _) h.os h.ll.bv))).To,jL.o0 X⟩
abbrev SC.Ed.bound(B:0<b)(e:b<=a)(M:JR F a):=show(w.o0 X).Hi (w.RY C b X Y) 0 _ by
 have n:=h.rH.g1.HI (h.cT (B.le.t e) (show a<=a+b by linarith)).hi;rw[<-oj,sZ,zs] at n;let⟨t,v,p,q,gl,H,L⟩:=dR n;have E:Y∘p=Y∘q:=cA (Pf∘·) H;have J:w.px C a X∘p=w.px C a X∘q:=cA (Pf∘Ps∘·) H;have N:w.bD C (a+b) X Y∘p=w.bD C (a+b) X Y∘q:=cA (Ps∘Ps∘·) H;have Z:v.O ((cu C X∘p-cu C X∘q)+sl C X Y∘p*(cv C X∘p-cv C X∘q)) (-(a+b)):=by let⟨K,R⟩:=gl.p9 J;have s:=h.iv.l0 gl.ll;apply(((gl.eq N).add ((K.mul R).mo (by linarith))).qB s).c1;filter_upwards[s.ne,gl.f2 (h.ll.pN.du _) E,gl.f2 (h.ll.pN.dv _) E] with i P u V;clear K R H L n;simp_all;field_simp;ring
 have W:v.I (cv C X∘p-cv C X∘q) (-a):=by
  refine(bo v _ _).rl λ⟨c,t,S⟩=>?_;have T:=(Z.mo (lM _ c)).sub (((h.os.l0 gl.ll).bL S).mo (lr ..));rw[aS] at T;let d:=min (a+b) (-c);have D:a<d:=lI (by linarith) (by linarith);have H:=(T.mo (show _<=-d by grind)).f1.rk;have n:=(S.mo (show c<=-d by grind)).f1.rk;rw[gl.ll.c0,gl.r.c0] at H n;have T:=(h.ll.hi.o0 Y).a4 (h.cT (by linarith) (mf _ _)).lo (((h.ll.pN.px d X).o0 Y).p0 ((h.bY (by linarith)).t ((h.ll.pN.px (a+b) X).o0 Y)));rw[<-oj,zs] at T;have n:v.RA (jn (Y∘q) (jn (w.px C d X∘q) (w.bD C (a+b) X Y∘q))) p:=by rw[<-E,<-N];exact(gl.s8 _).p0 (((H.t (gl.s8 _)).p0 (n.t (gl.s8 _))).p0 (gl.s8 _))
  linarith only[L.le ((T.l0 (gl.r.o0 _)).C6 n),M _ D]
 let T:=(h.ll.hi.a4 (h.ll.s3 a (B.le.t e)).lo (h.ll.pN.px a X)).l0 (gl.r.o0 _);rw[<-J,zs] at T;let S:=T.C6 ((h.ll.pN.px a X).l0 gl.ll);let s:=L.lV gl.ll (jn X (w.RY C b X Y));change(v.o0 (jn (X∘p) (w.RY C b X Y∘p))).Lo _ _ _ at s;rw[oj] at s;let H:=S.Hd s (by
  let f:=cu C X∘p-cu C X∘q;let g:=cv C X∘p-cv C X∘q;have H:v.O (sl C X Y∘p-(-f/g)) (-b):=by have S:=Z.div W;rw[show-(a+b)- -a=-b by ring] at S;apply S.c1;filter_upwards[W.ne] with i J;simp[f,g,Fa,Pi.div_apply,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.neg_apply] at J⊢;field_simp;ring
  let u:=v.o0 (jn (X∘p) (X∘q));have K:u.Dy (X∘p):=(va _ _).map Pf;have D:u.Dy (X∘q):=(va _ _).map Ps;have k(f:ι->C0)(H:(w.o0 X).Dy f):u.Dy (f∘p-f∘q):=((H.l0 (gl.ll.o0 X)).mj K).op ((H.l0 (gl.r.o0 X)).mj D) (·-·);have A:u.Dy (-f/g):=(k _ (h.ll.pN.du X)).op (k _ (h.ll.pN.dv X)) (λi j=>-i/j);rw[<-gl.ll.RY];exact(H.rk.t (A.c0 b).rk).To);rw[sS,show-F a- -((F a+F (a+b))/2)=(F (a+b)-F a)/2 by ring] at H;exact H.d6 (gl.ll.o0 X)
lemma SC.Ed.r5(B:0<b)(e:b<=a)(g:JR F a):F a+F b<=F (a+b):=by grind[(h.l7 B.le).le (h.bound B e g)]
lemma SC.Ed.YM(H:0<=a):JR F a:=λt T=>by
 obtain rfl|e:=H.eq_or_lt;·exact h.ll.zero.s▸h.ll.pos _ T
 let b:=min (t-a) (F a/8);have P:=h.ll.pos _ e;have B:0<b:=(by apply lI<;>linarith);have n:b<=F a/8:=Mr _ _;set c:=F a-F b/2 with g;have E:F b<=c:=by linarith[h.ll.top B.le]
 let S:={t|b<=t/\F t<=c};have L:S.Nonempty:=⟨b,lR,E⟩;have K:∀t∈S,t<=a:=λt T=>ln λe=>by grind[h.ll.mo H e.le,T.2,h.ll.pos _ B]
 let u:=sSup S;have D:=Lc ⟨a,K⟩ ⟨lR,E⟩;have k:F u<=c:=ln λe=>let⟨r,D,J⟩:=eo L (show u-(F u-c)/4<u by linarith);by linarith[h.ll.wk (B.le.t D.1) (Lc ⟨a,K⟩ D),J,D.2]
 have m (r)(e:u<r):c<F r:=lN λz=>e.ng (Lc ⟨a,K⟩ ⟨D.t e.le,z⟩);have l:c<=F u:=ln λe=>have j:u<u+(c-F u)/4:=(by linarith);by linarith only[m _ j,h.ll.wk (B.le.t D) j.le]
 linarith[h.r5 B D (λr e=>k.tl (m r e)),h.ll.mo (an (B.le.t D) B.le) (by have:=csSup_le L K;grind:u+b<=t),h.ll.pos _ B]
lemma SC.Ed.ZD(e:b<=a):w.RA (w.l1 C b X Y) (jn Y (w.px C a X)):=(h.Lns b).t (((pQ _ _ _ e).C8 Y).p0 ((h.ll.pN.px b Y).S8 _))
end
section
variable{L:κ->β}{A:κ->γ}{H K t₀:R0}
lemma SC.O.d2(n:w.O (f-g) a)(o:w.O (l-k) a):w.O ((f-l)-(g-k)) a:=sub_sub_sub_comm f g l k▸n.sub o
structure SC.ro(v:SC κ)(w:SC ι)(p q:κ->ι)(C:ι->Pu)(X Y:ι->C0)(F:R0->R0)(a:R0):Prop extends v.pE w p q where
 e4:w.Ed C X Y F
 f0:w.px C a X∘p=w.px C a X∘q
 L8:w.px C a Y∘p=w.px C a Y∘q
 vM:∀ᶠ i in v.F,Lb.a1 (YP C (p i)) (GD (X∘p) (Y∘p) (X∘q) (Y∘q) i)
 f4:v.Lo (GD (X∘p) (Y∘p) (X∘q) (Y∘q)) 3 (-(3*F a/2))
section
variable(h:v.ro w p q C X Y F a)
include h
lemma SC.ro.L5:gD X Y∘p=ᶠ[v.F] gD X Y∘q:=h.vM.m λ_ e=>e.2.2.2
lemma SC.ro.RY:v.O (sl C X Y∘p-sl C X Y∘q) (-a):=by let I:=h.e4.iv.l0 h.ll;let J:=h.e4.iv.l0 h.r;let⟨A,B⟩:=h.topE.p9 h.f0;let⟨E,G⟩:=h.topE.p9 h.L8;apply O.c9 _ I;apply((A.d2 E).sub (((h.e4.ou.l0 h.r).qB J).bL (B.d2 G))).c1;filter_upwards[I.ne,J.ne] with i hi J;simp at hi J⊢;grind
abbrev SC.ro.change(e:b<=a):=show v.RA (_∘q) (w.l1 C b X Y∘p) by let⟨S,s⟩:=h.topE.p9 h.f0;let T:=aZ (_:R0)▸h.RY.Xj s (h.e4.os.l0 h.r) (h.e4.ll.bv.l0 h.ll);rw[<-h.ll.p0 b _ (IP C X Y),<-h.r.p0 b (sl C X Y) (IP C X Y)];exact((h.RY.mo (gL e)).f1.rk.S8 _).p0 (((S.d2 T).mo (gL e)).f1.rk.C8 _)
end
structure SC.SY(w:SC ι) C X Y F a b (z:ι->β)(x:ι->α):Prop where
 rk:w.RA x (jn (w.l1 C b X Y) X)
 l4:∀{κ}{v:SC κ}{p q},v.ro w p q C X Y F a->z∘p=z∘q->∃γ,∃(A:κ->γ),∃K,v.Hi A 0 K/\v.RA (x∘q) (jn (jn (w.l1 C b X Y∘p) A) (X∘p))/\v.RA A (jn (w.l1 C b X Y∘p) (jn (X∘p) (X∘q)))/\v.RA A (jn (w.l1 C b X Y∘p) (jn (Y∘p) (Y∘q)))
lemma SC.SY.cT(g:w.SY C X Y F a b z x)(h:w.Ed C X Y F)(B:0<b)(e:b<=a)(f:b<=t₀)(hz:w.RA z (jn (w.px C a X) (w.px C a Y))):(w.o0 (jn Y (w.px C a X))).Hi x 0 ((F (t₀+b)-F t₀)/2):=by
 have u:=B.le.t e;have T:=((h.ll.s3 b B.le).hi.p0 (h.r.s3 b B.le).hi).uz (h.Lns b);rw[za] at T;let⟨c,P⟩:=T.s3;let⟨d,O⟩:=(T.o0 X).s3;let⟨l,T⟩:=(T.o0 Y).s3;have D:d+l<=c:=by
  by_contra! G;have B:0<(d+l-c)/4:=by linarith
  have u:=((h.r.f4.C2 T.lo).sw.RZ P.hi).HI ((Db h.r.bv B.le).o0 _);rw[aZ,za,sZ,<-oj,sZ] at u;let⟨κ,v,p,q,j,o,D⟩:=dR u;have U:=h.l0 j.ll;have V:=h.l0 j.r;have K:v.I (cv C X∘p-cv C Y∘p) 0:=U.iv;have n:v.I (cv C X∘p-cv C Y∘q) 0:=K.a7 (by rw[sB];exact(j.eq (cA (Ps∘·) o)).f1) (lZ.2 B);let⟨L,K⟩:=j.p9 (cA (Pf∘·) o);have k:=U.ll.pN.px b (X∘p);have r:=V.ll.pN.px b (Y∘q);have H:=((U.ll.hi.p0 V.r.hi).a6 (((h.lnk b).1.ofv.l0 j.ll).t (jL.p0 (show v.RA (w.RY C b X Y∘p) _ by rw[<-j.ll.RY];refine rY (Uv (rD (k.fst.S8 _) (r.fst.C8 _)) (rD (k.snd.S8 _) (r.snd.C8 _)) (U.ll.bu.sub V.r.bu) n) (((K.add (L.t3 V.r.bv)).qB n).c1 ?_);filter_upwards[n.ne,V.iv.ne] with i P Q;simp at P Q⊢;grind)))).uz ((jL.fst.p0 jU).p0 jL.snd);have n:=((h.ll.f4.C2 O.lo).l0 j.ll).C2 (D.lV j.ll _);simp[za,aZ] at n H;linarith only[n.le H,G]
 have K:=h.rH.Kw (h.ll.s3 a u).hi (h.r.s3 a u).hi (h.Ki u).lo (h.ll.pN.bD h.rH a) (h.Zo.b5 u);rw[show F a+F a-F a/2=3*F a/2 by ring] at K;let⟨κ,v,p,q,I,m,hf,W⟩:=h.rH.g5 ((K.a6 (hz.S8 (gD X Y))).uz ((jL.fst.p0 jU).p0 jL.snd));have gl:=ro.mk I h (cA (Pf∘Pf∘·) m) (cA (Ps∘Pf∘·) m) hf W;let⟨γ,A,K,S,Q,n,o⟩:=g.l4 gl (cA (Ps∘·) m);have y:=h.YM (B.le.t f);have Z:w.iK (w.l1 C b X Y) (w.l1 C b Y X):=(by have H:w.O (IP C X Y-IP C Y X) (-b):=(Oz w _).c1 (h.iv.ne.m λi p=>by simp at p⊢;grind);unfold SC.l1;rw[show sl C Y X=sl C X Y by unfold sl;rw[<-neg_div_neg_eq,nG,nG]];exact⟨jL.p0 (H.rk.C8 _),jL.p0 (H.f1.rk.C8 _)⟩);refine pH λH R=>lT ?_ (mX (O.lo.le ((h.bound B f y).uz (h.lnk b).1)) (T.lo.le (((h.sw.bound B f y).uz (h.sw.lnk b).1).uz (Z.1.o0 _))));let L:=w.l1 C b X Y∘p;have P:=P.l0 gl.ll;have k{X Y d}(W:w.Wd C X F)(f:w.px C a X∘p=w.px C a X∘q)(B:v.RA L (w.l1 C b X Y∘p))(D:(w.o0 X).Hi (w.l1 C b X Y) 0 d):(v.o0 L).Hi (jn (X∘p) (X∘q)) 2 (d-c-F a):=(by have U:=oj▸(f▸(W.hi.a4 (W.s3 a u).lo (W.pN.px a X)).l0 (I.r.o0 _)).C6 (((W.pN.px a X).l0 I.ll).C8 L);convert((((W.hi.C2 D).sw.l0 I.ll).uz ((B.S8 _).p0 jU)).RZ P.lo).C2 U using 1<;>first|rfl|ring);let⟨j,J⟩:=(S.o0 L).s3;have t:=(k h.ll gl.f0 jF O.hi).a4 J.lo n.To;have s:=(k h.r gl.L8 (Z.1.l0 gl.ll) (T.hi.uz (Z.2.o0 _))).a4 J.lo o.To;rw[<-oj,<-gn (_-c-F a-j)] at t s;have V:(v.o0 (jn L A)).Hi (jn (X∘p) (X∘q)) 2 (- -(d-c-F a-H)):=by have t:=(((h.ll.hi.a4 (h.ll.s3 a u).lo (h.ll.pN.px a X)).C6 (rR w (w.l1 C b X Y) _)).a4 (R.C6 ((h.ZD e).p0 jU)) (g.rk.t (jL.fst.p0 jU)).To).l0 ((gl.r.o0 _).o0 _);rw[<-oj] at t;have E:=t.C6 ((((gl.change e).t jL.fst).p0 ((gl.f0▸(h.ll.pN.px a X).l0 gl.ll).C8 (jn L A))).p0 Q);rw[oj] at E;convert(((((h.ll.hi.C2 O.hi).sw.l0 gl.ll).RZ P.lo).C6 (LR v L A)).C2 E) using 1<;>first|rfl|ring
 have N:=(h.ll.pN.MK.l0 gl.ll).o0 (jn L A);have E:=gl.f4.HI (P.hi.C2 J.hi);rw[za,sZ] at E;have:=E.le (N.LST V s gl.vM);have:=E.le (N.LST t s gl.vM);grind
lemma SC.SY.p0(s:w.SY C X Y F a b z x)(t:w.SY C X Y F a b z y):w.SY C X Y F a b z (jn x y):=⟨s.rk.p0 t.rk,λg I=>let⟨_,A,J,P,Q,u,M⟩:=s.l4 g I;let⟨_,B,K,x,R,S,T⟩:=t.l4 g I;⟨_,jn A B,_,by simpa using P.p0 x,(Q.t ((jL.fst.p0 jL.snd.fst).p0 jU)).p0 (R.t ((jL.fst.p0 jL.snd.snd).p0 jU)),u.p0 S,M.p0 T⟩⟩
abbrev mY(p q:κ->ι)(f:ι->C0):=f∘q-f∘p
lemma Jv{B:ι->β}(e:v.pE w p q)(D:v.RA (B∘q) (B∘p))(F:w.RA (w.c0 r f) (jn B x)):v.RA (v.c0 r (mY p q f)) (jn (B∘p) (jn (x∘p) (x∘q))):=have u:=Sf v (jn (B∘p) (jn (x∘p) (x∘q)));rD ((e.r.c0 r f▸F.l0 e.r).t ((D.t u.fst).p0 u.snd.snd)) ((e.ll.c0 r f▸F.l0 e.ll).t (u.fst.p0 u.snd.fst))
lemma Shr(e:b<=a)(h:w.RA (w.c0 r f) (jn (w.l1 C b X Y) X))(H:w.RA (w.c0 r g) (jn (w.l1 C b X Y) Y))(U:w.O f d)(D:0<=d+r)(T:∀{κ}{v:SC κ}{p q},v.ro w p q C X Y F a->z∘p=z∘q->v.O (mY p q f-mY p q g) (-r)):w.SY C X Y F a b z (w.c0 r f):=by refine⟨h,λ{κ v p q}G I=>have u:=G.change e;⟨_,_,_,Ks ((U.l0 G.r).sub (U.l0 G.ll)) D,?_,Jv G.topE u h,(T G I).rk.t (Jv G.topE u H)⟩⟩;have o:=LR v (jn (w.l1 C b X Y∘p) (v.c0 r (f∘q-f∘p))) (X∘p);have n:=dA o.snd ((G.ll.c0 r f▸h.l0 G.ll).t (o.fst.p0 jU));rwa[sA,G.r.c0] at n
structure SC.O1(w:SC ι)(x:ι->α)(a:R0)(f g:ι->C0):Prop where
 f2:(w.o0 x).Dy (f-g)
 rt:w.O g (-a)
lemma SC.O1.kn(h:w.O1 x a f g)(d:(w.o0 y).Dy f)(e:(w.o0 y).Dy x):(w.o0 y).Dy g:=sC f g▸d.op (h.f2.mj e) (·-·)
structure SC.V5(w:SC ι) c f g f' g':Prop where
 u:w.O1 (w.p0 c f g) c f f'
 v':w.O1 (w.p0 c f g) c g g'
lemma yQ(w:SC ι) c f g:∃F G,w.V5 c f g F G:=let⟨F,A,h⟩:=r7 w c f;let⟨G,B,H⟩:=r7 w c g;⟨f-F,g-G,⟨(sC f F).s▸A.mj ((va ..).map Pf),h⟩,(sC g G).s▸B.mj ((va ..).map Ps),H⟩
lemma SC.PH.c6(h:w.PH C) a X:(w.o0 X).Dy (w.px C a X):=((h.du X).c0 a).p0 ((h.dv X).c0 a)
lemma SC.V5.l8(h:w.V5 a l k f g)(D:(w.o0 X).Dy l)(E:(w.o0 X).Dy k)(e:w.Ed C Y Z F)(b:R0):w.RA (w.c0 (a+b) (f+sl C Y Z*g)) (jn (w.l1 C b Y Z) X):=have n:=(D.c0 a).p0 (E.c0 a);dA (((h.u.kn D n).c0 _).rk.t jU) (rU (Yo jL.fst (by linarith)) (((h.v'.kn E n).c0 _).rk.t jU) e.os h.v'.rt)
lemma SC.V5.sha(h:w.V5 a (cu C X) (cv C X) f g)(M:w.Ed C X Y F)(B:0<b)(e:b<=a):w.SY C X Y F a b z (w.c0 (a+b) (f+sl C X Y*g))/\(w.o0 (jn Y (w.px C a X))).Lo (w.c0 (a+b) (f+sl C X Y*g)) 0 ((F (a+b)-F a)/2):=by
 have N:=M.ll.pN;refine⟨?_,(M.Kz (B.le.t e) (La B.le)).lo.uz ?_⟩
 ·let⟨l,k,J⟩:=yQ w a (cu C Y) (cv C Y);refine Shr e (h.l8 (N.du _) (N.dv _) M _) (J.l8 (N.du _) (N.dv _) M _) (h.u.rt.add (M.os.bL h.v'.rt)) (by linarith) λm _=>?_;let⟨U,V⟩:=m.topE.p9 m.f0;let⟨u,o⟩:=m.topE.p9 m.L8;apply(((((U.d2 u).mul (V.d2 o)).neg.qB (M.iv.l0 m.ll)).add (m.RY.f1.mul ((h.v'.rt.sub J.v'.rt).l0 m.r))).mo (by linarith)).c1;have P:=N.g0.and (M.rH.fst.and M.rH.snd);filter_upwards[m.ll.l5.e P,m.r.l5.e P,m.L5,(M.iv.l0 m.ll).ne,m.f2 h.u.f2 m.f0,m.f2 h.v'.f2 m.f0,m.f2 J.u.f2 m.L8,m.f2 J.v'.f2 m.L8] with i H J T K n o B D;have:=(H.1 _ H.2.1 _ H.2.2).t ((cG _ (N.f2 (m.a2 i)) T).t (J.1 _ J.2.1 _ J.2.2).s);simp[mY,sl] at this K n o B D⊢;grind
 let u:=w.o0 (jn Y (w.px C a X));have T:u.Dy Y:=(va _ _).map Pf;have p:u.Dy (w.px C a X):=(va _ _).map Ps;have B:u.Dy ((cv C X-g)-cv C Y):=(h.v'.f2.mj p).op ((N.dv _).mj T) (·-·);have D:-a<=0:=by linarith
 apply rY (dA (((h.u.f2.mj p).op ((N.du _).mj T) (·-·)|>.op B (·*·)).kn (a+b) (u.c0 (a+b) (f+sl C X Y*g))) (RM (B.kn _ _) (Sf u _) ((M.ll.bv.sub (h.v'.rt.mo D)).sub M.r.bv) ((h.u.rt.add (M.os.bL h.v'.rt)).mo D)));apply((M.os.bL (h.v'.rt.mul h.v'.rt)).neg.mo (show-a+-a<=-(a+b) by linarith)).c1;filter_upwards[M.iv.ne] with i H;simp at H⊢;field_simp;ring
section
variable(h:w.Ed C X Y F)
include h
lemma SC.Ed.I1(B:0<b)(e:b<=a)(E:b<=c):F (a+b)-F a<=F (c+b)-F c:=by let⟨f,g,u⟩:=yQ w a (cu C X) (cv C X);grind[(u.sha (z:=X) h B e).2.le ((u.sha h B e).1.cT h B e E jL)]
abbrev SC.Ed.aZa(B:0<b)(e:b<=a):=by refine la ?_ (h.r5 B e (h.YM (B.le.t e)));by_contra! S;let d:=F (a+b)-(F a+F b);have M:0<d:=Sp.2 S;let⟨n,D⟩:=eG (4*b/d);have o:=Ln (by bound) D;let t:=b/n;have T:0<t:=Dp B o;have O:t<=b:=DL B.le (Nat.one_le_cast.2 (tP.1 o));have J:t<d/4:=(Dl o four_pos).2 (by linarith[(dI M).1 D]);have s:=(show(n:R0)*t=b from mD _ o.ne')▸(show∀n:N0,F (a+n*t)-F a=F (t+n*t)-F t from λn=>n.rec (by simp) λn ih=>by rw[NU,aM,oM,<-aa,<-aa];have u:t<=a+n*t:=(O.t e).t (La (by bound));have v:t<=t+n*t:=La (by bound);linarith[h.I1 T u v,h.I1 T v u]) n;linarith[J,s,h.ll.nn T.le,h.ll.wk B.le (lA T.le)]
lemma SC.Ed.add(o:0<=a)(B:0<=b):F (a+b)=F a+F b:=by
 obtain rfl|e:=o.eq_or_lt;·simp[h.ll.zero]
 obtain rfl|E:=B.eq_or_lt;·simp[h.ll.zero]
 rcases Lt b a with n|n;·exact h.aZa E n
 grind[h.aZa e n]
lemma SC.Ed.N5(o:0<=a)(n:N0):F (n*a)=n*F a:=n.rec (by simp[h.ll.zero]) λn ih=>by rw[NU,aM,aM,oM,oM,h.add (by bound) o,ih]
end
end
end
variable{f g h k l m:ι->C0}{F G:R0->R0}{C:ι->Pu}
section
variable{L:κ->β}{H K:R0}
lemma SC.Ed.l8(h:w.Ed C X Y F)(o:0<=a):F a=F 1*a:=by by_contra e;let⟨n,u⟩:=eG (F 1/|F a-F 1*a|);linarith[(show|F a-F 1*a| *(n:R0)<=F 1 by
 let k:=⌊(n:R0)*a⌋₊;let B:(k:R0)<=n*a:=tR (by positivity);let D:(n:R0)*a<=k+1:=(lF _).le;let P:=h.ll.mo (by positivity) B;let u:=h.ll.mo (by positivity) D;rw[h.N5 o] at P u;let J:F k=k*F 1:=by simpa using h.N5 zl k
 rw[h.add (by positivity) zl,J] at u;rw[J] at P;rw[<-ao (Nn n:(0:R0)<=n),<-ab,aL];let T:=h.ll.nn zl;constructor<;>linarith[mm B T,mm D T]),(dI (abs_pos.2 (sn.2 e))).1 u]
abbrev SC.Wd.l8(h:w.Wd C X F)(n:0<=a):=let⟨_,_,_,_,_,e,_⟩:=h.Zo;e.l8 n
structure SC.V1(w:SC ι)(X f g:ι->C0):Prop where
 df:(w.o0 X).Dy f
 dg:(w.o0 X).Dy g
 O5:w.O f 0
 og:w.O g 0
def vK(C:ι->Pu) X Y f g h k:=(f-h)*(cv C X-cv C Y)+(g-k)*(cu C X-cu C Y)
def SC.Vrs(w:SC ι) C X Y f g h k:=∃D:ι->C0,(w.o0 (gD X Y)).Dy D/\w.O (vK C X Y f g h k-D) (-1)
structure SC.Zh(w:SC ι)(C:ι->Pu)(X Y:ι->C0)(F:R0->R0)(f g h k:ι->C0):Prop where
 ed:w.Ed C X Y F
 ll:w.V1 X f g
 right:w.V1 Y h k
 d2:w.Vrs C X Y f g h k
alias SC.Zh.r:=SC.Zh.right
lemma SC.Zh.sw(u:w.Zh C X Y F f g h k):w.Zh C Y X F h k f g:=let⟨D,n,o⟩:=u.d2;⟨u.ed.sw,u.r,u.ll,D,GW X Y▸n,by grind[vK]⟩
abbrev SC.Th.Ao(u:w.Th C X Y Z F):=u.sw.r4.e3
lemma SC.Th.Tr(u:w.Th C X Y Z F):w.I (sl C X Y-sl C X Z) 0:=by apply(u.AE.neg.qB (u.e3.ov.t3 u.Ao.ov) (za (0:R0)▸u.e3.iv.mul u.Ao.iv)).c1;filter_upwards[u.e3.iv.ne,u.Ao.iv.ne] with i h J;simp at h J⊢;grind
lemma Jn(n:w.RA (w.c0 a (f+l*g)) x)(o:w.RA (w.c0 a (f+k*g)) x)(B:w.RA (w.c0 a l) x)(J:w.RA (w.c0 a k) x)(h:w.O l 0)(p:w.O k 0)(H:w.O g 0)(i:w.I (l-k) 0):w.RA (w.p0 a f g) x:=have D:=rK ((show f+l*g-(f+k*g)=g*(l-k) by ring)▸rD n o) (rD B J) i H (h.sub p);(aS f (l*g)▸rD n (RM B D h H)).p0 D
lemma SC.RA.Qv(h:w.RA (w.c0 a f) (jn Y (w.px C b X)))(g:v.L0 w p):v.RA (v.c0 a (f∘p)) (jn (Y∘p) (v.px (C∘p) b (X∘p))):=g.c0 a f▸g.px C b X▸h.l0 g
lemma SC.Zh.U2(u:w.Zh C X Y F f g h k)(M:0<b)(E:0<=c)(D:c+b<=1)(V:w.RA (w.p0 c f g) (w.px C (c+b) X))(P:w.RA (w.p0 c h k) (w.px C (c+b) Y)):w.RA (w.p0 (c+b) f g) (w.px C (c+b+b) X):=by
 let⟨K,x,y,j⟩:=u;have J:c+b<=c+b+b:=La M.le;have s:w.RA (w.c0 (c+b) (f+sl C X Y*g)) (jn Y (w.px C (c+b+b) X)):=by let⟨_,_,m⟩:=yQ w c f g;let⟨_,_,n⟩:=yQ w c h k;let⟨G,H,L⟩:=yQ w (c+b) (cu C X) (cv C X);have e:b<=c+b:=lA E;have S:=((((L.sha K M e).1.p0 (Shr e (m.l8 x.df x.dg K _) (n.l8 y.df y.dg K _) (m.u.rt.add (K.os.bL m.v'.rt)) (by linarith) λgl T=>by have S:=cA (Pf∘·) T;have o:=cA (Ps∘·) T;let⟨d,E⟩:=gl.topE.p9 gl.f0;let⟨B,M⟩:=gl.topE.p9 gl.L8;let⟨Z,⟨s,R,g⟩,N⟩:=j;apply(((((((N.l0 gl.r).sub (N.l0 gl.ll)).mo (gL D)).add (((E.d2 M).t3 ((x.O5.sub y.O5).l0 gl.r)).add ((d.d2 B).t3 ((x.og.sub y.og).l0 gl.r)))).qB (K.iv.l0 gl.ll))).add ((gl.RY.f1.mul ((m.v'.rt.sub n.v'.rt).l0 gl.r)).mo (by linarith))).c1;filter_upwards[(K.iv.l0 gl.ll).ne,gl.f2 m.u.f2 S,gl.f2 m.v'.f2 S,gl.f2 n.u.f2 o,gl.f2 n.v'.f2 o,gl.ll.l5.e R,gl.r.l5.e R,gl.L5] with i G B D J M t U V;have:=g _ t _ U (Oe.2 ⟨gl.a2 i,V⟩);simp[vK] at this G B D J M⊢;field_simp;grind)).cT K M e lR ((V.S8 _).p0 (P.C8 _))).RZ (L.sha (z:=X) K M e).2).mo (b:=0) (by linarith[K.I1 M lR e]);rw[sS,<-oj] at S;have Q:=Sf w (jn Y (w.px C (c+b+b) X));have Z:=pQ w (cu C X) (cv C X) J;have U:=Z.t Q.snd;have I:=(V.t Z).C8 Y;have O:=dA (S.C6 ((Q.fst.p0 U).p0 (dA (sC (cu C X) G▸rD Q.snd.fst ((L.u.f2.c0 (c+b+b)).rk.t U)) (rU (Yo ((K.ZD e).t (Q.fst.p0 U)).fst (by linarith)) (by rw[aZ];exact sC (cv C X) H▸rD Q.snd.snd ((L.v'.f2.c0 _).rk.t U)) K.os L.v'.rt)))) (dA ((m.u.f2.c0 (c+b)).rk.t I) (RM ((K.rys (c+b)).t ((Z.C8 Y).p0 ((K.ll.pN.px (c+b) Y).S8 _))) ((m.v'.f2.c0 (c+b)).rk.t I) K.os (x.og.sub (m.v'.rt.mo (by linarith)))));convert O using 2;ring
 let⟨κ,v,p,q,gl,G,e,_⟩:=K.T8;have l:=gl.ll;have Q:=Sf v (jn (jn (Y∘p) (Y∘q)) (v.px (C∘p) (c+b+b) (X∘p)));have W:=Q.fst.fst.p0 Q.snd;have S:=Q.fst.snd.p0 Q.snd;let⟨r,B⟩:=(e.e3.ll.s3 (c+b+b) (by linarith)).hi.s3;have T:v.Hi (jn (v.px (C∘p) (c+b+b) (X∘p)) (v.p0 (c+b) (f∘p) (g∘p))) 0 r:=pH λt D=>(e.r4.jn.ZW e.e3.ll.hi ((e.e3.ll.pN.px _ (X∘p)).p0 (((x.df.l0 (l.o0 X)).c0 (c+b)).rk.p0 ((x.dg.l0 (l.o0 X)).c0 (c+b)).rk)) D).le ((B.hi.o0 (jn (Y∘p) (Y∘q))).a6 (Jn ((s.Qv l).t W) (RA.t (by rw[G,K.ll.pN.f2.eq gl];refine RA.t (O.rk ?_) (s.Qv gl.r);apply(Oz v _).c1;filter_upwards[gl.f2 x.df G,gl.f2 x.dg G] with i L J;simp at L J;simp[L,J,cu,cv]) S) ((e.e3.ZD J).t W).fst ((e.Ao.ZD J).t S).fst e.e3.os e.Ao.os (x.og.l0 l) e.Tr).To);have T:=T.RZ B.lo;rw[l.p0,l.px,sS,sS] at T;exact T.d6 (l.o0 _)
lemma SC.Zh.smt(u:w.Zh C X Y F f g h k)(S:0<=a)(E:a<=1):w.RA (w.p0 a f g) (w.px C a X):=by
 obtain rfl|D:=S.eq_or_lt;·exact((oZ u.ll.O5).zb (oZ u.ll.og)).o0 _
 refine pH λt s=>?_;by_contra! B;let⟨n,M⟩:=eG (4*a/t);have o:=Ln (by bound) M;let b:=a/n;have T:=Dp D o;have V:b<t/4:=(Dl o four_pos).2 (by linarith only[(dI B).1 M]);have O:(n:R0)*b=a:=mD _ o.ne';have I:∀m:N0,m*b<=1->w.RA (w.p0 (m*b) f g) (w.px C (m*b+b) X)/\w.RA (w.p0 (m*b) h k) (w.px C (m*b+b) Y):=by intro m o;induction m with
  |zero=>simp;exact⟨((oZ u.ll.O5).zb (oZ u.ll.og)).o0 _,((oZ u.r.O5).zb (oZ u.r.og)).o0 _⟩
  |succ n ih=>rw[NU,aM,oM] at o⊢;let⟨D,J⟩:=ih (by linarith);exact⟨u.U2 T (by bound) o D J,u.sw.U2 T (by bound) o J D⟩
 have J:=O▸(I n (O.le.t E)).1;exact(show 4*(a+b-a)<t by linarith).ng (s.le ((UX w (cu C X) (cv C X) (La T.le)).uz (J.o0 _)))
abbrev SC.V8(w:SC ι) C a X Y f g h k:=w.p0 a (cd C X Y) (vK C X Y f g h k)
lemma SC.Zh.V7(u:w.Zh C X Y F f g h k)(n:0<=a)(o:a<=1):w.SZ (w.V8 C a X Y f g h k) 0 (F a/2):=let E:=u.ed;⟨(E.Ki n).lo.uz jL,let T:=E.ll.pN;E.rH.vO (T.px a X) (T.px a Y) (E.ll.s3 a n).hi (E.r.s3 a n).hi ((T.bD E.rH a).p0 (let⟨D,n,B⟩:=u.d2;(B.mo (gL o)).rk.t (n.c0 _).rk)) (have S:=Sf w (jn (w.px C a X) (w.px C a Y));have T:=(u.smt n o).t S.fst;have J:=(u.sw.smt n o).t S.snd;(E.Zo.b5 n).p0 (dA (RM (rD T.fst J.fst) (rD S.fst.snd S.snd.snd) (u.ll.O5.sub u.r.O5) E.ov) (RM (rD T.snd J.snd) (rD S.fst.fst S.snd.fst) (u.ll.og.sub u.r.og) E.ou)))⟩
end
end
section
open TrivSqZeroExt
variable{p q:κ->ι}{f g h k l m u:ι->Jt}{H:R0}
structure SC.PL(w:SC ι)(a H:R0)(f g:ι->Jt):Prop where
 x:w.Hi (w.ob a f) 0 H
 y:w.Hi (w.ob a g) 0 H
 f4:w.Lo (jn (w.ob a f) (w.ob a g)) 0 (H+H)
 sum:w.Hi (w.ob a (f+g)) 0 H
def SC.Gd(w:SC ι) a H f g k:=w.Hi (w.ob a (f+k*g)) 0 H
lemma SC.Gd.right(e:w.Gd a H f g k)(c:v.pE w p q)(C:w.CV k)(E:w.ob a g∘p=w.ob a g∘q):v.Gd a H (f∘q) (g∘p) (k∘p):=(Hi.ob e c.r).uz (O.ob (((C.rt.l0 c.ll).bL (c.ob E)).c1 (by filter_upwards[c.sJ C.f2] with i h;simp at h⊢;rw[h];ring)))
lemma SC.PL.f6(G:w.PL a H f g)(K:w.CV k)(M:w.CV m)(C:w.CV u)(im:w.I (bC m) 0)(eJ:w.Gd a H f g (k*m))(eK:w.Gd a H f g m)(e₃:w.Gd a H f g u):w.Gd a H f g (k*u):=by obtain⟨κ,v,p,q,gl,J,L⟩:=dR (by simpa only[sZ,aS] using G.f4.sw.RZ G.y);have l:=gl.ll;have n:(v.o0 (jn (w.ob a f∘p) (w.ob a g∘p))).Lo (w.ob a f∘q) 0 H:=L.lV l (jn (w.ob a f) (w.ob a g));have B:=(let b:=w.ob a f∘p;let c:=w.ob a g∘p;let d:=w.ob a f∘q;show(v.o0 (jn b d)).Lo c 0 H by simpa only[aZ,sZ,As] using(((G.f4.l0 l).C2 n).uz (((LR v b d).S8 c|>.p0 jU).p0 ((rR v b d).S8 c))).RZ ((G.x.l0 l).p0 (G.x.l0 gl.r)));rw[<-l.ob,<-gl.r.ob,<-l.ob] at B n;exact Hi.d6 (l.ob a (f+k*u*g)▸(let b:=f∘p;let c:=g∘p;let d:=f∘q;let e:=k∘p;let i:=m∘p;let j:=K.l0 l;let U:=C.l0 l;show v.Gd a H b c (e*u∘p) by
 have D:v.Hi (v.ob a (b-e*d)) 0 H:=by refine Hd (za (0:R0)▸(Hi.ob eJ l).p0 (eK.right gl M J)) ((show b+e*i*c-e*(d+i*c)=b-e*d by ring)▸dB (LR v _ _) (j.rk (rR v _ _))) (dB jL (j.rk jU)) B ?_;apply(M.l0 l).r8 (im.l0 l);have n:=dB ((rR v (v.ob a (b+e*i*c)) (v.ob a (d+i*c))).C8 (jn (v.ob a b) (v.ob a d))) ((rR v _ _).S8 _);rwa[As] at n
 refine Hd (za (0:R0)▸D.p0 (e₃.right gl C J)) ((show b-e*d+e*(d+u∘p*c)=b+e*u∘p*c by ring)▸Ja (LR v _ _) (j.rk (rR v _ _))) (Ja jL ((j.mul U).rk jU)) n ?_;have n:=dB ((rR v (v.ob a (b-e*d)) (v.ob a (d+u∘p*c))).C8 (jn (v.ob a b) (v.ob a c))) (U.rk ((rR v _ _).S8 _));rwa[aS] at n)) l
structure SC.Ok(w:SC ι)(a H:R0)(f g k:ι->Jt):Prop extends w.CV k where
 s6:w.Gd a H f g k
lemma SC.Gd.c1(h:w.Gd a H f g k)(e:k=ᶠ[w.F] l):w.Gd a H f g l:=h.uz (UU (.add .rfl (e.mul .rfl)) _).2
lemma SC.PL.o2(h:w.PL a H f g):w.Ok a H f g 1:=⟨CV.c2 _ 1,by simpa[Gd] using h.sum⟩
lemma Ij(w:SC ι):w.I (bC 1) 0:=IJ (Eo λ_=>by simp)
lemma SC.Ok.mul(K:w.Ok a H f g k)(L:w.Ok a H f g l)(h:w.PL a H f g):w.Ok a H f g (k*l):=⟨K.1.mul L.1,h.f6 K.1 h.o2.1 L.1 (Ij _) ((mo k).s▸K.s6) h.o2.s6 L.s6⟩
lemma SC.Ok.i2(K:w.Ok a H f g k)(i:w.I (bC k) 0)(h:w.PL a H f g):w.Ok a H f g k⁻¹:=⟨K.1.i2 i,by grind[h.f6 (K.1.i2 i) K.1 h.o2.1 i (mC k k⁻¹▸h.o2.s6.c1 i.jM.symm) K.s6 h.o2.s6]⟩
lemma SC.PL.o1(h:w.PL a H f g):w.PL a H (f+g) (-g):=⟨h.sum,h.y.uz (Vb jF),have S:=Sf w (jn (w.ob a (f+g)) (w.ob a (-g)));h.f4.uz (RA.p0 (by simpa using Ja S.fst S.snd) (by simpa using Vb S.snd)),by simpa using h.x⟩
lemma SC.Ok.o1(K:w.Ok a H f g k):w.Ok a H (f+g) (-g) (1-k):=⟨(SC.CV.c2 w 1).sub K.1,by rw[SC.Gd,show f+g+(1-k)*(-g)=f+k*g by ring];exact K.2⟩
lemma SC.Ok.b7(K:w.Ok a H (f+g) (-g) k):w.Ok a H f g (1-k):=by simpa using K.o1
lemma SC.Ok.sign(K:w.Ok a H f g k)(i:w.I (bC k) 0)(p:w.I (bC (1-k)) 0)(h:w.PL a H f g):w.Ok a H f g (-1):=⟨h.o2.1.neg,((by simpa using SC.Ok.b7 ⟨h.o2.1.add K.1,mo (1+k)▸h.o1.f6 (h.o2.1.add K.1) K.o1.1 h.o1.o2.1 p ((K.mul K h).o1.2.c1 (.of_eq (by ring))) K.o1.2 h.o1.o2.2⟩:w.Ok a H f g (-k)).mul (K.i2 i h) h).2.c1 (nU k k⁻¹▸i.jM.neg)⟩
structure SC.RH(w:SC ι)(a H:R0)(f g:ι->Jt):Prop extends w.PL a H f g where
 sign:w.Ok a H f g (-1)
 ZS:w.Ok a H (f+g) (-g) (-1)
lemma SC.Ok.neg(K:w.Ok a H f g k)(h:w.RH a H f g):w.Ok a H f g (-k):=gm k▸h.sign.mul K h.1
lemma Iw(w:SC ι):w.I (bC 2) 0:=IJ (Eo λ_=>by rw[Rzr];exact(by norm_num:(1:R0)<=‖(2:C0)‖))
lemma SC.Ok.step(K:w.Ok a H f g k)(h:w.RH a H f g):w.Ok a H f g (1+k):=have t:=(show(1:ι->Jt)- -1=2 by ring)▸h.ZS.b7;⟨h.o2.1.add K.1,((h.ZS.mul ((t.mul K h.1).neg h).o1 h.o1).b7.mul (t.i2 (Iw _) h.1) h.1).2.c1 ((Iw w).jM.m λi e=>by simp at e⊢;grind)⟩
lemma SC.Ok.ZI(K:w.Ok a H f g k)(L:w.Ok a H f g l)(ik:w.I (bC k) 0)(h:w.RH a H f g):w.Ok a H f g (k+l):=⟨K.1.add L.1,(K.mul ((L.mul (K.i2 ik h.1) h.1).step h) h.1).2.c1 (ik.jM.m λi e=>by simp at e⊢;grind)⟩
lemma SC.Ok.add(K:w.Ok a H f g k)(L:w.Ok a H f g l)(h:w.RH a H f g):w.Ok a H f g (k+l):=(bo w (bC k) 0).elim (λ⟨t,T,n⟩=>(show-(1+-(1+k+l))=k+l by ring)▸((((K.step h).ZI L ((Ij w).a7 (by simpa[bB] using n.neg) T) h).neg h).step h).neg h) λe=>K.ZI L e h
lemma bg(h:w.Hi y 0 H)(Y:w.RA x y)(X:w.Lo x 0 b):(w.o0 x).Hi y 0 (H-b):=by simpa using(h.a6 Y).sw.RZ X
lemma Kv{u v}(V:(w.o0 x).Dy v)(P:w.I v (b-a))(h:w.RA (w.c0 a (v*u)) x):w.RA (w.c0 b u) x:=by refine SC.RA.t (dT λ{κ l p q}c e=>?_) (jF.p0 h);let A:l.O ((u∘p-u∘q)*(v∘p)) (-a):=(c.eq (cA (Ps∘·) e)).c1 (by filter_upwards[c.f2 V (cA (Pf∘·) e)] with i H;simp at H⊢;rw[H];ring);exact(A.d9 (P.l0 c.ll)).mo (by linarith)
section
variable{S:ι->F0 Jt}{T:κ->F0 Jt}
inductive SC.E0 (w:SC ι)(S:ι->F0 Jt):(ι->Jt)->Prop|Mw {k:ι->Jt}(h:∀ᶠ i in w.F,k i∈S i):E0 w S k|zero:E0 w S 0|o2:E0 w S 1|add{k l:ι->Jt}:E0 w S k->E0 w S l->E0 w S (k+l)|sub {k l:ι->Jt}:E0 w S k->E0 w S l->E0 w S (k-l)|mul {k l:ι->Jt}:E0 w S k->E0 w S l->E0 w S (k*l)|i2 {k:ι->Jt}:E0 w S k->w.I (bC k) 0->E0 w S k⁻¹|yB {k l:ι->Jt}:E0 w S k->k=ᶠ[w.F] l->E0 w S l
lemma SC.E0.l0(e:w.E0 S k)(h:v.L0 w p):v.E0 (S∘p) (k∘p):=e.rec (λe=>.Mw (h.l5.e e)) .zero .o2 (λ_ _=>.add) (λ_ _=>.sub) (λ_ _=>.mul) (λ_ e g=>g.i2 (e.l0 h)) λ_ e g=>g.yB (h.l5.e e)
lemma SC.E0.T4(w:SC ι) S:w.E0 S 2:=.yB (.add .o2 .o2) (Eo λ_=>oa)
lemma SC.E0.int(w:SC ι) S(m:ℤ):w.E0 S (λ_=>(m:Jt)):=m.induction_on (.yB .zero (Eo λ_=>by simp)) (λ_ e=>(e.add .o2).yB (Eo λ_=>by simp)) λ_ e=>(e.sub .o2).yB (Eo λ_=>by simp)
lemma SC.O.d6{E}[Norm E]{k:ι->E}(e:v.O (k∘p) a)(gl:v.L0 w p):w.O k a:=λr n=>gl.e8.1 (by filter_upwards[e r n] with i h;rwa[gl.R] at h)
lemma xo(h:w.Lo (jn x y) 0 (H+H))(Y:w.Hi y 0 H):w.Lo x 0 H:=by simpa[aS] using(h.sw.RZ Y).F5
section
variable{A:R0}
structure SC.jS(w:SC ι)(x:ι->α)(f g:ι->Jt)(d A:R0):Prop where
 dim:0<d
 pos:0<A
 fb:w.O f 0
 gb:w.O g 0
 u:∀a,0<a->a<=A->w.Hi (w.c0 a (bC f)) 0 (d*a)
 v:∀a,0<a->a<=A->w.Hi (w.c0 a (bC g)) 0 (d*a)
 jn:∀a,0<a->a<=A->(w.o0 x).Lo (w.p0 a (bC f) (bC g)) 0 (d*a+d*a)
 YA:∀a,0<a->a<=A->(w.o0 x).RH a (d*a) f g
def SC.Wt(w:SC ι)(d A:R0) k:=∀a,0<a->a<=A->w.Hi (w.c0 a (bC k)) 0 (d*a)/\(w.O (bC k) (-a)->w.O k (-a))
structure SC.fk(w:SC ι)(S:ι->F0 Jt)(d A:R0):Prop where
 dim:0<d
 pos:0<A
 l5:∀{κ:Type}{v:SC κ}{p:κ->ι},v.L0 w p->∀{k:κ->Jt},v.E0 (S∘p) k->v.O k 0/\v.Wt d A k
 m9:∀{κ:Type}{v:SC κ}{p:κ->ι},v.L0 w p->∃(τ:Type)(l:SC τ)(q:τ->κ)(k:τ->Jt),l.L0 v q/\(∀ᶠ i in l.F,k i∈S (p (q i)))/\∀a,0<a->a<=A->(l.o0 q).Lo (l.c0 a (bC k)) 0 (d*a)
lemma SC.L0.refl(w:SC ι):w.L0 w id:=⟨ti,λ_ _=>Iff.rfl,λ_=>rfl,λ_=>rfl⟩
lemma SC.fk.p5(h:w.fk S d A)(gl:v.L0 w p):v.fk (S∘p) d A:=⟨h.dim,h.pos,λg=>h.l5 (gl.comp g),λg=>h.m9 (gl.comp g)⟩
lemma SC.fk.rt(h:w.fk S d A)(e:w.E0 S k):w.O k 0:=(h.l5 (SC.L0.refl _) e).1
abbrev SC.fk.wN(h:w.fk S d A)(e:w.E0 S k):=(h.l5 (SC.L0.refl _) e).2
lemma SC.fk.tak(h:w.fk S d A):∃(κ:Type)(v:SC κ)(p:κ->ι)(k:κ->Jt),v.L0 w p/\(∀ᶠ i in v.F,k i∈S (p i))/\∀a,0<a->a<=A->(v.o0 p).Lo (v.c0 a (bC k)) 0 (d*a):=h.m9 (SC.L0.refl _)
lemma SC.Dy.s8{p}(v:SC κ)(f:ι->α):(v.o0 p).Dy (f∘p):=DO _ _ λn=>cA f (Oe.1 n).2
lemma mkl(gl:v.L0 w p){f g:κ->Jt}(s:v.jS p f g d A)(o:∀l,(∀ᶠ i in w.F,l i∈S i)->∀a,0<a->a<=A->(v.o0 p).Ok a (d*a) f g (l∘p))(e:w.E0 S k):w.O k 0/\w.Wt d A k:=by
 have u a(n:0<a)(ea:a<=A):(v.o0 p).Ok a (d*a) f g (k∘p):=have m:=s.YA a n ea;e.rec (λe=>o _ e a n ea) ⟨SC.CV.c2 _ 0,by simpa[SC.Gd] using m.x⟩ m.o2 (λ_ _=>(·.add · m)) (λ_ _ u v=>u.add (v.neg m) m) (λ_ _=>(·.mul · m.1)) (λ_ e u=>u.i2 ((e.l0 gl).o0 p) m.1) λ{k l}_ e u=>⟨⟨.s8 _ l,u.rt.c1 (gl.l5.e e)⟩,u.2.c1 (gl.l5.e e)⟩;refine⟨SC.O.d6 (v:=v) (u A s.pos lR).rt gl,λr B n=>?_⟩;suffices h:v.Wt d A (k∘p) by let⟨n,o⟩:=h r B n;exact⟨(gl.c0 r (bC k)▸n).d6 gl,λe=>(o (e.l0 gl)).d6 gl⟩
 generalize k∘p=k at u⊢;intro r B n;let S:=u r B n;let G:=s.jn r B n;have Y:=(s.v r B n).o0 p;have L:=xo G Y;have J:=aS (d*r) (d*r)▸sZ (0:R0)▸G.RZ ((s.u r B n).o0 p);have Z t(D:0< min t r):=xo (s.jn _ D ((Mr _ _).t n)).sw ((s.u _ D ((Mr _ _).t n)).o0 p);constructor;·have C:(v.o0 p).Dy (bC k):=S.f2.map fst;have R:=rD ((rR v p (v.c0 r (bC f+bC k*bC g))).S8 _) (RM ((C.c0 r).rk.t (jL.S8 _)) jU S.rt.b0 s.gb.b0);rw[aS] at R;have t:=G.HI (SC.Hi.f0 S.2);rw[sZ,aS,<-oj] at t;let⟨T,V,P,Q,c,N,o⟩:=dR t;have gA:p∘P=p∘Q:=cA (Pf∘·) N;have gV:v.c0 r (bC f+bC k*bC g)∘P=_:=cA (Ps∘·) N;have D:V.O ((bC f∘P-bC f∘Q)+bC k∘P*(bC g∘P-bC g∘Q)) (-r):=(c.eq gV).c1 (by filter_upwards[c.f2 C gA] with i E;simp at E⊢;rw[E];ring);have H:=(c.Gp gA gV o λt o=>⟨_,_,lI o B,mf _ _,by linarith[Mp s.dim (lI o B)],((bg (s.v r B n) (Hf v _ (Mr _ _)) (Z _ (lI o B)).F5).C6 (((rR v _ _).C8 _).C8 p)).uz ((R.p0 jU).t ((((LR v p _).p0 ((LR v _ _).C8 p)).S8 _).p0 jU)).To⟩).elim (λu=>(bo V _ 0).rl λ⟨b,E,G⟩=>(Mx (lZ.2 B) E).ng (u.le (by simpa using(D.mo (lM (-r) b)).sub (((SC.O.l0 (w:=v) S.rt.b0 c.ll).bL G).mo (lr (-r) b))))) id;have K:=rY (g:=bC k∘P) (Uv (RX (rD ((LR V _ _).S8 _) ((LR V _ _).C8 _))) (rD ((rR V _ _).S8 _) ((rR V _ _).C8 _)) ((s.fb.b0.l0 c.ll).sub (s.fb.b0.l0 c.r)).neg H) (SC.O.c9 (D.neg.c1 (by filter_upwards[H.ne] with i j;simp at j⊢;grind)) H);simp[c.ll.c0,c.r.c0] at K;have m:=oj▸o.lV c.ll (jn (v.c0 r (bC k)) (v.p0 r (bC f) (bC g)));have M:=(s.u r B n).p0 (s.v r B n);convert(((M.l0 c.ll).p0 (M.l0 c.r)).Hd (((G.C6 ((C.c0 r).rk)).l0 (c.ll.o0 _)).C2 m) K).d6 c.ll using 1<;>first|ring|rfl
 ·let c:=v.o0 p;refine λe=>Oj e λt o=>CB λT=>?_;have D:0< min (t+r) r:=lI (by linarith) B;have m:=(oj▸(bg Y (Hf c _ (Mr _ _)) (Z _ D)).C6 (rR c (c.ob r f) _)).wO (Kv ((S.f2.map snd).o0 _) ((IJ ((a9 T).m λ_=>lG)).mo (by linarith[mf (t+r) r])) (by
  have o:c.O (bC (f+k*g)-bC f) (-r):=by rw[bB,bA,As];exact e.t3 s.gb.b0
  have U:c.RA (c.ob r (f+k*g)) (c.ob r f):=(sS (d*r)▸bg S.2 (o.f1.rk.t jL) L).C6 jL;apply rY (rD U.snd (rR c (c.c0 r (bC f)) (c.c0 r (d4 f))));rw[Zt,Zm,As,aS];exact e.t3 s.gb.d0:c.RA (c.c0 r (d4 k*bC g)) (c.ob r f)));rw[za] at m;have F:=sS (d*r)▸bg (s.YA r B n).x jL L;linarith[(J.C6 F).le m,Mp s.dim D]
lemma aca{u v}(B:b<=a)(hu:w.O u (-b))(V:(w.o0 (w.c0 a u)).Lo (w.c0 a v) 0 H)(K:w.Hi (w.c0 a v) 0 H)(C:w.Lo (w.c0 b v) 0 c)(s:w.Hi (w.c0 a (u+v)) 0 H):w.Hi (w.c0 a u) 0 (H-c):=by
 have D:w.O ((u+v)-v) (-b):=by rwa[aS]
 refine pH λt L=>?_;have n:=(L.C2 V).sw.RZ K;rw[za,sZ,aS] at n;apply n.le;simpa using((bg s (D.f1.rk.t (Hf _ _ B)) C).C6 (Hf _ _ B)).uz ((rD (LR w _ _) (rR w (w.c0 a (u+v)) (w.c0 a v))).t (jU.p0 jL)).To
def e3(E:F0 Jt):=(E×ˢ E).image (λx=>x.1-x.2)
def qu E s:=(e3 E×ˢ (e3 E).filter λz=>s<=‖z.fst‖).image (λx=>x.1*x.2⁻¹)
lemma Wg{E}{x}:x∈e3 E↔∃a∈E,∃b∈E,a-b=x:=by simp[e3,Fi,Fp,Prod.exists];aesop
lemma qs{E}{s}{x}:x∈qu E s↔∃k∈e3 E,∃l∈e3 E,s<=‖l.fst‖/\k*l⁻¹=x:=by simp[qu,Fi,Fm,Prod.exists];aesop
lemma EH{r}(h:w.I (bC k) r):k*k⁻¹=ᶠ[w.F] 1:=h.ne.m λ_=>TrivSqZeroExt.mul_inv_cancel
lemma XB(L:w.O l 0)(h:w.I (bC l) (-b))(B:0<=b)(o:w.O u 0)(H:w.I (bC u) 0)(n:w.O (l*m-k*u) (-a)):w.O (m*u⁻¹-k*l⁻¹) (-a+2*b):=((n.mul (by have n:=gn b▸h.i2;exact Oj (n.mo (by linarith)) (by rw[tM,XD];exact((n.t3 L.d0).mul n).neg):w.O l⁻¹ (2*b))).t3 (o.ji H)).c1 (by filter_upwards[EH h,EH H] with i p J;simp at p J⊢;grind)
abbrev Bh[Nonempty β]{P:ι->β->Prop}(h:∀ᶠ i in w.F,∃y,P i y):=show ∃_,_ by choose! f hf using λi (h:∃z,P i z)=>h;exact⟨f,h.m hf⟩
lemma SC.fk.dX(h:∀ᶠ i in w.F,k i∈e3 (S i)):w.E0 S k:=let⟨r,n⟩:=Bh (h.m λ_=>Wg.1);let⟨q,m⟩:=Bh (n.m λ_ e=>e.2)
 ((SC.E0.Mw (n.m λ_ e=>e.1)).sub (.Mw (m.m λ_ e=>e.1))).yB (m.m λ_ e=>e.2)
section
variable{η:R0}
def SC.Zj(w:SC ι)(S:ι->F0 Jt) η i:=qu (S i) (w.R (-η) i)
lemma SC.fk.Dx(h:w.fk S d A)(Z:0<η)(hs:η<=A/16)(ek:w.E0 S k)(el:w.E0 S l)(il:w.I (bC l) (-η))(ok:w.O (bC (k*l⁻¹)) 0):∃(κ:Type)(v:SC κ)(p:κ->ι)(m:κ->Jt),v.L0 w p/\(∀ᶠ i in v.F,m i∈w.Zj S η (p i))/\v.E0 (S∘p) m/\v.O (m-(k*l⁻¹)∘p) (-(A/3)):=by
 let z:=bC l;let N:=(h.rt el).b0;let⟨b,o,n⟩:∃t,w.O z (-t)/\w.I z (-t):=by
  refine⟨-sSup {t|w.I z t},?_,?_⟩<;>rw[gn];·exact λr l=>let⟨u,T,H⟩:=eB l;(Km w z u).rr (λil=>T.ng (Lc ⟨0,λ_ e=>SC.I.le e N⟩ il)) r H
  ·exact λr l=>let⟨u,T,H⟩:=eo ⟨-η,il⟩ l;T r H
 have Y:=il.le o;have G:0<=b:=by linarith[n.le N]
 have hu:A/2+b<=A:=by linarith
 have a:0<A/2:=by linarith
 have a2:A/2<=A:=by linarith
 have V:w.O (bC k) (-b):=(ok.bL o).c1 (by filter_upwards[n.ne] with i T;simp_all[bC,z]);let⟨κ,c,p,f,E,F,K⟩:=h.tak;let⟨τ,v,q,g,R,Q,U⟩:=(h.p5 E).tak;have gl:=E.comp R;have hp:=h.p5 gl;let u:=l∘p∘q*f∘q+k∘p∘q*g;have e:v.E0 (S∘p∘q) u:=((el.l0 gl).mul (.Mw (R.l5.e F))).add ((ek.l0 gl).mul (.Mw Q));have H:=(hp.rt (.Mw Q)).b0;have P:v.Hi (v.c0 (A/2+b) (bC u)) 0 (d*(A/2)):=by
  rcases G.eq_or_lt with rfl|G;·simpa using(hp.wN e _ a a2).1
  let⟨_,j,t,y,s,Q,U⟩:=hp.tak;have W:=add_pos a G;have hc:=(U _ W hu).C6 (SC.Dy.s8 _ (v.c0 (A/2+b) (bC u))).rk;rw[<-s.c0] at hc;have D:=aca (by linarith) ((((o.l0 gl).t3 (hp.rt (.Mw (R.l5.e F))).b0).add ((V.l0 gl).t3 H)).l0 s) hc ((hp.p5 s).wN (.Mw Q) _ W hu).1 (U b G (by linarith)).F5 ((hp.p5 s).wN ((e.l0 s).add (.Mw Q)) _ W hu).1;rw[s.c0] at D;exact(D.d6 s).mo (by linarith)
 have o4:=(K _ a a2).l0 (R.o0 p);rw[<-R.c0] at o4;have n4:=(U _ a a2).C6 ((SC.Dy.s8 _ p).rk.p0 (SC.Dy.s8 _ (c.c0 (A/2) (bC f))).rk);rw[<-R.c0,oj] at n4;have K4:=(za (0:R0)▸o4.C2 n4).HI (P.o0 (p∘q));rw[sZ,aS,<-oj] at K4;obtain⟨_,r,x,y,c',e',M'⟩:=dR (K4.uz (SC.RA.To (by
   let m:τ->C0:=λi=>(k (p (q i))).1;let t:τ->C0:=λi=>(l (p (q i))).1;let y:=bC (f∘q);let C:=bC g;have hv:v.RA (v.c0 (A/2+b) (m*C)) (jn (jn (p∘q) (v.c0 (A/2+b) (t*y+m*C))) (v.c0 (A/2) C)):=rU ((((SC.Dy.s8 v k).map fst).c0 _).rk.t (jL.S8 _)) ((show A/2=A/2+b+-b by ring)▸rR _ _ _) (V.l0 gl) H;have hu:=rD ((rR v (p∘q) (v.c0 (A/2+b) (t*y+m*C))).S8 (v.c0 (A/2) C)) hv;rw[aS] at hu;refine SC.RA.p0 (Kv ?_ ?_ hu) jU;·exact DO _ _ λe=>cA (λp=>(l p.1.1).1) (Oe.1 e).2
   ·exact(n.l0 gl).mo (by linarith))));have hi:r.I (bC (g∘x-g∘y)) 0:=(bo r _ 0).rl λ⟨t,W,m⟩=>by have j:=lI (gs.2 W) a;have G:r.O (bC g∘x-bC g∘y) (-min (-t) (A/2)):=m.mo (by linarith[mf (-t) (A/2)]);have B:=G.f1.rk;rw[c'.ll.c0,c'.r.c0] at B;linarith[Mp h.dim j,M'.le (((bg (hp.wN (.Mw Q) _ a a2).1 (Hf v _ (Mr _ _)) (U _ j ((Mr _ _).t a2)).F5).l0 (c'.r.o0 _)).C6 (B.t (SC.Dy.s8 _ _).rk))]
 have B:(p∘q)∘x=(p∘q)∘y:=cA (Pf∘·) e';have o:=cA (S∘·) B.s▸e.l0 c'.r;have J':r.O (l∘(p∘q)∘x*(f∘q∘y-f∘q∘x)-k∘(p∘q)∘x*(g∘x-g∘y)) (-(A/2+b)):=((((hp.p5 c'.ll).wN (o.sub (e.l0 c'.ll))) _ (by linarith) hu).2 (c'.eq (cA (Ps∘·) e')).f1).c1 (by filter_upwards[c'.f2 (SC.Dy.s8 v k) B,c'.f2 (SC.Dy.s8 v l) B] with i hi V;simp[u] at hi V⊢;rw[hi,V];ring);have B':∀ᶠ i in r.F,(f∘q∘y-f∘q∘x) i∈e3 (S (p (q (x i))))/\(g∘x-g∘y) i∈e3 (S (p (q (x i)))):=by filter_upwards[c'.ll.l5.e (R.l5.e F),c'.ll.l5.e Q,c'.r.l5.e (R.l5.e F),c'.r.l5.e Q] with i u v s t;change _∈S (p (q (y i))) at s t;rw[<-show p (q (x i))=p (q (y i)) from cF B i] at s t;exact⟨Wg.2 ⟨_,s,_,u,rfl⟩,Wg.2 ⟨_,v,_,t,rfl⟩⟩
 have D:=dX (B'.m λ_ e=>e.2);have g':=gl.comp c'.ll;refine⟨_,r,_,_,g',?_,(dX (B'.m λ_ e=>e.1)).mul (D.i2 hi),(XB ((h.rt el).l0 g') (n.l0 g') G ((h.p5 g').rt D) hi J').mo (by linarith)⟩;filter_upwards[B',hi (-η) (lZ.2 Z)] with i T J;rw[g'.R] at J;exact qs.2 ⟨_,T.1,_,T.2,J,rfl⟩
def SC.QF(w:SC ι) S η k:=∃f g,w.E0 S f/\w.E0 S g/\w.I (bC g) (-η)/\k=ᶠ[w.F] f*g⁻¹
lemma Xf(G:∀ᶠ i in w.F,k i∈w.Zj S η i):w.QF S η k:=let⟨r,n⟩:=Bh (G.m λ_=>qs.1);let⟨q,m⟩:=Bh (n.m λ_ e=>e.2);⟨r,q,SC.fk.dX (n.m λ_ e=>e.1),SC.fk.dX (m.m λ_ e=>e.1),IJ (m.m λ_ e=>e.2.1),m.m λ_ e=>e.2.2.s⟩
lemma SC.QF.mul(e:w.QF S η k)(h:w.E0 S l):w.QF S η (l*k):=let⟨f,g,F,G,i,n⟩:=e;⟨l*f,g,h.mul F,G,i,by rw[ma];exact EventuallyEq.rfl.mul n⟩
lemma SC.QF.add(e:w.QF S η k)(h:w.E0 S l):w.QF S η (k+l):=let⟨f,g,F,G,H,n⟩:=e;⟨f+l*g,g,F.add (h.mul G),G,H,by rw[aM,ma];exact n.add (by filter_upwards[EH H] with i H;simp_all)⟩
lemma SC.QF.sub(e:w.QF S η k)(h:w.E0 S l):w.QF S η (k-l):=sa k l▸e.add (zs l▸.sub .zero h)
lemma SC.fk.rfr(h:w.fk S d A)(B:0<η)(s:η<=A/16)(E:w.QF S η k)(H:w.O (bC k) 0):∀ᶠ i in w.F,∃m∈w.Zj S η i,‖m-k i‖<=w.R (-(A/4)) i:=by let⟨f,g,F,G,p,o⟩:=E;let⟨κ,v,q,m,c,n,_,D⟩:=h.Dx B s F G p (H.c1 (o.m λ_ e=>cA fst e));apply c.e8.1;filter_upwards[c.l5.e o,n,D (-(A/4)) (by linarith)] with i e q J;rw[c.R] at J;rw[e];exact⟨_,q,J⟩
abbrev SC.fk.rst(h:w.fk S d A)(o:0<η) J ek:=h.rfr o J ⟨k,1,ek,.o2,(Ij _).mo (by linarith),Eo λ_=>by simp⟩ (h.rt ek).b0
lemma aea[Nonempty α]{P Q:ι->α->Prop}(h:∀f:ι->α,(∀ᶠ i in w.F,P i (f i))->∀ᶠ i in w.F,Q i (f i)):∀ᶠ i in w.F,∀x,P i x->Q i x:=by by_contra o;obtain⟨f,F⟩:=Bh ((a9 o).m λ_ e=>by simpa using e);let⟨i,H,J⟩:=(F.and (h f (F.m λ_ e=>e.1))).exists;exact H.2 J
lemma bZ(f:Jt):‖f.fst‖<=‖f‖:=by grind[norm_def,La]
lemma SC.fk.H4(h:w.fk S d A)(G:0<η)(s:η<=A/16)(j:N0):∀ᶠ i in w.F,∀k:Jt,k∈w.Zj S η i/\‖k.fst‖<=4->∃m∈w.Zj S η i,‖m.fst-(k.fst+j)/2‖<=w.R (-(A/4)) i:=by refine aea λk K=>?_;let u:=(SC.E0.T4 w S).i2 (Iw _);filter_upwards[h.rfr G s (((Xf (K.m λ_ e=>e.1)).add (.int w S j)).mul u) ((h.rt u).b0.t3 ((Of (K.m λ_ e=>e.2)).add (h.rt (.int w S j)).b0))] with i⟨m,M,D⟩;exact⟨m,M,by simpa[dE,mC,show fst (2:Jt)=2 from rfl] using(bZ _).t D⟩
lemma bnr{E:F0 Jt}{d:R0}(O:0<d)(u:d<=1/2)(K:∃m∈E,‖m-0‖<=d)(h:∀j:N0,j<=1->∀k,k∈E/\‖k.fst‖<=4->∃m∈E,‖m.fst-(k.fst+j)/2‖<=d):∀x:R0,0<=x->x<=1->∃m∈E,‖m.fst-(x:C0)‖<=3*d:=by
 let B (n:N0):∀x:R0,0<=x->x<=1->∃m∈E,‖m.fst-(x:C0)‖<=2*d+(1/2:R0)^n:=by induction n with|zero=>intro x X o;let⟨m,M,B⟩:=K;refine⟨m,M,(nL ..).t ?_⟩;simp[ao X] at B⊢;linarith[(bZ m).t B]|succ n ih=>intro x X o;let⟨j,W,D,G⟩:∃j:N0,j<=1/\0<=2*x-j/\2*x-j<=1:=⟨if 2*x<=1 then 0 else 1,by split_ifs<;>norm_num<;>constructor<;>linarith⟩;let⟨k,Y,J⟩:=ih _ D G;let⟨m,M,L⟩:=h j W k ⟨Y,by have B:=nA k.fst ((2*x-j:R0):C0);rw[Cr,Re,ao D] at B;linarith[(by bound:(1/2:R0)^n<=1)]⟩;refine⟨m,M,(na _ ((k.fst+j)/2) _).t ?_⟩;rw[show(k.fst+j)/2-(x:C0)=(k.fst-((2*x-j:R0):C0))/2 by push_cast;ring,nd,Co,ps];linarith
 let⟨n,Z⟩:=exists_pow_lt_of_lt_one O one_half_lt_one;exact λx X o=>let⟨m,M,L⟩:=B n x X o;⟨m,M,by linarith⟩
lemma D1(h:w.fk S d A):1<=d:=by
 have J:0<A/4:=by linarith[h.pos]
 have D:0<A/16:=by linarith
 let⟨T,v,p,q,gl,y,L⟩:=smp (w:=w) (d:=0) (A:=λi=>range (⌊w.R (A/4) i⌋₊+1)) λr(B:r<A/4)=>by filter_upwards[w.YR B] with i H;simp;exact H.le.t (lF _).le
 let f i:=(q i:R0)/v.R (A/4) i;have s j:0<=f j/\f j<=1:=⟨dN (Nn _) (v.rP ..).le,(dO (v.rP ..)).2 (gl.R (A/4) j▸(nC.2 (nf (FR.1 (y j)))).t (tR (w.rP ..).le))⟩;let x (i:T):=(f i:C0);have L:v.Lo (v.c0 (A/4) x) 0 (A/4):=L.F5.uz (SC.Dy.rk (DO _ _ λh=>by simpa[SC.c0,SC.d7,x,f,dm _ (v.rP _ _).ne'] using(cA Pf (Oe.1 h).2)));have o:=h.p5 gl;obtain⟨k,K⟩:=Bh (by filter_upwards[o.rst D lR .zero,o.H4 D lR 0,o.H4 D lR 1,v.VR J 2] with i H n m u;exact bnr (v.rP ..) (by rw[Rk,<-Od];exact od (by simp) u.le) H (λj J=>by interval_cases j<;>assumption) _ (s i).1 (s i).2);have n:=Oof (K.m λ_ e=>e.2);have G:v.O x 0:=Of (Eo λi=>by simpa[x,ao (s i).1] using(s i).2);let⟨f,g,s,C,hi,e⟩:=Xf (K.m λ_ e=>e.1);let⟨_,u,q,m,c,_,P,E⟩:=o.Dx D lR s C hi ((sA (bC k) x▸(n.mo (by linarith)).add G).c1 (e.m λ_ e=>cA fst e));have Q:u.O (bC m-bC _∘q) (-(A/4)):=E.b0.mo (by linarith);have r:=((o.p5 c).wN P _ J (by linarith)).1.uz Q.f1.rk;rw[c.c0] at r;have E:v.O _ (-(A/4)):=(Oz v _).c1 (e.m λ_ e=>(sE.2 (cA fst e)).s);nlinarith[L.le (((r.d6 c).uz E.rk).uz n.f1.rk)]
section
variable{j:ι->Jt}{z:ι->C0}
section
def SC.S0(w:SC ι){E}[Norm E](f:ι->E):=∃a<0,w.O f a
variable{E F:Type}[NormedAddCommGroup E][NormedAddCommGroup F]{m n:ι->E}{u:ι->F}
lemma SC.O.s6(h:w.O m a)(e:a<0):w.S0 m:=⟨a,e,h⟩
lemma SC.S0.lt(h:w.S0 m){b}(D:0<b):∀ᶠ i in w.F,‖m i‖<b:=by let⟨a,B,h⟩:=h;let⟨r,G,o⟩:=eB B;filter_upwards[h r G,w.VR (gs.2 o) b⁻¹] with i H u;rw[Rk] at u;exact H.tl ((inv_lt_inv₀ D (w.rP ..)).1 u)
lemma SC.S0.neg(h:w.S0 m):w.S0 (-m):=let⟨a,o,h⟩:=h;⟨a,o,h.neg⟩
lemma SC.S0.add(h:w.S0 m)(g:w.S0 n):w.S0 (m+n):=let⟨a,o,h⟩:=h;let⟨b,B,g⟩:=g;⟨_,Mx o B,(h.mo (lM a b)).add (g.mo (lr a b))⟩
lemma SC.S0.sub(h:w.S0 m)(g:w.S0 n):w.S0 (m-n):=sa m n▸h.add g.neg
lemma SC.S0.of_le(h:w.S0 m)(e:∀ᶠ i in w.F,‖u i‖<=‖m i‖):w.S0 u:=let⟨a,o,h⟩:=h;⟨_,o,h.of_le e⟩
lemma SC.S0.c1(h:w.S0 m)(e:m=ᶠ[w.F] n):w.S0 n:=let⟨a,o,h⟩:=h;⟨_,o,h.c1 e⟩
lemma sW(w:SC ι)(m:ι->E):w.S0 m\/w.I m 0:=bo ..
variable{E:Type}[NormedRing E]{m n:ι->E}
lemma SC.S0.mul(h:w.S0 m)(g:w.O n 0):w.S0 (m*n):=let⟨a,o,h⟩:=h;⟨_,o,h.t3 g⟩
lemma SC.S0.bm(h:w.S0 m)(g:w.O n 0):w.S0 (n*m):=let⟨a,o,h⟩:=h;⟨_,o,g.bL h⟩
variable{E:Type}[NormedField E]{m n:ι->E}
lemma SC.S0.c9(h:w.S0 (m*n))(e:w.I n 0):w.S0 m:=let⟨a,o,h⟩:=h;⟨_,o,h.c9 e⟩
lemma SC.S0.div(h:w.S0 m)(e:w.I n 0):w.S0 (m/n):=let⟨a,o,h⟩:=h;⟨_,o,h.qB e⟩
def reC(z:ι->C0) i:=(z i).re
def I8(z:ι->C0) i:=(z i).im
def O3(t:ι->R0) i:=(t i:C0)
lemma SC.O.Rec(h:w.O z a):w.O (reC z) a:=h.of_le (Eo λ_=>Ca _)
lemma SC.S0.O8{t}(h:w.S0 t):w.S0 (O3 t):=h.of_le (Eo λ_=>(Cr _).le)
lemma SC.I.O8{t}(h:w.I t a):w.I (O3 t) a:=h.of_le (Eo λ_=>(Cr _).ge)
end
def tY(k z:Jt):=z.fst.im/k.fst.im
def tX k z:=z.fst.re-tY k z*k.fst.re
def Dc k z:=z.snd-(tY k z:C0)*k.snd
def wh k z t:=|tX k z|<=t/\|tY k z|<=t
abbrev SC.rA(w:SC ι) k:=w.O k 0/\w.I (I8 (bC k)) 0
lemma SC.rA.c5(e:w.rA k)(h:w.S0 (m-l)):w.S0 ((λi=>tX (k i) (m i))-λi=>tX (k i) (l i))/\w.S0 ((λi=>tY (k i) (m i))-λi=>tY (k i) (l i))/\w.S0 ((λi=>Dc (k i) (m i))-λi=>Dc (k i) (l i)):=by have n:=(h.of_le (u:=I8 _) (Eo λ_=>(Ci _).t (bZ _))).div e.2;refine⟨((h.of_le (u:=reC (bC (m-l))) (Eo λ_=>(Ca _).t (bZ _))).sub (n.mul e.1.b0.Rec)).c1 ?_,n.c1 ?_,((h.of_le (u:=d4 (m-l)) (Eo λ_=>by rw[norm_def];exact lA (nN _))).sub (n.O8.mul e.1.d0)).c1 ?_⟩<;>refine Eo λi=>?_<;>simp[reC,I8,bC,tX,tY,O3,d4,Dc,sD]<;>ring
lemma SC.rA.i0(e:w.rA k)(h:w.S0 (m-l))(L:∀ᶠ i in w.F,wh (k i) (l i) 3):∀ᶠ i in w.F,wh (k i) (m i) 4:=by let⟨X,Y,_⟩:=e.c5 h;filter_upwards[X.lt oP,Y.lt oP,L] with i H J n;simp[Re] at H J;grind[wh]
lemma zH{s:ι->R0}(h:∀ᶠ i in w.F,|s i|<=4):∃n:ℤ,∀ᶠ i in w.F,|2*s i-n|<=3:=by by_contra D;let o (n:ℤ):=a9 λe=>D ⟨n,e⟩;grind[(h.and ((o (-6)).and ((o 0).and (o 6)))).exists]
def h6 k z(j r:ℤ):=2*z-(j:Jt)-(r:Jt)*k
lemma H9{k}(e:k.fst.im≠0) z j r:tX k (h6 k z j r)=2*tX k z-j/\Dc k (h6 k z j r)=2*Dc k z/\tY k (h6 k z j r)=2*tY k z-r:=by
 have:tY k (h6 k z j r)=2*tY k z-r:=by simp[tY,h6,tM];grind
 refine⟨?_,?_,this⟩<;>simp[tX,Dc,this]<;>simp[h6,tM]<;>ring
def SC.JA(w:SC ι) S η k:=w.E0 S k\/∀ᶠ i in w.F,∀m∈w.Zj S η i,|tY (k i) m|<=1
lemma SC.rA.cZb(e:w.rA k)(h:w.fk S d A)(o:0<η)(F:η<=A/16)(B:w.JA S η k)(el:w.E0 S l)(L:∀ᶠ i in w.F,wh (k i) (l i) 3):w.S0 (λi=>Dc (k i) (l i)):=by
 let⟨m,M⟩:=Bh (h.rst o F el);have n:w.S0 (m-l):=⟨-(A/4),by linarith,OO (M.m λ_ e=>e.2)⟩;let P i:=(w.Zj S η i).filter (wh (k i) · 4);have c:∀ᶠ i in w.F,m i∈P i:=((M.m λ_ e=>e.1).and (e.i0 n L)).m λ_ e=>Fm.2 e;let⟨g,G⟩:=Bh (c.m λi e=>fe _ (λz=>‖Dc (k i) z‖) ⟨_,e⟩);have T:=G.m λ_ e=>Fm.1 e.1;let⟨j,J⟩:=zH (T.m λ_ e=>e.2.1);let⟨r,R,V⟩:∃r:ℤ,w.E0 S (r*k)/\∀ᶠ i in w.F,|2*tY (k i) (g i)-r|<=3:=by
  rcases B with p|n;·let⟨r,o⟩:=zH (T.m λ_ e=>e.2.2);exact⟨_,(SC.E0.int _ _ r).mul p,o⟩
  exact⟨0,.yB .zero (Eo λ_=>by simp),by filter_upwards[n,T] with i n J;grind⟩
 let f i:=h6 (k i) (g i) j r;have E:∀ᶠ i in w.F,wh (k i) (f i) 3:=by filter_upwards[e.2.ne,J,V] with i hi J B;simp[wh,f,H9 hi];exact⟨J,B⟩
 let⟨u,U⟩:=Bh (h.rfr o F ((((Xf (T.m λ_ e=>e.1)).mul (.T4 _ _)).sub (.int _ _ j)).sub R) ((Of (E.m λ_ n=>(Cr _).le.t n.1)).add ((Of (E.m λ_ n=>(Cr _).le.t n.2)).t3 e.1.b0)|>.c1 (e.2.ne.m λi(n:(k i).fst.im≠0)=>by apply Ct<;>simp[tX,tY,n,bC,f,h6])));have N:w.S0 (u-f):=⟨-(A/4),by linarith,OO (U.m λ_ e=>e.2)⟩;simpa using((e.c5 N).2.2.of_le (by filter_upwards[e.2.ne,U,e.i0 N E,G,c] with i hi U V J K;simp[Pi.sub_apply,f,H9 hi];have:=nA (2*Dc (k i) (g i)) (Dc (k i) (u i));rw[nM,Co,nS] at this;linarith[J.2 _ K,J.2 _ (Fm.2 ⟨U.1,V⟩)]):w.S0 (λi=>Dc (k i) (m i))).sub (e.c5 n).2.2
lemma qU{x}(h:x.fst.im≠0/\‖x.fst‖<=1):wh x (x*x) 3/\Dc x (x*x)=x.snd*((x.fst.im:C0)*(2*Complex.I)):=by
 let y:tY x (x*x)=2*x.fst.re:=by simp[tY];grind
 let⟨D,G⟩:=aL.1 ((Ca x.fst).t h.2);simp only[wh,tX,y,fst_mul,Cx,aL,Dc,DualNumber.snd_mul];refine⟨by and_intros<;>nlinarith[Cn x.fst,cN x.fst,nN x.fst],?_⟩;push_cast;linear_combination-2*x.snd*Complex.re_add_im x.fst
def rB:Jt:=inl Complex.I
lemma EDG(h:∀ᶠ i in w.F,∀k∈S i,|k.fst.im|<=w.R a i)(e:∀ᶠ i in w.F,f i∈e3 (S i)):w.O (I8 (bC f)) a:=by apply Oof (b:=2);filter_upwards[h,e] with i H n;let⟨x,X,y,Y,n⟩:=Wg.1 n;simp[I8,bC,<-n,fst_sub,Cs,Re,tM];grind
lemma SC.fk.bounded(h:w.fk S d A)(L:w.E0 S l)(ol:∀ᶠ i in w.F,‖bC l i‖<=1):w.S0 (d4 l):=by
 rcases sW w (I8 (bC l)) with p|e
 ·let⟨k,η,e,D,s,o⟩:∃k η,w.rA k/\0<η/\η<=A/16/\w.JA S η k:=by
   rcases em (∃k,w.E0 S k/\w.I (I8 (bC k)) 0) with⟨k,K,o⟩|T
   ·exact⟨k,_,⟨h.rt K,o⟩,by linarith[h.pos],lR,Or.inl K⟩
   let⟨κ,v,p,k,gl,K,_⟩:=h.tak;let⟨m,M⟩:=Bh ((gl.e8.1 (K.m λ_ e=>⟨_,e⟩):∀ᶠ i in w.F,(S i).Nonempty).m λi e=>fe _ (λz=>|z.fst.im|) e);let⟨a,B,O⟩:=(sW w _).rr λo=>T ⟨m,.Mw (M.m λ_ e=>e.1),o⟩;have o:min (A/16) (-a/8)>0:=lI (by linarith[h.pos]) (by linarith);exact⟨_,_,⟨Oc _ _,IJ (Eo λ_=>by simp[I8,bC,rB])⟩,o,mf _ _,(let b:=min (A/16) (-a/8);let c:(a/2)+2*b<0:=(by linarith[Mr (A/16) (-a/8)]);let q:∀ᶠ i in w.F,∀k∈S i,|k.fst.im|<=w.R (a/2) i:=(by filter_upwards[M,O (a/2) (by linarith)] with i j J;exact λ_ e=>(j.2 _ e).t J);(by refine Or.inr (aea λk K=>?_);let⟨f,F⟩:=Bh (K.m λ_=>qs.1);let⟨g,T⟩:=Bh (F.m λ_ c=>c.2);have M:w.I (bC g) (-b):=IJ (T.m λ_ c=>c.2.1);have D:w.I (λi=>CS (bC g i)) (-b+-b):=(M.mul M).of_le (Eo λ_=>by simp[Cn,sq]);have G:w.O _ ((a/2)+2*b):=(((h.rt (dX (F.m λ_ c=>c.1))).b0.Rec.bL (((EDG q (T.m λ_ c=>c.1)).neg.div D).mo (by linarith)|>.c1 (Eo λ_=>(Complex.inv_im _).s))).add (((EDG q (F.m λ_ c=>c.1)).mul (gn b▸M.i2).Rec).mo (by linarith))).c1 (Eo λ_=>(Cu _ _).s);filter_upwards[T,(G.s6 c).lt oP] with i hi J;rw[<-hi.2.2,tY,show rB.fst.im=1 by simp[rB],Do];exact J.le:w.JA S b (λ_=>rB)))⟩
  have n:=p.div e.2;exact((e.cZb h D s o L (by filter_upwards[ol,n.lt oP,(n.mul e.1.b0.Rec).lt oP] with i P J G;exact⟨((abs_sub _ _).t (al ((Ca _).t P) G.le)).t (by norm_num),J.le.t (by norm_num)⟩)).add (n.O8.mul e.1.d0)).c1 (Eo λi=>sA _ _)
 exact(SC.rA.cZb ⟨h.rt L,e⟩ h (by linarith[h.pos]) lR (Or.inl L) (L.mul L) ((e.ne.and ol).m λ_ e=>(qU e).1)|>.c1 ((e.ne.and ol).m λ_ e=>(qU e).2):w.S0 (d4 l*(O3 (I8 (bC l))*λ_=>2*Complex.I))).c9 (by simpa only[za] using e.O8.mul (IJ (Eo λ_=>by norm_num):w.I (λ_=>2*Complex.I) 0))
lemma rgd(h:w.fk S d A)(L:w.E0 S l):w.S0 (d4 l):=(em _).elim (h.bounded L) λu=>have o:=a9 u;have D:w.I (bC l) 0:=IJ (o.m λi e=>Rzr w i▸(nE.1 e).le);((h.bounded (L.i2 D) (o.m λi e=>by simpa using inv_le_one_of_one_le₀ (nE.1 e).le)).neg.bm (h.rt L).b0|>.mul (h.rt L).b0).c1 (D.ne.m λi e=>by simp;field_simp)
lemma SC.eqb{u w:SC ι}(h:u.U=w.U)(H:u.b4=w.b4)(g:u.n=w.n)(f:u.L=w.L):u=w:=by cases u;cases w;congr
abbrev GN(f g h k:ι->Jt):=(k-f)*(g-h)
abbrev cK(f g h k:ι->Jt):=(g-k)*(h-f)
abbrev rJ(f g h k:ι->Jt):=GN f g h k*(cK f g h k)⁻¹
lemma SC.I.t3(h:w.I (bC f) 0)(G:w.I (bC g) 0):w.I (bC (f*g)) 0:=by simpa using h.mul G
lemma SC.I.tak(h:w.I (bC (f*g)) 0)(o:w.O g 0):w.I (bC f) 0:=by simpa[sZ] using(show w.I (bC f*bC g) 0 from h).c9 o.b0
lemma SC.I.R9(h:w.I (bC f) 0)(e:f=ᶠ[w.F] g):w.I (bC g) 0:=h.c1 (e.m λ_=>cA fst)
structure SC.TY(w:SC ι)(f g h:ι->Jt):Prop where
 x:w.CV f
 y:w.CV g
 z:w.CV h
 xy:w.I (bC (g-f)) 0
 yz:w.I (bC (g-h)) 0
 zx:w.I (bC (h-f)) 0
structure SC.ur(w:SC ι)(f g h k:ι->Jt):Prop extends w.TY f g h where
 rt:w.O k 0
 fx:w.I (bC (k-f)) 0
 fy:w.I (bC (g-k)) 0
 fz:w.I (bC (h-k)) 0
lemma SC.ur.l0(t:w.ur f g h k)(e:v.L0 w p):v.ur (f∘p) (g∘p) (h∘p) (k∘p):=⟨⟨t.x.l0 e,t.y.l0 e,t.z.l0 e,t.xy.l0 e,t.yz.l0 e,t.zx.l0 e⟩,t.rt.l0 e,t.fx.l0 e,t.fy.l0 e,t.fz.l0 e⟩
lemma SC.ur.o0(t:w.ur f g h k)(x:ι->α):(w.o0 x).ur f g h k:={t with x:=⟨t.x.f2.o0 _,t.x.rt⟩,y:=⟨t.y.f2.o0 _,t.y.rt⟩,z:=⟨t.z.f2.o0 _,t.z.rt⟩}
lemma SC.ur.den(t:w.ur f g h k):w.I (bC (cK f g h k)) 0:=t.fy.t3 t.zx
lemma SC.ur.bdn(t:w.ur f g h k):w.O (cK f g h k) 0:=(t.y.rt.sub t.rt).t3 (t.z.rt.sub t.x.rt)
lemma SC.ur.c3(t:w.ur f g h k):rJ f g h k*cK f g h k=ᶠ[w.F] GN f g h k:=by unfold rJ;rw[ma,mC (cK f g h k)⁻¹];exact t.den.jM.m λi n=>by simp[n]
lemma SC.ur.c4(t:w.ur f g h k)(d:w.Dy k):w.CV (rJ f g h k):=have K:=SC.CV.mk d t.rt;((K.sub t.x).mul (t.y.sub t.z)).mul (((t.y.sub K).mul (t.z.sub t.x)).i2 t.den)
lemma SC.ur.tra(t:w.ur f g h k)(K:w.Ok a H u l k):w.Ok a H ((g-h)*(u+f*l)) ((h-f)*(u+g*l)) (rJ f g h k):=by refine⟨t.c4 K.f2,SC.Hi.uz K.s6 (((t.y.sub K.toCV).mul (t.z.sub t.x)).r8 t.den ((UU ?_ _).2.t ((((t.y.sub t.z).mul (t.z.sub t.x)).mul (t.y.sub t.x)).rk jF)))⟩;filter_upwards[t.c3] with i S;simp at S⊢;linear_combination-(h i-f i)*(u i+g i*l i)*S
structure SC.SX(w:SC ι)(x:ι->α)(u l:ι->Jt)(d A:R0):Prop where
 dim:0<d
 pos:0<A
 ou:w.O u 0
 ol:w.O l 0
 m0:∀a,0<a->a<=A->(w.o0 x).Lo (w.p0 a (bC u) (bC l)) 0 (d*a+d*a)
structure SC.Lh(w:SC ι)(u l f:ι->Jt)(d A:R0):Prop extends w.CV f where
 proj:∀a,0<a->a<=A->w.Gd a (d*a) u l f
lemma SC.ur.S5(t:w.ur f g h k)(s:w.SX x u l d A)(L:w.Lh u l f d A)(H:w.Lh u l g d A)(P:w.Lh u l h d A)(q:(w.o0 x).Lh u l k d A):w.jS x ((g-h)*(u+f*l)) ((h-f)*(u+g*l)) d A:=by have o{F}(L:w.Lh u l F d A){G}(c:w.CV G)a J n:=SC.Hi.uz (L.proj a J n) (c.rk jF);have U:=s.ou.add (t.x.rt.t3 s.ol);have V:=s.ou.add (t.y.rt.t3 s.ol);have S a J n:=(s.m0 a J n).uz (SC.RA.o0 (let Z:=w.p0 a (bC ((g-h)*(u+f*l))) (bC ((h-f)*(u+g*l)));let F:=(t.x.f2.map fst).kn a Z;let G:=(t.y.f2.map fst).kn a Z;let K:=(t.z.f2.map fst).kn a Z;Jn (rK (mC (bC h-bC f) _▸rR _ _ _) (rD K F) t.zx V.b0 (t.z.rt.sub t.x.rt).b0) (rK (mC (bC g-bC h) _▸LR _ _ _) (rD G K) t.yz U.b0 (t.y.rt.sub t.z.rt).b0) G F t.y.rt.b0 t.x.rt.b0 s.ol.b0 t.xy) x);refine⟨s.dim,s.pos,(t.y.rt.sub t.z.rt).t3 U,(t.z.rt.sub t.x.rt).t3 V,λa p e=>(o L (t.y.sub t.z) a p e).f0,λa p e=>(o H (t.z.sub t.x) a p e).f0,S,λa J n=>?_⟩;have i:=(t.o0 x).tra ⟨q.toCV,q.proj _ J n⟩;have m:w.I (bC (1-rJ f g h k)) 0:=((t.xy.t3 t.fz).R9 (t.c3.m λi e=>by simp at e⊢;linear_combination e)).tak t.bdn;have j:=((t.fx.t3 t.yz).R9 t.c3.symm).tak t.bdn;refine let c:=?_;⟨c,i.sign j m c,i.o1.sign m (by rwa[sC]) c.o1⟩;refine⟨(o L (t.y.sub t.z) a J n).o0 x,(o H (t.z.sub t.x) a J n).o0 x,(S _ J n).uz (jL.fst.p0 jU.fst),?_⟩;rw[show(g-h)*(u+f*l)+(h-f)*(u+g*l)=(g-f)*(u+h*l) by ring];exact(o P (t.y.sub t.x) a J n).o0 x
lemma SC.ur.Oq(t:w.ur f g h k)(gl:v.pE w p q):rJ (f∘p) (g∘p) (h∘p) (k∘q)=ᶠ[v.F] rJ f g h k∘q:=by filter_upwards[gl.sJ t.x.f2,gl.sJ t.y.f2,gl.sJ t.z.f2] with i H J K;simp_all
structure SC.WS(w:SC ι)(x:ι->α)(f g h k:ι->Jt)(d A:R0):Prop where
 dim:0<d
 pos:0<A
 f4:w.SZ x 1 0
 M8:w.ur f g h k
 pA:(w.o0 x).Dy k
 m9:∀a,0<a->a<=A->w.Lo (w.c0 a (bC k)) 0 (d*a)
 L7:∀{κ:Type}{v:SC κ}{p:κ->ι},v.L0 w p->∃(τ:Type)(l:SC τ)(u:τ->κ)(U V:τ->Jt),l.L0 v u/\l.SX u U V d A/\l.Lh U V (f∘p∘u) d A/\l.Lh U V (g∘p∘u) d A/\l.Lh U V (h∘p∘u) d A/\∀{q:κ->ι},v.pE w p q->(l.o0 u).Lh U V (k∘q∘u) d A
lemma bM{f g h k K r R f' g' h':Jt}(F:f=f')(P:g=g')(n:h=h')(W:r*((g-k)*(h-f))=(k-f)*(g-h))(o:R*((g'-K)*(h'-f'))=(K-f')*(g'-h')):(r-R)*((g-k)*(h-f)*((g'-K)*(h'-f')))=(k-K)*((g-h)*(h-f)*(g-f)):=by subst F P n;linear_combination(g-K)*(h-f)*W-(g-k)*(h-f)*o
lemma SC.WS.fan(s:w.WS x f g h k d A):1<=d/\w.S0 (d4 (rJ f g h k)):=by
 let⟨S,v,p,T,G⟩:=zU w;let r:=rJ f g h k;let I j:=insert (p j) (T j);have G:v.PK w p I:=⟨G.l0,λi=>FB ((w.M1 ..).2 rfl) (G.sJ _),λs S=>(G.l0.l5.e S).and (G.h4 s S)|>.m λi⟨P,H⟩=>by grind[Set.insert_subset P H],λx _ _ X r g=>(G.m9 x X r g).m λi P=>P.t (nC.2 (Fc (iI (ib ..))))⟩;let H:v.fk (λi=>(I i).image r) d A:=by
  refine⟨s.dim,s.pos,?_,?_⟩<;>intro τ l u Q<;>have C:=G.p5 Q;·intro c L;let⟨_,_,j,U,V,J,X,F,P,Y,Z⟩:=s.L7 C.l0;refine mkl J (((s.M8.l0 C.l0).l0 J).S5 X F P Y (Z ⟨C.l0,C.l0,λ_=>rfl⟩)) (λt K a D o=>?_) L;choose q O g using λi=>(show∃j∈I (u i),t i∈(I (u i)).image r->r j=t i by grind[mI]);have n:=SC.pE.mk C.l0 (C.iZa O) λi=>(w.M1 _ _).1 (C.sJ _ (O i));have N:=s.M8.l0 n.r;let u:=(((SC.ur.mk (s.M8.l0 n.ll).1 N.rt (N.fx.R9 (EventuallyEq.rfl.sub (n.sJ s.M8.x.f2).symm)) (N.fy.R9 ((n.sJ s.M8.y.f2).symm.sub .rfl)) (N.fz.R9 ((n.sJ s.M8.z.f2).symm.sub .rfl))).l0 J).o0 j).tra ⟨(Z n).toCV,(Z n).proj _ D o⟩;let c:=J.l5.e ((s.M8.Oq n).trans (K.m g));exact⟨⟨SC.Dy.s8 _ t,u.rt.c1 c⟩,u.s6.c1 c⟩
  obtain⟨c,m,b,q,B,_,n,M⟩:=E9 (λr g e E=>by filter_upwards[C.h4 e E,C.m9 x s.f4.lo _ g] with i P hu;rwa[FO λj J=>P J]);have H:=(C.p5 B).iZa n;refine⟨c,m,b,r∘q,B,Eo λi=>FM _ (n i),λa D o=>?_⟩;exact H.c0 a (bC r)▸M.ZW (s.f4.hi.l0 H) (((((s.M8.o0 x).c4 s.pA).f2.map fst).c0 a).rk.l0 H) (((s.m9 a D o).uz (let E:=s.M8;by
   refine dT λH B=>?_;have u:=E.l0 H.ll;have Q:=E.l0 H.r;apply SC.O.c9 _ (((E.yz.t3 E.zx).t3 E.xy).l0 H.ll);apply((H.eq B).t3 (u.bdn.b0.t3 Q.bdn.b0)).c1;filter_upwards[H.sJ E.x.f2,H.sJ E.y.f2,H.sJ E.z.f2,u.c3,Q.c3] with i F P n W o;exact cA fst (bM F P n W o))).l0 H)
 let⟨a,m,n⟩:=rgd H (.Mw (Eo λi=>FM _ (mI ..)));exact⟨D1 H,a,m,SC.O.d6 n G.l0⟩
end
end
end
end
end
section
variable{p q:κ->ι}{X Y Z W:ι->C0}{f g h k l m:ι->C0}{F G:R0->R0}{C:ι->Pu}
structure AF where
 Lv:F0 C0
 u:C0->C0
 v:C0->C0
 d:R0->C0
section
variable{M:ι->AF}
abbrev fu(M:ι->AF)(X:ι->C0) i:=(M i).u (X i)
abbrev fv(M:ι->AF)(X:ι->C0) i:=(M i).v (X i)
def AF.vM(M:AF)(C:Pu)(r:R0):=∀x∈M.Lv,∀y∈M.Lv,‖(M.u x-M.u y)*(C.v x-C.v y)+(M.v x-M.v y)*(C.u x-C.u y)-M.d ‖x-y‖‖<=r
structure SC.AR(w:SC ι)(C:ι->Pu)(M:ι->AF)(X:ι->C0)(F:R0->R0):Prop where
 wL:w.Wd C X F
 f2:w.Kj M
 Ag:∀ᶠ i in w.F,(M i).vM (C i) (w.R (-1) i)
 Lv:∀ᶠ i in w.F,X i∈(M i).Lv
 bu:w.O (fu M X) 0
 bv:w.O (fv M X) 0
def VL(C:Pu):AF:=⟨C.points,λ_=>0,λ_=>0,λ_=>0⟩
lemma SC.AR.l0(h:w.AR C M X F)(e:v.L0 w p):v.AR (C∘p) (M∘p) (X∘p) F:=⟨h.wL.l0 e,h.f2.l0 e,(e.l5.e h.Ag).m λi H=>by rwa[e.R],e.l5.e h.Lv,h.bu.l0 e,h.bv.l0 e⟩
abbrev SC.AR.cpy(h:w.AR C M X F)(e:v.pE w p q):=h.wL.pN.f2.eq e▸h.f2.eq e▸h.l0 e.r
lemma SC.AR.vL(h:w.AR C M X F):w.V1 X (fu M X) (fv M X):=let D(F:AF->C0->C0):=DO _ _ λe=>cG F (h.f2 (Oe.1 e).1) (Oe.1 e).2;⟨D AF.u,D AF.v,h.bu,h.bv⟩
lemma SC.AR.p6(H:w.AR C M X F)(n:w.AR C M Y F)(o:w.Lo (jn X Y) 2 0):w.Zh C X Y F (fu M X) (fv M X) (fu M Y) (fv M Y):=⟨⟨H.wL,n.wL,o⟩,H.vL,n.vL,_,DO _ _ λe=>cG AF.d (H.f2 (Oe.1 e).1) (Oe.1 e).2,OO ((H.Lv.and (n.Lv.and H.Ag)).m λi⟨p,J,h⟩=>h _ p _ J)⟩
abbrev SC.V4(w:SC ι) M a X:=w.p0 a (fu M X) (fv M X)
abbrev SC.mK(w:SC ι) C M a X:=jn (w.px C a X) (w.V4 M a X)
lemma SC.AR.Zo(h:w.AR C M X F):∃(κ:Type)(v:SC κ)(p q:κ->ι),v.pE w p q/\v.AR (C∘p) (M∘p) (X∘q) F/\(v.o0 p).Lo (X∘q) 1 0:=let⟨κ,v,p,q,g,L⟩:=D4 h.wL.f4;⟨κ,v,p,q,g,h.cpy g,L⟩
end
section
open TrivSqZeroExt
variable{M:ι->AF}{U V T S:ι->C0}
abbrev ju C M (X:ι->C0):=tj (cu C X) (fu M X)
abbrev jv C M (X:ι->C0):=tj (cv C X) (fv M X)
abbrev js C M(X Y:ι->C0):=(ju C M X-ju C M Y)*(jv C M X-jv C M Y)⁻¹
abbrev jd C M(X Y:ι->C0):=(ju C M X-ju C M Y)*(jv C M X-jv C M Y)
@[simp] lemma jb(C:ι->Pu) M X Y:bC (js C M X Y)=sl C X Y:=by simp[js,ju,jv,sl,dE]
@[simp] lemma jV(C:ι->Pu) M X Y:bC (jd C M X Y)=cd C X Y:=by simp
@[simp] lemma jY C M (X Y:ι->C0):d4 (jd C M X Y)=vK C X Y (fu M X) (fv M X) (fu M Y) (fv M Y):=by simp[jd,ju,Zm,bb,Dt,lj,LJ,vK];ring
lemma SC.AR.ou(h:w.AR C M X F):w.O (ju C M X) 0:=Oj (lj _ _▸h.wL.bu) (LJ _ _▸h.bu)
lemma SC.AR.ov(h:w.AR C M X F):w.O (jv C M X) 0:=Oj (lj _ _▸h.wL.bv) (LJ _ _▸h.bv)
lemma SC.AR.du(h:w.AR C M X F):(w.o0 X).Dy (ju C M X):=(h.wL.pN.du _).op h.vL.df (λx y=>inl x+inr y)
lemma SC.AR.dv(h:w.AR C M X F):(w.o0 X).Dy (jv C M X):=(h.wL.pN.dv _).op h.vL.dg (λx y=>inl x+inr y)
structure SC.Du(w:SC ι)(C:ι->Pu)(M:ι->AF)(X Y:ι->C0)(F:R0->R0):Prop where
 ll:w.AR C M X F
 right:w.AR C M Y F
 f4:w.Lo (Wv.jn X Y) 2 0
alias SC.Du.r:=SC.Du.right
lemma SC.Du.e3(e:w.Du C M X Y F):w.Ed C X Y F:=⟨e.ll.wL,e.r.wL,e.f4⟩
abbrev SC.Du.p6(e:w.Du C M X Y F):=e.ll.p6 e.r e.f4
lemma SC.Du.l0(e:w.Du C M X Y F)(gl:v.L0 w p):v.Du (C∘p) (M∘p) (X∘p) (Y∘p) F:=⟨e.ll.l0 gl,e.r.l0 gl,e.f4.l0 gl⟩
lemma SC.Du.iv(e:w.Du C M X Y F):w.I (bC (jv C M X-jv C M Y)) 0:=by simpa using e.e3.iv
lemma SC.Du.c4(e:w.Du C M X Y F)(i:(w.o0 x).Dy X)(j:(w.o0 x).Dy Y):(w.o0 x).CV (js C M X Y):=(SC.CV.sub ⟨e.ll.du.mj i,e.ll.ou⟩ ⟨e.r.du.mj j,e.r.ou⟩).mul ((SC.CV.sub ⟨e.ll.dv.mj i,e.ll.ov⟩ ⟨e.r.dv.mj j,e.r.ov⟩).i2 e.iv)
abbrev SC.zq(w:SC ι) a:=tj (O3 (w.R a)) 0
lemma SC.zA(w:SC ι) a:w.Dy (w.zq a):=DO _ _ λe=>by simp[SC.zq,tj,O3,SC.R,Pi.zero_apply,bx e]
lemma SC.zr(w:SC ι) a:w.O (w.zq a) a:=Oj (lj _ _▸(XR w _).of_le (Eo λ_=>(Cr _).le)) (LJ _ _▸Oz _ _)
lemma zI(w:SC ι) j a b:w.RA (w.ob b (w.zq a*j)) (w.ob (a+b) j):=kj λg n=>((((w.zr a).l0 g.ll).mul (g.ob n)).mo (by linarith)).c1 (by filter_upwards[g.sJ (w.zA a)] with i h;simp at h⊢;rw[h,mb])
lemma zB(w:SC ι) a b f g (u:w.Dy g):w.RA (w.c0 (a+b) f) (w.c0 b (bC (w.zq a)*(f-g))):=dT λ{_ v p q}G H=>(show v.O _ (-b) from(G.eq H).c1 (by filter_upwards[G.sJ u,G.sJ ((w.zA a).map fst)] with i h J;simp only[Fa,Pi.mul_apply,Pi.sub_apply,bC] at h J⊢;rw[h,J];ring)).d9 ((lj _ _▸(U5 _ _).O8:w.I (bC (w.zq a)) a).l0 G.ll)|>.mo (by linarith)
abbrev SC.zu(w:SC ι) C M a Z X:=w.zq a*(ju C M Z-ju C M X)
abbrev SC.zv(w:SC ι) C M a Z X:=w.zq a*(jv C M Z-jv C M X)
structure SC.BF(w:SC ι)(C:ι->Pu)(M:ι->AF)(F:R0->R0)(a:R0)(Z X:ι->C0):Prop where
 center:w.AR C M X F
 rH:w.AR C M Z F
 co:w.mK C M a Z=w.mK C M a X
lemma SC.BF.px(h:w.BF C M F a Z X):w.px C a Z=w.px C a X:=funext λi=>cA Pf (cF h.co i)
lemma SC.BF.u(h:w.BF C M F a Z X):w.O (ju C M Z-ju C M X) (-a)/\w.O (jv C M Z-jv C M X) (-a):=⟨Oj (by rw[bb,ju,lj,lj];exact Br (Eo λi=>cA Pf (cF h.px i))) (by rw[Dt,ju,LJ,LJ];exact Br (Eo λi=>cA Pf (cA Ps (cF h.co i)))),Oj (by rw[bb,jv,lj,lj];exact Br (Eo λi=>cA Ps (cF h.px i))) (by rw[Dt,jv,LJ,LJ];exact Br (Eo λi=>cA Ps (cA Ps (cF h.co i))))⟩
lemma ABS(v:SC κ) p(x:ι->α):(v.o0 (x∘p)).o0 p=v.o0 p:=SC.eqb rfl (by ext;simp[SC.M1,Oe];grind) rfl rfl
lemma SC.BF.sX(h:w.BF C M F a Z X)(e:(w.o0 x).Dy X)(u:(w.o0 x).Lo Z 1 (-F a))(A:0<a)(f:α->γ):(w.o0 (f∘x)).SX x (w.zu C M a Z X) (w.zv C M a Z X) (F 1/2) a:=by refine⟨Hp (h.center.wL.pos 1 oP),A,((w.zr a).mul h.u.1).mo (by linarith),((w.zr a).mul h.u.2).mo (by linarith),λb B _=>?_⟩;rw[ABS];have H:=(h.rH.wL.hi.a4 (h.rH.wL.s3 (a+b) (an A.le B.le)).lo (h.rH.wL.pN.px _ _)).C6 (rR w x _);rw[oj] at H;have o:=u.yv H;rw[sS,zs,show-F a- -F (a+b)=F 1/2*b+F 1/2*b by rw[h.rH.wL.l8 A.le,h.rH.wL.l8 (an A.le B.le)];ring] at o;refine o.uz ?_;simp;have o:=((zB _ a b (cu C Z) (cu C X) ((h.center.wL.pN.du X).mj e)).S8 _).p0 ((zB _ a b (cv C Z) (cv C X) ((h.center.wL.pN.dv X).mj e)).C8 (w.c0 b (bC (w.zq a)*(cu C Z-cu C X))));simp[SC.zq,lj] at o;exact o
structure SC.RJ(w:SC ι)(C:ι->Pu)(M:ι->AF)(F:R0->R0)(x:ι->α)(X Y Z W T:ι->C0):Prop where
 xy:w.Du C M X Y F
 xz:w.Du C M X Z F
 xw:w.Du C M X W F
 xt:w.Du C M X T F
 dx:(w.o0 x).Kj X
 dy:(w.o0 x).Dy Y
 dz:(w.o0 x).Dy Z
 dw:(w.o0 x).Dy W
 rH:(w.o0 x).Lo T 1 0
lemma SC.BF.Xc(h:w.BF C M F a T X)(D:1/2=a)(H:(w.o0 x).Dy X)(n:(w.o0 x).Dy Y)(u:(w.o0 x).Lo T 1 (-F a))(e:w.Du C M X Y F):(w.o0 x).Lh (w.zu C M a T X) (w.zv C M a T X) (js C M X Y) (F 1/2) a:=have E:w.Du C M T Y F:=⟨h.rH,e.r,by
 have K:=(e.r.wL.f4.C2 (e.e3.O7.s3 _ (by linarith)).lo).C2 (u.uT (n.p0 ((h.center.wL.pN.c6 _ _).mj H)));grind[K.uz ((jU.p0 ((h.px▸h.rH.wL.pN.px a T).S8 _)).p0 jL)]⟩;⟨e.c4 H n,λb B o=>by have p:=((show(w.o0 (jn Y (w.px C a T))).Hi (w.ob (a+b) (jd C M T Y)) 0 (F b/2) by rw[SC.ob,jV,jY];have n:0<=a:=(by linarith);let v:=(E.p6.V7 (an n B.le) (by linarith)).hi.a4 (E.e3.Ki n).lo ((Hf _ _ (La B.le)).S8 _);rw[E.e3.add n B.le,Ad,As] at v;exact v.C6 (E.e3.bY n).ofv)).uT (n.p0 (by rw[h.px];exact(e.ll.wL.pN.c6 _ _).mj H));rw[e.ll.wL.l8 B.le,mul_div_right_comm] at p;have V:=(e.ll.dv.mj H).op (e.r.dv.mj n) (·-·);refine p.uz (SC.CV.r8 ⟨V,e.ll.ov.sub e.r.ov⟩ e.iv ?_);refine(SC.O.ob ?_).o0 _|>.t (((zI w _ a b).o0 _).t (dB jF (SC.Hi.o0 ((((e.ll.du.mj H).op (e.r.du.mj n) (·-·)).op V (·*·))|>.ob (a+b)).s3.hi _)));apply(((w.zr a).mul (h.u.1.mul h.u.2)).neg.mo (by linarith)).c1;filter_upwards[e.iv.jM] with i P;simp[SC.zu,SC.zv] at P⊢;linear_combination-(w.zq a i*(ju C M X i-ju C M Y i)*(jv C M T i-jv C M X i))*P⟩
lemma SC.L0.mK(e:v.L0 w p):v.mK (C∘p) (M∘p) a (X∘p)=w.mK C M a X∘p:=by unfold SC.mK;rw[e.px,show v.V4 (M∘p) a (X∘p)=w.V4 M a X∘p from e.p0 a (fu M X) (fv M X)];rfl
lemma SC.Th.d2(h:w.Th C X Y Z F) M:w.I (bC (js C M X Y-js C M X Z)) 0:=by rw[bb,jb,jb];exact h.Tr
lemma SC.RJ.pn(s:w.RJ C M F x X Y Z W T)(e:w.Du C M X V F)(d:(w.o0 x).Dy V):w.Th C X V T F:=⟨e.e3,s.xt.r.wL,s.rH.uT (s.dx.dep.p0 d)⟩
abbrev rtt C M (X Y Z W T:ι->C0):=rJ (js C M X Y) (js C M X Z) (js C M X W) (js C M X T)
abbrev SC.RJ.ws(s:w.RJ C M F x X Y Z W T)(H:w.Th C X Y Z F)(n:w.Th C X Y W F)(o:w.Th C X Z W F):=show(w.o0 x).WS T _ _ _ _ (F 1/2) (1/2) by
 refine⟨Hp (s.xy.ll.wL.pos 1 oP),by norm_num,⟨s.rH,s.xt.r.wL.hi.o0 _⟩,⟨⟨s.xy.c4 s.dx.dep s.dy,s.xz.c4 s.dx.dep s.dz,s.xw.c4 s.dx.dep s.dw,H.sw.r4.d2 M,o.d2 M,n.sw.r4.d2 M⟩,(let a:=s.xt;(a.ll.ou.sub a.r.ou).t3 ((a.ll.ov.sub a.r.ov).ji a.iv)),(s.pn s.xy s.dy).sw.r4.d2 M,(s.pn s.xz s.dz).d2 M,(s.pn s.xw s.dw).d2 M⟩,?_,λa A _=>let b:=s.xt;by rw[jb,show F 1/2*a=F 1*a/2 by ring,<-b.ll.wL.l8 A.le];have o:=((b.e3.rys a).t (((b.ll.wL.pN.px a X).S8 T).p0 ((b.ll.wL.pN.px a T).C8 X))).To;have H:=(b.r.wL.hi.o0 X).a4 (b.e3.l7 A.le) o;rw[<-oj,zs] at H;have n:=H.C6 ((s.dx.dep.rk.S8 (w.RY C a X T)).p0 jU);rw[oj] at n;simpa using s.rH.yv n,?_⟩
 ·rw[<-oj];exact(s.xt.c4 (by rw[oj];exact s.dx.dep.o0 T) ((va w _).map Ps)).f2
 intro κ v p gl;generalize e:(1/2:R0)=a;have A:0<a:=by linarith
 obtain⟨r,S,rfl⟩:∃r:SC κ,r.L0 w p/\v=r.o0 (x∘p):=by let I (i:κ):=((w.b4 (p i)).biUnion λk=>if h:∃j,p j=k then v.b4 (ch h) else ∅).filter λj=>w.b4 (p i)=w.b4 (p j);have H (i j):j∈I i↔w.b4 (p i)=w.b4 (p j):=⟨λh=>(Fm.1 h).2,λh=>Fm.2 ⟨Fb.2 ⟨p j,(w.M1 _ _).2 h,by simp[v.M1,gl.F4];grind[CL]⟩,h⟩⟩;have B (i j):I i=I j↔w.b4 (p i)=w.b4 (p j):=⟨λh=>(H _ _).1 (h▸(H j j).2 rfl:j∈I i),by grind⟩;let r:SC κ:=⟨v.U,I,λi j=>(H i j).t (B i j).symm,v.n,v.L,λ{i j} e=>by rw[gl.n,gl.n];exact w.cn ((B i j).1 e),λ{i j} e=>by rw[gl.L,gl.L];exact w.cl ((B i j).1 e),v.np,v.lp⟩;have f:r.L0 w p:=⟨gl.l5,B,gl.n,gl.L⟩;refine⟨r,f,SC.eqb rfl ?_ rfl rfl⟩;ext i j;simp[v.M1,(r.o0 _).M1,f.F4,gl.F4]
 let b:=s.xy.ll;let⟨τ,l,u,q,y,B,L⟩:=dR ((show(w.o0 (w.mK C M a X)).Lo X 1 (-F a) by simpa using b.wL.f4.HI ((b.wL.s3 a A.le).hi.a6 (by let⟨κ,v,p,q,gl,n,_⟩:=b.wL.Zo;have T:=((b.l0 gl.ll).p6 (b.cpy gl) n.f4).smt A.le (by linarith);erw[gl.ll.px,gl.ll.p0 a (fu M X) (fv M X)] at T;exact SC.Hi.d6 T (gl.ll.o0 _)):w.Hi (w.mK C M a X) 0 (F a))).l0 (S.o0 _));have hc:l.pE w (p∘u) (p∘q):=⟨S.comp y.ll,S.comp y.r,λi=>(S.F4 _ _).1 (y.a2 i)⟩;have hf:l.BF _ _ F a _ _:=⟨b.l0 hc.ll,b.cpy hc,by rw[hc.ll.mK,b.wL.pN.f2.eq hc,b.f2.eq hc,hc.r.mK];exact B.symm⟩;let B:=x∘p∘u;have n:=hc.ll;have dx:=s.dx.dep.l0 (n.o0 x);have D:=(va l u).map (x∘p);have G{V}(d:(w.o0 x).Dy V)(E:w.Du C M X V F):=hf.Xc e dx (d.l0 (n.o0 x)) (L.uT D) (E.l0 n);refine⟨τ,l.o0 B,u,_,_,y.ll.o0 (x∘p),hf.sX (dx.mj D) L A (x∘p),G s.dy s.xy,G s.dz s.xz,G s.dw s.xw,λ{q} hq=>?_⟩;have H i:=(Oe.1 (hq.a2 i)).1;have hu:l.pE w (p∘u) (q∘u):=⟨n,(show r.L0 w q from⟨hq.r.l5,λi j=>by rw[S.F4,H i,H j],λi=>(S.n i).t (w.cn (H i)),λi=>(S.L i).t (w.cl (H i))⟩).comp y.ll,λ_=>H _⟩;have K:X∘(p∘u)=X∘(q∘u):=funext λi=>s.dx (hq.a2 (u i));rw[s.xt.ll.wL.pN.f2.eq hu,s.xt.ll.f2.eq hu,K] at hf⊢;exact(ABS l u (x∘p))▸hf.Xc e (K▸dx.mj D) ((va l u).map (T∘q)) L (s.xt.l0 hu.r)
lemma SC.RJ.rsl(s:w.RJ C M F x X Y Z W T)(H:w.Th C X Y Z F)(n:w.Th C X Y W F)(o:w.Th C X Z W F):1<=F 1/2/\w.S0 (d4 (rtt C M X Y Z W T)):=(s.ws H n o).fan
abbrev f9(X Y Z W:ι->C0):=Wv.jn (Wv.jn (Wv.jn X Y) Z) W
structure SC.Qr(w:SC ι)(C:ι->Pu)(M:ι->AF)(F:R0->R0)(X Y Z W:ι->C0):Prop where
 o2:w.AR C M X F
 T4:w.AR C M Y F
 T7:w.AR C M Z F
 yW:w.AR C M W F
 f4:w.Lo (f9 X Y Z W) 4 0
structure SC.Qt(w:SC ι)(C:ι->Pu)(M:ι->AF)(F:R0->R0)(X Y Z W T:ι->C0):Prop where
 f0:w.Qr C M F X Y Z W
 E3:w.AR C M T F
 rH:(w.o0 (f9 X Y Z W)).Lo T 1 0
lemma SC.Qr.m5(h:w.Qr C M F X Y Z W):w.Qr C M F X Z Y W:=⟨h.o2,h.T7,h.T4,h.yW,h.f4.g1 (DO _ _ λe=>cA (λu=>(((u.1.1.1,u.1.2),u.1.1.2),u.2)) (Oe.1 e).2)⟩
lemma SC.Qr.f1(h:w.Qr C M F X Y Z W):w.Qr C M F X Y W Z:=⟨h.o2,h.T4,h.yW,h.T7,h.f4.g1 (DO _ _ λe=>cA (λu=>((u.1.1,u.2),u.1.2)) (Oe.1 e).2)⟩
lemma SC.Qr.l0(h:w.Qr C M F X Y Z W)(gl:v.L0 w p):v.Qr (C∘p) (M∘p) F (X∘p) (Y∘p) (Z∘p) (W∘p):=⟨h.o2.l0 gl,h.T4.l0 gl,h.T7.l0 gl,h.yW.l0 gl,h.f4.l0 gl⟩
abbrev SC.Qr.TRI(h:w.Qr C M F X Y Z W):=show w.Lo _ 3 0 by let H:=(h.f4.sw.RZ h.yW.wL.hi).F5;norm_num at H;exact H
lemma SC.Qr.p0(h:w.Qr C M F X Y Z W):w.Du C M X Y F:=by have H:=(h.TRI.sw.RZ h.T7.wL.hi).F5;norm_num at H;exact⟨h.o2,h.T4,H⟩
lemma SC.Qr.AE(h:w.Qr C M F X Y Z W):w.Th C X Y Z F:=by let H:=h.TRI.RZ (h.o2.wL.hi.p0 h.T4.wL.hi);norm_num at H;exact⟨h.p0.e3,h.T7.wL,H⟩
abbrev SC.Qt.rQ(h:w.Qt C M F X Y Z W T):=show w.RJ C M F _ X Y Z W T by let t:=h.f0.o2.wL.f4.C2 (h.rH.C6 (Sf w (f9 X Y Z W)).fst.fst.fst);norm_num at t;refine⟨h.f0.p0,h.f0.m5.p0,h.f0.f1.m5.p0,⟨h.f0.o2,h.E3,t⟩,λ_ _ e=>cA (λu=>u.1.1.1) (Oe.1 e).2,(va w _).map (Ps∘Pf∘Pf),(va w _).map (Ps∘Pf),(va w _).map Ps,h.rH⟩
abbrev SC.Qt.rh(h:w.Qt C M F X Y Z W T):=h.rQ.rsl h.f0.AE h.f0.f1.AE h.f0.m5.f1.AE
end
end
end
section
variable{ι I α β γ τ:Type}{w:SC ι}{v:SC I}{x:ι->α}{z:ι->γ}{i j:ι}{s t:Set ι}{d a e b r c:R0}
variable{p q:I->ι}{X Y:ι->C0}{g h l m:ι->C0}{F:R0->R0}{C:ι->Pu}
section
variable{A S:ι->F0 C0}{U V:ι->F0 α}
def SC.Ae(w:SC ι)(U:ι->F0 α) d a:=∀r<a,∀ᶠ i in w.F,w.aJ d r i<=#(U i)
abbrev SC.WM(w:SC ι)(U:ι->F0 α):=w.Ae U 1 0
abbrev SC.Ae.Pck(h:w.Ae U d a):=smp h
abbrev SC.Ae.p0(h:w.Ae U d a){V:ι->F0 β}(e:w.Ae V b c):=show w.Ae _ (d+b) (a+c) by intro r H;let t:=(a+c-r)/2;filter_upwards[h (a-t) (by grind),e (c-t) (by grind)] with i T J;rw[(by grind:r=a-t+(c-t)),Ym,FC,nc];exact mL T J (ay ..).le (by simp)
lemma SC.Lo.r0(h:w.Lo x d a)(D:∀ᶠ i in w.F,x i∈U i)(H:w.Dy U):w.Ae U d a:=λr o=>let⟨s,T,g⟩:=H;by filter_upwards[T,h _ o _ (iM T D)] with i t n;exact n.t (nC.2 (Fc λu S=>by obtain⟨j,⟨H,J⟩,rfl⟩:=MB.1 S;grind))
structure SC.GS(w:SC ι)(C:ι->Pu)(S:ι->F0 C0)(F:R0->R0):Prop where
 s3:w.WM S
 sub:∀ᶠ i in w.F,S i⊆(C i).points
 l5:∀{I:Type}{v:SC I}{p:I->ι}{T:I->C0},v.L0 w p->(∀i,T i∈S (p i))->(v.o0 p).Lo T 1 0->(v.o0 p).Wd (C∘p) T F
lemma SC.PK.map{T:I->F0 ι}(h:v.PK w p T)(X:ι->C0)(e:w.Wd C X F):v.GS (C∘p) (λi=>(T i).image X) F:=by refine⟨h.m9 _ e.f4,(h.h4 _ e.Lv).m λi t x K=>by obtain⟨j,J,rfl⟩:=Fi.1 K;rw[Fa,e.pN.f2 ((w.M1 _ _).1 (h.sJ _ J))];exact t J,?_⟩;intro τ l u Y D O L;choose q o n using λi=>Fi.1 (O i);obtain rfl:X∘q=Y:=funext n;have H:=h.p5 D;have gl:=H.iZa o;rw[uN,e.pN.f2.eq ⟨H.l0,gl,λi=>(w.M1 _ _).1 (H.sJ i (o i))⟩];exact(e.l0 gl).o0 L
lemma SC.Wd.shl(h:w.Wd C X F)(n:w.Kj A)(o:∀ᶠ i in w.F,X i∈A i){T:I->F0 ι}(g:v.PK w p T):v.WM λi=>(T i).image X∩A (p i):=let b:=((g.h4 _ o).m λi t z H=>fi.2 ⟨H,by obtain⟨j,J,rfl⟩:=Fi.1 H;rw[n ((w.M1 ..).1 (g.sJ i J))];exact t J⟩);λr o=>(b.and (((g.map X h).s3) r o)).m λi p=>p.2.t (nC.2 (Fc p.1))
end
end
section
variable{ι κ α β γ τ:Type}{w:SC ι}{v:SC κ}{x:ι->α}{y:ι->β}{z:ι->γ}{i j k:ι}{s t:Set ι}{d a e b r c:R0}
variable{p q:κ->ι}{X Y Z W:ι->C0}{f g h k l m:ι->C0}{F G:R0->R0}{C:ι->Pu}
variable{A B S:ι->F0 C0}{U V:ι->F0 α}
open Sw Sw.oo
variable{P:ι->F0 C0}{T:ι->C0}
lemma rX(w:SC ι) x(f:α->β):(w.o0 x).Dy (f∘x):=DO _ _ λe=>cA f (Oe.1 e).2
section
variable{u:τ->κ}
section
variable{J:ι->Pu}
section
def iB(C:Pu)(S:F0 C0)(r:R0):=∀x∈S,∀y∈S,‖C.u x-C.u y‖<=r/\‖C.v x-C.v y‖<=r
def SC.QC(w:SC ι)(C:ι->Pu)(S:ι->F0 C0)(a:R0):=∀ᶠ i in w.F,∀U⊆S i,iB (C i) U (w.R (-1) i)->(#U:R0)<w.aJ 1 (-a) i
structure SC.DT(w:SC ι)(C:ι->Pu)(A B:ι->F0 C0):Prop where
 MK:w.Mk (YP C)
 g0:∀ᶠ i in w.F,(C i).oC
 ll:w.WM A
 right:w.WM B
 sub:∀ᶠ i in w.F,A i∪B i⊆(C i).points
 bound:∀ᶠ i in w.F,∀z∈A i∪B i,‖(C i).u z‖<=4/\‖(C i).v z‖<=4
 apr:∀ᶠ i in w.F,∀x∈A i,∀y∈B i,1/4<=‖(C i).u x-(C i).u y‖/\1/4<=‖(C i).v x-(C i).v y‖
lemma oK(f:ι->α):(v.o0 p).Kj (f∘p):=λ_ _ g=>cA f (Oe.1 g).2
lemma Ifx(h:∀ᶠ i in w.F,1/4<=‖f i‖):w.I f 0:=(sW w f).rl λe=>by let⟨_,T,J⟩:=(h.and (e.lt (b:=1/4) (by simp))).exists;grind
lemma SC.DT.S3(s:w.DT C A B)(e:w.QC C A a)(O:0<a):∃Q,∃v:SC Q,∃p X F,v.L0 w p/\(v.o0 p).Wd (C∘p) X F/\∃U,(U=A\/U=B)/\∀i,X i∈U (p i):=by
 have o:=s.ll.p0 s.right;norm_num at o;let⟨_,v,p,q,h,K,L⟩:=o.Pck;let X:=Pf∘q;let Y:=Ps∘q;let H j:=(Fp.1 (K j)).1;let n j:=(Fp.1 (K j)).2;let J:=h.l5.e s.sub;let D:=h.l5.e s.bound;let c:=SC.PH.mk ((s.MK.l0 h).o0 p) (oK C) (h.l5.e s.g0);have R{Z}(m:∀i,Z i∈A (p i)∪B (p i))(L:(v.o0 p).Lo Z 1 0):∃F,(v.o0 p).Pp (C∘p) Z F:=by have u:=Of (D.m λi g=>(g _ (m i)).1);have y:=Of (D.m λi g=>(g _ (m i)).2);choose! F hf using λa (H:0<=a)=>(UW (w:=v.o0 p) u y H).s3;exact⟨F,c,J.m λi b=>b (m i),L,u,y,hf⟩
 let f:=SC.eH.mk c.MK (J.m λi b=>b (Fu _ (H i))) (J.m λi b=>b (Fr _ (n i))) L;let⟨F,u⟩:=R (Fu _<|H ·) f.p3.lo;let⟨G,y⟩:=R (Fr _<|n ·) f.swap.p3.lo;let P:=(h.l5.e s.apr).m λi g=>g _ (H i) _ (n i);have:a<=F 2:=by
  have D:=u.f4.HI (u.s3 2 (by norm_num)).hi;rw[sZ,zs]at D;let⟨_,V,t,r,b,o,O⟩:=dR D;have T:=b.p9 o;let L i:=(A (p i)).filter λx=>‖(C (p i)).u x-(C (p i)).u (X i)‖<=v.R (-3/2) i/\‖(C (p i)).v x-(C (p i)).v (X i)‖<=v.R (-3/2) i;have m:(-2:R0)< -3/2:=by norm_num
  have o:(V.o0 t).Ae (L∘t) 1 (-F 2):=by refine O.r0 ?_ (rX _ _ _);filter_upwards[b.right.l5.e (Eo H),T.1.f1 _ m,T.2.f1 _ m]with i j k l;have H:C (p (r i))=C (p (t i)):=cF (u.pN.f2.eq b).s i;have n:A (p (r i))=A (p (t i)):=cF ((oK A).eq b).s i;simp[cu,cv,H,n,b.ll.R]at j k l;exact Fm.2 ⟨j,k,l⟩
  by_contra! J;let⟨i,j,K,f⟩:=((o _ (neg_lt_neg J)).and ((b.ll.l5.e ((h.l5.e e).m λi H=>by simpa only[h.R,h.aJ]:v.QC (C∘p) (A∘p) a)).and (b.ll.l5.e (v.S5 0 (by norm_num:(-3:R0)/2< -1) 2)))).exists;erw[b.ll.aJ]at j;exact(K _ (Ff _ _) (let c:=C (p (t i));let d:=X (t i);by
   intro x H y n;let⟨s,k⟩:=(Fm.1 H).2;let⟨l,L⟩:=(Fm.1 n).2;simp only[SC.R,Fa]at*
   constructor<;>linarith[na (c.u x) (c.u d) (c.u y),nS (c.u d) (c.u y),na (c.v x) (c.v d) (c.v y),nS (c.v d) (c.v y)])).ng j
 exact((SC.oU.mk u y L).S3 (Ifx (P.m λ_ g=>g.1)) (Ifx (P.m λ_ g=>g.2)) zero_le_two (O.te this)).elim (λW=>⟨_,v,p,X,F,h,W,A,.inl rfl,H⟩) λW=>⟨_,v,p,Y,G,h,W,B,.inr rfl,n⟩
end
end
end
end
end Wv
end
section
namespace RD
variable{α β:Type*}{k:N0}
lemma lK[DecidableEq β]{A}{B}(f:α->β)(t:∀a∈A,f a∈B)(F:∀b∈B,#(A.filter λa=>f a=b)<=k):#A<=#B*k:=let h:=Fs F;by rwa[Fe,FO t,FN,sm]at h
end RD
namespace Lb
open Sw Sw.oo SK
open DG (eX eu Gn)
variable{X Y:F0 C0}{D:F0 R0}{C n r m k J B:N0}{E L U W:F0 P1}{i j:P1}
section
variable{T:N0}{M d R p q:N0}
variable{α β γ:Type*}[DecidableEq α][DecidableEq β]{a:C0->α}{b:C0->β}{P:F0 C0}{Q:R0->γ}
structure F6(X:F0 C0)(a:C0->α)(T M:N0):Prop where
 range:#(X.image a)<=M
 XH:∀z,M*#(X.filter (λx=>a x=z))<=T*#X
lemma F6.Wz(A:F6 X a T M)(h:#X<=n):M*#(sJ X a)<=T*n^2:=by rw[sJ,fF,fP,fm];exact(Fs (g:=λ_=>T*#X) λx _=>by rw[<-fF];simpa[Ec]using A.XH (a x)).trans (by simp;nlinarith[Nm T (NM h h)])
def R5(a:C0->α)(b:C0->β) i:=((a i.1,b i.2),s0 i)
def F3(E:F0 P1)(a:C0->α)(b:C0->β)(Q:R0->γ):=∀i∈E,∀j∈E,a i.1=a j.1->b i.2=b j.2->Q (s0 i)=Q (s0 j)
section
variable{A H:N0}
def LC n T C B M:=16*T^6*Nq M*C*(195238656*T^2*(B+12*gS M+gS (gS n))+B)
lemma VB(hp:SP P D n C)(h:SJ P n B)(K:F6 X a T A)(V:F6 Y b T H)(hx:X⊆P)(hy:Y⊆P)(s:0<A)(u:0<H)(G:30*(A*H)^13<=n)(I:0<T)(he:E⊆P.offDiag)(hs:E⊆X×ˢ Y)(hf:F3 E a b Q)(hu:∀i∈E,k*#(D.filter (λz=>Q z=Q (s0 i)))<=#D)(Z:n^2<=2*T^3*#E):k<=LC n T C B (max A H):=by
 let M:=max A H;let R:=Nq M;have w:0<R:=sP.2 (s.te (lM ..));have y:R<=n:=(Nat.sqrt_le_self _).t ((mX (Nr _ u) (Nt _ s)).t ((NS (by decide:13≠0) _).t (by omega)));let⟨m,J,c⟩:=h _ (nP s u) G;let S:=RR E (R5 a b);let L:=E.image (R5 a b);have v t (g:t∈S):a1 P t/\t.1∈sJ X a/\t.2∈sJ Y b:=by obtain⟨⟨i,j⟩,T,rfl⟩:=Fi.1 g;let⟨h,(e:R5 a b i=R5 a b j)⟩:=Fm.1 T;let⟨S,f⟩:=Fp.1 h;simp[R5]at e;exact⟨AI (he S) (he f) e.2,by simp[sJ,Ek,e,Fp.1 (hs S),Fp.1 (hs f)]⟩
 have d:R*min A H*#S<=(195238656*T^2*gS J+B)*n^3:=by
  have p:=K.Wz ((Fc hx).t hp.basic.s3.le);have q:=V.Wz ((Fc hy).t hp.basic.s3.le);rcases Lt H A with e|e
  ·rw[mQ e];exact Jb c u e w ((nQ M).t (mE e).le) y I p q (λt I=>(v _ I).1) λt I=>.inl (v _ I).2
  rw[mq e];rw[mC]at c;exact Jb c s e w ((nQ M).t (Me e).le) y I q p (λt I=>(v _ I).1) λt I=>.inr (v _ I).2
 have g:k*#L<=#(X.image a)*#(Y.image b)*#D:=by rw[FQ Pf,fm,<-FC];refine(Fs (g:=λ_=>#D) λu U=>?_).t (by rw[FN,sm];exact Nl _ (Fc λu U=>by obtain⟨_,c,rfl⟩:=Fi.1 U;obtain⟨i,o,rfl⟩:=Fi.1 c;let⟨x,y⟩:=Fp.1 (hs o);exact Fp.2 ⟨FM _ x,FM _ y⟩));obtain⟨_,c,rfl⟩:=Fi.1 U;obtain⟨i,o,rfl⟩:=Fi.1 c;refine lT (Nm _ (Fl Ps (λt c=>?_) λs hs t c e=>Pe ((Fm.1 hs).2.t (Fm.1 c).2.s) e)) (hu i o);let⟨c,f⟩:=Fm.1 c;obtain⟨j,l,rfl⟩:=Fi.1 c;let⟨p,q⟩:=Prod.mk.inj f;exact Fm.2 ⟨hp.basic.c5 _ (Fo.1 (he l)).1 _ (Fo.1 (he l)).2.1,hf j l i o p q⟩
 have:gS (A*H)<=gS (M*M):=tS (NH (NM (lM ..) (lr ..)));have:=Lu M M;have:=c.uo;have:M<=4*R^2:=by nlinarith[tq M,Np (show R+1<=2*R by omega) 2]
 apply NO _ (nP (nP w (lI s u)) (pP (pP (w.te y) 2) 2));unfold LC;linarith[Nm (k*(R*min A H)) (Np Z 2),Nm (4*T^6*k*(R*min A H)) (CLL E (R5 a b)),Nm (4*T^6) (NM (g.t (NM (NM K.range V.range) hp.s6)) d),Nm (4*T^6*C*n^4) (NM ((max_mul_min A H).ge.t (Nl _ this)) (show 195238656*T^2*gS J+B<=195238656*T^2*(B+12*gS M+gS (gS n))+B by gcongr;omega))]
def rF(P:F0 P1) D(Q:R0->γ) k:=P.filter λi=>k*#(D.filter (λz=>Q z=Q (s0 i)))<=#D
lemma Hu(F:SP P D n C)(h:SJ P n B)(G:F6 X a T A)(K:F6 Y b T H)(x:X⊆P)(o:Y⊆P)(s:0<A)(u:0<H)(v:30*(A*H)^13<=n)(I:0<T)(hn:2*T^3<=n)(w:n<=T*#X)(z:n<=T*#Y)(hf:F3 (X×ˢ Y) a b Q)(V:LC n T C B (max A H)<k):T*#(rF (X×ˢ Y) D Q k)<#X*#Y:=by by_contra! y;have t:rF (X×ˢ Y) D Q k∩P.offDiag⊆X×ˢ Y:=FL.t (Ff ..);have:#(rF (X×ˢ Y) D Q k \ P.offDiag)<=n:=(Fc (t:=P.diag) λi g=>let⟨a,b⟩:=tD.1 g;let⟨c,d⟩:=Fp.1 (Fm.1 a).1;Finset.mem_diag.2 ⟨x c,by_contra λe=>b (Fo.2 ⟨x c,o d,e⟩)⟩).t (by rw[diag_card,F.basic.s3]);exact V.ng (VB F h G K x o s u v I fR t (λi g j c=>hf i (t g) j (t c)) (λi g=>by simp_all[rF]) (by nlinarith[NM w z,Nm (T^2) y,Nl n hn,ca (rF (X×ˢ Y) D Q k) P.offDiag]))
def ER(E:F0 P1)(Q:R0->γ) k:=E.filter λi=>k*#(E.filter (λj=>Q (s0 j)=Q (s0 i)))<=#E
lemma kW(D:F0 α)(f:α->β)(I:F0 β)(h:∀u∈I,#D<k*#(D.filter λz=>f z=u)):#I<=k:=NO (((card_nsmul_le_sum _ _ _ h).trans (by rw[<-fm,Fe _ _ f];exact Nm _ (FF ..))).trans (Nm _ (Nat.le_succ _))) (by omega)
lemma Eb(p:SP P D n C)(h:SJ P n B)(g:F6 X a T A)(l:F6 Y b T H)(s:X⊆P)(u:Y⊆P)(c:0<A)(e:0<H)(f:30*(A*H)^13<=n)(v:0<T)(o:2*(2*T)^3<=n)(x:n<=T*#X)(y:n<=T*#Y)(F:F3 (X×ˢ Y) a b Q)(K:LC n (2*T) C B (max A H)<k):T*#(ER (X×ˢ Y) Q (k*(2*T)))<#X*#Y:=by
 have w:=Hu p h ⟨g.1,λz=>by linarith[g.2 z]⟩ ⟨l.1,λz=>by linarith[l.2 z]⟩ s u c e f (by omega) o (x.t (Nl _ (by omega))) (y.t (Nl _ (by omega))) F K;rw[<-FC] at w⊢;generalize X×ˢ Y=E at w⊢;let Z:=ER E Q (k*(2*T)) \ rF E D Q k;have:k*(2*T*#Z)<=k*#E:=by rw[FQ (λi=>Q (s0 i)) Z,<-ma,fm];refine(Fs (g:=λ_=>#E) λu L=>?_).t (by simpa using Nl #E (kW D Q _ λu L=>by obtain⟨i,hi,rfl⟩:=Fi.1 L;exact nE.1 λq=>(tD.1 hi).2 (Fm.2 ⟨(Fm.1 (tD.1 hi).1).1,q⟩)));obtain⟨i,hi,rfl⟩:=Fi.1 L;exact(Nm _ (Fc (t:=E.filter λj=>Q (s0 j)=Q (s0 i)) λj f=>Fm.2 ⟨(Fm.1 (tD.1 (Fm.1 f).1).1).1,(Fm.1 f).2⟩)).t (Fm.1 (tD.1 hi).1).2
 linarith[Nm (2*T) (fA (s:=ER E Q (k*(2*T))) (t:=rF E D Q k)),No this ((Nz _).tl K)]
end
end
section
variable{G:Type*}[AddCommGroup G]{a b:C0->G}{φ:R0->G}{T:N0}
def zT(X:F0 C0)(a:C0->G) z:=#(X.filter λx=>a x=z)
def T3(X:F0 C0)(a:C0->G) r:=X.filter λx=>zT X a (a x)<=#X/r^2
def d2(a:C0->G)(i:P1):=a i.1-a i.2
def b6 X a r(z:G):=((T3 X a r)×ˢ (T3 X a r)).filter λi=>d2 a i=z
lemma OX X a r (I:F0 G):∑z∈I,#(b6 X a r z)<=#X^2:=(Fe _ I (d2 a)).le.t ((FF ..).t (by rw[FC,sq];exact NM (FF ..) (FF ..)))
lemma BO(p:SP X D n C)(h:Bg X n r B m J)(H:0<r) a(z:G):#(b6 X a r z)<=m^2:=by
 refine lT (cY (k:=#X/r^2) (T:=X) Pf (λi hi=>by simp_all[b6,T3]) λx _=>?_) ?_
 ·rcases((b6 X a r z).filter λi=>i.1=x).eN with y|⟨j,c⟩
  ·simp[y]
  exact(Fl Ps (λi hi=>by grind[d2,b6,T3]) λi hi j c h=>by grind).t (Fm.1 (Fp.1 (Fm.1 (Fm.1 c).1).1).2).2
 rw[p.basic.s3];exact No (by grind[Nm n (Nv n (r^2)),Np h.L6 2]) (pP H 2)
structure gM(C B T n:N0):Prop where
 bF:1000000<=T
 c4:C<=T
 err:B<=T
 log:gS (gS n)<=T
 wN:30*(T^6)^13<=n
lemma gM.pos(h:gM C B T n):0<T:=lO (by simp) h.bF
lemma gM.nonempty(h:gM C B T n):0<n:=by grind[pP (pP h.pos 6) 13,h.wN]
def c0(E:F0 P1)(F:P1->G) z:=E.filter λe=>F e=z
lemma pea E (F:P1->G):∃z,∀w,#(c0 E F w)<=#(c0 E F z):=let⟨z,_,Z⟩:=fe (insert 0 (E.image F)) (λw=>#(c0 E F w)) (insert_nonempty ..);⟨z,λw=>by by_cases h:w∈insert 0 (E.image F);exact Z w h;simp_all[c0]⟩
def rq(X:F0 C0)(a:C0->G) r:=(X.image a).filter λz=>#X/r^2<zT X a z
lemma Da{u} E X (a:C0->G)(h:0<r):∃z,#(E.filter λp=>a (u p)∈rq X a r)<=r^2*#(c0 E (a∘u) z):=let⟨z,Z⟩:=pea E (a∘u);⟨z,(cY (a∘u) (λ_ x=>(Fm.1 x).2) λw _=>(Fc λi H=>by simp_all[c0]).t (Z w)).t (Nl _ (NO (((card_nsmul_le_sum _ _ _ λz Z=>(Fm.1 Z).2).t ((Fe _ _ a).le.t (FF ..))).t (au _ (pP h 2)).le) (Nat.succ_pos _)))⟩
lemma wS(l:SP X D n C)(c:0<n)(e:E⊆X.offDiag)(d:n^2<=3*T^13*#E){f:P1->C0}(h:f=Pf\/f=Ps)(heq:∀i∈E,∀j∈E,s0 i=s0 j->a (f i)=a (f j)):∃z,n^2<=27*C*T^26*#(c0 E (a∘f) z):=by
 let⟨z,Z⟩:=pea E (a∘f);have S:#(sJ E s0)<=n*(#(c0 E (a∘f) z)*3):=by rw[<-l.basic.s3];refine cY (λt=>f t.2) (λt g=>?_) λw _=>(cY Pf (λt g=>?_) λq _=>(Fl (λt=>t.2.1+t.2.2-w) (λt g=>?_) λt g u r e=>?_).t (l.pA w (s0 q))).t (Nl _ (Z (a w)));all_goals rcases h with rfl|rfl<;>grind[sJ,s0,nS,c0]
 exact⟨z,No (by grind[Np d 2,Nm (9*T^26) ((qC l e).t (Nm (C*n) S))]) (pP c 2)⟩
def oH(a b:C0->G)(E:F0 P1) n C T:=∃S⊆E,n^2<=27*C*T^26*#S/\∃x y,∀i∈S,a i.1=x/\b i.2=y
lemma aQ(u:SP X D n C)(h:SJ X n B)(t:gM C B T n)(e:E⊆X.offDiag)(l:∀i∈E,a i.1+b i.2=φ (s0 i))(d:n^2<=T*#E):oH a b E n C T:=by
 let S:=E.filter λe=>e∈T3 X a (T^6)×ˢ T3 X b (T^6);have r:=pP t.pos 6;let⟨m,J,o⟩:=h _ r t.wN;have c:#(RR S s0 \ Vl X m J)<=8134944*(2*n^2)*(2*m)*gS J:=by
  refine lT (xv (λz=>b6 X a (T^6) z∪(b6 X b (T^6) z).image Pr) o.vM lR (I:=(X×ˢ X).image (d2 a)) (λz _=>(FU ..).t ((Na (BO u o r a z) (fl.t (BO u o r b z))).t (by nlinarith))) (λt T=>?_) λt T=>?_) (by gcongr;exact(Fs λz _=>(FU ..).t (Na lR fl)).t (by rw[Fd,<-u.basic.s3,tM];exact Na (OX ..) (OX ..)));all_goals obtain⟨⟨u,w⟩,j,rfl⟩:=Fi.1 (tD.1 T).1
  ·exact⟨AI (e (Fm.1 (Fp.1 (Fm.1 j).1).1).1) (e (Fm.1 (Fp.1 (Fm.1 j).1).2).1) (Fm.1 j).2,(tD.1 T).2⟩
  let⟨k,q⟩:=Fm.1 j;let⟨U,W⟩:=Fp.1 k;let⟨U,f⟩:=Fm.1 U;let⟨W,g⟩:=Fm.1 W;exact⟨d2 a (u.1,w.1),FM _ (Fp.2 ⟨(Fo.1 (e U)).1,(Fo.1 (e W)).1⟩),Fu _ (Fm.2 ⟨Fp.2 ⟨(Fp.1 f).1,(Fp.1 g).1⟩,rfl⟩),Fr _ (Fi.2 ⟨(w.2,u.2),Fm.2 ⟨Fp.2 ⟨(Fp.1 g).2,(Fp.1 f).2⟩,sub_eq_sub_iff_add_eq_add.2 ((add_comm ..).t ((l _ U).t ((cA φ q).t (l _ W).s)).s)⟩,rfl⟩)⟩
 have K:#S^2<=C*n*#(RR S s0):=by rw[RR,FI _ kl.injective];exact qC u ((Ff ..).t e)
 have:9*C*(65079552*gS J+B)<T^4:=by linarith[NM t.c4 (by linarith[Lw T (by decide:0<6),(show gS T<=T+1 from tS (Nat.log_le_self 2 T)),t.log,t.err,o.uo,t.pos]:gS J<=74*T),NM t.c4 t.err,Nm (T^2) (Np t.bF 2),Np t.bF 2]
 have L:3*T*#S<n^2:=lN λO=>by linarith[Nm (T^4) (Np O 2),Nm (T^6) K,Nm (C*n*T^6) c,Nm (C*n*T^6) (fA (s:=RR S s0) (t:=Vl X m J)),Nm (C*n) o.DSC,Nm (C*n*32539776*n^2*gS J) o.h0,nO this (pP t.nonempty 4)]
 have:#E<=#S+#(E.filter λe=>a e.1∈rq X a (T^6))+#(E.filter λe=>b e.2∈rq X b (T^6)):=(Fc λq c=>by have:=Fo.1 (e c);simp only[S,T3,rq,Fm,FU,Fp,Fi];grind).t ((FU ..).t (Nd (FU ..) _));by_cases c:n^2<=3*T*#(E.filter λe=>a e.1∈rq X a (T^6))
 ·let⟨x,g⟩:=Da (u:=Pf) E X a r;let⟨y,k⟩:=wS (a:=b) (E:=c0 E (a∘Pf) x) (T:=T) u t.nonempty ((Ff ..).t e) (by linarith[Nm (3*T) g]) (Or.inr rfl) λi g j c H=>by have p:a i.1=x:=(Fm.1 g).2;have q:a j.1=x:=(Fm.1 c).2;have d:=(l _ (Fm.1 g).1).t ((cA φ H).t (l _ (Fm.1 c).1).s);rw[p,q] at d;exact add_left_cancel d
  exact⟨_,(Ff ..).t (Ff ..),k,x,y,λi hi=>⟨(Fm.1 (Fm.1 hi).1).2,(Fm.1 hi).2⟩⟩
 let⟨y,g⟩:=Da (u:=Ps) E X b r;let⟨x,k⟩:=wS (a:=a) (E:=c0 E (b∘Ps) y) (T:=T) u t.nonempty ((Ff ..).t e) (by linarith[Nm T this,Nm (3*T) g]) (Or.inl rfl) λi g j c H=>by have p:b i.2=y:=(Fm.1 g).2;have q:b j.2=y:=(Fm.1 c).2;have d:=(l _ (Fm.1 g).1).t ((cA φ H).t (l _ (Fm.1 c).1).s);rw[p,q] at d;exact add_right_cancel d
 exact⟨_,(Ff ..).t (Ff ..),k,x,y,λi hi=>⟨(Fm.1 hi).2,(Fm.1 (Fm.1 hi).1).2⟩⟩
end
universe u v w
def AB(P:F0 C0) n C B:=∀(T:N0),gM C B T n->∀(G:Type u)[AddCommGroup G](a b:C0->G)(φ:R0->G)(E:F0 P1),E⊆P.offDiag->(∀i∈E,a i.1+b i.2=φ (s0 i))->n^2<=T*#E->oH a b E n C T
def IB P D n C B:=∀(α:Type u)(β:Type v)(γ:Type w)[DecidableEq α][DecidableEq β](X Y:F0 C0)(a:C0->α)(b:C0->β)(π:R0->γ)(A H T:N0),F6 X a T A->F6 Y b T H->X⊆P->Y⊆P->0<A->0<H->30*(A*H)^13<=n->0<T->2*(2*T)^3<=n->n<=T*#X->n<=T*#Y->F3 (X×ˢ Y) a b π->(∀k:N0,LC n T C B (max A H)<k->T*#(rF (X×ˢ Y) D π k)<#X*#Y)/\(∀k:N0,LC n (2*T) C B (max A H)<k->T*#(ER (X×ˢ Y) π (k*(2*T)))<#X*#Y)
end Lb
end
section
namespace Sign
section
open Sw Sw.oo
variable{X Y P:F0 C0}{n C B T M k m:N0}{D:F0 R0}
section
def Ck{α β:Type*}[DecidableEq β](X:F0 α)(v:α->β) M h:=∀z,M*#(X.filter (λx=>v x=z))<=h
section GC
variable{α β:Type*}[DecidableEq β]{A:F0 α}{v:α->β}
lemma Ck.wZ(h:Ck A v M n)(e:n<=m):Ck A v M m:=λz=>(h z).t e
end GC
lemma LN(e:m<=n):gS m<=gS n:=tS (NH e)
variable{H:N0}{t:JT}
section
lemma Qf(p:SP P D n C)(h:Lb.SJ P n B):Lb.IB.{0,0,0} P D n C B:=λα β γ v O X Y a b π A H T f g q s c d e o l x y hf=>⟨λ_=>Lb.Hu p h f g q s c d e o ((Nm 2 (Np (by omega) _)).t l) x y hf,λ_=>Lb.Eb p h f g q s c d e o l x y hf⟩
end
end
variable{s d a:N0}
def step n:=Nq (Nq (Nq (gS n)))
structure Wn(n s:N0):Prop where
 rg:256<=s
 l7:s^8<=gS n
 uw:gS n<=s^9
lemma Ld:fL gS FT FT:=tendsto_atTop.2 λm=>(Fg (2^m)).m λn h=>aF (Nat.le_log_of_pow_le (by decide:1<2) h)
lemma rj:fL Nq FT FT:=tendsto_atTop.2 λm=>(Fg (m*m)).m λn H=>ln λh=>H.not_gt (Nat.sqrt_lt.1 h)
lemma pT:fL step FT FT:=rj.cp (rj.cp (rj.cp Ld))
lemma Hw:∀ᶠ n in FT,Wn n (step n):=by filter_upwards[pT.e (Fg 256)] with n h;let e (k:N0):k+1<=(k.sqrt+1)^2:=tq k;have:gS n+1<=(((step n+1)^2)^2)^2:=(e _).t ((Np (e _) 2).t (Np (Np (e _) 2) 2));exact⟨h,by simpa[<-pM,step] using(Np ((Np (nQ _) 2).t (nQ _)) 2).t (nQ (gS n)),by grind[Np (by omega:step n+1<=2*step n) 8,Nl (step n^8) h]⟩
lemma Wn.pos(h:Wn n s):0<s:=lO (by simp) h.rg
lemma Wn.Zp(h:Wn n s):0<n:=nZ λe=>by have:=h.rg;have:=e▸h.l7;simp[gS] at this;omega
lemma Wn.pow(h:Wn n s)(e:a<s^8):2^a<=n:=(NL (by simp) (nf (e.te h.l7))).t (Nw _ h.Zp.ne')
lemma py d:∀ᶠ s:N0 in FT,s^d<=2^s:=by filter_upwards[(tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num:(1:R0)<2)).e (gt_mem_nhds zo)] with s h;exact_mod_cast((div_lt_one (by simp)).1 h).le
end
end Sign
open scoped Pointwise
namespace RD
section
variable{F:Type*}[Field F]
abbrev Pt F:=F×F
def Q(x:Pt F):F:=x.1*x.2
section
variable{s k n:N0}{x y:Pt F}
section
section
def det(x y:Pt F):F:=x.1*y.2-x.2*y.1
section
def P2(f:N0->N0):=∃d:N0,∀k:N0,2<=k->f k<=k^d
namespace P2
variable{f g:N0->N0}
lemma id:P2 (λk=>k):=⟨1,by simp⟩
lemma c2 c:P2 (λ_=>c):=⟨c,λ_ d=>(Nf (n:=c)).le.trans (Np d _)⟩
lemma mul(F:P2 f)(G:P2 g):P2 (λk=>f k*g k):=let⟨d,F⟩:=F;let⟨e,G⟩:=G;⟨d+e,λk h=>(NM (F k h) (G k h)).t (pa ..).s.le⟩
lemma pow n(u:P2 f):P2 (λk=>(f k)^n):=let⟨d,u⟩:=u;⟨d*n,λk h=>(Np (u k h) _).t (pM ..).s.le⟩
end P2
end
end
end
end
end
end RD
end
section
namespace Ph
open RD (Pt Q det)
open Sign (Ck)
variable{F:Type}[Field F]
section
open Sw Sw.oo
variable{P:F0 C0}{n C T L p:N0}{J:F0 P1}
def TO C T:=27*C*T^26
lemma A6(p:#P=n)(j:J⊆P×ˢ P)(a:n^2<=L*#J)(l:2*L<=n)(b:2*L<=T):(J \ P.diag)⊆P.offDiag/\n^2<=T*#(J \ P.diag):=by
 constructor
 ·grind
 let h:#J<=#(J \ P.diag)+n:=by simpa[p] using fA (s:=J) (t:=P.diag)
 nlinarith
end
section
open WithZero
variable{E:Type}[Field E]
open Sw Sw.oo
variable{X Y P:F0 C0}{n C B T M L H p m:N0}{D:F0 R0}{J:F0 P1}
section
structure cH(E:Type)[Field E] where
 m:C0->Pt E
 L4:R0->E
def cH.Ag(f:cH E)(P:F0 C0):=∀x∈P,∀y∈P,f.L4 (s0 (x,y))=Q (f.m x-f.m y)
end
section
lemma ug{α β}[DecidableEq β]{A:F0 α}{L}(v:α->β)(h:∀t∈L,M*#(A.filter (λx=>v x=t))<=H):M*#(A.filter (λx=>v x∈L))<=#L*H:=by have e:=Fs h;rwa[<-fm,Fe _ _ v,FN,sm] at e
lemma Aj{α β}[DecidableEq β]{A}{L}(v:α->β)(e:∀x∈A,v x∈L)(h:∀t∈L,M*#(A.filter (λx=>v x=t))<=H):M*#A<=#L*H:=by simpa[FO e] using ug v h
lemma bY(a:J⊆X×ˢ Y)(h:∀y∈Y,M*#(X.filter (λx=>(x,y)∈J))<=H):M*#J<=#Y*H:=by
 refine Aj Ps (λi hi=>(Fp.1 (a hi)).2) ?_;intro y c;refine lT (Nm _ (Fl Pf ?_ ?_)) (h _ c)
 ·intro⟨x,z⟩ b;grind
 intro i hi j a e;grind
end
section
variable[Fintype F]
section
section
lemma sy x y:s0 (x,y)=s0 (y,x):=nS ..
end
end
end
section
open Sign (Wn step pT Hw)
variable{b:N0}
lemma Yy(p:SP P D n C)(h:Lb.SJ P n B):Lb.AB.{0} P n C B:=by intro T t G g a b π J e f c;exact Lb.aQ p h t e f c
end
end
end Ph
end
section
open WithZero
namespace SH
open RD (Pt Q det)
open Ph Sw Sw.oo
variable{E F:Type}[Field E][Field F]{f:cH E}{X U V P:F0 C0}{n C B T K M H p m Z W:N0}{D:F0 R0}{J:F0 P1}
section
structure Gr(P:F0 C0)(D:F0 R0)(n C B Z W:N0):Prop where
 uP:SP P D n C
 add:Lb.AB.{0} P n C B
 I3:Lb.IB.{0,0,0} P D n C B
 rg:1000000<=Z
 c4:C<=Z
 uT:B<=Z
 log:gS (gS n)<=Z
 wN:30*((2*W)^6)^13<=n
 sX:Z<=W
lemma ud(h:2<=K){a b}(e:a<b):2*K^a<=K^b:=(Nl _ h).t ((pS K a).ge.t (NL (by omega) e))
lemma p4(h:1<=K){a b}(e:a<=b):K^a<=K^b:=NL h e
lemma gw{a}(e:0<a):K<=K^a:=NS e.ne' K
namespace Gr
variable(h:Gr P D n C B Z W)
include h
lemma card:#P=n:=h.uP.basic.s3
lemma T4:2<=Z:=(by decide:2<=1000000).t h.rg
lemma l6:2*W<=n:=((gw (by decide:0<6)).t (gw (by decide:0<13))).t (lT (Nt _ (by decide:0<30)) h.wN)
lemma oO:W<=n:=by have:=h.l6;omega
lemma pos:0<n:=by have:=h.T4.t (h.sX.t h.oO);omega
lemma range(z:Z<=T)(hw:T<=W):Lb.gM C B (2*T) n:=⟨h.rg.t (by omega),h.c4.t (by omega),h.uT.t (by omega),h.log.t (by omega),(Nm _ (Np (Np (by omega) _) _)).t h.wN⟩
lemma rG(z:Z<=T):TO C (2*T)<=T^30:=by let b:=h.rg.t z;unfold TO;linarith[Nl (T^26) (NM (lT (by simp) (Np b 2):27*2^26<=T^2) (h.c4.t z)),p4 (by omega:1<=T) (by simp:29<=30)]
lemma F8{G:Type}[AddCommGroup G]{a b:C0->G}{φ:R0->G}(z:Z<=T)(u:T<=W)(l:J⊆P×ˢ P)(e:n^2<=T*#J)(A:∀i∈J,a i.1+b i.2=φ (s0 i)):∃U⊆J,n^2<=T^30*#U/\∃x y,∀i∈U,a i.1=x/\b i.2=y:=by let⟨g,c⟩:=A6 h.card l e (by have:=h.l6;omega) (Lr (2*T));let⟨U,t,j,S⟩:=h.add _ (h.range z u) G a b φ _ g (λi hi=>A i (mem_sdiff.1 hi).1) c;exact⟨U,t.t fS,j.t (Nl _ (h.rG z)),S⟩
end Gr
end
section
lemma Et{α}{A:F0 α} P Q[DecidablePred P][DecidablePred Q](h:∀i∈A,P i\/Q i):#A<=2*#(A.filter P)\/#A<=2*#(A.filter Q):=by classical
 have:=(Fc (show A⊆A.filter P∪A.filter Q by grind)).t (FU ..);omega
structure F1(f:cH E)(P:F0 C0):Prop where
 ok:f.Ag P
 fst:SI (λx=>(f.m x).1) (P:Set C0)
 snd:SI (λx=>(f.m x).2) (P:Set C0)
 gen:∀x∈P,∀y∈P,∀z∈P,x≠y->x≠z->y≠z->det (f.m y-f.m x) (f.m z-f.m x)≠0
def f0(f:cH E) x:=(f.m x).1
def s4(f:cH E) x:=(f.m x).2
def eR(J:F0 P1)(P:F0 C0) y:=P.filter (λx=>(x,y)∈J)
lemma pk(l:#P=n)(h:0<n)(j:J⊆P×ˢ P)(a:n^2<=T*#J):∃y∈P,n<=T*#(eR J P y):=by
 let⟨y,b,x⟩:=fe P (λy=>#(eR J P y)) (fC.1 (l.s ▸ h));have e:=bY j (M:=1) (H:=#(eR J P y)) λz c=>by aesop
 rw[l,oM] at e;refine⟨y,b,No ?_ h⟩;nlinarith
end
section
section
namespace Gr
variable(h:Gr P D n C B Z W)
include h
lemma pB(c:Z<=T)(q:0<M)(u:gS M<=T):Lb.LC n (2*T) C B M<T^16*Nq M:=by let i:=h.uT.t c;let g:=h.log.t c;let a:=h.rg.t c;let p:=sP.2 q;unfold Lb.LC;calc _<=16*(2*T)^6*Nq M*T*(12000000000*T^3):=NM (Nm _ (h.c4.t c)) (by nlinarith)
 _=(16*2^6*12000000000)*(T^10*Nq M):=by ring
 _<T^6*(T^10*Nq M):=nO (lO (by simp) (Np a _)) (nP (pP (by omega) _) p)
 _=_:=by ring
lemma yi(hw:T<=W):2*(2*T)^3<=n:=by apply lT _ h.wN;rw[<-pM];exact NM (by simp) ((Np (by omega:2*T<=2*W) _).t (NL (by have:=h.T4.t h.sX;omega) (by simp)))
end Gr
end
end
section
variable{α:Type*}[DecidableEq α]{a:C0->α}{x:C0}{w:α}{j:N0}
def wJ(V:F0 C0)(a:C0->α) w:=#(V.filter (λx=>a x=w))
def i5 n V(a:C0->α) x:=gS (n/wJ V a (a x))
def b6 n(V:F0 C0)(a:C0->α) j:=V.filter (λx=>i5 n V a x=j)
lemma w0(h:x∈V):0<wJ V a (a x):=fC.2 ⟨x,Fm.2 ⟨h,rfl⟩⟩
lemma Ix(h:n<=T*wJ V a (a x)):i5 n V a x<=gS T:=Sign.LN (aV (h.t (mC ..).le))
abbrev bnh(u:#V<=n)(h:x∈b6 n V a j):=show 2^j*_<=2*n by let⟨h,e⟩:=Fm.1 h;let T:wJ V a (a x)<=n:=(FF ..).t u;let b:=vs T (w0 h);rw[<-e,i5,gS,pS,ma];exact Nm _ ((NV (w0 h)).1 (Nw _ b.ne'))
lemma Zc(v:#V<=n)(b:X⊆b6 n V a j):Sign.Ck X a (2^j) (2*n):=by
 intro w;rcases(X.filter (λx=>a x=w)).eN with h|⟨x,h⟩
 ·simp[h]
 let⟨c,rfl⟩:=Fm.1 h;exact(Nm _ (Fc (ff _ (b.t (Ff ..))))).t (bnh v (b c))
lemma yb{A}(b:A⊆(b6 n V a j).image a):#A*n<=2^j*#(V.filter (λx=>a x∈A)):=by
 let e (v)(u:v∈A):n<=2^j*wJ V a v:=by obtain⟨x,c,rfl⟩:=Fi.1 (b u);let⟨c,e⟩:=Fm.1 c;rw[<-e];exact((NI (w0 c)).1 (NW (by decide:1<2) _)).le
 let h:=Fs e;unfold wJ at h;rwa[FN,sm,<-fm,Fe] at h
lemma Jf(c:0<n)(v:#V<=n)(h:X⊆b6 n V a j)(b:2*n<=T*#X):Lb.F6 X a T (2^j):=⟨(by
 apply NO _ c;exact(yb (image_mono a h)).t (Nm _ ((FF ..).t v))),(Zc v h).wZ b⟩
end
section
variable{s:N0}
section
open Sign (step pT Hw Ld)
def Ty n:=gS (gS n)
def oO n:=2^(step n^4)
lemma Tt:fL Ty FT FT:=Ld.cp Ld
lemma log_lt_self n:n<2^(gS n):=NW (by simp) _
lemma Gi{n}(h:Sign.Wn n (step n)):30*((2*oO n)^6)^13<=n/\2*oO n<=2^(step n^6):=by
 let s:=step n;let l:=h.rg;have p:0<s:=h.pos;have i:5+(s^4+1)*6*13<=s^6:=by have hu:=Nl (s^4) l;let g:1<=s^4:=pP p _;nlinarith
 unfold oO;rw[<-pS,<-pM,<-pM,<-ma];constructor
 ·let c:=Nl (2^((s^4+1)*6*13)) (by decide:30<=2^5);rw[<-pa] at c;apply lT c;apply h.pow;exact i.tl (Nh (by omega) (by simp))
 exact NL (by simp) (by grind)
end
end
end SH
end
section
open WithZero
namespace OF
open SH Ph Sw Sw.oo
open NumberField IsDedekindDomain
open scoped NumberField
section
variable{E F:Type}[Field E][Field F]{K:Type}[Field K][NumberField K]
section
section
open RD (Q det)
variable{x y:C0}
lemma qM x y:((s0 (x,y):C0)^2)=(x-y)*(conj x-conj y):=by rw[<-mS,Cm,Cn,Cw];rfl
end
end
end
end OF
end
section
open WithZero
namespace SH
open RD (Pt Q det)
open Ph Sw Sw.oo
variable{E F:Type}[Field E][Field F]{f:cH E}{X Y U V P:F0 C0}{n C B T K M L H d p k m Z W:N0}{D:F0 R0}{J:F0 P1}
variable {v:Valuation E ℤᵐ⁰}{r t w:ℤᵐ⁰}
 {a b c u l:E}{x y z:ℂ}{A A':F0 ℂ}
section
lemma SgR{α}[Neg α]{R:α->α->Prop}(q:P1->α)(h:∀i∈J,∀j∈J,s0 i=s0 j->R (q i) (q j)\/R (q i) (-q j)):∃B⊆J,#J<=2*#B/\∃φ:R0->α,∀i∈B,R (q i) (φ (s0 i)):=by
 let u (d:R0):∃t,∀i∈J,s0 i=d->R (q i) t\/R (q i) (-t):=by
  by_cases D:∃j∈J,s0 j=d
  ·let⟨j,k,e⟩:=D;exact⟨q j,λi l o=>h i l j k (o.t e.s)⟩
  exact⟨q (0,0),λi k e=>(D ⟨i,k,e⟩).elim⟩
 choose φ p using u;rcases Et _ _ (λi (k:i∈J)=>p _ _ k rfl) with o|o
 ·exact⟨_,Ff ..,o,φ,λ_ k=>(Fm.1 k).2⟩
 exact⟨_,Ff ..,o,λd=>-φ d,λ_ k=>(Fm.1 k).2⟩
end
def du(f:cH E) x y:=f0 f x-f0 f y
def dv(f:cH E) x y:=s4 f x-s4 f y
lemma F1.Sq(F:F1 f P)(h:x∈P)(e:y∈P):f.L4 (s0 (x,y))=du f x y*dv f x y:=F.ok x h y e
abbrev DN(e:0<n)(h:n<=T*#X):=fC.1 (Ns (e.te h))
def lQ(T:N0):=T^8100
def lq T:=lQ (lQ T)
def LD T:=lq (lq T)
def LF T:=LD (LD T)
lemma UP:T<=lQ T:=gw (by simp)
lemma u6:T<=lq T:=UP.t UP
lemma u4:T<=LD T:=u6.t u6
lemma u8:T<=LF T:=u4.t u4
def TR(f:cH E) x y z:=du f y x*dv f z x-dv f y x*du f z x
def iH(f:cH E) x y:=dv f y x/du f y x
lemma Trc(f:cH E) x y z:TR f x y z=TR f y z x:=by unfold TR du dv;ring
lemma Vv(f:cH E) x y z:TR f y x z=-TR f x y z:=by unfold TR du dv;ring
lemma Ka{α}[LinearOrder α]{M:F0 α}{H:α->Prop}(i:∃t,H t)(e:∀t,H t->∃w∈M,H w/\w<=t):∃r,H r/\∀t,H t->r<=t:=by let⟨t,o⟩:=i;let⟨w,W,G,_⟩:=e _ o;let⟨q,j,h⟩:=ei _ id ⟨w,Fm.2 ⟨W,G⟩⟩;exact⟨q,(Fm.1 j).2,λu U=>let⟨s,S,v,g⟩:=e _ U;(h s (Fm.2 ⟨S,v⟩)).t g⟩
def TH{α}[LE α](d:C0->C0->C0->α) A A' n T r:=∃x∈A,∃y∈A',∃X⊆A,∃Y⊆A',n<=T*#X/\n<=T*#Y/\∀z∈X∪Y,d x y z<=r
lemma LEA{α}[LinearOrder α]{d}{s:α}(S:0<n)(h:TH d A A' n T s):∃r,r<=s/\TH d A A' n T r/\∀t,TH d A A' n T t->r<=t:=by let⟨r,P,h⟩:=Ka (H:=TH d A A' n T) (M:=((A×ˢ A')×ˢ (A∪A')).image (λi=>d i.1.1 i.1.2 i.2)) ⟨s,h⟩ (by intro u ⟨x,q,y,v,X,m,Y,o,p,O,F⟩;let⟨a,b⟩:=DN S p;let⟨z,G,k⟩:=fe (X∪Y) (d x y) ⟨a,Fu _ b⟩;exact⟨_,Fi.2 ⟨((x,y),z),Fp.2 ⟨Fp.2 ⟨q,v⟩,uu m o G⟩,rfl⟩,⟨x,q,y,v,X,m,Y,o,p,O,k⟩,F z G⟩);aesop
lemma EX(j:T<n)(g:n<=T*#X) x:∃y∈X,x≠y:=by by_contra! h;let e:=g.t (Nm _ (Fc (λy o=>fG.2 (h y o).s)));grind
abbrev Ji{p}[DecidablePred p][DecidablePred λz=>¬p z](h:n<=T*#X)(i:2<=T):=by
 let e {k}(g:#X<=2*k):n<=T^2*k:=by nlinarith
 exact(Et p _ (λz (_:z∈X)=>Classical.em (p z))).imp e e
section
structure Bc where
 pG:F0 C0
 m5:C0
variable{I J₁:Bc}
def bl(f:cH E)(I J₁:Bc)(x y:C0):=du f I.m5 J₁.m5*dv f x y+dv f I.m5 J₁.m5*du f x y
lemma bw(f:cH E) I j x y:bl f I j x y=-bl f I j y x:=by unfold bl du dv;ring
def Dd(f:cH E) x y z:=f.L4 (s0 (x,z))-f.L4 (s0 (y,z))
abbrev dDr(f:cH E) x y z:=show Dd f x y z=_ by rw[Dd,sy x,sy y]
section
variable{α:Type}[DecidableEq α]{g:C0->α}
section
def sY(X:F0 C0)(g:C0->α) n L:=X.filter (λx=>L*wJ X g (g x)<n)
def TK X(g:C0->α) n K L:=∀Y⊆X,n<=K*#Y->∃U⊆Y,n<=L*#U/\∀x∈U,∀y∈U,g x=g y
omit [DecidableEq α] in
lemma TK.sub(h:TK X g n K L)(e:Y⊆X):TK Y g n K L:=λ_ hu=>h _ (hu.t e)
lemma TK.Iy(h:TK X g n K L)(q:0<n):K*#(sY X g n L)<n:=by by_contra! j;let⟨U,u,c,o⟩:=h _ (Ff ..) j;let⟨x,e⟩:=DN q c;exact(Fm.1 (u e)).2.ng (c.t (Nm _ (Fc (λy i=>Fm.2 ⟨(Fm.1 (u i)).1,o y i x e⟩))))
def Gl X(g:C0->α) n L:=∀x∈X,n<=L*wJ X g (g x)
lemma TK.uk(h:TK X g n K L)(G:0<n)(hd:n<=T*#X)(O:2*T<=K):∃U⊆X,n<=2*T*#U/\Gl U g n L:=by
 let V:=sY X g n L;let U:=X \ V;have t:V⊆X:=Ff ..;refine⟨U,fS,?_,?_⟩
 ·have i:=(Nl #V O).tl (h.Iy G);grind[mA,fa]
 intro x j;let⟨j,i⟩:=mem_sdiff.1 j;have q:=ln (λh=>i (Fm.2 ⟨j,h⟩));apply q.t (Nm _ (Fc ?_));intro y o;let⟨o,e⟩:=Fm.1 o;refine Fm.2 ⟨mem_sdiff.2 ⟨o,?_⟩,e⟩;intro s;have S:=(Fm.1 s).2;grind
end
end
section
variable{i j:N0}
section
def tW T i:=(2*T)^(2^(128*i))
lemma WT(h:T<=K):lQ T<=lQ K:=pl (Nz T) h 8100
lemma wm(h:T<=K):lq T<=lq K:=WT (WT h)
lemma xm(h:T<=K):LD T<=LD K:=wm (wm h)
lemma Qm(h:T<=K):LF T<=LF K:=xm (xm h)
lemma Tm(h:0<T)(H:i<=j):tW T i<=tW T j:=NL (by omega) (NL (by simp) (Nm _ H))
lemma LZ(h:0<T):LF T<=T^(2^120):=by unfold LF LD lq lQ;simp[<-pM];apply NL h;simp
lemma TW:2*T<=tW T i:=gw (pP (by simp) _)
lemma Ts:T<=tW T i:=(Nt _ (by decide:0<2)).t TW
lemma Tx(h:0<T) i:LF (tW T i)^2<=tW T (i+1):=by apply lT (Np (LZ (h.te Ts)) 2);unfold tW;rw[<-pM,<-pM];apply NL (by omega);grind
lemma Gr.sZb(h:Gr P D n C B Z W)(w:LF (tW T m)<=W)(e:0<T)(H:i<=m):tW T i<n:=by let g:=(Tm e H).t (u8.t w);have:=h.l6;have:=h.pos;omega
end
end
section
variable {i j:N0}
structure Zh(X:F0 C0)(g:N0->C0->Set C0)(n T m:N0):Prop where
 d1:n<=2*T*#X f0:∀x∈X,∀y∈X,g 0 x=g 0 y
 Vs:∀i j,i<=j->j<=m->∀x y,g j x=g j y->g i x=g i y
 Drp:∀i< m,∃U⊆X,T*#U<=#X/\∀x∈X,x∉U->T*wJ X (g (i+1)) (g (i+1) x)<=wJ X (g i) (g i x)
 sld:Gl X (g m) n (LF (tW T m))
lemma Xb{g l:C0->Set C0}(o:0<T)(h:T<=K)(u:K^2<=L)(q:∀x,L*wJ X g (g x)<n)(x:C0)(e:n<=K*wJ X l (l x)):T*wJ X g (g x)<=wJ X l (l x):=by apply No _ (o.te h);rw[<-ma];exact(Nl _ ((Nm _ h).t ((sq _).ge.t u))).t ((q x).le.trans e)
lemma yw(h:0<T)(H:0< i):2*T*(2*T)<=tW T i:=by rw[<-sq];exact(Np (TW.t u8) 2).t ((Tx h 0).t (Tm h H))
end
section
open Sign (step pT Hw Ld)
variable{i j s e:N0}
def d5 s:=gS s/512
def t9 T s:=LF (tW T (d5 s))
lemma Bw i j:gS (i^j)<=gS i*j+1:=by apply(Sign.LN (show i^j<=2^(gS i*j) by rw[pM];exact Np (log_lt_self _).le _)).t;rw[gS,nw (by decide:1<2)]
lemma tny(w:Sign.Wn n s):gS s<=Ty n/\Ty n<=10*gS s:=let hu:=(Sign.LN w.uw).t (Bw ..);let h:0<gS s:=Nc _;⟨Sign.LN ((gw (by decide:0<8)).t w.l7),by unfold Ty;omega⟩
lemma DW s:512*d5 s<=gS s:=Nv ..
lemma qh s:gS s<512*(d5 s+1):=by unfold d5;omega
lemma Te(q:0<T)(S:512<=gS s)(p:gS (2*T)<=2^(d5 s)):t9 T s<=2^s:=by
 apply(LZ (q.te Ts)).t;unfold tW;refine(Np (Np (log_lt_self (2*T)).le _) (2^120)).t ?_;rw[<-pM,<-pM];apply NL (by simp);apply(Nl _ p).t;rw[<-ma,<-pa,<-pa];let G:=DW s;have o:d5 s+128*d5 s+120<gS s:=by omega
 exact(NL (by simp) (nf o)).t (Nw _ (by rintro rfl;revert S;decide))
lemma zg a:∀ᶠ i in FT,a*gS i<=i:=by
 filter_upwards[Ld.e (Fg (2*a)),Ld.e (Sign.py 2),FE 0] with i H p g;let h:2^gS i<=2*i:=by unfold gS;rw[pS];exact Nm _ (Nw _ g.ne')
 nlinarith
lemma oY{g}(G:RD.P2 g) a:∀ᶠ n in FT,a*gS (g (Ty n))<=d5 (step n):=by let⟨d,h⟩:=G;filter_upwards[Hw,Tt.e (Fg 2),Tt.e (zg _)] with n w O q;let o:=(Sign.LN (h _ O)).t (Bw ..);let hl:=(tny w).2;let hu:0<gS (Ty n):=Nc _;apply nf;apply tL (a:=5120);calc _<=5120*(a*(gS (Ty n)*(d+1))):=by nlinarith
 _=5120*a*(d+1)*gS (Ty n):=by ring
 _<_:=q.tl (by have:=qh (step n);omega)
lemma Rb n:2^step n<=oO n:=NL (by simp) (gw (by decide:0<4))
end
end
end SH
end
section
open WithZero
namespace Flw
open SH Ph Sw Sw.oo
section
variable{α β γ:Type}{X U:F0 α}{Y:F0 β}{R:F0 γ}{a b t u:R0}{p k:N0}{f g:α->R0}{x y:α}
def av(X:F0 α)(f:α->R0):R0:=(∑x∈X,f x)/(#X:R0)
def f3(p:Prop):R0:=if p then 1 else 0
def UT(f:α->R0):=∀x,0<=f x/\f x<=1
lemma lU{p}(P:p):f3 p=1:=ip P
lemma gf{p}(P:¬p):f3 p=0:=iN P
lemma lB p:0<=f3 p/\f3 p<=1:=by grind[f3]
lemma vf(X:F0 α) p[DecidablePred p]:av X (λx=>f3 (p x))=(#(X.filter p):R0)/#X:=by unfold av;grind[f3,sum_boole]
lemma dr(h:X.Nonempty):(0:R0)<#X:=by aesop
lemma aq(h:∀x∈X,f x=g x):av X f=av X g:=cA (λr:R0=>r/#X) (fc rfl h)
lemma AV(h:∀x∈X,f x<=g x):av X f<=av X g:=dL (Fs h) (by simp)
lemma vN(h:∀x∈X,0<=f x):0<=av X f:=dN (sg h) (by simp)
lemma Av(h:X.Nonempty) a:av X (λ_=>a)=a:=by rw[av,FN,nm,mC,Mc _ (dr h).ne']
lemma Au(H:X.Nonempty)(h:∀x∈X,f x<=a):av X f<=a:=(AV (g:=λ_=>a) h).trans_eq (Av H a)
lemma aW(H:X.Nonempty)(h:∀x∈X,a<=f x):a<=av X f:=(Av H a).s.le.trans (AV h)
lemma AA(X:F0 α) f g:av X (λx=>f x+g x)=av X f+av X g:=by rw[av,Fd,Ad];rfl
lemma vb(X:F0 α) f g:av X (λx=>f x-g x)=av X f-av X g:=by rw[av,tb,sD];rfl
lemma AM(X:F0 α) a f:av X (λx=>a*f x)=a*av X f:=by rw[av,<-fm,md];rfl
lemma AW X Y(f:α->β->R0):av X (λx=>av Y (f x))=av Y (λy=>av X (λx=>f x y)):=by unfold av;rw[<-iU,<-iU,fT,div_right_comm]
lemma vm X Y(f:α->β->R0):av X (λx=>∑y∈Y,f x y)=∑y∈Y,av X (λx=>f x y):=by unfold av;rw[fT,iU]
section
variable{G:Type}[AddCommGroup G]
open scoped Pointwise
def e9(k:N0):R0:=1/(k:R0)^2
lemma e5(h:0<k):0<e9 k:=by unfold e9;bound
end
variable[DecidableEq β]{l:α->β}{z:β}
def P6(X:F0 α)(l:α->β) z:=X.filter λx=>l x=z
def b1 X(l:α->β) x:=P6 X l (l x)
lemma m8:x∈P6 X l z↔x∈X/\l x=z:=Fm
lemma yu:P6 X l z⊆X:=Ff ..
lemma Mb:y∈b1 X l x↔y∈X/\l y=l x:=Fm
lemma bs:b1 X l x⊆X:=Ff ..
lemma Ik(h:x∈X)(l:α->β):x∈b1 X l x:=Mb.2 ⟨h,rfl⟩
lemma bn(h:x∈X)(l:α->β):(b1 X l x).Nonempty:=⟨_,Ik h l⟩
lemma bE(e:l x=l y) X:b1 X l x=b1 X l y:=by unfold b1;rw[e]
lemma GZ X(l:α->β)(f:α->R0):∑z∈X.image l,∑x∈P6 X l z,f x=∑x∈X,f x:=sT (λ_ h=>FM l h) f
lemma vr(l:α->β)(h:∀x∈X,av (b1 X l x) f<=av (b1 X l x) g):av X f<=av X g:=by apply dL _ (by simp);rw[<-GZ X l f,<-GZ X l g];apply Fs;intro z Z;obtain⟨x,H,rfl⟩:=Fi.1 Z;exact(div_le_div_iff_of_pos_right (dr (bn H l))).1 (h _ H)
abbrev vR X(l:α->β) f:=let e (x)(h:x∈X):av _ (λy=>av (b1 X l y) f)=av _ f:=(aq (g:=λ_=>av _ f) (λ_ H=>by rw[bE (Mb.1 H).2])).t (Av (bn h l) _);la (vr l (λx h=>(e x h).le)) (vr l (λx h=>(e x h).ge))
variable{d:γ->β}
def Bq(X:F0 α)(l:α->β)(z:β):R0:=(#(P6 X l z):R0)/#X
def m0(X:F0 α)(l:α->β)(x:α):R0:=Bq X l (l x)
def o4 X l R(d:γ->β)(x:α):=Bq R d (l x)/m0 X l x
lemma qg(X:F0 α) l (z:β):0<=Bq X l z:=dN (by simp) (by simp)
lemma qS(h:x∈X)(Z:l x=z):0<Bq X l z:=Dp (dr ⟨x,m8.2 ⟨h,Z⟩⟩) (dr ⟨x,h⟩)
lemma mJ(h:x∈X)(l:α->β):0< m0 X l x:=qS h rfl
lemma dF X(l:α->β) x:m0 X l x=(#(b1 X l x):R0)/#X:=rfl
lemma BX(h:x∈X)(e:∀y∈X,l y=l x):m0 X l x=1:=by rw[dF,b1,P6,FO e,dV (dr ⟨_,h⟩).ne']
lemma ak{d}[DecidableEq d]{q:α->d}(i:x∈X)(e:∀y∈X,l y=l x->q y=q x):m0 (b1 X q x) l x=m0 X l x/m0 X q x:=by
 let H:b1 (b1 X q x) l x=b1 X l x:=by ext y;simp[Mb];grind
 change(#(b1 _ l x):R0)/_=(#(b1 X l x):R0)/#X/((#(b1 X q x):R0)/#X);rw[H,dc (dr ⟨_,i⟩).ne']
lemma Frq(X:F0 α) l(z:β) f:Bq X l z*av (P6 X l z) f=(∑x∈P6 X l z,f x)/#X:=by
 unfold Bq av;rcases(P6 X l z).eN with h|h
 ·rw[h];simp
 rw[dM,mC (#X:R0),mv _ _ (dr h).ne']
lemma avl X(l:α->β) f:av X f=∑z∈X.image l,Bq X l z*av (P6 X l z) f:=by simp[Frq,<-iU,GZ];rfl
abbrev Vq{δ}[DecidableEq δ](X:F0 α) l R(o:γ->δ)(a:β) b:=show Bq _ _ (a,b)=Bq X l a*Bq R o b by
 let e:P6 (X×ˢ R) (λi=>(l i.1,o i.2)) (a,b)=P6 X l a×ˢ P6 R o b:=by ext x;simp[m8,Fp];tauto
 rw[Bq,e,FC,FC,nc,nc,<-dM];rfl
section
def lW(X:F0 α)(l:α->β)(R:F0 γ)(d:γ->β):=∀x∈X,∃y∈R,d y=l x
lemma lW.pos(h:lW X l R d)(H:x∈X):0<o4 X l R d x:=by let⟨y,i,e⟩:=h x H;exact Dp (qS i e) (mJ H l)
omit [DecidableEq β] in
lemma lW.ne(h:lW X l R d)(H:X.Nonempty):R.Nonempty:=by let⟨x,H⟩:=H;grind[h x H]
lemma lW.m3(h:lW X l R d){u:γ->R0}(J:∀y∈R,0<=u y)(o:∀x∈X,∀y∈R,d y=l x->f x<=u y):av X (λx=>o4 X l R d x*f x)<=av R u:=by
 rw[avl X l,avl R d];have T:X.image l⊆R.image d:=by intro z Z;obtain⟨x,e,rfl⟩:=Fi.1 Z;exact Fi.2 (h x e)
 refine lT (Fs ?_) (sL T ?_)
 ·intro z Z;rw[(λf R d=>(by
  have e:0<Bq X l z:=by grind[qS]
  rw[aq (g:=λx=>Bq R d z/Bq X l z*f x) (λx h=>by rw[o4,m0,(m8.1 h).2]),AM,<-ma,mD _ e.ne']:Bq X l z*av _ (λx=>o4 X l R d x*f x)=Bq R d z*av _ f))];apply mm _ (qg ..);let⟨x,e,H⟩:=Fi.1 Z;let⟨y,i,j⟩:=h x e;apply Au (show(P6 X l z).Nonempty from⟨x,m8.2 ⟨e,H⟩⟩);intro a A;apply aW (show(P6 R d z).Nonempty from⟨y,m8.2 ⟨i,j.t H⟩⟩);intro b B;exact o _ (yu A) _ (yu B) ((m8.1 B).2.t (m8.1 A).2.s)
 exact λ_ _ _=>mN (qg ..) (vN (λ_ i=>J _ (yu i)))
end
lemma rtl(h:0<a)(U:0<=u)(v:u<=1)(T:0<t):a*u<=t*(1+a*u)-1-Rl t+a^2:=by
 let H:=mN h.le U;let p:0<1+a*u:=by linarith
 have i:=RL (Ip.2 p);rw[Real.log_inv] at i;let e:(1+a*u)⁻¹<=1-a*u+(a*u)^2:=by rw[iL p];grind[show 0<=(a*u)^3 by bound]
 have e:=RL (Mp T p);rw[Rm T.ne' p.ne'] at e;linarith[pl H (mF h.le v) 2]
def Qe a(X:F0 α) l R(d:γ->β):=a-av X (λx=>Rl (o4 X l R d x))/a
lemma lW.uw(h:lW X l R d)(H:X.Nonempty)(A:0<a)
{u}(F:UT f)(U:UT u)(o:∀x∈X,∀y∈R,d y=l x->f x=u y):av X f<=av R u+Qe a X l R d:=by have j:=h.m3 (f:=λx=>1+a*f x) (u:=λy=>1+a*u y) (λy _=>an zl (mN A.le (U y).1)) (λx H y q e=>by grind);have T:=AV (X:=X) (λx i=>rtl A (F x).1 (F x).2 (h.pos i));rw[AM,AA,vb,vb,Av H,Av H] at T;rw[AA,Av (h.ne H),AM] at j;unfold Qe;apply Lm _ A;linarith only[mD (av X (λx=>Rl (o4 X l R d x))) A.ne',T,j]
lemma lW.l7(h:lW X l R d)(H:X.Nonempty)(A:0<a)
{u}(F:UT f)(U:UT u)(i:∀x∈X,∀y∈R,d y=l x->f x=u y):av R u<=av X f+Qe a X l R d:=by let j:=h.uw H A (f:=λx=>1-f x) (u:=λy=>1-u y) (λx=>⟨Sn.2 (F x).2,Sl _ (F x).1⟩) (λy=>⟨Sn.2 (U y).2,Sl _ (U y).1⟩) (λx H y o e=>by grind);rw[vb,Av H,vb,Av (h.ne H)] at j;linarith
lemma lW.f8(h:lW X l R d)(H:X.Nonempty)(A:0<a):0<=Qe a X l R d:=by have e:=h.uw H A (f:=λ_=>0) (u:=λ_=>0) (λ_=>⟨lR,zl⟩) (λ_=>⟨lR,zl⟩) (λ_ _ _ _ _=>rfl);simpa only[Av H,Av (h.ne H),za] using e
end
section
variable {E F:Type} [Field E] [Field F] {f:cH E}
 {X Y U V P:F0 ℂ}{n C B T K M N L H d p k m Z W i j:N0}
 {D R:F0 ℝ}{v:Valuation E ℤᵐ⁰}{r t w:ℤᵐ⁰}{x y z:ℂ}
section
variable{a b:E}{s:R0}
lemma rZ{α β γ:Type}[DecidableEq β][DecidableEq γ]{A:F0 α}{u:α->β}{w:α->γ}(O:∀x∈A,∀y∈A,w x=w y->u x=u y):#(A.image u)<=#(A.image w):=by
 by_cases n:A.Nonempty
 ·have H (t)(o:t∈A.image u):=Fi.1 o;let _:Nonempty α:=⟨n.choose⟩;choose! g hg J using H;exact Fl _ (λt o=>FM w (hg t o)) (λa q b G h=>(J _ q).s.t ((O _ (hg a q) _ (hg b G) h).t (J b G)))
 simp[Fh.1 n]
end
section
variable{a c e:E}{s l:R0}
section
variable{A:F0 C0}{Q:R0}{d:C0->R0}
def qY Q(A:F0 C0) d R(g:R0->Set E):=Qe Q A (g∘d) R g
lemma Eps(g:0<k):e9 k<=1:=by exact div_le_one_of_le₀ (Ol (by aesop)) (sN _)
section
variable{g l:R0->Set E}
section
def qA Q A d R(g l:R0->Set E) x:=qY Q (b1 A (g∘d) x) d (b1 R g (d x)) l
def zG Q A d R(g l:R0->Set E):=av A (qA Q A d R g l)
omit [Field E] in
lemma IQ(o:∀x∈A,d x∈R){s}(q:g (d x)=g s)(l:R0->Set E):lW (b1 A (g∘d) x) (l∘d) (b1 R g s) l:=λy h=>⟨d y,Mb.2 ⟨o y (bs h),(Mb.1 h).2.t q⟩,rfl⟩
omit [Field E] in
lemma qf Q R l (q:x∈A):av (b1 A (g∘d) x) (qA Q A d R g l)=qA Q A d R g l x:=by refine Eq.trans ?_ (Av (bn q (g∘d)) _);apply aq;intro y h;let o:g (d y)=g (d x):=(Mb.1 h).2;rw[qA,qA,bE (Mb.1 h).2,bE o]
omit [Field E] in
lemma pyp(h:0<Q)(o:∀x∈A,d x∈R)(g l:R0->Set E):0<=zG Q A d R g l:=vN (λx q=>(IQ o (g:=g) (x:=x) rfl l).f8 (bn q _) h)
end
section
def Yi A d R(g:R0->Set E)(x:C0):=Rl (m0 A (g∘d) x)-Rl (m0 R g (d x))
omit [Field E] in
lemma pyq(h:A.Nonempty)(o:∀x∈A,d x∈R)(q:∀x y,l x=l y->g x=g y) Q:zG Q A d R g l=Q-(av A (Yi A d R g)-av A (Yi A d R l))/Q:=by
 let f (x:C0):=Yi A d R g x-Yi A d R l x;let u (x)(_:x∈A):qA Q A d R g l x=Q-av _ f/Q:=by unfold qA qY Qe;rw[aq (g:=f) (λy G=>show Rl _=Yi A d R g y-Yi A d R l y by let⟨i,G⟩:=Mb.1 G;rw[<-bE G,<-bE (show g (d y)=g (d x) from G)];have u:=o y i;change Rl (m0 _ l (d y)/m0 _ (l∘d) y)=_;rw[Rd (mJ (Ik u _) _).ne' (mJ (Ik i _) _).ne',ak u (λ_ _ h=>q _ _ h),ak (l:=l∘d) (q:=g∘d) i (λ_ _ h=>q _ _ h),Rd (mJ u _).ne' (mJ u _).ne',Rd (mJ i _).ne' (mJ i _).ne'];unfold Yi;ring)]
 unfold zG;rw[aq u,vb,Av h,(λX f a=>(by rw[av,<-iU,div_right_comm];rfl:av X (λx=>f x/a)=av X f/a)),vR];unfold f;rw[vb]
end
end
section
def pA x y:=s0 (x,y)
lemma pw x y:pA x y=pA y x:=sy ..
omit [Field E] in
lemma Pnt(h:SP P D n C)(hy:Y⊆P)(o:∀u∈Y,pA x u∈R)(O:R⊆D)(hc:C<=T)(q:n<=2*T*#Y)(g:R0->Set E)(I:y∈Y):Yi Y (pA x) R g y<=Rl (6*(T:R0)*T):=by
 have G:#(b1 Y (g∘pA x) y)<=#(b1 R g (pA x y))*3:=by refine RD.lK (pA x) (λu hu=>Mb.2 ⟨o u (bs hu),(Mb.1 hu).2⟩) ?_;intro z _;apply lT _ (h.pA x z);apply Fc;intro u hu;let⟨hu,q⟩:=Fm.1 hu;exact Fm.2 ⟨hy (bs hu),by rw[<-q,pw];rfl⟩
 have J:#(b1 Y (g∘pA x) y)*#R<=6*T*T*(#(b1 R g (pA x y))*#Y):=by refine(NM G ((Fc O).t (h.s6.t (NM hc q)))).t ?_;exact lE (by ring)
 rw[Yi,<-Rd (mJ I _).ne' (mJ (o y I) _).ne'];apply Rg (Dp (mJ I _) (mJ (o y I) _));rw[di (mJ (o y I) _),dF,dF,<-md,dD (dr ⟨_,I⟩) (dr ⟨_,o y I⟩),ma (6*(T:R0)*T)];exact_mod_cast J
omit [Field E] in
lemma pnp(h:SP P D n C)(q:Y⊆P)(G:Y.Nonempty)(o:∀u∈Y,pA x u∈R)(r:R⊆D)(c:C<=T)(O:n<=2*T*#Y)(e:N0->R0->Set E)(H:∀i< m,∀x y,e (i+1) x=e (i+1) y->e i x=e i y)(g:∀u∈Y,∀y∈Y,e 0 (pA x u)=e 0 (pA x y))(J:0<Q):(∑i∈range m,zG Q Y (pA x) R (e i) (e (i+1)))<=m*Q+Rl (6*(T:R0)*T)/Q:=by
 rw[(let a:=pA x;λQ=>(by
  let L (i):=av Y (Yi Y a R (e i));trans ∑i∈range m,(Q+(L (i+1)-L i)/Q)
  ·grind[pyq,fc]
  rw[Fd,FN,nm,cr,<-iU,sG]:(∑i∈range m,zG Q Y a R (e i) (e (i+1)))=m*Q+(av Y _-av Y (Yi Y a R (e 0)))/Q))];refine al (Lr _) (dL ?_ J.le);refine Sl _ ?_|>.trans (Au G (λ_ I=>Pnt h q o r c O _ I));apply vN;intro u U;rw[Yi,BX (l:=e 0∘pA x) U (λy q=>g _ q _ U),Ro];refine Sn.2 (rN (mJ (o _ U) _).le ?_);rw[dF,dO (dr ⟨_,o _ U⟩)];exact_mod_cast Fc bs
end
end
end
section
variable{a l:R0}
section
variable{x':C0}{g:R0->Set E}
def rt{α β}[DecidableEq β] A(q:N0->α->β) i x:=m0 A (q (i+1)) x/m0 A (q i) x
lemma rO{α β}[DecidableEq β]{A}{x}(h:x∈A)(q:N0->α->β) i:0<rt A q i x:=Dp (mJ h _) (mJ h _)
def C9(g:R0->Set E) y z x:=(g (pA x y),g (pA x z))
def b5(g:R0->Set E)(t:R0×R0):=(g t.1,g t.2)
lemma ZK{α β}(R:F0 α){M:F0 β}(b:M.Nonempty) h:av (R×ˢ M) (λu=>h u.1)=av R h:=by rw[av,fP,FC,nc];simp[FN,nm,<-fm];rw[mC (#R:R0),mv _ _ (dr b).ne'];rfl
def Wr a t:=max 0 (Rl t+a)
lemma JQ{t}(A:0<=a)(e:0<t) p q:Wr a t<=t+a*f3 (¬p/\¬q)+(a*RE a)*(t*f3 p+t*f3 q):=by
 let hn:=RL e;let o:=(lB p).1;let u:=(lB q).1;let b:=(lB (¬p/\¬q)).1;let G:0<=(a*RE a)*(t*f3 p+t*f3 q):=by bound
 let J:=mN A b;apply mX (by grind);by_cases hh:Rl t+a<=0
 ·grind
 by_cases E:¬p/\¬q
 ·rw[lU E];grind
 let l:1<=f3 p+f3 q:=by grind[lU]
 let c:1<=RE a*t:=by have:=Rx.2 (by grind:0<=a+Rl t);rwa[Real.exp_zero,Ra,Rp e] at this
 let hu:a<=(a*RE a)*(t*f3 p+t*f3 q):=by rw[<-mA,<-ma,ma a (RE a)];exact(LM A c).t (LM (by bound) l)
 grind
lemma kW{A}{B:R0}{g}{p q:C0->Prop}(h:∀u∈A,0<g u)(K:0<k)(Q:0<=a)(o:12*(a*RE a)<=k)(u:av A (λu=>g u*f3 (p u))<=6/k)(v:av A (λu=>g u*f3 (q u))<=6/k)(w:av A g<=B):av A (λu=>Wr a (g u))<=B+1+a*av A (λu=>f3 (¬p u/\¬q u)):=by
 have O:=AV (λu I=>JQ Q (h u I) (p u) (q u));rw[AA,AA,AM,AM,AA] at O;have c:a*RE a*(6/(k:R0)+6/k)<=1:=by rw[<-Ad,<-md,di (mod_cast K)];grind
 linarith[O,(mm (al u v) (by bound)).t c,w]
section
variable{q:N0->C0->Set C0}
lemma Xh(h:SH.Zh X q n T m)(H:i< m)(b:x∈X):av (b1 X (q i) x) (λu=>f3 (q (i+1) u=q (i+1) x))=rt X q i x:=by rw[vf];exact ak b (λ_ _=>h.Vs _ _ (NC i) H _ _)
end
def TA X Y U(f:C0->C0->C0->R0):=av X (λx=>av Y (λy=>av U (f x y)))
abbrev r4 X Y U f:=show TA X Y U f=TA Y U X _ by unfold TA;rw[AW];exact aq (λ_ _=>AW ..)
lemma Wz{q}{F}{G:C0->C0->C0->C0->R0}{c:C0->R0}{B:R0}(h:SH.Zh X q n T m)(H:i< m)(S:X.Nonempty)(t:0<T)(K:0<k)(O:0<=a)(l:2*a<=T)(A:∀x∈X,TA (b1 X (q i) x) Y U F<=B+a*TA (b1 X (q i) x) Y U (G x))(E:∀x∈X,∀x'∈b1 X (q i) x,e9 k*av Y (λy=>av U (G x x' y))<=e9 k*f3 (q (i+1) x'=q (i+1) x)+2*c x+c x'):TA X Y U F<=B+1+(3*a/e9 k)*av X c:=by
 have e:=AV A;unfold TA at e;rw[vR,AA,Av S,AM] at e;apply e.t;have p:=e5 K;have E:e9 k*av X (λx=>av (b1 X (q i) x) (λx'=>av Y (λy=>av U (G x x' y))))<=e9 k*(2/T)+3*av X c:=by
  have J (x)(o:x∈X):e9 k*av (b1 X (q i) x) (λx'=>av Y (λy=>av U (G x x' y)))<=e9 k*rt X q i x+2*c x+av (b1 X (q i) x) c:=by have b:=AV (E x o);rw[AM,AA,AA,AM,Av (bn o _),Xh h H o] at b;exact b
  have b:=AV J;rw[AM,AA,AA,AM,AM,vR] at b;linarith[b,mm (show av X (rt X q i)<=2/(T:R0) by
   let⟨A,_,e,u⟩:=h.Drp i H;have o (x)(b:x∈X):rt X q i x<=1/(T:R0)+f3 (x∈A):=by
    by_cases t:x∈A
    ·rw[lU t,<-Xh h H b];exact(Au (bn b (q i)) (λ_ _=>(lB _).2)).t (lA (by bound))
    rw[gf t,aZ,rt,dF,dF,dc (dr S).ne',dD (dr (bn b _)) (by bound),oM,mC _ (T:R0)];exact_mod_cast u x b t
   refine(AV o).t ?_;rw[AA,Av S,vf,fQ];have G:=(Nm T (Fc (show X∩A⊆A from fR))).t e;have S:(#(X∩A):R0)/#X<=1/T:=by rw[dD (dr S) (by bound),oM,mC];exact_mod_cast G
   grind) p.le]
 have c:a*(2/(T:R0))<=1:=by rw[<-md,di (by bound)];grind
 apply Lm _ p;rw[mA (e9 k) (B+1),<-ma (e9 k) _,mD _ p.ne'];nlinarith
structure OW(m T k:N0)(a b:R0):Prop where
 rg:6<=k
 n2:0<=a
 o6:12*(a*RE a)<=k
 pos:0<b
 cQ:2*a<=T
 cT:3*a/e9 k*b<=1
 log:Rl (6*(T:R0)*T)/b<=m*b
lemma Lj{α β}[DecidableEq β]{A}{x}(h:x∈A)(l:α->β):Rl (m0 A l x)<=0:=by apply rN (mJ h l).le;rw[dF,dO (dr ⟨_,h⟩)];exact_mod_cast Fc bs
end
end
section
variable{s:N0}{u u':C0->Set C0}{l:R0->Set E}{b₀:R0}
section
def Am(s:N0):=s^5
def T9(n:N0)(X:F0 C0)(u:C0->Set C0)(x:C0):N0:=2^i5 n X u x
def rT(s M N:N0):=(Am s)^16*(max M N).sqrt
def pF n s D X Y u u' (l:R0->Set E) x y:=rT s (T9 n X u x) (T9 n Y u' y)*#(b1 D l (pA x y))<=#D
structure En(s T Z W:N0):Prop where
 rg:1000<=s
 S5:2*Am s<=W
 KB:2^(s+1)<=W
 bC:Z<=T
 cQ:2*T<=s
lemma En.bF(h:En s T Z W):s+2<=Am s:=by let b:=h.rg;let e:=ud (by omega:2<=s) (by decide:1<5);rw[po] at e;unfold Am;omega
lemma En.log(h:En s T Z W)(H:i<=s+1)(J:j<=s+1):gS (max (2^i) (2^j))<=Am s:=by refine(Sign.LN (mX (NL (by simp) H) (NL (by simp) J))).t ?_;rw[gS,nw (by decide:1<2)];exact h.bF
lemma En.l6(h:En s T Z W)(p:Gr P D n C B Z W)(H:i<=s+1)(J:j<=s+1):30*(2^i*2^j)^13<=n:=by apply lT _ p.wN;have e:=h.KB;apply Nm;apply Np;calc
 _<=(2*W)*(2*W):=NM ((NL (by simp) H).t (by omega:2^(s+1)<=2*W)) ((NL (by simp) J).t (by omega:2^(s+1)<=2*W))
 _<=_:=by have b:=p.T4.t p.sX;rw[<-sq];exact p4 (by omega) (by simp)
end
section
abbrev bX(h:Gl X u n L)(b:L<=2^s)(c:x∈X):=show _<=s+1 by apply(Ix (h _ c)).t ((Sign.LN b).t ?_);rw[gS,nw (by decide:1<2)]
lemma En.Zs(h:En s T Z W):0<Am s:=lO (by omega:0<s+2) h.bF
lemma En.s5(h:En s T Z W):100*((s+2)*(s+2))*(s*s)<=Am s:=by
 let b:=h.rg;let e:s+2<=2*s:=by omega
 calc _<=100*(2*s*(2*s))*(s*s):=Nl _ (Nm _ (NM e e))
  _=400*s^4:=by ring
  _<=s*s^4:=Nl _ (by omega)
  _=_:=(pS s 4).s
end
lemma tgm(h:Gr P D n C B Z W)(g:En s T Z W)(b:x∈X)(c:X⊆P)(e:n<=2*T*#X) u:(T9 n X u x:R0)*m0 X u x<=2*s:=by have o:=bnh ((Fc c).t h.card.le) (show x∈b6 n X u _ from Fm.2 ⟨b,rfl⟩);rw[dF,<-md,di (dr ⟨_,b⟩),ma];exact_mod_cast o.t (Nm 2 (e.t (Nl _ g.cQ)))
lemma QZ{u v w:R0}(S:2<=s)(A:0<M)(U:0<u)(V:0<v)(W:0<w)(h:1<=(rT s M M:R0)*u)(b:1<=(rT s M M:R0)*v)(c:(M:R0)*w<=2*s):-(162*Rl s)<=Rl u+Rl v-Rl w:=by
 have g:=by have C:(rT s M M:R0)*rT s M M<=(s:R0)^160*M:=mod_cast(by unfold rT Am;rw[xl,Mm,<-sq _,<-pM,<-pM];exact Nm _ (Nat.sqrt_le _));have e:=mL h b zl (by bound);rw[oM,Mm] at e;exact e.t (ml C (by bound))
 have q:(2:R0)<=s:=mod_cast S;have e:w<=(s:R0)^162*(u*v):=by apply Lm _ (show(0:R0)<M by bound);calc _<=(2:R0)*s:=c
  _<=(s:R0)*s:=by gcongr
  _<=((s:R0)*s)*(s^160*M*(u*v)):=LM (by bound) g
  _=(M:R0)*(s^162*(u*v)):=by ring
 have o:=Rg W e;rw[Rm (by positivity) (by positivity),Rm U.ne' V.ne',rp,NN] at o;grind
lemma Hk X Y U A B C:TA X Y U (λx y z=>A x y z+B y z x+C z x y)=TA X Y U A+TA Y U X B+TA U X Y C:=by rw[r4 Y U X B,r4 U X Y _,r4 U X Y C];unfold TA;simp[AA]
lemma lrg(i j k:N0):j<=i/\k<=i\/k<=j/\i<=j\/i<=k/\j<=k:=by omega
section
open Sign (step pT Hw Ld)
lemma gg(h:0<n):Rl n<=(gS n:R0):=by let e:(n:R0)<=2^gS n:=mod_cast(log_lt_self n).le;apply(Rg (by bound) e).t;rw[rp];grind[mF,RL]
lemma Gx(b:0<b₀)(hp:0<T)(e:1<=(j:R0)*(b₀*b₀))(h:j*gS (6*T*T)<=m):Rl (6*(T:R0)*T)/b₀<=m*b₀:=by
 let c:=by simpa using gg (show 0<6*T*T by bound)
 rw[di b,ma (m:R0)];exact c.t ((LM (by simp) e).t (by rw[<-ma,mC _ (j:R0)];exact ml (mod_cast h) (by bound)))
end
end
end
end Flw
end
section
open Matrix
namespace PU
open Sw Sw.oo Lb SK
section
variable{J:N0}{i j:P1}{G:Type*}[AddCommGroup G]{u:C0->G}{α:Type*}[DecidableEq α]
section
universe w
variable{R:Type w}[AddCommGroup R]
lemma ua{β γ}[DecidableEq γ]{E}{J}(g:β->γ)(c:J.Nonempty)(f:∀i∈E,g i∈J):∃j∈J,#E<=#J*#(E.filter λi=>g i=j):=by let⟨j,c,h⟩:=fe J (λj=>#(E.filter λi=>g i=j)) c;exact⟨j,c,RD.lK g f h⟩
end
section
abbrev DH:=ℤ×ℤ
def gd(s:R0)(x:C0):DH:=(⌊x.re/s⌋,⌊x.im/s⌋)
def sH:=Icc (-3:ℤ) 3×ˢ Icc (-3:ℤ) 3
variable{s:R0}{x y z:C0}
abbrev Yl{x y z}(S:0<s)(h:|x+y-z|<=s):=show _∈Icc (-3:ℤ) 3 by
 let⟨M,hu⟩:=aL.1 (show|x/s+y/s-z/s|<=1 by rw[<-Ad,<-sD,AD,aO S,dO S];grind);let o:=If (x/s);let w:=If (y/s);let hc:=If (z/s);let f:=Il (x/s);let g:=Il (y/s);let k:=Il (z/s);rw[FK];let c:(-3:R0)<=(⌊x/s⌋:R0)+⌊y/s⌋-⌊z/s⌋:=by grind
 let e:(⌊x/s⌋:R0)+⌊y/s⌋-⌊z/s⌋<=3:=by grind
 exact⟨mod_cast c,mod_cast e⟩
lemma o5(S:0<s)(h:‖x+y-z‖<=s):gd s x+gd s y-gd s z∈sH:=let c:=(Ca _).t h;let i:=(Ci _).t h;Fp.2 ⟨Yl S c,Yl S i⟩
lemma GJ{x y}(S:0<s)(e:⌊x/s⌋=⌊y/s⌋):|x-y|<=s:=by
 let h:|(x-y)/s|<=1:=by let u:=Il (x/s);let l:=If (x/s);rw[e] at u l;rw[sD,aL];constructor<;>linarith[If (y/s),Il (y/s)]
 rwa[AD,aO S,dO S] at h
lemma eR(S:0<s)(e:gd s x=gd s y):‖x-y‖<=2*s:=by refine(Cl _).t ?_;rw[CR,Cs,tM];exact al (GJ S (x:=x.re) (y:=y.re) (cA Pf e)) (GJ S (x:=x.im) (y:=y.im) (cA Ps e))
end
end
end PU
end
section
namespace AK
open RD (Pt Q det)
open Ph Sw Sw.oo SH
variable{P X U V:F0 C0}{n T:N0}{j:P1}{x y z:C0}{s t:R0}{f:cH C0}
section
def B5 f(p:C0) s x:=‖f0 f x-p‖<=s/\‖s4 f x-p‖<=s
structure Pq(f:cH C0)(P X U V:F0 C0)(n T:N0)(s:R0):Prop where
 f8:F1 f P
 sub:X⊆P
 ll:U⊆X
 right:V⊆X
 m0:n<=T*#U zm:n<=T*#V zero:∀x∈U,B5 f 0 s x
 o2:∀x∈V,B5 f 1 s x
end
def Kc(σ:C0≃+*C0):cH C0:=⟨λx=>(σ x,σ (conj x)),λt=>σ ((t:C0)^2)⟩
lemma f8(G:DG.Gn P) σ:F1 (Kc σ) P:=by
 constructor
 ·intro x _ y _;change σ _=(σ x-σ y)*(σ (conj x)-σ (conj y));rw[OF.qM,mM,mS,mS]
 ·exact σ.j.injOn
 ·exact(σ.j.comp (SR C0).injective).injOn
 intro x g y k z l h Z d e;apply SK.nk G g k l h Z d;apply σ.j;simp[Kc,det,sE] at e;grind
end AK
end
section
namespace PJ
open RD (Pt Q det)
open Ph Sw Sw.oo SH
open PU (gd sH)
section
variable{P X Y U V A A':F0 C0}{n C B T K L H M Z W:N0}{D:F0 R0}{i j:P1}{I J:F0 P1}{x y z w a b c e:C0}{r s t:R0}{g l:C0->C0}{f:cH C0}
def Amb(X Y:F0 C0)(g l:C0->C0) r:=∀x∈X,∀y∈Y,∀z∈X,∀w∈Y,s0 (x,y)=s0 (z,w)->‖g x+l y-(g z+l w)‖<=r\/‖g x+l y+(g z+l w)‖<=r
abbrev o8(q:P1->C0)(h:∀i∈J,∀j∈J,s0 i=s0 j->‖q i-q j‖<=r\/‖q i+q j‖<=r):=SgR (R:=λa b=>‖a-b‖<=r) q (by simpa[sb] using h)
lemma Yt:#sH=49:=rfl
def _root_.NY.KC.JL P n T K:=0<n/\T<=K/\∀{g l:C0->C0}{X Y:F0 C0}{r:R0},0<r->X⊆P->Y⊆P->n<=T*#X->n<=T*#Y->PJ.Amb X Y g l r->∃U⊆X,n<=K*#U/\∀x∈U,∀y∈U,‖g x-g y‖<=2*r
lemma S4(h:Gr P D n C B Z W)(u:Z<=T)(Q:T^3<=W):KC.JL P n T (T^90):=by
 refine⟨h.pos,gw (by decide),λ{g l X Y r} q d k m o hg=>?_⟩;let⟨J,G,S,φ,c⟩:=PJ.o8 (J:=X×ˢ Y) (λi=>g i.1+l i.2) (λ_ hi _ k=>hg _ (Fp.1 hi).1 _ (Fp.1 hi).2 _ (Fp.1 k).1 _ (Fp.1 k).2);rw[FC] at S;let O (i:P1):=gd r (g i.1)+gd r (l i.2)-gd r (φ (s0 i));let⟨j,_,e⟩:=PU.ua O (fC.1 (by rw[Yt];decide)) (λi hi=>PU.o5 q (c i hi));let L:=J.filter λi=>O i=j;have E:n^2<=T^3*#L:=by have:=h.rg;have:=Nm (T^2) (S.t (Nm _ e));rw[Yt] at this;nlinarith[NM m o,Nl #L (Nm (T^2) (show 98<=T by omega))]
 have v:L⊆X×ˢ Y:=(Ff ..).t G;let⟨V,O,M,_,_,K⟩:=h.F8 (a:=gd r∘g) (b:=gd r∘l) (φ:=λd=>j+gd r (φ d)) (u.t (gw (by decide))) Q (v.t (fp d k)) E (λ_ hi=>Si.1 (Fm.1 hi).2);rw[<-pM] at M;let⟨y,_,F⟩:=pk h.card h.pos ((O.t v).t (fp d k)) M;exact⟨_,λ_ hi=>(Fp.1 (v (O (Fm.1 hi).2))).1,F,λ_ hi _ p=>PU.eR q ((K _ (Fm.1 hi).2).1.t (K _ (Fm.1 p).2).1.s)⟩
abbrev S5(h:Gr P D n C B Z W)(u:Z<=T)(w:lQ T<=W):=show _/\_ by have:=h.T4.t u;have:=S4 h (u.t (gw (by decide:0<90))) (by rw[<-pM];exact(p4 (by omega) (by decide:90*3<=8100)).t w);rw[<-pM,show 90*90=8100 from rfl,<-lQ] at this;exact⟨S4 h u ((p4 (by omega) (by decide:3<=8100)).t w),this⟩
def UC(f:cH C0) r x y:=‖du f x y‖<=r/\‖dv f x y‖<=r
def S0 f(X:F0 C0) r:=∀x∈X,∀y∈X,UC f r x y
def B1(a:C0):=1/4<=‖a‖/\‖a‖<=4
lemma S0.mono(h:S0 f X r)(S:r<=s):S0 f X s:=λ_ d _ k=>⟨(h _ d _ k).1.t S,(h _ d _ k).2.t S⟩
lemma roots{p q}(m:0<=r)(d:p*q<=(p+q)*r):p<=2*r\/q<=2*r:=by by_contra! h;nlinarith
lemma UE(m:0<=r)(k:B1 a)(u:‖z-a*x‖<=r)(d:‖w-a*y‖<=r)(h:x*z=y*w):‖x-y‖<=2*(4*r)\/‖x+y‖<=2*(4*r):=by let o:‖a‖*(‖x-y‖*‖x+y‖)<=(‖x-y‖+‖x+y‖)*r:=calc
 _=‖y*(w-a*y)-x*(z-a*x)‖:=by rw[show y*(w-a*y)-x*(z-a*x)=a*((x-y)*(x+y)) by grind,nM,nM]
 _<=‖y*(w-a*y)‖+‖x*(z-a*x)‖:=nL ..
 _<=(‖x‖+‖y‖)*r:=by rw[nM,nM,Ac,aM];bound
 _<=_:=ml (by have h:=nR (x-y) (x+y);have d:=nL (x+y) (x-y);rw[show x-y+(x+y)=2*x by ring,nM,Co] at h;rw[show x+y-(x-y)=2*y by ring,nM,Co] at d;grind) m;apply roots (by bound);grind[ml k.1 (mN (nN (x-y)) (nN (x+y)))]
lemma e6(F:F1 f P)(d:x∈P)(k:y∈P)(m:z∈P)(W:w∈P)(h:s0 (x,y)=s0 (z,w)):du f x y*dv f x y=du f z w*dv f z w:=(F.Sq d k).s.t ((cA f.L4 h).t (F.Sq m W))
structure JM(a:C0):Prop where
 L6:1/2<=‖a‖
 h0:‖a‖<=2
lemma JM.pos(h:JM a):0<‖a‖:=lO (by simp) h.L6
lemma JM.ne(h:JM a):a≠0:=nI.1 h.pos
lemma JM.mul(h:JM a)(d:JM b):B1 (a*b):=by
 rw[B1,nM];constructor
 ·exact(by norm_num:(1:R0)/4<=1/2*(1/2)).t (mL h.L6 d.L6 (by simp) h.pos.le)
 exact(mL h.h0 d.h0 (nN _) (by simp)).t (by norm_num)
def TF(a:C0):=‖a-1‖<=1/50
lemma TF.m5(h:TF a):JM a:=by let d:=abs_norm_sub_norm_le a 1;rw[norm_one] at d;constructor<;>linarith[aL.1 (d.t h)]
lemma JM.Ty(h:JM b)(d:‖a-b‖<=1/100):TF (a/b):=by rw[TF,dS h.ne,nd,di h.pos];linarith[h.L6]
structure roo(c d x:C0)(r:R0):Prop where
 eR:TF x
 Gf:‖c*(x-1)^2+d*x‖<=‖x-1‖*(3*r)
lemma root(k:JM y)(o:‖x-y‖<=1/100)(q:‖x*z-c‖<=r)(h:‖y*w-c‖<=r)(m:e=(x-y)*(z-w)):roo c e (x/y) r:=by have d:=k.Ty o;refine⟨d,?_⟩;let p:=k.ne;rw[m,show c*(x/y-1)^2+(x-y)*(z-w)*(x/y)=(x/y-1)*((x*z-c)-(x/y)*(y*w-c)) by grind,nM];apply mm _ (nN _);apply(nL ..).t;rw[nM];grind[mL d.m5.h0 h (nN _) (by simp:(0:R0)<=2)]
lemma TF.KB(h:TF x) y:‖x-1‖<=2*‖x-y‖+‖x*y-1‖:=by calc _<=‖x-1‖*‖x+1‖:=LM (nN _) (by let d:=nL (x+1) (x-1);rw[show x+1-(x-1)=2 by ring,Co] at d;unfold TF at h;grind)
 _=‖x*(x-y)+(x*y-1)‖:=by rw[<-nM,show(x-1)*(x+1)=x*(x-y)+(x*y-1) by ring]
 _<=_:=nR ..
 _<=_:=by rw[nM];exact al (ml h.m5.h0 (nN _)) lR
section
open Complex (exp log)
lemma TF.gA(h:TF x):‖log x‖<=1/20:=by unfold TF at h;grind[aD,Ch]
lemma Exp(h:‖x‖<=1/2):‖x‖<=2*‖exp x-1‖:=by let k:=Complex.norm_exp_sub_one_sub_id_le (h.t (by norm_num:(1:R0)/2<=1));let d:=nL (exp x-1) (exp x-1-x);rw[sC] at d;nlinarith[nN x]
lemma xW(k:0<=r)(C:B1 c)(p:roo c e (exp x) r)(m:roo c e (exp y) r)(hu:‖x‖<=1/10)(hv:‖y‖<=1/10):‖x-y‖<=800*r\/‖x+y‖<=800*r:=by
 rcases(let a:=exp x;let b:=exp y;let f:=k;show ‖a-b‖<=2*(96*r)\/‖a*b-1‖<=2*(96*r) by
  have o:=p.eR.KB b;have k:=m.eR.KB a;rw[nS b a,mC b a] at k;have q:‖c‖*(‖a-b‖*‖a*b-1‖)<=2*((‖a-1‖+‖b-1‖)*(3*r)):=calc
   _=‖b*(c*(a-1)^2+e*a)-a*(c*(b-1)^2+e*b)‖:=by rw[show b*(c*(a-1)^2+e*a)-a*(c*(b-1)^2+e*b)=c*((a-b)*(a*b-1)) by ring,nM,nM]
   _<=_:=nL ..
   _<=_:=by rw[nM,nM,aM,mA 2];exact al (mL m.eR.m5.h0 p.Gf (nN _) (by simp)) (mL p.eR.m5.h0 m.Gf (nN _) (by simp))
  apply roots (by bound);have p:=al o k;grind[ml C.1 (mN (nN (a-b)) (nN (a*b-1))),ml p f,mN (nN (a*b-1)) f]) with o|o
 ·have h:=Exp (x:=x-y) (by linarith[nL x y]);have d:=m.eR.m5;rw[CE,dS d.ne,nd] at h;left;have q:‖exp x-exp y‖/‖exp y‖<=2*(2*(96*r)):=by rw[di d.pos];linarith[mm d.L6 k]
  grind
 right;have h:=Exp (x:=x+y) (by linarith[nR x y]);rw[CD] at h;grind
abbrev kk(k:TF (a/c))(m:TF (b/c))(h:JM b)(u:JM c):=show ‖a-b‖<=4*_ by
 let o:‖log (a/c)-log (b/c)‖<=1:=by grind[k.gA,m.gA,nL (log (a/c)) (log (b/c))]
 let d:=cX o;rw[CE,Ce k.m5.ne,Ce m.m5.ne,dc u.ne,dS h.ne,nd,di h.pos] at d;exact d.t ((mm h.h0 (by simp)).t (lE (by ring)))
lemma jk(h:TF (a/c))(d:TF (b/c))(C:JM c):exp (log (a/c)-log (b/c))=a/b:=by rw[CE,Ce h.m5.ne,Ce d.m5.ne,dc C.ne]
end
structure Ap(f:cH C0)(X Y:F0 C0):Prop where
 ll:S0 f X (1/100)
 right:S0 f Y (1/100)
 c3:∀x∈X,∀y∈Y,JM (du f x y)/\JM (dv f x y)
lemma JM.symm(h:JM (g x-g y)):JM (g y-g x):=by
 constructor<;>rw[nS]
 ·exact h.L6
 exact h.h0
lemma Ap.f1(h:Ap f X Y):Ap f Y X:=by refine⟨h.right,h.ll,?_⟩;intro x d y k;exact⟨JM.symm (g:=f0 f) (h.c3 y k x d).1,JM.symm (g:=s4 f) (h.c3 y k x d).2⟩
lemma Ap.sub(h:Ap f X Y)(m:U⊆X)(o:V⊆Y):Ap f U V:=⟨λ_ d _ k=>h.ll _ (m d) _ (m k),λ_ d _ k=>h.right _ (o d) _ (o k),λ_ d _ k=>h.c3 _ (m d) _ (o k)⟩
lemma Ap.ne(h:Ap f X Y)(k:x∈X)(m:y∈Y):x≠y:=λd=>(h.c3 _ k _ m).1.ne (sE.2 (cA (f0 f) d))
lemma TE(d:‖x-z‖<=1/1000)(k:‖y-z‖<=1/1000):‖x-y‖<=1/100:=by let h:=nL (x-z) (y-z);rw[ss] at h;grind
lemma Jc(d:‖x-0‖<=1/1000)(k:‖y-1‖<=1/1000):JM (x-y):=by
 let h:TF (y-x):=by unfold TF;rw[show y-x-1=(y-1)-(x-0) by ring];linarith[nL (y-1) (x-0)]
 constructor<;>rw[nS]
 ·exact h.m5.L6
 exact h.m5.h0
structure Qz(f:cH C0)(P A A':F0 C0)(n T:N0):Prop where
 f8:F1 f P
 op:Ap f A A'
 sub:A⊆P
 Yu:A'⊆P
 main:n<=T*#A o1:n<=T*#A'
lemma Qz.f1(h:Qz f P A A' n T):Qz f P A' A n T:=⟨h.f8,h.op.f1,h.Yu,h.sub,h.o1,h.main⟩
lemma Qz.r5(h:Qz f P A A' n T)(k:T<=K):Qz f P A A' n K:=⟨h.f8,h.op,h.sub,h.Yu,h.main.t (Nl _ k),h.o1.t (Nl _ k)⟩
lemma Qx(h:AK.Pq f P X A A' n T (1/1000)):Qz f P A A' n T:=by
 refine⟨h.f8,⟨?_,?_,?_⟩,h.ll.t h.sub,h.right.t h.sub,h.m0,h.zm⟩
 ·intro _ d _ k;exact⟨TE (h.zero _ d).1 (h.zero _ k).1,TE (h.zero _ d).2 (h.zero _ k).2⟩
 ·intro _ d _ k;exact⟨TE (h.o2 _ d).1 (h.o2 _ k).1,TE (h.o2 _ d).2 (h.o2 _ k).2⟩
 intro x d y k;exact⟨Jc (h.zero _ d).1 (h.o2 _ k).1,Jc (h.zero _ d).2 (h.o2 _ k).2⟩
lemma Ap.rh(o:Ap f X Y)(d:x∈X)(h:y∈X)(k:z∈Y):TF (du f x z/du f y z):=(o.c3 _ h _ k).1.Ty (by rw[show du f x z-du f y z=du f x y from ss ..];exact(o.ll _ d _ h).1)
abbrev Ap.d2(o:Ap f X Y)(d:x∈X) k(m:z∈Y)(h:UC f t y z):=show ‖_-du f x y*dv f x y‖<=4*t by rw[show du f x z*dv f x z-du f x y*dv f x y=du f x z*dv f y z+du f y z*dv f x y by unfold du dv;ring];refine(nR ..).t ?_;rw[nM,nM];let T:=(o.c3 _ d _ m).1.h0;exact(al (mL T h.2 (nN _) (by simp)) (mL h.1 (o.c3 _ d _ k).2.h0 (nN _) ((nN _).t h.1))).t (lE (by ring))
lemma rdv(d:JM x)(W:JM w)(C:‖x*z-c‖<=r)(h:‖y*w-c‖<=r)(u:‖x-y‖<=6400*r):‖z-w‖<=30000*r:=by
 let k:‖x‖*‖z-w‖<=(r+r)+6400*r*2:=calc _=‖((x*z-c)-(y*w-c))-(x-y)*w‖:=by rw[<-nM];congr 1;ring
  _<=_:=nL ..
  _<=_:=by simpa using al ((nL ..).t (al C h)) (mL u W.h0 (nN _) ((nN _).t u))
 grind[ml d.L6 (nN (z-w)),nN (x-y)]
def PA f X n T r:=∃U⊆X,n<=T*#U/\S0 f U r
def SV f A A' n T r:=PA f A n T r\/PA f A' n T r
lemma PA.i6(h:PA f X n T r)(d:T<=K)(k:r<=t):PA f X n K t:=let⟨U,u,c,s⟩:=h;⟨U,u,c.t (Nl _ d),s.mono k⟩
lemma SV.i6(h:SV f A A' n T r)(d:T<=K)(k:r<=t):SV f A A' n K t:=h.imp (λu=>PA.i6 u d k) (λu=>PA.i6 u d k)
lemma Snd(h:KC.JL P n T K/\KC.JL P n K L)(hf:Qz f P A A' n T)(d:X⊆A)(k:n<=T*#X)(o:0<r)(hc:PA f A' n T r):PA f X n L (1000000*r):=by
 let⟨b,e⟩:=h;let⟨V,v,w,Z⟩:=hc;let F:=hf.f8;let x:=d.t hf.sub;let y:=v.t hf.Yu;let S:=hf.op.sub d v;let⟨z,t⟩:=DN b.1 w;let β x:=du f x z*dv f x z;let⟨U,O,C,c⟩:=b.2.2 (by positivity) x y k w (λp o q k u p' v m B=>.inl (by let g:=S.d2 o k t (Z _ k _ t);rw[e6 F (x o) (y k) (x p') (y m) B] at g;simpa using((nL ..).t (al g (S.d2 p' m t (Z _ m _ t)))).t (by linarith:_<=8*r)):Amb X V β (λ_=>0) (8*r));let⟨ω,G⟩:=DN b.1 C;let s:=S.sub O λ_=>id;let K:=s.c3 _ G _ t;let g x:=mG (du f x z/du f ω z);let E {p q}(A:p∈U)(B:q∈U):roo (β ω) (f.L4 (s0 (p,q))) (cx (g p-g q)) (2*(8*r)):=by
  rw[(jk (s.rh A G t) (s.rh B G t) K.1:cx (g p-g q)=du f p z/du f q z)];apply root (s.c3 _ B _ t).1 _ (c _ A _ G) (c _ B _ G)
  .rw[F.Sq (O.t x A) (O.t x B)];unfold du dv;rw[ss,ss]
  simp only[du,ss];exact(s.ll _ A _ B).1
 let I {p q}(A:p∈U)(B:q∈U):‖g p-g q‖<=1/10:=(nL ..).t ((al (s.rh A G t).gA (s.rh B G t).gA).t (by norm_num));let⟨V,A,F',H⟩:=e.2.2 (by positivity) (O.t x) (O.t x) C C (λp m q k v u ω' e B=>by let M:=E m k;rw[B] at M;simp only[<-sa];exact xW (by positivity) (K.1.mul K.2) M (E u e) (I m k) (I u e):Amb U U g (λy=>-g y) (800*(2*(8*r))));refine⟨V,A.t O,F',λp m q k=>?_⟩;let W:‖du f p z-du f q z‖<=6400*(2*(8*r)):=(kk (s.rh (A m) G t) (s.rh (A k) G t) (s.c3 _ (A k) _ t).1 K.1).t ((mm (H _ m _ k) (by norm_num)).t (lE (by ring)));let F:=rdv (s.c3 _ (A m) _ t).1 (s.c3 _ (A k) _ t).2 (c _ (A m) _ G) (c _ (A k) _ G) W;simp only[du,dv,ss] at W F;exact⟨W.t (by linarith),F.t (by linarith)⟩
lemma fan(h:Gr P D n C B Z W)(F:Qz f P A A' n T)(k:Z<=T)(w:lq T<=W)(p:X⊆A)(m:n<=T*#X)(o:0<r)(c:SV f A A' n T r):PA f X n (lq T) (10^12*r):=by
 have d:=UP.t w;obtain c|c:=c
 ·have q:=Snd (S5 h (k.t UP) w) (F.r5 UP) p (m.t (Nl _ UP)) (by bound) (Snd (S5 h k d) F.f1 (λ_ h=>h) F.o1 o c);exact q.i6 lR (by grind)
 exact(Snd (S5 h k d) F p m o c).i6 UP (by grind)
lemma Gy(h:Gr P D n C B Z W)(F:Qz f P A A' n T)(o:Z<=T)(w:lq T<=W)(p:X⊆A\/X⊆A')(k:n<=T*#X)(m:0<r)(c:SV f A A' n T r):PA f X n (lq T) (10^12*r):=p.elim (λd=>fan h F o w d k m c) (λd=>fan h F.f1 o w d k m (Or.symm c))
def Fit f(X Y:F0 C0)(a:C0) r:=∀x∈X,∀y∈Y,‖dv f x y-a*du f x y‖<=r
lemma QV(v:r<=1/2)(p:JM z)(U:‖z-a*x‖<=r)(k:‖w-a*y‖<=r)(h:x*z=y*w):‖(z+a*x)-(w+a*y)‖<=4*r^2\/‖(z+a*x)+(w+a*y)‖<=4*r^2:=by
 let q:‖(z+a*x)-(w+a*y)‖*‖(z+a*x)+(w+a*y)‖<=2*r^2:=by rw[<-nM,show(z+a*x-(w+a*y))*(z+a*x+(w+a*y))=(z-a*x)^2-(w-a*y)^2 by grind];refine(nL ..).t ?_;simp_all[norm_pow,tM,al,pl]
 let u:1/2<=‖z+a*x‖:=by let o:=nR (z-a*x) (z+a*x);rw[show z-a*x+(z+a*x)=2*z by ring,nM,Co] at o;linarith[p.L6]
 let o:1<=‖(z+a*x)-(w+a*y)‖+‖(z+a*x)+(w+a*y)‖:=by let V:=nR ((z+a*x)-(w+a*y)) ((z+a*x)+(w+a*y));rw[show z+a*x-(w+a*y)+(z+a*x+(w+a*y))=2*(z+a*x) by ring,nM,Co] at V;grind
 by_contra! m;nlinarith
lemma D6(h:KC.JL P n T K/\KC.JL P n K L)(Q:F1 f P)(q:X⊆P)(O:Y⊆P)(hd:n<=T*#X)(he:n<=T*#Y)(ho:Ap f X Y)(hr:0<r)(ha:B1 a)(ht:Fit f X Y a r):PA f X n L (520*r^2):=by
 let⟨h,S⟩:=h;rcases Lg r (1/2) with p|p
 .let g x:=s4 f x+a*f0 f x;let H x y:g x+-g y=dv f x y+a*du f x y:=by unfold g du dv;ring
  let⟨U,J,A,v⟩:=h.2.2 (by positivity) q O hd he (λx d y k z m w o s=>by grind[QV p (ho.c3 x d y k).2 (ht _ d _ k) (ht _ m _ o) (e6 Q (q d) (O k) (q m) (O o) s)]:Amb X Y g (λy=>-g y) (4*r^2));let G x (B:x∈U) y (C:y∈U):‖dv f x y- -a*du f x y‖<=8*r^2:=by grind
  let u:B1 (-a):=by rwa[B1,rm]
  let j:=J.t q;let⟨V,D,E,F⟩:=S.2.2 (by positivity) j j A A (λx d y k z m w o B=>by simp;exact UE (by positivity) u (G _ d _ k) (G _ m _ o) (e6 Q (j d) (j k) (j m) (j o) B):Amb U U (f0 f) (λy=>-f0 f y) (2*(4*(8*r^2))));refine⟨V,D.t J,E,λx d y k=>?_⟩;let O:‖du f x y‖<=2*(2*(4*(8*r^2))):=F _ d _ k;exact⟨by linarith[sN r],by linarith[nA (dv f x y) (-a*du f x y),nM (-a) (du f x y),mL u.2 O (nN _) (by norm_num),G _ (D d) _ (D k)]⟩
 exact⟨X,λ_=>id,hd.t (Nl _ (h.2.1.t S.2.1)),ho.ll.mono (by nlinarith)⟩
lemma Ap.Slp(h:Ap f X Y)(d:x∈X)(k:y∈Y):B1 (iH f x y):=let b:=du f y x;let c:=(h.f1.c3 y k x d).1;by
 apply((h.f1.c3 y k x d).2).mul;constructor<;>rw[rv]
 ·rw[<-Od ‖b‖,ld c.pos];linarith[c.h0]
 rw[iL c.pos];linarith[c.L6]
lemma jT(c:B1 a)(h:UC f r x y):‖dv f x y-a*du f x y‖<=5*r:=by apply(nL ..).t;rw[nM];exact(al h.2 (mL c.2 h.1 (nN _) (by simp))).t (lE (by ring))
lemma Ap.jG(h:Ap f X Y)(d:x∈X)(k:y∈Y)(u:S0 f X r)(v:S0 f Y r):Fit f X Y (iH f x y) (10*r):=by
 intro b o c C;let a:=iH f x y;have p:a*du f y x=dv f y x:=dm _ (h.f1.c3 _ k _ d).1.ne;have q:dv f b c-a*du f b c=(dv f b x-a*du f b x)-(dv f c y-a*du f c y):=by grind[du,dv]
 rw[q];have m:=h.Slp d k;exact((nL ..).t (al (jT m (u _ o _ d)) (jT m (v _ C _ k)))).t (by grind)
lemma Ap.AE(h:Ap f A A')(p:x∈A)(q:y∈A')(d:∀z∈X∪Y,‖TR f x y z‖<=r):Fit f X Y (iH f x y) (4*r):=by
 intro b m c C;have o:=(nL ..).t (al (d b (Fu _ m)) (d c (Fr _ C)));have u:=(h.f1.c3 _ q _ p).1;have k:TR f x y b-TR f x y c=du f y x*(dv f b c-iH f x y*du f b c):=by have d:=u.ne;unfold SH.TR iH;field_simp;unfold du dv;ring
 rw[k,nM] at o;grind[ml u.L6 (nN (dv f b c-iH f x y*du f b c))]
lemma square(h:Gr P D n C B Z W)(F:Qz f P A A' n T)(v:Z<=T)(E:LD T<=W)(Q:0<r)(hc:SV f A A' n T r):SV f A A' n (LD T) (10^29*r^2):=by have d:=u6.t E;let⟨X,u,G,o⟩:=fan h F v d (λ_ h=>h) F.main Q hc;let⟨Y,t,S,p⟩:=fan h F.f1 v d (λ_ h=>h) F.o1 Q (Or.symm hc);let⟨x,k⟩:=DN h.pos G;let⟨y,m⟩:=DN h.pos S;have O:=F.op.sub u t;let⟨U,s,q,J⟩:=D6 (S5 h (v.t u6) (UP.t E)) F.f8 (u.t F.sub) (t.t F.Yu) G S O (by bound) (O.Slp k m) (O.jG k m o p);exact Or.inl ⟨U,s.t u,q.t (Nl _ UP),J.mono (by nlinarith[sN r])⟩
section
def i1:R0:=1/10^102
def h3:R0:=1/10^100
lemma Ue(h:AK.Pq f P X A A' n T i1):Qz f P A A' n T:=by
 apply Qx (X:=X);have k:i1<=1/1000:=by unfold i1;norm_num
 exact⟨h.f8,h.sub,h.ll,h.right,h.m0,h.zm,λ_ d=>⟨(h.zero _ d).1.t k,(h.zero _ d).2.t k⟩,λ_ d=>⟨(h.o2 _ d).1.t k,(h.o2 _ d).2.t k⟩⟩
lemma ZZ{p}(h:AK.B5 f p i1 x)(d:AK.B5 f p i1 y):UC f (i1+i1) x y:=by
 let k (u:C0->C0)(m:‖u x-p‖<=i1)(o:‖u y-p‖<=i1):‖u x-u y‖<=i1+i1:=by simpa[ss] using(nL ..).t (al m o)
 exact⟨k _ h.1 d.1,k _ h.2 d.2⟩
lemma VV(h:Ap f A A')(k:x∈A)(m:y∈A')(d:UC f (i1+i1) z x):‖SH.TR f x y z‖<=h3:=by let⟨T,t⟩:=h.f1.c3 y m x k;apply(nL ..).t;rw[nM,nM];exact(al (mL T.h0 d.2 (nN _) (by simp)) (mL t.h0 d.1 (nN _) (by simp))).t (by unfold h3 i1;norm_num)
structure PAR(f:cH C0)(A A':F0 C0)(n T:N0)(r:R0)(I:Bc):Prop where
 wH:I.pG⊆A\/I.pG⊆A'
 d1:n<=T*#I.pG center:I.m5∈I.pG
 c5:S0 f I.pG (r^2)
structure T0(f:cH C0)(P A A':F0 C0)(n T:N0)(r:R0)(I J K:Bc):Prop where
 b4:Qz f P A A' n T
 pos:0<r
 L6:r<=h3
 i:PAR f A A' n T r I
 j:PAR f A A' n T r J
 k:PAR f A A' n T r K
 AE:r<=‖SH.TR f I.m5 J.m5 K.m5‖
variable{F G H':Bc}
abbrev PAR.sub(h:PAR f A A' n T r F):=h.wH.elim (λd=>d.t nB) (λd=>d.t sU)
lemma T0.rB(h:T0 f P A A' n T r F G H'):T0 f P A A' n T r G H' F:=⟨h.b4,h.pos,h.L6,h.j,h.k,h.i,by rw[<-Trc];exact h.AE⟩
lemma T0.swap(h:T0 f P A A' n T r F G H'):T0 f P A A' n T r G F H':=⟨h.b4,h.pos,h.L6,h.j,h.i,h.k,by rw[Vv,rm];exact h.AE⟩
lemma T0.sta(h:T0 f P A A' n T r F G H'):SV f A A' n T (r^2):=h.i.wH.imp (λu=>⟨_,u,h.i.d1,h.i.c5⟩) (λu=>⟨_,u,h.i.d1,h.i.c5⟩)
lemma xL(h:Gr P D n C B Z W)(hf:AK.Pq f P X A A' n T i1)(hz:Z<=T)(hw:LF (T^2)<=W):∃r I J K,T0 f P A A' n (LF (T^2)) r I J K:=by
 have t:=h.T4.t hz;have s:T<=T^2:=gw (by decide);have j:=(Ue hf).r5 s;have l:T^2<n:=by have:=h.l6;linarith[u8.t hw,h.pos]
 obtain⟨r,F,H,M⟩:=LEA (d:=λx y z=>‖SH.TR f x y z‖) h.pos ((by
  have Q:=Ue hf;let⟨x,k⟩:=DN h.pos hf.m0;let⟨y,m⟩:=DN h.pos hf.zm;refine⟨x,k,y,m,A,λ_ h=>h,A',λ_ h=>h,(Q.r5 s).main,(Q.r5 s).o1,?_⟩;intro z d;obtain d|d:=fU.1 d
  ·exact VV Q.op k m (ZZ (hf.zero _ d) (hf.zero _ k))
  dsimp only;rw[Vv,rm];exact VV Q.op.f1 m k (ZZ (hf.o2 _ d) (hf.o2 _ m))));have E:0<r:=by
  let⟨x,p,y,k,X,o,Y,G,q,O,s⟩:=H;let⟨z,m,d⟩:=EX l q x;have w:=j.f8.gen _ (j.sub p) _ (j.Yu k) _ (j.sub (o m))
   (j.op.ne p k) d (j.op.ne (o m) k).s;exact(nI.2 w).te (s z (Fu _ m))
 let L:=LD (lQ (T^2));have o:lq L<=LF (T^2):=UP;have Q:SV f A A' n L (r^2/10^12):=let a:=hz.t s;let b:=(u6.t o).t hw;by
  have o:SV f A A' n (lQ (T^2)) (10^4*r^2):=by
   let⟨x,o,y,p,X,d,Y,m,q,v,s⟩:=H;let⟨U,u,H,k⟩:=D6 (S5 h a (u4.t b)) j.f8 (d.t j.sub) (m.t j.Yu) q v
    (j.op.sub d m) (by bound) (j.op.Slp o p) (j.op.AE o p s);exact Or.inl ⟨U,u.t d,H,k.mono (by nlinarith[sN r])⟩
  refine(square h (j.r5 UP) (a.t UP) b (by bound) o).i6 lR ?_;have p:=pl E.le F 2;have d:=ml p (sN r);unfold h3 at d;norm_num at d;linarith[d,sN r]
 have hd:T^2<=L:=UP.t u4;have u:=(hz.t s).t hd;have d:=j.r5 hd;let⟨V,hv,hv',hv''⟩:=Gy h d u (o.t hw)
  (Or.inl (λ_ h=>h)) d.main (by bound) Q;let⟨Y,hy,hy',hy''⟩:=Gy h d u (o.t hw)
  (Or.inr (λ_ h=>h)) d.o1 (by bound) Q;let⟨x,hx'⟩:=DN h.pos hv';let⟨y,m⟩:=DN h.pos hy';let⟨U,O,hu'',hc'⟩:=(let b:=(Ue hf);let c:=h.pos;let e:=t;let i:=hy m;show ∃U,(U⊆A\/U⊆A')/\n<=T^2*#U/\∀z∈U,r<=‖SH.TR f x y z‖ by
  let g (z:C0):=‖SH.TR f x y z‖<r;rcases Ji (p:=g) b.main e with k|k
  ·rcases Ji (p:=g) b.o1 e with o|o
   ·let⟨a,m⟩:=DN c k;let⟨z,d,q⟩:=fe (A.filter g∪A'.filter g)
     (λz=>‖SH.TR f x y z‖) ⟨a,Fu _ m⟩;have v:=(fU.1 d).elim (λb=>(Fm.1 b).2)
     (λb=>(Fm.1 b).2);exact(v.ng (M _ ⟨x,(hv hx'),y,i,_,Ff ..,_,Ff ..,k,o,q⟩)).elim
   exact⟨_,Or.inr (Ff ..),o,λ_ d=>ln (Fm.1 d).2⟩
  exact⟨_,Or.inl (Ff ..),k,λ_ d=>ln (Fm.1 d).2⟩);let⟨S,p,k,q⟩:=Gy h d u (o.t hw) O
  (hu''.t (Nl _ hd)) (by bound) Q;let⟨z,hz'⟩:=DN h.pos k;have v:10^12*(r^2/10^12)<=r^2:=by grind
 refine⟨r,⟨V,x⟩,⟨Y,y⟩,⟨S,z⟩,j.r5 u8,E,F,⟨Or.inl hv,hv'.t (Nl _ o),hx',hv''.mono v⟩,⟨Or.inr hy,hy'.t (Nl _ o),m,hy''.mono v⟩,⟨O.imp (λh=>p.t h) (λh=>p.t h),k.t (Nl _ o),hz',q.mono v⟩,hc' z (p hz')⟩
end
end
section
variable{P X Y U V A E:F0 C0}{n C B T K L H M N Z W:N0}{D:F0 R0}{i j:P1}{I J H':Bc}{x y z w a b c e:C0}{r s t:R0}{g l:C0->C0}{f:cH C0}{d:C0->C0->R0}{m i₀ j₀ k p:N0}{u v:R0}
def s3(f:cH C0) x y:=max ‖du f x y‖ ‖dv f x y‖
lemma szl:s3 f x y<=t↔UC f t x y:=mx
lemma szn f x y:0<=s3 f x y:=lX (nN _)
lemma Ap.qi(h:Ap f A E):S0 f (A∪E) 2:=by
 intro x o y q;rcases fU.1 o with o|o<;>rcases fU.1 q with q|q
 ·exact h.ll.mono (by norm_num) _ o _ q
 ·exact⟨(h.c3 _ o _ q).1.h0,(h.c3 _ o _ q).2.h0⟩
 ·exact⟨(h.f1.c3 _ o _ q).1.h0,(h.f1.c3 _ o _ q).2.h0⟩
 exact h.right.mono (by norm_num) _ o _ q
def sh(f:cH C0) I J H' x y:=max ‖bl f I J x y‖ ‖bl f I H' x y‖
lemma Wc f I J H' x y:sh f I J H' x y=sh f I H' J x y:=xc ..
structure GG(d:C0->C0->R0):Prop where
 zero:∀x,d x x=0
 swap:∀x y,d x y=d y x
 T8:∀x y z,d x z<=d x y+d z y
lemma tk f I J H':GG (sh f I J H'):=by
 constructor
 ·intro x;simp[sh,bl,du,dv]
 ·intro x y;unfold sh;grind[bw,rm]
 intro x y z;let h (K:Bc):bl f I K x z=bl f I K x y-bl f I K z y:=by unfold bl du dv;ring
 unfold sh;rw[h J,h H'];exact mX ((nL ..).t (al (lM ..) (lM ..))) ((nL ..).t (al (lr ..) (lr ..)))
lemma Dh f I J H' x y:0<=sh f I J H' x y:=lX (nN _)
lemma Td(h:‖x‖<=2)(o:‖y‖<=r)(q:‖z‖<=2)(W:‖w‖<=r):‖x*y+z*w‖<=4*r:=by refine(nR ..).t ?_;rw[nM,nM];exact(al (mL h o (nN _) (by simp)) (mL q W (nN _) (by simp))).t (lE (by ring))
abbrev T0.e3(h:T0 f P A E n T r I J H'):=h.b4.op.qi _ (h.i.sub h.i.center) _ (h.j.sub h.j.center)
lemma T0.l7(h:T0 f P A E n T r I J H') x y:r*s3 f x y<=4*sh f I J H' x y:=by
 let⟨t,S⟩:=h.e3;let⟨o,q⟩:=h.swap.rB.e3;have G:‖bl f I J x y‖<=sh f I J H' x y:=lM ..;have O:‖bl f I H' x y‖<=sh f I J H' x y:=lr ..;apply lT (ml h.AE (szn ..));rw[s3,mul_max_of_nonneg _ _ (nN _),<-nM,<-nM];apply mX
 ·rw[show SH.TR f I.m5 J.m5 H'.m5*du f x y=du f I.m5 J.m5*bl f I H' x y-du f I.m5 H'.m5*bl f I J x y by unfold bl SH.TR du dv;ring,sa,<-nU];grind[rm,Td]
 rw[show SH.TR f I.m5 J.m5 H'.m5*dv f x y=dv f I.m5 H'.m5*bl f I J x y-dv f I.m5 J.m5*bl f I H' x y by unfold bl SH.TR du dv;ring,sa,<-nU];grind[rm,Td]
abbrev T0.sub(h:T0 f P A E n T r I J H'):=h.i.wH.elim (λF=>F.t h.b4.sub) (λF=>F.t h.b4.Yu)
lemma T0.vK(h:T0 f P A E n T r I J H')(S:x∈I.pG)(Y:y∈I.pG)(G:z∈J.pG):‖Dd f x y z-bl f I J x y‖<=sh f I J H' x y/100:=by let O {x:C0}(q:x∈I.pG):=h.i.c5 _ q _ h.i.center;let⟨l,m⟩:=h.j.c5 _ G _ h.j.center;rw[Dd,h.b4.f8.Sq (h.sub S) (h.rB.sub G),h.b4.f8.Sq (h.sub Y) (h.rB.sub G)];rw[show du f x z*dv f x z-du f y z*dv f y z-bl f I J x y=(dv f x I.m5-dv f z J.m5)*du f x y+(du f y I.m5-du f z J.m5)*dv f x y by unfold bl du dv;ring];let q:=(nL ..).t (al (O S).2 m);let b:=(nL ..).t (al (O Y).1 l);let u:‖du f x y‖<=s3 f x y:=lM ..;have v:‖dv f x y‖<=s3 f x y:=lr ..;apply(nR ..).t;rw[nM,nM];apply(al (mL q u (nN _) (by bound)) (mL b v (nN _) (by bound))).t;have o:=ml h.L6 (Dh f I J H' x y);unfold h3 at o;linarith[(mm (h.l7 x y) h.pos.le),o,Dh f I J H' x y]
lemma T0.wk(h:T0 f P A E n T r I J H')(q:x∈I.pG)(G:y∈I.pG)(O:z∈J.pG):‖Dd f x y z‖<=2*sh f I J H' x y:=by let o:=norm_sub_norm_le (Dd f x y z) (bl f I J x y);have u:‖bl f I J x y‖<=sh f I J H' x y:=lM ..;linarith[o,h.vK q G O,u,Dh f I J H' x y]
def c6(b:Bool)(x:C0):R0:=if b then x.re else x.im
lemma QO b x y:c6 b (x-y)=c6 b x-c6 b y:=by cases b<;>rfl
lemma jP b x:|c6 b x|<=‖x‖:=by
 cases b
 ·exact Ci _
 exact Ca _
def Ris(f:cH C0)(X:F0 C0) x y t:=∃b,∀z∈X,t<=c6 b (f.L4 (s0 (x,z)))-c6 b (f.L4 (s0 (y,z)))
def O0 f X x y t:=Ris f X x y t\/Ris f X y x t
lemma T0.ldn(h:T0 f P A E n T r I J H')(S:x∈I.pG)(F:y∈I.pG)(G:sh f I J H' x y<=‖bl f I J x y‖):O0 f J.pG x y (sh f I J H' x y/3):=by
 have O:∃b,sh f I J H' x y/2<=|c6 b (bl f I J x y)|:=by
  have hu:=G.t (Cl _);by_cases t:sh f I J H' x y/2<=|(bl f I J x y).re|
  ·aesop
  exact⟨false,show _<=|(bl f I J x y).im|by grind⟩
 let⟨b,q⟩:=O;have s (z:C0)(o:z∈J.pG):=(jP b _).t (h.vK S F o);simp[QO,Dd,aL] at s;obtain j|j:=Lt 0 (c6 b _)
 ·rw[ao j] at q;exact Or.inl ⟨b,λz o=>by grind⟩
 rw[abs_of_nonpos j] at q;exact Or.inr ⟨b,λz o=>by grind⟩
structure Qn(f:cH C0)(A E:F0 C0)(n K:N0)(t:R0):Prop where
 h5:SV f A E n K t
 L6:∀s,SV f A E n K s->t<=s
lemma PA.r2(h:PA f X n K t)(H:0<n):∃x∈X,∃y∈X,PA f X n K (s3 f x y)/\s3 f x y<=t:=by let⟨U,u,c,r⟩:=h;let o:=DN H c;let⟨i,p,S⟩:=fe _ (λi=>s3 f i.1 i.2) (o.product o);let⟨q,G⟩:=Fp.1 p;exact⟨i.1,u q,i.2,u G,⟨U,u,c,λa o b O=>szl.1 (S (a,b) (Fp.2 ⟨o,O⟩))⟩,szl.2 (r _ q _ G)⟩
lemma PA.p7(h:PA f X n K t)(q:K<n)(F:F1 f P)(G:X⊆P):0<t:=by let⟨U,u,c,r⟩:=h;let⟨x,o⟩:=DN (NZ q) c;let⟨y,O,S⟩:=EX q c x;apply lO (nI.2 (sn.2 ?_)) (r _ o _ O).1;exact λh=>S (F.fst (G (u o)) (G (u O)) h)
lemma SV.qL(h:SV f A E n K t)(p:0<n):∃w,Qn f A E n K w:=by let M:=((A∪E)×ˢ (A∪E)).image (λi=>s3 f i.1 i.2);let⟨r,P,G⟩:=Ka (H:=SV f A E n K) (M:=M) ⟨t,h⟩ (by
 rintro u (F|F)
 ·let⟨x,O,y,S,o,q⟩:=PA.r2 F p;exact⟨_,Fi.2 ⟨(x,y),Fp.2 ⟨Fu _ O,Fu _ S⟩,rfl⟩,Or.inl o,q⟩
 let⟨x,O,y,S,o,q⟩:=PA.r2 F p;exact⟨_,Fi.2 ⟨(x,y),Fp.2 ⟨Fr _ O,Fr _ S⟩,rfl⟩,Or.inr o,q⟩);tauto
lemma Qn.pos(q:Qn f A E n K t)(F:Qz f P A E n T)(o:K<n):0<t:=q.h5.elim (λh=>h.p7 o F.f8 F.sub) (λh=>h.p7 o F.f8 F.Yu)
lemma Qn.Kw(F:Qn f A E n K t)(hn:0<n)(Q:U⊆A\/U⊆E)(hr:∀x∈U,∀y∈U,s3 f x y<t):K*#U<n:=by by_contra! h;have O:=DN hn h;let⟨i,T,s⟩:=fe _ (λi=>s3 f i.1 i.2) (O.product O);let⟨q,G⟩:=Fp.1 T;have S:=λx q y G=>szl.1 (s (x,y) (Fp.2 ⟨q,G⟩));exact(hr _ q _ G).ng (F.L6 _ (Q.imp (λo=>⟨U,o,h,S⟩) (λo=>⟨U,o,h,S⟩)))
def HL(d:C0->C0->R0) X n K L s:=∀Y⊆X,n<=K*#Y->∃U⊆Y,n<=L*#U/\∀x∈U,∀y∈U,d x y<=s
lemma T0.h4(F:T0 f P A E n T r I J H')(h:Gr P D n C B Z W)(O:Z<=K)(Q:LF K<=W)(q:T<=K)(ht:0<t)(hq:Qn f A E n K t):HL (sh f I J H') I.pG n K (LF K) (10^42*t^2):=by intro X G s;have o:=square h (F.b4.r5 q) O (u4.t Q) ht hq.h5;let⟨U,j,k,L⟩:=Gy h (F.b4.r5 (q.t u4)) (O.t u4) (u6.t Q) (F.i.wH.imp (λh=>G.t h) (λh=>G.t h)) (s.t (Nl _ u4)) (by bound) o;refine⟨U,j,k.t (Nl _ u6),?_⟩;intro x S y l;apply(mX (Td F.e3.1 (lr ..) F.e3.2 (lM ..)) (Td F.swap.rB.e3.1 (lr ..) F.swap.rB.e3.2 (lM ..)):sh f I J H' x y<=4*s3 f x y).t;linarith[szl.2 (L _ S _ l),sN t]
section
variable{R G:N0}{F:N0->R0}
def i0(d:C0->C0->R0)(X:F0 C0) t x:=X.filter (λy=>d x y<=t)
lemma iQ d X x(h:s<=t):#(i0 d X s x)<=#(i0 d X t x):=Fc (monotone_filter_right _ λ_ _ o=>o.t h)
def Lst d X(G:N0) s x:=2*#(i0 d X (s/G) x)<=#(i0 d X (G*s) x)
def G0(d:C0->C0->R0)(X:F0 C0)(G:N0) s:=∀x∈X,∀y∈X,d x y<=G*s/2->d x y<=2*s/G
def kI d(X:F0 C0) G s:=X.filter (λx=>¬Lst d X G s x)
lemma G0.sub(h:G0 d X G s)(u:U⊆X):G0 d U G s:=λx o y q=>h x (u o) y (u q)
lemma Vn(g:4<=G)(S:0<=s):4*(s/G)<=G*s/2:=by let h:(4:R0)<=G:=mod_cast g;rw[<-md,dD (by grind:0<(G:R0)) (by simp)];bound
lemma GG.eR(h:GG d)(g:4<=G)(H:0<=s)(O:d x y<=G*s/2):i0 d X (s/G) x∪i0 d X (s/G) y⊆i0 d X (G*s) x:=by
 let S:=Vn g H;let hu:0<=s/G:=by bound
 intro z o;obtain o|o:=fU.1 o
 ·let⟨o,O⟩:=Fm.1 o;exact Fm.2 ⟨o,by grind⟩
 let⟨o,q⟩:=Fm.1 o;rw[h.swap y z] at q;exact Fm.2 ⟨o,(h.T8 _ y _).t (by grind)⟩
lemma GG.KB(h:GG d) X(g:4<=G)(H:0<=s):G0 d (kI d X G s) G s:=by
 intro x p y Y O;let a:=(Fm.1 p).2;have b:=(Fm.1 Y).2;unfold Lst at a b;by_contra! hh;have u:Ds (i0 d X (s/G) x) (i0 d X (s/G) y):=by refine FD.2 ?_;intro z Z S;rw[md] at hh;exact hh.ng ((h.T8 _ z _).t (by linarith[(Fm.1 Z).2,(Fm.1 S).2]))
 have o:=Fc (h.eR (X:=X) g H O);rw[h.swap] at O;have q:=Fc (h.eR (X:=X) g H O);grind[fD]
def TH d(X:F0 C0) n L t:=X.filter (λx=>L*#(i0 d X t x)<n)
structure DM(G N:N0)(F:N0->R0)(s t:R0):Prop where
 h0:∀i<N,G*F i<=t
 L6:∀i<N,s<=F i/G
 sep:∀i,G*F (i+1)<=F i/G
lemma DM.mul(h:DM G N F s t)(g:4<=G)(H:0<s) d X(x:C0)(o:m<=N):2^#((range m).filter (λi=>Lst d X G (F i) x))*#(i0 d X (if m=0 then t else F (m-1)/G) x)<=#X:=by induction m with
 |zero=>grind[i0]
 |succ m ih=>
  let S:G*F m<=(if m=0 then t else F (m-1)/G):=by
   split
   ·exact h.h0 _ o
   ·cases m with
    |zero=>contradiction|succ m=>exact h.sep m
  let u:=iQ d X x S;let p:=H.le.t (h.L6 m o);let l:=iQ d X x (show F m/G<=G*F m by let hh:=Vn g (by simpa using(ld (mod_cast(by omega))).1 p);grind);rw[fF,sum_range_succ,<-fF,iN (tn m),Nat.succ_sub_one];apply lT _ (ih (aE o));split
  ·rename_i q;rw[ps,ma];exact Nm _ (lT q u)
  rw[aZ];exact Nm _ (l.t u)
def zi d(X:F0 C0) G t:=#(X.filter (Lst d X G t))
def yX d X G R N(F:N0->R0):=(range N).filter (λi=>#X<R*zi d X G (F i))
lemma DM.skip(h:DM G N F s t)(Q:4<=G)(hs:0<s)(q:0<n)(hx:#X<=n)(o:n<=T*#X)(hy:X⊆Y)(ha:HL d Y n K L s)(hk:8*R*T<=K)(hl:8*R*gS L<=N):4*#(yX d X G R N F)<=N:=by
 have J:=Ng (q.te o);have O:=Ns (q.te o);have j:8*R*#(TH d X n L s)<=#X:=by apply No _ J;rw[<-ma,mC T];exact(Nl _ hk).t ((by by_contra! O;let⟨U,k,l,S⟩:=ha _ ((Ff ..).t hy) O;let⟨x,o⟩:=DN q l;exact(Fm.1 (k o)).2.ng (l.t (Nm _ (Fc (λy q=>Fm.2 ⟨(Fm.1 (k q)).1,S x o y q⟩)))):K*#(TH d X n L s)<n).le.t o)
 have A:#(yX d X G R N F)*#X<=R*∑i∈range N,zi d X G (F i):=by rw[<-sm,<-FN,fm];exact(Fs (λi hi=>(Fm.1 hi).2.le)).t (sO (Ff ..))
 have k:=Nm 8 (A.t (Nm R (by
  unfold zi;simp only[fF];rw[fT];have O (x)(o:x∈X):∑i∈range N,(if Lst d X G (F i) x then 1 else 0:N0)<=gS L+(if x∈TH d X n L s then 1 else 0)*N:=by
   rw[<-fF];split
   ·rw[oM];exact lT ((FF ..).t (cr N).le) (ND ..)
   rw[zero_mul,aZ];let a:=o;let b:x∉TH d X n L s:=‹_›;by_cases B:N=0
   ·bound
   have O:=h.mul Q hs d X x lR;rw[iN B] at O;have l:n<=L*#(i0 d X (F (N-1)/G) x):=lT (ln λo=>b (Fm.2 ⟨a,o⟩)) (Nm _ (iQ d X x (h.L6 _ (by omega))));have J:=Ns (q.te l);by_contra! o;exact(log_lt_self L).ng ((NL (by decide:0<2) o.le).t (NO (O.t (hx.t l)) J))
  have q:=Fs O;rw[Fd,FN,sm,<-sM,<-fF,fQ,inter_eq_right.2 (show TH d X n L s⊆X from Ff ..)] at q;simpa only[TH,fF] using q:∑i∈range N,zi d X G (F i)<=#X*gS L+#(TH d X n L s)*N)));nlinarith
lemma ZL{a b c}(S:0<N)(q:4*#a<=N)(O:4*#b<=N)(hc:4*#c<=N):∃i<N,i∉a/\i∉b/\i∉c:=by grind[eM (show #(a∪b∪c)<#(range N) by grind)]
def Rtn(X U:F0 C0) R:=U⊆X/\(R-1)*#X<=R*#U
lemma yX.Gt(h:i₀∉yX d X G R N F)(i:i₀<N):Rtn X (kI d X G (F i₀)) R:=by refine⟨Ff ..,?_⟩;let O:=ln λo=>h (Fm.2 ⟨FR.2 i,o⟩);let o:zi d X G (F i₀)+#(kI d X G (F i₀))=#X:=FA _;have q:=cA (R*·) o;rw[mA] at q;rw[Nat.sub_mul,oM];omega
def ph(G i:N0):R0:=1/(G:R0)^i
lemma PP(hg:0<G) i:0<ph G i:=by unfold ph;bound
lemma zh(g:1<G){i j}:ph G i<=ph G j↔j<=i:=by rw[ph,ph,one_div_le_one_div (by bound) (by bound),pow_le_pow_iff_right₀ (mod_cast g)]
lemma PW(hg:0<G) i:G*ph G (i+1)=ph G i:=by
 let h:0<(G:R0):=by bound
 unfold ph;grind
lemma yK(hg:4<=G)(O:0<t)(S:t<=1)(Q:0<=s)(hh:s*(G:R0)^(2*N+3)<=t):∃j,DM G N (λi=>ph G (j+2+2*i)) s t:=by
 have o:1<(G:R0):=mod_cast(by omega);have T:0<G:=by omega
 have h:0<(G:R0):=by bound
 let⟨j,J,q⟩:=exists_nat_pow_near ((one_le_div O).2 S) o;rw[ld O] at J;rw[dI O] at q;refine⟨j,?_,?_,?_⟩
 ·intro i K;rw[show j+2+2*i=j+1+2*i+1 by omega,PW T];exact((zh (by omega:1<G)).2 (by omega:j+1<=j+1+2*i)).t ((di (by bound)).2 (by grind))
 ·intro i K;rw[ph,ld h,ld (by bound),ma,<-pS];rw[show j+2+2*i+1=2*i+3+j by omega,pa,<-ma];have k:=mm (pL o.le (show 2*i+3<=2*N+3 by omega)) Q;exact(ml (k.t hh) (by simp)).t (by rwa[mC])
 intro i;rw[show j+2+2*(i+1)=(j+2+2*i+1)+1 by omega,PW T,ld h,mC,PW T]
def Tl R K:=8*R*gS (LF K)
def bd G R:=200+2*G*(16*R*2^120+3)
section
variable{T₀ T₁:N0}{π:N0->N0}
def VQ(G R K:N0):R0:=1/(K:R0)^(bd G R*2)
lemma RIC(g:4<=G)(k:2<=K)(H:0<r)(o:r<=h3)(q:0<t)(h:t<=r^2)(S:t<=VQ G R K):∃j,DM G (Tl R K) (λi=>ph G (j+2+2*i)) (10^42*t^2) (r*t/100):=by
 have p:(0:R0)<K:=by bound
 have he:r<=1:=o.t (by unfold h3;norm_num);have u:t<=1:=h.t (by nlinarith);apply yK g (by bound) (by nlinarith) (by bound);have w:t*(K:R0)^bd G R<=r:=by rw[VQ,ld (by bound),pM] at S;nlinarith
 have O:(10:R0)^44*G^(2*Tl R K+3)<=(K:R0)^bd G R:=by exact_mod_cast(by
  let p:0<K:=by omega
  let u:2^gS K<=K^2:=by rw[gS,ps,mC,sq];exact NM k (Nw _ p.ne')
  let v:G^gS K<=K^(2*G):=by apply(Np (Nf (n:=G)).le _).t;rw[<-pM,mC G,pM,pM];bound
  let S:=(Sign.LN (LZ p)).t (Lb.Lw _ (by decide));let O:2*Tl R K+3<=gS K*(16*R*2^120+3):=by unfold Tl;have q:1<=gS K:=Nc _;nlinarith[Nm (16*R) S,q]
  rw[bd,pa K,pM _ (2*G)];apply NM (lT (by decide:10^44<=2^200) (Np k _));by_cases g:G=0
  ·omega
  apply(NL (nZ g) O).t;rw[pM];exact Np v _)
 nlinarith
structure SLT(G:N0)(r t:R0)(k:N0):Prop where
 h0:G*ph G k<=r*t/100
 L6:10^42*t^2<=ph G k/G
structure ZC(G R:N0)(d:C0->C0->R0)(X:F0 C0)(k:N0)(U:F0 C0):Prop where
 Gt:Rtn X U R
 KB:G0 d U G (ph G k)
lemma T0.skip(g:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W)(z:Z<=K)(w:LF K<=W)(k:T₀<=K)(H:0<t)(Q:Qn f A E n K t)(q:4<=G)(m:DM G (Tl R K) F (10^42*t^2) (r*t/100))(O:8*R*T<=K)(o:X⊆I.pG)(S:n<=T*#X):4*#(yX (sh f I J H') X G R (Tl R K) F)<=Tl R K:=m.skip q (by bound) h.pos ((Fc (o.t g.sub)).t h.uP.basic.s3.le) S o (g.h4 h z w k H Q) O lR
lemma yX.uT(h:i₀∉yX d X G R N (λi=>ph G (k+2+2*i)))(H:i₀<N)(o:GG d)(g:4<=G):∃V,ZC G R d X (k+2+2*i₀) V:=⟨_,yX.Gt h H,o.KB _ g (PP (by omega) _).le⟩
lemma T0.RND(Q:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W)(hz:Z<=K)(hw:LF K<=W)(hk:T₀<=K)(ht:0<t)(hq:Qn f A E n K t)(q:4<=G)(hl:t<=VQ G R K)(hR:8*R*T<=K)(hr:0<R)(hx:X⊆I.pG)(hd:n<=T*#X)(hy:Y⊆J.pG)(he:n<=T*#Y)(hu:U⊆H'.pG)(ha:n<=T*#U):∃k V V' o,SLT G r t k/\ZC G R (sh f I J H') X k V/\ZC G R (sh f J H' I) Y k V'/\ZC G R (sh f H' I J) U k o:=by let⟨k,s⟩:=RIC q (h.T4.t hz) Q.pos Q.L6 ht (hq.L6 _ (Q.sta.i6 hk lR):t<=r^2) hl;have j:0<Tl R K:=nP (by omega) (Nc _);let⟨i,L,S,l,a⟩:=ZL j (Q.skip h hz hw hk ht hq q s hR hx hd) (Q.rB.skip h hz hw hk ht hq q s hR hy he) (Q.rB.rB.skip h hz hw hk ht hq q s hR hu ha);let⟨V,b⟩:=yX.uT S L (tk ..) q;let⟨V',c⟩:=yX.uT l L (tk ..) q;let⟨o,O⟩:=yX.uT a L (tk ..) q;exact⟨_,V,V',o,(⟨s.h0 _ L,s.L6 _ L⟩),b,c,O⟩
def Jr R T₀ n m(X:F0 C0):=(R-1)^m*n<=R^m*T₀*#X
def ZR R T₀ T m:=∀i≤ m,R^i*T₀<=(R-1)^i*T
lemma Jr.step(h:Jr R T₀ n m X)(u:Rtn X U R):Jr R T₀ n (m+1) U:=by unfold Jr;rw[pS,pS,ma];apply lT (Nm _ h);exact(lE (by ring)).t ((Nm (R^m*T₀) u.2).t (lE (by ring)))
lemma Jr.d1(h:Jr R T₀ n i₀ X)(o:2<=R)(u:ZR R T₀ T m)(i:i₀<=m):n<=T*#X:=by apply No _ (pP (show 0<R-1 by omega) i₀);grind[h.t (Nl _ (u _ i))]
lemma rsr(q:2<=R)(h:2*k<=R)(O:2<=Z)(o:m<=k*gS Z) T₀:ZR R T₀ (T₀*Z^2) m:=by
 intro i T;let t:2^gS Z<=Z^2:=by rw[gS,ps,mC,sq];exact NM O (Nw _ (by omega))
 rw[mC T₀,<-ma]
 exact Nl _ (((by have S:=Np (show R^k<=(R-1)^k*2 by
  have p:(0:R0)<R:=by bound
  have S:(2:R0)<=R:=mod_cast q;have hh:(2:R0)*k<=R:=mod_cast h;have s:-(2:R0)<=-1/R:=(ld p).2 (by grind);have q:=one_add_mul_le_pow s k;have h:(1:R0)/2<=(1+-1/R)^k:=by
   apply lT _ q;rw[<-md];have u:-(1:R0)/2<=k*(-1)/R:=by rw[dD (by simp) p];grind
   grind
  rw[show(1:R0)+-1/R=(R-1)/R by field_simp;ring,div_pow,dD (by simp) (by bound),oM] at h;have u:(R:R0)-1=↑(R-1:N0):=by aesop
  rw[u] at h;exact_mod_cast h) (gS Z);rw[<-pM,mP,<-pM] at S;let⟨j,o⟩:=Nat.exists_eq_add_of_le (T.t o);rw[o,pa,pa] at S;apply NO _ (pP (show 0<R-1 by omega) j);rw[mR _ _];exact(Nm _ (Np (by omega:R-1<=R) j)).t S:R^i<=(R-1)^i*2^(gS Z))).t (Nm _ t))
structure PQ(G R T₀ T T₁ m Z W:N0):Prop where
 bC:4<=G
 uT:2<=R
 ini:Z<=T₀
 den:T₀<=T
 bF:T<=T₁
 kI:8*R*T<=T₁
 sav:ZR R T₀ T m
 eZa:LF (tW T₁ m)<=W
def jA f A E G R T₁ n m:=∀i,0< i->i<=m->SV f A E n (tW T₁ i) (VQ G R (tW T₁ i))
def JS f A E G T₁ n m r(π:N0->N0):=∀i,0< i->i<=m->∃t,Qn f A E n (tW T₁ i) t/\0<t/\SLT G r t (π i)
structure SQ(d:C0->C0->R0)(Y X:F0 C0)(G R T₀ n m:N0)(π:N0->N0):Prop where
 sub:X⊆Y
 qc:Jr R T₀ n m X
 g6:∀i,0< i->i<=m->G0 d X G (ph G (π i))
def eZb(π:N0->N0) j k i:=if i=j then k else π i
lemma SQ.bgn d(h:n<=T₀*#X) G R π:SQ d X X G R T₀ n 0 π:=⟨λ_ h=>h,by simpa[Jr,pz,oM] using h,λi hi o=>by omega⟩
lemma SQ.step(h:SQ d Y X G R T₀ n m π)(c:ZC G R d X k U):SQ d Y U G R T₀ n (m+1) (eZb π (m+1) k):=by
 refine⟨c.Gt.1.t h.sub,h.qc.step c.Gt,?_⟩;intro i H o;unfold eZb;split
 ·exact c.KB
 exact(h.g6 i H (by omega)).sub c.Gt.1
lemma T0.rnd(g:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W)(p:PQ G R T₀ T T₁ m Z W)(a:jA f A E G R T₁ n m)(H:i₀<=m):∃Q X Y U,JS f A E G T₁ n i₀ r Q/\SQ (sh f I J H') I.pG X G R T₀ n i₀ Q/\SQ (sh f J H' I) J.pG Y G R T₀ n i₀ Q/\SQ (sh f H' I J) H'.pG U G R T₀ n i₀ Q:=by induction i₀ with
 |zero=>exact⟨λ_=>0,_,_,_,λi H hh=>by omega,SQ.bgn _ g.i.d1 ..,SQ.bgn _ g.j.d1 ..,SQ.bgn _ g.k.d1 ..⟩
 |succ i ih=>
  let o:=aE H;let⟨Q,X,Y,U,w,x,y,K⟩:=ih o;have q:=p.den.t p.bF;have O:=p.ini.t q;let b:0<T₁:=lO (by decide) (h.T4.t O);let S:=a (i+1) (Nc _) H;let⟨t,u⟩:=S.qL h.pos;let l:=u.pos g.b4 (h.sZb p.eZa b H);let⟨k,V,V',V'',s,c,z,v⟩:=g.RND h (O.t Ts) ((Qm (Tm b H)).t p.eZa) (q.t Ts) l u p.bC (u.L6 _ S) (p.kI.t Ts) (lO (by decide) p.uT) x.sub (x.qc.d1 p.uT p.sav o) y.sub (y.qc.d1 p.uT p.sav o) K.sub (K.qc.d1 p.uT p.sav o);refine⟨_,_,_,_,?_,x.step c,y.step z,K.step v⟩;intro j d hh;by_cases e:j=i+1
  ·subst j;exact⟨_,u,l,by rw[eZb,ip rfl];exact s⟩
  simp[eZb,iN e];exact w j d (by omega)
def Zn(d:C0->C0->R0)(X:F0 C0)(G:N0) s x:={y|x∈X/\y∈X/\d x y<=G*s/2}
def zN d X G(π:N0->N0) i x:=if i=0 then(∅:Set C0) else Zn d X G (ph G (π i)) x
lemma zE(O:GG d)(g:4<=G)(P:0<=s)(h:G0 d X G s)(H:x∈X)(Y:y∈X):Zn d X G s x=Zn d X G s y↔d x y<=G*s/2:=by
 constructor
 ·intro S;have u:y∈Zn d X G s y:=⟨Y,Y,by rw[O.zero];bound⟩;rw[<-S] at u;exact u.2.2
 have p {a b z:C0}(ha:a∈X)(hb:b∈X)(S:d a b<=G*s/2)(Q:z∈Zn d X G s a):z∈Zn d X G s b:=by refine⟨hb,Q.2.1,(O.T8 _ a _).t ?_⟩;rw[O.swap b,O.swap z];have o:=h _ ha _ hb S;have q:=h _ ha _ Q.2.1 Q.2.2;rw[md] at o q;linarith[o,q,Vn g P]
 intro S;ext z;exact⟨p H Y S,p Y H (by rwa[O.swap])⟩
lemma zF(q:GG d)(g:4<=G)(Q:0<=s)(T:0<=t)(p:t<=s)(h:G0 d X G s)(U:G0 d X G t)(O:Zn d X G t x=Zn d X G t y):Zn d X G s x=Zn d X G s y:=by
 have P {a b:C0}(ha:a∈X)(hl:Zn d X G t a=Zn d X G t b):b∈X:=by have u:a∈Zn d X G t a:=⟨ha,ha,by rw[q.zero];bound⟩;rw[hl] at u;exact u.1
 by_cases H:x∈X
 ·have o:=P H O;exact(zE q g Q h H o).2 (((zE q g T U H o).1 O).t (dL (mm p (by simp)) (by simp)))
 grind[Zn]
lemma PQ.top(p:PQ G R T₀ T T₁ m Z W):T₀<=T₁:=p.den.t p.bF
lemma PQ.root(p:PQ G R T₀ T T₁ m Z W):Z<=T₁:=p.ini.t p.top
lemma PQ.pos(p:PQ G R T₀ T T₁ m Z W)(h:2<=Z):0<T₁:=lO (by simp) (h.t p.root)
lemma PQ.pZa(p:PQ G R T₀ T T₁ m Z W):0<G:=lO (by simp) p.bC
lemma PQ.cT(p:PQ G R T₀ T T₁ m Z W)(h:2<=Z)(i:i₀<=m):LF (tW T₁ i₀)<=W:=(Qm (Tm (p.pos h) i)).t p.eZa
lemma JS.mono(o:JS f A E G T₁ n m r π)(hg:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W)(Q:PQ G R T₀ T T₁ m Z W)(hi:0< i₀)(hij:i₀<=j₀)(hj:j₀<=m):π i₀<=π j₀:=by
 obtain j|S:=hij.eq_or_lt
 ·rw[j]
 have K:=Q.pos h.T4;let⟨s,k,L,q⟩:=o _ hi (S.le.t hj);let⟨t,l,a,O⟩:=o _ (hi.t S) hj;have b:=u4.t (Q.cT h.T4 (S.le.t hj));have j:=square h (hg.b4.r5 (Q.top.t Ts)) (Q.root.t Ts) b L k.h5;apply let d:=q;let e:=O;let g:=Q.bC;let i:=hg.L6;let u:=a;λ(q:t<=10^29*s^2)=>by
  have p:0<G:=by omega
  have v:(1:R0)<=G:=mod_cast(show 1<=G by omega);apply(zh (by omega:1<G)).1;apply lT (Lf (PP p _).le v);apply e.h0.t;apply lT _ (DL (PP p (π i₀)).le v);apply lT _ d.L6;linarith[(MO u.le (i.t (by unfold h3;norm_num))),q,sN s]
 have c:=u4.t ((gw (by decide:0<2)).t ((Tx K i₀).t (Tm K S)));exact l.L6 _ (j.i6 c lR)
lemma SQ.TQ(O:SQ (sh f I J H') I.pG X G R T₀ n m π)(hg:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W)(Q:PQ G R T₀ T T₁ m Z W)(q:JS f A E G T₁ n m r π)(hi:0< i₀)(o:i₀<=m):TK X (zN (sh f I J H') X G π i₀) n (tW T₁ i₀) (LF (tW T₁ i₀)):=by let⟨t,S,s,j⟩:=q _ hi o;rw[show zN _ X G π i₀=Zn (sh f I J H') X G _ by funext x;rw[zN,iN hi.ne']];exact(let a:=ph G (π i₀);let b:=(PP Q.pZa _).le;let c:=O.g6 _ hi o;let e:=hg.h4 h (Q.root.t Ts) (Q.cT h.T4 o) (Q.top.t Ts) s S;let g:=O.sub;show TK X _ n _ _ by intro V K k;let⟨U,L,q,l⟩:=e V (K.t g) k;refine⟨U,L,q,?_⟩;intro x g y O;exact(zE (tk ..) Q.bC b c (K (L g)) (K (L O))).2 ((l _ g _ O).t (j.L6.t (by grind[Vn Q.bC b,show 0<=a/G by bound]))))
lemma SQ.Vs(Q:SQ (sh f I J H') I.pG X G R T₀ n m π)(g:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W)(p:PQ G R T₀ T T₁ m Z W)(S:JS f A E G T₁ n m r π)(o:i₀<=j₀)(O:j₀<=m)(x y:C0):let a:=zN (sh f I J H') X G π;a j₀ x=a j₀ y->a i₀ x=a i₀ y:=by
 intro a;by_cases H:i₀=0
 ·aesop
 have i:=nZ H;have q:=i.te o;simp[a,zN,iN H,iN q.ne'];have u:1<G:=lO (by simp) p.bC;exact zF (tk ..) p.bC (PP p.pZa _).le (PP p.pZa _).le ((zh u).2 (S.mono g h p i o O)) (Q.g6 _ i (o.t O)) (Q.g6 _ q O)
lemma SQ.Drp(hx:SQ (sh f I J H') I.pG X G R T₀ n m π)(hg:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W)(hp:PQ G R T₀ T T₁ m Z W)(q:JS f A E G T₁ n m r π)(Q:V⊆X)(hd:n<=2*T₁*#V)(hi:i₀< m):let g:=zN (sh f I J H') X G π;∃U⊆V,T₁*#U<=#V/\∀x∈V,x∉U->T₁*wJ V (g (i₀+1)) (g (i₀+1) x)<=wJ V (g i₀) (g i₀ x):=by
 intro g;have S:=hp.pos h.T4;have s (x:C0):tW T₁ (i₀+1)*wJ V (g (i₀+1)) (g (i₀+1) x)<n:=by
  let⟨t,j,o,K⟩:=q _ (Nc _) hi;rw[show g (i₀+1)=Zn (sh f I J H') X G (ph G (π (i₀+1))) by rfl]
  (let b:=V;let c:=h.pos;let d:=o;let e:=Q;let a:=Zn (sh f I J H') X G (ph G (π i₀.succ));let V:=b.filter (λy=>a y=a x);have Q:V⊆I.pG:=(Ff ..).t (e.t hx.sub);refine j.Kw c (hg.i.wH.imp (λh=>Q.t h) (λh=>Q.t h)) ?_;intro y o z q;have k:=(Fm.1 o).2.t (Fm.1 q).2.s;have S:=(zE (tk ..) hp.bC ((PP hp.pZa _).le) (hx.g6 _ (Nc _) hi) (e (Fm.1 o).1) (e (Fm.1 q).1)).1 k;exact(mh hg.pos).1 ((hg.l7 y z).tl
   (by linarith[S,K.h0,Mp hg.pos d])))
 have L:=Xb (l:=g i₀) S (Ts.t u8) (Tx S i₀) s;by_cases O:i₀=0
 ·subst i₀;refine⟨∅,eS _,by simp,?_⟩;intro x h₁ _;have o:wJ V (g 0) (g 0 x)=#V:=cA ir (FO (λy hy=>by simp[g,zN]));exact L x (by rw[o];exact hd.t (Nl _ (TW.t u8)))
 have K:=(hx.TQ hg h hp q (nZ O) hi.le).sub Q;let U:=sY V (g i₀) n (LF (tW T₁ i₀));refine⟨U,Ff ..,?_,?_⟩
 ·apply No _ (show 0<2*T₁ by omega);rw[<-ma];have o:=(Nm (2*T₁) (by omega:T₁<=2*T₁)).t (yw S (nZ O));exact(Nl _ o).t ((K.Iy h.pos).le.t hd)
 intro x Q O;exact L x (ln (λo=>O (Fm.2 ⟨Q,o⟩)))
lemma SQ.p6(q:SQ (sh f I J H') I.pG X G R T₀ n m π)(hg:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W)(Q:PQ G R T₀ T T₁ m Z W)(o:JS f A E G T₁ n m r π)(hm:0< m):∃V⊆X,n<=2*T*#V/\SH.Zh V (zN (sh f I J H') X G π) n T₁ m:=by have S:=q.TQ hg h Q o hm lR;let⟨V,t,s,j⟩:=S.uk h.pos (q.qc.d1 Q.uT Q.sav lR) ((Nm 2 Q.bF).t TW);have O:=s.t (Nl _ (Nm 2 Q.bF));exact⟨V,t,s,O,λ_ _ _ _=>by simp[zN],λ_ _ hi hj=>q.Vs hg h Q o hi hj,λ_=>q.Drp hg h Q o t O,j⟩
section
variable{q:N0->C0->Set C0}
structure WO(f:cH C0)(P X Y U:F0 C0)(n T T₁ m G:N0)(π:N0->N0)(q:N0->C0->Set C0):Prop where
 sub:X⊆P
 d1:n<=2*T*#X p6:SH.Zh X q n T₁ m
 wk:∀i,0< i->i<=m->∀x∈X,∀y∈X,q i x=q i y->∀z∈Y∪U,‖Dd f x y z‖<=4*ph G (π i)/G
 o6:∀i,0< i->i<=m->∀x∈X,∀y∈X,q i x≠q i y->O0 f Y x y (G*ph G (π i)/6)\/O0 f U x y (G*ph G (π i)/6)
lemma WO.f1(h:WO f P X Y U n T T₁ m G π q):WO f P X U Y n T T₁ m G π q:=⟨h.sub,h.d1,h.p6,by rw[uC];exact h.wk,λi hi O x S y hy o=>(h.o6 i hi O x S y hy o).symm⟩
lemma O0.r0(h:O0 f X x y t)(H:U⊆X)(S:s<=t):O0 f U x y s:=h.imp (λ⟨b,o⟩=>⟨b,λz O=>S.t (o z (H O))⟩) (λ⟨b,o⟩=>⟨b,λz O=>S.t (o z (H O))⟩)
abbrev SQ.yB(S:SQ (sh f I J H') I.pG X G R T₀ n m π) Q(hi:0< i₀) O h o:=show zN _ X G π i₀ x=zN _ X G π i₀ y↔sh f I J H' x y<=_ by simp[zN,iN hi.ne'];exact zE (tk ..) Q (PP (by omega) _).le (S.g6 _ hi O) h o
lemma SQ.w5(o:SQ (sh f I J H') I.pG X G R T₀ n m π)(g:T0 f P A E n T₀ r I J H')(q:4<=G)(v:V⊆X)(Q:Y⊆J.pG)(u:U⊆H'.pG)(d:n<=2*T*#V)(w:SH.Zh V (zN (sh f I J H') X G π) n T₁ m):WO f P V Y U n T T₁ m G π (zN (sh f I J H') X G π):=by
 refine⟨v.t (o.sub.t g.sub),d,w,?_,?_⟩
 ·intro i H j x O y S e z Z;have l:=(o.yB q H j (v O) (v S)).1 e;have p:=o.g6 _ H j _ (v O) _ (v S) l;have he':‖Dd f x y z‖<=2*sh f I J H' x y:=by
   obtain Z|Z:=fU.1 Z
   ·exact g.wk (o.sub (v O)) (o.sub (v S)) (Q Z)
   rw[Wc];exact g.swap.rB.wk (o.sub (v O)) (o.sub (v S)) (u Z)
  grind
 intro i H j x O y S e;have l:=lN (mt (o.yB q H j (v O) (v S)).2 e);have p:G*ph G (π i)/6<=sh f I J H' x y/3:=by grind
 exact(let a:=o.sub (v O);let b:=o.sub (v S);(by
  obtain o|o:=Lt _ ‖bl f I J x y‖
  ·exact Or.inl (g.ldn a b (mX lR o))
  right;rw[Wc];exact g.swap.rB.ldn a b (mX lR o):O0 f J.pG x y _\/O0 f H'.pG x y _)).imp (λh=>h.r0 Q p) (λh=>h.r0 u p)
def Wy f P n T T₁ m G:=∃X Y U h q H Q,(∀i j,0< i->i<=j->j<=m->h i<=h j)/\WO f P X Y U n T T₁ m G h q/\WO f P Y U X n T T₁ m G h H/\WO f P U X Y n T T₁ m G h Q
lemma w9(h:Gr P D n C B Z W)(Q:T0 f P A E n T₀ r I J H')(hp:PQ G R T₀ T T₁ m Z W)(ha:jA f A E G R T₁ n m)(hm:0< m):Wy f P n T T₁ m G:=by let⟨π,X,Y,U,o,t,s,j⟩:=Q.rnd h hp ha lR;let⟨V,K,k,L⟩:=t.p6 Q h hp o hm;let⟨V',l,a,O⟩:=s.p6 Q.rB h hp o hm;let⟨V'',b,c,S⟩:=j.p6 Q.rB.rB h hp o hm;exact⟨_,_,_,_,_,_,_,λ_ _=>o.mono Q h hp,t.w5 Q hp.bC K (l.t s.sub) (b.t j.sub) k L,s.w5 Q.rB hp.bC l (b.t j.sub) (K.t t.sub) a O,j.w5 Q.rB.rB hp.bC b (K.t t.sub) (l.t s.sub) c S⟩
end
end
end
end
end PJ
end
section
namespace Brk
open RD (Pt Q det)
section
open Ph Sw Sw.oo SH Flw PJ
variable{P X Y U V I:F0 C0}{n C B T T₁ K L W:N0}{D A H:F0 R0}{i j m k p r:N0}{x y w x' y':C0}{a s t u v:R0}{b:Bool}{f:cH C0}{q q':N0->C0->Set C0}{π:N0->N0}{g l:R0->Set R0}{d:C0->R0}
def bC p:=100*p+1
lemma BK(hp:0<p):100<=bC p:=by unfold bC;omega
lemma ba p:0<bC p:=Nc _
def o5(p r:N0):R0:=(r:R0)/p
def p3 p r j u:=u/ph (bC p) j+o5 p r
def mK p r j u:=⌊p3 p r j u⌋
lemma mrk(hp:0<p)(E:mK p r j u< mK p r j v):mK p r (j+1) u< mK p r (j+1) v:=by
 have h:(0:R0)<bC p:=mod_cast ba p;have k u:mK p r (j+1) u=⌊p3 p r j u*bC p⌋-(100*r:N0):=by
  rw[<-Int.floor_sub_natCast,mK];congr 1;have:=PP (ba p) (j+1);have:(p:R0)≠0:=by positivity
  unfold p3 o5;rw[<-PW (ba p) j];push_cast[bC];field_simp;ring
 rw[k,k];have:=mO (IF.1 E) h;have:=IF.2 (this.trans_eq (by push_cast;rfl:_=((mK p r j v*bC p:ℤ):R0)));have:=IL.2 (by push_cast;exact ml (If _) h.le:((mK p r j v*bC p:ℤ):R0)<=_);omega
lemma Mrk(P:0<p)(J:i<=j)(e:mK p r j u=mK p r j v):mK p r i u=mK p r i v:=by induction J with
 |refl=>exact e
 |step _ ih=>exact ih (by_contra λc=>(lt_or_gt_of_ne c).elim (λc=>(mrk P c).ne e) λc=>(mrk P c).ne' e)
def e3 p r j u:=∃c:ℤ,|p3 p r j u-c|<=1/(4*(p:R0))
lemma yq(hi:i<p)(hr:r<p)(h:e3 p i j u)(J:e3 p r j u):i=r:=by
 let⟨a,O⟩:=h;let⟨c,T⟩:=J;have t:(0:R0)<p:=by bound
 have S:(i:ℤ)-r-(a-c)*p=0:=Int.abs_lt_one_iff.1 (by
  have e:((i-r-(a-c)*p:ℤ):R0)=p*((p3 p i j u-a)-(p3 p r j u-c)):=by unfold p3 o5;push_cast;field_simp;ring
  have:|((i-r-(a-c)*p:ℤ):R0)|<1:=by rw[e,ab,aO t];have q:=abs_sub_le (p3 p i j u-a) 0 (p3 p r j u-c);rw[sZ,zs,abs_neg] at q;have:(p:R0)*(1/(4*p))=1/4:=(by field_simp);nlinarith[mm (q.t (al O T)) t.le]
  exact_mod_cast this);have:=Int.eq_zero_of_abs_lt_dvd ⟨a-c,by linarith⟩ (abs_lt.2 ⟨by omega,by omega⟩:|(i:ℤ)-r|<p);omega
lemma Nrd(h:|s-t|<=u)(e:⌊s⌋≠⌊t⌋):∃c:ℤ,|s-c|<=u:=by
 let hs:=If s;let ht:=If t;let S:=Il s;let ht':=Il t;let⟨o,J⟩:=aL.1 h;obtain e|e:=e.lt_or_gt
 ·let O:(⌊s⌋:R0)+1<=⌊t⌋:=mod_cast e;grind
 let O:(⌊t⌋:R0)+1<=⌊s⌋:=mod_cast e;grind
lemma nrd(h:|s-t|<=1)(J:⌊s⌋ % 2=⌊t⌋ % 2):⌊s⌋=⌊t⌋:=by
 have c:(⌊t⌋:R0)<⌊s⌋+2:=by linarith[(aL.1 h).1,If t,Il s]
 have e:=by exact_mod_cast(show(⌊s⌋:R0)<⌊t⌋+2 by linarith[(aL.1 h).2,If s,Il t])
 let o:=by exact_mod_cast c
 omega
lemma zK(hp:0<p) r (h:|s-t|<=8*ph (bC p) j/bC p):|p3 p r j s-p3 p r j t|<=1/(4*(p:R0)):=by let u:=PP (ba p) j;rw[p3,p3,aA,<-sD,AD,aO u,di u];apply h.t;rw[de,dD (mod_cast ba p) (by bound)];have e:(32:R0)*p<=bC p:=mod_cast(by unfold bC;omega);nlinarith[ml e u.le]
section
abbrev Rw:=N0->Bool->R0->ℤ
abbrev KM:=N0->R0->Prop
def l1(f:cH C0)(p r:N0)(π:N0->N0):Rw:=λi b s=>if i=0 then 0 else mK p r (π i) (c6 b (f.L4 s))
def Nj(f:cH C0)(p r:N0)(π:N0->N0):KM:=λi s=>i≠0/\∃b,e3 p r (π i) (c6 b (f.L4 s))
def lJ(e:Rw) i s:={t|∀b,e i b t=e i b s}
def pY(e:Rw) i s:=(decide (e i true s % 2=0),decide (e i false s % 2=0))
variable{e:Rw}
lemma bq:lJ e i s=lJ e i t↔∀b,e i b s=e i b t:=by
 constructor
 ·intro h;let U:s∈lJ e i s:=λ_=>rfl;rwa[h] at U
 intro h;ext u;exact⟨λc b=>(c b).t (h b),λc b=>(c b).t (h b).s⟩
lemma PRT(h:pY e i s=pY e i t) b:e i b s % 2=e i b t % 2:=by simp[pY,Prod.mk.injEq,decide_eq_decide] at h;cases b<;>omega
structure HN(e:Rw)(m:N0):Prop where
 zero:∀s t,lJ e 0 s=lJ e 0 t
 dwn:∀i< m,∀s t,lJ e (i+1) s=lJ e (i+1) t->lJ e i s=lJ e i t
end
section
variable{e:Rw}{β:KM}
abbrev Yb(F:0<p)(h:0< i->‖f.L4 s-f.L4 t‖<=8*ph (bC p) (π i)/bC p)(c:pY (l1 f p r π) i s=pY (l1 f p r π) i t\/¬Nj f p r π i s):=show _=lJ (l1 f p r π) i t by
 apply bq.2;intro b;by_cases T:i=0
 ·simp[l1,T]
 let S:|p3 p r (π i) _-p3 p r (π i) _|<=1/(4*(p:R0)):=zK F _ (by rw[<-QO];exact(jP b _).t (h (nZ T)));simp[l1,iN T,mK];rcases c with c|c
 ·let J:=PRT c b;simp[l1,iN T,mK] at J;let hu:(1:R0)<=p:=by exact_mod_cast F
  exact nrd (S.t (od (by norm_num:(0:R0)<1) (by linarith)|>.trans (by norm_num))) J
 exact by_contra (λo=>c ⟨T,b,Nrd S o⟩)
def Up(e:Rw) i(Y:F0 C0) x x':=∃b,∀y∈Y,e i b (pA x' y)<e i b (pA x y)
def OE e i Y x x':=Up e i Y x x'\/Up e i Y x' x
lemma zk(P:0<p)(h:bC p*ph (bC p) j/6<=s-t) r:mK p r j t< mK p r j s:=by
 let u:=PP (ba p) j;let v:ph (bC p) j<=s-t:=by linarith[h,u,ml (by exact_mod_cast BK P:(100:R0)<=bC p) u.le]
 let o:1<=p3 p r j s-p3 p r j t:=by rw[p3,p3,aA,<-sD,one_le_div u];grind
 exact Int.add_one_le_iff.1 (IL.2 (by push_cast;exact(show(⌊p3 p r j t⌋:R0)+1<=p3 p r j s by linarith[If (p3 p r j t)])))
lemma up(P:0<p)(H:0< i)(h:Ris f Y x x' (bC p*ph (bC p) (π i)/6)) r:Up (l1 f p r π) i Y x x':=by let⟨b,c⟩:=h;refine⟨b,?_⟩;intro y o;simp[l1,iN H.ne'];exact zk P (c _ o) r
abbrev OR J hi (h:O0 f Y x x' (bC p*ph (bC p) (π i)/6)) r:=show OE _ i Y x x' from h.imp (λh=>up J hi h r) (λh=>up J hi h r)
structure Tc(P:F0 C0)(D:F0 R0)(X Y U:F0 C0)(n T T₁ m:N0)(e:Rw)(β:KM)(q:N0->C0->Set C0):Prop where
 sub:X⊆P
 d1:n<=2*T*#X p6:SH.Zh X q n T₁ m
 n6:HN e m
 hT:∀x∈X,∀y∈Y∪U,pA x y∈D
 c5:∀i≤ m,∀x∈X,∀x'∈X,q i x=q i x'->∀y∈Y∪U,pY e i (pA x y)=pY e i (pA x' y)\/¬β i (pA x y)->lJ e i (pA x y)=lJ e i (pA x' y)
 OR:∀i,0< i->i<=m->∀x∈X,∀x'∈X,q i x≠q i x'->OE e i Y x x'\/OE e i U x x'
lemma Tc.f1(h:Tc P D X Y U n T T₁ m e β q):Tc P D X U Y n T T₁ m e β q:=⟨h.sub,h.d1,h.p6,h.n6,by rw[uC];exact h.hT,by rw[uC];exact h.c5,λi hi J x O x' c o=>(h.OR i hi J x O x' c o).symm⟩
abbrev Tc.Ht(h:Tc P D X Y U n T T₁ m e β q)(x)(c:x∈X)(y)(o:y∈Y):=h.hT _ c _ (Fu _ o)
lemma TRC(Q:0<p)(v:∀i j,0< i->i<=j->j<=m->π i<=π j)(w:SP P D n C)(h:WO f P X Y U n T T₁ m (bC p) π q)(W:Y⊆P)(k:U⊆P)(r:N0):Tc P D X Y U n T T₁ m (l1 f p r π) (Nj f p r π) q:=by
 refine⟨h.sub,h.d1,h.p6,(by
  have J (s t:R0):lJ _ 0 s=lJ (l1 f p r π) 0 t:=bq.2 (λb=>by simp[l1]);refine⟨J,?_⟩;intro i H s t h;by_cases u:i=0
  ·grind
  apply bq.2;intro b;have c:=bq.1 h b;simp[l1,iN u,iN (tn i)] at c⊢;exact Mrk Q (v i (i+1) (nZ u) (NC _) H) c),λx J y o=>w.basic.c5 _ (h.sub J) _ (uS W k o),?_,?_⟩
 ·intro i H x J V c O y o u;apply Yb Q _ u;intro S;apply lT (h.wk i S H x J V c O y o);exact dL (ml (by norm_num) (PP (ba p) _).le) (by bound)
 intro i H K x J V c O;exact(h.o6 i H K x J V c O).imp (λh=>OR Q H h _) (λh=>OR Q H h _)
def gR(X Y:F0 C0)(q q':C0->Set C0) e i:=∀x∈X,∀y∈Y,∀h∈X,∀H∈Y,q x=q h->q' y=q' H->pY e i (pA x y)=pY e i (pA h H)->lJ e i (pA x y)=lJ e i (pA h H)
lemma Ag(V:0<p)(h:WO f P X Y U n T T₁ m (bC p) π q)(w:WO f P Y X I n T T₁ m (bC p) π q')(H:i<=m) r:gR X Y (q i) (q' i) (l1 f p r π) i:=by intro x W y Q x' o y' O e J C;apply Yb V _ (Or.inl C);intro c;let u:=h.wk i c H _ W _ o e _ (Fu _ Q);let v:=w.wk i c H _ Q _ O J _ (Fu _ o);rw[dDr] at v;rw[Dd] at u;let S:=(nR ..).t (al u v);rw[SA,<-Ad,<-aM,show(4:R0)+4=8 by norm_num] at S;aesop
section
variable{E:R0->ℤ}
def bT(a b:ℤ):R0:=if a<b then 0 else if b<a then 1 else 1/2
def m5 A (h:R0->ℤ) s:=av A (λt=>bT (h s) (h t))
lemma btl a b:0<=bT a b/\bT a b<=1:=by unfold bT;bound
lemma OU{a b}(h:a<=b) c:bT a c<=bT b c:=by unfold bT;bound
lemma btg{a b}(h:a<b) c:f3 (a<=c/\c<=b)<=2*(bT b c-bT a c):=by
 by_cases H:a<=c/\c<=b
 ·rw[lU H];unfold bT;split_ifs<;>norm_num<;>omega
 rw[gf H];exact mN (by simp) (Sn.2 (OU h.le c))
lemma mdt A h:UT (m5 A h):=by
 intro s;obtain c|c:=A.eN
 ·simp[m5,c,av]
 exact⟨vN (λ_ _=>(btl ..).1),Au c (λ_ _=>(btl ..).2)⟩
lemma mdm(c:A.Nonempty) h:av A (m5 A h)=1/2:=by
 let J:=AW A A (λs t=>bT (h s) (h t));let o:av A (λs=>av A (λt=>bT (h s) (h t)+bT (h t) (h s)))=1:=by simp[(λa b=>(by grind[bT]:bT a b+bT b a=1)),Av c]
 simp[AA] at o;unfold m5;grind
lemma mdq A(h:E s=E t):m5 A E s=m5 A E t:=by unfold m5;rw[h]
lemma mdl A(h:E s<=E t):m5 A E s<=m5 A E t:=AV (λ_ _=>OU h _)
abbrev XX(c:E s<E t) A:=show av A _<=2*(m5 A E t-m5 A E s) by let h:=AV (X:=A) (λu _=>btg c (E u));rw[AM,vb] at h;exact h
def oK A h a s t:=h s≠h t/\|m5 A h s-m5 A h t|<=a
def rW D e i k s t:=lJ e i s=lJ e i t/\∃b,oK (b1 D (lJ e i) s) (e (i+1) b) (e9 k) s t
lemma rW.swap(h:rW D e i k s t):rW D e i k t s:=by let⟨c,b,o,C⟩:=h;refine⟨c.s,b,o.s,?_⟩;rw[<-bE c,aB];grind
abbrev nrr(D:F0 R0)(e:Rw)(i:N0)(S:0<k)(s t:R0):=show av _ _<=8*e9 k by
 let L:=b1 D (lJ e i) t;let F (b:Bool)(u:R0):=f3 (oK L (e (i+1) b) (e9 k) s u);let O (u)(Q:u∈L):f3 _<=F false u+F true u:=by
  let o:0<=F false u:=(lB _).1;have J:0<=F true u:=(lB _).1;by_cases c:rW D e i k s u
  ·rw[lU c];let⟨T,b,h⟩:=c;rw[bE (T.t (Mb.1 Q).2)] at h;cases b
   ·have:F false u=1:=lU h;linarith
   have:F true u=1:=lU h;linarith
  rw[gf c];exact an o J
 have c:=AV O;rw[AA] at c;let Q (b):av L (F b)<=4*e9 k:=let d:=e9 k;let f:=(e5 S).le;let g:=L;let j:=e (i+1) b;by
  let L:=g.filter (oK g j d s);rcases L.eN with K|K
  ·rw[vf,show #(g.filter (oK g j d s))=0 by grind];grind
  let B:=insert s L;have A:s∈B:=mI ..;have a (t)(J:t∈B):|m5 g j s-m5 g j t|<=d:=by
   rcases fN.1 J with rfl|J
   ·rwa[sS,Az]
   exact(Fm.1 J).2.2
  let⟨l,T,O⟩:=ei B j ⟨s,A⟩;let⟨u,Q,S⟩:=fe B j ⟨s,A⟩;have C:j l<j u:=by
   let⟨t,J⟩:=K;have o:=(Fm.1 J).2.1;have c:t∈B:=fO J;rcases o.lt_or_gt with o|o
   ·exact Ll (O _ A) (o.te (S _ c))
   exact Ll (O _ c) (o.te (S _ A))
  have o (t)(J:t∈g):f3 (oK g j d s t)<=f3 (j l<=j t/\j t<=j u):=by
   by_cases o:oK g j d s t
   ·have c:t∈B:=fO (show t∈L from Fm.2 ⟨J,o⟩);rw[lU (p:=j l<=j t/\j t<=j u) ⟨O _ c,S _ c⟩];exact(lB _).2
   rw[gf o];exact(lB _).1
  apply(AV o).t;apply(XX C g).t;linarith[(aL.1 (a _ T)).2,(aL.1 (a _ Q)).1]
 exact c.t (by linarith[Q false,Q true])
end
end
end
section
open Ph (cH)
open Sw Sw.oo SH Flw PJ
variable{P X Y U V X' U':F0 C0}{n C B T T₁ K Z W:N0}{D A H:F0 R0}{i j m k p G r:N0}{x y z w x':C0}{a b₀ s t u v:R0}{b:Bool}{f:cH C0}{q q' q'':N0->C0->Set C0}{π:N0->N0}{g l:R0->Set R0}{d:C0->R0}{e:Rw}{β:KM}
def jg D e i b s:=m5 (b1 D (lJ e i) s) (e (i+1) b) s
lemma jt D e i b:UT (jg D e i b):=λ_=>mdt ..
lemma vj(h:HN e m)(H:i< m)(c:lJ e (i+1) s=lJ e (i+1) t) D(b:Bool):jg D e i b s=jg D e i b t:=by rw[jg,jg,bE (h.dwn i H _ _ c)];exact mdq _ (bq.1 c b)
abbrev jD e i b(J:s∈D):=show av _ (jg D e i b)=1/2 by refine Eq.trans ?_ (mdm (bn J (lJ e i)) (e (i+1) b));exact aq (λt h=>by rw[jg,bE (Mb.1 h).2])
def fog(β:KM) Y i x:=av Y (λy=>f3 (β i (pA x y)))
def rG D e β Y i b₀ x:=zG b₀ Y (pA x) D (lJ e i) (lJ e (i+1))+2*fog β Y i x
def GV D e i k x x' y:=f3 (¬rW D e i k (pA x y) (pA x' y))
lemma XI β Y i x:0<=fog β Y i x:=vN (λ_ _=>(lB _).1)
lemma Hc(h:Tc P D X Y U n T T₁ m e β q)(o:x∈X) i(c:0<b₀):0<=rG D e β Y i b₀ x:=an (pyp c (h.Ht x o) _ _) (mN (by simp) (XI ..))
lemma U1(h:Tc P D X Y U n T T₁ m e β q)(hi:i< m)(E:x∈X)(o:x'∈X)(I:q i x=q i x')(J:Y.Nonempty)(Q:0<k)(S:0<b₀)(hl:Up e (i+1) Y x x'):e9 k*av Y (GV D e i k x x')<=rG D e β Y i b₀ x+rG D e β Y i b₀ x':=by
 let⟨b,c⟩:=hl;have t (y)(J:y∈Y):=(let a:=pA x y;let d:=pA x' y;let f:=c y J;let g:=(λh'=>h.c5 _ hi.le _ E _ o I _ (Fu _ J) (Or.inr h'));(by
  by_cases t:β i a
  ·rw[lU t];have c:=mL (Eps Q) (lB (¬rW D e i k a d)).2
    (lB _).1 zl;linarith[c,(jt D e i b a).1,(jt D e i b d).2]
  have s:=g t;rw[gf t,mul_zero,aZ,jg,jg,<-bE s];have o:=mdl (b1 D (lJ e i) a) f.le;by_cases c:rW D e i k a d
  ·rw[gf (not_not.2 c),mul_zero];grind
  rw[lU c,mo];by_contra! h;exact c ⟨s,b,f.ne',by grind⟩:e9 k*f3 (¬rW D e i k a d)<=jg D e i b a-jg D e i b d+2*f3 (β i a)));have s:=AV t;rw[AM,AA,vb,AM] at s;apply s.t;unfold rG fog;have O (z)(o:z∈X):av Y (jg D e i b∘pA z)<=1/2+zG b₀ Y (pA z) D (lJ e i) (lJ e (i+1))/\1/2<=av Y (jg D e i b∘pA z)+zG b₀ Y (pA z) D (lJ e i) (lJ e (i+1)):=by
  constructor<;>rw[<-Av J (1/2),zG,<-AA]<;>apply vr (lJ e i∘pA z)<;>intro x c<;>rw[AA,Av (bn c (lJ e i∘pA z)),qf _ _ _ c,<-jD e i b (h.Ht z o x c)]
  ·exact(IQ (h.Ht z o) rfl (lJ e (i+1))).uw (bn c _) S (λ_=>jt ..) (jt D e i b) (λ_ _ _ _ F=>vj h.n6 hi F.s _ _)
  exact(IQ (h.Ht z o) rfl (lJ e (i+1))).l7 (bn c _) S (λ_=>jt ..) (jt D e i b) (λ_ _ _ _ F=>vj h.n6 hi F.s _ _)
 have F:=XI β Y i x';grind[fog,cD]
def Lx D e i k x x' y z:=f3 (¬rW D e i k (pA x y) (pA x' y)/\¬rW D e i k (pA x z) (pA x' z))
def kt D e Y U i k x x':=av Y (λy=>av U (Lx D e i k x x' y))
def tax D e β Y U i b₀ x:=rG D e β Y i b₀ x+rG D e β U i b₀ x
lemma OK(h:Tc P D X Y U n T T₁ m e β q)(H:i< m)(p:x∈X)(c:x'∈X)(O:q i x=q i x')(Q:Y.Nonempty)(u:U.Nonempty)(o:0<k)(J:0<b₀)(S:OE e (i+1) Y x x'):e9 k*kt D e Y U i k x x'<=rG D e β Y i b₀ x+rG D e β Y i b₀ x':=by
 refine lT (mm (AV ?_) (e5 o).le) (by
  obtain S|S:=S
  ·exact U1 h H p c O Q o J S
  have v (y):GV D e i k x x' y=GV D e i k x' x y:=cA f3 (propext (not_congr ⟨rW.swap,rW.swap⟩));rw[aq (λy _=>v y),Ac];exact U1 h H c p O.s Q o J S);intro y _;apply Au u;grind[Lx,GV,f3]
lemma Rsk(h:Tc P D X Y U n T T₁ m e β q)(hi:i< m)(S:x∈X)(o:x'∈b1 X (q i) x)(F:Y.Nonempty)(E:U.Nonempty)(I:0<k)(J:0<b₀):let l:=q (i+1);let c:=tax D e β Y U i b₀;e9 k*kt D e Y U i k x x'<=e9 k*f3 (l x'=l x)+2*c x+c x':=by
 intro l c;have t:=Hc h S i J;have O:=Hc h.f1 S i J;have s:=Hc h (bs o) i J;have j:=Hc h.f1 (bs o) i J;let⟨o,K⟩:=Mb.1 o;unfold c tax;by_cases L:l x'=l x
 ·rw[lU L,mo];have t:kt D e Y U i k x x'<=1:=Au F (λ_ _=>Au E (λ_ _=>(lB _).2));linarith[mm t (e5 I).le]
 rw[gf L,mul_zero];rcases h.OR _ (Nc _) hi x S x' o (Ne.s L) with A|A
 ·linarith[t,O,j,OK h hi S o K.s F E I J A]
 have a:kt D e Y U i k x x'=kt D e U Y i k x x':=by unfold kt;rw[AW];exact aq (λ_ _=>aq (λ_ _=>cA f3 (propext AC)))
 rw[a];linarith[O,t,s,OK h.f1 hi S o K.s E F I J A]
abbrev OE.d2(h:OE e i Y x x') J:=show _≠_ by
 intro o;rcases h with⟨b,c⟩|⟨b,c⟩
 ·exact(c y J).ne' (bq.1 o b)
 exact(c y J).ne (bq.1 o b)
def Clr e i y z x:=(pY e i (pA x y),pY e i (pA x z))
def RW D e(q:N0->C0->Set C0) X i x y z:=rt D (lJ e) i (pA x y)*rt D (lJ e) i (pA x z)/rt X q i x
lemma RWR(h:Tc P D X Y U n T T₁ m e β q)(c:x∈X)(o:y∈Y)(J:z∈U) i:0<RW D e q X i x y z:=Dp (Mp (rO (h.Ht _ c _ o) _ _) (rO (h.f1.Ht _ c _ J) _ _)) (rO c _ _)
lemma Rwr D e q X i x y z:RW D e q X i x y z=RW D e q X i x z y:=by unfold RW;rw[mC]
lemma Yn(h:HN e m)(H:i< m)(S:s∈D)(o:lJ e i s=lJ e i t):Bq (b1 D (lJ e i) t) (lJ e (i+1)) (lJ e (i+1) s)=rt D (lJ e) i s:=by rw[<-bE o];exact ak S (λ_ _ c=>h.dwn i H _ _ c)
lemma rh(h:Tc P D X Y U n T T₁ m e β q)(hi:i< m)(E:x∈X)(O:y∈Y)(S:z∈U)(c:x'∈b1 (b1 X (q i) x) (C9 (lJ e i) y z) w):let A:=b1 X (q i) x;let d:=C9 (lJ e i) y z;let L:=b1 D (lJ e i) (pA w y);let M:=b1 D (lJ e i) (pA w z);m0 A d w*RW D e q X i x' y z<=o4 (b1 A d w) (C9 (lJ e (i+1)) y z) (L×ˢ M) (b5 (lJ e (i+1))) x':=by
 intro A d L M;have o:=bs (bs c);let b:=C9 (lJ e (i+1)) y z;let f:=E;let g:∀a∈X,b a=b x'->q (i+1) a=q (i+1) x':=(λ_ I F=>(by
   by_contra t;obtain c|c:=h.OR _ (Nc _) hi _ I _ o t
   ·exact c.d2 O (Prod.mk.inj F).1
   exact c.d2 S (Prod.mk.inj F).2));have s:m0 (b1 X (q i) x) d w*m0 (b1 (b1 X (q i) x) d w) b x'<=rt X q i x':=by
  let A:=b1 X (q i) x;let H:=b1 A d w;have s:m0 A (q (i+1)) x'=rt X q i x':=by
   unfold A;rw[<-bE (Mb.1 (bs c)).2];exact ak (bs (bs c))
    (λ_ _ J=>h.p6.Vs _ _ (NC i) hi _ _ J)
  have j:b1 H b x'⊆b1 A (q (i+1)) x':=by intro a O;let⟨o,t⟩:=Mb.1 O;exact Mb.2 ⟨bs o,g _ (bs (bs o)) t⟩
  rw[<-s,dF,dF,dF,dM,mC (#A:R0),mv _ _ (dr (⟨_,c⟩)).ne'];exact dL (mod_cast Fc j) (by bound)
 let⟨K,J⟩:=Prod.mk.inj (Mb.1 c).2;unfold o4 b5;rw[show C9 (lJ e (i+1)) y z x'=(lJ e (i+1) (pA x' y),lJ e (i+1) (pA x' z)) from rfl,Vq];unfold L M;rw[Yn h.n6 hi (h.Ht _ o _ O) K,Yn h.n6 hi (h.f1.Ht _ o _ S) J];rw[RW,<-md,dD (rO o _ _) (mJ c _)];rw[mC (m0 A d w),ma];exact mm s
  (Mp (rO (h.Ht _ o _ O) _ _) (rO (h.f1.Ht _ o _ S) _ _)).le
lemma wb(h:Tc P D X Y U n T T₁ m e β q)(hi:i< m)(Q:x∈X)(o:y∈Y)(J:z∈U)(F:R0->R0)(I:∀s,0<=F s)(E:∀s t,lJ e (i+1) s=lJ e (i+1) t->F s=F t)(ha:0<=a)(hh:∀s∈D,av (b1 D (lJ e i) s) F<=a):av (b1 X (q i) x) (λu=>RW D e q X i u y z*F (pA u y))<=16*a:=by
 let V:=b1 X (q i) x;let d:=C9 (lJ e i) y z;have K (v)(hv:v∈V.image d):Bq V d v*av (P6 V d v) (λu=>RW D e q X i u y z*F (pA u y))<=a:=by
  obtain⟨w,A,rfl⟩:=Fi.1 hv;let L:=b1 D (lJ e i) (pA w y);let M:=b1 D (lJ e i) (pA w z);have B:=h.Ht _ (bs A) _ o;have c:=h.f1.Ht _ (bs A) _ J;have O:=(show let L:=b1 D (lJ e i) (pA w y);let M:=b1 D (lJ e i) (pA w z);lW (b1 V (C9 (lJ e i) y z) w)
    (C9 (lJ e (i+1)) y z) (L×ˢ M) (b5 (lJ e (i+1))) by intro L M u C;let⟨C,c⟩:=Mb.1 C;let⟨c,I⟩:=Prod.mk.inj c;exact⟨(pA u y,pA u z),Fp.2 ⟨Mb.2
    ⟨h.Ht _ (bs C) _ o,c⟩,Mb.2 ⟨h.f1.Ht _ (bs C) _ J,I⟩⟩,rfl⟩).m3 (f:=λu=>F (pA u y))
   (u:=λv=>F v.1) (λ_ _=>I _) (by intro u _ v _ S;exact(E _ _ (Prod.mk.inj S).1).ge);rw[ZK L (show M.Nonempty from bn c _) F] at O;apply lT _ (O.t (hh _ B));rw[<-AM];refine AV ?_;intro u C;rw[<-ma];exact ml (rh h hi Q o J C) (I _)
 rw[avl _ d];apply(Fs K).t;rw[FN,nm];exact ml (mod_cast(let g:=hi.le;let j:=o;let k:=J;by
  have S:#((b1 X (q i) x).image (Clr e i y z))<=16:=lu _|>.trans (by simp);refine lT (rZ ?_) S;intro a o b J E;let⟨o,B⟩:=Mb.1 o;let⟨J,c⟩:=Mb.1 J;let⟨E,O⟩:=Prod.mk.inj E;exact Pe (h.c5 i g _ o _ J (B.t c.s) _ (Fu _ j) (Or.inl E))
   (h.c5 i g _ o _ J (B.t c.s) _ (Fr _ k) (Or.inl O)))) ha
lemma rW.m3(J:HN e m)(H:i< m)(C:lJ e (i+1) t=lJ e (i+1) u)(h:rW D e i k s t):rW D e i k s u:=let⟨o,b,O,S⟩:=h;let c:=bq.1 C b;⟨o.t (J.dwn _ H _ _ C),b,by rwa[<-c],by rwa[<-mdq _ c]⟩
abbrev wD(h:Tc P D X Y U n T T₁ m e β q)(hi:i< m)(J:x∈X)(O:y∈Y)(S:z∈U)(c:32<=k):=show _<=6/(k:R0) by
 let s:0<k:=by omega
 let hp:=e5 s;refine(wb h hi J O S (λt=>f3 (rW D e i k (pA x y) t)) (λ_=>(lB _).1) (λ_ _ F=>cA f3 (propext ⟨rW.m3 h.n6 hi F,rW.m3 h.n6 hi F.s⟩)) (by positivity:0<=8*e9 k) (λ_ _=>nrr D e i s ..)).t ?_;let o:(32:R0)<=k:=by exact_mod_cast c
 unfold e9;rw[<-ma,<-md,dD (by positivity) (by positivity)];nlinarith[ml o (by positivity:0<=(k:R0)),show(0:R0)<=k by positivity]
def Hd D e q X i a x y z:=Wr a (RW D e q X i x y z)
lemma spn(h:Tc P D X Y U n T T₁ m e β q)(H:i< m)(p:x∈X)(v:Y.Nonempty)(Q:U.Nonempty)(S:32<=k)(J:0<=a)(c:12*(a*RE a)<=k):let A:=b1 X (q i) x;TA A Y U (Hd D e q X i a)<=16+1+a*TA A Y U (Lx D e i k x):=by intro A;rw[r4,r4 _ Y U];unfold TA Hd;simpa only[AA,Av Q,Av v,AM] using AV (X:=Y) (λy o=>AV (X:=U) (λz F=>(by have O:=wD h.f1 H p F o S;simp[Rwr _ _ _ _ i _ z y] at O;exact kW (λu Q=>RWR h (bs Q) o F i) (by omega) J c (wD h H p o F S) O (by simpa only[mo] using wb h H p o F (λ_=>1) (λ_=>zl) (λ_ _ _=>rfl) zl (λ_ E=>(Av (bn E _) _).le)):av A _<=16+1+a*av A _)))
def HZ β m X Y:=av X (λx=>∑i∈range m,fog β Y i x)
lemma zV f π p m (o:X.Nonempty)(J:Y.Nonempty):av (range p) (λr=>HZ (Nj f p r π) m X Y)<=m*(2/(p:R0)):=by
 have c i s:av (range p) (λr=>f3 (Nj f p r π i s))<=2/(p:R0):=by
  rw[vf,cr];have J (b):#((range p).filter λr=>e3 p r (π i) (c6 b (f.L4 s)))<=1:=nD.2 λr h r' o=>by grind[yq]
  exact dL (by exact_mod_cast lT (Fc λr h=>by simp[Nj] at h⊢;grind) ((FU ..).t (Na (J true) (J false)))) (by positivity)
 unfold HZ fog;rw[AW];refine Au o λx _=>(vm ..).trans_le ((Fs λi _=>(AW ..).trans_le (Au J λy _=>c i _)).trans (by simp))
section
variable{S:N0}{u₁ u₂:C0->Set C0}{V₁:F0 P1}
lemma sbb(h:Gr P D n C B Z W)(s:Lb.SJ P n B)(c:En S T Z W)(Q:i<=S+1)(u:j<=S+1)(x:X⊆P)(y:Y⊆P)(m:V₁⊆b6 n X u₁ i×ˢ b6 n Y u₂ j)(f:Lb.F3 (V₁∩P.offDiag) u₁ u₂ l)(r:∀z∈V₁∩P.offDiag,rT S (2^i) (2^j)*#(D.filter λw=>l w=l (s0 z))<=#D):Am S*#V₁<=n*n:=by
 have a:=(Fc x).t h.card.le;have b:=(Fc y).t h.card.le;have v:b6 n X u₁ i⊆X:=Ff ..;have w:b6 n Y u₂ j⊆Y:=Ff ..;have o:=(Fc v).t a;have O:=(Fc w).t b;have g:=(Fc m).t (FC ..).le;refine tT.1 λt=>?_;have K:n<=Am S*#(b6 n X u₁ i):=by nlinarith[Nm (Am S) g]
 have d:n<=Am S*#(b6 n Y u₂ j):=by nlinarith[Nm (Am S) g]
 have:=c.bF;have z:Z<=Am S:=c.bC.t (by have:=c.cQ;omega);apply(h.pB z (by positivity) (c.log Q u)).ng;refine Lb.VB h.uP s (Jf h.pos a lR (T:=2*Am S) (by rw[ma];omega)) (Jf h.pos b lR (T:=2*Am S) (by rw[ma];omega)) (v.t x) (w.t y) (by positivity) (by positivity) (c.l6 h Q u) (by have:=h.T4.t z;omega) fR (FL.t m) f r ?_;have G:#V₁<=n+#(V₁∩P.offDiag):=by rw[<-ca V₁ P.offDiag];refine Nd ((Fc λi hi=>?_).t (by rw[diag_card,h.uP.basic.s3])) _;have:=tD.1 hi;have:=Fp.1 (m this.1);grind
 have:=h.yi (show Am S<=W by have:=c.S5;omega);nlinarith[NM K d,Nm (Am S^2) ((NM o O).trans t.le),Nm (Am S^3) G,Nl n this]
lemma jJ(h:Gr P D n C B Z W)(hs:Lb.SJ P n B)(O:En S T Z W)(g:Tc P D X Y U n T T₁ m e β q)(o:Tc P D Y X' U' n T T₁ m e β q')(hf:gR X Y (q m) (q' m) e m)(hl:LF (tW T₁ m)<=2^S):av X (λx=>av Y (λy=>f3 (pF n S D X Y (q m) (q' m) (lJ e m) x y)))<=1/25:=by
 unfold av f3;rw[<-iU,<-sum_product',sum_boole,div_div,dD (Mp (dr (DN h.pos o.d1)) (dr (DN h.pos g.d1))) (by simp),oM];norm_cast;let v (z:P1):=((i5 n X (q m) z.1,i5 n Y (q' m) z.2),pY e m (s0 z));refine No (lT (b:=#((range (S+2)×ˢ range (S+2))×ˢ(nV:F0 (Bool×Bool)))*(n*n)*25) ?_ ?_) O.Zs
 ·rw[<-ma];exact Nl _ (Ph.Aj v (λz F=>by simp at F;simp[v];exact⟨Nu (bX g.p6.sld hl F.1.1),Nu (bX o.p6.sld hl F.1.2)⟩) λ⟨⟨i,j⟩,c⟩ q=>by simp at q;exact sbb h hs O (nf q.1) (nf q.2) g.sub o.sub (λz F=>by simp[v,b6] at F⊢;tauto) (λz F w G p q=>by simp[v] at F G;exact hf _ F.1.1.1.1 _ F.1.1.1.2 _ G.1.1.1.1 _ G.1.1.1.2 p q (F.1.2.2.trans G.1.2.2.symm)) λz F=>by simp[v] at F;rw[<-F.1.2.1.1,<-F.1.2.1.2];exact F.1.1.2)
 have:=O.cQ;simp;nlinarith[Nm (100*(S+2)^2) (NM (g.d1.t (Nl _ O.cQ)) (o.d1.t (Nl _ O.cQ))),Nl (#X*#Y) O.s5]
lemma QP(c:pA x y∈D)(u:¬pF n S D X Y u₁ u₂ (lJ e m) x y)(j:T9 n Y u₂ y<=T9 n X u₁ x):1<=(rT S (T9 n X u₁ x) (T9 n X u₁ x):R0)*m0 D (lJ e m) (pA x y):=by rw[dF,<-md,ld (dr ⟨_,c⟩),oM,rT,xl,<-mE j];exact_mod_cast(nE.1 u).le
def TT n S m D X Y U e(q q' q'':N0->C0->Set C0) a x y z:=∑i∈range m,Hd D e q X i a x y z+m*a*(f3 (pF n S D X Y (q m) (q' m) (lJ e m) x y)+f3 (pF n S D X U (q m) (q'' m) (lJ e m) x z))
lemma TC(h:0<=a):0<=TT n S m D X Y U e q q' q'' a x y z:=an (sg λ_ _=>lM ..) (mN (mN (Nn _) h) (an (lB _).1 (lB _).1))
lemma TB(h:Gr P D n C B Z W)(v:Lb.SJ P n B)(O:En S T Z W)(l:LF (tW T₁ m)<=2^S)(w:OW m T k a b₀)(K:32<=k)(t:T<=T₁)(g:Tc P D X Y U n T T₁ m e β q)(o:Tc P D Y U X n T T₁ m e β q')(c:Tc P D U X Y n T T₁ m e β q'')(H:gR X Y (q m) (q' m) e m)(J:gR X U (q m) (q'' m) e m)(V:HZ β m X Y+HZ β m Y U+HZ β m U X<=m*b₀):TA X Y U (TT n S m D X Y U e q q' q'' a)<=24*m+m*a*(1/25+1/25)/\∀x∈X,∀y∈Y,∀z∈U,T9 n Y (q' m) y<=T9 n X (q m) x/\T9 n U (q'' m) z<=T9 n X (q m) x->m*a-162*Rl S<=TT n S m D X Y U e q q' q'' a x y z:=by
 refine⟨?_,λx s y Q z v j=>?_⟩
 ·have y:=DN h.pos o.d1;have u:=DN h.pos c.d1;have x:=DN h.pos g.d1;have p:=Fs (s:=range m) λi hi=>(let d:=FR.1 hi;let f:=x;show TA X Y U (Hd D e q X i a)<=18+(3*a/e9 k)*av X (tax D e β Y U i b₀) by linarith[Wz g.p6 d f ((lO (by decide) (h.T4.t O.bC)).te t) (by omega) w.n2 (w.cQ.t (nC.2 t)) (λx J=>spn g d J y u K w.n2 w.o6) (λx J x' f=>Rsk g d J f y u (by omega) w.pos)]);rw[Fd,FN,cr,nm,<-fm,<-vm X (range m) _] at p;have:av X (λx=>∑i∈range m,tax D e β Y U i b₀ x)<=6*m*b₀:=by simp only[tax,rG,Fd,<-fm,AA,AM];have:0<=HZ β m Y U:=vN λ_ _=>sg λ_ _=>XI ..;rw[show HZ β m U X=HZ β m X U by unfold HZ fog;rw[vm,vm];simp only[AW U,pw]] at V;unfold HZ at V this;linarith[w.log,Au x λx F=>pnp h.uP o.sub y (g.Ht _ F) lR (h.c4.t O.bC) o.d1 (lJ e) g.n6.dwn (λ_ _ _ _=>g.n6.zero _ _) w.pos,Au x λx F=>pnp h.uP c.sub u (g.f1.Ht _ F) lR (h.c4.t O.bC) c.d1 (lJ e) g.n6.dwn (λ_ _ _ _=>g.n6.zero _ _) w.pos]
  have:=al (p.t (by linarith only[mm this (dN (mN (by norm_num) w.n2) (e5 (by omega)).le:0<=3*a/e9 k),mm w.cT (Nn m)]:_<=24*(m:R0))) (mm (al (jJ h v O g o H l) (jJ h v O g.f1 c J l)) (mN (Nn m) w.n2));unfold TA TT;simpa only[TA,AA,AM,Av u,Av y,vm] using this
 have J:=g.Ht _ s _ Q;have K:=g.f1.Ht _ s _ v;let L i:=Rl (m0 D (lJ e i) (pA x y))+Rl (m0 D (lJ e i) (pA x z))-Rl (m0 X (q i) x);have F:=Fs (s:=range m) λi _=>(by rw[<-(by simp[L,RW,rt,Rd,Rm,(mJ J _).ne',(mJ K _).ne',(mJ s _).ne'];ring:Rl (RW D e q X i x y z)=L (i+1)-L i)];exact lr ..:L (i+1)-L i+a<=Hd D e q X i a x y z);rw[Fd,sG,FN,nm,cr] at F;simp only[L,BX s (λu F=>g.p6.f0 u F x s),Ro] at F;have:=Lj J (lJ e 0);have:=Lj K (lJ e 0);have hs:=O.rg;have:=RG (by norm_cast;omega:1<=(S:R0));have:0<=∑i∈range m,Hd D e q X i a x y z:=sg λ_ _=>lM ..;have:0<=(m:R0)*a:=mN (Nn _) w.n2;unfold TT f3 at*;split_ifs with H p p;any_goals linarith
 linarith[QZ (by omega) (by unfold T9;positivity) (mJ J _) (mJ K _) (mJ s _) (QP J H j.1) (QP K p j.2) (tgm h O s g.sub g.d1 _)]
section
def i4 Z:=LF (Z^2)
def rI Z:=i4 Z*Z^2
def lY d Z:=d*gS Z
def Q2 m:=2^(512*m)
lemma IG Z:Z<=i4 Z:=(gw two_pos).t u8
lemma dY:RD.P2 rI:=(show RD.P2 i4 from⟨2*2^120,λZ c=>by rw[pM];exact LZ (by bound)⟩).mul (RD.P2.pow _ RD.P2.id)
lemma jo m:gS (Q2 m)=512*m+1:=by simp[Q2,gS]
lemma QI m:d5 (Q2 m)=m:=by rw[d5,jo];omega
lemma qw(h:2<=Z) d:Q2 (lY d Z)<=Z^(1024*d):=by unfold Q2 lY;rw[<-ma,mC (512*d),pM];exact(Np (show 2^gS Z<=Z^2 by rw[gS,ps,mC,sq];exact NM h (Nw _ (by omega))) _).t (by rw[<-pM,<-ma];exact lR)
lemma yp{g}(G:RD.P2 g):∀ᶠ n in FT,g (Ty n)<=Sign.step n:=by filter_upwards[oY G 1,Sign.pT.e (FE 0)] with n h c;let O:=DW (Sign.step n);let hl:0<gS (Sign.step n):=Nc _;exact(log_lt_self _).le.trans ((NL two_pos (nf (show gS _<gS _ by omega))).t (Nw _ c.ne'))
end
end
end
end Brk
end
section
open Real
namespace RK
open Wv Sw Sw.oo SH PJ
open Ph (cH)
open DG (U uJ uh UN)
variable{n T:N0->N0}{H k:N0}{w:SC N0}{P A:N0->F0 C0}{f:N0->cH C0}
structure R1(n T:N0->N0):Prop where
 top:fL n U FT
 L6:∀k:N0,∀ᶠ i in U,Ty (n i)^k<=T i
 h0:∀k:N0,∀ᶠ i in U,T i^k<=oO (n i)
abbrev R1.bF(h:R1 n T):=tendsto_atTop_mono' _ ((h.L6 1).m λ_ x=>by simpa using x) (Tt.cp h.top)
def sV(e:R1 n T)(h:0<H):SC N0 where
 U:=Ultrafilter.of FT;b4 i:={i};M1 i j:=by simp[Ec]
 n:=n;L i:=H*log (T i);cn:=by simp_all
 cl:=by simp_all
 np:=e.top.e (FE 0);lp:=(RT.cp (Tn.cp e.bF)).const_mul_atTop (tP.2 h)
lemma s5(e:R1 n T)(h:0<H)(k:N0){b:R0}(a:b*H=k):∀ᶠ i in U,(sV e h).R b i=(T i:R0)^k:=by filter_upwards[e.bF.e (FE 0)] with i p;rw[SC.RF,show(sV e h).L i=H*log (T i) from rfl,<-ma,a,RN,Rp (tP.2 p)]
lemma aJ1{i}(h:0<w.n i) a:w.aJ 1 a i=w.n i*w.R a i:=by simpa using Kt (a:=a) h 1
lemma main(W:w.JF)(m:∀ᶠ i in w.F,w.n i<=Ty (w.n i)*#(A i)):w.WM A:=by intro r c;filter_upwards[W.Ty (-r) (by linarith),m,w.np] with i H h b;rw[Rn (by simp),Rk] at H;rw[aJ1 b,<-ld (w.rP ..),div_eq_inv_mul];exact(by exact_mod_cast h:(w.n i:R0)<=Ty (w.n i)*(A i).card).t (ml H (by simp))
abbrev p8(P:N0->F0 C0)(f:N0->cH C0)(i:N0):Pu:=⟨P i,f0 (f i),s4 (f i),(f i).L4⟩
lemma oC{i}(h:F1 (f i) (P i)):(p8 P f i).oC:=λ_ x _ y=>(h.ok _ x _ y).s
def r6(T H:N0):=1/(T:R0)^H
lemma bnd{f}{x p}(h:AK.B5 f p i1 x)(o:‖p‖<=1):‖f0 f x‖<=4/\‖s4 f x‖<=4:=by
 have:i1<=1:=by unfold i1;norm_num
 constructor<;>grind[nA (f0 f x) p,nA (s4 f x) p,h.1,h.2]
end RK
end
section
open Real
namespace Wv
variable{ι κ α β γ:Type}{w:SC ι}{v:SC κ}{x:ι->α}{y:ι->β}{z:ι->γ}{i j k:ι}{s t:Set ι}{d a e b r c:R0}
variable{p q:κ->ι}{X Y Z:ι->C0}{f g h k l m:ι->C0}{F G:R0->R0}{C:ι->Pu}
variable{M:ι->AF}{A B S:ι->F0 C0}{U V:ι->F0 α}
open Sw Sw.oo
lemma SC.DT.RF(s:w.DT C A B)(e:w.QC C A a)(D:0<a)(smooth:r<0):∀ᶠ i in w.F,∃S:F0 C0,(S⊆A i\/S⊆B i)/\w.aJ 1 r i<=#S/\∀U⊆S,iB (C i) U (w.R (-(1)) i)->(#U:R0)<w.aJ 1 (-(2+r)) i:=by
 let⟨_,v,p,X,F,b,h,U,T,H⟩:=s.S3 e D;let⟨_,l,t,Z,g⟩:=zU (v.o0 p);let S i:=(Z i).image X∩(U∘p) (t i);have Y:(0:R0)<=1:=(by norm_num);apply b.e8.1;apply g.l0.e8.1;filter_upwards[h.shl (oK U) (Eo H) g r smooth,show ∀ᶠ i in l.F,∀V⊆S i,iB (C (p (t i))) V (l.R (-(1)) i)->(#V:R0)<l.aJ 1 (-(2+r)) i by
  by_contra k;have E:=a9 k;push Not at E;let⟨G,K⟩:=E.choice;let B i:=G i∩S i;have d:l.Ae B 1 (-(2+r)):=λr V=>(K.and (l.lt V 1)).m λi s=>by rw[show B i=G i from inter_eq_left.2 s.1.1];exact s.2.le.trans s.1.2.2
  have f:=K.m λ_ h=>h.2.1;let⟨_,n,c,z,T,H,I⟩:=d.Pck;choose q hq D using λi=>Fi.1 ((fR.t FL) (H i));have M:=g.p5 T;have o:=M.iZa (q:=q) hq;have P:X∘q=z:=funext D;have Q:=h.pN.f2.eq ⟨o,M.l0,λi=>(((v.o0 p).M1 ..).1 (M.sJ i (hq i))).s⟩;have E:=(h.hi.a4 (h.s3 _ Y).lo (h.pN.px _ X)).l0 (o.o0 ((v.o0 p).px (C∘p) (1) X));rw[<-o.px,P,Q]at E;choose! m K using λi (g:(B i).Nonempty)=>g;have j:=(T.l5.e f).m λi s=>T.R _ i▸s _ (FL (H i)) _ (FL (K _ ⟨_,H i⟩));have J:=(OO (j.m λ_ h=>h.1):n.O (cu ((C∘p)∘t∘c) z-cu ((C∘p)∘t) m∘c) (-(1))).rk;have x:=(OO (j.m λ_ h=>h.2):n.O (cv ((C∘p)∘t∘c) z-cv ((C∘p)∘t) m∘c) (-(1))).rk;rw[T.c0]at J x;have M:=I.le (E.C6 ((J.trans (rX _ _ _).rk).p0 (x.trans (rX _ _ _).rk)));rw[h.l8 Y]at M;let c:(v.o0 p).AR (C∘p) (Wv.VL∘(C∘p)) X F:=⟨h,λ_ _ e=>cA Wv.VL (h.pN.f2 e),Eo λi x _ y _=>by simpa[Wv.VL] using((v.o0 p).rP (-1) i).le,h.Lv,Oz _ _,Oz _ _⟩;let⟨_,v,p,q,T,H,L⟩:=c.Zo;have y:=(c.wL.f4.l0 T.ll).C2 (L.lV T.ll X);norm_num at y;have h:=SC.Du.mk (c.l0 T.ll) H y;let⟨_,v,P,Q,G,H,L⟩:=h.ll.Zo;have B:v.Th _ _ _ _ F:=⟨h.e3.l0 G.ll,H.wL,L.lV G.ll (Wv.jn (X∘p) (X∘q))⟩;let⟨_,l,u,r,n,A,L⟩:=H.Zo;have T:=(B.xL.l0 n.ll).C2 (L.lV n.ll (Wv.jn (Wv.jn (X∘p∘P) (X∘q∘P)) (X∘p∘Q)));norm_num at T;let o:=G.ll.comp n.ll;have H:=SC.Qr.mk (h.ll.l0 o) (h.right.l0 o) (H.l0 n.ll) A T;let⟨_,l,_,_,N,o,L⟩:=H.o2.Zo;linarith only[smooth,M,ml (SC.Qt.mk (H.l0 N.ll) o (L.lV N.ll (f9 (X∘p∘P∘u) (X∘q∘P∘u) (X∘p∘Q∘u) (X∘p∘Q∘r)))).rh.1 Y]]with i k o;simp only[SC.R,(g.l0.aJ ..).t (b.aJ ..)]at k o;exact⟨S i,T.elim (λh=>.inl (h▸fR)) λh=>.inr (h▸fR),k,o⟩
end Wv
namespace RK
open Wv Sw Sw.oo SH PJ
open Ph (cH)
open DG (U uJ uh UN)
variable{n T:N0->N0}{H d k B C:N0}{w:SC N0}{P X A:N0->F0 C0}{D:N0->F0 R0}{f g:N0->cH C0}
def RG n T H (f:cH C0) P:=∃S⊆P,n<=T*#S/\(∀x∈S,‖f0 f x‖<=4)/\∀U⊆S,(∀x∈U,∀y∈U,‖f0 f x-f0 f y‖<=r6 T H/\‖s4 f x-s4 f y‖<=r6 T H)->T^(2*H)*#U<=T*n
def HL2 n T H C B:=∀P D X A a f,Gr P D n C B (Ty n) (oO n)->Lb.SJ P n B->AK.Pq f P X A a n (Ty n) i1->¬SV f A a n T (r6 T H)->RG n T H f P
lemma u3 d C B (l:0<H):∃k:N0,∀n≥k,∀T:N0,Ty n^(k+1)<=T->T<=2^(Ty n^d)->HL2 n T H C B:=by
 suffices t7:∀n T,R1 n T->∀ᶠ i in U,HL2 (n i) (T i) H C B by by_contra! h;choose n l T m G b using h;have a:fL n U FT:=(ta l ti).mono_left uJ;exact(t7 n T ⟨a,λj=>by filter_upwards[uJ (Fg j),(Tt.cp a).e (FE 0)] with i J c;exact(NL c (by omega)).t (m i),λj=>by filter_upwards[a.e (Brk.yp ((RD.P2.pow d RD.P2.id).mul (RD.P2.c2 j)))] with i J;exact(Np (G i) j).t (by rw[<-pM];exact(NL two_pos J).t (Rb _))⟩).exists.elim b
 intro n T e;have h:0<H:=by omega
 have:Nonempty (cH C0):=⟨AK.Kc (Rr _)⟩;unfold HL2;refine DG.Ua λP=>DG.Ua λD=>DG.Ua λX=>DG.Ua λA=>DG.Ua λK=>DG.Ua λf=>?_;by_contra t;have G:=UN.1 t;push Not at G;have o:(0:R0)<1/H:=by positivity
 have m:(0:R0)<H:=tP.2 h;have s1:=s5 e h 1 (b:=1/H) (by field_simp;simp);have L:=s5 e h H (b:=1) (by simp);have O:∀ᶠ i in U,∀m:N0,(sV e h).aJ 1 (-(1/H)) i<=m↔n i<=T i*m:=by filter_upwards[(sV e h).np,e.bF.e (FE 0),s1] with i c t s m;rw[aJ1 c,Rk,s,po,<-dE,di (tP.2 t),mC];exact_mod_cast Iff.rfl
 have cl:(sV e h).QC (p8 P f) A (1/H):=by filter_upwards[G,L,O] with i p s t V v a;exact lN λj=>p.2.2.2.1 (Or.inl ⟨V,v,(t #V).1 j,by rw[r6,Od];rwa[Rk,s] at a⟩)
 have F:=G.m λ_ g=>g.2.2.1;have u:(sV e h).DT (p8 P f) A K:=by
  have t:(sV e h).JF:=by
   constructor
   ·intro a;obtain⟨k,b⟩:=eG (a*H);filter_upwards[(sV e h).YR ((lD m).2 b),s5 e h k (dm _ m.ne'),e.h0 k,G.m λ_ g=>g.1.oO] with i S l c q;exact(l▸S).le.trans (by exact_mod_cast c.t q)
   intro r d;obtain⟨k,b⟩:=eG (1/(r*H));have j:(0:R0)<k:=(by positivity:(0:R0)<1/(r*H)).t b;filter_upwards[e.L6 k,s1,(sV e h).YR (show 1/(H:R0)<k*r by rw[dI m,ma];exact(dI (by positivity)).1 b)] with i S l c;rw[l,po] at c;change ‖(Ty (n i):R0)‖<=_;rw[Rn (by positivity)];exact le_of_pow_le_pow_left₀ (by exact_mod_cast j.ne') (SC.rP ..).le (by rw[Rpw];exact(by exact_mod_cast S:(Ty (n i):R0)^k<=T i).t c.le)
  refine⟨⟨t,DO _ _ (by simp[sV]),C,B,D,DO _ _ (by simp[sV]),G.m λ_ g=>⟨g.1.uP,g.2.1⟩⟩,F.m λ_ g=>oC g.f8,main t (F.m λ_ g=>g.m0),main t (F.m λ_ g=>g.zm),?_,?_,?_⟩<;>filter_upwards[F] with i S
  ·exact(uS S.ll S.right).t S.sub
  ·intro x j;exact(fU.1 j).elim (λj=>bnd (S.zero x j) (by simp)) λj=>bnd (S.o2 x j) (by simp)
  intro x j y Y;obtain⟨a,b⟩:=(Ue S).op.c3 x j y Y;exact⟨lT (by norm_num) a.L6,lT (by norm_num) b.L6⟩
 suffices p:∀ᶠ _ in U,False by exact p.exists.elim (λ_ z=>z)
 filter_upwards[u.RF cl o (lZ.2 o),u.bound,u.sub,G,O,s1,L,s5 e h (2*H) (b:=2) (by push_cast;rfl),(sV e h).np,e.bF.e (FE 0)] with i J d k W t j x R N Z;apply W.2.2.2.2;let⟨S,G,M,q⟩:=J;have v:S⊆A i∪K i:=G.elim (λc=>c.t nB) λc=>c.t sU;refine⟨S,v.t k,(t _).1 M,λx a=>(d x (v a)).1,?_⟩;intro B b y;have p:=q B b (by rw[Rk,x,<-Od];exact y);have z:0<(T i:R0):=by exact_mod_cast Z
 rw[aJ1 N,show-(2+-(1/H):R0)=-2+1/H by ring,RB,Rk,R,j,po,inv_mul_eq_div,<-mul_div_assoc,lt_div_iff₀ (by positivity),mC,mC ((sV e h).n i:R0)] at p;change T i^(2*H)*#B<=T i*(sV e h).n i;exact_mod_cast p.le
open Brk Flw in
lemma law(Y:0<C):∃m:N0,1000000<=m/\∀j:N0,∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->∀f X A A',AK.Pq f P X A A' n (Ty n) i1->∃t:N0,gS n<=t/\t^j<=n/\RG n t (2*(m*24)) f P:=by
 obtain⟨k,k1⟩:=eG (max 32 (12*(1000000*RE 1000000)));have k2:32<=k:=nC.1 ((lM ..).t k1.le);have:=e5 (by omega:0<k);let b:=(3*1000000/e9 k)⁻¹;have b1:0<b:=by bound
 obtain⟨p,p1⟩:=eG (max (6/b) (1/(b*b)));have p2:0<p:=tP.1 (p1.trans' (by positivity));obtain⟨d,d1,d2⟩:∃d:N0,2<=d/\∀Z:N0,2<=Z->p*gS (6*rI Z*rI Z)<=lY d Z:=by obtain⟨d,h⟩:=((RD.P2.c2 6).mul dY).mul dY;refine⟨2+p*(d+1),by omega,λZ O=>?_⟩;have o:1<=gS Z:=Nc _;apply lT (Nm p (((Sign.LN (h _ O)).t (Bw _ _)).t (NA o _)));unfold lY;rw[aM _ (p*_)];exact lT (lE (by ring)) (ND _ _)
 obtain⟨B,c⟩:=Lb.IZ Y;let m0:=PJ.bd (bC p) (2*d)+1000000;let L:=2*(m0*24);obtain⟨m,V⟩:=u3 (1024*d) C B (by unfold L m0;positivity:0<L);let M:=m+1;obtain⟨e,E⟩:=(RD.P2.c2 (8*(2*d))).mul dY;refine⟨m0,by unfold m0;omega,?_⟩;intro j;filter_upwards[c,Sign.Hw,Tt.e (Fg (2000000+B+C)),yp RD.P2.id,Fg m,Tt.e (Sign.py M),yp (RD.P2.pow (1024*d) RD.P2.id),Sign.pT.e (Sign.py 6),Tt.e (Sign.py e),yp ((RD.P2.pow (1024*d) RD.P2.id).mul (RD.P2.c2 j))] with n y w S a z T c o O W;have c:=(qw (by omega) d).t c;have:=w.rg;have g:2<=Sign.step n:=by omega
 intro P D R F f X A A' G;have hs:=y P D R F;have h:Gr P D n C B (Ty n) (oO n):=⟨R,Ph.Yy R hs,Sign.Qf R hs,by omega,by omega,by omega,lR,(Gi w).1,a.t ((Nf (n:=Sign.step n)).le.trans (Rb n))⟩;have w:=V n z;by_contra! R0';have U:∀t,2^Ty n<=t->t<=2^(Ty n^(1024*d))->SV f A A' n t (r6 t L):=by intro t u y;by_contra v;have E:oO n<=n:=lT ((Nt _ two_pos).t (lT (Nat.le_self_pow (by decide:6≠0) _) ((Nat.le_self_pow (by decide:13≠0) _).t (Nt _ (by decide:0<30))))) h.wN;exact R0' t ((log_lt_self _).le.t u) (((Np y j).t (by rw[<-pM];exact(NL two_pos W).t (Rb _))).t E) (w t (T.t u) y P D X A A' f h hs G v)
 generalize Ty n=Z at *;have O:8*(2*d)*rI Z<=2^Z:=(E _ (by omega)).t O;have Z2:2<=Z:=by omega
 have hK:i4 Z<=rI Z:=Nr _ (pP (by omega) _);have hZ:=(IG Z).t hK;have y:gS Z+1<=lY d Z:=by have:=Nl (gS Z) d1;have:0<gS Z:=Nc _;unfold lY;omega
 have w:=by have S:=Te (T:=2^Z) (s:=Q2 (lY d Z)) (by simp) (by rw[jo];omega) (by rw[QI,<-pS,gS,nw one_lt_two];have t:=NL two_pos y;rw[ps] at t;have:=log_lt_self Z;omega);rwa[SH.t9,QI] at S
 have hm:=lO (Nc _) y;have sp:En (Q2 (lY d Z)) (rI Z) Z (oO n):=⟨lT (by omega:1000<=Z) ((log_lt_self _).le.trans (NL two_pos (by omega))),(Nm 2 (Np c 5)).t ((ud g (by decide:5<6)).t (o.t (Rb _))),NL two_pos (c.trans_lt (lt_self_pow₀ g (by decide))),hZ,(((Nl _ (by decide:2<=6)).t (Nr _ (by omega))).t (log_lt_self _).le).t (NL two_pos (((Nt _ p2).t (d2 _ Z2)).t (Nt _ (by decide:0<512))))⟩;have x:PJ.PQ (bC p) (2*d) (i4 Z) (rI Z) (2^Z) (lY d Z) Z (oO n):=⟨lT (by decide) (BK p2),by omega,IG _,hK,(Nt _ (by omega:0<8*(2*d))).t O,O,rsr (by omega) lR Z2 lR _,w.t ((NL two_pos (NC _)).t sp.KB)⟩;have K:OW (lY d Z) (rI Z) k 1000000 b:=⟨by omega,by norm_num,(lr ..).t k1.le,b1,by exact_mod_cast(by omega:2*1000000<=rI Z),(MI (by positivity:3*1000000/e9 k≠0)).le,Gx b1 (by omega) ((dI (by positivity)).1 (Ll (lr ..) p1)).le (d2 _ Z2)⟩;have:Rl (Q2 (lY d Z))<=1024*lY d Z:=(gg (by have:=sp.rg;omega)).t (by exact_mod_cast(show gS (Q2 (lY d Z))<=1024*lY d Z by rw[jo];omega));obtain⟨r,I,J,J',e⟩:=xL h G lR (x.top.t (Ts.t (u8.t x.eZa)));obtain⟨X,Y,U,a,q,M,Q,J,V,c',o⟩:=w9 h e x (λi _ g=>SV.i6 (U _ Ts (((Tm (x.pos h.T4) g).t (u8.t w)).t (NL two_pos (qw h.T4 d)))) lR (one_div_pow_le_one_div_pow_of_le (by exact_mod_cast Nat.one_le_two_pow.trans Ts) (by unfold L m0;omega))) hm;generalize lY d Z=m at *;have y:=DN h.pos V.d1;have d:=DN h.pos c'.d1;have e:=DN h.pos o.d1;obtain⟨r,-,E⟩:=ei _ (λr=>HZ (Nj f p r a) m X Y+HZ (Nj f p r a) m Y U+HZ (Nj f p r a) m U X) ⟨0,FR.2 p2⟩;have:=aW ⟨0,FR.2 p2⟩ E;rw[AA,AA] at this;have:=mm (show (2:R0)/p*3<=b by rw[de,di (tP.2 p2)];linarith[(dI b1).1 (Ll (lM ..) p1)]) (Nn m);have:=zV f a p m y d;have:=zV f a p m d e;have:=zV f a p m e y;have g:=TRC p2 J h.uP V c'.sub o.sub r;have i:=TRC p2 J h.uP c' o.sub V.sub r;have j:=TRC p2 J h.uP o V.sub c'.sub r;generalize Nj f p r a=β at *;have l:=TB h hs sp w K k2 x.bF g i j (Ag p2 V c'.f1 lR r) (Ag p2 V.f1 o lR r) (by linarith);have u:=TB h hs sp w K k2 x.bF i j g (Ag p2 c' o.f1 lR r) (Ag p2 c'.f1 V lR r) (by linarith);have v:=TB h hs sp w K k2 x.bF j g i (Ag p2 o V.f1 lR r) (Ag p2 o.f1 c' lR r) (by linarith);have:=(Hk ..).trans_le (al (al l.1 u.1) v.1);have:=this.trans' (aW y λx hx=>aW d λy hy=>aW e λz hz=>by
  rcases lrg _ _ _ with F|F|F
  ·exact(l.2 _ hx _ hy _ hz F).t ((La (TC K.n2)).t (La (TC K.n2)))
  ·exact(u.2 _ hy _ hz _ hx F).t ((lA (TC K.n2)).t (La (TC K.n2)))
  exact(v.2 _ hz _ hx _ hy F).t (lA (an (TC K.n2) (TC K.n2))));linarith[(tP.2 hm:(0:R0)< m)]
end RK
end
section
open Real
namespace Lo
open Sw Sw.oo
variable{P X:F0 C0}{n C k j:N0}{D:F0 R0}
 {a b x y:C0}{r s:R0}{f g:M0}{F:F0 M0}
lemma uD(h:unit g)(s:QD):Js (i2 g) (Js g s)=s:=by simp[Js,UG h,u9 h]
lemma sW(f g:M0)(s:QD):Js (comp f g) s=Js f (Js g s):=by simp[Js,Vd]
lemma Ir(h:unit g)(P:F0 C0):iJ g (iJ (i2 g) P)=P:=by unfold iJ;rw[image_image,show a0 g∘a0 (i2 g)=id from funext (rZa h),image_id]
lemma qh(h:unit f)(g:M0)(P:F0 C0):Ht P (comp (i2 f) g)=#(iJ f P∩iJ g P):=by rw[Ht,gO,<-iW h,Ir h,inter_comm]
lemma cm(h:unit g):fI (comp g):=by intro a b e;have eq (x:C0):a0 a x=a0 b x:=inj h ((Vo _ _ _).s.t ((cA (λf=>a0 f x) e).t (Vo _ _ _)));exact EO zero_ne_one (eq 0) (eq 1)
lemma TH(p:∀g∈F,unit g)(u:∀g∈F,2<=Ht P g):#F<=#P^4:=by
 have o (g)(G:g∈F):∃a∈P,∃b∈P,a≠b/\a0 g a∈P/\a0 g b∈P:=by have h:=u g G;rw[h9 (p _ G)] at h;obtain⟨a,H,b,c,i⟩:=oc.1 h;exact⟨_,(Fm.1 H).1,_,(Fm.1 c).1,i,(Fm.1 H).2,(Fm.1 c).2⟩
 choose! x v y w Z using o;have t:#P^4=#((P×ˢ P)×ˢ (P×ˢ P)):=by simp only[FC];ring
 rw[t];apply Fl (λg=>((x g,y g),(a0 g (x g),a0 g (y g))))
 ·intro g G;exact Fp.2 ⟨Fp.2 ⟨v g G,w g G⟩,Fp.2 (Z g G).2⟩
 ·intro g G f _ e;simp only[Prod.mk.injEq] at e;exact EO (Z g G).1 (by rw[e.2.1,e.1.1]) (by rw[e.2.2,e.1.2])
theorem Hb(w:0<C)(M:0<j):∃K:N0,∀ᶠ n:N0 in atTop,∀(P:F0 C0)(D:F0 R0),SP P D n C->∀(k:N0),2<=k->∀F:F0 M0,(∀g∈F,unit g)->(∀g∈F,k<=Ht P g)->#F^j*k^(9*j+3)<=K*n^(9*j+3):=by
  obtain⟨K,J⟩:=gW w M;refine⟨K*(bound 2 1 C)^(3*j+1)+24^(9*j+3),?_⟩;filter_upwards[J,Fg 1] with n V H;intro P D p k O F c v;have u:#F<=n^4:=(TH c (λg h=>O.t (v g h))).t
    (by rw[p.basic.s3]);by_cases h:12*2<=k
  · have W:#(uZ P F)*k^3<=bound 2 1 C*n^4:=by apply Uh (by decide) p.basic.f5 p.pos (by rw[p.basic.s3,oM]) p.s6 h;intro x i;obtain⟨g,G,i⟩:=Fb.1 i;refine(v g G).t (Fc ?_);intro y o;obtain⟨o,e⟩:=fi.1 o;exact Fm.2 ⟨e,(cy (c g G) p.basic).c5 _ i _ o⟩
    have L:=V P D p F c (u.t (NL H (by decide)));apply le_of_mul_le_mul_right _ (pP H (3*j+1));calc
      _=(#F^j*n^(3*j+1))*(k^3)^(3*j+1):=by rw[<-pM,show 3*(3*j+1)=9*j+3 by ring];ring
      _<=_:=Nl _ L
      _=K*(#(uZ P F)*k^3)^(3*j+1):=by rw[mP,ma]
      _<=K*(bound 2 1 C*n^4)^(3*j+1):=by gcongr
      _=(K*(bound 2 1 C)^(3*j+1))*n^(9*j+3)*n^(3*j+1):=by rw[mP,<-pM,ma _ (n^(9*j+3)),<-pow_add,show 4*(3*j+1)=9*j+3+(3*j+1) by ring,ma]
      _<=_:=Nl _ (Nl _ (NR _ _))
  ·calc
      _<=(n^4)^j*24^(9*j+3):=NM (Np u _)
          (Np (by omega) _)
      _<=n^(9*j+3)*24^(9*j+3):=by rw[<-pM];exact Nl _ (NL H (by omega))
      _<=_:=by rw[mC];exact Nl _ (ND _ _)
section
variable{ι:Type*}{F:F0 ι}{X:ι->F0 C0}{r:N0}
lemma row(h:F.Nonempty)(p:#F^2<=r*#(pr F X n r)):∃i∈F,#F<=r*#(F.filter λj=>n<=r*#(X i∩X j)):=by rw[pr,fF,fP,sq] at p;unfold Ov at p;simp only[fF];exact pea h _ p
end
end Lo
end
open Real
namespace Lo
open Sw Sw.oo
variable{P A B S X Y:F0 C0}{n C T q d k m j l:N0}{D:F0 R0}{a b x y z:C0}{r s:R0}{f g:M0}
open Sw.Circle
variable{M K E H R W t:N0}{V:F0 C0}{F:F0 M0}{ι:Type*}
def AI(V:F0 C0)(D:F0 R0):=∀x∈V,∀y∈V,‖x-y‖∈D
def tI(S:F0 C0):=(S×ˢ S)×ˢ S
lemma Tc(S:F0 C0):#(tI S)=#S^3:=by rw[tI,FC,FC];ring
variable{I:F0 ι}{U:ι->F0 C0}{Z:F0 JT}
def lk(D:F0 R0)(z:JT)(y:C0):=‖y-z.1.1‖∈D/\‖y-z.1.2‖∈D/\‖y-z.2‖∈D
def gu(V:F0 C0)(D:F0 R0)(z:JT):=V.filter (lk D z)
lemma gC(i:Z⊆TR A)(V:F0 C0)(D:F0 R0):(∑z∈Z,#(gu V D z))<=∑y∈V.filter (λy=>2<=d3 A D y),(d3 A D y)^3:=by
 let L:=V.filter (λy=>2<=d3 A D y);have u (z)(h:z∈Z):gu V D z=L.filter (lk D z):=by refine Subset.antisymm ?_ λy e=>Fm.2 ⟨(Fm.1 (Fm.1 e).1).1,(Fm.1 e).2⟩;intro y e;obtain⟨e,c⟩:=Fm.1 e;obtain⟨O,J,v⟩:=Fo.1 (Fp.1 (i h)).1;exact Fm.2 ⟨Fm.2 ⟨e,oc.2
  ⟨_,Fm.2 ⟨O,c.1⟩,_,Fm.2 ⟨J,c.2.1⟩,v⟩⟩,c⟩
 rw[fc rfl (λz i=>cA card (u z i)),swt Z L (lk D)];refine Fs λy e=>?_;rw[d3,<-Tc];apply Fc;intro z h;obtain⟨h,c⟩:=Fm.1 h;obtain⟨w,G⟩:=Fp.1 (i h);obtain⟨o,p,_⟩:=Fo.1 w;exact Fp.2 ⟨Fp.2 ⟨Fm.2 ⟨o,c.1⟩,Fm.2 ⟨p,c.2.1⟩⟩,Fm.2 ⟨G,c.2.2⟩⟩
lemma mK(v:ι->N0)(u:0<k)(h:2*(∑i∈I,v i)<=#I*k):#I<=2*#(I.filter λi=>v i<=k):=by
 let L:=I.filter λi=>v i<=k;have p:#(I \ L)*k<=∑i∈I,v i:=by refine(l7 _ v (b:=k) ?_).t (sO fS);intro i c;obtain⟨c,o⟩:=mem_sdiff.1 c;exact lG λw=>o (Fm.2 ⟨c,w⟩)
 have e:=fa (Ff (λi=>v i<=k) I);change #(I \ L)+#L=#I at e;change _<=2*#L;exact NO (by nlinarith only[h,p,cA (·*k) e]) u
structure CT(P:F0 C0)(D:F0 R0)(n C T:N0):Prop where
 eu:SP P D n C
 bg:1000000000000<=T
 CV:4000000000*(C+1)<=T
 log:gS n<=T
 Sz:T^15<=n
lemma CT.pos(h:CT P D n C T):0<T:=by have:=h.bg;omega
lemma CT.os(h:CT P D n C T):0<n:=(pP h.pos _).te h.Sz
def fb(P:F0 C0)(n K:N0):=∀k≥2,∀F:F0 M0,(∀f∈F,unit f)->(∀f∈F,k<=Ht P f)->#F^1*k^12<=K*n^12
section
variable{κ α:Type*}{L:F0 κ}{u v J:N0}
lemma hR[DecidableEq κ](φ:ι->κ)(c:∀i∈I,φ i∈L)(h:∀x∈L,m*#(I.filter λi=>φ i=x)<=k):m*#I<=#L*k:=by have e:=uw _ _ h;rwa[<-fm,Fe,FO c] at e
lemma vi[DecidableEq κ](φ:ι->κ)(o:∀J⊆I,(∀x∈J,∀y∈J,φ x=φ y)->m*#J<=k):m*#I<=#(I.image φ)*k:=by refine hR φ (λi e=>FM _ e) ?_;intro x O;exact o _ (Ff ..) λ_ h _ c=>(Fm.1 h).2.t (Fm.1 c).2.s
lemma gd[DecidableEq κ][DecidableEq α](φ:ι->κ)(ψ:ι->α):#(I.image (λi=>(φ i,ψ i)))<=#(I.image φ)*#(I.image ψ):=by rw[<-FC];exact Fc (ft.2 (λx h=>Fp.2 ⟨FM _ h,FM _ h⟩))
lemma IP{c:ι->ℤ}(h:∀x∈I,∀y∈I,(d:R0)*((c x:R0)+1-c y)<=K):d*#(I.image c)<=K:=by
 rcases I.eN with e|e
 ·simp[e]
 obtain⟨x,hx,O⟩:=I.exists_max_image c e;obtain⟨y,hy,i⟩:=I.exists_min_image c e;have hs:I.image c⊆Icc (c y) (c x):=ft.2 λa o=>FK.2 ⟨i _ o,O _ o⟩;refine(Nm d (Fc hs)).t ?_;rw[IC];have o:c y<=c x+1:=by have:=i x hx;omega
 have ht:(d:ℤ)*((c x+1)-c y)<=K:=by exact_mod_cast h x hx y hy
 zify;rwa[Int.toNat_sub_of_le o]
def bin(k:N0)(s:R0):ℤ:=⌊(k:R0)*s⌋
lemma lW(k:N0)(s:R0):(bin k s:R0)<=k*s:=If _
lemma fu(k:N0)(s:R0):k*s<=(bin k s:R0)+1:=(Il _).le
lemma bc(h:bin k r=bin k s):(k:R0)*|r-s|<=1:=by
 have c:=lW k r;have e:=fu k r;rw[h] at c e;rw[<-ao (Nn (α:=R0) k),<-ab,aL]
 constructor<;>linarith[lW k s,fu k s]
lemma Ex{φ:ι->R0}(e:d<=k)(o:0<R)(h:∀x∈I,∀y∈I,(d:R0)*|φ x-φ y|<=R):d*#(I.image λx=>bin k (φ x))<=3*R*k:=by
 apply IP;intro x O y hy;have i:(d:R0)<=R*k:=by exact_mod_cast e.t (Nt _ o)
 have c:(d:R0)*(φ x-φ y)<=R:=(mm (le_abs_self _) (by positivity)).t (h x O y hy)
 push_cast;linarith only[i,mm (lW k (φ x)) (Nn (α:=R0) d),mm (fu k (φ y)) (Nn (α:=R0) d),mm c (Nn (α:=R0) k)]
lemma et{φ:ι->R0}(c:0<k)(e:0<R)(h:∀x∈I,∀y∈I,|φ x-φ y|<=R):#(I.image λx=>bin k (φ x))<=3*R*k:=by simpa only[oM] using Ex (I:=I) (φ:=φ) (d:=1) c e (by simpa)
variable{φ ψ:C0->R0}
structure Dt(X:F0 C0)(n T q:N0):Prop where
 pos:0<q
 bg:1000000000000<=T
 mass:n<=T*#X dim:∀x∈X,‖x‖<=4
 SM:∀B⊆X,(∀x∈B,∀y∈B,‖x-y‖<=1/(q:R0)^2)->q^4*#B<=T*n
lemma rR(z x:C0):|z.re-x.re|<=‖z-x‖:=Ca (z-x)
lemma In(z x:C0):|z.im-x.im|<=‖z-x‖:=Ci (z-x)
lemma tW(z x:C0):‖z-x‖<=|z.re-x.re|+|z.im-x.im|:=Cl _
lemma eR(x y:C0):‖x-y‖<=‖x‖+‖y‖:=norm_sub_le ..
lemma Dt.diam(h:Dt X n T q)(c:x∈X)(e:y∈X):‖x-y‖<=8:=(eR ..).t (by linarith[h.dim x c,h.dim y e])
lemma rA(h:Dt X n T q)(hs:A⊆X)(hu:u<=q^2)(hv:v<=q^2)(hr:0<R)(hx:∀x∈A,∀y∈A,(u:R0)*|φ x-φ y|<=R)(hy:∀x∈A,∀y∈A,(v:R0)*|ψ x-ψ y|<=R)(hl:∀x∈A,∀y∈A,‖x-y‖<=4*(|φ x-φ y|+|ψ x-ψ y|)):u*v*#A<=576*R^2*T*n:=by
 let k:=8*q^2;have hk:q^2<=k:=Nt _ (by decide);let a:=λx=>bin k (φ x);let b:=λx=>bin k (ψ x);have he:u*v*#(A.image (λi=>(a i,b i)))<=(3*R*k)^2:=by refine(Nm _ (gd a b)).t ?_;rw[mul_mul_mul_comm,sq];exact NM (Ex (hu.t hk) hr hx) (Ex (hv.t hk) hr hy)
 have hf:q^4*#A<=#(A.image (λi=>(a i,b i)))*(T*n):=by
  refine vi _ ?_;intro J hj hg;apply h.SM J (hj.t hs);intro x c y e;have O:=bc (k:=k) (r:=φ x) (s:=φ y) (cA Pf (hg x c y e));have o:=bc (k:=k) (r:=ψ x) (s:=ψ y) (cA Ps (hg x c y e));have hp:=h.pos;rw[le_div_iff₀ (by positivity)];unfold k at O o
  push_cast at O o;linarith only[O,o,mm (hl x (hj c) y (hj e))
   (sN (q:R0))]
 refine No ?_ (pP h.pos 4);calc
  _=u*v*(q^4*#A):=by ring
  _<=_:=Nm _ hf
  _=u*v*#(A.image (λi=>(a i,b i)))*(T*n):=by ring
  _<=_:=Nl _ he
  _=_:=by unfold k;ring
lemma Sr(h:Dt X n T q)(hs:A⊆X)(i:d<=q^2)(O:0<R)(o:∀x∈A,∀y∈A,(d:R0)*‖x-y‖<=R):d^2*#A<=576*R^2*T*n:=by
 rw[sq d];refine rA h hs i i O (φ:=Complex.re) (ψ:=Complex.im) ?_ ?_ ?_
 ·exact λx c y e=>(mm (rR x y)
  (Nn _)).t (o x c y e)
 ·exact λx c y e=>(mm (In x y)
  (Nn _)).t (o x c y e)
 exact λx _ y _=>by linarith[tW x y,nN (x-y)]
lemma Tr(g:R0->R0)(h:∀s,|g s|<=1)(e:∀r s,|g r-g s|<=|r-s|)
  {t u':R0}(i:0<=t)(c:t<=10)(r s:R0):
  |t*g r-u'*g s|<=|t-u'|+10*|r-s|:=by
 rw[show t*g r-u'*g s=(t-u')*g s+t*(g r-g s) by ring];refine(ba ..).t ?_;rw[ab,ab,ao i];exact al (mul_le_of_le_one_right (aN _) (h s))
  (mL c (e r s) (aN _) (by norm_num))
lemma pO{x y:C0}(h:‖x‖<=10):‖x-y‖<=4*(|10*x.arg-10*y.arg|+|‖x‖-‖y‖|):=by have e:=Tr cos abs_cos_le_one abs_cos_sub_cos_le (u':=‖y‖) (nN _) h x.arg y.arg;have c:=Tr sin abs_sin_le_one abs_sin_sub_sin_le (u':=‖y‖) (nN _) h x.arg y.arg;simp only[Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg] at e c;rw[<-mb,ab,aO (show(0:R0)<10 by norm_num)];linarith[tW x y,aN (x.arg-y.arg),aN (‖x‖-‖y‖)]
lemma Au(h:Dt X n T q)(hs:A⊆X)(O:d<=q^2)(ht:∀x∈A,‖x-z‖<=10)(i:∀x∈A,(d:R0)*|‖x-z‖-r|<=10):d*#A<=T^2*n:=by
  have o:576*100^2<=T:=lT (by decide) h.bg;rw[<-oM d];refine lT (rA h hs (u:=1) (v:=d) (pP h.pos _) O (by decide:0<100)
    (φ:=λx=>10*(x-z).arg) (ψ:=λx=>‖x-z‖) ?_ ?_ ?_) ?_
  · intro x c y e
    push_cast;rw[<-mb,ab,aO (by norm_num:(0:R0)<10)];linarith[AU (x-z).arg (y-z).arg,Complex.abs_arg_le_pi (x-z),Complex.abs_arg_le_pi (y-z),pi_lt_four]
  · intro x c y e
    push_cast;have:=mm (abs_sub_le ‖x-z‖ r ‖y-z‖) (Nn (α:=R0) d);rw[aB r] at this;linarith[i x c,i y e]
  ·intro x c y e;simpa only[ss] using pO (y:=y-z) (ht x c)
  ·rw[sq T,ma (576*100^2),ma T];exact Nl _ o
lemma rd(x y z:C0):|‖x-y‖-‖x-z‖|<=‖y-z‖:=by simpa only[sB,nS z y] using abs_norm_sub_norm_le (x-y) (x-z)
def Tl(d:N0)(x:C0):=(bin d x.re,bin d x.im)
lemma TD(h:Tl d x=Tl d y):(d:R0)*‖x-y‖<=2:=by have c:=bc (k:=d) (r:=x.re) (s:=y.re) (cA Pf h);have e:=bc (k:=d) (r:=x.im) (s:=y.im) (cA Ps h);linarith only[c,e,mm (tW x y) (Nn (α:=R0) d)]
lemma Tb(h:Dt X n T q)(O:0<d):#(X.image (Tl d))<=576*d^2:=by
 refine(gd (I:=X) (λx=>bin d x.re) (λx=>bin d x.im)).t ?_;have c:∀x∈X,∀y∈X,|x.re-y.re|<=(↑(8:N0):R0):=by exact λx i y o=>(rR x y).t (by simpa using h.diam i o)
 have e:∀x∈X,∀y∈X,|x.im-y.im|<=(↑(8:N0):R0):=by exact λx i y o=>(In x y).t (by simpa using h.diam i o)
 exact(NM (et O (by decide) c)
  (et O (by decide) e)).tq (by ring)
def wd(d W:N0)(r s:R0):=(d:R0)*|r-s|<=W
def Lh(D:F0 R0)(n d W K:N0)(r:R0):=d*#(D.filter (wd d W r))<=K*n
lemma wd.comm(h:wd d W r s):wd d W s r:=by rwa[wd,aB]
lemma wd.add{u':R0}(h:wd d W r s)(c:wd d K s u'):wd d (W+K) r u':=by
 unfold wd at*
 push_cast;linarith only[h,c,mm (abs_sub_le r s u') (Nn (α:=R0) d)]
lemma Lh.SM(h:Lh D n d W K r)(e:0<d)
 {E:F0 R0}(i:E⊆D)(o:∀t∈E,wd d W r t):#E<=K*n/d:=by rw[NV e,mC];exact(Nm _ (Fc λt c=>Fm.2 ⟨i c,o _ c⟩)).t h
lemma lx(hn:0<n)(o:0<d)(i:#D<=T*n)
  {r:ι->R0}(c:∀x∈I,¬Lh D n d W K (r x))(O:∀s∈D,R*d*#(I.filter λx=>wd d W (r x) s)<=M*n):R*K*#I<=T*M*n:=by
 have e:#I*(K*n)<=d*∑x∈I,#(D.filter (wd d W (r x))):=by rw[fm];exact l7 _ _ (λx hx=>(lt_of_not_ge (c _ hx)).le)
 rw[swt I D (λx s=>wd d W (r x) s)] at e;have h:=uw _ _ O;rw[<-fm] at h;refine NO ?_ (nP o hn);calc
  _=R*d*(#I*(K*n)):=by ring
  _<=_:=Nm _ e
  _=d*(R*d*∑s∈D,#(I.filter λx=>wd d W (r x) s)):=by ring
  _<=_:=Nm _ (h.t (Nl _ i))
  _=_:=by ring
end
def LS(A B:F0 C0)(D:F0 R0)(K:N0):=∃L⊆A×ˢ D,#L<=#A*K/\∀x∈B,∀a∈A,‖x-a‖∈D->(a,‖x-a‖)∈L
lemma LS.shrink(h:LS A B D K)(o:V⊆B):LS A V D K:=by obtain⟨L,i,e,c⟩:=h;exact⟨L,i,e,λx p=>c x (o p)⟩
lemma LS.Of{p:C0->R0->Prop}[∀a b,Decidable (p a b)](G:∀a∈A,#(D.filter (p a))<=K)(o:∀x∈B,∀a∈A,‖x-a‖∈D->p a ‖x-a‖):LS A B D K:=by
 let L:=(A×ˢ D).filter (λu=>p u.1 u.2);refine⟨L,Ff ..,?_,λx O a c i=>Fm.2 ⟨Fp.2 ⟨c,i⟩,o _ O _ c i⟩⟩;apply cY Pf (λu h=>(Fp.1 (Fm.1 h).1).1);intro a c;refine lT (Fl Ps ?_ ?_) (G a c)
 ·intro u h;obtain⟨h,w⟩:=Fm.1 h;exact Fm.2 ⟨(Fp.1 (Fm.1 h).1).2,by rw[<-w];exact(Fm.1 h).2⟩
 intro u h v J e;exact Pe ((Fm.1 h).2.t (Fm.1 J).2.s) e
lemma pE(h:LS A B D K)(i:∀x∈B,2<=d3 A D x):#B<=((#A*K)^2)*2:=by
  obtain⟨L,_,hs,G⟩:=h;have O (x)(c:x∈B):∃p∈L×ˢ L,p.1≠p.2/\Pa p.1 x/\Pa p.2 x:=by obtain⟨a,o,b,i,h⟩:=oc.1 (i x c);obtain⟨o,u⟩:=Fm.1 o;obtain⟨i,v⟩:=Fm.1 i;refine⟨((a,‖x-a‖),(b,‖x-b‖)),Fp.2 ⟨G x c a o u,G x c b i v⟩,λe=>h (cA Pf e),rfl,rfl⟩
  choose! p hp J using O;refine lT ?_ (Nl _ (Np hs _));rw[sq,<-FC];refine cY p hp ?_;intro q hq;by_cases hn:q.1=q.2
  · have hh (x)(c:x∈B):p x≠q:=by intro e;exact(J x c).1 (by rw[e,hn])
    rw[filter_false_of_mem hh,cE]
    decide
  apply wP hn;intro x c;obtain⟨w,rfl⟩:=Fm.1 c;exact(J x w).2
variable{κ α β:Type*}{L:F0 κ}{u v w p J G:N0}{φ ψ:C0->R0}
section
variable{c e:ℤ×ℤ}
structure Wr(P X:F0 C0)(D:F0 R0)(n C T q:N0):Prop where
 cK:CT P D n C T
 ds:Dt X n T q
 sub:X⊆P
 RM:T^10000*q^10<=n
 many:T^10000<=q
def cell(X:F0 C0)(d:N0)(c:ℤ×ℤ):=X.filter λx=>Tl d x=c
lemma el(x y:C0)(h:x∈cell A d c)(i:y∈cell A d c):(d:R0)*‖x-y‖<=2:=TD ((Fm.1 h).2.t (Fm.1 i).2.s)
namespace Wr
variable(h:Wr P X D n C T q)
include h
lemma pos:0<T:=h.cK.pos
lemma bg:1000000000000<=T:=h.cK.bg
lemma os:0<n:=h.cK.os
lemma qs:0<q:=h.ds.pos
lemma list:#D<=T*n:=h.cK.eu.s6.t (Nl _ (by have:=h.cK.CV;omega))
lemma Sz:#X<=n:=(Fc h.sub).t h.cK.eu.basic.s3.le
lemma close:AI X D:=λ_ i _ o=>h.cK.eu.basic.c5 _ (h.sub i) _ (h.sub o)
lemma flat(o:A⊆X):cQ A 2:=λx y i=>(Fc (ff _ (o.t h.sub))).t
 (h.cK.eu.basic.f5 x y i)
lemma SM{a:N0}(i:a<=1000000000000:=by decide):a<=T:=i.t h.bg
lemma up(i:u<=v:=by decide):T^u<=T^v:=NL h.pos i
lemma high(i:u<=10000:=by decide):T^u<=q:=(h.up i).t h.many
lemma Af(i:u<=10000:=by decide)(o:v<=10:=by decide):T^u*q^v<=n:=(NM (h.up i) (NL h.qs o)).t h.RM
lemma bound(i:d<=q)(c:ℤ×ℤ):d^2*#(cell X d c)<=T^2*n:=by refine(Sr h.ds (Ff ..) (i.t (NS (by decide:2≠0) _))
 (by decide:0<2) (λx o y O=>by simpa using el x y o O)).t ?_;rw[sq T];exact Nl _ (Nl _ (h.SM))
lemma sv(i:0<d)(o:d<=q)(c:ℤ×ℤ):#(cell X d c)<=T^6*n/d:=by
 rw[NV i,mC];exact(Nl _ (NS (by decide:2≠0) _)).t
  ((h.bound o c).t (Nl _ (h.up)))
end Wr
variable{GB:F0 (ℤ×ℤ)}{i:ℤ}
abbrev Bn:=ℤ×ℤ
def bD(q:N0):F0 Bn:=Icc 0 (q:ℤ)×ˢ Icc (-(9*q:ℤ)) (9*q:ℤ)
def alt(q:N0)(c:Bn)(x:C0):R0:=q*x.im-c.1*x.re-c.2
def iD(q:N0)(c:Bn)(x:C0):=|alt q c x|<=1
def bn(X:F0 C0)(q:N0)(c:Bn):=X.filter (iD q c)
lemma bs:bn X q c⊆X:=Ff ..
lemma angle(h:c∈bD q):|(c.1:R0)|<=q:=by obtain⟨O,o⟩:=FK.1 (Fp.1 h).1;rw[ao (by exact_mod_cast O:(0:R0)<=c.1)];exact_mod_cast o
lemma LH(h:c∈bD q)(x y:C0):(q:R0)*|x.im-y.im|<=|alt q c x-alt q c y|+q*|x.re-y.re|:=by rw[<-ao (Nn (α:=R0) q),<-ab,show(q:R0)*(x.im-y.im)=alt q c x-alt q c y+c.1*(x.re-y.re) by unfold alt;ring,ao (Nn (α:=R0) q)];refine(ba ..).t ?_;rw[ab];exact al lR (ml (angle h) (aN _))
lemma AB(hq:0<q)(o:c∈bD q)(x y:C0):‖x-y‖<=4*(|x.re-y.re|+|alt q c x/q-alt q c y/q|):=by
 have O:=LH o x y;have h:(0:R0)<q:=by positivity
 rw[<-sD,abs_div,aO h];apply Lm _ h;rw[Ml _ (4:R0),mA,mD _ h.ne'];linarith only[mm (tW x y) h.le,O,aN (alt q c x-alt q c y),mul_nonneg h.le (aN (x.re-y.re))]
lemma AE(hq:0<q)(o:iD q c x)(O:iD q c y):(q:R0)*|alt q c x/q-alt q c y/q|<=8:=by
 have h:(0:R0)<q:=by positivity
 rw[<-sD,abs_div,aO h,mD _ h.ne'];exact(AU ..).t ((al o O).t (by norm_num))
lemma SL(O:iD q c x)(hy:iD q c y)(h:iD q e x)(o:iD q e y):
 |(c.1:R0)-e.1| *|x.re-y.re|<=4:=by rw[<-ab,show((c.1:R0)-e.1)*(x.re-y.re)=(alt q e x-alt q e y)-(alt q c x-alt q c y) by unfold alt;ring];exact(AU ..).t ((al ((AU ..).t (al h o))
 ((AU ..).t (al O hy))).t (by norm_num))
lemma Hd(o:iD q c x)(h:iD q e x):
 |(c.2:R0)-e.2|<=2+|(c.1:R0)-e.1| *|x.re|:=by rw[<-ab,show(c.2:R0)-e.2=(alt q e x-alt q c x)-((c.1:R0)-e.1)*x.re by unfold alt;ring];exact(AU ..).t (al ((AU ..).t ((al h o).t
 (by norm_num))) lR)
def sep(c e:Bn):=max 1 (c.1-e.1).natAbs
lemma St(c e:Bn):(sep c e:R0)=max 1 |(c.1:R0)-e.1|:=by simp[sep]
lemma sY(hq:0<q)(hc:c∈bD q)(he:e∈bD q):sep c e<=q:=by unfold sep;obtain⟨h,o⟩:=FK.1 (Fp.1 hc).1;obtain⟨O,h₄⟩:=FK.1 (Fp.1 he).1;omega
lemma cw(h:Dt X n T q)(ha:A⊆X)(hc:c∈bD q)(he:e∈bD q):sep c e*q*#(bn A q c∩bn A q e)<=T^2*n:=by
  have hs:bn A q c∩bn A q e⊆X:=FL.t (bs.t ha);have ht:=NS (by decide:2≠0) q;refine(rA h hs ((sY h.pos hc he).t ht) ht (by decide:0<8)
    (φ:=Complex.re) (ψ:=λx=>alt q c x/q) ?_ ?_ (λ_ _ _ _=>AB h.pos hc _ _)).t ?_
  · intro x o y O;rw[St]
    push_cast;rcases max_choice (1:R0) |(c.1:R0)-e.1|with hl|hl
    ·rw[hl,oM];exact(rR ..).t (h.diam (hs o) (hs O))
    rw[hl];exact(SL (Fm.1 (fi.1 o).1).2 (Fm.1 (fi.1 O).1).2
      (Fm.1 (fi.1 o).2).2 (Fm.1 (fi.1 O).2).2).t (by norm_num)
  · intro x o y O
    push_cast;exact AE h.pos (Fm.1 (fi.1 o).1).2 (Fm.1 (fi.1 O).1).2
  rw[sq T];exact Nl _ (Nl _ (lT (by decide) h.bg))
lemma bS(h:Dt X n T q)(O:A⊆X)(o:c∈bD q):q*#(bn A q c)<=T^2*n:=by simpa[sep] using cw h O o o
lemma cf(O:0<q):#(bD q)<=38*q^2:=by
 have h:#(Icc 0 (q:ℤ))<=2*q:=by rw[IC];omega
 have o:#(Icc (-(9*q:ℤ)) (9*q:ℤ))<=19*q:=by rw[IC];omega
 rw[bD,FC];exact(NM h o).tq (by ring)
lemma hH(h:Dt X n T q)(o:x∈X):|x.re|<=4:=(Ca x).t (h.dim _ o)
variable{χ:C0}
def raw(q:N0)(c:Bn):C0:=⟨q,-c.1⟩
def sX(q:N0)(c:Bn):C0:=raw q c/‖raw q c‖
def lJ(q:N0)(c:Bn)(x:C0):=(sX q c*x).re
def lH(q:N0)(c:Bn)(x:C0):=(sX q c*x).im
def fk(T:N0)(r:R0):=1<=(T:R0)^9*r
lemma rb(q:N0)(c:Bn):(q:R0)<=‖raw q c‖:=(le_abs_self _).t (Ca (raw q c))
lemma su(o:0<q)(c:Bn):‖sX q c‖=1:=by have h:0<‖raw q c‖:=(by positivity:0<(q:R0)).te (rb ..);rw[sX,nd,Cr,Rn h.le,div_self h.ne']
lemma Un(h:‖χ‖=1)(x y:C0):‖χ*x-χ*y‖=‖x-y‖:=by rw[<-mb,nM,h,oM]
lemma lQ(hq:0<q)(O:iD q c x)(hy:iD q c y):(q:R0)*|lH q c x-lH q c y|<=2:=by
 have o:0<‖raw q c‖:=(by positivity:0<(q:R0)).te (rb ..);have h:lH q c x-lH q c y=(alt q c x-alt q c y)/‖raw q c‖:=by unfold lH sX;rw[<-Cs,<-mb,div_mul_eq_mul_div,Complex.div_ofReal_im];congr 1;simp only[Cu,Cs,CR,raw,alt];ring
 refine(ml (rb q c) (aN _)).t ?_;rw[h,abs_div,aO o,mD _ o.ne'];exact(AU ..).t ((al O hy).t (by norm_num))
lemma LR(h:0<q)(c:Bn)(x y:C0):|lJ q c x-lJ q c y|<=‖x-y‖:=(rR ..).tq (Un (su h c) x y)
lemma eP(h:0<q)(c:Bn)(x y:C0):‖x-y‖<=|lJ q c x-lJ q c y|+|lH q c x-lH q c y|:=(Un (su h c) x y).s.le.trans (tW ..)
lemma ph(h:0<q)(c:Bn)(x y:C0):‖x-y‖^2=(lJ q c x-lJ q c y)^2+(lH q c x-lH q c y)^2:=by rw[<-Un (su h c),Complex.sq_norm,cN,CR,Cs];simp[lJ,lH,sq]
def cU(x y:C0):=x.re*y.im-x.im*y.re
lemma ro(h:‖χ‖=1)(x y:C0):cU (χ*x) (χ*y)=cU x y:=by
 have o:χ.re*χ.re+χ.im*χ.im=1:=by rw[<-cN,Complex.normSq_eq_norm_sq,h,one_pow]
 unfold cU;simp only[Complex.mul_re,Cu]
 linear_combination (x.re*y.im-x.im*y.re)*o
lemma om(x y:C0):‖x‖*|y.im|<=|cU x y|+|x.im| *(|y.re|+|y.im|):=by
 have h:|x.re| *|y.im|<=|cU x y|+|x.im| *|y.re|:=by rw[<-ab,<-ab,show x.re*y.im=cU x y+x.im*y.re by unfold cU;ring];exact ba ..
 linarith only[h,ml (Cl x)
  (aN y.im)]
lemma rO(hx:‖x‖<=8)(hy:‖y‖<=8)(O:(q:R0)*|x.im|<=2)(hy':(q:R0)*|y.im|<=2):(q:R0)*|cU x y|<=32:=by unfold cU;refine(mm (AU ..) (Nn _)).t ?_;rw[ab,ab];have h:=mL ((Ca x).t hx) hy' (by positivity) (by norm_num);have o:=mL ((Ca y).t hy) O (by positivity) (by norm_num);linarith only[h,o]
variable{τ:JT}{EE:F0 R0}
def cd(D:F0 R0)(n T q:N0):=D.filter λr=>fk T r/\Lh D n (q^2) (T^40) (T^100) r
def lh(X:F0 C0):F0 M0:=(TR X).biUnion (oo.Af X)
lemma aH(h:τ∈TR X)(o:unit f)(O:Sv f τ∈TR X):f∈lh X:=Fb.2 ⟨τ,h,(Kf h).2 ⟨o,O⟩⟩
lemma gH(h:f∈lh X):unit f:=by obtain⟨t,O,o⟩:=Fb.1 h;exact((Kf O).1 o).1
lemma wa(h:Dt X n T q)(O:x∈bn X q c)(hy:y∈bn X q c):(q:R0)*|lH q c x-lH q c y|<=(T:R0)^11:=by
 have o:2<=T^11:=(show 2<=T from lT (by decide) h.bg).t
  (NS (by decide) _);exact(lQ h.pos (Fm.1 O).2 (Fm.1 hy).2).t (by exact_mod_cast o)
lemma cW(h:Dt X n T q)(O:EE⊆cd D n T q)(he:∀a∈EE,∀b∈EE,wd (q^2) (T^40) a b):#EE<=T^100*n/q^2:=by
 rcases EE.eN with ht|⟨a,o⟩
 ·simp[ht]
 exact((Fm.1 (O o)).2.2).SM (pP h.pos _)
  (O.t (Ff ..)) (he a o)
lemma fb.direct(h:fb P n T)(hn:2*R<=n)(hp:0<n)(hu:∀f∈F,unit f)(hh:∀f∈F,n<=R*Ht P f):#F<=T*R^12:=by
 rcases F.eN with o|o
 ·simp[o]
 obtain⟨f,O,he⟩:=F.exists_min_image (Ht P) o;have hr:=Nat.pos_of_mul_pos_right (hp.te (hh f O));have hl:2<=Ht P f:=No ((Nat.mul_comm ..).le.trans
  (hn.t (hh f O))) hr;have hm:=h _ hl F hu he;rw[pow_one] at hm;exact NO
  (hm.t ((Nm _ (Np (hh f O) 12)).tq
   (by rw[mP,ma]))) (pP (show 0<Ht P f by omega) 12)
lemma fb.pivot(h:fb P n T)(hs:#P=n)(hn:2*K<=n)(hp:0<n)(hu:∀f∈F,unit f)(hh:∀f∈F,n<=R*#(iJ f P∩V))(hv:#V<=H*n)(hk:2*(R^2*H)<=K):#F<=T*K^13:=by
 rcases F.eN with o|o
 ·simp[o]
 have hw:=Px (X:=λf=>iJ f P) (F:=F) hp hv
  (λf O=>by rw[IK (hu f O),hs]) hh;obtain⟨f,hf,hm⟩:=row o hw;let S:=F.filter λg=>n<=2*(R^2*H)*#(iJ f P∩iJ g P);have hc:#(S.image (comp (i2 f)))<=T*K^12:=by
  refine h.direct hn hp ?_ ?_
  ·intro a ha;obtain⟨g,O,rfl⟩:=Fi.1 ha;exact(hu f hf).i2.comp (hu g (Fm.1 O).1)
  intro a ha;obtain⟨g,O,rfl⟩:=Fi.1 ha;rw[qh (hu f hf)];exact(Fm.1 O).2.t (Nl _ hk)
 rw[FI _ (cm (hu _ hf).i2)] at hc;exact hm.t ((NM hk hc).tq (by ring))
section
lemma pj(O:unit g):fI (λf=>comp f g):=by
 intro f e o;have h (z:C0):a0 f z=a0 e z:=by have:=cA (λu=>a0 u (a0 (i2 g) z)) o;simpa only[Vo,rZa O] using this
 exact EO zero_ne_one (h 0) (h 1)
lemma Hv(I:F0 ι)(p:ι->Prop):∃J⊆I,#I<=2*#J/\∀x∈J,∀y∈J,p x↔p y:=by
 by_cases hh:#I<=2*#(I.filter p)
 ·exact⟨_,Ff ..,hh,λ_ h _ o=>iff_of_true (Fm.1 h).2 (Fm.1 o).2⟩
 have O:=FA (s:=I) p;exact⟨I.filter (λx=>¬p x),Ff ..,by omega,λ_ h _ o=>iff_of_false (Fm.1 h).2 (Fm.1 o).2⟩
end
lemma LB(h:LS A B D K)(O:cQ A 2)(hd:Ru D)(hc:∀x∈B,(d3 A D x)^2<=#A*K)(hl:2<=l)(hb:∀x∈B,l<=d3 A D x):#B*l^3<=36864*(#A*K)^2:=by
  rcases B.eN with hv|⟨x,o⟩
  ·simp[hv]
  by_cases hu:24<=l
  · obtain⟨L,hl,hs,hh⟩:=h;have hw (x y)(hne:x≠y):#(L.filter λu=>Pa u x/\Pa u y)<=2:=(Fc (ff _ hl)).t (Q7.cP D O hne);have ht (x)(o:x∈B):l<=#(L.filter λu=>Pa u x):=by
      refine(hb x o).t (Fl (λa=>(a,‖x-a‖)) ?_ ?_)
      ·intro a O;obtain⟨O,hd⟩:=Fm.1 O;exact Fm.2 ⟨hh x o a O hd,rfl⟩
      exact λ_ _ _ _ e=>cA Pf e
    have he:=Q7.jI L B (λu hg=>hd _ (Fp.1 (hl hg)).2) ht (λx _ y _=>hw x y) hu (by decide);have hg:=(Np (hb x o) 2).t (hc x o);exact he.t ((Nm _ (Na (NM
      (Nm _ hg) hs) (Nm _ (Np hs 2)))).tq (by ring))
  have he:=pE h (λx o=>hl.t (hb x o));exact(NM he (Np (by omega:l<=24) 3)).t
    (by linarith only[Nz ((#A*K)^2)])
lemma Lw(ha:cQ A 2)(hd:Ru D)(j:N0)(hc:∀x∈B,(d3 A D x)^2<=#A*K)(h:LS A B D K)(hl:2<=l)(hb:∀x∈B,l<=d3 A D x)(ht:∀x∈B,d3 A D x<2^j*l):(∑x∈B,(d3 A D x)^3)<=294912*(#A*K)^2*j:=by induction j generalizing B l with
 |zero=>have h:B=∅:=eq_empty_of_forall_notMem λx o=>(hb x o).not_gt (by simpa using ht x o);simp[h]
 |succ j ih=>
  let V:=B.filter λx=>2*l<=d3 A D x;have O:V⊆B:=Ff _ _;have hv:=ih (λx o=>hc x (O o)) (h.shrink O) (l:=2*l) (by omega) (λx h=>(Fm.1 h).2)
   (λx h=>by rw[<-ma,<-pow_succ];exact ht x (O h));have ht':(∑x∈B \ V,(d3 A D x)^3)<=#B*(2*l)^3:=by refine(uw _ _ (b:=(2*l)^3) ?_).t (Nl _ (Fc fS));intro x o;obtain⟨o,he⟩:=mem_sdiff.1 o;exact Np (le_of_not_gt λh=>he (Fm.2 ⟨o,h.le⟩)) _
  rw[<-sum_sdiff O];linarith only[LB h ha hd hc hl hb,hv,ht']
lemma wd.mono(h:wd d W r s)(o:W<=K):wd d K r s:=lT h (by exact_mod_cast o)
lemma wd.abs(h:wd d W r s):wd d W |r| |s|:=(mm (abs_abs_sub_abs_le_abs_sub ..) (Nn d)).t h
lemma wd.sub(h:wd d W r s)(t:R0):wd d W (r-t) (s-t):=by rwa[wd,ss]
lemma wd.left(h:wd d W r s)(t:R0):wd d W (t-r) (t-s):=by rw[wd,sB];exact h.comm
lemma wd.squeeze{rV ra s₁ s₂:R0}(h:wd d W rV ra)(e:wd d K s₁ s₂):wd d (W+K) (rV-s₁) (ra-s₂):=(h.sub s₁).add (e.left ra)
lemma wS(h:Dt X n T q):T^31+1+T^31<=T^40:=by
 have O:3<=T:=lT (by decide) h.bg;have o:0<T:=by omega
 refine lT ?_ (NL o (by decide:32<=40));rw[pS T 31];linarith only[Nl (T^31) O,(pP o 31:1<=T^31)]
lemma SD{r s u:R0}(h:r<=u↔s<=u):
  |r-s|=|(|r-u|-|s-u|)|:=by
 by_cases he:r<=u
 ·rw[bf (sub_nonpos.2 he),bf (sub_nonpos.2 (h.1 he))];rw[show-(r-u)- -(s-u)=-(r-s) by ring,abs_neg]
 rw[ao (Sn.2 (lG he)),ao (Sn.2 (lG (mt h.2 he))),ss]
variable{ω₀:QD}
def Am(A:F0 C0)(D:F0 R0):=∀a∈A,100*#(A.filter λy=>‖y-a‖∉D)<=#A
def lK(D:F0 R0)(w:QD)(y:C0):=lk D w.1 y/\‖y-w.2‖∈D
def gT(V:F0 C0)(D:F0 R0)(w:QD):=V.filter (lK D w)
lemma pR{p q:ι->Prop}[DecidablePred p][DecidablePred q]:#(I.filter λx=>¬(p x/\q x))<=#(I.filter λx=>¬p x)+#(I.filter λx=>¬q x):=by
 refine lT (Fc ?_) (card_union_le ..);intro x o;obtain⟨o,O⟩:=Fm.1 o;by_cases hp:p x
 ·exact Fr _ (Fm.2 ⟨o,λh=>O ⟨hp,h⟩⟩)
 exact mem_union_left _ (Fm.2 ⟨o,hp⟩)
lemma rH{p:ι->Prop}[DecidablePred p](h:100*#(I.filter λx=>¬p x)<=4*#I):#I<=2*#(I.filter p):=by have:=FA (s:=I) p;omega
lemma Am.one(h:Am A D)(o:a∈A):#A<=2*#(A.filter λx=>‖x-a‖∈D):=rH ((h a o).t (Nt _ (by decide)))
lemma Am.two(h:Am A D)(o:a∈A)(O:b∈A):#A<=2*#(A.filter λx=>‖x-a‖∈D/\‖x-b‖∈D):=by apply rH;refine lT (Nm _ (pR)) ?_;linarith only[h a o,h b O]
lemma Am.tE(h:Am A D)(hz:τ∈TR A):100*#(A.filter λx=>¬lk D τ x)<=3*#A:=by
 obtain⟨o,hc⟩:=Fp.1 hz;obtain⟨ha,hb,_⟩:=Fo.1 o;have o:=pR (I:=A) (p:=λx=>‖x-τ.1.1‖∈D)
  (q:=λx=>‖x-τ.1.2‖∈D/\‖x-τ.2‖∈D);have O:=pR (I:=A) (p:=λx=>‖x-τ.1.2‖∈D) (q:=λx=>‖x-τ.2‖∈D);refine lT (Nm _ ((Fc ?_).t (o.t (Na (le_refl _) O)))) ?_
 ·intro _ hx;obtain⟨hx,hh⟩:=Fm.1 hx;exact Fm.2 ⟨hx,hh⟩
 linarith only[h _ ha,h _ hb,h _ hc]
lemma Am.TR(h:Am A D)(o:τ∈oo.TR A):#A<=2*#(gu A D τ):=rH ((h.tE o).t (Nl _ (by decide)))
lemma Am.qd(h:Am A D)(o:ω₀∈oo.qd A):#A<=2*#(gT A D ω₀):=by
 obtain⟨o,hx⟩:=Fp.1 o;refine rH (p:=lK D ω₀) ?_;have O:=pR (I:=A) (p:=lk D ω₀.1) (q:=λx=>‖x-ω₀.2‖∈D);refine lT (Nm _ ((Fc ?_).t O)) ?_
 ·exact λ_ h=>Fm.2 (Fm.1 h)
 linarith only[h.tE o,h _ hx]
lemma ur{S:F0 κ}(p:ι×κ->Prop)[DecidablePred p](h:∀i∈I,#S<=2*#(S.filter λx=>p (i,x))):#I*#S<=2*#((I×ˢ S).filter p):=by have o:=l7 _ _ h;simpa only[fF,fP,<-fm] using o
def ed(A:F0 C0)(D:F0 R0):=(((A×ˢ A).filter λz=>s0 z∈D)×ˢ A).filter λz=>‖z.2-z.1.1‖∈D/\‖z.2-z.1.2‖∈D
lemma se(h:τ∈ed A (cd D n T q)):τ∈TR A:=by
 obtain⟨o,hq⟩:=Fp.1 (Fm.1 h).1;obtain⟨o,he⟩:=Fm.1 o;obtain⟨O,hb⟩:=Fp.1 o;refine Fp.2 ⟨Fo.2 ⟨O,hb,?_⟩,hq⟩;have hs:=(Fm.1 he).2.1;intro hn
 norm_num[fk,s0,hn] at hs
lemma dA(h:Am A D):#A^3<=4*#(ed A D):=by
 let L:=(A×ˢ A).filter λz=>s0 z∈D;have he:#A*#A<=2*#L:=by have o:=l7 A _ (λx O=>h.one O);unfold L;rw[fF,fP,fT];simp only[fF,<-fm] at o;exact lT o (Nm _ (Fs λi _=>Fs λx _=>by by_cases o:‖x-i‖∈D<;>simp[s0,o]))
 have o:#L*#A<=2*#(ed A D):=by unfold ed;apply ur;intro z hz;obtain⟨ha,hb⟩:=Fp.1 (Fm.1 hz).1;refine(h.two ha hb).t (Nm _ (Fc ?_));exact λ_ O=>Fm.2 (Fm.1 O)
 linarith only[Nl #A he,o]
lemma tX(h:τ∈TR (bn X q c)):τ∈TR X:=product_subset_product (offDiag_mono bs) bs h
lemma nk(h:unit f)(o:lk D τ y):lk D (Sv f τ) (a0 f y):=by simpa only[lk,Sv,sj,pv h] using o
lemma LK(h:unit f)(o:lK D ω₀ y):lK D (Js f ω₀) (a0 f y):=⟨nk h o.1,by simpa only[Js,pv h] using o.2⟩
lemma OD(u v:R0):
  |v-u|=|(|u|-|v|)|\/|v-u|=|u|+|v|:=by
 rcases Lt 0 u with h|h<;>rcases Lt 0 v with o|o
 ·left;rw[ao h,ao o,aB]
 ·right;rw[ao h,bf o,bf (by linarith:v-u<=0)];ring
 ·right;rw[bf h,ao o,ao (by linarith:0<=v-u)];ring
 left;rw[bf h,bf o,show-u- -v=v-u by ring]
lemma wd.plus{rV ra s₁ s₂:R0}(h:wd d W rV ra)(e:wd d K s₁ s₂):wd d (W+K) (rV+s₁) (ra+s₂):=by
 have o:wd d K (-s₁) (-s₂):=by rwa[wd,neg_sub_neg,aB]
 simpa only[sub_neg_eq_add] using h.squeeze o
def wt(D:F0 R0)(n T q:N0)(r:R0):=(cd D n T q).filter (wd (q^2) (T^32) r)
def lf(D:F0 R0)(n T q:N0)(w:R0×R0):=wt D n T q |w.1-w.2|∪wt D n T q (w.1+w.2)
section
variable(h:Wr P X D n C T q)
include h
lemma LC(w:R0×R0):q^2*#(lf D n T q w)<=T^101*n:=by
 have O:T^32+T^32<=T^40:=by refine lT ?_ (h.up (u:=33));rw[<-tM,pS T 32];exact Nl _ (h.SM)
 have o (r:R0):q^2*#(wt D n T q r)<=T^100*n:=by rw[mC,<-NV (pP h.qs _)];refine cW h.ds (Ff ..) ?_;intro x hx y hy;exact(((Fm.1 hx).2).comm.add (Fm.1 hy).2).mono O
 refine lT (Nm _ (card_union_le ..)) ?_;rw[mA];refine(Na (o _) (o _)).t ?_;rw[<-tM];exact(Nl _ (h.SM)).tq (by ring)
end
lemma SN{f:ι->ℤ}(h:∀i∈I,∀j∈I,(f i:R0)+1-f j<=K):#(I.image f)<=K:=by
 simpa only[oM] using IP (I:=I) (c:=f) (K:=K) (d:=1)
  (λi o j O=>by simpa using h i o j O)
variable(h:Wr P X D n C T q)
include h
lemma rF(hc:c∈bD q)(ha:iD q c a)(hb:iD q c b)(hl:fk T ‖a-b‖):1<=(T:R0)^10*|a.re-b.re|:=by
 have O:4*(T:R0)^9<=T^10:=by exact_mod_cast(show 4*T^9<=T^10 by rw[pS T 9];exact Nl _ (h.SM))
 have hh:4*(T:R0)^9<=q:=O.t (by exact_mod_cast(h.high (u:=10)));have o:(0:R0)<q:=by exact_mod_cast h.qs
 have ht:(q:R0)*‖a-b‖<=2*q*|a.re-b.re|+2:=by have hu:=(AU ..).t (al ha hb);linarith only[mm (tW a b) o.le,LH hc a b,hu]
 apply Lm _ o;unfold fk at hl;linarith only[hh,mm hl o.le,mm ht (by positivity:0<=(T:R0)^9),ml O (by positivity:0<=(q:R0)*|a.re-b.re|)]
lemma ly(hg:GB⊆bD q)(O:∀c∈GB,a∈bn X q c)(h₂:∀c∈GB,b∈bn X q c)(hl:fk T ‖a-b‖):#GB<=T^22:=by
 have hx (c)(o:c∈GB):=(Fm.1 (O c o)).2;have hy (c)(o:c∈GB):=(Fm.1 (h₂ c o)).2;have hb (c)(o:c∈GB)(e)(he:e∈GB):|(c.1:R0)-e.1|<=4*(T:R0)^10:=by have hu:=SL (hx c o) (hy c o) (hx e he) (hy e he);have hr:=rF h (hg o) (hx c o) (hy c o) hl;linarith only[mm hr (aN ((c.1:R0)-e.1)),ml hu (by positivity:0<=(T:R0)^10)]
 have ht:1<=(T:R0)^10:=by exact_mod_cast(pP h.pos 10:1<=T^10)
 have he':20*(T:R0)^10<=T^11:=by exact_mod_cast(show 20*T^10<=T^11 by rw[pS T 10];exact Nl _ (h.SM))
 have hs:#(GB.image Pf)<=T^11:=by
  apply SN;intro c o e he
  push_cast;linarith only[ht,he',(aL.1 (hb c o e he)).2]
 have hi:#(GB.image Ps)<=T^11:=by
  apply SN;intro c o e he;have hu:=Hd (hx c o) (hx e he);have hn:=(Ca a).t (h.ds.dim _ (bs (O c o)));have hh:=mL (hb c o e he) hn (aN _) (by positivity)
  push_cast;linarith only[ht,he',hh,(aL.1 hu).2]
 have hh:#(GB.image id)<=#(GB.image Pf)*#(GB.image Ps):=gd Pf Ps;rw[image_id] at hh;exact hh.t ((NM hs hi).tq (by ring))
end
variable{c e:Bn}{i:ℤ}{τ:JT}{EE:F0 R0}{ω₀:QD}{Φ:ι->N0}{rC:N0}
structure LA(P X:F0 C0)(D:F0 R0)(n C T q u rC:N0):Prop extends Wr P X D n C T q where
 Ba:fb P n T
 eq:q=u^8
 scale:u=rC^3
 gr:T^1000000<=rC
def ue(n:N0):=if 2<=n then n^3 else 0
def ea(E D:F0 R0)(n d W K:N0):=E⊆D/\∀r∈E,Lh D n d W K r
lemma Bs[DecidableEq κ](φ:ι->κ)(C:N0)(h:#(I.image φ)<=C)(o:∀J⊆I,(∀x∈J,∀y∈J,φ x=φ y)->∑x∈J,Φ x<=K):∑x∈I,Φ x<=C*K:=by rw[<-sT (λi O=>FM φ O)];refine(uw _ _ ?_).t (Nl _ h);intro k _;exact o _ (Ff ..) λ_ hx _ hy=>(Fm.1 hx).2.t (Fm.1 hy).2.s
lemma th(h:Wr P X D n C T q)(o:A⊆X)(he:EE⊆D)(hk:#A<=K)(hp:LS A Y EE K):(∑y∈Y,ue (d3 A EE y))<=T^2*(#A*K)^2:=by
 unfold ue;rw[<-sf];refine(Lw (h.flat o) (λd O=>h.cK.eu.pos d (he O)) (gS n)
  (λx _=>?_) (hp.shrink (Ff ..)) lR
  (λ_ hx=>(Fm.1 hx).2) ?_).t ?_
 rotate_left 2
 ·rw[mul_right_comm,sq T];exact Nl _ (NM (h.SM) h.cK.log)
 ·rw[sq];exact NM (D9 ..) ((D9 ..).t hk)
 intro x _;exact((D9 ..).t ((Fc o).t h.Sz)).trans_lt
  ((SH.log_lt_self n).te (Nr _ (by decide)))
lemma oA(h:Wr P X D n C T q)(ha:A⊆X)(he:ea EE D n d W K)(hd:0<d)(hk:#A<=K*n/d){ψ:C0->ℤ}(hb:#(Y.image ψ)<=M)(hz:∀a∈A,∀x∈Y,∀y∈Y,ψ x=ψ y->‖x-a‖∈EE->‖y-a‖∈EE->wd d W ‖x-a‖ ‖y-a‖):(∑y∈Y,ue (d3 A EE y))<=M*(T^2*(#A*(K*n/d))^2):=by
 refine Bs ψ M hb ?_;intro B hB hm;refine th h ha he.1 hk (LS.Of
  (p:=λa s=>∃x∈B,‖x-a‖=s) ?_ (λx hx _ _ _=>⟨x,hx,rfl⟩));intro a ha';let H:=EE.filter λs=>∃x∈B,‖x-a‖=s;rcases H.eN with o|⟨r,O⟩
 ·change #H<=_;simp[o]
 obtain⟨O,x,hx,rfl⟩:=Fm.1 O;refine(he.2 _ O).SM hd ((Ff ..).t he.1) ?_;intro s hs;obtain⟨hs,y,hy,rfl⟩:=Fm.1 hs;exact hz _ ha' _ (hB hx) _ (hB hy) (hm _ hx _ hy) O hs
def eg(X:F0 C0)(E:F0 R0)(d:N0)(y:C0):=∑c∈X.image (Tl d),ue (d3 (cell X d c) E y)
def Bd(Y:F0 C0):=∀y∈Y,‖y‖<=12
lemma Sq(h:Wr P X D n C T q)(O:Bd Y)(o:0<d)(hq:d<=q)(hu:ea EE D n d 10 K)(hk:T^6<=K):d^3*(∑y∈Y,eg X EE d y)<=T^7*K^2*n^4:=by
 let M:=K*n/d;let v (c:Bn):=∑y∈Y,ue (d3 (cell X d c) EE y);have he (c)(hc:c∈X.image (Tl d)):d^6*v c<=48*d*(T^2*(T^2*n*(K*n))^2):=by
  obtain⟨z,hz,rfl⟩:=Fi.1 hc;let A:=cell X d (Tl d z);let φ:=λx=>bin d ‖x-z‖;have H:#(Y.image φ)<=48*d:=by
   refine et o (by decide:0<16) ?_;intro x hx y hy
   push_cast;rw[aL]
   constructor<;>linarith[eR x z,eR y z,O x hx,O y hy,h.ds.dim z hz,nN (x-z),nN (y-z)]
  have V:v (Tl d z)<=48*d*(T^2*(#A*M)^2):=by
   refine oA h (Ff ..) hu o
    ((h.sv o hq _).t (Nat.div_le_div_right (Nl _ hk))) H ?_;intro a ha x _ y _ hp _ _;have t:=el z a (Fm.2 ⟨hz,rfl⟩:z∈cell X d (Tl d z)) ha;have j (x):=(mm (rd x z a)
    (Nn (α:=R0) d)).t t;have w (x):wd d 2 ‖x-z‖ ‖x-a‖:=by simpa[wd] using j x
   have l:wd d 1 ‖x-z‖ ‖y-z‖:=by simpa[wd] using(bc (k:=d) (r:=‖x-z‖) (s:=‖y-z‖) hp)
   exact(((w x).comm.add l).add (w y)).mono (by decide)
  have J:d^3*(#A*M)<=T^2*n*(K*n):=by rw[show d^3*(#A*M)=d^2*#A*(M*d) by ring];exact NM (h.bound hq _) (Nat.div_mul_le_self ..)
  exact(Nm _ V).t ((show d^6*(48*d*(T^2*(#A*M)^2))=48*d*(T^2*(d^3*(#A*M))^2) by ring).le.trans (by gcongr))
 unfold eg;rw[fT];apply No _ (pP o 3);rw[<-ma,<-pow_add,fm];exact((uw _ _ he).t (Nl _ (Tb h.ds o))).t
  ((show 576*d^2*(48*d*(T^2*(T^2*n*(K*n))^2))=d^3*((576*48)*T^6*K^2*n^4) by ring).le.trans
   ((Nm _ (Nl _ (Nl _
    (Nl _ (h.SM))))).tq (by ring)))
def nJ(q d:N0)(c:Bn)(S:F0 C0):=∀x∈S,∀y∈S,(d:R0)*|lH q c x-lH q c y|<=4
lemma nJ.sub(o:nJ q d c A)(h:B⊆A):nJ q d c B:=λ_ O _ hy=>o _ (h O) _ (h hy)
lemma nJ.TL(h:Dt X n T q)(ha:A⊆X)(hd:0<d)(hs:nJ q d c A):#(A.image (Tl d))<=5400*d:=by
 let f:=λx=>bin d (lJ q c x);let B i:=A.filter λx=>f x=i;have he:#(A.image f)<=24*d:=by refine et hd (by decide:0<8) ?_;exact λx o y O=>(LR h.pos c x y).t (by simpa using h.diam (ha o) (ha O))
 have hk (i)(_hi:i∈A.image f):#((B i).image (Tl d))<=225:=by
  have H (x)(o:x∈B i)(y)(O:y∈B i):(d:R0)*‖x-y‖<=5:=by
   have l:=bc (k:=d) (r:=lJ q c x) (s:=lJ q c y)
    ((Fm.1 o).2.t (Fm.1 O).2.s);linarith only[mm (eP h.pos c x y) (Nn (α:=R0) d),l,hs x (Fm.1 o).1 y (Fm.1 O).1]
  have hh (g:C0->R0)(hg:∀x y,|g x-g y|<=‖x-y‖):#((B i).image λx=>bin d (g x))<=15:=by
   apply No _ hd;refine(Ex lR (by decide:0<5) ?_).tq (by ring);exact λx o y O=>(mm (hg x y) (by positivity)).t
    (by simpa using H x o y O)
  exact(gd _ _).t (NM (hh _ rR) (hh _ In))
 have sub:A.image (Tl d)⊆(A.image f).biUnion λi=>(B i).image (Tl d):=by rintro z hz;obtain⟨x,o,rfl⟩:=Fi.1 hz;exact Fb.2 ⟨_,FM f o,FM _
   (Fm.2 ⟨o,rfl⟩:x∈B (f x))⟩
 exact((Fc sub).t card_biUnion_le).t
  ((uw _ _ hk).t ((Nl _ he).tq (by ring)))
lemma bt(hp:0<M)(hi:#I<=M)(hk:k<=∑i∈I,Φ i)(hm:2*M<k):k^3<=8*M^2*∑i∈I,ue (Φ i):=by
 have O (i)(_hi:i∈I):2*M*k^2*Φ i<=k^3+(2*M)^3*ue (Φ i):=by
  rcases Lt (2*M*Φ i) k with h|h
  ·exact(show 2*M*k^2*Φ i=k^2*(2*M*Φ i) by ring).le.trans
    (((Nm _ h).tq (by ring:k^2*k=k^3)).t (NR ..))
  have hh:2<=Φ i:=by by_contra! o;have:=Nm (2*M) (show Φ i<=1 by omega);omega
  rw[ue,if_pos hh];exact(Nl _ (Nm (2*M) (Np h 2))).t
   ((le_of_eq (by ring:2*M*(2*M*Φ i)^2*Φ i=(2*M)^3*Φ i^3)).t (ND ..))
 have o:=Fs (s:=I) O;rw[<-fm,Fd,FN,sm,<-fm] at o;apply No _ hp;linarith only[o,Nm (2*M*k^2) hk,Nl (k^3) hi]
def AG(q d:N0)(A:F0 C0):=(A.powerset.filter λS=>∃c,nJ q d c S).sup card
lemma gG(h:A⊆X)(o:nJ q d c A):#A<=AG q d X:=le_sup (Fm.2 ⟨FW.2 h,⟨c,o⟩⟩)
lemma Ah(q d:N0)(X:F0 C0):∃A⊆X,∃c,nJ q d c A/\AG q d X=#A:=by
 obtain⟨A,o,h⟩:=exists_mem_eq_sup
  (X.powerset.filter λS=>∃c,nJ q d c S)
  ⟨∅,Fm.2 ⟨FW.2 (empty_subset _),0,by simp[nJ]⟩⟩ card;obtain⟨hs,c,O⟩:=Fm.1 o;exact⟨A,FW.1 hs,c,O,h⟩
lemma Ha(h:Wr P X D n C T q)(hd:0<d)(hh:10800*d<AG q d (gh X EE y)):AG q d (gh X EE y)^3<=T*d^2*eg X EE d y:=by
 obtain⟨A,hs,c,hc,e⟩:=Ah q d (gh X EE y);rw[e] at hh⊢;let I:=A.image (Tl d);let f c:=d3 (cell X d c) EE y;have O:=hs.t (show gh X EE y⊆X from Ff ..);have he:#A<=∑c∈I,f c:=by
  have H:#A=∑c∈I,#(A.filter λx=>Tl d x=c):=by rw[Fe,FO];exact λ_ o=>FM _ o
  rw[H];refine Fs λi _=>Fc ?_;intro x o;obtain⟨o,he⟩:=Fm.1 o;exact Fm.2 ⟨Fm.2 ⟨O o,he⟩,(Fm.1 (hs o)).2⟩
 refine(bt (by positivity) (hc.TL h.ds O hd) he (by omega)).t ?_;exact NM (by
  rw[mP,<-ma];exact Nl _ (h.SM))
  (sO (f:=λc=>ue (f c)) (iI O))
lemma gb(h:Wr P X D n C T q)(o:EE⊆D)(Y:F0 C0):(∑y∈Y,ue (d3 X EE y))<=T^4*n^4:=by have k:=h.Sz.t (Nt _ h.pos);refine(th h (Subset.refl _) o k ⟨_,Subset.refl _,(FC _ _).le.trans (Nm _ ((Fc o).t h.list)),λ_ _ _ a b=>Fp.2 ⟨a,b⟩⟩).t ?_;exact(Nm _ (Np (Nl _ h.Sz) 2)).tq (by ring)
def aG(X:F0 C0)(E:F0 R0)(q d:N0)(y:C0):=AG q d (gh X E y)
lemma Hs(h:Wr P X D n C T q)(hb:Bd Y)(hd:0<d)(hq:d<=q)(hu:ea EE D n d 10 (T^6*W))(hw:0<W)(hj:j^3*W^2<=d)(hh:∀y∈Y,10800*d<aG X EE q d y):j*(∑y∈Y,d3 X EE y^2*aG X EE q d y)<=T^21*n^4:=by
 let v:=aG X EE q d;let f:=d3 X EE;have he (y)(hy:y∈Y):j*(f y^2*v y)<=ue (f y)+j^3*(T*d^2)*eg X EE d y:=by
  rcases Lt (f y) (j*v y) with l|l
  ·refine lT (Nm j (Nl _ (Np l 2))) ?_;refine lT ?_ (ND ..);rw[show j*((j*v y)^2*v y)=j^3*(v y)^3 by ring,ma (j^3)];exact Nm _ (Ha h hd (hh y hy))
  obtain⟨A,hs,c,hc,e⟩:=Ah q d (gh X EE y);have O:2<=f y:=by have g:=hh y hy;unfold aG at g;rw[e] at g;exact lT (by omega:2<=A.card) (Fc hs)
  rw[ue,if_pos O,show j*(f y^2*v y)=f y^2*(j*v y) by ring];exact(Nm _ l).t (by rw[<-pow_succ];exact NR ..)
 have o:=Fs he;rw[<-fm,Fd,<-fm] at o;have k:=Sq h hb hd hq hu (Nr _ hw);have m:j^3*(T*d^2)*(∑y∈Y,eg X EE d y)<=T^20*n^4:=by apply No _ (pP hd 3);rw[Ml];exact(Nm _ k).t ((show j^3*(T*d^2)*(T^7*(T^6*W)^2*n^4)=(j^3*W^2)*(d^2*T^20*n^4) by ring).le.trans
    ((Nl _ hj).tq (by ring)))
 exact o.t ((Na ((gb h hu.1 Y).t
  (Nl _ (h.up (u:=4) (v:=20)))) m).t
   (by rw[<-tM];exact(Nl _ (h.SM)).tq (by ring)))
def lU(X:F0 C0)(q u:N0)(c:Bn):=X.filter λx=>∀y∈bn X q c,(u:R0)*|lH q c x-lH q c y|<=2
lemma nJ.Be(h:0<q):nJ q q c (bn X q c):=λ_ o _ O=>(lQ h (Fm.1 o).2 (Fm.1 O).2).t (by norm_num)
lemma lB:lU X q u c⊆X:=Ff ..
lemma cn(h:a∈bn X q c):nJ q u c (lU X q u c):=by
 intro x o y O;have t:=(Fm.1 O).2 a h;rw[aB] at t;linarith only[mm (abs_sub_le (lH q c x) (lH q c a) (lH q c y))
  (Nn (α:=R0) u),(Fm.1 o).2 a h,t]
lemma nJ.box(hn:nJ q d c A)(O:A⊆X)(h:Wr P X D n C T q)(hd:d<=q)(hu:v<=q^2)(hr:4<=R)(o:∀x∈A,∀y∈A,(v:R0)*|lJ q c x-lJ q c y|<=R):v*d*#A<=576*R^2*T*n:=by
 refine rA h.ds O hu (hd.t (NS (by decide:2≠0) _))
  (by omega) o (ψ:=lH q c) (λx o y hy=>(hn x o y hy).t (by exact_mod_cast hr)) ?_;exact λx _ y _=>by linarith[eP h.qs c x y,nN (x-y)]
lemma nJ.Sz(hn:nJ q d c A)(o:A⊆X)(h:Wr P X D n C T q)(hd:d<=q):d*#A<=T^2*n:=by have O:=hn.box o h hd (v:=1) (pP h.qs _) (by decide:4<=8) (λx hx y hy=>by simpa using(LR h.qs c x y).t (h.ds.diam (o hx) (o hy)));rw[oM] at O;exact O.t ((Nl _ (Nl _ (h.SM))).tq (by ring))
namespace LA
variable(h:LA P X D n C T q u rC)
include h
lemma rG(o:v<=1000000:=by decide):T^v<=rC:=(h.toWr.up o).t h.gr
lemma sr:rC<=u:=(NS (by decide:3≠0) _).tq h.scale.s
lemma Up:0<u:=(pP h.toWr.pos 1).te ((h.rG).t h.sr)
lemma pair:2*u<=q:=by have o:2<=u:=h.toWr.SM.t ((pow_one T).ge.t ((h.rG).t h.sr));exact(Nl _ o).t ((sq u).ge.t
 ((NL h.Up (by decide:2<=8)).tq h.eq.s))
lemma uq:u<=q:=(Nt _ (by decide:0<2)).t h.pair
lemma eh(o:a∈bn X q c)(O:b∈bn X q c):(u:R0)*|lH q c a-lH q c b|<=1:=by
 have he:2*(u:R0)<=q:=by exact_mod_cast h.pair
 linarith only[ml he (aN (lH q c a-lH q c b)),lQ h.ds.pos (Fm.1 o).2 (Fm.1 O).2]
lemma iT:bn X q c⊆lU X q u c:=λ_ o=>Fm.2 ⟨bs o,λ_ O=>(h.eh o O).t (by norm_num)⟩
end LA
lemma pF(O:0<q)(o:fk T ‖x-y‖)(hl:(d:R0)*|lH q c x-lH q c y|<=W):wd (d^2) (T^9*W^2) ‖x-y‖ |lJ q c x-lJ q c y|:=by
 have he:=LR O c x y;have h:0<=‖x-y‖-|lJ q c x-lJ q c y|:=Sn.2 he;have ht:‖x-y‖*(‖x-y‖-|lJ q c x-lJ q c y|)<=(lH q c x-lH q c y)^2:=by nlinarith only[ph O c x y,sq_abs (lJ q c x-lJ q c y),mul_nonneg (aN (lJ q c x-lJ q c y)) h]
 have hv:=pow_le_pow_left₀ (by positivity) hl 2;rw[mP,sq_abs] at hv;unfold wd
 push_cast;rw[ao h];unfold fk at o;calc
  _<=(d:R0)^2*(((T:R0)^9*‖x-y‖)*(‖x-y‖-|lJ q c x-lJ q c y|)):=mm (Lf h o) (sN _)
  _=(T:R0)^9*((d:R0)^2*(‖x-y‖*(‖x-y‖-|lJ q c x-lJ q c y|))):=by ring
  _<=_:=mm
   ((mm ht (sN _)).t hv) (by positivity)
lemma LD(hq:0<q)(h:fk T ‖x-y‖)(O:(d:R0)*|lH q c x-lH q c y|<=(T:R0)^11):wd (d^2) (T^31) ‖x-y‖ |lJ q c x-lJ q c y|:=by have o:=pF (d:=d) (W:=T^11) hq h (by push_cast;exact O);rwa[show T^9*(T^11)^2=T^31 by ring] at o
namespace nJ
variable(h:Wr P X D n C T q)(hn:nJ q d c S)(hS:S⊆X)(hq:d<=q)
include h hn hS hq
lemma er(O:A⊆S)(hu:∀x∈A,¬fk T ‖x-z‖):T^7*d*#A<=n:=by
 have he:T^9*d*#A<=576*4^2*T*n:=by
  refine(hn.sub O).box (O.t hS) h hq (h.high.t (NS (by decide:2≠0) _))
   (by decide:4<=4) ?_;intro x hx y hy;have o (a)(ha:a∈A):=lG (hu a ha);unfold fk at o
  push_cast;refine(mm ((LR h.qs c x y).t
   (na x z y)) (by positivity)).t ?_;rw[nS z y];linarith only[o x hx,o y hy]
 refine No ?_ (pP h.pos 2);rw[show T^2*(T^7*d*#A)=T^9*d*#A by ring];exact he.t ((Nl _ (Nl _ (h.SM))).tq (by ring))
variable(hE:0<d)
include hE
lemma ri(hs:A⊆S)(hz:z∈S)(hu:∀x∈A,fk T ‖x-z‖)(hw:∀x∈A,wd (d^2) (T^40) ‖x-z‖ r):d*d^2*#A<=T^85*n:=by
 obtain⟨B,O,hc,hd⟩:=Hv A (λx=>lJ q c x<=lJ q c z);have he (x)(o:x∈A):=(LD (d:=d) (c:=c) h.qs (hu x o) ((hn _ (hs o) _ hz).t (by exact_mod_cast show 4<=T^11 from h.SM.t (NS (by decide) _)))).comm.add (hw x o);have hr:4<=T^41:=h.SM.t (NS (by decide) _);have ht:T^31+T^40+(T^31+T^40)<=T^41:=by rw[pS T 40];linarith only[h.up (u:=31) (v:=40),Nl (T^40) (h.SM (a:=4))]
 have hh:d^2*d*#B<=576*(T^41)^2*T*n:=by refine(hn.sub (O.t hs)).box ((O.t hs).t hS) h hq (Np hq 2) hr ?_;intro x o y hy;rw[SD (hd _ o _ hy)];exact((he x (O o)).add (he y (O hy)).comm).mono ht
 refine(Nm _ hc).t ?_;rw[show d*d^2*(2*#B)=2*(d^2*d*#B) by ring];exact(NM (h.SM)
  (hh.t (Nl _ (Nl _ (Nl _
   (h.SM)))))).tq (by ring)
lemma cV(hz:z∈S):T^6*d*#((S).filter λx=>‖x-z‖∉cd D n T d)<=n:=by
 let A:=(S).filter λx=>‖x-z‖∉cd D n T d;have ha:A⊆S:=Ff ..;let V:=A.filter λx=>fk T ‖x-z‖;have O:V⊆A:=Ff ..;have he:d*T^100*#V<=T*T^85*n:=by
  refine lx h.os (pP hE 2) h.list (W:=T^40) (r:=λx=>‖x-z‖) ?_ ?_
  ·intro x o hl;exact(Fm.1 (O o)).2 (Fm.2
    ⟨h.close _ (hS (ha (O o))) _ (hS hz),(Fm.1 o).2,hl⟩)
  intro r _;exact ri h hn hS hq hE (((Ff ..).t O).t ha) hz
   (λx o=>(Fm.1 (Fm.1 o).1).2) (r:=r) (λ_ o=>(Fm.1 o).2)
 have hf:T^7*d*#V<=n:=by refine No ?_ (pP h.pos 86);have hl:=Nl (d*#V) (h.up (u:=93) (v:=100));linarith only[he,hl]
 have hg:=er h hn hS hq (z:=z) ((fS (s:=A) (t:=V)).t ha) (λx o he=>(mem_sdiff.1 o).2 (Fm.2 ⟨(mem_sdiff.1 o).1,he⟩));have hs:T^7*d*#A<=2*n:=by rw[<-fa O];linarith only[hf,hg]
 change T^6*d*#A<=n;exact No (by
  linarith only[hs,Nl (T^6*d*#A) (h.SM (a:=2))]) (by decide:0<2)
end nJ
def lg(D:F0 R0)(n T u:N0):=D.filter (Lh D n u 10 (T^6))
lemma nt(D:F0 R0)(n T u:N0):ea (lg D n T u) D n u 10 (T^6*1):=by rw[mul_one];exact⟨Ff ..,λ_ h=>(Fm.1 h).2⟩
lemma en(D:F0 R0)(n T u:N0):ea (cd D n T u) D n (u^2) (T^40) (T^100):=⟨Ff ..,λ_ h=>(Fm.1 h).2.2⟩
lemma Ao(h:Wr P X D n C T q)(O:0<d)(hm:n<=T^4*d*#A)(hl:∀a∈A,T^6*d*#(A.filter λx=>‖x-a‖∉EE)<=n):Am A EE:=by intro a o;have ht:100<=T^2:=h.SM.t (NS (by decide) _);refine No ?_ (nP (pP h.pos 4) O);rw[<-ma];refine lT (Nl _ (lT (Nm _ ht) ?_)) ((hl a o).t hm);exact le_of_eq (by ring)
namespace LA
variable(h:LA P X D n C T q u rC)
include h
lemma wh:Am X (lg D n T u):=by
 intro z hz;have hn:=h.toWr.os;have hd:=h.Up;have hq:=h.uq.t (NS (by decide:2≠0) _);have hc:=h.toWr.list;have ht (x)(o:x∈X):‖x-z‖<=10:=(h.ds.diam o hz).t (by norm_num);let A:=X.filter λx=>¬Lh D n u 10 (T^6) ‖x-z‖;have O:A⊆X:=Ff ..;have he:1*T^6*#A<=T*T^2*n:=by
  refine lx hn hd hc (r:=λx=>‖x-z‖) (W:=10) (λx o=>(Fm.1 o).2) ?_;intro r _;rw[oM];exact Au h.ds ((Ff ..).t O) hq
   (λx o=>ht _ (O (Fm.1 o).1))
   (r:=r) (λx o=>by simpa[wd] using(Fm.1 o).2)
 have hg:(X.filter λy=>‖y-z‖∉lg D n T u)⊆A:=by intro x o;obtain⟨o,hh⟩:=Fm.1 o;exact Fm.2 ⟨o,λe=>hh (Fm.2 ⟨h.toWr.close _ o _ hz,e⟩)⟩
 have hl:=he.t (Nm _ (h.ds.mass));have hv:100<=T^2:=h.toWr.SM.t (NS (by decide) _);refine(NM hv (Fc hg)).t ?_;exact No (by linarith only[hl]) (pP h.toWr.pos 4)
end LA
def addr(q:N0)(i:ℤ)(x:C0):Bn:=(i,⌊q*x.im-i*x.re⌋)
lemma Ar(h:Dt X n T q)(hx:x∈X)(hi:i∈Icc 0 (q:ℤ)):addr q i x∈bD q/\x∈bn X q (addr q i x):=by
  let r (i:ℤ):=q*x.im-i*x.re;have hp:=h.pos;have ht:(1:R0)<=q:=by exact_mod_cast hp
  have hv:|r i|<=8*q:=by
    have hh:|(i:R0)|<=q:=by obtain⟨o,O⟩:=FK.1 hi;rw[ao (by exact_mod_cast o:(0:R0)<=i)];exact_mod_cast O
    unfold r;refine(AU ..).t ?_;rw[ab,ab,ao (Nn (α:=R0) q)];exact(al (mm ((Ci x).t
      (h.dim x hx)) (by positivity)) (mL hh (hH h hx)
        (aN _) (Nn _))).tq (by ring)
  have o:=If (r i);have O:=Il (r i);rw[aL] at hv;refine⟨Fp.2 ⟨hi,FK.2 ⟨?_,?_⟩⟩,Fm.2 ⟨hx,?_⟩⟩
  · have:-(9*(q:R0))<=⌊r i⌋:=by linarith
    exact_mod_cast this
  · have:(⌊r i⌋:R0)<=9*q:=by linarith
    exact_mod_cast this
  change|r i-⌊r i⌋|<=1;rw[aL]
  constructor<;>linarith
def rt(X:F0 C0)(n T q u:N0):=(bD q).filter λc=>n<=T^4*q*#(bn X q c)/\n<=T^4*u*#(lU X q u c)
namespace LA
variable(h:LA P X D n C T q u rC)
include h
lemma cq(hi:i∈Icc 0 (q:ℤ)):n<=T^2*#(X.filter λx=>n<=T^4*u*#(lU X q u (addr q i x))):=by
 let f (x:C0):=bin u (lH q (i,0) x);let A:=X.filter λx=>¬n<=T^4*u*#(lU X q u (addr q i x));have ha:A⊆X:=Ff ..;have hb:#(A.image f)<=3*8*u:=by refine et h.Up (by decide:0<8) ?_;intro x O y hy;refine(In ..).t ?_;rw[Un (su h.ds.pos _)];exact_mod_cast h.ds.diam (ha O) (ha hy)
 have he:T^4*u*#A<=#(A.image f)*n:=by
  refine vi f ?_;intro B hB hm;rcases B.eN with o|⟨x,O⟩
  ·simp[o]
  let c:=addr q i x;have hh:=(Ar h.ds (ha (hB O)) hi).2;refine lT (Nm _ (Fc ?_)) (not_le.1 (Fm.1 (hB O)).2).le;intro y hy;refine Fm.2 ⟨ha (hB hy),?_⟩;intro z hz;have hy':(u:R0)*|lH q c y-lH q c x|<=1:=bc (hm y hy x O);linarith only[mm (abs_sub_le (lH q c y) (lH q c x) (lH q c z))
   (Nn (α:=R0) u),hy',h.eh hh hz]
 have hs:T^4*#A<=24*n:=by exact No ((show u*(T^4*#A)=T^4*u*#A by ring).le.trans
   (he.t ((Nl _ hb).tq (by ring)))) h.Up
 have ht:48<=T^3:=h.toWr.SM.t (NS (by decide) _);have hw:2*T*#A<=n:=No (by linarith only[Nl (T*#A) ht,hs])
   (by decide:0<24);have o:=h.ds.mass;rw[<-FA (s:=X)
  (λx=>n<=T^4*u*#(lU X q u (addr q i x))),mA] at o;refine lT ?_ (Nl _ ((show 2*T<=T^2 from(Nl _ (h.toWr.SM)).tq (sq T).s)));unfold A at hw;linarith only[o,hw]
lemma tu:q^2<=T^5*#(rt X n T q u):=by
 let L:=Icc 0 (q:ℤ);let U:=rt X n T q u;let φ (w:ℤ×C0):=addr q w.1 w.2;let I:=(L×ˢ X).filter λw=>n<=T^4*u*#(lU X q u (φ w));have he:q*n<=T^2*#I:=by refine lT (Nl _ (show q<=#L by unfold L;rw[IC];omega)) ?_;simpa only[I,φ,fF,fP,<-fm] using(l7 L _ (λi hi=>h.cq hi))
 have hs (w)(o:w∈I):φ w∈bD q/\w.2∈bn X q (φ w):=by obtain⟨hi,O⟩:=Fp.1 (Fm.1 o).1;exact Ar h.ds O hi
 let f (c:Bn):=#(I.filter λw=>φ w=c);have hv (c)(hc:c∈bD q):T^4*q*f c<=n+(if c∈U then T^6*n else 0):=by
  have hf:f c<=#(bn X q c):=by
   refine Fl Ps ?_ ?_
   ·intro w o;obtain⟨o,hh⟩:=Fm.1 o;exact hh ▸ (hs w o).2
   exact λ_ O _ hy he=>Pe (cA (Pf (α:=ℤ) (β:=ℤ))
    ((Fm.1 O).2.t (Fm.1 hy).2.s)) he
  rcases(I.filter λw=>φ w=c).eN with hC|⟨w,o⟩
  ·simp[f,hC]
  refine lT (Nm _ hf) ?_;by_cases hm:n<=T^4*q*#(bn X q c)
  ·obtain⟨hw',rfl⟩:=Fm.1 o;rw[if_pos (show φ w∈U from Fm.2 ⟨hc,hm,(Fm.1 hw').2⟩),ma];exact((Nm _ (bS h.ds (Subset.refl _) hc)).tq
    (show T^4*(T^2*n)=T^6*n by ring)).t (ND ..)
  exact(not_le.1 hm).le.trans (NR ..)
 have hh:=Fs hv;have hu:(bD q).filter (·∈U)=U:=Subset.antisymm (λ_ O=>(Fm.1 O).2)
  (λ_ O=>Fm.2 ⟨(Fm.1 O).1,O⟩);unfold f at hh;rw[<-fm,Fe,FO (λw o=>(hs w o).1),Fd,<-sf,hu,FN,FN,sm,sm] at hh;have hg:38+T<=T^2:=by have:=h.toWr.SM (a:=40);nlinarith
 refine NO ?_ (nP h.toWr.pos h.toWr.os);change q^2*(T*n)<=T^5*#U*(T*n);linarith only[Nl (q^2*n) hg,Nm (T^2*q) he,hh,Nl n (cf h.ds.pos)]
end LA
abbrev SW(X:F0 C0)(D:F0 R0)(n T q:N0)(c:Bn):=ed (bn X q c) (cd D n T q)
def Pl(X:F0 C0)(D:F0 R0)(n T q u:N0):=(rt X n T q u).biUnion (SW X D n T q)
def tag(X:F0 C0)(D:F0 R0)(n T q u:N0)(z:JT):=Classical.epsilon λc=>c∈rt X n T q u/\z∈SW X D n T q c
lemma tG(h:τ∈Pl X D n T q u):tag X D n T q u τ∈rt X n T q u/\τ∈SW X D n T q (tag X D n T q u τ):=Classical.epsilon_spec (Fb.1 h)
lemma pb:Pl X D n T q u⊆TR X:=λ_ h=>tX (se (tG h).2)
lemma Sf(h:τ∈ed A (cd D n T q)):fk T ‖τ.1.1-τ.1.2‖:=(Fm.1 (Fm.1 (Fp.1 (Fm.1 h).1).1).2).2.1
namespace LA
variable(h:LA P X D n C T q u rC)
include h
lemma sw(O:c∈rt X n T q u):n^3<=T^13*q^3*#(SW X D n T q c):=by
 have o:=(Fm.1 O).2.1;refine(Np o 3).t ?_;rw[mP,mP];have hw:=Ao (A:=bn X q c) h.toWr h.ds.pos o
  (λ_ hz=>nJ.cV h.toWr (nJ.Be h.ds.pos) bs lR h.ds.pos hz);exact(Nm _ ((dA hw).t
  (Nl _ (h.toWr.SM)))).tq (by ring)
lemma fold(z:JT):#((rt X n T q u).filter λc=>z∈SW X D n T q c)<=T^22:=by
 let G:=(rt X n T q u).filter λc=>z∈SW X D n T q c;change #G<=T^22;rcases G.eN with o|⟨c,O⟩
 ·rw[o,cE];exact Nz _
 have hs:G⊆bD q:=(Ff ..).t (Ff ..);have o (e)(o:e∈G):=Fo.1 (Fp.1 (se (Fm.1 o).2)).1;exact ly h.toWr hs (λe h=>(o e h).1)
  (λe h=>(o e h).2.1) (Sf (Fm.1 O).2)
lemma pY:n^3<=T^40*q*#(Pl X D n T q u):=by
 let Z:=Pl X D n T q u;let I:=rt X n T q u;let p (c:Bn)(z:JT):=z∈SW X D n T q c;have hh (c)(o:c∈I):n^3<=T^13*q^3*#(Z.filter (p c)):=by refine(h.sw o).t (Nm _ (Fc ?_));exact λ_ hz=>Fm.2 ⟨Fb.2 ⟨c,o,hz⟩,hz⟩
 have O:=l7 I _ hh;rw[<-fm,swt I Z p] at O;have hm:=uw Z _ (λz _=>h.fold z);refine No ?_ (pP h.ds.pos 2);calc
  _<=T^5*#I*n^3:=Nl _ (h.tu)
  _=T^5*(#I*n^3):=by ring
  _<=T^5*(T^13*q^3*(#Z*T^22)):=Nm _ (O.t (Nm _ hm))
  _=_:=by ring
end LA
section
variable(h:Wr P X D n C T q)
include h
lemma sh(hz:τ∈Pl X D n T q u):(S2 τ).2∈D×ˢ D/\(S2 τ).1∈lf D n T q (S2 τ).2:=by
 obtain⟨c,_,ht⟩:=Fb.1 hz;obtain⟨h₁,o⟩:=Fp.1 (se ht);obtain⟨ha,hb,_⟩:=Fo.1 h₁;obtain⟨hx,hy,hw⟩:=Fm.1 ht;have hs:=(Fm.1 (Fp.1 hx).1).2;have hp:=LD h.qs (Fm.1 hs).2.1 (wa h.ds ha hb);have hr:=LD h.qs (Fm.1 hy).2.1 (wa h.ds o ha);have hu:=LD h.qs (Fm.1 hw).2.1 (wa h.ds o hb);have hh:T^31+T^31+T^31<=T^32:=by rw[show T^31+T^31+T^31=3*T^31 by ring,pS T 31];exact Nl _ (h.SM)
 have O:=OD (lJ q c τ.2-lJ q c τ.1.1) (lJ q c τ.2-lJ q c τ.1.2);rw[sB] at O;refine⟨Fp.2 ⟨(Fm.1 hy).1,(Fm.1 hw).1⟩,?_⟩;rcases O with O|O
 ·rw[O] at hp;exact mem_union_left _ (Fm.2 ⟨hs,((hr.squeeze hu).abs.add hp.comm).mono hh⟩)
 rw[O] at hp;exact Fr _ (Fm.2 ⟨hs,((hr.plus hu).add hp.comm).mono hh⟩)
lemma TT:q^2*#((Pl X D n T q u).image S2)<=T^103*n^3:=by
 let L:=(Pl X D n T q u).image S2;have he (z)(o:z∈L):z.2∈D×ˢ D/\z.1∈lf D n T q z.2:=by obtain⟨x,hx,rfl⟩:=Fi.1 o;exact sh h hx
 have hh:q^2*#L<=#(D×ˢ D)*(T^101*n):=by
  refine hR Ps (λz o=>(he z o).1) ?_;intro w _;refine lT (Nm _ (Fl Pf ?_ ?_)) (LC h w)
  ·intro z o;obtain⟨o,O⟩:=Fm.1 o;exact O ▸ (he _ o).2
  exact λz o x hx hx'=>Pe hx' ((Fm.1 o).2.t (Fm.1 hx).2.s)
 rw[FC] at hh;exact hh.t ((Nl _ (NM h.list h.list)).tq (by ring))
end
def gl(X:F0 C0):=((lh X).biUnion λf=>iJ f X).filter λy=>‖y‖<=12
def cT(X:F0 C0)(T q u:N0)(c:Bn):=(gl X).filter λy=>∀x∈bn X q c,(u:R0)*|lH q c y-lH q c x|<=(T:R0)^11
lemma bG(X:F0 C0):Bd (gl X):=λ_ h=>(Fm.1 h).2
lemma ig(h:Dt X n T q)(O:unit f)(ht:τ∈TR X)(hs:Sv f τ∈TR X)(hx:x∈X):a0 f x∈gl X:=by refine Fm.2 ⟨Fb.2 ⟨f,aH ht O hs,FM _ hx⟩,?_⟩;have hh:=norm_le_norm_sub_add (a0 f x) (a0 f τ.2);rw[pv O] at hh;have o:a0 f τ.2∈X:=(Fp.1 hs).2;linarith only[hh,h.diam hx (Fp.1 ht).2,h.dim _ o]
namespace LA
variable(h:LA P X D n C T q u rC)
include h
lemma TN(hf:unit f)(ha:a∈bn X q c)(hb:b∈bn X q c)(ha':a0 f a∈bn X q e)(hb':a0 f b∈bn X q e)(hl:fk T ‖a-b‖)(hx:x∈lU X q u c):(u:R0)*|lH q e (a0 f x)-lH q e (a0 f b)|<=64*(T:R0)^9:=by
 let o:=sX q c;let v:=sX q e*f.1;let p:=a-b;let z:=x-b;have hu:‖o‖=1:=su h.ds.pos _;have hv:‖v‖=1:=by unfold v;rw[nM,su h.ds.pos,show ‖f.1‖=1 from hf,oM]
 have hp:‖p‖<=8:=h.ds.diam (bs ha) (bs hb);have hz:‖z‖<=8:=h.ds.diam (lB hx) (bs hb);have hp':(u:R0)*|(o*p).im|<=2:=by unfold o p;rw[mb,Cs];exact(Fm.1 (h.iT ha)).2 _ hb
 have hz':(u:R0)*|(o*z).im|<=2:=by unfold o z;rw[mb,Cs];exact(Fm.1 hx).2 _ hb
 have hw (y):(v*(y-b)).im=lH q e (a0 f y)-lH q e (a0 f b):=by unfold lH v a0;rw[<-Cs,<-mb,add_sub_add_right_eq_sub,<-mb,ma]
 have hC:(u:R0)*|(v*p).im|<=2:=by unfold p;rw[hw];exact(Fm.1 (h.iT ha')).2 _ hb'
 have hh:=rO (by rw[nM,hu,oM];exact hp)
  (by rw[nM,hu,oM];exact hz) hp' hz';rw[ro hu,<-ro hv] at hh;have h₁:|(v*z).re|+|(v*z).im|<=16:=by
  have hh:‖v*z‖<=8:=by rw[nM,hv,oM];exact hz
  linarith[Ca (v*z),Ci (v*z)]
 have he:‖p‖*(u*|(v*z).im|)<=64:=by have O:=mm (om (v*p) (v*z)) (Nn (α:=R0) u);rw[nM,hv,oM] at O;linarith only[hh,O,mL hC h₁ (by positivity) (by norm_num)]
 rw[<-hw];exact(Lf (by positivity) (show 1<=(T:R0)^9*‖p‖ from hl)).t
  (by rw[ma,mC (64:R0)];exact mm he (by positivity))
lemma ee(hf:unit f)(O:τ∈SW X D n T q c)(hs:Sv f τ∈TR (bn X q e))(hx:x∈lU X q u c):a0 f x∈cT X T q u e:=by
 refine Fm.2 ⟨ig h.ds hf (tX (se O)) (tX hs) (lB hx),?_⟩;let a:=τ.1.1;let b:=τ.1.2;obtain⟨ha,hb,_⟩:=Fo.1 (Fp.1 (se O)).1;have ha':a0 f a∈bn X q e:=(Fo.1 (Fp.1 hs).1).1;have o:a0 f b∈bn X q e:=(Fo.1 (Fp.1 hs).1).2.1;have hl:=Sf O;intro y hy;have hh:=mm
  (abs_sub_le (lH q e (a0 f x)) (lH q e (a0 f b)) (lH q e y)) (Nn (α:=R0) u);have he:64*T^9+2<=T^11:=by have hu:=h.toWr.bg;have O:1<=T^9:=pP (show 0<T by omega) _;have hv:=Nl (T^9) (by omega:66<=T);linarith only[O,hv,NL (show 0<T by omega) (by decide:10<=11)]
 exact hh.t (by rw[mA];exact(al (h.TN hf ha hb ha' o hl hx)
  ((Fm.1 (h.iT o)).2 _ hy)).t (by exact_mod_cast he))
end LA
abbrev Sg(X:F0 C0)(D:F0 R0)(n T q u:N0)(z:JT):=gu (cT X T q u (tag X D n T q u z)) (cd D n T u) z
namespace LA
variable(h:LA P X D n C T q u rC)
include h
lemma rT(hs:Z⊆TR (bn X q c)):q^2*u^2*(∑z∈Z,#(gu (cT X T q u c) (cd D n T u) z))<=T^207*n^4:=by
 let A:=bn X q c;let E:=cd D n T u;let V:=cT X T q u c;let M:=T^100*n/u^2;have hh:q*#A<=T^2*n:=(nJ.Be h.ds.pos).Sz bs h.toWr lR;have hp:=pP h.Up 2;have hm:#A<=M:=by rw[show M=_ from rfl,NV hp,mC];have hu:u^2<=q:=(NL h.Up (by decide:2<=8)).tq h.eq.s;exact(Nl _ hu).t (hh.t (Nl _ (h.toWr.up)))
 let φ (x):=bin (u^2) (lJ q c x);have he:#(V.image φ)<=72*u^2:=by
  refine et (φ:=lJ q c) hp (by decide:0<24) ?_;intro x hx y hy;refine(LR h.ds.pos c x y).t ((norm_sub_le ..).t ?_);exact(al (bG _ _ (Fm.1 hx).1) (bG _ _ (Fm.1 hy).1)).t
   (by norm_num)
 have hl:(∑z∈Z,#(gu V E z))<=72*u^2*(T^2*(#A*M)^2):=by
  refine(gC hs V E).t ?_;have hj:(∑y∈V.filter (λy=>2<=d3 A E y),d3 A E y^3)=∑y∈V,ue (d3 A E y):=by rw[sf];rfl
  rw[hj];refine oA h.toWr bs (en ..) hp hm he ?_;intro a ha x hx y hy hxy hr hs;have o:=LD h.ds.pos (Fm.1 hr).2.1 ((Fm.1 hx).2 a ha);have O:=LD h.ds.pos (Fm.1 hs).2.1 ((Fm.1 hy).2 a ha);have hw:wd (u^2) 1 (lJ q c x) (lJ q c y):=by
   simpa only[wd,Nat.cast_one] using bc
    (r:=lJ q c x) (s:=lJ q c y) (k:=u^2) hxy
  exact((o.add (hw.sub _).abs).add O.comm).mono (wS h.ds)
 have hK:q*u^2*(#A*M)<=T^2*n*(T^100*n):=by rw[show q*u^2*(#A*M)=q*#A*(M*u^2) by ring];exact NM hh (Nat.div_mul_le_self ..)
 refine(Nm _ hl).t ?_;rw[show q^2*u^2*(72*u^2*(T^2*(#A*M)^2))=72*(T^2*(q*u^2*(#A*M))^2) by ring];exact(NM (h.toWr.SM) (Nm _ (Np hK 2))).tq
  (by ring)
lemma iu:u^2*(∑z∈Pl X D n T q u,#(Sg X D n T q u z))<=T^208*n^4:=by
 let Z:=Pl X D n T q u;let φ:=tag X D n T q u;have he (c)(_:c∈bD q):q^2*u^2*(∑z∈Z.filter λz=>φ z=c,#(Sg X D n T q u z))<=T^207*n^4:=by
  refine lT (Nm _ (Fs ?_)) (h.rT (c:=c) ?_)
  ·intro z o;have O:tag X D n T q u z=c:=(Fm.1 o).2;unfold Sg;rw[O]
  intro z o;obtain⟨o,hc⟩:=Fm.1 o;exact hc ▸ se (tG o).2
 have hv:=uw _ _ he;have O (z)(o:z∈Z):φ z∈bD q:=(Fm.1 (tG o).1).1;rw[<-fm,sT O,ma] at hv;refine No (hv.t ?_) (pP h.ds.pos 2);exact(Nl _ ((cf h.ds.pos).t
  (Nl _ (h.toWr.SM)))).tq (by ring)
end LA
abbrev Hl(X:F0 C0)(D:F0 R0)(n T q u:N0)(z:JT):=lU X q u (tag X D n T q u z)
def ov(X:F0 C0)(D:F0 R0)(n T q u:N0)(A:F0 C0):=∑z∈(Pl X D n T q u).filter (·∈TR A),#(A∩Hl X D n T q u z)
namespace LA
variable(h:LA P X D n C T q u rC)
include h
lemma pZ(hZ:Z⊆(Pl X D n T q u))(hA:Z⊆TR A)(he:∀a∈Z,∀b∈Z,a.1=b.1):#Z<=T^22*min #A (T^2*n/q):=by
 rcases Z.eN with O|⟨t,ht⟩
 ·simp[O]
 have hl (z)(o:z∈Z):t.1∈(bn X q ((tag X D n T q u) z)).offDiag:=he z o t ht ▸ (Fp.1 (se (tG (hZ o)).2)).1;have hh:#(Z.image (tag X D n T q u))<=T^22:=by
  refine ly (a:=t.1.1) (b:=t.1.2) h.toWr ?_ ?_ ?_
   (Sf (tG (hZ ht)).2)
  ·exact ft.2 λ_ o=>(Fm.1 (tG (hZ o)).1).1
  ·intro c hc;obtain⟨z,o,rfl⟩:=Fi.1 hc;exact(Fo.1 (hl z o)).1
  intro c hc;obtain⟨z,o,rfl⟩:=Fi.1 hc;exact(Fo.1 (hl z o)).2.1
 refine lT ?_ (Nl _ hh);rw[<-oM #Z];refine vi (tag X D n T q u) ?_;intro W hW hw;rw[oM];rcases W.eN with O|⟨w,hw'⟩
 ·simp[O]
 have hi:SI Ps (↑W:Set JT):=λ_ o _ hx=>Pe (he _ (hW o) _ (hW hx));refine le_min (Fl Ps (λ_ o=>(Fp.1 (hA (hW o))).2) hi) ?_;rw[NV h.ds.pos,mC];refine lT (Nm _ (Fl Ps ?_ hi))
  ((nJ.Be (c:=(tag X D n T q u) w) h.ds.pos).Sz bs h.toWr lR);intro z o;change z.2∈bn X q ((tag X D n T q u) w);rw[<-hw _ o w hw'];exact(Fp.1 (se (tG (hZ (hW o))).2)).2
lemma ou(A:F0 C0):ov X D n T q u A<=#A^2*(T^22*min #A (T^2*n/q))*min (AG q u A) (T^2*n/u):=by
 let I:=(Pl X D n T q u).filter (·∈TR A);have he:#I<=#A^2*(T^22*min #A (T^2*n/q)):=by
  have hh:#(I.image Pf)<=#A^2:=by rw[sq,<-FC];exact Fc (ft.2 λt ht=>by obtain⟨ha,hb,_⟩:=Fo.1 (Fp.1 (Fm.1 ht).2).1;exact Fp.2 ⟨ha,hb⟩)
  rw[<-oM #I];refine lT (vi Pf ?_) (Nl _ hh);intro B o hm;rw[oM];exact h.pZ (o.t (Ff ..)) (λ_ hx=>(Fm.1 (o hx)).2) hm
 refine lT (uw I _ ?_) (Nl _ he);intro z hz;have hc:=(Fo.1 (Fp.1 (se (tG (Fm.1 hz).1).2)).1).1;have O:=(cn (u:=u) hc).sub (fR (s₁:=A));refine le_min (gG FL O) ?_;rw[NV h.Up,mC];exact O.Sz (fR.t lB) h.toWr h.uq
lemma oU(A:F0 C0):q*((rC*n+u*#A)*(ov X D n T q u) A)<=T^27*n^2*ue #A+(if 10800*u<AG q u A then T^24*n^2*rC*(#A^2*AG q u A) else 0):=by
  let k:=#A;let a:=AG q u A;let e:=(ov X D n T q u) A;let B:=min k (T^2*n/q);let H:=min a (T^2*n/u);have O:e<=k^2*(T^22*B)*H:=h.ou A;have hb:q*B<=T^2*n:=(Nm _ (min_le_right ..)).t (Nv ..);have hv:u*H<=T^2*n:=(Nm _ (min_le_right ..)).t (Nv ..);by_cases hk:2<=#A
  swap
  · have hh:(Pl X D n T q u).filter (·∈TR A)=∅:=by refine eq_empty_iff_forall_notMem.2 ?_;intro z hz;obtain⟨hx,hy,hn⟩:=Fo.1 (Fp.1 (Fm.1 hz).2).1;exact hk (oc.2 ⟨_,hx,_,hy,hn⟩)
    simp[ov,hh]
  rw[ue,if_pos hk,add_mul,mA];have hw:q*(u*k*e)<=T^26*n^2*k^3:=by refine lT (Nm _ (Nm _ O)) ?_;rw[show q*(u*k*(k^2*(T^22*B)*H))=T^22*k^3*(q*B*(u*H)) by ring];exact(Nm _ (NM hb hv)).tq (by ring)
  split_ifs with o
  · have hg:q*(rC*n*e)<=T^24*n^2*rC*(k^2*a):=by refine lT (Nm _ (Nm _ O)) ?_;rw[show q*(rC*n*(k^2*(T^22*B)*H))=T^22*rC*n*k^2*(q*B*H) by ring];exact(Nm _ (NM hb (show H<=a from mf ..))).tq (by ring)
    rw[add_comm];exact Na (hw.t (Nl _ (Nl _
      (h.toWr.up)))) hg
  have ht:q*rC*u<=n:=by have hh:=NM (Nm q (h.sr.t h.uq)) h.uq;exact hh.t ((show q*q*q=T^0*q^3 by ring).le.trans (h.toWr.Af))
  have hg:q*(rC*n*e)<=T^26*n^2*k^3:=by
    have hi:B<=k:=mf ..;have hj:H<=10800*u:=(mf ..).t (not_lt.1 o);refine lT (Nm _ (Nm _ (O.t
      (NM (Nm _ (Nm _ hi)) hj)))) ?_;rw[show q*(rC*n*(k^2*(T^22*k)*(10800*u)))=(10800*T^22)*(q*rC*u)*(n*k^3) by ring];have hm:10800*T^22<=T^26:=(Nl _ (h.toWr.SM)).t
      ((show T*T^22=T^23 by ring).le.trans (h.toWr.up));exact(Nl _ (NM hm ht)).tq (by ring)
  rw[add_zero];refine(Na hg hw).t ?_;rw[<-tM];exact(Nl _ (h.toWr.SM)).tq (by ring)
end LA
def bl(X:F0 C0)(D:F0 R0)(n T u rC:N0)(w:QD):=∑y∈(gT (gl X) (lg D n T u)) w,(rC*n+u*d3 X (lg D n T u) y)
lemma sK(hz:τ∈TR X):τ∈TR (gh X EE y)↔lk EE τ y:=by
 obtain⟨hp,hq⟩:=Fp.1 hz;obtain⟨h,o,O⟩:=Fo.1 hp;simp only[TR,Fp,Fo,gh,Fm,h,o,O,lk,hq]
 tauto
lemma fy(X:F0 C0)(D:F0 R0)(n T q u rC:N0):(∑z∈(Pl X D n T q u),∑w∈(Hl X D n T q u) z,bl X D n T u rC (z,w))=∑y∈(gl X),(rC*n+u*d3 X (lg D n T u) y)*(ov X D n T q u) (gh X (lg D n T u) y):=by
 unfold bl gT;simp only[sf];rw[show(∑z∈(Pl X D n T q u),∑w∈(Hl X D n T q u) z,∑y∈(gl X),if lK (lg D n T u) (z,w) y then rC*n+u*d3 X (lg D n T u) y else 0)=(∑z∈(Pl X D n T q u),∑y∈(gl X),∑w∈(Hl X D n T q u) z,if lK (lg D n T u) (z,w) y then rC*n+u*d3 X (lg D n T u) y else 0) from fc rfl λ_ _=>fT,fT];refine fc rfl λy _=>?_;unfold ov;rw[sf,fm];refine fc rfl λz O=>?_;simp only[sK (pb O),mul_ite,mul_zero];have o:gh X (lg D n T u) y∩(Hl X D n T q u) z=((Hl X D n T q u) z).filter (λw=>‖y-w‖∈(lg D n T u)):=by ext w;simp only[fi,gh,Fm];exact⟨λh=>⟨h.2,h.1.2⟩,λh=>⟨⟨lB h.1,h.2⟩,h.1⟩⟩
 rw[o];by_cases h:lk (lg D n T u) z y
 ·simp only[lK,h,true_and,if_true,<-sf,FN,sm];exact mC ..
 simp[lK,h]
namespace LA
variable(h:LA P X D n C T q u rC)
include h
lemma eU:q*(∑z∈(Pl X D n T q u),∑w∈(Hl X D n T q u) z,bl X D n T u rC (z,w))<=T^46*n^6:=by
 let L:=((gl X)).filter λy=>10800*u<aG X (lg D n T u) q u y;have O:=Hs h.toWr (Y:=L) (j:=rC) (λ_ o=>bG X _ (Fm.1 o).1) h.Up h.uq (nt D n T u) (by decide)
  (by simpa using h.scale.s.le) (λ_ o=>(Fm.1 o).2);have hh:=gb h.toWr (nt D n T u).1 (gl X);rw[fy,fm];refine lT (Fs (λy _=>h.oU (gh X (lg D n T u) y))) ?_;rw[Fd,<-fm,<-sf,<-fm,ma (T^24*n^2)];refine(Na (Nm _ hh) (Nm _ O)).t ?_;have hw:T^31<=T^45:=h.toWr.up;have ht:=Nl (T^45) (h.toWr.SM (a:=2));linarith only[Nl (n^6) hw,Nl (n^6) ht]
end LA
def rE(X:F0 C0)(D:F0 R0)(n T q u rC:N0)(z:JT):=n^2*u^2*#((Sg X D n T q u) z)+q*∑w∈(Hl X D n T q u) z,(bl X D n T u rC) (z,w)
def aw(X:F0 C0)(D:F0 R0)(n T q u rC:N0):=(Pl X D n T q u).filter λz=>(rE X D n T q u rC) z<=T^250*n^3*q
def CN(X:F0 C0)(D:F0 R0)(n T q u rC:N0)(z:JT):=(gu ((Hl X D n T q u) z) (cd D n T u) z).filter λw=>(bl X D n T u rC) (z,w)<=T^256*n^2*u
def eT(X:F0 C0)(D:F0 R0)(n T u:N0)(w:QD)(v:C0):=((gT (gl X) (lg D n T u)) w).filter λy=>‖y-v‖∈(lg D n T u)
def il(X:F0 C0)(D:F0 R0)(n T u:N0)(w:QD):=(gT X (lg D n T u) w).filter λv=>#((eT X D n T u) w v)<=T^260*n
lemma Ai(h:τ∈(aw X D n T q u rC)):τ∈TR X:=pb (Fm.1 h).1
lemma nn(h:x∈(CN X D n T q u rC) τ):x∈(Hl X D n T q u) τ:=(Fm.1 (Fm.1 h).1).1
lemma ni(h:x∈(il X D n T u) ω₀):x∈X:=(Fm.1 (Fm.1 h).1).1
lemma bI(w:QD):(bl X D n T u rC) w=rC*n*#((gT (gl X) (lg D n T u)) w)+u*∑v∈X,#((eT X D n T u) w v):=by
 unfold bl eT;rw[Fd,FN,sm,mC _ (rC*n),<-fm,swt X ((gT (gl X) (lg D n T u)) w) (λv y=>‖y-v‖∈(lg D n T u))]
 rfl
namespace LA
variable(h:LA P X D n C T q u rC)
include h
lemma AM:n^3<=T^41*q*#((aw X D n T q u rC)):=by
 have hp:=h.toWr.pos;have hn:=h.toWr.os;have hq:=h.ds.pos;have O:#(Pl X D n T q u)<=2*#((aw X D n T q u rC)):=by
  refine mK (rE X D n T q u rC) (by positivity) ?_;unfold rE;rw[Fd,<-fm,<-fm,ma (n^2)];have o:=Na (Nm (n^2) h.iu)
   (h.eU.t (Nl _ (h.toWr.up (u:=46) (v:=208))));refine(Nm 2 o).t ?_;have ht:4<=T^2:=h.toWr.SM.t (NS (by decide) _);rw[show 2*(n^2*(T^208*n^4)+T^208*n^6)=4*T^208*n^3*n^3 by ring];exact(NM (Nl _ (Nl _ ht)) h.pY).tq (by ring)
 refine h.pY.t ((Nm _ O).t ?_);rw[show T^40*q*(2*#((aw X D n T q u rC)))=2*(T^40*q*#((aw X D n T q u rC))) by ring];exact(Nl _ (h.toWr.SM)).tq (by ring)
lemma pB(O:τ∈(aw X D n T q u rC)):u^2*#((Sg X D n T q u) τ)<=T^250*n*q:=by have o:n^2*u^2*#((Sg X D n T q u) τ)<=T^250*n^3*q:=(NR ..).t (Fm.1 O).2;exact No (by linarith only[o]) (pP h.toWr.os 2)
lemma pD(O:x∈(CN X D n T q u rC) τ):rC*#((gT (gl X) (lg D n T u)) (τ,x))<=T^256*n*u:=by have o:(bl X D n T u rC) (τ,x)<=T^256*n^2*u:=(Fm.1 O).2;rw[bI] at o;exact No (by linarith only[(NR ..).t o]) h.toWr.os
lemma ck(ht:τ∈(aw X D n T q u rC)):n<=T^5*u*#((CN X D n T q u rC) τ):=by
 let B:=(Hl X D n T q u) τ;let Y:=gu B (cd D n T u) τ;obtain⟨hc,hs⟩:=tG (Fm.1 ht).1;have ha:=(Fo.1 (Fp.1 (se hs)).1).1;have hp:=h.toWr.pos;have hn:=h.toWr.os;have hu:=h.Up;have hm:n<=T^4*u*#B:=(Fm.1 hc).2.2;have hB:Am B (cd D n T u):=Ao h.toWr hu hm (λ_ hx=>nJ.cV h.toWr (cn ha) lB h.uq hu hx);have he:#B<=2*#Y:=by refine hB.TR ?_;obtain⟨o,hj⟩:=Fp.1 (se hs);obtain⟨o,hk,hl⟩:=Fo.1 o;exact Fp.2 ⟨Fo.2 ⟨h.iT o,h.iT hk,hl⟩,h.iT hj⟩
 have hy:n<=2*T^4*u*#Y:=hm.t ((Nm _ he).tq (by ring));have hg:(∑w∈Y,(bl X D n T u rC) (τ,w))<=T^250*n^3:=by refine(sO (show Y⊆B from Ff ..)).t ?_;refine No ?_ h.ds.pos;exact((ND ..).t (Fm.1 ht).2).tq (by ring)
 have hv:#Y<=2*#((CN X D n T q u rC) τ):=by refine mK (λw=>(bl X D n T u rC) (τ,w)) (by positivity) ?_;have O:4<=T^2:=h.toWr.SM.t (NS (by decide) _);refine(Nm _ hg).t ?_;rw[show 2*(T^250*n^3)=2*T^250*n^2*n by ring];refine(Nm _ hy).t ?_;rw[show 2*T^250*n^2*(2*T^4*u*#Y)=4*(#Y*T^254*n^2*u) by ring];exact(Nl _ O).tq (by ring)
 refine hy.t ((Nm _ hv).t ?_);rw[show 2*T^4*u*(2*#((CN X D n T q u rC) τ))=4*(T^4*u*#((CN X D n T q u rC) τ)) by ring];exact(Nl _ (h.toWr.SM)).tq (by ring)
lemma fx(ht:τ∈(aw X D n T q u rC))(hx:x∈(CN X D n T q u rC) τ):n<=T^2*#((il X D n T u) (τ,x)):=by
 let w:=(τ,x);let Y:=gT X (lg D n T u) w;have hp:=h.toWr.pos;have hn:=h.toWr.os;have hm:#X<=2*#Y:=h.wh.qd
  (Fp.2 ⟨Ai ht,lB (nn hx)⟩);have hy:n<=2*T*#Y:=h.ds.mass.t ((Nm _ hm).tq (by ring));have hg:(∑v∈Y,#((eT X D n T u) w v))<=T^256*n^2:=by refine(sO (show Y⊆X from Ff ..)).t ?_;have O:(bl X D n T u rC) w<=T^256*n^2*u:=(Fm.1 hx).2;rw[bI] at O;exact No ((ND ..).t (O.tq (by ring))) h.Up
 have hv:#Y<=2*#((il X D n T u) w):=by refine mK (λv=>#((eT X D n T u) w v)) (by positivity) ?_;have o:4<=T^3:=h.toWr.SM.t (NS (by decide) _);refine(Nm _ hg).t ?_;rw[show 2*(T^256*n^2)=2*T^256*n*n by ring];refine(Nm _ hy).t ?_;rw[show 2*T^256*n*(2*T*#Y)=4*(#Y*T^257*n) by ring];exact(Nl _ o).tq (by ring)
 refine hy.t ((Nm _ hv).t ?_);rw[show 2*T*(2*#((il X D n T u) w))=4*(T*#((il X D n T u) w)) by ring];exact(Nl _ (h.toWr.SM)).tq (by ring)
end LA
lemma av(h:Am X EE)(hw:ω₀∈qd X)(hx:x∈X):#X<=4*#((gT X EE ω₀).filter λy=>‖y-x‖∈EE):=by
 let L:=gT X EE ω₀;have o:=h.qd hw;have O:(L.filter λy=>‖y-x‖∉EE)⊆X.filter λy=>‖y-x‖∉EE:=ff _ (Ff ..);rw[show 4=2*2 by decide,ma];refine o.t (Nm _ (rH ?_));exact lT (Nm _ (Fc O))
  ((h x hx).t (o.t (Nl _ (by decide))))
namespace LA
variable(h:LA P X D n C T q u rC)
include h
lemma Cv(ht:τ∈TR X)(o:unit f)(ht':Sv f τ∈TR X)(hx:a0 f x∈X)(hy:a0 f y∈X):n<=T^2*#(iJ (i2 f) P∩(eT X D n T u) (τ,x) y):=by
 let w:=Js f (τ,x);let A:=(gT X (lg D n T u) w).filter λz=>‖z-a0 f y‖∈(lg D n T u);have hh:#X<=4*#A:=av h.wh (Fp.2 ⟨ht',hx⟩) hy;have he:n<=T^2*#A:=h.ds.mass.t ((NM
  (le_refl _) hh).t (by rw[<-ma,sq];exact Nl _ (Nm _ (h.toWr.SM))));rw[<-IK o.i2 A] at he;refine he.t (Nm _ (Fc ?_));intro i hi;obtain⟨z,O,rfl⟩:=Fi.1 hi;obtain⟨O,hv⟩:=Fm.1 O;obtain⟨O,hl⟩:=Fm.1 O;have hu:Sv (i2 f) (Sv f τ)∈TR X:=by rwa[UG o]
 have hk:=LK o.i2 hl;unfold w at hk;rw[uD o] at hk;refine fi.2 ⟨FM _ (h.sub O),Fm.2
  ⟨Fm.2 ⟨ig h.ds o.i2 ht' hu O,hk⟩,?_⟩⟩;rwa[<-pv o,rZa o]
lemma FV(ht:τ∈(aw X D n T q u rC))(hy:y∈(il X D n T u) (τ,x))(hu:∀f∈F,unit f)(hs:∀f∈F,Sv f τ∈(aw X D n T q u rC)/\a0 f x∈(CN X D n T q u rC) (Sv f τ)/\a0 f y∈(il X D n T u) (Js f (τ,x))):#F<=T^3446:=by
 have he:2*T^265<=n:=(Nl _ (h.toWr.SM)).t
  ((show T*T^265=T^266*q^0 by ring).le.trans (h.toWr.Af));have hk:2*((T^2)^2*T^260)<=T^265:=(Nl _ (h.toWr.SM)).tq (by ring);have hi:SI i2 (↑F:Set M0):=λ_ o _ hb=>inv_inj (hu _ o);rw[<-cI hi,show T^3446=T*(T^265)^13 by ring];refine h.Ba.pivot h.cK.eu.basic.s3 he h.toWr.os ?_ ?_ (Fm.1 hy).2 hk
 ·intro a o;obtain⟨f,O,rfl⟩:=Fi.1 o;exact(hu f O).i2
 intro a o;obtain⟨f,O,rfl⟩:=Fi.1 o;obtain⟨gt,gx,gy⟩:=hs f O;exact h.Cv (Ai ht) (hu f O) (Ai gt) (lB (nn gx)) (ni gy)
lemma fv(O:∀f∈F,unit f)(hs:∀f∈F,Sv f τ∈(aw X D n T q u rC)/\a0 f x∈(CN X D n T q u rC) (Sv f τ)/\a0 f y∈(il X D n T u) (Js f (τ,x))):#F<=T^3446:=by
 rcases F.eN with hC|⟨f,o⟩
 ·simp[hC]
 rw[<-FI F (pj (O _ o).i2)];refine h.FV (hs f o).1 (x:=a0 f x) (y:=a0 f y) (hs f o).2.2 ?_ ?_
 ·intro a ha;obtain⟨g,hg,rfl⟩:=Fi.1 ha;exact(O g hg).comp (O _ o).i2
 intro a ha;obtain⟨g,hg,rfl⟩:=Fi.1 ha;change _/\_/\_∈(il X D n T u) (Js _ (Js f (τ,x)));rw[sW,Vd,Vo,Vo,uD (O _ o),UG (O _ o),u9 (O _ o),u9 (O _ o)];exact hs g hg
end LA
lemma Rc(Y:F0 C0)(p:M0->C0->Prop)[∀f,DecidablePred (p f)]
 [∀x,DecidablePred λf=>p f x](O:∀f∈F,n<=K*#(Y.filter (p f)))(hh:∀y∈Y,H*#(F.filter λf=>p f y)<=M):H*#F*n<=K*(#Y*M):=by have h:=l7 F _ O;rw[<-fm,swt F Y p] at h;have o:=uw Y _ hh;rw[<-fm] at o;rw[ma];refine(Nm _ h).t ?_;rw[Ml];exact Nm _ o
namespace LA
section
variable(h:LA P X D n C T q u rC)
include h
lemma oR(ht:τ∈(aw X D n T q u rC))(hx:x∈(CN X D n T q u rC) τ)(hu:∀f∈F,unit f)(hs:∀f∈F,Sv f τ∈(aw X D n T q u rC)/\a0 f x∈(CN X D n T q u rC) (Sv f τ)):rC*#F<=T^3704*u:=by
 let V:=(gT (gl X) (lg D n T u)) (τ,x);let p (f:M0)(y:C0):=a0 f y∈(il X D n T u) (Js f (τ,x));have he (f)(O:f∈F):n<=T^2*#(V.filter (p f)):=by
  have o:=hu _ O;have hv:n<=T^2*#((il X D n T u) (Js f (τ,x))):=h.fx (hs _ O).1 (hs _ O).2;rw[<-IK o.i2] at hv;refine hv.t (Nm _ (Fc ?_));intro i hi;obtain⟨y,hy,rfl⟩:=Fi.1 hi;have hh:=LK o.i2 (Fm.1 (Fm.1 hy).1).2;rw[uD o] at hh;have ht':Sv (i2 f) (Sv f τ)∈TR X:=by rw[UG o];exact Ai ht
  refine Fm.2 ⟨Fm.2
   ⟨ig h.ds o.i2 (Ai (hs _ O).1) ht' (ni hy),hh⟩,?_⟩;unfold p;rwa[rZa o]
 have hh (y)(_:y∈V):1*#(F.filter λf=>p f y)<=T^3446:=by rw[oM];refine h.fv (τ:=τ) (x:=x) (y:=y) (λf O=>hu f (Fm.1 O).1) ?_;intro f O;obtain⟨O,hy⟩:=Fm.1 O;exact⟨(hs f O).1,(hs f O).2,hy⟩
 have hb:=Rc V p he hh;rw[oM] at hb;refine NO ?_ h.toWr.os;rw[ma];refine(Nm _ hb).t ?_;rw[show rC*(T^2*(#V*T^3446))=T^3448*(rC*#V) by ring];exact(Nm _ (h.pD hx)).tq (by ring)
lemma rB(O:∀f∈F,unit f)(hs:∀f∈F,Sv f τ∈(aw X D n T q u rC)/\a0 f x∈(CN X D n T q u rC) (Sv f τ)):rC*#F<=T^3704*u:=by
 rcases F.eN with hC|⟨f,o⟩
 ·simp[hC]
 rw[<-FI F (pj (O _ o).i2)];refine h.oR (hs f o).1 (hs f o).2 ?_ ?_
 ·intro a ha;obtain⟨g,hg,rfl⟩:=Fi.1 ha;exact(O g hg).comp (O _ o).i2
 intro a ha;obtain⟨g,hg,rfl⟩:=Fi.1 ha;rw[Vd,Vo,UG (O _ o),u9 (O _ o)];exact hs g hg
lemma tE(ht:τ∈(aw X D n T q u rC))(hu:∀f∈F,unit f)(hs:∀f∈F,Sv f τ∈(aw X D n T q u rC)):rC*#F<=T^3959*q:=by
 let V:=(Sg X D n T q u) τ;let p (f:M0)(x:C0):=a0 f x∈(CN X D n T q u rC) (Sv f τ);have he (f)(O:f∈F):n<=T^5*u*#(V.filter (p f)):=by
  have o:=hu _ O;have hv:=h.ck (hs _ O);rw[<-IK o.i2] at hv;refine hv.t (Nm _ (Fc ?_));intro i hi;obtain⟨x,hx,rfl⟩:=Fi.1 hi;have hh:=nk o.i2 (Fm.1 (Fm.1 hx).1).2;rw[UG o] at hh;have ht':Sv (i2 f) (Sv f τ)∈TR (bn X q ((tag X D n T q u) τ)):=by rw[UG o];exact se (tG (Fm.1 ht).1).2
  refine Fm.2 ⟨Fm.2
   ⟨h.ee o.i2 (tG (Fm.1 (hs _ O)).1).2 ht' (nn hx),hh⟩,?_⟩;unfold p;rwa[rZa o]
 have hh (x)(_:x∈V):rC*#(F.filter λf=>p f x)<=T^3704*u:=by refine h.rB (τ:=τ) (x:=x) (λf O=>hu f (Fm.1 O).1) ?_;intro f O;obtain⟨O,hx⟩:=Fm.1 O;exact⟨hs f O,hx⟩
 have hb:=Rc V p he hh;refine NO (hb.t ?_) h.toWr.os;rw[show T^5*u*(#V*(T^3704*u))=T^3709*(u^2*#V) by ring];exact(Nm _ (h.pB ht)).tq (by ring)
lemma Td(O:τ∈(aw X D n T q u rC))(hu:∀f∈F,unit f)(o:∀f∈F,Sv f τ∈(aw X D n T q u rC)):#F<=T^3959*q/rC:=by rw[NV ((pP h.toWr.pos 1).te h.rG),mC];exact h.tE O hu o
end
variable(hC:LA P X D n C T q u rC)
include hC
lemma tH{s:JT}{S:F0 JT}(hS:S⊆(aw X D n T q u rC))(h:∀t∈S,S2 t=S2 s)(h₁:s∈S):#S<=2*(T^3959*q/rC):=by
 let M (t:JT):=(lh X).filter λf=>Sv f t∈S;have hs:S⊆TR X:=λ{_} o=>Ai (hS o);have hk (t)(o:t∈S):#(M t)<=T^3959*q/rC:=hC.Td (hS o) (λf O=>gH (Fm.1 O).1)
   (λf O=>hS (Fm.1 O).2);let G (t:JT):F0 M0:={P4 t.1 s.1};have hu (t)(o:t∈S)(f)(O:f∈G t):unit f:=by rw[show f=P4 t.1 s.1 from mem_singleton.1 O];exact PY (Tq (hs o)) (cA Pf (h _ o))
 have he:=Jp S G Sv M hu hk
  (λt o f O hp=>Fm.2 ⟨aH (hs o) O (hs hp),hp⟩) Vd UG;have hh:#(RR S G Sv)<=2:=by
  let V:=RR S G Sv;let u:Lb:=(s.1.1,‖s.2-s.1.1‖);let v:Lb:=(s.1.2,‖s.2-s.1.2‖);have hv (t)(o:t∈V):t.1=s.1/\Pa u t.2/\Pa v t.2:=by
   obtain⟨⟨q,f⟩,hq,rfl⟩:=Fi.1 o;obtain⟨hq,O⟩:=mem_sigma.1 hq;have hf':=hu _ hq _ O;have hp:sj f q.1=s.1:=by rw[show f=P4 q.1 s.1 from mem_singleton.1 O,Xl (Tq (hs hq))]
   have e₁:a0 f q.1.1=s.1.1:=cA Pf hp;have e₂:a0 f q.1.2=s.1.2:=cA Ps hp;have hx:=cA Ps (h q hq);change(‖q.2-q.1.1‖,‖q.2-q.1.2‖)=(‖s.2-s.1.1‖,‖s.2-s.1.2‖) at hx;refine⟨hp,?_,?_⟩
   ·change ‖a0 f q.2-s.1.1‖=‖s.2-s.1.1‖;rw[<-e₁,pv hf',show ‖q.2-q.1.1‖=‖s.2-s.1.1‖ from cA Pf hx,e₁]
   ·change ‖a0 f q.2-s.1.2‖=‖s.2-s.1.2‖;rw[<-e₂,pv hf',show ‖q.2-q.1.2‖=‖s.2-s.1.2‖ from cA Ps hx,e₂]
  have hn:u≠v:=λe=>Tq (hs h₁) (cA Pf e);have hi:SI Ps (↑V:Set JT):=λ_ h _ g=>Pe ((hv _ h).1.t (hv _ g).1.s);change #V<=2;rw[<-cI hi];apply wP hn;intro y hy;obtain⟨t,o,rfl⟩:=Fi.1 hy;exact(hv _ o).2
 exact lT (le_of_eq (by simp[G]:S.card=∑t∈S,(G t).card))
  (he.t (Nl _ hh))
lemma lq:#((aw X D n T q u rC))<=#(((aw X D n T q u rC)).image S2)*(2*(T^3959*q/rC)):=by
 let A:=(aw X D n T q u rC);refine cY S2 (λ_ h=>FM _ h) ?_;intro r _;rcases(A.filter λx=>S2 x=r).eN with O|⟨x,o⟩
 ·rw[O,cE];exact Nz _
 exact hC.tH (Ff ..) (λ_ h=>(Fm.1 h).2.t (Fm.1 o).2.s) o
end LA
lemma LA.impossible(h:LA P X D n C T q u rC):False:=by
 let V:=((aw X D n T q u rC)).image S2;have o:q^2*#V<=T^103*n^3:=by refine lT (Nm _ (Fc ?_)) (TT (u:=u) h.toWr);exact iI (Ff ..)
 have O:q^2*rC*#((aw X D n T q u rC))<=T^4063*n^3*q:=by refine lT (Nm _ h.lq) ?_;rw[show q^2*rC*(#V*(2*(T^3959*q/rC)))=q^2*#V*(2*(rC*(T^3959*q/rC))) by ring];exact(NM o (NM (h.toWr.SM) (Nv ..))).tq (by ring)
 have hs:rC<=T^4104:=by refine NO ?_ (nP h.ds.pos (pP h.toWr.os 3));rw[<-ma];refine lT (Nm _ h.AM) ?_;rw[show rC*q*(T^41*q*#((aw X D n T q u rC)))=T^41*(q^2*rC*#((aw X D n T q u rC))) by ring];exact(Nm _ O).tq (by ring)
 exact(pow_lt_pow_right₀ (lt_of_lt_of_le (by decide:1<2) (h.toWr.SM))
  (by decide:4104<1000000)).not_ge (h.gr.t hs)
end Lo
section
open Real
namespace Lo
open Sw Sw.oo
variable{P A B S X Y:F0 C0}{n C T q d k j:N0}{D:F0 R0}
 {a b x y z:C0}{r s:R0}{f g:M0}
lemma Pp{α β:Type*}{A:F0 α}{B:F0 β}(H:B.Nonempty)
 {r:α->β->Prop}[∀x,DecidablePred (r x)][∀y,DecidablePred (λx=>r x y)](h:∀x∈A,T<=k*#(B.filter (r x))):∃b∈B,#A*T<=k*#B*#(A.filter λx=>r x b):=by obtain⟨b,H,c⟩:=B.exists_max_image (λb=>#(A.filter λx=>r x b)) H;refine⟨b,H,?_⟩;calc
 _=∑ _x∈A,T:=by simp
 _<=∑x∈A,k*#(B.filter (r x)):=Fs h
 _=k*(∑b∈B,#(A.filter λx=>r x b)):=by simp only[<-fm,fF];rw[fT]
 _<=_:=(Nm _ (uw B _ c)).tq (by ring)
def nr(U:F0 C0)(r:R0):=∀x∈U,∀y∈U,‖x-y‖<=r
lemma CK{c:R0}(v:0<c)(J:0<s):∃k:N0,∀(A:F0 C0)(x:C0)(r:R0),0<r->(∀y∈A,‖y-x‖<=c*r)->∃U⊆A,#A<=k*#U/\nr U (s*r):=by
 obtain⟨B,_,H,i⟩:=(isCompact_closedBall (0:C0) c).finite_cover_balls
  (show 0<s/2 by positivity);have p (z:C0)(Z:‖z‖<=c):∃t∈H.toFinset,‖z-t‖<s/2:=by simpa[Metric.mem_ball,dist_eq_norm] using i (show z∈Metric.closedBall (0:C0) c by simpa using Z)
 have G:H.toFinset.Nonempty:=by obtain⟨t,h,_⟩:=p 0 (by simpa using v.le);exact⟨t,h⟩
 refine⟨H.toFinset.card,?_⟩;intro A x r e h;let f:=λy:C0=>(y-x)/r;have W (y)(o:y∈A):1<=1*#(H.toFinset.filter λt=>‖f y-t‖<s/2):=by
  rw[oM];apply fC.2;obtain⟨t,w,K⟩:=p (f y) (by
   unfold f;rw[nd,Cr,Rn e.le];exact(di e).2 (h y o));exact⟨t,Fm.2 ⟨w,K⟩⟩
 obtain⟨t,_,u⟩:=Pp G (r:=λy t=>‖f y-t‖<s/2) W;rw[mul_one,oM] at u;refine⟨_,Ff ..,u,?_⟩;intro y o z Z;have i:=na (f y) t (f z);rw[nS t] at i;have h:‖f y-f z‖<=s:=by linarith[(Fm.1 o).2,(Fm.1 Z).2]
 unfold f at h;rw[<-sD,ss,nd,Cr,Rn e.le] at h;exact(di e).1 h
lemma Rs(p:SP P D n C)(K:6<n):∃r:R0,0<r/\(∃x,n<=2*#(P.filter λy=>‖y-x‖<=r))/\∀x∈P,n<=2*#(P.filter λy=>r<=‖y-x‖):=by
  let G:=λr=>∃x:C0,n<=2*#(P.filter λy=>‖y-x‖<=r);have J:=p.basic.s3;have e:(D.filter G).Nonempty:=by have u:=fC.1 (by omega:0<P.card);let⟨x,c⟩:=u;obtain⟨y,H,h⟩:=fe P (λz=>‖z-x‖) u;exact⟨_,Fm.2 ⟨p.basic.c5 y H x c,x,by rw[FO h];omega⟩⟩
  let r:=(D.filter G).min' e;obtain⟨v,h⟩:=Fm.1 (min'_mem _ e);change G r at h;refine⟨r,?_,h,?_⟩
  · rcases(p.pos r v).eq_or_lt with g|g
    · obtain⟨x,c⟩:=h;have i:=p.pA x r;have o:(P.filter λy=>‖y-x‖<=r)⊆P.filter λy=>‖y-x‖=r:=by exact λy H=>Fm.2 ⟨(Fm.1 H).1,(Fm.1 H).2.antisymm (g ▸ nN _)⟩
      have:=(Fc o).t i;omega
    exact g
  intro x c;by_contra! h;let A:=P.filter λy=>¬r<=‖y-x‖;have u:n<=2*#A:=by have e:=FA (s:=P) (λy=>r<=‖y-x‖);unfold A;omega
  obtain⟨y,H,h⟩:=fe A (λz=>‖z-x‖) (fC.1 (by omega));obtain⟨H,w⟩:=Fm.1 H;exact w (min'_le _ _ (Fm.2 ⟨p.basic.c5 y H x c,x,u.t (Nm _ (Fc (λz Z=>Fm.2 ⟨(Fm.1 Z).1,h z Z⟩)))⟩))
lemma SF(p:SP P D n C)(G:0<n)(ua:A⊆P)(i:n<=k*#A)(ub:B⊆P)(c:n<=2*#B)(K:0<r)(o:nr A (r/8))(v:x∈A)(J:∀y∈B,r<=‖y-x‖):∃e:R0,0<e/\r<=2*e/\∃Y⊆B,n<=(6*k*C)*#Y/\∀a∈A,∀b∈Y,e/2<=‖b-a‖/\‖b-a‖<=2*e:=by
 let R (b:C0)(d:R0):=∃y∈A,‖y-b‖=d;have w (b)(h:b∈B):#A<=3*#(D.filter (R b)):=by
  refine card_le_mul_card_image_of_maps_to (f:=λy=>‖y-b‖)
   (λy H=>Fm.2 ⟨p.basic.c5 y (ua H) b (ub h),y,H,rfl⟩) 3 ?_;exact λd _=>(Fc (ff _ ua)).t (p.pA b d)
 obtain⟨d,_,w⟩:=Pp (show D.Nonempty from
  ⟨_,p.basic.c5 x (ua v) x (ua v)⟩) (r:=R) w;let Y:=B.filter λb=>R b d;have H:n<=6*k*C*#Y:=by apply No _ G;calc
   _<=(2*#B)*(k*#A):=NM c i
   _=2*k*(#B*#A):=by ring
   _<=2*k*(3*(C*n)*#Y):=Nm _
    (w.t (Nl _ (Nm _ p.s6)))
   _=_:=by ring
 have h (b)(h:b∈Y):r<=2*d/\∀a∈A,d/2<=‖b-a‖/\‖b-a‖<=2*d:=by
  obtain⟨c,y,H,u⟩:=Fm.1 h;rw[nS] at u;have M:r<=2*d:=by linarith[J b c,na b y x,o y H x v]
  refine⟨M,λa i=>?_⟩
  constructor<;>linarith[na b y a,na b a y,o y H a i,o a i y H]
 obtain⟨b,c⟩:=fC.1 (Ns (G.te H));exact⟨d,by linarith[(h b c).1],(h b c).1,Y,Ff ..,H,λa i b c=>(h b c).2 a i⟩
def Tw(P:F0 C0)(n T:N0)(s:R0):=∃A⊆P,∃B⊆P,∃a∈A,∃b∈B,a≠b/\n<=T*#A/\n<=T*#B/\nr A (s*‖b-a‖)/\nr B (s*‖b-a‖)
lemma nr.gr(H:nr A r)(h:r<=s):nr A s:=λx c y e=>(H x c y e).t h
lemma TW(C:N0)(hs:0<s):∃T:N0,∀n>6,∀P D,SP P D n C->Tw P n T s:=by
 obtain⟨k,hk⟩:=CK (by norm_num:(0:R0)<1) (by norm_num:(0:R0)<1/8);obtain⟨j,hj⟩:=CK (by norm_num:(0:R0)<2) (show 0<s/2 by positivity);let K:=2*k;let L:=6*K*C;refine⟨K*j+L*j,?_⟩;intro n hn P D hp;have H:0<n:=by omega
 obtain⟨r,hr,⟨c,hc⟩,M⟩:=Rs hp hn;obtain⟨A,w,hA,J⟩:=hk (P.filter λy=>‖y-c‖<=r) c r hr (λy i=>by rw[oM];exact(Fm.1 i).2);have Z:A⊆P:=w.t (Ff ..);have W:n<=K*#A:=hc.t (by unfold K;rw[ma];exact Nm _ hA);obtain⟨x,G⟩:=fC.1 (Ns (H.te W));rw[one_div,inv_mul_eq_div] at J;obtain⟨d,h0,hr',Y,i,hu,h⟩:=SF hp H Z W (Ff ..) (M x (Z G)) hr J G (λy i=>(Fm.1 i).2);obtain⟨U,o,hU,ht⟩:=hj A x d h0 (λy i=>(J y i x G).t (by linarith));obtain⟨V,p,hV,O⟩:=hj Y x d h0 (λy i=>(h x G y i).2);have u:n<=K*j*#U:=W.t (by rw[ma K];exact Nm _ hU);have v:n<=L*j*#V:=hu.t (by rw[ma L];exact Nm _ hV);obtain⟨a,w⟩:=fC.1 (Ns (H.te u));obtain⟨b,hb⟩:=fC.1 (Ns (H.te v));have g:=(h _ (o w) _ (p hb)).1;have e:s/2*d<=s*‖b-a‖:=by nlinarith
 exact⟨U,o.t Z,V,p.t (i.t (Ff ..)),a,w,b,hb,λM=>by rw[M,sub_self,norm_zero] at g;linarith,u.t (Nl _ (NR ..)),v.t (Nl _ (ND ..)),ht.gr e,O.gr e⟩
open PJ (i1)
open SH (Ty Tt)
def PL(P:F0 C0)(n T q:N0):=∃X⊆P,n<=T*#X/\(∀x∈X,‖x‖<=4)/\∀B⊆X,(∀x∈B,∀y∈B,‖x-y‖<=1/(q:R0)^2)->q^4*#B<=T*n
def To(P:F0 C0)(n:N0):=∃A B,AK.Pq (AK.Kc (Rr _)) P P A B n (Ty n) i1
def AP(a t:C0)(z:C0):=(z-a)/t
lemma iso(t:z≠0):fI (AP a z):=by intro x y e;unfold AP at e;exact sub_left_inj.1 ((div_left_inj' t).1 e)
lemma At(a z x y:C0):‖AP a z x-AP a z y‖=‖x-y‖/‖z‖:=by rw[AP,AP,<-sD,ss,nd]
lemma pull(t:z≠0)(a x y:C0):‖x-AP a z y‖*‖z‖=‖x*z+a-y‖:=by rw[<-nM,sub_mul,AP,div_mul_cancel₀ _ t];congr 1;ring
lemma oE(H:SP P D n C)(i:z≠0)(a:C0):SP (P.image (AP a z)) (D.image (·/‖z‖)) n C:=by
  refine⟨⟨(FI _ (iso i)).t H.basic.s3,?_,?_⟩,?_,fl.trans H.s6,?_⟩
  · intro x y h;refine lT (b:=#((P.filter λp=>‖x*z+a-p‖=‖y*z+a-p‖).image (AP a z)))
      (Fc ?_) (fl.trans (H.basic.f5 _ _ ?_))
    ·intro u c;obtain⟨c,o⟩:=Fm.1 c;obtain⟨p,H,rfl⟩:=Fi.1 c;exact Fi.2 ⟨_,Fm.2 ⟨H,by rw[<-pull i,<-pull i,o]⟩,rfl⟩
    exact λe=>h (mul_right_cancel₀ i (add_right_cancel e))
  ·intro x G y J;obtain⟨u,c,rfl⟩:=Fi.1 G;obtain⟨v,V,rfl⟩:=Fi.1 J;exact Fi.2 ⟨_,H.basic.c5 u c v V,(At ..).s⟩
  ·exact forall_mem_image.2 λd w=>div_nonneg (H.pos d w) (nN _)
  intro x d;refine lT (b:=#((P.filter λp=>‖p-(x*z+a)‖=d*‖z‖).image (AP a z)))
    (Fc ?_) (fl.trans (H.pA _ _));intro u c;obtain⟨c,o⟩:=Fm.1 c;obtain⟨p,H,rfl⟩:=Fi.1 c;exact Fi.2 ⟨_,Fm.2 ⟨H,by rw[nS,<-pull i,nS,o]⟩,rfl⟩
lemma gN(G:DG.Gn P)(p:z≠0)(a:C0):DG.Gn (P.image (AP a z)):=by
 intro S o i u v w h;let V:=P.filter λx=>AP a z x∈S;have c:S⊆V.image (AP a z):=by intro x H;obtain⟨y,J,rfl⟩:=Fi.1 (o H);exact Fi.2 ⟨y,Fm.2 ⟨J,H⟩,rfl⟩
 have e:=G V (Ff ..) (i.te ((Fc c).t fl))
  (u/z) (v/conj z) (w-u/z*a-v/conj z*conj a) (by
   intro x H
   specialize h _ (Fm.1 H).2;unfold AP at h;rw[map_div₀,map_sub] at h;simp only[div_eq_mul_inv] at h⊢
   linear_combination h);simp[p,div_eq_zero_iff,show conj z≠0 by simpa] at e;exact⟨e.1,e.2.1,by simpa[e.1,e.2.1] using e.2.2⟩
lemma Tw.PP(Z:Tw P n T i1)(O:T<=Ty n)(W:SP P D n C)(K:DG.Gn P):∃P D,SP P D n C/\DG.Gn P/\To P n:=by
 obtain⟨A,p,B,w,a,G,b,J,h,ma,mb,ua,ub⟩:=Z;have e:=sub_ne_zero.2 h.symm;have v:=gN K e a;let f:=AP a (b-a);have o (S:F0 C0)(z:C0)(L:z∈S)(u:nr S (i1*‖b-a‖)):∀x∈S.image f,‖x-f z‖<=i1:=by refine forall_mem_image.2 ?_;intro x H;unfold f;rw[At];exact(di (norm_pos_iff.2 e)).2 (u _ H _ L)
 have i:f b=1:=div_self e;have c:f a=0:=by simp[f,AP]
 have M (S:F0 C0)(V:n<=T*#S):n<=Ty n*#(S.image f):=by rw[FI _ (iso e)];exact V.t (Nl _ O)
 refine⟨_,_,oE W e a,v,A.image f,B.image f,AK.f8 v _,Subset.refl _,iI p,iI w,M A ma,M B mb,?_,?_⟩
 ·intro x H;have u:=o A a G ua x H;rw[c] at u;exact⟨u,by change ‖conj x-0‖<=i1;simpa using u⟩
 intro x H;have u:=o B b J ub x H;rw[i] at u;exact⟨u,by change ‖conj x-1‖<=i1;rw[<-map_one (starRingEnd C0),<-map_sub,RCLike.norm_conj];exact u⟩
end Lo
end
section
open Real
namespace Lo
open Sw Sw.oo
open PJ (i1)
open SH (Ty Tt)
variable{P A B S X Y:F0 C0}{n C T q k m:N0}{D:F0 R0}
lemma LP(s:SP P D n C)(o:fb P n T)(b:1000000000000<=T)(g:4000000000*(C+1)<=T)(L:gS n<=T)(M:1000000<=m)(H:(T^(m*24))^1000000<=n)(h:PL P n T (T^(m*24))):False:=by
 let q:=T^(m*24);have e:T^10000<=q:=NL (by omega) (by omega);have a:0<q:=pP (by omega) _;have r:q<=n:=(NS (by decide:1000000≠0) _).t H;have p:T^15<=n:=(NL (show 0<T by omega)
  (by decide:15<=10000)).t (e.t r);have v:T^10000*q^10<=n:=(Nl _ e).t
  ((pS q 10).ge.t ((NL a (by decide:11<=1000000)).t H));obtain⟨X,x,c,i,f⟩:=h;have w:Wr P X D n C T q:=⟨⟨s,b,g,L,p⟩,⟨a,b,c,i,f⟩,x,v,e⟩;refine LA.impossible (u:=(T^m)^3) (rC:=T^m) ⟨w,o,?_,rfl,NL (by omega) M⟩;unfold q;rw[<-pM,<-pM]
lemma lj{C:N0}(c:0<C):∀ᶠ n in atTop,∀P D,SP P D n C->DG.Gn P->False:=by
 obtain⟨k,a⟩:=TW C (by unfold i1;positivity:0< i1);obtain⟨m,hm,s⟩:=RK.law c;obtain⟨K,z⟩:=Hb c (by decide:0<1);let L:=1000000000000+4000000000*(C+1)+K;filter_upwards[s (m*24*1000000),eventually_gt_atTop 6,Tt.eventually (Fg k),z,Sign.Ld.eventually
  (Fg L)] with n W hn hl Z ht;intro P D p hg;obtain⟨V,E,f,b,A,B,hu⟩:=(a n hn P D p).PP hl p hg;obtain⟨T,H,r,X,hx,hs,O,M⟩:=W V E f b _ V A B hu;have o:L<=T:=ht.t H;unfold L at o;have hh:fb V n K:=Z V E f;rw[pM T (m*24)] at r;have w:K<=T/\1000000000000<=T/\4000000000*(C+1)<=T:=by clear*-o;omega
 have g:fb V n T:=λi h F u v=>(hh i h F u v).t (Nl _ w.1);refine LP (m:=m) f g w.2.1 w.2.2 H hm r ⟨X,hx,hs,O,?_⟩;intro Y G hy;have e:=M Y G (λx J y c=>by rw[RK.r6,mC 2,pM,<-Nat.cast_pow];have a:=hy x J y c;exact⟨a,by change ‖conj x-conj y‖<=_;rw[<-map_sub,RCLike.norm_conj];exact a⟩);rwa[show 2*(2*(m*24))=m*24*4 by ring,pM T (m*24)] at e
open SK
open EuclideanGeometry in
lemma spr:fL (λn:N0=>(Erdos98.h n:R0)/(n:R0)) FT FT:=tendsto_atTop.2 λa=>by let⟨C,c⟩:=eG a;filter_upwards[lj (Nc C),FE 0] with n H b;let⟨P,T,t,e⟩:∃P:F0 ℝ²,#P=n/\EG _/\Erdos98.h n=DD P:=let⟨P,T,t⟩:=Lnd.G6 n;Nat.sInf_mem (s:={k|∃Q:F0 ℝ²,#Q=n/\EG _/\k=DD Q}) ⟨_,P,T,t,rfl⟩;apply c.le.t;rw[e,ld (by bound)];by_contra! h;exact H _ _ ((let p:=T;let f:=b;let g:=t;let i:DD P<=C*n:=(by exact_mod_cast h.le);show SP (UY P) (Pln.spc P) n (C+1) by
 refine⟨⟨(FI _ c6.injective).t p,?_,?_⟩,?_,?_,?_⟩;·intro x y b;by_contra! H;exact b (sE.1 (KO g _ (Ff ..) H (conj y-conj x) (y-x) (x*conj x-y*conj y) λz Z=>by linear_combination (by rw[<-mS,<-mS,Cm,Cm,Cn,Cn,(Fm.1 Z).2]:(x-z)*(conj x-conj z)=(y-z)*(conj y-conj z))).2.1).s
 ·simp[UY,Pln.spc,distanceSet];exact λx X y Y=>(em (x=y)).imp (λf=>by grind) λf=>⟨x,y,⟨X,Y,f⟩,by rw[<-Dn,c6.dist_map]⟩
 ·exact λi D=>(fN.1 D).elim (·▸lR) λf=>let⟨_,_,e⟩:=Fi.1 f;e▸dist_nonneg
 ·rw[aM,oM];exact(cL _ _).t (Na i f)
 ·intro c i;rw[UY,filter_image];refine fl.t ?_;by_contra! f;let⟨T,t,S⟩:=eE f;exact g.2 _ (λ_ X=>(Fm.1 (t X)).1) (by aesop) ⟨c6.symm c,i,λx X=>by rw[<-c6.dist_map,Dn];simpa using(Fm.1 (t X)).2⟩)) (KO t)
end Lo
end
end NY
end
theorem OMA.solution : type_of% @Erdos98.erdos_98 :=NY.Lo.spr
