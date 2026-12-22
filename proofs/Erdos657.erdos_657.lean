import FormalConjectures.ErdosProblems.«657»
/-! # Erdős 657

Suppose a set with no isosceles triangle determines at most C n distances.
The predicate Dt includes zero in the list, increasing C by one. Counting
congruent quadruples bounds every subset A on a line or circle by
|A|^13 ≤ n^11 for large n (ke.j). Finite-scale growth excludes this
configuration (DF.s). The last lemma ke.x lets the constant tend to infinity.

The progression estimate follows [Kelley and Meka](https://arxiv.org/abs/2302.05537)
as developed by [Bloom and Sisask](https://arxiv.org/abs/2302.07211).
The incidence argument builds on work of Székely and
[Mathialagan](https://arxiv.org/abs/1912.01883).
-/
noncomputable section
section
variable{α β:Type*}{s:Finset α}{t:Finset β}{p:α->Prop}[DecidablePred p]{a:α}{z:α×β}
lemma YD:s.filter p⊆s:=Finset.filter_subset ..
lemma YE:(s.filter p).card<=s.card:=Finset.card_filter_le ..
lemma YG{w:Finset α}[DecidableEq α]:(s∪w).card<=s.card+w.card:=Finset.card_union_le ..
lemma YM{p q:Prop}(h:p)(z:p->q:=by intro x;simpa using x):q:=z h
lemma YQ{p q:Prop}(h:p)(z:p->q:=by intro x;grind):q:=z h
lemma YU{a b c:Nat}(u:0<c)(h:c*a<=c*b):a<=b:=Nat.le_of_mul_le_mul_left h u
lemma YV{a b c:Nat}(u:0<c)(h:a*c<=b*c):a<=b:=Nat.le_of_mul_le_mul_right h u
lemma YW{a b:Nat}(h:b≠0):a<=a^b:=Nat.le_self_pow h _
lemma YY{p q r s:Prop}(h:p)(k:q)(l:r)(z:p->q->r->s:=by intro;intro;intro;linarith):s:=z h k l
lemma ZA(h:a∈s.filter p):a∈s:=(Finset.mem_filter.mp h).1
lemma ZB(h:a∈s.filter p):p a:=(Finset.mem_filter.mp h).2
lemma ZD(h:a∈s)(l:p a):a∈s.filter p:=Finset.mem_filter.mpr ⟨h,l⟩
lemma ZE(h:z∈s×ˢ t):z.1∈s:=(Finset.mem_product.mp h).1
lemma ZH(h:z∈s×ˢ t):z.2∈t:=(Finset.mem_product.mp h).2
lemma ZL(h:z.1∈s)(l:z.2∈t):z∈s×ˢ t:=Finset.mem_product.mpr ⟨h,l⟩
lemma ZV{u:Finset α}[DecidableEq α](h:a∈s\u):a∈s:=(Finset.mem_sdiff.mp h).1
lemma Zk{u:Finset α}[DecidableEq α](h:a∈s\u):a∉u:=(Finset.mem_sdiff.mp h).2
end
lemma Zz{p q:Prop}(h:p)(g:p->q:=by intro;omega):q:=g h
lemma Qh{p q:Prop}(h:p)(g:p->q:=by intro a;exact_mod_cast a):q:=g h
lemma Yk{p q:Prop}(h:p)(g:p->q:=by intro;linarith):q:=g h
lemma Yz{p q r:Prop}(h:p)(l:q)(g:p->q->r:=by intro;intro;omega):r:=g h l
lemma YA{p q r:Prop}(h:p)(l:q)(g:p->q->r:=by intro;intro;linarith):r:=g h l
lemma XO{p:Prop}(h:p:=by omega):p:=h
lemma JR{p:Prop}(h:p:=by ring):p:=h
lemma XD{p:Prop}(h:p:=by decide):p:=h
lemma bP{p:Prop}(h:p:=by positivity):p:=h
lemma QG{p:Prop}(h:p:=by grind):p:=h
lemma ZS{p:Prop}(h:p:=by simp):p:=h
lemma hN{p:Prop}(h:p:=by norm_num):p:=h
lemma XL{p:Prop}(h:p:=by linarith):p:=h
lemma QA{p:Prop}(h:p:=by aesop):p:=h
lemma XB{p:Prop}(h:p:=by bound):p:=h
lemma XG{p:Prop}(h:p:=by gcongr):p:=h
lemma ZZ{a b c d:Nat}(u:b<=c)(x:a=b:=by ring)(y:c=d:=by ring):a<=d:=x.trans_le<|u.trans_eq y
lemma ZY{a b c d:Nat}(u:a<=b)(v:c<=d)(x:b=c:=by ring):a<=d:=(u.trans_eq x).trans v
lemma ZX{a b c:Nat}(u:b<=c)(x:a=b:=by ring):a<=c:=x.trans_le u
lemma ZW{a b c:Nat}(u:a<=b)(x:b=c:=by ring):a<=c:=u.trans_eq x
lemma ZU{a b c:Nat}(u:a<=b):c*a<=c*b:=Nat.mul_le_mul_left _ u
lemma ZT{a b c:Nat}(u:a<=b):a*c<=b*c:=Nat.mul_le_mul_right _ u
lemma ZQ{a b c:Nat}(u:a<=b):a^c<=b^c:=Nat.pow_le_pow_left u _
lemma ZK{A B:Type}[DecidableEq B]{s:Finset A}{f:A->B}{p:B->Prop}{b:B}(h:b∈s.image f)(k:∀a∈s,p<|f a):p b:=by obtain⟨a,u,rfl⟩:=Finset.mem_image.mp h;exact k a u
lemma ZJ{a b:Prop}(h:a)(k:b):a/\b:=⟨h,k⟩
lemma ZI{a b c:Prop}(h:a)(k:b)(l:c):a/\b/\c:=⟨h,k,l⟩
lemma ZG{A:Type}{p:A->Prop}(x:A)(h:p x):∃y,p y:=⟨x,h⟩
lemma jN{p:Prop}(h:p:=by nlinarith):p:=h
open Insert renaming insert->nI
open MulZeroClass renaming mul_zero->MZ,zero_mul->Mz
open _root_ renaming Finset->F0,Nat->N0,Complex->C0,Real->R0,Real->Q,Complex->O,Finset->N,Nat->R,DecidableEq->DE,AddCommGroup->AK,ThreeAPFree->hF,abs_norm_sub_norm_le->AW,DecidablePred->Dl,Fintype->iY,Fin->Ki,add_sub_add_left_eq_sub->AX,Set->SZ,abs_abs_sub_abs_le_abs_sub->Aj,inv_le_one_of_one_le₀->iw,exists_eq->xS,le_self_pow₀->lx,sq_sub_sq->qB,NeZero->eZ,max_choice->xH,eq_sub_iff_add_eq->eb,mul_nonpos_of_nonneg_of_nonpos->Mg,abs_neg->Ay,hasSum_geometric_of_lt_one->hO,hasSum_sum->hM,abs_sub_le->Jb,pow_lt_pow_right₀->pZ,div_le_one_of_le₀->Dh,funext->uX,neg_le_abs->gB,add_add_add_comm->Ka,sub_lt_sub_right->bH,reduceIte->RU,and_comm->jd,sq_le_sq->sj,sq_abs->Dq,add_neg_cancel->qc,add_dotProduct->BP,dotProduct_sub->Kb,lt_trans->LZ,div_self->Jv,abs_zero->Gz
open _root_ renaming mul_le_mul_of_nonneg_left->ll,mul_le_mul_of_nonneg_right->uO,le_trans->Lt,mul_assoc->Mu,congrArg->JA,pow_pos->Qw,pow_mul->wU,mul_comm->MO,pow_le_pow_left₀->wW,mul_left_cancel₀->uE,abs_of_nonneg->an,le_of_eq->Iq,norm_nonneg->nZ,smul_eq_mul->uQ,abs_nonneg->Xb,pow_succ'->Uw,abs_mul->aM,sub_ne_zero->uz,sq_nonneg->qg,ZMod->ZM,le_of_mul_le_mul_left->Zf,one_mul->OM,map_mul->au,mul_left_comm->Xu,pow_le_pow_right₀->wG,div_mul_cancel₀->vM,lt_of_not_ge->Yf,norm_mul->Nk,norm_sub_rev->Nv,mul_right_cancel₀->MG,add_le_add->aa,le_of_not_gt->og,mul_pow->uw,norm_sub_le_norm_sub_add_norm_sub->Yn,lt_of_lt_of_le->Xt,pow_add->Xw,mul_nonneg->Ye,abs_le->aL,mul_le_mul->Yl,abs_of_pos->Yo,pow_succ->Ww,mul_one->Yu,map_add->Yp,le_rfl->eF,nsmul_eq_mul->nK,starRingEnd_self_apply->JE,mul_ne_zero->uZ,mul_add->Za,le_mul_of_one_le_left->Ze,sub_eq_add_neg->qD,sub_eq_zero->qZ,le_abs_self->Yb,mul_sub->Zb,sub_nonneg->Zs,sub_sub_sub_cancel_right->Yh,div_le_iff₀->vF,map_sub->Zm,norm_sub_le->Zu,le_mul_of_one_le_right->jf,le_of_mul_le_mul_right->Xh,mul_le_of_le_one_right->mB,mul_eq_zero->qR,mul_div_cancel_right₀->vh,Disjoint->jt,mul_le_of_le_one_left->jo,one_le_pow₀->OW,abs_sub->js,le_div_iff₀->vf,abs_sub_comm->Zo,add_zero->dz,le_add_of_nonneg_right->Zd,mul_div_cancel₀->vC,le_total->ka,div_mul_eq_mul_div->DQ,le_of_not_ge->kg,mul_right_comm->ku,add_assoc->qo,add_mul->qm,congrFun->kr,le_max_right->xr,le_antisymm->Oy,le_max_left->xf,pow_ne_zero->wz,sq_sum_le_card_mul_sum_sq->qM,add_comm->zm,norm_sum_le->vu,pos_of_mul_pos_right->xg,sub_left_inj->uJ,add_right_cancel->va,norm_ne_zero_iff->zi,zero_add->za,forall_congr'->yo,if_neg->iW,if_pos->iZ,pow_one->yw,two_mul->jw,map_zero->zr,norm_div->Wv,sub_self->yu,map_ofNat->zN,pow_zero->wZ,add_left_cancel->zf,and_congr_right->xh,map_neg->zg,div_eq_mul_inv->vQ,lt_or_gt_of_ne->GY,norm_pos_iff->GQ,sub_zero->zR,abs_add_le->kb,div_le_one->vO,dotProduct->PU,abs_div->Zv,and_iff_right->JU,lt_trichotomy->Wy,sub_mul->sW,and_assoc->GW,lt_of_le_of_lt->ko,lt_of_le_of_ne->GX,sq_eq_sq_iff_eq_or_eq_neg->qQ,one_pow->OG,add_sub_add_right_eq_sub->Qq,mul_div_assoc->Vv,pow_le_one₀->xw,mul_mul_mul_comm->KQ,mul_pos_iff_of_pos_left->HY,norm_pow->zw,div_eq_iff->vI,le_refl->GJ,norm_eq_zero->Kz,div_eq_div_iff->qV,dotProduct_add->VP,map_smul->JH,sub_add_cancel->JJ,true_and->IV,zero_ne_one->ZO,dif_pos->DV,lt_irrefl->rR,map_one->JK,map_sum->mD,smul_smul->JM,abs_of_nonpos->JQ,mul_le_one₀->JW,pow_nonneg->JY,distinctDistances->VD,min_le_right->zh,mul_inv_cancel₀->GZ,one_smul->OU,sub_pos->KH,add_le_add_right->KK,one_le_mul_of_one_le_of_one_le->OO,map_natCast->zC,neg_ne_zero->gz,one_ne_zero->Oz,starRingEnd->KE,zero_lt_one->zT,Odd->OH,add_nonneg->ze,div_le_div_of_nonneg_right->vV,le_or_gt->OZ,not_lt->JX,neg_injective->gj,one_lt_pow₀->ON,zero_smul->zS,intermediate_value_Ioo->IL,mul_lt_mul_of_pos_left->MD,neg_neg->QW,le_add_of_nonneg_left->IY,and_iff_right_of_imp->QZ,iff_of_true->iz,inv_ne_zero->vZ,map_ne_zero->Vz,min_eq_left->kq,norm_add_le->KX,sq_eq_sq₀->qE,LinearIndependent->VL,if_true->UZ,inv_mul_cancel₀->Uj,inv_pos->Kk,map_pow->VB,neg_mul->gm,neg_sub->VE,one_div->QX,sub_neg->VG,norm_zero->Xz,dotProduct_comm->YP,dotProduct_smul->ZP,le_iff_lt_or_eq->zq,ZMod->q,le_trans->D,pow_pos->A
open Bool renaming false_eq_true->KB
open Classical renaming byContradiction->Uy,choose_spec->ZC
open Complex renaming normSq_eq_norm_sq->ox,norm_real->cr,abs_re_le_norm->Hx,norm_le_abs_re_add_abs_im->Jx,sub_im->Kx,sub_re->Nx,mul_conj->Ej,norm_conj->Gj,normSq_apply->Ky,abs_im_le_norm->Ox,ofReal_ne_zero->oZ,norm_natCast->oe,ofReal_injective->Jj,conj_ofReal->oJ,mul_im->XC,exp->CB,ofReal_one->CW,ofReal_sub->VC,mul_re->qx,conj_I->JI,ofReal_re->YC,exp_add->jC,ext->kC,conj_eq_iff_real->Oj,I_sq->KI,exp_nat_mul->yx,ofReal_inj->Kj,ofReal_pow->kR,I_ne_zero->UI,conj_im->Cq,conj_re->Cz,add_im->zx,add_re->QL
open Equiv renaming swap->EV,swap_apply_of_ne_of_ne->EW,sum_comp->qU
open Filter renaming eventually_ge_atTop->Fy,atTop->QT,eventually_gt_atTop->KT,eventually_atTop->VT,Tendsto->WT
open Fin renaming sum_univ_succ->Ov,ext->VH
open Finset renaming filter->f0,image->i0,biUnion->b0,erase->e0,offDiag->d0,Nonempty->n0,mem_filter->FN,card_le_card->fc,mem_product->fp,mem_image->JF,filter_subset->KF,mem_image_of_mem->QF,card_le_card_of_injOn->Fo,sum_le_sum->ft,filter_subset_filter->UF,mem_biUnion->DU,mem_union_right->FR,mul_sum->VF,mem_union_left->Vf,sum_card_fiberwise_eq_card_filter->fF,card_union_le->cu,mem_offDiag->KD,card_image_of_injOn->Fj,sum_congr->nN,card_filter_add_card_filter_not->cA,card_product->Fa,mem_range->FV,card_filter_le->XF,card_image_of_injective->Dj,card_image_le->Xd,sum_add_distrib->sS,disjoint_left->iJ,card_filter->FW,card_pos->FZ,sum_le_sum_of_subset->Xf,product_subset_product->fb,sum_const->Fq,image_subset_iff->Yg,card_insert_of_notMem->IM,mem_insert->Ym,card_biUnion_le->UL,sum_fiberwise_of_maps_to->Vw,mem_erase->Ys,sum_comm->YF,sdiff_subset->Yd,mem_insert_self->Yr,not_nonempty_iff_eq_empty->fy,card_sdiff_add_card_eq_card->Kq,exists_max_image->Qx,card_range->Yc,mem_insert_of_mem->Yt,expect_eq_sum_div_card->Kv,insert_subset->Zi,sum_le_sum_of_subset_of_nonneg->Zg,filter_true_of_mem->Yi,sum_product->Zc,sum_filter_add_sum_filter_not->Zr,mem_union->ZF,card_insert_le->je,mem_inter->jF,mem_sigma->Zt,inter_subset_left->jb,mem_singleton->jg,sum_mul->Zl,expect_le_expect->Vx,mem_sdiff->qF,expect_const->Wx,card_le_one->vi,expect_sub_distrib->Xx,image_mono->ja,subset_union_right->jh,eq_empty_of_forall_notMem->iQ,sum_sub_distrib->ji,insert_erase->xF,mem_powerset->Zw,offDiag_card->QD,card_union_of_disjoint->Hj,expect_add_distrib->Yx,card_erase_of_mem->zF,strongInductionOn->EO,card_sigma->xi,sum_filter->kF,exists_min_image->Ux,expect_congr->Zx,filter_mem_eq_inter->Oq,inter_subset_right->Zh,mul_expect->jx,card_univ->Yv,one_lt_card->qi,card_le_mul_card_image->fB,erase_subset->zb,induction_on->DW,inter_eq_left->Uq,card_le_card_sdiff_add_card->GB,mem_of_mem_erase->fJ,sum_mul_sq_le_sq_mul_sq->Xq,card_eq_sum_card_image->Vq,card_le_univ->QU,card_sdiff_of_subset->Iz,expect_comm->ux,inter_eq_right->Wq,sum_eq_zero->Jz,expect_le->vx,erase_ssubset->JV,card_empty->Vy,inter_comm->OY,univ->JZ,union_subset->DK,prod_mul_distrib->KU,sum_empty->Yy,sum_sdiff->HZ,image_image->JG,two_lt_card_iff->KZ,mem_Icc->QI,sum_div->xv,card_singleton->FJ,sum_boole->KV,empty_subset->Ae,notMem_empty->WM,image_id->UB,mem_univ->UE,two_lt_card->UH,filter_false_of_mem->EZ,expect_mul->UK,prod_const->UO,sum_insert->UV,subset_union_left->iB,image->K,filter->l,card_le_card->w,mul_sum->T,range->fC,exists_le_of_le_expect->nx,mem_add->CF,mem_sub->Ib,sum_image->Dg,expect_sum_comm->Ax,card_erase_add_one->Bo,card_le_mul_card_image_of_maps_to->Eg,sum_product'->Jo,subset_univ->Gv,le_expect->Rx,card_biUnion->BU,sum_ite_mem->Om,min'_mem->gF,erase_eq_of_notMem->Bq,mem_singleton_self->Kf,min'_le->ks,forall_mem_image->Kg,sum_range_succ->Rr,add_subset_add->uu,card_image_iff->Vr
open Finsupp renaming equivFunOnFinite->KO
open Fintype renaming card_fin->yf,card->yD,card_fun->yF,sum_equiv->yq,not_linearIndependent_iff->nY,card_coe->Xy,card_prod->Zy
open Function renaming Injective->uj,comp_def->OQ
open Int renaming lt_floor_add_one->IH,floor_le->IJ,card_Icc->IQ,cast_sub->IU
open Matrix renaming smul_apply->xm,mul_apply->xM,mul_smul->xL,smul_mul->KM,mul_assoc->VM,dotProduct_mulVec->rx,adjugate_fin_three_of->Mf,transpose_mul->xT,mulVec_mulVec->VV,mulVec->xV,isUnit_iff_isUnit_det->UD,det_smul->Mq
open Multiset renaming toFinset_card_le->QM,mem_toFinset->UM
open MvPolynomial renaming induction_on->vy,aeval->vY,funext->vX,eval->MY,eval_C->vP,monomial->Mj
open Nat renaming mul_le_mul_right->nA,mul_le_mul_left->NU,pow_le_pow_left->Nw,pow_le_pow_right->NW,le_of_mul_le_mul_left->NO,le_of_mul_le_mul_right->NN,mul_le_mul->NB,le_self_pow->NS,le_mul_of_pos_left->NI,cast_nonneg->NH,add_le_add->NJ,pow_le_pow_iff_left->NK,le_mul_of_pos_right->NQ,add_le_add_right->NZ,mul_pos->NX,add_le_add_left->Nj,pos_of_mul_pos_left->NY,lt_floor_add_one->Nz,lt_pow_succ_log_self->NV,cast_pow->Ny,le_div_iff_mul_le->JN,cast_ofNat->KN,zero_le->zl,floor_le->QN,succ_le_succ->XN,le_add_right->VN,log_mono_right->YN,cast_one->qe,lt_two_pow_self->Yw,div_lt_iff_lt_mul->Qv,eq_zero_or_pos->zo,pow_lt_pow_right->qw,lt_succ_of_le->ZN,le_add_left->qa,lt_succ_self->ju,mul_div_le->Uv,le_succ->Nc,mul_comm->xu,log->xo,pow_log_le_self->Zp,mod_add_div->Xv,pos_of_ne_zero->Nf,zero_lt_of_lt->zL,find_spec->yi,lt_mul_div_succ->qv,mul_lt_mul_of_pos_right->qf,sqrt_le'->qL,sqrt_pos->qP,succ_mul->aU,sub_le->EY,lt_of_mul_lt_mul_left->Ez,div_pos->jv,find->DZ,cast_add->Dz,eq_zero_of_le_zero->zz,log_lt_of_lt_pow->IX,find_min'->IZ,find_min->aF,le_of_lt_succ->GV,succ_pos->EU,div_le_self->Jk,lt_succ_iff->KA,mul_lt_mul_of_pos_left->KJ,cast_succ->KY,reduceSub->AS,cast_sub->OV,pow_pos->QE,pow_lt_pow_left->aw,add_sub_cancel->QQ,cast_injective->Qj,log_zero_right->gZ,lt_succ_sqrt'->Zq,succ_le_of_lt->QY,sqrt->aQ,cast_zero->Qz,card_Icc->YI,cast_mul->aC,cast_le->IW,log_pow->VK,odd_iff->VO
open Polynomial renaming eq_C_of_derivative_eq_zero->yN,eval_C->yM,derivative->yv,eq_zero_of_natDegree_lt_card_of_eval_eq_zero->zO,eval_mul->yL,natDegree_add_le_of_degree_le->yG,natDegree_mul_le->yO,derivative_mul->yV,card_roots'->yI,mem_roots->yA,eval_X->yX,derivative_mul->PV,derivative->yl,derivative_C_mul->yt,derivative_pow->yT,derivative_X->ya
open Prod renaming fst->QP,ext->Ix,snd->UP,swap->XP
open Real renaming norm_eq_abs->Jq,log->VR,pi_lt_four->WR,norm_of_nonneg->XR,sqrt_sq_eq_abs->Yq,log_le_sub_one_of_pos->rS,sqrt->gq,log_pow->YR,sq_sqrt->wq,log_div->gV,log_mul->ZR
open Set renaming InjOn->Ij,range->VS,Icc->XI,mem_biUnion->UU,Ioo->XS
open scoped Finset
open Finset Filter
open scoped Classical ComplexConjugate BigOperators Pointwise EuclideanGeometry Topology
private alias⟨Qk,QH⟩:=FN
private alias⟨QJ,QK⟩:=JF
private alias⟨QV,Xa⟩:=fp
private alias⟨Xj,Xk⟩:=DU
private alias⟨Xm,Xo⟩:=aL
private alias⟨Xr,XA⟩:=qF
private alias⟨XE,XH⟩:=FZ
private alias⟨XJ,XK⟩:=KD
private alias⟨XM,XQ⟩:=FV
private alias⟨XT,XU⟩:=iJ
private alias⟨XV,XW⟩:=uz
private alias⟨XX,XY⟩:=Zs
lemma XZ{a b c:N0}(h:a<=b):c*a<=c*b:=ZU h
lemma Zj{a b c:N0}(h:a<=b):a*c<=b*c:=ZT h
open _root_ renaming XO->F,JR->G,XD->B,bP->P,QG->E,ZS->L,Qk->W,XZ->S,Zj->v
private alias LE.le.t:=LE.le.trans
private alias Eq.s:=Eq.symm
private alias Eq.t:=Eq.trans
private alias LE.le.tq:=LE.le.trans_eq
private alias LT.lt.te:=LT.lt.trans_le
private alias LT.lt.ng:=LT.lt.not_ge
private alias Finset.eN:=Finset.eq_empty_or_nonempty
private alias LE.le.tl:=LE.le.trans_lt
private alias LT.lt.t:=LT.lt.trans
private alias Ne.s:=Ne.symm
private alias Or.rl:=Or.resolve_left
private alias Filter.Tendsto.e:=Filter.Tendsto.eventually
private alias Or.rr:=Or.resolve_right
private alias Equiv.j:=Equiv.injective
private alias Finset.mi:=Finset.exists_max_image
namespace Nr
namespace Dv
variable{G:Type*}[AK G][DE G]{A:N G}{α J:Type*}[DE α][DE J]
structure Wf(X:N G):Prop where
 Ed:∀a∈X,∀b∈X,∀c∈X,a+c=b+b->a=c
 d:∀y,#{x∈X|x+x=y}<=2
def Wf.ee(h:Wf A):∃B⊆A,#A<=2*#B/\hF (B:SZ G):=let⟨B,w,s,hi⟩:=(let f:=λx=>x+x;show∃B⊆A,#B=#(K f A)/\Ij f B by rcases A.eN with h|⟨a,j⟩;simp_all;let:Nonempty G:=⟨a⟩;let h:∀b∈K f A,∃x∈A,f x=b:=λ_ h=>QJ h;choose! g i H using h;exact⟨_,Yg.2 i,Fj<|λx X y Y e=>E,λx X y Y e=>QG⟩);⟨B,w,s.s▸Eg E 2 (λy _=>h.d y),λx X y Y z Z e=>have:=h.Ed _ E _ E _ E e;by subst z;exact hi X Y e⟩
end Dv
namespace Sw
section
variable{I:Type*}
structure En(I:Type*)where
 a:I->R
 b:I->R
namespace En
variable(d:En I)
def An i e:=d.a e<=i/\i<=d.b e
def U i e:=d.a e=i\/d.b e=i
def h i e:=d.a e<=i/\i<d.b e
def j(E:N I)n:=∀e∈E,d.a e<d.b e/\d.b e<n
def V(E:N I):=∀e∈E,∀f∈E,d.a e=d.a f->d.b e=d.b f->e=f
def t(E:N I)(F:R->I->Q):=∀i,∀e∈E,∀f∈E,d.An i e->d.An i f->e≠f->(F i e=F i f↔d.U i e/\d.U i f)
def lY E i:=l (d.h i) E
@[simp] lemma M{E}{i}{e}:e∈d.lY E i↔e∈E/\d.a e<=i/\i<d.b e:=FN
def Fi(F:R->I->Q)i e f:=F i e<F i f/\F (i+1) f<F (i+1) e
def n E F i:=let Z:=d.lY E i;{p∈(Z×ˢ Z)|Fi F i p.1 p.2}
def cS E F n:=∑i∈fC n,#(d.n E F i)
@[simp] lemma Mc{E}{F}{i}{e f}:(e,f)∈d.n E F i↔e∈d.lY E i/\f∈d.lY E i/\Fi F i e f:=by simp[n,FN,fp,GW]
def p E F:=∀i,∀e∈d.lY E i,∀f∈d.lY E i,¬Fi F i e f
def hE(F:R->I->Q)i e:=F i e+F (i+1) e
variable{d}{E:N I}{F:R->I->Q}{i n:R}{e f:I}
lemma j.sub{T}(h:d.j E n)(s:T⊆E):d.j T n:=λe H=>h e<|s H
lemma t.sub{T}(h:d.t E F)(s:T⊆E):d.t T F:=λj e H f a=>h j e (s H) f<|s a
def p.order(h:d.p E F)H a(l:hE F i e<=hE F i f):=(by unfold hE at l;exact⟨by by_contra! t;exact(h i f a e H) (ZJ t XL),by by_contra! t;exact(h i e H f a) (ZJ XL t)⟩:F i e<=F i f/\F (i+1) e<=F (i+1) f)
def Hi(S:d.V E)(D:d.t E F)(h:d.p E F):=(by intro e H f a q;by_contra b;let⟨c,g⟩:=h.order H a q.le;let⟨j,k⟩:=h.order a H q.ge;let⟨H,A,B⟩:=d.M.1 H;let⟨a,p,o⟩:=d.M.1 a;let l:=(D i e H f a (ZJ A B.le) (ZJ p o.le) b).1 QG;let m:=(D (i+1) e H f a (ZJ XO B) (ZJ XO o) b).1 QG;unfold U at l m;exact b<|S e H f a XO XO:Ij (hE F i) _)
end En
def nP(S:N I)(f:I->Q):={z∈(S×ˢ S)|f z.1<f z.2/\∀t∈S,f z.1<f t->f z.2<=f t}
def bD(a:I->R)S f:={z∈(nP S f)|a z.1=a z.2}
variable{S T:N I}{a:I->R}{f g h:I->Q}{w:Q}{x y:I}
@[simp] lemma mn:(x,y)∈nP S f↔x∈S/\y∈S/\f x<f y/\∀t∈S,f x<f t->f y<=f t:=by simp[nP,FN,fp,GW]
@[simp] lemma MB:(x,y)∈bD a S f↔(x,y)∈nP S f/\a x=a y:=FN
def mN(j:Ij f (↑S:SZ I)):#S<=#(nP S f)+1:=by rcases S.eN with h|h;simp[h];let⟨m,M,X⟩:=S.mi f h;exact(fc (by intro x c;by_cases d:x=m;exact E;let⟨y,Y,n⟩:=Ux _ f (⟨m,QH ⟨M,GX XB λe=>d<|j c M e⟩⟩:(n0 {t∈S|f x<f t}));let⟨Y,H⟩:=W Y;exact Vf _<|QK ⟨(x,y),mn.2 E,rfl⟩:S⊆K QP (nP S f)∪{m})).t (E)
def uo(j:Ij f (↑S:SZ I))p[Dl p](P:∀x∈S,∀y∈S,p x->¬p y->f x<f y):#{z∈(nP S f)|p z.1/\¬p z.2}<=1:=by rw[vi];rintro⟨x,y⟩X⟨u,v⟩c;let⟨o,Y,q,d⟩:=mn.1 (W X).1;let⟨U,s,n,V⟩:=mn.1<|ZA c;have:=j o U E;subst u;exact Ix rfl<|j Y s (E)
def PJ(b:∀x∈S,∀y∈S,g x<g y->f x<f y)(t:∀x∈S,∀y∈S,x≠y->g x=g y->g x=w)(c:∀x∈T,∀y∈T,h x<=h y->g x<=g y)(H:∀x,g x≠w->(x∈S↔x∈T))(p:(x,y)∈bD a S f)(W:g y<w\/w<g x):(x,y)∈bD a T h/\g x≠w:=let⟨q,A⟩:=MB.1 p;let⟨k,s,u,m⟩:=mn.1 q;let G:g x<g y:=E;let Y:=(H _<|by rcases W with r|r<;>linarith).1 s;⟨MB.2 ⟨mn.2 E,A⟩,(by rcases W with r|r<;>linarith)⟩
abbrev sf(i:Ij f (↑S:SZ I))(c:Ij h (↑T:SZ I))(e:∀x∈S,∀y∈S,f x<=f y->g x<=g y)j t(s:∀x∈S,∀y∈S,x≠y->a x=a y->g x=w->g y≠w)(A:∀x∈T,∀y∈T,g x=w->g y=w->a x=a y)o:=let F:=bD a T h;let J:=bD a S f;show#J+#{z∈T|g z=w}<=#F+3 by
 let U:={z∈J|g z.2<w\/w<g z.1};let V:=nP {z∈T|g z=w} h;let H:∀z∈U,z∈F/\g z.1≠w:=by rintro⟨x,y⟩Z;exact PJ E t j o (W Z).1 (W Z).2
 let b:∀z∈V,z∈F/\g z.1=w:=by exact λ⟨x,y⟩Z=>let l:=j;let⟨X,c,j,s⟩:=mn.1 Z;let⟨t,d⟩:=W X;let⟨Y,e⟩:=W c;⟨MB.2 ⟨mn.2 ⟨t,Y,j,λz Z i=>by by_contra! b;have:=l _ t _ Z i.le;have:=l _ Z _ Y b.le;exact b.ng<|s z (ZD Z XL) i⟩,A _ t _ Y d e⟩,d⟩
 let k:#U+#V<=#F:=by rw[<-Hj<|XU E];exact fc (E)
 let m:#J<=#U+2:=(let q:=i;let R:={z∈(nP S f)|g z.1<=w/\¬g z.2<=w};let i:=uo q (λx=>g x<w) E;let k:=uo q (λx=>g x<=w) E;(fc (by
  rintro⟨x,y⟩h;let⟨H,A⟩:=MB.1 h;grind[mn.1 H]:J⊆{z∈J|g z.2<w\/w<g z.1}∪(({z∈(nP S f)|g z.1<w/\¬g z.2<w})∪R))).t (E));let n:_<=#V+1:=mN<|c.mono (E);omega
end
namespace En
variable{j:Type*}(d:En j)
def g(E:N j)i:={e∈E|d.a e< i/\i<=d.b e}
def pl(F:R->j->Q)i:=hE F<|i-1
def pT E F i:=#(bD d.a (d.g E i)<|pl F i)
variable{d}{E:N j}{F:R->j->Q}{i:R}{e:j}
@[simp] lemma Ms:e∈d.g E i↔e∈E/\d.a e< i/\i<=d.b e:=FN
lemma lu:d.g E (i+1)=d.lY E i:=by ext e;simp
def pV S D h:=show Ij (pl F i) (↑(d.g E i))/\∀x∈d.g E i,∀y∈d.g E i,pl F i x<=pl F i y->F i x<=F i y by cases i with
 |zero=>
  let:d.g E 0=∅:=by ext;simp
  simp[this]|succ i=>rw[lu];exact⟨Hi S D h,λ_ X _ Y l=>(h.order X Y l).2⟩
end En
section
variable{J:Type*}
def jm(u v:J->Q)(x y:J):R:=if u x<u y/\v y<v x then 1 else 0
def r(S:N J)u v:=∑e∈S,∑f∈S,jm u v e f
variable{S:N J}{x y:J}{u v:J->Q}
def DM S(x y:J)(X:x∈S)(Y:y∈S)(h:x≠y)u v:let T:=e0 (e0 S x) y
 r S u v=r T u v+(∑e∈T,(jm u v x e+jm u v y e))+(∑e∈T,(jm u v e x+jm u v e y))+jm u v x y+jm u v y x:=let T:=e0 (e0 S x) y;by change r S u v=r T u v+(∑e∈T,_)+(∑e∈T,_)+_+_;rw[(by grind[xF]:S=nI x (nI y T))];simp[r,UV (by simp[h,show x∉T by simp[T]]:x∉nI y T),UV (by simp[T]:y∉T),sS,(by simp[jm]:jm u v x x=0),(by simp[jm]:jm u v y y=0)];omega
def wc X Y(l:u x<u y)(V:v y<v x):=(by
 let Q:=DM S x y X Y<|λe=>l.ne<|JA u e;rw[Q,Q u v];let T:=e0 (e0 S x) y;let g:=v∘EV x y;let c:r T u g=r T u v:=nN rfl<|by grind[jm,nN]
 let d:∑z∈T,(jm u g x z+jm u g y z)<=∑z∈T,(jm u v x z+jm u v y z):=ft<|by grind[jm]
 let f:∑z∈T,(jm u g z x+jm u g z y)<=∑z∈T,(jm u v z x+jm u v z y):=ft<|by grind[jm]
 let:jm u g x y+jm u g y x<jm u v x y+jm u v y x:=by simp[jm,(by simp[g]:g x=v y),(by simp[g]:g y=v x),l,V,l.not_gt,V.not_gt]
 exact XB:r S u (v∘EV x y)< r S u v)
lemma nV(S:N J)u v:r S v u=r S u v:=by rw[r,YF];exact nN rfl λi _=>nN rfl λj _=>by simp[jm,jd]
def IS(H:x∈S↔y∈S)u v:r S (u∘EV x y) (v∘EV x y)=r S u v:=by
 let Z:=EV x y;let p(e):Z e∈S↔e∈S:=by grind[EW]
 exact sum_equiv Z E<|λe _=>sum_equiv Z E<|λf _=>rfl
lemma En.k(d:En J)E F i:#(d.n E F i)=r (d.lY E i) (F i) (F<|i+1):=by rw[En.n,FW,Zc];unfold r jm Fi;nlinarith
end
namespace En
variable{I:Type*}{d:En I}{E:N I}{F:R->I->Q}{i n:R}{x y:I}
def tn(F:R->I->Q)x y(p:R->Prop)j:=if p j then F j∘EV x y else F j
lemma t.tn{p}(h:d.t E F)(X:x∈E)(Y:y∈E)(P:∀j,p j->(d.An j x↔d.An j y)/\(d.U j x↔d.U j y)):d.t E<|En.tn F x y p:=by intro j u H v V s S ne;by_cases J:p j;let Q:=EV x y;let A(e)(f:e∈E)(k:d.An j e):Q e∈E/\d.An j (Q e)/\(d.U j (Q e)↔d.U j e):=QG;let⟨a,b,c⟩:=A u H s;let⟨l,B,C⟩:=A v V S;simp[En.tn,iZ J,Function.comp_apply];rw[h j _ a _ l b B QG,c,C];simpa[En.tn,iW J]using h j u H v V s S ne
def Td(v:d.j E n)(X:x∈d.lY E i)(Y:y∈d.lY E i)(S:Fi F i x y)(p:R->Prop)(a:¬(p i↔p (i+1)))(P:∀j,j≠i->(p j↔p (j+1)))(m:∀j,j≠i->p j->(x∈d.lY E j↔y∈d.lY E j)):d.cS E (tn F x y p) n<d.cS E F n:=by
 have main:#(d.n E (tn F x y p) i)<#(d.n E F i):=by rw[k,k];by_cases h:p i;let Z:=F<|i+1;simp only[tn,iZ h,iW<|λc=>a<|iz h c];rw[nV _ Z,nV _ Z,Equiv.swap_comm x y];exact wc Y X S.2 S.1;simp only[tn,iW h,iZ<|by_contra λb=>a<|iff_of_false h b];exact wc X Y S.1 S.2
 apply sum_lt_sum _ ⟨i,by rw[M]at X;exact XQ<|X.2.2.t (v x X.1).2,main⟩;intro j _;by_cases q:j=i;exact q.s▸main.le;rw[k,k];by_cases h:p j;simp only[tn,iZ h,iZ<|(P j q).1 h];exact(IS (m j q h) _ _).le;simp only[tn,iW h,iW<|mt (P j q).2 h,GJ]
def z(d:En I)(E:N I)(F:R->I->Q):=∀i,∀x∈d.lY E i,∀y∈d.lY E i,Fi F i x y->d.a x≠d.a y/\d.b x≠d.b y
def X(d:En I)(E:N I)(V:N R):=∀x∈E,d.a x∈V/\d.b x∈V
variable{V:N R}
def Pa(v:d.j E n)(S:d.V E)(D:d.t E F)(h:d.p E F)(m:d.X E V):#E<=3*#V:=by
 have H(k:R):∑i∈fC k,#{x∈E|d.a x=i}<=d.pT E F k+3*#(f0 (·∈V)<|fC k):=by induction k with
  |zero=>simp|succ k j=>
   rw[Rr,range_add_one,filter_insert];by_cases K:k∈V;·rw[iZ K,IM L];have:=(let t:=k;show d.pT E F t+#{x∈E|d.a x=t}<=d.pT E F (t+1)+3 by let⟨N,o⟩:∃N,∀e∈E,d.An t e->(F t e=N↔d.U t e):=(by by_cases P:∃x∈E,d.An t x/\d.U t x;let⟨x,X,S,p⟩:=P;refine⟨F t x,λe H s=>?_⟩;by_cases h:e=x;subst e;exact iz rfl p;rw[D t e H x X s S h,and_iff_left p];let⟨N,o⟩:=(i0 (F t) E).exists_notMem;exact QA);let B(x)(X:x∈d.g E t):x∈E/\d.An t x/\(F t x=N↔d.b x=t):=let⟨X,l,u⟩:=Ms.1 X;⟨X,⟨l.le,u⟩,by rw[o x X ⟨l.le,u⟩];unfold U;omega⟩;let r(x)(X:x∈d.lY E t):x∈E/\(F t x=N↔d.a x=t):=let⟨X,l,u⟩:=M _|>.mp X;⟨X,by rw[o x X ⟨l,u.le⟩];unfold U;omega⟩;let J:=pV (i:=t) S D h;unfold pT;rw[lu,(by ext x;rw[FN,FN];exact⟨λ⟨c,A⟩=>let C:=(v x c).1;let X:=(d.M).2 QA;QG,λ⟨X,G⟩=>QG⟩:{x∈E|d.a x=t}={z∈(d.lY E t)|F t z=N}),show pl F (t+1)=hE F t by simp[pl]];exact sf J.1 (Hi S D h) J.2 (λ_ X _ Y l=>(h.order X Y l).1) (λx X y Y H c=>let⟨g,q,_⟩:=B x X;(o x g q).2 ((D t x g y (B y Y).1 q (B y Y).2.1 H).1 c).1) (λx X y Y H A Q f=>H<|S x (B x X).1 y (B y Y).1 A QG) (λx X y Y Q f=>QG) λx H=>⟨λX=>have:=mt (B x X).2.2.2 H;by simp[Ms] at X;rw[M];exact QG,λX=>have:=mt (r x X).2.2 H;by rw[M] at X;rw[Ms];exact QG⟩);omega
   rw[iW K];have f:∀x∈E,¬d.U k x:=λx X l=>K<|l.elim (λh=>h ▸ (m x X).1)<|λh=>h ▸ (m x X).2;rw[(iQ λx X=>f x (ZA X)<|.inl (W X).2),Vy];have:=(by
    let⟨_,o⟩:=pV (i:=k) S D h;let⟨N,Q⟩:∃N,∀x∈E,F k x<N:=by rcases E.eN with e|e;exact⟨0,by simp[e]⟩;let⟨z,_,Z⟩:=E.mi (F k) e;exact⟨F k z+1,QG⟩
    let e (z):z∈d.g E k↔z∈d.lY E k:=by rw[Ms,M];by_cases Z:z∈E;let a:=f z Z;unfold U at a;simp[Z,IV];constructor<;>intro l<;>constructor<;>omega;simp[Z]
    unfold pT;rw[lu,show pl F (k+1)=hE F k by simp[pl]];exact w λ⟨x,y⟩ p=>(PJ QG (λu H v V g q=>let⟨H,l,r⟩:=Ms.1 H;let⟨V,T,O⟩:=Ms.1 V;False.elim<|f u H ((D k u H v V ⟨l.le,r⟩ ⟨T.le,O⟩ g).1 q).1) (λ_ X _ Y l=>(h.order X Y l).1) (λz _=>e z) p<|.inl<|Q y<|(Ms.1<|(mn.1 (MB.1 p).1).2.1).1).1:d.pT E F k<=d.pT E F (k+1));omega
 have f:=iQ λx X=>(v x (Ms.1 X).1).2.ng (Ms.1 X).2.2;have z:=H n;rw[fF,Yi<|λx X=>XQ<|(v x X).1.t (v x X).2,(by simp[pT,f,bD,nP]:d.pT E F n=0),za] at z;exact z.t<|XZ<|w λ_ h=>ZB h
def o(b:d.j E n)(S:d.V E)(D:d.t E F)(m:d.X E V):#E<=3*#V+d.cS E F n:=let B:=b0 (fC n)<|λi=>K QP<|d.n E F i;let g:#B<=d.cS E F n:=UL.trans<|ft QG;let sub:E\B⊆E:=Yd;(w<|by
 grind[FR,Vf]).t<|YG.t<|NJ (Pa (b.sub sub) (λe H f a=>QA) (D.sub sub) (λi e H f a h=>let⟨H,l,r⟩:=(d.M).1 H;let⟨a,u,v⟩:=(d.M).1 a;Zk H<|Xk ⟨i,XQ<|r.t (b _<|ZV H).2,QK ⟨(e,f),by simp_all,rfl⟩⟩)<|λe H=>m e QG) g
end En
section
variable{Z J:Type*}[iY J][DE J]{k r:R}
lemma mK U(S:Z->N J)(g:Z->J->Ki k)(p:(J->Ki k)->Z->Prop)[∀c,Dl<|p c](P:∀c,∀e∈U,p c e↔∀j∈S e,c j=g e j)(H:∀e∈U,#(S e)=r):(∑c,#(f0 (p c) U))*k^r=#U*k^yD J:=let h(c):#(f0 (p c) U)=∑e∈U,if∀j∈S e,c j=g e j then 1 else 0:=by simp_all
 by simp_rw[h];rw[YF,Zl,<-uQ,<-Fq];apply nN rfl;intro e h;exact(H e h)▸(let a:=S e;let b:=g e;show(∑c:J->Ki k,if∀j∈a,c j=b j then 1 else 0)*k^#a=k^yD J by
  let f(i:J)(u:Ki k):=if i∈a->u=b i then(1:R)else 0;let h(c:J->Ki k):(if∀j∈a,c j=b j then 1 else 0)=∏j,f j (c j):=by rw[prod_boole];simp
  simp_rw[h];rw[<-Fintype.prod_sum f,(ZS:k^#a=∏i:J,if i∈a then k else 1),<-KU];calc
   _=∏l:J,k:=prod_congr rfl λi _=>by unfold f;by_cases d:i∈a<;>simp[d]
   _=_:=L)
def OT U(u:Z->J)(g:Z->Ki k):=by simpa using mK (r:=1) U (λe=>{u e}) (λe _=>g e) (λc e=>c (u e)=g e) L L
lemma TW U(u v:Z->J)(g f:Z->Ki k)(h:∀e∈U,u e≠v e):(∑c:J->Ki k,#{e∈U|c (u e)=g e/\c (v e)=f e})*k^2=#U*k^yD J:=by apply mK U (λe=>{u e,v e})<|λe j=>if j=u e then g e else f e;intro c e H;simp[(h e H).s];intro e H;simp[h e H]
lemma FU U(u v w z:Z->J)a(h:∀e∈U,u e≠v e/\u e≠w e/\u e≠z e/\v e≠w e/\v e≠z e/\w e≠z e):(∑c:J->Ki k,#{e∈U|c (u e)=a/\c (v e)=a/\c (w e)=a/\c (z e)=a})*k^4=#U*k^yD J:=by apply mK U (λe=>{u e,v e,w e,z e})<|λ_ _=>a;simp;simp_all
end
namespace En
variable{ι:Type*}{d:En ι}{E:N ι}{F:R->ι->Q}
section
variable{i n t:R}{V:N R}
def y(d:En ι)E t:=∀i j,#{x∈E|d.a x=i/\d.b x=j}<=t
lemma y.sub{T}(h:d.y E t)(s:T⊆E):d.y T t:=λi j=>(w XG).t<|h i j
def lE(n i:R):Ki<|n+1:=⟨min i n,XO⟩
lemma ln{i j}(H:i<n)(J:j<n)(e:i≠j):lE n i≠lE n j:=λh=>by grind[lE]
lemma cF p[Dl p]:d.n (l p E) F i={z∈(d.n E F i)|p z.1/\p z.2}:=by ext⟨x,y⟩;simp;tauto
def Wc(T:0<t)(w:d.y E t)(v:d.j E n)(D:d.t E F)(S:d.z E F)(M:d.X E V):t*#E<=3*t^2*#V+d.cS E F n:=by
 let⟨g,G⟩:∃c:ι->Ki t,∀e∈E,∀f∈E,d.a e=d.a f->d.b e=d.b f->c e=c f->e=f:=(by let B(i j):={x∈E|d.a x=i/\d.b x=j};let H(i j):∃c:ι->Ki t,Ij c _:=let h:=(Fintype.equivFin<|B i j).toEmbedding.trans<|Fin.castLEEmb (by simpa[B]using w i j);⟨λx=>if X:x∈B i j then h ⟨x,X⟩else⟨0,T⟩,λx X y Y q=>by dsimp only at q;rw[DV XO,DV XO]at q;grind[h.injective q]⟩;choose c l using H;exact⟨λx=>c (d.a x) (d.b x) x,QA⟩);let u:=λe=>lE n<|d.a e;let J:=n+1;let W:=λc:Ki J->Ki t=>{e∈E|c (u e)=g e};let H(c):#(W c)<=_:=by apply o (v.sub YD) _ (D.sub YD)<|λe j=>M e QG;intro e j f k l r;grind
 let L:=nA (t^2)<|ft (s:=JZ)<|λc _=>H c;rw[sS,qm,(by unfold cS W;rw[YF,Zl,Zl];apply nN rfl;intro i _;simp_rw[cF];rw[TW (d.n E F i) (λz=>u z.1) (λz=>u z.2) (λz=>g z.1) (λz=>g z.2) ?_,yf];exact λ⟨x,y⟩Z=>let⟨X,m,Y⟩:=(d.Mc).1 Z;let h:=v x ((d.M).1 X).1;let b:=v y ((d.M).1 m).1;ln (h.1.t h.2) (b.1.t b.2) (S i x X y m Y).1:(∑c,d.cS (W c) F n)*t^2=d.cS E F n*t^J),Fq,Yv,yF,yf,yf,uQ]at L;apply Xh _<|A T J;exact Lt (Iq<|by rw[pow_two t,<-Mu,(by simpa[W] using OT E u g:(∑c,#(W c))*t=_)];ring)<|ZW L
end
variable{n t k:R}
def CN W K(hw:d.y E t)g(J:d.t E F):=let R:=n+1;show t*#E*k^2<=3*t^2*n*k^3+d.cS E F n by
 let C:=g;let⟨N,M,S,O⟩:∃N,d.t E N/\d.z E N/\d.cS E N n<=d.cS E F n:=(by let h:∃k,∃N,d.t E N/\d.cS E N n=k:=QG;let⟨N,g,c⟩:=yi h;let H(J)(a:d.t E J):d.cS E N n<=d.cS E J n:=c.s▸IZ h QG;refine⟨N,g,?_,H F J⟩;intro i x X y b s;let e:=(d.M).1 X;let A:=(d.M).1 b;constructor;intro f;apply(Td C X b s (λj=>j<=i) L (by intros;omega) ?_).ng;apply H;apply g.tn e.1 A.1;grind[An,U];intro j q le;simp[e.1,A.1,IV];omega;intro B;apply(Td C X b s (λj=>i<j) L (by intros;omega) ?_).ng;apply H;apply g.tn e.1 A.1;grind[An,U];intro j q le;simp[e.1,A.1,IV];omega);let z:Ki k:=⟨0,K⟩;let u:=λe=>lE n<|d.a e;let v:=λe=>lE n<|d.b e;let A:=λc:Ki R->Ki k=>{e∈E|c (u e)=z/\c (v e)=z};let V:=λc:Ki R->Ki k=>{j∈(fC n)|c (lE n j)=z};let H (c):t*#(A c)<=3*t^2*#(V c)+d.cS (A c) N n:=by apply Wc W (hw.sub YD) (g.sub YD) (M.sub YD)<|let I:=filter_subset (λe=>c (u e)=z/\c (v e)=z) E;λi x X y Y=>S i x (UF _ I X) y<|UF _ I Y;intro e m;grind[g _<|ZA m]
 let h:(∑c,d.cS (A c) N n)*k^4=d.cS E N n*k^R:=by
  unfold cS A;rw[YF,Zl,Zl];apply nN rfl;intro i _;let Z (c:Ki R->Ki k):d.n {e∈E|c (u e)=z/\c (v e)=z} N i={p∈(d.n E N i)|c (u p.1)=z/\c (v p.1)=z/\c (u p.2)=z/\c (v p.2)=z}:=by simp[cF,GW]
  simp_rw[Z];rw[FU (d.n E N i) (λp=>u p.1) (λp=>v p.1)
   (λp=>u p.2) (λp=>v p.2) z ?_,yf];rintro⟨x,y⟩ Y;let⟨X,w,Y⟩:=(d.Mc).1 Y;let⟨B,D⟩:=S i x X y w Y;let X:=(d.M).1 X;let w:=(d.M).1 w;let⟨p,q⟩:=g x X.1;let⟨r,s⟩:=g y w.1;exact by grind[ln]
 let f:=let T (e)(m:e∈E):=let⟨l,r⟩:=g e m;ln (l.t r) r l.ne;by simpa[A] using TW E u v (λ_=>z) (λ_=>z) T
 let o:=by simpa[V] using OT (fC n) (lE n)<|λ_=>z
 let Q:=nA (k^4)<|ft (s:=JZ)<|λc _=>H c;rw[<-VF,sS,<-VF,qm,h] at Q;apply Xh _<|Qw K R;calc
  _=t*((∑c,#(A c))*k^2)*k^2:=f.s▸G
  _<=3*t^2*((∑c,#(V c))*k)*k^3+d.cS E N n*k^R:=ZZ Q
  _=_:=o.s▸G
  _<=_:=Zj<|Nj O _
end En
namespace AA
variable{J:Type*}
abbrev EG(J:Type*):=Σ _:J,R×R
def d:En<|EG J:=⟨λe=>e.2.1,λe=>e.2.2⟩
def ed(U:N J)(H:J->N R):=U.sigma λu=>nP (H u)<|λi:R=>(i:Q)
def M(H:J->N R)i u:=(∃x∈H u,x<=i)/\∃y∈H u,i<=y
def IG(H:J->N R)i u:=(∃x∈H u,x<=i)/\∃y∈H u,i<y
def nL H F i(u v:J):=IG H i u/\IG H i v/\En.Fi F i u v
def lf(F:R->J->Q)i(e:EG J):=F i e.1
variable{U:N J}{H:J->N R}{F:R->J->Q}{e f:EG J}{n i t k:R}
lemma md:e∈ed U H↔e.1∈U/\d.a e∈H e.1/\d.b e∈H e.1/\d.a e<d.b e/\∀z∈H e.1,d.a e<z->d.b e<=z:=by rcases e with⟨u,x,y⟩;simp[ed,d]
def vD(s:∀u∈U,∀i∈H u,i<n):d.j (ed U H) n:=λe h=>YQ<|md.1 h
lemma Ee(c:e.1=f.1)(h:d.a e=d.a f)(B:d.b e=d.b f):e=f:=QA
lemma sY(c:e∈ed U H)(g:f∈ed U H)(u:e.1=f.1)(hp:d.a e<d.b f)(q:d.a f<d.b e):e=f:=let⟨_,xa,B,_,x⟩:=md.1 c;let⟨_,A,Y,_,y⟩:=md.1 g;by grind[Ee,Oy]
lemma kc(a:e∈ed U H)(s:d.An i e):M H i e.1/\(i∈H e.1↔d.U i e):=by let⟨_,A,b,_,x⟩:=md.1 a;refine⟨(ZJ ⟨_,A,s.1⟩ ⟨_,b,s.2⟩),?_,?_⟩;intro c;rcases s.1.eq_or_lt with h|h;exact .inl h;exact .inr<|Oy XB s.2;rintro(rfl|rfl);exact A;exact b
def dG(h:∀i,∀u∈U,∀v∈U,M H i u->M H i v->u≠v->(F i u=F i v↔i∈H u/\i∈H v)):d.t (ed U H)<|lf F:=by
  intro i e c f g s S j;let X:=kc c s;let Y:=kc g S;by_cases q:e.1=f.1
  · let z:i∈H e.1:=by by_contra l;grind[En.U,En.An,sY]
    exact iz (JA (F i) q) E
  exact(h i _ (md.1 c).1 _ (md.1 g).1 X.1 Y.1 q).trans E
def gp h:=(let h:=d.M.1 h;let⟨u,a,b,_⟩:=md.1 h.1;⟨u,E,⟨_,b,h.2.2⟩⟩:e.1∈U/\IG H i e.1)
abbrev j h(a:f∈d.lY (ed U H) i)(u:e.1=f.1):=let h:=d.M.1 h;let L:=d.M.1 a;sY h.1 L.1 u XO<|L.2.1.tl h.2.2
def TT{s}(c:∀u∈U,∀v∈U,u≠v->#{i∈(fC n)|nL H F i u v}<=s):d.cS (ed U H) (lf F) n<=s*#U^2:=D (ft<|λi _=>(by
 exact Fo (λz=>(z.1.1,z.2.1)) (λ⟨e,f⟩h=>let⟨a,b,h⟩:=d.Mc.1 h;QH ⟨Xa ⟨(gp a).1,(gp b).1⟩,(gp a).2,(gp b).2,h⟩) λ⟨e,f⟩h⟨x,y⟩c q=>let a:=d.Mc.1 h;let⟨X,Y,_⟩:=d.Mc.1 c;Ix (j a.1 X E)<|j a.2.1 Y E:_<=#{z∈(U×ˢ U)|nL H F i z.1 z.2}))<|by simp_rw[FW];rw[YF];calc
 _<=∑Z∈U×ˢ U,s:=by apply ft;rintro⟨u,v⟩V;by_cases h:u=v;subst v;simp[nL,En.Fi];simpa only[FW]using c u (ZE V) v (ZH V) h
 _=_:=by simp[sq,MO]
def x{s}(T:0<t)(K:0<k)(S:∀u∈U,∀i∈H u,i<n)(w:∀i j,i<j->#{u∈U|i∈H u/\j∈H u}<=t)(h:∀i,∀u∈U,∀v∈U,M H i u->M H i v->u≠v->(F i u=F i v↔i∈H u/\i∈H v))(c:∀u∈U,∀v∈U,u≠v->#{i∈(fC n)|nL H F i u v}<=s):t*k^2*(∑u∈U,#(H u))<=t*k^2*#U+3*t^2*n*k^3+s*#U^2:=let p:=(by intro i j;by_cases h:i<j;exact D (Fo Sigma.fst (λe c=>let⟨g,rfl,rfl⟩:=W c;YQ<|md.1 g)<|λe c f l q=>by grind[Ee])<|w i j h;let m(e)(c:e∈ed U H):¬(d.a e=i/\d.b e=j):=λ⟨rfl,rfl⟩=>h (md.1 c).2.2.2.1;rw[EZ m,Vy];exact zl _);let a:=En.CN T K p (vD S)<|dG h;ZY ((XZ<|by rw[ed,xi,(L:#U=∑b∈U,(1:R)),<-sS];exact ft λu _=>mN L:_<=t*k^2*(#(ed U H)+#U)))<|(Zz<|TT c:t*k^2*#U+t*#(ed U H)*k^2<=_)
end AA
end Sw
namespace Sw
namespace Circle
abbrev Lb:=O×Q
def ps(u:Lb)z:=‖z-u.1‖=u.2
section
variable{u v:Lb}{x y z w:O}{B:N O}{U:N Lb}
lemma oD(h:ps u x):(x-u.1)*conj (x-u.1)=((u.2:O))^2:=by rw[Ej,ox,h];push_cast;rfl
def Jn(X:ps u x)(Y:ps u y)(k:ps v x)(K:ps v y)(h:x≠y):(u.1-v.1)*conj (x-u.1)=(conj u.1-conj v.1)*(y-u.1):=by grind[oD X,oD Y,oD k,oD K,XW h]
def tP{S}(n:u≠v)(b:∀x∈S,ps u x/\ps v x):#S<=2:=by by_contra! h;let⟨x,X,y,Y,z,Z,p,q,r⟩:=UH.1 h;let⟨X,k⟩:=b _ X;exact r<|uJ.1<|uE (XW<|λh=>(by grind[ps]:u.1≠v.1)<|by simpa using JA (conj) h)<|(Jn X (b _ Y).1 k (b _ Y).2 p).s.t<|Jn X (b _ Z).1 k (b _ Z).2 q
def MW u v:={z:O|u≠v/\ps u z/\ps v z}
def X(w z:O):=(w*z).re
def Y(w z:O):=(w*z).im
def GD w(U:N Lb)(B:N O):=∀u∈U,∀v∈U,u≠v->∀x∈B,∀z,ps u z->ps v z->X w z=X w x->z=x
lemma CT U(B:N O):∃w,w≠(0:O)/\Ij (X w) (↑B:SZ O)/\GD w U B:=let s:=U.finite_toSet.biUnion λu _=>U.finite_toSet.biUnion λv _=>(by by_contra i;let⟨s,H,h⟩:=Set.Infinite.exists_subset_card_eq i 3;let⟨x,X⟩:=XE (F:0<#s);have:=tP (H X).1<|λz Z=>(H Z).2;omega:(MW u v).Finite);let Q:=B∪s.toFinset;let⟨w,W,h⟩:∃w,w≠(0:O)/\Ij (X w) (↑Q):=(by let⟨t,T⟩:=(K (λp=>(p.1.re-p.2.re)/(p.1.im-p.2.im))<|Q×ˢ Q).exists_notMem;refine⟨⟨1,t⟩,λh=>by have:=JA Complex.re h;simp at this,?_⟩;intro x H y Y q;simp[X,qx,OM]at q;by_cases e:x.im=y.im;grind[kC];exact False.elim<|T<|QK ⟨(x,y),E,(vI<|XW e).2<|by dsimp;linarith⟩);let e(x)(H:x∈B):x∈Q:=E;⟨w,W,λx H y Y=>QA,λu a v V n x H z Z k q=>h (FR _<|s.mem_toFinset.2<|UU a<|UU V<|show z∈MW u v from(ZI n Z k)) E q⟩
lemma eU(h:Ij (X w) (↑B:SZ O)):∃p:R->O,(∀i<#B,p i∈B)/\B=K p (fC #B)/\∀i j,i<j->j<#B->X w (p i)<X w (p j):=by
 let S:=K (X w) B;let f:=S.orderEmbOfFin<|Fj h;let c(i:Ki #B):=QJ<|S.orderEmbOfFin_mem (Fj h) i;choose g G a using c;let p(i:R):=if d:i<#B then g ⟨i,d⟩else 0;let P(i)(d:i<#B):p i∈B:=by simpa[p,d]using G _
 let H(i)(d:i<#B):X w (p i)=_:=by simpa[p,d]using a _
 exact⟨p,P,Subset.antisymm (by intro z Z;let⟨i,d⟩:=(QA:X w z∈VS f);exact QK QA) E,λi j b J=>(H i F)▸(H j J)▸f.strictMono b⟩
end
def ds w(u:Lb)t:=(‖w‖*u.2)^2-(t-X w u.1)^2
def gH w(b:Bool)u t:=let Z:=gq<|ds w u t;Y w u.1+(if b then Z else-Z)
def a w b u z:=ps u z/\gH w b u (X w z)=Y w z
def c(w:O)(b:Bool)(u:Lb)(t:Q):O:=(⟨t,gH w b u t⟩:O)/w
section
variable{u v:Lb}{w x y z:O}{s t:Q}{b:Bool}
lemma dE w(u:Lb)z:(‖w‖*‖z-u.1‖)^2=(X w z-X w u.1)^2+(Y w z-Y w u.1)^2:=by rw[<-Nk,Zb,Complex.sq_norm,Ky];simp[X,Y,Nx,Kx,sq]
lemma i(h:ps u z):ds w u (X w z)=(Y w z-Y w u.1)^2:=by rw[ds,<-h,dE w u z];ring
def ME h w:=(by rcases ka (Y w u.1) (Y w z)with l|l;left;refine ZJ h ?_;grind[gH,i,Yq,an];right;refine ZJ h ?_;simp[gH,i h,Yq,JQ<|sub_nonpos.2 l]:a w true u z\/a w false u z)
def o(H:ps u x)(Y:ps u y)(l:X w x<=t)(r:t<=X w y):0<=ds w u t:=by let h:=(qg _).t<|Iq (i (w:=w) H).s;let k:=(qg _).t<|Iq (i (w:=w) Y).s;unfold ds at h k⊢;rcases ka t<|X w u.1with m|m;nlinarith[Ye (XY l)<|XY m];nlinarith[Ye (XY r)<|XY m]
def cG w b u:Continuous<|gH w b u:=by cases b<;>unfold gH ds<;>simp<;>fun_prop
lemma xy(h:w≠0):X w (c w b u t)=t/\Y w (c w b u t)=gH w b u t:=by grind[X,Y,c]
lemma On(h:w≠0)(r:0<=u.2)(d:0<=ds w u t):a w b u<|c w b u t:=let H:=xy (b:=b) (u:=u) (t:=t) h;⟨uE (zi.2 h)<|(qE XB XB).1<|by grind[ds,gH,dE],by rw[H.1,H.2]⟩
def oM W H V d D(h:gH w b u t=gH w b v t):=(⟨c w b u t,On W H d,(show c w b u t=c w b v t by rw[c,c,h])▸On W V D,(xy W).1⟩:∃z,a w b u z/\a w b v z/\X w z=t)
lemma root(h:s<=t)(p:gH w b u s<gH w b v s)(q:gH w b v t<gH w b u t):∃a,s<a/\a<t/\gH w b u a=gH w b v a:=let⟨a,⟨A,B⟩,Z⟩:=IL h ((cG w b u).sub<|cG w b v).continuousOn<|show(0:Q)∈XS _ _ from⟨VG.2 p,KH.2 q⟩;⟨a,A,B,qZ.1 Z⟩
end
open AA
structure Rw(B:N O)(U:N Lb)where
 w:O
 hw:w≠0
 Go:GD w U B
 p:R->O
 mb:∀i<#B,p i∈B
 ve:B=K p (fC #B)
 b:∀i j,i<j->j<#B->X w (p i)<X w (p j)
def HR B U:Nonempty<|Rw B U:=let⟨w,W,h,H⟩:=CT U B;let⟨p,P,c,o⟩:=eU h;⟨⟨w,W,H,p,P,c,o⟩⟩
namespace Rw
variable{B:N O}{U:N Lb}(r:Rw B U){b:Bool}{u v:Lb}{i j:R}
def Ht b u:={i∈(fC #B)|a r.w b u<|r.p i}
def Z i:=X r.w<|r.p i
def k b i u:=gH r.w b u<|r.Z i
lemma V:i∈r.Ht b u↔i<#B/\a r.w b u (r.p i):=by simp[Ht]
lemma mono(h:i<=j)(J:j<#B):r.Z i<=r.Z j:=by rcases h.eq_or_lt with rfl|e;exact eF;exact(r.b i j e J).le
lemma bound(h:M (r.Ht b) i u):i<#B/\0<=ds r.w u (r.Z i):=let⟨⟨x,X,l⟩,⟨y,Y,R⟩⟩:=h;let H:=r.V.1 Y;let a:=R.tl H.1;⟨a,o (r.V.1 X).2.1 H.2.1 (r.mono l a)<|r.mono R H.1⟩
def n(h:IG (r.Ht b) i u):i+1<#B/\∀t,r.Z i<t->t<r.Z (i+1)->0<=ds r.w u t:=let⟨⟨x,X,l⟩,⟨y,Y,R⟩⟩:=h;let Y:=r.V.1 Y;⟨F,λt T H=>o (r.V.1 X).2.1 Y.2.1 ((r.mono l F).t T.le)<|H.le.trans<|r.mono R Y.1⟩
lemma lU(H:∀u∈U,0<=u.2)(a:u∈U)(V:v∈U)(S:M (r.Ht b) i u)(g:M (r.Ht b) i v)(n:u≠v):r.k b i u=r.k b i v↔i∈r.Ht b u/\i∈r.Ht b v:=⟨λh=>let d:=r.bound S;let⟨z,Z,c,e⟩:=oM r.hw XB XB d.2 (r.bound g).2 h;have:=r.Go _ a _ V n _ (r.mb i d.1) z Z.1 c.1 e;by subst z;exact⟨r.V.2 E,r.V.2 E⟩,λ⟨h,k⟩=>(r.V.1 h).2.2.t (r.V.1 k).2.2.s⟩
def Cy(d:∀u∈U,0<=u.2)g V(ne:u≠v):=by let T:={i∈(fC #B)|nL (r.Ht b) (r.k b) i u v};let H(i)(x:i∈T):∃z,i+1<#B/\ps u z/\ps v z/\r.Z i<X r.w z/\X r.w z<r.Z (i+1):=let⟨_,S,k,p,q⟩:=W x;let D:=r.n S;let⟨t,l,j,e⟩:=root (r.mono F D.1) p q;let⟨z,n,o,c⟩:=oM r.hw (d _ g) (d _ V) (D.2 t l j) ((r.n k).2 t l j) e;⟨z,D.1,n.1,o.1,c.s▸l,c.s▸j⟩;choose! f a using H;let L(i)(x:i∈T)(j)(J:j∈T)(h:i<j):_<X r.w (f j):=(a i x).2.2.2.2.te (r.mono h E)|>.trans E;change#T<=2;rw[<-Fj (by intro i x j J Q;rcases Wy i j with l|m|l;exact E;exact m;exact E:Ij f _)];refine tP ne λz c=>?_;apply ZK c;exact λi x=>E
def y u:=(by
 let s:l (ps u) B⊆K r.p (r.Ht true u∪r.Ht false u):=by intro z Z;let⟨Z,e⟩:=W Z;rw[r.ve]at Z;obtain⟨i,H,rfl⟩:=QJ Z;refine QK ⟨i,?_,rfl⟩;rcases ME e r.w with h|h;exact Vf _<|QH E;exact FR _<|QH E
 exact(fc s).t<|Xd.trans YG:_<=_)
end Rw
end Circle
open Circle
def nG(A:N O)(D:N Q)x:={a∈A|‖x-a‖∈D}
def dg A D x:=#(nG A D x)
def Rd(D:N Q):=∀d∈D,0<=d
variable{A B:N O}{D:N Q}
lemma Ic A B D:(∑x∈B,dg A D x)=∑u∈A×ˢ D,#(l (ps u) B):=by simp only[dg,nG,FW,Zc,ps];rw[YF];apply nN rfl;intro a _;rw[YF];apply nN rfl;intro x _;simp[eq_comm]
end Sw
open Sw
section
namespace Sw
section
variable{Z J:Type*}
lemma SW S(T:_)(p:Z->J->Prop)[∀i j,Decidable<|p i j]:(∑i∈S,#(l (p i) T))=∑j∈T,#{i∈S|p i j}:=by simp only[FW];exact YF
lemma Ur S(f:Z->R){b}(h:∀i∈S,f i<=b):(∑i∈S,f i)<=#S*b:=by simpa using ft h
lemma lower S(f:Z->R){b}(h:∀i∈S,b<=f i):#S*b<=∑i∈S,f i:=by simpa using ft h
def WG F(X:Z->N O)z:=#{i∈F|z∈X i}
variable{F:N Z}{X:Z->N O}
lemma oa(F:N Z)X V:(∑z∈V,WG F X z)=∑i∈F,#(X i∩V):=by unfold WG;rw[SW V F _];exact nN rfl λi _=>by congr 1;ext z;simp[jd]
variable{U:N O}{n h r:R}
def Pe H(f:Z->R){b}(h:#F*b<=r*(∑i∈F,f i)):=(let⟨i,a,e⟩:=F.mi f H;⟨i,a,Zf (h.t<|(NU r<|Ur _ _ e).t<|Iq G) P⟩:∃i∈F,b<=r*f i)
abbrev pP(c:0<n)(f:Z->R)(B:∀i∈F,f i<=n)(h:#F*n<=r*(∑i∈F,f i)):=let G:={i∈F|n<=2*r*f i};let H:G⊆F:=YD;by rw[<-HZ H]at h;change#F<=2*r*#G;exact Xh (by linarith[h,(by rw[T];exact(Ur _ _ λi a=>let⟨a,e⟩:=Xr a;E).t<|v<|w Yd:2*r*(∑i∈F\G,f i)<=#F*n),(by rw[Mu _ #G];exact S<|Ur _ _ E:2*r*(∑i∈G,f i)<=2*r*#G*n)]) c
def ov(X:Z->N O)(z:Z×Z):=#(X z.1∩X z.2)
def pn(F:N Z)X n r:={z∈(F×ˢ F)|n<=r*ov X z}
abbrev pC H u(c:∀i∈F,#(X i)<=n)(S:∀i∈F,n<=r*#(X i∩U)):=let V:=2*(r^2*h);show#F^2<=V*#(pn F X n V)by rw[sq,<-Fa];apply pP H<|ov X;exact λp P=>(w jb).t E;apply Xh _ H;calc _=(#F*n)^2:=by rw[Fa];ring
 _<=_:=Nw (by rw[oa,T];exact lower _ _ S:_<=r*(∑z∈U,WG F X z)) 2
 _<=r^2*(h*n*(∑p∈F×ˢ F,ov X p)):=by rw[uw];exact XZ<|(by grind[qM]:_<=#U*(∑z∈U,(WG F X z)^2)).t<|NB u (by
  let e(z):(WG F X z)^2=#{p∈(F×ˢ F)|z∈X p.1∩X p.2}:=by rw[sq,WG,<-Fa];congr 1;ext p;simp;tauto
  simp_rw[e];rw[SW U (F×ˢ F) _];exact ft λp _=>w E)
 _=_:=G
abbrev RW f(p:#F^2<=r*#(pn F X n r)):=(by rw[pn,FW,Zc,sq]at p;simp only[FW];exact Pe f _ p:∃i∈F,#F<=r*#{j∈F|n<=r*#(X i∩X j)})
end
namespace Mt
abbrev MC:=O×O
def UN(g:MC):=‖g.1‖=1
def At(g:MC)x:=g.1*x+g.2
def ig g P:=K (At g) P
def SF(t:O):MC:=(1,t)
def tn(a c:O):MC:=(a,c-a*c)
def nv(g:MC):MC:=(g.1⁻¹,-g.1⁻¹*g.2)
def comp(g f:MC):MC:=(g.1*f.1,g.1*f.2+g.2)
def HT P g:=#(ig g P∩P)
section
variable{P A B:N O}{a b t x y:O}{f g:MC}
lemma UN.ne(h:UN g):g.1≠0:=zi.1<|(h)▸Oz
lemma UN.nv(h:UN g):UN<|Mt.nv g:=by simp_all[UN,Mt.nv]
lemma UN.comp(h:UN g)(k:UN f):UN<|Mt.comp g f:=by simp_all[UN,Mt.comp]
@[simp] lemma uS t:UN<|SF t:=by simp[UN,SF]
@[simp] lemma ah t x:At (SF t) x=x+t:=by simp[At,SF]
@[simp] lemma Ac g f x:At (comp g f) x=At g (At f x):=by unfold At comp;dsimp;ring
lemma uN(h:UN g)x:At (nv g) (At g x)=x:=by unfold At nv;dsimp;field_simp[h.ne];ring
lemma rO(h:UN g)x:At g (At (nv g) x)=x:=by unfold At nv;dsimp;field_simp[h.ne];ring
abbrev inj(h:UN g):=Function.LeftInverse.injective<|uN h
lemma pR(h:UN g)x y:‖At g x-At g y‖=‖x-y‖:=by simp[At,<-Zb,show‖g.1‖=1 from h]
def eo(e:x≠y)(p:At f x=At g x)(q:At f y=At g y):f=g:=by grind[At]
@[simp] lemma iC g f P:ig (comp g f) P=ig g (ig f P):=by unfold ig;rw[JG,(funext L:At _=At g∘At f)]
abbrev iR h P:=show ig g (ig (nv g) P)=P by unfold ig;rw[JG,(funext<|rO h:At g∘At (nv g)=id),UB]
lemma ic(h:UN g)P:#(ig g P)=#P:=Dj _<|inj h
abbrev iI h A B:=(by rw[<-ic h<|A∩B];unfold ig;rw[image_inter _ _<|inj h]:#(ig g A∩ig g B)=#(A∩B))
lemma Hq(h:UN g)P:HT P g=#{x∈P|At g x∈P}:=by rw[HT,<-ic h<|l _ P];congr 1;unfold ig;aesop
variable{n r:R}
def sH P n r:={t∈(K (λp=>p.1-p.2)<|P×ˢ P)|n<=r*HT P (SF t)}
def Mm(d:0<n):t∈sH P n r↔n<=r*HT P (SF t):=⟨λh=>(W h).2,λh=>QH<|ZJ (let H:=NY<|d.te h;by rw[Hq L]at H;let⟨z,Z⟩:=XE H;let⟨Z,p⟩:=W Z;exact QK ⟨(At (SF t) z,z),E,L⟩) h⟩
def sh P t:=ig (SF t) P
lemma Os P a b:#(sh P a∩sh P b)=HT P (SF<|a-b):=by rw[sh,sh,<-iI<|uS<|-b,<-iC,<-iC,(by simp[comp,SF,qD]:comp _ (SF a)=SF (a-b)),(by simp[comp,SF]:comp _ (SF b)=SF 0),(by grind[ig,At,SF]:ig (SF 0) P=P)];rfl
end
section
variable{j J:Type*}
abbrev cB{S}{T:N J}[DE J]{k}(f:j->J)t(h:∀x∈T,#{i∈S|f i=x}<=k):=let e:=Ur _ _ h;by rwa[fF,Yi t]at e
variable{P:N O}{a c:O}{g:MC}{n r:R}
def rH P n r g:=UN g/\n<=r*HT P g
def CJ a c g:=tn a<|At g c
end
section
variable{P:N O}{a c:O}{f g:MC}
lemma nj P a c(h:‖a‖=1)g:#(ig (CJ a c g) P∩ig g (ig (tn a c) P))=HT P g:=by rw[<-iC,<-(λa c g=>(by simp[CJ,tn,comp,At,MO];ring:comp (CJ a c g) g=comp g (tn a c))),iC,iI<|by solve_by_elim,OY];rfl
abbrev qh h g P:=(by rw[HT,iC,<-iI h,iR h,OY]:HT P (comp (nv f) g)=_)
lemma oj(h:UN g):uj<|comp g:=λa b e=>let q(x:O):=inj h<|(Ac ..).s.t<|(JA (λf=>At f x) e).t L;eo ZO (q 0)<|q 1
end
section
open Circle
variable{n:R}
def lg n:=xo 2 n+1
end
abbrev PC:=O×O
abbrev TR:=PC×O
abbrev Qd:=TR×O
def tI(P:N O):=(d0 P)×ˢ P
def qd P:=tI P×ˢ P
def sD(g:MC)(s:PC):PC:=(At g s.1,At g s.2)
def sn(g:MC)(s:TR):TR:=(sD g s.1,At g s.2)
def sN(g:MC)(s:Qd):Qd:=(sn g s.1,At g s.2)
def Sq(s:PC):=‖s.1-s.2‖
def pX(s t:PC):MC:=let a:=(t.1-t.2)/(s.1-s.2)
 (a,t.1-a*s.1)
def MV(Q:N O)s:=K (pX s) {t∈Q.offDiag|Sq s=Sq t}
def fT Q(s:TR):={f∈(MV Q s.1)|At f s.2∈Q}
def fx Q(s:Qd):={f∈(fT Q s.1)|At f s.2∈Q}
section
variable{P Q:N O}{f g:MC}
section
variable{p q:PC}{s:TR}{z:Qd}
lemma SN f g s:sn (comp f g) s=sn f (sn g s):=by simp[sn,(λf g p=>show sD (comp f g) p=sD f (sD g p)by simp[sD])]
lemma SD f g s:sN (comp f g) s=sN f (sN g s):=by simp[sN,SN]
lemma uD(h:UN g)s:sn (nv g) (sn g s)=s:=by simp[sn,(λp=>(by simp[sD,uN h]:sD (nv g) (sD g p)=p)),uN h]
lemma Ud(h:UN g)s:sN (nv g) (sN g s)=s:=by simp[sN,uD h,uN h]
lemma pD(h:p.1≠p.2)q:sD (pX p q) p=q:=by unfold sD pX At;dsimp;ext1;ring;field_simp[XW h];ring
abbrev um h(e:sD f p=sD g p):=eo h (JA QP e)<|JA UP e
lemma pU(h:p.1≠p.2)(e:Sq p=Sq q):UN<|pX p q:=by unfold Sq at e;simp[UN,pX,<-e,zi.2<|XW h]
lemma Mv(h:p.1≠p.2):g∈MV Q p↔UN g/\sD g p∈(d0 Q):=by constructor;intro G;apply ZK G;intro q H;grind[pD,pU];exact λ⟨G,H⟩=>QK ⟨sD g p,ZD H<|(pR G ..).s,um h<|pD h _⟩
lemma mF(h:s.1.1≠s.1.2):g∈fT Q s↔UN g/\sn g s∈tI Q:=by rw[fT,FN,Mv h,tI,fp];exact GW
def mf h:=(by rw[fx,FN,mF h,qd,fp];exact GW:g∈fx Q z↔UN g/\sN g z∈qd Q)
lemma TN(h:s∈tI P):s.1.1≠s.1.2:=(XJ<|ZE h).2.2
def qn(h:z∈qd P):=TN<|ZE h
end
variable{k:R}{p:PC}{z:Qd}
def OL(P:N O):#(d0 P)<=#P^2:=by rw[sq,<-Fa];exact L
def ot(h:p∈(d0 P)):2<=#P:=let⟨x,y,z⟩:=XJ h;qi.2 E
def TI P:#(tI P)<=#P^3:=by rw[tI,Fa,Ww];exact v<|OL _
def ql P:#(qd P)<=#P^4:=by rw[qd,Fa,Ww];exact v<|TI _
def Bk P z:=b0 (K nv<|fx P z)<|λg=>ig g P
lemma Ii(h:UN f)(k:UN g)(e:nv f=nv g):f=g:=let a{f}(h:UN f):nv (nv f)=f:=(by ext1;simp[nv];simp[nv];field_simp[h.ne]);by rw[<-a h,<-a k,e]
end
section
variable{j:Type*}
def rp[DE j](S:N j)(G:j->N MC)(d:MC->j->j):=K (λt=>d t.2 t.1)<|S.sigma G
end
open Circle
variable{s:TR}
def Ei(s:TR):=(Sq s.1,‖s.2-s.1.1‖,‖s.2-s.1.2‖)
end Mt
namespace PI
open EuclideanGeometry AffineSubspace Mt
abbrev Ch:=ℝ²≃ᵢ ℂ
variable{P:N ℝ²}{x y:ℝ²}
lemma V(e:Ch)x y:‖e x-e y‖=dist x y:=(dist_eq_norm (e x)<|e y).s.t<|e.dist_eq x y
def et(P:N ℝ²):=nI 0<|distanceSet P
end PI
end Sw
namespace Dv
open Sw.PI
variable{G:Type*}[AK G][DE G]{P:N O}{D:N Q}{c x y:O}{n C:R}
def Pp(P:N O):=∀c∈P,∀x∈P,∀y∈P,‖x-c‖=‖y-c‖->x=y
def Pp.pI(h:Pp P)(d:c∈P)t:#{y∈P|‖y-c‖=t}<=1:=vi.2 QA
structure Dt(P:N O)(D:N Q)(n C:R):Prop where
 iE:#P=n
 cQ:∀x∈P,∀y∈P,‖x-y‖∈D
 pos:Rd D
 ma:#D<=C*n
 d:Pp P
def b{X}(e:Ch)(u:0<n)(o:#X=n)(H:(X:SZ ℝ²).IsIsoscelesFree)(j:VD X<=C*n):Dt (K e X) (PI.et X) n<|C+1:=by refine⟨(Dj _ e.injective).t o,?_,?_,?_,?_⟩;intro x l y Y;apply ZK l;intro x f;apply ZK Y;intro y g;rw[V];by_cases h:x=y;simp[PI.et,h];exact Ym.2<|.inr<|QK QA;intro d j;rcases Ym.1 j with rfl|h;exact eF;exact ZK h λ_ _=>dist_nonneg;rw[qm,OM];exact(je _ _).t XB;intro c p x l y Y h;obtain⟨x,f,rfl⟩:=QJ l;obtain⟨y,g,rfl⟩:=QJ Y;obtain⟨c,i,rfl⟩:=QJ p;rw[V,V,dist_comm y]at h;apply JA e;by_cases k:x=c;subst x;exact dist_eq_zero.1 ((dist_self c).s.t h).s;by_cases m:c=y;simp_all[dist_self];by_contra q;exact H f i g k m q<|.inl h
end Dv
open scoped Real
namespace Cr
namespace Wt
variable{X κ:Type*}{S:N X}{A:N κ}{F:X->X->O}{f g:X->O}{B:Q}{b x y:Q}{z:O}{k n m L K M r q:R}{P:N O}
def ma(S:N X)(f:X->O):=∀i∈S,‖f i‖<=1
def Ts S(F:X->X->O)B:=∀u v:X->O,ma S u->ma S v->‖∑i∈S,∑j∈S,u i*v j*F i j‖<=B
def Ve(h:ma S f)(c:ma S g)k:ma S<|λi=>f i*g i^k:=λi H=>by rw[Nk,zw];exact XB
def Ts.swap(h:Ts S F B):Ts S (λi j=>F j i) B:=λu v c V=>by rw[YF];grind[h v u V c]
variable{c:X->κ}{ψ:κ->κ->O}
lemma eX(f:κ->X->O)A S:((∑t∈A,‖∑j∈S,f t j‖^2:Q):O)=∑i∈S,∑j∈S,∑t∈A,f t i*conj (f t j):=by rw[Complex.ofReal_sum];simp_rw[<-ox,<-Ej,mD,Zl,T];rw[YF];exact nN rfl λ_ _=>YF
def Cp[DE κ]S(c:X->κ)M:=∀t,#{i∈S|c i=t}<=M
def mY[DE κ](d:Cp S c M)(H:∀i∈S,c i∈A)(u:κ->Q)(e:∀t,0<=u t):(∑i∈S,u (c i))<=M*∑t∈A,u t:=by rw[<-Vw H,T];exact ft λt _=>by rw[(nN rfl E:(∑i∈l _ S,u (c i))=(∑_i∈l _ S,u t)),Fq,nK];exact uO (by exact_mod_cast d t)<|e t
def OR A(ψ:κ->κ->O)(K:R):=∀x∈A,∀y∈A,(∑t∈A,ψ t x*conj (ψ t y))=if x=y then(K:O)^2 else 0
def Pv[DE κ](e:Cp S c M)(H:∀i∈S,c i∈A)(o:OR A ψ K)(d:ma S g):(∑t∈A,‖∑j∈S,g j*ψ t (c j)‖^2)<=(#S:Q)*(M*K^2):=by
 let l(i)(p:i∈S)(j)(J:j∈S):‖∑t∈A,g i*ψ t (c i)*conj _‖<=if c j=c i then(K:Q)^2 else 0:=by rw[(by rw[T];exact nN rfl λt _=>by rw[au];ring:(∑t∈A,g i*ψ t (c i)*conj (g j*ψ t (c j)))=(g i*conj (g j))*(∑t∈A,ψ t (c i)*conj (ψ t<|c j))),o _ E _ E];by_cases h:c j=c i;simp[h,UZ,Nk,zw,oe,Gj];exact jo ZS XB;simp[h,Ne.symm h]
 rw[<-XR (bP:0<=∑t∈A,‖∑j∈S,g j*ψ t (c j)‖^2),<-cr,eX _];refine(vu ..).t ?_;rw[<-nK,<-Fq];refine ft λi p=>(vu ..).t<|(ft<|l i p).t ?_;rw[<-kF,Fq,nK];exact uO (by exact_mod_cast XB) ZS
abbrev Tq[DE κ](e:Cp S c M)(h:∀i∈S,c i∈A)(o:OR A ψ K):=show Ts S _ ((#S:Q)*M*K)by intro u v p V;let w(t:κ):=∑j∈S,v j*ψ t (c j);apply((vu ..).t<|ft λi d=>by simp only[Mu,<-T,Nk];exact XB:‖∑i∈S,∑j∈S,u i*v j*ψ (c i) (c j)‖<=∑i∈S,1*‖w<|c i‖).t;apply le_of_sq_le_sq _ bP;refine(Xq S ..).t ?_;simp;exact(ll ((mY e h _ ZS).t<|ll (Pv e h o V) bP) bP).tq G
def root(K:R):=CB<|2*(π:O)*Complex.I/K
def tx K(u v:R×R):=(root K^v.1)^u.1*(root K^v.2)^u.2
def FM K:=fC K×ˢ fC K
lemma oO(l:m<K)(H:n<K):(∑i∈fC K,((root K^m)^i)*conj ((root K^n)^i))=if m=n then(K:O)else 0:=by
 let p:=Complex.isPrimitiveRoot_exp K XO;let j(x:R):root K^x*conj _=1:=by rw[Ej,ox,zw,(λK=>(by rw[root,(by push_cast;ring:2*(π:O)*Complex.I/K=(((2*π/K:Q):O))*Complex.I)];exact Complex.norm_exp_ofReal_mul_I _:‖root K‖=1))];simp
 simp_rw[VB _ (_^_) _,<-uw];by_cases e:m=n;subst n;rw[j];simp;rw[iW e];apply MG<|XW (λh=>e<|p.pow_inj l H<|MG E<|h.t (j n).s:root K^m*conj _≠1);rw[geom_sum_mul,Mz,uw,<-VB,<-wU,<-wU,xu m K,xu n K,wU,wU];let d:root K^K=1:=p.pow_eq_one;simp[d]
def Oh K:OR (FM K) (tx K) K:=by
 rintro⟨a,b⟩u⟨c,d⟩v;simp[FM,fp,FV]at u v;let Z:=root K;let e(i j:R):tx K (i,j) (a,b)*conj (tx K (i,j) (c,d))=(Z^a)^i*conj ((Z^c)^i)*((Z^b)^j*conj ((Z^d)^j)):=by simp[tx,au];ring
 rw[FM,Zc];simp_rw[e,<-T,<-Zl];rw[oO u.1 v.1,oO u.2 v.2];split_ifs<;>simp_all[sq]
variable{u v:X->Q}
def U(x:Q):=CB<|(x:O)*Complex.I
@[simp] lemma ta x y:U (x+y)=U x*U y:=by rw[U,Complex.ofReal_add,qm,jC];rfl
@[simp] lemma To x:‖U x‖=1:=Complex.norm_exp_ofReal_mul_I _
lemma tE x:conj (U x)=U (-x):=by simp[U,<-Complex.exp_conj]
def wv(k:R)x y:=U<|π/(32*k)*x*y
lemma wI(k x y:R):wv k (x:Q) (y:Q)=(root (64*k)^y)^x:=by rw[wv,U,root,<-yx,<-yx];congr 1;push_cast;ring
def IB(S:N X)(k:R)(u:X->Q):=∀i∈S,0<=u i/\u i<=2*k
def IB.d(h:IB S k u):IB S k<|λi=>(⌊u i⌋₊:Q):=λ_ H=>⟨NH _,(QN (h _ H).1).t (h _ H).2⟩
def Ts.LF(p:0<k)(o:IB S k u)(V:IB S k v)(t:Ts S (λi j=>F i j*wv k ⌊u i⌋₊ (v j)) B):Ts S (λi j=>F i j*wv k (u i) (v j))<|2*B:=by
 let z:=((π/16:Q):O)*Complex.I;let f(i):=((u i-⌊u i⌋₊:Q):O);let g(j):=((v j/(2*k):Q):O);let h:ma S f:=λi hi=>by simp only[f,cr,Jq,an<|XY<|QN (o i hi).1];linarith[Nz<|u i]
 let d:ma S g:=λi hi=>let⟨s,l⟩:=V i hi;by simp only[g,cr,Jq,an (bP:0<=v i/(2*k))];exact XB
 let e(i j):F i j*wv k (u i) (v j)=F i j*wv k ⌊u i⌋₊ (v j)*CB (z*f i*g j):=by rw[wv,wv,U,U,Mu<|F i j,<-jC];congr 2;unfold f g z;push_cast;field_simp;ring
 simp_rw[e];exact(let a:=λi j=>F i j*wv k (↑⌊u i⌋₊) (v j);let b:=t;by
  intro u v w V;let t(i j:X)(k:R):=(u i*v j*a i j)*((z*f i*g j)^k/(k.factorial:O));apply(hM λi _=>hM λj _=>by simpa only[t,Mu,Complex.exp_eq_exp_ℂ]using(NormedSpace.expSeries_div_hasSum_exp<|z*f i*g j).mul_left<|u i*v j*a i j:HasSum (λk=>∑i∈S,∑j∈S,t i j k)<|∑i∈S,∑j∈S,u i*v j*(a i j*CB (z*f i*g j))).norm_le_of_bounded (have e:=(hO (r:=1/2) hN hN).mul_right B;by norm_num at e;exact e);intro k;rw[show(∑i∈S,∑j∈S,t i j k)=(z^k/(k.factorial:O))*(∑i∈S,∑j∈S,(u i*f i^k)*(v j*g j^k)*a i j) by simp[T];exact nN rfl λi _=>nN rfl λj _=>G,Nk,Wv,zw,oe];exact Yl ((div_le_self bP<|by exact_mod_cast(Nat.factorial_pos k)).t<|wW bP (by simp only[z,Nk,Complex.norm_I,Yu,cr,Jq,Yo (bP:0<π/16)];exact Yk WR) k) (b _ _ (Ve w h k)<|Ve V d k) bP bP)
def Ts.lf(e:0<k)(d:IB S k u)(t:Ts S (λi j=>F i j*wv k ⌊u i⌋₊ ⌊u j⌋₊) B):Ts S (λi j=>F i j*wv k (u i) (u j))<|2*(2*B):=λa b o H=>by rw[YF];refine D (Iq ?_)<|(LF e d d<|by simp[wv,ku _ _<|u _];exact(LF e d d.d t).swap) b a H o;grind[wv]
def Lc(d:R)(u v:X->Q)i:=(⌊u i⌋₊,⌊v i⌋₊)
abbrev Ql(o:0<k)p V(s:Cp S (Lc k u v) M):=let Z:=1024*(#S:Q)*M*k;(let l(w:X->Q)(h:IB S k w)(i)(H:i∈S):⌊w i⌋₊<64*k:=let J:=by let e:(⌊w i⌋₊:Q)<=_:=(h.d i H).2;exact_mod_cast e
 XO;let D:=Tq s (λi H=>ZL (XQ<|l u p _ H)<|XQ<|l v V _ H)<|Oh<|64*k;let h:=Ts.lf o V (F:=λi j=>wv k (u i)<|u j) (by simp_rw[MO<|wv k (u _) _];exact(Ts.lf o p<|by simp_rw[MO _,wI];exact D));by rwa[show Z=2*(2*(2*(2*((#S:Q)*M*((64*k:R):Q)))))by push_cast;ring]:Ts S _ Z)
def eS(k:R)(p:O):=(k:Q)*(1+p.re)
def nr(k:R)(p:O):=(k:Q)*(1+p.im)
def square k:=Lc k (eS k)<|nr k
def dk(P:N O):=∀p∈P,‖p‖<=1
lemma eO(p:dk P)k:IB P k<|eS k:=by intro z h;let⟨l,d⟩:=Xm<|(Hx z).t<|p z h;rw[eS];constructor<;>nlinarith[NH (α:=Q) k]
def nO(p:dk P)k:IB P k<|nr k:=by intro z h;let⟨l,d⟩:=Xm<|(Ox z).t<|p z h;rw[nr];constructor<;>nlinarith[NH (α:=Q) k]
def Ph(p q:O):=-(π/64)*‖p-q‖^2
def CY k p:=U<|-(π/(64*k))*(eS k p^2+nr k p^2)
def gM S A(f:X->κ->O):=∑p∈S×ˢ S,‖∑j∈A,f p.1 j*conj (f p.2 j)‖^2
def oE S(u:X->Q)(k:R):=‖∑i∈S,U (k*u i)‖^2
def BO S(u:X->Q)(k l:R):‖∑i∈S,U (k*u i)*conj (U<|l*u i)‖^2=‖∑i∈S,U (l*u i)*conj (U<|k*u i)‖^2:=by rw[<-Gj _,mD];simp[au,MO<|conj _]
lemma nR(h:r*|x-y|<=1):(r:Q)^2<=4*‖∑j∈fC r,U (j*x)*conj (U<|j*y)‖^2:=by
 let f(j:R):=U (j*x)*conj (U<|j*y);let l(j)(J:j∈fC r):1/2<=(f j).re:=by rw[(by rw[qD,ta,<-tE]:f j=U ((j:Q)*x-j*y)),U,Complex.exp_ofReal_mul_I_re];exact D (by grind[sj.2<|(by rw[<-Zb,aM,an<|NH _];exact D (uO (by exact_mod_cast(XM J).le)<|Xb _) h:|(j:Q)*x-j*y|<=1).t<|Yb _]) Real.one_sub_sq_div_two_le_cos
 let e:=(ft l).t<|(Complex.re_sum ..).ge.t<|Complex.re_le_norm _;rw[Fq,Yc,nK]at e;nlinarith
def ld(S:N X)(b:X->R):={z∈(S×ˢ S)|b z.1=b z.2}
def cy b(u:X->Q)(l:0<r)(h:∀i∈S,∀j∈S,b i=b j->r*|u i-u j|<=1):(#(ld S b):Q)*r<=8*(∑k∈fC r,oE S u k):=by
 let o(i:X)(j:R):=U<|j*u i;let t(p:X×X):=‖∑j∈fC r,o p.1 j*conj (o p.2 j)‖^2;let e:(#(ld S b):Q)*r^2<=4*gM S (fC r) o:=by rw[<-nK,<-Fq];exact D (D (ft λz Z=>let⟨Z,e⟩:=W Z;by grind[nR])<|Zg YD<|QA)<|Iq<|(T ..).s
 let d:gM S (fC r) (λi j=>U<|j*u i)<=2*r*(∑k∈fC r,oE S u k):=(by
  let f(z:R×R):=‖∑i∈S,U (z.1*u i)*conj (U<|z.2*u i)‖^2;let A:=fC r×ˢ fC r;let L:={z∈A|z.2<=z.1};let s:(∑z∈L,f z)<=r*(∑k∈fC r,oE S u k):=let p(z)(Z:z∈L):((z.1-z.2,z.2):R×R)∈A:=let⟨o,H⟩:=QV<|ZA Z;E;D (Iq<|by rw[Dg<|by rintro⟨i,j⟩C⟨k,l⟩t e;let h:=ZB C;let d:=ZB t;simp at e⊢;omega];exact nN rfl λz Z=>(by simp[oE,OV<|(W Z).2,qD,qm,gm,tE,<-ta]:‖∑i∈S,U (z.1*u i)*conj (U<|z.2*u i)‖^2=_))<|D (Zg
   (Yg.2 p)<|λ_ _ _=>qg _)<|Iq<|(by simp[A,Zc,Fq,<-T]:∑z∈A,oE S u z.1=_);rw[(λS A f=>(Jj<|by rw[gM,gM,eX _,eX _,<-Jo A A,<-Jo S S,YF];exact nN rfl λp _=>nN rfl λs _=>by simp;ring:gM S A f=gM A S (λj i=>f i j)))];change(∑z∈A,f z)<=_;rw[<-Zr A<|λz=>z.2<=z.1];linarith only[s,(by exact(show(∑z∈f0 (λz=>¬z.2<=z.1) A,f z)=∑z∈i0 XP _,f z by rw[Dg ZS];exact nN rfl λz _=>BO S u ..)▸Zg (Yg.2 λz Z=>QG) (λ_ _ _=>qg _):(∑z∈f0 (λz=>¬z.2<=z.1) A,f z)<=∑z∈L,f z)]);apply Xh _ (bP:0<(r:Q));exact YA e d
abbrev PC:=O×O
def LK(z:PC):=‖z.1-z.2‖
def lE(r:R)z:=⌊r*LK z⌋₊
def et P:=oE (P×ˢ P)<|λz=>Ph z.1 z.2
def fo(i:0<=x)(Y:0<=y)(h:⌊x⌋₊=⌊y⌋₊):|x-y|<=1:=by let e:=Nz x;let d:=QN i;rw[h]at e d;exact Xo ⟨Yk<|Nz y,Yk<|QN Y⟩
lemma bound(p:dk P){z:PC}(h:z∈P×ˢ P):LK z<=2:=(Zu ..).t<|(aa (p _<|ZE h)<|p _<|ZH h).tq hN
lemma Bi(H:dk P)(p:0<r):(#(ld (P×ˢ P)<|lE r):Q)*r<=8*(∑k∈fC r,et P k):=Wt.cy (lE r) _ p λi t j J h=>let d(z:PC):0<=LK z:=nZ _;let o:=fo XB XB h;by rw[<-Zb,aM,an bP]at o;change(r:Q)*|-(π/64)*LK i^2- -(π/64)*LK j^2|<=_;rw[<-Zb,qB,aM,Ay,Yo XB,aM,an XB];calc _=r*|LK i-LK j| *(π/64*(LK i+LK j)):=G
 _<=1*(4/64*(2+2)):=let s:=bound H t;let C:=bound H J;let e:=d i;let l:=d j;by gcongr;exact WR.le
 _<=1:=hN
variable{w:R->Q}{t:R}
def uy(j:∀i,0<=w i)(e:w 0<=B)(h:∀i<r,0< i->i*w i<=B)(l:r<=2^L):∑i∈fC r,w i<=(L+1:Q)*B:=by induction L generalizing r with
 |zero=>rw[wZ]at l;refine(Zg (range_mono l)<|λi _ _=>j i).t ?_;exact YM e
 |succ L G=>
  let d:=2^L;let a:=r-d;let Z:=min r d;let s:=G (r:=Z) E<|zh ..;let J:(∑i∈fC a,w (Z+i))<=B:=by let C:=(j _).t e;apply Zf _ (show(0:Q)<d by positivity);rw[T];exact D (ft (g:=λ_=>B) λi H=>let p:=XM H;by exact(uO (by exact_mod_cast XO)<|j _).t<|h (Z+i) XO XO)<|by rw[Fq,Yc,nK];exact uO (by exact_mod_cast(by rw[Ww]at l;omega)) C
  rw[<-show Z+a=r from(by omega),sum_range_add];push_cast;exact YA s J
lemma dc P:et P 0=(#P:Q)^4:=by simp[et,oE,U,sq,Fa];ring
def bO(p:dk P)(d:0<k)(h:Cp P (square k) M)e(s:#P<=n):=(by
 let j:(k:Q)^3*M^2<=(t:Q)^2*n^2:=Qh e;rw[et,oE,Zc];calc _<=_:=ll (wW bP (by simp_rw[(λp q=>(by unfold CY wv;rw[<-ta,<-ta,<-ta];congr 1;unfold Ph eS nr;rw[<-ox,Ky,Nx,Kx];field_simp;ring:U (k*Ph p q)=CY k p*CY k q*(wv k (eS k p) (eS k q)*wv k (nr k p) (nr k q))))];exact Ql d (eO p k) (nO p k) h _ _ (λ_ _=>(To _).le)<|λ_ _=>(To _).le) _) ZS
  _=1024^2*(#P:Q)^2*((k:Q)^3*M^2):=G
  _<=1024^2*(n:Q)^2*((t:Q)^2*n^2):=XG
  _=_:=G:k*et P k<=(1024:Q)^2*t^2*n^4)
def Pc P r t n:=∀k<r,0<k->∃M,Cp P (square k) M/\k^3*M^2<=t^2*n^2
def Hg H(s:_)(J:0<t)(D:Pc P r t n)p(o:r<=2^L):=let j:_<=8388608*(L+1:Q)*t^2*n^4:=((Bi H p).t<|ll (uy (λk=>qg _) (by
 rw[dc];exact(wW bP (Qh s) 4).t<|Ze bP<|by exact_mod_cast(NX XD<|Qw J 2)) (λk l h=>let⟨M,e,O⟩:=D k l h;bO H h e O s) o) hN).tq G;Qh j
end Wt
namespace Fl
open Wt
variable{Y n:Type*}{S:N Y}{A:N n}{F:n->Y->O}{f:n->O}{g:Y->O}{B:Q}{z:O}{k H K M i:R}{P:N O}{u v:n->Q}{w t:Y->Q}
def x A S(F:n->Y->O)B:=∀(u:n->O)(v:Y->O),ma S v->‖∑i∈A,∑j∈S,u i*v j*F i j‖^2<=B*(∑i∈A,‖u i‖^2)
def x.y(b:0<=B)(h:x A S F B)(o:ma A f)p(Z:‖z‖<=1/2):=show x A S (λi j=>F i j*CB (z*f i*g j)) (4*B)by
 intro u v V;let t(i:n)(j:Y)(k:R):=(u i*v j*F i j)*((z*f i*g j)^k/(k.factorial:O));let c:=gq<|B*(∑i∈A,‖u i‖^2);let U:=∑i∈A,∑j∈S,u i*v j*(F i j*CB (z*f i*g j));let J:‖U‖<=2*c:=by
  apply(hM λi _=>hM (f:=t i) λj _=>by simpa[t,Mu,Complex.exp_eq_exp_ℂ]using(NormedSpace.expSeries_div_hasSum_exp<|z*f i*g j).mul_left<|u i*v j*F i j).norm_le_of_bounded (let e:=(hO (r:=1/2) hN hN).mul_right c;by norm_num at e;exact e);intro k;rw[(by simp[T];exact nN rfl λi _=>nN rfl λj _=>G:(∑i∈A,∑j∈S,t i j k)=(z^k/(k.factorial:O))*(∑i∈A,∑j∈S,(u i*f i^k)*(v j*g j^k)*F i j)),Nk,Wv,zw,oe];exact Yl ((div_le_self (JY (nZ z) k)<|by exact_mod_cast(Nat.factorial_pos k)).t XB)
   (Real.le_sqrt_of_sq_le<|(h (λi=>u i*f i^k) _<|Ve V p k).t<|ll (ft λi d=>by rw[Nk];exact wW bP (mB bP<|by rw[zw];exact XB) _) b) bP bP
 refine(wW bP J 2).tq ?_;rw[uw,wq bP];ring
def x.square(b:0<=B)(h:x A S F B)o:=(let w(i):=∑j∈S,g j*F i j;let e:=h (λi=>conj<|w i) g o;let l(i):∑j∈S,conj (w i)*g j*F i j=((‖w i‖^2:Q):O):=by simp[Mu,<-T,<-ox,<-Ej];exact MO ..
 by simp_rw[l,Gj]at e;rw[<-Complex.ofReal_sum,cr,Jq,Dq]at e;nlinarith:(∑i∈A,‖∑j∈S,g j*F i j‖^2)<=B)
def kn(g:Y->O){c}(b:∀i∈S,c i<K)(p:Cp S c M):(∑t∈fC K,‖∑j∈S,g j*(root K^c j)^t‖^2)<=(K:Q)*M*∑j∈S,‖g j‖^2:=by
 let L(m:R):={j∈S|c j=m};let D(m):‖∑j∈L m,g j‖^2<=M*∑j∈L m,‖g j‖^2:=(wW (nZ _) (vu ..) 2).t<|let h:=Xq (L m) (λ_=>(1:Q))<|λj=>‖g j‖;by simp at h;exact h.t<|uO (by exact_mod_cast p m) bP
 let v(k):=∑j∈L k,g j;let X:=fC K;let B:=∀j∈S,c j∈X;let Z(t):∑j∈S,g j*(root K^c j)^t=∑m∈X,v m*(root K^m)^t:=by rw[<-Vw<|λ_ h=>XQ<|b _ h];grind[Zl,nN]
 simp_rw[Z];let W:_=(K:Q)*∑m∈X,‖v m‖^2:=by
  apply Jj;rw[eX _,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,VF];refine nN rfl λm o=>?_;let T (j)(J:j∈X):(∑t∈X,v m*(root K^m)^t*conj _)=if m=j then K*((‖v m‖^2:Q):O)else 0:=by
   let e(t:R):v m*(root K^m)^t*conj (v j*(root K^j)^t)=v m*conj (v j)*((root K^m)^t*conj ((root K^j)^t)):=by rw[au];ring
   rw[nN rfl<|λt(_:t∈X)=>e t,<-VF,(oO (XM o)<|XM J)];split_ifs with h;subst j;rw[Ej,ox,MO];rw[MZ]
  rw[nN rfl T];simp[o]
 rw[W,Mu];refine ll ?_<|NH _;let l:=ft (s:=X) λm _=>D m;rw[<-VF]at l;rwa[<-Vw (λ_ h=>XQ<|b _ h) _]
def Es(h:∀g,ma S g->(∑i∈A,‖∑j∈S,g j*F i j‖^2)<=B):x A S F B:=λu v V=>by simp[Mu,<-T];refine(wW bP (vu ..) 2).t ?_;simp_rw[Nk];rw[MO B];exact(Xq ..).t<|ll XB bP
def x.LF(d:0<=B)(p:0<k)(o:IB A k u)(V:IB S k w)(T:x A S (λi j=>F i j*wv k ⌊u i⌋₊ (w j)) B):x A S (λi j=>F i j*wv k (u i) (w j))<|4*B:=by
 let z:=((π/16:Q):O)*Complex.I;let f(i):=((u i-⌊u i⌋₊:Q):O);let g(j):=((w j/(2*k):Q):O);let e(i j):F i j*wv k (u i) (w j)=F i j*wv k ⌊u i⌋₊ (w j)*CB (z*f i*g j):=by rw[wv,wv,U,U,Mu<|F i j,<-jC];congr 2;unfold f g z;push_cast;field_simp;ring
 simp_rw[e];exact T.y d (λi b=>by simp only[f,cr,Jq,an<|XY<|QN (o i b).1];linarith[Nz<|u i]) (λi b=>let⟨s,l⟩:=V i b;by simp only[g,cr,Jq,an (bP:0<=w i/(2*k))];exact XB)<|by simp only[z,Nk,Complex.norm_I,Yu,cr,Jq,Yo (bP:0<π/16)];exact Yk WR
def x.Lr(d:0<=B)(p:0<k)(o:IB A k u)(V:IB S k w)(T:x A S (λi j=>F i j*wv k (u i) ⌊w j⌋₊) B):x A S (λi j=>F i j*wv k (u i) (w j))<|4*B:=by
 let z:=((π/16:Q):O)*Complex.I;let f(i):=((u i/(2*k):Q):O);let g(j):=((w j-⌊w j⌋₊:Q):O);let e(i j):F i j*wv k (u i) (w j)=F i j*wv k (u i) ⌊w j⌋₊*CB (z*f i*g j):=by rw[wv,wv,U,U,Mu<|F i j,<-jC];congr 2;unfold f g z;push_cast;field_simp;ring
 simp_rw[e];exact T.y d (λi b=>let⟨s,l⟩:=o i b;by simp only[f,cr,Jq,an (bP:0<=u i/(2*k))];exact(vO bP).2 l) (λi b=>by simp only[g,cr,Jq,an<|XY<|QN (V i b).1];linarith[Nz<|w i])<|by simp only[z,Nk,Complex.norm_I,Yu,cr,Jq,Yo (bP:0<π/16)];exact Yk WR
abbrev x.lf b h c V(T:x A S (λi j=>F i j*wv k ⌊u i⌋₊ ⌊w j⌋₊) B):=Lr XB h c V<|LF b h c V.d T
def Ef(l:0<k)(h:IB S k w)(i)(b:i∈S):⌊w i⌋₊<64*k:=let e:(⌊w i⌋₊:Q)<=_:=(h.d i b).2;let c:=Qh e;XO
abbrev pX h(c:IB S k w)V(i)b:=show Lc k w t i∈FM (64*k)from ZL (XQ<|Ef h c _ b)<|XQ<|Ef h V _ b
def sy(s:0<k)(b:dk P)(O:Cp P (square k) M)(D:IB A k u)(V:IB A k v)(J:Cp A (Lc k u v) H):(∑i∈A,‖∑j∈P,wv k (u i) (eS k j)*wv k (v i) (nr k j)‖^2)<=1048576*(#P:Q)*H*M*k^2:=let B:=(H:Q)*(#P*(M*((64*k:R):Q)^2));let h:=(x.lf bP s V (nO b k) (F:=λi j=>wv k (u i)<|eS k j) (by simp_rw[MO<|wv k (u _) _];exact x.lf (bP) s D (eO b k)<|by simp_rw[MO _,wI];exact Es λg T=>let l(r:R×R):=‖∑j∈P,g j*tx (64*k) r (square k j)‖^2;(mY J (pX s D V) l<|λ_=>qg _).t<|ll (Pv O (pX s (eO b k)<|nO b k) (Oh<|64*k) T) bP:x A P _<|4*(4*B))).square bP (g:=λ_=>1)<|λi _=>L;E
def Dn(T:0<k)(V:IB A k u)(Z:Cp A (λi=>⌊u i⌋₊) H)(c:Y->R)(O:∀i∈S,c i<=2*k)(b:Ij c S)(G:ma S g):(∑i∈A,‖∑j∈S,g j*wv k (u i) (c j)‖^2)<=256*(H:Q)*k*#S:=by
 let o:x A S (λi j=>1*wv k ⌊u i⌋₊ (c j))<|(H:Q)*((64*k:R):Q)*#S:=by simp_rw[OM,wI];exact Es λl C=>let w(a:R):=‖∑j∈S,l j*(root (64*k)^c j)^a‖^2;((mY Z (λ_ h=>XQ<|Ef T V _ h) w<|λ_=>qg _).t<|ll (kn l E<|λj=>vi.2 QA) bP).t<|by rw[qe,Yu,<-Mu];exact ll (by simpa using ft λi J=>xw (nZ _)<|C i J) bP
 let D:IB S k<|λj=>(c j:Q):=λj q=>⟨NH _,by dsimp;exact_mod_cast XB⟩;let e:=(x.LF (bP) T V D o).square bP G;exact E
end Fl
end Cr
end
namespace Sl
variable{α:Type*}{A B S T U:N α}{C:N<|N α}
abbrev BQ:=q 2
lemma tW(x:BQ):x+x=0:=by rw[<-jw,(XD:(2:BQ)=0),Mz]
def bit(p:Prop):BQ:=if p then 1 else 0
abbrev bC{p q}(h:p↔q):=JA bit<|propext h
def Bc(C:N<|N α):=∀a∈C,∀b∈C,a≠b->jt a b
def base(C:N<|N α):=b0 C id
@[simp] lemma mm{x}:x∈base C↔∃a∈C,x∈a:=DU
@[simp] lemma bI:base (nI A C)=A∪base C:=by ext x;simp
lemma Bc.r(h:Bc<|nI A C)(c:A∉C):jt A<|base C:=XU λx X a=>let⟨b,d,H⟩:=mm.1 a;XT (h A L b E E) X H
def tR(C:N<|N α):=(base C).powerset.filter λT=>∀a∈C,#(a∩T)=1
@[simp] lemma mT:T∈tR C↔T⊆base C/\∀a∈C,#(a∩T)=1:=by simp[tR,FN,Zw]
lemma TC(h:Bc C)(g:T∈tR C):#T=#C:=by calc#T=_:=JA _ (by ext x;simp;exact⟨L,λX=>let⟨a,H,y⟩:=mm.1<|(mT.1 g).1 X;E⟩:_=_).s
 _=_:=BU<|λa H b d n=>(h a H b d n).mono jb jb
 _=_:=nN rfl (mT.1 g).2
 _=_:=L
def Ti h(c:T∈tR C){x}(X:x∈A):=(by let b:=mT.1 c;refine mT.2 ⟨bI.s▸E,?_⟩;intro a H;rcases Ym.1 H with rfl|H;rw[show a∩nI x T={x}by ext y;simp;exact⟨λ⟨Y,e⟩=>e.rr<|λk=>XT h Y<|b.1 k,λrfl=>E⟩,FJ];rw[show a∩nI x T=a∩T by ext y;simp only[jF,Ym];exact xh λY=>or_iff_right<|λrfl=>XT h X<|mm.2 E,b.2 _ H]:nI x T∈tR (nI A C))
abbrev Tv h(f:N α->BQ):=show∑S∈tR<|nI A C,f S=∑T∈tR C,∑x∈A,f (nI x T)by symm;rw[<-Jo];apply sum_bij _;exact λp P=>Ti h (ZE P)<|ZH P;rintro⟨T,x⟩P⟨U,y⟩q e;let⟨t,X⟩:=QV P;change nI x T=nI y U at e;let g:=λk=>XT h X<|(mT.1<|ZE q).1 k;have:=(Ym.1<|e▸Yr x T).rr g;subst y;let b:=JA (λw:N α=>e0 w x) e;rw[erase_insert<|λk=>XT h X<|(mT.1 t).1 k,erase_insert g]at b;exact Ix b rfl;exact λS s=>let⟨sub,d⟩:=mT.1 s;let⟨x,X⟩:=card_eq_one.1<|d _<|Yr ..;have H:=jF.1 (by rw[X];simp);⟨(e0 S x,x),ZL (mT.2 ⟨by intro y Y;rw[bI]at sub;exact(ZF.1<|sub<|fJ Y).rl λK=>(Ys.1 Y).1<|jg.1 (E),λa c=>have:=λk=>XT h H.1<|mm.2 ⟨a,c,k⟩;by rw[(by ext y;exact E:a∩e0 S x=a∩S),d _<|Yt c]⟩) H.1,xF H.2⟩;exact λ_ _=>rfl
def Bf(U P:N α)(t:α->Q)x:={y∈U|if t y<t x then y∉P else y∈P}
def Tg(S:N α)x:=if x∈S then e0 S x else nI x S
def pos U(w:α->Q):=l (λa=>0<w a) U
def bn(C:N<|N α)P:=∀c∈C,2*#(c∩P)+1=#c
def jm(g:N α->BQ)(P:N α)(x:α):BQ:=g P+g (nI x P)
def oE(C:N<|N α)A P:=bit<|bn C P/\#A<2*#(A∩P)
lemma pv{w}(h:∀x∈T,w x=0):pos (U\T) w=pos U w:=by grind[pos]
lemma Pr{w}(h:A⊆U):A∩pos U w={x∈A|0<w x}:=by grind[pos]
def Po{w:α->Q}h(z:∀x∈A,w x=0↔x∈T):=show _+#(A∩T)=#A by rw[<-(by ext x;simp only[FN,jF];exact xh<|z x:l _ A=A∩T),(by rw[Pr h,Pr h,qo,<-Hj<|XU λx X y=>YQ<|(W X).2,<-(show l (λx=>¬0<w x) A=l _ A∪l _ A by ext x;simp[zq,and_or_left]),cA]:#(A∩pos U w)+#(A∩pos U (λx=>-w x))+#{x∈A|w x=0}=#A)]
lemma bf{w}(c:base C⊆U)(b:T∈tR C)(z:∀x∈base C,w x=0↔x∈T):bn C (pos U<|λx=>-w x)↔bn C (pos U w):=yo λa=>yo λH=>let s:a⊆_:=λx h=>mm.2 E;let e:=Po (s.t c) (w:=w) (T:=T) E;by rw[(mT.1 b).2 a H]at e;omega
lemma Do{w}(c:base C⊆U)(a:A⊆U)(d:jt A<|base C)(o:OH #A)(t:T∈tR C)(z:∀x∈U,w x=0↔x∈T):oE C A (pos U λx=>-w x)+oE C A (pos U w)=bit (bn C<|pos U w):=by let e:=Po a (w:=w) (T:=T) E;rw[disjoint_iff_inter_eq_empty.1<|d.mono_right (mT.1 t).1,Vy]at e;let⟨k,K⟩:=o;by_cases h:#A<2*#(A∩pos U w)<;>simp[oE,bit,bf c t (w:=w) E,(F:#A<2*#(A∩pos U λx=>-w x)↔¬#A<2*#(A∩pos U w)),h]
lemma cC{P}{x:α}(p:x∉P)B:#(B∩nI x P)=#(B∩P)+if x∈B then 1 else 0:=E
variable{d:R}
abbrev Vc d:=Ki (d+1)->Q
abbrev Ro d:=Vc d→ₗ[Q]Q
variable{F:α->Ro d}
def rX(F:α->Ro d)U:=∀S⊆U,#S<=d+1->∀g:α->Q,∃v,∀x∈S,F x v=g x
def OE(F:α->Ro d)(S:N α):Vc d→ₗ[Q](↥S->Q):=LinearMap.pi λi=>F i.1
def nE(F:α->Ro d)(s:#S<=d):∃v:Vc d,v≠0/\∀x∈S,F x v=0:=let⟨v,V,n⟩:=Submodule.exists_mem_ne_zero_of_ne_bot<|LinearMap.ker_ne_bot_of_finrank_lt (by simpa using KA.2 s) (f:=OE F S);⟨v,n,λx X=>kr (LinearMap.mem_ker.1 V) ⟨x,X⟩⟩
def rX.unique(h:rX F U)(u:S⊆U)(s:#S=d+1){v w}(e:∀x∈S,F x v=F x w):v=w:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank<|by simp[Vc,s]).2 (λg=>let⟨v,V⟩:=h S u s.le λx=>if k:x∈S then g ⟨x,k⟩else 0;QA:Function.Surjective<|OE F S)<|uX λi=>e i.1 i.2
def nJ F(S:N α):=if h:#S<=d then(nE F h).choose else 0
def EN(F:α->Ro d)S x:=F x<|nJ F S
lemma nS(F:α->Ro d)(s:#S<=d):nJ F S≠0/\∀x∈S,EN F S x=0:=by grind[nJ,EN]
lemma rX.r(h:rX F U)(u:S⊆U)(s:#S=d){x:α}(X:x∈U):EN F S x=0↔x∈S:=by let V:=nS F s.le;refine⟨λz=>?_,λY=>V.2 _ Y⟩;by_contra n;apply V.1;apply h.unique (Zi X u) (by rw[IM n,s]);intro y Y;rw[zr];rcases Ym.1 Y with rfl|k;exact z;exact V.2 _ k
def Ko(F:α->Ro d)e S:=(EN F S e)⁻¹•nJ F S
def aX(F:α->Ro d)e S x:=F x<|Ko F e S
lemma Av(F:α->Ro d)e S x:aX F e S x=(EN F S e)⁻¹*EN F S x:=by simp[aX,Ko,EN]
lemma rX.V(h:rX F U)(u:S⊆U)(s:#S=d){e}(H:e∈U)(n:e∉S){x}(X:x∈U):aX F e S x=0↔x∈S:=by simp[Av,qR,inv_eq_zero,h.r u s H,h.r u s X,n]
abbrev rX.b(h:rX F U)u s{e}H n:=(by rw[Av,Uj<|(h.r u s H).not.2 n]:aX F e S e=1)
def vS(C:N<|N α)w:=bit<|bn C<|pos (base C) w
lemma bR w(s:base C⊆U):bit (bn C<|pos U w)=vS C w:=bC<|by apply yo;intro a;apply yo;grind[base,Pr]
abbrev rX.i(h:rX F U)u s{e}H(a:e∉S)(c:base C⊆U)t(z:∀x∈base C,x∈S↔x∈T):=let Y:=base C;show vS C (aX F e S)=vS C (EN F S)by let n:=vZ<|(h.r u s H).not.2 a;rcases n.lt_or_gt with n|n;unfold vS;rw[(by ext x;grind[pos,Av,mul_pos_iff]:pos Y (aX F e S)=pos Y (λx=>-EN F S x))];exact bC<|bf XB t λx X=>(h.r u s<|c X).trans<|z x X;rw[vS,(by ext x;simp[pos,Av,HY n]:pos Y (aX F e S)=pos Y (EN F S))];rfl
def Et(F:α->Ro d)e S C A T x:=jm (oE C A) (pos (A∪base C)<|aX F e<|nI x<|S∪T) x
section
variable{e:α}
abbrev rX.LJ(h:rX F U)(w:S⊆U) hw(u:#S+#C+1=d)(o:jt S<|A∪base C)(l:e∈U)(en:e∉S)(ew:e∉A∪base C)(r:Bc C)(q:jt A<|base C)(O:OH #A)(n:T∈tR C):=let s{S T}(u:S⊆U)(v)(f:T⊆U)(D:jt T S)(J:e∉S)(K:e∉T)(w:(n0 T)):=(show ∃(a t:α->R0),Ij t (T:SZ α)/\∀x∈T,∀y,a y+t x*EN F (nI e S) y=aX F e (nI x S) y by
 obtain⟨r,i⟩:=w;have H (x)(X:x∈T):#(nI x S)=d:=(IM<|XT D X).t v;have c (x)(X:x∈T):e∉nI x S:=by simp[J,show e≠x by rintro rfl;exact K X]
 let a:=aX F e<|nI r S;let b:=EN F<|nI e S;have n:#(nI e S)=d:=(IM J).t v;have L (x)(X:x∈T):b x≠0:=(h.r (Zi l u) n<|f X).not.2<|YQ<|XT D X;let t (x:α):=-a x/b x;have Q (x)(X:x∈T)(y):a y+t x*b y=aX F e (nI x S) y:=by
  have G:Ko F e (nI r S)+t x•nJ F (nI e S)=Ko F e (nI x S):=by
   apply h.unique (Zi l<|Zi (f X) u)
    (by rw[IM<|c x X,H x X]);intro z Z;rw[Yp,JH,uQ];change a z+t x*b z=aX F e (nI x S) z;rcases Ym.1 Z with rfl|Z
   ·have O:a z=1:=h.b (Zi (f i) u) (H r i) l<|c r i;have o:b z=0:=(nS F n.le).2 _<|Yr ..;rw[O,o,h.b (Zi (f X) u) (H x X) l<|c x X,MZ,dz]
   rw[(h.V (Zi (f X) u)
    (H x X) l (c x X)<|Zi (f X) u Z).2 Z];rcases Ym.1 Z with rfl|Y
   ·dsimp [t];rw[vM _<|L z X,qc]
   have m:a z=0:=(h.V (Zi (f i) u)
    (H r i) l (c r i)<|u Y).2<|Yt Y;have o:b z=0:=(nS F n.le).2 _<|Yt Y;rw[m,o,MZ,dz]
  have j:=JA (F y) G;rw[Yp,JH,uQ] at j;exact j
 refine⟨a,t,?_,Q⟩;intro x X y Y k;have m:=Q x X y;rw[k,Q y Y] at m;have p:=(h.V (Zi (f Y) u) (H y Y) l (c y Y)<|f Y).2
 <|Yr ..;have q:=(h.V (Zi (f X) u) (H x X) l (c x X)
 <|f Y).1<|m.s.t p;exact E);show ∑x∈(A∪base C) \ T,Et F e S C A T x=vS C (EN F<|nI e S∪T) by
 let W:=A∪base C;have sub:T⊆W:=(mT.1 n).1.t jh;have f:S∪T⊆U:=DK w<|sub.t hw;have c:e∉S∪T:=λk=>(ZF.1 k).elim en<|λv=>ew<|sub v;have H:#(S∪T)+1=d:=by grind[Hj,TC]
 have D:jt (W \ T)<|S∪T:=XU λx X m=>let⟨k,v⟩:=Xr X;XT o.symm k<|(ZF.1 m).rr v;have g:W \ T⊆U:=Yd.t hw;obtain⟨a,t,hi,p⟩:=s f H g D c (λk=>ew (Xr k).1)<|let⟨k,K⟩:=O;let⟨x,X⟩:=XE (XO:0<#A);⟨x,XA ⟨Vf _ X,λv=>XT q X<|(mT.1 n).1 v⟩⟩;let b:=EN F<|nI e<|S∪T;have I (x)(X:x∈W):b x=0↔x∈T:=by
  unfold b;rw[h.r (Zi l f)
   ((IM c).t H)<|hw X];simp[show x≠e by rintro rfl;exact ew X,XT o.symm X]
 have i (x)(X:x∈W \ T):a x+t x*b x=0:=by
  rw[p x X x];exact(h.V (Zi (g X) f) E l
   (by simp[c,show e≠x by rintro rfl;exact ew (Xr X).1])<|g X).2
  <|Yr ..
 have j (x)(X:x∈W \ T)(y)(Y:y∈T):a y+t x*b y=0:=by
  rw[p x X y];exact(h.V (Zi (g X) f) ((IM<|XT D X).t H) l
   (by simp[c,show e≠x by rintro rfl;exact ew (Xr X).1])<|hw<|sub Y).2
  <|Yt<|FR _ Y
 let s:=W \ T;let B:=oE C A;let M:∀x∈s,b x≠0:=λx X=>(I x (Xr X).1).not.2 (Xr X).2;let G:=i;have m:_:=(show ∑x∈s,jm B (pos s<|λy=>a y+t x*b y) x=B (pos s<|λy=>-b y)+B (pos s b) by
  let P:=pos s<|λy=>-b y;have j:pos s b=s \ P:=by grind[pos]
  have hp:P⊆s:=KF _ _;rw[j];change _=B P+B (s \ P);rw[<-(show ∑x∈s,(B (Bf s P t x)+B (Tg (Bf s P t x) x))=B P+B (s \ P) by
   let G (S:N α):={y∈s|if y∈S then y∉P else y∈P}
   suffices n:∀S:N α,S⊆s->(∑x∈S,(B (G {y∈S|t y<t x})+B (Tg (G {y∈S|t y<t x}) x)))=B P+B (G S) by
     have u:G s=s \ P:=by ext;simp[G]
     rw[<-u,<-n s<|Subset.rfl];apply nN rfl;intro x _;have M:Bf s P t x=G {y∈s|t y<t x}:=by ext y;grind[Bf]
     rw[M]
   intro S h
   induction S using EO with
   | _ S ih=>
     rcases S.eN with rfl|o
     · have m:G ∅=P:=by
         ext y;simp only[G,FN,WM,if_false];exact QZ λk=>hp k
       simp[m,tW]
     obtain⟨x,X,max⟩:=S.mi t o;have H:f0 (λy=>t y<t x) S=e0 S x:=by
       ext y;simp only[FN,Ys];exact⟨E,λ⟨e,Y⟩=>⟨Y,(max y Y).lt_of_ne<|λk=>e<|hi (h Y) (h X) k⟩⟩
     have d:Tg (G<|e0 S x) x=G S:=by have ex:x∈s:=h X;ext y;by_cases ey:y=x;grind[Tg];grind[Tg]
     rw[<-S.add_sum_erase _ X,H,d];have i:(∑ y∈e0 S x,(B (G {z∈S|t z<t y})+B (Tg (G {z∈S|t z<t y}) y)))=B P+B (G<|e0 S x):=by
       rw[<-ih _ (JV X)<|(zb x S).t h];apply nN rfl;intro y Y;have j:=max y<|fJ Y;have e:f0 (λz=>t z<t y) S=f0 (λz=>t z<t y) (e0 S x):=by
         ext z;simp only[FN,Ys];exact E
       rw[e]
     rw[i,show ∀a b c:BQ,a+b+(c+a)=c+b from E])];apply nN rfl;intro x X;let V:=pos s<|λy=>a y+t x*b y;have d:e0 (Bf s P t x) x=V:=by ext y;simp only[Bf,V,pos,P,Ys,FN,neg_pos];by_cases h:y∈s;by_cases ey:y=x;subst y;simp[G x X];have i:=G y h;have c:a y+t x*b y=(t x-t y)*b y:=XL;rcases GY<|λk=>ey<|hi h X k with H|H;simp[ey,h,H,c,HY<|KH.2 H,JX,zq,Ne.symm<|M y h];simp[ey,h,H.not_gt,c,mul_pos_iff,VG.2 H,(VG.2 H).not_gt];simp[h]
  change jm B V x=B (Bf s P t x)+B (Tg (Bf s P t x) x);rw[<-d];by_cases k:x∈Bf s P t x
  ·rw[jm,Tg,iZ k,xF k,zm]
  ·simp[jm,Tg,k]);rw[pv E,pv E,Do jh iB q O n I,bR _ jh] at m;rw[insert_union];exact Eq.trans (nN rfl λx X=>by rw[pv<|j x X];rw[(funext<|p x X)];rfl) m
end
section
variable{e x y:α}
def PY A(f:α->α->BQ)(h:∀x∈A,∀y∈A,x≠y->f x y=f y x):∑x∈A,∑y∈e0 A x,f x y=0:=by
 let G:={p∈(A×ˢ A)|p.1≠p.2};rw[<-(sum_involution (λp _=>(p.2,p.1)) (YQ tW) (by exact λ⟨x,y⟩P _ e=>E) (λ⟨x,y⟩P=>QG) L:∑p∈G,f p.1 p.2=0)];rw[kF,Zc];apply nN rfl;intro x _;rw[<-kF];congr 1
 ext y;simp[ne_comm,jd]
def eV(c:Bc C)(j:jt A<|base C)(b:B∈C)(X:x∈B)(Y:y∈B)(i:T∈tR (e0 C B))(D:jt S<|A∪base C)(m:#S+#C+1=d)(r:x≠y):Et F e S C A (nI x T) y=Et F e S C A (nI y T) x:=by
 let g:=by let h:=Ti (by grind[xF,Bc.r]) i X;rwa[xF b]at h
 let sub:=(mT.1 g).1;let a:=λk=>XT (by grind[xF,Bc.r]) Y<|(mT.1 i).1<|(Ym.1 k).rl r.s;let J:=nI y<|S∪nI x T;let Z(z)(h:z∈J):z∉pos (A∪base C) (aX F e J):=by simp only[pos,FN,Av,(nS F (by rw[IM<|by rw[ZF];exact not_or.2 ⟨(XT D.symm<|FR A<|mm.2 E),a⟩,Hj<|D.mono_right<|sub.t jh,TC c g,m]:#J=d).le).2 z h,MZ,lt_self_iff_false,and_false,not_false_eq_true]
 unfold Et;rw[(by ext z;simp[J];tauto:nI x (S∪nI y T)=J)];exact let P:=pos (A∪base C) _;let p:=Z y<|Yr ..;let q:=Z x<|Yt<|FR _<|Yr ..;by
  let e (a:N α)(H:a∈C):#(a∩nI y P)=#(a∩nI x P):=by rw[cC p,cC q];by_cases h:B=a;subst a;simp[Y,X];let o:=XT<|c B b a H h;simp[o Y,o X]
  unfold jm oE;rw[(by rw[cC p,cC q,iW<|(XT j.symm) (mm.2 ⟨B,b,Y⟩),iW E]:#(A∩nI y P)=#(A∩nI x P))];congr 1;exact bC<|and_congr_left'<|by unfold bn;exact E
end
variable{e:α}
def rX.M(h:rX F U)(u:S⊆U)(W:base C⊆U)(s:#S+#C=d)(D:jt S<|base C)(i:e∈U)(n:e∉S)(w:e∉base C)(g:Bc C)(o:∀A∈C,OH #A):(∑T∈tR C,vS C (EN F<|S∪T))=1:=by induction C using DW generalizing e S with
 |empty=>simp_all[base,tR,vS,bit,bn]|@insert A C l p=>rw[bI]at W D w;rw[IM l,<-qo]at s;let f:=g.r l;let c:=subset_insert A C;let H:=(λa H b m=>g a (c H) b<|c m);let⟨k,K⟩:=(o A L);let⟨x,X⟩:=XE (XO:0<#A);rw[(let O:=s;let G:=i;let v:=n;let I:=H;let J:=f;let Z:=o A<|Yr ..;show(∑T∈tR<|nI A C,vS (nI A C) (EN F<|S∪T))=∑T∈tR C,vS C (EN F<|nI e S∪T) by
   rw[Tv J];let g:=Et F e S C A;let f (T)(t:T∈tR C):vS C (EN F<|nI e S∪T)=(∑x∈A,g T x)+∑x∈base C \ T,g T x:=by rw[<-h.LJ u W O D G v w I J Z t];rw[(by
     ext x;simp;let n:x∈A->x∉T:=λk m=>XT J k<|(mT.1 t).1 m
     tauto:(A∪base C) \ T=A∪(base C \ T)),sum_union<|J.mono_right Yd]
   rw[nN rfl f,sS,show(∑T∈tR C,∑x∈base C \ T,g T x)=0 from let r:=J;let s:=O;by
    let f:=Et F e S C A;let l (T:N α):base C \ T=b0 C (λB=>B \ T):=by ext x;simp[<-exists_and_right,GW]
    let h (T:N α):∑x∈base C \ T,f T x=∑B∈C,∑x∈B \ T,f T x:=by rw[l];exact sum_biUnion<|λJ r G z k=>(I J r G z k).mono Yd Yd
    change ∑T∈tR C,∑x∈base C \ T,f T x=_;simp_rw[h];rw[YF];apply Jz;intro B O;let q:jt B<|base<|e0 C B:=by apply Bc.r _ L;rw[xF O];exact I
    let j:=Tv q λT=>∑y∈B \ T,f T y;rw[xF O] at j;rw[j];apply Jz;intro T t;let i (x:α):B \ nI x T=e0 B x:=by
     ext y;simp;let n:y∈B->y∉T:=λY K=>XT q Y<|(mT.1 t).1 K
     tauto
    simp_rw[i];exact PY B (λx=>f<|nI x T) λx X y Y k=>eV I r O X Y t D s k,dz];exact nN rfl λT t=>nN rfl λx X=>(show Et F e S C A T x=vS (nI A C) (EN F<|S∪nI x T) by
 let V:=nI x T;have m:=Ti J t X;have H:V⊆A∪base C:=by simpa only[bI] using(mT.1 m).1
 have c:#(S∪V)=d:=by rw[Hj<|D.mono_right H];unfold V;rw[IM<|λk=>XT J X<|(mT.1 t).1 k,TC I t,<-qo,O]
 have n:=DK u<|H.t W;have f:=λk=>(ZF.1 k).elim v<|λv=>w<|H v;have p:x∉pos (A∪base C) (aX F e<|S∪V):=by simp[pos,(h.V n c G f<|W<|Vf _ X).2 E]
 unfold Et;rw[show nI x (S∪T)=S∪V by unfold V;rw[union_insert],(let P:=pos (A∪base C)<|aX F e<|S∪V;(by
  let e:bn C _↔bn C P:=yo λa=>yo λh=>by rw[cC p,iW<|λk=>XT J X<|mm.2 ⟨a,h,k⟩,dz]
  let H:bn (nI A C) P↔2*#(A∩P)+1=#A/\bn C P:=by simp[bn]
  let⟨k,K⟩:=Z;unfold jm oE;rw[cC p A,iZ X];grind[bit]:jm (oE C A) P x=bit (bn (nI A C) P)))];exact(bR _<|by rw[bI]).t<|h.i n c G f (by rw[bI];exact W) m<|by rw[bI];exact λa J=>ZF.trans<|or_iff_right<|XT D.symm J).s)];apply p (Zi i u) (jh.t W) _ _<|W<|Vf _ X;simp[show x≠e by intro rfl;exact w<|Vf _ X,XT D.symm<|Vf (base C) X];exact XT f X;exact H;exact λa j=>o a<|Yt j;rw[IM n];omega;exact XU λy Y b=>(Ym.1 Y).elim (λk=>w<|FR _<|k ▸ b)<|λk=>XT D k<|FR _ b
def BS(C:N<|N α)(w:α->Q):=∀A∈C,2*#{x∈A|0<w x}<=#A/\2*#{x∈A|w x<0}<=#A
def vd(W:N<|Vc d)(h:∀w∈W,w≠0)(R:Ro d)G(p:0<G):∃L:Ro d,(∀w∈W,L w≠0)/\∀v:Vc d,‖v‖=1->|L v-R v|<=G:=by let J:=half_pos p;induction W using DW generalizing G with
 |empty=>exact⟨R,ZS,E⟩
 |@insert w W r q=>
  let⟨L,l,f⟩:=q E (G/2) J;let⟨i,o⟩:=Function.ne_iff.1<|h w<|Yr ..;change w i≠0 at o;let⟨m,b,n⟩:=(Set.Ioo_infinite J).exists_notMem_finset<|K (λx=>-L x/x i)<|nI w W;refine⟨L+m•(LinearMap.proj i),?_,?_⟩;intro z Z c;let g:L z+m*z i=0:=c;by_cases k:z i=0;apply l z E;simpa[k]using g;exact n E;intro v V;change|L v+m*v i-R v|<=G;let j:|m*v i|<=G/2:=by rw[aM,Yo b.1];exact(mB b.1.le<|by simpa[Jq,V]using norm_le_pi_norm v i).t b.2.le
  exact E
end Sl
namespace Sl
open Topology
variable{α:Type*}{A B:N α}{C:N<|N α}{d:R}{F:α->Ro d}
def ib w(g:R->α->Q)(h:∀n,BS C<|g n)(t:∀x∈base C,WT (λn=>g n x) QT<|𝓝<|w x):BS C w:=by
 intro A a;let c:∀ᶠ n in QT,∀x∈A,(0<w x->0<g n x)/\(w x<0->g n x<0):=by refine(Finset.eventually_all _).2 ?_;intro x X;let q:=t x<|mm.2 E;rcases Wy 0 (w x)with k|k|k;exact(q.e<|eventually_gt_nhds k).mono E;simp_all;exact(q.e<|eventually_lt_nhds k).mono E
 let⟨n,b⟩:=c.exists;let H:=h n A a;exact⟨D (NU 2<|fc E) H.1,D (NU 2<|fc E) H.2⟩
lemma Ob[Infinite α](F:α->Ro d)(s:#C=d)(i:Bc C)(o:∀A∈C,OH #A):∃v:Vc d,v≠0/\BS C (λx=>F x v):=by
 let K:=base C;obtain⟨e,j⟩:=K.exists_notMem;let U(n:R):=1/((n:Q)+1);choose G k l using λn=>(let B:=nI e K;show∃G:α->Ro d,rX G B/\∀x∈B,∀v:Vc d,‖v‖=1->|G x v-F x v|<=(U n)by induction B using DW with
   |empty=>exact⟨F,λT h _ g=>QA,ZS⟩
   |@insert x B X ih=>
     obtain⟨G,i,f⟩:=ih;let H:={T∈B.powerset|#T<=d};have c(T)(h:T∈H):#T<=d:=(W h).2;obtain⟨L,j,l⟩:=vd (i0 (nJ G) H) (by
       grind[nS]) (F x) (U n) (by positivity);let J(z:α):=if z=x then L else G z;refine⟨J,?_,?_⟩
     · intro S s K g;let Z:=e0 S x;have b:Z⊆B:=E;obtain⟨v,V⟩:=i _ b ((card_erase_le ..).t K) g;by_cases N:x∈S;· have h:Z∈H:=QH ⟨Zw.2 b,(zF N).s▸XO⟩;let w:=nJ G Z;refine⟨v+((g x-L v)/L w)•w,λy Y=>?_⟩;rw[Yp,JH,uQ];by_cases k:y=x;subst y;simp only[J,UZ,vM _<|j w<|QF _ h];ring;have a:=Ys.2<|ZJ k Y;have hw:G y w=0:=(nS G<|c _ h).2 y a;simp[J,k,V _ a,hw]
       refine⟨v,λy Y=>?_⟩;simpa[J,(E:y≠x)] using V y E
     ·intro y Y v V;rcases Ym.1 Y with rfl|u;simpa[J] using l v V;simpa[J,show y≠x by rintro rfl;exact X u] using f y u v V);choose u p I using λn=>(let r:=G n;let y:=subset_insert _ _;show ∃v:Vc d,v≠0/\BS C (λx=>r x v) by
  have q:=(k n).M (Ae _) y (YM s) L (Yr ..) L j i o;simp at q;obtain⟨T,b,I⟩:=(by
   grind[vS,bit,tR,EN,Jz,ZO]:∃T∈tR C,bn C<|pos K<|EN r T);have D:=(TC i b).t s;exact⟨nJ r T,(nS r D.le).1,λA c=>have hp:=I A c;have a:A⊆K:=λx f=>mm.2 ⟨A,c,f⟩;have z:=Po a (w:=EN r T) (T:=T) λx f=>(k n).r ((mT.1 b).1.t y) D<|y<|a f;by rw[(mT.1 b).2 A c,Pr a,Pr a] at z;simp at z;rw[Pr a] at hp;have le:=(Nc _).t hp.le;refine ZJ le ?_;have eq:=Nat.add_right_cancel<|z.t hp.s;rw[jw] at eq;exact(NU 2 (Nat.add_left_cancel eq).le).t le⟩);let v (n:R):=‖u n‖⁻¹•u n;have hp (n):0<‖u n‖:=GQ.2<|p n;have V (n):‖v n‖=1:=by rw[(rfl:v n=_),norm_smul,Jq,Yo<|Kk.2<|hp n,Uj (hp n).ne']
 have a (n):BS C<|λx=>G n x<|v n:=λA g=>have neg (t:Q):=by simpa using(mul_lt_mul_iff_right₀<|Kk.2<|hp n:‖u n‖⁻¹*t<‖u n‖⁻¹*0↔t<0)
  by simpa only[v,JH,uQ,HY<|Kk.2<|hp n,neg] using I n A g
 obtain⟨z,Z,φ,f,b⟩:=(isCompact_sphere (0:Vc d) 1).tendsto_subseq (x:=v) QA;refine⟨z,(by rintro rfl;simp at Z),ib _ _ (λn=>a<|φ n) ?_⟩;intro x X;simpa[OQ] using(show WT (λn=>G (φ n) x (v<|φ n)-F x (v<|φ n)) QT<|𝓝 0 by rw[tendsto_iff_norm_sub_tendsto_zero];have m:WT U QT<|𝓝 0:=tendsto_one_div_add_atTop_nhds_zero_nat;exact tendsto_of_tendsto_of_tendsto_of_le_of_le L (m.comp f.tendsto_atTop) (λn=>nZ _) λn=>by simpa[Jq] using l (φ n) x (Yt X) (v<|φ n)<|V _).add<|((F x).continuous_of_finiteDimensional.tendsto z).comp b
def Kd(A:N α):N<|α⊕N α:=if OH #A then K .inl A else nI (.inr A)<|K .inl A
@[simp] lemma pd{x}:Sum.inl x∈Kd A↔x∈A:=by rw[Kd];split<;>simp
@[simp] lemma ph:Sum.inr B∈Kd A↔B=A/\¬OH #A:=by rw[Kd];split<;>simp_all
lemma pJ(A:N α):OH #(Kd A)/\#(Kd A)<=#A+1:=let h:#(K (@Sum.inl α<|N α) A)=_:=Dj A Sum.inl_injective;by grind[Kd]
lemma HM[Infinite α](F:α->Ro d)(i:#C=d)(g:Bc C):∃v:Vc d,v≠0/\BS C (λx=>F x v):=by
 let f:Bc<|K Kd C:=by intro X a Y b y;obtain⟨A,c,rfl⟩:=QJ a;obtain⟨B,j,rfl⟩:=QJ b;refine XU ?_;rintro(x|Z)a b;exact XT (g A c B j E) (pd.1 a)<|pd.1 b;grind[Kd]
 let⟨v,V,j⟩:=Ob (Sum.elim F<|λ_=>0) ((Dj _<|λX Y e=>by ext x;rw[<-pd,e,pd]).t i) f (by grind[pJ]);refine⟨v,V,λA c=>?_⟩;let h:=j _<|QF Kd c;let M:=@Sum.inl_injective α<|N α;let l(P:α⊕N α->Prop)[Dl P](k:2*#(f0 P<|Kd A)<=#(Kd A)):=by let H:=(NU 2 (by exact(Dj _ M)▸w λz Z=>QA:#{x∈A|P<|.inl x}<=_)).t k;by_cases m:OH #A;simpa[Kd,iZ m,Dj _ M]using H;have:=H.t (pJ A).2;rw[VO]at m;omega
 exact E
end Sl
namespace GK
open MvPolynomial
abbrev V:=Ki 3->Q
abbrev oy:=MvPolynomial (Ki 3) Q
abbrev Un:=Polynomial Q
def d(v:V):Derivation Q oy oy:=MvPolynomial.mkDerivation Q<|λi=>C<|v i
@[simp] theorem DX v i:d v (X i)=C (v i):=MvPolynomial.mkDerivation_X ..
@[simp] theorem dJ v r:d v (C r)=0:=L
lemma Du v p q:d v (p*q)=d v p*q+p*d v q:=by grind[Derivation.leibniz,uQ]
@[simp] theorem DA v(n:R):d v n=0:=dJ v (n:Q)
lemma Ds v w p:d v (d w p)=d w (d v p):=by induction p using vy with
 |C a=>simp|add p q h Q=>simp[Yp,h,Q]|mul_X p i h=>simp[Du,Yp,DX,dJ,h];ring
lemma dv v w p:d (v+w) p=d v p+d w p:=by induction p using vy with
 |C a=>simp|add p q h Q=>simp[Yp,h,Q];ring|mul_X p i h=>simp[DX,h,Pi.add_apply,Yp];ring
lemma DS a v p:d (a•v) p=C a*d v p:=by induction p using vy with
 |C r=>simp|add p q h Q=>simp[Yp,h,Q];ring|mul_X p i h=>simp[DX,h,Pi.smul_apply,uQ,au];ring
inductive Bn:oy->R->Prop|ct(a:Q):Bn (C a) 0|oO(i:Ki 3):Bn (X i) 1|add{p q:oy}{k:R}:Bn p k->Bn q k->Bn (p+q) k|mul{p q:oy}{k l:R}:Bn p k->Bn q l->Bn (p*q) (k+l)|mono{p:oy}{k l:R}:Bn p k->k<=l->Bn p l
section
variable{p q:oy}{k:R}
def Bn.zero k:Bn 0 k:=by simpa using(Bn.ct 0).mono P
abbrev Bn.se h a:=(by simpa[za]using(Bn.ct a).mul h:Bn (C a*p) k)
def Bn.Nl(h:Bn p k)(n:R):Bn ((n:oy)*p) k:=h.se (n:Q)
lemma Bn.neg(h:Bn p k):Bn (-p) k:=by simpa using h.se<|-1
lemma Bn.sub(P:Bn p k)(h:Bn q k):Bn (p-q) k:=by rw[qD];exact P.add h.neg
def Bn.t(P:Bn p 0):=by suffices∀{q:oy}{k:R},Bn q k->k=0->∃a:Q,q=C a from this P rfl;intro q k h;induction h with
 |ct a=>exact L
 |oO i=>simp|add _ _ H c=>aesop
 |mul _ _ H c=>aesop
 |mono _ _ h=>exact E
def Bn.y v(P:Bn p k):Bn (d v p)<|k-1:=by induction P with
 |ct a=>rw[dJ];exact .zero _
 |oO i=>rw[DX];exact .ct _
 |add _ _ H b=>rw[Yp];exact H.add b
 |@mul p q k l P Q H b=>rw[Du];apply Bn.add;by_cases e:k=0;subst k;obtain⟨a,rfl⟩:=P.t;rw[dJ,Mz];exact .zero _;grind[H.mul Q];by_cases e:l=0;subst l;obtain⟨a,rfl⟩:=Q.t;rw[dJ,MZ];exact .zero _;grind[P.mul b]
 |mono _ _ h=>exact h.mono F
def Bn.dF(h:Bn p k)v:Bn (d v p) k:=(h.y _).mono F
def al(o v:V):oy→ₐ[Q]Un:=vY<|λi=>Polynomial.C (o i)+Polynomial.X*Polynomial.C (v i)
@[simp] theorem oX o v i:al o v (X i)=Polynomial.C (o i)+Polynomial.X*Polynomial.C (v i):=MvPolynomial.aeval_X ..
@[simp] theorem Ag o v a:al o v (C a)=Polynomial.C a:=L
def Bn.V(P:Bn p k)o v:(al o v p).natDegree<=k:=by induction P with
 |ct a=>simp|oO i=>rw[oX];exact yG L<|yO.trans L
 |add _ _ H b=>rw[Yp];exact yG H b
 |mul _ _ H b=>rw[au];exact yO.trans F
 |mono _ h c=>exact c.t h
lemma eA o v p t:(al o v p).eval t=MY (o+t•v) p:=by induction p using vy with
 |C a=>simp|add p q h Q=>simp[h,Q]|mul_X p i h=>simp[h];exact E
lemma AN o v p:al o v (d v p)=yv (al o v p):=by induction p using vy with
 |C a=>simp|add p q h Q=>simp[h,Q]|mul_X p i h=>simp[h,yV];ring
def aZ{o v}:al o v p=0↔∀t:Q,MY (o+t•v) p=0:=by simp[<-eA];exact⟨QA,λh=>Polynomial.funext QA⟩
lemma AZ{o v}(h:al o v p=0):al o v (d v p)=0:=by rw[AN,h,zr]
abbrev es{o v}(h:al o v p=0):=by simpa using aZ.1 h 0
def aS{o v}h(t:Q):=(aZ.2 λu=>by rw[qo,<-add_smul];exact aZ.1 h _:al (o+t•v) v p=0)
def Ar{o v}h a:=(aZ.2 λu=>by rw[JM];exact aZ.1 h _:al o (a•v) p=0)
end
structure Ch where
 F:oy
 m:V
namespace Ch
variable(J:Ch)
def H:=d J.m J.F
def M v p:=J.H*d v p-d v J.F*d J.m p
def sf v(k:R)p:=J.H*J.M v p-(k:oy)*J.M v J.H*p
lemma TU v p q:J.M v (p-q)=J.M v p-J.M v q:=by simp[M,Zm];ring
lemma nM v p q:J.M v (p*q)=J.M v p*q+p*J.M v q:=by simp[M];ring
lemma Ta v w p:J.H*(J.M v (J.M w p)-J.M w (J.M v p))=J.M v J.H*J.M w p-J.M w J.H*J.M v p:=by simp[M,H,Zm,Ds w v,Ds J.m v,Ds J.m w];ring
lemma u v w k p:J.sf v (k+2) (J.sf w k p)=J.sf w (k+2) (J.sf v k p):=by simp[sf,TU,nM,(λ(v:V)(k:R)=>(by simp only[M,DA,MZ,zR]:J.M v k=0)),Dz,KN];grind[J.Ta v w p,J.Ta v w J.H]
lemma td v k p q:J.sf v k (p+q)=J.sf v k p+J.sf v k q:=by grind[sf,M]
lemma tu v k p q:J.sf v k (p-q)=J.sf v k p-J.sf v k q:=by simp[sf,TU];ring
lemma Bt v k l p q:J.sf v (k+l) (p*q)=J.sf v k p*q+p*J.sf v l q:=by simp[sf,nM,Dz];ring
lemma sA v w k p:J.sf (v+w) k p=J.sf v k p+J.sf w k p:=by simp[sf,M,dv];ring
lemma U v a k p:J.sf (a•v) k p=C a*J.sf v k p:=by simp[sf,M,DS];ring
lemma Z k p:J.sf J.m k p=0:=by simp only[sf,M,H];ring
def first v:=-d v J.F
def snd v w:=J.sf v 1<|J.first w
def th u v w:=J.sf u 3<|J.snd v w
lemma c v w:J.snd v w=J.snd w v:=by simp[snd,sf,first,M,H,zg,qe,Ds w v,Ds J.m v,Ds J.m w];ring
lemma h u v w:J.th u v w=J.th v u w:=J.u u v 1 _
lemma k u v w:J.th u v w=J.th u w v:=by rw[th,J.c v w];rfl
variable{D k:R}{p:oy}{o u v:V}
def b(h:Bn J.F D):Bn J.H D:=h.dF _
def Tb h v(P:Bn p k):=show Bn (J.M v p) (D+k)from((J.b h).mul<|P.dF v).sub<|(h.dF v).mul<|P.dF _
def i h v(P:Bn p<|k*D):=show Bn (J.sf v k p) ((k+2)*D)from Bn.sub (((J.b h).mul<|J.Tb h v P).mono jN)<|(((J.Tb h v<|J.b h).Nl k).mul P).mono jN
def n h v w:=show Bn (J.snd v w) (3*D)from J.i h v<|by rw[OM];exact(h.dF w).neg
def g h u v w:=show Bn (J.th u v w) (5*D)from J.i h u<|J.n h v w
lemma Y:J.first J.m=-J.H:=rfl
lemma f u v:J.first (u+v)=J.first u+J.first v:=by simp[first,dv];ring
lemma X u a:J.first (a•u)=C a*J.first u:=by simp only[first,DS];ring
lemma Jd u v w:J.snd (u+v) w=J.snd u w+J.snd v w:=J.sA ..
lemma nc u w a:J.snd (a•u) w=C a*J.snd u w:=J.U ..
lemma SV w:J.snd J.m w=0:=J.Z ..
lemma tA u v w x:J.th (u+v) w x=J.th u w x+J.th v w x:=J.sA ..
lemma tS u w x a:J.th (a•u) w x=C a*J.th u w x:=J.U ..
lemma tv v w:J.th J.m v w=0:=J.Z ..
lemma aN(h:al o v J.F=0)k p:al o v (J.sf v k p)=(al o v J.H)^2*yv (al o v p)-(k:Un)*al o v J.H*yv (al o v J.H)*al o v p:=by simp[sf,M,Zm,au,zC,AZ h,AN];ring
abbrev z h k(P:al o v p=0):=(by rw[J.aN h,P,zr];ring:al o v (J.sf v k p)=0)
abbrev y h:=(by rw[first,zg,AZ h,neg_zero]:al o v (J.first v)=0)
abbrev e h:=show al o v (J.snd v v)=0 from J.z h 1<|J.y h
abbrev x h:=show al o v (J.th v v v)=0 from J.z h 3<|J.e h
end Ch
def Sn u v w:=∀x:V,∃a b c:Q,x=a•u+b•v+c•w
def Cs F x v w:=al x w F=0/\∀a:Q,w≠a•v
def Bs F D o v:=al o v F=0/\∀p:oy,Bn p (12*D)->(∀(t:Q)(w:V),Cs F (o+t•v) v w->MY (o+t•v) p=0)->al o v p=0
namespace Ch
variable(J:Ch)
def p v w:=let V:=J.snd v;4*(J.th v v v*V w*V w)-6*(V v*J.th w v v*V w)+3*(V v*V v*J.th w w v)
lemma dx v w(a b c:Q):J.snd (a•v+b•w+c•J.m) (a•v+b•w+c•J.m)=C a^2*J.snd v v+2*C a*C b*J.snd v w+C b^2*J.snd w w:=by rw[Jd,nc,SV];simp[J.c v<|_+_,J.c w<|_+_,Jd,nc,SV,J.c w v];ring
def fZ{D}(f:Bn J.F D){o v w:V}(s:Sn v w J.m)(a:MY o J.H≠0)(B:Bs J.F D o w):al o w (J.p v w)=0:=by
 let e:=by let X:=J.n f v;refine B.2 _ (((J.b f).mul<|show Bn (J.p v w) (11*D)from Bn.add (Bn.sub (by simpa[KN]using((((J.g f v v v).mul<|X w).mul<|X w).Nl 4).mono XO)<|by simpa[KN]using((((X v).mul<|J.g f w v v).mul<|X w).Nl 6).mono XO)<|by simpa[KN]using((((X v).mul<|X v).mul<|J.g f w w v).Nl 3).mono XO).mono XO) ?_;intro t z Z;rw[au];by_cases h:MY (o+t•w) J.H=0;exact E;rw[(let j:=o+t•w;let m:=aS B.1 t;(by
  let⟨a,b,c,e⟩:=s z;let A:a≠0:=by intro rfl;let H:=es<|J.y Z.1;rw[e,zS,za,J.f,J.X,J.X,J.Y,Yp,au,au,zg,vP,vP,es<|J.y m,MZ,za]at H;exact Z.2 b<|by rw[e,((qR.1 H).rr E)];simp
  let k:=es<|J.e Z.1;let h:=es<|J.x Z.1;rw[e,J.dx] at k;rw[e,(λv w a b c=>(by
   rw[tA,tS,tv];rw[J.h v _,J.h w _];simp[tA,tS,tv];let h (u z:V):J.th u z (a•v+b•w+c•J.m)=C a*J.th v u z+C b*J.th w u z:=by rw[J.k u z _,J.h u _];simp only[tA,tS,tv];ring
   simp[h,J.h v w,J.k w v w,J.k v v w];ring:J.th (a•v+b•w+c•J.m) (a•v+b•w+c•J.m) (a•v+b•w+c•J.m)=C a^3*J.th v v v+3*C a^2*C b*J.th w v v+3*C a*C b^2*J.th w w v+C b^3*J.th w w w))] at h;simp[Yp,au,VB,zN,vP,es<|J.e m,es<|J.x m,MZ,dz] at k h;let O:=MY j<|J.snd v w;let i:a^2*MY j (J.th v v v)+3*a*b*MY j (J.th w v v)+3*b^2*MY j (J.th w w v)=0:=uE A<|by linear_combination h
  simp[p,Yp,Zm,au,zN];apply uE<|wz 2 A
  linear_combination 4*O^2*i+(-6*a*MY j (J.th w v v)*O+3*(a*MY j (J.snd v v)-2*b*O)*MY j (J.th w w v))*(uE A<|by linear_combination k:a*MY j (J.snd v v)+2*b*O=0):MY j (J.p v w)=0)),MZ]
 rw[au] at e;exact(qR.1 e).rl<|λh=>a<|es h
lemma t{x:V}w{p:oy}k l q(h:MY x p=0):MY x (J.sf w (k+l)<|p*q)=MY x (J.sf w k p)*MY x q:=by rw[J.Bt,Yp,au,au,h];ring
lemma a{x:V}w{p:oy}k l q(h:MY x p=0)(H:MY x (J.sf w k p)=0):MY x (J.sf w (k+l+2)<|J.sf w (k+l)<|p*q)=MY x (J.sf w (k+2)<|J.sf w k p)*MY x q:=by
 rw[J.Bt,J.td,Yp];conv_lhs=>lhs;rw[(XO:k+l+2=k+2+l),J.t w (k+2) l q H]
 rw[(XO:k+l+2=k+(l+2)),J.t w k (l+2) _ h,H];ring
abbrev nm w k(n:R)[n.AtLeastTwo]p:=by simpa[KN]using(by simp only[sf,M,Du,DA];ring:J.sf w k (((ofNat(n):R):oy)*p)=((ofNat(n):R):oy)*J.sf w k p)
lemma FA v w:J.p v w=4*(J.th v v v*(J.snd v w*J.snd v w))-6*(J.snd v v*(J.th w v v*J.snd v w))+3*(J.snd v v*(J.snd v v*J.th w w v)):=by simp[p,Mu]
abbrev FF{o v w}(a:al o v J.F=0)W(e:al o w (J.p v w)=0)(n:MY o (J.snd v w)≠0):=let V:=J.th w v v;let Z:=MY o;(let h:=es<|J.z W 11 e;let H:=es<|J.e a;by simp[J.FA,J.td,J.tu,J.nm,Yp,Zm,au,zN]at h;rw[J.t w 5 6 _<|es<|J.x a,J.t w 3 8 _ H,J.t w 3 8 _ H]at h;simp[au,H,show J.sf w 3 (J.snd v v)=V from rfl]at h;grind[uE,uZ]:2*Z (J.sf w 5<|J.th v v v)*Z (J.snd v w)=3*(Z V)^2)
def SH v u:=let Z:=J.th v v u;2*(J.sf v 5 Z*J.snd v u)-3*(Z*Z)
def bU v u:=J.sf v 7<|J.sf v 5<|J.th v u u
lemma fW w v u:J.sf w 5 (J.th v v u)=J.sf v 5 (J.th v w u):=by rw[th,J.u w v 3,J.h v w u];rfl
abbrev o u v:=(by rw[J.fW,J.k v u v]:J.sf u 5 _=_)
variable{o v w u:V}{a b:Q}
def mA(h:al o v J.F=0)(e:w=u+a•v+b•J.m):MY o (J.snd v w)=MY o (J.snd v u):=by rw[J.c v w,e];simp[Jd,nc,SV,Yp,au,es<|J.e h,J.c u v,MZ,dz]
def Ma(h:al o v J.F=0)(e:w=u+a•v+b•J.m):MY o (J.th w v v)=MY o (J.th v v u):=by simp[e,tA,tS,tv,Yp,au,es<|J.x h,J.h u v,J.k v u v,MZ,dz]
def Sz{D}f V(B:Bs J.F D o w)(s:_)(e:w=u+a•v+b•J.m)c n:=(by let h:=J.FF V B.1 (J.fZ f s c B)<|(J.mA V e).trans_ne n;rw[(by simp[e,sA,U,Z,Yp,au,es<|J.z V 5<|J.x V,J.o u v,MZ,dz]:MY o _=MY o (J.sf v 5<|J.th v v u)),J.mA V e,J.Ma V e]at h;simp[SH,Zm,au,zN];linear_combination h:MY o (J.SH v u)=0)
abbrev BC{D}(f:Bn J.F D)h B(s:_)(e:w=u+a•v+b•J.m)c n T:=let K:=J.bU v u;show MY o K=0 by rw[<-(let V:=h;show MY o (J.sf w 7<|J.sf w 5<|J.th v v v)=MY o K by
 let h:MY o (J.sf v 7<|J.sf u 5<|J.th v v v)=0:=by rw[J.o];exact es<|J.z V 7<|J.z V 5 T
 rw[e];simp[sA,U,Z,td,(λv k a p=>(by simp only[sf,M,Du,dJ];ring:J.sf v k (C a*p)=C a*J.sf v k p)),Yp,au,es<|J.z V 7<|J.z V 5<|J.x V,h,(by rw[J.u u v 5];exact h:MY o (J.sf u 7<|J.sf v 5<|J.th v v v)=0),(by rw[J.o,J.u u v 5,J.fW];rfl:J.sf u 7 (J.sf u 5<|J.th v v v)=K),MZ,dz])];exact(let g:=J.fZ f s c B;let i:=(J.mA h e).trans_ne n;let j:=(J.Ma h e).t<|es T;let a:=es<|J.z B.1 13<|J.z B.1 11 g;let b:=es<|J.e h;by simp[J.FA,J.td,J.tu,J.nm,Yp,Zm,au,zN]at a;rw[J.a w 5 6 _ (es<|J.x h)<|let H:=J.FF h B.1 g i;E,J.a w 3 8 _ b j,J.a w 3 8 _ b j]at a;grind)
end Ch
end GK
namespace GK
open Polynomial
variable{p q H:Un}
lemma rN(d:q≠0)(e:yl p*q-p*yl q=0):∃c:Q,p=C c*q:=by
 let g:=gcd p q;let u:=p/g;let v:=q/g;let G:g≠0:=gcd_ne_zero_of_right d;let b:g*u=p:=EuclideanDomain.mul_div_cancel' G<|gcd_dvd_left p q;let a:g*v=q:=EuclideanDomain.mul_div_cancel' G<|gcd_dvd_right p q;let m:IsCoprime u v:=isCoprime_div_gcd_div_gcd d;let i:=m.wronskian_eq_zero_iff.1 (by rw[<-b,<-a,PV,PV]at e;rw[Polynomial.wronskian];apply uE<|wz 2 G;linear_combination-e);let V:=yN i.2;refine⟨u.coeff 0/v.coeff 0,?_⟩;rw[<-b,<-a];conv_lhs=>rw[yN i.1]
 conv_rhs=>rhs;rw[V]
 rw[Xu,<-au,vM _ E]
def dd(H:Un)(k:R)(p:Un):Un:=H^2*yl p-(k:Un)*H*yl H*p
lemma dU H k p q:dd H k (p-q)=dd H k p-dd H k q:=by simp[dd,Zm];ring
lemma Dp H k p:dd H k (p*H^k)=yl p*H^(k+2):=by cases k with
 |zero=>simp[dd,MO]|succ k=>rw[dd,PV,yT,QQ,zC,Ww H k];ring
def Dc(a:H≠0){k}(e:dd H k p=0):∃c:Q,p=C c*H^k:=by apply rN<|wz k a;apply uE<|wz 2 a;let h:=Dp H k 1;simp[OM,derivative_one,Mz,dd]at h e;linear_combination(H^k)*e-p*h
def dL(h:H≠0){k}(e:dd H (k+2) (dd H k p)=0):∃a b:Q,p=(C a*X+C b)*H^k:=let⟨a,A⟩:=Dc h e;let⟨b,B⟩:=Dc h (by rw[dU,A,Dp,yt,ya];ring:dd H k (p-C a*X*H^k)=_);E
def dq(d:H≠0){k}(e:dd H (k+2+2) (dd H (k+2)<|dd H k p)=0):∃a b c:Q,p=(C a*X^2+C b*X+C c)*H^k:=let⟨a,b,A⟩:=dL d e;let z:=C (a/2)*X^2+C b*X;by grind[Dc d (by rw[dU,A,Dp,(by simp[z,Yp,yt,yT,ya,AS,yw,KN,zN];linear_combination X*(by rw[<-zN C 2,<-au];congr 1;ring:(2:Un)*C (a/2)=C a):yl z=C a*X+C b),yu]:dd H k (p-z*H^k)=_)]
lemma dX H p k(a:Q):dd H k ((X-C a)*p)=(X-C a)*dd H k p+H^2*p:=by rw[dd,PV,Zm,ya,derivative_C,dd];ring
def dh(d:H≠0)(f:dd H 1 p≠0)(g:2*dd H 5 (dd H 3<|dd H 1 p)*dd H 1 p=3*(dd H 3<|dd H 1 p)^2):∃a b c e:Q,a*e-b*c≠0/\C e*p-C b*H=X*(C a*H-C c*p)/\C a*H-C c*p≠0:=by
 let K:=dd H 1 p;by_cases j:dd H 3 K=0
 · let⟨a,b,P⟩:=dL d j;rw[yw]at P;let A:a≠0:=λh=>by subst a;simp at P;grind[dd,yt,qe]
   exact⟨a,b,0,1,by simpa,by rw[P,JK,zr];ring,by simpa using uZ (C_ne_zero.2 A) d⟩
 let v:=dd H 3 K;let⟨r,i⟩:∃a:Q,(X-C a)*v+2*K*H^2=0:=(by
  let R:=X*v+2*K*H^2;let w:yl R*v-R*yl v=0:=by simp[R,PV,Yp,ya,yT,AS,yw,KN,zN,derivative_ofNat];grind[dd]
  grind[rN]);let T:=1+2;let⟨a,b,P⟩:=dL d (by
   rw[dX,(B:3=1+2)];let D(a b:Un):dd H T (a+b)=dd H T a+dd H T b:=by simp[dd,Yp];ring
   rw[D,dX,(λH p k=>(by simp[dd,PV,yT,AS,yw,zN,Dz,KN];ring:dd H (k+2) (H^2*p)=H^2*dd H k p))];linear_combination i:dd H 3 (dd H 1<|(X-C r)*p)=0);rw[yw]at P;let n:C a*H-C 1*p≠0:=λh=>by rw[JK,OM,qZ]at h;apply f;rw[<-h,dd,yt,qe];ring
 refine⟨a,b,1,-r,?_,?_,n⟩;intro h;apply n;apply uE<|X_sub_C_ne_zero r;rw[(XL:b=-a*r),au,zg]at P;rw[JK];linear_combination-P;rw[zg,JK];linear_combination P
end GK
open GK
section
open MvPolynomial
namespace GK
section
variable{D:R}
section
variable{F p:oy}{o v w u h:V}{T:N Q}{W:Q->V}
lemma ip{p}(P:Bn p D)(H:D<#T)(e:∀t∈T,MY (o+t•v) p=0):al o v p=0:=zO _ (f:=λt:T=>(t:Q)) L (λt=>by rw[eA];exact E)<|by rw[Xy];exact(P.V o v).tl H
def MR(P:Bn p D)(b:al o v p≠0)(T:N Q):∃S⊆T,#T<=#S+D/\∀t∈S,MY (o+t•v) p≠0:=let d:#(T\(l (λt=>MY (o+t•v) p≠0) T))<=D:=by grind[ip]
 by grind[Iz,KF]
lemma Bs.se(b:Bs F D o v){a:Q}(A:a≠0):Bs F D o<|a•v:=⟨Ar b.1 a,λp P h=>Ar (b.2 p P λt z Z=>by rw[(by rw[JM,vM _ A]:o+t•v=o+(t/a)•a•v)]at Z⊢;exact h _ z ⟨Z.1,λc H=>Z.2 (c*a)<|by rwa[JM]at H⟩) a⟩
structure Zn(F:oy)(D:R)(o v:V)(T:N Q)(W:Q->V):Prop where
 base:al o v F=0
 mY:14*D<#T By:∀t∈T,Bs F D (o+t•v)<|W t
 y:∀t∈T,∀a:Q,W t≠a•v
namespace Ch
variable(J:Ch)
def j(s:Sn v u J.m)V(f:MY o J.H≠0)(d:Cs J.F o v w):=(by
 let⟨a,b,c,e⟩:=s w;let B:b≠0:=by intro rfl;let H:=es<|J.y d.1;rw[e,zS,dz,J.f,J.X,J.X,J.Y,Yp,au,au,zg,vP,vP,es<|J.y V,MZ,za]at H;exact d.2 a<|by rw[e,(qR.1 H).rr E];simp
 let Z:=b⁻¹;refine⟨Z*a,Z*c,Z,vZ B,?_⟩;rw[e,smul_add,smul_add,inv_smul_smul₀ B,JM,JM];abel:∃a b l:Q,l≠0/\l•w=u+a•v+b•J.m)
def fi{k:R}(d:Bn J.F D)(s:Sn v u J.m)(f:Zn J.F D o v T W)(g:al o v J.H≠0)(n:al o v (J.snd v u)≠0)(P:Bn p k)(K:k<=10*D)(i:∀(t a b:Q)(w:V),Bs J.F D (o+t•v) w->Sn v w J.m->w=u+a•v+b•J.m->MY (o+t•v) J.H≠0->MY (o+t•v) (J.snd v u)≠0->MY (o+t•v) p=0):al o v p=0:=by
 let G:=f.mY;let e:al o v _=0:=by refine ip (T:=T) (((J.b d).mul<|J.n d v u).mul P) XO λt c=>?_;rw[au,au];by_cases j:MY (o+t•v) J.H=0;simp[j];by_cases m:MY (o+t•v) (J.snd v u)=0;simp[m];let X:=f.By t c;let⟨a,b,l,L,e⟩:=J.j s (aS f.base t) j ⟨X.1,f.y t c⟩;rw[i _ _ _ _ (X.se L) (λx=>by obtain⟨r,s,t,rfl⟩:=s x;exact⟨r-s*a,s,t-s*b,e▸by module⟩) e j m,MZ]
 rw[au,au]at e;exact(qR.1 e).rl<|uZ g n
abbrev s h k p:=show _=dd _ k (al o v p)from J.aN h k p
def Fc d(s:_)(f:Zn J.F D o v T W)j n:=by let i:=J.fi d s f j n (Bn.sub (by simpa[KN]using(((J.i d v<|J.g d v v u).mul<|J.n d v u).Nl 2).mono XO)<|by simpa[KN]using(((J.g d v v u).mul<|J.g d v v u).Nl 3).mono XO) eF<|λt _ _ _ b g a k l=>J.Sz d (aS f.base t) b g a k l;let Y:=J.s f.base;rw[snd,Y]at n;apply dh j n;simp[SH,th,snd,Zm,au,zN,Y]at i;linear_combination i
def fk f(s:_)(d:Zn J.F D o v T W)i n m:=by let g:=J.fi f s d i n (J.i f v<|J.i f v<|J.g f v u u) XO<|λt _ _ _ b e a j l=>J.BC f (aS d.base t) b e a j l<|aS m t;simp[bU,th,J.s d.base]at g;exact dq i g
end Ch
end
variable{o v w u:V}{T:N Q}{W:Q->V}
def Pb v(S:N Q)(W:Q->V):=∃x:V,x 0=0/\∀t∈S,∃l a:Q,l≠0/\l•W t=x+a•v
def QB v(S:N Q)(W:Q->V):=∃x y:V,x 0=0/\y 0=0/\∃A B C:Q,∀t∈S,∃l:Q,l≠0/\l•W t=x+(-(A*t^2+B*t+C)/2)•v+t•y
namespace Ch
variable(J:Ch)
def CS(V:al o v J.F=0)(c:al o w J.F=0){a b:Q}(e:w=u+a•v+b•J.m):MY o (J.first u)=b*MY o J.H:=by let H:=es<|J.y c;simp[e,f,X,Y,Yp,au,zg,vP,es<|J.y V]at H;linear_combination H
def Cg(V:al o v J.F=0)(c:al o w J.F=0){a b:Q}e:=(by let H:=es<|J.e c;rw[show w=(1:Q)•u+a•v+b•J.m by simpa[OU]using e,J.dx,J.c u v]at H;simp[Yp,au,VB,zN,vP,es<|J.e V]at H;linear_combination H:MY o (J.snd u u)+2*a*MY o (J.snd v u)=0)
abbrev Qb p q(f:Zn J.F D o v T W)j(K:u 0=0)(y:J.m 0=0)(C:al o v (J.first u)=Polynomial.X*al o v J.H):=let R:=al o v J.H;(by
 let⟨n,x⟩:al o v (J.snd v u)=R^3/\al o v (J.th v v u)=0:=(let s:=by rw[snd,J.s f.base,C,dd,yV,Polynomial.derivative_X,qe];ring
  ZJ s<|by rw[th,J.s f.base,s];simpa using Dp _ 3 1);let⟨a,b,c,z⟩:=J.fk p q f j (n.trans_ne<|wz 3 j) x;let⟨S,B,e,G⟩:=MR (J.b p) j T;refine⟨S,B,e,u,J.m,K,y,a,b,c,?_⟩;intro t g;let V:=aS f.base t;let P:=f.By t<|B g;let⟨r,s,l,L,i⟩:=J.j q V E ⟨P.1,f.y t<|B g⟩;let M:=(P.se L).1;let h:=J.CS V M i;rw[<-eA,C,yL,yX,eA]at h;let d:=J.Cg V M i;simp[<-eA,z,n,yL,Polynomial.eval_add,Polynomial.eval_pow,yM,yX]at d;let A:r=-(a*t^2+b*t+c)/2:=by let H:=G t g;rw[<-eA]at H;apply MG<|wz 3 H;linear_combination d/2
 exact E:∃S⊆T,#T<=#S+D/\QB v S W)
def dH(f:Bn J.F D)(s:Sn v u J.m)(g:Zn J.F D o v T W)k(j:u 0=0)(V:J.m 0=0):=(by
 by_cases y:al o v (J.snd v u)=0;let x:=g;let⟨S,B,d,h⟩:∃S⊆T,#T<=#S+D/\Pb v S W:=(by rw[snd,J.s x.base]at y;let⟨c,i⟩:=Dc k y;rw[yw]at i;let⟨S,B,e,G⟩:=MR (J.b f) k T;exact⟨S,B,e,u+c•J.m,by simp[j,V],λt g=>let m:=B g;let V:=aS x.base t;let⟨a,b,l,L,j⟩:=J.j s V E ⟨(x.By t m).1,x.y t m⟩;let h:=J.CS V ((x.By t m).se L).1 j;by rw[<-eA,i,yL,yM,eA]at h;exact E⟩);exact E;let⟨a,b,c,e,l,i,z⟩:∃a b c e:Q,a*e-b*c≠0/\let K:Ch:=⟨J.F,c•u+a•J.m⟩
  al o v K.H≠0/\al o v (K.first<|e•u+b•J.m)=Polynomial.X*al o v K.H:=(let⟨a,b,c,e,t,g,d⟩:=J.Fc f s g k y;⟨a,b,c,e,t,let K:Ch:=⟨J.F,c•u+a•J.m⟩;let k:al o v K.H=Polynomial.C a*al o v J.H-Polynomial.C c*al o v (J.first u):=by simp only[K,H,first,dv,DS,au,Yp,zg,Ag];ring
  by change al o v K.H≠0/\_;refine⟨E,?_⟩;change al o v (J.first<|e•u+b•J.m)=Polynomial.X*al o v K.H;rw[k,<-g,J.f,J.X,J.X,J.Y,Yp,au,au,Ag,Ag,zg];ring⟩);let K:Ch:=⟨J.F,c•u+a•J.m⟩;let⟨S,B,d,h⟩:=K.Qb f (let n:=l;λx=>by obtain⟨r,s,t,rfl⟩:=s x;let l:=(s*a-t*c)/(a*e-b*c);let m:=(t*e-s*b)/(a*e-b*c);refine⟨r,l,m,?_⟩;calc _=r•v+(l*e+m*c)•u+(l*b+m*a)•J.m:=by rw[show l*e+m*c=s by rw[DQ,DQ,<-add_div,vI n];ring,(by rw[DQ,DQ,<-add_div,vI n];ring:l*b+m*a=t)]
   _=_:=by module) g i (by simp[j,V]) (by simp[K,j,V]) z;exact E:∃S⊆T,#T<=#S+D/\(Pb v S W\/QB v S W))
end Ch
end
variable{m:R}
abbrev BX m:=Ki 3->Ki (m+1)
def exponent(a:BX m):=KO.symm<|λi=>(a i).1
lemma eI:uj<|exponent (m:=m):=λa b h=>uX λi=>VH<|kr (KO.symm.j h) i
def cP i(n:R):Bn (X i^n) n:=by induction n with
 |zero=>exact Bn.ct 1
 |succ n h=>exact h.mul<|.oO i
def bB(a:BX m)r:Bn (Mj (exponent a) r)<|3*m:=by rw[monomial_eq,Finsupp.prod_fintype _ _ L,Fin.prod_univ_three];exact((((cP 0<|a 0).mul<|cP 1<|a 1).mul<|cP 2<|a 2).se r).mono F
def Bn.sum{a}(s:_)(f:a->oy)(h:∀i,Bn (f i) m):Bn (∑i∈s,f i) m:=by induction s using DW with
 |empty=>exact .zero _
 |@insert i s H b=>rw[UV H];exact(h i).add b
variable{J:Type*}{L:N J}
def gI(P z:J->V)(s:#L*(3*m+1)<(m+1)^3):∃F:oy,F≠0/\Bn F (3*m)/\∀i∈L,al (P i) (z i) F=0:=let R:=↥L×Ki (3*m+1);let x:R->V:=λt=>P t.1+((t.2.1:Q)•z t.1);let f:=λa t=>MY (x t)<|Mj (exponent a) 1;let⟨g,G,a,A⟩:=nY.1 (λd=>let c:=d.fintype_card_le_finrank;by rw[Module.finrank_pi]at c;simp[BX,yF,yf,R,Zy,Xy]at c;exact E:¬VL Q f);let F:oy:=∑b:BX m,Mj (exponent b) (g b);have B:=Bn.sum _ _<|λb=>bB b<|g b;⟨F,by intro h;let e:=JA (coeff<|exponent a) h;simp[F,coeff_sum,eI.eq_iff,coeff_zero]at e;exact A<|YM e,B,λi d=>zO _ (λj k e=>VH<|Qj e) (by intro t;rw[eA];simpa only[F,mD,eval_monomial,Finset.sum_apply,Pi.smul_apply,uQ,Pi.zero_apply,f,x,OM]using(kr G (⟨i,d⟩,t)))<|by rw[yf];exact ZN<|B.V _ _⟩
def eB:V:=![0,1,0]
def eD:V:=![0,0,1]
def sG{v}(h:v 0=1):Sn v eB eD:=by intro x;let Z:=x 1-x 0*v 1;let V:=x 2-x 0*v 2;refine⟨x 0,Z,V,?_⟩;ext i;simp;fin_cases i;change x 0=x 0*v 0+_*(0:Q)+_*(0:Q);rw[h];ring;change x 1=x 0*v 1+Z*1+V*0;ring;change x 2=x 0*v 2+Z*0+V*1;ring
def Bp{v}(h:v 0=1):Sn v eD eB:=λx=>let⟨a,b,c,e⟩:=sG h x;⟨a,c,b,e▸by abel⟩
def nd{o v}{F}(i:v 0=1)(h:al o v F=0)(H:d eB F=0)(e:d eD F=0):F=0:=vX λx=>let⟨a,b,c,X⟩:=sG i<|x-o;let y:=o+a•v;let w:=b•eB+c•eD;by rw[show MY x F=MY (o+a•v) F by let f:=eA y w F 0;rw[zS,dz]at f;rw[(by unfold y w;rw[OU,<-JJ x o,X];abel:x=y+(1:Q)•w),<-eA,<-f,(yN (by rw[<-AN,(show d w F=0 by grind[dv,DS]),zr]:yv (al y w F)=_)),yM,yM],aZ.1 h,zr]
end GK
namespace Sl
variable{A B T:N V}{W:N<|N V}{m:R}{p q:oy}
structure Cj(A:F0 V)(W:F0<|F0 V)(p:oy)(N:R):Prop where
 fw:#W<=N
 ma:∀B∈W,#B*N<=#A sub:∀B∈W,B⊆A
 clear:∀x∈base W,MY x p≠0
 ve:∀x∈A,MY x p≠0->x∈base W
 Ep:∀B∈W,∀T∈W,B≠T->∀(o v:V)(a b:Q),a<=b->o+a•v∈B->o+b•v∈T->∃t∈XS a b,MY (o+t•v) p=0
section
variable{N:R}
def pj(q:oy)(B:F0 V):F0<|F0 V:={l (λx=>0<MY x q) B,l (λx=>MY x q<0) B}
lemma PS(a:BS W<|λx=>MY x q)(b:B∈W)(h:T∈pj q B):2*#T<=#B/\T⊆B/\∀x∈T,MY x q≠0:=let H:=a B b;by rw[pj,Ym,jg]at h;grind
lemma Cj.sf(h:Cj A W p N)(g:BS W<|λx=>MY x q):Cj A (b0 W<|pj q) (p*q) (2*N)where
 fw:=D (D UL (ft λB _=>by grind[pj]:_<=∑C∈W,2))<|by simpa[MO]using nA 2 h.fw
 ma:=λT c=>let⟨B,H,d⟩:=Xj c;YA (nA N (PS g H d).1)<|h.ma B H
 sub:=λT c=>let⟨B,H,d⟩:=Xj c;(PS g H d).2.1.t<|h.sub B H
 clear:=λx X=>let⟨T,c,X⟩:=mm.1 X;let⟨B,H,d⟩:=Xj c;let⟨_,w,n⟩:=PS g H d;by rw[au];exact uZ (h.clear _<|mm.2 E) E
 ve:=by intro x X n;rw[au,mul_ne_zero_iff]at n;let⟨B,H,i⟩:=mm.1<|h.ve x X n.1;apply mm.2;rcases GY n.2 with e|e;exact⟨l (λy=>MY y q<0) B,Xk ⟨B,H,by simp[pj]⟩,E⟩;exact⟨l (λy=>0<MY y q) B,Xk ⟨B,H,by simp[pj]⟩,E⟩
 Ep:=by intro T c U z n o v a b f r j;let⟨B,H,d⟩:=Xj c;let⟨S,s,u⟩:=Xj z;by_cases k:B=S;subst S;let Z:=f;let⟨t,c,e⟩:∃t∈XS a b,MY (o+t•v) q=0:=(by
  let f:Continuous<|λt:Q=>MY (o+t•v) q:=by simp_rw[<-eA];exact(al o v q).continuous
  rw[pj,Ym,jg] at d u;rcases d with rfl|rfl<;>rcases u with rfl|rfl;exact E;exact intermediate_value_Ioo' Z f.continuousOn E;exact IL Z f.continuousOn E;exact E);exact E;let⟨t,c,e⟩:=h.Ep B H S s k o v a b f ((PS g H d).2.1 r)<|(PS g s u).2.1 j;exact E
def Cj.double(h:Cj A W p N)(M:N<(m+1)^3):∃(q:oy)(U:F0<|F0 V),q≠0/\Bn q (3*m)/\Cj A U (p*q) (2*N):=let⟨q,e,c,H⟩:∃p:oy,p≠0/\Bn p (3*m)/\BS W (λx=>MY x p):=(by
 let I:=Ki<|#W+1;let⟨j⟩:=Function.Embedding.nonempty_of_card_le (by simpa[I,BX,yF]using(h.fw.tl M):yD I<=yD (BX m));let g(i:I):=exponent<|j i;let G:uj g:=eI.comp j.injective;let a(x:V)(i:I):=MY x<|Mj (g i) 1;let F(x:V):Ro #W:=
   { toFun:=λv=>∑i:I,v i*a x i
     map_add':=by simp_all[Pi.add_apply,qm,sS]
     map_smul':=λc v=>by simp[VF,Mu]};let⟨v,b,d⟩:=HM F rfl<|λB b T a n=>XU λx X y=>let⟨t,H,_⟩:=h.Ep _ b _ a n x 0 0 0 eF (by simpa) (by simpa);E;let f:=∑i:I,Mj (g i) (v i);exact⟨f,λh=>b<|by ext i;let H:=JA (coeff<|g i) h;simp[f,coeff_sum,G.eq_iff,coeff_zero]at H;rw[sum_eq_single i E L]at H;exact YM H,Bn.sum _ _<|λi=>bB (j i)<|v i,let Q:=by funext x;change MY x f=∑i:I,v i*a x i;simp[f,mD,eval_monomial,a]
 by rwa[Q]⟩);⟨q,_,e,c,h.sf H⟩
end
def Jr A r:∃(W:N<|N V)(p:oy),Cj A W p ((2^r)^3)/\p≠0/\Bn p (18*2^r):=by induction r with
 |zero=>exact⟨{A},1,by constructor<;>simp,Oz,by simpa using(Bn.ct 1).mono L⟩
 |succ r o=>
  let⟨W,p,h,n,P⟩:=o;let m:=2^r;let i:2*(2*m^3)<(2*m+1)^3:=by nlinarith[zl<|m^3,zl<|m^2]
  let⟨a,X,k,f,H⟩:=h.double (m:=2*m) E;let⟨b,Y,l,g,d⟩:=H.double (m:=2*m) E;let⟨c,Z,i,j,e⟩:=d.double i;rw[Ww 2 r,(G:(2^r*2)^3=2*(2*(2*(2^r)^3)))];exact⟨Z,_,e,uZ (uZ (uZ n k) l) i,(((P.mul f).mul g).mul j).mono<|F⟩
def vt o v(B:N V):=∃t:Q,o+t•v∈B
section
variable{j:Type*}
def Tc(P Q:j->V)(L:N j)B:={i∈L|vt (P i) (Q i) B}
end
variable{U:Type*}{L J:N U}{P Q:U->V}{k:R}
def tH(P Q:U->V)x i:=∃t:R0,x=P i+t•Q i
def Gt P Q(L:N U)x:=l (tH P Q x) L
def OS(b:Bn p m)(a:∀x∈A,MY x p=0)(n:∀i∈L,al (P i) (Q i) p≠0):∑x∈A,#(Gt P Q L x)<=#L*m:=by
 simp only[Gt,FW];rw[YF];suffices∀i∈L,(∑x∈A,if tH P Q x i then 1 else 0)<=m by simpa using ft this
 intro i H;rw[<-FW];let g:=al (P i) (Q i) p;exact D (w (t:=K (λt=>P i+t•Q i) g.roots.toFinset) λx X=>by obtain⟨h,t,rfl⟩:=Qk X;exact QK ⟨t,UM.2<|(yA E).2 (by grind[eA]:_=_),rfl⟩)<|Xd.trans<|(QM _).t<|(yI _).t<|b.V ..
def UQ P Q(L:N U):=let Z:=tH P Q;∀i∈L,∀j∈L,i≠j->∀x y,Z x i->Z x j->Z y i->Z y j->x=y
def Sr(A:N V):∃X:Ro 2,Ij X (A:SZ V):=let⟨X,H,_⟩:=vd (e0 (K (λt=>t.1-t.2)<|A×ˢ A) 0) E 0 1 zT;ZG X λx h y Y e=>by by_contra n;exact H _ (Ys.2 ⟨E,QK ⟨(x,y),E,rfl⟩⟩)<|by rw[Zm,e,yu]
def lX(P Q:U->V)(X:Ro 2)t i:=P i+((t-X (P i))/X (Q i))•Q i
def Lx P Q X t(i:U):tH P Q (lX P Q X t i) i:=ZG _ rfl
lemma LX{x}{i}{X}(H:X (Q i)≠0)(h:tH P Q x i):lX P Q X (X x) i=x:=by obtain⟨t,rfl⟩:=h;simp[lX,Yp,JH,uQ,add_sub_cancel_left,vh _ H]
abbrev LR{a b c}(H:a<b)d{X Y:Ro 2}{i j}(h:Y (lX P Q X a i)<Y (lX P Q X a j))(n:Y (lX P Q X b j)<Y (lX P Q X b i)):=let g(t:R0):=Y (lX P Q X t i)-Y (lX P Q X t j);KH.1<|(KH.2 n).te<|XX<|nonneg_of_mul_nonneg_left ((by simp[g,lX,Yp,JH,uQ,vQ];ring:(g c-g b)*(b-a)=(g b-g a)*(c-b)).s▸Ye E (XY d))<|KH.2 H
def Li(h:UQ P Q L)(I:∀i∈L,Q i≠0)(A:N V)(Z:0<k):k^2*(∑x∈A,#(Gt P Q L x))<=k^2*#L+3*#A*k^3+#L^2:=by
 let W:=tH P Q;let⟨X,Y,y,G⟩:∃X Y:Ro 2,Ij X (A:SZ V)/\∀x∈A,∀i∈L,∀j∈L,i≠j->(Y (lX P Q X (X x) i)=Y (lX P Q X (X x) j)↔W x i/\W x j):=(by
  let R(i j:U):∃z,∀x,i∈L->j∈L->i≠j->W x i->W x j->x=z:=by
   by_cases M:∃y,W y i/\W y j;·let⟨y,C,d⟩:=M;exact⟨y,λx a b c u v=>h i a j b c x y u v C d⟩
   exact QA
  choose z Z using R;let⟨X,l⟩:=Sr<|nI 0<|(A∪(i0 (λt=>z t.1 t.2)<|L×ˢ L))∪i0 Q L;let o:=l.mono<|λx H=>Yt<|Vf _ H;let n (i)(C:i∈L):X (Q i)≠0:=λf=>I i C<|l (Yt<|FR _<|QF Q C)
    (Yr ..)<|f.t (zr X).s;let T (t:V×U):=lX P Q X (X t.1) t.2;let⟨Y,w⟩:=Sr<|i0 T<|A×ˢ L;refine⟨X,Y,o.mono<|λx H=>Vf _ H,?_⟩;intro x H i C j d g
  constructor;intro f;let r:=Lx P Q X (X x) i;let e:=(w (QK ⟨(x,i),ZL H C,rfl⟩)
     (QK ⟨(x,j),ZL H d,rfl⟩) f:lX P Q X (X x) i=lX P Q X (X x) j).s ▸ Lx P Q X (X x) j;exact(o (FR _<|QK ⟨(i,j),ZL C d,(Z i j _ C d g r e).s⟩) (Vf _ H)<|by rw[lX,Yp,JH,uQ,vM _<|n i C];ring) ▸ And.intro r e;rintro⟨a,b⟩;rw[LX (n _ C) a,LX (n _ d) b]);let⟨f,K,r,O⟩:∃p:N0->V,(∀i<#A,p i∈A)/\A=i0 p (fC #A)/\∀i j,i<j->j<#A->X (p i)<X (p j):=(by
  let S:=i0 X A;let e:=Fj y;let f:=S.orderEmbOfFin e;let d (i:Ki #A):∃x∈A,X x=f i:=QJ<|S.orderEmbOfFin_mem e i;choose g G a using d;let p (i:N0):=if C:i<#A then g ⟨i,C⟩ else 0;let R (i)(C:i<#A):p i∈A:=by simpa[p,C] using G ⟨i,C⟩
  let H (i)(C:i<#A):X (p i)=f ⟨i,C⟩:=by simpa[p,C] using a ⟨i,C⟩
  exact⟨p,R,Subset.antisymm (by intro z Z;let⟨i,C⟩:=(show X z∈VS f by rw[S.range_orderEmbOfFin e];exact QF _ Z);exact QK ⟨i.1,XQ i.2,y (R _ i.2) Z<|(H _ i.2).t C⟩) E,λi j c b=>by rw[H i<|c.t b,H j b];exact f.strictMono c⟩);let H (u):={i∈(fC #A)|W (f i) u};let F (i)(u):=Y<|lX P Q X (X<|f i) u;let M {u i}:i∈H u↔i<#A/\W (f i) u:=by simp[H]
 let hw (i j:N0)(ij:i<j):#{u∈L|i∈H u/\j∈H u}<=1:=vi.2 λu g v l=>let⟨g,C,a⟩:=Qk g;let⟨l,c,b⟩:=Qk l;by by_contra s;exact(O i j ij (M.1 a).1).ne<|JA X<|h u g v l s _ _ (M.1 C).2 (M.1 c).2 (M.1 a).2 (M.1 b).2
 let D (i)(u)(g:u∈L)(v)(l:v∈L)(su:AA.M H i u)(_sv:AA.M H i v)(s:u≠v):F i u=F i v↔i∈H u/\i∈H v:=by let⟨j,a,d⟩:=su.2;let C:=d.tl (M.1 a).1;exact E
 let B:=AA.nL H F;let z (u)(_:u∈L)(v)(_:v∈L)(_:u≠v):#{i∈(fC #A)|B i u v}<=1:=by
  let bA (i j:N0)(C:B i u v)(a:B j u v)(b:j<#A)(d:i<j):False:=lt_asymm (LR (O i (i+1) XO XO) (by rcases(show i+1<=j from d).eq_or_lt with rfl|e;exact eF;exact(O _ _ e b).le) C.2.2.1 C.2.2.2) a.2.2.1;exact vi.2 λi C j a=>let C:=Qk C;let⟨b,a⟩:=Qk a;Oy (JX.1<|bA j i a C.2<|XM C.1)
  <|JX.1<|bA i j C.2 a<|XM b
 let C:=AA.x (n:=#A) zT Z (λu _ i h=>(M.1 h).1) hw D z;simp at C;refine(XZ ?_).t C;simp only[Gt,FW];rw[YF];apply ft;intro u _;rw[<-FW];exact Lt (fc (t:=i0 f<|H u) λx w=>let⟨o,w⟩:=Qk w;by rw[r] at o;obtain⟨i,C,rfl⟩:=QJ o;exact QK ⟨i,ZD C w,rfl⟩) Xd
def Rc P Q(L:N U)(A:N V)k:=∀x∈A,k<=#(Gt P Q L x)
lemma UQ.sub(h:UQ P Q L)(s:J⊆L):UQ P Q J:=λi a j H=>h i (s a) j<|s H
lemma UQ.rH(h:UQ P Q L)(f:∀i∈L,Q i≠0)(d:Rc P Q L A k)(K:3<=k):#A*k^3<=343*(k^2*#L+#L^2):=by
 by_cases l:k=3;subst k;have:=(by let E(x)(X:x∈A):∃t:U×U,t∈L×ˢ L/\t.1≠t.2/\tH P Q x t.1/\tH P Q x t.2:=let⟨i,j,_,g,a,_,e,_⟩:=KZ.1 XB;⟨(i,j),ZL (ZA g)<|ZA a,e,ZB g,ZB a⟩;rcases A.eN with b|b;simp[b];let⟨x,X⟩:=b;let⟨t,_⟩:=E x X;let:Nonempty<|U×U:=⟨t⟩;choose! f c using E;rw[sq,<-Fa];exact Fo f (λy Y=>QG) λy Y z Z d=>let H:=c z Z;by rw[<-d]at H;let⟨M,n,g,a⟩:=c y Y;exact h _ QG _ QG n y z g a QG QG:#A<=#L^2);simp;omega;let r:=k/4;let e:k<=7*r:=by omega
 let c:=(S<|by simpa using ft λx X=>(by omega:4*r<=k).t XB).t<|Li h f A (by omega:0<r);calc _<=#A*(7*r)^3:=XG
  _=343*(#A*r^3):=G
  _<=343*(r^2*#L+#L^2):=QG
  _<=_:=by gcongr;omega
def cW(h:UQ P Q L)(a:∀i∈L,Q i≠0)(r:Rc P Q L A k)(K:3<=k)(l:#(Tc P Q L A)<=38*k^2):#A*k<=13377*#(Tc P Q L A):=by let J:=Tc P Q L A;apply YV (XB:0<k^2);exact ZZ<|Lt (((h.sub YD).rH E (λx X=>D XB<|w λi b=>let⟨l,H⟩:=Qk b;ZD (QH<|ZJ l<|by obtain⟨t,rfl⟩:=H;exact ZG t X) H) K))<|(by rw[sq #J];gcongr:343*(k^2*#J+#J^2)<=343*(k^2*#J+38*k^2*#J))
def BT{α}(C:N<|N α):#(base C)<=∑B∈C,#B:=UL
def AG{w:F0 V->R}{N}(M:0<N)(K:0<k)(e:∑B∈W,w B<=N*(19*k^2))(f:∀B∈W,#B*N<=#A)(G:∀B∈W,w B<=38*k^2->#B*k<=13377*w B):2*(∑B∈W,#B)*k<=#A*k+26754*(∑B∈W,w B):=by let g(B):=w B<=38*k^2;let z:=l (λB=>¬g B) W;let d:=D (by simpa using ft (s:=z)<|λB c=>(not_le.1<|show¬w B<=38*k^2 from(Qk c).2).le)<|(Xf YD).t e;let i:2*#z<=N:=jN;let J:=∑B∈(l g W),#B;let b:J+(∑B∈z,#B)=_:=Zr _ _ _;rw[<-b];nlinarith only[(by rw[Zl];refine(ft (g:=λB=>13377*w B) E).t ?_;rw[<-VF];exact S<|Xf YD:J*k<=13377*(∑B∈W,w B)),nA k (by
 apply YV M;rw[Mu,Zl];exact(NU 2<|by simpa using ft<|λB c=>f B<|ZA c).t<|by rw[<-Mu,MO #A];gcongr:2*(∑B∈z,#B)<=#A)]
end Sl
end
namespace DG
abbrev PC:=O×O
def Gn P:=∀S⊆P,2<#S->∀a b c:O,(∀z∈S,a*z+b*conj z+c=0)->a=0/\b=0/\c=0
structure Mp where
 a:O
 b:O
 c:O deriving DE
instance:CoeFun Mp<|λ_=>O->O:=⟨λf z=>f.a*z+f.b*conj z+f.c⟩
namespace Mp
def gH(f:Mp)P:=l (λz=>f z∈P) P
def g(f:Mp)P(o:PC):=l (λz=>f z∈P/\‖f z-o.2‖=‖z-o.1‖) P
def y(f:Mp)P o:f.g P o⊆f.gH P:=λz Z=>by obtain⟨h,H,-⟩:=W Z;exact QH E
end Mp
def eL(x y:PC):=‖x.1-y.1‖=‖x.2-y.2‖
end DG
namespace GK
open MvPolynomial
variable{Y:Type*}{L:N Y}{m:R}
def Me(P z:Y->V)i j(t:Q):=z i≠z j/\P i+t•z i=P j+t•z j
def My P Q(L:N Y)m:=∃i∈L,∃(S:N R0)(j:R0->Y),m<#S/\(∀t∈S,j t∈L/\Me P Q i (j t) t)/\(Pb (Q i) S (λt=>Q<|j t)\/QB (Q i) S (λt=>Q<|j t))
def mO P Q(w:(n0 L))(v:∀i∈L,Q i 0=1)iE(T:Y->N R0)(f:∀i∈L,42*m<#(T i))(l:∀i∈L,∀t∈T i,∃j∈L,Me P Q i j t):=(let⟨J,D,u,i,hi,M,s,HQ,z,G,x,y⟩:∃(J:Ch)(D:R)(u:V)(i:Y),i∈L/\D<=3*m/\Bn J.F D/\(∀j∈L,al (P j) (Q j) J.F=0)/\Sn (Q i) u J.m/\u 0=0/\J.m 0=0/\al (P i) (Q i) J.H≠0:=(by
  have f:∃n,(λn=>∃F:oy,F≠0/\Bn F n/\∀j∈L,al (P j) (Q j) F=0) n:=⟨3*m,gI P Q iE⟩;let D:=DZ f;let k:=IZ f<|gI P Q iE;let⟨F,b,U,HQ⟩:=yi f;let⟨W,a⟩:=w;let hp:0<D:=by by_contra! h;obtain⟨c,rfl⟩:=(U.mono h).t;aesop
  let l:∀w,d w F≠0->∃j∈L,al (P j) (Q j) (d w F)≠0:=λw hw=>by by_contra! H;exact aF f XO ⟨_,hw,U.y w,H⟩
  by_cases h:d eD F=0;let⟨i,hi,e⟩:=l _<|λo=>b<|nd (v W a) (HQ W a) o h;exact⟨⟨F,eB⟩,D,eD,i,hi,k,U,HQ,Bp<|v i hi,rfl,rfl,e⟩;let⟨i,hi,e⟩:=l _ h;exact⟨⟨F,eD⟩,D,eB,i,hi,k,U,HQ,sG<|v i hi,rfl,rfl,e⟩);let U:∀j∈L,Bs J.F D (P j)<|Q j:=λj b=>⟨HQ _ b,λp hp h=>ip (T:=T j) hp (by let q:=f j b;omega) λt H=>let⟨k,K,e,o⟩:=l _ b t H;h t (Q k)<|⟨by rw[o];exact aS (HQ k K) _,λa A=>let d:=kr A 0;by rw[Pi.smul_apply,uQ,v k K,v j b,Yu] at d;exact e<|by rw[A,<-d,OU]⟩⟩;let j:=λt=>if h:t∈T i then(l i hi t h).choose else i;let b (t:R0)(H:t∈T i):j t∈L/\Me P Q i (j t) t:=by simp only[j,DV H];exact E
 let n:Zn J.F D (P i) (Q i) (T i) _:=⟨HQ _ hi,Zz<|f i hi,by intro t H;obtain⟨c,-,r⟩:=b _ H;rw[r];exact(let C:=P<|j t;let O:=Q<|j t;let I:=t;⟨aS (U _ c).1 I,λp hp h=>aS ((U _ c).2 p hp λt z Z=>by rw[(show C+t•O=C+I•O+(t-I)•O by rw[qo,<-add_smul];ring_nf)] at Z⊢;exact h _ z Z) I⟩),by intro t H a A;obtain⟨c,e,-⟩:=b _ H;let d:=kr A 0;rw[Pi.smul_apply,uQ,v _ c,v i hi,Yu] at d;exact e<|by rw[A,<-d,OU]⟩;let⟨S,B,g,h⟩:=J.dH s z n y G x;⟨i,hi,S,j,Zz<|f i hi,λt H=>b t<|B H,h⟩:My P Q L m)
structure CR(L:N Y)(P Q:Y->V)(E:Y->Y->Prop)(a:Y->Y->R0):Prop where
 UN:∀i∈L,Q i 0=1
 symm:∀i∈L,∀j∈L,E i j->E j i
 t:∀i∈L,∀j∈L,E i j->Me P Q i j (a i j)
 inj:∀i∈L,∀j∈L,E i j->∀k∈L,E i k->a i j=a i k->j=k
def eC(L:N Y)(E:Y->Y->Prop):R:=∑i∈L,#(l (E i) L)
variable{P Q:Y->V}{E:Y->Y->Prop}{a:Y->Y->R0}
def CR.r(h:CR L P Q E a){i}(g:i∈L):eC L E<=eC (e0 L i) E+2*#(l (E i) L):=let S:=e0 L i;let c:=zb i L;let H:#(l (E i) S)<=#(l (E i) L):=XG;by unfold eC;rw[<-add_sum_erase L _ g,nN rfl (λj J=>let b:_↔_:=⟨h.symm j (c J) i g,h.symm i g j<|c J⟩;by grind[filter_insert,xF]:∀j∈S,#(l (E j) L)=#(l (E j) S)+if E i j then 1 else 0),sS];grind[FW]
def CI(h:CR L P Q E a)(p:4*#L<=m^2)(w:¬My P Q L m):eC L E<=84*m*#L:=by induction L using EO with
 |_ L r=>by_cases q:L.Nonempty;let⟨i,o,D⟩:∃i∈L,#(L.filter<|E i)<=42*m:=(by by_contra! g;exact w<|mO P Q q h.UN (by nlinarith[nA (3*m+1) p,zl<|m^3]) _ (by intro i o;exact(Fj<|λj b k d=>h.inj _ o _ (W b).1 (W b).2 _ (W d).1 (W d).2)▸g i o)<|λi o t T=>by obtain⟨j,b,rfl⟩:=QJ T;grind[h.t i o j (W b).1 (W b).2]);let b:=JV o;let s:=b.1;let l:=r _ b ⟨λi o=>h.UN i<|s o,λi o j J=>h.symm i (s o) j<|s J,λi o j J=>h.t i (s o) j<|s J,λi o j J H k b=>h.inj i (s o) j (s J) H k<|s b⟩ QG<|λ⟨j,J,S,g,d,G,B⟩=>w ⟨j,b.1 J,S,g,d,λt T=>QG,B⟩;let A:=h.r o;rw[(Bo o).s,Za,Yu];omega;simp[fy.1 q,eC]
end GK
open Complex (I)
namespace DG
def MF(x:PC):O:=(x.1+x.2)/2
def tn(x:PC):O:=I*(x.2-x.1)/2
def pos(x:PC):GK.V:=![0,(MF x).re,(MF x).im]
def vl(x:PC):GK.V:=![1,(tn x).re,(tn x).im]
def FL(x:GK.V):O:=⟨x 1,x 2⟩
@[simp] theorem oz x:pos x 0=0:=rfl
@[simp] theorem vz x:vl x 0=1:=rfl
@[simp] theorem fP x:FL (pos x)=MF x:=rfl
@[simp] theorem fv x:FL (vl x)=tn x:=rfl
lemma fa x y:FL (x+y)=FL x+FL y:=rfl
lemma fl(a:Q)x:FL (a•x)=(a:O)*FL x:=by apply kC<;>simp[FL]
def fE{x y}(h:x 0=y 0)(e:FL x=FL y):x=y:=by ext i;fin_cases i;exact h;exact JA Complex.re e;exact JA Complex.im e
lemma lO x:x.1=MF x+I*tn x:=by grind[MF,tn,KI]
lemma ro x:x.2=MF x-I*tn x:=by grind[MF,tn,KI]
abbrev MT:=GK.Me pos vl
variable{x y:PC}{s t:Q}
abbrev me(h:MT x y t):=by simpa[fa,fl,fP,fv]using(JA FL h.2)
lemma Mr(h:MT x y t):tn y-tn x≠0:=λe=>h.1<|fE rfl (qZ.1 e).s
lemma MM(h:MT x y t)(H:MT x y s):t=s:=by grind[Jj,Mr h,me h,me H]
lemma eE(h:MT x y t):y.1-x.1=(-(t:O)+I)*(tn y-tn x)/\y.2-x.2=(-(t:O)-I)*(tn y-tn x):=by grind[lO y,lO x,me h,ro y,ro x]
def Md(h:MT x y t):eL y x:=by rw[eL,(eE h).1,(eE h).2,Nk,Nk,<-(by simp[qD]:conj (-(t:O)+I)=-(t:O)-I),Gj]
def om h(e:x≠y):=(by refine⟨?_,fE L<|by simpa[fa,fl,fP,fv]using h⟩;intro H;let v:tn x=tn y:=JA FL H;grind[lO,ro,Ix,va]:MT x y t)
lemma iM{S:N Q}{j}(h:∀t∈S,MT x (j t) t):Ij j (S:SZ Q):=λt T u H e=>MM (h t T) E
lemma SL{u}{l a:Q}(b:u 0=0)(h:l•vl y=u+a•vl x):(l:O)*(tn y-tn x)=FL u:=by let e:=kr h 0;simp[Pi.smul_apply,Pi.add_apply,uQ,vz,Yu,b,za]at e;subst a;let H:=JA FL h;grind[fa,fl,fv]
def PF{S}(g:(n0 S)){j:Q->PC}(h:∀t∈S,MT x (j t) t)(B:GK.Pb (vl x) S<|λt=>vl<|j t):∃f:Mp,∀t∈S,f (j t).1=(j t).2:=by let⟨u,k,i⟩:=B;let b:=FL u/conj (FL u);let q:b*conj (FL u)=_:=vM _<|YM<|let⟨t,T⟩:=g;let⟨l,a,L,e⟩:=i t T;(SL k e)▸uZ (oZ.2 L) (Mr<|h t T);refine ZG ⟨0,b,x.2-b*conj x.1⟩ λt T=>?_;let⟨l,a,L,e⟩:=i t T;let n:=SL k e;let⟨c,d⟩:=eE<|h t T;let H:=JA (conj) (by rw[c,<-n];ring:(l:O)*((j t).1-x.1)=(-(t:O)+I)*FL u);simp at H;apply uE<|oZ.2 L;let Y:=-(t:O)-I;linear_combination b*H-(d▸n▸G:(l:O)*((j t).2-x.2)=Y*FL u)+Y*q
end DG
namespace DG
def FT(S:N Q)(f:Q->O):=∃A B C:O,∀t∈S,f t=A*(t:O)^2+B*t+C
def Fd(p q r s:Ki 3->O):∃a b c e:O,(a≠0\/b≠0\/c≠0\/e≠0)/\∀i,a*p i+b*q i+c*r i+e*s i=0:=by
 let h:¬VL O (![p,q,r,s]):=λo=>let n:=o.fintype_card_le_finrank;by simp at n
 let⟨g,G,i,o⟩:=nY.1 h;refine⟨g 0,g 1,g 2,g 3,?_,?_⟩;by_contra! h;apply o;let⟨d,k,l,m⟩:=h;fin_cases i;exact d;exact k;exact l;exact m;intro j;let H:=kr G j;rw[Fin.sum_univ_four]at H;exact H
def fD{S}{p q r s}(P:FT S p)(i:FT S q)(j:FT S r)(k:FT S s):∃a b c e:O,(a≠0\/b≠0\/c≠0\/e≠0)/\∀t∈S,a*p t+b*q t+c*r t+e*s t=0:=by let⟨A,B,C,P⟩:=P;let⟨D,E,F,i⟩:=i;let⟨G,H,K,j⟩:=j;let⟨L,M,N,k⟩:=k;let⟨a,b,c,e,n,g⟩:=Fd ![A,B,C] ![D,E,F] ![G,H,K] ![L,M,N];let h:a*A+b*D+c*G+e*L=0:=g 0;let d:a*B+b*E+c*H+e*M=0:=g 1;let f:a*C+b*F+c*K+e*N=0:=g 2;refine⟨a,b,c,e,n,λt T=>?_⟩;rw[P t T,i t T,j t T,k t T];linear_combination(t:O)^2*h+(t:O)*d+f
end DG
open DG
namespace Sl
variable{L:F0 PC}{N:R}{i j:PC}{x:V}
lemma lA(h:tH DG.pos vl x i):x=DG.pos i+x 0•vl i:=by obtain⟨t,rfl⟩:=h;simp
lemma mG(H:tH DG.pos vl x i)(h:tH DG.pos vl x j)(n:i≠j):MT i j<|x 0:=by apply om _ n;simpa[fa,fl,fP,fv]using JA FL<|(lA H).s.t<|lA h
def unique L:UQ DG.pos vl L:=λi _ j _ n x y H h K J=>(lA H).t<|(MM (mG H h n)<|mG K J n)▸(lA K).s
lemma DB{A}(R:Rc DG.pos vl L A 2)(P:#L<=N^2)(Z:¬My DG.pos vl L (2*N)):#A<=168*N*#L:=by
 let O:=tH DG.pos vl;let H(x)(r:x∈A):∃i j:PC,i∈L/\j∈L/\O x i/\O x j/\i≠j:=let⟨i,m,j,J,w⟩:=qi.1<|R x r;by grind[W m,W J]
 choose! f g z using H;let E(i j:PC):=∃x∈A,(f x=i/\g x=j)\/(f x=j/\g x=i);choose! b C using(λi j u=>u:∀i j,E i j->∃x∈A,(f x=i/\g x=j)\/(f x=j/\g x=i));let u(i j:PC)(h:E i j):i∈L/\j∈L/\O (b i j) i/\O (b i j) j/\i≠j:=QG;let F:=CI (by constructor;exact λ_ _=>rfl;exact QG;intro i _ j _ e;grind[mG];intro i _ j _ e c _ d Q;let M:=(lA (u _ _ e).2.2.1).t<|Q.s▸(lA (u _ _ d).2.2.1).s;grind:CR L DG.pos vl E<|λi j=>b i j 0) jN Z;rw[(G:84*(2*N)=168*N)]at F;let T:=L.sigma<|λi=>l (E i) L;let S:#T=eC L E:=by simp[T,xi,eC];exact nN rfl λa _=>JA _<|by ext;simp only[FN]
 exact(Fo (λx=>(⟨f x,g x⟩)) (by intro x r;grind) λx r y Y k=>let⟨m,J,o,K,w⟩:=z x r;have v:=z y Y;have B:f x=f y:=JA Sigma.fst k;by rw[<-B,<-(QG:g x=g y)]at v;exact unique L _ m _ J w _ _ o K v.2.2.1 v.2.2.2.1).t<|S.le.trans F
end Sl
open Sl
namespace Dv
open MvPolynomial
variable{L R:F0 PC}{i j:PC}{x u:V}{A:F0 V}{N D k:N0}{p:oy}{J:Ch}
def iN x i:=tH DG.pos vl x i
def lI p i:=al (pos i) (vl i) p=0
def sL i u j:=∃t:Q,MT i j t/\∃c a:Q,c≠0/\c•vl j=u+a•vl i
def Lm L N:=∀i∈L,∀u:V,u 0=0->#(l (sL i u) L)<=N
lemma Lm.sub(h:Lm L N)(s:R⊆L):Lm R N:=λi a u H=>(w<|UF _ s).t XB
def lI.r(P:lI p i)(h:iN x i):=(lA h).s▸aS P _
def cf(s:Sn (vl i) u J.m)(o:lI J.F i)(d:lI J.F j)(h:iN x i)(X:iN x j)(f:i≠j)(n:MY x J.H≠0):∃a b c:Q,c≠0/\c•vl j=u+a•vl i+b•J.m/\MY x (J.first u)=b*MY x J.H/\MY x (J.snd u u)+2*a*MY x (J.snd (vl i) u)=0:=let Z:=o.r h;let⟨a,b,c,g,e⟩:=J.j s Z n<|⟨d.r X,λa H=>let b:=kr H 0;by simp at b;exact(mG h X f).1<|by rw[H,<-b,OU]⟩;⟨a,b,c,g,e,J.CS Z (Ar (d.r X) c) e,J.Cg Z (Ar (d.r X) c) e⟩
abbrev sx L x:=Gt DG.pos vl L x
def bL k s:=min k<|s-2
def Cv P(n:¬lI p i)(X:∀x∈A,iN x i/\MY x p=0):=(by by_contra! h;apply n;refine ip (T:=K (λx=>x 0) A) P (by rwa[Fj<|λx h y k e=>(lA (X _ h).1).t<|by rw[e];exact(lA (X _ k).1).s]) λt b=>?_;apply ZK b;intro x a;exact(lA (X x a).1)▸E:#A<=D)
def oE k L x:=bL k #(sx L x)^2
lemma gu(h:Lm L N)(s:∀i∈L,Sn (vl i) u J.m)(d:u 0=0)(e:J.m 0=0)(P:Bn J.F D)(a:∀x∈A,MY x J.H≠0)(c:∀i∈L,lI J.F i)(b:∀i∈L,¬lI J.H i):∑x∈A,oE k L x<=#L*(3*D*k+N):=by let G(x:V)(i:PC):=i∈sx L x/\2<#(sx L x);let B(i:PC):={x∈A|G x i};calc
 _<=∑x∈A,∑i∈L,if G x i then bL k #(sx L x)else 0:=by apply ft;intro x _;rw[<-kF,Fq,nK];by_cases g:2<#(sx L x);rw[(by ext i;simp only[FN,G,g,and_true];exact QZ λf=>ZA f:f0 (G x) L=_),oE,sq];exact Zj<|(zh ..).t<|EY ..;grind[oE,bL]
 _=∑i∈L,∑x∈B i,bL k #(sx L x):=by rw[YF];simp[B,kF]
 _<=∑n∈L,(3*D*k+N):=ft λi f=>let E:=B i;let F:=s i f;let R:=λx X=>a x (Qk X).1;let S:=f;let T:=c;let z:=b i f;let b':=λx X=>ZB X;by
  by_cases U:lI (J.snd (vl i) u) i;let⟨w,hw,g⟩:∃w:V,w 0=0/\∀x,iN x i->MY x J.H≠0->∀j,iN x j->lI J.F j->i≠j->sL i w j:=(by
   unfold lI at U z;rw[Ch.snd,J.s<|T i S]at U;let⟨c,f⟩:=Dc z U;rw[yw]at f;refine⟨u+c•J.m,by simp[d,e],?_⟩;intro x h q j X r g;obtain⟨a,b,l,y,Q,C,-⟩:=cf F (T i S) r h X g q;exact⟨_,mG h X g,l,a,y,by rw[Q,MG q<|(by rw[lA h,<-eA,f,yL,yM,eA]:_=c*MY x J.H).s.t C];abel⟩);exact Lt ((let m:∀x∈E,i∈sx L x:=λx R=>(b' x R).1;let I:∀x∈E,∀j∈sx L x,i≠j->sL i w j:=λx a j c r=>g x (Qk (b' x a).1).2 (R x a) j (Qk c).2 (T j (Qk c).1) r;by let B (x:V):=e0 (sx L x) i;calc
    _<=∑x∈E,#(B x):=ft λx a=>by unfold B bL;rw[zF<|m x a];omega
    _=#(b0 E B):=(BU<|λx a y b n=>XU λj H c=>let H:=Ys.1 H;n<|unique L i S j (Qk H.2).1 H.1.s x y (Qk<|m x a).2 (Qk H.2).2 (Qk<|m y b).2 (Qk (Ys.1 c).2).2).s
    _<=_:=(fc λj H=>let⟨x,m,H⟩:=Xj H;by grind[Qk (Ys.1 H).2,(Ys.1 H).1.s]).t<|h i S w hw))<|qa ..;let y:#E<=3*D:=by refine Cv (J.n P ..) U λx a=>?_;let⟨b,Q⟩:=b' x a;let⟨j,g,l,e,n,o,q⟩:∃j∈sx L x,∃l∈sx L x,i≠j/\i≠l/\j≠l:=(by obtain⟨j,h,l,H,e⟩:=qi.1 (by rw[zF b];omega);exact QG);exact⟨ZB b,(let p:=ZB b;let v:=(ZB g);let B:=(ZB e);let C:=R _ a;by
   let⟨a,b,c,M,g,Q,K⟩:=cf F (T i S) (T j (Qk g).1) p v n C;let⟨r,F,t,Z,O,w,Y⟩:=cf F (T i S) (T l (Qk e).1) p B o C;by_contra W;rw[(MG C<|Q.s.t w),(MG W<|by linear_combination (K-Y)/2:a=r),<-O] at g;have d:c=t:=by simpa using kr g 0
   subst t;exact(mG v B q).1<|smul_right_injective _ M g)⟩
  calc _<=∑ _x∈E,k:=ft λx _=>min_le_left ..
   _=#E*k:=ZS
   _<=_:=(Zj y).t<|VN ..
 _=_:=ZS
def cU L P a:=show∑x∈A,oE k L x<=(∑x∈A,oE k (l (lI p) L) x)+#{i∈L|¬lI p i}*(2*D*k)by
 let R:=l (lI p) L;let S:={i∈L|¬lI p i};let e(x:V):#(sx R x)+#(sx S x)=#(sx L x):=by simp only[sx,Sl.Gt,R,S,FW];exact Zr ..
 let C:=∑x∈A,#(sx S x);let g:C<=#S*D:=OS P a<|λi n=>(W n).2;calc
  _<=∑x∈A,(oE k R x+#(sx S x)*(2*k)):=by apply ft;intro x _;let H:=e x;exact(let a:=bL k<|#(sx L x);let b:=bL k<|#(sx R x);let e:b<=a:=by unfold a b bL;omega
   (by generalize h:a-b=d;rw[(F:a=b+d)];ring:a^2=b^2+(a-b)*(a+b)).le.trans<|Nj (NB (by unfold a b bL;omega)<|by unfold a b bL;omega) _)
  _=(∑x∈A,oE k R x)+C*(2*k):=by rw[sS,Zl]
  _<=_:=jN
lemma Gf(h:Lm L N)(P:Bn p D)(n:p≠0)(f:∀x∈A,MY x p=0):∑x∈A,oE k L x<=#L*(5*D*k+N):=by induction D generalizing A p L with
 |zero=>let⟨a,c⟩:=P.t;simp[(QA:A=∅)]|succ D z=>
  let R:=l (lI p) L;have r:R⊆L:=YD;have g:#R+#{i∈L|¬lI p i}=#L:=cA ..;have o:∑x∈A,oE k R x<=#R*(5*(D+1)*k+N):=by
   rcases R.eN with b|b;simp[b,oE,bL,sx,Sl.Gt];have X:∀i∈R,lI p i:=λ_ s=>ZB s;let⟨u,v,y,V,w,q⟩:∃u v:V,u 0=0/\v 0=0/\(∀i∈R,Sn (vl i) u v)/\d v p≠0:=(by let⟨i,s⟩:=b;by_cases h:d eD p=0;exact⟨eD,eB,rfl,rfl,λ_ _=>Bp<|vz _,λe=>n<|nd (vz _) (X i s) e h⟩;exact⟨eB,eD,rfl,rfl,λ_ _=>sG<|vz _,h⟩);let J:Ch:=⟨p,v⟩;let j:=h.sub r;have c:∑x∈A,oE k R x<=(∑x∈l _ A,oE k (l (lI J.H) R) x)+#{i∈R|¬lI J.H i}*(5*(D+1)*k+N):=(by
    let B:={x∈A|MY x J.H=0};let Z:={x∈A|¬MY x J.H=0};let S:={i∈R|¬lI J.H i};let T:=cU (k:=k) (A:=B) R (J.b P)<|λ_ X=>(W X).2;let e:∑x∈Z,oE k R x<=#S*(3*(D+1)*k+N):=by
     let b:∑x∈Z,oE k R x=∑x∈Z,oE k S x:=nN rfl λx e=>let Q:sx R x=sx S x:=by ext i;simp only[sx,Sl.Gt,S,FN];exact⟨λ⟨s,c⟩=>ZJ ⟨s,λb=>(W e).2<|es<|b.r c⟩ c,λj=>ZJ j.1.1 j.2⟩
      by rw[oE,oE,Q]
     rw[b];exact gu (j.sub YD) QA y V P (λ_ e=>(W e).2) QA<|λ_ s=>(W s).2
    rw[<-(Zr _ _ _:(∑x∈B,oE k R x)+∑x∈Z,oE k R x=∑x∈A,oE k R x)];exact(NJ T e).t<|Iq<|by unfold S;ring);refine c.t ?_;have s:=z (A:={x∈A|MY x J.H=0}) ((h.sub r).sub
   <|KF (lI J.H) R) (P.y v) q<|λ_ X=>(W X).2;have T:#(l (lI J.H) R)+#{i∈R|¬lI J.H i}=#R:=cA ..;rw[<-T,qm];exact E
  refine(cU L P f).t ?_;rw[<-g,qm];exact E
def BR(h:Lm L N)(n:Rc DG.pos vl L A k)(K:3<=k)(r:N0)(c:N<=2^r*k)(a:2^r*k<=2*N)(f:#L<=N^2):#A*k^2<=1016868*#L*N:=by
 have z:=unique L;have y:∀i∈L,vl i≠0:=λ_ _ e=>by have:=kr e 0;simp at this
 have f:=f.t<|Nw c 2;by_cases e:r=0;subst r;simp only[wZ,OM]at f a;apply NN _ (F:0<k);grind[((z.rH y n K).t<|NU 343<|Nj
   (show#L^2<=k^2*#L by rw[sq #L];gcongr) _),NU (#L*k) a,zl<|#L*N*k];let⟨o,p,d,T,P⟩:=Jr A r;let m:=2^r;have g:2<=m:=Nat.one_lt_pow F XD;let w(B:F0 V):=#(Tc DG.pos vl L B);have b:∑B∈o,#(Tc DG.pos vl L B)<=#L*((18*2^r)+1):=(by simp only[Tc,FW];rw[YF];simpa using ft (s:=L)<|λi _=>show(∑B∈o,if vt (DG.pos i) (vl i) B then 1 else 0)<=(18*2^r)+1 by rw[<-FW];exact(let D:=18*2^r;let O:=d;let I:=DG.pos i;let v:=vl i;by let R:=(al I v p).roots.toFinset;let r:=(QM _).t<|(yI _).t<|P.V I v;let H:=l (vt I v) o;choose! f g using show∀B∈H,∃t:Q,I+t•v∈B from λ_ u=>(W u).2;let j(B):=#(l (λt=>t<f B) R);let C (B)(u:B∈H)(T)(c:T∈H)(n:B≠T)(k:f B<=f T):j B<j T:=let b:=(W u).1;let⟨t,K,a⟩:=O.Ep _ b _ (W c).1 n I v _ _ k (g B u)<|g T c;card_lt_card<|(ssubset_iff_of_subset E).2<|⟨t,QH ⟨(UM.2<|(yA<|λa=>O.clear _ (mm.2 ⟨B,b,g B u⟩)<|aZ.1 a _).2 (by rw[eA,a]:_=_)),K.2⟩,λe=>E⟩;rw[<-Yc<|D+1];exact Fo j (λB _=>XQ<|ZN<|YE.t r) λB b T d a=>E));have q:=Lt b<|S (by change 18*m+1<=19*m;omega);have C:=AG bP (F:0<k) (ZW<|q.t<|ZT f) d.ma
 <|λB G=>cW z y (λx X=>n x<|(d.sub B G) X) K;let U:={x∈A|MY x p=0};let Z:=U;have Y:#U*k^2<=9*(#L*(5*(18*2^r)*k+N)):=(by let Z:=U;let H:=Gf (k:=k) (A:=Z) h P T<|λ_ X=>(W X).2;calc _=_:=by simp[Z]
   _<=∑x∈Z,9*oE k L x:=ft λx X=>let H:k<=#(sx L x):=n x (W X).1;(Nw (show k<=3*bL k #(sx L x) by unfold bL;omega) 2).t<|by rw[uw];exact eF
   _<=_:=by rw[<-VF];exact S H);have M:=(fc<|by intro x X;by_cases e:MY x p=0;exact Vf _<|QH<|ZJ X e;exact FR _<|d.ve x X e).t<|YG.t<|Nj
   (BT o) _;nlinarith only[nA (k^2) M,Y,nA k C,nA k<|(S b).t<|by change 2*(#L*(18*m+1))<=#L*(37*m);rw[Xu];exact S F,(by
  rw[Mu,Mu];exact S<|S a:#L*(37*m)*k<=#L*(37*(2*N))),NU #L a,zl<|#L*N]
def ir(h:Lm L N)(d:Rc DG.pos vl L A k)(K:2<=k)(e:k<=N)(c:#L<=N^2)f:=(by
 rcases K.eq_or_lt with b|b;subst k;have:=DB d c f;linarith[this,zl #A];let⟨r,H,a⟩:∃r:N0,N<=2^r*k/\2^r*k<=2*N:=(by let H:∃r:N0,N<=2^r*k:=⟨N,(Yw).le.trans<|NQ _ F⟩;refine⟨DZ H,yi H,?_⟩;rcases(Nat.eq_zero_or_eq_succ_pred _|>.imp_right λh=>ZG _ h:DZ H=0\/∃r,DZ H=r+1)with a|⟨r,a⟩;rw[a,wZ,OM];omega;rw[a,Ww];grind[DZ]);exact BR h d b r H a c:#A*k^2<=1016868*#L*N)
end Dv
namespace Sl
variable{X:N O}{L:N PC}{i:PC}
structure Tw(J:O->O):Prop where
 j:∀z w,‖J z-J w‖=‖z-w‖
 k:∀f:Mp,∃g:Mp,∀z:O,f z=J (g z)
variable{J:O->O}
lemma Tw.inj(h:Tw J):uj J:=λz w e=>qZ.1<|Kz.1<|by rw[<-h.j,e,yu,Xz]
lemma ti:Tw id:=⟨ZS,QA⟩
def tw:Tw (conj:O->O):=⟨λz w=>by rw[<-Zm,Gj],λf=>⟨⟨conj f.b,conj f.a,conj f.c⟩,λz=>by simp;ring⟩⟩
lemma Tw.neg(h:Tw J):Tw<|λz=>-J z:=⟨λz w=>by rw[(G:-J z- -J w=J w-J z),h.j,Nv],λf=>let⟨g,Z⟩:=h.k ⟨-f.a,-f.b,-f.c⟩;⟨g,λz=>(Z z)▸G⟩⟩
def wS(J:O->O)(i:PC):PC:=(i.1,J i.2)
lemma Tw.b(h:Tw J):uj<|wS J:=λ_ _ e=>Ix (Prod.mk.inj e).1<|h.inj (Prod.mk.inj e).2
def Tw.d(c:Tw J)(H:i∈K (wS J) L)(s:L⊆X×ˢ X):i.1∈X/\∃z∈X,J z=i.2:=by apply ZK H;exact λt h=>let a:=QV<|s h;⟨a.1,t.2,a.2,rfl⟩
end Sl
namespace Dv
variable{x u:V}
lemma TH{x}(o:u 0=0):∃f:Mp,∀j,sL x u j->f j.1=j.2:=by by_cases U:FL u=0;exact⟨⟨0,0,0⟩,λj⟨t,h,l,a,g,e⟩=>(uZ (oZ.2 g) (Mr h)<|(SL o e).t U).elim⟩;let b:=FL u/conj (FL u);refine ZG ⟨0,b,x.2-b*conj x.1⟩ λj w=>?_;let⟨t,h,l,a,g,e⟩:=w;let n:=SL o e;let⟨c,d⟩:=eE h;let H:=JA (conj) (by rw[c,<-n];ring:(l:O)*(j.1-x.1)=(-(t:O)+I)*FL u);simp at H;apply uE<|oZ.2 g;linear_combination b*H-(d▸n▸G:(l:O)*(j.2-x.2)=(-(t:O)-I)*FL u)+(-(t:O)-I)*(vM _<|YM U:b*conj (FL u)=_)
end Dv
namespace DG.Ci
open Matrix
abbrev V:=Ki 3->O
abbrev M:=Matrix (Ki 3) (Ki 3) O
def PO(z:O):V:=![z,conj z,1]
def t(Q:M)z:=PO z⬝ᵥ Q*ᵥ PO z=0
def k (F Q : M) : M := Fᵀ * Q * F
lemma g{Q} (h : Q.IsSymm) F :
    (k F Q).IsSymm := by
  show (k F Q)ᵀ = k F Q
  rw [k, xT, xT, transpose_transpose, h.eq, VM]
lemma U F Q(v w:V):v⬝ᵥ(k F Q)*ᵥ w=F*ᵥ v⬝ᵥ Q*ᵥ F*ᵥ w:=by rw[k,<-VV,<-VV,rx,vecMul_transpose]
lemma Pu F Q:(k F Q).det=F.det^2*Q.det:=by rw[k,det_mul,det_mul,det_transpose];ring
variable{P S:N O}
def o(h:Gn P)(s:S⊆P)(c:2<#S)(u:V)(d:∀z∈S,u⬝ᵥ PO z=0):u=0:=by let⟨H,a,b⟩:=h S s c (u 0) (u 1) (u 2) (λz Z=>by simp_all[PU,PO,Ov,qo]);funext i;fin_cases i;exact H;exact a;exact b
lemma FM(h:Gn P)(s:S⊆P)(e:2<#S):∃(F:M)(x:Ki 3->O),IsUnit F.det/\(∀i,x i∈S)/\∀i j,F j i=PO (x i) j:=by let⟨x,y,z,X,c,d,Y,Z,H⟩:=KZ.1 e;let u:=![x,y,z];let F:=Matrix.of λj i=>PO (u i) j;refine⟨F,u,?_,?_,λi j=>rfl⟩;rw[<-UD,<-vecMul_injective_iff_isUnit];intro a b B;change a ᵥ*F=b ᵥ*F at B;let A(i:Ki 3):=kr (by rw[sub_vecMul,B,yu]:(a-b) ᵥ*F=0) i;apply qZ.1;apply o h (S:={x,y,z});grind;simp[Y,Z,H];intro p f;simp at f;rcases f with rfl|rfl|rfl;exact A 0;exact A 1;exact A 2;intro i;fin_cases i;exact X;exact c;exact d
abbrev PG{Q F:M}{x:Ki 3->O}(v:∀z∈S,t Q z)(h:∀i,x i∈S)(p:∀i j,F j i=PO (x i) j)(i:Ki 3):=let H:=U F Q (Pi.single i 1)<|Pi.single i 1;by rw[(by funext j;simp[xV,p]:F*ᵥ Pi.single i 1=PO (x i)),v _<|h i]at H;exact YM H
lemma Dd{A:M}(s:A.IsSymm)(z:∀i,A i i=0):A.det=2*A 0 1*A 0 2*A 1 2:=by rw[det_fin_three,z,z,z,s.apply 0 1,s.apply 0 2,s.apply 1 2];ring
abbrev FO{A:M}s z(d:A.det=0):=(by rw[Dd s z]at d;rcases qR.1 d with h|h;rcases qR.1 h with h|h;exact⟨![0,0,2],![A 0 2,A 1 2,0],λw=>by simp[xV,PU,Ov,z,s.apply 0 1,s.apply 0 2,s.apply 1 2,(qR.1 h).rl L];ring⟩;exact⟨![0,2,0],![A 0 1,0,A 1 2],λw=>by simp[xV,PU,Ov,z,s.apply 0 1,s.apply 0 2,s.apply 1 2,h];ring⟩;exact⟨![2,0,0],![0,A 0 1,A 0 2],λw=>by simp[xV,PU,Ov,z,s.apply 0 1,s.apply 0 2,s.apply 1 2,h];ring⟩:∃(u v:V),∀w:V,w⬝ᵥ A*ᵥ w=(u⬝ᵥ w)*(v⬝ᵥ w))
def NL(h:Gn P)(H:S⊆P)(e:4<#S)(u v:V)(c:∀z∈S,(u⬝ᵥ PO z)*(v⬝ᵥ PO z)=0):u=0\/v=0:=by let g:=λz=>u⬝ᵥ PO z=0;let d:=cA (s:=S) g;by_cases a:2<#(l g S);exact Or.inl<|o h E a u E;right;apply o h (YD.t H) XB;intro z Z;grind[W Z]
def Nn(h:Gn P)(s:S⊆P)(c:4<#S){Q}(q:Q.IsSymm)(b:∀z∈S,t Q z)(n:Q≠0):Q.det≠0:=let⟨J,x,f,X,p⟩:=FM h s F;λd=>let⟨u,v,H⟩:=FO (g q J) (PG b X p) (by rw[Pu,d,MZ]);let K:=J⁻¹;let e(w:V):=by let a:=H<|K*ᵥ w;rwa[U,VV,mul_nonsing_inv J f,one_mulVec,rx u,rx v]at a
 n<|(λ(z:∀v:V,v⬝ᵥ Q*ᵥ v=0)=>(by ext i j;let p:=z<|Pi.single i 1+Pi.single j 1;rw[mulVec_add,BP,VP,VP,z _,z _]at p;simp[q.apply i j]at p;exact p:Q=0)) λw=>by rw[e];rcases(NL h s c _ _<|λz Z=>by rw[<-e];exact b z Z)with h|h<;>simp[h]
def Of h(s:S⊆P)c{F:M}{x:Ki 3->O}(f:IsUnit F.det)(X:∀i,x i∈S)p{Q:M}q v n:=show k F Q 0 1≠0 from λe=>(by rw[Pu];exact uZ (wz _ f.ne_zero)<|Nn h s c q v n:(k F Q).det≠_)<|by rw[Dd (g q F)<|PG v X p,e];ring
def pO(h:Gn P)(s:S⊆P)(d:4<#S){Q R:M}(q:Q.IsSymm)(r:R.IsSymm)(v:∀z∈S,t Q z)(w:∀z∈S,t R z)(n:Q≠0):∃c:O,R=c•Q:=by
 let⟨J,x,f,X,p⟩:=FM h s F;let c:=k J R 0 1/k J Q 0 1;refine⟨c,qZ.1 ?_⟩;let V:=R-c•Q;let Z(z)(A:z∈S):t V z:=by grind[t,sub_mulVec,smul_mulVec,Kb,ZP,smul_zero,zR]
 by_contra H;let K:=Of h s d f X;apply K p (r.sub<|q.smul c) Z H;rw[(by grind[k,Zb,xL,sW,KM]:k J V=k J R-c•k J Q),Matrix.sub_apply,xm,uQ,(rfl:c=_),vM _<|K p q v n,yu]
end DG.Ci
namespace DG
namespace Mp
def t(f:Mp):=(f.b=0/\‖f.a‖=1)\/(f.a=0/\‖f.b‖=1)
def mX(f:Mp):=f.a≠0/\f.b≠0
def j(f:Mp)P o:=K f<|f.g P o
end Mp
end DG
namespace DG.Ci
open Matrix
def h(f:Mp):M:=!![f.a,f.b,f.c;conj f.b,conj f.a,conj f.c;0,0,1]
def m(z:O):M:=let Z:=conj z;!![0,1,-Z;1,0,-z;-Z,-z,2*z*Z]
def X(f:Mp):=f.a*conj f.a-f.b*conj f.b
def se(f:Mp):=f.a*conj f.a+f.b*conj f.b
def y(f:Mp)(o:PC):M:=k (h f) (m o.2)-m o.1
def Y(f:Mp)(o:PC):M:=k (h f).adjugate (m o.1)-(X f^2)•m o.2
lemma u f z:h f*ᵥ PO z=PO (f z):=by funext i;fin_cases i<;>simp[xV,PU,PO,h,Ov]<;>ring
lemma Ld f:(h f).det=X f:=by simp[det_fin_three,h,X]
def jr f:conj (X f)=X f:=by simp[X,Zm,au];ring
lemma j z w:PO w⬝ᵥ m z*ᵥ PO w=2*(‖w-z‖:O)^2:=by
 let h:(w-z)*conj (w-z)=_:=by rw[Ej,ox,kR]
 simp[PO,m,xV,PU,Ov];rw[Zm]at h;linear_combination 2*h
def p z : (m z).IsSymm := by
  show (m z)ᵀ = m z
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
def SS f o:(y f o).IsSymm:=(g (p _) _).sub<|p _
def tM f o:(Y f o).IsSymm:=(g (p _) _).sub<|(p _).smul _
lemma n f o:k (h f) (Y f o)=-(X f^2)•y f o:=by
 let x(F Q:M):k F _=F.det^2•Q:=by rw[(by simp[k,xT,VM]:k F (k F.adjugate Q)=k (F.adjugate*F) Q),adjugate_mul,k,transpose_smul,transpose_one,KM,xL,Matrix.one_mul,Matrix.mul_one,JM,sq]
 let sub(F Q R:M)(c:O):k F (Q-c•R)=k F Q-c•k F R:=by grind[k,Zb,xL,sW,KM]
 rw[Y,sub,x,Ld,y,neg_smul,smul_sub,VE]
lemma Se{f}{P}{o}{z}(h:z∈f.g P o):t (y f o) z:=by rw[t,y,sub_mulVec,Kb,U,u,j,j,(ZB h).2,yu]
def Te{f}{P}{o}{z}(Z:z∈f.j P o):t (Y f o) z:=by apply ZK Z;intro x X;unfold t at*;rw[<-u,<-U,n,smul_mulVec,ZP,(Se X),smul_zero]
lemma z f o:y f o 0 0=2*f.a*conj f.b:=by simp[y,k,h,m,xM,Ov];ring
lemma c f o:y f o 1 1=2*f.b*conj f.a:=by simp[y,k,h,m,xM,Ov];ring
lemma x f o:y f o 0 1=se f-1:=by simp[y,k,h,m,se,xM,Ov];ring
lemma e f o:Y f o 1 1=-2*f.a*f.b:=by simp[Y,k,h,m,Mf,xM,Ov];ring
lemma TA f o:Y f o 0 1=se f-X f^2:=by simp[Y,k,h,m,Mf,se,xM,Ov];ring
lemma Z f o:y f o 0 0*y f o 1 1=se f^2-X f^2:=by rw[z,c,se,X];ring
lemma TP f o:Y f o 0 0*Y f o 1 1=se f^2-X f^2:=by rw[(λf o=>(by simp[Y,k,h,m,Mf,xM,Ov];ring:Y f o 0 0=-2*conj f.a*conj f.b)),e,se,X];ring
lemma PN{f}(h:f.mX):se f^2-X f^2≠0:=by rw[<-Z f (0,0),z,c];exact uZ (uZ (uZ L h.1)<|(Vz _).2 h.2)<|uZ (uZ L h.2)<|(Vz _).2 h.1
def SO{f}(H:f.mX)o:y f o≠0:=λh=>PN H<|(Z f o)▸h▸L
lemma dt{f}(d:X f≠0)o:(Y f o).det=-(X f^4)*(y f o).det:=let e:=JA Matrix.det<|n f o;by rw[Pu,Ld,Mq,yf]at e;grind[uE,wz]
private theorem Ju{a b d e:O}(A:a≠0)(D:d≠0)(r:conj d=d)(S:conj e=e)(hp:b^2=a^2)(q:b^3*d^4=a^3*e^4):b=a/\e^2=d^2:=by
  obtain⟨x,X⟩:=Oj.1 r;obtain⟨y,Y⟩:=Oj.1 S;rw[X,Y]at q⊢;rw[X]at D;have n:x≠0:=by exact_mod_cast D
  rcases qQ.1 hp with h|h
  · rw[h]at q;have u:=uE (wz _ A) q;have t:x^4=y^4:=by exact_mod_cast u
    refine⟨h,?_⟩;have r:(x^2)^2=(y^2)^2:=by simpa[<-wU]using t
    have S:=(qE (qg x)<|qg y).1 r;exact_mod_cast S.s
  · rw[h]at q;have u:(x:O)^4=-(y:O)^4:=by
      apply uE<|wz 3 A
      linear_combination-q
    have t:x^4=-y^4:=by exact_mod_cast u
    have H:0<x^4:=by positivity
    linarith[show 0<=y^4 by positivity]
private theorem rz{a x y D:O}(A:a≠0)(n:x^2-D≠0)(hp:y^2-D=a^2*(x^2-D))(u:y-1=a*(x-1))(v:y-D=a*(x-D)):a=1:=by
  have h:(a-1)*(D-1)=0:=by linear_combination v-u
  rcases qR.1 h with h|h;·exact qZ.1 h
  · have e:=qZ.1 h
    subst D;have X:x-1≠0:=by
      intro X;apply n;rw[qZ.1 X]
      norm_num
    apply qZ.1;apply uE<|uZ A X
    linear_combination((y+1+a*(x-1))*u-hp)/2
variable{P:N O}
def No(h:Gn P){S}(s:S⊆P)(k:2<#S)(Q:M)(q:Q.IsSymm)(n:Q.det≠0)(v:V)(m:v 2=0)(l:∀z∈S,(PO z+v)⬝ᵥ Q*ᵥ (PO z+v)=PO z⬝ᵥ Q*ᵥ PO z):v=0:=by
 let K:=Q*ᵥ v;let w:=K;let W(z)(Z:z∈S):2*(w⬝ᵥ PO z)+(w⬝ᵥ v)=0:=let H:=l z Z;by rw[mulVec_add,BP,VP,VP,rx v,<-mulVec_transpose,q.eq,YP (PO z) K,YP v K]at H;linear_combination H
 let⟨a,b,c⟩:=(h _ s k (2*w 0) (2*w 1) (2*w 2+w⬝ᵥ v)<|by intro z Z;let H:=W z Z;simp[PU,PO,Ov]at H⊢;linear_combination H);let d:=(qR.1 a).rl L;let e:=(qR.1 b).rl L;apply(mulVec_injective_iff_isUnit.2<|(UD Q).2<|isUnit_iff_ne_zero.2 n);rw[mulVec_zero];show w=0;funext i;fin_cases i;exact d;exact e;exact(by simpa[PU,Ov,d,e,m]using c)
end DG.Ci
namespace DG
def QO(S:N O)a:=∃r c d e:O,∀z∈S,a*z^2+conj a*conj z^2+c*z+d*conj z+e+r*z*conj z=0
section
variable{S P:N O}
def qN{A B C D E}(h:∀z∈S,‖A*z+B*conj z+C‖=‖D*z+E‖):QO S<|A*conj B:=by
 let V:=conj C;refine⟨A*conj A+B*conj B-D*conj D,A*V+C*conj B-D*conj E,B*V+C*conj A-E*conj D,C*V-E*conj E,λz Z=>?_⟩;let e:(A*z+B*conj z+C)*conj _=(D*z+E)*conj (D*z+E):=by rw[Ej,Ej,ox,ox,h z Z]
 simp at e⊢;linear_combination e
abbrev Mp.e(f:Mp)P o:=let V:=conj f.a;(let d:=V*f.a-f.b*conj f.b;qN λz Z=>by obtain⟨x,h,rfl⟩:=QJ Z;rw[(show V*f x+-f.b*conj (f x)+(-(V*f.c)+f.b*conj f.c-d*o.1)=d*(x-o.1)by simp;ring),(G:d*f x+-d*o.2=d*(f x-o.2)),Nk,Nk,(ZB h).2]:QO (f.j P o) _)
end
instance:Inhabited Mp:=⟨⟨0,0,0⟩⟩
def MP P m:=l (λx=>∃f:Mp,∃o:PC,f.mX/\m<#(f.g P o)/\f x.1=x.2)<|P×ˢ P
end DG
namespace DG.Ci
open Matrix
def tQ{α}{S}(z:α->O)(h:∀i∈S,∀j∈S,(z i)^2=(z j)^2):#(K z S)<=2:=by rcases S.eN with H|⟨i,hi⟩;simp[H];exact(w (λJ W=>E:K z S⊆{z i,-z i})).t<|by simpa using(je (z i) {-z i})
end DG.Ci
namespace Dv
section
variable{P S T:N O}{a b c:O}{m:R}
def Th P m:=∀S⊆P,m<6*#S->∀a b c:O,(∀z∈S,a*z+b*conj z+c=0)->a=0/\b=0/\c=0
def tZ(t:2<#T)(p:∀z∈T,a*z^2+b*z+c=0):a=0/\b=0/\c=0:=YQ<|KZ.1 t
def Th.p(h:Th P m)(n:S⊆P)(o:m<3*#S)(J:a≠0)(q:QO S a):Gn S:=by
 intro T M K u v w j;by_cases V:v=0;let⟨x,B,y,Y,L⟩:=qi.1 (F:1<#T);grind;let s:=-u/v;let t:=-w/v;let l(z)(Z:z∈T):conj z=s*z+t:=YQ<|j z Z;let⟨r,c,d,e,q⟩:=q;let b:=(starRingEnd ℂ) a;let g:∀z∈S,(-s*z+1*conj z+-t)*((b*s+r)*z+b*conj z+(b*t+d))=0:=(let⟨H,i,j⟩:=tZ (a:=a+b*s^2+r*s) (b:=2*b*s*t+c+d*s+r*t) (c:=b*t^2+d*t+e) K (by
  intro z Z;grind[M Z,q z<|M Z,l z Z]);λz Z=>by linear_combination q z Z-z^2*H-z*i-j);let A(z:O):=-s*z+1*conj z+-t=0;let D:6*#(f0 A S)<=m:=by by_contra! H;exact Oz (h _ E H (-s) 1 (-t) E).2.1
 let R:=#{z∈S|¬A z};let G:6*R<=m:=by by_contra! H;exact J<|YM (h _ E H _ (conj a) _<|λz Z=>(qR.1<|g z<|ZA Z).rl (W Z).2).2.1
 let:#(f0 A S)+R=#S:=cA A;omega
end
variable{P:N O}{m:R}{j:Q->PC}{x:PC}{U:N Q}
lemma fY(s:Th P m)(B:∀t∈U,(j t).1∈P)(y:m<#(K (λt=>(j t).1) U))(l:Q->Q)(L:∀t∈U,l t≠0)(q:FT U<|λt=>l t)(n:FT U<|λt=>(l t:O)*(j t).1)(r:FT U<|λt=>(l t:O)*(j t).2):∃f:Mp,∀t∈U,f (j t).1=(j t).2:=by
 let⟨a,b,c,e,w,u⟩:=fD n (let⟨A,B,C,e⟩:=n;⟨conj A,conj B,conj C,QA⟩:FT U<|λt=>conj<|(λt=>↑(l t)*(j t).1) t) q r;let p:∀t∈U,a*(j t).1+b*conj (j t).1+c+e*(j t).2=0:=λt i=>let h:=u _ i;by simp at h;grind[L t i,oZ.2<|L t i]
 let v:e≠0:=by intro rfl;obtain⟨rfl,rfl,rfl⟩:=s _ (Yg.2 B) F a b c E;simp at w
 refine⟨⟨-a/e,-b/e,-c/e⟩,λt i=>?_⟩;change-a/e*(j t).1+-b/e*conj (j t).1+-c/e=(j t).2;field_simp;linear_combination-(p t i)
def qT(s:Th P m)n w(h:∀t∈U,MT x (j t) t)(d:GK.QB (vl x) U<|λt=>vl<|j t):=(by
 let⟨u,v,y,V,A,B,C,G⟩:=d;let l:=λt:Q=>-(A*t^2+B*t+C)/2;let J:∀t∈U,l t≠0/\(l t:O)*(tn (j t)-tn x)=FL u+(t:O)*FL v:=by intro t H;let⟨z,Z,i⟩:=G t H;let q:=kr i 0;simp only[Pi.smul_apply,Pi.add_apply,uQ,vz,y,V,za,dz,Yu,MZ]at q;subst z;refine ZJ Z ?_;let p:=JA FL i;simp only[fa,fl,fv]at p;change(l t:O)*tn (j t)=FL u+(l t:O)*tn x+(t:O)*FL v at p;linear_combination p
 let r:FT U<|λt=>l t:=by refine⟨-(A:O)/2,-(B:O)/2,-(C:O)/2,λt _=>?_⟩;unfold l;push_cast;ring
 let⟨a,b,c,i⟩:=r;exact fY s n w l E E ⟨a*x.1-FL v,b*x.1-FL u+I*FL v,c*x.1+I*FL u,λt H=>by linear_combination(l t:O)*(eE<|h t H).1+(-(t:O)+I)*(J t H).2+x.1*(i t H)⟩<|⟨a*x.2-FL v,b*x.2-FL u-I*FL v,c*x.2-I*FL u,λt H=>by linear_combination(l t:O)*(eE<|h t H).2+(-(t:O)-I)*(J t H).2+x.2*(i t H)⟩:∃f:Mp,∀t∈U,f (j t).1=(j t).2)
end Dv
namespace DG
def cY z:=I*(z+1)/(z-1)
variable{z:O}
lemma ca(Z:‖z‖=1)(e:z≠1):((cY z).re:O)=cY z:=Complex.conj_eq_iff_re.1<|by rw[cY,map_div₀,au,Yp,Zm,JK,JI];grind[qV,(λ(h:‖z‖=1)=>(by rw[Ej,ox,h,OG,CW]:z*conj z=1))]
def cj{w}(Z:z≠1)(W:w≠1)(h:cY z=cY w):z=w:=by grind[cY,qV,uE,UI]
end DG
open Sw.Mt hiding PC
section
namespace Sl
variable{L:N PC}{i:PC}{j:O->O}{f g:MC}
def TM(g:MC):=(cY g.1).re
def Gs g:=DG.pos (0,g.2)+TM g•vl (0,g.2)
lemma ie g:Gs g 0=TM g:=by simp[Gs]
abbrev tj(c:UN f)(G:UN g)H a(h:Gs f=Gs g):=show f=g by let t:=JA (λx:V=>x 0) h;simp[ie]at t;let b:=JA FL h;simp[Gs,fa,fl,fP,fv,MF,DG.tn,t]at b;refine Ix (cj H a<|(ca c H)▸(ca G a)▸JA _ t)<|uE (λe=>have:=JA Complex.re e;by simp at this:1+(TM g:O)*I≠0) ?_;linear_combination 2*b
def tU(u:UN g)n(h:At g i.1=i.2):=show tH DG.pos vl (Gs g) i from⟨TM g,fE (by simp[ie])<|by simp[Gs,fa,fl,fP,fv,TM,MF,DG.tn];rw[ca u n,cY];grind[At,KI]⟩
def Ht(j:O->O)(L:N PC)g:={i∈L|At g i.1=j i.2}
def MA(h:Tw j)u n L:=(Fo _ (λi a=>let H:=W a;QH ⟨E,tU u n H.2⟩) h.b.injOn:#(Ht j L g)<=#(Gt DG.pos vl (K (wS j) L)<|Gs g))
def mc j(L:N PC)J:={z∈L.offDiag|∃g:MC,UN g/\z∈(d0<|Ht j L g)/\#(Ht j L g)<=J}
end Sl
namespace Dv
variable{X:N O}{L:N PC}{i:PC}{x:V}{j:O->O}{g:MC}
def Iw(P:N O):=∀c∈P,∀d:Q,#{x∈P|‖x-c‖=d}<=3
end Dv
end
namespace Dv
variable{P:N O}{J:O->O}{D:N Q}{C n:R}
def Dt.wS(h:Dt P D n C)(H:Tw J):Dt (K J P) D n C:=⟨(Dj _ H.inj).t h.iE,by intro x a y d;apply ZK a;intro x M;apply ZK d;intro y e;rw[H.j];exact h.cQ x M y e,h.pos,h.ma,λc l x a y d f=>by obtain⟨c,o,rfl⟩:=QJ l;obtain⟨x,M,rfl⟩:=QJ a;obtain⟨y,e,rfl⟩:=QJ d;rw[H.j,H.j]at f;grind[h.d c o x M y e f]⟩
end Dv
namespace Dv.Ey
variable{α J:Type*}
def sM[DE J](S:N α)(F:α->J):={z∈(S×ˢ S)|F z.1=F z.2}
lemma cL[DE J]S(F:α->J):#S^2<=#(K F S)*#(sM S F):=by
 let L:=K F S;let G:=λi=>l (λx=>F x=i) S;let z:=L.sigma<|λi=>G i×ˢ G i;let c:#z<=#(sM S F):=by refine Fo (λt:(_:J)×α×α=>t.2) (λ⟨i,x,y⟩T=>let X:=QV (Zt.1 T).2;let⟨a,h⟩:=W X.1;let⟨b,H⟩:=W X.2;QH E) ?_;rintro⟨i,t⟩T⟨j,u⟩d(e:t=u);aesop
 exact(Vq F S)▸(by grind[qM]:_<=#L*∑i∈L,#(G i)^2).t (XZ<|D (by simp only[z,xi,Fa,sq,GJ]) c)
end Dv.Ey
namespace Dv
variable{G:Type*}[AK G][DE G]{x:O}
def Ew{α}{V}(a:α->α)(h:∀x∈V,∀y∈V,x=y\/x=a y):#V<=2:=by by_contra! v;grind[UH.1 v]
namespace Rn
abbrev U:=Additive Circle
def χ(x:U):O:=x.toMul
lemma inj:uj χ:=Circle.coe_injective.comp Additive.toMul.j
@[simp] lemma zero:χ 0=1:=rfl
@[simp] lemma add u v:χ (u+v)=χ u*χ v:=Circle.coe_mul ..
@[simp] lemma neg u:χ (-u)=conj (χ u):=Circle.coe_inv_eq_conj _
@[simp] lemma sub u v:χ (u-v)=χ u*conj (χ v):=by rw[qD,add,neg]
@[simp] lemma norm x:‖χ x‖=1:=Circle.norm_coe _
def db(p:O):U:=if h:p=0 then 0 else Additive.ofMul (⟨p/(‖p‖:O),mem_sphere_zero_iff_norm.2<|by simp[h]⟩:Circle)
end Rn
end Dv
namespace Dv
variable{P:N O}{j:O->O}{n r m b:R}
lemma lT:WT lg QT QT:=tendsto_atTop.2 λm=>by filter_upwards[Fy<|2^m]with n h;solve_by_elim[Nat.le_succ_of_le,Nat.le_log_of_pow_le]
lemma oY a d:∀ᶠ n:R in QT,(a*lg n)^d<=n:=by filter_upwards[lT.e<|Fy<|2*a^d,lT.e<|by filter_upwards[(tendsto_pow_const_div_const_pow_of_one_lt (d+1) (hN:(1:Q)<2)).e<|gt_mem_nhds (hN:(0:Q)<1)]with s h;exact Qh<|(div_lt_one L).1 h|>.le,KT 0]with n hi hp H;apply YU (L:0<2);rw[uw,<-Mu];exact(v hi).t<|(Uw ..).ge.t<|hp.t<|by rw[lg,Uw];exact S<|Zp _ H.ne'
def RB P m:=∀c:O,∀t:Q,#{x∈P|‖x-c‖=t}<=m
section
variable{S:N O}
def RQ{m}(p:RB P m)(v:S⊆P)(o:m<#S)r c e(q:conj r=r)(f:∀z∈S,r*z*conj z+c*z+conj c*conj z+e=0):r=0:=by
 by_contra h;let u:=-conj c/r;let a:=by simpa[au,zg,JE,q]using JA (conj:O->O) (E:r*u=-conj c)
 let T:∀z∈S,r*((z-u)*conj (z-u))=r*u*conj u-e:=λz Z=>YQ<|f z Z;let⟨x,J⟩:=XE (F:0<#S);exact o.ng<|(w<|λz Z=>ZD (v Z)<|have Q:=uE h<|(T z Z).t (T x J).s;by rw[Ej,Ej,Kj,ox,ox]at Q;exact(qE bP bP).1 Q).t<|p ..
end
def BH(j:O->O):=j=id\/j=conj
def lP n:0<lg n:=EU _
def mL a b:lg (a*b)<=lg a+lg b:=by apply QY;by_cases h:a*b=0;rw[h,gZ];exact XB;apply IX h;rw[Xw];exact Nat.mul_lt_mul_of_lt_of_lt (NV F a)<|NV F b
end Dv
namespace Dv
variable{P:N O}{f g:Mp}{o:PC}
section
open Matrix DG.Ci
def jl(h:Gn<|f.j P o)(j:f.mX)H:=show X f≠0 from λD=>j.2<|neg_eq_zero.1 (h _ (Subset.refl _) H (conj f.a) (-f.b) (f.b*conj f.c-conj f.a*f.c)<|λz Z=>by apply ZK Z;intro x _;simp;grind[X]).2.1
structure Cm(P:N O)(f g:Mp)(o p:PC):Prop where
 s:Gn<|f.g P o
 i:Gn<|f.j P o
 KR:Gn<|g.j P p
 left:f.mX
 right:g.mX
 a:4<#(f.g P o∩g.g P p)ran:4<#(f.j P o∩g.j P p)
variable{p:PC}
abbrev Cm.V(r:Cm P f g o p):=jl r.i r.left<|Xt (LZ F r.ran)<|w jb
abbrev Cm.nJ(r:Cm P f g o p):=let Q:=Y f o;let V:=y f o;let c(H G d)(e:X g≠0)(s:V.det≠0){a:O}{b:O}(q:y g p=a•V)(r:Y g p=b•Q):=(show y g p=V/\Y g p=Q/\X g^2=X f^2 by
 have P:se g^2-X g^2=a^2*(se f^2-X f^2):=by rw[<-Z g p,<-Z f o,q,xm,xm,uQ,uQ];ring
 let t:=dt e p;rw[r,q,Mq,Mq,yf,dt d]at t;let h:b^3*X f^4=a^3*X g^4:=by grind[MG]
 let⟨rfl,j⟩:=Ju (λn=>by rw[n,zS]at q;exact SO G p q) d (jr f) (jr g) (MG (PN H)<|by rw[<-P,<-TP g p,<-TP f o,r,xm,xm,uQ,uQ];ring) h;let u:se g-1=b*(se f-1):=by rw[<-x g p,<-x f o,q,xm,uQ]
 let v:se g-X g^2=b*(se f-X f^2):=by rw[<-TA g p,<-TA f o,r,xm,uQ]
 grind[rz,OU,PN]);show _/\_ by
 let i:=jl r.KR r.right (o:=p)<|Xt (LZ (B:2<4) r.ran)<|w Zh;let v:=λz(h:z∈f.g P o∩g.g P p)=>Se (jF.1 h).1;let J:=SO r.left o;let n:=Nn r.s jb r.a (SS f o) v J;let u:Q≠0:=by
  let u:Q.det≠0:=by rw[dt<|r.V];grind[r.V]
  grind[det_zero]
 let⟨a,A⟩:=pO r.s jb r.a (SS f o) (SS g p) v (λz h=>Se (jF.1 h).2) J;let⟨b,W⟩:=pO r.i jb r.ran (tM f o) (tM g p) (λz h=>Te (jF.1 h).1) (λz h=>Te (jF.1 h).2) u;exact c r.left r.right r.V i n A W
lemma Cm.eq(r:Cm P f g o p)(A:g.a=f.a):g=f:=by
 let⟨s,H,J⟩:=r.nJ;have B:=let j:-2*g.a*g.b=-2*f.a*f.b:=by rw[<-e f o,<-e g p,H]
  by rw[A]at j;exact uE (uZ L r.left.1) j
 let v:=![g.c-f.c,conj g.c-conj f.c,0];have h:=by apply No r.i XB (Xt (LZ F r.ran)<|w jb) (Y f o) (tM f o) (by rw[dt<|r.V];exact uZ (gz.2<|wz _<|r.V)<|Nn r.s XB (Xt r.a<|w jb) (SS f o) (λ_ h=>Se h)<|SO r.left o) v rfl;intro z h;apply ZK h;intro x _;rw[(by funext i;fin_cases i<;>simp[PO,v,A,B]:PO (f x)+v=PO (g x)),<-u g,<-u f,<-U,<-U,<-H,n,H,n,s,J]
 have:=qZ.1<|kr h 0;cases f;cases g;simp_all only
def Fu{F}(o:Mp->PC)(i:∀f∈F,∀g∈F,Cm P f g (o f)<|o g):#F<=4:=by
 let D:=tQ X λf h g J=>(i g J f h).nJ.2.2;suffices l:#F<=2*#(K X F)by omega
 apply fB;intro d _;let H(f)(h:f∈({f∈F|X f=d})):=W h;rw[<-Fj<|λf h g J j=>(i g E f E).eq j];apply tQ;intro f h g J;let Z:=conj f.b;exact(let a:=o g;let p:=o f;let r:=i g (H g J).1 f (H f h).1;let b:=(H f h).2.t (H g J).2.s;by
  let⟨s,t,_⟩:=r.nJ;let h:se f-1=se g-1:=by rw[<-x g a,<-x f p,s]
  apply MG<|uZ r.left.2<|(Vz (conj:O→+*O)).2 r.left.2;calc _=-(2*f.a*Z)*(-2*f.a*f.b)/4:=(by
   grind[se,X]:f.b*Z=g.b*conj g.b)▸G
   _=_:=(by rw[<-z g a,<-z f p,s]:2*f.a*Z=2*g.a*conj g.b)▸(by rw[<-e g a,<-e f p,t]:-2*f.a*f.b=-2*g.a*g.b)▸G)
end
open DG.Ci
end Dv
open Dv
namespace Cr.Tr
variable{X P:F0 O}{L:F0 PC}{k m N J r:R}{i:PC}{U:O->O}{F:F0 MC}
def cV(L:F0 PC)(a:Mp)o:={i∈L|a i.1=i.2/\eL i o}
def LA L m:=∀a o,#(cV L a o)<=m
def uL{a:Mp}(h:Tw U)(d:i∈K (wS U) L):∃(g:Mp)(o:PC),∀j∈K (wS U) L,a j.1=j.2->eL j i->j∈K (wS U) (cV L g o):=by let⟨g,G⟩:=h.k a;apply ZK d;exact λo _=>⟨g,o,λj b e H=>by obtain⟨l,c,rfl⟩:=QJ b;refine QF _<|QH ⟨c,h.inj<|(G _).s.t e,?_⟩;change‖l.1-o.1‖=‖U l.2-U o.2‖at H;rwa[h.j]at H⟩
def LA.V(h:Tw U)(c:LA L m)(M:m<=N):Lm (K (wS U) L) N:=λi n u q=>let⟨f,d⟩:=TH (x:=i) q;let⟨a,o,e⟩:=uL (a:=f) h n;D (w (t:=K (wS U) _) λj H=>let⟨t,p,_⟩:=ZB H;e j (ZA H) E<|Md p)<|Xd.trans<|(c a o).t M
def LA.Gc(h:Tw U)(Q:Iw X)(G:Th X m)(s:L⊆X×ˢ X)(v:LA L m)(W:3<=m)(V:2*m<=N):=(by
 rintro⟨i,C,S,a,y,c,e⟩;let⟨_,o,b,O⟩:=h.d C s;let k:=c;let B:#S<=3*#(K (λt=>(a t).1) S):=(by
  choose! g G using λt T=>(h.d (k t T).1 s).2;apply fB;exact λz _=>(Fo g (λt T=>let⟨H,b⟩:=Qk T;ZD ((G t H).1)<|by rw[<-b,<-h.j,O,(G t H).2];exact(Md (k t H).2).s)<|λt T s u n=>(iM<|λt T=>(k t T).2) (Qk T).1 (Qk u).1 E).t<|Q o b ‖z-i.1‖);let d(t)(H:t∈S):=(c t H).2;let⟨f,Y⟩:=(by rcases e with q|u;exact PF (XE XO) d q;exact qT G (λt H=>(h.d (c t H).1 s).1) XO d u:∃f:Mp,∀t∈S,f (a t).1=(a t).2);let⟨g,p,Z⟩:=uL (a:=f) h C;let H:K a S⊆K _ _:=λx M=>ZK M λt H=>Z _ (c t H).1 (Y t H)<|Md<|d t H;let z:=(w H).t<|Xd.trans<|v g p;rw[Fj<|iM d]at z;omega:¬My DG.pos vl _ (2*N))
def LA.si(h:Tw U)(o:Iw X)G s c(M:3<=m)d(p:#L<=N^2)K(e:k<=N)(u:∀g∈F,UN g)(a:∀g∈F,g.1≠1)(q:∀g∈F,k<=#(Sl.Ht U L g)):=by
 let H:#(i0 (wS U) L)=#L:=Dj _ h.b;let n:Rc DG.pos vl _ (i0 Gs F) k:=λz Z=>by obtain⟨g,G,rfl⟩:=QJ Z;exact(q _ G).t<|MA h E E L
 simpa[H,Fj<|λf b g G=>tj E E E<|a _ G]using ir (LA.V h c XO) n K e XO<|LA.Gc h o G s c M d
lemma LA.Y{r:R}(h:Tw U)(C:Iw X)(G:Th X m)(s:L⊆X×ˢ X)(o:LA L m)(M:3<=m)(c:2*m<=N)(p:#L<=N^2)(u:∀g∈F,UN g)(b:∀g∈F,#(Sl.Ht U L g)<=2^r):∑g∈F,#(d0<|Sl.Ht U L g)<=8134944*#L*N*r:=by induction r generalizing F with
 |zero=>rw[MZ];apply Iq;grind[Sl.Ht,wZ,QD,Jz,Nat.sub_eq_zero_of_le,nA]
 |succ r D=>let x(g):=2^r<#(Sl.Ht U L g);let A:=l x F;let H:=D (F:=(l (λg=>¬x g) F)) E E;let k:=2^r+1;let j:=A;let Z:=o;let q:=c;let Q:=(have:0<2^r:=bP;XO:2<=2^r+1);let v:∀g∈j,UN g:=λg e=>u g<|ZA e;let n:∀g∈j,k<=#(Sl.Ht U L g):=λg e=>(W e).2;let a:#j*k^2<=2033736*#L*N:=(by
  rcases j.eN with y|⟨g,d⟩;simp[y];have e:k<=N:=(n g d).t<|(let t:=v g d;(by
   let⟨a,_,A⟩:∃f:Mp,#(Ht U L g)<=#(f.g X (0,f 0))/\∀i∈Ht U L g,f i.1=i.2:=(let⟨f,b⟩:=h.k ⟨g.1,0,g.2⟩;let e(z):At g z=U (f z):=by simpa[At]using b z
    let H(i)(d:i∈Ht U L g):f i.1=i.2:=h.inj<|(e i.1).s.t (W d).2;⟨f,Fo QP (λi d=>let A:=QV<|s (W d).1;QH ⟨A.1,(H _ d).s▸A.2,by rw[<-h.j,<-e,<-e,pR t]⟩)<|λi d j J a=>E,H⟩);rcases(Sl.Ht U L g).eN with x|⟨o,O⟩;simp[x];exact(w λj b=>QH ⟨(W b).1,A _ b,by unfold eL;rw[<-h.j j.2 o.2,<-(W b).2,<-(W O).2,pR t]⟩).t<|Z a o:_<=_)).t XO;let B:={f∈j|¬f.1≠1};have o:=LA.si h C G s Z M q p Q e E (λf H=>(W H).2)<|λf H=>n f<|ZA H;have b:#(K (-·) B)*k^2<=1016868*#L*N:=by
    refine LA.si h.neg C G s Z M q p Q e (λa c=>ZK c λf H=>by simpa[UN] using v f (W H).1) ?_ ?_;intro a c;apply ZK c;exact λf H=>by norm_num[(not_not.1 (W H).2)]
    intro a c;apply ZK c;exact λf H=>(n _ (W H).1).t<|w λi z=>QH ⟨(W z).1,by change At (-f) i.1=-U i.2;rw[<-(W z).2];simp[At];ring⟩
  rw[Dj _ gj] at b;rw[<-(cA _:#({f∈j|f.1≠1})+#B=#j),qm];exact E);let d:∑g∈A,#(d0<|Sl.Ht U L g)<=8134944*#L*N:=ZW<|Lt (Lt (Lt (ft λg e=>by rw[QD,<-sq];exact(EY ..).t<|ZQ<|b _<|ZA e)<|Iq<|(by simp;ring:∑O∈A,(2^(r+1))^2=_))<|(by gcongr;omega:4*(#A*(2^r)^2)<=_))<|(S a:4*(#A*(2^r+1)^2)<=_);rw[<-Zr F x];exact E
lemma LA.lH{J:R}(h:Tw U)(p:Iw X)(G:Th X m)(s:L⊆X×ˢ X)(c:LA L m)(M:3<=m)(b:2*m<=N)(d:#L<=N^2):#(mc U L J)<=8134944*#L*N*(xo 2 J+1):=by let H(z)(Z:z∈mc U L J):∃g:MC,UN g/\z∈(d0<|Sl.Ht U L g)/\#(Sl.Ht U L g)<=J:=(W Z).2;choose! f a using H;refine(w<|λz Z=>Xk ⟨f z,QF _ Z,(a z Z).2.1⟩).t<|UL.trans<|LA.Y h p G s c M b d (λg G=>YQ<|QJ G) ?_;grind[NV]
def br P m:=P×ˢ P\MP P m
def bb(s:L⊆br P m):L⊆P×ˢ P:=λ_ h=>ZV<|s h
def Lo d(a:L⊆br P m)(p:∀f:Mp,f.t->#{i∈L|f i.1=i.2}<=m):=(by
 intro f o;by_contra! h;let A:m<#(f.g P o):=h.te (Fo QP (by intro i n;let⟨H,e,q⟩:=W n;let x:=QV<|bb a H;exact QH ⟨x.1,E,e▸q.s⟩) λi n j c e=>by grind[W n,JA f e,W c]);rcases(let t:=A;show f.t\/f.mX by
  by_cases v:f.mX;exact Or.inr v
  left;let A:=f.a;let B:=f.b;let C:=f.c-o.2;let l:A*conj B=0:=by by_cases h:f.a=0;simp[A,h];simp[B,(by_contra<|λd=>v<|ZJ h d)]
  let q:A*conj A+B*conj B-1=0:=by
   apply RQ d YD t _ (A*conj C+C*conj B+conj o.1)<|C*conj C-o.1*conj o.1;simp[MO];intro z Z;let p:(A*z+B*conj z+C)*conj (A*z+B*conj z+C)=(z-o.1)*conj (z-o.1):=by rw[Ej,Ej,ox,ox,show‖A*z+B*conj z+C‖=‖z-o.1‖by rw[<-add_sub_assoc];exact(ZB Z).2]
   simp at p⊢;linear_combination p-z^2*l-(conj z)^2*(by simpa[MO]using JA (conj:O->O) l:B*conj A=0)
  let u(z:O)(h:z*conj z=1):‖z‖=1:=by rw[Ej,<-CW,Kj,ox]at h;nlinarith[nZ z]
  by_cases h:A=0;exact Or.inr E;let e:B=0:=by simpa using(qR.1 l).rl h
  exact Or.inl E)with b|M;exact h.ng<|(w<|λi n=>ZD (ZA n)<|(ZB n).1).t<|p f b;let⟨i,n⟩:=XE<|zL h;obtain⟨H,e,-⟩:=W n;exact(Zk<|a H) (QH ⟨bb a H,f,o,M,A,e⟩):LA L m)
variable{G:Type*}[AK G]
abbrev Tp:=PC×PC
end Cr.Tr
namespace Cr
namespace PR
open Tr (Tp)
variable{L:N PC}{J:R}{g:O->O}{f:MC}{G:Type*}{I:N G}{z:Tp}
def br(L:N PC):={z∈L.offDiag|eL z.1 z.2}
def aX(g:O->O)(z:Tp):=pX (z.1.1,z.2.1) (g z.1.2,g z.2.2)
def mJ g L:=K (aX g)<|br L
def Mb(Z:z∈br L):z.1∈L/\z.2∈L/\z.1.1≠z.2.1/\‖z.1.1-z.2.1‖=‖z.1.2-z.2.2‖:=let e:=W Z;let⟨a,o,q⟩:=XJ e.1;⟨a,o,λh=>q<|Ix h<|let H:‖z.1.1-z.2.1‖=‖z.1.2-z.2.2‖:=e.2;by rwa[h,yu,Xz,eq_comm,Kz,qZ]at H,e.2⟩
lemma fI(v:Tw g)(Z:z∈br L):UN (aX g z)/\z∈(d0<|Sl.Ht g L<|aX g z):=let⟨a,u,e,o⟩:=Mb Z;let p:=(z.1.1,z.2.1);let H:=pD e (g z.1.2,g z.2.2);⟨pU e<|o.t (v.j ..).s,XK ⟨ZD a<|JA QP H,ZD u<|JA UP H,E⟩⟩
lemma mU(t:Tw g)(h:f∈mJ g L):UN f:=ZK h λz Z=>(fI t Z).1
lemma FB(p:Tw g)(v:UN f):l (λz=>aX g z=f) (br L)=(d0<|Sl.Ht g L f):=by ext z;exact⟨by grind[fI],λq=>let⟨a,o,u⟩:=XJ q;let H:=W a;let⟨o,e⟩:=W o;let Z:z∈br L:=QH ⟨E,(by rw[<-pR v,H.2,e,p.j]:_=_)⟩;let⟨x,y,_⟩:=XJ (fI p Z).2;QH ⟨Z,eo (Mb Z).2.2.1 ((W x).2.t H.2.s)<|(W y).2.t e.s⟩⟩
def fj(p:Prop):R:=if p then 1 else 0
@[simp] lemma gy{p}(h:p):fj p=1:=iZ h
@[simp] lemma Jf{p}(h:¬p):fj p=0:=iW h
lemma Fg(I:N G)p:(∑i∈I,fj (p i))=#(l p I):=by simp[fj]
def hR(t:Tw g)(h:z∈br L)(H:#(Sl.Ht g L<|aX g z)<=J):z∈mc g L J:=QH ⟨ZA h,aX g z,(fI t h).1,(fI t h).2,H⟩
lemma Oa(t:Tw g)(u:UN f)(h:z∈(d0<|Sl.Ht g L f)):z∈br L/\aX g z=f:=by grind[FB]
end PR
namespace Sg
open Tr (Tp)
variable{P:N O}{L S:N PC}{k m C:N0}{i j:PC}{τ:O->O}{f:MC}{F:N MC}{D:N Q}{α ι κ:Type*}{I:N ι}{A:N α}{G:N κ}{z:Tp}{d B:N0}
open PR
variable{σ:O->O}{H:N0}
abbrev Hu(r:Tw τ)(Z:Tw σ)(q:∀x,σ x=conj (τ x))u(n:i∈Ht τ L f)(o:(i,j)∈br L):=let K:=At f j.1-τ j.2;show(aX σ (i,j)).1*K=-f.1*conj K by
 let V:=XJ (fI Z o).2;let p:=(ZB V.1).t<|q _;let c:=(ZB V.2.1).t<|q _;let w(x:O):x*conj x=(‖x‖:O)^2:=by rw[Ej,ox];push_cast;rfl
 let h:=(w _).t<|(JA (λx:Q=>(x:O)^2) (by rw[r.j,pR u];exact(Mb o).2.2.2.s:‖τ i.2-τ j.2‖=‖At f i.1-At f j.1‖)).t (w _).s;rw[<-ZB n]at h p;apply uE<|XW (Mb o).2.2.1;grind[At]
def shared σ S z:=z.1∈S/\2<=#(Ht σ S<|aX σ z)
def Hm(h:S⊆L)σ f:Ht σ S f⊆Ht σ L f:=UF _ h
def x(h:2<=#S):#S^2<=2*#(d0 S):=by rw[sq,QD];have:=nA #S h;omega
abbrev SI e w:=(let o(z)(Z:z∈br S):aX τ z∈mJ τ L:=QF _<|ZD (offDiag_mono w (W Z).1)<|(W Z).2;let h:=Vw o<|λ_=>(1:R);by simp at h;exact(nN rfl λf p=>(PR.FB e<|mU e p)▸rfl).t h:∑f∈mJ τ L,#(d0<|Ht τ S f)=#(br S))
def RW(L S:N PC):={z∈(br L)|z.1∈S}
abbrev mX Z q w K(v:∀f∈F,UN f)(n:∀i∈S,∃f∈F,i∈Ht τ L f)(V:∀f∈F,#(Ht τ L f)<=H)d:=let J:=shared σ S;(by
 let T (f):=({z∈(br L)|z.1∈S/\z.1∈Ht τ L f/\z.2∉Ht τ L f/\¬J z})∪(Ht τ L f).offDiag;let y:RW L S⊆F.biUnion T∪(br L).filter J:=by intro z h;let c:=W h;by_cases r:J z;exact E;let⟨f,e,p⟩:=n _ c.2;refine Vf _<|Xk ⟨f,e,?_⟩;by_cases u:z.2∈Ht τ L f;exact FR _<|XK ⟨p,u,(XJ<|ZA c.1).2.2⟩;exact Vf _<|QH E
 let o(f)(e:f∈F):#(T f)<=#L+H^2:=by refine YG.t<|NJ (let k:=Z;let m:=q;let s:=w;let M:=v f e;by apply Fo UP;exact λ_ h=>(Mb<|ZA h).2.1;rintro⟨i,j⟩h⟨l,w⟩o(q:j=w);subst w;let⟨h,n,K,Z,u⟩:=W h;let⟨o,r,V,_⟩:=W o;by_contra e;exact u<|⟨n,qi.2 ⟨i,ZD n<|(W (XJ (fI m h).2).1).2,l,by exact((let a:=k;let d:=h;let g:=o;(by have e:=MG (XW<|λh=>Z<|ZD ((Mb d).2.1) h)<|(Hu a m s M K d).t (Hu a m s M V g).s;let o:=(ZB (XJ (fI m d).2).2.1).t (ZB (XJ (fI m g).2).2.1).s;rw[At,At,e] at o;exact Ix e<|zf o:aX σ (((i,j).1),((i,j).2))=aX σ (((l,j).1),((i,j).2)))))▸ZD r ((W (XJ (fI m o).2).1).2),E⟩⟩) ?_;rw[QD,<-sq];exact(EY ..).t<|ZQ<|V _ e
 rw[qo];exact(NU d<|(fc y).t<|YG.t<|NZ (UL.trans<|Ur _ _ o) _).t<|(Za ..).le.trans<|Nj (by
  let n (g)(y:g∈mJ σ L):d*(∑z∈(Ht σ L g).offDiag,fj (J z))<=2*d^2*#(Ht σ S g).offDiag+2*#(Ht σ L g).offDiag:=by
   rw[Fg];let B:=(Ht σ L g).offDiag.filter J;rcases B.eN with h|⟨z,Z⟩;change d*#B<=_;simp[h];let⟨Z,_,e⟩:=W Z;rw[(Oa q (mU q y) Z).2] at e;let p:∀a b:R,d*(a*b)<=d^2*a^2+b^2:=by intro a b;rw[<-Mu,<-uw];rcases ka (d*a) b with h|h;exact jN;exact jN
   exact(XZ<|by rw[<-Fa];exact fc λz Z=>let⟨c,K,_⟩:=XJ (W Z).1;Xa ⟨QH ⟨(W Z).2.1,(W c).2⟩,K⟩).t<|(p ..).t<|NJ ((XZ<|x e).tq JR)<|x<|e.t<|fc<|Hm K σ g
  rw[<-Fg,(λ(L:N PC)(w:Tp->R)=>((Vw (s:=br L) (g:=aX σ) (λz Z=>QF _ Z) w)▸nN rfl λf H=>by rw[FB q<|mU q H]:(∑z∈br L,w z)=∑f∈mJ σ L,∑z∈(Sl.Ht σ L f).offDiag,w z))];let e:=ft n;rw[<-VF,sS,<-VF,<-VF,SI q K,SI q XB] at e;exact e) _:d*#(RW L S)<=d*(#F*(#L+H^2))+2*d^2*#(br S)+2*#(br L))
def Bn L k:=∀τ,BH τ->∀f,UN f->#(Ht τ L f)<=k
def Y(L:N PC)k:={i∈L|∀τ,BH τ->∀f,UN f->i∈Ht τ L f->#(Ht τ L f)<=k}
lemma X:Y L k⊆L:=YD
lemma Z(o:S⊆Y L k):Bn S k:=by intro τ p f q;rcases(Ht τ S f).eN with h|⟨i,hi⟩;simp[h];let e:=Hm (o.t X) τ f;exact(w e).t<|ZB (o (W hi).1) τ p f q E
def a τ L k:={f∈(mJ τ L)|k<#(Ht τ L f)/\#(Ht τ L f)<=2*k}
def aH τ L k:={i∈(Y L<|2*k)|∃f∈a τ L k,i∈Ht τ L f}
def c:aH τ L k⊆Y L (2*k):=YD
def lY(K:0<k):Y L (2*k)⊆Y L k∪aH id L k∪aH conj L k:=by
 intro i c;by_cases n:i∈Y L k;exact E;let q:¬∀τ,BH τ->∀f,UN f->i∈Ht τ L f->#(Ht τ L f)<=k:=λh=>n<|ZD (X c) h;push Not at q;let⟨τ,e,f,w,x,y⟩:=q;let o:Tw τ:=by rcases e with rfl|rfl;exact ti;exact tw
 let p:i∈aH τ L k:=QH ⟨c,f,QH ⟨(let a:=w;let⟨x,w,y,K,e⟩:=qi.1 XO;let Z:=Oa o a (z:=(x,y))<|XK<|ZI w K e;QK ⟨_,Z.1,Z.2⟩),y,ZB c τ e f w x⟩,x⟩;rcases e with rfl|rfl;exact E;exact E
lemma rQ[DE α](K:ι->N α)(y:∀i∈I,K i⊆A)(Z:∀J⊆I,(∀i∈J,∀j∈J,B<#(K i∩K j))->#J<=m):(∑i∈I,#(K i))<=#A*m+(#I)^2*B:=by
 let R (p:ι×ι):=if #(K p.1∩K p.2)<=B then K p.1∩K p.2 else ∅;let U (a:α):={i∈I|a∈K i};let V (a:α):={p∈(I×ˢ I)|a∈R p};let e (a)(_:a∈A):#(U a)<=m+#(V a):=by
  let J:=U a \ i0 QP (V a);let g:J⊆I:=E;let o:#J<=m:=by refine Z J g ?_;intro i c j x;let⟨q,e⟩:=Xr c;apply Yf;intro h;apply e;refine QK ⟨(i,j),QH ⟨E,?_⟩,rfl⟩;change a∈if #(K i∩K j)<=B then K i∩K j else ∅;rw[iZ h];exact jF.2 E
  exact by grind
 let o (i)(c:i∈I):#(K i)=#{a∈A|a∈K i}:=by rw[Oq,Wq.2 XB]
 rw[nN rfl o,SW I A _];refine(ft e).t ?_;unfold V;rw[sS,Fq,uQ,SW A (I×ˢ I) _,sq,<-Fa];refine Nj (Ur _ _ ?_) _;intro p n;refine Lt (w (show{a∈A|a∈R p}⊆R p from λ_ h=>(W h).2)) ?_;unfold R
 split
 ·assumption
 simp
def eP{A B C D}(o:A⊆P)(c:B⊆P)(e:4*#P<#((A×ˢ B)∩(C×ˢ D))):4<#(A∩C)/\4<#(B∩D):=by rw[(by ext z;simp;tauto:((A×ˢ B)∩(C×ˢ D))=(A∩C)×ˢ(B∩D)),Fa]at e;exact⟨Yf λh=>e.ng<|NB h<|w<|jb.t c,by rw[MO]at e;exact Yf λh=>e.ng<|NB (w<|jb.t o) h⟩
lemma MX(q:Th P m)(l:0<#P)(W:2304*k^4<=#P)(Q:#P<=k*m){G:N Mp}(y:∀f∈G,∃o,f.mX/\m<#(f.g P o)):#G<=24*k^2:=by
 by_contra! e;let⟨F,R,u⟩:=exists_subset_card_eq e.le;choose! o w using(λf p=>y f<|R p);let A(f:Mp):=f.g P<|o f;let B(f:Mp):=f.j P<|o f;let K(f):A f⊆P:=(f.y P<|o f).t YD;let V(f):B f⊆P:=(λy Y=>ZK Y λx h=>(Qk h).2.1);let X(f)(p:f∈F):m<#(A f):=(w f p).2;let n(f)(p:f∈F):Gn<|A f:=q.p (K f) (Zz<|X f p) (by simp[(w f p).1.1,(w f p).1.2])<|let a:=o f;(qN (C:=f.c-a.2) (D:=1) (E:=-a.1) λz Z=>let h:=(ZB Z).2;by grind[OM,qD,qo]:QO (f.g P a)<|f.a*conj f.b);let O(f)(p:f∈F):m<3*#(B f):=(X f p).te<|(by apply fB;intro y _;let B:={z∈(f.g P<|o f)|f z=y};change#B<=3;by_contra! h;exact((w f p).1).1<|((n f p) B YD XO f.a f.b (f.c-y) QA).1);let r(f)(p:f∈F):Gn<|B f:=q.p (V f) (O f p) (by simp[(w f p).1.1,(w f p).1.2])<|f.e P<|o f;let T (f:Mp):=A f×ˢ B f;let U:=∑f∈F,#(T f);let v:U<=#(P×ˢ P)*4+#F^2*(4*#P):=rQ T QG λJ x h=>Fu o λf p g Z=>let y:=eP (K f) (V f)<|h _ p _ Z;⟨n _<|x p,r _<|x p,r _<|x Z,QG,QG,y.1,y.2⟩;let M:#F*m^2<=3*U:=by rw[VF];exact lower _ _ λf p=>by rw[Fa ..,sq];linarith[NB (X f p).le (O f p).le]
 rw[u,Fa] at v;rw[u] at M;linarith only[Nw Q 2,nA #P W,v,M,Qw l 2]
end Sg
end Cr
namespace Cr.Cs
open Sw.Mt (MC At UN cB inj)
variable{P B Q:F0 O}{D:F0 R0}{S:F0 R0}{L:F0 PC}{k N n l t a b C:R}{u:V}{x y:PC}{w c:O}{T:O->O}{F:F0 MC}{g:MC}{φ:R0->PC}
structure m(L:F0 PC)(n b:R):Prop where
 ve:∃P Q:F0 O,#P<=n/\#Q<=n/\∀x∈L,x.1∈P\/x.2∈Q
 j:∀w c:O,∀r:R0,#{z∈(K QP {z∈L|z.2=w})|‖z-c‖=r}<=b
 h:∀w c:O,∀r:R0,#{z∈(K UP {z∈L|z.1=w})|‖z-c‖=r}<=b
def span(P B:F0 O):=P×ˢ B∪B×ˢ P
def na P B:#(span P B)<=2*#P*#B:=YG.t<|by rw[Fa,Fa];exact Iq G
lemma nf P(q:RB B b)(h:Tw T):m (K (wS T)<|span P B) #P<|#P+b:=by
 let H:RB (P∪B)<|#P+b:=λc r=>by rw[filter_union];exact YG.t<|NJ YE<|q ..
 constructor;refine⟨P,K T P,eF,Xd,?_⟩;intro z Z;apply ZK Z;intro x X;rcases ZF.1 X with X|X;exact Or.inl (QV X).1;exact QA;intro w c r;refine(fc ?_).t<|H c r;intro z Z;obtain⟨y,Y,rfl⟩:=QJ<|ZA Z;obtain⟨x,X,rfl⟩:=QJ<|ZA Y;refine ZD ?_<|(W Z).2;rcases ZF.1 X with X|X;exact Vf _ (QV X).1;exact FR _ (QV X).1;intro w c r;let⟨f,p⟩:=h.k ⟨0,0,c⟩;refine(fc ?_).t (Xd.trans<|H (f 0) r:#(K T _)<=_);intro z Z;let⟨Z,e⟩:=W Z;obtain⟨y,Y,rfl⟩:=QJ Z;obtain⟨x,X,rfl⟩:=QJ<|ZA Y;change‖T x.2-c‖=r at e;rw[<-(by simpa using(p 0).s:T (f 0)=c),h.j]at e;refine QK ⟨x.2,ZD ?_ e,rfl⟩;rcases ZF.1 X with X|X;exact FR _<|ZH X;exact Vf _<|ZH X
def Z{q}S(f g:q->O)(o:∀t∈S,f t∈P\/g t∈Q)(p:∀z,#{t∈S|f t=z}<=a)(V:∀z,#{t∈S|g t=z}<=a):#S<=#P*a+#Q*a:=let H(F:q->O)(X:F0 O)(h:∀z,#{t∈S|F t=z}<=a):#{t∈S|F t∈X}<=#X*a:=cB F ZS<|λz _=>(fc<|UF _ YD).t<|h _;(fc E).t<|YG.t<|NJ (H f P p)<|H g Q V
def iF(h:m L n b){U}(o:U⊆L)(e:Ij QP (U:SZ PC))(p:Ij UP (U:SZ PC)):#U<=2*n:=let⟨P,Q,r,q,f⟩:=h.ve;let H:=Z U QP UP (λt H=>f _<|o H) (λz=>vi.2<|λx X y Y=>e E E E)<|λz=>vi.2<|λx X y Y=>p E E E;XO
def rf(o:u 0=0)(h:sL x u y):FL u≠0/\FL u*conj (y.1-x.1)=conj (FL u)*(y.2-x.2):=let⟨t,h,l,a,f,e⟩:=h;let H:=SL o e;⟨H▸uZ (oZ.2 f) (Mr h),by rw[<-H,(eE h).1,(eE h).2];simp;ring⟩
lemma pL(h:m L n b)(H:u 0=0)x:#(f0 (sL x u) L)<=2*n:=iF h XB (by intro y Y z Z e;grind[TH (x:=x) H]) λy Y z Z e=>let⟨q,p⟩:=rf H (W Y).2;by rw[e]at p;exact Ix (uJ.1<|(KE O).injective<|uE q<|p.t (rf H E).2.s) e
lemma U{f:R0->O}{e:R0->R0}(o:∀t∈S,e t≠0)(q:FT S<|λt=>e t)(p:FT S<|λt=>e t*f t):(∃w,∀t∈S,f t=w)\/∀w,#{t∈S|f t=w}<=2:=by by_cases W:∀w,#{t∈S|f t=w}<=2;exact E;push Not at W;let⟨w,W⟩:=W;let⟨A,B,C,q⟩:=q;let⟨d,r,s,p⟩:=p;let h(z)(Z:z∈K Complex.ofReal ({t∈S|f t=w})):(d-A*w)*z^2+(r-B*w)*z+(s-C*w)=0:=E;let⟨J,M,j⟩:=tZ (by rwa[Dj _ Jj]) h;left;exact⟨w,λt H=>uE (oZ.2<|o t H)<|by linear_combination p t H-w*(q t H)+(t:O)^2*J+(t:O)*M+j⟩
def nU(h:m L n b)(s:∀t∈S,φ t∈L)o{e:R0->R0}H p G(J:FT S<|λt=>e t*(φ t).2):=show#S<=4*n+b by rcases U H p G with⟨w,hw⟩|K;exact(let c:=o;Lt (Fo (λt=>(φ t).2) (λt H=>ZD (QF _ E)<|(hw _ H)▸(Md<|c _ H).s)<|λt H s o f=>iM c H o (E))<|h.h w x.2 ‖w-x.1‖).t XO;rcases U H p J with⟨w,hw⟩|V;exact(let c:=o;Lt (Fo (λt=>(φ t).1) (λt H=>ZD (QF _ E)<|(hw _ H)▸Md (c _ H))<|λt H s o f=>iM c H o (E))<|h.j w x.1 ‖w-x.2‖).t XO;let⟨P,Q,O,M,r⟩:=h.ve;let q:=Z S _ _ (λt q=>r _<|s _ q) K V;omega
def CK(h:m L n b)(W:4*n+b<=N):Lm L N/\¬My DG.pos vl L (2*N):=by constructor;exact λx _ u f=>(pL h f x).t XO;rintro⟨x,X,S,φ,G,e,K|r⟩;let⟨u,f,o⟩:=K;let p:=(fc<|λy Y=>ZK Y λt H=>QH ⟨(e t H).1,t,(e t H).2,o t H⟩).t<|pL h f x;rw[Fj<|iM<|λt H=>(e t H).2]at p;omega;let p:#S<=4*n+b:=(by
 let⟨u,v,J,V,A,B,C,G⟩:=r;let l:=λt:R0=>-(A*t^2+B*t+C)/2;let s:∀t∈S,l t≠0/\(l t:O)*(DG.tn (φ t)-DG.tn x)=FL u+(t:O)*FL v:=λt H=>let⟨z,Z,f⟩:=G t H;have p:=kr f 0;by simp only[Pi.smul_apply,Pi.add_apply,uQ,vz,J,V,za,dz,Yu,MZ]at p;subst z;refine ZJ Z ?_;have:=JA FL f;grind[DG.tn,FL,fa,fl,fv]
 let q:FT S<|λt=>l t:=by refine⟨-(A:O)/2,-(B:O)/2,-(C:O)/2,λt _=>?_⟩;unfold l;push_cast;ring
 let⟨a,b,c,f⟩:=q;exact nU h (λt H=>(e t H).1) (λt H=>(e t H).2) (λt H=>(s t H).1) ⟨a,b,c,f⟩ ⟨a*x.1-FL v,b*x.1-FL u+I*FL v,c*x.1+I*FL u,λt H=>by linear_combination(l t:O)*(eE<|(λt H=>(e t H).2) t H).1+(-(t:O)+I)*(s t H).2+x.1*(f t H)⟩<|⟨a*x.2-FL v,b*x.2-FL u-I*FL v,c*x.2-I*FL u,λt H=>by linear_combination(l t:O)*(eE<|(λt H=>(e t H).2) t H).2+(-(t:O)-I)*(s t H).2+x.2*(f t H)⟩);omega
abbrev LM(h:Tw T)(H:m (K (wS T) L) n b)f:=let Z:=Sl.Ht T L g;(let e(j)(J:j∈K (wS T) Z):At g j.1=j.2:=by apply ZK J;intro p q;exact(W q).2
 by exact(Dj _ h.b)▸iF H (image_subset_image YD) (λi o j J h=>Ix h<|by rw[<-e i o,<-e j J,h]) (λi o j J h=>Ix (inj f<|by rw[e i o,e j J,h]) h):#Z<=2*n)
def si(h:Tw T)(r:m (i0 (wS T) L) n b)(W:4*n+b<=N)(M:#L<=N^2)K e(p:∀g∈F,UN g)(o:∀g∈F,g.1≠1)(O:∀g∈F,k<=#(Sl.Ht T L g)):=let H:#(i0 (wS T) L)=#L:=Dj _ h.b;let R:=CK r W;by simpa only[H,Fj<|λf q g G=>tj E E E<|o _ G]using ir R.1 (by intro z Z;apply ZK Z;intro g G;exact(O _ G).t<|MA h E E L:Sl.Rc DG.pos vl _ (i0 Gs F) k) K e XO R.2
lemma fM{r}(h:Tw T)(R:∀W,Tw W->m (K (wS W) L) n b)(q:4*n+b<=N)(J:#L<=N^2)(p:∀g∈F,UN g)(o:∀g∈F,#(Sl.Ht T L g)<=2^r):∑g∈F,#(d0<|Sl.Ht T L g)<=8134944*#L*N*r:=by induction r generalizing F with
 |zero=>apply Iq;grind[Sl.Ht,wZ,QD,Jz,Nat.sub_eq_zero_of_le,nA]
 |succ r X=>let O(g):=2^r<#(Sl.Ht T L g);let A:=f0 O F;let H:=X (λg e=>p g<|ZA e)<|λg e=>JX.1 (Qk e).2;let k:=2^r+1;let c:=A;let G:=q;let M:=(have:0<2^r:=bP;XO:2<=2^r+1);let d:∀g∈c,UN g:=λg e=>p g<|ZA e;let j:∀g∈c,k<=#(Sl.Ht T L g):=λg e=>(Qk e).2;let f:#c*k^2<=2033736*#L*N:=(by
  rcases c.eN with V|⟨g,p⟩;simp[V];let q:k<=N:=(j g p).t<|(LM h (R _ h)<|d g p).t XO;let B:={f∈c|¬f.1≠1};let r:=si h (R _ h) G J M q QA (λf H=>(Qk H).2)<|λf H=>j f<|ZA H;let e:#(K (-·) B)*k^2<=1016868*#L*N:=by
   refine si h.neg (R _ h.neg) G J M q (λa o=>ZK o λf H=>by simpa[UN]using d f (Qk H).1) ?_ ?_;intro a o;apply ZK o;exact λf H=>by norm_num[(not_not.1 (Qk H).2)]
   intro a o;apply ZK o;exact λf H=>(j _ (Qk H).1).t<|fc λi U=>QH ⟨(Qk U).1,by change At (-f) i.1=-T i.2;rw[<-(Qk U).2];simp[At];ring⟩
  rw[Dj _ gj] at e;rw[<-(cA _:#({f∈c|f.1≠1})+#B=#c),qm];exact E);let s:∑g∈A,#(d0<|Sl.Ht T L g)<=8134944*#L*N:=ZW<|Lt (Lt (Lt (ft λg e=>by rw[QD,<-sq];exact(EY ..).t<|ZQ<|o _<|ZA e)<|Iq<|(by simp;ring:∑Y∈A,(2^(r+1))^2=_))<|(by gcongr;omega:4*(#A*(2^r)^2)<=_))<|(XZ f:4*(#A*(2^r+1)^2)<=_);rw[<-Zr F O];exact E
lemma fm{J}(h:Tw T)(r:∀q,Tw q->m (K (wS q) L) n b)(o:4*n+b<=N)(p:#L<=N^2):#(Sl.mc T L J)<=8134944*#L*N*(xo 2 J+1):=by let H(z)(Z:z∈Sl.mc T L J):∃g:MC,UN g/\z∈(d0<|Sl.Ht T L g)/\#(Sl.Ht T L g)<=J:=(W Z).2;choose! f e using H;refine(fc<|λz Z=>Xk ⟨f z,QF _ Z,(e z Z).2.1⟩).t<|UL.trans<|fM h r o p (λg G=>YQ<|QJ G) ?_;grind[NV]
open Sw.Circle (Lb ps tP)
def ed(P B:F0 O)(D:F0 R0):={z∈(P×ˢ B)|z.1≠z.2/\Mt.Sq z∈D}
def M w(h:l<=dg P D c):l-1<=dg (e0 P w) D c:=by unfold dg at*;rw[(by ext z;simp[nG,GW]:nG _ D c=e0 (nG P D c) w)];by_cases W:w∈nG P D c;rw[zF W];omega;rw[Bq W];omega
lemma z(h:∀c∈B,l<=dg P D c)w r:#{c∈B|‖c-w‖=r}*(l-1)<=#P*#D*2:=Lt (Lt (by rw[<-uQ,<-Fq];exact ft<|λc H=>M w<|h _<|ZA H)<|(by rw[Ic];exact ft λu f=>tP (E:u≠(w,r))<|QA:∑c∈{c∈B|‖c-w‖=r},dg _ D c<=_))<|(by rw[Fq,uQ,Fa];exact v<|v<|fc<|zb w P:∑_u∈e0 P w×ˢ D,2<=_)
def RW(L:F0 PC)r:={z∈L|Mt.Sq z=r}
def pq L D:=b0 D<|λr=>RW L r×ˢ RW L r
abbrev Rt(J:RB B b)G(K:#(span P B)<=N^2):=let Q:=span P B;show#(pq (ed P B D) D)<=8134944*#Q*N*lg (2*#P)from Lt (Fo (λz=>((z.1.1,z.2.2),(z.1.2,z.2.1))) (λ⟨⟨a,u⟩,⟨c,v⟩⟩Z=>let⟨r,_,Z⟩:=Xj Z;let⟨X,Y⟩:=QV Z;let⟨X,M⟩:=W X;let⟨Y,V⟩:=W Y;let⟨X,o,_⟩:=W X;let⟨Y,_⟩:=W Y;let h:(a,v)∈Q:=Vf _ (E);let H:(u,c)∈Q:=FR _ (E);let f:=pX (a,u) (v,c);let p:UN f:=pU o<|(M.t V.s).t<|Nv ..;QH ⟨XK<|ZI h H E,f,p,XK ⟨QH ⟨h,JA QP<|pD o _⟩,QH ⟨H,JA UP<|pD o _⟩,E⟩,LM ti (nf P J ti) p⟩) (Function.LeftInverse.injective (g:=λz:PC×PC=>((z.1.1,z.2.1),(z.2.2,z.1.2)))<|λ_=>rfl).injOn)<|fm ti (λ_ g=>nf P J g) G K
def rG(h:∀c∈B,l<=dg P D c)(q:RB B b)H(f:2*#P*#B<=N^2):=show(#B*(l-1))^2<=#D*(8134944*(2*#P*#B)*N*lg (2*#P))by let e:=na P B;exact(Nw (by rw[ed,FW,Zc,YF,<-uQ,<-Fq];exact ft λc H=>(M c<|h c H).t<|by rw[dg,nG,<-FW];exact fc<|λw j=>QH ⟨E,E,by simpa[Mt.Sq,Nv w c]using(W j).2⟩:_<=#(ed P B D)) 2).t<|(let L:=ed P B D;(by
 rw[(by rw[pq,BU];simp[sq];intro r _ s _ H;exact XU λz Z p=>H<|(W (QV Z).1).2.s.t (W (QV p).1).2:#(pq L D)=∑r∈D,#(RW L r)^2),<-(show(∑r∈D,#(RW L r))=#L by unfold RW;rw[fF,Yi<|λx Z=>(mem_filter.mp Z).right.right])];grind[qM]:_<=_)).t<|XZ<|(Rt q H<|e.t f).t XG
def RT(P B:F0 O)(D:F0 R0)l k:=∀{b N:R},RB B b->4*#P+(#P+b)<=N->2*#P*#B<=N^2->(#B*(l-1))^2<=#D*(k*(2*#P*#B)*N*lg (2*#P))
def WG k C:=k*2*7*2*(C+1)
def LW(h:0<n):lg (2*n)<=2*lg n:=by unfold lg;rw[xu 2,Nat.log_mul_base XO h.ne'];omega
def FO k C:=16*(4*(WG k C)^2+(C+1)^2)
lemma FH(O:RT P B D l k)(h:∀c∈B,l<=dg P D c)(K:2<=l)(r:#D<=C*#P):#B*l^4<=FO k C*#P^5*(lg #P)^2:=by
 rcases B.eN with H|H;simp[H];let M:=XH H;let⟨c,j⟩:=H;let p:=(h c j).t YE;let f:0<#P:=XO;let V:=#B;let Z:=(#P)*V;let⟨s,q,o⟩:∃s:R,Z<=s^2/\s^2<=4*(#P)*V:=(⟨2*Z.sqrt,by let h:0<Z.sqrt:=bP;exact(Zq _).le.trans XB,by rw[uw,show(2:R)^2=4 from rfl,Mu,sq];exact XZ<|Nat.sqrt_le _⟩);let W:=l-1;let J:#B*W^4<=(4*(WG k C)^2+(C+1)^2)*#P^5*(lg #P)^2:=by
  rcases ka ((C+1)*#P^2) (s*W)with e|e;exact let n:=#P;let d:=WG k C;by refine NO ?_ M;calc _=(V*(l-1)^2)^2:=G
   _<=(d*n^2*s*lg n)^2:=Nw ((show#B*W^2<=WG k C*#P^2*s*lg #P by
    let j:#P<=s:=NN (by calc _=1*#P^2:=G
      _<=(C+1)*#P^2:=XB
      _<=_:=e
      _<=s*#P:=XZ XO) f;refine NO ?_ M;calc _=(#B*W)^2:=G
     _<=_:=(O (λw p=>NN ((z h w p).t jN) XO:RB B<|2*s) XO<|by grind[NB _ q])
     _<=((C+1)*#P)*(k*(2*#P*#B)*(7*s)*(2*lg #P)):=NB XB<|XZ<|LW f
     _=_:=by rw[WG];ring)) _
   _=(d*n^2*lg n)^2*s^2:=G
   _<=(d*n^2*lg n)^2*(4*n*V):=XB
   _=V*(4*d^2*n^5*(lg n)^2):=G
   _<=_:=E
  let n:=#P;let b:=l-1;refine NO ?_ f;calc _=n*V*b^2*b^2:=G
   _<=s^2*b^2*n^2:=NB XB<|ZQ XO
   _=(s*b)^2*n^2:=G
   _<=((C+1)*n^2)^2*n^2:=XB
   _=n*((C+1)^2*n^5*1^2):=G
   _<=_:=XZ<|NB XB<|ZQ<|by unfold lg;omega
 calc _<=#B*(2*W)^4:=XZ<|ZQ XO
  _=16*(#B*W^4):=G
  _<=_:=XZ J
  _=_:=by rw[FO,<-Mu,<-Mu]
def pr C:=FO 8134944 C
def fH h e(H:#D<=C*#P):=show#B*l^4<=pr C*#P^5*(lg #P)^2 from FH (λ{_ _}o f s=>rG h o f s) h e H
end Cr.Cs
namespace Cr
section
open Sw.Circle
variable{P:N O}{D:N Q}{n l C h R:N0}{u:Lb}{w x z:O}{e:Bool}
section
variable{G Y j J U W c:Q}
def Ni(S:G^2+Y^2=j^2+J^2)(X:G<j)(M:J-Y=c*(j-G)):G+c*Y<0/\0<j+c*J:=by
 let V:=j+c*J;let Z:=G+c*Y;let H:Z+V=0:=by grind[uE]
 let h:Z<V:=by nlinarith[X,Ye (qg c)<|XY X.le,JA (λz=>c*z) M]
 constructor<;>linarith
def gR(S:j^2+J^2=U^2+W^2)(X:j<=U)(d:0<=J)(f:0<=W)(p:0<j+c*J)(o:U+c*W<0):False:=by
 rcases ka 0 c with H|H;let g:U<0:=Yk<|Ye H f;linarith[ll (jN:J<=W) H];·let g:0<j:=YQ<|mul_nonpos_of_nonpos_of_nonneg H d;linarith[mul_le_mul_of_nonpos_left (jN:W<=J) H]
end
def xC w(u:Lb)z:=X w z-X w u.1
def t w(u:Lb)(e:Bool)z:=let Z:=Y w z-Y w u.1;if e then Z else-Z
def cE(M:a w e u z):=by let J:=‖z-u.1‖;let h:(xC w u z-xC w u u.1)^2+(t w u e z-t w u e u.1)^2=(‖w‖*J)^2:=(by rw[dE w (u.1,0)];grind[xC,t]);rwa[(by simp[xC]:xC w u u.1=0),(by simp[t]:t w u e u.1=0),zR,zR,show J=u.2 from M.1]at h
def cd(M:a w e u z):0<=t w u e z:=by let H:=M.2;let h:=Real.sqrt_nonneg<|ds w u<|X w z;grind[gH,t]
section
open AA
end
lemma kt(p:#P=n)(c:2<=l)x:dg P D x<2^(lg n)*l:=(YE.t p.le).tl<|(NV (B:1<2) n).te XB
variable{Q:N O}{f:MC}{p:PC}
lemma RW(H:Dt Q D n C)p:#(MV Q p)<=n:=by
 refine Xd.trans ?_;rw[<-H.iE];conv_rhs=>rw[<-Yu #Q]
 exact cB QP E λx o=>(Fo UP (by intro q c;grind[Sq,Nv])<|by intro q c z Z e;grind[Ix]).t<|H.d.pI o<|Sq p
def Pn(P Q:N O)f:={x∈P|At f x∈Q}
def Ht P Q f:=#(ig f P∩Q)
lemma pc P Q(d:UN f):#(Pn P Q f)=Ht P Q f:=by rw[<-Dj _<|inj d];congr 1;grind[Pn,ig]
open Cs
variable{J:Type*}{I:N J}{j:J->N O}
def ur(g:#P=n)(d:#D<=C*n)(h:∀i∈I,∀x∈j i,∀y∈j i,‖x-y‖∈D)(o:∀i∈I,l<=#(j i∩P))(G:2<=l):#(b0 I j)*l^4<=pr C*n^5*(lg n)^2:=by subst n;exact fH (λx c=>let⟨i,H,c⟩:=Xj c;(o i H).t<|fc<|λy Y=>QH E) G d
def uF g(o:#D<=C*n)h(M:∀i∈I,n<=R*#(j i∩P))d(O:R<n):=let V:=b0 I j;(let l:=(n-1)/R+1;let G(i)(H:i∈I):l<=#(j i∩P):=(Qv d).2 (by rw[MO];have:=M i H;omega);NN (by calc _<=#V*(R*l)^4:=S<|Nw (YQ<|(Qv d).1<|show(n-1)/R<l from ju _) _
 _<=_:=ZZ<|(ZU<|ur g o h G<|XN<|jv F d:R^4*(#V*l^4)<=_))<|A (d.t O) 4:#V<=pr C*n*R^4*(lg n)^2)
def Fp(H:Dt P D n C)(M:Dt Q D n C){F:N MC}(S:∀f∈F,UN f)(o:∀f∈F,n<=R*Ht Q P f)O G:=by refine uF H.iE H.ma ?_ o O G;intro f d x V y Y;apply ZK V;intro a c;apply ZK Y;intro b B;rw[pR E];exact M.cQ _ c _ B
end
namespace Ns
open Sw.Circle
variable{P A B:N O}{D:N Q}{n t l i j C J h:N0}{x y z:O}{e:Bool}{Q:N O}{f:MC}{K W H:N0}{R:Qd}{M E:N0}{V:N O}{F:N MC}{X:Type*}{I:N X}{r:X->N O}
def sC C n:=4000000000*(C+1)*n*lg n
def LQ(o:t<=n^4)(k:0<n):lg (2*t)<=8*lg n:=by by_cases m:0<t;let S:lg t<=lg (n^4):=XN<|YN o;let c:=mL n n;let d:=mL (n*n)<|n*n;rw[(G:n^4=n*n*(n*n))]at S;have:=Cs.LW m;omega;rw[(XO:t=0),MZ];have:=lP n;rw[lg,gZ];omega
def dB(d:#D<=C*n)O v(S:(n0 V))c:=show t^2<=sC C n*#V by
 by_cases k:2<=t;refine NO ?_<|Qw (XH S) 2;calc _<=#V^2*(2*(t-1))^2:=XZ<|ZQ XO
  _=4*(#V*(t-1))^2:=G
  _<=_:=XZ<|Cs.rG c (b:=#V) (N:=6*#V) (λ_ _=>YE) XO<|Yk<|zl<|#V^2
  _<=4*((C*n)*(8134944*(2*#V*#V)*(6*#V)*(8*lg n))):=XZ<|NB d<|XZ<|LQ v O
  _=#V^2*((4*8134944*2*6*8)*C*n*lg n*#V):=G
  _<=_:=by rw[sC];gcongr<;>omega
 let L:=lP n;exact(Nw (XO:t<=1) 2).t<|by rw[sC];exact QY bP
def AT(V:N O)(D:N R0):=∀x∈V,∀y∈V,‖x-y‖∈D
def tc(V:N O)D j:={A∈V.powerset|#A<=j/\AT A D}
def mM:A∈tc V D j↔A⊆V/\#A<=j/\AT A D:=by simp[tc,FN,Zw]
lemma TV(h:∀A⊆V,(n0 A)->∃x∈A,#(tc (nG A D x) D j)<=K):#(tc V D<|j+1)<=1+#V*K:=by let Q:=j+1;induction V using EO with
 |_ V q=>rcases V.eN with d|d;exact d▸YE.t L;let⟨x,o,G⟩:=h V XB d;refine(by refine(w<|show tc V D Q⊆tc (e0 V x) D Q∪i0 (nI x) (tc (nG V D x) D j)from ?_).t QG;intro A d;let G:=mM.1 d;by_cases k:x∈A;apply FR;exact QK ⟨e0 A x,mM.2 ⟨λy c=>QH QA,(zF k).s▸XO,λa d b m=>G.2.2 _ QG _ QG⟩,xF k⟩;exact Vf _<|mM.2 QG:_<=_).t<|(NJ (q _ (JV o) QG) G).tq ?_;rw[qo,<-aU,Nat.succ_eq_add_one,(Bo o)]
def next(K M:N0):=min M (K*M).sqrt
def nX(d:0<K)(c:0<M):0<next K M:=lt_min c bP
def nq K M:(next K M)^2<=K*M:=(Nw (zh ..) 2).t<|qL _
def TS k w(v:#V<=n^4)(o:#V<=M)(U:0<M)(m:0<E)(q:∀A:N O,#A<=n^4->#A<=next (sC C n) M->#(tc A D j)<=E):=(by
 exact Lt (TV (K:=E) λA g G=>let⟨x,L,h⟩:=Ux A (dg A D) G;let Z:#(nG A D x)<=#V:=YE.t XG;⟨x,L,q _ XO<|le_min XO<|Nat.le_sqrt.2<|by rw[<-sq];exact(dB k w ((fc g).t v) G h).t<|S<|(fc g).t o⟩)<|YA (NX U m)<|nA E o:_<=2*M*E)
def fu(h:H^2<=K*M)(e:E^2<=K*H)(j:J^2<=K*E):(M*H*E*J)^8<=K^17*M^15:=by let V:=M^8*H^8;calc _=V*E^8*(J^2)^4:=G
 _<=V*E^8*(K*E)^4:=XG
 _=V*K^4*(E^2)^6:=G
 _<=V*K^4*(K*H)^6:=XG
 _=M^8*K^10*(H^2)^7:=G
 _<=M^8*K^10*(K*M)^7:=XG
 _=_:=G
def Pn(z:Qd):N O:={z.1.1.1,z.1.1.2,z.1.2,z.2}
lemma Ps(h:R∈qd P):Pn R⊆P:=let O:=QV h;let G:=QV O.1;let⟨d,o,_⟩:=XJ G.1;λx c=>by grind[Pn]
def aq(h:R.1.1.1≠R.1.1.2)(S:Pn R⊆P):R∈qd P:=ZL (ZL (XK ⟨S<|by simp[Pn],S<|by simp[Pn],h⟩)<|S<|by simp[Pn])<|S<|by simp[Pn]
def qS(h:P⊆Q):qd P⊆qd Q:=λ_ c=>aq (qn c)<|(Ps c).t h
def cH V D:={z∈(qd V)|AT (Pn z) D}
lemma qC(S:P⊆V)(m:AT P D):qd P⊆cH V D:=λz c=>ZD (qS S c)<|λ_ d _ k=>m _ (Ps c d) _<|Ps c k
lemma qb(c:#P=n)(d:2<=n):n^4<=2*#(qd P):=by rw[qd,tI,Fa,Fa,QD,c];linarith[nA (n^2) (have:=nA n d;XO:n*n<=2*(n*n-n))]
def mQ(hp:#P=n)(Y:#D<=C*n)j(g:2<=l)(Z:∀x∈B,l<=dg P D x)(G:∀x∈B,dg P D x<2^j*l):(∑x∈B,(dg P D x)^4)<=16*Cs.pr C*n^5*(lg n)^2*j:=by induction j generalizing B l with
 |zero=>simp[iQ λx c=>(Z x c).not_gt<|by simpa using G x c]|succ j ih=>let T:={x∈B|2*l<=dg P D x};let S:T⊆B:=KF _ _;let O:=Cs.fH Z g (C:=C) (by rwa[hp]);rw[hp]at O;rw[<-HZ S];linarith only[ih (B:=T) (l:=2*l) XO QG QG,O,(by exact(Ur _ _ (b:=(2*l)^4) λx c=>let⟨c,u⟩:=Xr c;ZQ QG).t<|v<|w Yd:(∑x∈B\T,(dg P D x)^4)<=_)]
def mC C n:=16*Cs.pr C*(lg n)^3
def Fs k d c:=((mQ k d (lg n) le_rfl c<|λx _=>kt k le_rfl x).tq<|by rw[mC];ring:(∑x∈B,(dg P D x)^4)<=mC C n*n^5)
def IC(I:N X)(r:X->N O)(z:Qd):={i∈I|z∈qd (r i)}
def CD(I:N X)r z:=b0 (IC I r z) r
structure Sy(I:N X)(r:X->N O)(D:N R0)(n C:N0):Prop where
 iE:∀i∈I,#(r i)=n
 cQ:∀i∈I,AT (r i) D
 ma:#D<=C*n
lemma nR(h:Sy I r D n C)(o:R∈qd P)(c:y∈CD I r R):R∈qd (nG P D y):=let⟨i,k,c⟩:=Xj c;aq (qn o)<|λ_ d=>ZD (Ps o d)<|h.cQ i (Qk k).1 _ c _<|Ps (Qk k).2 d
def lD(I:N X)r V D n W:={z∈(cH V D)|#(CD I r z)<=4*W*n}
def AB(I:N X)r n W:=∀i∈I,(∑z∈qd<|r i,#(CD I r z))<=W*n^5
def Dx C:=16384^8*(4000000000*(C+1))^17
def mP C n:0< mC C n:=by have:=lP n;rw[mC,Cs.pr,Cs.FO];positivity
def RZ(h:Sy I r D n C)(v:AB I r n W)(q:2<=n)(L:0<W)(S:∀i∈I,r i⊆V)(k:(n0 I))(w:#V<=n^4):∃G⊆I,(n0 G)/\#(b0 G r)<=4*W*n/\(#I)^8*n^15<=Dx C*(lg n)^17*#V^15*#G^8:=by
 let c:0<n:=by omega
 let⟨G,m,o,d,O⟩:∃G⊆I,(n0 G)/\#(b0 G r)<=4*W*n/\#I*n^4<=4*#(cH V D)*#G:=(by
  let A:=lD I r V D n W;let o:=by let c:=lower I _ (λi k=>show _ by
   let A:=lD I r V D n W;let B:=qd (r i) \ A;exact show n^4<=4*#{z∈A|z∈qd (r i)} from by linarith only[qb (h.iE i k) q,show 4*#B<=n^4 by refine NO ?_ (show 0<W*n from NX L XO);linarith only[show #B*(4*W*n)<=W*n^5 by refine Lt (lower B (λz=>#(CD I r z)) ?_) ((Xf Yd).t (v i k));intro z c;let⟨c,m⟩:=Xr c;exact og λG=>m (QH ⟨qC (S i k) (h.cQ i k) c,G.le⟩)],show #B+#{z∈A|z∈qd (r i)}=#(qd (r i)) by rw[Oq,OY];exact QG]);rw[<-T,SW I A _] at c;exact c
  let S:0<#I*n^4:=bP;let⟨z,Z,d⟩:=Qx A (λz=>#(IC I r z)) (by by_contra Y;grind[fy.1 Y,Yy]);let G:=IC I r z;let c:#I*n^4<=4*#(cH V D)*#G:=by refine o.t ?_;rw[Mu];exact XZ ((Ur _ _ d).t (Zj (XF ..)))
  exact⟨G,KF ..,XE QG,(Qk Z).2,c⟩);refine⟨G,m,o,d,?_⟩;let⟨i,k⟩:=k;let U:=Xt c ((h.iE i k).s.le.trans (fc (S i k)));refine NO ?_ (Qw c 17);calc _=(#I*n^4)^8:=by ring
  _<=_:=Nw O _
  _=4^8*#(cH V D)^8*#G^8:=by ring
  _<=_:=Zj (XZ (show #(cH V D)^8<=4096^8*(sC C n)^17*#V^15 by refine(Nw (by
   exact Lt (fc (show cH V D⊆b0 (tc V D 4) qd from (by intro z c;let⟨c,o⟩:=Qk c;exact Xk ⟨Pn z,mM.2 ⟨Ps c,(by refine(je ..).t ?_;refine XN ((je ..).t ?_);refine XN ((je ..).t ?_);simp),o⟩,aq (qn c) XB⟩))) (UL.trans (Ur _ _ (λA d=>(ql _).t (Nw (mM.1 d).2.1 4)))):#(cH V D)<=#(tc V D 4)*4^4) 8).t ?_;rw[uw];exact(Zj ((let M:=#V;let b:=h.ma;let e:=c;show #(tc V D 4)^8<=16^8*(sC C n)^17*M^15 by
   let K:=sC C n;let H:=next K M;let E:=next K H;let J:=next K E;let q:0<K:=by have:=lP n;unfold K sC;positivity
   let c:=nX q U;let d:=nX q c;let G:=nX q d;refine Lt (Nw (TS b e w eF U (by positivity) λ_ o k=>TS b e o k c (by positivity) λ_ o k=>TS b e o k d (by positivity) λ_ o k=>TS b e o k G (by decide) λA _ _=>(let a:=A;show #(tc a D 0)<=1 by refine vi.2 ?_;intro A d B k;let c {A}(h:A∈tc a D 0):A=∅:=card_eq_zero.1 (zz (mM.1 h).2.1);exact QG)) _) ?_;change _<=16^8*K^17*M^15;rw[show 2*M*(2*H*(2*E*(2*J*1)))=16*(M*H*E*J) by ring,uw,Mu (16^8)];exact XZ (fu (nq K M) (nq K H) (nq K E))))).tq (by ring)))
  _=_:=by unfold sC Dx;ring
abbrev cn(h:Sy I r D n C)c k d:=let V:=CD I r;RZ h (λi k=>let P:=r i;by let B:=b0 (qd P) V;let S:∀z∈qd P,V z⊆B:=λz c y o=>Xk ⟨z,c,o⟩;let O(y)(o:y∈B):2<=dg P D y:=let⟨z,c,d⟩:=Xj o;ot<|ZE (QV<|nR h c d).1;let w(y)(Y:y∈B):WG (qd P) V y<=(dg P D y)^4:=(fc<|by grind[nR]).t<|ql _;let G:=(ft w).t<|Fs (h.iE i k) h.ma O;rw[oa]at G;exact Lt (Iq<|nN rfl λz c=>by rw[Uq.2<|S _ c]) G) c (mP C n) (λi k _ o=>Xk ⟨i,k,o⟩) k d
def Uo(h:Sy I r D n C)(c:#I<=n^3):#(b0 I r)<=n^4:=UL.trans<|(Ur _ _<|λi d=>(h.iE i d).le).t<|(v c).tq G
def iS(k:Dt P D n C)(d:∀f∈F,UN f):Sy F (λf=>ig f P) D n C:=by refine⟨λf c=>(ic QG P).t k.iE,?_,k.ma⟩;intro f c x G y O;apply ZK G;intro a o;apply ZK O;intro b m;rw[pR QG];exact k.cQ _ o _ m
def fw(v:Dt P D n C)(w:#Q=n)(S:∀f∈F,UN f)(q:∀f∈F,2<=Ht Q P f):#F<=n^3:=(fc<|λf c=>let m:=q f c;by rw[<-pc _ _ QG]at m;let⟨a,o,b,k,d⟩:=qi.1 m;let Z:=Qk o;let⟨k,O⟩:=Qk k;exact Xk ⟨(a,b),QG,(Mv d).2 ⟨S f c,XK ⟨Z.2,O,(inj QG).ne d⟩⟩⟩).t<|UL.trans<|(Ur _ _<|λp _=>Cr.RW v p).t<|(Zj (by exact w▸OL _:#(d0 Q)<=n^2)).tq G
def fe C:=Dx C*Cs.pr C^15
def DD P n C W:=∀F:N MC,(∀f∈F,UN f)->(∀f∈F,n<=8*mC C n*HT P f)->#F<=W
abbrev Ak(h:DD P n C W)w(m:#P=n)(c:∀f∈F,UN f)d(L:#(b0 F<|λf=>ig f P)<=4*mC C n*n):=let Q:=mC C n;(by
 let q(f)(p:f∈F):ig f P⊆(b0 F<|λf=>ig f P):=λz Z=>Xk ⟨f,p,Z⟩;let k:=pC w L (λf p=>by rw[ic<|c f p,m]) (λf p=>by rw[OM,Uq.2<|q f p,ic<|c f p,m]);rw[(G:2*(1^2*(4*Q))=8*Q)]at k;let⟨f,d,v⟩:=Sw.RW d k;let O:#(i0 _ {g∈F|n<=8*Q*#(ig f P∩ig g P)})<=W:=by refine h _ (λa o=>ZK o λg p=>(c f d).nv.comp<|c g (Qk p).1) λa o=>?_;apply ZK o;intro g p;rw[qh<|c f d];exact(Qk p).2
 rw[Dj _<|oj (c _ d).nv]at O;exact v.t<|S O:_<=_)
def ch C:=Dx C*(128*Cs.pr C)^8
lemma bc(k:Dt P D n C)(h:UN f)(G:y∈ig (nv f) P)(o:x∈P)(c:At f x∈P):x∈nG P D y:=by apply ZK G;exact λu d=>QH<|ZJ o<|by rw[<-pR h,rO h];exact k.cQ _ d _ c
end Ns
namespace Pt
open Sw.Circle
variable{P B:N O}{D:N Q}{n t j C r T h:R}{y z:O}{Q:N O}{f:MC}{I:Qd}{M Z:R}{V:N O}{F:N MC}
open Ns
variable{S:N O}{η:SZ Qd}
def ed(V:N O)(D:N R0):={z∈(V×ˢ V)|‖z.1-z.2‖∈D}
def EB(O:#D<=C*n)(q:0<n)o(d:sC C n*#V<=T^2):=show#(ed V D)<=2*T*#V by induction V using EO with
 |_ V u=>rcases V.eN with h|h;simp[ed,h];let⟨x,G,l⟩:=Ux V (dg V D) h;let c:=w<|zb x V;refine(let N:=nG V D x;(w (by rintro⟨y,z⟩h;let⟨h,e⟩:=W h;let⟨c,d⟩:=QV h;by_cases h:y=x;subst y;exact FR _<|Vf _<|Xa ⟨Kf _,QH<|ZJ d e⟩;by_cases k:z=x;subst z;exact FR _<|FR _<|Xa ⟨QH ⟨c,by rwa[Nv]⟩,Kf _⟩;exact Vf _<|QH<|ZJ E e:ed V D⊆ed (e0 V x) D∪(({x}×ˢ N)∪(N×ˢ{x})))).t<|YG.t<|Nj (YG.tq<|by simp[dg,N,jw]) _:#(ed V D)<=#(ed (e0 V x) D)+2*dg V D x).t<|(NJ (u (e0 V x) (JV G) (c.t o)<|(XZ c).t d)<|XZ<|(NK (XD:2≠0)).1<|(dB O q o h l).t d).tq ?_;rw[<-Nat.mul_succ,Nat.succ_eq_add_one,Bo G]
def g(w:#S<=n)(l:#D<=C*n)(H:∀x∈B,2<=dg S D x):∑x∈B,(dg S D x)^4<=mC (C+1) n*n^2*#S^3:=by
 rcases zo #S with h|h;simp[iQ λy O=>Zz<|(H _ O).t YE];let J:=#D/#S+1;let d(k m:R):mC k m=16*Cs.pr 0*(k+1)^2*(lg m)^3:=by unfold mC Cs.pr Cs.FO Cs.WG;ring
 refine(Fs rfl ((Qv h).1 (ju _)|>.le) H).t ?_;let K:=lg #S;rw[d,d,(G:(16*Cs.pr 0*(J+1)^2*K^3)*#S^5=16*Cs.pr 0*((J+1)*#S)^2*K^3*#S^3)];exact(v<|NB (XZ<|Nw (by simp[J,qm,OM];have:=Nat.div_mul_le_self #D #S;omega:_<=(C+1+1)*n) 2)<|Nw (show K<=lg n from XN XG) 3).t<|Iq G
lemma nB(v:Dt P D n C)(o:S⊆P){t:Qd}(c:t∈qd S)(O:y∈Bk P t):t∈qd (nG S D y):=let a:=qS o c;aq (qn c) λ_ d=>ZD (Ps c d)<|(W<|Ps ((by let⟨g,R,O⟩:=Xj O;obtain⟨f,c,rfl⟩:=QJ R;let⟨c,w⟩:=(mf<|qn a).1 c;simp[qd,tI,fp,KD,sN,sn,sD]at w a⊢;grind[bc]):t∈qd (nG P D y)) d).2
lemma mK(H:Dt P D n C)(d:S⊆P):∑z∈qd S,#(Bk P z)<=mC (C+1) n*n^2*#S^3:=let Z:=qd S;let V:=b0 Z<|Bk P;let G(z)(c:z∈Z):Bk P z⊆V:=E;let O(y)(o:y∈V):2<=dg S D y:=let⟨z,c,h⟩:=Xj o;ot (QV (QV<|nB H d c h).1).1;let w(y):WG Z (Bk P) y<=(dg S D y)^4:=by refine(fc ?_).t<|ql _;grind[nB]
 Lt (let h:=ft (s:=V)<|λy _=>w y;by rw[oa]at h;exact Lt (Iq<|nN rfl λz c=>by rw[Uq.2<|G _ c]) h)<|g (fc d|>.trans H.iE.le) H.ma O
def OI z:={t|∃f,UN f/\sN f z=t}
def nQ h:=show uj (λf=>sN f I)from λ_ _ c=>um h<|JA (λt:Qd=>t.1.1) c
def Wk P z:=#(Bk P z)*∑g∈fx P z,HT P g^2
def lS C n:=8*mC (C+1) n+4000000000*(C+1)*lg n
def lH P C n r:={z∈(qd P)|#(Bk P z)<=lS C n*n*r^2}
def cT P:=b0 (qd P)<|fx P
def fh P:=∑f∈cT P,HT P f^5
def ID(d:I∈qd P)(c:sN f I∈qd Q):I∈qd (Cr.Pn P Q f):=by simp[qd,tI,fp,KD,sN,sn,sD,Cr.Pn,FN]at*;tauto
lemma cm(c:f∈cT P):UN f/\2<=HT P f:=let⟨z,o,c⟩:=Xj c;let G:=(mf<|qn o).1 c;⟨G.1,(ot<|ZE (QV<|ID o G.2).1).tq<|pc _ _ G.1⟩
def FB(Z:N Qd)η:={z∈Z|OI z=η}
def cS C n:=2*lS C n*mC (C+1) n
def qr(H:Dt P D n C)d{G}o:=let J:=lH P C n r;show n*(∑η∈G,#(FB J η)^2)<=cS C n*r*fh P by let Z:=J;let h(η:SZ Qd)(_:η∈G):=(let k:=FB Z η;let m:=H;let p:=d;let A:=YD;let B:∀t∈k,OI t=η:=λz O=>(W O).2;(by
 rcases k.eN with h|h;simp[h];let⟨z,R,d⟩:=k.exists_min_image (λz=>#(Bk P z)) h;let O:=ZA<|A R;let G:={f∈(fx P z)|sN f z∈k};let l:=nQ<|qn O;let U f:=ig (nv f) P;let q(f)(c:f∈G):U f⊆Bk P z:=λ_ Y=>Xk ⟨_,QF nv (W c).1,Y⟩;let X(f)(c:f∈G):=((mf<|qn O).1 (W c).1).1.nv;let N:Sy G U D n C:=⟨λf c=>(ic (X f c) P).t m.iE,λf c x E y Y=>by apply ZK E;intro a N;apply ZK Y;intro b H;rw[pR<|X f c];exact m.cQ _ N _ H,m.ma⟩;rw[<-(Subset.antisymm (λt o=>by obtain⟨f,c,rfl⟩:=QJ o;exact(W c).2) λt o=>by obtain⟨f,c,rfl⟩:=(show t∈OI z by rw[B z R,<-B _ o];exact⟨SF 0,uS _,by simp[sN,sn,sD]⟩);exact QK ⟨f,QH ⟨(mf<|qn O).2 ⟨c,(W<|A o).1⟩,o⟩,rfl⟩:i0 (λf=>sN f z) G=k),Dj _ l,Dg l.injOn];refine(let V:=Bk P z;show #G^2*n^4<=#(ed V D)*∑i∈G,∑j∈G,#(U i∩U j)^2 by
  let B:=ed V D;let A (i):=U i×ˢ U i;let m (z:PC):=#{i∈G|z∈A i};let O:∑z∈B,m z=#G*n^2:=by
   unfold m;rw[SW B G _];let c (i)(H:i∈G):#{z∈B|z∈A i}=n^2:=by rw[Oq,Wq.2 (λz l=>let⟨a,b⟩:=QV l;QH ⟨Xa ⟨q _ H a,q _ H b⟩,N.cQ i H _ a _ b⟩:A i⊆B),Fa,N.iE i H,sq]
   exact(nN rfl c).t L
  let c (z):(m z)^2=#{p∈(G×ˢ G)|z∈(U p.1∩U p.2)×ˢ (U p.1∩U p.2)}:=by unfold m;rw[sq,<-Fa];congr 1;ext p;simp[A,FN,fp,jF];tauto
  let d:(#G*n^2)^2<=#B*(∑z∈B,(m z)^2):=by grind[qM]
  simp_rw[c] at d;rw[uw,<-wU,SW B (G×ˢ G) _,Zc] at d;exact d.t<|XZ<|ft λi _=>ft λj _=>by rw[sq,<-Fa];exact w λ_ h=>ZB h).t<|(v<|show #(ed (Bk P z) D)<=2*(lS C n*n*r)*#(Bk P z) by
  let⟨c,d⟩:=W<|A R;exact EB m.ma p (by
   exact Ns.Uo (iS m<|λf o=>ZK o λg G=>((mf<|qn c).1 G).1.nv)<|Xd.trans<|YE.t<|YE.t<|(Cr.RW m _).t<|NS (XD:3≠0) n)<|(NB ((show sC C n=(4000000000*(C+1)*lg n)*n by unfold sC;ring).le.trans<|v<|qa ..:sC C n<=lS C n*n) d).tq JR).t ?_;rw[Mu,VF];exact XZ<|ft λf c=>NB (d _ (W c).2)<|(let e:=c;let c (g)(G:g∈G):=(mf<|qn O).1<|YD G;let a (g):=comp g<|nv f;let o (g)(G:g∈G):#(ig (nv f) P∩ig (nv g) P)=HT P (a g):=by unfold HT a;rw[iC,<-iI (c g G).1,iR (c g G).1]
    let K:i0 a G⊆fx P (sN f z):=λg G=>ZK G λb H=>(mf<|qn (c f e).2).2 ⟨(c _ H).1.comp (c f e).1.nv,by rw[show a b=comp b (nv f) by rfl,SD,Ud (c f e).1];exact(c _ H).2⟩;Lt (by rw[Dg (by intro i j h;let u (x):=JA (λg=>At g<|At f x) h;simp only[a,Ac,uN (c _ e).1] at u;exact eo ZO (u 0)<|u 1:uj a).injOn];exact Iq<|nN rfl λg G=>by rw[o g G])<|Xf K):#k^2*n^4<=2*(lS C n*n*r)*(∑z∈k,Wk P z)));let c:=ft h;unfold FB at c;rw[<-Zl,<-VF,Vw (s:=Z) o] at c;apply YV<|Qw d 3;calc _=(∑η∈G,#(FB Z η)^2)*n^4:=by unfold Z;ring
 _<=_:=Lt c<|XZ<|(Xf YD).t<|show ∑z∈qd P,Wk P z<=mC (C+1) n*n^2*fh P by
  let d (z)(c:z∈qd P):Wk P z=∑f∈cT P,if f∈fx P z then #(Bk P z)*HT P f^2 else 0:=by let o:fx P z⊆cT P:=λ_ h=>Xk ⟨z,c,h⟩;rw[<-kF,Oq,Wq.2 o,<-VF];rfl
  rw[nN rfl d,YF,fh,VF];exact ft λf G=>by rw[<-kF,<-Zl];let h:=mK H<|show Cr.Pn P P f⊆P from YD;rw[pc _ _ (cm G).1] at h;exact(v<|(Xf<|λz c=>let c:=W c;ID c.1 ((mf<|qn c.1).1 c.2).2).t h).tq<|by unfold Ht HT;ring
 _=_:=by unfold cS;ring
def sQ(u:UN f)(q:I∈qd (Cr.Pn P Q f)):sN f I∈qd (ig f P∩Q):=let O{t}(H:t∈Cr.Pn P Q f):At f t∈ig f P∩Q:=jF.2 ⟨QF _ (W H).1,(W H).2⟩;let G:=QV q;let⟨c,d,l⟩:=XJ<|ZE G.1;ZL (Xa ⟨XK ⟨O c,O d,(inj u).ne l⟩,O (QV G.1).2⟩)<|O G.2
def mY(H:Dt P D n C)(R:Dt Q D n C)o G(W:n<=r^2*Ht P Q f)(w:8*mC (C+1) n*n*r^2<=M):=let S:=Cr.Pn P Q f;let B:={z∈(qd S)|#(Bk P z)<=M/\#(Bk Q<|sN f z)<=M};let a:=mC (C+1) n;let k:=Ht P Q f;let O:#S=k:=pc _ _ o;let J:0<n:=by have:=(fc<|show S⊆P from YD).t H.iE.le;change 2<=k at G;omega
 let T:=#(qd S\B);let q:T*M<=2*(a*n^2*k^3):=Lt (lower _ (λz=>#(Bk P z)+#(Bk Q<|sN f z)) λz c=>let⟨c,l⟩:=Xr c;og λh=>l<|QH ⟨c,XO⟩)<|(Xf Yd).t (by rw[sS,jw];exact NJ (O▸mK H YD) (by
  let hw:K (sN f) (qd S)⊆qd (ig f P∩Q):=by intro t Y;obtain⟨z,c,rfl⟩:=QJ Y;exact sQ o c
  let h:=(Xf hw).t<|mK R Zh;rw[Dg (Function.LeftInverse.injective<|Ud o).injOn]at h;exact h));let g:0<a:=mP _ _;by change k^4<=4*#B;linarith only[qb O G,(by apply YV (bP:0<2*a*n^2);exact ZZ<|ZY ((XZ<|XZ W:T*(8*a*n*n)<=_))<|(v<|(XZ w).t q:T*(8*a*n*r^2)*k<=_):4*T<=k^4),(Kq YD:T+#B=#(qd S))]
abbrev cx v(w:Dt Q D n C)q(u:∀f∈F,UN f)(X:∀f∈F,2<=Ht P Q f)(J:∀f∈F,n<=r^2*Ht P Q f):=show n*(∑f∈F,Ht P Q f^4)<=4*cS C n*r*(fh P+fh Q)by let L:=lH P C n r;let p:=lH Q C n r;let G:=K OI L∪K OI p;let W(f)(O:f∈F):Ht P Q f^4<=4*#{z∈L|sN f z∈p}:=(mY v w (u f O) (X f O) (J f O) (Zj<|Zj<|VN ..:8*mC (C+1) n*n*r^2<=lS C n*n*r^2)).t<|XZ<|fc λz c=>let⟨c,d,o⟩:=Qk c;QH ⟨QH ⟨qS YD c,d⟩,QH ⟨qS Zh<|sQ (u _ O) c,o⟩⟩;let l(z)(c:z∈L):OI z∈G:=Vf _<|QF _ c;let Y(z)(c:z∈p):OI z∈G:=FR _<|QF _ c;let h:=ft W;rw[<-VF]at h;let H:=NJ (qr v q l)<|qr w q Y;rw[<-Za]at H;exact ZW<|Lt (ZU<|h.t<|ZU<|((by rw[SW F L _,<-Vw l];apply ft;intro η _;apply Ur;intro z d;apply Fo (λf=>sN f z) _ (nQ<|qn<|YD<|ZA d).injOn;exact λf c=>QH ⟨(Qk c).2,((let a:=u _ (Qk c).1;show OI (sN f z)=OI z by ext t;constructor;rintro⟨g,G,rfl⟩;exact⟨comp g f,G.comp a,SD ..⟩;rintro⟨g,G,rfl⟩;exact⟨comp g<|nv f,G.comp a.nv,by rw[SD,Ud a]⟩)).t (Qk d).2⟩:_<=∑η∈G,#(FB L η)*#(FB p η))).t<|by rw[<-sS];apply ft;intro η _;rcases ka #(FB L η) #(FB p η) with e|e;exact(ZT e).t<|(sq _).ge.t<|qa ..;exact(ZU e).t<|(sq _).ge.t<|VN ..)<|(Xu ..).le.trans<|ZU H
def ki(q:Dt P D n C)(v:0<n)j(O:F⊆cT P)(R:0<r)(l:∀f∈F,r^2*HT P f<n)(H:∀f∈F,n<=(2^j*r)^2*HT P f):r*(∑f∈F,HT P f^5)<=32*cS C n*fh P:=by induction j generalizing F r with
 |zero=>simp[(iQ λf c=>(l f c).ng<|by simpa using H f c)]|succ j w=>
  let J:={f∈F|n<=(2*r)^2*HT P f};let o:J⊆F:=YD;let d:r^2*(∑f∈J,HT P f^5)<=n*(∑f∈J,HT P f^4):=by rw[VF,VF];exact ft λf c=>(Iq G).t<|Zj (l f<|o c).le
  rw[<-HZ o];linarith only[(NO ((Iq G).t<|(d.t<|cx q q v (λf c=>(cm<|O<|o c).1) (λf c=>(cm<|O<|o c).2)<|λ_ c=>(W c).2).tq G) R:r*(∑f∈J,HT P f^5)<=16*cS C n*fh P),w (F:=F\J) (Yd.t O) XO (λf c=>Yf λh=>Zk c<|QH<|ZJ (ZV c) h)<|λf c=>by rw[<-Mu,<-Ww];exact H f<|ZV c]
def k C n:=64*cS C n
lemma s C n:0<cS C n:=have:=mP (C+1) n;NX (NX (XD:0<2)<|(NX (XD:0<8) this).te<|VN ..) this
end Pt
end Cr
namespace Cr
namespace BL
variable{G:Type}[AK G][iY G][DE G]{A B D S T:N G}{x y t:G}{p:R}{a d u U:Q}{Y J:Type}{I:N Y}
section
variable[iY J]
def RW(x:J->Q)(t:Ki p->J):Q:=∏i,x (t i)
def gM(I:N Y)(x y:Y->J->Q)(p:R):Q:=𝔼 i∈I,𝔼 j∈I,(∑z,x i z*y j z)^p
lemma gE x y:gM I x y p=∑t:Ki p->J,(𝔼 i∈I,RW (x i) t)*(𝔼 j∈I,RW (y j) t):=by simp_rw[gM,(λx y p=>(by simpa[UO,Yv,yf,Fintype.piFinset_univ,KU,RW]using prod_univ_sum (λ_:Ki p=>(JZ:N J))<|λ_ j=>x j*y j:(∑j,x j*y j)^p=∑t:Ki p->J,RW x t*RW y t)),Ax,<-jx,<-UK]
end
section
variable[DE Y]
def ik(I:N Y)(i:Y):Q:=if i∈I then 1 else 0
lemma IN I(i:Y):0<=ik I i:=by rw[ik];split<;>simp
lemma Il I(i:Y):ik I i<=1:=by rw[ik];split<;>simp
lemma uk[iY Y](I:N Y):∑i,ik I i=#I:=by simp_all[ik]
lemma Oi[iY Y]I(f:Y->Q):∑i,ik I i*f i=∑i∈I,f i:=by simp_all[ik]
def dO(f g:G->Q)(x:G):Q:=∑z,f z*g (z+x)
def HT(A B:N G):=dO (ik A)<|ik B
def rK(A:N G):=HT A A
omit [DE G] in
lemma dW f g(x:G):dO f g x=dO g f (-x):=by apply yq<|Equiv.addRight x;intro z;simp[MO]
lemma i A B(x:G):HT A B x=∑z∈A,ik B (z+x):=Oi A _
abbrev k A B(x:G):=(by rw[i];exact KV ..:HT A B x=(#_:Q))
lemma Hn A B(x:G):0<=HT A B x:=by rw[k];simp
lemma Hh A B(x:G):HT A B x<=#A:=by rw[k];exact_mod_cast YE
lemma Kn A(x:G):rK A (-x)=rK A x:=(dW ..).s
end
def EG B U(x:G):=(#B:Q)<=rK B x+U
lemma EG.neg(h:EG B U x):EG B U<|-x:=by rwa[EG,Kn]
lemma EG.mono(h:EG B U x)(H:U<=d):EG B d x:=h.t<|KK H _
lemma EG.HT(h:EG B U x)(f:A⊆B):(#A:Q)<=HT A B x+U:=by
 rw[EG,rK]at h;rw[k]at h⊢;let c(S:N G):(#{z∈S|z+x∈B}:Q)+#{z∈S|z+x∉B}=#S:=by exact_mod_cast cA _
 linarith[h,(by exact_mod_cast XG:(#{z∈A|z+x∉B}:Q)<=#{z∈B|z+x∉B}),c A,c B]
def eY(c:B⊆D)(g:∀z∈B,z+x∈D)(e:(#D:Q)<=#B+U):EG B U x:=by let f:#{z∈B|z+x∉B}<=#(D\B):=Fo _ (λz Z=>XA ⟨g z (W Z).1,(W Z).2⟩)<|λ_ _ _ _ h=>va h;let i:=cA (s:=B)<|λz=>z+x∈B;rw[Iz c]at f;rw[EG,rK,k];linarith[(by exact_mod_cast(Zz<|w c):(#B:Q)+#B<=#{z∈B|z+x∈B}+#D),e]
lemma Ea(h:EG B U x)(H:A⊆B):(#A:Q)<=HT B A x+U:=by rw[HT,dW];exact h.neg.HT H
structure Wn(A B:N G)(a:Q):Prop where
 sub:A⊆B
 f:∀x∈B,-x∈B
 pos:0<a
 iE:a*#B=(#A:Q)
 lr:100<=a*#A
def MI(A B:N G)(a:Q)(x:G):Q:=(7/4*a)*ik B x-ik A x
def mj(A B:N G)(a:Q)(x:G):Q:=∑z,ik A z*MI A B a (x-z)
def SG(A:N G)x:=#{z∈A|x-z∈A}<=1
def Wn.mX(h:Wn A B a)(e:EG B (#A/100) x)(c:SG A x):17/10*(a*#A)<=mj A B a x:=by
 let Z:=#{z∈A|x-z∈A};rw[(let H:=h.f;(by rw[mj,Oi,i,<-KV,VF,<-ji];apply nN rfl;intro z _;simp[MI,ik,(by
  grind[VE,qD]:x-z∈B↔z+-x∈B)]:mj A B a x=(7/4*a)*HT A B (-x)-Z))];linarith[(Qh c:(Z:Q)<=1),ll (e.neg.HT h.sub) h.pos.le,h.lr]
omit [DE G] in
lemma Pq f(x y:G):(∑z,f (x+z)*f (y+z))=dO f f (x-y):=by apply yq<|Equiv.addLeft y;intro z;change _=f (y+z)*f (y+z+(x-y));rw[(by abel:y+z+(x-y)=x+z),MO]
def MN(I:N Y)(u:Y->G)(f:G->Q)(p:R):Q:=𝔼 i∈I,𝔼 j∈I,f (u i-u j)^p
def lf(h:Wn A B a)b(u:Y->G)(f:∀i∈I,∀j∈I,EG B (#A/100)<|u i-u j)(P:Even p)(c:∀z∈S,SG A z/\EG B (#A/100) z)(M:∀i∈I,∀j∈I,∀z∈S,z-(u i-u j)∈T)(L:(n0 T))(e:(#T:Q)*(2*(3/2)^p+1)<=2*#S*(17/10)^p):=show(3/2*(a*#A))^p<=MN I u (rK A) p by
 let F:=a*#A;let W:0<=F:=Lt hN h.lr;let l:#S*(17/10*F)^p<=∑t∈T,MN I u (λx=>mj A B a<|t+x) p:=by unfold MN;simp_rw[<-Ax];refine Rx b λi g=>Rx b λj o=>?_;let V:=K (λz=>z-(u i-u j)) S;let e:V⊆T:=Yg.2<|M i g j o;apply Lt _<|Zg e (f:=λt=>(λx=>(mj A B a x)^p)<|t+(u i-u j)) λ_ _ _=>(λ_=>P.pow_nonneg _) _;unfold V;rw[Dg ZS];simpa using ft (f:=λ_=>((17/10*F)^p)) (g:=λz=>(λx=>(mj A B a x)^p)<|z-(u i-u j)+(u i-u j))<|λz Z=>by rw[JJ];exact(λz Z=>wW bP (h.mX (c z Z).2 (c z Z).1) p) z Z
 let H:=ft (s:=T) λt _=>(by let H:=(let m:=λi z=>ik A<|u i+z;let y:=λj z=>MI A B a<|t-u j-z;show 2*gM I m y p<=gM I m m p+gM I y y p by rw[gE,gE,gE,VF,<-sS];exact ft λt _=>by grind[qg<|(𝔼 i∈I,RW (m i) t)-(𝔼 i∈I,RW (y i) t)]);simp[gM,(λn q r(v:G)(C:G)(D:G)=>(by apply yq<|Equiv.addLeft C;intro z;change _=ik n (C+z)*MI _ _ _ (v+(C-D)-(C+z));rw[show v+(C-D)-(C+z)=v-D-z by abel]:_=mj n q r (v+(C-D)))),Pq,(λn(q:G)(r:G)(v:G)=>show _=dO n n (r-v) by apply yq<|Equiv.subLeft<|q-r;intro z;change _=n (q-r-z)*n (q-r-z+(r-v));rw[show q-r-z+(r-v)=q-v-z by abel])] at H;refine H.t<|aa (GJ _) ?_;unfold MN;rw[<-Wx b<|(a*#A)^p,<-Yx];apply Vx;intro i c;rw[<-Wx b<|(a*#A)^p,<-Yx];exact Vx λj V=>(let d:=u i-u j;let k:=f i c j V;by
  rw[<-P.pow_abs];apply(wW (Xb _) (show|dO (MI A B a) (MI A B a) d|<=max (rK A d) (a*#A) by
   rw[(λn q r(v:G)=>(by simp[rK,HT,dO,MI,VF,<-ji,<-sS];exact E:dO (MI n q r) (MI n q r) v=rK n v+(7/4*r)*((7/4*r)*rK q v-HT n q v-HT q n v))),aL];have H:=h.pos;have j:(#A:Q)<=#B:=by exact_mod_cast w h.sub
   have M:=k.HT h.sub;have f:=Ea k h.sub;have l:99/100*(#A:Q)<=a*rK B d:=YA ((ll (by unfold EG at k;linarith:99/100*(#B:Q)<=rK B d) H.le)) h.iE;have L:a*rK B d<=(#A:Q):=(ll (Hh B B d) H.le).tq h.iE;exact⟨have g:0<=rK A d:=Hn _ _ _;have i:=ll (by have V:HT B A d<=(#A:Q):=(dW _ _ _).trans_le<|Hh A B _;linarith[Hh A B d]:-(#A:Q)/2<=7/4*a*rK B d-HT A B d-HT B A d) H.le;(neg_le_neg<|xr _ _).t<|YY i g h.lr,(add_le_of_nonpos_right<|Mg bP XL).t<|xf _ _⟩) p).t;rcases ka (rK A d)<|a*#A with H|H;rw[max_eq_right H];exact IY<|P.pow_nonneg _;rw[max_eq_left H];exact Zd<|P.pow_nonneg _):2*MN I u (λx=>mj A B a<|t+x) p<=MN I u (rK A) p+(MN I u (rK A) p+(a*#A)^p));rw[<-VF,Fq,nK] at H;rw[uw] at l⊢;apply Zf _ (show(0:Q)<#T by exact Qh L.card_pos);change 2*_<=#T*(_+(_+F^p)) at H;unfold F at*;exact YY ((uO e<|P.pow_nonneg F)) H l
end BL
namespace Gg
variable{G:Type}[AK G][iY G][DE G]{A B C D S X Y T:N G}{x t:G}{p q r k:R}{a u:Q}{J Z:Type}{I:N J}{K:N Z}
open BL
def aE(I:N J)p:N<|Ki p->J:=Fintype.piFinset<|λ_=>I
def mE{t}:t∈aE I p↔∀i,t i∈I:=Fintype.mem_piFinset
lemma ss(I:N J) p:#(aE I p)=(#I)^p:=by simp[aE,Fintype.card_piFinset]
lemma sm(h:(n0 I))p:(n0<|aE I p):=XE<|by rw[ss];exact P
lemma sJ I p{R:Type}[CommSemiring R](f:J->R):(∑x∈I,f x)^p=∑t∈aE I p,∏i,f (t i):=by simpa[aE,UO,Yv,yf]using prod_univ_sum (λ_:Ki p=>I)<|λ_=>f
omit [iY G] in
def M(A X:N G) t(q:Ki p->G):={x∈X|∀i,q i+(x+t)∈A}
omit [iY G] in
lemma FO A X t(q:Ki p->G)(h:x∈X):ik (M A X t q) x=∏i,ik A (q i+(x+t)):=by simp[ik,M,h,prod_ite_zero]
def vA(S:N G)(x:G):Q:=100*ik S x-99
def oE(S X Y:N G):Q:=𝔼 x∈X,𝔼 y∈Y,vA S (x-y)
def cy(H:B-D⊆T)(h:A⊆B)S t p:let X:=M A C t;let Y:=M A D 0
 (∑q∈aE T p,#(X q)*(#(Y q):Q)*oE S (X q) (Y q))=∑x∈C,∑y∈D,rK A (x-y+t)^p*vA S (x-y):=by intro X Y;let e(q:Ki p->G):=(let d:=X q;let g:d⊆C:=YD;let j:(Y q)⊆D:=YD;(let a{I X}(h:X⊆I)(f:G->Q):∑i∈I,ik X i*f i=#X*𝔼 i∈X,f i:=(by simp[Kv,ik,ite_mul,OM,Mz,Om,Wq.2 h];by_cases H:(n0 X);exact(vC _ P).s;simp[fy.1 H]);by simp_rw[Mu,<-VF,a j];rw[a g,oE,<-jx]:(∑x∈C,∑y∈D,ik d x*ik (Y q) y*vA S (x-y))=#d*(#(Y q):Q)*oE S d (Y q)));simp_rw[<-e];rw[YF];apply nN rfl;intro x c;rw[YF];exact nN rfl λy f=>by rw[<-Zl,(let a:=h;λt p=>show(∑q∈aE T p,ik (M A C t q) x*ik (M A D 0 q) y)=rK A (x-y+t)^p by
  rw[(by
   let w:=Pq (ik A) (x+t)<|y+0;rw[show x+t-(y+0)=x-y+t by abel]at w;rw[rK,BL.HT,<-w];simp_rw[zm<|x+t,zm<|y+0]
   symm;apply sum_subset<|Gv _;intro z _ h;rw[show ik A (z+(y+0))=0 from iW<|λc=>h<|H<|Ib.2 ⟨_,a c,y,f,L⟩,MZ]:rK A (x-y+t)=∑z∈T,ik A (z+(x+t))*ik A (z+(y+0))),sJ];exact nN rfl λq _=>by rw[FO _ _ _ _ c,FO _ _ _ _ f,KU])]
structure Rc(X C:N J)(k:R):Prop where
 sub:X⊆C
 lv:(n0 X)
 lr:(#C:Q)<=2^k*#X
abbrev vg h(f:J->Q):=(by rw[Kv,vf P,MO]:a<=𝔼 i∈I,f i↔(#I:Q)*a<=∑i∈I,f i)
def wV h H(f:J->Z->Q):=(by rw[vg h];simp_rw[Kv];rw[<-xv,vf P,ku]:a<=𝔼 i∈I,𝔼 j∈K,f i j↔(#I:Q)*#K*a<=∑i∈I,∑j∈K,f i j)
def pP(A C D:N G)t u:={z∈(C-D)|13/10*u<=rK A (z+t)}
def ki(c:(n0 C))(H:(n0 D))(f:0<=u)(P:100<=p)(e:(3/2*u)^p<=𝔼 x∈C,𝔼 y∈D,rK A (x-y+t)^p):u^p<=𝔼 x∈C,𝔼 y∈D,rK A (x-y+t)^p*vA (pP A C D t u) (x-y):=by
 let T:=(13/10*u)^p;let l:(𝔼 x∈C,𝔼 y∈D,(rK A (x-y+t)^p-100*T))<=𝔼 x∈C,𝔼 y∈D,rK A (x-y+t)^p*vA _ (x-y):=by refine Vx λx g=>Vx λy i=>?_;by_cases m:13/10*u<=rK A (x-y+t);rw[vA,ik,iZ<|show x-y∈pP A C D t u from ZD (Ib.2 E) m];norm_num;positivity;rw[vA,ik,iW (λh=>m (W h).2:x-y∉pP A C D t u)];grind[wW (show 0<=rK A (x-y+t)from Hn _ _ _) (kg m) p]
 simp only[Xx,Wx H,Wx c]at l;exact(le_sub_iff_add_le.2<|(by let h:=uO (Lt hN<|wG (hN:(1:Q)<=15/13) P:(101:Q)<=(15/13)^p) (bP:0<=T);rw[<-uw,(JR:(15/13:Q)*(13/10*u)=3/2*u)]at h;exact YA (wW f (XL:u<=13/10*u) p) h:_<=_).t e).t l
abbrev cw c(h:(n0 D))(f:A⊆B)(l:B-D⊆T)(e:(n0 T))(V:(#T:Q)^p<=2^k*u^p)(j:u^p<=𝔼 x∈C,𝔼 y∈D,rK A (x-y+t)^p*vA S (x-y)):=let n{X Y}(i:X⊆C)(j:Y⊆D)(g:#C*(#D:Q)<=2^k*(#X*(#Y:Q)*oE S X Y)):=(let W:=Xt P g;let e:=g.t (ll (mB P (by
  by_cases b:(n0 X)
  · by_cases d:(n0 Y);exact vx b λx _=>vx d λy _=>by grind[vA,Il]
    simp[oE,fy.1 d]
  simp[oE,fy.1 b])) P);let l:=Xh (show#C*(#D:Q)<=2^k*#X*#D by rw[Mu];exact e.t<|XG) P;let m:=Zf (by rw[Xu];exact e.t<|XG:#C*(#D:Q)<=#C*(2^k*#Y)) P;let f:=XE<|Qh<|xg (Xt P l) P;let H:=XE<|Qh<|xg (Xt P m) P;⟨⟨i,f,l⟩,⟨j,H,m⟩,(let a:=(xg (xg W P) P).le;by simp[oE,vA,Xx,<-jx,Wx H,Wx f]at a;exact Yk a)⟩:Rc X C k/\Rc Y D k/\99/100<=𝔼 x∈X,𝔼 y∈Y,ik S (x-y));(let X:=M (p:=p) A C t;let Y:=M (p:=p) A D 0;let⟨q,_,i⟩:=nx (sm e _) (show #C*(#D:Q)<=𝔼 q∈aE T p,2^k*(#(X q)*(#(Y q):Q)*oE S (X q) (Y q)) by rw[vg<|sm e _,ss,Ny,<-VF];let H:=cy (C:=C) l f S t p;change(∑q∈aE T p,#(X q)*(#(Y q):Q)*oE S (X q) (Y q))=_ at H;rw[H];apply Lt _<|ll ((wV c h _).1 j) P;exact(uO V P).tq JR);⟨_,_,n YD YD i⟩:∃X Y,Rc X C k/\Rc Y D k/\99/100<=𝔼 x∈X,𝔼 y∈Y,ik S (x-y))
def Qf(h:Wn A B a)(c:(n0 C))(H:(n0 D))(i:∀x∈C,∀y∈D,∀b∈C,∀d∈D,EG B (#A/100)<|x+y-(b+d))(L:∀z∈S,SG A z/\EG B (#A/100) z)(e:∀x∈C,∀y∈D,∀b∈C,∀d∈D,∀z∈S,z-(x+y-(b+d))∈T)(o:(n0 T))(w:500<=r)(j:(#T:Q)<=8*2^r*#S)(g:1<=2*2^r*a)(M:(#(B-D):Q)<=2*#B):∃t X Y,Rc X C (r^3)/\Rc Y D (r^3)/\99/100<=𝔼 x∈X,𝔼 y∈Y,ik (pP A C D t<|a*#A) (x-y):=by let k:=c;let q:1<=r:=F;let⟨t,_,V⟩:∃t∈D-C,(3/2*(a*#A))^(100*r)<=𝔼 x∈C,𝔼 y∈D,rK A (x-y+t)^(100*r):=(by let e:=lf h (k.product H) (λu=>u.1+u.2) (λ_ H _ c=>E) (Even.mul_right (XD:Even 100) _) L (λ_ H _ c=>e _ (ZE H) _ (ZH H) _ (ZE c) _<|ZH c) o (by apply(uO j P).t;linarith only[ll (by rw[wU,wU];apply(uO (uO (by simpa using wG (hN:(1:Q)<=12) q) P) P).t;rw[<-uw,<-uw];exact wW P hN _:(12:Q)*2^r*(3/2)^(100*r)<=(17/10)^(100*r)) (P:(0:Q)<=#S),ll (OW hN:(1:Q)<=(3/2)^(100*r)) (P:(0:Q)<=2^r*#S)]);simp[MN,expect_product] at e;rw[ux] at e;let⟨y,c,W⟩:=nx H e;rw[ux] at W;let⟨x,H,V⟩:=nx k W;exact⟨_,Ib.2 ⟨_,c,_,H,rfl⟩,V.tq<|Zx rfl λu _=>Zx rfl λv _=>by rw[(by abel:u+y-(x+v)=u-v+(y-x))]⟩);exact⟨t,cw c H h.sub (Subset.refl _) ((by by_contra e;let f:=h.iE;rw[fy.1 e,Vy,Qz,MZ] at f;let l:=h.lr;rw[<-f,MZ] at l;norm_num at l:(n0 B)).sub H) (by let c:=h.pos;apply(wW P (by rw[<-h.iE,Xw,MO 2 r,wU];linarith only[(uO (wW hN g 2) (P:(0:Q)<=#B)),M]:(#(B-D):Q)<=2^(2*r+3)*(a*#A))<|100*r).t;rw[uw,<-wU];exact uO (wG hN<|by nlinarith only[nA (r*r) w,nA r w]) P)<|ki c H (Yk h.lr) F V⟩
end Gg
namespace Hy
variable{G:Type}[AK G][iY G][DE G]{C D S X Y T:N G}{x y t:G}{p q r s k m n:R}{a b u K:Q}{ι:Type}{I:N ι}
open BL Gg
lemma Lw(h:|u|<=1/2):u-2*u^2<=VR (1+u):=by
 let⟨l,c⟩:=Xm h;let P:0<1+u:=XL;let e:=rS<|Kk.2 P;rw[Real.log_inv]at e;suffices H:(1+u)⁻¹<=1-u+2*u^2 by linarith
 rw[inv_le_iff_one_le_mul₀ P];grind[Ye (qg u) (XL:0<=1+2*u)]
def j(K:Q)(f:ι->Q)(q:Ki p->ι):Q:=∏i,(1+K/4*f (q i))
lemma kv(H:(n0 I))K{f}(h:𝔼 i∈I,f i=0)p:𝔼 q∈aE I p,j K f q=1:=by unfold j;rw[<-(by rw[Kv,div_pow,sJ,Kv,ss,Ny]:(𝔼 x∈I,(λi=>1+K/4*f i) x)^p=𝔼 t∈aE I p,∏i,(λi=>1+K/4*f i) (t i)),Yx,Wx H,<-jx,h,MZ,dz,OG]
lemma Ub(e:|K|<=1)(H:|u|<=1):0<1+K/4*u/\K/4*u-K^2/8<=VR (1+K/4*u):=let h:|K/4*u|<=|K|/4:=by rw[aM,Zv,Yo (hN:(0:Q)<4)];exact mB XB H
 let P:=sj.2 (by simpa[Zv]using h:|K/4*u|<=|K/4|);by grind[Lt,Lw]
def sK{q:Ki p->ι}(e:|K|<=1){f}(h:∀i,|f i|<=1):0<j K f q:=prod_pos λ_ _=>(Ub e<|h _).1
def kh{q:Ki p->ι}(e:|K|<=1){f}(H:∀i,|f i|<=1)(c:(k:Q)<=p*K^2/8)(g:p*K^2<=K*∑i,f (q i)):(2:Q)^k<=j K f q:=(Real.log_le_log_iff L<|sK e H).1<|by rw[j,YR,Real.log_prod<|λ_ _=>(Ub e<|H _).1.ne'];let l:=ft (s:=JZ)<|λi _=>(Ub e<|H<|q i).2;rw[ji,<-VF,Fq,Yv,yf,nK]at l;let h:(k:Q)*VR 2<=k:=mB L<|Yk Real.log_two_lt_d9;grind[Lt]
def ny K f(q:Ki p->ι):=j K f q+j (-K) f q
def PP{q:Ki p->ι}e{f}h:=show 0<ny K f q from add_pos (sK e h)<|sK (by rwa[Ay]) h
abbrev Aa I(f:ι->Q):=show|𝔼 i∈I,f i|<=_ from Xo ⟨by rw[<-expect_neg_distrib];exact Vx E,Vx λi _=>Yb _⟩
def fq(S Y:N G)(x:G):Q:=𝔼 y∈Y,ik S (x-y)
def dF(S Y:N G)(x y:G):Q:=ik S (x-y)-fq S Y x
def TL(S:N G)(q:Ki p->G)(x:G):Q:=𝔼 i,ik S (x-q i)
omit [iY G] in
abbrev dA h S x y:=(by let H:0<=fq S Y x:=expect_nonneg λ_ _=>IN ..;let e:fq S Y x<=1:=vx h λ_ _=>Il ..;grind[dF,IN,Il]:|dF S Y x y|<=1)
omit [iY G] in
abbrev Ir h S x:=(by unfold dF fq;rw[Xx,Wx h,yu]:𝔼 y∈Y,dF S Y x y=0)
abbrev kV(H:0<a){f:ι->Q}g(c:∀i,0<=f i)(h:𝔼 i∈I,f i<=a):=let V:=#{i∈I|f i<=2*a};show#I<=2*V by
 let e:∑d∈I,2*a<=∑i∈I,(f i+(2*a)*(if f i<=2*a then(1:Q)else 0)):=ft λi _=>by split<;>linarith[c i]
 rw[Fq,nK,sS,<-VF,KV]at e;rw[Kv,vF P]at h;exact Qh (by apply Zf _ H;linarith[e,h]:(#I:Q)<=2*V)
def cS(S D Y:N G)(K:Q)(q:Ki p->G):Q:=∑x∈S+D,ny K (dF S Y x) q
def Go(S D Y C:N G)K p:={q∈(aE Y p)|cS S D Y K q<=8*#C}
def oh X(f:G->Q)t:=𝔼 x∈X,f (x+t)
omit [iY G] in
abbrev oa c(w:Y⊆D)(e:0<=K) H(j:(k:Q)<=p*K^2/8)(P:0<p){q}(o:q∈aE Y p) S X(t:G):=let F:=cS S D Y K q;let Z:=∑x∈X,|TL S q (x+t)-fq S Y (x+t)|;(let V:={x∈X|x+t∈S+D};let L (x:G):=ny K (dF S Y x) q;let i:∑x∈V,L (x+t)<=F:=by rw[<-Dg<|λ_ _ _ _ h=>va h];exact Zg E<|λz _ _=>(λz=>(PP (by rwa[an e])<|dA c S z).le) z
 let l:Z<=∑x∈X,(K+(if x+t∈S+D then L<|x+t else 0)/2^k):=by
  refine ft λx _=>?_;split;let s:=univ_nonempty_iff.2<|Fin.pos_iff_nonempty.1 P;let b:=dF S Y<|x+t;let m:=dA c S<|x+t;let H:|𝔼 i,b (q i)|<=K+ny K b q/2^k:=(by
   let c:|K|<=1:=by rwa[an e]
   let g:|(-K)|<=1:=by rwa[Ay]
   let z:0<(p:Q):=bP;by_cases h:|𝔼 i,b (q i)|<=K;exact h.t<|Zd<|div_nonneg (PP c m).le bP;apply ((Aa ..).t<|vx s λi _=>m _).t;apply le_add_of_nonneg_of_le e;rw[one_le_div bP];rw[Kv,Yv,yf] at h;rcases lt_abs.1<|Yf h with h|h;exact(kh c m j<|Yk<|(ll ((lt_div_iff₀ z).1 h).le e)).t<|Zd (sK g m).le;rw[<-neg_div] at h;exact(kh g m (by rwa[neg_sq])<|Yk<|(ll ((lt_div_iff₀ z).1 h).le e)).t<|IY (sK c m).le);unfold TL;change|𝔼 i,(ik S ((x+t)-q i)-fq S Y (x+t))|<=_ at H;rwa[Xx,Wx s] at H
  next A=>simpa[(let a:=x+t;show TL S q a-fq S Y a=0 by let V (y:G)(H:y∈Y):ik S (a-y)=0:=iW λh=>A<|CF.2 ⟨_,h,_,w H,JJ ..⟩;let h:TL S q a=𝔼 d:Ki p,(0:Q):=Zx rfl λ_ _=>V _<|mE.1 o _;let f:fq S Y a=𝔼 d∈Y,(0:Q):=Zx rfl E;simp[h,f])] using e
 by rw[sS,Fq,nK,<-xv,<-kF] at l;exact l.t XG:Z<=#X*K+F/2^k)
omit [iY G] in
abbrev Qn j(i:(n0 Y))(f:Y⊆D)(e:0<=K)(h:K<=1)(H:(k:Q)<=p*K^2/8)(P:0<p){q}(c:q∈Go S D Y C K p)(B:8*(#C:Q)<=#X*K*2^k)(t:G):=(by unfold oh;rw[<-Xx];apply(Aa ..).t;rw[Kv,vF bP];exact(oa i f e h H P (ZA c) S X t).t<|YQ<|((vF bP).2<|(ZB c).t B):|oh X (TL S q) t-oh X (fq S Y) t|<=2*K)
def sI(q:Ki p->G)x:=λi=>q i-x
omit [iY G] in
lemma Gi(e:Y⊆D){U}(f:U⊆aE Y p)(c:x∈T):#U<=#{q∈(aE (D+T) p)|sI q x∈U}:=Fo _ (λq H=>ZD (mE.2 λi=>CF.2 ⟨_,e<|mE.1 (f H) i,_,c,rfl⟩)<|by rwa[(by ext;simp[sI]:sI _ x=q)])<|by solve_by_elim[va,kr]
omit [AK G][iY G][DE G] in
lemma ld(h:Rc Y D k)(H:#Y^p<=2*m)(c:#T*m<=(#D*2)^p*#X):#T<=2^(1+(k+1)*p)*#X:=by apply Xh _<|QE (n:=p) h.lv.card_pos;calc _<=2*((#D*2)^p*#X):=Lt (XZ H)<|by rw[Xu];exact F
  _<=2*((2^(k+1)*#Y)^p*#X):=NU 2<|v<|ZQ<|(v<|Qh h.lr).tq<|JR
  _=_:=JR
def TF(r:R):Q:=((r:Q)^6)⁻¹
lemma TY(h:1<=r):0<TF r:=by rw[TF];bound
def Jl(h:1<=r):TF r<=1:=iw<|OW<|Qh h
def Na(T:N G)(f:G->Q)K:=∀t,∀x∈T,∀y∈T,|f (t+(x-y))-f t|<=K
omit [iY G] in
abbrev cQ(g:500<=r)(j:Rc X C<|r^3)(l:Rc Y D<|r^3){q}(o:sI q x∈Go S D Y C (TF r) (r^16))(V:sI q y∈Go S D Y C (TF r) (r^16))(t:G):=let J:=oh X<|fq S Y;show |J (t+(x-y))-J t|<=4*TF r by
 let e (z:G)(Z:sI q z∈Go S D Y C (TF r) (r^16)):=Qn j.lv l.lv l.sub (TY F).le (Jl F) (by let H:(500:Q)<=r:=Qh g;rw[TF];push_cast;field_simp;linarith) P Z (by
  rw[TF,ku _ _<|2^_,<-vQ,vf P];linarith only[ll (Lt ((ll (wW P (show (r:Q)<=2^r by exact_mod_cast(Yw).le) _) P:_<=8*2^(r^3)*((2:Q)^r)^6))<|Lt (Iq<|by rw[Xw,Xw,wU 2 r];norm_num)<|wG hN (by nlinarith only[g,(nA r g),nA r<|nA r g]:3+r^3+r*6<=4*r^3)) (P:(0:Q)<=#X),uO j.lr (P:(0:Q)<=(r:Q)^6)]:_<=#X*TF r*2^(4*r^3));let f:oh X (TL S<|sI q y) (t+(x-y))=oh X (TL S<|sI q x) t:=Zx rfl λz _=>Zx rfl λi _=>by unfold sI;rw[(by abel:z+(t+(x-y))-(q i-y)=z+t-(q i-x))]
 let⟨L,h⟩:=Xm<|e y V<|t+(x-y);let⟨H,c⟩:=Xm<|e x o t;exact E
omit [iY G] in
lemma Qi(e:500<=r)(H:Rc X C<|r^3)(h:Rc Y D<|r^3)(f:(n0 T))(w:#(S+D)<=2*#C)(g:#(D+T)<=2*#D):∃U:N G,Rc U T (r^20)/\Na U (oh X<|fq S Y) (4*TF r):=let V:=Go S D Y C (TF r)<|r^16;let i:|TF r|<=1:=by rw[Yo<|TY F];exact Jl F
 let M:=(let n:=TF r;let u:=H.lv.mono H.sub;let y:=h.lv;let A:=r^16;let a(H){f}(h p):=(show 𝔼 q∈aE Y p,ny n f q=2 by unfold ny;rw[Yx,kv H _ h,kv H _ h];norm_num);let c:=kV P (sm y A) (λq=>sum_nonneg λx _=>(PP i<|dA y S x).le) (show 𝔼 q∈aE Y A,cS S D Y n q<=4*#C by unfold cS;rw[Ax];simp_rw[a y<|Ir y _ _];rw[Fq,nK];grind[show(#(S+D):Q)<=2*#C by exact_mod_cast w]);by rwa[ss,(JR:(2:Q)*(4*#C)=8*#C)] at c);let p:=r^16;let a:=h.lv.mono h.sub;let b:=f;let k:=V;let m:=h.sub;let j:=show V⊆_ from KF _ _;let⟨q,o⟩:_:=(show ∃q:Ki p->G,#T*#k<=#(D+T)^p*#{x∈T|sI q x∈k} by
  let V:=aE (D+T) p;let f (q:Ki p->G):=#{x∈T|sI q x∈k};let⟨q,_,c⟩:=Qx V f<|sm (a.add b) p;refine⟨q,(show #T*#k<=∑q∈V,f q by let h:∑ d∈T,#k<=∑x∈T,(#{q∈V|sI q x∈k}):=ft λ_ l=>Gi m j l;rw[Fq,uQ] at h;apply h.tq;simp only[f,FW];rw[YF]).t ?_⟩;let h:=ft (s:=V) c;rwa[Fq,uQ,show #V=_ from ss ..] at h);let U:={z∈T|sI q z∈V};let c:=ld h M<|o.t<|v<|ZQ<|g.tq<|MO _ _;let l:=c.t<|nA #U (NW P (by let c:1<=r^16:=Nat.one_le_pow _ _ F;nlinarith[nA (r^16) (Nat.one_le_pow _ _ F:1<=r^3)]:_<=r^20));⟨U,⟨KF _ _,(XE E),Qh l⟩,λt _ L _ O=>cQ e H h E (W O).2 t⟩
end Hy
namespace AO
variable{N:R}[eZ N]{A B C D S X Y T U W:F0<|q N}{x y t j:q N}{r k:R}{a b u:Q}{ι:Type}{I:F0 ι}
open BL Gg Hy
def Ph(j x:q N):=ZMod.stdAddChar<|-(x*j)
def c S(j:q N):=∑x∈S,Ph j x
def p S(j:q N):=𝔼 x∈S,Ph j x
@[simp] lemma pN(j x:q N):‖Ph j x‖=1:=AddChar.norm_apply ..
@[simp] lemma pz(j:q N):Ph j 0=1:=by simp[Ph]
lemma pA(j x y:q N):Ph j (x+y)=Ph j x*Ph j y:=by simp only[Ph,qm,neg_add,AddChar.map_add_eq_mul]
lemma m(j x:q N):Ph j (-x)=Ph (-j) x:=by simp[Ph]
lemma h(j x:q N):Ph j (-x)=conj (Ph j x):=by apply uE (zi.1<|L:Ph j x≠0);rw[<-pA,qc,pz,Complex.mul_conj',pN];simp
lemma Pg(j x:q N):‖Ph j (-x)-1‖=‖Ph j x-1‖:=by rw[h,<-Gj<|Ph j x-1,Zm,JK]
lemma aJ S(j:q N):c S (-j)=conj (c S j):=by simp[c,mD,<-m,h]
lemma fQ S(j:q N):p S j=c S j/#S:=Kv ..
def CL S(j:q N):‖p S j‖<=1:=by rw[fQ,Wv,oe];by_cases h:(n0 S);rw[vO P];exact(vu ..).t L;simp[fy.1 h]
lemma iO S(x:q N):(N:O)*ik S x=∑j,c S j*Ph j (-x):=by let e:=kr (ZMod.dft_dft<|λx=>(ik S x:O))<|-x;rw[(λS=>(by ext1 j;simp[ZMod.dft_apply,uQ,ik,apply_ite Complex.ofReal,CW,Complex.ofReal_zero,mul_ite,Yu,MZ,Om,univ_inter];rfl:ZMod.dft (λx=>(ik S x:O))=c S)),ZMod.dft_apply,QW,uQ]at e;refine e.s.t<|nN rfl λj _=>?_;rw[uQ,MO,(λj x=>(by rw[Ph,MO,Ph]:Ph j x=Ph x j))];rfl
lemma eG(S:F0<|q N):∑j,‖c S j‖^2=(N:Q)*#S:=Jj<|by push_cast;rw[(by rw[<-VF,<-Complex.ofReal_sum];simp[ik]:(N:O)*#S=∑x∈S,(N:O)*ik S x)];simp_rw[iO];rw[YF];apply nN rfl;intro j _;simp_rw[<-VF,m];change _=c S j*c S (-j);rw[aJ,Complex.mul_conj']
def Z(f:q N->Q)(g:q N->O):=∀t,(N:O)*f t=∑j,g j*Ph j (-t)
def Z.d{f}{g}(h:Z f g)I(u:ι->q N):Z (λt=>𝔼 i∈I,f (t+u i))<|λj=>g j*𝔼 i∈I,Ph j (-u i):=λt=>by rw[Complex.ofReal_expect,jx];simp_rw[h _,neg_add,pA,Ax];apply nN rfl;intro j _;rw[jx,UK];exact G
def wK(U:F0<|q N):R->(q N->Q)->q N->Q
 | 0,f=>f
 |k+1,f=>λt=>𝔼 x∈U,𝔼 y∈U,wK U k f (t+(x-y))
def z U(j:q N):=p U j*p U (-j)
def Z.e{f}{g:q N->O}(h:Z f g)U k:Z (wK U k f)<|λj=>g j*(z U j)^k:=by induction k with
 |zero=>simpa[wK]using h
 |succ k i=>let V:=(i.d U<|λy=>-y).d U id;simp[id_eq,QW,m,qo]at V;simpa[z,p,wK,Ww,Mu,qD]using V
def FX U k(x:q N):=∀j,1/2<=‖p U j‖->(2:Q)^k*‖Ph j x-1‖<=1
lemma SF(h:FX U k x)X Y S:let f:=wK U k<|oh X<|fq S Y;#X*(2:Q)^k*|f x-f 0|<=2*((#S:Q)+#X):=by intro f;let g(j:q N):=c S j*p Y j*p X (-j)*z U j^k;let e:Z f g:=((by let H:Z (ik S)<|c S:=iO S;let h:=(H.d Y<|λy=>-y).d X id;simp[id_eq,QW,m,<-qD]at h;unfold oh fq p;grind[zm,Zx]:Z _ _)).e U k;let V:=vu JZ<|λj=>g j*(Ph j (-x)-1);rw[<-(by rw[VC,Zb,e x,e 0,<-ji];simp[pz,Zb]:(N:O)*((f x-f 0:Q):O)=∑j,g j*(Ph j (-x)-1)),Nk,oe,cr,Jq]at V;let H:=ft (s:=JZ) λj _=>(by
 let H:(#X:Q)*‖p X<|-j‖=‖c X<|-j‖:=by rw[fQ,Wv,oe];by_cases n:(n0 X);exact vC _ P;simp[fy.1 n,c]
 simp only[Nk,zw,Pg];calc _=‖p Y j‖*(((2:Q)^k*(‖z U j‖^k*‖Ph j x-1‖))*(‖c S j‖*(#X*‖p X<|-j‖))):=G
  _<=_:=by rw[H];exact(jo P<|CL ..).t<|uO (by
   let e:‖z U j‖<=‖p U j‖:=by rw[z,Nk];exact mB P<|CL ..
   rcases ka (1/2:Q) _ with H|H;rw[Xu];exact(JW (xw P<|e.t<|CL ..) P<|h j H).t hN;rw[<-Mu,<-uw];exact(jo P<|xw P XL).t<|(Zu ..).t<|by simp;norm_num) P:#X*(2:Q)^k*‖c S j*p Y j*p X (-j)*z U j^k*(Ph j (-x)-1)‖<=2*(‖c S j‖*‖c X<|-j‖));rw[<-VF,<-VF] at H;apply Zf _ (by exact_mod_cast Nf<|NeZero.ne N:(0:Q)<N);linarith only[((ll V P).t H).t<|ll (by rw[Za,<-eG,<-eG,<-sS];exact ft λj _=>by rw[aJ,Gj];let l:=‖c X j‖;linarith[qg<|‖c S j‖-l,qg ‖c S j‖,qg l]:_<=(N:Q)*(#S+(#X:Q))) hN]
omit [eZ N] in
abbrev ma(f:500<=r)(c:Rc X C<|r^3) g:=(by let h:(#S:Q)<=2*#C:=Qh g;let V:=ll (wG (hN:(1:Q)<=2) (by have:=nA (r^3) f;grind[Nat.one_le_pow]:10+r^3<=r^4)) (P:(0:Q)<=#X);rw[Xw] at V;linarith[h,(by exact_mod_cast w c.sub:(#X:Q)<=#C),V,c.lr,(P:0<=(#C:Q))]:200*((#S:Q)+#X)<=#X*(2:Q)^(r^4))
def IE{z}H(h:b*#A<=𝔼 w∈W,rK A (w+z)):=show∃t,#W*b<=HT W A t by simp[rK,i,Ax]at h;let⟨x,_,c⟩:=nx H (by rwa[vg H,MO]:b<=𝔼 x∈A,𝔼 w∈W,ik A (x+(w+z)));refine⟨x+z,?_⟩;by_cases d:(n0 W);rw[i];rw[vg d]at c;grind[add_left_comm,nN];simp[i,fy.1 d]
abbrev gG(h:Wn A B a)o G d(i:∀w∈W,96/100<=𝔼 x∈X,𝔼 y∈Y,ik (pP A C D t<|a*#A) (x+w-y)):=let V:=a*#A;(by
 let c(z:q N):13/10*V*ik (pP A C D t V) z<=rK A (z+t):=by
  rw[ik];split;next f=>rw[Yu];exact(Qk f).2
  rw[MZ];exact Hn ..
 let e:6/5*a*#A<=𝔼 w∈W,𝔼 x∈X,𝔼 y∈Y,rK A (w+(x-y+t)):=Rx d λw H=>Lt (b:=13/10*V*(96/100)) (Yk h.lr)<|(ll (i w H)<|Yk h.lr).t<|by rw[jx];refine Vx λx _=>?_;rw[jx];exact Vx λy _=>(show w+(x-y+t)=x+w-y+t by abel)▸c _
 rw[ux]at e;let⟨x,_,e⟩:=nx o e;rw[ux]at e;let⟨y,_,e⟩:=nx G e;apply IE _ e;by_contra g;let l:=h.lr;rw[fy.1 g]at l;norm_num at l:∃z,#W*(6/5*a)<=HT W A z)
variable{V:F0<|q N}
abbrev bm h L M(O:∀x∈C,∀y∈D,∀d∈C,∀m∈D,EG B (#A/100)<|x+y-(d+m))v(F:∀x∈C,∀y∈D,∀d∈C,∀m∈D,∀z∈S,z-(x+y-(d+m))∈T)q f K(G:1<=2*2^r*a)(p:(#(B-D):R0)<=2*#B)Q(Z:#(D+V)<=2*#D)(J:#(C-D)<=2*#C)(n:#(C-D+D)<=2*#C):=(let⟨t,X,Y,i,o,P⟩:=Qf h L M O v F q f K G p;let l:(pP A C D t<|a*#A)⊆C-D:=YD;let⟨U,H,R⟩:=Qi f i o Q ((fc<|uu l<|Subset.refl D).t n) Z;⟨U,H,λW c g=>gG (t:=t) (C:=C) (D:=D) h i.lv o.lv c λw e=>(let j:=pP A C D t<|a*↑(#A);let s:=f;let u:=(fc l).t J;let E:=H.lv;let I:=g w e;by
 let f:=oh X<|fq j Y;let g:=wK U (r^4) f;let o:99/100<=f 0:=by simpa[f,oh,fq]using P
 let l(t):|g t-f t|<=1/100:=((let k:=r^4;show|wK U k f t-f t|<=k*(4*TF r)by induction k generalizing t with
  |zero=>simp[wK]|succ k n=>rw[show wK U (k+1) f t-f t=𝔼 y∈U,𝔼 i∈U,(wK U k f (t+(y-i))-f t)by simp[wK,Xx,Wx E],KY,qm,OM];exact(Aa ..).t<|vx E λy c=>(Aa ..).t<|vx E λi Z=>(Jb _ (f<|t+(y-i)) _).t<|aa (n _)<|R t y c i Z)).t (by let P:(500:R0)<=r:=Qh s;rw[TF];push_cast;field_simp;nlinarith);change 96/100<=f w;linarith only[o,(Xm<|l w).2,(Xm<|l 0).1,(Xm<|show let f:=wK U (r^4)<|oh X<|fq j Y
  |f w-f 0|<=1/100 by intro f;let g:=i.lv;apply Zf _ (bP:(0:R0)<#X*(2:R0)^(r^4));exact(SF I X Y j).t<|Yk<|ma s i u).1])⟩:∃U,Rc U V (r^20)/\∀W:F0<|ZM N,(n0 W)->(∀w∈W,FX U (r^4) w)->∃z,#W*(6/5*a)<=HT W A z)
end AO
namespace MH
variable{N:R}[eZ N]{B S U:F0<|q N}{x y t j:q N}{r k m n:R}{a b J:Q}{Y:Type}{I:F0 Y}
open BL Gg Hy AO
lemma Rm B(f:q N->O):∑z,(ik B z:O)*f z=∑z∈B,f z:=by simp[ik,apply_ite _,CW,Complex.ofReal_zero,ite_mul,OM,Mz,Om,univ_inter]
def coeff B(f:q N->Q)j:=∑z∈B,(f z:O)*Ph j z
def Xl(o:EG B J y)f(h:0<=a)(H:∀z,|f z|<=a)(i:∀z,|f (z+y)-f z|<=b)j:‖Ph j y-1‖*‖coeff B f j‖<=#B*b+2*J*a:=let g(z:q N):=(f z:O)*Ph j z;let d:∀z,‖g z‖<=a:=QA;let X:=Equiv.addRight y;let e:‖(∑z∈B,g (z+y))-∑z∈B,g z‖<=2*J*a:=(by
 rw[(by rw[<-Rm];exact(qU X<|λz=>(ik B z:O)*g z).s:(∑z∈B,g z)=∑z,(ik B<|z+y:O)*g (z+y)),<-Rm,<-ji];apply(vu ..).t;apply D _<|uO (by
  let H(z:q N):|ik B z-ik B (z+y)|=ik B z+ik B (z+y)-2*(ik B z*ik B (z+y)):=by unfold ik;split<;>split<;>norm_num
  let e:∑z,ik B (z+y)=#B:=(qU X<|ik B).t<|uk B;simp_rw[H];rw[ji,sS,e,uk,<-T];rw[EG,rK,BL.HT,dO]at o;exact Yk o:(∑z,|ik B z-ik B (z+y)|)<=_) h;rw[Zl];refine ft λz _=>?_;rw[<-sW,Nk,<-VC,cr,Jq];exact ll (d _) P);by rw[<-Nk,sW,OM];exact(Yn _ (∑z∈B,g (z+y)) _).t (aa (by
 rw[coeff,T,<-ji];apply(vu ..).t;let l(z:q N):‖Ph j y*((f z:O)*Ph j z)-g (z+y)‖<=b:=by rw[(by rw[pA];ring:Ph j y*((f z:O)*Ph j z)=(f z:O)*Ph j (z+y)),<-sW,Nk,pN,Yu,<-VC,cr,Jq,Zo];exact i _
 simpa using ft<|λz _=>l z) e)
def u U(j x:q N):=(conj (p U j)*Ph j x).re
def FO U(j x:q N):=1+u U j x/16
lemma oB U(j x:q N):|u U j x|<=1:=(Hx _).t<|by rw[Nk,Gj,pN,Yu];exact CL ..
lemma fN U(j x:q N):0<FO U j x/\FO U j x<=2:=by grind[FO,oB]
def Im(S:F0<|q N)J x:=∀j∈S,‖Ph j x-1‖<=J
structure SX(U B S:F0<|q N)(J:Q)(m:R)(f:q N->Q):Prop where
 iE:#S<=m
 pos:∀x,0<f x
 kt:∀x,|f x|<=(2:Q)^m
 X:∀y,Im S J y->∀z,|f (z+y)-f z|<=(4:Q)^m*J
 e:∑x∈B,f x<=(m+1:Q)*#B hH:(m:Q)/128<=𝔼 x∈U,VR (f x)
def ET{f:q N->Q}(h:SX U B S J m f)(o:(n0 U))(e:0<=J)(l:(2:Q)^k*(4*4^m*J)<=1)(d:EG B (#B*J) y)(w:Im S J y)(i:1/2<=‖p U j‖)(H:1<(2:Q)^k*‖Ph j y-1‖):SX U B (nI j S) J (m+1)<|λx=>f x*FO U j x:=by
 refine⟨(je ..).t<|XN h.iE,λx=>mul_pos (h.pos x) (fN U j x).1,λx=>by rw[aM,Yo (fN U j x).1,Ww];exact Yl (h.kt x) (fN U j x).2 (fN U j x).1.le P,?_,?_,?_⟩;intro z Z x;let a:=e;let b:=h.kt;let e:=fN U j<|x+z;have h:=Yl ((h.X z<|λ_ M=>Z _<|Yt M) x) ((Yo e.1).trans_le e.2) (Xb _) P;let X:=FO U j<|x+z;let H:=Yl (b x) ((show|X-FO U j x|<=J by
  let e:|u U j (x+z)-u U j x|<=J:=by unfold u;rw[<-Nx,<-Zb];apply(Hx _).t;rw[Nk,Gj,pA,<-mul_sub_one,Nk,pN,OM];exact(jo (nZ _)<|CL ..).t<|Z j<|Yr _ _
  grind[FO,Ph])) (Xb _) P;rw[<-aM] at h H;let g:=(kb ..).t<|aa h H;rw[(G:(f (x+z)-f x)*X+f x*(X-FO U j x)=f (x+z)*X-f x*FO U j x)] at g;apply g.t;rw[Ww];exact YA (uO (wW hN hN _:(2:Q)^m<=4^m) a)<|(P:(0:Q)<=4^m*J);push_cast;linarith only[h.e,(show ∑x∈B,f x*FO U j x<=(∑x∈B,f x)+#B by
   let Z:=∑x∈B,f x*u U j x;let h:Z<=#B:=by rw[(show Z=(conj _*coeff B f j).re by rw[coeff,T,Complex.re_sum];refine nN rfl λx _=>?_;unfold u;rw[<-Complex.re_ofReal_mul,Xu])];apply(Yb _).t<|(Hx _).t ?_;rw[Nk,Gj];exact(jo P<|CL ..).t<|let V:(2:Q)^m<=4^m:=wW hN hN _;D (D (Ze (nZ _) H.le)<|(by rw[Mu];exact ll (by apply(Xl d f P h.kt (h.X y w) j).t;linarith only[(ll V (P:0<=#B*J)),(P:(0:Q)<=#B*J*4^m)]) P:_<=2^k*(#B*(4*4^m*J))))<|by rw[Xu];exact mB P l
   simp[FO,Za,Yu,<-Vv,sS,<-xv];linarith[(L:(0:Q)<=#B)])];let g (x:q N):=ZR (h.pos x).ne' (fN U j x).1.ne';simp_rw[g,Yx,KY];linarith only[h.hH,(by apply D _<|Vx λx _=>(show u U j x/16-1/128<=VR (FO U j x) by let e:=oB U j x;apply D _<|Lw (by rw[Zv,Yo (hN:(0:Q)<16)];linarith);exact Yk<|(sj.2<|e.t<|Yb _));simp_rw[vQ,Xx,<-UK,Wx o];linarith only[(show 1/4<=𝔼 x∈U,u U j x by unfold u;rw[<-Complex.re_expect,<-jx,show(𝔼 x∈U,Ph j x)=p U j from rfl,Complex.conj_mul',<-kR,YC];nlinarith)]:1/128<=𝔼 x∈U,VR (FO U j x))]
def vo{f:Y->Q}d(H:∀i,0<f i)(h:0<a)(g:∑i∈I,f i<=#I*a):=(let e(i:Y):VR (f i)<=f i/a-1+VR a:=by let c:=rS<|div_pos (H i) h;grind[gV]
 by rw[Kv,vF P];apply(ft λi _=>e i).t;rw[sS,ji,<-xv,Fq,Fq,nK,nK];linarith[(vF h).2 g]:𝔼 i∈I,VR (f i)<=VR a)
def wt(m:R):Q:=((2:Q)^m)⁻¹
lemma wP m:0<wt m:=by rw[wt];simp
lemma WL m:wt m<=1:=iw<|OW L
def wa{m n}(h:m<=n):wt n<=wt m:=by unfold wt;exact XB
lemma et(g:500<=r)(i:Rc U B<|r^20):∃S:F0<|q N,#S<=r^21/\∀y,EG B (#B*wt (r^24)) y->Im S (wt<|r^24) y->FX U (r^4) y:=by
 by_contra z;let o:∀m≤r^21,∃S f,SX U B S _ m f:=λm M=>by induction m with
  |zero=>exact⟨_,_,(show SX U B ∅ (wt<|r^24) 0<|λ_=>1by constructor<;>simp[(wP _).le])⟩
  |succ m p=>let⟨S,f,h⟩:=p F;let e:¬∀y,EG B _ y->Im S _ y->FX U (r^4) y:=λl=>z ⟨S,h.iE.t F,l⟩;unfold FX at e;push Not at e;let⟨y,d,v,j,w,H⟩:=e;exact⟨_,_,ET h i.lv (wP _).le (by let W:=wG (hN:(1:Q)<=2) (let e:r^4<=r^21:=NW F XD;let c:r^22<=r^24:=NW F XD;jN:r^4+(2+2*m)<=r^24);rw[Xw,Xw,wU 2 2 m]at W;rw[wt,<-Mu,<-vQ,vO P];norm_num at W⊢;exact W) d v w H⟩
 let⟨S,f,h⟩:=o _ eF;let V:=(let a:=r^20;let b:=r^21;show(b:Q)/128<=b/512+9+a by apply(h.hH.t<|vo i.lv h.pos P (by exact((Zg (f:=f) i.sub<|λz _ _=>(h.pos z).le).t h.e).t<|(ll i.lr P).tq G:_<=#U*((b+1:Q)*2^a))).t;rw[ZR P P,YR];exact aa (by let h:=rS (P:(0:Q)<(b+1)/2^9);rw[gV P P,YR] at h;grind[Real.log_two_lt_d9])<|mB P<|YQ Real.log_two_lt_d9);push_cast at V;let c:(500:Q)<=r:=Qh g;exact YY V ((c.t<|XB:(500:Q)<=(r:Q)^20))<|uO c (P:(0:Q)<=r^20)
end MH
namespace Oc
variable{N:R}[eZ N]{B C S T:F0<|q N}{x y t j:q N}{r k m n:R}{a b u v:Q}
open BL Gg Hy AO MH
def U(S:F0<|q N)a:=l (Im S a) JZ
lemma mb:x∈U S a↔Im S a x:=by simp[U]
def zero(S:F0<|q N)(h:0<=a):0∈U S a:=mb.2 λ_ _=>YM h
def lv(S:F0<|q N)(h:0<=a):(n0<|U S a):=ZG _<|zero S h
abbrev neg H:=(mb.2 λj h=>by rw[Pg];exact mb.1 H j h:-x∈U S a)
abbrev add H c:=(mb.2 λj h=>let Z:=Ph j x;by rw[pA,(G:Z*Ph j y-1=Z*(Ph j y-1)+(Z-1))];apply(KX ..).t;rw[Nk,pN,OM,zm];exact aa (mb.1 H _ h)<|mb.1 c _ h:x+y∈U S (a+b))
abbrev sub h H:=(by rw[qD];exact add h<|neg H:x-y∈U S (a+b))
lemma mono(h:a<=b):U S a⊆U S b:=λ_ c=>mb.2 λj H=>(mb.1 c j H).t h
def Hw(h:S⊆T):U T a⊆U S a:=λ_ c=>mb.2 λj H=>mb.1 c j<|h H
def cV m(u:Q):Ki<|2^(m+4):=⟨⌊(u+1)*2^(m+2)⌋₊%2^(m+4),F⟩
def ID(h:|u|<=1)m:((cV m u).1:Q)<=(u+1)*2^(m+2)/\(u+1)*2^(m+2)<((cV m u).1:Q)+1:=by let⟨e,H⟩:=Xm h;let g:0<=u+1:=XL;simp[cV,Nat.mod_eq_of_lt (by rw[Nat.floor_lt XB,Xw,Xw];grind[uO H (L:(0:Q)<=2^m),(L:(0:Q)<2^m)]:⌊(u+1)*2^(m+2)⌋₊<2^(m+4))];exact⟨QN XB,Nz _⟩
lemma mS(H:|u|<=1)(V:|v|<=1)(h:cV m u=cV m v):|u-v|<=wt m/2:=by let⟨a,b⟩:=ID H m;let⟨c,d⟩:=ID V m;rw[h,Xw (2:Q)]at a b;rw[Xw (2:Q)]at c d;rw[wt,<-QX,div_div,vf L,<-Yo (L:0<(2:Q)^m*2),<-aM,aL];constructor<;>linarith
def gd(S:F0<|q N)m(x:q N):S->Ki (2^(m+4))×Ki (2^(m+4)):=λj=>(cV m (Ph j x).re,cV m (Ph j x).im)
def vm(S:F0<|q N)m:N<=#(U S<|wt m)*2^((m+4)*2*#S):=by let e:=fB (f:=gd S m) JZ #(U S<|wt m) (λb g=>by obtain⟨y,_,rfl⟩:=QJ g;exact Fo (λz=>z-y) (λz Z=>mb.2 λj c=>let e:=Prod.mk.inj<|kr ((W Z).2) ⟨j,c⟩;let H(z:q N):|(Ph j z).re|<=1:=(Hx _).tq L;let i(z:q N):|(Ph j z).im|<=1:=(Ox _).tq L;by rw[(λj x y=>(by rw[<-OM ‖Ph j (x-y)-1‖,<-pN j y,<-Nk,Zb,Yu,<-pA,add_sub_cancel]:‖Ph j (x-y)-1‖=_))];apply(Jx _).t;exact(aa (mS (H _) (H _) e.1)<|mS (i _) (i _) e.2).tq G) L);rw[Yv,ZMod.card]at e;apply e.t;apply NU;apply(QU _).t;rw[yF,Zy,yf,Xy,wU 2<|(m+4)*2,wU 2<|m+4,pow_two]
lemma bg(h:wt m<=a)(H:#S<=n)(M:m<=k):N<=#(U S a)*2^((k+4)*2*n):=(vm S m).t<|NB (w<|mono h) XB
structure rg(S B:F0<|q N)(r m:R):Prop where
 lower:U S (wt m)⊆B
 Ur:B⊆U S (2*wt m)
 f:∀x∈B,-x∈B
 X:(#(B+U S (wt<|m+r^28)):Q)<=#B*(1+wt (r^24))
def ee(w:500<=r)(M:m<=r^40)(G:#S<=r^30):∃B,rg S B r m:=by
 let d:=wt<|m+r^28;let t(i:R):=wt m+i*d;let f(i:R):=(#(U S<|t i):Q);let n:=2^(r^28);have g:t 0=wt m:=by simp[t]
 have o:(n:Q)*d=wt m:=by unfold n d wt;push_cast;rw[Xw];field_simp
 have l:f n<f 0*(1+wt (r^24))^n:=by rw[(by unfold f;rw[g]:f 0=(#(U S<|wt m):Q))];apply((by unfold f;exact_mod_cast(QU _).tq hN:f n<=(N:Q)).t<|show(N:Q)<=#(U S<|wt m)*(2:Q)^((m+4)*2*#S)by exact_mod_cast vm S m).tl;exact MD (by
   let h:(2:Q)<=(1+wt (r^24))^(2^(r^24)):=by let e:=one_add_mul_le_pow (show-2<=wt (r^24)by linarith[wP<|r^24])<|2^(r^24);unfold wt at e⊢;push_cast at e;rw[GZ P]at e;linarith
   calc _<(2:Q)^((m+4)*2*(#S)+1):=pZ hN F
    _<=_:=by apply D _<|wG (Zd (wP _).le) (show 2^(r^24)*((m+4)*2*(#S)+1)<=2^(r^28)by
     let h:r^24+(3+r*70)<=r^28:=by nlinarith only[w,(lx F XD:r<=r^24),(NW F XD:r^25<=r^28),nA (r^24) w]
     apply D _<|NW (XD:0<2) h;rw[Xw,Xw,wU 2 r];exact XZ<|(by let g:4<=r^40:=(F:4<=r).t<|lx F XD;nlinarith only[(Nat.one_le_pow _ _ F:1<=r^70),(NB (F:m+4<=2*r^40) G)]:(m+4)*2*(#S)+1<=8*r^70).t<|NU 8<|ZQ Yw.le);rw[wU];exact wW hN h _)<|by exact_mod_cast(lv S (wP m).le).card_pos
 let⟨i,p,h⟩:∃i<n,f (i+1)<=f i*(1+wt (r^24)):=(by
  by_contra! h;let e:∀i≤n,f 0*(1+wt (r^24))^i<=f i:=λi p=>by induction i with
   |zero=>simp|succ i A=>rw[Ww,<-Mu];exact(uO (A F)<|Yk<|wP<|r^24).t (h i p).le
  exact E);have e:0<d:=wP _;refine⟨U S<|t i,mono<|Zd P,mono<|by unfold t;exact YA o<|(uO (show(i:Q)<=n by exact Qh p.le) e.le),λ_ c=>neg c,?_⟩;apply D _ h;exact IW.2<|fc λz q=>by obtain⟨x,c,y,Z,rfl⟩:=CF.1 q;rw[(by unfold t;push_cast;ring:t (i+1)=t i+d)];exact add c Z
def rV r m:=wt<|m+r^28
def o(S:F0<|q N)r m:=U S<|rV r m/16
def Oe(S B:F0<|q N)r m:=B+U S (rV r m)
namespace rg
def Nd(f:rg S B r n)(H:500<=r)(h:m+r^30<=n)(c:T⊆S):B⊆o T r m:=λ_ e=>Hw c<|mono (let w:r^28+5<=r^30:=by let e:1<=r^28:=Nat.one_le_pow _ _ F;nlinarith[nA (r^28) H]
 (ll (wa (F:m+r^28+5<=n)) P).t<|by unfold rV wt;exact Iq G)<|f.Ur e
lemma nonempty(h:rg S B r m):(n0 B):=ZG _<|h.lower<|zero _ (wP _).le
def EL(c:rg S B r m):B⊆Oe S B r m:=λ_ h=>CF.2 ⟨_,h,_,zero S (wP _).le,dz _⟩
lemma g(h:rg S B r m):#(Oe S B r m)<=2*#B:=by let e:=h.X.t<|ll (by linarith[WL<|r^24]:(1:Q)+wt (r^24)<=2) L;rw[MO _ 2]at e;exact Qh e
abbrev e(H:rg S B r m)h:=(eY H.EL (λz Z=>CF.2 ⟨_,Z,_,h,rfl⟩)<|H.X.tq G:EG B (#B*wt (r^24)) y)
end rg
lemma rP r m:0<rV r m:=wP _
abbrev tY(h:x∈o S r m):=mono (Yk<|rP r m:rV r m/16<=rV r m) h
abbrev Ty(h:x∈o S r m):=let Z:=rV r m;mono (Yk<|rP r m:Z/16+Z/16<=Z)<|add h h
def tF(c:x∈o S r m)(e:y∈o S r m)(h:j∈o S r m)(H:t∈o S r m):x+y-(j+t)∈U S (rV r m/2):=mono (Yk<|rP r m)<|sub (add c e)<|add h H
lemma uM(g:rg S B r m)(H:C⊆o S r m):#(B+C)<=2*#B/\#(B-C)<=2*#B/\#(B-C+C)<=2*#B:=let Z:=rV r m;⟨D (w<|uu (Subset.refl _)<|λ_ h=>tY<|H h) g.g,D (w<|by intro x h;obtain⟨a,e,b,g,rfl⟩:=Ib.1 h;exact CF.2 ⟨_,e,_,neg<|tY<|H g,E⟩) g.g,D (w<|by intro x h;obtain⟨_,V,c,f,rfl⟩:=CF.1 h;obtain⟨a,e,b,g,rfl⟩:=Ib.1 V;exact CF.2 ⟨_,e,_,(mono (by linarith[rP r m]:Z/16+Z/16<=Z)<|sub (H f)<|H g),by abel⟩) g.g⟩
end Oc
namespace uI
variable{N:R}[eZ N]{A B C D S T U:F0<|q N}{x y t:q N}{r m n:R}{a b I:Q}
open BL Gg Hy AO MH Oc
def uT(B A:F0<|q N)t:={x∈B|x+t∈A}
lemma cz A B(x:q N):(#(uT B A x):Q)=HT B A x:=(k ..).s
omit [eZ N] in
lemma ue(H:hF (A:SZ<|q N)) B t:hF (uT B A t:SZ<|q N):=λx c y f z Z h=>va<|H (W c).2 (W f).2 (W Z).2<|by grind[Ka]
def X(A:F0<|q N):=l (λx:q N=>x+x∈A) JZ
lemma Mh:x∈X A↔x+x∈A:=by simp[X]
def dQ(H:OH N):Function.Bijective<|λx:q N=>x+x:=by
 let c:=by simpa using(ZMod.isUnit_iff_coprime 2 N).2<|Nat.coprime_two_left.2 H
 exact Function.Injective.bijective_of_finite<|λ_ _ h=>c.mul_right_inj.1<|by simpa[jw]using h
lemma Y(H:OH N)(A:F0<|q N):#(X A)=#A:=card_bij _ (λ_ c=>Mh.1 c) (λ_ _ _ _ h=>(dQ H).1 h) λy e=>let⟨x,h⟩:=(dQ H).2 y;by change x+x=y at h;exact⟨x,Mh.2 E,h⟩
def He(h:OH N)(e:EG B I<|x+x):EG (X B) I x:=by rwa[EG,rK,<-cz,(by ext z;simp[uT,FN,Mh,show z+x+(z+x)=z+z+(x+x)by abel]:uT (X B) (X B) x=X (uT B B<|x+x)),Y h,Y h,cz]
def de A B(t:q N):=𝔼 x∈B,ik A (x+t)
lemma dM A B(t:q N):de A B t*#B=HT B A t:=by by_cases h:(n0 B);rw[i,de,Kv,vM _ P];simp[fy.1 h,de,i]
def MK(e:rg S B r m)(h:A⊆B)(H:a*#B<=(#A:Q))c(f:C⊆o S r m):=(by unfold de;rw[ux];apply Rx c;intro x g;rw[vg e.nonempty];simp_rw[zm x];rw[<-i];linarith[(Ea (e.e<|tY<|f g) h),H]:a-wt (r^24)<=𝔼 z∈B,de A C z)
lemma pos(h:1<=(2:Q)^r*a):0<a:=xg (Xt zT h) L
lemma EP(c:500<=r)(h:1<=(2:Q)^r*a):wt (r^24)<=a/1000:=by apply(wa (let H:r^2<=r^24:=NW F L;jN:r+10<=r^24)).t;rw[wt,Xw];field_simp;linarith[h,pos h]
def exponent(h:500<=r):4*r+(r^40+4)*2*r^30<=r^100:=by nlinarith[(lx F L:r<=r^70),(NW F L:r^71<=r^100),nA (r^30)<|(F:4<=r).t XB,nA (r^70) h]
lemma Df(h:1<=(2:Q)^r*a)(H:98/100*a<=b):1<=2*2^r*b:=YA h<|ll H (L:(0:Q)<=2^r)
def oM(H:1<=(2:Q)^r*a)(h:98/100*a<=de A B t)(c:rg S B r m):(#(Oe S B r m):Q)<=8*2^r*#(uT B A t):=by rw[cz,<-dM];linarith only[(Qh c.g:(#(Oe S B r m):Q)<=2*#B),uO (Df H h) (P:(0:Q)<=#B),(L:(0:Q)<=#B)]
section
variable{E V:F0<|q N}
def rZ(H:500<=r)(o:OH N)(g:1<=(2:Q)^r*a)(K:hF (A:SZ<|q N))(h:98/100*a<=de A B t)(J:98/100*a<=de A E t)(P:(2:Q)^(4*r)<=#B)(k:rg S B r<|m+r^30)(l:rg S E r<|m+2*r^30)(i:rg S C r<|m+3*r^30)(f:rg S D r<|m+4*r^30)(v:rg S V r<|m+5*r^30):=by let R:=Subset.refl S;let p:=f.Nd H (m:=m+r^30) XO R;let u:=i.Nd H (m:=m+2*r^30) XO R;let F:=f.Nd H (m:=m+2*r^30) XO R;let c:(#B:Q)*wt (r^24)<=#(X<|uT B A t)/100:=(by rw[Y o,cz,<-dM];grind[uO (by linarith[pos g,EP H g,h]:wt (r^24)<=de A B t/100) (ZS:0<=(#B:Q))]);let e:=uM i<|f.Nd H (m:=m+3*r^30) XO R;exact bm (by let f:de A B t*#B=(#(uT B A t):Q):=(dM ..).t (cz ..).s;constructor;exact λ_ H=>Mh.2 (W<|Mh.1 H).1;intro x H;apply Mh.2;rw[<-neg_add];exact k.f _<|Mh.1 H;exact YA (pos g) h;rwa[Y o,Y o];rw[Y o,<-f];let i:=P;let P:(400:Q)<=(2:Q)^(r*2):=Lt hN<|wG (hN:(1:Q)<=2) (XO:10<=r*2);rw[(XO:4*r=r*2+r*2),Xw,wU] at i;rw[wU] at P;apply Lt _<|ll i (qg<|de A B t)|>.trans_eq JR;nlinarith only[uO (wW hN (Df g h) 2) (bP:0<=((2:Q)^r)^2),P]) i.nonempty f.nonempty (λ_ M _ O _ G _ L=>let d:=i.Nd H (m:=m+r^30) XO R;let Z:=rV r<|m+r^30;let V:=tF (d M) (p O) (d G)<|p L;He o<|(k.e<|mono (XL:Z/2+Z/2<=Z)<|Oc.add V V).mono c) (by exact λz Z=>⟨(let b:=Z;vi.2<|let e (y:q N)(c:y∈X (uT B A t))(Z:z-y∈X (uT B A t)):y+y=z:=va<|K (W<|Mh.1 c).2 (W b).2 (W<|Mh.1 Z).2 (by abel);λy c z Z=>(dQ o).1<|(e y (W c).1 (W c).2).t (e z (W Z).1 (W Z).2).s),He o<|(k.e<|Ty<|(l.Nd H (m:=m+r^30) XO R) QG).mono c⟩) (λ_ M _ O _ G _ L _ Z=>let d:=m+2*r^30;CF.2 ⟨_,((W Z).1),_,Oc.neg<|mono (Yk<|rP r d)<|tF (u M) (F O) (u G)<|F L,(qD ..).s⟩) (l.nonempty.mono l.EL) H (oM g J l) (Df g h) (let h:=w (by intro x f;obtain⟨z,Z,y,g,rfl⟩:=Ib.1 f;exact Mh.2<|CF.2 ⟨_,Mh.1 Z,_,Oc.neg<|Ty<|p g,by abel⟩:X B-D⊆_);by rw[Y o] at h⊢;exact_mod_cast h.t k.g) v.nonempty (uM f<|v.Nd H (m:=m+4*r^30) XO R).1 e.2.1 e.2.2
end
def GI(S:F0<|q N)r m a:=∃(T B A:F0<|q N)(n:R),#T<=#S+r^21/\n<=m+6*r^30/\rg T B r n/\A⊆B/\hF (A:SZ<|q N)/\101/100*a*#B<=(#A:Q)
def gO e(c:#T<=#S+r^21)(H:n<=m+6*r^30)f(h:101/100*a*#B<=HT B A t):=show GI S r m a from⟨_,_,uT B A t,_,c,H,e,YD,ue f ..,h.tq (cz A B t).s⟩
def iK(h:500<=r)(Z:OH N)(X:2^(r^100)<=N)(u:#S+r^21<=r^30)(Q:m+6*r^30<=r^40)(o:rg S U r m)(g:hF (A:SZ<|ZM N))(e:A⊆U)(l:1<=(2:R0)^r*a)(O:a*#U<=(#A:R0)):GI S r m a:=by let c(i:N0)(P:i<=5):∃B,rg S B r<|m+i*r^30:=ee h ((Nj (Zj<|P.t (XD:5<=6)) _).t Q) XO;let⟨B,p⟩:=c 1 XD;rw[OM]at p;let⟨E,f⟩:=c 2 XD;rcases(let d:=de A B;let j:=de A E;let n:=EP h l;show(∃z,101/100*a<=d z)\/(∃z,101/100*a<=j z)\/∃z,98/100*a<=d z/\98/100*a<=j z by let⟨z,_,Z⟩:=nx o.nonempty (show 2*(a-(wt<|r^24))<=𝔼 z∈U,(d z+j z)by rw[Yx,jw];exact aa (MK o e O p.nonempty<|p.Nd h eF<|Subset.refl _)<|MK o e O f.nonempty<|f.Nd h XO<|Subset.refl _);grind)with⟨x,H⟩|⟨x,H⟩|⟨x,H,G⟩;exact gO p XO XO g<|(uO H bP).tq<|dM ..;exact gO f XO XO g<|(uO H bP).tq<|dM ..;let⟨C,F⟩:=c 3 XD;let⟨D,J⟩:=c 4 XD;let⟨V,L⟩:=c 5 XD;let⟨Y,v,q⟩:=rZ h Z l g H G ((by let h:=(NW (XD:0<2)<|exponent h).t<|X.t<|(bg ZS (XO:#S<=r^30) (XO:(m+r^30)<=r^40)).t<|Zj<|fc p.lower;rw[Xw] at h;exact_mod_cast Xh h bP)) p f F J L;let b:=m+5*r^30;let d:b+r^30<=r^40:=XO;let⟨T,W,k,M,w⟩:∃T W,#T<=#S+r^21/\rg T W r (b+r^30)/\∀x∈W,FX Y (r^4) x:=(let⟨R,f,i⟩:=et h v;have H:=(cu S R).t<|Nj f _;let⟨W,q⟩:=ee h d<|H.t u;⟨_,_,H,q,λx e=>i x (L.e<|tY<|q.Nd h eF (iB (s₁:=S) (s₂:=R)) e)<|mb.1<|mono (wa<|by let v:r^24<=r^28:=NW XO XD;omega)<|tY<|q.Nd h eF (jh (s₁:=S) (s₂:=R)) e⟩);let⟨z,K⟩:=q W M.nonempty w;refine gO M k XO (let d:=Z;let j:=ue g B x;λx e y f z Z h=>(dQ d).1<|j (Mh.1 e) (Mh.1 f) (Mh.1 Z)<|by rw[Ka,h]) (t:=z) ?_;exact(MO _ (#W:R0))▸(ll (YA H<|pos l) bP).t K
end uI
namespace Vn
variable{N:R}[eZ N]{A:F0<|q N}{r n:R}
open BL Gg Hy AO MH Oc uI
def St(N r i:R)[eZ N]:=∃(S B A:F0<|q N)(m:R),#S<=i*r^21/\m<=i*(6*r^30)/\rg S B r m/\A⊆B/\hF (A:SZ<|q N)/\(101/100:Q)^i*wt r*#B<=#A
def zu(H:500<=r)(O:OH N)(a:2^(r^100)<=N)h:=(λi j=>by induction i with
 |zero=>exact h
 |succ i s=>let⟨S,J,A,m,c,M,p,e,o,g⟩:=s F;let⟨V,Z⟩:i*r^21+r^21<=r^30/\i*(6*r^30)+6*r^30<=r^40:=(let e:r^33<=r^40:=NW F B;⟨YY (NW F B:r^23<=r^30) (nA (r^21) j)<|nA (r^22) (F:100<=r),YY e (nA (r^30) j)<|nA (r^31) (jN:600<=r^2)⟩);let⟨T,W,Y,n,L,d,w,f,q,l⟩:=iK H O a F F p o e (by rw[Xu,wt,GZ P,Yu];exact OW hN) g;exact⟨T,W,Y,n,L.t<|by rw[aU i];exact NZ c _,d.t<|by rw[aU i];exact NZ M _,w,f,q,D (Iq<|G) l⟩:∀i≤100*r,St N r i)
def yc g o c f:=show 2^r*#A<N by
 by_contra! h;let⟨S,B,Y,m,_,_,d,i,_,H⟩:=zu g o c (let e(a:Q):U (∅:F0<|q N) a=JZ:=by ext x;simp[Oc.mb,MH.Im]
  ⟨∅,JZ,A,0,L,L,⟨Gv _,by rw[e],L,D (IW.2<|w<|Gv _)<|jf P<|Zd (wP _).le⟩,Gv _,f,by rw[Yv,ZMod.card,wZ,OM,wt,inv_mul_le_iff₀ P];exact Qh h⟩) (100*r) eF;let e:(101/100:Q)^(100*r)*wt r<=1:=by let l:=d.nonempty;apply Xh _ (P:(0:Q)<#B);rw[OM];exact H.t<|by exact_mod_cast w i
 rw[wt,<-vQ,vO P,wU]at e;exact e.not_gt<|XB
def iU G(M:2^(r^100)<=n){R}(L:R⊆fC n)(w:hF (R:SZ N0)):=(by
 let f(x:N0):=(x:q<|2*n+1);let l(x:N0)(H:x∈R):=XM<|L H;let o(x:N0)(H:x∈R):(f x).val=x:=ZMod.val_natCast_of_lt<|Zz<|l x H;let e:#(K f R)=#R:=Vr.2 λx H y g h=>by rw[<-o x H,<-o y g,h]
 rw[<-e];apply yc G ZS F;intro x H y g z Z h;obtain⟨a,i,rfl⟩:=QJ H;obtain⟨b,d,rfl⟩:=QJ g;obtain⟨c,e,rfl⟩:=QJ Z;let V:=JA ZMod.val (show f (a+c)=f (b+b)by simpa[f]using h);have:=l a i;have:=l b d;have:=l c e;rw[ZMod.val_natCast_of_lt F,ZMod.val_natCast_of_lt F]at V;exact JA f<|w i d e V:2^r*#R<_)
end Vn
end Cr
namespace Dv
variable{G:Type*}[AK G][DE G]{P:N O}{c x:O}{n:R}
namespace Si
open Rn
variable{B:N U}{p:O}{s:R}{u v:U}
def sP(c:O)(u:U):MC:=Mt.tn (χ u) c
def h P c u:=ig (sP c u) P
def ba P c n s:={u∈(K (λz=>db<|(z.2-c)/(z.1-c))<|P×ˢ P)|n<=s*HT P (sP c u)}
lemma lG c u:UN<|sP c u:=Rn.norm u
lemma change c p u:At (sP c u) p-c=χ u*(p-c):=by rw[sP,Mt.tn,At];ring
def Tt P c u v:#(h P c u∩h P c v)=HT P (sP c<|u-v):=by
 let e(z:U):comp (sP c<|-v) (sP c z)=sP c (z-v):=Ix (by simp[comp,sP,Mt.tn,MO])<|by simp[comp,sP,Mt.tn];ring
 rw[h,h,<-iI<|lG c<|-v,<-iC,<-iC,e,e,yu,(by rw[ig,show At (sP c 0)=id by funext z;simp[At,sP,Mt.tn],UB]:ig (sP c 0) P=_)];rfl
abbrev t{x:O}(h:‖x‖=1):=by simpa[h,CW,OM]using(by
 by_cases h:x=0;simp[h];rw[db,dif_neg h];change(‖x‖:O)*(x/(‖x‖:O))=x;let e:(‖x‖:O)≠0:=by simp[h]
 field_simp:(‖x‖:O)*χ (db x)=x)
def z(f:0<n)g:=(⟨λh=>(W h).2,λh=>QH<|ZJ (let⟨x,X⟩:=XE<|NY<|f.te (let a:2*s<=n:=g;show n<=2*s*#{x∈(e0 P c)|At (sP c u) x∈P}by rw[Hq<|lG ..]at h;linarith[NU s<|(w (E:l (λx=>At (sP c u) x∈P) P⊆nI c {x∈(e0 P c)|At (sP c u) x∈P})).t<|je ..]);let⟨X,M⟩:=W X;let⟨d,X⟩:=Ys.1 X;QK ⟨(x,At (sP c u) x),E,Rn.inj<|by rw[change,vh _ E,t L]⟩) h⟩:u∈ba P c n s↔n<=s*HT P (sP c u))
def Y(H:Pp P)(h:x≠c)(i:∀u∈B,At (sP c u) x∈P):Wf B:=by
  constructor
  · intro u j v V w W e;let M(r s:U):At (sP c r) x-At (sP c s) x=(χ r-χ s)*(x-c):=by grind[change c x r,change c x s]
    let K:=χ w-χ v;let f:=H _ (i _ V) _ (i _ j) _ (i _ W) (by rw[M,M,Nk,Nk,(by exact YM<|JA (λz:O=>‖z‖)<|show χ w*(χ u-χ v)=-χ v*K by linear_combination(by rw[<-Rn.add,<-Rn.add,e]:χ u*χ w=χ v*χ v):‖χ u-χ v‖=_)]);grind[qZ,Rn.inj]
  intro y;apply Ew _;intro u j v V;let f:=JA χ<|(ZB j).t (ZB V).s;rw[Rn.add,Rn.add,<-sq,<-sq]at f;rcases qQ.1 f with e|e;exact Or.inl<|Rn.inj e;exact Or.inr<|Rn.inj<|e.t (Circle.coe_neg v.toMul).s
end Si
end Dv
open Cr.Ns
namespace Cr
namespace Ns
open Sw.Circle
variable{P A:N O}{D:N Q}{n t C r s T h R:N0}{u:Lb}{z:O}{f:MC}{W:N0}{F:N MC}{v:Type*}{I:N v}{U:v->N O}
section
open Dv.Rn
variable{c:O}
def wt C n:=8*mC C n
structure AC(P:N O)(n s W:N0):Prop where
 e:#(sH P n s)<=W
 j:∀c:O,#(Si.ba P c n s)<=W
def Al(F:N MC):=(∀f∈F,∀g∈F,f.1=g.1)\/∃c:O,∀f∈F,∀g∈F,At f c=At g c
def RP p d(k:AC P n s W)(q:Al F)(O:∀f∈F,UN f)(o:f∈F):=show#{g∈F|n<=s*#(ig f P∩ig g P)}<=W by
 rw[<-Dj _<|oj (O _ o).nv];rcases q with h|⟨c,h⟩;let S:#(K SF _)<=W:=Xd.trans k.e;apply Lt _ S;apply w;intro x j;obtain⟨g,G,rfl⟩:=QJ j;exact(let r:=comp (nv f) g;let e:SF r.2=r:=Ix (show r.1=1 by simp[r,comp,nv,<-(h _ o _<|ZA G),(O _ o).ne]).s rfl;QK ⟨_,(Mm p).2<|by rw[e,qh E];exact E,e⟩);let S:#(K (Si.sP c) _)<=W:=Xd.trans<|k.j c;refine(w ?_).t S;intro x j;apply ZK j;intro g G;let G:=Qk G;exact let a:=O _ o;let m:=comp (nv f) g;let o:At m c=c:=by rw[(rfl:m=comp (nv f) g),Ac,<-(h _ o _ G.1),uN a]
  let e:Si.sP c (db m.1)=m:=by rw[Si.sP,Si.t<|a.nv.comp<|O _ G.1];refine Ix rfl ?_;change c-m.1*c=m.2;rw[At]at o;linear_combination-o
  QK ⟨_,(Si.z p d).2<|by rw[e,qh a];exact G.2,e⟩
end
def y C n R:=64*Cs.pr C*R^4*(lg n)^2
def Gy(d:Sy I U D n C){j}(Z:Sy I j D n C)(k:(n0 I))(L:#I<=n^3)(S:#(b0 I U)<=T*n)(Q:∀i∈I,n<=R*#(j i∩U i))c(q:R<n):=let Y:=b0 I j;(let V:=b0 I U;let J(i)(o:i∈I):U i⊆V:=E;let l:=(n-1)/R+1;let o(i)(p:i∈I):l<=#(j i∩V):=Lt ((Qv c).2<|by rw[MO];have:=Q i p;omega)<|w<|inter_subset_inter (Subset.refl<|j i)<|J i p;let K:=d.ma.t<|XZ<|let⟨i,k⟩:=k;(d.iE i k).s.le.trans<|w<|J i k;NN (by calc _<=#Y*(R*l)^4:=XZ<|ZQ<|by rw[MO];have:=(Qv c).1<|show(n-1)/R<l from ju _;omega
 _=R^4*(#Y*l^4):=G
 _<=_:=XZ<|ur rfl K Z.cQ o<|XN<|jv XO c
 _<=_:=XZ<|NB (XZ<|ZQ S)<|ZQ<|Lt (XN<|YN (XO:#V<=2*#V))<|LQ (Uo d L)<|c.t q
 _=_:=by rw[y];ring)<|Qw (c.t q) 4:#Y<=y C n R*T^5*n)
def Py C n T:=(Dx C+1)*(lg n)^3*T^2*wt C n
def ag(Q:AC P n (wt C n) W)(J:Dt P D n C)Z(w:2*wt C n<=n)(j:Al F)(K:∀f∈F,UN f)V(S:#(b0 F<|λf=>ig f P)<=T*n):=show#F<=Py C n T*W by rcases F.eN with c|c;simp[c];let M:=iS J K;let⟨l,k,d,p,h⟩:=cn M Z c<|Uo M V;exact le_of_pow_le_pow_left₀ (B:8≠0) (zl _)<|let a:=l;let e:=(by rcases j with j|⟨c,j⟩;exact Or.inl<|λ_ o _ O=>j _ (k o) _<|k O;exact Or.inr ⟨c,λ_ o _ O=>j _ (k o) _<|k O⟩:Al l);let i:∀f∈a,UN f:=λf q=>K f<|k q;let q:#a<=wt C n*W:=(by let k(f)(l:f∈a):ig f P⊆(b0 a<|λf=>ig f P):=λz K=>Xk ⟨f,l,K⟩;let o:=pC (X:=λf=>ig f P) (F:=a) (r:=1) XO p (λf l=>by rw[ic<|i f l,J.iE]) (λf l=>by rw[OM,Uq.2<|k f l,ic<|i f l,J.iE]);rw[(G:2*(1^2*(4*mC C n))=8*mC C n)]at o;let⟨f,d,M⟩:=Sw.RW d o;exact M.t<|XZ<|RP XO w Q e i d);let⟨g,d⟩:=c;NN (Lt (Lt (Lt h<|NB (NB (NB ((Nc _).t<|YW B:Dx C<=(Dx C+1)^8)<|NW (lP n) (B:17<=24))<|ZQ S)<|ZQ q)<|by rw[uw T n];exact Zj<|XZ<|Zj<|NW (by let L:=(fc<|λz Y=>Xk ⟨g,d,Y⟩).t S;rw[ic<|K _ d,J.iE] at L;exact Nat.pos_of_mul_pos_right<|(XO:0<n).te L) (B:15<=16))<|Iq<|(by unfold Py;ring:(Dx C+1)^8*(lg n)^24*(T^16*n^15)*(wt C n*W)^8=_))<|Qw (XO:0<n) 15
section
open Dv.Rn
variable{c w:O}
def vN(p:Dt P D n C){u:v->MC}(o:∀i∈I,UN<|u i):=(by refine⟨λi d=>(ic (o i d) P).t p.iE,?_,p.ma⟩;intro i d x O y S;apply ZK O;intro a G;apply ZK S;intro b j;rw[pR E];exact p.cQ _ G _ j:Sy I _ D n C)
def rE(p:Dt P D n C)S(o:∀f∈F,n<=R*HT P f)O G:=show _<=y C n R*n from Lt (Fp p p S o O G)<|by rw[y];exact(NI _ (B:0<64)).t<|Iq JR
def tf(p:Dt P D n C)d(O:∀f∈F,n<=R*HT P f)(S:R<n):=fw p p.iE d<|λf G=>Ez<|by rw[Yu];exact S.te<|O f G
lemma Cu(p:Dt P D n C)(O:∀f∈F,UN f)(J:∀f∈F,n<=R*HT P f)(K:0<R)(k:R<n)(j:(n0 F))(q:Mt.rH P n R<|Mt.tn w c):#(b0 (i0 (CJ w c) F)<|λf=>ig f P)<=(y C n R)^31*n:=let Y:=λf=>ig f<|ig (Mt.tn w c) P;let M:Sy F Y D n C:=by simp_rw[Y,<-iC];exact vN p<|λf o=>(O f o).comp q.1
 let Z:=tf p O J k;(fc λx L=>by grind[Xj L]).t<|(Gy M (vN p<|λ_ _=>q.1:Sy F (λf=>ig (CJ w c f) P) D n C) j Z (Gy (iS p O) M j Z (rE p O J K k) (λf o=>by rw[iI E];exact q.2) K k) (λf o=>(nj P w c q.1 f).s▸J f o) K k).tq G
abbrev al(j:AC P n (wt C n) W)(p:Dt P D n C)k q(d:Al F)O S G(o:R<n):=ag j p k q d O (tf p O S o)<|rE p O S G o
def pM C n W:=let Z:=y C n<|wt C n;(Py C n (Z^31)*W+1)*(Py C n Z*W)
lemma wP C n:0<wt C n:=NX (B:0<8)<|mP C n
def ru(q:AC P n (wt C n) W)(p:Dt P D n C)(L:2*wt C n<=n):DD P n C<|pM C n W:=by
 intro F j S;let G:=wP C n;let k:wt C n<n:=XO;by_cases d:∀f∈F,f.1=1;exact(al q p XO L (Or.inl E) j S G k).t<|NI _ XO;push Not at d;let⟨g,J,M⟩:=d;let V:=g.2/(1-g.1);let⟨c,Y⟩:∃c,g=tn g.1 c:=(by refine⟨V,Ix rfl ?_⟩;change g.2=V-g.1*V;rw[<-one_sub_mul,vC _ E]);let B:=K (CJ g.1 c) F;let o(x)(Z:x∈B):x.1=g.1:=by apply ZK Z;intro f O;rfl
 let d:=ag q p XO L (Or.inl E:Al B) (by grind[UN]) (Xd.trans<|tf p j S k)<|Cu p j S G k E (by grind[Mt.rH,wt]);exact Lt (cB (CJ g.1 c) (λf O=>QF _ O)<|λx _=>al q p XO L (let w:=g.1;Or.inr ⟨c,λf O g S=>let o:=JA UP<|(Qk O).2.t (Qk S).2.s;by change At f c-w*At f c=At g c-w*At g c at o;grind[one_sub_mul,uE]⟩) (λf O=>j _<|ZA O) (λf O=>S _<|ZA O) G k)<|Zj<|d.t<|Nc _
variable{G:Type*}[AK G][DE G]
def Ke(p:Pp P)(h:∀t∈A,z+t∈P):Wf A:=⟨λa o b d c O e=>zf<|p _ (h _ d) _ E _ (h _ O)<|by rw[AX,AX,Nv c,(E:a-b=b-c)],λy=>(vi.2 λx j a o=>by grind[Qk j,Qk o]).t L⟩
end
def bs C:=ch C*(16*Cs.pr C)^15+1
def Tj C n W r:=bs C*(lg n)^11*W*r^2
open Dv.Rn
variable{G:Type*}[AK G][DE G]
def tV(p:#P=n)C:n<=wt C n*HT P (SF 0):=by rw[Hq L];simpa[p]using(NI _<|wP C n)
end Ns
open Sw.Circle
variable{n i m C r a h:R}{f g:MC}{W:R}
namespace Hr
variable{a:Q}
def pB C n(hw:0<W):Ns.pM C n W<=Ns.pM C n 1*W^2:=by unfold Ns.pM;exact D (v<|Nj hw _)<|Iq G
def Ml(f:R->R):=∃d:R,∀ᶠ n in QT,f n<=(lg n)^d
namespace Ml
variable{f g:R->R}
lemma ct a:Ml<|λ_=>a:=ZG 1<|by simpa[yw]using lT.e<|Fy a
lemma e:Ml lg:=ZG 1 L
lemma mul(c:Ml f)(G:Ml g):Ml<|λn=>f n*g n:=let⟨i,H⟩:=c;let⟨j,o⟩:=G;⟨i+j,by filter_upwards[H,o]with n a b;rw[Xw];exact NB a b⟩
lemma pow(c:Ml f)r:Ml<|λn=>(f n)^r:=let⟨i,H⟩:=c;⟨i*r,by filter_upwards[H]with n a;rw[wU];exact Nw a r⟩
lemma add(o:Ml f)(G:Ml g):Ml<|λn=>f n+g n:=let⟨i,H⟩:=o;let⟨j,M⟩:=G;⟨max i j+1,by filter_upwards[H,M,lT.e<|Fy 2]with n a b h;exact(NJ (a.t<|NW (lP n)<|xf i j)<|b.t<|NW (lP n)<|xr i j).t<|(Nat.mul_two _).ge.t<|S h⟩
lemma ma(c:Ml f)r:∀ᶠ n in QT,(f n)^r<=n:=by let⟨i,H⟩:=c.pow r;filter_upwards[H,oY 1 i]with n h l;exact E
abbrev p(c:Ml f):=by simpa only[yw]using c.ma 1
lemma wt C:Ml<|Ns.wt C:=(ct 8).mul<|(ct _).mul<|e.pow 3
def y(C:R)(h:Ml f):Ml<|λn=>Ns.y C n<|f n:=((ct _).mul<|h.pow 4).mul<|e.pow 2
def Py(C:R)(h:Ml f):Ml<|λn=>Ns.Py C n<|f n:=(((ct _).mul<|e.pow 3).mul<|h.pow 2).mul<|wt C
def s C:Ml<|λn=>pM C n 1:=let Z:=ct 1;let h:=y C<|wt C;(((Py C<|h.pow 31).mul Z).add Z).mul<|(Py C h).mul Z
end Ml
def Gw G[AK G][DE G]:=∀d:R,∃N:R,∀A:F0 G,hF (A:SZ G)->N<=#A->(lg #A)^d*#A<#(A-A)
def LP m i:lg (m^(i+1))<=(i+1)*lg m:=by induction i with
 |zero=>simp|succ i ih=>rw[Ww,aU];exact(mL ..).t F
end Hr
end Cr
namespace Cr
namespace HK
variable{G:Type*}[AK G][DE G]{A:N G}{S:N ℤ}{R:N Q}{a b m p:N0}
def x(p m:N0):=let Z:=2*(p:ℤ)/m;K (λj:ℤ=>(j:q p)*(m:q p))<|Icc (-Z) Z
lemma ve(M:0< m)(c:a<=2*p)(e:b<=2*p)(h:a≡b[MOD m]):((b:q p)-a)∈x p m:=let⟨j,J⟩:=h.dvd;QK<|⟨j,QI.2 ⟨by rw[neg_le,Int.le_ediv_iff_mul_le F,gm,MO j,<-J];omega,by rw[Int.le_ediv_iff_mul_le F,MO,<-J];omega⟩,let w:=JA (Int.cast:ℤ->q p) J;by push_cast at w;exact E⟩
def sR(h:5*#S< m):∃f:ℤ->N0,(∀a,f a< m)/\∀a b c d:ℤ,a+b-(c+d)∈S->f a+f b=f c+f d->a+b=c+d:=by
 let⟨u,j⟩:=exists_nat_subset_range<|K Int.natAbs S;let⟨p,P,H⟩:=Nat.exists_infinite_primes<|max m u;let:Fact p.Prime:=⟨H⟩;let M:0< m:=XO;let T:#S*#(x p m)<p:=by apply lt_of_mul_lt_mul_right _ bP;calc
  _<=#S*(5*p):=by rw[Mu];let V:=2*(p:ℤ);exact XZ<|(by let k:m<=p:=XO;let h:0<=V/m:=bP;let e:=Int.ediv_mul_le V (XO:(m:ℤ)≠0);apply(nA m Xd).t;rw[IQ];zify;exact((XO:((V/m+1- -(V/m)).toNat:ℤ)=2*(V/m)+1))▸XL)
  _=p*(5*#S):=JR
  _<p*m:=KJ h H.pos
 let n:=x p m;let⟨r,i⟩:∃r:q p,∀s∈S,r*(s:q p)∈n->s=0:=(let F(s:ℤ):=K (λt=>t/(s:q p)) n;let g:¬(JZ:N<|q p)⊆b0 S F:=λh=>(by simpa using(w h).tl<|(card_biUnion_le_card_mul S F #n E).tl T:p<p).false;let⟨r,_,j⟩:=not_subset.1 g;⟨r,λs h e=>by by_contra i;exact j<|Xk ⟨s,h,QK ⟨_,e,vh _<|λH=>i<|Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 H)<|by simpa using(λs e=>(XM E).te<|(xr ..).t P) s h⟩⟩⟩);let t(a:ℤ):=(r*a).val;let l(a:ℤ):t a<p:=ZMod.val_lt _;refine⟨λa=>t a%m,λa=>Nat.mod_lt _ M,λa b c d e g=>qZ.1<|i _ e ?_⟩;let L:=ve (a:=t c+t d) (b:=t a+t b) (p:=p) M (Yz (l c)<|l d) (Yz (l a)<|l b) (by rw[Nat.ModEq,Nat.add_mod,Nat.add_mod<|t a,g]);simp[t,Dz] at L;push_cast;rwa[Zb,Za,Za]
omit [DE G] in
lemma pR{H}[AddMonoid H][DE H](e:hF (A:SZ G)){f:G->H}(g:∀a∈A,∀b∈A,∀c∈A,f a+f c=f b+f b->a+c=b+b):hF (K f A:SZ H)/\#(K f A)=#A:=⟨λx X y Y z Z h=>by obtain⟨a,s,rfl⟩:=QJ X;obtain⟨b,t,rfl⟩:=QJ Y;obtain⟨c,u,rfl⟩:=QJ Z;exact JA f<|e s t u<|g a s b t c u h,Vr.2 λx X y Y h=>e X Y Y<|g x X y Y y Y<|h▸rfl⟩
def U(c:hF (R:SZ Q)):∃B:N ℤ,hF (B:SZ ℤ)/\#B=#R/\#(B-B)<=2*#(R-R):=by
 let⟨t,T⟩:∃t:Q,∀a∈R,∀b∈R,∀c∈R,⌊t*a⌋+⌊t*c⌋=⌊t*b⌋+⌊t*b⌋->a+c=b+b:=(by let⟨t,T⟩:=(K (λx=>2/|x|)<|R+R-(R+R)).finite_toSet.bddAbove;refine⟨t,?_⟩;intro a H b j c f e;by_contra i;let l:=(vF<|abs_pos.2<|XW i).1<|T<|QF _<|Ib.2 ⟨_,CF.2 ⟨_,H,_,f,rfl⟩,_,CF.2 ⟨_,j,_,j,rfl⟩,rfl⟩;let u:(⌊t*a⌋:Q)+⌊t*c⌋=⌊t*b⌋+⌊t*b⌋:=Qh e;rcases ka (a+c-(b+b)) 0 with h|h;rw[JQ h]at l;linarith[l,u,IH<|t*b,IJ<|t*a,IJ<|t*c];rw[an h]at l;linarith[l,u,IJ<|t*b,IH<|t*a,IH<|t*c]);let f(x:Q):=⌊t*x⌋;let v:=pR c (f:=f) T;let V:N ℤ:={0,1};let J:K f R-K f R⊆V+K f (R-R):=by
  intro x X;obtain⟨_,u,_,v,rfl⟩:=Ib.1 X;obtain⟨a,e,rfl⟩:=QJ u;obtain⟨b,j,rfl⟩:=QJ v;let d:=t*a;let g:=t*b;let W:=⌊d⌋-⌊g⌋;let H:W=⌊d-g⌋\/W=⌊d-g⌋+1:=(let e:⌊d-g⌋<=W:=by rw[Int.floor_le_iff,IU];linarith only[IH d,IJ g]
   let l:W-1<=⌊d-g⌋:=by rw[Int.le_floor,IU,IU,Int.cast_one];linarith only[IJ d,IH g]
   F);rw[<-Zb]at H;let M:=QF f<|Ib.2 ⟨a,e,b,j,rfl⟩;rcases H with h|h;exact CF.2 ⟨0,by simp[V],_,M,by rw[za];exact h.s⟩;exact CF.2 ⟨1,by simp[V],_,M,by rw[zm,h.s]⟩
 exact⟨_,v.1,v.2,(w J).t<|card_add_le.trans<|NB (by simp[V]) Xd⟩
def z G[AK G][DE G]:=∀A:N G,hF (A:SZ G)->∃R:N Q,hF (R:SZ Q)/\#R=#A/\#(R-R)<=2*#(A-A)
open Sw.Circle
def Z:=∀d:N0,∀ᶠ m:N0 in QT,∀A⊆fC m,hF (A:SZ N0)->(lg m)^d*#A< m
lemma gr(h:Z)(L:z G):Hr.Gw G:=λd=>let⟨J,q⟩:=VT.1<|h<|4*d+1;let⟨M,o⟩:=VT.1<|lT.e<|Fy<|5*4^4+1;⟨J+M+1,λA l u=>by by_contra! D;let V:=lg #A;let⟨T,t,i,j⟩:=(let K:=V^d;(by let⟨R,j,e,r⟩:=L A l;let⟨B,k,H,c⟩:=U j;rw[e]at H;rw[<-H];let⟨f,M,e⟩:=sR (S:=B+B-(B+B)) (m:=5*(4*K)^4*#B+1) (by rw[Mu];exact ZN<|XZ<|(let n:=(XE<|by rw[H];exact F);by let T:=pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub n B 2 2;rw[two_nsmul]at T;exact_mod_cast T.t<|mul_le_mul_left (wW P ((vF<|by exact_mod_cast XH n).2<|by exact_mod_cast(c.t<|(XZ<|r.t<|XZ D).tq<|by rw[H];ring):(#(B-B):ℚ≥0)/#B<=(4*K)) 4) (#B:ℚ≥0)));let t:=pR k λa L b k c H=>e _ _ _ _<|Ib.2 ⟨_,CF.2 E,_,CF.2 E,rfl⟩;exact E:∃T:N N0,hF (T:SZ N0)/\#T=#A/\T⊆fC (5*(4*K)^4*#A+1)));let m:=5*(4*V^d)^4*#A+1;let c:=i.s.le.trans<|(w j).tq<|Yc _;let H:5*4^4+1<=V:=o _ F;let g:=q m F T j t;rw[i]at g;let f:V<=lg m:=XN<|YN c;apply g.ng;refine Lt ?_<|v<|ZQ f;let r:1<=V^d:=Nat.one_le_pow _ _ F;unfold m;rw[uw,MO 4 d,Ww _<|d*4,wU];nlinarith only[(NX (QE F) F:1<=(V^d)^4*#A),nA ((V^d)^4*#A) H]⟩
def M(h:Z):Hr.Gw O/\Hr.Gw Rn.U:=⟨gr h<|λA H=>let⟨t,T⟩:=Infinite.exists_notMem_finset<|K (λz:O=>-z.re/z.im)<|A+A-(A+A);let f(z:O):=z.re+t*z.im;let v:=pR H (by
  intro a u b v c W h;let x:=a+c-(b+b);let X:=Ib.2 ⟨_,CF.2 ⟨_,u,_,W,rfl⟩,_,CF.2 ⟨_,v,_,v,rfl⟩,rfl⟩;let l:x.re+t*x.im=0:=by simp[x,Nx,QL,Kx,zx];linarith
  by_cases n:x.im=0;exact qZ.1 (kC (by simpa[n]using l) n:x=0);grind[vI]:∀a∈A,∀b∈A,∀c∈A,f a+f c=f b+f b->a+c=b+b);⟨_,v.1,v.2,(w (by intro x h;obtain⟨_,g,_,i,rfl⟩:=Ib.1 h;apply ZK g;intro a s;apply ZK i;intro b k;exact QK ⟨a-b,Ib.2 ⟨a,s,b,k,rfl⟩,by simp[f];ring⟩:_⊆K f (A-A))).t<|Xd.trans F⟩,gr h<|by
 intro A o;let f(x:Rn.U):=Complex.arg (x.toMul:O);let v:=pR o (λa _ b _ c _ h=>have u:=JA Circle.exp h;by simp[Circle.exp_add,f]at u;exact Additive.toMul.j u:∀a∈A,∀b∈A,∀c∈A,f a+f c=f b+f b->a+c=b+b);let T:=K f A-K f A;let g(t:Q):Rn.U×Bool:=(Additive.ofMul<|Circle.exp t,decide<|t<=0);let L (x:Q)(X:x∈T):(g x).1∈A-A/\-(2*Real.pi)<x/\x<=2*Real.pi:=by obtain⟨_,u,_,v,rfl⟩:=Ib.1 X;apply ZK u;intro a s;apply ZK v;exact λb k=>let S:=(b.toMul:O);⟨by simp[g,f,Circle.exp_arg];exact Ib.2 ⟨a,s,b,k,rfl⟩,by linarith[Complex.neg_pi_lt_arg (a.toMul:O),Complex.arg_le_pi S],by linarith[Complex.neg_pi_lt_arg S,Complex.arg_le_pi (a.toMul:O)]⟩
 let s:#T<=#((A-A)×ˢ (JZ:N Bool)):=by
  refine Fo g (λx X=>ZL ((L x X).1)<|UE _) λx X y Y J=>?_;let⟨_,i,l⟩:=L y Y;let r:=JA QP J;let u:x<=0↔y<=0:=by simpa[g] using JA UP J
  by_cases n:x<=0;exact Circle.exp_injOn_Ioc (b:=0) XL
    (ZJ (L x X).2.1 n) ⟨i,u.1 n⟩ r;exact Circle.exp_injOn_Ioc (a:=0) ZS
   ⟨Yf n,(L x X).2.2⟩ ⟨Yf<|mt u.2 n,l⟩ r
 refine⟨_,v.1,v.2,s.tq ?_⟩;simp[MO]⟩
end HK
namespace Vn
variable{N:R}[eZ N]
open BL Gg Hy AO MH Oc uI
def x:HK.Z:=λd=>let⟨M,i⟩:=VT.1<|oY 1<|100*d+1;by filter_upwards[Fy _]with n o;intro A c f;let⟨r,z,h,H⟩:∃r≥(M+500),2^(r^100)<=n/\n<2^((r+1)^100):=(let P(r:R):=2^(r^100)<=n;let r:=Nat.findGreatest P n;let H(m:R)(M:P m):m<=n:=(NS (B:100≠0) m).t<|Yw.le.trans M;let e:P<|M+500:=o;⟨r,Nat.le_findGreatest (H _ e) e,Nat.findGreatest_spec (H _ e) e,Yf λhw=>Nat.findGreatest_is_greatest (P:=P) (ju r) (H _ hw) hw⟩);let w:=(L:0<2^(r^100)).te h;let e:=i (2^r)<|(F:M<=r).t Yw.le;rw[lg]at e;rw[VK (B:1<2),OM,Ww]at e;let V:=(ZT (by apply D _ e;rw[MO _<|r+1,wU (r+1) 100];exact NB F<|Nw (IX w.ne' H) d:3*(lg n)^d<=_)).tl<|iU F h c f;rw[Mu]at V;omega
abbrev gr:=HK.M x
end Vn
end Cr
open Cr.PR Cr.Hr
namespace Cr
namespace cq
open Sw.Circle
variable{P:N O}{D:N Q}{n C:R}{u:Lb}{W:R}
open Dv.Rn
variable{G:Type*}[AK G][DE G]{J:N G}
def lS C n:=Py C n<|y C n (wt C n)^6
def PK G[AK G][DE G]W C n:=∃A:N G,hF (A:SZ G)/\W<=4*wt C n*#A/\#(A-A)<=lS C n*W
lemma RW(hp:Dt P D n C)(p:AC P n (wt C n) W)(U:2*wt C n<=n)(u:G->MC)(hi:uj u)(j:∀x,UN<|u x)(Z:∀S:N G,Al<|K u S)(q:∀x y,#(ig (u x) P∩ig (u y) P)=HT P (u<|x-y))(hw:W=#J)(e:∀x∈J,n<=wt C n*HT P (u x))(c:O)(ha':∀x:O,x≠c->uj (λy=>At (u y) x))(g:∀x:O,x≠c->∀T:N G,(∀a∈T,At (u a) x∈P)->Wf T):PK G W C n:=by
 let V:=e0 P c;let hw':=wP C n;let H:0<n:=XO;let r(x:O)a:=At (u a) x∈P;let he':#V*#J<=2*wt C n*∑x∈V,#(l (r x) J):=by rw[SW V J r,VF,MO #V];refine(XZ<|(w<|zb _ _).t hp.iE.le).t<|lower _ _ ?_;intro t Y;let h:=e t Y;rw[Hq<|j _] at h;have o:l (λx=>r x t) P⊆nI c {x∈V|r x t}:=QG;exact YA U<|h.t<|XZ<|(w o).t<|je _ _
 let⟨x,Q,h⟩:=Pe (XE<|by by_cases h:c∈P;rw[(rfl:V=e0 P c),zF h,hp.iE];omega;simpa[V,Bq h,hp.iE] using H) _ he';have ex:=(Ys.1 Q).1;let⟨A,L,M,free⟩:=(g x ex (l (r x) J) E).ee;have i (a)(Z:a∈A):=Qk<|L Z;refine⟨A,free,jN,?_⟩;exact let k:=(Fo _ (λ_ d=>(i _ d).2) (ha' x ex).injOn).t hp.iE.le;let b:∀x∈A,n<=wt C n*HT P (u x):=λ_ d=>e _ (i _ d).1;by
  rcases A.eN with h|h;simp[h];let I:=A×ˢ A;let v (z:G×G):=u<|z.1-z.2;have d:#I<=n^3:=by rw[(rfl:I=A×ˢ A),Fa];exact(NB k k).t<|(sq n).ge.t<|NW XO B
  have Y:=rE hp (F:=K u A)
   (by simp[j]) (YM b) (wP C n) XO;have g:=Gy (vN hp (I:=I) (u:=λz=>u z.1) λ_ _=>j _)
   (vN hp (u:=v) λ_ _=>j _) (h.product h) d (by apply Lt _ Y;apply w;intro x c;let⟨z,Q,c⟩:=Xj c;exact Xk ⟨_,QF u (QV Q).1,c⟩) (λz Q=>by rw[OY,q,sub_sub_cancel];exact b _ (QV Q).2) (wP C n) XO;have eq:K u (A-A)=K v I:=by ext x;simp[Finset.mem_sub,I,v];grind
  exact(Dj _ hi)▸ag p hp XO U (Z _) (by simp[j]) (eq.s▸Xd.trans d)<|by rw[eq];exact(w<|λx c=>let⟨f,b,c⟩:=Xj c;by obtain⟨z,Q,rfl⟩:=QJ b;exact Xk ⟨_,Q,c⟩).t<|g.tq JR
def k(hp:Dt P D n C)(o:2*wt C n<=n):∃W,0<W/\DD P n C (pM C n W)/\(PK O W C n\/PK Rn.U W C n):=by let s:=wt C n;let⟨W,d,h⟩:_:=(let o:∃w,AC P n s w:=⟨#(P×ˢ P),YE.t Xd,λ_=>YE.t Xd⟩;let W:=DZ o;let hw:=yi o;⟨W,hw,by by_contra! h;let:W<=W-1:=IZ o<|⟨let G:=hw.e;have:=h.1;F,λc=>have:=hw.j c;have:=h.2 c;F⟩;let S:=hw.e;have:=h.1;omega⟩:∃W,AC P n s W/\(W=#(sH P n s)\/∃c:O,W=#(Si.ba P c n s)));have:=wP C n;refine⟨W,Xt (XH ⟨0,(Mm F).2<|tV hp.iE C⟩) d.e,ru d hp o,?_⟩;rcases h with h|⟨c,h⟩;left;exact RW hp d o SF (λ_ _ h=>JA UP h) uS (λS=>by left;simp[SF]) (Os P) h (λ_ Z=>(Qk Z).2) 0 (λx _ a b e=>YM e)<|λx _ T h=>Ke (z:=x) hp.d<|YM h;right;exact RW hp d o (Si.sP c) (λ_ _ h=>Rn.inj<|JA QP h) (Si.lG c) (by intro S;right;exact⟨c,by simp[Si.sP,Mt.tn,At]⟩) (Si.Tt P c) h (λ_ Z=>(Qk Z).2) c (λx g a b e=>Rn.inj<|MG (XW g)<|by rw[<-Si.change,<-Si.change];exact E)<|λ_ g _=>Si.Y hp.d g
end cq
namespace Aq
section
open cq Sw.Circle
variable{n i C h:R}{W:R}{M:R}
open Dv.Rn
variable{G:Type*}[AK G][DE G]
def EX C n:=pM C n 1*(4*wt C n)^2
lemma Bd{G:Type*}[AK G][DE G](h:Gw G)(C i:R):∀ᶠ n in QT,∀W,0<W->PK G W C n->(pM C n W)^i<=n:=by filter_upwards[(let a:=4*i;(let Z:=Ml.wt C;let⟨d,z⟩:=(Ml.Py C<|(Ml.y C Z).pow 6).mul<|(Ml.ct 4).mul Z;let⟨l,J⟩:=h<|2*d;let⟨M,j⟩:=VT.1<|lT.e<|Fy<|a+1;by filter_upwards[z,Fy<|(max l M)^(a+1)]with n g f;intro A w V;by_contra! o;let c:=(NK L).1<|f.t o.le;let O:=Nw (D ((XN<|YN o.le).t<|LP #A a)<|(ZT<|j _<|(xr _ _).t c).tq (pow_two _).s) d;rw[<-wU]at O;exact(J A w F).ng<|V.t<|v<|g.t O:∀ᶠ n in QT,∀A:N G,hF (A:SZ G)->#(A-A)<=lS C n*(4*wt C n)*#A->#A^(a+1)<=n)),((Ml.s C).mul<|((Ml.ct 4).mul<|Ml.wt C).pow 2).ma<|2*i,Fy 1]with n Y o J;rintro W hw⟨A,O,f,j⟩;apply(NK (B:2≠0)).1;calc _<=_:=Nw (Nw ((pB C n hw).t<|(S<|Nw f 2).tq<|by rw[EX];ring:pM C n W<=EX C n*#A^2) i) 2
 _=(EX C n)^(2*i)*#A^(4*i):=by rw[<-wU,uw,<-wU,(F:2*(i*2)=4*i),xu i 2]
 _<=_:=(NB o<|by rcases zo #A with c|c;rw[c] at f;omega;exact(NW c<|Nc _).t<|Y A O<|j.t<|(S f).tq (Mu ..).s).tq (sq _).s
lemma Um C i:∀ᶠ n in QT,∀P D,Dt P D n C->∃W,0<W/\DD P n C W/\W^i<=n:=by filter_upwards[(((Ml.ct 2).mul<|Ml.wt C).p),Bd Vn.gr.1 C i,Bd Vn.gr.2 C i]with n h c d;intro P D hp;let⟨W,hw,o,S⟩:=k hp h;exact⟨_,(by let o:=o {SF 0} L (by simpa[wt]using tV hp.iE C);rwa[FJ]at o),o,E⟩
end
open Sw.Circle
variable{k i C h:N0}{v:O}{Q:N O}{f:MC}{W:N0}{F:N MC}
lemma oV{v}(h:Ml v)C i k:∀ᶠ n in QT,∀P D,Dt P D n C->∃W,0<W/\DD P n C W/\(v n*W^k)^i<=n:=by filter_upwards[Um C<|k*(i*2),h.ma<|i*2]with n o c;exact λP D p=>let⟨W,w,d,b⟩:=o P D p;⟨W,w,d,(NK (B:2≠0)).1<|by rw[<-wU,uw,<-wU,sq n];exact NB c b⟩
lemma rH C i:∀ᶠ n in QT,∀P D,Dt P D n C->∃W,W^i<=n/\∀Q,Dt Q D n C->∀R,0<R->R<n->∀F:N MC,(∀f∈F,UN f)->(∀f∈F,n<=R*Ht P Q f)->#F^8<=W*R^60:=by filter_upwards[oV ((Ml.ct<|Ns.ch C*Cs.pr C^15).mul<|Ml.e.pow 71) C i 8]with n c;intro P D p;let⟨W,_,d,w⟩:=c P D p;exact⟨_,w,λQ O R S z F u o=>(let a:=d;let b:=o;let e:=z;(by
 rcases F.eN with c|c;simp[c];let⟨z,Y,o,d,k⟩:∃z⊆F,(n0 z)/\#(b0 z<|λf=>ig f P)<=4*mC C n*n/\#F^8<=fe C*(lg n)^47*R^60*#z^8:=(by
  let Z(f)(d:f∈F):2<=Ht P Q f:=by nlinarith[b f d]
  let v:=iS p u;let⟨z,d,o,c,k⟩:=cn v XO c<|Uo v<|fw O p.iE u Z;refine⟨z,d,o,c,NN ?_<|A (S.t e) 15⟩;exact Lt (Lt k<|ZT<|ZU<|ZQ<|Fp O p u b S e)<|Iq<|by rw[fe];ring);exact Lt (Lt k<|ZU<|ZQ<|Ak a XO p.iE (λf U=>u f<|Y U) o d)<|Iq<|by rw[fe,ch,mC];ring:_<=ch C*Cs.pr C^15*(lg n)^71*R^60*W^8)).tq G⟩
end Aq
namespace Pt
open Sw.Circle
variable{i C:R}{Q:N O}{f:MC}{W:R}{V:N O}{F:N MC}
def CM C:Ml<|cS C:=let h:=(Ml.ct _).mul<|Ml.e.pow 3;((Ml.ct 2).mul<|((Ml.ct 8).mul h).add<|(Ml.ct _).mul Ml.e).mul h
lemma Fb C i:∀ᶠ n in QT,∀P D,Dt P D n C->∃U,U^i<=n/\fh P<=U*n^5:=by let h:=(Ml.ct 64).mul<|CM C;let Z:=h.pow 2;filter_upwards[Aq.rH C<|2*i,(((Ml.ct 2).mul<|Z.pow 60).ma<|2*i),(Z.add<|Ml.ct 1).p,Fy (1:R)]with n d o j H;intro P D p;let⟨W,J,O⟩:=d P D p;let z:=l (λf=>n<=k C n^2*HT P f)<|cT P;let c:=(NS L #z).t<|O P p _ (A (NX (B:0<64)<|s C n) _) j z (λ_ c=>(cm<|ZA c).1)<|λ_ c=>(Qk c).2;refine⟨2*#z,?_,(by let r:=k C n;let z:={f∈(cT P)|n<=r^2*HT P f};let O:0<r:=NX B<|s C n;let d:=ki p H n Yd O (F:=cT P\z) (λf c=>Yf λh=>Zk c<|ZD (ZV c) h)<|λf c=>let o:=(cm<|ZV c).2;Yw.le.trans<|(NQ _ O).t<|(YW (B:2≠0)).t<|NQ _ XO;let Y:=∑f∈z,HT P f^5;let g:Y<=#z*n^5:=Ur _ _ λf _=>ZQ<|(w Zh).t p.iE.le;let A:=∑f∈cT P\z,HT P f^5;let x:A+Y=fh P:=HZ YD;exact YY ((NO (by unfold r k at d;exact Lt (Iq G) d)<|show 0<32*cS C n from NX B<|s C n:2*A<=fh P)) g x)⟩;apply(NK (B:2≠0)).1;rw[<-wU,xu i 2];refine(ZQ<|NU 2 c).t ?_;rw[Xu,uw,sq n];exact NB J o
lemma nH C i:∀ᶠ n in QT,∀P Q D,Dt P D n C->Dt Q D n C->∃U,U^i<=n/\∀r:R,∀F:N MC,(∀f∈F,UN f)->(∀f∈F,2<=Ht P Q f)->(∀f∈F,n<=r^2*Ht P Q f)->#F<=U*r^9:=by let h:=((Ml.ct 8).mul<|CM C).ma<|2*i;filter_upwards[Fb C<|2*i,h,Fy (1:R)]with n o j O;intro P Q D p G;let⟨U,u,c⟩:=o P D p;let⟨V,v,d⟩:=o Q D G;let K:=Ht P Q;refine⟨8*cS C n*max U V,?_,λr F=>let a:=O;λ(u:∀f∈F,UN f)(k:∀f∈F,2<=K f)(O:∀f∈F,n<=r^2*K f)=>by let o:=lower _ _<|λf H=>Nw (O f H) 4;simp_rw[uw,<-wU]at o;rw[<-T]at o;apply YV<|A a 5;exact ZX<|Lt ((S o:n*(#F*n^4)<=_))<|ZZ<|(ZU<|(cx p G a u k O).t<|ZU<|NJ (c.t<|ZT<|xf ..)<|d.t<|ZT<|xr ..:r^8*(n*∑f∈F,K f^4)<=_)⟩;apply(NK (B:2≠0)).1;rw[<-wU,xu i 2,uw,sq n];refine NB j ?_;rcases xH U V with h|h;rwa[h];rwa[h]
end Pt
namespace Sg
open Tr (Tp)
variable{P:N O}{L S:N PC}{k n C r:N0}{i:PC}{τ:O->O}{f:MC}{D:N Q}{d B W:N0}{σ:O->O}{H E s t:N0}
structure Ev(L:N PC)(H B W:N0):Prop where
 pos:0<H
 iE:#L<=H^2
 e:∀k≥H,∀S⊆L,Bn S k->#(br S)<=B*#S*k
 Pe:∀τ,BH τ->∀k≥H,#(a τ L k)*k^2<=W
abbrev Ev.b(h:Ev L H B W)(l:BH τ)w(u:Tw σ)y(K:H<=k)d:=let V:=aH τ L k;(by
 let p:=h.Pe _ l k K;let q:V⊆L:=c.t X;exact(mX w u y q (λf o=>mU w (Qk o).1) (λi g=>(Qk g).2) (λf o=>(Qk o).2.2) d).t<|NZ ((NJ (XZ ((XZ<|NZ (h.iE.t<|Nw K 2) _).t<|(Iq G).t<|XZ p:#(a τ L k)*(#L+(2*k)^2)<=5*W))<|XZ<|show#(br V)<=4*B*W by exact(h.e _ F V q<|Z c).t<|(v<|XZ<|(fc<|λ_ g=>Xk (Qk g).2).t<|UL.trans<|Ur _ _<|λ_ h=>(ZB h).2).t<|(Iq G).t<|XZ p).tq G) _:_<=(5*d+8*d^2*B)*W+2*#(br L))
def u(K:0<k):#(RW L<|Y L (2*k)\Y L H)<=#(RW L<|Y L k\Y L H)+#(RW L<|aH id L k)+#(RW L<|aH conj L k):=by refine Lt (w ?_)<|YG.t<|NZ YG _;intro z Z;let Z:=Qk Z;rcases ZF.1<|lY K<|ZV Z.2with h|h;rcases ZF.1 h with h|h;exact Vf _<|Vf _<|QH QG;exact Vf _<|FR _<|QH QG;exact FR _<|QH QG
def Ev.V(h:Ev L H B W)s d:d*#(RW L<|Y L (2^s*H)\Y L H)<=2*s*((5*d+8*d^2*B)*W+2*#(br L)):=by induction s with
 |zero=>simp[RW]|succ s e=>let K:H<=2^s*H:=NI _ ZS;rw[Uw,Mu 2];refine(NU d<|u<|h.pos.te K).t ?_;rw[Za,Za];exact(NJ (NJ e<|h.b (Or.inl rfl) ti tw ZS K d)<|h.b (Or.inr rfl) tw ti ZS K d).tq G
lemma split L S:#(br L)<=#(br S)+2*#(RW L<|L\S):=let R:=RW L<|L\S;(w (by intro z Z;let⟨e,p,_,h⟩:=Mb Z;let o:=(XJ (Qk Z).1).2.2;by_cases g:z.1∈S;by_cases l:z.2∈S;exact Vf _<|QH QA;let j:z.swap∈br L:=QH ⟨QG,(Nv ..).t<|h.t<|Nv ..⟩;exact FR _<|FR _<|QK ⟨_,QH QA,rfl⟩;exact FR _<|Vf _<|QH QG:br L⊆br S∪(R∪K XP R))).t<|QG
lemma Ev.oa(h:Ev L H B W)(q:0<s)(p:#L<=2^s*H):#(br L)<=2*B*#L*H+(40*s+1024*s^2*B)*W:=by let e:=h.V s<|16*s;rw[(Subset.antisymm X<|λ_ g=>ZD g<|λ_ _ _ _ _=>YE.t p)]at e;apply YU F;linarith[e,NU (16*s)<|(split L _).t<|NZ ((h.e H eF _ X<|Z Subset.rfl).t<|v<|XZ<|w X) _]
section
open Pt
def m(y:L⊆P×ˢ P)(K:Tw τ)V:=show#(Sl.Ht τ L f)<=Cr.Ht P (i0 τ P) f from Fo _ (λi g=>let⟨x,q⟩:=Qk g;jF.2 ⟨QF _ (QV<|y x).1,QG⟩) λi g j w e=>Ix (inj V e)<|K.inj<|(Qk g).2.s.t<|e.t (Qk w).2
def BB(g:Dt P D n C)(q:Tw τ)(w:0<n)(e:fh P<=W*n^5)(o:fh (i0 τ P)<=W*n^5)(l:L⊆P×ˢ P)(V:2<=H)(K:H<=k)(Z:n<=r^2*H):#(a τ L k)*k^2<=(8*cS C n*W*r*n^4)/H^2:=by let G:=a τ L k;let x(f)(h:f∈G):=mU q<|ZA h;let p(f)(h:f∈G):k<=Cr.Ht P (i0 τ P) f:=(ZB h).1.le.trans<|m l q QG;rw[JN bP];apply YU w;exact ZW<|Lt (Lt (ZY (ZU<|ZU<|ZQ K)<|ZU<|lower _ _ λf h=>Nw (p f h) 4)<|(Pt.cx g (g.wS q) w x QG<|λf h=>Z.t<|ZU<|K.t<|p f h))<|ZU<|NJ e o
end
def U n:=2*8134944*lg n
open Pt
def dC n:=2*lg n
def lR C n:=(40*dC n+1024*dC n^2*U n)*(8*cS C n)
def Wi(l:Dt P D n C)(p:RB P H)(o:Th P H)(V:L⊆P×ˢ P)(hm:3<=H)(N:#L<=H^2)(R:0<n)(K:n<=r^2*H)(ht:2304*r^8<=n)(O:fh P<=W*n^5)(w:fh (i0 conj P)<=W*n^5):#(br L)<=2*U n*#L*H+(lR C n*W+48)*r^5*n^2:=by
 let S:=L\MP P H;let X:S⊆L:=Yd;let a:=S;let b:=p;let c:a⊆Tr.br P H:=λ_ h=>XA QG;let d:=(fc X).t N;let f:=K;have T:#(br a)<=2*U n*#a*H+lR C n*W*r^5*n^2:=(by
  let q:=Tr.bb c;let Z:Ev a H (U n)<|8*cS C n*W*r^5*n^2:=⟨XO,d,λk K S p=>let B:=S;let E:=l;let F:=o;let G:=p.t c;let I:=(fc p).t d;λl=>by let y:=Tr.bb G;let Q:=λS v q=>F S v<|K.tl q;let Z:=Tr.Lo (λw d=>(b w d).t K) (λi g=>let⟨g,e⟩:=Xr<|G g;XA ⟨g,λq=>e<|let⟨w,f,b,F,h,l⟩:=Qk q;QH QG⟩) (let a:=l;λF b=>by rcases b with⟨l,e⟩|⟨e,l⟩;exact(fc λi g=>let⟨g,E⟩:=Qk g;QH ⟨g,by rw[<-E];simp[At,l]⟩).t<|a id (Or.inl rfl) (F.a,F.c) e;exact(fc λi g=>let⟨g,E⟩:=Qk g;QH ⟨g,by rw[<-E];simp[At,e]⟩).t<|a conj (Or.inr rfl) (conj F.b,conj F.c)<|by simp[UN,l]);let u:br B⊆mc id B n:=λz M=>hR ti M<|(Fo QP (λ_ h=>(QV<|y (Qk h).1).1) λi g j J e=>Ix e<|let q:=(Qk g).2;by rw[e] at q;exact q.s.t (Qk J).2).t E.iE.le;exact(fc u).t<|(Tr.LA.lH ti (λ_ c _=>(E.d.pI c _).t XD) Q y Z XO eF<|I.t<|ZQ XO).tq<|by unfold U lg;ring,λτ V k K=>(BB l (by rcases V with rfl|rfl;exact ti;exact tw) R O (by rcases V with rfl|rfl;simpa[UB] using O;exact w) q XO K f).t<|Nat.div_le_of_le_mul<|ZZ<|(ZU<|Nw f 2:8*cS C n*W*r*n^2*n^2<=_)⟩;let J:#a<=2^(dC n)*H:=by let m:=fc q;rw[Fa,l.iE,<-sq] at m;rw[dC,MO 2<|lg n,wU];exact m.t<|(Nw (NV (XD:1<2) n).le 2).t<|NQ _ XO
  exact(Z.oa (by unfold dC;have:=lP n;omega) J).tq<|by unfold lR;ring);let q:RW L (L \ S)⊆({t∈((MP P H)×ˢ (P×ˢ P))|eL t.1 t.2}):=λz Z=>let q:=Qk Z;let⟨m,hj,_,J⟩:=Mb q.1;QH ⟨QG,J⟩;have x:=(fc q).t<|((Fo (λt:Tp=>(t.1,t.2.1)) (λt w=>let⟨A,V⟩:=QV (Qk w).1;QG) λ⟨i,x,y⟩ H ⟨j,u,v⟩ c h=>let⟨rfl,rfl⟩:i=j/\x=u:=Prod.mk.inj h;let⟨M,(e:‖i.1-x‖=‖i.2-y‖)⟩:=Qk H;let⟨o,(d:‖i.1-x‖=‖i.2-v‖)⟩:=Qk c;by rw[(l.d i.2 (QV<|YD (QV M).1).2 y QG v QG<|by rw[Nv,Nv v,<-e,d])]).t (Fa (s:=(MP P H)) (t:=P)).le);let a:=o;let b:0<#P:=(by rwa[l.iE]);let c:2304*(r^2)^4<=#P:=(by rw[l.iE,<-wU];exact ht);let d:#P<=(r^2)*H:=(by rwa[l.iE]);have y:#(MP P H)<=24*(r^2)^2*#P:=(by
  let S:=MP P H;have w:∀x∈S,∃f:Mp,∃o:PC,f.mX/\H<#(f.g P o)/\f x.1=x.2:=λx h=>(Qk h).2;choose! f o p using w;have q:=MX a b c d λg q=>by obtain⟨x,h,rfl⟩:=QJ q;exact⟨o x,(p x h).1,(p x h).2.1⟩
  let Q:=λy:Mp×C0=>(y.2,y.1 y.2);have sub:S⊆i0 Q (i0 f S×ˢ P):=λx h=>QK ⟨(f x,x.1),Xa ⟨QF f h,(QV (Qk h).1).1⟩,Ix rfl (p x h).2.2⟩;refine(fc sub).t<|Xd.trans ?_;rw[Fa];exact Zj q);rw[l.iE] at x y;let hl':0<r:=Nf λe=>by simp[e] at K;omega
 let Y:#(RW L<|L \ S)<=24*r^5*n^2:=x.t<|(Zj y).t<|(Iq (JR:24*(r^2)^2*n*n=24*r^4*n^2)).t (by gcongr;decide);linarith only[split L S,T,nA H<|NU (2*U n)<|fc X,Y]
def p P n E:=∀H r,RB P H->Th P H->3<=H->n<=r^2*H->2304*r^8<=n->∀L⊆P×ˢ P,#L<=H^2->#(br L)<=2*U n*#L*H+E*r^5*n^2
lemma z C i:∀ᶠ n in QT,∀P D,Dt P D n C->∃E,E^i<=n/\p P n E:=let h:=((let h:=(Ml.ct 2).mul Ml.e;(((Ml.ct 40).mul h).add<|((Ml.ct 1024).mul<|h.pow 2).mul<|(Ml.ct<|2*8134944).mul Ml.e).mul<|(Ml.ct 8).mul<|CM C).add<|Ml.ct 48).ma<|2*i;by filter_upwards[Fb C<|2*i,h,Fy (1:R)]with n q j w;exact λP D g=>let⟨U,x,e⟩:=q P D g;let⟨V,J,o⟩:=q _ D<|g.wS tw;let W:=max (max U V) 1;⟨lR C n*W+48,(NK (XD:2≠0)).1<|by rw[<-wU,xu i 2];exact(ZQ<|by rw[qm];exact Nj (NQ _ (xr ..:1<=W)) _).t<|(uw ..).le.trans<|(NB j<|by rcases xH (max U V) 1 with h|h;unfold W;rw[h];rcases xH U V with h|h;rwa[h];rwa[h];simpa[W,h]using w).tq (sq n).s,λH r Q y m l K L Z u=>Wi g Q y Z m u w l K (e.t<|v<|(xf U V).t<|xf ..)<|o.t<|v<|(xr U V).t<|xf ..⟩
end Sg
end Cr
namespace Ru
end Ru
namespace Lb
variable{X Y:N O}{E:N PC}{i:PC}
abbrev Tp:=PC×PC
def M(t:Tp):Tp:=((t.1.1,t.2.1),(t.1.2,t.2.2))
lemma s:Function.Involutive M:=λ_=>rfl
def m(X:N O)(t:Tp):=t.1∈X×ˢ X/\t.2∈X×ˢ X/\t.1.1≠t.2.1/\eL t.1 t.2
section
variable{α J:Type*}
def sM[DE J](S:N α)(F:α->J):={z∈(S×ˢ S)|F z.1=F z.2}
lemma cL[DE J]S(F:α->J):#S^2<=#(K F S)*#(sM S F):=by
 let L:=K F S;let G:=λi=>l (λx=>F x=i) S;let z:=L.sigma<|λi=>G i×ˢ G i;let c:#z<=#(sM S F):=by refine Fo (λt:(_:J)×α×α=>t.2) (λ⟨i,x,y⟩T=>let Z:=QV (Zt.1 T).2;let⟨a,h⟩:=W Z.1;let⟨b,H⟩:=W Z.2;QH QG) ?_;rintro⟨i,t⟩T⟨j,u⟩g(e:t=u);aesop
 exact(Vq F S)▸(by grind[qM]:_<=#L*∑i∈L,#(G i)^2).t (XZ<|D (by simp only[z,xi,Fa,sq,GJ]) c)
def rp[DE α]E(φ:PC->α):=K M<|sM E φ
def Ho[DE α]E(φ:PC->α):#E^2<=#(K φ E)*#(rp E φ):=by rw[rp,Dj _ s.injective];exact cL E φ
end
variable{α J:Type*}[DE α][DE J]{a:O->α}{b:O->J}{P:N O}
def rF(a:O->α)(b:O->J)i:=((a i.1,b i.2),Sq i)
lemma n(e:E⊆(d0 P))(s:E⊆X×ˢ Y){t}(g:t∈rp E (rF a b)):m P t/\t.1∈sM X a/\t.2∈sM Y b:=by obtain⟨⟨i,j⟩,p,rfl⟩:=QJ g;let⟨h,(q:rF a b i=rF a b j)⟩:=W p;let⟨l,f⟩:=QV h;let⟨x,y⟩:=QV<|s l;let⟨H,c⟩:=QV<|s f;simp[rF,Prod.mk.injEq]at q;exact⟨(let d:=e l;let k:=e f;let⟨d,x,b⟩:=XJ d;⟨Xa<|ZJ d (XJ k).1,Xa<|ZJ x (XJ k).2.1,b,q.2⟩),QH QA,QH QA⟩
end Lb
namespace gn
variable{X:N O}{n M:R}
def Cp{α a:Type*}[DE a]X(v:α->a)M h:=∀z,M*#(l (λx=>v x=z) X)<=h
variable{α j:Type*}[DE j]{A:N α}{v:α->j}
abbrev Cp.iE(h:Cp A v M n):=by simpa only[Yi<|λ_ x=>QF v x]using(let Y:=K v A;(let H:=ft (s:=Y) λz _=>h z;by rwa[<-T,fF _ _ v,Fq,uQ]at H:M*#(l (λx=>v x∈Y) A)<=#Y*n))
end gn
namespace Sm
open WithZero
variable{E F:Type}[Field E][Field F]{X V:N O}{n:R}{α:Type*}[DE α]{a:O->α}{x:O}{w:α}{j:R}
def WG V(a:O->α)w:=#(l (λx=>a x=w) V)
def ix n V(a:O->α)x:=lg<|n/WG V a (a x)
def bZ n V(a:O->α)j:=l (λx=>ix n V a x=j) V
def Y(h:x∈V):0<WG V a (a x):=XH ⟨x,QG⟩
def c n V(a:O->α)x:ix n V a x<=lg n:=XN<|YN<|Jk ..
def f(v:#V<=n)(h:x∈bZ n V a j):=(by let e:=W h;rw[<-e.2,ix,lg,Uw,Mu];exact S<|(JN<|Y e.1).1<|Zp _ (jv (YE.t v)<|Y e.1).ne':2^j*_<=2*n)
def i(v:#V<=n)(b:X⊆bZ n V a j):gn.Cp X a (2^j)<|2*n:=by intro w;rcases(l (λx=>a x=w) X).eN with h|⟨x,h⟩;simp[h];let⟨c,rfl⟩:=W h;exact(S<|fc<|UF _<|b.t YD).t<|f v<|b c
def M(h:0<n)(v:#V<=n)b:=show#(K a X)<=2^j by apply YV h;exact(((let e(v)(c:v∈(image a X)):n<=2^j*WG V a v:=by obtain⟨x,f,rfl⟩:=QJ<|(ja a b) c;exact let h:x∈bZ n V a j:=f;by exact(ZB h)▸((Qv<|Y<|ZA h).1<|NV (B:1<2) _).le
 let h:=ft e;by unfold WG at h;rwa[Fq,uQ,<-T,fF]at h:#(image a X)*n<=2^j*#(l _ V)))).t<|S QG
end Sm
namespace Cr.Wr
open Wt hiding PC
variable{I l:Type*}{P X Y:N O}{D:N Q}{F L:N PC}{n C T q p d H M E j m t:R}{u v:O}{i:PC}
def fq(d:R)D s:=#{y∈D|⌊(d:Q)*y⌋₊=s}
def HI X d T n:=#(ld (X×ˢ X)<|lE d)*d<=T^12*n^4
def tz d T n D(i:PC):=d*fq d D (lE d i)<=T^50*n
def wD(g:#D<=T*n)(A:0<n)(y:HI X d T n)S(f:∀i∈F,¬tz d T n D i):=let Q:=ld (X×ˢ X)<|lE d;show T^37*#F^2<=n^4 by
 by_cases G:T=0;simp[G];let B:=by
  let x(s)(z:s∈K (lE d) F):T^50*n<=d*fq d D s:=by apply ZK z;intro i r;exact kg<|f _ r
  let h:=lower _ _ x;unfold fq at h;rw[<-VF,fF]at h;exact h.t<|XZ YE
 apply YU (bP:0<T^12);calc _=T^49*#F^2:=JR
  _<=d*#Q:=Lt (XZ<|(Lb.cL F<|lE d).t<|XZ<|w<|UF _<|fb S S)<|by rw[<-Mu];exact Zj<|by apply YV (bP:0<T*n);exact jN
  _<=_:=by rwa[MO]
def HV o B(J:2<=T)S(s:Y⊆X)(W:n<=T^5*#Y)(y:2<=#Y):=by
 let Z:=tz d T n D;let w:=f0 Z Y.offDiag;let A:={i∈Y.offDiag|¬Z i};let x:T^12*#A<=n^2:=(NK (XD:2≠0)).1<|by rw[uw,<-wU,<-wU];exact(Zj<|NW bP XO).t<|wD o B S (λz f=>let O:=XJ<|ZA f;ZL (s O.1)<|s O.2.1)<|λ_ f=>(Qk f).2
 let g:=(Nw W 2).t<|(uw ..).le.trans<|XZ (by rw[sq,QD];have:=nA #Y y;omega:_<=2*#(d0 Y));rw[<-(cA _:#w+#A=#(d0 Y)),<-wU,show 5*2=10 from rfl]at g;change n^2<=T^12*#w;exact YY x g<|nA (#w+#A) ((Zj<|Nw J 2).tq G:4*T^10<=T^12)
def sR{V}(h:∀i∈V,∀j∈V,i<=j+M):#V<=M+1:=by rcases V.eN with f|f;simp[f];let a:=V.min' f;exact(w (λi k=>QI.2 ⟨ks _ _ k,h i k a<|gF ..⟩:V⊆Icc a (a+M))).t<|by rw[YI];omega
abbrev Ff{x y:Q}(g:0<=x)(h:x-y<=M):=let o:=Nz y;let k:=QN g;GV<|by exact_mod_cast(XL:(⌊x⌋₊:Q)<⌊y⌋₊+M+1)
abbrev span o g(V:v∈X)(k:square d u=square d v):=(by let a:=Prod.mk.inj k;let h:=fo (eO o d _ g).1 (eO o d _ V).1 a.1;let f:=fo (nO o d _ g).1 (nO o d _ V).1 a.2;simp[eS,nr,<-Zb,AX,aM,an _]at h f;exact QG:(d:Q)*|u.re-v.re|<=1/\(d:Q)*|u.im-v.im|<=1)
abbrev cQ k g(V:v∈X)(f:square d u=square d v):=show(d:Q)*‖u-v‖<=2 from let h:=span k g V f;(ll (Jx _) bP).t<|by rw[Nx,Kx,Za];exact YA h.1 h.2
def TK d(i:PC):=(square d i.1,square d i.2)
lemma ch[DE l]{A}{B}(f:I->l)(s:∀i∈A,f i∈B)(h:∀j∈B,d*#{i∈A|f i=j}<=M):d*#A<=#B*M:=let g:=Ur _ _ h;by rwa[<-VF,fF,Yi s]at g
def lL Y d:=Lb.sM Y<|square d
def Fw d q T n s:=d^2*s<=2*T^300*n\/d*q*s<=2*n
def bA(X:N O)d q T n:={x∈X|¬Fw d q T n (Sm.WG X (square d)<|square d x)}
lemma lr(s:5<=T)(o:lg n<=T)(f:n<=T^3*#(bA X d q T n)):∃j,∃Y⊆bA X d q T n,Y⊆Sm.bZ n X (square d) j/\n<=T^5*#Y:=by let U:=bA X d q T n;let a:=Sm.ix n X<|square d;let Y(j):={x∈U|a x=j};let⟨j,J,h⟩:=Qx _ (λj=>#(Y j)) (ZS:(n0<|fC<|lg n+1));exact⟨j,Y j,YD,λx k=>ZD (ZA (W k).1)<|(W k).2,f.t<|(S (Lt (cB a (λx _=>XQ<|ZN<|Sm.c ..) h)<|by rw[Yc];exact Zj jN:#U<=T^2*#(Y j))).tq G⟩
def lJ(x:#X<=n)(y:Y⊆Sm.bZ n X (square d) j)(S:Y⊆bA X d q T n)(s:(n0 Y)):(2^j)*T^300<=d^2/\2^j<=d*q:=by let⟨z,k⟩:=s;have g:=Sm.f x<|y k;have f:=ZB<|S k;generalize Sm.WG X (square d) _=m at g f;rw[Fw]at f;push Not at f;constructor;by_contra! h;linarith[(NU (T^300) g),nA m h.le,f.1];by_contra! h;exact f.2.ng<|(nA m h.le).t g
def hR(h:#X<=n)(f:Y⊆Sm.bZ n X (square d) j):2^j*#(lL Y d)<=2*n^2:=Lt (ch QP (λz g=>(QV (W g).1).1) λu _=>(S<|Fo UP (by intro z g;let⟨k,rfl⟩:=W g;grind[W k]) λx h y f e=>by grind[Ix]).t<|(Sm.i h f) (square d u))<|(nA (2*n)<|(w<|f.t YD).t h).tq G
lemma eG(A:Dt P D n C)(x:X⊆P)(O:dk X)(J:5<=T)(o:C<=T)(g:HI X d T n)(K:T^5<n)(y:Y⊆X)(B:#(i0 (square d) Y)<=M)(z:n<=T^5*#Y):d*n^3<=T^75*M^2*#(br<|lL Y d):=by let k:0<n:=XO;let Z:=f0 (tz d T n D) Y.offDiag;let N:∀i∈Z,Sq i∈D:=λi r=>let a:=XJ<|ZA r;A.cQ _ (x<|y a.1) _<|x<|y a.2.1;apply YU k;calc _<=_:=ZX<|NU d<|Nw (HV (A.ma.t<|ZT o) k XO g y z jN) 2
 _=T^24*(d*#Z^2):=G
 _<=_:=S<|(show d*#Z^2<=M^2*(5*(T^50*n))*#(br<|lL Y d)by let h:Z⊆Y×ˢ Y:=QG;refine(S<|Lb.Ho Z<|Lb.rF (square d)<|square d).t ?_;rw[<-Mu];refine NB ((let F:=Z;let c:=h;let m:∀i∈F,tz d T n D i:=λi r=>(W r).2;let p:=B;by
  refine Lt (ch QP ?_ ?_)<|Zj (by rw[Fa,<-sq];exact ZQ p);intro z h;apply ZK h;intro i o;let⟨a,b⟩:=QV<|c o;exact Xa ⟨QF _ a,QF _ b⟩;intro t _;let Z:={i∈F|TK d i=t};let f:Z⊆F:=YD;let k (i)(o:i∈Z):TK d i=t:=(W o).2;refine Lt (S<|Fo UP ?_ ?_)<|(by
   refine Lt (ch (B:=i0 (lE d) Z) (λy:Q=>⌊(d:Q)*y⌋₊) ?_ ?_)<|Zj<|(let q:=f.t<|h.t<|fb y y;let R:∀i∈Z,∀N∈Z,TK d i=TK d N:=λ_ a _ b=>(k _ a).t (k _ b).s;by refine sR ?_;intro x g y k;apply ZK g;intro i o;apply ZK k;intro j h;exact(by let⟨a,b⟩:=Prod.mk.inj<|R _ o _ h;let m:=QV<|q o;let q:=QV<|q h;apply Ff<|Ye (NH _)<|nZ _;rw[LK];push_cast;linarith only[ll (show ‖i.1-i.2‖-‖j.1-j.2‖<=‖i.1-j.1‖+‖i.2-j.2‖ by refine((Yb _).t<|AW ..).t ?_;exact(show i.1-i.2-(j.1-j.2)=(i.1-j.1)-(i.2-j.2) by abel)▸Zu ..)<|NH d,cQ O m.1 q.1 a,cQ O m.2 q.2 b]));intro y k;apply ZK k;intro i o;exact QF (lE d) o;intro j p;apply ZK p;intro i o;exact(S<|w QG).t<|(λ_ o=>m _<|f o) i o:d*#(i0 Sq Z)<=_);intro z h;obtain⟨i,o,rfl⟩:=QJ<|ZA h;exact QF Sq<|ZD o<|(W h).2;exact λx N y c e=>QG))<|w ?_;exact λz g=>let⟨⟨_,_,f,o⟩,Z,J⟩:=Lb.n YD h g;QH QA)
 _=5*(n*T^74*M^2*#(br<|lL Y d)):=G
 _<=_:=(Zj J).tq G
def Rd(p T:R):=p*T^51
def GH(Z:5<=T)(y:M*T^300<=d^2)(o:M<=d*q)(J:0<M)(s:0<d)(r:q<=p^2)(z:q*T^100<=n)(x:M*m<=2*n^2):∃H,n<=(Rd p T)^2*H/\m<=H^2/\H*M*T^100<=n*d:=by
 let u:=M*T^100;let H:=n*d/u;let f:0<u:=by positivity
 let k:1<=H:=jv ((Zj o).t<|(Iq G).t<|nA d z) f;let h:n*d<=2*H*M*T^100:=calc _<=u*(H+1):=(qv _ f).le
  _<=u*(2*H):=S XO
  _=_:=by ring
 refine⟨H,?_,?_,by rw[Mu];exact Nat.div_mul_le_self ..⟩;apply YV s;refine h.t ?_;let A:2<=T^2:=jN;calc _<=T^2*H*(d*p^2)*T^100:=by gcongr;exact o.t<|S r
   _=_:=by rw[Rd];ring
 apply YU (bP:0<M^2*T^300);let g:8*T^200<=T^300:=(Zj<|(jN:8<=T^2).t<|NW XO (B:2<=100)).tq G;calc _<=2*(n*d)^2:=ZZ<|NB y x
  _<=_:=S<|Nw h 2
  _=M^2*(8*T^200)*H^2:=G
  _<=_:=XG
lemma cS(x:5<=T)(o:M<=d*q)(s:d<=q^2)(f:q<=p^2)(V:T^331*E*p^13<=n)(k:M*m<=2*n^2)(g:H*M*T^100<=n*d)(S:Sg.U n<=T^4):T*(T^75*M^2*(2*Sg.U n*m*H+E*(Rd p T)^5*n^2))<=d*n^3+d*n^3:=by rw[Za,Za];apply NJ;apply YU (B:0<2);exact Lt XG<|(ZZ<|(NB k<|(ZU<|by let h:=NW (XO:0<T) (B:1<=20);rw[yw]at h;exact(ZT (XO:4<=T^20)).tq G).t g:(M*m)*(H*M*(4*T^80))<=_):2*(T*(T^75*M^2*(2*T^4*m*H)))<=_);let y:M^2<=d*p^8:=ZW<|Lt (ZY (ZQ o)<|(XG:d*(d*q^2)<=d*(q^2*q^2)))<|(XG:_<=d*((p^2)^2*(p^2)^2));calc _<=T*(T^75*(d*p^8)*(E*(Rd p T)^5*n^2)):=XG
 _=d*n^2*(T^331*E*p^13):=by rw[Rd];ring
 _<=_:=(XZ V).tq G
structure SU(P:N O)(D:N Q)(n C p q T E:R):Prop where
 b:Dt P D n C
 bg:1024<=T
 e:lg n<=T
 dist:C<=T
 base:T^5<n
 square:q<=p^2
 Sq:q*T^100<=n
 eJ:T^331*E*p^13<=n
 pr:Sg.U n<=T^4
 z:∀H,n<=(Rd p T)^2*H->∀L⊆P×ˢ P,#L<=H^2->#(br L)<=2*Sg.U n*#L*H+E*(Rd p T)^5*n^2
def SU.fw(h:SU P D n C p q T E)(A:0<d)(U:d<=q^2)(S:X⊆P)(Q:dk X)(z:HI X d T n):T^3*#(bA X d q T n)<n:=by by_contra! V;let Z:=h.bg;let W:=h.base;let⟨j,Y,J,r,G⟩:=lr XO h.e V;let f:=(w S).tq h.b.iE;let B:=lJ f r J<|XE<|QG;let O:=hR f r;let⟨H,g,k,o⟩:=GH XO B.1 B.2 bP A h.square h.Sq O;let y:=J.t YD;let R:=(NU T<|(eG h.b S Q XO h.dist z XO y (Sm.M XO f r) G).t<|XZ<|h.z _ g _ (YD.t<|fb (y.t S)<|y.t S) k).t<|cS XO B.2 U h.square h.eJ O o h.pr;exact(qf (XO:2<T) (NX A<|Qw XO _:0<d*n^3)).ng<|by rwa[jw]
def Bn X d q T n:=∀c,Fw d q T n<|Sm.WG X (square d) c
def Km X d q T n:=(by intro c;let Y:=X\bA X d q T n;rcases{x∈Y|square d x=c}.eN with h|⟨x,g⟩;change Fw d q T n<|Sm.WG Y ..;simp[Sm.WG,h,Fw];let⟨m,rfl⟩:=W g;exact let f:=w<|UF _ Yd;(Uy λe=>Zk m<|ZD (ZV m) e).imp (λg=>(S f).t g)<|λg=>(S f).t g:Bn _ d q T n)
variable{k:R}{z:R×R}
open Sm (WG)
lemma Pn A(h:∀i∈A,∀j∈A,k*i<=k*j+d+k):k*#A<=d+2*k:=by rcases A.eN with f|g;simp[f];let a:=A.min' g;let b:=A.max' g;let f:A⊆Icc a b:=λi o=>QI.2 ⟨ks _ _ o,le_max' _ _ o⟩;let B:a<=b:=QG;let G:=h b (max'_mem ..) a<|gF ..;let y:=NU k (by let x:=w f;rw[YI]at x;omega:#A+a<=b+1);rw[Za,Za,Yu]at y;omega
def sX(r:∀i∈Y,i∈X/\square k i=z)(u:O->Q)(B:∀i∈X,0<=1+u i)(g:∀i∈Y,∀j∈Y,(k:Q)*|u i-u j|<=1):k*#(K (λi=>⌊(d:Q)*(1+u i)⌋₊) Y)<=d+2*k:=by refine Pn _ λa h b o=>?_;apply ZK h;intro i f;apply ZK o;intro j J;let Z:=(d:Q)*(1+u j);exact Qh (by linarith[ll ((ll (Yb<|u i-u j) bP).t<|g i f j J)<|NH d,ll (QN<|Ye (NH d)<|B _ (r _ f).1)<|NH k,ll (Nz Z).le<|NH k]:(k:Q)*⌊(d:Q)*(1+u i)⌋₊<=(k:Q)*⌊Z⌋₊+d+k)
abbrev Tf x(g:Wt.Cp X (square d) M)z:=let Z:=square k;show k^2*WG X Z z<=(d+2*k)^2*M by let Y:={i∈X|Z i=z};let h(i)(r:i∈Y):i∈X/\Z i=z:=W r;exact(S<|cB (square d) (λ_ r=>QF _ r)<|λ_ _=>(w<|UF _<|YD).t<|g _).t<|by rw[<-Mu];exact Zj<|let a:=h;let h(i)(o:i∈Y)(j)(J:j∈Y):=span x (a _ o).1 (a _ J).1<|(a _ o).2.t (a _ J).2.s;(S<|w<|λG c=>ZK c λi o=>Xa ⟨QF (λj=>⌊eS d j⌋₊) o,QF (λj=>⌊nr d j⌋₊) o⟩).t<|by rw[Fa,sq,sq,KQ];exact NB (sX a Complex.re (λi m=>Yk<|(Xm<|(Hx i).t<|x _ m).1) QA)<|sX a Complex.im (λi m=>Yk<|(Xm<|(Ox i).t<|x _ m).1) QA
abbrev Mx X d:=let Z:=square d;(by let⟨z,_,f⟩:=Qx (nI (0,0)<|K Z X) (WG X Z) ZS;refine⟨z,λc=>?_⟩;rcases{i∈X|Z i=c}.eN with h|⟨i,hi⟩;simp[h];let⟨m,rfl⟩:=W hi;exact f _ QG:∃z,Wt.Cp X Z _)
end Cr.Wr
namespace Cr.Fl
open scoped Real
open Wt
variable{ι κ:Type*}{S:N ι}{f:κ->O}{x y:Q}{L M q d i j:R}{P:N O}{u:κ->Q}{s:Q}{I N:O}
def hH(s:Q)(p:O):=1+p.im+s*(1+p.re)
def Lv s d p:=nr d p+s*eS d p
lemma lh s d p:Lv s d p=d*hH s p:=by rw[Lv,hH,nr,eS];ring
def lV p(o:0<=s)(h:s<=1):=(by intro i H;let c:=eO p d _ H;let⟨e,T⟩:=nO p d _ H;rw[Lv];push_cast;exact⟨XB,Yk<|jo c.1 h⟩:IB P (2*d)<|Lv s d)
lemma sF(Y:0<=y)(h:⌊x⌋₊=⌊y⌋₊):x<=y+1:=by grind[Nz x,QN Y]
def BR(H:dk P)h D(c:I∈P)Y(p:⌊Lv s d I⌋₊=⌊Lv s d N⌋₊)(e:⌊eS d I⌋₊=⌊eS d N⌋₊):=let l:=sF (lV H h D _ Y).1 p;let T:=QN (nO H d _ c).1;let Z:=nr d N;let J:=Nz Z;by unfold Lv at l;exact Qh (by linarith[ll (sF ((eO H d _ c).1) e.s) h]:(⌊nr d I⌋₊:Q)<=⌊Z⌋₊+3)
def cJ H J(O:s<=1)(C:0<d)(Z:Cp P (square d) M):=(by
  intro j;let L:={z∈P|⌊Lv s d z⌋₊=j};let f(z):=(⌊eS d z⌋₊,⌊nr d z⌋₊%4);let o:#L<=#((fC<|2*d+1)×ˢ fC 4)*M:=by
    apply cB f
    · intro z A;let G:=(eO H d|>.d z (ZA A)).2;let B:=by dsimp at G;exact Qh G
      grind[Nat.mod_lt]
    intro a _;rcases{z∈L|f z=a}.eN with h|⟨x,g⟩;simp[h];exact D (w λy r=>let⟨m,e⟩:=W g;let⟨Y,l⟩:=W (W r).1;let c:=e.t (W r).2.s;by simp[f,Prod.mk.injEq]at c;let T:=BR H J O (W m).1 Y E c.1;let V:=BR H J O Y (W m).1 E c.1.s;exact ZD Y<|Ix c.1.s (F:⌊nr d y⌋₊=⌊nr d x⌋₊))<|Z<|square d x
  rw[Fa,Yc,Yc]at o;exact o.t<|v F:Cp P (λz=>⌊Lv s d z⌋₊)<|12*d*M)
variable{c:R×R}
def rt(c:R×R):=1+c.1+c.2
def sv(q i:R):=(i:Q)/q
def al q(u:R×R×R):=sv q u.1*rt u.2
lemma lK(H:i∈fC q):0<=sv q i/\sv q i<=1:=by let h:=XM H;rw[sv];exact⟨XB,(vO<|by exact_mod_cast F).2<|Qh h.le⟩
def RL(h:c∈FM d):rt c<2*d:=by grind[rt,FM]
def kS(W:0<q)(Z:d<=q):=show Cp _ (Lc d (al q)<|λu=>rt u.2) (5*q)by
 rintro⟨j,t⟩;let R:={u∈(fC q×ˢ FM d)|Lc d (al q) (λv=>rt v.2) u=(j,t)};let p(u)(J:u∈R):rt u.2=t:=by simpa[Lc]using JA UP (Qk J).2
 rcases R.eN with h|⟨u,J⟩;change#R<=_;simp[h];let Y:=RL<|ZH (Qk J).1;rw[p u J]at Y;let o:#R<=#(fC t×ˢ{i∈(fC q)|⌊sv q i*t⌋₊=j}):=Fo (λu=>(u.2.1,u.1)) (λv V=>let O:=p v V;let D:=JA QP (Qk V).2;by grind[rt,Lc,al]) λ⟨i,x,y⟩H⟨l,a,b⟩D e=>let T:=(p _ H).t (p _ D).s;by simp[rt]at T;simp at e⊢;omega
 rw[Fa,Yc]at o;exact o.t<|(by apply Wr.Pn;intro x p y Y;let e:=Nz<|sv q x*t;rw[((ZB p).t (ZB Y).s)]at e;let l:(sv q x*t)<=sv q y*t+1:=YA e<|(QN<|Ye (lK (Qk Y).1).1<|NH t);unfold sv at l;field_simp at l;exact_mod_cast(show(t:Q)*x<=t*y+q+t by linarith[NH (α:=Q) t]):_<=_).t F
def gL q i p:=π/32*hH (sv q i) p
def m(q j:R):=π/32*((j:Q)/q)
def De q(c:R×R)p:=m q c.2-gL q c.1 p
def MJ P q i c:=∑p∈P,U (rt c*gL q i p)
def rY d x:=∑k∈fC d,U (k*x)
def oK d x:=U x*(rY d x)^2
def RO q d P c:=∑p∈P,oK d (De q c p)
def mS q:=fC q×ˢ fC (64*q)
lemma BK d x:oK d x=∑z∈FM d,U (rt z*x):=by rw[FM,Zc,oK,sq,rY,Zl,T];refine nN rfl λj _=>?_;rw[T,T];refine nN rfl λk _=>?_;rw[<-ta,<-ta];congr 1;rw[rt];push_cast;ring
lemma Rq(H:dk P)(D:0<d)(l:d<=q)(h:Cp P (square d) M):(∑c∈mS q,‖RO q d P c‖^2)<=335544320*(q:Q)^2*#P*M*d^3:=by
 rw[mS,Zc];let e(i:R):(∑j∈fC<|64*q,‖RO q d P (i,j)‖^2)<=((64*q:R):Q)*d*∑z∈FM d,‖MJ P q i z‖^2:=by simp_rw[(λq d i j P=>(by simp_rw[RO,BK];rw[YF];exact nN rfl λz _=>by rw[MJ,mD,Zl,<-wI];refine nN rfl λp _=>?_;rw[tE,wv,<-ta];congr 1;rw[De,m];ring:RO q d P (i,j)=∑z∈FM d,conj (MJ P q i z)*(root (64*q)^rt z)^j))];simpa[Gj]using(kn (K:=64*q) (λz=>conj<|MJ P q i z) (λz Z=>(RL Z).te F)<|λt=>(Fo QP (by exact λj J=>(QV (W J).1).1) λ⟨u,v⟩e⟨x,y⟩l h=>by grind[rt]).t (Yc _).le)
 refine(ft<|λi _=>e i).t ?_;rw[<-T];exact(ll (by
  let o:IB (fC q×ˢ FM d) d<|λu=>rt u.2:=λu l=>⟨NH _,by dsimp;exact_mod_cast(RL E).le⟩;let V(u:R×R×R):MJ P q u.1 u.2=∑p∈P,wv d (al q u) (eS d p)*wv d (rt u.2) (nr d p):=by refine nN rfl λp _=>?_;rw[wv,wv,<-ta];congr 1;rw[gL,hH,al,eS,nr];field_simp;ring
  rw[<-Jo];simp_rw[V];exact(sy D H h (λu l=>let⟨h,e⟩:=lK<|ZE l;⟨bP,(jo bP e).t (o u l).2⟩) o<|kS F l).tq<|by push_cast;ring:_<=5242880*(#P:Q)*q*M*d^2) bP).tq<|by push_cast;ring
def bL P d:=∑p∈P,(#{y∈P|square d y=square d p})^3
def rU(H:dk P)(D:0<d)(p:d<=q)(e:Cp P (square d) M):(∑c∈mS q,‖RO q d P c‖^4)<=(6144:Q)^2*335544320*q^2*d^9*(#P:Q)*M^3:=by
 let W:=6144*(d:Q)^3*M;let Y:=RO q d P;let l(c)(h:c∈mS q):‖Y c‖^4<=W^2*‖Y c‖^2:=let o:‖Y c‖<=W:=(vu ..).t<|by simp[oK,Nk,To,OM,zw];exact(by
   let⟨l,o⟩:=lK<|(QV h).1;let g(j:R):=U<|-(j*m q c.2);let V(p):‖rY d<|De q c p‖=‖∑j∈fC d,g j*wv (2*d) (Lv (sv q c.1) d p) (↑(2*j:R))‖:=by rw[<-Gj<|rY ..,rY,mD];congr 1;refine nN rfl λj _=>?_;rw[tE,wv,lh,(rfl:g j=_),<-ta];congr 1;rw[De,gL];push_cast;field_simp;ring
   simp_rw[V];exact(Dn bP (lV H l o) (cJ H l o D e) (λj=>2*j) E ZS<|by intro i _;simp[g]).tq<|by rw[Yc];push_cast;ring)
  by rw[(B:(4:R)=2+2),Xw];exact uO (wW (nZ _) o _)<|qg _
 refine(ft l).t ?_;rw[<-T];exact(ll (Rq H D p e) bP).tq G
def n P q d c:=‖RO q d P c‖/(d:Q)
def Be P q d c:=∑p∈P,‖rY d<|De q c p‖^2
def Tz P(q j)c:Be P q (2^j) c<=(2:Q)^j*(#P+∑k∈fC j,n P q (2^k) c):=by induction j with
 |zero=>simp[Be,rY,U]|succ j h=>rw[Rr,Uw,Uw];refine(let d:=2^j;(by simp_rw[Be,n,(λd x=>(by rw[(λd x=>(by rw[jw,rY,sum_range_add,zm];congr 1;rw[rY,T];exact nN rfl λj _=>by rw[Dz,qm,ta]:rY (2*d) x=U (d*x)*rY d x+rY d x)),<-ox,Complex.normSq_add];simp[show U (d*x)*rY d x*conj (rY d x)=oK d x by rw[ku,(λ(d:R)(x:Q)=>(by rw[rY,mD,T,<-sum_range_reflect _ d,T];exact nN rfl λj J=>by rw[tE,<-ta,<-ta];grind[OV,qe]:U (d*x)*conj (rY d x)=U x*rY d x)),oK,sq,Mu],ox,To,OM];ring:‖rY (2*d) x‖^2=2*‖rY d x‖^2+2*(oK d x).re))];rw[sS,<-T,<-T,<-Complex.re_sum,Mu,vC _ bP];exact aa eF<|ll (Complex.re_le_norm _) ZS:_<=2*Be P q d c+(2:Q)*d*n P q d c)).t ?_;push_cast;exact Yk h
def tB(q:R)(c:R×R)p:=|(q:Q)*hH (sv q c.1) p-c.2|<=1
lemma Fs S(f:ι->Q)(l:∀i∈S,0<=f i):(∑i∈S,f i)^4<=(#S:Q)^4*∑i∈S,(f i)^4:=by rcases S.eN with h|h;simp[h];let⟨i,hi,o⟩:=Qx S f h;let e:=wW (sum_nonneg l) (ft o) 4;rw[Fq,nK,uw]at e;exact e.t<|ll (single_le_sum (f:=λi=>(f i)^4) (λ_ _=>XB) hi) ZS
def yp P d p:=#{y∈P|square d y=square d p}
def GR P d p:=xo 2<|yp P d p
def pr P(q d:R):=(6144:Q)^2*335544320*q^2*d^5*(8*bL P d)
def Aw(o:dk P)(h:0<d)(e:d<=q)(l:xo 2 #P<L):(∑c∈mS q,(n P q d c)^4)<=(L:Q)^5*pr P q d:=by let X:=(λa=>{p∈P|GR P d p=a});refine D (ft<|λc _=>(wW (by rw[n];positivity) ((by let H(p)(h:p∈P):GR P d p∈fC L:=XQ<|ko (YN<|YE.t eF) l;unfold n RO;rw[<-xv];refine vV ?_ bP;rw[<-Vw H _];exact vu ..:_<=∑j∈fC L,n (X j) q d c)) 4).t<|Fs _ _<|λi _=>by unfold n;positivity) ?_;rw[Yc,<-T,YF];refine D (ll (ft λj _=>(show(∑c∈mS q,(n (X j) q d c)^4)<=pr P q d by
 simp[n,div_pow,<-xv];apply(vF (bP:0<(d:Q)^4)).2;let o:dk<|X j:=λz Z=>o z<|ZA Z;refine(rU o h e (by intro t;rcases{i∈(X j)|square d i=t}.eN with h|⟨p,o⟩;simp[h];let⟨m,rfl⟩:=W o;rw[<-ZB m];exact(w<|UF _ YD).t (NV (B:1<2)<|yp P d p).le:Cp (X j) (square d)<|2^(j+1))).t ?_;let e:(#(X j):Q)*((2^(j+1):R):Q)^3<=8*bL P d:=Qh (let e (p)(o:p∈X j):2^(j+1)<=2*yp P d p:=by let⟨m,h⟩:=W o;rw[<-h,Uw];exact XZ<|Zp _ (XH ⟨p,E⟩).ne'
  let e:#(X j)*(2^(j+1))^3<=∑p∈X j,8*(yp P d p)^3:=by rw[<-uQ,<-Fq];exact ft<|λp o=>(Nw (e p o) 3).tq<|G
  by rw[<-T] at e;exact e.t<|XZ<|Xf YD);unfold pr;refine D (Iq ?_)<|uO (ll e<|by positivity) (by positivity);ring))<|by positivity) ?_;rw[Fq,Yc,nK];exact E
def SB P j:=∑k∈fC j,(2^k)^5*bL P (2^k)
def field P q j c:=∑k∈fC j,n P q (2^k) c
lemma ak(e:dk P)(p:q=2^j)(h:j<=L)(o:xo 2 #P<L):(∑c∈mS q,(field P q j c)^4)<=(L:Q)^9*(6144^2*335544320*q^2*(8*SB P j)):=D (ft λc _=>Fs (fC j) (λk=>n P q (2^k) c)<|λi _=>by rw[n];positivity)<|by rw[Yc,<-T,YF];let H(k:R)(l:k∈fC j):=Aw e bP ((NW bP (XM l).le).tq p.s) o;refine D (Yl (by exact_mod_cast Nw h 4:_<=(L:Q)^4) (ft H) bP bP) ?_;simp[SB,pr,Nat.cast_sum,aC,Ny,KN,T];exact E
lemma qA(e:0<=x)(Y:0<=y):(x+y)^4<=16*(x^4+y^4):=by rcases ka x y with h|h;exact(wW XB (XL:x+y<=2*y) 4).t<|YQ (XB:0<=x^4);exact(wW XB (XL:x+y<=2*x) 4).t<|YQ (XB:0<=y^4)
def Z P q c:=#(l (tB q c) P)
def OB P(e:q=2^j)c:(q:Q)^4*Z P q c^4<=4096*((#P:Q)^4+field P q j c^4):=let h:0<q:=e.s▸bP;let o:(q:Q)^2*Z P q c<=4*Be P q q c:=by unfold Z Be;rw[MO,<-nK,<-Fq];refine D (ft λp H=>by simpa only[rY,MZ,(by simp[U]:U 0=1),JK,Yu]using nR (by rw[zR,<-Yo (bP:(0:Q)<q),<-aM,show(q:Q)*De q c p=-(π/32)*(q*hH _ p-c.2)by unfold De gL m;field_simp;ring,aM,Ay,Yo bP];exact JW (Yk WR) bP<|(W H).2:q*|De q c p-0|<=_)) ?_;rw[<-T];exact ll (Zg YD<|by intros;positivity) hN
 let l:Be P q q c<=(q:Q)*(#P+field P q j c):=by rw[e,Ny,KN];exact Tz ..
 let z:0<=field P q j c:=by unfold field n;positivity
 by rw[<-uw];refine(wW bP (jN:(q:Q)*Z P q c<=4*(#P+field P q j c)) 4).t ?_;rw[uw];exact(ll (qA bP z) bP).tq G
def finish p(h:q=2^j)(J:j<=L)l:=by let e:=ft (s:=mS q)<|λc _=>OB P h c;rw[<-T,<-T,sS,Fq,nK]at e;rw[(by simp[mS]:#(mS q)=q*(64*q))]at e;exact_mod_cast e.t<|ll (aa eF<|ak p h J l) ZS
def Va(p:dk P)(h:q=2^j)(J:j<=L)(o:xo 2 #P<L):q^2*(∑c∈mS q,(Z P q c)^4)<=2^70*L^9*(#P^4+SB P j):=by apply YU<|A (by exact h▸bP:0<q) 2;rw[<-Mu,<-Xw];refine(finish p h J o).t ?_;rw[Za,Za _,Za];exact NJ ((Iq (G:4096*(q*(64*q)*#P^4)=(4096*64)*(q^2*#P^4))).t<|(v<|D (B:4096*64<=2^70)<|NQ _ (Nat.one_le_pow _ _ F:1<=L^9)).tq G) E
end Cr.Fl
open Cr.Wr (fq)
namespace Cr
namespace Wr
open Wt hiding PC
variable{P X:N O}{D:N Q}{n C T q p d M E t:R}
section
open Sm (WG)
def It H(B:1024<=T)(g:Wt.Cp X (square d) M)(x:d^2*M<=T*n):=show Pc X d (T^4) n by
 exact λk A f=>let⟨z,y⟩:=Mx X k;⟨_,y,by nlinarith[Nw ((Tf H g z).t<|by calc _<=(3*d)^2*M:=by gcongr;omega
  _<=_:=ZZ<|NB ((F:9<=T).t<|YW XD:9<=T^3) x:k^2*(WG X _ z)<=T^4*n) 2]⟩
def ET H B(o:0<d)x(A:d<=q^2)(b:Bn X d q T n)(y:Pc X d (T^4) n):=show Pc X (2*d) (T^4) n by
 intro k J h;by_cases U:k<d;exact y _ U h;let⟨z,Z⟩:=Mx X d;let⟨u,f⟩:=Mx X k;let m:=WG X (square k) u;let M:=WG X (square d) z;let W:m<=9*M:=by apply YU<|Qw h 2;refine(Tf H Z u).t ?_;calc _<=(3*k)^2*M:=by gcongr;omega
  _=_:=G
 exact⟨m,f,ZY ((XG:_<=(2*d)^3*(9*M)^2))<|ZY ((S<|let a:=b z;(by
  rcases a with a|a;apply YU o;calc _<=T^600*(4*n^2):=ZZ<|Nw a 2
   _<=_:=v x;exact ZX<|ZY ((ZT A:d*(d^2*M^2)<=_))<|(Nw a 2).tq G:_<=4*n^2):648*(d^3*M^2)<=_))<|v<|(XD:2592<=((1024:R)^4)^2).t<|Nw (Nw B 4) 2⟩
def HA h S(x:1024<=T)(A:lg n<=T)(g:Pc X d (T^4) n)f(o:d<=n):=show HI X d T n from(Hg h S bP g f<|o.t (NV F n).le).t<|(v<|v (let B:=Nw x 3;jN:8388608*(lg n+1)<=T^4)).tq G
def AE X d q T n:=∀k≤d,k<=q->∀z,k^2*WG X (square k) z<=T^301*n
def AE.m(H:dk X)(y:1024<=T)(b:Bn X d q T n)(g:AE X d q T n):AE X (2*d) q T n:=by intro k x o z;by_cases U:k<=d;exact g _ U o z;let⟨w,W⟩:=Mx X d;let M:=WG X (square d) w;calc _<=_:=Tf H W z
 _<=(5*d)^2*M:=by gcongr;omega
 _=25*(d^2*M):=G
 _<=_:=S<|by rcases b w with e|e;exact e;calc _<=_:=by rw[sq];gcongr;omega
  _<=_:=e
  _<=_:=by gcongr;exact NQ _<|A F _
 _=50*(T^300*n):=G
 _<=_:=(v (F:50<=T)).tq G
lemma SU.sf(h:SU P D n C p q T E)(A:T^600<=d)(o:d<=q^2)(H:q^2<=n)(S:X⊆P)(x:dk X)(B:Pc X d (T^4) n)(J:AE X d q T n):∃Y⊆X,T^3*#X<=T^3*#Y+n/\Pc Y (2*d) (T^4) n/\AE Y (2*d) q T n:=let g:=h.bg;let f:=Xt bP A;let Y:=X\bA X d q T n;let y:Y⊆X:=Yd;let G:=λz a=>x z<|y a;let b:=Km X d q T n;⟨Y,y,by rw[<-(Kq<|KF ..:#Y+#(bA X d q T n)=#X),Za];exact Nj (h.fw f o S x<|HA x ((w S).tq h.b.iE) g h.e B f F).le _,ET G g f A o b<|λk g f=>let⟨M,o,g⟩:=B k g f;⟨M,λc=>(w XG).t<|o c,g⟩,AE.m G g b<|λk f g z=>(XZ<|w<|UF _ y).t<|J k f g z⟩
end
structure YS(P:N O)(n T q:R):Prop where
 x:∃X⊆P,dk X/\n<=T*#X/\∃s M:R,T^600<=s/\s<=q^2/\Wt.Cp X (square s) M/\s^2*M<=T*n
structure RM(P:N O)(n T q:R):Prop where
 finish:∃X⊆P,dk X/\n<=2*T*#X/\AE X q q T n/\HI X (q^2) T n
end Wr
namespace Mo
open Fl
open Wt hiding PC
variable{P X Y U V:N O}{D E:N Q}{x y z:O}{n m r q d i j T:R}{c:R×R}
def iX(d:R)u:=⌊(d:Q)*u⌋₊
def LD(E:N Q)d j:={u∈E|iX d u<=j+2/\j<=iX d u+2}
def Tu E d T n:=∀j,d*fq d E j<=T*n
def tT(X:N O)(d:R):=∀x∈X,∀y∈X,(d:Q)*‖x-y‖<=2
lemma Bi(h:tT X d)(g:x∈X)(l:y∈X):iX d ‖z-x‖<=iX d ‖z-y‖+2:=Wr.Ff bP<|by push_cast;linarith[ll (Lt ((Yb _).t<|AW ..)<|by rw[show z-x-(z-y)=y-x by abel])<|NH d,h y l x g]
structure Pm(T n:R):Prop where
 bg:1024<=T
 e:lg n<=T
 hH:T^2<=n
lemma cS(h:Pm T n)(g:m<=n^2):mC 2 m<=T^12:=let u:=Lt (B:16*Cs.pr 2*8<=1024^9)<|ZQ h.bg;by exact ZW<|ZY ((ZU<|ZQ<|by rcases zo m with rfl|hp;simp[lg];have:=h.bg;omega;refine IX hp.ne'<|ko g ?_;rw[MO 2 T,wU];exact aw (Xt (NV (B:1<2) n)<|NW L h.e) L:_<=16*Cs.pr 2*(2*T)^3)) (ZT u:_<=T^9*T^3)
lemma lY(h:Pm T n)(o:0<d)(p:d^2*#X<=T*n)(u:Tu E d T n)(J:tT X d)(W:x∈X)(a:∀y∈Y,2<=dg X E y)(v:∀y∈Y,iX d ‖y-x‖=j):d^6*(∑y∈Y,dg X E y^4)<=T^17*n^4*#X:=by let m:=5*T*n/d;let O:m<=n^2:=(Jk ..).t<|(Zj<|(Zj<|Zz h.bg).t<|(sq _).ge.t h.hH).tq (sq n).s;let f(y)(m:y∈Y):=(by unfold dg nG LD;congr 1;ext y;rw[FN];grind[Bi]:dg X (LD E d j) y=dg X E y);let H:=Pt.g (by rw[JN o,MO];exact(Zj<|NS (XD:2≠0) d).t<|p.t<|by rw[Mu];exact NI _ XD) (by rw[OM,JN o,MO];exact(let b:=u;by
 let L:=LD E d j;let J(u)(_:u∈K (iX d) L):d*#{z∈L|iX d z=u}<=T*n:=(S<|w<|UF _ YD).t<|b u;let f:=Ur _ _ J;rw[<-VF,fF,Yi QG]at f;exact f.t<|(Zj<|by refine Wr.sR (M:=4) λu O v W=>?_;apply ZK O;intro x H;apply ZK W;intro y a;let⟨g,l⟩:=ZB H;let⟨o,p⟩:=ZB a;omega).tq G):_<=1*m) (B:=Y) QG;calc _<=_:=S<|(Iq<|nN rfl QG).t<|H.t<|Zj<|Zj<|cS h O
 _=_:=G
 _<=T^12*(5*T*n)^2*(T*n)^2*#X:=Zj<|NB (S<|Nw (Uv ..) 2)<|Nw p 2
 _=25*T^16*n^4*#X:=G
 _<=T*T^16*n^4*#X:=by gcongr;have:=h.bg;omega
 _=_:=G
def fH(h:Pm T n)(l:0<d)w v(H:∀r∈E,r<=2)(o:tT X d)(u:∀y∈Y,2<=dg X E y):=show d^5*(∑y∈Y,dg X E y^4)<=T^18*n^4*#X by rcases X.eN with f|⟨x,p⟩;simp[f,dg,nG];apply YU l;rw[<-Mu,<-Uw,<-Vw (λy m=>(let z:=y;let a:=p;show iX d ‖z-x‖∈fC (5*d)by let⟨y,p⟩:=XE<|Xt bP<|u y m;let g:(iX d ‖z-y‖:Q)<=d*2:=(QN bP).t<|ll (H _ (W p).2)<|NH _;let J:=Qh g;grind[Bi o a (ZA p) (z:=z)])) _,VF];refine(Ur _ _<|λj _=>lY h l w v o p QA<|λy m=>(W m).2).t ?_;rw[Yc];exact(Zj<|Zj<|show 5<=T by have:=h.bg;omega).tq G
def cV(X:N O)d c:={p∈X|square d p=c}
lemma iL D d X y c:cV (nG X D y) d c=nG (cV X d c) D y:=by ext;simp[cV,nG,and_right_comm]
def uc(h:X⊆P)(d)(f:O->R):(∑c∈K (square d) P,∑x∈cV X d c,f x)=∑x∈X,f x:=Vw QG _
abbrev eu(h:X⊆P)(d):=by simpa using uc h d<|λ_=>1
abbrev bj(g:X⊆P)(d):=let Q:=cV X d;(by
 refine Eq.trans ?_<|uc g d<|λx=>(yp X d x)^3;refine nN rfl λc _=>?_;let f(x)(h:x∈Q c):yp X d x=#(Q c):=by rw[yp,ZB h];rfl
 rw[nN rfl QA,Fq,uQ];ring:(∑c∈_,#(Q c)^4)=Fl.bL X d)
lemma Rb X E(d)y:Fl.bL (nG X E y) d=∑c∈K (square d) X,dg (cV X d c) E y^4:=by rw[<-bj<|show nG X E y⊆X from YD];simp_rw[iL];rfl
lemma RG X E(d)y:dg X E y=∑c∈K (square d) X,dg (cV X d c) E y:=by rw[dg,<-eu (show nG X E y⊆X from YD) d];simp_rw[iL];rfl
abbrev Ws h l p o b t Y:=let V:=dg X E;(let f y:=2<=V y;by rw[<-Zr Y f _,Za];exact NJ (fH h l p o b t QG)<|S<|Lt (ft λy m=>have:¬2<=V y:=QG;by interval_cases V y<;>simp)<|Xf YD:d^5*(∑y∈Y,V y^4)<=T^18*n^4*#X+d^5*(∑y∈Y,V y))
def EE(h:Pm T n)(f:0<d)(l:d^5<=n)(H:#X<=n)(p:dk X)(o:∀c,d^2*#(cV X d c)<=T*n)(g:Tu E d T n)(b:∀r∈E,r<=2)(a:#E<=T*n)(u:∀y∈Y,2<=dg X E y):d^5*(∑y∈Y,Fl.bL (nG X E y) d)<=T^19*n^5:=let J:=h.bg;let Z:=T^18;let e:2*T^2<=Z:=calc _<=T*T^2:=by gcongr;omega
 _=T^3:=G
 _<=_:=NW F B;(by let u(c:R×R):tT (cV X d c) d:=λx f y g=>Wr.cQ p (ZA f) (ZA g)<|(ZB f).t (ZB g).s;let l:=ft (s:=K (square d) X) λc _=>Ws h f (o c) g b (u c) Y;rw[<-VF,sS,<-VF,eu<|Subset.refl _,<-VF,YF]at l;simp_rw[<-Rb]at l;rw[YF]at l;simpa[<-Rb,<-RG]using l:_<=Z*n^4*#X+d^5*(∑y∈Y,dg X E y)).t<|by calc
 _<=Z*n^4*n+n*(2*n^2*(T*n)^2):=NJ (S H)<|NB l<|(by
  unfold dg nG;rw[SW Y X _];let h(x:O)(_:x∈X):#{y∈Y|‖y-x‖∈E}<=#E*(#X*#E*2):=cB _ (λ_ m=>(W m).2) λr _=>(w<|UF _ YD).t<|by simpa using Cs.z u x r
  exact(Ur _ _ h).tq G:_<=2*#X^2*#E^2).t XG
 _=(Z+2*T^2)*n^5:=G
 _<=(T*Z)*n^5:=v jN
 _=_:=G
structure Rg(X:N O)(E:N Q)(T n q j:R):Prop extends Pm T n where
 s:q=2^j
 fT:q^5<=n
 o:j<=T
 cJ:#X<=n
 dk:Wt.dk X
 u:∀i<j,∀c,(2^i)^2*#(cV X (2^i) c)<=T*n
 h:#E<=T*n
 Ln:∀r∈E,r<=2
 p:∀i<j,Tu E (2^i) T n
def Rg.b(h:Rg X E T n q j)(g:∀y∈Y,2<=dg X E y):q^2*(∑y∈Y,∑c∈mS q,(Fl.Z (nG X E y) q c)^4)<=T^37*n^5:=by let J:=h.bg;let o(y:O):xo 2 #(nG X E y)<T:=ko (YN<|YE.t h.cJ)<|h.e;let f:=ft (s:=Y)<|λy _=>Va (λp H=>h.dk p<|ZA H) h.s h.o<|o y;rw[<-VF,<-VF,sS]at f;refine f.t ?_;calc
 _<=T^7*T^9*(T^20*n^5+T^20*n^5):=NB (v<|(B:2^70<=1024^7).t<|Nw J 7)<|NJ ((by
  let g:=fH h.toPm (B:0<1) (by simpa using h.cJ.t<|NI _ bP) (λi=>by rw[OM];exact YE.t h.h) h.Ln (λx u y g=>by simp;exact(Zu ..).t<|YA (h.dk x u)<|h.dk y g) g;rw[OG,OM]at g;exact g.t<|(S h.cJ).tq G:_<=T^18*n^5).t<|v<|NW bP F)<|let g (k)(f:k∈fC j):∑y∈Y,(2^k)^5*Fl.bL (nG X E y) (2^k)<=T^19*n^5:=by rw[<-VF];let V:=XM f;exact EE h.toPm bP ((Nw ((NW B V.le).tq h.s.s) 5).t h.fT) h.cJ h.dk (h.u _ V) (h.p _ V) h.Ln h.h g
  by unfold SB;rw[YF];exact(Ur _ _ g).t<|(v<|(Yc _).le.trans h.o).tq G
 _<=_:=ZZ (by gcongr;omega:2*T^36*n^5<=T*T^36*n^5)
variable{f:MC}{G:N MC}{t:Qd}
def dm X E t:={y∈(Bk X t)|t∈qd (nG X E y)}
def pQ X q c:=l (tB q c) X
def lf X E:=b0 (qd X)<|dm X E
def gD(l:y∈lf X E):2<=dg X E y:=let⟨t,_,h⟩:=Xj l;ot<|ZE (QV (W h).2).1
abbrev Rg.a(h:Rg X E T n q j):=let Q:=dm X E;show _<=_ by let l:=h.b<|λ_ m=>gD m;rw[YF]at l;exact(S<|ft<|λc _=>(by let J:=qd<|pQ X q c;let u(t)(l:t∈J):Q t⊆lf X E:=λ_ m=>Xk ⟨t,Ns.qS (KF ..) l,m⟩;let v(y):WG J Q y<=Fl.Z _ q c^4:=Lt (w λz h=>let h:=W h;Ns.aq (qn h.1)<|λx p=>QH ⟨Ns.Ps (W h.2).2 p,(W<|Ns.Ps h.1 p).2⟩)<|ql _;let o:=ft (s:=lf X E) λy _=>v y;rw[oa]at o;exact Lt (Iq<|nN rfl λt l=>by rw[Uq.2<|u _ l]) o:(∑t∈qd<|pQ X q c,#(Q t))<=_)).t l
def Cw P T n:=∀r:R,∀G:N MC,(∀f∈G,Mt.UN f)->(∀f∈G,2<=Ht P P f)->(∀f∈G,n<=r^2*Ht P P f)->#G<=T*r^9
def yr(k:1024<=T)(K:T^53<n)(Q:#P=n)(F:Cw P T n)(Z:#V<=T^50*n)(v:∀f∈G,Mt.UN f)(C:∀f∈G,n<=2*T*#(ig (nv f) P∩V)):#G<=T^531:=by
 let U f:=ig (nv f) P;let r:=2*((2*T)^2*T^50);let R:r<=T^53:=(Iq (JR:r=8*T^52)).t
 <|(Zj (XO:8<=T)).tq JR;rcases G.eN with w|h;simp[w];let W(f)(m:f∈G):#(U f)<=n:=((ic (v f m).nv P).t Q).le;let⟨f,J,hw⟩:=Sw.RW h<|pC XO Z W C;let L:={g∈G|n<=r*#(U f∩U g)};let a g:=comp f<|nv g;let l:=v _ J;let O(g)(b:g∈L):Mt.UN<|a g:=l.comp (v _ QG).nv;let o(g)(b:g∈L):n<=r*Ht P P (a g):=((by unfold U a Ht;rw[<-iI l,iR l,iC,OY]:#(U f∩U g)=Ht P P (a g)))▸(Qk b).2;let H:=by apply F;exact λu p=>ZK p λg m=>O _ m;intro u p;apply ZK p;exact λg m=>let C:=o _ m;Ez (XO:r*1<r*Ht P P (a g));intro u p;obtain⟨g,m,rfl⟩:=QJ p;exact(o _ m).t<|Zj<|YW B
 rw[Fj<|λg mg M A e=>Ii QG QG<|oj l e]at H;exact hw.t<|(NB R<|H.t<|S<|ZQ R).tq JR
def mI(X:N O)(E:N Q)x:={y∈X|‖y-x‖∉E}
structure PL(X:N O)(E:N Q)(T n:R):Prop where
 mY:n<=T*#X Vm:∀x∈X,8*T*#(mI X E x)<=n
def Tx(h:PL X E T n)(o:U⊆X)u:=let L:=b0 U<|mI X E;by change n<=2*T*#(X\L);linarith[(Lt (S UL)<|by rw[VF];exact(Ur _ _<|λx J=>h.Vm x<|o J).t<|v u:8*T*#L<=4*n),h.mY,NU T<|GB (s:=X) (t:=L)]
lemma k(h:PL X E T n)(b:X⊆P)(o:t∈qd X)(p:f∈fx X t):n<=2*T*#(ig (nv f) P∩dm X E t):=let⟨u,a⟩:=(mf<|qn o).1 p;let U:=K (At f)<|Ns.Pn t;(Tx h ((by simp[U,Ns.Pn,sN,sn,sD]:U=Ns.Pn (sN f t))▸Ns.Ps a)<|Xd.trans<|by
 grind[Ns.Pn]).t<|S<|Fo _ (λy l=>let H:=Xr l;jF.2 ⟨QF _<|b H.1,QH ⟨Xk ⟨_,QG,QF _ H.1⟩,Ns.aq (qn o) λx v=>ZD (Ns.Ps o v)<|by rw[<-pR u,rO u];exact Uy λe=>H.2<|Xk ⟨_,QF _ v,QH QG⟩⟩⟩) (inj u.nv).injOn
abbrev bound O u(H:#P=n)p w(h:PL X E r n)(v:r<=T)(o:t∈qd X)b:=yr O u H p b (λ_ l=>((mf<|qn o).1 l).1)<|λ_ l=>(k h w o l).t<|Zj<|S v
def nt X q T c:={t∈(qd<|pQ X q c)|T^531<#(fx X t)}
abbrev fw(h:Rg X E T n q j)O(p:#P=n)v H w(R:r<=T):=let J:=nt X q T;(by let o(c):#(J c)*(T^50*n)<=∑t∈qd _,#(dm X E t):=Lt (lower (J c) (λt=>#(dm X E t)) λt l=>og λu=>(W l).2.ng<|bound h.bg O p v H w R (Ns.qS YD (W l).1) u.le)<|Xf YD;let l:=ft (s:=mS q) λc _=>o c;rw[<-Zl]at l;let b:=h.bg;let:0<n:=F;apply YU (bP:0<T^37*n);linarith[(ZU l).t h.a]:T^13*q^2*(∑c∈mS q,#(J c))<=n^4)
end Mo
namespace Vl
open Fl
open Wt hiding PC
variable{P X Y:N O}{D E:N Q}{k n H q d j C T:R}{c:R×R}{t:Qd}
open Mo
structure BJ(P X:N O)(D:N Q)(n C T q j:R):Prop where
 b:Dt P D n C
 sub:X⊆P
 UN:dk X
 bg:1024<=T
 e:lg n<=T
 coeff:C<=T
 z:n<=T*#X hH:(T^500)^53<n
 s:q=2^j
 fT:q^5<=n
 i:∀d≤q,∀c,d^2*#(cV X d c)<=T*n
 HA:Wr.HI X (q^2) T n
lemma base(G:Dt P D n C)(J:1024<=T)(L:lg n<=T)(w:C<=T)(B:(T^500)^53<n)(Q:q=2^j)(S:q^5<=n)(u:k^301<=T)(l:2<=k)(h:Wr.RM P n k q):∃X,BJ P X D n C T q j:=let⟨X,K,O,U,z,f⟩:=h.finish;have o:=(v l).t<|(sq _).ge.t<|(NW F F).t u;⟨X,G,K,O,J,L,w,U.t<|v o,B,Q,S,λd p c=>(z _ p p c).t XG,Lt f<|v<|ZQ (F:k<=T)⟩
namespace BJ
variable(h:BJ P X D n C T q j)
include h
def u:#X<=n:=(w h.sub).tq h.b.iE
lemma pos:0<T:=Zz h.bg
def Np:0<n:=zL h.hH
def cy:#D<=T*n:=h.b.ma.t<|v h.coeff
def o:j<=T:=by let l:=YN (b:=2)<|h.s.ge.t<|(YW L).t h.fT;rw[VK L]at l;exact l.t<|(Nc _).t h.e
end BJ
def LV q j:=nI (q^2)<|K (λi=>2^i)<|fC j
def Gc(D:N Q)n T q j:={r∈D|r<=2/\∀d∈LV q j,d*fq d D (iX d r)<=T^500*n}
def LO(X:N O)(E:N Q):={z∈(X×ˢ X)|LK z∉E}
def Rj(X:N O)D n T d:={z∈(X×ˢ X)|¬Wr.tz d (T^10) n D z}
abbrev cI h:=let K:=Gc D n T q j;(by intro l;rcases{r∈K|iX d r=l}.eN with o|⟨r,u⟩;change d*#{r∈K|iX d r=l}<=_;simp[o];let⟨p,rfl⟩:=W u;exact(S<|w<|UF _ YD).t<|(ZB p).2 _ h:Mo.Tu _ d (T^500) n)
def lZ(l:j<=T)(o:2<=T):#(LV q j)<=T^2:=(je ..).t<|let h:#(K (λi=>2^i)<|fC j)<=T:=Xd.trans<|(Yc _).le.trans l;jN
namespace BJ
def f(h:BJ P X D n C T q j):T^183*#(LO X<|Gc D n T q j)<=n^2:=by apply YU<|A h.pos 2;let l:=Ur _ _<|λd o=>(let o:=Wr.wD (F:=Rj X D n T d) (h.cy.t<|Zj<|YW B) h.Np (Lt (by rcases Ym.1 o with rfl|e;exact h.HA;obtain⟨i,m,rfl⟩:=QJ e;let o:2^i<=q:=(NW L (XM m).le).tq h.s.s;exact Wr.HA h.UN h.u h.bg h.e (λd w l=>let⟨z,O⟩:=Wr.Mx X d;let m:=#(cV X d z);⟨m,O,let p:=Nw ((h.i d (w.le.trans o) z).t<|v<|YW B:d^2*m<=T^4*n) 2;by rw[uw,uw,<-wU]at p;exact(v<|NW l (B:3<=2*2)).t p⟩) L<|o.t<|(NS B _).t h.fT)<|Zj<|Nw (YW B) _) YD<|λ_ m=>(W m).2;jN:T^185*#(Rj X D n T d)<=n^2);rw[<-VF]at l;rw[<-Mu,<-Xw];exact(S<|(w<|λz v=>let⟨m,e⟩:=W v;let⟨a,b⟩:=QV m;by by_contra u;apply e;refine QH ⟨(h.b.cQ _ (h.sub a) _<|h.sub b),(Zu ..).t<|by linarith[h.UN z.1 a,h.UN z.2 b],λd o=>?_⟩;let l:Wr.tz d (T^10) n D z:=Uy λg=>u<|Xk ⟨d,o,ZD m g⟩;rw[Wr.tz] at l;rw[<-wU] at l;exact l).t UL).t<|l.t<|Zj<|lZ h.o<|Zz h.bg
end BJ
lemma Mn X E:(∑x∈X,#(mI X E x))=#(LO X E):=by change _=#{z∈(X×ˢ X)|‖z.1-z.2‖∉E};rw[FW,Zc,YF];simp[mI,FW]
lemma Ku(v:0<n)(f:1024<=T)(w:n<=T*#X)(u:T^4*#(LO X E)<=n^2):∃Y⊆X,PL Y E (T^2) n:=by
 let A:={x∈X|n<8*T^2*#(mI X E x)};let p:=by let l:=lower A _<|λx o=>(ZB o).le;rw[<-VF]at l;exact l.t<|S<|(Xf QG).tq<|Mn X E
 let B:2*T*#A<=n:=let l:2*T*(8*T^2)<=T^4:=ZZ (by gcongr;omega:16*T^3<=T*T^3);jN;exact⟨X\A,Yd,by nlinarith[Kq<|show A⊆X from YD],λx o=>let⟨m,e⟩:=Xr o;(S<|fc<|UF _ Yd).t<|og QA⟩
namespace BJ
def p(h:BJ P X D n C T q j)(o:Y⊆X):Rg Y (Gc D n T q j) (T^500) n q j:=have l:T<=T^500:=YW B;⟨⟨h.bg.t l,h.e.t l,(NW (A h.pos 500) F).t h.hH.le⟩,h.s,h.fT,h.o.t l,(w o).t h.u,(λz J=>h.UN _<|o J),λi f c=>(S<|w<|UF _ o).t<|(h.i _ ((NW B f.le).tq h.s.s) c).t<|v l,YE.t<|h.cy.t<|v l,λ_ m=>(W m).2.1,λi f=>cI<|Yt<|QF _<|XQ f⟩
end BJ
structure Sc(X:N O)(E:N Q)(n T q:R):Prop where
 bg:1024<=T
 e:lg n<=T
 fT:q^5<=n
 Wi:T^40<=q
 UN:dk X
 iE:#X<=n
 z:n<=T^2*#X i:∀d≤q,∀c,d^2*#(cV X d c)<=T*n
 h:#E<=T*n
 qt:Mo.Tu E (q^2) (T^500) n
 LO:T^183*#(Vl.LO X E)<=n^2
 hH:(T^500)^53<n
 f:∀u≥T^500,u^53<n->u^13*q^2*(∑c∈mS q,#(nt X q u c))<=n^4
def Sc.r(h:Sc X E n T q):T^100*q^2*(∑c∈mS q,#(nt X q (T^500) c))<=n^4:=(v<|v<|(NW (by have:=h.bg;omega) F).t<|YW B).t<|h.f _ eF h.hH
def Gx(h:Rg X E T n q j)(o:T<=H)(v:H^53<n):Rg X E H n q j:=let p:=nA n o;⟨⟨h.bg.t o,h.e.t o,(NW (Zz h.bg) L).t v.le⟩,h.s,h.fT,h.o.t o,h.cJ,h.dk,λi f c=>(h.u _ f c).t p,h.h.t p,h.Ln,λi f l=>(h.p i f l).t p⟩
end Vl
namespace Bl
open Fl
open Wt hiding PC
variable{X Y:N O}{E:N Q}{x y:O}{n r q T:R}{c:R×R}
open Mo
variable{M:N<|R×R}{u v:R}
open Vl
def fR(T:R)r:=1<=(T:Q)^20*r
def dP E T:=l (fR T) E
lemma pS:pQ X q c⊆X:=YD
def cv(h:tB q c x)(l:tB q c y):|Lv (Fl.sv q c.1) q x-Lv (Fl.sv q c.1) q y|<=2:=by rw[lh,lh,<-Yh _ _ (c.2:Q)];exact(js ..).t<|(aa h l).t hN
def nC P(o:c∈mS q)(l:x∈pQ X q c)(H:y∈pQ X q c)(p:⌊eS q x⌋₊=⌊eS q y⌋₊):=(by let⟨L,U⟩:0<=Fl.sv q c.1/\Fl.sv q c.1<=1:=(by rw[Fl.sv];exact⟨bP,Dh (Qh (XM (QV o).1).le) bP⟩);let O:=(Xm<|cv (ZB l)<|ZB H).2;apply Wr.Ff (nO P q _<|pS l).1;unfold Lv at O;grind[ll (sF ((eO P q _<|pS l).1) p.s) L]:_<=⌊nr q y⌋₊+3)
def CZ P O(o:Y⊆pQ X q c)(S:∀i,q^2*#(cV X q i)<=T*n):=(by
 let f(i:C0):=(⌊eS q i⌋₊,⌊nr q i⌋₊%4);let N:=K (λi=>⌊eS q i⌋₊) Y×ˢ fC 4;let k(i)(B:i∈Y):f i∈N:=QG;let A(i)(_:i∈N):q^2*#{p∈Y|f p=i}<=T*n:=by rcases{p∈Y|f p=i}.eN with h|⟨x,j⟩;simp[h];exact D (XZ<|w λy C=>let e:=W j;let⟨p,h⟩:=W C;let l:=e.2.t h.s;by simp[f,Prod.mk.injEq]at l;let H:=nC P O (o e.1) (o p) l.1;let g:=nC P O (o p) (o e.1) l.1.s;exact QH ⟨pS<|o p,Ix l.1.s (F:⌊nr q y⌋₊=⌊nr q x⌋₊)⟩)<|S<|square q x
 let l:=Ur _ _ A;rw[<-VF,fF,Yi k]at l;rwa[show#N=#(K (λi=>⌊eS q i⌋₊) Y)*4 by simp[N],Mu]at l:q^2*#Y<=#(K _ Y)*(4*(T*n)))
section
variable(h:Sc X E n T q)
include h
lemma pos:0<T:=Zz h.bg
lemma ma(l:u<=1024:=by decide):u<=T:=l.t h.bg
lemma up(l:u<=v:=by decide):T^u<=T^v:=NW (pos h) l
lemma qs:0<q:=(A (pos h) _).te h.Wi
def Np:0<n:=(A (qs h) _).te h.fT
lemma oa:q*n<=T^2*∑c∈mS q,#(pQ X q c):=by unfold pQ;rw[SW];exact(S h.z).t<|by rw[Xu,MO q];exact S<|lower X _<|λx o=>let l:=o;let f(i:R):=(i,⌊Lv (Fl.sv q i) q x⌋₊);(Yc q).ge.t<|Fo f (λi H=>let o:=XM H;let h:=lV (d:=q) h.UN (s:=Fl.sv q i) (by rw[Fl.sv];positivity)<|Dh (Qh o.le) P;let p:=let B:=(h.d _ l).2;by dsimp at B;exact Qh B
 ZD (Xa QG)<|by simp[tB,f,<-lh];rw[an<|XY<|QN (h _ l).1];grind[Nz<|Lv (Fl.sv q i) q x])<|λ_ _ _ _ e=>QG
abbrev uP o:=(by
 apply YU<|qs h;rw[<-Mu,<-sq];exact(CZ h.UN o (Subset.refl _)<|h.i q eF).t<|(Zj<|by refine D (w ?_) (Yc _).le;intro z W;apply ZK W;intro i H;let l:=((eO h.UN q).d _<|pS H).2;dsimp at l;let O:=Qh l;grind[qs h]).t<|(Iq (G:3*q*(4*(T*n))=12*(q*T*n))).t<|(Zj<|ma h).tq G:q*#(pQ X q c)<=T^2*n)
def nR X q T c x:={y∈(pQ X q c)|¬fR T ‖y-x‖}
abbrev nB(l:T<=u)(o:u^40<=q)C x:=let V:=nR X q u c x;show u^18*q*#V<=n by
 let Y:=V;let O(y)(k:y∈Y):(u:Q)^20*|y.re-x.re|<=1:=(ll (by simpa using Hx<|y-x) P).t<|kg (W k).2;let H:u^20*#(K (λi=>⌊eS q i⌋₊) Y)<=4*q:=by
  refine(Wr.Pn _ (d:=2*q) ?_).t jN;intro i g j J;apply ZK g;intro a A;apply ZK J;intro b D;let p:=QN (eO h.UN q _<|pS<|ZA A).1;let B:=Nz<|eS q b;let L:=(P:0<=(u:Q)^20);let S:(u:Q)^20*⌊eS q a⌋₊<=(u:Q)^20*⌊eS q b⌋₊+2*q+(u:Q)^20:=by unfold eS at*;linarith only[ll (by linarith only[O a A,O b D,ll (Yb<|a.re-x.re) L,ll (gB<|b.re-x.re) L]:(u:Q)^20*(a.re-b.re)<=2)<|NH q,ll p L,ll B.le L]
  exact Qh S
 let F:=(pos h).te l;let z:=qs h;apply YU (P:0<u^2*q);let Z:=NU (u^20)<|CZ h.UN C (show Y⊆pQ X q c from YD)<|λi=>(h.i q eF i).t<|Zj l;let N:=4*(u*n);rw[<-Mu (u^20) _ N]at Z;exact(Iq G).t<|Z.t<|(Zj H).t<|(Iq (G:4*q*N=16*(q*u*n))).t<|(Zj<|(Bl.ma h).t l).tq G
end
def aO(q:R)(c:R×R)(x:O):=q*x.im+c.1*x.re
lemma Ul(l:0<q)c x:Lv (Fl.sv q c.1) q x=aO q c x+(q+(c.1:Q)):=by rw[lh];rw[Fl.sv,Fl.hH,aO];field_simp;ring
def Tl(h:0<q)l(o:tB q c y):=(by simpa[Ul h,Qq]using cv l o:|aO q c x-aO q c y|<=_)
variable(h:Sc X E n T q)
include h
def shared(o:T<=u)(g:u^40<=q)(S:M⊆mS q)(O:∀c∈M,tB q c x)(k:∀c∈M,tB q c y)(F:fR u ‖x-y‖):#M<=u^21:=by
 let C:=x.re-y.re;let N:=(pos h).te o;let D:#(K QP M)<=16*u^20+1:=by refine Wr.sR λi H j J=>?_;apply ZK H;intro c m;apply ZK J;intro d l;let e:=O _ m;let L:1<=4*(u:Q)^20*|C|:=(by
  let O:0<(q:Q):=by exact_mod_cast qs h
  apply Zf _ O;linarith only[show(4:Q)*u^20<=q by exact_mod_cast((Zj<|(Bl.ma h).t o).t<|(Uw u 20).ge.t<|(NW N (by decide:21<=40)).t g),ll (show(q:Q)*‖x-y‖<=2+2*q*|C|by
   let H:=XM (QV<|S m).1;let h:=Jx<|x-y;rw[Kx,Nx]at h;let o:(q:Q)*|x.im-y.im|<=2+q*|C|:=by
    conv_lhs=>lhs;rw[<-an<|NH (α:=Q) q]
    rw[<-aM,show(q:Q)*(x.im-y.im)=aO q c x-aO q c y-c.1*C by unfold aO;ring];refine(js ..).t<|aa (Tl (zL H) e<|k c m) ?_;rw[aM,an<|NH _];exact XG
   linarith only[o,ll h<|NH q]) (by positivity:0<=(u:Q)^20),ll F O.le]);exact_mod_cast(show(c.1:Q)<=d.1+16*(u:Q)^20 by linarith only[Yb<|(c.1:Q)-d.1,ll ((by rw[<-aM,show((c.1:Q)-d.1)*C=(aO q c x-aO q c y)-(aO q d x-aO q d y) by unfold aO;ring];exact(js ..).t<|(aa (Tl (qs h) (O _ m)<|k _ m)<|Tl (qs h) (O _ l)<|k _ l).t<|by norm_num):|(c.1:Q)-d.1| *|C|<=4) (P:0<=(u:Q)^20),ll L<|Xb<|(c.1:Q)-d.1])
 let L:#M<=#(K QP M)*3:=cB QP QG λw _=>let I:={z∈M|z.1=w};have H:Ij UP (↑I:SZ<|R×R):=λa p b r=>Ix<|(W p).2.t (W r).2.s;by change #I<=3;rw[<-Fj H];refine Wr.sR λi H j J=>?_;apply ZK H;intro c m;apply ZK J;intro d l;let V:=Xm<|O c QG;let f:=Xm<|O d QG;rw[(W m).2] at V;rw[(W l).2] at f;exact_mod_cast(show(c.2:Q)<=d.2+2 from by linarith)
 let B:51*u^20<=u^21:=(Zj<|(Bl.ma h).t o).tq G;have:=A N 20;omega
end Bl
namespace Ck
open Fl
open Wt hiding PC
variable{z:Type*}{A:N z}{F:N Q}{n:R}
open Mo Vl
variable{p:O}
open Bl
abbrev X(o:z->R)b(u:∀i∈A,0<o i)(s:∀i∈A,o i<=n)F(M:Monotone F)(P:∀j,0<j->0<F j):=let T:=fC<|lg n;(by
 let p i:=xo 2<|o i;let W j:={i∈A|p i=j};let e(i)(H:i∈A):p i∈T:=XQ<|KA.2<|YN<|s i H;let⟨j,J,h⟩:=Qx T (λj=>∑i∈W j,F (o i)) ⟨0,XQ<|lP n⟩;let l(i)(H:i∈W j):2^j<=o i/\o i<2*2^j:=by rw[<-ZB H,<-Uw];grind[Zp,NV]
 let O:=by let O:=Ur _ _ h;rw[Yc]at O;exact(Vw e<|λi=>F<|o i).ge.t O
 exact⟨2^j,bP,W j,YD,by by_contra! a;rw[a,Yy,MZ]at O;exact(sum_pos E b).ng O,l,O.t<|XZ<|Ur _ _<|λi H=>M E⟩:∃k:R,0<k/\∃S⊆A,(n0 S)/\(∀i∈S,k<=o i/\o i<2*k)/\∑i∈A,F (o i)<=lg n*(#S*F (2*k)))
end Ck
namespace Bl
open Fl
open Wt hiding PC
variable{ι κ:Type*}{A S I:N ι}{J:N κ}{P X Y V:N O}{D E:N Q}{x y z:O}{s:Q}{k n m L H M r q i T:R}{c:R×R}{f:MC}{G:N MC}{t:Qd}
open Mo
variable{χ:O}{τ:TR}{L₁:N<|R×R}{w:R}
open Vl
def RV(q:R)(c:R×R):O:=⟨q,c.1⟩
def sP(q:R)(c:R×R):O:=RV q c/‖RV q c‖
def lN q c x:=(sP q c*x).re
def La q c x:=(sP q c*x).im
def rB(q:R)c:(q:Q)<=‖RV q c‖:=(Yb _).t<|Hx<|RV q c
lemma sU(l:0<q)c:‖sP q c‖=1:=by let h:0<‖RV q c‖:=(XB:0<(q:Q)).te<|rB ..;rw[sP,Wv,cr,XR h.le,Jv h.ne']
lemma LS(o:0<q)(p:tB q c x)(O:tB q c y):(q:Q)*|La q c x-La q c y|<=2:=let Z:=‖RV q c‖;let l:0<Z:=(XB:0<(q:Q)).te<|rB ..;(uO (rB q c) bP).t<|by rw[(by unfold La sP;rw[<-Kx,<-Zb,DQ,Complex.div_ofReal_im];congr 1;simp[XC,Kx,Nx,RV,aO];ring:La q c x-La q c y=(aO q c x-aO q c y)/Z),Zv,Yo l,vC _ l.ne'];exact Tl o p O
abbrev ao(o:0<q)(l:fR T ‖x-y‖)(d:(q:Q)*|La q c x-La q c y|<=M):=let F:=(λa b=>(by rw[<-Zb,Nk,(sU o c),OM]:‖(sP q c)*a-(sP q c)*b‖=_));show(q:Q)^2*|‖x-y‖-(|_|)|<=(T:Q)^20*(M:Q)^2 by let h:=XY (by simpa[<-F x y,Nx,lN]using Hx<|sP q c*x-sP q c*y:|lN q c x-lN q c y|<=‖x-y‖);let p:=wW bP d 2;rw[uw,Dq]at p;rw[an h];calc _<=_:=ll (Ze h l) bP
 _=(T:Q)^20*((q:Q)^2*(‖x-y‖*(‖x-y‖-|lN q c x-lN q c y|))):=JR
 _<=_:=ll ((ll (by nlinarith[(by rw[<-F,Complex.sq_norm,Ky,Nx,Kx];simp[lN,La,sq]:‖x-y‖^2=(lN q c x-lN q c y)^2+(La q c x-La q c y)^2),Dq<|lN q c x-lN q c y,Ye (Xb<|lN q c x-lN q c y) h]) bP).t p) ZS
def cx(x y:O):=x.re*y.im-x.im*y.re
lemma rM(h:‖χ‖=1)x y:cx (χ*x) (χ*y)=cx x y:=by unfold cx;simp;linear_combination(x.re*y.im-x.im*y.re)*(by rw[<-Ky,ox,h,OG]:χ.re*χ.re+χ.im*χ.im=1)
def CQ x y:‖x‖*|y.im|<=|cx x y|+|x.im| *(|y.re|+|y.im|):=by linarith[(by rw[<-aM,<-aM,show x.re*y.im=cx x y+x.im*y.re by rw[cx];ring];exact kb ..:|x.re| *|y.im|<=|cx x y|+|x.im| *|y.re|),uO (Jx x)<|Xb y.im]
def km(h:Sc X E n T q)l o:=show‖x-y‖<=8 from(Zu ..).t<|YA (h.UN x l)<|h.UN y o
def nw(q T:R)c x y:=(q:Q)*|La q c x-La q c y|<=((T^21:R):Q)
def Tt(h:Sc X E n T q)(l:x∈pQ X q c)(o:y∈pQ X q c):nw q T c x y:=(LS (qs h) (W l).2 (W o).2).t<|by exact_mod_cast(ma h (u:=2).t<|YW ZS)
def TK(q:R)(c:R×R)(x:O):ℤ:=⌊(q:Q)^2*lN q c x⌋
def g(q T:R)r:=let Z:=(iX (q^2) r:ℤ);Icc (Z-(T:ℤ)^63)<|Z+(T:ℤ)^63
def tk q T r:=g q T r∪K Neg.neg (g q T r)
def rD(D:N Q)(J:Q->N ℤ)i:={r∈D|i∈J r}
def Js D J(w:O->ℤ)y x:=‖y-x‖∈rD D J (w y-w x)
lemma ck q T r l:l∈tk q T r↔(iX (q^2) r:ℤ)-T^63<=|l|/\|l|<=(iX (q^2) r:ℤ)+T^63:=by simp[tk,g,ZF,JF,QI];rcases ka 0 l with o|o;exact QG;exact(JQ o)▸QG
def oI(l:s∈dP E T):0<s:=xg (zT.te (W l).2) ZS
abbrev RH(h:Sc X E n T q) l(d:nw q T c x y):=let Y:=‖x-y‖;let L:=lN q c;show Js (dP E T) (tk q T) (TK q c) x y by
 refine QH ⟨l,(ck ..).2 ?_⟩;let o:=ao (qs h) (W l).2 d;rw[Ny,<-wU,<-Xw]at o;let O:(q:Q)^2*|Y-(|L x-L y|)|<=(T:Q)^62:=o;rw[<-an<|qg (q:Q),<-aM,Zb]at O;let Z:(T:Q)^62+2<=(T:Q)^63:=by let C:3*T^62<=T^63:=(v<|ma h).tq JR;exact_mod_cast(by have:=Qw (pos h) 62;omega)
 let p:=QN (bP:0<=((q^2:R):Q)*Y);let a:=Nz<|((q^2:R):Q)*Y;rw[Ny]at p a;rw[iX];exact Qh (by constructor<;>linarith[Xm O,Xm<|show|((q:Q)^2*|L x-L y|)-(|((TK q c x-TK q c y:ℤ):Q)|)|<=1 by rw[<-an<|qg (q:Q),<-aM];refine(Aj ..).t ?_;unfold TK;rw[IU];exact Xo ⟨YA (IJ<|(q:Q)^2*L x)<|IH<|(q:Q)^2*L y,YA (IJ<|(q:Q)^2*L y)<|IH<|(q:Q)^2*L x⟩]:(⌊(q:Q)^2*Y⌋₊:Q)-(T:Q)^63<=|((TK q c x-TK q c y:ℤ):Q)|/\|((TK q c x-TK q c y:ℤ):Q)|<=(⌊(q:Q)^2*Y⌋₊:Q)+(T:Q)^63)
structure GA(D:N Q)(J:Q->N ℤ)(n H q:R):Prop where
 pos:∀r∈D,0<r
 card:#D<=H*n
 wt:∀r:Q,#(J r)<=H
 cS:∀i:ℤ,q^2*#(rD D J i)<=H*n
section
variable(h:Sc X E n T q)
include h
def Tk s:#(tk q T s)<=T^64:=by
 let l:#(g q T s)<=2*T^63+1:=by rw[g,IQ,Int.toNat_le];push_cast;omega
 let o:6*T^63<=T^64:=(v<|ma h).tq JR;have:=Qw (pos h) 63;exact YG.t<|(NJ l<|Xd.trans l).t F
def qt i:q^2*#(rD (dP E T) (tk q T) i)<=T^564*n:=by
 let L:=rD (dP E T) (tk q T) i;let Y:=iX<|q^2;let O:#(K Y L)<=2*T^63+1:=by refine Wr.sR λu o a p=>?_;apply ZK o;intro x e;apply ZK p;intro y Q;grind[(ck ..).1 (W e).2,(ck ..).1 (W Q).2]
 let B(u)(_:u∈K Y L):q^2*#{z∈L|Y z=u}<=T^500*n:=(XZ<|fc<|UF _<|show L⊆E from YD.t YD).t<|h.qt u;let l:=Ur _ _ B;rw[<-VF,fF,Yi<|λz Z=>QF _ Z]at l;let:3*T^63<=T^64:=(v<|ma h).tq JR;exact l.t<|(v<|O.t (by have:=Qw (pos h) 63;omega:_<=T^64)).tq<|by rw[<-Mu,<-Xw]
end
def j X E q T c:={z∈(LO (pQ X q c) E)|fR T<|LK z}
def ok X E n T q c:=n<=T^4*q*#(pQ X q c)/\T^15*q^2*#(j X E q T c)<=n^2/\T^40*q^4*#(nt X q (T^500) c)<=n^4
def aK X E n T q L:=l (ok X E n T q) (mS q)\L
def ec(f:ι->R)(l:0< m)(o:T^10*H*(∑i∈A,f i)<=q^2*m):T^10*#{i∈A|m<H*f i}<=q^2:=by let V:={i∈A|m<H*f i};let h:=lower V _<|λi d=>(ZB d).le;rw[<-VF]at h;apply YV l;rw[Mu];refine(XZ<|h.t<|XZ<|Xf<|YD).t ?_;rwa[<-Mu]
section
variable(h:Sc X E n T q)
include h
def oS:=show T^162*(∑c∈mS q,#(_))<=n^2 from let F:={z∈(LO X E)|fR T<|LK z};let p(c:R×R)(z:PC):=tB q c z.1/\tB q c z.2;let O(c):j X E q T c⊆l (p c) F:=λz a=>let⟨a,d⟩:=W a;let⟨o,B⟩:=QV<|ZA a;QH ⟨ZD (QH ⟨ZL (pS o)<|pS B,(W a).2⟩) d,ZB o,ZB B⟩;let C (z)(a:z∈F):#{c∈(mS q)|p c z}<=T^21:=shared h eF h.Wi YD QG QG (W a).2;Lt (XZ<|ft λc _=>fc<|O c)<|by rw[SW _ _ p];exact(XZ<|(Ur _ _ C).t<|v YE).t<|(Iq JR).t h.LO
def Iv(d:T^10*#L₁<=q^2):T^9*#({c∈(mS q)|n<=T^4*q*#(pQ X q c)}\aK X E n T q L₁)<=q^2:=by let U:={c∈(mS q)|n^2<T^15*q^2*#(j X E q T c)};let V:={c∈(mS q)|n^4<T^40*q^4*#(nt X q (T^500) c)};let C:T^10*#U<=q^2:=ec _ (Qw (Np h) 2)<|(Iq (JR:_=q^2*(T^25*∑c∈mS q,#(j X E q T c)))).t<|XZ<|(v<|up h).t<|oS h;let K:T^10*#V<=q^2:=ec _ (Qw (Np h) 4)<|(Iq (JR:_=q^2*(T^50*q^2*∑c∈mS q,#(nt X q (T^500) c)))).t<|XZ<|(v<|v<|up h).t h.r;refine(XZ<|fc (t:=L₁∪U∪V) ?_).t ?_;intro c l;let O:=W<|ZV l;simp only[ZF,U,V,FN,O.1,IV];by_contra B;push Not at B;exact Zk l<|XA ⟨QH ⟨O.1,O.2,B.1.2,B.2⟩,B.1.1⟩;linarith only[C,K,d,NU (T^10)<|cu L₁ U,NU (T^10)<|cu (L₁∪U) V,nA #(L₁∪U∪V) ((v<|ma h).tq JR:3*T^9<=T^10)]
def Eh(C:c∈mS q)(p:ok X E n T q c):T^4*#(LO (pQ X q c)<|dP E T)<=#(pQ X q c)^2:=by
 let Y:=pQ X q c;let U:=Y×ˢ Y;let K:#(LO Y<|dP E T)<=(∑x∈Y,#(nR X q T c x))+#(j X E q T c):=by let V:={z∈U|¬fR T (LK z)};rw[<-(by rw[show V={z∈U|¬fR T ‖z.1-z.2‖}from rfl,FW,Zc,YF];simp only[nR,Y,FW]:#V=∑x∈Y,#(nR X q T c x))];refine Lt (fc ?_) YG;intro z l;let Q:=W l;by_cases d:fR T<|LK z;exact FR _<|ZD (ZD Q.1<|λm=>Q.2<|QH QG) d;exact QG
 let O:=Ur Y _<|λx _=>nB h eF h.Wi C x;rw[<-VF]at O;let Z:=pos h;let o:=qs h;let N:=2*(T^4*q)^2;apply YU (bP:0<N);rw[<-Mu];refine(NB (by exact(JR:N*T^4=2*T^12*q^2)▸v ((v<|ma h).t<|(Uw T 12).ge.t<|up h):_<=T^15*q^2) K).t ?_;rw[Za,Mu 2,<-uw];exact(NJ ((by apply YU<|Qw (pos h) 3;exact YA (NU q O)<|nA n ((uP h C).t<|v<|up h:q*#Y<=T^3*n):_<=_).t<|Nw p.1 2)<|p.2.1.t<|Nw p.1 2).tq JR
end
def AF Y D:=∀x∈Y,8*#(mI Y D x)<=#Y
def kD(D:N Q)(t:TR)x:=‖x-t.1.1‖∈D/\‖x-t.1.2‖∈D/\‖x-t.2‖∈D
def fK Y D t:=l (kD D t) Y
def Mi{p q}[Dl p][Dl q]:#{x∈I|¬(p x/\q x)}<=#{x∈I|¬p x}+#{x∈I|¬q x}:=Lt (fc QG) YG
def Rh{p}[Dl p](h:8*#{x∈I|¬p x}<=4*#I):#I<=2*#(l p I):=Zz<|cA (s:=I) p
def fU{S}(p:ι×κ->Prop)[Dl p](h:∀i∈I,#S<=2*#{x∈S|p (i,x)}):#I*#S<=2*#(l p<|I×ˢ S):=by simpa only[FW,Zc,<-VF]using(Sw.lower _ _ h)
def dS(Y:N O)(D:N Q):={z∈({z∈(Y×ˢ Y)|Sq z∈D}×ˢ Y)|‖z.2-z.1.1‖∈D/\‖z.2-z.1.2‖∈D}
def Sb(h:τ∈dS Y (dP D T)):τ∈tI Y:=let⟨d,O⟩:=QV (W h).1;let⟨d,o⟩:=W d;let⟨l,B⟩:=QV d;ZL (XK<|ZI l B<|let C:=oI o;λp=>by simp[Sq,p]at C) O
lemma Ga(h:AF Y D):#Y^3<=4*#(dS Y D):=by let L:={z∈(Y×ˢ Y)|Sq z∈D};linarith only[nA #Y (by let l:=Sw.lower Y _<|λx o=>Rh<|(h x o).t<|NI _ ZS;rw[FW,Zc,YF];simp only[FW,<-VF]at l;grind[Sq]:#Y*#Y<=2*#L),show#L*#Y<=2*#(dS Y D)by apply fU;exact λz Z=>let B:=QV<|ZA Z;(Rh<|Lt (XZ<|Mi)<|by rw[Za];simpa[mI]using(show 8*#(mI Y D z.1)+8*#(mI Y D z.2)<=4*#Y by linarith[h z.1 B.1,h z.2 B.2])).t<|XZ<|fc λ_ o=>QH<|W o]
def cb X:=b0 (tI X)<|λt=>b0 (fT X t)<|λf=>ig (nv f) X
def pE Y D J w z:=l (Js D J w z) Y
def rH(Y V:N O)D J w:={z∈V|2<=#(pE Y D J w z)}
def th Y V D J w:=∑z∈rH Y V D J w,#(pE Y D J w z)^3
def vT X Y D J w(t:TR):={z∈(cb X)|t∈tI (pE Y D J w z)}
def fe(T:R):=T^3000*(T^500)^531
def Gm(h:Y⊆X):dS Y D⊆dS X D:=UF _ XG
def Tm(h:Y⊆X):tI Y⊆tI X:=by apply fb _ h;intro t p;grind[XJ p]
def Ln D J(p:Q×Q):=b0 (J p.1×ˢ J p.2)<|λi=>rD D J<|i.2-i.1
def eT X(T:R)(t:Qd):=t∈qd X/\#(fx X t)<=T^531
def FC(B:∀f∈G,Mt.UN f)(p:∀f∈G,eT X T<|sN f t):#G<=T^531:=by
 rcases G.eN with l|⟨f,o⟩;simp[l];let O:=B f o;let a g:=comp g<|nv f;let C:uj a:=λi j h=>let Q(x):=JA (λg=>At g<|At f x) h;by simp[a,Ac,uN O]at Q;exact eo ZO (Q 0)<|Q 1
 exact(Fo a (λg d=>(mf<|qn (p _ o).1).2 ⟨(B _ d).comp O.nv,by rw[(by rfl:a g=_),SD,Ud O];exact(p g d).1⟩) C.injOn).t (p _ o).2
open Sw.Circle
def Bh{s}{S:N TR}(Q:S⊆tI P)(F:∀t∈S,#{f∈(fT P t)|sn f t∈S}<=k)(h:∀t∈S,Ei t=Ei s)(W:s∈S):#S<=2*k:=by
 let G(t:TR):N MC:={Mt.pX t.1 s.1};let R(t)(l:t∈S)(f)(o:f∈G t):Mt.UN f:=YQ<|pU (TN<|Q l)<|JA QP<|h _ l;let C:=rp S G sn;let he:(∑x∈S,#(G x))<=#C*k:=(by
  rw[<-xi];refine cB (λt:Σ _:TR,MC=>sn t.2 t.1) (λi hi=>QF _ hi) λy Y=>?_;obtain⟨⟨x,g⟩,X,rfl⟩:=QJ Y;let⟨X,B⟩:=Zt.1 X;let h:=R _ X _ B;exact(Fo (λt=>comp (nv t.2) g) (by rintro⟨z,f⟩T;let⟨T,l⟩:=Qk T;let⟨Z,v⟩:=Zt.1 T;let n:=R _ Z _ v;apply(λt l f o K=>QH ⟨(mF<|TN<|Q l).2 ⟨o,Q K⟩,K⟩:∀x∈S,∀g:MC,UN g->sn g x∈S->g∈(λt=>{f∈(fT P t)|sn f t∈S}) x) _ X _<|n.nv.comp h;change sn f z=sn g x at l;rwa[SN,<-l,uD n]) λ⟨z,f⟩T⟨w,d⟩j l=>let⟨T,b⟩:=Qk T;let Z:=Zt.1 T;let⟨j,c⟩:=Qk j;let⟨hw,D⟩:=Zt.1 j;have H:=R _ Z.1 _ Z.2;have m(a):At (nv f) a=At (nv d) a:=by let m:=JA (λu=>At u<|At (nv g) a) l;simp[Ac,rO h] at m;exact m
    have A:=Ii H (R _ hw _ D:UN d)<|eo ZO (m 0)<|m 1;by subst d;rw[<-uD H z,b.t c.s,uD H]).t<|F x X);let hh:#C<=2:=by
  let V:=C;let r:=s.1.1;let u:Lb:=(r,‖s.2-r‖);let J:=s.1.2;let v:Lb:=(J,‖s.2-J‖);let hv (t)(l:t∈V):t.1=s.1/\ps u t.2/\ps v t.2:=by
   obtain⟨⟨q,f⟩,O,rfl⟩:=QJ l;let⟨O,o⟩:=Zt.1 O;let p:=R _ O _ o;let K:sD f q.1=s.1:=by rw[(jg.1 o:f=Mt.pX q.1 s.1),pD<|TN<|Q O]
   let eB:At f q.1.1=r:=JA QP K;let eD:At f q.1.2=J:=JA UP K;let U:=JA UP<|h q O;exact⟨K,by change ‖At f q.2-r‖=‖s.2-r‖;rw[<-eB,pR p,show ‖q.2-q.1.1‖=‖s.2-r‖ from JA QP U,eB],by change ‖At f q.2-J‖=‖s.2-J‖;rw[<-eD,pR p,show ‖q.2-q.1.2‖=‖s.2-J‖ from JA UP U,eD]⟩
  change #V<=2;rw[<-Fj<|λ_ h _ g=>Ix QG];apply tP (λe=>TN (Q W)<|JA QP e:u≠v);intro y hy;apply ZK hy;exact λt l=>(hv _ l).2
 exact(Iq (by simp[G]:#S=∑t∈S,#(G t))).t<|he.t<|Zj hh
end Bl
namespace Ck
open Fl
open Wt hiding PC
variable{X:N O}{E:N Q}{y:O}{n H q T:R}{t:Qd}
section
open Mo Vl Bl
def uM(q:R):=Icc (-12*(q:ℤ)^2)<|12*(q:ℤ)^2
def i(h:Sc X E n T q)(Y:y∈cb X):‖y‖<=5:=by let⟨t,a,m⟩:=Xj Y;let⟨f,o,m⟩:=Xj m;apply ZK m;intro x b;let⟨o,u⟩:=(mF<|TN a).1 o;let A:=h.UN _<|ZH a;let B:‖At f t.2‖<=1:=h.UN _<|ZH u;let O:=Zu x<|At f t.2;rw[<-rO o x]at O;rw[pR o]at O;rw[rO o]at O;exact(norm_le_norm_sub_add _ t.2).t<|Yk<|h.UN x b
end
variable{W:R}
open Mo
variable{u:R}
open Vl Bl
structure SC(n W u q H:R):Prop where
 bg:10^18<=W
 e:lg n<=W
 ma:W^100000<=u
 PW:u^100000<=q
 s:q^20<=n^3
 o:n^3<=(2*q)^20
 fT:n<=u*q*H
 tT:u*q*H<=2*n
def SC.wp(h:SC n W u q H):0<W:=Zz h.bg
def SC.b(h:SC n W u q H):W<=u:=(YW L).t h.ma
def SC.d(h:SC n W u q H):u<=q:=(YW L).t h.PW
lemma SC.up(h:SC n W u q H):0<u:=h.wp.te h.b
lemma SC.qp(h:SC n W u q H):0<q:=h.up.te h.d
def SC.np(h:SC n W u q H):0<n:=Nf λe=>by have:=h.s;rw[e]at this;exact(A h.qp 20).ng this
end Ck
namespace Sh
open Tr (Tp)
variable{k n:R}{i:PC}{B W:R}{H u:R}{w:O->ℤ}{q:R}
def SJ(B:N O)(w:O->ℤ)i:={y∈B|w y=i}
def JC B w k:=∀i,RB (SJ B w i) k
def fe n:=4*8134944*lg n
lemma oV(h:Ck.SC n W u q H):2*fe n<=W^2/\128*(40*lg n+1024*(lg n)^2*fe n)<=W^4:=by rw[fe];let p:=h.e;let V:128*(40*lg n+1024*(lg n)^2*(4*8134944*lg n))<=128*(40*W+1024*W^2*(4*8134944*W)):=XG;constructor;linarith[nA W h.bg,p];linarith[NS (XD:3≠0) W,nA (W^3) h.bg]
end Sh
namespace Br
open Sh Bl Ck
variable{A Y:N O}{k n C:R}{D:N Q}{w:O->ℤ}{q l h t a b u H W M:R}{y:O}{i:ℤ}{j:Q->N ℤ}
def iG A(D:N Q)(j:Q->N ℤ)(w:O->ℤ)i:={z∈(A×ˢ D)|i-w z.1∈j z.2}
def mr{c:Circle.Lb}:c∈iG A D j w i↔c.1∈A/\c.2∈rD D j (i-w c.1):=by simp[iG,rD,FN,fp,GW]
def RD(g:w y=i):#(pE A D j w y)<=#{z∈(iG A D j w i)|Circle.ps z y}:=Fo (λx=>(x,‖y-x‖)) (λx c=>let⟨c,f⟩:=Qk c;g▸QH ⟨mr.2<|ZJ c f,rfl⟩) L
def SA A Y(w:O->ℤ)i:={z∈(Cs.span A Y)|w z.1+w z.2=i}
def bL A Y w q:=∑i∈uM q,#(br<|SA A Y w i)
def TG(w:O->ℤ)(z:PC):=(‖z.1-z.2‖,w z.1-w z.2)
def lk(A Y:N O)D j w:={z∈(Y×ˢ A)|Js D j w z.1 z.2}
def lB(h:GA D j n W q)A Y w:#((lk A Y D j w).image<|TG w)<=W^2*n:=by
 let V:=(lk A Y D j w).image<|TG w;let p(z)(m:z∈V):z.1∈D/\z.2∈j z.1:=by obtain⟨x,K,rfl⟩:=QJ m;exact Qk (Qk K).2
 exact(cB QP E λr _=>(Fo UP (by intro z f;grind[Qk f])<|λ_ h _ g e=>E).t<|h.wt r).t<|(v h.card).tq G
def cx(z:PC×PC):PC×PC:=((z.1.2,z.2.1),(z.1.1,z.2.2))
def bG(c:0<C)(h:C<=M):∃k:R,0<k/\C*k<=M/\M<=2*C*k:=let k:=M/C;let p:=jv h c;⟨k,p,Uv ..,(qv _ c).le.trans<|(NU C (F:k+1<=2*k)).tq G⟩
def bQ(h:SC n W u q H)i(c:i<=100000:=by decide):W^i<=q:=((NW h.wp c).t h.ma).t h.d
def bu(h:SC n W u q H):q^6*u^1000<=n:=(NK (B:3≠0)).1<|by rw[uw,<-wU,<-wU];exact(S ((NW h.up F).t<|h.PW.t<|YW B:u^(1000*3)<=q^2)).t<|(Iq G).t h.s
lemma tY(h:SC n W u q H)j(c:j<=10^18:=by decide):j<=W:=c.t h.bg
def U(h:SC n W u q H)j i t(c:j<=10^18:=by decide)(e:i<t:=by decide):j*W^i<=W^t:=(v<|tY h j c).t<|(Uw W i).ge.t<|NW h.wp e
structure GG(n W a b l k:R):Prop where
 pos:0<k
 lo:W^6*n*a*k<=b*l^2
 hi:b*l^2<=2*(W^6*n*a)*k
 lr:a^2<=W^11*k*l
 fT:a<=W^11*k
end Br
namespace MS
variable{A B:N O}{L:N PC}{p x y z v c h o:O}{l f:PC}{k n m t r W:R}{U J:Type*}
def lG(l:PC):=‖l.1‖=1/\l.2+l.1*conj l.2=0
def u(l:PC)x:=x-l.1*conj x=l.2
def mK A l:=#(f0 (u l) A)
def db(x:O):=x/conj x
def tH(x d:O):PC:=(d,x-d*conj x)
def rY x y:=tH x<|db<|y-x
def bS(y z:O):PC:=let Z:=-db (y-z);(Z,y-Z*conj z)
def UT(h:‖x‖=1):x*conj x=1:=by rw[Ej,ox,h];simp
def dN(h:x≠0):‖db x‖=1:=by simp[db,h]
lemma dR x:db x*conj x=x:=by by_cases h:x=0;simp[h];exact vM _<|YM h
def LG x(d:‖h‖=1):lG<|tH x h:=by refine ZJ d ?_;simp[tH,Zm,au];linear_combination-x*UT d
def oN x y:u (rY x y) x:=rfl
def Ot x y:u (rY x y) y:=let Z:=y-x;by change y-db Z*conj y=x-db Z*conj x;grind[dR Z]
def unique(P:u l x)(H:u f x)(i:u l y)(j:u f y)(d:x≠y):l=f:=by grind[u,KE]
def bF y z:z-(bS y z).1*conj y=(bS y z).2:=let e:=dR<|y-z;by grind[bS]
lemma bY y z:bS y z=bS z y:=by
 let h:(bS z y).1=(bS y z).1:=by change-((z-y)/conj (z-y))=_;rw[<-VE y z,zg,neg_div_neg_eq];rfl
 exact Ix h.s<|(bF y z).s.t<|h▸rfl
def bq(i:y≠z):lG<|bS y z:=by let H:‖(bS y z).1‖=1:=(norm_neg _).t<|dN E;refine ZJ H ?_;let d:=(bS y z).1;let Z:=y-d*conj z;change Z+d*conj Z=0;rw[Zm,au,JE];let e:z-d*conj y=Z:=bF y z;linear_combination-e-z*UT H
lemma od(e:u (bS y z) p):(bS y z).1*conj (z-p)=y-p:=by rw[Zm];let H:p-(bS y z).1*conj p=y-(bS y z).1*conj z:=e;linear_combination H
def X(o:O)(l:PC):O:=l.2-o+l.1*conj o
lemma Ol(H:lG l)o:X o l+l.1*conj (X o l)=0:=by rw[X,Yp,au,Zm,JE];linear_combination H.2+o*UT H.1
def oi(H:∀l∈L,lG l)(d:∀l∈L,X o l≠0):Ij (X o) (L:SZ PC):=λl D m j e=>by grind[X,Ol,MG,zf]
lemma Og(A:N O)(L:N PC):∃o:O,(∀a∈A,a-o≠0)/\∀l∈L,X o l≠0:=by
 let⟨t,Z⟩:=(K (λl=>((l.1-1)/(I*(1+l.1))).re) L).exists_notMem;let v:=1+t*I;let w(l)(H:l∈L):v-l.1*conj v≠0:=λe=>by simp[v,JK,au,oJ,JI]at e;grind[vh,UI,MZ,YC]
 let⟨r,i⟩:=((K (λa=>(a/v).re) A)∪(K (λl=>(l.2/(v-l.1*conj v)).re) L)).exists_notMem;exact⟨r*v,λx C e=>i<|Vf _<|QK ⟨x,C,by rw[qZ.1 e,vh _<|λh=>by have:=JA Complex.re h;simp[v]at this,YC]⟩,λl H e=>by rw[X,au,oJ]at e;exact i<|FR _<|QK ⟨l,H,by rw[(by linear_combination e:l.2=(r:O)*(v-l.1*conj v)),vh _ E,YC]⟩⟩
lemma Pd(H:lG l)(d:u l x)o:‖X o l-(x-o)‖=‖x-o‖:=by let e:x-l.1*conj x=l.2:=d;rw[Nv,(by grind[X]:x-o-X o l=l.1*conj (x-o)),Nk,H.1,OM,Gj]
lemma iP(H:x≠0)(d:y≠0)(e:‖y-x‖=‖x‖):‖x⁻¹-y⁻¹‖=‖y⁻¹‖:=by rw[(by field_simp:x⁻¹-y⁻¹=(y-x)/(x*y)),Wv,e,Nk,norm_inv];field_simp
section
open Circle
def wH(z:O):Circle.Lb:=(z,‖z‖)
lemma mw{D:N U}{E:N J}(p:U->J->Prop)c(v:J->O)(q:Ij c (D:SZ U))(s:Ij v (E:SZ J))(M:∀y∈E,v y≠0)(Z:∀x∈D,∀y∈E,p x y->‖v y-c x‖=‖c x‖)(K:0<k):k^2*(∑y∈E,#{x∈D|p x y})<=2*k^2*#D+6*#E*k^3+4*#D^2:=let V:=i0 v E;let T:=i0 (λx=>wH<|c x) D;let F(u)(m:u∈T):ps u 0:=by obtain⟨x,_,rfl⟩:=QJ m;simp[ps,wH]
 let w(y)(m:y∈V):y≠0:=YQ<|QJ m;let d:=(let B:=V;let n:∀u∈T,0<=u.2:=(λu P=>by obtain⟨x,_,rfl⟩:=QJ P;exact nZ _);let Q:∀x∈B,∀y∈B,x≠y->#{u∈T|ps u x/\ps u y}<=1:=(λx j y H=>let a:=w _ j;let Y:=w _ H;λq=>by apply vi.2;intro u e v V;let⟨e,i,j⟩:=Qk e;let⟨V,H,d⟩:=Qk V;by_contra w;let D:#({x,y,0}:N O)<=2:=tP w QG;simp[q,a,Y]at D);(by
  let⟨r⟩:=HR B T;let D(b):1*k^2*(∑u∈T,#(r.Ht b u))<=1*k^2*#T+3*1^2*#B*k^3+2*#T^2:=by refine AA.x ((XD:0<1)) K (λu _ i C=>(r.V.1 C).1) ?_ (λ_ _ H _ V=>r.lU n H V)<|λ_ H _ V=>r.Cy n H V;intro i j K;by_cases d:j<#B;exact Lt (fc λu H=>let⟨H,C,d⟩:=Qk H;QH ⟨H,(r.V.1 C).2.1,(r.V.1 d).2.1⟩)<|Q _ (r.mb i XO) _ (r.mb j d)<|λe=>(r.b i j K d).ne QG;rw[EZ<|λu _ h=>d (r.V.1 h.2).1,Vy];exact zl _
  let q:=NU (1*k^2)<|ft (s:=T) λu _=>r.y u;rw[sS,Za]at q;exact q.t<|(NJ (D true)<|D false).t<|Iq G:1*k^2*(∑u∈T,#(f0 (ps u) B))<=2*1*k^2*#T+6*1^2*#B*k^3+4*#T^2));by rw[Fj<|λ_ h _ g e=>q h g<|JA QP e,Fj s,Dg<|λ_ h _ g e=>q h g<|JA QP e] at d;simp at d;refine(S ?_).t d;exact(SW D E p)▸ft λx j=>Fo v (λy H=>ZD QG<|Z _ j _ QG QG)<|s.mono YD
end
def PZ(D:12<=t)(i:m*t<=n)(w:∀k:R,0<k->k^2*n<=2*k^2*r+6*m*k^3+4*r^2):t^2*n<=4*t^2*r+4608*r^2:=by let⟨k,e,H,d⟩:=Br.bG P D;apply YU<|Qw e 2;grind[nA (r^2)<|Nw d 2,NU (t^2) (by linarith[w k e,nA (k^2)<|(NU m H).t i]:k^2*n<=4*k^2*r+8*r^2)]
abbrev rL j H d:=(by let⟨o,w,O⟩:=Og A L;exact PZ j (lower _ _ d) λk i=>mw _ _ _ ZS (oi H O) O (λ_ _ _ m s=>Pd E s o) i:t^2*(∑l∈L,mK A l)<=_)
def RI{p:PC->O->Prop}(s:12<=t)d(P:∀l∈L,∀z∈A,p l z->u l z)(i:∀z∈A,t<=#{l∈L|p l z}):=let⟨o,H,Z⟩:=Og A L;PZ s (lower _ _ i) λk j=>mw p (λl=>(X o l)⁻¹) (λz=>(z-o)⁻¹) (λ_ h _ g e=>oi d Z h g E) ZS E (by grind[iP,Pd]) j
def i(B:N O):=K (λz=>bS z.1 z.2) B.offDiag
def tJ A B t:={l∈(i B)|t<=mK A l/\#A<(mK A l)^2}
def sT A B t:={l∈(i B)|t<=mK A l/\(mK A l)^2<=#A}
def AP(L:N PC)x:={l∈L|u l x}
lemma lW(H:l∈i B):lG l:=ZK H λz d=>bq (XJ d).2.2
lemma wm(d:y∈B)(e:z∈B)(H:y≠z):bS y z∈i B:=QK QA
lemma AI A L:(∑p∈A,#(AP L p))=∑l∈L,mK A l:=(SW L A u).s
def SK(A B:N O)(V:24<=t)(F:#A<=n)(Y:40000<=W)C:=show t*(∑l∈sT A B t,(mK A l)^2)<=W^2*#A^2 by let L:=sT A B t;rcases L.eN with H|h;grind[sT];let d(l)(m:l∈L):=ZB m;let⟨r,R,g,i,P,j,Z⟩:=Ck.X (mK A) h E (λ_ _=>YE.t F) (λs=>s^2) (λ_ _ h=>Nw h 2)<|λ_ h=>Qw h _;let⟨l,H⟩:=P;let Q:=(d _<|i H).1;let D:=j _ H;calc _<=_:=S Z
 _<=2*r*(W*(#g*(2*r)^2)):=NB XO<|Zj C
 _=8*W*(r^2*(#g*r)):=G
 _<=_:=S (by linarith only[(NU (r^2)<|lower g _<|λx M=>(j x M).1),(rL (XO:12<=r) (L:=g) (A:=A) (λ_ w=>lW<|ZA<|i w)<|λ_ w=>(j _ w).1),nA #A ((Nw D.1 2).t (d _<|i H).2)]:_<=4612*#A^2)
 _=36896*W*#A^2:=G
 _<=_:=Zj<|by rw[sq];gcongr;omega
abbrev e:=O->O->N O
variable{C:e}
def eg(C:e)l y p:=u l p/\¬u l y/\db (y-p)∈C p l.1
def oF C A l y:=f0 (eg C l y) A
def Ad(C:e)A l:=b0 (f0 (u l) A)<|λp=>K (tH p) {h∈(C p l.1)|‖h‖=1}
def aD(C:e)(A B:N O)l t:={y∈B|t<=#(oF C A l y)}
def tC C A l y:#(oF C A l y)<=#{f∈(Ad C A l)|u f y}:=let d(p)(m:p∈oF C A l y):y≠p:=by let⟨_,h,g,_⟩:=Qk m;intro rfl;exact g h
 Fo (λp=>rY p y) (λp P=>let⟨i,h,g,f⟩:=Qk P;QH ⟨Xk ⟨p,E,QF _<|QH ⟨f,dN E⟩⟩,Ot ..⟩) λp P q s e=>by change rY p y=rY q y at e;let H:=ZB P;by_contra j;exact H.2.1<|unique (oN p y) H.1 (e.s▸oN ..) (ZB s).1 j▸Ot p y
def Ha C A B t l:=∑y∈aD C A B l t,#(oF C A l y)
def qt C A B t:=∑l∈sT A B t,Ha C A B t l
end MS
namespace Pw
variable{B:N O}{L:N PC}{p x y h:O}{k r:R}{b α:Type*}{d s:O}
open MS
def Rv(B:N O)d:={z∈(B×ˢ B)|z.1/z.2=d}
def oM B r:={d∈(K (λz=>z.1/z.2)<|B×ˢ B)|r<=#(Rv B d)}
def sa B r d:=if d∈oM B r then(∅:N O)else(Rv B d).image QP
def hC B r s:=let V:=sa B r;oM B r∪b0 B (λz=>b0 (V<|s/z)<|λu=>b0 (V<|s/z)<|λv=>K (λw=>v/w)<|V<|s/u)
def Mw B r s:=K (λd=>d*s)<|hC B r s
def ai(j:x∈B)(w:y∈B)H i:=(by rw[sa,iW i];exact QK ⟨(x,y),QH QA,rfl⟩:x∈sa B r d)
def U B r d:#(sa B r d)<=r:=by rw[sa];split_ifs with h;simp;exact Xd.trans<|og λe=>h<|let⟨p,P⟩:=XE<|(zl _).tl e;QH ⟨QK ⟨p,(W P).1,(W P).2⟩,e.le⟩
def uA{E}[DE α]{F:b->N α}(h:∀i,#(F i)<=k):#(b0 E F)<=#E*k:=UL.trans<|Ur _ _ QG
def mZ(H:0<r)(i:#B<=r^4)s:#(Mw B r s)<=2*r^7:=by rw[jw];exact Xd.trans<|YG.t<|NJ (let a:=H;by let H:=lower (oM B r) _<|λd m=>(W m).2;unfold Rv at H;rw[fF]at H;let j:=H.t YE;rw[Fa,<-sq]at j;exact jN)<|D (uA (k:=r*(r*r)) λz=>D (uA λu=>D (uA<|λ_=>Xd.trans<|U ..)<|v<|U ..)<|v<|U ..)<|(v i).tq G
def c(p x y:O):=(x-p)/(y-p)
variable{w:O}{E:Bool}{V:Circle.Lb}
def Ra(w x:O):=(w*x).im/(w*x).re
lemma eR(hw:w≠0)(H:(w*x).re≠0)(i:(w*y).re≠0):db x=db y↔Ra w x=Ra w y:=by unfold db Ra;let Q:=conj x;rw[qV (by simpa using(by rintro rfl;simp at H))<|by simpa using(by rintro rfl;simp at i),(by rw[au,au,(G:w*x*(conj w*conj y)=w*conj w*(x*conj y)),(G:w*y*(conj w*Q)=w*conj w*(y*Q))];simp_all:x*conj y=y*Q↔(w*x)*conj (w*y)=(w*y)*conj (w*x)),qV H i];simp[Complex.ext_iff,qx,XC,Cz,Cq];grind
def WS w h:=∃x:O,(w*x).re≠0/\-db x=h
def se(w h:O):Q:=if e:WS w h then Ra w (Classical.choose e)else 0
def oE w(E:Bool)h:=if E then-(se w h)else se w h
abbrev m W H:=(by rw[se,DV ⟨x,H,rfl⟩];exact(eR W QG H).1 QG:se w (-db x)=Ra w x)
lemma sv(W:w≠0)V E(h:Circle.X w x≠Circle.X w y):t w V E y-t w V E x=-oE w E (bS x y).1*(xC w V y-xC w V x):=by unfold oE t xC;cases E<;>simp only[KB,if_false,UZ,QW,(by change se w (-db (x-y))=_;rw[m W<|by rw[Zb,Nx];exact XW h,Ra,Zb,Nx,Kx];rfl:se w (bS x y).1=(Circle.Y w x-Circle.Y w y)/(Circle.X w x-Circle.X w y))]<;>field_simp[XW h]<;>ring
def field L p:=K QP<|AP L p
def g w E L p d:=#{c∈(field L p)|oE w E c<oE w E d}
def ix w E L p r d:=g w E L p d/r^4
def Z w E L p r k:={d∈(field L p)|WS w d/\ix w E L p r d=k}
def tx(w:O)(E:Bool)(L:N PC)(r:R):e:=λp d=>Mw (Z w E L p r<|ix w E L p r d) r d
def ER j h:=show g w E L p x<g w E L p y from card_lt_card<|⟨λz H=>YQ<|W H,λe=>rR _ (W<|e<|QH<|ZJ j h).2⟩
def ay(W:w≠0)(R:0<r)E L p k:#(Z w E L p r k)<=r^4:=by
 rw[<-Yc<|r^4];let Q:=g w E L p;refine Fo (λd=>Q d%r^4) (λ_ _=>XQ<|Nat.mod_lt _ P) λx j y D G=>?_;let⟨j,H,n⟩:=Qk j;let⟨D,i,J⟩:=Qk D;let O:=by change Q x%r^4=Q y%r^4 at G;rw[ix]at n J;exact(Xv _<|r^4).s.t<|by rw[G,n,<-J,Xv]
 let c:oE w E x=oE w E y:=Oy ?_ ?_;obtain⟨x,H,rfl⟩:=H;obtain⟨y,i,rfl⟩:=i;rw[(eR W H i).2<|by cases E<;>simpa[oE,m W H,m W i]using c];exact og λh=>(ER D h).ne O.s;exact og λh=>(ER j h).ne O
end Pw
namespace Dk
section
open MS Pw
variable{B X Y:N O}
section
variable{w:O}
def Bf w(X Y:N O):=∀x∈X,∀y∈Y,Circle.X w x<Circle.X w y
def Vi w(B X:N O):=let Z:=Circle.X w;∀x∈X,∀y∈X,∀z∈B,Z x<Z z->Z z<Z y->z∈X
lemma order(K:Ij (Circle.X w) (B:SZ O)):∃T:N<|N O,#B<=5*#T+4/\(∀X∈T,X⊆B/\#X=5/\Vi w B X)/\∀X∈T,∀Y∈T,X≠Y->Bf w X Y\/Bf w Y X:=by
 let⟨p,U,u,o⟩:=Circle.eU K;let I:=fC<|#B/5;let D(i:R):=Ico (5*i)<|5*i+5;let F(i:R):=i0 p<|D i;let H(i)(m:i∈I)(j)(h:j∈D i):j<#B:=Yz (XM m)<|mem_Ico.1 h;let r(i)(m:i∈I):#(F i)=5:=by rw[(rfl:F i=i0 p _),Fj<|λj L l P G=>YQ<|Wy j l];simp[D]
 let S(i j)(J:j∈I)(W:i<j):Bf w (F i)<|F j:=by intro x d y f;apply ZK d;intro a A;grind
 let G(i)(M:i∈I)(j)(J:j∈I)(W:i<j):F i≠F j:=λh=>let⟨x,d⟩:=XE (by rw[r i M];decide:0<#(F i));rR _<|S _ _ J W _ d _<|h▸d;refine⟨i0 F I,?_,?_,?_⟩;rw[Fj<|λi M j J e=>E,Yc];omega;intro X v;apply ZK v;exact λi M=>⟨Yg.2<|λ_ m=>U _<|H _ M _ m,r _ M,λx d y f z Z g k=>by obtain⟨a,A,rfl⟩:=QJ d;obtain⟨b,q,rfl⟩:=QJ f;rw[u]at Z;obtain⟨c,V,rfl⟩:=QJ Z;exact QF _<|mem_Ico.2 ⟨E,E⟩⟩;intro X d Y f Q;obtain⟨i,M,rfl⟩:=QJ d;obtain⟨j,J,rfl⟩:=QJ f;exact E
end
variable{x y w:O}{t:N0}{E:Bool}{V:Circle.Lb}{U:N Circle.Lb}
abbrev PK:=Σ _:Circle.Lb,N O
def Mk w E B V:=l (Circle.a w E V) B
structure Ly(w:O)(E:Bool)(B:N O)(U:N Circle.Lb)(T:N PK):Prop where
 z:w≠0
 mono:Ij (Circle.X w) (B:SZ O)
 ring:∀s∈T,s.1∈U
 pQ:∀s∈T,s.2⊆Mk w E B s.1
 h:∀s∈T,#s.2=5
 j:∀s∈T,Vi w (Mk w E B s.1) s.2
 split:∀s∈T,∀e∈T,s.1=e.1->s≠e->Bf w s.2 e.2\/Bf w e.2 s.2
variable{s d:PK}{T:N PK}(h:Ly w E B U T)
include h
def Ly.ID(S:s∈T):s.2⊆B:=(h.pQ _ S).t YD
abbrev Ly.a S(M:x∈s.2):=ZB<|h.pQ _ S M
abbrev Ly.on S M:=show‖x-s.1.1‖=s.1.2 from(h.a S M).1
def Ly.r(S:s∈T)M a(D:x≠y):=show _≠_ from λe=>D<|h.mono (h.ID S M) (h.ID S a) e
def Ly.xD S b O M(a:x∈d.2):=by by_contra n;rcases h.split s S d b (Ix O<|(h.on S M).s.t<|O.s▸h.on b a) n with D|D;exact rR _<|D _ M _ a;exact rR _<|D _ a _ M
abbrev Ly.center(S:s∈T)M a(D:x≠y):=let Z:=-(db<|x-y);(let p:=s.fst.1;(let H:(x-p)*conj (x-p)=(y-p)*conj (y-p):=by rw[Ej,ox,(h.on S M).t (h.on S a).s,Ej,ox]
 by rw[Zm]at H;change p-Z*conj p=x-Z*conj y;grind[dR<|x-y]:u (bS x y) p))
end
open MS Pw
variable{A B Y:N O}{L R:N PC}{x y w:O}{l f:PC}{t r:N0}{E:Bool}{U:N Circle.Lb}{C:e}{s d:PK}{T:N PK}
def hH(R:N PC)(s:PK):=∃l∈MS.i s.2,l∈R
def gp w E L r(s:PK):=let Q:=ix w E L s.1.1 r;∃l∈MS.i s.2,∃f∈MS.i s.2,Q l.1<Q f.1
def pr(U:N Circle.Lb)L:=∑V∈U,#(AP L V.1)
def CV(U:N Circle.Lb)L r:=∑V∈U,#(AP L V.1)/r^4
section
variable(h:Ly w E B U T)
include h
def Ly.V(S:s∈T)(H:l∈MS.i s.2):∃x∈s.2,∃y∈s.2,Circle.X w x<Circle.X w y/\bS x y=l:=by obtain⟨⟨x,y⟩,P,rfl⟩:=QJ H;let⟨D,O,a⟩:=XJ P;rcases GY (h.r S D O a)with e|e;exact QG;exact⟨y,O,x,D,e,bY ..⟩
def Ly.b(S:s∈T)(D:l∈MS.i s.2):u l s.1.1:=by obtain⟨⟨x,y⟩,P,rfl⟩:=QJ D;let⟨M,a,O⟩:=XJ P;exact h.center S M a O
def Ly.lt(S:s∈T)(M:d∈T)(H:s.1=d.1)(b:Bf w s.2 d.2)(c:l∈MS.i s.2)(F:f∈MS.i d.2):oE w E l.1<oE w E f.1:=by obtain⟨x,j,y,a,D,rfl⟩:=h.V S c;obtain⟨z,Z,u,i,O,rfl⟩:=h.V M F;exact let e:=s.fst;let g:=h.z;let k:=h.a S j;let m:=h.a S a;let p:=H.s▸h.a M Z;let q:=H.s▸h.a M i;let r:=(b _ a _ Z).le;let Z:=Circle.X w e.1;by by_contra! h;exact gR ((cE m).t (cE p).s) (by unfold xC;linarith) (cd m) (cd p) (Ni ((cE k).t (cE m).s) (bH D Z)<|sv g e E D.ne).2<|(KK (uO (neg_le_neg h)<|cd p) _).tl (Ni ((cE p).t (cE q).s) (bH O Z)<|sv g e E O.ne).1
end
def n C A t x y:=if mK A (bS x y)<t then f0 (u<|bS x y) A else if#(oF C A (bS x y) x)<t then oF C A (bS x y) x else∅
def PQ C A t x y:#(n C A t x y)<=t:=by rw[n];split_ifs with h h;exact h.le;exact h.le;simp
def Vh C A t(s:PK):=∃x∈s.2,∃y∈s.2,x≠y/\s.1.1∈n C A t x y
def iu C A B(L:N PC)t(s:PK):=∃l∈L,∃x∈s.2,x∈aD C A B l t/\s.1.1∈oF C A l x
def PA C A B L t:=∑l∈L,Ha C A B t l
def Ly.o(h:Ly w E B U T) ms W(b:∀x∈s.2,∀y∈s.2,x≠y->bS x y∈L)(J:¬gp w E L r s):=let K:=s.1.1;show∃x∈s.2,∃y∈s.2,x≠y/\eg (tx w E L r) (bS x y) x K by let hp(x)(mx:x∈s.2):x≠K:=XV<|GQ.1<|(h.on ms mx).s▸W;let bZ:=ix w E L K r;let⟨k,v⟩:=(by rcases(MS.i s.2).eN with D|⟨f,O⟩;simp_all;exact⟨bZ f.1,λl m=>Oy (og λe=>J ⟨_,O,_,m,e⟩)<|og λe=>J ⟨_,m,_,O,e⟩⟩:∃k,∀l∈MS.i s.2,bZ l.1=k);let F(x)(mx:x∈s.2)(y)(my:y∈s.2)(e:x≠y):(bS x y).1∈Z w E L K r k:=QH ⟨(QF _<|QH ⟨b _ mx _ my e,h.center ms mx my e⟩),⟨x-y,by rw[Zb,Nx];exact XW<|h.r ms mx my e,rfl⟩,v _<|wm mx my e⟩;let B:=Z w E L s.fst.1 r k;let X:=s.snd;let p:=s.fst.1;let G:∀x∈X,∀y∈X,x≠y->u (bS x y) p:=λ_ m _ n=>h.center ms m n;let⟨x,mx,y,my,e,I⟩:∃x∈X,∃y∈X,x≠y/\db (x-p)∈Mw B r (bS x y).1:=(by
 let f:=(X.equivFinOfCardEq<|h.h _ ms).symm;let z i:=(f i).1;let H (i):z i∈X:=(f i).2;let n {i j}(h:i≠j):z i≠z j:=λe=>h<|f.j<|Subtype.ext e;let s i j:=(bS (z i)<|z j).1;let d i j:=c p (z i)<|z j;let D (i j k:Ki 5)(O:i≠k:=by decide)(V:j≠k:=by decide):s i k/s j k=d i j:=(let a:=z k;(by
  unfold c;conv_rhs=>rw[<-od<|G _ (H i) _ (H k)<|n O,<-od<|G _ (H j) _ (H k)<|n V]
  exact(mul_div_mul_right _ _ (by simpa only[ne_eq,map_eq_zero] using XW<|hp _<|H k:conj (a-p)≠0)).s:_=c p (z i) (z j)));let w (i j:Ki 5)(h:i≠j:=by decide):s i j∈B:=QG
 suffices ∃i j:Ki 5,i≠j/\d i j∈hC B r (s i j) by let⟨i,j,h,m⟩:=this;exact⟨_,H i,_,H j,n h,QK ⟨_,m,(let a:=z i;(by let i:=od (by rw[bY];exact(G _ (H i) _ (H j)<|n h));rw[bY] at i;unfold db c;change _=_/conj (a-p);by_cases q:a=p;simp[q];apply(eq_div_iff<|by simpa only[ne_eq,map_eq_zero] using XW q).2;rw[Mu,i,vM _<|XW<|hp _<|H j]:c p a (z j)*(bS a<|z j).1=_))⟩⟩
 by_cases h:d 0 1∈oM B r;exact⟨0,1,XD,Vf _ h⟩;by_cases g:d 2 3∈oM B r;exact⟨2,3,XD,Vf _ g⟩;exact⟨0,2,XD,FR _<|Xk ⟨s 1 2,w 1 2,by rw[D 0 1 2];exact Xk ⟨s 0 3,ai (w 0 3) (w 1 3) (D 0 1 3) h,Xk ⟨s 0 4,ai (w 0 4) (w 1 4) (D 0 1 4) h,by rw[(by change(bS ..).1/(bS ..).1=_;rw[bY (z 0)<|z 2,bY (z 0)<|z 3];exact D 2 3 0:s 0 2/s 0 3=d 2 3)];exact QK ⟨s 2 4,ai (w 2 4) (w 3 4) (D 2 3 4) g,D 0 2 4⟩⟩⟩⟩⟩);exact⟨x,mx,y,my,e,h.center ms mx my e,(let H:=e;λe=>H<|uJ.1<|e.t (bF x y).s),by unfold tx;grind[wm]⟩
def Fe A Y B U w E t r:=let Z:=sT A Y t;pr U (MS.tJ A Y t)+CV U Z r+PA (tx w E Z r) A B Z t
variable(h:Ly w E B U T)
include h
lemma Ly.cS(O:∀V∈U,V.1∈A)(F:∀V∈U,0<V.2)(J:B⊆Y)t r:#T<=Fe A Y B U w E t r+#(f0 (Vh (tx w E (sT A Y t) r) A t) T):=by
 let X:=sT A Y t;let L:=X;let C:=tx w E L r;let f:=Vh C A t;let p:=hH<|MS.tJ A Y t;let H:T⊆f0 p T∪f0 (gp w E L r) T∪f0 (iu C A B L t) T∪f0 f T:=by
  intro s m;let D:=h.ring s m;let P:=O _ D;let g:=F _ D;let k:=J;let K:let C:=tx w E X r
   p s\/gp w E X r s\/Vh C A t s\/iu C A B X t s:=(by dsimp only;by_cases a:p s;exact Or.inl a;right;by_cases H:gp w E X r s;exact Or.inl H;right;by_cases c:Vh (tx w E X r) A t s;exact Or.inl c;right;let D(x)(M:x∈s.2)(z)(Z:z∈s.2):=(λD=>(by
    let b:t<=mK A (bS x z):=by refine og λe=>c ⟨x,M,z,Z,D,?_⟩;rw[n,iZ e];exact QH ⟨P,h.center m M Z D⟩
    let O:=wm (k<|h.ID m M) (k<|h.ID m Z) D;exact QH ⟨O,b,og λh=>a ⟨_,wm M Z D,QH ⟨O,b,h⟩⟩⟩:bS x z∈X));let⟨x,M,y,j,e,J⟩:=h.o m g D H;let O:=D x M y j e;let K:=ZD P J;exact⟨_,O,x,M,ZD (h.ID m M)<|og λeB=>c ⟨_,M,_,j,e,by rwa[n,iW (W O).2.1.not_gt,iZ eB]⟩,K⟩);simp
  tauto
 exact(fc H).t (YG.t (NZ (YG.t (NJ (YG.t (NJ (let R:=tJ A Y t;by choose! f D using λs (S:s∈(f0 (hH R) T))=>show ∃l∈MS.i s.2,l∈R from(W S).2;unfold pr;rw[<-xi];refine Fo (λs=>⟨s.1,f s⟩) (λs S=>let i:=ZA S;Zt.2 ⟨h.ring _ i,QH ⟨(D s S).2,h.b i (D s S).1⟩⟩) ?_;intro s S d M e;let H:=JA (λz:Σ _:Circle.Lb,PC=>z.1) e;let a:=ZA S;let O:=ZA M;let c:=(D s S).1;have b:=(D d M).1;rw[<-(QG:f s=f d)] at b;by_contra o;rcases h.split _ a _ O H o with v|v;exact rR _<|h.lt a O H v c b;exact rR _<|h.lt O a H.s v b c) ((by
 let G:=f0 (gp w E L r) T;let N:=ix w E L;choose! f F g o b using λs (S:s∈G)=>show ∃l∈MS.i s.2,∃f∈MS.i s.2,N s.1.1 r l.1<N s.1.1 r f.1 from(W S).2;let c (s:PK):=N s.1.1 r (f s).1;let j {s d}(S:s∈G)(M:d∈G)(D:s.1=d.1)(O:Bf w s.2 d.2):c s<c d:=(b s S).te<|by unfold c;rw[<-D];exact Nat.div_le_div_right<|fc λz H=>QH ⟨(W H).1,(W H).2.te<|(h.lt (W S).1 (W M).1 D O (o _ S)<|F _ M).le⟩
 let I (V:Circle.Lb):=fC<|#(AP L V.1)/r^4;rw[(show CV U L r=#(U.sigma I) by simp[CV,xi,I])];refine Fo (λs=>⟨s.1,c s⟩) (λs S=>Zt.2 ⟨h.ring _ (W S).1,XQ<|(b s S).te<|Nat.div_le_div_right<|YE.t Xd⟩) λs S d M e=>?_;let D:=JA (λz:Σ _:Circle.Lb,N0=>z.1) e;let a:=JA (λz:Σ _:Circle.Lb,N0=>z.2) e;by_contra J;rcases h.split _ (W S).1 _ (W M).1 D J with v|v;·exact(j S M D v).ne a
 exact(j M S D.s v).ne a.s):_)))<|by
  have H (s)(m:s∈(f0 (iu C A B L t) T)):∃l∈L,∃x∈s.2,x∈aD C A B l t/\s.1.1∈oF C A l x:=(W m).2;choose! f u x O D hp using H;let Q (l):=(aD C A B l t).sigma<|oF C A l;rw[<-(by simp[Q,PA,Ha,xi]:#(L.sigma Q)=PA C A B L t)];exact Fo (λs=>⟨f s,x s,s.1.1⟩) (λs m=>Zt.2 QG) λs S d M e=>let D:x s=x d:=QG;h.xD (W S).1 (W M).1 QG (O _ S) QG)) _))
end Dk
namespace KL
open MS Pw Dk
variable{A B Y:N O}{x y w:O}{k t r:R}{E:Bool}{U:N Circle.Lb}{C:e}{s:PK}{T:N PK}
def kp C A t(s:PK)(Y:N O):=∃x∈s.2,∃y∈s.2,x≠y/\s.1.1∈n C A t x y/\x∈Y/\y∈Y/\∀z∈Y,z∈s.2->z=x\/z=y
open AA
variable{I:Circle.Rw Y U}
def px C A t x y:=n C A t x y∪n C A t y x
def sE(I:Circle.Rw Y U)E C A t:={e∈(ed U<|I.Ht E)|e.1.1∈px C A t (I.p<|AA.d.a e) (I.p<|AA.d.b e)}
lemma dw(I:Circle.Rw Y U)(h:Ly I.w E B U T)(W:Y⊆B)(S:s∈T)(K:kp C A t s Y):∃e∈sE I E C A t,e.1=s.1/\I.p (AA.d.a e)∈s.2:=by let V:=Circle.X I.w;let⟨x,F,y,Z,J,o,M,v,q⟩:∃x∈s.2,∃y∈s.2,V x<V y/\s.1.1∈px C A t x y/\x∈Y/\y∈Y/\∀z∈Y,z∈s.2->z=x\/z=y:=(by let⟨x,D,y,O,g,o,M,v,q⟩:=K;rcases GY (h.r S D O g)with e|e;exact⟨_,D,_,O,e,Vf _ o,M,v,q⟩;exact⟨_,O,_,D,e,FR _ o,v,M,QG⟩);let L(z)(m:z∈Y):∃i<#Y,I.p i=z:=YQ I.ve;obtain⟨i,u,rfl⟩:=L _ M;obtain⟨j,P,rfl⟩:=L _ v;refine⟨⟨s.1,i,j⟩,ZD (md.2 ⟨h.ring _ S,I.V.2 ⟨u,h.a S F⟩,I.V.2 ⟨P,h.a S Z⟩,(Yf λe=>J.ng<|I.mono e u),?_⟩) o,rfl,F⟩;intro l G H;by_contra! c;let K:=I.V.1 G;let D:=I.b _ _ H K.1;let O:=I.b _ j c P;let R:=I.mb l K.1;rcases q _ R (h.j s S (I.p i) F (I.p j) Z _ (QH QG) D O)with e|e;exact D.ne<|JA _ e.s;exact QG
def GS{u c}(h:Circle.GD w u B)(D:c⊆u)(O:Y⊆B):Circle.GD w c Y:=λ_ m _ n a _ g=>h _ (D m) _ (D n) a _<|O g
def nb w E B U:=∑V∈U,#(Mk w E B V)
lemma BM(v:w≠0)(o:Ij (Circle.X w) (B:SZ C0))(c:Circle.GD w U B)(O:∀V∈U,V.1∈A)(D:∀V∈U,0<V.2)(F:B⊆Y)(u:0<t)(K:0<k)(r:R)(E:Bool):t*k^2*nb w E B U<=t*k^2*(5*Fe A Y B U w E t r+4*#U)+1920*t^2*#B*k^3+320*#U^2:=by let⟨T,h,H⟩:=((by
  choose D h using λV:Circle.Lb=>order (B:=Mk w E B V)<|o.mono YD;exact⟨U.sigma D,⟨v,o,λ_ m=>(Zt.1 m).1,QG,QG,QG,QG⟩,let a:=ft (s:=U) λV _=>(h V).1;by rw[xi];rwa[sS,<-VF,Fq,uQ,MO _ 4]at a⟩):∃T:N PK,Ly w E B U T/\(∑V∈U,#(Mk w E B V))<=5*#T+4*#U);unfold nb;linarith only[NU (t*k^2) H,NU (5*t*k^2)<|h.cS O D F t r,((let a:=D;let b:=tx w E (sT A Y t) r;show t*k^2*#(l (Vh b A t) T)<=32*(12*t^2*#B*k^3+2*#U^2)by
 let⟨Y,D,S⟩:∃Y⊆B,#(l (Vh b A t) T)<=32*#{s∈T|kp b A t s Y}:=(by
 let G:=l (Vh b A t) T;let Q:=kp b A t;let H (s)(m:s∈G):=(let b:=h.ID (W m).1;let c:=h.h _ (W m).1;show #B.powerset<=32*#(l (Q s) B.powerset) by
 let⟨x,o,y,q,F,P⟩:=(W m).2;let H:#(B \ s.2).powerset<=#(l (Q s) B.powerset):=by
   refine Fo (λV=>nI x<|nI y V) ?_ ?_;intro V v;let O:=Zw.1 v;refine QH ⟨QG,x,o,y,q,F,P,Yr ..,Yt<|Yr ..,?_⟩;intro z Z h;rcases Ym.1 Z with rfl|e;exact Or.inl rfl;rcases Ym.1 e with rfl|e;exact Or.inr rfl;exact QG;let D (V)(m:V∈(B \ s.2).powerset):nI x (nI y V) \ s.2=V:=by let O:=Zw.1 m;apply Finset.ext;intro z;simp;constructor;rintro⟨rfl|rfl|m,h⟩;exact False.elim<|h o;exact False.elim<|h q;exact m;exact QG
   exact λV m L n e=>QG
 refine Lt ?_<|XZ H;rw[card_powerset,card_powerset,Iz b,c,(XD:32=2^5),<-Xw];have:=fc b;rw[(XO:5+(#B-5)=#B)]);let O:=lower G _ H;rw[<-VF,SW G _ Q] at O;let N:=powerset_nonempty B;let⟨Y,u,M⟩:=Qx B.powerset (λY=>#{s∈G|Q s Y}) N;refine⟨Y,Zw.1 u,NN ?_<|XH N⟩;let D:=O.t<|XZ<|Ur _ _ M;rw[Xu,MO #B.powerset] at D;exact D.t<|Zj<|XZ<|fc<|UF _ YD);let⟨p,P,O,q⟩:=Circle.eU (B:=Y)<|h.mono.mono D;let I:Circle.Rw Y U:=⟨w,h.z,GS c Subset.rfl D,p,P,O,q⟩;have J:=fc D;let C:=sE I E b A t;calc _<=32*(t*#C*k^2):=ZW<|XZ<|S.t<|XZ<|by choose! f F O c using λs (S:s∈{s∈T|kp b A t s Y})=>dw I h D (W S).1 (W S).2;refine Fo f F ?_;intro s S d D e;let H:=c _ S;rw[e] at H;exact h.xD (W S).1 (W D).1 QG H<|c _ D
 _<=_:=Lt (Lt (by gcongr;omega)<|ZU<|show(2*t)*#C*k^2<=12*t^2*#Y*k^3+2*#U^2 by let G:=ed U<|I.Ht E;let D:C⊆G:=YD;let v:AA.d.j G #Y:=AA.vD<|λ_ _ _ h=>(I.V.1 h).1;let O:=λV h=>(a V h).le;exact(En.CN XO K (by intro i j;refine Lt (Fo (λe=>e.1.1) ?_ ?_) (by rw[jw];exact YG.t<|NJ (PQ ..)<|PQ ..:#(px b A t (I.p i)<|I.p j)<=2*t);intro e c;let⟨c,D,O⟩:=W c;rw[<-D,<-O];exact(W c).2;intro e c f F h;let⟨c,D,O⟩:=W c;let⟨F,H,o⟩:=W F;let q:=(I.V.1 (md.1 (W c).1).2.1).2.1;let u:=(I.V.1 (md.1 (W F).1).2.1).2.1;unfold Circle.ps at q u;change e.1.1=f.1.1 at h;rw[D,h] at q;rw[H] at u;exact Ee (Ix h<|q.s.t u) (D.t H.s)<|O.t o.s) (v.sub D)<|(dG<|λ_ _ m _ n=>I.lU O m n).sub D).t<|(Nj ((let a:=C;let b:=lf<|I.k E;ft λi _=>fc<|UF _<|fb (UF _ D)<|UF _ D).t<|TT<|λ_ m _ n=>I.Cy O m n) _).tq JR) XG))]
end KL
namespace HL
section
open MS Pw Dk
variable{A B:N O}{p x y w:O}{m t i d l:R}{E:Bool}{V:Circle.Lb}{U:N Circle.Lb}{F:ℤ->N Circle.Lb}{μ:O->ℤ}
def o B(μ:O->ℤ):=K μ B
structure St(A B:N O)(μ:O->ℤ)(F:ℤ->N Circle.Lb)(l d:R):Prop where
 center:∀i,∀V∈F i,V.1∈A
 rV:∀i,∀V∈F i,0<V.2
 cJ:∀i x,#{V∈(F i)|V.1=x}<=d
 Dw:2<=l
 f:∀x∈B,l<=#{V∈(F<|μ x)|Circle.ps V x}
lemma dT B μ(p:O->R):(∑i∈o B μ,∑x∈Sh.SJ B μ i,p x)=∑x∈B,p x:=Vw (λ_ m=>QF _ m) p
abbrev po B μ:=by simpa using dT B μ<|λ_=>1
lemma St.iE(h:St A B μ F l d)i:#(F i)<=#A*d:=Mt.cB QP (h.center i)<|λx _=>h.cJ i x
def Y(U:N Circle.Lb)y:={u∈U|Circle.ps u y}
def Qa(L:2<=l)(P:∀y∈B,l<=#(Y U y)):#B*l^2<=4*#U^2:=by let p(x:O)(z:Circle.Lb×Circle.Lb):=Circle.ps z.1 x/\Circle.ps z.2 x;let T (x)(j:x∈B):l^2<=2*#(f0 (p x) U.offDiag):=(Nw (P _ j) 2).t<|D (by rw[sq,QD];have:=nA #(Y U x) (L.t<|P _ j);omega)<|S<|fc (λz h=>let⟨s,G,n⟩:=XJ h;QH ⟨XK ⟨(W s).1,(W G).1,n⟩,(W s).2,(W G).2⟩:(d0<|Y U x)⊆f0 (p x) U.offDiag);let H(z)(h:z∈(d0 U)):#{x∈B|p x z}<=2:=Circle.tP (XJ h).2.2 QG;let e:=lower _ _ T;rw[<-VF,SW _ _ p]at e;refine e.t<|(S<|Ur _ _ H).t ?_;rw[sq,QD];omega
variable(h:St A B μ F l d)
include h
def St.b i(y)(m:y∈Sh.SJ B μ i):l<=#(Y (F i) y):=(ZB m)▸h.f _ (ZA m)
def St.pair:#B*l^2<=4*#(o B μ)*(#A*d)^2:=by let s (i)(_:i∈o B μ):#(Sh.SJ B μ i)*l^2<=4*(#A*d)^2:=(Qa h.Dw<|h.b i).t<|S<|ZQ<|h.iE i;let e:=Ur _ _ s;rw[<-Zl,po]at e;exact e.tq G
def oa B μ(F:ℤ->N Circle.Lb)w E:=∑i∈o B μ,KL.nb w E (Sh.SJ B μ i) (F i)
end
section
open MS Pw Dk
variable{A B:N O}{L:N PC}{w:O}{n m t r W d l a:R}{E:Bool}{F:ℤ->N Circle.Lb}{μ:O->ℤ}
def first(W m a d:R):=W*(m*(a*d))
def z(W m a d t r:R):=m*d*(W^2*a^2)/(t^2*r^4)
def k W a t r:=W^3*a^2*(t*(2*r^7)+(2*r^7)^2)/t^3
def cS W m a d t r:=first W m a d+z W m a d t r+k W a t r
variable(h:St A B μ F l d)
include h
lemma St.Tf L:(∑i∈o B μ,pr (F i) L)<=#(o B μ)*(d*∑p∈A,#(AP L p)):=Ur _ _<|λi _=>(let a:O->R:=(λx=>#(AP L x));let b:=h.center i;let c:=h.cJ i;(by classical
 rw[T,<-Vw b];exact ft λy j=>let h(x)(G:x∈{x∈(F i)|QP x=y}):a (QP x)<=a y:=QG;(Ur _ _ h).t<|v<|c y:(∑x∈(F i),a (QP x))<=_))
def St.Fe(e:w≠0)(T:24<=t)(f:0<r)(O:#A<=n)(H:40000<=W)(s:lg n<=W)E:(∑i∈o B μ,Dk.Fe A B (Sh.SJ B μ i) (F i) w E t r)<=cS W #(o B μ) #A d t r:=by unfold Dk.Fe cS;rw[sS,sS,(λC B μ A t=>(by unfold PA qt;rw[YF];apply nN rfl;grind[Ha,aD,kF,dT]:(∑i∈o B μ,PA C A (Sh.SJ B μ i) (sT A B t) t)=qt C A B t))];refine NJ (NJ ((h.Tf _).t<|(S<|S<|(by rw[AI];let L:=tJ A B t;rcases L.eN with H|h;grind[tJ];let⟨l,i,e⟩:=Ux L (mK A) h;let⟨_,j,f⟩:=Qk i;let d:=rL (XO:12<=mK A l) (λ_ m=>lW<|ZA<|show _∈L from m) e;nlinarith:_<=_).t<|v (XO:4612<=W)).tq<|by unfold HL.first;ring)<|let a:=s;by
 rw[HL.z,JN bP];let L:=sT A B t;let s (i)(_:i∈o B μ):CV (F i) L r*r^4<=pr (F i) L:=by unfold CV pr;rw[Zl];exact ft λ_ _=>Nat.div_mul_le_self ..
 let e:=ft s;rw[<-Zl]at e;rw[MO<|t^2,<-Mu];exact(v<|e.t<|h.Tf L).t<|(Iq G).t<|S (by rw[AI,sq,Mu];refine(S ?_).t<|SK A B T O H a;rw[VF];exact ft λl d=>(v (ZB d).1).tq G:t^2*(∑p∈A,#(AP (sT A B t) p))<=_)) ?_;rw[k,JN bP,MO];let J:=2*r^7;let b:=λx X=>Mw (Z w E (sT A B t) x r<|ix w E (sT A B t) x r X) r X;let c:(∀p d,#(b p d)<=J):=λ_ _=>mZ f (ay e f ..) _;let D (l)(m:l∈sT A B t):t^2*Ha b A B t l<=4612*(t*J+J^2)*(mK A l)^2:=(by exact(S<|ft (s:=aD b A B l t)<|λy _=>tC b A l y).t<|let c:#(Ad b A l)<=mK A l*J:=UL.trans<|Ur _ _<|λp _=>Xd.trans<|YE.t<|c p l.1;(RI XO (λ_ m=>by let⟨p,P,m⟩:=Xj m;exact ZK m λh c=>LG _ (Qk c).2) ZS<|λy m=>(Qk m).2.t<|tC ..).t XG:_<=4*t^2*(mK A l*J)+4608*(mK A l*J)^2).t<|YY (NU (t*mK A l*J) (ZB m).1) (zl<|mK A l^2*J^2)<|zl<|t*J*mK A l^2;let e:=NU t<|ft D;rw[<-VF,<-VF,Xu t<|4612*_] at e;unfold qt;rw[(G:t^3=t*t^2),Mu];exact e.t<|(S<|SK A B T O H s).t<|(Iq G).t<|v<|v<|(v (XO:4612<=W)).tq (Uw W 2).s
end
open MS Pw Dk
variable{A B:N O}{k n m t r W d l a b:R}{F:ℤ->N Circle.Lb}{μ:O->ℤ}
def Bn W a b m d l t r k:=t*k^2*(b*l)<=18*t*k^2*cS W m a d t r+3840*t^2*b*k^3+640*m*(a*d)^2
variable(h:St A B μ F l d)
include h
lemma St.bound(T:24<=t)(R:0<r)(K:0<k)(S:#A<=n)(q:40000<=W)(L:lg n<=W):Bn W #A #B #(o B μ) d l t r k:=by let I:=o B μ;let⟨v,s,p,j⟩:=Circle.CT (b0 I F) B;let b:=Sh.SJ B μ;let C:=oa B μ F v;let Q:=#B*l;let⟨J,g⟩:∃J,Q<=2*C J:=(by
 let O(i)(_:i∈o B μ):#(b i)*l<=KL.nb v true (b i) (F i)+KL.nb v false (b i) (F i):=by let s:=lower _ _<|h.b i;unfold Y at s;rw[SW ..]at s;unfold KL.nb;rw[<-sS];refine s.t<|ft ?_;intro V _;refine D (w ?_) YG;intro x G;let⟨G,P⟩:=Qk G;exact ZF.2<|(Circle.ME P v).imp (λm=>QH ⟨G,m⟩)<|λm=>QH ⟨G,m⟩
 let s:=ft O;rw[<-Zl,po,sS]at s;change Q<=C true+C false at s;by_cases e:Q<=2*C true;exact⟨true,e⟩;exact⟨false,XO⟩);let H(i)(M:i∈I):=KL.BM s (p.mono (KF ..:(b i:SZ C0)⊆B)) (KL.GS j E YD) (h.center i) (h.rV i) YD (XO:0<t) K r J;let f i:=Dk.Fe A B (b i) (F i) v J t r;let c:=cS W #I #A d t r;change t*k^2*Q<=18*t*k^2*c+3840*t^2*#B*k^3+640*#I*(#A*d)^2;linarith only[by let e:=ft H;simp[sS,<-Zl,<-VF] at e;change t*k^2*C J<=t*k^2*(5*(∑i∈I,f i)+4*∑i∈I,#(F i))+1920*t^2*(∑i∈o B μ,#(b i))*k^3+320*∑i∈I,#(F i)^2 at e;rwa[po] at e,NU (t*k^2) g,NU (t*k^2)<|h.Fe s T R S q L J,NU (t*k^2) (by exact(Ur I _<|λi _=>h.iE i).t<|(NI _ (XO:0<W)).t<|(VN ..).t<|VN ..:_<=c),(Ur I _<|λi _=>Nw (h.iE i) 2)]
end HL
namespace JS
open Br
variable{n W u q H a b m d l t r k i:R}
structure M(n W u q H a b m d l:R):Prop extends Ck.SC n W u q H where
 mp:0< m
 bp:0<b
 lp:0<l
 p:q*a<=W*n
 X:l<=a
 RX:q^2*d<=W*n
 h:m<=25*q^2
 lB:m*l<=W^40*n
 mY:n^4<=W^2*q^3*b*l^3
 pair:b*l^2<=4*m*(a*d)^2
structure x(W m q t:R):Prop where
 rH:24<=t
 hi:W^20*m*t<=q^3
 lo:q^3<=W^21*m*t
 Wi:q<=W^22*t
structure Wn(n W q r:R):Prop where
 pos:0<r
 lo:W^300*n<=q^5*r^4
 hi:q^5*r^4<=W^301*n
def wd(h:Ck.SC n W u q H):∃r,Wn n W q r:=by
 let L:=W^300*n;let z:=h.np;let w:=h.wp;let s:0<L:=by positivity
 let c:∃r:R,L<=q^5*r^4:=ZG L<|(YW B).t<|NI _<|A h.qp _;let r:=DZ c;let f:L<=q^5*r^4:=yi c;let p:0<r:=Nf λe=>by rw[e]at f;simp at f;omega
 exact⟨r,p,f,(by by_cases j:r=1;simpa[j,OG,Yu]using((NW h.qp F).t<|(NQ _<|A h.up 1000).t<|(bu h).t<|NI _<|A w 300).t F;exact(S<|Nw (F:r<=2*(r-1)) 4).t<|(Iq G).t<|S (Yf<|aF c (F:r-1<r)).le:q^5*r^4<=16*L).t<|(v<|Br.tY h 16).tq<|by ring⟩
lemma M.Lv(h:M n W u q H a b m d l):∃t,x W m q t:=by
 let w:=h.wp;let p:=h.mp;let⟨s,z,c,e⟩:=bG P (by calc _<=q*q^2:=ZY (v<|S h.h)<|v<|(U h.toSC 600 20 21).t<|bQ h.toSC 21
   _=_:=G:W^20*m*24<=q^3);let V:=24*s;let f:q^3<=W^21*m*V:=e.t<|(Iq G).t<|v<|v<|U h.toSC 2 20 21;refine⟨V,F,by rwa[<-Mu],f,?_⟩;apply YU<|A h.qp 2;calc _<=25*W^21*(q^2*V):=ZZ<|D f<|ZT<|ZU h.h
  _<=_:=v<|U h.toSC 25 21 22
  _=_:=G
structure Z(l W t k:R):Prop where
 pos:0<k
 hi:W^4*t*k<=l
 lo:l<=2*(W^4*t)*k
lemma x.pos(h:x W m q t):0<t:=Zz h.rH
section
variable(h:M n W u q H a b m d l)
include h
section
variable(j:x W m q t)
include j
def M.Kc:W^14*t*m*(a*d)^2<=b*l^3:=by apply YU<|NX (A h.wp 2)<|A h.qp 6;exact ZX<|ZY ((ZU<|Nw (NB h.p h.RX) 2:W^16*m*t*(q*a*(q^2*d))^2<=_))<|(NB j.hi h.mY).tq G
lemma M.Ra:∃k,Z l W t k:=let⟨k,K,c,e⟩:=bG (NX (A h.wp _) j.pos)<|NN (ZW<|D (ZY (ZU h.pair)<|ZT<|ZT<|ZT<|U h.toSC 4 4 14)<|h.Kc j)<|NX h.bp<|A h.lp 2;⟨k,K,c,e⟩
end
lemma M.first:144*HL.first W m a d<=b*l:=by apply YU<|A h.wp 46;rw[<-Mu,MO<|W^46];exact(v<|(U h.toSC 144 46 47).t<|bQ h.toSC 47).t<|by apply YV<|NX (A h.qp 3)<|A h.lp 2;calc _=W*(m*l)*(q*a)*(q^2*d)*(q*l):=by rw[HL.first];ring
 _<=_:=D (NB (NB (NB (S h.lB) h.p) h.RX)<|(S h.X).t h.p)<|ZZ (ZU h.mY:W^44*n^4<=_)
def M.Ss:q*a^2<=W^6*(b*l):=by apply YV<|NX (A h.qp 3)<|A h.lp 2;calc _<=(W*n)^2*(W*n)^2:=ZX<|NB (ZQ h.p)<|ZQ<|(ZU h.X).t h.p
 _<=_:=ZZ (ZU h.mY:W^4*n^4<=_)
variable(j:x W m q t)
include j
def M.y:n^2*q^3<=W^124*(b*l)*t^2:=by apply YU<|A h.np 2;calc _<=W^2*(b*l)*(q^3*l)^2:=ZZ (ZU h.mY:q^3*n^4<=_)
 _<=_:=ZW<|ZU<|Nw ((v j.lo).t<|(Iq G).t<|(NU (W^21*t) h.lB).tq G:q^3*l<=W^61*n*t) 2
lemma M.z(e:Wn n W q r):144*HL.z W m a d t r<=b*l:=by let J:=HL.z W m a d t r;let Z:=q^2*(J*(t^2*r^4));let f:=h.np;let w:=h.wp;let p:=j.pos;apply YU (P:0<W^130*n*t^2);calc _=144*W^130*n*(t^2*J):=by ring
 _<=_:=v<|v<|U h.toSC 144 130 300
 _<=_:=v e.lo
 _=q^3*Z:=G
 _<=_:=S (by apply YU<|A h.qp 2;calc _<=_:=S<|S<|Nat.div_mul_le_self ..
  _=W^2*m*(q^2*d)*(q*a)^2:=G
  _<=_:=NB (NB (S h.h) h.RX)<|ZQ h.p
  _=25*W^5*(q^2*n^3):=G
  _<=_:=v<|U h.toSC 25 5 6
  _=_:=G:Z<=W^6*n^3)
 _=W^6*n*(n^2*q^3):=G
 _<=_:=S<|h.y j
 _=_:=G
end
def Jc(h:Ck.SC n W u q H)i(c:i<100000:=by decide):W^i<q:=(qw (Br.tY h 2) c).te<|bQ h 100000
variable(h:M n W u q H a b m d l)
include h
variable(w:x W m q t)
include w
def M.j(g:Wn n W q r)(K:Z l W t k)(x:HL.Bn W a b m d l t r k):False:=by
 let T:=2*r^7;let f:t^3*(b*l)<=72*(W^3*a^2*(t*T+T^2)):=(by
  let e:b*l<=36*HL.cS W m a d t r:=(let V:=t*k^2*(b*l);let c:4*(3840*t^2*b*k^3)<=V:=by calc _=t*k^2*b*(15360*t*k):=G
    _<=t*k^2*b*(W^4*t*k):=S<|v<|v<|(Br.tY h.toSC 15360).t<|YW B
    _<=_:=(S K.hi).tq<|by ring
   let Y:4*(640*m*(a*d)^2)<=V:=by apply YU<|NX (A h.wp 14) w.pos;calc _=2560*(W^14*t*m*(a*d)^2):=G
    _<=_:=S<|h.Kc w
    _=2560*b*l*l^2:=G
    _<=_:=S<|Nw K.lo 2
    _=10240*W^8*t*V:=by ring
    _<=_:=v<|v<|U h.toSC 10240 8 14
   by unfold V at c Y;unfold HL.Bn at x;apply YU<|NX w.pos<|A K.pos 2;exact YY c Y x);unfold HL.cS at e;let c:b*l<=72*HL.k W a t r:=YY e h.first<|h.z w g;unfold HL.k at c;exact(S c).t<|(Iq G).t<|NU 72<|Nat.div_mul_le_self _<|t^3);let J:=T;let P:=w.pos;rcases ka J t with e|e;apply(Jc h.toSC 10).ng;apply YV<|A (h.lp.te h.X) 2;exact h.Ss.t<|(S<|NN ((MO ..).le.trans (ZW<|D (ZY (NI _ P) f)<|(by gcongr:_<=72*(W^3*a^2*(t*t+t^2))):t^2*(b*l)<=144*W^3*a^2*t^2))<|A P _).t<|(Iq G).t<|v<|U h.toSC 144 9 10;apply(let i:=h.toSC;λ(e:q^6<=W^152*r^14)=>by apply(Jc i 7373).ng;apply YV<|A i.qp 140;calc _=(q^47)^3:=G
   _<=_:=Nw (by calc _=q^35*(q^6)^2:=G
    _<=_:=S<|Nw e 2
    _=W^304*(q^5*r^4)^7:=G
    _<=_:=S<|Nw g.hi 7
    _=_:=G:_<=W^2411*n^7) 3
   _=W^7233*(n^3)^7:=G
   _<=_:=S<|Nw i.o 7
   _=W^7233*(2*q)^140:=G
   _<=_:=S<|Nw (nA q<|Br.tY i 2) 140
   _=_:=G);rw[Ww q 5];exact(S w.Wi).t<|(Iq G).t
  <|(NU (W^22) (by apply YU<|A h.np 2;calc _=n^2*q^3*(q^2*t):=G
     _<=_:=v<|h.y w
     _=W^124*q^2*(t^3*(b*l)):=G
     _<=_:=S f
     _<=_:=S<|S<|S<|NZ (v e) _
     _=576*W^127*r^14*(q*a)^2:=by ring
     _<=_:=S<|Nw h.p 2
     _=576*W^129*(n^2*r^14):=G
     _<=_:=v<|U h.toSC 576 129 130
     _=_:=G:q^5*t<=W^130*r^14)).tq G
end JS
namespace Jt
variable{n W u q H t i T p:R}
def PW:R:=10^24
def mS n:=2^(xo 2 (n^3)/20)
structure Sa(n q:R):Prop where
 h:∃j:R,q=2^j
 s:q^20<=n^3
 o:n^3<=(2*q)^20
def dY(h:0<n):Sa n<|mS n:=⟨⟨(xo 2<|n^3)/20,rfl⟩,by rw[mS,<-wU];exact(NW P E).t<|Zp _ (A h _).ne',by rw[mS,<-Uw,<-wU];exact(NV F _).le.trans<|NW P F⟩
lemma Sa.root(h:Sa n q):∃p,0<p/\q<=p^2/\p^2<=4*q:=by obtain⟨j,rfl⟩:=h.h;exact⟨2^(j/2+1),L,by rw[<-wU];exact NW L F,by rw[<-wU,(B:4=2^2),<-Xw];exact NW L F⟩
def Sa.Wi(h:Sa n q)(e:2<=T)(c:T^PW<=n)i(a:20*(i+1)<=PW:=by decide):T^i<=q:=by apply YU (B:0<2);apply(NK (B:20≠0)).1;exact D (D (D (D (ZQ<|v e)<|Iq<|by rw[<-Uw,<-wU,xu 20])<|(NW F a).t c)<|YW L) h.o
def hE(o:0<n)(P:0<u)(f:0<q)(e:u*q<=n):∃H,n<=u*q*H/\u*q*H<=2*n:=let⟨k,g,h,c⟩:=Br.bG bP e;⟨2*k,c.tq G,E⟩
lemma Sa.pos(h:Sa n q):0<q:=by obtain⟨j,rfl⟩:=h.h;simp
lemma Ri(h:Ck.SC n W u q H)(P:p^2<=4*q):(p*u)^1300<=n^99:=by apply(NK (B:2≠0)).1;calc _=_:=by rw[<-uw,<-wU,<-wU,xu 1300]
 _<=_:=Nw (nA (u^2) P) 1300
 _=(q^20)^65*(4*u^2)^1300:=by ring
 _<=_:=NB (Nw h.s 65)<|let z:4*u^2<=u^3:=(v<|(Br.tY h 4).t h.b).tq (Uw u 2).s;(Nw z 1300).t<|(wU u 3 1300).ge.t<|(NW h.up B).t<|h.PW.t<|(YW (B:6≠0)).t<|(NQ _<|A h.up 1000).t<|Br.bu h
 _=_:=by rw[<-wU,<-Ww]
 _<=_:=by rw[<-wU];exact NW h.np B
end Jt
namespace Gr
variable{ι α I:Type}{P X Y:N O}{D:N Q}{F:N PC}{n C T d M b t h k R:N0}
open Lb
lemma pj{S}[DE α]{f}(w:#S<=n)(K:#(i0 f S)<=M)(u:0<M):∃g:ι->α×N0,(∀x,(g x).1=f x)/\#(i0 g S)<=2*M/\∀z,#{x∈S|g x=z}<=n/M+1:=by
  let V(y):={x∈S|f x=y};let l:=n/M+1;let r(y)(x):=if h:x∈V y then((V y).equivFin ⟨x,h⟩).1 else 0;let g(x):=(f x,r (f x) x/l);let J:0<l:=EU _;refine⟨g,λ_=>rfl,?_,?_⟩
  · let H:(i0 g S)⊆i0 (λz=>(z.1,z.2)) ((i0 f S).sigma<|λy=>fC<|#(V y)/l+1):=λz a=>ZK a λx O=>have Q:x∈V (f x):=QH<|ZJ O rfl;QK ⟨⟨f x,r (f x) x/l⟩,Zt.2
        ⟨QF f O,XQ<|ZN<|Nat.div_le_div_right<|by simpa[r,Q]using((V<|f x).equivFin _).isLt.le⟩,rfl⟩;refine(fc H).t<|Xd.trans ?_;rw[xi];simp[Yc,sS,Fq,nK,Yu];try simp only[Nat.cast_id,KN]
    rw[jw];exact NJ (by apply YV J;rw[Zl];exact(ft<|λy _=>Nat.div_mul_le_self #(V y) l).t<|(Vq f S).ge.t<|w.t (qv _ u).le) K
  exact λ⟨y,z⟩=>(Fo (λx=>r y x%l)
      (λx _=>XQ<|Nat.mod_lt _ J) λx O c G B=>let⟨O,Z⟩:=W O;let⟨G,p⟩:=W G;have o:=Prod.mk.inj Z;have A:=Prod.mk.inj p;have U:x∈V y:=QH<|ZJ O o.1;have e:c∈V y:=QH<|ZJ G A.1;have H:=by let h:=o.2;let q:=A.2;rw[o.1] at h;rw[A.1] at q;exact(Nat.div_add_mod ..).s.t ((congrArg₂ (·+·)
        (JA (l*·)<|h.t q.s) B).t<|Nat.div_add_mod ..)
    by simp[r,DV U,DV e] at H;exact JA Subtype.val<|(V y).equivFin.j<|VH H).t (Yc _).le
def BF P n b:=∀s:N0,0<s->s^16<=n->∀L⊆P×ˢ P,s^2*#L<=4*n^2->s^3*(#(br L)+#L)<=b*n^3
section
variable[DE α][DE I]{f:O->α}{g:O->I}
def Lq(F:N PC)(f:O->α)(g:O->I)k:=∀U⊆F,(∀i∈U,∀j∈U,f i.1=f j.1/\g i.2=g j.2)->#(K Sq U)<=k
def oM(h:∀z,#{x∈X|f x=z}<=n/M+1)(A:#X<=n)(O:M<=n):M*#(sM X f)<=2*n^2:=let o:#(sM X f)<=#X*(n/M+1):=cB QP (λ_ Z=>(QV (W Z).1).1) λz _=>(Fo UP (by intro t l;grind[W (W l).1])<|λ_ a _ b e=>E).t<|h<|f z;(S o).t<|(Iq G).t<|(NB A (by rw[Za,Yu];have:=Uv n M;omega:M*(n/M+1)<=2*n)).tq G
end
def DC P n b:=∀{α I:Type}[DE α][DE I]{M k:N0}{X Y:N O}{f:O->α}{g:O->I}{F:N PC},0<M->M^16<=n->X⊆P->Y⊆P->#(K f X)<=M->#(K g Y)<=M->F⊆X×ˢ Y->Lq F f g k->#F^4<=b^2*M*n^6*k^2
def ob(r:BF P n b)(m:#P=n):DC P n<|64*b:=by
 intro α I hα hβ M k X Y f g F A B O S N hg J hl;let x:=(fc O).tq m;let y:=(fc S).tq m;let⟨c,V,o,uf⟩:=pj x N A;let⟨p,Q,z,ug⟩:=pj y hg A;let l:=(YW ZS).t B;let L:=sM X c∪sM Y p;let G:M*#L<=4*n^2:=Lt (XZ YG)<|by rw[Za];exact(NJ (oM uf x l)<|oM ug y l).tq JR
 let s:=M.sqrt;let hv:=qP.2 A;let Z:s^2<=M:=qL _;let W:M<=4*s^2:=(Zq M).le.trans jN;let hr:=r s hv ((ZQ<|Nat.sqrt_le_self _).t B) L (DK (YD.t XG)<|YD.t XG)<|(Zj Z).t G;let q:Lq F c p k:=λU h K=>hl U h λi H j hj=>let⟨a,b⟩:=K i H j hj;E;let h:#F^2<=(64*b)*s*n^3*k:=ZW<|ZY (Lt ((by
  refine(Ho F<|rF c p).t<|NB ?_ ?_;rw[<-Fa];exact cB QP (by intro z G;obtain⟨i,H,rfl⟩:=QJ G;let u:=QV<|J H;exact Xa ⟨QF _ u.1,QF _ u.2⟩) λw _=>let U:={i∈F|(rF c p i).1=w};Lt (Fo UP (by intro t q;obtain⟨i,H,rfl⟩:=QJ (Qk q).1;exact QF Sq (E))<|λ_ a _ b e=>E)<|q U YD<|λi H j o=>Prod.mk.inj<|(Qk H).2.t (Qk o).2.s;let L:=sM X c∪sM Y p;refine Lt (fc (t:=br L∪L.diag) ?_)<|YG|>.trans (by rw[diag_card]);intro t x;obtain⟨⟨i,j⟩,q,rfl⟩:=QJ x;let⟨q,(e:rF c p i=rF c p j)⟩:=Qk q;let⟨u,v⟩:=QV<|J (QV q).1;let⟨O,V⟩:=QV<|J (QV q).2;simp only[rF,Prod.mk.injEq] at e;have A:(i.1,j.1)∈L:=Vf _<|ZD (ZL u O) e.1.1;rcases eq_or_ne (i.1,j.1) (i.2,j.2) with l|l;exact FR _<|mem_diag.2 ⟨A,l⟩;exact Vf _<|ZD (XK ⟨A,(FR _<|QH ⟨ZL v V,e.1.2⟩),l⟩) e.2))<|(ZT<|ZT<|NB (o.t<|ZU W)<|z.t<|ZU W:_<=(2*(4*s^2))*(2*(4*s^2))*k*(#(br L)+#L)))<|(ZU hr:_<=64*s*k*(b*n^3));exact Lt ((ZZ<|Nw h 2:_<=(64*b)^2*s^2*n^6*k^2)) XG
structure bE(P:N O)(D:N Q)(n T:N0):Prop extends Dt P D n T where
 bg:1000<=T
 e:lg n+1<=T
 i:DC P n T
def TB(p:Dt P D n C)(h:DC P n b)(S:1000<=T)(O:lg n+1<=T)(G:C<=T)(H:b<=T):bE P D n T:=by refine⟨⟨p.iE,p.cQ,p.pos,p.ma.t<|v G,p.d⟩,S,O,?_⟩;intro _ _ _ _ _ _ _ _ _ _ _ f g l o x y z A;exact(h f g l o x y z A).t XG
abbrev bE.u(h:bE P D n T)(f:T<=R):=TB h.toDt h.i (h.bg.t f) (h.e.t f) f f
def bE.Z(h:bE P D n T):0<T:=Zz h.bg
lemma bE.card(h:bE P D n T)(x:X⊆P):#X<=n:=(w x).tq h.iE
def pr C n:=10^12*lg n+C
def iT{V}(h:∀i∈V,∀j∈V,i<=j+(k:ℤ)):#V<=k+1:=by rcases V.eN with f|f;simp[f];let a:=V.min' f;exact(w (λi H=>QI.2 ⟨ks _ _ H,h i H a<|gF ..⟩:V⊆Icc a (a+k))).t<|by rw[IQ];omega
abbrev gN{x y}(h:x-y<=(k:Q)):=let l:=IH y;let g:=IJ x;Int.le_of_lt_add_one<|by exact_mod_cast(XL:(⌊x⌋:Q)<⌊y⌋+(k:Q)+1)
variable[DE α][DE I]{f:O->α}{g:O->I}{π:Q->ℤ}
def vL D(π:Q->ℤ)z:=#{t∈D|π t=z}
def Rp(X Y:N O)(f:O->α)(g:O->I)(π:Q->ℤ)(R:N0):=∀i∈X×ˢ Y,∀j∈X×ˢ Y,f i.1=f j.1->g i.2=g j.2->π (Sq i)<=π (Sq j)+(R:ℤ)
def bE.V(h:bE P D n T)(j:0<M)(w:M^16<=n)(o:X⊆P)(c:Y⊆P)B K(hw:Rp X Y f g π R)(W:R+1<=T)(S:F⊆X×ˢ Y)(q:∀i∈F,d^4*T^4*M*vL D π (π<|Sq i)^2<=n^2):=show d*#F<=n^2 by
 rcases F.eN with l|l;simp[l];let⟨i,Z,m⟩:=Qx F (λi=>vL D π<|π<|Sq i) l;let k:=vL D π<|π<|Sq i;let e:Lq F f g<|T*k:=λU H J=>by refine(cB π (λx o=>QF π o) ?_).t<|nA k<|(by refine iT λx G y O=>?_;apply ZK G;intro x o;apply ZK O;intro y c;apply ZK o;intro u A;apply ZK c;intro v p;exact hw u E v E E E:_<=_).t W;intro z r;apply ZK r;intro v q;apply ZK q;intro u A;exact(fc<|UF _<|λx hx'=>ZK hx' λu A=>let a:=QV<|S<|H A;h.cQ _ (o a.1) _<|c a.2).t<|m u<|H A
 apply(NK (XD:4≠0)).1;exact Lt (Iq<|uw ..)<|ZW<|ZY (ZU<|h.i j w o c B K S e)<|(ZT<|q i Z:_<=n^2*n^6)
end Gr
namespace Gl
variable{M κ α:Type}{P X Y:N O}{D:N Q}{F:N PC}{n C T r d m a b h k i:R}{v:O}
open Gr
section
variable[DE α][DE κ]
def wg{v:α->R}{S}{O}f(g:M->N κ)(J:∀i∈S,g i⊆O)(G:∀d∈O,#(K f {i∈S|d∈g i})<=m)(V:∀i∈S,v (f i)<=#(g i)):(∑a∈K f S,v a)<=#O*m:=let Z:=b0 S<|λi=>{f i}×ˢ g i;let H(z:α×κ):z∈Z↔∃i∈S,f i=z.1/\z.2∈g i:=by simp only[Z,DU,fp,jg,eq_comm]
 Lt (b:=#Z) (let q(a)(A:a∈K f S):v a<=#{z∈Z|z.1=a}:=by apply ZK A;exact λi c=>(V i c).t<|Fo (λd=>(f i,d)) (λd l=>QH E) L
  let y:=ft q;by rw[fF]at y;exact y.t YE)<|cB UP (λz o=>QG) λd l=>(Fo QP (λz o=>QA)<|λ_ a _ b e=>E).t<|G d l
def mq{S:N M}{O:N κ}(f:M->α)(g:M->N κ)x(l:∀d∈O,#(K f {i∈S|d∈g i})<=m)o:=by simpa using wg (v:=λ_=>k) f g x l o
def rd(X:N O)z:=K (λx=>‖x-z‖) X
lemma rC(c:Pp P)(x:X⊆P){z}(f:z∈P):#(rd X z)=#X:=Fj<|λ_ m _ e=>QA
def Rs(h:Dt P D n C)(f:X⊆P){z}(g:z∈P):rd X z⊆D:=Yg.2<|λx m=>h.cQ _ (f m) z g
def CO{A:N M}{f:M->Q}(h:∀x∈A,∀y∈A,f x-f y<=(k:Q)):=iT λi c j g=>by obtain⟨x,l,rfl⟩:=QJ c;obtain⟨y,o,rfl⟩:=QJ g;exact gN<|h _ l _ o
lemma fL{a b:Q}(h:⌊a⌋=⌊b⌋):a-b<=1:=by have:=IH a;grind[IJ]
end
def NR(X:N O)(c:O->O->Q)r:=∀x∈X,∀y∈X,c x y<=r
def Bs X c n T r:=∃A⊆X,n<=T*#A/\NR A c r
lemma Bs.up{c}{a b}(h:Bs X c n T a)(g:a<=b):Bs X c n T b:=let⟨A,f,l,S⟩:=h;⟨A,f,l,λx m y n=>(S _ m _ n).t g⟩
lemma first c(f:n<=T*#X):∃r:Q,0<=r/\Bs X c n T r/\∀t:Q,0<=t->Bs X c n T t->r<=t:=by let V(A:N O):=nI (0:Q)<|K (λp=>c p.1 p.2)<|A×ˢ A;let d(A:N O):=(V A).max'<|insert_nonempty ..;let⟨A,l,G⟩:=Ux {A∈X.powerset|n<=T*#A} d<|ZG X E;refine⟨d A,le_max' _ _<|Yr ..,⟨A,Zw.1<|ZA l,(W l).2,λx j y L=>le_max' (V A) _<|Ym.2<|.inr<|QK ⟨(x,y),E,rfl⟩⟩,?_⟩;intro t J⟨B,o,f,S⟩;refine(G B E).t ?_;apply max'_le;intro z Z;rcases Ym.1 Z with rfl|g;exact J;obtain⟨⟨x,y⟩,h,rfl⟩:=QJ g;exact S _ E _ E
def p(f:O->Q)x y:=f x-f y
def TD(f:O->Q)(x:O):ℤ:=⌊f x⌋
def Lk(X Y:N O)(f g:O->Q)(φ:Q->Q):=∀x∈X,∀y∈Y,|φ ‖x-y‖-f x-g y|<=2
variable{f g:O->Q}{φ:Q->Q}
lemma Lk.symm(h:Lk X Y f g φ):Lk Y X g f φ:=λy o x l=>by rw[Nv,sub_right_comm];exact h x l y o
def Lk.lB(h:Lk X Y f g φ)(c:bE P D n T)(q:X⊆P)(S:Y⊆P)(U:0<n)(K:Bs Y (p g) n (T^64) 2):#(i0 (TD f) X)<=T^66:=by
 let⟨A,V,Q,R⟩:=K;let L:#(i0 (TD f) X)*#A<=#D*7:=by refine(mq (TD f) (rd A) (λ_ e=>Rs c.toDt (V.t S)<|q e) (?_)<|λ_ e=>(rC c.toDt.d (V.t S)<|q e).ge);intro d _;refine CO λx l z o=>?_;let⟨y,S,e⟩:=QJ (W l).2;let⟨w,Z,J⟩:=QJ (W o).2;let l:=(Xm<|h x (W l).1 y<|V S).1;let o:=(Xm<|h z (W o).1 w<|V Z).2;rw[Nv,e]at l;rw[Nv,J]at o;simp;let j:=R w Z y S;rw[p]at j;linarith
 apply YV U;exact ZW<|Lt (XZ Q)<|(ZX<|(ZU L).t<|by gcongr;exact c.ma;have:=c.bg;omega:_<=T^64*(T*n*T))
def ik(φ:Q->Q)(i:PC):ℤ:=⌊φ<|Sq i⌋
def Lk.Ss(h:Lk X Y f g φ)(Z:#Y<=n)(W:∀z,T^64*#{x∈X|TD f x=z}<=n)(q:F⊆X×ˢ Y)(U:∀i∈F,∀j∈F,ik φ i=ik φ j):T^64*#F<=6*n^2:=by
 refine(Wr.ch UP E ?_).t<|(nA (6*n) Z).tq G;intro y _;let a(i:PC):=TD f i.1;let R:#(K a<|{i∈F|i.2=y})<=6:=by refine CO λi c j J=>?_;let L:=Qk c;let⟨B,Q⟩:=Qk J;let l:=QV<|q L.1;let A:=QV<|q B;let o:=(Xm<|h _ l.1 _ l.2).1;let w:=(Xm<|h _ A.1 _ A.2).2;let H:φ ‖i.1-i.2‖-φ ‖j.1-j.2‖<=1:=fL<|U i L.1 j B;rw[L.2]at o H;rw[Q]at w H;norm_num;linarith
 exact Lt (Wr.ch a E λz _=>(S<|Fo QP (λi c=>let⟨m,e⟩:=Qk c;E) λi c j J u=>E).t<|W z)<|Zj R
def Hv{I}{π}(h:∀z∈I,n<=d*vL D π z):#I*n<=d*#D:=by let l:=lower _ _ h;unfold vL at l;rw[<-VF,fF]at l;exact l.t<|S YE
def Lk.e(h:Lk X Y f g φ)(c:bE P D n T)(V:X⊆P)(A:Y⊆P)(Q:T^1056<=n)(J:n<=T*#X)(K:n<=T*#Y)(R:Bs X (p f) n (T^64) 2)(U:Bs Y (p g) n (T^64) 2):Bs X (p f) n (T^64) 1:=by
 let y:=c.Z;let l:=(Qw y _).te Q;by_contra O;have j(z):T^64*#(X.filter λx=>TD f x=z)<=n:=og<|λS=>O ⟨_,YD,S.le,λ_ a _ b=>fL<|(W a).2.t (W b).2.s⟩;let π:=λd=>⌊φ d⌋;let F:=(X×ˢ Y).filter λi=>T^44*vL D π (ik φ i)<=n;let G:=X×ˢ Y \ F;have B:T^3*#F<=n^2:=c.V bP (by rw[<-wU];exact Q) V A
  (h.lB c V A l U) (h.symm.lB c A V l R) (by rintro⟨x,y⟩ l ⟨z,w⟩ G A c;apply gN;change φ ‖x-y‖-φ ‖z-w‖<=_;grind[(Xm<|h x (QV l).1 y (QV l).2).2,(Xm<|h z (QV G).1 w (QV G).2).1,fL A,fL c]:Rp X Y (TD f) (TD g) (λd=>⌊φ d⌋) 6) (Zz c.bg) YD λi q=>by calc
  _=T^82*vL D π (ik φ i)^2:=by unfold ik π;ring
  _<=_:=ZY ((ZT<|NW y XD:_<=T^88*vL D π (ik φ i)^2))<|ZQ (W q).2
 have u:#(G.image<|ik φ)<=T^45:=by apply YV l;refine(Hv (π:=π) (D:=D) (d:=T^44) ?_).t<|(XZ c.ma).tq JR;intro z o;apply ZK o;exact λi q=>let⟨S,H⟩:=Xr q;E
 have N:T^3*#G<=n^2:=by apply NO _<|Qw y 61;rw[<-Mu,<-Xw];refine(Lt (Wr.ch (ik φ) E λ_ _=>h.Ss (c.card A) j (YD.t Yd) E)<|Zj u).t ?_;rw[<-Mu];exact Zj ((ZU (by have:=c.bg;omega:6<=T)).t
  <|(Ww T 45).ge.t<|NW y XD)
 have:=NN (by have L:=Kq (KF ..:F⊆X×ˢ Y);rw[Fa] at L;calc
  _<=T*(T*#X*(T*#Y)):=XZ<|by rw[sq];exact NB J K
  _=T^3*(#G+#F):=L.s▸JR
  _<=_:=by rw[Za];omega:T*n^2<=2*n^2)<|Qw l _;have:=c.bg;omega
lemma se{a b}(A:0<a):Bs X (p<|λx=>a*f x) n T b↔Bs X (p f) n T (b/a):=by simp[Bs,NR,p,vf A,MO a,sW]
def aI{j:Q}(R:bE P D n T)(Z:X⊆P)(w:Y⊆P)(N:T^1056<=n)(z:n<=T*#X)(G:n<=T*#Y)(u:0<=j)(B:∀x∈X,∀y∈Y,|φ ‖x-y‖-f x-g y|<=j):Bs X (p f) n (T^64) j/\Bs Y (p g) n (T^64) j:=by
 let q:T<=T^64:=YW XD;let⟨r,H,l,V⟩:=first (p f)<|z.t<|Zj q;let⟨s,I,o,c⟩:=first (p g)<|G.t<|Zj q;let t:=max r s;suffices J:t<=j from⟨l.up E,o.up E⟩;by_contra! h;let q:=u.tl h;let a:=2/t;let A:0<a:=bP;let O:a*t=2:=E;let U:Lk X Y (λx=>a*f x) (λy=>a*g y)<|λd=>a*φ d:=λx S y l=>by rw[<-Zb,<-Zb,aM,Yo A];exact(ll E A.le).tq O
 let W:=(vI A.ne').2 (by rw[MO,O]);let L:=(se A).2<|l.up<|(xf ..).tq W.s;let K:=(se A).2<|o.up<|(xr ..).tq W.s;exact((max_le (V _ bP<|(se A).1<|U.e R Z w N z G L K)<|c _ bP<|(se A).1<|U.symm.e R w Z N G z K L).tl<|div_lt_div_of_pos_right hN A).ne W.s
end Gl
end Cr
open Cr.Gr Cr.Gl
namespace Cr
open Real
namespace Tn
variable{P A B X U:N O}{D:N Q}{a x y z t:O}{r s h:Q}{n C T k:N0}{α I:Type}
lemma pP{α I}{A}{B}(H:(n0 B)){r:α->I->Prop}[∀x,Dl<|r x][∀y,Dl<|λx=>r x y](h:∀x∈A,T<=k*#(l (r x) B)):∃b∈B,#A*T<=k*#B*#{x∈A|r x b}:=let d{n}{w:I->R}(h:n<=k*∑a∈B,w a):∃a∈B,n<=k*#B*w a:=(let⟨a,H,b⟩:=Qx B w H;⟨a,H,h.t<|by rw[Mu];exact S<|by simpa using ft b⟩);d<|Lt (Iq L)<|Lt (ft h)<|Iq<|by simp only[<-VF,FW];rw[YF]
def Z(U:N O)r:=∀x∈U,∀y∈U,‖x-y‖<=r
def Qp{c}(p:0<c)(J:0<s):∃k:R,∀(A:N O)(x:O)(r:Q),0<r->(∀y∈A,‖y-x‖<=c*r)->∃U⊆A,#A<=k*#U/\Z U (s*r):=by
 let⟨B,_,l,g⟩:=(isCompact_closedBall (0:O) c).finite_cover_balls (XB:0<s/2);let G(z:O)(o:‖z‖<=c):∃t∈l.toFinset,‖z-t‖<s/2:=by simpa[Metric.mem_ball,dist_eq_norm]using g<|YM o
 refine⟨#l.toFinset,?_⟩;intro A x r H h;let f:=λy:O=>(y-x)/r;let F(y)(i:y∈A):1<=1*#{t∈l.toFinset|‖f y-t‖<s/2}:=by rw[OM];exact XH<|let⟨t,q,w⟩:=G (f y) (by rw[Wv,cr,XR H.le];exact(vF H).2<|h y i);⟨t,E⟩
 let⟨t,_,Y⟩:=pP (let⟨t,h,_⟩:=G 0<|YM p.le;E) F;rw[Yu,OM]at Y;refine⟨_,YD,Y,?_⟩;intro y i z o;let g:=Yn (f y) t<|f z;rw[Nv t]at g;let h:‖f y-f z‖<=s:=YA (ZB i)<|ZB o;rw[<-sub_div,Yh,Wv,cr,XR H.le]at h;exact(vF H).1 h
def Bw P n T s:=∃A⊆P,∃B⊆P,∃a∈A,∃b∈B,a≠b/\n<=T*#A/\n<=T*#B/\Z A (s*‖b-a‖)/\Z B (s*‖b-a‖)
def Z.u(H:Z A r)(h:r<=s):Z A s:=λx c y f=>(H x c y f).t h
def Jw(C:N0)(hs:0<s):∃T:N0,∀n>6,∀P D,Dt P D n C->Bw P n T s:=by let X:=(0:R0);let⟨k,hk⟩:=Qp (hN:X<1) (hN:X<1/8);let⟨j,hj⟩:=Qp (hN:X<2) (bP:0<s/2);let K:=2*k;let L:=6*K*C;refine⟨K*j+L*j,?_⟩;intro n hn P D q;let H:0<n:=XO;let⟨r,hr,⟨c,hc⟩,Q⟩:∃r:R0,0<r/\(∃x,n<=2*#{y∈P|‖y-x‖<=r})/\∀x∈P,n<=2*#{y∈P|r<=‖y-x‖}:=(by
 let G:=λr=>∃x:C0,n<=2*#{y∈P|‖y-x‖<=r};have hc:=q.iE;have c:(n0<|f0 G D):=have f:=XE (XO:0<#P);let⟨x,i⟩:=f;let⟨y,H,h⟩:=Qx P (λz=>‖z-x‖) f;⟨_,QH ⟨q.cQ y H x i,x,by rw[Yi h];omega⟩⟩;let r:=(f0 G D).min' c;let⟨F,h⟩:=Qk<|gF _ c;change G r at h;refine⟨r,?_,h,?_⟩
 · rcases(q.pos r F).eq_or_lt with g|g;·let⟨x,i⟩:=h;let N:={y∈P|‖y-x‖=r};have M:{y∈P|‖y-x‖<=r}⊆N:=λy H=>QH ⟨ZA H,(Qk H).2.antisymm<|g ▸ nZ _⟩;have:=(fc M).t (Lt (fc (t:={x}) λy H=>have c:=(Qk H).2;jg.2<|qZ.1<|Kz.1<|c.t g.s) ZS:#N<=3);omega
   exact g
 intro x i;by_contra! h;let A:={y∈P|¬r<=‖y-x‖};have f:n<=2*#A:=by have c:=cA (s:=P)<|λy=>r<=‖y-x‖;unfold A;omega
 let⟨y,H,h⟩:=Qx A (λz=>‖z-x‖)<|XE XO;let⟨H,hg⟩:=Qk H;exact hg<|ks _ _<|QH ⟨q.cQ y H x i,x,f.t<|XZ<|fc (E)⟩);let⟨A,G,hA,F⟩:=hk {y∈P|‖y-c‖<=r} c r hr ZS;let J:=G.t<|KF ..;let w:n<=K*#A:=E;let⟨x,O⟩:=XE<|NY<|H.te w;rw[QX,inv_mul_eq_div] at F;let N:=J O;let⟨d,Z,hr',Y,f,hu,h⟩:=(let B:={y∈P|r<=‖y-x‖};let l:=H;let ub:=KF ..;let m:=Q x N;let p:∀y∈B,r<=‖y-x‖:=E;(let R (b:C0)(d:R0):=∃y∈A,‖y-b‖=d;let W (b)(h:b∈B):#A<=3*#(f0 (R b) D):=Eg (f:=λy=>‖y-b‖) (λy H=>QH ⟨q.cQ y (J H) b<|ub h,y,H,rfl⟩) 3 λd _=>Lt (Fo (t:={d}) (λz=>‖z-b‖) (λ_ u=>E) λ_ u _ v=>q.d b (ub h) _ E _ E) ZS;let⟨d,_,W⟩:=pP (show(n0 D) from⟨_,q.cQ x N x N⟩) (r:=R) W;let Y:={b∈B|R b d};let H:n<=6*K*C*#Y:=by apply NO _ l;exact ZW<|ZY (NB m w)<|(XZ<|W.t<|Zj<|XZ q.ma:2*K*(#B*#A)<=2*K*(3*(C*n)*#Y))
 let h (b)(h:b∈Y):r<=2*d/\∀a∈A,d/2<=‖b-a‖/\‖b-a‖<=2*d:=by
  let⟨m,y,H,i⟩:=Qk h;rw[Nv] at i;let hm:r<=2*d:=by linarith[p b m,Yn b y x,F y H x O]
  refine⟨hm,λa w=>?_⟩
  constructor<;>linarith[Yn b y a,Yn b a y,F y H a w,F a w y H]
 let⟨b,m⟩:=XE<|NY<|l.te H;by grind[KF]:∃e:R0,0<e/\r<=2*e/\∃Y⊆B,n<=(6*K*C)*#Y/\∀a∈A,∀b∈Y,e/2<=‖b-a‖/\‖b-a‖<=2*e));let⟨U,i,hU,ht⟩:=hj A x d Z<|λy f=>(F y f x O).t XL;let⟨V,o,hV,S⟩:=hj Y x d Z E;let u:n<=K*j*#U:=jN;have v:n<=L*j*#V:=hu.t (by rw[Mu L];exact XZ hV);let⟨a,G⟩:=XE<|NY<|H.te u;obtain⟨b,M⟩:=XE<|NY<|H.te v;let g:=(h _ (i G) _<|o M).1;exact⟨U,i.t J,V,o.t<|f.t<|KF ..,a,G,b,M,λQ=>by rw[Q,yu,Xz] at g;linarith,u.t<|Zj<|VN ..,v.t<|Zj<|qa ..,ht.u jN,S.u jN⟩
def m a t(z:O):=(z-a)/t
lemma j(c:z≠0):uj<|m a z:=λx y H=>by grind[m]
lemma M a z x y:‖m a z x-m a z y‖=‖x-y‖/‖z‖:=by rw[m,m,<-sub_div,Yh,Wv]
abbrev pX(p:Dt P D n C)g a:=(⟨(Dj _<|j g).t p.iE,by intro x c y f;apply ZK c;intro u o;apply ZK f;intro v G;exact QK ⟨_,p.cQ u o v G,(M ..).s⟩,Kg.2 λd i=>div_nonneg (p.pos d i) bP,Xd.trans p.ma,λx c y f t H h=>by obtain⟨x,O,rfl⟩:=QJ c;obtain⟨y,q,rfl⟩:=QJ f;obtain⟨t,l,rfl⟩:=QJ H;rw[M,M]at h;exact JA _<|p.d _ O _ q _ l<|(div_left_inj'<|zi.2 g).1 h⟩:Dt (K (m a z) P) (K (·/‖z‖) D) n C)
lemma yh(x y:O):‖x-y‖^2=(x.re-y.re)^2+(x.im-y.im)^2:=by rw[Complex.sq_norm,Ky,Nx,Kx,sq,sq]
abbrev er x y:=(Nx ..)▸Hx (x-y)
abbrev EC:=ℤ×ℤ
def gd(s:Q)(x:O):EC:=(⌊s*x.re⌋,⌊s*x.im⌋)
def gC(i:0<=s)(g:∀x∈X,∀y∈X,s*‖x-y‖<=(k:Q)):#(K (gd s) X)<=(k+1)^2:=by
 let H(f:O->Q)(c:∀x y,|f x-f y|<=‖x-y‖):#(K (λx=>⌊s*f x⌋) X)<=k+1:=CO λx o y G=>by rw[<-Zb];exact(ll E i).t<|g x o y G
 rw[sq];exact(w<|Yg.2<|QA).t<|(Fa ..).le.trans<|NB (H _ er)<|H _<|λx y=>(Kx ..)▸Ox (x-y)
end Tn
namespace RF
variable{x y:O}
open Tn
def WE(x y:O):=x.re*y.im-x.im*y.re
end RF
open Cr.RF (WE)
namespace Rf
open Tn
variable{P X Y:N O}{D:N Q}{a b x y u v j:O}
section
variable{d:Q}
def dO(x y:O):=x.re*y.re+x.im*y.im
def DO x y:|dO x y|<=‖x‖*‖y‖:=by simpa[dO,qx]using Hx<|conj x*y
lemma ia(g:‖u‖<=4)(V:‖v‖<=4)(o:|2*dO u x|<=d)(G:|2*dO v x|<=d):|WE u v| *‖x‖<=8*d:=by
 let H(a b:Q)(H:|a|<=4)(h:|b|<=4):|a*(2*dO u x)-b*(2*dO v x)|<=8*d:=(js ..).t<|by rw[aM a,aM b];linarith only[Yl H o bP hN,Yl h G bP hN]
 let f:=H _ _ ((Ox v).t V)<|(Ox u).t g;let i:=H _ _ ((Hx v).t V)<|(Hx u).t g;rw[(by unfold dO WE;ring:v.im*(2*dO u x)-u.im*(2*dO v x)=2*WE u v*x.re),aM,aM,Yo hN]at f;rw[(by unfold dO WE;ring:v.re*(2*dO u x)-u.re*(2*dO v x)=-(2*WE u v*x.im)),Ay,aM,aM,Yo hN]at i;exact(ll (Jx _) bP).t<|YA f i
end
variable{s:Q}{n T K:R}
def De(x j y:O):=‖x-y‖^2-‖j-y‖^2
abbrev sF{a b:Q}h:=show|a-b|<=1 from Xo ⟨Yk<|fL h.s,fL h⟩
def Ep(x y:O):=‖x-y‖
abbrev sy(H:0<n)(h:n<=T*#X):=XE<|NY<|H.te h
abbrev OA(hp:bE P D n K)(W:K^1056<=n)z g h H(w:NR X Ep s)(U:NR Y Ep s):=let Z:=2*s^2;(by let V:=(A hp.Z 1056).te W;obtain⟨u,c⟩:=sy V h;obtain⟨v,J⟩:=sy V H;obtain⟨⟨i,d,e,O⟩,_⟩:=aI (φ:=λa=>a^2) hp z g W h H (bP:0<=Z) (λx o y f=>let b:=w _ o _ c;by rw[show‖x-y‖^2-‖x-v‖^2-(‖u-y‖^2-‖u-v‖^2)=-(2*dO (x-u) (y-v))by simp[yh,dO,Nx,Kx];ring,Ay,aM,Yo hN];exact ll ((DO ..).t<|(Yl b (U _ f _ J) (nZ _)<|(nZ _).t b).tq G) hN);exact⟨v,J,i,d,e,λx o y f=>Xo ⟨by let T:=‖y-v‖^2;change-Z<=‖x-v‖^2-T;linarith[show T-‖x-v‖^2<=Z from O y f x o],O x o y f⟩⟩:∃v∈Y,∃i⊆X,n<=(K^64)*#i/\∀x∈i,∀j∈i,|De x j v|<=Z)
end Rf
namespace HP
open Tn
open Rf (Ep sy)
variable{P S X:N O}{D:N Q}{a x y u:O}{r:Q}{n T:R}
def rY(u a x:O):=u*(x-a)
def ES(X:N O)u a r:=∀x∈X,|(rY u a x).im|<=r
lemma RN(f:‖u‖=1)a x y:‖rY u a x-rY u a y‖=‖x-y‖:=by rw[rY,rY,<-Zb,Yh,Nk,f,OM]
def Di(C:bE P D n T)(q:T^1056<=n)(U:‖u‖=1)(s:0<=r)(F:S⊆P)(V:ES S u a r)(M:2*n<=T*#S):Bs S Ep n (T^64)<|4*r:=by
 let L:=rY u a;let f(z:C0):=(L z).re;let Q:=(Qw C.Z 1056).te q;let X:=S;let c:=sy bP M;let⟨A,p,B,d,l,K,R⟩:∃A⊆X,∃B⊆X,#X<=2*#A/\#X<=2*#B/\∀a∈A,∀b∈B,f a<=f b:=(by
  let w(x:C0):={t∈X|f t<=f x};let⟨z,Z,j⟩:=Qx X f c;let e:w z=X:=Yi j;let⟨x,c,g⟩:=Ux {x∈X|#X<=2*#(w x)} f<|ZG z E;let A:={t∈X|f x<=f t};let B:={t∈X|f t<f x};let i:#X<=#A+#B:=by refine(fc ?_).t<|cu A B;intro t o;rcases OZ (f x) (f t)with O|O;exact E;exact E
  refine⟨w x,YD,A,YD,(Qk c).2,?_,λ_ m _ n=>E⟩;by_contra! h;let⟨y,H,W⟩:=Qx B f<|XE XO;exact(Qk H).2.ng<|g y<|QH ⟨E,(XO:#X<=2*#B).t<|XZ<|fc (E)⟩);let v{A:N C0}(h:#S<=2*#A):n<=T*#A:=by apply YU (XD:0<2);exact M.t<|(XZ h).tq JR
 let⟨_,⟨Y,H,J,k⟩⟩:=aI (f:=λa=>-f a) (g:=f) (φ:=id) C (p.t F) (d.t F) q (v l) (v K) (bP:0<=2*r) (by
  intro x G y o;let O:0<=‖x-y‖-((L y).re-(L x).re)/\‖x-y‖-((L y).re-(L x).re)<=2*r:=(by rw[Nv,<-RN U a];let g:=Jx<|L y-L x;rw[Nx,Kx,an<|XY<|R x G y o] at g;constructor;exact XY<|(Yb _).t<|er (L y)<|L x;linarith only[g,V _<|p G,V _<|d o,js (L y).im (L x).im]);rw[id,aL]
  constructor<;>linarith);refine⟨Y,H.t d,J,?_⟩;intro x W y o;rw[Ep,<-RN U a];refine(Jx _).t ?_;rw[Nx,Kx];linarith only[(Xo ⟨Yk<|show(L y).re-(L x).re<=2*r from k _ o _ W,k _ W _ o⟩:|(L x).re-(L y).re|<=2*r),V _<|d<|H W,V _<|d<|H o,js (L x).im (L y).im]
end HP
namespace Sk
variable{X Y Z:N Q}{a b f g h r s t x y:Q}{H K k:R}{I M α:Type}
def Bx(s:Q)x:=⌊s*x⌋
def span s X:=#(i0 (Bx s) X)
lemma cQ(S:0<=s)(h:Bx s x=Bx s y):s*|x-y|<=1:=by simpa[<-Zb,aM,an S]using Rf.sF h
def nw{S:N I}{f:I->Q}(h:∀i∈S,∀j∈S,s*|f i-f j|<=(K:Q))(G:0<=s):#(i0 (λi=>Bx s<|f i) S)<=K+1:=Gl.CO<|λi c j o=>by rw[<-Zb];exact(ll (Yb _) G).t<|h i c j o
lemma ma(S:0<=s)(h:∀x∈X,∀y∈X,s*|x-y|<=(K:Q)):span s X<=K+1:=nw h S
def ee[DE M](S:N I)(f:I->M):∃U⊆S,Ij f U/\#U=#(i0 f S):=let⟨U,O,o,G⟩:=Finset.exists_subset_injOn_image_eq_of_surjOn (f:=f) S _<|λx W=>QJ W;⟨U,O,o,E⟩
def Fk[DE M][DE α]{S}(f:I->M)(g:I->α)(W:∀A⊆S,(∀x∈A,∀y∈A,f x=f y)->#(i0 g A)<=K):#(i0 g S)<=#(i0 f S)*K:=let⟨U,O,c,l⟩:=ee S g;l▸cB f E (λk _=>let V:={i∈U|f i=k};by rw[<-Fj<|c.mono E];exact E)
abbrev u{S:N I}(f g:I->Q)c(h:∀x∈S,∀y∈S,Bx t (f x)=Bx t (f y)->s*|g x-g y|<=(K:Q)):=Fk _ _ λ_ o W=>nw (λx G y O=>h x (o G) y (o O)<|W _ G _ O) c
def sh(X Y:N Q):=i0 (λt=>t.1+t.2)<|X×ˢ Y
def TX(T:0<=t)(D:t<=s)(F:∀a∈Y,∀b∈Y,t*|a-b|<=(K:Q)):span t X*span s Y<=span s (sh X Y)*((K+2)*2):=by
 let⟨A,R,m,o⟩:=ee X<|Bx t;let⟨B,C,n,e⟩:=ee Y<|Bx s;let f(z:Q×Q):=Bx s<|z.1+z.2;unfold span;rw[<-o,<-e,<-Fa];refine cB f (λu p=>QF _<|QF _<|(fb R C) p) λd _=>?_;let S:={z∈(A×ˢ B)|f z=d};let G(z)(q:z∈S):z.1∈A/\z.2∈B:=QV<|ZA q;let J(x)(o:x∈S)(y)(F:y∈S):s*|(x.1+x.2)-(y.1+y.2)|<=1:=cQ (T.t D)<|show f x=f y from(ZB o).t (ZB F).s;let L:#(i0 QP S)<=K+2:=by rw[<-Fj<|m.mono<|λx o=>E];refine ma T λx o y hy'=>?_;apply ZK o;intro i c;apply ZK hy';intro j O;rw[(JR:i.1-j.1=(i.1+i.2-(j.1+j.2))-(i.2-j.2))];exact(ll (js ..) T).t<|by push_cast;exact YA (F _ (C (G i c).2) _<|C (G j O).2)<|(uO D<|Xb _).t<|J i c j O
 exact Lt (cB QP (λ_ o=>QF _ o)<|λx _=>by rw[<-Fj<|λi P j w h=>Ix ((ZB P).t (ZB w).s)<|n (G i<|ZA P).2 (G j<|ZA w).2 h];exact nw E<|T.t D:#S<=#(i0 QP S)*2)<|v L
def mj(Z:N Q)a b:=i0 (λt=>a*t.1-b*t.2)<|Z×ˢ Z
def Px(X:N Q)(H k:R)r:=∃x∈X,∃y∈X,∃z∈X,∃w∈X,1<=(H:Q)^k*|z-w|/\x-y=r*(z-w)
def FE(X:N Q)a b:=∃x∈X,∃y∈X,∃z∈X,∃w∈X,a=2*(z-w)/\(b=x-y\/b=x-y+(z-w))
end Sk
namespace Dy
open Sk Dv.Ey
variable{j e:Type}{S V W X Y Z:F0 j}{p q x y:j}{a b c d s t l h:Q}{f g:j->Q}{A B C E H K L M N R T i n:N0}
def aB(s:Q)(f:j->Q)x:=Bx s<|f x
abbrev Qd(j:Type):=(j×j)×j×j
def Re s f g(W:F0 j):=sM (sM W<|aB s g) λt=>(aB s f t.1,aB s f t.2)
def aj{t:Qd j}(O:0<=s)(h:t∈Re s f g S):(t.1.1∈S/\t.1.2∈S)/\(t.2.1∈S/\t.2.2∈S)/\s*|g t.1.1-g t.1.2|<=1/\s*|g t.2.1-g t.2.2|<=1/\s*|f t.1.1-f t.2.1|<=1/\s*|f t.1.2-f t.2.2|<=1:=let⟨o,G⟩:=QV<|ZA h;let u:=Prod.mk.inj (Qk h).2;⟨QV<|ZA o,QV<|ZA G,cQ O (Qk o).2,cQ O (Qk G).2,cQ O u.1,cQ O u.2⟩
section
variable{u:F0<|Qd j}
def ye(h:#(i0 (λp=>p.1.1) u)<=B)(k:∀S⊆u,(∀p∈S,∀q∈S,p.1.1=q.1.1)->#(i0 (λp=>p.1.2) S)<=A)(v:∀S⊆u,(∀p∈S,∀q∈S,p.1.2=q.1.2)->#(i0 (λp=>p.2.2) S)<=A)(hw:∀S⊆u,(∀p∈S,∀q∈S,p.1.1=q.1.1/\p.2.2=q.2.2)->#(i0 (λp=>p.2.1) S)<=A):#u<=B*A^3:=let f(z:Qd j):=z.1.1;let g(z:Qd j):=z.1.2;let l(z:Qd j):=z.2.2;D (cB f (λ_ F=>QF _ F)<|λx _=>let U:={p∈u|f p=x};let r(p)(P:p∈U):p∈u/\p.1.1=x:=Qk P;by rw[Uw];refine D (cB g (λ_ F=>QF _ F) ?_:#U<=#(i0 g U)*A^2)<|Zj<|k U YD<|λ_ P _ o=>(r _ P).2.t (r _ o).2.s;intro y _;let V:={p∈U|g p=y};let Q(p)(P:p∈V):p∈U/\p.1.2=y:=Qk P;rw[sq];let w:V⊆u:=YD.t YD;exact D (cB l (λ_ F=>QF _ F)<|λz _=>let W:={p∈V|l p=z};let G(p)(P:p∈W):p.1.1=x/\p.1.2=y/\p.2.2=z:=let J:=Qk P;⟨(r _ (Q _ J.1).1).2,(Q _ J.1).2,J.2⟩;(Fj<|λ_ P _ o O=>Ix (Ix ((G _ P).1.t (G _ o).1.s)<|(G _ P).2.1.t (G _ o).2.1.s)<|Ix O<|(G _ P).2.2.t (G _ o).2.2.s)▸hw W (YD.t w) λ_ P _ o=>⟨(G _ P).1.t (G _ o).1.s,(G _ P).2.2.t (G _ o).2.2.s⟩:#V<=#(i0 l V)*A)<|Zj<|v V w<|λ_ P _ o=>(Q _ P).2.t (Q _ o).2.s:#u<=#(i0 f _)*A^3)<|Zj h
end
def lF(f g:j->Q)a p:=f p+a*g p
def RO s f g a b c(p:Qd j):=let Z:=lF f g;(Bx s<|Z a p.2.1,Bx s<|Z b p.2.2,Bx s<|Z c p.1.2)
lemma nR{Q F J P}(O:0<=s)(o:s*|Q-J|<=1)(G:s*|F-P|<=1)(U:J=P):s*|Q-F|<=2:=by subst P;have:=ll (Jb Q J F) O;rw[Zo J F]at this;linarith
abbrev first(o:0<=s)(J:(10:Q)<=t)(G:|a|<=t)(F:s*|g x-g y|<=2)O:=(by rw[show f x-f y=lF f g a x-lF f g a y-a*(g x-g y)by unfold lF;ring];refine(ll (js ..) o).t ?_;rw[Za,aM,Xu s |a|];exact(aa (cQ o O)<|Yl G F XB XL).t jN:s*|f x-f y|<=t^2)
lemma z(o:0<=s)(P:(10:Q)<=t)(O:1<=t*|a|)(J:s*|f x-f y|<=2)(F:Bx s (lF f g a x)=Bx s (lF f g a y)):s*|g x-g y|<=t^2:=D (Ze XB O)<|by rw[Mu,Xu |a|,<-aM,(by unfold lF;ring:a*(g x-g y)=lF f g a x-lF f g a y-(f x-f y))];refine(ll (ll (js ..) o) XL).t ?_;rw[Za s];exact(ll (aa (cQ o F) J) XL).t jN
def ao{p:Qd j}(O:0<=s)(G:(10:R0)<=t)(k:|a|<=t)(r:|d|<=t^2)(v:|c|<=t)(Q:d*b=a)(U:p∈Re s f g S):s*|lF f g (d*c) p.1.1-(lF f g a p.2.1+d*(lF f g c p.1.2-lF f g b p.2.2))|<=t^4:=by
 let⟨_,_,o,F,J,P⟩:=aj O U;let w(x y z u:R0):s*|x-a*y-d*(z-c*u)|<=s*|x|+|a| *(s*|y|)+|d| *(s*|z|+|c| *(s*|u|)):=D (ll ((js ..).t<|aa (js ..) (by rw[aM];exact ll (js ..) bP:_<=|d| *(|z|+|c*u|))) O)<|by rw[aM,aM];exact Iq JR
 rw[(by unfold lF;rw[<-Q];ring:lF f g (d*c) p.1.1-(lF f g a p.2.1+d*(lF f g c p.1.2-lF f g b p.2.2))=(f p.1.1-f p.2.1)-a*(g p.2.1-g p.2.2)-d*((f p.1.2-f p.2.2)-c*(g p.1.1-g p.1.2)))];refine(w ..).t<|D XG (?_:1+t*1+t^2*(1+t*1)<=t^4);nlinarith[ll G<|qg t,ll G bP]
section
variable{p q:Qd j}
abbrev DT(G:0<=s)U r Q w J(hp:p∈Re s f g S)(z:q∈Re s f g S)(u:RO s f g a b c p=RO s f g a b c q):=let K:=d*c;let Z:=lF f g;(by
 let⟨O,o⟩:=Prod.mk.inj u;let⟨o,F⟩:=Prod.mk.inj o;let R(p:Qd j):=Z a p.2.1+d*(Z c p.1.2-Z b p.2.2);let P:=Z K;let T:=P q.1.1;refine(ll (show|P p.1.1-T|<=|P p.1.1-R p|+|R p-R q|+|T-R q|by exact(Jb _ (R q) _).t QG) G).t ?_;rw[Za,Za];refine(aa (aa (ao G U r Q w J hp)<|show s*|R p-R q|<=1+t^2*(1+1)by let B:=Z b p.2.2-Z b q.2.2;let C:=Z c p.1.2-Z c q.1.2;rw[show R p-R q=(Z a p.2.1-Z a q.2.1)+d*(C-B)by ring];refine(ll (kb ..) G).t ?_;rw[Za s,aM,Xu s |d|];exact aa (cQ G O)<|Yl Q ((ll (js ..) G).t<|by rw[Za];exact aa (cQ G F)<|cQ G o) bP bP)<|ao G U r Q w J z).t ?_;nlinarith[uO U bP,qg<|t^2-2]:_<=t^5)
end
def Cp S(s:Q)(f g:j->Q)d A:=∀Y⊆S,(∀x∈Y,∀y∈Y,s*|f x-f y|<=d/\s*|g x-g y|<=d)->#Y<=A
def Cp.cy(h:Cp S s f g d A){I:F0 e}(l:e->j)(F:∀i∈I,l i∈S)o:=h _ (Yg.2 F)<|by simp;exact o
abbrev FB{E:F0<|Qd j}(F:0<=s)(ht:10<=T)hb(hc:|c|<=T)(h:Cp S s f g ((T:R0)^2) A)(hl:E⊆Re s f g S)(k:∀p∈E,∀q∈E,RO s f g a b c p=RO s f g a b c q):=let v:(10:R0)<=T:=Qh ht;let O:(2:R0)<=(T:R0)^2:=jN;let w(p)(P:p∈E):=aj F<|hl P;ye eF (λU o J=>h.cy _ (λ_ P=>(w _<|o P).1.2) λp P q G=>let D:=let r(p)(P:p∈E):s*|g p.1.2-g p.1.1|<=1:=Zo (g p.1.1) (g p.1.2)▸(w _ P).2.2.1;nR F (r _<|o P) (r _<|o G)<|JA g<|J _ P _ G;⟨first F v hc D (Prod.mk.inj (Prod.mk.inj<|k _ (o P) _<|o G).2).2,D.t O⟩) (λU o J=>h.cy _ (λ_ P=>(w _<|o P).2.1.2) λp P q G=>let r(p)(P:p∈E):s*|f p.2.2-f p.1.2|<=1:=Zo (f p.1.2) (f p.2.2)▸(w _ P).2.2.2.2.2;let I:=nR F (r _<|o P) (r _<|o G)<|JA f<|J _ P _ G;⟨I.t O,z F v hb I (Prod.mk.inj (Prod.mk.inj<|k _ (o P) _<|o G).2).1⟩) λU o J=>h.cy _ (λ_ P=>(w _<|o P).2.1.1) λp P q G=>let r (p)(P:p∈E):s*|f p.2.1-f p.1.1|<=1:=Zo (f p.1.1) (f p.2.1) ▸ (w _ P).2.2.2.2.1;let⟨Q,u⟩:=J _ P _ G;⟨(nR F (r _<|o P) (r _<|o G)<|JA f Q).t O,(nR F (w _<|o P).2.2.2.1 (w _<|o G).2.2.2.1<|JA g u).t O⟩
structure AR(T:N0)(a b c d:Q):Prop where
 bg:10<=T
 oW:|a|<=T
 Dw:1<=(T:Q)*|b|three:|c|<=T
 kt:|d|<=(T:Q)^2
 eq:d*b=a
def Fw(W:F0 j)s N R T f:=∃X⊆W,#(W\X)<=R/\#(i0 (aB s f) X)<=T*N
def Fw.u(h:Fw W s N R T f)(F:T<=H)(O:R<=M):Fw W s N M H f:=let⟨X,J,G,o⟩:=h;⟨X,J,G.t O,o.t<|v F⟩
def Fw.r(h:Fw W s N R T f)(O:X⊆W)(o:#(W\X)<=M):∃V⊆X,#(W\V)<=M+R/\#(i0 (aB s f) V)<=T*N:=let⟨Y,J,k,G⟩:=h;⟨X∩Y,jb,(by grind[sdiff_inter_distrib_right,cu]:#(W\(X∩Y))<=#(W\X)+#(W\Y)).t F,(w<|ja _ Zh).t G⟩
lemma pP[DE e](l:j->e)W(P:0<K)(O:Z⊆W)(h:∀S⊆Z,(∀i,#{x∈S|l x=i}<=#W/K)->#S<=R):∃V⊆Z,#(Z\V)<=R/\#(i0 l V)<=K:=by let A(i):=#{x∈W|l x=i};let V:={x∈Z|#W/K<A (l x)};refine⟨V,YD,h _ Yd ?_,?_⟩;intro i;by_cases F:#W/K<A i;rw[(by ext x;simp only[FN,qF,WM,iff_false,V];exact λ⟨⟨G,o⟩,J⟩=>o QA:f0 (λx=>l x=i) (Z\V)=∅)];simp;exact(w QG).t<|og F;rcases zo #W with hw|hw;exact QG;apply YV hw;calc _=∑_∈i0 l V,#W:=ZS
 _<=∑i∈i0 l V,K*A i:=by apply ft;intro i F;apply ZK F;intro x G;rw[MO];exact(Nat.lt_mul_of_div_lt (Qk G).2 P).le
 _<=_:=by rw[<-VF];exact XZ<|(fF W (i0 l V) l).le.trans YE
def bm(T i:N0):=T^(128^i)
def LA(V:F0 j)s g(C M:N0):=∀Y⊆V,(∀x∈Y,∀y∈Y,(C:Q)*|g x-g y|<=2)->#(i0 (aB s g) Y)<=M
def nT(S:F0 j)s f g a(C:N0):={p∈(sM S<|aB s<|lF f g a)|(C:Q)*|g p.1-g p.2|<=1}
lemma tz(J:10<=T)(O:0<N)(w:T^16*M<=N):8*T*N*(n*(M*(T^12*n/N^2)))<=n^2:=by apply YV (XB:0<N^2);calc _<=8*T*N*n*M*(T^12*n):=ZX<|ZU<|Nat.div_mul_le_self ..
 _=n^2*N*(8*T*T^12*M):=G
 _<=_:=ZW<|ZU<|(ZT<|ZY (by gcongr;omega:_<=T*T*T^12)<|(NW F ZS:T^14<=_)).t w
def aY s f g(C:N0)a(p:j×j):=let Z:=aB s<|lF f g a;Z p.1=Z p.2/\1<(C:Q)*|g p.1-g p.2|
lemma Um{Y:F0 e}(l:j->e->Prop)(o:∀i∈X,A<=B*#(f0 (l i) Y))(F:∀y∈Y,#{i∈X|l i y}<=K):#X*A<=B*(#Y*K):=D (Iq ZS)<|D (ft o)<|D (Iq<|by simp only[<-VF,FW];rw[YF])<|D (XZ<|ft F)<|Iq ZS
def fe:=128^46*16+6
lemma FO(o:10<=T):T^fe=(bm T 46)^16*T^6:=by rw[bm,fe,Xw,wU]
def WN U V H:=V=U\/V=sh U U\/(∃a b,FE U a b/\V=sh U (mj U a b))\/∃B k:N0,B^k<=H/\∀x∈V,Px U B k x
def DL(W:F0 j)s g C R T E L:=∃V⊆W,#(W\V)<=R/\LA V s g C (T*L/E)
end Dy
namespace IT
open Sk Dy
variable{D:R->R}{B M T:R}
def DD B T M(D:R->R):=∃j≤M,∃k:R,T<=k/\k^600<=B^j/\(B^j)^2*T<=k*(D j)^2
end IT
namespace JP
open HP Sk Dy
open Rf (dO DO)
variable{V U:Type}{W X Y:F0 O}{F:F0 Q}{x y z u v t o Z:O}{r s p l g f:Q}{D:R->R}{n T q k m j K L N i B A:R}{G:O->O->Prop}
def RE(B j:R):=(B:Q)^j
def cV(s:Q)(x:O):=(Bx s x.re,Bx s x.im)
def lE(s:Q)(x y:O):=Bx s<|‖x-y‖^2
def pq(X:F0 O)(G:O->O->Prop):={z∈(X×ˢ X)|G z.1 z.2}
def lB X G s:=i0 (λt=>lE s t.1 t.2)<|pq X G
lemma Wg(b:2<=B)j:1<=RE B j:=OW<|by exact_mod_cast XO
lemma rn B j:0<=RE B j:=by rw[RE];simp
lemma Cc(O:0<=s)(h:cV s x=cV s y):s*‖x-y‖<=2:=let c:=Prod.mk.inj h;(ll (Jx _) O).t<|by rw[Nx,Kx,Za];linarith[cQ O c.1,cQ O c.2]
lemma Ll(O:x∈X)(c:y∈X)(h:G x y)s:lE s x y∈lB X G s:=QK ⟨(x,y),QH QA,rfl⟩
def fR(T:R)(u:O):=1<=(T:Q)*‖u‖
def e(T:R)u v:=1<=(T:Q)^2*|WE u v|
def wN(h:e T u v):WE u v≠0:=λO=>by norm_num[e,O]at h
def Lz(x y Z:O):=y-x+(Z-x)
def Hd x z y:=decide<|0<=WE (y-x) (z-x)
def lj(h:0<=s)(e:lE s x y=lE s x Z):|2*dO (Lz x y Z) (s*(y-Z))|<=2:=by rw[(by simp[dO,Lz,<-ox,Ky];ring:dO _ _=s*(‖x-y‖^2-‖x-Z‖^2)),aM,aM,an h,Yo P];exact(ll (cQ h e) P).tq JR
lemma Qg(O:Hd x z y=Hd x z Z):|WE (y-x)<|z-x|<=|WE (Lz x y Z)<|Lz z y Z|:=have:WE (Lz x y Z) (Lz z y Z)=-(2*(WE (y-x) (z-x)+WE (Z-x) (z-x))):=by simp[WE,Lz];ring
 by grind[Hd,WE]
lemma uT{A}(p q:V->Prop):#A<=#{x∈A|p x/\q x}+#{x∈A|¬p x}+#{x∈A|¬q x}:=by refine Lt (w ?_)<|YG.t<|NZ (YG) _;intro i h;simp;tauto
def Au X G s r i:=i0 (λp=>lE r p.1 p.2) {p∈(pq X G)|lE s p.1 p.2=i}
def oM X G s r i k:=k∈Au X G s r i
def HJ(G:O->O->Prop)x T y z:=G y z/\e T (y-x) (z-x)
def uU{A}(e:0<=s)(O:s<=r)(H:∀i∈A,K<=#(Au X G s r i)*L):#A*K<=L*(#(lB X G r)*2):=Um (oM X G s r) (by intro i c;rw[MO];exact(H _ c).t<|Zj<|w λk h=>QH<|ZJ (by obtain⟨p,P,rfl⟩:=QJ h;exact QK E) h) λk h=>Gr.iT λi c j a=>let⟨p,P,J⟩:=QJ (Qk c).2;let⟨q,b,Q⟩:=QJ (Qk a).2;by rw[<-ZB P,<-ZB b];apply gN;rw[<-Zb,qe];exact(ll (Yb _) e).t<|(uO O bP).t<|cQ (e.t O)<|J.t Q.s
def Ft X G(D:R->R)B T x y j k:=#(Au X G (RE B j) (RE B k)<|lE (RE B j) x y)*D j<=T^30*D k
def iA(J:2<=T)(c:0<K)(e:0<N)(h:m*N<=L*T^12*n)(O:L*(T^30*K)<=N*(T*K*2)):T^4*m<=n:=by apply YV (XB:0<N*K*T^26);calc _=m*N*(K*T^30):=JR
 _<=_:=Zj h
 _<=N*(T*K*T)*(T^12*n):=ZX<|(ZT O).t XG
 _=n*(N*K*T^14):=JR
 _<=_:=S<|S<|NW XO ZS
def Ia{I}(F:V->F0 O)(c:∀i∈I,K*#(F i)<=n)(e:∀y∈Y,∃i∈I,y∈F i):K*#Y<=#I*n:=Lt (Lt (Lt (S<|(w E).t<|UL ..)<|Iq<|VF ..)<|ft c)<|Iq ZS
def Ba(l:V->U->Prop){W:F0 V}{X Y:F0 U}(w:0<#W)(a:Y⊆X)(h:∀x∈W,T*#{y∈X|¬l x y}<=#X)(O:∀y∈Y,#W<=L*#{x∈W|¬l x y}):T*#Y<=L*#X:=by apply YV w;calc _=T*(∑_∈Y,#W):=by simp[Mu]
 _<=_:=S<|ft O
 _=_:=by simp[<-VF,FW];rw[YF,Xu]
 _<=_:=S<|ft λx H=>(S<|fc<|UF _ a).t<|h _ H
 _=_:=by simp;ring
def lU(p:O->O->Prop)W y:=10^40*#{x∈W|¬p x y}<=#W
def eg(T:R)(Y:F0 O)o v:={y∈Y|e T (v-o)<|y-o}
def mo(T:R)s:=|s|<=(T:Q)^3/\1<=(T:Q)^3*|s|
lemma mo.nz(h:mo T s):s≠0:=λO=>by have:=h.2;norm_num[O]at this
lemma mo.nv(h:mo T s):mo T s⁻¹:=by let O:=abs_pos.2 h.nz;rw[mo,abs_inv,inv_eq_one_div,vF O,<-Vv,Yu,one_le_div O];exact ZJ h.2 h.1
def Vg(h:‖x‖<=2)(O:‖y‖<=2):|WE x y|<=4:=(by simpa[WE,XC,qD,zm,MO]using Ox<|conj x*y:|WE x y|<=‖x‖*‖y‖).t<|(Yl h O P ZS).t hN
def di(e:(100:Q)<=T)(h:|r|<=4)(c:1<=(T:Q)^2*|s|):|r/s|<=(T:Q)^3:=by rw[Zv,vF jN,Uw,Mu];nlinarith
def dV J c(e:|s|<=4)(P:1<=(T:Q)^2*|r|)(h:1<=(T:Q)^2*|s|):=(by
 let O:|s|≠0:=λw=>by rw[w,MZ]at h;linarith
 exact⟨di J c h,by rw[Zv,<-Vv,vf bP,OM,Uw,Mu];nlinarith⟩:mo T<|r/s)
def coeff o u v y:=WE (y-o) (v-o)/WE (u-o) (v-o)
def h o u v y:=WE (u-o) (y-o)/WE (y-o) (v-o)
def sv o u v t y:=h o u v y/h o u v t
def sign(x:Q):=decide<|0<=x
def gh(h:‖x-y‖=|‖x‖-‖y‖|)z:‖x-z‖<=|‖x‖-‖z‖|+2*‖y-z‖:=by let O:=Jb ‖x‖ ‖z‖ ‖y‖;rw[Zo ‖z‖ ‖y‖]at O;linarith[Yn x y z,h,O,AW y z]
def RY(h:x=(r:O)*(u+f*v))(c:y=(s:O)*(u+g*v))(e:sign r=sign s):‖x-y‖<=|‖x‖-‖y‖|+2*(|s| *(|f-g| *‖v‖)):=(gh (by rw[h];exact(let a:=u+↑f*v;(by simp[sign,decide_eq_decide]at e;rw[<-sW,<-VC];simp only[Nk,cr,Jq];rw[<-sW,aM,an<|nZ _];rcases OZ 0 r with h|h;rw[an h,an<|e.1 h];rw[abs_of_neg h,abs_of_neg<|Yf<|mt e.2 h.ng,neg_sub_neg,Zo]:‖(r:O)*a-s*a‖=|‖(r:O)*a‖-‖(s:O)*a‖|))) y).tq<|by rw[c,<-Zb,AX,<-sW,<-VC];simp only[Nk,cr,Jq]
def rA(c:0<=s)(e:fR T<|x-o)(O:lE s o x=lE s o y):s*|‖x-o‖-‖y-o‖|<=T:=by let h:=cQ c O;rw[Nv o x,Nv o y,qB,aM,an P]at h;refine(jf P<|e.t<|ll (Zd<|nZ<|y-o)<|NH T).t ?_;grind[ll h<|NH T]
def oP T Y o u v t:=i0 (sv o u v t)<|eg T Y o v
def aX B i o u x:=RE B i*dO (u-o) (x-o)
def vc B i o u v t x:=h o u v t*aX B i o v x
structure VW(B T i:R)(o y:O)(p:Q)(l:O->Q):Prop where
 bound:mo T p
 Tq:∀x,p*l x=aX B i o y x
section
variable{f:O->Q}
lemma ra B i j:RE B (i+j)=RE B i*RE B j:=Xw ..
def Je(c:2<=B)(h:j<=i):RE B j<=RE B i:=wG (by exact_mod_cast XO) h
end
def Ra(D:R->R)i j:=D (i+j)/D i+1
lemma xd x z o u i j B:|2*dO (u-o) ((RE B<|i+j:O)*(x-z))|=2*(RE B j*|aX B i o u x-aX B i o u z|):=by rw[aM,Yo P,(by simp[JP.aX,dO,ra];ring:dO (u-o) _=RE B j*(aX B i o u x-aX B i o u z)),aM,an<|rn ..]
end JP
namespace ED
open HP Sk Dy
open Rf (dO DO)
variable{P X Y:N O}{F:N Q}{x y:O}{r s:Q}{n j J L M i B:R}{G:O->O->Prop}
open JP
open Sm (WG ix bZ c)
def bX B j:=cV<|RE B j
def wt Y B j:=aQ #(K (bX B j) Y)
def OC(h:Y.Nonempty)B j:0<wt Y B j:=qP.2 bP
lemma ma Y B j:#(K (bX B j) Y)<=4*(wt Y B j)^2:=by let n:=#(K (bX B j) Y);change n<=4*n.sqrt^2;rcases zo n with h|h;omega;let O:=qP.2 h;exact(Nat.lt_succ_sqrt n).le.trans jN
def Nd(b:0<B)(h:i<=j):wt Y B i<=wt Y B j:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le h;let Z:=(B^k:R);let g(z:ℤ×ℤ):=(z.1/Z,z.2/Z);let O(r:Q):Bx (RE B<|i+k) r/Z=Bx (RE B i) r:=by rw[Sk.Bx,Sk.Bx,<-Int.floor_div_natCast,ra,ku];unfold RE;rw[Ny,vh _ bP]
 exact Nat.sqrt_le_sqrt<|(w (Yg.2 QA:K _ Y⊆K g _)).t Xd
def lS n M:=(lg n+1)^(2*M+1)
def Uf X Y n B M:=∀j≤2*M,∃k,Y⊆bZ n X (bX B j) k
lemma pl(o:X.Nonempty)n B M:∃Y⊆X,#X<=lS n M*#Y/\Uf X Y n B M:=let f(x:O)(i:Ki<|2*M+1):Ki<|lg n+1:=⟨ix n X (bX B i) x,ZN<|c ..⟩;let⟨Z,w,H⟩:=Qx _ (λZ=>#(X.filter λx=>f x=Z))<|o.image f;⟨X.filter λx=>f x=Z,YD,(cB f E H).t<|v<|(QU _).t<|by simp only[yF,yf,lS,GJ],λj b=>⟨(Z ⟨j,ZN b⟩).1,λx h=>let⟨l,d⟩:=W h;QH E⟩⟩
lemma bound(O:Wt.dk Y)j B:#(K (bX B j) Y)<=(2*B^j+1)^2:=Tn.gC (rn ..) λx H y h=>by push_cast;rw[MO (2:Q)];exact ll ((Zu ..).t<|by linarith[O _ H,O _ h])<|rn ..
def TK s r:=Sk.Bx s<|r^2
lemma rp(O:Wt.dk Y)j B:Rp Y Y (bX B j) (bX B j) (TK<|RE B j) 16:=by intro i l k o W Z;let⟨w,Q⟩:=QV l;let⟨H,b⟩:=QV o;let s:=RE B j;let h:=rn B j;let V:=‖i.1-i.2‖;let K:=‖k.1-k.2‖;change⌊s*V^2⌋<=⌊s*K^2⌋+_;apply gN;rw[<-Zb,qB,Xu];push_cast;exact(ll (ll (Yb _) h)<|ze (nZ _)<|nZ _).t<|(Yl (by grind[Zu i.1 i.2,Zu k.1 k.2,O _ w,O _ Q,O _ H,O _ b]:V+K<=4) (D (ll (AW ..) h)<|by rw[sub_sub_sub_comm];refine D (ll (Zu ..) h) ?_;rw[Za];linarith[Cc h W,Cc h Z]:s*|V-K|<=4) (Ye h<|Xb _) hN).t hN
def OF F Y B n L j x y:=n<=L^30*wt Y B j*vL F (TK<|RE B j) (lE (RE B j) x y)
def GD F Y B n L M x y:=∀j≤2*M,OF F Y B n L j x y
abbrev lQ(H:bE P F n L)(h:0<n)l:=let V:=wt Y B j;let Z:=lB X (GD F Y B n L M)<|RE B j;show#Z<=L^100*V by
 let A:=Z;let b(k)(o:k∈A):n<=L^30*V*vL F (TK<|RE B j) k:=by apply ZK o;intro p O;exact(W O).2 j l
 apply YV h;exact((by calc _=_:=ZS
  _<=_:=D (ft b)<|by unfold vL;rw[<-T,fF];exact ZU YE:#A*n<=_).t<|S H.ma).t<|by rw[(JR:L^30*V*(L*n)=L^31*V*n)];exact v<|v<|NW H.Z XD
def eQ(H:bE P F n L)(h:0<n)(d:Y⊆P)(g:Wt.dk Y)W b(Q:∀j≤2*M,(4*(wt Y B j)^2)^16<=n):=let J:=Y×ˢ Y;(by
 let I:=fC<|2*M+1;let U(j):={z∈J|¬OF F Y B n L j z.1 z.2};apply YU<|A H.Z 5;rw[<-Mu,<-Xw];calc
  _<=L^10*(∑i∈I,#(U i)):=S<|(w<|by intro z Z;let⟨Z,O⟩:=Qk Z;rw[GD]at O;aesop).t<|UL ..
  _=∑i∈I,L^10*#(U i):=T ..
  _<=∑_∈I,n^2:=ft λi o=>let hw:=OC (Rf.sy h b) B i;H.V bP E d d (ma ..) (ma ..) (rp g i B) (Zz H.bg) YD λz Z=>let v:=vL F (TK<|RE B i)<|lE (RE B i) z.1 z.2;let X:=L^44*(wt Y B i)^2*v^2;by calc _=4*X:=by change _*v^2=_;ring
   _<=_:=ZY ((ZT<|D (by have:=H.bg;omega:4<=L)<|YW XD:_<=L^16*X))<|ZQ<|kg (Qk Z).2
  _=(2*M+1)*n^2:=by simp[I]
  _<=L*(L^2*#Y)^2:=NB W<|ZQ b
  _=_:=JR:L^5*#{z∈J|¬GD F Y B n L M z.1 z.2}<=#Y^2)
def Tu(l:(n0 Y))(w:10^60<=L)(h:L^5*#{z∈(Y×ˢ Y)|¬G z.1 z.2}<=#Y^2):∃S⊆Y,#Y<=2*#S/\∀x∈S,10^50*#{y∈S|¬G x y}<=#S:=let m(x):=#{y∈Y|¬G x y};let V:=2*10^50;let p(x):=V*m x<=#Y;let A:={x∈Y|¬p x};let S:=f0 p Y;let O:2*#A<=#Y:=by apply YV<|XH l;exact Lt (Iq<|by simp[Mu])<|Lt ((XZ<|ft λ_ o=>kg (W o).2:_<=2*∑x∈A,V*m x))<|Lt (Iq<|by rw[<-T];ring)<|Lt ((NB (D (XO:2*V<=L)<|YW XD)<|Xf YD:_<=L^5*∑x∈Y,m x))<|Lt (Iq<|by unfold m;simp[FW _<|Y×ˢ Y,Zc,FW])<|Lt h<|Iq<|sq _
 let H:#Y<=2*#S:=by have:=cA (s:=Y) p;unfold A at O;unfold S;omega
 ⟨S,YD,H,λx b=>let d:=(W b).2;let Q:#{y∈S|¬G x y}<=m x:=fc<|UF _ YD;XO⟩
def Ca X J r:=∀u:O,‖u‖=1->∀a:O,∀S⊆X,ES S u a r->J*#S<=#X
end ED
namespace DF
open HP Sk
open Dy (Um)
open Rf (dO DO)
variable{P X Y:N O}{F:N Q}{t:O}{s:Q}{n k K B:R}
open JP (RE lE rn ra Je Hd)
open Rf (Ep sy De)
open ED (bX wt lS)
def sw(X Y:N O):=∀x∈X,∀y∈Y,1<=4*‖x-y‖
def sw.a(h:sw X Y):sw Y X:=λy H x O=>by rw[Nv];exact h _ O _ H
def rk(p:bE P F n K)(c:K^(2^18)<=n)(l:X⊆P)(L:Y⊆P)(D:sw X Y)(A:Bs X Ep n K s)(q:Bs Y Ep n K s):Bs X Ep n (K^(2^16))<|32*s^2:=by let⟨U,H,e,w⟩:=A;let⟨V,i,b,g⟩:=q;let Q:=p.bg;let⟨N,f,Z,z,j,C⟩:=Rf.OA p ((NW p.Z XO).t c) (H.t l) (i.t L) e b w g;let⟨a,m⟩:=sy ((Qw p.Z _).te c) j;let u:=Complex.I*conj (a-N)/‖a-N‖;let r:=D _ (H<|z m) _<|i f;let T:ES Z u a<|8*s^2:=λx M=>(by
 let O:0<‖a-N‖:=XL;let J:2*dO (a-N) (x-a)=Rf.De x a N-‖x-a‖^2:=by simp[dO,Rf.De,<-ox,Ky];ring
 rw[(by rw[rY,DQ,Complex.div_ofReal_im];simp[dO,XC,qx];ring:(rY ((Complex.I*conj (a-N))/‖a-N‖) a x).im=dO (a-N) (x-a)/‖a-N‖),Zv,Yo O,vF O,aL];let R:=wW (nZ _) (w _ (z M) _<|z m) 2;let d:=uO r<|qg s;grind[qg]);let⟨W,o,O,h⟩:=Di (p.u<|YW (XD:128≠0)) (by rw[<-wU];exact(NW p.Z XD).t c) (by rw[Wv,Nk,Gj];simp[(XL:0<‖a-N‖).ne']) bP E T ((S j).t<|by rw[<-Mu];exact v<|(v XO).t<|(Uw K 64).s.le.trans<|NW p.Z XD);rw[(G:4*(8*s^2)=32*s^2)] at h;rw[<-wU] at O;exact⟨W,o.t<|z.t H,O.t<|v<|NW p.Z XD,h⟩
def gG k:=2^(16*(k+1))
def Qu k:=gG k*4
def Ri(B k:R):Q:=1/(10000*RE B (2^k))
lemma g k:gG (k+1)=gG k*2^16:=by unfold gG;rw[<-Xw];congr 1
structure US(P X Y:N O)(F:N Q)(n K B:R):Prop where
 b:bE P F n K
 left:X⊆P
 right:Y⊆P
 i:sw X Y
 UN:Wt.dk X
 c:Wt.dk Y
 se:10^10<=B
 bx:Bs X Ep n K<|10/B
 o:Bs Y Ep n K<|10/B
namespace US
variable(h:US P X Y F n K B)
include h
lemma bp:0<B:=Zz h.se
def dP(H:K^Qu k<=n):Bs X Ep n (K^gG k) (Ri B k)/\Bs Y Ep n (K^gG k) (Ri B k):=by
 let p:=h.b;let Z:32*(10/(B:Q))^2<=Ri B 0:=(by
   have:(10:Q)^10<=B:=Qh h.se;rw[Ri,wZ,RE,yw];field_simp<;>linarith);induction k with
 |zero=>let O:=(NW p.Z (XD:2^18<=Qu 0)).t H;exact⟨(rk p O h.left h.right h.i h.bx h.o).up Z,(rk p O h.right h.left h.i.a h.o h.bx).up Z⟩
 |succ k i=>
  let T:=p.u<|YW (by unfold gG;positivity:gG k≠0);let O:(K^gG k)^(2^18)<=n:=by unfold Qu at H;rw[g,Mu]at H;rw[<-wU];exact H
  let⟨A,b⟩:=i<|(NW p.Z<|by unfold Qu;rw[g];omega).t H;rw[g,wU K];let a:=h.bp;let V:32*(Ri B k)^2<=Ri B (k+1):=(by
    have:0<RE B (2^k):=by unfold RE;positivity
    rw[Ri,Ri,Ww 2 k,mul_two,ra];field_simp<;>norm_num);exact⟨(rk T O h.left h.right h.i A b).up V,(rk T O h.right h.left h.i.a b A).up V⟩
end US
end DF
end Cr
open Cr.RF (WE)
open Cr.Rf (DO De Ep dO ia sy)
open Cr.JP
namespace Cr.lb
open Sw.AA Sw.Circle
variable{B A:N O}{U:N Lb}{u v:Lb}{w x y z:O}{b:Bool}{s t e d a c:Q}{i:R}
def ba w e b u z:=0<=ds w u (X w z)/\|gH w b u (X w z)-Y w z|<=‖w‖*e
def g(c d x:Q):=min (c-d) x+max (c+d) x
lemma mono c d(h:s<=t):g c d s<=g c d t:=aa (by order)<|by order
lemma sM(h:s≠t):g c d s=g c d t↔|s-c|<=d/\|t-c|<=d:=by grind[g]
def mh(p:0<=e)(lo:‖z-u.1‖^2<=u.2^2)(hi:u.2^2<=‖z-u.1‖^2+e^2):ba w e true u z\/ba w e false u z:=by
 let f:=Y w z-Y w u.1;let Q:=X w z;let K:=‖w‖;let q:ds w u Q=f^2+K^2*(u.2^2-‖z-u.1‖^2):=by unfold ds f;linear_combination dE w u z
 let h:f^2<=ds w u Q:=YQ<|Ye (qg K)<|XY lo;let r:ds w u Q<=f^2+(K*e)^2:=by rw[q,uw];gcongr;linarith
 let D:=(qg _).t h;let J:=gq<|ds w u Q;let g:|f|<=J:=by grind[Yq,Real.sqrt_le_sqrt]
 let l:J<=|f|+K*e:=Real.sqrt_le_iff.2 ⟨P,by grind[Dq f,Ye (Xb f)<|Ye (nZ w) p]⟩;rcases ka 0 f with o|o;rw[an o]at g l;left;refine ZJ D ?_;simp[gH,↓RU,aL];constructor<;>linarith;rw[JQ o]at g l;right;refine ZJ D ?_;simp[gH,KB,↓RU,aL];constructor<;>linarith
def k(f:0<=ds w u s)(Y:0<=ds w u a)(l:s<=t)(r:t<=a):0<=ds w u t:=by unfold ds at f Y⊢;rcases ka t<|X w u.1with m|m;nlinarith[Ye P<|XY m];nlinarith[Ye P<|XY m]
section
variable(r:Rw B U)
def Ht e b u:={i∈(fC #B)|ba r.w e b u<|r.p i}
def vA e b i u:=g (Y r.w<|r.p i) (‖r.w‖*e)<|r.k b i u
lemma mb:i∈Ht r e b u↔i<#B/\ba r.w e b u (r.p i):=by simp[Ht]
lemma bound(h:M (Ht r e b) i u):i<#B/\0<=ds r.w u (r.Z i):=let⟨⟨x,X,l⟩,⟨y,Y,R⟩⟩:=h;let Y:=(mb r).1 Y;let g:=R.tl Y.1;⟨g,k ((mb r).1 X).2.1 Y.2.1 (r.mono l g)<|r.mono R Y.1⟩
def n(h:IG (Ht r e b) i u):i+1<#B/\∀t,r.Z i<t->t<r.Z (i+1)->0<=ds r.w u t:=let⟨⟨x,X,l⟩,⟨y,Y,j⟩⟩:=h;let Y:=(mb r).1 Y;⟨F,λt o f=>k ((mb r).1 X).2.1 Y.2.1 ((r.mono l F).t o.le)<|f.le.trans<|r.mono j Y.1⟩
lemma lU(l:∀u∈U,0<=u.2)(f:u∈U)(V:v∈U)(S:M (Ht r e b) i u)(F:M (Ht r e b) i v)(C:u≠v):vA r e b i u=vA r e b i v↔i∈Ht r e b u/\i∈Ht r e b v:=by
 let⟨n,D⟩:=bound r S;let g:=(bound r F).2;let W:=Y r.w<|r.p i;let X:∀a∈U,0<=ds r.w a (r.Z i)->(i∈Ht r e b a↔|r.k b i a-W|<=‖r.w‖*e):=λa _ h=>by rw[Rw.Z]at h;rw[mb,ba,JU n,JU h];rfl
 rw[X u f D,X v V g,vA,vA];by_cases h:r.k b i u=r.k b i v;let⟨z,K,o,G⟩:=oM r.hw (l _ f) (l _ V) D g h;have:=r.Go _ f _ V C _ (r.mb i n) z K.1 o.1 G;subst z;let L:=let⟨⟨j,J,_⟩,_⟩:=S;nonneg_of_mul_nonneg_right ((Xb _).t ((mb r).1 J).2.2)<|GQ.2 r.hw;let q:r.k b i v=W:=o.2;simp only[h,q,yu,Gz,true_iff];constructor<;>positivity;exact sM h
def Cy(D:∀u∈U,0<=u.2)K V(ne:u≠v):=by
 let T:={i∈(fC #B)|nL (Ht r e b) (vA r e b) i u v};let H(i)(hi:i∈T):∃z,i+1<#B/\ps u z/\ps v z/\r.Z i<X r.w z/\X r.w z<r.Z (i+1):=let⟨_,L,O,p,q⟩:=W hi;let⟨h,G⟩:=n r L;let⟨t,l,j,e⟩:=root (r.mono F h) (Yf λH=>p.ng<|mono _ _ H)<|Yf λH=>q.ng<|mono _ _ H;let⟨z,N,Y,o⟩:=oM r.hw (D _ K) (D _ V) (G t l j) ((n r O).2 t l j) e;⟨z,h,N.1,Y.1,o.s▸l,o.s▸j⟩;choose! f g using H;let(i)(hi:i∈T)(j)(J:j∈T)(h:i<j):X r.w (f i)<X r.w (f j):=(g i hi).2.2.2.2.te (r.mono h E)|>.trans E;let inj:Ij f (↑T:SZ R):=by intro i hi j J eq;rcases Wy i j with l|m|l;grind[False.elim];exact m;grind[False.elim]
 change#T<=2;rw[<-Fj inj];exact tP ne QA
end
variable{j:O}
lemma df(h:|‖x-y‖^2-a|<=s)(Y:|‖x-j‖^2-a|<=s):|2*dO (Lz x y j) (y-j)|<=4*s:=by rw[(by simp[dO,Lz,<-ox,Ky];ring:2*dO (Lz x y j) (y-j)=2*((‖x-y‖^2-a)-(‖x-j‖^2-a))),aM,Yo P];grind[Y]
def gp(X:‖x‖<=1)(Z:‖z‖<=1)(Y:‖y‖<=1)(hw:‖j‖<=1)(h:Hd x z y=Hd x z j)(D:|‖x-y‖^2-a|<=s)(V:|‖x-j‖^2-a|<=s)(K:|‖z-y‖^2-c|<=s)(L:|‖z-j‖^2-c|<=s):‖z-x‖*‖y-j‖^2<=80*s:=let G(p:O)(hp:‖p‖<=1):‖Lz p y j‖<=4:=(KX ..).t (by grind[Zu]);have f:=df D V;have g:=df K L;let F:=Lz z y j;let W:=Lz x y j;let o:|WE (y-j)<|z-x|<=2*|WE W F|:=by rw[(by simp[WE];ring:WE (y-j) (z-x)=WE (y-x) (z-x)-WE (j-x) (z-x))];refine(js ..).t ?_;let V:=Qg h.s;rw[show Lz x j y=W from zm ..,show Lz z j y=F from zm ..]at V;exact YA (Qg h) V
 let r:=by let h:=Jx<|conj (y-j)*(z-x);rw[Nk,Gj,qx,XC,Cz,Cq,gm,gm,sub_neg_eq_add,<-qD]at h;exact h.t<|aa (by rw[aL];constructor<;>unfold dO<;>simp only[Lz,dO,Nx,QL,Kx,zx]at*<;>linarith only[(Xm f).1,(Xm f).2,(Xm g).1,(Xm g).2]:|dO (y-j)<|z-x|<=2*s) o
 let J:=(Xb _).t D;by linarith only[uO r<|nZ<|y-j,ia (G _ X) (G _ Z) f g,uO ((Zu ..).t XL:‖y-j‖<=2) J,J]
def Vp(A:N O)d:=∀x∈A,∀z∈A,x≠z->d<=‖x-z‖
def nw(l:∀y∈A,‖y‖<=1)(p:Vp A d)(D:0<=d)(X:‖x‖<=1)(Z:‖z‖<=1)(r:d<=‖z-x‖)(K:80*s<d^3)(g:∀y∈A,|‖x-y‖^2-a|<=s/\|‖z-y‖^2-a|<=s):#A<=2:=(Fj<|λy Y j f h=>by by_contra q;rw[Uw]at K;exact K.ng<|(Yl r (wW D (p _ Y _ f q) _) P P).t<|gp X Z (l _ Y) (l _ f) h (g _ Y).1 (g _ f).1 (g _ Y).2 (g _ f).2)▸(QU ..).tq L
end Cr.lb
open Cr.Sk Cr.Dy Cr.HP
open Cr.ED (bX lS wt)
namespace Cr.DF
open Real
variable{P S X Y:N O}{F:N Q}{x y z l:O}{r E:Q}{n k j K B:R}
def Nq(h:Wt.dk S)(O:x∈S)(Z:‖y‖<=1)(g:NR S Ep E)(G:r∈rd S y):|‖x-y‖^2-r^2|<=4*E:=by apply ZK G;intro z J;rw[qB,aM,an bP];exact Yl (by linarith[Zu x y,Zu z y,h _ O,h _ J,Z]) ((AW ..).t<|by rw[Yh];exact g _ O _ J) bP L
abbrev ma(b:2<=B)i(s:1<=4*‖z-x‖)(h:‖z-x‖*‖y-l‖^2<=80*(4*Ri B k)):=let Q:=‖y-l‖;show RE B j*Q<=1 by let R:0<RE B (2^k):=Yk<|JP.Wg b<|2^k;nlinarith only[show(RE B j*Q)^2<=1 by rw[uw,(by rw[jw,ra,sq]:RE B j^2=RE B (2*j))];exact(Yl (Je b i) (YA (uO s<|qg Q) h:Q^2<=1280*Ri B k) bP R.le).t<|by rw[Ri];field_simp;norm_num,qg<|RE B j*Q-1]
namespace US
variable(h:US P X Y F n K B)
include h
abbrev Kc(C:K^Qu k<=n)Q:=let Y:=#(i0 (bX B j) X);(by
 let⟨⟨U,u,O,a⟩,⟨V,v,H,b⟩⟩:=h.dP C;let p:=h.b;let c:=(Qw p.Z _).te C;let⟨x,o⟩:=sy c O;let⟨z,q⟩:=sy c H;let i:Y*(#U*#V)<=#(F×ˢ F)*8:=by refine mq (bX B j) (λy=>rd U y×ˢ rd V y) (λy f=>fb (Rs p.toDt (u.t h.left)<|h.left f)<|Rs p.toDt (v.t h.right)<|h.left f) ?_ ?_;intro d _;simpa[fp]using(let D:=a;let T:=b;let Z:={y∈X|d.1∈rd U y/\d.2∈rd V y};(Sk.Fk (Hd x z) (bX B j) (S:=Z) (K:=(1+1)^2) λR J L=>Tn.gC (rn ..) λy M l my'=>let⟨f,g,a⟩:=W<|J M;let⟨w,H,b⟩:=W<|J my';have A:=h.UN y f;have s:=h.UN l w;have O:Wt.dk U:=λ_ m=>h.UN _<|u m;have e:Wt.dk V:=λ_ m=>h.c _<|v m;by rw[qe];exact ma (Zz h.se) Q (h.i.a _ (v q) _<|u o)<|lb.gp (O _ o) (e _ q) A s (L _ M _ my') (Nq O o A D g) (Nq O o s D H) (Nq e q A T a)<|Nq e q s T b).t<|Zj ((QU ..).tq ZS:#(i0 (Hd x z) Z)<=2));intro y f;rw[Fa,rC p.d (u.t h.left)<|h.left f,rC p.d (v.t h.right)<|h.left f]
 have N:3<=gG k*2:=by have:=NW (XD:0<2) (XO:2<=16*(k+1));unfold gG;omega
 rw[Fa] at i;apply YV<|Qw c 2;calc
  _<=Y*((K^gG k*#U)*(K^gG k*#V)):=by rw[sq n];exact XZ<|NB O H
  _=K^(gG k*2)*(Y*(#U*#V)):=G
  _<=K^(gG k*2)*((K*n)*(K*n)*K):=XZ<|i.t<|NB (NB p.ma p.ma)<|Zz p.bg
  _=K^(gG k*2+3)*n^2:=G
  _<=_:=Zj<|NW p.Z<|by unfold Qu;omega:Y<=K^Qu k)
def M O i s:=show wt S B j<=K^Qu k from(Nat.sqrt_le_self _).t<|(w<|ja _ s).t<|h.Kc O i
end US
end Cr.DF
namespace Cr.Kl
open Sw.Circle
variable{P A:N O}{C:R}{w:O}{W:R}
open Pt
def Rl(A:N O):=(∃q b:O,∀x∈A,x=q*conj x+b)\/∃z t,∀x∈A,‖x-z‖=t
def Rw P W:=∀A⊆P,Rl A->#A^13<=W*#P^11
lemma SY(L:0<C)w:∃B,∀n r H:R,B<=r->r^13<=n->r^1300<=n^99->n<=r^2*H->∀P D,Dt P D n C->Kl.Rw P w->RB P H/\Th P H/\3<=H/\2304*r^8<=n:=by
  let T:=(6^13*w)^50;refine⟨T+2304,?_⟩;intro n r H Q N j U P D m J;let d:0<r:=F;let h(a k:R)(G:a<=r)(K:k+1<=13):a*r^k<=n:=(v G).t<|(Uw r k).ge.t<|(NW d K).t N;let i:(6*r^2)^13*w<=n^2:=by
    let M:=(F:T<=r).t
     <|(YW (XD:13≠0)).t N;exact(NK (XD:100≠0)).1<|ZZ<|(ZQ<|NB M j:(T*r^1300)^2<=_)
  let f(A)(G:A⊆P)(l:Rl A):6*#A<=H:=let Y:=J A G l;by rw[m.iE]at Y;apply YU<|Qw d 2;exact Lt ((NK (XD:13≠0)).1<|ZZ<|(ZU Y).t<|(Mu ..).ge.t<|ZT i) U
  refine⟨λz t=>?_,?_,?_,h _ _ F XD⟩;exact(NI _ (XD:0<6)).t
     <|f _ YD<|Or.inr QA
  · intro X g S a b c e;let o(a b c:O)(e:∀z∈X,a*z+b*conj z+c=0):a=0:=by by_contra G;apply S.ng<|f X g<|Or.inl ⟨-b/a,-c/a,?_⟩;intro z Z;field_simp;linear_combination e z Z
    let q:=o a b c e;let p:b=0:=YM (o (conj b) (conj a) (conj c) λz Z=>by simpa[zm,qo,add_left_comm] using JA (KE O)<|e z Z);let⟨x,V⟩:=XE (F:0<#X);exact E
  exact NO (((MO ..).le.trans<|h 3 2 F XD).t U)
   <|Qw d 2
open Tn
end Cr.Kl
namespace Cr.DF
open Real
variable{P S X Y:N O}{F:N Q}{t:O}{r:Q}{n C T L M B w:R}
section
open Tn (m)
structure SU(P X Y:N O)(F:N Q)(n L:R):Prop where
 b:bE P F n L
 left:X⊆P
 right:Y⊆P
 i:sw X Y
 UN:Wt.dk X
 c:Wt.dk Y
 se:10^60<=L
 bx:n<=L*#X o:n<=L*#Y
lemma pj(K:Dt P F n C)(W:Kl.Rw P w)(R:Tn.Bw P n T<|1/8)(p:T<=L)(J:10^60<=L)(D:∀Q E,Dt Q E n C->Kl.Rw Q w->bE Q E n L):∃Q E X Y,Dt Q E n C/\Kl.Rw Q w/\SU Q X Y E n L:=let⟨X,V,Y,u,a,k,b,l,e,q,f,h,O⟩:=R;let z:=2*(b-a);let U:z≠0:=QG;let g:‖z‖=2*‖b-a‖:=by simp[z]
 let Z:=GQ.2 U;let H:=GQ.2<|XW e.s;let o:=Tn.pX K U a;let G:Kl.Rw (i0 (m a z) P) w:=(by intro A G M;rw[Dj _<|Tn.j U];refine(Nw ((fc<|λx o=>by obtain⟨f,V,rfl⟩:=QJ<|G o;exact QF _<|ZD V o).t Xd) _).t<|W _ YD ?_;rcases M with⟨q,b,h⟩|⟨c,d,h⟩;refine Or.inl ⟨z*q/conj z,a+z*b-z*q/conj z*conj a,?_⟩;intro x o;let O:=h _ (Qk o).2;rw[m,map_div₀,Zm]at O;field_simp at O⊢;linear_combination O;exact Or.inr ⟨z*c+a,d*‖z‖,λx o=>by rw[<-(h _ (Qk o).2),<-Nk,sW,m,vM _ U];congr 1;ring⟩);⟨_,_,i0 _ X,i0 _ Y,o,G,QG,XG,XG,by intro c mx' d my';apply ZK mx';intro x i;apply ZK my';intro y j;rw[Tn.M,<-Vv,vf Z,g];linarith only[Yn b y a,Yn y x a,h _ i _ k,O _ l _ j,Nv x y,H],by intro c mx';apply ZK mx';intro x i;rw[m,Wv,vF Z,g];exact YA (h _ i _ k) H,by intro d my';apply ZK my';intro y j;rw[m,Wv,vF Z,g];exact YY (O _ j _ l) H<|Yn y b a,J,(Dj _<|Tn.j U)▸q.t (v p),by rw[Dj _<|Tn.j U];exact f.t<|v p⟩
def SU.a(h:SU P X Y F n L):SU P Y X F n L:=⟨h.b,h.right,h.left,h.i.a,h.c,h.UN,h.se,h.o,h.bx⟩
end
structure KC(P X Y:N O)(F:N Q)(n L B:R):Prop extends SU P X Y F n L where
 bp:0<B
 cJ:∀S⊆X,NR S Ep (4/B)->L^10000*#S<n
 first:Bs X Ep n (L^10000)<|10/B
 z:Bs Y Ep n (L^10000)<|10/B
namespace SU
variable(h:SU P X Y F n L)
include h
lemma lr:n<=L^10000*#X:=h.bx.t<|v<|YW XD
def k(o:L^10000<n)(g:Bs X Ep n (L^10000) r)(q:Bs Y Ep n (L^10000) r)(H:∀t:Q,0<=t->Bs X Ep n (L^10000) t->r<=t):∃B,KC P X Y F n L B:=have j:r<=2:=H _ hN ⟨X,Subset.refl _,h.lr,λx c y d=>(Zu ..).t<|by linarith only[h.UN _ c,h.UN _ d]⟩;have R:0<r:=by let⟨A,J,O,l⟩:=g;by_contra! Z;exact o.ng<|O.t<|by simpa using XZ<|vi.2 λx c y d=>qZ.1<|Kz.1<|Oy ((l x c y d).t Z) bP
 let B:=⌈8/r⌉₊;have e:r<=10/B:=by rw[vf bP];linarith[MD (Nat.ceil_lt_add_one bP:(B:Q)<8/r+1) R,vC (8:Q) R.ne']
 ⟨B,h,bP,λS p D=>by by_contra! O;linarith only[(vf bP).1<|H (4/B) bP ⟨S,p,O,D⟩,(vF R).1 (Nat.le_ceil _:8/r<=(B:Q))],g.up e,q.up e⟩
end SU
namespace KC
variable(h:KC P X Y F n L B)
include h
def np:0<n:=h.cJ ∅ (Ae _)<|by simp[NR]
def It(d:S⊆X)(W:n<=L^2*#S):L^2000<=wt S B 1:=by let f:=bX B 1;let⟨z,Z,k⟩:=Qx (S.image f) (λz=>#(S.filter λx=>f x=z))<|(sy h.np W).image _;let A:=S.filter λx=>f x=z;let H:=(cB f E k).t<|v<|ED.ma ..;by_contra! O;apply(h.cJ _ E λx e y i=>have g:=JP.Cc (JP.rn B 1)<|(Qk e).2.t (Qk i).2.s;by rw[RE,yw]at g;rw[Ep,vf<|by have:=h.bp;positivity,MO];linarith:L^10000*#A<n).ng;exact D (W.t<|XZ H)<|ZY ((by gcongr;have:=h.se;omega:_<=L^2*(L*(L^2000)^2*#A)))<|(v<|NW h.b.Z XD:L^4003*#A<=_)
lemma pr:L<=B:=let i:=h.It (Subset.refl _)<|h.bx.t<|v<|YW XD;let O:=qL #(K (bX B 1) X);let l:L^2<=2*B+1:=(NK (XD:2≠0)).1<|(Nw ((NW h.b.Z (XD:2<=2000)).t i) 2).t<|O.t (by simpa using ED.bound h.UN 1 B);have:=h.se;jN
def m:US P X Y F n (L^10000) B:=⟨h.b.u<|YW XD,h.left,h.right,h.i,h.UN,h.c,have:=h.pr;have:=h.se;XO,h.first,h.z⟩
def clear(j:(L^3)^1056<=n)(l:lS n M<=L):ED.Ca X (2*10^50*lS n M)<|1/(B:Q):=λu U a S c g=>by by_contra! i;have:=h.se;let V:=2*10^50*lS n M;let⟨A,e,O,d⟩:=Di (h.b.u<|YW XD) j U bP (c.t h.left) g<|have H:2*V<=L*L:=(by
 rw[<-Mu];exact NB XO l);(XZ<|h.bx.t<|XZ i.le).t<|(G:2*(L*(V*#S))=L*(2*V)*#S).le.trans<|(v<|XZ H).tq G;rw[<-Vv,Yu]at d;rw[<-wU]at O;exact(h.cJ A (e.t c) d).ng<|O.t<|v<|NW bP XD
end KC
end Cr.DF
namespace Cr.lb
open Sw.AA Sw.Circle
variable{S B A:N O}{U:N Lb}{u:Lb}{w x:O}{b:Bool}{e d R:Q}{i j k T m:N0}
def Kt(hw:w≠0)(r:0<=u.2)(p:e<=1)(D:‖x‖<=1)(q:‖u.1‖<=1)(h:ba w e b u x):|‖x-u.1‖^2-u.2^2|<=5*e:=let z:=c w b u<|X w x;let Z:=‖z-x‖;let o:Z<=e:=by apply Zf _<|GQ.2 hw;let H:=dE w (x,0) z;change(‖w‖*Z)^2=(X w z-X w x)^2+(Y w z-Y w x)^2 at H;rw[(xy hw).1,(xy hw).2,yu,zero_pow L,za]at H;rw[<-Real.sqrt_sq (P:0<=‖w‖*Z),H,Yq];exact h.2
 let Q:=‖x-u.1‖;let l:|Q-u.2|<=e:=by rw[<-(On hw r h.1).1];refine(AW ..).t ?_;rwa[Yh,Nv]
 have:Q<=2:=(Zu ..).t XL;by rw[qB,aM,an P];exact Yl (Yk<|(Xm l).1) l P hN
lemma cJ(r:Rw B U)(Z:0<=d)(q:∀x∈B,‖x‖<=1)(G:∀x∈A,‖x‖<=1)(z:Vp B d)(Y:Vp A d)(W:e<=1)(p:80*(5*e)<d^3)(D:∀u∈U,u.1∈A/\u.2=R)(O:0<=R)(h:i<j):#{u∈U|i∈Ht r e b u/\j∈Ht r e b u}<=2:=by let L:={u∈U|i∈Ht r e b u/\j∈Ht r e b u};rcases L.eN with f|⟨u,f⟩;rw[show l _ U=∅from f];simp;let J:=((mb r).1 (ZB f).2).1;let hi:=h.t J;let sub:K QP L⊆A:=λx g=>QG;rw[<-Fj (λv V w hw heq=>by grind[Ix]:Ij QP (↑L:SZ Lb))];refine nw (a:=R^2) E (λ_ g _ c=>Y _ E _ E) Z (q _<|r.mb _ J) (q _<|r.mb _ hi) (z _ (r.mb _ hi) _ (r.mb _ J) λo=>(r.b i j h J).ne E) p λx g=>?_;apply ZK g;intro v V;let⟨p,F⟩:=D _<|ZA V;rw[<-F];rw[<-F]at O;exact⟨Kt r.hw O W (q _<|r.mb _ J) (G _ p) ((mb r).1 (ZB V).2).2,Kt r.hw O W (q _<|r.mb _ hi) (G _ p) ((mb r).1 (ZB V).1).2⟩
section
variable{l:ℤ}
def BZ(W:0<e)(Y:e<=1)(V:0<=d)(M:0<k)(D:80*(5*e)<d^3)o(q:∀x∈A,‖x‖<=1)(a:Vp B d)(N:Vp A d)(P:#B=k^3)(Q:#A=k^3)(I:0<=l):=(by
 let R:=gq<|((l:R0)+1)*e^2;let K:0<=R:=Real.sqrt_nonneg _;let f(z:O):Lb:=(z,R);let C:uj f:=λ_ _ h=>JA QP h;let U:=i0 f A;let L(u)(h:u∈U):u.1∈A/\u.2=R:=by obtain⟨y,v,rfl⟩:=QJ h;exact⟨v,rfl⟩
 let J:=(Dj A C).t Q;let⟨r⟩:=HR B U;let G(y:O)(_:y∈A):#{x∈B|lE (e^2)⁻¹ x y=l}<=#(Ht r e true<|f y)+#(Ht r e false<|f y):=(fc λx X=>let⟨X,Z⟩:=Qk X;by rw[r.ve]at X;obtain⟨i,C,rfl⟩:=QJ X;let⟨o,q⟩:=Int.floor_eq_iff.1 Z;rw[le_inv_mul_iff₀ bP]at o;rw[inv_mul_lt_iff₀ bP]at q;exact QK ⟨i,ZF.2<|(mh (z:=r.p i) (w:=r.w) (u:=f y) W.le (by change‖r.p i-y‖^2<=R^2;rw[(wq bP)];linarith only[q])<|by change R^2<=‖r.p i-y‖^2+e^2;rw[(wq bP)];linarith only[o]).imp (λg=>(mb r).2 ⟨XM C,g⟩) λg=>(mb r).2 ⟨XM C,g⟩,rfl⟩).t (E:#(i0 r.p<|Ht r e true (f y)∪Ht r e false (f y))<=_);let h(b):=(let c:=q;show(∑u∈U,#(Ht r e b u))<=8*k^4 by let q(u)(h:u∈U):0<=u.2:=K.tq (L u h).2.s;let h:=AA.x (H:=Ht r e b) (F:=vA r e b) (XD:0<2) M (n:=#B) (λu (_:u∈U) i h=>((mb r).1 h).1) (λ_ _=>cJ r V o c a N Y D L K (b:=b)) (λ_ _ f _ g=>lU r q f g)<|λ_ f _ g=>Cy r q f g;rw[P,J] at h;apply YU (bP:0<2*k^2);exact YA h<|NW M (XD:5<=6));unfold U at h;simp only[Dg C.injOn] at h;refine(ft G).t ?_;rw[sS];exact(NJ (h true)<|h false).tq JR:_<=16*k^4)
end
section
variable{G:O->O->Prop}
lemma ee(D:0<d)(J:∀x∈S,#{y∈S|‖y-x‖<d}<=m)(p:k*m<#S):∃U⊆S,#U=k/\Vp U d:=by induction k with
 |zero=>simp_all[Vp]
 |succ k c=>let⟨U,r,K,h⟩:=c<|(v<|Nc k).tl p;let L(x:O):={y∈S|‖y-x‖<d};let⟨z,Z,o⟩:=not_subset.1 (λf=>have g:=(fc f).t<|UL.trans<|Ur _ _<|λx X=>J x<|r X;E:¬S⊆b0 U L);let l(x)(X:x∈U):d<=‖z-x‖:=E;refine⟨nI z U,Zi Z r,by rw[IM QA,K],?_⟩;intro x X y Y f;rcases Ym.1 X with rfl|hp<;>rcases Ym.1 Y with rfl|q;contradiction;exact l _ q;rw[Nv];exact l _ hp;exact h _ hp _ q f
lemma oM(h:∀x∈B,8*#{y∈S|¬G x y}<=#S)(P:0<#B):∃Z⊆S,#S<=2*#Z/\∀y∈Z,#B<=2*#{x∈B|G x y}:=let v(y:O):=#{x∈B|¬G x y};let Z:={y∈S|2*v y<=#B};have p:8*(∑y∈S,v y)<=#B*#S:=by simp_rw[v,FW];rw[YF,VF];exact Ur _ _<|λx X=>by simpa[FW]using h x X
 have q:#(S\Z)*#B<=2*(∑y∈S,v y):=by refine D (lower _ (λy=>2*v y)<|λy Y=>E) ?_;rw[<-VF];exact XZ<|Xf<|Yd ..
 ⟨Z,YD,by apply YU P;rw[Xu];let f:=JA (#B*·) (E:#(S\Z)+#Z=#S);rw[Za,MO #B #(S\Z)]at f;omega,λy Y=>have o:=(W Y).2;by unfold v at o;have:=cA (s:=B)<|λx=>G x y;omega⟩
end
section
variable{G:O->O->Prop}
lemma gr(K:0<e)(L:e<=1)(D:0<d)(W:0<k)(Y:80*(5*e)<d^3)(q:∀x∈S,‖x‖<=1)(Q:0<#S)(v:∀x∈S,8*#{y∈S|¬G x y}<=#S)(J:∀x∈S,2*k^3*#{y∈S|‖y-x‖<d}<#S):k^2<=32*#(lB S G (e^2)⁻¹):=let m:=(#S-1)/(2*k^3);let P:2*k^3*m<#S:=(Uv ..).tl XO;let f(x)(h:x∈S):#{y∈S|‖y-x‖<d}<=m:=by rw[JN bP,MO];have:=J x h;omega
 let⟨B,p,C,X⟩:=ee D f (XL:k^3*m<#S);let⟨Z,l,n,V⟩:=oM (λ_ h=>v _<|p h)<|C.s▸bP;let⟨A,o,r,g⟩:=ee D (λ_ h=>(fc XG).t<|f _<|l h) (XL:k^3*m<#Z);let a:=L;let b:=D.le;let c:=X;let i:=g;let j:=o.t l;let L:=lB S G (e^2)⁻¹;let f(y:O)(l:ℤ):=#{x∈B|lE (e^2)⁻¹ x y=l};let F(y)(Y:y∈A):#B<=2*∑l∈L,f y l:=((λ_ h=>V _<|o h) y Y).t<|XZ<|(fc λx X=>let⟨X,K⟩:=Qk X;Xk ⟨_,Ll (p X) (j Y) K _,E⟩).t UL;let o(l)(o:l∈L):0<=l:=ZK o λz _=>Int.floor_nonneg.2 bP;let D:=lower _ _ F;by rw[<-VF,YF,r,C]at D;apply YU<|Qw W 4;exact ZZ<|D.t<|XZ<|Ur L _<|λl h=>BZ K a b W Y E E c i C r<|o _ h
end
variable{G:O->O->Prop}{D:N0->N0}{g:N0}
lemma eX(O:0<#S)(K:Wt.dk S)(J:10^12<=T)(c:1000<=g)(q:0< i)(M:∀x∈S,8*#{y∈S|¬G x y}<=#S)(C:∀Y⊆S,(∀x∈Y,∀y∈Y,RE g i*‖x-y‖<=2)->(D i)^2*#Y<=T*9*#S)(W:#(lB S G<|RE g<|8*i)<=T*D (8*i))(hp:0<D (8*i)):D i^4<=T^6*D (8*i)^3:=by
 let L:=32*(T*D (8*i));let k:=aQ L+1;let V:(1000:Q)<=RE g i:=by rw[RE];exact_mod_cast c.t<|YW q.ne'
 let r:=RE g i;let Z:0<r:=XL;let a:D i^2<=18*T*k^3:=by by_contra! h;exact(by simpa[k,sq]using Nat.lt_succ_sqrt L:L<k^2).ng<|Lt (gr bP (iw<|OW XL) bP (EU _) (by field_simp;linarith:80*(5*(r^4)⁻¹)<(r⁻¹)^3) K O M λx n=>let H:={y∈S|‖y-x‖<r⁻¹};let l(y)(l:y∈H):r*‖y-x‖<=1:=(ll (ZB l).le Z.le).tq<|GZ Z.ne';let P:=C H YD (λy my z mz=>have f:=ll (Yn y x z) Z.le;by rw[Nv x z,Za]at f;exact E);by
    by_contra! J;exact h.ng<|NN (((ZU J).trans' P).tq JR)<|NY<|O.te J)<|by rw[(by unfold r RE;rw[<-inv_pow,_root_.inv_inv,<-wU,<-wU];ring_nf:((r^4)⁻¹^2)⁻¹=RE g (8*i))];exact XZ W
 let o:1<=aQ L:=qP.2 (by positivity);let A:=T^5*D (8*i)^3;calc
  _<=(18*T)^2*(4*L)^3:=ZX<|ZY ((ZQ a:(D i^2)^2<=(18*T*k^3)^2))<|XZ<|ZQ<|(Nw (by omega:k<=2*L.sqrt) 2).t
  <|(uw ..).le.trans<|XZ<|qL L
  _=679477248*A:=by ring
  _<=T*A:=v F
  _=_:=JR
end Cr.lb
namespace Cr
open Real
namespace UC
variable{ι:Type}{P S W X Y U:N O}{F:N Q}{a x y z u t o y':O}{r s f:Q}{D:N0->N0}{n C T k m j K J L R M i B A:N0}{G:O->O->Prop}
structure Pf(X:N O)(G:O->O->Prop)(D:N0->N0)(B M T:N0):Prop where
 bg:10^60<=T
 TM:2*M+1<=T
 base:100<=B
 UN:Wt.dk X
 Lu:∀u:O,‖u‖=1->∀a:O,∀S⊆X,ES S u a (1/B)->10^50*#S<=#X
 pos:0<D 0
 mono:∀i j,i<=j->j<=2*M->D i<=D j
 mY:∀j≤2*M,T^2*(D j)^2<=#X tc:∀j≤2*M,#(i0 (cV<|RE B j) X)<=T*(D j)^2
 cJ:∀j≤2*M,∀(C:N0)(Y),Y⊆X->(∀x∈Y,∀y∈Y,RE B j*‖x-y‖<=C)->(D j)^2*#Y<=T*(C+1)^2*#X
 bA:∀x∈X,10^50*#{y∈X|¬G x y}<=#X LU:∀j≤2*M,#(lB X G<|RE B j)<=T*D j
namespace Pf
variable(h:Pf X G D B M T)
include h
lemma ea:(100:Q)<=B:=Qh h.base
lemma bp:0<B:=Zz h.base
lemma ge:2<=B:=Zz h.base
def Z:0<T:=Zz h.bg
def dp(O:j<=2*M):0<D j:=h.pos.te<|h.mono 0 j XO O
def xp:0<#X:=(NX (Qw h.Z _)<|Qw h.pos _).te<|h.mY 0 bP
lemma dist(O:x∈X)(Z:y∈X):‖x-y‖<=2:=(Zu ..).t<|by grind[h.UN _ O,h.UN _ Z]
lemma nB x:10^50*#{y∈X|¬JP.fR B (y-x)}<=#X:=h.Lu 1 ZS x _ YD λy O=>by rw[rY,OM];have:=h.bp;refine(Ox _).t<|(vf XB).2 ?_;rw[MO];exact kg (Qk O).2
def ag(H:JP.fR B u)x:10^50*#{y∈X|¬e B u (y-x)}<=#X:=let O:0<‖u‖:=Yf λO=>have:=Mg (NH B) O;(XL:¬(1:Q)<=B*‖u‖) H;have:=h.bp;h.Lu (conj u/‖u‖) (by simp[O.ne']) x _ YD λy g=>by rw[show(rY (conj u/‖u‖) x y).im=WE u (y-x)/‖u‖by simp[rY,DQ,Complex.div_ofReal_im,WE,XC,qD],Zv,Yo O,div_le_div_iff₀ O bP];apply Zf _ (bP:(0:Q)<B);exact Lt E<|((kg (Qk g).2).t H).tq JR
end Pf
def wR(c:0<B)(h:i<=j)(H:lE (RE B j) x y=lE (RE B j) x y'):lE (RE B i) x y=lE (RE B i) x y':=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le h;let O(z):lE (RE B<|i+k) x z/(B^k:N0)=lE (RE B i) x z:=by rw[lE,Sk.Bx,lE,Sk.Bx,<-Int.floor_div_natCast,ra,ku];unfold RE;rw[Ny,vh _ bP]
 rw[<-O,<-O y',H]
namespace Pf
variable(h:Pf X G D B M T)
include h
def Wh{A}(hi:i+3<=j)(p:j<=2*M)(q:x∈X)(d:Y⊆X)(I:∀y∈Y,JP.fR B (y-x)/\lE (RE B j) x y∈A):∃Z⊆Y,#Y<=2*#Z/\∃f:C0->ℤ×ℤ×Bool,#(i0 f Z)<=#A*T^2*D (i+3)/\∀y∈Z,∀w∈Z,f y=f w->lE (RE B j) x y=lE (RE B j) x w/\RE B i*‖y-w‖<=1:=by
 let R:=HJ G x B;let he(y)(c:y∈Y):#X<=2*#(f0 (R y) X):=by let H:=uT (A:=X) (G y)<|λz=>e B (y-x)<|z-x;let hg:=h.bA y<|d c;let hh:=h.ag (I _ c).1 x;simp[R,HJ]at*;omega
 let⟨z,g,H⟩:=Qx X (λz=>#{y∈Y|R y z})<|XE h.xp;let Z:={y∈Y|R y z};let f y:=(lE (RE B j) x y,lE (RE B<|i+3) z y,Hd x z y);refine⟨Z,YD,NN ((Um R he H).tq<|by change 2*(#X*#Z)=_;ring) h.xp,f,by refine(fc (Yg.2 λy m=>Xa ⟨E,ZL (by change lE (RE B<|i+3) z y∈_;rw[lE,Nv];exact Ll E g (ZB m).1 _)<|UE _⟩:i0 f Z⊆A×ˢ lB X G (RE B<|i+3)×ˢ (JZ:N Bool))).t ?_;rw[Fa,Fa,Yv,Fintype.card_bool];exact(XZ<|NB (h.LU _<|hi.t p) (have:=h.bg;XO:2<=T)).tq JR,?_⟩;intro y m w n eq;let⟨V,Q⟩:=Prod.mk.inj eq;let Q:=Prod.mk.inj Q;let O:=(let a:=rn ..;(by let b (v)(l:v∈X):‖Lz v y w‖<=4:=(KX ..).t<|YA (h.dist (d (Qk m).1) l)<|h.dist (d (Qk n).1) l;let H:=Rf.ia (b _ q) (b _ g) (lj a<|wR h.bp hi V)<|lj a Q.1;rw[Nk,cr,Jq,an a] at H;refine(Ze bP<|((ZB m).2).t<|ll (Qg Q.2)<|qg _).t ?_;rw[Mu,Ww];exact ll (H.t<|Yk h.ea)<|qg _:(RE B<|i+3)*‖y-w‖<=(B:R0)^3));refine⟨V,Zf ?_ (have:=h.bp;bP:0<(B:R0)^3)⟩;rw[ra,MO<|RE B i,Mu] at O;rwa[Yu]
abbrev tz{A:N ℤ}(H:i+3<=j)c g d(Q:∀y∈Y,JP.fR B (y-x)/\lE (RE B j) x y∈A):=let W:=#A*T^3*D j*#X;let V:=(D i)^2;show#Y*V<=#A*T^4*D j*#X by let⟨Z,w,O,f,b,e⟩:=h.Wh H c g d Q;calc _<=2*(#Z*V):=(v O).tq JR
 _<=_:=XZ<|((by refine(v<|cB f (λ_ m=>QF _ m) (k:=T*(1+1)^2*#X/V)<|λl _=>(JN<|Qw (h.dp (XO:i<=2*M)) 2).2<|by rw[MO];refine h.cJ i (XO:i<=2*M) _ _ (YD.t<|w.t d) ?_;aesop).t ?_;rw[Mu];exact XZ<|Nat.div_mul_le_self ..:_<=#(image f Z)*(T*(1+1)^2*#X))).t<|v<|b.t<|XZ<|h.mono _ _ H c
 _=8*W:=JR
 _<=T*W:=v<|Zz h.bg
 _=_:=JR
end Pf
def JL F(G:O->O->Prop)(D:N0->N0)B j n T x y:=let Z:=RE B<|j+3;G x y/\JP.fR B (y-x)/\(D j)^2*vL F (ED.TK Z) (lE Z x y)<=T^10*D (j+3)*n
namespace Pf
abbrev Xg(h:Pf X G D B M T)(hp:bE P F n T)(V:0<n)g Q:=let R:=D<|j+3;let Z:=#{y∈X|¬JL F G D B j n T x y};show 10^48*Z<=#X by
 let s:=RE B<|j+3;let A:={z∈(lB X G s)|T^10*R*n<(D j)^2*vL F (ED.TK s) z};let Y:={y∈X|JP.fR B (y-x)/\lE s x y∈A};let H:=h.tz (Y:=Y) (A:=A) eF g Q YD<|λ_ m=>(Qk m).2;let q:T*#Y<=#X:=by let b:=h.dp (XO:j<=2*M);let e:=h.Z;apply YV (bP:0<(D j)^2*T*n);calc _=#Y*(D j)^2*(T^2*n):=JR
  _<=#A*T^4*R*#X*(T^2*n):=v H
  _=#A*(T^6*R*n)*#X:=JR
  _<=#A*(T^10*R*n)*#X:=by gcongr;decide
  _<=_:=(v (by calc _=∑_∈A,T^10*R*n:=ZS
  _<=∑z∈A,(D j)^2*vL F (ED.TK s) z:=ft λ_ m=>(ZB m).le
  _<=_:=by unfold vL;rw[<-VF,fF];exact XZ<|YE.t hp.ma:_<=(D j)^2*(T*n))).tq JR
 let l:Z<=#Y+#{y∈X|¬JP.fR B (y-x)}+#{y∈X|¬G x y}:=by refine Lt (w ?_)<|YG.t<|NZ YG _;intro y O;let O:=Qk O;by_cases c:G x y;by_cases d:JP.fR B<|y-x;exact Vf _<|Vf _<|QH ⟨O.1,d,ZD (Ll Q O.1 c _)<|Yf<|λH=>O.2 ⟨c,d,H⟩⟩;exact Vf _ E;exact FR _<|ZD O.1 c
 have:=h.bA x Q;have:=h.nB x;have:=(v h.bg).t q;omega
end Pf
def JT(W:N O)s o:=∀x∈W,s*‖x-o‖<=2
namespace Pf
def aH(h:Pf X G D B M T)(O:Y⊆X)(Z:Y.Nonempty)g:=(let l:=cV<|RE B j;let⟨z,q,V⟩:=Qx (Y.image l) (λz=>#(Y.filter λx=>l x=z))<|Z.image _;let⟨o,b,c⟩:=QJ q;⟨Y.filter λx=>l x=z,YD,⟨o,E⟩,(cB l E V).t<|v<|(w XG).t<|h.tc j g,λx d y O=>by grind[Cc,rn]⟩:∃W⊆Y,W.Nonempty/\#Y<=T*(D j)^2*#W/\∀x∈W,JT W (RE B j) x)
end Pf
def QC(U:N O)z(r s:Q)(f:O->ι):=∀x∈U,∀y∈U,f x=f y->lE s z x=lE s z y/\r*‖x-y‖<=1
def HX(O:0<=r)(Z:0<=s)(h:r*‖x‖<=1)(k:s*‖y‖<=2):r*s*dO x y<=2:=(ll ((Yb _).t<|DO x y) bP).t<|by rw[KQ];exact(Yl h k XB ZS).t ZS
def NM(Q:0<n)(V:100<=T)(d:n<=T*J)(H:J<=T*k^2*K)(c:J<=2*(T*k^2*L))(g:K<=4*i)(w:L<=2*j)(O:i*j<=2*m):n^2<T^5*k^4*m:=let b:=NY<|Q.te d;let e:0<k:=by by_contra! h;rw[zz h]at H;omega
 let l:0< m:=by by_contra! h;have:=Nat.mul_eq_zero.1<|zz<|O.t XO;grind
 let Z:=T^4*k^4*m;by calc _<=16*T^4*k^4*(i*j):=ZW<|((Nw d 2).tq<|sq _).t<|NB (ZU<|H.t<|ZU g)<|ZU<|c.t<|ZU<|ZU w
  _<=16*T^4*k^4*(2*m):=XZ O
  _=32*Z:=JR
  _<T*Z:=qf XO bP
  _=_:=JR
abbrev bL(H:0<J)(h:T^47*k^16*K^3*L<=J^4)O:=let Z:=(T^5*k^4)^4*T^4*(T*K*T^2*L);(by apply YU<|Qw H 4;exact ZX<|ZY ((ZU<|Nw O 2:Z*(J^2*m)^2<=Z*(T^10*K*n)^2))<|ZT h:Z*m^2<=n^2)
structure UR(X P:N O)(F:N Q)(G:O->O->Prop)(D:N0->N0)(n B M T:N0):Prop extends Pf X G D B M T where
 b:bE P F n T
 sub:X⊆P
 yp:n<=T*#X ma:∀j≤2*M,(T*D j*T^2*D j)^16<=n
namespace UR
variable(h:UR X P F G D n B M T)
include h
abbrev sf(hi:i+3<=j+3)(hk:k<=2*M)(he:i+k=j+3)H:=let Y:=RE B<|j+3;show(D j)^4<=T^47*(D k)^16*(D<|j+3)^3*D (i+3)by
 let hn:=h.xp.te<|h.b.card h.sub;let p:=JL F G D B j n T;let b:∀x∈X,10^48*#{y∈X|¬p x y}<=#X:=(λ_ m=>h.Xg h.b hn H m);let⟨W,hw,V,Q,x,hx,y,hy,hw',hv',ht,hs,hc⟩:∃W⊆X,∃V⊆X,∃x∈W,∃y∈V,#X<=T*(D k)^2*#W/\#X<=2*(T*(D k)^2*#V)/\JT W (RE B k) x/\JT V (RE B k) y/\∀z∈V,p x z/\lU p W z:=(by
   let⟨W,Q,⟨o,d⟩,he,hc⟩:=h.aH (Subset.refl _) (XE h.xp) hk;let q:=lU p W;let Y:={y∈X|p o y/\q y};let hy:#X<=2*#Y:=by have:=Ba p (Y:={y∈X|¬q y}) E YD QA<|λy hy=>kg (Qk hy).2;let O:=uT (A:=X) (p o) q;let H:=b _<|Q d;unfold Y;omega
   let⟨V,hv,⟨y,c⟩,O,H⟩:=h.aH (Y:=Y) YD (XE<|Zz h.xp) hk;exact⟨W,Q,V,E,o,d,y,c,he,XO,E,H y c,E⟩);let W':=W.filter λz=>p z y;let hz:W'⊆W:=KF ..;let ha (z)(m:z∈W'):JP.fR B (z-y)/\lE Y y z∈lB X G Y:=by let⟨hm,hg,hf,_⟩:=Qk m;grind[JP.fR,lE,Nv,Ll]
 let hb (z)(m:z∈V):JP.fR B (z-x)/\lE Y x z∈lB X G Y:=⟨(hc _ m).1.2.1,Ll (hw hx) (Q m) (hc _ m).1.1 _⟩;let⟨U,hu,hu',f,hf,N⟩:=h.Wh hi H (Q hy) (hz.t hw) ha;let⟨Z,c,hz'',g,hg,h₂⟩:=h.Wh hi H (hw hx) Q hb;let O:=hu.t hz;let hr:=by let hl:=(let b:JT U (RE B k) x:=(λz m=>ht _<|O m);let r:JT Z (RE B k) y:=(λz m=>hs _<|c m);λ(E:QC U y (RE B i) (RE B<|i+k) f)(I:QC Z x (RE B i) (RE B<|i+k) g)=>show Rp U Z f g (ED.TK<|RE B<|i+k) 10 by rw[ra] at E I⊢;intro u m v n e l;let⟨N,h⟩:=QV m;let O:=QV n;exact(let c:=u.1;let d:=u.2;let j:=v.1;let p:=v.2;let q:=RE B i;let t:=RE B k;let w:=rn ..;let z:=rn ..;let A:=E _ N _ O.1 e;let C:=I _ h _ O.2 l;(by have hh {o u v:C0}(h:lE (q*t) o u=lE (q*t) o v):q*t*(‖o-u‖^2-‖o-v‖^2)<=1:=(ll (Yb _) bP).t<|cQ (Ye w z) h;apply gN;rw[<-Zb,(show ‖c-d‖^2-‖j-p‖^2=‖y-c‖^2-‖y-j‖^2+(‖x-d‖^2-‖x-p‖^2)+2*dO (j-c) (d-y)+2*dO (p-d) (j-x) by simp[dO,<-ox,Ky];ring)];push_cast;linarith[hh A.1,hh C.1,HX w z (by rw[Nv];exact A.2)<|r _ h,HX w z (by rw[Nv];exact C.2)<|b _ O.1]:lE (q*t) c d<=lE (q*t) j p+(10:N0))));rw[he] at hl;exact hl N h₂
 let hw'':#W<=4*#U:=let hh:#W<=2*#W':=(by grind[lU,cA]);XO;let L:=U×ˢ Z;have h₃:#U*#Z<=2*#(L.filter λz=>p z.1 z.2):=(by calc _=∑ _∈Z,#U:=by simp[MO]
  _<=∑y∈Z,2*#(U.filter λx=>p x y):=ft λy hy=>have he:=fc<|UF (λx=>¬p x y) O;have O:=(λz m=>(hc _<|c m).2) y hy;by unfold lU at O;have:=cA (s:=U)<|λx=>p x y;omega
  _=_:=by rw[<-VF,FW _ L,Zc,YF (s:=U)];simp only[FW]);let hm:=nA (D<|i+3)<|nA (T^2)<|h.LU _ H;let hs':=h.dp H;let hs'':=h.dp<|hi.t H;let hc':=h.Z;by_contra! d;apply(NM hn (Zz h.bg:100<=T) h.yp hw' hv' hw'' hz'' h₃).ng;exact h.b.V bP
  ((Nw (XZ<|h.mono _ _ hi H) _).t<|h.ma _ H)
  (O.t<|hw.t h.sub) (c.t<|Q.t h.sub) (hf.t hm) (hg.t hm) hr (Zz h.bg) (KF ..)<|λa m=>bL (h.dp (XO:j<=2*M)) d.le (ZB m).2.2
lemma jm(H:T^47*(D 64)^16<=R)(hi:64<=i)(w:i+48<=2*M)(g:R^4*D i<=D (i+24)):(R^2)^4*D (i+24)<=D (i+24+24):=by
 let Q(k:N0)(V:k<=8):R^k*D (i+24)<=D (i+24+3*k):=by induction k with
  |zero=>simp|succ k ih=>
   let j:=i+24+3*k;let b:0<D i:=h.dp XO;let O:R*D j<=D (j+3):=by apply(NK (XD:3≠0)).1;apply YU (have:=h.dp (XO:64<=2*M);have:=h.Z;have:=Xt bP H;bP:0<R*D i);calc _=R^4*D i*(D j)^3:=JR
    _<=_:=ZW<|Lt (ZY (v<|g.t<|h.mono (i+24) j (by omega) XO)<|(h.sf (i:=j-61) (by omega) (XO:64<=2*M) (by omega)<|show j+3<=2*M by unfold j;omega))<|NB (v H)<|h.mono (j-61+3) i (by omega) XO
   rw[Uw,Mu,show i+24+3*(k+1)=j+3 by omega];exact(XZ<|ih XO).t O
 rw[<-wU];exact Q 8 eF
def c(O:T^47*(D 64)^16<=R)(hi:64<=i)(Z:R^4*D i<=D (i+24))(g:i+24*k+24<=2*M):(R^(2^k))^4*D (i+24*k)<=D (i+24*k+24):=by induction k with
 |zero=>simpa|succ k ih=>rw[Ww 2 k,wU R,(JR:i+24*(k+1)=i+24*k+24)];exact h.jm (O.t<|YW ZS) XO XO XO
end UR
end UC
namespace DF
variable{P X Y:N O}{F:N Q}{n L M B H:R}
namespace KC
def gu(h:KC P X Y F n L B)(T:2*M+1<=L)(R:lS n M<=L)(d:L^100<=H)(o:H^1000<=n)(e:∀Y⊆X,∀j≤2*M,wt Y B j<=H):∃S⊆X,∃Y⊆X,n<=L^2*#Y/\∃G,UC.UR S P F G (wt Y B) n B M<|L^100:=by
 have p:=h.b;have x:=h.left;have i:=h.UN;have N:=h.se;have l:=h.pr;have O:=h.np;have ht':=(NS ZS L).t d;have z:=h.clear (by
  rw[<-wU];exact(NW p.Z XO).t
  <|(wU ..).le.trans<|(ZQ d).t o) R;let⟨Y,y,k,W⟩:=ED.pl (Rf.sy O h.bx) n B M;have c:n<=L^2*#Y:=by rw[sq,Mu];exact h.bx.t<|XZ<|k.t<|v R
 have E:=Rf.sy O c;have f:=ED.eQ (B:=B) p O (y.t x) (λ_ h=>i _<|y h) T c
 <|λj J=>(ZQ<|NB (XO:4<=H)
   <|Nw (e Y y j J) 2).t (by
     rw[(JR:(H*H^2)^16=H^48)];exact(NW XO XD).t o);let⟨S,w,A,q⟩:=ED.Tu E N f;have b:=w.t y;have K:n<=2*L^2*#S:=jN;have r:2*n<=L^100*#S:=by
  have g:4*L^2<=L^100:=(v XO).t
  <|(Uw L 2).s.le.trans<|NW p.Z XD;exact(XZ K).t<|jN
 have f:=NS (XD:100≠0) L;refine⟨S,b,Y,y,c,ED.GD F Y B n L M,⟨⟨N.t f,T.t f,XO,λ_ m=>i _<|b m,?_,ED.OC E _ _,λ_ _ h _=>ED.Nd XO h,?_,?_,?_,q,λ_ h=>ED.lQ p O h⟩,p.u f,b.t x,XO,?_⟩⟩;intro u i a U Q h;apply YU (by unfold lS;positivity:0<2*lS n M);exact(JR:2*lS n M*(10^50*U.card)=2*10^50*lS n M*U.card).le.trans
  <|(z u i a U (Q.t b) h).t<|k.t<|(XZ A).tq JR;intro j J;apply YV (have:=p.Z;bP:0<2*L^2);have g:=e Y y j J;apply D _<|K.tq<|MO ..;calc
   _<=H^2*H^2*(H*H^2):=by gcongr;omega
   _=H^7:=JR
   _<=_:=(NW (XO:0<H) XD).t o;exact λj _=>(fc<|ja _ w).t<|(ED.ma Y B j).t<|v XO;exact λj J C V Z E=>((let s:=O;let t:=p.card x;let⟨k,O⟩:=W _ J;(v<|(qL _).t<|Sm.M s t O).t<|(Sm.i t<|(Z.t w).t O).iE.t<|v<|Tn.gC (rn ..) E)).t
  <|(XZ r).tq JR;intro j J;have g:=e Y y j J;calc
  _<=(H*H*H^2*H)^16:=XG
  _=H^80:=JR
  _<=_:=(NW (XO:0<H) XD).t o
end KC
end DF
namespace DJ
open Dv.Ey
variable{I:Type}{S V W Z:F0 I}{p:I}{a b c d e r s t h:Q}{f g:I->Q}{A B C D E H K L M N R T i j:N0}
lemma cS(h:AR H a b c d)(hT:10<=T)(O:0<=r)(o:s=r*(H:R0)^5)(w:Cp S s f g ((H:R0)^2) A)(Y:∀i,#{x∈S|aB r (lF f g<|d*c) x=i}<=B)(u:#(i0 (aB s f) S)<=K)(k:#(i0 (aB s g) S)<=K)(v:#(i0 (aB s<|lF f g a) S)<=K)(X:#(i0 (aB s<|lF f g b) S)<=K)(hc:#(i0 (aB s<|lF f g c) S)<=K):#S^4<=K^7*((T^5+1)*B*A^3):=by
 have J:0<=s:=o.s▸bP;let R(a):=i0 (aB s<|lF f g a) S;have he(p)(P:p∈Re s f g S):RO s f g a b c p∈R a×ˢ(R b×ˢ R c):=let G:=aj J P;Xa ⟨QF _ G.2.1.1,Xa ⟨QF _ G.2.1.2,QF _ G.1.2⟩⟩;rw[(JR:K^7=K^4*K^3),Mu];refine(by
  let L:=sM S<|aB s g;let F(z:I×I):=(aB s f z.1,aB s f z.2);let G:#(i0 F L)<=K^2:=Lt (fc<|show i0 F L⊆i0 (aB s f) S×ˢ i0 (aB s f) S from(Yg.2 λz hz=>let⟨a,b⟩:=QV (Qk hz).1;QG))<|by rw[Fa,<-sq];exact ZQ u
  exact Lt (Lt (ZX<|ZQ<|(cL S _).t<|ZT k)<|Iq<|uw ..)<|(XZ ((cL L F).t<|Zj G:#L^2<=K^2*#(Re s f g S))).tq JR:_<=_).t<|XZ<|(cB (RO s f g a b c) he ?_).t<|Zj (by rw[Fa,Fa];exact(NB v<|NB X hc).tq JR);intro z _;let E:={i∈(Re s f g S)|RO s f g a b c i=z};have n (p)(P:p∈E)(q)(Q:q∈E):=(Qk P).2.t (Qk Q).2.s;let l:=aB r<|lF f g<|d*c;have ht:#(i0 l<|i0 (λp=>p.1.1) E)<=1+1:=by refine Sk.nw ?_ O;intro x U y hy;apply ZK U;intro p P;apply ZK hy;intro q Q;rw[qe];have hp':=h.bg;apply Zf _ (bP:(0:R0)<(H:R0)^5);rw[Yu,<-Mu,MO _ r,<-o];exact DT J (Qh h.bg) h.oW h.kt h.three h.eq (Qk P).1 (Qk Q).1 QG
 exact(FB J h.bg h.Dw h.three w YD n).t<|Zj<|(cB l QG<|λ_ _=>(fc<|UF _<|Yg.2 λ_ e=>(aj J (Qk e).1).1.1).t<|Y _).t<|Zj<|ht.t<|Zz (bP:0<T^5)
def sR(h:AR H a b c d)(ht:10<=T)(G:0<=r)(o:s=r*(H:R0)^5)(hn:0<N)(hr:#W<=T*R)(hu:Cp W s f g ((H:R0)^2)<|T^12*#W/N^2)(hf:Fw W s N R T f)(hg:Fw W s N R T g)(ha:Fw W s N R T<|lF f g a)(hb:Fw W s N R T<|lF f g b)(z:Fw W s N R T<|lF f g c):Fw W r N (6*R) (T^64)<|lF f g<|d*c:=by
 let⟨X,x,hx',hx''⟩:=hf;let⟨Y,hy,hy',hy''⟩:=hg.r x hx';let K:=hy.t x;let⟨P,hp,hp',m⟩:=ha.r K hy';let⟨Q,y,hq',F⟩:=hb.r QG hp';let⟨Z,hz,hz',hz''⟩:=z.r (by order) hq';let U:=hz.t<|y.t<|hp.t K;let⟨V,k,hv',J⟩:=pP (aB r<|lF f g<|d*c) W
  (have:0<T:=by omega
   bP:0<T^64*N) U (R:=R) λS q he=>by apply YU (XO:0<T);let O{l:I->R0}{D:F0 I}(h:S⊆D)(z:#(i0 (aB s l) D)<=T*N):=(fc<|ja _ h).t z;let u:=q.t hz;let v:=u.t y;let w:=v.t hp;exact((let n:=#W;show T*(#S)<=n by let L:=T^54*N^7;apply(NK (XD:4≠0)).1;apply YU (by unfold L;positivity:0<L);rw[uw];calc
    _<=L*(T^4*((T*N)^7*(T^6*(n/(T^64*N))*(T^12*n/N^2)^3))):=XZ<|XZ<|(cS h ht G o (λ_ hl=>hu _<|hl.t<|q.t U) he QG (O w hy'') (O v m) (O u F)<|O q hz'').t<|XZ<|Zj<|Zj<|by rw[Ww];nlinarith[(bP:0<T^5)]
    _=_:=by unfold L;ring
    _<=n*(T^12*n)^3*(T^7*N^7):=Zj<|NB (Nat.div_mul_le_self ..)<|ZQ<|Nat.div_mul_le_self ..
    _<=_:=ZX<|(ZT<|ZT<|NW (XO)<|XD:T^43*N^7*n^4<=_))).t hr
 exact⟨V,k.t U,have:=Kq U;have:=Kq k;have:=Kq<|k.t U;XO,J⟩
def WI(W:F0 I)(s:Q)(N R T B:N0)f:=∀r:Q,s<=r->r<=s*(B:Q)^Dy.fe->Fw W r N R T f
structure uH(W:F0 I)(s:Q)(N R T B:N0)(f g:I->Q):Prop where
 bg:10<=B
 mY:10<=T
 pos:0<N
 se:0<s
 eJ:#W<=T*R
 ve:∀p:Q,|p|<=1->Cp W s (lF f g p) g ((B:Q)^Dy.fe) (T^12*#W/N^2)
 m:WI W s N R T B g
 zero:WI W s N R T B<|lF f g 0
 oW:WI W s N R T B<|lF f g 1
 fH:∃a:Q,|a|<=B/\1<=(B:Q)*|a|/\1<=(B:Q)*|a-1|/\WI W s N R T B (lF f g a)
def BW(G:10<=T)(o:i<=j):bm T i<=bm T j:=NW F<|NW ZS o
namespace uH
variable(P:uH W s N R T B f g)
include P
lemma base i:B<=bm B i:=by simpa[bm]using BW P.bg<|zl i
lemma lr i:(10:Q)<=bm B i:=by exact_mod_cast P.bg.t<|P.base i
def Ft(m:uH W s N R T B f g)i(a:Q):=|a|<=bm B i/\∀r:Q,s<=r->r*bm B i<=s*(B:Q)^Dy.fe->Fw W r N (6^i*R) (bm T i) (lF f g a)
lemma up(o:i<=j)(h:P.Ft i a):P.Ft j a:=let G:(bm B i:Q)<=bm B j:=by exact_mod_cast BW P.bg o
 ⟨h.1.t G,λr O m=>(h.2 r O<|(ll G<|P.se.le.trans O).t m).u (BW P.mY o)<|v<|NW XD o⟩
def x i G(m:WI W s N R T B<|lF f g a):=(P.up bP<|by simp[Ft,bm,wZ,yw,OM];exact⟨G,λr o O=>m r o<|(jf (P.se.le.trans o) (by exact_mod_cast(Zz P.bg):(1:Q)<=B)).t O⟩:P.Ft i a)
abbrev U i:=P.x i ZS P.zero
abbrev o i:=P.x i (by exact_mod_cast(Zz P.bg)) P.oW
def Xs(w:T<=H)(n:s<=r)J(m:a<=(B:Q)^Dy.fe):=show Cp W r (lF f g e) g a<|H^12*#W/N^2from λY z F=>(P.ve e J Y z λx U y O=>let⟨o,G⟩:=F _ U _ O;⟨(uO n bP).t<|o.t m,(uO n bP).t<|G.t m⟩).t XG
end uH
abbrev Jy J z u n v(X:Cp W s f g (B^2)<|T^12*#W/N^2)(hv:LA V s g C M)(G:V⊆W)(hy:#(W\V)<=R)(he:4*R<=#W)(O:|a|<=B)(hf:Fw W s N R T<|lF f g a):=let K:=f0 (aY s f g C a)<|W×ˢ W;show#W^2<=8*T*N*#K by
 let⟨S,o,he',hc⟩:=hf.r G hy;let L:=sM S<|aB s<|lF f g a;have hw:=o.t G;have hd:#L<=#(nT S s f g a C)+#K:=by rw[<-cA<|λp=>(C:Q)*|g p.1-g p.2|<=1];apply Nj;exact fc λp hp=>let⟨hp,hh⟩:=Qk hp;let⟨hp,hr⟩:=Qk hp;QH ⟨QG,hr,Yf hh⟩
 linarith only[show#W^2<=4*(T*N)*#L by have:=Kq hw;calc _<=(2*#S)^2:=ZQ F
  _=4*#S^2:=JR
  _<=_:=ZW<|ZU<|(cL S _).t<|ZT hc,(XZ<|let b:=T^12*#W/N^2;let c:=O;let d:=hw;let l:=o;let Z:=nT S s f g a C;show#Z<=#W*(M*b)by let L:=Z;let E:=aB s<|lF f g a;have o(p)(P:p∈L):p.1∈S/\p.2∈S/\E p.1=E p.2/\(C:R0)*|g p.1-g p.2|<=1:=let⟨hl,O⟩:=Qk P;let⟨hz,o⟩:=Qk hl;QG;refine cB QP QG λx _=>?_;let Y:={p∈L|p.1=x};let U:=i0 UP Y;have r:Ij UP (Y:SZ<|I×I):=λi r j G e=>QG;rw[<-Fj r];have w(y)(h:y∈U):y∈S/\E x=E y/\(C:R0)*|g x-g y|<=1:=QG;refine(cB (aB s g) QG ?_:#U<=#(i0 _ U)*b).t<|Zj<|hv U QG (by grind[Zo,Dy.nR]);intro k _;apply X _ QG;intro p P q Q;have O:(10:R0)<=B:=Qh u;have hg:=cQ J<|(Qk P).2.t (Qk Q).2.s;exact⟨first J O c (XL:s*|g p-g q|<=2)<|(w _ QG).2.1.s.t (w _ QG).2.1,hg.t jN⟩).t<|tz z n v,NU (8*T*N) hd]
section
variable{U:F0 Q}
def xt(J:0<=r)(o:r*C=s)(w:10<=T)(z:10<=B)(Y:0<N)(u:T^16*M<=N)(k:Cp W s f g ((B:Q)^2)<|T^12*#W/N^2)(l:LA V s g C M)(n:V⊆W)(q:#(W\V)<=R)(v:4*R<=#W)(hw:0<#W)(hf:∀a∈U,|a|<=B/\Fw W s N R T (lF f g a)):span r U<=8*T*N*(2*1+1):=by let⟨D,O,x,y⟩:=ee U<|Bx r;apply YV (P:0<#W^2);let o:=Um _ (λa G=>Jy (o▸Ye J (NH _)) w z Y u k l n q v QG QG)<|λp _=>(by
 rw[<-Fj<|x.mono<|QG];have G:=o▸Ye J (NH _);exact Sk.ma J λa F b z=>let⟨X,hh⟩:=ZB F;(jf P hh.le).t<|by push_cast;let L(a):=lF f g a p.1-lF f g a p.2;let K:=g p.1-g p.2;rw[show r*|a-b| *(C*|K|)=s*(|a-b| *|K|)by rw[<-o];ring,<-aM,show(a-b)*K=L a-L b by unfold L lF;ring];refine(ll (js ..) G).t ?_;rw[Za];exact(aa (cQ G X)<|cQ G (ZB z).1).t hN:#{a∈D|aY s f g C a p}<=2+1);rw[y,Fa]at o;exact o.tq JR
end
lemma next T i:bm T (i+1)=((bm T i)^2)^64:=by unfold bm;rw[<-wU,<-wU,Ww]
lemma se(m:0<s)(G:s<=r)(O:1<=t)(o:r*(t^2)^64<=s*a):s<=r*(t^2)^5/\r*(t^2)^5*t<=s*a/\(t^2)^2<=a:=by let P:=m.te G;refine⟨G.t<|jf P.le<|OW<|OW O,by rw[Mu,<-wU,<-Ww];rw[<-wU]at o;exact(ll (wG O XD) P.le).t o,?_⟩;apply Zf _ m;exact(Yl G (wG (OW O) XD) bP P.le).t o
namespace uH
variable(P:uH W s N R T B f g)
include P
def FY(hp:P.Ft i e)(z:|e|<=1)(q:P.Ft i a)w(v:P.Ft i c)(hu:1<=(bm B i:R0)*|b-e|)(y:d*(b-e)=a-e):=show P.Ft (i+1)<|e+d*(c-e)by
 let j:=bm B i;let k:=P.bg.t<|P.base i;let⟨Y,F⟩:AR (j^2) (a-e) (b-e) (c-e) d/\|e+d*(c-e)|<=((j^2)^64:N0):=(by
  let Q:=(j:R0)^2;let F:(10:R0)<=j:=Qh k;let O:(j:R0)+1<=Q:=by unfold Q;nlinarith
  let hf:=(js ..).t<|(aa q.1 z).t O;let hg:=(js ..).t<|(aa v.1 z).t O;have w:1<=Q*|b-e|:=hu.t<|uO XL<|Xb _;have Y:|d|<=Q^2:=(jf (Xb d) w).t<|by rw[Xu,<-aM,y,sq];exact ll hf XL
  rw[Ny,Ny];exact⟨by refine⟨jN,?_,?_,?_,?_,y⟩<;>rw[Ny]<;>assumption,(kb ..).t<|by rw[aM];apply Lt<|aa z<|Yl Y hg (Xb _)<|qg _;exact(by nlinarith[(OW XL:1<=Q^3)]:_<=Q^4).t<|wG XL XD⟩);refine⟨F.tq<|by rw[next],?_⟩;intro r X hm;rw[next,Ny,Ny] at hm;have n:(1:R0)<=bm B i:=Yk<|P.lr i;let⟨o,O,U⟩:=DJ.se P.se X n hm;let H:=bm T i;have m:=NS (XD:2≠0) H;have G:=(by simpa[H,bm] using BW P.mY<|zl i:T<=H).t m;have l (x)(h:P.Ft i x):Fw W (r*((bm B i:R0)^2)^5) N (6^i*R) (H^2)<|lF (lF f g e) g<|x-e:=by rw[(show lF (lF f g e) g (x-e)=lF f g x by funext x;unfold lF;ring)];exact(h.2 _ o O).u m eF
 have J:=sR Y (P.mY.t G) (P.se.le.trans X) QG P.pos (P.eJ.t<|NB G<|NI _ bP) (P.Xs G o z<|by rw[Ny];exact U) ((hp.2 _ o O).u m eF) ((P.m _ o<|(jf (P.se.le.trans o) n).t O).u G<|NI _ bP) (l a q) (l b w)<|l c v;rw[(by funext x;unfold lF;ring:lF (lF f g e) g (d*(c-e))=lF f g (e+d*(c-e))),(JR:6*(6^i*R)=6^(i+1)*R)] at J;rw[next];exact J
abbrev Ra(G:P.Ft i a)(m:P.Ft i b)U O:=by simpa using P.FY (P.U i) ZS G m (P.o i) (YM U) (d:=d)<|YM O
abbrev Y(G:P.Ft i a)(m:P.Ft i b):=by
 simpa using P.FY (P.U i) ZS G (P.o i) m
  (by simpa using(by linarith[P.lr i]:(1:Q)<=bm B i)) (d:=a) ZS
def Ng i(F:3<=i):P.Ft i<|-1:=let⟨x,U,m,n,J⟩:=P.fH;let G(i:N0):=P.x i U J;let O(i:N0)(r:Q)(w:1<=(B:Q)*|r|):1<=(bm B i:Q)*|r|:=w.t<|uO (by exact_mod_cast P.base i)<|Xb _;P.up F<|P.Ra (P.FY (P.o 1) ZS (P.Y (G 0)<|G 0) (G 1) (P.U 1) (O _ _ n) (d:=x+1) JR) (G 2) (O _ _ m) JR
abbrev X m(J:P.Ft i a):=by let h:=P.FY (P.o i) ZS (P.U i) (P.Ng i m) J (by norm_num;linarith[P.lr i]) (d:=1/2) G;rwa[(G:1+1/2*(a-1)=(1+a)/2)]at h
abbrev n hi o:=show P.Ft (i+2) (1+a)from P.Ra (P.X hi o) (P.X hi<|P.U i) (by simp;linarith[P.lr<|i+1]) G
abbrev neg m o:=(by simpa using P.Y (P.Ng i m) o:P.Ft (i+1)<|-a)
def Ua(hi:3<=i)o(J:P.Ft i b)(G:1/2<=|a|):=(let O:=P.Ra J o (by nlinarith[P.lr i]) (d:=b/a)<|vM _ (by grind[Gz]);by grind[P.Y (P.up (F:i<=i+3) o)<|P.n F O]:P.Ft (i+4)<|a+b)
abbrev add(hi:3<=i)o J:=(by by_cases z:1/2<=|a|;exact P.up F<|P.Ua hi o J z;grind[P.neg F<|P.n F<|P.neg F<|P.Ua F (P.n hi o) (P.up F J)<|YA (gB a)<|Yb<|1+a]:P.Ft (i+10)<|a+b)
lemma sub(hi:3<=i)(o:P.Ft i a)(J:P.Ft i b):P.Ft (i+11)<|a-b:=YQ<|P.add F (P.up F o)<|P.neg hi J
variable{U:F0 Q}
def Wm(h:∀a∈U,P.Ft 0 a)(G:r∈sh U U):P.Ft 46 r:=by obtain⟨⟨x,y⟩,O,rfl⟩:=QJ G;exact P.up F<|P.add eF (P.up ZS<|h _ (QV O).1)<|P.up ZS<|h _ (QV O).2
def Xn(h:∀a∈U,P.Ft 0 a)(O:FE U a b)(Q:r∈sh U (mj U a b)):P.Ft 46 r:=by obtain⟨⟨p,q⟩,hp,rfl⟩:=QJ Q;obtain⟨⟨j,l⟩,J,rfl⟩:=QJ (QV hp).2;let⟨hj,J⟩:=QV J;obtain⟨x,X,y,hy,z,hz,w,hw,rfl,O⟩:=O;have G{u}(hu:u∈U)(i:N0):=P.up (zl i)<|h u hu;have k:=P.sub eF (G hz 3)<|G hw 3;have v:=P.sub eF (G X 3)<|G hy 3;exact P.add XD QG<|P.sub XD (P.Y (P.up F<|P.Y (YQ<|P.n (i:=12) XD<|P.o _) k) QG)<|P.Y (by rcases O with rfl|rfl;exact P.up XD v;exact P.add XD v k) QG
end uH
variable{U Z:F0 Q}
def Xc(o:10<=B):(bm B 46:Q)^2<=(B:Q)^Dy.fe:=by exact_mod_cast(by unfold bm Dy.fe;rw[<-wU];exact NW F ZS)
def uH.cy(P:uH W s N R T B f g)(hs:0<=r)(Q:r*C=s)(hd:0<D)(m:T^Dy.fe*D<=E)(hf:L<=N*D)(hn:N*D<=T*L)(hr:4*(6^46*R)<=#W)(hw:0<#W)(hv:DL W s g C R T E L)(F:∀a∈U,|a|<=B/\WI W s N R T B (lF f g a))(l:WN U Z B):span r Z*D<=T^Dy.fe*L:=by
 let n:=P.mY;let v:T<=bm T 46:=by simpa[bm]using BW P.mY (XD:0<=46)
 let⟨V,hV,hv',hm⟩:=hv;have q:#(W\V)<=6^46*R:=hv'.t<|NI _ bP;let Y:=(bm T 46)^16;let X:=T*L/E;have J:Y*X<=N:=(by apply YV (bP:0<T*D);calc _=X*(Y*T*D):=JR
  _<=X*E:=XZ<|Lt (Zj<|(FO n).s▸XZ (YW (XD:6≠0))) m
  _<=T*(N*D):=(Nat.div_mul_le_self (T*L) E).t<|XZ hf
  _=_:=JR);have hp:8*bm T 46*N*(2*1+1)*D<=T^Dy.fe*1*L:=(let ht':0<T:=XO;by rw[FO n];calc _=8*(2*1+1)*bm T 46*(N*D):=JR
  _<=T^2*1*Y*(T*L):=NB (NB (by nlinarith[Nw n 2])<|YW (XD:16≠0)) hn
  _=Y*T^3*1*L:=JR
  _<=_:=by gcongr;decide);rw[Yu<|T^Dy.fe] at hp;let M:=Xc P.bg;refine(Zj<|xt hs Q (n.t v) (P.bg.t<|P.base 46) P.pos J (by simpa only[(by funext x;simp[lF]:lF f g 0=f)] using P.Xs v eF (e:=0) ZS M) hm hV q hr hw ?_).t hp;let G (a)(h:a∈U):P.Ft 0 a:=P.x _ (F a h).1 (F a h).2;intro x O;let hg:P.Ft 46 x:=by rcases l with rfl|rfl|⟨a,b,m,rfl⟩|⟨B,k,J,hx'⟩;exact P.up XD<|G _ O;exact P.Wm G O;exact P.Xn G m O;let⟨x,hx,y,q,z,l,w,hw,Q,m⟩:=(hx' x O);have o {u}(F:u∈U):=P.up (XD:0<=3)<|G u F;exact P.up (XD:15<=46)<|P.Ra (P.sub eF (o hx)<|o q) (P.sub eF (o l)<|o hw) (Q.t<|uO (by exact_mod_cast J.t<|P.base 14)<|Xb _) m.s
 exact⟨hg.1,hg.2 s eF<|ll ((lx (Yk<|P.lr 46) (XD:2≠0)).t M) P.se.le⟩
end DJ
namespace Gk
variable{ι:Type}{S W X Y U:N O}{x y z u v t o:O}{r s p l:Q}{D:R->R}{C T k j M i B A H:R}{G:O->O->Prop}
open UC (Pf)
structure ab(X:N O)(G:O->O->Prop)(D:R->R)(B M T:R):Prop extends Pf X G D B M T where
 f:D 0<=T
 sf:∀i<2*M,D (i+1)<=T*D i
lemma SF(J:0<B)(hi:i+k=j)(h:RE B j*r<=(B:Q)^k):RE B i*r<=1:=by apply Zf _ (XB:(0:Q)<(B:Q)^k);rw[<-hi,ra,MO<|RE B i,Mu]at h;rwa[Yu]
namespace ab
variable(h:ab X G D B M T)
include h
lemma n(g:i<=2*M)(O:j<=i+k)(P:j<=2*M):D j<=T^k*D i:=by by_cases c:i<=j;obtain⟨l,rfl⟩:=Nat.exists_eq_add_of_le c;exact(by clear O c;induction l with
 |zero=>simp|succ l J=>rw[<-qo,Uw,Mu];exact(h.sf _ F).t<|XZ<|J F:D (i+l)<=T^l*D i).t<|Zj<|NW h.Z F;exact(h.mono j i F g).t<|NI _<|Qw h.Z _
lemma cS(J:j<=2*M)(O:Y⊆X)(g:∀x∈Y,∀y∈Y,RE B j*‖x-y‖<=(B:Q)^k):(D j)^2*#Y<=T^(2*k+2)*#X:=by
 let w:=h.bg;let c:(D<|j-k)^2*#Y<=T^2*#X:=by rcases ka k j with Z|Z;refine(h.cJ (j-k) F 1 Y O<|λx P y O=>?_).t<|Zj<|(sq T).s▸XZ F;rw[qe];exact SF h.bp E<|g _ P _ O;rw[Nat.sub_eq_zero_of_le Z];exact NB (ZQ h.f) XG
 exact(Zj<|Nw (h.n (i:=j-k) (k:=k) F F J) 2).t<|by
  rw[uw,Mu];exact(XZ c).tq JR
lemma tz{A}(J:j<=2*M)(P:x∈X)(n:Y⊆X)(g:∀y∈Y,JP.fR B (y-x)/\lE (RE B j) x y∈A):#Y*D j<=#A*T^12*#X:=by
 let c:=h.n (k:=3) (i:=j-3) F F J;by_cases Q:3<=j;apply YV<|h.dp J;calc _=#Y*(D j)^2:=JR
  _<=_:=XZ<|ZQ c
  _=_:=JR
  _<=#A*T^4*D j*#X*T^6:=Zj<|h.toPf.tz F J P n g
  _=#A*T^10*#X*D j:=JR
  _<=_:=by have:=h.Z;gcongr;decide
 rw[Nat.sub_eq_zero_of_le F]at c;rcases Y.eN with O|⟨y,O⟩;simp[O];rw[MO #Y];exact NB (c.t<|(XZ h.f).t<|(Ww T 3).s.le.trans<|(NW h.Z F).t<|NI _ (E)) XG
end ab
structure av(X:N O)(G:O->O->Prop)(D:R->R)(B M T:R)(x y:O):Prop where
 a:JP.fR B<|y-x
 Go:G x y
 fI:∀j k,j<=k->k<=2*M->Ft X G D B T x y j k
namespace ab
def oM(h:ab X G D B M T)(J:x∈X):10^48*#{y∈X|¬av X G D B M T x y}<=#X:=by
 let Z:=fC<|2*M+1;let I:={i∈(Z×ˢ Z)|i.1<=i.2};let F(i:R×R):={y∈X|JP.fR B (y-x)/\G x y/\¬Ft X G D B T x y i.1 i.2};let Y:={y∈X|JP.fR B (y-x)/\G x y/\¬av X G D B M T x y};let q:#I<=T^2:=YE.t (by rw[Fa,Yc,<-sq];exact ZQ h.TM);let g:T^4*#Y<=#I*#X:=by
  refine Ia F (λi hi=>let a:=i.2;let b:=i.1;let c:=ZB hi;let d:a<=2*M:=(?_);by let e:=RE B b;let A:={i∈(lB X G e)|T^30*D a<#(Au X G e (RE B a) i)*D b};refine iA (Zz h.bg) (h.dp d) (h.dp<|c.t d) (h.tz (c.t d) J YD ?_)<|(uU (A:=A) (rn B b) (show e<=RE B a from wG (by exact_mod_cast(Zz h.base)) c) E).t<|XZ<|Zj<|h.LU a d;intro y Q;let⟨Q,V,f,g⟩:=Qk Q;exact⟨V,ZD (Ll J Q f _)<|Yf g⟩) ?_;grind[GV];intro y O;let⟨O,V,f,K⟩:=Qk O;let n:¬∀i k,i<=k->k<=2*M->Ft X G D B T x y i k:=by tauto
  push Not at n;let⟨i,k,hi,L,N⟩:=n;exact⟨(i,k),E,E⟩
 have:=(ZT<|Nw h.bg 2).t (by apply YU<|Qw h.Z 2;grind[g.t<|Zj q]:T^2*#Y<=#X);have:#{y∈X|¬av X G D B M T x y}<=#Y+#{y∈X|¬JP.fR B (y-x)}+#{y∈X|¬G x y}:=by refine Lt (w ?_)<|YG.t<|NZ YG _;intro y O;simp only[ZF,Y,FN] at O⊢;tauto
 have:=h.bA x J;have:=h.nB x;omega
end ab
def SJ(X W:N O)G D B M T y:={x∈W|av X G D B M T x y}
structure QR(X:N O)(G:O->O->Prop)(D:R->R)(B M T i:R)(W Y:N O)(o:O):Prop extends ab X G D B M T where
 se:i<=M
 sub:W⊆X
 MF:o∈W
 Fx:#X<=T*(D i)^2*#W tT:∀x∈W,∀y∈W,RE B i*‖x-y‖<=2
 pI:Y⊆X
 uh:#X<=2*#Y RW:∀y∈Y,av X G D B M T o y
 kc:∀y∈Y,10^40*#(W\SJ X W G D B M T y)<=#W
namespace ab
variable(h:ab X G D B M T)
include h
end ab
namespace QR
variable(h:QR X G D B M T i W Y o)
include h
def sy(J:v∈Y):#X<=3*#(eg B Y o v):=by let p(y):=e B (v-o)<|y-o;have:=(ZU<|w<|UF (λy=>¬p y) h.pI).t<|h.ag (h.RW v J).a o;have:=h.uh;have:=cA (s:=Y) p;change#X<=3*#(f0 p Y);omega
def choose(J:S⊆Y)(Z:#X<=4*#S)(P:u∈Y)(Q:v∈Y):=(by
 let g(x)(O:x∈Y):10^50*#{y∈S|¬e B (x-o) (y-o)}<=#X:=(XZ<|w<|UF _<|J.t h.pI).t<|h.ag (h.RW x O).a o;let R:=g _ P;have:=g _ Q;have:=h.xp;by_contra! n;have:#S<=#{y∈S|¬e B (u-o) (y-o)}+#{y∈S|¬e B (v-o) (y-o)}:=by refine Lt (w ?_) YG;intro x O;by_cases c:e B (u-o)<|x-o;exact FR _<|ZD O<|n x O c;exact E
 omega:∃t∈S,e B (u-o) (t-o)/\_)
def Up:=(have:=h.xp;let⟨v,J⟩:=XE (Zz h.uh:0<#Y);have:=h.sy J;let⟨u,c⟩:=XE (F:0<#(eg B Y o v));let O:eg B Y o v⊆Y:=YD;let X:=O c;let⟨t,n,P,_⟩:=h.choose O F X X;let⟨w,hw,Q,R⟩:=h.choose O F X<|O n;⟨v,J,u,c,t,n,w,hw,P,Q,R⟩:∃v∈Y,∃u∈eg B Y o v,∃t∈eg B Y o v,∃w∈eg B Y o v,e B (u-o) (t-o)/\e B (u-o) (w-o)/\_)
end QR
structure BI(X:N O)(G:O->O->Prop)(D:R->R)(B M T i:R)(W Y:N O)(o u v t:O):Prop extends QR X G D B M T i W Y o where
 m:v∈Y
 a:u∈eg B Y o v
 diag:t∈eg B Y o v
 gL:e B (u-o)<|t-o
 EX:∃w∈eg B Y o v,e B (u-o) (w-o)/\e B (t-o) (w-o)
namespace BI
variable(h:BI X G D B M T i W Y o u v t)
include h
def center:o∈X:=h.sub h.MF
lemma Go(O:y∈eg B Y o v):y∈Y:=ZA O
abbrev PO O:=(h.pI<|h.Go O:y∈X)
lemma rb(O:y∈eg B Y o v):e B (y-o)<|v-o:=let a:=ZB O;by grind[WE,e]
abbrev iE(O:y∈eg B Y o v):=h.dist (h.PO O) h.center
abbrev vr:=h.dist (h.pI h.m) h.center
abbrev Bd(O:y∈eg B Y o v):=Vg (h.iE O) h.vr
def Ge O:=show mo B (JP.coeff o u v y)from dV h.ea (h.Bd O) (h.Bd h.a) (h.rb O)<|h.rb h.a
lemma sV:mo B<|JP.h o u v t:=dV h.ea (Vg (h.iE h.a)<|h.iE h.diag) (h.Bd h.diag) h.gL<|h.rb h.diag
def Nm O:=(by rw[JP.sv,vQ,aM,(XD:(6:R)=3+3),Xw];exact Yl (di h.ea (Vg (h.iE h.a)<|h.iE O)<|h.rb O) h.sV.nv.1 P L:|JP.sv o u v t y|<=(B:Q)^6)
lemma c:JP.sv o u v t u=0:=by simp[JP.sv,JP.h,WE,MO]
lemma diagonal:JP.sv o u v t t=1:=Jv h.sV.nz
lemma eX(Z:y∈eg B Y o v):y-o=(JP.coeff o u v y:O)*((u-o)+(JP.sv o u v t y:O)*((JP.h o u v t:O)*(v-o))):=by rw[<-Mu _,<-Complex.ofReal_mul,JP.sv,vM _ h.sV.nz];have:=wN<|h.rb h.a;have:=wN<|h.rb Z;apply kC<;>simp[JP.coeff,JP.h]<;>field_simp<;>
 simp[WE]<;>ring
def Sr(J:y∈eg B Y o v)(Z:z∈eg B Y o v)(g:e B (z-o)<|y-o):=show 1<=(B:Q)^8*|_-JP.sv o u v t z|by let d:=JP.sv o u v t y-JP.sv o u v t z;have O:=OO (h.rb h.a) g;let W:=v-o;rw[KQ,<-aM,(by have:=wN<|h.rb J;have:=wN<|h.rb Z;unfold d JP.sv;rw[sW,vM _ h.sV.nz,vM _ h.sV.nz];grind[JP.h,WE]:WE (u-o) W*WE (z-o) (y-o)=d*JP.h o u v t*WE (y-o) W*WE (z-o) W),aM,aM,aM]at O;exact O.t<|(ll (Yl (Yl (ll h.sV.1 P) (h.Bd J) P P) (h.Bd Z) P P) P).t<|(Iq (JR:_=(B:Q)^7*|d| *(4*4))).t<|(ll (by linarith[h.ea]:(4:Q)*4<=B) P).tq JR
def gv:JP.VW B B i o v (JP.h o u v t)⁻¹<|JP.vc B i o u v t:=⟨h.sV.nv,λ_=>inv_mul_cancel_left₀ h.sV.nz _⟩
end BI
namespace QR
variable(h:QR X G D B M T i W Y o)
include h
variable{l:O->Q}
abbrev m(g:JP.VW B B i o y p l)(J:j<=i)P R:=let K:=i+j;show|(2*|p| *(RE B j*|l x-l z|)-RE B K*|‖x-y‖^2-‖z-y‖^2|)|<=8 by
 let a:=RE B j*(2*p*(l x-l z));let b:=RE B K*(‖z-y‖^2-‖x-y‖^2);let O:a-b=RE B K*(‖x-o‖^2-‖z-o‖^2):=by unfold a b;rw[(λx z=>(by rw[Mu,Zb,g.Tq,g.Tq];simp[JP.aX,dO,<-ox,Ky];ring:2*p*(l x-l z)=RE B i*((‖z-y‖^2-‖x-y‖^2)+(‖x-o‖^2-‖z-o‖^2)))),ra];ring
 have n:|a-b|<=8:=by rw[O,aM,an<|rn ..];exact(have O(y)(Z:y∈W):RE B K*|‖y-o‖^2|<=4:=by rw[an<|qg _,ra];refine(uO (ll (Je h.ge J)<|rn ..)<|qg _).t ?_;rw[<-sq,<-uw];exact(wW (Ye (rn ..)<|nZ _) (h.tT _ Z _ h.MF) 2).t hN
  (ll (js ..)<|rn ..).t<|by rw[Za];exact YA (O x P)<|O z R)
 have c:=(Aj a b).t n;rw[aM,an<|rn ..,aM,aM,Yo (hN:(0:Q)<2),aM<|RE B K,an<|rn ..,Zo<|‖z-y‖^2,Xu]at c;exact c
def g(w:JP.VW B B i o y p l)(V:y∈Y)(I:j+4<=i)(hk:k<=j)(b:U⊆SJ X W G D B M T y)(c:0<=s)(hs':s<=RE B j)(q:k=0\/∀x∈U,∀z∈U,RE B k*|l x-l z|<=2):#(i0 (aB s l) U)*D (i+k)<=T^40*D (i+j):=by
 let f (m)(x):=lE (RE B<|i+m) x y;have hw:U⊆W:=b.t YD;have E:i+(j+4)<=2*M:=Zz h.se;let a:=i+(k-4);have K:#(i0 (f<|k-4) U)<=8+1:=by refine Sk.nw ?_<|rn ..;intro x J z O;push_cast;by_cases L:k<=4;rw[Nat.sub_eq_zero_of_le L,dz,qB,aM,an<|ze (nZ _)<|nZ _,Xu];exact(Yl (aa (h.dist (h.sub<|hw J)<|h.pI V)<|h.dist (h.sub<|hw O)<|h.pI V) (show RE B i*|‖x-y‖-‖z-y‖|<=2 by apply Lt<|ll (AW ..)<|rn ..;rw[Yh];exact h.tT _ (hw J) _<|hw O) (Ye (rn ..)<|Xb _) hN).t hN;exact(SF h.bp (XO:a+4=i+k)<|(by let F:=h.ea;linarith only[((Xm<|h.m w (XO:k<=i) (hw J)<|hw O).1),Yl w.bound.1 (q.rl XO _ J _ O) (Ye (rn ..)<|Xb _) P,F,wG (XL:(1:Q)<=B) (XD:1<=3),uO F (P:0<=(B:Q)^3)])).t hN
 have N:#(i0 (f<|j+4) U)<=#(i0 (f<|k-4) U)*(T^30*D (i+(j+4))/D a):=by refine Fk _ _ λA d w=>?_;rcases A.eN with R|⟨x,J⟩;simp[R];have c:i0 (f<|j+4) A⊆Au X G (RE B a) (RE B<|i+(j+4)) (f (k-4) x):=Yg.2 λz O=>(w _ J _ O).s▸QK ⟨(z,y),QH ⟨QH ⟨Xa ⟨h.sub<|hw<|d O,h.pI V⟩,(Qk<|b<|d O).2.Go⟩,rfl⟩,rfl⟩;exact(fc c).t<|(JN<|h.dp XO).2<|(ZB<|b<|d J).fI a (i+(j+4)) XO E
 have hf:#(i0 (aB s l) U)<=#(i0 (f<|j+4) U)*(1+1):=by
  refine Sk.u (λx=>‖x-y‖^2) l c λx J z O eq=>?_;rw[qe];exact(uO hs'<|Xb _).t
  <|SF h.bp rfl<|by
    let q:=rn B<|j+4;refine(Ze P w.bound.2).t ?_;rw[Mu,Ww (B:Q) 3];exact ll ((show |p| *(RE B (j+4)*|l x-l z|)<=5 by exact YA ((Xm<|h.m w I (hw J)<|hw O).2)<|cQ (rn ..) eq).t<|Yk h.ea) P
 let e:=T^30*D (i+(j+4))/D a;let r:=D<|i+j;calc
  _<=((8+1)*e*(1+1))*(T^4*D a):=NB (hf.t<|Zj<|N.t<|Zj K)<|h.n (i:=a) (k:=4) (j:=i+k) XO XO XO
  _=18*T^4*(e*D a):=JR
  _<=18*T^4*(T^30*(T^4*r)):=XZ
  <|(Nat.div_mul_le_self ..).t<|XZ<|h.n (i:=i+j) (k:=4) XO XO E
  _=18*T^38*r:=JR
  _<=T*T^38*r:=by gcongr;have:=h.bg;omega
  _=T^39*r:=JR
  _<=_:=Zj<|NW h.Z XD
lemma bL:#W<=T^100*(#W/10^40):=by let c:=h.bg.t (by apply YU<|NX h.Z<|Qw (h.dp (Zz h.se:i<=2*M)) 2;exact(Iq (JR:_=T^2*(D i)^2)).t<|(h.mY _<|Zz h.se).t h.Fx:T<=#W);exact Lt F<|Zj<|h.bg.t<|YW XD
def rJ(J:j<=i):D (i+j)<=JP.Ra D i j*D i/\JP.Ra D i j*D i<=2*D (i+j):=let O:i+j<=2*M:=by have:=h.se;omega
 ⟨(Nat.lt_mul_of_div_lt (ju _)<|h.dp F).le,by rw[JP.Ra,qm,OM,jw];exact NJ (Nat.div_mul_le_self ..)<|h.mono _ _ F O⟩
def DI(Q:JP.VW B B i o y p l)(c:y∈Y)(J:j+4<=i)(P:k<=j)(R:0<=s)(O:s<=RE B j)(n:T^100<=H):DL W s l (B^k) (#W/10^40) H (D<|i+k)<|D<|i+j:=by refine⟨SJ X W G D B M T y,YD,Zz<|h.kc _ c,?_⟩;intro U w g;exact(JN<|h.dp (Zz h.se:i+k<=2*M)).2<|(h.g Q c J P w R O QA).t<|Zj<|(NW h.Z F).t n
end QR
namespace BI
variable(h:BI X G D B M T i W Y o u v t)
include h
end BI
namespace ab
abbrev kT(h:ab X G D B M T)[DE ι]{A:N ι}J(w:Y⊆X)(p:O->ι)(hp:∀y∈Y,p y∈A)(g:∀y∈Y,∀z∈Y,p y=p z->RE B j*‖y-z‖<=(B:Q)^C):=let Z:=T^(2*C+2)*#X;(by refine(Zj<|cB p hp (k:=Z/(D j)^2)<|λl _=>(JN<|Qw (h.dp J) 2).2<|by rw[MO];refine h.cS J E ?_;aesop).t ?_;rw[Mu];exact XZ<|Nat.div_mul_le_self ..:#Y*(D j)^2<=#A*Z)
end ab
namespace BI
lemma ve(h:BI X G D B M T i W Y o u v t)(b:j+A<=i)(c:100<=A)(hp:|p|<=1):Dy.Cp W (RE B j) (lF (JP.aX B i o u) (JP.vc B i o u v t) p) (JP.vc B i o u v t) ((B:Q)^A)<|(T^A)^12*#W/(JP.Ra D i<|j+A)^2:=by
 intro S d e;have J:(D<|i+(j+A))^2*#S<=T^(2*(4*A)+2)*#X:=by
  refine h.cS (Zz h.se) (d.t h.sub) λx n z q=>?_;have V:(B:Q)^A<=(↑(B^A:R):Q)^2:=by exact_mod_cast NS (XD:2≠0)<|B^A
  let⟨L,hr'⟩:=e x n z q;have E:=(let H:=B^A;let K:=L.t V;let w:=hr'.t V;show RE B (i+j)*‖x-z‖<=(H:Q)^3 by
   have I:=h.ea;have L:1<=(B:Q)^3:=OW XL;let N:=(B:Q)^3*(H:Q)^2;have J:|WE (u-o)<|v-o| *‖(RE B<|i+j:O)*(x-z)‖<=8*(4*N):=by apply Rf.ia ((h.iE h.a).t hN)<|h.vr.t hN;rw[xd];linarith only[(let s:=RE B j;let f:=aX B i o u;let g:=vc B i o u v t;let a:=rn ..;(by rw[show f x-f z=lF f g p x-lF f g p z-p*(g x-g z) by unfold lF;ring];refine(ll (js ..) a).t ?_;rw[Za,aM,Xu s |p|,jw];exact aa K<|(jo XB hp).t w:s*|f x-f z|<=2*(↑H^2))),Ze (qg (H:Q)) L];rw[xd];linarith only[((Ze (Ye (rn ..)<|Xb _) h.sV.2).t<|by unfold JP.vc at w;rw[<-Zb,aM,Xu] at w;rw[Mu];exact ll w P:RE B j*|JP.aX B i o v x-JP.aX B i o v z|<=N),(P:0<=N)]
   rw[Nk,cr,Jq,an<|rn ..] at J;refine(Ze (Ye (rn ..)<|nZ _)<|h.rb h.a).t ?_;rw[Mu];exact(ll J<|qg _).t<|by linarith only[uO (by
    nlinarith only[show(B:Q)^6<=H by exact_mod_cast(NW h.bp F).t<|NW h.bp c,uO I (P:0<=(B:Q)^5),(P:0<=(B:Q)^5)]:32*(B:Q)^5<=H)<|qg (H:Q)]);rw[<-qo,ra,ku];exact(uO E<|rn ..).tq<|by unfold RE;push_cast;ring
 apply(JN<|by unfold JP.Ra;positivity).2;apply YV<|Qw (h.dp (Zz h.se:i<=2*M)) 2;calc _<=4*((D<|i+(j+A))^2*#S):=ZZ<|ZU<|Nw (h.rJ b).2 2
  _<=_:=XZ<|J.t<|XZ h.Fx
  _=4*T^(2*(4*A)+2)*T*#W*(D i)^2:=JR
  _<=_:=Zj<|Zj<|by calc _<=T*T^(2*(4*A)+2)*T:=by gcongr;have:=h.bg;omega
   _=T^(8*A+4):=JR
   _<=T^(A*12):=NW h.Z F
   _=_:=wU ..
end BI
def Wu(h:100<=H):100<=H*Dy.fe:=h.t<|NQ _<|by unfold Dy.fe;omega
namespace BI
variable(h:BI X G D B M T i W Y o u v t)
include h
def Wi{l}(w:JP.VW B B i o y p l)(J:y∈Y)(V:j+H*Dy.fe+4<=i)(a:100<=H):DJ.WI W (RE B j) (JP.Ra D i<|j+H*Dy.fe) (#W/10^40) (T^(H*Dy.fe)) (B^H) l:=by intro r b O;let c:r<=RE B (j+H*Dy.fe):=O.tq ?_;refine⟨SJ X W G D B M T y,YD,Zz<|h.kc _ J,?_⟩;apply YV<|h.dp (Zz h.se:i<=2*M);rw[Mu<|T^(H*Dy.fe)];exact(h.g w J V P (Subset.refl _) ((rn ..).t b) c L).t<|NB ((NW h.Z F).t<|NW h.Z<|Wu a) (h.rJ F).1;rw[ra,Ny,<-wU];rfl
def RO J c{r}(R:r∈JP.oP B Y o u v t):=(by apply ZK R;intro y O;exact⟨(h.Nm O).t<|by exact_mod_cast NW h.bp F,h.Wi (⟨h.Ge O,λx=>by unfold lF JP.vc JP.aX;rw[h.eX O];simp[dO];ring⟩) (h.Go O) J c⟩:|r|<=((B^H:N0):Q)/\DJ.WI W (RE B j) (JP.Ra D i<|j+H*Dy.fe) (#W/10^40) (T^(H*Dy.fe)) (B^H) (lF (JP.aX B i o u) (JP.vc B i o u v t) r))
end BI
def NC(B T C i:R)(D:R->R)U:=0∈U/\1∈U/\(∀r∈U,|r|<=(B:Q)^6)/\(∀j≤ i,D j<=T^100*span (RE B j) U)/\∀j k H K:R,100<=H->k+H*C<=K->j+K<=i->T^(H*C)*D i<=D (i+k)->∀V,WN U V (B^H)->span (RE B j) V*D i<=T^(H*C)*D (i+(j+K))
def Dx:R:=Dy.fe^2+Dy.fe+100
namespace BI
variable(h:BI X G D B M T i W Y o u v t)
include h
end BI
namespace ab
def dZ(h:ab X G D B M T)(hi:i<=M):∃U,NC B T Dx i D U:=by let⟨W,Y,o,hp⟩:=(let⟨W,O,⟨o,c⟩,F,hg⟩:=h.toPf.aH (Subset.refl _) (XE h.xp) (XO:i<=2*M);let p(x y):=av X G D B M T x y;let q:=lU p W;let Y:={y∈X|p o y/\q y};⟨W,Y,o,h,hi,O,c,F,QA,YD,have J:=Ba p (X:=X) (Y:={y∈X|¬q y}) (W:=W) E YD (λx hx=>h.oM<|O hx)<|λy n=>kg (Qk n).2;have h₁:=uT (A:=X) (p o) q;have g:10^48*#{y∈X|¬p o y}<=#X:=h.oM<|O c;by unfold Y;omega,E,λy n=>by rw[show W \ SJ X W G D B M T y={x∈W|¬p x y} by ext x;simp[SJ,p];tauto];exact(Qk n).2.2⟩:∃W Y o,QR X G D B M T i W Y o);let⟨v,hv,u,hu,t,Q,w,c,O,I,J⟩:=hp.Up;let P:BI X G D B M T i W Y o u v t:=⟨hp,hv,hu,Q,O,w,c,I,J⟩;exact⟨_,(let a:=P;by
 refine⟨QK ⟨u,a.a,a.c⟩,QK ⟨t,a.diag,a.diagonal⟩,by intro r hr;apply ZK hr;exact λy n=>a.Nm n,λj hj=>let b:=a;let d:j<=2*M:=(by have:=a.se;omega:j<=2*M);by let s:=RE B j;let U:=eg B Y o v;let Z:=JP.oP B Y o u v t;let p (y):=(lE s o y,Bx s<|JP.sv o u v t y,JP.sign<|JP.coeff o u v y);let Q (y)(n:y∈U):p y∈lB X G s×ˢ i0 (Bx s) Z×ˢ (JZ:N Bool):=Xa ⟨Ll b.center (b.PO n) (b.RW y<|b.Go n).Go _,Xa ⟨QF _<|QF _ n,UE _⟩⟩;let R:=b.kT (C:=8) d (λ_ m=>b.PO m) p Q (by
  intro y O w c eq;let⟨ha,g⟩:=Prod.mk.inj eq;let⟨g,L⟩:=Prod.mk.inj g;exact let a:=rn ..;by have P:=JP.RY (b.eX O) (b.eX c) L;rw[Yh,Nk,cr,Jq] at P;refine(ll P a).t ?_;rw[Za,Xu s 2,Xu s |JP.coeff o u v w|,<-Mu s];refine(aa (JP.rA a (b.RW y<|b.Go O).a ha)<|ll (Yl (b.Ge c).1 (Yl (cQ a g) (Yl b.sV.1 b.vr bP bP) bP hN) bP bP) hN).t ?_;have hi:=b.ea;have Q:=wG (XL:(1:R0)<=B) (XD:1<=6);have:=uO hi (bP:0<=(B:R0)^6);have h₇:=wG (XL:(1:R0)<=B) (XD:7<=8);linarith);rw[Fa,Fa,Yv,Fintype.card_bool] at R;let ht:=b.bg;apply YV<|NX (b.dp d) b.xp;calc _<=3*(T*D j*(span s Z*2)*(T^18*#X)):=ZX<|Lt (((ZT<|b.sy b.m).tq<|Mu ..).t<|ZU R)<|ZU<|NB (ZT<|b.LU j d) eF
  _=(6*T^19)*span s Z*(D j*#X):=JR
  _<=_:=Zj<|Zj<|(Zj XO).t<|(Uw T 19).s.le.trans<|NW b.Z XD,?_⟩;intro j k H K e hk hj F V hv;have J:H*(Dy.fe+1)<=H*Dx:=XZ (by unfold Dx;omega);rw[Za,Yu] at J;have Q:=NW a.Z<|Wu e;have c:j+k+H*Dy.fe+4<=i:=XO;have P:(T^(H*Dy.fe))^Dy.fe<=T^(H*Dx):=by rw[<-wU];exact NW a.Z<|by rw[Mu,<-sq];exact XZ<|by unfold Dx;omega
 let⟨O,g⟩:=a.rJ (XO:j+k+H*Dy.fe<=i);exact((show DJ.uH W (RE B<|j+k) _ (#W/10^40) (T^(H*Dy.fe)) (B^H) _ _ by
 let F:=NW a.Z<|Wu e;let ht:=NS (XD:100≠0) T;let I:=NS (XO:H≠0) B;refine⟨Zz a.base,Zz a.bg,by unfold JP.Ra;positivity,by have:=a.bp;unfold RE;positivity,a.bL.t<|Zj F,λp hp=>by rw[Ny,<-wU];exact a.ve XO (Wu e) hp,a.Wi a.gv a.m c e,(a.RO c e<|QK ⟨u,a.a,a.c⟩).2,(a.RO c e<|QK ⟨t,a.diag,a.diagonal⟩).2,?_⟩;let⟨w,hw,ha,I⟩:=a.EX;let L:=a.RO c e<|QF (JP.sv o u v t) hw;let hl:(B:R0)^8<=((B^H:R):R0):=by exact_mod_cast NW a.bp (XO:8<=H)
 let O:=a.Sr hw a.a ha;have f:=a.Sr hw a.diag I;rw[a.c,zR] at O;rw[a.diagonal] at f;exact⟨_,L.1,O.t<|uO hl<|Xb _,f.t<|uO hl<|Xb _,L.2⟩:_).cy (rn B j) (by rw[Ny,ra];rfl:RE B j*(↑(B^k:R):R0)=RE B (j+k)) (a.dp (Zz a.se:i<=2*M)) ((Zj P).t F) O (g.t<|Zj<|(Zz a.bg:2<=T).t<|(NS ZS T).t Q) XO (XH<|ZG o a.MF) (a.DI a.gv a.m c XO (rn ..) (Je a.ge XO) Q) (λ_ m=>a.RO c e m) hv).t<|NB P<|a.mono _ _ XO<|Zz a.se)⟩
end ab
end Gk
namespace GF
variable{D:R->R}{a b d i j k r B C L M Q T:R}
open Gk
structure HU(B T C M L:R)(D:R->R):Prop where
 bg:10<=T
 base:100<=B
 c:0<C
 s:100*C<=L
 g:32*L<=M
 pos:0<D 0
 f:D 0<=T
 mono:∀i j,i<=j->j<=M->D i<=D j
 n:∀{i j k},i<=M->j<=i+k->j<=M->D j<=T^k*D i
 eX:∀i,0< i->8*i<=M->D i^4<=T^6*D (8*i)^3
 x:T^(10000*C)<=D L
 Tq:∀i≤M,∃U,NC B T C i D U
def X T C L(D:R->R)i:=T^(100*C)*D i<=D (i+2*L)
namespace HU
variable(h:HU B T C M L D)
include h
def Z:0<T:=Zz h.bg
def lp:0<L:=Yz h.s h.c
lemma bp:0<B:=Zz h.base
def dp(H:i<=M):0<D i:=h.pos.te<|h.mono 0 i F H
def m hi(s:j+k+100*C<=i)f:=(by let⟨U,_,_,_,o,u⟩:=h.Tq i hi;calc _<=T^100*(span (RE B j) U*D i):=ZW<|ZU<|o _ F
 _<=_:=S<|u j k 100 _ eF eF F f U<|Or.inl rfl
 _=_:=by rw[Xw,Mu]
 _<=_:=v<|NW h.Z<|Zz h.c:D i*D j<=T^(200*C)*D (i+(j+(k+100*C))))
lemma nR(o:32*L<=a)(x:a<=M):∃i,4*L<=i/\i<=a/\a<=i+28*L/\X T C L D i:=by induction a,o using Nat.le_induction with
 |base=>let⟨i,hi,s,g⟩:∃i,4*L<=i/\i<=32*L/\X T C L D i:=(by
  by_contra! o;have y:=h.lp;have v(k:R)(x:k<=14):D (4*L+2*k*L)<=T^(k*(100*C))*D (4*L):=by induction k with
   |zero=>simp|succ k ih=>have hw:2*k*L<=28*L:=Zj F;rw[(G:4*L+2*(k+1)*L=4*L+2*k*L+2*L),aU k<|100*C,zm _<|100*C,Xw,Mu<|T^(100*C)];exact(kg<|o (4*L+2*k*L) F F).t<|S<|ih F
  have u:=h.dp (F:4*L<=M);have s:T^(10000*C)<=D (4*L):=h.x.t<|h.mono _ _ F F;have g:T^(10000*C)<=T^(6+1400*C*3):=by apply YV<|A u 3;exact ZW<|Lt (ZY (ZT s) (by rw[(G:32*L=8*(4*L))];exact h.eX _ F F:D (4*L)^4<=T^6*D (32*L)^3))<|ZU<|ZQ<|by simpa only[(G:4*L+2*14*L=32*L),(G:14*(100*C)=1400*C)]using v 14 eF
  exact(qw (Zz h.bg:1<T)<|Zz h.c).ng g);exact E
 |succ a o ih=>let⟨i,hi,s,v,g⟩:=ih F;by_cases hw:a+1<=i+28*L;exact E;let b:=g;let⟨j,t,u,f⟩:∃j,i<j/\j<=i+2*L/\X T C L D j:=(by
   have g:∃k,T^(100*C)*D i<=D (i+k):=ZG _ b;let k:=DZ g;have W:k<=2*L:=IZ g b;have o:T^(100*C)*D i<=D (i+k):=yi g;have w:=h.c;have v:=h.Z;have J:=h.s;have hp:0<k:=by by_contra! O;rw[(F:k=0),dz] at o;exact(OM<|D i).s.le.trans_lt (qf (ON (Zz h.bg) F)<|h.dp F)|>.not_ge<|o
   refine⟨i+k,F,F,?_⟩;unfold X;apply YU<|A v<|200*C;calc _<=T^(200*C)*(T^(100*C)*(T^(100*C+1)*D i)):=S<|S<|(h.n (k:=1) F F F).t<|(S<|kg<|aF g (F:k-1<k)).tq G
    _=D i*T^(400*C+1):=G
    _<=D i*D L:=S<|(NW v F).t h.x
    _<=_:=h.m F (F:L+k+100*C<=i) o
    _<=_:=S<|h.mono _ _ F F);exact E
def sum(f:a+b<=M)(H:b<=a):D a*D b<=T^(64*L)*D (a+b):=by
 let z:=h.s;let Z:=32*L;by_cases c:Z<=b;let⟨i,e,y,J,u⟩:=h.nR (F:Z<=a) F;calc _<=T^(28*L)*D i*(T^Z*D (b-Z)):=NB (h.n F J F)<|h.n F F F
  _=T^(60*L)*(D i*D (b-Z)):=G
  _<=_:=S<|(h.m F F u).t<|S<|h.mono _ _ F f
  _=_:=by rw[Xw,Mu]
  _<=_:=v<|NW h.Z F;rw[MO];exact NB ((h.n (k:=b) F F F).t<|(S h.f).t<|(Ww ..).s.le.trans<|NW h.Z F)<|h.mono _ _ F f
def Y(hi:i*d<=M):(D d)^i<=T^(64*L*i)*D (i*d):=by induction i with
 |zero=>simpa using(show 1<=D 0 from h.pos)
 |succ i ih=>rw[aU i d]at hi⊢;rcases zo i with rfl|hp;simp;exact NI _<|A h.Z _;rw[Ww,(G:64*L*(i+1)=64*L*i+64*L),Xw,Mu];exact(v<|ih F).t<|by rw[Mu];exact S<|h.sum hi<|NI _ hp
def IE(f:8^k*L<=M):T^(k+10000*C)<=D (8^k*L):=by let u:=h.c;induction k with
 |zero=>exact YM h.x
 |succ k ih=>rw[Uw,Mu]at f⊢;let v:=h.lp;apply(NK (XD:3≠0)).1;apply YU<|A h.Z 6;exact Lt (Iq<|by rw[Xw T 6,wU])<|Lt (NW h.Z F)<|Lt (Iq<|wU ..)<|(Nw (ih F) 4).t<|h.eX _ XB f
lemma de(g:0<d)(f:d<=M):D d<=(T^d)^3:=(h.n F F f).t<|(S<|h.f.t<|NS g.ne' T).t<|(sq ..).s.le.trans<|NW (A h.Z _) XD
def U(A:0<a)(v:0<r)c(s:r^(3*r+2)*a<=M):=show∃d,a<=d/\r*d<=M/\T^d<=(D d)^Q/\∀i≤r,D (i*d)<=T^d*(D d)^i by
 by_contra p;have e(k:R)(K:k<=3*r+1):∃d,a<=d/\d<=r^k*a/\T^d<=(D d)^Q/\(T^d)^k<=(D d)^r:=by induction k with
  |zero=>exact⟨a,eF,ZS,c,by rw[wZ];exact Qw (h.dp<|(NI _ P).t s) _⟩
  |succ k m=>
   let⟨d,f,J,W,o⟩:=m F;have g:r*d<=r^(k+1)*a:=by rw[Uw,Mu];exact S J
   have y:¬∀i≤r,D (i*d)<=T^d*(D d)^i:=λu=>p ⟨d,f,g.t<|(Zj<|NW v F).t s,W,u⟩;push Not at y;let⟨i,H,G⟩:=y;exact⟨i*d,f.t<|NI _<|by by_contra! Z;have:i=0:=F;rw[this,Mz,wZ,Yu]at G;exact(h.f.t<|(YW (F:d≠0))).not_gt G,(Zj H).t g,(by
    rw[(by rw[MO i d,wU]:T^(i*d)=_)];exact⟨(Nw W i).t<|by rw[<-wU,MO Q i,wU];exact Nw ((NI _<|Qw h.Z d).t G.le) Q,ZX<|ZY (NB (NW (Qw h.Z d) H)<|Nw o i)<|ZQ G.le⟩)⟩
 let⟨d,f,J,_,x⟩:=e (3*r+1) eF;have z:=x.t<|Nw (h.de (A.te f)<|J.t<|(Zj<|NW v (F:3*r+1<=3*r+2)).t s) r;rw[<-wU (T^d) 3] at z;exact(pZ (ON (Zz h.bg:1<T) F)<|ju _).ng z
end HU
end GF
namespace yR
variable{X Y Z:F0 Q}{a b h r s t x:Q}{H N T i j k m:R}
structure la(X:F0 Q)(H T N m:R)(accept:Q->Q->Prop):Prop where
 cS:10<=T
 ma:N<=T
 bg:10<=H
 pos:0<N
 norm:∀x∈X,|x|<=H
 Wi:∀j≤ m,N^j<=T*span ((H:Q)^j) X
 pair:∀j≤ m,span ((H:Q)^j) (sh X X)<=T^4*N^j
 f:∀a b,accept a b->span ((H:Q)^m) (sh X<|mj X a b)<=T^4*N^m
section
variable{F:Q->Q->Prop}
lemma la.hp(h:la X H T N m F):0<H:=Zz h.bg
lemma la.ea(h:la X H T N m F):(10:Q)<=H:=Qh h.bg
lemma la.lC(h:la X H T N m F)(D:i<=j)(g:j<=m)(W:span (H^j) (sh X Y)<=T^4*N^j)(P:∀a∈Y,∀b∈Y,(H:Q)^i*|a-b|<=(H:Q)^4):span ((H:Q)^j) Y<=T^12*N^(j-i):=by
 have l:=h.cS;have o:=h.hp;have O:∃t:Q,0<=t/\t<=(H:Q)^j/\N^i<=T^5*span t X/\∀a∈Y,∀b∈Y,t*|a-b|<=(↑(1:R):Q):=by by_cases c:4<=i;refine⟨(H:Q)^(i-4),bP,wG (Yk h.ea) XO,?_,?_⟩;exact Lt (Iq<|by rw[<-Xw,Nat.add_sub_of_le c])<|ZW<|NB (ZQ h.ma)<|h.Wi _ XO;intro a O b w;apply Zf _ (bP:(0:Q)<(H:Q)^4);rw[<-Mu,<-Xw,Nat.add_sub_of_le c,qe,Yu];exact(P a O b w);exact⟨0,eF,bP,(ZQ h.ma).t<|(NW XO XO).t<|NQ _<|XH<|(by by_contra! G;have:=h.Wi 0 XO;simp[span,G]at this:X.Nonempty).image _,L⟩
 let⟨t,o,J,f,c⟩:=O;apply YU<|A h.pos i;calc _<=T^5*(T^4*N^j*T^3):=Lt (Lt (v f)<|Iq<|Mu ..)<|S<|(TX o J c).t<|NB W<|(XO:(1+2)*2<=T).t<|YW B
  _=_:=by
   conv_lhs=>rw[(by rw[<-Xw,Nat.add_sub_of_le D]:N^j=N^i*N^(j-i))]
   ring
lemma la.uT(h:la X H T N m F)(O:|a|<=4*(H:Q))(o:1<=(H:Q)^k*|a|):∃i≤k,1<=(H:Q)^i*|a|/\(H:Q)^i*|a|<=(H:Q)^2:=by induction k with
 |zero=>exact⟨0,eF,o,by rw[wZ,OM];nlinarith[h.ea]⟩
 |succ k c=>by_cases W:1<=(H:Q)^k*|a|;grind[c W];exact⟨_,eF,o,by rw[Uw,Mu];nlinarith[h.ea]⟩
def la.n(h:la X H T N m F)(O:F a b)(D:i<=m)(A:(H:Q)^i*|a|<=(H:Q)^2)(C:|b|<=2*|a|)(J:Z⊆X):span ((H:Q)^m) (mj Z a b)<=T^12*N^(m-i):=by
 let l(x y:Q)(S:x∈Z)(W:y∈Z):(H:Q)^i*|a*x-b*y|<=3*(H:Q)^3:=Lt (ll (js ..) P)<|by rw[aM,aM,Za,<-Mu,<-Mu];exact(aa (Yl A (h.norm x<|J S) P P)<|Yl (by linarith only[ll C (P:(0:Q)<=H^i),A]:_<=2*(H:Q)^2) (h.norm y<|J W) P P).tq G
 refine h.lC D eF ((w<|ja _<|ja _<|fb (Subset.refl _)<|ja _ XG).t<|h.f _ _ O) λx S y W=>?_;obtain⟨⟨u,v⟩,U,rfl⟩:=QJ S;obtain⟨⟨z,g⟩,c,rfl⟩:=QJ W;refine(ll (js ..) P).t ?_;rw[Za];let B:=QV c;exact(aa (l _ _ (ZE U)<|ZH U)<|l _ _ B.1 B.2).t<|YA (ll h.ea (P:(0:Q)<=H^3))<|JY (NH H:(0:Q)<=H) 3
end
def la.V(h:la X H T N m<|FE X)(hm:k+k<=m)(hk:T^30<=N^k)(hp:Px X H k r)(L:|r|<=2)(M:s=0\/s=1):∃t,Px X H k t/\(H:Q)^(m-(k+k))*|(r+s)/2-t|<=1:=by
 let⟨x,hx,y,hy,z,o,w,hw,hl,O⟩:=hp;let a:=2*(z-w);let d:=(r+s)/2;let U:|d|<=2:=E;have hb:1<=(H:Q)^k*|a|:=by unfold a;rw[aM,Yo (hN:(0:Q)<2)];linarith
 let⟨i,hi,hu,I⟩:=h.uT (by grind[h.norm z o,h.norm w hw,js z w]) hb;let hf:FE X a<|a*d:=⟨x,hx,y,hy,z,o,w,hw,rfl,QG⟩;let b:=a*d;let c:=hu;let ha':=I;let l:|b|<=2*|a|:=(by rw[aM,MO];exact uO U<|Xb _);let⟨p,hp,q,hq,u,S,v,W,G,A⟩:∃x∈X,∃y∈X,∃z∈X,∃w∈X,1<=(H:Q)^k*|z-w|/\(H:Q)^m*|a*(x-y)-b*(z-w)|<=1:=(by
  let j:=m-i;have hj:i+j=m:=by unfold j;omega
  let⟨Z,O,he,hc⟩:=ee X<|Bx<|(H:Q)^j;let f(z:Q×Q):=a*z.1-b*z.2;let g(z:Q×Q):=Bx ((H:Q)^m)<|f z;by_contra! hno;have A (S)(M:S⊆Z×ˢ Z)(hg:∀x∈S,∀y∈S,g x=g y):#S<=T^12*N^(j-k)*2:=by
   have hw (x)(o:x∈S):=QV<|M o;have U (x)(o:x∈S)(y)(G:y∈S):(H:Q)^m*|f x-f y|<=1:=cQ P<|hg _ o _ G;have I:#(i0 UP S)<=T^12*N^(j-k):=by
    have G:i0 UP S⊆X:=Yg.2 λ_ m=>O (hw _ m).2;have hm':=h.pair j F;rw[<-Fj<|he.mono<|Yg.2 λ_ m=>(hw _ m).2];refine h.lC (F:k<=j) F
     ((fc<|ja _<|ja _<|fb (Subset.refl _) G).t hm') ?_;intro u mu v mv;apply ZK mu;intro x o;apply ZK mv;intro y G;have W:=U x o y G;rw[show f x-f y=a*(x.1-y.1)-b*(x.2-y.2) by unfold f;ring] at W;have:=hno x.1 (O (hw _ o).1) y.1 (O (hw _ G).1) x.2 (O (hw _ o).2) y.2<|O (hw _ G).2;exact(Yf<|λe=>(this e).ng W).le.trans<|OW<|Yk h.ea
   refine D (cB UP (λ_ o=>QF _ o) ?_:#S<=#(i0 UP S)*2)<|Zj I;intro z _;rw[<-Fj<|λx o y G e=>Ix (he (hw x<|ZA o).1 (hw y<|ZA G).1 e)
    <|(ZB o).t (ZB G).s];refine Sk.nw (f:=QP) (K:=1) ?_ P;intro x o y G;have W:=U x (ZA o) y<|ZA G;rw[show f x-f y=a*(x.1-y.1) by dsimp only[f];rw[ZB o,ZB G];ring,aM,<-hj,Xw,KQ] at W;rw[qe];exact(Ze P c).t W
  have L:#Z*#Z<=T^12*N^j*(T^12*N^(j-k)*2):=by
   rw[<-Fa];exact D (cB g (λz O=>QF g O) λ_ _=>A _ YD λ_ o _ G=>(Qk o).2.t (Qk G).2.s)
   <|Zj<|by simpa only[span,mj,JG,OQ,g,f] using h.n hf (hi.t (F:k<=m)) ha' l O
  have hw:N^j<=T*#Z:=hc.s ▸ h.Wi j F;have:=h.cS;apply(show T^30>T^26*2 from by
   rw[(B:(30:R)=26+4),Xw];exact KJ ((B:2<10).te
   <|h.cS.t<|YW B) P).ng;apply YV (have:=h.pos;bP:0<N^j*N^(j-k));calc
   _<=_:=Zj hk
   _=N^j*N^j:=by rw[Xu,(by rw[<-Xw,Nat.add_sub_of_le F]:N^k*N^(j-k)=N^j)]
   _<=(T*#Z)*(T*#Z):=NB hw hw
   _=T^2*(#Z*#Z):=JR
   _<=_:=(XZ L).tq JR);let o:u-v≠0:=λe=>by rw[e,Gz,MZ] at G;norm_num at G
 let J:=u-v;let t:=(p-q)/J;refine⟨t,⟨p,hp,q,hq,u,S,v,W,G,(vM _ o).s⟩,?_⟩;rw[(show a*(p-q)-a*d*J=a*J*(t-d) by rw[show p-q=t*J from(vM _ o).s];ring),aM,aM,Zo t d] at A;exact D (Ze P<|OO hb G)<|D (Iq<|by change _=(H:Q)^m*(|a| *|u-v| *|d-t|);rw[show(H:Q)^m=(H:Q)^k*H^k*H^(m-(k+k)) by rw[<-Xw,<-Xw,Nat.add_sub_of_le hm]];ring) A
def la.d(h:la X H T N m<|FE X)(w:k+k<=m)u F U:=show∃V:F0 Q,(∀r∈V,Px X H k r/\|r|<=2)/\H^(m-(k+k))<=span ((H:Q)^m) V*8 by
 let L:=H^(m-(k+k));have C:0<L:=Qw h.hp _;have o:(1:Q)<=H:=Yk h.ea;have v:Px X H k 0:=⟨0,F,0,F,1,U,0,F,by simpa using OW (n:=k) o,ZS⟩;have A(i:R)(B:i∈fC L):∃r,(Px X H k r/\|r|<=2)/\|(i:Q)-L*r|<=3:=let⟨r,E,W,P⟩:=(by
  let t:=(H:Q)^(m-(k+k));have c:0<=t:=by unfold t;positivity
  by_contra! W;have p(j:R):∃y∈XI (0:Q) 1,∀r,Px X H k r->|r|<=2->3+j<t*|y-r|:=by induction j with
   |zero=>exact⟨↑i/↑L,⟨bP,(vO bP).2<|by exact_mod_cast(XM B).le⟩,by simpa only[Qz,dz]using W⟩
   |succ j ih=>
    let⟨y,o,l⟩:=ih;obtain⟨s,q,G⟩:∃s:Q,(s=0\/s=1)/\2*y-s∈XI (0:Q) 1:=by rcases o with⟨o,hy'⟩;rcases ka (2*y) 1 with e|e;exact⟨0,Or.inl rfl,by constructor<;>linarith⟩;exact⟨1,Or.inr rfl,by constructor<;>linarith⟩
    refine⟨_,G,?_⟩;intro r E hr';obtain⟨z,J,C⟩:=h.V w u E hr' q;have O:3+j<t*|y-z|:=by rcases OZ |z| 2 with e|e;exact l _ J e;refine Xt (l _ v hN)<|ll ?_ c;rw[zR,an o.1];rcases lt_abs.1 e with e|e;linarith[o.2,gB<|y-z];linarith[o.2,Yb<|y-z]
    change t*|(r+s)/2-z|<=1 at C;rw[KY];let K:=(r+s)/2-z;linarith only[ll (by have G:=kb ((2*y-s-r)/2) K;rwa[(JR:(2*y-s-r)/2+K=y-z),Zv,Yo (hN:(0:Q)<2)] at G:|y-z|<=|2*y-s-r|/2+|K|) c,C,O,NH j (α:=Q)]
  obtain⟨j,P⟩:=exists_nat_gt t;obtain⟨y,o,l⟩:=p j;have G:=l _ v hN;rw[zR,an o.1] at G;linarith[mB c o.2]:∃r,Px X H k r/\|r|<=2/\(H:Q)^(m-(k+k))*|(↑i/↑L)-r|<=3);⟨r,⟨E,W⟩,by rw[(by field_simp:(i:Q)-L*r=(L:Q)*(i/L-r)),aM,Yo (bP:(0:Q)<L)];simpa only[L,Ny] using P⟩;choose! f g using A;refine⟨i0 f<|fC L,Kg.2<|λi B=>(g i B).1,?_⟩;unfold span;rw[JG];change L<=_
 conv_lhs=>rw[<-Yc L]
 exact cB (Bx ((H:Q)^m)∘f) (λ_ G=>QF _ G) λz _=>Wr.sR (M:=7) λx G y D=>let⟨G,O⟩:=Qk G;let⟨D,S⟩:=Qk D;have A:(x:Q)<=y+7:=YY ((Xm (g x G).2).2) ((Xm (g y D).2).1)<|(ll (Yb _) (NH L:(0:Q)<=L)).t<|(uO (by unfold L;push_cast;exact wG o<|EY ..)<|Xb _).t<|cQ (x:=f x) (y:=f y) (bP:(0:Q)<=H^m)<|O.t S.s
 by exact_mod_cast A
end yR
namespace GF
variable{U V:N R0}{D:R->R}{d i j k m q r w B C H K L M Q T:R}
open Gk
structure QS(B T C M L:R)(D:R->R)(m d Q:R):Prop extends HU B T C M L D where
 mY:2<=m
 dP:64*L*(4*m)+100*C+100<=d
 EX:(100*C+64*L)*Q<=d
 TM:4*m*d<=M
 AJ:0<Q
 gr:T^d<=(D d)^Q
 Ur:∀i≤4*m,D (i*d)<=T^d*(D d)^i
namespace QS
variable(h:QS B T C M L D m d Q)
include h
def dj:0<d:=Zz h.dP
def o(c:i<=4*m):i*d<=M:=(v c).t h.TM
def np:0<D d:=by simpa using h.dp<|h.o (have:=h.mY;F:1<=4*m)
def Vt:10<=T^d:=h.bg.t<|YW h.dj.ne'
def Vh(c:i<=4*m):64*L*i+100<=d:=Yz (NU (64*L) c) h.dP
lemma lower(c:i<=4*m):(D d)^i<=T^d*D (i*d):=(h.Y<|h.o c).t<|v<|NW h.Z<|Zz<|h.Vh c
def Wi(f:NC B T C (2*m*d) D U)(c:i<=m):(D d)^i<=(T^d)^3*span (((B^d:R):R0)^i) U:=by rw[Ny,<-wU (B:R0),MO d i];refine(h.Y<|h.o F).t<|(S<|f.2.2.2.1 (i*d)<|v F).t ?_;rw[<-Mu,<-Xw,<-wU];exact v<|NW h.Z<|Zz<|h.Vh (F:i<=4*m)
abbrev dn:=h.de h.dj<|by simpa using h.o (have:=h.mY;F:1<=4*m)
def cy(x:NC B T C (2*m*d) D U)(c:i<=m)s v u(g:T^(H*C)*T^(64*L)<=D (i*d))y:=let Q:=D<|2*m*d;(by let f:=x.2.2.2.2 (j*d) (i*d) H (K*d) v u (by rw[<-qm];exact Zj s) (let a:=T^(H*C);by have f:=h.o (F:2*m+i<=4*m);rw[qm]at f;apply YU<|A h.Z<|64*L;exact(G:T^(64*L)*(a*Q)=Q*(a*T^(64*L))).le.trans<|(S g).t<|h.sum f<|nA d F) V y;rw[<-qm,<-qm]at f;rw[Ny,<-wU (B:R0),MO d j];apply YU<|A h.np<|2*m;calc _<=_:=Zj<|h.lower F
 _=T^d*(span (RE B<|j*d) V*Q):=by unfold RE;ring
 _<=_:=ZY (ZU<|f.t<|ZU<|h.Ur _ F)<|ZU<|ZT<|ZU<|ZQ h.dn:span (((B^d:R):R0)^j) V<=(T^d)^2*T^(H*C)*((T^d)^3)^K*(D d)^j)
abbrev oW f(u:j<=m)(v:WN U V<|B^100):=let Z:=(D d)^j;let Q:=T^d;(by let s:=h.mY;let g:=h.dP;refine(h.cy f (F:1<=m) (F:j+2<=2*m) eF F (by rw[OM,<-Xw];apply(NK h.AJ.ne').1;rw[<-wU];exact(NW h.Z h.EX).t h.gr) v).t ?_;let o:=NW h.Z (F:100*C<=d);calc _<=Q^2*T^d*(Q^3)^2*Z:=XG
 _=Q^9*Z:=G
 _<=_:=by rw[<-wU Q 3];exact Zj<|NW (A h.Z _) ZS:_<=(Q^3)^4*Z)
def SA(f:NC B T C (2*m*d) D U):yR.la U (B^d) ((T^d)^3) (D d) m<|FE U:=by let s (x)(u:x∈U):|x|<=((B^d:R):R0):=(f.2.2.1 x u).t (by exact_mod_cast NW h.bp (Zz h.dP:6<=d));exact⟨h.Vt.t<|YW ZS,h.dn,(Yz h.base<|((YW h.dj.ne':B<=B^d))),h.np,s,λ_ o=>h.Wi f o,λi hi=>h.oW f hi<|Or.inr<|Or.inl rfl,λa b g=>h.oW f eF<|Or.inr E⟩
def Fx(o:k=Q*90)(u:q=Q*(k*C+2))(v:r=k*C+3*(q+k*C)+4)(s:k+k<=m)(z:q+k*C<=m):(B^d)^(m-(k+k))<=(T^d)^r*D (m*d):=by let⟨U,V,x,y,S⟩:∃U V,NC B T C (2*m*d) D U/\WN U V (B^(d*k))/\(B^d)^(m-(k+k))<=span (((B^d:R):R0)^m) V*8:=(let⟨U,t⟩:=h.Tq _<|h.o (F:2*m<=4*m);let⟨V,v,f⟩:=(h.SA t).d s (by rw[o,wU<|D d,<-wU];exact ZQ h.gr) t.1 t.2.1;⟨U,V,t,Or.inr<|Or.inr<|Or.inr ⟨B^d,k,(wU B d k).s.le,E⟩,f⟩);have f:=h.cy x (F:q<=m) (F:m+(q+k*C)<=2*m) ((Zz h.dP:100<=d).t<|NQ _<|Zz h.AJ) (Iq G) (by apply YU<|A h.Z d;exact ZY ((XZ<|XZ<|NW h.Z<|by have:=h.Vh (Zz h.mY:1<=4*m);omega:_<=T^d*(T^(d*k*C)*T^d)))<|(Lt (by rw[u,wU<|D d];exact ZQ h.gr)<|h.lower F:(T^d)^(k*C+2)<=_)) y;exact S.t<|(NB (f.t<|XZ<|h.lower F) (have:=h.Vt;XO:8<=T^d)).tq<|v.s▸JR
end QS
section
variable{s:R}
namespace QS
variable(h:QS B T C M L D m d Q)
include h
end QS
end
def Ue(hp:0<w)(n:0<L)(C:R):∃M≥32*L,∀{B T:R}{D:R->R},HU B T C M L D->T<=B^w->B<=T^8/\IT.DD B (T^100) M D:=by
 let⟨Q,o⟩:∃Q,Q=8^(64*L)*L:=xS;let⟨k,y⟩:∃k,k=Q*90:=xS;let⟨q,S⟩:∃q,q=Q*(k*C+2):=xS;let⟨r,W⟩:∃r,r=k*C+3*(q+k*C)+4:=xS;let⟨s,J⟩:∃s,s=k+k+w*r:=xS;let⟨m,z⟩:∃m,m=(2*s+w)*600:=xS;let⟨i,hi⟩:∃i,i=64*L*(4*m)+100*C+100+(100*C+64*L)*Q:=xS;let a:=i*Q;let K:=(4*m)^(3*(4*m)+2)*a;let M:=K+32*L;let O:2<=m:=F;let f:0<Q:=o.s▸bP;let g:0< i:=F;let p:i<=a:=NQ _ f;let v:K<=M:=VN ..;refine⟨M,qa ..,?_⟩;intro B T D h e;have x:a<=M:=(NI _ P).t v;obtain⟨d,E,l,N,hw⟩:=h.U (F:0<a) P (let b:=g;let c:=o;by
  have o:=h.Z;have g:=h.IE<|c▸(NI _ b).t x;rw[<-c]at g;rw[wU];exact Nw (by apply YU<|A o<|64*L*i;exact(G:T^(64*L*i)*T^i=(T^(64*L+1))^i).le.trans<|(Nw ((NW o<|Zz h.c).t g) i).t<|h.Y x) _) v;let u:QS B T C M L D m d Q:=⟨h,O,F,F,l,f,N,hw⟩;exact let b:=u;by
  have hw:r<=w*r:=NI _ hp;have o:=b.Fx y S W F F;have f:T^d<=(B^d)^w:=(Nw e d).tq G;have g:T^100<=(B^d)^w:=(NW b.Z<|Zz b.dP).t f;have N:=b.bp;have u:(B^d)^m<=(B^d)^s*D (m*d):=Lt (Iq<|by rw[<-Xw,Nat.add_sub_of_le F])<|Lt (XZ<|o.t<|Zj<|ZQ f)<|Iq<|by rw[J];ring
  refine⟨(have u:=b.mY;(NK b.dj.ne').1<|(NK (F:0< m-(k+k)).ne').1<|Lt o<|ZW<|ZY (XZ<|b.de (NX F b.dj)<|b.o F)<|(NW (A b.Z _) F:(T^d)^(r+3*m)<=(T^d)^(8*(m-(k+k))))),m*d,b.o F,(B^d)^(2*s+w),g.t<|NW (A N _) F,?_,?_⟩;rw[<-wU<|B^d,<-z,<-wU,MO d m];rw[(G:B^(m*d)=(B^d)^m)];exact(NB (Nw u 2) g).tq G
end GF
namespace DF
variable{P X Y:N O}{F:N Q}{D:N0->N0}{n T k J L R M B:N0}{G:O->O->Prop}
namespace DH
variable(h:UC.UR X P F G D n B M T)
include h
def i(z:1000<=B)(j:T^10<=D 1)(hi:8^k<=2*M):T^(k+10)<=D (8^k):=by let O:=h.Z;induction k with
 |zero=>simpa|succ k ih=>rw[Uw 8 k]at hi⊢;let g:=ih XO;let w:=(by
  exact lb.eX h.xp h.UN (Zz h.bg) z bP (λx W=>(v XO).t<|h.bA x W) (λY V j=>h.cJ (8^k) XO 2 Y V<|j) (h.LU _ hi)<|h.dp hi);apply(NK (XD:3≠0)).1;apply YU<|A O 6;exact Lt (Iq<|by rw[Xw T 6,wU])<|Lt (NW O XO)<|Lt (Iq<|wU ..)<|(Nw g 4).t w
def Xe(p:88<=2*M)(q:2*J+24*k+24<=2*M)(f:T<=R)(H:D 0<=T)(a:T^47*D 64^16<=R)(b:D 88<=R)(O:D (2*M)<=R^(2^k))(r:(R^(2^k))^1000<=n):Gk.ab X G D B J<|R^4:=by have e:=f.t<|NS (XD:4≠0) R;have:=h.TM;have W:=h.bg;have s:=h.Z.te f;let Z:=R^(2^k);have u:T<=Z:=f.t<|YW bP;have C:=NS (bP:2^k≠0) R;refine⟨⟨W.t e,(XO:2*J+1<=T).t e,h.base,h.UN,h.Lu,h.pos,λ_ _ l o=>h.mono _ _ l XO,?_,?_,?_,h.bA,?_⟩,H.t e,?_⟩;intro j d;have g:=(h.mono j (2*M) XO eF).t O;apply YU h.Z;exact ZY ((XG:_<=Z*((Z^4)^2*Z^2)))<|(NW (A s _) (XD:11<=1000)).t<|r.t h.yp;exact λj d=>(h.tc j XO).t<|v e;exact λj d c Y y g=>(h.cJ j XO c Y y g).t<|v<|v e;exact λj d=>(h.LU j XO).t<|v e;exact λi w=>let m:=XO;let t:=p;let x:=O;by by_cases z:64<=i;by_contra! O;exact(qw (ON XO bP) (XD:1<4)).ng<|(NQ _<|h.dp (XO:i+24*k<=2*M)).t<|((h.c a z (O.le.trans<|h.mono _ (i+24) XO XO) XO).t<|(h.mono _ _ XO eF).t x).tq JR;exact(h.mono (i+1) 88 XO XO).t<|b.t<|(YW XD).t<|NQ _<|h.dp (XO:i<=2*M)
end DH
def LV J:∃M k z:N0,88<=2*M/\2*J+24*k+24<=2*M/\4*M<=2^z/\10000*Qu z<=2^k:=by let k:=16*((J+20)+1)+16;refine⟨(J+24*k+100),k,(J+20),XO,XO,by grind[Yw],?_⟩;unfold k Qu gG;rw[Xw _ _ 16];omega
namespace KC
variable(h:KC P X Y F n L B)
include h
end KC
end DF
end Cr
namespace Dv
end Dv
namespace Cr
namespace Wr
open Wt hiding PC
variable{C w:R}
lemma gK(O:0<C)(w:N0):∀ᶠ n in QT,∀P D,Dt P D n C->Kl.Rw P w->∀p q T:N0,0<p->q<=p^2->lg n<=T->(Rd p T)^1300<=n^99->YS P n T q->RM P n T q:=by
 let⟨B,J⟩:=Kl.SY O w;filter_upwards[Sg.z C 100,lT.e<|Fy<|B+C+1024]with n u L;intro P D j l p q T g y A G S;let⟨E,V,W⟩:=u P D j;let f:1024<=T:=XO;let⟨z,F,K,v,m⟩:(Rd p T)^13<=n/\T^331*E*p^13<=n/\T^5<n/\q*T^100<=n/\q^2<=n:=(by
   let r:=Rd p T;have h:0<T:=F;have B:0<r:=by unfold r Rd;positivity
   have f:r^13<=n:=by apply(NK (XD:100≠0)).1;rw[<-wU];exact G.t<|NW (Nf<|λe=>by rw[e,zero_pow ZS]at G;exact(Qw B 1300).ng G) XD
   have b:T^331*E*p^13<=n:=by calc _=T^331*p^13*E:=JR
    _<=T^663*p^13*E:=by gcongr;decide
    _=r^13*E:=by unfold r Rd;ring
    _<=_:=by apply(NK (XD:100≠0)).1;rw[uw,<-wU];exact(NB G V).tq JR
   refine⟨f,b,Xt (qw F F)<|(NI _ bP).t<|(Iq (by unfold r Rd;ring:p^13*T^663=_)).t f,?_,?_⟩;calc _<=p^13*T^663:=NB (y.t<|NW g XD)<|NW h XD
    _=r^13:=by unfold r Rd;ring
    _<=_:=f;exact(Nw y 2).t<|(wU p 2 2).ge.t<|(NW g F).t<|(ZQ<|NQ _ bP).t f);let R:B<=Rd p T:=(XO:B<=T).t<|(YW (XD:51≠0)).t<|NI _ g;let x:SU P D n C p q T E:=⟨j,f,A,XO,K,y,v,F,((NB ((XD:2*8134944<=1024^3).t<|ZQ f) A).tq (Ww T 3).s),λH h=>let⟨a,b,c,d⟩:=J n _ H R z G h P D j l;W _ _ a b c h d⟩;let e:=x;let⟨X,O,j,W,s,M,J,V,B,G⟩:=S.x;let o:=e.bg;let l:=Xt bP J;let t:=lg n;let I:=O;let⟨Y,S,L,r,A⟩:∃Y⊆X,T^3*#X<=T^3*#Y+t*n/\Pc Y (min (2^t*s)<|q^2) (T^4) n/\AE Y (min (2^t*s)<|q^2) q T n:=(by induction t with
  |zero=>simp[wZ,OM,kq V];exact⟨X,Subset.rfl,XO,It j o B G,(λk o _ z=>ZW<|Lt (Tf j B z)<|ZY ((by gcongr;omega:_<=(3*s)^2*M))<|NB ((XO:9<=T).t<|NS (XO:300≠0) T) G)⟩
  |succ t l=>
   let⟨Y,y,r,b,O⟩:=l;let d:=min (2^t*s)<|q^2;let⟨Z,G,V,g,o⟩:=e.sf (le_min (J.t<|NI _ bP)<|J.t V) (zh ..) m (y.t I) (λ_ S=>j _<|y S) b O;let f:min (2^(t+1)*s) (q^2)<=2*d:=by unfold d;rw[Uw,Mu];omega
   exact⟨Z,G.t y,by rw[qm,OM];omega,λk x=>g k<|Xt x f,λk x=>o k<|x.t f⟩);rw[min_eq_right (m.t<|(NV (XD:1<2) n).le.trans<|NQ _ l:q^2<=2^(lg n)*s)] at r A;let x:dk Y:=λ_ e=>j _<|S e;refine⟨Y,(S.t O),x,?_,λk K=>A k<|K.t<|YW (XD:2≠0),HA x ((fc<|S.t O).tq e.b.iE) o e.e r (l.te V) m⟩;apply YU<|Qw (XO:0<T) 2;exact YY (NU (T^2) W) L<|nA n<|(NB (XO:2<=T) e.e).tq (sq T).s
end Wr
namespace Gr
variable{C w:R}
open Lb
lemma dK(c:0<C)w:∀ᶠ n in QT,∀P D,Dt P D n C->Kl.Rw P w->BF P n (10^10*lg n):=by
 let⟨K,V⟩:=Kl.SY c w;filter_upwards[Sg.z C 2,Fy<|K^16]with n j J;intro P D p W s R T X d q;let r:=max K s;have y:r^16<=n:=by rcases xH K s with h|h<;>simp only[r,h]<;>assumption
 have Q:s<=r:=xr ..;have l:0<r:=R.te Q;have o:s<=n:=(YW L).t T;let⟨k,_,a,b⟩:=Br.bG R o;let H:=4*k;have f:2*n<=s*H:=E;have O:s*H<=4*n:=E;have g:n<=r^2*H:=(F:n<=2*n).t<|f.t<|v<|Q.t<|YW B;let⟨u,N,z,t⟩:=V n _ _ (xf K s) ((NW l F).t y) ((NW l F).t<|(wU r 16 99).le.trans<|ZQ y) g _ _ p W;let⟨x,e,Y⟩:=j _ _ p;have i:s^3*x*r^5<=n:=by apply(NK (B:2≠0)).1;calc _<=(r^3*x*r^5)^2:=XG
   _=x^2*r^16:=G
   _<=_:=by rw[sq n];exact NB e y
 have Z:s^3*#X<=4*n^3:=by rw[Uw,Mu];exact(NB o q).tq G
 calc _<=(32*Sg.U n+5)*n^3:=ZW<|ZY (S<|NZ (Y H r u N z g t X d<|by apply YU<|A R 2;rw[<-uw];exact jN) _)<|(XG:2*Sg.U n*(s^2*#X)*(s*H)+(s^3*x*r^5)*n^2+s^3*#X<=2*Sg.U n*(4*n^2)*(4*n)+n*n^2+4*n^3)
  _<=_:=v<|by unfold Sg.U lg;omega
end Gr
namespace Af
open Fl
open Wt hiding PC
variable{ι:Type*}{I:N ι}{P X Z:N O}{D E:N Q}{x y:O}{s:Q}{k n m K r q i j C T:R}{c:R×R}{f:MC}{G:N MC}{t:Qd}
open Mo
variable{τ:TR}{L₁:N<|R×R}{w:R}
open Vl Bl
def bT K(c:R×R):=(c.1,c.2/K)
def ba q K c:={d∈(mS q)|bT K d=bT K c}
def zn X q K c:=b0 (ba q K c)<|pQ X q
def sZ:zn X q K c⊆X:=λx h=>let⟨_,_,a⟩:=Xj h;pS a
lemma wt(O:0<K):#(ba q K c)<=K:=(Fo (λd=>d.2%K) (λ_ _=>XQ<|Nat.mod_lt _ O) λa o b B p=>let⟨h,l⟩:=Prod.mk.inj<|(W o).2.t (W B).2.s;by grind[Xv,Ix]).t (Yc K).le
lemma Ek(O:0<K)(p:y∈zn X q K c):|(q:Q)*Fl.hH (Fl.sv q c.1) y-c.2|<=2*K:=by
 let⟨d,H,p⟩:=Xj p;let h:=Prod.mk.inj (W H).2;let o:=ZB p;unfold tB at o;rw[h.1]at o;let B:=Xv d.2 K;rw[h.2]at B;let z:=Xv c.2 K;let R:=Nat.mod_lt c.2 O;let l:=Nat.mod_lt d.2 O;let J:(c.2:Q)+1<=d.2+K:=by exact_mod_cast F
 let a:(d.2:Q)+1<=c.2+K:=by exact_mod_cast F
 exact QG
def mj X q K c:=tI (pQ X q c)×ˢ zn X q K c
def Ct X q T K c:={t∈(mj X q K c)|T^531<#(fx X t)}
def ui:mj X q K c⊆qd X:=fb (Tm pS) sZ
def wX(V:0<K)(h:Rg X E T n q j)Y(hp:#P=n)R O H(u:r<=T):=show T^12*q^2*(∑c∈mS q,#(Ct X q T K c))<=K*n^4 by let l(c):#(Ct X q T K c)*(T^50*n)<=∑t∈mj X q K c,#(dm X E t):=Lt (lower (Ct X q T K c) (λt=>#(dm X E t)) λt p=>og λU=>(W p).2.ng<|Mo.bound h.bg Y hp R O H u (ui (W p).1) U.le)<|Xf YD;let p:=ft (s:=mS q) λc _=>l c;rw[<-Zl]at p;have:=h.bg;have:0<n:=F;let l:=h.b<|λ_ m=>gD m;let Q:=(NU (q^2) p).t<|S<|ft λc _=>(by
 let M:=mj X q K c;have v(t)(B:t∈M):dm X E t⊆lf X E:=λ_ m=>Xk ⟨t,ui B,m⟩;have H(y):WG M (dm X E) y<=(Fl.Z (nG X E y) q c)^3*(∑d∈ba q K c,Fl.Z (nG X E y) q d):=by refine(fc (t:=mj (nG X E y) q K c)<|λz O=>let⟨O,A⟩:=W O;let⟨h,l⟩:=QV O;let⟨o,p⟩:=QV (W A).2;let⟨d,L,O⟩:=Xj l;Xa ⟨let⟨h,l⟩:=QV h;let⟨o,p⟩:=QV o;let⟨a,b,e⟩:=XJ h;Xa ⟨XK ⟨QH ⟨(XJ o).1,(W a).2⟩,QH ⟨(XJ o).2.1,(W b).2⟩,e⟩,QH ⟨p,(W l).2⟩⟩,Xk ⟨d,L,QH ⟨p,(W O).2⟩⟩⟩).t ?_;rw[mj,Fa];exact NB (TI _)<|UL
 have J:=ft (s:=lf X E) λy _=>H y;rw[Sw.oa] at J;exact Lt (Iq<|nN rfl λt B=>by rw[Uq.2<|v _ B]) J:_<=∑y∈lf X E,(Fl.Z (nG X E y) q c)^3*(∑d∈ba q K c,Fl.Z (nG X E y) q d));rw[YF] at Q;let o:=ft (s:=lf X E) λy _=>(let f:=Fl.Z (nG X E y) q;(let g (c:N0×N0)(d:N0×N0):=if bT K d=bT K c then(f c)^4 else 0;let O (c:N0×N0):(∑d∈mS q,g c d)<=K*(f c)^4:=by unfold g;rw[<-kF,Fq,uQ];exact Zj<|wt V
  let H (c:N0×N0):(f c)^3*(∑d∈ba q K c,f d)<=(∑d∈mS q,g c d)+(∑d∈mS q,g d c):=by rw[VF,<-sS];apply Lt _<|Xf<|show ba q K c⊆mS q from YD;apply ft;intro d p;let o:=ZB p;unfold g;rw[iZ o,iZ o.s];rcases ka (f d)<|f c with h|h;exact(S h).t (by rw[Ww _ 3];omega);exact(Zj<|ZQ h).t<|by rw[Ww (f d) 3];omega
  (ft λc _=>H c).t<|by rw[sS,YF (f:=λc d=>g d c)];let l:=ft (s:=mS q) λc _=>O c;rw[<-VF] at l;exact QG:(∑c∈mS q,(f c)^3*_)<=2*K*∑c∈mS q,(f c)^4));rw[<-VF] at o;apply YU (bP:0<T^38*n);linarith only[(Q.t<|S o),NU (2*K) l,nA (K*n^5) ((Zj F).tq (Uw ..).s:2*T^37<=T^38)]
def SQ X n T q K:=T^100*q^2*(∑c∈mS q,#(Ct X q (T^500) K c))<=K*n^4
def Jp(g:0<K)(h:BJ P X D n C T q j)(hw:T^40<=q)(J:Cw P (T^500) n):∃Y⊆X,∃E⊆D,Sc Y E n T q/\SQ Y n T q K:=let E:=Gc D n T q j;have o:E⊆D:=YD;let⟨Y,l,A⟩:=Ku h.Np h.bg h.z<|(v<|NW h.pos F).t h.f;have O:=h.pos;⟨Y,l,E,o,⟨h.bg,h.e,h.fT,hw,λp m=>h.UN _<|l m,(fc l).t h.u,A.mY,λd R c=>(S<|fc<|UF _ l).t<|h.i _ R c,(fc o).t h.cy,cI<|Yr ..,(S<|fc<|UF _<|fb l l).t h.f,h.hH,λu H Q=>Mo.fw (Gx (h.p l) H Q) Q h.b.iE (λr a W o V=>(J r a W o V).t XG) (l.t h.sub) A<|(NW O F).t H⟩,have U:=wX g (Gx (h.p l) eF h.hH) h.hH h.b.iE J (l.t h.sub) A<|NW O B;Lt (v<|v<|(NW O F).t<|YW B) U⟩
def PM(o:0<K)(R:Dt P D n C)z J(O:C<=T)Q(W:q=2^j)g hw B(l:2<=k)h V:=(let⟨X,p⟩:=base R z J O Q W g B l h;let⟨Y,u,H⟩:=Jp o p hw V;⟨Y,u.t p.sub,H⟩:∃X⊆P,∃E⊆D,Sc X E n T q/\SQ X n T q K)
lemma lC(o:∀c∈L₁,tB q c x)(h:∀c∈L₁,c.1=w):#L₁<=3:=by let H:Ij UP _:=λ_ p _ r=>Ix<|(h _ p).t (h _ r).s;rw[<-Fj H];refine Wr.sR λi H j O=>?_;apply ZK H;intro c m;apply ZK O;intro d l;let B:=Xm<|o c m;let R:=Xm<|o d l;rw[h _ m]at B;rw[h _ l]at R;exact_mod_cast(XL:(c.2:Q)<=d.2+2)
def SR o l(p:tB q c x)(O:y∈zn X q K c):=show|aO q c x-aO q c y|<=3*(K:Q)by let h:=(js ..).t<|aa p<|Ek l O;rw[Yh,<-lh,<-lh,Ul o,Ul o,Qq]at h;linarith[h,(Qh l:(1:Q)<=K)]
section
variable(h:Sc X E n T q)(z:0<K)(hw:K*T^40<=q)
include h z hw
abbrev Sr(p:c∈mS q)J(W:y∈zn X q K c)(l:Bl.fR T ‖x-y‖):=let V:=x.re-y.re;show 1<=4*(T:Q)^20*|V|by
 let o:0<(q:Q):=by exact_mod_cast qs h
 apply Zf _ o;linarith only[show(6:Q)*K*T^20<=q by exact_mod_cast(by rw[MO 6,Mu];exact(NU K<|(v<|ma h).t<|(Uw T 20).ge.t<|up h).t hw),ll (by
  let H:=XM<|ZE p;let h:=Jx<|x-y;rw[Kx,Nx]at h;let p:(q:Q)*|x.im-y.im|<=3*K+q*|V|:=by
   conv_lhs=>lhs;rw[<-an<|NH (α:=Q) q]
   rw[<-aM,show(q:Q)*(x.im-y.im)=aO q c x-aO q c y-c.1*V by unfold aO;ring];refine(js ..).t<|aa (SR F z J W) ?_;rw[aM,an<|NH _];exact XG
  exact YA p<|ll h<|NH q:(q:Q)*‖x-y‖<=3*K+2*q*|V|) (bP:0<=(T:Q)^20),ll l o.le]
end
def gP X(E:N Q)q T K c:={z∈{z∈(pQ X q c×ˢ zn X q K c)|LK z∉E}|Bl.fR T<|LK z}
section
variable(h:Sc X E n T q)(g:0<K)(hw:K*T^40<=q)
include h g hw
def ny:T^162*(∑c∈mS q,#(gP X E q T K c))<=K*n^2:=by let F:={z∈(LO X E)|Bl.fR T<|LK z};let p(c:R×R)(z:PC):=tB q c z.1/\z.2∈zn X q K c;let O(c):gP X E q T K c⊆l (p c) F:=λz N=>let⟨N,J⟩:=W N;let⟨o,B⟩:=QV<|ZA N;QH ⟨QH ⟨QH ⟨ZL (pS o)<|sZ B,(W N).2⟩,J⟩,ZB o,B⟩;let Q(z)(N:z∈F):#{c∈(mS q)|p c z}<=K*T^21:=(let a:={c∈mS q|p c z};let b:∀c∈a,tB q c z.1:=QG;let e:∀c∈a,z.2∈zn X q K c:=(λ_ m=>(ZB m).2);let f:=ZB N;by
 have H:#(i0 QP a)<=24*K*T^20+1:=by refine Wr.sR λi M j L=>?_;apply ZK M;intro c m;apply ZK L;intro d N;exact Qh (by grind[Yb<|(c.1:R0)-d.1,ll (by rw[<-aM,show((c.1:R0)-d.1)*(z.1.re-z.2.re)=(aO q c z.1-aO q c z.2)-(aO q d z.1-aO q d z.2)by unfold aO;ring];exact(js ..).t<|(aa (SR (qs h) g (b _ m)<|e _ m)<|SR (qs h) g (b _ N)<|e _ N).tq JR:|(c.1:R0)-d.1| *|z.1.re-z.2.re|<=6*K) (bP:0<=(T:R0)^20),ll (Sr h g hw (YD m) (b _ m) (e _ m) f)<|Xb<|(c.1:R0)-d.1]:(c.1:R0)<=d.1+24*K*(T:R0)^20)
 have p:=cB QP (λ_ m=>QF _ m)<|λw _=>lC (λc m=>b c (W m).1)<|λ_ m=>(W m).2;have V:75*(K*T^20)<=K*T^21:=(v<|ma h).tq JR;linarith[NX g<|A (pos h) 20]);refine(S<|ft λc _=>fc<|O c).t ?_;rw[SW _ _ p];exact(S<|(Ur _ _ Q).t<|v YE).t<|(Iq JR).t<|NU K h.LO
def cZ X E n T q:=aK X E n T q ∅
def sa X E n T q K:={c∈(cZ X E n T q)|T^13*q*#(zn X q K c)<K*n}
lemma oc:T^7*#(sa X E n T q K)<=q^2:=by
 let I:=sa X E n T q K;let H:I⊆mS q:=λ_ m=>ZA (Xr (W m).1).1;let O:T^8*#I<=#(i0 (bT K)<|mS q)*K:=by refine Wr.ch (bT K) (λ_ m=>QF _<|H m) λz _=>?_;let U:={c∈I|bT K c=z};change T^8*#U<=K;rcases U.eN with l|⟨c,p⟩;simp[l];let a:∀d∈U,bT K d=bT K c:=λd o=>(ZB o).t (ZB p).s;let F:=zn X q K c;let J:(∑d∈U,#(pQ X q d))<=#F*3:=(by let O(d)(l:d∈U):pQ X q d⊆f0 (tB q d) F:=λx p=>QH ⟨Xk ⟨d,QH ⟨(show U⊆mS q from YD.t H) l,a d l⟩,p⟩,(W p).2⟩;refine(ft λd l=>fc<|O d l).t ?_;rw[SW _ _<|tB q];apply Ur;exact λx _=>lC (w:=c.1) (λd l=>(W l).2)<|λd l=>(Prod.mk.inj<|a d (W l).1).1);have L:=lower U _<|λd o=>(W (Xr (W (W o).1).1).1).2.1;rw[<-VF]at L;apply YV<|Np h;linarith only[NU (T^8)<|L.t<|S J,nA (q*#F) ((v<|ma h).tq (Uw ..).s:3*T^12<=T^13),ZB (W p).1]
 rw[MO _ K] at O;apply YU (B:0<65);exact(Iq (Mu ..).s).t<|(v<|(v<|ma h).tq (Uw ..).s).t<|O.t<|let b:=g;have l:=NU K<|fc (by intro x L;obtain⟨d,o,rfl⟩:=QJ L;exact Xa ⟨(QV o).1,XQ<|ZN<|Nat.div_le_div_right (XM (QV o).2).le⟩:i0 (bT K) (mS q)⊆_);by rw[Fa,Yc,Yc] at l;exact YY l (NU q<|Uv (64*q) K)<|NU q<|(NQ _<|A (pos h) 40).t hw
end
def o X E n T q K c:=K*n<=T^13*q*#(zn X q K c)/\T^80*q^2*#(gP X E q T K c)<=K*n^2/\T^70*q^4*#(Ct X q (T^500) K c)<=K*n^4
def Go X E n T q K:=l (o X E n T q K)<|cZ X E n T q
abbrev Ai(h:c∈Go X E n T q K):=W<|ZV (W h).1
def nF(h:Sc X E n T q)(o:0<K)W(J:SQ X n T q K):=by
 let R:=cZ X E n T q;let F:=sa X E n T q K;let U:={c∈(mS q)|K*n^2<T^80*q^2*#(gP X E q T K c)};let V:={c∈(mS q)|K*n^4<T^70*q^4*#(Ct X q (T^500) K c)};let I:=Go X E n T q K;have a:=Np h;have z:T^10*#U<=q^2:=ec _ bP<|(Iq (JR:_=q^2*(T^90*∑c∈mS q,#(gP X E q T K c)))).t<|S<|(v<|up h).t<|ny h o W;have g:T^10*#V<=q^2:=ec _ bP<|(Iq (JR:_=q^2*(T^80*q^2*∑c∈mS q,#(Ct X q (T^500) K c)))).t<|S<|(v<|v<|up h).t J;have Y:R⊆I∪F∪U∪V:=by intro c l;simp only[ZF,I,F,U,V,Go,sa,FN,((Qk (Xr l).1).1),IV];by_contra B;push Not at B;exact B.1.1.1 l ⟨B.1.1.2 l,B.1.2,B.2⟩
 have u:q^2<=T^5*#R:=(by
  let f c:=#(pQ X q c);let M:=mS q;let R:=aK X E n T q<|∅;let I:={c∈M|n<=T^4*q*f c};have O:T^2*q^2<=T^6*#I+64*q^2:=by
   have K:T^4*q*(∑c∈M\I,f c)<=64*q^2*n:=by rw[VF];exact(Ur _ _ λc o=>let⟨o,p⟩:=Xr o;QG).t<|v<|(fc Yd).t<|by simp[M,mS];exact Iq JR
   apply YV<|Np h;have B:=oa h;rw[<-(HZ YD:(∑c∈M\I,f c)+∑c∈I,f c=∑c∈M,f c)] at B;linarith[show T^4*q*(∑c∈I,f c)<=#I*(T^6*n) by rw[VF];apply Ur;intro c o;rw[Mu];exact(S<|uP h<|ZA o).tq JR,K,NU (T^2*q) B]
  change q^2<=T^5*#R;by_contra! l;have Q:=h.bg;linarith[O,NU T<|show T^5*#I<=2*q^2 by exact YY (NU (T^5)<|GB (s:=I) (t:=R)) (((v<|up h).t<|Iv h L:T^5*#(I \ R)<=q^2)) l,nA (q^2) (jN:2*T+65<=T^2),A (qs h) 2]);have H:T^7*#U<=q^2:=(v<|up h).t z;have Q:T^7*#V<=q^2:=(v<|up h).t g;have B:2*T^5<=T^6:=(v<|ma h).tq JR;change q^2<=T^6*#I;linarith only[u,oc h o W,H,Q,NU (T^5)<|by exact(fc Y).t<|YG.t<|NZ (YG.t<|NZ YG _) _,nA #I B,nA (#F+#U+#V) ((v<|ma h).t<|(Uw T 5).ge.t<|up h:6*T^5<=T^7)]
def Lg(Z:N O)(E:N Q)T x:={y∈Z|‖x-y‖∉E/\Bl.fR T ‖x-y‖}
def bk(f:O->R)(o:0< m)(p:64*(∑x∈X,f x)<=#X*m):4*#(l (λx=>m<16*f x) X)<=#X:=by let V:={x∈X|m<16*f x};let h:=lower V _<|λx J=>(ZB J).le;rw[<-VF]at h;apply YV o;change 4*#V*m<=#X*m;linarith[h.t<|S<|Xf<|YD,p]
lemma gA(o:0<K)(p:0<q)(O:x∈zn X q K c)(h:tB q c y):(q:Q)*|La q c x-La q c y|<=3*K:=let l:0<‖RV q c‖:=(XB:0<(q:Q)).te<|rB ..;(uO (rB q c) bP).t<|by rw[(by unfold La sP;rw[<-Kx,<-Zb,DQ,Complex.div_ofReal_im];congr 1;simp[XC,Kx,Nx,RV,aO];ring:La q c x-La q c y=(aO q c x-aO q c y)/‖RV q c‖),Zv,Yo l,vC _ l.ne',Zo];exact SR p o h O
def oG(O:0<K)(h:‖x‖<=8)(H:‖y‖<=8)(o:(q:Q)*|x.im|<=2)(p:(q:Q)*|y.im|<=3*K):(q:Q)*|cx x y|<=40*K:=(ll (js ..) bP).t<|by rw[aM,aM];linarith[(Yl ((Hx x).t h) p bP hN),(Yl ((Hx y).t H) o bP hN),(by exact_mod_cast O:(1:Q)<=K)]
def pa(q K:R)(c:R×R)(x:O):ℤ:=⌊((q/K:R):Q)^2*lN q c x⌋
section
variable(h:Sc X E n T q)
include h
def bw K s:#(tk (q/K) T s)<=T^64:=by
 let l:#(g (q/K) T s)<=2*T^63+1:=by rw[g,IQ,Int.toNat_le];push_cast;omega
 let o:6*T^63<=T^64:=(v<|ma h).tq JR;have:=A (pos h) 63;exact YG.t<|(NJ l<|Xd.trans l).t F
abbrev bW B Y i:=let Z:=rD (dP E T) (tk (q/K) T) i;show q^2*#Z<=T^565*K^2*n by
 let L:=Z;have U:#(i0 (iX<|q^2) L)<=12*T^63*K^2+1:=by
  refine Wr.sR λu N v O=>?_;apply ZK N;intro x g;apply ZK O;intro y V;have N:=(ck ..).1 (W g).2;have O:=(ck ..).1 (W V).2;let p:R:=q/K;have hp:0<p:=jv Y B;have J:(p:Q)^2*(x-y)<=3*(T:Q)^63:=by
   have l:(iX (p^2) x:Q)<=iX (p^2) y+2*(T:Q)^63:=by exact_mod_cast(Qh (F:(iX ((q/K)^2) x:ℤ)<=iX ((q/K)^2) y+2*(T:ℤ)^63))
   have hy':=(oI<|ZA V).le;have O:=QN (bP:0<=((p^2:R):Q)*y);have M:=Nz<|((p^2:R):Q)*x;unfold iX at l;rw[Ny]at l O M;linarith only[O,M,l,(by exact_mod_cast A (pos h) 63:(1:Q)<=(T:Q)^63)]
  apply Wr.Ff<|have:=oI (W g).1;bP;push_cast;rcases ka x y with o|o;exact(sub_nonpos.2<|ll o<|qg _).t bP;exact YA (uO (by exact_mod_cast Nw ((qv _ B).le.trans<|(NU K<|by change p+1<=2*p;omega).tq JR) 2:(q:Q)^2<=(2*(p:Q)*K)^2)<|XY o)<|uO J<|qg (K:Q)
 have H (u)(_:u∈i0 (iX<|q^2) L):q^2*#{z∈L|iX (q^2) z=u}<=T^500*n:=(S<|fc<|UF _<|show L⊆E from YD.t YD).t<|h.qt u;have a:=Ur _ _ H;rw[<-VF,fF,Yi<|λz J=>QF _ J] at a;exact a.t<|(Zj<|U.t (by exact YA (nA (K^2) ((Zj<|ma h).t<|(Uw _ _).ge.t<|up h:13*T^63<=T^65))<|NX (A (pos h) 63)<|A B 2:_<=T^65*K^2)).tq JR
end
abbrev gs X E T q K c:=vT X (pQ X q c) (dP E T) (tk (q/K) T)<|pa q K c
def qI X E n T q K c:=T^30*Bl.fe T*q^3*th (pQ X q c) (cb X) (dP E T) (tk (q/K) T) (pa q K c)<=K*n^4
def Ed X E T q K c t:={x∈(fK (zn X q K c) (dP E T) t)|#(fx X (t,x))<=(T^500)^531}
def pK X E n T q K c:={t∈(dS (pQ X q c)<|dP E T)|K*n<=T^14*q*#(Ed X E T q K c t)/\Bl.fe T*#(gs X E T q K c t)<=K*n}
abbrev pk(m:τ∈pK X E n T q K c):=Sb<|ZA m
def pG(m:τ∈pK X E n T q K c):Bl.fR T ‖τ.1.1-τ.1.2‖:=ZB (W (QV (W (W m).1).1).1).2
def wT X T q K c t:={x∈(zn X q K c)|(T^500)^531<#(fx X (t,x))}
def SY(h:Sc X E n T q)(R:0<K)(Q:c∈Go X E n T q K)(W:qI X E n T q K c):n^3<=T^20*q^3*#(pK X E n T q K c):=by
 let hk:=R;let b:=Q;let N:=zn X q K c;obtain⟨Y,g,hu,v,p⟩:∃Y⊆pQ X q c,n<=T^6*q*#Y/\AF Y (dP E T)/\∀x∈Y,8*#(mI N (dP E T) x)<=#N:=(by
  obtain⟨O,p⟩:=Ai b;obtain⟨R,F,_⟩:=ZB b;let Z:=N;let A:=pQ X q c;let U:={x∈A|#A<16*#(mI A (dP E T) x)};let V:={x∈A|#Z<16*#(Lg Z E T x)};have e:0<#A:=NY<|(Np h).te p.1;have hb:0<#Z:=NY<|(NX hk<|Np h).te R;have hu:4*#U<=#A:=bk _ e<|by rw[Mn,<-sq];exact(Zj<|(Bl.ma h).t<|YW XD).t<|Eh h O p
  have v:4*#V<=#A:=by
    apply bk _ hb;have H:(∑x∈A,#(Lg Z E T x))=#(gP X E q T K c):=by rw[gP,filter_filter,FW,Zc];simp only[Lg,A,Z,FW,LK];apply nN rfl;intro x _;apply nN rfl;intro y _;by_cases h:‖x-y‖∉E/\Bl.fR T ‖x-y‖<;>simp only[h,↓RU]
    rw[H];apply YU<|NX (Qw (pos h) 17)<|Qw (qs h) 2;have Q:64*T^17<=T^80:=(Zj<|ma h).t
     <|(Uw T 17).ge.t<|up h;change T^17*q^2*(64*#(gP X E q T K c))<=T^17*q^2*(#(pQ X q c)*#N);exact YY (nA (q^2*#(gP X E q T K c)) Q) F<|NB p.1 R
  let Y:=A \ (U∪V);have g:#A<=2*#Y:=by have:=GB (s:=A) (t:=U∪V);unfold Y;have:=cu U V;omega
  refine⟨Y,Yd,p.1.t<|(XZ g).t ?_,?_,?_⟩
  ·have o:2*T^4<=T^6:=(Zj<|ma h).t
     <|(Uw T 4).ge.t<|up h;exact Yk<|nA (q*#Y) o
  ·intro x l;obtain⟨l,o⟩:=Xr l;have J:=og λh=>o<|Vf _<|ZD l h;have H:mI Y (dP E T) x⊆mI A (dP E T) x:=UF _ Yd;exact YY (fc H) J g
  intro x l;obtain⟨l,o⟩:=Xr l;exact let a:=og λh=>o<|FR _<|ZD l h;by
   let V:=b0 (ba q K c)<|λd=>nR X q T d x;let p:mI N (dP E T) x⊆Lg N E T x∪V:=by intro y l;obtain⟨l,o⟩:=Qk l;by_cases B:Bl.fR T ‖y-x‖;refine Vf _<|ZD l ?_;rw[Nv];exact⟨λh=>o<|ZD h B,B⟩;obtain⟨d,o,l⟩:=Xj l;exact FR _<|Xk ⟨d,o,ZD l B⟩
   let O:T^18*q*#V<=K*n:=by refine(XZ UL).t ?_;rw[VF];exact(Ur _ _<|λi hi=>nB h eF h.Wi (Qk hi).1 x).t<|Zj<|wt hk
   have J:16*T^13<=T^18:=(Zj<|ma h).t<|(Uw T 13).ge.t<|up h;have Q:16*#V<=#N:=by apply YU<|NX (Qw (pos h) 13)<|qs h;exact YY (nA (q*#V) J) O R
   linarith only[(fc p).t YG,a,Q]);obtain⟨e,_,L⟩:=ZB Q;let S:=dS Y<|dP E T;have he:T*n^3<=T^20*q^3*#S:=by have o:T*4<=T^2:=(XZ<|ma h).tq (sq T).s;rw[(JR:T^20*q^3*#S=T^2*(T^6*q)^3*#S)];have M:#Y^3<=4*#S:=Ga v;have l:=Nw hu 3;rw[uw] at l;exact(NU T<|l.t<|XZ M).t<|(Iq JR).t<|Zj<|Zj o
 have B:=lower S _ (λt H=>(show K*n<=(if t∈pK X E n T q K c then 1 else 0)*(K*n)+4*T^13*q*#(wT X T q K c t)+Bl.fe T*#(gs X E T q K c t) by
  by_cases B:t∈pK X E n T q K c
  ·rw[iZ B,OM];omega
  rw[iW B,Mz,za];by_cases v:Bl.fe T*#(gs X E T q K c t)<=K*n
  · let F:=Yf λL=>B<|QH ⟨Gm g H,L,v⟩;let M:fK N (dP E T) t⊆Ed X E T q K c t∪wT X T q K c t:=by intro x l;obtain⟨l,p⟩:=Qk l;rcases OZ #(fx X (t,x)) ((T^500)^531) with o|o;exact Vf _<|QH ⟨ZD l p,o⟩;exact FR _<|ZD l o
    let p:=(Rh<|(let Z:=N;let D:=dP E T;show 8*#{x∈Z|¬kD D t x}<=3*#Z by
     let⟨l,R⟩:=QV<|Sb H;let⟨e,B,_⟩:=XJ l;let l:=Mi (I:=Z) (p:=λx=>‖x-t.1.1‖∈D) (q:=λx=>‖x-t.1.2‖∈D/\‖x-t.2‖∈D);exact Lt (XZ<|(fc λ_ O=>let⟨O,W⟩:=Qk O;QH ⟨O,W⟩).t<|l.t<|NJ (GJ _)<|Mi (I:=Z) (p:=λx=>‖x-t.1.2‖∈D) (q:=λx=>‖x-t.2‖∈D))<|by unfold mI at p;linarith only[p _ e,p _ B,p _ R]).t<|Zj XD).t<|XZ<|(fc M).t YG;have O:4*T^13*q<=T^14*q:=Zj<|(Zj<|ma h).tq (Uw _ _).s;exact Lt (YY e (NU (T^13*q) p)<|(Zj O).tl F:K*n<=4*T^13*q*#(wT X T q K c t))<|VN ..
  omega));rw[sS,sS,<-Zl,<-FW,<-VF,<-VF] at B;have l:=fc<|show{t∈S|t∈pK X E n T q K c}⊆pK X E n T q K c from λ_ m=>ZB m;have hw:(∑t∈S,#(wT X T q K c t))<=#(Ct X q (T^500) K c):=(Lt (Xf<|λ_ m=>Tm g<|Sb m)<|by rw[Ct,mj,FW,Zc];simp only[wT,FW,GJ]);have o:=B.t<|NJ (NJ (Zj l)<|XZ hw)<|XZ (let a:=pQ X q c;let D:=dP E T;let J:=tk (q/K) T;let w:=pa q K c;show (∑t∈S,#(vT X a D J w t))<=th a (cb X) D J w by
  let V:=rH a (cb X) D J w;let p (t:TR)(z:C0):=t∈tI (pE a D J w z);let O (t:TR):vT X a D J w t=f0 (p t) V:=Subset.antisymm (λz l=>let⟨l,o⟩:=Qk l;QH ⟨QH ⟨l,ot (QV o).1⟩,o⟩) λ_ l=>QH ⟨(Qk (Qk l).1).1,(Qk l).2⟩;simp_rw[O];rw[SW _ _ p];exact ft λz _=>(fc λ_ h=>(Qk h).2).t<|TI _);have H:T^20*q^3*(4*T^13*q)<=T^70*q^4:=by rw[(JR:T^20*q^3*(4*T^13*q)=4*T^33*q^4)];exact Zj<|(Zj<|ma h).t<|(Uw T 33).ge.t<|up h
 have hg:T^20*q^3*Bl.fe T<=T^30*Bl.fe T*q^3:=by rw[ku];exact Zj<|Zj<|up h
 unfold qI at W;apply YV<|NX R<|Np h;have O:=(Zj<|ma h (u:=3)).t he;linarith only[nA (K*n) O,NU (T^20*q^3) o,(Zj H).t L,(Zj hg).t W]
def Y X E n T q K I:=b0 I<|pK X E n T q K
def bt:Y X E n T q K L₁⊆tI X:=λt l=>let⟨c,_,h⟩:=Xj l;Tm pS<|pk h
variable(h:Sc X E n T q)
section
include h
abbrev mK H W l(R:∀c∈Go X E n T q K,qI X E n T q K c):=let F:=Go X E n T q K;(let I:=F;let Z:=Y X E n T q K I;let p(c:N0×N0)(z:TR):=z∈pK X E n T q K c;let o(c)(O:c∈I):n^3<=T^20*q^3*#(f0 (p c) Z):=(SY h H O<|R c O).t<|S<|fc<|λ_ l=>QH ⟨Xk ⟨c,O,l⟩,l⟩;let J(z)(l:z∈Z):#{c∈I|p c z}<=T^21:=let⟨c,_,Q⟩:=Xj l;let o(u)(m:u∈{c∈I|p c z}):=XJ<|ZE<|pk (Qk m).2;shared h eF h.Wi (λu m=>(Ai<|ZA m).1) (λu m=>ZB (o u m).1) (λu m=>ZB (o u m).2.1)<|pG Q;let B:=lower I _ o;by rw[<-VF,SW I Z p]at B;exact NO (ZW<|ZY ((ZT<|nF h H W l:_<=T^6*#I*n^3))<|(ZU<|B.t<|ZU<|Ur Z _ J:_<=T^6*(T^20*q^3*(#Z*T^21))))<|A (qs h) 2:n^3<=T^47*q*#(Y X E n T q K F))
def Sj:q^2*#(i0 Ei<|Y X E n T q K L₁)<=T^1802*n^3:=by
 let L:=i0 Ei<|Y X E n T q K L₁;let Q(z)(l:z∈L):z.2∈E×ˢ E/\z.1∈Ln (dP E T) (tk q T) z.2:=by apply ZK l;intro x O;let⟨c,_,O⟩:=Xj O;let⟨o,l⟩:=QV<|pk O;let⟨p,F,_⟩:=XJ o;let⟨g,R,A⟩:=W<|ZA O;let G:=Bl.TK q c;refine⟨Xa ⟨ZA R,ZA A⟩,Xk ⟨(G x.2-G x.1.1,G x.2-G x.1.2),ZL ((W<|RH h R<|Tt h l p).2)<|(W<|RH h A<|Tt h l F).2,?_⟩⟩;simpa[sub_sub_sub_cancel_left,Js,Ei,Sq]using(RH h (W<|ZE g).2<|Tt h p F)
 let U:=T^600;let V(p)(_:p∈E×ˢ E):q^2*#{z∈L|z.2=p}<=U^3*n:=by refine Lt (S<|Fo QP ?_ ?_)<|let a:GA (dP E T) (tk q T) n U q:=⟨λ_ m=>oI m,YE.t<|h.h.t<|v<|YW B,λr=>(Tk h r).t<|up h,λi=>(qt h i).t<|v<|up h⟩;(by refine(S UL).t ?_;rw[VF];refine(Ur _ _<|λi _=>a.cS _).t ?_;rw[Fa];exact(v<|NB (a.wt _)<|a.wt _).tq JR:q^2*#(Ln (dP E T) (tk q T) p)<=_);intro z l;grind;exact λz l x O H=>QG
 let J:=Ur _ _ V;rw[<-VF,fF,Yi QA,Fa] at J;exact J.t<|(v<|NB h.h h.h).tq<|by rw[<-wU];ring
end
variable(U:0<K)
include h U
def RO(ht:τ∈pK X E n T q K c)(l:Mt.UN f)(O:sn f τ∈Y X E n T q K L₁):K*n<=T^14*q*#{y∈(gs X E T q K c τ)|eT X (T^500)<|sN f (τ,y)}:=by let⟨e,_,p⟩:=Xj O;refine(W p).2.1.t<|S<|Fo (At<|nv f) ?_ (inj l.nv).injOn;intro x o;refine QH ⟨(let hs:=p;by
 let⟨o,hl⟩:=W (W o).1;let⟨he,hz⟩:=QV<|pk ht;let⟨J,hb,hn⟩:=XJ he;let⟨p,O,_⟩:=XJ (QV<|pk hs).1;have hm:At (nv f) (sn f τ).1.1∈pQ X q c:=by change At (nv f) (At f _)∈_;rwa[uN l]
 have hh (y)(hy:y∈pQ X q c)(hd:‖x-At f y‖∈dP E T):y∈pE (pQ X q c) (dP E T) (tk (q/K) T) (pa q K c) (At (nv f) x):=by let d:=(sn f τ).1.2;let g:=nv f;let i:=U;let k:=p;let m:=O;let r:=(show At (nv f) (sn f τ).1.2∈pQ X q c by change At (nv f) (At f _)∈_;rwa[uN l]);let s:=o;have hu:(q:Q)*|La q c (At g x)-La q c y|<=((T^21*K:R):Q):=(by
  let U:=i;let L:=r;let F:(q:Q)*|La q c (At g x)-La q c (At g d)|<=(T:Q)^20*(80*K):=(by
  let u:=sP q e;let M:=sP q c*g.1;let i:=((sn f τ).1.1)-d;let z:=x-d;have B:‖u‖=1:=sU (qs h) _;have hv:‖M‖=1:=by unfold M;rw[Nk,sU<|qs h,show ‖g.1‖=1 from l.nv,OM]
  have hz:‖z‖<=8:=km h (sZ s)<|pS m;have hw (y):(M*(y-d)).im=La q c (At g y)-La q c (At g d):=by unfold La M At;rw[<-Kx,<-Zb,Qq,<-Zb,Mu]
  have hm:(q:Q)*|(M*i).im|<=2:=by unfold i;rw[hw];exact LS (qs h) (W hm).2 (W L).2
  have H:=oG U (by rw[Nk,B,OM];exact(km h (pS k)<|pS m)) (by rw[Nk,B,OM];exact hz) (by unfold u i;rw[Zb,Kx];exact LS (qs h) (W k).2 (W m).2:(q:Q)*|(u*i).im|<=2) (show (q:Q)*|(u*z).im|<=3*K by unfold u z;rw[Zb,Kx];exact gA U (qs h) s (W m).2);rw[rM B,<-rM hv] at H;have k:|(M*z).re|+|(M*z).im|<=16:=have H:‖M*z‖<=8:=by rw[Nk,hv,OM];exact hz
   by linarith[Hx<|M*z,Ox<|M*z]
  rw[<-hw];exact(Ze bP<|pG hs).t<|by rw[Mu];exact ll (by have r:=ll (CQ (M*i)<|M*z)<|NH (α:=Q) q;rw[Nk,hv,OM] at r;linarith only[H,r,show(1:Q)<=K by exact Qh U,Yl hm k bP hN]) bP);rw[<-sub_add_sub_cancel _<|La q c<|At g d];exact(ll (kb ..) bP).t<|(Za ..).le.trans<|(aa F<|LS (qs h) (W r).2 (W hy).2).t<|by exact_mod_cast(YA ((v<|(v<|ma h).tq (Uw ..).s:82*T^20*K<=T^21*K))<|NX (A (pos h) 20) i));let V:=(q/K:R);refine QH ⟨hy,(let a:=At (nv f) x;let b:=i;let j:=?_;show Js (dP E T) (tk (q/K) T) (pa q K c) a y by
   refine QH ⟨j,(ck ..).2 ?_⟩;let o:=ao (qs h) (W j).2 hu;let N:=lN q c;let O:(V:Q)^2*|‖a-y‖-(|N a-N y|)|<=(T:Q)^62:=by apply Zf _<|sq_pos_of_pos (bP:0<(K:Q));rw[<-Mu,<-uw];rw[aC,Ny] at o;exact(uO (wW bP (by exact_mod_cast Uv q K) 2)<|Xb _).t<|o.tq JR
   rw[<-an<|qg (V:Q),<-aM,Zb] at O;let F:(T:Q)^62+2<=(T:Q)^63:=by let J:3*T^62<=T^63:=(v<|ma h).tq (Uw ..).s;exact_mod_cast(by have:=A (pos h) 62;omega)
   let p:=QN (bP:0<=(((q/K)^2:R):Q)*‖a-y‖);have L:=Nz<|(((q/K)^2:R):Q)*‖a-y‖;rw[Ny] at p L;unfold iX;rw[Ny];exact_mod_cast (show (⌊(V:Q)^2*‖a-y‖⌋₊:Q)-(T:Q)^63<=|((pa q K c a-pa q K c y:ℤ):Q)|/\|((pa q K c a-pa q K c y:ℤ):Q)|<=(⌊(V:Q)^2*‖a-y‖⌋₊:Q)+(T:Q)^63 by constructor<;>linarith[Xm O,Xm<|show |((V:Q)^2*|N a-N y|)-(|((pa q K c a-pa q K c y:ℤ):Q)|)|<=1 by rw[<-an<|qg (V:Q),<-aM];refine(Aj ..).t ?_;unfold pa;rw[IU];exact Xo ⟨by linarith[IJ<|(V:Q)^2*N a,IH<|(V:Q)^2*N y],by linarith[IJ<|(V:Q)^2*N y,IH<|(V:Q)^2*N a]⟩]))⟩;rwa[<-pR l,rO l]
 exact QH ⟨Xk ⟨_,Tm pS<|pk ht,Xk ⟨_,(mF hn).2 ⟨l,Tm pS<|pk hs⟩,QF _<|sZ o⟩⟩,Xa ⟨XK ⟨hh _ J hl.1,hh _ hb hl.2.1,hn⟩,hh _ hz hl.2.2⟩⟩),?_⟩;change eT X (T^500) (sn f τ,At f<|At (nv f) x);rw[rO l];exact⟨Xa ⟨bt O,sZ (W (W o).1).1⟩,(W o).2⟩
def tX(Q:τ∈Y X E n T q K L₁)(a:∀f∈G,Mt.UN f)(J:∀f∈G,sn f τ∈Y X E n T q K L₁):T^2986*#G<=q:=by let⟨c,_,H⟩:=Xj Q;let L:=gs X E T q K c τ;let p(f:MC)(x:O):=eT X (T^500)<|sN f (τ,x);let o:=lower _ _<|λf l=>RO h U H (a f l)<|J f l;rw[<-VF,SW G L p]at o;refine NN ?_<|NX U<|Np h;rw[Mu];refine(S<|o.t<|S<|Ur _ _<|λy _=>FC (X:=X) (T:=T^500) (t:=(τ,y)) (λf l=>a f (W l).1)<|λf l=>(W l).2).t ?_;rw[(JR:T^2986*(T^14*q*(#L*(T^500)^531))=q*(T^3000*(T^500)^531*#L))];exact S (ZB H).2
def Fh:T^2986*#(Y X E n T q K L₁)<=#(i0 Ei<|Y X E n T q K L₁)*(2*q):=by
 let R:=Y X E n T q K L₁;let Z:=T^2986;let B(r)(_:r∈i0 Ei R):Z*#{t∈R|Ei t=r}<=2*q:=by
  let V:={t∈R|Ei t=r};rcases V.eN with J|⟨t,O⟩;change Z*#V<=_;simp[J];let p:V⊆tI X:=YD.t bt;let l(u)(H:u∈V):#{f∈(fT X u)|sn f u∈V}<=q/Z:=by rw[JN<|A (pos h) _,MO];exact tX h U (ZA H) (by grind[mF,TN]) QA
  exact(S<|Bh p l QG O).t<|(Xu ..).le.trans<|S<|Uv ..
 let l:=Ur _ _ B;rwa[<-VF,fF,Yi<|λz o=>QF _ o]at l
abbrev Ou W p:=let Z:=T^2986;(by
 by_contra! l;let J:=qs h;let B:=Np h;let R:=Y X E n T q K<|Go X E n T q K;let O:Z<=2*T^1849:=NN (ZW<|ZY (S<|S<|mK h U W p l)<|ZY ((S<|Fh h U:T^47*q^2*(Z*#R)<=_))<|(S<|Sj h:T^47*(2*q)*(q^2*#(i0 Ei R))<=_)) (bP:0<q*n^3);let H:3*T^1849<=Z:=(v<|ma h).t<|(Uw T 1849).ge.t<|up h;have:=A (pos h) 1849;omega:∃c∈_,¬qI X E n T q K c)
end Af
namespace Fz
open Sh Bl Br
open Ck (SC uM)
variable{A B X Y:F0 O}{k n T J r:R}{D:F0 Q}{w:O->ℤ}{q l h t u H W:R}{x y:O}{i:ℤ}{j:Q->F0 ℤ}
structure Dm(A B:F0 O)(D:F0 Q)(J:Q->F0 ℤ)(w:O->ℤ)(n W u q H l:R):Prop extends SC n W u q H where
 BR:SC n (W^50) u q H
 a:GA D J n (W^50) q
 hR:#D<=W*n
 wt:∀r,#(J r)<=W
 iE:#A<=n
 mY:n<=W*q*#A fw:q*#A<=W*n
 lB:∀x∈A,∀y∈B,w x+w y∈uM q
 Dw:2<=l
 lv:(n0 B)
 f:∀y∈B,l<=#(pE A D J w y)lr:W^20*n^4<=W*q^3*#B*l^3
section
variable(Z:Dm A B D j w n W u q H l)
include Z
def DR:l<=#A:=let⟨y,c⟩:=Z.lv;(Z.f y c).t YE
def Oo:0<#A:=Xt (Zz Z.Dw)<|DR Z
def Jc:W^16*n*#A^3<=#B*l^3:=by apply YU<|NX Z.wp<|Qw Z.qp 3;exact ZZ<|ZY ((S<|Nw Z.fw 3:_<=W^17*n*(W*n)^3)) Z.lr
def gg:∃k,GG n W #A #B l k/\5*#A<=k:=let P:=Oo Z;let s:=Z.np;let o:=Z.wp;let f:10*W^6*n*#A^2<=#B*l^2:=by apply YV (have:=Z.Dw;F:0<l);exact ZW<|ZY (NB (ZT<|ZT<|U Z.toSC 10 6 16)<|DR Z)<|Jc Z
 let⟨k,K,e,c⟩:=bG bP<|(NQ _ bP).t E;let z:5*#A<=k:=by apply YU (bP:0<2*(W^6*n*#A));exact E
 ⟨k,⟨K,e,c,by apply YU<|NX s P;calc _<=l*(#B*l^2):=ZZ<|(ZT<|NI _<|Qw o _).t<|Jc Z
  _<=_:=ZY (ZU c)<|ZU<|ZT<|ZT<|U Z.toSC 2 6 11,(by omega:#A<=k).t<|NI _ bP⟩,z⟩
end
section
open Fl (mS)
open Mo (pQ)
open Vl (Sc)
open Af
variable{K:R}{E:F0 Q}{c:R×R}
lemma ni(f:0<q)(c)(g:‖x‖<=5):|pa q K c x|<=6*(q:ℤ)^2:=by
 have e:=Hx<|sP q c*x;rw[Nk,sU f,OM]at e;let V:|lN q c x|<=5:=e.t g;let W:=(q/K:R);let T:=qg (W:Q);let s:=ll (Xm V).1 T;let G:=ll (Xm V).2 T;let z:=IJ<|(W:Q)^2*lN q c x;let o:=IH<|(W:Q)^2*lN q c x;let P:(1:Q)<=q^2:=by exact_mod_cast Qw f 2
 let p:(W:Q)^2<=(q:Q)^2:=by exact_mod_cast Nw (Jk q K) 2
 unfold Af.pa;exact_mod_cast(QG:|(⌊(W:Q)^2*lN q c x⌋:Q)|<=6*(q:Q)^2)
def Ui(h:Sc X E n T q)(p:¬Af.qI X E n T q K c):∃l:R,2<=l/\∃B⊆cb X,(n0 B)/\(∀y∈B,l<=#(pE (pQ X q c) (dP E T) (tk (q/K) T) (pa q K c) y))/\K*n^4<=T^268532*q^3*#B*l^3:=let Q:=tk (q/K) T;let V:=Bl.rH (pQ X q c) (cb X) (dP E T) Q<|pa q K c;let d y:=#(pE (pQ X q c) (dP E T) Q (pa q K c) y);let s:K*n^4<T^30*Bl.fe T*q^3*∑y∈V,d y^3:=Yf p;let g(y)(m:y∈V):2<=d y:=(Qk m).2;let⟨l,p,B,o,Z,e,z⟩:=Ck.X d (by by_contra! e;simp[e]at s) (λ_ m=>Xt (XD:0<2)<|g _ m) (λ_ _=>YE.t<|(fc pS).t h.iE) (λi=>i^3) (λ_ _ h=>ZQ h)<|λ_ h=>P;let⟨y,f⟩:=Z;⟨l,(by have:=(g _<|o f).tl (e _ f).2;omega),B,o.t YD,QG,QG,s.le.trans<|(S<|z.t<|v h.e).t<|by unfold Bl.fe;exact(Iq (G:_=8*(T^268531*q^3*#B*l^3))).t<|(v<|Bl.ma h).tq G⟩
end
def Sf{o}(K:Tw o)(F:JC Y w k)A(i:ℤ):Cs.m (i0 (wS o)<|SA A Y w i) #A<|#A+k:=by
 have R(z:O):RB (A∪SJ Y w (i-w z))<|#A+k:=λc r=>by rw[filter_union];exact YG.t<|NJ (XF _ _)<|F ..
 have P(c):∃z,o z=c:=let⟨f,M⟩:=K.k ⟨0,0,c⟩;⟨f 0,by simpa using(M 0).s⟩
 constructor;refine⟨A,i0 o A,eF,Xd,?_⟩;intro z Z;apply ZK Z;intro x g;rcases ZF.1 (ZA g)with g|g;exact QA;exact QA;intro y c r;obtain⟨z,rfl⟩:=P y;refine(fc ?_).t<|R z c r;intro x g;obtain⟨m,e,rfl⟩:=QJ<|ZA g;let⟨e,Z⟩:=Qk e;obtain⟨m,p,rfl⟩:=QJ e;refine ZD ?_<|(Qk g).2;obtain⟨e,C⟩:=Qk p;rcases ZF.1 e with e|e;exact Vf _ (QV e).1;exact FR _<|ZD ((QV e).1) (by rw[<-(K.inj Z),eb];exact C);intro x c r;obtain⟨z,rfl⟩:=P c;refine(fc ?_).t (Xd.trans<|R x z r:#(i0 o _)<=_);intro y V;let⟨V,G⟩:=Qk V;obtain⟨m,e,rfl⟩:=QJ V;obtain⟨e,g⟩:=Qk e;obtain⟨m,p,rfl⟩:=QJ e;change‖o m.2-o z‖=r at G;rw[K.j]at G;refine QK ⟨m.2,ZD ?_ G,rfl⟩;obtain⟨e,C⟩:=Qk p;rcases ZF.1 e with e|e;exact FR _<|ZD E (by rw[<-g,eb,zm];exact C);exact E
def Hk(h:Dm A B D j w n W u q H l)(c:Y⊆B)(e:4*#A*(W^50*n)<=q^2*l*k)(p:5*#A<=k)(g:∀i,#(SA A Y w i)<=k^2):Br.bL A Y w q<=2*W^2*#A*#B*k:=by refine(ft λi _=>(let a:JC Y w k:=(by
  intro i x r;let V:={y∈(SJ Y w i)|‖y-x‖=r};let U:=e0 (iG A D j w i) (x,r);let p(y:O)(c:Circle.Lb):=Circle.ps c y;let s (y)(m:y∈V):l<=2*#(f0 (p y) U):=let⟨m,e⟩:=Qk (Qk m).1;have:=((h.f _<|c m).t<|RD e).t<|(fc (by intro c g;by_cases e:c=(x,r);exact Ym.2<|Or.inl e;let⟨g,P⟩:=Qk g;exact E:f0 (p y) (iG A D j w i)⊆nI (x,r) (f0 (p y) U))).t<|je ..;have:=h.Dw;XO;let o(c)(m:c∈U):#{y∈V|p y c}<=2:=Circle.tP (Ys.1 m).1 QA;let f:=lower _ _ s;rw[<-VF,SW V U p]at f;apply YU (NX (Qw h.qp _)<|Zz h.Dw:0<q^2*l);exact(Iq (G:q^2*l*#V=q^2*(#V*l))).t<|(S<|f.t<|S<|(Ur _ _ o).t<|v<|fc<|zb ..).t<|(Iq G).t<|(NU 4<|Wr.ch QP (λ_ m=>(mr.1 m).1) λx _=>(S<|Fo UP (by intro c f;rw[<-(Qk f).2];exact(mr.1 (Qk f).1).2)<|λ_ h _ g e=>E).t<|h.a.cS<|i-w x).t<|(Iq G).t e);(by
 let Z:xo 2 (2*n)+1<=2*lg n:=by by_cases C:n=0;simp[C,lg];rw[MO,Nat.log_mul_base L C];unfold lg;omega
 exact(fc<|λz c=>PR.hR ti c<|(Cs.LM ti (Sf ti a A i) (fI ti c).1).t<|S h.iE).t<|(Cs.fm (N:=2*k) ti (λ_ f=>Sf f a A i) F E).t<|(S Z).tq<|by unfold Sh.fe;ring:_<=Sh.fe n*#(SA A Y w i)*k))).t ?_;rw[<-Zl,<-VF];exact(v<|NB ((NI _ (XD:0<2)).t (oV h.toSC).1)<|(by unfold SA;rw[fF];exact YE.t<|Cs.na ..:_<=_).t<|S<|fc c).tq G
def cn(h:Dm A B D j w n W u q H l)(e:Y⊆B)(s:∀i,W^40*n*#(SJ Y w i)<=#B*l):2*#Y<#B:=by
 by_contra! c;let⟨k,g,z⟩:=gg h;let p:=((let e:=(Nw (by simpa only[lk,pE,FW,Zc]using(lower _ _<|λy m=>h.f y<|e m)) 2).t<|(Lb.cL _<|TG w).t<|NB (lB (q:=0) ⟨h.a.pos,h.hR,h.wt,L⟩ A Y w) (by
   let P:uj Br.cx:=λ⟨⟨a,b⟩,⟨e,d⟩⟩⟨⟨p,q⟩,⟨r,s⟩⟩e=>by grind[Br.cx]
   refine(Fo Br.cx ?_ P.injOn).t UL;rintro⟨⟨y,x⟩,⟨O,z⟩⟩N;let⟨N,K⟩:=Qk N;let⟨g,c⟩:=QV N;let⟨g,f⟩:=Qk g;let⟨R,C⟩:=QV g;let⟨M,Z⟩:=QV (Qk c).1;let Q:=JA QP K;let S:w y-w x=w O-w z:=JA UP K;exact Xk ⟨_,h.lB x C O<|e M,QH ⟨XK ⟨QH ⟨Vf _<|Xa ⟨C,M⟩,rfl⟩,QH ⟨FR _<|Xa ⟨R,Z⟩,(F:w y+w z=w x+w O)⟩,λe=>(XV<|GQ.1<|h.a.pos _ (Qk f).1) (JA QP e.s)⟩,(Nv x y).t Q⟩⟩:_<=Br.bL A Y w q);(v<|Nw c 2).t E:#B^2*l^2<=4*W^2*n*Br.bL A Y w q)).t<|S<|Hk h e (ZW<|ZY (S<|S h.mY)<|ZY (S g.lr:4*W^51*q*#A^2<=_)<|(v<|(U h.toSC 4 62 63).t<|bQ h.toSC 63:4*W^62*(q*l*k)<=_)) z (λi=>by apply YU<|NX (Qw h.wp 40) h.np;apply YV (show 0<l by have:=h.Dw;omega);calc _<=_:=v (let d:=W^40*n;show d*#(SA A Y w i)<=2*#A*(#B*l) by
  let V:={z∈(A×ˢ Y)|w z.1+w z.2=i};let p:d*#V<=#A*(#B*l):=Wr.ch QP E λx _=>(S<|Fo UP (λz h=>let⟨h,f⟩:=Qk h;QH ⟨E,by
    rw[<-f,eb,zm];exact E⟩) λ_ h _ g e=>E).t<|s<|i-w x;refine(S<|(fc (by intro z h;let⟨h,f⟩:=Qk h;rcases ZF.1 h with h|h;exact E;exact FR _<|QK ⟨z.swap,E,rfl⟩:SA A Y w i⊆V∪i0 XP V)).t<|YG.t<|Nj Xd _).t ?_;rw[Za];exact(NJ p p).tq G)
  _=2*#A*(#B*l^2):=G
  _<=_:=S g.hi
  _=4*W^6*n*k*#A^2:=G
  _<=_:=S g.lr
  _=4*W^17*(n*k^2*l):=G
  _<=_:=v<|U h.toSC 4 17 40
  _=_:=G);exact(show W^6<=8*W^4 by let V:=h.np;let N:=Oo h;let o:=XH h.lv;let K:=g.pos;apply YV (P:0<n*#A*k*#B);exact ZZ<|ZY (ZT g.lo) p).not_gt<|(U h.toSC 8 4 5).tl<|qw (Br.tY h.toSC 2) XD
section
open HL (St)
open JS (M wd)
variable{μ:O->ℤ}
def oU(h:Dm A B D j μ n W u q H l)(g:Y⊆B):#(HL.o Y μ)<=25*q^2:=by let⟨x,f⟩:=XE<|Oo h;refine(Fo (λi=>μ x+i) ?_ L).t (by rw[uM,IQ,Int.toNat_le];push_cast;have:=Qw (show(0:ℤ)<q by exact Qh<|SC.qp h.toSC) 2;omega:#(uM q)<=_);intro z p;apply ZK p;exact λy c=>h.lB _ f _<|g c
def ND(h:Dm A B D j μ n W u q H l):False:=by let⟨Y,f,o,z⟩:∃Y⊆B,#B<=2*#Y/\#(Y.image μ)*l<=W^40*n:=(by
 let p i:=W^40*n*#(SJ B μ i)<=#B*l;let V:=B.filter λy=>p<|μ y;let Y:=B.filter λy=>¬p (μ y);let z:2*#V<#B:=by refine cn h YD ?_;intro i;rcases(SJ V μ i).eN with c|⟨y,f⟩;simp[c];let g:=Qk f;rw[<-g.2];exact(S<|fc<|UF _ YD).t (E:p<|μ y)
 let o:#V+#Y=#B:=cA _;exact⟨Y,YD,F,let G(i)(m:i∈Y.image μ):#B*l<=W^40*n*#(SJ B μ i):=by grind[Yf]
 let e:=lower _ _ G;by unfold Sh.SJ at e;rw[<-VF,fF]at e;apply YV<|XH h.lv;exact(Iq JR).t<|e.t<|S YE⟩);let g:St A Y μ (Br.iG A D j μ) l<|W^50*n/q^2:=(⟨λ_ _ m=>(Br.mr.1 m).1,λ_ _ m=>h.a.pos _ (Qk (Br.mr.1 m).2).1,λi x=>by rw[JN<|Qw h.qp _,MO];exact(S<|Fo UP (by intro c f;rw[<-(Qk f).2];exact(Br.mr.1 (Qk f).1).2)<|λ_ h _ g e=>E).t<|h.a.cS<|i-μ x,h.Dw,λx m=>(h.f _<|f m).t<|Br.RD rfl⟩);let P:0<#Y:=Zz<|XH h.lv;let V:M n (W^50) u q H #A #Y #(HL.o Y μ) (W^50*n/q^2) l:=⟨h.BR,(XH<|(XE P).image μ),P,Zz h.Dw,h.fw.t<|v<|YW XD,DR h,Uv ..,oU h f,z.t<|v<|Nw (YW XD) _,((NI _<|Qw h.wp 20).t<|h.lr.t<|(v<|S o).t<|(Iq JR).t<|v<|v<|v (by rw[<-wU];simpa using U h.toSC 2 1 100:2*W<=(W^50)^2)),g.pair⟩;let⟨r,e⟩:=wd h.BR;let⟨t,c⟩:=V.Lv;let⟨k,K⟩:=V.Ra c;exact V.j c e K<|g.bound c.rH e.pos K.pos h.iE (Br.tY h.BR _) h.BR.e
end
open Mo (pQ)
open Vl (Sc)
open Af
variable{E:F0 Q}
lemma cQ(h:Sc X E n T q)(C:T^268532=W)(s:SC n (W^50) u q H)(Z:SQ X n T q<|W^20):False:=by let J:=Bl.pos h;have o(i:R)(M:i<=268532:=by decide):T^i<=W:=(NW J M).tq C;have z:=(YW (XD:268532≠0)).tq C;have P:=J.te z;have e:W<=W^50:=YW XD;have g:SC n W u q H:=⟨(XD:10^18<=1024^6).t<|(ZQ h.bg).t<|o 6,h.e.t z,(ZQ e).t s.ma,s.PW,s.s,s.o,s.fT,s.tT⟩;have V:=Qw P 20;let⟨c,O,U⟩:=Ou h V ((S<|o 40).t<|(Ww W 20).ge.t<|bQ g 21) Z;let⟨l,N,B,K,p,Q,f⟩:=Ui h U;have G:#(dP E T)<=W*n:=YE.t<|h.h.t<|v z;let Y:=tk (q/W^20) T;have F(r):#(Y r)<=W:=(bw h _ r).t<|o 64;have b:GA (dP E T) Y n (W^50) q:=⟨λ_ m=>Bl.oI m,G.t<|v e,λr=>(F r).t e,λi=>(bW h V (bQ g 20) i).t<|v<|by rw[<-wU];exact(v<|o 565).t<|(Uw W 40).ge.t<|NW P XD⟩;exact ND (A:=pQ X q c) (B:=B) (μ:=pa q (W^20) c) ⟨g,s,b,G,F,(fc pS).t h.iE,(Ai O).2.1.t<|v<|v<|o 4,(uP h (Ai O).1).t<|v<|o 2,λx mx y my=>let a:=W^20;let g:=Xm<|ni (K:=a) (qs h) c<|(h.UN _<|pS mx).t L;let o:=Xm<|ni (K:=a) (qs h) c<|Ck.i h<|K my;QI.2 ⟨XL,XL⟩,N,p,Q,f.t<|v<|v<|v C.le⟩
end Fz
namespace Jt
variable{n q C T w:R}
def Sa.d(h:Sa n q)(z:1024<=T)(x:lg n<=T)(y:T^PW<=n):∃W u H,Ck.SC n (W^50) u q H/\(T^301)^268532=W:=by
 let W:=(T^301)^268532;let u:=(W^50)^100000;have b:0<T:=F;have a:T<=W:=(YW (B:301≠0)).t<|YW B;have a:T<=W^50:=a.t<|YW B;have g:u^100000<=q:=by unfold u W;simp only[<-wU];exact h.Wi F y _
 have o:=b.te<|a.t<|YW (B:100000≠0);have G:u*q<=n:=by apply(NK (B:3≠0)).1;exact(Nw ((v<|(YW B).t g).tq (sq q).s) 3).t<|(wU q 2 3).ge.t<|(NW h.pos B).t h.s
 let⟨H,e,f⟩:=hE ((NX o h.pos).te G) o h.pos G;refine⟨W,u,H,⟨?_,x.t a,eF,g,h.s,h.o,e,f⟩,rfl⟩;exact(D (B:10^18<=1024^6)<|ZQ z).t<|(NW b (B:6<=301)).t<|(YW (B:268532≠0)).t<|YW B
def FK(z:0<C)w:∀ᶠ n in QT,∀P D,Dt P D n C->Kl.Rw P w->∀k:N0,lg n<=k->k^PW<=n->¬Wr.YS P n k (mS n):=by
 filter_upwards[Wr.gK z w,Pt.nH C PW,lT.e<|Fy<|C+1024,KT (0:N0)]with n i l N I;intro P D a U k S V A;let⟨E,B,z⟩:=l P P D a a;let T:=max k E;have o:1024<=k:=XO;have y:k<=T:=xf ..;have G:T^PW<=n:=by rcases xH k E with x|x;simpa only[T,x]using V;simpa only[T,x]using B
 let q:=mS n;have s:Sa n q:=dY I;let⟨W,u,H,c,b⟩:=s.d XO XO G;let⟨p,d,Q,R⟩:=s.root;have f:k<=T^301:=y.t<|YW XD;have v:T^301<=u:=(YW XD).t<|b.le.trans<|(YW XD).t c.b;have O:=Ri c R;have Z:=(Nw (XZ ((ZQ y).t<|(NW bP XD).t v:k^51<=u)) _).t O;have M:=i P D a U p q k d Q S Z A;have L:q^5<=n:=(NW s.pos XO).t<|(NQ _<|Qw c.up 1000).t<|Br.bu c;have x:(T^301)^40<=q:=(ZQ v).t<|(NW c.up XD).t c.PW;have Y:(T^301)^500<=u:=(NW (Yz c.up<|o.t f:0<T^301) XD).t<|b.le.trans<|(YW XD).t c.b;have J:=have v:E<=(T^301)^500:=(xr k E).t<|(YW ZS).t<|YW XD;λr F m e g=>(z r F m e g).t<|Zj v;let⟨j,K⟩:=s.h;let⟨X,_,F,_,h,Z⟩:=Af.PM (Qw (b▸have:=o.t f;bP:0<W) 20) a (o.t f) (S.t f) XO ((ZQ Y).tl<|Yf λe=>(Nw e 3).not_gt<|by rw[<-wU];exact Xt (qw (Yz c.bg c.b) (XD:53*3<100000))<|c.PW.t<|(YW XD).t c.s) K L x (ZQ y) (XO:2<=k) M J;exact Fz.cQ h b c Z
end Jt
end Cr
namespace Cr.DF
open Real
variable{P X:N O}{D:R->R}{n C T q M B H w:R}{G:O->O->Prop}
def We(h:Gk.ab X G D B M T)(J:n<=T*#X)(f:X⊆P)(Y:#X<=n)(u:IT.DD B (T^100) M D)(Z:B^M<=q^2):∃k:R,T<=k/\k<=B^M/\Wr.YS P n k q:=by
 let⟨j,K,k,Q,O,i⟩:=u;have g:=(NS L T).t Q;have o:0<B:=Zz h.base;have e:=NW o K;let⟨z,U⟩:=Wr.Mx X<|B^j;refine⟨k,g,(NS L k).t<|O.t e,X,f,h.UN,J.t<|v g,_,_,O,e.t Z,U,?_⟩;let V:={x∈X|Wt.square (B^j) x=z};have p:(D j)^2*#V<=T*(2+1)^2*#X:=h.cJ j F 2 V YD λx f y l=>have e:=Wr.cQ h.UN E E<|(W f).2.t (W l).2.s;by simpa only[RE,KN,Ny]using e
 have c:T*(2+1)^2<=T^100:=by exact(NU T<|Zz h.bg).t<|(sq _).s.le.trans<|NW h.Z XD
 have a:=NX (A h.Z 100)<|A (h.dp (F:j<=2*M)) 2;change(B^j)^2*#V<=_;apply YV a;exact ZZ<|NB i<|p.t<|NB c Y
def HQ(h:Gk.ab X G D B M T)(g:1000<=B)(e:100*Gk.Dx<=H)(p:32*H<=M)(o:T^(10000*Gk.Dx)<=D H):GF.HU B T Gk.Dx M H D:=by refine⟨Zz h.bg,F,by unfold Gk.Dx;omega,e,p,h.pos,h.f,λ_ _ O f=>h.mono _ _ O F,λa b c=>h.n F b F,?_,o,λ_ m=>h.dZ m⟩;intro i e K;exact lb.eX h.xp h.UN (Zz h.bg) g e (λx u=>by linarith[h.bA x u]) (λY v l=>h.cJ i F 2 Y v (l)) (h.LU _ F)<|h.dp F
def Fk:∃M d:N0,∀{P X Y:N C0}{F:N R0}{n L:N0},SU P X Y F n L->2*M+1<=L->lS n M<=L->L^d<=n->∃k:N0,L<=k/\k^Jt.PW<=n/\Wr.YS P n k (Jt.mS n):=by
 let⟨A,I⟩:∃A,A=100*47+10000*Qu 8*16:=ZS;have ha':0<A:=XO;let⟨i,hi⟩:∃i,i=A*4*(10000*Gk.Dx):=ZS;have hl:100*Gk.Dx<=8^i:=have K:=NI (10000*Gk.Dx) (bP:0<A*4);(XO:100*Gk.Dx<=i).t<|Yw.le.trans<|ZQ XD;let⟨J,hJ,hf⟩:=GF.Ue (bP:0<A*4) (bP:0<8^i) Gk.Dx;let⟨M,k,m,hm,W,R,hk⟩:=LV J;let d:=10001+A*2^k*1000+A*4*8*J*Jt.PW;refine⟨M,d,?_⟩;intro P X Y F n L h ht hr hn;have hp:=h.b.Z;have hv:=h.se;have Q(j:N0)(R:j<=d):=(NW hp R).t hn;have e:L^10000<n:=(qw XO (XD:10000<10001)).te<|Q _ (by unfold d;omega);let H:=e;let⟨U,V,B,Z⟩:_:=(by let⟨r,R,c,e⟩:=Gl.first Ep h.lr;let⟨s,i,d,g⟩:=Gl.first Ep h.a.lr;rcases ka s r with O|O;exact⟨X,Y,h.k H c (d.up O) e⟩;exact⟨Y,X,h.a.k H d (c.up O) g⟩:∃X Y B,KC P X Y F n L B);let c:=V;let t:=Z;let a:=W;let E:=(L^A)^(2^k);let b:E^1000<=n:=(by rw[<-wU,<-wU];exact Q _<|by unfold d;simp only[Mu];omega);let⟨S,z,D,G,f,O,g⟩:∃S⊆P,∃D G,n<=L^(A*4)*#S/\Gk.ab S G D B J (L^(A*4))/\∀i,8^i<=2*M->(L^100)^(i+10)<=D (8^i):=(by
  have p:=t.b.Z;have C:L^100<=L^A:=NW p XO;have H:E<=n:=(YW (XD:1000≠0)).t b;have w:(L^10000)^Qu m<=E:=by rw[<-wU];exact(NW p hk).t<|Nw (YW XO) _
  have e(c)(y:c⊆U)(j)(O:j<=2*M):wt c B j<=E:=(t.m.M (w.t H) XO y).t w;let⟨S,W,c,y,d,G,g⟩:=t.gu ht hr (C.t<|YW bP) b e;have v:(L^10000)^Qu 8<=L^A:=by rw[<-wU];exact NW p XO
  have l (j)(O:2*j<=2^8):wt c B j<=(L^10000)^Qu 8:=t.m.M (v.t<|(YW bP).t H) O y;have O:(L^100)^47*wt c B 64^16<=L^A:=(XZ<|ZQ<|l _ XD).t<|by rw[<-wU,<-wU,<-wU,<-Xw];exact NW p<|by simpa only[Mu] using I.ge
  have V:=t.se;rw[wU L A];exact⟨S,g.sub,_,G,g.yp.t<|Zj<|C.t<|YW XD,DH.Xe g hm a C (((NK (XD:2≠0)).1<|(qL _).t<|by simpa using ED.bound (Y:=c) (λ_ m=>t.UN _<|y m) 0 B).t<|(XO:3<=L).t<|YW XD) O ((l _ XD).t v) (e _ y _ eF) b,λ_ O=>DH.i g (Zz t.pr) (by rw[<-wU];exact(NW p (XD:100*10<=2000)).t<|t.It y d) O⟩);have hb:=Z.pr;have hw:0<8^i:=bP;have hc:(L^(A*4))^(10000*Gk.Dx)<=D (8^i):=Lt (by rw[<-wU,<-wU,<-hi];exact NW hp XO)<|g i XO;let⟨v,x⟩:=hf (HQ O XO hl hJ hc) XG;have K:(B^J)^Jt.PW<=n:=(ZQ<|Nw v J).t<|by simp only[<-wU];exact Q _<|by unfold d;simp only[Mu];omega
 obtain⟨r,l,o,p⟩:=We O f z (h.b.card z) x (by have x:=NS (XO:J≠0) B;have u:=(Jt.dY Z.np).Wi (XO:2<=B^J) K 1;rw[yw] at u;exact u.t<|YW XD);exact⟨r,(YW bP).t l,(ZQ o).t K,p⟩
abbrev s g w:=show∀ᶠ n in QT,∀P D,Dt P D n C->Kl.Rw P w->False by let⟨M,d,p⟩:=Fk;let⟨T,K⟩:=Tn.Jw C (hN:(0:Q)<1/8);let Z:=T+10^60+2*M+1;let L(n):=Z+Gr.pr C n+lS n M;filter_upwards[Jt.FK g w,(by filter_upwards[dK g w]with n g;exact λP D p W=>TB p (ob (g P D p W) p.iE) (by unfold pr lg;omega) (by unfold pr lg;omega) (by unfold pr;omega)<|by unfold pr;omega:∀ᶠ n in QT,∀P D,Dt P D n C->Kl.Rw P w->bE P D n (pr C n)),(((Ml.ct Z).add<|((Ml.ct<|10^12).mul Ml.e).add<|Ml.ct C).add<|(Ml.e.add<|Ml.ct 1).pow _).ma d,KT 6]with n l j J z;intro P F u R;let⟨o,E,X,Y,v,W,h⟩:=pj u R (K n z P F u) (by unfold L;omega:T<=L n) (by unfold L;omega)<|λo E a b=>(j o E a b).u (by unfold L;omega);let⟨k,f,O,e⟩:=p h (by unfold L;omega) (by unfold L;omega) J;exact l o E v W k (Zz h.b.e) O e
end Cr.DF
namespace Cr.ke
open Sw.Circle
variable{P A:N O}{D:N Q}{n k C r:N0}{f:MC}{W:N0}{V:N O}
lemma FM(B:Dt P D n C)(p:A⊆P)(i:2<=#A)(J:Kl.Rl A):∃(f:C0->MC)(o:C0)(V:N C0),#V<=#D*2/\∀x∈A,UN (f x)/\At (f x) x=o/\∀y∈A,At (f x) y∈V:=by
 let⟨o,m⟩:=XE (XO:0<#A)
 suffices∃f:C0->MC,(∀x∈A,UN (f x)/\At (f x) x=o)/\∀(V:N C0),(∀v∈V,∃x∈A,∃y∈A,At (f x) y=v)->∀d:R0,(∀v∈V,‖v-o‖=d)->#V<=2 by
  let⟨f,h,e⟩:=this;let V:=K (λt=>At (f t.1) t.2)<|A×ˢ A;have H(v)(G:v∈V):∃x∈A,∃y∈A,At (f x) y=v:=by obtain⟨⟨x,y⟩,S,rfl⟩:=QJ G;exact E
  exact⟨f,o,V,cB (λv=>‖v-o‖) (by intro v G;obtain⟨x,c,y,O,rfl⟩:=H _ G;rw[<-(h x c).2,pR (h x c).1];exact B.cQ _ (p O) _<|p c) λd _=>e _ E d
  <|λv G=>(Qk G).2,λx c=>⟨(h x c).1,(h x c).2,λy O=>QK ⟨(x,y),Xa<|ZJ c O,rfl⟩⟩⟩
 rcases J with⟨q,b,h⟩|⟨z,t,h⟩;refine⟨λx=>SF<|o-x,λx _=>L,λV e d H=>let k:∀x∈V,x=q*conj x+b:=?_;by
  let m (x)(g:x∈V):(x-o)*(x-b-q*conj o)=q*(d:O)^2:=by grind[H x g,oD (u:=(o,d)) (x:=x)<|H x g,k x g]
  let F (x)(g:x∈V)(y)(Y:y∈V)(j:x≠y):x+y=o+b+q*conj o:=by grind[uE]
  by_contra! h;grind[UH.1 h]⟩;intro v G;obtain⟨x,c,y,O,rfl⟩:=e _ G;rw[ah,Yp,Zm];linear_combination h y O+h o m-h x c;have S:t≠0:=let⟨x,c,y,O,l⟩:=qi.1 i;λS=>have Q (a)(i:a∈A):=qZ.1<|Kz.1<|(h a i).t S;l<|(Q _ c).t (Q _ O).s;let j:=o-z;let f (x:C0):=Mt.tn (j/(x-z)) z;have F (x)(c:x∈A):UN<|f x:=by change ‖j/(x-z)‖=1;rw[Wv,h _ c,h _ m,Jv S]
 refine⟨f,λx c=>ZJ (F x c) ?_,λV e d H=>tP (u:=(o,d)) (v:=(z,t)) (λe=>zi.1 E<|qZ.2<|JA QP e) ?_⟩;simp only[f,Mt.tn,At];linear_combination vM j<|zi.1<|(h x c).trans_ne S;intro v G;refine⟨H v G,?_⟩;obtain⟨x,c,y,O,rfl⟩:=e _ G;exact(JA (λw=>‖At (f x) y-w‖) (by simp[At,f,Mt.tn]:_=_).s).t
 <|(pR (F _ c) _ _).t<|h _ O
def U(H:A⊆P){S:N Qd}(J:S⊆qd A)(T:∀t∈S,#(fx P t)<=k){f:O->MC}{o}(F:∀x∈A,UN (f x)/\At (f x) x=o/\∀y∈A,At (f x) y∈V):#S<=#V^3*k:=by
 let g(t:Qd):=f t.1.1.1;let l(t:Qd):=sN (g t) t;have d(t)(h:t∈S):UN (g t)/\l t∈((({o}:N O)×ˢ V)×ˢ V)×ˢ V:=let⟨c,m⟩:=QV<|J h;let⟨p,i⟩:=QV c;let⟨j,r,q⟩:=F _ (XJ p).1;⟨j,Xa ⟨Xa ⟨Xa ⟨jg.2 r,q _ (XJ p).2.1⟩,q _ i⟩,q _ m⟩⟩
 have B(z:Qd):#{t∈S|l t=z}<=k:=by rcases{t∈S|l t=z}.eN with h|⟨t,G⟩;simp[h];obtain⟨h,rfl⟩:=Qk G;exact(w λu c=>let c:=Qk c;have Q:sN (comp (nv<|g u)<|g t) t=u:=by rw[SD,<-show sN (g u) u=sN (g t) t from c.2,Ud (d _ c.1).1]
  QK ⟨_,(mf<|qn<|J h).2 ⟨(d u c.1).1.nv.comp (d t h).1,Q.s▸qS H (J c.1)⟩,Q⟩).t<|(Xd (f:=λa=>sN a t)).t<|T _ h
 exact(cB l (λt h=>(d t h).2)<|λz _=>B z).tq<|by simp only[Fa,FJ];ring
def Z(hp:Dt P D n C)c(G:2<=#A)(o:DD P n C W)(J:2<=n)(w:4*mC (C+1) n*n<=r*#A):=by
 let l:={z∈(qd A)|#(fx P z)<=Tj C n W r};let X:=qd A\l;let hw(z)(h:z∈X):r*n<=#(Bk P z):=by let⟨h,d⟩:=Xr h;exact(S<|NI _<|mP C n).t<|(let a:=o;let b:z∈({z∈(qd P)|(Tj C n W r)<#(fx P z)}):=ZD (qS c h) E;by
  let⟨b,l⟩:=Qk b;by_contra! G;apply(aw l (B:8≠0)).ng;refine NN ?_<|Qw (F:0<n) 15;have c:ch C*(16*Cs.pr C)^15<=(bs C)^8:=(Nc _).t<|YW B;have o:r^15<=r^16:=by rcases zo r with a|a;simp[a];exact NW a B
  calc _<=_:=(by
   let j:=a;have d(f)(c:f∈fx P z):UN f:=((mf<|qn b).1 c).1;have o:#(K nv<|fx P z)=#(fx P z):=Fj λ_ e _ g=>Ii (d _ e)<|d _ g;let a:=K nv<|fx P z;let b:∀f∈a,UN f:=(λg l=>by obtain⟨f,c,rfl⟩:=QJ l;exact(d f c).nv);have G:#a^8*n^15<=ch C*(lg n)^41*#(b0 a<|λf=>ig f P)^15*W^8:=(by rcases a.eN with c|c;simp[c];obtain⟨G,Y,o,d,l⟩:=cn (iS hp b) J c<|Uo (iS hp b)<|o.le.trans<|(XF _ _).t<|(XF _ _).t<|(Cr.RW hp _).t<|NS (B:3≠0) n;exact Lt (Lt l<|S<|ZQ<|Ak j F hp.iE (λf u=>b f<|Y u) o d)<|Iq<|by unfold ch mC;ring);rw[o] at G;exact G)
   _<=_:=v<|S<|Nw G.le 15
   _=ch C*(16*Cs.pr C)^15*(lg n)^86*W^8*r^15*n^15:=by unfold mC;ring
   _<=_:=v<|NB (v<|NB c<|NW (lP n) (B:86<=88)) o
   _=_:=by unfold Tj;ring)
 let U:4*#X<=#A^4:=by have:=mP (C+1) n;apply YU (bP:0< mC (C+1) n*n^2);calc _<=#X*(r*n)*#A:=ZZ<|(ZT w:4*mC (C+1) n*n*(#X*n)<=_)
  _<=_:=ZW<|ZT<|(lower X _ hw).t<|(Xf Yd).t<|Pt.mK hp c
 let i:#X+#l=#(qd A):=Kq YD;change #A^4<=4*#l;have:=qb rfl G;omega
def cS C n:=4*(C*2)^3*(bs C*(lg n)^11)*(8*mC (C+1) n)^2
lemma j C:∀ᶠ n in QT,∀P D,Dt P D n C->Kl.Rw P 1:=by
 have d:Ml<|cS C:=((Ml.ct<|4*(C*2)^3).mul<|(Ml.ct<|bs C).mul<|Ml.e.pow 11).mul<|((Ml.ct 8).mul<|(Ml.ct _).mul<|Ml.e.pow 3).pow 2;filter_upwards[Aq.oV d C 13 1,Fy 2]with n l q;intro P D hp A c g;rw[hp.iE,OM];by_cases J:2<=#A;let⟨W,hw,o,h⟩:=l P D hp;rw[yw]at h;apply(NK (B:6≠0)).1;calc _=(#A^6)^13:=G
  _<=_:=Nw (let E:=o;let Y:=q;by
   let r:=4*mC (C+1) n*(n/#A+1);let⟨f,o,V,u,a⟩:=FM hp c J g;have q:=U c YD (L:∀z∈{z∈(qd A)|#(fx P z)<=Tj C n W r},#(fx P z)<=Tj C n W r) a;calc _=#A^4*#A^2:=G
    _<=_:=v<|(Z hp c J E Y<|by unfold r;rw[Mu _<|n/#A+1];exact S ((Qv bP).1 F).le).t<|NU 4 q
    _=4*#V^3*(bs C*(lg n)^11*W)*(r*#A)^2:=by unfold Tj;ring
    _<=_:=NB (v<|NU 4<|Nw (u.t<|v hp.ma) 3)<|Nw (by
    have:=(w c).t hp.iE.le;unfold r;rw[Mu];exact(S (by rw[qm,OM];have:=Nat.div_mul_le_self n #A;omega:_<=2*n)).tq G:r*#A<=8*mC (C+1) n*n) 2
    _=_:=by unfold cS;ring) 13
  _=(cS C n*W)^13*(n^5)^13:=uw ..
  _<=_:=ZW<|ZT h;exact(ZQ (F:#A<=1)).t<|by rw[OG];exact Nat.one_le_pow _ _ F
lemma x:∃f:ℕ->ℝ,WT f QT QT/\∀n:ℕ,∀A:N ℝ²,#A=n->(A:SZ ℝ²).IsIsoscelesFree->f n*(n:ℝ)<=(VD A:ℝ):=let R(n)(P:N ℝ²):=#P=n/\(P:SZ ℝ²).IsIsoscelesFree;let c(C:ℕ):∀ᶠ n in QT,∀P,R n P->C*n<VD P:=by filter_upwards[j<|C+1,DF.s (C:=C+1) F 1,KT 0]with n h c S;intro P hp;by_contra! o;let d:=b (Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv) F hp.1 hp.2 o;exact E
 let⟨f,G,O⟩:=(let cS:=distinctDistances;(by
  let M(n:N0):={m:N0|m=n*n\/∃X,R n X/\cS X=m};let a(n:N0):=sInf<|M n;refine⟨λn=>(a n:Q)/n,tendsto_atTop.2 ?_,?_⟩
  · intro r;let⟨C,g⟩:=exists_nat_gt r;filter_upwards[c C,KT C]with n i e;apply g.le.trans;rw[vf<|by exact_mod_cast zL e];suffices C*n<=a n by exact_mod_cast this
    apply le_csInf<|show(M n).Nonempty from⟨_,Or.inl rfl⟩;rintro m(rfl|⟨X,d,rfl⟩);exact v e.le;exact(i X d).le
  intro n X d;rcases zo n with rfl|e;simp;rw[vM _ bP];exact_mod_cast Nat.sInf_le (s:=M n) E:∃f:N0->Q,WT f QT QT/\∀n:N0,∀X,R n X->f n*(n:Q)<=cS X));QA
end Cr.ke
end Nr
end
theorem OMA.solution : type_of% @Erdos657.erdos_657 := Nr.Cr.ke.x
