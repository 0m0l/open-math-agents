import OMAStatements.S_mo_55737
import Mathlib
open _root_ renaming Finset->ac,Fintype->ad,List->ae,FreeGroup->am,Quotient->ap,Sum->az,Subtype->bi,Fin->bN,DecidableEq->cc,Nat->ce,Real->U,Equiv->ci,Option->co,Bool->cs,Nonempty->dl,Subgroup->dp,Prod->fd,Not->fg,Disjoint->fn,False->fz,LinearOrder->fQ,NeZero->fR,Set->fT,Filter->fU,Int->fV,Subsingleton->fX,Decidable->fY,True->fZ,Setoid->ga,Monoid->gb,Pairwise->gc,Antitone->gd,IsOfFinOrder->ge,Lex->gf,Normal->gg,Matrix->gh,IsGreatest->gi,Iff->gj,OrderDual->gk,InvImage->gl,DFunLike->gm,BddAbove->gn,IsEmpty->go,Inv->gp,Sigma->gq,Group->gr,Quot->gt,Even->gu,az.inr->a3,az.inl->a4,Or.inr->a5,ad.card->a6,ac.mem_filter->a7,Or.inl->a8,am.mk->a9,ci.Perm->a_,if_neg->b3,ac.univ->b4,U.sqrt->b5,ac.mem_univ->b6,bi.val->b7,am.norm->b8,ac.mem_erase->b9,ap.inductionOn->b_,Relation.ReflTransGen->c0,ap.lift->c3,am.invRev->c4,zpow_one->c5,ac.card_univ->c6,le_rfl->c7,ac.card_le_card->c8,ae.length->O,bN.ext->c_,ac.mem_image->d0,ae.mem_map->d1,ci.Perm.SameCycle->d2,zpow_natCast->d3,ae.isChain_iff_getElem->d4,ae.ofFn->d5,ac.range->d6,bN.ofNat->d7,ad.card_pos_iff->d8,ce.cast_nonneg->d9,ae.mem_cons->d_,ad.card_le_one_iff->e3,Function.Injective->e4,U.log->e5,ac.sum_le_sum->e6,Dist.dist->e7,zpow_add->e8,mul_le_mul_of_nonneg_left->e9,ae.isChain_append->e_,fV.induction_on->f0,ae.mem_append->f3,co.some.inj->f4,zpow_sub->f5,ac.card_erase_of_mem->f6,am.isReduced_toWord->f7,ae.nil_append->f8,ce.find_spec->f9,ac.mem_compl->f_,fU.atTop->f',Classical.not_not->gv,am.IsReduced->gw,ae.ext_getElem->gx,az.inl.inj->gy,Ne.symm->gz,lt_of_lt_of_le->gA,U.sqrt_nonneg->gB,ae.nodup_cons->gC,le_antisymm->gD,mul_assoc->gE,ce.find_min'->gF,ac.sum_const->gG,ae.getLast_eq_getElem->gH,Relation.EqvGen.refl->gI,ce.sub_add_cancel->gJ,ae.getElem_range->gK,ae.mem_toFinset->gL,ac.mem_biUnion->gM,am.mul_mk->gN,mul_comm->gO,bN.val->gP,ae.head?_eq_some_head->gQ,ae.mem_append_left->gR,ap.inductionOn₂->gT,ae.getLast_cons->gU,true_and->gV,mul_pow->gW,bi.ext->gX,mul_le_mul_of_nonneg_right->gY,ae.isChain_cons_cons->gZ,Function.Involutive->g4,ce.mul_le_mul_left->g5,Function.comp_def->g6,ci.Perm.sumCongr->g7,U.rpow_natCast->g8,ce.add_mod_left->g9,ae.isChain_cons->g_,ac.mem_preimage->g',ac.sum_congr->h_,ce.sub_zero->ib,ce.find->ic,U.exp->ie,ae.getLast_append_of_ne_nil->ig,ae.getLast?_eq_some_getLast->ii,ce.strong_induction_on->ik,ac.mem_range->il,ad.card_fin->im,ac.card_pos->io,az.inr.inj->ip,le_trans->iq,pow_two->ir,ae.head_append_of_ne_nil->is,ac.card_insert_of_notMem->it,ae.getElem_finRange->iw,am.toWord_injective->ix,ac.mem_union_left->iy,ae.length_append->iz,am.invRev_length->iA,ae.nodup_append->iB,ae.getElem_mem->iC,ae.length_map->iD,nsmul_eq_mul->iE,ae.prod_cons->iG,am.mk_toWord->iH,le_div_iff₀->iI,ce.cast_add->iJ,pow_add->iK,bN.succ->iN,fd.ext->iO,ae.mem_append_right->iP,ac.mem_powersetCard->iQ,ac.card_biUnion_le->iR,U.mul_self_sqrt->iS,ac.card_le_univ->iT,am.toWord_inv->iU,ac.mem_insert->iV,am.toWord_mk->iW,ad.card_prod->iX,ac.card_pair->iY,ce.succ_pos->iZ,ce.mul_comm->i3,ce.find_min->i4,ap.lift_mk->i5,am.reduce->i6,am.inv_mk->i7,fd.fst->i8,ofLex->i9,ae.append_ne_nil_of_left_ne_nil->i_,Function.iterate_succ_apply'->i',ac.card_image_of_injective->ja,ac.card_le_card_of_injOn->jb,ad.card_subtype_compl->jc,ce.add_le_add_right->jd,ae.finite_length_eq->je,ac.mem_union_right->jf,dp.normalClosure->jg,ae.mem_singleton->jh,Relation.EqvGen->ji,zpow_add_one->jk,smul_eq_mul->jl,le_div_self->jn,ae.map_nil->jo,congrFun->jq,if_true->jr,ae.map->js,bN.rev->jt,ap.mk->ju,ac.eq_empty_iff_forall_notMem->jv,ae.eq_nil_of_length_eq_zero->jw,ac.card_sdiff_of_subset->jx,ci.Perm.SameCycle.trans->jy,ac.card_image_of_injOn->jz,ae.take_append_drop->jA,Function.Surjective->jB,ce.add_le_add_left->jC,ce.pos_of_ne_zero->jD,ci.Perm.one_apply->jE,am.invRev_invRev->jF,ac.disjoint_left->jG,lt_of_le_of_lt->jH,ae.length_take->jI,ae.length_cons->jJ,ae.cons_append->jK,ac.subset_univ->jL,ac.card_le_two->jM,zpow_sub_one->jN,div_le_iff₀->jO,U.rpow_add->jP,ae.finRange->jQ,ad.card_fun->jR,ce.add_mod->jS,ae.map_map->jT,bN.val_add->jU,true_iff->jV,if_false->jW,add_comm->jX,ae.range->jY,mul_one->jZ,U.rpow_le_rpow_of_exponent_le->j0,ae.nodup_iff_injective_getElem->j1,ae.dropLast_append_getLast->j2,ac.card_union_of_disjoint->j3,fT.Finite.mem_toFinset->j4,ae.mem_singleton_self->j5,ac.sum_sub_distrib->j6,ac.mem_singleton->j7,ac.card_union_le->j8,cs.false_eq_true->j9,U.sqrt_le_sqrt->j_,ae.flatten_cons->j',ae.Nodup.of_map->ka,sub_eq_add_neg->kb,lt_or_gt_of_ne->kc,ae.length_drop->kd,ae.getLast_map->ke,mul_div_assoc->kf,ae.mem_filter->kg,reduceCtorEq->kh,ce.mul_assoc->ki,ae.ofFn_succ->kj,mul_inv_rev->kk,U.sqrt_pos->km,ce.zero_add->kn,ce.mod_self->ko,ce.cast_sub->kp,ce.cast_one->kq,ae.mem_ofFn->kr,ae.map_cons->ks,ae.cons.inj->kt,ad.card_coe->ku,mul_nonneg->kv,fU.Tendsto->kw,reduceIte->kx,not_congr->ky,iff_true->kz,fd.snd->kA,gj.rfl->kB,ae.append_ne_nil_of_right_ne_nil->kC,ac.card_eq_sum_card_fiberwise->kD,tendsto_natCast_atTop_atTop->kE,ad.card_le_of_injective->kF,ac.sum_le_sum_of_subset->kG,le_of_mul_le_mul_left->kH,fd.Lex.toLex_lt_toLex->kI,ce.mul_le_mul_right->kJ,ae.singleton_append->kK,Function.comp_apply->kL,ac.ssubset_univ_iff->kM,div_mul_eq_mul_div->kN,ce.pow_le_pow_left->kO,ae.length_finRange->kP,ae.getElem_reverse->kQ,ae.IsChain.append->kR,pow_le_pow_left₀->kS,ce.add_sub_of_le->kT,ae.getElem_idxOf->kU,ac.filter_subset->kV,ae.getElem_drop->kW,ae.append_assoc->kX,am.Red.Step.not->kY,ac.card_lt_card->kZ,_root_.map_mul->k0,ae.ofFn_eq_map->k1,ad.card_unique->k2,ac.mem_product->k3,ce.mul_le_mul->k4,ae.map_append->k5,ae.append_nil->k6,min_le_right->k7,ae.mem_range->k8,ae.Nodup.map->k9,ac.mem_sdiff->k_,min_le_left->la,fd.mk.injEq->lb,ce.sub_self->lc,ae.prod_nil->lf,ae.head_map->lg,am.Red.refl->lh,ac.sum_pair->li,ac.card_bij->lj,sub_nonneg->lk,not_and_or->ll,mul_le_mul->lm,bi.ext_iff->ln,U.le_sqrt->lq,ce.cast_id->lv,ac.mul_sum->lw,pow_succ->lA,ne_of_gt->lB,and_true->lC,fT.InjOn->lD,bN.cases->lE,pow_one->lF,ac.card_filter_add_card_filter_not->lG,am.isReduced_cons_cons->lH,fU.eventually_ge_atTop->lI,ac.card_powersetCard->lJ,ce.pow_le_pow_right->lK,ac.mem_image_of_mem->lL,ac.image_subset_iff->lM,Classical.arbitrary->lN,ae.mem_erase_of_ne->lO,ae.prod_singleton->lP,ae.cons_head_tail->lQ,bi.val_injective->lT,ae.map_singleton->lU,am.invRev_append->lV,ac.card_image_le->lW,ac.add_sum_erase->lX,ce.lt_succ_self->lY,ce.le_add_right->lZ,ae.getElem_take->l3,ad.card_subtype->l4,ad.card_eq_zero->l5,ac.sdiff_subset->l6,ac.card_eq_zero->l7,_root_.map_inv->l8,ae.prod_append->l9,ae.nodup_range->l_,ae.map_reverse->md,am.norm_mul_le->me,lt_trichotomy->mf,co.some.injEq->mg,ce.add_le_add->mh,ae.cons.injEq->mi,ac.card_range->mj,ce.cast_zero->mn,ae.drop_drop->mo,min_eq_left->mq,U.rpow_mul->mu,ce.add_zero->mw,ae.map_take->mx,ae.map_drop->my,ac.sum_comm->mz,one_le_div->mA,U.sqrt_sq->mB,U.sq_sqrt->mD,ce.one_pos->mE,ce.le_ceil->mF,ce.cast_le->mG,ac.mem_Icc->mH,bN.val_sub->mI,ce.sub_le->mJ,ae.map_id->mK,am.reduceCyclically.conj_conjugator_reduceCyclically->mL,am.reduceCyclically.reduce_flatten_replicate_succ->mM,ce.descFactorial_eq_factorial_mul_choose->mN,tendsto_rpow_atTop_of_base_gt_one->mO,ac.card_sdiff_add_card_eq_card->mP,ae.rotate_eq_drop_append_take->mQ,isOfFinOrder_iff_pow_eq_one->mR,Function.iterate_add_apply->mS,fU.Tendsto.const_mul_atTop->mT,ae.IsChain.imp_of_mem_imp->mU,ac.sdiff_union_of_subset->mV,ae.pairwise_iff_getElem->mW,ae.map_getElem_finRange->mX,isOfFinOrder_of_finite->mY,ae.idxOf_lt_length_iff->mZ,ae.getElem?_eq_getElem->m0,am.IsReduced.reduce_eq->m1,ce.eq_zero_of_le_zero->m2,Function.iterate_zero->m3,ac.mem_range_succ_iff->m4,ae.map_eq_append_iff->m5,ae.length_eq_one_iff->m6,ae.isChain_singleton->m7,ae.getElem_cons_succ->m8,ae.rotate_cons_succ->m9,ad.equivFinOfCardEq->m_,ci.symm_apply_apply->na,U.rpow_def_of_pos->nb,ce.lt_mul_div_succ->nc,ce.ceil_lt_add_one->nd,ce.add_sub_cancel'->ne,ae.length_dropLast->nf,pow_le_pow_right₀->ng,not_false_eq_true->nh,fT.ncard_le_ncard->ni,ae.toFinset_range->nj,ae.mem_map_of_mem->nk,ae.map_congr_left->nl,ae.length_flatten->nn,ae.getElem_rotate->no,ae.getElem_of_mem->np,ci.Perm.mul_apply->nq,ae.sum_replicate->nr,ae.le_sum_of_mem->ns,ae.append_of_mem->nt,ac.sum_eq_single->nu,ae.sum_cons->nv,ci.injective->nw,am.toWord->nz,ac.card->N,gj.mpr->R,gj.mp->W,bi.property->nE,ae.prod->nF,ae.reverse->nG,ae.dropLast->nH,ae.toFinset->nI,ae.getLast->nJ,ae.head->nK,gp.inv->K,Trans.trans->E8
section
namespace OMA.R_mo_55737_R1
open OMA.S_mo_55737 Classical Filter
def H1:Prop:=Πδ:U,0<δ->δ<1/2->∃A:ce,∀ᶠ n:ce in f',
    let L:=((je (bN 2×cs) (n+1)).preimage
      ix.injOn).toFinset.filter λw:F=>b8 (w*w)=2*(n+1)
    let ww:=L.powersetCard ⌈(3:U)^(((1:U)/2-δ)*n)⌉₊;let oq:=λT:ac F=>∃l:ae F,O l<=A/\ nF l≠1/\ b8 (nF l)<=n/\Πx∈l,∃r∈T,∃g:F,x=g*r*K g\/x=g*K r*K g
    N ww<2*(ww.filter (λnP:ac F=>ΠT⊆nP,¬noShort (jg (T:fT F)) n->oq T)).card
def H2:Prop:=Πδ:U,0<δ->δ<1/2->ΠA:ce,∀ᶠ n:ce in f',
    let L:=((je (bN 2×cs) (n+1)).preimage
      ix.injOn).toFinset.filter λw:F=>b8 (w*w)=2*(n+1)
    let ww:=L.powersetCard ⌈(3:U)^(((1:U)/2-δ)*n)⌉₊;let oq:=λT:ac F=>∃l:ae F,O l<=A/\ nF l≠1/\ b8 (nF l)<=n/\Πx∈l,∃r∈T,∃g:F,x=g*r*K g\/x=g*K r*K g
    N ww<2*(ww.filter (λnP:ac F=>∃D⊆nP,2*N D<=N nP/\¬oq (nP\D))).card
lemma e (n:ce):∃nS:dp F,nS.Normal/\noShort nS n/\gi (attainable n) (relationCount nS n):=by have CX:{w:F|b8 w=n+1}.Finite:=(je (bN 2×cs) (n+1)).preimage ix.injOn;have Dc:gn (attainable n):=(by refine⟨{w:F|b8 w=n+1}.ncard,?_⟩;rintro _ ⟨nS,_,_,rfl⟩;exact ni (λ_ hw=>hw.2) CX);have rc:(attainable n).Nonempty:=(by refine⟨_,⊥,inferInstance,?_,rfl⟩;intro w hw _;exact W dp.mem_bot hw);obtain⟨_,CS⟩:=Dc.exists_isGreatest_of_nonempty rc;obtain⟨nS,hK,p6,Η⟩:=CS.1;exact⟨nS,hK,p6,Η.symm▸CS⟩
lemma b (n:ce)(T:ac F)
(cg:Πw∈T,b8 w=n+1):N T<=relationCount (jg (T:fT F)) n:=by have CX:{w:F|b8 w=n+1}.Finite:=(je (bN 2×cs) (n+1)).preimage ix.injOn;rw[<-fT.ncard_coe_finset,relationCount];apply ni _ (CX.subset λ_ hw=>hw.2);exact λw hw=>⟨dp.subset_normalClosure hw,cg w hw⟩
lemma d {α:Type*}{s u v:ac α}
(hu:N s<2*N u)(hv:N s<2*N v)(AC:u⊆s)(Ay:v⊆s):∃x∈u,x∈v:=by
 classical
 have yW:=c8 (ac.union_subset AC Ay);have B4:=ac.card_union_add_card_inter u v;have rD:0< N (u∩v):=(by omega);obtain⟨x,hx⟩:=io.mp rD;exact⟨x,W ac.mem_inter hx⟩
lemma c (f:ce->ce)
(h:Πδ:U,0<δ->δ<1/2->∀ᶠ n:ce in f',(3:U)^(((1:U)/2-δ)*n)<=2*(f n:U)):Πε:U,0<ε->kw (λn:ce=>(f n:U)/(3:U)^(((1:U)/2-ε)*n)) f' f':=by intro ε hε;let δ:=min (ε/2) (1/4);have vU:0<δ:=lt_min (by positivity) (by norm_num);have CQ:δ<ε:=jH (la _ _) (by linarith);have Δ:δ<1/2:=jH (k7 _ _) (by norm_num);have yq:kw (λn:ce=>(ε-δ)*(n:U)) f' f':=mT (R sub_pos CQ) kE;have Er:kw (λn:ce=>(3:U)^((ε-δ)*n)) f' f':=(mO 3 (by norm_num)).comp yq;apply tendsto_atTop_mono' _ _ (Er.atTop_div_const (by norm_num:(0:U)<2));filter_upwards[h δ vU Δ]with n hn;change(3:U)^((ε-δ)*n)/2<=(f n:U)/_;apply(iI (by positivity)).2;rw[kN,<-jP (by norm_num:(0:U)<3)];apply(jO (by norm_num:(0:U)<2)).2;rw[show (ε-δ)*(n:U)+(1/2-ε)*n=(1/2-δ)*n by ring];linarith
theorem main:H1->H2->type_of%@OMA.S_mo_55737.main:=by intro qz sf;choose nS hK using e;refine⟨nS,hK,c _ ?_⟩;intro δ CA oM;obtain⟨A,hA⟩:=qz δ CA oM;filter_upwards[hA,sf δ CA oM A]with n p7 sU;obtain⟨nP,vK,ub⟩:=d p7 sU (kV ..) (kV ..);obtain⟨Ea,witness⟩:=a7.mp vK;obtain⟨_,D,Bw,tu,uh⟩:=a7.mp ub;have hR:=iQ.mp Ea;let T:=nP\D;have vl:T⊆nP:=l6;have p6:noShort (jg (T:fT F)) n:=(by by_contra o';exact uh (witness T vl o'));have cg:Πw∈T,b8 w=n+1:=(by intro w hw;have rU:=hR.1 (vl hw);have r_:=W (j4 (a:=w) _) (W a7 rU).1;exact r_);have BX:=b n T cg;have yd:=(hK n).2.2.2 (show relationCount (jg (T:fT F)) n∈ attainable n from ⟨_,inferInstance,p6,rfl⟩);have CL:N T+N D=N nP:=mP Bw;have vv:N nP<=2*relationCount (nS n) n:=(by omega);rw[hR.2]at vv;exact(mF _).trans (by exact_mod_cast vv)
end OMA.R_mo_55737_R1
end
section
section
namespace OMA.R_mo_55737_R1_H1_R1
open OMA.S_mo_55737 Classical Filter
def H1:Prop:=
  Πδ:U,0<δ->δ<1/2->ΠnS:ce,∀ᶠ n:ce in f',
    let L:=((je (bN 2×cs) (n+1)).preimage
      ix.injOn).toFinset.filter λw:F=>b8 (w*w)=2*(n+1)
    let ww:=L.powersetCard ⌈(3:U)^(((1:U)/2-δ)*n)⌉₊;let pl:=λ(T:ac F) (l:ae F)=>Πx∈l,∃r∈T,∃g:F,x=g*r*K g\/x=g*K r*K g;let C6:=λ(T:ac F) (l:ae F)=>pl T l/\Πl':ae F,pl T l'->nF l'=nF l->O l<=O l'
    N ww<2*(ww.filter (λnP:ac F=>ΠT⊆nP,Πl:ae F,1<=O l->O l<=nS->C6 T l->δ*((n:U)+1)*(O l:U)<=(b8 (nF l):U))).card
def H2:Prop:=
  Πα:U,0<α->∃nS t6:ce,∃c:U,0<c/\
    Π(n:ce),t6<=n->Π(T:ac F),let pl:=λ(l:ae F)=>Πx∈l,∃r∈T,∃g:F,x=g*r*K g\/x=g*K r*K g
      let C6:=λ(l:ae F)=>pl l/\Πl':ae F,pl l'->nF l'=nF l->O l<=O l'
      (Πr∈T,b8 r=n+1/\ b8 (r*r)=2*(n+1))->(Πl:ae F,1<=O l->O l<=nS->C6 l->α*((n:U)+1)*(O l:U)<=(b8 (nF l):U))->Πl:ae F,1<=O l->C6 l->c*((n:U)+1)*(O l:U)<=(b8 (nF l):U)
lemma au (h:F)(l:ae F):nF (l.map λx=>h*x*K h)=h*nF l*K h:=by
 induction l with
  |nil=>simp
  |cons a t ih=>simp only[ks,iG,ih];group
lemma d (l:ae F):nF ((nG l).map gp.inv)=K (nF l):=by
 induction l with
  |nil=>simp
  |cons a t ih=>simp only[ae.reverse_cons,k5,lU,l9,iG,lf,jZ,ih,kk]
lemma c (T:ac F){w:F}
(hw:w∈ jg (T:fT F)):∃l:ae F,nF l=w/\Πx∈l,∃r∈T,∃g:F,x=g*r*K g\/x=g*K r*K g:=by
 let S:dp F:=
  { carrier:={u:F|∃l:ae F,nF l=u/\ Πx∈l,∃r∈T,∃g:F,x=g*r*K g\/x=g*K r*K g}
    one_mem':=⟨[],rfl,by simp⟩
    mul_mem':=(by
       rintro a b ⟨tm,rfl,sk⟩ ⟨zp,rfl,sd⟩;refine⟨tm++zp,l9,λx hx=> ?_⟩;rcases W f3 hx with hx|hx
       ·exact sk x hx
       ·exact sd x hx)
    inv_mem':=(by
       rintro a ⟨l,rfl,hl⟩;refine⟨(nG l).map gp.inv,d l,λx hx=> ?_⟩;rcases W d1 hx with ⟨y,hy,rfl⟩;rcases hl y (W ae.mem_reverse hy)with ⟨r,hr,g,rfl|rfl⟩
       ·exact⟨r,hr,g,a5 (by group)⟩
       ·exact⟨r,hr,g,a8 (by group)⟩)}
 have w_:S.Normal:=(by
    constructor;rintro n ⟨l,rfl,hl⟩ h;refine⟨l.map (λx=>h*x*K h),au h l,λx hx=> ?_⟩;rcases W d1 hx with ⟨y,hy,rfl⟩;rcases hl y hy with ⟨r,hr,g,rfl|rfl⟩
    ·exact⟨r,hr,h*g,a8 (by group)⟩
    ·exact⟨r,hr,h*g,a5 (by group)⟩)
 have um:(T:fT F)⊆(S:fT F):=(by intro r hr;refine⟨[r],lP,λx hx=> ?_⟩;rw[W jh hx];exact⟨r,hr,1,a8 (by group)⟩);have CB:jg (T:fT F)<=S:=dp.normalClosure_le_normal um;exact CB hw
lemma b (T:ac F){w:F}
(hw:w∈ jg (T:fT F))(rc:w≠1):∃l:ae F,1<=O l/\ nF l=w/\(Πx∈l,∃r∈T,∃g:F,x=g*r*K g\/x=g*K r*K g)/\Πl':ae F,(Πx∈l',∃r∈T,∃g:F,x=g*r*K g\/x=g*K r*K g)->nF l'=nF l->O l<=O l':=by have rn:∃k:ce,∃l:ae F,O l=k/\ nF l=w/\ Πx∈l,∃r∈T,∃g:F,x=g*r*K g\/x=g*K r*K g:=(by obtain⟨l,on,om⟩:=c T hw;exact⟨O l,l,rfl,on,om⟩);obtain⟨l,cg,on,om⟩:=f9 rn;have nZ:1<=O l:=(by by_contra h0;have AV:O l=0:=(by omega);have x9:l=[]:=jw AV;rw[x9,lf]at on;exact rc on.symm);refine⟨l,nZ,on,om,?_⟩;intro l' vT ED;rw[cg];exact gF rn ⟨l',rfl,E8 ED on,vT⟩
theorem main:H1->H2->OMA.R_mo_55737_R1.H1:=by intro h1 h2 δ CA oM;obtain⟨nS,t6,c,hc,vQ⟩:=h2 δ CA;refine⟨⌊1/c⌋₊,?_⟩;filter_upwards[h1 δ CA oM nS,fU.eventually_ge_atTop t6]with n hR hn;refine gA hR (g5 2 (c8 ?_));intro nP v5;obtain⟨r7,v7⟩:=a7.mp v5;refine R a7 ⟨r7,?_⟩;have uo:=(W iQ r7).1;intro T vl xk;unfold noShort at xk;push fg at xk;obtain⟨w,ua,sP,vD⟩:=xk;obtain⟨l,nZ,on,om,ξ⟩:=b T ua vD;have vZ:Πr∈T,b8 r=n+1/\ b8 (r*r)=2*(n+1):=(by intro r hr;have Db:=a7.mp (uo (vl hr));have cg:b8 r=n+1:=W (j4 (a:=r) _) Db.1;exact⟨cg,Db.2⟩);have BS:=vQ n hn T vZ (v7 T vl) l nZ ⟨om,ξ⟩;have wg:(b8 (nF l):U)<=(n:U):=(by rw[on];exact_mod_cast sP);have wX:(0:U)<(n:U)+1:=(by positivity);have yR:c*(O l:U)<=1:=(by nlinarith);have rB:(O l:U)<=1/c:=(iI hc).2 (by linarith);have vL:O l<=⌊1/c⌋₊:=ce.le_floor rB;exact⟨l,vL,by rwa[on],by rwa[on],om⟩
end OMA.R_mo_55737_R1_H1_R1
end
section
open OMA.S_mo_55737 FreeGroup Filter
noncomputable section
namespace Astra
abbrev A:=bN 2×ce
abbrev G:=am A
abbrev nN:=ae (A×cs)
abbrev nM:=ae (bN 2×cs)
def rename (f:A->A)(w:nN):nN:=w.map λx=>(f x.1,x.2)
def o (w:nN):nM:=w.map λx=>(x.1.1,x.2)
def d (a:A)(w:nN):=w.countP λx=>x.1==a
@[simp] lemma nS (u v:nN):o (u++v)=o u++o v:=k5
@[simp] lemma dg (a:A)(b:cs)(w:nN):o ((a,b)::w)=(a.1,b)::o w:=rfl
@[simp] lemma b (w:nN):O (o w)=O w:=iD _
@[simp] lemma j (a:A)(u v:nN):d a (u++v)=d a u+d a v:=ae.countP_append
@[simp] lemma m (a x:A)(b:cs)(w:nN):d a ((x,b)::w)=d a w+if x=a then 1 else 0:=by simp[d,ae.countP_cons]
@[simp] lemma xg (a:A):d a []=0:=rfl
@[simp] lemma B (w:nN):o (c4 w)=c4 (o w):=by simp[o,c4,md,g6]
@[simp] lemma dd (a:A)(w:nN):d a (c4 w)=d a w:=by
 induction w with
  |nil=>rfl
  |cons x w ih=>rw[invRev_cons,j,ih];rcases x with ⟨x,b⟩;change d a w+d a [(x,!b)]=_;simp
inductive i:ae nN->G->Prop where
| nil:i [] 1
| cons {t z} (u:nN) (g:G):i t z->i (u::t) (g*mk u*K g*z)
lemma i.change {s:ae nN}{z:G}(h:i s z)(f:A->A):i (s.map (rename f)) (am.map f z):=by
 induction h with
  |nil=>rw[_root_.map_one];exact .nil
  |cons u g _ ih=>simp only[ks,k0,l8,am.map.mk];exact .cons _ _ ih
def fi (T:ac F)(l:ae F):=Πx∈l,∃r∈T,∃g:F,x=g*r*K g\/x=g*K r*K g
def eJ (T:ac F)(w:nN):=∃r∈T,o w=nz r\/o w=c4 (nz r)
structure Y (T:ac F)(k:ce)(s:ae nN)(w:nN):Prop where
  eH:i s (mk w)
  J:O s=k
  I:Πu∈s,eJ T u
  bound:Πa,d a (w++s.flatten)<=2
lemma C (u:nM)(n:ce):∃w:nN,o w=u/\Πa:A,d a w<=1/\(d a w≠0->n<=a.2/\a.2<n+O u):=by
 induction u generalizing n with
  |nil=>exact ⟨[],rfl,by simp⟩
  |cons x u ih=>
   obtain⟨w,hw,h⟩:=ih (n+1);refine⟨((x.1,n),x.2)::w,by rw[dg,hw],λa=> ?_⟩;specialize h a;rw[m,jJ];split
   ·next he=>subst a;simp only at h;omega
   ·omega
lemma eP (T:ac F)(l:ae F)(hf:fi T l)(n:ce):∃s w,Y T (O l) s w/\mk (o w)=nF l/\Πa:A,a.2<n->d a (w++s.flatten)=0:=by
 induction l generalizing n with
  |nil=>exact⟨[],[],⟨.nil,rfl,by simp,by simp⟩,rfl,by simp⟩
  |cons x l ih=>
   obtain⟨r,hr,g,hg⟩:=hf x (by simp);obtain⟨y,hy,he⟩:∃y:F,(y=r\/y=K r)/\x=g*y*K g:=(by
      rcases hg with h|h
      ·exact⟨r,.inl rfl,h⟩
      ·exact⟨K r,.inr rfl,h⟩)
   obtain⟨p,hp,bp⟩:=C (nz g) n;obtain⟨q,hq,bq⟩:=C (nz y) (n+O (nz g));obtain⟨s,w,c,hw,bw⟩:=ih (λz hz=>hf z (by simp[hz])) (n+O (nz g)+O (nz y));refine⟨q::s,p++q++c4 p++w,⟨?_,by simp[c.J],?_,?_⟩,?_,?_⟩
   ·rw[<-gN,<-gN,<-gN,<-i7];exact .cons _ _ c.eH
   ·intro u hu;rcases W d_ hu with rfl|h
    ·refine⟨r,hr,?_⟩;rw[hq];rcases hy with rfl|rfl
     ·exact .inl rfl
     ·exact .inr (iU _)
    ·exact c.I _ h
   ·intro a;have b:=c.bound a;specialize bw a;specialize bp a;specialize bq a;simp only[j',j,dd]at b bw⊢;omega
   ·simp only[nS,B,hp,hq,<-gN,<-i7,iH,hw,iG,he]
   ·intro a ha;specialize bw a;specialize bp a;specialize bq a;simp only[j',j,dd]at bw⊢;omega
def V (x y a:A):=if a=y then x else a
lemma eB (x y a:A)(w:nN):d a (rename (V x y) w)<=d a w+(if a=x then d y w else 0):=by
 induction w with
  |nil=>simp[rename]
  |cons p w ih=>rcases p with ⟨z,b⟩;change d a ((V x y z,b)::rename (V x y) w)<=_;simp only[m,V]at*;split_ifs at*<;>first|omega|grind
lemma eM {x y:A}(h:x.1=y.1)(w:nN):o (rename (V x y) w)=o w:=by
 simp only[o,rename,jT,ae.map_inj_left,kL,V];intro z _;split
 ·next e=>rw[h,e]
 ·rfl
lemma eg {T k s w u}(c:Y T k s w)(h:Red.Step (o w) u):∃s' w',Y T k s' w'/\o w'=u:=by
 generalize he:o w=v at h;cases h with
  | @not l r a b=>
   obtain⟨p,t,rfl,hp,ht⟩:=m5.mp he;cases t with
    |nil=>contradiction
    |cons z t=>
     cases t with
      |nil=>simp at ht
      |cons z' t=>
       rcases z with ⟨x,d⟩;rcases z' with ⟨y,e⟩;change(x.1,d)::(y.1,e)::o t=_ at ht;simp only[mi,lb]at ht;obtain⟨⟨hx,rfl⟩,⟨hy,rfl⟩,ht⟩:=ht;let f:=V x y;have pr:Πw,o (rename f w)=o w:=eM (E8 hx hy.symm);refine⟨s.map (rename f),rename f (p++t),⟨?_,by simp[c.J],?_,?_⟩,?_⟩
       ·have hc:=c.eH.change f;rw[am.map.mk]at hc;have oh:f y=f x:=(by simp[f,V]);simp only[k5,ks,oh,<-gN]at hc;have ee:mk ((f x,d)::(f x,!d)::rename f t)=mk (rename f t):=(by exact gt.sound (kY (L₁:=[]) (L₂:=rename f t) (x:=f x) (b:=d)));change i _ (mk (rename f p)*mk ((f x,d)::(f x,!d)::rename f t)) at hc;rw[ee,gN]at hc;simpa only[rename,k5]using hc
       ·intro v hv;obtain⟨z,hz,rfl⟩:=d1.mp hv;unfold eJ;rw[pr];exact c.I z hz
       ·intro a';have hh:rename f (p++t)++(s.map (rename f)).flatten=rename f ((p++t)++s.flatten):=(by simp[rename,ae.map_flatten];rfl);rw[hh];refine(eB x y a' _).trans ?_;have vy:=c.bound a';have EU:=c.bound y;simp only[j,m]at vy EU⊢;split
        ·next ha=>subst a';simp only[↓ kx]at vy EU;omega
        ·omega
       ·change o p=l at hp;rw[pr,nS,hp,ht]
lemma eX {T k s w}(c:Y T k s w):∃s' w',Y T k s' w'/\o w'=i6 (o w):=by
 sufficesΠt,Red (o w) t->∃s' w',Y T k s' w'/\o w'=t from this _ i6.red;intro t h;induction h with
  |refl=>exact ⟨s,w,c,rfl⟩
  |tail _ h ih=>obtain⟨s',w',c',rfl⟩:=ih;exact eg c' h
lemma r (a:A)(g:F)(w:nN)(hw:d a w=0):lift (λi=>if i=a then g else of i.1) (mk w)=mk (o w):=by change _=am.map i8 (mk w);rw[map_eq_lift,lift_mk,lift_mk];congr 1;apply R ae.map_inj_left;intro z hz;have h:z.1≠a:=(by intro e;obtain⟨p,t,he⟩:=nt hz;rcases z with ⟨i,b⟩;rw[he,j,m,show i=a from e]at hw;simp at hw);simp[h]
def dv (a:A)(p q:nM)(b:cs)(u:nN):=∃t v,u=t++(a,b)::v/\o t=p/\o v=q
lemma fA {a:A}{p q:nM}{b:cs}:∃φ:G→*F,(Πw,d a w=0->φ (mk w)=mk (o w))/\Πu,dv a p q b u->d a u<=1->φ (mk u)=1:=by let g:=K (mk p)*K (mk q);refine⟨lift (λi=>if i=a then(if b then g else K g)else of i.1),r _ _,?_⟩;rintro _ ⟨t,v,rfl,rfl,rfl⟩ hc;simp[j,m]at hc;have ht:d a t=0:=(by omega);have hv:d a v=0:=(by omega);rw[<-gN,show (a,b)::v=[(a,b)]++v from rfl,<-gN,k0,k0,r _ _ _ ht,r _ _ _ hv,lift_mk];cases b<;>simp[g,-gN,-i7]
lemma eL {T:ac F}{s z}(c:i s z)(φ:G→*F)
(I:Πu∈s,eJ T u)(a:A)
(h:Πu∈s,if d a u=0 then φ (mk u)=mk (o u)else φ (mk u)=1):∃l,fi T l/\ nF l=φ z/\ O l+O (s.filter λu=>d a u≠0)=O s:=by
 induction c with
  |nil=>exact ⟨[],by simp[fi],by simp,rfl⟩
  | @cons t z u g _ ih=>
   obtain⟨l,hl,he,hn⟩:=ih (λv hv=>I v (by simp[hv])) (λv hv=>h v (by simp[hv]));have hu:=h u (by simp);simp only[k0,l8];split at hu
   ·next hz=>
     refine⟨φ g*mk (o u)*K (φ g)::l,?_,by rw[iG,hu,he],by simp[hz]at hn⊢;omega⟩;intro x hx;rcases W d_ hx with rfl|hx
     ·obtain⟨r,hr,hp|hp⟩:=I u (by simp)
      ·exact⟨r,hr,φ g,.inl (by rw[hp,iH])⟩
      ·exact⟨r,hr,φ g,.inr (by rw[hp,<-i7,iH])⟩
     ·exact hl _ hx
   ·next hz=>exact ⟨l,hl,by simp[hu,he],by simp[hz]at hn⊢;omega⟩
lemma nP {α:Type}(u:ae (α×cs))(hr:IsReduced u)(he:c4 u=u):u=[]:=by
 induction u using ae.bidirectionalRec with
  |nil=>rfl
  |singleton x=>rcases x with ⟨a,b⟩;cases b<;>simp[c4]at he
  |cons_append x u y ih=>rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩;rw[invRev_cons,lV]at he;change(c,!d)::(c4 u++[(a,!b)])=_ at he;simp only[mi,lb]at he;obtain⟨h,he⟩:=he;have hm:c4 u=u:=ae.append_inj_left he (by simp);have EY:IsReduced (u++[(c,d)]):=hr.drop 1;have hu:u=[]:=ih (W e_ EY).1 hm;subst u;obtain⟨rfl,rfl⟩:=h;cases d<;>simp[lH]at hr
lemma eQ {u:nN}{s:ae nN}(a:A)(h:u∈s):d a u<=d a s.flatten:=by obtain⟨p,q,e⟩:=nt h;rw[e,ae.flatten_append,j',j,j];omega
lemma cY {u:nN}{s:ae nN}(a:A)(h:u∈s):d a u+d a (s.erase u).flatten=d a s.flatten:=by
 induction s with
  |nil=>simp at h
  |cons v t ih=>
   by_cases hv:v=u
   ·subst v;simp
   ·have h':=ih ((W d_ h).resolve_left (gz hv));rw[ae.erase_cons_tail (by simp[hv]),j',j',j,j];omega
structure M (T:ac F)(s:ae nN)(w:nN):Prop where
  J:Y T (O s) s w
  fu:Πl,fi T l->nF l=mk (o w)->O s<=O l
lemma dj {T s w}(m:M T s w){a p q b u v}
(hu:u∈s)(hv:c4 v∈s)
(cu:dv a p q b u)(cv:dv a p q b v)
(hr:IsReduced (o u)):fz:=by
 have D9:Πt,dv a p q b t->0<d a t/\o t=p++(a.1,b)::q:=(by rintro _ ⟨r,z,rfl,rfl,rfl⟩;simp);obtain⟨Ev,pX⟩:=D9 u cu;obtain⟨B8,D4⟩:=D9 v cv;have rc:u≠ c4 v:=(by intro he;have hi:c4 (o u)=o u:=(by conv=>rhs;rw[he,B,D4,<-pX]);have hn:=nP _ hr hi;simp[pX]at hn);have Az:c4 v∈s.erase u:=R (lO rc.symm) hv;have r1:=cY a hu;have ol:=cY a Az;rw[dd]at ol;have bd:=m.J.bound a;rw[j]at bd;obtain⟨φ,y',hk⟩:=fA (a:=a) (p:=p) (q:=q) (b:=b);have h:Πt∈s,if d a t=0 then φ (mk t)=mk (o t)else φ (mk t)=1:=(by
    intro t ht;split
    ·exact y' _ ‹_›
    ·next hn=>
      by_cases AE:t=u
      ·subst t;exact hk _ cu (by omega)
      by_cases AD:t=c4 v
      ·subst t;rw[<-i7,l8,hk _ cv (by omega),inv_one]
      have AO:=R (lO AE) ht;have pZ:=eQ a (R (lO AD) AO);omega)
 obtain⟨l,hl,he,hn⟩:=eL m.J.eH φ m.J.I a h;have CB:=m.fu l hl (he.trans (y' w (by omega)));have hm:u∈s.filter (λt=>d a t≠0):= R kg ⟨hu,by simp[Ev.ne']⟩;have hp:=ae.length_pos_of_mem hm;omega
open Finset
def c {α:Type}(w:ae α)(i d:ce):=(w.drop i).take d
lemma y_ {α:Type}(p u v:ae α):c (p++u++v) (O p) (O u)=u:=by simp[c]
lemma dY {α:Type}(w:ae (α×cs))(i d:ce)(h:i+d<=O w):c (c4 w) (O w-(i+d)) d=c4 (c w i d):=by simp only[c,c4,my,mx,iD,ae.drop_reverse,ae.take_reverse,jI];rw[show O w-(O w-(i+d))=i+d by omega,mq h,show i+d-d=i by omega,ae.drop_take,ce.add_sub_cancel_left]
structure Ag (d:ce) where
  f:nN->U
  lo:Πu,-1<=f u
  J:Πu,f (c4 u)=-f u
namespace Ag
variable {d:ce} (q:Ag d)
def val (u:nN):=∑i∈ d6 (O u-d),q.f (c u i (d+1))
lemma eS (w:nN):q.val (c4 w)=-q.val w:=by unfold val;rw[iA,<-sum_range_reflect,<-sum_neg_distrib];refine h_ rfl λi hi=> ?_;have h:=il.mp hi;rw[show O w-d-1-i=O w-(i+(d+1)) by omega,dY _ _ _ (by omega),q.J]
lemma ft (w:nN):-(O w:U)<=q.val w:=by unfold val;refine iq ?_ (e6 (s:=d6 (O w-d)) λi _=>q.lo _);simp
lemma fE (u v:nN):q.val u+q.val v-d<=q.val (u++v):=by let j:=O (u++v)-d-(O u-d)-(O v-d);have hj:j<=d:=(by unfold j;rw[iz];omega);let f:=λi=>q.f (c (u++v) i (d+1));have hu:∑i∈ d6 (O u-d),f i=q.val u:=(by apply h_ rfl;intro i hi;have h:=il.mp hi;unfold f c;rw[ae.drop_append_of_le_length (by omega),ae.take_append_of_le_length (by simp;omega)]);have hv:∑i∈ d6 (O v-d),f (O u-d+j+i)=q.val v:=(by apply h_ rfl;intro i hi;have h:=il.mp hi;have e:O u-d+j=O u:=(by unfold j;rw[iz];omega);simp[f,c,e,<-mo]);have hm:-(d:U)<=∑i∈ d6 j,f (O u-d+i):=(by refine iq ?_ (e6 λi _=>q.lo _);simpa using(show (j:U)<=d by exact_mod_cast hj));change _<=∑i∈ d6 (O (u++v)-d),f i;rw[show O (u++v)-d=O u-d+j+(O v-d) by unfold j;rw[iz];omega,sum_range_add,sum_range_add,hu,hv];linarith
lemma I (u v:nN):q.val (u++v)<=q.val u+q.val v+d:=by have h:=q.fE (c4 v) (c4 u);rw[<-lV,q.eS,q.eS,q.eS]at h;linarith
lemma fy (u v:nN)(hu:IsReduced u)(hv:IsReduced v):∃x t y,u=x++t/\v=c4 t++y/\IsReduced (x++y):=by
 induction u using ae.reverseRecOn generalizing v with
  |nil=>exact ⟨[],[],v,rfl,rfl,hv⟩
  |append_singleton u a ih=>
   by_cases h:IsReduced ((u++[a])++v)
   ·exact⟨_,[],v,(k6 _).symm,rfl,h⟩
   cases v with
    |nil=>simp[hu]at h
    |cons b v=>have hb:¬(a.1=b.1->a.2=b.2):=(by intro he;apply h;exact kR hu hv (by simpa using he));push fg at hb;obtain⟨x,t,y,hx,hy,hr⟩:=ih v (W e_ hu).1 (hv.drop 1);have e:c4 [a]=[b]:=(by rcases a with ⟨a,i⟩;rcases b with ⟨b,j⟩;cases i<;>cases j<;>simp_all only[ne_eq,not_true_eq_false,and_false,c4,ae.reverse_singleton,lU,cs.not_false,cs.not_true]);exact⟨x,t++[a],y,by simp[hx],by simp[lV,e,hy],hr⟩
lemma ei (x y:G):q.val (nz x)+q.val (nz y)-3*d<=q.val (nz (x*y)):=by
 obtain⟨a,t,b,hx,hy,hr⟩:=fy (nz x) (nz y) f7 f7;have e:x*y=a9 (a++b):=(by
    calc x*y=a9 (nz x)*a9 (nz y):=(by rw[iH,iH])
     _=_:=(by rw[hx,hy,<-gN,<-gN,<-i7,<-gN];group))
 rw[e,iW,hr.reduce_eq,hx,hy];have h:=q.I (c4 t) b;rw[q.eS]at h;linarith[q.I a t,q.fE a b]
lemma fm {s z}(h:i s z)(hr:Πu∈s,IsReduced u):(s.map q.val).sum<=q.val (nz z)+9*d*O s:=by
 induction h with
  |nil=>simp[val,toWord_one]
  | @cons t z u g _ ih=>specialize ih (λv hv=>hr v (by simp[hv]));have sk:=q.ei g (a9 u);rw[iW,(hr u (by simp)).reduce_eq]at sk;have sd:=q.ei (g*a9 u) (K g);rw[iU,q.eS]at sd;rw[ks,nv,jJ,iJ,kq];linarith[q.ei (g*a9 u*K g) z]
end Ag
open Classical
section
variable {m:ce}
def n {α:Type}(e:cs)(u:ae (α×cs)):=if e then c4 u else u
lemma S {α:Type}(e:cs)(u:ae (α×cs)):O (n e u)=O u:=by cases e<;>simp[n,iA]
def fh (r:bN m->F)(d:ce)(i:bN m)(t:ce)(j:bN m)(a:ce)(e:cs):=(j< i\/j=i/\a<t)/\c (nz (r i)) t d=n e (c (nz (r j)) a d)
def y (r:bN m->F)(d:ce)(i:bN m)(t:ce):=¬∃j a e,fh r d i t j a e
def Q (r:bN m->F)(d L:ce)(i:bN m):=N ((d6 (L-d)).filter (y r (d+1) i))
def fj (s:ae nN)(r:bN m->F)(d:ce)(v:nN):=∃u∈s,∃i:bN m,∃e:cs,∃t:ce,o (n e u)=nz (r i)/\t+(d+1)<=O u/\y r (d+1) i t/\v=n e (c (n e u) t (d+1))
lemma P (w:nN)(t d:ce):o (c w t d)=c (o w) t d:=by simp[c,o,my,mx]
lemma cX (u:nN)(t d:ce)(h:t+(d+1)<=O u):∃a b v,c u t (d+1)=(a,b)::v/\dv a ((o u).take t) ((o u).drop (t+1)) b u:=by
 have hl:0< O (u.drop t):=(by rw[kd];omega);generalize he:u.drop t=z at hl;cases z with
  |nil=>simp at hl
  |cons x z=>
   refine⟨x.1,x.2,z.take d,by simp[c,he],u.take t,z,?_,?_,?_⟩
   ·rw[<-he,jA]
   ·simp[o,mx]
   ·rw[<-mo];simp[o,<-my,he]
lemma E {T s w}(h:M T s w){u v:nN}(hu:u∈s)
(hv:v∈s){t d:ce}(hl:t+(d+1)<=O u)(hk:t+(d+1)<=O v)
(he:o u=o (c4 v))(hr:IsReduced (o u))
(hc:c u t (d+1)=c (c4 v) t (d+1)):fz:=by obtain⟨a,b,x,hx,cu⟩:=cX u t d hl;obtain⟨a',b',y,hy,cv⟩:=cX (c4 v) t d (by rwa[iA]);rw[hx,hy]at hc;simp only[mi,lb]at hc;obtain⟨⟨rfl,rfl⟩,_⟩:=hc;rw[<-he]at cv;exact dj h hu (v:=c4 v) (by rwa[jF]) cu cv hr
lemma l {α:Type}(w:ae α)(t d:ce)(h:t+d<=O w):O (c w t d)=d:=by simp[c];omega
lemma eh {T s w}(h:M T s w)(r:bN m->F)(d:ce)(v:nN)
(hv:fj s r d v)(hi:fj s r d (c4 v)):fz:=by
 obtain⟨x,hx,i,e,t,px,lx,nx,rfl⟩:=hv;obtain⟨y,hy,j,f,a,py,ly,ny,he⟩:=hi;generalize Φ:c (n e x) t (d+1)=u at he;generalize De:c (n f y) a (d+1)=z at he;have pu:=congrArg o Φ.symm;have pz:=congrArg o De.symm;rw[P,px]at pu;rw[P,py]at pz;have pe:u=n (e==f) z:=(by cases e<;>cases f<;>simp[n,jF]at he⊢;all_goals first|exact he|exact invRev_injective he|rw[<-he,jF]);have pp:c (nz (r i)) t (d+1)=n (e==f) (c (nz (r j)) a (d+1)):=(by rw[<-pu,<-pz,pe];cases (e==f)<;>simp[n]);have Ak:c (nz (r j)) a (d+1)=n (e==f) (c (nz (r i)) t (d+1)):=(by rw[pp];cases (e==f)<;>simp[n,jF]);have BH:¬(j< i\/j=i/\a<t):=λhh=>nx ⟨j,a,_,hh,pp⟩;have BG:¬(i<j\/i=j/\t<a):=λhh=>ny ⟨i,t,_,hh,Ak⟩;have ij:i=j:=(by omega);have ta:t=a:=(by omega);subst j a;by_cases ee:e=f
 ·subst f;have mm:c4 (o z)=o z:=(by simp[pz,n]at pp⊢;exact pp.symm);have hr:IsReduced (o z):=(by rw[pz];exact(f7.drop _).take _);have ze:=nP _ hr mm;have lz:=l (n e y) t (d+1) (by rwa[S]);rw[De,<-b,ze]at lz;simp at lz
 ·cases e<;>cases f<;>simp[n,-B]at ee px py Φ De pe
  ·exact E h hx hy lx ly (E8 px py.symm) (by rw[px];exact f7) (by rw[Φ,De,pe])
  ·exact E h hy hx ly lx (E8 py px.symm) (by rw[py];exact f7) (by rw[Φ,De,pe])
def ek (s:ae nN)(r:bN m->F)(d:ce):Ag d where
  f v:=(if fj s r d v then(1:U)else 0)-(if fj s r d (c4 v)then 1 else 0)
  lo v:=by split_ifs<;>norm_num
  J v:=by rw[jF];ring
lemma eW {T s w}(h:M T s w)(r:bN m->F)(d:ce)(u:nN)
(hu:u∈s)(i:bN m)(e:cs)(px:o (n e u)=nz (r i)):2*(Q r d (O u) i:U)-O u<=(ek s r d).val u:=by
 let q:=ek s r d;let f:=λt=>q.f (n e (c (n e u) t (d+1)));have hf:∑t∈ d6 (O u-d),f t=q.val u:=(by
    cases e
    ·rfl
    ·change∑t∈ d6 (O u-d),q.f (c4 (c (c4 u) t (d+1)))=_;simp only[q.J,sum_neg_distrib];have he:=q.eS u;unfold Ag.val at he;rw[iA]at he;rw[he,neg_neg];rfl)
 rw[<-show∑t∈ d6 (O u-d),f t=(ek s r d).val u from hf];refine iq (b:=∑t∈ d6 (O u-d),((if y r (d+1) i t then(2:U)else 0)-1)) ?_ ?_
 ·rw[j6,<-sum_filter,gG,gG,mj,iE,iE];unfold Q;have hn:((O u-d:ce):U)<=O u:=(by exact_mod_cast mJ _ _);linarith
 ·refine e6 λt ht=> ?_;split
  ·next hn=>have hv:fj s r d (n e (c (n e u) t (d+1))):=⟨u,hu,i,e,t,px,by have:=il.mp ht;omega,hn,rfl⟩;have hi:=eh h r d _ hv;simp[f,q,ek,hv,b3 hi];norm_num
  ·rw[zero_sub];exact q.lo _
end
def ea (nP:ac F)(nS L d:ce)(B:U):=Π(m:ce),m<=nS->Πr:bN m->F,e4 r->(Πi,r i∈nP)->B*m<=∑i,(Q r d L i:U)
lemma di {m:ce}(r:bN (m+1)->F)(d L:ce)(i:bN m):Q (r∘bN.castSucc) d L i=Q r d L i.castSucc:=by
 unfold Q;congr 1;apply filter_congr;intro t _;unfold y;apply ky;constructor
 ·rintro⟨j,a,e,h,he⟩;exact⟨j.castSucc,a,e,by simpa using h,he⟩
 ·rintro⟨j,a,e,h,he⟩;let k:bN m:=⟨j.val,by have:i.castSucc.val=i.val:=rfl;omega⟩;exact⟨k,a,e,by have:i.castSucc.val=i.val:=rfl;have:k.val=j.val:=rfl;omega,he⟩
lemma es {nP nS L d B}(g:ea nP nS L d B){m:ce}(hm:m<=nS)
(r:bN m->F)(hr:e4 r)(hs:Πi,r i∈nP)
(c:bN m->U)(hc:gd c)(hp:Πi,0<=c i):0<=∑i,c i*((Q r d L i:U)-B):=by
 induction m with
  |zero=>simp
  |succ m ih=>let b:=c (bN.last m);have h:=ih (by omega) (r∘bN.castSucc) (hr.comp (bN.castSucc_injective _)) (λi=>hs _) (λi=>c i.castSucc-b) (λi j DL=>sub_le_sub (hc (R bN.castSucc_le_castSucc_iff DL)) c7) (λi=> R lk (hc (bN.castSucc_lt_last i).le));simp only[di,sub_mul,j6,<-lw]at h;have hg:0<=∑i,((Q r d L i:U)-B):=(by rw[j6,gG,c6,im,iE,gO];exact R lk (g m.succ hm r hr hs));rw[bN.sum_univ_castSucc]at hg⊢;rw[j6]at hg;have hh:=kv (hp (bN.last m)) hg;unfold b at h;linarith
lemma eU (x:ae F):∃e:bN (N (nI x))≃↥(nI x),gd (λi=>x.count (e i).val):=by let f:=λi:↥(nI x)=>toLex (gk.toDual (x.count i.val),(nI x).equivFin i);let _:fQ ↥(nI x):=fQ.lift' f (by intro i j h;exact nw (nI x).equivFin (congrArg (λz=>(i9 z).2) h));let e:=(b4:ac ↥(nI x)).orderIsoOfFin (by simp:_=N (nI x));refine⟨E8 e.toEquiv (ci.subtypeUnivEquiv (λ_=>b6 _)),?_⟩;intro i j h;exact fd.Lex.monotone_fst (f (e i).val) (f (e j).val) (e.monotone h)
lemma fP {nP nS L d B}(g:ea nP nS L d B)(x:ae F)(hx:O x<=nS)
(hs:Πz∈x,z∈nP):∃(m:ce) (r:bN m->F) (f:F->U),B*O x<=(x.map f).sum/\Πz∈x,∃i,r i=z/\f z=Q r d L i:=by
 obtain⟨e,he⟩:=eU x;let r:=λi=>(e i).val;have hr:e4 r:=lT.comp (nw e);let f:=Function.extend r (λi=>(Q r d L i:U)) (λ_=>(0:U));have hf:Πi,f (r i)=Q r d L i:=λi=>hr.extend_apply _ _ _;refine⟨_,r,f,?_,?_⟩
 ·have hw:=es g (E8 x.toFinset_card_le hx) r hr (λi=>hs _ (W gL (nE (e i)))) (λi=>(x.count (r i):U)) (λi j DL=> R mG (he DL)) (λ_=>d9 _);simp only[<-hf,mul_sub,j6,<-ac.sum_mul]at hw;rw[sum_list_map_count,<-x.sum_toFinset_count_eq_length,ce.cast_sum,gO];simp only[iE];rw[sum_subtype _ (p:=λz=>z∈nI x) (λ_=>kB),sum_subtype (nI x) (p:=λz=>z∈nI x) (λ_=>kB),<-ci.sum_comp e,<-ci.sum_comp e (λz=>(x.count z.val:U)*f z.val)];exact W lk hw
 ·intro z hz;obtain⟨i,hi⟩:=e.surjective ⟨z,R gL hz⟩;have hh:r i=z:=congrArg b7 hi;exact⟨i,hh,by rw[<-hh,hf]⟩
lemma v {w:nN}(h:IsReduced (o w)):IsReduced w:=by unfold gw o at h;rw[ae.isChain_map]at h;exact h.imp (λ_ _ he e=>he (congrArg (λz:A=>z.1) e))
lemma et {T u}(h:eJ T u):IsReduced u:=by
 apply v;obtain⟨r,_,e|e⟩:=h
 ·rw[e];exact f7
 ·rw[e,<-iU];exact f7
lemma ee (s:ae nN)(f:nN->U)(L:ce):(s.map (λu=>2*f u-L)).sum=2*(s.map f).sum-L*(O s:U):=by
 induction s with
  |nil=>simp
  |cons u s ih=>simp only[ks,nv,jJ,iJ,kq,ih];ring
lemma fI {nP nS L d B}(g:ea nP nS L d B)(T:ac F)(hs:T⊆nP)
(hl:Πz∈nP,O (nz z)=L)
(l:ae F)(hk:O l<=nS)(hf:fi T l)
(hm:Πl',fi T l'->nF l'=nF l->O l<=O l'):(2*B-L-9*d)*O l<=(b8 (nF l):U):=by
 obtain⟨s₀,w₀,yu,En,_⟩:=eP T l hf 0;obtain⟨s,w,c,hw⟩:=eX yu;rw[<-iW,En]at hw;have ξ:M T s w:=⟨by rw[c.J];exact c,by rw[hw,iH,c.J];exact hm⟩;have hp:Πu∈s,∃z∈T,∃e:cs,o (n e u)=nz z:=(by
    intro u hu;obtain⟨z,hz,h|h⟩:=c.I _ hu
    ·exact⟨z,hz,false,h⟩
    ·exact⟨z,hz,true,by simp[n,h,jF]⟩)
 choose! a ha he using hp;obtain⟨m,r,f,Dh,hr⟩:=fP g (s.map a) (by rw[iD,c.J];exact hk) (by intro z hz;obtain⟨u,hu,rfl⟩:=d1.mp hz;exact hs (ha _ hu));let q:=ek s r d;have CB:(s.map (λu=>2*f (a u)-L)).sum<=(s.map q.val).sum:=(by refine ae.sum_le_sum λu hu=> ?_;obtain⟨i,hi,A7⟩:=hr (a u) (nk hu);obtain⟨e,pB⟩:=he _ hu;have len:=hl (a u) (hs (ha _ hu));rw[<-pB,b,S]at len;rw[A7,<-len];rw[<-hi]at pB;exact eW ξ r d u hu i e pB);rw[ee s (λu=>f (a u)) L]at CB;have ht:=q.fm c.eH (λu hu=>et (c.I _ hu));have DV:IsReduced w:=v (by rw[hw];exact f7);rw[iW,DV.reduce_eq,c.J]at ht;have hv:=q.ft (c4 w);rw[q.eS,iA,<-b,hw]at hv;rw[jT,iD,c.J]at Dh;rw[c.J]at CB;unfold b8;change B*O l<=(s.map (λu=>f (a u))).sum at Dh;linarith
section
abbrev H:=bN 2×cs
def fe (x:H):H:=(x.1,!x.2)
def x (w:nM)(i:ce):=w[i]?.getD (0,true)
lemma e {w:nM}{i:ce}(h:i< O w):x w i=w[i]:=by rw[x,m0 h];rfl
lemma T {w:nM}{t d i b:ce}(h:i+b<=d):c (c w t d) i b=c w (t+i) b:=by simp only[c,ae.drop_take,mo,ae.take_take,mq (show b<=d-i by omega)]
lemma dk {w:nM}{t a d:ce}(hr:IsReduced w)(ha:a<t)
(ht:t+d<=O w)(he:c w t d=c4 (c w a d)):a+d<=t:=by by_contra! hb;let p:=a+d-t;have hp:0<p:=(by unfold p;omega);have h:c4 (c w t p)=c w t p:=(by have hh:=dY (c w a d) (t-a) p (by rw[l _ _ _ (by omega)];unfold p;omega);rw[l _ _ _ (by omega),show d-(t-a+p)=0 by unfold p;omega,<-he,T (by unfold p;omega),T (by unfold p;omega),mw,show a+(t-a)=t by omega]at hh;exact hh.symm);have hn:=nP _ ((hr.drop t).take p) h;have hz:=l w t p (by unfold p;omega);rw[show c w t p=[] from hn]at hz;simp at hz;omega
lemma u {w:nM}{t d k:ce}(h:t+d<=O w)(hk:k<d):x (c w t d) k=x w (t+k):=by rw[e (by rwa[l _ _ _ h]),e (by omega)];simp[c]
lemma dw {w:nM}{k:ce}(h:k< O w):x (c4 w) k=fe (x w (O w-1-k)):=by rw[e (by rwa[iA]),e (by omega)];simp[c4,fe,kQ]
variable {m L D b:ce}
abbrev en (m L:ce):=bN L×bN m×bN L×cs
abbrev q (m L D:ce):=bN m->bN D->co (en m L)
def eI (r:bN m->F)(b:ce)(c:q m L D):=Πi j,Πv∈c i j,v.1.val/b=j.val/\v.1.val+(2*b+1)<=L/\fh r (2*b+1) i v.1 v.2.1 v.2.2.1 v.2.2.2
def w (b:ce)(c:q m L D)(z:bN m×bN L):=¬∃j:bN D,(z.2.val-b)/b=j.val/\z.2.val>=b/\z.2.val+b<L/\c z.1 j≠none
def X (b:ce)(c:q m L D):=b4.filter (w b c)
lemma cU {x y b:ce}(hb:0<b)(h:x/b=y/b):x<y+b:=by have hx:=nc x hb;rw[h,mul_add,jZ,gO b (y/b)]at hx;have:=ce.div_mul_le_self y b;omega
lemma fk {r:bN m->F}(hl:Πi,O (nz (r i))=L)
{i j:bN m}{t a b:ce}{e:cs}(ht:t+(2*b+1)<=L)
(h:fh r (2*b+1) i t j a e):a+(2*b+1)<=L:=by have hh:=congrArg O h.2;rw[l _ _ _ (by rw[hl];exact ht),S]at hh;simp only[c,jI,kd,hl]at hh;omega
lemma dn (r:bN m->F)(hl:Πi,O (nz (r i))=L)
(hL:0<L)(hb:0<b)(hD:L<=D*b):∃c:q m L D,eI r b c/\N (X b c)<=∑i,(2*b+Q r (2*b) L i):=by
 let P:=λ(i:bN m) (j:bN D) (v:en m L)=>v.1.val/b=j.val/\v.1.val+(2*b+1)<=L/\ fh r (2*b+1) i v.1 v.2.1 v.2.2.1 v.2.2.2;let c:q m L D:=λi j=>if h:∃v,P i j v then some h.choose else none;refine⟨c,?_,?_⟩
 ·intro i j v hv;change P i j v;unfold c at hv;split at hv
  ·next h=>simpa[<-show h.choose=v from f4 hv]using h.choose_spec
  ·contradiction
 let oQ:=λi=>(d6 (L-2*b)).filter λt=>¬y r (2*b+1) i t;have o':Πi,N (oQ i)<=N (b4.filter (λk:bN L=>¬w b c (i,k))):=(by
    intro i;let f:ce->bN L:=λt=>if h:t+b<L then ⟨t+b,h⟩ else ⟨0,hL⟩;refine jb f ?_ ?_
    ·intro t ht;obtain⟨ht,hn⟩:=a7.mp ht;have D1:=il.mp ht;have hv:(f t).val=t+b:=(by simp[f,show t+b<L by omega]);obtain⟨k,a,e,hm⟩:=gv.mp hn;have ha:=fk hl (by omega) hm;let j:bN D:=⟨t/b,R (ce.div_lt_iff_lt_mul hb) (by omega)⟩;have he:∃v,P i j v:=⟨(⟨t,by omega⟩,k,⟨a,by omega⟩,e),rfl,by simp;omega,hm⟩;refine R a7 ⟨b6 _,λh=>h ⟨j,?_,?_,?_,?_⟩⟩
     ·simp[hv,j]
     ·simp[hv]
     ·simp only[hv];omega
     ·unfold c;rw[dif_pos he];simp
    ·intro t ht u hu he;have sk:=il.mp (W a7 ht).1;have sd:=il.mp (W a7 hu).1;simpa[f,show t+b<L by omega,show u+b<L by omega]using he)
 unfold X;rw[card_filter,<-univ_product_univ,sum_product];refine e6 λi _=> ?_;rw[<-card_filter];have h:=o' i;have e:=lG (s:=b4) (λk:bN L=>w b c (i,k));have e':=lG (s:=d6 (L-2*b)) (y r (2*b+1) i);rw[c6,im]at e;rw[mj]at e';unfold Q;unfold oQ at h;omega
end
section
def eF (x:H):{y:H//y≠fe x}≃bN 3:=
  m_ (by
    change a6 {y:H//¬y=fe x}=_;rw[jc,ad.card_subtype_eq]
    simp[H])
def er (x y:H):=if h:y≠fe x then eF x ⟨y,h⟩ else(0:bN 3)
def dW (u:nM)(k:ce):=er (x u (k-1)) (x u k)
lemma dA {u:nM}(h:IsReduced u){k:ce}(hk:k+1< O u):x u (k+1)≠fe (x u k):=by have hh:=d4.mp h k hk;rw[e hk,e (by omega)];intro he;rw[he]at hh;have rq:u[k].2= !u[k].2:=hh rfl;cases hb:u[k].2<;>simp[hb]at rq
variable {m L D b:ce}
def dR (b:ce)(c:q m L D)(r:bN m->F):(bN m->H)×(↥(X b c)->bN 3):=(λi=>x (nz (r i)) 0,λz=>dW (nz (r z.val.1)) z.val.2)
lemma fb {r s:bN m->F}(hr:Πi,O (nz (r i))=L)
(hs:Πi,O (nz (s i))=L){i j:bN m}{t a k:ce}{e:cs}
(ht:t+(2*b+1)<=L)(hm:fh r (2*b+1) i t j a e)
(hn:fh s (2*b+1) i t j a e)(hk:t<=k)(u8:k<t+(2*b+1))
(rj:Πp,p<L->(j< i\/j=i/\p<k)->x (nz (r j)) p=x (nz (s j)) p):x (nz (r i)) k=x (nz (s i)) k:=by
 have ha:=fk hr ht hm;have xt:k-t<2*b+1:=(by omega);have sk:=u (w:=nz (r i)) (t:=t) (by rw[hr];exact ht) xt;have sd:=u (w:=nz (s i)) (t:=t) (by rw[hs];exact ht) xt;rw[kT hk,hm.2]at sk;rw[kT hk,hn.2]at sd;rw[<-sk,<-sd];have Dq:=hm.1;cases e
 ·simp only[n,j9,↓ kx];rw[u (by rw[hr];exact ha) xt,u (by rw[hs];exact ha) xt];exact rj _ (by omega) (by omega)
 ·have lr:=l (nz (r j)) a (2*b+1) (by rw[hr];exact ha);have ls:=l (nz (s j)) a (2*b+1) (by rw[hs];exact ha);simp only[n,↓ kx];rw[dw (by rwa[lr]),dw (by rwa[ls]),lr,ls,u (by rw[hr];exact ha) (by omega),u (by rw[hs];exact ha) (by omega)];congr 1;refine rj _ (by omega) ?_;rcases Dq with hh|⟨rfl,hh⟩
  ·exact .inl hh
  ·have hd:=dk (w:=nz (r j)) f7 hh (by rw[hr];exact ht) hm.2;omega
lemma eY {c:q m L D}(hb:0<b){r s:bN m->F}
(hr:Πi,O (nz (r i))=L)(hs:Πi,O (nz (s i))=L)
(fr:eI r b c)(fs:eI s b c)
(he:dR b c r=dR b c s):r=s:=by
 funext i;induction i using(wellFounded_lt (α:=bN m)).induction with
  |h i bl=>apply ix;apply gx (E8 (hr i) (hs i).symm);intro k hk u8;rw[<-e hk,<-e u8];have kl:k<L:=(by rwa[hr]at hk);clear hk u8;induction k using ik with
  |h k ih=>
   by_cases h:w b c (i,⟨k,kl⟩)
   ·cases k with
     |zero=>exact jq (congrArg i8 he) i
     |succ k=>have sk:=dA (u:=nz (r i)) f7 (k:=k) (by rw[hr];exact kl);have sd:=dA (u:=nz (s i)) f7 (k:=k) (by rw[hs];exact kl);have Dq:=ih k (by omega) (by omega);have hd:dW (nz (r i)) (k+1)=dW (nz (s i)) (k+1):=jq (congrArg kA he) ⟨(i,⟨k+1,kl⟩),R a7 ⟨b6 _,h⟩⟩;simp only[dW,ce.add_sub_cancel,Dq]at hd;rw[Dq]at sk;unfold er at hd;rw[dif_pos sk,dif_pos sd]at hd;exact congrArg b7 (nw (eF (x (nz (s i)) k)) hd)
   ·obtain⟨j,hj,hk,_,hc⟩:=gv.mp h;change(k-b)/b=j.val at hj;change b<=k at hk;cases hv:c i j with
     |none=>exact(hc hv).elim
     |some v=>
      have DD:v∈c i j:=hv;obtain⟨Eu,ht,hm⟩:=fr i j v DD;have sk:=cU hb (E8 Eu hj.symm);have sd:=cU hb (E8 hj Eu.symm);refine fb hr hs ht hm (fs i j v DD).2.2 (by omega) (by omega) ?_;intro p hp CB;rcases CB with DJ|⟨Η,DJ⟩
      ·rw[bl _ DJ]
      ·rw[Η];exact ih p DJ hp
end
def L (n:ce):ac F:=
  ((je (bN 2×cs) (n+1)).preimage
      ix.injOn).toFinset.filter λw:F=>b8 (w*w)=2*(n+1)
lemma dy {n:ce}{r:F}(hr:r∈L n):O (nz r)=n+1:=W (j4 (a:=r) _) (W a7 hr).1
lemma ch (x:H)(n:ce):∃f:(bN n->bN 3)->nM,e4 f/\Πa,O (f a)=n/\IsReduced (x::f a):=by
 induction n generalizing x with
  |zero=>exact⟨λ_=>[],λ_ _ _=>fX.elim _ _,λ_=>⟨rfl,.singleton⟩⟩
  |succ n ih=>
   choose f hi hf using ih;let y:=λa:bN (n+1)->bN 3=>(eF x).symm (a 0);refine⟨λa=>(y a).val::f (y a).val (a∘ iN),?_,?_⟩
   ·intro a b he;obtain⟨sk,sd⟩:=kt he;have ha:a 0=b 0:=nw (eF x).symm (gX sk);have hh:a∘ iN=b∘ iN:=hi (y b).val (by rw[sk]at sd;exact sd);funext i;refine lE ha (λj=>jq hh j) i
   ·intro a;obtain⟨hl,hr⟩:=hf (y a).val (a∘ iN);refine⟨by rw[jJ,hl],R lH ⟨?_,hr⟩⟩;have hy:=nE (y a);generalize(y a).val=z at*;intro he;by_contra hn;exact hy (iO he.symm (by change z.2= !x.2;cases hx:x.2<;>cases hz:z.2<;>simp[hx,hz]at hn⊢))
lemma fc (u:nM)(hr:IsReduced u):∃x:H,IsReduced ((x::u)++(x::u)):=by
 have ex:Πy z:H,∃x:H,(x.1=y.1->x.2=y.2)/\(z.1=x.1->z.2=x.2):=(by decide);obtain⟨x,hx,hy⟩:=ex (u.head?.getD (0,true)) (u.getLast?.getD (0,true));have h:IsReduced (x::u):=(by
    cases u with
     |nil=>exact .singleton
     |cons z t=>exact R lH ⟨hx,hr⟩)
 refine⟨x,kR h h ?_⟩;intro a ha b hb;have D8:x=b:=(by simpa using hb);subst b;cases u with
  |nil=>have Ed:x=a:=(by simpa using ha);simp[Ed]
  |cons z t=>have he:(z::t).getLast? =some a:=(by simpa using ha);rw[he]at hy;exact hy
lemma z (n:ce):3^n<=N (L n):=by
 obtain⟨f,hi,hf⟩:=ch (0,true) n;choose x hx using λa=>fc (f a) ((hf a).2.drop 1);let g:=λa=>mk (x a::f a);have he:Πa,nz (g a)=x a::f a:=λa=>(by unfold g;rw[iW];exact IsReduced.reduce_eq (W e_ (hx a)).1);have hg:e4 g:=(by intro a b yz;have t:=congrArg am.toWord yz;rw[he,he]at t;exact hi (kt t).2);have ν:b4.image g⊆L n:=(by
    refine R lM λa _=> R a7 ⟨?_,?_⟩
    ·apply R (j4 _);change O (nz (g a))=n+1;rw[he,jJ,(hf a).1]
    ·rw[b8,toWord_mul,he,(hx a).reduce_eq,iz,jJ,(hf a).1];omega)
 have h:=c8 ν;simpa[ja _ hg,jR]using h
lemma fq {M P m:ce}(hp:M<=P)(hm:m<=M):(P-m).choose (M-m)*P^m<=P.choose M*M^m:=by
 induction m with
  |zero=>simp
  |succ m ih=>
   specialize ih (by omega);have eq:=ce.add_one_mul_choose_eq (P-(m+1)) (M-(m+1));rw[show P-(m+1)+1=P-m by omega,show M-(m+1)+1=M-m by omega]at eq;have h:(M-m)*P<=(P-m)*M:=(by rw[ce.sub_mul,ce.sub_mul,gO M P];exact ce.sub_le_sub_left (g5 m hp) _);apply kH _ (show 0<P-m by omega)
   calc _=(P-m).choose (M-m)*P^m*((M-m)*P):=(by rw[lA,<-gE,eq];ring)
    _<=(P.choose M*M^m)*((P-m)*M):=k4 ih h
    _=_:=(by rw[lA];ring)
lemma df (P nM:ac F)(M:ce)(hp:M<=N P)(hU:nM⊆P):(N ((P.powersetCard M).filter (nM⊆·)):U)<=N (P.powersetCard M)*((M:U)/N P)^N nM:=by
 by_cases h:N nM<=M
 ·have CB:N ((P.powersetCard M).filter (nM⊆·))<=N ((P\nM).powersetCard (M-N nM)):=(by
     refine jb (λnP=>nP\nM) ?_ ?_
     ·intro nP hR;obtain⟨hR,ν⟩:=a7.mp hR;obtain⟨sk,sd⟩:=iQ.mp hR;exact R iQ ⟨sdiff_subset_sdiff sk (Subset.refl _),by rw[jx ν,sd]⟩
     ·intro nP hR S hS he;have a:=(W a7 hR).2;have b:=(W a7 hS).2;simpa[mV a,mV b]using congrArg (· ∪nM) he)
  rw[lJ,jx hU]at CB;by_cases h0:N nM=0
  ·rw[h0,pow_zero,jZ];exact_mod_cast card_filter_le _ _
  have nZ:0<(N P:U):=(by exact_mod_cast (show 0< N P by omega));rw[lJ,div_pow,<-kf];apply R (iI (by positivity));exact_mod_cast E8 (kJ _ CB) (fq hp h)
 ·have hh:((P.powersetCard M).filter (nM⊆·))= ∅ :=(by apply eq_empty_of_forall_notMem;intro nP hR;obtain⟨ha,hb⟩:=a7.mp hR;exact h ((c8 hb).trans_eq (W iQ ha).2));rw[hh,card_empty,mn];positivity
lemma p {α β:Type}(A:ac α)(S:ac β)(f:β->ac α)(M:U)
(h:Πa∈A,∃b∈S,a∈f b)(hf:Πb∈S,(N (f b):U)<=M):(N A:U)<=N S*M:=by have sk:= E8 (c8 (show A⊆S.biUnion f from λa ha=> R gM (h a ha))) iR;have sd:=e6 hf;rw[gG,iE]at sd;refine iq ?_ sd;exact_mod_cast sk
def eG (m:ce)(d L:ce)(B:U)(r:bN m->F):=e4 r/\(∑i,(Q r d L i:U))<B*m
def s (P:ac F)(m d L:ce)(B:U):=((b4:ac (bN m->↥P)).image λf i=>(f i).val).filter (eG m d L B)
lemma k {P:ac F}{m d L:ce}{B:U}{r:bN m->F}:r∈s P m d L B↔(Πi,r i∈P)/\eG m d L B r:=by
 rw[s,a7,and_congr_left_iff];intro _;constructor
 ·intro h;obtain⟨f,_,rfl⟩:=d0.mp h;exact λi=>nE (f i)
 ·intro h;exact R d0 ⟨λi=>⟨r i,h i⟩,b6 _,rfl⟩
def nO (P:ac F)(M m d L:ce)(B:U):=(P.powersetCard M).filter λnP=>∃r:bN m->F,(Πi,r i∈nP)/\eG m d L B r
lemma dM (P:ac F)(M m d L:ce)(B:U)(hp:M<=N P):(N (nO P M m d L B):U)<=N (s P m d L B)*(N (P.powersetCard M)*((M:U)/N P)^m):=by
 refine p _ _ (λr=>(P.powersetCard M).filter (b4.image r⊆·)) _ ?_ ?_
 ·intro nP hR;obtain⟨h,r,hs,hr⟩:=a7.mp hR;refine⟨r,R k ⟨λi=>(W iQ h).1 (hs i),hr⟩,R a7 ⟨h,?_⟩⟩;exact R lM λi _=>hs i
 ·intro r hr;obtain⟨hs,hi,_⟩:=W k hr;have h:=df P (b4.image r) M hp (R lM λi _=>hs i);rwa[ja _ hi,c6,im]at h
lemma dB (P:ac F)(m L D b:ce)(B:U)
(hl:Πz∈P,O (nz z)=L)(hL:0<L)(hb:0<b)(hD:L<=D*b):(N (s P m (2*b) L B):U)<=((((L:U)*(m*(L*2))+1)^D)^m)*(4^m*3^(((2*b:ce)+B)*m)):=by
 let S:=s P m (2*b) L B;let a:=λc:q m L D=>S.filter λr=>eI r b c/\ (N (X b c):U)<=((2*b:ce)+B)*m;have tX:Πr∈S,Πi,O (nz (r i))=L:=λr hr i=>hl _ ((W k hr).1 i);have hc:(N (b4:ac (q m L D)):U)=(((L:U)*(m*(L*2))+1)^D)^m:=(by simp[q,en]);rw[<-hc];refine p S b4 a _ ?_ ?_
 ·intro r hr;obtain⟨c,hc,he⟩:=dn r (tX _ hr) hL hb hD;refine⟨c,b6 _,R a7 ⟨hr,hc,?_⟩⟩;have h:=(W k hr).2.2;have h':(N (X b c):U)<=↑(∑i,(2*b+Q r (2*b) L i)):=(by exact_mod_cast he);rw[sum_add_distrib,gG,c6,im,jl,iJ,ce.cast_mul,ce.cast_sum]at h';push_cast at h'⊢;linarith
 ·intro c _;by_cases h:(a c).Nonempty
  ·obtain⟨r,hr⟩:=h;have hd:=(W a7 hr).2.2;have hi:e4 (λz:↥(a c)=>dR b c z.val):=(by intro x y he;obtain⟨hx,fx,_⟩:=a7.mp (nE x);obtain⟨hy,fy,_⟩:=a7.mp (nE y);exact gX (eY hb (tX _ hx) (tX _ hy) fx fy he));have hn:N (a c)<=4^m*3^N (X b c):=(by simpa[H,jR]using kF _ hi);refine iq (b:=(4:U)^m*3^N (X b c)) (by exact_mod_cast hn) ?_;apply e9 _ (by positivity);rw[<-g8];exact j0 (by norm_num) hd
  ·rw[W not_nonempty_iff_eq_empty h,card_empty,mn];positivity
def nQ (δ:U)(n:ce):=⌈(3:U)^(((1:U)/2-δ)*n)⌉₊
def a (δ:U)(L:ce):=(1/2+3*δ/4)*L
lemma ep {δ:U}(CA:0<δ)(n:ce):nQ δ n<=N (L n):=by refine iq ?_ (z n);apply R ce.ceil_le;push_cast;rw[<-g8];exact j0 (by norm_num) (by nlinarith [d9 (α:=U) n])
lemma fB {δ:U}(hh:δ<1/2)(n:ce):(nQ δ n:U)/N (L n)<=2*3^(-((1/2+δ)*n)):=by have hp:(3:U)^n<=N (L n):=(by exact_mod_cast z n);have hx:=U.one_le_rpow (show (1:U)<=3 by norm_num) (kv (R lk hh.le) (d9 n));have h:(nQ δ n:U)<=2*3^((1/2-δ)*n):=(by unfold nQ;linarith[nd (show 0<=(3:U)^((1/2-δ)*n) by positivity)]);refine(div_le_div₀ (by positivity) h (by positivity) hp).trans ?_;rw[kf,<-g8,<-U.rpow_sub (by norm_num:(0:U)<3),show (1/2-δ)*(n:U)-n=-((1/2+δ)*n) by ring]
lemma dC (δ:U)(CA:0<δ)(nS D:ce):∀ᶠ n:ce in f',24*(4*((nS:U)+1))*(((n:U)+1)*(nS*((n+1:U)*2))+1)^D<=(3:U)^(δ/5*((n:U)+1)):=by have ht:kw (λn:ce=>(n:U)+1) f' f':=tendsto_atTop_mono (λ_=>le_add_of_nonneg_right zero_le_one) kE;have D1:=(tendsto_exp_mul_div_rpow_atTop ((2*D:ce):U) (e5 3*(δ/5)) (mul_pos (U.log_pos (by norm_num)) (by positivity))).comp ht;filter_upwards[D1.eventually (lI (24*(4*((nS:U)+1))*(2*nS+1)^D))]with n hn;change _<=ie (e5 3*(δ/5)*((n:U)+1))/((n:U)+1)^((2*D:ce):U) at hn;rw[g8]at hn;rw[nb (by norm_num:(0:U)<3),<-gE (e5 3)];refine iq ?_ (W (iI (by positivity:0<((n:U)+1)^(2*D))) hn);rw[pow_mul,gE (24*_),<-gW];apply e9 _ (by positivity);apply kS (by positivity);nlinarith[d9 (α:=U) n]
lemma fp (δ:U)(CA:0<δ):∃D:ce,∀ᶠ n:ce in f',∃b:ce,0<b/\n+1<=D*b/\((2*b:ce):U)<=δ/20*((n:U)+1):=by obtain⟨D,hD⟩:=exists_nat_gt (80/δ);have hd:0<(D:U):=lt_trans (by positivity) hD;have Ο:0<D:=(by exact_mod_cast hd);have hc:2/(D:U)<=δ/40:=(by rw[jO hd];linarith[W (div_lt_iff₀ CA) hD]);refine⟨D,?_⟩;filter_upwards[lI D]with n hn;refine⟨(n+1)/D+1,iZ _,(nc (n+1) Ο).le,?_⟩;have hu:((n+1:ce):U)/D>=1:=R (mA hd) (by exact_mod_cast show D<=n+1 by omega);have hq:(((n+1)/D:ce):U)<=((n+1:ce):U)/D:=ce.cast_div_le;have hh:=gY hc (show 0<=((n+1:ce):U) by positivity);rw[kN,kf]at hh;push_cast at hu hh hq⊢;linarith
def t (nS:ce):U:=1/(4*((nS:U)+1))
lemma fo {δ:U}(hh:δ<1/2){nS D n b m:ce}(hm:m<=nS)
(hb:((2*b:ce):U)<=δ/20*((n:U)+1))
(hn:24*(4*((nS:U)+1))*(((n:U)+1)*(nS*((n+1:U)*2))+1)^D<=(3:U)^(δ/5*((n:U)+1))):((((n:U)+1)*(m*((n+1:U)*2))+1)^D*(4*3^(((2*b:ce):U)+a δ (n+1))))*((nQ δ n:U)/N (L n))<=t nS:=by
 have hx:(((n:U)+1)*(m*((n+1:U)*2))+1)^D<=(((n:U)+1)*(nS*((n+1:U)*2))+1)^D:=(by gcongr);have he:(((2*b:ce):U)+a δ (n+1))+-((1/2+δ)*n)<=1-δ/5*((n:U)+1):=(by unfold a;push_cast;push_cast at hb;linarith);have hg:=j0 (by norm_num:(1:U)<=3) he;rw[jP (by norm_num:(0:U)<3),U.rpow_sub (by norm_num:(0:U)<3),U.rpow_one]at hg;let u:=(((n:U)+1)*(m*((n+1:U)*2))+1)^D;let v:=(((n:U)+1)*(nS*((n+1:U)*2))+1)^D;refine(e9 (fB hh n) (show 0<=u*(4*3^(((2*b:ce):U)+a δ (n+1))) by unfold u;positivity)).trans ?_
 calc _=8*u*((3:U)^(((2*b:ce):U)+a δ (n+1))*3^(-((1/2+δ)*n))):=(by unfold u;ring)
  _<=8*v*(3/(3:U)^(δ/5*((n:U)+1))):=lm (e9 hx (by norm_num)) hg (by positivity) (by unfold v;positivity)
  _<=_:=(by rw[<-kf,t];apply R (div_le_div_iff₀ (by positivity) (by positivity));unfold v;linarith)
lemma dL {δ:U}(CA:0<δ)(hh:δ<1/2){nS D n b m:ce}(hm:m<=nS)
(hp:0<b)(hD:n+1<=D*b)
(hb:((2*b:ce):U)<=δ/20*((n:U)+1))
(hn:24*(4*((nS:U)+1))*(((n:U)+1)*(nS*((n+1:U)*2))+1)^D<=(3:U)^(δ/5*((n:U)+1))):(N (nO (L n) (nQ δ n) m (2*b) (n+1) (a δ (n+1))):U)<=t nS*N ((L n).powersetCard (nQ δ n)):=by
 by_cases hz:m=0
 ·subst m;simp[nO,eG,t];positivity
 let B:=a δ (n+1);let p:=((n:U)+1)*(m*((n+1:U)*2))+1;let S:=N ((L n).powersetCard (nQ δ n));let z:=(nQ δ n:U)/N (L n);have ht:=dB (L n) m (n+1) D b B (λ_ h=>dy h) (iZ _) hp hD;rw[iJ,kq,U.rpow_mul_natCast (by norm_num:(0:U)<=3)]at ht;have hs:=fo hh hm hb hn;have uc:t nS<=1:=(by unfold t;rw[jO (by positivity)];linarith[d9 (α:=U) nS]);refine(dM (L n) (nQ δ n) m (2*b) (n+1) B (ep CA n)).trans ?_;refine(gY ht (by unfold z;positivity:0<=(S:U)*z^m)).trans ?_
 calc _=(p^D*(4*3^(((2*b:ce):U)+B))*z)^m*S:=(by unfold p z S;rw[gW,gW,gW];ring)
  _<=_:=(by refine gY ?_ (by positivity);exact E8 (pow_le_of_le_one (by positivity) (hs.trans uc) hz) hs)
lemma ez (P:ac F)(nS L d M:ce)(B:U)(hp:M<=N P)
(h:Πm≤nS,(N (nO P M m d L B):U)<=t nS*N (P.powersetCard M)):N (P.powersetCard M)<2*N ((P.powersetCard M).filter (λnP=>ea nP nS L d B)):=by let S:=P.powersetCard M;let Gd:=λnP=>ea nP nS L d B;have hb:(N (S.filter (λnP=>¬Gd nP)):U)<=N (d6 (nS+1))*(t nS*(N S:U)):=(by refine p _ _ (λm=>nO P M m d L B) _ ?_ (λm hm=>h m (W m4 hm));intro nP hR;obtain⟨hr,hn⟩:=a7.mp hR;unfold Gd ea at hn;push fg at hn;obtain⟨m,hm,r,hi,hs,hl⟩:=hn;exact⟨m,R m4 hm,R a7 ⟨hr,r,hs,hi,hl⟩⟩);rw[mj,iJ,kq,<-gE]at hb;have tu:((nS:U)+1)*t nS=1/4:=(by unfold t;field_simp);rw[tu]at hb;have nZ:(0:U)< N S:=(by unfold S;rw[lJ];exact_mod_cast ce.choose_pos hp);have hs:2*N (S.filter (λnP=>¬Gd nP))< N S:=(by exact_mod_cast(show 2*(N (S.filter (λnP=>¬Gd nP)):U)< N S by linarith));have he:=lG (s:=S) Gd;change N S<2*N (S.filter Gd);omega
end Astra
open Astra Finset Classical
theorem c:OMA.R_mo_55737_R1_H1_R1.H1:=by intro δ CA hh nS;obtain⟨D,hd⟩:=fp δ CA;filter_upwards[hd,dC δ CA nS D]with n h hn;obtain⟨b,hp,hD,hb⟩:=h;have hg:=ez (L n) nS (n+1) (2*b) (nQ δ n) (a δ (n+1)) (ep CA n) (λ_ hm=>dL CA hh hm hp hD hb hn);refine gA hg (g5 2 (c8 ?_));intro nP hR;obtain⟨hr,pd⟩:=a7.mp hR;refine R a7 ⟨hr,?_⟩;intro T hT l _ hk hm;have hi:=fI pd T hT (λ_ hz=>dy ((W iQ hr).1 hz)) l hk hm.1 hm.2;refine iq (gY ?_ (d9 (O l))) hi;unfold a;rw[iJ,kq];have ht:=kv CA.le (show 0<=(n:U)+1 by positivity);linarith
end
end
section
namespace HeliumH2
noncomputable section
open OMA.S_mo_55737 FreeGroup Classical
open Finset
open Real (sqrt log)
open Equiv (Perm swap)
open Equiv.Perm (SameCycle)
open Relation (ReflTransGen)
alias Zb:=Relation.ReflTransGen.single
alias Zd:=Relation.EqvGen.rel
alias Ze:=Relation.EqvGen.trans
alias Zf:=Relation.EqvGen.symm
alias Zg:=ap.sound
alias Zh:=ap.exact
alias Zi:=ap.out_eq
alias Zj:=ap.exists_rep
alias Zl:=ci.Perm.SameCycle.symm
alias Zm:=ci.Perm.SameCycle.refl
alias Zo:=ci.Perm.mul_apply
alias Zq:=ci.swap_apply_of_ne_of_ne
alias M:=ci.swap_apply_left
alias Zs:=ci.swap_apply_right
alias Zu:=ci.trans_apply
alias Zv:=ci.apply_symm_apply
alias Zx:=bi.ext
alias Zz:=congrArg
alias Z0:=Classical.choose_spec
alias Z4:=ce.mod_eq_of_lt
alias Z9:=Relation.ReflTransGen.refl
alias ZC:=ad.card_congr
alias ZF:=ae.cons_ne_nil
alias w:=ae.head_eq_getElem
alias ZH:=ae.head_mem
alias ZP:=ce.mod_lt
alias ZQ:=ac.mem_singleton
alias ZU:=pow_succ'
alias ZV:=ae.length_map
alias ZW:=ae.length_append
alias ZX:=ae.length_cons
alias ZY:=ae.map_cons
alias ZZ:=ae.map_append
alias Ka:=ae.map_map
alias Ke:=ae.mem_map_of_mem
alias Kf:=ae.mem_cons_of_mem
alias Kg:=ae.getElem_map
alias Kh:=ae.sum_append
alias Ki:=ae.sum_cons
alias Kj:=ae.length_pos_of_ne_nil
alias Kk:=ae.getElem_append_left
alias z:=ae.getElem_append_right
alias Km:=ae.getElem_reverse
alias Ko:=ae.length_reverse
alias Kp:=ae.reverse_cons
alias Kq:=ae.prod_append
alias Ks:=ae.toFinset_card_of_nodup
def g (nS nQ:ce):U:=if nQ<=nS then 0 else 33/b5 (nS:U)*(nQ:U)-8*b5 (nQ:U)
lemma Qu {nS nQ:ce}(h:nQ<=nS):g nS nQ=0:=by simp[g,h]
lemma x {nS nQ:ce}(h:nS<nQ):g nS nQ=33/b5 (nS:U)*(nQ:U)-8*b5 (nQ:U):=by simp[g,R not_le h]
lemma Qv {nS:ce}(hK:0<nS)(nQ:ce):0<=g nS nQ:=by
 by_cases h:nQ<=nS
 ·simp[g,h]
 ·push fg at h;rw[x h];have hb:0<(nS:U):=(by exact_mod_cast hK);have ha:0< b5 (nS:U):= R km hb;have CB:b5 (nS:U)<=b5 (nQ:U):=j_ (by exact_mod_cast h.le);have AJ:b5 (nQ:U)*b5 (nQ:U)=(nQ:U):=iS (d9 nQ);have Es:33*b5 (nQ:U)<=33/b5 (nS:U)*(nQ:U):=(by rw[kN,iI ha];nlinarith[gB (nQ:U)]);linarith[gB (nQ:U)]
lemma aJ {α:U}(π:0<α)(oe:α<=1){nS:ce}
(hK:(64/α)^4<=(nS:U))(nQ:ce):g nS nQ<=α/2*(nQ:U):=by
 by_cases h:nQ<=nS
 ·rw[Qu h];positivity
 ·push fg at h;rw[x h];have uZ:(64/α)^2<=b5 (nS:U):=(by have:(64/α)^4=((64/α)^2)^2:=(by ring);rw[this]at hK;exact R (lq (by positivity) (d9 nS)) hK);have hb:66/α<=b5 (nS:U):=(by have h1:1<=64/α:=R (mA π) (by linarith);have h2:66/α<=2*(64/α):=(by rw[show 2*(64/α)=128/α by ring];exact div_le_div_of_nonneg_right (by norm_num) π.le);have h3:2<=64/α:=(by rw[iI π];linarith);nlinarith);have Es:33/b5 (nS:U)<=α/2:=(by have ha:0< b5 (nS:U):=gA (by positivity) hb;rw[div_le_div_iff₀ ha (by norm_num:(0:U)<2)];have hmul:66<=α*b5 (nS:U):=(by have:=W (jO π) hb;linarith);linarith);have u2:0<=(nQ:U):=d9 nQ;nlinarith[gB (nQ:U)]
private lemma Qf {nS:ce}(hK:(64:U)<=(nS:U)){a b:ce}
(ha:a<=nS)(hb:nS<b):g nS a+g nS b<=g nS (a+b):=by have hf:0<(nS:U):=(by linarith);have hc:0< b5 (nS:U):= R km hf;have hi:nS<a+b:=(by omega);rw[Qu ha,zero_add,x hb,x hi];push_cast;have he:(0:U)<(b:U):=lt_trans hf (by exact_mod_cast hb);have yC:b5 (nS:U)< b5 (b:U):=U.sqrt_lt_sqrt (d9 nS) (by exact_mod_cast hb);have hd:0< b5 ((a:U)+(b:U))+b5 (b:U):=add_pos_of_nonneg_of_pos (gB _) (R km he);have hh:b5 ((a:U)+(b:U))-b5 (b:U)=(a:U)/(b5 ((a:U)+(b:U))+b5 (b:U)):=(by rw[eq_div_iff hd.ne'];have h1:=iS (show (0:U)<=(a:U)+(b:U) by positivity);have h2:=iS (d9 (α:=U) b);nlinarith);have CW:8*(b5 ((a:U)+(b:U))-b5 (b:U))<=33/b5 (nS:U)*(a:U):=(by rw[hh,mul_div_assoc',jO hd];have wW:b5 (b:U)<=b5 ((a:U)+(b:U)):=j_ (by linarith [d9 (α:=U) a]);have hg:(8:U)<=33/b5 (nS:U)*(b5 ((a:U)+(b:U))+b5 (b:U)):=(by rw[kN,iI hc];linarith);have:=gY hg (d9 (α:=U) a);linarith);linarith
lemma Qp {nS:ce}(hK:(64:U)<=(nS:U))(a b:ce):g nS a+g nS b<=g nS (a+b):=by
 have hc:0<nS:=(by have:(0:U)<(nS:U):=(by linarith);exact_mod_cast this);by_cases ha:a<=nS<;>by_cases hb:b<=nS
 ·rw[Qu ha,Qu hb,add_zero];exact Qv hc (a+b)
 ·push fg at hb;exact Qf hK ha hb
 ·push fg at ha;rw[jX (g nS a),jX a b];exact Qf hK hb ha
 ·push fg at ha hb;have hd:nS<a+b:=(by omega);rw[x ha,x hb,x hd];push_cast;have yB:b5 ((a:U)+(b:U))<=b5 (a:U)+b5 (b:U):=(by apply R (U.sqrt_le_left (by positivity));have h1:=iS (d9 (α:=U) a);have h2:=iS (d9 (α:=U) b);nlinarith[gB (a:U),gB (b:U)]);linarith
lemma qk {α:U}(π:0<=α)(oe:α<=1):ie (α/4)<=1+α/2:=by have h1:1-α/4<=ie (-(α/4)):=(by have:=U.add_one_le_exp (-(α/4));linarith);have ha:0<1-α/4:=(by linarith);have h2:ie (α/4)<=K (1-α/4):=(by rw[U.exp_neg]at h1;exact R (le_inv_comm₀ (U.exp_pos _) ha) h1);have h3:K (1-α/4)<=1+α/2:=(by rw[inv_le_iff_one_le_mul₀ ha];nlinarith);exact h2.trans h3
lemma Qj {α:U}(π:0<α)(oe:α<=1){nQ l:ce}(hN:1<=nQ)
(hl:4/α*e5 (nQ:U)<(l:U)):(nQ:U)<(1+α/2)^l:=by
 have ha:(0:U)<(nQ:U):=(by exact_mod_cast hN);have BQ:e5 (nQ:U)<(α/4)*(l:U):=(by have:=mul_lt_mul_of_pos_left hl (show 0<α/4 by positivity);field_simp at this;linarith);have hb:(nQ:U)< ie (α/4)^l:=(by
    rw[<-U.exp_nat_mul]
    calc (nQ:U)=ie (e5 (nQ:U)):=(U.exp_log ha).symm
     _< ie ((l:U)*(α/4)):=R U.exp_lt_exp (by linarith))
 exact gA hb (kS (U.exp_pos _).le (qk π.le oe) l)
lemma qV {α:U}(π:0<α)(oe:α<=1){nS nQ:ce}
(hK:(64/α)^4<=(nS:U))(hN:nS<nQ){a:ce}
(ha:(nQ:U)/3-b5 (nQ:U)<=(a:U)):b5 (nQ:U)<α/2*(a:U):=by have hb:(0:U)<=(nQ:U):=d9 nQ;have AJ:b5 (nQ:U)*b5 (nQ:U)=(nQ:U):=iS hb;have uY:(64/α)^2<=b5 (nQ:U):=(by have h1:(64/α)^4<=(nQ:U):=iq hK (by exact_mod_cast hN.le);have:(64/α)^4=((64/α)^2)^2:=(by ring);rw[this]at h1;exact R (lq (by positivity) hb) h1);have hc:64/α<=b5 (nQ:U):=(by have h1:1<=64/α:=R (mA π) (by linarith);nlinarith);have uX:b5 (nQ:U)<=(nQ:U)/64:=(by have B7:(64:U)<=b5 (nQ:U):=(by have:64<=64/α:=jn (by norm_num) π oe;linarith);nlinarith[gB (nQ:U)]);have zT:(nQ:U)/4<=(a:U):=(by linarith);have wS:64<=α*b5 (nQ:U):=(by have:=W (jO π) hc;linarith);have q7:0< b5 (nQ:U):=gA (by positivity) hc;nlinarith
lemma Qq {α:U}(π:0<α)(oe:α<=1){nS nQ a b s:ce}
(hK:(64/α)^4<=(nS:U))(hN:nS<nQ)
(hj:a+b+s=nQ)
(vY:(a:U)<=67/100*(nQ:U))
(vX:(b:U)<=67/100*(nQ:U))
(zF:(s:U)<=b5 (nQ:U)):g nS a+g nS b+2*b5 (nQ:U)<=g nS nQ:=by
 have hh:(0:U)<(nS:U):=gA (by positivity) hK;have he:0< b5 (nS:U):= R km hh;have hd:b5 (nS:U)<=b5 (nQ:U):=j_ (by exact_mod_cast hN.le);have hf:(0:U)<=(nQ:U):=d9 nQ;have BK:b5 (nQ:U)*b5 (nQ:U)=(nQ:U):=iS hf;have q7:0< b5 (nQ:U):=gA he hd;have s6:b5 (nQ:U)<=(nQ:U)/b5 (nS:U):=(by rw[iI he];nlinarith);have hc:(64:U)<=b5 (nS:U):=(by
    have h1:(64:U)<=64/α:=jn (by norm_num) π oe;have h2:(64:U)^2<=(nS:U):=(by
       have:(64:U)^2<=(64/α)^4:=calc (64:U)^2<=(64/α)^2:=(by nlinarith)
        _<=(64/α)^4:=(by have sK:(1:U)<=64/α:=(by linarith);have BL:(1:U)<=(64/α)^2:=(by nlinarith);nlinarith)
       linarith)
    exact R (lq (by norm_num) hh.le) h2)
 rw[x hN];by_cases ha:a<=nS<;>by_cases hb:b<=nS
 ·rw[Qu ha,Qu hb];have:33*b5 (nQ:U)<=33/b5 (nS:U)*(nQ:U):=(by rw[show 33/b5 (nS:U)*(nQ:U)=33*((nQ:U)/b5 (nS:U)) by ring];linarith);linarith
 ·push fg at hb;rw[Qu ha,zero_add,x hb];have ho:33/100*(nQ:U)<=(nQ:U)-(b:U):=(by linarith);have hi:10*b5 (nQ:U)<=33/b5 (nS:U)*((nQ:U)-(b:U)):=(by
     calc 10*b5 (nQ:U)<=(33*33/100)*((nQ:U)/b5 (nS:U)):=(by linarith)
      _=33/b5 (nS:U)*(33/100*(nQ:U)):=(by ring)
      _<=33/b5 (nS:U)*((nQ:U)-(b:U)):=e9 ho (by positivity))
  linarith[gB (b:U)]
 ·push fg at ha;rw[Qu hb,add_zero,x ha];have hm:33/100*(nQ:U)<=(nQ:U)-(a:U):=(by linarith);have hi:10*b5 (nQ:U)<=33/b5 (nS:U)*((nQ:U)-(a:U)):=(by
     calc 10*b5 (nQ:U)<=(33*33/100)*((nQ:U)/b5 (nS:U)):=(by linarith)
      _=33/b5 (nS:U)*(33/100*(nQ:U)):=(by ring)
      _<=33/b5 (nS:U)*((nQ:U)-(a:U)):=e9 hm (by positivity))
  linarith[gB (a:U)]
 ·push fg at ha hb;rw[x ha,x hb];have wy:(a:U)+(b:U)+(s:U)=(nQ:U):=(by exact_mod_cast hj);have hg:(a:U)+(b:U)<=(nQ:U):=(by linarith [d9 (α:=U) s]);have ux:(s:U)<=(nQ:U)/60:=(by have:(64:U)<=b5 (nQ:U):=iq hc hd;nlinarith);have yT:59/60*(nQ:U)<=(a:U)+(b:U):=(by linarith);have uk:31/100*(nQ:U)<=(a:U):=(by linarith);have wx:20/100*(nQ:U)^2<=(a:U)*(b:U):=(by have om:0<=(67/100*(nQ:U)-(a:U))*((a:U)-31/100*(nQ:U)):=kv (by linarith) (by linarith);have zI:20/100*(nQ:U)^2<=(a:U)*(59/60*(nQ:U))-(a:U)^2:=(by have hk:0<=(nQ:U)^2:=sq_nonneg _;nlinarith);have h3:(a:U)*(59/60*(nQ:U))-(a:U)^2<=(a:U)*(b:U):=(by have hn:59/60*(nQ:U)-(a:U)<=(b:U):=(by linarith);have:=e9 hn (d9 (α:=U) a);linarith);linarith);have uw:73/100*(nQ:U)<=2*(b5 (a:U)*b5 (b:U)):=(by have hl:2*(b5 (a:U)*b5 (b:U))=b5 (4*((a:U)*(b:U))):=(by rw[show (4:U)=2^2 by norm_num,U.sqrt_mul (by norm_num),mB (by norm_num),U.sqrt_mul (d9 a)]);rw[hl];apply R (lq (by positivity) (by positivity));have BN:(73/100:U)^2<=4*(20/100:U):=(by norm_num);have hk:0<=(nQ:U)^2:=sq_nonneg _;nlinarith);have wV:(13/10*b5 (nQ:U))^2<=(b5 (a:U)+b5 (b:U))^2:=(by have h1:(13/10*b5 (nQ:U))^2=169/100*(nQ:U):=(by rw[gW,mD hf];norm_num);have h2:(b5 (a:U)+b5 (b:U))^2=(a:U)+(b:U)+2*(b5 (a:U)*b5 (b:U)):=(by have CG:=mD (d9 a);have rb:=mD (d9 b);linarith);linarith);have uW:13/10*b5 (nQ:U)<=b5 (a:U)+b5 (b:U):=(by nlinarith [gB (a:U),gB (b:U),gB (nQ:U)]);have yQ:33/b5 (nS:U)*((a:U)+(b:U))<=33/b5 (nS:U)*(nQ:U):=e9 hg (by positivity);linarith
def Qt {α:Type*}(σ:a_ α):ga α where
 r a b:=d2 σ a b
 iseqv:=⟨λ_=>.rfl,λh=>h.symm,λh1 h2=>h1.trans h2⟩
abbrev nR {α:Type*}(σ:a_ α):=ap (Qt σ)
def V {α:Type*}(σ:a_ α)(x:α):nR σ:=ju (Qt σ) x
def X {α:Type*}[ad α](σ:a_ α):ce:=a6 (nR σ)
lemma qF {α:Type*}[ad α](σ:a_ α)(a:α):∃m:ce,0< m/\(σ^m) a=a:=by have hb:ge σ:=mY σ;obtain⟨p,ha,hp⟩:=mR.mp hb;exact⟨p,ha,by rw[hp,jE]⟩
lemma aV {α:Type*}[ad α](σ:a_ α)
{x y:α}(h:d2 σ x y):∃k:ce,(σ^k) x=y:=by obtain⟨m,hm⟩:=h;obtain⟨p,yH,hp⟩:=mR.mp (mY σ);set r:fV:=m%(p:fV);have ha:0<=r:=fV.emod_nonneg m (by positivity);refine⟨r.toNat,?_⟩;have hz:(σ^(r.toNat:fV)) x=y:=(by rw[fV.toNat_of_nonneg ha];have hb:m=(p:fV)*(m/(p:fV))+r:=(fV.mul_ediv_add_emod m p).symm;rw[<-hm,hb,e8,zpow_mul,Zo];have hc:σ^(p:fV)=1:=(by exact_mod_cast hp);rw[hc,one_zpow,jE]);exact_mod_cast hz
lemma Qs {α:Type*}(σ:a_ α){a:α}{m k:ce}
(hb:(σ^m) a=a):(σ^(k%m)) a=(σ^k) a:=by
 have hd:k=m*(k/m)+k%m:=(ce.div_add_mod k m).symm
 conv_rhs=>rw[hd]
 rw[iK,Zo];have ha:Πq:ce,(σ^(m*q)) a=a:=(by
    intro q;induction q with
     |zero=>simp
     |succ q ih=>rw[ce.mul_succ,iK,Zo,hb,ih])
 have hc:(σ^(m*(k/m))) ((σ^(k%m)) a)=(σ^(k%m)) ((σ^(m*(k/m))) a):=(by change((σ^(m*(k/m)))*(σ^(k%m))) a=((σ^(k%m))*(σ^(m*(k/m)))) a;rw[<-iK,<-iK,jX]);rw[hc,ha]
lemma qM {α:Type*}[cc α](σ:a_ α)
{a b x:α}(ha:σ x≠a)(hb:σ x≠b):(swap a b*σ) x=σ x:=by simp[Zo,Zq ha hb]
private lemma qO {α:Type*}[ad α][cc α]
(σ:a_ α){a b x y:α}
(ha:¬(d2 σ) x a)(hb:¬(d2 σ) x b):d2 σ x y↔d2 (swap a b*σ) x y:=by
 set τ:=swap a b*σ;have t7:Πz,d2 σ x z->τ z=σ z:=λz hz=>(by
    apply qM
    ·intro hd;exact ha (hz.trans ⟨1,by simpa using hd⟩)
    ·intro hd;exact hb (hz.trans ⟨1,by simpa using hd⟩))
 have hc:Πk:ce,(τ^k) x=(σ^k) x:=(by
    intro k;induction k with
     |zero=>simp
     |succ k ih=>rw[ZU,Zo,ih,t7 _ ⟨k,by exact_mod_cast rfl⟩,<-Zo,<-ZU])
 constructor
 ·intro h;obtain⟨k,hk⟩:=aV σ h;exact⟨k,by rw[d3,hc,hk]⟩
 ·intro h;obtain⟨k,hk⟩:=aV τ h;exact⟨k,by rw[d3,<-hc,hk]⟩
private lemma qn {α:Type*}[ad α][cc α]
(σ:a_ α){a b:α}(h:¬(d2 σ) a b):d2 (swap a b*σ) a b:=by
 set τ:=swap a b*σ;have hg:Πk:ce,(σ^k) a≠b:=λk hk=>h ⟨k,by exact_mod_cast hk⟩;have hj:=qF σ a;let m:=ic hj;have ha:0< m:=(f9 hj).1;have hd:(σ^m) a=a:=(f9 hj).2;have hb:Πi:ce,0< i->i< m->(σ^i) a≠a:=λi wD va Η=>i4 hj va ⟨wD,Η⟩;have hc:Πi:ce,i< m->(τ^i) a=(σ^i) a:=(by
    intro i hi;induction i with
     |zero=>simp
     |succ i ih=>rw[ZU,Zo,ih (by omega)];have he:σ ((σ^i) a)≠a:=(by rw[<-Zo,<-ZU];exact hb (i+1) (by omega) hi);have hf:σ ((σ^i) a)≠b:=(by rw[<-Zo,<-ZU];exact hg (i+1));rw[qM σ he hf,<-Zo,<-ZU])
 refine⟨m,?_⟩;change(τ^m) a=b;have hh:m=(m-1)+1:=(gJ ha).symm;rw[hh,ZU,Zo,hc (m-1) (by omega)];have p4:σ ((σ^(m-1)) a)=a:=(by rw[<-Zo,<-ZU,<-hh,hd]);simp[τ,Zo,p4]
private lemma qw {α:Type*}[ad α][cc α]
(σ:a_ α){a b z:α}(h:¬(d2 σ) a b)(he:d2 σ z a):d2 (swap a b*σ) a z:=by
 set τ:=swap a b*σ;obtain⟨k,hk⟩:=aV σ he.symm;have hg:=qF σ a;let m:=ic hg;have ha:0< m:=(f9 hg).1;have hd:(σ^m) a=a:=(f9 hg).2;have hb:Πi,0< i->i< m->(σ^i) a≠a:=λi wD va hf=>i4 hg va ⟨wD,hf⟩;have hc:Πi,i< m->(τ^i) a=(σ^i) a:=(by
    intro i hi;induction i with
     |zero=>simp
     |succ i ih=>rw[ZU,Zo,ih (by omega)];have h1:σ ((σ^i) a)≠a:=(by rw[<-Zo,<-ZU];exact hb (i+1) (by omega) hi);have h2:σ ((σ^i) a)≠b:=(by rw[<-Zo,<-ZU];intro hf;exact h ⟨i+1,by exact_mod_cast hf⟩);rw[qM σ h1 h2,<-Zo,<-ZU])
 refine⟨(k%m:ce),?_⟩;rw[d3,hc (k%m) (ZP k ha),Qs σ hd,hk]
lemma qv {α:Type*}[ad α][cc α]
(σ:a_ α){a b:α}(h:¬(d2 σ) a b):X (swap a b*σ)+1=X σ:=by
 set τ:=swap a b*σ;have t8:d2 τ a b:=qn σ h;have hb:Πx y,d2 σ x y->d2 τ x y:=(by
    intro x y hi;by_cases hf:d2 σ x a
    ·exact(qw σ h hf).symm.trans (qw σ h (hi.symm.trans hf))
    ·by_cases ho:d2 σ x b
     ·have hj:¬(d2 σ) b a:=λh'=>h h'.symm;have hd:swap b a*σ=τ:=(by rw[ci.swap_comm]);have hm:d2 τ b x:=(by rw[<-hd];exact qw σ hj ho);have hh:d2 τ b y:=(by rw[<-hd];exact qw σ hj (hi.symm.trans ho));exact hm.symm.trans hh
     ·exact W (qO σ hf ho) hi)
 let φ:nR σ->nR τ:=c3 (V τ) λx y hi=>Zg (hb x y hi);have ox:jB φ:=λq=>b_ q λx=>⟨V σ x,rfl⟩;let qa:nR σ:=V σ a;let qb:nR σ:=V σ b;have hc:qa≠qb:=λhl=>h (Zh hl);have ha:Πx,(d2 σ x a\/d2 σ x b)->d2 σ (τ x) a\/d2 σ (τ x) b:=(by
    intro x hx;have xY:d2 σ (σ x) a\/d2 σ (σ x) b:=(by
       rcases hx with hf|ho
       ·left;exact(Zl ⟨1,by simp⟩).trans hf
       ·right;exact(Zl ⟨1,by simp⟩).trans ho)
    change d2 σ (swap a b (σ x)) a\/d2 σ (swap a b (σ x)) b;by_cases h1:σ x=a
    ·rw[h1,M];exact a5 .rfl
    ·by_cases h2:σ x=b
     ·rw[h2,Zs];exact a8 .rfl
     ·rw[Zq h1 h2];exact xY)
 have rz:Πy,d2 τ a y->d2 σ y a\/d2 σ y b:=(by
    intro y hn;obtain⟨k,hk⟩:=aV τ hn;have hp:Πt:ce,d2 σ ((τ^t) a) a\/d2 σ ((τ^t) a) b:=(by
       intro t;induction t with
        |zero=>exact a8 .rfl
        |succ t ih=>rw[ZU,Zo];exact ha _ ih)
    rw[<-hk];exact hp k)
 let ψ:{q:nR σ//q≠qb}->nR τ:=λq=>φ q.1;have sO:Function.Bijective ψ:=(by
    constructor
    ·rintro⟨nD,h1⟩ ⟨nT,h2⟩ hl;apply Zx;revert h1 h2 hl;refine gT nD nT λx y hx hy hl=>?_;have hi:d2 τ x y:=Zh hl;apply Zg;by_cases hf:d2 σ x a
     ·have hn:d2 τ a y:=(hb x a hf).symm.trans hi;rcases rz y hn with E2|E1
      ·exact hf.trans E2.symm
      ·exact absurd (Zg E1) hy
     ·have ho:¬(d2 σ) x b:=λho=>hx (Zg ho);exact R (qO σ hf ho) hi
    ·intro q;obtain⟨vn,tp⟩:=ox q;by_cases hg:vn=qb
     ·refine⟨⟨qa,hc⟩,?_⟩;rw[<-tp,hg];exact Zg t8
     ·exact⟨⟨vn,hg⟩,tp⟩)
 have CM:=ad.card_of_bijective sO;have he:a6 {q:nR σ//q≠qb}+1=X σ:=(by rw[jc,X];have:a6 {q:nR σ//q=qb}=1:=k2;rw[this];have nZ:0< a6 (nR σ):= R d8 ⟨qb⟩;omega);change X τ+1=X σ;unfold X at he⊢;omega
lemma T {α:Type*}[ad α][cc α]
(σ:a_ α){a b:α}(hw:a≠b)(h:d2 σ a b):X (swap a b*σ)=X σ+1:=by
 set τ:=swap a b*σ;have hp:¬(d2 τ) a b:=(by
    have hs:∃k:ce,(σ^k) a=b:=aV σ h;let k:=ic hs;have hk:(σ^k) a=b:=f9 hs;have he:0<k:=(by by_contra h0;have:k=0:=(by omega);rw[this,pow_zero,jE]at hk;exact hw hk);have hd:Πi:ce,i<k->(σ^i) a≠b:=λi hi ht=>i4 hs hi ht;have hq:=qF σ a;let p:=ic hq;have hb:0<p:=(f9 hq).1;have hf:(σ^p) a=a:=(f9 hq).2;have hc:Πi:ce,0< i->i<p->(σ^i) a≠a:=λi h1 h2 ht=>i4 hq h2 ⟨h1,ht⟩;have w5:k<p:=(by by_contra hv;push fg at hv;have ho:(σ^(k%p)) a=b:= E8 (Qs σ hf) hk;exact hd (k%p) (gA (ZP k hb) hv) ho);have ha:Πi:ce,i<k->∃j:ce,j<k/\τ ((σ^i) a)=(σ^j) a:=(by
       intro i hi;by_cases hn:i+1=k
       ·refine⟨0,he,?_⟩;have p4:σ ((σ^i) a)=b:=(by rw[<-Zo,<-ZU,hn,hk]);simp[τ,Zo,p4]
       ·refine⟨i+1,by omega,?_⟩;have hl:σ ((σ^i) a)≠a:=(by rw[<-Zo,<-ZU];exact hc (i+1) (by omega) (by omega));have hg:σ ((σ^i) a)≠b:=(by rw[<-Zo,<-ZU];exact hd (i+1) (by omega));rw[qM σ hl hg,<-Zo,<-ZU])
    intro vA;obtain⟨m,hm⟩:=aV τ vA;have hu:Πt:ce,∃i:ce,i<k/\(τ^t) a=(σ^i) a:=(by
       intro t;induction t with
        |zero=>exact ⟨0,he,by simp⟩
        |succ t ih=>obtain⟨i,hi,ht⟩:=ih;obtain⟨j,hj,hh⟩:=ha i hi;exact⟨j,hj,by rw[ZU,Zo,ht,hh]⟩)
    obtain⟨i,hi,ht⟩:=hu m;exact hd i hi (E8 ht.symm hm))
 have hr:=qv τ hp;rw[<-gE,ci.swap_mul_self,one_mul]at hr;exact hr.symm
lemma Qd {α β:Type*}[ad α][ad β]
(e:α≃β)(σ:a_ α):X (E8 e.symm (E8 σ e))=X σ:=by
 unfold X;apply ZC;let τ:= E8 e.symm (E8 σ e);have hb:Πk:fV,Πx:α,(τ^k) (e x)=e ((σ^k) x):=(by intro k x;have ha:τ=e.permCongr σ:=(by ext y;rfl);rw[ha];have hc:(e.permCongr σ)^k=e.permCongr (σ^k):=(map_zpow e.permCongrHom σ k).symm;rw[hc];change e ((σ^k) (e.symm (e x)))=e ((σ^k) x);simp);exact
  { toFun:=c3 (λy=>V σ (e.symm y)) λx y ⟨k,hk⟩=>by apply Zg;refine⟨k,nw e ?_⟩;have h1:=hb k (e.symm x);rw[e.apply_symm_apply,hk]at h1;rw[e.apply_symm_apply,h1]
    invFun:=c3 (λx=>V τ (e x)) λx y ⟨k,hk⟩=>(by apply Zg;exact⟨k,by rw[hb,hk]⟩)
    left_inv:=λq=>b_ q λy=>(by change V τ (e (e.symm y))=V τ y;simp)
    right_inv:=λq=>b_ q λx=>(by change V σ (e.symm (e x))=V σ x;simp)}
def Qk {α:Type*}(σ:a_ α)(P:α->Prop)
(ha:Πx,P x->P (σ x))(hb:Πx,P x->P (σ.symm x)):a_ {x:α//P x} where
 toFun x:=⟨σ x.1,ha x.1 x.2⟩
 invFun x:=⟨σ.symm x.1,hb x.1 x.2⟩
 left_inv x:=Zx (σ.symm_apply_apply x.1)
 right_inv x:=Zx (σ.apply_symm_apply x.1)
lemma qH {α:Type*}(σ:a_ α)(P:α->Prop)
(ha:Πx,P x->P (σ x))(hb:Πx,P x->P (σ.symm x))
(k:fV)(y:{x:α//P x}):((Qk σ P ha hb^k) y).1=(σ^k) y.1:=by
 set DU:=Qk σ P ha hb;induction k using f0 generalizing y with
  |zero=>rfl
  |succ n ih=>rw[jk,Zo,jk,Zo];exact ih (DU y)
  |pred n ih=>rw[jN,Zo,jN,Zo];exact ih (K DU y)
lemma qs {α:Type*}[ad α][cc α]
(σ:a_ α){x:α}(hx:σ x=x):
 X (Qk σ (λy=>y≠x)
  (λy hy h=>hy (nw σ (h.trans hx.symm)))
  (λy hy h=>hy (by have:=Zz σ h;simp[hx]at this;exact this)))+1=X σ:=by
 set hb:Πy,y≠x->σ y≠x:=λy hy h=>hy (nw σ (h.trans hx.symm));set hc:Πy,y≠x->σ.symm y≠x:=λy hy h=>hy (by have:=Zz σ h;simp[hx]at this;exact this);set DU:=Qk σ (λy=>y≠x) hb hc;let qx:nR σ:=V σ x;have ha:Πy,d2 σ x y->y=x:=(by
    intro y h;obtain⟨k,hk⟩:=aV σ h;have hf:Πt:ce,(σ^t) x=x:=(by
       intro t;induction t with
        |zero=>rfl
        |succ t ih=>rw[ZU,Zo,ih,hx])
    rw[<-hk,hf])
 have he:=qH σ (λy=>y≠x) hb hc;let e:nR DU≃{q:nR σ//q≠qx}:=
  { toFun:=c3 (λy=>⟨V σ y.1,λΗ=>y.2 (ha y.1 (Zh Η).symm)⟩) λa b ⟨k,hk⟩=>Zx (Zg ⟨k,by rw[<-he,hk]⟩)
    invFun:=λq=>let y:=q.1.out;V DU ⟨y,λhy=>q.2 (by change q.1=V σ x;rw[<-Zi q.1];exact Zz (V σ) hy)⟩
    left_inv:=λq=>b_ q λy=>(by apply Zg;obtain⟨k,hk⟩:=Zh (Zi (V σ y.1));refine⟨k,Zx ?_⟩;rw[he];exact hk)
    right_inv:=λq=>Zx (Zi q.1)}
 have CM:=ZC e;have hd:a6 {q:nR σ//q≠qx}+1=X σ:=(by rw[jc,X];have:a6 {q:nR σ//q=qx}=1:=k2;rw[this];have nZ:0< a6 (nR σ):= R d8 ⟨qx⟩;omega);unfold X at hd⊢;omega
lemma qy {α:Type*}[ad α][cc α]
(σ:a_ α){x y:α}(_hxy:x≠y)(hx:σ x=y)(hy:σ y=x):
 X (Qk σ (λz=>z≠x/\z≠y)
  (λz hz=>⟨λh=>hz.2 (nw σ (h.trans hy.symm)),λh=>hz.1 (nw σ (h.trans hx.symm))⟩)
  (λz hz=>⟨λh=>hz.2 (by have:=Zz σ h;simp[hx]at this;exact this),λh=>hz.1 (by have:=Zz σ h;simp[hy]at this;exact this)⟩))+1=X σ:=by
 set hb:Πz,(z≠x/\z≠y)->(σ z≠x/\σ z≠y):=λz hz=>⟨λh=>hz.2 (nw σ (h.trans hy.symm)),λh=>hz.1 (nw σ (h.trans hx.symm))⟩;set hc:Πz,(z≠x/\z≠y)->(σ.symm z≠x/\σ.symm z≠y):=λz hz=>⟨λh=>hz.2 (by have:=Zz σ h;simp[hx]at this;exact this),λh=>hz.1 (by have:=Zz σ h;simp[hy]at this;exact this)⟩;set DU:=Qk σ (λz=>z≠x/\z≠y) hb hc;let qx:nR σ:=V σ x;have ha:Πz,d2 σ x z->z=x\/z=y:=(by
    intro z h;obtain⟨k,hk⟩:=aV σ h;have hf:Πt:ce,(σ^t) x=x\/(σ^t) x=y:=(by
       intro t;induction t with
        |zero=>exact a8 rfl
        |succ t ih=>
         rw[ZU,Zo];rcases ih with h1|h2
         ·rw[h1,hx];exact a5 rfl
         ·rw[h2,hy];exact a8 rfl)
    rw[<-hk];exact hf k)
 have he:=qH σ (λz=>z≠x/\z≠y) hb hc;let e:nR DU≃{q:nR σ//q≠qx}:=
  { toFun:=c3 (λz=>⟨V σ z.1,λΗ=>by
     rcases ha z.1 (Zh Η).symm with h1|h2
     ·exact z.2.1 h1
     ·exact z.2.2 h2⟩) λa b ⟨k,hk⟩=>Zx (Zg ⟨k,by rw[<-he,hk]⟩)
    invFun:=λq=>let z:=q.1.out;V DU ⟨z,⟨λhz=>q.2 (by change q.1=V σ x;rw[<-Zi q.1];exact Zz (V σ) hz),λhz=>q.2 (by change q.1=V σ x;rw[<-Zi q.1,show q.1.out=y from hz];exact Zg (Zl ⟨1,by simpa using hx⟩))⟩⟩
    left_inv:=λq=>b_ q λz=>(by apply Zg;obtain⟨k,hk⟩:=Zh (Zi (V σ z.1));refine⟨k,Zx ?_⟩;rw[he];exact hk)
    right_inv:=λq=>Zx (Zi q.1)}
 have CM:=ZC e;have hd:a6 {q:nR σ//q≠qx}+1=X σ:=(by rw[jc,X];have:a6 {q:nR σ//q=qx}=1:=k2;rw[this];have nZ:0< a6 (nR σ):= R d8 ⟨qx⟩;omega);unfold X at hd⊢;omega
lemma qe {α:Type*}[ad α][cc α]
(σ:a_ α){x y:α}(hc:x≠y)(hx:σ x=x)(hy:σ y=y):
 X (Qk σ (λz=>z≠x/\z≠y)
  (λz hz=>⟨λh=>hz.1 (nw σ (h.trans hx.symm)),λh=>hz.2 (nw σ (h.trans hy.symm))⟩)
  (λz hz=>⟨λh=>hz.1 (by have:=Zz σ h;simp[hx]at this;exact this),λh=>hz.2 (by have:=Zz σ h;simp[hy]at this;exact this)⟩))+2=X σ:=by
 set DU:=Qk σ (λz=>z≠x/\z≠y) (λz hz=>⟨λh=>hz.1 (nw σ (h.trans hx.symm)), λh=>hz.2 (nw σ (h.trans hy.symm))⟩) (λz hz=>⟨λh=>hz.1 (by have:=Zz σ h;simp[hx]at this;exact this), λh=>hz.2 (by have:=Zz σ h;simp[hy]at this;exact this)⟩);set tE:=Qk σ (λz=>z≠x) (λz hz h=>hz (nw σ (h.trans hx.symm))) (λz hz h=>hz (by have:=Zz σ h;simp[hx]at this;exact this));have h1:X tE+1=X σ:=qs σ hx;let y1:{z:α//z≠x}:=⟨y,hc.symm⟩;have hb:tE y1=y1:=Zx hy;set EX:=Qk tE (λz=>z≠y1) (λz hz h=>hz (nw tE (h.trans hb.symm))) (λz hz h=>hz (by have:=Zz tE h;simp[hb]at this;exact this));have h2:X EX+1=X tE:=qs tE hb;let e:{z:{z:α//z≠x}//z≠y1}≃{z:α//z≠x/\z≠y}:=
  { toFun:=λz=>⟨z.1.1,z.1.2,λh=>z.2 (Zx h)⟩
    invFun:=λz=>⟨⟨z.1,z.2.1⟩,λh=>z.2.2 (Zz b7 h)⟩
    left_inv:=λ_=>rfl
    right_inv:=λ_=>rfl}
 have ha:E8 e.symm (E8 EX e)=DU:=(by ext z;rfl);have h3:X DU=X EX:=(by rw[<-ha];exact Qd e EX);omega
structure Ad where
 D:Type
 [h:ad D]
 [eZ:cc D]
 J:a_ D
 I:a_ D
 Q:Πd,J (J d)=d
 ab:Πd,J d≠d
instance (M:Ad):ad M.D:=M.h
instance (M:Ad):cc M.D:=M.eZ
def cS {α:Type*}(J I:a_ α):ga α where
 r:=ji λa b=>b=J a\/b=I a
 iseqv:=ji.is_equivalence _
abbrev av {α:Type*}(J I:a_ α):=ap (cS J I)
def mC {α:Type*}(J I:a_ α)(x:α):av J I:=ju (cS J I) x
def nC {α:Type*}[ad α](J I:a_ α):ce:=a6 (av J I)
lemma Qh {α:Type*}[ad α][cc α]{d r:α}(hb:d≠r):a6 {z:α//z≠d/\z≠r}+2=a6 α:=by
 have hc:a6 {z:α//z≠d/\z≠r}=a6 {z:α//z∉({d,r}:ac α)}:=(by
    apply ZC;exact
     { toFun:=λz=>⟨z.1,by simp[z.2.1,z.2.2]⟩
       invFun:=λz=>⟨z.1,by simpa using z.2⟩
       left_inv:=λ_=>rfl
       right_inv:=λ_=>rfl})
 rw[hc,jc];have ha:a6 {z:α//z∈({d,r}:ac α)}=2:=(by rw[ku,iY hb]);rw[ha];have:2<=a6 α:=(by
    calc 2= N ({d,r}:ac α):=(iY hb).symm
     _<=(N (b4:ac α)):=iT _
     _= a6 α:=c6)
 omega
lemma ds {α:Type*}[ad α][cc α]
(J:a_ α)(ha:Πd,J (J d)=d)(hb:Πd,J d≠d):gu (a6 α):=by
 let S:ga α:=
  { r:=λa b=>a=b\/a=J b
    iseqv:=⟨λ_=>a8 rfl,λh=>(by
     rcases h with rfl|rfl
     ·exact a8 rfl
     ·exact a5 (ha _).symm),λh1 h2=>(by
     rcases h1 with rfl|rfl<;>rcases h2 with rfl|rfl
     ·exact a8 rfl
     ·exact a5 rfl
     ·exact a5 rfl
     ·exact a8 (ha _))⟩}
 have hd:Πq:ap S,N (b4.filter λd:α=>ju S d=q)=2:=(by
    intro q;refine b_ q λd=>?_;have he:(b4.filter λx:α=> ju S x= ju S d)= {d,J d}:=(by
       ext x;simp only[a7,b6,gV,iV,ZQ];constructor
       ·intro hx;rcases Zh hx with rfl|rfl
        ·exact a8 rfl
        ·exact a5 rfl
       ·rintro(rfl|rfl)
        ·exact Zg (a8 rfl)
        ·exact Zg (a5 rfl))
    rw[he,iY (hb d).symm])
 have hc:=kD (f:=ju S) (s:=b4) (t:=b4) (λ_ _=>b6 _);simp only[c6]at hc;rw[hc];have:∑q:ap S,N (b4.filter λx:α=>ju S x=q)= ∑_q:ap S,2:=h_ rfl λq _=>hd q;rw[this,gG,c6,jl,gO];exact even_two_mul _
lemma q6 {α:Type*}(J I:a_ α)
(ha:Πd,J (J d)=d)(a b:α):ji (λx y=>y=J x\/y=I x) a b↔ji (λx y=>y=J x\/y=(J.trans I) x) a b:=by
 constructor
 ·intro h;induction h with
   |rel x y oh=>
    rcases oh with rfl|rfl
    ·exact Zd x (J x) (a8 rfl)
    ·have h1:ji (λx y=>y=J x\/y=(J.trans I) x) x (J x):=Zd x (J x) (a8 rfl);have h2:ji (λx y=>y=J x\/y=(J.trans I) x) (J x) ((J.trans I) (J x)):=Zd (J x) ((J.trans I) (J x)) (a5 rfl);simpa[Zu,ha]using Ze _ _ _ h1 h2
   |refl _=>exact .refl _
   |symm _ _ _ ih=>exact .symm _ _ ih
   |trans _ _ _ _ _ ih1 ih2=>exact .trans _ _ _ ih1 ih2
 ·intro h;induction h with
   |rel x y oh=>
    rcases oh with rfl|rfl
    ·exact Zd x (J x) (a8 rfl)
    ·exact .trans _ _ _ (Zd x (J x) (a8 rfl)) (Zd (J x) (I (J x)) (a5 rfl))
   |refl _=>exact .refl _
   |symm _ _ _ ih=>exact .symm _ _ ih
   |trans _ _ _ _ _ ih1 ih2=>exact .trans _ _ _ ih1 ih2
lemma L {α:Type*}[ad α](J I:a_ α)
(ha:Πd,J (J d)=d):nC J I=nC J (J.trans I):=by
 unfold nC;apply ZC;exact
  { toFun:=c3 (mC J (J.trans I)) λa b h=>Zg (W (q6 J I ha a b) h)
    invFun:=c3 (mC J I) λa b h=>Zg (R (q6 J I ha a b) h)
    left_inv:=λq=>b_ q λ_=>rfl
    right_inv:=λq=>b_ q λ_=>rfl}
abbrev DP {α:Type*}(J:a_ α)(d:α):={z:α//z≠d/\z≠J d}
lemma Qa {α:Type*}(J:a_ α)(hi:Πx,J (J x)=x)(d z:α)
(hz:z≠d/\z≠J d):J z≠d/\J z≠J d:=⟨λh=>hz.2 (by rw[<-hi z,h]),λh=>hz.1 (by have:=Zz J h;rwa[hi,hi]at this)⟩
lemma q9 {α:Type*}(J:a_ α)(hi:Πx,J (J x)=x)(d z:α)
(hz:z≠d/\z≠J d):J.symm z≠d/\J.symm z≠J d:=by have hs:J.symm=J:=(by ext x;apply nw J;simp[hi]);rw[hs];exact Qa J hi d z hz
def rR {α:Type*}(J:a_ α)(hi:Πx,J (J x)=x)(d:α):a_ (DP J d):=
 Qk J (λz=>z≠d/\z≠J d)
  (Qa J hi d) (q9 J hi d)
lemma q8 {α:Type*}(J:a_ α)(hi:Πx,J (J x)=x)(d:α):Πz:DP J d,rR J hi d (rR J hi d z)=z:=λz=>Zx (hi z.1)
lemma Qe {α:Type*}(J:a_ α)(hi:Πx,J (J x)=x)
(hn:Πx,J x≠x)(d:α):Πz:DP J d,rR J hi d z≠z:=λz h=>hn z.1 (Zz b7 h)
def rF {α:Type*}(σ:a_ α){d r:α}(hd:σ d=d)(hr:σ r=r):a_ {z:α//z≠d/\z≠r}:=
 Qk σ (λz=>z≠d/\z≠r)
  (λz hz=>⟨λh=>hz.1 (nw σ (h.trans hd.symm)),λh=>hz.2 (nw σ (h.trans hr.symm))⟩)
  (λz hz=>⟨λh=>hz.1 (by have:=Zz σ h;simp[hd]at this;exact this),λh=>hz.2 (by have:=Zz σ h;simp[hr]at this;exact this)⟩)
def Ql {α:Type*}(σ:a_ α){d r:α}(hd:σ d=r)(hr:σ r=d):a_ {z:α//z≠d/\z≠r}:=
 Qk σ (λz=>z≠d/\z≠r)
  (λz hz=>⟨λh=>hz.2 (nw σ (h.trans hr.symm)),λh=>hz.1 (nw σ (h.trans hd.symm))⟩)
  (λz hz=>⟨λh=>hz.2 (by have:=Zz σ h;simp[hd]at this;exact this),λh=>hz.1 (by have:=Zz σ h;simp[hr]at this;exact this)⟩)
lemma qD {α:Type*}[ad α][cc α]
(σ:a_ α){d r:α}(ha:d≠r)(hd:σ d=d)(hr:σ r=r):X (rF σ hd hr)+2=X σ:=qe σ ha hd hr
lemma qC {α:Type*}[ad α][cc α]
(σ:a_ α){d r:α}(ha:d≠r)(hd:σ d=r)(hr:σ r=d):X (Ql σ hd hr)+1=X σ:=qy σ ha hd hr
lemma qj {α:Type*}(J σ:a_ α)
(hi:Πx,J (J x)=x){d:α}
(hd:σ d=d)(hr:σ (J d)=J d):(rR J hi d).trans (rF σ hd hr)=
 Ql (J.trans σ) (by simp[Zu,hr])
  (by simp[Zu,hi,hd]):=by ext z;rfl
lemma qm {α:Type*}(J σ:a_ α)
(hi:Πx,J (J x)=x){d:α}
(hd:σ d=J d)(hr:σ (J d)=d):(rR J hi d).trans (Ql σ hd hr)=
 rF (J.trans σ) (by simp[Zu,hr])
  (by simp[Zu,hi,hd]):=by ext z;rfl
private lemma qB {α:Type*}[ad α][cc α]
(J I:a_ α)(hi:Πx,J (J x)=x){d:α}
(hh:I d=J d)(hf:I (J d)=d):nC (rR J hi d) (Ql I hh hf)+1=nC J I:=by
 set os:=DP J d;set hb:=rR J hi d;set ha:=Ql I hh hf;let qd:av J I:=mC J I d;have hk:Πa b,(cS J I).r a b->((a=d\/a=J d)↔(b=d\/b=J d)):=(by
    intro a b hj;induction hj with
     |rel x y he=>
      rcases he with rfl|rfl
      ·constructor
       ·rintro(rfl|rfl)
        ·exact a5 rfl
        ·exact a8 (hi d)
       ·rintro(h|h)
        ·exact a5 (by rw[<-hi x,h])
        ·exact a8 (by have:=Zz J h;rwa[hi,hi]at this)
      ·constructor
       ·rintro(rfl|rfl)
        ·exact a5 hh
        ·exact a8 hf
       ·rintro(h|h)
        ·exact a5 (nw I (h.trans hf.symm))
        ·exact a8 (nw I (h.trans hh.symm))
     |refl _=>rfl
     |symm _ _ _ ih=>exact ih.symm
     |trans _ _ _ _ _ ih1 ih2=>exact E8 ih1 ih2)
 have E:Πa b:os,(cS hb ha).r a b↔(cS J I).r a.1 b.1:=(by
    intro a b;constructor
    ·intro h;induction h with
      |rel x y he=>
       rcases he with rfl|rfl
       ·exact Zd _ _ (a8 rfl)
       ·exact Zd _ _ (a5 rfl)
      |refl _=>exact .refl _
      |symm _ _ _ ih=>exact .symm _ _ ih
      |trans _ _ _ _ _ ih1 ih2=>exact .trans _ _ _ ih1 ih2
    ·intro h;have hg:Πx y:α,(cS J I).r x y->Π(hx:x≠d/\x≠J d) (hy:y≠d/\y≠J d),(cS hb ha).r ⟨x,hx⟩ ⟨y,hy⟩:=(by
        intro x y he;induction he with
         |rel u v Φ=>
          intro hu hv;rcases Φ with rfl|rfl
          ·exact Zd _ _ (a8 rfl)
          ·exact Zd _ _ (a5 rfl)
         |refl _=>intro _ _;exact .refl _
         |symm _ _ _ ih=>intro hu hv;exact .symm _ _ (ih hv hu)
         |trans u v w h1 _ ih1 ih2=>intro hu hw;have hv:v≠d/\v≠J d:=⟨λAA=>by rcases R (hk u v h1) (a8 AA)with h'|h'<;>tauto,λEg=>(by rcases R (hk u v h1) (a5 Eg)with h'|h'<;>tauto)⟩;exact .trans _ _ _ (ih1 hu hv) (ih2 hv hw))
     exact hg a.1 b.1 h a.2 b.2)
 let e:av hb ha≃{q:av J I//q≠qd}:=
  { toFun:=c3 (λz=>⟨mC J I z.1,λΗ=>by
     rcases W (hk d z.1 (Zh Η).symm) (a8 rfl)with h1|h2
     ·exact z.2.1 h1
     ·exact z.2.2 h2⟩) λa b hj=>Zx (Zg (W (E a b) hj))
    invFun:=λq=>mC hb ha ⟨q.1.out,⟨λh=>q.2 (by change q.1=mC J I d;rw[<-Zi q.1];exact Zz _ h),λh=>q.2 (by change q.1=mC J I d;rw[<-Zi q.1,h];exact Zg (Zf _ _ (Zd d (J d) (a8 rfl))))⟩⟩
    left_inv:=λq=>b_ q λz=>Zg (R (E _ z) (Zh (Zi (mC J I z.1))))
    right_inv:=λq=>Zx (Zi q.1)}
 have hc:=ZC e;have hd:a6 {q:av J I//q≠qd}+1=nC J I:=(by rw[jc,nC];have:a6 {q:av J I//q=qd}=1:=k2;rw[this];have nZ:0< a6 (av J I):= R d8 ⟨qd⟩;omega);unfold nC at hd⊢;omega
private lemma ql {α:Type*}[ad α][cc α]
(J I:a_ α)(hi:Πx,J (J x)=x){d:α}
(hb:I d=d)(ha:I (J d)=J d):nC (rR J hi d) (rF I hb ha)+1=nC J I:=by have h1:=L J I hi;have h2:=qB J (J.trans I) hi (d:=d) (by change I (J d)=J d;exact ha) (by change I (J (J d))=d;rw[hi];exact hb);have h3:=L (rR J hi d) (rF I hb ha) (q8 J hi d);rw[h1,h3,qj J I hi hb ha];exact h2
private lemma QQ {α:Type*}[ad α][cc α]
(J wp:a_ α)(hi:Πx,J (J x)=x)(hn:Πx,J x≠x)
{d:α}(υ:wp d≠d)(Ω:wp (J d)≠J d)
(hS:¬(wp d=J d/\wp (J d)=d)):let v1:=swap d (wp d)*wp;let v2:=swap (J d) (v1 (J d))*v1
 ∃(CF:v2 d=d) (h3:v2 (J d)=J d),nC (rR J hi d) (rF v2 CF h3)<=nC J wp+1/\(¬ d2 (J.trans wp) d (J d)->nC (rR J hi d) (rF v2 CF h3)<=nC J wp):=by
 intro v1 v2;have ο:d≠J d:=(hn d).symm;have ob:v1 d=d:=(by simp[v1,Zo,Zs]);have hg:Πx,wp x≠d->wp x≠wp d->v1 x=wp x:=λx h1 h2=>qM wp h1 h2;have hb:v1 (J d)≠d:=(by
    intro sc;change swap d (wp d) (wp (J d))=d at sc;by_cases h1:wp (J d)=d
    ·rw[h1,M]at sc;exact υ sc
    ·by_cases h2:wp (J d)=wp d
     ·exact ο (nw wp h2.symm)
     ·rw[Zq h1 h2]at sc;exact h1 sc)
 have hc:v1 (J d)≠J d:=(by
    intro sc;change swap d (wp d) (wp (J d))=J d at sc;by_cases h1:wp (J d)=d
    ·rw[h1,M]at sc;exact hS ⟨sc,h1⟩
    ·by_cases h2:wp (J d)=wp d
     ·exact ο (nw wp h2.symm)
     ·rw[Zq h1 h2]at sc;exact Ω sc)
 have CF:v2 d=d:=(by change swap (J d) (v1 (J d)) (v1 d)=d;rw[ob,Zq ο hb.symm]);have h3:v2 (J d)=J d:=(by simp[v2,Zo,Zs]);refine⟨CF,h3,?_⟩;set os:=DP J d;set h4:=rR J hi d;set hP:=rF v2 CF h3;have hz:Πx:α,x≠d->x≠J d->wp x≠d->wp x≠J d->v2 x=wp x:=(by intro x CG Χ h1 h2;have Μ:v1 x=wp x:=hg x h1 (λh=>CG (nw wp h));change swap (J d) (v1 (J d)) (v1 x)=wp x;rw[Zq (by rwa[Μ]) (λh=>Χ (nw v1 h)),Μ]);have hF:∃w1:os,(wp d=J d->w1.1=v1 (J d))/\(wp d≠J d->w1.1=wp d):=(by
    by_cases h:wp d=J d
    ·exact⟨⟨v1 (J d),hb,hc⟩,λ_=>rfl,λh'=>absurd h h'⟩
    ·exact⟨⟨wp d,υ,h⟩,λh'=>absurd h' h,λ_=>rfl⟩)
 obtain⟨w1,hp,hL⟩:=hF;let w2:os:=⟨v1 (J d),hb,hc⟩;have hE:Πx:os,wp x.1=d->hP x=w1:=λx hx=>(by
    apply Zx;have Μ:v1 x.1=wp d:=(by simp[v1,Zo,hx]);change swap (J d) (v1 (J d)) (v1 x.1)=w1.1;by_cases h:wp d=J d
    ·rw[Μ,h,M,hp h]
    ·rw[Μ,Zq h (λsc=>x.2.2 (nw v1 (E8 Μ sc))),hL h])
 have hG:Πx:os,wp x.1=J d->hP x=w2:=λx hx=>(by apply Zx;have Μ:v1 x.1=J d:=(by rw[hg x.1 (by rw[hx];exact ο.symm) (λh=>x.2.1 (nw wp h)),hx]);change swap (J d) (v1 (J d)) (v1 x.1)=v1 (J d);rw[Μ,M]);have ha:Πa b:os,(cS h4 hP).r a b->(cS J wp).r a.1 b.1:=(by
    have hK:Πx,(cS J wp).r x (v1 x):=λx=>(by
       change(cS J wp).r x (swap d (wp d) (wp x));have hx:(cS J wp).r x (wp x):=Zd x (wp x) (a5 rfl);by_cases h1:wp x=d
       ·rw[h1,M];exact .trans _ _ _ (by rwa[<-h1]) (Zd d (wp d) (a5 rfl))
       ·by_cases h2:wp x=wp d
        ·rw[h2,Zs];exact .trans _ _ _ (by rwa[<-h2]) (Zf _ _ (Zd d (wp d) (a5 rfl)))
        ·rw[Zq h1 h2];exact hx)
    have ho:Πx,(cS J wp).r x (v2 x):=λx=>(by
       change(cS J wp).r x (swap (J d) (v1 (J d)) (v1 x));by_cases h1:v1 x=J d
       ·rw[h1,M];exact .trans _ _ _ (by rw[<-h1];exact hK x) (hK (J d))
       ·by_cases h2:v1 x=v1 (J d)
        ·rw[h2,Zs];exact .trans _ _ _ (by rw[<-h2];exact hK x) (Zf _ _ (hK (J d)))
        ·rw[Zq h1 h2];exact hK x)
    intro a b oU;induction oU with
     |rel x y oz=>
      rcases oz with rfl|rfl
      ·exact Zd _ _ (a8 rfl)
      ·exact ho x.1
     |refl _=>exact .refl _
     |symm _ _ _ ih=>exact .symm _ _ ih
     |trans _ _ _ _ _ ih1 ih2=>exact .trans _ _ _ ih1 ih2)
 let φ:av h4 hP->av J wp:=c3 (λz=>mC J wp z.1) λa b oU=>Zg (ha a b oU);let R':=(cS h4 hP).r;let P (x:α):Prop:=Πhx:x≠d/\x≠J d,R' ⟨x,hx⟩ w1\/R' ⟨x,hx⟩ w2;let Q (x y:α):Prop:=(Π(hx:x≠d/\x≠J d) (hy:y≠d/\y≠J d),R' ⟨x,hx⟩ ⟨y,hy⟩\/(P x/\P y))/\ ((x=d\/x=J d)->P y)/\ ((y=d\/y=J d)->P x);have hQ:Πx y,(cS J wp).r x y->Q x y:=(by
    intro x y oz;induction oz with
     |rel u v Φ=>
      rcases Φ with rfl|rfl
      ·refine⟨λhu hv=>a8 (Zd (⟨u,hu⟩:os) ⟨J u,hv⟩ (a8 rfl)),λhu hv=>?_,λhv hu=>?_⟩
       ·rcases hu with h1|h2
        ·rw[h1]at hv;exact absurd rfl hv.2
        ·rw[h2,hi]at hv;exact absurd rfl hv.1
       ·rcases hv with h1|h2
        ·have:u=J d:=(by have:=Zz J h1;rwa[hi]at this);exact absurd this hu.2
        ·have:u=d:=(by have:=Zz J h2;rwa[hi,hi]at this);exact absurd this hu.1
      ·refine⟨λhu hv=>a8 (by have sc:hP ⟨u,hu⟩=⟨wp u,hv⟩:=Zx (hz u hu.1 hu.2 hv.1 hv.2);rw[<-sc];exact Zd (⟨u,hu⟩:os) (hP ⟨u,hu⟩) (a5 rfl)),λhu hv=>?_,λhv hu=>?_⟩
       ·rcases hu with h1|h2
        ·left;have hT:wp d≠J d:=(by have:=hv.2;rw[h1]at this;exact this);have hM:(⟨wp u,hv⟩:os)=w1:=Zx (by show wp u=w1.1;rw[h1,hL hT]);rw[hM]
        ·right;have χ:v1 u=wp u:=hg u hv.1 (λh=>ο (nw wp (E8 h.symm (Zz wp h2))));have hM:(⟨wp u,hv⟩:os)=w2:=Zx (by show wp u=v1 (J d);rw[<-χ,h2]);rw[hM]
       ·rcases hv with h1|h2
        ·left;have:=hE ⟨u,hu⟩ h1;rw[<-this];exact Zd (⟨u,hu⟩:os) (hP ⟨u,hu⟩) (a5 rfl)
        ·right;have:=hG ⟨u,hu⟩ h2;rw[<-this];exact Zd (⟨u,hu⟩:os) (hP ⟨u,hu⟩) (a5 rfl)
     |refl _=>exact⟨λ_ _=>a8 (.refl _),λhx hy=>(by rcases hx with h|h<;>[exact absurd h hy.1;exact absurd h hy.2]),λhy hx=>(by rcases hy with h|h<;>[exact absurd h hx.1;exact absurd h hx.2])⟩
     |symm _ _ _ ih=>exact⟨λhy hx=>(ih.1 hx hy).elim (λh=>a8 (Zf _ _ h)) (λ⟨h1,h2⟩=>a5 ⟨h2,h1⟩),ih.2.2,ih.2.1⟩
     |trans u v w _ _ ih1 ih2=>
      have Ρ:Π{a b c:os},R' a b->R' b c->R' a c:=λh1 h2=>(cS h4 hP).trans h1 h2;have κ:Π{a b:os},R' a b->R' b a:=λh1=>(cS h4 hP).symm h1;refine⟨λhu hw=>?_,λhu hw=>?_,λhw hu=>?_⟩
      ·by_cases hv:v≠d/\v≠J d
       ·rcases ih1.1 hu hv with sK| ⟨pu,pv⟩
        ·rcases ih2.1 hv hw with tW| ⟨Aj,pw⟩
         ·exact a8 (Ρ sK tW)
         ·exact a5 ⟨λ_=>(Aj hv).elim (λh=>a8 (Ρ sK h)) (λh=>a5 (Ρ sK h)),pw⟩
        ·rcases ih2.1 hv hw with tW| ⟨_,pw⟩
         ·exact a5 ⟨pu,λ_=>(pv hv).elim (λh=>a8 (Ρ (κ tW) h)) (λh=>a5 (Ρ (κ tW) h))⟩
         ·exact a5 ⟨pu,pw⟩
       ·have re:v=d\/v=J d:=(W ll hv).imp gv.mp gv.mp;exact a5 ⟨ih1.2.2 re,ih2.2.1 re⟩
      ·by_cases hv:v≠d/\v≠J d
       ·rcases ih2.1 hv hw with tW| ⟨_,pw⟩
        ·exact(ih1.2.1 hu hv).elim (λh=>a8 (Ρ (κ tW) h)) (λh=>a5 (Ρ (κ tW) h))
        ·exact pw hw
       ·exact ih2.2.1 ((W ll hv).imp gv.mp gv.mp) hw
      ·by_cases hv:v≠d/\v≠J d
       ·rcases ih1.1 hu hv with sK| ⟨pu,_⟩
        ·exact(ih2.2.2 hw hv).elim (λh=>a8 (Ρ sK h)) (λh=>a5 (Ρ sK h))
        ·exact pu hu
       ·exact ih1.2.2 ((W ll hv).imp gv.mp gv.mp) hu)
 let qd:av J wp:=mC J wp d;let og:av h4 hP:=mC h4 hP w1;let ov:av h4 hP:=mC h4 hP w2;have h8:ΠnD nT:av h4 hP,φ nD=φ nT->nD≠og->nD≠ov->nD=nT:=(by
    intro nD nT sc h6 h7;revert sc h6 h7;refine gT nD nT λx y sc h6 h7=>?_;rcases(hQ x.1 y.1 (Zh sc)).1 x.2 y.2 with h'| ⟨hx,_⟩
    ·exact Zg h'
    ·rcases hx x.2 with h1|h2
     ·exact absurd (Zg h1) h6
     ·exact absurd (Zg h2) h7)
 have h9:1<=nC J wp:=jD λh0=>(by have:= R d8 (⟨qd⟩:dl (av J wp));unfold nC at h0;omega);constructor
 ·let S:ac (av h4 hP):=b4.filter λq=>q≠og/\q≠ov;have hB:lD φ (S:fT (av h4 hP)):=λnD pR nT vF sc=>h8 nD nT sc (W a7 pR).2.1 (W a7 pR).2.2;have he:Πq∈S,φ q≠qd:=λq hq sc=>(by
     have h1:=(W a7 hq).2;revert sc h1;refine b_ q λx sc h1=>?_;rcases(hQ x.1 d (Zh sc)).2.2 (a8 rfl) x.2 with h'|h'
     ·exact h1.1 (Zg h')
     ·exact h1.2 (Zg h'))
  have hl:N S<=nC J wp-1:=(by have hZ:S.image φ⊆ b4.erase qd:=λq hq=>(by obtain ⟨q',CR,rfl⟩:=d0.mp hq;exact R b9 ⟨he q' CR,b6 _⟩);have n2:=c8 hZ;rw[jz hB,f6 (b6 qd),c6]at n2;exact n2);have oC:a6 (av h4 hP)<=N S+2:=(by
     have h5:(b4:ac (av h4 hP))⊆S∪{og,ov}:=λq _=>(by
        by_cases h1:q=og
        ·simp[h1]
        ·by_cases h2:q=ov
         ·simp[h2]
         ·simp[S,h1,h2])
     calc a6 (av h4 hP)
      = (N (b4:ac (av h4 hP))):=c6.symm
      _<=(N (S∪{og,ov})):=c8 h5
      _<=(N S)+N ({og,ov}:ac _):=j8 _ _
      _<=(N S)+2:=jC jM _)
  unfold nC at hl h9⊢;omega
 ·intro hV;set I:a_ α:=J.trans wp;have oF:og=ov:=(by
     apply Zg;have hs:I d=wp (J d):=rfl;by_cases hd:I d=d
     ·have hA:wp (J d)=d:=hd;have hm:v1 (J d)=wp d:=(by simp[v1,Zo,hA]);have hh:wp d≠J d:=λh=>hS ⟨h,hA⟩;have hR:w1=w2:=Zx (E8 (hL hh) hm.symm);rw[hR]
     ·have hI:Πk:ce,(I^k) d≠J d:=λk hk=>hV ⟨k,by exact_mod_cast hk⟩;have o6:=qF I d;let m:=ic o6;have hC:0< m:=(f9 o6).1;have hY:(I^m) d=d:=(f9 o6).2;have hH:Πi,0< i->i< m->(I^i) d≠d:=λi h1 h2 sc=>i4 o6 h2 ⟨h1,sc⟩;have hr:2<=m:=(by by_contra DJ;have sl:m=1:=(by omega);rw[sl,lF]at hY;exact hd hY);have hW:Π(i:ce) (oP:1<=i) (ζ:i+1< m),R' ⟨(I^i) d,hH i (by omega) (by omega),hI i⟩ ⟨(I^(i+1)) d,hH (i+1) (iZ i) ζ,hI (i+1)⟩:=(by intro i oP ζ;have h1:(I^i) d≠d/\(I^i) d≠J d:=⟨hH i (by omega) (by omega),hI i⟩;have h2:(I^(i+1)) d≠d/\(I^(i+1)) d≠J d:=⟨hH (i+1) (iZ i) ζ,hI (i+1)⟩;have sz:=Qa J hi d _ h1;have hN:wp (J ((I^i) d))=(I^(i+1)) d:=(by rw[ZU,Zo];simp[I,Zu]);have hO:R' ⟨(I^i) d,h1⟩ ⟨J ((I^i) d),sz⟩:=Zd _ _ (a8 rfl);have hU:R' ⟨J ((I^i) d),sz⟩ ⟨(I^(i+1)) d,h2⟩:=(by have:hP ⟨J ((I^i) d),sz⟩=⟨(I^(i+1)) d,h2⟩:=Zx (by change v2 (J ((I^i) d))=(I^(i+1)) d;rw[hz _ sz.1 sz.2 (by rw[hN];exact h2.1) (by rw[hN];exact h2.2),hN]);rw[<-this];exact Zd _ _ (a5 rfl));exact(cS h4 hP).trans hO hU);have hX:Π(k:ce) (μ:1<=k) (CE:k< m),R' ⟨(I^1) d,hH 1 mE hr,hI 1⟩ ⟨(I^k) d,hH k (by omega) CE,hI k⟩:=(by
         intro k μ CE;induction k with
          |zero=>omega
          |succ k ih=>
           by_cases Λ:k=0
           ·subst Λ;exact(cS h4 hP).refl _
           ·exact(cS h4 hP).trans (ih (by omega) (by omega)) (hW k (by omega) CE))
      have hJ:(⟨(I^1) d,hH 1 mE hr,hI 1⟩:os)=w2:=(by apply Zx;change(I^1) d=v1 (J d);rw[lF,hs];exact(hg (J d) hd (λh=>ο (nw wp h).symm)).symm);have hf:(I^(m-1)) d≠d/\(I^(m-1)) d≠J d:=⟨hH (m-1) (by omega) (by omega),hI (m-1)⟩;have CD:=Qa J hi d _ hf;have hj:wp (J ((I^(m-1)) d))=d:=(by have:I ((I^(m-1)) d)=d:=(by rw[<-Zo,<-ZU,gJ hC,hY]);simpa[I,Zu,hi]using this);have ht:R' ⟨(I^(m-1)) d,hf⟩ w1:= .trans _ _ _ (Zd _ _ (a8 rfl)) (by rw[<-(hE ⟨J ((I^(m-1)) d),CD⟩ hj)];exact Zd _ _ (a5 rfl));have hD:R' w2 w1:=(by have:=hX (m-1) (by omega) (by omega);rw[hJ]at this;exact .trans _ _ _ this ht);exact Zf _ _ hD)
  let S:ac (av h4 hP):=b4.filter λq=>q≠og;have hB:lD φ (S:fT (av h4 hP)):=λnD pR nT vF sc=>h8 nD nT sc (W a7 pR).2 (by rw[<-oF];exact(W a7 pR).2);have he:Πq∈S,φ q≠qd:=λq hq sc=>(by
     have h1:=(W a7 hq).2;revert sc h1;refine b_ q λx sc h1=>?_;rcases(hQ x.1 d (Zh sc)).2.2 (a8 rfl) x.2 with h'|h'
     ·exact h1 (Zg h')
     ·exact h1 (by rw[oF];exact Zg h'))
  have hl:N S<=nC J wp-1:=(by have hZ:S.image φ⊆ b4.erase qd:=λq hq=>(by obtain ⟨q',CR,rfl⟩:=d0.mp hq;exact R b9 ⟨he q' CR,b6 _⟩);have n2:=c8 hZ;rw[jz hB,f6 (b6 qd),c6]at n2;exact n2);have oC:a6 (av h4 hP)=N S+1:=(by have:S=b4.erase og:=(by ext q;simp[S]);rw[this,f6 (b6 og),c6];have:= R d8 (⟨og⟩:dl (av h4 hP));omega);unfold nC at hl h9⊢;omega
private lemma Qb {α:Type}[ad α][cc α]
(J I:a_ α)(hi:Πx,J (J x)=x)(hn:Πx,J x≠x)
{d:α}(hH:(J.trans I) d=d)(hM:(J.trans I) (J d)≠J d):let v1:=swap (J d) ((J.trans I) (J d))*(J.trans I)
 ∃(hA:v1 d=d) (hq:v1 (J d)=J d),let hw:=rR J hi d;let hk:=rF v1 hA hq;let ho:=hw.trans hk
  a6 (DP J d)+2=a6 α/\X hk+1=X (J.trans I)/\X ho=X I/\nC hw ho=nC J I:=by
 intro v1;set hs:=J.trans I;have hD:d≠J d:=(hn d).symm;have hL:I d=hs (J d):=(by simp[hs,Zu,hi]);have hJ:I (J d)=d:=(by simpa[hs,Zu]using hH);have hq:v1 (J d)=J d:=(by simp[v1,Zo,Zs]);have hf:hs (J d)≠d:=λh=>(by have:I d=I (J d):=(by rw[hL,h,hJ]);exact hD (nw I this));have hA:v1 d=d:=(by change swap (J d) (hs (J d)) (hs d)=d;rw[hH,Zq hD hf.symm]);refine⟨hA,hq,?_⟩;set os:=DP J d;set hw:=rR J hi d;set hk:=rF v1 hA hq;set ho:=hw.trans hk;have hj:a6 os+2=a6 α:=Qh hD;have hV:X hk+1=X hs:=(by have h1:X v1=X hs+1:=T hs hM.symm ⟨1,by simp[hs,Zu,hi]⟩;have h2:X hk+2=X v1:=qD v1 hD hA hq;omega);have hF:X ho=X I:=(by let f1:a_ α:=J.trans v1;have hh:f1=swap (J d) (hs (J d))*I:=(by ext x;simp[f1,v1,hs,Zu,hi]);have hp:f1 d=J d:=hq;have hm:f1 (J d)=d:=(by simp[f1,Zu,hi,hA]);have hl:d2 I (J d) (hs (J d)):=(by refine ⟨2,?_⟩;change I (I (J d))=hs (J d);rw[hJ,hL]);have h1:X f1=X I+1:=(by rw[hh];exact T I hM.symm hl);have h2:X ho+1=X f1:=(by have hN:ho=Ql f1 hp hm:=(by ext z;rfl);rw[hN];exact qC f1 hD hp hm);omega);have hC:nC hw ho=nC J I:=(by
    let nP:=(cS J I).r;let R':=(cS hw ho).r;have hO:Π{a b c:α},nP a b->nP b c->nP a c:=λh1 h2=>(cS J I).trans h1 h2;have hG:Π{a b:α},nP a b->nP b a:=λh1=>(cS J I).symm h1;have hy:Π{a b c:os},R' a b->R' b c->R' a c:=λh1 h2=>(cS hw ho).trans h1 h2;have ht:Π{a b:os},R' a b->R' b a:=λh1=>(cS hw ho).symm h1;have hd:Πx:os,(ho x).1=swap (J d) (hs (J d)) (I x.1):=λx=>(by change v1 (J x.1)=swap (J d) (hs (J d)) (I x.1);simp[v1,hs,Zo,Zu,hi]);let w:os:=⟨hs (J d),hf,hM⟩;have he:nP d w.1:=(by show ji (λa b=>b=J a\/b=I a) d (hs (J d));rw[<-hL];exact Zd d (I d) (a5 rfl));have hc:nP (J d) w.1:=(by have h1:nP (J d) d:=Zd (J d) d (a5 hJ.symm);exact hO h1 he);have hr:Πa b:os,R' a b->nP a.1 b.1:=(by
       intro a b hP;induction hP with
        |rel x y oh=>
         rcases oh with rfl|rfl
         ·exact Zd _ _ (a8 rfl)
         ·have hx:nP x.1 (I x.1):=Zd x.1 (I x.1) (a5 rfl);rw[hd];by_cases h1:I x.1=J d
          ·rw[h1,M];have hI:nP x.1 (J d):=(by have:=hx;rw[h1]at this;exact this);exact hO hI hc
          ·by_cases h2:I x.1=hs (J d)
           ·rw[h2,Zs];have hE:nP x.1 w.1:=(by have:=hx;rw[h2]at this;exact this);exact hO hE (hG hc)
           ·rw[Zq h1 h2];exact hx
        |refl _=>exact(cS J I).refl _
        |symm _ _ _ ih=>exact hG ih
        |trans _ _ _ _ _ ih1 ih2=>exact hO ih1 ih2)
    have hg:Πx:α,¬(x≠d/\x≠J d)->x=d\/x=J d:=λx hx=>(W ll hx).imp gv.mp gv.mp;have hQ:Πa b:α,nP a b->(Π(ha:a≠d/\a≠J d) (hb:b≠d/\b≠J d),R' ⟨a,ha⟩ ⟨b,hb⟩)/\ ((a=d\/a=J d)->Π(hb:b≠d/\b≠J d),R' w ⟨b,hb⟩)/\ ((b=d\/b=J d)->Π(ha:a≠d/\a≠J d),R' ⟨a,ha⟩ w):=(by
       intro a b hP;induction hP with
        |rel u v Φ=>
         rcases Φ with rfl|rfl
         ·refine⟨λhu hv=>Zd (⟨u,hu⟩:os) ⟨J u,hv⟩ (a8 rfl),λhu hv=>(by
             rcases hu with h1|h2
             ·rw[h1]at hv;exact absurd rfl hv.2
             ·rw[h2,hi]at hv;exact absurd rfl hv.1),λhv hu=>(by
             rcases hv with h1|h2
             ·exact absurd (by have:=Zz J h1;rwa[hi]at this) hu.2
             ·exact absurd (by have:=Zz J h2;rwa[hi,hi]at this) hu.1)⟩
         ·refine⟨λhu hv=>by
             have hN:ho ⟨u,hu⟩=⟨I u,hv⟩:=Zx (by rw[hd,Zq hv.2 (λh=>hu.1 (nw I (h.trans hL.symm)))]);rw[<-hN];exact Zd (⟨u,hu⟩:os) (ho ⟨u,hu⟩) (a5 rfl),λhu hv=>(by
                rcases hu with h1|h2
                ·have hN:(⟨I u,hv⟩:os)=w:=Zx (by show I u=hs (J d);rw[h1,hL]);rw[hN]
                ·rw[h2,hJ]at hv;exact absurd rfl hv.1),
             λhv hu=>(by
                rcases hv with h1|h2
                ·exact absurd (nw I (h1.trans hJ.symm)) hu.2
                ·have:ho ⟨u,hu⟩=w:=Zx (by rw[hd,h2,M]);rw[<-this];exact Zd (⟨u,hu⟩:os) (ho ⟨u,hu⟩) (a5 rfl))⟩
        |refl _=>exact⟨λ_ _=>(cS hw ho).refl _,λhx hb=>(by rcases hx with h|h<;>[exact absurd h hb.1;exact absurd h hb.2]),λhx ha=>(by rcases hx with h|h<;>[exact absurd h ha.1;exact absurd h ha.2])⟩
        |symm _ _ _ ih=>exact⟨λhv hu=>ht (ih.1 hu hv),λhv hu=>ht (ih.2.2 hv hu),λhu hv=>ht (ih.2.1 hu hv)⟩
        |trans u v w' _ _ ih1 ih2=>
         refine⟨λhu DV=>?_,λhu DV=>?_,λDV hu=>?_⟩
         ·by_cases hv:v≠d/\v≠J d
          ·exact hy (ih1.1 hu hv) (ih2.1 hv DV)
          ·exact hy (ih1.2.2 (hg v hv) hu) (ih2.2.1 (hg v hv) DV)
         ·by_cases hv:v≠d/\v≠J d
          ·exact hy (ih1.2.1 hu hv) (ih2.1 hv DV)
          ·exact ih2.2.1 (hg v hv) DV
         ·by_cases hv:v≠d/\v≠J d
          ·exact hy (ih1.1 hu hv) (ih2.2.2 DV hv)
          ·exact ih1.2.2 (hg v hv) hu)
    let e:av hw ho≃av J I:=
     { toFun:=c3 (λz=>mC J I z.1) λa b hP=>Zg (hr a b hP)
       invFun:=c3 (λz=>if hz:z≠d/\z≠J d then mC hw ho ⟨z,hz⟩ else mC hw ho w) λa b hP=>(by
        by_cases ha:a≠d/\a≠J d<;>by_cases hb:b≠d/\b≠J d
        ·simp only[dif_pos ha,dif_pos hb];exact Zg ((hQ a b hP).1 ha hb)
        ·simp only[dif_pos ha,dif_neg hb];have hK:nP b w.1:=(by rcases hg b hb with rfl|rfl<;>[exact he;exact hc]);exact Zg ((hQ a w.1 (hO hP hK)).1 ha w.2)
        ·simp only[dif_neg ha,dif_pos hb];have hB:nP w.1 a:=hG (by rcases hg a ha with rfl|rfl<;>[exact he;exact hc]);exact Zg ((hQ w.1 b (hO hB hP)).1 w.2 hb)
        ·simp only[dif_neg ha,dif_neg hb])
       left_inv:=λq=>b_ q λz=>(by change(if hz:z.1≠d/\z.1≠J d then mC hw ho ⟨z.1,hz⟩ else mC hw ho w)=mC hw ho z;rw[dif_pos z.2])
       right_inv:=λq=>b_ q λz=>(by
          by_cases hz:z≠d/\z≠J d
          ·dsimp only[i5];rw[dif_pos hz];rfl
          ·dsimp only[i5];rw[dif_neg hz];apply Zg;exact hG (by rcases hg z hz with rfl|rfl<;>[exact he;exact hc]))}
    unfold nC;exact ZC e)
 exact⟨hj,hV,hF,hC⟩
theorem Qg (n:ce):Π{α:Type} [ad α] [cc α],a6 α<=n->Π(J I:a_ α),(Πd,J (J d)=d)->(Πd,J d≠d)->X I+X (J.trans I)<=a6 α/2+2*nC J I:=by
 induction n using ik with
  |h n ih=>
   intro α _ _ CM J I hi hn;by_cases hd:go α
   ·have h0:a6 α=0:=l5;have h1:X I=0:=l5;have h2:X (J.trans I)=0:=l5;omega
   ·have rc:dl α:=W not_isEmpty_iff hd;obtain⟨E,hE⟩:=ds J hi hn;let d:α:=lN α;have hA:d≠J d:=(hn d).symm;set hr:a_ α:=J.trans I;by_cases hB:hr d=d
    ·by_cases hI:hr (J d)=J d
     ·have hH:I d=J d:=(by simpa[hr,Zu,hi]using hI);have hG:I (J d)=d:=(by simpa[hr,Zu]using hB);have hj:a6 (DP J d)+2=a6 α:=Qh hA;have hF:=qC I hA hH hG;have hV:X ((rR J hi d).trans (Ql I hH hG))+2=X hr:=(by rw[qm J I hi hH hG];exact qD hr hA hB hI);have hC:=qB J I hi hH hG;have hM:=ih _ (by omega) c7 (rR J hi d) (Ql I hH hG) (q8 J hi d) (Qe J hi hn d);omega
     ·obtain⟨hy,hq,hj,hV,hF,hC⟩:=Qb J I hi hn hB hI;have hM:=ih _ (by omega) c7 (rR J hi d) ((rR J hi d).trans (rF _ hy hq)) (q8 J hi d) (Qe J hi hn d);have hK:(rR J hi d).trans ((rR J hi d).trans (rF _ hy hq))=rF _ hy hq:=(by ext z;simp[Zu,q8]);rw[hK]at hM;change X (rF _ hy hq)+1=X hr at hV;omega
    ·by_cases hI:hr (J d)=J d
     ·have hw:hr (J (J d))≠J (J d):=(by rwa[hi]);obtain⟨hy,hq,hj,hV,hF,hC⟩:=Qb J I hi hn hI hw;have hM:=ih _ (by omega) c7 (rR J hi (J d)) ((rR J hi (J d)).trans (rF _ hy hq)) (q8 J hi (J d)) (Qe J hi hn (J d));have hK:(rR J hi (J d)).trans ((rR J hi (J d)).trans (rF _ hy hq))=rF _ hy hq:=(by ext z;simp[Zu,q8]);rw[hK]at hM;change X (rF _ hy hq)+1=X hr at hV;omega
     ·by_cases ho:hr d=J d/\hr (J d)=d
      ·have hH:I d=d:=(by simpa[hr,Zu,hi]using ho.2);have hG:I (J d)=J d:=(by simpa[hr,Zu]using ho.1);have hj:a6 (DP J d)+2=a6 α:=Qh hA;have hF:=qD I hA hH hG;have hV:X ((rR J hi d).trans (rF I hH hG))+1=X hr:=(by rw[qj J I hi hH hG];exact qC hr hA ho.1 ho.2);have hC:=ql J I hi hH hG;have hM:=ih _ (by omega) c7 (rR J hi d) (rF I hH hG) (q8 J hi d) (Qe J hi hn d);omega
      ·obtain⟨hv,hs,r3,hb⟩:=QQ J hr hi hn hB hI ho;set v1:=swap d (hr d)*hr;set v2:=swap (J d) (v1 (J d))*v1;set f1:a_ α:=J.trans v1;set f2:a_ α:=J.trans v2;set ht:=rR J hi d;set hl:=rF v2 hv hs;set hp:=ht.trans hl;have hj:a6 (DP J d)+2=a6 α:=Qh hA;have Ez:X v1=X hr+1:=T hr (gz hB) ⟨1,by simp⟩;have hc:J d≠v1 (J d):=(by
          intro hJ;have:swap d (hr d) (hr (J d))=J d:=hJ.symm;by_cases h1:hr (J d)=d
          ·rw[h1,M]at this;exact ho ⟨this,h1⟩
          ·by_cases h2:hr (J d)=hr d
           ·exact hA (nw hr h2.symm)
           ·rw[Zq h1 h2]at this;exact hI this)
       have Ey:X v2=X v1+1:=T v1 hc ⟨1,by simp⟩;have hV:X hl=X hr:=(by have t4:=qD v2 hA hv hs;rw[show hl=rF v2 hv hs from rfl];omega);have hh:f1=swap d (hr d)*I:=(by ext x;simp[f1,v1,hr,Zu,hi]);have he:f2=swap (J d) (v1 (J d))*f1:=(by ext x;simp[f2,v2,f1,Zu]);have hx:f2 d=J d:=hs;have hu:f2 (J d)=d:=(by simp[f2,Zu,hi,hv]);have p_:X hp+1=X f2:=(by rw[show hp=Ql f2 hx hu from qj J v2 hi hv hs];exact qC f2 hA hx hu);have hz:v1 d=d:=(by simp[v1,Zo,Zs]);have hm:f1 (J d)=d:=(by simp[f1,Zu,hi,hz]);have hf:d2 f1 (J d) (v1 (J d)):=(by refine ⟨2,?_⟩;change f1 (f1 (J d))=v1 (J d);rw[hm];rfl);have zz:X f2=X f1+1:=(by rw[he];exact T f1 hc hf);have ha:ht.trans hp=hl:=(by ext z;simp[hp,ht,Zu,q8]);have hk:nC ht hp=nC ht hl:=(by rw[L ht hp (q8 J hi d),ha]);have xe:nC J I=nC J hr:=L J I hi;have hM:=ih _ (by omega) c7 ht hp (q8 J hi d) (Qe J hi hn d);rw[ha,hk]at hM;have hg:I (J d)=hr d:=rfl;by_cases hD:d2 I d (J d)
       ·have hL:X f1=X I+1:=(by rw[hh];exact T I (gz hB) (by rw[<-hg];exact hD.trans ⟨1,by simp⟩));omega
       ·have hL:X f1+1=X I:=(by rw[hh];exact qv I λh'=>hD (by rw[<-hg]at h';exact h'.trans (Zl ⟨1,by simp⟩)));have Cw:=hb (by have hJ:J.trans hr=I:=(by ext x;simp[hr,Zu,hi]);rwa[hJ]);omega
theorem Ad.aK (M:Ad):X M.I+X (M.J.trans M.I)<=a6 M.D/2+2*nC M.J M.I:=Qg (a6 M.D) c7 M.J M.I M.Q M.ab
abbrev S:=bN 2×cs
def iL (p:S):S:=(p.1,!p.2)
@[simp] lemma m (p:S):iL (iL p)=p:=by cases p;simp[iL]
lemma br (p:S):a9 [iL p]=K (a9 [p]):=by
 cases p with|mk a b=>simp[iL,am.inv_mk,am.invRev]
lemma aE (tm zp:ae S):a9 (tm++zp)=a9 tm*a9 zp:=am.mul_mk.symm
lemma qt (l:ae S)(k:ce):∃g:F,a9 (l.rotate k)=g*a9 l*K g:=by
 by_cases hl:l=[]
 ·subst hl;exact⟨1,by simp⟩
 ·have hc:l.rotate k=l.rotate (k%O l):=(ae.rotate_mod l k).symm;rw[hc];set m:=k%O l;set t:=l.take m;set s:=l.drop m;have ha:l=t++s:=(jA _ _).symm;have hb:l.rotate m=s++t:=mQ (ZP k (Kj hl)).le;refine⟨K (a9 t),?_⟩;rw[hb,ha,aE,aE];group
lemma fl (l:ae S):(a9 l).norm<=O l:=by unfold b8;rw[iW];exact am.Red.length_le am.reduce.red
lemma d (w:F):a9 (nz w)=w:=am.mk_toWord
def v (l:ae S):Prop:=l.IsChain (λa b=>a≠iL b)/\Πh:l≠[],nJ l h≠iL (nK l h)
lemma qS {l:ae S}(h:v l):gw l:=
 h.1.imp λa b yz=>by
  cases a;cases b;simp[iL]at yz⊢;exact yz
lemma qg {l:ae S}(h:v l):(a9 l).norm=O l:=by unfold b8;rw[iW,m1 (qS h)]
lemma p (w:F):∃(g:F) (u:ae S),v u/\ a9 u=g*w*K g/\ O u<=w.norm:=by
 have hp:Πn:ce,Πl:ae S,O l<=n->gw l->∃(g:F) (u:ae S),v u/\ a9 u=g*a9 l*K g/\ O u<=O l:=(by
    intro n;induction n using ik with
     |h n ih=>
      intro l cg hi;by_cases hl:l=[]
      ·subst hl;exact⟨1,[],⟨ae.isChain_nil,λh=>absurd rfl h⟩,by simp,c7⟩
      ·by_cases hg:nJ l hl≠iL (nK l hl)
       ·refine⟨1,l,⟨?_,λ_=>hg⟩,by simp,c7⟩;exact hi.imp λa b yz=>(by cases a;cases b;simp[iL]at yz⊢;exact yz)
       ·push fg at hg;have wt:2<=O l:=(by by_contra DJ;have h1:O l=1:=(by have:=Kj hl;omega);obtain⟨a,ha⟩:=m6.mp h1;subst ha;cases a;simp[iL]at hg);set a0:=nK l hl;set b0:=nJ l hl;have hc:l=[a0]++(nH l.tail)++[b0]:=(by
           have h1:l=a0::l.tail:=(lQ hl).symm;have hh:l.tail≠[]:=(by intro ht;have:=Zz O h1;simp[ht]at this;omega);have h2:l.tail=nH l.tail++[nJ l.tail hh]:=(j2 hh).symm;have hj:nJ l.tail hh=b0:=(by
              have:nJ (a0::l.tail) (ZF _ _)=nJ l.tail hh:=gU hh
              calc nJ l.tail hh=nJ (a0::l.tail) (ZF _ _):=this.symm
               _=b0:=(by simp[b0,<-h1]))
           rw[hj]at h2
           calc l=a0::l.tail:=h1
            _=a0::(nH l.tail++[b0]):=(by rw[<-h2])
            _=[a0]++nH l.tail++[b0]:=(by simp))
        set hk:=nH l.tail;have wk:O hk+2=O l:=(by have:=Zz O hc;simp[hk]at this⊢;omega);have hb:gw hk:=(by have h1:l.IsChain (λa b=>a.1=b.1->a.2=b.2):=hi;have h2:(hk++[b0]).IsChain (λa b=>a.1=b.1->a.2=b.2):=(by rw[hc]at h1;have hf:(a0::(hk++[b0])).IsChain (λa b=>a.1=b.1->a.2=b.2):=(by simpa using h1);exact hf.tail);exact(W e_ h2).1);obtain⟨g,u,hd,he,zE⟩:=ih (O hk) (by omega) hk c7 hb;refine⟨g*K (a9 [a0]),u,hd,?_,by omega⟩;rw[he,hc,show b0=iL a0 from hg];simp only[aE,br];group)
 obtain⟨g,u,hn,hm,ho⟩:=hp (O (nz w)) (nz w) c7 f7;rw[d]at hm;exact⟨g,u,hn,hm,ho⟩
noncomputable def fN {α:Type*}[ad α](σ:a_ α)(d:α):ce:=ic (qF σ d)
lemma Qo {α:Type*}[ad α](σ:a_ α)(d:α):0<fN σ d:=(f9 (qF σ d)).1
lemma Qn {α:Type*}[ad α](σ:a_ α)(d:α):(σ^fN σ d) d=d:=(f9 (qF σ d)).2
lemma qQ {α:Type*}[ad α](σ:a_ α)(d:α)
{i:ce}(hb:0< i)(ha:i<fN σ d):(σ^i) d≠d:=λΗ=>i4 (qF σ d) ha ⟨hb,Η⟩
lemma q3 {α:Type*}[ad α](σ:a_ α)(d:α):fN σ d=1↔σ d=d:=by
 constructor
 ·intro h;have:=Qn σ d;rwa[h,lF]at this
 ·intro h;have CB:fN σ d<=1:=gF _ ⟨mE,by rwa[lF]⟩;have nZ:=Qo σ d;omega
lemma q5 {α β:Type*}[ad α][ad β]
(σ:a_ α)(τ:a_ β)(a:α)(b:β)
(ha:Πk:ce,(σ^k) a=a↔(τ^k) b=b):fN σ a=fN τ b:=by
 apply gD
 ·by_contra hb;push fg at hb;exact qQ σ a (Qo τ b) hb (R (ha _) (Qn τ b))
 ·by_contra hb;push fg at hb;exact qQ τ b (Qo σ a) hb (W (ha _) (Qn σ a))
def fL {α:Type*}[ad α](σ:a_ α)(d:α):ae α:=(jY (fN σ d)).map λi=>(σ^i) d
@[simp] lemma bd {α:Type*}[ad α](σ:a_ α)(d:α):O (fL σ d)=fN σ d:=by simp[fL]
lemma cd {α:Type*}[ad α](σ:a_ α)(d:α):fL σ d≠[]:=by intro h;have:=Zz O h;simp[bd]at this;exact(Qo σ d).ne' this
lemma s {α:Type*}[ad α](σ:a_ α)(d:α):nK (fL σ d) (cd σ d)=d:=by rw[w];simp[fL]
lemma QJ {α:Type*}[ad α](σ:a_ α)(d:α):fL σ d=d::(fL σ d).tail:=by have:=(lQ (cd σ d)).symm;rwa[s]at this
lemma qu {α:Type*}[ad α](σ:a_ α)(d:α):(fL σ d).tail=[]↔σ d=d:=by
 rw[<-q3];have h:=Zz O (QJ σ d);simp only[bd,ZX]at h;constructor
 ·intro ht;rw[ht]at h;simpa using h
 ·intro hm;exact jw (by omega)
lemma aq {α:Type*}[ad α](σ:a_ α)(d x:α):x∈fL σ d↔d2 σ d x:=by
 simp only[fL,d1,k8];constructor
 ·rintro⟨i,_,rfl⟩;exact⟨i,by rw[d3]⟩
 ·intro h;obtain⟨k,hk⟩:=aV σ h;refine⟨k%fN σ d,ZP k (Qo σ d),?_⟩;rw[Qs σ (Qn σ d),hk]
lemma bL {α:Type*}[ad α](σ:a_ α)(d:α):(fL σ d).Nodup:=by
 unfold fL;apply ae.Nodup.map_on
 ·intro i hi j hj ha;rw[k8]at hi hj;by_contra hb;rcases kc hb with DJ|Dt
  ·have:(σ^(j-i)) d=d:=(by apply nw (σ^i);change((σ^i)*(σ^(j-i))) d=(σ^i) d;rw[<-iK,ne DJ.le,ha]);exact qQ σ d (by omega) (by omega) this
  ·have:(σ^(i-j)) d=d:=(by apply nw (σ^j);change((σ^j)*(σ^(i-j))) d=(σ^j) d;rw[<-iK,ne Dt.le,ha]);exact qQ σ d (by omega) (by omega) this
 ·exact l_
lemma qI {α:Type*}[ad α][cc α](σ:a_ α)(d:α):fN σ d=N (b4.filter λx:α=>V σ x=V σ d):=by
 rw[<-bd σ d,<-Ks (bL σ d)];congr 1;ext x;simp only[gL,aq,a7,b6,gV];constructor
 ·intro h;exact Zg h.symm
 ·intro h;exact(Zh h).symm
lemma qA {α:Type*}[ad α][cc α]
(σ:a_ α){a b:α}(h:d2 σ a b):fN σ a=fN σ b:=by rw[qI,qI];congr 1;ext x;have ha:V σ a=V σ b:=Zg h;simp[ha]
lemma qW {α:Type*}[ad α][cc α]
(σ:a_ α)(d:α)(k:ce):fL σ ((σ^k) d)=(fL σ d).rotate k:=by
 have hb:d2 σ d ((σ^k) d):=⟨k,by rw[d3]⟩;have ha:fN σ ((σ^k) d)=fN σ d:=(qA σ hb).symm;apply gx
 ·simp[bd,ha]
 ·intro i h1 h2;simp only[fL,no,Kg,gK,ZV,ae.length_range]at h1 h2⊢;rw[ha]at h1;rw[show (σ^i) ((σ^k) d)=(σ^(i+k)) d by change((σ^i)*(σ^k)) d=_;rw[<-iK]];exact(Qs σ (Qn σ d)).symm
lemma qf {α:Type*}[ad α][cc α]
(σ:a_ α){a b:α}(h:d2 σ a b):∃k:ce,fL σ b=(fL σ a).rotate k:=by obtain⟨k,rfl⟩:=aV σ h;exact⟨k,qW σ a k⟩
lemma QH {α:Type*}[ad α][cc α]
(σ:a_ α)(l:ae α)(hm:l≠[])(hb:l.Nodup)
(hc:l.IsChain (λa b=>b=σ a))
(hd:σ (nJ l hm)=nK l hm):fL σ (nK l hm)=l:=by
 have hf:Π(i:ce) (hi:i< O l),l[i]=(σ^i) (nK l hm):=(by
    intro i;induction i with
     |zero=>intro hi;simp[w]
     |succ i ih=>intro hi;have he:=d4.mp hc i (by omega);rw[he,ih (by omega),ZU,Zo])
 have ha:(σ^O l) (nK l hm)=nK l hm:=(by have hg:0< O l:=Kj hm;rw[<-gJ hg,ZU,Zo,<-hf (O l-1) (by omega),<-gH hm,hd]);have hh:fN σ (nK l hm)=O l:=(by have hn:fN σ (nK l hm)<=O l:=(by unfold fN;convert gF (qF σ (nK l hm)) ⟨Kj hm,ha⟩);have ho:O l<=fN σ (nK l hm):=(by by_contra DJ;have hk:fN σ (nK l hm)< O l:=(by omega);have hg:=Qo σ (nK l hm);have hl:l[fN σ (nK l hm)]'hk=l[0]'(Kj hm):=(by rw[hf _ hk,hf 0 (Kj hm),pow_zero,jE,Qn]);have hj:=(W j1 hb) (a₁:=⟨fN σ (nK l hm),hk⟩) (a₂:=⟨0,Kj hm⟩) hl;have:fN σ (nK l hm)=0:=Zz gP hj;omega);exact gD hn ho);apply gx
 ·simp[bd,hh]
 ·intro i h1 h2;simp only[fL,Kg,gK];exact(hf i h2).symm
lemma cx {α:Type*}[ad α](σ:a_ α)(d:α):(fL σ d).IsChain (λa b=>b=σ a):=by rw[d4];intro i hi;simp only[fL,Kg,gK];rw[ZU,Zo]
lemma B {α:Type*}[ad α](σ:a_ α)(d:α):σ (nJ (fL σ d) (cd σ d))=nK (fL σ d) (cd σ d):=by have hm:=Qo σ d;have ha:nJ (fL σ d) (cd σ d)=(σ^(fN σ d-1)) d:=(by rw[gH];simp[fL]);rw[ha,s,<-Zo,<-ZU,gJ hm,Qn]
lemma qT {α:Type*}[ad α][cc α](σ:a_ α):∑q:nR σ,fN σ q.out=a6 α:=by have ha:=kD (f:=V σ) (s:=b4) (t:=b4) (λ_ _=>b6 _);simp only[c6]at ha;rw[ha];refine h_ rfl λq _=>?_;rw[qI,show V σ q.out=q from Zi q]
def fW {α:Type*}[ad α](σ:a_ α)(t:α->S)(d:α):F:=a9 ((fL σ d).map t)
lemma bq {α:Type*}[ad α][cc α]
(σ:a_ α)(t:α->S){a b:α}(h:d2 σ a b):∃g:F,fW σ t b=g*fW σ t a*K g:=by obtain⟨k,hk⟩:=qf σ h;unfold fW;rw[hk,ae.map_rotate];exact qt _ k
lemma fw {α:Type*}[ad α](σ:a_ α)
(t:α->S)(d:α):fW σ t d=a9 [t d]*a9 (((fL σ d).tail).map t):=by
 unfold fW
 conv_lhs=>rw[QJ σ d]
 rw[ZY,<-kK,aE]
def iF (T:ac F)(l:ae F):Prop:=Πx∈l,∃r∈T,∃g:F,x=g*r*K g\/x=g*K r*K g
def iM (T:ac F)(w:F)(m:ce):Prop:=Πl':ae F,iF T l'->nF l'=w->m<=O l'
lemma bJ (T:ac F):iF T []:=by simp[iF]
lemma Qi {T:ac F}{tm zp:ae F}(h1:iF T tm)(h2:iF T zp):iF T (tm++zp):=λx hx=>(W f3 hx).elim (h1 x) (h2 x)
lemma eD {T:ac F}{l:ae F}(h:iF T l)(c:F):iF T (l.map λx=>c*x*K c):=λx hx=>by
 rcases W d1 hx with ⟨y,hy,rfl⟩
 rcases h y hy with ⟨r,hr,g,rfl|rfl⟩
 ·exact⟨r,hr,c*g,a8 (by group)⟩
 ·exact⟨r,hr,c*g,a5 (by group)⟩
lemma QP {T:ac F}{w:F}(h:iF T [w])(c:F):iF T [c*w*K c]:=by simpa using eD h c
lemma QN {T:ac F}{w:F}(h:iF T [w]):iF T [K w]:=λx hx=>by
 rw[W jh hx]
 rcases h w (j5 w)with ⟨r,hr,g,rfl|rfl⟩
 ·exact⟨r,hr,g,a5 (by group)⟩
 ·exact⟨r,hr,g,a8 (by group)⟩
def SP (T:ac F)(w:F)(k:ce)(ws:ae F):Prop:=Π(fs:ae (ae F)) (ha:O fs=O ws),(Π(i:ce) (h:i< O ws),iF T (fs[i]'(ha.symm▸h))/\ nF (fs[i]'(ha.symm▸h))=ws[i])->∃l:ae F,iF T l/\ nF l=w/\ O l=k+(fs.map O).sum
lemma SP.fC (T:ac F):SP T 1 0 []:=λfs cg _=>by
 have:fs=[]:=jw cg;subst this;exact⟨[],bJ T,rfl,by simp⟩
lemma SP.j {T:ac F}{w:F}(h:iF T [w]):SP T w 1 []:=
 λfs cg _=>by
  have:fs=[]:=jw cg;subst this;exact⟨[w],h,by simp,by simp⟩
lemma SP.aC (T:ac F)(w:F):SP T w 0 [w]:=λfs cg pj=>by obtain ⟨a,rfl⟩:=m6.mp cg;obtain⟨hb,ha⟩:=pj 0 (by simp);exact⟨a,hb,by simpa using ha,by simp⟩
lemma SP.dZ {T:ac F}{w:F}{k:ce}{ws:ae F}
(h:SP T w k ws)(c:F):SP T (c*w*K c) k ws:=λfs cg pj=>by
 obtain⟨l,hc,ha,hb⟩:=h fs cg pj;refine⟨l.map λx=>c*x*K c,eD hc c,?_,by simp[hb]⟩
 rw[OMA.R_mo_55737_R1_H1_R1.au,ha]
lemma SP.i {T:ac F}{w w':F}{k:ce}{ws:ae F}
(h:SP T w k ws)(hc:∃c:F,w'=c*w*K c):SP T w' k ws:=by obtain⟨c,rfl⟩:=hc;exact h.dZ c
lemma SP.ei {T:ac F}{Ι Θ:F}{DY DX:ce}{nU nV:ae F}
(h1:SP T Ι DY nU)(h2:SP T Θ DX nV):SP T (Ι*Θ) (DY+DX) (nU++nV):=λfs cg pj=>by
 have ha:fs=fs.take (O nU)++fs.drop (O nU):=(jA _ _).symm;have hd:O (fs.take (O nU))=O nU:=(by simp[jI];rw[ZW]at cg;omega);have hb:O (fs.drop (O nU))=O nV:=by simp[kd];rw[ZW]at cg;omega
 obtain⟨l1,he,hj,hf⟩:=h1 (fs.take (O nU)) hd (λi hi=>by
  have:=pj i (by rw[ZW];omega)
  simpa[l3,Kk hi]using this)
 obtain⟨l2,hc,hh,hg⟩:=h2 (fs.drop (O nU)) hb (λi hi=>by
  have:=pj (O nU+i) (by rw[ZW];omega)
  simpa[kW,z (lZ _ _)]using this)
 refine⟨l1++l2,Qi he hc,by rw[Kq,hj,hh],?_⟩
 rw[ZW,hf,hg]
 have hs:(fs.map O).sum=((fs.take (O nU)).map O).sum+((fs.drop (O nU)).map O).sum:=by
  conv_lhs=>rw[ha]
  rw[ZZ,Kh]
 omega
lemma SP.b {T:ac F}{a w:F}{k:ce}{ws:ae F}
(ha:iF T [a])(h:SP T w k ws):SP T (a*w) (k+1) ws:=by have:=(SP.j ha).ei h;simpa[jX]using this
lemma SP.suffix_fac {T:ac F}{w a:F}{k:ce}{ws:ae F}
(h:SP T w k ws)(ha:iF T [a]):SP T (w*a) (k+1) ws:=by simpa using h.ei (SP.j ha)
lemma SP.swap_fac_left {T:ac F}{a Ι Θ:F}{k:ce}{ws:ae F}
(ha:iF T [a])(hb:Θ=a*Ι)(h:SP T Ι k ws):SP T Θ (k+1) ws:=by rw[hb];exact h.b ha
lemma SP.of_empty {T:ac F}{w:F}{k:ce}(h:SP T w k []):∃l:ae F,iF T l/\ nF l=w/\ O l=k:=by simpa using h [] rfl (λ_ hi=>absurd hi (by simp))
lemma SP.E {T:ac F}{w:F}{k:ce}{ws:ae F}{ms:ae ce}
(ht:SP T w k ws)(ho:iM T w (k+ms.sum))
(hl:O ms=O ws)
(hh:Π(i:ce) (h:i< O ws),∃l:ae F,iF T l/\ nF l=ws[i]/\ O l=ms[i]'(hl.symm▸h))
(j:ce)(hj:j< O ws):iM T ws[j] (ms[j]'(hl.symm▸hj)):=by
 intro l' hq hf;classical
 let fs:ae (ae F):=(jY (O ws)).map λi=>if i=j then l' else if hr:i< O ws then choose (hh i hr) else[];have hk:O fs=O ws:=(by simp[fs]);obtain⟨xX,hc,ha,wu⟩:=ht fs hk (λi hi=>by
    simp only[fs,Kg,gK];by_cases hp:i=j
    ·subst hp;simp[hq,hf]
    ·simp only[b3 hp,dif_pos hi];have hs:=Z0 (hh i hi);exact⟨hs.1,hs.2.1⟩)
 have Cf:=ho xX hc ha;have CL:(fs.map O).sum+ms[j]'(hl.symm▸hj)=ms.sum+O l':=(by
    let f:ce->ce:=λi=>if hr:i< O ws then ms[i]'(hl.symm▸hr)else 0;have he:(fs.map O).sum= ∑i∈ d6 (O ws),(if i=j then O l' else f i):=(by
       have hn:fs.map O=(jY (O ws)).map λi=>if i=j then O l' else f i:=(by
          simp only[fs,Ka];apply nl;intro i hi;have hr:i< O ws:=k8.mp hi;dsimp only[kL,f];split_ifs with hp
          ·rfl
          ·exact(Z0 (hh i hr)).2.2)
       rw[hn,<-ae.sum_toFinset _ l_,nj])
    have hd:ms.sum=∑i∈ d6 (O ws),f i:=(by
       have hg:ms=(jY (O ws)).map f:=(by
          apply gx
          ·simp[hl]
          ·intro i h1 h2;simp only[Kg,gK,f];have hr:i< O ws:=(by omega);simp[hr])
       conv_lhs=>rw[hg]
       rw[<-ae.sum_toFinset _ l_,nj])
    rw[he,hd];have hm:j∈ d6 (O ws):= R il hj;rw[<-lX _ _ hm,<-lX _ _ hm];have hb: ∑x∈(d6 (O ws)).erase j,(if x=j then O l' else f x)= ∑x∈(d6 (O ws)).erase j,f x:=h_ rfl λx hx=>(by simp[(W b9 hx).1]);rw[hb];simp only[jr,f,dif_pos hj];omega)
 omega
structure P (T:ac F)(L:ce) extends Ad where
 t:D->S
 C:Πd,t (J d)=iL (t d)
 H:D
 Y:nC J I=1
 ak:X I+X (J.trans I)=a6 D/2+2
 ax:Πd,¬(d2 I) d H->fN I d=L/\iF T [fW I t d]
namespace P
variable {T:ac F} {L:ce}
def aB (M:P T L):ac (nR M.I):=b4.erase (V M.I M.H)
def nO (M:P T L):ce:=N M.aB
lemma ag (M:P T L):M.nO+1=X M.I:=by unfold nO aB X;rw[f6 (b6 _),c6];have:= R d8 (⟨V M.I M.H⟩:dl (nR M.I));omega
def ao (M:P T L):ce:=fN M.I M.H
def an (M:P T L):F:=fW M.I M.t M.H
lemma e (M:P T L):a6 M.D=M.ao+L*M.nO:=by
 rw[<-qT M.I];rw[<-lX b4 (λq:nR M.I=>fN M.I q.out) (b6 (V M.I M.H))];congr 1
 ·exact qA M.I (Zh (Zi (V M.I M.H)))
 ·have ha:∑q∈ b4.erase (V M.I M.H),fN M.I q.out= ∑_q∈M.aB,L:=h_ rfl λq hq=>(by have hb:q≠V M.I M.H:=(W b9 hq).1;exact(M.ax q.out λD2=>hb (by rw[<-Zi q];exact Zg D2)).1);rw[ha,gG,jl,gO,nO]
lemma aH (M:P T L)(tz:1<=M.nO):∃d:M.D,d2 M.I d M.H/\¬(d2 M.I) (M.J d) M.H:=by
 by_contra ha;push fg at ha;have hd:Πa b:M.D,(cS M.J M.I).r a b->(d2 M.I a M.H↔d2 M.I b M.H):=(by
    intro a b hc;induction hc with
     |rel x y oh=>
      rcases oh with rfl|rfl
      ·constructor
       ·exact ha x
       ·intro hr;have:=ha (M.J x) hr;rwa[M.Q]at this
      ·constructor
       ·intro hx;exact(Zl ⟨1,by simp⟩).trans hx
       ·intro hy;exact jy ⟨1,by simp⟩ hy
     |refl _=>rfl
     |symm _ _ _ ih=>exact ih.symm
     |trans _ _ _ _ _ ih1 ih2=>exact E8 ih1 ih2)
 have h1:Πx:M.D,(cS M.J M.I).r M.H x:=λx=>Zh (W e3 M.Y.le (mC M.J M.I M.H) (mC M.J M.I x));have hb:Πx:M.D,V M.I x=V M.I M.H:=λx=>Zg ((W (hd M.H x (h1 x))) .rfl);have xT:X M.I=1:=(by unfold X;have:Πq:nR M.I,q=V M.I M.H:=λq=>b_ q hb;exact gD (R e3 λa b=>by rw[this a,this b]) (R d8 ⟨V M.I M.H⟩));have:=M.ag;omega
def a (M:P T L){d:M.D}(hd:d2 M.I d M.H):P T L where
 toAd:=M.toAd
 t:=M.t
 C:=M.C
 H:=d
 Y:=M.Y
 ak:=M.ak
 ax:=λx hx=>M.ax x λh=>hx (h.trans hd.symm)
@[simp] lemma tA (M:P T L){d:M.D}(hd:d2 M.I d M.H):(M.a hd).nO=M.nO:=by have h1:=(M.a hd).ag;have h2:=M.ag;change(M.a hd).nO+1=X M.I at h1;omega
@[simp] lemma s0 (M:P T L){d:M.D}(hd:d2 M.I d M.H):(M.a hd).ao=M.ao:=qA M.I hd
end P
lemma fx {α:Type}[ad α][cc α]
(J I:a_ α)(hi:Πx,J (J x)=x)(hn:Πx,J x≠x)
{d:α}(hv:¬(d2 I) d (J d))
(he:¬(I d=d/\I (J d)=J d)):let hB:a_ α:=J.trans I;let v1:=swap d (hB d)*hB;let v2:=swap (J d) (v1 (J d))*v1
 ∃(hG:v2 d=d) (hC:v2 (J d)=J d),let hD:=rR J hi d;let hw:=rF v2 hG hC;let hz:=hD.trans hw
  a6 (DP J d)+2=a6 α/\X hw=X hB/\X hz+1=X I/\nC hD hz<=nC J I/\
  (Π(x:DP J d),
   (hz x).1=if I x.1=d then(if I (J d)=J d then I d else I (J d))
    else if I x.1=J d then(if I d=d then I (J d)else I d)
    else I x.1):=by
 intro hB v1 v2;have hJ:d≠J d:=(hn d).symm;have hK:hB d≠d:=λh=>hv (Zl ⟨1,by simpa[hB,Zu]using h⟩);have hO:hB (J d)≠J d:=λh=>hv ⟨1,by simpa[hB,Zu,hi]using h⟩;have hA:¬(hB d=J d/\hB (J d)=d):=λ⟨h1,h2⟩=>he ⟨by simpa[hB,Zu,hi]using h2,by simpa[hB,Zu]using h1⟩;obtain⟨hG,hC,r3,hh⟩:=QQ J hB hi hn hK hO hA;set f1:a_ α:=J.trans v1;set f2:a_ α:=J.trans v2;set hD:=rR J hi d;set hw:=rF v2 hG hC;set hz:=hD.trans hw;have ht:a6 (DP J d)+2=a6 α:=Qh hJ;have Ez:X v1=X hB+1:=T hB (gz hK) ⟨1,by simp⟩;have hk:J d≠v1 (J d):=(by
    intro hP;have:swap d (hB d) (hB (J d))=J d:=hP.symm;by_cases h1:hB (J d)=d
    ·rw[h1,M]at this;exact hA ⟨this,h1⟩
    ·by_cases h2:hB (J d)=hB d
     ·exact hJ (nw hB h2.symm)
     ·rw[Zq h1 h2]at this;exact hO this)
 have Ey:X v2=X v1+1:=T v1 hk ⟨1,by simp⟩;have hV:X hw=X hB:=(by have t4:=qD v2 hJ hG hC;rw[show hw=rF v2 hG hC from rfl];omega);have hs:f1=swap d (hB d)*I:=(by ext x;simp[f1,v1,hB,Zu,hi]);have hp:f2=swap (J d) (v1 (J d))*f1:=(by ext x;simp[f2,v2,f1,Zu]);have hH:f2 d=J d:=hC;have hE:f2 (J d)=d:=(by change v2 (J (J d))=d;rw[hi];exact hG);have p_:X hz+1=X f2:=(by rw[show hz=Ql f2 hH hE from qj J v2 hi hG hC];exact qC f2 hJ hH hE);have hI:v1 d=d:=(by simp[v1,Zo,Zs]);have hy:f1 (J d)=d:=(by simp[f1,Zu,hi,hI]);have hq:d2 f1 (J d) (v1 (J d)):=⟨2,by change f1 (f1 (J d))=_;rw[hy];rfl⟩;have zz:X f2=X f1+1:=(by rw[hp];exact T f1 hk hq);have hr:I (J d)=hB d:=rfl;have xT:X f1+1=X I:=(by rw[hs];exact qv I λh'=>hv (by rw[<-hr]at h';exact h'.trans (Zl ⟨1,by simp⟩)));have hF:X hz+1=X I:=(by omega);have hd:hD.trans hz=hw:=(by ext z;simp[hz,hD,Zu,q8]);have hu:nC hD hz=nC hD hw:=(by rw[L hD hz (q8 J hi d),hd]);have hj:nC J I=nC J hB:=L J I hi;have hL:nC hD hw<=nC J hB:=hh (by have hP:J.trans hB=I:=(by ext x;simp[hB,Zu,hi]);rwa[hP]);refine⟨hG,hC,ht,hV,hF,?_,?_⟩
 ·rw[hu,hj];exact hL
 ·intro x;have hx:(hz x).1=f2 x.1:=rfl;rw[hx,hp,hs];simp only[Zo];have hm:hB d=I (J d):=rfl;have hg:v1 (J d)=swap d (I (J d)) (I d):=(by simp[v1,hB,Zu,Zo,hi]);rw[hm,hg];by_cases h1:I x.1=d
  ·have ho:I d≠d:=λh=>x.2.1 (nw I (h1.trans h.symm));simp only[h1,jr,M];by_cases hM:I (J d)=J d
   ·rw[if_pos hM,hM];have hf:I d≠J d:=λh=>hv ⟨1,by simpa using h⟩;rw[Zq ho hf,M]
   ·have hb:I d≠I (J d):=λh=>hJ (nw I h);rw[b3 hM,Zq ho hb,Zq hM (gz hb)]
  ·by_cases h2:I x.1=J d
   ·have hl:I (J d)≠J d:=λh=>x.2.2 (nw I (h2.trans h.symm));simp only[h2,b3 hJ.symm,jr];rw[Zq hJ.symm (gz hl)];by_cases hN:I d=d
    ·rw[if_pos hN,hN,M,M]
    ·have hb:I d≠I (J d):=λh=>hJ (nw I h);rw[b3 hN,Zq hN hb,M]
   ·simp only[b3 h1,b3 h2];have ha:I x.1≠I (J d):=λh=>x.2.2 (nw I h);have hc:I x.1≠I d:=λh=>x.2.1 (nw I h);rw[Zq h1 ha];by_cases hN:I d=d
    ·rw[hN,M,Zq h2 ha]
    ·have hb:I d≠I (J d):=λh=>hJ (nw I h);rw[Zq hN hb,Zq h2 hc]
def Ad.rC (M:Ad)(q:av M.J M.I):Ad where
 D:={x:M.D//mC M.J M.I x=q}
 J:=
  { toFun:=λx=>⟨M.J x.1,by
     have h:mC M.J M.I (M.J x.1)=mC M.J M.I x.1:=Zg (Zf _ _ (Zd x.1 (M.J x.1) (a8 rfl)))
     rw[h,x.2]⟩
    invFun:=λx=>⟨M.J x.1,by
     have h:mC M.J M.I (M.J x.1)=mC M.J M.I x.1:=Zg (Zf _ _ (Zd x.1 (M.J x.1) (a8 rfl)))
     rw[h,x.2]⟩
    left_inv:=λx=>Zx (M.Q x.1)
    right_inv:=λx=>Zx (M.Q x.1)}
 I:=
  { toFun:=λx=>⟨M.I x.1,by
     have h:mC M.J M.I (M.I x.1)=mC M.J M.I x.1:=Zg (Zf _ _ (Zd x.1 (M.I x.1) (a5 rfl)))
     rw[h,x.2]⟩
    invFun:=λx=>⟨M.I.symm x.1,by
     have h:mC M.J M.I (M.I.symm x.1)=mC M.J M.I x.1:=
      Zg (by
       have hr:(cS M.J M.I).r (M.I.symm x.1) (M.I (M.I.symm x.1)):=Zd (M.I.symm x.1) (M.I (M.I.symm x.1)) (a5 rfl)
       rwa[Zv]at hr)
     rw[h,x.2]⟩
    left_inv:=λx=>Zx (M.I.symm_apply_apply x.1)
    right_inv:=λx=>Zx (M.I.apply_symm_apply x.1)}
 Q:=λx=>Zx (M.Q x.1)
 ab:=λx h=>M.ab x.1 (Zz b7 h)
lemma Ad.nP (M:Ad)(q:av M.J M.I):nC (M.rC q).J (M.rC q).I=1:=by
 have rc:dl (M.rC q).D:=b_ q λx=>⟨⟨x,rfl⟩⟩;have nZ:0<nC (M.rC q).J (M.rC q).I:= R d8 ⟨mC _ _ (lN _)⟩;have CB:nC (M.rC q).J (M.rC q).I<=1:=(by
    unfold nC;refine R e3 λDG DF=>gT DG DF λa b=>?_;apply Zg;have E:(cS M.J M.I).r a.1 b.1:=Zh (E8 a.2 b.2.symm);have ha:Πx y:M.D,(cS M.J M.I).r x y->Π(hx:mC M.J M.I x=q) (hy:mC M.J M.I y=q),(cS (M.rC q).J (M.rC q).I).r ⟨x,hx⟩ ⟨y,hy⟩:=(by
       intro x y hb;induction hb with
        |rel u v Φ=>
         intro hu hv;rcases Φ with rfl|rfl
         ·exact Zd _ _ (a8 rfl)
         ·exact Zd _ _ (a5 rfl)
        |refl _=>intro hx hy;exact gI _
        |symm _ _ _ ih=>intro hy hx;exact Zf _ _ (ih hx hy)
        |trans u v w Φ za ih1 ih2=>intro hu hw;have hv:mC M.J M.I v=q:= E8 (Zg Φ).symm hu;exact Ze _ _ _ (ih1 hu hv) (ih2 hv hw))
    exact ha a.1 b.1 E a.2 b.2)
 omega
lemma Ad.nS (M:Ad)(q:av M.J M.I)
(a b:(M.rC q).D):d2 (M.rC q).I a b↔d2 M.I a.1 b.1:=by
 have ha:Πn:fV,(((M.rC q).I^n) a).1=(M.I^n) a.1:=(by
    intro n;induction n using f0 generalizing a with
     |zero=>rfl
     |succ n ih=>rw[e8,c5,Zo,e8,c5,Zo];exact ih ((M.rC q).I a)
     |pred n ih=>rw[f5,c5,Zo,f5,c5,Zo];exact ih (K (M.rC q).I a))
 exact⟨λ⟨k,hk⟩=>⟨k,by rw[<-ha,hk]⟩,λ⟨k,hk⟩=>⟨k,Zx (by rw[ha,hk])⟩⟩
lemma Ad.j (M:Ad)(q:av M.J M.I)
(a:(M.rC q).D):(fL (M.rC q).I a).map b7=fL M.I a.1:=by
 have hc:Πn:ce,(((M.rC q).I^n) a).1=(M.I^n) a.1:=(by
    intro n;induction n with
     |zero=>rfl
     |succ n ih=>rw[ZU,Zo,ZU,Zo];change M.I (((M.rC q).I^n) a).1=M.I ((M.I^n) a.1);rw[ih])
 have hb:fN (M.rC q).I a=fN M.I a.1:=q5 _ _ a a.1 λk=>(by rw[<-hc k];exact ln);have ha:(fL (M.rC q).I a).map b7=(jY (fN (M.rC q).I a)).map λi=>(((M.rC q).I^i) a).1:=(by unfold fL;exact Ka);rw[ha,hb];unfold fL;apply nl;intro i _;exact hc i
lemma Ad.c (M:Ad)(σ:a_ M.D)
(hc:Πx,mC M.J M.I (σ x)=mC M.J M.I x)
(pL:Πq:av M.J M.I,a_ (M.rC q).D)
(vo:Πq x,(pL q x).1=σ x.1):∑q:av M.J M.I,X (pL q)=X σ:=by
 have ha:Πx y,d2 σ x y->mC M.J M.I x=mC M.J M.I y:=(by
    rintro x y ⟨k,hk⟩;have hb:Πz,mC M.J M.I (K σ z)=mC M.J M.I z:=λz=>(by have:=hc (K σ z);rw[show σ (K σ z)=z from σ.apply_symm_apply z]at this;exact this.symm);have hp:Πn:fV,Πz,mC M.J M.I ((σ^n) z)=mC M.J M.I z:=(by
       intro n;induction n using f0 with
        |zero=>intro _;rfl
        |succ n ih=>intro z;rw[e8,c5,Zo,ih,hc]
        |pred n ih=>intro z;rw[f5,c5,Zo,ih,hb])
    rw[<-hk,hp k x])
 have r9:Πq (x:(M.rC q).D),(K (pL q) x).1=K σ x.1:=λq x=>(by apply nw σ;rw[<-vo q,show pL q (K (pL q) x)=x from (pL q).apply_symm_apply x,show σ (K σ x.1)=x.1 from σ.apply_symm_apply x.1]);have hd:Πq (n:fV) (a:(M.rC q).D),((pL q^n) a).1=(σ^n) a.1:=(by
    intro q n;induction n using f0 with
     |zero=>intro _;rfl
     |succ n ih=>intro a;rw[e8,c5,Zo,e8,c5,Zo,ih,vo]
     |pred n ih=>intro a;rw[f5,c5,Zo,f5,c5,Zo,ih,r9])
 let e:(Σ q:av M.J M.I,nR (pL q))≃nR σ:=
  { toFun:=λ⟨q,o⟩=>c3 (λx=>V σ x.1) (λa b hg=>by obtain⟨k,hk⟩:=hg;exact Zg ⟨k,by rw[<-hd q k a,hk]⟩) o
    invFun:=c3 (λx=>⟨mC M.J M.I x,V (pL (mC M.J M.I x)) ⟨x,rfl⟩⟩) (λa b hg=>by have hq:mC M.J M.I a=mC M.J M.I b:=ha a b hg;obtain⟨k,hk⟩:=hg;have he:Π(nD nT:av M.J M.I) (hf:nD=nT) (x:(M.rC nD).D) (y:(M.rC nT).D),x.1=a->y.1=b->(⟨nD,V (pL nD) x⟩:Σ q,nR (pL q))=⟨nT,V (pL nT) y⟩:=(by intro nD nT hf x y hx hy;subst hf;refine gq.ext rfl (heq_of_eq ?_);exact Zg ⟨k,Zx (by rw[hd,hx,hy,hk])⟩);exact he _ _ hq ⟨a,rfl⟩ ⟨b,rfl⟩ rfl rfl)
    left_inv:=λ⟨q,o⟩=>b_ o λx=>(by dsimp only[i5];have he:Π(nD nT:av M.J M.I) (hf:nD=nT) (a:(M.rC nD).D) (b:(M.rC nT).D),a.1=b.1->(⟨nD,V (pL nD) a⟩:Σ q,nR (pL q))=⟨nT,V (pL nT) b⟩:=(by intro nD nT hf a b hg;subst hf;congr 1;exact Zz _ (Zx hg));exact he _ _ x.2 ⟨x.1,rfl⟩ x rfl)
    right_inv:=λo=>b_ o λx=>rfl}
 calc∑q:av M.J M.I,X (pL q)
  = a6 (Σ q:av M.J M.I,nR (pL q)):=(by rw[ad.card_sigma];rfl)
  _=X σ:=ZC e
lemma Ad.aO (M:Ad)
(hC:nC M.J M.I=2)
(hG:X M.I+X (M.J.trans M.I)=a6 M.D/2+4)
(nD nT:av M.J M.I)(hi:nD≠nT):let Z:=M.rC nD;let wn:=M.rC nT
 a6 Z.D+a6 wn.D=a6 M.D/\X Z.I+X wn.I=X M.I/\X (Z.J.trans Z.I)+X (wn.J.trans wn.I)=X (M.J.trans M.I)/\X Z.I+X (Z.J.trans Z.I)=a6 Z.D/2+2/\X wn.I+X (wn.J.trans wn.I)=a6 wn.D/2+2:=by intro Z wn;have he:(b4:ac (av M.J M.I))={nD,nT}:=(ac.eq_of_subset_of_card_le (jL _) (by rw[iY hi,c6];exact hC.le)).symm;have ha:a6 Z.D+a6 wn.D=a6 M.D:=(by have hg:=kD (f:=mC M.J M.I) (s:=b4) (t:=b4) (λ_ _=>b6 _);rw[c6,he,li hi]at hg;have h1:a6 Z.D=N (b4.filter λx=>mC M.J M.I x=nD):=l4 (λx=>mC M.J M.I x=nD);have h2:a6 wn.D=N (b4.filter λx=>mC M.J M.I x=nT):=l4 (λx=>mC M.J M.I x=nT);omega);have hb:X Z.I+X wn.I=X M.I:=(by have h:=M.c M.I (λx=>Zg (Zf _ _ (Zd x (M.I x) (a5 rfl)))) (λq=>(M.rC q).I) (λ_ _=>rfl);rw[he,li hi]at h;exact h);have hc:X (Z.J.trans Z.I)+X (wn.J.trans wn.I)=X (M.J.trans M.I):=(by have h:=M.c (M.J.trans M.I) (λx=>by have h1:mC M.J M.I (M.J x)=mC M.J M.I x:=Zg (Zf _ _ (Zd x (M.J x) (a8 rfl)));have h2:mC M.J M.I (M.I (M.J x))=mC M.J M.I (M.J x):=Zg (Zf _ _ (Zd (M.J x) (M.I (M.J x)) (a5 rfl)));exact h2.trans h1) (λq=>(M.rC q).J.trans (M.rC q).I) (λ_ _=>rfl);rw[he,li hi]at h;exact h);have hd:=Z.aK;have hf:=wn.aK;have hh:nC Z.J Z.I=1:=M.nP nD;have hj:nC wn.J wn.I=1:=M.nP nT;rw[hh]at hd;rw[hj]at hf;obtain⟨yw,v9⟩:=ds Z.J Z.Q Z.ab;obtain⟨yv,v8⟩:=ds wn.J wn.Q wn.ab;exact⟨ha,hb,hc,by omega,by omega⟩
lemma QG {α:Type}[ad α][cc α]
(J I:a_ α)(_hi:Πx,J (J x)=x)(hn:Πx,J x≠x)
{d:α}(hC:¬(d2 I) d (J d))
(hh:¬(I d=d/\I (J d)=J d))
(nA:a_ (DP J d))
(hw:Πx:DP J d,(nA x).1=if I x.1=d then(if I (J d)=J d then I d else I (J d))
  else if I x.1=J d then(if I d=d then I (J d)else I d)
  else I x.1):let wi:=(fL I d).tail;let wl:=(fL I (J d)).tail
 ∃(hH:wi++wl≠[]) (hL:Πx∈wi++wl,x≠d/\x≠J d),(fL nA ⟨nK (wi++wl) hH,hL _ (ZH hH)⟩).map b7=wi++wl/\(Π(x:DP J d),¬(d2 I) x.1 d->¬(d2 I) x.1 (J d)->(fL nA x).map b7=fL I x.1):=by
 intro wi wl
 have hB:Πx∈wi,x≠d/\x≠J d:=λx hx=>by
  have hX:d∉wi:=by
   have:=bL I d;rw[QJ I d,gC]at this;exact this.1
  refine⟨λh=>hX (h▸hx),λh=>hC ?_⟩
  have hm:J d∈fL I d:=(by rw[QJ I d];exact Kf d (by rwa[<-h]));exact W (aq I d (J d)) hm
 have hF:Πx∈wl,x≠d/\x≠J d:=λx hx=>by
  have hX:J d∉wl:=by
   have:=bL I (J d);rw[QJ I (J d),gC]at this;exact this.1
  refine⟨λh=>hC ?_,λh=>hX (h▸hx)⟩
  have hm:d∈fL I (J d):=(by rw[QJ I (J d)];exact Kf _ (show d∈wl from h▸hx));exact(W (aq I (J d) d) hm).symm
 have hL:Πx∈wi++wl,x≠d/\x≠J d:=λx hx=>(W f3 hx).elim (hB x) (hF x)
 have hH:wi++wl≠[]:=by intro h;have ⟨h1,h2⟩:=W ae.append_eq_nil_iff h;exact hh ⟨W (qu I d) h1,W (qu I (J d)) h2⟩
 have hD:Πa∈wi,Πb∈wl,a≠b:=λa ha b hb yz=>hC<|by subst yz;have s1:=W (aq I d a) (by rw[QJ I d];exact Kf _ ha);have s2:=W (aq I (J d) a) (by rw[QJ I (J d)];exact Kf _ hb);exact s1.trans s2.symm
 have hS:d≠J d:=(hn d).symm;have hJ:wi.Nodup:=(by have:=bL I d;rw[QJ I d,gC]at this;exact this.2);have hQ:wl.Nodup:=(by have:=bL I (J d);rw[QJ I (J d),gC]at this;exact this.2);have BO:(wi++wl).Nodup:= R iB ⟨hJ,hQ,hD⟩;let hK:ae (DP J d):=(wi++wl).attach.map λ⟨x,hx⟩=>⟨x,hL x hx⟩;have hG:hK.map b7=wi++wl:=(by simp[hK]);have hf:hK≠[]:=λh=>hH (by rw[<-hG,h];simp)
 have hl:hK.Nodup:=by
  have:(hK.map b7).Nodup:=by rwa[hG]
  exact ka b7 this
 have he:Π(a:α) (t:ae α),(a::t).IsChain (λu v=>v=I u)->t.IsChain (λu v=>v=I u):=λ_ _ h=>h.tail
 have wa:Π(a b:DP J d),b.1=I a.1->b.1=(nA a).1:=λa b h=>by rw[hw,<-h,b3 b.2.1,b3 b.2.2]
 have hq:wi.IsChain (λu v=>v=I u):=he d wi (by rw[<-QJ I d];exact cx I d);have ho:wl.IsChain (λu v=>v=I u):=he (J d) wl (by rw[<-QJ I (J d)];exact cx I (J d))
 have hg:Π(a:α) (t:ae α) (ht:t≠[]),(a::t).IsChain (λu v=>v=I u)->nK t ht=I a:=by
  intro a t ht hc
  cases t with
  |nil=>exact absurd rfl ht
  |cons b bs=>exact(W gZ hc).1
 have hk:Π(a:α) (t:ae α) (ht:t≠[]),I (nJ (a::t) (ZF a t))=a->I (nJ t ht)=a:=by
  intro a t ht hc;rwa[gU ht]at hc
 have hd:(wi++wl).IsChain (λu v=>
  v=if I u=d then(if I (J d)=J d then I d else I (J d))
   else if I u=J d then(if I d=d then I (J d)else I d)
   else I u):=by
  refine R e_ ⟨?_,?_,?_⟩
  ·refine mU (λa b _ hb yz=>?_) hq;rw[<-yz,b3 (hB b hb).1,b3 (hB b hb).2]
  ·refine mU (λa b _ hb yz=>?_) ho;rw[<-yz,b3 (hF b hb).1,b3 (hF b hb).2]
  ·intro a ha b hb
   have hR:wi≠[]:=(by intro h;rw[h]at ha;simp at ha);have hW:wl≠[]:=(by intro h;rw[h]at hb;simp at hb);have hV:a=nJ wi hR:=f4 (by rw[ii hR]at ha;exact ha.symm);have h4:b=nK wl hW:=f4 (by rw[gQ hW]at hb;exact hb.symm);subst hV;subst h4
   have h3:I (nJ wi hR)=d:=
    hk d wi hR (by
     have h1:=B I d;rw[s]at h1;have h2:nJ (d::wi) (ZF d wi)=nJ (fL I d) (cd I d):=by congr 1;exact(QJ I d).symm
     rwa[h2])
   have hs:I (J d)≠J d:=λh=>hW (R (qu I (J d)) h);have hz:nK wl hW=I (J d):=hg (J d) wl hW (by rw[<-QJ I (J d)];exact cx I (J d));rw[h3,if_pos rfl,b3 hs,hz]
 have hE:O hK=O (wi++wl):=by rw[<-ZV b7,hG]
 have hA:Π(j:ce) (hj:j< O hK),(hK[j]).1=(wi++wl)[j]'(hE▸hj):=λj hj=>by
  have h1:(hK.map b7)[j]'(by rwa[ZV])=(hK[j]).1:=Kg _;have h2:(hK.map b7)[j]'(by rwa[ZV])=(wi++wl)[j]'(hE▸hj):=(by simp only[hG]);exact E8 h1.symm h2
 have hr:hK.IsChain (λa b=>b=nA a):=by rw[d4];intro i hi;have hv:=d4.mp hd i (by omega);apply Zx;rw[hw,hA (i+1) (by omega),hA i (by omega)];exact hv
 have hp:nA (nJ hK hf)=nK hK hf:=by
  apply Zx
  rw[hw];have hT:(nJ hK hf).1=nJ (wi++wl) hH:=(by rw[gH,gH,hA (O hK-1) (by have:=Kj hf;omega)];simp only[hE]);have hU:(nK hK hf).1=nK (wi++wl) hH:=(by rw[w,w,hA 0 (Kj hf)]);rw[hT,hU]
  by_cases hW:wl=[]
  ·have hR:wi≠[]:=by intro h;exact hH (by simp[h,hW])
   have hY:I (J d)=J d:=W (qu I (J d)) hW;simp only[hW,k6]
   have h3:I (nJ wi hR)=d:=
    hk d wi hR (by
     have h1:=B I d;rw[s]at h1;have h2:nJ (d::wi) (ZF d wi)=nJ (fL I d) (cd I d):=by congr 1;exact(QJ I d).symm
     rwa[h2])
   have hZ:nK wi hR=I d:=hg d wi hR (by rw[<-QJ I d];exact cx I d);rw[h3,if_pos rfl,if_pos hY,hZ]
  ·have hs:I (J d)≠J d:=λh=>hW (R (qu I (J d)) h)
   rw[ig _ hW]
   have h3:I (nJ wl hW)=J d:=
    hk (J d) wl hW (by
     have h1:=B I (J d);rw[s]at h1;have h2:nJ (J d::wl) (ZF _ wl)=nJ (fL I (J d)) (cd I (J d)):=by congr 1;exact(QJ I (J d)).symm
     rwa[h2])
   rw[h3,b3 hS.symm,if_pos rfl]
   by_cases hR:wi=[]
   ·have h0:I d=d:=W (qu I d) hR
    simp only[hR,f8];have hZ:nK wl hW=I (J d):=hg (J d) wl hW (by rw[<-QJ I (J d)];exact cx I (J d));rw[if_pos h0,hZ]
   ·have hu:I d≠d:=λh=>hR (R (qu I d) h)
    rw[is hR];have hZ:nK wi hR=I d:=hg d wi hR (by rw[<-QJ I d];exact cx I d);rw[b3 hu,hZ]
 refine⟨hH,hL,?_,?_⟩
 ·have hI:=QH nA hK hf hl hr hp
  have hy:nK hK hf=⟨nK (wi++wl) hH,hL _ (ZH hH)⟩:=
   Zx (by
    change(nK hK hf).1=nK (wi++wl) hH
    rw[w,w];exact hA 0 (Kj hf))
  rw[hy]at hI;rw[hI,hG]
 ·intro x h5 h6
  have hN:Πk:ce,((nA^k) x).1=(I^k) x.1:=by
   intro k;induction k with
   |zero=>rfl
   |succ k ih=>
    rw[ZU,Zo,hw,ih,ZU,Zo]
    have hO:I ((I^k) x.1)≠d:=λh=>h5 ⟨((k+1:ce):fV),by
     rw[d3,ZU,Zo,h]⟩
    have hP:I ((I^k) x.1)≠J d:=λh=>h6 ⟨((k+1:ce):fV),by
     rw[d3,ZU,Zo,h]⟩
    rw[b3 hO,b3 hP]
  have hM:fN nA x=fN I x.1:=q5 nA I x x.1 λk=>by rw[<-hN k];exact ln
  apply gx
  ·rw[ZV,bd,bd,hM]
  ·intro i h1 h2;simp only[Kg,fL,gK];exact hN i
lemma fD {α:Type}[ad α][cc α]
(J I:a_ α)(hi:Πx,J (J x)=x)(hn:Πx,J x≠x)
{d:α}(hh:I d=J d)(hc:I (J d)≠d):let hp:a_ α:=J.trans I;let v1:=swap d (hp d)*hp
 ∃(hr:v1 d=d) (ho:v1 (J d)=J d),let hq:=rR J hi d;let hk:=rF v1 hr ho;let hl:=hq.trans hk
  a6 (DP J d)+2=a6 α/\X hk+1=X hp/\X hl=X I/\nC hq hl=nC J I/\(Πx:DP J d,(hl x).1=if I x.1=d then I (J d)else I x.1):=by
 intro hp v1;have hs:d≠J d:=(hn d).symm;have hw:hp (J d)=J d:=(by simp[hp,Zu,hi,hh]);have ht:hp d≠d:=(by simpa[hp,Zu]using hc);obtain⟨ho,hr,r5,hV,hF,hC⟩:=(by have h:=Qb J I hi hn hw (by rwa[hi]);simpa only[hi]using h);refine⟨hr,ho,?_,?_,?_,?_,?_⟩
 ·have:=Qh hs;exact this
 ·have t4:=qD v1 hs hr ho;have h1:X v1=X hp+1:=T hp (gz ht) ⟨1,by simp⟩;omega
 ·have hf:J.trans v1=swap d (I (J d))*I:=(by ext x;simp[v1,hp,Zu,hi]);have hb:(rR J hi d).trans (rF v1 hr ho)=Ql (J.trans v1) ho (by change v1 (J (J d))=d;rw[hi];exact hr):=qj J v1 hi hr ho;have p_:=qC (J.trans v1) hs (by change v1 (J d)=J d;exact ho) (by change v1 (J (J d))=d;rw[hi];exact hr);have hu:d2 I d (I (J d)):=⟨2,by change I (I d)=I (J d);rw[hh]⟩;have hd:d≠I (J d):=gz hc;have xT:X (J.trans v1)=X I+1:=(by rw[hf];exact T I hd hu);rw[hb];omega
 ·have ha:(rR J hi d).trans ((rR J hi d).trans (rF v1 hr ho))=rF v1 hr ho:=(by ext z;simp[Zu,q8]);rw[L _ _ (q8 J hi d),ha];rw[L J I hi];have hj:v1 (J (J d))=J (J d):=(by rw[hi];exact hr);have hv:nC (rR J hi (J d)) (rF v1 ho hj)=nC J hp:=(by have hA:(rR J hi (J d)).trans ((rR J hi (J d)).trans (rF v1 ho hj))=rF v1 ho hj:=(by ext z;simp[Zu,q8]);have h1:=L (rR J hi (J d)) ((rR J hi (J d)).trans (rF v1 ho hj)) (q8 J hi (J d));rw[hA]at h1;rw[<-h1,L J I hi|>.symm];simpa only[hi]using hC);let e:DP J d≃DP J (J d):=
   { toFun:=λx=>⟨x.1,⟨x.2.2,by rw[hi];exact x.2.1⟩⟩
     invFun:=λx=>⟨x.1,⟨λhe=>x.2.2 (he.trans (hi d).symm),x.2.1⟩⟩
     left_inv:=λ_=>rfl
     right_inv:=λ_=>rfl}
  have hz:nC (rR J hi d) (rF v1 hr ho)=nC (rR J hi (J d)) (rF v1 ho hj):=(by
     have hm:Πa b:DP J d,(cS (rR J hi d) (rF v1 hr ho)).r a b↔ (cS (rR J hi (J d)) (rF v1 ho hj)).r (e a) (e b):=(by
        intro a b;constructor<;>intro hB
        ·induction hB with
          |rel x y oh=>rcases oh with rfl|rfl<;>[exact Zd _ _ (a8 rfl);exact Zd _ _ (a5 rfl)]
          |refl _=>exact gI _
          |symm _ _ _ ih=>exact Zf _ _ ih
          |trans _ _ _ _ _ ih1 ih2=>exact Ze _ _ _ ih1 ih2
        ·have hg:Πu v:DP J (J d),(cS (rR J hi (J d)) (rF v1 ho hj)).r u v->(cS (rR J hi d) (rF v1 hr ho)).r (e.symm u) (e.symm v):=(by
            intro u v hx;induction hx with
             |rel x y oh=>rcases oh with rfl|rfl<;>[exact Zd _ _ (a8 rfl);exact Zd _ _ (a5 rfl)]
             |refl _=>exact gI _
             |symm _ _ _ ih=>exact Zf _ _ ih
             |trans _ _ _ _ _ ih1 ih2=>exact Ze _ _ _ ih1 ih2)
         simpa using hg (e a) (e b) hB)
     exact ZC
      { toFun:=c3 (λx=>mC _ _ (e x)) (λa b hB=>Zg (W (hm a b) hB))
        invFun:=c3 (λx=>mC _ _ (e.symm x)) (λa b hB=>Zg (R (hm (e.symm a) (e.symm b)) (by simpa using hB)))
        left_inv:=λq=>b_ q λx=>rfl
        right_inv:=λq=>b_ q λx=>(by change mC _ _ (e (e.symm x))=mC _ _ x;simp)})
  rw[hz];exact hv
 ·intro x;change v1 (J x.1)=_;simp only[v1,Zo,hp,Zu,hi];by_cases h1:I x.1=d
  ·rw[if_pos h1,h1,M]
  ·have hy:I x.1≠I (J d):=λh=>x.2.2 (nw I h);rw[b3 h1,Zq h1 hy]
lemma QR {α:Type}[ad α][cc α]
(J I:a_ α)(_hi:Πx,J (J x)=x)(hn:Πx,J x≠x)
{d:α}(hw:I d=J d)(hs:I (J d)≠d)
(nA:a_ (DP J d))
(hu:Πx:DP J d,(nA x).1=if I x.1=d then I (J d)else I x.1):let hQ:=nH (fL I (J d)).tail
 ∃(hG:hQ≠[]) (hK:Πx∈hQ,x≠d/\x≠J d),(fL nA ⟨nK hQ hG,hK _ (ZH hG)⟩).map b7=hQ/\fL I (J d)=J d::(hQ++[d])/\(Π(x:DP J d),¬(d2 I) x.1 d->(fL nA x).map b7=fL I x.1):=by
 intro hQ;set hI:=(fL I (J d)).tail;have hh:I (J d)≠J d:=λh=>hn d (nw I (h.trans hw.symm));have hF:hI≠[]:=λh=>hh (W (qu I (J d)) h);have hC:fL I (J d)=J d::hI:=QJ I (J d);have Cd:(J d::hI).Nodup:=hC▸bL I (J d);have hr:nJ hI hF=d:=nw I (by have hR:=B I (J d);rw[s]at hR;have hO:nJ (fL I (J d)) (cd I (J d))=nJ hI hF:=(by simp[hC,gU hF]);rw[hO]at hR;exact E8 hR hw.symm);have ha:hI=hQ++[d]:=(by change hI=nH hI++[d];rw[<-hr];exact(j2 hF).symm);have hD:fL I (J d)=J d::(hQ++[d]):=(by rw[hC,ha]);have he:nK hI hF=I (J d):=(by have hc:(J d::hI).IsChain (λa b=>b=I a):=hC▸cx I (J d);have h:=g_.mp hc;exact h.1 (nK hI hF) (gQ hF));have hG:hQ≠[]:=(by intro hm;have:hI=[d]:=(by rw[ha,hm];rfl);have h1:nK hI hF=d:=(by simp[w,this]);exact hs (E8 he.symm h1));have ho:(J d::(hQ++[d])).Nodup:=hD▸bL I (J d);have hp:(hQ++[d]).Nodup:=(W gC ho).2;have wY:hQ.Nodup:=(W iB hp).1;have hK:Πx∈hQ,x≠d/\x≠J d:=λx hx=>(by have hA:=(W iB hp).2.2;have hT:J d∉hQ++[d]:=(W gC ho).1;exact⟨λh=>hA x hx d (by simp) h,λh=>hT (by rw[<-h];exact gR [d] hx)⟩);let hJ:ae (DP J d):=hQ.attach.map λ⟨x,hx⟩=>⟨x,hK x hx⟩;have hE:hJ.map b7=hQ:=(by simp[hJ]);have hk:hJ≠[]:=λh=>hG (by rw[<-hE,h];simp);have hl:hJ.Nodup:=ka b7 (by rwa[hE]);have hd:(J d::(hQ++[d])).IsChain (λa b=>b=I a):=hD▸cx I (J d);have hb:hQ.IsChain (λa b=>b=I a):=(W e_ hd.tail).1;have hg:nK hQ hG=I (J d):=(by have:nK hI hF=nK hQ hG:=(by simp[ha,is hG]);rw[<-this,he]);have hf:I (nJ hQ hG)=d:=(by have:=(W e_ hd.tail).2.2;have h:=this (nJ hQ hG) (ii hG) d rfl;exact h.symm);have hB:O hJ=O hQ:=(by rw[<-ZV b7,hE]);have hy:Π(j:ce) (hj:j< O hJ),(hJ[j]).1=hQ[j]'(hB▸hj):=λj hj=>(by have h1:(hJ.map b7)[j]'(by rwa[ZV])=(hJ[j]).1:=Kg _;have h2:(hJ.map b7)[j]'(by rwa[ZV])=hQ[j]'(hB▸hj):=(by simp only[hE]);exact E8 h1.symm h2);have ht:hJ.IsChain (λa b=>b=nA a):=(by refine R d4 λi hi=>?_;have hz:=d4.mp hb i (by omega);apply Zx;rw[hu,hy (i+1) (by omega),hy i (by omega),hz,b3 (by rw[<-hz];exact(hK _ (iC _)).1)]);have hq:nA (nJ hJ hk)=nK hJ hk:=(by apply Zx;have hO:(nJ hJ hk).1=nJ hQ hG:=(by rw[gH,gH,hy (O hJ-1) (by have:=Kj hk;omega)];simp only[hB]);have hP:(nK hJ hk).1=nK hQ hG:=(by rw[w,w,hy 0 (Kj hk)]);rw[hu,hO,hP,hf,if_pos rfl,hg]);refine⟨hG,hK,?_,hD,?_⟩
 ·have hH:=QH nA hJ hk hl ht hq;have hv:nK hJ hk=⟨nK hQ hG,hK _ (ZH hG)⟩:=Zx (by change(nK hJ hk).1=nK hQ hG;rw[w,w];exact hy 0 (Kj hk));rw[hv]at hH;rw[hH,hE]
 ·intro x hS;have hM:Πk:ce,((nA^k) x).1=(I^k) x.1:=(by
     intro k;induction k with
      |zero=>rfl
      |succ k ih=>rw[ZU,Zo,hu,ih,ZU,Zo];have hN:I ((I^k) x.1)≠d:=λh=>hS ⟨((k+1:ce):fV),by rw[d3,ZU,Zo,h]⟩;rw[b3 hN])
  have hL:fN nA x=fN I x.1:=q5 nA I x x.1 λk=>(by rw[<-hM k];exact ln);apply gx
  ·rw[ZV,bd,bd,hL]
  ·intro i h1 h2;simp only[Kg,fL,gK];exact hM i
lemma QM {α:Type}[ad α][cc α]
(J I:a_ α)(_hi:Πx,J (J x)=x)(_hn:Πx,J x≠x)
{wo nB:α}(hj:¬(d2 I) wo nB)
(hq:d2 (J.trans I) (I wo) (I nB)):let hr:=swap (I wo) (I nB)*I
 X (J.trans hr)=X (J.trans I)+1/\X hr+1=X I/\nC J hr<=nC J I/\fL hr (I wo)=fL I (I wo)++fL I (I nB)/\(Πy,¬(d2 I) y wo->¬(d2 I) y nB->fL hr y=fL I y):=by
 intro hr;have hJ:I wo≠I nB:=λh=>hj (by rw[nw I h]);have hV:X (J.trans hr)=X (J.trans I)+1:=(by have hI:J.trans hr=swap (I wo) (I nB)*(J.trans I):=(by ext z;simp[hr,Zu]);rw[hI];exact T _ hJ hq);have hF:X hr+1=X I:=qv I λh=>hj (by exact jy ⟨1,by simp⟩ (h.trans (Zl ⟨1,by simp⟩)));have hC:nC J hr<=nC J I:=(by
    let φ:av J I->av J hr:=c3 (λz=>mC J hr z) λa b hQ=>(by
       apply Zg;induction hQ with
        |rel u v Φ=>
         rcases Φ with rfl|rfl
         ·exact Zd _ _ (a8 rfl)
         ·have hd:(cS J hr).r (I wo) (I nB):=(by
             have hG:d2 hr (I wo) (I nB):=(by
                have h1:Πz,d2 hr z (hr z):=λz=>⟨1,by simp⟩;have hf:Πk:ce,k<fN I (I wo)->(hr^k) (I wo)=(I^k) (I wo):=(by
                   intro k;induction k with
                    |zero=>intro _;rfl
                    |succ k ih=>intro hk;rw[ZU,Zo,ih (by omega),ZU,Zo];have hy:I ((I^k) (I wo))≠I wo:=(by intro hI;have:(I^(k+1)) (I wo)=I wo:=(by rwa[ZU,Zo]);exact qQ I (I wo) (iZ k) hk this);have hz:I ((I^k) (I wo))≠I nB:=λhI=>hj<|(by have s1:d2 I wo ((I^(k+1)) (I wo)):=(by have h0:d2 I wo (I wo):=⟨1,by simp⟩;exact h0.trans ⟨((k+1:ce):fV),by rw[d3]⟩);rw[ZU,Zo,hI]at s1;exact s1.trans (Zl ⟨1,by simp⟩));exact Zq hy hz)
                refine⟨(fN I (I wo):fV),?_⟩;rw[d3];have hm:=Qo I (I wo);rw[<-gJ hm,ZU,Zo,hf (fN I (I wo)-1) (by omega)];change swap (I wo) (I nB) (I ((I^(fN I (I wo)-1)) (I wo)))=I nB;have hh:I ((I^(fN I (I wo)-1)) (I wo))=I wo:=(by have h1:(I*I^(fN I (I wo)-1)) (I wo)=(I^fN I (I wo)) (I wo):=(by rw[<-ZU,gJ hm]);simpa[Zo,Qn]using h1);rw[hh,M])
             obtain⟨k,hk⟩:=aV hr hG;have ht:Πn:ce,(cS J hr).r (I wo) ((hr^n) (I wo)):=(by
                intro n;induction n with
                 |zero=>exact gI _
                 |succ n ih=>exact Ze _ _ _ ih (by rw[ZU,Zo];exact Zd _ _ (a5 rfl)))
             simpa[hk]using ht k)
          by_cases h1:I u=I wo
          ·have:hr u=I nB:=(by simp[hr,h1]);rw[h1];exact Ze _ _ _ (by rw[<-this];exact Zd _ _ (a5 rfl)) (Zf _ _ hd)
          ·by_cases h2:I u=I nB
           ·have:hr u=I wo:=(by simp[hr,h2]);rw[h2];exact Ze _ _ _ (by rw[<-this];exact Zd _ _ (a5 rfl)) hd
           ·have:hr u=I u:=(by simp[hr,Zq h1 h2]);rw[<-this];exact Zd _ _ (a5 rfl)
        |refl _=>exact gI _
        |symm _ _ _ ih=>exact Zf _ _ ih
        |trans _ _ _ _ _ ih1 ih2=>exact Ze _ _ _ ih1 ih2)
    have hn:jB φ:=λq=>b_ q λz=>⟨mC J I z,rfl⟩;exact ad.card_le_of_surjective φ hn)
 have hL:fL hr (I wo)=fL I (I wo)++fL I (I nB):=(by
    let tm:=fL I (I wo);let zp:=fL I (I nB);have hy:tm≠[]:=cd _ _;have hz:zp≠[]:=cd _ _;have hu:tm++zp≠[]:=i_ hy zp;have hp:Πz∈tm,Πw∈zp,z≠w:=λz Av w Au As=>hj<|(by subst As;have s1:=W (aq I (I wo) z) Av;have s2:=W (aq I (I nB) z) Au;have hN:d2 I wo (I wo):=⟨1,by simp⟩;have hO:d2 I (I nB) nB:=Zl ⟨1,by simp⟩;exact hN.trans (s1.trans (s2.symm.trans hO)));have hH:(tm++zp).Nodup:= R iB ⟨bL _ _,bL _ _,hp⟩;have hA:I (nJ tm hy)=I wo:=(by have:=B I (I wo);rwa[s]at this);have hv:I (nJ zp hz)=I nB:=(by have:=B I (I nB);rwa[s]at this);have hc:Π(a b:α),¬(d2 I) a b->(fL I a).IsChain (λu v=>v=(swap a b*I) u):=(by intro a b hQ;refine R d4 λi hi=>?_;have ho:=d4.mp (cx I a) i hi;have hs:(fL I a)[i+1]≠a:=(by intro hI;have h0:(fL I a)[0]'(by omega)=a:=(by simp[fL]);have:=Zz gP ((W j1 (bL I a)) (a₁:=⟨i+1,by omega⟩) (a₂:=⟨0,by omega⟩) (hI.trans h0.symm));simp at this);have hl:(fL I a)[i+1]≠b:=λhI=>hQ (W (aq I a b) (by rw[<-hI];exact iC _));change(fL I a)[i+1]=swap a b (I ((fL I a)[i]));rw[<-ho,Zq hs hl]);have he:(tm++zp).IsChain (λu v=>v=hr u):=(by
       refine R e_ ⟨?_,?_,?_⟩
       ·exact hc (I wo) (I nB) (λh=>hj (by have s1:d2 I wo (I wo):=⟨1,by simp⟩;have s2:d2 I (I nB) nB:=Zl ⟨1,by simp⟩;exact s1.trans (h.trans s2)))
       ·have hB:=hc (I nB) (I wo) (λh=>hj (by have s1:d2 I wo (I wo):=⟨1,by simp⟩;have s2:d2 I (I nB) nB:=Zl ⟨1,by simp⟩;exact s1.trans (h.symm.trans s2)));have hP:swap (I nB) (I wo)*I=hr:=(by change swap (I nB) (I wo)*I=swap (I wo) (I nB)*I;rw[ci.swap_comm]);rwa[hP]at hB
       ·intro a ha b hb;have hE:a=nJ tm hy:=f4 (by rw[ii hy]at ha;exact ha.symm);have hM:b=nK zp hz:=f4 (by rw[gQ hz]at hb;exact hb.symm);subst hE;subst hM;change nK zp hz=swap (I wo) (I nB) (I (nJ tm hy));rw[hA,M,s])
    have hg:hr (nJ (tm++zp) hu)=nK (tm++zp) hu:=(by rw[ig _ hz,is hy];change swap (I wo) (I nB) (I (nJ zp hz))=nK tm hy;rw[hv,Zs,s]);have:=QH hr (tm++zp) hu hH he hg;rwa[is hy,s]at this)
 refine⟨hV,hF,hC,hL,?_⟩;intro y hK hD;have hx:Πk:ce,(hr^k) y=(I^k) y:=(by
    intro k;induction k with
     |zero=>rfl
     |succ k ih=>rw[ZU,Zo,ih,ZU,Zo];have h1:I ((I^k) y)≠I wo:=λh=>hK (⟨k,by rw[d3,nw I h]⟩);have h2:I ((I^k) y)≠I nB:=λh=>hD (⟨k,by rw[d3,nw I h]⟩);exact Zq h1 h2)
 have hw:fN hr y=fN I y:=(by unfold fN;congr 1;ext k;simp[hx]);apply gx
 ·simp[bd,hw]
 ·intro i h1 h2;simp only[fL,Kg,gK];exact hx i
lemma fH {α:Type}[ad α][cc α]
(J I:a_ α)(hi:Πx,J (J x)=x)(hn:Πx,J x≠x)
{d:α}(hM:d2 I d (J d))
(h5:I d≠J d)(sl:I (J d)≠d):let h9:a_ α:=J.trans I;let v1:=swap d (h9 d)*h9;let v2:=swap (J d) (v1 (J d))*v1
 ∃(re:v2 d=d) (hY:v2 (J d)=J d),let hZ:=rR J hi d;let hN:=rF v2 re hY;let hL:=hZ.trans hN
  a6 (DP J d)+2=a6 α/\X hN=X h9/\X hL=X I+1/\nC hZ hL<=nC J I+1/\
  (∃wi wl:ae α,
   ∃(n2:wi≠[]) (oz:wl≠[])
    (sc:Πx∈wi,x≠d/\x≠J d) (μ:Πx∈wl,x≠d/\x≠J d),fL I d=d::(wi++J d::wl)/\(fL hL ⟨nK wi n2,sc _ (ZH n2)⟩).map b7=wi/\(fL hL ⟨nK wl oz,μ _ (ZH oz)⟩).map b7=wl)/\(Π(x:DP J d),¬(d2 I) x.1 d->(fL hL x).map b7=fL I x.1):=by
 intro h9 v1 v2;have Ω:d≠J d:=(hn d).symm;have CG:h9 d≠d:=(by simpa[h9,Zu]using sl);have CD:h9 (J d)≠J d:=(by simpa[h9,Zu,hi]using h5);have hO:¬(h9 d=J d/\h9 (J d)=d):=λ⟨h1,h2⟩=>hM|>λ_=>(by have o6:I d=d:=(by simpa[h9,Zu,hi]using h2);have:=hM.trans (by exact a_.SameCycle.rfl);obtain⟨k,hk⟩:=aV I hM;have Λ:Πn:ce,(I^n) d=d:=λn=>(by induction n with|zero=>rfl|succ n ih=>rw[ZU,Zo,ih,o6]);exact Ω (by rw[<-hk,Λ]));obtain⟨re,hY,hW,_⟩:=QQ J h9 hi hn CG CD hO;set f1:a_ α:=J.trans v1;set f2:a_ α:=J.trans v2;set hZ:=rR J hi d;set hN:=rF v2 re hY;set hL:=hZ.trans hN;have hD:a6 (DP J d)+2=a6 α:=Qh Ω;have Ez:X v1=X h9+1:=T h9 (gz CG) ⟨1,by simp⟩;have hp:J d≠v1 (J d):=(by
    intro κ;have:swap d (h9 d) (h9 (J d))=J d:=κ.symm;by_cases h1:h9 (J d)=d
    ·rw[h1,M]at this;exact hO ⟨this,h1⟩
    ·by_cases h2:h9 (J d)=h9 d
     ·exact Ω (nw h9 h2.symm)
     ·rw[Zq h1 h2]at this;exact CD this)
 have Ey:X v2=X v1+1:=T v1 hp ⟨1,by simp⟩;have hV:X hN=X h9:=(by have t4:=qD v2 Ω re hY;rw[show hN=rF v2 re hY from rfl];omega);have hA:f1=swap d (h9 d)*I:=(by ext x;simp[f1,v1,h9,Zu,hi]);have hG:f2=swap (J d) (v1 (J d))*f1:=(by ext x;simp[f2,v2,f1,Zu]);have sz:f2 d=J d:=hY;have h6:f2 (J d)=d:=(by change v2 (J (J d))=d;rw[hi];exact re);have p_:X hL+1=X f2:=(by rw[show hL=Ql f2 sz h6 from qj J v2 hi re hY];exact qC f2 Ω sz h6);have Μ:v1 d=d:=(by simp[v1,Zo,Zs]);have hR:f1 (J d)=d:=(by simp[f1,Zu,hi,Μ]);have hJ:d2 f1 (J d) (v1 (J d)):=⟨2,by change f1 (f1 (J d))=_;rw[hR];rfl⟩;have zz:X f2=X f1+1:=(by rw[hG];exact T f1 hp hJ);have xT:X f1=X I+1:=(by rw[hA];exact T I (gz CG) (by change d2 I d (I (J d));exact hM.trans ⟨1,by simp⟩));have hF:X hL=X I+1:=(by omega);have he:hZ.trans hL=hN:=(by ext z;simp[hL,hZ,Zu,q8]);have hC:nC hZ hL<=nC J I+1:=(by rw[L hZ hL (q8 J hi d),he,L J I hi];exact hW);have hg:I d≠d:=λh=>(by obtain⟨k,hk⟩:=aV I hM;have Λ:Πn:ce,(I^n) d=d:=λn=>(by induction n with|zero=>rfl|succ n ih=>rw[ZU,Zo,ih,h]);exact Ω (by rw[<-hk,Λ]));have hf:I (J d)≠J d:=λh=>(by obtain⟨k,hk⟩:=aV I hM.symm;have Λ:Πn:ce,(I^n) (J d)=J d:=λn=>(by induction n with|zero=>rfl|succ n ih=>rw[ZU,Zo,ih,h]);exact hn d ((Λ k).symm.trans hk));have hB:Πx:DP J d,(hL x).1=if I x.1=d then I (J d)else if I x.1=J d then I d else I x.1:=(by
    intro x;change f2 x.1=_;rw[hG,hA];simp only[Zo];have hz:h9 d=I (J d):=rfl;have hd:I d≠I (J d):=λh=>Ω (nw I h);have hu:v1 (J d)=I d:=(by simp[v1,h9,Zu,Zo,hi];exact Zq hg hd);rw[hz,hu];by_cases h1:I x.1=d
    ·simp only[h1,jr,M];exact Zq hf (gz hd)
    ·by_cases h2:I x.1=I (J d)
     ·exact absurd (nw I h2) x.2.2
     ·rw[Zq h1 h2];by_cases h3:I x.1=J d
      ·simp only[h3,b3 Ω.symm,jr,M]
      ·have h4:I x.1≠I d:=λh=>x.2.1 (nw I h);simp only[b3 h1,b3 h3,Zq h3 h4])
 have hE:∃wi wl:ae α,∃(n2:wi≠[]) (oz:wl≠[]) (sc:Πx∈wi,x≠d/\x≠J d) (μ:Πx∈wl,x≠d/\x≠J d),fL I d=d::(wi++J d::wl)/\ (fL hL ⟨nK wi n2,sc _ (ZH n2)⟩).map b7=wi/\ (fL hL ⟨nK wl oz,μ _ (ZH oz)⟩).map b7=wl:=(by
    let tail:=(fL I d).tail;have hT:fL I d=d::tail:=QJ I d;have hy:J d∈tail:=(by have hr:=R (aq I d (J d)) hM;rw[hT]at hr;exact(W d_ hr).resolve_left Ω.symm);obtain⟨k,hK,hQ⟩:=W ae.mem_iff_getElem hy;let wi:=tail.take k;let wl:=tail.drop (k+1);have ha:tail=wi++J d::wl:=(by have h1:=(jA k tail).symm;have h2:tail.drop k=tail[k]'hK::tail.drop (k+1):=ae.drop_eq_getElem_cons hK;rw[h1,h2,hQ]);have hU:fL I d=d::(wi++J d::wl):=(by rw[hT,ha]);have hl:(d::(wi++J d::wl)).IsChain (λu v=>v=I u):=hU▸cx I d;have hv:(d::(wi++J d::wl)).Nodup:=hU▸bL I d;have hh:tail≠[]:=λh=>hg (W (qu I d) h);have hb:nK tail hh=I d:=(by have hc:(d::tail).IsChain (λu v=>v=I u):=hT▸cx I d;exact(W g_ hc).1 (nK tail hh) (gQ hh));have n2:wi≠[]:=(by intro h0;have CR:k=0:=(by have:=Zz O h0;simp[wi,jI,ce.min_eq_left hK.le]at this;exact this);have h1:nK tail hh=J d:=(by rw[w];simpa[CR]using hQ);exact h5 (E8 hb.symm h1));have oz:wl≠[]:=(by
       intro h0;have oP:nJ tail hh=J d:=(by
          have h1:nJ (wi++[J d]) (kC _ (ZF _ _))=J d:=(by rw[ig _ (ZF _ _)];rfl)
          calc nJ tail hh=nJ (wi++[J d]) (kC _ (ZF _ _)):=(by congr 1;rw[ha,h0])
           _=J d:=h1)
       have ov:=B I d;rw[s]at ov;have:nJ (fL I d) (cd I d)=nJ tail hh:=(by simp[hT,gU hh]);rw[this,oP]at ov;exact sl ov)
    have hq:(wi++J d::wl).Nodup:=(W gC hv).2;have hX:d∉wi++J d::wl:=(W gC hv).1;have ⟨yc,sR,vV⟩:=iB.mp hq;have ⟨rA,yb⟩:=gC.mp sR;have sc:Πx∈wi,x≠d/\x≠J d:=λx hx=>⟨λh=>hX (by rw[<-h];exact gR _ hx),λh=>vV x hx (J d) (by simp) h⟩;have μ:Πx∈wl,x≠d/\x≠J d:=λx hx=>⟨λh=>hX (by rw[<-h];exact iP _ (Kf _ hx)),λh=>rA (by rwa[<-h])⟩;have oF:nK wi n2=I d:=(by rw[<-hb];simp[ha,is n2]);have h7:nK wl oz=I (J d):=(by have hw:(J d::wl).IsChain (λu v=>v=I u):=(W e_ hl.tail).2.1;exact(W g_ hw).1 (nK wl oz) (gQ oz));have yz:I (nJ wi n2)=J d:=(by have h:=(W e_ hl.tail).2.2 (nJ wi n2) (ii n2) (J d) rfl;exact h.symm);have ob:I (nJ wl oz)=d:=(by have ov:=B I d;rw[s]at ov;have:nJ (fL I d) (cd I d)=nJ wl oz:=(by simp[hU,gU (kC _ (ZF _ _)),ig _ (ZF _ _),gU oz]);rwa[this]at ov);have hI:Π(t:ae α) (ht:t≠[]) (hm:Πx∈t,x≠d/\x≠J d) (ο:t.Nodup) (Χ:t.IsChain (λu v=>v=I u)) (ho:(if I (nJ t ht)=d then I (J d)else if I (nJ t ht)=J d then I d else I (nJ t ht))=nK t ht),(fL hL ⟨nK t ht,hm _ (ZH ht)⟩).map b7=t:=(by intro t ht hm ο Χ ho;let Ls:ae (DP J d):=t.attach.map λ⟨x,hx⟩=>⟨x,hm x hx⟩;have υ:Ls.map b7=t:=(by simp[Ls]);have h8:Ls≠[]:=λh=>ht (by rw[<-υ,h];simp);have CF:Ls.Nodup:=ka b7 (by rwa[υ]);have hS:O Ls=O t:=(by rw[<-ZV b7,υ]);have hP:Π(j:ce) (hj:j< O Ls),(Ls[j]).1=t[j]'(hS▸hj):=λj hj=>(by have h1:(Ls.map b7)[j]'(by rwa[ZV])=(Ls[j]).1:=Kg _;have h2:(Ls.map b7)[j]'(by rwa[ZV])=t[j]'(hS▸hj):=(by simp only[υ]);exact E8 h1.symm h2);have og:Ls.IsChain (λa b=>b=hL a):=(by refine R d4 λi hi=>?_;have hs:=d4.mp Χ i (by omega);apply Zx;rw[hB,hP (i+1) (by omega),hP i (by omega),hs,b3 (by rw[<-hs];exact(hm _ (iC _)).1),b3 (by rw[<-hs];exact(hm _ (iC _)).2)]);have oC:hL (nJ Ls h8)=nK Ls h8:=(by apply Zx;have oP:(nJ Ls h8).1=nJ t ht:=(by rw[gH,gH,hP (O Ls-1) (by have:=Kj h8;omega)];simp only[hS]);have CE:(nK Ls h8).1=nK t ht:=(by rw[w,w,hP 0 (Kj h8)]);rw[hB,oP,CE,ho]);have Ρ:=QH hL Ls h8 CF og oC;have hH:nK Ls h8=⟨nK t ht,hm _ (ZH ht)⟩:=Zx (by change(nK Ls h8).1=nK t ht;rw[w,w];exact hP 0 (Kj h8));rw[hH]at Ρ;rw[Ρ,υ]);refine⟨wi,wl,n2,oz,sc,μ,hU,?_,?_⟩
    ·exact hI wi n2 sc yc (W e_ hl.tail).1 (by rw[yz,b3 Ω.symm,if_pos rfl,oF])
    ·exact hI wl oz μ yb (W e_ hl.tail).2.1.tail (by rw[ob,if_pos rfl,h7]))
 refine⟨re,hY,hD,hV,hF,hC,hE,?_⟩;intro x oU;have ζ:Πk:ce,((hL^k) x).1=(I^k) x.1:=(by
    intro k;induction k with
     |zero=>rfl
     |succ k ih=>rw[ZU,Zo,hB,ih,ZU,Zo];have h1:I ((I^k) x.1)≠d:=λh=>oU ⟨((k+1:ce):fV),by rw[d3,ZU,Zo,h]⟩;have h2:I ((I^k) x.1)≠J d:=λh=>oU (jy ⟨((k+1:ce):fV),by rw[d3,ZU,Zo,h]⟩ hM.symm);rw[b3 h1,b3 h2])
 have χ:fN hL x=fN I x.1:=q5 hL I x x.1 λk=>(by rw[<-ζ k];exact ln);apply gx
 ·rw[ZV,bd,bd,χ]
 ·intro i h1 h2;simp only[Kg,fL,gK];exact ζ i
namespace P
variable {T:ac F} {L:ce}
def Qx (hL:0<L)(u:ae S)(hB:O u=L)(hE:iF T [a9 u]):{ M:P T L//M.nO=1/\M.an=a9 u}:=by
 haveI:fR L:=⟨hL.ne'⟩;let D:=bN L⊕bN L;let J:a_ D:=ci.sumComm (bN L) (bN L);let I:a_ D:=
  { toFun:=λx=>match x with|a4 i=>a4 (i-1)|a3 i=>a3 (i+1)
    invFun:=λx=>match x with|a4 i=>a4 (i+1)|a3 i=>a3 (i-1)
    left_inv:=λx=>(by cases x<;>simp)
    right_inv:=λx=>(by cases x<;>simp)}
 let t:D->S:=λx=>match x with
  |a4 i=>iL (u[i.1]'(by omega))
  |a3 i=>u[i.1]'(by omega)
 have hb:Πx:D,J (J x)=x:=λx=>(by cases x<;>rfl);have hf:Πx:D,J x≠x:=λx=>(by cases x<;>intro h<;>cases h);have hn:Πk:ce,(I^k) (a3 (0:bN L))=a3 (d7 L k):=(by
    intro k;induction k with
     |zero=>rfl
     |succ k ih=>rw[ZU,Zo,ih];change a3 (d7 L k+1)=a3 (d7 L (k+1));congr 1;apply c_;simp[jU,jS])
 have hj:Πk:ce,(I^k) (a4 (0:bN L))=a4 (-d7 L k):=(by
    intro k;induction k with
     |zero=>simp
     |succ k ih=>rw[ZU,Zo,ih];change a4 (-d7 L k-1)=a4 (-d7 L (k+1));congr 1;have h1:d7 L (k+1)=d7 L k+1:=(by apply c_;simp[jU,jS]);rw[h1,kb,neg_add])
 have ha:Πi:bN L,d7 L i.1=i:=λi=>c_ (Z4 i.2);have hv:fL I (a3 (0:bN L))=(jQ L).map a3:=(by
    let lR:ae D:=(jQ L).map a3;have hN:lR.Nodup:=k9 (λ_ _ h=>ip h) (ae.nodup_finRange L);have hO:lR≠[]:=λh=>(by have:=Zz O h;simp[lR]at this;omega);have hJ:lR.IsChain (λa b=>b=I a):=(by
       refine R d4 λi hi=>?_;simp only[lR,ZV,kP]at hi;simp only[lR,Kg,iw];change a3 (⟨i+1,hi⟩:bN L)=a3 ((⟨i,by omega⟩:bN L)+1);congr 1;apply c_;change i+1=(i+1%L)%L;by_cases h1:L=1
       ·omega
       ·rw[Z4 (by omega:1<L),Z4 hi])
    have hI:I (nJ lR hO)=nK lR hO:=(by
       rw[gH,w];simp only[lR,ZV,kP,Kg,iw];change a3 ((⟨L-1,by omega⟩:bN L)+1)=a3 (⟨0,hL⟩:bN L);congr 1;apply c_;change((L-1)+1%L)%L=0;by_cases h1:L=1
       ·subst h1;simp
       ·rw[Z4 (by omega:1<L),gJ hL,ko])
    have hz:=QH I lR hO hN hJ hI;have hH:nK lR hO=a3 (0:bN L):=(by rw[w];simp[lR]);rwa[hH]at hz)
 have hw:Πi:bN L,d2 I (a4 (0:bN L)) (a4 i):=λi=>⟨(((-i).1:ce):fV),by rw[d3,hj,ha,neg_neg]⟩;have hr:Πi:bN L,d2 I (a3 (0:bN L)) (a3 i):=λi=>⟨((i.1:ce):fV),by rw[d3,hn,ha]⟩;have hh:Πi j:bN L,¬(d2 I) (a4 i) (a3 j):=λi j ⟨k,hk⟩=>(by
    have hs:Πn:fV,Πx:bN L,∃y:bN L,(I^n) (a4 x)=a4 y:=(by
       intro n;induction n using f0 with
        |zero=>intro x;exact⟨x,rfl⟩
        |succ n ih=>intro x;rw[e8,c5,Zo];exact ih (x-1)
        |pred n ih=>intro x;rw[f5,c5,Zo];exact ih (x+1))
    obtain⟨y,hy⟩:=hs k i;rw[hy]at hk;cases hk)
 have hF:X I=2:=(by
    let e:nR I≃cs:=
     { toFun:=c3 (λx=>match x with|a4 _=>false|a3 _=>true) (λa b yz=>by cases a<;>cases b<;>first|rfl|exact absurd yz (hh _ _)|exact absurd yz.symm (hh _ _))
       invFun:=λb=>if b then V I (a3 0)else V I (a4 0)
       left_inv:=λq=>b_ q λx=>(by
          cases x with
           |inl i=>exact Zg (hw i)
           |inr i=>exact Zg (hr i))
       right_inv:=λb=>(by cases b<;>rfl)}
    unfold X;exact E8 (ZC e) (by simp))
 have hV:X (J.trans I)=L:=(by
    let hP:D->bN L:=λx=>match x with|a3 i=>i|a4 i=>i+1;have hG:Πy:D,hP ((J.trans I) y)=hP y:=λy=>(by cases y with|inr i=>change i-1+1=i;simp|inl i=>rfl);have hM:Πy:D,hP (K (J.trans I) y)=hP y:=λy=>(by have:=hG (K (J.trans I) y);rw[show (J.trans I) (K (J.trans I) y)=y from (J.trans I).apply_symm_apply y]at this;exact this.symm);let e:nR (J.trans I)≃bN L:=
     { toFun:=c3 hP (λa b ⟨k,hk⟩=>by
        have hp:Πn:fV,Πx:D,hP (((J.trans I)^n) x)=hP x:=(by
           intro n;induction n using f0 with
            |zero=>intro _;rfl
            |succ n ih=>intro x;rw[e8,c5,Zo,ih,hG]
            |pred n ih=>intro x;rw[f5,c5,Zo,ih,hM])
        have:=hp k a;rw[hk]at this;exact this.symm)
       invFun:=λi=>V (J.trans I) (a3 i)
       left_inv:=λq=>b_ q λx=>(by
          cases x with
           |inr i=>rfl
           |inl i=>exact Zg ⟨(1:fV),by change a4 (i+1-1)=a4 i;simp⟩)
       right_inv:=λ_=>rfl}
    unfold X;exact E8 (ZC e) (im L))
 have hC:nC J I=1:=(by
    have CB:nC J I<=1:=(by
       unfold nC;refine R e3 λDG DF=>gT DG DF λa b=>?_;apply Zg;have ho:Πx:D,(cS J I).r (a3 0) x:=(by
          have ht:Π(x y:D),d2 I x y->(cS J I).r x y:=(by
             intro x y hK;obtain⟨k,hk⟩:=aV I hK;have hR:Πn:ce,(cS J I).r x ((I^n) x):=λn=>(by
                induction n with
                 |zero=>exact gI _
                 |succ n ih=>exact Ze _ _ _ ih (by rw[ZU,Zo];exact Zd _ _ (a5 rfl)))
             exact hk▸hR k)
          intro x;cases x with
           |inr i=>exact ht _ _ (hr i)
           |inl i=>exact Ze _ _ _ (ht _ _ (hr i)) (Zd _ _ (a8 rfl)))
       exact(cS J I).trans ((cS J I).symm (ho a)) (ho b))
    have nZ:0<nC J I:= R d8 ⟨mC J I (a3 0)⟩;omega)
 have hc:fW I t (a3 0)=a9 u:=(by
    unfold fW;rw[hv];congr 1;apply gx
    ·simp[hB]
    ·intro i h1 h2;simp[t])
 have hq:fN I (a4 (0:bN L))=L:=(by
    have hD:=qT I;have h2:(b4:ac (nR I))={V I (a3 0),V I (a4 0)}:=(by
       ext q;simp only[b6,iV,ZQ,jV];exact b_ q λx=>(by
          cases x with
           |inr i=>exact a8 (Zg (hr i).symm)
           |inl i=>exact a5 (Zg (hw i).symm)))
    have hl:V I (a3 (0:bN L))≠V I (a4 (0:bN L)):=λh=>hh 0 0 (Zh h).symm;rw[h2,li hl]at hD;have yE:fN I (V I (a3 (0:bN L))).out=L:=(by rw[qA I (Zh (Zi (V I (a3 0)))),<-bd,hv];simp);have yL:fN I (V I (a4 (0:bN L))).out=fN I (a4 0):=qA I (Zh (Zi (V I (a4 0))));have w7:a6 D=L+L:=(by simp[D]);omega)
 have hd:∃g:F,fW I t (a4 (0:bN L))=g*K (a9 u)*K g:=(by
    have hu:fL I (a4 0)=(jQ L).map (λi=>a4 (-i)):=(by
       unfold fL;rw[hq];apply gx
       ·simp
       ·intro i h1 h2;simp only[Kg,gK,iw];rw[hj];congr 2;apply c_;simp[Z4 (by simpa using h2)])
    have hm:(fL I (a4 0)).map t=(nG (u.map iL)).rotate (L-1):=(by
       rw[hu,Ka];apply gx
       ·simp[hB]
       ·intro i h1 h2;have hi:i<L:=(by simp at h1;exact h1);simp only[Kg,iw,kL,no,Ko,ZV,hB,Km,t];congr 1;congr 1;by_cases hQ:i=0
        ·subst hQ;simp[Z4 (by omega:L-1<L)]
        ·have hA:(i+(L-1))%L=i-1:=(by rw[show i+(L-1)=L+(i-1) by omega,g9,Z4 (by omega)]);rw[hA];change(-(bN.mk i hi)).1=L-1-(i-1);rw[bN.val_neg,b3 (by intro h;exact hQ (Zz gP h))];dsimp;omega)
    have he:Πs:ae S,a9 (nG (s.map iL))=K (a9 s):=(by
       intro s;induction s with
        |nil=>simp
        |cons a as ih=>simp only[ZY,Kp,aE,ih,br];rw[show a9 (a::as)=a9 [a]*a9 as by rw[<-aE];rfl];group)
    unfold fW;rw[hm];obtain⟨g,hg⟩:=qt (nG (u.map iL)) (L-1);rw[he]at hg;exact⟨g,hg⟩)
 let M:P T L:=
  { D:=D
    J:=J
    I:=I
    Q:=hb
    ab:=hf
    t:=t
    C:=λx=>(by cases x with|inl i=>change u[i.1]=iL (iL u[i.1]);simp[m]|inr i=>rfl)
    H:=a3 0
    Y:=hC
    ak:=(by rw[hF,hV];simp[D];omega)
    ax:=λx hx=>(by
       cases x with
        |inr i=>exact absurd (hr i).symm hx
        |inl i=>have hK:=hw i;refine⟨by rw[<-qA I hK,hq],?_⟩;obtain⟨g₁,vN⟩:=hd;obtain⟨g₂,vM⟩:=bq I t hK;rw[vM,vN,show g₂*(g₁*K (a9 u)*K g₁)*K g₂=(g₂*g₁)*K (a9 u)*K (g₂*g₁) by group];exact QP (QN hE) _)}
 exact⟨M,⟨by have h1:=M.ag;change M.nO+1=X I at h1;omega,hc⟩⟩
end P
namespace P
variable {T:ac F} {L:ce}
def E (M:P T L)(p:S):{ M':P T L//M'.nO=M.nO/\M'.an=a9 [p]*M.an*K (a9 [p])}:=by
 let D':=M.D⊕cs;let hD:=M.I.symm M.H;let hH:a_ D':=
  { toFun:=λx=>match x with|a4 d=>a4 (M.J d)|a3 b=>a3 (!b)
    invFun:=λx=>match x with|a4 d=>a4 (M.J d)|a3 b=>a3 (!b)
    left_inv:=λx=>(by cases x with|inl d=>simp[M.Q]|inr b=>cases b<;>rfl)
    right_inv:=λx=>(by cases x with|inl d=>simp[M.Q]|inr b=>cases b<;>rfl)}
 let hw:a_ D':=
  { toFun:=λx=>match x with
     |a4 d=>if d=hD then a3 true else a4 (M.I d)
     |a3 false=>a4 M.H
     |a3 true=>a3 false
    invFun:=λx=>match x with
     |a4 d=>if d=M.H then a3 false else a4 (M.I.symm d)
     |a3 false=>a3 true
     |a3 true=>a4 hD
    left_inv:=λx=>(by
       cases x with
        |inr b=>cases b<;>simp
        |inl d=>
         by_cases h:d=hD
         ·subst h;simp
         ·simp only[b3 h];have hY:M.I d≠M.H:=λhe=>h (by simp[hD,<-he]);simp[hY])
    right_inv:=λx=>(by
       cases x with
        |inr b=>cases b<;>simp[hD]
        |inl d=>
         by_cases h:d=M.H
         ·subst h;simp
         ·simp only[b3 h];have hY:M.I.symm d≠hD:=λhe=>h (by simpa[hD]using Zz M.I he);simp[hY])}
 let hG:D'->S:=λx=>match x with
  |a4 d=>M.t d|a3 false=>p|a3 true=>iL p
 have ho:fL hw (a3 false)=a3 false::((fL M.I M.H).map (a4:M.D->D')++[a3 true]):=(by let l0:=(fL M.I M.H).map (a4:M.D->D');let hK:=a3 false::(l0++[a3 true]);have hq:l0≠[]:=(by intro h;simp[l0,cd]at h);have hP:l0.Nodup:=k9 (λ_ _ h=>gy h) (bL M.I M.H);have hX:hK.Nodup:=(by refine R gC ⟨by simp[l0],?_⟩;exact R iB ⟨hP,ae.nodup_singleton _,λ_ hx _ hy he=>by simp[l0]at hx hy;rcases hx with ⟨_,_,rfl⟩;subst hy;cases he⟩);have hY:hK≠[]:=ZF _ _;have hh:nJ (fL M.I M.H) (cd _ _)=hD:=(by apply nw M.I;have:=B M.I M.H;rw[s]at this;simp[hD,this]);have hI:l0.IsChain (λa b=>b=hw a):=(by refine R d4 λi hi=>?_;simp only[l0,ZV]at hi;simp only[l0,Kg];have hv:=d4.mp (cx M.I M.H) i hi;have hf:(fL M.I M.H)[i]≠hD:=λhe=>(by have hp:(fL M.I M.H)[i]=(fL M.I M.H)[O (fL M.I M.H)-1]'(by omega):=(by rw[he,<-hh,gH]);have:=(W j1 (bL M.I M.H)) (a₁:=⟨i,by omega⟩) (a₂:=⟨O (fL M.I M.H)-1,by omega⟩) hp;have:=Zz gP this;dsimp at this;omega);change a4 (fL M.I M.H)[i+1]=if(fL M.I M.H)[i]=hD then a3 true else a4 (M.I (fL M.I M.H)[i]);rw[b3 hf,hv]);have hT:hK.IsChain (λa b=>b=hw a):=(by have hu:(l0++[a3 true]).IsChain (λa b=>b=hw a):= R e_ ⟨hI,m7 _,λa ha b hb=>by have hS:a=nJ l0 hq:=f4 (by rw[ii hq]at ha;exact ha.symm);have h0:b=a3 true:=(by simpa using hb.symm);subst hS;subst h0;have:nJ l0 hq=a4 hD:=(by simp[l0,ke,hh]);rw[this];change a3 true=if hD=hD then a3 true else _;simp⟩;have ht:nK (l0++[a3 true]) (i_ hq _)=a4 M.H:=(by rw[is hq];simp[l0,lg,s]);rw[g_];exact⟨λy hy=>by rw[gQ (i_ hq _)]at hy;exact(f4 hy.symm).symm▸ht,hu⟩);have hQ:hw (nJ hK hY)=nK hK hY:=(by change hw (nJ (a3 false::(l0++[a3 true])) hY)=a3 false;rw[gU (kC _ (ZF _ _)),ig _ (ZF _ _)];rfl);have hE:=QH hw hK hY hX hT hQ;simpa[hK]using hE);have hs:Πd:M.D,¬(d2 M.I) d M.H->(fL hw (a4 d)).map id=(fL M.I d).map a4:=(by
    intro d hd;have hN:Πk:ce,(hw^k) (a4 d)=a4 ((M.I^k) d):=(by
       intro k;induction k with
        |zero=>rfl
        |succ k ih=>rw[ZU,Zo,ih,ZU,Zo];have hY:(M.I^k) d≠hD:=λhe=>hd (by refine⟨((k+1:ce):fV),?_⟩;rw[d3,ZU,Zo,he];simp[hD]);change(if(M.I^k) d=hD then a3 true else a4 (M.I ((M.I^k) d)))=_;rw[b3 hY])
    have hM:fN hw (a4 d)=fN M.I d:=q5 hw M.I (a4 d) d λk=>(by rw[hN];exact⟨gy,Zz a4⟩);apply gx
    ·simp[bd,hM]
    ·intro i h1 h2;simp only[id,Kg,fL,gK];exact hN i)
 have hj:Πx:D',d2 hw x (a3 false)↔ match x with|a4 d=>d2 M.I d M.H|a3 _=>fZ:=(by
    intro x;have hc:d2 hw x (a3 false)↔x∈fL hw (a3 false):=⟨λh=>R (aq _ _ _) h.symm,λh=>(W (aq _ _ _) h).symm⟩;rw[hc,ho];cases x with
     |inr b=>cases b<;>simp
     |inl d=>simp only[d_,f3,d1,kh,false_or,or_false,ae.not_mem_nil];exact⟨λ⟨a,ha,CF⟩=>(W (aq M.I M.H d) (by rwa[<-gy CF])).symm,λh=>⟨d,R (aq M.I M.H d) h.symm,rfl⟩⟩)
 have hF:X hw=X M.I:=(by
    let e:nR hw≃nR M.I:=
     { toFun:=c3 (λx=>match x with|a4 d=>V M.I d|a3 _=>V M.I M.H) (λa b yz=>by
        by_cases ha:d2 hw a (a3 false)
        ·have hb:d2 hw b (a3 false):=yz.symm.trans ha;rw[hj]at ha hb;cases a<;>cases b
         ·exact Zg (ha.trans hb.symm)
         ·exact Zg ha
         ·exact Zg hb.symm
         ·rfl
        ·have hb:¬(d2 hw) b (a3 false):=λh=>ha (yz.trans h);cases a with
          |inr _=>exact absurd (R (hj _) trivial) ha
          |inl da=>
           cases b with
            |inr _=>exact absurd (R (hj _) trivial) hb
            |inl db=>have h3:¬(d2 M.I) da M.H:=λh=>ha (R (hj _) h);have h4:a4 db∈fL hw (a4 da):=R (aq _ _ _) yz;have:=hs da h3;rw[mK]at this;rw[this]at h4;rcases W d1 h4 with ⟨z,hz,vC⟩;cases gy vC;exact Zg (W (aq _ _ _) hz))
       invFun:=c3 (λd=>if d2 M.I d M.H then V hw (a3 false)else V hw (a4 d)) (λa b yz=>by
        by_cases ha:d2 M.I a M.H
        ·have hb:d2 M.I b M.H:=yz.symm.trans ha;simp[ha,hb]
        ·have hb:¬(d2 M.I) b M.H:=λh=>ha (yz.trans h);simp only[b3 ha,b3 hb];have h4:b∈fL M.I a:=R (aq _ _ _) yz;have hJ:a4 b∈fL hw (a4 a):=(by have:=hs a ha;rw[mK]at this;rw[this];exact Ke h4);exact Zg (W (aq _ _ _) hJ))
       left_inv:=λq=>b_ q λx=>(by
          cases x with
           |inr b=>change(if d2 M.I M.H M.H then V hw (a3 false)else V hw (a4 M.H))=V hw (a3 b);rw[if_pos (Zm _ _)];exact Zg (Zl (R (hj (a3 b)) trivial))
           |inl d=>
            change(if d2 M.I d M.H then V hw (a3 false)else V hw (a4 d))=V hw (a4 d);split_ifs with h
            ·exact Zg (R (hj (a4 d)) h).symm
            ·rfl)
       right_inv:=λq=>b_ q λd=>(by
          dsimp only[i5];split_ifs with h
          ·exact Zg h.symm
          ·rfl)}
    unfold X;exact ZC e)
 have hV:X (hH.trans hw)=X (M.J.trans M.I)+1:=(by
    let v':=hH.trans hw;let v:=M.J.trans M.I;have yy:v' (a3 false)=a3 false:=rfl;have hr:v' (a3 true)=a4 M.H:=rfl;have hl:Πd:M.D,v' (a4 d)=if M.J d=hD then a3 true else a4 (v d):=λ_=>rfl;let e:nR v'≃co (nR v):=
     { toFun:=c3 (λx=>match x with
        |a3 false=>none
        |a3 true=>some (V v M.H)
        |a4 d=>some (V v d)) (λa b yz=>by
        have hv:Πx:D',(match v' x with|a3 false=>(none:co (nR v))|a3 true=>some (V v M.H)|a4 d=>some (V v d))=(match x with|a3 false=>none|a3 true=>some (V v M.H)|a4 d=>some (V v d)):=(by
           intro x;cases x with
            |inr b=>cases b<;>rfl
            |inl d=>
             dsimp only;rw[hl];by_cases h:M.J d=hD
             ·rw[if_pos h];have hO:v d=M.H:=(by change M.I (M.J d)=M.H;rw[h];simp[hD]);dsimp only;congr 1;apply Zg;exact Zl ⟨(1:fV),by simpa using hO⟩
             ·rw[b3 h];dsimp only;congr 1;apply Zg;exact Zl ⟨(1:fV),by simp⟩)
        obtain⟨k,hk⟩:=aV v' yz;have hZ:Π(n:ce) (x:D'),(match (v'^n) x with|a3 false=>(none:co (nR v))|a3 true=>some (V v M.H)|a4 d=>some (V v d))=(match x with|a3 false=>none|a3 true=>some (V v M.H)|a4 d=>some (V v d)):=λn=>(by
           induction n with
            |zero=>intro x;simp[jE]
            |succ n ih=>intro x;rw[ZU,Zo,hv,ih])
        rw[<-hk,hZ k a])
       invFun:=λo=>match o with
        |none=>V v' (a3 false)
        |some q=>c3 (λd=>V v' (a4 d)) (λa b yz=>by
        apply Zg;have hv:Πd:M.D,d2 v' (a4 d) (a4 (v d)):=λd=>(by
           by_cases h:M.J d=hD
           ·have hO:v d=M.H:=(by change M.I (M.J d)=M.H;rw[h];simp[hD]);refine⟨(2:fV),?_⟩;rw[show (2:fV)=((2:ce):fV) from rfl,d3];change v' (v' (a4 d))=a4 (v d);rw[hl,if_pos h,hr,hO]
           ·refine⟨(1:fV),?_⟩;rw[show (1:fV)=((1:ce):fV) from rfl,d3];change v' (a4 d)=_;rw[hl,b3 h])
        obtain⟨k,hk⟩:=aV v yz;have hZ:Πn:ce,d2 v' (a4 a) (a4 ((v^n) a)):=λn=>(by
           induction n with
            |zero=>exact Zm _ _
            |succ n ih=>rw[ZU,Zo];exact ih.trans (hv _))
        exact hk▸hZ k) q
       left_inv:=λq=>b_ q λx=>(by
          cases x with
           |inr b=>cases b with|false=>rfl|true=>apply Zg;exact Zl ⟨(1:fV),by simp[hr]⟩
           |inl d=>rfl)
       right_inv:=λo=>(by cases o with|none=>rfl|some q=>exact b_ q λ_=>rfl)}
    unfold X;exact E8 (ZC e) ad.card_option)
 have hC:nC hH hw=1:=(by
    have nZ:0<nC hH hw:= R d8 ⟨mC hH hw (a3 false)⟩;have CB:nC hH hw<=1:=(by
       unfold nC;refine R e3 λDG DF=> gT DG DF λa b=>?_;apply Zg;have hR:Π{x y z:D'},(cS hH hw).r x y->(cS hH hw).r y z->(cS hH hw).r x z:=λh1 h2=>Ze _ _ _ h1 h2;have hU:Π{x y:D'},(cS hH hw).r x y->(cS hH hw).r y x:=λh=>Zf _ _ h;have h5:(cS hH hw).r (a3 false) (a3 true):=Zd _ _ (a8 rfl);have hn:(cS hH hw).r (a3 false) (a4 M.H):=Zd _ _ (a5 rfl);have hA:Πx y:M.D,(cS M.J M.I).r x y->(cS hH hw).r (a4 x) (a4 y):=(by
          intro x y hW;induction hW with
           |rel u v Φ=>
            rcases Φ with rfl|rfl
            ·exact Zd _ _ (a8 rfl)
            ·by_cases h:u=hD
             ·subst h;have h1:(cS hH hw).r (a4 hD) (a3 true):=(by have:hw (a4 hD)=a3 true:=(by simp[hw]);rw[<-this];exact Zd _ _ (a5 rfl));have h2:M.I hD=M.H:=(by simp[hD]);rw[h2];exact hR h1 (hR (hU h5) hn)
             ·have:hw (a4 u)=a4 (M.I u):=(by simp[hw,h]);rw[<-this];exact Zd _ _ (a5 rfl)
           |refl _=>exact gI _
           |symm _ _ _ ih=>exact hU ih
           |trans _ _ _ _ _ ih1 ih2=>exact hR ih1 ih2)
       have hm:Πx:D',(cS hH hw).r (a3 false) x:=λx=>(by
          cases x with
           |inr b=>cases b with|false=>exact gI _|true=>exact h5
           |inl d=>have h1:(cS M.J M.I).r M.H d:=Zh (W e3 M.Y.le (mC _ _ M.H) (mC _ _ d));exact hR hn (hA M.H d h1))
       exact hR (hU (hm a)) (hm b))
    omega)
 let M':P T L:=
  { D:=D'
    J:=hH
    I:=hw
    Q:=λx=>(by cases x with|inl d=>exact Zz a4 (M.Q d)|inr b=>cases b<;>rfl)
    ab:=λx=>(by cases x with|inl d=>exact λh=>M.ab d (gy h)|inr b=>cases b<;>(intro h;change a3 _=a3 _ at h;cases h))
    t:=hG
    C:=λx=>(by cases x with|inl d=>exact M.C d|inr b=>cases b<;>simp[hG,hH])
    H:=a3 false
    Y:=hC
    ak:=(by rw[hF,hV];have hg:=M.ak;have hc:a6 D'=a6 M.D+2:=(by simp[D']);omega)
    ax:=λx hx=>(by
       cases x with
        |inr b=>exact absurd (R (hj (a3 b)) trivial) hx
        |inl d=>have hd:¬(d2 M.I) d M.H:=λh=>hx (R (hj (a4 d)) h);have hL:=hs d hd;rw[mK]at hL;have hM:fN hw (a4 d)=fN M.I d:=(by have:=Zz O hL;simpa[bd]using this);have hB:fW hw hG (a4 d)=fW M.I M.t d:=(by unfold fW;rw[hL,Ka];rfl);rw[hM,hB];exact M.ax d hd)}
 refine⟨M',?_,?_⟩
 ·have h1:=M'.ag;have h2:=M.ag;change M'.nO+1=X hw at h1;omega
 ·unfold an fW;rw[ho];simp only[ZY,ZZ,Ka];change a9 ([p]++(fL M.I M.H).map M.t++[iL p])=_;simp only[aE,br]
lemma qZ {α β:Type*}[ad α][ad β]
(σ:a_ α)(τ:a_ β):X (g7 σ τ)=X σ+X τ:=by
 have hb:Πn:fV,Πu:α,((g7 σ τ)^n) (a4 u)=a4 ((σ^n) u):=(by
    intro n;induction n using f0 with
     |zero=>intro _;rfl
     |succ n ih=>intro u;rw[e8,c5,Zo,e8,c5,Zo];change((g7 σ τ)^(n:fV)) (a4 (σ u))=_;exact ih (σ u)
     |pred n ih=>intro u;rw[f5,c5,Zo,f5,c5,Zo];change((g7 σ τ)^(-(n:fV))) (a4 (K σ u))=_;exact ih (K σ u))
 have ha:Πn:fV,Πu:β,((g7 σ τ)^n) (a3 u)=a3 ((τ^n) u):=(by
    intro n;induction n using f0 with
     |zero=>intro _;rfl
     |succ n ih=>intro u;rw[e8,c5,Zo,e8,c5,Zo];change((g7 σ τ)^(n:fV)) (a3 (τ u))=_;exact ih (τ u)
     |pred n ih=>intro u;rw[f5,c5,Zo,f5,c5,Zo];change((g7 σ τ)^(-(n:fV))) (a3 (K τ u))=_;exact ih (K τ u))
 let e:nR (g7 σ τ)≃nR σ⊕nR τ:=
  { toFun:=c3 (λx=>match x with|a4 d=>a4 (V σ d)|a3 d=>a3 (V τ d)) (λa b yz=>by
     obtain⟨k,hk⟩:=yz;cases a with
      |inl u=>rw[hb]at hk;cases b with|inr _=>cases hk|inl v=>exact Zz a4 (Zg ⟨k,gy hk⟩)
      |inr u=>rw[ha]at hk;cases b with|inl _=>cases hk|inr v=>exact Zz a3 (Zg ⟨k,ip hk⟩))
    invFun:=λs=>match s with
     |a4 q=>c3 (λd=>V _ (a4 d)) (λa b yz=>by obtain ⟨k,hk⟩:=yz;exact Zg ⟨k,by rw[hb,hk]⟩) q
     |a3 q=>c3 (λd=>V _ (a3 d)) (λa b yz=>by obtain ⟨k,hk⟩:=yz;exact Zg ⟨k,by rw[ha,hk]⟩) q
    left_inv:=λq=>b_ q λx=>(by cases x<;>rfl)
    right_inv:=λs=>(by cases s with|inl q=>exact b_ q λ_=>rfl|inr q=>exact b_ q λ_=>rfl)}
 unfold X;exact E8 (ZC e) ad.card_sum
def QF (Z wn:P T L):{ M:P T L//M.nO=Z.nO+wn.nO/\M.an=Z.an*wn.an}:=by
 let D:=Z.D⊕wn.D;let J:a_ D:=g7 Z.J wn.J;let hu:a_ D:=g7 Z.I wn.I;let wo:D:=a4 (Z.I.symm Z.H);let nB:D:=a3 (wn.I.symm wn.H);have hy:hu wo=a4 Z.H:=(by change a4 (Z.I (Z.I.symm Z.H))=_;simp);have hz:hu nB=a3 wn.H:=(by change a3 (wn.I (wn.I.symm wn.H))=_;simp);let I:a_ D:=swap (hu wo) (hu nB)*hu;let t:D->S:=λx=>match x with|a4 d=>Z.t d|a3 d=>wn.t d;have rc:hu wo≠hu nB:=(by rw[hy,hz];simp);have hf:¬(d2 hu) wo nB:=λ⟨k,hk⟩=>(by
    have ht:Πn:fV,Πa:Z.D,∃b:Z.D,(hu^n) (a4 a)=a4 b:=(by
       intro n;induction n using f0 with
        |zero=>intro a;exact⟨a,rfl⟩
        |succ n ih=>intro a;rw[e8,c5,Zo];exact ih (Z.I a)
        |pred n ih=>intro a;rw[f5,c5,Zo];exact ih (K Z.I a))
    obtain⟨b,hb⟩:=ht k (Z.I.symm Z.H);have hP:(hu^k) wo=a4 b:=hb;rw[hP]at hk;have:a4 b=(a3 (wn.I.symm wn.H):D):=hk;cases this)
 have Ct:X hu=X Z.I+X wn.I:=qZ Z.I wn.I;have Co:X (J.trans hu)=X (Z.J.trans Z.I)+X (wn.J.trans wn.I):=(by have h4:J.trans hu=g7 (Z.J.trans Z.I) (wn.J.trans wn.I):=(by ext x;cases x<;>rfl);rw[h4];exact qZ _ _);have hF:X I+1=X hu:=qv hu λh=>hf ( jy ⟨1,by simp⟩ (h.trans (Zl ⟨1,by simp⟩)));have hV:X (J.trans I)+1=X (J.trans hu):=(by
    have hZ:J.trans I=swap (hu wo) (hu nB)*(J.trans hu):=(by ext z;simp[I,Zu]);rw[hZ];exact qv (J.trans hu) λ⟨k,hk⟩=>(by
       have ht:Πn:fV,Πa:Z.D,∃b:Z.D,((J.trans hu)^n) (a4 a)=a4 b:=(by
          intro n;induction n using f0 with
           |zero=>intro a;exact⟨a,rfl⟩
           |succ n ih=>intro a;rw[e8,c5,Zo];exact ih (Z.I (Z.J a))
           |pred n ih=>intro a;rw[f5,c5,Zo,a_.inv_def];have hO:(J.trans hu).symm (a4 a)=a4 (Z.J (Z.I.symm a)):=(by change J.symm (hu.symm (a4 a))=_;have h1:hu.symm (a4 a)=a4 (Z.I.symm a):=rfl;rw[h1];change a4 (Z.J.symm (Z.I.symm a))=_;have h2:Z.J.symm (Z.I.symm a)=Z.J (Z.I.symm a):=nw Z.J (by rw[Zv,Z.Q]);rw[h2]);rw[hO];exact ih (Z.J (Z.I.symm a)))
       rw[hy,hz]at hk;obtain⟨b,hb⟩:=ht k Z.H;rw[hb]at hk;cases hk))
 have hC:nC J I=1:=(by
    have nZ:0<nC J I:= R d8 ⟨mC J I (a4 Z.H)⟩;have CB:nC J I<=1:=(by
       unfold nC;refine R e3 λDG DF=> gT DG DF λa b=>?_;apply Zg;have hR:Π{x y z:D},(cS J I).r x y->(cS J I).r y z->(cS J I).r x z:=λh1 h2=>Ze _ _ _ h1 h2;have hT:Π{x y:D},(cS J I).r x y->(cS J I).r y x:=λh=>Zf _ _ h;have hl:(cS J I).r (a4 Z.H) (a3 wn.H):=(by
          have h1:I wo=a3 wn.H:=(by simp[I,hz]);have h2:I nB=a4 Z.H:=(by simp[I,hy]);have hG:(cS J I).r wo (a3 wn.H):=(by rw[<-h1];exact Zd _ _ (a5 rfl));have BM:(cS J I).r nB (a4 Z.H):=(by rw[<-h2];exact Zd _ _ (a5 rfl));have hq:Π(y:Z.D) (k:ce),(Πj<k,(Z.I^j) Z.H≠Z.I.symm Z.H)->(cS J I).r (a4 Z.H) (a4 ((Z.I^k) Z.H)):=(by
             intro _ k;induction k with
              |zero=>intro _;exact gI _
              |succ k ih=>intro h6;have hs:I (a4 ((Z.I^k) Z.H))=a4 ((Z.I^(k+1)) Z.H):=(by have hJ:hu (a4 ((Z.I^k) Z.H))≠hu wo:=λh=>h6 k (lY k) (nw Z.I (by simpa[hu,wo]using gy h));have hK:hu (a4 ((Z.I^k) Z.H))≠hu nB:=(by rw[hz];intro h;change a4 _=a3 _ at h;cases h);change swap (hu wo) (hu nB) (hu (a4 ((Z.I^k) Z.H)))=_;rw[Zq hJ hK];change a4 (Z.I ((Z.I^k) Z.H))=_;rw[<-Zo,<-ZU]);exact hR (ih λj hj=>h6 j (by omega)) (by rw[<-hs];exact Zd _ _ (a5 rfl)))
          have hM:(cS J I).r (a4 Z.H) wo:=(by have hm:=Qo Z.I Z.H;have hZ:(Z.I^(fN Z.I Z.H-1)) Z.H=Z.I.symm Z.H:=(by apply nw Z.I;rw[<-Zo,<-ZU,gJ hm,Qn,Zv]);have h:=hq Z.H (fN Z.I Z.H-1) λj hj he=>(by have:(Z.I^(j+1)) Z.H=Z.H:=(by rw[ZU,Zo,he,Zv]);exact qQ Z.I Z.H (iZ j) (by omega) this);rwa[hZ]at h);exact hR hM hG)
       have ho:Πu v:Z.D,(cS Z.J Z.I).r u v->(cS J I).r (a4 u) (a4 v):=(by
          intro u v h3;induction h3 with
           |rel a b yz=>
            rcases yz with rfl|rfl
            ·exact Zd _ _ (a8 rfl)
            ·by_cases h:a=Z.I.symm Z.H
             ·subst h;have:Z.I (Z.I.symm Z.H)=Z.H:=Zv _ _;rw[this];have h1:I wo=a3 wn.H:=(by simp[I,hz]);exact hR (by change(cS J I).r wo _;rw[<-h1];exact Zd _ _ (a5 rfl)) (hT hl)
             ·have:I (a4 a)=a4 (Z.I a):=(by change swap (hu wo) (hu nB) (a4 (Z.I a))=_;rw[Zq (by rw[hy];intro he;exact h (by simp[<-gy he])) (by rw[hz];simp)]);rw[<-this];exact Zd _ _ (a5 rfl)
           |refl _=>exact gI _
           |symm _ _ _ ih=>exact hT ih
           |trans _ _ _ _ _ ih1 ih2=>exact hR ih1 ih2)
       have hp:Πu v:wn.D,(cS wn.J wn.I).r u v->(cS J I).r (a3 u) (a3 v):=(by
          intro u v h3;induction h3 with
           |rel a b yz=>
            rcases yz with rfl|rfl
            ·exact Zd _ _ (a8 rfl)
            ·by_cases h:a=wn.I.symm wn.H
             ·subst h;have:wn.I (wn.I.symm wn.H)=wn.H:=Zv _ _;rw[this];have h2:I nB=a4 Z.H:=(by simp[I,hy]);exact hR (by change(cS J I).r nB _;rw[<-h2];exact Zd _ _ (a5 rfl)) hl
             ·have:I (a3 a)=a3 (wn.I a):=(by change swap (hu wo) (hu nB) (a3 (wn.I a))=_;rw[Zq (by rw[hy];simp) (by rw[hz];intro he;exact h (by simp[<-ip he]))]);rw[<-this];exact Zd _ _ (a5 rfl)
           |refl _=>exact gI _
           |symm _ _ _ ih=>exact hT ih
           |trans _ _ _ _ _ ih1 ih2=>exact hR ih1 ih2)
       have hY:Πz:D,(cS J I).r (a4 Z.H) z:=λz=>(by
          cases z with
           |inl u=>exact ho Z.H u (Zh (W e3 Z.Y.le (mC _ _ Z.H) (mC _ _ u)))
           |inr u=>exact hR hl (hp wn.H u (Zh (W e3 wn.Y.le (mC _ _ wn.H) (mC _ _ u)))))
       exact hR (hT (hY a)) (hY b))
    omega)
 have hn:fL I (a4 Z.H)=(fL Z.I Z.H).map a4++(fL wn.I wn.H).map a3:=(by let tm:ae D:=(fL Z.I Z.H).map a4;let zp:ae D:=(fL wn.I wn.H).map a3;have hJ:tm≠[]:=(by simp[tm,cd]);have hK:zp≠[]:=(by simp[zp,cd]);have hX:(tm++zp).Nodup:= R iB ⟨k9 (λ_ _ h=>gy h) (bL _ _),k9 (λ_ _ h=>ip h) (bL _ _),λ_ h1 _ h2 he=>(by rcases W d1 h1 with ⟨_,_,rfl⟩;rcases W d1 h2 with ⟨_,_,rfl⟩;cases he)⟩;have hL:nJ (fL Z.I Z.H) (cd _ _)=Z.I.symm Z.H:=(by apply nw Z.I;have:=B Z.I Z.H;rw[s]at this;simpa using this);have hD:nJ (fL wn.I wn.H) (cd _ _)=wn.I.symm wn.H:=(by apply nw wn.I;have:=B wn.I wn.H;rw[s]at this;simpa using this);have hN:tm.IsChain (λa b=>b=I a):=(by refine R d4 λi hi=>?_;simp only[tm,ZV]at hi;simp only[tm,Kg];have hs:=d4.mp (cx Z.I Z.H) i hi;have hv:(fL Z.I Z.H)[i+1]≠Z.H:=λh=>(by have h0:(fL Z.I Z.H)[0]'(by omega)=Z.H:=(by simp[fL]);have:=(W j1 (bL Z.I Z.H)) (a₁:=⟨i+1,by omega⟩) (a₂:=⟨0,by omega⟩) (h.trans h0.symm);have:=Zz gP this;simp at this);change a4 _=swap (hu wo) (hu nB) (a4 (Z.I _));rw[<-hs,Zq (by rw[hy];exact λh=>hv (gy h)) (by rw[hz];simp)]);have hB:zp.IsChain (λa b=>b=I a):=(by refine R d4 λi hi=>?_;simp only[zp,ZV]at hi;simp only[zp,Kg];have hs:=d4.mp (cx wn.I wn.H) i hi;have hr:(fL wn.I wn.H)[i+1]≠wn.H:=λh=>(by have h0:(fL wn.I wn.H)[0]'(by omega)=wn.H:=(by simp[fL]);have:=(W j1 (bL wn.I wn.H)) (a₁:=⟨i+1,by omega⟩) (a₂:=⟨0,by omega⟩) (h.trans h0.symm);have:=Zz gP this;simp at this);change a3 _=swap (hu wo) (hu nB) (a3 (wn.I _));rw[<-hs,Zq (by rw[hy];simp) (by rw[hz];exact λh=>hr (ip h))]);have hW:(tm++zp).IsChain (λa b=>b=I a):= R e_ ⟨hN,hB,λa ha b hb=>by have hU:a=wo:=(by rw[ii hJ]at ha;have:=f4 ha.symm;simp[this,tm,ke,hL,wo]);have h5:b=a3 wn.H:=(by rw[gQ hK]at hb;have:=f4 hb.symm;simp[this,zp,lg,s]);rw[hU,h5];simp[I,hz]⟩;have hS:I (nJ (tm++zp) (i_ hJ _))=nK (tm++zp) (i_ hJ _):=(by rw[ig _ hK,is hJ];have:nJ zp hK=nB:=(by simp[zp,ke,hD,nB]);rw[this];simp[I,hy,tm,lg,s]);have hA:=QH I (tm++zp) (i_ hJ _) hX hW hS;have hQ:nK (tm++zp) (i_ hJ _)=a4 Z.H:=(by rw[is hJ];simp[tm,lg,s]);rwa[hQ]at hA);have hh:Πd:Z.D,¬(d2 Z.I) d Z.H->fL I (a4 d)=(fL Z.I d).map a4:=(by
    intro d hd;have hI:Πk:ce,(I^k) (a4 d)=a4 ((Z.I^k) d):=(by
       intro k;induction k with
        |zero=>rfl
        |succ k ih=>rw[ZU,Zo,ih,ZU,Zo];change swap (hu wo) (hu nB) (a4 (Z.I ((Z.I^k) d)))=_;have h1:Z.I ((Z.I^k) d)≠Z.H:=λh=>hd ⟨((k+1:ce):fV),by rw[d3,ZU,Zo,h]⟩;exact Zq (by rw[hy];exact λh=>h1 (gy h)) (by rw[hz];simp))
    have hH:fN I (a4 d)=fN Z.I d:=q5 I Z.I (a4 d) d λk=>(by rw[hI];exact⟨gy,Zz a4⟩);apply gx
    ·simp[bd,hH]
    ·intro i h1 h2;simp only[fL,Kg,gK];exact hI i)
 have hg:Πd:wn.D,¬(d2 wn.I) d wn.H->fL I (a3 d)=(fL wn.I d).map a3:=(by
    intro d hd;have hI:Πk:ce,(I^k) (a3 d)=a3 ((wn.I^k) d):=(by
       intro k;induction k with
        |zero=>rfl
        |succ k ih=>rw[ZU,Zo,ih,ZU,Zo];change swap (hu wo) (hu nB) (a3 (wn.I ((wn.I^k) d)))=_;have h2:wn.I ((wn.I^k) d)≠wn.H:=λh=>hd ⟨((k+1:ce):fV),by rw[d3,ZU,Zo,h]⟩;exact Zq (by rw[hy];simp) (by rw[hz];exact λh=>h2 (ip h)))
    have hH:fN I (a3 d)=fN wn.I d:=q5 I wn.I (a3 d) d λk=>(by rw[hI];exact⟨ip,Zz a3⟩);apply gx
    ·simp[bd,hH]
    ·intro i h1 h2;simp only[fL,Kg,gK];exact hI i)
 let M:P T L:=
  { D:=D
    J:=J
    I:=I
    Q:=λx=>(by cases x with|inl d=>exact Zz a4 (Z.Q d)|inr d=>exact Zz a3 (wn.Q d))
    ab:=λx=>(by cases x with|inl d=>exact λh=>Z.ab d (gy h)|inr d=>exact λh=>wn.ab d (ip h))
    t:=t
    C:=λx=>(by cases x with|inl d=>exact Z.C d|inr d=>exact wn.C d)
    H:=a4 Z.H
    Y:=hC
    ak:=(by have Ch:=Z.ak;have Cg:=wn.ak;obtain⟨yw,v9⟩:=ds Z.J Z.Q Z.ab;obtain⟨yv,v8⟩:=ds wn.J wn.Q wn.ab;have hc:a6 D=a6 Z.D+a6 wn.D:=(by simp[D]);omega)
    ax:=λx hx=>(by
       cases x with
        |inl d=>have hd:¬(d2 Z.I) d Z.H:=λh=>hx (by have hm:(a4 d:D)∈fL I (a4 Z.H):=(by rw[hn];exact gR _ (Ke (R (aq _ _ _) h.symm)));exact(W (aq _ _ _) hm).symm);have hm:=hh d hd;refine⟨by have:=Zz O hm;rw[bd,ZV,bd]at this;rw[this];exact(Z.ax d hd).1,?_⟩;have hw:fW I t (a4 d)=fW Z.I Z.t d:=(by unfold fW;rw[hm,Ka];rfl);rw[hw];exact(Z.ax d hd).2
        |inr d=>have hd:¬(d2 wn.I) d wn.H:=λh=>hx (by have hm:(a3 d:D)∈fL I (a4 Z.H):=(by rw[hn];exact iP _ (Ke (R (aq _ _ _) h.symm)));exact(W (aq _ _ _) hm).symm);have hm:=hg d hd;refine⟨by have:=Zz O hm;rw[bd,ZV,bd]at this;rw[this];exact(wn.ax d hd).1,?_⟩;have hw:fW I t (a3 d)=fW wn.I wn.t d:=(by unfold fW;rw[hm,Ka];rfl);rw[hw];exact(wn.ax d hd).2)}
 refine⟨M,?_,?_⟩
 ·have h0:=M.ag;have h1:=Z.ag;have h2:=wn.ag;change M.nO+1=X I at h0;omega
 ·unfold an fW;rw[hn,ZZ,aE];simp only[Ka];rfl
def b (M:P T L):(w:ae S)->{ M':P T L//M'.nO=M.nO/\M'.an=a9 w*M.an*K (a9 w)}
 | []=>⟨M,rfl,by change M.an=1*M.an*K 1;group⟩
 | p::ps=>
  let ⟨M1,CE,o7⟩:=M.b ps;let ⟨M2,CG,rb⟩:=M1.E p
  ⟨M2,E8 CG CE,by
   rw[rb,o7,show a9 (p::ps)=a9 [p]*a9 ps by
    rw[<-aE];rfl]
   group⟩
noncomputable def n (hL:0<L)(oZ:Πr∈T,b8 r=L)(x:F)(om:iF T [x]):{ M:P T L//M.nO=1/\M.an=x}:=let r:=choose (om x (j5 x));let hr:=(Z0 (om x (j5 x))).1;let g:=choose (Z0 (om x (j5 x))).2;let EW:=Z0 (Z0 (om x (j5 x))).2;let tn:O (nz r)=L:=oZ r hr
 if nZ:x=g*r*K g then
  let ⟨M0,Ω,so⟩:=Qx hL (nz r) tn (by
   rw[d];exact λy hy=>by
    rw[W jh hy];exact⟨r,hr,1,a8 (by group)⟩)
  let ⟨M1,CE,o7⟩:=M0.b (nz g)
  ⟨M1,E8 CE Ω,by rw[o7,so,d,d,nZ]⟩
 else
  let x':x=g*K r*K g:=EW.resolve_left nZ;let u:=nG ((nz r).map iL)
  let sT:Πs:ae S,a9 (nG (s.map iL))=K (a9 s):=λs=>by
   induction s with
   |nil=>simp
   |cons a as ih=>
    simp only[ZY,Kp,aE,ih,br]
    rw[show a9 (a::as)=a9 [a]*a9 as by
     rw[<-aE];rfl];group
  let vr:a9 u=K r:=by rw[sT,d]
  let ⟨M0,Ω,so⟩:=Qx hL u (by simp[u,tn]) (by
   rw[vr];exact λy hy=>by
    rw[W jh hy];exact⟨r,hr,1,a5 (by group)⟩)
  let ⟨M1,CE,o7⟩:=M0.b (nz g)
  ⟨M1,E8 CE Ω,by rw[o7,so,vr,d,x']⟩
noncomputable def eR (hL:0<L)(oZ:Πr∈T,b8 r=L):(l:ae F)->1<=O l->iF T l->{ M:P T L//M.nO=O l/\M.an=nF l}
 | [],hl,_=>absurd hl (by simp)
 | [x],_,om=>by obtain ⟨M,ha,hb⟩:=n hL oZ x om;exact⟨M,by simpa using ha,by simpa using hb⟩
 | x::y::ys,_,om=>
  let ⟨M1,CE,o7⟩:=n hL oZ x (λz hz=>om z (by
   rw[W jh hz];exact ae.mem_cons_self))
  let ⟨M2,CG,rb⟩:=eR hL oZ (y::ys) (by simp) (λz hz=>om z (Kf _ hz));let ⟨M,ha,hb⟩:=QF M1 M2
  ⟨M,by simp[ha,CE,CG];omega,by simp[hb,o7,rb]⟩
end P
inductive l (α:Type):Type
 | vm (d:α)
 | mv (d:α)
 | mc (d:α)
 | cm (d:α)
 | cv (d:α)
 | vc (d:α)
 deriving cc
instance rK (α:Type)[ad α]:ad (l α):=
 let e:l α≃α⊕α⊕α⊕α⊕α⊕α:=
  { toFun:=λx=>match x with
     |.vm d=>a4 d
     |.mv d=>a3 (a4 d)
     |.mc d=>a3 (a3 (a4 d))
     |.cm d=>a3 (a3 (a3 (a4 d)))
     |.cv d=>a3 (a3 (a3 (a3 (a4 d))))
     |.vc d=>a3 (a3 (a3 (a3 (a3 d))))
    invFun:=λs=>match s with
     |a4 d=>.vm d
     |a3 (a4 d)=>.mv d
     |a3 (a3 (a4 d))=>.mc d
     |a3 (a3 (a3 (a4 d)))=>.cm d
     |a3 (a3 (a3 (a3 (a4 d))))=>.cv d
     |a3 (a3 (a3 (a3 (a3 d))))=>.vc d
    left_inv:=λx=>by cases x<;>rfl
    right_inv:=λs=>by
     rcases s with _|_|_|_|_|_<;>rfl}
 ad.ofEquiv _ e.symm
lemma cZ (α:Type)[ad α]:a6 (l α)=6*a6 α:=by
 let e:l α≃α⊕α⊕α⊕α⊕α⊕α:=
  { toFun:=λx=>match x with
     |.vm d=>a4 d
     |.mv d=>a3 (a4 d)
     |.mc d=>a3 (a3 (a4 d))
     |.cm d=>a3 (a3 (a3 (a4 d)))
     |.cv d=>a3 (a3 (a3 (a3 (a4 d))))
     |.vc d=>a3 (a3 (a3 (a3 (a3 d))))
    invFun:=λs=>match s with
     |a4 d=>.vm d
     |a3 (a4 d)=>.mv d
     |a3 (a3 (a4 d))=>.mc d
     |a3 (a3 (a3 (a4 d)))=>.cm d
     |a3 (a3 (a3 (a3 (a4 d))))=>.cv d
     |a3 (a3 (a3 (a3 (a3 d))))=>.vc d
    left_inv:=λx=>(by cases x<;>rfl)
    right_inv:=λs=>(by rcases s with _|_|_|_|_|_<;>rfl)}
 rw[ZC e];simp;omega
def bR (M:Ad):a_ (l M.D) where
 toFun:=λx=>match x with
  |.vm d=>.mv (M.J d)
  |.mv d=>.vm (M.J d)
  |.mc d=>.cm d
  |.cm d=>.mc d
  |.cv d=>.vc (M.I.symm d)
  |.vc d=>.cv (M.I d)
 invFun:=λx=>match x with
  |.vm d=>.mv (M.J d)
  |.mv d=>.vm (M.J d)
  |.mc d=>.cm d
  |.cm d=>.mc d
  |.cv d=>.vc (M.I.symm d)
  |.vc d=>.cv (M.I d)
 left_inv:=λx=>by cases x<;>simp[M.Q]
 right_inv:=λx=>by cases x<;>simp[M.Q]
def Qw (M:Ad):a_ (l M.D) where
 toFun:=λx=>match x with
  |.vm d=>.mc d
  |.mc d=>.cv d
  |.cv d=>.vm d
  |.mv d=>.vc d
  |.vc d=>.cm d
  |.cm d=>.mv d
 invFun:=λx=>match x with
  |.mc d=>.vm d
  |.cv d=>.mc d
  |.vm d=>.cv d
  |.vc d=>.mv d
  |.cm d=>.vc d
  |.mv d=>.cm d
 left_inv:=λx=>by cases x<;>rfl
 right_inv:=λx=>by cases x<;>rfl
def bM (M:Ad):Ad where
 D:=l M.D
 J:=bR M
 I:=Qw M
 Q:=λx=>by cases x<;>simp[bR,M.Q]
 ab:=λx=>by cases x<;>simp[bR]
def bV (M:Ad):l M.D->nR (M.J.trans M.I)⊕nR M.J⊕nR M.I
 | .vm d=>a4 (V (M.J.trans M.I) d)
 | .vc d=>a4 (V (M.J.trans M.I) (M.J d))
 | .mv d=>a3 (a4 (V M.J d))
 | .mc d=>a3 (a4 (V M.J d))
 | .cm d=>a3 (a3 (V M.I d))
 | .cv d=>a3 (a3 (V M.I d))
lemma eE (M:Ad)(x:l M.D):bV M (((bM M).J.trans (bM M).I) x)=bV M x:=by
 cases x with
  |vm d=>change bV M (.vc (M.J d))=bV M (.vm d);simp[bV,M.Q]
  |vc d=>change bV M (.vm (M.I d))=bV M (.vc d);simp only[bV];congr 1;apply Zg;exact Zl ⟨(1:fV),by change M.I (M.J (M.J d))=M.I d;rw[M.Q]⟩
  |mv d=>change bV M (.mc (M.J d))=bV M (.mv d);simp only[bV];congr 2;exact Zg (Zl ⟨(1:fV),by simp⟩)
  |mc d=>change bV M (.mv d)=bV M (.mc d);rfl
  |cm d=>change bV M (.cv d)=bV M (.cm d);rfl
  |cv d=>change bV M (.cm (M.I.symm d))=bV M (.cv d);simp only[bV];congr 2;exact Zg ⟨(1:fV),by simp⟩
lemma QI (M:Ad):X (bM M).I=2*a6 M.D:=by
 let ha:l M.D->M.D⊕M.D|.vm d|.mc d|.cv d=>a4 d|.mv d|.vc d|.cm d=>a3 d;have hs:Πx:l M.D,ha (Qw M x)=ha x:=λx=>(by cases x<;>rfl);have hb:Πx:l M.D,ha (K (Qw M) x)=ha x:=λx=>(by cases x<;>rfl);let e:nR (bM M).I≃M.D⊕M.D:=
  { toFun:=c3 ha λa b ⟨k,hk⟩=>by
     have hp:Πn:fV,Πx:l M.D,ha ((Qw M^n) x)=ha x:=λn=>(by
        induction n using f0 with
         |zero=>intro _;rfl
         |succ n ih=>intro x;rw[e8,c5,Zo,ih];exact hs x
         |pred n ih=>intro x;rw[f5,c5,Zo,ih];exact hb x)
     have:=hp k a;change((Qw M)^k) a=b at hk;rw[hk]at this;exact this.symm
    invFun:=λs=>match s with
     |a4 d=>V (bM M).I (l.vm d)
     |a3 d=>V (bM M).I (l.mv d)
    left_inv:=λq=>b_ q λx=>(by
       cases x with
        |vm d=>rfl
        |mc d=>exact Zg ⟨(1:fV),rfl⟩
        |cv d=>exact Zg ⟨(2:fV),rfl⟩
        |mv d=>rfl
        |vc d=>exact Zg ⟨(1:fV),rfl⟩
        |cm d=>exact Zg ⟨(2:fV),rfl⟩)
    right_inv:=λs=>(by cases s<;>rfl)}
 unfold X;exact E8 (ZC e) (by simp;omega)
lemma qY (M:Ad):X ((bM M).J.trans (bM M).I)=X (M.J.trans M.I)+X M.J+X M.I:=by
 let bv:a_ (l M.D):=(bM M).J.trans (bM M).I;have ha:Πx:l M.D,bV M (K bv x)=bV M x:=λx=>(by have:=eE M (K bv x);have hb:bv (K bv x)=x:=Zv bv x;change bV M (bv (K bv x))=bV M (K bv x) at this;rw[hb]at this;exact this.symm);let e:nR bv≃nR (M.J.trans M.I)⊕nR M.J⊕nR M.I:=
  { toFun:=c3 (bV M) λa b ⟨k,hk⟩=>by
     have hp:Πn:fV,Πx:l M.D,bV M ((bv^n) x)=bV M x:=(by
        intro n;induction n using f0 with
         |zero=>intro _;rfl
         |succ n ih=>intro x;rw[e8,c5,Zo,ih];exact eE M x
         |pred n ih=>intro x;rw[f5,c5,Zo,ih];exact ha x)
     have:=hp k a;change(bv^k) a=b at hk;rw[hk]at this;exact this.symm
    invFun:=λs=>match s with
     |a4 q=>c3 (λd=>V bv (l.vm d)) (λa b yz=>by
     apply Zg;obtain⟨k,hk⟩:=aV (M.J.trans M.I) yz;have hc:Πn:ce,d2 bv (l.vm a) (l.vm (((M.J.trans M.I)^n) a)):=λn=>(by
        induction n with
         |zero=>exact .rfl
         |succ n ih=>refine ih.trans ⟨(2:fV),?_⟩;rw[show ((M.J.trans M.I)^(n+1)) a=(M.J.trans M.I) (((M.J.trans M.I)^n) a) by rw[ZU,Zo]];change l.vm (M.I (M.J (((M.J.trans M.I)^n) a)))=l.vm ((M.J.trans M.I) (((M.J.trans M.I)^n) a));rfl)
     exact hk▸hc k) q
     | a3 (a4 q)=>c3 (λd=>V bv (l.mv d)) (λa b yz=>by
     apply Zg;obtain⟨k,hk⟩:=aV M.J yz;have hc:Πn:ce,d2 bv (l.mv a) (l.mv ((M.J^n) a)):=λn=>(by
        induction n with
         |zero=>exact .rfl
         |succ n ih=>refine ih.trans ⟨(2:fV),?_⟩;rw[show (M.J^(n+1)) a=M.J ((M.J^n) a) by rw[ZU,Zo]];rfl)
     exact hk▸hc k) q
     | a3 (a3 q)=>c3 (λd=>V bv (l.cm d)) (λa b yz=>by
     apply Zg;obtain⟨k,hk⟩:=aV M.I yz;have hc:Πn:ce,d2 bv (l.cm a) (l.cm ((M.I^n) a)):=λn=>(by
        induction n with
         |zero=>exact .rfl
         |succ n ih=>refine ih.trans (Zl ⟨(2:fV),?_⟩);rw[show (M.I^(n+1)) a=M.I ((M.I^n) a) by rw[ZU,Zo]];change l.cm (M.I.symm (M.I _))=_;simp)
     exact hk▸hc k) q
    left_inv:=λq=>b_ q λx=>(by
       cases x with
        |vm d=>rfl
        |vc d=>apply Zg;exact⟨(1:fV),by change l.vc (M.J (M.J d))=l.vc d;rw[M.Q]⟩
        |mv d=>rfl
        |mc d=>apply Zg;exact Zl ⟨(1:fV),rfl⟩
        |cm d=>rfl
        |cv d=>apply Zg;exact⟨(1:fV),rfl⟩)
    right_inv:=λs=>(by rcases s with q|q|q<;>exact b_ q λ_=>rfl)}
 unfold X;exact E8 (ZC e) (by simp;omega)
lemma fM (M:Ad):nC (bM M).J (bM M).I=nC M.J M.I:=by
 let nP:=cS M.J M.I;let Rb:=cS (bM M).J (bM M).I;let ha:l M.D->M.D|.vm d|.mv d|.mc d|.cm d|.cv d|.vc d=>d;let e:av (bM M).J (bM M).I≃av M.J M.I:=
  { toFun:=c3 (λx=>mC M.J M.I (ha x)) λa b yz=>by
     apply Zg;induction yz with
      |rel u v Φ=>
       rcases Φ with rfl|rfl
       ·cases u with
         |vm d=>exact Zd d (M.J d) (a8 rfl)
         |mv d=>exact Zd d (M.J d) (a8 rfl)
         |mc d=>exact nP.refl d
         |cm d=>exact nP.refl d
         |cv d=>have h:nP.r (M.I.symm d) (M.I (M.I.symm d)):=Zd _ _ (a5 rfl);rw[Zv]at h;exact nP.symm h
         |vc d=>exact Zd d (M.I d) (a5 rfl)
       ·cases u<;>exact nP.refl _
      |refl _=>exact nP.refl _
      |symm _ _ _ ih=>exact nP.symm ih
      |trans _ _ _ _ _ ih1 ih2=>exact nP.trans ih1 ih2
    invFun:=c3 (λd=>mC _ _ (l.vm d)) λa b yz=>(by
       apply Zg;induction yz with
        |rel u v Φ=>
         rcases Φ with rfl|rfl
         ·have h1:Rb.r (l.vm u) (l.mv (M.J u)):=Zd _ _ (a8 rfl);have h2:Rb.r (l.mv (M.J u)) (l.vc (M.J u)):=Zd _ _ (a5 rfl);have h3:Rb.r (l.vc (M.J u)) (l.cm (M.J u)):=Zd _ _ (a5 rfl);have h4:Rb.r (l.cm (M.J u)) (l.mc (M.J u)):=Zd _ _ (a8 rfl);have h5:Rb.r (l.mc (M.J u)) (l.cv (M.J u)):=Zd _ _ (a5 rfl);have h6:Rb.r (l.cv (M.J u)) (l.vm (M.J u)):=Zd _ _ (a5 rfl);exact Ze _ _ _ h1 (Ze _ _ _ h2 (Ze _ _ _ h3 (Ze _ _ _ h4 (Ze _ _ _ h5 h6))))
         ·have h1:Rb.r (l.vm u) (l.mc u):=Zd _ _ (a5 rfl);have h4:Rb.r (l.cv (M.I u)) (l.vc u):=(by have h:Rb.r (l.cv (M.I u)) (l.vc (M.I.symm (M.I u))):=Zd _ _ (a8 rfl);simpa using h);have h5:Rb.r (l.mc u) (l.cm u):=Zd _ _ (a8 rfl);have h6:Rb.r (l.cm u) (l.mv u):=Zd _ _ (a5 rfl);have h7:Rb.r (l.mv u) (l.vc u):=Zd _ _ (a5 rfl);have h8:Rb.r (l.cv (M.I u)) (l.vm (M.I u)):=Zd _ _ (a5 rfl);exact Ze _ _ _ h1 (Ze _ _ _ h5 (Ze _ _ _ h6 (Ze _ _ _ h7 (Ze _ _ _ (Zf _ _ h4) h8))))
        |refl _=>exact Rb.refl _
        |symm _ _ _ ih=>exact Rb.symm ih
        |trans _ _ _ _ _ ih1 ih2=>exact Rb.trans ih1 ih2)
    left_inv:=λq=>b_ q λx=>(by
       apply Zg;cases x with
        |vm d=>exact Rb.refl _
        |mc d=>exact Zd (l.vm d) (l.mc d) (a5 rfl)
        |cv d=>have h1:Rb.r (l.vm d) (l.mc d):=Zd _ _ (a5 rfl);have h2:Rb.r (l.mc d) (l.cv d):=Zd _ _ (a5 rfl);exact Ze _ _ _ h1 h2
        |vc d=>have h1:Rb.r (l.vm d) (l.mc d):=Zd _ _ (a5 rfl);have h2:Rb.r (l.mc d) (l.cm d):=Zd _ _ (a8 rfl);have h3:Rb.r (l.cm d) (l.mv d):=Zd _ _ (a5 rfl);have h4:Rb.r (l.mv d) (l.vc d):=Zd _ _ (a5 rfl);exact Ze _ _ _ h1 (Ze _ _ _ h2 (Ze _ _ _ h3 h4))
        |cm d=>have h1:Rb.r (l.vm d) (l.mc d):=Zd _ _ (a5 rfl);have h2:Rb.r (l.mc d) (l.cm d):=Zd _ _ (a8 rfl);exact Ze _ _ _ h1 h2
        |mv d=>have h1:Rb.r (l.vm d) (l.mc d):=Zd _ _ (a5 rfl);have h2:Rb.r (l.mc d) (l.cm d):=Zd _ _ (a8 rfl);have h3:Rb.r (l.cm d) (l.mv d):=Zd _ _ (a5 rfl);exact Ze _ _ _ h1 (Ze _ _ _ h2 h3))
    right_inv:=λq=>b_ q λ_=>rfl}
 unfold nC;exact ZC e
lemma fO (M:Ad)
(hG:X M.I+X (M.J.trans M.I)=a6 M.D/2+2):X (bM M).I+X ((bM M).J.trans (bM M).I)=a6 (bM M).D/2+2:=by
 rw[QI,qY];change _=a6 (l M.D)/2+2;rw[cZ];obtain⟨E,hE⟩:=ds M.J M.Q M.ab;have wc:X M.J=E:=(by
    classical
    have ha:=qT M.J;have h2:Πd:M.D,fN M.J d=2:=λd=>(by have CB:fN M.J d<=2:=(by by_contra hb;push fg at hb;exact qQ M.J d (by omega) hb (by rw[ir];exact M.Q d));have ya:fN M.J d≠1:=λh1=>M.ab d (W (q3 M.J d) h1);have nZ:=Qo M.J d;omega);have hs:∑q:nR M.J,fN M.J q.out=∑_q:nR M.J,2:=h_ rfl λq _=>h2 q.out;rw[hs,gG,jl,c6]at ha;unfold X;omega)
 omega
theorem fK (G:Ad)
(Y:nC G.J G.I=1)
(ak:X G.I+X (G.J.trans G.I)=a6 G.D/2+2)
{k:ce}[fR k](hk:2<=k)(γ:bN k->G.D)
(nW:e4 γ)
(n7:Πi j:bN k,γ i≠G.J (γ j))
(n_:Πi:bN k,d2 (G.J.trans G.I) (γ i) (G.J (γ (i-1))))
(n0:Πi j:bN k,d2 (G.J.trans G.I) (γ i) (γ j)->i=j):∃(L:G.D->Prop),(Πd,L (G.I d)↔L d)/\(Πd,(Πi:bN k,d≠γ i/\d≠G.J (γ i))->(L (G.J d)↔L d))/\(Πi:bN k,L (γ i)/\¬L (G.J (γ i))):=by
 classical
 have:fR k:=⟨by omega⟩;let D':=G.D⊕(bN k×cs);let hL:D'->D':=λx=>match x with
  |a4 d=>if h1:∃i:bN k,d=γ i then a3 (choose h1,false) else if h2:∃i:bN k,d=G.J (γ i)then a3 (choose h2,true) else a4 (G.J d)
  |a3 (i,false)=>a4 (γ i)
  |a3 (i,true)=>a4 (G.J (γ i))
 have pc:Πi:bN k,hL (a4 (γ i))=a3 (i,false):=λi=>(by have h1:∃j:bN k,γ i=γ j:=⟨i,rfl⟩;simp only[hL,dif_pos h1];congr 2;exact(nW (Z0 h1)).symm);have pG:Πi:bN k,hL (a4 (G.J (γ i)))=a3 (i,true):=λi=>(by have h1:¬∃j:bN k,G.J (γ i)=γ j:=λ⟨j,hj⟩=>n7 j i hj.symm;have h2:∃j:bN k,G.J (γ i)=G.J (γ j):=⟨i,rfl⟩;simp only[hL,dif_neg h1,dif_pos h2];congr 2;exact(nW (nw G.J (Z0 h2))).symm);have ho:Πd:G.D,(Πi:bN k,d≠γ i/\d≠G.J (γ i))->hL (a4 d)=a4 (G.J d):=λd hd=>(by have h1:¬∃i:bN k,d=γ i:=λ⟨i,hi⟩=>(hd i).1 hi;have h2:¬∃i:bN k,d=G.J (γ i):=λ⟨i,hi⟩=>(hd i).2 hi;simp[hL,h1,h2]);have hg:Πx:D',hL (hL x)=x:=λx=>(by
    cases x with
     |inr p=>
      rcases p with ⟨i,b⟩;cases b with
       |false=>exact pc i
       |true=>exact pG i
     |inl d=>
      by_cases h1:∃i:bN k,d=γ i
      ·rcases h1 with ⟨i,rfl⟩;rw[pc]
      ·by_cases h2:∃i:bN k,d=G.J (γ i)
       ·rcases h2 with ⟨i,rfl⟩;rw[pG]
       ·have hd:Πi:bN k,d≠γ i/\d≠G.J (γ i):=λi=>⟨λh=>h1 ⟨i,h⟩,λh=>h2 ⟨i,h⟩⟩;have h6:Πi:bN k,G.J d≠γ i/\G.J d≠G.J (γ i):=λi=>⟨λh=>(hd i).2 (by rw[<-G.Q d,h]),λh=>(hd i).1 (nw G.J h)⟩;rw[ho d hd,ho (G.J d) h6,G.Q])
 let hY:a_ D':={toFun:=hL,invFun:=hL,left_inv:=hg,right_inv:=hg}
 have hw:Πx:D',hY x≠x:=λx=>(by
    cases x with
     |inr p=>rcases p with ⟨i,b⟩;cases b<;>simp[hY,hL]
     |inl d=>
      by_cases h1:∃i:bN k,d=γ i
      ·rcases h1 with ⟨i,rfl⟩;change hL (a4 (γ i))≠ a4 (γ i);rw[pc];simp
      ·by_cases h2:∃i:bN k,d=G.J (γ i)
       ·rcases h2 with ⟨i,rfl⟩;change hL (a4 (G.J (γ i)))≠ a4 (G.J (γ i));rw[pG];simp
       ·change hL (a4 d)≠ a4 d;rw[ho d (λi=>⟨λh=>h1 ⟨i,h⟩,λh=>h2 ⟨i,h⟩⟩)];exact λh=>G.ab d (gy h))
 let hV:a_ D':=
  { toFun:=λx=>match x with
     |a4 d=>a4 (G.I d)
     |a3 (i,false)=>a3 (i-1,false)
     |a3 (i,true)=>a3 (i+1,true)
    invFun:=λx=>match x with
     |a4 d=>a4 (G.I.symm d)
     |a3 (i,false)=>a3 (i+1,false)
     |a3 (i,true)=>a3 (i-1,true)
    left_inv:=λx=>(by cases x with|inl d=>simp|inr p=>rcases p with ⟨i,b⟩;cases b<;>simp)
    right_inv:=λx=>(by cases x with|inl d=>simp|inr p=>rcases p with ⟨i,b⟩;cases b<;>simp)}
 let G':Ad:={ D:=D',J:=hY,I:=hV,Q:=hg,ab:=hw};have zA:X hV=X G.I+2:=(by
    have hI:Πn:fV,Πd:G.D,(hV^n) (a4 d)=a4 ((G.I^n) d):=(by
       intro n;induction n using f0 with
        |zero=>intro _;rfl
        |succ n ih=>intro d;rw[e8,c5,Zo,e8,c5,Zo];exact ih (G.I d)
        |pred n ih=>intro d;rw[f5,c5,Zo,f5,c5,Zo];exact ih (K G.I d))
    have hB:Πn:fV,Πi:bN k,∃j:bN k,(hV^n) (a3 (i,false))=a3 (j,false):=(by
       intro n;induction n using f0 with
        |zero=>intro i;exact⟨i,rfl⟩
        |succ n ih=>intro i;rw[e8,c5,Zo];exact ih (i-1)
        |pred n ih=>intro i;rw[f5,c5,Zo];exact ih (i+1))
    have hA:Πn:fV,Πi:bN k,∃j:bN k,(hV^n) (a3 (i,true))=a3 (j,true):=(by
       intro n;induction n using f0 with
        |zero=>intro i;exact⟨i,rfl⟩
        |succ n ih=>intro i;rw[e8,c5,Zo];exact ih (i+1)
        |pred n ih=>intro i;rw[f5,c5,Zo];exact ih (i-1))
    let e:nR hV≃nR G.I⊕cs:=
     { toFun:=c3 (λx=>match x with
        |a4 d=>a4 (V G.I d)
        |a3 (_,b)=>a3 b) (λa b sl=>by
        obtain⟨n,hn⟩:=sl;cases a with
         |inl da=>
          rw[hI]at hn;cases b with
           |inr _=>cases hn
           |inl db=>exact Zz a4 (ap.sound (s:=Qt G.I) ⟨n,gy hn⟩)
         |inr pa=>
          rcases pa with ⟨ia,ba⟩;cases ba with
           |false=>obtain⟨j,hj⟩:=hB n ia;rw[hj]at hn;cases b with|inl _=>cases hn|inr pb=>rcases pb with ⟨_,bb⟩;cases hn;rfl
           |true=>obtain⟨j,hj⟩:=hA n ia;rw[hj]at hn;cases b with|inl _=>cases hn|inr pb=>rcases pb with ⟨_,bb⟩;cases hn;rfl)
       invFun:=λs=>match s with
        |a4 q=>c3 (λd=>V hV (a4 d)) (λa b sl=>by obtain ⟨n,hn⟩:=sl;exact Zg ⟨n,by rw[hI,hn]⟩) q
        |a3 b=>V hV (a3 (0,b))
       left_inv:=λq=>b_ q λx=>(by
          cases x with
           |inl d=>rfl
           |inr p=>
            rcases p with ⟨i,b⟩;apply Zg;cases b with
             |false=>
              have hp:Πm:ce,(hV^m) (a3 (0,false))=a3 (-d7 k m,false):=(by
                 intro m;induction m with
                  |zero=>change a3 (0,false)=a3 (-0,false);simp
                  |succ m ih=>rw[ZU,Zo,ih];change a3 (-d7 k m-1,false)=_;congr 2;have h1:d7 k (m+1)=d7 k m+1:=c_ (by simp[jU,jS]);rw[h1,kb,neg_add])
              exact⟨(((-i).1:ce):fV),by rw[d3,hp];congr 2;apply c_;simp⟩
             |true=>
              have hp:Πm:ce,(hV^m) (a3 (0,true))=a3 (d7 k m,true):=(by
                 intro m;induction m with
                  |zero=>rfl
                  |succ m ih=>rw[ZU,Zo,ih];change a3 (d7 k m+1,true)=_;congr 2;apply c_;simp[jU,jS])
              exact⟨((i.1:ce):fV),by rw[d3,hp];congr 2;apply c_;simp⟩)
       right_inv:=λs=>(by cases s with|inl q=>exact b_ q λ_=>rfl|inr b=>cases b<;>rfl)}
    unfold X;exact E8 (ZC e) (by simp))
 have Cp:X (hY.trans hV)=X (G.J.trans G.I)+k:=(by
    let v:a_ G.D:=G.J.trans G.I;let v':a_ D':=hY.trans hV;let vs:ce->a_ G.D:=λm=>ce.rec v (λr σ=>if hm:r<k then let i:bN k:=⟨r,hm⟩;swap (v (γ i)) (v (G.J (γ (i-1))))*σ else σ) m;have hu:Πm:ce,vs (m+1)=if hm:m<k then swap (v (γ ⟨m,hm⟩)) (v (G.J (γ (⟨m,hm⟩-1))))*vs m else vs m:=λ_=>rfl;have hq:Πm:ce,Πx:G.D,(Πi:bN k,i.1< m->¬(d2 v) x (γ i))->(vs m) x=v x:=(by
       intro m;induction m with
        |zero=>intro _ _;rfl
        |succ m ih=>
         intro x hx;rw[hu];split_ifs with hm
         ·let i:bN k:=⟨m,hm⟩;have h1:v x≠v (γ i):=λh=>hx i (lY m) (by rw[nw v h]);have h2:v x≠v (G.J (γ (i-1))):=λh=>hx i (lY m) (by rw[nw v h];exact Zl (n_ i));rw[Zo,ih x (λj hj=>hx j (by omega)),Zq h1 h2]
         ·exact ih x (λj hj=>hx j (by omega)))
    have hD:Πm:ce,Πi:bN k,i.1>=m->Πx:G.D,d2 v x (γ i)->d2 (vs m) x (γ i):=(by
       intro m;induction m with
        |zero=>intro _ _ _ h;exact h
        |succ m ih=>
         intro i hi x sz;have h3:Πy:G.D,d2 v y (γ i)->(vs (m+1)) y=(vs m) y:=λy hy=>(by
            rw[hu];split_ifs with hm
            ·let j:bN k:=⟨m,hm⟩;have hK:j≠i:=λh=>(by have:=Zz gP h;dsimp[j]at this;omega);have hh:¬(d2 v) y (γ j):=λh=>hK (n0 j i (h.symm.trans hy));have oC:(vs m) y=v y:=hq m y (λl hl h=>by have hM:l≠i:=λhe=>(by subst he;omega);exact hM (n0 l i (h.symm.trans hy)));rw[Zo,oC];have h1:v y≠v (γ j):=λh=>hh (by rw[nw v h]);have h2:v y≠v (G.J (γ (j-1))):=λh=>hh (by rw[nw v h];exact(n_ j).symm);rw[Zq h1 h2]
            ·rfl)
         have ζ:d2 (vs m) x (γ i):=ih i (by omega) x sz;obtain⟨n,hn⟩:=aV (vs m) ζ;have hF:Πy:G.D,d2 v y (γ i)->d2 v ((vs m) y) (γ i):=λy hy=>(by have:(vs m) y=v y:=hq m y (λl hl h=>by have:l≠i:=λhe=>(by subst he;omega);exact this (n0 l i (h.symm.trans hy)));rw[this];exact(Zl ⟨(1:fV),by simp⟩).trans hy);have h0:Πr:ce,((vs (m+1))^r) x=((vs m)^r) x/\ d2 v (((vs m)^r) x) (γ i):=λr=>(by
            induction r with
             |zero=>exact ⟨rfl,sz⟩
             |succ r ihr=>rw[ZU,Zo,ZU,Zo,ihr.1];exact⟨h3 _ ihr.2,hF _ ihr.2⟩)
         exact⟨(n:fV),by rw[d3,(h0 n).1,hn]⟩)
    have hC:Πm:ce,m<=k->X (vs m)=X v+m:=(by
       intro m;induction m with
        |zero=>intro _;simp[vs]
        |succ m ih=>intro hm;have n2:m<k:=(by omega);let i:bN k:=⟨m,n2⟩;have CF:d2 (vs m) (v (γ i)) (v (G.J (γ (i-1)))):=(by have h1:d2 (vs m) (v (γ i)) (γ i):=hD m i (by dsimp[i];omega) _ (Zl ⟨(1:fV),by simp⟩);have h2:d2 (vs m) (v (G.J (γ (i-1)))) (γ i):=hD m i (by dsimp[i];omega) _ ((Zl ⟨(1:fV),by simp⟩).trans (n_ i).symm);exact h1.trans h2.symm);have re:v (γ i)≠v (G.J (γ (i-1))):=λh=>n7 i (i-1) (nw v h);have hR:X (vs (m+1))=X (vs m)+1:=(by rw[hu,dif_pos n2];exact T (vs m) re CF);rw[hR,ih (by omega)];omega)
    have hG:Πx:G.D,(vs k) x=if h1:∃i:bN k,v x=v (γ i)then v (G.J (γ (choose h1-1))) else if h2:∃i:bN k,v x=v (G.J (γ (i-1)))then v (γ (choose h2)) else v x:=(by
       have h4:Πm:ce,m<=k->Πx:G.D,(vs m) x=if h1:∃i:bN k,i.1< m/\v x=v (γ i)then v (G.J (γ (choose h1-1))) else if h2:∃i:bN k,i.1< m/\v x=v (G.J (γ (i-1)))then v (γ (choose h2)) else v x:=(by
          intro m;induction m with
           |zero=>intro _ x;simp[vs]
           |succ m ih=>
            intro hm x;have n2:m<k:=(by omega);let i0:bN k:=⟨m,n2⟩;rw[hu,dif_pos n2,Zo,ih (by omega) x];have hz:Π(i j:bN k),i≠j->v (γ i)≠v (γ j)/\v (γ i)≠v (G.J (γ (j-1)))/\ v (G.J (γ (i-1)))≠v (G.J (γ (j-1))):=λi j DL=>⟨λh=>DL (nW (nw v h)),λh=>DL (n0 i j (by rw[nw v h];exact(n_ j).symm)),λh=>DL (by have h1:=n_ i;have h2:=n_ j;rw[nw v h]at h1;exact n0 i j (h1.trans h2.symm))⟩;have wh:v (γ i0)≠v (G.J (γ (i0-1))):=λh=>n7 i0 (i0-1) (nw v h);by_cases h1:∃i:bN k,i.1< m/\v x=v (γ i)
            ·rcases h1 with ⟨i,hi,sz⟩;have h8:∃j:bN k,j.1< m+1/\v x=v (γ j):=⟨i,by omega,sz⟩;have hW:choose (⟨i,hi,sz⟩:∃i:bN k,i.1< m/\v x=v (γ i))=i:=nW (nw v (E8 (Z0 (⟨i,hi,sz⟩:∃i:bN k,i.1< m/\v x=v (γ i))).2.symm sz));have hN:choose h8=i:=nW (nw v (E8 (Z0 h8).2.symm sz));rw[dif_pos ⟨i,hi,sz⟩,dif_pos h8,hW,hN];have hd:=hz i0 i (λh=>by have:=Zz gP h;dsimp[i0]at this;omega);rw[Zq hd.2.1.symm hd.2.2.symm]
            ·by_cases h2:∃i:bN k,i.1< m/\v x=v (G.J (γ (i-1)))
             ·rcases h2 with ⟨i,hi,sz⟩;have h8:¬∃j:bN k,j.1< m+1/\v x=v (γ j):=λ⟨j,hj,Dn⟩=>n7 j (i-1) (nw v (E8 Dn.symm sz));have ob:∃j:bN k,j.1< m+1/\v x=v (G.J (γ (j-1))):=⟨i,by omega,sz⟩;have hW:choose (⟨i,hi,sz⟩:∃i:bN k,i.1< m/\v x=v (G.J (γ (i-1))))=i:=(by have:= E8 (Z0 (⟨i,hi,sz⟩:∃i:bN k,i.1< m/\v x=v (G.J (γ (i-1))))).2.symm sz;have hs:=nW (nw G.J (nw v this));exact(by have:=Zz (·+1) hs;simp at this⊢;exact this));have hN:choose ob=i:=(by have:= E8 (Z0 ob).2.symm sz;have hs:=nW (nw G.J (nw v this));exact(by have:=Zz (·+1) hs;simp at this⊢;exact this));rw[dif_neg h1,dif_pos ⟨i,hi,sz⟩,dif_neg h8,dif_pos ob,hW,hN];have χ:=hz i0 i (λh=>by have:=Zz gP h;dsimp[i0]at this;omega);have h7:=hz i i0 (λh=>by have:=Zz gP h;dsimp[i0]at this;omega);exact Zq χ.1.symm h7.2.1
             ·rw[dif_neg h1,dif_neg h2];by_cases Λ:v x=v (γ i0)
              ·have h8:∃j:bN k,j.1< m+1/\v x=v (γ j):=⟨i0,by dsimp[i0];omega,Λ⟩;have hN:choose h8=i0:=nW (nw v (E8 (Z0 h8).2.symm Λ));have Μ:swap (v (γ i0)) (v (G.J (γ (i0-1)))) (v x)=v (G.J (γ (i0-1))):=(by rw[Λ,M]);rw[Μ,dif_pos h8,hN]
              ·by_cases og:v x=v (G.J (γ (i0-1)))
               ·have h8:¬∃j:bN k,j.1< m+1/\v x=v (γ j):=λ⟨j,_,Dn⟩=>n7 j (i0-1) (nw v (E8 Dn.symm og));have ob:∃j:bN k,j.1< m+1/\v x=v (G.J (γ (j-1))):=⟨i0,by dsimp[i0];omega,og⟩;have hN:choose ob=i0:=(by have:= E8 (Z0 ob).2.symm og;have hs:=nW (nw G.J (nw v this));exact(by have:=Zz (·+1) hs;simp at this⊢;exact this));have Μ:swap (v (γ i0)) (v (G.J (γ (i0-1)))) (v x)=v (γ i0):=(by rw[og,Zs]);rw[Μ,dif_neg h8,dif_pos ob,hN]
               ·have h8:¬∃j:bN k,j.1< m+1/\v x=v (γ j):=λ⟨j,hj,Dn⟩=>(by
                   by_cases h9:j.1< m
                   ·exact h1 ⟨j,h9,Dn⟩
                   ·have:j=i0:=c_ (by dsimp[i0];omega);exact Λ (this▸Dn))
                have ob:¬∃j:bN k,j.1< m+1/\v x=v (G.J (γ (j-1))):=λ⟨j,hj,Dn⟩=>(by
                   by_cases h9:j.1< m
                   ·exact h2 ⟨j,h9,Dn⟩
                   ·have:j=i0:=c_ (by dsimp[i0];omega);exact og (this▸Dn))
                rw[Zq Λ og,dif_neg h8,dif_neg ob])
       intro x;have h:=h4 k c7 x;have hS:(∃i:bN k,i.1<k/\v x=v (γ i))↔∃i:bN k,v x=v (γ i):=⟨λ⟨i,_,hi⟩=>⟨i,hi⟩,λ⟨i,hi⟩=>⟨i,i.2,hi⟩⟩;have hP:(∃i:bN k,i.1<k/\v x=v (G.J (γ (i-1))))↔∃i:bN k,v x=v (G.J (γ (i-1))):=⟨λ⟨i,_,hi⟩=>⟨i,hi⟩,λ⟨i,hi⟩=>⟨i,i.2,hi⟩⟩;rw[h];by_cases p1:∃i:bN k,v x=v (γ i)
       ·have Ρ:=R hS p1;rw[dif_pos Ρ,dif_pos p1];exact Zz (λj=>v (G.J (γ (j-1)))) (nW (nw v (E8 (Z0 Ρ).2.symm (Z0 p1))))
       ·have Ρ:¬∃i:bN k,i.1<k/\v x=v (γ i):=λh=>p1 (W hS h);rw[dif_neg Ρ,dif_neg p1];by_cases p2:∃i:bN k,v x=v (G.J (γ (i-1)))
        ·have oF:=R hP p2;rw[dif_pos oF,dif_pos p2];congr 2;have hs:=nW (nw G.J (nw v (E8 (Z0 oF).2.symm (Z0 p2))));exact(by have:=Zz (·+1) hs;simp at this⊢)
        ·have oF:¬∃i:bN k,i.1<k/\v x=v (G.J (γ (i-1))):=λh=>p2 (W hP h);rw[dif_neg oF,dif_neg p2])
    let φ:D'->G.D:=λx=>match x with
     |a4 d=>d
     |a3 (i,false)=>γ (i+1)
     |a3 (i,true)=>G.J (γ (i-1))
    have ht:Πx:D',d2 (vs k) (φ x) (φ (v' x)):=λx=>(by
       cases x with
        |inr p=>
         rcases p with ⟨i,b⟩;cases b with
          |false=>have h1:φ (a3 (i,false))=γ (i+1):=rfl;have hv:v' (a3 (i,false))=a4 (v (G.J (γ i))):=(by change hV (hL (a3 (i,false)))=_;change a4 (G.I (γ i))=a4 (G.I (G.J (G.J (γ i))));rw[G.Q]);rw[h1,hv];change d2 (vs k) (γ (i+1)) (v (G.J (γ i)));refine⟨1,?_⟩;rw[c5,hG (γ (i+1))];have hp:∃j:bN k,v (γ (i+1))=v (γ j):=⟨i+1,rfl⟩;rw[dif_pos hp];have hc:choose hp=i+1:=nW (nw v (Z0 hp).symm);rw[hc];simp
          |true=>have h1:φ (a3 (i,true))=G.J (γ (i-1)):=rfl;have hv:v' (a3 (i,true))=a4 (v (γ i)):=rfl;rw[h1,hv];change d2 (vs k) (G.J (γ (i-1))) (v (γ i));refine⟨1,?_⟩;rw[c5,hG (G.J (γ (i-1)))];have ov:¬∃j:bN k,v (G.J (γ (i-1)))=v (γ j):=λ⟨j,hj⟩=>n7 j (i-1) (nw v hj.symm);have Χ:∃j:bN k,v (G.J (γ (i-1)))=v (G.J (γ (j-1))):=⟨i,rfl⟩;rw[dif_neg ov,dif_pos Χ];have hc:choose Χ=i:=(by have hs:=nW (nw G.J (nw v (Z0 Χ).symm));exact(by have:=Zz (·+1) hs;simp at this⊢;exact this));rw[hc]
        |inl d=>
         by_cases h1:∃i:bN k,d=γ i
         ·rcases h1 with ⟨i,rfl⟩;have hv:v' (a4 (γ i))=a3 (i-1,false):=(by change hV (hL (a4 (γ i)))=_;rw[pc];rfl);rw[hv];change d2 (vs k) (γ i) (γ (i-1+1));simp only[sub_add_cancel];exact Zm _ _
         ·by_cases h2:∃i:bN k,d=G.J (γ i)
          ·rcases h2 with ⟨i,rfl⟩;have hv:v' (a4 (G.J (γ i)))=a3 (i+1,true):=(by change hV (hL (a4 (G.J (γ i))))=_;rw[pG];rfl);rw[hv];change d2 (vs k) (G.J (γ i)) (G.J (γ (i+1-1)));simp only[add_sub_cancel_right];exact Zm _ _
          ·have hd:Πi:bN k,d≠γ i/\d≠G.J (γ i):=λi=>⟨λh=>h1 ⟨i,h⟩,λh=>h2 ⟨i,h⟩⟩;have hv:v' (a4 d)=a4 (v d):=(by change hV (hL (a4 d))=_;rw[ho d hd];rfl);rw[hv];change d2 (vs k) d (v d);refine⟨1,?_⟩;rw[c5,hG d];have ov:¬∃i:bN k,v d=v (γ i):=λ⟨i,hi⟩=>(hd i).1 (nw v hi);have Χ:¬∃i:bN k,v d=v (G.J (γ (i-1))):=λ⟨i,hi⟩=>(hd (i-1)).2 (nw v hi);rw[dif_neg ov,dif_neg Χ])
    have hf:Πd:G.D,d2 v' (a4 d) (a4 ((vs k) d)):=λd=>(by
       by_cases h1:∃i:bN k,d=γ i
       ·rcases h1 with ⟨i,rfl⟩;rw[hG (γ i),dif_pos ⟨i,rfl⟩];have hc:choose (⟨i,rfl⟩:∃j:bN k,v (γ i)=v (γ j))=i:=nW (nw v (Z0 (⟨i,rfl⟩:∃j:bN k,v (γ i)=v (γ j))).symm);rw[hc];refine⟨(2:fV),?_⟩;rw[show (2:fV)=((2:ce):fV) from rfl,d3];change v' (hV (hL (a4 (γ i))))=_;rw[pc];change hV (hL (a3 (i-1,false)))=_;change a4 (G.I (γ (i-1)))=a4 (G.I (G.J (G.J (γ (i-1)))));rw[G.Q]
       ·by_cases h2:∃i:bN k,d=G.J (γ (i-1))
        ·rcases h2 with ⟨i,rfl⟩;have ov:¬∃j:bN k,v (G.J (γ (i-1)))=v (γ j):=λ⟨j,hj⟩=>n7 j (i-1) (nw v hj.symm);rw[hG (G.J (γ (i-1))),dif_neg ov,dif_pos ⟨i,rfl⟩];have hc:choose (⟨i,rfl⟩:∃j:bN k,v (G.J (γ (i-1)))=v (G.J (γ (j-1))))=i:=(by have hs:=nW (nw G.J (nw v (Z0 (⟨i,rfl⟩:∃j:bN k,v (G.J (γ (i-1)))=v (G.J (γ (j-1))))).symm));exact(by have:=Zz (·+1) hs;simp at this⊢;exact this));rw[hc];refine⟨(2:fV),?_⟩;rw[show (2:fV)=((2:ce):fV) from rfl,d3];change v' (hV (hL (a4 (G.J (γ (i-1))))))=_;rw[pG];change hV (hL (a3 (i-1+1,true)))=_;simp only[sub_add_cancel];change a4 (G.I (G.J (γ i)))=_;rfl
        ·have hd:Πi:bN k,d≠γ i/\d≠G.J (γ i):=λi=>⟨λh=>h1 ⟨i,h⟩,λh=>h2 ⟨i+1,by simpa using h⟩⟩;rw[hG d];have ov:¬∃i:bN k,v d=v (γ i):=λ⟨i,hi⟩=>(hd i).1 (nw v hi);have Χ:¬∃i:bN k,v d=v (G.J (γ (i-1))):=λ⟨i,hi⟩=>(hd (i-1)).2 (nw v hi);rw[dif_neg ov,dif_neg Χ];refine⟨1,?_⟩;rw[c5];change hV (hL (a4 d))=_;rw[ho d hd];rfl)
    let e:nR v'≃nR (vs k):=
     { toFun:=c3 (λx=>V (vs k) (φ x)) λa b sl=>by
        apply Zg;obtain⟨n,hn⟩:=aV v' sl;have μ:Πm:ce,d2 (vs k) (φ a) (φ ((v'^m) a)):=λm=>(by
           induction m with
            |zero=>exact Zm _ _
            |succ m ih=>rw[ZU,Zo];exact ih.trans (ht _))
        exact hn▸μ n
       invFun:=c3 (λd=>V v' (a4 d)) λa b sl=>(by
          apply Zg;obtain⟨n,hn⟩:=aV (vs k) sl;have μ:Πm:ce,d2 v' (a4 a) (a4 (((vs k)^m) a)):=λm=>(by
             induction m with
              |zero=>exact Zm _ _
              |succ m ih=>rw[ZU,Zo];exact ih.trans (hf _))
          exact hn▸μ n)
       left_inv:=λq=>b_ q λx=>(by
          apply Zg;cases x with
           |inl d=>exact Zm _ _
           |inr p=>
            rcases p with ⟨i,b⟩;cases b with
             |false=>exact⟨(1:fV),by rw[c5];change hV (hL (a4 (γ (i+1))))=a3 (i,false);rw[pc];change a3 (i+1-1,false)=_;simp⟩
             |true=>exact⟨(1:fV),by rw[c5];change hV (hL (a4 (G.J (γ (i-1)))))=a3 (i,true);rw[pG];change a3 (i-1+1,true)=_;simp⟩)
       right_inv:=λq=>b_ q λ_=>rfl}
    unfold X;have:=ZC e;exact E8 this (hC k c7))
 let qL:av hY hV:=mC hY hV (a3 (0,false));let qR:av hY hV:=mC hY hV (a3 (0,true));have hQ:Πi:bN k,mC hY hV (a3 (i,false))=qL:=λi=>(by
    apply Zg;have μ:Πm:ce,(cS hY hV).r (a3 (0,false)) (a3 (-d7 k m,false)):=λm=>(by
       induction m with
        |zero=>exact(by change(cS hY hV).r (a3 (0,false)) (a3 (-0,false));simp)
        |succ m ih=>refine Ze _ _ _ ih ?_;have h:hV (a3 (-d7 k m,false))=a3 (-d7 k (m+1),false):=(by change a3 (-d7 k m-1,false)=_;congr 2;have h1:d7 k (m+1)=d7 k m+1:=c_ (by simp[jU,jS]);rw[h1,kb,neg_add]);rw[<-h];exact Zd _ _ (a5 rfl))
    have h:=μ (-i).1;have hZ:-d7 k (-i).1=i:=(by rw[show d7 k (-i).1=-i from c_ (Z4 (-i).2),neg_neg]);rw[hZ]at h;exact Zf _ _ h)
 have hU:Πi:bN k,mC hY hV (a3 (i,true))=qR:=λi=>(by
    apply Zg;have μ:Πm:ce,(cS hY hV).r (a3 (0,true)) (a3 (d7 k m,true)):=λm=>(by
       induction m with
        |zero=>exact gI (a3 (0,true))
        |succ m ih=>refine Ze _ _ _ ih ?_;have h:hV (a3 (d7 k m,true))=a3 (d7 k (m+1),true):=(by change a3 (d7 k m+1,true)=_;congr 2;apply c_;simp[jU,jS]);rw[<-h];exact Zd _ _ (a5 rfl))
    have h:=μ i.1;have hZ:d7 k i.1=i:=c_ (Z4 i.2);rw[hZ]at h;exact Zf _ _ h)
 have hE:Πx:D',mC hY hV x=qL\/mC hY hV x=qR:=λx=>(by
    cases x with
     |inr p=>rcases p with ⟨i,b⟩;cases b<;>[exact a8 (hQ i);exact a5 (hU i)]
     |inl d=>
      have E:(cS G.J G.I).r (γ 0) d:=Zh (W e3 Y.le (mC G.J G.I (γ 0)) (mC G.J G.I d));have h5:Πa b:G.D,(cS G.J G.I).r a b->(mC hY hV (a4 a)=mC hY hV (a4 b))\/((mC hY hV (a4 a)=qL\/mC hY hV (a4 a)=qR)/\ (mC hY hV (a4 b)=qL\/mC hY hV (a4 b)=qR)):=(by
         intro a b sl;induction sl with
          |rel u v Φ=>
           rcases Φ with rfl|rfl
           ·by_cases h1:∃i:bN k,u=γ i
            ·rcases h1 with ⟨i,rfl⟩;right;refine⟨a8 (E8 (Zg (Zd (a4 (γ i)) (a3 (i,false)) (a8 (pc i).symm))) (hQ i)),a5 (E8 (Zg (Zd (a4 (G.J (γ i))) (a3 (i,true)) (a8 (pG i).symm))) (hU i))⟩
            ·by_cases h2:∃i:bN k,u=G.J (γ i)
             ·rcases h2 with ⟨i,rfl⟩;right;rw[G.Q];refine⟨a5 (E8 (Zg (Zd (a4 (G.J (γ i))) (a3 (i,true)) (a8 (pG i).symm))) (hU i)),a8 (E8 (Zg (Zd (a4 (γ i)) (a3 (i,false)) (a8 (pc i).symm))) (hQ i))⟩
             ·left;apply Zg;have:hY (a4 u)=a4 (G.J u):=ho u (λi=>⟨λh=>h1 ⟨i,h⟩,λh=>h2 ⟨i,h⟩⟩);rw[<-this];exact Zd _ _ (a8 rfl)
           ·left;exact Zg (Zd (a4 u) (hV (a4 u)) (a5 rfl))
          |refl _=>left;rfl
          |symm _ _ _ ih=>exact ih.elim (λh=>a8 h.symm) (λ⟨ha,hb⟩=>a5 ⟨hb,ha⟩)
          |trans _ _ _ _ _ ih1 ih2=>
           rcases ih1 with h1| ⟨ha,o7⟩
           ·rcases ih2 with h2| ⟨rb,hc⟩
            ·exact a8 (h1.trans h2)
            ·exact a5 ⟨h1.symm▸rb,hc⟩
           ·rcases ih2 with h2| ⟨_,hc⟩
            ·exact a5 ⟨ha,h2▸o7⟩
            ·exact a5 ⟨ha,hc⟩)
      rcases h5 (γ 0) d E with h| ⟨_,hd⟩
      ·left;exact E8 h.symm (E8 (Zg (Zd (a4 (γ 0)) (a3 (0,false)) (a8 (pc 0).symm))) (hQ 0))
      ·exact hd)
 have r3:nC hY hV<=2:=(by unfold nC;have hX:(b4:ac (av hY hV))⊆{qL,qR}:=λq _=>b_ q λx=>(by change mC hY hV x∈({qL,qR}:ac (av hY hV));rcases hE x with h|h<;>simp[h]);exact(c8 hX).trans jM);have r5:a6 D'=a6 G.D+2*k:=(by simp[D'];omega);have hH:=G'.aK;change X hV+X (hY.trans hV)<=a6 D'/2+2*nC hY hV at hH;have Ah:2<=nC hY hV:=(by omega);have hO:qL≠qR:=λΗ=>(by have h1:(b4:ac (av hY hV))⊆{qL}:=λq _=>b_ q λx=>(by change mC hY hV x∈({qL}:ac (av hY hV));rcases hE x with h|h<;>simp[h,Η]);have yf:nC hY hV<=1:=(by unfold nC;exact(c8 h1).trans (by simp));omega);refine⟨λd=>mC hY hV (a4 d)=qL,?_,?_,?_⟩
 ·intro d;have h:mC hY hV (a4 (G.I d))=mC hY hV (a4 d):=Zg (Zf _ _ (Zd (a4 d) (a4 (G.I d)) (a5 rfl)));exact gj.of_eq (Zz (·=qL) h)
 ·intro d hd;have h:mC hY hV (a4 (G.J d))=mC hY hV (a4 d):=Zg (Zf _ _ (Zd (a4 d) (a4 (G.J d)) (a8 (ho d hd).symm)));exact gj.of_eq (Zz (·=qL) h)
 ·intro i;have hl:mC hY hV (a4 (γ i))=qL:= E8 (Zg (Zd (a4 (γ i)) (a3 (i,false)) (a8 (pc i).symm))) (hQ i);have hr:mC hY hV (a4 (G.J (γ i)))=qR:= E8 (Zg (Zd (a4 (G.J (γ i))) (a3 (i,true)) (a8 (pG i).symm))) (hU i);refine⟨hl,?_⟩;exact λh=>hO (E8 h.symm hr)
abbrev vO (G:Ad):a_ G.D:=G.J.trans G.I
structure Aa (G:Ad) where
 o:nR (vO G)
 ah:nR (vO G)->ce
 ar:Πv:nR (vO G),v≠o->G.D
 j:ah o=0
 ay:Πv hv,V (vO G) (ar v hv)=v
 i:Πv hv,ah (V (vO G) (G.J (ar v hv)))+1=ah v
namespace Aa
variable {G:Ad}
def b (T:Aa G)(d:G.D):Prop:=∃(v:nR (vO G)) (hv:v≠T.o),d=T.ar v hv
def ai (T:Aa G)(d:G.D):Prop:=T.b d\/T.b (G.J d)
lemma aw (T:Aa G)(d:G.D):T.ai (G.J d)↔T.ai d:=by simp only[ai,G.Q];exact or_comm
lemma a (T:Aa G){v:nR (vO G)}(hv:v≠T.o):0<T.ah v:=by have:=T.i v hv;omega
lemma t (T:Aa G){o9 o8:nR (vO G)}{sk:o9≠T.o}{sd:o8≠T.o}
(ha:T.ar o9 sk=T.ar o8 sd):o9=o8:=by rw[<-T.ay o9 sk,<-T.ay o8 sd,ha]
lemma n (T:Aa G){o9 o8:nR (vO G)}{sk:o9≠T.o}{sd:o8≠T.o}:T.ar o9 sk≠G.J (T.ar o8 sd):=λΗ=>by
 have hd:=T.i o9 sk;have ha:=T.i o8 sd;have hb:V (vO G) (G.J (T.ar o9 sk))=o8:=(by rw[Η,G.Q,T.ay]);have hc:V (vO G) (G.J (T.ar o8 sd))=o9:=(by rw[<-Η,T.ay]);rw[hb]at hd;rw[hc]at ha;omega
noncomputable def nS (T:Aa G)(v:nR (vO G)):nR (vO G):=if hv:v=T.o then T.o else V (vO G) (G.J (T.ar v hv))
lemma aG (T:Aa G){v:nR (vO G)}(hv:v≠T.o):T.ah (T.nS v)+1=T.ah v:=by simp only[nS,dif_neg hv];exact T.i v hv
noncomputable def aj (T:Aa G)(v:nR (vO G)):ae (nR (vO G)):=(jY (T.ah v+1)).map λi=>(T.nS^[i]) v
lemma aa (T:Aa G)(v:nR (vO G)):Πi:ce,i<=T.ah v->T.ah ((T.nS^[i]) v)=T.ah v-i:=by
 intro i;induction i with
  |zero=>intro _;simp
  |succ i ih=>intro hi;rw[i'];have ha:T.ah ((T.nS^[i]) v)=T.ah v-i:=ih (by omega);have hb:(T.nS^[i]) v≠T.o:=λh=>(by rw[h,T.j]at ha;omega);have:=T.aG hb;omega
lemma al (T:Aa G)(v:nR (vO G)):(T.nS^[T.ah v]) v=T.o:=by have hd:T.ah ((T.nS^[T.ah v]) v)=0:=(by rw[T.aa v (T.ah v) c7];omega);by_contra ha;have:=T.a ha;omega
lemma c (T:Aa G)(v:nR (vO G)){i:ce}(hi:i<T.ah v):(T.nS^[i]) v≠T.o:=λh=>by
 have:=T.aa v i (by omega);rw[h,T.j]at this;omega
lemma af (T:Aa G)(v u:nR (vO G)):u∈T.aj v↔∃i≤T.ah v,(T.nS^[i]) v=u:=by simp only[aj,d1,k8,ce.lt_succ_iff]
lemma aA (T:Aa G)(v:nR (vO G)):T.o∈T.aj v:=R (T.af v T.o) ⟨T.ah v,c7,T.al v⟩
lemma cn (T:Aa G)(e:G.D)
(hN:¬T.ai e)
(hC:V (vO G) e≠V (vO G) (G.J e)):∃(k:ce) (hk:2<=k) (γ:bN k->G.D),γ ⟨0,by omega⟩=e/\(Πi:bN k,i.1≠0->T.ai (γ i))/\e4 γ/\(Πi j:bN k,γ i≠G.J (γ j))/\(Πi:bN k,d2 (vO G) (γ i) (G.J (γ ⟨(i.1+k-1)%k,ZP _ (by omega)⟩)))/\(Πi j:bN k,d2 (vO G) (γ i) (γ j)->i=j)/\(Πi:bN k,V (vO G) (γ i)∈T.aj (V (vO G) e)\/V (vO G) (γ i)∈T.aj (V (vO G) (G.J e))):=by
 classical
 let u0:=V (vO G) e;let v0:=V (vO G) (G.J e);have ho:u0≠v0:=hC;have hu:∃a:ce,(T.nS^[a]) v0∈T.aj u0:=⟨T.ah v0,by rw[T.al];exact T.aA u0⟩;let a:=ic hu;have hs:(T.nS^[a]) v0∈T.aj u0:=f9 hu;have vY:a<=T.ah v0:=gF hu (by rw[T.al];exact T.aA u0);have hn:Πi<a,(T.nS^[i]) v0∉T.aj u0:=λi hi=>i4 hu hi;let w:=(T.nS^[a]) v0;obtain⟨b,vX,ht⟩:=W (T.af u0 w) hs;have uz:¬(a=0/\b=0):=λ⟨hO,hH⟩=>ho (by have hF:w=v0:=(by simp[w,hO]);have hK:u0=w:=(by simpa[hH]using ht);exact hK.trans hF);let pv:ae G.D:=(jQ a).map λi=>T.ar ((T.nS^[i.1]) v0) (T.c v0 (by omega));let pu:ae G.D:=nG ((jQ b).map λj=>G.J (T.ar ((T.nS^[j.1]) u0) (T.c u0 (by omega))));let L:ae G.D:=e::(pv++pu);have hA:O L=1+a+b:=(by simp[L,pv,pu];omega);let k:=O L;have hk:2<=k:=(by omega);have:fR k:=⟨by omega⟩;let γ:bN k->G.D:=λi=>L[i.1]'i.2;have hl:Πj:ce,Πhj:j<b,pu[j]'(by simp[pu];omega)=G.J (T.ar ((T.nS^[b-1-j]) u0) (T.c u0 (by omega))):=(by intro j hj;simp only[pu,Km,ZV,kP,Kg,iw];exact rfl);have hh:Πm:ce,Πhm:m<k,m≠0->L[m]'hm=(pv++pu)[m-1]'(by simp[pv,pu];omega):=(by intro m hm hG;cases m with|zero=>exact absurd rfl hG|succ r=>rfl);have hd:Πi:bN k,V (vO G) (γ i)=if i.1=0 then u0 else if i.1<=a then(T.nS^[i.1-1]) v0 else(T.nS^[1+a+b-i.1]) u0:=(by
    intro i;change V (vO G) L[i.1]=_;by_cases h0:i.1=0
    ·simp[h0,L,u0]
    ·rw[b3 h0];have hB:L[i.1]'i.2=(pv++pu)[i.1-1]'(by simp[pv,pu];omega):=hh i.1 i.2 h0;rw[hB];by_cases h1:i.1<=a
     ·rw[if_pos h1,Kk (by rw[show O pv=a by simp[pv]];omega)];simp only[pv,Kg,iw];exact T.ay _ _
     ·rw[b3 h1,z (by rw[show O pv=a by simp[pv]];omega)];have hf:O pv=a:=(by simp[pv]);simp only[hf];rw[hl _ (by omega)];have hz:b-1-(i.1-1-a)<T.ah u0:=(by omega);have hy:V (vO G) (G.J (T.ar ((T.nS^[b-1-(i.1-1-a)]) u0) (T.c u0 hz)))=T.nS ((T.nS^[b-1-(i.1-1-a)]) u0):=(by simp only[nS,dif_neg (T.c u0 hz)]);rw[hy,<-i' T.nS];congr 2;omega)
 have hc:Πi:bN k,V (vO G) (G.J (γ i))=if i.1=0 then v0 else if i.1<=a then(T.nS^[i.1]) v0 else(T.nS^[1+a+b-i.1-1]) u0:=(by
    intro i;change V (vO G) (G.J L[i.1])=_;by_cases h0:i.1=0
    ·simp[h0,L,v0]
    ·rw[b3 h0];have hB:L[i.1]'i.2=(pv++pu)[i.1-1]'(by simp[pv,pu];omega):=hh i.1 i.2 h0;rw[hB];by_cases h1:i.1<=a
     ·rw[if_pos h1,Kk (by simp only[pv,ZV,kP];omega)];simp only[pv,Kg,iw,bN.val_cast];have hx:i.1-1<T.ah v0:=(by omega);have hy:V (vO G) (G.J (T.ar ((T.nS^[i.1-1]) v0) (T.c v0 hx)))=T.nS ((T.nS^[i.1-1]) v0):=(by simp only[nS,dif_neg (T.c v0 hx)]);rw[hy,<-i' T.nS];congr 2;omega
     ·rw[b3 h1];have hf:O pv=a:=(by simp[pv]);rw[z (by omega)];rw[show pu[i.1-1-O pv]'(by simp[pv,pu];omega)=pu[i.1-1-a]'(by simp[pu];omega) by congr 1;rw[hf]];rw[hl _ (by omega),G.Q,T.ay];have DJ:i.1<1+a+b:=hA▸i.2;have hw:b-1-(i.1-1-a)=1+a+b-i.1-1:=(by omega);rw[hw])
 have n0:Πi j:bN k,d2 (vO G) (γ i) (γ j)->i=j:=(by
    intro i j hI;have hP:V (vO G) (γ i)=V (vO G) (γ j):=Zg hI;rw[hd i,hd j]at hP;have zR:=Zz T.ah hP;have ha:Πp q:ce,p<a->q<a->(T.nS^[p]) v0=(T.nS^[q]) v0->p=q:=(by intro p q hp hq h;have:=Zz T.ah h;rw[T.aa v0 p (by omega),T.aa v0 q (by omega)]at this;omega);have hb:Πp q:ce,p<=b->q<=b->(T.nS^[p]) u0=(T.nS^[q]) u0->p=q:=(by intro p q hp hq h;have:=Zz T.ah h;rw[T.aa u0 p (by omega),T.aa u0 q (by omega)]at this;omega);have he:Πp q:ce,p<a->q<=b->(T.nS^[p]) v0≠(T.nS^[q]) u0:=λp q hp hq h=>hn p hp (R (T.af u0 _) ⟨q,by omega,h.symm⟩);apply c_;split_ifs at hP with hS _ _ _ hV _ _ hV
    ·omega
    ·exact absurd hP.symm (he (j.1-1) 0 (by omega) (by omega))
    ·have:=hb 0 (1+a+b-j.1) (by omega) (by omega) hP;omega
    ·exact absurd hP (he (i.1-1) 0 (by omega) (by omega))
    ·have:=ha (i.1-1) (j.1-1) (by omega) (by omega) hP;omega
    ·exact absurd hP (he (i.1-1) (1+a+b-j.1) (by omega) (by omega))
    ·have:=hb (1+a+b-i.1) 0 (by omega) (by omega) hP;omega
    ·exact absurd hP.symm (he (j.1-1) (1+a+b-i.1) (by omega) (by omega))
    ·have:=hb (1+a+b-i.1) (1+a+b-j.1) (by omega) (by omega) hP;omega)
 have oy:Πi:bN k,i.1≠0->T.ai (γ i):=(by
    intro i hS;change T.ai L[i.1];have hB:L[i.1]'i.2=(pv++pu)[i.1-1]'(by simp[pv,pu];omega):=hh i.1 i.2 hS;rw[hB];by_cases h1:i.1<=a
    ·rw[Kk (by simp[pv];omega)];simp only[pv,Kg,iw];exact a8 ⟨_,_,rfl⟩
    ·have hf:O pv=a:=(by simp[pv]);rw[z (by omega)];simp only[hf];rw[hl _ (by omega)];exact a5 (by rw[G.Q];exact⟨_,_,rfl⟩))
 refine⟨k,hk,γ,rfl,oy,?_,?_,?_,n0,?_⟩
 ·intro i j hE;exact n0 i j (by rw[hE])
 ·intro i j hE;by_cases hS:i.1=0
  ·have hU:γ i=e:=(by simp[γ,hS,L]);by_cases hM:j.1=0
   ·have hT:γ j=e:=(by simp[γ,hM,L]);rw[hU,hT]at hE;exact G.ab e hE.symm
   ·exact hN (W (T.aw e) (by rw[<-hU,hE,G.Q];exact oy j hM))
  ·by_cases hM:j.1=0
   ·have hT:γ j=e:=(by simp[γ,hM,L]);exact hN (by have h:=oy i hS;rw[hE,hT]at h;exact W (T.aw e) h)
   ·have B_:=oy i hS;have B9:=oy j hM;have wT:V (vO G) (γ i)=V (vO G) (G.J (γ j)):=(by rw[hE]);have hr:Πm:bN k,m.1≠0->(m.1<=a->∃h,γ m=T.ar ((T.nS^[m.1-1]) v0) h)/\ (¬m.1<=a->∃h,γ m=G.J (T.ar ((T.nS^[1+a+b-m.1-1]) u0) h)):=(by
       intro m hG;constructor
       ·intro hR;refine⟨T.c v0 (by omega),?_⟩;change L[m.1]'m.2=_;have hU:L[m.1]'m.2=(pv++pu)[m.1-1]'(by simp[pv,pu];omega):=hh m.1 m.2 hG;rw[hU,Kk (by simp[pv];omega)];simp only[pv,Kg,iw,bN.val_cast]
       ·intro hR;refine⟨T.c u0 (by omega),?_⟩;change L[m.1]'m.2=_;have hU:L[m.1]'m.2=(pv++pu)[m.1-1]'(by simp[pv,pu];omega):=hh m.1 m.2 hG;rw[hU,z (by simp[pv];omega)];have hf:O pv=a:=(by simp[pv]);simp only[hf];rw[hl _ (by omega)];congr 3;omega)
    by_cases hV:i.1<=a<;>by_cases hQ:j.1<=a
    ·obtain⟨_,hJ⟩:=(hr i hS).1 hV;obtain⟨_,hL⟩:=(hr j hM).1 hQ;rw[hJ,hL]at hE;exact T.n hE
    ·obtain⟨_,hJ⟩:=(hr i hS).1 hV;obtain⟨_,hL⟩:=(hr j hM).2 hQ;rw[hJ,hL,G.Q]at hE;have hv:=T.t hE;exact hn (i.1-1) (by omega) (R (T.af u0 _) ⟨1+a+b-j.1-1,by omega,hv.symm⟩)
    ·obtain⟨_,hJ⟩:=(hr i hS).2 hV;obtain⟨_,hL⟩:=(hr j hM).1 hQ;rw[hJ,hL]at hE;have hv:=T.t (nw G.J hE);exact hn (j.1-1) (by omega) (R (T.af u0 _) ⟨1+a+b-i.1-1,by omega,hv⟩)
    ·obtain⟨_,hJ⟩:=(hr i hS).2 hV;obtain⟨_,hL⟩:=(hr j hM).2 hQ;rw[hJ,hL,G.Q]at hE;exact T.n hE.symm
 ·intro i;exact Zh (by
     change V (vO G) (γ i)=V (vO G) (G.J (γ ⟨(i.1+k-1)%k,ZP _ (by omega)⟩));rw[hd i,hc ⟨(i.1+k-1)%k,ZP _ (by omega)⟩];have ν:(⟨(i.1+k-1)%k,ZP _ (by omega)⟩:bN k).1=if i.1=0 then k-1 else i.1-1:=(by
        dsimp only;by_cases h0:i.1=0
        ·rw[h0,if_pos rfl,kn,Z4 (by omega:k-1<k)]
        ·rw[b3 h0,show i.1+k-1=k+(i.1-1) by omega,g9,Z4 (by omega)])
     by_cases h0:i.1=0
     ·have hR:(0+k-1)%k=a+b:=(by have:(0+k-1)%k=k-1:=(by rw[kn,Z4 (by omega:k-1<k)]);omega);simp only[h0,ite_true,hR];by_cases hW:a+b=0
      ·omega
      ·rw[b3 hW];by_cases hH:b=0
       ·have:a+b<=a:=(by omega);rw[if_pos this];rw[hH]at ht;simpa[w,hH]using ht
       ·have:¬(a+b<=a):=(by omega);rw[b3 this];simp[show 1+a+b-(a+b)-1=0 by omega]
     ·have hR:(i.1+k-1)%k=i.1-1:=(by rw[show i.1+k-1=k+(i.1-1) by omega,g9,Z4 (by omega)]);simp only[h0,ite_false,hR];by_cases hV:i.1=1
      ·simp only[hV,lc,ite_true];by_cases hO:a=0
       ·rw[b3 (by omega)];simp[ht,w,hO]
       ·rw[if_pos (by omega)];simp
      ·rw[b3 (by omega:¬i.1-1=0)];by_cases hX:i.1<=a
       ·rw[if_pos hX,if_pos (by omega:i.1-1<=a)]
       ·rw[b3 hX];by_cases hD:i.1=a+1
        ·rw[hD];by_cases hO:a=0
         ·omega
         ·rw[if_pos (by omega)];simp[show 1+a+b-(a+1)=b by omega,ht,w]
        ·rw[b3 (by omega:¬i.1-1<=a)];have hg:1+a+b-i.1=1+a+b-(i.1-1)-1:=(by omega);rw[hg])
 ·intro i;rw[hd i];split_ifs with h0 h1
  ·exact a8 (R (T.af u0 u0) ⟨0,by omega,rfl⟩)
  ·exact a5 (R (T.af v0 _) ⟨i.1-1,by omega,rfl⟩)
  ·exact a8 (R (T.af u0 _) ⟨1+a+b-i.1,by omega,rfl⟩)
end Aa
inductive y {G:Ad}(T:Aa G):nR G.I->nR G.I->Prop
 | aM (d:G.D):¬T.ai d->y T (V G.I d) (V G.I (G.J d))
lemma y.c {G:Ad}{T:Aa G}{p q:nR G.I}
(h:c0 (y T) p q):c0 (y T) q p:=by
 induction h with
  |refl=>exact Z9
  |tail _ oW ih=>rcases oW with ⟨d,hd⟩;have ha:¬T.ai (G.J d):=(by rwa[T.aw]);have hs:=y.aM (G.J d) ha;rw[G.Q]at hs;exact c0.trans (Zb hs) ih
theorem fJ (G:Ad)(T:Aa G)
(Y:nC G.J G.I=1):ΠC5 DE:nR G.I,c0 (y T) C5 DE:=by
 classical
 let hA:Ad:={D:=G.D,J:=G.J,I:=vO G,Q:=G.Q,ab:=G.ab}
 have hZ:Π(n:ce) (H:Ad) (us:H.D->G.D),X H.I<=n->(Πx,us (H.J x)=G.J (us x))->nC H.J H.I=1->(Πx,V G.I (us ((H.J.trans H.I) x))=V G.I (us x))->(Πf:nR G.I,∃x:H.D,V G.I (us x)=f)->
  Π(r0:nR H.I) (ah:nR H.I->ce)
   (DH:Πv:nR H.I,v≠r0->H.D),ah r0=0->(Πv hv,V H.I (DH v hv)=v)->(Πv hv,ah (V H.I (H.J (DH v hv)))+1=ah v)->(Πx:H.D,T.ai (us x)->∃v hv,x=DH v hv\/H.J x=DH v hv)->ΠC5 DE:nR G.I,c0 (y T) C5 DE:=by
  intro n;induction n using ik with
  |h n ih=>
   intro H us z8 hg hC hl hm r0 ah DH hT og h7 ha C5 DE
   by_cases oz:X H.I<=1
   ·
    obtain⟨wo,rfl⟩:=hm C5;obtain⟨nB,rfl⟩:=hm DE
    have E:(cS H.J H.I).r wo nB:=Zh (W e3 hC.le (mC H.J H.I wo) (mC H.J H.I nB))
    have sz:Πx:H.D,¬T.ai (us x):=λx hx=>by obtain ⟨v,hv,_⟩:=ha x hx;exact hv (W e3 oz v r0)
    have hj:Πx:H.D,V G.I (us (H.I x))=V G.I (us (H.J x)):=λx=>by
     have:=hl (H.J x)
     rwa[show (H.J.trans H.I) (H.J x)=H.I x by
      change H.I (H.J (H.J x))=_;rw[H.Q]]at this
    have hI:Πa b:H.D,(cS H.J H.I).r a b->c0 (y T) (V G.I (us a)) (V G.I (us b)):=by
     intro a b sc;induction sc with
     |rel u v oF=>
      rcases oF with rfl|rfl
      ·rw[hg];exact Zb (y.aM (us u) (sz u))
      ·rw[hj u,hg];exact Zb (y.aM (us u) (sz u))
     |refl _=>exact Z9
     |symm _ _ _ sr=>exact y.c sr
     |trans _ _ _ _ _ ih1 ih2=>exact E8 ih1 ih2
    exact hI wo nB E
   ·
    let hi:ac (nR H.I):=b4.erase r0
    have ho:hi.Nonempty:=by
     have Dt:1< a6 (nR H.I):=by unfold X at oz;omega
     have:=f6 (b6 r0)
     exact W io (by rw[this,c6];omega)
    obtain⟨v,hp,hs⟩:=ac.exists_max_image hi ah ho;have hF:v≠r0:=(W b9 hp).1;let d:=DH v hF;let p:=V H.I (H.J d);have DB:ah p+1=ah v:=h7 v hF
    have hN:¬(d2 H.I) d (H.J d):=λD2=>by
     have ov:V H.I d=V H.I (H.J d):=Zg D2;have:ah (V H.I d)=ah (V H.I (H.J d)):=Zz ah ov
     have:ah v=ah p:=by rwa[og v hF]at this
     omega
    by_cases hB:H.I d=d/\H.I (H.J d)=H.J d
    ·
     have h8:Πa b:H.D,(cS H.J H.I).r a b->((a=d\/a=H.J d)↔(b=d\/b=H.J d)):=λa b sc=>by
      induction sc with
      |rel u w AB=>
       rcases AB with rfl|rfl
       ·constructor
        ·rintro(h|h)
         ·exact a5 (by rw[h])
         ·exact a8 (by rw[h,H.Q])
        ·rintro(h|h)
         ·exact a5 (by rw[<-H.Q u,h])
         ·exact a8 (nw H.J h)
       ·constructor
        ·rintro(rfl|rfl);exact a8 hB.1;exact a5 hB.2
        ·rintro(hw|hw)
         ·left;exact nw H.I (hw.trans hB.1.symm)
         ·right;exact nw H.I (hw.trans hB.2.symm)
      |refl _=>rfl|symm _ _ _ sr=>exact sr.symm|trans _ _ _ _ _ ih1 ih2=>exact E8 ih1 ih2
     have hP:Πx:H.D,x=d\/x=H.J d:=λx=>W (h8 d x (Zh (W e3 hC.le (mC _ _ d) (mC _ _ x)))) (a8 rfl)
     have hH:V G.I (us d)=V G.I (us (H.J d)):=by
      have:=hl (H.J d)
      rwa[show (H.J.trans H.I) (H.J d)=d by
       change H.I (H.J (H.J d))=d;rw[H.Q,hB.1]]at this
     obtain⟨wo,rfl⟩:=hm C5;obtain⟨nB,rfl⟩:=hm DE
     have:V G.I (us wo)=V G.I (us nB):=by
      rcases hP wo with rfl|rfl<;>rcases hP nB with rfl|rfl
      ·rfl
      ·exact hH
      ·exact hH.symm
      ·rfl
     rw[show V G.I (us wo)=V G.I (us nB) from this]
    ·obtain⟨h4,hQ,_,_,μ,hK,hb⟩:=fx H.J H.I H.Q H.ab hN hB
     let hX:=H.J.trans H.I;let v1:=swap d (hX d)*hX;let v2:=swap (H.J d) (v1 (H.J d))*v1;let hU:=rR H.J H.Q d;let hG:=rF v2 h4 hQ;let hE:=hU.trans hG;let H':Ad:={D:=DP H.J d,J:=hU,I:=hE,Q:=q8 H.J H.Q d,ab:=Qe H.J H.Q H.ab d}
     let h6:H'.D->G.D:=λx=>us x.1;have hc:hU.trans hE=hG:=by ext z;simp[hE,hU,Zu,q8]
     have hd:Πx:H'.D,V G.I (h6 ((hU.trans hE) x))=V G.I (h6 x):=by
      have h5:Πx:H.D,V G.I (us (v1 x))=V G.I (us x):=λx=>by
       change V G.I (us (swap d (hX d) (hX x)))=_
       by_cases h1:hX x=d
       ·rw[h1,M,hl d,<-h1,hl x]
       ·by_cases h2:hX x=hX d
        ·rw[h2,Zs,<-hl d,<-h2,hl x]
        ·rw[Zq h1 h2,hl x]
      intro x;rw[hc];change V G.I (us (swap (H.J d) (v1 (H.J d)) (v1 x.1)))=_
      by_cases h1:v1 x.1=H.J d
      ·rw[h1,M,h5 (H.J d),<-h1,h5 x.1]
      ·by_cases h2:v1 x.1=v1 (H.J d)
       ·rw[h2,Zs,<-h5 (H.J d),<-h2,h5 x.1]
       ·rw[Zq h1 h2,h5 x.1]
     have hf:Πf:nR G.I,∃x:H'.D,V G.I (h6 x)=f:=λf=>by
      obtain⟨x,hx⟩:=hm f
      by_cases h1:x=d
      ·subst h1
       by_cases n2:H.I (H.J d)=H.J d
       ·have ζ:H.I d≠d:=λh=>hB ⟨h,n2⟩
        have hW:H.I d≠H.J d:=λh=>hN ⟨1,by simpa using h⟩;refine⟨⟨H.I d,ζ,hW⟩,?_⟩
        have Μ:V G.I (us (H.J d))=V G.I (us d):=by
         have:=hl d;change V G.I (us (H.I (H.J d)))=_ at this;rwa[n2]at this
        have Χ:V G.I (us (H.I d))=V G.I (us (H.J d)):=by
         have:=hl (H.J d)
         rwa[show (H.J.trans H.I) (H.J d)=H.I d by
          change H.I (H.J (H.J d))=_;rw[H.Q]]at this
        exact E8 Χ (E8 Μ hx)
       ·have hV:H.I (H.J d)≠d:=λh=>hN (Zl ⟨1,by simpa using h⟩);refine⟨⟨H.I (H.J d),hV,n2⟩,E8 (hl d) hx⟩
      ·by_cases h2:x=H.J d
       ·subst h2
        by_cases ζ:H.I d=d
        ·have n2:H.I (H.J d)≠H.J d:=λh=>hB ⟨ζ,h⟩
         have hV:H.I (H.J d)≠d:=λh=>hN (Zl ⟨1,by simpa using h⟩);refine⟨⟨H.I (H.J d),hV,n2⟩,?_⟩
         have Χ:V G.I (us d)=V G.I (us (H.J d)):=by
          have:=hl (H.J d)
          rwa[show (H.J.trans H.I) (H.J d)=d by
           change H.I (H.J (H.J d))=d;rw[H.Q,ζ]]at this
         exact E8 (hl d) (E8 Χ hx)
        ·have hW:H.I d≠H.J d:=λh=>hN ⟨1,by simpa using h⟩
         refine⟨⟨H.I d,ζ,hW⟩,?_⟩
         have Χ:V G.I (us (H.I d))=V G.I (us (H.J d)):=by
          have:=hl (H.J d)
          rwa[show (H.J.trans H.I) (H.J d)=H.I d by
           change H.I (H.J (H.J d))=_;rw[H.Q]]at this
         exact E8 Χ hx
       ·exact⟨⟨x,h1,h2⟩,hx⟩
     have Λ:nC hU hE=1:=by
      have y6:X hE+1=X H.I:=by rw[show hE=hU.trans hG from rfl];exact μ
      have nZ:0<nC hU hE:= R d8 (by obtain ⟨x,_⟩:=hf C5;exact⟨mC _ _ x⟩);have yf:nC hU hE<=1:=hK.trans hC.le;omega
     let φ:nR hE->nR H.I:=
      c3 (λx=>if V H.I x.1=v then p else V H.I x.1) λa b sc=>by
       have Ρ:Πz:H'.D,(if V H.I (hE z).1=v then p else V H.I (hE z).1)=(if V H.I z.1=v then p else V H.I z.1):=λz=>by
        have h9:(hE z).1=_:=hb z;have hH:V H.I (H.I z.1)=V H.I z.1:=Zg (Zl ⟨1,by simp⟩);have χ:V H.I d=v:=og v hF;have CR:V H.I (H.J d)=p:=rfl;rw[h9]
        have hq:p≠v:=λhe=>by have:=Zz ah he;omega
        by_cases h1:H.I z.1=d
        ·rw[if_pos h1]
         have hz:V H.I z.1=v:=by rw[<-hH,h1,χ]
         by_cases n2:H.I (H.J d)=H.J d
         ·rw[if_pos n2]
          have hJ:V H.I (H.I d)=v:= E8 (Zg (Zl ⟨(1:fV),by simp⟩)) χ;rw[if_pos hJ,if_pos hz]
         ·rw[b3 n2]
          have ob:V H.I (H.I (H.J d))=p:=Zg (Zl ⟨(1:fV),by simp⟩);rw[b3 (by rw[ob];exact hq),if_pos hz,ob]
        ·rw[b3 h1]
         by_cases h2:H.I z.1=H.J d
         ·rw[if_pos h2]
          have hz:V H.I z.1=p:=by rw[<-hH,h2,CR]
          by_cases ζ:H.I d=d
          ·rw[if_pos ζ]
           have ob:V H.I (H.I (H.J d))=p:=Zg (Zl ⟨(1:fV),by simp⟩);rw[b3 (by rw[ob];exact hq),b3 (by rw[hz];exact hq),ob,hz]
          ·rw[b3 ζ]
           have hJ:V H.I (H.I d)=v:= E8 (Zg (Zl ⟨(1:fV),by simp⟩)) χ;rw[if_pos hJ,b3 (by rw[hz];exact hq),hz]
         ·rw[b3 h2,hH]
       obtain⟨k,hk⟩:=aV hE sc
       have CF:Πm:ce,(if V H.I ((hE^m) a).1=v then p else V H.I ((hE^m) a).1)=(if V H.I a.1=v then p else V H.I a.1):=λm=>by
        induction m with
        |zero=>rfl
        |succ m sr=>rw[ZU,Zo,Ρ,sr]
       rw[<-hk,CF]
     have o0:Πq':nR hE,φ q'≠v:=λq'=>
      b_ q' λx=>by
       dsimp only[φ,i5]
       split_ifs with h
       ·exact λhe=>by have:=Zz ah he;omega
       ·exact h
     have ox:Πu:nR H.I,u≠v->∃q':nR hE,φ q'=u:=λu hu=>by
      obtain⟨x,hx⟩:=Zj u
      by_cases o6:x=d
      ·exact absurd (by change V H.I x=u at hx;rw[<-hx,o6,og v hF]) hu
      ·by_cases re:x=H.J d
       ·have oC:u=p:=by change V H.I x=u at hx;rw[<-hx,re]
        subst oC
        by_cases n2:H.I (H.J d)=H.J d
        ·have ζ:H.I d≠d:=λh=>hB ⟨h,n2⟩
         have hW:H.I d≠H.J d:=λh=>hN ⟨(1:fV),by simpa using h⟩;refine⟨V hE ⟨H.I d,ζ,hW⟩,?_⟩
         change(if V H.I (H.I d)=v then p else V H.I (H.I d))=p;have hD:V H.I (H.I d)=v:= E8 (Zg (Zl ⟨(1:fV),by simp;rfl⟩)) (og v hF);rw[if_pos hD]
        ·have hV:H.I (H.J d)≠d:=λh=>hN (Zl ⟨(1:fV),by simpa using h⟩)
         refine⟨V hE ⟨H.I (H.J d),hV,n2⟩,?_⟩
         change(if V H.I (H.I (H.J d))=v then p else V H.I (H.I (H.J d)))=p;have hL:V H.I (H.I (H.J d))=p:=Zg (Zl ⟨(1:fV),by simp⟩)
         have hq:p≠v:=λhe=>by have:=Zz ah he;omega
         rw[b3 (by rw[hL];exact hq),hL]
       ·refine⟨V hE ⟨x,o6,re⟩,?_⟩;change(if V H.I x=v then p else V H.I x)=u;rw[show V H.I x=u from hx,b3 hu]
     have oT:e4 φ:=by
      have hP:ac.image φ b4=b4.erase v:=by ext u;simp only[d0,b6,gV,b9,lC];exact⟨λ⟨q',sl⟩=>sl▸o0 q',ox u⟩
      have hh:N (b4.image φ)=N (b4:ac (nR hE)):=by
       rw[hP,f6 (b6 v),c6,c6];have:X hE+1=X H.I:=μ;change X H.I-1=X hE;omega
      exact(W ac.card_image_iff hh)|>λh=>λa b sc=>h (b6 a) (b6 b) sc
     obtain⟨xh,h3⟩:=ox r0 (gz hF);let hn:nR hE->ce:=λq'=>ah (φ q')
     let hR:Πq':nR hE,q'≠xh->H'.D:=λq' sl=>
      let u:=φ q';have hS:u≠r0:=λhe=>sl (oT (he.trans h3.symm));let x:=DH u hS
      have o6:x≠d:=λhe=>o0 q' (by
       have hM:u=v:=by have h1:=og u hS;change V H.I x=u at h1;rw[<-h1,he,og v hF]
       exact hM)
      have re:x≠H.J d:=λhe=>by
       have oC:u=p:=(by have h1:=og u hS;change V H.I x=u at h1;rw[<-h1,he]);have h0:ah (V H.I (H.J x))+1=ah u:=h7 u hS;have hy:V H.I (H.J x)=v:=(by rw[he,H.Q,og v hF]);rw[hy,oC]at h0;omega
      ⟨x,o6,re⟩
     have hr:X hE<n:=by
      have:X hE+1=X H.I:=μ;omega
     exact ih (X hE) hr H' h6 c7 (λx=>hg x.1) Λ
      hd hf xh hn hR
      (by simp[hn,h3,hT])
      (λq' sl=>by
       apply oT
       change(if V H.I (DH (φ q') _)=v then p else V H.I (DH (φ q') _))=φ q'
       rw[og,b3 (o0 q')])
      (λq' sl=>by
       change ah (if V H.I (H.J (DH (φ q') _))=v then p else V H.I (H.J (DH (φ q') _)))+1=ah (φ q')
       have ht:V H.I (H.J (DH (φ q') _))≠v:=λhe=>by
        have:=h7 (φ q') (λh=>sl (oT (h.trans h3.symm)));rw[he]at this;have yd:=hs (φ q') (R b9 ⟨λh=>sl (oT (h.trans h3.symm)),b6 _⟩);omega
       rw[b3 ht];exact h7 (φ q') _)
      (λx hx=>by
       obtain⟨u,hS,hO⟩:=ha x.1 hx
       have oF:u≠v:=λhe=>by
        subst he
        rcases hO with h1|h2
        ·exact x.2.1 h1
        ·exact x.2.2 (by rw[<-H.Q x.1,h2])
       obtain⟨q',sl⟩:=ox u oF;have hY:q'≠xh:=λhe=>hS (by rw[<-sl,he,h3]);refine⟨q',hY,?_⟩
       rcases hO with h1|h2
       ·left;apply Zx;show x.1=DH (φ q') _;subst sl;exact h1
       ·right;apply Zx;show H.J x.1=DH (φ q') _;subst sl;exact h2)
      C5 DE
 exact hZ (X (vO G)) hA id c7 (λ_=>rfl)
  (by rw[L G.J G.I G.Q]at Y;exact Y)
  (λx=>by
   change V G.I (G.I (G.J (G.J x)))=V G.I x
   rw[G.Q];exact Zg (Zl ⟨1,by simp⟩))
  (λf=>b_ f λx=>⟨x,rfl⟩)
  T.o T.ah T.ar T.j T.ay T.i
  (λx hx=>by
   rcases hx with ⟨v,hv,rfl⟩| ⟨v,hv,h⟩
   ·exact⟨v,hv,a8 rfl⟩
   ·exact⟨v,hv,a5 h⟩)
lemma QO {V E:Type*}[ad V][ad E][cc V][cc E]
(Dd Dp:E->V)
(o_:E->E)(_hrev_invol:Πe,o_ (o_ e)=e)
(hl:Πe,Dd (o_ e)=Dp e)
(ht:Πv:V,N (b4.filter λe:E=>Dd e=v)<=3)
(tr:E->ac V)
(hg:Πe,Dp e∈tr e/\Dd e∉tr e)
(hf:Πe,tr (o_ e)=(tr e)ᶜ)
(he:Πr1 ol:E,ol≠r1->ol≠o_ r1->Dd ol=Dp r1->tr ol⊆tr r1\{Dp r1})
(hb:Πe:E,Πx∈tr e,x=Dp e\/∃e':E,Dd e'=Dp e/\e'≠o_ e/\x∈tr e')
(rc:dl E)
(w:V->ce)(hD:Πv:V,w v<=1)
(nQ:ce)(hN:∑v:V,w v=nQ):∃e:E,3*(∑v∈tr e,w v)<=2*nQ+2/\3*(∑v∈(tr e)ᶜ,w v)<=2*nQ+2:=by
 by_contra hA;push fg at hA;let hy:ac E:=b4.filter λe:E=>2*nQ+2<3*(∑v∈tr e,w v);have hi:Πe:E,(∑v∈tr e,w v)+(∑v∈(tr e)ᶜ,w v)=nQ:=λe=>(by rw[ac.sum_add_sum_compl,hN]);have hj:hy.Nonempty:=(by
    let e0:E:=lN E;by_cases h1:2*nQ+2<3*(∑v∈tr e0,w v)
    ·exact⟨e0,R a7 ⟨b6 _,h1⟩⟩
    ·have h2:=hA e0 (by omega);refine⟨o_ e0,R a7 ⟨b6 _,?_⟩⟩;rw[hf];exact h2)
 obtain⟨e,hq,hr⟩:=ac.exists_min_image hy (λx=> N (tr x)) hj;have wv:2*nQ+2<3*(∑v∈tr e,w v):=(W a7 hq).2;let v:=Dp e;let hC:ac E:= b4.filter λe':E=>Dd e'=v/\e'≠o_ e;have hk:N hC<=2:=(by have hm:o_ e∈ b4.filter λe':E=>Dd e'=v:= R a7 ⟨b6 _,hl e⟩;have hz:hC⊆(b4.filter λe':E=>Dd e'=v).erase (o_ e):=λx hx=>(by have ⟨hs,hn⟩:=(W a7 hx).2;exact R b9 ⟨hn,R a7 ⟨b6 _,hs⟩⟩);have hF:= c8 hz;rw[f6 hm]at hF;have:=ht v;omega);have hc:Πe'∈hC,3*(∑u∈tr e',w u)+3<=nQ:=λe' hE=>(by have ⟨tl,ud⟩:=(W a7 hE).2;have hw:e'≠e:=λh=>(by have h1:Dd e'=Dd e:=(by rw[h]);exact(hg e).2 (by rw[<-h1];rw[tl];exact(hg e).1));have hu:=he e e' hw ud tl;have wm:N (tr e')< N (tr e):=(by have hF:= c8 hu;rw[show tr e\{Dp e}=(tr e).erase (Dp e) from by ext z;simp[and_comm],f6 (hg e).1]at hF;have nZ:0< N (tr e):= R io ⟨v,(hg e).1⟩;omega);have uy:¬(2*nQ+2<3*(∑u∈tr e',w u)):=λhh=>(by have:=hr e' (R a7 ⟨b6 _,hh⟩);omega);have tD:=hA e' (by omega);have rT:=hi e';omega);have hB:tr e⊆insert v (hC.biUnion tr):=λx hx=>(by
    rcases hb e x hx with rfl| ⟨e',xi,ry,Dr⟩
    ·exact ac.mem_insert_self _ _
    ·exact ac.mem_insert_of_mem (R gM ⟨e',R a7 ⟨b6 _,xi,ry⟩,Dr⟩))
 have hp:∑u∈tr e,w u<=w v+∑e'∈hC,∑u∈tr e',w u:=(by
    calc∑u∈tr e,w u
     <=∑u∈insert v (hC.biUnion tr),w u:=ac.sum_le_sum_of_subset_of_nonneg hB (λ_ _ _=>ce.zero_le _)
     _<=w v+∑u∈hC.biUnion tr,w u:=(by
       by_cases hv:v∈hC.biUnion tr
       ·rw[ac.insert_eq_of_mem hv];omega
       ·rw[ac.sum_insert hv])
     _<=w v+∑e'∈hC,∑u∈tr e',w u:=jC (by
       clear hB hc hk;induction hC using ac.induction_on with
        |empty=>simp
        |insert a s ha Ao=>
         rw[ac.biUnion_insert,ac.sum_insert ha]
         calc∑u∈tr a∪s.biUnion tr,w u
          <=∑u∈tr a,w u+∑u∈s.biUnion tr,w u:=(by have h:=ac.sum_union_inter (s₁:=tr a) (s₂:=s.biUnion tr) (f:=w);omega)
          _<=∑u∈tr a,w u+∑e'∈s,∑u∈tr e',w u:=jC Ao _) _)
 have y9:3*∑e'∈hC,∑u∈tr e',w u<=2*(nQ-3):=(by have hd:∑e'∈hC,(3*∑u∈tr e',w u)<=∑_e'∈hC,(nQ-3):=e6 λe' hE=>(by have:=hc e' hE;omega);rw[<-lw,gG,jl]at hd;exact E8 hd (kJ (nQ-3) hk));have yZ:3<=nQ:=(by
    by_cases ho:hC.Nonempty
    ·obtain⟨e',hE⟩:=ho;have:=hc e' hE;omega
    ·have:hC=∅:=W ac.not_nonempty_iff_eq_empty ho;rw[this]at hp;simp at hp;have:=hD v;have:=hi e;omega)
 have:=hD v;omega
namespace P
variable {T:ac F} {L:ce}
lemma o (M:P T L){d:M.D}(hd:d2 M.I d M.H)
(hq:M.I d=M.J d)(hi:M.I (M.J d)≠d):∃M':P T L,a6 M'.D+2=a6 M.D/\M'.nO=M.nO/\M'.ao+2=M.ao/\(∃g:F,M'.an=g*M.an*K g)/\∃(us:M'.D->M.D),e4 us/\(Πx:M'.D,M'.t x=M.t (us x))/\(Πx y:M'.D,M'.J x=y->M.J (us x)=us y)/\(Πx:M'.D,d2 M'.I x M'.H↔d2 M.I (us x) M.H)/\(Πx:M'.D,¬(d2 M'.I) x M'.H->(fL M'.I x).map us=fL M.I (us x))/\(Πx:M'.D,us x≠d/\us x≠M.J d)/\(Πx:M.D,x≠d->x≠M.J d->∃y:M'.D,us y=x):=by
 classical
 have h:=fD M.J M.I M.Q M.ab hq hi;let hz:=M.J.trans M.I;let v1:=swap d (hz d)*hz;obtain⟨hJ,hv,hp,hV,hF,hC,hm⟩:=h;let hB:=rR M.J M.Q d;let hs:=rF v1 hJ hv;let ht:=hB.trans hs;have hA:=QR M.J M.I M.Q M.ab hq hi ht hm;obtain⟨hw,hD,hk,hh,hb⟩:=hA;let hG:DP M.J d:=⟨nK (nH (fL M.I (M.J d)).tail) hw,hD _ (ZH hw)⟩;have we:d2 M.I hG.1 M.H:=(by have h1:d2 M.I (M.J d) d:=Zl ⟨1,by simpa using hq⟩;have h2:d2 M.I (M.J d) hG.1:=W (aq M.I (M.J d) hG.1) (by rw[hh];exact Kf _ (gR _ (ZH hw)));exact(h2.symm.trans h1).trans hd);have ha:Πx:DP M.J d,d2 ht x hG↔d2 M.I x.1 M.H:=(by
    intro x;constructor
    ·intro hx;have hK:x∈fL ht hG:=R (aq ht hG x) hx.symm;have:x.1∈(fL ht hG).map b7:=Ke hK;rw[hk]at this;have hn:d2 M.I (M.J d) x.1:=W (aq M.I (M.J d) x.1) (by rw[hh];exact Kf _ (gR _ this));have h1:d2 M.I (M.J d) d:=Zl ⟨1,by simpa using hq⟩;exact(hn.symm.trans h1).trans hd
    ·intro hx;by_contra hO;have hP:¬(d2 M.I) x.1 d:=λh=>hO (by
        have hK:x.1∈fL M.I (M.J d):=R (aq M.I (M.J d) x.1) ((Zl ⟨1,by simpa using hq⟩).trans h.symm);rw[hh]at hK;have ho:x.1∈nH (fL M.I (M.J d)).tail:=(by
           rcases W d_ hK with h1|h2
           ·exact absurd h1 x.2.2
           ·rcases W f3 h2 with h3|h4
            ·exact h3
            ·exact absurd (W jh h4) x.2.1)
        have hf:x∈fL ht hG:=(by rw[<-hk]at ho;obtain⟨y,hy,hN⟩:=d1.mp ho;rwa[Zx hN]at hy);exact(W (aq ht hG x) hf).symm)
     exact hP (hx.trans hd.symm))
 have hc:hB.trans ht=hs:=(by ext z;simp[ht,hB,Zu,q8]);let M':P T L:=
  { D:=DP M.J d
    J:=hB
    I:=ht
    Q:=q8 M.J M.Q d
    ab:=Qe M.J M.Q M.ab d
    t:=λx=>M.t x.1
    C:=λx=>M.C x.1
    H:=hG
    Y:=(by rw[hC];exact M.Y)
    ak:=(by rw[hc];have hg:=M.ak;obtain⟨E,hE⟩:=ds M.J M.Q M.ab;change X M.I+X hz=a6 M.D/2+2 at hg;change a6 (DP M.J d)+2=a6 M.D at hp;change X hs+1=X hz at hV;change X ht=X M.I at hF;omega)
    ax:=λx hx=>(by have hM:¬(d2 M.I) x.1 M.H:=λh=>hx (R (ha x) h);have hP:¬(d2 M.I) x.1 d:=λh=>hM (h.trans hd);have hH:=hb x hP;have hI:fN ht x=fN M.I x.1:=(by have:=Zz O hH;simpa[bd]using this);have hu:fW ht (λz=>M.t z.1) x=fW M.I M.t x.1:=(by unfold fW;rw[<-hH,Ka];rfl);rw[hI,hu];exact M.ax x.1 hM)}
 refine⟨M',hp,?_,?_,?_,b7,lT,λ_=>rfl,λx y h=>by exact Zz b7 h,ha,λx hx=>hb x (λh=>hx (R (ha x) (h.trans hd))),λx=>x.2,λx h1 h2=>⟨⟨x,h1,h2⟩,rfl⟩⟩
 ·have h1:=M'.ag;have h2:=M.ag;change M'.nO+1=X ht at h1;change M.nO+1=X M.I at h2;change X ht=X M.I at hF;omega
 ·have h1:M'.ao=O (nH (fL M.I (M.J d)).tail):=(by unfold ao;have:=Zz O hk;simpa[bd]using this);have h2:M.ao=O (fL M.I (M.J d)):=(by have hL:d2 M.I M.H (M.J d):=hd.symm.trans (⟨1,by simpa using hq⟩:d2 M.I d (M.J d));rw[ao,qA M.I hL,bd]);rw[h1,h2,hh];simp
 ·have hl:d2 M.I M.H (M.J d):=hd.symm.trans ⟨1,by simpa using hq⟩;obtain⟨g,hg⟩:=bq M.I M.t hl;refine⟨a9 [M.t d]*g,?_⟩;have hj:M'.an=a9 ((nH (fL M.I (M.J d)).tail).map M.t):=(by unfold an fW;rw[<-hk,Ka];rfl);have he:fW M.I M.t (M.J d)=K (a9 [M.t d])*a9 ((nH (fL M.I (M.J d)).tail).map M.t)*a9 [M.t d]:=(by
     unfold fW
     conv_lhs=>rw[hh]
     simp only[ZY,ZZ,jo];rw[show M.t (M.J d)::(js M.t (nH (fL M.I (M.J d)).tail)++[M.t d])=[M.t (M.J d)]++js M.t (nH (fL M.I (M.J d)).tail)++[M.t d] by simp];simp only[aE,M.C d,br])
  rw[hj];have h1:a9 [M.t d]*(g*M.an*K g)*K (a9 [M.t d])=a9 [M.t d]*fW M.I M.t (M.J d)*K (a9 [M.t d]):=(by rw[an,hg]);rw[he]at h1;have hr:a9 [M.t d]*(K (a9 [M.t d])*a9 ((nH (fL M.I (M.J d)).tail).map M.t)*a9 [M.t d])*K (a9 [M.t d])=a9 ((nH (fL M.I (M.J d)).tail).map M.t):=(by group);rw[<-hr,<-h1];group
end P
lemma qc {α:Type*}[ad α][cc α]
(σ:a_ α)(h:a6 α<2*X σ):∃x:α,σ x=x:=by
 by_contra ha;push fg at ha;have hb:Πq:nR σ,2<=fN σ q.out:=λq=>(by have nZ:=Qo σ q.out;have ya:fN σ q.out≠1:=λh1=>ha q.out (W (q3 σ q.out) h1);omega);have CL:=qT σ;have CB:2*X σ<=∑q:nR σ,fN σ q.out:=(by
    calc 2*X σ
     =∑_q:nR σ,2:=(by rw[gG,jl,c6,gO];rfl)
     _<=∑q:nR σ,fN σ q.out:=e6 λq _=>hb q)
 omega
namespace P
variable {T:ac F} {L:ce}
lemma i (M:P T L){d:M.D}(hd:d2 M.I d M.H)
(hj:¬(d2 M.I) d (M.J d))
(he:¬(M.I d=d/\M.I (M.J d)=M.J d))(_harea:1<=M.nO):∃M':P T L,a6 M'.D+2=a6 M.D/\M'.nO+1=M.nO/\(∃c:F,M.an=c*(M'.an*K (fW M.I M.t (M.J d)))*K c):=by
 classical
 obtain⟨hz,hs,hi,hV,hF,hn,hb⟩:=fx M.J M.I M.Q M.ab hj he;let hq:=M.J.trans M.I;let v1:=swap d (hq d)*hq;let v2:=swap (M.J d) (v1 (M.J d))*v1;let ht:=rR M.J M.Q d;let hk:=rF v2 hz hs;let hl:=ht.trans hk;have hc:ht.trans hl=hk:=(by ext z;simp[hl,ht,Zu,q8]);have hr:=QG M.J M.I M.Q M.ab hj he hl hb;obtain⟨hp,hu,hh,ha⟩:=hr;let wi:=(fL M.I d).tail;let wl:=(fL M.I (M.J d)).tail;let hv:DP M.J d:=⟨nK (wi++wl) hp,hu _ (ZH hp)⟩;have uu:0<nC ht hl:= R d8 ⟨mC ht hl hv⟩;have hC:nC ht hl=1:=(by have:=M.Y;change nC ht hl<=nC M.J M.I at hn;omega);let M':P T L:=
  { D:=DP M.J d
    J:=ht
    I:=hl
    Q:=q8 M.J M.Q d
    ab:=Qe M.J M.Q M.ab d
    t:=λx=>M.t x.1
    C:=λx=>M.C x.1
    H:=hv
    Y:=hC
    ak:=(by rw[hc];have hg:=M.ak;obtain⟨E,hE⟩:=ds M.J M.Q M.ab;change X M.I+X hq=a6 M.D/2+2 at hg;change a6 (DP M.J d)+2=a6 M.D at hi;change X hk=X hq at hV;change X hl+1=X M.I at hF;omega)
    ax:=λx hx=>(by have hI:¬(d2 M.I) x.1 d:=λh=>hx (by have hm:x.1∈wi:=(by have:=R (aq M.I d x.1) h.symm;rw[QJ M.I d]at this;exact(W d_ this).resolve_left x.2.1);have hA:x.1∈(fL hl hv).map b7:=(by rw[hh];exact gR _ hm);obtain⟨y,hy,hD⟩:=d1.mp hA;have:y=x:=Zx hD;exact(W (aq hl hv x) (this▸hy)).symm);have hJ:¬(d2 M.I) x.1 (M.J d):=λh=>hx (by have hm:x.1∈wl:=(by have:=R (aq M.I (M.J d) x.1) h.symm;rw[QJ M.I (M.J d)]at this;exact(W d_ this).resolve_left x.2.2);have hA:x.1∈(fL hl hv).map b7:=(by rw[hh];exact iP _ hm);obtain⟨y,hy,hD⟩:=d1.mp hA;have:y=x:=Zx hD;exact(W (aq hl hv x) (this▸hy)).symm);have hm:=ha x hI hJ;have hw:fN hl x=fN M.I x.1:=(by have:=Zz O hm;simpa[bd]using this);have ho:fW hl (λz=>M.t z.1) x=fW M.I M.t x.1:=(by unfold fW;rw[<-hm,Ka];rfl);rw[hw,ho];exact M.ax x.1 (λh=>hI (h.trans hd.symm)))}
 refine⟨M',hi,?_,?_⟩
 ·have h1:=M'.ag;have h2:=M.ag;change M'.nO+1=X hl at h1;change M.nO+1=X M.I at h2;change X hl+1=X M.I at hF;omega
 ·obtain⟨g,hg⟩:=bq M.I M.t hd;refine⟨g*a9 [M.t d],?_⟩;have hB:fW M.I M.t d=a9 [M.t d]*a9 (wi.map M.t):=fw M.I M.t d;have hH:fW M.I M.t (M.J d)=K (a9 [M.t d])*a9 (wl.map M.t):=(by have:=fw M.I M.t (M.J d);rwa[M.C d,br]at this);have hG:M'.an=a9 (wi.map M.t)*a9 (wl.map M.t):=(by unfold an fW;have hf:(fL hl hv).map (λx=>M.t x.1)=(wi++wl).map M.t:=(by rw[<-hh,Ka];rfl);rw[hf,ZZ,aE]);rw[an,hg,hB,hG,hH];group
lemma du (M:P T L):∃l:ae F,iF T l/\ nF l=M.an/\ O l=M.nO:=by
 have hA:Πn:ce,ΠM:P T L,M.nO<=n->∃l:ae F,iF T l/\ nF l=M.an/\ O l=M.nO:=(by
    intro n;induction n using ik with
     |h n ih=>
      intro M CB;by_cases h0:M.nO=0
      ·have hl:Πm:ce,ΠM:P T L,a6 M.D<=m->M.nO=0->M.an=1:=(by
          intro m;induction m using ik with
           |h m Ap=>
            intro M rr Ω;have hy:X M.I=1:=(by have:=M.ag;omega);have hV:X (M.J.trans M.I)=a6 M.D/2+1:=(by have:=M.ak;omega);obtain⟨E,hE⟩:=ds M.J M.Q M.ab;obtain⟨x,hx⟩:=qc (M.J.trans M.I) (by omega);let d:=M.J x;have hf:M.I d=M.J d:=(by have:M.I (M.J x)=x:=hx;rwa[M.Q]);have ha:d2 M.I d M.H:=(by exact Zh (W e3 hy.le (V M.I d) (V M.I M.H)));by_cases hq:M.I (M.J d)=d
            ·have hz:fL M.I d=[d,M.J d]:=QH M.I [d,M.J d] (by simp) (by simp[(M.ab d).symm]) (by simp[hf]) (by simp[hq]);obtain⟨g,hg⟩:=bq M.I M.t ha;rw[an,hg,fW,hz];simp only[ZY,jo,M.C d];rw[show [M.t d,iL (M.t d)]=[M.t d]++[iL (M.t d)] from rfl,aE,br];group
            ·obtain⟨M',r5,ht,_,⟨g,hg⟩,_⟩:=M.o ha hf hq;have h1:=Ap (a6 M'.D) (by omega) M' c7 (by omega);rw[h1]at hg
             calc M.an=K g*(g*M.an*K g)*g:=(by group)
              _=K g*1*g:=(by rw[<-hg])
              _=1:=(by group))
       exact⟨[],bJ T,(hl (a6 M.D) M c7 h0).symm,by simp[h0]⟩
      ·have hr:1<=M.nO:=(by omega);obtain⟨d,ha,hh⟩:=M.aH hr;by_cases hi:M.I d=d/\M.I (M.J d)=M.J d
       ·have hm:fL M.I d=[d]:=QH M.I [d] (by simp) (by simp) (by simp) (by simp[hi.1]);have hn:fL M.I (M.J d)=[M.J d]:=QH M.I [M.J d] (by simp) (by simp) (by simp) (by simp[hi.2]);obtain⟨g,hg⟩:=bq M.I M.t ha;have he:iF T [K (fW M.I M.t (M.J d))]:=QN (M.ax (M.J d) hh).2;have hu:fW M.I M.t d=K (fW M.I M.t (M.J d)):=(by unfold fW;rw[hm,hn];simp[M.C d,br]);have hw:M.nO=1:=(by
           have hs:Πa b:M.D,(cS M.J M.I).r a b->((a=d\/a=M.J d)↔(b=d\/b=M.J d)):=λa b yz=>(by
              induction yz with
               |rel u v Φ=>
                rcases Φ with rfl|rfl
                ·constructor
                 ·rintro(h|h)<;>[exact a5 (by rw[h]);exact a8 (by rw[h,M.Q])]
                 ·rintro(h|h)<;>[exact a5 (by have:=Zz M.J h;rwa[M.Q]at this);exact a8 (by have:=Zz M.J h;rwa[M.Q,M.Q]at this)]
                ·constructor
                 ·rintro(h|h)<;>subst h
                  ·exact a8 hi.1
                  ·exact a5 hi.2
                 ·rintro(hv|hv)
                  ·left;exact nw M.I (hv.trans hi.1.symm)
                  ·right;exact nw M.I (hv.trans hi.2.symm)
               |refl _=>rfl|symm _ _ _ ih=>exact ih.symm|trans _ _ _ _ _ ih1 ih2=>exact E8 ih1 ih2)
           have hp:(b4:ac M.D)⊆{d,M.J d}:=λx _=>(by rcases W (hs d x (Zh (W e3 M.Y.le (mC _ _ d) (mC _ _ x)))) (a8 rfl)with rfl|rfl<;>simp);have se:a6 M.D<=2:= E8 (c8 hp) jM;have yF:M.ao=1:=(by rw[ao,qA M.I ha.symm,R (q3 _ _) hi.1]);have CL:=M.e;have ho:0<L:=jD λCz=>(by have:=(M.ax (M.J d) hh).1;rw[R (q3 _ _) hi.2]at this;omega);have h1:L*M.nO<=1:=(by omega);have h2:1<=L*M.nO:=ce.mul_pos ho hr;exact ce.eq_one_of_mul_eq_one_left (gD h1 h2))
        exact⟨[g*K (fW M.I M.t (M.J d))*K g],QP he g,by simp only[lP,an,hg,hu],by simp[hw]⟩
       ·have hd:¬(d2 M.I) d (M.J d):=λh=>hh (h.symm.trans ha);obtain⟨M',_,ht,c,hc⟩:=M.i ha hd hi hr;obtain⟨l',hj,hb,hk⟩:=ih M'.nO (by omega) M' c7;have he:iF T [K (fW M.I M.t (M.J d))]:=QN (M.ax (M.J d) hh).2;refine⟨(l'++[K (fW M.I M.t (M.J d))]).map λx=>c*x*K c,eD (Qi hj he) c,?_,by simp[hk];omega⟩;rw[OMA.R_mo_55737_R1_H1_R1.au,Kq,hb];simpa using hc.symm)
 exact hA M.nO M c7
end P
namespace P
variable {T:ac F} {L:ce}
lemma qG {α:Type*}[ad α][cc α]
(v:a_ α)(a b:α):X (v*swap a b)=X (swap a b*v):=by
 let s:=swap a b;have ha:Πx,s (s x)=x:=λx=>ci.swap_apply_self a b x;have hc:Π(p q:a_ α),(Πx,p (s x)=s (q x))->Π(n:fV) (x:α),(p^n) (s x)=s ((q^n) x):=λp q tw n=>(by
    have hb:Πx,K p (s x)=s (K q x):=λx=>(by apply nw p;simp[tw]);induction n using f0 with
     |zero=>intro x;rfl
     |succ n ih=>intro x;rw[jk];change(p^(n:fV)) (p (s x))=s ((q^(n:fV)) (q x));rw[tw,ih]
     |pred n ih=>intro x;rw[show (-(n:fV)-1)=-(n:fV)+(-1) by ring,e8,e8,zpow_neg_one,zpow_neg_one];change(p^(-(n:fV))) (K p (s x))=s ((q^(-(n:fV))) (K q x));rw[hb,ih])
 have h1:Πx,(s*v) (s x)=s ((v*s) x):=λx=>(by simp[Zo]);have h2:Πx,(v*s) (s x)=s ((s*v) x):=λx=>(by simp[Zo,ha]);let e:nR (v*s)≃nR (s*v):=
  { toFun:=c3 (λx=>V (s*v) (s x)) λx y ⟨k,hk⟩=>Zg ⟨k,by rw[hc _ _ h1,hk]⟩
    invFun:=c3 (λx=>V (v*s) (s x)) λx y ⟨k,hk⟩=>Zg ⟨k,by rw[hc _ _ h2,hk]⟩
    left_inv:=λq=>b_ q λx=>(by simp[V,ha])
    right_inv:=λq=>b_ q λx=>(by simp[V,ha])}
 exact ZC e
lemma q4 {α:Type}[ad α][cc α]
(J I:a_ α)
(n9:Πx,J (J x)=x)(DB:Πx,J x≠x)
(Y:nC J I=1)
(ak:X I+X (J.trans I)=a6 α/2+2)
(d:α)(hv:I d≠J d)(hL:I (J d)≠d)
(zM:3<=fN I d):let f:=I d;let _p:=I.symm d;let _g:=I f;let S:={ x:α//x≠d/\x≠f}
 ∃(yn nL:a_ S) (gS:S),a6 S+2=a6 α/\X nL=X I/\(nC yn nL=1/\X (yn.trans nL)+1=X (J.trans I)\/nC yn nL=2/\X (yn.trans nL)=X (J.trans I)+1)/\(Πx:S,yn (yn x)=x)/\(Πx:S,yn x≠x)/\(Πx:S,(yn x).1=if x.1=J d then J f else if x.1=J f then J d else J x.1)/\fL I d=d::f::(fL nL gS).map b7/\(Πx:S,¬(d2 I) x.1 d->(fL nL x).map b7=fL I x.1)/\(Πx:S,d2 nL x gS↔d2 I x.1 d):=by
 intro f p g S;have hZ:f≠d:=λh=>qQ I d (i:=1) (by omega) (by omega) (by simpa[f]using h);have oC:g≠d:=λh=>qQ I d (i:=2) (by omega) (by omega) (by simpa[ir,g,f]using h);have hS:g≠f:=λh=>hZ (nw I h);have hY:p≠d:=λh=>hZ (by have:=Zz I h;simpa[p,f]using this.symm);have hR:p≠f:=λh=>oC (by have:=Zz I h;simpa[p,g,f]using this.symm);have hN:J d≠d:=DB d;have hI:J d≠f:=hv.symm;have hw:J f≠d:=λh=>hv (by have:=Zz J h;rwa[n9]at this);have hz:J f≠f:=DB f;have hq:J f≠J d:=λh=>hZ (nw J h)
 let rt:S->S:=λx=>
  if h1:x.1=J d then ⟨J f,hw,hz⟩
  else if h2:x.1=J f then ⟨J d,hN,hI⟩
  else ⟨J x.1,λh=>h1 (by have:=Zz J h;rwa[n9]at this),λh=>h2 (by have:=Zz J h;rwa[n9]at this)⟩
 have hg:Πx:S,(rt x).1=if x.1=J d then J f else if x.1=J f then J d else J x.1:=λx=>by
  dsimp only[rt];by_cases h1:x.1=J d
  ·rw[dif_pos h1,if_pos h1]
  ·by_cases h2:x.1=J f
   ·rw[dif_neg h1,dif_pos h2,b3 h1,if_pos h2]
   ·rw[dif_neg h1,dif_neg h2,b3 h1,b3 h2]
 have hd:Πx:S,rt (rt x)=x:=λx=>by
  apply Zx;rw[hg,hg]
  by_cases h1:x.1=J d
  ·rw[if_pos h1,b3 hq,if_pos rfl,h1]
  ·by_cases h2:x.1=J f
   ·rw[b3 h1,if_pos h2,if_pos rfl,h2]
   ·have pK:J x.1≠J d:=λh=>x.2.1 (by rw[<-n9 x.1,h,n9]);have sG:J x.1≠J f:=λh=>x.2.2 (by rw[<-n9 x.1,h,n9]);rw[b3 h1,b3 h2,b3 pK,b3 sG,n9]
 let yn:a_ S:={toFun:=rt,invFun:=rt,left_inv:=hd,right_inv:=hd}
 let Ω:S->S:=λx=>
  if h:x.1=p then ⟨g,oC,hS⟩
  else ⟨I x.1,λh1=>h (by have:=Zz I.symm h1;simpa[p]using this),λh1=>x.2.1 (nw I h1)⟩
 let h7:S->S:=λx=>
  if h:x.1=g then ⟨p,hY,hR⟩
  else ⟨I.symm x.1,λh1=>x.2.2 (by have:=Zz I h1;simpa[f]using this),λh1=>h (by have:=Zz I h1;simpa[g]using this)⟩
 have he:Πx:S,(Ω x).1=if x.1=p then g else I x.1:=λx=>by
  dsimp only[Ω];by_cases h:x.1=p
  ·rw[dif_pos h,if_pos h]
  ·rw[dif_neg h,b3 h]
 have hc:Πx:S,(h7 x).1=if x.1=g then p else I.symm x.1:=λx=>by
  dsimp only[h7];by_cases h:x.1=g
  ·rw[dif_pos h,if_pos h]
  ·rw[dif_neg h,b3 h]
 let nL:a_ S:=
  { toFun:=Ω,invFun:=h7
    left_inv:=λx=>by
     apply Zx;rw[hc,he]
     by_cases h:x.1=p
     ·rw[if_pos h,if_pos rfl,h]
     ·have h2:I x.1≠g:=λh1=>h (by have h':x.1=f:=nw I h1;exact absurd h' x.2.2);rw[b3 h,b3 h2,na]
    right_inv:=λx=>by
     apply Zx;rw[he,hc]
     by_cases h:x.1=g
     ·rw[if_pos h,if_pos rfl,h]
     ·have h2:I.symm x.1≠p:=λh1=>x.2.1 (by have:=Zz I h1;simpa[p]using this);rw[b3 h,b3 h2,Zv]}
 let gS:S:=⟨g,λh1=>qQ I d (i:=2) (by omega) (by omega) (by simpa[ir,g,f]using h1),λh1=>qQ I d (i:=1) (by omega) (by omega) (by simpa using(nw I) h1)⟩;have hk:Πx:S,(yn x).1=if x.1=J d then J f else if x.1=J f then J d else J x.1:=hg;have hf:Πx:S,(nL x).1=if x.1=p then g else I x.1:=he
 have n2:a6 S+2=a6 α:=by
  have h1:a6 S=N (b4.filter λx:α=>x≠d/\x≠f):=(by simp[S,l4]);have h2:b4.filter (λx:α=>x≠d/\x≠f)=(b4.erase d).erase f:=by ext x;simp[and_comm]
  rw[h1,h2,f6 (R b9 ⟨hZ,b6 _⟩),f6 (b6 d),c6]
  have:2<=a6 α:=by
   have:=c8 (jL ({d,f}:ac α));rw[iY hZ.symm]at this;exact this
  omega
 have Ψ:fL I d=d::f::(fL I d).drop 2:=by
  have hU:O (fL I d)=fN I d:=bd I d
  cases h1:fL I d with
  |nil=>simp[h1]at hU;omega
  |cons a l1=>
   have ha:a=d:=by
    have:=QJ I d;rw[h1]at this;exact(kt this).1
   cases l1 with
   |nil=>simp[h1]at hU;omega
   |cons b l2=>
    have hb:b=f:=by
     have pZ:=cx I d;rw[h1]at pZ;have:=(W gZ pZ).1;rwa[ha]at this
    simp[ha,hb]
 set Γ:=(fL I d).drop 2
 have Μ:Γ≠[]:=λh=>by
  have:=Zz O Ψ;rw[bd,h]at this;simp at this;omega
 have oU:Γ.Nodup:=by have rs:=bL I d;rw[Ψ]at rs;exact(W gC (W gC rs).2).2
 have h5:Πx∈Γ,x≠d/\x≠f:=λx hx=>by
  have rs:=bL I d;rw[Ψ]at rs
  exact⟨λh=>(W gC rs).1 (h▸Kf f hx),λh=>(W gC (W gC rs).2).1 (h▸hx)⟩
 have sc:nK Γ Μ=g:=by have pZ:=cx I d;rw[Ψ]at pZ;have CC:=(W gZ pZ).2;have CJ:nK Γ Μ=Γ[0]'(Kj Μ):=ae.head_eq_getElem_zero Μ;rw[CJ];have h0:=(W d4 CC) 0 (by simp[Kj Μ]);simpa using h0
 have hP:nJ Γ Μ=p:=by
  have Dy:=B I d;have rN:nJ (fL I d) (cd I d)=nJ Γ Μ:=(by simp[Ψ,gU (ZF f Γ),gU Μ]);rw[rN,s]at Dy;exact nw I (E8 Dy (Zv I d).symm)
 let re:ae S:=Γ.attach.map λ⟨x,hx⟩=>⟨x,h5 x hx⟩;have hF:re.map b7=Γ:=(by simp[re,Ka,g6]);have hX:re≠[]:=λh=>Μ (by rw[<-hF,h];rfl)
 have χ:re.Nodup:=by
  have:(re.map b7).Nodup:=by rw[hF];exact oU
  exact ka _ this
 have h6:nK re hX=gS:=Zx (by
  have h1:=Zz (λl=>l.head?) hF;rw[ae.head?_map,gQ hX,gQ Μ,co.map_some]at h1
  simpa[gS,sc]using f4 h1)
 have sz:re.IsChain (λa b=>b=nL a):=by
  have pZ:=cx I d;rw[Ψ]at pZ;have oz:Γ.IsChain (λa b=>b=I a):=(W g_ (W g_ pZ).2).2
  refine R d4 λi hi=>?_
  have rr:i+1< O Γ:=by
   have:O re=O Γ:=by simp[re]
   omega
  have CJ:=(W d4 oz) i rr
  have xO:Γ[i]'(by omega)≠p:=λhp=>by
   have BU:i=O Γ-1:=by
    have hJ:Γ[O Γ-1]'(by omega)=Γ[i]'(by omega):=(by rw[<-gH Μ,hP,hp]);exact W (ae.Nodup.getElem_inj_iff oU) hJ|>.symm
   omega
  apply Zx
  have h1:(re[i]' (by omega)).1=Γ[i]'(by omega):=(by simp[re]);have h2:(re[i+1]'hi).1=Γ[i+1]'rr:=(by simp[re]);rw[hf,h1,h2,b3 xO];exact CJ
 have hT:nL (nJ re hX)=nK re hX:=Zx (by
  have h1:(nJ re hX).1=p:=by
   have o7:re.map b7≠[]:=(by rwa[hF]);have C1:nJ (re.map b7) o7=nJ Γ Μ:=(by simp[hF]);have Do:nJ (re.map b7) o7=(nJ re hX).1:=ke o7;exact E8 Do.symm (E8 C1 hP)
  rw[h6];rw[hf]
  rw[if_pos h1])
 have oP:fL nL gS=re:=by
  have:=QH nL re hX χ sz hT;rwa[h6]at this
 have hC:fL I d=d::f::(fL nL gS).map b7:=by rw[oP,hF];exact Ψ
 have hj:Πx:S,d2 nL x gS↔d2 I x.1 d:=λx=>by
  constructor
  ·intro hx
   have hm:x.1∈Γ:=by
    have:=R (aq nL gS x) hx.symm;rw[oP]at this;have:=nk (f:=b7) this;rwa[hF]at this
   exact(W (aq I d x.1) (by rw[Ψ];exact Kf _ (Kf _ hm))).symm
  ·intro hx
   have hm:=R (aq I d x.1) hx.symm;rw[Ψ]at hm;have BJ:x.1∈Γ:=((W d_ hm).resolve_left x.2.1|>d_.mp).resolve_left x.2.2
   have sE:x∈re:=by
    have:x.1∈re.map b7:=by rwa[hF]
    obtain⟨y,hy,D6⟩:=d1.mp this;rwa[Zx D6]at hy
   rw[<-oP]at sE;exact(W (aq nL gS x) sE).symm
 have hs:Πx:S,¬(d2 I) x.1 d->(fL nL x).map b7=fL I x.1:=λx hx=>by
  have C9:Πy∈fL I x.1,y≠d/\y≠f:=λy hy=>by have Dw:=W (aq I x.1 y) hy;refine⟨λh=>hx (h▸Dw),λh=>hx (Dw.trans (h▸Zl ⟨(1:fV),by simp[f]⟩))⟩
  let lS:ae S:=(fL I x.1).attach.map λ⟨y,hy⟩=>⟨y,C9 y hy⟩;have hW:lS.map b7=fL I x.1:=(by simp[lS,Ka,g6]);have CD:lS≠[]:=λh=>cd I x.1 (by rw[<-hW,h];rfl);have sl:lS.Nodup:=ka _ (by rw[hW];exact bL I x.1)
  have CE:nK lS CD=x:=Zx (by
   have h1:=Zz (λl=>l.head?) hW;rw[ae.head?_map,gQ CD,gQ (cd I x.1),co.map_some]at h1
   simpa[s]using f4 h1)
  have oa:Πy∈fL I x.1,y≠p:=λy hy hp=>hx (by
   have Dw:=W (aq I x.1 y) hy
   exact Dw.trans (hp▸⟨(1:fV),by simp[p]⟩))
  have Λ:lS.IsChain (λa b=>b=nL a):=by
   refine R d4 λi hi=>?_
   have rr:i+1< O (fL I x.1):=by
    have:O lS=O (fL I x.1):=by simp[lS]
    omega
   apply Zx
   have h1:(lS[i]'(by omega)).1=(fL I x.1)[i]'(by omega):=(by simp[lS]);have h2:(lS[i+1]'hi).1=(fL I x.1)[i+1]'rr:=(by simp[lS]);rw[hf];rw[h1,h2,b3 (oa _ (iC _))];exact(W d4 (cx I x.1)) i rr
  have og:nL (nJ lS CD)=nK lS CD:=Zx (by
   have rN:(nJ lS CD).1=nJ (fL I x.1) (cd I x.1):=by
    have o7:lS.map b7≠[]:=(by rw[hW];exact cd I x.1);have C1:nJ (lS.map b7) o7=nJ (fL I x.1) (cd I x.1):=(by simp[hW]);have Do:nJ (lS.map b7) o7=(nJ lS CD).1:=ke o7;exact E8 Do.symm C1
   rw[CE];rw[hf]
   rw[rN,b3 (oa _ (ae.getLast_mem _)),B,s])
  have Dx:=QH nL lS CD sl Λ og;rw[CE]at Dx;rw[Dx,hW]
 have DC:X nL=X I:=by
  let e:nR nL≃nR I:=
   { toFun:=c3 (λx:S=>V I x.1) λa b DN=>by
      by_cases ha:d2 I a.1 d
      ·have hb:=W (hj b) (DN.symm.trans (R (hj a) ha));exact Zg (ha.trans hb.symm)
      ·have tf:b∈fL nL a:=R (aq nL a b) DN;have sJ:b.1∈fL I a.1:=(by rw[<-hs a ha];exact Ke tf);exact Zg (W (aq I a.1 b.1) sJ)
     invFun:=c3 (λx:α=>
      if h:x≠d/\x≠f then V nL ⟨x,h⟩ else V nL gS) λa b DN=>by
      by_cases ha:d2 I a d
      ·have hb:d2 I b d:=DN.symm.trans ha
       by_cases ι:a≠d/\a≠f<;>by_cases o5:b≠d/\b≠f
       ·simp only[dif_pos ι,dif_pos o5];exact Zg ((R (hj ⟨a,ι⟩) ha).trans (R (hj ⟨b,o5⟩) hb).symm)
       ·simp only[dif_pos ι,dif_neg o5];exact Zg (R (hj ⟨a,ι⟩) ha)
       ·simp only[dif_neg ι,dif_pos o5];exact Zg (R (hj ⟨b,o5⟩) hb).symm
       ·simp only[dif_neg ι,dif_neg o5]
      ·have ι:a≠d/\a≠f:=⟨λh=>ha (h▸Zm _ _),λh=>ha (h▸Zl ⟨(1:fV),by simp[f]⟩)⟩
       have hb:¬(d2 I) b d:=λh=>ha (DN.trans h);have o5:b≠d/\b≠f:=⟨λh=>hb (h▸Zm _ _),λh=>hb (h▸Zl ⟨(1:fV),by simp[f]⟩)⟩;simp only[dif_pos ι,dif_pos o5];have tf:b∈fL I a:=R (aq I a b) DN;rw[<-hs ⟨a,ι⟩ ha]at tf;obtain⟨y,hy,tQ⟩:=d1.mp tf;have:y=⟨b,o5⟩:=Zx tQ
       exact Zg (W (aq nL ⟨a,ι⟩ ⟨b,o5⟩) (this▸hy))
     left_inv:=λq=>b_ q λx=>by change(if h:x.1≠d/\x.1≠f then V nL ⟨x.1,h⟩ else V nL gS)=V nL x;rw[dif_pos x.2]
     right_inv:=λq=>b_ q λx=>by
      change(c3 (λz:S=>V I z.1) _ (if h:x≠d/\x≠f then V nL ⟨x,h⟩ else V nL gS))=V I x
      by_cases hx:x≠d/\x≠f
      ·rw[dif_pos hx];rfl
      ·rw[dif_neg hx]
       have D5:d2 I x d:=by
        by_cases h1:x=d
        ·subst h1;exact Zm _ _
        ·have h2:x=f:=by by_contra h;exact hx ⟨h1,h⟩
         subst h2;exact Zl ⟨(1:fV),by simp[f]⟩
       have D7:d2 I d g:=⟨(2:fV),by simp[ir,g,f]⟩;exact Zg (D7.symm.trans D5.symm)}
  unfold X;exact ZC e
 let so:=J.trans I;have hQ:so d≠d:=hL;let v1:=swap d (so d)*so;have EK:v1 d=d:=(by simp[v1,Zo,Zs]);have Dv:X v1=X so+1:=T so hQ.symm ⟨1,by simp⟩
 have hr:v1 f≠f:=by
  have tR:so f=I (J f):=rfl
  by_cases h1:so f=d
  ·have:v1 f=so d:=by simp[v1,Zo,h1]
   rw[this];exact λh=>DB d (nw I h)
  ·by_cases h2:so f=so d
   ·have:f=d:=nw so h2
    exact absurd this hZ
   ·have:v1 f=so f:=by simp[v1,Zo,Zq h1 h2]
    rw[this,tR];intro h;exact hw (nw I h)
 let v2:=swap f (v1 f)*v1
 have Ec:v2 d=d:=by
  have uV:d≠f:=hZ.symm
  have ti:d≠v1 f:=λh=>by
   have:=nw v1 (E8 EK h);exact uV this
  simp[v2,Zo,EK,Zq uV ti]
 have rb:v2 f=f:=(by simp[v2,Zo,Zs]);have sH:X v2=X v1+1:=T v1 hr.symm ⟨1,by simp⟩;have CF:so (J d)=f:=(by simp[so,Zu,n9,f]);have ζ:so (J f)=g:=(by simp[so,Zu,n9,g]);have h4:so (J p)=d:=(by simp[so,Zu,n9,p]);have CG:v1 (J p)=so d:=(by simp[v1,Zo,h4]);have Ρ:v1 (J d)=f:=by have hH:f≠so d:=λh=>DB d (nw so (E8 CF h));simp[v1,Zo,CF,Zq hZ hH]
 have CR:v1 (J f)=g:=by
  have DO:g≠d:=oC
  have tT:g≠so d:=λh=>by
   have:J f=d:=nw so (E8 ζ h)
   exact hw this
  simp[v1,Zo,ζ,Zq DO tT]
 have ob:v2 (J d)=v1 f:=by simp[v2,Zo,Ρ]
 have κ:v2 (J f)=g:=by
  have xM:g≠f:=hS
  have oJ:g≠v1 f:=λh=>by
   have:J f=f:=nw v1 (E8 CR h)
   exact hz this
  simp[v2,Zo,CR,Zq xM oJ]
 have rJ:J p≠f->v2 (J p)=so d:=λoO=>by have pO:so d≠f:=λh=>DB d (nw so (h.trans CF.symm)).symm;have h8:so d≠v1 f:=λh=>oO (nw v1 (E8 CG h));simp[v2,Zo,CG,Zq pO h8]
 have ho:∃a b:α,a≠b/\a≠d/\a≠f/\b≠d/\b≠f/\(J p≠f->a=J p/\b=J f)/\
  (let v3:=v2*swap a b
   v3 d=d/\v3 f=f/\Πx:S,(yn.trans nL x).1=v3 x.1):=by
  by_cases oO:J p=f
  ·
   have h9:v1 f=so d:=(by rw[<-oO,CG]);have C8:J f=p:=(by rw[<-oO,n9]);refine⟨J d,J f,hq.symm,hN,hI,hw,hz,λh=>absurd oO h,?_,?_,?_⟩
   ·simp[Zo,Zq hN.symm hw.symm,Ec]
   ·simp[Zo,Zq hI.symm hz.symm,rb]
   ·intro x
    change(nL (yn x)).1=v2 (swap (J d) (J f) x.1);rw[hf]
    by_cases h1:x.1=J d
    ·rw[h1,M,κ];rw[hk,if_pos h1,if_pos C8]
    ·by_cases h2:x.1=J f
     ·rw[h2,Zs,ob,h9];rw[hk,b3 h1,if_pos h2,b3 (by rw[<-C8];exact hq.symm)];rfl
     ·rw[Zq h1 h2];have su:J x.1≠p:=λh=>x.2.2 (nw J (h.trans C8.symm));have zH:J x.1≠d:=λh=>h1 (by have:=Zz J h;rwa[n9]at this);have zG:J x.1≠f:=λh=>h2 (by have:=Zz J h;rwa[n9]at this);rw[hk,b3 h1,b3 h2,b3 su];have hO:so x.1≠d:=λh=>su (by have ht:x.1=J p:=nw so (h.trans h4.symm);rw[ht,n9]);have hA:so x.1≠so d:=λh=>x.2.1 (nw so h);have oG:v1 x.1=so x.1:=(by simp[v1,Zo,Zq hO hA]);have hB:v1 x.1≠f:=λh=>h1 (nw v1 (h.trans Ρ.symm));have hK:v1 x.1≠v1 f:=λh=>x.2.2 (nw v1 h);change I (J x.1)=swap f (v1 f) (v1 x.1);rw[Zq hB hK,oG];rfl
  ·
   have DT:J p≠d:=λh=>hL (by have h':=Zz J h;rw[n9]at h';have DW:=Zz I h';simpa[p]using DW.symm);have h9:v1 f=I (J f):=(by have h1:so f≠d:=λh=>oO (nw so (h.trans h4.symm)).symm;have h2:so f≠so d:=λh=>hZ (nw so h);change swap d (so d) (so f)=I (J f);rw[Zq h1 h2];rfl);have C8:J f≠p:=λh=>oO (by have h':=Zz J h;rw[n9]at h';exact h'.symm);have hl:J p≠J f:=λh=>hR (nw J h);refine⟨J p,J f,hl,DT,oO,hw,hz,λ_=>⟨rfl,rfl⟩,?_,?_,?_⟩
   ·simp[Zo,Zq DT.symm hw.symm,Ec]
   ·simp[Zo,Zq (gz oO) hz.symm,rb]
   ·intro x
    change(nL (yn x)).1=v2 (swap (J p) (J f) x.1);rw[hf]
    by_cases h1:x.1=J d
    ·have p0:J d≠J p:=λh=>hY (nw J h.symm);have CK:J d≠J f:=hq.symm;rw[h1,Zq p0 CK,ob,h9];rw[hk,if_pos h1,b3 C8]
    ·by_cases h2:x.1=J f
     ·rw[h2,Zs,rJ oO];rw[hk,b3 h1,if_pos h2,b3 (λh=>hL (by have:=Zz I h;simpa[p]using this))];rfl
     ·by_cases h3:x.1=J p
      ·rw[h3,M,κ];rw[hk,b3 h1,b3 h2,if_pos (by rw[h3,n9])]
      ·rw[Zq h3 h2];have su:J x.1≠p:=λh=>h3 (by have h':=Zz J h;rw[n9]at h';exact h');rw[hk,b3 h1,b3 h2,b3 su];have hO:so x.1≠d:=λh=>h3 (nw so (h.trans h4.symm));have hA:so x.1≠so d:=λh=>x.2.1 (nw so h);have oG:v1 x.1=so x.1:=(by simp[v1,Zo,Zq hO hA]);have hB:v1 x.1≠f:=λh=>h1 (nw v1 (h.trans Ρ.symm));have hK:v1 x.1≠v1 f:=λh=>x.2.2 (nw v1 h);change I (J x.1)=swap f (v1 f) (v1 x.1);rw[Zq hB hK,oG];rfl
 obtain⟨a,b,DN,B1,B0,BZ,BY,ov,uU,Dl,ο⟩:=ho;let v3:=v2*swap a b
 have hu:X v3=X v2+1\/X v3+1=X v2:=by
  have pD:X v3=X (swap a b*v2):=qG v2 a b;rw[pD]
  by_cases pY:d2 v2 a b
  ·exact a8 (T v2 DN pY)
  ·exact a5 (qv v2 pY)
 have μ:X (yn.trans nL)+2=X v3:=by
  have hG:yn.trans nL=rF v3 uU Dl:=(by ext x;exact ο x);rw[hG];exact qD v3 hZ.symm uU Dl
 let pV:S:=⟨J d,hN,hI⟩;let pC:S:=⟨J f,hw,hz⟩;let pS:S:=⟨p,hY,hR⟩;let q1:=mC yn nL gS;let q2:=mC yn nL pV;have C3:mC yn nL pC=q2:=Zg (Zf _ _ (Zd pV pC (a8 (Zx (by rw[hk];simp[pV,pC])))))
 have ra:mC yn nL pS=q1:=
  Zg (R (hj pS) ⟨(1:fV),by simp[pS,p]⟩|>λh=>by
   obtain⟨n,hn⟩:=aV nL h.symm
   have tg:Πm:ce,(cS yn nL).r gS ((nL^m) gS):=λm=>by
    induction m with
    |zero=>exact gI _
    |succ m ih=>rw[ZU,Zo];exact Ze _ _ _ ih (Zd _ _ (a5 rfl))
   exact Zf _ _ (hn▸tg n))
 have oF:Πx:S,mC yn nL x=q1\/mC yn nL x=q2:=λx=>by
  by_cases CN:q1=q2
  ·left
   have tV:Πy:α,(hy:y≠d/\y≠f)->mC yn nL ⟨y,hy⟩=q1:=by
    intro y hy
    let P:α->Prop:=λz=>if h:z≠d/\z≠f then mC yn nL ⟨z,h⟩=q1 else fZ
    have hV:Πu v:α,(cS J I).r u v->(P u↔P v):=by
     intro u v sI;induction sI with
     |rel a' b' t5=>
      rcases t5 with rfl|rfl
      ·dsimp only[P]
       by_cases Δ:a'≠d/\a'≠f<;>by_cases Β:J a'≠d/\J a'≠f
       ·simp only[dif_pos Δ,dif_pos Β]
        by_cases h1:a'=J d
        ·subst h1;exact absurd (n9 d) (λh=>Β.1 h)
        ·by_cases h2:a'=J f
         ·subst h2;exact absurd (n9 f) (λh=>Β.2 h)
         ·have:mC yn nL ⟨a',Δ⟩=mC yn nL ⟨J a',Β⟩:=Zg (Zd _ _ (a8 (Zx (by rw[hk];simp[h1,h2]))))
          rw[this]
       ·simp only[dif_pos Δ,dif_neg Β,kz]
        by_cases h1:J a'=d
        ·have DQ:a'=J d:=by rw[<-h1,n9]
         have:(⟨a',Δ⟩:S)=pV:=Zx DQ;rw[this];exact CN.symm
        ·have h2:J a'=f:=by by_contra h;exact Β ⟨h1,h⟩
         have DQ:a'=J f:=by rw[<-h2,n9]
         have:(⟨a',Δ⟩:S)=pC:=Zx DQ;rw[this,C3];exact CN.symm
       ·simp only[dif_neg Δ,dif_pos Β,jV]
        by_cases h1:a'=d
        ·have ς:J a'=J d:=by rw[h1]
         have:(⟨J a',Β⟩:S)=pV:=Zx ς;rw[this];exact CN.symm
        ·have h2:a'=f:=by by_contra h;exact Δ ⟨h1,h⟩
         have ς:J a'=J f:=by rw[h2]
         have:(⟨J a',Β⟩:S)=pC:=Zx ς;rw[this,C3];exact CN.symm
       ·simp only[dif_neg Δ,dif_neg Β]
      ·dsimp only[P]
       by_cases Δ:a'≠d/\a'≠f<;>by_cases Β:I a'≠d/\I a'≠f
       ·simp only[dif_pos Δ,dif_pos Β]
        have h1:a'≠p:=λh=>Β.1 (by rw[h];exact Zv I d);have:mC yn nL ⟨a',Δ⟩=mC yn nL ⟨I a',Β⟩:=Zg (Zd _ _ (a5 (Zx (by rw[hf];simp[h1]))));rw[this]
       ·simp only[dif_pos Δ,dif_neg Β,kz]
        have h1:I a'=d:=by
         by_contra h
         have h2:I a'=f:=(by by_contra h2;exact Β ⟨h,h2⟩);exact Δ.1 (nw I h2)
        have:(⟨a',Δ⟩:S)=pS:=Zx (nw I (h1.trans (Zv I d).symm));rw[this];exact ra
       ·simp only[dif_neg Δ,dif_pos Β,jV]
        have h1:a'=f:=by
         by_contra h
         have h2:a'=d:=(by by_contra h2;exact Δ ⟨h2,h⟩);exact Β.2 (by rw[h2])
        have:(⟨I a',Β⟩:S)=gS:=Zx (by change I a'=g;rw[h1]);rw[this]
       ·simp only[dif_neg Δ,dif_neg Β]
     |refl _=>rfl|symm _ _ _ ih=>exact ih.symm|trans _ _ _ _ _ ih1 ih2=>exact E8 ih1 ih2
    have rI:P g:=by dsimp[P];rw[dif_pos gS.2]
    have:=W (hV g y (Zh (W e3 Y.le (mC J I g) (mC J I y)))) rI;dsimp[P]at this;rwa[dif_pos hy]at this
   exact tV x.1 x.2
  ·
   let P:α->Prop:=λz=>if h:z≠d/\z≠f then mC yn nL ⟨z,h⟩=q1\/mC yn nL ⟨z,h⟩=q2 else fZ
   have hV:Πu v:α,(cS J I).r u v->(P u↔P v):=by
    intro u v sI;induction sI with
    |rel a' b' t5=>
     rcases t5 with rfl|rfl
     ·dsimp only[P]
      by_cases Δ:a'≠d/\a'≠f<;>by_cases Β:J a'≠d/\J a'≠f
      ·simp only[dif_pos Δ,dif_pos Β]
       by_cases h1:a'=J d
       ·subst h1;exact absurd (n9 d) (λh=>Β.1 h)
       ·by_cases h2:a'=J f
        ·subst h2;exact absurd (n9 f) (λh=>Β.2 h)
        ·have:mC yn nL ⟨a',Δ⟩=mC yn nL ⟨J a',Β⟩:=Zg (Zd _ _ (a8 (Zx (by rw[hk];simp[h1,h2]))))
         rw[this]
      ·simp only[dif_pos Δ,dif_neg Β,kz]
       by_cases h1:J a'=d
       ·right;have:(⟨a',Δ⟩:S)=pV:=Zx (by change a'=J d;rw[<-h1,n9]);rw[this]
       ·have h2:J a'=f:=by by_contra h;exact Β ⟨h1,h⟩
        right;have:(⟨a',Δ⟩:S)=pC:=Zx (by change a'=J f;rw[<-h2,n9]);rw[this,C3]
      ·simp only[dif_neg Δ,dif_pos Β,jV]
       by_cases h1:a'=d
       ·right;have:(⟨J a',Β⟩:S)=pV:=Zx (by change J a'=J d;rw[h1]);rw[this]
       ·have h2:a'=f:=by by_contra h;exact Δ ⟨h1,h⟩
        right;have:(⟨J a',Β⟩:S)=pC:=Zx (by change J a'=J f;rw[h2]);rw[this,C3]
      ·simp only[dif_neg Δ,dif_neg Β]
     ·dsimp only[P]
      by_cases Δ:a'≠d/\a'≠f<;>by_cases Β:I a'≠d/\I a'≠f
      ·simp only[dif_pos Δ,dif_pos Β]
       have h1:a'≠p:=λh=>Β.1 (by rw[h];exact Zv I d);have:mC yn nL ⟨a',Δ⟩=mC yn nL ⟨I a',Β⟩:=Zg (Zd _ _ (a5 (Zx (by rw[hf];simp[h1]))));rw[this]
      ·simp only[dif_pos Δ,dif_neg Β,kz]
       have h1:I a'=d:=by
        by_contra h
        have h2:I a'=f:=(by by_contra h2;exact Β ⟨h,h2⟩);exact Δ.1 (nw I h2)
       left;have:(⟨a',Δ⟩:S)=pS:=Zx (nw I (h1.trans (Zv I d).symm));rw[this];exact ra
      ·simp only[dif_neg Δ,dif_pos Β,jV]
       have h1:a'=f:=by
        by_contra h
        have h2:a'=d:=(by by_contra h2;exact Δ ⟨h2,h⟩);exact Β.2 (by rw[h2])
       left;have:(⟨I a',Β⟩:S)=gS:=Zx (by change I a'=g;rw[h1]);rw[this]
      ·simp only[dif_neg Δ,dif_neg Β]
    |refl _=>rfl|symm _ _ _ ih=>exact ih.symm|trans _ _ _ _ _ ih1 ih2=>exact E8 ih1 ih2
   have rI:P g:=by dsimp[P];rw[dif_pos gS.2];exact a8 rfl
   have:=W (hV g x.1 (Zh (W e3 Y.le (mC J I g) (mC J I x.1)))) rI;dsimp[P]at this;rwa[dif_pos x.2]at this
 have r3:nC yn nL<=2:=by
  unfold nC
  have C2:(b4:ac (av yn nL))⊆{q1,q2}:=λq _=>
   b_ q λx=>by
    rcases oF x with h|h
    ·exact R iV (a8 h)
    ·exact R iV (a5 (R j7 h))
  exact E8 (c8 C2) jM
 have uu:0<nC yn nL:= R d8 ⟨q1⟩
 have pk:nC yn nL=1/\X (yn.trans nL)+1=X (J.trans I)\/nC yn nL=2/\X (yn.trans nL)=X (J.trans I)+1:=by
  have Dm:a6 S/2+1=a6 α/2:=by obtain ⟨E,hE⟩:=ds J n9 DB;omega
  by_cases rH:nC yn nL=1
  ·left;refine⟨rH,?_⟩
   let G':Ad:=
    { D:=S
      J:=yn
      I:=nL
      Q:=λx=>by
       apply Zx;rw[hk,hk]
       by_cases h1:x.1=J d
       ·rw[if_pos h1,b3 hq,if_pos rfl,h1]
       ·by_cases h2:x.1=J f
        ·rw[b3 h1,if_pos h2,if_pos rfl,h2]
        ·have pK:J x.1≠J d:=λh=>x.2.1 (by rw[<-n9 x.1,h,n9]);have sG:J x.1≠J f:=λh=>x.2.2 (by rw[<-n9 x.1,h,n9]);rw[b3 h1,b3 h2,b3 pK,b3 sG,n9]
      ab:=λx hx=>by
       have h:=Zz b7 hx;rw[hk]at h
       by_cases h1:x.1=J d
       ·rw[if_pos h1,h1]at h;exact hq h
       ·by_cases h2:x.1=J f
        ·rw[b3 h1,if_pos h2,h2]at h;exact hq h.symm
        ·rw[b3 h1,b3 h2]at h;exact DB x.1 h}
   have ot:=G'.aK;change X nL+X (yn.trans nL)<=a6 S/2+2*nC yn nL at ot;rw[rH]at ot;have zW:X (yn.trans nL)+1<=X so:=(by have zA:X nL=X I:=DC;have hg':X I+X so=a6 α/2+2:=ak;have Cu:a6 S/2+1=a6 α/2:=Dm;omega);have B3:X v1=X so+1:=Dv;have B2:X v2=X v1+1:=sH;have Cn:X (yn.trans nL)+2=X v3:=μ;change X (yn.trans nL)+1=X so
   rcases hu with Ev|Ο<;>omega
  ·right
   have sF:nC yn nL=2:=by omega
   have sv:q1≠q2:=λDx=>by
    have C2:(b4:ac (av yn nL))⊆{q1}:=λq _=>
     b_ q λx=>by
      rcases oF x with h|h
      ·exact R j7 h
      ·exact R j7 (h.trans Dx.symm)
    have:nC yn nL<=1:=(c8 C2).trans (by simp);omega
   have hh:Π(aS bS:S),aS.1=a->bS.1=b->mC yn nL aS≠mC yn nL bS->d2 v2 a b:=λaS bS ι o5 vt=>by
    by_contra tS
    have hD:Πx y:S,d2 (yn.trans nL) x y->mC yn nL x=mC yn nL y:=
     λx y oh=>by
      obtain⟨n,hn⟩:=aV (yn.trans nL) oh
      have tg:Πm:ce,mC yn nL ((yn.trans nL^m) x)=mC yn nL x:=λm=>by
       induction m with
       |zero=>rfl
       |succ m ih=>
        rw[ZU,Zo];have CP:mC yn nL (yn ((yn.trans nL^m) x))=mC yn nL ((yn.trans nL^m) x):=Zg (Zf _ _ (Zd _ _ (a8 rfl)));have vi:mC yn nL (nL (yn ((yn.trans nL^m) x)))=mC yn nL (yn ((yn.trans nL^m) x)):=Zg (Zf _ _ (Zd _ _ (a5 rfl)));change mC yn nL (nL (yn ((yn.trans nL^m) x)))=_;rw[vi,CP,ih]
      exact(hn▸tg n).symm
    have hM:Πx:α,x≠a->x≠b->v2 x=v3 x:=λx h1 h2=>by change v2 x=v2 (swap a b x);rw[Zq h1 h2]
    have Χ:Πm:ce,1<=m->∃y:S,y.1=(v2^m) a/\mC yn nL y=mC yn nL bS:=by
     intro m hm;induction m with
     |zero=>omega
     |succ m ih=>
      by_cases th:m=0
      ·subst th
       refine⟨yn.trans nL bS,?_,(hD bS _ ⟨(1:fV),by simp⟩).symm⟩
       rw[ο bS,o5];change v2 (swap a b b)=v2 a;simp
      ·obtain⟨y,CI,CQ⟩:=ih (by omega)
       have n4:y.1≠a:=λh=>vt (by rw[<-CQ,show y=aS from Zx (h.trans ι.symm)]);have tQ:y.1≠b:=λh=>tS ⟨(m:fV),by rw[d3,<-CI,h]⟩;refine⟨yn.trans nL y,?_,E8 (hD y _ ⟨(1:fV),by simp⟩).symm CQ⟩
       rw[ZU,Zo,<-CI,hM y.1 n4 tQ,ο y]
    obtain⟨k,υ,Dk⟩:=qF v2 a;obtain⟨y,CI,CQ⟩:=Χ k υ
    have:y=aS:=Zx (E8 CI (E8 Dk ι.symm))
    exact vt (by rw[<-this,CQ])
   have o6:X (yn.trans nL)=X (J.trans I)+1:=by
    by_cases oO:J p=f
    ·exfalso
     have:pC=pS:=Zx (by change J f=p;rw[<-oO,n9])
     exact sv (by rw[<-C3,this,ra])
    ·
     have tU:mC yn nL ⟨J p,λh=>hL (by have h':=Zz J h;rw[n9]at h';have DW:=Zz I h';simpa[p]using DW.symm),oO⟩=q1:=by
      have h1:yn pS=⟨J p,λh=>hL (by have h':=Zz J h;rw[n9]at h';have DW:=Zz I h';simpa[p]using DW.symm),oO⟩:=
       Zx (by
        rw[hk];have n':p≠J d:=λh=>hL (by have h1:=Zz I h;simpa[p]using h1.symm);have ru:p≠J f:=λh=>oO (by have h1:=Zz J h;rwa[n9]at h1)
        rw[b3 n',b3 ru])
      rw[<-h1,<-ra];exact Zg (Zf _ _ (Zd _ _ (a8 rfl)))
     obtain⟨DQ,ς⟩:=ov oO
     have pY:d2 v2 a b:=
      hh ⟨J p,λh=>hL (by have h':=Zz J h;rw[n9]at h';have DW:=Zz I h';simpa[p]using DW.symm),oO⟩ pC
       DQ.symm ς.symm (by rw[tU,C3];exact sv)
     have yV:X v3=X v2+1:=by
      have pD:X v3=X (swap a b*v2):=qG v2 a b;rw[pD];exact T v2 DN pY
     change X (yn.trans nL)=X so+1;omega
   exact⟨sF,o6⟩
 refine⟨yn,nL,gS,n2,DC,pk,?_,?_,hk,hC,hs,hj⟩
 ·intro x;apply Zx;rw[hk,hk]
  by_cases h1:x.1=J d
  ·rw[if_pos h1,b3 hq,if_pos rfl,h1]
  ·by_cases h2:x.1=J f
   ·rw[b3 h1,if_pos h2,if_pos rfl,h2]
   ·have pK:J x.1≠J d:=λh=>x.2.1 (by rw[<-n9 x.1,h,n9]);have sG:J x.1≠J f:=λh=>x.2.2 (by rw[<-n9 x.1,h,n9]);rw[b3 h1,b3 h2,b3 pK,b3 sG,n9]
 ·intro x hx
  have h:=Zz b7 hx;rw[hk]at h
  by_cases h1:x.1=J d
  ·rw[if_pos h1,h1]at h;exact hq h
  ·by_cases h2:x.1=J f
   ·rw[b3 h1,if_pos h2,h2]at h;exact hq h.symm
   ·rw[b3 h1,b3 h2]at h;exact DB x.1 h
lemma u (M:P T L){d:M.D}(hd:d2 M.I d M.H)
(hq:M.t (M.I d)=iL (M.t d))
(tz:1<=M.nO)(hQ:iM T M.an M.nO):∃M':P T L,a6 M'.D+2=a6 M.D/\M'.nO=M.nO/\M'.ao+2=M.ao/\(∃g:F,M'.an=g*M.an*K g):=by
 classical
 have hD:3<=fN M.I d:=(by
    have nZ:=Qo M.I d;by_contra h9;push fg at h9;by_cases h1:fN M.I d=1
    ·have hf:M.I d=d:=W (q3 M.I d) h1;rw[hf]at hq;cases h:M.t d with|mk i b=>simp[h,iL]at hq
    ·have h2:fN M.I d=2:=(by omega);have h6:fL M.I d=[d,M.I d]:=(by
        have hr:O (fL M.I d)=2:=(by rw[bd,h2]);have hZ:=cx M.I d;cases h:fL M.I d with
         |nil=>simp[h]at hr
         |cons a l1=>
          have ha:a=d:=(by have:=QJ M.I d;rw[h]at this;exact(kt this).1);cases l1 with
           |nil=>simp[h]at hr
           |cons b l2=>
            cases l2 with
             |cons _ _=>simp[h]at hr
             |nil=>rw[h]at hZ;have hb:b=M.I d:=(by rw[<-ha];exact(W gZ hZ).1);simp[ha,hb])
     obtain⟨g,hg⟩:=bq M.I M.t hd;have h0:fW M.I M.t d=1:=(by unfold fW;rw[h6];simp only[ZY,jo,hq];rw[show [M.t d,iL (M.t d)]=[M.t d]++[iL (M.t d)] from rfl,aE,br];group);have hV:M.an=1:=(by rw[an,hg,h0];group);have:=hQ [] (bJ T) (by simp[hV]);simp at this;omega)
 by_cases h1:M.I d=M.J d
 ·have hT:M.I (M.J d)≠d:=λh=>(by have:(M.I^2) d=d:=(by simpa[ir,h1]using h);exact qQ M.I d (by omega) (by omega) this);obtain⟨M',hc,ha,hp,hg,_⟩:=M.o hd h1 hT;exact⟨M',hc,ha,hp,hg⟩
 ·by_cases h2:M.I (M.J d)=d
  ·have hR:d2 M.I (M.J d) M.H:=jy (⟨(1:fV),by simp[h2]⟩:d2 M.I (M.J d) d) hd;have hC:M.I (M.J d)=M.J (M.J d):=(by rwa[M.Q]);have hT:M.I (M.J (M.J d))≠M.J d:=(by rwa[M.Q]);obtain⟨M',hc,ha,hp,hg,_⟩:=M.o hR hC hT;exact⟨M',hc,ha,hp,hg⟩
  ·set f:=M.I d;set S:={ x:M.D//x≠d/\x≠f};obtain⟨or,nA,gS,hB,z9,hW,hk,ho,hl,hI,hi,hu⟩:=q4 M.J M.I M.Q M.ab M.Y M.ak d h1 h2 hD;have hj:Πx:S,M.t (or x).1=iL (M.t x.1):=λx=>(by
      rw[hl x];by_cases h3:x.1=M.J d
      ·rw[if_pos h3,h3,M.C f,M.C d,hq,m]
      ·by_cases hY:x.1=M.J f
       ·rw[b3 h3,if_pos hY,hY,M.C d,M.C f,hq,m]
       ·rw[b3 h3,b3 hY,M.C x.1])
   have hh:∃c:F,fW nA (λx=>M.t x.1) gS=c*M.an*K c:=(by obtain⟨c,hc⟩:=bq M.I M.t hd.symm;refine⟨c,?_⟩;have h1:M.an=K c*fW M.I M.t d*c:=(by rw[an,hc];group);rw[h1];unfold fW;rw[hI];have hX:js M.t (d::f::js b7 (fL nA gS))=[M.t d]++[iL (M.t d)]++js (λx:S=>M.t x.1) (fL nA gS):=(by simp only[ZY,Ka,hq,jK,f8];rfl);rw[hX];simp only[aE,br];group;rfl);rcases hW with ⟨By,w9⟩| ⟨Bx,zV⟩
   ·let M':P T L:=
     { D:=S,J:=or,I:=nA,Q:=hk,ab:=ho,t:=λx=>M.t x.1,C:=hj,H:=gS,Y:=By,ak:=by have hg:=M.ak;obtain⟨E,hE⟩:=ds M.J M.Q M.ab;change X nA+X (or.trans nA)=a6 S/2+2;have hU:X M.I+X (M.J.trans M.I)=a6 M.D/2+2:=hg;have h7:a6 S+2=a6 M.D:=hB;rw[<-h7]at hU hE;omega
       ax:=λx hx=>(by have h8:¬(d2 M.I) x.1 d:=λh=>hx (R (hu x) h);have hm:=hi x h8;have hP:fN nA x=fN M.I x.1:=(by have:=Zz O hm;rw[bd,ZV,bd]at this;exact this);have hw:fW nA (λz=>M.t z.1) x=fW M.I M.t x.1:=(by unfold fW;rw[<-hm,Ka];rfl);rw[hP,hw];exact M.ax x.1 (λh=>h8 (h.trans hd.symm)))}
    refine⟨M',hB,?_,?_,hh⟩
    ·have hU:=M'.ag;have h5:=M.ag;change M'.nO+1=X nA at hU;omega
    ·have hU:M'.ao=O (fL nA gS):=(bd nA gS).symm;have h5:M.ao=O (fL M.I d):=(by rw[ao,qA M.I hd.symm,bd]);rw[hU,h5,hI];simp
   ·exfalso;let G':Ad:={ D:=S,J:=or,I:=nA,Q:=hk,ab:=ho};let q1:=mC or nA gS;have he:∃y:S,mC or nA y≠q1:=(by by_contra hN;push fg at hN;have hL:(b4:ac (av or nA))⊆{q1}:=λq _=>b_ q λy=> R j7 (hN y);have:nC or nA<=1:=(c8 hL).trans (by simp);omega);obtain⟨y,hy⟩:=he;have ht:X G'.I+X (G'.J.trans G'.I)=a6 G'.D/2+4:=(by have hS:=M.ak;obtain⟨E,hE⟩:=ds M.J M.Q M.ab;have hU:X M.I+X (M.J.trans M.I)=a6 M.D/2+2:=hS;have h7:a6 S+2=a6 M.D:=hB;change X nA+X (or.trans nA)=a6 S/2+4;rw[<-h7]at hU hE;omega);obtain⟨B6,hO,yt,hK,zP⟩:=G'.aO Bx ht q1 (mC or nA y) hy.symm;have Cs:=(G'.rC q1).aK;have Cr:=(G'.rC (mC or nA y)).aK;have z_:a6 S/2+1=a6 M.D/2:=(by obtain ⟨E,hE⟩:=ds M.J M.Q M.ab;have h7:a6 S+2=a6 M.D:=hB;rw[<-h7]at hE;omega);have hS:=M.ak;have hA:nC (G'.rC q1).J (G'.rC q1).I=1:=G'.nP q1;have y8:nC (G'.rC (mC or nA y)).J (G'.rC (mC or nA y)).I=1:=G'.nP (mC or nA y);have sX:1<=X (G'.rC (mC or nA y)).I:= R d8 ⟨V _ ⟨y,rfl⟩⟩;let M1:P T L:=
     { D:=(G'.rC q1).D
       J:=(G'.rC q1).J
       I:=(G'.rC q1).I
       Q:=(G'.rC q1).Q
       ab:=(G'.rC q1).ab
       t:=λz=>M.t z.1.1
       C:=λz=>hj z.1
       H:=⟨gS,rfl⟩
       Y:=hA
       ak:=hK
       ax:=λz hz=>(by
          have hM:¬(d2 nA) z.1 gS:=λh=>hz (R (G'.nS q1 z ⟨gS,rfl⟩) h);have h8:¬(d2 M.I) z.1.1 d:=λh=>hM (R (hu z.1) h);have hF:=G'.j q1 z;have hJ:=hi z.1 h8;have hP:fN (G'.rC q1).I z=fN M.I z.1.1:=(by
             have e1:=Zz O hF;have e2:=Zz O hJ;have:O (fL (G'.rC q1).I z)=O (fL M.I z.1.1):=(by
                calc O (fL (G'.rC q1).I z)=O ((fL (G'.rC q1).I z).map b7):=(ZV _).symm
                 _= (O (fL nA z.1)):=e1
                 _= (O ((fL nA z.1).map b7)):=(ZV _).symm
                 _= (O (fL M.I z.1.1)):=e2)
             simpa[bd]using this)
          have hw:fW (G'.rC q1).I (λw=>M.t w.1.1) z=fW M.I M.t z.1.1:=(by unfold fW;congr 1;rw[<-hJ,<-hF];induction (fL (G'.rC q1).I z)with|nil=>rfl|cons a as sr=>simp only[ZY,sr];rfl);rw[hP,hw];exact M.ax z.1.1 (λh=>h8 (h.trans hd.symm)))}
    obtain⟨l1,hH,hv,hG⟩:=M1.du;obtain⟨c,hc⟩:=hh;have hn:M1.an=c*M.an*K c:=(by have hF:=G'.j q1 ⟨gS,rfl⟩;have hw:M1.an=fW nA (λz=>M.t z.1) gS:=(by unfold an fW;congr 1;rw[<-hF];induction (fL M1.I M1.H)with|nil=>rfl|cons a as sr=>simp only[ZY,sr];rfl);rw[hw,hc]);have wq:M1.nO<M.nO:=(by have h4:=M1.ag;have ha:=M.ag;have z5:M1.nO+1=X (G'.rC q1).I:=h4;have B5:M.nO+1=X M.I:=ha;have z7:X (G'.rC q1).I+X (G'.rC (mC or nA y)).I=X nA:=hO;omega);have hs:=hQ (l1.map λx=>K c*x*K (K c)) (eD hH (K c)) (by rw[OMA.R_mo_55737_R1_H1_R1.au,hv,hn];group);rw[ZV,hG]at hs;omega
lemma q (M:P T L)(hj:1<=M.nO)(hp:iM T M.an M.nO):∃(M':P T L),M'.nO=M.nO/\M'.ao<=M.ao/\v ((fL M'.I M'.H).map M'.t)/\(∃c:F,M'.an=c*M.an*K c):=by
 have hD:Πn:ce,ΠM:P T L,a6 M.D<=n->M.nO>=1->iM T M.an M.nO->∃(M':P T L),M'.nO=M.nO/\M'.ao<=M.ao/\ v ((fL M'.I M'.H).map M'.t)/\ (∃c:F,M'.an=c*M.an*K c):=(by
    intro n;induction n using ik with
     |h n ih=>
      intro M CM ha hv;let fl:=fL M.I M.H;let w:=fl.map M.t;by_cases hB:v w
      ·exact⟨M,rfl,c7,hB,⟨1,by group⟩⟩
      ·have hx:∃d∈fl,M.t (M.I d)=iL (M.t d):=(by
          unfold v at hB;by_cases hq:gw w
          ·have hd:¬(ΠhA:w≠[],nJ w hA≠iL (nK w hA)):=λh=>hB ⟨hq.imp (λa b yz he=>by have:=yz (by rw[he];rfl);rw[he]at this;simp[iL]at this),h⟩;push fg at hd;obtain⟨ho,hz⟩:=hd;have hl:fl≠[]:=cd M.I M.H;refine⟨nJ fl hl,ae.getLast_mem hl,?_⟩;rw[B,s];have hs:nK w ho=M.t (nK fl hl):=(by simp[w]);have hr:nJ w ho=M.t (nJ fl hl):=(by simp[w]);rw[hr,hs]at hz;rw[s]at*;rw[hz,m]
          ·unfold gw at hq;have hf:∃i:ce,∃hi:i+1< O fl,M.t (fl[i+1]'hi)=iL (M.t (fl[i]'(by omega))):=(by
              by_contra hn;push fg at hn;refine hq (R d4 λi hi=>?_);have hC:i+1< O fl:=(by simpa[w]using hi);have hA:=hn i hC;simp only[w,Kg];intro zQ;cases h1:M.t (fl[i]'(by omega))with
               |mk a1 b1=>
                cases h2:M.t (fl[i+1]'hC)with|mk a2 b2=>by_contra zS;apply hA;simp[h1,h2,iL];cases b1<;>cases b2<;>simp_all)
           obtain⟨i,hi,hz⟩:=hf;have hk:fl[i+1]'hi=M.I (fl[i]'(by omega)):=(W d4 (cx M.I M.H)) i hi;rw[hk]at hz;exact⟨fl[i]'(by omega),iC _,hz⟩)
       obtain⟨d,hc,hb⟩:=hx;have hh:d2 M.I d M.H:=(W (aq M.I M.H d) hc).symm;obtain⟨M1,n4,hy,Cc,g1,ht⟩:=M.u hh hb ha hv;have hg:iM T M1.an M1.nO:=λl om on=>(by rw[hy];have:=hv (l.map λx=>K g1*x*K (K g1)) (eD om (K g1)) (by rw[OMA.R_mo_55737_R1_H1_R1.au,on,ht];group);simpa using this);obtain⟨M',hu,pB,hm,g2,hw⟩:=ih (a6 M1.D) (by omega) M1 c7 (by omega) hg;exact⟨M',hu.trans hy,by omega,hm,⟨g2*g1,by rw[hw,ht];group⟩⟩)
 exact hD (a6 M.D) M c7 hj hp
end P
lemma qq {tm zp:ae S}
(h1:gw tm)(h2:gw zp)
(hd:Π(he:tm≠[]) (hc:zp≠[]),nJ tm he≠iL (nK zp hc)):gw (tm++zp):=by unfold gw at h1 h2⊢;refine R e_ ⟨h1,h2,λa ha b hb=>?_⟩;have he:tm≠[]:=(by intro h;rw[h]at ha;simp at ha);have hc:zp≠[]:=(by intro h;rw[h]at hb;simp at hb);have hf:a=nJ tm he:=f4 (by rw[ii he]at ha;exact ha.symm);have hg:b=nK zp hc:=f4 (by rw[gQ hc]at hb;exact hb.symm);have h:=hd he hc;rw[hf,hg];rcases BA:nJ tm he with ⟨a1,a2⟩;rcases Bz:nK zp hc with ⟨b1,b2⟩;simp[iL,BA,Bz]at h⊢;exact h
lemma qU {u:ae S}(h:v u):v (u.rotate 1):=by
 by_cases hu:u=[]
 ·subst hu;simpa using h
 ·cases u with
   |nil=>exact absurd rfl hu
   |cons a as=>
    cases as with
     |nil=>simpa using h
     |cons b bs=>
      have hc:(a::b::bs).rotate 1=(b::bs)++[a]:=(by simp[m9]);rw[hc];have hb:nJ (b::bs) (ZF b bs)≠iL a:=(by have:=h.2 (ZF a (b::bs));simpa[gU (ZF b bs)]using this);have ha:b≠iL a:=(by have:=gZ.mp h.1;exact λhe=>this.1 (by rw[he,m]));refine⟨R e_ ⟨(W gZ h.1).2,m7 a,λx hx y hy=>?_⟩,λrc=>?_⟩
      ·have hf:x=nJ (b::bs) (ZF b bs):=f4 (by rw[ii (ZF b bs)]at hx;exact hx.symm);have hd:y=a:=f4 (by simpa using hy.symm);subst hf;subst hd;exact hb
      ·rw[ig _ (ZF a []),is (ZF b bs)];simpa using λhe=>ha (by rw[he,m])
lemma qr {u:ae S}(h:v u):v (u.rotate (O u-1)):=by
 by_cases hu:u=[]
 ·subst hu;simpa using h
 ·have ha:Πk:ce,v (u.rotate k):=λk=>(by
     induction k with
      |zero=>simpa using h
      |succ k ih=>rw[show k+1=k+1 from rfl,<-ae.rotate_rotate];exact qU ih)
  exact ha (O u-1)
lemma k {u:ae S}(hu:v u)(c:F):O u<=(c*a9 u*K c).norm:=by
 have hE:Πn:ce,Π(l u:ae S),O l<=n->gw l->v u->O u<=(a9 l*a9 u*K (a9 l)).norm:=by
  intro n;induction n with
  |zero=>
   intro l u hl _ hA
   have:l=[]:=jw (by omega);subst this;simp[qg hA]
  |succ n ih=>
   intro l u hl hw hA
   by_cases hz:l=[]
   ·subst hz;simp[qg hA]
   ·by_cases hy:u=[]
    ·subst hy;simp
    ·set p:=nJ l hz
     set l':=nH l;have hk:l=l'++[p]:=(j2 hz).symm;have hg:O l'<=n:=(by have nZ:1<=O l:=Kj hz;simp only[l',nf];omega);have hh:gw l':=(W e_ (hk▸hw)).1;have hn:a9 l=a9 l'*a9 [p]:=by rw[hk,aE]
     have hq:a9 l*a9 u*K (a9 l)=a9 l'*(a9 [p]*a9 u*K (a9 [p]))*K (a9 l'):=by
      rw[hn];group
     rw[hq]
     by_cases ho:p=iL (nK u hy)
     ·have hi:a9 [p]*a9 u*K (a9 [p])=a9 (u.rotate 1):=by
       cases u with
       |nil=>exact absurd rfl hy
       |cons a as=>
        have hr:(a::as).rotate 1=as++[a]:=by
         cases as with|nil=>simp|cons b bs=>simp[m9]
        rw[hr,aE]
        rw[show a9 (a::as)=a9 [a]*a9 as by
         rw[<-aE];rfl]
        have hp:p=iL a:=ho;rw[hp,br];group
      rw[hi];have h:=ih l' (u.rotate 1) hg hh (qU hA);simpa using h
     ·by_cases hj:p=nJ u hy
      ·have hi:a9 [p]*a9 u*K (a9 [p])=a9 (u.rotate (O u-1)):=by
        have hB:u=nH u++[nJ u hy]:=(j2 hy).symm
        have hr:u.rotate (O u-1)=[nJ u hy]++nH u:=by
         have hC:O u-1<=O u:=mJ _ _;rw[mQ hC]
         have hd:u.drop (O u-1)=[nJ u hy]:=by
          have w4:O (nH u)=O u-1:=by simp
          conv_lhs=>rw[hB]
          rw[show O (nH u++[nJ u hy])-1=O (nH u) by simp,ae.drop_left]
         have ht:u.take (O u-1)=nH u:=by
          conv_lhs=>rw[hB]
          rw[show O (nH u++[nJ u hy])-1=O (nH u) by simp,ae.take_left]
         rw[hd,ht]
        rw[hr,aE]
        conv_lhs=>rw[hB]
        rw[aE,hj];group
       rw[hi];have h:=ih l' (u.rotate (O u-1)) hg hh (qr hA);simpa using h
      ·
       have hf:Πws:ae S,K (a9 ws)=a9 (nG (ws.map iL)):=by
        intro ws;induction ws with
        |nil=>simp
        |cons a as sr=>
         simp only[ZY,Kp,aE,br]
         rw[<-sr,show a9 (a::as)=a9 [a]*a9 as by
          rw[<-aE];rfl];group
       have hb:Πws:ae S,gw ws->gw (nG (ws.map iL)):=by
        intro ws;induction ws with
        |nil=>intro _;simp[gw]
        |cons a as sr=>
         intro hD;simp only[ZY,Kp]
         refine qq (sr (by
          cases as with|nil=>simp|cons b bs=>exact(W gZ hD).2)) (by simp[gw]) ?_
         intro hs _;simp only[ae.head_cons]
         have hc:nJ (nG (as.map iL)) hs=iL (nK as (by
          intro h;simp[h]at hs)):=by
          cases as with
          |nil=>simp at hs
          |cons b bs=>simp[ig]
         rw[hc,m]
         have hm:a≠iL (nK as (by intro h;simp[h]at hs)):=by
          cases as with
          |nil=>simp at hs
          |cons b bs=>
           have h1:=(W gZ hD).1
           rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩
           simp only[iL,ae.head_cons]at h1⊢;intro he;cases he;exact absurd (h1 rfl) (by cases b2<;>simp)
         exact λh=>hm (by rw[<-h])
       have ha:gw (l++u++nG (l.map iL)):=by
        refine qq ?_ (hb l hw) ?_
        ·refine qq hw (qS hA) ?_;intro _ _;exact ho
        ·intro _ hv
         rw[ig _ hy]
         have hx:nK (nG (l.map iL)) hv=iL p:=by
          have:nG (l.map iL)=iL p::nG (l'.map iL):=by
           conv_lhs=>rw[hk]
           simp[ZZ,ae.reverse_append]
          simp[this]
         rw[hx,m];exact λh=>hj h.symm
       rw[<-hq,hf l,<-aE,<-aE];unfold b8;rw[iW,m1 ha];simp;omega
 have h:=hE (O (nz c)) (nz c) u c7 f7 hu;rwa[d]at h
lemma Qc {nS:ce}(hK:(64:U)<=(nS:U))(as:ae ce):(as.map λa=>g nS a).sum<=g nS as.sum:=by
 induction as with
  |nil=>simp only[jo,ae.sum_nil];have ha:0<nS:=(by exact_mod_cast (show (0:U)<(nS:U) by linarith));exact Qv ha 0
  |cons a as ih=>simp only[ZY,Ki];exact E8 (add_le_add_right ih _) (Qp hK a as.sum)
lemma Qm {G:Ad}(Y:nC G.J G.I=1)(nD nT:nR G.I):c0 (λa b:nR G.I=>∃d:G.D,V G.I d=a/\V G.I (G.J d)=b) nD nT:=by
 obtain⟨wo,rfl⟩:=Zj nD;obtain⟨nB,rfl⟩:=Zj nT;have E:(cS G.J G.I).r wo nB:=Zh (W e3 Y.le (mC G.J G.I wo) (mC G.J G.I nB));have ha:Πa b:nR G.I,c0 (λu v:nR G.I=>∃d:G.D,V G.I d=u/\V G.I (G.J d)=v) a b->c0 (λu v:nR G.I=>∃d:G.D,V G.I d=u/\V G.I (G.J d)=v) b a:=(by
    intro a b h;induction h with
     |refl=>exact Z9
     |tail _ oW ih=>obtain⟨d,h1,h2⟩:=oW;exact(Zb ⟨G.J d,h2,by rwa[G.Q]⟩).trans ih)
 induction E with
  |rel u v Φ=>
   rcases Φ with rfl|rfl
   ·exact Zb ⟨u,rfl,rfl⟩
   ·have hb:V G.I (G.I u)=V G.I u:=Zg (Zl ⟨(1:fV),by simp⟩);exact(Zz (c0 _ (V G.I u)) hb).mpr Z9
  |refl _=>exact Z9
  |symm _ _ _ ih=>exact ha _ _ ih
  |trans _ _ _ _ _ ih1 ih2=>exact E8 ih1 ih2
def Qy {α:Type*}(nP:α->α->Prop):ce->α->α->Prop
 | 0,a,b=>a=b
 | n+1,a,b=>∃c,Qy nP n a c/\nP c b
lemma qK {α:Type*}{nP:α->α->Prop}{a b:α}
(h:c0 nP a b):∃n,Qy nP n a b:=by
 induction h with
  |refl=>exact ⟨0,rfl⟩
  |tail _ hs ih=>obtain ⟨n,hn⟩:=ih;exact⟨n+1,_,hn,hs⟩
noncomputable def dD (G:Ad)(Y:nC G.J G.I=1)(r0:nR G.I)(q:nR G.I):ce:=by
 classical
 let adj:=λa b:nR G.I=>∃d:G.D,V G.I d=a/\V G.I (G.J d)=b;exact ic (qK (Qm Y r0 q))
lemma r (G:Ad)(Y:nC G.J G.I=1)(r0 q:nR G.I):
 Qy (λa b:nR G.I=>∃d:G.D,V G.I d=a/\V G.I (G.J d)=b)
  (dD G Y r0 q) r0 q:=by
 classical
 exact f9 (qK (Qm Y r0 q))
lemma aN (G:Ad)(Y:nC G.J G.I=1)(r0 q:nR G.I){n:ce}
(hn:Qy (λa b:nR G.I=>∃d:G.D,V G.I d=a/\V G.I (G.J d)=b) n r0 q):dD G Y r0 q<=n:=by
 classical
 exact gF (qK (Qm Y r0 q)) hn
lemma aT (G:Ad)(Y:nC G.J G.I=1)(r0:nR G.I):dD G Y r0 r0=0:=m2 (aN G Y r0 r0 (n:=0) rfl)
lemma qN (G:Ad)(Y:nC G.J G.I=1)(r0 q:nR G.I):dD G Y r0 q=0↔q=r0:=by
 constructor
 ·intro h;have hs:=r G Y r0 q;rw[h]at hs;exact hs.symm
 ·rintro rfl;exact aT G Y q
lemma aS (G:Ad)(Y:nC G.J G.I=1)(r0:nR G.I)(d:G.D):dD G Y r0 (V G.I (G.J d))<=dD G Y r0 (V G.I d)+1:=aN G Y r0 _ ⟨V G.I d,r G Y r0 _,d,rfl,rfl⟩
lemma qE (G:Ad)(Y:nC G.J G.I=1)(r0 q:nR G.I)(hq:q≠r0):∃d:G.D,V G.I d=q/\dD G Y r0 (V G.I (G.J d))+1=dD G Y r0 q:=by
 have nZ:0<dD G Y r0 q:=jD λh=>hq (W (qN G Y r0 q) h);have hs:=r G Y r0 q;cases hd:dD G Y r0 q with
  |zero=>omega
  |succ k=>rw[hd]at hs;obtain⟨p,ha,d',h1,h2⟩:=hs;have yM:dD G Y r0 p<=k:=aN G Y r0 p ha;have yN:k<=dD G Y r0 p:=(by have:=aS G Y r0 d';rw[h1,h2,hd]at this;omega);refine⟨G.J d',h2,?_⟩;rw[G.Q,h1];omega
lemma qP (G:Ad)(a b:l G.D)
(h:bV G a=bV G b):d2 (vO (bM G)) a b:=by
 let bv:=vO (bM G);have he:Πu w:G.D,d2 (G.J.trans G.I) u w->d2 bv (l.vm u) (l.vm w):=(by
    intro u w hg;obtain⟨k,hk⟩:=aV (G.J.trans G.I) hg;have hi:Πn:ce,d2 bv (l.vm u) (l.vm (((G.J.trans G.I)^n) u)):=λn=>(by
       induction n with
        |zero=>exact Zm _ _
        |succ n ih=>refine ih.trans ⟨(2:fV),?_⟩;rw[show (2:fV)=((2:ce):fV) from rfl,d3,ir];change bv (bv (l.vm _))=_;rw[ZU];rfl)
    exact hk▸hi k)
 have hf:Πu w:G.D,d2 G.J u w->d2 bv (l.mv u) (l.mv w):=(by
    intro u w hg;obtain⟨k,hk⟩:=aV G.J hg;have hi:Πn:ce,d2 bv (l.mv u) (l.mv ((G.J^n) u)):=λn=>(by
       induction n with
        |zero=>exact Zm _ _
        |succ n ih=>refine ih.trans ⟨(2:fV),?_⟩;rw[show (2:fV)=((2:ce):fV) from rfl,d3,ir];change bv (bv (l.mv _))=_;rw[ZU];rfl)
    exact hk▸hi k)
 have hd:Πu w:G.D,d2 G.I u w->d2 bv (l.cm u) (l.cm w):=(by
    intro u w hg;obtain⟨k,hk⟩:=aV G.I hg;have hi:Πn:ce,d2 bv (l.cm u) (l.cm ((G.I^n) u)):=λn=>(by
       induction n with
        |zero=>exact Zm _ _
        |succ n ih=>refine ih.trans (Zl ⟨(2:fV),?_⟩);rw[show (2:fV)=((2:ce):fV) from rfl,d3,ir];rw[ZU,Zo];change bv (bv (l.cm (G.I ((G.I^n) u))))=l.cm ((G.I^n) u);change Qw G (bR G (Qw G (bR G (l.cm (G.I ((G.I^n) u))))))=l.cm ((G.I^n) u);simp[Qw,bR])
    exact hk▸hi k)
 have ha:Πd:G.D,d2 bv (l.vc d) (l.vm (G.J d)):=λd=>Zl ⟨(1:fV),by change l.vc (G.J (G.J d))=l.vc d;rw[G.Q]⟩;have hc:Πd:G.D,d2 bv (l.mc d) (l.mv d):=λd=>⟨(1:fV),rfl⟩;have hb:Πd:G.D,d2 bv (l.cv d) (l.cm d):=λd=>Zl ⟨(1:fV),rfl⟩;cases a<;>cases b<;>simp only[bV,a4.injEq,a3.injEq,kh]at h
 ·exact he _ _ (Zh h)
 ·exact(he _ _ (Zh h)).trans (ha _).symm
 ·exact hf _ _ (Zh h)
 ·exact(hf _ _ (Zh h)).trans (hc _).symm
 ·exact(hc _).trans (hf _ _ (Zh h))
 ·exact(hc _).trans ((hf _ _ (Zh h)).trans (hc _).symm)
 ·exact hd _ _ (Zh h)
 ·exact(hd _ _ (Zh h)).trans (hb _).symm
 ·exact(hb _).trans (hd _ _ (Zh h))
 ·exact(hb _).trans ((hd _ _ (Zh h)).trans (hb _).symm)
 ·exact(ha _).trans (he _ _ (Zh h))
 ·exact(ha _).trans ((he _ _ (Zh h)).trans (ha _).symm)
noncomputable def eC (G:Ad)(Y:nC G.J G.I=1)(r0:nR G.I):
 { T:Aa (bM G)//T.o=V (vO (bM G)) (l.cm r0.out)/\
   (Π(v:nR (vO (bM G))),
    ((T.aj v).filter λu=>
     match bV G u.out with
     |a3 (a3 q)=>q≠r0
     |_=>fz).length<=b4.sup (λq:nR G.I=>dD G Y r0 q))/\(Π(v:nR (vO (bM G))) (_hv:v≠T.o) (e:nR G.J),bV G v.out=a3 (a4 e)->∃x:G.D,V G.J x=e/\bV G (T.nS v).out=a3 (a3 (V G.I x)))}:=by
 classical
 let B:=bM G;let e7:=dD G Y r0;let nP:=b4.sup e7;have oH:Πq:nR G.I,e7 q<=nP:=λq=>ac.le_sup (b6 q)
 let C:nR (vO B)->nR (G.J.trans G.I)⊕nR G.J⊕nR G.I:=
  c3 (bV G) λa b ⟨k,hk⟩=>by
   have AI:Πx:l G.D,bV G (K (vO B) x)=bV G x:=λx=>by
    have:=eE G (K (vO B) x);have hi:(vO B) (K (vO B) x)=x:=Zv _ x;change bV G ((vO B) (K (vO B) x))=_ at this;rw[hi]at this;exact this.symm
   have hp:Πn:fV,Πx:l G.D,bV G (((vO B)^n) x)=bV G x:=λn=>by
    induction n using f0 with
    |zero=>intro _;rfl
    |succ n ih=>intro x;rw[jk];change bV G (((vO B)^(n:fV)) ((vO B) x))=_;rw[ih ((vO B) x)];exact eE G x
    |pred n ih=>intro x;rw[jN];change bV G (((vO B)^(-(n:fV))) (K (vO B) x))=_;rw[ih (K (vO B) x)];exact AI x
   have:=hp k a;rw[hk]at this;exact this.symm
 have oi:e4 C:=λq1 q2 h=>gT q1 q2 (λa b yz=>Zg (qP G a b yz)) h
 have n1:Πv:nR (vO B),C v=bV G v.out:=λv=>by
  have:=Zz C (Zi v);exact this.symm
 let oL:nR (vO B):=V (vO B) (l.cm r0.out);have st:C oL=a3 (a3 r0):=by change bV G (l.cm r0.out)=_;simp[bV,V,Zi]
 let n5:(q:nR G.I)->q≠r0->G.D:=λq hq=>choose (qE G Y r0 q hq);have nX:Πq (hq:q≠r0),V G.I (n5 q hq)=q/\ e7 (V G.I (G.J (n5 q hq)))+1=e7 q:=λq hq=>Z0 (qE G Y r0 q hq);let n6:nR G.J->Prop:=λe=>∃(q:nR G.I) (hq:q≠r0),V G.J (n5 q hq)=e
 have pA:Π{q1 q2:nR G.I} (h1:q1≠r0) (h2:q2≠r0),V G.J (n5 q1 h1)=V G.J (n5 q2 h2)->q1=q2:=λ{q1 q2} h1 h2 Η=>by
  have D2:d2 G.J (n5 q1 h1) (n5 q2 h2):=Zh Η
  have xj:n5 q1 h1=n5 q2 h2\/n5 q1 h1=G.J (n5 q2 h2):=by
   obtain⟨k,hk⟩:=aV G.J D2
   have rY:Πm:ce,(G.J^m) (n5 q1 h1)=n5 q1 h1\/(G.J^m) (n5 q1 h1)=G.J (n5 q1 h1):=λm=>by
    induction m with
    |zero=>exact a8 rfl
    |succ m ih=>
     rw[ZU,Zo]
     rcases ih with h|h
     ·exact a5 (by rw[h])
     ·exact a8 (by rw[h,G.Q])
   rcases rY k with h|h
   ·exact a8 (E8 h.symm hk)
   ·exact a5 (by rw[<-hk,h,G.Q])
  rcases xj with he|hr
  ·rw[<-(nX q1 h1).1,<-(nX q2 h2).1,he]
  ·have AL:=(nX q1 h1).2;have AK:=(nX q2 h2).2;rw[hr,G.Q,(nX q2 h2).1]at AL;rw[<-hr,(nX q1 h1).1]at AK;omega
 let n3:nR (G.J.trans G.I)⊕nR G.J⊕nR G.I->ce
  | a3 (a3 q)=>2*e7 q
  | a3 (a4 e)=>
   if h:n6 e then 2*e7 (choose h)-1
   else 2*e7 (V G.I e.out)+1
  | a4 u=>2*e7 (V G.I (G.J u.out))+1
 let oc:(t:nR (G.J.trans G.I)⊕nR G.J⊕nR G.I)->t≠ a3 (a3 r0)->l G.D
  | a3 (a3 q),rc=>l.cm (n5 q (λh=>rc (by simp[h])))
  | a3 (a4 e),_=>
   if h:n6 e then
    l.mc (G.J (n5 (choose h) (Z0 h).1))
   else l.mc e.out
  | a4 u,_=>l.vc (G.J u.out)
 have tC:Πx y:G.D,V G.J x=V G.J y->x=y\/x=G.J y:=λx y h=>by
  obtain⟨k,hk⟩:=aV G.J (Zh h)
  have rY:Πm:ce,(G.J^m) x=x\/(G.J^m) x=G.J x:=λm=>by
   induction m with
   |zero=>exact a8 rfl
   |succ m ih=>
    rw[ZU,Zo]
    rcases ih with h'|h'
    ·exact a5 (by rw[h'])
    ·exact a8 (by rw[h',G.Q])
  rcases rY k with h'|h'
  ·exact a8 (E8 h'.symm hk)
  ·exact a5 (by rw[<-hk,h',G.Q])
 let T:Aa B:=
  { o:=oL
    ah:=λv=>n3 (C v)
    ar:=λv hv=>oc (C v) (λhe=>hv (oi (he.trans st.symm)))
    j:=by rw[st];simp[n3,e7,aT]
    ay:=λv hv=>by
     apply oi
     have rc:C v≠ a3 (a3 r0):=λhe=>hv (oi (he.trans st.symm));change bV G (oc (C v) rc)=C v;generalize C v=tv at rc⊢
     cases tv with
     |inl u=>simp[oc,bV,G.Q,V,Zi]
     |inr s=>
      cases s with
      |inl e=>
       dsimp only[oc];split_ifs with hm
       ·have pn:=(Z0 hm).2
        simp only[bV];have:V G.J (G.J (n5 (choose hm) (Z0 hm).1))=V G.J (n5 (choose hm) (Z0 hm).1):=Zg (Zl ⟨(1:fV),by simp⟩);rw[this,pn]
       ·simp[bV,V,Zi]
      |inr q=>have hq:q≠r0:=λh=>rc (by simp[h]);simp[oc,bV,(nX q hq).1]
    i:=λv hv=>by
     have rc:C v≠ a3 (a3 r0):=λhe=>hv (oi (he.trans st.symm));change n3 (bV G (B.J (oc (C v) rc)))+1=n3 (C v);generalize C v=tv at rc⊢
     cases tv with
     |inl u=>
      have hf:V G.I (G.I (G.J u.out))=V G.I (G.J u.out):=Zg (Zl ⟨(1:fV),by simp⟩);change n3 (a3 (a3 (V G.I (G.I (G.J u.out)))))+1=2*e7 (V G.I (G.J u.out))+1;rw[hf]
     |inr s=>
      cases s with
      |inl e=>
       dsimp only[oc,n3];split_ifs with hm
       ·have pn:=(nX (choose hm) (Z0 hm).1).2;have hq:=(Z0 hm).1;have nZ:0< e7 (choose hm):=jD λh=>hq (W (qN G Y r0 _) h);change n3 (a3 (a3 (V G.I (G.J (n5 (choose hm) (Z0 hm).1)))))+1=2*e7 (choose hm)-1;dsimp only[n3];omega
       ·change n3 (a3 (a3 (V G.I e.out)))+1=2*e7 (V G.I e.out)+1;rfl
      |inr q=>
       have hq:q≠r0:=λh=>rc (by simp[h]);have hm:n6 (V G.J (n5 q hq)):=⟨q,hq,rfl⟩;change n3 (a3 (a4 (V G.J (n5 q hq))))+1=2*e7 q;dsimp only[n3];rw[dif_pos hm];have Dz:choose hm=q:=pA (Z0 hm).1 hq (Z0 hm).2;rw[Dz];have nZ:0< e7 q:=jD λh=>hq (W (qN G Y r0 _) h)
       omega}
 refine⟨T,rfl,?_⟩
 have nY:Π(v:nR (vO B)) (hv:v≠oL),C (T.nS v)=bV G (B.J (oc (C v) (λhe=>hv (oi (he.trans st.symm))))):=λv hv=>by
  simp only[Aa.nS,dif_neg hv,T,C];rfl
 have oA:Π{wi wl} (h:wi=wl) sk sd,oc wi sk=oc wl sd:=by rintro _ _ rfl _ _;rfl
 have CW:Πd:ce,Πv:nR (vO B),T.ah v<=d->((T.aj v).filter (λu=>match bV G u.out with|a3 (a3 q)=>q≠r0|_=>fz)).length<=
  (match C v with
   |a3 (a3 q)=>e7 q
   |a3 (a4 e)=>
    if h:n6 e then e7 (choose h)-1
    else e7 (V G.I e.out)
   |a4 u=>e7 (V G.I (G.J u.out))):=by
  have pI:Πv:nR (vO B),T.aj v=v::if hv:v=oL then[] else T.aj (T.nS v):=by
   intro v;unfold Aa.aj
   by_cases hv:v=oL
   ·subst hv;rw[show T.ah oL=0 from T.j];simp
   ·have hd:T.ah (T.nS v)+1=T.ah v:=by
     have:=T.aG hv;omega
    rw[dif_neg hv,<-hd,ae.range_succ_eq_map,ZY,Ka];simp only[m3,id_eq,g6,Function.iterate_succ_apply]
  intro d;induction d with
  |zero=>intro v hv;have sh:v=oL:=(by by_contra rc;have:=T.aG rc;omega);subst sh;rw[pI,dif_pos rfl];simp[<-n1,st,e7,aT]
  |succ d ih=>
   intro v hv
   by_cases sh:v=oL
   ·subst sh;rw[pI,dif_pos rfl];simp[<-n1,st]
   ·rw[pI,dif_neg sh,ae.filter_cons]
    have AM:T.ah (T.nS v)<=d:=(by have:=T.aG sh;omega);have sr:=ih (T.nS v) AM;have rc:C v≠ a3 (a3 r0):=λhe=>sh (oi (he.trans st.symm));rw[<-n1 v]
    rcases ht:C v with u|e|q
    ·have oX:C (T.nS v)=a3 (a3 (V G.I (G.J u.out))):=by
      rw[nY v sh];rw[oA ht _ (by simp)];change bV G (l.cv (G.I (G.J u.out)))=_;dsimp only[bV];congr 2;exact Zg (Zl ⟨(1:fV),by simp⟩)
     rw[oX]at sr;simpa[ht]using sr
    ·dsimp only
     by_cases hm:n6 e
     ·have oX:C (T.nS v)=a3 (a3 (V G.I (G.J (n5 (choose hm) (Z0 hm).1)))):=by
       rw[nY v sh];rw[oA ht _ (by simp)];dsimp only[oc];rw[dif_pos hm];rfl
      rw[oX]at sr;have hs:=(nX (choose hm) (Z0 hm).1).2;rw[dif_pos hm]at*;simp only[decide_false,j9,↓ kx]at*;omega
     ·have oX:C (T.nS v)=a3 (a3 (V G.I e.out)):=by
       rw[nY v sh];rw[oA ht _ (by simp)];dsimp only[oc];rw[dif_neg hm];rfl
      rw[oX]at sr;rw[dif_neg hm];simpa[ht]using sr
    ·have hq:q≠r0:=λh=>rc (by simp[ht,h]);have nZ:0< e7 q:=jD λh=>hq (W (qN G Y r0 _) h);have sM:n6 (V G.J (n5 q hq)):=⟨q,hq,rfl⟩;have oX:C (T.nS v)=a3 (a4 (V G.J (n5 q hq))):=(by rw[nY v sh];rw[oA ht _ (by simp[hq])];rfl);rw[oX]at sr;dsimp only at sr;rw[dif_pos sM]at sr;have Dz:choose sM=q:=pA (Z0 sM).1 hq (Z0 sM).2;rw[Dz]at sr;simp only[hq,ne_eq,nh,decide_true,↓ kx,ZX]at*;omega
 refine⟨λv=>(CW (T.ah v) v c7).trans ?_,?_⟩
 ·rcases C v with u|e|q
  ·exact oH _
  ·dsimp only;split_ifs with hm
   ·exact E8 (mJ _ _) (oH _)
   ·exact oH _
  ·exact oH _
 ·intro v hv e he
  have ht:C v=a3 (a4 e):= E8 (n1 v) he
  by_cases hm:n6 e
  ·let x:=G.J (n5 (choose hm) (Z0 hm).1)
   refine⟨x,?_,?_⟩
   ·have h1:V G.J x=V G.J (n5 (choose hm) (Z0 hm).1):=Zg (Zl ⟨(1:fV),by simp[x]⟩)
    exact h1.trans (Z0 hm).2
   ·rw[<-n1,nY v hv,oA ht _ (by simp)];dsimp only[oc];rw[dif_pos hm];rfl
  ·refine⟨e.out,Zi e,?_⟩;rw[<-n1,nY v hv,oA ht _ (by simp)];dsimp only[oc];rw[dif_neg hm];rfl
lemma qp {α:Type*}[ad α][cc α]
(σ:a_ α)(a b:α){x y:α}(h:d2 σ x y):let τ:=swap a b*σ
 d2 τ x y\/((d2 τ x a\/d2 τ x b)/\(d2 τ y a\/d2 τ y b)):=by
 intro τ;obtain⟨k,hk⟩:=aV σ h;have hi:Πn:ce,d2 τ x ((σ^n) x)\/((d2 τ x a\/d2 τ x b)/\(d2 τ ((σ^n) x) a\/d2 τ ((σ^n) x) b)):=(by
    intro n;induction n with
     |zero=>exact a8 (Zm _ _)
     |succ n ih=>
      set z:=(σ^n) x;have hh:(σ^(n+1)) x=σ z:=(by rw[ZU,Zo]);rw[hh];by_cases ha:σ z=a
      ·have hg:d2 τ z b:=⟨(1:fV),by simp[τ,ha]⟩;have he:d2 τ (σ z) a:=ha▸Zm _ _;rcases ih with CU| ⟨rP,_⟩
       ·exact a5 ⟨a5 (CU.trans hg),a8 he⟩
       ·exact a5 ⟨rP,a8 he⟩
      ·by_cases hb:σ z=b
       ·have hf:d2 τ z a:=⟨(1:fV),by simp[τ,hb]⟩;have hc:d2 τ (σ z) b:=hb▸Zm _ _;rcases ih with CU| ⟨rP,_⟩
        ·exact a5 ⟨a8 (CU.trans hf),a5 hc⟩
        ·exact a5 ⟨rP,a5 hc⟩
       ·have hd:d2 τ z (σ z):=⟨(1:fV),by simp[τ,Zq ha hb]⟩;rcases ih with CU| ⟨rP,x0⟩
        ·exact a8 (CU.trans hd)
        ·refine a5 ⟨rP,?_⟩;rcases x0 with h'|h'
         ·exact a8 (hd.symm.trans h')
         ·exact a5 (hd.symm.trans h'))
 exact hk▸hi k
lemma qh {α:Type*}[ad α][cc α]
(J I:a_ α)(hi:Πx,J (J x)=x)(hn:Πx,J x≠x)
(d:α)(ht:I d≠J d)(hu:I (J d)≠d)
(hc:¬(I d=d/\I (J d)=J d))
(hp:¬((J.trans I) d=J d/\(J.trans I) (J d)=d))
{x y:α}(h:d2 (J.trans I) x y):let hr:=J.trans I;let v1:=swap d (hr d)*hr;let v2:=swap (J d) (v1 (J d))*v1
 ∃(ok op:DP J d),(ok.1=I d\/ok.1=I (J d))/\(op.1=I d\/op.1=I (J d))/\(d2 v2 x y\/((x=d\/x=J d\/d2 v2 x ok.1\/d2 v2 x op.1)/\(y=d\/y=J d\/d2 v2 y ok.1\/d2 v2 y op.1))):=by
 intro hr v1 v2;have hy:d≠J d:=(hn d).symm;have hA:hr d=I (J d):=rfl;have hB:hr (J d)=I d:=(by simp[hr,Zu,hi]);have hd:hr d≠d:=(by rwa[hA]);have hg:hr (J d)≠J d:=(by rwa[hB]);obtain⟨BI,hs,_,_⟩:=QQ J hr hi hn hd hg hp;have hv:v1 d=d:=(by simp[v1]);have hq:I d≠d->I d≠d/\I d≠J d:=λh1=>⟨h1,ht⟩;have ho:I (J d)≠J d->I (J d)≠d/\I (J d)≠J d:=λh1=>⟨hu,h1⟩;let ok:DP J d:=if h1:I d≠d then ⟨I d,hq h1⟩ else ⟨I (J d),ho (λh2=>hc ⟨W gv h1,h2⟩)⟩;let op:DP J d:=if h2:I (J d)≠J d then ⟨I (J d),ho h2⟩ else ⟨I d,hq (λh1=>hc ⟨h1,W gv h2⟩)⟩;have hh:v1 (J d)=ok.1:=(by
    dsimp[ok];by_cases hw:I d≠d
    ·rw[dif_pos hw];change swap d (hr d) (hr (J d))=I d;rw[hB];exact Zq hw (λh=>hy (nw hr (hB.trans h)).symm)
    ·rw[dif_neg hw];push fg at hw;change swap d (hr d) (hr (J d))=I (J d);rw[hB,hw,M,hA])
 have hl:Πz,d2 v1 z d->z=d:=λz hz=>(by obtain⟨k,hk⟩:=aV v1 hz.symm;have hf:Πn:ce,(v1^n) d=d:=λn=>(by induction n with|zero=>rfl|succ n ih=>rw[ZU,Zo,ih,hv]);rw[<-hk,hf]);have hj:Πz,d2 v2 z (J d)->z=J d:=λz hz=>(by obtain⟨k,hk⟩:=aV v2 hz.symm;have hf:Πn:ce,(v2^n) (J d)=J d:=λn=>(by induction n with|zero=>rfl|succ n ih=>rw[ZU,Zo,ih,hs]);rw[<-hk,hf]);have hm:Πz,d2 v1 z d\/d2 v1 z (hr d)->z=d\/z=J d\/d2 v2 z ok.1\/d2 v2 z op.1:=λz hz=>(by
    rcases hz with At|De
    ·exact a8 (hl z At)
    ·have hx:hr d=op.1\/hr d=J d:=(by
        dsimp[op];by_cases h2:I (J d)≠J d
        ·left;simp[h2,hA]
        ·right;rw[hA];exact W gv h2)
     rcases hx with he|he
     ·rw[he]at De;rcases qp v1 (J d) (v1 (J d)) De with h'| ⟨h1,_⟩
      ·exact a5 (a5 (a5 h'))
      ·rcases h1 with xU|El
       ·exact a5 (a8 (hj z xU))
       ·exact a5 (a5 (a8 (hh▸El)))
     ·rw[he]at De;rcases qp v1 (J d) (v1 (J d)) De with h'| ⟨h1,_⟩
      ·exact a5 (a8 (hj z h'))
      ·rcases h1 with xU|El
       ·exact a5 (a8 (hj z xU))
       ·exact a5 (a5 (a8 (hh▸El))))
 refine⟨ok,op,by dsimp[ok];split_ifs<;>simp,by dsimp[op];split_ifs<;>simp,?_⟩;rcases qp hr d (hr d) h with h1| ⟨C7,u5⟩
 ·rcases qp v1 (J d) (v1 (J d)) h1 with h2| ⟨uC,Ax⟩
  ·exact a8 h2
  ·refine a5 ⟨?_,?_⟩
   ·rcases uC with ha|hb;exact a5 (a8 (hj x ha));exact a5 (a5 (a8 (hh▸hb)))
   ·rcases Ax with ha|hb;exact a5 (a8 (hj y ha));exact a5 (a5 (a8 (hh▸hb)))
 ·exact a5 ⟨hm x C7,hm y u5⟩
lemma QL {T:ac F}{l:ae F}(h:iF T l):iF T ((nG l).map (·⁻¹)):=λx hx=>by
 rcases W d1 hx with ⟨y,hy,rfl⟩
 rcases h y (W ae.mem_reverse hy)with ⟨r,hr,g,rfl|rfl⟩
 ·exact⟨r,hr,g,a5 (by group)⟩
 ·exact⟨r,hr,g,a8 (by group)⟩
lemma QK (l:ae F):nF ((nG l).map (·⁻¹))=(nF l)⁻¹:=by
 induction l with
  |nil=>simp
  |cons a as ih=>rw[Kp,ZZ,lU,Kq,lP,iG,ih,kk]
lemma SP.inv {T:ac F}{w:F}{k:ce}{ws:ae F}
(h:SP T w k ws):SP T (K w) k ((nG ws).map (·⁻¹)):=λfs cg pj=>by
 let gs:=(nG fs).map λl=>(nG l).map (·⁻¹);have ha:O gs=O ws:=by simpa[gs]using cg
 obtain⟨l,he,hd,hc⟩:=h gs ha λi hi=>by
  have hg:O ws-1-i< O ((nG ws).map (·⁻¹)):=(by simp;omega);obtain⟨hf,hp⟩:=pj (O ws-1-i) hg
  have hb:gs[i]'(by omega)=(nG (fs[O ws-1-i]'(by omega))).map (·⁻¹):=by
   simp only[gs,Kg,Km]
   congr 1;simp only[show O fs=O ws by simpa using cg]
  rw[hb];refine⟨QL hf,?_⟩
  rw[QK,hp];simp only[Kg,Km,inv_inv];congr 1;omega
 refine⟨(nG l).map (·⁻¹),QL he,by rw[QK,hd],?_⟩
 rw[ZV,Ko,hc];congr 1;simp only[gs,Ka,g6,ZV,Ko];rw[md,ae.sum_reverse]
lemma SP.H {T:ac F}{w u:F}{DY DX:ce}{nU nV:ae F}
(h1:SP T w DY (u::nU))(h2:SP T u DX nV):SP T w (DY+DX) (nV++nU):=λfs cg pj=>by
 have hb:O (fs.take (O nV))=O nV:=(by simp[jI];rw[ZW]at cg;omega);have ha:O (fs.drop (O nV))=O nU:=by simp[kd];rw[ZW]at cg;omega
 obtain⟨lu,hd,he,hk⟩:=h2 (fs.take (O nV)) hb λi hi=>by
  have:=pj i (by rw[ZW];omega);simpa[l3,Kk hi]using this
 obtain⟨l,hf,hl,hh⟩:=h1 (lu::fs.drop (O nV)) (by simp[ha]) λi hi=>by
  cases i with
  |zero=>exact ⟨hd,he⟩
  |succ j=>
   have hj:j< O (fs.drop (O nV)):=(by rw[ZX]at hi;omega);have hg:j< O nU:=ha▸hj;have hc:=pj (O nV+j) (by rw[ZW];omega);refine⟨by simpa[m8,kW]using hc.1,?_⟩
   have hm:=hc.2;simp only[m8,kW];have hr:(nV++nU)[O nV+j]'(by rw[ZW];omega)=nU[j]'hg:=(by rw[z (lZ _ _)];congr 1;omega);exact hm.trans hr
 refine⟨l,hf,hl,?_⟩
 rw[hh];simp only[ZY,Ki,hk]
 have r4:(fs.map O).sum=((fs.take (O nV)).map O).sum+((fs.drop (O nV)).map O).sum:=by
  rw[<-Kh,<-ZZ,jA]
 omega
lemma SP.dP {T:ac F}{w:F}{k:ce}{nU nV:ae F}
(h:SP T w k (nU++nV)):SP T w k (nV++nU):=λfs cg pj=>by
 let f2:=fs.take (O nV);let f1:=fs.drop (O nV);have hf:O f2=O nV:=(by simp[f2,jI];rw[ZW]at cg;omega);have hh:O f1=O nU:=by simp[f1,kd];rw[ZW]at cg;omega
 obtain⟨l,hc,he,hd⟩:=h (f1++f2) (by simp[hh,hf]) λi hi=>by
  by_cases h1:i< O nU
  ·have:=pj (O nV+i) (by rw[ZW];omega)
   have hb:(nU++nV)[i]'hi=nU[i]'h1:=Kk h1;have ha:(nV++nU)[O nV+i]'(by rw[ZW];omega)=nU[i]'h1:=by rw[z (lZ _ _)];congr 1;omega
   have hg:(f1++f2)[i]'(by rw[ZW,hh,hf];rw[ZW]at hi;omega)=fs[O nV+i]'(by rw[ZW]at cg;omega):=by
    rw[Kk (show i< O f1 by omega)];simp[f1,kW]
   exact⟨by rw[hg];exact this.1,by rw[hg,hb,<-ha];exact this.2⟩
  ·have h2:i-O nU< O nV:=by rw[ZW]at hi;omega
   have:=pj (i-O nU) (by rw[ZW];omega);have hb:(nU++nV)[i]'hi=nV[i-O nU]'h2:=z (by omega:O nU<=i);have ha:(nV++nU)[i-O nU]'(by rw[ZW];omega)=nV[i-O nU]'h2:=Kk h2;have hg:(f1++f2)[i]'(by rw[ZW,hh,hf];rw[ZW]at hi;omega)=fs[i-O nU]'(by rw[ZW]at cg;omega):=(by rw[z (by omega:O f1<=i)];simp only[f2,l3,hh]);exact⟨by rw[hg];exact this.1,by rw[hg,hb,<-ha];exact this.2⟩
 refine⟨l,hc,he,?_⟩
 rw[hd,ZZ,Kh];have Ca:(fs.map O).sum=(f2.map O).sum+(f1.map O).sum:=(by rw[<-Kh,<-ZZ,jA]);omega
lemma SP.cl {T:ac F}{w u u':F}{k:ce}{ws:ae F}
(h:SP T w k (u::ws))(hc:∃g:F,u'=g*u*K g):SP T w k (u'::ws):=by obtain⟨g,rfl⟩:=hc;have:=h.H ((SP.aC T (g*u*K g)).dZ (K g)|>.i ⟨1,by group⟩);simpa using this
structure Ac (T:ac F)(L:ce) extends Ad where
 t:D->S
 C:Πx,t (J x)=iL (t x)
 o:D
 e:nR I
 Y:nC J I=1
 ak:X I+X (J.trans I)=a6 D/2+2
 E:Πx:D,¬(d2 I) x o->V I x≠e->fN I x=L/\iF T [fW I t x]
lemma qo {α:Type*}[ad α][cc α]
(σ:a_ α){d r:α}(hd:σ d=d)(hr:σ r=r)
(a b:{ x:α//x≠d/\x≠r}):d2 (rF σ hd hr) a b↔d2 σ a.1 b.1:=by
 have ha:Πx:{x:α//x≠d/\x≠r},(rF σ hd hr x).1=σ x.1:=λ_=>rfl;constructor
 ·intro he;obtain⟨n,hn⟩:=aV (rF σ hd hr) he;have hp:Πm:ce,(((rF σ hd hr)^m) a).1=(σ^m) a.1:=λm=>(by
     induction m with
      |zero=>rfl
      |succ m ih=>rw[ZU,Zo,ha,ih,ZU,Zo])
  exact⟨(n:fV),by rw[d3,<-hp,hn]⟩
 ·intro he;obtain⟨n,hn⟩:=aV σ he;have hi:Πm:ce,∃y:{ x:α//x≠d/\x≠r},y.1=(σ^m) a.1/\ d2 (rF σ hd hr) a y:=λm=>(by
     induction m with
      |zero=>exact ⟨a,rfl,Zm _ _⟩
      |succ m ih=>obtain⟨y,hb,hc⟩:=ih;exact⟨rF σ hd hr y,by rw[ha,hb,ZU,Zo],hc.trans ⟨(1:fV),by simp⟩⟩)
  obtain⟨y,hb,hc⟩:=hi n;exact(Zx (hb.trans hn):y=b)▸hc
namespace Ac
variable {T:ac F} {L:ce}
def fS (G:Ad)(A:ac (nR G.I)):ac G.D:=b4.filter λd=>V G.I d∉A/\V G.I (G.J d)∈A
def OA (G:Ad)(A:ac (nR G.I))(nD nT:nR G.I):Prop:=nD∉A/\nT∉A/\∃v6 xn:G.D,V G.I v6=nD/\V G.I xn=nT/\(xn=G.J v6\/d2 (G.J.trans G.I) v6 xn)
def OC (G:Ad)(A:ac (nR G.I))(r:G.D):Prop:=Πq:nR G.I,q∉A->c0 (OA G A) (V G.I r) q
lemma qX {G:Ad}{A:ac (nR G.I)}{r:G.D}
(Y:OC G A r){q:nR G.I}(hh:q∉A)(hd:q≠V G.I r):∃v6 xn:G.D,d2 G.I v6 r/\V G.I xn∉A/\V G.I xn≠V G.I r/\(xn=G.J v6\/d2 (G.J.trans G.I) v6 xn):=by
 have hg:Πa b:nR G.I,c0 (OA G A) a b->a=V G.I r->b≠V G.I r->∃v6 xn:G.D,d2 G.I v6 r/\V G.I xn∉A/\V G.I xn≠V G.I r/\ (xn=G.J v6\/d2 (G.J.trans G.I) v6 xn):=(by
    intro a b h;induction h with
     |refl=>intro ha hb;exact absurd ha hb
     | @tail m c _ oW ih=>
      intro ha hc;by_cases hm:m=V G.I r
      ·obtain⟨_,Ck,v6,xn,hf,he,E⟩:=oW;exact⟨v6,xn,Zh (E8 hf hm:V G.I v6=V G.I r),by rwa[he],by rwa[he],E⟩
      ·exact ih ha hm)
 exact hg (V G.I r) q (Y q hh) rfl hd
def dX (M:P T L):Ac T L where
 toAd:=M.toAd;t:=M.t;C:=M.C
 o:=M.H;e:=V M.I M.H
 Y:=M.Y;ak:=M.ak
 E:=λx hx _=>M.ax x hx
def eK (S:Ac T L)(A:ac (nR S.I))
(hl:S.e=V S.I S.o)
(hb:V S.I S.o∉A)
(hf:Πq:nR S.I,q∉A->q=V S.I S.o)
(ha:Πd:S.D,d2 S.I d S.o->¬(d2 S.I) (S.J d) S.o):{ M:P T L//M.nO=N A/\M.an=fW S.I S.t S.o/\M.ao<=N (fS S.toAd A)}:=by
 let M:P T L:={D:=S.D,J:=S.J,I:=S.I,Q:=S.Q,ab:=S.ab,t:=S.t,C:=S.C,H:=S.o,Y:=S.Y,ak:=S.ak,ax:=λx hx=>S.E x hx (by rw[hl];exact λh=>hx (Zh h))}
 have hg:A=b4.erase (V S.I S.o):=(by ext q;simp only[b9,b6,lC];exact⟨λhq Η=>hb (Η▸hq),λrc=>by by_contra hk;exact rc (hf q hk)⟩);have he:M.nO=N A:=(by have h1:=M.ag;have h2:N A+1=X S.I:=(by rw[hg,f6 (b6 _),c6];have:0< a6 (nR S.I):= R d8 ⟨V S.I S.o⟩;unfold X;omega);change M.nO+1=X S.I at h1;omega);have hc:M.ao<=N (fS S.toAd A):=(by have hi:nI (fL S.I S.o)⊆fS S.toAd A:=λd hd=>(by have hj:d2 S.I d S.o:=(W (aq S.I S.o d) (W gL hd)).symm;refine R a7 ⟨b6 d,by rw[show V S.I d=V S.I S.o from Zg hj];exact hb,?_⟩;by_contra hk;exact ha d hj (Zh (hf _ hk)));have hh:=c8 hi;rw[Ks (bL S.I S.o),bd]at hh;exact hh);exact⟨M,he,rfl,hc⟩
lemma Qz {F' C' F0 C0:ce}(ha:0<F0)
(h:(F'<F0/\C'<=C0)\/(F'=F0/\C'<C0)):F'*(C'+1)+C'<F0*(C0+1)+C0:=by
 rcases h with ⟨hF,hC⟩| ⟨hF,hC⟩
 ·have h1:=g5 F' (jd hC 1);have h2:(F'+1)*(C0+1)<=F0*(C0+1):=kJ _ hF;rw[add_mul,one_mul]at h2;omega
 ·rw[hF];have:=ce.mul_lt_mul_of_pos_left (ce.add_lt_add_right hC 1) ha;omega
private lemma QE (a b c:F):b*c=K a*(a*b)*a*(K a*c):=by group
private lemma u (w0 w2 ld g1 g2:F):g2*w2*K g2=g2*((K ld*g1)*K w0*K (K ld*g1)*(K ld*(g1*w0*K g1)*ld*w2))*K g2:=by group
private lemma n (g x:F):x=K g*(g*x*K g)*K (K g):=by group
private lemma b (g1 g0 ld w0 w2:F):g1*w0*K g1=(g1*K g0*ld)*((K ld*(g0*w0*K g0)*ld*w2)*K w2)*K (g1*K g0*ld):=by group
private lemma a (g0 ld w0 w2:F):K w2*((K ld*g0)*K w0*K (K ld*g0))=K (K ld*(g0*w0*K g0)*ld*w2):=by group
private lemma q {T:ac F}{α:Type}[ad α][cc α]
(A:ac α)(q0 q2 qb:α)(F0 F':ce)(hf:F0=a6 α)(zA:F'+1=F0)
(ht:q0∉A)(hu:q2∉A)(hs:qb∉A)(ho:q2≠q0)
(w0 w1 w2 w3 wb wz ld:F)(tail:ae F)
(hb:w3=K ld*w1*ld*w2)
(ha:∃g1:F,w1=g1*w0*K g1)
(p p':Prop)[fY p][fY p'](hi:p↔q0=qb)
(hr:SP T wz (F'-1-N A-if p' then 0 else 1)
  ((if p' then[] else[K w3])++tail))
(hd:q2=qb->p'/\¬p/\(∃g2,wb=g2*w2*K g2)/\(∃g3,wz=g3*w3*K g3))
(hg:q2≠qb->(p'↔p)/\iF T [w2]/\(p->∃g1 g3,wb=g1*w0*K g1/\wz=g3*w3*K g3)/\(¬p->∃c,wz=c*wb*K c)):
 SP T wb (F0-1-N A-if p then 0 else 1)
  ((if p then[] else[K w0])++tail):=by
 subst hf;obtain⟨g0,hy⟩:=ha;by_cases hw:q2=qb
 ·obtain⟨hC,hE,⟨g2,hD⟩,⟨g3,hF⟩⟩:=hd hw;simp only[if_pos hC,f8,ib]at hr;simp only[b3 hE,kK];have hx:SP T w3 (a6 α-1-N A-1) tail:=(by have hh:=hr.i (w':=w3) ⟨K g3,by rw[hF];exact n _ _⟩;rwa[show F'-1-N A=a6 α-1-N A-1 by omega]at hh);have hG:=((SP.aC T (K w0)).dZ (K ld*g0)).ei hx;rw[kn,kK]at hG;exact hG.i (w':=wb) ⟨g2,by rw[hD,hb,hy];exact u _ _ _ _ _⟩
 ·obtain⟨hj,hn,hI,hA⟩:=hg hw;rw[show (if p' then([]:ae F)else[K w3])=if p then[] else[K w3] by by_cases h:p<;>simp[h,hj]]at hr;rw[show (if p' then(0:ce)else 1)=if p then 0 else 1 by by_cases h:p<;>simp[h,hj]]at hr;by_cases hp:p
  ·simp only[if_pos hp,f8,ib]at hr⊢;have hl:N A+2<=a6 α:=(by have h1:=c8 (show insert q0 (insert q2 A)⊆ b4 from jL _);rw[it (by simp[ho.symm,ht]),it hu,c6]at h1;exact h1);obtain⟨g1,g3,hB,hF⟩:=hI hp;have hx:=(hr.i (w':=w3) ⟨K g3,by rw[hF];exact n _ _⟩).ei (SP.j (QN hn));rw[k6,show F'-1-N A+1=a6 α-1-N A by omega]at hx;exact hx.i (w':=wb) ⟨g1*K g0*ld,by rw[hB,hb,hy];exact b _ _ _ _ _⟩
  ·simp only[b3 hp,kK]at hr⊢;have he:qb≠q0:=λh=>hp (R hi h.symm);have hl:N A+3<=a6 α:=(by have hk:({q0,q2,qb}:ac α)⊆ b4\A:=(by intro z hz;simp only[mem_sdiff,b6,gV];rcases W iV hz with rfl|Df;exact ht;rcases W iV Df with rfl|Eo;exact hu;exact(W j7 Eo)▸hs);have hH:=c8 hk;have hv:N ({q0,q2,qb}:ac α)=3:=(by rw[it (by simp[ho.symm,he.symm]),it (by simp[hw]),card_singleton]);rw[hv,jx (jL A),c6]at hH;omega);have hm:SP T (K w3) 1 [K w0]:=(by have hx:=(SP.aC T (K w0)).dZ (K ld*g0);have h3:K w2*((K ld*g0)*K w0*K (K ld*g0))=K w3:=(by rw[hb,hy];exact a _ _ _ _);have hJ:=(SP.j (QN hn)).ei hx;rwa[f8,mw,h3]at hJ);have hq:=hr.H hm;rw[show F'-1-N A-1+1=a6 α-1-N A-1 by omega]at hq;obtain⟨c,hc⟩:=hA hp;exact hq.i (w':=wb) ⟨K c,by rw[hc];exact n _ _⟩
lemma H (G:Ad)(A:ac (nR G.I))(o v6:G.D)
(h5:d2 G.I v6 o)
(hP:G.I v6≠G.J v6)(hW:G.I (G.J v6)≠v6)
(hF:¬(G.I v6=v6/\G.I (G.J v6)=G.J v6))
(hI:¬((G.J.trans G.I) v6=G.J v6/\(G.J.trans G.I) (G.J v6)=v6))
(hB:V G.I o∉A)(hS:V G.I (G.J v6)∉A)
(hD:OC G A o)
(or:a_ (DP G.J v6))(nA:a_ (DP G.J v6))
(hl:Πx:DP G.J v6,(or x).1=G.J x.1)
(hb:Πx,or (or x)=x)(hh:Πx,or x≠x)
(v2:a_ G.D)
(ho:v2=swap (G.J v6) ((swap v6 ((G.J.trans G.I) v6)*(G.J.trans G.I)) (G.J v6))*(swap v6 ((G.J.trans G.I) v6)*(G.J.trans G.I)))
(hU:v2 v6=v6)(hM:v2 (G.J v6)=G.J v6)
(hg:or.trans nA=rF v2 hU hM)
(C4:DP G.J v6)
(hc:Πx:DP G.J v6,d2 nA x C4↔d2 G.I x.1 v6\/d2 G.I x.1 (G.J v6))
(eQ:nR G.I->nR nA)
(hC:Π(u:G.D) (h:u≠v6/\u≠G.J v6),eQ (V G.I u)=V nA ⟨u,h⟩)
(hp:Πy:G.D,y=v6\/y=G.J v6->eQ (V G.I y)=V nA C4)
(hd:Πa b:nR G.I,a≠V G.I v6->a≠V G.I (G.J v6)->eQ a=eQ b->a=b)
(hj:jB eQ)
(A':ac (nR nA))(hn:A'=A.image eQ)
(hm:V nA C4∉A'):let G':Ad:={ D:=DP G.J v6,J:=or,I:=nA,Q:=hb,ab:=hh}
 OC G' A' C4:=by
 intro G';subst ho hn;have hE:V G.I v6=V G.I o:=Zg h5;have hA:Πz,d2 (swap (G.J v6) ((swap v6 ((G.J.trans G.I) v6)*(G.J.trans G.I)) (G.J v6))*(swap v6 ((G.J.trans G.I) v6)*(G.J.trans G.I))) z v6\/d2 (swap (G.J v6) ((swap v6 ((G.J.trans G.I) v6)*(G.J.trans G.I)) (G.J v6))*(swap v6 ((G.J.trans G.I) v6)*(G.J.trans G.I))) z (G.J v6)->z=v6\/z=G.J v6:=λz hz=>(by
    rcases hz with h1|h2
    ·left;obtain⟨k,hk⟩:=aV _ h1.symm;have hf:Πn:ce,((swap (G.J v6) ((swap v6 ((G.J.trans G.I) v6)*(G.J.trans G.I)) (G.J v6))*(swap v6 ((G.J.trans G.I) v6)*(G.J.trans G.I)))^n) v6=v6:=λn=>(by induction n with|zero=>rfl|succ n sr=>rw[ZU,Zo,sr,hU]);rw[<-hk,hf]
    ·right;obtain⟨k,hk⟩:=aV _ h2.symm;have hf:Πn:ce,((swap (G.J v6) ((swap v6 ((G.J.trans G.I) v6)*(G.J.trans G.I)) (G.J v6))*(swap v6 ((G.J.trans G.I) v6)*(G.J.trans G.I)))^n) (G.J v6)=G.J v6:=λn=>(by induction n with|zero=>rfl|succ n sr=>rw[ZU,Zo,sr,hM]);rw[<-hk,hf])
 have hq:Πu:DP G.J v6,(u.1=G.I v6\/u.1=G.I (G.J v6))->V nA u=V nA C4:=λu hu=>Zg (R (hc u) (hu.imp (λh=>by rw[h];exact Zl ⟨(1:fV),by simp⟩) (λh=>by rw[h];exact Zl ⟨(1:fV),by simp⟩)));have ht:Πa b:DP G.J v6,d2 (swap (G.J v6) ((swap v6 ((G.J.trans G.I) v6)*(G.J.trans G.I)) (G.J v6))*(swap v6 ((G.J.trans G.I) v6)*(G.J.trans G.I))) a.1 b.1->d2 (or.trans nA) a b:=λa b h=>(by rw[hg];exact R (qo _ hU hM a b) h);have hi:Πa:nR G.I,a∉A->eQ a∉A.image eQ:=λa ha h=>ha (by obtain⟨c,yz,oC⟩:=d0.mp h;rwa[<-hd c a (λhe=>hB (hE▸he▸yz)) (λhe=>hS (he▸yz)) oC]);have hG:Πa b:nR G.I,OA G A a b->c0 (OA G' (A.image eQ)) (eQ a) (eQ b):=λa b rQ=>(by
    obtain⟨h6,h9,x,y,hx,hy,hr⟩:=rQ;have hV:eQ a∉A.image eQ:=hi a h6;have hQ:eQ b∉A.image eQ:=hi b h9;rcases hr with rfl|D2
    ·by_cases h7:x≠v6/\x≠G.J v6
     ·have hN:G.J x≠v6/\G.J x≠G.J v6:=⟨λh=>h7.2 (by rw[<-h,G.Q]),λh=>h7.1 (nw G.J h)⟩;have hw:G'.J ⟨x,h7⟩=⟨G.J x,hN⟩:=Zx (hl ⟨x,h7⟩);exact Zb ⟨hV,hQ,⟨x,h7⟩,⟨G.J x,hN⟩,E8 (hC x h7).symm (Zz eQ hx),E8 (hC (G.J x) hN).symm (Zz eQ hy),a8 hw.symm⟩
     ·have hZ:x=v6\/x=G.J v6:=(by by_contra h;push fg at h;exact h7 h);have hH:G.J x=v6\/G.J x=G.J v6:=hZ.elim (λh=>a5 (by rw[h])) (λh=>a8 (by rw[h,G.Q]));rw[<-hx,<-hy,hp x hZ,hp (G.J x) hH]
    ·obtain⟨ok,op,oF,h0,hK⟩:=qh G.J G.I G.Q G.ab v6 hP hW hF hI D2;have hX:=hq ok oF;have hT:=hq op h0;by_cases hY:x≠v6/\x≠G.J v6<;>by_cases hN:y≠v6/\y≠G.J v6
     ·rcases hK with hv| ⟨C7,u5⟩
      ·exact Zb ⟨hV,hQ,⟨x,hY⟩,⟨y,hN⟩,E8 (hC x hY).symm (Zz eQ hx),E8 (hC y hN).symm (Zz eQ hy),a5 (ht _ _ hv)⟩
      ·have s1:OA G' (A.image eQ) (eQ a) (V nA C4):=(by
          rcases C7 with h1|h2|h3|h4
          ·exact absurd h1 hY.1
          ·exact absurd h2 hY.2
          ·exact⟨hV,hm,⟨x,hY⟩,ok,E8 (hC x hY).symm (Zz eQ hx),hX,a5 (ht _ _ h3)⟩
          ·exact⟨hV,hm,⟨x,hY⟩,op,E8 (hC x hY).symm (Zz eQ hx),hT,a5 (ht _ _ h4)⟩)
       have s2:OA G' (A.image eQ) (V nA C4) (eQ b):=(by
          rcases u5 with h1|h2|h3|h4
          ·exact absurd h1 hN.1
          ·exact absurd h2 hN.2
          ·exact⟨hm,hQ,ok,⟨y,hN⟩,hX,E8 (hC y hN).symm (Zz eQ hy),a5 (ht _ _ h3.symm)⟩
          ·exact⟨hm,hQ,op,⟨y,hN⟩,hT,E8 (hC y hN).symm (Zz eQ hy),a5 (ht _ _ h4.symm)⟩)
       exact(Zb s1).tail s2
     ·have hO:y=v6\/y=G.J v6:=(by by_contra h;push fg at h;exact hN h);rw[<-hy,hp y hO];rcases hK with hv| ⟨C7,_⟩
      ·exfalso;rcases hA x (hO.elim (λh=>a8 (h▸hv)) (λh=>a5 (h▸hv)))with h1|h2
       ·exact hY.1 h1
       ·exact hY.2 h2
      ·rcases C7 with h1|h2|h3|h4
       ·exact absurd h1 hY.1
       ·exact absurd h2 hY.2
       ·exact Zb ⟨hV,hm,⟨x,hY⟩,ok,E8 (hC x hY).symm (Zz eQ hx),hX,a5 (ht _ _ h3)⟩
       ·exact Zb ⟨hV,hm,⟨x,hY⟩,op,E8 (hC x hY).symm (Zz eQ hx),hT,a5 (ht _ _ h4)⟩
     ·have hZ:x=v6\/x=G.J v6:=(by by_contra h;push fg at h;exact hY h);rw[<-hx,hp x hZ];rcases hK with hv| ⟨_,u5⟩
      ·exfalso;rcases hA y (hZ.elim (λh=>a8 (h▸hv.symm)) (λh=>a5 (h▸hv.symm)))with h1|h2
       ·exact hN.1 h1
       ·exact hN.2 h2
      ·rcases u5 with h1|h2|h3|h4
       ·exact absurd h1 hN.1
       ·exact absurd h2 hN.2
       ·exact Zb ⟨hm,hQ,ok,⟨y,hN⟩,hX,E8 (hC y hN).symm (Zz eQ hy),a5 (ht _ _ h3.symm)⟩
       ·exact Zb ⟨hm,hQ,op,⟨y,hN⟩,hT,E8 (hC y hN).symm (Zz eQ hy),a5 (ht _ _ h4.symm)⟩
     ·have hZ:x=v6\/x=G.J v6:=(by by_contra h;push fg at h;exact hY h);have hO:y=v6\/y=G.J v6:=(by by_contra h;push fg at h;exact hN h);rw[<-hx,<-hy,hp x hZ,hp y hO])
 intro q' h8;obtain⟨q0,rfl⟩:=hj q';have hR:q0∉A:=λh=>h8 (R d0 ⟨q0,h,rfl⟩);have hJ:Πa b,c0 (OA G A) a b->c0 (OA G' (A.image eQ)) (eQ a) (eQ b):=λa b h=>(by induction h with|refl=>exact Z9|tail _ hs sr=>exact E8 sr (hG _ _ hs));have hL:eQ (V G.I o)=V nA C4:=(by rw[<-hE];exact hp v6 (a8 rfl));simpa[hL]using hJ _ _ (hD q0 hR)
private lemma fG {m:ce}(S:Ac T L)(A:ac (nR S.I))
(hm:X S.I*(a6 S.D+1)+a6 S.D<=m)
(hG:V S.I S.o∉A)(hI:S.e∉A)(hQ:OC S.toAd A S.o)
(hT:0<X S.I)
(hp:Πd:S.D,d2 S.I d S.o->S.I d≠S.J d)
(v6:S.D)(Γ:d2 S.I v6 S.o)
(h8:V S.I (S.J v6)∉A)(h0:V S.I (S.J v6)≠V S.I S.o)
(hZ:¬(d2 S.I) v6 (S.J v6))
(ih:Πy,y< m->Π(S':Ac T L) (A':ac (nR S'.I)),X S'.I*(a6 S'.D+1)+a6 S'.D<=y->V S'.I S'.o∉A'->S'.e∉A'->OC S'.toAd A' S'.o->
  ∃(Ms:ae (P T L)),(ΠM'∈Ms,1<=M'.nO)/\(Ms.map P.nO).sum=N A'/\(Ms.map P.ao).sum<=N (fS S'.toAd A')/\
   SP T (fW S'.I S'.t S'.e.out)
    (X S'.I-1-N A'-if V S'.I S'.o=S'.e then 0 else 1)
    ((if V S'.I S'.o=S'.e then[] else[K (fW S'.I S'.t S'.o)])++Ms.map P.an)):
 ∃(Ms:ae (P T L)),(ΠM'∈Ms,1<=M'.nO)/\(Ms.map P.nO).sum=N A/\(Ms.map P.ao).sum<=N (fS S.toAd A)/\
  SP T (fW S.I S.t S.e.out)
   (X S.I-1-N A-if V S.I S.o=S.e then 0 else 1)
   ((if V S.I S.o=S.e then[] else[K (fW S.I S.t S.o)])++Ms.map P.an):=by
 classical
 by_cases hN:S.I v6=v6/\S.I (S.J v6)=S.J v6
 ·have sc:Πa b:S.D,(cS S.J S.I).r a b->((a=v6\/a=S.J v6)↔(b=v6\/b=S.J v6)):=λa b yz=>(by
     induction yz with
      |rel u v Φ=>
       rcases Φ with rfl|rfl
       ·constructor<;>rintro (h|h)<;>[exact a5 (h▸rfl);exact a8 (h▸S.Q v6);exact a5 (by rw[<-h,S.Q]);exact a8 (nw S.J h)]
       ·constructor
        ·rintro(rfl|rfl);exact a8 hN.1;exact a5 hN.2
        ·rintro(hv|hv)
         ·left;exact nw S.I (hv.trans hN.1.symm)
         ·right;exact nw S.I (hv.trans hN.2.symm)
      |refl _=>rfl|symm _ _ _ sr=>exact sr.symm|trans _ _ _ _ _ ih1 ih2=>exact E8 ih1 ih2)
  have oC:Πx:S.D,x=v6\/x=S.J v6:=λx=>W (sc v6 x (Zh (W e3 S.Y.le (mC _ _ v6) (mC _ _ x)))) (a8 rfl);have ο:X S.I=2:=(by
     have hM:V S.I v6≠V S.I (S.J v6):=λh=>hZ (Zh h);have hO:(b4:ac (nR S.I))={V S.I v6,V S.I (S.J v6)}:=(by
        ext z;simp only[b6,iV,ZQ,jV];obtain⟨x,rfl⟩:=Zj z;rcases oC x with rfl|rfl
        ·left;rfl
        ·right;rfl)
     unfold X;rw[<-c6,hO,iY hM])
  have oU:A=∅:= R jv λz hz=>(by
     obtain⟨x,rfl⟩:=Zj z;rcases oC x with rfl|rfl
     ·exact hG ((show V S.I x=V S.I S.o from Zg Γ)▸hz)
     ·exact h8 hz)
  have Μ:fL S.I v6=[v6]:=QH S.I [v6] (by simp) (by simp) (by simp) (by simp[hN.1]);have Χ:fL S.I (S.J v6)=[S.J v6]:=QH S.I [S.J v6] (by simp) (by simp) (by simp) (by simp[hN.2]);have hD:fW S.I S.t (S.J v6)=K (fW S.I S.t v6):=(by unfold fW;rw[Μ,Χ];simp[S.C v6,br]);by_cases hl:V S.I S.o=S.e
  ·have hE:iF T [fW S.I S.t (S.J v6)]:=(S.E (S.J v6) (λh=>h0 (Zg h)) (λh=>h0 (h.trans hl.symm))).2;have hB:iF T [fW S.I S.t v6]:=(by simpa[hD]using QN hE);refine⟨[],by simp,by simp[oU],by simp,?_⟩;rw[ο,oU,if_pos hl];obtain⟨g,hg⟩:=bq S.I S.t (Γ.trans (Zh (hl.trans (Zi S.e).symm)));rw[show 2-1-N (∅ :ac (nR S.I))-0=1 by simp,if_pos hl,f8,hg];exact SP.j (QP hB g)
  ·have hL:S.e=V S.I (S.J v6):=(by
      obtain⟨x,hx⟩:=Zj S.e;rw[<-hx]at hl⊢;rcases oC x with rfl|rfl
      ·exact absurd (Zg Γ.symm) hl
      ·rfl)
   refine⟨[],by simp,by simp[oU],by simp,?_⟩;rw[ο,oU,b3 hl];obtain⟨g1,pD⟩:=bq S.I S.t Γ.symm;obtain⟨g2,oa⟩:=bq S.I S.t (Zh (E8 hL.symm (Zi S.e).symm));simp only[show 2-1-N (∅ :ac (nR S.I))-1=0 by simp,b3 hl,jo,k6];refine(SP.aC T (K (fW S.I S.t S.o))).i ⟨g2*g1,?_⟩;rw[oa,hD,pD];group
 ·have h5:S.I v6≠S.J v6:=hp v6 Γ;have o6:S.I (S.J v6)≠v6:=λh=>hZ (Zl ⟨(1:fV),by simpa using h⟩);have hV:¬((S.J.trans S.I) v6=S.J v6/\(S.J.trans S.I) (S.J v6)=v6):=λ⟨h1,h2⟩=>hN ⟨by simpa[Zu,S.Q]using h2,h1⟩;obtain⟨CR,h4,hF,C3,DT,hY,hf⟩:=fx S.J S.I S.Q S.ab hZ hN;let Ρ:=S.J.trans S.I;let v1:=swap v6 (Ρ v6)*Ρ;let v2:=swap (S.J v6) (v1 (S.J v6))*v1;let h6:=rR S.J S.Q v6;let hS:=rF v2 CR h4;let hP:=h6.trans hS;have hj:h6.trans hP=hS:=(by ext z;simp[hP,h6,Zu,q8]);obtain⟨sz,og,hA,hu⟩:=QG S.J S.I S.Q S.ab hZ hN hP hf;let wi:=(fL S.I v6).tail;let wl:=(fL S.I (S.J v6)).tail;let sl:DP S.J v6:=⟨nK (wi++wl) sz,og _ (ZH sz)⟩;have ru:nC h6 hP=1:=gD (hY.trans S.Y.le) (R d8 ⟨mC _ _ sl⟩);have hd:Πx:DP S.J v6,d2 hP x sl↔d2 S.I x.1 v6\/d2 S.I x.1 (S.J v6):=λx=>(by
     constructor
     ·intro hx;have hm:x.1∈wi++wl:=(by rw[<-hA];exact Ke (R (aq hP sl x) hx.symm));rcases W f3 hm with h1|h2
      ·exact a8 (W (aq S.I v6 x.1) (by rw[QJ];exact Kf _ h1)).symm
      ·exact a5 (W (aq S.I (S.J v6) x.1) (by rw[QJ];exact Kf _ h2)).symm
     ·intro hx;have hm:x.1∈wi++wl:= R f3 (hx.imp (λh=>(W d_ (by rw[<-QJ];exact R (aq S.I v6 x.1) h.symm)).resolve_left x.2.1) (λh=>(W d_ (by rw[<-QJ];exact R (aq S.I (S.J v6) x.1) h.symm)).resolve_left x.2.2));rw[<-hA]at hm;obtain⟨y,hy,ti⟩:=d1.mp hm;exact(W (aq hP sl x) (Zx ti▸hy)).symm)
  let eQ:nR S.I->nR hP:=c3 (λx=>if hx:x≠v6/\x≠S.J v6 then V hP ⟨x,hx⟩ else V hP sl) λa b yz=>(by
     by_cases ha:a≠v6/\a≠S.J v6
     ·by_cases hb:b≠v6/\b≠S.J v6
      ·simp only[dif_pos ha,dif_pos hb];by_cases h1:d2 S.I a v6
       ·exact Zg ((R (hd ⟨a,ha⟩) (a8 h1)).trans (R (hd ⟨b,hb⟩) (a8 (yz.symm.trans h1))).symm)
       ·by_cases h2:d2 S.I a (S.J v6)
        ·exact Zg ((R (hd ⟨a,ha⟩) (a5 h2)).trans (R (hd ⟨b,hb⟩) (a5 (yz.symm.trans h2))).symm)
        ·have Ω:b∈(fL hP ⟨a,ha⟩).map b7:=(by rw[hu ⟨a,ha⟩ h1 h2];exact R (aq S.I a b) yz);obtain⟨y,hy,oJ⟩:=d1.mp Ω;exact Zg (W (aq hP ⟨a,ha⟩ ⟨b,hb⟩) ((Zx oJ:y=⟨b,hb⟩)▸hy))
      ·simp only[dif_pos ha,dif_neg hb];have h1:d2 S.I a v6\/d2 S.I a (S.J v6):=(by
          by_cases h:b=v6;exact a8 (h▸yz)
          ·have h':b=S.J v6:=(by by_contra hn;exact hb ⟨h,hn⟩);exact a5 (h'▸yz))
       exact Zg (R (hd ⟨a,ha⟩) h1)
     ·by_cases hb:b≠v6/\b≠S.J v6
      ·simp only[dif_neg ha,dif_pos hb];have h1:d2 S.I b v6\/d2 S.I b (S.J v6):=(by
          by_cases h:a=v6;exact a8 (h▸yz.symm)
          ·have h':a=S.J v6:=(by by_contra hn;exact ha ⟨h,hn⟩);exact a5 (h'▸yz.symm))
       exact Zg (R (hd ⟨b,hb⟩) h1).symm
      ·simp only[dif_neg ha,dif_neg hb])
  have hR:V S.I v6=V S.I S.o:=Zg Γ;let A':ac (nR hP):=A.image eQ;have hc:Πa b:nR S.I,a≠V S.I v6->a≠V S.I (S.J v6)->eQ a=eQ b->a=b:=λa b ς p0 Η=>gT a b (λx y C7 uC oh=>by
     have n':x≠v6/\x≠S.J v6:=⟨λh=>C7 (Zz (V S.I) h),λh=>uC (Zz (V S.I) h)⟩;have h1:¬(d2 S.I) x v6:=λh=>C7 (Zg h);have h2:¬(d2 S.I) x (S.J v6):=λh=>uC (Zg h);by_cases oP:y≠v6/\y≠S.J v6
     ·simp only[eQ,i5,dif_pos n',dif_pos oP]at oh;have Dm:y∈fL S.I x:=(by rw[<-hu ⟨x,n'⟩ h1 h2];exact Ke (R (aq hP ⟨x,n'⟩ ⟨y,oP⟩) (Zh oh)));exact Zg (W (aq S.I x y) Dm)
     ·simp only[eQ,i5,dif_pos n',dif_neg oP]at oh;have C9:d2 S.I x v6\/d2 S.I x (S.J v6):=W (hd ⟨x,n'⟩) (Zh oh);exact C9.elim (λhh=>absurd hh h1) (λhh=>absurd hh h2)) ς p0 Η
  have hk:jB eQ:=λq'=>b_ q' λx=>⟨V S.I x.1,dif_pos x.2⟩;have ht:Πx:DP S.J v6,V hP x∈A'↔V S.I x.1∈A:=λx=>(by
     constructor
     ·intro hx;rcases W d0 hx with ⟨a,κ,χ⟩;have ς:a≠V S.I v6:=λh=>hG (hR▸h▸κ);have p0:a≠V S.I (S.J v6):=λh=>h8 (h▸κ);have:eQ (V S.I x.1)=V hP x:=dif_pos x.2;rwa[<-hc a (V S.I x.1) ς p0 (E8 χ this.symm)]
     ·intro hx;exact R d0 ⟨V S.I x.1,hx,dif_pos x.2⟩)
  have ho:N A'=N A:=jz λa ha b hb yz=>hc a b (λh=>hG (hR▸h▸ha)) (λh=>h8 (h▸ha)) yz;let S':Ac T L:=
   { D:=DP S.J v6,J:=h6,I:=hP,Q:=q8 S.J S.Q v6,ab:=Qe S.J S.Q S.ab v6,t:=λx=>S.t x.1,C:=λx=>S.C x.1,o:=sl,e:=eQ S.e,Y:=ru,ak:=by rw[hj];have hg:=S.ak;obtain⟨E0,Bv⟩:=ds S.J S.Q S.ab;change X S.I+X Ρ=a6 S.D/2+2 at hg;change a6 (DP S.J v6)+2=a6 S.D at hF;change X hS=X Ρ at C3;change X hP+1=X S.I at DT;omega
     E:=λx hx AN=>(by have C9:=mt (R (hd x)) hx;push fg at C9;have h9:=hu x C9.1 C9.2;have ov:fN hP x=fN S.I x.1:=(by rw[<-bd hP x,<-bd S.I x.1,<-h9,ZV]);have hw:fW hP (λz=>S.t z.1) x=fW S.I S.t x.1:=(by unfold fW;rw[<-h9,Ka];rfl);rw[ov,hw];exact S.E x.1 (λh=>C9.1 (h.trans Γ.symm)) (λh=>AN (by have h':V hP x=eQ (V S.I x.1):=(show eQ (V S.I x.1)=V hP x from dif_pos x.2).symm;rw[h',h])))}
  have hi:N (fS S'.toAd A')=N (fS S.toAd A):=lj (λx _=>x.1) (λx hx=>by obtain⟨_,h1,h2⟩:=a7.mp hx;have CK:V S.I x.1∉A:=λh=>h1 (R (ht x) h);have CD:V S.I (h6 x).1∈A:=W (ht (h6 x)) h2;exact R a7 ⟨b6 x.1,CK,CD⟩) (λ_ _ _ _ h=>Zx h) (λx hx=>by obtain⟨_,h1,h2⟩:=a7.mp hx;have oF:x≠v6:=λh=>h8 (by rwa[h]at h2);have CF:x≠S.J v6:=λh=>hG (by rw[h,S.Q]at h2;rwa[<-hR]);let xS:DP S.J v6:=⟨x,oF,CF⟩;have CK:V hP xS∉A':=λh=>h1 (W (ht xS) h);have CD:V hP (h6 xS)∈A':=R (ht (h6 xS)) h2;exact⟨xS,R a7 ⟨b6 xS,CK,CD⟩,rfl⟩);have hs:V hP sl∉A':=λh=>(by
     have hh:=W (ht sl) h;rcases W (hd sl) (Zm _ _)with h1|h2
     ·exact hG (hR▸(show V S.I sl.1=V S.I v6 from Zg h1)▸hh)
     ·exact h8 ((show V S.I sl.1=V S.I (S.J v6) from Zg h2)▸hh))
  have hq:eQ S.e∉A':=λh=>hI (by obtain⟨a,κ,χ⟩:=d0.mp h;have ς:a≠V S.I v6:=λhe=>hG (hR▸he▸κ);have p0:a≠V S.I (S.J v6):=λhe=>h8 (he▸κ);rwa[<-hc a S.e ς p0 χ]);have hJ:OC S'.toAd A' sl:=H S.toAd A S.o v6 Γ h5 o6 hN hV hG h8 hQ h6 hP (λ_=>rfl) (q8 S.J S.Q v6) (Qe S.J S.Q S.ab v6) v2 rfl CR h4 hj sl hd eQ (λ_ h=>dif_pos h) (λy hy=>by change(if h:y≠v6/\y≠S.J v6 then V hP ⟨y,h⟩ else V hP sl)=V hP sl;exact dif_neg (λhh=>hy.elim (λh=>hh.1 h) (λh=>hh.2 h))) hc hk A' rfl hs;have hH:X S'.I<X S.I:=(by have h1:X hP+1=X S.I:=DT;change X hP<X S.I;omega);have hC:a6 S'.D<=a6 S.D:=(by have h1:a6 (DP S.J v6)+2=a6 S.D:=hF;change a6 (DP S.J v6)<=a6 S.D;omega);have sv:X S'.I*(a6 S'.D+1)+a6 S'.D< m:=gA (Qz hT (a8 ⟨hH,hC⟩)) hm;obtain⟨Ms,re,n2,oz,h3⟩:=ih _ sv S' A' c7 hs hq hJ;refine⟨Ms,re,by rwa[ho]at n2,by rwa[hi]at oz,?_⟩;have ζ:=fw S.I S.t v6;have ob:fW S.I S.t (S.J v6)=K (a9 [S.t v6])*a9 (wl.map S.t):=(by have:=fw S.I S.t (S.J v6);rwa[S.C v6,br]at this);have υ:fW hP S'.t sl=a9 (wi.map S.t)*a9 (wl.map S.t):=(by unfold fW;have rJ:(fL hP sl).map (λx=>S.t x.1)=(wi++wl).map S.t:=(by rw[<-hA,Ka];rfl);rw[rJ,ZZ,aE]);have hK:fW hP S'.t sl=K (a9 [S.t v6])*fW S.I S.t v6*a9 [S.t v6]*fW S.I S.t (S.J v6):=(by rw[ζ,ob,υ];exact QE _ _ _);rw[ho]at h3;refine q A (V S.I S.o) (V S.I (S.J v6)) S.e (X S.I) (X S'.I) rfl DT hG h8 hI h0 (fW S.I S.t S.o) (fW S.I S.t v6) (fW S.I S.t (S.J v6)) (fW hP S'.t sl) (fW S.I S.t S.e.out) (fW S'.I S'.t S'.e.out) (a9 [S.t v6]) (Ms.map P.an) hK (bq S.I S.t Γ.symm) (V S.I S.o=S.e) (V hP sl=S'.e) kB h3 ?_ ?_
  ·intro Λ;have h7:V hP sl=S'.e:=(by change V hP sl=eQ S.e;rw[<-Λ];exact(show eQ (V S.I (S.J v6))=V hP sl from dif_neg (λhh=>hh.2 rfl)).symm);exact⟨h7,λh=>h0 (E8 Λ h.symm),bq S.I S.t (Zh (E8 Λ (Zi S.e).symm)),bq hP S'.t (Zh (E8 h7 (Zi S'.e).symm))⟩
  ·intro Λ;have hr:V hP sl=S'.e↔V S.I S.o=S.e:=(by
      constructor<;>intro h
      ·obtain⟨x,hx⟩:=Zj S.e;change V hP sl=eQ S.e at h;rw[<-hx]at h⊢;by_cases nL:x≠v6/\x≠S.J v6
       ·simp only[eQ,i5,dif_pos nL]at h;rcases W (hd ⟨x,nL⟩) (Zh h.symm)with h1|h2
        ·exact Zg (Γ.symm.trans h1.symm)
        ·exact absurd (E8 (Zg h2.symm) hx) Λ
       ·rcases(by tauto:x=v6\/x=S.J v6)with rfl|rfl
        ·exact Zg Γ.symm
        ·exact absurd hx Λ
      ·change V hP sl=eQ S.e;rw[<-h,<-hR];change V hP sl=(if h:v6≠v6/\v6≠S.J v6 then V hP ⟨v6,h⟩ else V hP sl);split_ifs with hh;exact absurd rfl hh.1;rfl)
   have hX:iF T [fW S.I S.t (S.J v6)]:=(S.E (S.J v6) (λh=>h0 (Zg h)) Λ).2;refine⟨hr,hX,λDC=>?_,λDC=>?_⟩
   ·obtain⟨g1,pD⟩:=bq S.I S.t (Zh (E8 DC (Zi S.e).symm));obtain⟨g3,CN⟩:=bq hP S'.t (Zh (E8 (R hr DC) (Zi S'.e).symm));exact⟨g1,g3,pD,CN⟩
   ·have hW:d2 S.I S'.e.out.1 S.e.out:=(by have CK:eQ (V S.I S'.e.out.1)=eQ S.e:=(by change(if h:S'.e.out.1≠v6/\S'.e.out.1≠S.J v6 then V hP ⟨S'.e.out.1,h⟩ else V hP sl)=S'.e;exact E8 (dif_pos S'.e.out.2) (Zi S'.e));exact Zh (E8 (hc S.e _ (λh=>DC (E8 hR.symm h.symm)) (gz Λ) CK.symm).symm (Zi S.e).symm));have μ:¬(d2 S.I) S'.e.out.1 v6/\¬(d2 S.I) S'.e.out.1 (S.J v6):=⟨λh=>DC (E8 hR.symm (E8 (Zg h.symm) (E8 (Zg hW) (Zi S.e)))),λh=>Λ (E8 (Zg h.symm) (E8 (Zg hW) (Zi S.e)))⟩;have h9:=hu S'.e.out μ.1 μ.2;have hU:fW hP S'.t S'.e.out=fW S.I S.t S'.e.out.1:=(by unfold fW;rw[<-h9,Ka];rfl);obtain⟨g,hg⟩:=bq S.I S.t hW;exact⟨K g,by rw[hU,hg];exact n _ _⟩
private lemma i {α:Type*}[cc α](r f:a_ α)(a b:α):r.trans (ci.swap a b*f)=ci.swap a b*(r.trans f):=by ext z;rfl
private lemma fF {m:ce}(S:Ac T L)(A:ac (nR S.I))
(hm:X S.I*(a6 S.D+1)+a6 S.D<=m)
(ot:V S.I S.o∉A)(nL:S.e∉A)(rH:OC S.toAd A S.o)
(pV:0<X S.I)
(v6 xn:S.D)(DK:d2 S.I v6 S.o)
(sB:V S.I xn∉A)(ss:V S.I xn≠V S.I S.o)
(ro:¬(d2 S.I) v6 xn)
(D0:d2 (S.J.trans S.I) v6 xn)
(ih:Πy,y< m->Π(S':Ac T L) (A':ac (nR S'.I)),X S'.I*(a6 S'.D+1)+a6 S'.D<=y->V S'.I S'.o∉A'->S'.e∉A'->OC S'.toAd A' S'.o->
  ∃(Ms:ae (P T L)),(ΠM'∈Ms,1<=M'.nO)/\(Ms.map P.nO).sum=N A'/\(Ms.map P.ao).sum<=N (fS S'.toAd A')/\
   SP T (fW S'.I S'.t S'.e.out)
    (X S'.I-1-N A'-if V S'.I S'.o=S'.e then 0 else 1)
    ((if V S'.I S'.o=S'.e then[] else[K (fW S'.I S'.t S'.o)])++Ms.map P.an)):
 ∃(Ms:ae (P T L)),(ΠM'∈Ms,1<=M'.nO)/\(Ms.map P.nO).sum=N A/\(Ms.map P.ao).sum<=N (fS S.toAd A)/\
  SP T (fW S.I S.t S.e.out)
   (X S.I-1-N A-if V S.I S.o=S.e then 0 else 1)
   ((if V S.I S.o=S.e then[] else[K (fW S.I S.t S.o)])++Ms.map P.an):=by
 classical
 let wo:=S.I.symm v6;let nB:=S.I.symm xn;have rM:S.I wo=v6:=Zv _ _;have tb:S.I nB=xn:=Zv _ _;have υ:¬(d2 S.I) wo nB:=λh=>ro (by have h1:d2 S.I v6 wo:=Zl ⟨(1:fV),by simpa using rM⟩;have h2:d2 S.I nB xn:=⟨(1:fV),by simpa using tb⟩;exact(h1.trans h).trans h2);obtain⟨uI,si,CV,tM,sz⟩:=QM S.J S.I S.Q S.ab υ (by rwa[rM,tb]);let wr:=swap v6 xn*S.I;have hI:wr=swap (S.I wo) (S.I nB)*S.I:=(by rw[rM,tb]);rw[<-hI]at uI si CV tM sz;rw[rM,tb]at tM;have xu:nC S.J wr=1:=gD (CV.trans S.Y.le) (R d8 ⟨mC _ _ v6⟩);have hM:Πx:S.D,d2 wr x v6↔d2 S.I x v6\/d2 S.I x xn:=λx=>(by
    constructor
    ·intro hx;have ph:x∈fL wr v6:=R (aq wr v6 x) hx.symm;rw[tM]at ph;exact(W f3 ph).imp (λh=>(W (aq S.I v6 x) h).symm) (λh=>(W (aq S.I xn x) h).symm)
    ·intro hx;have ph:x∈fL wr v6:=(by rw[tM];exact R f3 (hx.imp (λh=>R (aq S.I v6 x) h.symm) (λh=>R (aq S.I xn x) h.symm)));exact(W (aq wr v6 x) ph).symm)
 let eQ:nR S.I->nR wr:=c3 (λx=>V wr x) λa b yz=>(by
    by_cases ha:d2 S.I a v6
    ·exact Zg ((R (hM a) (a8 ha)).trans (R (hM b) (a8 (yz.symm.trans ha))).symm)
    ·by_cases sx:d2 S.I a xn
     ·exact Zg ((R (hM a) (a5 sx)).trans (R (hM b) (a5 (yz.symm.trans sx))).symm)
     ·have Bg:¬(d2 S.I) a wo:=λh=>ha (h.trans ⟨(1:fV),by simpa using rM⟩);have Bh:¬(d2 S.I) a nB:=λh=>sx (h.trans ⟨(1:fV),by simpa using tb⟩);have uF:b∈fL wr a:=(by rw[sz a Bg Bh];exact R (aq S.I a b) yz);exact Zg (W (aq wr a b) uF))
 have hX:jB eQ:=λq'=>b_ q' λx=>⟨V S.I x,rfl⟩;have hB:Πa b:nR S.I,a≠V S.I v6->a≠V S.I xn->eQ a=eQ b->a=b:=λa b u9 sx Η=>gT a b (λx y C7 uC oh=>by have uR:¬(d2 S.I) x v6:=λh=>C7 (Zg h);have ve:¬(d2 S.I) x xn:=λh=>uC (Zg h);have pW:¬(d2 S.I) x wo:=λh=>uR (h.trans ⟨(1:fV),by simpa using rM⟩);have tK:¬(d2 S.I) x nB:=λh=>ve (h.trans ⟨(1:fV),by simpa using tb⟩);have AZ:y∈fL S.I x:=(by rw[<-sz x pW tK];exact R (aq wr x y) (Zh oh));exact Zg (W (aq S.I x y) AZ)) u9 sx Η;let A':ac (nR wr):=A.image eQ;have Dj:V S.I v6=V S.I S.o:=Zg DK;have oP:Πx:S.D,V wr x∈A'↔V S.I x∈A:=λx=>(by
    constructor
    ·intro hx;rcases W d0 hx with ⟨a,uH,yr⟩;have u9:a≠V S.I v6:=λh=>ot (Dj▸h▸uH);have sx:a≠V S.I xn:=λh=>sB (h▸uH);rwa[<-hB a (V S.I x) u9 sx yr]
    ·intro hx;exact R d0 ⟨V S.I x,hx,rfl⟩)
 have hV:N A'=N A:=jz λa ha b hb yz=>(by have u9:a≠V S.I v6:=λh=>ot (Dj▸h▸ha);have sx:a≠V S.I xn:=λh=>sB (h▸ha);exact hB a b u9 sx yz);let S':Ac T L:={D:=S.D,J:=S.J,I:=wr,Q:=S.Q,ab:=S.ab,t:=S.t,C:=S.C,o:=v6,e:=eQ S.e,Y:=xu,ak:=by have:=S.ak;change X wr+X (S.J.trans wr)=a6 S.D/2+2;omega,E:=λx hx tH=>(by have uR:¬(d2 S.I) x v6:=λh=>hx (R (hM x) (a8 h));have ve:¬(d2 S.I) x xn:=λh=>hx (R (hM x) (a5 h));have pW:¬(d2 S.I) x wo:=λh=>uR (h.trans ⟨(1:fV),by simpa using rM⟩);have tK:¬(d2 S.I) x nB:=λh=>ve (h.trans ⟨(1:fV),by simpa using tb⟩);have tc:=sz x pW tK;have vf:fN wr x=fN S.I x:=(by have:=Zz O tc;simpa[bd]using this);have xA:fW wr S.t x=fW S.I S.t x:=(by unfold fW;rw[tc]);rw[vf,xA];exact S.E x (λh=>uR (h.trans DK.symm)) (λh=>tH (by change eQ (V S.I x)=eQ S.e;rw[h])))}
 have hJ:N (fS S'.toAd A')=N (fS S.toAd A):=(by congr 1;ext x;simp only[fS,a7,b6,gV];exact and_congr (ky (oP x)) (oP (S.J x)));have n2:V wr v6∉A':=λh=>ot (Dj▸W (oP v6) h);have CD:eQ S.e∉A':=λh=>nL (by obtain⟨x,hx⟩:=Zj S.e;rw[<-hx]at h⊢;exact W (oP x) h);have oO:OC S'.toAd A' v6:=(by
    have vg:Πa b:nR S.I,OA S.toAd A a b->c0 (OA S'.toAd A') (eQ a) (eQ b):=λa b ⟨uH,xB,ok,op,xC,xD,hr⟩=>(by
       have rp:eQ a∉A':=λh=>uH (by obtain ⟨x,rfl⟩:=Zj a;exact W (oP x) h);have rG:eQ b∉A':=λh=>xB (by obtain ⟨x,rfl⟩:=Zj b;exact W (oP x) h);have wL:V wr ok=eQ a:=(by rw[<-xC];rfl);have wJ:V wr op=eQ b:=(by rw[<-xD];rfl);rcases hr with rfl|Ε
       ·exact Zb ⟨rp,rG,ok,S.J ok,wL,wJ,a8 rfl⟩
       ·have n8:S.J.trans wr=swap v6 xn*(S.J.trans S.I):=i S.J S.I v6 xn;rcases qp (S.J.trans S.I) v6 xn Ε with h1| ⟨x4,x3⟩
        ·exact Zb ⟨rp,rG,ok,op,wL,wJ,a5 (by rwa[n8])⟩
        ·have Ξ:V wr xn=V wr v6:=Zg (R (hM xn) (a5 (Zm _ _)));have xF:OA S'.toAd A' (eQ a) (V wr v6):=(by
            rcases x4 with h'|h'
            ·exact⟨rp,n2,ok,v6,wL,rfl,a5 (by rwa[n8])⟩
            ·exact⟨rp,n2,ok,xn,wL,Ξ,a5 (by rwa[n8])⟩)
         have xo:OA S'.toAd A' (V wr v6) (eQ b):=(by
            rcases x3 with h'|h'
            ·exact⟨n2,rG,v6,op,rfl,wJ,a5 (by rw[n8];exact h'.symm)⟩
            ·exact⟨n2,rG,xn,op,Ξ,wJ,a5 (by rw[n8];exact h'.symm)⟩)
         exact(Zb xF).tail xo)
    intro q' EF;obtain⟨q0,rfl⟩:=hX q';have Bp:q0∉A:=λh=>EF (R d0 ⟨q0,h,rfl⟩);have uS:Πa b,c0 (OA S.toAd A) a b->c0 (OA S'.toAd A') (eQ a) (eQ b):=λa b h=>(by induction h with|refl=>exact Z9|tail _ hs sr=>exact E8 sr (vg _ _ hs));have tJ:eQ (V S.I S.o)=V wr v6:=(by rw[<-Dj];rfl);simpa[tJ]using uS _ _ (rH q0 Bp))
 obtain⟨Ms,uQ,te,xI,rm⟩:=ih _ (gA (Qz pV (a8 ⟨by change X wr<X S.I;omega,c7⟩)) hm) S' A' c7 n2 CD oO;refine⟨Ms,uQ,by rwa[hV]at te,by rwa[hJ]at xI,?_⟩;have A6:fW wr S.t v6=fW S.I S.t v6*fW S.I S.t xn:=(by unfold fW;rw[tM,ZZ,aE]);rw[hV]at rm;refine q A (V S.I S.o) (V S.I xn) S.e (X S.I) (X S'.I) rfl si ot sB nL ss (fW S.I S.t S.o) (fW S.I S.t v6) (fW S.I S.t xn) (fW wr S.t v6) (fW S.I S.t S.e.out) (fW S'.I S'.t S'.e.out) 1 (Ms.map P.an) (by rw[A6];simp) (bq S.I S.t DK.symm) (V S.I S.o=S.e) (V wr v6=S'.e) kB rm ?_ ?_
 ·intro DR;have D3:V wr v6=S'.e:=(by change V wr v6=eQ S.e;rw[<-DR];exact Zg (R (hM xn) (a5 (Zm _ _))).symm);exact⟨D3,λh=>ss (E8 DR h.symm),bq S.I S.t (Zh (E8 DR (Zi S.e).symm)),bq wr S.t (Zh (E8 D3 (Zi S'.e).symm))⟩
 ·intro DR;have oU:V wr v6=S'.e↔V S.I S.o=S.e:=(by
     constructor<;>intro h
     ·obtain⟨x,hx⟩:=Zj S.e;change V wr v6=eQ S.e at h;rw[<-hx]at h⊢;rcases W (hM x) (Zh h).symm with h1|h2
      ·exact Zg (DK.symm.trans h1.symm)
      ·exact absurd (E8 (Zg h2.symm) hx) DR
     ·change V wr v6=eQ S.e;rw[<-h,<-Dj];rfl)
  have Dw:iF T [fW S.I S.t xn]:=(S.E xn (λh=>ss (Zg h)) DR).2;refine⟨oU,Dw,λΚ=>?_,λΚ=>?_⟩
  ·obtain⟨g1,u_⟩:=bq S.I S.t (Zh (E8 Κ (Zi S.e).symm));obtain⟨g3,A8⟩:=bq wr S.t (Zh (E8 (R oU Κ) (Zi S'.e).symm));exact⟨g1,g3,u_,A8⟩
  ·have tO:d2 S.I S'.e.out S.e.out:=(by have h1:eQ (V S.I S'.e.out)=eQ S.e:=Zi S'.e;have wM:S.e≠V S.I v6:=λh=>Κ (Dj.symm.trans h.symm);have wI:S.e≠V S.I xn:=DR.symm;exact Zh ((hB S.e (V S.I S'.e.out) wM wI h1.symm).symm.trans (Zi S.e).symm));have uR:¬(d2 S.I) S'.e.out v6:=λh=>Κ (Dj.symm.trans ((Zg h.symm).trans ((Zg tO).trans (Zi S.e))));have ve:¬(d2 S.I) S'.e.out xn:=λh=>DR ((Zg h.symm).trans ((Zg tO).trans (Zi S.e)));have pW:¬(d2 S.I) S'.e.out wo:=λh=>uR (h.trans ⟨(1:fV),by simpa using rM⟩);have tK:¬(d2 S.I) S'.e.out nB:=λh=>ve (h.trans ⟨(1:fV),by simpa using tb⟩);have tc:=sz S'.e.out pW tK;obtain⟨g,hg⟩:=bq S.I S.t tO;exact⟨K g,by rw[show fW wr S.t S'.e.out=fW S.I S.t S'.e.out by unfold fW;rw[tc],hg];exact n _ _⟩
set_option maxHeartbeats 1000000 in
lemma aQ:
 Π(m:ce) (S:Ac T L) (A:ac (nR S.I)),X S.I*(a6 S.D+1)+a6 S.D<=m->V S.I S.o∉A->S.e∉A->OC S.toAd A S.o->
  ∃(Ms:ae (P T L)),(ΠM'∈Ms,1<=M'.nO)/\(Ms.map P.nO).sum=N A/\(Ms.map P.ao).sum<=N (fS S.toAd A)/\
   SP T (fW S.I S.t S.e.out)
    (X S.I-1-N A-if V S.I S.o=S.e then 0 else 1)
    ((if V S.I S.o=S.e then[] else[K (fW S.I S.t S.o)])++Ms.map P.an):=by
 classical
 intro m;induction m using ik with
 |h m ih=>
  intro S A hm ot nL rH;have pV:0<X S.I:= R d8 ⟨V S.I S.o⟩
  by_cases oC:∃d:S.D,d2 S.I d S.o/\S.I d=S.J d
  ·obtain⟨d,hd,CP⟩:=oC
   by_cases EQ:S.I (S.J d)=d
   ·
    have uJ:Πa b:S.D,(cS S.J S.I).r a b->((a=d\/a=S.J d)↔(b=d\/b=S.J d)):=λa b yz=>by
     induction yz with
     |rel u v Φ=>
      rcases Φ with rfl|rfl
      ·constructor
       ·rintro(rfl|rfl);exact a5 rfl;exact a8 (S.Q d)
       ·rintro(h|h)
        ·right;rw[<-h,S.Q]
        ·left;exact nw S.J h
      ·constructor
       ·rintro(rfl|rfl);exact a5 CP;exact a8 EQ
       ·rintro(hv|hv)
        ·right;exact nw S.I (hv.trans EQ.symm)
        ·left;exact nw S.I (hv.trans CP.symm)
     |refl _=>rfl|symm _ _ _ sr=>exact sr.symm|trans _ _ _ _ _ ih1 ih2=>exact E8 ih1 ih2
    have Eh:X S.I=1:=
     gD (R e3 λnD nT=>gT nD nT λa b=>by
      have tL:Πx:S.D,x=d\/x=S.J d:=λx=>W (uJ d x (Zh (W e3 S.Y.le (mC _ _ d) (mC _ _ x)))) (a8 rfl)
      rcases tL a with rfl|rfl<;>rcases tL b with rfl|rfl
      ·rfl
      ·exact Zg ⟨(1:fV),by simpa using CP⟩
      ·exact Zg (Zl ⟨(1:fV),by simpa using CP⟩)
      ·rfl) pV
    have zm:A=∅:= R jv λq hq=>ot (by rwa[<-e3.mp Eh.le q (V S.I S.o)]);have Κ:V S.I S.o=S.e:=e3.mp Eh.le _ _;have A4:fL S.I d=[d,S.J d]:=QH S.I [d,S.J d] (by simp) (by simp[(S.ab d).symm]) (by simp[CP]) (by simp[EQ])
    have Bt:fW S.I S.t d=1:=by
     unfold fW;rw[A4];simp only[ZY,jo,S.C d];rw[show [S.t d,iL (S.t d)]=[S.t d]++[iL (S.t d)] from rfl,aE,br];group
    have Bj:fW S.I S.t S.e.out=1:=by
     obtain⟨g,hg⟩:=bq S.I S.t
      (Zh (E8 (Zg hd) (E8 Κ (Zi S.e).symm)))
     rw[hg,Bt];group
    refine⟨[],by simp,by simp[zm],by simp,?_⟩
    rw[Eh,zm,if_pos Κ,if_pos Κ,Bj];simpa using SP.fC T
   ·
    obtain⟨tI,s_,sH,uI,si,xu,DW⟩:=fD S.J S.I S.Q S.ab CP EQ
    let oB:=S.J.trans S.I;let v1:=swap d (oB d)*oB;let sp:=rR S.J S.Q d;let oD:=rF v1 tI s_;let wr:=sp.trans oD
    obtain⟨sn,pj,κ,hS,hK⟩:=QR S.J S.I S.Q S.ab CP EQ wr DW
    let up:DP S.J d:=⟨nK (nH (fL S.I (S.J d)).tail) sn,pj _ (ZH sn)⟩
    have hQ:up.1=oB d:=by
     change nK (nH (fL S.I (S.J d)).tail) sn=S.I (S.J d)
     have wZ:3<=O (fL S.I (S.J d)):=by
      have:=Zz O hS;simp only[ZX,ZW]at this;have:1<=O (nH (fL S.I (S.J d)).tail):=Kj sn;omega
     have h1:=cx S.I (S.J d);rw[hS]at h1
     match xl:nH (fL S.I (S.J d)).tail,sn with
     | [],h=>exact absurd rfl h
     |a::as,_=>rw[xl]at h1;simpa using(W gZ h1).1
    have ho:Πx:DP S.J d,d2 wr x up↔d2 S.I x.1 S.o:=λx=>by
     constructor
     ·intro hx
      have s9:x.1∈(fL wr up).map b7:=Ke (R (aq wr up x) hx.symm);rw[κ]at s9
      have C2:d2 S.I (S.J d) x.1:=W (aq S.I (S.J d) x.1) (by
       rw[hS];exact Kf _ (gR _ s9))
      exact(C2.symm.trans (Zl ⟨(1:fV),by simpa using CP⟩)).trans hd
     ·intro hx
      have s9:x.1∈fL S.I (S.J d):=R (aq S.I (S.J d) x.1)
       ((Zl ⟨(1:fV),by simpa using CP⟩).trans (hx.trans hd.symm).symm)
      rw[hS]at s9
      have CC:x.1∈nH (fL S.I (S.J d)).tail:=by
       rcases W d_ s9 with h1|h2
       ·exact absurd h1 x.2.2
       ·rcases W f3 h2 with h3|h4
        ·exact h3
        ·exact absurd (W jh h4) x.2.1
      rw[<-κ]at CC;obtain⟨y,hy,rL⟩:=d1.mp CC;exact(W (aq wr up x) (Zx rL▸hy)).symm
    let pk:nR wr->nR S.I:=c3 (λx=>V S.I x.1) λa b yz=>by
     by_cases ha:d2 wr a up
     ·exact Zg ((W (ho a) ha).trans (W (ho b) (yz.symm.trans ha)).symm)
     ·have sw:¬(d2 S.I) a.1 d:=λh=>ha (R (ho a) (h.trans hd));have uF:b.1∈fL S.I a.1:=(by rw[<-hK a sw];exact Ke (R (aq wr a b) yz));exact Zg (W (aq S.I a.1 b.1) uF)
    have hZ:e4 pk:=λq1 q2 h=>
     gT q1 q2 (λa b yz=>by
      have Ε:d2 S.I a.1 b.1:=Zh yz
      by_cases ha:d2 S.I a.1 S.o
      ·exact Zg ((R (ho a) ha).trans (R (ho b) (Ε.symm.trans ha)).symm)
      ·have sw:¬(d2 S.I) a.1 d:=λh=>ha (h.trans hd)
       have uF:b.1∈fL S.I a.1:=R (aq S.I a.1 b.1) Ε;rw[<-hK a sw]at uF;obtain⟨y,hy,wE⟩:=d1.mp uF
       exact Zg (W (aq wr a b) (Zx wE▸hy))) h
    have hG:jB pk:=λq=>
     b_ q λx=>
      if hx:x≠d/\x≠S.J d then ⟨V wr ⟨x,hx⟩,rfl⟩
      else ⟨V wr up,by
       have Eb:d2 S.I x S.o:=by
        by_cases h1:x=d;exact h1▸hd
        ·have h2:x=S.J d:=by by_contra h;exact hx ⟨h1,h⟩
         exact h2▸(Zl ⟨(1:fV),by simpa using CP⟩).trans hd
       exact Zg ((W (ho up) (Zm _ _)).trans Eb.symm)⟩
    let Α:nR wr≃nR S.I:=ci.ofBijective pk ⟨hZ,hG⟩;let A':ac (nR wr):=A.preimage pk (fT.injOn_of_injective hZ);have hV:N A'=N A:=lj (λq _=>pk q)
     (λ_ hq=>g'.mp hq) (λ_ _ _ _ h=>hZ h)
     (λq hq=>let ⟨q',EF⟩:=hG q;⟨q',R g' (EF.symm▸hq),EF⟩)
    have hO:sp.trans wr=oD:=by ext z;simp[wr,sp,Zu,q8]
    let S':Ac T L:=
     { D:=DP S.J d,J:=sp,I:=wr,Q:=q8 S.J S.Q d,ab:=Qe S.J S.Q S.ab d,t:=λx=>S.t x.1,C:=λx=>S.C x.1,o:=up,e:=Α.symm S.e,Y:=by rw[xu];exact S.Y,
       ak:=by
        rw[hO];have hg:=S.ak;obtain⟨E0,zl⟩:=ds S.J S.Q S.ab;change X S.I+X oB=a6 S.D/2+2 at hg;change a6 (DP S.J d)+2=a6 S.D at sH;change X oD+1=X oB at uI;change X wr=X S.I at si
        omega,
       E:=λx hx tH=>by
        have sm:¬(d2 S.I) x.1 S.o:=λh=>hx (R (ho x) h);have sw:¬(d2 S.I) x.1 d:=λh=>sm (h.trans hd);have Be:V S.I x.1≠S.e:=λh=>tH (nw Α (by rw[Zv];exact h));have ou:=hK x sw;have vf:fN wr x=fN S.I x.1:=(by have:=Zz O ou;simpa[bd]using this);have hw:fW wr (λz=>S.t z.1) x=fW S.I S.t x.1:=(by unfold fW;rw[<-ou,Ka];rfl);rw[vf,hw];exact S.E x.1 sm Be}
    have hJ:N (fS S'.toAd A')=N (fS S.toAd A):=
     lj (λx _=>x.1)
      (λx hx=>by
       rcases W a7 hx with ⟨_,h1,h2⟩
       have xq:V S.I x.1∉A:=λh=>h1 (R g' h);have wF:V S.I (sp x).1∈A:=W (g' (f:=pk)) h2;have A0:(sp x).1=S.J x.1:=rfl;rw[A0]at wF
       exact R a7 ⟨b6 _,xq,wF⟩)
      (λ_ _ _ _ h=>Zx h)
      (λx hx=>by
       rcases W a7 hx with ⟨_,h1,h2⟩
       have sA:x≠d:=λh=>by
        have E4:d2 S.I (S.J x) d:=(by rw[h,<-CP];exact Zl ⟨(1:fV),by simp⟩);exact ot ((show V S.I (S.J x)=V S.I S.o from Zg (E4.trans hd))▸h2)
       have uM:x≠S.J d:=λh=>by
        have Bl:d2 S.I (S.J x) S.o:=(by rw[h,S.Q];exact hd);exact ot ((show V S.I (S.J x)=V S.I S.o from Zg Bl)▸h2)
       let xs:DP S.J d:=⟨x,sA,uM⟩;have xq:V wr xs∉A':=λh=>h1 (show pk (V wr xs)∈A from W g' h);have wF:V wr (sp xs)∈A':= R g' (show pk (V wr (sp xs))∈A from h2)
       exact⟨xs,R a7 ⟨b6 _,xq,wF⟩,rfl⟩)
    have n2:V wr up∉A':=λh=>ot (by
     have h1:V S.I up.1∈A:=W (g' (f:=pk)) h;have h2:V S.I up.1=V S.I S.o:=Zg (W (ho up) (Zm _ _))
     rwa[h2]at h1)
    have CD:Α.symm S.e∉A':=λh=>nL (by have:=g'.mp h;rwa[show pk (Α.symm S.e)=S.e from Α.apply_symm_apply _]at this)
    have oO:OC S'.toAd A' up:=by
     have pD:Πz,d2 v1 z d->z=d:=λz hz=>by
      obtain⟨k,hk⟩:=aV v1 hz.symm
      have hf:Πn:ce,(v1^n) d=d:=λn=>by induction n with|zero=>rfl|succ n sr=>rw[ZU,Zo,sr,tI]
      rw[<-hk,hf]
     have tQ:Πy:S.D,y=d\/y=S.J d->Α.symm (V S.I y)=V wr up:=λy hy=>
      nw Α (by
       rw[Zv];change V S.I y=V S.I up.1;symm
       rcases hy with rfl|rfl
       ·exact Zg ((W (ho up) (Zm _ _)).trans hd.symm)
       ·exact Zg ((W (ho up) (Zm _ _)).trans ((Zl ⟨(1:fV),by simpa using CP⟩).trans hd).symm))
     have vg:Πa b:nR S.I,OA S.toAd A a b->c0 (OA S'.toAd A') (Α.symm a) (Α.symm b):=by
      intro a b ⟨uH,xB,v6,xn,DK,vb,E⟩;have rp:Α.symm a∉A':=λh=>uH (by have:=g'.mp h;rwa[show pk (Α.symm a)=a from Α.apply_symm_apply _]at this);have rG:Α.symm b∉A':=λh=>xB (by have:=g'.mp h;rwa[show pk (Α.symm b)=b from Α.apply_symm_apply _]at this)
      have h7:Πx y:S.D,(hx:x≠d/\x≠S.J d)->(hy:y≠d/\y≠S.J d)->V S.I x=a->V S.I y=b->d2 oB x y->c0 (OA S'.toAd A') (Α.symm a) (Α.symm b):=by
       intro x y hx hy zk wE Ε
       rcases qp oB d (oB d) Ε with h1| ⟨C7,EO⟩
       ·exact Zb ⟨rp,rG,⟨x,hx⟩,⟨y,hy⟩,nw Α (by rw[Zv];exact zk),nw Α (by rw[Zv];exact wE),a5 (by rw[hO];exact R (qo v1 tI s_ _ _) h1)⟩
       ·have va:d2 v1 x (oB d):=C7.elim (λh=>absurd (pD x h) hx.1) id
        have E3:d2 v1 y (oB d):=EO.elim (λh=>absurd (pD y h) hy.1) id;have xF:OA S'.toAd A' (Α.symm a) (V wr up):=⟨rp,n2,⟨x,hx⟩,up,nw Α (by rw[Zv];exact zk),rfl,a5 (by rw[hO];exact R (qo v1 tI s_ _ _) (hQ.symm▸va))⟩;have xo:OA S'.toAd A' (V wr up) (Α.symm b):=⟨n2,rG,up,⟨y,hy⟩,rfl,nw Α (by rw[Zv];exact wE),a5 (by rw[hO];exact R (qo v1 tI s_ _ _) (hQ.symm▸E3.symm))⟩
        exact(Zb xF).tail xo
      by_cases CN:v6≠d/\v6≠S.J d
      ·rcases E with rfl|Ε
       ·have Ψ:S.J v6≠d/\S.J v6≠S.J d:=⟨λh=>CN.2 (by rw[<-h,S.Q]),λh=>CN.1 (nw S.J h)⟩
        exact Zb ⟨rp,rG,⟨v6,CN⟩,⟨S.J v6,Ψ⟩,nw Α (by rw[Zv];exact DK),nw Α (by rw[Zv];exact vb),a8 rfl⟩
       ·by_cases Ψ:xn≠d/\xn≠S.J d
        ·exact h7 v6 xn CN Ψ DK vb Ε
        ·have tP:Α.symm b=V wr up:=by rw[<-vb];exact tQ xn (by tauto)
         have pM:d2 v1 v6 (oB d):=by
          by_cases he:xn=d
          ·rw[he]at Ε
           rcases qp oB d (oB d) Ε with h1| ⟨C7,_⟩
           ·exact absurd (pD v6 h1) CN.1
           ·exact C7.elim (λh=>absurd (pD v6 h) CN.1) id
          ·have xy:xn=S.J d:=by by_contra h;exact Ψ ⟨he,h⟩
           rw[xy]at Ε
           have ζ:Πz,d2 oB z (S.J d)->z=S.J d:=λz hz=>by
            obtain⟨k,hk⟩:=aV oB hz.symm
            have hf:Πn:ce,(oB^n) (S.J d)=S.J d:=λn=>by
             induction n with|zero=>rfl|succ n sr=>rw[ZU,Zo,sr];change S.I (S.J (S.J d))=S.J d;rw[S.Q,CP]
            rw[<-hk,hf]
           exact absurd (ζ v6 Ε) CN.2
         rw[tP]
         exact Zb ⟨rp,n2,⟨v6,CN⟩,up,nw Α (by rw[Zv];exact DK),rfl,a5 (by rw[hO];exact R (qo v1 tI s_ _ _) (hQ.symm▸pM))⟩
      ·have Δ:Α.symm a=V wr up:=by rw[<-DK];exact tQ v6 (by tauto)
       by_cases Ψ:xn≠d/\xn≠S.J d
       ·rcases E with rfl|Ε
        ·rcases(by by_contra h;push fg at h;exact CN h:v6=d\/v6=S.J d)with rfl|rfl
         ·exact absurd rfl Ψ.2
         ·exact absurd (S.Q d) Ψ.1
        ·by_cases he:v6=d
         ·rw[he]at Ε
          have E5:d2 v1 xn (oB d):=by
           rcases qp oB d (oB d) Ε.symm with h1| ⟨C7,_⟩
           ·exact absurd (pD xn h1) Ψ.1
           ·exact C7.elim (λh=>absurd (pD xn h) Ψ.1) id
          rw[Δ]
          exact Zb ⟨n2,rG,up,⟨xn,Ψ⟩,rfl,nw Α (by rw[Zv];exact vb),a5 (by rw[hO];exact R (qo v1 tI s_ _ _) (hQ.symm▸E5.symm))⟩
         ·have xy:v6=S.J d:=by by_contra h;exact CN ⟨he,h⟩
          rw[xy]at Ε;obtain⟨k,hk⟩:=aV oB Ε
          have hf:Πn:ce,(oB^n) (S.J d)=S.J d:=λn=>by
           induction n with|zero=>rfl|succ n sr=>rw[ZU,Zo,sr];change S.I (S.J (S.J d))=S.J d;rw[S.Q,CP]
          exact absurd (by rw[<-hk,hf]) Ψ.2
       ·have tP:Α.symm b=V wr up:=by rw[<-vb];exact tQ xn (by tauto)
        rw[Δ,tP]
     intro q hq
     have uS:Πa b,c0 (OA S.toAd A) a b->c0 (OA S'.toAd A') (Α.symm a) (Α.symm b):=λa b h=>by
      induction h with|refl=>exact Z9|tail _ hs sr=>exact E8 sr (vg _ _ hs)
     have xL:Α.symm (V S.I S.o)=V wr up:=nw Α (by rw[Zv];exact Zg ((W (ho up) (Zm _ _)).symm));have EF:Α.symm (pk q)=q:=Α.symm_apply_apply q;have:=uS _ _ (rH (pk q) λh=>hq (R g' h));rwa[xL,EF]at this
    have EK:X S'.I=X S.I:=si;have n':a6 S'.D< a6 S.D:=(by change a6 (DP S.J d)< a6 S.D;omega);obtain⟨Ms,uQ,te,xI,rm⟩:=ih _ (gA (Qz pV (a5 ⟨EK,n'⟩)) hm) S' A' c7 n2 CD oO;refine⟨Ms,uQ,by rwa[hV]at te,by rwa[hJ]at xI,?_⟩
    have hD:∃c:F,fW wr S'.t up=c*fW S.I S.t S.o*K c:=by
     obtain⟨g,hg⟩:=bq S.I S.t (hd.symm.trans ⟨(1:fV),by simpa using CP⟩);refine⟨a9 [S.t d]*g,?_⟩
     have xA:fW wr S'.t up=a9 ((nH (fL S.I (S.J d)).tail).map S.t):=by unfold fW;rw[<-κ,Ka];rfl
     have AY:fW S.I S.t (S.J d)=K (a9 [S.t d])*a9 ((nH (fL S.I (S.J d)).tail).map S.t)*a9 [S.t d]:=by
      unfold fW;rw[hS];simp only[ZY,ZZ];simp only[jo];rw[show S.t (S.J d)::((nH (fL S.I (S.J d)).tail).map S.t++S.t d::[])=[S.t (S.J d)]++(nH (fL S.I (S.J d)).tail).map S.t++[S.t d] by simp];simp only[aE,S.C d,br];simp
     rw[xA]
     have h1:a9 [S.t d]*(g*fW S.I S.t S.o*K g)*K (a9 [S.t d])=a9 [S.t d]*fW S.I S.t (S.J d)*K (a9 [S.t d]):=by rw[hg]
     rw[AY]at h1
     calc a9 ((nH (fL S.I (S.J d)).tail).map S.t)
      = a9 [S.t d]*(K (a9 [S.t d])*a9 ((nH (fL S.I (S.J d)).tail).map S.t)*a9 [S.t d])*K (a9 [S.t d]):=by group
      _= a9 [S.t d]*g*fW S.I S.t S.o*K (a9 [S.t d]*g):=by rw[<-h1];group
    have rJ:V wr up=S'.e↔V S.I S.o=S.e:=by
     constructor<;>intro h
     ·have h1:=Zz Α h;have h2:Α (V wr up)=V S.I S.o:=Zg (W (ho up) (Zm _ _));exact E8 h2.symm (E8 h1 (Α.apply_symm_apply _))
     ·exact nw Α (E8 (Zg (W (ho up) (Zm _ _))) (E8 h (Α.apply_symm_apply _).symm))
    rw[si,hV]at rm
    by_cases Κ:V S.I S.o=S.e
    ·have D3:V wr up=S'.e:=R rJ Κ;change SP T (fW wr S'.t S'.e.out) (X S.I-1-N A-if V wr up=S'.e then 0 else 1) ((if V wr up=S'.e then[] else[K (fW wr S'.t up)])++Ms.map P.an) at rm;have D4:SP T (fW wr S'.t S'.e.out) (X S.I-1-N A) (Ms.map P.an):=(by simpa[D3]using rm);simp only[if_pos Κ,f8,ib];obtain⟨c,hc⟩:=hD;obtain⟨c1,A3⟩:=bq S.I S.t (Zh (E8 Κ (Zi S.e).symm));obtain⟨c2,A2⟩:=bq wr S'.t (Zh (E8 D3 (Zi S'.e).symm));have θ:fW S.I S.t S.e.out=(c1*K c*K c2)*fW wr S'.t S'.e.out*K (c1*K c*K c2):=(by rw[A3,A2,hc];group);exact D4.i ⟨c1*K c*K c2,θ⟩
    ·have D3:V wr up≠S'.e:=λh=>Κ (W rJ h)
     change SP T (fW wr S'.t S'.e.out) (X S.I-1-N A-if V wr up=S'.e then 0 else 1) ((if V wr up=S'.e then[] else[K (fW wr S'.t up)])++Ms.map P.an) at rm;have D4:SP T (fW wr S'.t S'.e.out) (X S.I-1-N A-1) (K (fW wr S'.t up)::Ms.map P.an):=(by simpa[D3]using rm);simp only[b3 Κ,jK,f8];have θ:Α (V wr S'.e.out)=S.e:=(Zz Α (Zi S'.e)).trans (Α.apply_symm_apply S.e);have tH:¬(d2 S.I) S'.e.out.1 S.o:=λh=>Κ ((Zg h.symm).trans θ);have sw:¬(d2 S.I) S'.e.out.1 d:=λh=>tH (h.trans hd);have ou:=hK S'.e.out sw;have h1:fW wr S'.t S'.e.out=fW S.I S.t S'.e.out.1:=(by unfold fW;rw[<-ou,Ka];rfl);have tO:d2 S.I S'.e.out.1 S.e.out:=Zh (θ.trans (Zi S.e).symm);obtain⟨g,hg⟩:=bq S.I S.t tO;obtain⟨c,hc⟩:=hD;have wO:fW S.I S.t S.e.out=g*fW wr S'.t S'.e.out*K g:=(by rw[h1,hg]);have vj:K (fW S.I S.t S.o)=K c*K (fW wr S'.t up)*K (K c):=(by rw[hc];group);exact(D4.i ⟨g,wO⟩).cl ⟨K c,vj⟩
  ·
   push fg at oC
   by_cases Dy:∃d:S.D,d2 S.I d S.o/\ d2 S.I (S.J d) S.o
   ·obtain⟨d,hd,Ds⟩:=Dy
    have zt:S.I d≠S.J d:=oC d hd;have wK:S.I (S.J d)≠d:=λh=>oC (S.J d) Ds (by rwa[S.Q])
    obtain⟨zw,zu,sH,uI,si,CV,⟨wi,wl,sy,sj,DL,wC,Ο,rE,EI⟩,sz⟩:=fH S.J S.I S.Q S.ab (hd.trans Ds.symm) zt wK
    let oB:=S.J.trans S.I;let v1:=swap d (oB d)*oB;let v2:=swap (S.J d) (v1 (S.J d))*v1;let sp:=rR S.J S.Q d;let oD:=rF v2 zw zu;let wr:=sp.trans oD;have hO:sp.trans wr=oD:=(by ext z;simp[wr,sp,Zu,q8]);let G':Ad:={D:=DP S.J d,J:=sp,I:=wr,Q:=q8 S.J S.Q d,ab:=Qe S.J S.Q S.ab d};let ut:G'.D:=⟨nK wi sy,DL _ (ZH sy)⟩;let Ζ:G'.D:=⟨nK wl sj,wC _ (ZH sj)⟩
    have Λ:ut.1=S.I d:=by
     have rl:=cx S.I d;rw[Ο]at rl
     cases ht:wi with
     |nil=>exact absurd ht sy
     |cons a as=>rw[ht]at rl;exact(W gZ rl).1.symm|>λh=>by simpa[ut,ht]using h.symm
    have CR:Ζ.1=S.I (S.J d):=by
     have rl:=cx S.I d;rw[Ο]at rl;have wH:=(W e_ (W g_ rl).2).2.1
     cases ht:wl with
     |nil=>exact absurd ht sj
     |cons a as=>rw[ht]at wH;exact(W gZ wH).1.symm|>λh=>by simpa[Ζ,ht]using h.symm
    have zn:nC sp wr=2:=by
     have h1:nC sp wr<=2:=by change nC sp wr<=nC S.J S.I+1 at CV;have:=S.Y;omega
     by_contra uM
     have AW:nC sp wr=1:=(by have uQ:0<nC sp wr:= R d8 ⟨mC sp wr ut⟩;omega);have Dt:=G'.aK;rw[AW]at Dt;have hg:=S.ak;rw[hO]at Dt;obtain⟨E0,zl⟩:=ds S.J S.Q S.ab;change X S.I+X oB=a6 S.D/2+2 at hg;change a6 G'.D+2=a6 S.D at sH;change X oD=X oB at uI;change X wr=X S.I+1 at si;change X G'.I+X oD<=a6 G'.D/2+2*1 at Dt;change X wr+X oD<=a6 G'.D/2+2 at Dt;omega
    let nD:=mC sp wr ut;let nT:=mC sp wr Ζ
    have hh:Πa b:G'.D,d2 wr a b->mC sp wr a=mC sp wr b:=λa b yz=>by
     obtain⟨n,hn⟩:=aV wr yz
     have hi:Πm:ce,mC sp wr ((wr^m) a)=mC sp wr a:=λm=>by
      induction m with|zero=>rfl|succ m sr=>rw[ZU,Zo];exact E8 (Zg (Zd ((wr^m) a) (wr ((wr^m) a)) (a5 rfl))).symm sr
     rw[<-hn,hi]
    have ο:Πx:G'.D,x.1∈wi->mC sp wr x=nD:=λx hx=>
     (hh ut x (W (aq wr ut x) (by
      have hm:x.1∈(fL wr ut).map b7:=by rwa[rE]
      obtain⟨y,hy,rL⟩:=d1.mp hm;exact Zx rL▸hy))).symm
    have Ω:Πx:G'.D,x.1∈wl->mC sp wr x=nT:=λx hx=>
     (hh Ζ x (W (aq wr Ζ x) (by
      have hm:x.1∈(fL wr Ζ).map b7:=by rwa[EI]
      obtain⟨y,hy,rL⟩:=d1.mp hm;exact Zx rL▸hy))).symm
    have DM:nD≠nT:=λEA=>by
     let c:S.D->av sp wr:=λx=>if hx:x≠d/\x≠S.J d then mC sp wr ⟨x,hx⟩ else nD
     have Γ:Πx:S.D,c (S.J x)=c x:=λx=>by
      by_cases hx:x≠d/\x≠S.J d
      ·have hr:S.J x≠d/\S.J x≠S.J d:=⟨λh=>hx.2 (by rw[<-h,S.Q]),λh=>hx.1 (nw S.J h)⟩
       simp only[c,dif_pos hr,dif_pos hx];exact(Zg (Zd (⟨x,hx⟩:G'.D) ⟨S.J x,hr⟩ (a8 (Zx rfl)))).symm
      ·have hr:¬(S.J x≠d/\S.J x≠S.J d):=λh=>hx
        ⟨λhe=>h.2 (by rw[he]),λhe=>h.1 (by rw[he,S.Q])⟩
       simp only[c,dif_neg hr,dif_neg hx]
     have μ:Πx:S.D,c (S.I x)=c x:=λx=>by
      by_cases hx:x≠d/\x≠S.J d
      ·by_cases Dg:S.I x≠d/\S.I x≠S.J d
       ·simp only[c,dif_pos Dg,dif_pos hx]
        by_cases Ε:d2 S.I x d
        ·have hm:x∈wi\/x∈wl:=by
          have:=R (aq S.I d x) Ε.symm;rw[Ο]at this
          rcases W d_ this with h1|h2;exact absurd h1 hx.1
          rcases W f3 h2 with h3|h4;exact a8 h3
          rcases W d_ h4 with h5|h6;exact absurd h5 hx.2;exact a5 h6
         have A1:S.I x∈wi\/S.I x∈wl:=by
          have:=R (aq S.I d (S.I x)) (Ε.symm.trans ⟨(1:fV),by simp⟩);rw[Ο]at this
          rcases W d_ this with h1|h2;exact absurd h1 Dg.1
          rcases W f3 h2 with h3|h4;exact a8 h3
          rcases W d_ h4 with h5|h6;exact absurd h5 Dg.2;exact a5 h6
         rcases hm with h1|h1<;>rcases A1 with h2|h2
         ·rw[ο _ h2,ο _ h1]
         ·exfalso;have CZ:=bL S.I d;rw[Ο]at CZ
          have rl:=cx S.I d;rw[Ο]at rl;have Bc:=(W e_ (W g_ rl).2).2.2;have vd:= R mZ h1
          have tN:wi.idxOf x+1< O wi:=by
           by_contra A9
           have hl:x=nJ wi sy:=by
            have:wi.idxOf x=O wi-1:=by omega
            rw[<-kU vd,gH];congr 1
           have xx:S.I x=S.J d:=(by rw[hl];exact(Bc _ (ii sy) _ (by simp)).symm);exact Dg.2 xx
          have xH:S.I x=wi[wi.idxOf x+1]'tN:=by
           have Ba:=(W e_ (W g_ rl).2).1;have:=(W d4 Ba) (wi.idxOf x) tN;simpa[kU vd]using this.symm
          exact(W iB CZ.of_cons).2.2 _ (xH▸ iC tN) _ (Kf _ h2) rfl
         ·exfalso;have CZ:=bL S.I d;rw[Ο]at CZ
          have rl:=cx S.I d;rw[Ο]at rl;have wH:=(W e_ (W g_ rl).2).2.1.tail;have vd:= R mZ h1
          have pY:wl.idxOf x+1< O wl:=by
           by_contra A9
           have hl:x=nJ wl sj:=(by rw[<-kU vd,gH];congr 1;omega);have uJ:=B S.I d
           rw[show nJ (fL S.I d) (cd S.I d)=nJ wl sj by
            simp[Ο,gU,ig _ (ZF _ _),gU sj],s]at uJ
           exact Dg.1 (hl▸uJ)
          have xH:S.I x=wl[wl.idxOf x+1]'pY:=by
           have:=(W d4 wH) (wl.idxOf x) pY;simpa[kU vd]using this.symm
          exact(W iB CZ.of_cons).2.2 _ h2 _ (Kf _ (xH▸ iC pY)) rfl
         ·rw[Ω _ h2,Ω _ h1]
        ·have tc:=sz ⟨x,hx⟩ Ε
         have tT:d2 wr ⟨x,hx⟩ ⟨S.I x,Dg⟩:=W (aq wr ⟨x,hx⟩ ⟨S.I x,Dg⟩) (by
          have hm:S.I x∈(fL wr ⟨x,hx⟩).map b7:=by rw[tc];exact R (aq S.I x (S.I x)) ⟨(1:fV),by simp⟩
          obtain⟨y,hy,rL⟩:=d1.mp hm;exact(Zx rL:y=⟨S.I x,Dg⟩)▸hy)
         exact(hh _ _ tT).symm
       ·simp only[c,dif_neg Dg,dif_pos hx]
        by_cases h1:S.I x=d
        ·have Ε:d2 S.I x d:=⟨(1:fV),by simpa using h1⟩
         have hm:x∈wi\/x∈wl:=by
          have:=R (aq S.I d x) Ε.symm;rw[Ο]at this
          rcases W d_ this with ha|hb;exact absurd ha hx.1
          rcases W f3 hb with hc|EJ;exact a8 hc
          rcases W d_ EJ with he|hf;exact absurd he hx.2;exact a5 hf
         rcases hm with ht|ht
         ·exact(ο _ ht).symm
         ·exact E8 EA (Ω _ ht).symm
        ·have h2:S.I x=S.J d:=by by_contra h;exact Dg ⟨h1,h⟩
         have Ε:d2 S.I x d:=jy (⟨(1:fV),by simpa using h2⟩:d2 S.I x (S.J d)) (hd.trans Ds.symm).symm
         have hm:x∈wi\/x∈wl:=by
          have:=R (aq S.I d x) Ε.symm;rw[Ο]at this
          rcases W d_ this with ha|hb;exact absurd ha hx.1
          rcases W f3 hb with hc|EJ;exact a8 hc
          rcases W d_ EJ with he|hf;exact absurd he hx.2;exact a5 hf
         rcases hm with ht|ht
         ·exact(ο _ ht).symm
         ·exact E8 EA (Ω _ ht).symm
      ·by_cases h1:x=d
       ·have Di:S.I x=ut.1:=by rw[h1,Λ]
        simp only[c,dif_neg hx,dif_pos (Di.symm▸ut.2)];change mC sp wr ⟨S.I x,Di.symm▸ut.2⟩=mC sp wr ut;exact Zz (mC sp wr) (Zx Di)
       ·have h2:x=S.J d:=by by_contra h;exact hx ⟨h1,h⟩
        have Di:S.I x=Ζ.1:=(by rw[h2,CR]);simp only[c,dif_neg hx,dif_pos (Di.symm▸Ζ.2)];change mC sp wr ⟨S.I x,Di.symm▸Ζ.2⟩=nD;exact E8 (Zz (mC sp wr) (Zx Di)) EA.symm
     have rt:Πa b:S.D,(cS S.J S.I).r a b->c a=c b:=λa b yz=>by
      induction yz with
      |rel u v Φ=>rcases Φ with rfl|rfl;exact(Γ u).symm;exact(μ u).symm
      |refl _=>rfl|symm _ _ _ sr=>exact sr.symm|trans _ _ _ _ _ ih1 ih2=>exact E8 ih1 ih2
     have zs:Πx:G'.D,mC sp wr x=nD:=λx=>by
      have:=rt d x.1 (Zh (W e3 S.Y.le (mC _ _ d) (mC _ _ x.1)));simp only[c,dif_neg (by simp:¬(d≠d/\d≠S.J d)),dif_pos x.2]at this;exact this.symm
     have:nC sp wr<=1:= R e3 λa b=>gT a b λx y=> E8 (zs x) (zs y).symm;omega
    have A_:=S.ak;change X S.I+X oB=a6 S.D/2+2 at A_;have sc:X G'.I+X (G'.J.trans G'.I)=a6 G'.D/2+4:=(by rw[hO];obtain⟨E0,zl⟩:=ds S.J S.Q S.ab;change a6 G'.D+2=a6 S.D at sH;change X oD=X oB at uI;change X wr=X S.I+1 at si;change X wr+X oD=a6 G'.D/2+4;omega);obtain⟨o6,xJ,yt,og,ov⟩:=G'.aO zn sc nD nT DM;let xa:=G'.rC nD;let xz:=G'.rC nT;let o4:xa.D:=⟨ut,rfl⟩;let o3:xz.D:=⟨Ζ,rfl⟩;have hF:Π(qi:av sp wr)
     (ri:(G'.rC qi).D) (hU:d2 S.I ri.1.1 S.o)
     (ς:Πx:(G'.rC qi).D,d2 (G'.rC qi).I x ri↔x.1.1∈(if qi=nD then wi else wl))
     (hT:Πx:G'.D,mC sp wr x=nD\/mC sp wr x=nT),
     ∃(Ai:ac (nR (G'.rC qi).I)) (pO:nR (G'.rC qi).I),(X (G'.rC qi).I+X ((G'.rC qi).J.trans (G'.rC qi).I)=a6 (G'.rC qi).D/2+2)/\(Πx:(G'.rC qi).D,¬(d2 (G'.rC qi).I) x ri->V (G'.rC qi).I x≠pO->fN (G'.rC qi).I x=L/\iF T [fW (G'.rC qi).I (λz=>S.t z.1.1) x])/\(Πx:(G'.rC qi).D,V (G'.rC qi).I x∈Ai↔V S.I x.1.1∈A)/\
      (Πx:(G'.rC qi).D,V (G'.rC qi).I x=pO↔
       (if V S.I S.o=S.e\/¬(∃y:(G'.rC qi).D,V S.I y.1.1=S.e)
        then d2 (G'.rC qi).I x ri else V S.I x.1.1=S.e))/\V (G'.rC qi).I ri∉Ai/\pO∉Ai/\OC (G'.rC qi) Ai ri:=λqi ri hU ς hT=>by
     let Ai:ac (nR (G'.rC qi).I):=b4.filter λq=>V S.I q.out.1.1∈A
     let pO:nR (G'.rC qi).I:=if h:V S.I S.o≠S.e/\∃y:(G'.rC qi).D,V S.I y.1.1=S.e
      then V (G'.rC qi).I (choose h.2)
      else V (G'.rC qi).I ri
     let Si:Ac T L:=
      { toAd:=G'.rC qi
        t:=λx=>S.t x.1.1,C:=λx=>S.C x.1.1
        o:=ri,e:=pO
        Y:=G'.nP qi
        ak:=by
         by_cases h1:qi=nD
         ·subst h1;exact og
         ·have h2:qi=nT:= E8 ri.2.symm ((hT ri.1).resolve_left (λh=>h1 (E8 ri.2.symm h)));subst h2;exact ov
        E:=λx hx tH=>by
         have sm:¬(d2 S.I) x.1.1 S.o:=λh=>hx (by
          rw[ς];have Ε:=h.trans hd.symm;have hm:=R (aq S.I d x.1.1) Ε.symm;rw[Ο]at hm
          rcases W d_ hm with h1|h2;exact absurd h1 x.1.2.1
          rcases W f3 h2 with h3|h4
          ·have wP:mC sp wr x.1=nD:=ο x.1 h3;rw[if_pos (E8 x.2.symm wP)];exact h3
          ·rcases W d_ h4 with h5|h6;exact absurd h5 x.1.2.2
           have EP:mC sp wr x.1=nT:=Ω x.1 h6
           rw[b3 (λhe=>DM (E8 EP.symm (E8 x.2 he)).symm)];exact h6)
         have ou:(fL (G'.rC qi).I x).map (λz=>z.1.1)=fL S.I x.1.1:=by have o5:Πl:ae (G'.rC qi).D,l.map (λz=>z.1.1)=(l.map b7).map b7:=λ_=>(Ka).symm;rw[o5,G'.j qi x];exact sz x.1 (λh=>sm (h.trans hd))
         have vf:fN (G'.rC qi).I x=fN S.I x.1.1:=by
          have:=Zz O ou;simpa[bd]using this
         have vi:fW (G'.rC qi).I (λz=>S.t z.1.1) x=fW S.I S.t x.1.1:=(by unfold fW;rw[<-ou,Ka];rfl);rw[vf,vi];refine S.E x.1.1 sm λEf=>tH ?_
         have tf:V S.I S.o≠S.e:=λΗ=>sm (Zh (E8 Ef Η.symm));have CY:V S.I S.o≠S.e/\∃y:(G'.rC qi).D,V S.I y.1.1=S.e:=⟨tf,x,Ef⟩;simp only[pO,dif_pos CY];have n9:d2 S.I x.1.1 (choose CY.2).1.1:=Zh (E8 Ef (Z0 CY.2).symm)
         have uT:(choose CY.2).1.1∈(fL (G'.rC qi).I x).map (λz=>z.1.1):=(by rw[ou];exact R (aq S.I x.1.1 _) n9);obtain⟨z,hz,rk⟩:=d1.mp uT;have sC:z=choose CY.2:=Zx (Zx rk);exact Zg (W (aq _ x _) (sC▸hz))}
     have χ:Πx:(G'.rC qi).D,V (G'.rC qi).I x∈Ai↔V S.I x.1.1∈A:=λx=>by
      simp only[Ai,a7,b6,gV];have Dv:=W (G'.nS qi (ap.out (V (G'.rC qi).I x)) x)
       (Zh (Zi (V (G'.rC qi).I x)))
      have CQ:d2 S.I (ap.out (V (G'.rC qi).I x)).1.1 x.1.1:=by
       by_cases sm:d2 (G'.rC qi).I x ri
       ·have h1:=W (ς _) ((Zh (Zi (V (G'.rC qi).I x))).trans sm)
        have h2:=W (ς _) sm
        by_cases uK:qi=nD
        ·rw[if_pos uK]at h1 h2
         exact((W (aq S.I d _) (by rw[Ο];exact Kf _ (gR _ h1))).symm.trans
          (W (aq S.I d _) (by rw[Ο];exact Kf _ (gR _ h2))))
        ·rw[b3 uK]at h1 h2
         exact((W (aq S.I d _) (by rw[Ο];exact Kf _ (iP _ (Kf _ h1)))).symm.trans
          (W (aq S.I d _) (by rw[Ο];exact Kf _ (iP _ (Kf _ h2)))))
       ·have sw:¬(d2 S.I) x.1.1 d:=λh=>sm (R (ς x) (by
         have hm:=R (aq S.I d x.1.1) h.symm;rw[Ο]at hm
         rcases W d_ hm with h1|h2;exact absurd h1 x.1.2.1
         rcases W f3 h2 with h3|h4;rw[if_pos (E8 x.2.symm (ο x.1 h3))];exact h3
         rcases W d_ h4 with h5|h6;exact absurd h5 x.1.2.2
         rw[b3 (λhe=>DM (E8 (Ω x.1 h6).symm (E8 x.2 he)).symm)];exact h6))
        have ou:(fL (G'.rC qi).I x).map (λz=>z.1.1)=fL S.I x.1.1:=(by have o5:Πl:ae (G'.rC qi).D,l.map (λz=>z.1.1)=(l.map b7).map b7:=λ_=>(Ka).symm;rw[o5,G'.j qi x,sz x.1 sw]);have pj:(ap.out (V (G'.rC qi).I x)).1.1∈fL S.I x.1.1:=(by rw[<-ou];exact Ke (R (aq _ x _) (Zh (Zi (V (G'.rC qi).I x))).symm));exact(W (aq S.I x.1.1 _) pj).symm
      rw[show V S.I (ap.out (V (G'.rC qi).I x)).1.1=V S.I x.1.1 from Zg CQ]
     have h9:V (G'.rC qi).I ri∉Ai:=λh=>ot ((show V S.I ri.1.1=V S.I S.o from Zg hU)▸W (χ ri) h)
     have hP:pO∉Ai:=by
      dsimp only[pO];split_ifs with CY
      ·intro h;exact nL ((Z0 CY.2)▸W (χ _) h)
      ·exact h9
     have ob:Πx:(G'.rC qi).D,V (G'.rC qi).I x=pO↔
      (if V S.I S.o=S.e\/¬(∃y:(G'.rC qi).D,V S.I y.1.1=S.e)
       then d2 (G'.rC qi).I x ri else V S.I x.1.1=S.e):=λx=>by
      dsimp only[pO]
      by_cases CY:V S.I S.o≠S.e/\∃y:(G'.rC qi).D,V S.I y.1.1=S.e
      ·rw[dif_pos CY,b3 (by rintro (h|h);exact CY.1 h;exact h CY.2)]
       set y0:=choose CY.2;have Ei:V S.I y0.1.1=S.e:=Z0 CY.2;have Bi:¬(d2 S.I) y0.1.1 d:=λh=>CY.1 ((Zg (h.trans hd)).symm.trans Ei);have ou:(fL (G'.rC qi).I y0).map (λz=>z.1.1)=fL S.I y0.1.1:=(by have o5:Πl:ae (G'.rC qi).D,l.map (λz=>z.1.1)=(l.map b7).map b7:=λ_=>(Ka).symm;rw[o5,G'.j qi y0,sz y0.1 Bi]);constructor
       ·intro h;have Ε:d2 (G'.rC qi).I y0 x:=(Zh h).symm;have hm:x.1.1∈fL S.I y0.1.1:=(by rw[<-ou];exact Ke (R (aq _ y0 x) Ε));exact E8 (Zg (W (aq S.I y0.1.1 x.1.1) hm).symm) Ei
       ·intro hx;have CQ:d2 S.I y0.1.1 x.1.1:=Zh (E8 Ei hx.symm);have hm:x.1.1∈(fL (G'.rC qi).I y0).map (λz=>z.1.1):=(by rw[ou];exact R (aq S.I y0.1.1 x.1.1) CQ);obtain⟨z,hz,rk⟩:=d1.mp hm;have sC:z=x:=Zx (Zx rk);exact Zg (W (aq _ y0 x) (sC▸hz)).symm
      ·rw[dif_neg CY,if_pos (by by_contra h;push fg at h;exact CY ⟨h.1,h.2⟩)];exact⟨λh=>Zh h,λh=>Zg h⟩
     have Β:OC (G'.rC qi) Ai ri:=by
      let Gi:=G'.rC qi
      have hY:¬(S.I d=d/\S.I (S.J d)=S.J d):=λ⟨h1,_⟩=>by
       obtain⟨k,hk⟩:=aV S.I (hd.trans Ds.symm)
       have hf:Πn:ce,(S.I^n) d=d:=λn=>by
        induction n with|zero=>rfl|succ n sr=>rw[ZU,Zo,sr,h1]
       exact S.ab d (by rw[<-hk,hf])
      have wQ:¬(oB d=S.J d/\oB (S.J d)=d):=λ⟨_,h2⟩=>by
       have xx:S.I d=d:=(by simpa[oB,Zu,S.Q]using h2);obtain⟨k,hk⟩:=aV S.I (hd.trans Ds.symm)
       have hf:Πn:ce,(S.I^n) d=d:=λn=>by
        induction n with|zero=>rfl|succ n sr=>rw[ZU,Zo,sr,xx]
       exact S.ab d (by rw[<-hk,hf])
      have hC:Π(z:Gi.D),(z.1.1=S.I d\/z.1.1=S.I (S.J d))->V Gi.I z=V Gi.I ri:=λz hz=>by
       have pC:mC sp wr z.1=qi:=z.2
       rcases hz with h1|h2
       ·have sE:z.1=ut:=Zx (h1.trans Λ.symm);have uK:qi=nD:=(by rw[<-pC,sE]);have xw:z.1.1∈wi:=(by rw[sE];exact ZH sy);exact Zg (R (ς z) (by rw[if_pos uK];exact xw))
       ·have pK:z.1=Ζ:=Zx (h2.trans CR.symm);have Ej:qi=nT:=(by rw[<-pC,pK]);have xw:z.1.1∈wl:=(by rw[pK];exact ZH sj);exact Zg (R (ς z) (by rw[b3 (λhe=>DM (E8 Ej.symm he).symm)];exact xw))
      have CF:Πx:Gi.D,((Gi.J.trans Gi.I) x).1.1=v2 x.1.1:=λx=>by change(rF v2 zw zu (sp (sp x.1))).1=v2 x.1.1;rw[q8];rfl
      have hH:Π(aG:Gi.D) (w:S.D),d2 v2 aG.1.1 w->∃wG:Gi.D,wG.1.1=w/\ d2 (Gi.J.trans Gi.I) aG wG:=λaG w Ε=>by
       obtain⟨n,hn⟩:=aV v2 Ε
       have uJ:Πm:ce,∃y:Gi.D,y.1.1=(v2^m) aG.1.1/\ d2 (Gi.J.trans Gi.I) aG y:=λm=>by
        induction m with
        |zero=>exact ⟨aG,rfl,Zm _ _⟩
        |succ m sr=>
         obtain⟨y,EO,Ek⟩:=sr
         exact⟨(Gi.J.trans Gi.I) y,by rw[CF,EO,ZU];rfl,Ek.trans ⟨(1:fV),by rw[c5]⟩⟩
       obtain⟨y,EO,Ek⟩:=uJ n;exact⟨y,E8 EO hn,Ek⟩
      have hA:Πz:Gi.D,d2 S.I z.1.1 S.o->V Gi.I z=V Gi.I ri:=λz hz=>
       Zg (R (ς z) (by
        have hm:=R (aq S.I d z.1.1) (hz.trans hd.symm).symm;rw[Ο]at hm
        rcases W d_ hm with h1|h2;exact absurd h1 z.1.2.1
        rcases W f3 h2 with h3|h4;rw[if_pos (E8 z.2.symm (ο z.1 h3))];exact h3
        rcases W d_ h4 with h5|h6;exact absurd h5 z.1.2.2
        rw[b3 (λhe=>DM (E8 (Ω z.1 h6).symm (E8 z.2 he)).symm)];exact h6))
      have hL:Πp:nR S.I,c0 (OA S.toAd A) (V S.I S.o) p->Πz:Gi.D,V S.I z.1.1=p->c0 (OA Gi Ai) (V Gi.I ri) (V Gi.I z):=by
       intro p Bb
       induction Bb with
       |refl=>intro z hz;rw[hA z (Zh hz)]
       | @tail p q _ rQ sr=>
        obtain⟨zo,xE,x,y,hx,hy,hr⟩:=rQ;intro z hz
        by_cases wB:d2 S.I z.1.1 S.o
        ·rw[hA z wB]
        ·have tS:Πu:S.D,V S.I u=q->u≠d/\u≠S.J d:=λu hu=>⟨λh=>wB (Zh (hz.trans (E8 hu.symm (by rw[h];exact Zg hd)))),λh=>wB (Zh (E8 hz (E8 hu.symm (by rw[h];exact Zg Ds))))⟩
         have DO:=tS y hy;have p0:d2 S.I z.1.1 y:=Zh (hz.trans hy.symm);have tg:y∈(fL Gi.I z).map (λw=>w.1.1):=(by have o5:Πl:ae (G'.rC qi).D,l.map (λz=>z.1.1)=(l.map b7).map b7:=λ_=>(Ka).symm;rw[o5,G'.j qi z,sz z.1 (λh=>wB (h.trans hd))];exact R (aq S.I z.1.1 y) p0);obtain⟨yG,Μ,C3⟩:=d1.mp tg;have AX:V Gi.I yG=V Gi.I z:=Zg (W (aq Gi.I z yG) Μ).symm;rw[<-AX];have hW:V Gi.I yG∉Ai:=λh=>xE (hy▸C3▸W (χ yG) h)
         rcases hr with rfl|Ε
         ·have uP:x≠d/\x≠S.J d:=⟨λh=>DO.2 (by rw[h]),λh=>DO.1 (by rw[h,S.Q])⟩
          let xG:Gi.D:=⟨⟨x,uP⟩,by
           have h1:sp ⟨x,uP⟩=⟨S.J x,DO⟩:=Zx rfl;have h2:mC sp wr ⟨x,uP⟩=mC sp wr ⟨S.J x,DO⟩:=Zg (Zd (⟨x,uP⟩:G'.D) ⟨S.J x,DO⟩ (a8 h1))
           exact h2.trans (by rw[show (⟨S.J x,DO⟩:G'.D)=yG.1 from Zx C3.symm];exact yG.2)⟩
          have DB:=sr xG hx;have hN:OA Gi Ai (V Gi.I xG) (V Gi.I yG):=⟨λh=>zo (hx▸W (χ xG) h),hW,xG,yG,rfl,rfl,a8 (Zx (Zx C3))⟩
          exact DB.tail hN
         ·obtain⟨ok,op,xC,xD,Bn⟩:=qh S.J S.I S.Q S.ab d zt wK hY wQ Ε
          rcases Bn with Eg| ⟨_,t_⟩
          ·obtain⟨xG,sG,Ec⟩:=hH yG x (by rw[C3];exact Eg.symm)
           have oN:V S.I xG.1.1=p:=(by rwa[sG]);have DB:=sr xG oN;have hN:OA Gi Ai (V Gi.I xG) (V Gi.I yG):=⟨λh=>zo (oN▸W (χ xG) h),hW,xG,yG,rfl,rfl,a5 Ec.symm⟩
           exact DB.tail hN
          ·have xK:d2 v2 yG.1.1 ok.1\/d2 v2 yG.1.1 op.1:=by
            rw[C3]
            rcases t_ with h1|h2|h3|h4
            ·exact absurd h1 DO.1
            ·exact absurd h2 DO.2
            ·exact a8 h3
            ·exact a5 h4
           rcases xK with hu|hu
           ·obtain⟨uG,sF,Dl⟩:=hH yG ok.1 hu;exact Zb ⟨h9,hW,uG,yG,hC uG (sF▸xC),rfl,a5 Dl.symm⟩
           ·obtain⟨uG,sF,Dl⟩:=hH yG op.1 hu;exact Zb ⟨h9,hW,uG,yG,hC uG (sF▸xD),rfl,a5 Dl.symm⟩
      intro q hq;obtain⟨z,rfl⟩:=Zj q;have Bo:V S.I z.1.1∉A:=λh=>hq (R (χ z) h);exact hL (V S.I z.1.1) (rH (V S.I z.1.1) Bo) z rfl
     exact⟨Ai,pO,Si.ak,Si.E,χ,ob,h9,hP,Β⟩
    have CK:Πx:G'.D,mC sp wr x=nD\/mC sp wr x=nT:=λx=>by
     by_contra hn;push fg at hn
     have yS:3<=a6 (av sp wr):=by
      have rm:N ({nD,nT,mC sp wr x}:ac (av sp wr))=3:=by
       rw[it,it,card_singleton]
       ·simp[hn.2.symm]
       ·simp[DM,hn.1.symm]
      have:=iT ({nD,nT,mC sp wr x}:ac (av sp wr));omega
     exact absurd zn (by unfold nC;omega)
    obtain⟨un,pq,ra,Dm,Χ,oz,oG,ru,DN⟩:=
     hF nD o4 (by
      have hm:ut.1∈fL S.I d:=by rw[Ο];exact Kf _ (gR _ (ZH sy))
      exact(W (aq S.I d ut.1) hm).symm.trans hd)
      (λx=>by
       rw[if_pos rfl];constructor
       ·intro hx
        have Ε:=W (G'.nS nD o4 x) hx.symm;have hm:x.1.1∈(fL wr ut).map b7:=Ke (R (aq wr ut x.1) Ε);rwa[rE]at hm
       ·intro hx
        rw[<-rE]at hx;obtain⟨y,hy,rL⟩:=d1.mp hx;have oj:y=x.1:=Zx rL
        exact(R (G'.nS nD o4 x) (W (aq wr ut x.1) (oj▸hy))).symm)
      CK
    obtain⟨ul,po,su,xO,sl,re,oJ,th,xN⟩:=
     hF nT o3 (by
      have hm:Ζ.1∈fL S.I d:=by rw[Ο];exact Kf _ (iP _ (Kf _ (ZH sj)))
      exact(W (aq S.I d Ζ.1) hm).symm.trans hd)
      (λx=>by
       rw[b3 DM.symm];constructor
       ·intro hx
        have Ε:=W (G'.nS nT o3 x) hx.symm;have hm:x.1.1∈(fL wr Ζ).map b7:=Ke (R (aq wr Ζ x.1) Ε);rwa[EI]at hm
       ·intro hx
        rw[<-EI]at hx;obtain⟨y,hy,rL⟩:=d1.mp hx;have oj:y=x.1:=Zx rL
        exact(R (G'.nS nT o3 x) (W (aq wr Ζ x.1) (oj▸hy))).symm)
      CK
    let ty:Ac T L:={toAd:=xa,t:=λx=>S.t x.1.1,C:=λx=>S.C x.1.1,o:=o4,e:=pq,Y:=G'.nP nD,ak:=ra,E:=Dm};let tt:Ac T L:={toAd:=xz,t:=λx=>S.t x.1.1,C:=λx=>S.C x.1.1,o:=o3,e:=po,Y:=G'.nP nT,ak:=su,E:=xO};have z4:ty.toAd=xa:=rfl;have z0:tt.toAd=xz:=rfl;have z1:ty.o=o4:=rfl;have zX:tt.o=o3:=rfl;have z2:ty.t=λx=>S.t x.1.1:=rfl;have zY:tt.t=λx=>S.t x.1.1:=rfl;have xb:0<X xa.I:= R d8 ⟨V xa.I o4⟩;have sX:0<X xz.I:= R d8 ⟨V xz.I o3⟩;have y4:X xa.I+X xz.I=X S.I+1:=(by have h1:X G'.I=X S.I+1:=si;have h2:X xa.I+X xz.I=X G'.I:=xJ;omega);have xd:0< a6 xa.D:= R d8 ⟨o4⟩;have xc:0< a6 xz.D:= R d8 ⟨o3⟩;have y7:a6 xa.D+a6 xz.D=a6 G'.D:=o6;have n':a6 G'.D+2=a6 S.D:=sH
    have Bu:X ty.I*(a6 ty.D+1)+a6 ty.D< m:=by
     have:X ty.I=X xa.I:=rfl;have:a6 ty.D=a6 xa.D:=rfl
     exact gA (Qz pV (by
      by_cases xv:X ty.I<X S.I
      ·exact a8 ⟨xv,by omega⟩
      ·exact a5 ⟨by omega,by omega⟩)) hm
    have Bm:X tt.I*(a6 tt.D+1)+a6 tt.D< m:=by
     have:X tt.I=X xz.I:=rfl;have:a6 tt.D=a6 xz.D:=rfl
     exact gA (Qz pV (by
      by_cases xv:X tt.I<X S.I
      ·exact a8 ⟨xv,by omega⟩
      ·exact a5 ⟨by omega,by omega⟩)) hm
    have yn:N un+N ul=N A:=by
     let f1:nR xa.I->nR S.I:=λq=>V S.I q.out.1.1;let f2:nR xz.I->nR S.I:=λq=>V S.I q.out.1.1;have vh:Πq∈un,f1 q∈A:=λq hq=>W (Χ q.out) (by rwa[show V xa.I q.out=q from Zi q]);have td:Πq∈ul,f2 q∈A:=λq hq=>W (sl q.out) (by rwa[show V xz.I q.out=q from Zi q])
     have rI:lD f1 un:=λa ha b hb yz=>by
      have CQ:d2 S.I a.out.1.1 b.out.1.1:=Zh yz
      have CZ:¬(d2 S.I) a.out.1.1 d:=λh=>ot (by
       have:V S.I a.out.1.1=V S.I S.o:=Zg (h.trans hd)
       exact this▸vh a ha)
      have ou:(fL xa.I a.out).map (λz=>z.1.1)=fL S.I a.out.1.1:=(by rw[show (fL xa.I a.out).map (λz=>z.1.1)=((fL xa.I a.out).map b7).map b7 from (Ka).symm,G'.j nD a.out,sz a.out.1 CZ]);have ph:b.out.1.1∈(fL xa.I a.out).map (λz=>z.1.1):=(by rw[ou];exact R (aq S.I a.out.1.1 b.out.1.1) CQ);obtain⟨z,hz,rk⟩:=d1.mp ph;have sC:z=b.out:=Zx (Zx rk);have h1:V xa.I a.out=V xa.I b.out:=Zg (W (aq xa.I a.out b.out) (sC▸hz));exact E8 (Zi a).symm (E8 h1 (Zi b))
     have uV:lD f2 ul:=λa ha b hb yz=>by
      have CQ:d2 S.I a.out.1.1 b.out.1.1:=Zh yz
      have CZ:¬(d2 S.I) a.out.1.1 d:=λh=>ot (by
       have:V S.I a.out.1.1=V S.I S.o:=Zg (h.trans hd)
       exact this▸td a ha)
      have ou:(fL xz.I a.out).map (λz=>z.1.1)=fL S.I a.out.1.1:=(by rw[show (fL xz.I a.out).map (λz=>z.1.1)=((fL xz.I a.out).map b7).map b7 from (Ka).symm,G'.j nT a.out,sz a.out.1 CZ]);have ph:b.out.1.1∈(fL xz.I a.out).map (λz=>z.1.1):=(by rw[ou];exact R (aq S.I a.out.1.1 b.out.1.1) CQ);obtain⟨z,hz,rk⟩:=d1.mp ph;have sC:z=b.out:=Zx (Zx rk);have h1:V xz.I a.out=V xz.I b.out:=Zg (W (aq xz.I a.out b.out) (sC▸hz));exact E8 (Zi a).symm (E8 h1 (Zi b))
     have vk:fn (un.image f1) (ul.image f2):= R jG λq h1 h2=>by
      rcases W d0 h1 with ⟨a,ha,rfl⟩
      rcases W d0 h2 with ⟨b,hb,yz⟩
      have CQ:d2 S.I b.out.1.1 a.out.1.1:=Zh yz
      have CZ:¬(d2 S.I) a.out.1.1 d:=λh=>ot (by
       have:V S.I a.out.1.1=V S.I S.o:=Zg (h.trans hd)
       exact this▸vh a ha)
      have ou:(fL xa.I a.out).map (λz=>z.1.1)=fL S.I a.out.1.1:=(by rw[show (fL xa.I a.out).map (λz=>z.1.1)=((fL xa.I a.out).map b7).map b7 from (Ka).symm,G'.j nD a.out,sz a.out.1 CZ]);have ph:b.out.1.1∈(fL xa.I a.out).map (λz=>z.1.1):=(by rw[ou];exact R (aq S.I a.out.1.1 b.out.1.1) CQ.symm);obtain⟨z,_,rk⟩:=d1.mp ph;have:z.1=b.out.1:=Zx rk
      exact DM (E8 z.2.symm (by rw[this];exact b.out.2))
     have tV:un.image f1∪ul.image f2=A:=by
      ext q;constructor
      ·intro hq;rcases W mem_union hq with h1|h2
       ·rcases W d0 h1 with ⟨a,ha,rfl⟩;exact vh a ha
       ·rcases W d0 h2 with ⟨b,hb,rfl⟩;exact td b hb
      ·intro hq
       have Ν:q.out≠d/\q.out≠S.J d:=⟨λh=>ot (by have h1:V S.I S.o=q:= E8 (Zg hd.symm) (by rw[<-h];exact Zi q);rwa[h1]),λh=>ot (by have h1:V S.I S.o=q:= E8 (Zg Ds.symm) (by rw[<-h];exact Zi q);rwa[h1])⟩
       have CZ:¬(d2 S.I) q.out d:=λh=>ot (by
        have h1:V S.I S.o=q:=(Zg (h.trans hd).symm).trans (Zi q)
        rwa[h1])
       rcases CK ⟨q.out,Ν⟩ with uK|Ej
       ·apply iy
        let x:xa.D:=⟨⟨q.out,Ν⟩,uK⟩;refine R d0 ⟨V xa.I x,R (Χ x) (by change V S.I q.out∈A;rwa[show V S.I q.out=q from Zi q]),?_⟩
        have Dv:d2 xa.I (V xa.I x).out x:=Zh (Zi (V xa.I x));have ou:(fL xa.I x).map (λz=>z.1.1)=fL S.I x.1.1:=(by rw[show (fL xa.I x).map (λz=>z.1.1)=((fL xa.I x).map b7).map b7 from (Ka).symm,G'.j nD x,sz x.1 CZ]);have ph:(V xa.I x).out.1.1∈fL S.I x.1.1:=(by rw[<-ou];exact Ke (R (aq xa.I x _) Dv.symm));exact E8 (Zg (W (aq S.I x.1.1 _) ph).symm) (Zi q)
       ·apply jf
        let x:xz.D:=⟨⟨q.out,Ν⟩,Ej⟩;refine R d0 ⟨V xz.I x,R (sl x) (by change V S.I q.out∈A;rwa[show V S.I q.out=q from Zi q]),?_⟩
        have Dv:d2 xz.I (V xz.I x).out x:=Zh (Zi (V xz.I x));have ou:(fL xz.I x).map (λz=>z.1.1)=fL S.I x.1.1:=(by rw[show (fL xz.I x).map (λz=>z.1.1)=((fL xz.I x).map b7).map b7 from (Ka).symm,G'.j nT x,sz x.1 CZ]);have ph:(V xz.I x).out.1.1∈fL S.I x.1.1:=(by rw[<-ou];exact Ke (R (aq xz.I x _) Dv.symm));exact E8 (Zg (W (aq S.I x.1.1 _) ph).symm) (Zi q)
     rw[<-tV,j3 vk,jz rI,jz uV]
    have u1:N (fS xa un)+N (fS xz ul)<=N (fS S.toAd A):=by
     let zx:xa.D->S.D:=λx=>x.1.1;let uL:xz.D->S.D:=λx=>x.1.1
     have D4:(fS xa un).image zx⊆fS S.toAd A:=λz hz=>by
      rcases W d0 hz with ⟨x,hx,rfl⟩
      obtain⟨_,h1,h2⟩:=a7.mp hx
      refine R a7 ⟨b6 _,λh=>h1 (R (Χ x) h),(by
       have h':=W (Χ (xa.J x)) h2;have he:(xa.J x).1.1=S.J x.1.1:=rfl
       rwa[he]at h')⟩
     have D5:(fS xz ul).image uL⊆fS S.toAd A:=λz hz=>by
      rcases W d0 hz with ⟨x,hx,rfl⟩
      obtain⟨_,h1,h2⟩:=a7.mp hx
      refine R a7 ⟨b6 _,λh=>h1 (R (sl x) h),(by
       have h':=W (sl (xz.J x)) h2;have he:(xz.J x).1.1=S.J x.1.1:=rfl
       rwa[he]at h')⟩
     have vk:fn ((fS xa un).image zx) ((fS xz ul).image uL):=
      R jG λz h1 h2=>by
       rcases W d0 h1 with ⟨x1,_,rfl⟩
       rcases W d0 h2 with ⟨x2,_,hx⟩
       have:x1.1=x2.1:=Zx hx.symm
       exact DM (E8 x1.2.symm (by rw[this];exact x2.2))
     have zr:=c8 (ac.union_subset D4 D5);rw[j3 vk,ja (fS xa un) (λa b h=>Zx (Zx h)),ja (fS xz ul) (λa b h=>Zx (Zx h))]at zr
     exact zr
    have DT:(fL ty.I o4).map ty.t=wi.map S.t:=by
     have:(fL xa.I o4).map (λz=>z.1.1)=wi:=by rw[show (fL xa.I o4).map (λz=>z.1.1)=((fL xa.I o4).map b7).map b7 from (Ka).symm,G'.j nD o4,rE]
     change(fL xa.I o4).map (λz=>S.t z.1.1)=wi.map S.t;rw[<-this,Ka];rfl
    have CJ:(fL tt.I o3).map tt.t=wl.map S.t:=by
     have:(fL xz.I o3).map (λz=>z.1.1)=wl:=by rw[show (fL xz.I o3).map (λz=>z.1.1)=((fL xz.I o3).map b7).map b7 from (Ka).symm,G'.j nT o3,EI]
     change(fL xz.I o3).map (λz=>S.t z.1.1)=wl.map S.t;rw[<-this,Ka];rfl
    set Ι:=fW ty.I ty.t o4;set Θ:=fW tt.I tt.t o3;set c:=a9 [S.t d]
    have pX:fW S.I S.t d=c*Ι*K c*Θ:=by
     unfold fW;rw[Ο];simp only[ZY,ZZ];rw[show S.t d::(wi.map S.t++S.t (S.J d)::wl.map S.t)=[S.t d]++wi.map S.t++[S.t (S.J d)]++wl.map S.t by simp];simp only[aE,S.C d,br,<-DT,<-CJ];rfl
    obtain⟨p3,D7⟩:=bq S.I S.t hd
    have hj:∃g:F,fW S.I S.t S.o=g*(c*Ι*K c*Θ)*K g:=⟨p3,by rw[D7,pX]⟩
    obtain⟨Υ,hR,Dk,DQ,DA⟩:=ih _ Bu ty un c7 oG ru DN;obtain⟨Τ,oF,tR,rr,EG⟩:=ih _ Bm tt ul c7 oJ th xN
    have h8:ΠzD zC:ae (P T L),(ΠM'∈zD,1<=M'.nO)->(ΠM'∈zC,1<=M'.nO)->ΠM'∈zD++zC,1<=M'.nO:=λ_ _ ha hb M' ph=>(W f3 ph).elim (ha M') (hb M')
    have z3:X ty.I=X xa.I:=rfl;have zZ:X tt.I=X xz.I:=rfl;have hE:Π(qi:av sp wr)
     (ES:nR (G'.rC qi).I)
     (ri:(G'.rC qi).D) (hU:d2 S.I ri.1.1 S.o)
     (zq:Πx:(G'.rC qi).D,V (G'.rC qi).I x=ES↔
      (if V S.I S.o=S.e\/¬(∃y:(G'.rC qi).D,V S.I y.1.1=S.e)
       then d2 (G'.rC qi).I x ri else V S.I x.1.1=S.e)),V S.I S.o≠S.e->(∃y:(G'.rC qi).D,V S.I y.1.1=S.e)->∃g:F,fW S.I S.t S.e.out=g*fW (G'.rC qi).I (λx=>S.t x.1.1) ES.out*K g:=
     λqi ES ri _ zq rc CY=>by
      let bG:(G'.rC qi).D:=ES.out;have Ea:V S.I bG.1.1=S.e:=by have h1:=W (zq bG) (Zi ES);rwa[b3 (by rintro (h|h);exact rc h;exact h CY)]at h1
      have sD:¬(d2 S.I) bG.1.1 d:=λh=>rc ((Zg (h.trans hd)).symm.trans Ea)
      have ou:(fL (G'.rC qi).I bG).map (λz=>z.1.1)=fL S.I bG.1.1:=by rw[show (fL (G'.rC qi).I bG).map (λz=>z.1.1)=((fL (G'.rC qi).I bG).map b7).map b7 from (Ka).symm,G'.j qi bG,sz bG.1 sD]
      have xM:fW (G'.rC qi).I (λz=>S.t z.1.1) bG=fW S.I S.t bG.1.1:=by
       unfold fW;congr 1;rw[<-ou];induction (fL (G'.rC qi).I bG)with|nil=>rfl|cons a as sr=>simp only[ZY,sr]
      obtain⟨g,hg⟩:=bq S.I S.t (Zh (E8 Ea (Zi S.e).symm));exact⟨g,by rw[xM,hg]⟩
    by_cases Κ:V S.I S.o=S.e
    ·have EN:V ty.I ty.o=ty.e:=R (oz o4) (by rw[if_pos (a8 Κ)])
     have EM:V tt.I tt.o=tt.e:=R (re o3) (by rw[if_pos (a8 Κ)]);simp only[if_pos EN,f8,ib]at DA;simp only[if_pos EM,f8,ib]at EG;obtain⟨g1,u_⟩:=bq ty.I ty.t (Zh (E8 EN (Zi ty.e).symm));obtain⟨g2,xp⟩:=bq tt.I tt.t (Zh (E8 EM (Zi tt.e).symm));have C8:Ι=K g1*fW ty.I ty.t ty.e.out*K (K g1):=(by rw[u_];change Ι=K g1*(g1*Ι*K g1)*K (K g1);group);have sJ:Θ=K g2*fW tt.I tt.t tt.e.out*K (K g2):=(by rw[xp];change Θ=K g2*(g2*Θ*K g2)*K (K g2);group);have D6:=(DA.i ⟨K g1,C8⟩).dZ c;have DS:=EG.i ⟨K g2,sJ⟩;have Du:=D6.ei DS
     have hk:(X ty.I-1-N un)+(X tt.I-1-N ul)=X S.I-1-N A:=by
      have h1:N un<X xa.I:=by
       have:=kZ (show un⊂ b4 from R kM (λhe=>oG (by rw[he];exact b6 _)));rw[c6]at this;exact this
      have h2:N ul<X xz.I:=by
       have:=kZ (show ul⊂ b4 from R kM (λhe=>oJ (by rw[he];exact b6 _)));rw[c6]at this;exact this
      omega
     obtain⟨xW,Bd⟩:=bq S.I S.t (Zh (E8 Κ (Zi S.e).symm));obtain⟨xV,pN⟩:=hj
     refine⟨Υ++Τ,h8 Υ Τ hR oF,
      by simp[Kh,Dk,tR,yn],
      by simp[Kh];change(Υ.map P.ao).sum<=N (fS xa un) at DQ;change(Τ.map P.ao).sum<=N (fS xz ul) at rr;omega,?_⟩
     simp only[if_pos Κ,f8,ZZ,ib];have sI:fW S.I S.t S.e.out=(xW*xV)*(c*Ι*K c*Θ)*K (xW*xV):=(by rw[Bd,pN];group);have ER:SP T (c*Ι*K c*Θ) (X S.I-1-N A) (Υ.map P.an++Τ.map P.an):=hk▸Du;exact ER.i ⟨xW*xV,sI⟩
    ·have pZ:S.e.out≠d/\S.e.out≠S.J d:=⟨λh=>Κ (by rw[<-Zi S.e,h];exact Zg hd.symm),λh=>Κ (by rw[<-Zi S.e,h];exact Zg Ds.symm)⟩
     rcases CK ⟨S.e.out,pZ⟩ with r6|hb_in2
     ·have zv:∃y:xa.D,V S.I y.1.1=S.e:=⟨⟨⟨S.e.out,pZ⟩,r6⟩,Zi _⟩
      have ι:¬∃y:xz.D,V S.I y.1.1=S.e:=by
       rintro⟨y,hy⟩;have CQ:d2 S.I S.e.out y.1.1:=Zh ((Zi S.e).trans hy.symm);have CZ:¬(d2 S.I) S.e.out d:=λh=>Κ ((Zg (h.trans hd)).symm.trans (Zi S.e));let b1:xa.D:=⟨⟨S.e.out,pZ⟩,r6⟩;have ou:(fL xa.I b1).map (λz=>z.1.1)=fL S.I b1.1.1:=(by rw[show (fL xa.I b1).map (λz=>z.1.1)=((fL xa.I b1).map b7).map b7 from (Ka).symm,G'.j nD b1,sz b1.1 CZ]);have ph:y.1.1∈(fL xa.I b1).map (λz=>z.1.1):=(by rw[ou];exact R (aq S.I b1.1.1 y.1.1) CQ);obtain⟨z,_,rk⟩:=d1.mp ph;exact DM (z.2.symm.trans (by rw[show z.1=y.1 from Zx rk];exact y.2))
      have wM:V ty.I ty.o≠ty.e:=λΗ=>by
       have:V xa.I o4=pq:=Η
       have h1:=W (oz o4) this;rw[b3 (by rintro (h|h);exact Κ h;exact h zv)]at h1
       exact Κ ((Zg (by
        have hm:ut.1∈fL S.I d:=by rw[Ο];exact Kf _ (gR _ (ZH sy))
        exact(W (aq S.I d ut.1) hm).symm.trans hd)).symm.trans h1)
      have EM:V tt.I tt.o=tt.e:=(by exact R (re o3) (by rw[if_pos (a5 ι)]));simp only[b3 wM,jK,f8]at DA;simp only[if_pos EM,f8,ib]at EG
      obtain⟨BC,CO⟩:=hE nD pq o4 (by
       have hm:ut.1∈fL S.I d:=by rw[Ο];exact Kf _ (gR _ (ZH sy))
       exact(W (aq S.I d ut.1) hm).symm.trans hd) oz Κ zv
      obtain⟨g2,xp⟩:=bq tt.I tt.t (Zh (E8 EM (Zi tt.e).symm));have D6:=DA.i ⟨BC,CO⟩;have sJ:Θ=K g2*fW tt.I tt.t tt.e.out*K (K g2):=(by rw[xp];change Θ=K g2*(g2*Θ*K g2)*K (K g2);group);have DS:=EG.i ⟨K g2,sJ⟩;have C8:K Ι=K c*(Θ*K (fW S.I S.t d))*K (K c):=(by rw[pX];group);have Ρ:SP T (K Ι) (X tt.I-1-N ul)
       (K (fW S.I S.t d)::Τ.map P.an):=by
       have h':=((DS.ei (SP.aC T (K (fW S.I S.t d)))).dP).i ⟨K c,C8⟩;simpa[mw]using h'
      have rs:=D6.H Ρ
      have hk:(X ty.I-1-N un-1)+(X tt.I-1-N ul)=X S.I-1-N A-1:=by
       have uU:N un+1<X xa.I:=by
        have so:V xa.I o4≠pq:=wM;have rm:un⊆(b4.erase (V xa.I o4)).erase pq:=λq hq=> R b9 ⟨λhe=>ru (he▸hq),R b9 ⟨λhe=>oG (he▸hq),b6 _⟩⟩;have hc:=c8 rm;rw[f6 (R b9 ⟨so.symm,b6 _⟩),f6 (b6 _),c6]at hc
        have:1<X xa.I:=by
         have:=iT ({V xa.I o4,pq}:ac (nR xa.I));rw[iY so]at this;exact this
        change 1< a6 (nR xa.I) at this;change N un+1< a6 (nR xa.I);omega
       have oa:N ul<X xz.I:=by
        have:=kZ (show ul⊂ b4 from R kM (λhe=>oJ (by rw[he];exact b6 _)));rw[c6]at this;exact this
       omega
      refine⟨Τ++Υ,h8 Τ Υ oF hR,
       by simp[Kh,Dk,tR];omega,
       by simp[Kh];change(Υ.map P.ao).sum<=N (fS xa un) at DQ;change(Τ.map P.ao).sum<=N (fS xz ul) at rr;omega,?_⟩
      simp only[b3 Κ,jK,ZZ];have rN:K (fW S.I S.t S.o)=p3*K (fW S.I S.t d)*K p3:=(by rw[D7];group);exact(hk▸rs).cl ⟨p3,rN⟩
     ·have zy:∃y:xz.D,V S.I y.1.1=S.e:=⟨⟨⟨S.e.out,pZ⟩,hb_in2⟩,Zi _⟩
      have EH:¬∃y:xa.D,V S.I y.1.1=S.e:=by
       rintro⟨y,hy⟩;have CQ:d2 S.I S.e.out y.1.1:=Zh ((Zi S.e).trans hy.symm);have CZ:¬(d2 S.I) S.e.out d:=λh=>Κ ((Zg (h.trans hd)).symm.trans (Zi S.e));let b2:xz.D:=⟨⟨S.e.out,pZ⟩,hb_in2⟩;have ou:(fL xz.I b2).map (λz=>z.1.1)=fL S.I b2.1.1:=(by rw[show (fL xz.I b2).map (λz=>z.1.1)=((fL xz.I b2).map b7).map b7 from (Ka).symm,G'.j nT b2,sz b2.1 CZ]);have ph:y.1.1∈(fL xz.I b2).map (λz=>z.1.1):=(by rw[ou];exact R (aq S.I b2.1.1 y.1.1) CQ);obtain⟨z,_,rk⟩:=d1.mp ph;exact DM (y.2.symm.trans (by rw[<-show z.1=y.1 from Zx rk];exact z.2))
      have wI:V tt.I tt.o≠tt.e:=λΗ=>by
       have:V xz.I o3=po:=Η
       have h1:=W (re o3) this;rw[b3 (by rintro (h|h);exact Κ h;exact h zy)]at h1
       exact Κ ((Zg (by
        have hm:Ζ.1∈fL S.I d:=by rw[Ο];exact Kf _ (iP _ (Kf _ (ZH sj)))
        exact(W (aq S.I d Ζ.1) hm).symm.trans hd)).symm.trans h1)
      have EN:V ty.I ty.o=ty.e:=(by exact R (oz o4) (by rw[if_pos (a5 EH)]));simp only[if_pos EN,f8,ib]at DA;simp only[b3 wI,jK,f8]at EG
      obtain⟨BB,Bk⟩:=hE nT po o3 (by
       have hm:Ζ.1∈fL S.I d:=by rw[Ο];exact Kf _ (iP _ (Kf _ (ZH sj)))
       exact(W (aq S.I d Ζ.1) hm).symm.trans hd) re Κ zy
      obtain⟨g1,u_⟩:=bq ty.I ty.t (Zh (E8 EN (Zi ty.e).symm));have DS:=EG.i ⟨BB,Bk⟩;have C8:Ι=K g1*fW ty.I ty.t ty.e.out*K (K g1):=(by rw[u_];change Ι=K g1*(g1*Ι*K g1)*K (K g1);group);have D6:=(DA.i ⟨K g1,C8⟩).dZ c;have sJ:K Θ=1*(K (fW S.I S.t d)*(c*Ι*K c))*K 1:=(by rw[pX];group);have C9:SP T (K Θ) (X ty.I-1-N un)
       (K (fW S.I S.t d)::Υ.map P.an):=by
       have h':=((SP.aC T (K (fW S.I S.t d))).ei D6).i ⟨1,sJ⟩;simpa[kn]using h'
      have rs:=DS.H C9
      have hk:(X tt.I-1-N ul-1)+(X ty.I-1-N un)=X S.I-1-N A-1:=by
       have oa:N ul+1<X xz.I:=by
        have so:V xz.I o3≠po:=wI;have rm:ul⊆(b4.erase (V xz.I o3)).erase po:=λq hq=> R b9 ⟨λhe=>th (he▸hq),R b9 ⟨λhe=>oJ (he▸hq),b6 _⟩⟩;have hc:=c8 rm;rw[f6 (R b9 ⟨so.symm,b6 _⟩),f6 (b6 _),c6]at hc
        have:1<X xz.I:=by
         have:=iT ({V xz.I o3,po}:ac (nR xz.I));rw[iY so]at this;exact this
        change 1< a6 (nR xz.I) at this;change N ul+1< a6 (nR xz.I);omega
       have uU:N un<X xa.I:=by
        have:=kZ (show un⊂ b4 from R kM (λhe=>oG (by rw[he];exact b6 _)));rw[c6]at this;exact this
       omega
      refine⟨Υ++Τ,h8 Υ Τ hR oF,
       by simp[Kh,Dk,tR,yn],
       by simp[Kh];change(Υ.map P.ao).sum<=N (fS xa un) at DQ;change(Τ.map P.ao).sum<=N (fS xz ul) at rr;omega,?_⟩
      simp only[b3 Κ,jK,ZZ];have rN:K (fW S.I S.t S.o)=p3*K (fW S.I S.t d)*K p3:=(by rw[D7];group);exact(hk▸rs).cl ⟨p3,rN⟩
   ·push fg at Dy
    by_cases C1:Πq:nR S.I,q∉A->q=V S.I S.o
    ·have Κ:S.e=V S.I S.o:=C1 S.e nL
     obtain⟨M,Do,wN,tU⟩:=eK S A Κ ot C1 Dy;simp only[if_pos Κ.symm,f8,ib]
     by_cases h0:M.nO=0
     ·refine⟨[],by simp,by simp[E8 Do.symm h0],by simp,?_⟩
      have A5:M.an=1:=by
       obtain⟨l,_,hp,hl⟩:=M.du
       have:l=[]:=jw (hl.trans h0);rw[<-hp,this];rfl
      have Ε:d2 S.I S.o S.e.out:=Zh (E8 Κ.symm (Zi S.e).symm);obtain⟨g,hg⟩:=bq S.I S.t Ε
      have Dx:A=b4.erase (V S.I S.o):=by
       ext q;simp only[b9,b6,lC]
       exact⟨λhq he=>ot (he▸hq),λhn=>by by_contra ha;exact hn (C1 q ha)⟩
      have uO:X S.I-1-N A=0:=(by rw[Dx,f6 (b6 _),c6];unfold X;omega);rw[uO,hg,<-wN,A5];simpa using(SP.fC T)
     ·refine⟨[M],by simp;omega,by simp[Do],by simpa using tU,?_⟩
      have Dx:A=b4.erase (V S.I S.o):=by
       ext q;simp only[b9,b6,lC]
       exact⟨λhq he=>ot (he▸hq),λhn=>by by_contra ha;exact hn (C1 q ha)⟩
      have uO:X S.I-1-N A=0:=(by rw[Dx,f6 (b6 _),c6];unfold X;omega);rw[uO];have Ε:d2 S.I S.o S.e.out:=Zh (E8 Κ.symm (Zi S.e).symm);obtain⟨g,hg⟩:=bq S.I S.t Ε;exact(SP.aC T M.an).i ⟨g,by rw[hg,wN]⟩
    ·push fg at C1
     obtain⟨q,xE,Bf⟩:=C1;obtain⟨v6,xn,DK,sB,ss,E⟩:=qX rH xE Bf;have ro:¬(d2 S.I) v6 xn:=λh=>ss (Zg (h.symm.trans DK))
     rcases E with rfl|D0
     ·
      exact fG S A hm ot nL rH pV oC v6 DK sB ss ro ih
     ·
      exact fF S A hm ot nL rH pV v6 xn DK sB ss ro D0 ih
end Ac
open Ac
lemma qJ {T:ac F}{L:ce}(M:P T L)
(tz:1<=M.nO)(nP:ce)
(hR:Πq:nR M.I,dD M.toAd M.Y (V M.I M.H) q<=nP):∃(Ν Ξ C:ac (nR M.I)),fn Ν Ξ/\fn Ν C/\fn Ξ C/\Ν∪Ξ∪C=M.aB/\3*N Ν<=2*M.nO+2/\3*N Ξ<=2*M.nO+2/\N C<=2*nP/\((Ac.OC M.toAd Ν M.H/\N (Ac.fS M.toAd Ν)<=L*N C+2/\N Ξ<=2*M.nO/3+1)\/(Ac.OC M.toAd Ξ M.H/\N (Ac.fS M.toAd Ξ)<=L*N C+2/\N Ν<=2*M.nO/3+1)\/(Ac.OC M.toAd Ν M.H/\Ac.OC M.toAd Ξ M.H/\N (Ac.fS M.toAd Ν)+N (Ac.fS M.toAd Ξ)<=M.ao+L*N C+2)):=by
 classical
 let G:=M.toAd;let r0:nR G.I:=V G.I M.H;let B:=bM G;have υ:nC B.J B.I=1:=by exact E8 (fM G) M.Y
 have Ρ:X B.I+X (B.J.trans B.I)=a6 B.D/2+2:=fO G M.ak
 obtain⟨BT,ζ,hX,hN⟩:=eC G M.Y r0;let E:={e:B.D//¬BT.ai e};let ι:E->E:=λe=>⟨B.J e.1,λh=>e.2 (W (BT.aw e.1) h)⟩;let pM:E->nR B.I:=λe=>V B.I e.1;let oN:E->nR B.I:=λe=>V B.I (B.J e.1)
 let oG:E->nR B.I->nR B.I->Prop:=λe p q=>∃d:B.D,¬BT.ai d/\d≠e.1/\d≠B.J e.1/\V B.I d=p/\V B.I (B.J d)=q;let n4:E->ac (nR B.I):=λe=>b4.filter λt=>c0 (oG e) (oN e) t
 have Γ:Πd:B.D,fN B.I d=3:=λd=>by
  have h3:(B.I^3) d=d:=(by cases d<;>rfl);have h1:B.I d≠d:=(by cases d<;>intro h<;>cases h);have h2:(B.I^2) d≠d:=by cases d<;>intro h<;>cases h
  have ss:fN B.I d<=3:=by
   classical
   unfold fN;convert gF (qF B.I d) (show 0<3/\(B.I^3) d=d from ⟨by decide,h3⟩)
  have Δ:=Qo B.I d;have rI:fN B.I d≠1:=λh=>h1 (W (q3 B.I d) h);have pC:fN B.I d≠2:=λh=>h2 (by rw[<-h];exact Qn B.I d);omega
 have C2:Πt:nR B.I,N (b4.filter λe:E=>pM e=t)<=3:=λt=>by
  have ot:(b4.filter λe:E=>pM e=t).image b7⊆nI (fL B.I t.out):=by
   intro d hd;rcases W d0 hd with ⟨e,he,rfl⟩
   rw[gL,aq];exact Zh (E8 (Zi t) (W a7 he).2.symm)
  have h1:=c8 ot;rw[ja _ lT,Ks (bL B.I t.out),bd,Γ]at h1
  exact h1
 have hP:Πp q:nR B.I,c0 (λa b=>∃d:B.D,¬BT.ai d/\V B.I d=a/\V B.I (B.J d)=b) p q:=
  λp q=>by
   have h:=fJ B BT υ p q
   induction h with
   |refl=>exact Z9
   |tail _ hs ih=>cases hs with|aM d θ=>exact ih.tail ⟨d,θ,rfl,rfl⟩
 have DO:Πd:B.D,V (vO B) d≠V (vO B) (B.J d):=λd h=>by
  let D7:nR (vO B)->nR (G.J.trans G.I)⊕nR G.J⊕nR G.I:=
   c3 (bV G) λa b ⟨k,hk⟩=>by
    have tJ:Πx:l G.D,bV G (K (vO B) x)=bV G x:=λx=>by
     have:=eE G (K (vO B) x);have hi:(vO B) (K (vO B) x)=x:=Zv _ x;change bV G ((vO B) (K (vO B) x))=_ at this;rw[hi]at this;exact this.symm
    have hp:Πn:fV,Πx:l G.D,bV G (((vO B)^n) x)=bV G x:=λn=>by
     induction n using f0 with
     |zero=>intro _;rfl
     |succ n ih=>intro x;rw[jk];change bV G ((vO B^(n:fV)) (vO B x))=_;rw[ih (vO B x)];exact eE G x
     |pred n ih=>intro x;rw[jN];change bV G ((vO B^(-(n:fV))) (K (vO B) x))=_;rw[ih (K (vO B) x)];exact tJ x
    have:=hp k a;rw[hk]at this;exact this.symm
  have sp:bV G d=bV G (B.J d):=Zz D7 h
  cases d<;>simp only[bV,B,bM,bR]at sp<;>cases sp
 have Λ:Πe:E,∃(c9:B.D->Prop) (k:ce) (hk:2<=k) (γ:bN k->B.D),γ ⟨0,by omega⟩=e.1/\(Πi:bN k,i.1≠0->BT.ai (γ i))/\(Πi:bN k,V (vO B) (γ i)∈BT.aj (V (vO B) e.1)\/V (vO B) (γ i)∈BT.aj (V (vO B) (B.J e.1)))/\(Πd:B.D,c9 (B.I d)↔c9 d)/\(Πd:B.D,¬BT.ai d->d≠e.1->d≠B.J e.1->(c9 (B.J d)↔c9 d))/\(Πd:B.D,(Πi:bN k,d≠γ i/\d≠B.J (γ i))->(c9 (B.J d)↔c9 d))/\(Πi:bN k,d2 (B.J.trans B.I) (γ i) (B.J (γ ⟨(i.1+k-1)%k,ZP _ (by omega)⟩)))/\(Πi j:bN k,d2 (B.J.trans B.I) (γ i) (γ j)->i=j)/\(Πi:bN k,c9 (γ i)/\¬c9 (B.J (γ i))):=λe=>by
  obtain⟨k,hk,γ,oV,od,t9,vB,tj,pQ,oE⟩:=Aa.cn BT e.1 e.2 (DO e.1)
  have:fR k:=⟨by omega⟩
  have oK:Πi:bN k,d2 (B.J.trans B.I) (γ i) (B.J (γ (i-1))):=λi=>by
   have sp:(i-1:bN k)=⟨(i.1+k-1)%k,ZP _ (by omega)⟩:=by
    apply c_;simp only[mI];rw[bN.val_one' (n:=k)];by_cases h0:i.1=0
    ·simp[h0,Z4 (show k-1<k by omega),Z4 (show 1<k by omega)]
    ·have wD:1<=i.1:=by omega
     rw[Z4 (show 1<k by omega)]
     have uV:i.1+k-1=k+(i.1-1):=by omega
     rw[uV,g9,Z4 (show i.1-1<k by omega)]
     have vh:k-1+i.1=k+(i.1-1):=by omega
     rw[vh,g9,Z4 (show i.1-1<k by omega)]
   rw[sp];exact tj i
  obtain⟨c9,oj,oD,pF⟩:=fK B υ Ρ hk γ t9 vB oK pQ
  have p0:Πd:B.D,¬BT.ai d->d≠e.1->d≠B.J e.1->(c9 (B.J d)↔c9 d):=
   λd θ rI pC=>oD d λi=>by
    by_cases uM:i.1=0
    ·have:γ i=e.1:=by rw[show i=⟨0,by omega⟩ from c_ uM,oV]
     rw[this];exact⟨rI,pC⟩
    ·exact⟨λh=>θ (h▸od i uM),λh=>θ (W (BT.aw d) (by change BT.ai (B.J d);rw[h,B.Q];exact od i uM))⟩
  exact⟨c9,k,hk,γ,oV,od,oE,oj,p0,oD,tj,pQ,pF⟩
 have oJ:Π(c9:B.D->Prop),(Πd,c9 (B.I d)↔c9 d)->Πx y:B.D,d2 B.I x y->(c9 x↔c9 y):=λc9 oj x y oh=>by
  obtain⟨n,hn⟩:=aV B.I oh
  have hi:Πm:ce,c9 ((B.I^m) x)↔c9 x:=λm=>by
   induction m with|zero=>rfl|succ m ih=>rw[ZU,Zo,oj,ih]
  exact E8 (hi n).symm (by rw[hn])
 have oC:Πx y:B.D,d2 (vO B) x y->bV G x=bV G y:=λx y ⟨k,hk⟩=>by
  have tJ:Πz:l G.D,bV G (K (vO B) z)=bV G z:=λz=>by
   have:=eE G (K (vO B) z);have hi:(vO B) (K (vO B) z)=z:=Zv _ z;change bV G ((vO B) (K (vO B) z))=_ at this;rw[hi]at this;exact this.symm
  have hp:Πn:fV,Πz:l G.D,bV G (((vO B)^n) z)=bV G z:=λn=>by
   induction n using f0 with
   |zero=>intro _;rfl
   |succ n ih=>intro z;rw[jk];change bV G ((vO B^(n:fV)) (vO B z))=_;rw[ih (vO B z)];exact eE G z
   |pred n ih=>intro z;rw[jN];change bV G ((vO B^(-(n:fV))) (K (vO B) z))=_;rw[ih (K (vO B) z)];exact tJ z
  have:=hp k x;rw[hk]at this;exact this.symm
 have hE:Π(e:E) a b,c0 (oG e) a b->c0 (oG e) b a:=
  λe a b h=>by
   induction h with
   |refl=>exact Z9
   |tail _ hs ih=>
    obtain⟨d,θ,h1,h2,ha,hb⟩:=hs
    exact(Zb ⟨B.J d,λh'=>θ (W (BT.aw d) h'),
     by intro he;exact h2 (by rw[<-he,B.Q]),
     by intro he;exact h1 (nw B.J he),hb,by rwa[B.Q]⟩).trans ih
 have hB:Π(e:E) (c9:B.D->Prop),(Πd,c9 (B.I d)↔c9 d)->(Πd,¬BT.ai d->d≠e.1->d≠B.J e.1->(c9 (B.J d)↔c9 d))->(c9 e.1/\¬c9 (B.J e.1))->Πt:nR B.I,t∈n4 e↔¬c9 t.out:=λe c9 oj oD ⟨Eb,x7⟩ t=>by
  constructor
  ·intro ht
   have D5:=(W a7 ht).2
   have so:Πa b,c0 (oG e) a b->(c9 a.out↔c9 b.out):=λa b h=>by
    induction h with
    |refl=>rfl
    |tail _ hs ih=>obtain⟨d,θ,h1,h2,ha,hb⟩:=hs;have EH:=oJ c9 oj _ _ (Zh (ha.trans (Zi _).symm));have tL:=oJ c9 oj _ _ (Zh (hb.trans (Zi _).symm));exact E8 ih (E8 EH.symm (E8 (oD d θ h1 h2).symm tL))
   rw[<-so _ _ D5];exact λh=>x7 (W (oJ c9 oj _ _ (Zh (Zi (oN e)))) h)
  ·intro DR
   have xN:Πb,c0 (λa c=>∃d:B.D,¬BT.ai d/\V B.I d=a/\V B.I (B.J d)=c) (oN e) b->¬c9 b.out->c0 (oG e) (oN e) b:=λb h=>by
    induction h with
    |refl=>intro _;exact Z9
    | @tail m c _ hs ih=>
     intro sB;obtain⟨d,θ,h1,h2⟩:=hs
     by_cases ro:d=e.1
     ·have uL:c=oN e:=by rw[<-h2,ro]
      rw[uL]
     ·by_cases pY:d=B.J e.1
      ·exfalso;apply sB
       have uL:c=pM e:=(by rw[<-h2,pY,B.Q]);rw[uL];exact W (oJ c9 oj _ _ (Zh (Zi (pM e)).symm)) Eb
      ·have Br:¬c9 m.out:=λhm=>sB (by
        have wN:=oJ c9 oj d m.out (Zh (h1.trans (Zi m).symm));have Bs:=oJ c9 oj (B.J d) c.out (Zh (h2.trans (Zi c).symm))
        exact W Bs (R (oD d θ ro pY) (R wN hm)))
       exact(ih Br).tail ⟨d,θ,ro,pY,h1,h2⟩
   exact R a7 ⟨b6 _,xN t (hP (oN e) t) DR⟩
 have hU:Πe:E,oN e∈n4 e/\pM e∉n4 e:=λe=>by
  obtain⟨c9,k,hk,γ,oV,_,_,oj,oD,_,_,_,pF⟩:=Λ e;have Du:c9 e.1/\¬c9 (B.J e.1):=(by rw[<-oV];exact pF ⟨0,by omega⟩);have oO:=hB e c9 oj oD Du;refine⟨R a7 ⟨b6 _,Z9⟩,?_⟩
  rw[oO];intro h;apply h;exact W (oJ c9 oj e.1 (pM e).out (Zh (Zi (pM e)).symm)) Du.1
 have hI:Πe:E,n4 (ι e)=(n4 e)ᶜ:=λe=>by
  ext t;simp only[f_];obtain⟨c9,k,hk,γ,oV,_,_,oj,oD,_,_,_,pF⟩:=Λ e;have Du:c9 e.1/\¬c9 (B.J e.1):=(by rw[<-oV];exact pF ⟨0,by omega⟩);have oO:=hB e c9 oj oD Du
  have Dw:Πd,¬BT.ai d->d≠(ι e).1->d≠B.J (ι e).1->((¬c9 (B.J d))↔¬c9 d):=λd θ h1 h2=>ky (oD d θ (by simpa[ι,B.Q]using h2) h1)
  have sH:=hB (ι e) (λd=>¬c9 d) (λd=>ky (oj d)) Dw
   ⟨Du.2,by simpa[ι,B.Q]using Du.1⟩
  rw[oO,sH]
 have hF:Πr1 ol:E,ol≠r1->ol≠ι r1->pM ol=oN r1->n4 ol⊆n4 r1\{oN r1}:=λr1 ol rI pC wA x hx=>by
  have EK:x≠oN r1:=λh=>(hU ol).2 (wA▸h▸hx);refine R mem_sdiff ⟨?_,by simp[EK]⟩
  have hT:pM r1∉n4 ol:=by
   intro hs
   have tS:oG ol (pM r1) (oN r1):=⟨r1.1,r1.2,λh=>rI (Zx h.symm),λh=>pC (Zx (by change ol.1=B.J r1.1;rw[h,B.Q])),rfl,rfl⟩;have pO:oN r1∈n4 ol:= R a7 ⟨b6 _,(W a7 hs).2.tail tS⟩;exact(hU ol).2 (wA▸pO)
  have sI:Πb,c0 (oG ol) (oN ol) b->c0 (oG r1) (oN r1) b:=λb h=>by
   induction h with
   |refl=>exact Zb ⟨ol.1,ol.2,λh=>rI (Zx h),λh=>pC (Zx h),wA,rfl⟩
   |tail DZ hs ih=>
    rename_i m c;obtain⟨d,θ,h1,h2,hm,hc⟩:=hs
    have vi:d≠r1.1:=λhe=>by
     have:pM r1∈n4 ol:=by
      have:m=pM r1:=by rw[<-hm,he]
      rw[<-this];exact R a7 ⟨b6 _,DZ⟩
     exact hT this
    have su:d≠B.J r1.1:=λhe=>by
     have:oN r1∈n4 ol:=by
      have:m=oN r1:=by rw[<-hm,he]
      rw[<-this];exact R a7 ⟨b6 _,DZ⟩
     exact(hU ol).2 (wA▸this)
    exact ih.tail ⟨d,θ,vi,su,hm,hc⟩
  exact R a7 ⟨b6 _,sI x (W a7 hx).2⟩
 have hz:Πe:E,Πx∈n4 e,x=oN e\/∃e':E,pM e'=oN e/\e'≠ι e/\x∈n4 e':=λe x hx=>by
  have sI:Πb,c0 (oG e) (oN e) b->b=oN e\/∃e':E,pM e'=oN e/\e'≠ι e/\b∈n4 e':=λb h=>by
   induction h with
   |refl=>exact a8 rfl
   |tail _ hs ih=>
    rename_i m c;obtain⟨d,θ,h1,h2,hm,hc⟩:=hs
    rcases ih with rfl| ⟨e',t3,ry,xl⟩
    ·exact a5 ⟨⟨d,θ⟩,hm,λhe=>h2 (Zz b7 he),R a7 ⟨b6 _,by rw[<-hc]⟩⟩
    ·by_cases ro:d=e'.1
     ·exact a5 ⟨e',t3,ry,R a7 ⟨b6 _,by rw[<-hc,ro]⟩⟩
     ·by_cases pY:d=B.J e'.1
      ·exact a8 (by rw[<-hc,pY,B.Q,<-t3])
      ·exact a5 ⟨e',t3,ry,R a7 ⟨b6 _,(W a7 xl).2.tail ⟨d,θ,ro,pY,hm,hc⟩⟩⟩
  exact sI x (W a7 hx).2
 have rN:dl E:=by
  by_contra tO
  have xL:Πd:B.D,BT.ai d:=λd=>by
   by_contra θ;exact tO ⟨⟨d,θ⟩⟩
  let sc:=b4.erase BT.o;let hV:ac B.D:=sc.biUnion λv=>if hv:v=BT.o then ∅ else{BT.ar v hv,B.J (BT.ar v hv)}
  have sF:(b4:ac B.D)⊆hV:=λd _=>by
   rcases xL d with ⟨v,hv,rfl⟩| ⟨v,hv,hd⟩
   ·exact R gM ⟨v,R b9 ⟨hv,b6 _⟩,by simp[hv]⟩
   ·exact R gM ⟨v,R b9 ⟨hv,b6 _⟩,by
     simp only[dif_neg hv,iV,ZQ];right;rw[<-hd,B.Q]⟩
  have se:a6 B.D<=2*(X (vO B)-1):=by
   have h1:=c8 sF;rw[c6]at h1
   calc a6 B.D<=N hV:=h1
    _<=∑v∈sc,N (if hv:v=BT.o then(∅ :ac B.D)else{BT.ar v hv,B.J (BT.ar v hv)}):=iR
    _<=∑_v∈sc,2:=e6 λv _=>by split_ifs;simp;exact jM
    _=2*N sc:=by simp[gO]
    _=2*(X (vO B)-1):=by rw[f6 (b6 _),c6];rfl
  have xf:=cZ G.D;have y5:X B.I=2*a6 G.D:=QI G;have yU:1<=X (vO B):= R d8 ⟨BT.o⟩;have y3:2<=a6 G.D:=(by obtain ⟨E0,Bv⟩:=ds M.J M.Q M.ab;have h1:=M.ag;have h2:=M.ak;have Δ:0<X (M.J.trans M.I):= R d8 ⟨V _ M.H⟩;change M.nO+1=X M.I at h1;change X M.I+X (M.J.trans M.I)=a6 G.D/2+2 at h2;omega);have sp:=Ρ;change X B.I+X (vO B)=a6 B.D/2+2 at sp;omega
 let ob:B.D->nR G.I:=λx=>match x with
  |.vm d|.mv d|.mc d|.cm d|.cv d|.vc d=>V G.I d
 have hl:Πx:B.D,ob (B.I x)=ob x:=λx=>by cases x<;>rfl
 let oa:nR B.I->nR G.I:=c3 ob λa b yz=>by
  obtain⟨n,hn⟩:=aV B.I yz
  have hi:Πm:ce,ob ((B.I^m) a)=ob a:=λm=>by
   induction m with|zero=>rfl|succ m ih=>rw[ZU,Zo,hl,ih]
  rw[<-hn,hi]
 let n8:nR G.I->nR B.I:=λq=>V B.I (l.cm q.out)
 have hu:Πq:nR G.I,oa (n8 q)=q:=λq=>by change V G.I q.out=q;exact Zi q
 have h8:e4 n8:=λq1 q2 h=>by
  have:=Zz oa h;rwa[hu,hu]at this
 let w:nR B.I->ce:=λt=>if∃q∈M.aB,n8 q=t then 1 else 0
 have uQ:Πt,w t<=1:=λt=>by dsimp[w];split_ifs<;>omega
 have DT:∑t:nR B.I,w t=M.nO:=by
  have:∑t:nR B.I,w t=N (b4.filter λt=>∃q∈M.aB,n8 q=t):=(by simp[w]);rw[this];exact lj (λt ht=>choose (W a7 ht).2)
   (λt ht=>(Z0 (W a7 ht).2).1)
   (λt1 AH t2 AG h=>by
    rw[<-(Z0 (W a7 AH).2).2,<-(Z0 (W a7 AG).2).2,h])
   (λq hq=>⟨n8 q,R a7 ⟨b6 _,q,hq,rfl⟩,h8 (Z0 (show∃q'∈M.aB,n8 q'=n8 q from ⟨q,hq,rfl⟩)).2⟩)
 obtain⟨e,Eb,Ci⟩:=QO pM oN ι (λx=>Zx (B.Q x.1))
  (λ_=>rfl) C2 n4 hU hI hF hz rN w uQ M.nO DT
 obtain⟨c9,k,hk,γ,oV,od,oE,oj,p0,oD,oK,pQ,pF⟩:=Λ e
 let CJ:ac (nR G.I):=b4.filter λq=>∃i:bN k,bV G (γ i)=a3 (a3 q);let C:ac (nR G.I):=CJ.erase r0;let Ν:ac (nR G.I):=M.aB.filter λq=>q∉C/\n8 q∈(n4 e)ᶜ;let Ξ:ac (nR G.I):=M.aB.filter λq=>q∉C/\n8 q∈n4 e
 have μ:N C<=2*nP:=by
  let F1:=(BT.aj (V (vO B) e.1)).filter λu=>match bV G u.out with|a3 (a3 q)=>q≠r0|_=>fz
  let F2:=(BT.aj (V (vO B) (B.J e.1))).filter λu=>match bV G u.out with|a3 (a3 q)=>q≠r0|_=>fz
  have h1:O F1<=nP:= E8 (hX _) (ac.sup_le λq _=>hR q);have h2:O F2<=nP:= E8 (hX _) (ac.sup_le λq _=>hR q)
  have ot:C⊆(nI (F1++F2)).image λu=>match bV G u.out with
   |a3 (a3 q)=>q|_=>r0:=λq hq=>by
   rcases W b9 hq with ⟨vu,vG⟩
   obtain⟨i,hi⟩:=(W a7 vG).2;let u:=V (vO B) (γ i)
   have sv:bV G u.out=a3 (a3 q):=by
    have pj:=Zh (Zi u);obtain⟨n,hn⟩:=pj
    have tJ:Πx:l G.D,bV G (K (vO B) x)=bV G x:=λx=>by
     have:=eE G (K (vO B) x);have uP:(vO B) (K (vO B) x)=x:=Zv _ x;change bV G ((vO B) (K (vO B) x))=_ at this;rw[uP]at this;exact this.symm
    have hp:Πm:fV,Πx:l G.D,bV G (((vO B)^m) x)=bV G x:=λm=>by
     induction m using f0 with
     |zero=>intro _;rfl
     |succ m ih=>intro x;rw[jk];change bV G ((vO B^(m:fV)) (vO B x))=_;rw[ih (vO B x)];exact eE G x
     |pred m ih=>intro x;rw[jN];change bV G ((vO B^(-(m:fV))) (K (vO B) x))=_;rw[ih (K (vO B) x)];exact tJ x
    have h1:=hp n u.out;change bV G ((vO B^n) u.out)=bV G u.out at h1;rw[hn]at h1;exact E8 h1.symm hi
   refine R d0 ⟨u,?_,by simp[sv]⟩
   rw[gL,f3]
   rcases oE i with h'|h'
   ·left;exact R kg ⟨h',by simp[sv,vu]⟩
   ·right;exact R kg ⟨h',by simp[sv,vu]⟩
  calc N C<=N ((nI (F1++F2)).image _):=c8 ot
   _<=(N (nI (F1++F2))):=lW
   _<=(O (F1++F2)):=ae.toFinset_card_le _
   _= (O F1)+O F2:=ZW
   _<=2*nP:=by omega
 have h5:3*N Ν<=2*M.nO+2:=by
  have ss:N Ν<=∑t∈(n4 e)ᶜ,w t:=by
   have h1:N (Ν.image n8)=N Ν:=ja _ h8;rw[<-h1]
   calc N (Ν.image n8)=∑_t∈Ν.image n8,1:=by simp
    _<=∑t∈Ν.image n8,w t:=e6 λt ht=>by
     rcases W d0 ht with ⟨q,hq,rfl⟩
     exact le_of_eq (if_pos ⟨q,(W a7 hq).1,rfl⟩).symm
    _<=∑t∈(n4 e)ᶜ,w t:=kG λt ht=>by
     rcases W d0 ht with ⟨q,hq,rfl⟩
     exact(W a7 hq).2.2
  omega
 have χ:3*N Ξ<=2*M.nO+2:=by
  have ss:N Ξ<=∑t∈n4 e,w t:=by
   have h1:N (Ξ.image n8)=N Ξ:=ja _ h8;rw[<-h1]
   calc N (Ξ.image n8)=∑_t∈Ξ.image n8,1:=by simp
    _<=∑t∈Ξ.image n8,w t:=e6 λt ht=>by
     rcases W d0 ht with ⟨q,hq,rfl⟩
     exact le_of_eq (if_pos ⟨q,(W a7 hq).1,rfl⟩).symm
    _<=∑t∈n4 e,w t:=kG λt ht=>by
     rcases W d0 ht with ⟨q,hq,rfl⟩
     exact(W a7 hq).2.2
  omega
 refine⟨Ν,Ξ,C,?_,?_,?_,?_,h5,χ,μ,?_⟩
 ·exact R jG λq h1 h2=>(W a7 h2).2.2|>λhs=>(W f_ (W a7 h1).2.2) hs
 ·exact R jG λq h1 h2=>(W a7 h1).2.1 h2
 ·exact R jG λq h1 h2=>(W a7 h1).2.1 h2
 ·ext q;simp only[mem_union,a7,Ν,Ξ,C,b9]
  constructor
  ·rintro((⟨hq,_,_⟩| ⟨hq,_,_⟩)| ⟨Bq,CV⟩)
   ·exact hq
   ·exact hq
   ·exact R b9 ⟨Bq,b6 _⟩
  ·intro hq;by_cases hC:q∈C
   ·exact a5 (W b9 hC)
   ·by_cases hs:n8 q∈n4 e
    ·exact a8 (a5 ⟨hq,λh1=>hC (R b9 h1),hs⟩)
    ·exact a8 (a8 ⟨hq,λh1=>hC (R b9 h1),R f_ hs⟩)
 ·
  have CG:=hB e c9 oj p0 (oV▸pF ⟨0,by omega⟩)
  have hD:Πq:nR G.I,q∉CJ->Πx:B.D,ob x=q->(c9 x↔c9 (l.cm q.out)):=by
   intro q hq x hx
   have oo:Πy:B.D,bV G y=a3 (a3 q)->Πi:bN k,y≠γ i/\y≠B.J (γ i):=λy hy i=>by
    refine⟨λhe=>hq (R a7 ⟨b6 _,i,he▸hy⟩),λhe=>?_⟩
    have:fR k:=⟨by omega⟩;let j:bN k:=⟨(i.1+1)%k,ZP _ (by omega)⟩;have zi:j=⟨(i.1+1)%k,ZP _ (by omega)⟩:=rfl
    have rH:(j.1+k-1)%k=i.1:=by
     simp only[j];by_cases rn:i.1+1<k
     ·rw[Z4 rn,show i.1+1+k-1=k+i.1 by omega,g9,Z4 i.2]
     ·have o7:i.1+1=k:=by omega
      rw[o7,ko,show 0+k-1=k-1 by omega,Z4 (by omega)];omega
    have Χ:bV G (γ j)=bV G (B.J (γ i)):=oC _ _ (by have:=oK j;rwa[show (⟨(j.1+k-1)%k,ZP _ (by omega)⟩:bN k)=i from c_ rH]at this)
    exact hq (R a7 ⟨b6 _,j,E8 Χ (he▸hy)⟩)
   have hH:Πd:G.D,V G.I d=q->(c9 (l.cm d)↔c9 (l.cm (G.I d))):=λd hd=>by
    have h1:c9 (l.cm d)↔c9 (l.mc d):=(oD (l.cm d) (oo _ (by simp[bV,hd]))).symm;have h2:c9 (l.mc d)↔c9 (l.cv d):=(oj (l.mc d)).symm;have h3:c9 (l.cv d)↔c9 (l.vc (G.I.symm d)):=(oD (l.cv d) (oo _ (by simp[bV,hd]))).symm;have h4:c9 (l.vc (G.I.symm d))↔c9 (l.cm (G.I.symm d)):=(oj (l.vc (G.I.symm d))).symm
    have hb:c9 (l.cm (G.I d))↔c9 (l.cm d):=by
     have wO:V G.I (G.I d)=q:= E8 (Zg (Zl ⟨(1:fV),by simp⟩)) hd;have s1:=(oD (l.cm (G.I d)) (oo _ (by simp[bV,wO]))).symm;have s2:=(oj (l.mc (G.I d))).symm;have s3:=(oD (l.cv (G.I d)) (oo _ (by simp[bV,wO]))).symm;have s4:c9 (B.J (l.cv (G.I d)))↔c9 (l.cm d):=(by change c9 (l.vc (G.I.symm (G.I d)))↔c9 (l.cm d);rw[na];exact(oj (l.vc d)).symm);exact E8 s1 (s2.trans (s3.trans s4))
    exact hb.symm
   have hS:Πd:G.D,V G.I d=q->(c9 (l.cm d)↔c9 (l.cm q.out)):=λd hd=>by
    obtain⟨n,hn⟩:=aV G.I (Zh (E8 hd (Zi q).symm))
    have hi:Πm:ce,c9 (l.cm ((G.I^m) d))↔c9 (l.cm d):=λm=>by
     induction m with
     |zero=>rfl
     |succ m ih=>
      rw[ZU,Zo];have DN:V G.I ((G.I^m) d)=q:= E8 (Zg (Zl ⟨(m:fV),by rw[d3]⟩)) hd
      exact E8 (hH _ DN).symm ih
    exact E8 (hi n).symm (by rw[hn])
   cases x with
   |cm d=>exact hS d hx
   |mv d=>exact E8 (oj (l.cm d)) (hS d hx)
   |vc d=>exact E8 (oj (l.mv d)) (E8 (oj (l.cm d)) (hS d hx))
   |mc d=>exact E8 (oD (l.cm d) (oo _ (Zz (a3∘ a3) hx))) (hS d hx)
   |cv d=>exact E8 (oj (l.mc d)) (E8 (oD (l.cm d) (oo _ (Zz (a3∘ a3) hx))) (hS d hx))
   |vm d=>exact E8 (oj (l.cv d)) (E8 (oj (l.mc d)) (E8 (oD (l.cm d) (oo _ (Zz (a3∘ a3) hx))) (hS d hx)))
  have hg:Πx y:G.D,V G.J x=V G.J y->x=y\/x=G.J y:=λx y h=>by
   obtain⟨n,hn⟩:=aV G.J (Zh h)
   have xK:Πm:ce,(G.J^m) x=x\/(G.J^m) x=G.J x:=λm=>by
    induction m with|zero=>exact a8 rfl|succ m ih=>
     rw[ZU,Zo];rcases ih with h'|h'
     ·exact a5 (by rw[h'])
     ·exact a8 (by rw[h',G.Q])
   rcases xK n with h'|h'
   ·exact a8 (E8 h'.symm hn)
   ·exact a5 (by rw[<-hn,h',G.Q])
  let u0:=V (vO B) e.1;let v0:=V (vO B) (B.J e.1)
  let yn:=ic (show∃a:ce,(BT.nS^[a]) v0∈BT.aj u0 from
   ⟨BT.ah v0,by rw[BT.al];exact BT.aA u0⟩)
  let CC:=(BT.nS^[yn]) v0
  have re:CC∈BT.aj u0:=f9 (show∃a:ce,(BT.nS^[a]) v0∈BT.aj u0 from
   ⟨BT.ah v0,by rw[BT.al];exact BT.aA u0⟩)
  have hW:yn<=BT.ah v0:=gF _ (by rw[BT.al];exact BT.aA u0);have uA:Πj<yn,(BT.nS^[j]) v0∉BT.aj u0:=λj hj=>i4 _ hj;let CI:ac G.D:=b4.filter λd=>∃e_w:nR G.J,bV G CC.out=a3 (a4 e_w)/\V G.J d=e_w
  have hY:N CI<=2:=by
   rcases p5:bV G CC.out with u|e_w|q
   ·have:CI=∅:= R jv λd hd=>by
     obtain⟨e',pX,_⟩:=(W a7 hd).2;rw[p5]at pX;cases pX
    rw[this];simp
   ·have ot:CI⊆{e_w.out,G.J e_w.out}:=λd hd=>by
     obtain⟨e',pX,ro⟩:=(W a7 hd).2;rw[p5]at pX;have h1:V G.J d=V G.J e_w.out:=by rw[ro,(gy (ip pX)).symm];exact(Zi e_w).symm
     rcases hg d e_w.out h1 with rfl|rfl<;>simp
    exact E8 (c8 ot) jM
   ·have:CI=∅:= R jv λd hd=>by
     obtain⟨e',pX,_⟩:=(W a7 hd).2;rw[p5]at pX;cases pX
    rw[this];simp
  have hQ:Πd:G.D,d∉CI->V G.I d∉CJ->V G.I (G.J d)∉CJ->(c9 (l.cm (V G.I d).out)↔c9 (l.cm (V G.I (G.J d)).out)):=λd rZ zd zc=>by
   have hw:Π(v:nR (vO B)),v≠CC->(Πj:bN k,V (vO B) (γ j)=v->∃r:bN k,V (vO B) (γ r)=BT.nS v):=λv za j hj=>by
    by_cases DA:v=BT.o
    ·exact⟨j,by rw[hj,DA];simp[Aa.nS]⟩
    ·have:fR k:=⟨by omega⟩
     let jp:bN k:=⟨(j.1+1)%k,ZP _ (by omega)⟩;let jm:bN k:=j-1
     have CR:(jp.1+k-1)%k=j.1:=by
      simp only[jp];by_cases rn:j.1+1<k
      ·rw[Z4 rn,show j.1+1+k-1=k+j.1 by omega,g9,Z4 j.2]
      ·have:j.1+1=k:=by omega
       rw[this,ko,show 0+k-1=k-1 by omega,Z4 (by omega)];omega
     have h6:V (vO B) (B.J (γ jm))=v:= E8 (Zg (by have:=oK j;rwa[show (⟨(j.1+k-1)%k,ZP _ (by omega)⟩:bN k)=jm from by apply c_;simp[jm,mI];by_cases h0:j.1=0;simp[h0,Z4 (show 1<k by omega),Z4 (show k-1<k by omega)];rw[Z4 (show 1<k by omega),show j.1+k-1=k+(j.1-1) by omega,g9,Z4 (show j.1-1<k by omega),show k-1+j.1=k+(j.1-1) by omega,g9,Z4 (show j.1-1<k by omega)]]at this)).symm hj;have ο:V (vO B) (B.J (γ j))=V (vO B) (γ jp):=Zg (show d2 (vO B) (γ jp) (B.J (γ j)) from by have:=oK jp;rwa[show (⟨(jp.1+k-1)%k,ZP _ (by omega)⟩:bN k)=j from c_ CR]at this).symm
     by_cases EP:γ j=BT.ar v DA
     ·exact⟨jp,by rw[<-ο,EP];unfold Aa.nS;rw[dif_neg DA]⟩
     ·by_cases vj:B.J (γ jm)=BT.ar v DA
      ·have:γ jm=B.J (BT.ar v DA):=by rw[<-vj,B.Q]
       exact⟨jm,by
        have tK:V (vO B) (B.J (BT.ar v DA))=BT.nS v:=by unfold Aa.nS;rw[dif_neg DA]
        rw[this,tK]⟩
      ·
       exfalso;apply za
       have hf:Π(x y z:nR (vO B)),x∈BT.aj z->y∈BT.aj z->BT.ah x=BT.ah y->x=y:=λx y z hx hy hd=>by
        obtain⟨i1,h1,wQ⟩:=W (BT.af z x) hx;obtain⟨i2,h2,Dj⟩:=W (BT.af z y) hy;have tf:=BT.aa z i1 h1;rw[wQ]at tf;have Dv:=BT.aa z i2 h2;rw[Dj]at Dv
        rw[<-wQ,<-Dj,show i1=i2 by omega]
       have hh:Π(d':B.D),BT.ai d'->V (vO B) d'=v->d'≠BT.ar v DA->∃c:nR (vO B),c=V (vO B) (B.J d')/\BT.nS c=v/\BT.ah c=BT.ah v+1:=λd' tN EJ ry=>by
        rcases tN with ⟨c,hc,rfl⟩| ⟨c,hc,DS⟩
        ·exact absurd (by have:c=v:= E8 (BT.ay c hc).symm EJ;subst this;rfl) ry
        ·have rr:B.J d'=BT.ar c hc:=DS
         have h2:V (vO B) (B.J (BT.ar c hc))=v:=(by rw[<-DS,B.Q];exact EJ);have rG:BT.nS c=v:=(by unfold Aa.nS;rw[dif_neg hc];exact h2);refine⟨c,by rw[rr];exact(BT.ay c hc).symm,rG,?_⟩
         have:=BT.aG hc;rw[rG]at this;omega
       have wj:Πi j:bN k,i≠j->V (vO B) (γ i)≠V (vO B) (γ j):=λi j DL sp=>DL (pQ i j (Zh sp))
       by_cases tP:j.1=0
       ·have ra:v=u0:=by rw[<-hj,show j=⟨0,by omega⟩ from c_ tP,oV]
        have og:jm.1≠0:=λh=>by
         have C8:jm=⟨0,by omega⟩:=c_ h
         have:v0=u0:=by rw[<-ra,<-h6,C8,oV]
         exact DO e.1 this.symm
        obtain⟨c,wR,td,ou⟩:=hh (B.J (γ jm)) (R (BT.aw _) (od jm og)) h6 vj
        have C9:c∈BT.aj v0:=by
         rw[B.Q]at wR
         rcases wR▸oE jm with h|h
         ·exfalso;obtain⟨i,hi,pW⟩:=W (BT.af u0 c) h
          have sE:=BT.aa u0 i hi;rw[pW,ou,ra]at sE;omega
         ·exact h
        obtain⟨i,hi,pW⟩:=W (BT.af v0 c) C9;have ς:(BT.nS^[i+1]) v0=u0:=(by rw[i',pW,td,ra]);have Dm:yn<=i+1:=gF _ (by rw[ς];exact R (BT.af u0 u0) ⟨0,ce.zero_le _,rfl⟩)
        have uk:i+1<=yn:=by
         by_contra rn;push fg at rn
         have BV:BT.ah CC<=BT.ah u0:=by
          obtain⟨t,ht,tN⟩:=W (BT.af u0 CC) re
          have:=BT.aa u0 t ht;rw[tN]at this;omega
         have pk:i+1<=BT.ah v0:=(by have wr:=BT.aa v0 i hi;rw[pW,ou,ra]at wr;have Cm:BT.ah v0-i=BT.ah u0+1:=wr.symm;have zU:0<BT.ah u0+1:=iZ _;omega);have h1:=BT.aa v0 (i+1) pk;have h2:=BT.aa v0 yn hW;rw[ς]at h1;change BT.ah CC=BT.ah v0-yn at h2;omega
        rw[ra,<-ς,show i+1=yn by omega]
       ·by_cases ER:jm.1=0
        ·have th:v=v0:=by rw[<-h6,show jm=⟨0,by omega⟩ from c_ ER,oV]
         obtain⟨c,wR,td,ou⟩:=hh (γ j) (od j tP) hj EP
         have C9:c∈BT.aj u0:=by
          rcases(show c=V (vO B) (γ jp) by rw[wR,ο])▸oE jp with h|h
          ·exact h
          ·exfalso;obtain⟨i,hi,pW⟩:=W (BT.af v0 c) h
           have sE:=BT.aa v0 i hi;rw[pW,ou,th]at sE;omega
         have oz:(BT.nS^[0]) v0∈BT.aj u0:=by
          simp only[m3,id_eq,<-th];obtain⟨i,hi,pW⟩:=W (BT.af u0 c) C9
          exact R (BT.af u0 v) ⟨i+1,by
           have:=BT.aa u0 i hi;rw[pW,ou]at this;omega,
           by rw[i',pW,td]⟩
         have sn:yn=0:=m2 (gF _ oz);simp[CC,sn,th]
        ·obtain⟨c1,ti,rs,tg⟩:=hh (γ j) (od j tP) hj EP
         obtain⟨c2,CD,CP,Do⟩:=hh (B.J (γ jm)) (R (BT.aw _) (od jm ER)) h6 vj
         have Dz:c1≠c2:=λh=>by
          have rp:V (vO B) (γ jp)=V (vO B) (γ jm):=(by rw[<-ο,<-ti,h,CD,B.Q]);have C3:jp=jm:=pQ jp jm (Zh rp);have hv:=Zz gP C3;have Ce:2<=k:=hk;have sJ:jp.1=(j.1+1)%k:=rfl
          have zN:jm.1=j.1-1:=by
           change(j-1:bN k).1=j.1-1;rw[mI,bN.val_one' (n:=k),Z4 (show 1<k by omega)];rw[show k-1+j.1=k+(j.1-1) by omega,g9,Z4 (by omega)]
          by_cases h2:k=2
          ·have:jm.1=0:=by omega
           exact absurd this ER
          ·by_cases rn:j.1+1<k
           ·have:jp.1=j.1+1:=Z4 rn;omega
           ·have:jp.1=0:=by rw[sJ,show j.1+1=k by omega,ko]
            omega
         have CN:c1∈BT.aj u0\/c1∈BT.aj v0:=(by rw[ti,ο];exact oE jp);have nL:c2∈BT.aj u0\/c2∈BT.aj v0:=by rw[CD,B.Q];exact oE jm
         have hK:(c1∈BT.aj u0/\c2∈BT.aj v0)\/(c1∈BT.aj v0/\c2∈BT.aj u0):=by
          rcases CN with h1|h1<;>rcases nL with h2|h2
          ·exact absurd (hf c1 c2 u0 h1 h2 (by omega)) Dz
          ·exact a8 ⟨h1,h2⟩
          ·exact a5 ⟨h1,h2⟩
          ·exact absurd (hf c1 c2 v0 h1 h2 (by omega)) Dz
         have n':Πca cb:nR (vO B),ca∈BT.aj u0->cb∈BT.aj v0->BT.nS ca=v->BT.nS cb=v->BT.ah ca=BT.ah v+1->BT.ah cb=BT.ah v+1->ca≠cb->v=CC:=λca cb ha hb Μ Dk CF pD ue=>by
          obtain⟨iu,rM,uT⟩:=W (BT.af u0 ca) ha;obtain⟨iv,s_,tT⟩:=W (BT.af v0 cb) hb
          have DB:v∈BT.aj u0:=R (BT.af u0 v) ⟨iu+1,by
           have:=BT.aa u0 iu rM;rw[uT,CF]at this;omega,
           by rw[i',uT,Μ]⟩
          have Di:(BT.nS^[iv+1]) v0=v:=(by rw[i',tT,Dk]);have Dm:yn<=iv+1:=gF _ (by rw[Di];exact DB)
          have Dl:yn=iv+1:=by
           by_contra zK
           have rn:yn<=iv:=by omega
           have h7:(BT.nS^[iv-yn]) CC=cb:=by
            change(BT.nS^[iv-yn]) ((BT.nS^[yn]) v0)=cb;rw[<-mS,show iv-yn+yn=iv by omega,tT]
           have yO:BT.ah CC=BT.ah v0-yn:=BT.aa v0 yn hW;have w6:BT.ah cb=BT.ah v0-iv:=(by have:=BT.aa v0 iv s_;rwa[tT]at this);obtain⟨s,hs,wP⟩:=W (BT.af u0 CC) re;have yP:BT.ah CC=BT.ah u0-s:=(by have:=BT.aa u0 s hs;rwa[wP]at this);have w8:BT.ah ca=BT.ah u0-iu:=(by have:=BT.aa u0 iu rM;rwa[uT]at this);have sz:iu-s=iv-yn:=by omega
           have hZ:(BT.nS^[iu-s]) CC=ca:=by
            rw[<-wP,<-mS,show iu-s+s=iu by omega,uT]
           exact ue (by rw[<-hZ,sz,h7])
          rw[<-Di,<-Dl]
         rcases hK with ⟨h1,h2⟩| ⟨h1,h2⟩
         ·exact n' c1 c2 h1 h2 rs CP tg Do Dz
         ·exact n' c2 c1 h2 h1 CP rs Do tg Dz.symm
   have sV:Πi:bN k,l.vm d≠γ i/\l.vm d≠B.J (γ i):=by
    have o6:Π(j:bN k),V (vO B) (γ j)=V (vO B) (l.mv (G.J d))->fz:=λj hj=>by
     let m:=V (vO B) (l.mv (G.J d));have ru:bV G m.out=a3 (a4 (V G.J d)):= E8 (oC m.out (l.mv (G.J d)) (Zh (Zi m))) (Zz (a3∘ a4) (Zg (Zl ⟨(1:fV),by simp⟩)))
     have oP:m≠CC:=λhm=>rZ (R a7
      ⟨b6 _,V G.J d,by rw[<-hm];exact ru,rfl⟩)
     have hO:m≠BT.o:=λhm=>by
      have:bV G m.out=a3 (a3 r0):=by rw[hm,ζ];have hv:=oC (V (vO B) (l.cm r0.out)).out (l.cm r0.out) (Zh (Zi (V (vO B) (l.cm r0.out))));exact hv.trans (Zz (a3∘ a3) (Zi r0))
      rw[ru]at this;cases this
     obtain⟨r,hr⟩:=hw m oP j hj;obtain⟨x,tc,xJ⟩:=hN m hO (V G.J d) ru
     have rt:bV G (γ r)=a3 (a3 (V G.I x)):=by
      have:=oC (γ r) (BT.nS m).out (Zh (hr.trans (Zi _).symm))
      exact E8 this xJ
     rcases hg x d tc with rfl|rfl
     ·exact zd (R a7 ⟨b6 _,r,rt⟩)
     ·exact zc (R a7 ⟨b6 _,r,rt⟩)
    intro i;constructor
    ·intro he
     have DS:B.J (γ i)=l.mv (G.J d):=by rw[<-he];rfl
     have:fR k:=⟨by omega⟩;let j:bN k:=⟨(i.1+1)%k,ZP _ (by omega)⟩
     have rJ:(j.1+k-1)%k=i.1:=by
      simp only[j];by_cases rn:i.1+1<k
      ·rw[Z4 rn,show i.1+1+k-1=k+i.1 by omega,g9,Z4 i.2]
      ·have:i.1+1=k:=by omega
       rw[this,ko,show 0+k-1=k-1 by omega,Z4 (by omega)];omega
     exact o6 j (E8 (Zg (by have:=oK j;rwa[show (⟨(j.1+k-1)%k,ZP _ (by omega)⟩:bN k)=i from c_ rJ]at this)) (Zz (V (vO B)) DS))
    ·intro he;have DS:γ i=l.mv (G.J d):=(by have:=Zz B.J he;rw[B.Q]at this;exact this.symm);exact o6 i (Zz (V (vO B)) DS)
   have h1:=hD _ zd (l.vm d) rfl;have h2:=hD _ zc (l.mv (G.J d)) rfl;have h3:c9 (l.vm d)↔c9 (l.mv (G.J d)):=(oD (l.vm d) sV).symm;exact E8 h1.symm (E8 h3 h2)
  have hA:Πq∈CJ,(∃t∈(n4 e)ᶜ,oa t=q)/\(∃t∈n4 e,oa t=q):=λq hq=>by
   obtain⟨i,hi⟩:=(W a7 hq).2
   have DW:ob (γ i)=q:=by
    cases hy:γ i<;>simp[bV,hy]at hi⊢<;>exact hi
   have Dy:ob (B.I (B.J (γ i)))=q:=by
    cases hy:γ i<;>simp[bV,hy]at hi⊢
    ·exact hi
    ·change V G.I (G.I.symm _)=q;exact E8 (Zg (⟨(1:fV),by simp⟩:d2 G.I _ _)) hi
   have DR:V B.I (γ i)∈(n4 e)ᶜ:=(by rw[f_,CG];push fg;exact W (oJ c9 oj (γ i) (V B.I (γ i)).out (Zh (Zi (V B.I (γ i))).symm)) (pF i).1);have vg:V B.I (B.I (B.J (γ i)))∈n4 e:=(by rw[CG];intro h;apply(pF i).2;have h1:=R (oJ c9 oj (B.I (B.J (γ i))) (V B.I (B.I (B.J (γ i)))).out (Zh (Zi (V B.I (B.I (B.J (γ i))))).symm)) h;exact W (oj (B.J (γ i))) h1);exact⟨⟨_,DR,DW⟩,⟨_,vg,Dy⟩⟩
  have hJ:Πwi wl:nR B.I,wi∈n4 e->wl∈n4 e->c0 (oG e) wi wl:=λwi wl h1 h2=> E8 (hE e _ _ (W a7 h1).2) (W a7 h2).2
  have hG:Πwi wl:nR B.I,wi∈(n4 e)ᶜ->wl∈(n4 e)ᶜ->c0 (oG e) wi wl:=λwi wl h1 h2=>by
   have rp:wi∈n4 (ι e):=(by rwa[hI]);have sC:wl∈n4 (ι e):=(by rwa[hI]);have D5:= E8 (hE (ι e) _ _ (W a7 rp).2) (W a7 sC).2
   have tU:Πa b,c0 (oG (ι e)) a b->c0 (oG e) a b:=λa b h=>by
    induction h with
    |refl=>exact Z9
    |tail _ hs ih=>obtain⟨d,θ,wK,tM,ha,hb⟩:=hs;exact ih.tail ⟨d,θ,by simpa[ι,B.Q]using tM,wK,ha,hb⟩
   exact tU _ _ D5
  have hM:Π(S:ac (nR B.I)) (ow:ac (nR G.I)),(S=n4 e/\ow=Ν\/S=(n4 e)ᶜ/\ow=Ξ)->(∃t∈S,oa t=r0)->(Πq:nR G.I,q∉ow->∃t∈S,oa t=q)->Ac.OC G ow M.H:=λS ow xQ ⟨t0,tZ,x6⟩ sF q hq=>by
   obtain⟨tq,uS,vk⟩:=sF q hq
   have h9:Πt∈S,oa t∉ow:=λt zb uN=>by
    rcases xQ with ⟨rfl,rfl⟩| ⟨rfl,rfl⟩
    ·have κ:oa t∉CJ:=λhc=>(W a7 uN).2.1
      (R b9 ⟨(W b9 (W a7 uN).1).1,hc⟩)
     have h1:¬c9 t.out:=W (CG t) zb
     have h2:c9 (l.cm (oa t).out):=by
      by_contra hn
      exact(W f_ (W a7 uN).2.2)
       (R (CG (n8 (oa t))) λhp=>hn (R (oJ c9 oj (l.cm (oa t).out) (n8 (oa t)).out (Zh (Zi (n8 (oa t))).symm)) hp))
     have oU:ob t.out=oa t:=by
      have:=Zz oa (Zi t);exact this
     exact h1 (R (hD _ κ t.out oU) h2)
    ·have κ:oa t∉CJ:=λhc=>(W a7 uN).2.1
      (R b9 ⟨(W b9 (W a7 uN).1).1,hc⟩)
     have h1:c9 t.out:=gv.mp λhn=>(W f_ zb) (R (CG t) hn)
     have h2:¬c9 (l.cm (oa t).out):=by
      have:=W (CG (n8 (oa t))) (W a7 uN).2.2
      exact λhp=>this (W (oJ c9 oj (l.cm (oa t).out) (n8 (oa t)).out (Zh (Zi (n8 (oa t))).symm)) hp)
     have oU:ob t.out=oa t:=Zz oa (Zi t);exact h2 (W (hD _ κ t.out oU) h1)
   have ov:Πa b,oG e a b->a∈S->b∈S:=λa b ⟨d,θ,h1,h2,ha,hb⟩ xP=>by
    rcases xQ with ⟨rfl,_⟩| ⟨rfl,_⟩
    ·exact R a7 ⟨b6 _,(W a7 xP).2.tail ⟨d,θ,h1,h2,ha,hb⟩⟩
    ·rw[f_]at xP⊢;intro te
     exact xP (R a7 ⟨b6 _,(W a7 te).2.tail
      ⟨B.J d,λh'=>θ (W (BT.aw d) h'),λhe=>h2 (by rw[<-he,B.Q]),λhe=>h1 (nw B.J he),hb,by rwa[B.Q]⟩⟩)
   have DQ:c0 (oG e) t0 tq:=by
    rcases xQ with ⟨rfl,_⟩| ⟨rfl,_⟩
    ·exact hJ _ _ tZ uS
    ·exact hG _ _ tZ uS
   have rb:Πa b,c0 (oG e) a b->a∈S->c0 (Ac.OA G ow) (oa a) (oa b)/\b∈S:=λa b h=>by
    induction h with
    |refl=>intro ha;exact⟨Z9,ha⟩
    |tail _ hs ih=>
     intro ha;obtain⟨hp,uO⟩:=ih ha;have te:=ov _ _ hs uO;obtain⟨d,θ,h1,h2,EH,tL⟩:=hs
     have sl:ob d∉ow:=by
      have:ob d=oa _:=Zz oa EH;rw[this];exact h9 _ uO
     have n2:ob (B.J d)∉ow:=by
      have:ob (B.J d)=oa _:=Zz oa tL;rw[this];exact h9 _ te
     have tS:c0 (Ac.OA G ow) (ob d) (ob (B.J d)):=by
      cases d with
      |vm x=>exact Zb ⟨sl,n2,x,G.J x,rfl,rfl,a8 rfl⟩
      |mv x=>exact Zb ⟨sl,n2,x,G.J x,rfl,rfl,a8 rfl⟩
      |mc x|cm x|cv x|vc x=>
       change c0 _ (V G.I x) (V G.I _);have o5:V G.I (G.I.symm x)=V G.I x:=Zg ⟨(1:fV),by simp⟩;have sG:V G.I (G.I x)=V G.I x:=Zg (Zl ⟨(1:fV),by simp⟩)
       try rw[o5]
       try rw[sG]
       try exact Z9
     have CK:c0 (Ac.OA G ow) (oa (V B.I d)) (oa (V B.I (B.J d))):=tS;rw[EH,tL]at CK;exact⟨hp.trans CK,te⟩
   simpa[x6,vk]using(rb t0 tq DQ tZ).1
  have s5:Πd:G.D,V G.I d∉C->V G.I d≠r0->d∉CI->d∉Ac.fS G Ν->d∉Ac.fS G Ξ->fZ:=λ_ _ _ _ _ _=>trivial
  have ho:Πd:G.D,d∉CI->V G.I d∉CJ->V G.I (G.J d)∉CJ->(n8 (V G.I d)∈n4 e↔n8 (V G.I (G.J d))∈n4 e):=λd rZ h1 h2=>by
   rw[CG,CG];have EI:=oJ c9 oj (n8 (V G.I d)).out (l.cm (V G.I d).out) (Zh (Zi (n8 (V G.I d))));have oB:=oJ c9 oj (l.cm (V G.I (G.J d)).out) (n8 (V G.I (G.J d))).out (Zh (Zi (n8 (V G.I (G.J d)))).symm);exact ky (EI.trans (E8 (hQ d rZ h1 h2) oB))
  by_cases Ο:r0∈CJ
  ·
   right;right
   have tV:Πq:nR G.I,q∉Ξ->∃t∈(n4 e)ᶜ,oa t=q:=λq hq=>by
    by_cases CV:q∈CJ;exact(hA q CV).1
    ·have CE:q≠r0:=λh=>CV (h▸Ο)
     have Ψ:q∉C:=λh=>CV (W b9 h).2;refine⟨n8 q,?_,hu q⟩
     rw[f_];intro hs;exact hq (R a7 ⟨R b9 ⟨CE,b6 _⟩,Ψ,hs⟩)
   have n9:Πq:nR G.I,q∉Ν->∃t∈n4 e,oa t=q:=λq hq=>by
    by_cases CV:q∈CJ;exact(hA q CV).2
    ·have CE:q≠r0:=λh=>CV (h▸Ο)
     have Ψ:q∉C:=λh=>CV (W b9 h).2;refine⟨n8 q,?_,hu q⟩
     by_contra hs
     exact hq (R a7 ⟨R b9 ⟨CE,b6 _⟩,Ψ,R f_ hs⟩)
   have uU:N (Ac.fS G Ν)+N (Ac.fS G Ξ)<=M.ao+L*N C+2:=by
    have DC:fn (Ac.fS G Ν) (Ac.fS G Ξ):=
     R jG λd h1 h2=>
      (W f_ (W a7 (W a7 h1).2.2).2.2)
       (W a7 (W a7 h2).2.2).2.2
    have ot:Ac.fS G Ν∪Ac.fS G Ξ⊆
     (nI (fL G.I M.H)∪C.biUnion λq=>nI (fL G.I q.out))∪CI:=by
     intro d hd
     by_cases pK:d∈CI
     ·exact jf _ pK
     ·refine iy _ ?_
      rcases W mem_union hd with hL|E6
      ·rcases W a7 hL with ⟨_,p9,tG⟩
       by_cases CO:V G.I d=r0
       ·exact iy _ (R gL (R (aq G.I M.H d) (Zh CO.symm)))
       ·by_cases pN:V G.I d∈C
        ·exact jf _ (R gM ⟨V G.I d,pN,R gL (R (aq G.I (V G.I d).out d) (Zh (Zi (V G.I d))))⟩)
        ·exfalso
         have rE:n8 (V G.I d)∈n4 e:=by
          by_contra hn;exact p9 (R a7 ⟨R b9 ⟨CO,b6 _⟩,pN,R f_ hn⟩)
         have sA:n8 (V G.I (G.J d))∉n4 e:=f_.mp (W a7 tG).2.2
         exact sA ((ho d pK (λh=>pN (R b9 ⟨CO,h⟩))
          (λh=>(W a7 tG).2.1 (R b9 ⟨(W b9 (W a7 tG).1).1,h⟩))).mp rE)
      ·rcases W a7 E6 with ⟨_,p8,tF⟩
       by_cases CO:V G.I d=r0
       ·exact iy _ (R gL (R (aq G.I M.H d) (Zh CO.symm)))
       ·by_cases pN:V G.I d∈C
        ·exact jf _ (R gM ⟨V G.I d,pN,R gL (R (aq G.I (V G.I d).out d) (Zh (Zi (V G.I d))))⟩)
        ·exfalso
         have rE:n8 (V G.I d)∉n4 e:=λhs=>p8 (R a7 ⟨R b9 ⟨CO,b6 _⟩,pN,hs⟩);have sA:n8 (V G.I (G.J d))∈n4 e:=(W a7 tF).2.2
         exact rE ((ho d pK (λh=>pN (R b9 ⟨CO,h⟩))
          (λh=>(W a7 tF).2.1 (R b9 ⟨(W b9 (W a7 tF).1).1,h⟩))).mpr sA)
    rw[<-j3 DC]
    calc N (Ac.fS G Ν∪Ac.fS G Ξ)
     <=(N ((nI (fL G.I M.H)∪C.biUnion λq=>nI (fL G.I q.out))∪CI)):=c8 ot
     _<=(N (nI (fL G.I M.H)∪C.biUnion λq=>nI (fL G.I q.out)))+N CI:=j8 _ _
     _<=(N (nI (fL G.I M.H)))+N (C.biUnion λq=>nI (fL G.I q.out))+2:=mh (j8 _ _) hY
     _<=M.ao+(∑q∈C,N (nI (fL G.I q.out)))+2:=by rw[Ks (bL G.I M.H),bd];exact jd (jC iR _) _
     _<=M.ao+(∑_q∈C,L)+2:=jd (jC (e6 λq hq=>by
      rw[Ks (bL G.I q.out),bd]
      exact(M.ax q.out λh=>(W b9 hq).1 (E8 (Zi q).symm (Zg h))).1.le) _) _
     _=M.ao+L*N C+2:=by simp[gO]
   exact⟨hM (n4 e) Ν (a8 ⟨rfl,rfl⟩) (hA r0 Ο).2 n9,hM (n4 e)ᶜ Ξ (a5 ⟨rfl,rfl⟩) (hA r0 Ο).1 tV,uU⟩
  ·
   by_cases C1:n8 r0∈n4 e
   ·left
    have n9:Πq:nR G.I,q∉Ν->∃t∈n4 e,oa t=q:=λq hq=>by
     by_cases CV:q∈CJ;exact(hA q CV).2
     ·by_cases sD:q=r0;exact⟨n8 r0,sD▸C1,sD▸hu r0⟩
      ·have Ψ:q∉C:=λh=>CV (W b9 h).2
       refine⟨n8 q,?_,hu q⟩
       by_contra hs
       exact hq (R a7 ⟨R b9 ⟨sD,b6 _⟩,Ψ,R f_ hs⟩)
    have tR:N (Ac.fS G Ν)<=L*N C+2:=by
     have ot:Ac.fS G Ν⊆(C.biUnion λq=>nI (fL G.I q.out))∪CI:=λd hd=>by
      by_cases pK:d∈CI;exact jf _ pK
      ·refine iy _ ?_
       rcases W a7 hd with ⟨_,p9,tG⟩
       by_cases pN:V G.I d∈C
       ·exact R gM ⟨V G.I d,pN,R gL (R (aq G.I (V G.I d).out d) (Zh (Zi (V G.I d))))⟩
       ·exfalso
        have oF:V G.I d∉CJ:=λh=>if CO:V G.I d=r0 then Ο (CO▸h)else pN (R b9 ⟨CO,h⟩)
        have rE:n8 (V G.I d)∈n4 e:=by
         by_cases CO:V G.I d=r0;exact CO▸C1
         ·by_contra hn;exact p9 (R a7 ⟨R b9 ⟨CO,b6 _⟩,pN,R f_ hn⟩)
        have sA:n8 (V G.I (G.J d))∉n4 e:=f_.mp (W a7 tG).2.2
        exact sA ((ho d pK oF
         (λh=>(W a7 tG).2.1 (R b9 ⟨(W b9 (W a7 tG).1).1,h⟩))).mp rE)
     calc N (Ac.fS G Ν)
      <=(N ((C.biUnion λq=>nI (fL G.I q.out))∪CI)):=c8 ot
      _<=(N (C.biUnion λq=>nI (fL G.I q.out)))+N CI:=j8 _ _
      _<=(∑q∈C,N (nI (fL G.I q.out)))+2:=mh iR hY
      _<=(∑_q∈C,L)+2:=jd (e6 λq hq=>by
       rw[Ks (bL G.I q.out),bd]
       exact(M.ax q.out λh=>(W b9 hq).1 (E8 (Zi q).symm (Zg h))).1.le) _
      _=L*N C+2:=by simp[gO]
    exact⟨hM (n4 e) Ν (a8 ⟨rfl,rfl⟩) ⟨n8 r0,C1,hu r0⟩ n9,tR,by omega⟩
   ·right;left
    have tV:Πq:nR G.I,q∉Ξ->∃t∈(n4 e)ᶜ,oa t=q:=λq hq=>by
     by_cases CV:q∈CJ;exact(hA q CV).1
     ·by_cases sD:q=r0;exact⟨n8 r0,R f_ (sD▸C1),sD▸hu r0⟩
      ·have Ψ:q∉C:=λh=>CV (W b9 h).2
       refine⟨n8 q,R f_ λhs=>hq (R a7 ⟨R b9 ⟨sD,b6 _⟩,Ψ,hs⟩),hu q⟩
    have DM:N (Ac.fS G Ξ)<=L*N C+2:=by
     have ot:Ac.fS G Ξ⊆(C.biUnion λq=>nI (fL G.I q.out))∪CI:=λd hd=>by
      by_cases pK:d∈CI;exact jf _ pK
      ·refine iy _ ?_
       rcases W a7 hd with ⟨_,p8,tF⟩
       by_cases pN:V G.I d∈C
       ·exact R gM ⟨V G.I d,pN,R gL (R (aq G.I (V G.I d).out d) (Zh (Zi (V G.I d))))⟩
       ·exfalso
        have oF:V G.I d∉CJ:=λh=>if CO:V G.I d=r0 then Ο (CO▸h)else pN (R b9 ⟨CO,h⟩)
        have rE:n8 (V G.I d)∉n4 e:=by
         by_cases CO:V G.I d=r0;exact CO▸C1
         ·exact λhs=>p8 (R a7 ⟨R b9 ⟨CO,b6 _⟩,pN,hs⟩)
        have sA:n8 (V G.I (G.J d))∈n4 e:=(W a7 tF).2.2
        exact rE ((ho d pK oF
         (λh=>(W a7 tF).2.1 (R b9 ⟨(W b9 (W a7 tF).1).1,h⟩))).mpr sA)
     calc N (Ac.fS G Ξ)
      <=(N ((C.biUnion λq=>nI (fL G.I q.out))∪CI)):=c8 ot
      _<=(N (C.biUnion λq=>nI (fL G.I q.out)))+N CI:=j8 _ _
      _<=(∑q∈C,N (nI (fL G.I q.out)))+2:=mh iR hY
      _<=(∑_q∈C,L)+2:=jd (e6 λq hq=>by
       rw[Ks (bL G.I q.out),bd]
       exact(M.ax q.out λh=>(W b9 hq).1 (E8 (Zi q).symm (Zg h))).1.le) _
      _=L*N C+2:=by simp[gO]
    exact⟨hM (n4 e)ᶜ Ξ (a5 ⟨rfl,rfl⟩) ⟨n8 r0,R f_ C1,hu r0⟩ tV,DM,by omega⟩
lemma eA {α:U}(π:0<α)(oe:α<=1)
{nS L:ce}(hK:(64/α)^4<=(nS:U))(hL:0<L)
{T:ac F}
(hQ:Πl:ae F,1<=O l->O l<=nS->iF T l->iM T (nF l) (O l)->α*(L:U)*(O l:U)<=((nF l).norm:U)):Π(m:ce) (M:P T L),M.nO<=m->1<=M.nO->iM T M.an M.nO->(L:U)*(α*(M.nO:U)-g nS M.nO)<=(M.ao:U):=by
 classical
 intro m;induction m using ik with
  |h m ih=>
   intro M hm ru oa;by_cases CK:M.nO<=nS
   ·rw[Qu CK,sub_zero];obtain⟨l,sv,n2,Γ⟩:=M.du;have h1:=hQ l (by omega) (by omega) sv (by rwa[n2,Γ]);have μ:(nF l).norm<=M.ao:=(by rw[n2];unfold P.an fW;exact(fl _).trans (by simp[P.ao]));have yI:((nF l).norm:U)<=(M.ao:U):=(by exact_mod_cast μ);rw[Γ]at h1;linarith
   ·push fg at CK;set nQ:=M.nO;let nP:=ce.floor (4/α*e5 (nQ:U))+2;have y2:0<nS:=(by have:(0:U)<(nS:U):=gA (by positivity) hK;exact_mod_cast this);have hR:Πq:nR M.I,dD M.toAd M.Y (V M.I M.H) q<=nP:=(by
       intro q0;by_contra CJ;push fg at CJ;let sc:=dD M.toAd M.Y q0;have hp:Πp q:nR M.I,dD M.toAd M.Y p q=dD M.toAd M.Y q p:=(by
          intro p q;have hh:Πn a b,Qy (λu v:nR M.I=>∃d:M.D,V M.I d=u/\V M.I (M.J d)=v) n a b->Qy (λu v:nR M.I=>∃d:M.D,V M.I d=u/\V M.I (M.J d)=v) n b a:=(by
             intro n;induction n with
              |zero=>intro a b h;exact h.symm
              |succ n sr=>
               intro a b ⟨c,h1,d,Cj,pO⟩;have υ:Πx y z,(∃d':M.D,V M.I d'=x/\V M.I (M.J d')=y)->Qy (λu v:nR M.I=>∃d:M.D,V M.I d=u/\V M.I (M.J d)=v) n y z->Qy (λu v:nR M.I=>∃d:M.D,V M.I d=u/\V M.I (M.J d)=v) (n+1) x z:=(by
                  intro x y z hs hr;have p0:Πk z,Qy (λu v:nR M.I=>∃d:M.D,V M.I d=u/\V M.I (M.J d)=v) k y z->Qy (λu v:nR M.I=>∃d:M.D,V M.I d=u/\V M.I (M.J d)=v) (k+1) x z:=λk=>(by
                     induction k with
                      |zero=>intro z pk;subst pk;exact⟨x,rfl,hs⟩
                      |succ k' Ar=>intro z ⟨w,so,Ψ⟩;exact⟨w,Ar w so,Ψ⟩)
                  exact p0 n z hr)
               exact υ b c a ⟨M.J d,pO,by rwa[M.Q]⟩ (sr a c h1))
          exact gD (aN M.toAd M.Y p q (hh _ q p (r M.toAd M.Y q p))) (aN M.toAd M.Y q p (hh _ p q (r M.toAd M.Y p q))))
       have hv:nP<sc (V M.I M.H):=(by change nP<dD M.toAd M.Y q0 (V M.I M.H);rwa[hp]);let n':ce->ac (nR M.I):=λl=>b4.filter λq=>sc q<=l;have oz:Πl:ce,l+1<nP->(1+α/2)*(N (n' l):U)<=(N (n' (l+1)):U):=(by
          intro l hl;let B:=n' l;let r0:=V M.I M.H;let A:=b4.filter λq=>¬ c0 (Ac.OA M.toAd B) r0 q;have oC:r0∉B:=λh=>(by have h1:sc r0<=l:=(W a7 h).2;have h2:nP<sc r0:=hv;omega);have h4:r0∉A:=λh=>(W a7 h).2 Z9;have hu:B⊆A:=λq hq=> R a7 ⟨b6 _,λpD=>by
             cases pD with
              |refl=>exact oC hq
              |tail _ hs=>exact hs.2.1 hq⟩
          have sz:Ac.OC M.toAd A M.H:=λq hq=>(by
             have pD:c0 (Ac.OA M.toAd B) r0 q:=gv.mp (by intro hn;exact hq (R a7 ⟨b6 _,hn⟩));induction pD with
              |refl=>exact Z9
              |tail DZ hs sr=>rename_i m c;have rb:m∉A:=λh=>(W a7 h).2 DZ;have Dl:c∉A:=λh=>(W a7 h).2 (DZ.tail hs);exact(sr rb).tail ⟨rb,Dl,hs.2.2⟩)
          have hF:N A<nQ:=(by obtain⟨d,hS,oP⟩:=M.aH ru;have Ω:V M.I (M.J d)∉B:=λh=>(by have h1:=(W a7 h).2;have h2:=aS M.toAd M.Y q0 (M.J d);rw[M.Q,show V M.I d=r0 from Zg hS]at h2;change sc r0<=sc (V M.I (M.J d))+1 at h2;change sc (V M.I (M.J d))<=l at h1;change nP<sc r0 at hv;omega);have og:V M.I (M.J d)∉A:=λh=>(W a7 h).2 (Zb ⟨oC,Ω,d,M.J d,Zg hS,rfl,a8 rfl⟩);have CE:insert r0 (insert (V M.I (M.J d)) A)⊆ b4:=jL _;have yz:=c8 CE;have h5:r0≠V M.I (M.J d):=λh=>oP (Zh h).symm;rw[it (by simp[h5,h4]),it og,c6]at yz;have:=M.ag;change N A+2<=X M.I at yz;omega);have ht:N (Ac.fS M.toAd A)<=L*(N (n' (l+1))-N (n' l)):=(by
             let κ:=n' (l+1)\n' l;have hb:N κ=N (n' (l+1))-N (n' l):=jx (λq hq=> R a7 ⟨b6 _,by have:=(W a7 hq).2;omega⟩);have CE:Ac.fS M.toAd A⊆κ.biUnion λq=>nI (fL M.I q.out):=λd hd=>(by rcases W a7 hd with ⟨_,h1,h2⟩;have DC:V M.I d∉B:=λh=>h1 (hu h);have rN:V M.I (M.J d)∈B:=(by by_contra DQ;exact(W a7 h2).2 ((W gv λh=>h1 (R a7 ⟨b6 _,h⟩)).tail ⟨DC,DQ,d,M.J d,rfl,rfl,a8 rfl⟩));have υ:=aS M.toAd M.Y q0 (M.J d);rw[M.Q]at υ;have ha:V M.I d∈κ:=R mem_sdiff ⟨R a7 ⟨b6 _,by change sc (V M.I d)<=sc (V M.I (M.J d))+1 at υ;have Ψ:sc (V M.I (M.J d))<=l:=(W a7 rN).2;omega⟩,DC⟩;exact R gM ⟨V M.I d,ha,R gL (R (aq M.I (V M.I d).out d) (Zh (Zi (V M.I d))))⟩);rw[<-hb]
             calc N (Ac.fS M.toAd A)
              <=(N (κ.biUnion λq=>nI (fL M.I q.out))):=c8 CE
              _<=∑q∈κ,N (nI (fL M.I q.out)):=iR
              _<=∑_q∈κ,L:=e6 λq hq=>(by rw[Ks (bL M.I q.out),bd];have Ρ:¬(d2 M.I) q.out M.H:=λh=>(by have DT:q=r0:= E8 (Zi q).symm (Zg h);have h1:sc q<=l+1:=(W a7 (W mem_sdiff hq).1).2;rw[DT]at h1;change nP<sc r0 at hv;omega);exact(M.ax q.out Ρ).1.le)
              _=L*N κ:=(by simp[gO]))
          let S:=Ac.dX M;obtain⟨Ms,hE,hz,hD,hB⟩:=Ac.aQ _ S A c7 h4 h4 sz;have h9:V S.I S.o=S.e:=rfl;simp only[if_pos h9,f8,ib]at hB;have hM:ΠM'∈Ms,iM T M'.an M'.nO:=λM' rO=>(by obtain⟨j,hj,rfl⟩:=np rO;have rJ:(X S.I-1-N A)+(Ms.map P.nO).sum=nQ:=(by have h1:=M.ag;change M.nO+1=X M.I at h1;rw[hz];change X M.I-1-N A+N A=M.nO;omega);have Λ:iM T (fW S.I S.t S.e.out) ((X S.I-1-N A)+(Ms.map P.nO).sum):=(by rw[rJ];obtain⟨g,hg⟩:=bq M.I M.t (Zh (Zi (V M.I M.H)));exact λl' Dh pB=>(by have re:=oa (l'.map λx=>g*x*K g) (eD Dh g) (by rw[OMA.R_mo_55737_R1_H1_R1.au,pB];exact hg.symm);rw[ZV]at re;exact re));have ς:=SP.E hB Λ (by simp:O (Ms.map P.nO)=O (Ms.map P.an)) (λi hi=>by simp only[Kg];exact(Ms[i]'(by simpa using hi)).du) j (by simpa using hj);simpa using ς);have hG:(L:U)*(α*(N A:U)-g nS (N A))<=((Ms.map P.ao).sum:U):=(by
             have h1:Πls:ae (P T L),(ΠM'∈ls,1<=M'.nO/\M'.nO<nQ/\iM T M'.an M'.nO)->(L:U)*(α*((ls.map P.nO).sum:U)-((ls.map λM'=>g nS M'.nO).sum))<=((ls.map P.ao).sum:U):=(by
                intro ls;induction ls with
                 |nil=>intro _;simp
                 |cons M' ls tY=>intro oJ;have ⟨pB,ye,u7⟩:=oJ M' (by simp);have hP:=ih M'.nO (by omega) M' c7 pB u7;have o6:=tY λx hx=>oJ x (Kf _ hx);simp only[ZY,Ki,iJ];linarith)
             have CC:=Qc (show (64:U)<=(nS:U) by have h1:(64:U)<=64/α:=jn (by norm_num) π oe;have oG:(64:U)^2<=(64/α)^2:=(by nlinarith);have h2:(64:U)<=(64/α)^4:=(by nlinarith);linarith) (Ms.map P.nO);rw[Ka,hz]at CC;have υ:=h1 Ms λM' rO=>⟨hE M' rO,by have sl:M'.nO<=(Ms.map P.nO).sum:=ns (Ke rO);rw[hz]at sl;exact jH sl hF,hM M' rO⟩;rw[hz]at υ;have:(L:U)*(α*(N A:U)-g nS (N A))<=(L:U)*(α*(N A:U)-(Ms.map λM'=>g nS M'.nO).sum):=e9 (sub_le_sub_left CC _) (d9 L);exact E8 this υ)
          have Χ:=aJ π oe hK (N A);have Cx:(N (n' l):U)<=(N A:U):= R mG (c8 hu);have hT:(L:U)*(α/2*(N (n' l):U))<=(L:U)*((N (n' (l+1)):U)-(N (n' l):U)):=(by have h1:((Ms.map P.ao).sum:U)<=(L:U)*((N (n' (l+1))-N (n' l):ce):U):=(by exact_mod_cast hD.trans ht);have hk:((N (n' (l+1))-N (n' l):ce):U)=(N (n' (l+1)):U)-(N (n' l):U):=kp (c8 λq hq=> R a7 ⟨b6 _,by have:=(W a7 hq).2;omega⟩);rw[hk]at h1;have h2:(L:U)*(α/2*(N (n' l):U))<=(L:U)*(α*(N A:U)-g nS (N A)):=e9 (by nlinarith) (d9 L);exact h2.trans (hG.trans h1));have C2:(0:U)<(L:U):=(by exact_mod_cast hL);have rg:α/2*(N (n' l):U)<=(N (n' (l+1)):U)-(N (n' l):U):=kH hT C2;linarith)
       have hy:Πl:ce,l<nP->(1+α/2)^l<=(N (n' l):U):=(by
          intro l;induction l with
           |zero=>intro _;have h0:q0∈n' 0:= R a7 ⟨b6 _,by simp[sc,aT]⟩;have:1<=N (n' 0):=R ac.one_le_card ⟨q0,h0⟩;simpa using(show (1:U)<=(N (n' 0):U) by exact_mod_cast this)
           |succ l Aq=>intro hl;rw[ZU];exact E8 (e9 (Aq (by omega)) (by positivity)) (oz l hl))
       have hf:N (n' (nP-1))<=nQ:=(by have CE:insert (V M.I M.H) (n' (nP-1))⊆ b4:=jL _;have hc:=c8 CE;have CG:V M.I M.H∉n' (nP-1):=λh=>(by have:=(W a7 h).2;omega);rw[it CG,c6]at hc;have:=M.ag;change N (n' (nP-1))+1<=X M.I at hc;omega);have hw:4/α*e5 (nQ:U)<((nP-1:ce):U):=(by have h1:nP-1=ce.floor (4/α*e5 (nQ:U))+1:=(by omega);rw[h1];push_cast;exact ce.lt_floor_add_one _);have Cb:=Qj π oe (show 1<=nQ by omega) hw;have C3:=hy (nP-1) (by omega);have Cl:(N (n' (nP-1)):U)<=(nQ:U):= R mG hf;linarith)
    obtain⟨oS,oR,C,hH,hI,hJ,h7,CN,nL,C9,hV⟩:=qJ M ru nP hR;have hU:N oS+N oR+N C=nQ:=(by have h1:N (oS∪oR∪C)=N oS+N oR+N C:=(by rw[j3 (R ac.disjoint_union_left ⟨hI,hJ⟩),j3 hH]);rw[<-h1,h7];rfl);have wU:(N C:U)<=b5 (nQ:U)-2:=(by
       have C8:(64/α)^2<=b5 (nQ:U):=(by
          have yn:(64/α)^4<=(nQ:U):=hK.trans (by exact_mod_cast CK.le)
          calc (64/α)^2=b5 (((64/α)^2)^2):=(mB (by positivity)).symm
           _= b5 ((64/α)^4):=(by ring_nf)
           _<= b5 (nQ:U):=j_ yn)
       have hW:0< b5 (b5 (nQ:U)):= R km (gA (by positivity) C8);have ο:64/α<=b5 (b5 (nQ:U)):=(by
          calc 64/α=b5 ((64/α)^2):=(mB (by positivity)).symm
           _<= b5 (b5 (nQ:U)):=j_ C8)
       have hY:e5 (b5 (b5 (nQ:U)))<=b5 (b5 (nQ:U))-1:=U.log_le_sub_one_of_pos hW;have hZ:e5 (nQ:U)=4*e5 (b5 (b5 (nQ:U))):=(by have Μ:(0:U)<(nQ:U):=(by exact_mod_cast (show 0<nQ by omega));rw[U.log_sqrt (gB _),U.log_sqrt Μ.le];ring);have zL:2*(4/α*e5 (nQ:U))+6<=b5 (nQ:U):=(by
          set q:=b5 (b5 (nQ:U));have oG:q*q=b5 (nQ:U):=iS (gB _);have h1:2*(4/α*e5 (nQ:U))<=32/α*q:=(by
             calc 2*(4/α*e5 (nQ:U))=32/α*e5 q:=(by rw[hZ];ring)
              _<=32/α*(q-1):=e9 hY (by positivity)
              _<=32/α*q:=(by nlinarith [show (0:U)<=32/α by positivity]))
          have o7:(32:U)<=32/α:=jn (by norm_num) π oe;have tU:(1:U)<=q:=(by have Cy:(64:U)<=64/α:=jn (by norm_num) π oe;linarith);have h6:(6:U)<=32/α*q:=calc (6:U)<=32*1:=(by norm_num)
           _<=32/α*q:=lm o7 tU (by norm_num) (by positivity)
          have h2:32/α*q+6<=64/α*q:=(by rw[show 64/α=32/α+32/α by ring];linarith);have h3:64/α*q<=q*q:=gY ο hW.le;linarith)
       have Cq:(nP:U)<=4/α*e5 (nQ:U)+2:=(by simp only[nP,iJ,ce.cast_ofNat];have rt:0<=4/α*e5 (nQ:U):=kv (by positivity) (U.log_nonneg (by exact_mod_cast (show 1<=nQ by omega)));linarith[ce.floor_le rt]);have Cv:(N C:U)<=2*(nP:U):=(by exact_mod_cast C9);linarith)
    have he:Π(A:ac (nR M.I)),N A<nQ->V M.I M.H∉A->Ac.OC M.toAd A M.H->(L:U)*(α*(N A:U)-g nS (N A))<=(N (Ac.fS M.toAd A):U):=(by
       intro A ti ov sz;let S:=Ac.dX M;obtain⟨Ms,hE,hz,hD,hB⟩:=Ac.aQ _ S A c7 ov ov sz;have h9:V S.I S.o=S.e:=rfl;simp only[if_pos h9,f8,ib]at hB;have hM:ΠM'∈Ms,iM T M'.an M'.nO:=λM' rO=>(by obtain⟨j,hj,rfl⟩:=np rO;have rJ:(X S.I-1-N A)+(Ms.map P.nO).sum=nQ:=(by have h1:=M.ag;change M.nO+1=X M.I at h1;rw[hz];change X M.I-1-N A+N A=M.nO;omega);have Λ:iM T (fW S.I S.t S.e.out) ((X S.I-1-N A)+(Ms.map P.nO).sum):=(by rw[rJ];obtain⟨g,hg⟩:=bq M.I M.t (Zh (Zi (V M.I M.H)));exact λl' Dh pB=>(by have re:=oa (l'.map λx=>g*x*K g) (eD Dh g) (by rw[OMA.R_mo_55737_R1_H1_R1.au,pB];exact hg.symm);rw[ZV]at re;exact re));have ς:=SP.E hB Λ (by simp:O (Ms.map P.nO)=O (Ms.map P.an)) (λi hi=>by simp only[Kg];exact(Ms[i]'(by simpa using hi)).du) j (by simpa using hj);simpa using ς);have h1:Πls:ae (P T L),(ΠM'∈ls,1<=M'.nO/\M'.nO<nQ/\iM T M'.an M'.nO)->(L:U)*(α*((ls.map P.nO).sum:U)-((ls.map λM'=>g nS M'.nO).sum))<=((ls.map P.ao).sum:U):=(by
          intro ls;induction ls with
           |nil=>intro _;simp
           |cons M' ls tY=>intro oJ;have ⟨pB,ye,u7⟩:=oJ M' (by simp);have hP:=ih M'.nO (by omega) M' c7 pB u7;have o6:=tY λx hx=>oJ x (Kf _ hx);simp only[ZY,Ki,iJ];linarith)
       have CC:=Qc (show (64:U)<=(nS:U) by have so:(64:U)<=64/α:=jn (by norm_num) π oe;have oG:(64:U)^2<=(64/α)^2:=(by nlinarith);have Ψ:(64:U)<=(64/α)^4:=(by nlinarith);linarith) (Ms.map P.nO);rw[Ka,hz]at CC;have υ:=h1 Ms λM' rO=>⟨hE M' rO,by have sl:M'.nO<=(Ms.map P.nO).sum:=ns (Ke rO);rw[hz]at sl;exact jH sl ti,hM M' rO⟩;rw[hz]at υ;have oF:((Ms.map P.ao).sum:U)<=(N (Ac.fS M.toAd A):U):=(by exact_mod_cast hD);exact E8 (e9 (sub_le_sub_left CC _) (d9 L)) (E8 υ oF))
    have ho:200<=nQ:=(by have h1:(64:U)<=64/α:=jn (by norm_num) π oe;have oG:(64:U)^2<=(64/α)^2:=(by nlinarith);have h2:(200:U)<=(64/α)^4:=(by nlinarith);have h3:(200:U)<(nQ:U):=jH (h2.trans hK) (by exact_mod_cast CK);exact_mod_cast h3.le);have hO:N oS<nQ:=(by omega);have h8:N oR<nQ:=(by omega);have hC:V M.I M.H∉oS:=λh=>(W b9 (h7▸ iy C (iy oR h))).1 rfl;have hA:V M.I M.H∉oR:=λh=>(W b9 (h7▸ iy C (jf oS h))).1 rfl;rcases hV with ⟨rW,yk,_⟩| ⟨rV,yj,_⟩| ⟨rW,rV,vR⟩
    ·exfalso;have CD:=he oS hO hC rW;have Χ:=aJ π oe hK (N oS);have χ:(N (Ac.fS M.toAd oS):U)<=(L:U)*(N C:U)+2:=(by exact_mod_cast yk);have C2:(0:U)<(L:U):=(by exact_mod_cast hL);have Dk:(1:U)<=(L:U):=(by exact_mod_cast hL);have oU:α/2*(N oS:U)<=(N C:U)+2:=kH ((e9 (by linarith) C2.le).trans (CD.trans (by nlinarith))) C2;have ζ:(nQ:U)/3-b5 (nQ:U)<=(N oS:U):=(by have:(N oS:U)+(N oR:U)+(N C:U)=(nQ:U):=(by exact_mod_cast hU);have:3*(N oR:U)<=2*(nQ:U)+2:=(by exact_mod_cast nL);linarith);have hN:=qV π oe hK CK ζ;linarith
    ·exfalso;have Dm:=he oR h8 hA rV;have Χ:=aJ π oe hK (N oR);have χ:(N (Ac.fS M.toAd oR):U)<=(L:U)*(N C:U)+2:=(by exact_mod_cast yj);have C2:(0:U)<(L:U):=(by exact_mod_cast hL);have Dk:(1:U)<=(L:U):=(by exact_mod_cast hL);have oU:α/2*(N oR:U)<=(N C:U)+2:=kH ((e9 (by linarith) C2.le).trans (Dm.trans (by nlinarith))) C2;have ζ:(nQ:U)/3-b5 (nQ:U)<=(N oR:U):=(by have:(N oS:U)+(N oR:U)+(N C:U)=(nQ:U):=(by exact_mod_cast hU);have:3*(N oS:U)<=2*(nQ:U)+2:=(by exact_mod_cast CN);linarith);have hN:=qV π oe hK CK ζ;linarith
    ·have CD:=he oS hO hC rW;have Dm:=he oR h8 hA rV;have χ:(N (Ac.fS M.toAd oS):U)+(N (Ac.fS M.toAd oR):U)<=(M.ao:U)+(L:U)*(N C:U)+2:=(by exact_mod_cast vR);have ob:(N oS:U)<=67/100*(nQ:U):=(by have h1:3*(N oS:U)<=2*(nQ:U)+2:=(by exact_mod_cast CN);have h2:(200:U)<=(nQ:U):=(by exact_mod_cast ho);linarith);have CR:(N oR:U)<=67/100*(nQ:U):=(by have h1:3*(N oR:U)<=2*(nQ:U)+2:=(by exact_mod_cast nL);have h2:(200:U)<=(nQ:U):=(by exact_mod_cast ho);linarith);have su:=Qq π oe hK CK hU ob CR (by linarith);have CF:(N oS:U)+(N oR:U)+(N C:U)=(nQ:U):=(by exact_mod_cast hU);have C2:(0:U)<=(L:U):=d9 L;have Dk:(1:U)<=(L:U):=(by exact_mod_cast hL);have ra:(1+α)*(N C:U)+2<=2*b5 (nQ:U):=(by nlinarith [gB (nQ:U),d9 (α:=U) (N C),π,oe]);have xZ:α*(nQ:U)=α*(N oS:U)+α*(N oR:U)+α*(N C:U):=(by rw[<-CF];ring);have hX:α*(nQ:U)-g nS nQ<=(α*(N oS:U)-g nS (N oS))+(α*(N oR:U)-g nS (N oR))-(N C:U)-2:=(by linarith [xZ,su,ra]);have zO:(L:U)*(α*(nQ:U)-g nS nQ)<=(L:U)*(α*(N oS:U)-g nS (N oS))+(L:U)*(α*(N oR:U)-g nS (N oR))-(L:U)*(N C:U)-2:=(by have hm:=e9 hX C2;linarith);linarith
end
end HeliumH2
open OMA.S_mo_55737 FreeGroup Classical HeliumH2 in
theorem e:OMA.R_mo_55737_R1_H1_R1.H2:=by
 intro α π;let os:U:=min α 1;have vq:0<os:=lt_min π zero_lt_one;have tk:os<=1:=k7 α 1;have yx:os<=α:=la α 1;let nS:ce:=ce.ceil ((64/os)^4);have hK:(64/os)^4<=(nS:U):=mF _;refine⟨nS,0,os/2,by positivity,?_⟩;intro n _ T pl C6 hT p7 l zh ξ;let L:=n+1;have hL:0<L:=iZ n;have yX:Πr∈T,iF T [r]->fZ:=λ_ _ _=>trivial;have sS:Πl':ae F,1<=O l'->O l'<=nS->iF T l'->iM T (nF l') (O l')->os*(L:U)*(O l':U)<=((nF l').norm:U):=(by intro l' h1 h2 hf hm;have vw:=p7 l' h1 h2 ⟨hf,λAn yo sL=>hm An yo sL⟩;have Da:((n:U)+1)=(L:U):=(by simp[L]);rw[Da]at vw;have CB:os*(L:U)*(O l':U)<=α*(L:U)*(O l':U):=(by have:0<=(L:U)*(O l':U):=(by positivity);nlinarith);exact E8 CB vw);have yY:Πr∈T,O (nz r)=L/\v (nz r):=λr hr=>(by
    obtain⟨h1,h2⟩:=hT r hr;have cg:O (nz r)=L:=h1;refine⟨cg,f7.imp λa b yz he=>by subst he;cases b with|mk j bj=>exact(by cases bj<;>simp[iL]at yz:fz),λrc Η=>?_⟩;have r4:nz r=nK (nz r) rc::(nz r).tail:=(lQ rc).symm;have sb:nz r=nH (nz r)++[nJ (nz r) rc]:=(j2 rc).symm;have wd:(r*r).norm<=2*L-2:=(by
       have AP:r*r=a9 (nH (nz r)++[nJ (nz r) rc,nK (nz r) rc]++(nz r).tail):=(by
          calc r*r=a9 (nz r)*a9 (nz r):=(by rw[d])
           _= a9 (nz r++nz r):=(aE _ _).symm
           _= a9 (nH (nz r)++[nJ (nz r) rc,nK (nz r) rc]++(nz r).tail):=(by
             congr 1
             calc nz r++nz r=(nH (nz r)++[nJ (nz r) rc])++(nK (nz r) rc::(nz r).tail):=(by rw[<-sb,<-r4])
              _= (nH (nz r))++[nJ (nz r) rc,nK (nz r) rc]++(nz r).tail:=(by simp[kX])))
       rw[AP,aE,aE,show [nJ (nz r) rc,nK (nz r) rc]=[iL (nK (nz r) rc)]++[nK (nz r) rc] by simp[Η],aE,br];have sK:(a9 (nH (nz r))*(K (a9 [nK (nz r) rc])*a9 [nK (nz r) rc])*a9 (nz r).tail)=a9 (nH (nz r)++(nz r).tail):=(by rw[aE];group);rw[sK]
       calc (a9 (nH (nz r)++(nz r).tail)).norm
        <=(O (nH (nz r)++(nz r).tail)):=fl _
        _= (O (nH (nz r)))+O (nz r).tail:=iz
        _=(L-1)+(L-1):=(by simp[nf,ae.length_tail,cg])
        _=2*L-2:=(by omega))
    have z6:0<L:=(by omega);omega)
 obtain⟨c,u,yA,hconj_u,_⟩:=p (nF l);have ug:iF T (l.map λx=>c*x*K c):=eD ξ.1 c;have sQ:nF (l.map λx=>c*x*K c)=a9 u:=(by rw[OMA.R_mo_55737_R1_H1_R1.au];exact hconj_u.symm);obtain⟨M0,o2,o1⟩:=P.eR hL (λr hr=>(hT r hr).1) (l.map λx=>c*x*K c) (by simpa using zh) ug;rw[sQ]at o1;have rh:iM T M0.an M0.nO:=λl' Dh pB=>(by rw[o2,iD];exact(ξ.2 (l'.map λx=>K c*x*K (K c)) (eD Dh (K c)) (by rw[OMA.R_mo_55737_R1_H1_R1.au,pB,o1,hconj_u];group)).trans_eq (iD _));obtain⟨M,pU,u3,ur,oI⟩:=P.q M0 (by rw[o2,iD];exact zh) rh;have q_:M.nO=O l:=(by rw[pU,o2,iD]);have uq:iM T M.an M.nO:=λl' Dh pB=>(by obtain⟨g,hg⟩:=oI;have vJ:=rh (l'.map λx=>K g*x*K (K g)) (eD Dh (K g)) (by rw[OMA.R_mo_55737_R1_H1_R1.au,pB,hg];group);rw[iD]at vJ;omega);have yg:=HeliumH2.eA vq tk hK hL sS M.nO M c7 (by omega) uq;have oM:=HeliumH2.aJ vq tk hK M.nO;have pJ:M.ao<=(nF l).norm:=(by obtain⟨g,hg⟩:=oI;have h1:=k ur (K c*K g);have h2:M.ao=O (fL M.I M.H):=(by simp[P.ao,bd]);have h3:O (fL M.I M.H|>.map M.t)=M.ao:=(by simp[h2]);have h4:a9 ((fL M.I M.H).map M.t)=M.an:=rfl;rw[h3,h4]at h1;have h5:K c*K g*M.an*K (K c*K g)=nF l:=(by rw[hg,o1,hconj_u];group);rwa[h5]at h1);have Da:((n:U)+1)=(L:U):=(by simp[L]);rw[Da];have zJ:(M.ao:U)<=((nF l).norm:U):=(by exact_mod_cast pJ);rw[q_]at yg oM;nlinarith
end
theorem sub_H1:OMA.R_mo_55737_R1.H1:=OMA.R_mo_55737_R1_H1_R1.main c e
end
section
namespace OMA.Mo55737H2
open FreeGroup Filter
open scoped Classical Topology
noncomputable section
private def Y {α:Type*}(a:α×cs):α×cs:=(a.1,!a.2)
@[simp] private lemma bE {α:Type*}(a:α×cs):Y (Y a)=a:=by cases a;simp[Y]
private lemma eN {α:Type*}(a:α×cs):mk [Y a]=K (mk [a]):=by cases a;rfl
private lemma bG {α:Type*}{w:ae (α×cs)}{a:α×cs}
(h:Red w [a]):∃u v,w=u++a::v/\Red u []/\Red v []:=by
 generalize he:[a]=t at h;induction h using c0.head_induction_on with
  |refl=>exact ⟨[],[],he.symm,lh,lh⟩
  | @head w t' oW _ ih=>
   obtain⟨l,r,eq,hl,hr⟩:=ih;obtain@⟨u,v,b,d⟩:=oW;rcases W ae.append_eq_append_iff eq with ⟨s,rfl,hs⟩| ⟨s,rfl,hs⟩
   ·exact⟨u++(b,d)::(b,!d)::s,r,by simp[hs,kX],kY.to_red.trans hl,hr⟩
   ·cases s with
     |nil=>have ev:v=a::r:=(by simpa using hs.symm);exact⟨l++[(b,d),(b,!d)],r,by simp[kX,ev],kY.to_red.trans (by simpa using hl),hr⟩
     |cons c s=>have e:c=a/\s++v=r:=(by simpa using hs.symm);obtain⟨rfl,rfl⟩:=e;exact⟨l,s++(b,d)::(b,!d)::v,by simp[kX],hl,kY.to_red.trans hr⟩
private structure Af {X α:Type*}[fQ X]
(xs:ae X)(aW:X->α×cs) where
  nP:X->X
  bn:g4 nP
  c:Πx∈xs,nP x∈xs
  bS:Πx∈xs,aW (nP x)=Y (aW x)
  dQ:Π{x y},x∈xs->y∈xs->x<y->y< nP x->x< nP y/\nP y< nP x
  dc:Π{M:Type} [gr M] (f:X->M),(Πx∈xs,f (nP x)=K (f x))->nF (xs.map f)=1
private lemma bH {X α:Type}[fQ X](aW:X->α×cs)
(xs:ae X)(hs:xs.Pairwise (· <·))(h:mk (xs.map aW)=1):dl (Af xs aW):=by
 classical
 induction xs using(measure (O (α:=X))).wf.induction with
  |h xs ih=>
   cases xs with
    |nil=>exact ⟨⟨id,λ_=>rfl,by simp,by simp,by simp,by intros;rfl⟩⟩
    |cons a xs=>
     have hn:Red ((a::xs).map aW) []:=(by have e:i6 ((a::xs).map aW)=[]:=i6.sound h;exact e▸ i6.red);have ht:Red (xs.map aW) [Y (aW a)]:=(by rcases ha:aW a with ⟨x,b⟩;simpa[ha,Y]using(W Red.cons_nil_iff_singleton (by simpa[ha]using hn: Red ((x,b)::xs.map aW) [])));obtain⟨u,v,he,hu,hv⟩:=bG ht;obtain⟨l,r,rfl,rfl,td⟩:=m5.mp he;obtain⟨b,r,rfl,hb,rfl⟩:=W ae.map_eq_cons_iff td;simp only[ae.pairwise_cons,ae.pairwise_append]at hs;obtain⟨ha,hl,⟨DC,hr⟩,BR⟩:=hs;have og:Πx∈l,a<x:=(by grind);have yz:a<b:=(by grind);have Χ:Πx∈r,a<x:=(by grind);have AU:Πx∈l,x<b:=(by grind);have AT:Πx∈l,Πy∈r,x<y:=(by grind);obtain⟨cl⟩:=ih l (by change O l< O (a::(l++b::r));simp) hl (R Red.exact ⟨[],hu,lh⟩);obtain⟨cr⟩:=ih r (by change O r< O (a::(l++b::r));simp;omega) hr (R Red.exact ⟨[],hv,lh⟩);let m:=λx=>if x=a then b else if x=b then a else if x∈l then cl.nP x else if x∈r then cr.nP x else x;have ma:m a=b:=(by simp[m]);have mb:m b=a:=(by simp[m,lB yz]);have ml:Πx∈l,m x=cl.nP x:=λx hx=>(by simp[m,hx,lB (og x hx),ne_of_lt (AU x hx)]);have mr:Πx∈r,m x=cr.nP x:=λx hx=>(by have hn:x∉l:=λh=>(ne_of_lt (AT x h x hx)) rfl;simp[m,hx,hn,lB (Χ x hx),lB (DC x hx)]);have c:Π{x},x∈a::(l++b::r)↔x=a\/x∈l\/x=b\/x∈r:=(by simp);have Am:Πx∈l,m x∈l:=λx hx=>ml x hx▸cl.c x hx;have Al:Πx∈r,m x∈r:=λx hx=>mr x hx▸cr.c x hx;refine⟨⟨m,?_,?_,?_,?_,?_⟩⟩
     ·intro x;by_cases hx:x∈a::(l++b::r)
      ·rcases W c hx with rfl|hx|rfl|hx
       ·simp[ma,mb]
       ·rw[ml _ (Am x hx),ml x hx,cl.bn]
       ·simp[ma,mb]
       ·rw[mr _ (Al x hx),mr x hx,cr.bn]
      ·simp only[c,not_or]at hx;have e:m x=x:=(by simp[m,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]);rw[e,e]
     ·intro x hx;rw[c]at hx⊢;rcases hx with rfl|hx|rfl|hx<;>grind
     ·intro x hx;rcases W c hx with rfl|hx|rfl|hx
      ·simpa[ma]using hb
      ·rw[ml _ hx];exact cl.bS _ hx
      ·rw[mb,hb,bE]
      ·rw[mr _ hx];exact cr.bS _ hx
     ·intro x y hx hy oh s8;rcases W c hx with rfl|hx|rfl|hx<;>rcases W c hy with rfl|hy|rfl|hy;all_goals try grind
      ·rw[ml _ hx,ml _ hy]at*;exact cl.dQ hx hy oh s8
      ·rw[mr _ hx,mr _ hy]at*;exact cr.dQ hx hy oh s8
     ·intro M _ f hf;have el:=cl.dc f (λx hx=>ml x hx▸hf x (R c (a5 (a8 hx))));have er:=cr.dc f (λx hx=>mr x hx▸hf x (R c (a5 (a5 (a5 hx)))));have eb:=hf a (R c (a8 rfl));rw[ma]at eb;simp[l9,el,er,eb]
private abbrev E {B:ce}(len:bN B->ce):={p:gf (bN B×bN ((∑i,len i)+1))//(i9 p).2.val<len (i9 p).1}
namespace E
variable {B:ce} {len:bN B->ce}
private def I (x:E len):bN B:=(i9 x.val).1
private def aY (x:E len):ce:=(i9 x.val).2.val
private lemma bound (x:E len):x.aY<len x.I:=nE x
private def ba (i:bN B)(j:ce)(h:j<len i):E len:=
  ⟨toLex (i,⟨j,by
    have hl:len i<=∑i,len i:=ac.single_le_sum (f:=len) (by simp) (b6 _)
    omega⟩),h⟩
@[simp] private lemma C (i:bN B)(j:ce)(h:j<len i):(ba i j h).I=i:=rfl
@[simp] private lemma da (i:bN B)(j:ce)(h:j<len i):(ba i j h).aY=j:=rfl
private lemma ext {x y:E len}(h:x.I=y.I)(h':x.aY=y.aY):x=y:=gX (i9.injective (iO h (c_ h')))
private lemma a {x y:E len}:x<y↔x.I<y.I\/x.I=y.I/\x.aY<y.aY:=kI
private lemma c {x y:E len}(h:x<y):x.I<=y.I:=by rcases W a h with h| ⟨h,_⟩<;>omega
private def cf (x y:E len):Prop:=x.I=y.I/\x.aY+1=y.aY
private lemma cf.lt {x y:E len}(h:cf x y):x<y:=R a (a5 ⟨h.1,by have:=h.2;omega⟩)
private lemma cf.q {x y z:E len}(h:cf x y)(hx:x<z)(hy:z<y):fz:=by have hr:z.I=x.I:=gD (h.1.symm▸c hy) (c hx);rcases W a hx with hx| ⟨_,hx⟩<;>rcases W a hy with hy| ⟨_,hy⟩<;>have:=h.2<;>have:=h.1<;>omega
private lemma n {x y:E len}(h:x<y)(hr:x.I=y.I):cf x y\/∃z,x<z/\z<y:=by
 have hc:x.aY<y.aY:=(by rcases W a h with h|h<;>omega);by_cases e:x.aY+1=y.aY
 ·exact a8 ⟨hr,e⟩
 have hb:x.aY+1<len x.I:=(by have:=y.bound;grind);refine a5 ⟨ba x.I (x.aY+1) hb,R a (a5 ⟨rfl,by simp⟩),?_⟩;exact R a (a5 ⟨hr,by simp;omega⟩)
private def nP (i:bN B):ae (E len):=d5 λj:bN (len i)=>ba i j j.isLt
private def ff (len:bN B->ce):ae (E len):=(jQ B).flatMap (nP (len:=len))
private lemma bQ (x:E len):x∈ff len:=by refine R ae.mem_flatMap ⟨x.I,by simp,?_⟩;refine R kr ⟨⟨x.aY,x.bound⟩,?_⟩;exact ext rfl rfl
private lemma dV:(ff len).Pairwise (· <·):=by
 apply R ae.pairwise_flatMap;constructor
 ·intro i _;apply R mW;intro j k hj hk h;apply R a;right;simp[nP,h]
 ·apply R mW;intro i j hi hj DL x hx y hy;obtain⟨u,rfl⟩:=kr.mp hx;obtain⟨v,rfl⟩:=kr.mp hy;exact R a (a8 (by simpa using DL))
private lemma i {m:E len->E len}(inv:g4 m)
(hn:Π{x y},x<y->y< m x->x< m y/\m y< m x){x y:E len}
(oh:y<x)(s8:m x<y):m x< m y/\m y<x:=by simpa only[inv x]using hn s8 (show y< m (m x) by simpa only[inv x])
private lemma dE {m:E len->E len}(inv:g4 m)
(hn:Π{x y},x<y->y< m x->x< m y/\m y< m x)
(rc:Πx,m x≠x)(ha:Πx,¬cf x (m x)):Πx,(m x).I≠x.I:=by
 have D9:Πx,x< m x->(m x).I≠x.I:=(by
    intro x;induction x using(measure (λx:E len=>(m x).aY-x.aY)).wf.induction with
     |h x ih=>
      intro DJ he;rcases n DJ he.symm with h| ⟨y,oh,s8⟩
      ·exact ha x h
      have hy:=hn oh s8;have hr:y.I=x.I:=gD (he▸c s8) (c oh);have Ew:(m y).I=x.I:=gD (he▸c hy.2) (c hy.1);have pC:x.aY<y.aY:=(by rcases W a oh with h|h<;>omega);have rr:(m y).aY<(m x).aY:=(by rcases W a hy.2 with h|h<;>omega);have uE:=rc y;rcases kc uE with h|h
      ·have d:(m (m y)).aY-(m y).aY<(m x).aY-x.aY:=(by rw[inv];have rI:x.aY<(m y).aY:=(by rcases W a hy.1 with h|h<;>omega);have BW:y.aY<(m x).aY:=(by rcases W a s8 with h|h<;>omega);omega);exact ih (m y) d (by rwa[inv]) (by rw[inv,hr,Ew])
      ·have hb:(m x).aY>x.aY:=(by rcases W a DJ with h|h<;>omega);exact ih y (by change(m y).aY-y.aY<(m x).aY-x.aY;omega) h (E8 Ew hr.symm))
 intro x he;rcases kc (rc x)with h|h
 ·exact D9 (m x) (by rwa[inv]) (by simpa only[inv x]using he.symm)
 ·exact D9 x h he
private lemma eT {m:E len->E len}(inv:g4 m)
(hn:Π{x y},x<y->y< m x->x< m y/\m y< m x)
(hd:Πx,(m x).I≠x.I){x y:E len}(oh:x<y)
(hr:x.I=y.I)(hm:(m x).I=(m y).I):m y< m x/\Πz,x<z->z<y->m y< m z/\m z< m x:=by
 rcases kc (hd x)with h|h
 ·have BP:m x<y:=R a (a8 (hr▸h));have EL:=i inv hn oh (show m y<x from R a (a8 (hm▸h)));refine⟨EL.1,?_⟩;intro z CU u4;have hz:z.I=x.I:=gD (hr.symm▸c u4) (c CU);have e:=i inv hn u4 (show m y<z from R a (a8 (hz.symm▸(hm▸h))));have Df:(m z).I<x.I:=(by have hh:=c e.2;exact lt_of_le_of_ne (hh.trans (hr.symm.le)) (hz▸hd z));exact⟨e.1,(i inv hn CU (R a (a8 Df))).1⟩
 ·have EL:=hn oh (show y< m x from R a (a8 (hr▸h)));refine⟨EL.2,?_⟩;intro z CU u4;have hz:z.I=x.I:=gD (hr.symm▸c u4) (c CU);have e:=hn CU (show z< m x from R a (a8 (hz.symm▸h)));have Df:y.I<(m z).I:=(by exact lt_of_le_of_ne (hr▸c e.1) (by simpa only[<-hr,hz]using(hd z).symm));exact⟨(hn u4 (R a (a8 Df))).2,e.2⟩
private lemma nO {m:E len->E len}(inv:g4 m)
(hn:Π{x y},x<y->y< m x->x< m y/\m y< m x)
(hd:Πx,(m x).I≠x.I){x y:E len}(h:cf x y)
(hm:(m x).I=(m y).I):cf (m y) (m x):=by
 rcases n (eT inv hn hd h.lt h.1 hm).1 hm.symm with ha| ⟨z,hz,Df⟩
 ·exact ha
 have h':=(eT inv hn hd (hz.trans Df) hm.symm (by rw[inv x,inv y];exact h.1.symm)).2 z hz Df;exact(h.q (by simpa only[inv x]using h'.1) (by simpa only[inv y]using h'.2)).elim
private noncomputable def j (m:E len->E len):ac (E len):=by
 classical
 exact b4.filter λx=>∃y,cf x y/\¬cf (m y) (m x)
private lemma T {m:E len->E len}{x:E len}:x∈j m↔∃y,cf x y/\¬cf (m y) (m x):=by classical simp[j]
private lemma dO {m:E len->E len}(inv:g4 m)
(hn:Π{x y},x<y->y< m x->x< m y/\m y< m x)
(hd:Πx,(m x).I≠x.I):N (j m)<=B*B:=by
 classical
 let f (x:E len):=(x.I,(m x).I);have oY:Π{x z},x∈j m->x<z->f x≠f z:=(by
    intro x z hx CU he;obtain⟨y,ha,o'⟩:=W T hx;have hr:x.I=z.I:=congrArg (λp:bN B×bN B=>p.1) he;have hm:(m x).I=(m z).I:=congrArg (λp:bN B×bN B=>p.2) he;apply o';apply nO inv hn hd ha;rcases mf y z with Ee|rfl|Ee
    ·have h:=(eT inv hn hd CU hr hm).2 y ha.lt Ee;have sk:(m z).I<=(m y).I:=c h.1;have sd:(m y).I<=(m x).I:=c h.2;exact gD (E8 hm.le sk) sd
    ·exact hm
    ·exact(ha.q CU Ee).elim)
 have h:=jb f (t:=b4) (s:=j m) (by simp) (by
    intro x hx z hz he;rcases mf x z with h|h|h
    ·exact(oY hx h he).elim
    ·exact h
    ·exact(oY hz h he.symm).elim)
 simpa using h
end E
section Ae
variable {X:Type} [Finite X]
private def cW (f:X->X)(h:g4 f):a_ X:=⟨f,f,h,h⟩
private structure Ae (X:Type) where
  nO:a_ X
  q:a_ X
  cK:K nO=nO
  T:K q=q
namespace Ae
variable (G:Ae X)
private def n (x:X):Prop:=G.q x=x
private def aM:a_ X:=G.nO*G.q
private def a (x:X)(t:ce):X:=(G.aM^t) x
@[simp] private lemma bC (x:X):G.a x 0=x:=rfl
private lemma bU (x:X)(t s:ce):G.a x (t+s)=G.a (G.a x s) t:=by simp[a,iK,nq]
private lemma cj (x:X)(t:ce):G.a x (t+1)=G.nO (G.q (G.a x t)):=by rw[ce.add_comm,bU];rfl
private lemma cB (x:X)(t:ce):G.q (G.a x t)=(K (G.aM^t)) (G.q x):=by
 have h:G.q*G.aM=K G.aM*G.q:=(by rw[aM,kk,G.cK,G.T,gE]);have e:G.q*G.aM^t=(K G.aM)^t*G.q:=(by
    induction t with
     |zero=>simp
     |succ t ih=>rw[pow_succ',<-gE,h,gE,ih,<-gE,<-pow_succ'])
 rw[inv_pow]at e;exact gm.congr_fun e x
private lemma j {x:X}(hx:G.n x):∃t:ce,0<t/\G.n (G.a x t):=by refine⟨orderOf G.aM,orderOf_pos _,?_⟩;simpa only[a,pow_orderOf_eq_one,jE]using hx
private noncomputable def c {x:X}(hx:G.n x):ce:=ic (G.j hx)
private lemma C {x:X}(hx:G.n x):0<G.c hx:=(f9 (G.j hx)).1
private lemma I {x:X}(hx:G.n x):G.n (G.a x (G.c hx)):=(f9 (G.j hx)).2
private lemma i {x:X}(hx:G.n x){t:ce}(ht:0<t)
(hr:t<G.c hx):¬G.n (G.a x t):=by intro h;exact(ce.not_le_of_lt hr) (gF (G.j hx) ⟨ht,h⟩)
private noncomputable def nP (x:{x//G.n x}):{x//G.n x}:=⟨G.a x.val (G.c (nE x)),G.I (nE x)⟩
private lemma ck (x:{x//G.n x}){t:ce}(ht:t<=G.c (nE x)):G.a (G.nP x).val t=G.q (G.a x.val (G.c (nE x)-t)):=by have e:G.a x.val (G.c (nE x)-t)=(K (G.aM^t)) (G.nP x).val:=(by apply nw (G.aM^t);change G.a (G.a x.val (G.c (nE x)-t)) t=_;rw[<-G.bU,kT ht];exact((G.aM^t).apply_symm_apply _).symm);have yl:G.q (G.nP x).val=(G.nP x).val:=nE (G.nP x);have he:=G.cB (G.nP x).val t;rw[yl]at he;rw[e,<-he];have hg (z:X):G.q (G.q z)=z:=(by nth_rw 1 [<-G.T];exact G.q.symm_apply_apply z);exact(hg _).symm
private lemma ed (x:{x//G.n x}):G.c (nE (G.nP x))=G.c (nE x):=by have hp:=G.C (nE x);have ht:G.n (G.a (G.nP x).val (G.c (nE x))):=(by rw[G.ck x c7,lc,G.bC,nE x];exact nE x);have CB:G.c (nE (G.nP x))<=G.c (nE x):=gF (G.j (nE (G.nP x))) ⟨hp,ht⟩;apply gD CB;by_contra! h;have e:=G.ck x h.le (t:=G.c (nE (G.nP x)));have he:=G.I (nE (G.nP x));rw[e,n]at he;have hf:G.n (G.a x.val (G.c (nE x)-G.c (nE (G.nP x)))):=nw G.q he;have nZ:=G.C (nE (G.nP x));exact G.i (nE x) (by omega) (by omega) hf
private lemma aU:g4 G.nP:=by intro x;apply gX;change G.a (G.nP x).val (G.c (nE (G.nP x)))=x.val;rw[G.ed,G.ck x c7,lc,G.bC,nE x]
private lemma dU {α:Type*}(aW:X->α×cs)
(hc:Πx,aW (G.nO x)=Y (aW x))
(hg:Πx,¬G.n x->aW (G.q x)=Y (aW x))
(x:{x//G.n x}):aW (G.nP x).val=Y (aW x.val):=by
 have D9 (t:ce) (ht:0<t) (CB:t<=G.c (nE x)): aW (G.a x.val t)=Y (aW x.val):=(by
    induction t with
     |zero=>omega
     |succ t ih=>
      rw[G.cj,hc];by_cases h:t=0
      ·subst t;rw[G.bC,nE x]
      ·rw[hg _ (G.i (nE x) (by omega) (by omega)),bE,ih (by omega) (by omega)])
 exact D9 _ (G.C _) c7
private lemma bf (x:{x//G.n x}){y:X}
(hy:G.n y)(h:d2 G.aM x.val y):y=x.val\/y=(G.nP x).val:=by
 obtain⟨i,rfl⟩:=h.exists_nat_pow_eq;clear h;change G.n (G.a x.val i) at hy;change G.a x.val i=_\/G.a x.val i=_;induction i using ik generalizing x with
  |h i ih=>
   by_cases hz:i=0
   ·subst i;exact a8 rfl
   have hl:G.c (nE x)<=i:=gF (G.j (nE x)) ⟨by omega,hy⟩;have he:G.a x.val i=G.a (G.nP x).val (i-G.c (nE x)):=(by change G.a x.val i=G.a (G.a x.val (G.c (nE x))) _;rw[<-G.bU,gJ hl]);rw[he]at hy⊢;have nZ:=G.C (nE x);rcases ih (i-G.c (nE x)) (by omega) (G.nP x) hy with h|h
   ·exact a5 h
   ·exact a8 (h.trans (congrArg b7 (G.aU x)))
private lemma cI (x:{x//G.n x})(y:X):d2 G.aM x.val (G.q y)↔d2 G.aM x.val y:=by have hg (z:X):G.q (G.q z)=z:=(by nth_rw 1 [<-G.T];exact G.q.symm_apply_apply z);have hc:G.q*G.aM*K G.q=K G.aM:=(by rw[aM,kk,G.cK,<-gE,gE (G.q*G.nO),mul_inv_cancel,jZ,G.T]);have h:=@ a_.sameCycle_conj X G.aM G.q x.val (G.q y);have hx:G.q x.val=x.val:=nE x;rw[hc,a_.sameCycle_inv,G.T,hx,hg]at h;exact h
private lemma dm (x:{x//G.n x})(y:X):d2 G.aM x.val (G.nO y)↔d2 G.aM x.val y:=by have hg:G.q (G.q y)=y:=(by nth_rw 1 [<-G.T];exact G.q.symm_apply_apply y);have e:G.nO y=G.aM (G.q y):=(by simp[aM,nq,hg]);rw[e,a_.sameCycle_apply_right,G.cI]
private lemma bo (x y:{x//G.n x}){t s:ce}
(ht:t<G.c (nE x))(hs:s<G.c (nE y))
(he:G.a x.val t=G.a y.val s):x=y:=by
 wlog h:t<=s generalizing x y t s
 ·exact(this y x hs ht he.symm (by omega)).symm
 have e:x.val=G.a y.val (s-t):=(by apply nw (G.aM^t);change G.a x.val t=G.a (G.a y.val (s-t)) t;rwa[<-G.bU,kT h]);by_cases AF:t=s
 ·apply gX;simpa[AF]using e
 ·exact(G.i (nE y) (by omega) (by omega) (e▸nE x)).elim
end Ae
private lemma dH {B:ce}{len:bN B->ce}(G:Ae (E len))
(hg:Π{x y},E.cf x y->(G.n x↔G.n y)/\(¬G.n x->E.cf (G.q y) (G.q x))):let oQ:=b4.filter λx:{x//G.n x}=>∃y:{x//G.n x},E.cf x.val y.val/\¬E.cf (G.nP y).val (G.nP x).val
    N oQ<=N (E.j G.nO):=by
 classical
 dsimp only;let oQ (x:{x//G.n x}):=∃y:{x//G.n x},E.cf x.val y.val/\¬E.cf (G.nP y).val (G.nP x).val;have fail:Πx,oQ x->∃t<G.c (nE x),G.q (G.a x.val t)∈E.j G.nO:=(by
    intro x hx;obtain⟨y,ha,hn⟩:=hx;let m:=min (G.c (nE x)) (G.c (nE y));have hm:0< m:=lt_min (G.C _) (G.C _);have Ex:m<=G.c (nE x):=la _ _;have EL:m<=G.c (nE y):=k7 _ _;by_contra! hf;have zB (t:ce) (ht:t< m) (rQ:E.cf (G.q (G.a x.val t)) (G.q (G.a y.val t))): E.cf (G.a y.val (t+1)) (G.a x.val (t+1)):=(by rw[G.cj,G.cj];by_contra! h;exact hf t (ht.trans_le Ex) (R E.T ⟨_,rQ,h⟩));have pd (t:ce) (ht:t< m): E.cf (G.q (G.a x.val t)) (G.q (G.a y.val t)):=(by
       induction t with
        |zero=>have ex:G.q x.val=x.val:=nE x;have ey:G.q y.val=y.val:=nE y;simpa only[G.bC,ex,ey]using ha
        |succ t ih=>have e:=zB t (by omega) (ih (by omega));exact(hg e).2 (G.i (nE y) (by omega) (by omega)))
    have e:=zB (m-1) (by omega) (pd _ (by omega));rw[gJ (by omega:1<=m)]at e;have oh:=(hg e).1;have hx:m=G.c (nE x):=(by
       rcases le_total (G.c (nE x)) (G.c (nE y))with h|h
       ·exact mq h
       ·have u6:G.n (G.a y.val m):=(by dsimp [m];rw[min_eq_right h];exact G.I _);exact(Ex.eq_or_lt.resolve_right λh'=>G.i (nE x) hm h' (W oh u6)))
    have hy:m=G.c (nE y):=EL.eq_or_lt.resolve_right λh'=>G.i (nE y) hm h' (R oh (hx.symm▸G.I (nE x)));exact hn (show E.cf (G.a y.val (G.c (nE y))) (G.a x.val (G.c (nE x))) from by rwa[<-hx,<-hy]))
 let t (x:{x//G.n x}):=if h:oQ x then(fail x h).choose else 0;let f (x:{x//G.n x}):=G.q (G.a x.val (t x));have pn (x:{x//G.n x}) (hx:oQ x): t x<G.c (nE x)/\f x∈E.j G.nO:=(by simpa only[f,t,dif_pos hx]using(fail x hx).choose_spec);apply jb f
 ·intro x hx;exact(pn x (by simpa only[ac.mem_coe,a7,b6,gV]using hx)).2
 ·intro x hx y hy he;apply G.bo x y (pn x (by simpa[oQ]using hx)).1 (pn y (by simpa[oQ]using hy)).1;exact nw G.q he
end Ae
open OMA.S_mo_55737 (F)
private abbrev H:=bN 2×cs
private def d (a:H):F:=mk [a]
@[simp] private lemma sg (a:H):d (Y a)=K (d a):=eN a
private lemma e (l:ae H):nF (l.map d)=mk l:=by
 induction l with
  |nil=>rfl
  |cons a l ih=>simp[d,ih]
private lemma bW (l:ae H)(j:bN (O l)):(c4 l)[(j.rev).val]'(by simpa using j.rev.isLt)=Y (l[j.val]'j.isLt):=by have e:O l-1-(O l-(j.val+1))=j.val:=(by omega);simp[c4,Y,kQ,jt,e]
private def B {k:ce}(i:bN k)(s:bN 3):bN (k*3+1):=⟨1+i.val*3+s.val,by omega⟩
private def cD {k:ce}{α:Type*}(w:α)(a:bN k->bN 3->α):bN (k*3+1)->α:=lE w (λz=>a ⟨z.val/3,by omega⟩ ⟨z.val%3,by omega⟩)
@[simp] private lemma uv {k:ce}{α:Type*}(w:α)(a:bN k->bN 3->α):cD w a 0=w:=rfl
@[simp] private lemma eb {k:ce}{α:Type*}(w:α)(a:bN k->bN 3->α)
(i:bN k)(s:bN 3):cD w a (B i s)=a i s:=by have e:B i s=iN ⟨i.val*3+s.val,by omega⟩:=c_ (by simp[B];omega);rw[e];simp only[cD,bN.cases_succ];congr 2<;>omega
private lemma bh {k:ce}(i:bN (k*3+1)):i=0\/∃j s,i=B j s:=by
 by_cases h:i=0
 ·exact a8 h
 have hn:i.val≠0:=λh'=>h (c_ h');refine a5 ⟨⟨(i.val-1)/3,by omega⟩,⟨(i.val-1)%3,by omega⟩,c_ ?_⟩;simp[B];omega
private lemma cF {k:ce}(i j:bN k)(s t:bN 3):B i s=B j t↔i=j/\s=t:=by
 constructor
 ·intro h;have e:=congrArg gP h;simp only[B]at e;exact⟨c_ (by omega),c_ (by omega)⟩
 ·rintro⟨rfl,rfl⟩;rfl
private lemma aL {k:ce}(i:bN k)(s:bN 3):B i s≠0:=by intro h;have e:=congrArg gP h;simp[B]at e
private lemma cG {k:ce}{M:Type*}[gb M](a:bN (k*3+1)->M):nF (d5 a)=a 0*(d5 (λi:bN k=>a (B i 0)*a (B i 1)*a (B i 2))).prod:=by rw[kj,iG,ae.ofFn_mul,ae.prod_flatten,ae.map_ofFn];congr 2;congr 1;funext i;simp only[kL,kj,ae.ofFn_zero,iG,lf,jZ];rw[gE];congr 2<;>try congr 1<;>apply c_<;>simp[B,bN.val_succ]<;>omega
private def M {k:ce}(w:F)(g r:bN k->F):bN (k*3+1)->ae H:=cD (K w).toWord (λi=> ![nz (g i),nz (r i),(K (g i)).toWord])
private abbrev aZ {k:ce}(w:F)(g r:bN k->F):=E (λi=>O (M w g r i))
private def aW {k:ce}{w:F}{g r:bN k->F}(x:aZ w g r):H:=(M w g r x.I)[x.aY]'x.bound
private def E.bg {B:ce}{len:bN B->ce}{M:Type*}[gb M](f:E len->M)(i:bN B):M:=nF (d5 (λj:bN (len i)=>f (E.ba i j j.isLt)))
private lemma E.dx {B:ce}{len:bN B->ce}{M:Type*}[gb M](f:E len->M):nF ((E.ff len).map f)=nF (d5 (E.bg f)):=by simp only[E.ff,ae.flatMap,ae.map_flatten,jT,ae.prod_flatten,k1,E.nP,g6];unfold E.bg;simp only[k1]
private lemma dz {k:ce}{w:F}{g r:bN k->F}(i:bN (k*3+1)):E.bg (λx:aZ w g r=>d (aW x)) i=mk (M w g r i):=by
  unfold E.bg;simp only[aW,E.C,E.da]
  rw[show (d5 λj:bN (O (M w g r i))=>d ((M w g r i)[j.val]))=
    (M w g r i).map d by
      rw[k1]
      simpa only[jT,g6]using
        congrArg (js d) (mX (M w g r i)),e]
private lemma eV {k:ce}{w:F}{g r:bN k->F}
(h:nF (d5 (λi=>g i*r i*K (g i)))=w):mk ((E.ff _).map (aW (w:=w) (g:=g) (r:=r)))=1:=by rw[<-e,jT,E.dx];change nF (d5 (E.bg (λx:aZ w g r=>d (aW x))))=1;have ev:E.bg (λx:aZ w g r=>d (aW x))=λi=>mk (M w g r i):=funext (dz (w:=w) (g:=g) (r:=r));rw[ev,cG];simp[M,<-i7,iH,h]
private def aF (s:bN 3):bN 3:=s.rev
@[simp] private lemma x (s:bN 3):aF (aF s)=s:=bN.rev_rev s
private lemma cv {k:ce}(w:F)(g r:bN k->F)(i:bN k)(s:bN 3):O (M w g r (B i (aF s)))=O (M w g r (B i s)):=by fin_cases s<;>simp[M,aF,iU]
private def m {k:ce}(i:bN (k*3+1)):bN (k*3+1):=cD 0 (λj s=>B j (aF s)) i
@[simp] private lemma sZ {k:ce}:m (0:bN (k*3+1))=0:=rfl
@[simp] private lemma be {k:ce}(i:bN k)(s:bN 3):m (B i s)=B i (aF s):=by simp[m]
private lemma bt {k:ce}(i:bN (k*3+1)):m (m i)=i:=by rcases bh i with rfl| ⟨j,s,rfl⟩<;>simp[x]
private lemma bx {k:ce}(w:F)(g r:bN k->F)(i:bN (k*3+1)):O (M w g r (m i))=O (M w g r i):=by
 rcases bh i with rfl| ⟨j,s,rfl⟩
 ·rfl
 ·simpa only[be]using cv w g r j s
private def S {k:ce}{w:F}{g r:bN k->F}(x:aZ w g r):aZ w g r:=
  if h:m x.I=x.I then x else
    E.ba (m x.I) (O (M w g r x.I)-(x.aY+1))
      (by rw[bx];have:=x.bound;omega)
private lemma t {k:ce}{w:F}{g r:bN k->F}(x:aZ w g r):S x=x↔m x.I=x.I:=by by_cases h:m x.I=x.I<;>simp[S,h];intro e;exact h (congrArg E.I e)
private lemma dI {k:ce}{w:F}{g r:bN k->F}:g4 (S (w:=w) (g:=g) (r:=r)):=by
 intro x;by_cases h:m x.I=x.I
 ·have e:=R (t x) h;rw[e,e]
 ·have h':m (m x.I)≠m x.I:=(by rw[bt];exact W ne_comm h);have hn:x.I≠m x.I:=gz h;apply E.ext
  ·simp[S,h,hn,bt]
  ·have:=x.bound;simp[S,h,hn,bx,bt];omega
private lemma dJ {k:ce}{w:F}{g r:bN k->F}{x y:aZ w g r}(h:x.cf y):(S x=x↔S y=y)/\(S x≠x->(S y).cf (S x)):=by
 rw[t,t,h.1];refine⟨kB,?_⟩;intro e;have hy:m y.I≠y.I:=λa=>e (R (t x) (h.1.symm▸a));have hx:m x.I≠x.I:=h.1▸hy;constructor
 ·simp[S,hy,h.1]
 ·have hb:=y.bound;simp[S,hy,h.1];have:=h.2;omega
private lemma cw {k:ce}{w:F}{g r:bN k->F}(x:aZ w g r)
(h:S x≠x):aW (S x)=Y (aW x):=by
 have hf:m x.I≠x.I:=λe=>h (R (t x) e);rcases bh x.I with hz| ⟨i,s,hs⟩
 ·exact(hf (by simp[hz])).elim
 fin_cases s
 ·have e:M w g r (m x.I)=c4 (M w g r x.I):=(by rw[hs];simp[M,aF,iU]);unfold S;rw[dif_neg hf];unfold aW;simpa only[E.C,E.da,e,jt]using bW (M w g r x.I) ⟨x.aY,x.bound⟩
 ·exact(hf (by rw[hs];simp[aF])).elim
 ·have e:M w g r (m x.I)=c4 (M w g r x.I):=(by rw[hs];simp[M,aF,iU]);unfold S;rw[dif_neg hf];unfold aW;simpa only[E.C,E.da,e,jt]using bW (M w g r x.I) ⟨x.aY,x.bound⟩
private lemma dS {k:ce}{w:F}{g r:bN k->F}{x y:aZ w g r}
(h:x.cf y):aW y≠Y (aW x):=by
 obtain⟨rx,sN⟩:=h;have e:=(W d4 (f7 (x:=cD (K w) (λi=> ![g i,r i,K (g i)]) x.I))) x.aY;have he (i:bN (k*3+1)):nz (cD (K w) (λi=> ![g i,r i,K (g i)]) i)=M w g r i:=(by
    rcases bh i with rfl| ⟨i,s,rfl⟩
    ·rfl
    ·fin_cases s<;>simp[M])
 rw[he]at e;have hb:x.aY+1< O (M w g r x.I):=(by simpa[rx,sN]using y.bound);specialize e hb;intro Η;unfold aW at Η;cases hx:(M w g r x.I)[x.aY]'x.bound with|mk a c=>have ee:(M w g r x.I)[x.aY+1]'hb=(a,!c):=(by simpa[<-rx,<-sN,hx,Y]using Η);rw[hx,ee]at e;have ee:=e rfl;cases c<;>simp_all
private abbrev X (k L:ce):=bN k×bN L
private def bT {k L:ce}(a b:co (X k L)):Prop:=match a,b with
  |none,none=>fZ
  |some (r,p),some (s,q)=>r=s/\q.val+1=p.val
  |_,_=>fz
private lemma cN {k L:ce}{a b c:co (X k L)}
(hb:bT a b)(hc:bT a c):b=c:=by
  cases a<;>cases b<;>cases c<;>simp only[bT,mg]at hb hc⊢<;>try contradiction<;>try rfl
  exact iO (E8 hb.1.symm hc.1) (c_ (by have:=hb.2;have:=hc.2;omega))
private def bl {k L:ce}(x:X k L):X k L:=(x.1,⟨x.2.val-1,by have:=x.2.isLt;omega⟩)
private def v {k L:ce}(m:X k L->co (X k L)):ac (X k L):=b4.filter λx=>x.2.val=0\/¬bT (m (bl x)) (m x)
private def aD (k:ce):ce:=(k*3+1)^2+k
private def bO (k L:ce):={m:X k L->co (X k L)//N (v m)<=aD k}
private def Q (k L:ce):=(bN k->bN k)×(bN k->cs)×bO k L
private abbrev cT {k L:ce}(d:Q k L):=d.1
private abbrev cE {k L:ce}(d:Q k L):=d.2.1
private abbrev aP {k L:ce}(d:Q k L):=d.2.2.val
private instance s7 (k L:ce):Finite (bO k L):=inferInstanceAs (Finite {_m//_})
private noncomputable instance (k L:ce):ad (bO k L):=ad.ofFinite _
private noncomputable instance (k L:ce):ad (Q k L):=inferInstanceAs (ad (_×_×bO k L))
private noncomputable def u {α:Type*}[cc α]{c:ce}
(s:ac α)(_h:N s<=c)(i:bN c):co α:=if h:i.val< N s then some ((s.equivFin.symm ⟨i.val,h⟩).val)else none
private lemma y {α:Type*}[cc α]{c:ce}
(s:ac α)(h:N s<=c)(a:α):a∈s↔∃i,u s h i=some a:=by
 constructor
 ·intro ha;let j:=s.equivFin ⟨a,ha⟩;refine⟨⟨j.val,j.isLt.trans_le h⟩,?_⟩;simp[u,j.isLt,j]
 ·rintro⟨i,hi⟩;unfold u at hi;split at hi
  ·injection hi with e;rw[<-e];exact bi.property _
  ·contradiction
private lemma cb {k L:ce}{m m':X k L->co (X k L)}
(h:(v m).image (λx=>(x,m x))=(v m').image (λx=>(x,m' x))):m=m':=by
 funext x;induction x using(measure (λx:X k L=>x.2.val)).wf.induction with
  |h x ih=>
   have he (x:X k L):x∈v m->x∈v m'/\m x=m' x:=(by intro hx;have hm:(x,m x)∈(v m').image (λx=>(x,m' x)):=(by rw[<-h];exact lL _ hx);obtain⟨y,hy,eq⟩:=d0.mp hm;have e:y=x:=congrArg i8 eq;subst y;exact⟨hy,(congrArg kA eq).symm⟩);have rq:x∈v m'->x∈v m:=(by intro hx;have hm:(x,m' x)∈(v m).image (λx=>(x,m x)):=(by rw[h];exact lL _ hx);obtain⟨y,hy,eq⟩:=d0.mp hm;have e:y=x:=congrArg i8 eq;exact e▸hy);by_cases hx:x∈v m
   ·exact(he x hx).2
   have Dr:x∉v m':=λhh=>hx (rq hh);simp only[v,a7,b6,gV,not_or,gv]at hx Dr;have hp:=ih (bl x) (show (bl x).2.val<x.2.val from by simp[bl];omega);exact cN hx.2 (hp.symm▸Dr.2)
private lemma dN (k L:ce):a6 (bO k L)<=(k*L*(k*L+1)+1)^aD k:=by let DI (m:bO k L):=(v m.val).image (λx=>(x,m.val x));have he (m:bO k L):N (DI m)<=aD k:=lW.trans (nE m);have h:=kF (λm:bO k L=>u (DI m) (he m)) (by intro m m' eq;apply gX;apply cb;ext x;change u (DI m) (he m)=u (DI m') (he m') at eq;rw[y _ (he m),y _ (he m'),eq]);simpa[jR,ad.card_option,iX]using h
private lemma cR (k L:ce):a6 (Q k L)<=k^k*2^k*(k*L*(k*L+1)+1)^aD k:=by change a6 ((bN k->bN k)×(bN k->cs)×bO k L)<=_;simp only[iX,jR,im,ad.card_bool];exact g5 _ (g5 _ (dN k L))|>.trans_eq (by ring)
private def V {k L:ce}(d:Q k L)(x:X k L):X k L:=(cT d x.1,if cE d x.1 then x.2 else x.2.rev)
private def cy {k L:ce}(d:Q k L)(i:bN k):ce:=N (b4.filter λj=>cT d j=i)
private def l {k L:ce}(d:Q k L)(t:ce):ac (bN k):=b4.filter λi=>t<=cy d i
private def ej {k L:ce}(d:Q k L)(v:X k L):gf (ce×gf (bN k×bN L)):=toLex (k-cy d v.1,toLex v)
private lemma cC {k L:ce}(d:Q k L)(i:bN k):cy d i<=k:=by simpa[cy]using ac.card_filter_le (s:=b4) (p:=λj=>cT d j=i)
private lemma eO {k L:ce}(d:Q k L):e4 (ej d):=by intro x y he;exact congrArg (λz=>i9 (i9 z).2) he
private lemma ef {k L:ce}{d:Q k L}{x y:X k L}(h:ej d x<ej d y):cy d y.1<=cy d x.1:=by have hx:=cC d x.1;have hy:=cC d y.1;rcases W kI h with h| ⟨h,_⟩<;>omega
private def bm {k L:ce}(d:Q k L)(x:X k L):Prop:=∃y,aP d x=some y/\ej d (V d y)<ej d (V d x)
private def eo {k L:ce}(d:Q k L):ac (X k L):=(b4.filter (bm d)).image (V d)
private def r {k L:ce}(d:Q k L)(t:ce):ac (X k L):=(eo d).filter λv=>t<=cy d v.1
private lemma dr {k L:ce}(d:Q k L)
(CH:Π{x y},aP d x=some y->aP d y=some x)
(hn:Π{x y},aP d x=some y->V d x≠V d y):k*L=2*N (b4.filter (bm d))+N (b4.filter (λx=>aP d x=none)):=by
 let hi:=b4.filter (bm d);let lo:=b4.filter λx=>∃y,aP d x=some y/\ej d (V d x)<ej d (V d y);let none:=b4.filter λx=>aP d x=co.none;have he:N hi=N lo:=(by
    apply ac.card_bij (λx hx=>(W a7 hx).2.choose)
    ·intro x hx;obtain⟨h,hh⟩:=(W a7 hx).2.choose_spec;exact R a7 ⟨b6 _,x,CH h,hh⟩
    ·intro x hx y hy e;have h:=CH ((W a7 hx).2.choose_spec.1);rw[e,CH ((W a7 hy).2.choose_spec.1)]at h;exact(f4 h).symm
    ·intro y hy;obtain⟨x,h,hh⟩:=(W a7 hy).2;let hx:x∈hi:= R a7 ⟨b6 _,y,CH h,hh⟩;exact⟨x,hx,f4 (E8 ((W a7 hx).2.choose_spec.1).symm (CH h))⟩)
 have hu:hi∪lo=b4\none:=(by
    ext x;simp only[hi,lo,none,ac.mem_union,a7,b6,gV,k_,bm];cases h:aP d x with
     |none=>simp
     |some y=>have h':=kc (λhe=>hn h (eO d he));simp only[mg,exists_eq_left,kh,nh,kz];simpa only[exists_eq_left']using h'.symm)
 have hd:fn hi lo:=(by apply R ac.disjoint_left;intro x hx hy;obtain⟨y,h,hh⟩:=(W a7 hx).2;obtain⟨z,e,ee⟩:=(W a7 hy).2;have rq:=f4 (E8 h.symm e);subst z;exact(not_lt_of_ge ee.le) hh);have h:=ac.card_union_of_disjoint hd;rw[hu,jx (ac.subset_univ _),c6,iX,im,im]at h;have hb:N none<=k*L:=(by simpa[iX]using iT none);change k*L=2*N hi+N none;omega
private lemma cV {α:Type*}[cc α](s:ac α)(f:α->ce){k:ce}
(h:Πx∈s,f x<=k):(∑t∈ d6 k,N (s.filter λx=>t<f x))=∑x∈s,f x:=by
 calc _=∑t∈ d6 k,∑x∈s,if t<f x then 1 else 0:=(by simp only[ac.sum_boole,lv])
  _=∑x∈s,∑t∈ d6 k,if t<f x then 1 else 0:=mz
  _=_:= ?_
 apply h_ rfl;intro x hx;rw[ac.sum_boole,lv,<-ac.card_range (f x)];congr 1;ext t;simp[il];have:=h x hx;omega
private lemma de {k L:ce}(d:Q k L):N (b4.filter (bm d))<=∑t∈ d6 k,N (r d (t+1)):=by
 have CL:∑v∈eo d,N {x∈ b4.filter (bm d)|V d x=v}=N (b4.filter (bm d)):=(by rw[ac.sum_card_fiberwise_eq_card_filter];congr 1;exact R ac.filter_eq_self λx hx=>lL _ hx);rw[<-CL];simp only[r,ce.succ_le_iff];rw[cV _ _ (λv _=>cC d v.1)];apply e6;intro v hv;apply jb i8 (t:=b4.filter λj=>cT d j=v.1)
 ·intro x hx;have h:=(W a7 hx).2;exact R a7 ⟨b6 _,congrArg i8 h⟩
 ·intro x hx y hy he;have e:= E8 (W a7 hx).2 (W a7 hy).2.symm;apply iO he;simp only[V,lb,he,gV]at e;split at e<;>simpa using e
private lemma dG {k L:ce}(d:Q k L)(hk:2<=k)
(CH:Π{x y},aP d x=some y->aP d y=some x)
(hn:Π{x y},aP d x=some y->V d x≠V d y)
(hb:N (b4.filter (λx=>aP d x=none))<L):
    ∃t∈ac.Icc 1 k,let j:=N (l d t);let f:=N (r d t)
      (j=1/\L<=4*f)\/(2<=j/\(j-1)*L<=2*f):=by
  classical
  have hc:=dr d CH hn;have hw:=de d
  have CL:∑t∈ d6 k,N (l d (t+1))=k:=by
    simpa only[l,ce.succ_le_iff]using
      E8 (cV b4 (cy d) (λi _=>cC d i))
        (by simpa[cy]using(kD
          (s:=(b4:ac (bN k))) (t:=b4) (f:=cT d) (by simp)).symm)
  by_contra! h
  have zf:Πt<k,let j:=N (l d (t+1));let f:=N (r d (t+1))
      (j=1->4*f<L)/\(2<=j->2*f<(j-1)*L):=by
    intro t ht
    have hh:=h (t+1) (R mH ⟨by omega,by omega⟩);dsimp only at hh⊢
    push fg at hh
    exact hh
  by_cases hm:∃i,2<=cy d i
  · let J:=λt=>N (l d (t+1))
    let C:=λt=>N (r d (t+1))
    have EV (t:ce) (hz:J t=0):C t=0:=by
      have Df:=l7.mp hz
      apply R l7
      apply R jv
      intro x hx
      have h':x.1∈l d (t+1):= R a7 ⟨b6 _,(W a7 hx).2⟩;rw[Df]at h';simp at h'
    have rS (t:ce) (ht:t∈ d6 k):4*C t+(if 0<J t then L else 0)<=2*J t*L:=by
      have hb:(J t=1->4*C t<L)/\(2<=J t->2*C t<(J t-1)*L):=zf t (W il ht)
      rcases mf (J t) 1 with DJ|he|Dt
      · have hz:J t=0:=by omega
        simp[hz,EV t hz]
      · simpa[he]using(show 4*C t+L<=2*1*L by have:=hb.1 he;omega)
      · have rq:(J t-1)*L+L=J t*L:=by
          calc
            _=((J t-1)+1)*L:=by ring
            _=_:=by rw[gJ (by omega)]
        have:=hb.2 (by omega:2<=J t);simp only[if_pos (by omega:0<J t),ki];omega
    have rT:=e6 rS;simp only[ac.sum_add_distrib,<-lw,<-ac.sum_mul,J,C,CL]at rT
    obtain⟨i,hi⟩:=hm
    have zj:0< N (l d 1):= R io ⟨i,by simp[l];omega⟩;have zi:0< N (l d 2):= R io ⟨i,by simpa[l]⟩
    have hl:2*L<=∑t∈ d6 k,if 0< N (l d (t+1)) then L else 0:=by
      have ν:({0,1}:ac ce)⊆ d6 k:=by intro x hx;simp at hx;simp;omega
      have EE:=kG ν
        (f:=λt=>if 0< N (l d (t+1)) then L else 0)
      simpa[W io zj,W io zi,two_mul]using EE
    rw[ki]at rT;omega
  · push fg at hm
    have ts (t:ce) (ht:t≠0):N (l d (t+1))=0/\ N (r d (t+1))=0:=by
      constructor<;>(apply R l7;apply R jv)
      · intro x hx;have:=(W a7 hx).2;have:=hm x;omega
      · intro x hx;have:=(W a7 hx).2;have:=hm x.1;omega
    have jj:N (l d 1)=k:=by
      rw[nu 0 (λb _ D8=>(ts b D8).1) (by simp;omega)]at CL
      exact CL
    rw[nu 0 (λb _ D8=>(ts b D8).2) (by simp;omega)]at hw;have h':=(zf 0 (by omega)).2 (show 2<=N (l d 1) by omega);simp only[kn,jj]at h' hw
    have hh:(k-1)*L+L=k*L:=by
      calc
        _=((k-1)+1)*L:=by ring
        _=_:=by rw[gJ (by omega)]
    omega
private def nS {M:Type*}[gp M](b:cs)(x:M):M:=if b then x else K x
private def P (b:cs)(a:H):H:=if b then a else Y a
private def o {L:ce}(u:F)(i:bN L):H:=(nz u)[i.val]?.getD (0,false)
private lemma w {L:ce}(u:F)(i:bN L)(h:i.val< O (nz u)):o u i=(nz u)[i.val]'h:=by simp[o,m0 h]
private def bA {k L:ce}(d:Q k L)(u:bN k->F)(x y:X k L):Prop:=P (cE d y.1) (o (u (V d y).1) (V d y).2)=Y (P (cE d x.1) (o (u (V d x).1) (V d x).2))
private def fv {k L:ce}(d:Q k L)(t:ce)(u:↥(l d t)->F):Prop:=Πx y,aP d x=some y->Πhx:(V d x).1∈l d t,Πhy:(V d y).1∈l d t,P (cE d y.1) (o (u ⟨_,hy⟩) (V d y).2)=Y (P (cE d x.1) (o (u ⟨_,hx⟩) (V d x).2))
private def dt (T:ac F)(l:ae F):Prop:=Πx∈l,∃r∈T,∃g:F,x=g*r*K g\/x=g*K r*K g
private def bP (T:ac F)(w:F)(k:ce):Prop:=Πl:ae F,nF l=w->dt T l->k<=O l
private lemma bK (r:F)(h:b8 (r*r)=2*b8 r)(m:ce):b8 (r^m)=m*b8 r:=by
 have hz:O (reduceCyclically.conjugator (nz r))=0:=(by have h':=congrArg O (mL (nz r));have he:=mM (f7 (x:=r)) 1;have rq:=congrArg O he;rw[<-toWord_pow (x:=r)]at rq;simp only[iz,iA]at h';simp only[iz,iA,nn,ae.map_replicate,nr,jl]at rq;change O (nz (r*r))=2*O (nz r) at h;rw[ir]at rq;omega);have he:=congrArg O (mL (nz r));simp only[iz,iA,hz,zero_add,add_zero]at he;cases m with
  |zero=>simp
  |succ m=>unfold b8;rw[toWord_pow,mM f7];simp[hz,he,nn,nr]
private lemma cA (r g:F)(h:b8 (r*r)=2*b8 r):b8 r<=b8 (g*r*K g):=by
 let w:=g*r*K g;have r8:Πi:ce,b8 (w^i)<=i*b8 w:=(by
    intro i;induction i with
     |zero=>simp
     |succ i ih=>rw[lA,ce.succ_mul];exact E8 (me _ _) (jd ih _))
 let i:=2*b8 g+1;have he:r^i=K g*w^i*g:=(by rw[show w=g*r*K g from rfl,conj_pow];group);have hc:= E8 (me (K g*w^i) g) (jd (me (K g) (w^i)) _);rw[<-he,norm_inv_eq,bK r h]at hc;have hd:=r8 i;change b8 r<=b8 w;by_contra! o';have hh:=g5 i (show b8 w+1<=b8 r by omega);rw[ce.mul_add,ce.mul_one]at hh;dsimp only[i]at hc hh hd;omega
private lemma bu (b:cs)(u:F):b8 (nS b u)=b8 u:=by cases b<;>simp[nS]
private lemma cQ (b:cs)(u:F)(h:b8 (u*u)=2*b8 u):b8 (nS b u*nS b u)=2*b8 (nS b u):=by cases b<;>simp[nS,<-kk,h]
private lemma cu {L:ce}(s:cs)(u:F)(j:bN L)(h:b8 u=L):(nz (nS s u))[j.val]'(by change j.val< b8 (nS s u);rw[bu,h];exact j.isLt)=P s (o u (if s then j else j.rev)):=by
 cases s
 ·have hj:j.val< O (nz u):=(by change j.val< b8 u;simpa[h]using j.isLt);have e:(j.rev).val=O (nz u)-1-j.val:=(by simp[jt,b8]at h⊢;omega);simp only[nS,j9,jW,P,iU];rw[w _ _ (by rw[e];omega)];have cg:O (nz u)=L:=h;have ee:O (nz u)-1-j.val=L-(j.val+1):=(by omega);simp[c4,kQ,Y,ee]
 ·simp only[nS,jr,P];rw[w _ _ (by change j.val< b8 u;simpa[h]using j.isLt)]
private lemma aX {k:ce}{w:F}{g r:bN k->F}(x:aZ w g r):S x=x↔x.I=0\/∃i,x.I=B i 1:=by
 rw[t];rcases bh x.I with hz| ⟨i,s,hs⟩
 ·rw[hz];simp
 ·rw[hs,be,cF];simp only[aL,false_or,gV];constructor
  ·intro e;have xi:s=1:=(by fin_cases s<;>first|rfl|contradiction);exact⟨i,by rw[xi]⟩
  ·rintro⟨j,h⟩;rw[W (cF _ _ _ _) h|>.2];rfl
private lemma aR {k L:ce}{w:F}{g r:bN k->F}
(h:Πi,b8 (r i)=L)(x:X k L):x.2.val< O (M w g r (B x.1 1)):=by simp only[M,eb,gh.cons_val_succ,gh.cons_val_zero];change x.2.val< b8 (r x.1);rw[h];exact x.2.isLt
private def aI {k L:ce}{w:F}{g r:bN k->F}
(h:Πi,b8 (r i)=L)(x:X k L):aZ w g r:=E.ba (B x.1 1) x.2.val (aR h x)
private lemma bw {k L:ce}{w:F}{g r:bN k->F}
(h:Πi,b8 (r i)=L):e4 (aI (w:=w) (g:=g) h):=by intro x y he;exact iO (W (cF _ _ _ _) (congrArg E.I he)).1 (c_ (congrArg E.aY he))
private lemma cL {k L:ce}{w:F}{g r:bN k->F}
(h:Πi,b8 (r i)=L){x:aZ w g r}(ht:S x=x):x.I=0\/∃p:X k L,x=aI h p:=by
 rcases W (aX _) ht with h| ⟨i,hi⟩
 ·exact a8 h
 have hb:x.aY<L:=(by have e:=x.bound;rw[hi]at e;simp[M]at e;change x.aY< b8 (r i) at e;rwa[h]at e);exact a5 ⟨(i,⟨x.aY,hb⟩),E.ext hi rfl⟩
private lemma cp {T:ac F}{w:F}{k:ce}(hm:bP T w k)
(v:bN k->F)(hw:nF (d5 v)=w)
(ym:Πi,v i≠1->dt T [v i])(i:bN k):v i≠1:=by intro he;let l:=d5 v;let l':=l.filter (· !=1);have hp:nF l'=w:= E8 (ae.prod_filter_bne_one l) hw;have ν:O l'<k:=(by have e:O l'< O l:=(by have ν:l'.Sublist l:=ae.filter_sublist;by_contra! h;have eq:=ν.eq_of_length_le h;have DD:v i∈l:= R kr ⟨i,rfl⟩;rw[<-eq,kg]at DD;simpa[he]using DD.2);simpa[l]using e);have vS:dt T l':=(by intro x hx;have ⟨Dr,hh⟩:=kg.mp hx;obtain⟨j,rfl⟩:=kr.mp Dr;exact ym j (by simpa using hh) _ (by simp));exact(not_lt_of_ge (hm l' hp vS)) ν
private lemma dT {L:ce}(v:bN L->F)(p:bN L)(q:F):∃z,nF (d5 (λj=>if j=p then z else v j))=q:=by
 induction L generalizing q with
  |zero=>exact bN.elim0 p
  |succ L ih=>
   refine lE ?_ (λp=> ?_) p
   ·refine⟨q*K (nF (d5 (v∘ iN))),?_⟩;simp[kj,g6,gE]
   ·obtain⟨z,hz⟩:=ih (v∘ iN) p (K (v 0)*q);refine⟨z,?_⟩;rw[kj,iG];simp only[bN.succ_ne_zero,gz,jW,bN.succ_inj];change v 0*nF (d5 (λj=>if j=p then z else(v∘ iN) j))=q;rw[hz];group
private lemma ey {L:ce}{M:Type*}(v:bN L->M):d5 (v∘ jt)=nG (d5 v):=by
 apply gx
 ·simp
 ·intro j h h';simp[kQ,g6,jt];congr 1;apply c_;simp;omega
private lemma bz {L:ce}(v:bN L->F)(b:cs):nF (d5 (λj=>nS b (v (if b then j else j.rev))))=nS b (nF (d5 v)):=by
 cases b
 ·simp only[nS,j9,jW,ae.prod_inv_reverse,<-md,<-ey,ae.map_ofFn,g6]
 ·simp[nS]
private lemma cM {L:ce}(u:F)(h:b8 u=L):nF (d5 λj:bN L=>d (o u j))=u:=by subst L;change nF (d5 λj:bN (O (nz u))=>d (o u j))=u;have he:(d5 λj:bN (O (nz u))=>d (o u j))=(nz u).map d:=(by rw[k1];have yh (j:bN (O (nz u))):=w u j j.isLt;simp_rw[yh];simpa only[jT,g6]using congrArg (js d) (mX (nz u)));rw[he,e,iH]
private lemma E.bY {B L:ce}{len:bN B->ce}(f:E len->F)(i:bN B)
(h:len i=L)(v:bN L->F)(hv:Πj:bN L,f (E.ba i j (h.symm▸j.isLt))=v j):E.bg f i=nF (d5 v):=by subst L;unfold E.bg;simp_rw[hv]
set_option maxHeartbeats 600000 in
private lemma bj {T:ac F}{w:F}{k L:ce}
(g u:bN k->F)(pg:bN k->cs)(hu:Πi,u i∈T)
(hL:Πi,b8 (u i)=L)(ξ:bP T w k)
(r:bN k->F)(hr:r=λi=>nS (pg i) (u i))
(G:Ae (aZ w g r))(hg:Πx,G.q x=S x)
(yp:Πf:aZ w g r->F,(Πx,f (G.nO x)=K (f x))->nF ((E.ff _).map f)=1)
(hc:Πx,aW (G.nO x)=Y (aW x))
(x y:{x//G.n x})(rX:G.nP x=y)(a b:X k L)
(hR:Πi,b8 (r i)=L)
(hx:x.val=aI hR a)
(hy:y.val=aI hR b)
(EY:u a.1=u b.1)
(hp:(if pg a.1 then a.2 else a.2.rev)=(if pg b.1 then b.2 else b.2.rev)):fz:=by
 classical
 let CT (p:X k L):=if pg p.1 then p.2 else p.2.rev;have vx (p:X k L):aW (aI (w:=w) (g:=g) hR p)=P (pg p.1) (o (u p.1) (CT p)):=(by change(M w g r (B p.1 1))[p.2.val]'(aR hR p)=_;have he:M w g r (B p.1 1)=nz (nS (pg p.1) (u p.1)):=(by simp[M,hr]);simpa only[he,CT]using cu (pg p.1) (u p.1) p.2 (hL p.1));let C (z:aZ w g r):=d2 G.aM x.val z;have tx (p:X k L):C (aI hR p)↔p=a\/p=b:=(by
    constructor
    ·intro h;have ht:G.n (aI hR p):=(by unfold Ae.n;rw[hg];exact R (aX _) (a5 ⟨p.1,rfl⟩));rcases G.bf x ht h with e|e
     ·exact a8 (bw hR (E8 e hx))
     ·rw[rX,hy]at e;exact a5 (bw hR e)
    ·rintro(rfl|rfl)
     ·rw[<-hx]
     ·rw[<-hy,<-rX];exact⟨G.c (nE x),by rw[d3];rfl⟩)
 have Η (p:X k L):p=a\/p=b↔(p.1=a.1\/p.1=b.1)/\CT p=CT a:=(by
    constructor
    ·rintro(rfl|rfl)
     ·exact⟨a8 rfl,rfl⟩
     ·exact⟨a5 rfl,hp.symm⟩
    ·rintro⟨hh,he⟩;rcases hh with hh|hh
     ·left;apply iO hh;dsimp[CT]at he;rw[hh]at he;split at he<;>simpa using he
     ·right;apply iO hh;have e:CT p=CT b:=he.trans hp;dsimp[CT]at e;rw[hh]at e;split at e<;>simpa using e)
 let v (i:bN k) (j:bN L):=d (o (u i) j);obtain⟨z,hz⟩:=dT (v a.1) (CT a) 1;let Em:=(o (u a.1) (CT a)).2;let Q:=nS Em z;let rv (l:H):=nS l.2 Q;have rf (l:H):rv (Y l)=K (rv l):=(by cases l with|mk i b=>cases b<;>simp[rv,Y,nS]);let f (z:aZ w g r):F:=if C z then rv (aW z)else d (aW z);have rg (z:aZ w g r):f (G.nO z)=K (f z):=(by have e:C (G.nO z)↔C z:=G.dm x z;by_cases hz:C z<;>simp[f,e,hc,rf,hz]);have vP (z:aZ w g r) (ht:¬G.n z):f (G.q z)=K (f z):=(by have e:C (G.q z)↔C z:=G.cI x z;have h:S z≠z:=(by intro he;exact ht ((hg z).trans he));have EE:aW (G.q z)=Y (aW z):=(by rw[hg];exact cw z h);by_cases hz:C z<;>simp[f,e,EE,rf,hz]);have xj (s:cs) (l:H):d (P s l)=nS s (d l):=(by cases s<;>simp[P,nS]);have sa (p:X k L):f (aI hR p)=nS (pg p.1) (if(p.1=a.1\/p.1=b.1)/\CT p=CT a then z else v p.1 (CT p)):=(by
    by_cases h:p=a\/p=b
    ·have x5:u p.1=u a.1:=(by
        rcases h with rfl|rfl
        ·rfl
        ·exact EY.symm)
     have he:=W (Η p) h;have r2 (s:cs):rv (P s (o (u a.1) (CT a)))=nS s z:=(by have hb:(o (u a.1) (CT a)).2=Em:=rfl;cases s<;>cases ht:Em<;>simp[rv,P,Y,Q,nS,hb,ht]);simp only[f,if_pos (R (tx p) h),vx,he.1,he.2,gV,jr,x5,r2]
    ·have sk:¬C (aI hR p):=λe=>h (W (tx p) e);have sd:¬((p.1=a.1\/p.1=b.1)/\CT p=CT a):=λe=>h (R (Η p) e);simpa only[f,sk,sd,jW,vx]using xj (pg p.1) (o (u p.1) (CT p)))
 let v' (i:bN k) (j:bN L):=if(i=a.1\/i=b.1)/\j=CT a then z else v i j;have ev (i:bN k):E.bg f (B i 1)=nS (pg i) (nF (d5 (v' i))):=(by rw[<-bz];apply E.bY f _ (by simpa[M,b8]using hR i);intro j;exact sa (i,j));have v_ (i:bN k) (hi:i=a.1\/i=b.1):E.bg f (B i 1)=1:=(by
    rw[ev];have he:v i=v a.1:=(by
       rcases hi with rfl|rfl
       ·rfl
       ·simp[v,EY])
    have h:nF (d5 (v' i))=1:=(by simpa[v',hi,he]using hz);rw[h];simp[nS])
 have sY (i:bN k) (hi:¬(i=a.1\/i=b.1)):E.bg f (B i 1)=r i:=(by rw[ev,hr];simp only[v',hi,false_and,jW];rw[cM _ (hL i)]);have BE:E.bg f 0=K w:=(by
    have yi (j:bN (O (M w g r 0))): f (E.ba 0 j j.isLt)=d (aW (E.ba 0 j j.isLt)):=(by
       have ht:G.n (E.ba 0 j j.isLt:aZ w g r):=(by unfold Ae.n;rw[hg];exact R (aX _) (a8 rfl));have hn:¬C (E.ba 0 j j.isLt):=(by
          intro h;rcases G.bf x ht h with e|e
          ·rw[hx]at e;exact aL a.1 1 (congrArg E.I e).symm
          ·rw[rX,hy]at e;exact aL b.1 1 (congrArg E.I e).symm)
       simp[f,hn])
    calc _=E.bg (λp:aZ w g r=>d (aW p)) 0:=(by unfold E.bg;simp_rw[yi])
     _=_:=(by rw[dz (w:=w) (g:=g) (r:=r)];simp[M,<-i7,iH]))
 have BD (i:bN k):E.bg f (B i 2)=K (E.bg f (B i 0)):=(by
    let len (s:bN 3):=O (M w g r (B i s));let v (j:bN (len 0)):=f (E.ba (B i 0) j j.isLt);change E.bg f (B i 2)=nS false (nF (d5 v));have hi:len 2=len 0:=cv w g r i 0;rw[<-bz v false];simp only[nS,j9,jW];apply E.bY f _ hi;intro j;let p:aZ w g r:=E.ba (B i 0) j.rev j.rev.isLt;have hn:¬G.n p:=(by unfold Ae.n;rw[hg,t];intro e;change m (B i 0)=B i 0 at e;rw[be]at e;exact(by decide:aF 0≠0) (W (cF _ _ _ _) e).2);have hj:j.val< O (M w g r (B i 2)):=(by change j.val<len 2;rw[hi];exact j.isLt);have e:G.q p=E.ba (B i 2) j hj:=(by
       rw[hg];have uE:m p.I≠p.I:=λh=>hn ((hg p).trans (R (t p) h));simp only[S,dif_neg uE];apply E.ext
       ·change m (B i 0)=B i 2;rw[be,show aF 0=2 by decide]
       ·simp only[E.da,p,jt];change len 0-(len 0-(j.val+1)+1)=j.val;have:=j.isLt;omega)
    have he:=vP p hn;rwa[e]at he)
 let uB (i:bN k):=E.bg f (B i 0)*E.bg f (B i 1)*K (E.bg f (B i 0));have on:=yp f rg;rw[E.dx,cG,BE]at on;simp_rw[BD]at on;have hv:nF (d5 uB)=w:=(by apply mul_left_cancel (a:=K w);simpa only[inv_mul_cancel]using on);have wC (i:bN k) (hi:i=a.1\/i=b.1):uB i=1:=(by simp[uB,v_ _ hi]);apply cp ξ uB hv ?_ a.1 (wC _ (a8 rfl));intro i hi y u6;have hh:¬(i=a.1\/i=b.1):=λh=>hi (wC _ h);have e:y=uB i:=(by simpa using u6);subst y;refine⟨u i,hu i,E.bg f (B i 0),?_⟩;unfold uB;rw[sY _ hh,jq hr i];cases pg i<;>simp[nS]
set_option maxHeartbeats 600000 in
private lemma bB {k L:ce}{T:ac F}{w:F}
(g u:bN k->F)(pg:bN k->cs)(hu:Πi,u i∈T)
(hL:Πi,b8 (u i)=L)(ξ:bP T w k)
(hs:b8 w<L)
(hw:nF (d5 (λi=>g i*nS (pg i) (u i)*K (g i)))=w):∃d:Q k L,(Πi,u (cT d i)=u i)/\(Πi j,0<cy d i->0<cy d j->u i=u j->i=j)/\(Π{x y},aP d x=some y->aP d y=some x)/\(Π{x y},aP d x=some y->V d x≠V d y)/\N (b4.filter (λx=>aP d x=none))<L/\Πx y,aP d x=some y->bA d u x y:=by
 classical
 let r i:=nS (pg i) (u i);have hR:Πi,b8 (r i)=L:=λi=> E8 (bu _ _) (hL i);obtain⟨C⟩:=bH (aW (w:=w) (g:=g) (r:=r)) _ E.dV (eV hw);let G:Ae (aZ w g r):=⟨cW C.nP C.bn, cW S dI,rfl,rfl⟩;let ω (p:X k L):{x//G.n x}:=⟨aI hR p,R (aX _) (a5 ⟨p.1,rfl⟩)⟩;have pH:e4 ω:=λ_ _ h=>bw hR (congrArg b7 h);let m (p:X k L):co (X k L):=if h:∃q,G.nP (ω p)=ω q then some h.choose else none;have hm (p q:X k L):m p=some q↔G.nP (ω p)=ω q:=(by
    constructor
    ·intro h;unfold m at h;split at h
     ·exact E8 (‹∃q,G.nP (ω p)=ω q›).choose_spec (congrArg ω (f4 h))
     ·contradiction
    ·intro h;have e:∃q,G.nP (ω p)=ω q:=⟨q,h⟩;unfold m;rw[dif_pos e];exact congrArg some (pH (E8 e.choose_spec.symm h)))
 have hn (p:X k L):m p=none↔(G.nP (ω p)).val.I=0:=(by
    have ht:S (G.nP (ω p)).val=(G.nP (ω p)).val:=nE (G.nP (ω p));rcases cL hR ht with hh| ⟨q,hq⟩
    ·have he:¬∃q,G.nP (ω p)=ω q:=(by rintro⟨q,he⟩;exact aL q.1 1 (E8 (congrArg (λz=>z.val.I) he).symm hh));simp only[m,dif_neg he,hh]
    ·have he:m p=some q:=R (hm _ _) (gX hq);rw[he,hq];simp[aI,aL])
 have vI:N (b4.filter (λx=>m x=none))<L:=(by
    apply jH (jb (λp:X k L=>(G.nP (ω p)).val.aY) (t:=d6 (b8 w)) ?_ ?_)
    ·simpa only[ac.card_range]using hs
    ·intro p hp;have h:=W (hn p) (W a7 hp).2;have hb:=(G.nP (ω p)).val.bound;rw[h]at hb;simpa[M,b8,iU]using hb
    ·intro p hp q hq e;have he:=E.ext (E8 (W (hn p) (W a7 hp).2) (W (hn q) (W a7 hq).2).symm) e;exact pH (G.aU.injective (gX he)))
 let oQ:= b4.filter λp:{x//G.n x}=>∃q:{x//G.n x},p.val.cf q.val/\¬(G.nP q).val.cf (G.nP p).val;have o':N oQ<=(3*k+1)^2:=(by have CH:g4 G.nO:=C.bn;have rd:Π{x y},x<y->y<G.nO x->x<G.nO y/\G.nO y<G.nO x:=λ{x y}=>C.dQ (E.bQ x) (E.bQ y);have pT:Πx,aW (G.nO x)=Y (aW x):=λx=>C.bS x (E.bQ x);have rc:Πx,G.nO x≠x:=(by intro x hx;have h:=congrArg kA (pT x);rw[hx]at h;change(aW x).2= !(aW x).2 at h;exact(by decide:Πb:cs,b≠ !b) _ h);have uj:=E.dE CH rd rc (λx hx=>dS hx (pT x));have ui:=(dH G (by intros;apply dJ;assumption)).trans (E.dO CH rd uj);simpa[oQ,ir,i3 3 k]using ui);have hA:N (v m)<=aD k:=(by
    let b (p:X k L):bN k⊕↥oQ:=if p.2.val=0 then a4 p.1 else if h:∃q:↥oQ,q.val=ω (bl p)then a3 h.choose else a4 p.1;have he (p:X k L) (hp:p∈v m) (hz:p.2.val≠0):∃q:↥oQ,q.val=ω (bl p):=(by
       refine⟨⟨ω (bl p),R a7 ⟨b6 _,ω p,?_⟩⟩,rfl⟩;constructor
       ·exact⟨rfl,by simp[ω,aI,bl];omega⟩
       ·intro ee;have vW:¬bT (m (bl p)) (m p):=(W a7 hp).2.resolve_left hz;apply vW;cases pB:m (bl p)with
         |none=>have rx:=W (hn _) pB;rw[R (hn _) (E8 ee.1 rx)];trivial
         |some a=>
          have ha:=W (hm _ _) pB;rw[ha]at ee;cases sL:m p with
           |none=>have hz:=W (hn _) sL;exact(aL a.1 1 (E8 ee.1.symm hz)).elim
           |some c=>rw[W (hm _ _) sL]at ee;exact⟨(W (cF c.1 a.1 1 1) ee.1).1.symm,ee.2⟩)
    have CM:=jb b (s:=v m) (t:=b4) (by simp) (by
       intro p hp q hq eq;by_cases hz:p.2.val=0<;>by_cases hw:q.2.val=0
       ·simp[b,hz,hw]at eq;exact iO eq (c_ (hz.trans hw.symm))
       ·simp only[b,if_pos hz,b3 hw,dif_pos (he q hq hw),kh]at eq
       ·simp only[b,b3 hz,if_pos hw,dif_pos (he p hp hz),kh]at eq
       ·have ep:=(he p hp hz).choose_spec;have E7:=(he q hq hw).choose_spec;have ee:=ip (show a3 (he p hp hz).choose=a3 (he q hq hw).choose by simpa only[b,b3 hz,b3 hw,dif_pos (he p hp hz),dif_pos (he q hq hw)]using eq);have e:=pH (E8 ep.symm (E8 (congrArg b7 ee) E7));have rx:=congrArg (λz:X k L=>z.1) e;have sN:=congrArg (λz:X k L=>z.2.val) e;change p.2.val-1=q.2.val-1 at sN;exact iO rx (c_ (by omega)))
    rw[c6,ad.card_sum,im,ku]at CM;unfold aD;rw[i3 k 3,jX];exact E8 CM (jC o' k))
 let nm (i:bN k):=(b4.filter λj=>u j=u i).min' ⟨i,by simp⟩;have uD (i):u (nm i)=u i:=(by have h:nm i∈(b4:ac (bN k)).filter (λj=>u j=u i):=ac.min'_mem _ _;exact(W a7 h).2);have vz (i j) (h:u i=u j):nm i=nm j:=(by unfold nm;simp[h]);let d:Q k L:=(nm,pg,⟨m,hA⟩);refine⟨d,uD,?_,?_,?_,vI,?_⟩
 ·intro i j hi hj he;obtain⟨a,ha⟩:=io.mp hi;obtain⟨b,hb⟩:=io.mp hj;have Ed:nm a=i:=(W a7 ha).2;have D8:nm b=j:=(W a7 hb).2;exact E8 Ed.symm (E8 (vz a b (E8 (uD a).symm (Ed▸he)|>.trans (D8.symm▸uD b))) D8)
 ·intro x y h;apply R (hm _ _);rw[<-W (hm _ _) h,G.aU]
 ·intro x y h he;have hh:=W (hm _ _) h;have h1:=congrArg i8 he;have h2:=congrArg kA he;exact bj g u pg hu hL ξ r rfl G (λ_=>rfl) (λf hf=>C.dc f (λx _=>hf x)) (λx=>C.bS x (E.bQ x)) (ω x) (ω y) hh x y hR rfl rfl (E8 (uD x.1).symm (E8 (congrArg u h1) (uD y.1))) h2
 ·intro x y h;have e:=G.dU aW (λx=>C.bS x (E.bQ x)) (λx=>cw x) (ω x);rw[W (hm _ _) h]at e;have el (x:X k L):aW (ω x).val=P (pg x.1) (o (u x.1) (if pg x.1 then x.2 else x.2.rev)):=(by change(M w g r (B x.1 1))[x.2.val]'(aR hR x)=_;have he:M w g r (B x.1 1)=nz (nS (pg x.1) (u x.1)):=(by simp[M,r]);simpa only[he]using cu (pg x.1) (u x.1) x.2 (hL x.1));simpa only[bA,V,d,uD,<-el]using e
private def L (n:ce):ac F:=
  ((je H (n+1)).preimage ix.injOn).toFinset.filter
    (λw=>b8 (w*w)=2*(n+1))
private lemma bb {n:ce}{u:F}:u∈L n↔ b8 u=n+1/\b8 (u*u)=2*(n+1):=by simp only[L,a7,j4,fT.mem_preimage,fT.mem_ofPred_eq];rfl
private lemma dF (T:ac F){A n:ce}
(h:∃l:ae F,O l<=A/\ nF l≠1/\ b8 (nF l)<=n/\dt T l):∃k≤A,∃w:F,w≠1/\ b8 w<=n/\bP T w k/\∃(g u:bN k->F) (s:bN k->cs),(Πi,u i∈T)/\nF (d5 (λi=>g i*nS (s i) (u i)*K (g i)))=w:=by
 obtain⟨l,hA,rc,hn,ht⟩:=h;let w:=nF l;have p:∃k,∃l':ae F,O l'=k/\ nF l'=w/\dt T l':=⟨O l,l,rfl,rfl,ht⟩;obtain⟨l',EE,hp,hf⟩:=f9 p;have ξ:bP T w (ic p):=λt sk sd=>gF p ⟨t,rfl,sk,sd⟩;have hs (i:bN (O l')):∃r∈T,∃g:F,∃s:cs,l'[i.val]=g*nS s r*K g:=(by
    obtain⟨r,hr,g,hg|hg⟩:=hf _ (iC i.isLt)
    ·exact⟨r,hr,g,true,hg⟩
    ·exact⟨r,hr,g,false,hg⟩)
 choose u hu g s he using hs;refine⟨O l',EE.trans_le (E8 (ξ l rfl ht) hA),w,rc,hn,EE.symm▸ξ,g,u,s,hu,?_⟩;simp_rw[<-he];change nF (d5 l'.get)=w;rwa[ae.ofFn_get]
private lemma ca {n k:ce}{T:ac F}(hT:T⊆L n)
(w:F)(rc:w≠1)(hn:b8 w<=n)
(g u:bN k->F)(s:bN k->cs)(hu:Πi,u i∈T)
(hw:nF (d5 (λi=>g i*nS (s i) (u i)*K (g i)))=w):2<=k:=by
 match k with
  |0=>simp at hw;exact(rc hw.symm).elim
  |1=>have he:=(W bb (hT (hu 0)));have hs:=cQ (s 0) (u 0) (E8 he.2 (by rw[he.1]));have hl:=cA _ (g 0) hs;simp only[kj,ae.ofFn_zero,iG,lf,jZ]at hw;rw[hw,bu,he.1]at hl;omega
  |k+2=>omega
private lemma bZ (a:H):a6 {b:H//b≠Y a}=3:=by simp[jc,iX]
private def p (a:H):bN 3≃{b:H//b≠Y a}:=(m_ (bZ a)).symm
private lemma s {l:ae H}:IsReduced l↔l.IsChain (λa b=>b≠Y a):=by apply ae.IsChain.iff;intro a b;rcases a with ⟨a,p⟩;rcases b with ⟨b,q⟩;cases p<;>cases q<;>simp[Y,eq_comm]
private lemma bk {n:ce}(u:↥(L n))(j:bN (n+1))(h:j.val≠0):o u.val j≠Y (o u.val (⟨j.val-1,by have:=j.isLt;omega⟩:bN (n+1))):=by have hl:O (nz u.val)=n+1:=(W bb (nE u)).1;have pP:=W s (f7 (x:=u.val));have cg:j.val-1+1< O (nz u.val):=(by rw[hl];omega);have e:=d4.mp pP _ cg;have EZ:j.val< O (nz u.val):=(by omega);have xm:j.val-1< O (nz u.val):=(by omega);rw[w _ j EZ,w _ (⟨j.val-1,by omega⟩:bN (n+1)) xm];simpa[gJ (by omega:1<=j.val)]using e
private def bD {k L:ce}(d:Q k L)(t:ce):ac (X k L):=(l d t×ˢ b4)\r d t
private lemma cO {k L:ce}(d:Q k L)(t:ce):N (bD d t)=N (l d t)*L-N (r d t):=by have h:r d t⊆l d t×ˢ b4:=(by intro x hx;exact R k3 ⟨R a7 ⟨b6 _,(W a7 hx).2⟩,b6 _⟩);simp[bD,jx h]
private abbrev bc {k:ce}(n:ce)(d:Q k (n+1))(t:ce):={u:↥(l d t)->↥(L n)//fv d t (λi=>(u i).val)}
set_option maxHeartbeats 600000 in
private lemma ct {k:ce}(n:ce)(d:Q k (n+1))(t:ce):a6 (bc n d t)<=4^N (l d t)*3^(N (l d t)*(n+1)-N (r d t)):=by
 classical
 let EC (u:bc n d t):(↥(l d t)->H)×(↥(bD d t)->bN 3):=(λi=>o (u.val i).val (0:bN (n+1)),λv=>let i:↥(l d t):=⟨v.val.1,(W k3 (W k_ (nE v)).1).1⟩;if h:v.val.2.val=0 then 0 else (p (o (u.val i).val (bl v.val).2)).symm ⟨o (u.val i).val v.val.2,bk (u.val i) _ h⟩);have inj:e4 EC:=(by
    intro u v eq;have he (z:X k (n+1)) (hz:z.1∈l d t): o (u.val ⟨_,hz⟩).val z.2=o (v.val ⟨_,hz⟩).val z.2:=(by
       induction z using(gl.wf (ej d) wellFounded_lt).induction with
        |h z ih=>
         by_cases hf:z∈r d t
         ·obtain⟨x,hx,CU⟩:=d0.mp (W a7 hf).1;obtain⟨y,oh,hk⟩:=(W a7 hx).2;have hy:(V d y).1∈l d t:=(by have:=ef hk;have hu:=(W a7 hz).2;exact R a7 ⟨b6 _,hu.trans (CU▸this)⟩);have s9:(V d x).1∈l d t:=CU.symm▸hz;have e:=ih (V d y) (show ej d (V d y)<ej d z from CU▸hk) hy;have eu:=nE u x y oh s9 hy;have ev:=nE v x y oh s9 hy;have es:= E8 eu.symm (congrArg (P (cE d y.1)) e)|>.trans ev;cases hs:cE d x.1<;>simpa[hs,P,CU,e4.eq_iff (show e4 Y from g4.injective bE)]using es
         ·by_cases h0:z.2.val=0
          ·have e:=jq (congrArg i8 eq) ⟨z.1,hz⟩;have Aw:z.2=0:=c_ h0;simpa[EC,Aw]using e
          ·have nZ:ej d (bl z)<ej d z:=(by apply R kI;right;refine⟨rfl,R kI (a5 ⟨rfl,?_⟩)⟩;change z.2.val-1<z.2.val;omega);have eh:=ih (bl z) nZ hz;let a:↥(bD d t):=⟨z,R k_ ⟨R k3 ⟨hz,b6 _⟩,hf⟩⟩;have e:=jq (congrArg kA eq) a;change(if h:z.2.val=0 then _ else _)=(if h:z.2.val=0 then _ else _) at e;simp only[dif_neg h0]at e;have e':Πa b:H,Πsk:a≠Y (o (u.val ⟨z.1,hz⟩).val (bl z).2),Πsd:b≠Y (o (v.val ⟨z.1,hz⟩).val (bl z).2),(p _).symm ⟨a,sk⟩=(p _).symm ⟨b,sd⟩->a=b:=(by change o (u.val ⟨z.1,hz⟩).val (bl z).2=o (v.val ⟨z.1,hz⟩).val (bl z).2 at eh;rw[eh];intro a b sk sd e;exact congrArg b7 (nw (p _).symm e));exact e' _ _ _ _ e)
    apply gX;funext i;apply gX;apply ix;apply gx
    ·exact E8 (W bb (nE (u.val i))).1 (W bb (nE (v.val i))).1.symm
    ·intro j EZ xm;have hj:j<n+1:=EZ.trans_le (W bb (nE (u.val i))).1.le;simpa only[w _ (⟨j,hj⟩:bN (n+1)) EZ,w _ (⟨j,hj⟩:bN (n+1)) xm]using he (i.val,⟨j,hj⟩) (nE i))
 simpa[iX,jR,ku,cO]using kF EC inj
private abbrev z (A L:ce):=Σ k:bN (A+1),Q k.val L×bN (k.val+1)
private def el {A L:ce}(p:z A L):Prop:=let j:=N (l p.2.1 p.2.2.val)
  let f:=N (r p.2.1 p.2.2.val)
  (j=1/\L<=4*f)\/(2<=j/\(j-1)*L<=2*f)
private def db {n k t:ce}{d:Q k (n+1)}(u:bc n d t):ac F:=b4.image (λi=>(u.val i).val)
private def J {A n:ce}(p:z A (n+1)):ac (ac F):=
  if el p then
    (b4.filter λu:bc n p.2.1 p.2.2.val=>e4 (λi=>(u.val i).val)).image db
  else ∅
private lemma dK {A n:ce}(p:z A (n+1)):N (J p)<=4^N (l p.2.1 p.2.2.val)*3^(N (l p.2.1 p.2.2.val)*(n+1)-N (r p.2.1 p.2.2.val)):=by
 by_cases hp:el p
 ·unfold J;rw[if_pos hp];exact lW.trans (E8 (iT _) (ct n p.2.1 p.2.2.val))
 ·simp[J,hp]
private lemma bI {A n:ce}(p:z A (n+1)){S:ac F}(h:S∈J p):el p/\S⊆L n/\ N S=N (l p.2.1 p.2.2.val):=by
 unfold J at h;split at h
 ·rename_i hp;obtain⟨v,hv,rfl⟩:=d0.mp h;refine⟨hp,?_,?_⟩
  ·intro x hx;obtain⟨i,_,rfl⟩:=d0.mp hx;exact nE (v.val i)
  ·rw[db,ac.card_image_of_injective _ (W a7 hv).2,c6,ku]
 ·simp at h
private lemma fa {A n:ce}{T:ac F}(hT:T⊆L n)
(h:∃l:ae F,O l<=A/\ nF l≠1/\ b8 (nF l)<=n/\dt T l):∃(p:z A (n+1)) (S:ac F),S∈J p/\S⊆T:=by
 obtain⟨k,hk,w,rc,hn,ξ,g,u,s,hu,hw⟩:=dF T h;have u8:=ca hT w rc hn g u s hu hw;obtain⟨d,yK,EB,CH,x_,CW,uf⟩:=bB g u s hu (λi=>(W bb (hT (hu i))).1) ξ (by omega:b8 w<n+1) hw;obtain⟨t,ht,D1⟩:=dG d u8 CH x_ CW;let p:z A (n+1):=⟨⟨k,by omega⟩,d,⟨t,ce.lt_succ_of_le (W mH ht).2⟩⟩;let v:bc n d t:=⟨λi=>⟨u i.val,hT (hu i.val)⟩,λx y e _ _=>uf x y e⟩;have vE:e4 (λi=>(v.val i).val):=(by intro i j e;apply gX;have hi:=(W a7 (nE i)).2;have hj:=(W a7 (nE j)).2;have B':=(W mH ht).1;exact EB i.val j.val (by omega) (by omega) e);refine⟨p,db v,?_,?_⟩
 ·have hp:el p:=D1;simp only[J,if_pos hp];exact R d0 ⟨v,R a7 ⟨b6 _,vE⟩,rfl⟩
 ·intro x hx;obtain⟨i,_,rfl⟩:=d0.mp hx;exact hu i.val
private def k {A n:ce}(nP:ac F):ac F:=(b4:ac (z A (n+1))).biUnion λp=>((J p).filter λS=>S⊆nP).biUnion id
private lemma cq {A n:ce}(nP:ac F):k (A:=A) (n:=n) nP⊆nP:=by intro x hx;obtain⟨p,_,hx⟩:=gM.mp hx;obtain⟨S,hS,hx⟩:=gM.mp hx;exact(W a7 hS).2 hx
private lemma cr {A n:ce}{nP:ac F}(h:nP⊆L n):¬∃l:ae F,O l<=A/\ nF l≠1/\ b8 (nF l)<=n/\dt (nP\k (A:=A) (n:=n) nP) l:=by intro hl;obtain⟨p,S,hS,ν⟩:=fa (l6.trans h) hl;have hj:0< N S:=(by obtain⟨hp,_,hh⟩:=bI p hS;rw[hh];rcases hp with ⟨e,_⟩| ⟨e,_⟩<;>omega);obtain⟨x,hx⟩:=io.mp hj;have DD:x∈k (A:=A) (n:=n) nP:=(by exact R gM ⟨p,b6 _,R gM ⟨S,R a7 ⟨hS,E8 ν l6⟩,hx⟩⟩);exact(W k_ (ν hx)).2 DD
private def b (δ:U)(n:ce):ce:=⌈(3:U)^(((1:U)/2-δ)*n)⌉₊
private lemma cP {A n:ce}(m:ce)(hm:A<=m):∑nP∈(L n).powersetCard m,N (k (A:=A) (n:=n) nP)<=∑p:z A (n+1),∑S∈J p,N S*(N (L n)-N S).choose (m-N S):=by
 calc _<=∑nP∈(L n).powersetCard m,∑p:z A (n+1),∑S∈(J p).filter (λS=>S⊆nP),N S:=(by apply e6;intro nP _;exact iR.trans (e6 λp _=>iR))
  _=_:=(by rw[mz];apply h_ rfl;intro p _;simp only[ac.sum_filter];rw[mz];apply h_ rfl;intro S hS;have h:=bI p hS;have CB:N S<=m:= E8 h.2.2.le (E8 (by have e:=iT (l p.2.1 p.2.2.val);simpa using e:N (l p.2.1 p.2.2.val)<=p.1.val) (show p.1.val<=m from E8 (ce.le_of_lt_succ p.1.isLt) hm));rw[<-ac.sum_filter,gG,iE,ac.card_filter_powersetCard_subset _ _ _ h.2.1 CB,i3,lv])
private lemma cz {α:Type*}[cc α](ww:ac α)(m:ce)
(f:α->ce)(h:4*(∑nP∈ww,f nP)< m*N ww):N ww<2*N (ww.filter λnP=>2*f nP<=m):=by
 let pd:=ww.filter λnP=>2*f nP<=m;let oQ:=ww.filter λnP=>m<2*f nP;have hb:oQ=ww\pd:=(by ext x;by_cases hx:x∈ww<;>simp[oQ,pd,hx,not_le]);have CL:m*N oQ<=2*(∑nP∈ww,f nP):=(by
    calc _=∑nP∈oQ,m:=(by rw[gG,iE,lv,i3])
     _<=∑nP∈oQ,2*f nP:=e6 λnP hR=>(W a7 hR).2.le
     _<=_:=(by rw[<-lw];exact g5 _ (kG (kV _ _))))
 have hc:N pd+N oQ=N ww:=(by rw[hb,jX];exact mP (kV _ _));by_contra! o';change 2*N pd<=N ww at o';have he:N ww<=2*N oQ:=(by omega);have h':=g5 m he;rw[<-ki,i3 m 2,ki]at h';omega
private def ch (a:H):(n:ce)->(bN n->bN 3)->ae H
  | 0,_=>[a]
  | n+1,f=>a::ch (p a (f 0)).val n (f∘ iN)
@[simp] private lemma tB (a:H)(n:ce)(f:bN n->bN 3):O (ch a n f)=n+1:=by induction n generalizing a with
  |zero=>rfl
  |succ n ih=>simp[ch,ih]
@[simp] private lemma ec (a:H)(n:ce)(f:bN n->bN 3):(ch a n f).head? =some a:=by cases n<;>rfl
private lemma eu (a:H)(n:ce)(f:bN n->bN 3):(ch a n f).IsChain λa b=>b≠Y a:=by
 induction n generalizing a with
  |zero=>simp[ch]
  |succ n ih=>simp[ch,g_,ih,nE (p a (f 0))]
private lemma ew (a:H)(n:ce):e4 (ch a n):=by
 induction n generalizing a with
  |zero=>intro f g _;exact fX.elim _ _
  |succ n ih=>intro f g e;have et:=(kt e).2;have eh:(p a (f 0)).val=(p a (g 0)).val:=(by simpa only[ec,mg]using congrArg ae.head? et);have sn:=nw (p a) (gX eh);have BF:=ih _ (by simpa only[sn]using et);funext j;refine lE sn (λi=>jq BF i) j
private lemma cJ (a:H)(n:ce)(f:bN n->bN 3):∃b:H,let l:=ch a n f++[b];IsReduced (l++l):=by let w:=ch a n f;have hw:w≠[]:=(by intro h;have:=congrArg O h;simp[w]at this);let z:=nJ w hw;have Ep:¬(b4:ac H)⊆{Y a,Y z}:=(by intro h;have hc:= E8 (c8 h) (ac.card_insert_le _ _);simp[iX]at hc);obtain⟨b,_,hb⟩:=W ac.not_subset Ep;have he:b≠Y a/\b≠Y z:=(by simpa using hb);have x8:a≠Y b:=λh=>he.1 (by rw[h,bE]);have DV:Πx∈w.getLast?,x=z:=(by simp[ii hw,z]);refine⟨b,R s ?_⟩;have pP:(w++[b]).IsChain (λa b=>b≠Y a):=(by apply kR (eu a n f) (by simp);intro x hx y hy;have h:=DV _ hx;simp at hy;subst x;subst y;exact he.2);apply kR pP pP;intro x hx y hy;have Dr:x=b:=(by simpa[eq_comm]using hx);have u6:y=a:=(by simpa[ae.head?_append,w,eq_comm]using hy);simpa[Dr,u6]using x8
private lemma cH (n:ce)(hn:1<=n):3^(n-1)<=N (L n):=by obtain⟨q,rfl⟩:=ce.exists_eq_add_of_le hn;let a:H:=(0,true);let ρ (f:bN q->bN 3):=ch a q f++[(cJ a q f).choose];have pP (f:bN q->bN 3):IsReduced (ρ f++ρ f):=(cJ a q f).choose_spec;have cg (f:bN q->bN 3):O (ρ f)=(1+q)+1:=(by simp[ρ];omega);let u (f:bN q->bN 3):↥(L (1+q)):=⟨mk (ρ f),by rw[bb,gN];change O (i6 (ρ f))=_/\ O (i6 (ρ f++ρ f))=_;have hh:i6 (ρ f)=ρ f:=(R s (W s (pP f)).left_of_append).reduce_eq;rw[(pP f).reduce_eq,hh];exact⟨cg f,by rw[iz,cg];omega⟩⟩;have EB:e4 u:=(by intro f g h;have hr (f:bN q->bN 3):nz (mk (ρ f))=ρ f:=(R s (W s (pP f)).left_of_append).reduce_eq;have he:=congrArg (λz:↥(L (1+q))=>nz z.val) h;change nz (mk (ρ f))=nz (mk (ρ g)) at he;rw[hr,hr]at he;apply ew a q;exact(ae.append_inj he (by simp)).1);simpa[jR,ku]using kF u EB
private lemma dq {nQ m j:ce}(hj:j<=m)(hm:m<=nQ)(hN:0<nQ)
(oM:2*j<=nQ):(((nQ-j).choose (m-j):ce):U)<=(nQ.choose m:U)*(2*(m:U)/(nQ:U))^j:=by
 have e:=congrArg (λu:ce=>u*j.factorial) (ce.choose_mul (n:=nQ) (k:=m) hj);have he:nQ.choose m*m.descFactorial j=(nQ-j).choose (m-j)*nQ.descFactorial j:=(by rw[show m.descFactorial j=m.choose j*j.factorial by rw[mN,i3],show nQ.descFactorial j=nQ.choose j*j.factorial by rw[mN,i3]];simpa[ki,ce.mul_left_comm,i3]using e);have xR:(0:U)<nQ:=(by exact_mod_cast hN);have hl:((nQ:U)/2)^j<=(nQ.descFactorial j:U):=(by have h:(nQ:U)/2<=((nQ+1-j:ce):U):=(by rw[kp (by omega)];push_cast;have hh:(2:U)*j<=nQ:=(by exact_mod_cast oM);linarith);exact(kS (by positivity) h _).trans (by exact_mod_cast ce.pow_sub_le_descFactorial nQ j));have hr:(m.descFactorial j:U)<=(m:U)^j:=(by exact_mod_cast ce.descFactorial_le_pow m j);have e':(nQ.choose m:U)*(m.descFactorial j:U)=((nQ-j).choose (m-j):U)*(nQ.descFactorial j:U):=(by exact_mod_cast he);have h:=(e9 hl (by positivity:0<=((nQ-j).choose (m-j):U))).trans (e'.symm.le.trans (e9 hr (by positivity)))
 calc _<=((nQ.choose m:U)*(m:U)^j)/((nQ:U)/2)^j:=R (iI (by positivity)) h
  _=_:=(by rw[kf,<-div_pow];congr 2;ring)
private lemma bX (δ:U)(CA:δ<1/2)(n:ce):(b δ n:U)<=2*(3:U)^(((1:U)/2-δ)*n):=by have h:=nd (a:=(3:U)^(((1:U)/2-δ)*n)) (by positivity);have hh:1<=(3:U)^(((1:U)/2-δ)*n):=U.one_le_rpow (by norm_num) (by positivity);unfold b;linarith
private lemma dh (A L:ce)(hL:1<=L):a6 (z A L)<=((A+1)^(A+2)*2^A*(A+1)^(2*aD A))*L^(2*aD A):=by
 rw[ad.card_sigma]
 calc _<=∑_:bN (A+1),(A+1)^A*2^A*((A+1)*L)^(2*aD A)*(A+1):=(by
    apply e6;intro k _;rw[iX,im];have hk:k.val<=A:=(by have:=k.isLt;omega);have hc:k.val*L+1<=(A+1)*L:=(by rw[ce.succ_mul];have:=kJ L hk;omega);have hd:k.val*L*(k.val*L+1)+1<=((A+1)*L)^2:=(by have hh:k.val*L*(k.val*L+1)+1<=(k.val*L+1)^2:=(by nlinarith);exact hh.trans (kO hc _));have hb:aD k.val<=aD A:=(by unfold aD;have h:=kO (show k.val*3+1<=A*3+1 by omega) 2;omega);apply k4 ((cR _ _).trans ?_) (by omega);apply k4
    ·exact k4 (E8 (kO (by omega:k.val<=A+1) _) (lK (by omega) hk)) (lK (by norm_num) hk)
    ·exact E8 (kO hd _) (by rw[<-pow_mul];exact lK (by positivity) (by omega)))
  _=_:=(by simp[iK,gW];ring)
private lemma bF {A n j f nQ:ce}(δ:U)(CA:0<δ)(pE:δ<1/2)
(hn:1<=n)(hN:3^(n-1)<=nQ)(hj:j<=A)(hf:f<=j*(n+1))
(hp:(j=1/\n+1<=4*f)\/(2<=j/\(j-1)*(n+1)<=2*f)):let m:U:=b δ n
    (4:U)^j*3^(j*(n+1)-f)*(2*m/nQ)^j<=(144:U)^A*m*(3:U)^(-(min δ (1/4))*n):=by
  dsimp only;let m:U:=b δ n;let d:U:=1/2-δ;let η:U:=min δ (1/4);change _<=(144:U)^A*m*3^(-η*n)
  have zj:1<=j:=by rcases hp with h|h<;>omega
  have uE:(1:U)<=n:=by exact_mod_cast hn
  have hm:0<=m:=by positivity
  have xR:(3:U)^((n:U)-1)<=nQ:=by
    rw[show (n:U)-1=((n-1:ce):U) from by simp[kp hn],g8]
    exact_mod_cast hN
  have nZ:(0:U)<nQ:=(U.rpow_pos_of_pos (by norm_num) _).trans_le xR
  have yD:2*m/nQ<=2*m*(3:U)^(1-(n:U)):=by
    calc
      _<=2*m/(3:U)^((n:U)-1):=div_le_div_of_nonneg_left (by positivity) (by positivity) xR
      _=_:=by rw[div_eq_mul_inv,<-U.rpow_neg (by norm_num)];congr 2;ring
  have h3:(3:U)^(j*(n+1)-f:ce)*((3:U)^(1-(n:U)))^j=(9:U)^j*(3:U)^(-(f:U)):=by
    rw[<-g8 (3:U) (j*(n+1)-f),
      show ((3:U)^(1-(n:U)))^j=(3:U)^((1-(n:U))*(j:U)) by
        rw[mu (by norm_num),g8]]
    rw[<-jP (by norm_num)];push_cast[kp hf];rw[show (j:U)*((n:U)+1)-(f:U)+(1-(n:U))*j=2*j-(f:U) by ring];rw[kb,jP (by norm_num),mu (by norm_num),g8];norm_num
  have hE:d*n*((j-1:ce):U)-(f:U)<=-η*n:=by
    have he:=la δ (1/4);have rq:=k7 δ (1/4)
    rcases hp with ⟨rfl,h⟩| ⟨h,h'⟩
    · have h':(n:U)+1<=4*(f:U):=by exact_mod_cast h
      simp only[lc,mn,mul_zero,zero_sub];have:=gY rq (by positivity:0<=(n:U));linarith
    · have h':((j-1:ce):U)*((n:U)+1)<=2*(f:U):=by exact_mod_cast h'
      have xr:(1:U)<=(j-1:ce):=by exact_mod_cast (show 1<=j-1 by omega)
      have hd:δ*(n:U)<=δ*n*((j-1:ce):U):=le_mul_of_one_le_right (by positivity) xr;have Et:=gY he (by positivity:0<=(n:U));dsimp[d];linarith
  have u7:m^(j-1)<=(2*(3:U)^(d*n))^(j-1):=kS hm (bX δ pE n) _
  have AR:m^(j-1)*(3:U)^(-(f:U))<=(2:U)^(j-1)*(3:U)^(-η*n):=by
    refine(gY u7 (by positivity)).trans ?_
    rw[gW,gE,show ((3:U)^(d*n))^(j-1)=(3:U)^(d*n*((j-1:ce):U)) by
      rw[mu (by norm_num:(0:U)<=3) (d*n) ((j-1:ce):U),g8],<-jP (by norm_num),<-kb]
    exact e9 (j0 (by norm_num) hE) (by positivity)
  have AQ:m^j=m*m^(j-1):=by
    conv_lhs=>rw[show j=(j-1)+1 by omega,lA,gO]
  calc
    _<=(4:U)^j*3^(j*(n+1)-f)*(2*m*(3:U)^(1-(n:U)))^j:=by gcongr
    _=(72:U)^j*m^j*(3:U)^(-(f:U)):=by
      rw[gW,gW]
      calc
        _=((4:U)^j*2^j*m^j)*((3:U)^(j*(n+1)-f:ce)*((3:U)^(1-(n:U)))^j):=by ring
        _=_:=by
          rw[h3]
          calc
            _=(((4:U)^j*2^j)*9^j)*m^j*3^(-(f:U)):=by ring
            _=_:=by rw[<-gW,<-gW];norm_num
    _<=((72:U)^j*(2:U)^(j-1))*m*(3:U)^(-η*n):=by
      rw[AQ]
      calc
        _=(72:U)^j*m*(m^(j-1)*3^(-(f:U))):=by ring
        _<=(72:U)^j*m*(2^(j-1)*3^(-η*n)):=e9 AR (by positivity)
        _=_:=by ring
    _<=_:=by
      have he:(72:U)^j*(2:U)^(j-1)<=(144:U)^A:=by
        calc
          _<=(72:U)^A*(2:U)^A:=lm
            (ng (by norm_num) hj) (ng (by norm_num) (by omega))
            (by positivity) (by positivity)
          _=_:=by norm_num [<-gW]
      gcongr
private lemma h (c:U)(a:ce)(η:U)(Et:0<η):kw (λn:ce=>c*((n:U)+1)^a*(3:U)^(-η*n)) f' (𝓝 0):=by
 have ht:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a:U) (η*e5 3) (mul_pos Et (U.log_pos (by norm_num)))).comp (tendsto_atTop_add_const_right _ 1 kE);have D1:=ht.const_mul (c*ie (η*e5 3));rw[mul_zero]at D1;convert D1 using 1;ext n;change c*((n:U)+1)^a*3^(-η*n)=c*ie (η*e5 3)*(((n:U)+1)^(a:U)*ie (-(η*e5 3)*((n:U)+1)));rw[g8,nb (by norm_num)]
 calc _=c*((n:U)+1)^a*ie ((η*e5 3)+(-(η*e5 3)*((n:U)+1))):=(by congr 2;ring)
  _=_:=(by rw[U.exp_add];ring)
private lemma cm (A:ce)(δ:U)(CA:0<δ)(pE:δ<1/2):∀ᶠ n:ce in f',1<=n/\A<=b δ n/\0<b δ n/\b δ n<=N (L n)/\2*A<=N (L n):=by
 let d:U:=1/2-δ;have hd:0<d:=R sub_pos pE;have he:=(mO 3 (by norm_num)).comp (mT hd kE);have rq:∀ᶠ n:ce in f',(max A 1:U)<=(3:U)^(d*n):=he.eventually_ge_atTop _;filter_upwards[rq,lI (4:ce)]with n hn uE;have h1:1<=n:=(by omega);have hs:max A 1<=b δ n:=(by exact_mod_cast hn.trans (mF _));have rU:=cH n h1;have hp:(3:U)^((n:U)-1)<=(N (L n):U):=(by rw[show (n:U)-1=((n-1:ce):U) from by simp[kp h1],g8];exact_mod_cast rU);have yJ:(n:U)>=4:=(by exact_mod_cast uE);have oY:d*n+1<=(n:U)-1:=(by have he:d*n<=(1/2)*(n:U):=gY (by dsimp [d];linarith) (by positivity);linarith);have hN:3*(3:U)^(d*n)<=N (L n):=(by rw[show (3:U)*3^(d*n)=3^(1+d*n) by rw[jP (by norm_num),U.rpow_one]];exact E8 (j0 (by norm_num) (by linarith)) hp);have hu:=bX δ pE n;have hA:(A:U)<=(3:U)^(d*n):= E8 (le_max_left _ _) hn;refine⟨h1,by omega,by omega,?_,?_⟩
 ·exact_mod_cast(show (b δ n:U)<=N (L n) by linarith)
 ·exact_mod_cast(show (2:U)*A<=N (L n) by linarith)
set_option maxHeartbeats 600000 in
private lemma bs (A:ce)(δ:U)(CA:0<δ)(pE:δ<1/2):
    ∀ᶠ n:ce in f',let m:=b δ n
      let ww:=(L n).powersetCard m
      4*(∑nP∈ww,N (k (A:=A) (n:=n) nP))< m*N ww:=by
 let C:ce:=(A+1)^(A+2)*2^A*(A+1)^(2*aD A);let η:=min δ (1/4);have ht:=h (4*(C:U)*A*144^A) (2*aD A) η (lt_min CA (by norm_num));filter_upwards[cm A δ CA pE,ht.eventually_lt_const (show (0:U)<1 by norm_num)]with n hn oY;dsimp only;obtain⟨hn,hm,AS,zg,hN⟩:=hn;let nQ:=N (L n);let m:=b δ n;let a:U:=(m:U)*(nQ.choose m:U);have r2:0<a:=mul_pos (by exact_mod_cast AS) (by exact_mod_cast ce.choose_pos zg);have rS (p:z A (n+1)): (∑S∈J p,(N S:U)*((nQ-N S).choose (m-N S):U))<=A*(144:U)^A*(3:U)^(-η*n)*a:=(by
    let j:=N (l p.2.1 p.2.2.val);let f:=N (r p.2.1 p.2.2.val);have hj:j<=A:=(by simpa using iT (l p.2.1 p.2.2.val):j<=p.1.val).trans (by have:=p.1.isLt;omega);have hf:f<=j*(n+1):=(by have hh:=c8 (show r p.2.1 p.2.2.val⊆l p.2.1 p.2.2.val×ˢ b4 by intro x hx;exact R k3 ⟨R a7 ⟨b6 _,(W a7 hx).2⟩,b6 _⟩);simpa[f,j]using hh);by_cases hp:el p
    ·have hw:=bF δ CA pE hn (cH n hn) hj hf hp;have sW:=dq (E8 hj hm) zg (by omega:0<nQ) (E8 (g5 2 hj) hN)
     calc _<=∑_∈J p,(A:U)*(nQ.choose m:U)*(2*(m:U)/nQ)^j:=(by apply e6;intro S hS;rw[(bI p hS).2.2];change(j:U)*((nQ-j).choose (m-j):U)<=_;have xr:(j:U)<=(A:U):=(by exact_mod_cast hj);rw[gE];exact lm xr sW (by positivity) (by positivity))
      _<=((4:U)^j*3^(j*(n+1)-f))*(A*(nQ.choose m:U)*(2*(m:U)/nQ)^j):=(by rw[gG,iE];gcongr;exact_mod_cast dK p)
      _<=_:=(by
        dsimp only[a]
        calc _=(A:U)*(nQ.choose m:U)*((4:U)^j*3^(j*(n+1)-f)*(2*(m:U)/nQ)^j):=(by ring)
         _<=(A:U)*(nQ.choose m:U)*((144:U)^A*m*(3:U)^(-η*n)):=e9 hw (by positivity)
         _=_:=(by ring))
    ·simpa[J,hp]using(show 0<=(A:U)*144^A*3^(-η*n)*a by positivity))
 have ET:=e6 (s:=(b4:ac (z A (n+1)))) (λp _=>rS p);rw[gG,iE,c6]at ET;have vH:(a6 (z A (n+1)):U)<=(C:U)*((n:U)+1)^(2*aD A):=(by exact_mod_cast dh A (n+1) (by omega));have CL:((∑nP∈(L n).powersetCard m,N (k (A:=A) (n:=n) nP):ce):U)<=(C:U)*((n:U)+1)^(2*aD A)*(A*144^A*(3:U)^(-η*n)*a):=(by
    calc _<=∑p:z A (n+1),∑S∈J p,(N S:U)*((nQ-N S).choose (m-N S):U):=(by exact_mod_cast cP (n:=n) m hm)
     _<=_:= E8 ET (gY vH (by positivity)))
 rw[ac.card_powersetCard];have h':=mul_lt_mul_of_pos_right oY r2;have e:(4:U)*((∑nP∈(L n).powersetCard m,N (k (A:=A) (n:=n) nP):ce):U)<a:=(by
    calc _<=4*((C:U)*((n:U)+1)^(2*aD A)*(A*144^A*(3:U)^(-η*n)*a)):=(by gcongr)
     _=((4*(C:U)*A*144^A)*((n:U)+1)^(2*aD A)*(3:U)^(-η*n))*a:=(by ring)
     _<a:=(by simpa only[one_mul]using h'))
 dsimp only[a]at e;exact_mod_cast e
end
end OMA.Mo55737H2
open OMA.Mo55737H2 Filter in
theorem sub_H2:OMA.R_mo_55737_R1.H2:=by
 classical
 intro δ CA pE A;filter_upwards[bs A δ CA pE]with n hn;let ww:=(L n).powersetCard (b δ n);have h:=cz ww (b δ n) (λnP=>N (k (A:=A) (n:=n) nP)) hn;let pd:=ww.filter λnP=>2*N (k (A:=A) (n:=n) nP)<=b δ n;have ν:pd⊆ww.filter (λnP=>∃D⊆nP,2*N D<=N nP/\¬∃l:ae OMA.S_mo_55737.F,O l<=A/\ nF l≠1/\ b8 (nF l)<=n/\dt (nP\D) l):=(by intro nP hR;obtain⟨hR,hD⟩:=a7.mp hR;have hh:=iQ.mp hR;exact R a7 ⟨hR,_,cq _,hh.2.symm▸hD,cr hh.1⟩);exact h.trans_le (g5 2 (c8 ν))
end
theorem OMA.solution:type_of%@OMA.S_mo_55737.main:=OMA.R_mo_55737_R1.main sub_H1 sub_H2
