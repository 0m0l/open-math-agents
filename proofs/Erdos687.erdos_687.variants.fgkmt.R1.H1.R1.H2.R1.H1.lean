import OMAReductions.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1
import Mathlib
open _root_ renaming Squarefree->c0,NeZero->c1,ZMod->c2
open Nat renaming totient_prime->gW,cast_sub->gl,cast_one->gz,floor_le->gL,lt_floor_add_one->gd,cast_nonneg->fF,Coprime->fA,Prime->fH,le_induction->jo,lt_of_lt_of_le->fP,zero_lt_one->fS,cast_add->gX,succ_pos->jO,sub_le->kh,primesLE->w,floor_natCast->gH,cast_ofNat->jZ,pos_of_ne_zero->gR,card_eq_fintype_card->iX,card_Icc->mw,add_sub_cancel->gS,div_le_self->iv,mem_primesLE->ll,add_mul->o2,mul_le_mul_left->gg,cast_mul->iP,mul_comm->mx,le_succ->j9,floor->i5,sub_add_cancel->l9,cast_zero->km,lcm->fG,dvd_lcm_left->ie,dvd_lcm_right->gZ,lcm_dvd_mul->kZ,lcm_ne_zero->jH,le_mul_self->jI,le_of_dvd->ix,mul_pos->gN,mul_le_mul->gF,minFac_prime->nh,dvd_gcd->o4,le_floor_iff->kA,card_Ioc->oM,le_floor->jg,totient->jz,ne_of_gt->mE,le_of_lt_succ->mF,le_mul_of_pos_right->i6,pow_log_le_self->iV,cast_pow->kR,pow_pos->o8,log->L,lt_pow_succ_log_self->ko,lt_succ_of_le->kc,log_mono_right->mf,pow_le_pow_right->jB,div_mul_le_self->l1,sub_pos_of_lt->mG,divisors->k,dvd_of_mem_divisors->y,mul_div_cancel'->ib,pos_of_mem_divisors->kE,div_pos->o9,sum_totient->nN,centralBinom->d,sqrt->q,factorization_eq_zero_of_not_prime->gG,factorization_choose_le_one->jh,cast_prod->na,primeFactors_mul->iK,succ_ne_zero->nr,eq_zero_or_pos->i4,div_le_div_right->lL,div_add_mod->lf,totient_eq_mul_prod_factors->hO,primeFactors->iS,primeFactors_mono->iz,coprime_comm->nt,coprime_iff_gcd_eq_one->iL,exists_prime_and_dvd->gC,prod_primeFactors_dvd->gx,pos_of_dvd_of_pos->ly,coprime_zero_right->kT,floor_mono->n7,gcd->jc,gcd_eq_left->nR,gcd_pos_of_pos_left->i7,factorization_lcm->lz,eq_of_mul_eq_mul_left->j7,coprime_one_left->jD,div_self->oS,le_mul_of_pos_left->kU,mul_le_mul_right->lN,cast_sum->oV,coprime_primes->ik,totient_mul->gf,prime_two->oI,mem_divisors->mP,totient_le->kV,totient_one->i8,coprime_prod_right_iff->kX,div_dvd_div->kg,lcm_pos->pL
open Real renaming log->V,rpow_one->kJ,log_pos->ip,rpow_natCast->gv,rpow_mul->hZ,rpow_le_rpow->iN,rpow_add->gA,sqrt_eq_rpow->iq,log_le_log->e,log_rpow->nb,log_mul->kK,rpow_sub->pl,rpow_le_rpow_of_exponent_le->fX,exp->fB,rpow_pos_of_pos->hH,tendsto_pow_mul_exp_neg_atTop_nhds_zero->ic,sq_sqrt->i0,exp_neg->kL,exp_pos->i1,mul_self_sqrt->jx,rpow_def_of_pos->i9,exp_add->jP,log_nonneg->b,sqrt_nonneg->iu,log_le_sub_one_of_pos->ga,norm_of_nonneg->lY,rpow_nonneg->kG,norm_eq_abs->fT,rpow_neg->pn,log_pow->kM,rpow_le_rpow_of_nonpos->iA,log_two_lt_d9->jy,log_lt_log->mV,exp_log->mA,log_div->kO,pi_pos->ps,pi_gt_three->mb,rpow_neg_one->mB,sqrt_le_sqrt->kb,log_sqrt->pv,exp_nat_mul->ni,add_one_le_exp->mX,log_natCast_nonneg->ig,volume_Icc->nK,le_log_one_add_of_nonneg->gP,log_one->mJ,exp_one_lt_d9->jf,pi_ne_zero->oe,sqrt_mul->og,sqrt_sq->mO,one_le_rpow->ph,log_prod->pj,log_two_gt_d9->ks,le_log_iff_exp_le->ke,volume_Ioo->mn,log_le_iff_le_exp->hG,exp_nonneg->kW,one_le_exp->mo,exp_mul->pM
open Filter renaming atTop->fJ,eventually_ge_atTop->N,eventually_of_mem->jd,Tendsto->as,eventually_gt_atTop->jN
open Finset renaming Icc->fy,Ioc->fD,sum_div->gQ,sum_le_sum->fC,Ico->K,sum_Ico_succ_top->iw,sum_le_sum_of_subset_of_nonneg->l,sum_Icc_succ_top->gO,sum_congr->U,sum_add_distrib->gp,sum_const->fL,mul_sum->fR,sum_nonneg->m,sum_filter->gj,sum_filter_add_sum_filter_not->fY,abs_sum_le_sum_abs->ia,sum_insert->gn,range->o,le_sup'->j0,card_le_univ->ji,sup'_le->ny,mem_of_mem_erase->kv,card_filter_le->iC,mem_union->kx,disjoint_left->lG,sum_union->ky,mem_filter->fO,mem_Ioc->s,sum_sub_distrib->fN,mem_Icc->lH,sum_mul->kH,card_univ->kz,mem_univ->gw,univ->j8,sum_range_succ'->kN,sum_eq_zero->mc,sum_comm->jK,sum_mul_sq_le_sq_mul_sq->jW,mem_erase->jY,sum->A,sigma->u,sum_sigma->nm,sum_image->gq,sum_product->je,sum_mul_sum->mg,sum_bij->lD,sum_erase_add->m9,filter_subset->gr,range_eq_Ico->l2,prod_Ico_consecutive->jT,prod_eq_one->ml,mem_Ico->nZ,prod_filter_mul_prod_filter_not->gs,prod_le_prod'->iy,prod_const->mI,card_le_card->jM,prod_pos->fM,prod_const_one->mq,prod_div_distrib->lV,prod_one_add->lE,filter->ot,notMem_empty->l4,sum_singleton->kr,sum_nbij'->lX,sum_nbij->lP,sum_fiberwise_of_maps_to->kt,sum_union_inter->lk,mul_prod_erase->fQ,prod_univ_sum->gD,card_erase_of_mem->iB,prod_eq_zero->kY,sum_product'->mQ,prod_bij->oh,univ_eq_attach->lQ,prod_attach->nH,card_bij->mR,sum_erase_eq_sub->nx,card_sdiff_of_subset->lR,card_le_card_of_injOn->jn,card_biUnion->oX
open Set renaming Ici->oJ,InjOn->oF,indicator_apply->v,finite_range->nn,uIcc->h,indicator->fU,Ico->iR,mem_Ico->jC,indicator_of_mem->z,indicator_of_notMem->gb,indicator_nonneg->jb,Iio->mK,mem_inter_iff->mL,mem_Iio->pb,mem_Icc->pc,mem_univ->oQ,uIoc_of_le->od
open Rat renaming cast_sum->mr,cast_inv->mv,cast_natCast->ku,sub_den_dvd->nI
open Chebyshev renaming psi->g,theta->i,psi_sub_theta_eq_sum_not_prime->gh,psi_sub_theta_le->nW,pi_le_log4_mul_div->nP,theta_le_log4_mul_x->nG,theta_eq_sum_primesLE_log->l7
open Function renaming comp_apply->iU,comp_def->my,Injective->ir,uncurry->pS,onFun->oa,comp->p8
open ArithmeticFunction renaming vonMangoldt->bM,LSeriesSummable_vonMangoldt->ki,LSeries_zeta_eq_riemannZeta->kj,vonMangoldt_nonneg->r,vonMangoldt_le_log->iO,zeta_apply->nA,moebius->iF,LSeries_vonMangoldt_eq_deriv_riemannZeta_div->ja,moebius_apply_of_squarefree->hJ,LSeries_zeta_mul_Lseries_moebius->jV,coe_zeta_mul_moebius->lB,mul_apply->jF,natCoe_apply->mU,one_apply->jG,zeta->oD,moebius_eq_or->mC,zeta_apply_ne->mD,vonMangoldt_mul_zeta->lC,log->gM,coe_zeta_mul_coe_moebius->kI,log_apply->nM,vonMangoldt_sum->mh,moebius_mul_coe_zeta->lF,coe_mul_zeta_apply->lW,moebius_apply_prime->iM,moebius_apply_one->l3
open DirichletCharacter renaming card_eq_totient_of_hasEnoughRootsOfUnity->fW,LFunction->iY,mul->x,norm_le_one->nj,sum_char_inv_mul_char_eq->il,unit_norm_eq_one->l6,IsPrimitive->nl,changeLevel->a,conductor_changeLevel->gy,isPrimitive_def->gu,changeLevel_injective->lx,changeLevel_eq_one_iff->ld,changeLevel_eq_cast_of_dvd->j5,conductor_inv->jw
open Or renaming inl->gE,inr->iE
open LSeries renaming term_of_ne_zero->oA,term->P,convolution->po,convolution_def->oC
open ZMod renaming isUnit_iff_coprime->fZ,val_ne_zero->nc,card->lS,cast_natCast->mz,card_units_eq_totient->iI,natCast_zmod_val->jj,val_lt->lK,val_injective->me,val_natCast->nv,ringEquivCongr->l5,chineseRemainder->jl,natCast_eq_zero_iff->iZ
open Complex renaming exp_zero->pN,exp_add->pW,normSq->nX,ext->qb,differentiableOn_tsum_of_summable_norm->kk,borelCaratheodory_zero->nf,norm_deriv_le_of_forall_mem_sphere_norm_le->j1,norm_le_of_forall_mem_frontier_norm_le->kl,differentiableOn_dslope->mS,log->qc,continuousAt_ofReal_cpow_const->iG,one_cpow->pO,re->n,neg_im->p0,conjCLE_apply->oY,im->qe,sq_norm->la,ofReal_ofNat->o5,exp_neg->pX,exp_ne_zero->pq,exp_sub->pY,norm_ofNat->pC,integral_boundary_rect_eq_zero_of_differentiableOn->jr,normSq_eq_conj_mul_self->mY,norm_real->jJ,ofReal_sum->i3,ofReal_mul->j2,I->qg,exp->qd,normSq_eq_norm_sq->lq,norm_conj->mZ,ofReal_injective->kn,ofReal_re->oq,re_le_norm->md,exp_nat_mul->py,exp_two_pi_mul_I->os,norm_exp_I_mul_ofReal_sub_one->lU,norm_exp->nJ,ofReal_eq_zero->oO,ofReal_zero->nO,norm_of_nonneg->oP,ofReal_natCast->mi,ofReal_sub->mj,cpow_neg->pd,cpow_add->lO,normSq_sub->pG,conj_conj->oH,normSq_ofReal->ox,div_ofReal_re->oy,neg_re->pH,ofReal_log->j4,cpow_one->pe,norm_le_abs_re_add_abs_im->iT,abs_im_le_norm->j6
open NeZero renaming pos->p,ne->c,mk->pR
open Subsingleton renaming elim->gI
open DifferentiableAt renaming fun_sum->oj
open Summable renaming tsum_finsetSum->oB,of_norm->nd,of_nonneg_of_le->om
open List renaming mem_cons->ju,not_mem_nil->iQ,prod_cons->lI,length_cons->ng,nodup_nil->lJ,nodup_singleton->iH,map->o3,length->nC
open MulChar renaming mul_apply->gY,one_apply->ka,map_nonunit->lZ,star_apply'->pw,inv_apply_eq_inv'->oi,star_apply->pD,star_eq_inv->px,sum_one_eq_card_units->nE,one_apply_coe->o0
open DifferentiableOn renaming analyticOnNhd->jq
open intervalIntegral renaming integral_congr_ae->l8,integral_eq_sub_of_hasDerivAt->fK,sum_integral_adjacent_intervals_Ico->jQ,integral_of_le->gk,norm_integral_le_of_norm_le_const->gT
open ContinuousOn renaming intervalIntegrable->mT
open MeasureTheory renaming intervalIntegral_tendsto_integral_Ioi->jU,integral_tsum->nT,integral_indicator->gm,ae_of_all->oE,integrable_finsetSum->gK,integral_finsetSum->gU,setIntegral_const->iD,integral_nonneg->gV,IntegrableOn->g8,ae_restrict_mem->i2,norm_integral_le_integral_norm->ij,setIntegral_mono_on->iW,Integrable->R,integral_sub->oW,integral_const_mul->gB,integral_congr_ae->hE,integral_add->mN,integral_mul_const->mm,integral_mono->oz,IsFiniteMeasure->lj,integrable_const->jt
open Int renaming cast_mul->jR,cast_one->oK,toNat->pQ,toNat_of_nonneg->jL,cast_natCast->kF,natCast_dvd->lg,cast_add->oU
open ContinuousLinearEquiv renaming coe_coe->nB
open Continuous renaming if_le->pP,aestronglyMeasurable->mW,const_cpow->ln,comp->nL
open RCLike renaming inner_apply->ma,star_def->lb
open ENNReal renaming ofReal->nY,ofReal_mul->pA,ofReal_le_ofReal->oo,tsum_le_tsum->o6,tsum_mul_right->oL,mul_ne_top->pB,ofReal_tsum_of_nonneg->nD,ofReal_ne_top->oZ,toReal_ofReal->lu,ofReal_lt_top->jk
open ContinuousAt renaming comp->pJ
open Fintype renaming ofFinite->kB,sum_mul_sum->l0,sum_prod_type->lr,card_fin->nk,piFinset->np,mem_piFinset->nq,card->fE,card_congr->pF,card_le_of_injective->nQ,card_subtype_compl->j3,prod_prod_type->oR,prod_prod_type_right->nS,decidableForallFintype->js,equivFinOfCardEq->kp,card_piFinset->lA,card_pi->pZ,card_coe->pk
open Sigma renaming mk->kC,ext->oG
open AddChar renaming inv_apply->pK,starComp_apply->oN,map_add_eq_mul->kP,sum_mulShift->o7,mulShift_apply->kQ
open And renaming intro->X
open Subtype renaming ext->nF,val->kd
open Units renaming ext->lT,map->pT,mul_inv->ou,inv_mul->ov
open Prod renaming ext->iJ,mk->nV,fst->kD,snd->mH,eta->p6
open Fin renaming ext->p9,elim0->pV
open Ne renaming symm->nU
open Inv renaming inv->Q
open VectorFourier renaming norm_fourierIntegral_le_integral_norm->jX,fourierIntegral->jA,fourierIntegral_const_smul->ls,fourierIntegral_continuous->lv
open ContinuousLinearMap renaming mul->gJ
open Homeomorph renaming neg->p4
open Pi renaming add_apply->jS,evalRingHom->n9
open DFunLike renaming coe->qa
open Dvd renaming dvd->f
open Exists renaming intro->kS
open Measurable renaming indicator->pa,inv->p5,ite->lM
open IsEmpty renaming forall_iff->pE
open RingEquiv renaming ofBijective->o1,prodCongr->pz,refl->p7
open RingHom renaming pi->qf,comp->oT
open MulEquiv renaming piUnits->pU
open Classical renaming choose->nw,choose_spec->jm,not_forall->pI
open Metric renaming ball->S,isOpen_ball->jE,mem_ball_self->jv,ball_mem_nhds->ow,closedBall->cg,sphere->ob,mem_sphere->oc,sphere_subset_closedBall->kq
noncomputable abbrev bN {α:Type*} [Mul α] [Zero α] [Preorder α] {a b c:α} [PosMulMono α] (h:b<=c) (ha:0<=a):a*b<=a*c:=mul_le_mul_of_nonneg_left h ha
noncomputable abbrev Y {α:Type*} [Mul α] [Zero α] [Preorder α] {a b c:α} [MulPosMono α] (h:b<=c) (ha:0<=a):b*a<=c*a:=mul_le_mul_of_nonneg_right h ha
noncomputable abbrev j {bN₀:Type*} [GroupWithZero bN₀] [PartialOrder bN₀] [MulPosReflectLT bN₀] {a b c:bN₀} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
noncomputable abbrev fI:=Finset
noncomputable abbrev ce:=DirichletCharacter
noncomputable abbrev mM:=riemannZeta_ne_zero_of_one_le_re
noncomputable abbrev B:=riemannZeta
noncomputable abbrev lh:=LSeriesSummable
abbrev O:=ℝ
abbrev J:=ℂ
section
namespace OMA.aJ
open Finset Filter Real
open scoped Classical
private lemma cZ {B:ℕ} (hB:B=1\/B.Prime):(0:O)<(B:O)/\(1/2:O)<=(B.totient:O)/(B:O)/\(B.totient:O)/(B:O)<=1:=by
 rcases hB with rfl | hp
 ·norm_num
 ·have E:(2:O)<=(B:O):=by exact_mod_cast hp.two_le
  have H:(0:O)<(B:O):=by linarith
  have G:(B.totient:O)=(B:O)-1:=by
    rw[gW hp,gl hp.one_le,gz]
  refine⟨H,?_,?_⟩
  · rw[G,le_div_iff₀ H]
    linarith
  · rw[G,div_le_iff₀ H]
    linarith
private lemma cS:as (fun x:ℕ=>⌊(V (x:O))^(1/5:O)⌋₊) fJ fJ:=by
 have G:as (fun x:ℕ=>V (x:O)) fJ fJ:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have H:as (fun x:ℕ=>(V (x:O))^(1/5:O)) fJ fJ:=
  (tendsto_rpow_atTop (by norm_num:(0:O)<1/5)).comp G
 exact tendsto_nat_floor_atTop.comp H
private lemma cX (c:O) (hc:0<c): ∀ᶠ x:ℕ in fJ,
    let X:O:=x
    let L:=V X
    let U:=V L
    let y:=c*X*L*V U/U
    let r:=⌊L^(1/5:O)⌋₊
    100<=X/\1024<=L/\10<=U/\1<=V U/\X<=y/\2<=r/\(r:O)<=L^(1/5:O)/\(1/2:O)*L^(1/5:O)<=(r:O)/\2*((r:O)^2)<=√L/\
    (1/10:O)*U<=V (r:O)/\V (r:O)<=U:=by
 have hX:as (fun x:ℕ=>(x:O)) fJ fJ:=tendsto_natCast_atTop_atTop
 have hL:as (fun x:ℕ=>V (x:O)) fJ fJ:=Real.tendsto_log_atTop.comp hX
 have hU:as (fun x:ℕ=>V (V (x:O))) fJ fJ:=Real.tendsto_log_atTop.comp hL
 have dm:as (fun x:ℕ=>V (V (V (x:O)))) fJ fJ:=Real.tendsto_log_atTop.comp hU
 have c8:as (fun x:ℕ=>V (x:O)/V (V (x:O))) fJ fJ:=by
  have h1:as (fun t:O=>V t/t) fJ (nhds 0):=by
    simpa[kJ]using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2:as (fun t:O=>(V t/t)⁻¹) fJ fJ:=by
    refine Tendsto.inv_tendsto_nhdsGT_zero ?_
    rw[tendsto_nhdsWithin_iff]
    refine⟨h1,?_⟩
    filter_upwards[jN (1:O)] with t ht
    exact div_pos (ip ht) (by linarith)
  have h3:as (fun t:O=>t/V t) fJ fJ:=by
    refine h2.congr' ?_
    filter_upwards[jN (1:O)] with t ht
    simp[inv_div]
  exact h3.comp hL
 have dr:as (fun x:ℕ=>(V (x:O))^(1/5:O)) fJ fJ:=
  (tendsto_rpow_atTop (by norm_num:(0:O)<1/5)).comp hL
 filter_upwards[hX.eventually (N (100:O)),hL.eventually (N (1024:O)),hU.eventually (N (10:O)),dm.eventually (N (1:O)),c8.eventually (N (1/c)),dr.eventually (N (4:O))] with x c6 D c7 c5 dt dv
 dsimp only
 set X:O:=(x:O)
 set L:O:=V X
 set U:O:=V L
 set y:O:=c*X*L*V U/U
 set r:ℕ:=⌊L^(1/5:O)⌋₊
 have dk:0<X:=by linarith only[c6]
 have H:0<L:=by linarith only[D]
 have dx:0<U:=by linarith only[c7]
 have de:X<=y:=by
  have h1:1<=c*(L/U):=by
    have:=bN dt hc.le
    rwa[mul_one_div_cancel hc.ne']at this
  have h2:c*(L/U)*1<=c*(L/U)*V U:=
    bN c5 (by positivity)
  have h3:X*1<=X*(c*(L/U)*V U):=
    bN (by linarith only[h1,h2]) dk.le
  have ds:X*(c*(L/U)*V U)=y:=by
    dsimp only[y];ring
  linarith only[h3,ds]
 have E:(r:O)<=L^(1/5:O):=gL (by positivity)
 have dB:L^(1/5:O)-1<(r:O):=by
  have:=gd (L^(1/5:O))
  linarith
 have C:(1/2:O)*L^(1/5:O)<=(r:O):=by linarith
 have du:2<=r:=by
  have:(2:O)<=(r:O):=by linarith
  exact_mod_cast this
 have cK:2*((r:O)^2)<=√L:=by
  have dC:(r:O)^2<=(L^(1/5:O))^2:=pow_le_pow_left₀ (fF r) E 2
  have dz:(L^(1/5:O))^2=L^(2/5:O):=by
    rw[<-gv,<-hZ H.le]
    norm_num
  have dq:(2:O)<=L^(1/10:O):=by
    have dw:(2:O)^(10:ℕ)=1024:=by norm_num
    have G:((2:O)^(10:ℕ))^(1/10:O)<=L^(1/10:O):=
     iN (by positivity) (by linarith) (by norm_num)
    rw[<-gv,<-hZ (by norm_num:(0:O)<=2)]at G
    norm_num at G
    exact G
  have dA:2*L^(2/5:O)<=L^(1/10:O)*L^(2/5:O):=
    Y dq (by positivity)
  have hmul:L^(1/10:O)*L^(2/5:O)=√L:=by
    rw[<-gA H,iq]
    norm_num
  linarith
 have dn:(0:O)<(r:O):=by exact_mod_cast(by omega:0<r)
 have cp:V (r:O)<=U:=by
  have h1:V (r:O)<=V (L^(1/5:O)):=e dn E
  rw[nb H]at h1
  linarith
 have c9:(1/10:O)*U<=V (r:O):=by
  have h1:V ((1/2:O)*L^(1/5:O))<=V (r:O):=
    e (by positivity) C
  rw[kK (by norm_num) (by positivity),nb H,one_div,Real.log_inv]at h1
  have dy:V 2<1:=by
    rw[Real.log_lt_iff_lt_exp (by norm_num)]
    linarith[Real.exp_one_gt_d9]
  linarith
 exact⟨c6,D,c7,c5,de,du,E,C,cK,c9,cp⟩
private lemma d0 {ε H G E:O} (c5:0<=ε) (hε:ε<=1/4)
  (C:0<H) (D:0<=G)
  (dk:(1-ε)*G<=E) (de:E<=(1+ε)*G)
  {s:O} (cK:E/((1+ε)*H)<=s) (cp:s<=E/((1-ε)*H)):
  |s-G/H| <=4*ε*(G/H):=by
 have c6:(0:O)<1-ε:=by linarith
 have c7:(0:O)<1+ε:=by linarith
 have c9:s-G/H<=4*ε*(G/H):=by
  have h1:E/((1-ε)*H)<=((1+ε)/(1-ε))*(G/H):=by
    have heq:((1+ε)/(1-ε))*(G/H)=((1+ε)*G)/((1-ε)*H):=by
     field_simp[c6.ne',C.ne']
    rw[heq]
    exact j de (by positivity)
  have h2:(1+ε)/(1-ε)<=1+4*ε:=by
    rw[div_le_iff₀ c6]
    nlinarith only[c5,hε]
  have h3:((1+ε)/(1-ε))*(G/H)<=(1+4*ε)*(G/H):=Y h2 (div_nonneg D C.le)
  linarith only[cp,h1,h3]
 have c8:-(4*ε*(G/H))<=s-G/H:=by
  have h1:((1-ε)/(1+ε))*(G/H)<=E/((1+ε)*H):=by
    have heq:((1-ε)/(1+ε))*(G/H)=((1-ε)*G)/((1+ε)*H):=by
     field_simp[c7.ne',C.ne']
    rw[heq]
    exact j dk (by positivity)
  have h2:1-4*ε<=(1-ε)/(1+ε):=by
    rw[le_div_iff₀ c7]
    nlinarith only[c5,hε]
  have h3:(1-4*ε)*(G/H)<=((1-ε)/(1+ε))*(G/H):=Y h2 (div_nonneg D C.le)
  linarith only[cK,h1,h3]
 exact abs_le.mpr ⟨c8,c9⟩
private lemma cV {X:O} (hX:1<=X):X^(1/4:O)/(X*X^(-(1/20:O)))<=X^(-2/3:O):=by
 have H:0<X:=by linarith only[hX]
 have G:X*X^(-(1/20:O))=X^(19/20:O):=by
  calc X*X^(-(1/20:O))
     =X^(1:O)*X^(-(1/20:O)):=by rw[kJ]
    _=X^((1:O)+-(1/20:O)):=(gA H _ _).symm
    _=X^(19/20:O):=by norm_num
 have hdiv:X^(1/4:O)/X^(19/20:O)=X^(-(7/10:O)):=by
  rw[<-pl H]
  congr 1;norm_num
 rw[G,hdiv]
 exact fX hX (by norm_num)
private lemma d4 {a b c d e f g:O} (hb:b≠0) (hd:d≠0) (hf:f≠0):a*c*(e/10)*g*f/(2*d*f)=a*(c*e/(10*b))*g*b/(2*d):=by
 field_simp[hb,hd,hf]
def H1:Prop:= ∃c₁ c₂ cg:O,0<c₁/\0<c₂/\0<cg/\∀ᶠ x:ℕ in fJ,∃B:ℕ,(B=1\/B.Prime)/\(B:O)<=fB (c₁*√(V x))/\ ∃M:ℕ->O,(∀q∈fy 1 ⌊(x:O)^(1/3:O)⌋₊,fA q B->∀a:(c2 q)ˣ,
       |(((fD (x/2) x).filter (fun p:ℕ=>p.Prime/\(p:c2 q)=(a:c2 q))).card:O)-(((fD (x/2) x).filter fH).card:O)/(q.totient:O)| <=M q)/\
     (∑q∈(fy 1 ⌊(x:O)^(1/3:O)⌋₊).filter (fun q=>fA q B),M q)<=cg*(x:O)*fB (-c₂*√(V x))
def H2:Prop:= ∀ᶠ x:ℕ in fJ,
  let X:O:=x
  let r:=⌊(V X)^(1/5:O)⌋₊
  let P:=(fD (x/2) x).filter fH
  (∃bM:fI ℕ,bM.card=r/\(∀h∈bM,h.Prime/\r<h/\h<=2*r^2))/\(1/10:O)*X/V X<=(P.card:O)/\(P.card:O)<=4*X/V X
def H3:Prop:= ∃d₁ d₂:O,0<d₁/\d₁<=d₂/\∀ᶠ r:ℕ in fJ,∃g:O->O,Measurable g/\(∀u,0<=g u/\g u<=1)/\AntitoneOn g (oJ 0)/\(∀u,u<0\/(r:O)^(1/4:O)<=u->g u=0)/\
    let γ:=∫u:O,(g u)^2
    let α:=∫u:O,g u
    (32*V r)⁻¹<=γ/\(∫u:O,u*(g u)^2)<=(1/4)*γ/\(∫u:O,u^2*(g u)^2)<=(r:O)^(1/2:O)*γ/\d₁*V r*γ<=α^2/\α^2<=d₂*V r*γ
def H4:Prop:= ∀c c₁ c₂ cg d₁:O,0<c->0<c₁->0<c₂->0<cg->0<d₁-> ∀ᶠ x:ℕ in fJ,
    let X:O:=x
    let L:=V X
    let U:=V L
    let y:=c*X*L*V U/U
    let r:=⌊L^(1/5:O)⌋₊
    let P:=(fD (x/2) x).filter fH
    let cc:=(fD x ⌊y⌋₊).filter fH
    let T:=fy (-(⌊y⌋₊:ℤ)) (⌊y⌋₊:ℤ)
    (1/10:O)*X/L<=(P.card:O)->
    ∀(B:ℕ) (M:ℕ->O) (bM:fI ℕ) (g:O->O),(B=1\/B.Prime)->(B:O)<=fB (c₁*√L)->(∀q∈fy 1 ⌊X^(1/3:O)⌋₊,fA q B->∀a:(c2 q)ˣ,
       |(((fD (x/2) x).filter (fun p:ℕ=>p.Prime/\(p:c2 q)=(a:c2 q))).card:O)-(P.card:O)/(q.totient:O)| <=M q)->
     (∑q∈(fy 1 ⌊X^(1/3:O)⌋₊).filter (fun q=>fA q B),M q)<=cg*X*fB (-c₂*√L)->bM.card=r->(∀h∈bM,h.Prime/\r<h/\h<=2*r^2)->Measurable g->(∀u,0<=g u/\g u<=1)->AntitoneOn g (oJ 0)->(∀u,u<0\/(r:O)^(1/4:O)<=u->g u=0)->
     let γ:=∫u:O,(g u)^2
     let α:=∫u:O,g u
     (32*V r)⁻¹<=γ->(∫u:O,u*(g u)^2)<=(1/4)*γ->(∫u:O,u^2*(g u)^2)<=(r:O)^(1/2:O)*γ->d₁*V r*γ<=α^2->
     ∃(w:ℕ->ℤ->O) (A:O),X^(-(1/20:O))<=A/\(∀p∈P,(∀n,0<=w p n)/\(∀n,n∉T->w p n=0)/\(∀n,w p n<=X^(1/4:O))/\
         |(∑n∈T,w p n)-2*y*A| <=(1/U^4)*(2*y*A))/\
       (∀q∈cc,let H:=(B.totient:O)/(B:O)*(P.card:O)*(L/10)*(α^2/γ)*A
         |(∑p∈P,∑h∈bM,w p ((q:ℤ)-(h:ℤ)*p))-H| <=(1/U^4)*H)
theorem main:H1->H2->H3->H4->OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1.H1:=by
 intro h1 h2 h3 h4
 obtain⟨c₁,c₂,cg,en,eo,hC,eE⟩:=h1
 obtain⟨d₁,d₂,c7,ds,hW⟩:=h3
 refine⟨d₁/2000,d₂,by positivity,by linarith,?_⟩
 intro c hc
 have eB:=cS.eventually hW
 have e9:=h4 c c₁ c₂ cg d₁ hc en eo hC c7
 filter_upwards[eE,h2,eB,e9,cX c hc] with x eD eF eG dZ ed
 obtain⟨dG,e5,c8,eJ,dw,eL,er,eH,dS,dt,dR⟩:=ed
 let X:O:=x
 let L:O:=V X
 let U:O:=V L
 let y:O:=c*X*L*V U/U
 let r:ℕ:=⌊L^(1/5:O)⌋₊
 let P:fI ℕ:=(fD (x/2) x).filter fH
 let cc:fI ℕ:=(fD x ⌊y⌋₊).filter fH
 let T:fI ℤ:=fy (-(⌊y⌋₊:ℤ)) (⌊y⌋₊:ℤ)
 have de:0<X:=by linarith only[dG]
 have dD:0<L:=by linarith only[e5]
 have dF:0<U:=by linarith only[c8]
 have dH:0<y:=by linarith only[de,dw]
 obtain⟨B,du,dU,M,ej,e6⟩:=eD
 obtain⟨⟨bM,dx,dy⟩,dE,ek⟩:=eF
 obtain⟨g,dW,ep,dV,dX,dB,eg,eh,dA,ee⟩:=eG
 let γ:O:=∫u:O,(g u)^2
 let α:O:=∫u:O,g u
 have eI:0<V (r:O):=by linarith only[c8,dt]
 have c5:0<γ:=lt_of_lt_of_le (by positivity) dB
 have dM:d₁*V (r:O)<=α^2/γ:=(le_div_iff₀ c5).mpr dA
 have dL:α^2/γ<=d₂*V (r:O):=(div_le_iff₀ c5).mpr ee
 obtain⟨w,A,dC,c9,eC⟩:=dZ dE B M bM g du dU ej e6 dx dy
    dW ep dV dX dB eg eh dA
 obtain⟨eK,cK,e3⟩:=cZ du
 have e4:0<A:=lt_of_lt_of_le (hH de _) dC
 let H:O:=2*y*A
 let G:O:=(B.totient:O)/(B:O)*(P.card:O)*(L/10)*(α^2/γ)*A
 let u:O:=(B.totient:O)/(B:O)*((P.card:O)*L/(10*X))*(α^2/γ)
 let μ:ℕ->ℤ->O:=fun p n=>w p n/(∑m∈T,w p m)
 have C:0<H:=by dsimp only[H];positivity
 have dr:0<=G:=by
  dsimp only[G]
  have h1:0<=(B.totient:O)/(B:O):=by linarith only[cK]
  have h2:0<=α^2/γ:=div_nonneg (sq_nonneg α) c5.le
  positivity
 have ef:(0:O)<=1/U^4:=by positivity
 have c6:(1/U^4:O)<=1/4:=by
  have dm:(10:O)^4<=U^4:=pow_le_pow_left₀ (by norm_num) c8 4
  rw[div_le_div_iff₀ (by positivity) (by norm_num:(0:O)<4)]
  linarith only[dm]
 have dT:4*(1/U^4:O)<=1/U^3:=by
  have dz:0<U^3:=pow_pos dF 3
  have dm:4*U^3<=U^4:=by
    have:U^4=U*U^3:=by ring
    nlinarith only[c8,dz,this]
  rw[show 4*(1/U^4:O)=4/U^4 by ring,
    div_le_div_iff₀ (by positivity) dz]
  linarith only[dm]
 have eA:bM.Nonempty:=Finset.card_pos.mp (by omega)
 have dK:(bM.card:O)<=L^(1/5:O):=by
  rw[dx];exact er
 have ei:∀h∈bM,(h:O)<=√L:=fun h hh=>by
  have hle:(h:O)<=2*(r:O)^2:=by exact_mod_cast(dy h hh).2.2
  exact hle.trans dS
 have e8:(1/100:O)<=(P.card:O)*L/(10*X):=by
  rw[le_div_iff₀ (by positivity)]
  have h1:(1/10:O)*X<=(P.card:O)*L:=(div_le_iff₀ dD).mp dE
  linarith only[h1]
 have e7:(P.card:O)*L/(10*X)<=2/5:=by
  rw[div_le_iff₀ (by positivity)]
  have h1:(P.card:O)*L<=4*X:=(le_div_iff₀ dD).mp ek
  linarith only[h1]
 have ey:d₁/2000*U<=u:=by
  have h1:(1/2:O)*(1/100:O)<=(B.totient:O)/(B:O)*((P.card:O)*L/(10*X)):=
    mul_le_mul cK e8 (by norm_num) (by linarith only[cK])
  have h2:d₁*((1/10:O)*U)<=α^2/γ:=(bN dt c7.le).trans dM
  have h3:(1/2:O)*(1/100:O)*(d₁*((1/10:O)*U))<=u:=
    mul_le_mul h1 h2 (by positivity) (by linarith only[h1])
  linarith only[h3]
 have ew:u<=d₂*U:=by
  have h1:(B.totient:O)/(B:O)*((P.card:O)*L/(10*X))<=1*(2/5:O):=
    mul_le_mul e3 e7 (by positivity) (by norm_num)
  have h2:α^2/γ<=d₂*U:=
    dL.trans (bN dR (by linarith only[c7,ds]))
  have h3:u<=(1*(2/5:O))*(d₂*U):=
    mul_le_mul h1 h2 (div_nonneg (sq_nonneg α) c5.le) (by norm_num)
  have h4:0<=d₂*U:=mul_nonneg (by linarith only[c7,ds]) dF.le
  linarith only[h3,h4]
 have D:∀p∈P,
    (1-1/U^4)*H<=(∑m∈T,w p m)/\(∑m∈T,w p m)<=(1+1/U^4)*H:=by
  intro p hp
  have dk:=(c9 p hp).2.2.2
  rw[abs_le]at dk
  constructor<;>linarith only[dk.1,dk.2]
 have dv:∀p∈P,0<∑m∈T,w p m:=by
  intro p hp
  have dn:=(D p hp).1
  have h1:(1/2:O)*H<=(1-1/U^4)*H:=
    Y (by linarith only[c6]) C.le
  linarith only[dn,h1,C]
 have dN:∀p∈P,(∀n:ℤ,0<=μ p n)/\(∀n:ℤ,n∉T->μ p n=0)/\
    (∑n∈T,μ p n)=1/\(∀n:ℤ,μ p n<=X^(-2/3:O)):=by
  intro p hp
  obtain⟨ez,dY,ec,_⟩:=c9 p hp
  have dJ:=dv p hp
  refine⟨fun n=>div_nonneg (ez n) dJ.le,
    fun n hn=>by dsimp only[μ];rw[dY n hn,zero_div],?_,?_⟩
  · dsimp only[μ]
    rw[<-gQ,div_self dJ.ne']
  · intro n
    dsimp only[μ]
    have el:X*X^(-(1/20:O))<=∑m∈T,w p m:=by
     have h1:y*A<=∑m∈T,w p m:=by
       have dn:=(D p hp).1
       have h2:(1/2:O)*H=y*A:=by dsimp only[H];ring
       have h3:(1/2:O)*H<=(1-1/U^4)*H:=
         Y (by linarith only[c6]) C.le
       linarith only[dn,h2,h3]
     have h2:X*X^(-(1/20:O))<=y*A:=
       mul_le_mul dw dC (by positivity) dH.le
     exact h2.trans h1
    have eu:w p n/(∑m∈T,w p m)<=X^(1/4:O)/(X*X^(-(1/20:O))):=
     div_le_div₀ (by positivity) (ec n) (by positivity) el
    exact eu.trans (cV (by linarith only[dG]))
 have dq:G/H=u*X/(2*y):=d4 de.ne' dH.ne' e4.ne'
 have ea:∀q∈cc,
    |(∑p∈P,∑h∈bM,μ p ((q:ℤ)-(h:ℤ)*p))-u*X/(2*y)| <=(1/U^3)*(u*X/(2*y)):=by
  intro q hq
  set E:O:=∑p∈P,∑h∈bM,w p ((q:ℤ)-(h:ℤ)*p)
  have cp:|E-G| <=(1/U^4)*G:=eC q hq
  rw[abs_le]at cp
  have dP:(1-1/U^4)*G<=E:=by linarith only[cp.1]
  have dO:E<=(1+1/U^4)*G:=by linarith only[cp.2]
  have et:E/((1+1/U^4)*H)<=∑p∈P,∑h∈bM,μ p ((q:ℤ)-(h:ℤ)*p):=by
    dsimp only[E,μ]
    rw[gQ]
    apply fC
    intro p hp
    rw[gQ]
    apply fC
    intro h _
    exact div_le_div_of_nonneg_left ((c9 p hp).1 _) (dv p hp) (D p hp).2
  have es:∑p∈P,∑h∈bM,μ p ((q:ℤ)-(h:ℤ)*p)<=E/((1-1/U^4)*H):=by
    dsimp only[E,μ]
    rw[gQ]
    apply fC
    intro p hp
    rw[gQ]
    apply fC
    intro h _
    have dQ:0<(1-1/U^4)*H:=mul_pos (by linarith only[c6]) C
    exact div_le_div_of_nonneg_left ((c9 p hp).1 _) dQ (D p hp).1
  have dI:=d0 ef c6 C dr dP dO et es
  rw[dq]at dI
  have eb:0<=u*X/(2*y):=by
    rw[<-dq];exact div_nonneg dr C.le
  exact dI.trans (Y dT eb)
 exact⟨bM,μ,u,eA,dK,ei,ey,ew,dN,ea⟩
end OMA.aJ
end
section
namespace OMA.aR
open Finset Filter Real ArithmeticFunction
open scoped Classical
private lemma cO (a b c q r:O)
  (ha:0<=a) (hr:0<r) (H:r<=q):
  (a+b*q+c*q^2)/q<=a/r+b+c*q:=by
 have hq:0<q:=hr.trans_le H
 have hId:(a+b*q+c*q^2)/q=a/q+b+c*q:=by
  field_simp[hq.ne']
 have G:a/q<=a/r:=div_le_div_of_nonneg_left ha hr H
 rw[hId]
 linarith
private lemma cx (a b c k:O) (hc:0<=c) (hk:0<k):(a+b*k+c*k^2)/(k*(k+1))<=a/(k*(k+1))+b/(k+1)+c:=by
 have H:0<k+1:=by linarith
 have hId:(a+b*k+c*k^2)/(k*(k+1))=
    a/(k*(k+1))+b/(k+1)+c-c/(k+1):=by
  field_simp[hk.ne',H.ne']
  ring
 have G:0<=c/(k+1):=div_nonneg hc H.le
 rw[hId]
 linarith
private lemma bz (a x:O)
  (hx:x≠0) (H:x+1≠0):
  a*(1/x-1/(x+1))=a/(x*(x+1)):=by
 field_simp[hx,H]
 ring
private lemma cN {R Q:ℕ} (hR:1<=R) (H:R<=Q): ∑k∈K R Q,(1/((k:O)*((k:O)+1)))=1/(R:O)-1/(Q:O):=by
 induction Q,H using jo with
 | base=>simp
 | succ Q H ih=>
  have hQ:0<Q:=fP fS (hR.trans H)
  have E:(0:O)<(Q:O):=Nat.cast_pos.mpr hQ
  have G:1/(Q:O)-1/((Q:O)+1)=1/((Q:O)*((Q:O)+1)):=by
    simpa only[one_mul]using bz 1 (Q:O)
     (by positivity) (by positivity)
  rw[iw H,ih,<-G]
  simp only[gX,gz]
  ring
private lemma cM {R Q:ℕ} (hR:1<=R): ∑k∈K R Q,(1/((k:O)+1))<=1+V (Q:O):=by
 have hSub:K R Q⊆fy 1 Q:=by
  intro k hk
  exact Finset.mem_Icc.mpr ⟨hR.trans (Finset.mem_Ico.mp hk).1,(Finset.mem_Ico.mp hk).2.le⟩
 calc∑k∈K R Q,(1/((k:O)+1))
    <=∑k∈K R Q,(1/(k:O)):=by
      apply fC
      intro k hk
      have H:(0:O)<(k:O):=by
        exact_mod_cast(fP fS (hR.trans (Finset.mem_Ico.mp hk).1))
      exact one_div_le_one_div_of_le H (by linarith)
  _<=∑k∈fy 1 Q,(1/(k:O)):=l hSub (fun _ _ _=>by positivity)
  _=(harmonic Q:O):=by
     rw[harmonic_eq_sum_Icc,mr]
     simp only[mv,ku,one_div]
  _<=1+V (Q:O):=harmonic_le_one_add_log Q
private lemma bG (co g:ℕ->O) {R Q:ℕ} (H:R<=Q): ∑n∈fD R Q,co n*g n=(∑n∈fy 1 Q,co n)*g Q-(∑n∈fy 1 R,co n)*g R+ ∑k∈K R Q,(∑n∈fy 1 k,co n)*(g k-g (k+1)):=by
 induction Q,H using jo with
 | base=>simp
 | succ Q H ih=>
  rw[Finset.sum_Ioc_succ_top H,iw H,gO (jO Q),ih]
  ring
private lemma bU
  (co:ℕ->O) (L a b c:O) (hL:0<=L)
  (ha:0<=a) (hb:0<=b) (hc:0<=c) (hF:∀n,0<=co n)
  {R Q:ℕ} (hR:1<=R) (H:R<=Q)
  (G:∀k:ℕ,1<=k->k<=Q-> ∑n∈fy 1 k,co n<=L*(a+b*(k:O)+c*(k:O)^2)):
  ∑n∈fD R Q,co n/(n:O)<=L*(2*a/(R:O)+b*(2+V (Q:O))+2*c*(Q:O)):=by
 have c5:(0:O)<(R:O):=by exact_mod_cast(by omega:0<R)
 have D:(R:O)<=(Q:O):=by exact_mod_cast H
 have c7:∑n∈fD R Q,co n/(n:O)=(∑n∈fy 1 Q,co n)/(Q:O)-(∑n∈fy 1 R,co n)/(R:O)+
    ∑k∈K R Q,(∑n∈fy 1 k,co n)/((k:O)*((k:O)+1)):=by
  have h0:=bG co (fun n=>1/(n:O)) H
  simp only[mul_one_div]at h0
  rw[h0]
  congr 1
  apply U rfl
  intro k hk
  have C:(0:O)<(k:O):=by
    exact_mod_cast(fP fS (hR.trans (Finset.mem_Ico.mp hk).1))
  simp only[gX,gz]
  exact bz (∑n∈fy 1 k,co n) (k:O)
    (by positivity) (by positivity)
 have cK:(∑n∈fy 1 Q,co n)/(Q:O)<=
    L*(a/(R:O)+b+c*(Q:O)):=by
  have h1:=G Q (hR.trans H) (le_refl Q)
  have h2:(∑n∈fy 1 Q,co n)/(Q:O)<=
     L*((a+b*(Q:O)+c*(Q:O)^2)/(Q:O)):=by
    rw[<-mul_div_assoc]
    exact j h1 (fF Q)
  exact h2.trans (bN
    (cO a b c (Q:O) (R:O) ha c5 D) hL)
 have dk:∑k∈K R Q,(∑n∈fy 1 k,co n)/((k:O)*((k:O)+1))<=
    L*(a/(R:O)+b*(1+V (Q:O))+c*(Q:O)):=by
  have E:∑k∈K R Q,(∑n∈fy 1 k,co n)/((k:O)*((k:O)+1))<=
     ∑k∈K R Q,L*((a+b*(k:O)+c*(k:O)^2)/((k:O)*((k:O)+1))):=by
    apply fC
    intro k hk
    rw[<-mul_div_assoc]
    exact j
     (G k (hR.trans (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le)
     (by positivity)
  have c6:∑k∈K R Q,(a+b*(k:O)+c*(k:O)^2)/((k:O)*((k:O)+1))<=
     a/(R:O)+b*(1+V (Q:O))+c*(Q:O):=by
    have cp:∑k∈K R Q,(a+b*(k:O)+c*(k:O)^2)/((k:O)*((k:O)+1))<=
       ∑k∈K R Q,(a/((k:O)*((k:O)+1))+b/((k:O)+1)+c):=by
     apply fC
     intro k hk
     have C:(0:O)<(k:O):=by
       exact_mod_cast(fP fS (hR.trans (Finset.mem_Ico.mp hk).1))
     exact cx a b c (k:O) hc C
    have c9:∑k∈K R Q,(1/((k:O)*((k:O)+1)))<=1/(R:O):=by
     rw[cN hR H]
     have:(0:O)<=1/(Q:O):=by positivity
     linarith
    have c8:((K R Q).card:O)<=(Q:O):=by
     rw[Nat.card_Ico];exact_mod_cast kh Q R
    calc _<=∑k∈K R Q,(a/((k:O)*((k:O)+1))+b/((k:O)+1)+c):=cp
     _=a*(∑k∈K R Q,1/((k:O)*((k:O)+1)))+b*(∑k∈K R Q,1/((k:O)+1))+((K R Q).card:O)*c:=by
         simp only[gp,fL,nsmul_eq_mul,fR,mul_one_div]
     _<=a*(1/(R:O))+b*(1+V (Q:O))+(Q:O)*c:=add_le_add (add_le_add (bN c9 ha)
           (bN (cM hR) hb))
           (Y c8 hc)
     _=a/(R:O)+b*(1+V (Q:O))+c*(Q:O):=by ring
  rw[<-fR]at E
  exact E.trans (bN c6 hL)
 have de:0<=(∑n∈fy 1 R,co n)/(R:O):=
  div_nonneg (m fun n _=>hF n) (fF R)
 have dm:L*(a/(R:O)+b+c*(Q:O))+L*(a/(R:O)+b*(1+V (Q:O))+c*(Q:O))=
    L*(2*a/(R:O)+b*(2+V (Q:O))+2*c*(Q:O)):=by ring
 rw[c7]
 linarith
private lemma cQ {N:ℕ} (hN:2<=N): ∑k∈K 2 N,(1/V (k:O)-1/V ((k:O)+1))=1/V 2-1/V (N:O):=by
 induction N,hN using jo with
 | base=>simp
 | succ N hN ih=>
  rw[iw hN,ih]
  simp only[gX,gz]
  ring
private lemma bt {x:ℕ} (hx:2<=x) (f:ℕ->O) (M:O)
  (hf:∀n≤x,|f n| <=1)
  (hM:∀t≤x,|∑n∈fy 1 t,f n*(Λ n:O)| <=M):
  |∑p∈w x,f p| <=(M+(g x-i x))/V 2:=by
 let co:ℕ->O:=fun n=>if n.Prime then f n*(Λ n:O)else 0
 have c9:co 1=0:=by simp[co]
 have E:∀k:ℕ,1<=k->k<=x->
    |∑n∈fy 1 k,co n| <=M+(g x-i x):=by
  intro k _ hk
  let S:=(fy 1 k).filter (fun n=>¬n.Prime)
  let bN:ℕ->O:=fun n=>f n*(Λ n:O)
  have C:(∑n∈fy 1 k,co n)=(∑n∈fy 1 k,bN n)-∑n∈S,bN n:=by
    rw[eq_sub_iff_add_eq,<-gj (s:=fy 1 k) fH bN]
    exact fY _ _ _
  have cp:|∑n∈S,bN n| <=g x-i x:=by
    calc|∑n∈S,bN n| <=∑n∈S,|bN n| :=ia _ _
     _<=∑n∈S,(Λ n:O):=by
         apply fC
         intro n hn
         dsimp only[bN]
         rw[abs_mul,abs_of_nonneg r]
         exact mul_le_of_le_one_left r
           (hf n ((Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2.trans hk))
     _<=g x-i x:=by
         rw[gh,gH]
         apply l _ (fun _ _ _=>r)
         intro n hn
         obtain⟨h1,h2⟩:=Finset.mem_filter.mp hn
         obtain⟨dn,dk⟩:=Finset.mem_Icc.mp h1
         exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,dk.trans hk⟩,h2⟩
  rw[C]
  exact(abs_sub _ _).trans (add_le_add (hM k hk) cp)
 have D:∑n∈fy 2 x,co n/V (n:O)=(∑n∈fy 1 x,co n)/V (x:O)+
    ∑k∈K 2 x,(∑n∈fy 1 k,co n)*(1/V (k:O)-1/V ((k:O)+1)):=by
  have h0:=bG co (fun n=>1/V (n:O)) hx
  have c5:∑n∈fy 1 2,co n=co 2:=by
    norm_num[gO,c9]
  have c8:fy 2 x=insert 2 (fD 2 x):=(Finset.Ioc_insert_left hx).symm
  calc∑n∈fy 2 x,co n/V (n:O)
     =co 2/V (2:O)+∑n∈fD 2 x,co n*(1/V (n:O)):=by
       rw[c8,gn (by simp)]
       congr 1
       apply U rfl
       intro n _;ring
    _=co 2/V (2:O)+((∑n∈fy 1 x,co n)*(1/V (x:O))-(∑n∈fy 1 2,co n)*(1/V (2:O))+ ∑k∈K 2 x,(∑n∈fy 1 k,co n)*(1/V (k:O)-1/V ((k:O)+1))):=by
       congr 1;simpa only[gX,gz,jZ]using h0
    _=_:=by rw[c5];ring
 have c6:∑k∈K 2 x,(1/V (k:O)-1/V ((k:O)+1))=1/V 2-1/V (x:O):=cQ hx
 have cK:∑n∈fy 2 x,co n/V (n:O)=∑p∈w x,f p:=by
  rw[Nat.primesLE_eq_filter_Icc_two,gj]
  apply U rfl
  intro n _
  by_cases hn:n.Prime
  · have hl:0<V (n:O):=ip (by exact_mod_cast hn.one_lt)
    simp[co,hn,vonMangoldt_apply_prime hn,hl.ne']
  · simp[co,hn]
 rw[<-cK,D]
 set ci:O:=M+(g x-i x)
 have G:0<V (x:O):=ip (by exact_mod_cast(by omega:1<x))
 calc|(∑n∈fy 1 x,co n)/V (x:O)+
     ∑k∈K 2 x,(∑n∈fy 1 k,co n)*(1/V (k:O)-1/V ((k:O)+1))|
    <=|(∑n∈fy 1 x,co n)/V (x:O)| +
     |∑k∈K 2 x,(∑n∈fy 1 k,co n)*(1/V (k:O)-1/V ((k:O)+1))| :=abs_add_le _ _
  _<=ci/V (x:O)+ ∑k∈K 2 x,ci*(1/V (k:O)-1/V ((k:O)+1)):=by
     apply add_le_add
     · rw[abs_div,abs_of_pos G]
       exact j (E x (by omega) (le_refl x)) G.le
     · refine(ia _ _).trans (fC fun k hk=> ?_)
       obtain⟨dm,de⟩:=Finset.mem_Ico.mp hk
       have c7:0<V (k:O):=ip (by exact_mod_cast(by omega:1<k))
       have H:0<=1/V (k:O)-1/V ((k:O)+1):=
         sub_nonneg.mpr (one_div_le_one_div_of_le c7
           (e (by positivity) (by linarith)))
       rw[abs_mul,abs_of_nonneg H]
       exact Y (E k (by omega) de.le) H
  _=ci/V 2:=by
     rw[<-fR,c6]
     ring
private lemma cY {a b:ℕ} (hab:a<=b):g a-i a<=g b-i b:=by
 rw[gh,gh,gH,gH]
 apply l _ (fun _ _ _=>r)
 intro n hn
 obtain⟨h1,h2⟩:=Finset.mem_filter.mp hn
 obtain⟨h0,ha⟩:=Finset.mem_Ioc.mp h1
 exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h0,ha.trans hab⟩,h2⟩
private lemma bF (k:ℕ) {a:O} (ha:0<a) (K:O): ∀ᶠ x:ℕ in fJ,K*(V (x:O))^k<=fB (a*√(V (x:O))):=by
 have hu:as (fun x:ℕ=>√(V (x:O))) fJ fJ:=Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
 have h1:as (fun u:O=>(a*u)^(2*k)*fB (-(a*u))) fJ (nhds 0):=
  (ic (2*k)).comp
    (tendsto_id.const_mul_atTop ha)
 have h2:as (fun u:O=>(|K| /a^(2*k))*((a*u)^(2*k)*fB (-(a*u))))
    fJ (nhds 0):=by
  simpa using h1.const_mul (|K| /a^(2*k))
 filter_upwards[hu.eventually (h2.eventually (eventually_le_nhds (by norm_num:(0:O)<1))),(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (N (1:O))]
  with x H E
 dsimp only[iU]at E
 set L:O:=V (x:O)
 set u:O:=√L
 have G:0<=L:=by linarith only[E]
 have D:u^(2*k)=L^k:=by
  rw[pow_mul,i0 G]
 have C:(|K| /a^(2*k))*((a*u)^(2*k)*fB (-(a*u)))=
    |K| *L^k/fB (a*u):=by
  rw[mul_pow,<-D,kL]
  field_simp[(pow_pos ha (2*k)).ne',(i1 (a*u)).ne']
 rw[C]at H
 have h3:|K| *L^k<=fB (a*u):=by
  have:=(div_le_iff₀ (i1 (a*u))).mp H
  linarith only[this]
 have h4:K*L^k<=|K| *L^k:=Y (le_abs_self K) (pow_nonneg G k)
 exact h4.trans h3
private lemma cH {a:O} (ha:0<a) (K:O): ∀ᶠ x:ℕ in fJ,K*(V (x:O))^6*(x:O)^(5/6:O)<=(x:O)*fB (-a*√(V (x:O))):=by
 have h1:∀ᶠ x:ℕ in fJ,K*(V (x:O))^6<=fB (a*√(V (x:O))):=bF 6 ha K
 have hL:as (fun x:ℕ=>V (x:O)) fJ fJ:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have c7:as (fun x:ℕ=>√(V (x:O))) fJ fJ:=Real.tendsto_sqrt_atTop.comp hL
 filter_upwards[h1,hL.eventually (N (1:O)),c7.eventually (N (12*a)),tendsto_natCast_atTop_atTop.eventually (N (2:O))]
  with x c6 de dk dm
 set X:O:=(x:O)
 set L:O:=V X
 have H:0<X:=by linarith only[dm]
 have c5:0<L:=by linarith only[de]
 have G:2*a*√L<=(1/6:O)*L:=by
  have cp:√L*√L=L:=jx c5.le
  nlinarith only[dk,cp,ha]
 have c8:fB (2*a*√L)<=X^(1/6:O):=by
  have h3:fB (2*a*√L)<=fB ((1/6:O)*L):=Real.exp_le_exp.mpr G
  have h4:fB ((1/6:O)*L)=X^(1/6:O):=by
    rw[i9 H,mul_comm]
  rwa[h4]at h3
 have cK:X^(5/6:O)*X^(1/6:O)=X:=by
  rw[<-gA H];norm_num
 have E:K*L^6*X^(5/6:O)<=fB (a*√L)*X^(5/6:O):=
  Y c6 (by positivity)
 have C:fB (a*√L)*fB (a*√L)=fB (2*a*√L):=by
  rw[<-jP];congr 1;ring
 have D:fB (a*√L)*X^(5/6:O)<=X*fB (-a*√L):=by
  have c9:=i1 (a*√L)
  rw[neg_mul,kL,<-div_eq_mul_inv,le_div_iff₀ c9]
  calc fB (a*√L)*X^(5/6:O)*fB (a*√L)
     =X^(5/6:O)*fB (2*a*√L):=by rw[<-C];ring
    _<=X^(5/6:O)*X^(1/6:O):=bN c8 (by positivity)
    _=X:=cK
 exact E.trans D
def H1:Prop:= ∃c₁ c₂ cg:O,0<c₁/\c₁<c₂/\0<cg/\∀ᶠ x:ℕ in fJ,∃B:ℕ,(B=1\/B.Prime)/\(B:O)<=fB (c₁*√(V x))/\ ∀d:ℕ,1<=d->(d:O)<=fB (c₁*√(V x))->fA d B-> ∀χ:ce J d,χ.IsPrimitive->χ≠1->∀y≤x,‖∑n∈fy 1 y,(bM n:J)*χ (n:c2 d)‖ <=cg*(x:O)*fB (-c₂*√(V x))
def H2:Prop:=
 let P (x d:ℕ):=(∑χ∈((Finset.univ.filter
  (fun χ:ce J d=>χ.IsPrimitive)).erase 1),
    (o (x+1)).sup' (by simp) (fun y=>‖∑n∈fy 1 y,(bM n:J)*χ (n:c2 d)‖))/(d.totient:O)
 ∃cg>(0:O),∀x k:ℕ,2<=x->1<=k-> ∑d∈fy 1 k,(d:O)*P x d<=(cg*V ((x:O)*k)^3)*(x+(x:O)^(5/6:O)*k+(x:O)^(1/2:O)*(k:O)^2)
def H3:Prop:=
 let P (x d:ℕ):=(∑χ∈((Finset.univ.filter
  (fun χ:ce J d=>χ.IsPrimitive)).erase 1),
    (o (x+1)).sup' (by simp) (fun y=>‖∑n∈fy 1 y,(bM n:J)*χ (n:c2 d)‖))/(d.totient:O)
 ∀x Q B:ℕ,2<x->∃M:ℕ->O,(∀q∈fy 1 Q,∀a:(c2 q)ˣ,∀t≤x,
    |∑n∈fy 1 t,((if(n:c2 q)=(a:c2 q)then(1:O)else 0)
     -1/(q.totient:O))*(bM n:O)| <=M q)/\
  ∑q∈(fy 1 Q).filter (fun q=>fA q B),M q<=
    (1+V Q)^2*(∑d∈(fy 1 Q).filter (fun d=>fA d B),P x d)+(Q:O)*V Q*V x/V 2
theorem main:H1->H2->H3->OMA.aJ.H1:=by
 intro fa es eA
 obtain⟨c₁,c₂,H,dq,fm,fq,ek⟩:=fa
 obtain⟨cc,hV,dZ⟩:=es
 set δ:O:=min (c₂-c₁) c₁ with fo
 have fp:0<δ:=lt_min (by linarith) dq
 have eh:δ<=c₂-c₁:=min_le_left _ _
 have ei:δ<=c₁:=min_le_right _ _
 set G:O:=δ/4 with fl
 have dz:0<G:=by positivity
 refine⟨c₁,G,1,dq,dz,one_pos,?_⟩
 have hL:as (fun x:ℕ=>V (x:O)) fJ fJ:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have eg:as (fun x:ℕ=>fB (c₁*√(V (x:O)))) fJ fJ:=Real.tendsto_exp_atTop.comp ((Real.tendsto_sqrt_atTop.comp hL).const_mul_atTop dq)
 let f8:O:=(2/V 2)*4*(H+32*cc)*4
 let dv:O:=(2/V 2)*(4*(8*cc*4)+1/V 2+2)*4
 filter_upwards[ek,N 100,hL.eventually (N (4:O)),eg.eventually (N (4:O)),bF 5 (a:=3*δ/4) (by positivity) f8,cH (a:=G) dz dv]
  with x f7 fu C dH eC eD
 obtain⟨B,e4,e3,eJ⟩:=f7
 set X:O:=(x:O)
 set L:O:=V X
 set Q:ℕ:=⌊X^(1/3:O)⌋₊
 set R:ℕ:=⌊fB (c₁*√L)⌋₊
 have D:0<X:=Nat.cast_pos.mpr (by omega)
 have c7:(1:O)<=X:=by dsimp only[X];exact_mod_cast(by omega:1<=x)
 have dn:0<L:=by linarith only[C]
 have dA:0<V 2:=ip (by norm_num)
 let P (d:ℕ):O:=(∑χ∈((Finset.univ.filter
  (fun χ:ce J d=>χ.IsPrimitive)).erase 1),
    (o (x+1)).sup' (by simp) (fun y=>‖∑n∈fy 1 y,(Λ n:J)*χ (n:c2 d)‖))/(d.totient:O)
 have cp:∀d:ℕ,0<=P d:=fun d=>by
  dsimp only[P]
  apply div_nonneg _ (fF _)
  apply m
  intro χ _
  exact(norm_nonneg _).trans (j0 (fun y=>‖∑n∈fy 1 y,
    (Λ n:J)*χ (n:c2 d)‖) (by simp:0∈o (x+1)))
 have dG:(R:O)<=fB (c₁*√L):=gL (i1 _).le
 have dy:fB (c₁*√L)/2<=(R:O):=by
  have fk:=gd (fB (c₁*√L))
  linarith only[fk,dH]
 have dK:1<=R:=by
  have:(1:O)<=(R:O):=by linarith only[dy,dH]
  exact_mod_cast this
 have cK:(Q:O)<=X^(1/3:O):=gL (by positivity)
 have ea:(Q:O)<=X:=cK.trans (by
  simpa using fX c7 (by norm_num:(1/3:O)<=1))
 have c9:V (Q:O)<=L:=by
  by_cases c6:Q=0
  · simp[c6,dn.le]
  · exact e (by exact_mod_cast gR c6) ea
 have dN:(1+V (Q:O))^2<=4*L^2:=by
  have h1:0<=V (Q:O):=by
    by_cases c6:Q=0
    ·simp[c6]
    ·exact b (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr c6)
  have h2:1+V (Q:O)<=2*L:=by linarith only[c9,C]
  have h3:0<=1+V (Q:O):=by linarith only[h1]
  nlinarith only[h2,h3]
 have dE:∑d∈(fy 1 R).filter (fun d=>fA d B),P d<=
    H*X*fB (-δ*√L):=by
  have eE:∀d∈(fy 1 R).filter (fun d=>fA d B),
     P d<=H*X*fB (-c₂*√L):=by
    intro d hd
    obtain⟨ds,dr⟩:=Finset.mem_filter.mp hd
    obtain⟨c8,dw⟩:=Finset.mem_Icc.mp ds
    have dQ:(d:O)<=fB (c₁*√L):=(Nat.cast_le.mpr dw).trans dG
    have dY:(0:O)<(d.totient:O):=by
     exact_mod_cast Nat.totient_pos.mpr (by omega:0<d)
    dsimp only[P]
    rw[div_le_iff₀ dY]
    set c5:=(Finset.univ.filter (fun χ:ce J d=>χ.IsPrimitive)).erase 1
    have eQ:c5.card<=d.totient:=by
     have h1:=ji c5
     have:c1 d:=⟨by omega⟩
     simpa only[<-iX,fW]using h1
    calc∑χ∈c5,(o (x+1)).sup' (by simp)
         (fun y=>‖∑n∈fy 1 y,(Λ n:J)*χ (n:c2 d)‖)
       <=∑_χ∈c5,(H*X*fB (-c₂*√L)):=by
         apply fC
         intro χ hχ
         apply ny
         intro y hy
         have eU:=(Finset.mem_filter.mp (kv hχ)).2
         have f6:=(Finset.mem_erase.mp hχ).1
         exact eJ d c8 dQ dr χ eU f6 y (by have:=Finset.mem_range.mp hy;omega)
     _=(c5.card:O)*(H*X*fB (-c₂*√L)):=by simp
     _<=(d.totient:O)*(H*X*fB (-c₂*√L)):=Y (by exact_mod_cast eQ) (by positivity)
     _=H*X*fB (-c₂*√L)*(d.totient:O):=by ring
  have f4:∑d∈(fy 1 R).filter (fun d=>fA d B),P d<=
     (R:O)*(H*X*fB (-c₂*√L)):=by
    have h1:=fC eE
    rw[fL,nsmul_eq_mul]at h1
    have dV:(((fy 1 R).filter (fun d=>fA d B)).card:O)<=(R:O):=by
     have h2:((fy 1 R).filter (fun d=>fA d B)).card<=(fy 1 R).card:=iC _ _
     rw[mw,gS]at h2
     exact_mod_cast h2
    exact h1.trans (Y dV (by positivity))
  have eZ:fB (c₁*√L)*fB (-c₂*√L)<=fB (-δ*√L):=by
    rw[<-jP]
    apply Real.exp_le_exp.mpr
    have dX:0<=√L:=iu L
    nlinarith only[eh,dX]
  calc∑d∈(fy 1 R).filter (fun d=>fA d B),P d
     <=fB (c₁*√L)*(H*X*fB (-c₂*√L)):=f4.trans (Y dG (by positivity))
    _=H*X*(fB (c₁*√L)*fB (-c₂*√L)):=by ring
    _<=H*X*fB (-δ*√L):=bN eZ (by positivity)
 have dM:∑d∈(fy 1 Q).filter (fun d=>fA d B),P d<=(H+32*cc)*L^3*X*fB (-δ*√L)+
    8*cc*4*L^4*X^(5/6:O):=by
  by_cases dL:R<=Q
  · have en:(fy 1 Q).filter (fun d=>fA d B)⊆
       ((fy 1 R).filter (fun d=>fA d B))∪fD R Q:=by
     intro d hd
     obtain⟨ds,dr⟩:=Finset.mem_filter.mp hd
     obtain⟨c8,fh⟩:=Finset.mem_Icc.mp ds
     rw[kx]
     by_cases dw:d<=R
     · exact gE (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c8,dw⟩,dr⟩)
     · exact iE (Finset.mem_Ioc.mpr ⟨by omega,fh⟩)
    have dm:Disjoint ((fy 1 R).filter (fun d=>fA d B)) (fD R Q):=by
     rw[lG]
     intro d c8 ff
     have hle:=(Finset.mem_Icc.mp (Finset.mem_filter.mp c8).1).2
     have fv:=(Finset.mem_Ioc.mp ff).1
     omega
    have hSub:∑d∈(fy 1 Q).filter (fun d=>fA d B),P d<=
       (∑d∈(fy 1 R).filter (fun d=>fA d B),P d)+
       ∑d∈fD R Q,P d:=by
     calc _<=∑d∈((fy 1 R).filter (fun d=>fA d B))∪fD R Q,P d:=
           l en (fun d _ _=>cp d)
       _=_:=ky dm
    have dJ:1<=Q:=dK.trans dL
    have et:V (X*(Q:O))<=2*L:=by
     have eM:(0:O)<(Q:O):=by exact_mod_cast(by omega:0<Q)
     rw[kK D.ne' eM.ne']
     linarith only[c9]
    have dR:0<=V (X*(Q:O)):=by
     have f2:(1:O)<=(Q:O):=by exact_mod_cast dJ
     exact b (by nlinarith only[c7,f2])
    have eP:∑d∈fD R Q,P d<=
       (cc*(2*L)^3)*(2*X/(R:O)+X^(5/6:O)*(2+L)+2*X^(1/2:O)*(Q:O)):=by
     have eX:∑d∈fD R Q,P d=∑d∈fD R Q,((d:O)*P d)/(d:O):=by
       apply U rfl
       intro d hd
       have eR:(0:O)<(d:O):=by
         have:=(Finset.mem_Ioc.mp hd).1
         exact_mod_cast(by omega:0<d)
       field_simp[eR.ne']
     rw[eX]
     have ew:=bU
       (fun d=>(d:O)*P d) (cc*V (X*(Q:O))^3) X (X^(5/6:O)) (X^(1/2:O))
       (by positivity) D.le (by positivity) (by positivity)
       (fun d=>mul_nonneg (fF d) (cp d)) dK dL
       (fun k hk fj=>by
         have hv:=dZ x k (by omega) hk
         have eS:V (X*(k:O))<=V (X*(Q:O)):=by
           apply e (by positivity)
           exact bN (by exact_mod_cast fj) D.le
         have dW:0<=V (X*(k:O)):=by
           have fi:(1:O)<=(k:O):=by exact_mod_cast hk
           exact b (by nlinarith only[c7,fi])
         have eT:V (X*(k:O))^3<=V (X*(Q:O))^3:=pow_le_pow_left₀ dW eS 3
         exact hv.trans (Y
           (bN eT hV.le) (by positivity)))
     refine ew.trans ?_
     apply mul_le_mul
     · exact bN (pow_le_pow_left₀ dR et 3) hV.le
     · have h1:2+V (Q:O)<=2+L:=by linarith only[c9]
       have h2:X^(5/6:O)*(2+V (Q:O))<=X^(5/6:O)*(2+L):=
         bN h1 (by positivity)
       linarith only[h2]
     · have ft:0<=2+V (Q:O):=by
         have h1:0<=V (Q:O):=b (by exact_mod_cast dJ)
         linarith only[h1]
       positivity
     · positivity
    have er:2*X/(R:O)<=4*X*fB (-δ*√L):=by
     have h1:2*X/(R:O)<=2*X/(fB (c₁*√L)/2):=
       div_le_div_of_nonneg_left (by positivity) (by positivity) dy
     have h2:2*X/(fB (c₁*√L)/2)=4*X*fB (-c₁*√L):=by
       rw[neg_mul,kL];field_simp[(i1 _).ne'];ring
     have h3:fB (-c₁*√L)<=fB (-δ*√L):=by
       apply Real.exp_le_exp.mpr
       have:=iu L
       nlinarith only[ei,this]
     calc 2*X/(R:O)<=4*X*fB (-c₁*√L):=h1.trans_eq h2
       _<=4*X*fB (-δ*√L):=bN h3 (by positivity)
    have ef:X^(5/6:O)*(2+L)+2*X^(1/2:O)*(Q:O)<=
       4*L*X^(5/6:O):=by
     have fe:X^(1/2:O)*(Q:O)<=X^(5/6:O):=by
       calc X^(1/2:O)*(Q:O)
           <=X^(1/2:O)*X^(1/3:O):=bN cK (by positivity)
         _=X^(5/6:O):=by rw[<-gA D];congr 1;norm_num
     have ej:0<=X^(5/6:O):=by positivity
     nlinarith only[fe,C,ej]
    have ep:∑d∈fD R Q,P d<=
       32*cc*L^3*X*fB (-δ*√L)+8*cc*4*L^4*X^(5/6:O):=by
     have eN:(cc*(2*L)^3)*(2*X/(R:O)+X^(5/6:O)*(2+L)+2*X^(1/2:O)*(Q:O))<=(cc*(2*L)^3)*(4*X*fB (-δ*√L)+4*L*X^(5/6:O)):=
       bN (by linarith only[er,ef]) (by positivity)
     have du:(cc*(2*L)^3)*(4*X*fB (-δ*√L)+4*L*X^(5/6:O))=
         32*cc*L^3*X*fB (-δ*√L)+8*cc*4*L^4*X^(5/6:O):=by ring
     linarith only[eP,eN,du]
    have dk:(1:O)<=L^3:=by
     have:(1:O)^3<=L^3:=pow_le_pow_left₀ (by norm_num) (by linarith only[C]) 3
     linarith only[this]
    have ec:H*X*fB (-δ*√L)<=H*L^3*X*fB (-δ*√L):=by
     have:=bN dk (show 0<=H*X*fB (-δ*√L) by positivity)
     linarith only[this]
    linarith only[hSub,dE,ec,ep]
  · have hSub:(fy 1 Q).filter (fun d=>fA d B)⊆
       (fy 1 R).filter (fun d=>fA d B):=by
     apply Finset.filter_subset_filter
     exact Finset.Icc_subset_Icc_right (by omega)
    have h1:=(l hSub (fun d _ _=>cp d)).trans dE
    have dk:(1:O)<=L^3:=by
     have:(1:O)^3<=L^3:=pow_le_pow_left₀ (by norm_num) (by linarith only[C]) 3
     linarith only[this]
    have h2:H*X*fB (-δ*√L)<=H*L^3*X*fB (-δ*√L):=by
     have:=bN dk (show 0<=H*X*fB (-δ*√L) by positivity)
     linarith only[this]
    have e7:0<=32*cc*L^3*X*fB (-δ*√L):=by positivity
    have e8:0<=8*cc*4*L^4*X^(5/6:O):=by positivity
    linarith only[h1,h2,e7,e8]
 obtain⟨E,dB,dT⟩:=eA x Q B (by omega)
 let M:ℕ->O:=fun q=>(2*E q+2*(g x-i x))/V 2
 refine⟨B,e4,e3,M,?_,?_⟩
 ·intro q hq _ a
  have fw:1<=q:=(Finset.mem_Icc.mp hq).1
  have dI:(1:O)<=(q.totient:O):=by
    exact_mod_cast Nat.totient_pos.mpr (by omega:0<q)
  let f:ℕ->O:=fun n=>
    (if(n:c2 q)=(a:c2 q)then(1:O)else 0)-1/(q.totient:O)
  have dF:∀n:ℕ,|f n| <=1:=fun n=>by
    dsimp only[f]
    have dD:(0:O)<=1/(q.totient:O):=by positivity
    have dC:1/(q.totient:O)<=1:=by
     rw[div_le_one (by linarith only[dI])];exact dI
    split_ifs
    ·rw[abs_le];constructor<;>linarith only[dD,dC]
    ·rw[abs_le];constructor<;>linarith only[dD,dC]
  have eV:=bt (by omega:2<=x) f (E q)
    (fun n _=>dF n) (fun t ht=>dB q hq a t ht)
  have eW:=bt (by omega:2<=x/2) f (E q)
    (fun n _=>dF n) (fun t ht=>dB q hq a t (ht.trans (iv x 2)))
  have ed:(∑p∈w x,f p)-(∑p∈w (x/2),f p)=
     (((fD (x/2) x).filter (fun p:ℕ=>p.Prime/\(p:c2 q)=(a:c2 q))).card:O)-
     (((fD (x/2) x).filter fH).card:O)/(q.totient:O):=by
    have f0:w x=w (x/2)∪(fD (x/2) x).filter fH:=by
     ext p
     simp only[ll,kx,fO,s]
     constructor
     · rintro⟨dx,de⟩
       by_cases hle:p<=x/2
       · exact gE ⟨hle,de⟩
       · exact iE ⟨⟨by omega,dx⟩,de⟩
     · rintro(⟨h1,h2⟩ | ⟨⟨_,h2⟩,h3⟩)
       · exact⟨by omega,h2⟩
       · exact⟨h2,h3⟩
    have dm:Disjoint (w (x/2)) ((fD (x/2) x).filter fH):=by
     rw[lG]
     intro p dx de
     have h1:=(Nat.mem_primesLE.mp dx).1
     have h2:=(Finset.mem_Ioc.mp (Finset.mem_filter.mp de).1).1
     omega
    rw[f0,ky dm,add_sub_cancel_left]
    dsimp only[f]
    rw[fN,fL,nsmul_eq_mul,mul_one_div]
    congr 1
    rw[Finset.sum_boole,Finset.filter_filter]
  have eK:=cY (iv x 2)
  have eu:|∑p∈w (x/2),f p| <=(E q+(g x-i x))/V 2:=
    eW.trans (j (by linarith only[eK]) dA.le)
  rw[<-ed]
  have f5:=(abs_sub _ _).trans (add_le_add eV eu)
  have eY:(E q+(g x-i x))/V 2+
     (E q+(g x-i x))/V 2=M q:=by
    dsimp only[M];ring
  linarith only[f5,eY]
 ·set S:=(fy 1 Q).filter (fun q=>fA q B)
  have e5:(S.card:O)<=(Q:O):=by
    have h1:S.card<=(fy 1 Q).card:=iC _ _
    rw[mw,gS]at h1
    exact_mod_cast h1
  have el:g x-i x<=2*√X*L:=nW c7
  have eO:∑q∈S,M q<=
     (2/V 2)*(∑q∈S,E q)+(2/V 2)*(Q:O)*(2*√X*L):=by
    have du:∑q∈S,M q=(2/V 2)*(∑q∈S,E q)+
       (2/V 2)*(S.card:O)*(g x-i x):=by
     dsimp only[M]
     rw[<-gQ,gp,<-fR,fL,nsmul_eq_mul]
     ring
    rw[du]
    have dP:0<=g x-i x:=by
     rw[gh]
     exact m fun _ _=>r
    have h1:(S.card:O)*(g x-i x)<=(Q:O)*(2*√X*L):=mul_le_mul e5 el dP (fF Q)
    have h2:=bN h1 (show(0:O)<=2/V 2 by positivity)
    linarith only[h2]
  have eb:(Q:O)*(2*√X*L)<=2*L^6*X^(5/6:O):=by
    have fc:(Q:O)*√X<=X^(5/6:O):=by
     rw[iq]
     calc(Q:O)*X^(1/2:O)
         <=X^(1/3:O)*X^(1/2:O):=Y cK (by positivity)
       _=X^(5/6:O):=by rw[<-gA D];congr 1;norm_num
    have f9:L<=L^6:=by
     have eI:(1:O)<=L^5:=by
       have:(1:O)^5<=L^5:=pow_le_pow_left₀ (by norm_num) (by linarith only[C]) 5
       linarith only[this]
     have:L*1<=L*L^5:=bN eI dn.le
     linarith only[this]
    calc(Q:O)*(2*√X*L)=2*L*((Q:O)*√X):=by ring
     _<=2*L^6*X^(5/6:O):=mul_le_mul (by linarith only[f9]) fc (by positivity) (by positivity)
  have dU:(Q:O)*V (Q:O)*L/V 2<=
     (1/V 2)*L^6*X^(5/6:O):=by
    have eL:(Q:O)<=X^(5/6:O):=cK.trans
     (fX c7 (by norm_num:(1/3:O)<=5/6))
    have eG:L^2<=L^6:=by
     have eH:(1:O)<=L^4:=by
       have:(1:O)^4<=L^4:=pow_le_pow_left₀ (by norm_num) (by linarith only[C]) 4
       linarith only[this]
     have:L^2*1<=L^2*L^4:=bN eH (sq_nonneg L)
     linarith only[this]
    have fb:(Q:O)*V (Q:O)*L<=L^6*X^(5/6:O):=by
     have h1:(Q:O)*V (Q:O)*L<=(Q:O)*L*L:=by
       have:=bN c9 (fF Q)
       exact Y this dn.le
     have h2:(Q:O)*L*L=L^2*(Q:O):=by ring
     have h3:L^2*(Q:O)<=L^6*X^(5/6:O):=
       mul_le_mul eG eL (fF Q) (by positivity)
     linarith only[h1,h2,h3]
    have hdiv:=j fb dA.le
    have heq:L^6*X^(5/6:O)/V 2=(1/V 2)*L^6*X^(5/6:O):=by ring
    linarith only[hdiv,heq]
  have ee:∑q∈S,E q<=4*(H+32*cc)*L^5*X*fB (-δ*√L)+
     (4*(8*cc*4)+1/V 2)*L^6*X^(5/6:O):=by
    have h1:=dT
    have dO:0<=∑d∈S,P d:=m fun d _=>cp d
    have h2:(1+V (Q:O))^2*(∑d∈S,P d)<=
       4*L^2*((H+32*cc)*L^3*X*fB (-δ*√L)+8*cc*4*L^4*X^(5/6:O)):=
     mul_le_mul dN dM dO (by positivity)
    have e6:4*L^2*((H+32*cc)*L^3*X*fB (-δ*√L)+8*cc*4*L^4*X^(5/6:O))=4*(H+32*cc)*L^5*X*fB (-δ*√L)+
       4*(8*cc*4)*L^6*X^(5/6:O):=by ring
    linarith only[h1,h2,e6,dU]
  have ey:(2/V 2)*(4*(H+32*cc)*L^5*X*fB (-δ*√L))<=
     (1/4:O)*X*fB (-G*√L):=by
    have e9:(2/V 2)*4*(H+32*cc)*4*L^5<=fB ((3*δ/4)*√L):=eC
    have dS:fB ((3*δ/4)*√L)*fB (-δ*√L)=fB (-G*√L):=by
     rw[<-jP];congr 1;dsimp only[G];ring
    have hMul:=Y e9 (show 0<=X*fB (-δ*√L) by positivity)
    have dt:(2/V 2)*(4*(H+32*cc)*L^5*X*fB (-δ*√L))*4=
       (2/V 2)*4*(H+32*cc)*4*L^5*(X*fB (-δ*√L)):=by ring
    have f3:fB ((3*δ/4)*√L)*(X*fB (-δ*√L))=X*fB (-G*√L):=by
     rw[<-dS];ring
    linarith only[hMul,dt,f3]
  have ez:(2/V 2)*((4*(8*cc*4)+1/V 2)*L^6*X^(5/6:O))+(2/V 2)*(2*L^6*X^(5/6:O))<=
     (1/4:O)*X*fB (-G*√L):=by
    have dt:((2/V 2)*((4*(8*cc*4)+1/V 2)*L^6*X^(5/6:O))+(2/V 2)*(2*L^6*X^(5/6:O)))*4=
       dv*L^6*X^(5/6:O):=by dsimp only[dv];ring
    linarith only[eD,dt]
  have eo:∑q∈S,M q<=
     (2/V 2)*(∑q∈S,E q)+(2/V 2)*((Q:O)*(2*√X*L)):=by
    have:(2/V 2)*(Q:O)*(2*√X*L)=(2/V 2)*((Q:O)*(2*√X*L)):=by ring
    linarith only[eO,this]
  have eB:=eo.trans (add_le_add (bN ee (by positivity))
    (bN eb (by positivity)))
  have eF:(1/4:O)*X*fB (-G*√L)+(1/4:O)*X*fB (-G*√L)<=
     1*X*fB (-G*√L):=by
    have:0<=X*fB (-G*√L):=by positivity
    linarith only[this]
  linarith only[eB,ey,ez,eF]
end OMA.aR
noncomputable section
open Complex MeasureTheory Set Filter Topology DirichletCharacter Metric
open scoped ArithmeticFunction.vonMangoldt BigOperators FourierTransform Real
namespace M
abbrev Ā {s:J} (h:1<s.re):=ArithmeticFunction.LSeriesSummable_zeta_iff.mpr h
abbrev ā {s:J} (h:1<s.re):=ki h
abbrev Ă {s:J} (h:1<s.re):=kj h
abbrev ă {n}:=r (n:=n)
abbrev Ą {n}:=iO (n:=n)
abbrev ą {x y z:O} (h1:1<=x) (h2:y<=z):=fX h1 h2
abbrev Ć {a:J} (h:a.re<0) (c:O):=integrableOn_exp_mul_complex_Ioi h c
abbrev ć {s:J} (h:1<=s.re):=mM h
abbrev Ĉ:=bM
abbrev ĉ {N} [c1 N] (χ:ce J N) {s:J} (h1:χ≠1\/s≠1) (h2:1<=s.re):=LFunction_ne_zero_of_one_le_re χ h1 h2
abbrev Ċ {N} (χ:ce J N) (a:c2 N):=χ.norm_le_one a
abbrev ċ {x}:=nA (x:=x)
abbrev Č {ce} [PseudoMetricSpace ce] {x:ce} {H G:O} (h:H<=G):=Metric.closedBall_subset_closedBall (x:=x) h
abbrev č {x:O} (h:0<x) (y:J):=norm_cpow_eq_rpow_re_of_pos h y
abbrev Ď {a c:O} (h1:c< -1) (h2:0<a):=integrableOn_Ioi_rpow_of_lt h1 h2
abbrev ď:=iF
abbrev Đ {x:O} (h:0<x):=ga h
abbrev đ {α} [MulZeroClass α] [PartialOrder α] [MulPosMono α] {a b c:α} (h:a<=b) (hc:0<=c):=Y h hc
abbrev Ē {a b c:O} (h1:a<=b) (h2:0<=c):=j h1 h2
abbrev ē {α} [MulZeroClass α] [PartialOrder α] [PosMulMono α] {a b c:α} (h:a<=b) (hc:0<=c):=bN h hc
abbrev Ĕ {N} [c1 N] {χ:ce J N} (h:χ≠1):=differentiable_LFunction h
abbrev ĕ {n} (h:0<n) (s:J):=norm_natCast_cpow_of_pos h s
abbrev Ė {f:ℕ->J} {s:J} {n} (h:n≠0):=oA (f:=f) (s:=s) h
abbrev ė:=fZ
abbrev Ę {a b:O} (h1:0<=a) (h2:b<=1):=mul_le_of_le_one_right h1 h2
abbrev ę {ce} [PseudoMetricSpace ce] {x:ce} {r:O}:=@Metric.ball_subset_closedBall ce _ x r
abbrev Ě:=convex_halfSpace_re_gt
abbrev ě {ce} [NormedAddCommGroup ce] [NormedSpace J ce] (c:ce) {s:Set J}:=differentiableOn_const (𝕜:=J) (s:=s) c
abbrev Ĝ {a b:O} (h1:0<=a) (h2:b<=1):=mul_le_of_le_one_left h1 h2
abbrev ĝ {α} {a b:α} (h:a∈[b]):=List.mem_singleton.mp h
abbrev Ğ:=Real.exp_one_lt_three
abbrev ğ:=ce J
abbrev Ġ {N} [c1 N] (χ:ce J N) {s:J} (h:1<s.re):=LFunction_eq_LSeries χ h
abbrev ġ {x:O} (h:0<x) (y:O):=i9 h y
abbrev Ģ {α} {f:Filter α} {p:α->Prop} (h:∀x,p x):=Filter.Eventually.of_forall (f:=f) h
abbrev ģ {R} [AddMonoidWithOne R] [CharZero R] {n:ℕ} (h:n≠0):(n:R)≠0:=Nat.cast_ne_zero.mpr h
abbrev Ĥ {α} (b:α) {a:α} {l:List α} (h:a∈l):=List.mem_cons_of_mem b h
abbrev ĥ {a:O} (h:1<=a):0<a:=zero_lt_one.trans_le h
abbrev Ħ {x:J} (h:x≠0) (y:J):=cpow_def_of_ne_zero h y
abbrev ħ {r:O} (h:0<=r):=lY h
abbrev Ĩ {x y:O} (h:x<=y):=Real.exp_le_exp.mpr h
abbrev ĩ {ce} [PseudoMetricSpace ce] {x:ce} {r:O} (h:0<=r):=Metric.mem_closedBall_self (x:=x) h
abbrev Ī {α} [Preorder α] (a:α):=N a
abbrev ī {x:J}:=differentiableAt_id (𝕜:=J) (x:=x)
abbrev Ĭ {ce} [NormedAddCommGroup ce] [NormedSpace J ce] (f:J->ce) (s:Set J):=DifferentiableOn J f s
abbrev ĭ {a:O} (h:a≠0):(a:J)≠0:=ofReal_ne_zero.mpr h
abbrev Į {n} (h:n≠0):=gR h
abbrev į {α} {a:α} {l:List α}:a∈a::l:=List.mem_cons_self
abbrev İ:=lq
abbrev ı:=measurable_ofReal
abbrev Ĳ {a:O}:=measurableSet_Ioi (a:=a)
abbrev ĳ {a:O} (h:1<a):0<a:=zero_lt_one.trans h
abbrev Ĵ {x:O} (h:0<x):=Real.sqrt_pos.mpr h
abbrev ĵ {α β} [AddCommMonoid β] {s t:fI α} {f g:α->β} (h1:s=t) (h2:∀x∈t,f x=g x):=U h1 h2
abbrev Ķ:=pN
abbrev ķ {x:O} (h:0<=x) (y:O):=kG h y
abbrev ĸ:=fT
abbrev Ĺ {a b:O} (h1:0<=a) (h2:a<=b) (n:ℕ):=pow_le_pow_left₀ h1 h2 n
abbrev ĺ {ce} [NormedAddCommGroup ce] {a:ce} (h:a≠0):0<‖a‖ :=norm_pos_iff.mpr h
abbrev Ļ {R} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {n:ℕ} (h:0<n):(0:R)<n:=Nat.cast_pos.mpr h
abbrev ļ {X Y} [TopologicalSpace X] [TopologicalSpace Y] {y:Y}:=@continuous_const X Y _ _ y
abbrev Ľ {ce} [NormedAddCommGroup ce] [NormedSpace J ce] (f:J->ce) (s:Set J):=AnalyticOnNhd J f s
abbrev ľ:=pW
abbrev Ŀ {x:O} (h:1<=x):=b h
abbrev ŀ {x y:O} (h1:0<x) (h2:x<=y):=e h1 h2
abbrev Ł {a b c d:O} (h1:0<b) (h2:0<d):=div_le_div_iff₀ (a:=a) (c:=c) h1 h2
abbrev ł {R} [Semiring R] [PartialOrder R] [IsOrderedRing R] (n:ℕ):(0:R)<=n:=fF n
abbrev Ń {bN} [AddGroup bN] {a b:bN} (h:a≠b):=sub_ne_zero.mpr h
abbrev ń {a b c:ℕ}:=@lH ℕ _ _ a b c
abbrev Ņ:=abs_re_le_norm
abbrev ņ:=mi
abbrev Ň {ce} [PseudoMetricSpace ce] {x y:ce} {r:O}:=@Metric.mem_closedBall ce _ x y r
abbrev ň {bN} [DivisionMonoid bN] (a b:bN):=div_eq_mul_inv a b
abbrev ŉ {a b:O} (h:b<=a):0<=a-b:=sub_nonneg.mpr h
abbrev Ŋ:=nX
abbrev ŋ:=starRingEnd J
abbrev Ō:=re_ofReal_mul
abbrev ō:=continuous_re
abbrev Ŏ {x:O} (h:0<=x) (y:O):=pn h y
abbrev ŏ:=Real.one_rpow
abbrev Ő {α β} {f:α->β} {a:α} {l:List α}:=@List.map_cons α β f a l
abbrev ő {α} [Add α] [Zero α] {a:α} {l:List α}:=@List.sum_cons α _ _ a l
abbrev Œ:=Real.rpow_two
abbrev œ:=o
abbrev Ŕ:=normSq_apply
abbrev ŕ {x y:O} (h1:x≠0) (h2:y≠0):=kK h1 h2
abbrev Ŗ:=Real.log_exp
abbrev ŗ:=kM
abbrev Ř:=i1
abbrev ř:=jP
abbrev Ś:=kL
abbrev ś {ce} [SeminormedAddCommGroup ce] (a b:ce):=dist_eq_norm a b
abbrev Ŝ {R} [AddMonoidWithOne R]:((1:ℕ):R)=1:=gz
abbrev ŝ {α β} {f:α->β}:=@List.map_nil α β f
abbrev Ş {α} [Add α] [Zero α]:=@List.sum_nil α _ _
abbrev ş {a:O} (h:0<=a):=gL h
abbrev Š (a b:O):=le_max_right a b
abbrev š {x:O} (h:0<=x) (y:O):=ofReal_cpow h y
abbrev Ţ:=reCLM_apply
abbrev ţ:=nO
abbrev Ť {ce} [SeminormedAddCommGroup ce] (a:ce):=norm_nonneg a
abbrev ť {z w:J} (h1:z.re=w.re) (h2:z.im=w.im):=qb h1 h2
abbrev Ŧ (a b:O):=le_max_left a b
abbrev ŧ:=@fy ℕ _
abbrev Ũ:=ofReal_div
abbrev ũ:=ofReal_one
abbrev Ū {a b c d:O} (h1:a<=b) (h2:c<=d) (hc:0<=c) (hb:0<=b):=mul_le_mul h1 h2 hc hb
abbrev ū (n:ℕ) [c1 n]:=p n
abbrev Ŭ {a:O} (h:0<a):=abs_of_pos h
abbrev ŭ {a b:O} (h:-b<=a/\a<=b):=abs_le.mpr h
abbrev Ů:=jJ
abbrev ů:=oq
abbrev Ű:=ofReal_im
abbrev ű:=cpow_zero
abbrev Ų:=@sq_nonneg O _ _ _
abbrev ų {a b:O} (h:¬a<b):=not_lt.mp h
abbrev Ŵ {bN} [Semigroup bN] (a b c:bN):=mul_assoc a b c
abbrev ŵ {a b:O} (h:|a| <=b):=abs_le.mp h
abbrev Ŷ {ce} [PseudoMetricSpace ce] {x y:ce} {r:O}:=@Metric.mem_ball ce _ x y r
abbrev ŷ {ce} [SeminormedRing ce] [NormMulClass ce] (a b:ce):=norm_mul a b
abbrev Ÿ {ce} [NormedDivisionRing ce] (a b:ce):=norm_div a b
abbrev Ź {M} [MulZeroClass M] (a:M):=mul_zero a
abbrev ź {M} [MulZeroClass M] (a:M):=zero_mul a
abbrev Ż {M} [AddZeroClass M] (a:M):=add_zero a
abbrev ż {bN} [SubNegZeroMonoid bN] (a:bN):=sub_zero a
abbrev Ž {α} (a b:α):=eq_or_ne a b
abbrev ž {α β} [AddCommMonoid α] [TopologicalSpace α] (f:β->α):=Summable f
abbrev ſ {α β:Sort*} (f:α->β) {a₁ a₂:α} (h:a₁=a₂):=congrArg f h
abbrev ἀ:=zero_re
abbrev ἁ {bN} [DivInvMonoid bN] (a:bN):=one_div a
abbrev ἂ {a b:O} (ha:0<a) (hb:0<b):=div_pos ha hb
abbrev ἃ {M} [MulOneClass M] (a:M):=one_mul a
abbrev ἄ {M} [MulOneClass M] (a:M):=mul_one a
abbrev ἅ (n:ℕ):=c1 n
abbrev ἆ:=sub_re
abbrev ἇ:=add_re
abbrev Ἀ:=mul_re
abbrev Ἁ:=one_re
abbrev Ἂ:=inv_re
abbrev Ἃ:=sub_im
variable (t:O)
lemma Ô {s:J} (H:s∈S (2+I*t:J) (7/4:O)):1/4<s.re:=by
 have h:=Ņ (s-(2+I*t));rw[Ŷ,ś]at H
 norm_num[ἆ,ἇ,Ἀ]at h;linarith[neg_abs_le (s.re-2)]
lemma ϵ {s:J} (G:s∈S (2+I*t:J) (7/4:O)):‖s‖ <=4+|t| :=by
 rw[Ŷ,ś]at G;have:=norm_sub_norm_le s (2+I*t);have H:=norm_add_le (2:J) (I*t);simp at H;linarith
noncomputable def Ð {N:ℕ} [ἅ N] (χ:ğ N) (k:ℕ) (s:J):J:= ∑j:c2 N,χ j*((k*N+j.val:ℕ):J)^(-s)
lemma ù {N:ℕ} [ἅ N] (χ:ğ N) (H:χ≠1) (k:ℕ) (s:J):Ð χ k s=∑j:c2 N,χ j*(((k*N+j.val:ℕ):J)^(-s)-(((k+1)*N:ℕ):J)^(-s)):=by
 rw[Ð];simp only[mul_sub,fN,<-kH,χ.sum_eq_zero_of_ne_one H,ź,ż]
lemma ώ {N:ℕ} [ἅ N] (χ:ğ N) (H:χ≠1) (k:ℕ):Ĭ (Ð χ k) (S (2+I*t:J) (7/4:O)):=by
 have G:N≠1:=λh=>by subst N;exact H (gI _ _)
 rw[show Ð χ k=λs=>∑j:c2 N,χ j*(((k*N+j.val:ℕ):J)^(-s)-(((k+1)*N:ℕ):J)^(-s)) by funext s;exact ù χ H k s]
 refine λs _=>(oj λj _=> ?_).differentiableWithinAt
 by_cases ἰ:j=0
 ·subst j;rw[χ.map_zero' G];simp
 ·have E:((k*N+j.val:ℕ):J)≠0:=ģ (by have:=(nc j).mpr ἰ;omega)
  have C:((((k+1)*N:ℕ):J))≠0:=ģ (Nat.mul_ne_zero (by omega) (c N))
  exact(((ī.neg).const_cpow (gE E)).sub ((ī.neg).const_cpow (gE C))).const_mul (χ j)
lemma Ϧ {s:J} {x y:O} (G:1<=x) (E:x<=y) (Ô:(1/4:O)<=s.re) (c6:‖s‖ <=4+|t|): ‖(x:J)^(-s)-(y:J)^(-s)‖ <=(4+|t|)*(y-x)*x^(-5/4:O):=by
 have D:-s≠0:=λh=>by have:=neg_eq_zero.mp h;subst s;norm_num at Ô
 have c5:=(convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (f:=λu:O=>(u:J)^(-s)) (C:=(4+|t|)*x^(-5/4:O))
  (λu H=>(hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le zero_lt_one (G.trans H.1)).ne' D).hasDerivWithinAt)
  (λu H=>by
    have C:0<u:=lt_of_lt_of_le zero_lt_one (G.trans H.1)
    rw[ŷ,norm_neg,č C]
    exact Ū c6 ((ą (G.trans H.1) (by simp;linarith)).trans
     (iA (lt_of_lt_of_le zero_lt_one G) H.1 (by norm_num))) (ķ C.le _) (by positivity))
  (left_mem_Icc.mpr E) (right_mem_Icc.mpr E)
 rw[norm_sub_rev,ĸ,abs_of_nonneg (ŉ E)]at c5
 linarith[show((4+|t|)*x^(-5/4:O))*(y-x)=(4+|t|)*(y-x)*x^(-5/4:O) by ring]
noncomputable def Ê (N k:ℕ):O:=(4+|t|)*(N:O)^2*((k+1:ℕ):O)^(-5/4:O)
lemma ã {N:ℕ} [ἅ N] (χ:ğ N) (G:χ≠1) (k:ℕ) {s:J}
  (E:s∈S (2+I*t:J) (7/4:O)):
  ‖Ð χ k s‖ <=Ê t N k:=by
 have c8:N≠1:=λh=>by subst N;exact G (gI _ _)
 rw[ù χ G]
 refine(norm_sum_le _ _).trans ((fC (g:=λ_=>(4+|t|)*(N:O)*((k+1:ℕ):O)^(-5/4:O)) λj _=> ?_).trans_eq ?_)
 ·by_cases ἴ:j=0
  · subst j;rw[χ.map_zero' c8];simp only[ź,norm_zero];positivity
  · have cp:=(nc j).mpr ἴ;have c9:=j.val_lt;have c6:=ū N
    have H:k*N+j.val<=(k+1)*N:=by rw[o2,ἃ];omega
    have C:(((k+1)*N:ℕ):O)-(k*N+j.val:ℕ)<=N:=by
     rw[<-gl H];exact_mod_cast(show(k+1)*N-(k*N+j.val)<=N by rw[o2,ἃ];omega)
    have c7:((k+1:ℕ):O)<=(k*N+j.val:ℕ):=by
     have cK:k<=k*N:=by simpa using gg k c6
     exact_mod_cast(show k+1<=k*N+j.val by omega)
    have D:=Ϧ t (show(1:O)<=(k*N+j.val:ℕ) by exact_mod_cast(show 1<=k*N+j.val by omega))
     (show((k*N+j.val:ℕ):O)<=((k+1)*N:ℕ) by exact_mod_cast H) (Ô t E).le (ϵ t E)
    have c5:((k*N+j.val:ℕ):O)^(-5/4:O)<=((k+1:ℕ):O)^(-5/4:O):=iA (by positivity) c7 (by norm_num)
    rw[ŷ]
    exact(Ĝ (Ť _) (χ.norm_le_one j)).trans (D.trans
     (Ū (ē C (by positivity)) c5 (ķ (by positivity) _) (by positivity)))
 ·simp only[fL,kz,lS,nsmul_eq_mul,Ê];ring
noncomputable def Î {N:ℕ} [ἅ N] (χ:ğ N) (s:J):J:= ∑' k:ℕ,Ð χ k s
lemma à (N:ℕ):ž (Ê t N):=((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))).mul_left ((4+|t|)*(N:O)^2)
lemma ò {N:ℕ} [ἅ N] (χ:ğ N) (H:χ≠1):Ĭ (Î χ) (S (2+I*t:J) (7/4:O)):=kk (à t N)
  (λk=>ώ t χ H k) jE (λk _ G=>ã t χ H k G)
lemma â {N:ℕ} [ἅ N] (χ:ğ N) (c5:N≠1) {s:J} (C:1<s.re):χ.LFunction s=Î χ s:=by
 have H:(λn:ℕ=>χ n) 0=0:=by simpa using χ.map_zero' c5
 have E:ž (λn:ℕ=>χ n*(n:J)^(-s)):=by rw[<-funext (LSeries.term_def₀ H s)];exact LSeriesSummable_of_one_lt_re χ C
 have G:∀(j:c2 N) (k:ℕ),χ ((j.val+N*k:ℕ):c2 N)*((j.val+N*k:ℕ):J)^(-s)=χ j*((k*N+j.val:ℕ):J)^(-s):=λj k=>by
  rw[show((j.val+N*k:ℕ):c2 N)=j by simp[gX,iP]];congr 2;simp only[Nat.add_comm,mx]
 have D:∀j:c2 N,ž (λk:ℕ=>χ j*((k*N+j.val:ℕ):J)^(-s)):=λj=>
  (E.comp_injective λ_ _ h=>Nat.mul_left_cancel (ū N) (Nat.add_left_cancel h)).congr (G j)
 calc χ.LFunction s=LSeries (χ ·) s:=Ġ χ C
  _=∑' n:ℕ,χ n*(n:J)^(-s):=by rw[LSeries_def₀ H];exact tsum_congr λn=>by rw[pd,ň]
  _=∑j:c2 N,∑' k:ℕ,χ ((j.val+N*k:ℕ):c2 N)*((j.val+N*k:ℕ):J)^(-s):=Nat.sumByResidueClasses E N
  _=∑j:c2 N,∑' k:ℕ,χ j*((k*N+j.val:ℕ):J)^(-s):=ĵ rfl λj _=>tsum_congr (G j)
  _=Î χ s:=by unfold Î Ð;simpa only[gw,↓reduceIte]using(oB (s:=j8) λj _=>D j).symm
lemma ϋ {N:ℕ} [ἅ N] (χ:ğ N) (H:χ≠1) {s:J}
  (G:s∈S (2+I*t:J) (7/4:O)):χ.LFunction s=Î χ s:=
 ((Ĕ H).differentiableOn.analyticOnNhd jE).eqOn_of_preconnected_of_eventuallyEq
  ((ò t χ H).analyticOnNhd jE) (convex_ball _ _).isPreconnected
  (show(2+I*t:J)∈S (2+I*t:J) (7/4:O) by rw[Ŷ];norm_num)
  (by filter_upwards[(ō.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num[Ἀ]:(2+I*t:J)∈{z:J | 1<z.re})] with z hz
      exact â χ (by rintro rfl;exact H (gI _ _)) hz) G
lemma ì {s:J} (H:1<s.re):LSeries (λn=>(Λ n:J)) s=-deriv B s/B s:=by
 simpa using ja H
lemma Û {N:ℕ} [ἅ N]
  (χ:ğ N) {s:J} (H:1<s.re):
  LSeries (λn=>χ n*(Λ n:J)) s=
    -deriv (iY χ) s/iY χ s:=by
 rw[Ġ χ H,deriv_LFunction_eq_deriv_LSeries χ H]
 exact LSeries_twist_vonMangoldt_eq χ H
def Æ (s:J):J:= -deriv B s/B s
def Â {q:ℕ} [ἅ q] (χ:ğ q) (s:J):J:= -deriv (iY χ) s/iY χ s
lemma Å {s:J} (H:1<s.re):Æ s=LSeries (λn=>(Λ n:J)) s:=(ì H).symm
lemma Ã {q:ℕ} [ἅ q] (χ:ğ q)
  {s:J} (H:1<s.re):
  Â χ s=LSeries (λn=>χ n*(Λ n:J)) s:=(Û χ H).symm
lemma ϳ {f:ℕ->J} (C:∀n,‖f n‖ <=1) {σ:O} (D:1<σ) (t:O):ž (λn:ℕ=>Λ n*(n:O)^(-σ)*(f n*(n:J)^(-(I*(t:J)))).re)/\
  (LSeries (λn=>f n*(Λ n:J)) ((σ:J)+I*(t:J))).re=
    ∑' n:ℕ,Λ n*(n:O)^(-σ)*(f n*(n:J)^(-(I*(t:J)))).re:=by
 have G:lh (λn=>f n*(Λ n:J)) ((σ:J)+I*(t:J)):=by
  refine nd ((ā (s:=(σ:J)) (by simpa)).norm.of_nonneg_of_le
    (λ_=>Ť _) λn=> ?_)
  rcases Ž n 0 with rfl | H; · simp[P]
  rw[Ė H,Ė H,Ÿ,Ÿ,ŷ,ĕ (Į H),ĕ (Į H)]
  simpa using Ē (Ĝ (Ť (Λ n:J)) (C n)) (by positivity)
 have E:∀n:ℕ,(P (λk=>f k*(Λ k:J)) ((σ:J)+I*(t:J)) n).re=
    Λ n*(n:O)^(-σ)*(f n*(n:J)^(-(I*(t:J)))).re:=by
  intro n;rcases Ž n 0 with rfl | H; · simp[P]
  rw[Ė H,ň,<-pd,show-((σ:J)+I*(t:J))=((-σ:O):J)+-(I*(t:J)) by push_cast;ring,lO _ _ (ģ H),<-ņ,<-š (ł n),ņ,<-Ŵ,
    show f n*(Λ n:J)*(((n:O)^(-σ):O):J)*(n:J)^(-(I*(t:J)))=
     (((Λ n*(n:O)^(-σ):O):J))*(f n*(n:J)^(-(I*(t:J)))) by push_cast;ring,Ō]
 refine⟨by simpa[E]using reCLM.summable G,?_⟩
 unfold LSeries;rw[<-Ţ,reCLM.map_tsum G];exact tsum_congr E
lemma Ö {σ:O} (cp:1<σ) (L:List (O×(ℕ->J)×O))
  (cK:∀p∈L,∀n,‖p.2.1 n‖ <=1)
  (c7:∀n:ℕ,n≠0->0<=(L.map (λp=>p.1*(p.2.1 n*(n:J)^(-(I*(p.2.2:J)))).re)).sum):
  0<=(L.map (λp=>p.1*(LSeries (λn=>p.2.1 n*(Λ n:J)) ((σ:J)+I*(p.2.2:J))).re)).sum:=by
 have c6:∀M:List (O×(ℕ->J)×O),(∀p∈M,∀n,‖p.2.1 n‖ <=1)->
    ž (λn:ℕ=>Λ n*(n:O)^(-σ)*(M.map (λp=>p.1*(p.2.1 n*(n:J)^(-(I*(p.2.2:J)))).re)).sum)/\
    (M.map (λp=>p.1*(LSeries (λn=>p.2.1 n*(Λ n:J)) ((σ:J)+I*(p.2.2:J))).re)).sum=
     ∑' n:ℕ,Λ n*(n:O)^(-σ)*(M.map (λp=>p.1*(p.2.1 n*(n:J)^(-(I*(p.2.2:J)))).re)).sum:=by
  intro M;induction M with
  | nil=>intro _;simp[summable_zero]
  | cons a t ih=>
    intro C
    obtain⟨G,D⟩:=ϳ (C a į) cp a.2.2
    obtain⟨E,c5⟩:=ih (λp c9=>C p (Ĥ a c9))
    have H:(λn:ℕ=>Λ n*(n:O)^(-σ)*((a::t).map (λp=>p.1*(p.2.1 n*(n:J)^(-(I*(p.2.2:J)))).re)).sum)=
       λn=>a.1*(Λ n*(n:O)^(-σ)*(a.2.1 n*(n:J)^(-(I*(a.2.2:J)))).re)+
         Λ n*(n:O)^(-σ)*(t.map (λp=>p.1*(p.2.1 n*(n:J)^(-(I*(p.2.2:J)))).re)).sum:=by
     funext n;simp only[Ő,ő];ring
    refine⟨H▸(G.mul_left a.1).add E,?_⟩
    rw[H];simp only[Ő,ő,D,c5,<-tsum_mul_left,<-(G.mul_left a.1).tsum_add E]
 rw[(c6 L cK).2];refine tsum_nonneg λn=> ?_
 rcases Ž n 0 with rfl | c8; · simp
 exact mul_nonneg (mul_nonneg (ă (n:=n)) (ķ (ł n) _)) (c7 n c8)
lemma ϟ {z:J} (H:‖z‖ =1):0<=3+4*z.re+(z^2).re:=by
 have G:z.re^2+z.im^2=1:=by
  have:=ſ (· ^2) H;rw[<-İ,Ŕ]at this;linarith
 have E:(z^2).re=z.re^2-z.im^2:=by rw[sq,Ἀ];ring
 nlinarith[Ų (1+z.re)]
lemma ç {q:ℕ} [ἅ q] (χ:ğ q)
  {σ:O} (c6:1<σ) (t:O):
  0<=3*(Æ (σ:J)).re+4*(Â χ ((σ:J)+I*(t:J))).re+(Â (χ^2) ((σ:J)+2*I*(t:J))).re:=by
 have h:=Ö c6 [(3,λ_=>1,0),(4,λn=>χ n,t),(1,λn=>(χ^2) n,2*t)]
  (by intro p H n;simp only[ju,iQ,or_false]at H
      rcases H with rfl | rfl | rfl<;>simp[Ċ])
  λn G=>by
    simp only[Ő,ŝ,ő,Ş,Ż,ţ,Ź,neg_zero,ű,ἃ,Ἁ,ἄ]
    by_cases ἰ:χ n=0
    ·have:(χ^2) n=0:=by rw[sq,gY,ἰ,ź]
     simp[ἰ,this]
    ·obtain⟨u,c5⟩:IsUnit (n:c2 q):=by by_contra ἴ;exact ἰ (χ.map_nonunit ἴ)
     set z:J:=χ n*(n:J)^(-(I*(t:J)))
     have E:‖(n:J)^(-(I*(t:J)))‖ =1:=by rw[ĕ (Į G)];simp
     have C:‖z‖ =1:=by rw[ŷ,E,ἄ,<-c5];exact χ.unit_norm_eq_one u
     have D:(χ^2) n*(n:J)^(-(I*((2*t:O):J)))=z^2:=by
       rw[sq,gY,sq,show(n:J)^(-(I*((2*t:O):J)))=(n:J)^(-(I*(t:J)))*(n:J)^(-(I*(t:J))) by
         rw[<-lO _ _ (ģ G)];congr 1;push_cast;ring];ring
     rw[D];linarith[ϟ C]
 simp only[Ő,ŝ,ő,Ş,Ż,ἃ,ţ,Ź,Ż]at h
 rw[Å (by simpa),Ã χ (by simpa),
  Ã (χ^2) (by simpa),
  show(σ:J)+2*I*(t:J)=(σ:J)+I*((2*t:O):J) by push_cast;ring]
 linarith
lemma è {f:J->J} {H z:J} {M R r:O}
  (E:0<R) (cK:r<R) (c9:Ĭ f (S H R))
  (Ô:∀w∈S H R,(f w).re<=M) (ds:‖z-H‖ <=r):
  ‖f z-f H‖ <=(2*r/(R-r))*(M-(f H).re):=by
 have C:z-H∈S (0:J) R:=by rw[Ŷ,dist_zero_right];linarith
 have de:0<=M-(f H).re:=ŉ (Ô H (jv E))
 set g:J->J:=λw=>f (H+w)-f H
 have D:Ĭ g (S (0:J) R):=
  (c9.comp (ě H|>.fun_add differentiableOn_id) λw G=>by
    simpa[Ŷ,ś]using G).sub (ě _)
 have c7:∀ε:O,0<ε->‖f z-f H‖ <=(2*r/(R-r))*(M-(f H).re+ε):=λε cp=>by
  have c5:=nf (by linarith:0<M-(f H).re+ε) D
    (λw G=>by
     have c6:H+w∈S H R:=by simpa[Ŷ,ś]using G
     show(f (H+w)-f H).re<=_;rw[ἆ];linarith[Ô _ c6])
    E C (by simp[g])
  have c8:‖z-H‖ /(R-‖z-H‖)<=r/(R-r):=by
    rw[Ł (by linarith) (by linarith)];nlinarith[Ť (z-H)]
  have dk:=ē c8 (by linarith:0<=2*(M-(f H).re+ε))
  simp only[g,add_sub_cancel]at c5
  linarith[show 2*(M-(f H).re+ε)*(‖z-H‖ /(R-‖z-H‖))=2*(M-(f H).re+ε)*‖z-H‖ /(R-‖z-H‖) by ring,
    show 2*(M-(f H).re+ε)*(r/(R-r))=(2*r/(R-r))*(M-(f H).re+ε) by ring]
 refine le_of_forall_pos_le_add λδ dr=> ?_
 have dm:0<=2*r/(R-r):=div_nonneg (by linarith[Ť (z-H)]) (by linarith)
 have dn:=c7 (δ/(2*r/(R-r)+1)) (by positivity)
 have dq:(2*r/(R-r))*(δ/(2*r/(R-r)+1))<=δ:=by
  rw[mul_div_assoc',div_le_iff₀ (by positivity)];nlinarith
 linarith[show(2*r/(R-r))*(M-(f H).re+δ/(2*r/(R-r)+1))=(2*r/(R-r))*(M-(f H).re)+(2*r/(R-r))*(δ/(2*r/(R-r)+1)) by ring]
lemma ό {f:J->J} {H:J} {M R:O}
  (E:0<R) (C:Ĭ f (S H R))
  (Ô:∀w∈S H R,(f w).re<=M):
  ‖deriv f H‖ <=(2/R)*(M-(f H).re):=by
 have c5:=(C.differentiableAt (ow H E)).hasDerivAt
 have c6:as (λw:J=>(f (H+w)-f H)/w) (𝓝[≠] 0) (𝓝 (deriv f H)):=
  c5.tendsto_slope_zero.congr' (Ģ λ_=>by simp[div_eq_inv_mul])
 have c7:as (λt:O=>(t:J)) (𝓝[>] (0:O)) (𝓝[≠] 0):=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using(continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by filter_upwards[self_mem_nhdsWithin] with t G;exact ĭ (ne_of_gt G))
 have D:ContinuousAt (λt:O=>(2/(R-t))*(M-(f H).re)) 0:=
  (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simpa using E.ne')).mul continuousAt_const
 refine le_of_tendsto_of_tendsto (c6.comp c7).norm (by simpa using D.tendsto.mono_left nhdsWithin_le_nhds) ?_
 filter_upwards[Ioo_mem_nhdsGT E] with t G
 have c8:=è E G.2 C Ô (z:=H+(t:J)) (r:=t) (by simp[ħ G.1.le])
 dsimp only[iU]
 rw[Ÿ,Ů,ħ G.1.le,div_le_iff₀ G.1]
 linarith[show(2/(R-t))*(M-(f H).re)*t=(2*t/(R-t))*(M-(f H).re) by ring]
lemma ϝ {f:J->J} {H z:J} {M R r:O}
  (c6:0<R) (cK:r<R) (E:Ĭ f (cg H R))
  (Ô:∀ζ∈cg H R,(f ζ).re<=M) (de:‖z-H‖ <=r):
  ‖deriv f z‖ <=(8*R/(R-r)^2)*(M-(f H).re):=by
 have C:∀w:J,‖w-H‖ <=‖w-z‖ +‖z-H‖ :=λw=>by
  have:=norm_add_le (w-z) (z-H);rwa[show(w-z)+(z-H)=w-H by ring]at this
 have D:cg z ((R-r)/2)⊆S H R:=λw G=>by
  rw[Ŷ,ś];rw[Ň,ś]at G;linarith[C w]
 have c9:0<=M-(f H).re:=ŉ (Ô H (ĩ c6.le))
 have c7:∀w∈ob z ((R-r)/2),‖f w-f H‖ <=(4*R/(R-r))*(M-(f H).re):=λw G=>by
  rw[oc,ś]at G
  have c8:=è c6 (by linarith:(R+r)/2<R)
    (E.mono ę) (λu cp=>Ô u (ę cp)) (show‖w-H‖ <=(R+r)/2 by linarith[C w])
  exact c8.trans (đ (by rw[show R-(R+r)/2=(R-r)/2 by ring,Ł (by linarith) (by linarith)];nlinarith) c9)
 have c5:=j1 (by linarith:0<(R-r)/2)
  ⟨(E.sub_const _).mono (ę.trans (D.trans ę)),(E.sub_const _).continuousOn.mono (closure_ball_subset_closedBall.trans (D.trans ę))⟩ c7
 rw[deriv_sub_const]at c5
 refine c5.trans_eq ?_;field_simp[(by linarith:R-r≠0)];ring
def À (H:J) (R:O) (ρ z:J):J:=(R:J)*(z-ρ)/((R:J)^2-ŋ (ρ-H)*(z-H))
lemma Õ {H ρ z:J} {R:O} (C:0<R) (D:‖ρ-H‖ <R) (c5:‖z-H‖ <=R):(R:J)^2-ŋ (ρ-H)*(z-H)≠0:=λE=>by
 have G:=ſ norm (sub_eq_zero.mp E)
 rw[norm_pow,Ů,ħ C.le,ŷ,mZ]at G
 nlinarith[Ť (ρ-H),Ť (z-H)]
lemma ú {H ρ z:J} {R:O} (c5:0<R) (c6:‖ρ-H‖ <R) (G:z∈ob H R): ‖À H R ρ z‖ =1:=by
 rw[oc,ś]at G
 rw[À,Ÿ,div_eq_one_iff_eq (norm_ne_zero_iff.mpr (Õ c5 c6 G.le))]
 have c7:‖(R:J)*(z-ρ)‖ ^2=‖(R:J)^2-ŋ (ρ-H)*(z-H)‖ ^2:=by
  rw[<-İ,<-İ]
  set a:=ρ-H;set w:=z-H
  have E:Ŋ w=R^2:=by rw[İ,G]
  have C:Ŋ (w-a)=Ŋ w-2*(w*ŋ a).re+Ŋ a:=by
    rw[pG];ring
  have Ô:((R:J)^2*ŋ (ŋ a*w)).re=R^2*(w*ŋ a).re:=by
    rw[map_mul,oH,show((R:J)^2)=((R^2:O):J) by push_cast;rfl,Ō]
    have:=conj_re (a*ŋ w);rw[map_mul,oH,mul_comm]at this;rw[<-this]
  have D:Ŋ ((R:J)^2-ŋ a*w)=R^4-2*R^2*(w*ŋ a).re+Ŋ a*Ŋ w:=by
    rw[pG,map_pow,ox,map_mul,normSq_conj,Ô];ring
  rw[show z-ρ=w-a by simp[a,w],map_mul,ox,C,D,E];ring
 nlinarith[Ť ((R:J)*(z-ρ)),Ť ((R:J)^2-ŋ (ρ-H)*(z-H))]
lemma Ü {H ρ:J} {R:O} (G:0<R):À H R ρ H=-(ρ-H)/(R:J):=by
 unfold À;simp only[sub_self,Ź,ż];field_simp[ĭ G.ne'];ring
lemma ð {H ρ:J} {R:O} (G:0<R): ‖À H R ρ H‖ =‖ρ-H‖ /R:=by
 rw[Ü G,Ÿ,norm_neg,Ů,ħ G.le]
lemma Ñ {H ρ:J} {R:O} (E:0<R):HasDerivAt (À H R ρ) (1/(R:J)-(ρ-H)*ŋ (ρ-H)/(R:J)^3) H:=by
 have G:=ĭ E.ne'
 refine(((((hasDerivAt_id' H).sub_const ρ).const_mul (R:J)).div
  ((hasDerivAt_const H ((R:J)^2)).fun_sub (((hasDerivAt_id' H).sub_const H).const_mul (ŋ (ρ-H))))
  (by simp[pow_ne_zero 2 G]))).congr_deriv ?_
 simp only[sub_self,Ź,ż,zero_sub,ἄ];field_simp[G];ring
lemma Þ {H ρ:J} {R:O} (G:0<R) (E:ρ≠H):(deriv (À H R ρ) H/À H R ρ H).re=(H-ρ).re*(1/‖H-ρ‖ ^2-1/R^2):=by
 have C:deriv (À H R ρ) H/À H R ρ H=
    1/(H-ρ)-ŋ (H-ρ)/(R:J)^2:=by
  rw[(Ñ G).deriv,Ü G,show ŋ (ρ-H)=-ŋ (H-ρ) by rw[<-map_neg];congr 1;ring]
  field_simp[ĭ G.ne',Ń E.symm,Ń E];ring
 rw[C,ἆ,ἁ,Ἂ,İ,show((R:J)^2)=((R^2:O):J) by push_cast;rfl,oy,conj_re];ring
lemma ϖ {g:J->J} {H:J} {R r E:O}
  (dy:0<r) (c6:r<R) (dS:Ľ g (cg H R))
  (dE:g H≠0) (dQ:∀z∈ob H R,‖g z‖ <=E):
  ∃(L:List J) (h:J->J),(∀ρ∈L,ρ∈cg H r/\ρ≠H/\g ρ=0)/\(∀ρ∈cg H r,g ρ=0->ρ∈L)/\Ľ h (cg H R)/\(∀z∈cg H r,h z≠0)/\(∀z∈cg H R,g z=h z*(L.map (λρ=>À H R ρ z)).prod)/\
    (∀z∈cg H R,‖h z‖ <=E):=by
 have G:=lt_trans dy c6
 set q:O:=R/r
 obtain⟨N,dx⟩:∃N:ℕ,E<‖g H‖ *q^N:=by
  obtain⟨N,dx⟩:=((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div dy).mpr c6)).eventually
    (jN (E/‖g H‖))).exists
  exact⟨N,by have:=(div_lt_iff₀ (ĺ dE)).mp dx;linarith⟩
 have dz:∀{f:J->J},Ľ f (cg H R)->
    (∀z∈ob H R,‖f z‖ <=E)->∀z∈cg H R,‖f z‖ <=E:=λc5 c9 z D=>
  kl isBounded_ball
    ⟨(c5.mono ę).differentiableOn,by rw[closure_ball H G.ne'];exact c5.continuousOn⟩
    (λw dn=>c9 w (by
     rw[oc]
     have c8:w∈cg H R:=by rw[<-closure_ball H G.ne'];exact dn.1
     have dR:w∉S H R:=by rw[<-interior_eq_iff_isOpen.mpr jE];exact dn.2
     exact le_antisymm (Ň.mp c8) (ų (Ŷ.not.mp dR))))
    (by rwa[closure_ball H G.ne'])
 have dH:∀(n:ℕ) (f:J->J),Ľ f (cg H R)->f H≠0->(∀z∈ob H R,‖f z‖ <=E)->E<‖f H‖ *q^n->
    ∃(L:List J) (h:J->J),(∀ρ∈L,ρ∈cg H r/\ρ≠H)/\Ľ h (cg H R)/\(∀z∈cg H r,h z≠0)/\(∀z∈cg H R,f z=h z*(L.map (λρ=>À H R ρ z)).prod)/\
     (∀z∈cg H R,‖h z‖ <=E):=by
  intro n;induction n with
  | zero=>intro f c5 _ c9 dt;simp only[pow_zero,ἄ]at dt;linarith[dz c5 c9 H (ĩ G.le)]
  | succ k ih=>
    intro f c5 dC c9 dt
    by_cases ὆:∀z∈cg H r,f z≠0
    ·exact⟨[],f,by simp,c5,὆,λ_ _=>by simp,dz c5 c9⟩
    ·push Not at ὆;obtain⟨ρ,c7,cK⟩:=὆
     have dI:ρ≠H:=λh=>dC (h▸cK)
     have dA:‖ρ-H‖ <=r:=by simpa[Ň,ś]using c7
     have dB:‖ρ-H‖ <R:=lt_of_le_of_lt dA c6
     set C:J->J:=λz=>(((R:J)^2-ŋ (ρ-H)*(z-H))/(R:J))*dslope f ρ z
     have dG:Ľ C (cg H R):=by
       have dF:=isOpen_analyticAt J f
       have dv:=((mS (dF.mem_nhds (c5 ρ (Č c6.le c7)))).mpr
         (λ_ D=>D.differentiableAt.differentiableWithinAt)).analyticOnNhd dF|>.mono c5
       exact(((analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
         analyticOnNhd_const λ_ _=>ĭ G.ne').mul dv)
     have dk:∀z∈cg H R,f z=C z*À H R ρ z:=λz D=>by
       have dv:(z-ρ)*dslope f ρ z=f z:=by simpa[cK]using sub_smul_dslope f ρ z
       have ds:=Õ G dB (by simpa[Ň,ś]using D)
       have dJ:=ĭ G.ne'
       dsimp only[C,À];rw[<-dv];field_simp[dJ,ds]
     have dK:C H≠0:=λdw=>dC (by rw[dk H (ĩ G.le),dw,ź])
     have dL:∀z∈ob H R,‖C z‖ <=E:=λz D=>by
       have c8:=ſ norm (dk z (kq D))
       rw[ŷ,ú G dB D,ἄ]at c8;exact c8▸c9 z D
     have dM:E<‖C H‖ *q^k:=by
       have c8:=ſ norm (dk H (ĩ G.le))
       rw[ŷ,ð G]at c8
       have dN:‖f H‖ *q<=‖C H‖ :=by
         rw[c8,show q=R/r by rfl,mul_div_assoc',div_le_iff₀ dy,show‖C H‖ *(‖ρ-H‖ /R)*R=‖C H‖ *‖ρ-H‖ by field_simp[G.ne']]
         exact ē dA (Ť _)
       calc E<‖f H‖ *q^(k+1):=dt
         _=(‖f H‖ *q)*q^k:=by rw[pow_succ'];ring
         _<=‖C H‖ *q^k:=đ dN (by positivity)
     obtain⟨L₁,h,dO,dr,de,cp,du⟩:=ih C dG dK dL dM
     exact⟨ρ::L₁,h,λw dn=>(List.mem_cons.mp dn).elim (λe=>e▸⟨c7,dI⟩) (dO w),
       dr,de,λz D=>by rw[dk z D,cp z D,Ő,lI];ring,du⟩
 obtain⟨L,h,dm,dr,de,cp,du⟩:=dH N g dS dE dQ dx
 refine⟨L,h,λρ dq=>⟨(dm ρ dq).1,(dm ρ dq).2,?_⟩,λρ c7 cK=> ?_,dr,de,cp,du⟩
 ·rw[cp ρ (Č c6.le (dm ρ dq).1),List.prod_eq_zero (List.mem_map.mpr ⟨ρ,dq,by simp[À]⟩),Ź]
 ·have dw:=(mul_eq_zero.mp (cK▸cp ρ (Č c6.le c7)).symm).resolve_left (de ρ c7)
  obtain⟨w,dD,dP⟩:=List.mem_map.mp (List.prod_eq_zero_iff.mp dw)
  have ds:=Õ G ((by simpa[Ň,ś]using(dm w dD).1:‖w-H‖ <=r).trans_lt c6)
    (by simpa[Ň,ś]using Č c6.le c7)
  exact(sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp dP).resolve_right ds)).resolve_left (ĭ G.ne')))▸dD
lemma í {h:J->J} {H:J} {r:O} (c8:0<r)
  (D:Ĭ h (S H r)) (E:∀z∈S H r,h z≠0):
  ∃L:J->J,L H=0/\(∀z∈S H r,HasDerivAt L (deriv h z/h z) z)/\(∀z∈S H r,cexp (L z)=h z/h H):=by
 obtain⟨co,cp⟩:=((D.deriv jE).div D E).isExactOn_ball
 set L:J->J:=λw=>co w-co H
 have c5:∀z∈S H r,HasDerivAt L (deriv h z/h z) z:=λz C=>(cp z C).sub_const _
 refine⟨L,sub_self _,c5,λz C=> ?_⟩
 have c6:∀w∈S H r,HasDerivAt (λx=>h x*cexp (-L x)) 0 w:=λw G=>by
  refine((D.differentiableAt (isOpen_ball.mem_nhds G)).hasDerivAt.mul (c5 w G).neg.cexp).congr_deriv ?_
  field_simp[E w G];ring
 have c7:=(convex_ball H r).is_const_of_fderivWithin_eq_zero
  (λw G=>((c6 w G).hasFDerivAt.restrictScalars O).differentiableAt.differentiableWithinAt)
  (λw G=>by rw[fderivWithin_of_isOpen jE G,((c6 w G).hasFDerivAt.restrictScalars O).fderiv];simp)
  C (jv c8)
 simp only[L,sub_self,neg_zero,Ķ,ἄ]at c7
 have c9:h z=h H*cexp (L z):=by
  rw[<-c7,Ŵ,<-ľ,neg_add_cancel,Ķ,ἄ]
 rw[c9,mul_div_cancel_left₀ _ (E H (jv c8))]
lemma ϗ {H:J} {L:List J} {co:J->J->J} {F':J->J}
  (C:∀ρ∈L,HasDerivAt (co ρ) (F' ρ) H) (E:∀ρ∈L,co ρ H≠0):
  HasDerivAt (λz=>(L.map (λρ=>co ρ z)).prod)
    ((L.map (λρ=>co ρ H)).prod*(L.map (λρ=>F' ρ/co ρ H)).sum) H:=by
 induction L with
 | nil=>simp[hasDerivAt_const]
 | cons a t ih=>
  have D:(λz=>((a::t).map (λρ=>co ρ z)).prod)=λz=>co a z*(t.map (λρ=>co ρ z)).prod:=by funext z;simp
  rw[D]
  refine((C a (į ..)).fun_mul (ih (λρ G=>C ρ (Ĥ a G))
    (λρ G=>E ρ (Ĥ a G)))).congr_deriv ?_
  simp only[Ő,lI,ő];field_simp[E a (į ..)]
lemma û {g:J->J} {H:J} {R r M:O}
  (c6:0<r) (D:r<R) (e3:1<=M)
  (dX:Ľ g (cg H R)) (dQ:g H≠0)
  (dR:∀z∈cg H R,‖g z‖ <=M*‖g H‖)
  (dE:∀ρ∈cg H r,g ρ=0->ρ.re<=H.re)
  {S:List J} (dS:S.Nodup) (dx:∀ρ∈S,ρ∈cg H r/\g ρ=0):
  (-deriv g H/g H).re<=(2/r)*V M-(S.map (λρ=>(1/(H-ρ)).re-(H-ρ).re/R^2)).sum:=by
 have C:=lt_trans c6 D
 obtain⟨L,h,c8,dD,dr,cp,cK,dO⟩:=ϖ c6 D dX dQ (λz E=>dR z (kq E))
 have dB:‖(L.map (λρ=>À H R ρ H)).prod‖ <=1:=by
  have dJ:∀l:List J,(∀ρ∈l,‖ρ-H‖ <=R)->‖(l.map (λρ=>À H R ρ H)).prod‖ <=1:=λl=>by
    induction l with
    | nil=>intro _;simp
    | cons a tl ih=>
     intro dw;simp only[Ő,lI,ŷ]
     have dT:‖À H R a H‖ <=1:=by rw[ð C,div_le_one C];exact dw a (į ..)
     exact(Ū dT (ih λρ G=>dw ρ (Ĥ a G)) (Ť _) zero_le_one).trans_eq (ἃ 1)
  exact dJ L λρ G=>(by simpa[Ň,ś]using(c8 ρ G).1:‖ρ-H‖ <=r).trans D.le
 have dC:‖g H‖ <=‖h H‖ :=by
  have c7:=ſ norm (cK H (ĩ C.le));rw[ŷ]at c7
  exact c7.le.trans (Ę (Ť _) dB)
 have c9:=cp H (ĩ c6.le)
 obtain⟨Log,dI,dk,dz⟩:=í c6
  (dr.mono (ę.trans (Č D.le))).differentiableOn
  (λz E=>cp z (ę E))
 have dY:‖deriv h H/h H‖ <=(2/r)*V M:=by
  have c7:=ό c6 (λz E=>(dk z E).differentiableAt.differentiableWithinAt)
    (λz E=>by
     have dU:rexp (Log z).re=‖h z/h H‖ :=by rw[<-nJ,dz z E]
     rw[<-Ŗ (Log z).re,dU]
     exact ŀ (by rw[Ÿ];exact ἂ (ĺ (cp z (ę E))) (ĺ c9))
       (by rw[Ÿ,div_le_iff₀ (ĺ c9)]
           exact(dO z (Č D.le (ę E))).trans (ē dC (by linarith))))
  rwa[(dk H (jv c6)).deriv,dI,ἀ,ż]at c7
 have dm:∀ρ∈L,À H R ρ H≠0:=λρ G=>by
  rw[Ü C]
  exact div_ne_zero (neg_ne_zero.mpr (Ń (c8 ρ G).2.1)) (ĭ C.ne')
 have dK:=ϗ (L:=L)
  (co:=λρ z=>À H R ρ z) (F':=λρ=>deriv (À H R ρ) H)
  (λρ _=>(Ñ C).congr_deriv (Ñ C).deriv.symm) dm
 have dy:g=ᶠ[𝓝 H] λz=>h z*(L.map (λρ=>À H R ρ z)).prod:=by
  filter_upwards[closedBall_mem_nhds H C] with z E;exact cK z E
 have dF:(L.map (λρ=>À H R ρ H)).prod≠0:=
  List.prod_ne_zero λc5=>by obtain⟨ρ,G,dV⟩:=List.mem_map.mp c5;exact dm ρ G dV
 have dG:deriv g H/g H=deriv h H/h H+(L.map (λρ=>deriv (À H R ρ) H/À H R ρ H)).sum:=by
  rw[dy.deriv_eq,((dr H (ĩ C.le)).differentiableAt.hasDerivAt.fun_mul dK).deriv,cK H (ĩ C.le)]
  field_simp[c9,dF]
 set φ:J->O:=λρ=>(1/(H-ρ)).re-(H-ρ).re/R^2
 have dn:∀ρ∈L,(deriv (À H R ρ) H/À H R ρ H).re=φ ρ:=λρ G=>by
  rw[Þ C (c8 ρ G).2.1]
  have dL:(1/(H-ρ)).re=(H-ρ).re/‖H-ρ‖ ^2:=by rw[ἁ,Ἂ,İ]
  dsimp only[φ];rw[dL];ring
 have dA:((L.map (λρ=>deriv (À H R ρ) H/À H R ρ H)).sum).re=(L.map φ).sum:=by
  have c5:((L.map (λρ=>deriv (À H R ρ) H/À H R ρ H)).sum).re=
     (L.map (λρ=>(deriv (À H R ρ) H/À H R ρ H).re)).sum:=by
    simpa[List.map_map,my]using map_list_sum reAddGroupHom (L.map (λρ=>deriv (À H R ρ) H/À H R ρ H))
  rw[c5];congr 1;exact List.map_congr_left λρ G=>dn ρ G
 have dH:∀ρ∈L,0<=φ ρ:=λρ G=>by
  obtain⟨c5,du,E⟩:=c8 ρ G
  rw[<-dn ρ G,Þ C du]
  have ds:0<‖H-ρ‖ :=ĺ (Ń du.symm)
  have dP:‖H-ρ‖ <R:=by rw[norm_sub_rev];exact(by simpa[Ň,ś]using c5:‖ρ-H‖ <=r).trans_lt D
  exact mul_nonneg (by simp[dE ρ c5 E]) (ŉ (by rw[ἁ,ἁ];exact inv_anti₀ (sq_pos_of_pos ds) (Ĺ ds.le dP.le 2)))
 have dM:∀{A B:List J},A.Nodup->(∀ρ∈A,ρ∈B)->(∀ρ∈B,0<=φ ρ)->(A.map φ).sum<=(B.map φ).sum:=by
  intro A;induction A with
  | nil=>intro B _ _ de;exact List.sum_nonneg λx dW=>by obtain⟨ρ,G,rfl⟩:=List.mem_map.mp dW;exact de ρ G
  | cons a t ih=>
    intro B dN dt de
    have dq:=List.nodup_cons.mp dN
    have dv:=((List.perm_cons_erase (dt a (į ..))).map φ).sum_eq
    simp only[Ő,ő]at dv⊢
    rw[dv];linarith[ih dq.2 (λρ G=>(List.mem_erase_of_ne (λe=>by subst e;exact dq.1 G)).mpr (dt ρ (Ĥ a G)))
     (λρ G=>de ρ (List.mem_of_mem_erase G))]
 have dZ:=dM dS (λρ G=>dD ρ (dx ρ G).1 (dx ρ G).2) dH
 rw[show-deriv g H/g H=-(deriv g H/g H) by ring,dG,neg_add,ἇ,pH,pH,dA]
 linarith[(ŵ (Ņ (deriv h H/h H))).1]
def Á (t:O):O:=t-(⌊t⌋₊:O)
lemma õ {t:O} (H:0<=t):0<=Á t:=ŉ (ş H)
lemma Ϣ (t:O):Á t<1:=by
 unfold Á
 linarith[gd t]
lemma ϓ {t:O} (H:0<=t):‖((Á t:O):J)‖ <=1:=by
 rw[Ů,ħ (õ H)]
 exact(Ϣ t).le
lemma ó:Measurable Á:=measurable_id.sub (measurable_from_top.comp Nat.measurable_floor)
lemma ϒ:IsPreconnected ({s:J | 0<s.re}\{(1:J)}):=by
 set A:Set J:={s | 1<s.re}
 set B:Set J:={s | 0<s.re/\0<s.im}
 set cg:Set J:={s | 0<s.re/\s.im<0}
 set ci:Set J:={s | 0<s.re/\s.re<1}
 have E:IsPreconnected (((A∪B)∪cg)∪ci):=
  ((((Ě 1).isPreconnected.union' ⟨2+I,by simp,by simp⟩
    ((Ě 0).inter (convex_halfSpace_im_gt 0)).isPreconnected).union'
    ⟨2-I,gE (by simp),by simp⟩
    ((Ě 0).inter (convex_halfSpace_im_lt 0)).isPreconnected).union'
    ⟨(1/2:J)+I,gE (iE (by norm_num[B])),by norm_num[ci]⟩
    ((Ě 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
 convert E using 1
 ext s;simp only[Set.mem_sdiff,mem_ofPred_eq,mem_singleton_iff,mem_union,A,B,cg,ci]
 constructor
 ·rintro⟨Ô,C⟩
  rcases lt_trichotomy s.re 1 with h | h | h
  · exact iE ⟨Ô,h⟩
  · rcases lt_or_gt_of_ne (λG=>C (ť h G))with G | G
    ·exact gE (iE ⟨Ô,G⟩)
    ·exact gE (gE (iE ⟨Ô,G⟩))
  · exact gE (gE (gE h))
 ·rintro(((h | ⟨h1,h2⟩) | ⟨h1,h2⟩) | ⟨h1,h2⟩)
  · exact⟨by linarith,λH=>by subst H;norm_num at h⟩
  · exact⟨h1,λH=>by subst H;norm_num at h2⟩
  · exact⟨h1,λH=>by subst H;norm_num at h2⟩
  · exact⟨h1,λH=>by subst H;norm_num at h2⟩
lemma ö {s:J} (E:0<s.re):g8 (λt:O=>((Á t:O):J)*(t:J)^(-s-1)) (Ioi (1:O)):=by
 refine(Ď (show-s.re-1< -1 by linarith) zero_lt_one).mono'
  (((ı.comp ó).mul
    (ı.pow_const (-s-1))).aestronglyMeasurable) ?_
 filter_upwards[i2 Ĳ] with t G
 have H:0<t:=ĳ G
 rw[ŷ,č H]
 exact Ĝ (ķ H.le _) (ϓ H.le)
lemma ϙ {s:J} (c6:0<s.re):g8 (λt:O=>((Á t:O):J)*(-(V t:J)*(t:J)^(-s-1))) (Ioi (1:O))/\
  HasDerivAt (λz:J=>∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-z-1))
    (∫t in Ioi (1:O),((Á t:O):J)*(-(V t:J)*(t:J)^(-s-1))) s:=by
 set ε:O:=s.re/3
 have E:0<ε:=by positivity
 refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (F':=λz t=>((Á t:O):J)*(-(V t:J)*(t:J)^(-z-1)))
  (ow s E)
  (Ģ λz=>((ı.comp ó).mul (ı.pow_const (-z-1))).aestronglyMeasurable)
  (ö c6)
  (((ı.comp ó).mul ((ı.comp Real.measurable_log).neg.mul (ı.pow_const (-s-1)))).aestronglyMeasurable)
  ?_ ((Ď (by linarith:-ε-1< -1) zero_lt_one).const_mul ε⁻¹) ?_
 ·filter_upwards[i2 Ĳ] with t H z c5
  have G:0<t:=ĳ H
  have c7:2*ε<z.re:=by
    have:=(Ņ (z-s)).trans_lt (by simpa[ś]using Ŷ.mp c5)
    simp only[ἆ]at this;dsimp only[ε]at this⊢;linarith[(abs_sub_lt_iff.mp this).2]
  simp only[ŷ,norm_neg,Ů,ħ (Ŀ H.le),ħ (õ G.le),č G]
  have C:V t<=ε⁻¹*t^ε:=by linarith[Real.log_le_rpow_div G.le E,show t^ε/ε=ε⁻¹*t^ε by ring]
  refine(Ĝ (mul_nonneg (Ŀ H.le) (ķ G.le _)) (Ϣ t).le).trans ?_
  refine(đ C (ķ G.le _)).trans ?_
  rw[Ŵ,<-gA G]
  exact ē (ą H.le (by simp;linarith)) (by positivity)
 ·filter_upwards[i2 Ĳ] with t H z _
  have D:HasDerivAt (λw:J=>(t:J)^(-w-1)) ((t:J)^(-z-1)*qc (t:J)*(-1)) z:=by
    simpa using((hasDerivAt_id z).neg.sub_const 1).const_cpow (gE (ĭ (ĳ H).ne'))
  refine(D.const_mul _).congr_deriv ?_;dsimp only[iU];rw[j4 (ĳ H).le];ring
lemma Ϡ:Ľ (λs:J=>∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-s-1)) {s:J | 0<s.re}:=
 jq (λ_ H=>(ϙ H).2.differentiableAt.differentiableWithinAt)
  (isOpen_lt ļ ō)
lemma Ì {s:J} (dC:0<s.re) (dA:s≠1):B s-1/(s-1)=1-s*∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-s-1):=by
 set U:Set J:={z:J | 0<z.re}\{(1:J)}
 have dw:Ľ (λz=>B z-1/(z-1)) U:=
  jq (λz H=>((differentiableAt_riemannZeta H.2).sub
    ((differentiableAt_const 1).div (ī.sub (differentiableAt_const 1)) (Ń H.2))).differentiableWithinAt)
    ((isOpen_lt ļ ō).sdiff isClosed_singleton)
 have dx:Ľ (λz=>1-z*∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-z-1)) U:=analyticOnNhd_const.sub (analyticOnNhd_id.mul (Ϡ.mono sdiff_subset))
 refine dw.eqOn_of_preconnected_of_eventuallyEq dx ϒ
  ⟨by norm_num,by norm_num⟩
  (jd ((isOpen_lt ļ ō).mem_nhds (by norm_num:(1:O)<(2:J).re)) λz H=> ?_) ⟨dC,dA⟩
 change 1<z.re at H
 have dk:0<z.re:=ĳ H
 have cp:z-1≠0:=Ń λh=>by rw[h,Ἁ]at H;linarith
 have c6:1-z≠0:=λh=>cp (by linear_combination-h)
 have c5:z≠0:=λh=>by rw[h,ἀ]at dk;linarith
 have c9:=ö dk
 have dt:∀n:ℕ,1<=n->
    z*∫t in(n:O)..((n+1:ℕ):O),((Á t:O):J)*(t:J)^(-z-1)=(1/(1-z))*(((n+1:ℕ):J)^(1-z)-(n:J)^(1-z))-((n+1:ℕ):J)^(-z):=λn c8=>by
  have c7:(0:O)<n:=Ļ (by omega)
  have ds:∫t in(n:O)..((n+1:ℕ):O),((Á t:O):J)*(t:J)^(-z-1)=
     ∫t in(n:O)..((n+1:ℕ):O),((t:J)^(-z)-(n:J)*(t:J)^(-z-1)):=by
    refine l8 ?_
    filter_upwards[show∀ᵐ t∂volume,t≠((n+1:ℕ):O) by rw[ae_iff];simp[measure_singleton]] with t G D
    rw[od (by exact_mod_cast j9 n)]at D
    have E:(0:O)<t:=c7.trans_le D.1.le
    have dz:i5 t=n:=(Nat.floor_eq_iff E.le).mpr ⟨D.1.le,by exact_mod_cast lt_of_le_of_ne D.2 G⟩
    simp only[Á,dz,mj,ņ,sub_mul];congr 1
    rw[show(t:J)*(t:J)^(-z-1)=(t:J)^(1+(-z-1)) by rw[lO _ _ (ĭ E.ne'),pe]];congr 1;ring
  rw[ds,fK
    (f:=λx:O=>(x:J)^(1-z)/(1-z)+(n:J)*((x:J)^(-z)/z))
    (λt G=>by
     rw[uIcc_of_le (by exact_mod_cast j9 n)]at G
     have E:(0:O)<t:=c7.trans_le G.1
     have dm:∀w:J,HasDerivAt (λx:O=>(x:J)^w) (w*(t:J)^(w-1)) t:=λw=>by
       simpa using((hasDerivAt_id (t:J)).cpow_const (c:=w) (gE (show 0<(t:J).re by simpa))).comp_ofReal
     refine(((dm (1-z)).div_const (1-z)).add (((dm (-z)).div_const z).const_mul (n:J))).congr_deriv ?_
     rw[show(1-z)-1=-z by ring];field_simp[c6,c5];ring)
    (mT λt G=>by
     rw[uIcc_of_le (by exact_mod_cast j9 n)]at G
     have E:(0:O)<t:=c7.trans_le G.1
     exact((iG _ _ (iE E.ne')).sub (continuousAt_const.mul (iG _ _ (iE E.ne')))).continuousWithinAt)]
  have cK:∀k:ℕ,1<=k->(k:J)^(1-z)=(k:J)*(k:J)^(-z):=λk dr=>by
    rw[show 1-z=1+(-z) by ring,lO _ _ (ģ (by omega)),pe]
  simp only[ņ,cK (n+1) (by omega),cK n c8];push_cast;field_simp[c6,c5];ring
 have dy:∀N:ℕ,1<=N->
    z*∫t in(1:O)..(N:O),((Á t:O):J)*(t:J)^(-z-1)=(1/(1-z))*((N:J)^(1-z)-1)-(∑k∈œ (N+1),(k:J)^(-z)-1):=λN C=>by
  have de:=jQ C (a:=λn:ℕ=>(n:O))
    (f:=λt:O=>((Á t:O):J)*(t:J)^(-z-1))
    (λk dr=>(intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast j9 k)).mpr
     (c9.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by exact_mod_cast dr.1)))))
  simp only[Ŝ]at de
  rw[<-de,fR,ĵ rfl λn c8=>dt n (Finset.mem_Ico.mp c8).1,fN,<-fR]
  congr 1
  · congr 1;simpa using Finset.sum_Ico_sub (f:=λn:ℕ=>(n:J)^(1-z)) C
  · have dB:∑k∈œ (N+1),(k:J)^(-z)=1+∑n∈K 1 N,((n+1:ℕ):J)^(-z):=by
     rw[kN,show((0:ℕ):J)^(-z)=0 by simp[zero_cpow (neg_ne_zero.mpr c5)],Ż,<-l9 C,kN,zero_add,Ŝ,pO,add_comm]
     congr 1;rw[Finset.sum_Ico_eq_sum_range];refine ĵ rfl λm _=>by congr 1;push_cast;ring
    linear_combination-dB
 have du:as (λN:ℕ=>(N:J)^(1-z)) fJ (𝓝 0):=by
  rw[tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a:=λN:ℕ=>(N:O)^(1-z.re))
    (by filter_upwards[Ī 1] with N C
        rw[norm_norm,<-ņ,č (Ļ (by omega))];simp)
    (((tendsto_rpow_neg_atTop (show 0<z.re-1 by linarith)).comp tendsto_natCast_atTop_atTop).congr λN=>by dsimp;congr 1;ring)
 have dv:as (λN:ℕ=>∑k∈œ (N+1),(k:J)^(-z)) fJ (𝓝 (B z)):=by
  have dn:=(Complex.summable_one_div_nat_cpow.mpr H).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw[<-zeta_eq_tsum_one_div_nat_cpow H]at dn
  exact dn.congr λN=>ĵ rfl λk _=>by simp[pd]
 have dq:=tendsto_nhds_unique
  ((jU 1 c9 tendsto_natCast_atTop_atTop).const_mul z)
  ((((du.sub tendsto_const_nhds).const_mul (1/(1-z))).sub (dv.sub tendsto_const_nhds)).congr'
    (by filter_upwards[Ī 1] with N C;exact(dy N C).symm))
 rw[show 1/(1-z)*(0-1)=1/(z-1) by field_simp[c6,cp];ring]at dq;linear_combination dq
lemma Ú {a:O} (E:1<=a) {s:J} (C:0<s.re): ‖∫t in Ioi a,((Á t:O):J)*(t:J)^(-s-1)‖ <=a^(-s.re)/s.re:=by
 have H:0<a:=ĥ E
 have Ô:-s.re-1< -1:=by linarith
 have D:g8 (λt:O=>t^(-s.re-1)) (Ioi a):=Ď Ô H
 have c5:∫t in Ioi a,t^(-s.re-1)=a^(-s.re)/s.re:=by
  rw[integral_Ioi_rpow_of_lt Ô H]
  have c7:-s.re-1+1=-s.re:=by ring
  rw[c7];field_simp[C.ne']
 calc‖∫t in Ioi a,((Á t:O):J)*(t:J)^(-s-1)‖
    <=∫t in Ioi a,‖((Á t:O):J)*(t:J)^(-s-1)‖ :=ij _
  _<=∫t in Ioi a,t^(-s.re-1):=by
     refine iW ?_ D Ĳ λt c8=> ?_
     · exact((ö C).mono_set (Ioi_subset_Ioi E)).norm
     · have G:0<t:=H.trans c8
       rw[ŷ,č G]
       have c6:(-s-1).re=-s.re-1:=by simp
       rw[c6]
       exact Ĝ (ķ G.le _) (ϓ G.le)
  _=a^(-s.re)/s.re:=c5
lemma ä {σ:O} (c6:1<σ):(B (σ:J)).im=0/\1/(σ-1)<=(B (σ:J)).re/\(B (σ:J)).re<=σ/(σ-1):=by
 have H:0<(σ:J).re:=by simp;linarith
 have E:(σ:J)≠1:=λh=>by have:=ſ n h;simp at this;linarith
 have C:=ſ n (Ì H E)
 rw[ἆ,ἆ,Ἁ,Ō,show(1/((σ:J)-1)).re=1/(σ-1) by rw[<-ũ,<-mj,<-Ũ,ů]]at C
 have D:(∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-(σ:J)-1)).re<=1/σ:=by
  simpa[ŏ]using(md _).trans (Ú le_rfl H)
 have c8:0<=(∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-(σ:J)-1)).re:=by
  rw[<-Ţ,<-reCLM.integral_comp_comm (ö H)]
  refine setIntegral_nonneg Ĳ λt c5=> ?_
  have G:0<t:=ĳ c5
  rw[Ţ,show-(σ:J)-1=((-σ-1:O):J) by push_cast;ring,<-š G.le,<-j2,ů]
  exact mul_nonneg (õ G.le) (ķ G.le _)
 have c7:σ*(∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-(σ:J)-1)).re<=1:=by
  have:=ē D (by linarith:0<=σ);rwa[mul_one_div_cancel (by linarith:σ≠0)]at this
 refine⟨riemannZeta_im_eq_zero_of_one_lt c6,by linarith,?_⟩
 have:1/(σ-1)+1=σ/(σ-1):=by field_simp[(by linarith:σ-1≠0)];ring
 nlinarith
lemma Ò {f:ℕ->J} (c7:∀n,‖f n‖ <=1)
  {σ:O} (c8:1<σ) (t:O):
  ‖LSeries f ((σ:J)+I*(t:J))‖ <=(B (σ:J)).re:=by
 have G:1<(σ:J).re:=by simp[c8]
 have D:∀n:ℕ,‖P f ((σ:J)+I*(t:J)) n‖ <=if n=0 then(0:O)else(n:O)^(-σ):=λn=>by
  rcases Ž n 0 with rfl | H; · simp[P]
  rw[Ė H,Ÿ,ĕ (Į H),show((σ:J)+I*(t:J)).re=σ by simp,if_neg H,Ŏ (ł n),ň]
  exact Ĝ (inv_nonneg.mpr (ķ (ł n) σ)) (c7 n)
 have E:ž (λn:ℕ=>if n=0 then(0:O)else(n:O)^(-σ)):=
  (Ā G).norm.congr λn=>by
    rcases Ž n 0 with rfl | H; · simp[P]
    rw[Ė H,ċ,if_neg H,Ŝ,Ÿ,norm_one,ĕ (Į H),ů,if_neg H,ἁ,Ŏ (ł n)]
 have C:ž (λn:ℕ=>‖P f ((σ:J)+I*(t:J)) n‖):=
  om (λ_=>Ť _) D E
 have c6:(B (σ:J)).re=∑' n:ℕ,if n=0 then(0:O)else(n:O)^(-σ):=by
  unfold B;rw[<-Ă G];unfold LSeries
  rw[<-Ţ,reCLM.map_tsum (Ā G)]
  refine tsum_congr λn=> ?_
  rcases Ž n 0 with rfl | H; · simp[P]
  have c5:(0:O)<n:=Ļ (Į H)
  simp only[P,H,↓reduceIte,ċ,Ŝ,Ţ]
  rw[show((n:J)^(σ:J))=(((n:O)^σ:O):J) by rw[<-ņ,š c5.le],<-ũ,<-Ũ,ů,ἁ,Ŏ c5.le]
 rw[c6];exact(norm_tsum_le_tsum_norm C).trans (C.tsum_le_tsum D E)
lemma ô (n:ℕ):‖(ď n:J)‖ <=1:=by
 by_cases h:c0 n
 ·rw[hJ h]
  push_cast
  rw[norm_pow,norm_neg,norm_one,one_pow]
 ·simp[ď,h]
lemma ø {σ:O} (G:1<σ) (t:O): ‖B ((σ:J)+I*(t:J))‖ <=(B (σ:J)).re/\ ‖1/B ((σ:J)+I*(t:J))‖ <=(B (σ:J)).re/\(B (σ:J)).re<=σ/(σ-1):=by
 have H:1<((σ:J)+I*(t:J)).re:=by simp[G]
 have c5:‖B ((σ:J)+I*(t:J))‖ <=(B (σ:J)).re:=by
  unfold B;rw[<-Ă H]
  refine Ò (λn=> ?_) G t
  rcases Ž n 0 with rfl | c7
  · simp
  · simp[c7]
 have c6:‖1/B ((σ:J)+I*(t:J))‖ <=(B (σ:J)).re:=by
  have E:=jV H
  rw[Ă H]at E
  have C:1/B ((σ:J)+I*(t:J))=
     LSeries (λn=>(ď n:J)) ((σ:J)+I*(t:J)):=by
    have D:B ((σ:J)+I*(t:J))≠0:=ć H.le
    rw[div_eq_iff D,mul_comm,E]
  rw[C]
  exact Ò ô G t
 exact⟨c5,c6,(ä G).2.2⟩
lemma ϊ {σ:O} (dm:1<σ):(Æ (σ:J)).re<=1/(σ-1)+1:=by
 have H:0<(σ:J).re:=by simp;linarith
 have E:(σ:J)≠1:=λh=>by have:=ſ n h;simp at this;linarith
 obtain⟨c6,cp⟩:=ϙ H
 have cK:B=ᶠ[𝓝 (σ:J)] λz:J=>1/(z-1)+1-z*∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-z-1):=by
  filter_upwards[((isOpen_lt ļ ō).sdiff isClosed_singleton).mem_nhds ⟨H,E⟩] with z C
  linear_combination Ì C.1 C.2
 have c5:HasDerivAt (λz:J=>1/(z-1)) (-1/((σ:J)-1)^2) (σ:J):=
  ((((hasDerivAt_id' (σ:J)).sub_const 1).inv (Ń E)).congr_of_eventuallyEq (Ģ λ_=>by simp)).congr_deriv (by ring)
 have de:deriv B (σ:J)=-1/((σ:J)-1)^2-(∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-(σ:J)-1))-
    (σ:J)*(∫t in Ioi (1:O),((Á t:O):J)*(-(V t:J)*(t:J)^(-(σ:J)-1))):=by
  rw[cK.deriv_eq,((c5.add_const (1:J)).fun_sub ((hasDerivAt_id' (σ:J)).fun_mul cp)).deriv];ring
 have dn:(∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-(σ:J)-1)).re<=1/σ:=by
  simpa[ŏ]using(md _).trans (Ú le_rfl H)
 have dq:(∫t in Ioi (1:O),((Á t:O):J)*(-(V t:J)*(t:J)^(-(σ:J)-1))).re<=0:=by
  rw[<-Ţ,<-reCLM.integral_comp_comm c6]
  refine setIntegral_nonpos Ĳ λt D=> ?_
  have G:0<t:=ĳ D
  rw[Ţ,show(t:J)^(-(σ:J)-1)=((t^(-σ-1):O):J) by rw[show-(σ:J)-1=((-σ-1:O):J) by push_cast;ring,š G.le]]
  simp only[Ἀ,pH,ů,Ű,p0,Ź,ż,ź]
  linarith[mul_nonneg (õ G.le) (mul_nonneg (Ŀ D.le) (ķ G.le (-σ-1)))]
 have c9:(-deriv B (σ:J)).re<=1/(σ-1)^2+1/σ:=by
  have dk:(-1/((σ:J)-1)^2).re=-(1/(σ-1)^2):=by
    rw[show((σ:J)-1)^2=(((σ-1)^2:O):J) by push_cast;ring,neg_div,pH,<-ũ,<-Ũ,ů]
  rw[de];simp only[neg_sub,ἆ,Ō,dk];nlinarith
 obtain⟨c7,c8,_⟩:=ä dm
 unfold Æ
 rw[show B (σ:J)=(((B (σ:J)).re:O):J) from ť (by simp) (by simp[c7]),oy]
 calc(-deriv B (σ:J)).re/(B (σ:J)).re
    <=(1/(σ-1)^2+1/σ)/(1/(σ-1)):=div_le_div₀ (by positivity) c9 (by positivity) c8
  _=1/(σ-1)+(σ-1)/σ:=by field_simp[(by linarith:σ-1≠0),(by linarith:σ≠0)]
  _<=1/(σ-1)+1:=by linarith[(div_le_one (by linarith:0<σ)).mpr (by linarith:σ-1<=σ)]
def Ï (z:J):J:=1+(z-1)*(1-z*∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-z-1))
def ü (z:J):J:= -deriv Ï z/Ï z
lemma Ë {z:J} (E:0<z.re) (H:z≠1):Ï z=(z-1)*B z:=by
 unfold Ï
 rw[<-Ì E H]
 have G:z-1≠0:=Ń H
 field_simp[G]
 ring
lemma ϡ:Ĭ Ï {z:J | 0<z.re}:=(ě 1).add ((differentiableOn_id.sub (ě 1)).mul
  ((ě 1).sub (differentiableOn_id.mul Ϡ.differentiableOn)))
lemma ϔ {z:J} (E:0<z.re) (H:z≠1)
  (c8:B z≠0):
  ü z=(-deriv B z/B z)-1/(z-1):=by
 have c5:IsOpen ({w:J | 0<w.re}\{(1:J)}):=(isOpen_lt ļ ō).sdiff isClosed_singleton
 have c6:Ï=ᶠ[𝓝 z] λw:J=>(w-1)*B w:=by
  filter_upwards[c5.mem_nhds ⟨E,H⟩] with w G
  exact Ë G.1 G.2
 have c7:HasDerivAt (λw:J=>(w-1)*B w)
    (1*B z+(z-1)*deriv B z) z:=((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta H).hasDerivAt
 have C:deriv Ï z=B z+(z-1)*deriv B z:=by
  rw[c6.deriv_eq,c7.deriv,ἃ]
 unfold ü
 rw[C,Ë E H]
 have D:z-1≠0:=Ń H
 field_simp[D,c8]
 ring
def Í:O:=∑' k:ℕ,((k+1:ℕ):O)^(-5/4:O)
lemma ϰ:ž (λk:ℕ=>((k+1:ℕ):O)^(-5/4:O)):=
 (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
lemma å:(1:O)<=Í:=by
 have H:((0+1:ℕ):O)^(-5/4:O)=1:=by simp
 rw[<-H]
 exact ϰ.le_tsum 0 (λk _=>by positivity)
lemma Ϙ {N:ℕ} [ἅ N]
  (χ:ğ N) (H:χ≠1) (t:O) {z:J}
  (G:z∈S (2+I*(t:J)) (7/4:O)):
  ‖χ.LFunction z‖ <=Í*(4+|t|)*(N:O)^2:=by
 rw[ϋ t χ H G,Î]
 have E:ž (Ê t N):=à t N
 have C:ž (λk=>‖Ð χ k z‖):=
  E.of_nonneg_of_le (λ_=>Ť _)
    (λk=>ã t χ H k G)
 refine(norm_tsum_le_tsum_norm C).trans ?_
 refine(C.tsum_le_tsum (λk=>ã t χ H k G) E).trans ?_
 have D:(∑' k:ℕ,Ê t N k)=
    ((4+|t|)*(N:O)^2)*Í:=by
  unfold Ê Í
  exact tsum_mul_left
 rw[D]
 linarith[show((4+|t|)*(N:O)^2)*Í=Í*(4+|t|)*(N:O)^2 by ring]
lemma é {N:ℕ} [ἅ N]
  (χ:ğ N) (G:χ≠1) {σ t:O} (c5:1<σ) (c6:σ<=5/4)
  {z:J} (E:z∈cg ((σ:J)+I*(t:J)) (1/2:O)):
  ‖χ.LFunction z‖ <=Í*(4+|t|)*(N:O)^2:=by
 apply Ϙ χ G t
 rw[Ŷ]
 rw[Ň]at E
 have C:dist ((σ:J)+I*(t:J)) (2+I*(t:J))=2-σ:=by
  rw[ś]
  have H:((σ:J)+I*(t:J))-(2+I*(t:J))=(((σ-2:O):J)):=by
    push_cast;ring
  rw[H,Ů,ĸ,abs_of_neg (by linarith)]
  ring
 have D:=dist_triangle z ((σ:J)+I*(t:J)) (2+I*(t:J))
 linarith
lemma æ {f:ℕ->J} (E:∀n,‖f n‖ <=1)
  {s:J} (C:1<s.re):lh f s:=by
 have G:=(Ā C).norm
 apply nd
 refine G.of_nonneg_of_le (λ_=>Ť _) λn=> ?_
 rcases Ž n 0 with rfl | H
 ·simp[P]
 ·rw[Ė H,Ė H,ċ,if_neg H,Ŝ,Ÿ,Ÿ,norm_one]
  exact Ē (E n) (Ť _)
lemma ý {N:ℕ} [ἅ N] (χ:ğ N) {s:J} (C:1<s.re):χ.LFunction s*LSeries (λn=>χ n*(ď n:J)) s=1:=by
 rw[Ġ χ C,<-LSeries_convolution'
  (æ (λn=>χ.norm_le_one n) C)
  (æ (λn=>by rw[ŷ];exact mul_le_one₀ (χ.norm_le_one n) (Ť _) (ô n)) C)]
 have D:po (λn:ℕ=>χ n) (λn:ℕ=>χ n*(ď n:J))=
    λn:ℕ=>if n=1 then(1:J)else 0:=funext λn=>by
  rw[oC];rcases Ž n 0 with rfl | G; · simp
  have c6:∑p∈n.divisorsAntidiagonal,χ p.1*(χ p.2*(ď p.2:J))=
     χ n*∑p∈n.divisorsAntidiagonal,(ď p.2:J):=by
    rw[fR];exact ĵ rfl λp E=>by rw[<-Ŵ,<-map_mul,<-iP,(Nat.mem_divisorsAntidiagonal.mp E).1]
  have c5:(∑p∈n.divisorsAntidiagonal,(ď p.2:J))=if n=1 then(1:J)else 0:=by
    have H:=ſ (λ (f:ArithmeticFunction ℤ)=>(f n:J)) lB
    simp only[jF,mU,ċ,jG,Int.cast_sum,jR,Int.cast_ite,oK,Int.cast_zero,Nat.cast_ite,Ŝ,km]at H
    refine(ĵ rfl λp E=> ?_).trans H
    have c7:p.1≠0:=λc9=>G (by rw[<-(Nat.mem_divisorsAntidiagonal.mp E).1,c9,ź])
    simp[c7]
  dsimp only;rw[c6,c5];split_ifs with H; · subst H;simp
  · simp
 rw[D];unfold LSeries;rw[tsum_eq_single 1]; · simp[P]
 ·intro n G;rcases Ž n 0 with rfl | c8
  · simp[P]
  · simp[P,c8,G]
lemma ϐ {N:ℕ} [ἅ N] (χ:ğ N)
  {σ:O} (G:1<σ) (t:O):
  ‖1/χ.LFunction ((σ:J)+I*(t:J))‖ <=σ/(σ-1):=by
 have D:1<((σ:J)+I*(t:J)).re:=by simp[G]
 have H:=ý χ D
 have C:χ.LFunction ((σ:J)+I*(t:J))≠0:=by
  intro c5;rw[c5,ź]at H;exact zero_ne_one H
 have E:1/χ.LFunction ((σ:J)+I*(t:J))=
    LSeries (λn=>χ n*(ď n:J)) ((σ:J)+I*(t:J)):=by
  rw[div_eq_iff C,mul_comm,H]
 rw[E]
 refine(Ò (λn=> ?_) G t).trans (ä G).2.2
 rw[ŷ]
 exact mul_le_one₀ (χ.norm_le_one n) (Ť _) (ô n)
lemma ß {N:ℕ} [ἅ N] (χ:ğ N)
  {σ:O} (G:1<σ) (t:O):
  ‖Â χ ((σ:J)+I*(t:J))‖ <=1/(σ-1)+1:=by
 have c6:1<((σ:J)+I*(t:J)).re:=by simp[G]
 have D:1<(σ:J).re:=by simp[G]
 refine le_trans ?_ (ϊ G)
 rw[Ã χ c6,Å D]
 have E:=ā D
 have C:lh (λn=>χ n*(Λ n:J)) ((σ:J)+I*(t:J)):=χ.LSeriesSummable_twist_vonMangoldt c6
 unfold LSeries
 rw[<-Ţ,reCLM.map_tsum E]
 refine(norm_tsum_le_tsum_norm C.norm).trans ?_
 refine C.norm.tsum_le_tsum (λn=> ?_) (reCLM.summable E)
 rcases Ž n 0 with rfl | H
 ·simp[P]
 ·have c5:(0:O)<(n:O):=Ļ (Į H)
  simp only[P,H,↓reduceIte,Ţ,Ÿ,ŷ,Ů,ħ ă,ĕ (Į H),ἇ,ů,Ἀ,I_re,ź,I_im,Ű,Ź,ż,Ż]
  have c7:((n:J)^(σ:J))=(((n:O)^σ:O):J):=by
    rw[<-ņ,š c5.le]
  rw[c7,<-Ũ,ů]
  exact Ē
    (Ĝ ă (χ.norm_le_one n))
    (ķ c5.le σ)
lemma Ϥ {z:J} (c7:1/2<=z.re) (c8:z.re<=2): ‖Ï z‖ <=10*(|z.im| +4)^2:=by
 have H:0<z.re:=by linarith
 have G:=Ú (a:=1) le_rfl H
 rw[ŏ]at G
 have E:‖∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-z-1)‖ <=2:=
  G.trans (by rw[div_le_iff₀ H];linarith)
 have c6:‖z‖ <=|z.im| +2:=by
  have h:=iT z
  rw[Ŭ H]at h;linarith
 have D:‖z-1‖ <=|z.im| +1:=by
  have h:=iT (z-1)
  simp only[ἆ,Ἁ,Ἃ,one_im,ż]at h
  have c5:|z.re-1| <=1:=ŭ ⟨by linarith,by linarith⟩
  linarith
 have C:‖(1:J)-z*∫t in Ioi (1:O),
    ((Á t:O):J)*(t:J)^(-z-1)‖ <=1+2*(|z.im| +2):=by
  calc _<=‖(1:J)‖ +‖z*∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-z-1)‖ :=norm_sub_le _ _
    _=1+‖z‖ *‖∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-z-1)‖ :=by
       rw[norm_one,ŷ]
    _<=1+(|z.im| +2)*2:=by gcongr
    _=1+2*(|z.im| +2):=by ring
 unfold Ï
 calc _<=‖(1:J)‖ +‖(z-1)*(1-z*∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-z-1))‖ :=norm_add_le _ _
  _=1+‖z-1‖ *‖1-z*∫t in Ioi (1:O),((Á t:O):J)*(t:J)^(-z-1)‖ :=by rw[norm_one,ŷ]
  _<=1+(|z.im| +1)*(1+2*(|z.im| +2)):=by gcongr
  _<=10*(|z.im| +4)^2:=by nlinarith[abs_nonneg z.im]
lemma ê {N:ℕ} (χ:ğ N) (H:χ^2=1) (n:ℕ):χ n=0\/χ n=1\/χ n=-1:=by
 by_cases ἱ:IsUnit (n:c2 N)
 ·right
  have G:(χ (n:c2 N))^2=1:=by
    have:=ſ (λ (ψ:ğ N)=>ψ (n:c2 N)) H
    rw[sq,gY,ka ἱ]at this
    simpa[sq]using this
  exact sq_eq_one_iff.mp G
 ·left;exact lZ _ ἱ
lemma ϧ {N:ℕ} (χ:ğ N) (H:χ^2=1) (n:ℕ):ŋ (χ n)=χ n:=by
 rcases ê χ H n with h | h | h<;>simp[h]
lemma Ϩ {f:J->J} {s d:J}
  (H:HasDerivAt f d (ŋ s)):
  HasDerivAt (λz=>ŋ (f (ŋ z))) (ŋ d) s:=by
 rw[hasDerivAt_iff_tendsto_slope_zero]at H⊢
 have E:as (λt:J=>ŋ ((ŋ t)⁻¹•
    (f (ŋ s+ŋ t)-f (ŋ s)))) (𝓝[≠] 0) (𝓝 (ŋ d)):=by
  have G:as (λt:J=>ŋ t) (𝓝[≠] 0) (𝓝[≠] 0):=by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
     (by simpa using(Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards[self_mem_nhdsWithin] with t C
    exact λD=>C (by simpa using ſ (ŋ) D)
  exact(Complex.continuous_conj.tendsto d).comp (H.comp G)
 refine E.congr' (Ģ λt=> ?_)
 simp only[smul_eq_mul,map_mul,map_inv₀,map_sub,map_add,oH]
lemma Ϛ {N:ℕ} [ἅ N] (χ:ğ N) (C:χ≠1) (c6:χ^2=1) (s:J):χ.LFunction (ŋ s)=ŋ (χ.LFunction s):=by
 set co:J->J:=λz=>ŋ (χ.LFunction (ŋ z))
 have D:Ľ co univ:=
  (show Differentiable J co from λz=>(Ϩ (Ĕ C (ŋ z)).hasDerivAt).differentiableAt).differentiableOn.analyticOnNhd isOpen_univ
 have c5:=D.eqOn_of_preconnected_of_eventuallyEq
  ((Ĕ C).differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ (2:J))
  (by filter_upwards[(isOpen_lt ļ ō).mem_nhds (by norm_num:(1:O)<(2:J).re)] with z E
      have H:1<(ŋ z).re:=by simpa using E
      dsimp only[co];rw[Ġ χ H,Ġ χ E];unfold LSeries
      rw[show ŋ (∑' n,P (λm=>χ m) (ŋ z) n)=conjCLE.toContinuousLinearMap (∑' n,P (λm=>χ m) (ŋ z) n) from rfl,conjCLE.toContinuousLinearMap.map_tsum (χ.LSeriesSummable_of_one_lt_re H)]
      refine tsum_congr λn=> ?_;rcases Ž n 0 with rfl | c7; · simp[P]
      simp only[P,c7,↓reduceIte,nB,oY,map_div₀,ϧ χ c6 n];congr 1
      have G:=cpow_conj (n:J) z (by rw[<-ņ,arg_ofReal_of_nonneg (ł n)];exact Real.pi_ne_zero.symm)
      rw[conj_natCast]at G;simpa using ſ (ŋ) G) (mem_univ s)
 simpa[co]using ſ (ŋ) c5
lemma ñ {q:ℕ} [ἅ q]
  (χ:ğ q) (c8:χ^2=1) {σ:O} (c9:1<σ) (t:O):
  0<=3*(Æ (σ:J)).re+4*(Â χ ((σ:J)+I*(t:J))).re+(Æ ((σ:J)+2*I*(t:J))).re:=by
 have h:=Ö c9 [(3,λ_=>1,0),(4,λn=>χ n,t),(1,λ_=>1,2*t)]
  (by intro p E n;simp only[ju,iQ,or_false]at E
      rcases E with rfl | rfl | rfl<;>simp[Ċ])
  λn G=>by
    simp only[Ő,ŝ,ő,Ş,Ż,ţ,Ź,neg_zero,ű,ἃ,Ἁ,ἄ]
    by_cases Ἰ:χ n=0
    ·have H:‖(n:J)^(-(I*((2*t:O):J)))‖ =1:=by rw[ĕ (Į G)];simp
     have:=(ŵ ((Ņ _).trans_eq H)).1
     simp only[Ἰ,ź,ἀ,Ź];linarith
    ·obtain⟨u,C⟩:IsUnit (n:c2 q):=by by_contra ἵ;exact Ἰ (χ.map_nonunit ἵ)
     set z:J:=χ n*(n:J)^(-(I*(t:J)))
     have D:(χ n)^2=1:=by
       have c5:(χ^2) n=(1:ğ q) n:=by rw[c8]
       rw[sq,gY,ka ⟨u,C⟩]at c5;rwa[sq]
     have H:‖(n:J)^(-(I*(t:J)))‖ =1:=by rw[ĕ (Į G)];simp
     have c6:‖z‖ =1:=by rw[ŷ,H,ἄ,<-C];exact χ.unit_norm_eq_one u
     have c7:(n:J)^(-(I*((2*t:O):J)))=z^2:=by
       dsimp only[z];rw[mul_pow,D,ἃ,sq,<-lO _ _ (ģ G)];congr 1;push_cast;ring
     rw[c7];linarith[ϟ c6]
 simp only[Ő,ŝ,ő,Ş,Ż,ἃ,ţ,Ź,Ż]at h
 rw[Å (by simpa),Ã χ (by simpa),
  Å (by simpa),
  show(σ:J)+2*I*(t:J)=(σ:J)+I*((2*t:O):J) by push_cast;ring]
 linarith
lemma ϛ {q:ℕ} [ἅ q]
  (χ:ğ q) (_hsq:χ^2=1) {σ:O} (G:1<σ):
  0<=(Æ (σ:J)).re+(Â χ (σ:J)).re:=by
 have h:=Ö G [(1,λ_=>1,0),(1,λn=>χ n,0)]
  (by intro p H n;simp only[ju,iQ,or_false]at H
      rcases H with rfl | rfl<;>simp[Ċ])
  λn _=>by
    simp only[Ő,ŝ,ő,Ş,Ż,ţ,Ź,neg_zero,ű,ἃ,ἄ,Ἁ]
    linarith[(ŵ ((Ņ _).trans (χ.norm_le_one n))).1]
 simp only[Ő,ŝ,ő,Ş,Ż,ἃ,ţ,Ź,Ż]at h
 rw[Å (by simpa),Ã χ (by simpa)];linarith
lemma ϭ {E C:ℕ} [ἅ E] [ἅ C] [ἅ (fG E C)]
  (H:ğ E) (G:ğ C)
  (c9:H^2=1) (cp:G^2=1) {σ:O} (cK:1<σ):
  0<=(Æ (σ:J)).re+(Â H (σ:J)).re+(Â G (σ:J)).re+(Â (x H G) (σ:J)).re:=by
 have h:=Ö cK
  [(1,λ_=>1,0),(1,λn=>H n,0),(1,λn=>G n,0),(1,λn=>(x H G) n,0)]
  (by intro p c5 n;simp only[ju,iQ,or_false]at c5
      rcases c5 with rfl | rfl | rfl | rfl<;>simp[Ċ])
  λn _=>by
    simp only[Ő,ŝ,ő,Ş,Ż,ţ,Ź,neg_zero,ű,ἃ,ἄ,Ἁ]
    have c8:(x H G) n=H n*G n:=by
     by_cases ἴ:fA n (fG E C)
     · obtain⟨u,c6⟩:=(ė n _).mpr ἴ
       dsimp only[x]
       rw[<-c6,gY,j5 H (ie E C) u,j5 G (gZ E C) u,c6,mz (ie E C),mz (gZ E C)]
     · rw[(x H G).map_nonunit (by rwa[ė])]
       have D:¬(fA n E/\fA n C):=
         λ ⟨h1,h2⟩=>ἴ ((h1.mul_right h2).coprime_dvd_right (kZ E C))
       rw[not_and_or]at D;rcases D with h | h
       · rw[H.map_nonunit (by rwa[ė]),ź]
       · rw[G.map_nonunit (by rwa[ė]),Ź]
    have c7:((x H G) n).re=(H n).re*(G n).re:=by
     rw[c8,Ἀ,(show(H n).im=0 by rcases ê H c9 n with h | h | h<;>simp[h]),(show(G n).im=0 by rcases ê G cp n with h | h | h<;>simp[h]),Ź,ż]
    have de:=(ŵ ((Ņ _).trans (H.norm_le_one n))).1
    have dk:=(ŵ ((Ņ _).trans (G.norm_le_one n))).1
    rw[c7];nlinarith
 simp only[Ő,ŝ,ő,Ş,Ż,ἃ,ţ,Ź,Ż]at h
 rw[Å (by simpa),Ã H (by simpa),
  Ã G (by simpa),Ã (x H G) (by simpa)]
 linarith
lemma Ϗ {H G:ℕ} [ἅ H] [ἅ G]
  (C:ğ H) (D:ğ G)
  (cK:C.IsPrimitive) (de:D.IsPrimitive) (c7:C^2=1) (dk:H≠G):
  x C D≠1:=by
 have:ἅ (fG H G):=⟨jH (c H) (c G)⟩
 intro dm
 set ϫ:=a (ie H G) C
 set E:=a (gZ H G) D
 have c5:ϫ^2=1:=by
  dsimp only[ϫ]
  rw[<-map_pow,c7,map_one]
 have c6:ϫ*E=1:=dm
 have c8:ϫ=E:=by
  calc ϫ=ϫ*1:=(ἄ _).symm
    _=ϫ*(ϫ*E):=by rw[c6]
    _=ϫ^2*E:=by rw[sq,Ŵ]
    _=E:=by rw[c5,ἃ]
 have c9:ϫ.conductor=H:=by
  rw[gy,cK]
 have cp:E.conductor=G:=by
  rw[gy,de]
 exact dk (by rw[<-c9,c8,cp])
def Ó:O:=max (8*Í) 80
lemma î:(80:O)<=Ó:=Š _ _
lemma ϱ:8*Í<=Ó:=Ŧ _ _
def È:O:=10*(604+20*V Ó)
lemma Ø:(6040:O)<=È:=by
 have H:0<=V Ó:=Ŀ (by linarith[î])
 unfold È;linarith
lemma ϴ {L:O} (c5:2<L):7+40*(V Ó+2*V È+5*L)<È*L/4:=by
 have H:0<È:=by linarith[Ø]
 have c6:V (1000:O)<=10:=by
  have C:(1000:O)<=(2:O)^(10:ℕ):=by norm_num
  have G:=ŀ (by norm_num:(0:O)<1000) C
  rw[ŗ]at G
  have de:V 2<1:=by linarith[jy]
  push_cast at G;linarith
 have cp:V È<=10+È/1000:=by
  have D:È=1000*(È/1000):=by ring
  rw[D,ŕ (by norm_num) (by positivity)]
  have cK:=Đ (show 0<È/1000 by positivity)
  linarith
 have E:0<=V Ó:=Ŀ (by linarith[î])
 have c7:7+40*(V Ó+2*V È+5*L)<=
    (807+40*V Ó)+(2/25:O)*È+200*L:=by
  linarith
 have c8:(807+40*V Ó)+(2/25:O)*È+200*L<
    (604+20*V Ó)*L+(1/25:O)*È*L:=by
  nlinarith[E,H]
 have c9:(604+20*V Ó)*L+(1/25:O)*È*L=
    (7/50:O)*È*L:=by
  unfold È;ring
 nlinarith[H,c5]
lemma ϯ {X:O} (H:1<=X):(1:O)<=Ó*È^2*X^5:=by
 have E:(1:O)<=Ó:=by linarith[î]
 have C:(1:O)<=È^2:=by have:=Ø;nlinarith
 have D:(1:O)<=X^5:=one_le_pow₀ H
 have G:(1:O)<=Ó*È^2:=by nlinarith
 nlinarith
lemma ϶{X:O} (ἲ:0<X):V (Ó*È^2*X^5)=V Ó+2*V È+5*V X:=by
 have ἰ:0<Ó:=by linarith[î]
 have ἱ:0<È:=by linarith[Ø]
 rw[ŕ (by positivity) (by positivity),
  ŕ ἰ.ne' (by positivity),ŗ,ŗ]
 push_cast;ring
abbrev ë (Q:ℕ) (T t:O):J:=((1+1/(È*V ((Q:O)*(T+4))):O):J)+I*(t:J)
abbrev ϲ (Q:ℕ) (T:O):O:=8*(V Ó+2*V È+5*V ((Q:O)*(T+4)))
lemma ϩ {Q:ℕ} (G:2<=Q) {T:O} (C:2<=T):2<V ((Q:O)*(T+4)):=by
 have E:(2:O)<=Q:=by exact_mod_cast G
 have H:rexp 2<(Q:O)*(T+4):=by
  have:=Ğ;rw[show(2:O)=1+1 by norm_num,ř];nlinarith[Ř 1]
 exact(Ŗ 2).symm.trans_lt (mV (Ř 2) H)
lemma Ç {N Q:ℕ} [ἅ N] (c9:2<=Q) (dv:N<=Q*Q)
  (χ:ğ N) (G:χ≠1) {T t:O} (dw:2<=T) (dK:|t| <=2*(T+1))
  {S:List J} (dt:S.Nodup) (cp:∀ρ∈S,ρ∈cg (ë Q T t) (1/4)/\χ.LFunction ρ=0):
  (Â χ (ë Q T t)).re<=ϲ Q T+(S.length:O)-(S.map (λρ=>(1/(ë Q T t-ρ)).re)).sum:=by
 set X:O:=(Q:O)*(T+4);set L:=V X;set δ:=1/(È*L);set σ:=1+δ;set H:=ë Q T t
 have dA:(2:O)<=Q:=by exact_mod_cast c9
 have dx:(12:O)<=X:=by dsimp [X];nlinarith
 have dB:=ϩ c9 dw;have dJ:=Ø
 have dq:0<δ:=by dsimp [δ];positivity
 have dC:δ<=1/4:=by dsimp [δ];rw[Ł (by positivity) (by norm_num)];nlinarith
 have C:H.re=σ:=by simp[H,ë,σ,δ,L,X]
 have D:χ.LFunction H≠0:=ĉ χ (.inl G) (by rw[C];dsimp [σ];linarith)
 have dr:∀z∈cg H (1/2),‖χ.LFunction z‖ <=(Ó*È^2*X^5)*‖χ.LFunction H‖ :=λz du=>by
  have dm:=é χ G (by dsimp [σ];linarith:1<σ) (by dsimp [σ];linarith:σ<=5/4) du
  have c5:=ϐ χ (by dsimp [σ];linarith:1<σ) t
  rw[show σ-1=δ by dsimp [σ];ring]at c5
  have cK:‖1/χ.LFunction H‖ <=2/δ:=c5.trans (Ē (by dsimp [σ];linarith) dq.le)
  have dD:(N:O)^2<=(Q:O)^4:=by
    have c6:(N:O)<=(Q:O)^2:=by simpa[sq]using(show(N:O)<=((Q*Q:ℕ):O) by exact_mod_cast dv)
    calc(N:O)^2<=((Q:O)^2)^2:=Ĺ (ł N) c6 2
     _=(Q:O)^4:=by ring
  have dE:(Q:O)^4*(T+4)<=X^4:=by
    have c6:=ē (one_le_pow₀ (by linarith:(1:O)<=T+4) (n:=3)) (by positivity:0<=(Q:O)^4*(T+4))
    linarith[show(Q:O)^4*(T+4)*(T+4)^3=X^4 by dsimp [X];ring]
  have dF:L<=X:=(Đ (by linarith)).trans (by linarith)
  have dG:4*Í<=Ó:=by linarith[ϱ,å]
  have de:Í*(4+|t|)*(N:O)^2*(2/δ)<=Ó*È^2*X^5:=by
    rw[show 2/δ=2*È*L by dsimp [δ];field_simp[(by linarith:L≠0)]]
    have dH:=å;have dI:0<=Ó:=by linarith[î]
    calc Í*(4+|t|)*(N:O)^2*(2*È*L)
       <=Í*(2*(T+4))*(Q:O)^4*(2*È*L):=by gcongr;linarith
     _=(4*Í)*È*((Q:O)^4*(T+4))*L:=by ring
     _<=Ó*È^2*X^4*X:=by gcongr;nlinarith
     _=Ó*È^2*X^5:=by ring
  refine(div_le_iff₀ (ĺ D)).mp ?_
  rw[<-Ÿ,show χ.LFunction z/χ.LFunction H=χ.LFunction z*(1/χ.LFunction H) by ring,ŷ]
  exact(Ū dm cK (Ť _) (by have:=å;positivity)).trans de
 have dk:=û (r:=1/4) (R:=1/2) (by norm_num) (by norm_num) (ϯ (by linarith))
  ((Ĕ G).differentiableOn.analyticOnNhd isOpen_univ|>.mono (subset_univ _))
  D dr (λρ _ ds=>by by_contra ἷ;push Not at ἷ;exact ĉ χ (.inl G) (by rw[C]at ἷ;dsimp [σ]at ἷ;linarith) ds)
  dt cp
 rw[show(2:O)/(1/4)=8 by norm_num,϶ (show 0<X by linarith)]at dk
 have dy:(S.map (λρ=>(1/(H-ρ)).re)).sum-(S.length:O)<=
    (S.map (λρ=>(1/(H-ρ)).re-(H-ρ).re/(1/2:O)^2)).sum:=by
  have dn:∀l:List J,(∀ρ∈l,ρ∈cg H (1/4))->
     (l.map (λρ=>(1/(H-ρ)).re)).sum-(l.length:O)<=
       (l.map (λρ=>(1/(H-ρ)).re-(H-ρ).re/(1/2:O)^2)).sum:=λl=>by
    induction l with
    | nil=>intro _;simp
    | cons a tl ih=>
     intro c8;simp only[Ő,ő,ng,gX,Ŝ]
     have c7:=c8 a (į ..);rw[Ň,ś]at c7
     have Ô:=(ŵ ((Ņ (a-H)).trans c7)).1
     rw[ἆ]at Ô
     have dz:(H-a).re/(1/2:O)^2<=1:=by rw[ἆ,show(1/2:O)^2=1/4 by norm_num];linarith
     linarith[ih λρ E=>c8 ρ (Ĥ a E)]
  exact dn S λρ E=>(cp ρ E).1
 unfold Â;dsimp [ϲ];linarith
lemma Ϝ {Q:ℕ} (de:2<=Q) {T γ:O} (dw:2<=T) (dI:|γ| <=T+1):(Æ (ë Q T (2*γ))).re<=ϲ Q T+(1/(È*V ((Q:O)*(T+4))))/((1/(È*V ((Q:O)*(T+4))))^2+4*γ^2):=by
 set X:O:=(Q:O)*(T+4);set L:=V X;set δ:=1/(È*L);set σ:=1+δ;set H:=ë Q T (2*γ)
 have dB:(2:O)<=Q:=by exact_mod_cast de
 have dy:(12:O)<=X:=by dsimp [X];nlinarith
 have dC:=ϩ de dw;have dG:=Ø
 have D:0<δ:=by dsimp [δ];positivity
 have dD:δ<=1/4:=by dsimp [δ];rw[Ł (by positivity) (by norm_num)];nlinarith
 have G:H.re=σ:=by simp[H,ë,σ,δ,L,X]
 have c5:H.im=2*γ:=by simp[H,ë]
 have C:H≠1:=λh=>by have:=ſ n h;rw[G,Ἁ]at this;dsimp [σ]at this;linarith
 have c6:B H≠0:=ć (by rw[G];dsimp [σ];linarith)
 have c8:Ï H≠0:=by rw[Ë (by rw[G];dsimp [σ];linarith) C];exact mul_ne_zero (Ń C) c6
 have du:Ľ Ï (cg H (1/2)):=
  (ϡ.analyticOnNhd (isOpen_lt ļ ō)).mono λz E=>by
    rw[Ň,ś]at E
    have:=(ŵ ((Ņ (z-H)).trans E)).1
    rw[ἆ,G]at this;change 0<z.re;dsimp [σ]at this;linarith
 have dv:∀z∈cg H (1/2),‖Ï z‖ <=(Ó*È^2*X^5)*‖Ï H‖ :=λz E=>by
  rw[Ň,ś]at E
  have Ô:=ŵ ((Ņ (z-H)).trans E)
  have c9:=ŵ ((j6 (z-H)).trans E)
  rw[ἆ,G]at Ô;rw[Ἃ,c5]at c9
  have dr:|z.im| +4<=2*(T+4):=by
    have dH:|z.im| <=|2*γ| +|z.im-2*γ| :=by simpa[add_sub_cancel]using abs_add_le (2*γ) (z.im-2*γ)
    have dE:|2*γ| =2*|γ| :=by rw[abs_mul,Ŭ two_pos]
    linarith[ŭ c9]
  have ds:‖Ï z‖ <=40*(T+4)^2:=by
    have:=Ϥ (by dsimp [σ]at Ô;linarith:1/2<=z.re) (by dsimp [σ]at Ô;linarith:z.re<=2)
    linarith[Ĺ (by positivity) dr 2,show 10*(2*(T+4))^2=40*(T+4)^2 by ring]
  have dk:‖1/B H‖ <=2/δ:=by
    have h:=ø (show 1<σ by dsimp [σ];linarith) (2*γ)
    rw[show σ-1=δ by dsimp [σ];ring]at h
    exact(h.2.1.trans h.2.2).trans (Ē (by dsimp [σ];linarith) D.le)
  have dm:‖1/(H-1)‖ <=1/δ:=by
    rw[Ÿ,norm_one];refine one_div_le_one_div_of_le D ?_
    have:=Ņ (H-1)
    rwa[ἆ,G,Ἁ,show σ-1=δ by dsimp [σ];ring,Ŭ D]at this
  have dn:‖1/Ï H‖ <=2/δ^2:=by
    rw[Ë (by rw[G];dsimp [σ];linarith) C,
     show(1:J)/((H-1)*B H)=(1/(H-1))*(1/B H) by rw[div_mul_div_comm,ἃ],ŷ]
    exact(Ū dm dk (Ť _) (by positivity)).trans_eq (by ring)
  have dq:40*(T+4)^2*(2/δ^2)<=Ó*È^2*X^5:=by
    rw[show 2/δ^2=2*È^2*L^2 by dsimp [δ];field_simp[(by linarith:L≠0)]]
    have dF:(T+4)^2<=X^2:=Ĺ (by linarith) (by dsimp [X];nlinarith) 2
    have dz:L^2<=X^2:=Ĺ (by linarith) ((Đ (by linarith)).trans (by linarith)) 2
    have dA:X^4<=X^5:=by linarith[ē (show(1:O)<=X by linarith) (by positivity:0<=X^4),show X^4*X=X^5 by ring]
    have:=î
    calc 40*(T+4)^2*(2*È^2*L^2)=80*È^2*((T+4)^2*L^2):=by ring
     _<=Ó*È^2*(X^2*X^2):=by gcongr
     _=Ó*È^2*X^4:=by ring
     _<=Ó*È^2*X^5:=by gcongr
  refine(div_le_iff₀ (ĺ c8)).mp ?_
  rw[<-Ÿ,show Ï z/Ï H=Ï z*(1/Ï H) by ring,ŷ]
  exact(Ū ds dn (Ť _) (by positivity)).trans dq
 have c7:=û (r:=1/4) (R:=1/2) (S:=[]) (by norm_num) (by norm_num) (ϯ (by linarith)) du c8 dv
  (λρ _ cK=>by
    by_contra ἶ;push Not at ἶ;rw[G]at ἶ
    have cp:ρ≠1:=λh=>by have:=ſ n h;simp at this;dsimp [σ]at ἶ;linarith
    rw[Ë (by dsimp [σ]at ἶ;linarith) cp]at cK
    exact mul_ne_zero (Ń cp) (ć (by dsimp [σ]at ἶ;linarith)) cK)
  lJ (by simp)
 simp only[ŝ,Ş,ż]at c7
 rw[show(2:O)/(1/4)=8 by norm_num,϶ (show 0<X by linarith)]at c7
 have dt:=ſ n (ϔ (by rw[G];dsimp [σ];linarith) C c6)
 rw[ἆ]at dt
 have dx:(1/(H-1)).re=δ/(δ^2+4*γ^2):=by
  rw[ἁ,Ἂ,Ŕ,ἆ,G,Ἁ,Ἃ,c5,one_im,ż,show σ-1=δ by dsimp [σ];ring];ring
 unfold Æ ü at*;dsimp [ϲ];linarith
def Ý:O:=1/(15*È)
lemma þ:0<Ý:=by unfold Ý;have:=Ø;positivity
lemma ϥ:Ý<=1/4:=by unfold Ý;rw[Ł (by linarith[Ø]) (by norm_num)];linarith[Ø]
lemma ϣ {Q:ℕ} (c5:2<=Q) {T:O} (c6:2<=T):
  let L:=V ((Q:O)*(T+4));let δ:=1/(È*L)
  2<L/\0<δ/\δ<=1/16/\Ý/L=δ/15/\(Æ ((1+δ:O):J)).re<=1/δ+1/\
  7+5*ϲ Q T<(1/δ)/4/\0<=ϲ Q T:=by
 set L:=V ((Q:O)*(T+4));set δ:=1/(È*L)
 have H:=ϩ c5 c6;have c7:=Ø
 have C:0<δ:=by dsimp [δ];positivity
 have E:=ϴ H
 rw[show È*L=1/δ by dsimp [δ];field_simp[(by linarith:L≠0)]]at E
 have G:7+5*ϲ Q T<(1/δ)/4:=by linarith
 have D:0<=ϲ Q T:=by linarith[Ŀ (by linarith[î]:(1:O)<=Ó),Ŀ (by linarith:(1:O)<=È)]
 exact⟨H,C,by rw[Ł (by positivity) (by norm_num)];nlinarith,
  by unfold Ý;field_simp[(by linarith:L≠0)],
  by have:=ϊ (show 1<1+δ by linarith);rwa[show 1+δ-1=δ by ring]at this,G,D⟩
lemma ϕ {δ β γ:O} (C:0<δ) (E:δ<=1/16) (D:1-β<=δ/15) (c5:β<1) (s:J) (H:s.re=β) (G:s.im=γ):s∈cg (((1+δ:O):J)+I*(γ:J)) (1/4)/\(1/((((1+δ:O):J)+I*(γ:J))-s)).re=1/(1+δ-β)/\15/(16*δ)<=1/(1+δ-β):=by
 refine⟨?_,?_,by rw[Ł (by positivity) (by linarith)];linarith⟩
 ·rw[Ň,ś,show s-(((1+δ:O):J)+I*(γ:J))=(((β-(1+δ):O):J)) from ť (by simp[H]) (by simp[G]),
    Ů,ĸ,abs_of_neg (by linarith)];linarith
 ·rw[show(((1+δ:O):J)+I*(γ:J))-s=(((1+δ-β:O):J)) from ť (by simp[H]) (by simp[G]),<-ũ,<-Ũ,ů]
lemma ϑ {d Q:ℕ} [ἅ d] (H:2<=Q) (dk:d<=Q)
  (χ:ğ d) (c5:χ≠1) (dm:χ^2≠1) {T:O} (G:2<=T)
  {s:J} (Ô:1-Ý/V ((Q:O)*(T+4))<=s.re) (dt:|s.im| <=T+1):
  χ.LFunction s≠0:=λD=>by
 have c6:s.re<1:=by by_contra h;exact ĉ χ (.inl c5) (ų h) D
 obtain⟨_,cK,c8,du,dr,dq,_⟩:=ϣ H G
 set L:=V ((Q:O)*(T+4));set δ:=1/(È*L)
 obtain⟨c9,de,ds⟩:=ϕ cK c8 (by linarith) c6 s rfl rfl
 have E:=dk.trans (jI Q)
 have C:=Ç H E χ c5 G (by linarith[abs_nonneg s.im]:|s.im| <=2*(T+1)) (S:=[s]) (iH s)
  (λρ dn=>by rcases ĝ dn with rfl;exact⟨c9,D⟩)
 have cp:=Ç H E (χ^2) dm G (by rw[abs_mul,Ŭ two_pos];linarith:|2*s.im| <=2*(T+1)) (S:=[]) lJ (by simp)
 simp only[o3,ő,Ş,nC,km,Ŝ,Ż,ż,zero_add]at C cp
 rw[de]at C
 have c7:=ç χ (show 1<1+δ by linarith) s.im
 rw[show((1+δ:O):J)+2*I*(s.im:J)=ë Q T (2*s.im) by dsimp [ë,δ,L];push_cast;ring]at c7
 have:15/(4*δ)<13/(4*δ):=by linarith[show 4*(15/(16*δ))=15/(4*δ) by ring,show 3*(1/δ)+(1/δ)/4=13/(4*δ) by ring]
 rw[div_lt_div_iff₀ (by positivity) (by positivity)]at this;linarith
lemma á {d Q:ℕ} [ἅ d] (E:2<=Q) (dy:d<=Q)
  (χ:ğ d) (C:χ≠1) (c5:χ^2=1) {T:O} (D:2<=T)
  {s:J} (Ô:1-Ý/V ((Q:O)*(T+4))<=s.re) (dz:|s.im| <=T+1) (dn:s.im≠0):
  χ.LFunction s≠0:=λH=>by
 have cK:s.re<1:=by by_contra h;exact ĉ χ (.inl C) (ų h) H
 obtain⟨_,dw,dk,dK,dH,dE,dI⟩:=ϣ E D
 set L:=V ((Q:O)*(T+4));set δ:=1/(È*L);set σ:=1+δ
 have c7:=dy.trans (jI Q)
 by_cases ὏:δ/2< |s.im|
 ·obtain⟨dm,dx,dJ⟩:=ϕ dw dk (by linarith) cK s rfl rfl
  have c9:=Ç E c7 χ C D (by linarith[abs_nonneg s.im]:|s.im| <=2*(T+1)) (S:=[s]) (iH s)
    (λρ G=>by rcases ĝ G with rfl;exact⟨dm,H⟩)
  simp only[o3,ő,Ş,nC,Ż,zero_add]at c9
  rw[dx]at c9
  have dF:=Ϝ E D dz
  have dB:δ/(δ^2+4*s.im^2)<=1/(2*δ):=by
    have c6:(δ/2)^2< |s.im| ^2:=by nlinarith
    rw[sq_abs]at c6;rw[Ł (by positivity) (by positivity)];linarith
  have de:=ñ χ c5 (show 1<σ by dsimp [σ];linarith) s.im
  rw[show(σ:J)+2*I*(s.im:J)=ë Q T (2*s.im) by dsimp [ë,σ,δ,L];push_cast;ring]at de
  linarith[show 4*(15/(16*δ))=15/(4*δ) by ring,show 3*(1/δ)+1/(2*δ)+(1/δ)/4=15/(4*δ) by ring]
 ·push Not at ὏
  have dq:χ.LFunction (ŋ s)=0:=by rw[Ϛ χ C c5 s,H,map_zero]
  have dr:s≠ŋ s:=λh=>dn (by have:=ſ qe h;simp only[conj_im]at this;linarith)
  have cp:‖s-(σ:J)‖ <=1/4:=(iT _).trans (by
    simp only[ἆ,ů,Ἃ,Ű,ż]
    rw[abs_of_neg (by dsimp [σ];linarith)];dsimp [σ];linarith)
  have ds:s∈cg (ë Q T 0) (1/4):=by simpa[ë,σ,δ,L,Ň,ś]using cp
  have dt:ŋ s∈cg (ë Q T 0) (1/4):=by
    rw[Ň,ś,show ŋ s-ë Q T 0=ŋ (s-(σ:J)) by simp[ë,σ,δ,L],mZ];exact cp
  have c8:=Ç E c7 χ C D (t:=0) (by simp;linarith) (S:=[s,ŋ s])
    (by simp[dr]) (λρ G=>by
     simp only[ju,iQ,or_false]at G
     rcases G with rfl | rfl
     · exact⟨ds,H⟩
     · exact⟨dt,dq⟩)
  simp only[ë,ţ,Ź,Ż,Ő,ŝ,ő,Ş,ng,List.length_nil,gX,Ŝ,zero_add]at c8
  have dC:=ϛ χ c5 (show 1<σ by dsimp [σ];linarith)
  have du:(1/((σ:J)-s)).re=(σ-s.re)/((σ-s.re)^2+s.im^2):=by rw[ἁ,Ἂ,Ŕ];simp;ring
  have dv:(1/((σ:J)-ŋ s)).re=(σ-s.re)/((σ-s.re)^2+s.im^2):=by rw[ἁ,Ἂ,Ŕ];simp;ring
  rw[show(((1+1/(È*V ((Q:O)*(T+4))):O):J))=(σ:J) from rfl,du,dv]at c8
  have dD:s.im^2<=(1/4:O)*δ^2:=by
    have c6:|s.im| ^2<=(δ/2)^2:=by nlinarith[abs_nonneg s.im]
    rw[sq_abs]at c6;linarith
  have dA:(σ-s.re)^2+s.im^2<=(1249/900:O)*δ^2:=by
    have:(σ-s.re)^2<=((16/15:O)*δ)^2:=by dsimp [σ];nlinarith
    linarith[show((16/15:O)*δ)^2+(1/4:O)*δ^2=(1249/900:O)*δ^2 by ring]
  have dG:5/(4*δ)<=2*(σ-s.re)/((σ-s.re)^2+s.im^2):=by
    rw[Ł (by positivity) (by dsimp [σ];positivity)];dsimp [σ];nlinarith
  linarith[show(σ-s.re)/((σ-s.re)^2+s.im^2)+(σ-s.re)/((σ-s.re)^2+s.im^2)=2*(σ-s.re)/((σ-s.re)^2+s.im^2) by ring,
    show 1/δ+(1/δ)/4=5/(4*δ) by ring]
lemma ÿ {H G Q:ℕ} [ἅ H] [ἅ G]
  (c6:2<=Q) (dm:H<=Q) (dn:G<=Q) (dE:H≠G)
  (E:ğ H) (dF:E.IsPrimitive) (ds:E≠1) (dq:E^2=1)
  (C:ğ G) (dG:C.IsPrimitive) (dt:C≠1) (dz:C^2=1)
  {T:O} (c7:2<=T) {D c5:O}
  (dN:1-Ý/V ((Q:O)*(T+4))<=D) (du:E.LFunction (D:J)=0)
  (dO:1-Ý/V ((Q:O)*(T+4))<=c5) (dv:C.LFunction (c5:J)=0):False:=by
 have:ἅ (fG H G):=⟨jH (c H) (c G)⟩
 have dw:D<1:=by by_contra h;exact ĉ E (.inl ds) (by simpa using ų h) du
 have dx:c5<1:=by by_contra h;exact ĉ C (.inl dt) (by simpa using ų h) dv
 obtain⟨_,dr,dk,dP,dJ,dI,dK⟩:=ϣ c6 c7
 set L:=V ((Q:O)*(T+4));set δ:=1/(È*L)
 obtain⟨dA,dB,dL⟩:=ϕ (γ:=0) dr dk (by linarith) dw (D:J) (by simp) (by simp)
 obtain⟨dC,dD,dM⟩:=ϕ (γ:=0) dr dk (by linarith) dx (c5:J) (by simp) (by simp)
 have c8:|(0:O)| <=2*(T+1):=by simp;linarith
 have c9:=Ç c6 (dm.trans (jI Q)) E ds c7 c8 (S:=[(D:J)]) (iH _)
  (λρ cK=>by rcases ĝ cK with rfl;exact⟨dA,du⟩)
 have cp:=Ç c6 (dn.trans (jI Q)) C dt c7 c8 (S:=[(c5:J)]) (iH _)
  (λρ cK=>by rcases ĝ cK with rfl;exact⟨dC,dv⟩)
 have dy:fG H G<=Q*Q:=(ix (gN (ū H) (ū G)) (kZ H G)).trans (gF dm dn)
 have de:=Ç c6 dy (x E C) (Ϗ E C dF dG dq dE) c7 c8 (S:=[]) lJ (by simp)
 simp only[o3,ő,Ş,nC,km,Ŝ,Ż,ż,zero_add]at c9 cp de
 rw[dB]at c9;rw[dD]at cp
 simp only[ë,ţ,Ź,Ż]at c9 cp de
 have dH:=ϭ E C dq dz (show 1<1+δ by linarith)
 have:15/(8*δ)<5/(4*δ):=by
  linarith[show 15/(16*δ)+15/(16*δ)=15/(8*δ) by ring,show 1/δ+(1/δ)/4=5/(4*δ) by ring]
 rw[div_lt_div_iff₀ (by positivity) (by positivity)]at this;linarith
lemma Ϫ {Q:ℕ} (G:2<=Q) {T:O} (E:2<=T): ∃B:ℕ,(B=1\/B.Prime)/\B<=Q/\ ∀d:ℕ,[ἅ d]->1<=d->d<=Q->fA d B-> ∀χ:ğ d,χ.IsPrimitive->χ≠1-> ∀s:J,1-Ý/V ((Q:O)*(T+4))<=s.re->|s.im| <=T+1->χ.LFunction s≠0:=by
 by_cases ἴ:∃d:ℕ,∃(_:ἅ d),1<=d/\d<=Q/\
    ∃χ:ğ d,χ.IsPrimitive/\χ≠1/\χ^2=1/\ ∃β:O,1-Ý/V ((Q:O)*(T+4))<=β/\χ.LFunction (β:J)=0
 ·obtain⟨H,_,_,D,dk,c8,c5,c6,dn,c9,cp⟩:=ἴ
  have dm:1<H:=by
    by_contra h
    have de:H=1:=by have:=ū H;omega
    subst de;exact c5 (gI _ _)
  refine⟨H.minFac,iE (nh (by omega)),(Nat.minFac_le (by omega)).trans D,λd _ _ hdQ hcop χ hp hχ s Ô him=> ?_⟩
  by_cases ἰ:χ^2=1
  · by_cases ἱ:s.im=0
    ·intro C
     have c7:H≠d:=λcK=>by
       subst cK;exact absurd ((Nat.Coprime.gcd_eq_one hcop)▸o4 (Nat.minFac_dvd H) dvd_rfl) (Nat.Prime.not_dvd_one (nh (by omega)))
     exact ÿ G D hdQ c7 dk c8 c5 c6 χ hp hχ ἰ E c9 cp Ô (by rw[show(s.re:J)=s from ť (by simp) (by simp[ἱ])];exact C)
    ·exact á G hdQ χ hχ ἰ E Ô him ἱ
  · exact ϑ G hdQ χ hχ ἰ E Ô him
 ·refine⟨1,gE rfl,by omega,λd _ hd1 hdQ _ χ hp hχ s Ô him=> ?_⟩
  by_cases ἰ:χ^2=1
  · by_cases ἱ:s.im=0
    ·intro C;exact ἴ ⟨d,inferInstance,hd1,hdQ,χ,hp,hχ,ἰ,s.re,Ô,by rw[show(s.re:J)=s from ť (by simp) (by simp[ἱ])];exact C⟩
    ·exact á G hdQ χ hχ ἰ E Ô him ἱ
  · exact ϑ G hdQ χ hχ ἰ E Ô him
def Ä:O:=Ý/16
lemma Ù:0<Ä:=by unfold Ä;have:=þ;positivity
def ï:O:=max (1/Ä+1) ((64/Ý)*(V (4*Í*(8/Ý))+4))
lemma Ϯ:0<ï:=lt_of_lt_of_le (by have:=Ù;positivity) (Ŧ _ _)
lemma Ϟ {d Q:ℕ} [ἅ d] (de:2<=Q) (dw:d<=Q)
  (χ:ğ d) (dk:χ≠1) {T:O} (dy:2<=T)
  (cK:∀z:J,1-Ý/V ((Q:O)*(T+4))<=z.re->|z.im| <=T+1->χ.LFunction z≠0)
  {s:J} (dz:1-Ä/V ((Q:O)*(T+4))<=s.re) (dM:|s.im| <=T):
  χ.LFunction s≠0/\‖deriv χ.LFunction s/χ.LFunction s‖ <=ï*(V ((Q:O)*(T+4)))^2:=by
 set X:O:=(Q:O)*(T+4);set L:=V X
 have dF:(2:O)<=Q:=by exact_mod_cast de
 have dA:(12:O)<=X:=by dsimp [X];nlinarith
 have dG:=ϩ de dy
 refine⟨cK s (by linarith[Ē (show Ä<=Ý by unfold Ä;linarith[þ]) (by linarith:0<=L)]) (by linarith),?_⟩
 by_cases ὏:1+Ä/L<=s.re
 ·have D:=ß χ (by linarith[ἂ Ù (by linarith:0<L)]:1<s.re) s.im
  rw[show(s.re:J)+I*(s.im:J)=s from ť (by simp) (by simp)]at D
  unfold Â at D;rw[neg_div,norm_neg]at D
  have dN:1/(s.re-1)<=(1/Ä)*L:=by
    have dx:=đ (show Ä/L<=s.re-1 by linarith) (by linarith:0<=L)
    rw[div_mul_cancel₀ _ (by linarith:L≠0)]at dx
    rw[show(1/Ä)*L=L/Ä by ring,Ł (by linarith[ἂ Ù (by linarith:0<L)]) Ù];linarith
  have:=ē (show L<=L^2 by nlinarith) (show 0<=1/Ä by have:=Ù;positivity)
  exact(by nlinarith:‖deriv χ.LFunction s/χ.LFunction s‖ <=(1/Ä+1)*L^2).trans (đ (Ŧ _ _) (Ų L))
 ·push Not at ὏
  set η:O:=Ý/(8*L);set H:J:=((1+η:O):J)+I*(s.im:J)
  have ds:0<η:=by dsimp [η];have:=þ;positivity
  have dB:η<=1/32:=by dsimp [η];rw[Ł (by positivity) (by norm_num)];linarith[ϥ]
  have C:∀z∈S H (5*η),χ.LFunction z≠0:=λz G=>by
    rw[Ŷ,ś]at G
    have Ô:=ŵ ((Ņ (z-H)).trans G.le)
    have c6:=ŵ ((j6 (z-H)).trans G.le)
    simp only[ἆ,Ἃ,H,ἇ,ů,Ἀ,I_re,ź,I_im,Ű,Ź,sub_self,Ż,add_im,mul_im,ἃ,zero_add]at Ô c6
    have dH:4*η<=Ý/L:=by dsimp [η];rw[show 4*(Ý/(8*L))=Ý/(2*L) by ring,Ł (by positivity) (by linarith)];nlinarith[þ]
    have dC:|z.im| <=|s.im| +|z.im-s.im| :=by simpa[add_sub_cancel]using abs_add_le s.im (z.im-s.im)
    exact cK z (by linarith) (by linarith[ŭ c6])
  obtain⟨Log,du,cp,dv⟩:=í (by positivity:0<5*η) (Ĕ dk).differentiableOn C
  have c7:cg H (4*η)⊆S H (5*η):=closedBall_subset_ball (by linarith)
  set E:O:=(V (4*Í*(8/Ý))+4)*L
  have dm:∀z∈cg H (4*η),(Log z).re<=E:=λz G=>by
    have c8:=c7 G
    have dn:=é χ dk (by linarith:1<1+η) (by linarith:1+η<=5/4) (Č (by linarith) G)
    have dq:‖1/χ.LFunction H‖ <=2/η:=by
     have h:=ϐ χ (by linarith:1<1+η) s.im;rw[show(1+η)-1=η by ring]at h
     exact h.trans (Ē (by linarith) ds.le)
    have dr:‖χ.LFunction z/χ.LFunction H‖ <=(4*Í*(8/Ý))*X^4:=by
     rw[show χ.LFunction z/χ.LFunction H=χ.LFunction z*(1/χ.LFunction H) by ring,ŷ]
     have dI:4+|s.im| <=T+4:=by linarith
     have dJ:(d:O)^2<=(Q:O)^2:=Ĺ (ł d) (by exact_mod_cast dw) 2
     have dD:(Q:O)^2*(T+4)<=X^3:=by
       dsimp [X];linarith[ē (show(1:O)<=(Q:O)*(T+4)^2 by nlinarith) (by positivity:0<=(Q:O)^2*(T+4)),
         show(Q:O)^2*(T+4)*((Q:O)*(T+4)^2)=((Q:O)*(T+4))^3 by ring]
     have dK:L<=X:=(Đ (by linarith)).trans (by linarith)
     have c5:=å;have dL:=þ
     calc‖χ.LFunction z‖ *‖1/χ.LFunction H‖ <=(Í*(4+|s.im|)*(d:O)^2)*(2/η):=Ū dn dq (Ť _) (by positivity)
       _<=(Í*(T+4)*(Q:O)^2)*(2*(8/Ý)*L):=by rw[show 2/η=2*(8/Ý)*L by dsimp [η];field_simp[(by linarith:L≠0),þ.ne']];gcongr
       _=(2*Í*(8/Ý))*((Q:O)^2*(T+4))*L:=by ring
       _<=(4*Í*(8/Ý))*X^3*X:=by gcongr;nlinarith[show 0<8/Ý by positivity]
       _=(4*Í*(8/Ý))*X^4:=by ring
    have c9:=ŀ (by rw[Ÿ];exact ἂ (ĺ (C z c8)) (ĺ (C H (jv (by positivity))))) dr
    rw[<-dv z c8,nJ,Ŗ,ŕ (by have:=å;have:=þ;positivity) (by positivity),ŗ]at c9
    push_cast at c9
    have dE:0<=V (4*Í*(8/Ý)):=Ŀ (by have:=å;have:1<=8/Ý:=(one_le_div þ).mpr (by linarith[ϥ]);nlinarith)
    dsimp [E,L];nlinarith
  have dt:‖s-H‖ <=2*η:=by
    rw[show s-H=(((s.re-(1+η):O):J)) from ť (by simp[H]) (by simp[H]),Ů,ĸ,abs_le]
    have:Ä/L=η/2:=by unfold Ä;dsimp [η];ring
    constructor<;>linarith
  have c5:=ϝ (by positivity:0<4*η) (by linarith:2*η<4*η) (λz G=>(cp z (c7 G)).differentiableAt.differentiableWithinAt) dm dt
  rw[(cp s (by rw[Ŷ,ś];linarith)).deriv,du,ἀ,ż,
    show 8*(4*η)/(4*η-2*η)^2*E=((64/Ý)*(V (4*Í*(8/Ý))+4))*L^2 by dsimp [E,η];field_simp[(by linarith:L≠0),þ.ne'];ring]at c5
  exact c5.trans (đ (Š _ _) (Ų L))
abbrev É (c t:O):J:=(c:J)+I*t
abbrev Ϸ (s:J):J:=(s*(s+1))⁻¹
abbrev ϫ {q:ℕ} (χ:ğ q) (Y:O):J:= ∑k∈ŧ 1 ⌊Y⌋₊,(Ĉ k:J)*χ k*((Y:J)-k)
lemma ύ (c t:O):(É c t).re=c:=by simp[É]
lemma ϻ (c t:O):(É c t).im=t:=by simp[É]
lemma ἠ {c:O} (H:0<c) (t:O):É c t≠0:=λe=>by have:=ſ n e;rw[ύ]at this;simp at this;linarith
lemma ϸ {c:O} (H:0<c) (t:O):É c t+1≠0:=λe=>by have:=ſ n e;simp[É]at this;linarith
lemma ἣ {c:O} (C:0<c) (t:O):‖Ϸ (É c t)‖ <=(c^2+t^2)⁻¹:=by
 rw[Ϸ,norm_inv,ŷ]
 have E:c^2+t^2=‖É c t‖ ^2:=by rw[la,Ŕ,ύ,ϻ,sq,sq]
 have G:‖É c t‖ <=‖É c t+1‖ :=by
  rw[<-sq_le_sq₀ (Ť _) (Ť _),la,la,Ŕ,Ŕ];simp[É];nlinarith
 have H:=ĺ (ἠ C t)
 rw[inv_le_inv₀ (mul_pos H (H.trans_le G)) (by positivity),E,sq];exact ē G H.le
lemma Ϲ {c:O} (H:0<c):R (λt:O=>(c^2+t^2)⁻¹):=
 ((integrable_inv_one_add_sq.comp_div H.ne').const_mul (c^2)⁻¹).congr (Ģ λ_=>by field_simp[H.ne'])
lemma ἥ {c y:O} (G:0<c) (H:0<y):(1/(2*π:J))*∫t:O,(y:J)^É c t*Ϸ (É c t)=if 1<=y then 1-(y:J)⁻¹ else 0:=by
 let h:O->J:=λu=>if 0<=u then cexp (-(c:J)*u)-cexp (-((c:J)+1)*u)else 0
 have c9:Continuous h:=pP (by fun_prop) ļ ļ continuous_id λ_ e=>by simp[<-e]
 have cp:R h:=by
  rw[show h=(Ici (0:O)).indicator (λu:O=>cexp (-(c:J)*u)-cexp (-((c:J)+1)*u)) by ext;simp[h,fU,mem_Ici],integrable_indicator_iff measurableSet_Ici,integrableOn_Ici_iff_integrableOn_Ioi]
  exact(Ć (a:=-(c:J)) (by simpa) 0).sub (Ć (a:=-((c:J)+1)) (by simp;linarith) 0)
 have C:∀ξ:O,𝓕 h ξ=Ϸ (É c (2*π*ξ)):=λξ=>by
  rw[Real.fourier_eq']
  have cK:(λv:O=>cexp (↑(-2*π*inner O v ξ)*I)•h v)=
     (Ici (0:O)).indicator (λv:O=>cexp (-É c (2*π*ξ)*v)-cexp (-(É c (2*π*ξ)+1)*v)):=by
    ext v;by_cases ἶ:0<=v
    ·simp only[h,É,ἶ,↓reduceIte,z (mem_Ici.mpr ἶ),smul_eq_mul,ma,conj_trivial,mul_sub,<-ľ]
     congr 1<;>(congr 1;push_cast;ring)
    ·simp[h,ἶ]
  have c5:(-É c (2*π*ξ)).re<0:=by simp[É];linarith
  have c6:(-(É c (2*π*ξ)+1)).re<0:=by simp[É];linarith
  rw[cK,gm measurableSet_Ici,integral_Ici_eq_integral_Ioi,oW (Ć c5 0) (Ć c6 0),integral_exp_mul_complex_Ioi c5 0,integral_exp_mul_complex_Ioi c6 0]
  simp only[ţ,Ź,Ķ,div_neg,neg_div,neg_neg]
  rw[div_sub_div _ _ (ἠ G _) (ϸ G _),ἃ,ἄ,show É c (2*π*ξ)+1-É c (2*π*ξ)=1 by ring,ἁ]
 have c7:R (𝓕 h):=
  ((Ϲ G).comp_mul_left' (by positivity:(2*π)≠0)).mono'
    (show Continuous (𝓕 h) by rw[show 𝓕 h=_ from funext C];exact Continuous.inv₀ (by fun_prop) λξ=>mul_ne_zero (ἠ G _) (ϸ G _)).aestronglyMeasurable
    (Ģ λξ=>by rw[C];exact ἣ G _)
 have E:=congr_fun (c9.fourierInv_fourier_eq cp c7) (V y)
 rw[Real.fourierInv_eq']at E;simp_rw[C,smul_eq_mul,ma,conj_trivial]at E
 have D:=Measure.integral_comp_mul_left (g:=λt:O=>cexp (↑(V y*t)*I)*Ϸ (É c t)) (a:=2*π)
 rw[Ŭ (by positivity:(0:O)<(2*π)⁻¹)]at D
 rw[show(λξ:O=>cexp (↑(2*π*(V y*ξ))*I)*Ϸ (É c (2*π*ξ)))=
    λξ:O=>cexp (↑(V y*(2*π*ξ))*I)*Ϸ (É c (2*π*ξ)) by ext ξ;rw[show 2*π*(V y*ξ)=V y*(2*π*ξ) by ring],D]at E
 have c8:(y:J)^(c:J)*((2*π)⁻¹•∫t:O,cexp (↑(V y*t)*I)*Ϸ (É c t))=
    (1/(2*π:J))*∫t:O,(y:J)^É c t*Ϸ (É c t):=by
  rw[real_smul,<-Ŵ,mul_comm ((y:J)^(c:J)),Ŵ,<-gB]
  simp only[ἁ,ofReal_inv,j2,o5]
  congr 1;refine hE (Ģ λt=> ?_)
  dsimp only;rw[<-Ŵ];congr 1
  rw[Ħ (ĭ H.ne'),Ħ (ĭ H.ne'),<-ľ,<-j4 H.le];congr 1;dsimp [É];ring
 rw[<-c8,E];dsimp only[h]
 by_cases ἱ:1<=y
 ·simp only[ἱ,Ŀ ἱ,↓reduceIte,mul_sub]
  rw[Ħ (ĭ H.ne'),<-j4 H.le,<-ľ,<-ľ,show(V y:J)*c+-(c:J)*V y=0 by ring,
    show(V y:J)*c+-((c:J)+1)*V y=-(V y:J) by ring,Ķ,pX,<-ofReal_exp,mA H]
 ·simp[ἱ,not_le.mpr (Real.log_neg H (not_le.mp ἱ))]
lemma ἡ {q:ℕ} [ἅ q] (χ:ğ q) {X c:O} (dr:1<=X) (c6:1<c):ϫ χ X=(1/(2*π:J))*∫t:O,Â χ (É c t)*(X:J)^(É c t+1)*Ϸ (É c t):=by
 have H:0<X:=ĥ dr;have C:0<c:=ĳ c6
 have c7:ž (λn:ℕ=>Ĉ n/(n:O)^c):=
  (ā (s:=(c:J)) (by simpa)).norm.congr λn=>by
    rcases Ž n 0 with rfl | h; · simp[P]
    rw[Ė h,Ÿ,ĕ (Į h)]
    simp[abs_of_nonneg (ă (n:=n))]
 let co:ℕ->O->J:=λn t=>P (λk=>(Ĉ k:J)*χ k) (É c t) n*(X:J)^(É c t+1)*Ϸ (É c t)
 have c8:∀n,AEStronglyMeasurable (co n) volume:=λn=>by
  rcases Ž n 0 with rfl | G; · simp[co,P];exact aestronglyMeasurable_const
  refine mW ?_;dsimp [co,Ϸ];simp only[Ė G]
  exact((ļ.div (ln (by fun_prop) (gE (ģ G))) λ_=>by rw[Ħ (ģ G)];exact pq _).mul
    (ln (by fun_prop) (gE (ĭ H.ne')))).mul
    (Continuous.inv₀ (by fun_prop) λt=>mul_ne_zero (ἠ C t) (ϸ C t))
 have c9:(∑' n:ℕ,∫⁻ t,‖co n t‖ₑ)≠ ⊤ :=by
  have cp:∀n,∫⁻ t,‖co n t‖ₑ<=nY ((Ĉ n/(n:O)^c)*X^(c+1))*∫⁻ t,nY ((c^2+t^2)⁻¹):=λn=>by
    rw[<-lintegral_const_mul _ (by fun_prop)];refine lintegral_mono λt=> ?_
    rw[<-pA (by positivity[ă (n:=n)]),<-ofReal_norm]
    refine oo ?_;dsimp [co]
    rw[ŷ,ŷ,č H,ἇ,ύ,Ἁ]
    have cK:‖P (λk=>(Ĉ k:J)*χ k) (É c t) n‖ <=Ĉ n/(n:O)^c:=by
     rcases Ž n 0 with rfl | G; · simp[P]
     rw[Ė G,Ÿ,ŷ,ĕ (Į G),ύ,Ů,ħ (ă (n:=n))]
     gcongr;exact Ę (ă (n:=n)) (χ.norm_le_one n)
    exact Ū (đ cK (by positivity)) (ἣ C t) (Ť _) (by positivity)
  refine ne_top_of_le_ne_top ?_ (o6 cp)
  rw[oL]
  refine pB (by rw[<-nD (λn=>by positivity[ă (n:=n)]) (c7.mul_right _)];exact oZ)
    ((hasFiniteIntegral_iff_ofReal (Ģ λ_=>by positivity)).mp (Ϲ C).hasFiniteIntegral).ne
 have c5:=(nT c8 c9).symm
 have de:∀t:O,(∑' n:ℕ,co n t)=Â χ (É c t)*(X:J)^(É c t+1)*Ϸ (É c t):=λt=>by
  have dk:∑' n:ℕ,P (λk=>(Ĉ k:J)*χ k) (É c t) n=Â χ (É c t):=by
    rw[Ã χ (by rw[ύ];exact c6)];change LSeries _ _=LSeries _ _;congr 1;funext k;exact mul_comm _ _
  simp_rw[co,Ŵ,tsum_mul_right,dk]
 simp_rw[de]at c5;rw[<-c5,<-tsum_mul_left]
 have dm:∀n:ℕ,(1/(2*π:J))*∫t:O,co n t=
    if n∈ŧ 1 ⌊X⌋₊ then(Ĉ n:J)*χ n*((X:J)-n)else 0:=λn=>by
  rcases Ž n 0 with rfl | G; · simp[co,P]
  have E:(0:O)<n:=Ļ (Į G)
  have dn:(λt:O=>co n t)=λt:O=>((Ĉ n:J)*χ n*(X:J))*(((X/n:O):J)^É c t*Ϸ (É c t)):=by
    ext t;dsimp [co];rw[Ė G]
    have dq:(X:J)^(É c t+1)/(n:J)^É c t=(X:J)*((X/n:O):J)^É c t:=by
     rw[add_comm,lO _ _ (ĭ H.ne'),pe,mul_div_assoc];congr 1
     rw[Ħ (ĭ H.ne'),Ħ (ģ G),Ħ (ĭ (ἂ H E).ne'),<-pY,<-j4 H.le,<-ņ,<-j4 E.le,<-j4 (ἂ H E).le,kO H.ne' E.ne'];congr 1;push_cast;ring
    rw[show(Ĉ n:J)*χ n/(n:J)^É c t*(X:J)^(É c t+1)*Ϸ (É c t)=(Ĉ n:J)*χ n*((X:J)^(É c t+1)/(n:J)^É c t)*Ϸ (É c t) by ring,dq];ring
  rw[dn,gB,<-Ŵ,mul_comm (1/(2*π:J)),Ŵ,ἥ C (ἂ H E)]
  have D:1<=X/n↔n∈ŧ 1 ⌊X⌋₊:=by
    rw[one_le_div E,ń,kA H.le];exact⟨λh=>⟨Nat.one_le_iff_ne_zero.mpr G,h⟩,λh=>h.2⟩
  by_cases ἷ:n∈ŧ 1 ⌊X⌋₊
  · simp only[ἷ,D.mpr ἷ,↓reduceIte,Ũ,inv_div];push_cast;field_simp[ĭ H.ne']
  · simp[ἷ,show¬1<=X/n from λh=>ἷ (D.mp h)]
 simp_rw[dm];rw[tsum_eq_sum (s:=ŧ 1 ⌊X⌋₊) λ_ h=>if_neg h]
 exact(ĵ rfl λ_ h=>if_pos h).symm
lemma ἤ {q:ℕ} [ἅ q] (χ:ğ q) (dw:χ≠1)
  {Y a c T M:O} (dn:1<=Y) (dM:1/2<=a) (c7:a<=c) (c8:1<c) (dH:c<=2) (dD:1<=T) (dE:0<=M)
  (bM:∀s:J,a<=s.re->s.re<=c->|s.im| <=T->χ.LFunction s≠0/\‖deriv χ.LFunction s/χ.LFunction s‖ <=M):
  ‖ϫ χ Y‖ <=(4/(c-1))*Y^(c+1)/T+4*M*Y^(a+1)*T+4*M*Y^(c+1)/T^2:=by
 have c5:0<Y:=ĥ dn;have G:0<T:=ĥ dD;have de:0<c:=ĳ c8
 let g:J->J:=λs=>Â χ s*(Y:J)^(s+1)*Ϸ s
 rw[ἡ χ dn c8,ŷ]
 refine(Ĝ (Ť _) (by
  rw[ἁ,norm_inv,ŷ,pC,Ů,ĸ,Ŭ ps]
  exact inv_le_one_of_one_le₀ (by linarith[mb]))).trans ?_
 have dk:∀t:O,‖g (É c t)‖ <=(2/(c-1))*Y^(c+1)*(c^2+t^2)⁻¹:=λt=>by
  have dC:‖Â χ (É c t)‖ <=2/(c-1):=
    (ß χ c8 t).trans (by rw[show 2/(c-1)=1/(c-1)+1/(c-1) by ring];linarith[(one_le_div (by linarith:0<c-1)).mpr (by linarith:c-1<=1)])
  dsimp [g];rw[ŷ,ŷ,č c5,ἇ,ύ,Ἁ]
  exact Ū (đ dC (by positivity)) (ἣ de t) (Ť _) (by positivity)
 have dr:∀s:J,0<s.re->χ.LFunction s≠0->DifferentiableAt J g s:=λs C dz=>by
  have ds:=Ĕ dw
  exact(((ds.deriv.differentiableAt.neg.div ds.differentiableAt dz).mul
    ((ī.add (differentiableAt_const 1)).const_cpow (gE (ĭ c5.ne')))).mul
    ((ī.mul (ī.add (differentiableAt_const 1))).inv
     (mul_ne_zero (λe=>by subst e;simp at C) (λe=>by have:=ſ n e;simp at this;linarith))))
 have c6:R (λt:O=>g (É c t)):=
  ((Ϲ de).const_mul _).mono'
    (continuous_iff_continuousAt.mpr λt=>pJ (f:=É c)
     (dr _ (by rw[ύ];exact de) (ĉ χ (.inl dw) (by rw[ύ];exact c8.le))).continuousAt (by fun_prop)).aestronglyMeasurable
    (Ģ dk)
 have dt:∀f:O->J,R f->(∀t:O,‖f t‖ <=(2/(c-1))*Y^(c+1)*(c^2+t^2)⁻¹)->
    ‖∫t in Ioi T,f t‖ <=(2/(c-1))*Y^(c+1)/T:=λf dA dB=>by
  refine(ij _).trans ((iW dA.norm.integrableOn
    ((Ď (by norm_num:(-2:O)< -1) G).const_mul _) Ĳ λt H=>
     (dB t).trans (ē (by rw[Ŏ (G.trans H).le,Œ];exact inv_anti₀ (sq_pos_of_pos (G.trans H)) (by nlinarith)) (by positivity))).trans_eq ?_)
  rw[gB,integral_Ioi_rpow_of_lt (by norm_num) G,show-(2:O)+1=-1 by ring,mB];ring
 have dx:(∫t:O,g (É c t))=(∫t in-T..T,g (É c t))+(∫t in Iic (-T),g (É c t))+(∫t in Ioi T,g (É c t)):=by
  have c9:=integral_add_compl measurableSet_Ioc c6 (s:=Ioc (-T) T)
  rw[gk (by linarith)]
  rw[show(Ioc (-T) T)ᶜ=Iic (-T)∪Ioi T by ext t;simp only[mem_compl_iff,mem_Ioc,mem_union,mem_Iic,mem_Ioi];by_cases H:t<=-T<;>constructor<;>intro h<;>first| exact gE H | exact iE (lt_of_not_ge λD=>h ⟨lt_of_not_ge H,D⟩) | (rcases h with h | h<;>intro D<;>linarith[D.1,D.2]),
    setIntegral_union (disjoint_left.mpr λ_ c9 D=>by simp only[mem_Iic,mem_Ioi]at c9 D;linarith) Ĳ c6.integrableOn c6.integrableOn]at c9
  rw[<-c9];ring
 have dq:=jr g (⟨a,-T⟩:J) (⟨c,T⟩:J) λs C=>by
  simp only[mem_reProdIm,uIcc_of_le c7,uIcc_of_le (show-T<=T by linarith)]at C
  exact(dr s (by linarith[C.1.1]) (bM s C.1.1 C.1.2 (ŭ C.2)).1).differentiableWithinAt
 simp only[smul_eq_mul,show∀t:O,(c:J)+(t:J)*I=É c t by intro;dsimp [É];ring,
  show∀t:O,(a:J)+(t:J)*I=É a t by intro;dsimp [É];ring]at dq
 have dy:(∫t in-T..T,g (É c t))=(∫t in-T..T,g (É a t))+
    I*(∫x in a..c,g ((x:J)+(-T:O)*I))-I*(∫x in a..c,g ((x:J)+(T:O)*I)):=by
  have dv:=ſ ((-I)* ·) dq;simp only[Ź,mul_add,mul_sub,neg_mul,<-Ŵ,I_mul_I,neg_neg,ἃ]at dv;linear_combination dv
 have dF:‖∫t in-T..T,g (É a t)‖ <=4*M*Y^(a+1)*T:=by
  refine(gT (C:=2*M*Y^(a+1)) λt H=> ?_).trans_eq (by rw[sub_neg_eq_add,Ŭ (by linarith)];ring)
  rw[od (by linarith)]at H
  have dm:=(bM (É a t) (by rw[ύ]) (by rw[ύ];exact c7) (by rw[ϻ];exact ŭ ⟨H.1.le,H.2⟩)).2
  dsimp [g,Â,Ϸ];rw[ŷ,ŷ,norm_inv,<-ň,neg_div,norm_neg,č c5,ἇ,ύ,Ἁ]
  have dI:1/2<=‖É a t‖ :=by have:=Ņ (É a t);rw[ύ]at this;linarith[le_abs_self a]
  have dJ:1<=‖É a t+1‖ :=by have:=Ņ (É a t+1);simp[É]at this;linarith[le_abs_self (a+1)]
  exact(div_le_div₀ (by positivity) (đ dm (ķ c5.le _)) (by norm_num:(0:O)<1/2) (by rw[ŷ];nlinarith)).trans_eq (by ring)
 have du:∀E:O,|E| =T->‖I*∫x in a..c,g ((x:J)+(E:J)*I)‖ <=2*M*Y^(c+1)/T^2:=λE cK=>by
  rw[ŷ,norm_I,ἃ]
  refine(gT (C:=M*Y^(c+1)/T^2) λx cp=> ?_).trans ?_
  · rw[od c7]at cp
    have dm:=(bM ((x:J)+(E:J)*I) (by simp;exact cp.1.le) (by simp;exact cp.2) (by simp[cK])).2
    dsimp [g,Â,Ϸ];rw[ŷ,ŷ,norm_inv,<-ň,neg_div,norm_neg,č c5,show((x:J)+(E:J)*I+1).re=x+1 by simp]
    exact div_le_div₀ (by positivity) (Ū dm (ą dn (by linarith[cp.2])) (by positivity) dE)
     (by positivity) (by rw[ŷ,sq];exact Ū (by simpa[cK]using j6 ((x:J)+(E:J)*I)) (by simpa[cK]using j6 ((x:J)+(E:J)*I+1)) G.le (Ť _))
  · rw[abs_of_nonneg (ŉ c7)];exact(ē (show c-a<=2 by linarith) (by positivity)).trans_eq (by ring)
 have dK:‖∫t in Iic (-T),g (É c t)‖ <=(2/(c-1))*Y^(c+1)/T:=by
  rw[show∫t in Iic (-T),g (É c t)=∫t in Ioi T,g (É c (-t)) by simpa using integral_comp_neg_Iic (-T) λt:O=>g (É c (-t))]
  exact dt _ c6.comp_neg λt=>by simpa[neg_sq]using dk (-t)
 have dG:‖∫t in-T..T,g (É c t)‖ <=4*M*Y^(a+1)*T+4*M*Y^(c+1)/T^2:=by
  rw[dy];refine((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  have dL:‖I*∫x in a..c,g ((x:J)+(-T:O)*I)‖ <=2*M*Y^(c+1)/T^2:=by simpa using du (-T) (by rw[abs_neg,Ŭ G])
  linarith[du T (Ŭ G),show 4*M*Y^(c+1)/T^2=2*M*Y^(c+1)/T^2+2*M*Y^(c+1)/T^2 by ring]
 change‖∫t:O,g (É c t)‖ <=_;rw[dx]
 refine((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
 linarith[dt _ c6 dk,show(4/(c-1))*Y^(c+1)/T=(2/(c-1))*Y^(c+1)/T+(2/(c-1))*Y^(c+1)/T by ring]
lemma Ϻ {q:ℕ} [ἅ q] (χ:ğ q) {y:ℕ} {h:O} (c5:1<=y) (G:0<h):h*‖∑k∈ŧ 1 y,(Ĉ k:J)*χ k‖ <= ‖ϫ χ ((y:O)+h)‖ +‖ϫ χ (y:O)‖ +h*((h+1)*V ((y:O)+h)):=by
 have E:y<=⌊(y:O)+h⌋₊:=(kA (by positivity)).mpr (by linarith)
 have c7:(1:O)<=y:=by exact_mod_cast c5
 have C:(h:J)*(∑k∈ŧ 1 y,(Ĉ k:J)*χ k)=ϫ χ ((y:O)+h)-ϫ χ (y:O)-
    (∑k∈fD y ⌊(y:O)+h⌋₊,(Ĉ k:J)*χ k*((((y:O)+h:O):J)-k)):=by
  dsimp [ϫ];rw[gH,
    show ŧ 1 ⌊(y:O)+h⌋₊=ŧ 1 y∪fD y ⌊(y:O)+h⌋₊ by ext k;simp only[ń,kx,s];omega,
    ky (Finset.disjoint_left.mpr λ_ a b=>by simp only[ń,s]at a b;omega),add_sub_right_comm,add_sub_cancel_right,<-fN,fR]
  exact ĵ rfl λ_ _=>by push_cast;ring
 have c6:‖∑k∈fD y ⌊(y:O)+h⌋₊,(Ĉ k:J)*χ k*((((y:O)+h:O):J)-k)‖ <=
    h*((h+1)*V ((y:O)+h)):=by
  refine(norm_sum_le _ _).trans ((fC (g:=λ_=>h*V ((y:O)+h)) λk H=> ?_).trans ?_)
  · rw[s]at H
    have D:(k:O)<=y+h:=(Nat.cast_le.mpr H.2).trans (ş (by positivity))
    rw[ŷ,ŷ,Ů,ħ (ă (n:=k)),show((((y:O)+h:O):J)-k)=(((y:O)+h-k:O):J) by push_cast;ring,Ů,ħ (by linarith)]
    exact(Ū ((Ę (ă (n:=k)) (χ.norm_le_one k)).trans
     (Ą.trans (ŀ (Ļ (by omega)) D)))
     (show(y:O)+h-k<=h by linarith[show(y:O)<k from Nat.cast_lt.mpr H.1]) (by linarith) (Ŀ (by linarith))).trans_eq (mul_comm _ _)
  · rw[fL,oM,nsmul_eq_mul]
    exact(đ (by rw[gl E];linarith[ş (by positivity:(0:O)<=y+h)]:((⌊(y:O)+h⌋₊-y:ℕ):O)<=h+1)
     (mul_nonneg G.le (Ŀ (by linarith)))).trans_eq (by ring)
 have ϵ:=ſ norm C;rw[ŷ,Ů,ħ G.le]at ϵ
 rw[ϵ];exact((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans (by linarith)
lemma Ϭ {d:ℕ} [ἅ d] (χ:ğ d) (dM:χ≠1)
  {X L Y:O} (dm:1<=X) (dP:4<=V X)
  (c6:0<L) (dr:L<=2*(√Ä/4)*√(V X))
  (dN:1/2<=1-Ä/L) (dH:2<=rexp ((√Ä/4)*√(V X)))
  (dn:max 4 (8*ï*(√Ä/4)^2)*(√(V X))^2<=rexp (1/12*(√Ä/4)*√(V X)))
  (dq:√X<=Y) (dI:Y<=2*X)
  (dO:∀s:J,1-Ä/L<=s.re->s.re<=1+1/V X->|s.im| <=rexp ((√Ä/4)*√(V X))->χ.LFunction s≠0/\‖deriv χ.LFunction s/χ.LFunction s‖ <=ï*L^2):
  ‖ϫ χ Y‖ <=208*(X^2*rexp (-(7/12*(√Ä/4))*√(V X))):=by
 set H:=√Ä/4;set u:=√(V X);set a:=1-Ä/L;set c:=1+1/V X
 set T:=rexp (H*u);set M:=ï*L^2;set C:=X^2*rexp (-(7/12*H)*u)
 set c7:=max 4 (8*ï*H^2);set B:=ï*H^2*u^2
 have E:0<X:=ĥ dm;have D:0<u:=Ĵ (by linarith)
 have cp:u^2=V X:=i0 (by linarith)
 have c8:0<H:=by dsimp [H];have:=Ù;positivity
 have ds:Ä=16*H^2:=by dsimp [H];rw[div_pow,i0 Ù.le];ring
 have cK:1<=Y:=(by simpa using kb dm:(1:O)<=√X).trans dq
 have c5:0<Y:=ĥ cK
 have dx:1<c:=by dsimp [c];linarith[one_div_pos.mpr (by linarith:0<V X)]
 have dy:c<=2:=by dsimp [c];linarith[(div_le_one (by linarith:0<V X)).mpr (by linarith:1<=V X)]
 have dJ:=ἤ χ dM cK dN (by dsimp [a,c];linarith[ἂ Ù c6,one_div_pos.mpr (by linarith:0<V X)]) dx dy (by linarith) (by dsimp [M];have:=Ϯ;positivity) dO
 have de:Y^(c+1)<=24*X^2:=by
  have dK:Y^(c+1)<=(2:O)^(c+1)*X^(c+1):=by rw[<-Real.mul_rpow (by norm_num) E.le];exact iN c5.le dI (by linarith)
  have G:(2:O)^(c+1)<=8:=(ą (by norm_num) (by linarith:c+1<=(3:O))).trans_eq (by norm_num)
  have dL:X^(c+1)<=3*X^2:=by
    rw[show c+1=2+1/V X by dsimp [c];ring,gA E,Œ,ġ E,mul_one_div_cancel (by linarith:V X≠0)]
    nlinarith[Ğ,Ų X]
  exact dK.trans ((Ū G dL (by positivity) (by norm_num)).trans_eq (by ring))
 have dz:Y^(a+1)<=4*X^2*rexp (-4*H*u):=by
  rw[show Y^(a+1)=Y^2*Y^(a-1) by rw[<-Œ Y,<-gA c5];congr 1;ring]
  refine Ū (by nlinarith) ((iA (Ĵ E) dq (by dsimp [a];linarith[ἂ Ù c6])).trans ?_) (ķ c5.le _) (by positivity)
  rw[ġ (Ĵ E),pv E.le,<-cp,show a-1=-(Ä/L) by dsimp [a];ring]
  apply Ĩ
  have dt:8*H/u<=Ä/L:=by rw[ds,Ł D c6];nlinarith
  nlinarith[đ dt (by positivity:0<=u^2/2),show 8*H/u*(u^2/2)=4*H*u by field_simp[D.ne'];ring]
 have dA:(4:O)<=c7:=Ŧ _ _;have dB:8*ï*H^2<=c7:=Š _ _
 have du:0<=B:=by dsimp [B];have:=Ϯ;positivity
 have dk:4*M<=16*B:=by
  have dQ:=ē (Ĺ c6.le dr 2) Ϯ.le
  dsimp [M,B];linarith[show ï*(2*H*u)^2=4*(ï*H^2*u^2) by ring]
 have c9:8*B<=rexp (1/12*H*u):=(show 8*B<=c7*u^2 by dsimp [B];rw[show 8*(ï*H^2*u^2)=(8*ï*H^2)*u^2 by ring];exact đ dB (Ų u)).trans dn
 have dC:(4/(c-1))*Y^(c+1)/T<=96*C:=by
  rw[show c-1=1/u^2 by dsimp [c];rw[cp];ring,ἁ,div_inv_eq_mul,ň,show T⁻¹=rexp (-H*u) by dsimp [T];rw[<-Ś];congr 1;ring,Ŵ]
  have dv:u^2<=rexp (5/12*H*u):=
    ((show u^2<=c7*u^2 by nlinarith only[dA,Ų u]).trans dn).trans (Ĩ (by nlinarith only[c8,D]))
  have G:u^2*rexp (-H*u)<=rexp (-(7/12*H)*u):=
    (đ dv (Ř _).le).trans_eq (by rw[<-ř];congr 1;ring)
  exact(ē (đ de (Ř _).le) (by positivity:0<=4*u^2)).trans
    ((show 4*u^2*(24*X^2*rexp (-H*u))=96*X^2*(u^2*rexp (-H*u)) by ring).le.trans
     ((ē G (by positivity)).trans_eq (by dsimp [C];ring)))
 have dD:4*M*Y^(a+1)*T<=64*C:=by
  have dE:B<=rexp (29/12*H*u):=(show B<=8*B by linarith only[du]).trans (c9.trans (Ĩ (by nlinarith only[c8,D])))
  have G:B*rexp (-4*H*u)*T<=rexp (-(7/12*H)*u):=by
    dsimp [T];exact(đ (đ dE (Ř _).le) (Ř _).le).trans_eq (by rw[<-ř,<-ř];congr 1;ring)
  exact(đ (Ū dk dz (ķ c5.le _) (by positivity)) (by linarith only[dH]:0<=T)).trans
    ((show 16*B*(4*X^2*rexp (-4*H*u))*T=64*X^2*(B*rexp (-4*H*u)*T) by ring).le.trans
     ((ē G (by positivity)).trans_eq (by dsimp [C];ring)))
 have dF:4*M*Y^(c+1)/T^2<=48*C:=by
  have dw:(T^2)⁻¹=rexp (-2*H*u):=by dsimp [T];rw[<-ni,<-Ś];congr 1;push_cast;ring
  have dG:8*B<=rexp (17/12*H*u):=c9.trans (Ĩ (by nlinarith only[c8,D]))
  have G:8*B*rexp (-2*H*u)<=rexp (-(7/12*H)*u):=
    (đ dG (Ř _).le).trans_eq (by rw[<-ř];congr 1;ring)
  exact(Ē (Ū dk de (ķ c5.le _) (by positivity)) (Ų T)).trans
    ((show 16*B*(24*X^2)/T^2=48*X^2*(8*B*rexp (-2*H*u)) by rw[ň,dw];ring).le.trans
     ((ē G (by positivity)).trans_eq (by dsimp [C];ring)))
 linarith only[dJ,dC,dD,dF]
lemma ἢ: ∃E G cg:O,0<E/\E<G/\0<cg/\∀ᶠ x:ℕ in fJ,∃B:ℕ,(B=1\/B.Prime)/\(B:O)<=rexp (E*√(V x))/\ ∀d:ℕ,1<=d->(d:O)<=rexp (E*√(V x))->fA d B-> ∀χ:ğ d,χ.IsPrimitive->χ≠1->∀y≤x,‖∑n∈ŧ 1 y,(Ĉ n:J)*χ (n:c2 d)‖ <=cg*(x:O)*rexp (-G*√(V x)):=by
 set H:O:=√Ä/4;set E:O:=H/8;set G:O:=H/4
 have c6:0<H:=by dsimp [H];have:=Ù;positivity
 refine⟨E,G,500,by positivity,by dsimp [E,G];linarith,by norm_num,?_⟩
 have dw:as (λx:ℕ=>V (x:O)) fJ fJ:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have cK:as (λx:ℕ=>√(V (x:O))) fJ fJ:=Real.tendsto_sqrt_atTop.comp dw
 set C:O:=1/12*H;set c8:O:=max 4 (8*ï*H^2)
 have dK:∀ᶠ x:ℕ in fJ,c8*(√(V (x:O)))^2<=rexp (C*√(V (x:O))):=by
  have c9:as (λu:O=>(c8/C^2)*((C*u)^2*rexp (-(C*u)))) fJ (nhds 0):=by
    simpa using((ic 2).comp (tendsto_id.const_mul_atTop (by positivity:0<C))).const_mul (c8/C^2)
  filter_upwards[cK.eventually (c9.eventually (eventually_le_nhds (by norm_num:(0:O)<1)))] with x ef
  rwa[show(c8/C^2)*((C*√(V (x:O)))^2*rexp (-(C*√(V (x:O)))))=c8*(√(V (x:O)))^2/rexp (C*√(V (x:O))) by rw[mul_pow,Ś];field_simp[(by positivity:C≠0),(Ř _).ne'];ring,div_le_one (Ř _)]at ef
 filter_upwards[Ī 100,dw.eventually (Ī (4:O)),cK.eventually (Ī (max (4*Ä/H+1) (max (4/H) (max (4*G) (H/3))))),(Real.tendsto_exp_atTop.comp (cK.const_mul_atTop (show 0<E by positivity))).eventually (Ī (4:O)),(Real.tendsto_exp_atTop.comp (cK.const_mul_atTop c6)).eventually (Ī (4:O)),dK] with x dR dm dk dI dJ dv
 simp only[iU]at dI dJ
 set X:O:=(x:O);set u:O:=√(V X)
 have c7:0<X:=Ļ (by omega);have du:1<=X:=by dsimp [X];exact_mod_cast(show 1<=x by omega)
 have dn:0<u:=Ĵ (by linarith);have cp:u^2=V X:=i0 (by linarith)
 set Q:ℕ:=⌊rexp (E*u)⌋₊;set T:O:=rexp (H*u);set L:O:=V ((Q:O)*(T+4))
 have dy:(Q:O)<=rexp (E*u):=ş (Ř _).le
 have dx:2<=Q:=by
  have:(2:O)<=Q:=by linarith[gd (rexp (E*u))]
  exact_mod_cast this
 have de:2<=T:=by dsimp [T];linarith
 have dM:H*u<=L:=by
  have eh:(1:O)<=Q:=by exact_mod_cast(by omega:1<=Q)
  have c9:=ŀ (Ř _) (show T<=(Q:O)*(T+4) by nlinarith);rwa[Ŗ]at c9
 have dt:0<L:=lt_of_lt_of_le (by positivity) dM
 have dz:L<=2*H*u:=by
  have D:=ē ((Ŧ _ _).trans ((Š _ _).trans dk)) c6.le;rw[mul_div_cancel₀ _ c6.ne']at D
  have dN:(Q:O)*(T+4)<=rexp (2*H*u):=
    (Ū dy (show T+4<=2*T by dsimp [T];linarith) (by linarith) (Ř _).le).trans
     ((show rexp (E*u)*(2*T)=2*rexp ((E+H)*u) by dsimp [T];rw[add_mul,ř];ring).le.trans
       ((đ ((by linarith:(2:O)<=(7/8:O)*H*u+1).trans (mX _)) (Ř _).le).trans_eq (by rw[<-ř];congr 1;dsimp [E];ring)))
  have dS:=ŀ (mul_pos (by exact_mod_cast(by omega:0<Q)) (by linarith)) dN;rwa[Ŗ]at dS
 obtain⟨B,ea,eb,ec⟩:=Ϫ dx de
 refine⟨B,ea,(Nat.cast_le.mpr eb).trans dy,λd ed dL dX χ eg ds y dE=> ?_⟩
 let _:ἅ d:=⟨by omega⟩;have dB:d<=Q:=jg dL
 set c5:O:=X*rexp (-G*u);have dC:0<=c5:=by positivity
 have dA:u^2<=rexp (C*u):=(show u^2<=c8*u^2 by nlinarith only[Ŧ (4:O) (8*ï*H^2),Ų u]).trans dv
 by_cases Ὄ:(y:O)<=√X
 ·have dO:‖∑n∈ŧ 1 y,(Ĉ n:J)*χ (n:c2 d)‖ <=√X*V X:=(norm_sum_le _ _).trans ((fC (g:=λ_=>V X) λn dH=>by
     rw[ŷ,Ů,ħ ă]
     have ei:=(ń.mp dH).1
     exact(Ę ă (χ.norm_le_one _)).trans
       (Ą.trans (ŀ (Ļ (by omega)) (by dsimp [X];exact_mod_cast(ń.mp dH).2.trans dE)))).trans
     (by simpa using đ Ὄ (Ŀ du)))
  have dY:√X=X*rexp (-(1/2:O)*u^2):=by
    rw[iq,ġ c7];conv_rhs=>rw[<-mA c7]
    rw[<-ř,cp];congr 1;ring
  have dT:4*G<=u:=(Ŧ _ _).trans ((Š _ _).trans ((Š _ _).trans dk))
  have dU:rexp (-(1/2:O)*u^2)*V X<=rexp (-G*u):=by
    have dZ:rexp (-(1/2:O)*u^2)<=rexp (-(2*G*u)):=Ĩ (by nlinarith only[dT,dn])
    have e3:V X<=rexp (G*u):=by rw[<-cp];exact dA.trans (Ĩ (by dsimp [C,G];nlinarith only[c6,dn]))
    exact(Ū dZ e3 (by linarith only[dm]) (Ř _).le).trans_eq (by rw[<-ř];congr 1;ring)
  have D:=dO.trans ((show√X*V X=X*(rexp (-(1/2:O)*u^2)*V X) by rw[dY];ring).le.trans (ē dU c7.le))
  linarith only[D,dC,show 500*X*rexp (-G*u)=500*c5 by dsimp [c5];ring]
 ·push Not at Ὄ
  have dD:1<=y:=by
    have:(10:O)<=√X:=(show(10:O)=√100 by norm_num).le.trans (kb (by dsimp [X];exact_mod_cast dR))
    exact_mod_cast(show(1:O)<=(y:O) by linarith)
  have e4:(y:O)<=X:=by dsimp [X];exact_mod_cast dE
  set h:O:=X*rexp (-(H/3)*u);have dq:0<h:=by positivity
  have dF:1/2<=1-Ä/L:=by
    have D:=ē (show 4*Ä/H<=u by linarith[(Ŧ _ _).trans dk]) c6.le
    rw[mul_div_cancel₀ _ c6.ne']at D
    linarith[show Ä/L<=1/2 from(Ł dt (by norm_num)).mpr (by linarith)]
  have dP:h<=X:=Ę c7.le (Real.exp_le_one_iff.mpr (by nlinarith only[c6,dn]))
  have e5:1<=h:=by
    have e6:H/3<=u:=(Š _ _).trans ((Š _ _).trans ((Š _ _).trans dk))
    have ee:rexp (H/3*u)<=X:=by rw[<-mA c7,<-cp];exact Ĩ (by nlinarith only[e6,dn])
    dsimp [h];rw[show-(H/3)*u=-(H/3*u) by ring,Ś]
    have:=đ ee (inv_nonneg.mpr (Ř (H/3*u)).le);rwa[mul_inv_cancel₀ (Ř _).ne']at this
  have e7:X^2*rexp (-(7/12*H)*u)=h*c5:=by
    dsimp [h,c5,G];rw[show X*rexp (-(H/3)*u)*(X*rexp (-(H/4)*u))=X^2*(rexp (-(H/3)*u)*rexp (-(H/4)*u)) by ring,<-ř];congr 2;ring
  have dG:∀s:J,1-Ä/L<=s.re->s.re<=1+1/V X->|s.im| <=T->χ.LFunction s≠0/\‖deriv χ.LFunction s/χ.LFunction s‖ <=ï*L^2:=
    λs D _ dr=>Ϟ dx dB χ ds de (ec d ed dB dX χ eg ds) D dr
  have c9:=Ϭ χ ds du dm dt dz dF de dv (show√X<=(y:O)+h by linarith) (show(y:O)+h<=2*X by linarith) dG
  have dr:=Ϭ χ ds du dm dt dz dF de dv Ὄ.le (show(y:O)<=2*X by linarith) dG
  rw[e7]at c9 dr
  have dQ:V ((y:O)+h)<=2*u^2:=by
    have D:=ŀ (by positivity) (show(y:O)+h<=2*X by linarith only[e4,dP])
    rw[ŕ (by norm_num) c7.ne',<-cp]at D
    linarith only[D,dm,cp,Đ (by norm_num:(0:O)<2)]
  have e8:(h+1)*V ((y:O)+h)<=4*c5:=by
    have dV:(1:O)<=(y:O):=by exact_mod_cast dD
    have D:=Ū (show h+1<=2*h by linarith only[e5]) dQ (Ŀ (by linarith only[dV,dq])) (by positivity)
    have e9:u^2*rexp (-(H/3)*u)<=rexp (-G*u):=
     (đ dA (Ř _).le).trans_eq (by rw[<-ř];congr 1;dsimp [C,G];ring)
    exact D.trans ((show(2*h)*(2*u^2)=4*X*(u^2*rexp (-(H/3)*u)) by dsimp [h];ring).le.trans ((ē e9 (by positivity)).trans_eq (by dsimp [c5];ring)))
  have dW:=le_of_mul_le_mul_left (show h*‖∑n∈ŧ 1 y,(Ĉ n:J)*χ (n:c2 d)‖ <=h*(420*c5) by linarith only[Ϻ χ dD dq,c9,dr,ē e8 dq.le]) dq
  linarith only[dW,dC,show 500*X*rexp (-G*u)=500*c5 by dsimp [c5];ring]
end M
end
theorem OMA_FGKMT_H1.aV: ∃c₁ c₂ cg:O,0<c₁/\c₁<c₂/\0<cg/\∀ᶠ x:ℕ in fJ,∃B:ℕ,(B=1\/B.Prime)/\(B:O)<=fB (c₁*√(V x))/\ ∀d:ℕ,1<=d->(d:O)<=fB (c₁*√(V x))->fA d B-> ∀χ:ce J d,χ.IsPrimitive->χ≠1->∀y≤x,‖∑n∈fy 1 y,(bM n:J)*χ (n:c2 d)‖ <=cg*(x:O)*fB (-c₂*√(V x)):=M.ἢ
theorem cP:OMA.aR.H1:=OMA_FGKMT_H1.aV
noncomputable section
namespace cc
open MeasureTheory Real
open DirichletCharacter (IsPrimitive isPrimitive_def conductor_inv)
open scoped BigOperators Classical ComplexConjugate Convolution FourierTransform Interval
instance (q:ℕ):Fintype (c2 q)ˣ:=kB _
abbrev ci:=ce J
abbrev Z:=c2
abbrev Λ:=bM
abbrev μ:ArithmeticFunction O:=iF
abbrev ζ:ArithmeticFunction O:=oD
abbrev φ:=jz
abbrev β:=Nat.divisorsAntidiagonal
abbrev γ:=@Nat.mem_divisorsAntidiagonal
abbrev η:=@Nat.right_ne_zero_of_mem_divisorsAntidiagonal
abbrev θ:=@jF
abbrev κ:=@bN
abbrev ν:=@Y
abbrev σ:=@mul_le_mul
abbrev τ:=@mul_nonneg
abbrev ψ:=@abs_of_nonneg
abbrev ω:=ig
abbrev Γ:=@e
abbrev Δ:=@j
abbrev Θ:=@U
abbrev Ξ:=@fC
abbrev Φ:=@l
abbrev Ψ:=@lH
abbrev Ω:=@fO
abbrev υ:=@Finset.mem_range
abbrev ς:=@norm_sum_le
abbrev Α:=@pow_le_pow_left₀
abbrev Β:=Real.fourierChar
abbrev Ε:=@ZMod.stdAddChar
abbrev Ζ:=@r
abbrev Η:=@iO
abbrev Κ:=mC
abbrev Μ:=@mD
abbrev Ν:=@nj
abbrev Ο:=@norm_nonneg
abbrev Ρ:=@sq_nonneg
abbrev Τ:=@iu
abbrev Υ:=@kb
abbrev Χ:=@mY
abbrev À:=@Nat.le_div_iff_mul_le
abbrev Á:=@gR
abbrev Â:=@gm
abbrev Ã:=@norm_mul
abbrev Ä:=@fR
abbrev Å:=@kH
abbrev Æ:=@m
abbrev Ç:=@mc
abbrev È:=@gp
abbrev É:=@jJ
abbrev Ê:=@i3
abbrev Ë:=@j2
abbrev Ì:=qg
abbrev Í:=qd
abbrev Î:=@lq
abbrev Ï:=@mZ
abbrev Ð:=@mx
abbrev Ñ:=@gN
abbrev Ò:=@mE
abbrev Ó:=@iP
abbrev Ô:=@Nat.one_le_iff_ne_zero
abbrev Õ:=@mF
abbrev Ö:=@i6
abbrev Ø:=@gd
abbrev Ù:=lC
abbrev Ú:=Real.continuous_fourierChar
abbrev Û:=@Circle.smul_def
abbrev Ü:=@iV
abbrev Ý:=@b
abbrev Þ:=@kK
abbrev ß:=@iq
abbrev à:=@i0
abbrev á:=@hZ
abbrev â:=@jK
abbrev ã:=@j0
abbrev ä:=@norm_add_le
abbrev å:=@pow_nonneg
abbrev æ:=@oE
abbrev ç:=@gj
abbrev è:=@ga
abbrev é:=@jx
abbrev ê:=@nsmul_eq_mul
section
open Finset
lemma č
  {A:Type*} [AddCommMonoid A] (co:ℕ->ℕ->A) (y:ℕ):
  ∑n∈Icc 1 y,∑pr∈β n,co pr.1 pr.2= ∑m∈Icc 1 y,∑k∈Icc 1 (y/m),co m k:=by
 classical
 rw[sum_sigma',sum_sigma']
 apply lD
  (fun x _=>kC x.2.1 x.2.2)
 ·intro x hx
  rcases mem_sigma.1 hx with⟨hn,hp⟩
  rcases γ.1 hp with⟨a,H⟩
  have g:Ne x.2.1 0:=Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
  have h:Ne x.2.2 0:=η hp
  apply mem_sigma.2
  constructor
  · exact Ψ.2 ⟨Ô.2 g,by
     calc
       x.2.1<=x.2.1*x.2.2:=Ö x.2.1 (Á h)
       _=x.1:=a
       _<=y:=(Ψ.1 hn).2⟩
  · apply Ψ.2
    constructor
    ·exact Ô.2 h
    ·apply(À (Á g)).2
     simpa[Ð,a]using(Ψ.1 hn).2
 ·intro x hx z hz f
  rcases x with⟨n,⟨m,k⟩⟩
  rcases z with⟨n',⟨m',k'⟩⟩
  simp only[Sigma.mk.injEq]at f
  rcases f with⟨rfl,rfl⟩
  have e:=(γ.1
    (mem_sigma.1 hx).2).1
  have d:=(γ.1
    (mem_sigma.1 hz).2).1
  have i:n=n':=e.symm.trans d
  cases i
  rfl
 ·intro z hz
  rcases z with⟨m,k⟩
  rcases mem_sigma.1 hz with⟨hm,hk⟩
  have b:0< m:=(Ψ.1 hm).1
  have c:0<k:=(Ψ.1 hk).1
  have a:m*k<=y:=
    (by
     have:=(À b).1 (Ψ.1 hk).2
     simpa[Ð]using this)
  refine⟨kC (m*k) (m,k),?_,?_⟩
  · apply mem_sigma.2
    constructor
    ·exact Ψ.2 ⟨Ñ b c,a⟩
    ·exact γ.2 ⟨rfl,(Ñ b c).ne'⟩
  · rfl
 ·intro x hx
  rfl
def ë (q:ℕ):fI (ci q):=by
 classical
 exact univ.filter IsPrimitive
def ô (a:ℤ->J) (M:ℤ) (N q:ℕ)
  (χ:ci q):J:= ∑n∈Ioc M (M+(N:ℤ)),a n*χ (n:Z q)
def ù {q:ℕ} (a:(Z q)ˣ->J)
  (χ:ci q):J:=by
 letI:Fintype (Z q)ˣ:=kB _
 exact∑x,a x*χ (x:Z q)
def ð (a b:ℕ->J)
  (M N Y q:ℕ) (χ:ci q):J:=
 ∑m∈Icc 1 M,∑n∈Icc 1 N,if m*n<=Y then a m*b n*χ ((m*n:ℕ):Z q)else 0
def Ė (a b:ℕ->J)
  (M N X:ℕ) {q:ℕ} (χ:ci q):O:=
 (range (X+1)).sup' (by simp) fun Y=>
  ‖ð a b M N Y q χ‖
def ą (a:ℕ->J) (M:ℕ):O:= ∑m∈Icc 1 M,‖a m‖ ^2
def ċ (a:ℕ->J) (n:ℤ):J:=a n.toNat
def ñ (a:ℕ->J) (M q:ℕ)
  (χ:ci q):J:=ô (ċ a) 0 M q χ
def ú (a:ℕ->J) (M:ℕ):O:= ∑n∈Ioc (0:ℤ) (M:ℤ),‖ċ a n‖ ^2
def ě (a b:ℕ->J) (M N q:ℕ)
  (χ:ci q):J:=ñ a M q χ*ñ b N q χ
lemma aj {q:ℕ} [c1 q] (x:Z q):star (Ε x)=Ε (-x):=by
 have a:0<ringChar (Z q):=by
  rw[ZMod.ringChar_zmod_n]
  exact Á (c q)
 simpa only[lb,pK]using (oN a (φ:=Ε) x)
lemma ab {q:ℕ} [c1 q] (x y:Z q):(∑a:Z q,star (Ε (x*a))*Ε (y*a))=if x=y then(q:J)else 0:=by
 have b (a:Z q):-(x*a)+y*a=a*(y-x):=by
  ring
 simp_rw[aj,<-kP,b]
 simpa[sub_eq_zero,eq_comm]using (o7 (R:=Z q) (R':=J) (y-x)
    (ZMod.isPrimitive_stdAddChar q))
def Ĝ {q:ℕ} [c1 q] (f:Z q->J)
  (a:Z q):J:= ∑x,f x*Ε (x*a)
lemma bd {q:ℕ} [c1 q] (f:Z q->J):(∑a:Z q,star (Ĝ f a)*Ĝ f a)=(q:J)*∑x,star (f x)*f x:=by
 classical
 unfold Ĝ
 simp_rw[star_sum,star_mul,l0]
 rw[â]
 conv_lhs=>
  enter [2,x]
  rw[â]
 have b (a x y:Z q):
    star (Ε (x*a))*star (f x)*(f y*Ε (y*a))=(star (f x)*f y)*(star (Ε (x*a))*Ε (y*a)):=by
  ring
 simp_rw[b]
 simp_rw[<-Ä]
 simp_rw[ab]
 simp[mul_ite]
 rw[<-Å]
 ring
lemma ay (q:ℕ) (f:ci q->O)
  (hf:∀χ,0<=f χ):
  ∑χ∈ë q,f χ<=∑χ,f χ:=by
 classical
 exact Finset.sum_le_univ_sum_of_nonneg (s:=ë q) hf
lemma a1 {q:ℕ} (χ:ci q)
  (x:(Z q)ˣ):
  star (χ (x:Z q))=χ ((x:Z q)⁻¹):=by
 rw[pw]
 rw[oi]
 simp
lemma ū {q:ℕ} [c1 q]
  (x y:(Z q)ˣ):
  (∑χ:ci q,star (χ (x:Z q))*χ (y:Z q))=if x=y then((φ q):J)else 0:=by
 simp_rw[a1]
 simpa only[Units.val_inj]using
  (il (R:=J)
    x.isUnit (y:Z q))
lemma b7 {q:ℕ} [c1 q]
  (a:(Z q)ˣ->J):
  (∑χ:ci q,star (ù a χ)*ù a χ)=((φ q):J)*∑x,star (a x)*a x:=by
 classical
 unfold ù
 simp_rw[star_sum,star_mul,l0]
 rw[â]
 conv_lhs=>
  enter [2,y]
  rw[â]
 have b (χ:ci q) (x y:(Z q)ˣ):
    star (χ (x:Z q))*star (a x)*(a y*χ (y:Z q))=(star (a x)*a y)*(star (χ (x:Z q))*χ (y:Z q)):=by
  ring
 simp_rw[b]
 simp_rw[<-Ä]
 simp_rw[ū]
 simp[mul_ite]
 rw[<-Å]
 ring
lemma a6 {q:ℕ} [c1 q]
  (a:(Z q)ˣ->J):
  (∑χ:ci q,‖ù a χ‖ ^2)=(φ q:O)*∑x,‖a x‖ ^2:=by
 apply kn
 simp_rw[<-Î]
 push_cast
 simpa only[Χ,lb]using (b7 a)
lemma Ŭ {q:ℕ} [c1 q]
  (a:(Z q)ˣ->J):
  ∑χ∈ë q,‖ù a χ‖ ^2<=(φ q:O)*∑x,‖a x‖ ^2:=by
 calc
  _<=∑χ:ci q,‖ù a χ‖ ^2:=ay q _ (fun χ=>Ρ ‖ù a χ‖)
  _=_:=a6 a
lemma ō {q:ℕ} [c1 q]
  (χ:ci q):
  (∑x:Z q,star (χ x)*χ x)=((φ q):J):=by
 calc
  _=∑x:Z q,(star χ*χ) x:=by
    simp only[pD,gY]
  _=∑x:Z q,(1:ci q) x:=by
    rw[px]
    simp
  _=_:=by
    rw[nE]
    norm_cast
    convert iI q
lemma ak {q:ℕ} [c1 q]
  (χ:ci q):
  (∑a:Z q,star (gaussSum χ ((Ε).mulShift a))*gaussSum χ ((Ε).mulShift a))=(q:J)*((φ q):J):=by
 calc
  _=∑a:Z q,star (Ĝ (fun x=>χ x) a)*
       Ĝ (fun x=>χ x) a:=by
    simp only[Ĝ,gaussSum,kQ,mul_comm]
  _=(q:J)*∑x:Z q,star (χ x)*χ x:=bd (fun x=>χ x)
  _=_:=by rw[ō]
lemma Ŗ {q:ℕ} [c1 q]
  {χ:ci q} (c:IsPrimitive χ):
  (∑a:Z q,star (gaussSum χ ((Ε).mulShift a))*gaussSum χ ((Ε).mulShift a))=((φ q):J)*(star (gaussSum χ Ε)*gaussSum χ Ε):=by
 simp_rw[gaussSum_mulShift_of_isPrimitive Ε c]
 simp_rw[star_mul]
 have b (a:Z q):
    star (gaussSum χ Ε)*star (χ⁻¹ a)*(χ⁻¹ a*gaussSum χ Ε)=(star (χ⁻¹ a)*χ⁻¹ a)*(star (gaussSum χ Ε)*gaussSum χ Ε):=by
  ring
 simp_rw[b]
 rw[<-Å]
 rw[ō (χ:=χ⁻¹)]
lemma Ō {q:ℕ} [c1 q]
  {χ:ci q} (c:IsPrimitive χ):
  star (gaussSum χ Ε)*gaussSum χ Ε=(q:J):=by
 have b:((φ q):J)≠0:=by
  exact_mod_cast(Nat.totient_pos.2 (p q)).ne'
 apply mul_left_cancel₀ b
 calc
  ((φ q):J)*(star (gaussSum χ Ε)*gaussSum χ Ε)= ∑a:Z q,star (gaussSum χ ((Ε).mulShift a))*gaussSum χ ((Ε).mulShift a):=(Ŗ c).symm
  _=(q:J)*((φ q):J):=ak χ
  _=((φ q):J)*(q:J):=by ring
lemma ż {q:ℕ} [c1 q]
  {χ:ci q} (a:IsPrimitive χ):
  nX (gaussSum χ Ε)=(q:O):=by
 apply kn
 push_cast
 rw[Χ]
 simpa only[lb]using Ō a
lemma ļ {q:ℕ} [c1 q]
  {χ:ci q} (a:IsPrimitive χ):
  ‖gaussSum χ Ε‖ ^2=(q:O):=by
 rw[<-Î]
 exact ż a
lemma be {ι:Type*} [DecidableEq ι] (s:fI ι)
  (k:ι->ι->O) (hk:∀i∈s,∀j∈s,0<=k i j)
  (d:∀i∈s,∀j∈s,k i j=k j i)
  {B:O} (c:∀i∈s,∑j∈s,k i j<=B) (b:ι->O):
  ∑i∈s,∑j∈s,b i*b j*k i j<=B*∑i∈s,b i^2:=by
 have a (i:ι) (hi:i∈s) (j:ι) (hj:j∈s):
    2*(b i*b j*k i j)<=b i^2*k i j+b j^2*k i j:=by
  have g:2*(b i*b j)<=b i^2+b j^2:=by
    nlinarith[Ρ (b i-b j)]
  nlinarith[ν g (hk i hi j hj)]
 have e (j:ι) (hj:j∈s):∑i∈s,k i j<=B:=by
  calc
    ∑i∈s,k i j=∑i∈s,k j i:=by
     apply Θ rfl
     intro i hi
     exact d i hi j hj
    _<=B:=c j hj
 have f:
    2*(∑i∈s,∑j∈s,b i*b j*k i j)<=2*(B*∑i∈s,b i^2):=by
  calc
    2*(∑i∈s,∑j∈s,b i*b j*k i j)= ∑i∈s,∑j∈s,2*(b i*b j*k i j):=by
     simp_rw[Ä]
    _<=∑i∈s,∑j∈s,(b i^2*k i j+b j^2*k i j):=by
     exact Ξ fun i hi=>Ξ fun j hj=>
       a i hi j hj
    _=(∑i∈s,b i^2*∑j∈s,k i j)+(∑i∈s,∑j∈s,b j^2*k i j):=by
     simp_rw[È,Ä]
    _=(∑i∈s,b i^2*∑j∈s,k i j)+(∑j∈s,b j^2*∑i∈s,k i j):=by
     congr 1
     rw[â]
     simp_rw[Ä]
    _<=(∑i∈s,b i^2*B)+(∑j∈s,b j^2*B):=by
     apply add_le_add
     · exact Ξ fun i hi=>
         κ (c i hi) (Ρ (b i))
     · exact Ξ fun j hj=>
         κ (e j hj) (Ρ (b j))
    _=2*(B*∑i∈s,b i^2):=by
     simp_rw[<-Å]
     ring
 linarith
lemma ŵ {ρ ι:Type*}
  [DecidableEq ρ] [DecidableEq ι] (sr:fI ρ) (si:fI ι)
  (A:ρ->ι->J) (b:ι->J):
  (((∑r∈sr,‖∑i∈si,A r i*b i‖ ^2:O):O):J)= ∑i∈si,∑j∈si,conj (b i)*b j* ∑r∈sr,conj (A r i)*A r j:=by
 have a (z:J):((‖z‖ ^2:O):J)=conj z*z:=by
  rw[<-Î,Χ]
 rw[Ê]
 simp_rw[a]
 simp_rw[map_sum,map_mul,Å,Ä]
 rw[â]
 apply Θ rfl
 intro i hi
 rw[â]
 apply Θ rfl
 intro j hj
 apply Θ rfl
 intro r hr
 ring
lemma Ŷ {ρ ι:Type*}
  [DecidableEq ρ] [DecidableEq ι] (sr:fI ρ) (si:fI ι)
  (A:ρ->ι->J) (b:ι->J)
  (k:ι->ι->O)
  (hk:∀i∈si,∀j∈si,0<=k i j)
  (c:∀i∈si,∀j∈si,k i j=k j i)
  {B:O} (e:∀i∈si,∑j∈si,k i j<=B)
  (d:∀i∈si,∀j∈si,‖∑r∈sr,conj (A r i)*A r j‖ <=k i j):
  ∑r∈sr,‖∑i∈si,A r i*b i‖ ^2<=B*∑i∈si,‖b i‖ ^2:=by
 let bN:J:=∑i∈si,∑j∈si,conj (b i)*b j* ∑r∈sr,conj (A r i)*A r j
 have a:=ŵ sr si A b
 change((∑r∈sr,‖∑i∈si,A r i*b i‖ ^2:O):J)=bN at a
 have f:∑r∈sr,‖∑i∈si,A r i*b i‖ ^2=bN.re:=by
  calc
    ∑r∈sr,‖∑i∈si,A r i*b i‖ ^2=(((∑r∈sr,‖∑i∈si,A r i*b i‖ ^2:O):J)).re:=(oq _).symm
    _=bN.re:=congrArg n a
 calc
  ∑r∈sr,‖∑i∈si,A r i*b i‖ ^2=bN.re:=f
  _<=‖bN‖ :=md bN
  _<=∑i∈si,‖∑j∈si,conj (b i)*b j* ∑r∈sr,conj (A r i)*A r j‖ :=by
    exact ς _ _
  _<=∑i∈si,∑j∈si,‖conj (b i)*b j* ∑r∈sr,conj (A r i)*A r j‖ :=by
    exact Ξ fun i hi=>ς _ _
  _=∑i∈si,∑j∈si,‖b i‖ *‖b j‖ * ‖∑r∈sr,conj (A r i)*A r j‖ :=by
    apply Θ rfl
    intro i hi
    apply Θ rfl
    intro j hj
    simp only[Ã,Ï]
  _<=∑i∈si,∑j∈si,‖b i‖ *‖b j‖ *k i j:=by
    exact Ξ fun i hi=>Ξ fun j hj=>
     κ (d i hi j hj)
       (τ (Ο _) (Ο _))
  _<=B*∑i∈si,‖b i‖ ^2:=be si k hk c e (fun i=>‖b i‖)
lemma Ű {α β:Type*}
  [Fintype α] [Fintype β] [DecidableEq β]
  (e:α->β) (he:ir e)
  (g:β->O) (hg:∀b,0<=g b):
  ∑a,g (e a)<=∑b,g b:=by
 have c:univ.image e⊆(univ:fI β):=by
  exact fun b hb=>gw b
 calc
  ∑a,g (e a)=∑b∈univ.image e,g b:=(gq he.injOn).symm
  _<=∑b,g b:=Φ c (by
     intro b hb d
     exact hg b)
lemma a7 {ci:ℕ} (hD:0<ci) {z:ℚ}
  (e:z.den<=ci) (hz:Ne z 0):
  (1:O)/(ci:O)<=|(z:O)| :=by
 have b:1<=z.num.natAbs:=Ô.2 (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hz))
 have f:(1:O)<=|(z.num:O)| :=by
  calc
    (1:O)<=(z.num.natAbs:O):=by exact_mod_cast b
    _=|(z.num:O)| :=by simp
 have d:0<(ci:O):=by exact_mod_cast hD
 have a:0<(z.den:O):=by exact_mod_cast z.den_pos
 have c:(1:O)/(ci:O)<=1/(z.den:O):=by
  gcongr
 calc
  (1:O)/(ci:O)<=1/(z.den:O):=c
  _<=|(z.num:O)| /(z.den:O):=by gcongr
  _=|(z:O)| :=by
    rw[Rat.cast_def,abs_div,abs_of_pos a]
lemma az {Q:ℕ} (hQ:0<Q) {x y:ℚ}
  (hx:x.den<=Q) (hy:y.den<=Q) (c:Ne x y):
  (1:O)/(Q:O)^2<=|(x:O)-(y:O)| :=by
 let z:ℚ:=x-y
 have d:Ne z 0:=sub_ne_zero.2 c
 have b:z.den<=x.den*y.den:=ix (Ñ x.den_pos y.den_pos) (nI x y)
 have a:z.den<=Q^2:=by
  calc
    z.den<=x.den*y.den:=b
    _<=Q*Q:=gF hx hy
    _=Q^2:=by ring
 simpa[z,kR]using a7 (ci:=Q^2) (o8 hQ) a d
def ĩ (x y:ℚ):O:=min |(x:O)-(y:O)| (1-|(x:O)-(y:O)|)
lemma b0 {Q:ℕ} (hQ:0<Q) {x y:ℚ}
  (o:0<=x) (k:x<1) (n:0<=y) (m:y<1)
  (e:x.den<=Q) (c:y.den<=Q) (j:Ne x y):
  (1:O)/(Q:O)^2<=ĩ x y:=by
 have f:=az hQ e c j
 have a:|x-y| <(1:ℚ):=by
  rw[abs_lt]
  constructor<;>linarith
 let w:ℚ:=1-|x-y|
 have d:0<w:=sub_pos.2 a
 have i:w.den<=Q^2:=by
  have g:(x-y).den<=Q^2:=by
    apply Nat.le_trans
    ·exact ix (Ñ x.den_pos y.den_pos) (nI x y)
    ·simpa[pow_two]using gF e c
  simpa[w]using g
 have b:(1:O)/(Q:O)^2<=|(w:O)| :=by
  simpa only[kR]using a7 (ci:=Q^2) (o8 hQ) i d.ne'
 have h:|(w:O)| =1-|(x:O)-(y:O)| :=by
  rw[abs_of_pos]
  · simp[w]
  · exact_mod_cast d
 rw[ĩ,le_min_iff]
 exact X f (h▸b)
def ø {q:ℕ} (a:(Z q)ˣ):ℚ:=(a.1.val:ℚ)/(q:ℚ)
lemma ł {q:ℕ} [c1 q] (a:(Z q)ˣ):fA a.1.val q:=by
 rw[<-fZ]
 simpa only[jj]using a.isUnit
lemma bf {q:ℕ} [c1 q] (a:(Z q)ˣ):(ø a).den=q:=by
 have b:(0:ℤ)<q:=by exact_mod_cast p q
 have c:fA (a.1.val:ℤ).natAbs (q:ℤ).natAbs:=by
  change fA a.1.val q
  exact ł a
 have d:((ø a).den:ℤ)=(q:ℤ):=by
  simpa[ø]using Rat.den_div_eq_of_coprime b c
 exact Int.ofNat_inj.1 d
lemma a8 {q:ℕ} [c1 q] (a:(Z q)ˣ):(ø a).num=(a.1.val:ℤ):=by
 have b:(0:ℤ)<q:=by exact_mod_cast p q
 have c:fA (a.1.val:ℤ).natAbs (q:ℤ).natAbs:=by
  change fA a.1.val q
  exact ł a
 simpa[ø]using Rat.num_div_eq_of_coprime b c
abbrev Ā (Q:ℕ):=Sigma fun q:{q:ℕ//q∈Icc 1 Q}=>(Z q.1)ˣ
def í {Q:ℕ} (i:Ā Q):ℚ:=ø i.2
lemma Ő {Q:ℕ} (i:Ā Q):(í i).den=i.1.1:=by
 let _:c1 i.1.1:=⟨Ò (Ψ.1 i.1.2).1⟩
 exact bf i.2
lemma ĝ {Q:ℕ} (i:Ā Q):0<=í i:=by
 unfold í ø
 positivity
lemma Ğ {Q:ℕ} (i:Ā Q):í i<1:=by
 let _:c1 i.1.1:=⟨Ò (Ψ.1 i.1.2).1⟩
 unfold í ø
 rw[div_lt_one]
 ·exact_mod_cast lK i.2.val
 ·exact_mod_cast p i.1.1
lemma ī (Q:ℕ):ir (í (Q:=Q)):=by
 intro x y g
 have e:0<x.1.1:=(Ψ.1 x.1.2).1
 have f:0<y.1.1:=(Ψ.1 y.1.2).1
 let _:c1 x.1.1:=⟨e.ne'⟩
 let _:c1 y.1.1:=⟨f.ne'⟩
 have i:x.1.1=y.1.1:=by
  calc
    x.1.1=(í x).den:=(Ő x).symm
    _=(í y).den:=congrArg Rat.den g
    _=y.1.1:=Ő y
 cases x with
 | mk q a=>
    cases y with
    | mk r b=>
       simp only at i
       have k:q=r:=nF i
       subst r
       have h:(a.1.val:ℤ)=(b.1.val:ℤ):=by
         calc
           (a.1.val:ℤ)=(ø a).num:=(a8 a).symm
           _=(ø b).num:=congrArg Rat.num g
           _=(b.1.val:ℤ):=a8 b
       have d:a.1.val=b.1.val:=Int.ofNat_inj.1 h
       have c:a.val=b.val:=me q.1 d
       have j:a=b:=lT c
       subst b
       rfl
lemma ű {Q:ℕ} (hQ:0<Q)
  {x y:Ā Q} (b:Ne x y):
  (1:O)/(Q:O)^2<=ĩ (í x) (í y):=by
 apply b0 hQ
 ·exact ĝ x
 ·exact Ğ x
 ·exact ĝ y
 ·exact Ğ y
 ·rw[Ő]
  exact(Ψ.1 x.1.2).2
 ·rw[Ő]
  exact(Ψ.1 y.1.2).2
 ·intro a
  exact b (ī Q a)
def ì (x:O):J:=circleMap 0 1 (2*π*x)
@[simp]
lemma ŷ (x:O):‖ì x‖ =1:=by
 simp[ì]
@[simp]
lemma bp:ì 0=1:=by
 simp[ì,circleMap_zero]
lemma ē (x y:O):ì (x+y)=ì x*ì y:=by
 simpa[ì,mul_add]using (circleMap_zero_mul 1 1 (2*π*x) (2*π*y)).symm
lemma š (n:ℕ) (x:O):ì ((n:O)*x)=ì x^n:=by
 rw[ì,ì,circleMap_zero,circleMap_zero]
 norm_num
 rw[<-py]
 congr 1
 ring
@[simp]
lemma bq:ì 1=1:=by
 simp[ì,circleMap_zero,os]
@[simp]
lemma b8 (n:ℕ):ì (n:O)=1:=by
 calc
  ì (n:O)=ì ((n:O)*1):=by simp
  _=ì 1^n:=š n 1
  _=1:=by simp
@[simp]
lemma į (x:O):conj (ì x)=ì (-x):=by
 rw[ì,ì,conj_circleMap_zero]
 congr 2
 ring
def ò (N:ℕ) (x:O):J:= ∑j∈range N,ì ((j:O)*x)
lemma bo (N:ℕ) (x:O):conj (ò N x)=ò N (-x):=by
 simp[ò,į]
lemma bg (N:ℕ) (x:O):ò N (1-x)=conj (ò N x):=by
 rw[ò,ò]
 simp_rw[map_sum]
 apply Θ rfl
 intro j hj
 calc
  ì ((j:O)*(1-x))=ì ((j:O)+(-((j:O)*x))):=by
    congr 1
    ring
  _=ì (j:O)*ì (-((j:O)*x)):=ē _ _
  _=1*conj (ì ((j:O)*x)):=by
    rw[b8,į]
  _=conj (ì ((j:O)*x)):=one_mul _
@[simp]
lemma Ž (N:ℕ) (x:O): ‖ò N (-x)‖ =‖ò N x‖ :=by
 rw[<-bo]
 exact Ï _
@[simp]
lemma al (N:ℕ) (x:O): ‖ò N (1-x)‖ =‖ò N x‖ :=by
 rw[bg]
 exact Ï _
@[simp]
lemma ž (N:ℕ) (x:O): ‖ò N |x|‖ =‖ò N x‖ :=by
 by_cases a:0<=x
 ·rw[ψ a]
 ·rw[abs_of_neg (lt_of_not_ge a),Ž]
def þ (x:O):O:=min |x| (1-|x|)
lemma b9 {x:O} (b:Ne x 0) (a:|x| <1):0<þ x:=by
 rw[þ,lt_min_iff]
 exact X (abs_pos.2 b) (sub_pos.2 a)
def ā (N:ℕ) (x:O):O:=(2/(N:O))*‖ò N x‖ ^2
@[simp]
lemma af (N:ℕ) (x:O):ā N (-x)=ā N x:=by
 unfold ā
 rw[Ž]
lemma b1 (N:ℕ) (x:O):0<=ā N x:=by
 unfold ā
 positivity
@[simp]
lemma br (x:O):ā 0 x=0:=by
 simp[ā]
lemma bh (N:ℕ) (x:O): ‖ò N x‖ <=N:=by
 calc
  ‖ò N x‖ <=∑j∈range N,‖ì ((j:O)*x)‖ :=ς _ _
  _=N:=by simp
lemma am (N:ℕ) (x:O):ā N x<=2*N:=by
 by_cases a:N=0
 ·simp[a]
 have c:(0:O)<N:=by exact_mod_cast Á a
 have b:‖ò N x‖ ^2<=(N:O)^2:=by
  exact Α (Ο _) (bh N x) 2
 calc
  ā N x<=(2/(N:O))*(N:O)^2:=by
    exact κ b (by positivity)
  _=2*N:=by field_simp
lemma bi (N:ℕ) (x:O):ò N x=∑j∈range N,ì x^j:=by
 apply Θ rfl
 intro j hj
 exact š j x
lemma au (N:ℕ) (x:O):ò N x*(ì x-1)=ì x^N-1:=by
 rw[bi]
 exact geom_sum_mul (ì x) N
lemma ś {x:O}
  (f:0<=x) (hx:x<=1/2):
  4*x<=‖ì x-1‖ :=by
 have a:0<=π*x:=τ pi_pos.le f
 have b:|π*x| <=π/2:=by
  rw[ψ a]
  nlinarith[ps]
 have c:=Real.mul_abs_le_abs_sin b
 rw[ψ a]at c
 rw[ì,circleMap_zero]
 norm_num
 have d:(2:J)*π*x*Ì=
    Ì*((2*π*x:O):J):=by
  push_cast
  ring
 rw[d,lU]
 rw[show(2*π*x)/2=π*x by ring]
 rw[fT,abs_mul,ψ (by norm_num:(0:O)<=2)]
 have e:2/π*(π*x)=2*x:=by
  field_simp[oe]
 nlinarith[ps]
lemma Ŧ {N:ℕ} {x:O}
  (d:0<x) (hx:x<=1/2):
  ‖ò N x‖ <=1/(2*x):=by
 have e:=ś d.le hx
 have a:=congrArg norm (au N x)
 rw[Ã]at a
 have b:‖ì x^N-1‖ <=2:=by
  calc
    ‖ì x^N-1‖ <= ‖ì x^N‖ +‖(1:J)‖ :=norm_sub_le _ _
    _=2:=by norm_num[ŷ]
 have c:‖ò N x‖ *‖ì x-1‖ <=2:=by
  rw[a]
  exact b
 have g:‖ò N x‖ *(4*x)<=2:=by
  calc
    ‖ò N x‖ *(4*x)<= ‖ò N x‖ *‖ì x-1‖ :=κ e (Ο _)
    _<=2:=c
 have f:‖ò N x‖ *(2*x)<=1:=by
  nlinarith[Ο (ò N x)]
 exact(le_div_iff₀ (mul_pos (by norm_num) d)).2 f
lemma Ĵ {N:ℕ} {x:O}
  (f:Ne x 0) (e:|x| <1):
  ‖ò N x‖ <=1/(2*þ x):=by
 have d:0< |x| :=abs_pos.2 f
 by_cases a:|x| <=1/2
 ·have b:min |x| (1-|x|)=|x| :=min_eq_left (by linarith)
  calc
    ‖ò N x‖ =‖ò N |x|‖ :=(ž N x).symm
    _<=1/(2*|x|):=Ŧ d a
    _=1/(2*þ x):=by rw[þ,b]
 ·have a':1-|x| <=1/2:=by linarith
  have c:0<1-|x| :=sub_pos.2 e
  have b:min |x| (1-|x|)=1-|x| :=min_eq_right (by linarith)
  calc
    ‖ò N x‖ =‖ò N |x|‖ :=(ž N x).symm
    _=‖ò N (1-|x|)‖ :=(al N |x|).symm
    _<=1/(2*(1-|x|)):=Ŧ c a'
    _=1/(2*þ x):=by rw[þ,b]
lemma Ŝ {N:ℕ} (hN:0<N)
  {x:O} (d:Ne x 0) (c:|x| <1):
  ā N x<=1/(2*(N:O)*þ x^2):=by
 have a:=b9 d c
 have b:=Ĵ (N:=N) d c
 have e:‖ò N x‖ ^2<=(1/(2*þ x))^2:=Α (Ο _) b 2
 unfold ā
 calc
  2/(N:O)*‖ò N x‖ ^2<=2/(N:O)*(1/(2*þ x))^2:=by
    exact κ e (by positivity)
  _=1/(2*(N:O)*þ x^2):=by
    field_simp[Ò hN,ne_of_gt a]
lemma Ţ (x y:ℚ):þ ((x:O)-(y:O))=ĩ x y:=rfl
lemma ag {N:ℕ} (hN:0<N)
  {x y:ℚ} (e:0<=x) (b:x<1)
  (d:0<=y) (c:y<1) (h:Ne x y):
  ā N ((x:O)-(y:O))<=1/(2*(N:O)*ĩ x y^2):=by
 have e':(0:O)<=x:=by exact_mod_cast e
 have b':(x:O)<1:=by exact_mod_cast b
 have d':(0:O)<=y:=by exact_mod_cast d
 have c':(y:O)<1:=by exact_mod_cast c
 have a:Ne (x:O) (y:O):=by exact_mod_cast h
 have g:Ne ((x:O)-(y:O)) 0:=sub_ne_zero.2 a
 have f:|(x:O)-(y:O)| <1:=by
  rw[abs_lt]
  constructor<;>linarith
 simpa[Ţ]using Ŝ hN g f
def õ (Q:ℕ):fI (Ā Q):=(Icc 1 Q).attach.sigma fun q=>by
  let:Fintype (Z q.1)ˣ:=kB _
  exact univ
@[simp]
lemma bj {Q:ℕ} (x:Ā Q):x∈õ Q:=by
 rcases x with⟨q,a⟩;simp[õ]
lemma bk {α:Type*} [DecidableEq α] {N:ℕ} (hN:0<N)
  {δ:O} (H:0<δ) (S:fI α) (d f:α->O)
  (hd:∀y∈S,0<=d y)
  (t:∀y∈S,∀z∈S,y≠z->δ<=|d y-d z|)
  (w:∀y∈S,f y<=2*N)
  (x:∀y∈S,0<d y->f y<=1/(2*N*(d y)^2)):
  ∑y∈S,f y<=2*N+3/δ:=by
 let a (y:α):ℕ:=⌊d y/δ⌋₊
 have p:oF a S:=by
  intro y hy z hz e
  by_contra G
  have ø:=gL (div_nonneg (hd y hy) H.le)
  have ö:=Ø (d y/δ)
  have ù:=gL (div_nonneg (hd z hz) H.le)
  have ú:=Ø (d z/δ)
  have î:|d y/δ-d z/δ| <1:=by
    rw[abs_lt];constructor<;>linarith[show(a y:O)=(a z:O) by exact_mod_cast e]
  have q:δ/δ<=|d y-d z| /δ:=Δ (t y hy z hz G) H.le
  rw[div_self H.ne',<-abs_of_pos H,<-abs_div,sub_div]at q
  linarith
 let m:ℕ:=⌊1/((N:O)*δ)⌋₊+1
 let M:ℕ:=(S.image a).sup id+1
 let g (k:ℕ):O:=if k< m then 2*N else 1/(2*N*((k:O)*δ)^2)
 have í:(0:O)<N:=by exact_mod_cast hN
 have ë:∀y∈S,f y<=g (a y):=by
  intro y hy
  dsimp [g]
  split_ifs with o
  · exact w y hy
  · have n:1<=a y:=by omega
    have v:(a y:O)*δ<=d y:=(le_div_iff₀ H).1 (gL (div_nonneg (hd y hy) H.le))
    have c:0<(a y:O)*δ:=by positivity
    exact(x y hy (c.trans_le v)).trans (by gcongr)
 have ì:∑y∈S,f y<=∑k∈range (max m M),g k:=by
  calc∑y∈S,f y<=∑y∈S,g (a y):=Ξ ë
    _=∑k∈S.image a,g k:=(gq fun y hy z hz h=>p hy hz h).symm
    _<=∑k∈range (max m M),g k:=by
     refine Φ (fun k hk=>υ.2 ?_) (fun k _ _=>by dsimp [g];split_ifs<;>positivity)
     have ð:k<=(S.image a).sup id:=le_sup (f:=id) hk
     omega
 have u:∑k∈range (max m M),g k=(∑k∈range m,g k)+∑k∈Ico m (max m M),g k:=by
  rw[<-sum_range_add_sum_Ico _ (le_max_left m M)]
 have ò:∑k∈range m,g k<=2*N+2/δ:=by
  have e:∑k∈range m,g k=(m:O)*(2*N):=by
    calc _=∑_k∈range m,(2*(N:O)):=Θ rfl fun k hk=>by simp[g,υ.1 hk]
     _=_:=by simp
  rw[e]
  have s:((m-1:ℕ):O)<=1/((N:O)*δ):=gL (by positivity)
  have ï':(m:O)=((m-1:ℕ):O)+1:=by dsimp [m];push_cast;ring
  rw[ï',add_mul,one_mul]
  have:((m-1:ℕ):O)*(2*N)<=2/δ:=by
    calc _<=(1/((N:O)*δ))*(2*N):=ν s (by positivity)
     _=2/δ:=by field_simp
  linarith
 have j:∀b,m<=b->∑k∈Ico m b,(1/(k:O)-1/((k:O)+1))=1/(m:O)-1/(b:O):=by
  intro b hb;induction b,hb using jo with
  | base=>simp
  | succ b hb ih=>rw[iw hb,ih];push_cast;ring
 have ô:∑k∈Ico m (max m M),g k<=1/δ:=by
  calc∑k∈Ico m (max m M),g k
     <=∑k∈Ico m (max m M),(1/((N:O)*δ^2))*(1/(k:O)-1/((k:O)+1)):=by
       refine Ξ fun k hk=> ?_
       have ó:m<=k:=(mem_Ico.1 hk).1
       have n:1<=k:=by omega
       have ñ:(1:O)<=k:=by exact_mod_cast n
       have õ:(0:O)<k:=by linarith
       dsimp [g];rw[if_neg (by omega)]
       have r:1/(2*(k:O)^2)<=1/(k:O)-1/((k:O)+1):=by
         rw[show 1/(k:O)-1/((k:O)+1)=1/((k:O)*((k:O)+1)) by field_simp;ring]
         exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
       calc 1/(2*(N:O)*((k:O)*δ)^2)=(1/((N:O)*δ^2))*(1/(2*(k:O)^2)):=by field_simp
         _<=_:=κ r (by positivity)
    _=(1/((N:O)*δ^2))*(1/(m:O)-1/((max m M:ℕ):O)):=by
       rw[<-Ä,j _ (le_max_left m M)]
    _<=(1/((N:O)*δ^2))*(1/(m:O)):=κ (sub_le_self _ (by positivity)) (by positivity)
    _<=(1/((N:O)*δ^2))*((N:O)*δ):=by
       refine κ ?_ (by positivity)
       have o:1/((N:O)*δ)<(m:O):=by
         have:=Ø (1/((N:O)*δ));dsimp [m];push_cast;linarith
       have i:(0:O)< m:=by positivity
       rw[div_le_iff₀ i];have:=(div_lt_iff₀ (show(0:O)<(N:O)*δ by positivity)).1 o;linarith
    _=1/δ:=by field_simp
 linarith[show 2/δ+1/δ=3/δ by ring]
lemma bl {Q N:ℕ} (hQ:0<Q) (hN:0<N) (x:Ā Q): ∑y∈õ Q,ā N ((í x:O)-(í y:O))<=18*((N:O)+(Q:O)^2):=by
 let f (y:Ā Q):O:=ā N ((í x:O)-(í y:O))
 let δ:O:=1/(Q:O)^2
 have j:(0:O)<Q:=by exact_mod_cast hQ
 have H:0<δ:=by positivity
 have a:∀(S:fI (Ā Q)) (s c:O),(s=1\/s=-1)->(∀y∈S,y≠x/\þ ((í x:O)-(í y:O))=s*(í y:O)+c)->
    ∑y∈S,f y<=2*N+3*(Q:O)^2:=by
  intro S s c hs hS
  have g:=bk hN H S (fun y=>s*(í y:O)+c) f
    (fun y hy=>by rw[<-(hS y hy).2];exact le_min (abs_nonneg _) (by
     have o:(0:O)<=í x:=by exact_mod_cast ĝ x
     have n:(í x:O)<1:=by exact_mod_cast Ğ x
     have r:(0:O)<=í y:=by exact_mod_cast ĝ y
     have q:(í y:O)<1:=by exact_mod_cast Ğ y
     rw[sub_nonneg,abs_le];constructor<;>linarith))
    (fun y hy z hz e=>by
     have i:|s*(í y:O)+c-(s*(í z:O)+c)| =|(í y:O)-(í z:O)| :=by
       rcases hs with rfl | rfl
       · simp
       · rw[show(-1:O)*(í y:O)+c-((-1:O)*(í z:O)+c)= -((í y:O)-(í z:O)) by ring,abs_neg]
     rw[i]
     exact(ű hQ e).trans (min_le_left _ _))
    (fun y _=>am N _)
    (fun y hy _=>by
     rw[<-(hS y hy).2,Ţ]
     exact ag hN (ĝ x) (Ğ x)
       (ĝ y) (Ğ y) (fun h=>(hS y hy).1 (ī Q h).symm))
  simpa[δ]using g
 let ce:=(õ Q).erase x
 have m:=(fY ce (fun y=>(í x:O)<(í y:O)) f).symm
 have t:=(fY (ce.filter fun y=>(í x:O)<(í y:O))
  (fun y=>(í y:O)-(í x:O)<=1/2) f).symm
 have p:=(fY (ce.filter fun y=>¬(í x:O)<(í y:O))
  (fun y=>(í x:O)-(í y:O)<=1/2) f).symm
 have i:∑y∈(ce.filter fun y=>(í x:O)<(í y:O)).filter
    (fun y=>(í y:O)-(í x:O)<=1/2),f y<=2*N+3*(Q:O)^2:=
  a _ 1 (-(í x:O)) (gE rfl) fun y hy=>by
    simp only[ce,Ω,jY]at hy
    refine⟨hy.1.1.1,?_⟩
    unfold þ;rw[abs_of_neg (by linarith),min_eq_left (by linarith)];ring
 have w:∑y∈(ce.filter fun y=>(í x:O)<(í y:O)).filter
    (fun y=>¬(í y:O)-(í x:O)<=1/2),f y<=2*N+3*(Q:O)^2:=
  a _ (-1) (1+(í x:O)) (iE rfl) fun y hy=>by
    simp only[ce,Ω,jY]at hy
    refine⟨hy.1.1.1,?_⟩
    unfold þ;rw[abs_of_neg (by linarith),min_eq_right (by linarith)];ring
 have v:∑y∈(ce.filter fun y=>¬(í x:O)<(í y:O)).filter
    (fun y=>(í x:O)-(í y:O)<=1/2),f y<=2*N+3*(Q:O)^2:=
  a _ (-1) (í x:O) (iE rfl) fun y hy=>by
    simp only[ce,Ω,jY]at hy
    have d:(í x:O)≠(í y:O):=fun h=>hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
    refine⟨hy.1.1.1,?_⟩
    unfold þ;rw[abs_of_pos (by linarith[lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]),min_eq_left (by linarith)];ring
 have u:∑y∈(ce.filter fun y=>¬(í x:O)<(í y:O)).filter
    (fun y=>¬(í x:O)-(í y:O)<=1/2),f y<=2*N+3*(Q:O)^2:=
  a _ 1 (1-(í x:O)) (gE rfl) fun y hy=>by
    simp only[ce,Ω,jY]at hy
    have d:(í x:O)≠(í y:O):=fun h=>hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
    refine⟨hy.1.1.1,?_⟩
    unfold þ;rw[abs_of_pos (by linarith[lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]),min_eq_right (by linarith)];ring
 have k:f x<=2*N:=by simpa[f]using am N 0
 have b:=m9 (õ Q) f (bj x)
 change(∑y∈ce,f y)+f x=∑y∈õ Q,f y at b
 linarith[show(0:O)<=N by positivity,show(0:O)<=(Q:O)^2 by positivity]
def Ą {ι:Type*} (L:ℕ) (x:ι->O)
  (r:Fin L×Fin L) (i:ι):J:=ì ((r.1:ℕ)*x i)*ì (-((r.2:ℕ)*x i))
lemma ba {ι:Type*} (L:ℕ) (x:ι->O) (i j:ι): ∑r:Fin L×Fin L,conj (Ą L x r i)*Ą L x r j=ò L (x j-x i)*conj (ò L (x j-x i)):=by
 rw[lr]
 simp_rw[Ą,map_mul,į]
 simp only[neg_neg]
 have b (u v:Fin L):
    (ì (-((u:ℕ)*x i))*ì ((v:ℕ)*x i))*(ì ((u:ℕ)*x j)*ì (-((v:ℕ)*x j)))=ì ((u:ℕ)*(x j-x i))*ì (-((v:ℕ)*(x j-x i))):=by
  calc
    (ì (-((u:ℕ)*x i))*ì ((v:ℕ)*x i))*(ì ((u:ℕ)*x j)*ì (-((v:ℕ)*x j)))=ì (-((u:ℕ)*x i)+(v:ℕ)*x i)*ì ((u:ℕ)*x j+(-((v:ℕ)*x j))):=by
         rw[ē,ē]
    _=ì
       ((-((u:ℕ)*x i)+(v:ℕ)*x i)+((u:ℕ)*x j+(-((v:ℕ)*x j)))):=(ē _ _).symm
    _=ì
       ((u:ℕ)*(x j-x i)+(-((v:ℕ)*(x j-x i)))):=by
     congr 1
     ring
    _=ì ((u:ℕ)*(x j-x i))*ì (-((v:ℕ)*(x j-x i))):=ē _ _
 simp_rw[b]
 simp_rw[<-Ä]
 rw[<-Å]
 have a:(∑u:Fin L,ì ((u:ℕ)*(x j-x i)))=
    ò L (x j-x i):=by
  rw[ò]
  exact(sum_range (fun u=>ì ((u:O)*(x j-x i)))).symm
 have c:(∑v:Fin L,ì (-((v:ℕ)*(x j-x i))))=
    conj (ò L (x j-x i)):=by
  calc
    (∑v:Fin L,ì (-((v:ℕ)*(x j-x i))))= ∑v:Fin L,conj (ì ((v:ℕ)*(x j-x i))):=by
     apply Θ rfl
     intro v hv
     rw[į]
    _=conj (∑v:Fin L,ì ((v:ℕ)*(x j-x i))):=by
     rw[map_sum]
    _=conj (ò L (x j-x i)):=by rw[a]
 rw[a,c]
lemma ah {ι:Type*} {N:ℕ} (hN:0<N)
  (x:ι->O) (i j:ι):
  ‖∑r:Fin (2*N)×Fin (2*N),conj (Ą (2*N) x r i)*Ą (2*N) x r j‖ =(N:O)*ā (2*N) (x j-x i):=by
 rw[ba,Ã,Ï]
 unfold ā
 have a:Ne (N:O) 0:=by exact_mod_cast Ò hN
 push_cast
 field_simp[a]
lemma a9 {Q N:ℕ} (hQ:0<Q) (hN:0<N)
  (b:Ā Q->J):
  ∑r∈(univ:fI (Fin (2*N)×Fin (2*N))),‖∑i∈õ Q,Ą (2*N)
         (fun y=>(í y:O)) r i*b i‖ ^2<=
    ((N:O)*18*((2*N:ℕ)+(Q:O)^2))* ∑i∈õ Q,‖b i‖ ^2:=by
 let a:Ā Q->O:=fun y=>(í y:O)
 let k:Ā Q->Ā Q->O:=fun i j=>
  (N:O)*ā (2*N) (a j-a i)
 apply Ŷ
  (univ:fI (Fin (2*N)×Fin (2*N)))
  (õ Q) (Ą (2*N) a) b k
 ·intro i hi j hj
  dsimp [k]
  exact τ (fF N) (b1 _ _)
 ·intro i hi j hj
  dsimp [k,a]
  congr 1
  rw[show(í j:O)-(í i:O)= -((í i:O)-(í j:O)) by ring,af]
 ·intro i hi
  have c:=bl hQ
    (Ñ (by norm_num:0<2) hN) i
  dsimp [k,a]
  calc
    ∑j∈õ Q,(N:O)*ā (2*N) ((í j:O)-(í i:O))=(N:O)*∑j∈õ Q,ā (2*N) ((í j:O)-(í i:O)):=by
         rw[Ä]
    _=(N:O)*∑j∈õ Q,ā (2*N) ((í i:O)-(í j:O)):=by
     congr 1
     apply Θ rfl
     intro j hj
     rw[show(í j:O)-(í i:O)= -((í i:O)-(í j:O)) by ring,af]
    _<=(N:O)*(18*(((2*N:ℕ):O)+(Q:O)^2)):=by
     gcongr
    _=(N:O)*18*((2*N:ℕ)+(Q:O)^2):=by ring
 ·intro i hi j hj
  simpa using(ah hN a i j).le
def Č {Q:ℕ} (b:Ā Q->J) (n:ℕ):J:= ∑i∈õ Q,ì ((n:O)*(í i:O))*b i
def ė (N:ℕ):Fin N×Fin N->Fin (2*N)×Fin (2*N):=fun p=>
 (⟨p.1.1+p.2.1,by omega⟩,⟨p.2.1,by omega⟩)
lemma ŝ (N:ℕ):ir (ė N):=by
 intro p q b
 have a:p.2.1=q.2.1:=congrArg (fun z=>z.2.1) b
 have c:p.1.1+p.2.1=q.1.1+q.2.1:=
  congrArg (fun z=>z.1.1) b
 apply iJ
 ·apply p9
  omega
 ·apply p9
  exact a
lemma Ų {Q N:ℕ}
  (b:Ā Q->J) (p:Fin N×Fin N):
  ∑i∈õ Q,Ą (2*N) (fun y=>(í y:O))
       (ė N p) i*b i=
    Č b p.1.1:=by
 apply Θ rfl
 intro i hi
 dsimp [Ą,ė,Č]
 congr 1
 rw[<-ē]
 congr 1
 push_cast
 ring
lemma Ş {Q N:ℕ}
  (b:Ā Q->J):
  (N:O)*∑n:Fin N,‖Č b n.1‖ ^2<= ∑r:Fin (2*N)×Fin (2*N),‖∑i∈õ Q,Ą (2*N) (fun y=>(í y:O)) r i*b i‖ ^2:=by
 let g:(Fin (2*N)×Fin (2*N))->O:=fun r=>
  ‖∑i∈õ Q,Ą (2*N) (fun y=>(í y:O)) r i*b i‖ ^2
 have a:=ŝ N
 have c:=Ű (ė N) a g
  (fun r=>Ρ _)
 have d:∑p:Fin N×Fin N,g (ė N p)=
    (N:O)*∑n:Fin N,‖Č b n.1‖ ^2:=by
  rw[lr]
  simp_rw[g,Ų]
  simp only[fL,card_univ,nk,ê]
  rw[Ä]
 rw[<-d]
 exact c
lemma bm {Q N:ℕ} (hQ:0<Q) (hN:0<N)
  (b:Ā Q->J):
  ∑n:Fin N,‖Č b n.1‖ ^2<=36*((N:O)+(Q:O)^2)* ∑i∈õ Q,‖b i‖ ^2:=by
 have c:=Ş (N:=N) b
 have a:=a9 hQ hN b
 have h:(N:O)*∑n:Fin N,‖Č b n.1‖ ^2<=
    (N:O)*(18*(((2*N:ℕ):O)+(Q:O)^2)* ∑i∈õ Q,‖b i‖ ^2):=by
  exact c.trans (by simpa[mul_assoc]using a)
 have d:(0:O)<N:=by exact_mod_cast hN
 have f:∑n:Fin N,‖Č b n.1‖ ^2<=
    18*(((2*N:ℕ):O)+(Q:O)^2)* ∑i∈õ Q,‖b i‖ ^2:=(mul_le_mul_iff_of_pos_left d).1 h
 apply f.trans
 have g:0<=∑i∈õ Q,‖b i‖ ^2:=by positivity
 have e:18*(((2*N:ℕ):O)+(Q:O)^2)<=
    36*((N:O)+(Q:O)^2):=by
  push_cast
  nlinarith[Ρ (Q:O)]
 exact ν e g
def Ă {Q:ℕ} (a:ℕ->J) (N:ℕ)
  (i:Ā Q):J:=
 ∑n∈range N,a n*ì ((n:O)*(í i:O))
lemma an {Q N:ℕ} (a:ℕ->J):(((∑i∈õ Q,‖Ă a N i‖ ^2:O):O):J)= ∑n∈range N,a n*Č (Q:=Q)
       (fun i:Ā Q=>conj (Ă (Q:=Q) a N i)) n:=by
 have b (z:J):((‖z‖ ^2:O):J)=conj z*z:=by
  rw[<-Î,Χ]
 rw[Ê]
 simp_rw[b,Ă,Ä]
 rw[â]
 simp_rw[Č,Ä]
 apply Θ rfl
 intro n hn
 apply Θ rfl
 intro i hi
 ring
lemma b2 {Q N:ℕ} (hQ:0<Q) (hN:0<N)
  (a:ℕ->J):
  ∑i∈õ Q,‖Ă a N i‖ ^2<=36*((N:O)+(Q:O)^2)* ∑n∈range N,‖a n‖ ^2:=by
 let S:Ā Q->J:=fun i=>Ă a N i
 let ce:O:=∑i∈õ Q,‖S i‖ ^2
 let c:O:=∑n∈range N,‖a n‖ ^2
 let b:Ā Q->J:=fun i=>conj (S i)
 let T:ℕ->J:=fun n=>Č b n
 let B:O:=36*((N:O)+(Q:O)^2)
 have e:0<=ce:=by dsimp [ce];positivity
 have k:=an (Q:=Q) (N:=N) a
 change(ce:J)=∑n∈range N,a n*T n at k
 have h:ce=‖∑n∈range N,a n*T n‖ :=by
  calc
    ce=‖(ce:J)‖ :=by simp[ψ e]
    _=‖∑n∈range N,a n*T n‖ :=congrArg norm k
 have o:ce<=∑n∈range N,‖a n‖ *‖T n‖ :=by
  calc
    ce=‖∑n∈range N,a n*T n‖ :=h
    _<=∑n∈range N,‖a n*T n‖ :=ς _ _
    _=∑n∈range N,‖a n‖ *‖T n‖ :=by
     apply Θ rfl
     intro n hn
     rw[Ã]
 have r:ce^2<=(∑n∈range N,‖a n‖ *‖T n‖)^2:=Α e o 2
 have s:=jW (range N)
  (fun n=>‖a n‖) (fun n=>‖T n‖)
 have p:ce^2<=c*∑n∈range N,‖T n‖ ^2:=by
  exact r.trans (by simpa[c]using s)
 have d:=bm hQ hN b
 have j:∑n∈range N,‖T n‖ ^2<=B*ce:=by
  rw[sum_range]
  simpa[T,B,b,ce]using d
 have f:0<=c:=by dsimp [c];positivity
 have t:ce^2<=c*(B*ce):=p.trans (κ j f)
 by_cases m:ce=0
 ·change ce<=B*c
  rw[m]
  dsimp [B,c]
  positivity
 ·have g:0<ce:=lt_of_le_of_ne e (nU m)
  have q:ce<=c*B:=by
    apply(mul_le_mul_iff_of_pos_right g).1
    nlinarith[t]
  change ce<=B*c
  nlinarith
lemma ŧ {q:ℕ} [c1 q]
  (n:ℤ) (u:(Z q)ˣ):
  ì ((n:O)*(ø u:O))=Ε ((n:Z q)*(u:Z q)):=by
 rw[show(n:Z q)*(u:Z q)=(n*u.1.val:ℤ) by norm_num]
 rw[ZMod.stdAddChar_coe]
 rw[ì,circleMap_zero]
 unfold ø
 push_cast
 field_simp[c q]
lemma a2 {q:ℕ} [c1 q]
  (χ:ci q) (f:Z q->J):
  ∑u:(Z q)ˣ,χ (u:Z q)*f u= ∑x:Z q,χ x*f x:=by
 classical
 let s:fI (Z q):=univ.filter IsUnit
 have c:(∑u:(Z q)ˣ,χ (u:Z q)*f u)=
    ∑x∈s,χ x*f x:=by
  apply lD (s:=(univ:fI (Z q)ˣ))
    (t:=s) (fun u hu=>(u:Z q))
  · intro u hu
    simp[s,u.isUnit]
  · intro u hu v hv e
    exact lT e
  · intro x hx
    have a:IsUnit x:=by simpa[s]using hx
    exact⟨a.unit,gw _,a.unit_spec⟩
  · intro u hu
    rfl
 rw[c]
 apply sum_subset (gr _ _)
 intro x g d
 have b:¬IsUnit x:=by simpa[s]using d
 rw[lZ χ b,zero_mul]
def î (a:ℤ->J) (M:ℤ) (N q:ℕ)
  [c1 q] (u:(Z q)ˣ):J:=
 ∑n∈Ioc M (M+(N:ℤ)),a n*Ε ((n:Z q)*(u:Z q))
lemma ĵ {q:ℕ} [c1 q]
  {χ:ci q} (d:IsPrimitive χ)
  (a:ℤ->J) (M:ℤ) (N:ℕ):
  gaussSum χ⁻¹ Ε*ô a M N q χ=ù (î a M N q) χ⁻¹:=by
 classical
 have b:IsPrimitive χ⁻¹:=by
  rw[gu,jw]
  exact d
 have c (n:ℤ):
    ∑u:(Z q)ˣ,χ⁻¹ (u:Z q)*Ε ((n:Z q)*(u:Z q))=χ (n:Z q)*gaussSum χ⁻¹ Ε:=by
  calc
    _=∑x:Z q,χ⁻¹ x*Ε ((n:Z q)*x):=a2 χ⁻¹ _
    _=gaussSum χ⁻¹ (Ε.mulShift (n:Z q)):=by
     simp only[gaussSum,kQ]
    _=_:=by
     simpa using (gaussSum_mulShift_of_isPrimitive Ε b (n:Z q))
 unfold ô ù î
 rw[Ä]
 simp_rw[Å]
 rw[â]
 apply Θ rfl
 intro n hn
 calc
  gaussSum χ⁻¹ Ε*(a n*χ (n:Z q))=a n*(χ (n:Z q)*gaussSum χ⁻¹ Ε):=by ring
  _=a n*∑u:(Z q)ˣ,χ⁻¹ (u:Z q)*Ε ((n:Z q)*(u:Z q)):=by
    rw[c n]
  _=∑u:(Z q)ˣ,a n*(χ⁻¹ (u:Z q)*Ε ((n:Z q)*(u:Z q))):=by
    rw[Ä]
  _=∑u:(Z q)ˣ,a n*Ε ((n:Z q)*(u:Z q))*χ⁻¹ (u:Z q):=by
    apply Θ rfl
    intro u hu
    ring
lemma ŗ {q:ℕ} [c1 q]
  {χ:ci q} (c:IsPrimitive χ)
  (a:ℤ->J) (M:ℤ) (N:ℕ):
  (q:O)*‖ô a M N q χ‖ ^2= ‖ù (î a M N q) χ⁻¹‖ ^2:=by
 have b:IsPrimitive χ⁻¹:=by
  rw[gu,jw]
  exact c
 calc
  (q:O)*‖ô a M N q χ‖ ^2= ‖gaussSum χ⁻¹ Ε‖ ^2* ‖ô a M N q χ‖ ^2:=by
    rw[ļ b]
  _=‖gaussSum χ⁻¹ Ε*ô a M N q χ‖ ^2:=by
    rw[Ã]
    ring
  _=_:=by
    rw[ĵ c a M N]
lemma bb (q:ℕ) (f:ci q->O): ∑χ∈ë q,f χ⁻¹= ∑χ∈ë q,f χ:=by
 classical
 apply lD (s:=ë q) (t:=ë q)
  (fun χ H=>χ⁻¹)
 ·intro χ H
  have a:IsPrimitive χ:=by
    simpa[ë]using H
  have b:IsPrimitive χ⁻¹:=by
    rw[gu,jw]
    exact a
  simpa[ë]using b
 ·intro χ H c d heq
  simpa only[inv_inv]using congrArg Q heq
 ·intro c d
  refine⟨c⁻¹,?_,?_⟩
  · have a:IsPrimitive c:=by
     simpa[ë]using d
    have b:IsPrimitive c⁻¹:=by
     rw[gu,jw]
     exact a
    simpa[ë]using b
  · simp
 ·intro χ H
  rfl
lemma ĺ {q:ℕ} [c1 q]
  (a:ℤ->J) (M:ℤ) (N:ℕ):
  ((q:O)/(φ q:O))* ∑χ∈ë q,‖ô a M N q χ‖ ^2<= ∑u:(Z q)ˣ,‖î a M N q u‖ ^2:=by
 classical
 let b:(Z q)ˣ->J:=î a M N q
 let S:O:=∑χ∈ë q,‖ô a M N q χ‖ ^2
 let ce:O:=∑u:(Z q)ˣ,‖b u‖ ^2
 have e:(q:O)*S=
    ∑χ∈ë q,‖ù b χ⁻¹‖ ^2:=by
  dsimp [S]
  rw[Ä]
  apply Θ rfl
  intro χ H
  have c:IsPrimitive χ:=by
    simpa[ë]using H
  exact ŗ c a M N
 have h:
    (∑χ∈ë q,‖ù b χ⁻¹‖ ^2)= ∑χ∈ë q,‖ù b χ‖ ^2:=by
  exact bb q (fun χ=>‖ù b χ‖ ^2)
 have d:
    ∑χ∈ë q,‖ù b χ‖ ^2<=(φ q:O)*ce:=by
  simpa[ce]using Ŭ b
 have f:(q:O)*S<=(φ q:O)*ce:=by
  rw[e,h]
  exact d
 have g:0<(φ q:O):=by
  exact_mod_cast Nat.totient_pos.2 (p q)
 change((q:O)/(φ q:O))*S<=ce
 calc
  ((q:O)/(φ q:O))*S=((q:O)*S)/(φ q:O):=by ring
  _<=((φ q:O)*ce)/(φ q:O):=by
    exact(div_le_div_iff_of_pos_right g).2 f
  _=ce:=by field_simp
lemma Ŏ {R:Type*} [AddCommMonoid R]
  (f:ℤ->R) (M:ℤ) (N:ℕ):
  ∑n∈Ioc M (M+(N:ℤ)),f n= ∑k∈range N,f (M+(k:ℤ)+1):=by
 induction N with
 | zero=>simp
 | succ N ih=>
    have a:M<=M+(N:ℤ):=by omega
    rw[Nat.cast_succ]
    rw[<-add_assoc]
    rw[<-Finset.insert_Ioc_right_eq_Ioc_add_one a]
    rw[gn]
    ·rw[Finset.sum_range_succ,ih]
     simp[add_comm,add_assoc]
    ·simp
def ÿ (a:ℤ->J) (M:ℤ) (k:ℕ):J:=a (M+(k:ℤ)+1)
lemma Ī
  {Q q:ℕ} [c1 q] (hq:q∈Icc 1 Q)
  (a:ℤ->J) (M:ℤ) (N:ℕ) (u:(Z q)ˣ):
  î a M N q u=ì (((M+1:ℤ):O)*(ø u:O))*Ă (ÿ a M) N ⟨⟨q,hq⟩,u⟩:=by
 rw[î,Ŏ]
 unfold Ă ÿ í
 rw[Ä]
 apply Θ rfl
 intro k hk
 rw[<-ŧ (M+(k:ℤ)+1) u]
 rw[show(((M+(k:ℤ)+1:ℤ):O)*(ø u:O))=(((M+1:ℤ):O)*(ø u:O))+((k:O)*(ø u:O)) by
  push_cast
  ring]
 rw[ē]
 ring
lemma Ē
  {Q q:ℕ} [c1 q] (hq:q∈Icc 1 Q)
  (a:ℤ->J) (M:ℤ) (N:ℕ) (u:(Z q)ˣ):
  ‖î a M N q u‖ = ‖Ă (ÿ a M) N ⟨⟨q,hq⟩,u⟩‖ :=by
 rw[Ī hq a M N u]
 rw[Ã,ŷ,one_mul]
lemma Ũ {Q:ℕ} (f:Ā Q->O): ∑i∈õ Q,f i= ∑q∈(Icc 1 Q).attach,∑u:(Z q.1)ˣ,f ⟨q,u⟩:=by
 unfold õ
 rw[sum_sigma]
def đ (a:ℤ->J) (M:ℤ) (N q:ℕ):O:=if hq:q=0 then 0 else
  letI:c1 q:=⟨hq⟩
  ∑u:(Z q)ˣ,‖î a M N q u‖ ^2
lemma ŏ {q:ℕ} [c1 q]
  (a:ℤ->J) (M:ℤ) (N:ℕ):
  đ a M N q= ∑u:(Z q)ˣ,‖î a M N q u‖ ^2:=by
 simp[đ,c q]
lemma Ļ
  (Q:ℕ) (a:ℤ->J) (M:ℤ) (N:ℕ):
  ∑q∈Icc 1 Q,đ a M N q= ∑i∈õ Q,‖Ă (ÿ a M) N i‖ ^2:=by
 rw[Ũ]
 rw[<-Finset.sum_attach (Icc 1 Q) (đ a M N)]
 apply Θ rfl
 intro q b
 let _:c1 q.1:=⟨Ò (Ψ.1 q.2).1⟩
 rw[ŏ]
 apply Θ rfl
 intro u hu
 rw[Ē q.2 a M N u]
lemma ai (M:ℤ) (N Q:ℕ) (a:ℤ->J)
  (hQ:1<=Q):
  ∑q∈Icc 1 Q,((q:O)/(φ q:O))* ∑χ∈ë q,‖ô a M N q χ‖ ^2<=36*((N:O)+(Q:O)^2)* ∑n∈Ioc M (M+(N:ℤ)),‖a n‖ ^2:=by
 by_cases b:N=0
 ·subst N
  simp[ô]
 have e:0<N:=Á b
 have d:0<Q:=Nat.zero_lt_of_lt hQ
 have c:
    (∑q∈Icc 1 Q,((q:O)/(φ q:O))* ∑χ∈ë q,‖ô a M N q χ‖ ^2)<= ∑q∈Icc 1 Q,đ a M N q:=by
  apply Ξ
  intro q hq
  let _:c1 q:=⟨Ò (Ψ.1 hq).1⟩
  rw[ŏ]
  exact ĺ a M N
 calc
  _<=∑q∈Icc 1 Q,đ a M N q:=c
  _=∑i∈õ Q,‖Ă (ÿ a M) N i‖ ^2:=Ļ Q a M N
  _<=36*((N:O)+(Q:O)^2)* ∑k∈range N,‖ÿ a M k‖ ^2:=b2 d e (ÿ a M)
  _=36*((N:O)+(Q:O)^2)* ∑n∈Ioc M (M+(N:ℤ)),‖a n‖ ^2:=by
    rw[Ŏ (fun n=>‖a n‖ ^2) M N]
    rfl
lemma ų (M N Q:ℕ) (a b:ℕ->J) (hQ:1<=Q): ∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,‖ě a b M N q χ‖ <= √(36*((M:O)+(Q:O)^2)*ú a M)* √(36*((N:O)+(Q:O)^2)*ú b N):=by
 let S:=(Icc 1 Q).sigma ë
 let w (i:Σ q:ℕ,ci q):O:=√((i.1:O)/(φ i.1))
 have d:∀(L:ℕ) (c:ℕ->J),
    ∑i∈S,(w i*‖ñ c L i.1 i.2‖)^2<=36*((L:O)+(Q:O)^2)*ú c L:=fun L c=>by
  have f:∑i∈S,(w i*‖ñ c L i.1 i.2‖)^2=
     ∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,‖ñ c L q χ‖ ^2:=by
    rw[sum_sigma];refine Θ rfl fun q _=> ?_
    rw[Ä];refine Θ rfl fun χ _=> ?_
    dsimp [w];rw[mul_pow,à (by positivity)]
  rw[f];simpa[ñ,ú]using ai 0 L Q (ċ c) hQ
 have g:∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,‖ě a b M N q χ‖ =
    ∑i∈S,(w i*‖ñ a M i.1 i.2‖)*(w i*‖ñ b N i.1 i.2‖):=by
  rw[sum_sigma];refine Θ rfl fun q _=> ?_
  rw[Ä];refine Θ rfl fun χ _=> ?_
  change((q:O)/(φ q))*‖ñ a M q χ*ñ b N q χ‖ =_
  rw[Ã];dsimp [w]
  have e:√((q:O)/(φ q))*√((q:O)/(φ q))=(q:O)/(φ q):=é (by positivity)
  calc((q:O)/(φ q))*(‖ñ a M q χ‖ *‖ñ b N q χ‖)
     =(√((q:O)/(φ q))*√((q:O)/(φ q)))*(‖ñ a M q χ‖ *‖ñ b N q χ‖):=by rw[e]
    _=_:=by ring
 rw[g]
 exact(Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans (σ (Υ (d M a)) (Υ (d N b)) (Τ _) (Τ _))
end
section
open Set
def ï (a b:O):O->J:=(Icc a b).indicator fun _=>1
lemma Ģ (a b:O):R (ï a b):=by
 exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma av (a b:O) (c:a<=b): ∫x:O,ï a b x=(b-a:J):=by
 rw[ï,Â measurableSet_Icc]
 simp[c]
lemma ņ (a b ξ:O) (c:a<=b):𝓕 (ï a b) ξ= ∫x in a..b,Í ((-2*π*Ì*(ξ:J))*x):=by
 rw[Real.fourier_eq]
 simp only[ï,Û,Real.fourierChar_apply]
 rw[gk c,<-integral_Icc_eq_integral_Ioc,<-Â measurableSet_Icc]
 apply hE
 filter_upwards with x
 by_cases d:x∈Icc a b
 ·simp only[z d,smul_eq_mul,mul_one]
  congr 1
  push_cast
  simp
  ring
 ·simp[d]
lemma a3 (a b ξ:O) (c:a<=b) (d:Ne ξ 0):𝓕 (ï a b) ξ=(Í ((-2*π*Ì*(ξ:J))*b)-Í ((-2*π*Ì*(ξ:J))*a))/(-2*π*Ì*(ξ:J)):=by
 rw[ņ a b ξ c]
 have e:Ne (-2*π*Ì*(ξ:J)) 0:=by
  norm_num[d,oe]
 simpa using (integral_exp_mul_complex (a:=a) (b:=b) e)
lemma ę (a b ξ:O) (e:a<=b)
  (f:Ne ξ 0):
  ‖𝓕 (ï a b) ξ‖ <=1/(π*|ξ|):=by
 rw[a3 a b ξ e f,norm_div]
 have c:
    ‖Í ((-2*π*Ì*(ξ:J))*b)-Í ((-2*π*Ì*(ξ:J))*a)‖ <=2:=by
  calc
    _<=‖Í ((-2*π*Ì*(ξ:J))*b)‖ + ‖Í ((-2*π*Ì*(ξ:J))*a)‖ :=norm_sub_le _ _
    _=2:=by
     simp[nJ]
     norm_num
 have d:
    ‖-2*π*Ì*(ξ:J)‖ =2*π*|ξ| :=by
  simp[ψ pi_pos.le,fT]
 rw[d]
 calc
  _<=2/(2*π*|ξ|):=Δ c (by positivity)
  _=1/(π*|ξ|):=by
    field_simp
lemma Ĕ (a b ξ:O) (c:a<=b): ‖𝓕 (ï a b) ξ‖ <=b-a:=by
 calc
  ‖𝓕 (ï a b) ξ‖ <=∫x:O,‖ï a b x‖ :=jX
     Β volume (innerₗ O) (ï a b) ξ
  _=b-a:=by
    simp only[ï,norm_indicator_eq_indicator_norm,norm_one]
    rw[Â measurableSet_Icc]
    simp[c]
def ă (ε L:O):O->J:=(ε:J)⁻¹•
  (ï 0 ε⋆[gJ J J]
    ï (-2*ε) (L+ε))
lemma Ŕ (ε L:O):R (ă ε L):=by
 have h:=(Ģ 0 ε).integrable_convolution
  (gJ J J)
  (Ģ (-2*ε) (L+ε))
 change R (fun x:O=>(ε:J)⁻¹*
  (ï 0 ε⋆[gJ J J]
    ï (-2*ε) (L+ε)) x)
 exact h.const_mul ((ε:J)⁻¹)
lemma Ń (ε L ξ:O):𝓕 (ă ε L) ξ=(ε:J)⁻¹*𝓕 (ï 0 ε) ξ*𝓕 (ï (-2*ε) (L+ε)) ξ:=by
 rw[ă]
 change jA Β volume (innerₗ O)
    ((ε:J)⁻¹•
     (ï 0 ε⋆[gJ J J]
       ï (-2*ε) (L+ε))) ξ=_
 rw[ls]
 simp only[Pi.smul_apply,smul_eq_mul]
 have a:=Real.fourier_mul_convolution_eq
  (Ģ 0 ε)
  (Ģ (-2*ε) (L+ε)) ξ
 change jA Β volume (innerₗ O)
    (ï 0 ε⋆[gJ J J]
     ï (-2*ε) (L+ε)) ξ=_ at a
 rw[a]
 ring
lemma ő (ε L ξ:O)
  (a:0<ε) (hL:0<=L):
  ‖𝓕 (ă ε L) ξ‖ <=L+3*ε:=by
 have b:-2*ε<=L+ε:=by linarith
 have e:‖𝓕 (ï 0 ε) ξ‖ <=ε:=by
  simpa using Ĕ 0 ε ξ a.le
 have d:‖𝓕 (ï (-2*ε) (L+ε)) ξ‖ <=L+3*ε:=by
  convert Ĕ (-2*ε) (L+ε) ξ b using 1
  ring
 have c:‖(ε:J)⁻¹‖ =ε⁻¹:=by
  simp[abs_of_pos a]
 rw[Ń,Ã,Ã,c]
 calc
  ε⁻¹*‖𝓕 (ï 0 ε) ξ‖ * ‖𝓕 (ï (-2*ε) (L+ε)) ξ‖ <=ε⁻¹*ε*(L+3*ε):=by gcongr
  _=L+3*ε:=by field_simp[a.ne']
lemma ş (ε L ξ:O)
  (a:0<ε) (hL:0<=L) (f:Ne ξ 0):
  ‖𝓕 (ă ε L) ξ‖ <=1/(π*|ξ|):=by
 have b:-2*ε<=L+ε:=by linarith
 have e:‖𝓕 (ï 0 ε) ξ‖ <=ε:=by
  simpa using Ĕ 0 ε ξ a.le
 have d:=ę
  (-2*ε) (L+ε) ξ b f
 have c:‖(ε:J)⁻¹‖ =ε⁻¹:=by
  simp[abs_of_pos a]
 rw[Ń,Ã,Ã,c]
 calc
  ε⁻¹*‖𝓕 (ï 0 ε) ξ‖ * ‖𝓕 (ï (-2*ε) (L+ε)) ξ‖ <=ε⁻¹*ε*(1/(π*|ξ|)):=by gcongr
  _=1/(π*|ξ|):=by field_simp[a.ne']
lemma Œ (ε L ξ:O)
  (a:0<ε) (hL:0<=L) (b:Ne ξ 0):
  ‖𝓕 (ă ε L) ξ‖ <=1/(ε*π^2*|ξ| ^2):=by
 have c:-2*ε<=L+ε:=by linarith
 have f:=ę 0 ε ξ a.le b
 have e:=ę
  (-2*ε) (L+ε) ξ c b
 have d:‖(ε:J)⁻¹‖ =ε⁻¹:=by
  simp[abs_of_pos a]
 rw[Ń,Ã,Ã,d]
 calc
  ε⁻¹*‖𝓕 (ï 0 ε) ξ‖ * ‖𝓕 (ï (-2*ε) (L+ε)) ξ‖ <=ε⁻¹*(1/(π*|ξ|))*(1/(π*|ξ|)):=by gcongr
  _=1/(ε*π^2*|ξ| ^2):=by
    field_simp[a.ne',oe,abs_ne_zero.2 b]
def Ď (A:O):O->O:=(Icc 0 A⁻¹).indicator fun _=>A
def ď (A ε:O):O->O:=(Ioc A⁻¹ ε⁻¹).indicator fun x=>x⁻¹
def Ę (ε:O):O->O:=(Ioi ε⁻¹).indicator fun x=>ε⁻¹*x^(-2:O)
def ü (A ε:O):O->O:=Ď A+ď A ε+Ę ε
def Ĉ (A ε:O) (x:O):O:=ü A ε |x|
lemma Ŋ (A:O):R (Ď A):=by
 exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma ŋ (A ε:O) (hA:0<A):R (ď A ε):=by
 have a:ContinuousOn (fun x:O=>x⁻¹) (Icc A⁻¹ ε⁻¹):=
  continuousOn_inv₀.mono fun x hx=>ne_of_gt ((inv_pos.2 hA).trans_le hx.1)
 exact IntegrableOn.integrable_indicator
  (a.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
lemma ŕ (ε:O) (c:0<ε):R (Ę ε):=by
 have b:=integrableOn_Ioi_rpow_of_lt (a:=(-2:O)) (by norm_num)
  (inv_pos.2 c)
 exact IntegrableOn.integrable_indicator (b.const_mul ε⁻¹) measurableSet_Ioi
lemma œ (A ε:O)
  (hA:0<A) (a:0<ε):
  R (ü A ε):=by
 exact((Ŋ A).add (ŋ A ε hA)).add
  (ŕ ε a)
lemma ac (A:O) (hA:0<A): ∫x:O,Ď A x=1:=by
 rw[Ď,Â measurableSet_Icc]
 simp only[integral_const,Measure.real,smul_eq_mul]
 rw[Measure.restrict_apply_univ,nK]
 simp only[sub_zero,lu (inv_nonneg.2 hA.le)]
 field_simp[hA.ne']
lemma ad (A ε:O) (hA:0<A)
  (a:0<ε) (c:ε<=A):
  ∫x:O,ď A ε x=log (A/ε):=by
 have b:A⁻¹<=ε⁻¹:=(inv_le_inv₀ hA a).2 c
 rw[ď,Â measurableSet_Ioc]
 rw[<-gk b]
 rw[integral_inv_of_pos (inv_pos.2 hA) (inv_pos.2 a)]
 congr 1
 field_simp[hA.ne',a.ne']
lemma ao (ε:O) (b:0<ε): ∫x:O,Ę ε x=1:=by
 rw[Ę,Â measurableSet_Ioi]
 rw[gB]
 rw[integral_Ioi_rpow_of_lt (a:=(-2:O)) (by norm_num) (inv_pos.2 b)]
 norm_num[mB,b.ne']
lemma Ř (A ε:O) (hA:0<A)
  (a:0<ε) (b:ε<=A):
  ∫x:O,ü A ε x=2+log (A/ε):=by
 have d:=Ŋ A
 have c:=ŋ A ε hA
 have e:=ŕ ε a
 change∫x:O,(Ď A x+ď A ε x)+Ę ε x=_
 calc
  _=(∫x:O,Ď A x+ď A ε x)+ ∫x:O,Ę ε x:=mN (d.add c) e
  _=((∫x:O,Ď A x)+ ∫x:O,ď A ε x)+ ∫x:O,Ę ε x:=by rw[mN d c]
  _=2+log (A/ε):=by
    rw[ac A hA,ad A ε hA a b,ao ε a]
    ring
lemma Ĺ (A ε x:O)
  (hA:0<A) (g:0<ε) (hx:x<0):
  ü A ε x=0:=by
 have f:0<A⁻¹:=inv_pos.2 hA
 have e:0<ε⁻¹:=inv_pos.2 g
 have b:x∉Icc (0:O) A⁻¹:=fun a=>
  (not_le_of_gt hx) a.1
 have c:x∉Ioc A⁻¹ ε⁻¹:=fun a=>
  (not_lt_of_ge f.le) (a.1.trans hx)
 have d:x∉Ioi ε⁻¹:=fun a=>
  (not_lt_of_ge e.le) (a.trans hx)
 simp[ü,Ď,ď,Ę,b,c,d]
lemma Ľ (A ε:O) (hA:0<A)
  (d:0<ε):R (Ĉ A ε):=by
 have b:=œ A ε hA d
 have a:g8 (Ĉ A ε) (Ioi (0:O)):=by
  refine b.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro x hx
  rw[Ĉ,abs_of_pos (mem_Ioi.1 hx)]
 change g8 (fun x:O=>ü A ε |x|)
  (Ioi (0:O))at a
 have c:g8 (Ĉ A ε) (Iic (0:O)):=by
  rw[<-Measure.map_neg_eq_self (volume:Measure O)]
  let m:MeasurableEmbedding fun x:O=>-x:=(p4 O).measurableEmbedding
  rw[m.integrableOn_map_iff]
  simpa only[my,Ĉ,abs_neg,neg_preimage,neg_Iic,neg_zero]using (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi a)
 rw[<-integrableOn_univ,<-Iic_union_Ioi]
 exact c.union a
lemma a4 (A ε:O) (hA:0<A)
  (b:0<ε) (c:ε<=A):
  ∫x:O,Ĉ A ε x=4+2*log (A/ε):=by
 change∫x:O,ü A ε |x| =_
 rw[integral_comp_abs]
 have a:
    ∫x:O in Ioi 0,ü A ε x= ∫x:O,ü A ε x:=by
  rw[<-Â measurableSet_Ioi]
  apply hE
  filter_upwards[(volume:Measure O).ae_ne 0] with x H
  by_cases d:x∈Ioi (0:O)
  · simp[d]
  · simp only[v,if_neg d]
    exact(Ĺ A ε x hA b
     (lt_of_le_of_ne (not_lt.1 d) H)).symm
 rw[a,Ř A ε hA b c]
 ring
lemma ae {A ε:O} (hA:0<=A) (a:0<=ε) (ξ:O):0<=Ĉ A ε ξ:=by
 unfold Ĉ ü Ď ď Ę
 have c:0<=(Icc (0:O) A⁻¹).indicator (fun _=>A) |ξ| :=jb (fun _ _=>hA) _
 have d:0<=(Ioc A⁻¹ ε⁻¹).indicator (fun x=>x⁻¹) |ξ| :=jb (fun x hx=>inv_nonneg.2 ((inv_nonneg.2 hA).trans hx.1.le)) _
 have b:0<=(Ioi ε⁻¹).indicator (fun x=>ε⁻¹*x^(-2:O)) |ξ| :=jb (fun x hx=>τ (inv_nonneg.2 a) (kG ((inv_nonneg.2 a).trans hx.le) _)) _
 simp only[jS];linarith
lemma ĕ {A ε L:O} (a:0<ε) (hL:0<=L)
  (p:L+3*ε<=A) (ξ:O):
  ‖𝓕 (ă ε L) ξ‖ <=Ĉ A ε ξ:=by
 have n:0<A:=by linarith
 have j:ε<=A:=by linarith
 have m:A⁻¹<=ε⁻¹:=(inv_le_inv₀ n a).2 j
 unfold Ĉ ü Ď ď Ę
 by_cases c:|ξ| <=A⁻¹
 ·have b:|ξ| ∈Icc (0:O) A⁻¹:=⟨abs_nonneg ξ,c⟩
  have e:|ξ| ∉Ioc A⁻¹ ε⁻¹:=fun h=>not_lt_of_ge c h.1
  have d:|ξ| ∉Ioi ε⁻¹:=fun h=>not_lt_of_ge (c.trans m) h
  simp only[jS,z b,gb e,gb d,add_zero]
  exact(ő ε L ξ a hL).trans p
 ·push Not at c
  have f:ξ≠0:=abs_pos.1 ((inv_pos.2 n).trans c)
  by_cases i:|ξ| <=ε⁻¹
  · have g:|ξ| ∉Icc (0:O) A⁻¹:=fun h=>not_lt_of_ge h.2 c
    have b:|ξ| ∈Ioc A⁻¹ ε⁻¹:=⟨c,i⟩
    have d:|ξ| ∉Ioi ε⁻¹:=fun h=>not_lt_of_ge i h
    simp only[jS,gb g,z b,gb d,zero_add,add_zero]
    have o:(1:O)<=π:=by linarith[mb]
    calc‖𝓕 (ă ε L) ξ‖ <=1/(π*|ξ|):=ş ε L ξ a hL f
     _<=1/(1*|ξ|):=one_div_le_one_div_of_le (by positivity) (ν o (abs_nonneg ξ))
     _=|ξ|⁻¹:=by simp
  · push Not at i
    have g:|ξ| ∉Icc (0:O) A⁻¹:=fun h=>not_lt_of_ge h.2 c
    have e:|ξ| ∉Ioc A⁻¹ ε⁻¹:=fun h=>not_lt_of_ge h.2 i
    have b:|ξ| ∈Ioi ε⁻¹:=i
    simp only[jS,gb g,gb e,z b,zero_add]
    have k:(1:O)<=π^2:=by nlinarith[mb]
    calc‖𝓕 (ă ε L) ξ‖ <=1/(ε*π^2*|ξ| ^2):=Œ ε L ξ a hL f
     _<=1/(ε*1*|ξ| ^2):=one_div_le_one_div_of_le (by positivity)
         (ν (κ k a.le) (Ρ _))
     _=ε⁻¹*|ξ| ^(-2:O):=by
         rw[show(-2:O)=-((2:ℕ):O) by norm_num,pn (abs_nonneg ξ),gv]
         field_simp[a.ne',abs_ne_zero.2 f]
lemma Į (ε L:O) (a:0<ε) (hL:0<=L):R (𝓕 (ă ε L)):=(Ľ (L+3*ε) ε (by linarith) a).mono'
  (lv Ú (innerSL O).continuous₂
    (Ŕ ε L)).aestronglyMeasurable
  (æ volume fun ξ=>ĕ a hL le_rfl ξ)
lemma ů (ε L x:O) (a:0<ε) (e:-ε<=x) (f:x<=L+ε):ă ε L x=1:=by
 have c:(fun t:O=>ï 0 ε t*ï (-2*ε) (L+ε) (x-t))=ï 0 ε:=by
  funext t;by_cases b:t∈Icc (0:O) ε
  · have d:x-t∈Icc (-2*ε) (L+ε):=⟨by linarith[b.2],by linarith[b.1]⟩
    simp only[ï,v,if_pos b,if_pos d,one_mul]
  · simp only[ï,v,if_neg b,zero_mul]
 change(ε:J)⁻¹*(∫t:O,ï 0 ε t*ï (-2*ε) (L+ε) (x-t))=1
 rw[c,av 0 ε a.le];norm_num[a.ne']
lemma Ň (ε L x:O) (hx:L+2*ε<x):ă ε L x=0:=by
 have c:(fun t:O=>ï 0 ε t*ï (-2*ε) (L+ε) (x-t))=0:=by
  funext t;by_cases a:t∈Icc (0:O) ε
  · have b:x-t∉Icc (-2*ε) (L+ε):=fun h=>by linarith[a.2,h.2]
    simp only[ï,v,if_pos a,if_neg b,mul_zero];rfl
  · simp only[ï,v,if_neg a,zero_mul];rfl
 change(ε:J)⁻¹*(∫t:O,ï 0 ε t*ï (-2*ε) (L+ε) (x-t))=0
 rw[c];simp
lemma Ķ (ε L x:O) (b:0<ε) (hL:0<=L)
  (a:ContinuousAt (ă ε L) x):
  ă ε L x=∫ξ:O,Β (ξ*x)•𝓕 (ă ε L) ξ:=by
 have h:=(Ŕ ε L).fourierInv_fourier_eq (Į ε L b hL) a
 rw[Real.fourierInv_eq]at h;simpa[mul_comm]using h.symm
end
section
open Finset
lemma Ě (a:ℕ->J) (N q:ℕ) (χ:ci q):ñ a N q χ=∑n∈Icc 1 N,a n*χ (n:Z q):=by
 unfold ñ ô ċ
 simp only[zero_add]
 refine lD (fun n _=>pQ n) ?_ ?_ ?_ ?_
 ·intro n hn;have:=mem_Ioc.1 hn;exact Ψ.2 ⟨by omega,by omega⟩
 ·intro n1 c n2 b h;have:=mem_Ioc.1 c;have:=mem_Ioc.1 b;omega
 ·intro n hn;have:=Ψ.1 hn
  exact⟨(n:ℤ),mem_Ioc.2 ⟨by omega,by omega⟩,by omega⟩
 ·intro n hn;have e:=(mem_Ioc.1 hn).1
  have d:(n.toNat:ℤ)=n:=jL (by omega)
  rw[<-d];simp
lemma û (a:ℕ->J) (N:ℕ):ú a N=ą a N:=by
 unfold ú ą ċ
 refine lD (fun n _=>pQ n) ?_ ?_ ?_ ?_
 ·intro n hn;have:=mem_Ioc.1 hn;exact Ψ.2 ⟨by omega,by omega⟩
 ·intro n1 c n2 b h;have:=mem_Ioc.1 c;have:=mem_Ioc.1 b;omega
 ·intro n hn;have:=Ψ.1 hn
  exact⟨(n:ℤ),mem_Ioc.2 ⟨by omega,by omega⟩,by omega⟩
 ·intro _ _;rfl
lemma Ÿ (X M N:ℕ) (hX:2<=X) (hM:1<=M) (hN:1<=N):16+4*log ((X:O)+1)<=40*log ((X*M*N:ℕ):O):=by
 have e:X<=X*M*N:=by simpa[mul_assoc]using gF (gg X hM) hN
 have f:(2:O)<=X:=by exact_mod_cast hX
 have g:(X:O)<=((X*M*N:ℕ):O):=by exact_mod_cast e
 have a:(1/2:O)<=log 2:=by
  have:=gP (x:=(1:O)) (by norm_num);norm_num at this;linarith
 have d:(1/2:O)<=log ((X*M*N:ℕ):O):=
  a.trans (Γ (by norm_num) (by linarith))
 have c:(X:O)+1<=((X*M*N:ℕ):O)^2:=by nlinarith
 have b:log ((X:O)+1)<=2*log ((X*M*N:ℕ):O):=by
  have:=Γ (by positivity) c
  simpa[log_pow]using this
 linarith
lemma ğ (X M N Q:ℕ) (a b:ℕ->J)
  (hX:2<=X) (hQ:1<=Q):
  ∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,Ė a b M N X χ<=(16+4*log ((X:O)+1))*(√(36*((M:O)+(Q:O)^2)*ú a M)* √(36*((N:O)+(Q:O)^2)*ú b N)):=by
 let ε:O:=(log ((X+1:ℕ):O)-log X)/4
 let A:O:=log X+3*ε
 have ď:(2:O)<=X:=by exact_mod_cast hX
 have f:0<ε:=by
  dsimp [ε];have:=mV (by positivity) (show(X:O)<((X+1:ℕ):O) by push_cast;linarith);linarith
 have ö:0<A:=by dsimp [A];linarith[ω X]
 have ò:ε<=A:=by dsimp [A];linarith[ω X]
 let t (ξ:O) (c:ℕ->J) (n:ℕ):J:=Β (ξ*log n)•c n
 let P q (χ:ci q) (ξ:O):J:=ě (t ξ a) (t ξ b) M N q χ
 let Mf:O->O:=Ĉ A ε
 have s:∀ξ c L,ú (t ξ c) L=ú c L:=fun ξ c L=>by
  rw[û,û]
  unfold ą;exact Θ rfl fun n _=>by simp[t]
 have h:∀ξ q (χ:ci q),
    P q χ ξ=∑m∈Icc 1 M,∑n∈Icc 1 N,Β (ξ*log ((m*n:ℕ):O))•
     (a m*b n*χ ((m*n:ℕ):Z q)):=by
  intro ξ q χ;dsimp [P];unfold ě
  rw[Ě,Ě,sum_mul_sum]
  refine Θ rfl fun m hm=>Θ rfl fun n hn=> ?_
  have Ć:(0:O)< m:=by exact_mod_cast(show 0< m by have:=(Ψ.1 hm).1;omega)
  have Ā:(0:O)<n:=by exact_mod_cast(show 0<n by have:=(Ψ.1 hn).1;omega)
  have ā:Β (ξ*log ((m*n:ℕ):O))=
     Β (ξ*log m)*Β (ξ*log n):=by
    rw[Ó,Þ Ć.ne' Ā.ne',mul_add,kP]
  rw[ā];simp only[t,Û,Circle.coe_mul,Ó,map_mul];ring
 have i:∀q (χ:ci q),Continuous (P q χ):=fun q χ=>by
  have Ă:P q χ=fun ξ=>∑m∈Icc 1 M,∑n∈Icc 1 N,
     ((Β (ξ*log ((m*n:ℕ):O)):J)*(a m*b n*χ ((m*n:ℕ):Z q))):=by
    funext ξ;rw[h];exact Θ rfl fun _ _=>Θ rfl fun _ _=>rfl
  rw[Ă];refine continuous_finsetSum _ fun m _=>continuous_finsetSum _ fun n _=> ?_
  exact(nL continuous_subtype_val (Ú.comp (continuous_id.mul continuous_const))).mul continuous_const
 have g:R Mf:=Ľ A ε ö f
 have e:∀ξ,0<=Mf ξ:=ae ö.le f.le
 have d:∀q (χ:ci q),R fun ξ=>Mf ξ*‖P q χ ξ‖ :=fun q χ=>by
  let B:O:=∑m∈Icc 1 M,∑n∈Icc 1 N,‖a m*b n*χ ((m*n:ℕ):Z q)‖
  refine(g.mul_const B).mono'
    (g.aestronglyMeasurable.mul (i q χ).norm.aestronglyMeasurable)
    (æ volume fun ξ=> ?_)
  rw[norm_of_nonneg (τ (e ξ) (Ο _))]
  refine κ ?_ (e ξ)
  rw[h];exact(ς _ _).trans (Ξ fun m _=>(ς _ _).trans (Ξ fun n _=>by simp))
 have w:∀q (χ:ci q),
    Ė a b M N X χ<=∫ξ,Mf ξ*‖P q χ ξ‖ :=fun q χ=>by
  refine ny _ _ fun Y hY=> ?_
  have Ą:Y<=X:=Õ (υ.1 hY)
  rcases Y with _ | Y
  · have č:ð a b M N 0 q χ=0:=by
     unfold ð;refine Ç fun m hm=>Ç fun n hn=> ?_
     have:=(Ψ.1 hm).1;have:=(Ψ.1 hn).1;have:=Ñ (by omega:0< m) (by omega:0<n);simp[show¬m*n<=0 by omega]
    rw[č,norm_zero];exact gV fun ξ=>τ (e ξ) (Ο _)
  · set Y':=Y+1
    let co:=𝓕 (ă ε (log Y'))
    have Ď:4*ε<=log ((Y'+1:ℕ):O)-log Y':=by
     have õ:(0:O)<Y':=by exact_mod_cast(show 1<=Y' by omega)
     have ù:(0:O)<X:=by linarith
     have ì:log ((X+1:ℕ):O)-log X=log (1+1/(X:O)):=by
       rw[<-kO (by positivity) ù.ne'];congr 1;push_cast;field_simp
     have ÿ:log ((Y'+1:ℕ):O)-log Y'=log (1+1/(Y':O)):=by
       rw[<-kO (by positivity) õ.ne'];congr 1;push_cast;field_simp
     have Č:(1:O)+1/(X:O)<=1+1/(Y':O):=by gcongr
     dsimp [ε];rw[show 4*((log ((X+1:ℕ):O)-log X)/4)=log ((X+1:ℕ):O)-log X by ring,ì,ÿ]
     exact Γ (by positivity) Č
    have ø:∀k:ℕ,1<=k->(if k<=Y' then(1:J)else 0)=∫ξ,Β (ξ*log k)•co ξ:=fun k þ=>by
     have ċ:0<=log k:=ω k
     by_cases í:k<=Y'
     · rw[if_pos í]
       have Ċ:log k<=log Y':=Γ (by exact_mod_cast þ) (by exact_mod_cast í)
       have p:ContinuousAt (ă ε (log Y')) (log k):=
         (continuousAt_const:ContinuousAt (fun _:O=>(1:J)) (log k)).congr_of_eventuallyEq
           (jd (isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩) fun y hy=>
            ů ε (log Y') y f hy.1.le hy.2.le)
       rw[<-ů ε (log Y') (log k) f (by linarith) (by linarith)]
       exact Ķ ε (log Y') (log k) f (ω Y') p
     · rw[if_neg í]
       have ï:log Y'+2*ε<log k:=by
         have:=Γ (by positivity) (by exact_mod_cast(show Y'+1<=k by omega):((Y'+1:ℕ):O)<=k);linarith
       have p:ContinuousAt (ă ε (log Y')) (log k):=
         (continuousAt_const:ContinuousAt (fun _:O=>(0:J)) (log k)).congr_of_eventuallyEq
           (jd (isOpen_Ioi.mem_nhds ï) fun y hy=>Ň ε (log Y') y hy)
       rw[<-Ň ε (log Y') (log k) ï]
       exact Ķ ε (log Y') (log k) f (ω Y') p
    have j:R co:=Į ε (log Y') f (ω Y')
    have o:∀m n:ℕ,R fun ξ=>
       Β (ξ*log ((m*n:ℕ):O))•co ξ*(a m*b n*χ ((m*n:ℕ):Z q)):=fun m n=>by
     have ì:R fun ξ=>Β (ξ*log ((m*n:ℕ):O))•co ξ:=
       j.norm.mono'
         ((nL continuous_subtype_val (Ú.comp (continuous_id.mul continuous_const))).aestronglyMeasurable.mul j.aestronglyMeasurable)
         (æ volume fun ξ=>by simp)
     exact ì.mul_const _
    have ü:ð a b M N Y' q χ=∫ξ,co ξ*P q χ ξ:=by
     unfold ð
     calc _=∑m∈Icc 1 M,∑n∈Icc 1 N,∫ξ,Β (ξ*log ((m*n:ℕ):O))•co ξ*(a m*b n*χ ((m*n:ℕ):Z q)):=by
           refine Θ rfl fun m hm=>Θ rfl fun n hn=> ?_
           rw[mm,<-ø (m*n) (Ñ (Ψ.1 hm).1 (Ψ.1 hn).1)];split_ifs<;>simp
       _=∑m∈Icc 1 M,∫ξ,∑n∈Icc 1 N,Β (ξ*log ((m*n:ℕ):O))•co ξ*(a m*b n*χ ((m*n:ℕ):Z q)):=Θ rfl fun m _=>(gU _ fun n _=>o m n).symm
       _=∫ξ,∑m∈Icc 1 M,∑n∈Icc 1 N,Β (ξ*log ((m*n:ℕ):O))•co ξ*(a m*b n*χ ((m*n:ℕ):Z q)):=(gU _ fun m _=>gK _ fun n _=>o m n).symm
       _=_:=hE (æ volume fun ξ=>by
           dsimp only;symm;rw[h,Ä]
           refine Θ rfl fun m _=> ?_;rw[Ä];refine Θ rfl fun n _=> ?_;simp only[Û];ring)
    have ô:log Y'+3*ε<=A:=by
     dsimp [A];linarith[Γ (show(0:O)<Y' by exact_mod_cast(show 1<=Y' by omega)) (show(Y':O)<=X by exact_mod_cast Ą)]
    have î:∀ξ,‖co ξ*P q χ ξ‖ <=Mf ξ*‖P q χ ξ‖ :=fun ξ=>by
     rw[Ã];exact ν (ĕ f (ω Y') ô ξ) (Ο _)
    have v:R fun ξ=>‖co ξ*P q χ ξ‖ :=
     (d q χ).mono' ((j.aestronglyMeasurable.mul (i q χ).aestronglyMeasurable).norm)
       (æ volume fun ξ=>by rw[norm_of_nonneg (Ο _)];exact î ξ)
    rw[ü]
    exact(ij _).trans (oz v (d q χ) î)
 let K:O:=√(36*((M:O)+(Q:O)^2)*ú a M)* √(36*((N:O)+(Q:O)^2)*ú b N)
 have r:(fun ξ=>Mf ξ*∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,‖P q χ ξ‖)=
    fun ξ=>∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,(Mf ξ*‖P q χ ξ‖):=by
  funext ξ;rw[Ä];refine Θ rfl fun q _=> ?_
  rw[<-mul_assoc,mul_comm (Mf ξ),mul_assoc,Ä]
 have x:R fun ξ=>Mf ξ*∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,‖P q χ ξ‖ :=by
  rw[r];exact gK _ fun q _=>(gK _ fun χ _=>d q χ).const_mul _
 have u:∫ξ,Mf ξ<=16+4*log ((X:O)+1):=by
  dsimp [Mf];rw[a4 A ε ö f ò]
  have ý:1/((X:O)+1)<=log ((X+1:ℕ):O)-log X:=by
    have ì:=è (show(0:O)<(X:O)/((X:O)+1) by positivity)
    rw[kO (by positivity) (by positivity)]at ì
    have ÿ:(X:O)/((X:O)+1)-1=-(1/((X:O)+1)):=by field_simp;ring
    push_cast;linarith
  have z:1/(4*((X:O)+1))<=ε:=by
    have:1/(4*((X:O)+1))=(1/((X:O)+1))/4:=by field_simp
    dsimp [ε];linarith
  have ó:A<=2*((X:O)+1):=by
    have đ:log X<=(X:O)-1:=è (by positivity)
    have Đ:log ((X+1:ℕ):O)<=(X:O):=by
     have:=è (show(0:O)<((X+1:ℕ):O) by positivity)
     have:((X+1:ℕ):O)-1=(X:O):=by push_cast;ring
     linarith
    dsimp [A,ε];linarith[ω X]
  have ñ:A/ε<=8*((X:O)+1)^2:=
    (div_le_div₀ (by positivity) ó (by positivity) z).trans (by field_simp;ring_nf;rfl)
  have ć:log 8<=6:=by
    rw[show(8:O)=2^(3:ℕ) by norm_num,log_pow]
    have:=è (show(0:O)<2 by norm_num);push_cast;linarith
  have ĉ:log (A/ε)<=6+2*log ((X:O)+1):=by
    calc log (A/ε)<=log (8*((X:O)+1)^2):=Γ (by positivity) ñ
     _=log 8+2*log ((X:O)+1):=by rw[Þ (by norm_num) (by positivity),log_pow];ring
     _<=_:=by linarith
  linarith
 calc _<=∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,∫ξ,Mf ξ*‖P q χ ξ‖ :=
       Ξ fun q _=>κ (Ξ fun χ _=>w q χ) (by positivity)
  _=∑q∈Icc 1 Q,∫ξ,((q:O)/(φ q))*∑χ∈ë q,(Mf ξ*‖P q χ ξ‖):=Θ rfl fun q _=>by rw[<-gU _ fun χ _=>d q χ,<-gB]
  _=∫ξ,∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,(Mf ξ*‖P q χ ξ‖):=(gU _ fun q _=>(gK _ fun χ _=>d q χ).const_mul _).symm
  _=∫ξ,Mf ξ*∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,‖P q χ ξ‖ :=by rw[<-r]
  _<=∫ξ,Mf ξ*K:=oz x (g.mul_const K) fun ξ=>
     κ (by simpa only[K,P,s]using ų M N Q (t ξ a) (t ξ b) hQ) (e ξ)
  _=(∫ξ,Mf ξ)*K:=mm K _
  _<=(16+4*log ((X:O)+1))*K:=ν u (by dsimp [K];positivity)
def a5 {R:Type*} [Zero R] (a:ArithmeticFunction R)
  (b:ℕ):ArithmeticFunction R:=
 ⟨fun n=>if n<=b then a n else 0,by simp⟩
@[simp]
def Đ (u:ℕ):ArithmeticFunction O:=a5 Λ u
def ň (v:ℕ):ArithmeticFunction O:=a5 μ v
def ģ (v:ℕ):ArithmeticFunction O:=ň v*gM
def Ĥ (u v:ℕ):ArithmeticFunction O:=Đ u*ň v*ζ
def ĥ (u v:ℕ):ArithmeticFunction O:=(gM-Đ u*ζ)*(μ-ň v)
def Ċ (a:ArithmeticFunction O)
  (y:ℕ) (f:ℕ->J):J:= ∑n∈Icc 1 y,(a n:J)*f n
def ř (y:ℕ) (f:ℕ->J):J:=Ċ Λ y f
def ľ (v y:ℕ) (f:ℕ->J):J:=Ċ (ģ v) y f
def Ł (u v y:ℕ) (f:ℕ->J):J:=Ċ (Ĥ u v) y f
def Ĭ (u v y:ℕ) (f:ℕ->J):J:=Ċ (ĥ u v) y f
def Ź (u y:ℕ) (f:ℕ->J):J:=Ċ (Đ u) y f
lemma ap (u v:ℕ):Λ=ģ v-Ĥ u v+ĥ u v+Đ u:=by
 have a:
    ζ*μ=1:=kI
 calc
  Λ=gM*μ:=ArithmeticFunction.log_mul_moebius_eq_vonMangoldt.symm
  _=ģ v-Ĥ u v+ĥ u v+Đ u:=by
    calc
     gM*μ=ģ v-Ĥ u v+ĥ u v+Đ u+Đ u*(ζ*μ-1):=by
         unfold ģ Ĥ ĥ
         ring
     _=_:=by rw[a];simp
lemma b3 (v n:ℕ):ģ v n= ∑pr∈β n,(if pr.1<=v then
       (μ pr.1)
     else 0)*log pr.2:=by
 unfold ģ
 rw[θ]
 apply Θ rfl
 intro pr a
 simp[ň,a5,nM]
lemma b4 (u v n:ℕ):Ĥ u v n= ∑pr∈β n,(∑fc∈β pr.1,(if fc.1<=u then Λ fc.1 else 0)*(if fc.2<=v then
           (μ fc.2)
         else 0))*
       (ζ pr.2):=by
 unfold Ĥ
 rw[θ]
 apply Θ rfl
 intro pr b
 apply congrArg (fun value:O=>
  value*(ζ pr.2))
 rw[θ]
 apply Θ rfl
 intro fc a
 simp[Đ,ň,a5]
lemma ź (u:ℕ):gM-Đ u*ζ=(Λ-Đ u)*ζ:=by
 rw[<-Ù]
 ring
lemma b5 (u v n:ℕ):ĥ u v n= ∑pr∈β n,(∑fc∈β pr.1,(if fc.1<=u then 0 else Λ fc.1)*(ζ fc.2))*(if pr.2<=v then 0 else
         (μ pr.2)):=by
 rw[ĥ,ź]
 rw[θ]
 apply Θ rfl
 intro pr f
 have c:
    ((Λ-Đ u)*ζ) pr.1= ∑fc∈β pr.1,(if fc.1<=u then 0 else Λ fc.1)*(ζ fc.2):=by
  rw[θ]
  apply Θ rfl
  intro fc e
  have d:
     (Λ-Đ u) fc.1=if fc.1<=u then 0 else Λ fc.1:=by
    change Λ fc.1-(if fc.1<=u then Λ fc.1 else 0)=_
    by_cases a:fc.1<=u<;>simp[a]
  rw[d]
 have b:
    (μ-ň v) pr.2=if pr.2<=v then 0 else
       (μ pr.2):=by
  change(μ pr.2)-(if pr.2<=v then
     (μ pr.2)else 0)=_
  by_cases a:pr.2<=v<;>simp[a]
 rw[c,b]
lemma b6 {X u M N Q A B:O} (hX:0<=X) (hu:0<u) (hM:0<=M) (hN:0<=N)
  (hQ:0<=Q) (g:M*N<=X) (c:u<=2*M) (hA:0<=A) (hB:0<=B)
  (e:4*M^2*N*Q^2<=4*A^2) (h:X*Q/√u<=B):
  √(((2*M+Q^2)*(2*M))*((N+Q^2)*N))<=2*X+2*B+2*A+2*(√X*Q^2):=by
 refine sqrt_le_iff.2 ⟨by positivity,?_⟩
 have j:4*M^2*N^2<=4*X^2:=by nlinarith[τ hM hN]
 have k:2*M*N^2*Q^2<=4*B^2:=by
  have b:M*N^2*u<=2*X^2:=by
    have:=κ c (show 0<=M*N^2 by positivity)
    nlinarith[τ hM hN]
  have a:=(le_div_iff₀ hu).2 b
  have f:2*M*N^2*Q^2<=4*(X*Q/√u)^2:=by
    rw[div_pow,mul_pow,à hu.le]
    calc 2*M*N^2*Q^2=2*(M*N^2)*Q^2:=by ring
     _<=2*(2*X^2/u)*Q^2:=ν (κ a (by norm_num)) (Ρ _)
     _=4*(X^2*Q^2/u):=by ring
  nlinarith[show 0<=X*Q/√u by positivity]
 have i:2*M*N*Q^4<=4*(√X*Q^2)^2:=by
  rw[mul_pow,à hX];nlinarith[å hQ 4]
 have d:((2*M+Q^2)*(2*M))*((N+Q^2)*N)=
    4*M^2*N^2+4*M^2*N*Q^2+2*M*N^2*Q^2+2*M*N*Q^4:=by ring
 rw[d];nlinarith[show 0<=√X*Q^2 by positivity]
lemma ţ (a b:ℕ->J) (X Q:ℕ) (hX:2<=X) (hQ:1<=Q)
  (P:ℕ->Prop) [DecidablePred P] (ú:a 1=0)
  (ha:∀m,1<=m->‖a m‖ <=log m) (hb:∀n,1<=n->n<=X->‖b n‖ <=1)
  (ì:∀k≤L 2 X,¬P k-> ∀m,2^k< m->m<=2*2^k->∀n,1<=n->n<=X/2^k->a m*b n=0)
  (cg:O) (hC:0<=cg)
  (z:∀k≤L 2 X,P k-> √((((2*(2^k:ℕ):O)+(Q:O)^2)*(2*(2^k:ℕ):O))*((((X/2^k:ℕ):O)+(Q:O)^2)*((X/2^k:ℕ):O)))<=cg):
  ∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,(range (X+1)).sup' (by simp) (fun Y=>
     ‖∑m∈Icc 1 Y,∑n∈Icc 1 (Y/m),a m*b n*χ ((m*n:ℕ):Z q)‖)<=
    11520*log X^3*cg:=by
 let K:=(range (L 2 X+1)).filter P
 let c (k m:ℕ):J:=if 2^k< m/\m<=2*2^k then a m else 0
 have v:∀Y≤X,∀q (χ:ci q),
    ∑m∈Icc 1 Y,∑n∈Icc 1 (Y/m),a m*b n*χ ((m*n:ℕ):Z q)= ∑k∈K,ð (c k) b (2*2^k) (X/2^k) Y q χ:=by
  intro Y G q χ
  have ô:∀m∈Icc 1 Y,a m=∑k∈range (L 2 X+1),c k m:=by
    intro m hm
    have ā:=(Ψ.1 hm).1;have Ă:m<=X:=(Ψ.1 hm).2.trans G
    by_cases t:m=1
    ·subst t;rw[ú];symm;refine Ç fun k _=> ?_
     have:1<=2^k:=Nat.one_le_pow k 2 (by omega);simp[c]
    ·set r:=L 2 (m-1)
     have g:2^r< m:=by have:=Ü 2 (show m-1≠0 by omega);dsimp [r];omega
     have ù:m<=2*2^r:=by have:=ko (by omega:1<2) (m-1);rw[pow_succ']at this;dsimp [r];omega
     rw[sum_eq_single r]
     · simp[c,g,ù]
     · intro k _ hk;simp only[c,ite_eq_right_iff];intro⟨t',ò'⟩;exfalso;apply hk
       exact(Nat.log_eq_iff (iE ⟨by omega,by omega⟩)|>.2 ⟨by omega,by rw[pow_succ'];omega⟩).symm
     · intro h;exact absurd (υ.2 (kc (mf (by omega)))) h
  have t:∑m∈Icc 1 Y,∑n∈Icc 1 (Y/m),a m*b n*χ ((m*n:ℕ):Z q)=
     ∑k∈range (L 2 X+1),∑m∈Icc 1 Y,∑n∈Icc 1 (Y/m),c k m*b n*χ ((m*n:ℕ):Z q):=by
    calc _=∑m∈Icc 1 Y,∑n∈Icc 1 (Y/m),(∑k∈range (L 2 X+1),c k m)*b n*χ ((m*n:ℕ):Z q):=
          Θ rfl fun m hm=>Θ rfl fun n _=>by rw[<-ô m hm]
     _=∑m∈Icc 1 Y,∑k∈range (L 2 X+1),∑n∈Icc 1 (Y/m),c k m*b n*χ ((m*n:ℕ):Z q):=Θ rfl fun m _=>by simp_rw[Å];exact â
     _=_:=â
  rw[t]
  have ò:∀k∈range (L 2 X+1),
     ∑m∈Icc 1 Y,∑n∈Icc 1 (Y/m),c k m*b n*χ ((m*n:ℕ):Z q)=ð (c k) b (2*2^k) (X/2^k) Y q χ:=by
    intro k _;unfold ð
    rw[sum_sigma',sum_sigma']
    refine sum_bij_ne_zero (fun x _ _=>x) ?_ (fun _ _ _ _ _ _ h=>h) ?_ ?_
    ·rintro⟨m,n⟩ hx H;simp only[mem_sigma,Ψ]at hx⊢
     have g:2^k< m/\m<=2*2^k:=by by_contra hc;simp[c,hc]at H
     have d:m*n<=Y:=by simpa[Ð]using(À (by omega:0< m)).1 hx.2.2
     have ó:n<=X/2^k:=(À (by positivity)).2 (by
       calc n*2^k<=n*m:=gg n g.1.le
         _=m*n:=Ð n m
         _<=X:=d.trans G)
     exact⟨⟨hx.1.1,g.2⟩,⟨hx.2.1,ó⟩⟩
    ·rintro⟨m,n⟩ hy H;simp only[mem_sigma,Ψ]at hy
     have d:m*n<=Y:=by by_contra hc;simp[hc]at H
     refine⟨⟨m,n⟩,mem_sigma.2 ⟨Ψ.2 ⟨hy.1.1,(Ö m (by omega:0<n)).trans d⟩,
       Ψ.2 ⟨hy.2.1,(À (by omega:0< m)).2 (by simpa[Ð]using d)⟩⟩,
       by simpa[d]using H,rfl⟩
    ·rintro⟨m,n⟩ hx _;simp only[mem_sigma,Ψ]at hx
     have d:m*n<=Y:=by simpa[Ð]using(À (by omega:0< m)).1 hx.2.2
     simp[d]
  rw[Θ rfl ò];symm
  refine sum_subset (gr _ _) fun k hk ï=> ?_
  unfold ð
  refine Ç fun m _=>Ç fun n hn=> ?_
  by_cases e:2^k< m/\m<=2*2^k
  · simp[c,e,ì k (Nat.lt_succ_iff.1 (υ.1 hk)) (fun hp=>ï (Ω.2 ⟨hk,hp⟩)) m e.1 e.2 n (Ψ.1 hn).1 (Ψ.1 hn).2]
  · simp[c,e]
 have i:∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,
    (range (X+1)).sup' (by simp) (fun Y=>
     ‖∑m∈Icc 1 Y,∑n∈Icc 1 (Y/m),a m*b n*χ ((m*n:ℕ):Z q)‖)<=
    ∑k∈K,∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,Ė (c k) b (2*2^k) (X/2^k) X χ:=by
  calc _<=∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,∑k∈K,Ė (c k) b (2*2^k) (X/2^k) X χ:=
        Ξ fun q _=>κ (Ξ fun χ _=>
          ny _ _ fun Y hY=>by
            rw[v Y (Õ (υ.1 hY)) q χ]
            exact(ς _ _).trans (Ξ fun k _=>
             ã (f:=fun y=>‖ð (c k) b (2*2^k) (X/2^k) y q χ‖) hY)) (by positivity)
    _=_:=by simp_rw[â (s:=ë _),Ä];exact â
 have ö:0<=log X:=ω X
 have p:∀k∈K,∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,
    Ė (c k) b (2*2^k) (X/2^k) X χ<=2880*log X^2*cg:=by
  intro k hk
  have o:k<=L 2 X:=Nat.lt_succ_iff.1 (υ.1 (Ω.1 hk).1)
  let M:ℕ:=2*2^k;let N:ℕ:=X/2^k
  have j:=ğ X M N Q (c k) b hX hQ
  rw[û,û]at j
  have õ:ą (c k) M<=(M:O)*log M^2:=by
    calc∑m∈Icc 1 M,‖c k m‖ ^2<=∑_m∈Icc 1 M,log M^2:=Ξ fun m hm=>by
         have ø:‖c k m‖ <=log M:=by
           by_cases î:2^k< m/\m<=M
           ·dsimp [c];rw[if_pos î]
            exact(ha m (Ψ.1 hm).1).trans (Γ (by exact_mod_cast(Ψ.1 hm).1) (by exact_mod_cast î.2))
           ·rw[show c k m=0 by simp[c,M,î],norm_zero];exact ω _
         exact Α (Ο _) ø 2
     _=_:=by simp
  have ñ:ą b N<=N:=by
    calc∑n∈Icc 1 N,‖b n‖ ^2<=∑_n∈Icc 1 N,(1:O):=Ξ fun n hn=>by
         have:=hb n (Ψ.1 hn).1 ((Ψ.1 hn).2.trans (iv X _))
         nlinarith[Ο (b n)]
     _=_:=by simp
  have ý:16+4*log ((X:O)+1)<=40*log X:=by
    simpa using Ÿ X 1 1 hX (by norm_num) (by norm_num)
  have ü:log M<=2*log X:=by
    have í:2^k<=X:=(jB (by omega) o).trans (Ü 2 (by omega))
    dsimp [M];rw[Ó,jZ,Þ (by norm_num) (by positivity)]
    linarith[Γ (by norm_num) (show(2:O)<=X by exact_mod_cast hX),
     Γ (by positivity) (show((2^k:ℕ):O)<=X by exact_mod_cast í)]
  have u:√(36*((M:O)+(Q:O)^2)*ą (c k) M)*
     √(36*((N:O)+(Q:O)^2)*ą b N)<=36*log M*cg:=by
    calc _<=√(36*((M:O)+(Q:O)^2)*((M:O)*log M^2))* √(36*((N:O)+(Q:O)^2)*N):=
          σ (Υ (κ õ (by positivity)))
            (Υ (κ ñ (by positivity))) (Τ _) (Τ _)
     _=36*log M*√((((M:O)+(Q:O)^2)*M)*(((N:O)+(Q:O)^2)*N)):=by
         rw[<-og (by positivity),
           show 36*((M:O)+(Q:O)^2)*((M:O)*log M^2)*(36*((N:O)+(Q:O)^2)*N)=
            (36*log M)^2*((((M:O)+(Q:O)^2)*M)*(((N:O)+(Q:O)^2)*N)) by ring,
           og (Ρ _),mO (by have:=ω M;positivity)]
     _<=36*log M*cg:=by
         refine κ ?_ (by have:=ω M;positivity)
         simpa[M,N,Ó,jZ]using z k o (Ω.1 hk).2
  calc _<=(16+4*log ((X:O)+1))*(36*log M*cg):=
        j.trans (κ u (by have:=Ý (show(1:O)<=X+1 by linarith[show(2:O)<=X by exact_mod_cast hX]);positivity))
    _<=(40*log X)*(36*(2*log X)*cg):=by gcongr
    _=2880*log X^2*cg:=by ring
 have w:(K.card:O)<=4*log X:=by
  have þ:(L 2 X:O)*log 2<=log X:=by
    simpa[log_pow]using Γ (by positivity) (show((2:O)^L 2 X)<=X by exact_mod_cast Ü 2 (by omega))
  have ÿ:(1/2:O)<=log 2:=by have:=gP (x:=(1:O)) (by norm_num);norm_num at this;linarith
  have Ā:(K.card:O)<=L 2 X+1:=by exact_mod_cast(iC _ _).trans (by simp)
  nlinarith[Γ (by norm_num) (show(2:O)<=X by exact_mod_cast hX)]
 calc _<=∑_k∈K,(2880*log X^2*cg):=i.trans (Ξ p)
  _=(K.card:O)*(2880*log X^2*cg):=by simp
  _<=(4*log X)*(2880*log X^2*cg):=ν w (by positivity)
  _=11520*log X^3*cg:=by ring
def Ć (u v X q:ℕ) (χ:ci q):O:=(range (X+1)).sup' (by simp) fun Y=>‖Ĭ u v Y (fun n=>χ (n:Z q))‖
def ń (u v X Q:ℕ):O:= ∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,Ć u v X q χ
def Ġ (X u Q:ℕ):O:=2*(X:O)+4*((X:O)*Q/√u)+2*(√X*(Q:O)^2)
lemma Ť (u X Q:ℕ) (hu:1<=u) (hX:2<=X) (hQ:1<=Q):ń u u X Q<=11520*log X^3*Ġ X u Q:=by
 let a (m:ℕ):J:=((∑p∈β m,(if p.1<=u then(0:O)else Λ p.1)*ζ p.2:O):J)
 let b (n:ℕ):J:=if n<=u then 0 else((μ n:O):J)
 have s:∀Y q (χ:ci q),
    Ĭ u u Y (fun n=>χ (n:Z q))=
     ∑m∈Icc 1 Y,∑n∈Icc 1 (Y/m),a m*b n*χ ((m*n:ℕ):Z q):=by
  intro Y q χ;unfold Ĭ Ċ
  simp_rw[b5,Ê,Ë,Å]
  rw[<-č (fun m n=>a m*b n*χ ((m*n:ℕ):Z q)) Y]
  refine Θ rfl fun k _=>Θ rfl fun p hp=> ?_
  rw[(γ.1 hp).1];dsimp [a,b];by_cases h:p.2<=u<;>simp[h]
 have d:ń u u X Q=∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,
    (range (X+1)).sup' (by simp) (fun Y=>
     ‖∑m∈Icc 1 Y,∑n∈Icc 1 (Y/m),a m*b n*χ ((m*n:ℕ):Z q)‖):=by
  unfold ń Ć;simp_rw[s]
 rw[d]
 have e:∀m≤u,a m=0:=fun m hm=>by
  dsimp [a];rw[oO];refine Ç fun p hp=> ?_
  have:p.1<=u:=((Ö p.1 (Á (η hp))).trans_eq (γ.1 hp).1).trans hm
  simp[this]
 refine ţ a b X Q hX hQ (fun k=>u<2*2^k/\u<X/2^k)
  (e 1 hu) ?_ ?_ ?_ (Ġ X u Q) (by unfold Ġ;positivity) ?_
 ·intro m _
  have v:0<=∑p∈β m,(if p.1<=u then(0:O)else Λ p.1)*ζ p.2:=
    Æ fun p hp=>by by_cases h:p.1<=u<;>simp[h,Μ (η hp)]
  have r:∑p∈β m,(if p.1<=u then(0:O)else Λ p.1)*ζ p.2<=log m:=by
    calc _<=∑p∈β m,Λ p.1*ζ p.2:=
          Ξ fun p hp=>by by_cases h:p.1<=u<;>simp[h,Μ (η hp)]
     _=(Λ*ζ) m:=(θ (f:=Λ) (g:=ζ) (n:=m)).symm
     _=log m:=by rw[Ù];rfl
  simpa only[a,É,fT,ψ v]using r
 ·intro n _ _;dsimp [b];by_cases h:n<=u
  · simp[h]
  · rw[if_neg h];rcases Κ n with h0 | h0 | h0<;>simp[h0]
 ·intro k _ x m _ z n _ y
  by_cases w:u<2*2^k
  · simp[b,show n<=u by omega]
  · simp[e m (by omega)]
 ·intro k _ ⟨w,h2⟩
  have t:((2^k:ℕ):O)*((X/2^k:ℕ):O)<=X:=by exact_mod_cast(show 2^k*(X/2^k)<=X by simpa[Ð]using l1 X (2^k))
  have c:(0:O)<u:=by exact_mod_cast(show 0<u by omega)
  have j:4*((2^k:ℕ):O)^2*((X/2^k:ℕ):O)*(Q:O)^2<=4*((X:O)*Q/√u)^2:=by
    have o:((2^k:ℕ):O)^2*((X/2^k:ℕ):O)*u<=(X:O)^2:=by
     calc _<=((2^k:ℕ):O)^2*((X/2^k:ℕ):O)*((X/2^k:ℕ):O):=
           κ (by exact_mod_cast h2.le) (by positivity)
       _=(((2^k:ℕ):O)*((X/2^k:ℕ):O))^2:=by ring
       _<=(X:O)^2:=by nlinarith[show(0:O)<=((2^k:ℕ):O)*((X/2^k:ℕ):O) by positivity]
    have i:=(le_div_iff₀ c).2 o
    rw[div_pow,mul_pow,à c.le]
    calc 4*((2^k:ℕ):O)^2*((X/2^k:ℕ):O)*(Q:O)^2=
         4*(((2^k:ℕ):O)^2*((X/2^k:ℕ):O))*(Q:O)^2:=by ring
     _<=4*((X:O)^2/u)*(Q:O)^2:=ν (κ i (by norm_num)) (Ρ _)
     _=4*((X:O)^2*(Q:O)^2/u):=by ring
  have ì:=b6 (by positivity) c (by positivity) (by positivity) (by positivity)
    t (by exact_mod_cast w.le) (by positivity) (by positivity) j le_rfl
  unfold Ġ;linarith
def ö (_:ℤ):J:=1
lemma ĭ
  {q:ℕ} [c1 q] (M:ℤ) (N:ℕ) (u:(Z q)ˣ):
  ‖î ö M N q u‖ = ‖ò N (ø u:O)‖ :=by
 have a:q∈Icc 1 q:=Ψ.2 ⟨p q,le_rfl⟩
 rw[Ē a
  ö M N u]
 simp[Ă,ÿ,ö,ò,í]
lemma ax {q:ℕ} [c1 q] (hq:1<q) (u:(Z q)ˣ):0<u.1.val:=by
 have a:=ł u
 have c:Ne u.1.val 0:=by
  intro b
  have:q=1:=by simpa[b]using a
  omega
 exact Á c
lemma ŭ (N:ℕ) {q:ℕ} [c1 q]
  (hq:1<q) (u:(Z q)ˣ):
  ‖ò N (ø u:O)‖ <=((q:O)/2)*(((u.1.val:O))⁻¹+((q-u.1.val:ℕ):O)⁻¹):=by
 have e:0<(q:O):=by exact_mod_cast(lt_trans fS hq)
 have g:0<u.1.val:=ax hq u
 have i:0<(u.1.val:O):=by exact_mod_cast g
 have c:u.1.val<q:=lK u.val
 have n:u.1.val<=q:=c.le
 have h:0<q-u.1.val:=mG c
 have j:0<((q-u.1.val:ℕ):O):=by exact_mod_cast h
 have d:(ø u:O)=(u.1.val:O)/(q:O):=by
  unfold ø
  push_cast
  rfl
 have b:0<(ø u:O):=by rw[d];positivity
 have m:(ø u:O)<1:=by
  rw[d,div_lt_one e]
  exact_mod_cast c
 have o:=Ĵ (N:=N)
  b.ne' (by rw[abs_of_pos b];exact m)
 apply o.trans
 rw[þ,abs_of_pos b]
 by_cases k:(ø u:O)<=1-(ø u:O)
 ·rw[min_eq_left k,d]
  have a:1/(2*((u.1.val:O)/(q:O)))=
     ((q:O)/2)*(u.1.val:O)⁻¹:=by
    field_simp[e.ne',i.ne']
  rw[a]
  exact κ
    (le_add_of_nonneg_right (inv_nonneg.2 j.le)) (by positivity)
 ·rw[min_eq_right (le_of_not_ge k),d]
  have f:1-(u.1.val:O)/(q:O)=
     ((q-u.1.val:ℕ):O)/(q:O):=by
    rw[gl n]
    field_simp[e.ne']
  rw[f]
  have a:1/(2*(((q-u.1.val:ℕ):O)/(q:O)))=
     ((q:O)/2)*((q-u.1.val:ℕ):O)⁻¹:=by
    field_simp[e.ne',j.ne']
  rw[a]
  exact κ
    (le_add_of_nonneg_left (inv_nonneg.2 i.le)) (by positivity)
def ĉ (q a:ℕ):O:=((q:O)/2)*(((a:O))⁻¹+((q-a:ℕ):O)⁻¹)
def ũ (q:ℕ):fI ℕ:=univ.image fun u:(Z q)ˣ=>u.1.val
lemma aq {q:ℕ} [c1 q] (hq:1<q):ũ q⊆Ico 1 q:=by
 intro a ha
 rw[ũ]at ha
 rcases Finset.mem_image.1 ha with⟨u,hu,rfl⟩
 exact mem_Ico.2 ⟨ax hq u,lK u.val⟩
lemma Ś {q:ℕ} [c1 q]: ∑u:(Z q)ˣ,ĉ q u.1.val= ∑a∈ũ q,ĉ q a:=by
 rw[ũ]
 symm
 apply gq
 intro u hu v hv b
 apply lT
 exact me q b
lemma Ů (q:ℕ) (hq:1<=q): ∑a∈Ico 1 q,ĉ q a=(q:O)*(harmonic (q-1):O):=by
 have d:
    (∑a∈Ico 1 q,((q-a:ℕ):O)⁻¹)= ∑a∈Ico 1 q,(a:O)⁻¹:=by
  simpa using
    (Finset.sum_Ico_reflect (fun a:ℕ=>(a:O)⁻¹) 1
     (m:=q) (n:=q) (by omega))
 have c:Ico 1 q=Icc 1 (q-1):=by
  ext a
  simp only[mem_Ico,Ψ]
  omega
 have b:
    (∑a∈Ico 1 q,(a:O)⁻¹)=(harmonic (q-1):O):=by
  rw[c,harmonic_eq_sum_Icc]
  simp only[mr,mv,ku]
 unfold ĉ
 rw[<-Ä]
 rw[È]
 rw[d,b]
 ring
lemma ť (M:ℤ) (N:ℕ)
  {q:ℕ} [c1 q] (hq:1<q):
  ∑u:(Z q)ˣ,‖î ö M N q u‖ <=(q:O)*(harmonic (q-1):O):=by
 calc
  (∑u:(Z q)ˣ,‖î ö M N q u‖)= ∑u:(Z q)ˣ,‖ò N (ø u:O)‖ :=by
    apply Θ rfl
    intro u hu
    exact ĭ M N u
  _<=∑u:(Z q)ˣ,ĉ q u.1.val:=by
    apply Ξ
    intro u hu
    exact ŭ N hq u
  _=∑a∈ũ q,ĉ q a:=Ś
  _<=∑a∈Ico 1 q,ĉ q a:=by
    apply Φ (aq hq)
    intro a c b
    unfold ĉ
    positivity
  _=(q:O)*(harmonic (q-1):O):=Ů q hq.le
lemma Ż (q:ℕ) (hq:1<q):(harmonic (q-1):O)<=2*log (2*(q:O)):=by
 have g:1<=q:=hq.le
 have b:0<q-1:=mG hq
 have c:0<((q-1:ℕ):O):=by exact_mod_cast b
 have d:((q-1:ℕ):O)<=(q:O):=by
  exact_mod_cast kh q 1
 have f:log ((q-1:ℕ):O)<=log (q:O):=Γ c d
 have i:0<=log (q:O):=Ý (by exact_mod_cast g)
 have e:(1/2:O)<=log 2:=by
  have h:=gP (x:=(1:O)) (by norm_num)
  norm_num at h⊢
  linarith
 have a:log (2*(q:O))=
    log 2+log (q:O):=by
  rw[Þ (by norm_num:Ne (2:O) 0)]
  exact_mod_cast(Ò (lt_trans fS hq))
 calc
  (harmonic (q-1):O)<=1+log ((q-1:ℕ):O):=harmonic_le_one_add_log (q-1)
  _<=2*log (2*(q:O)):=by
    rw[a]
    linarith
lemma aa (M:ℤ) (N:ℕ)
  {q:ℕ} [c1 q] (hq:1<q):
  ∑u:(Z q)ˣ,‖î ö M N q u‖ <=2*(q:O)*log (2*(q:O)):=by
 calc
  _<=(q:O)*(harmonic (q-1):O):=ť M N hq
  _<=(q:O)*(2*log (2*(q:O))):=by
    exact κ (Ż q hq) (by positivity)
  _=2*(q:O)*log (2*(q:O)):=by ring
lemma Ņ (M:ℤ) (N:ℕ)
  {q:ℕ} [c1 q] (hq:1<q)
  (χ:ci q):
  ‖ù
     (î ö M N q) χ‖ <=
    2*(q:O)*log (2*(q:O)):=by
 unfold ù
 calc
  ‖∑u:(Z q)ˣ,î ö M N q u*χ (u:Z q)‖ <= ∑u:(Z q)ˣ,‖î ö M N q u*χ (u:Z q)‖ :=ς _ _
  _=∑u:(Z q)ˣ,‖î ö M N q u‖ :=by
    apply Θ rfl
    intro u hu
    rw[Ã,l6,mul_one]
  _<=_:=aa M N hq
lemma bn {q:ℕ} [c1 q] (hq:1<q)
  {χ:ci q}
  (g:IsPrimitive χ) (M:ℤ) (N:ℕ):
  ‖ô ö M N q χ‖ <=2*√(q:O)*log (2*(q:O)):=by
 have d:IsPrimitive χ⁻¹:=by
  rw[gu,jw]
  exact g
 have b:0<=(q:O):=by positivity
 have c:0<√(q:O):=sqrt_pos.2 (by
  exact_mod_cast(lt_trans fS hq))
 have f:‖gaussSum χ⁻¹ Ε‖ =√(q:O):=by
  have i:=ļ d
  nlinarith[à b,Ο (gaussSum χ⁻¹ Ε),Τ (q:O)]
 have a:=congrArg norm
  (ĵ g ö M N)
 rw[Ã,f]at a
 have h:=Ņ M N hq χ⁻¹
 have e:
    √(q:O)* ‖ô ö M N q χ‖ <= √(q:O)*(2*√(q:O)*log (2*(q:O))):=by
  calc
    _=‖ù
       (î ö M N q) χ⁻¹‖ :=a
    _<=2*(q:O)*log (2*(q:O)):=h
    _=√(q:O)*(2*√(q:O)*log (2*(q:O))):=by
     let L:O:=log (2*(q:O))
     change 2*(q:O)*L= √(q:O)*(2*√(q:O)*L)
     calc
       2*(q:O)*L=2*(√(q:O)*√(q:O))*L:=by
         rw[é b]
       _=_:=by ring
 exact(mul_le_mul_iff_of_pos_left c).1 e
lemma a0 {q:ℕ} (hq:1<q) {χ:ci q}
  (a:χ.IsPrimitive) (N:ℕ):
  ‖∑n∈Icc 1 N,χ (n:Z q)‖ <=2*√q*log (2*q):=by
 have:c1 q:=⟨by omega⟩
 have h:=bn hq a 0 N
 have b:ô ö 0 N q χ=∑n∈Icc 1 N,χ (n:Z q):=by
  change ñ (fun _=>(1:J)) N q χ=_
  simpa using Ě (fun _=>(1:J)) N q χ
 rwa[b]at h
lemma ar {q:ℕ} (hq:1<q) {χ:ci q}
  (e:χ.IsPrimitive) {L X:ℕ} (o:L<=X):
  ‖∑n∈Icc 1 L,(log n:J)*χ (n:Z q)‖ <=4*√q*log (2*q)*log ((X+1:ℕ):O):=by
 let S (k:ℕ):J:=∑n∈Icc 1 k,χ (n:Z q)
 let PV:O:=2*√q*log (2*q)
 have i:0<=PV:=by
  have:(1:O)<=2*q:=by exact_mod_cast(show 1<=2*q by omega)
  dsimp [PV];have:=Ý this;positivity
 have g:∀k:ℕ,‖S k‖ <=PV:=fun k=>a0 hq e k
 have a:∀k:ℕ,∑n∈Icc 1 k,(log n:J)*χ (n:Z q)=
    (log k:J)*S k-∑j∈Icc 1 (k-1),((log ((j+1:ℕ):O)-log j:O):J)*S j:=by
  intro k;induction k with
  | zero=>simp[S]
  | succ k ih=>
    rcases k with _ | k
    ·simp[S]
    ·rw[gO (by omega),ih]
     have f:χ ((k+1+1:ℕ):Z q)=S (k+2)-S (k+1):=by
       dsimp [S];rw[gO (by omega)];ring
     rw[f,show k+1+1-1=(k+1-1)+1 by omega,
       gO (by omega),show k+1-1+1=k+1 by omega]
     push_cast;ring
 have c:∀k:ℕ,1<=k->∑j∈Icc 1 (k-1),(log ((j+1:ℕ):O)-log j)=log k:=by
  intro k hk;induction k with
  | zero=>omega
  | succ k ih=>
    rcases k with _ | k
    ·simp
    ·rw[show k+1+1-1=(k+1-1)+1 by omega,gO (by omega),
       ih (by omega),show k+1-1+1=k+1 by omega];ring
 rcases L with _ | L
 ·simp only[show Icc 1 0= ∅ by decide,sum_empty,norm_zero]
  exact τ (by dsimp [PV]at i;linarith) (ω (X+1))
 ·rw[a (L+1)]
  have b:log ((L+1:ℕ):O)<=log ((X+1:ℕ):O):=
    Γ (by positivity) (by exact_mod_cast(show L+1<=X+1 by omega))
  have p:‖(log ((L+1:ℕ):O):J)*S (L+1)‖ <=log ((L+1:ℕ):O)*PV:=by
    rw[Ã,É,fT,ψ (ω _)]
    exact κ (g _) (ω _)
  have r:‖∑j∈Icc 1 L,((log ((j+1:ℕ):O)-log j:O):J)*S j‖ <=log ((L+1:ℕ):O)*PV:=by
    calc _<=∑j∈Icc 1 L,‖((log ((j+1:ℕ):O)-log j:O):J)*S j‖ :=ς _ _
     _<=∑j∈Icc 1 L,(log ((j+1:ℕ):O)-log j)*PV:=by
       refine Ξ fun j hj=> ?_
       have d:0<=log ((j+1:ℕ):O)-log j:=by
         have m:0<j:=by have:=(Ψ.1 hj).1;omega
         have:=Γ (show(0:O)<j by exact_mod_cast m) (show(j:O)<=((j+1:ℕ):O) by exact_mod_cast j9 j)
         linarith
       rw[Ã,É,fT,ψ d]
       exact κ (g j) d
     _=(∑j∈Icc 1 L,(log ((j+1:ℕ):O)-log j))*PV:=(Å ..).symm
     _=log ((L+1:ℕ):O)*PV:=by
       have h:=c (L+1) (by omega)
       simp only[gS]at h;rw[h]
  calc _<=‖(log ((L+1:ℕ):O):J)*S (L+1)‖ +‖∑j∈Icc 1 L,((log ((j+1:ℕ):O)-log j:O):J)*S j‖ :=norm_sub_le _ _
    _<=2*PV*log ((L+1:ℕ):O):=by linarith
    _<=2*PV*log ((X+1:ℕ):O):=κ b (by positivity)
    _=4*√q*log (2*q)*log ((X+1:ℕ):O):=by dsimp [PV];ring
def ó (u v m:ℕ):O:= ∑p∈β m,(if p.1<=u then Λ p.1 else 0)*(if p.2<=v then μ p.2 else 0)
lemma Ħ (u v m:ℕ):
  |ó u v m| <=log m:=by
 calc|ó u v m|
    <=∑p∈β m,|(if p.1<=u then Λ p.1 else 0)*(if p.2<=v then μ p.2 else 0)| :=ia _ _
  _<=∑p∈β m,Λ p.1*ζ p.2:=by
     refine Ξ fun p hp=> ?_
     have a:|if p.1<=u then Λ p.1 else 0| <=Λ p.1:=by
       by_cases h:p.1<=u<;>simp[h,ψ Ζ]
     have b:|if p.2<=v then μ p.2 else 0| <=1:=by
       by_cases h:p.2<=v
       · rw[if_pos h];rcases Κ p.2 with h0 | a' | b'
         · simp[h0]
         · simp[a']
         · simp[b']
       · simp[h]
     have c:ζ p.2=1:=by
       simp[Μ (η hp)]
     rw[abs_mul,c,mul_one]
     exact(σ a b (abs_nonneg _) Ζ).trans (by simp)
  _=(Λ*ζ) m:=(θ (f:=Λ) (g:=ζ) (n:=m)).symm
  _=log m:=by rw[Ù];rfl
def ć (u v Y q:ℕ) (χ:ci q):J:= ∑m∈(Icc 1 Y).filter (fun m=>u< m),∑n∈Icc 1 (Y/m),(ó u v m:J)*χ ((m*n:ℕ):Z q)
def ý (u v X q:ℕ) (χ:ci q):O:=(range (X+1)).sup' (by simp) fun Y=>‖ć u v Y q χ‖
def ķ (u v X Q:ℕ):O:= ∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,ý u v X q χ
def ħ (X u Q:ℕ):O:=2*(X:O)+2*((X:O)*Q/√u)+2*((u:O)*√X*Q)+2*(√X*(Q:O)^2)
lemma Š (u X Q:ℕ) (hu:1<=u) (hX:2<=X) (hQ:1<=Q):ķ u u X Q<=11520*log X^3*ħ X u Q:=by
 let a (m:ℕ):J:=if u< m then(ó u u m:J)else 0
 have i:∀Y q (χ:ci q),
    ć u u Y q χ= ∑m∈Icc 1 Y,∑n∈Icc 1 (Y/m),a m*1*χ ((m*n:ℕ):Z q):=by
  intro Y q χ;unfold ć;rw[ç]
  exact Θ rfl fun m _=>by by_cases h:u< m<;>simp[a,h]
 have c:ķ u u X Q=∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,
    (range (X+1)).sup' (by simp) (fun Y=>
     ‖∑m∈Icc 1 Y,∑n∈Icc 1 (Y/m),a m*1*χ ((m*n:ℕ):Z q)‖):=by
  unfold ķ ý;simp_rw[i]
 rw[c]
 refine ţ a (fun _=>1) X Q hX hQ (fun k=>u<2*2^k/\2^k<u*u)
  (by simp[a];omega) ?_ (fun _ _ _=>by simp) ?_ (ħ X u Q)
  (by unfold ħ;positivity) ?_
 ·intro m _;dsimp [a];by_cases h:u< m
  · rw[if_pos h,É,fT];exact Ħ u u m
  · simp[h,ω]
 ·intro k _ o m t s n _ _
  by_cases b:u<2*2^k
  · have r:ó u u m=0:=by
     unfold ó;refine Ç fun p hp=> ?_
     by_cases d:p.1<=u/\p.2<=u
     · exfalso;have:=(γ.1 hp).1;have:=gF d.1 d.2;omega
     · by_cases b':p.1<=u<;>by_cases j':p.2<=u<;>simp_all
    simp[a,r]
  · simp[a,show¬u< m by omega]
 ·intro k _ ⟨b,j⟩
  have e:((2^k:ℕ):O)*((X/2^k:ℕ):O)<=X:=by exact_mod_cast(show 2^k*(X/2^k)<=X by simpa[Ð]using l1 X (2^k))
  have f:((2^k:ℕ):O)<=(u:O)^2:=by exact_mod_cast(show 2^k<=u^2 by simpa[pow_two]using j.le)
  have g:4*((2^k:ℕ):O)^2*((X/2^k:ℕ):O)*(Q:O)^2<=4*((u:O)*√X*Q)^2:=by
    have b':((2^k:ℕ):O)^2*((X/2^k:ℕ):O)<=(u:O)^2*X:=by
     calc _=((2^k:ℕ):O)*(((2^k:ℕ):O)*((X/2^k:ℕ):O)):=by ring
       _<=(u:O)^2*X:=σ f e (by positivity) (Ρ _)
    rw[mul_pow,mul_pow,à (by positivity)]
    nlinarith[ν b' (Ρ (Q:O))]
  exact b6 (by positivity) (by exact_mod_cast(show 0<u by omega)) (by positivity) (by positivity) (by positivity)
    e (by exact_mod_cast b.le) (by positivity) (by positivity) g le_rfl
def ġ (X q:ℕ) (χ:ci q):O:=(range (X+1)).sup' (by simp) fun Y=>‖ř Y (fun n=>χ (n:Z q))‖
def bc (X Q:ℕ):O:= ∑q∈Icc 1 Q,((q:O)/(φ q))*∑χ∈ë q,ġ X q χ
def Ĩ (X Q:ℕ):O:= ∑q∈Icc 2 Q,((q:O)/(φ q))*∑χ∈ë q,ġ X q χ
lemma aw (Q:ℕ) (g:∀q,ci q->O) (cg:O) (hC:0<=cg)
  (hg:∀q∈Icc 2 Q,∀χ∈ë q,g q χ<=cg):
  ∑q∈Icc 2 Q,((q:O)/(φ q))*∑χ∈ë q,g q χ<=(Q:O)^2*cg:=by
 have a:∀q∈Icc 2 Q,((q:O)/(φ q))*∑χ∈ë q,g q χ<=(Q:O)*cg:=by
  intro q hq
  have b:0<q:=by have:=(Ψ.1 hq).1;omega
  have:c1 q:=⟨by omega⟩
  have c:(ë q).card<=(φ q):=by
    simpa only[<-iX,fW]using ji (ë q)
  have d:(0:O)<(φ q):=by exact_mod_cast Nat.totient_pos.2 b
  calc _<=((q:O)/(φ q))*∑_chi∈ë q,cg:=
        κ (Ξ fun χ H=>hg q hq χ H) (by positivity)
    _=((q:O)/(φ q))*((ë q).card*cg):=by simp
    _<=((q:O)/(φ q))*((φ q)*cg):=by gcongr
    _=(q:O)*cg:=by field_simp
    _<=(Q:O)*cg:=ν (by exact_mod_cast(Ψ.1 hq).2) hC
 calc _<=∑_q∈Icc 2 Q,(Q:O)*cg:=Ξ a
  _=((Icc 2 Q).card:O)*((Q:O)*cg):=by simp
  _<=(Q:O)*((Q:O)*cg):=ν (by exact_mod_cast(by simp:(Icc 2 Q).card<=Q)) (by positivity)
  _=(Q:O)^2*cg:=by ring
lemma Ŵ (u X Q:ℕ) (hu:1<=u) (hX:2<=X) (hQ:1<=Q):Ĩ X Q<=(4*(u:O)*(Q:O)^2*√Q*log (2*Q)*log ((X+1:ℕ):O))+(2*(u:O)*log u*(Q:O)^2*√Q*log (2*Q)+11520*log X^3*ħ X u Q)+(11520*log X^3*Ġ X u Q)+((u:O)*(Q:O)^2*log ((u+1:ℕ):O)):=by
 let B1:O:=4*(u:O)*√Q*log (2*Q)*log ((X+1:ℕ):O)
 let B2:O:=2*(u:O)*log u*√Q*log (2*Q)
 let B4:O:=(u:O)*log ((u+1:ℕ):O)
 have x:0<=log (2*(Q:O)):=Ý (by exact_mod_cast(show 1<=2*Q by omega))
 have ô:0<=B1+B2+B4:=by
  dsimp [B1,B2,B4];have:=ω (X+1);have:=ω u;have:=ω (u+1);positivity
 have í:∀q∈Icc 2 Q,∀χ∈ë q,
    ġ X q χ<=(B1+B2+B4)+ý u u X q χ+Ć u u X q χ:=by
  intro q hq χ H
  have s:1<q:=by have:=(Ψ.1 hq).1;omega
  have r:q<=Q:=(Ψ.1 hq).2
  have c:χ.IsPrimitive:=(Ω.1 H).2
  let g (n:ℕ):J:=χ (n:Z q)
  have v:2*√q*log (2*q)<=2*√Q*log (2*Q):=by
    have:=Υ (show(q:O)<=Q by exact_mod_cast r)
    have:=Γ (by positivity) (show 2*(q:O)<=2*Q by exact_mod_cast gg 2 r)
    have:=Ý (show(1:O)<=2*q by exact_mod_cast(show 1<=2*q by omega))
    gcongr
  refine ny _ _ fun Y hY=> ?_
  have ð:Y<=X:=Õ (υ.1 hY)
  let Fc:=(Icc 1 Y).filter (fun m=>m<=u)
  have a:(Fc.card:O)<=u:=by
    exact_mod_cast((card_le_card fun m b=>Ψ.2 ⟨(Ψ.1 (Ω.1 b).1).1,(Ω.1 b).2⟩).trans (by simp:(Icc 1 u).card<=u))
  have z:ř Y g=ľ u Y g-Ł u u Y g+Ĭ u u Y g+Ź u Y g:=by
    unfold ř ľ Ł Ĭ Ź Ċ
    simp_rw[<-fN,<-È]
    refine Θ rfl fun n _=> ?_
    have h:Λ n=ģ u n-Ĥ u u n+ĥ u u n+Đ u n:=by
     simpa[sub_eq_add_neg]using congrFun (congrArg qa (ap u u)) n
    rw[h];push_cast;ring
  have ú:‖ľ u Y g‖ <=B1:=by
    have i:ľ u Y g=∑m∈Fc,(μ m:J)*g m*∑n∈Icc 1 (Y/m),(log n:J)*g n:=by
     unfold ľ Ċ;simp_rw[b3,Ê,Ë,Å]
     have d:∑k∈Icc 1 Y,∑p∈k.divisorsAntidiagonal,((if p.1<=u then μ p.1 else 0:O):J)*(log p.2:J)*g k= ∑k∈Icc 1 Y,∑p∈k.divisorsAntidiagonal,((if p.1<=u then μ p.1 else 0:O):J)*(log p.2:J)*g (p.1*p.2):=
       Θ rfl fun k _=>Θ rfl fun p hp=>by rw[(γ.1 hp).1]
     rw[d,č (fun m n=>((if m<=u then μ m else 0:O):J)*(log n:J)*g (m*n)) Y,ç]
     refine Θ rfl fun m _=> ?_
     by_cases b:m<=u
     · simp only[b,↓reduceIte,Ä];refine Θ rfl fun n _=> ?_;dsimp only[g];rw[Ó,map_mul];ring
     · simp[b]
    rw[i]
    calc _<=∑m∈Fc,‖(μ m:J)*g m*∑n∈Icc 1 (Y/m),(log n:J)*g n‖ :=ς _ _
     _<=∑_m∈Fc,(4*√Q*log (2*Q)*log ((X+1:ℕ):O)):=Ξ fun m _=>by
       rw[Ã,Ã]
       have ì:‖(μ m:J)‖ <=1:=by rcases Κ m with h0 | h0 | h0<;>simp[h0]
       have o:‖∑n∈Icc 1 (Y/m),(log n:J)*g n‖ <=4*√Q*log (2*Q)*log ((X+1:ℕ):O):=by
         have:=ar s c ((iv Y m).trans ð)
         have:=ω (X+1)
         calc _<=2*(2*√q*log (2*q))*log ((X+1:ℕ):O):=by dsimp only[g];linarith
           _<=2*(2*√Q*log (2*Q))*log ((X+1:ℕ):O):=by gcongr
           _=_:=by ring
       have ñ:‖(μ m:J)‖ *‖g m‖ <=1:=
         (σ ì (Ν χ _) (Ο _) zero_le_one).trans (by norm_num)
       exact(σ ñ o (Ο _) zero_le_one).trans (by linarith)
     _<=B1:=by
       simp only[fL,ê]
       exact(ν a (by have:=ω (X+1);positivity)).trans_eq (by dsimp [B1];ring)
  have ù:‖Ł u u Y g‖ <=B2+ý u u X q χ:=by
    have i:Ł u u Y g=(∑m∈Fc,(ó u u m:J)*g m*∑n∈Icc 1 (Y/m),g n)+ć u u Y q χ:=by
     unfold Ł Ċ;simp_rw[b4,Ê,Ë,Å]
     have d:∑k∈Icc 1 Y,∑p∈k.divisorsAntidiagonal,
         ((∑f∈p.1.divisorsAntidiagonal,(if f.1<=u then Λ f.1 else 0)*(if f.2<=u then μ f.2 else 0):O):J)*(ζ p.2:J)*g k= ∑k∈Icc 1 Y,∑p∈k.divisorsAntidiagonal,(ó u u p.1:J)*g (p.1*p.2):=
       Θ rfl fun k _=>Θ rfl fun p hp=>by
         have õ:ζ p.2=1:=by simp[Μ (η hp)]
         rw[(γ.1 hp).1,õ];simp[ó]
     rw[d,č (fun m n=>(ó u u m:J)*g (m*n)) Y,
       <-fY (Icc 1 Y) (fun m=>m<=u)]
     congr 1
     · refine Θ rfl fun m _=> ?_;rw[Ä];refine Θ rfl fun n _=> ?_;dsimp [g];rw[Ó,map_mul];ring
     · unfold ć;congr 1;ext m;simp only[Ω,not_le]
    rw[i]
    have î:‖∑m∈Fc,(ó u u m:J)*g m*∑n∈Icc 1 (Y/m),g n‖ <=B2:=by
     calc _<=∑m∈Fc,‖(ó u u m:J)*g m*∑n∈Icc 1 (Y/m),g n‖ :=ς _ _
       _<=∑_m∈Fc,(log u*(2*√Q*log (2*Q))):=Ξ fun m b=>by
         rw[Ã,Ã]
         have ö:‖(ó u u m:J)‖ <=log u:=by
           rw[É,fT]
           exact(Ħ u u m).trans (Γ (by exact_mod_cast(Ψ.1 (Ω.1 b).1).1) (by exact_mod_cast(Ω.1 b).2))
         have w:‖∑n∈Icc 1 (Y/m),g n‖ <=2*√Q*log (2*Q):=(a0 s c (Y/m)).trans v
         exact(σ (σ ö (Ν χ _) (Ο _) (ω u)) w (Ο _) (by have:=ω u;positivity)).trans_eq (by ring)
       _<=B2:=by
         simp only[fL,ê]
         exact(ν a (by have:=ω u;positivity)).trans_eq (by dsimp [B2];ring)
    exact(ä _ _).trans (add_le_add î (ã (f:=fun y=>‖ć u u y q χ‖) hY))
  have ø:‖Ĭ u u Y g‖ <=Ć u u X q χ:=
    ã (f:=fun y=>‖Ĭ u u y g‖) hY
  have ü:‖Ź u Y g‖ <=B4:=by
    unfold Ź Ċ
    calc _<=∑n∈Icc 1 Y,‖(Đ u n:J)*g n‖ :=ς _ _
     _=∑n∈Fc,‖(Λ n:J)*g n‖ :=by
       rw[ç];refine Θ rfl fun n _=> ?_
       change‖((if n<=u then Λ n else 0:O):J)*_‖ =_;by_cases h:n<=u<;>simp[h]
     _<=∑_n∈Fc,log ((u+1:ℕ):O):=Ξ fun n hn=>by
       rw[Ã,É,fT,ψ Ζ]
       have d:Λ n<=log ((u+1:ℕ):O):=
         Η.trans (Γ (by exact_mod_cast(Ψ.1 (Ω.1 hn).1).1) (by exact_mod_cast Nat.le_succ_of_le (Ω.1 hn).2))
       exact(σ d (Ν χ _) (Ο _) (ω _)).trans (by simp)
     _<=B4:=by simp only[fL,ê];exact ν a (ω _)
  rw[z]
  have:=ä (ľ u Y g-Ł u u Y g+Ĭ u u Y g) (Ź u Y g)
  have:=ä (ľ u Y g-Ł u u Y g) (Ĭ u u Y g)
  have:=norm_sub_le (ľ u Y g) (Ł u u Y g)
  linarith
 have ò:=aw Q (fun _ _=>B1+B2+B4) (B1+B2+B4) ô (fun _ _ _ _=>le_refl _)
 have e:Icc 2 Q⊆Icc 1 Q:=fun q hq=>Ψ.2 ⟨by have:=(Ψ.1 hq).1;omega,(Ψ.1 hq).2⟩
 have t:∑q∈Icc 2 Q,((q:O)/(φ q))*∑χ∈ë q,ý u u X q χ<=ķ u u X Q:=
  Φ e fun q _ _=>τ (by positivity) (Æ fun χ _=>
    (Ο _).trans (ã (f:=fun y=>‖ć u u y q χ‖) (υ.2 (jO X))))
 have j:∑q∈Icc 2 Q,((q:O)/(φ q))*∑χ∈ë q,Ć u u X q χ<=ń u u X Q:=
  Φ e fun q _ _=>τ (by positivity) (Æ fun χ _=>
    (Ο _).trans (ã (f:=fun y=>‖Ĭ u u y (fun n=>χ (n:Z q))‖) (υ.2 (jO X))))
 have ï:Ĩ X Q<=(∑q∈Icc 2 Q,((q:O)/(φ q))*∑_chi∈ë q,(B1+B2+B4))+(∑q∈Icc 2 Q,((q:O)/(φ q))*∑χ∈ë q,ý u u X q χ)+
    (∑q∈Icc 2 Q,((q:O)/(φ q))*∑χ∈ë q,Ć u u X q χ):=by
  unfold Ĩ
  calc _<=∑q∈Icc 2 Q,((q:O)/(φ q))*∑χ∈ë q,((B1+B2+B4)+ý u u X q χ+Ć u u X q χ):=
        Ξ fun q hq=>κ (Ξ fun χ H=>í q hq χ H) (by positivity)
    _=_:=by simp only[È,mul_add]
 have þ:=t.trans (Š u X Q hu hX hQ)
 have û:=j.trans (Ť u X Q hu hX hQ)
 have ÿ:(Q:O)^2*(B1+B2+B4)=4*(u:O)*(Q:O)^2*√Q*log (2*Q)*log ((X+1:ℕ):O)+2*(u:O)*log u*(Q:O)^2*√Q*log (2*Q)+
    (u:O)*(Q:O)^2*log ((u+1:ℕ):O):=by dsimp [B1,B2,B4];ring
 linarith
set_option maxHeartbeats 800000 in
lemma Ū (X Q:ℕ) (hX:2<=X) (hQ:1<=Q):Ĩ X Q<=(400000*log ((X:O)*Q)^3)*((X:O)+(X:O)^(5/6:O)*Q+(X:O)^(1/2:O)*(Q:O)^2):=by
 let L:O:=log ((X:O)*Q)
 let S:O:=(X:O)+(X:O)^(5/6:O)*Q+(X:O)^(1/2:O)*(Q:O)^2
 have Ā:(2:O)<=X:=by exact_mod_cast hX
 have o:(1:O)<=Q:=by exact_mod_cast hQ
 have a:(0:O)<X:=by linarith
 have j:(0:O)<Q:=by linarith
 have i:0<=S:=by dsimp [S];positivity
 have ö:(1/2:O)<=L:=by
  have ú:(1/2:O)<=log 2:=by have:=gP (x:=(1:O)) (by norm_num);norm_num at this;linarith
  exact ú.trans (Γ (by norm_num) (by nlinarith))
 have m:0<=L:=by linarith
 have k:log X<=L:=Γ a (by nlinarith)
 have p:log (2*Q)<=L:=Γ (by positivity) (by nlinarith)
 have e:log ((X+1:ℕ):O)<=2*L:=by
  have ù:log 2<=L:=Γ (by norm_num) (by nlinarith)
  calc log ((X+1:ℕ):O)<=log (2*X):=Γ (by positivity) (by push_cast;linarith)
    _=log 2+log X:=Þ (by norm_num) a.ne'
    _<=2*L:=by linarith
 have d:√X=(X:O)^(1/2:O):=ß X
 have t:(X:O)<=S:=by dsimp [S];linarith[show 0<=(X:O)^(5/6:O)*Q by positivity,show 0<=(X:O)^(1/2:O)*(Q:O)^2 by positivity]
 have b:√X*(Q:O)^2<=S:=by rw[d];dsimp [S];linarith[show 0<=(X:O)^(5/6:O)*Q by positivity]
 have c:(X:O)^(5/6:O)*Q<=S:=by dsimp [S];linarith[show 0<=(X:O)^(1/2:O)*(Q:O)^2 by positivity]
 have ì:L^2<=2*L^3:=by nlinarith[Ρ L]
 by_cases ă:X<=Q^2
 ·have ę:(X:O)<=(Q:O)^2:=by exact_mod_cast ă
  have s:=ğ X 1 X Q (fun _=>1) (fun n=>(Λ n:J)) hX hQ
  rw[û,û]at s
  have ø:ą (fun _=>(1:J)) 1=1:=by simp[ą]
  have ó:ą (fun n=>(Λ n:J)) X<=X*log X^2:=by
    calc∑n∈Icc 1 X,‖(Λ n:J)‖ ^2<=∑_n∈Icc 1 X,log X^2:=Ξ fun n hn=>by
         have ú:‖(Λ n:J)‖ <=log X:=by
           rw[É,fT,ψ Ζ]
           exact Η.trans (Γ (by exact_mod_cast(Ψ.1 hn).1) (by exact_mod_cast(Ψ.1 hn).2))
         nlinarith[Ο (Λ n:J)]
     _=_:=by simp
  have Č:∑q'∈Icc 1 Q,((q':O)/q'.totient)*∑χ∈ë q',
     Ė (fun _=>1) (fun n=>(Λ n:J)) 1 X X χ=bc X Q:=
    Θ rfl fun q' _=>congrArg _ (Θ rfl fun χ _=>
     sup'_congr (H:=by simp) rfl fun Y hY=>congrArg norm (by
       have Ě:=Õ (υ.1 hY)
       simp only[ð,ř,one_mul,Icc_self,kr]
       rw[<-ç];congr 1;ext n;simp only[Ω,Ψ];omega))
  rw[Č,ø,gz,mul_one]at s
  have ú:√(36*(1+(Q:O)^2))<=9*Q:=sqrt_le_iff.2 ⟨by positivity,by nlinarith[Ρ ((Q:O)-1)]⟩
  have ù:√(36*((X:O)+(Q:O)^2)*ą (fun n=>(Λ n:J)) X)<=9*Q*√X*log X:=by
    refine sqrt_le_iff.2 ⟨by positivity,?_⟩
    calc _<=36*(2*(Q:O)^2)*((X:O)*log X^2):=σ (by linarith) ó (by unfold ą;positivity) (by positivity)
     _<=81*(Q:O)^2*X*log X^2:=by nlinarith[τ (Ρ (Q:O)) (τ a.le (Ρ (log X)))]
     _=_:=by rw[mul_pow,mul_pow,mul_pow,à a.le];ring
  have Ĉ:16+4*log ((X:O)+1)<=40*L:=by have:log ((X:O)+1)<=2*L:=(by simpa[gX,gz]using e);linarith
  have ü:√(36*(1+(Q:O)^2))*√(36*((X:O)+(Q:O)^2)*ą (fun n=>(Λ n:J)) X)<=81*S*L:=by
    calc _<=(9*Q)*(9*Q*√X*log X):=σ ú ù (Τ _) (by positivity)
     _=81*(√X*(Q:O)^2)*log X:=by ring
     _<=_:=by nlinarith[σ b k (ω X) i]
  have ď:Ĩ X Q<=bc X Q:=
    Φ (fun q hq=>Ψ.2 ⟨by have:=(Ψ.1 hq).1;omega,(Ψ.1 hq).2⟩)
     (fun q _ _=>τ (by positivity) (Æ fun χ _=>
       (Ο _).trans (ã (f:=fun y=>‖ř y (fun n=>χ (n:Z q))‖) (υ.2 (jO X)))))
  calc Ĩ X Q<=(40*L)*(81*S*L):=ď.trans (s.trans (σ Ĉ ü (by positivity) (by positivity)))
    _=3240*S*L^2:=by ring
    _<=3240*S*(2*L^3):=κ ì (by positivity)
    _<=_:=by nlinarith[τ i (å m 3)]
 have g:∀r:O,1<=r->r<=X->r*(Q:O)^2*√Q<=S->(X:O)*Q/√r<=2*S->r*√X*Q<=S->
    Ĩ X Q<=(400000*L^3)*S:=by
  intro r ô Ċ ċ Ď ĉ
  let u:ℕ:=Nat.ceil r
  have ā:0<r:=by linarith only[ô]
  have w:r<=u:=Nat.le_ceil r
  have ï:(u:O)<=2*r:=by have:=Nat.ceil_lt_add_one ā.le;linarith only[this,ô]
  have Ē:1<=u:=Ô.2 fun h=>by have:(u:O)=0:=(by simp[h]);linarith only[this,ô,w]
  have ÿ:u<=X:=Nat.ceil_le.2 Ċ
  have Ă:(u:O)*(Q:O)^2*√Q<=2*S:=
    (ν (ν ï (Ρ _)) (Τ _)).trans (by linarith only[ċ])
  have č:(X:O)*Q/√u<=2*S:=
    (div_le_div_of_nonneg_left (by positivity) (sqrt_pos.2 ā) (Υ w)).trans Ď
  have Ę:(u:O)*√X*Q<=2*S:=
    (ν (ν ï (Τ _)) j.le).trans (by linarith only[ĉ])
  have ñ:=Ŵ u X Q Ē hX hQ
  dsimp [ħ,Ġ]at ñ
  have ý:log u<=L:=(Γ (by exact_mod_cast(show 0<u by omega)) (by exact_mod_cast ÿ)).trans k
  have z:log ((u+1:ℕ):O)<=2*L:=(Γ (by positivity) (by exact_mod_cast Nat.add_le_add_right ÿ 1)).trans e
  have õ:(u:O)*(Q:O)^2<=2*S:=
    le_trans (by simpa using κ (by simpa using Υ o:(1:O)<=√Q) (by positivity:(0:O)<=(u:O)*(Q:O)^2)) Ă
  have v:S*L^2<=2*(S*L^3):=by have:=κ ì i;linarith only[this]
  have þ:S*L<=4*(S*L^3):=by have:=κ (show L<=4*L^3 by nlinarith only[ö,Ρ L]) i;linarith only[this]
  have ù:(u:O)*(Q:O)^2*√Q*log (2*Q)*log ((X+1:ℕ):O)<=8*(S*L^3):=by
    have ć:log (2*Q)*log ((X+1:ℕ):O)<=2*L^2:=by
     have:=σ p e (ω (X+1)) m;linarith only[this,show L*(2*L)=2*L^2 by ring]
    have î:=σ Ă ć (τ (Ý (by linarith only[o])) (ω (X+1))) (by positivity)
    linarith only[î,show(u:O)*(Q:O)^2*√Q*log (2*Q)*log ((X+1:ℕ):O)=((u:O)*(Q:O)^2*√Q)*(log (2*Q)*log ((X+1:ℕ):O)) by ring,v]
  have ē:(u:O)*log u*(Q:O)^2*√Q*log (2*Q)<=4*(S*L^3):=by
    have ć:log u*log (2*Q)<=L^2:=by simpa[sq]using σ ý p (Ý (by linarith only[o])) m
    have î:=σ Ă ć (τ (ω u) (Ý (by linarith only[o]))) (by positivity)
    linarith only[î,show(u:O)*log u*(Q:O)^2*√Q*log (2*Q)=(u:O)*(Q:O)^2*√Q*(log u*log (2*Q)) by ring,v]
  have Đ:log X^3<=L^3:=Α (ω X) k 3
  have ė:(u:O)*(Q:O)^2*log ((u+1:ℕ):O)<=16*(S*L^3):=by
    have î:=σ õ z (ω (u+1)) (by positivity);linarith only[î,þ]
  have ø:=σ Đ (show 2*(X:O)+2*((X:O)*Q/√u)+2*((u:O)*√X*Q)+2*(√X*(Q:O)^2)<=12*S by linarith only[t,č,Ę,b]) (by positivity) (å m 3)
  have ó:=σ Đ (show 2*(X:O)+4*((X:O)*Q/√u)+2*(√X*(Q:O)^2)<=12*S by linarith only[t,č,b]) (by positivity) (å m 3)
  linarith only[ñ,ù,ē,ė,ø,ó,show 0<=S*L^3 by positivity]
 have ò:(Q:O)^2<=X:=by exact_mod_cast(show Q^2<=X by omega)
 by_cases Ą:Q^3<=X
 ·have Ć:(Q:O)^3<=X:=by exact_mod_cast Ą
  let r:O:=(X:O)^(1/3:O)
  have đ:(Q:O)<=r:=by
    have:(Q:O)^(3:O)<=X:=by simpa[gv]using Ć
    calc(Q:O)=((Q:O)^(3:O))^(1/3:O):=by rw[<-á j.le];norm_num
     _<=r:=iN (by positivity) this (by norm_num)
  refine g r (ph (by linarith only[Ā]) (by norm_num))
    ((fX (by linarith only[Ā]) (by norm_num:(1/3:O)<=1)).trans_eq (kJ X)) ?_ ?_ ?_
  · calc r*(Q:O)^2*√Q<=r*(Q:O)^2*√r:=κ (Υ đ) (by positivity)
     _=(r*√r)*(Q:O)^2:=by ring
     _=√X*(Q:O)^2:=by rw[d,ß];dsimp [r];rw[<-á a.le,<-gA a];norm_num
     _<=S:=b
  · calc(X:O)*Q/√r=((X:O)^(1:O)/(X:O)^(1/6:O))*Q:=by
         rw[ß];dsimp [r];rw[<-á a.le,kJ];norm_num;ring
     _=(X:O)^(5/6:O)*Q:=by rw[<-pl a];norm_num
     _<=2*S:=by linarith only[c,i]
  · calc r*√X*Q=(X:O)^(5/6:O)*Q:=by rw[d];dsimp [r];rw[<-gA a];norm_num
     _<=S:=c
 ·have í:(X:O)<=(Q:O)^(3:O):=by simpa[gv]using(show(X:O)<=(Q:O)^3 by exact_mod_cast(show X<=Q^3 by omega))
  have ĕ:(X:O)^(1/6:O)<=√Q:=by
    rw[ß];exact(iN a.le í (by norm_num)).trans_eq (by rw[<-á j.le];norm_num)
  have Ĕ:(X:O)^(2/3:O)<=(Q:O)^2:=
    (iN a.le í (by norm_num)).trans_eq (by rw[<-á j.le];norm_num)
  refine g ((X:O)/(Q:O)^2) ((one_le_div (by positivity)).2 ò) (div_le_self a.le (by nlinarith only[o])) ?_ ?_ ?_
  · calc(X:O)/(Q:O)^2*(Q:O)^2*√Q=(X:O)*√Q:=by field_simp
     _=(X:O)^(5/6:O)*(X:O)^(1/6:O)*√Q:=by rw[<-gA a];norm_num
     _<=(X:O)^(5/6:O)*√Q*√Q:=by gcongr
     _=(X:O)^(5/6:O)*Q:=by rw[mul_assoc,é j.le]
     _<=S:=c
  · calc(X:O)*Q/√((X:O)/(Q:O)^2)=(X:O)*Q/(√X/Q):=by rw[sqrt_div a.le,mO j.le]
     _=√X*(Q:O)^2:=by have:√X≠0:=(sqrt_pos.2 a).ne';field_simp;rw[à a.le]
     _<=2*S:=by linarith only[b,i]
  · calc(X:O)/(Q:O)^2*√X*Q=(X:O)^(5/6:O)*(X:O)^(2/3:O)/Q:=by
         rw[d,<-gA a,show(5/6+2/3:O)=1/2+1 by norm_num,rpow_add_one a.ne'];field_simp
     _<=(X:O)^(5/6:O)*(Q:O)^2/Q:=by gcongr
     _=(X:O)^(5/6:O)*Q:=by field_simp
     _<=S:=c
end
end cc
open scoped Classical in
theorem OMA_LS8_H2.aV:
 let P (x d:ℕ):=(∑χ∈((Finset.univ.filter
  (fun χ:ce J d=>χ.IsPrimitive)).erase 1),
    (o (x+1)).sup' (by simp) (fun y=>‖∑n∈fy 1 y,(bM n:J)*χ (n:c2 d)‖))/(d.totient:O)
 ∃cg>(0:O),∀x k:ℕ,2<=x->1<=k-> ∑d∈fy 1 k,(d:O)*P x d<=(cg*V ((x:O)*k)^3)*(x+(x:O)^(5/6:O)*k+(x:O)^(1/2:O)*(k:O)^2):=by
 refine⟨400000,by norm_num,fun x k hx hk=> ?_⟩
 refine le_trans ?_ (cc.Ū x k hx hk)
 dsimp only
 have h1:∀χ:ce J 1,χ=1:=fun χ=>by ext a;simp[gI a 1]
 rw[<-Finset.insert_Icc_succ_left_eq_Icc hk,gn (by simp)]
 unfold cc.Ĩ
 change _+∑d∈fy 2 k,_<=_
 refine(add_le_add ?_ (fC fun d _=> ?_)).trans (by rw[zero_add])
 ·exact le_of_eq (mul_eq_zero_of_right _ (div_eq_zero_iff.2 (gE (mc fun χ hχ=>absurd (h1 χ) (by simp only[jY]at hχ;exact hχ.1)))))
 ·rw[<-mul_div_assoc,<-div_mul_eq_mul_div]
  refine bN (l
    (fun χ hχ=>Finset.mem_filter.2 ⟨gw _,(Finset.mem_filter.1 (kv hχ)).2⟩)
    fun χ _ _=>(norm_nonneg _).trans (j0 (f:=fun y=>‖∑n∈fy 1 y,(bM n:J)*χ (n:c2 d)‖) (Finset.mem_range.2 (jO x)))) (by positivity)
theorem cU:OMA.aR.H2:=OMA_LS8_H2.aV
section
noncomputable section
open Finset
open scoped BigOperators
namespace aA.aO
def aS (q:Nat):fI (ce Complex q):=by
 classical
 exact Finset.univ.filter nl
end aA.aO
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace aA.aC
open aA.aO
def aD (y q:Nat) (H:ce Complex q):Complex:= ∑n∈Icc 1 y,(bM n:Complex)*H (n:c2 q)
def aP (x:Real) {q:Nat}
  (H:ce Complex q):Real:=
 (range (⌊x⌋₊+1)).sup' (by simp) fun y=>‖aD y q H‖
end aA.aC
end
section
open scoped Classical
namespace aA.aB
noncomputable def aI (X:Real) (q:Nat):Real:=A ((aO.aS q).erase 1)
  (fun H=>aC.aP X H)
noncomputable def bC (X:Real) (Q:Nat):Real:=A (fy 1 Q)
  (fun d=>aI X d/(d.totient:Real))
end aA.aB
end
section
namespace aA.aB
noncomputable def aF (x:Nat):Real:=A (fy 1 x) bM
noncomputable def aG (x N:Nat) (a:c2 N):Real:=A (fy 1 x)
  (fun n=>if a=(n:c2 N)then bM n else 0)
end aA.aB
end
section
namespace aA.aB
noncomputable def aK (X:Real) (q:Nat):Real:=iSup (fun a:Units (c2 q)=>iSup (fun y:Fin (i5 X+1)=>
  abs (aG y.val q (a:c2 q)-aF y.val/(q.totient:Real))))
noncomputable def bB (X:Real) (Q:Nat):Real:=A (fy 1 Q) (aK X)
end aA.aB
end
section
namespace aA.aC
theorem aZ {X:Real} {y q:Nat}
  (H:ce Complex q) (hy:y<=i5 X):
  norm (aD y q H)<=aP X H:=by
 unfold aP
 exact j0 (fun n=>norm (aD n q H))
  (Finset.mem_range.mpr (kc hy))
theorem bE (X:Real) {q:Nat}
  (H:ce Complex q):0<=aP X H:=
 (norm_nonneg (aD 0 q H)).trans
  (aZ H (Nat.zero_le _))
end aA.aC
end
section
namespace aA.aB
theorem aY (X:Real) (q:Nat):0<=aI X q:=by
 unfold aI
 exact m (fun H _=>aC.bE X H)
end aA.aB
end
section
namespace aA
theorem bD (Q:Nat):oF (fun p:Sigma (fun _:Nat=>Nat)=>nV p.2 (p.1/p.2))
    (u (fy 1 Q) k:Set (Sigma (fun _:Nat=>Nat))):=by
 intro p hp q hq h
 have H:p.2=q.2:=congrArg kD h
 have G:p.1/p.2=q.1/q.2:=congrArg mH h
 have C:=y (Finset.mem_sigma.mp hp).2
 have D:=y (Finset.mem_sigma.mp hq).2
 have E:p.1=q.1:=by
  calc
    p.1=p.2*(p.1/p.2):=(ib C).symm
    _=q.2*(q.1/q.2):=by rw[G,H]
    _=q.1:=ib D
 exact oG E (heq_of_eq H)
theorem bx {Q:Nat} (p:Sigma (fun _:Nat=>Nat))
  (hp:(u (fy 1 Q) k:Set (Sigma (fun _:Nat=>Nat))) p):
  ((fy 1 Q).product (fy 1 Q):Set (Prod Nat Nat))
    (nV p.2 (p.1/p.2)):=by
 have G:=Finset.mem_sigma.mp hp
 have H:=Finset.mem_Icc.mp G.1
 have D:=fP fS H.1
 have c5:=y G.2
 have E:=kE G.2
 have C:=ix D c5
 exact Finset.mem_product.mpr (X
  (Finset.mem_Icc.mpr (X (Nat.succ_le_iff.mpr E)
    (C.trans H.2)))
  (Finset.mem_Icc.mpr (X
    (Nat.succ_le_iff.mpr (o9 C E))
    ((iv p.1 p.2).trans H.2))))
end aA
end
section
namespace aA
theorem cI (Q:Nat) (h g:Nat->Nat->Real)
  (G:forall n d:Nat,(fy 1 Q:Set Nat) n->(n.divisors:Set Nat) d->h n d<=g d (n/d))
  (H:forall a b:Nat,(fy 1 Q:Set Nat) a->(fy 1 Q:Set Nat) b->0<=g a b):
  A (fy 1 Q) (fun n=>A n.divisors (h n))<=
    A (fy 1 Q) (fun a=>A (fy 1 Q) (g a)):=by
 calc
  A (fy 1 Q) (fun n=>A n.divisors (h n))=
     A (u (fy 1 Q) k)
       (fun p:Sigma (fun _:Nat=>Nat)=>h p.1 p.2):=
    (nm (fy 1 Q) k
     (fun p:Sigma (fun _:Nat=>Nat)=>h p.1 p.2)).symm
  _<=A (u (fy 1 Q) k)
     (fun p:Sigma (fun _:Nat=>Nat)=>g p.2 (p.1/p.2)):=
    fC (fun p hp=>
     G p.1 p.2 (Finset.mem_sigma.mp hp).1 (Finset.mem_sigma.mp hp).2)
  _=A ((u (fy 1 Q) k).image
     (fun p:Sigma (fun _:Nat=>Nat)=>nV p.2 (p.1/p.2)))
     (fun z=>g z.1 z.2):=
    (gq (f:=fun z:Prod Nat Nat=>g z.1 z.2) (bD Q)).symm
  _<=A ((fy 1 Q).product (fy 1 Q))
     (fun z=>g z.1 z.2):=
    l
     (Finset.image_subset_iff.mpr (fun p hp=>bx p hp))
     (fun z hz _=>H z.1 z.2 (Finset.mem_product.mp hz).1
       (Finset.mem_product.mp hz).2)
  _=A (fy 1 Q) (fun a=>A (fy 1 Q) (g a)):=
    je (fy 1 Q) (fy 1 Q) (fun z:Prod Nat Nat=>g z.1 z.2)
end aA
end
section
namespace aA
theorem cf {n d:Nat} (hd:f d n):1/(n:Real)=1/(d:Real)*(1/((n/d:Nat):Real)):=by
 rw[one_div_mul_one_div,<-iP,ib hd]
end aA
end
section
namespace aA
theorem cm (Q:Nat):A (fy 1 Q) (fun n:Nat=>(n.divisors.card:Real)/(n:Real))<=
    (A (fy 1 Q) (fun n:Nat=>1/(n:Real)))^2:=by
 have G:
    A (fy 1 Q) (fun n:Nat=>(n.divisors.card:Real)/(n:Real))=
     A (u (fy 1 Q) k)
       (fun p:Sigma (fun _:Nat=>Nat)=>1/(p.1:Real)):=by
  rw[nm (fy 1 Q) k
    (fun p:Sigma (fun _:Nat=>Nat)=>1/(p.1:Real))]
  apply U rfl
  intro n _hn
  change(n.divisors.card:Real)/(n:Real)=A n.divisors (fun _=>1/(n:Real))
  rw[fL,nsmul_eq_mul]
  ring
 have E:forall z:Prod Nat Nat,
    ((u (fy 1 Q) k).image
     (fun p:Sigma (fun _:Nat=>Nat)=>nV p.2 (p.1/p.2)):Set (Prod Nat Nat)) z->
    ((fy 1 Q).product (fy 1 Q):Set (Prod Nat Nat)) z:=by
  intro z hz
  have H:=Finset.mem_image.mp hz
  rw[<-H.choose_spec.2]
  exact bx H.choose H.choose_spec.1
 calc
  A (fy 1 Q) (fun n:Nat=>(n.divisors.card:Real)/(n:Real))=
     A (u (fy 1 Q) k)
       (fun p:Sigma (fun _:Nat=>Nat)=>1/(p.1:Real)):=G
  _=A ((u (fy 1 Q) k).image
       (fun p:Sigma (fun _:Nat=>Nat)=>nV p.2 (p.1/p.2)))
     (fun z=>1/(z.1:Real)*(1/(z.2:Real))):=by
    rw[gq (bD Q)]
    apply U rfl
    intro p hp
    exact cf
     (y (Finset.mem_sigma.mp hp).2)
  _<=A ((fy 1 Q).product (fy 1 Q))
     (fun z=>1/(z.1:Real)*(1/(z.2:Real))):=
    l E (fun z _ _=>
     mul_nonneg (one_div_nonneg.mpr (fF z.1))
       (one_div_nonneg.mpr (fF z.2)))
  _=A (fy 1 Q) (fun a=>A (fy 1 Q)
     (fun b=>1/(a:Real)*(1/(b:Real)))):=
    je (fy 1 Q) (fy 1 Q)
     (fun z:Prod Nat Nat=>1/(z.1:Real)*(1/(z.2:Real)))
  _=(A (fy 1 Q) (fun n:Nat=>1/(n:Real)))^2:=by
    rw[<-mg]
    ring
end aA
end
section
namespace aA.aE
theorem cF (Q:Nat):A (fy 1 Q) (fun n:Nat=>1/(n:Real))<=
    1+V (Q:Real):=by
 calc
  A (fy 1 Q) (fun n:Nat=>1/(n:Real))=(harmonic Q:Real):=by
    rw[harmonic_eq_sum_Icc,mr]
    simp only[mv,ku,one_div]
  _<=1+V (Q:Real):=harmonic_le_one_add_log Q
end aA.aE
end
section
namespace aA
theorem cG {n:Nat} (hn:0<n):n<=n.totient*n.divisors.card:=by
 calc
  n=A n.divisors jz:=(nN n).symm
  _<=A n.divisors (fun _=>n.totient):=
    fC (fun d hd=>ix (Nat.totient_pos.mpr hn)
     (Nat.totient_dvd_of_dvd (y hd)))
  _=n.totient*n.divisors.card:=by
    rw[fL,Nat.nsmul_eq_mul,mx]
end aA
end
section
namespace aA
theorem cv {n:Nat} (hn:0<n):1/(n.totient:Real)<=(n.divisors.card:Real)/(n:Real):=by
 have c5:(0:Real)<(n:Real):=Nat.cast_pos.mpr hn
 have c6:(0:Real)<(n.totient:Real):=Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
 have E:(n:Real)<=((n.totient*n.divisors.card:Nat):Real):=Nat.cast_le.mpr (cG hn)
 rw[iP]at E
 have G:=j E c6.le
 have D:
    ((n.totient:Real)*(n.divisors.card:Real))/(n.totient:Real)=(n.divisors.card:Real):=by field_simp
 rw[D]at G
 have H:=j G c5.le
 have C:
    (n:Real)/(n.totient:Real)/(n:Real)=1/(n.totient:Real):=by field_simp
 rw[C]at H
 exact H
end aA
end
section
namespace aA
theorem cr (Q:Nat):A (fy 1 Q) (fun n:Nat=>1/(n.totient:Real))<=
    (A (fy 1 Q) (fun n:Nat=>1/(n:Real)))^2:=by
 calc
  A (fy 1 Q) (fun n:Nat=>1/(n.totient:Real))<=
     A (fy 1 Q) (fun n:Nat=>(n.divisors.card:Real)/(n:Real)):=
    fC (fun n hn=>cv
     (fP fS (Finset.mem_Icc.mp hn).1))
  _<=(A (fy 1 Q) (fun n:Nat=>1/(n:Real)))^2:=cm Q
theorem cq (Q:Nat):A (fy 1 Q) (fun n:Nat=>1/(n.totient:Real))<=
    (1+V (Q:Real))^2:=by
 have H:=aE.cF Q
 have G:0<=A (fy 1 Q) (fun n:Nat=>1/(n:Real)):=
  m (fun n _=>one_div_nonneg.mpr (fF n))
 have E:
    A (fy 1 Q) (fun n:Nat=>1/(n:Real))*
     A (fy 1 Q) (fun n:Nat=>1/(n:Real))<=(1+V (Q:Real))*(1+V (Q:Real)):=
  (Y H G).trans
    (bN H (G.trans H))
 calc
  A (fy 1 Q) (fun n:Nat=>1/(n.totient:Real))<=
     (A (fy 1 Q) (fun n:Nat=>1/(n:Real)))^2:=cr Q
  _=A (fy 1 Q) (fun n:Nat=>1/(n:Real))*
     A (fy 1 Q) (fun n:Nat=>1/(n:Real)):=by ring
  _<=(1+V (Q:Real))*(1+V (Q:Real)):=E
  _=(1+V (Q:Real))^2:=by ring
end aA
end
section
namespace aA
theorem cD {a b:Nat} (ha:0<a) (hb:0<b):1/((a*b).totient:Real)<=1/(a.totient:Real)*(1/(b.totient:Real)):=by
 have G:(0:Real)<(a.totient:Real)*(b.totient:Real):=
  mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr ha))
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr hb))
 have H:((a.totient*b.totient:Nat):Real)<=((a*b).totient:Real):=Nat.cast_le.mpr (Nat.totient_super_multiplicative a b)
 rw[iP]at H
 calc
  1/((a*b).totient:Real)<=1/((a.totient:Real)*(b.totient:Real)):=one_div_le_one_div_of_le G H
  _=1/(a.totient:Real)*(1/(b.totient:Real)):=(one_div_mul_one_div (a:=(a.totient:Real)) (b:=(b.totient:Real))).symm
theorem ck {n d:Nat}
  (hn:0<n) (hd:f d n) (hdPos:0<d) (w:Real) (hw:0<=w):
  w/(n.totient:Real)<=w/(d.totient:Real)*(1/((n/d).totient:Real)):=by
 have G:=o9 (ix hn hd) hdPos
 have H:=cD hdPos G
 rw[ib hd]at H
 calc
  w/(n.totient:Real)=w*(1/(n.totient:Real)):=by ring
  _<=w*(1/(d.totient:Real)*(1/((n/d).totient:Real))):=bN H hw
  _=w/(d.totient:Real)*(1/((n/d).totient:Real)):=by ring
end aA
end
section
namespace aA
theorem bY (Q:Nat) (co:Nat->Real)
  (hF:forall n,0<=co n):
  A (fy 1 Q)
     (fun n=>A n.divisors co/(n.totient:Real))<=
    (A (fy 1 Q) (fun d=>co d/(d.totient:Real)))*
     A (fy 1 Q) (fun k=>1/(k.totient:Real)):=by
 calc
  A (fy 1 Q)
     (fun n=>A n.divisors co/(n.totient:Real))=
     A (fy 1 Q)
       (fun n=>A n.divisors (fun d=>co d/(n.totient:Real))):=
    U rfl (fun n _=>gQ n.divisors co (n.totient:Real))
  _<=A (fy 1 Q) (fun d=>A (fy 1 Q)
     (fun k=>co d/(d.totient:Real)*(1/(k.totient:Real)))):=
    cI Q
     (fun n d=>co d/(n.totient:Real))
     (fun d k=>co d/(d.totient:Real)*(1/(k.totient:Real)))
     (fun n d hn hd=>ck
       (fP fS (Finset.mem_Icc.mp hn).1)
       (y hd) (kE hd) (co d) (hF d))
     (fun a b _ _=>mul_nonneg (div_nonneg (hF a) (fF a.totient))
       (one_div_nonneg.mpr (fF b.totient)))
  _=(A (fy 1 Q) (fun d=>co d/(d.totient:Real)))*
     A (fy 1 Q) (fun k=>1/(k.totient:Real)):=
    (mg (fy 1 Q) (fy 1 Q)
     (fun d=>co d/(d.totient:Real)) (fun k=>1/(k.totient:Real))).symm
theorem aW (Q:Nat) (co:Nat->Real)
  (hF:forall n,0<=co n):
  A (fy 1 Q)
     (fun n=>A n.divisors co/(n.totient:Real))<=
    (1+V Q)^2*A (fy 1 Q) (fun d=>co d/(d.totient:Real)):=by
 have H:0<=
    A (fy 1 Q) (fun d=>co d/(d.totient:Real)):=
  m (fun d _=>div_nonneg (hF d) (fF d.totient))
 calc
  A (fy 1 Q)
     (fun n=>A n.divisors co/(n.totient:Real))<=
     (A (fy 1 Q) (fun d=>co d/(d.totient:Real)))*
       A (fy 1 Q) (fun k=>1/(k.totient:Real)):=bY Q co hF
  _<=(A (fy 1 Q) (fun d=>co d/(d.totient:Real)))*(1+V Q)^2:=bN (cq Q) H
  _=(1+V Q)^2*A (fy 1 Q) (fun d=>co d/(d.totient:Real)):=mul_comm _ _
end aA
end
section
namespace aA.aE
theorem bw (Q:Nat) {X:Real} (hX:1<=X):A (fy 1 Q)
     (fun q=>V q*V X/V (2:Real))<=
    (Q:Real)*V Q*V X/V (2:Real):=by
 have E:0<=V X:=b hX
 have H:0<=V (2:Real):=b (by norm_num)
 calc
  A (fy 1 Q)
     (fun q=>V q*V X/V (2:Real))<=
     A (fy 1 Q)
       (fun _=>V Q*V X/V (2:Real)):=by
    apply fC
    intro q hq
    have C:0<q:=fP fS (Finset.mem_Icc.mp hq).1
    have G:(q:Real)<=(Q:Real):=Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2
    have hLog:V q<=V Q:=e (Nat.cast_pos.mpr C) G
    exact j
     (Y hLog E) H
  _=(Q:Real)*(V Q*V X/V (2:Real)):=by
    rw[fL,nsmul_eq_mul]
    simp
  _=(Q:Real)*V Q*V X/V (2:Real):=by ring
end aA.aE
end
section
namespace aA.aB
theorem d3:aF 0=0:=by
 simp[aF]
theorem cW (N:Nat) (a:c2 N):aG 0 N a=0:=by
 simp[aG]
end aA.aB
end
section
namespace aA.aE
theorem cC {N y:Nat} {X:Real}
  (hX:0<=X) (hy:0<y) (H:y<=i5 X):
  V N*V y/V (2:Real)<=V N*V X/V (2:Real):=by
 have hLog:=e (Nat.cast_pos.mpr hy)
  ((Nat.cast_le.mpr H).trans (gL hX))
 exact j
  (bN hLog (ig N))
  (ip (by norm_num:(1:Real)<2)).le
theorem bu (N:Nat) {X:Real} (hX:1<=X):0<=V N*V X/V (2:Real):=div_nonneg (mul_nonneg (ig N) (b hX))
  (ip (by norm_num:(1:Real)<2)).le
end aA.aE
end
section
namespace aA.bv
theorem cw {N:Nat} [c1 N]
  (H:ce Complex N) (E:H≠1):
  H.primitiveCharacter≠1:=by
 intro G
 apply E
 rw[<-H.changeLevel_primitiveCharacter,G]
 simp
end aA.bv
end
section
namespace aA.bv
theorem bA {d e N:Nat} [c1 N]
  (hd:f d N) (he:f e N)
  (H:ce Complex d) (psi:ce Complex e)
  (C:H.IsPrimitive) (D:psi.IsPrimitive)
  (h:a hd H=a he psi):
  (kC d H:Sigma (fun q:Nat=>ce Complex q))=
    kC e psi:=by
 have G:=congrArg
  (fun eta:ce Complex N=>eta.conductor) h
 rw[gy,gy]at G
 rw[(gu H).mp C,(gu psi).mp D]at G
 subst e
 have E:=lx hd h
 cases E
 rfl
theorem cj {d N:Nat} [c1 N]
  (hd:f d N) (H:ce Complex d)
  (G:H.IsPrimitive):
  (kC (a hd H).conductor
    (a hd H).primitiveCharacter:Sigma (fun q:Nat=>ce Complex q))=kC d H:=by
 exact bA
  (a hd H).conductor_dvd_level hd
  (a hd H).primitiveCharacter H
  (a hd H).primitiveCharacter_isPrimitive G
  (a hd H).changeLevel_primitiveCharacter
end aA.bv
end
section
open scoped Classical
namespace aA.bv
theorem bX {N:Nat} [c1 N]
  (co:(q:Nat)->ce Complex q->Real):
  A (Finset.univ.erase (1:ce Complex N))
    (fun H=>co H.conductor H.primitiveCharacter)=
  A N.divisors (fun q=>
    A ((aO.aS q).erase 1) (co q)):=by
 symm
 rw[Finset.sum_sigma']
 refine lD
  (fun p hp=>a
    (y (Finset.mem_sigma.mp hp).1) p.2)
  ?mem ?inj ?surj ?weight
 case mem=>
  intro p hp
  have G:=(Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
  apply Finset.mem_erase.mpr
  exact X
    (fun h=>G ((ld _).mp h))
    (gw _)
 case inj=>
  intro p hp q hq h
  exact bA _ _ p.2 q.2
    (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2
    (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).2).2 h
 case surj=>
  intro H E
  exact kS (kC H.conductor H.primitiveCharacter)
    (kS (Finset.mem_sigma.mpr (X
     (Nat.mem_divisors.mpr (X H.conductor_dvd_level (c N)))
     (Finset.mem_erase.mpr (X
       (cw H (Finset.mem_erase.mp E).1)
       (Finset.mem_filter.mpr (X (gw _)
         H.primitiveCharacter_isPrimitive)))))) H.changeLevel_primitiveCharacter)
 case weight=>
  intro p hp
  exact(congrArg (fun z:Sigma (fun q:Nat=>ce Complex q)=>
    co z.1 z.2) (cj
     (y (Finset.mem_sigma.mp hp).1) p.2
     (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2)).symm
end aA.bv
end
section
open scoped Classical
namespace aA.bv
theorem ct {N:Nat} [c1 N]:(Finset.univ.erase (1:ce Complex N)).card+1=N.totient:=by
 have H:=Finset.card_erase_add_one
  (gw (1:ce Complex N))
 rw[kz,<-iX,fW Complex N]at H
 exact H
end aA.bv
end
section
namespace aA
theorem cn
  {N n x:Nat} (hN:Ne N 0) (hn:n<=x)
  (de:Not (fA n N)) (c6:IsPrimePow n):
  exists p k:Nat,And ((N.primeFactors:Set Nat) p)
    (And (0<k) (And (k<=L 2 x) (n=p^k))):=by
 have H:=(isPrimePow_nat_iff_bounded_log n).mp c6
 let k:Nat:=H.choose
 have c9:k<=L 2 n:=H.choose_spec.1
 have cp:0<k:=H.choose_spec.2.1
 have G:exists p:Nat,And (p<=n) (And (n=p^k) (fH p)):=H.choose_spec.2.2
 let p:Nat:=G.choose
 have E:n=p^k:=G.choose_spec.2.1
 have C:fH p:=G.choose_spec.2.2
 have hDiv:f p N:=by
  by_cases h:f p N
  case pos=>exact h
  case neg=>
    have c7:fA p N:=C.coprime_iff_not_dvd.mpr h
    have D:fA (p^k) N:=c7.pow_left k
    have c5:fA n N:=by
     rw[E]
     exact D
    exact False.elim (de c5)
 have cK:(N.primeFactors:Set Nat) p:=Nat.mem_primeFactors.mpr (X C (X hDiv hN))
 have c8:L 2 n<=L 2 x:=mf hn
 exact kS p (kS k
  (X cK (X cp (X (c9.trans c8) E))))
end aA
end
section
namespace aA
theorem cA
  {N n x:Nat} (hN:Ne N 0) (hn:n<=x)
  (c6:Not (fA n N)) (D:IsPrimePow n):
  f n (N^L 2 x):=by
 have H:=cn hN hn c6 D
 let p:Nat:=H.choose
 let k:Nat:=H.choose_spec.choose
 have G:=H.choose_spec.choose_spec
 have hDiv:f p N:=(Nat.mem_primeFactors.mp G.1).2.1
 have E:k<=L 2 x:=G.2.2.1
 have c5:n=p^k:=G.2.2.2
 have C:f (p^k) (N^L 2 x):=pow_dvd_pow_of_dvd_of_le hDiv E
 rw[c5]
 exact C
end aA
end
section
namespace aA
theorem ch
  {N:Nat} (hN:Ne N 0) (x:Nat):
  A ((fy 1 x).filter (fun n=>Not (fA n N)))
    bM<=(L 2 x:Real)*V N:=by
 classical
 let s:fI Nat:=(fy 1 x).filter (fun n=>Not (fA n N))
 have E:Ne (N^L 2 x) 0:=pow_ne_zero _ hN
 have C:forall n:Nat,
    (s.filter (fun m=>Ne (bM m) 0):Set Nat) n->
     ((N^L 2 x).divisors:Set Nat) n:=by
  intro n hn
  have H:And ((s:Set Nat) n) (Ne (bM n) 0):=
    (fO (s:=s) (a:=n)
     (p:=fun m:Nat=>Ne (bM m) 0)).mp hn
  have G:And ((fy 1 x:Set Nat) n) (Not (fA n N)):=
    (fO (s:=fy 1 x) (a:=n)
     (p:=fun m:Nat=>Not (fA m N))).mp H.1
  have D:n<=x:=(Finset.mem_Icc.mp G.1).2
  have hDiv:=cA hN D G.2
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp H.2)
  exact Nat.mem_divisors.mpr (X hDiv E)
 change A s bM<=_
 calc
  A s bM=A (s.filter (fun n=>Ne (bM n) 0))
       bM:=(Finset.sum_filter_ne_zero s).symm
  _<=A (N^L 2 x).divisors bM:=l C
     (fun _ _ _=>r)
  _=V ((N^L 2 x:Nat):Real):=mh
  _=(L 2 x:Real)*V N:=by
    rw[kR,kM]
end aA
end
section
namespace aA.aE
theorem cJ {x:Nat} (hx:0<x):(L 2 x:Real)<=V x/V (2:Real):=by
 have D:Ne x 0:=by omega
 have C:2^L 2 x<=x:=iV 2 D
 have H:((2^L 2 x:Nat):Real)<=(x:Real):=Nat.cast_le.mpr C
 norm_num only[kR]at H
 have G:V ((2:Real)^L 2 x)<=V x:=
  e (by positivity) H
 rw[kM]at G
 have c6:0<V (2:Real):=ip (by norm_num)
 have E:Ne (V (2:Real)) 0:=by linarith
 have c5:
    (V x/V (2:Real))*V (2:Real)=V x:=by
  field_simp[E]
 nlinarith
end aA.aE
end
section
namespace aA
theorem bs
  {N x:Nat} (hN:Ne N 0) (hx:0<x):
  A ((fy 1 x).filter (fun n=>Not (fA n N)))
    bM<=V N*V x/V (2:Real):=by
 calc
  A ((fy 1 x).filter (fun n=>Not (fA n N)))
     bM<=(L 2 x:Real)*V N:=ch hN x
  _<=(V x/V (2:Real))*V N:=Y (aE.cJ hx)
     (ig N)
  _=V N*V x/V (2:Real):=by ring
end aA
end
section
namespace aA.bv
theorem cy {N:Nat}
  (H:ce Complex N) (n:Nat):
  H (n:c2 N)-H.primitiveCharacter (n:c2 H.conductor)=if fA n N then 0
    else-H.primitiveCharacter (n:c2 H.conductor):=by
 by_cases h:fA n N
 case pos=>
  rw[if_pos h]
  have C:=H.primitiveCharacter_apply_of_isCoprime
    (Nat.isCoprime_iff_coprime.mpr h)
  have D:
     H.primitiveCharacter (n:c2 H.conductor)=H (n:c2 N):=by
    simpa only[kF]using C
  rw[D]
  ring
 case neg=>
  rw[if_neg h]
  have E:H (n:c2 N)=0:=
    H.map_nonunit (fun G=>h ((fZ n N).mp G))
  rw[E]
  ring
end aA.bv
end
section
namespace aA.bv
theorem ca
  {N:Nat} (H:ce Complex N) (n:Nat):
  norm ((bM n:Complex)*(H (n:c2 N)-H.primitiveCharacter (n:c2 H.conductor)))<=if fA n N then 0 else bM n:=by
 rw[cy]
 by_cases h:fA n N
 case pos=>
  rw[if_pos h,if_pos h]
  simp only[mul_zero,norm_zero,le_refl]
 case neg=>
  simp only[h,if_false]
  rw[norm_mul,norm_neg,jJ,lY r]
  exact mul_le_of_le_one_right r
    (H.primitiveCharacter.norm_le_one n)
end aA.bv
end
section
namespace aA.aC
theorem bV
  {N:Nat} (H:ce Complex N) (x:Nat):
  norm (aD x N H-aD x H.conductor H.primitiveCharacter)<=A ((fy 1 x).filter (fun n=>Not (fA n N)))
       bM:=by
 classical
 unfold aD
 rw[<-fN]
 calc
  norm (A (fy 1 x) (fun n=>
     (bM n:Complex)*H (n:c2 N)-(bM n:Complex)*H.primitiveCharacter (n:c2 H.conductor)))<=
     A (fy 1 x) (fun n=>norm
       ((bM n:Complex)*H (n:c2 N)-(bM n:Complex)*H.primitiveCharacter (n:c2 H.conductor))):=norm_sum_le _ _
  _<=A (fy 1 x) (fun n=>
     if fA n N then 0 else bM n):=by
    apply fC
    intro n hn
    rw[<-mul_sub]
    exact bv.ca H n
  _=A ((fy 1 x).filter (fun n=>Not (fA n N)))
     bM:=by
    rw[gj]
    apply U rfl
    intro n hn
    by_cases h:fA n N
    case pos=>
     have hh:Not (Not (fA n N)):=fun hn=>hn h
     rw[if_pos h,if_neg hh]
    case neg=>rw[if_neg h,if_pos h]
end aA.aC
end
section
namespace aA.aC
theorem bR
  {N x:Nat} [c1 N] (H:ce Complex N) (hx:0<x):
  norm (aD x N H)<=norm (aD x H.conductor H.primitiveCharacter)+V N*V x/V (2:Real):=by
 exact(norm_le_norm_add_norm_sub' (aD x N H)
  (aD x H.conductor H.primitiveCharacter)).trans
  (add_le_add (le_refl _) ((bV H x).trans
    (bs (c N) hx)))
end aA.aC
end
section
namespace aA.aE
theorem cb
  {I:Type} (s:fI I) (f g:I->Real) {B t:Real}
  (ht:0<t) (E:(s.card:Real)+1=t)
  (C:forall i:I,(s:Set I) i->f i<=g i+B):
  A s f/t+B/t<=A s g/t+B:=by
 have H:=fC C
 rw[gp,fL,nsmul_eq_mul]at H
 have hDiv:=j H ht.le
 have G:t*B/t=B:=by field_simp
 calc
  A s f/t+B/t<=(A s g+(s.card:Real)*B)/t+B/t:=add_le_add hDiv (le_refl _)
  _=A s g/t+((s.card:Real)+1)*B/t:=by ring
  _=A s g/t+B:=by rw[E,G]
end aA.aE
end
section
namespace aA.aB
theorem bI (x:Nat):(aF x:Complex)=A (fy 1 x) (fun n=>(bM n:Complex)):=by
 rw[aF,i3]
theorem cT (x N:Nat) (a:c2 N):(aG x N a:Complex)=A (fy 1 x) (fun n=>
     if a=(n:c2 N)then(bM n:Complex)else 0):=by
 rw[aG,i3]
 apply U rfl
 intro n _hn
 by_cases h:a=(n:c2 N)
 case pos=>simp only[if_pos h]
 case neg=>simp only[if_neg h,nO]
end aA.aB
end
section
namespace aA.bv
theorem bW
  {N:Nat} [c1 N] (a:Units (c2 N))
  (s:fI Nat) (f:Nat->Complex):
  A j8 (fun H:ce Complex N=>
    H (Q (a:c2 N))*A s (fun n=>f n*H (n:c2 N)))=
    (N.totient:Complex)*A s (fun n=>if(a:c2 N)=(n:c2 N)then f n else 0):=by
 classical
 simp_rw[fR]
 rw[jK]
 apply U rfl
 intro n _hn
 calc
  A j8 (fun H:ce Complex N=>
     H (Q (a:c2 N))*(f n*H (n:c2 N)))=
     f n*A j8 (fun H:ce Complex N=>
       H (Q (a:c2 N))*H (n:c2 N)):=by
    rw[fR]
    apply U rfl
    intro H _hchi
    ring
  _=f n*(if(a:c2 N)=(n:c2 N)then(N.totient:Complex)else 0):=by
    rw[il (R:=Complex) a.isUnit]
  _=(N.totient:Complex)*(if(a:c2 N)=(n:c2 N)then f n else 0):=by
    by_cases h:(a:c2 N)=(n:c2 N)
    case pos=>rw[if_pos h,if_pos h];ring
    case neg=>rw[if_neg h,if_neg h];ring
end aA.bv
end
section
open scoped Classical
namespace aA.bv
theorem bS
  {N:Nat} [c1 N] (a:Units (c2 N))
  (s:fI Nat) (f:Nat->Complex):
  (N.totient:Complex)*A s (fun n=>if(a:c2 N)=(n:c2 N)then f n else 0)=
    A (Finset.univ.erase (1:ce Complex N))
     (fun H=>H (Q (a:c2 N))*
       A s (fun n=>f n*H (n:c2 N)))+
     A s (fun n=>f n*
       (1:ce Complex N) (n:c2 N)):=by
 have E:(1:ce Complex N)
    (Q (a:c2 N))=1:=by
  rw[ZMod.inv_coe_unit]
  exact o0 (Q a)
 have G:=m9
  (j8:fI (ce Complex N))
  (fun H=>H (Q (a:c2 N))*
    A s (fun n=>f n*H (n:c2 N)))
  (gw (1:ce Complex N))
 rw[E,one_mul,bW]at G
 exact G.symm
end aA.bv
end
section
open scoped Classical
namespace aA.bv
theorem cu
  {N:Nat} [c1 N] (a:Units (c2 N))
  (s:fI Nat) (f:Nat->Complex):
  norm ((N.totient:Complex)*A s (fun n=>if(a:c2 N)=(n:c2 N)then f n else 0)-A s f)<=
    A (Finset.univ.erase (1:ce Complex N))
     (fun H=>norm (A s (fun n=>f n*H (n:c2 N))))+
    norm (A s f-A s (fun n=>f n*
     (1:ce Complex N) (n:c2 N))):=by
 have G:
    norm (A (Finset.univ.erase (1:ce Complex N))
     (fun H=>H (Q (a:c2 N))*
       A s (fun n=>f n*H (n:c2 N))))<=
    A (Finset.univ.erase (1:ce Complex N))
     (fun H=>norm (A s (fun n=>f n*H (n:c2 N)))):=by
  apply(norm_sum_le _ _).trans
  apply fC
  intro H _hchi
  rw[norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (H.norm_le_one (Q (a:c2 N)))
 calc
  norm ((N.totient:Complex)*A s (fun n=>if(a:c2 N)=(n:c2 N)then f n else 0)-A s f)=
    norm (A (Finset.univ.erase (1:ce Complex N))
     (fun H=>H (Q (a:c2 N))*
       A s (fun n=>f n*H (n:c2 N)))-
     (A s f-A s (fun n=>f n*
       (1:ce Complex N) (n:c2 N)))):=by
    rw[bS]
    congr 1
    ring
  _<=norm (A (Finset.univ.erase (1:ce Complex N))
     (fun H=>H (Q (a:c2 N))*
       A s (fun n=>f n*H (n:c2 N))))+
     norm (A s f-A s (fun n=>f n*(1:ce Complex N) (n:c2 N))):=norm_sub_le _ _
  _<=A (Finset.univ.erase (1:ce Complex N))
     (fun H=>norm (A s (fun n=>f n*H (n:c2 N))))+
     norm (A s f-A s (fun n=>f n*(1:ce Complex N) (n:c2 N))):=add_le_add G (le_refl _)
end aA.bv
end
section
namespace aA.bv
theorem cE (N n:Nat):(1:ce Complex N) (n:c2 N)=if fA n N then 1 else 0:=by
 by_cases h:fA n N
 case pos=>
  rw[if_pos h]
  exact ka ((fZ n N).mpr h)
 case neg=>
  rw[if_neg h]
  exact(1:ce Complex N).map_nonunit
    (fun H=>h ((fZ n N).mp H))
end aA.bv
end
section
namespace aA.bv
theorem cB (N:Nat)
  (s:fI Nat) (f:Nat->Complex):
  A s f-A s (fun n=>
    f n*(1:ce Complex N) (n:c2 N))=
    A (s.filter (fun n=>Not (fA n N))) f:=by
 rw[<-fN,gj]
 apply U rfl
 intro n _hn
 rw[cE]
 by_cases h:fA n N
 case pos=>
  have G:Not (Not (fA n N)):=fun H=>H h
  rw[if_pos h,if_neg G,mul_one,sub_self]
 case neg=>
  rw[if_neg h,if_pos h,mul_zero,sub_zero]
end aA.bv
end
section
namespace aA.bv
theorem bZ
  {N x:Nat} [c1 N] (hx:0<x):
  norm ((aB.aF x:Complex)-aC.aD x N (1:ce Complex N))<=V N*V x/V (2:Real):=by
 rw[aB.bI,aC.aD,cB,<-i3]
 rw[oP
  (m (fun _ _=>r))]
 exact bs (c N) hx
end aA.bv
end
section
namespace aA.aE
theorem cz {t p q B:Real}
  (ht:0<t) (h:abs (t*p-q)<=B):
  abs (p-q/t)<=B/t:=by
 have hId:t*(p-q/t)=t*p-q:=by field_simp
 have H:t*(B/t)=B:=by field_simp
 have E:abs (t*p-q)=t*abs (p-q/t):=by
  rw[<-hId,abs_mul,abs_of_pos ht]
 have G:t*abs (p-q/t)<=t*(B/t):=by
  rw[<-E,H]
  exact h
 exact le_of_mul_le_mul_left G ht
end aA.aE
end
section
open scoped Classical
namespace aA.aB
theorem bT
  {N x:Nat} [c1 N] (a:Units (c2 N)) (hx:0<x):
  abs (aG x N (a:c2 N)-aF x/(N.totient:Real))<=A (Finset.univ.erase (1:ce Complex N))
     (fun G=>norm (aC.aD x N G))/(N.totient:Real)+
    V N*V x/((N.totient:Real)*V (2:Real)):=by
 have H:=bv.cu a
  (fy 1 x) (fun n=>(bM n:Complex))
 rw[<-cT,<-bI]at H
 change norm ((N.totient:Complex)*(aG x N (a:c2 N):Complex)-(aF x:Complex))<=A (Finset.univ.erase (1:ce Complex N))
    (fun G=>norm (aC.aD x N G))+
  norm ((aF x:Complex)-aC.aD x N
    (1:ce Complex N))at H
 have E:=H.trans (add_le_add (le_refl _)
  (bv.bZ hx))
 rw[<-mi N.totient,<-j2,<-mj,jJ,fT]at E
 have D:(0:Real)<(N.totient:Real):=Nat.cast_pos.mpr (Nat.totient_pos.mpr (p N))
 have C:=aE.cz D E
 simpa only[add_div,div_div,mul_comm (V (2:Real)) (N.totient:Real)]
  using C
end aA.aB
end
section
open scoped Classical
namespace aA.aB
theorem bQ
  {N x:Nat} [c1 N] (a:Units (c2 N)) (hx:0<x):
  abs (aG x N (a:c2 N)-aF x/(N.totient:Real))<=A N.divisors (fun d=>
     A ((aO.aS d).erase 1)
       (fun H=>norm (aC.aD x d H)))/(N.totient:Real)+
    V N*V x/V (2:Real):=by
 have D:
    ((Finset.univ.erase (1:ce Complex N)).card:Real)+1=(N.totient:Real):=by
  have c5:=congrArg (fun m:Nat=>(m:Real))
    (bv.ct (N:=N))
  simpa only[gX,gz]using c5
 have C:(0:Real)<(N.totient:Real):=Nat.cast_pos.mpr (Nat.totient_pos.mpr (p N))
 have E:=aE.cb
  (Finset.univ.erase (1:ce Complex N))
  (fun H=>norm (aC.aD x N H))
  (fun H=>norm (aC.aD x H.conductor H.primitiveCharacter))
  C D
  (fun H _=>aC.bR H hx)
 simp only[div_div,mul_comm (V (2:Real)) (N.totient:Real)]at E
 have G:=(bT a hx).trans E
 rw[bv.bX (N:=N)
  (fun d H=>norm (aC.aD x d H))]at G
 exact G
end aA.aB
end
section
open scoped Classical
namespace aA.aB
theorem bP
  {X:Real} {N y:Nat} [c1 N] (a:Units (c2 N))
  (hX:2<=X) (hy:y<=i5 X):
  abs (aG y N (a:c2 N)-aF y/(N.totient:Real))<=A N.divisors (fun d=>
     A ((aO.aS d).erase 1)
       (fun H=>aC.aP X H))/(N.totient:Real)+
    V N*V X/V (2:Real):=by
 have C:0<=X:=by linarith
 have D:1<=X:=by linarith
 have G:(0:Real)<(N.totient:Real):=Nat.cast_pos.mpr (Nat.totient_pos.mpr (p N))
 by_cases E:y=0
 case pos=>
  subst y
  rw[cW,d3,zero_div,sub_zero,abs_zero]
  exact add_nonneg (div_nonneg
    (m (fun d _=>m
     (fun H _=>aC.bE X H))) G.le)
    (aE.bu N D)
 case neg=>
  apply(bQ a
    (gR E)).trans
  exact add_le_add (j
    (fC (fun d _=>fC
     (fun H _=>aC.aZ H hy)))
    G.le) (aE.cC C
     (gR E) hy)
end aA.aB
end
section
namespace aA.aB
theorem aX
  {X:Real} {N:Nat} [c1 N] (hX:2<=X):
  aK X N<=A N.divisors (aI X)/(N.totient:Real)+V N*V X/V (2:Real):=by
 unfold aK
 exact ciSup_le (fun a=>ciSup_le (fun y=>
  bP
    a hX (mF y.isLt)))
end aA.aB
end
section
namespace aA.aB
theorem dj
  (Q:Nat) {X:Real} (hX:2<=X):
  bB X Q<=(1+V Q)^2*bC X Q+(Q:Real)*V Q*V X/V (2:Real):=by
 have G:1<=X:=by linarith
 unfold bB
 calc
  A (fy 1 Q) (aK X)<=A (fy 1 Q) (fun q=>
       A q.divisors (aI X)/(q.totient:Real)+V q*V X/V (2:Real)):=by
    apply fC
    intro q hq
    have H:0<q:=fP fS (Finset.mem_Icc.mp hq).1
    let:c1 q:=pR (mE H)
    exact aX hX
  _=A (fy 1 Q)
       (fun q=>A q.divisors (aI X)/(q.totient:Real))+
     A (fy 1 Q)
       (fun q=>V q*V X/V (2:Real)):=gp
  _<=(1+V Q)^2*bC X Q+(Q:Real)*V Q*V X/V (2:Real):=add_le_add
     (aW Q
       (aI X) (aY X))
     (aE.bw Q (X:=X) G)
end aA.aB
end
section
namespace aA.aL
noncomputable def aM (n q:Nat) (a:c2 q):Real:=(if a=(n:c2 q)then bM n else 0)-bM n/(q.totient:Real)
end aA.aL
end
section
namespace aA.aL
theorem cL (N q:Nat) (a:c2 q):A (fy 1 N) (fun n=>aM n q a)=
    aB.aG N q a-aB.aF N/(q.totient:Real):=by
 unfold aM aB.aG
  aB.aF
 rw[fN,gQ]
end aA.aL
end
section
namespace aA.aL
theorem cd {X:Real} {q k:Nat}
  (a:Units (c2 q)) (hk:k<=i5 X):
  abs (A (fy 1 k)
    (fun n=>aM n q (a:c2 q)))<=
    aB.aK X q:=by
 let co:Units (c2 q)->Real:=fun u=>
  iSup (fun y:Fin (i5 X+1)=>
    abs (aB.aG y.val q (u:c2 q)-aB.aF y.val/(q.totient:Real)))
 let bM:Fin (i5 X+1)->Real:=fun y=>
  abs (aB.aG y.val q (a:c2 q)-aB.aF y.val/(q.totient:Real))
 let y:Fin (i5 X+1):={val:=k,isLt:=kc hk}
 unfold aB.aK
 change abs (A (fy 1 k)
  (fun n=>aM n q (a:c2 q)))<=iSup co
 calc
  abs (A (fy 1 k)
    (fun n=>aM n q (a:c2 q)))=bM y:=by
     dsimp [bM,y]
     rw[cL]
  _<=iSup bM:=le_ciSup (nn bM).bddAbove y
  _=co a:=by rfl
  _<=iSup co:=le_ciSup (nn co).bddAbove a
end aA.aL
end
open Finset ArithmeticFunction aA aA.aB
theorem cR:OMA.aR.H3:=by
 classical
 intro x Q B hx
 refine⟨aK x,?_,?_⟩
 ·intro q _ a t ht
  have he:=aL.cd (X:=(x:O)) a
    (show t<=⌊(x:O)⌋₊ by simpa using ht)
  have ee:(∑n∈Icc 1 t,((if(n:c2 q)=(a:c2 q)then(1:O)else 0)
     -1/(q.totient:O))*(Λ n:O))=
     ∑n∈Icc 1 t,aL.aM n q a:=by
    apply sum_congr rfl
    intro n _
    unfold aL.aM
    by_cases h:(n:c2 q)=(a:c2 q)
    ·simp[h,sub_mul,div_eq_mul_inv,mul_comm]
    ·simp[h,nU h,div_eq_mul_inv,mul_comm]
  simpa only[ee]using he
 ·have dk:(2:O)<=(x:O):=by exact_mod_cast hx.le
  have E:(1:O)<=(x:O):=by linarith
  let co:ℕ->O:=fun d=>if fA d B then aI (x:O) d else 0
  have G:∀d:ℕ,0<=co d:=fun d=>by
    dsimp only[co]
    split_ifs
    ·exact aY (x:O) d
    ·exact le_refl 0
  have de:∑q∈(Icc 1 Q).filter (fun q=>fA q B),aK (x:O) q<=
     (∑q∈(Icc 1 Q).filter (fun q=>fA q B),(∑d∈q.divisors,co d)/(q.totient:O))+
     ∑q∈(Icc 1 Q).filter (fun q=>fA q B),V (q:O)*V (x:O)/V 2:=by
    rw[<-gp]
    apply fC
    intro q hq
    obtain⟨cp,c9⟩:=Finset.mem_filter.mp hq
    have cK:0<q:=fP fS (Finset.mem_Icc.mp cp).1
    have:c1 q:=pR (mE cK)
    have c8:=aX (X:=(x:O)) (N:=q) dk
    have C:∑d∈q.divisors,aI (x:O) d=∑d∈q.divisors,co d:=by
     apply U rfl
     intro d hd
     dsimp only[co]
     rw[if_pos (c9.coprime_dvd_left (y hd))]
    rwa[C]at c8
  have D:∑q∈(Icc 1 Q).filter (fun q=>fA q B),(∑d∈q.divisors,co d)/(q.totient:O)<=
     (1+V (Q:O))^2* ∑d∈(Icc 1 Q).filter (fun d=>fA d B),
         aI (x:O) d/(d.totient:O):=by
    have hSub:∑q∈(Icc 1 Q).filter (fun q=>fA q B),(∑d∈q.divisors,co d)/(q.totient:O)<= ∑q∈Icc 1 Q,(∑d∈q.divisors,co d)/(q.totient:O):=
     l (gr _ _) (fun q _ _=>
       div_nonneg (m fun d _=>G d) (fF _))
    have H:=aW Q co G
    have c7:∑d∈Icc 1 Q,co d/(d.totient:O)=
       ∑d∈(Icc 1 Q).filter (fun d=>fA d B),
         aI (x:O) d/(d.totient:O):=by
     rw[gj]
     apply U rfl
     intro d _
     dsimp only[co]
     split_ifs<;>simp
    rw[c7]at H
    exact hSub.trans H
  have c5:∑q∈(Icc 1 Q).filter (fun q=>fA q B),V (q:O)*V (x:O)/V 2<=
     (Q:O)*V (Q:O)*V (x:O)/V 2:=by
    have hSub:∑q∈(Icc 1 Q).filter (fun q=>fA q B),V (q:O)*V (x:O)/V 2<= ∑q∈Icc 1 Q,V (q:O)*V (x:O)/V 2:=
     l (gr _ _) (fun q _ _=>
       aE.bu q E)
    exact hSub.trans (aE.bw Q (X:=(x:O)) E)
  have c6:=de.trans (add_le_add D c5)
  simpa only[aI,aO.aS,aC.aP,aC.aD,gH]using c6
theorem da:OMA.aJ.H1:=OMA.aR.main cP cU cR
end
end
end
end
section
open Finset Real Filter
namespace bL
theorem d2 (n:ℕ) (H:2<n):d n<=(2*n)^q (2*n)*4^(2*n/3)* ∏p∈(fD n (2*n)).filter fH,p:=by
 let f:ℕ->ℕ:=fun x=>x^(d n).factorization x
 have h1:(∏p∈o (2*n/3+1),f p)*(∏p∈K (2*n/3+1) (n+1),f p)*
    (∏p∈K (n+1) (2*n+1),f p)=d n:=by
  rw[l2,jT _ (by omega) (by omega),
    jT _ (by omega) (by omega),<-l2]
  exact Nat.prod_pow_factorization_centralBinom n
 have h2:∏p∈K (2*n/3+1) (n+1),f p=1:=by
  apply ml
  intro p hp
  rw[nZ]at hp
  by_cases c5:p.Prime
  · show p^(d n).factorization p=1
    rw[Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul H (by omega)
     (by omega),pow_zero]
  · show p^(d n).factorization p=1
    rw[gG _ c5,pow_zero]
 have h3:∏p∈K (n+1) (2*n+1),f p<=
    ∏p∈(fD n (2*n)).filter fH,p:=by
  have C:K (n+1) (2*n+1)=fD n (2*n):=by
    ext p
    simp only[nZ,s]
    omega
  rw[C,<-gs (fD n (2*n)) fH]
  have D:∏p∈(fD n (2*n)).filter (fun p=>¬p.Prime),f p=1:=by
    apply ml
    intro p hp
    simp only[fO]at hp
    show p^(d n).factorization p=1
    rw[gG _ hp.2,pow_zero]
  rw[D,mul_one]
  apply iy
  intro p hp
  simp only[fO,s]at hp
  show p^(d n).factorization p<=p
  have hle:(d n).factorization p<=1:=by
    unfold d
    apply jh
    have:n+1<=p:=hp.1.1
    nlinarith
  calc p^(d n).factorization p<=p^1:=jB hp.2.pos hle
    _=p:=pow_one p
 have h0:∏p∈o (2*n/3+1),f p<=
    (2*n)^q (2*n)*4^(2*n/3):=by
  have E:0<n:=by omega
  have G:1<=2*n:=by omega
  let S:={p∈o (2*n/3+1) | fH p}
  have:∏x∈S,f x=∏x∈o (2*n/3+1),f x:=by
    refine Finset.prod_filter_of_ne fun p _ h=> ?_
    contrapose h
    dsimp only[f]
    rw[gG n.centralBinom h,_root_.pow_zero]
  rw[<-this,<-gs S (· <=q (2*n))]
  apply mul_le_mul'
  · refine(iy fun p _=>(?_:f p<=2*n)).trans ?_
    ·exact Nat.pow_factorization_choose_le (mul_pos two_pos E)
    have:(fy 1 (q (2*n))).card=q (2*n):=by
     rw[mw,gS]
    rw[mI]
    refine pow_right_mono₀ G ((jM fun x hx=> ?_).trans this.le)
    obtain⟨h1,h2⟩:=Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le,h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    refine(iy fun p hp=>(?_:f p<=p)).trans ?_
    ·obtain⟨h1,h2⟩:=Finset.mem_filter.1 hp
     refine(pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
     exact jh (Nat.sqrt_lt'.mp<| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (gr _ _) ?_
    exact fun p hp _=>(Finset.mem_filter.1 hp).2.one_lt.le
 calc d n=(∏p∈o (2*n/3+1),f p)*(∏p∈K (2*n/3+1) (n+1),f p)*(∏p∈K (n+1) (2*n+1),f p):=h1.symm
  _<=((2*n)^q (2*n)*4^(2*n/3))*1* ∏p∈(fD n (2*n)).filter fH,p:=by
    rw[h2]
    exact gF (gF h0 le_rfl) h3
  _=(2*n)^q (2*n)*4^(2*n/3)* ∏p∈(fD n (2*n)).filter fH,p:=by ring
theorem bH (n:ℕ) (hn:4<=n):(n:O)/3*log 4-log n-√(2*n)*log (2*n)<=(((fD n (2*n)).filter fH).card:O)*log (2*n):=by
 set B:=(fD n (2*n)).filter fH with hB
 set Q:ℕ:=∏p∈B,p with hQ
 have E:0<Q:=fM fun p hp=>(Finset.mem_filter.1 hp).2.pos
 have key:4^n<n*((2*n)^q (2*n)*4^(2*n/3)*Q):=
  lt_of_lt_of_le (Nat.four_pow_lt_mul_centralBinom n hn)
    (gg n (d2 n (by omega)))
 have c5:(4:O)^n<(n:O)*(((2*n:ℕ):O)^q (2*n)*
    (4:O)^(2*n/3)*(Q:O)):=by
  exact_mod_cast key
 have c9:(0:O)<n:=by exact_mod_cast(show 0<n by omega)
 have dk:(0:O)<((2*n:ℕ):O):=by exact_mod_cast(show 0<2*n by omega)
 have c7:(0:O)<(Q:O):=by exact_mod_cast E
 have H:=mV (by positivity) c5
 rw[log_pow,log_mul c9.ne' (by positivity),log_mul (by positivity) c7.ne',
  log_mul (by positivity) (by positivity),log_pow,log_pow]at H
 have de:log (Q:O)<=(B.card:O)*log (2*n):=by
  rw[hQ,na,pj (fun p hp=>by
    have:=(Finset.mem_filter.1 hp).2.pos
    positivity)]
  have:∀p∈B,log (p:O)<=log (2*n):=by
    intro p hp
    have G:=Finset.mem_filter.1 hp
    have cp:(0:O)<p:=by exact_mod_cast G.2.pos
    have cK:(p:O)<=2*n:=by
     have:=(Finset.mem_Ioc.1 G.1).2
     exact_mod_cast this
    exact e cp cK
  calc∑p∈B,log (p:O)<=∑_p∈B,log (2*n):=fC this
    _=(B.card:O)*log (2*n):=by rw[fL,nsmul_eq_mul]
 have C:(q (2*n):O)<=√(2*n):=by
  have:=nat_sqrt_le_real_sqrt (a:=2*n)
  push_cast at this
  exact this
 have hdiv:((2*n/3:ℕ):O)<=2*n/3:=by
  have:=Nat.cast_div_le (α:=O) (m:=2*n) (n:=3)
  push_cast at this
  exact this
 have D:0<=log (2*n):=b (by
  have:(4:O)<=n:=by exact_mod_cast hn
  linarith)
 have c8:0<=log 4:=b (by norm_num)
 have c6:(((2*n:ℕ):O))=2*(n:O):=by push_cast;ring
 rw[c6]at H
 have t1:(q (2*n):O)*log (2*n)<=√(2*n)*log (2*n):=Y C D
 have t2:((2*n/3:ℕ):O)*log 4<=2*n/3*log 4:=Y hdiv c8
 nlinarith
lemma d1 (y:O) (hy:0<y):log y<=4*y^(1/4:O):=by
 have hv:0<y^(1/4:O):=hH hy _
 have h4:(y^(1/4:O))^4=y:=by
  rw[<-gv,<-hZ hy.le]
  norm_num
 have:=ga hv
 have e:log y=4*log (y^(1/4:O)):=by
  conv_lhs=>rw[<-h4]
  rw[log_pow]
  norm_num
 rw[e]
 linarith
lemma d6 {v n x:O} (hv:32<=v) (hx:x=v^4) (c7:(x-1)/2<=n)
  (_hn2:2*n<=x) (G:1.386<=log 4) (c5:log x<=4*v)
  (D:log n<=log x) (C:log (2*n)<=log x)
  (E:√(2*n)<=v^2) (H:0<=log (2*n)):
  x/10<=n/3*log 4-log n-√(2*n)*log (2*n):=by
 have c9:0<v:=by linarith
 have a1:√(2*n)*log (2*n)<=4*v^3:=by
  have c8:0<=√(2*n):=iu _
  calc√(2*n)*log (2*n)<=v^2*log (2*n):=Y E H
    _<=v^2*(4*v):=by
       apply bN _ (by positivity)
       linarith
    _=4*v^3:=by ring
 have cp:1<=x:=by
  rw[hx]
  have:(1:O)<=v:=by linarith
  exact one_le_pow₀ this
 have c6:0<=n:=by linarith
 have a2:n/3*1.386<=n/3*log 4:=by
  apply bN G
  linarith
 have a3:(0.131:O)*v^4≥4*v^3+4*v+1:=by
  have h1:4*v^3+4*v+1<=4.1*v^3:=by nlinarith
  have h2:4.1*v^3<=0.131*v^4:=by
    have:0.131*v^4-4.1*v^3=v^3*(0.131*v-4.1):=by ring
    have:0<=v^3*(0.131*v-4.1):=by
     apply mul_nonneg (by positivity)
     linarith
    linarith
  linarith
 linarith
lemma d8 {v x c L:O} (hv:32<=v) (hx:x=v^4) (hL:0<L)
  (H:L<=4*v) (G:log 4<1.3863)
  (hc:c<=log 4*x/(L/2)+v^2):
  c<=4*x/L:=by
 have E:0<v:=by linarith
 have e1:log 4*x/(L/2)=2*log 4*x/L:=by
  field_simp
 rw[e1]at hc
 have key:v^2<=(4-2*log 4)*x/L:=by
  rw[le_div_iff₀ hL,hx]
  have h1:v^2*L<=v^2*(4*v):=bN H (by positivity)
  have h2:v^2*(4*v)<=(4-2*log 4)*v^4:=by
    have:1.2274<=4-2*log 4:=by linarith
    have h3:v^2*(4*v)<=1.2274*v^4:=by
     have:1.2274*v^4-v^2*(4*v)=v^3*(1.2274*v-4):=by ring
     have:0<=v^3*(1.2274*v-4):=by
       apply mul_nonneg (by positivity)
       linarith
     linarith
    have h4:1.2274*v^4<=(4-2*log 4)*v^4:=
     Y this (by positivity)
    linarith
  linarith
 have e2:4*x/L=2*log 4*x/L+(4-2*log 4)*x/L:=by
  field_simp
  ring
 rw[e2]
 linarith
lemma d7 {u r c:O} (hu:30<=u) (hr:r=u^2) (c5:1.386<=log 4)
  (D:log r<=2*u) (G:log (2*r^2)<=4*u+1)
  (H:0<log (2*r^2))
  (c7:√(2*r^2)<=1.415*r)
  (hc:r^2/3*log 4-log (r^2)-√(2*r^2)*log (2*r^2)<=c*log (2*r^2)):
  r<=c:=by
 have c8:0<u:=by linarith
 have c6:0<r:=by rw[hr];positivity
 have C:log (r^2)=2*log r:=by rw[log_pow];norm_num
 rw[C]at hc
 by_contra E
 push Not at E
 have h1:c*log (2*r^2)<r*log (2*r^2):=mul_lt_mul_of_pos_right E H
 have h2:√(2*r^2)*log (2*r^2)<=1.415*r*(4*u+1):=by
  have:0<=√(2*r^2):=iu _
  calc√(2*r^2)*log (2*r^2)<=(1.415*r)*log (2*r^2):=Y c7 H.le
    _<=1.415*r*(4*u+1):=bN G (by positivity)
 have h3:r*log (2*r^2)<=r*(4*u+1):=bN G c6.le
 have h4:r^2/3*1.386<=r^2/3*log 4:=
  bN c5 (by positivity)
 rw[hr]at h2 h3 h4 D
 have h5:(2.415:O)*u^2*(4*u+1)+4*u<u^4*0.462:=by
  have:(2.415:O)*u^2*(4*u+1)+4*u<=10*u^3:=by nlinarith
  have:10*u^3<u^4*0.462:=by
    have e:u^4*0.462-10*u^3=u^3*(0.462*u-10):=by ring
    have:0<u^3*(0.462*u-10):=by
     apply mul_pos (by positivity)
     linarith
    linarith
  linarith
 rw[hr]at h1 hc
 nlinarith
lemma bK:(1.386:O)<=log 4:=by
 have h:log 4=2*log 2:=by
  rw[show(4:O)=2^2 by norm_num,log_pow]
  norm_num
 have:=ks
 rw[h]
 linarith
lemma d9:log 4<(1.3863:O):=by
 have h:log 4=2*log 2:=by
  rw[show(4:O)=2^2 by norm_num,log_pow]
  norm_num
 have:=jy
 rw[h]
 linarith
theorem main:OMA.aJ.H2:=by
 have ds:as (fun x:ℕ=>⌊(log (x:O))^(1/5:O)⌋₊) fJ fJ:=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
 filter_upwards[ds.eventually_ge_atTop 900,N (32^4:ℕ)]
  with x hr hx
 intro X r P
 have dI:900<=r:=hr
 have dO:((32:O)^4)<=(x:O):=by exact_mod_cast hx
 have H:(0:O)<x:=by linarith
 have hX:X=(x:O):=rfl
 set v:O:=(x:O)^(1/4:O)with dv
 have c7:(x:O)=v^4:=by
  rw[dv,<-gv,<-hZ H.le]
  norm_num
 have dN:0<v:=hH H _
 have de:32<=v:=by
  by_contra h
  push Not at h
  have:v^4<32^4:=by gcongr
  linarith
 have cK:√(x:O)=v^2:=by
  rw[c7,show v^4=(v^2)^2 by ring,mO (by positivity)]
 have c9:log (x:O)<=4*v:=d1 _ H
 have G:0<log (x:O):=log_pos (by linarith)
 refine⟨?_,?_,?_⟩
 ·
  have dF:4<=r^2:=by nlinarith
  have hc:=bH (r^2) dF
  set B:=(fD (r^2) (2*r^2)).filter fH with hB
  have dM:(900:O)<=(r:O):=by exact_mod_cast dI
  have dn:(0:O)<r:=by linarith
  set u:O:=√(r:O)with cp
  have dq:(r:O)=u^2:=by rw[cp,i0 dn.le]
  have dA:30<=u:=by
    rw[cp]
    rw[le_sqrt (by norm_num) dn.le]
    linarith
  have dy:log (r:O)<=2*u:=by
    have h1:=ga (show 0<u by linarith)
    have h2:log (r:O)=2*log u:=by
     rw[dq,log_pow]
     norm_num
    linarith
  have dw:log (2*(r:O)^2)<=4*u+1:=by
    rw[log_mul (by norm_num) (by positivity),log_pow]
    have:=jy
    push_cast
    linarith
  have du:0<log (2*(r:O)^2):=log_pos (by nlinarith)
  have c6:√(2*(r:O)^2)<=1.415*r:=by
    rw[sqrt_le_iff]
    constructor
    ·positivity
    ·nlinarith
  have hc':(r:O)^2/3*log 4-log ((r:O)^2)-
     √(2*(r:O)^2)*log (2*(r:O)^2)<=(B.card:O)*log (2*(r:O)^2):=by
    have:=hc
    push_cast at this
    exact this
  have E:(r:O)<=(B.card:O):=d7 dA dq bK dy dw du c6 hc'
  have dt:r<=B.card:=by exact_mod_cast E
  obtain⟨bM,dB,dC⟩:=Finset.exists_subset_card_eq dt
  refine⟨bM,dC,fun h hh=> ?_⟩
  have hb:=Finset.mem_filter.1 (dB hh)
  have dD:=Finset.mem_Ioc.1 hb.1
  refine⟨hb.2,?_,dD.2⟩
  have:r<r^2:=by nlinarith
  omega
 ·
  set n:=x/2 with dK
  have dk:4<=n:=by omega
  have hc:=bH n dk
  have C:(fD n (2*n)).filter fH⊆P:=by
    intro p hp
    rw[fO,s]at hp
    show p∈(fD (x/2) x).filter fH
    rw[fO,s]
    exact⟨⟨hp.1.1,by omega⟩,hp.2⟩
  have dr:(((fD n (2*n)).filter fH).card:O)<=(P.card:O):=by
    exact_mod_cast jM C
  have dG:(0:O)<n:=by exact_mod_cast(show 0<n by omega)
  have dH:((x:O)-1)/2<=n:=by
    have:x<=2*n+1:=by omega
    have:(x:O)<=2*n+1:=by exact_mod_cast this
    linarith
  have D:2*(n:O)<=x:=by
    have:2*n<=x:=by omega
    exact_mod_cast this
  have dx:log n<=log x:=e dG (by linarith)
  have c8:log (2*n)<=log x:=e (by positivity) D
  have dz:0<=log (2*(n:O)):=b (by
    have:(4:O)<=n:=by exact_mod_cast dk
    linarith)
  have c6:√(2*(n:O))<=v^2:=by
    rw[<-cK]
    exact sqrt_le_sqrt D
  have dL:=d6 de c7 dH D bK c9 dx c8 c6 dz
  have dJ:(x:O)/10<=
     (((fD n (2*n)).filter fH).card:O)*log x:=by
    have dE:(0:O)<=(((fD n (2*n)).filter fH).card:O):=fF _
    have:=bN c8 dE
    linarith
  rw[hX,mul_div_assoc,show(1/10:O)*((x:O)/log x)=(x:O)/10/log x by ring,div_le_iff₀ G]
  have:=Y dr G.le
  linarith
 ·
  have C:P⊆w x:=by
    intro p hp
    have c5:p∈(fD (x/2) x).filter fH:=hp
    rw[fO,s]at c5
    exact Nat.mem_primesLE.mpr ⟨c5.1.2,c5.2⟩
  have E:(P.card:O)<=(Nat.primeCounting x:O):=by
    rw[<-Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast jM C
  have dm:=nP (x:=(x:O)) (by linarith)
  rw[gH,pv H.le,cK]at dm
  rw[hX]
  exact d8 de c7 G c9 d9 (E.trans dm)
end bL
theorem db:OMA.aJ.H2:=bL.main
end
section
open MeasureTheory Set Real Filter
namespace bO
lemma aQ {A T u:O} (hA:0<A) (hT:0<=T) (hu:u∈h 0 T):0<1+A*u:=by
 rw[Set.uIcc_of_le hT]at hu
 have:=hu.1
 positivity
lemma aN (A u:O):HasDerivAt (fun u=>1+A*u) A u:=by
 simpa using((hasDerivAt_id u).const_mul A).const_add 1
lemma aU {A T:O} (hA:0<A) (hT:0<=T):ContinuousOn (fun u=>(1+A*u)⁻¹) (h 0 T):=
 ContinuousOn.inv₀ (by fun_prop) (fun u hu=>(aQ hA hT hu).ne')
lemma df {A T:O} (hA:0<A) (hT:0<=T): ∫u in(0:O)..T,(1+A*u)⁻¹=A⁻¹*V (1+A*T):=by
 have H:∀u∈h 0 T,
    HasDerivAt (fun u=>A⁻¹*V (1+A*u)) ((1+A*u)⁻¹) u:=by
  intro u hu
  have h2:=((aN A u).log (aQ hA hT hu).ne').const_mul A⁻¹
  have G:A≠0:=hA.ne'
  have hp:=(aQ hA hT hu).ne'
  refine h2.congr_deriv ?_
  field_simp
 rw[fK H
  ((aU hA hT).intervalIntegrable)]
 simp only[mul_zero,add_zero,mJ]
 try ring
lemma dg {A T:O} (hA:0<A) (hT:0<=T): ∫u in(0:O)..T,((1+A*u)⁻¹)^2=A⁻¹*(1-(1+A*T)⁻¹):=by
 have H:∀u∈h 0 T,
    HasDerivAt (fun u=>-A⁻¹*(1+A*u)⁻¹) (((1+A*u)⁻¹)^2) u:=by
  intro u hu
  have hp:=(aQ hA hT hu).ne'
  have h2:=((aN A u).inv hp).const_mul (-A⁻¹)
  have G:A≠0:=hA.ne'
  refine h2.congr_deriv ?_
  field_simp
 rw[fK H
  (((aU hA hT).pow 2).intervalIntegrable)]
 simp only[mul_zero,add_zero,inv_one,mul_one]
 try ring
lemma dh {A T:O} (hA:0<A) (hT:0<=T): ∫u in(0:O)..T,u*((1+A*u)⁻¹)^2=A⁻¹^2*(V (1+A*T)+(1+A*T)⁻¹-1):=by
 have H:∀u∈h 0 T,
    HasDerivAt (fun u=>A⁻¹^2*(V (1+A*u)+(1+A*u)⁻¹))
     (u*((1+A*u)⁻¹)^2) u:=by
  intro u hu
  have hp:=(aQ hA hT hu).ne'
  have h2:=(((aN A u).log hp).add ((aN A u).inv hp)).const_mul
    (A⁻¹^2)
  have G:A≠0:=hA.ne'
  refine h2.congr_deriv ?_
  field_simp
  ring
 rw[fK H
  ((continuousOn_id.mul ((aU hA hT).pow 2)).intervalIntegrable)]
 simp only[mul_zero,add_zero,inv_one,mJ]
 try ring
lemma di {A T:O} (hA:0<A) (hT:0<=T): ∫u in(0:O)..T,u^2*((1+A*u)⁻¹)^2=A⁻¹^3*((1+A*T)-2*V (1+A*T)-(1+A*T)⁻¹):=by
 have H:∀u∈h 0 T,
    HasDerivAt (fun u=>A⁻¹^3*((1+A*u)-2*V (1+A*u)-(1+A*u)⁻¹))
     (u^2*((1+A*u)⁻¹)^2) u:=by
  intro u hu
  have hp:=(aQ hA hT hu).ne'
  have h2:=(((aN A u).sub (((aN A u).log hp).const_mul 2)).sub
    ((aN A u).inv hp)).const_mul (A⁻¹^3)
  have G:A≠0:=hA.ne'
  refine h2.congr_deriv ?_
  field_simp
  ring
 rw[fK H
  (((continuousOn_id.pow 2).mul ((aU hA hT).pow 2)).intervalIntegrable)]
 simp only[mul_zero,add_zero,inv_one,mJ]
 try ring
lemma aT (f:O->O) {T:O} (hT:0<=T): ∫u,fU (iR 0 T) f u=∫u in(0:O)..T,f u:=by
 rw[gm measurableSet_Ico,gk hT,integral_Ico_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
lemma d5 {a w l L s A cc:O} (ha:0<a) (H:a*L=1/8) (c5:a*A=1)
  (cK:0<w) (de:w<=1/2) (G:l<=L) (C:L/4<=l)
  (E:cc<=2*(A*s)) (c7:a<=1/32) (cp:6<=s):(32*L)⁻¹<=a*(1-w)/\a^2*(l+w-1)<=1/4*(a*(1-w))/\a^3*(cc-2*l-w)<=s^2*(a*(1-w))/\1/128*L*(a*(1-w))<=(a*l)^2/\
  (a*l)^2<=1/4*L*(a*(1-w)):=by
 have hL:L=1/(8*a):=by field_simp;linarith
 have c6:0<L:=by rw[hL];positivity
 have c9:0<=l:=by linarith
 refine⟨?_,?_,?_,?_,?_⟩
 ·have D:(32*L)⁻¹=a/4:=by rw[hL];field_simp;ring
  rw[D]
  nlinarith
 ·have h1:a^2*l<=a^2*L:=bN G (sq_nonneg a)
  have h2:a^2*L=a/8:=by
    have:a^2*L=a*(a*L):=by ring
    rw[this,H];ring
  have h3:a^2*(w-1)<=0:=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (by linarith)
  have h4:a/8<=1/4*(a*(1-w)):=by nlinarith
  have h5:a^2*(l+w-1)=a^2*l+a^2*(w-1):=by ring
  linarith
 ·have h1:a^3*(cc-2*l-w)<=a^3*cc:=by
    apply bN _ (by positivity)
    linarith
  have h2:a^3*cc<=a^3*(2*(A*s)):=bN E (by positivity)
  have h3:a^3*(2*(A*s))=2*a^2*s:=by
    have:a^3*(2*(A*s))=2*a^2*s*(a*A):=by ring
    rw[this,c5];ring
  have hb:s^2*(a/2)<=s^2*(a*(1-w)):=by
    apply bN _ (by positivity)
    nlinarith
  have hc:2*a^2*s<=s^2*(a/2):=by
    have e:s^2*(a/2)-2*a^2*s=a*s*(s/2-2*a):=by ring
    have c8:0<=a*s*(s/2-2*a):=by
     apply mul_nonneg (by positivity)
     linarith
    linarith
  linarith
 ·have h1:1/128*L*(a*(1-w))=1/1024*(1-w):=by
    have:1/128*L*(a*(1-w))=1/128*(a*L)*(1-w):=by ring
    rw[this,H];ring
  have h2:(a*(L/4))^2<=(a*l)^2:=by
    apply pow_le_pow_left₀ (by positivity)
    exact bN C ha.le
  have h3:(a*(L/4))^2=1/1024:=by
    have:(a*(L/4))^2=(a*L)^2/16:=by ring
    rw[this,H];norm_num
  rw[h1]
  nlinarith
 ·have h1:1/4*L*(a*(1-w))=1/32*(1-w):=by
    have:1/4*L*(a*(1-w))=1/4*(a*L)*(1-w):=by ring
    rw[this,H];ring
  have h2:(a*l)^2<=(a*L)^2:=by
    apply pow_le_pow_left₀ (by positivity)
    exact bN G ha.le
  rw[H]at h2
  rw[h1]
  nlinarith
theorem main:OMA.aJ.H3:=by
 refine⟨1/128,1/4,by norm_num,by norm_num,?_⟩
 filter_upwards[N 1296] with r hr
 have dK:(1296:O)<=r:=by exact_mod_cast hr
 have c7:(0:O)<r:=by linarith
 set s:O:=(r:O)^(1/4:O)with c9
 set L:O:=V r with dk
 set A:O:=8*L with C
 have H:0<s:=hH c7 _
 have c8:s^4=r:=by
  rw[c9,<-gv,<-hZ c7.le]
  norm_num
 have dy:(r:O)^(1/2:O)=s^2:=by
  rw[c9,<-gv,<-hZ c7.le]
  norm_num
 have dz:6<=s:=by
  by_contra h
  push Not at h
  have h4:s^4<6^4:=by gcongr
  rw[c8]at h4
  norm_num at h4
  linarith
 have c5:L=4*V s:=by
  rw[dk,<-c8,kM]
  norm_num
 have dF:V s<=s-1:=ga H
 have dE:1<V s:=by
  rw[Real.lt_log_iff_exp_lt H]
  have:=jf
  linarith
 have dJ:4<L:=by rw[c5];linarith
 have dG:L<=4*s:=by rw[c5];linarith
 have dH:32<A:=by rw[C];linarith
 have G:0<A:=by linarith
 set cc:O:=1+A*s with E
 have dI:32*6<=A*s:=by nlinarith
 have de:s<=cc:=by rw[E];nlinarith
 have hV2:2<=cc:=by rw[E];linarith
 have dm:cc<=r:=by
  rw[<-c8,E,C]
  have h1:8*L*s<=32*s^2:=by nlinarith
  nlinarith
 have D:0<cc:=by linarith
 have cK:V cc<=L:=e D dm
 have cp:L/4<=V cc:=by
  rw[c5]
  have:=e H de
  linarith
 let g:O->O:=fU (iR 0 s) (fun u=>(1+A*u)⁻¹)
 have e0:(fun u=>g u)=fU (iR 0 s) (fun u=>(1+A*u)⁻¹):=rfl
 have e1:(fun u=>(g u)^2)=fU (iR 0 s) (fun u=>((1+A*u)⁻¹)^2):=by
  funext u
  simp only[g,v]
  split_ifs<;>simp
 have e2:(fun u=>u*(g u)^2)=
    fU (iR 0 s) (fun u=>u*((1+A*u)⁻¹)^2):=by
  funext u
  simp only[g,v]
  split_ifs<;>simp
 have e3:(fun u=>u^2*(g u)^2)=
    fU (iR 0 s) (fun u=>u^2*((1+A*u)⁻¹)^2):=by
  funext u
  simp only[g,v]
  split_ifs<;>simp
 have dD:∫u:O,(g u)^2=A⁻¹*(1-cc⁻¹):=by
  rw[e1,aT _ H.le,dg G H.le]
 have dC:∫u:O,g u=A⁻¹*V cc:=by
  rw[e0,aT _ H.le,df G H.le]
 have ds:∫u:O,u*(g u)^2=A⁻¹^2*(V cc+cc⁻¹-1):=by
  rw[e2,aT _ H.le,dh G H.le]
 have dt:∫u:O,u^2*(g u)^2=A⁻¹^3*(cc-2*V cc-cc⁻¹):=by
  rw[e3,aT _ H.le,di G H.le]
 refine⟨g,?_,?_,?_,?_,?_⟩
 ·
  show Measurable (fU (iR 0 s) (fun u=>(1+A*u)⁻¹))
  exact pa (p5 (by fun_prop)) measurableSet_Ico
 ·intro u
  simp only[g,v,jC]
  split_ifs with h
  · have h1:1<=1+A*u:=by nlinarith[h.1]
    exact⟨by positivity,inv_le_one_of_one_le₀ h1⟩
  · exact⟨le_rfl,zero_le_one⟩
 ·intro a ha b hb hab
  simp only[Set.mem_Ici]at ha hb
  show fU (iR 0 s) (fun u=>(1+A*u)⁻¹) b<=
    fU (iR 0 s) (fun u=>(1+A*u)⁻¹) a
  by_cases c6:b<s
  · have dw:a<s:=lt_of_le_of_lt hab c6
    rw[z (show b∈iR 0 s from⟨hb,c6⟩),z (show a∈iR 0 s from⟨ha,dw⟩)]
    have dx:0<1+A*a:=by have:=mul_nonneg G.le ha;linarith
    have dr:1+A*a<=1+A*b:=by have:=bN hab G.le;linarith
    exact inv_anti₀ dx dr
  · rw[gb (show b∉iR 0 s from fun h=>c6 h.2)]
    exact jb (fun u hu=>by have:=mul_nonneg G.le hu.1;positivity) a
 ·intro u hu
  simp only[g,v,jC]
  split_ifs with h
  · exfalso
    rcases hu with hu | hu<;>linarith[h.1,h.2]
  · rfl
 ·dsimp only
  rw[dD,dC,ds,dt,dy]
  have ha:0<A⁻¹:=inv_pos.mpr G
  have dv:A⁻¹*L=1/8:=by rw[C];field_simp
  have du:A⁻¹*A=1:=inv_mul_cancel₀ G.ne'
  have dA:0<cc⁻¹:=inv_pos.mpr D
  have dB:cc⁻¹<=1/2:=by
    rw[inv_le_comm₀ D (by norm_num)]
    linarith
  have dn:cc<=2*(A*s):=by rw[E];linarith
  have dq:A⁻¹<=1/32:=by
    rw[inv_le_comm₀ G (by norm_num)]
    linarith
  exact d5 ha dv du dA dB cK cp dn dq dz
end bO
theorem dc:OMA.aJ.H3:=bO.main
end
section
noncomputable section
namespace bJ
open Finset Real MeasureTheory
open Filter (Tendsto atTop eventually_ge_atTop)
open scoped BigOperators Classical
open Nat (Coprime totient_mul totient_prime totient_pos totient_one totient_le coprime_prod_left_iff coprime_prod_right_iff coprime_primes mul_div_cancel' div_pos div_dvd_of_dvd div_dvd_div floor_le le_floor mem_divisors mem_primesLE mem_primeFactors cast_prod cast_sub cast_one cast_zero cast_mul sub_le lcm_pos prime_two zero_le mod_lt)
open Fintype (card_coe card_prod mem_piFinset)
open Real (log_two_lt_d9 log_two_gt_d9 volume_Ioo norm_eq_abs)
abbrev Γ {n:ℕ} (h:c0 n):=hJ h
abbrev Δ {a b:ℕ} (h:fA a b):=ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
abbrev Θ:=iF
abbrev Ξ:=fI
abbrev Φ:=c2
abbrev Ψ:=Fin
abbrev ϑ:=w
abbrev ϕ {a b:ℕ} (h:c0 (a*b)):=Nat.squarefree_mul_iff.mp h
abbrev ϱ {n p:ℕ} (h:p∈n.primeFactors):=Nat.prime_of_mem_primeFactors h
abbrev ϖ {n p:ℕ} (h:p∈n.primeFactors):=Nat.dvd_of_mem_primeFactors h
abbrev ϵ {n:ℕ} (h:c0 n):=Nat.prod_primeFactors_of_squarefree h
abbrev ϰ {n:ℕ} (h:n≠0):=gR h
abbrev ς {a b c:ℕ} (h1:a∣b) (h2:a∣c):=o4 h1 h2
abbrev À (n k:ℕ):=iv n k
abbrev Á (n:ℕ):=(fF n:0<=(n:O))
abbrev Â {m n:ℕ} (h:0<n) (d:m∣n):=ix h d
abbrev Ã (a b:ℕ):=kZ a b
abbrev Ä (a b:ℕ):=Nat.gcd_dvd_left a b
abbrev Å (a b:ℕ):=Nat.gcd_dvd_right a b
abbrev Æ:=@np
abbrev Ç (n:ℕ):=nk n
abbrev È:=@Finset.induction_on
abbrev É {ι} {α:ι->Type*} [Fintype ι] [DecidableEq ι] [∀i,DecidableEq (α i)] {t:∀i,fI (α i)} {f:∀i,α i} (h:f∈np t):=Fintype.mem_piFinset.mp h
abbrev Ê {ι} {α:ι->Type*} [Fintype ι] [DecidableEq ι] [∀i,DecidableEq (α i)] {t:∀i,fI (α i)} {f:∀i,α i} (h:∀i,f i∈t i):=Fintype.mem_piFinset.mpr h
abbrev Ë {α} {s:fI α} {p:α->Prop} [DecidablePred p] {a} (h:a∈s.filter p):=mem_filter.mp h
abbrev Ì {α} {s:fI α} {p:α->Prop} [DecidablePred p] {a} (h:a∈s/\p a):=mem_filter.mpr h
abbrev Í {α} [Preorder α] [LocallyFiniteOrder α] {a b x:α} (h:x∈Icc a b):=mem_Icc.mp h
abbrev Î {α} [Preorder α] [LocallyFiniteOrder α] {a b x:α} (h:a<=x/\x<=b):=mem_Icc.mpr h
abbrev Ï {α β} {s:fI α} {t:fI β} {p:α×β} (h:p∈s×ˢt):=mem_product.mp h
abbrev Ð {α β} {s:fI α} {t:fI β} {p:α×β} (h:p.1∈s/\p.2∈t):=mem_product.mpr h
abbrev Ñ {α} [DecidableEq α] {a b:α} {s:fI α} (h:a∈s.erase b):=mem_erase.mp h
abbrev Ò {α} [DecidableEq α] {a b:α} {s:fI α} (h:a≠b/\a∈s):=mem_erase.mpr h
abbrev Ó {α} {s t:fI α} (h:s∈t.powerset):=mem_powerset.mp h
abbrev Ô {α} {s t:fI α} (h:s⊆t):=mem_powerset.mpr h
abbrev Õ {n p:ℕ} (h:p∈w n):=Nat.mem_primesLE.mp h
abbrev Ö {n p:ℕ} (h:p<=n/\p.Prime):=Nat.mem_primesLE.mpr h
abbrev Ø {α} [DecidableEq α] {a b:α} {s:fI α} (h:a∈s):=mem_insert_of_mem (b:=b) h
abbrev Ù {α} [DecidableEq α] (a:α) (s:fI α):=mem_insert_self a s
abbrev Ú {α} {s t:fI α} {f:α->O} (h:s⊆t) (g:∀x∈t,x∉s->0<=f x):=l h g
abbrev Û {a b c:O} (h:a<=b) (hc:0<=c):=Y h hc
abbrev Ü {a b c:O} (h:a<=b) (hc:0<=c):=bN h hc
abbrev Ý {a b c:O} (h:a<=b) (hc:0<=c):=j h hc
abbrev Þ {a b c:O} (ha:0<=a) (hc:0<c) (h:c<=b):=div_le_div_of_nonneg_left ha hc h
abbrev ß {α} [Fintype α] (x:α):=gw x
abbrev à {α} {s:fI α} (f:α->ℕ) {a:α} (h:a∈s):=Finset.dvd_prod_of_mem f h
abbrev á {α β} [AddCommMonoid β] {s t:fI α} {f g:α->β} (h:s=t) (e:∀x∈t,f x=g x):=U h e
abbrev â {α β} [CommMonoid β] {s t:fI α} {f g:α->β} (h:s=t) (e:∀x∈t,f x=g x):=Finset.prod_congr h e
abbrev ã {a b:O} (ha:0<=a) (hb:0<=b):=div_nonneg ha hb
abbrev ä {a b:O} (ha:0<=a) (hb:0<=b):=mul_nonneg ha hb
abbrev å {α} {s:fI α} {f:α->O} (h:∀x∈s,0<=f x):=m h
abbrev æ {α} {s:fI α} {f:α->O} (h:∀x∈s,0<=f x):=Finset.prod_nonneg h
abbrev ç {α} {s:fI α} {f g:α->O} (h:∀x∈s,f x<=g x):=fC h
abbrev è {α} {s:fI α} {f g:α->O} (h0:∀x∈s,0<=f x) (h1:∀x∈s,f x<=g x):=Finset.prod_le_prod h0 h1
abbrev é {a b c d:O} (h1:a<=b) (h2:c<=d) (hc:0<=c) (hb:0<=b):=mul_le_mul h1 h2 hc hb
abbrev ê {a b:O} (ha:0<=a) (h:a<=b) (n:ℕ):=pow_le_pow_left₀ ha h n
abbrev ë {n m:ℕ} (h:n∣m):=ib h
abbrev ì {α} (f:α->O) (s:fI α):=ia f s
abbrev í (a:O):=sq_nonneg a
abbrev î {a:O} (ha:0<=a) (n:ℕ):=pow_nonneg ha n
abbrev ï (a:O):=abs_nonneg a
abbrev ð {a b:O} (h:a<=b):=exp_le_exp.mpr h
abbrev ñ {a b:O} (ha:0<a) (h:a<=b):=e ha h
abbrev ò {a:O} (ha:1<=a):=b ha
abbrev ó (x:O):=mX x
abbrev ô {a b c d:O} (hb:0<b) (hd:0<d):=div_le_div_iff₀ (a:=a) (c:=c) hb hd
abbrev õ {a b c:O} (hc:0<c):=le_div_iff₀ (a:=a) (b:=b) hc
abbrev ö {a b c:O} (hc:0<c):=div_le_iff₀ (a:=a) (b:=b) hc
abbrev ø {a b:O} (hb:0<b):=div_le_one (a:=a) hb
abbrev ù {α} (f g:α->ℕ) {s:fI α} (h:∀a∈s,f a∣g a):=Finset.prod_dvd_prod_of_dvd f g h
abbrev ú {α} (s t:fI α) (f:α->ℕ) (h:s⊆t):=Finset.prod_dvd_prod_of_subset s t f h
abbrev û {α} {t:fI α} {s:α->ℕ} {x:ℕ} (h:∀i∈t,Coprime (s i) x):=Nat.coprime_prod_left_iff.mpr h
abbrev ü {α} {t:fI α} {s:α->ℕ} {x:ℕ} (h:∀i∈t,Coprime x (s i)):=Nat.coprime_prod_right_iff.mpr h
abbrev ý {α} (s:fI α) (p:α->Prop) [DecidablePred p] (f:α->O):=fY s p f
abbrev þ:=(zero_le_one:0<=(1:O))
abbrev ÿ {a:O} (h:0<=a):=abs_of_nonneg h
abbrev Ā (a b:O):=abs_add_le a b
abbrev ā (x:O):=i1 x
abbrev Ă {a b:ℕ} (h:a∣b):=Nat.div_dvd_of_dvd h
abbrev ă {n:ℕ} (h:0<n):=Nat.totient_pos.mpr h
abbrev Ą (a b:ℕ):=dvd_mul_left a b
abbrev ą (a b:ℕ):=dvd_mul_right a b
abbrev Ć {α β} (f:α->β) {a b:α} (h:a=b):=congrArg f h
abbrev ć:=DecidableEq
abbrev Ĉ:=@AntitoneOn
abbrev ĉ:=@oF
abbrev Ċ:=@Set.Icc
abbrev ċ:=@Set.Ioo
abbrev Č:=@oJ
abbrev č:=@MeasureTheory.Integrable.of_bound
abbrev Ď:=jy
abbrev ď {a:O} (h:0<=a):=gL h
abbrev Đ (m:ℕ) {n:ℕ} (h:0<n):=Nat.mul_div_cancel_left m h
abbrev đ:=@fO
abbrev Ē:=@fR
abbrev ē:=@kH
abbrev Ĕ:=@gj
abbrev ĕ:=@fN
abbrev Ė:=@na
abbrev ė:=@iP
abbrev Ę:=@gz
abbrev ę:=@km
abbrev Ě:=@kz
abbrev ě:=@nq
abbrev Ĝ:=@nsmul_eq_mul
abbrev ĝ:=@one_mul
abbrev Ğ:=@mul_one
abbrev ğ:=@mul_zero
abbrev Ġ:=@zero_add
abbrev ġ:=@lH
abbrev Ģ:=@ll
abbrev ģ:=@mI
abbrev Ĥ:=@mq
abbrev ĥ:=@fL
abbrev Ħ:=@abs_mul
abbrev ħ:=@abs_div
abbrev Ĩ:=@mul_assoc
abbrev ĩ:=@mul_comm
abbrev Ī:=@Finset.prod_inv_distrib
abbrev ī:=@Finset.prod_mul_distrib
abbrev Ĭ:=@lV
abbrev ĭ:=@Finset.prod_pow
abbrev Į:=@one_div
abbrev į:=@pow_zero
abbrev İ:=@ni
abbrev ı:=@jP
abbrev Ĳ:=@jK
abbrev ĳ:=@lE
abbrev Ĵ:=@sub_add_sub_cancel
abbrev ĵ:=@true_and
abbrev Ķ:=@smul_eq_mul
abbrev ķ:=@gv
abbrev ĸ:=@div_mul_eq_mul_div
abbrev Ĺ:=@Nat.squarefree_iff_prime_squarefree
abbrev ĺ:=@Nat.squarefree_mul_iff
lemma Ų (m:ℕ):Icc 1 (m+1)=insert (m+1) (Icc 1 m):=by ext k;simp;omega
lemma ŷ (N:ℕ):∏p∈ϑ N,(p:O)<=4^N:=by
 have h:∏p∈ϑ N,p=primorial N:=by
  rw[primorial];exact â (by ext p;simp[ll]) λ_ _=>rfl
 simpa using(show((∏p∈ϑ N,p:ℕ):O)<=((4^N:ℕ):O) by exact_mod_cast h.symm▸_root_.primorial_le_four_pow N)
lemma ŉ {s:Ξ ℕ} (h:∀p∈s,p.Prime):(∏p∈s,p).primeFactors=s/\(∏p∈s,p).totient=∏p∈s,(p-1)/\c0 (∏p∈s,p):=by
 induction s using È with
 | empty=>simp
 | @insert p t hpt ih=>
  have d:=h p (Ù _ _);have f:=λq b=>h q (Ø b)
  obtain⟨j,c,g⟩:=ih f
  have a:Coprime p (∏q∈t,q):=ü λq b=>(ik d (f q b)).mpr λe=>hpt (e▸b)
  refine⟨?_,?_,?_⟩
  · rw[prod_insert hpt,iK d.ne_zero (fM λq b=>(f q b).pos).ne',d.primeFactors,j,insert_eq]
  · rw[prod_insert hpt,gf a,gW d,c,prod_insert hpt]
  · rw[prod_insert hpt,ĺ];exact⟨a,d.squarefree,g⟩
lemma Ἁ (N:ℕ):log (N+1:O)<=∑n∈Icc 1 N,(1:O)/n:=by
 induction N with
 | zero=>simp
 | succ m ih=>
  rw[Ų,gn (by simp)]
  have a:(0:O)<(m:O)+1:=by positivity
  have b:=ga (div_pos (by positivity:(0:O)<(m:O)+2) a)
  rw[kO (by positivity) a.ne']at b
  have:((m:O)+2)/((m:O)+1)-1=1/((m:O)+1):=by field_simp;ring
  rw[show((m+1:ℕ):O)+1=(m:O)+2 by push_cast;ring];push_cast;linarith
lemma ŭ (m:ℕ) (a:1<=m):(1:O)/((m:O)+1)<=log ((m:O)+1)-log (m:O):=by
 have b:(0:O)< m:=by positivity
 have c:=ga (div_pos b (by positivity:(0:O)<(m:O)+1))
 rw[kO b.ne' (by positivity)]at c
 have:(m:O)/((m:O)+1)-1=-(1/((m:O)+1)):=by field_simp;ring
 linarith
lemma ų (M N:ℕ) (a:M<=N): ∑n∈Ioc M N,(1:O)/n<=if M=0 then log ((max N 1:ℕ):O)+1 else log ((N:O)/M):=by
 induction N with
 | zero=>
  obtain rfl:M=0:=by omega
  simp
 | succ m ih=>
  rcases eq_or_lt_of_le a with rfl | H
  · rw[Ioc_self,sum_empty,if_neg (nr m),div_self (by positivity),log_one]
  · rw[show Ioc M (m+1)=insert (m+1) (Ioc M m) by ext k;simp;omega,gn (by simp)]
    have b:=ih (by omega);split_ifs at b⊢with h0
    ·subst h0;rcases i4 m with rfl | c; · simp
     rw[max_eq_left c]at b;rw[max_eq_left (by omega:1<=m+1)]
     have:=ŭ m c;push_cast at b this⊢;linarith
    ·have c:1<=m:=by omega
     have d:(0:O)<M:=by exact_mod_cast(by omega:0<M)
     have:=ŭ m c
     rw[kO (by positivity) d.ne']at b⊢;push_cast at b this⊢;linarith
lemma ţ (B:ℕ):(∑p∈ϑ B,log (p:O)/p<=3*(L 2 B+1:O))/\(∑p∈ϑ B,(1:O)/p<=4*log (log ((B+3:ℕ):O))+10):=by
 have n:log (4:O)=2*log 2:=by rw[show(4:O)=2^2 by norm_num,log_pow];norm_num
 have g:∀k:ℕ,∑p∈ϑ (2^(k+1))\ϑ (2^k),log (p:O)/p<=2*log 4:=λk=>by
  have u:∑p∈ϑ (2^(k+1))\ϑ (2^k),log (p:O)/p<=(∑p∈ϑ (2^(k+1)),log (p:O))/(2^k:O):=by
    rw[sum_div]
    refine(ç λp a=> ?_).trans (Ú sdiff_subset λ_ _ _=>by positivity)
    simp only[mem_sdiff,Ģ,not_and]at a
    exact Þ (ò (by exact_mod_cast a.1.2.one_le)) (by positivity) (by exact_mod_cast(not_le.mp λh=>a.2 h a.1.2).le)
  have w:∑p∈ϑ (2^(k+1)),log (p:O)<=log 4*(2^(k+1):O):=by
    have v:=nG (x:=((2^(k+1):ℕ):O)) (by positivity)
    rw[l7]at v;simpa using v
  refine u.trans ((Ý w (by positivity)).trans ?_);rw[pow_succ];field_simp;linarith
 have d:∀k:ℕ,1<=k->∑p∈ϑ (2^(k+1))\ϑ (2^k),(1:O)/p<=4/k:=λk γ=>by
  have b:0<log 2:=log_pos (by norm_num);have t:(0:O)<k:=by positivity
  have u:∑p∈ϑ (2^(k+1))\ϑ (2^k),(1:O)/p<=
     (∑p∈ϑ (2^(k+1))\ϑ (2^k),log (p:O)/p)/(k*log 2):=by
    rw[sum_div];refine ç λp a=> ?_;simp only[mem_sdiff,Ģ,not_and]at a
    have y:(k:O)*log 2<=log (p:O):=by rw[<-log_pow];exact ñ (by positivity) (by exact_mod_cast(not_le.mp λh=>a.2 h a.1.2).le)
    have q:(0:O)<p:=by exact_mod_cast a.1.2.pos
    rw[div_div,õ (mul_pos q (mul_pos t b))];have:(1:O)/p*(p*(k*log 2))=k*log 2:=by field_simp[q.ne']
    linarith
  refine u.trans ((Ý (g k) (mul_pos t b).le).trans ?_);rw[n];field_simp[b.ne'];linarith
 set K:=L 2 B
 have e:ϑ B⊆ϑ (2^(K+1)):=λp a=>
  Ö ⟨(Õ a).1.trans (ko (by norm_num) B).le,(Õ a).2⟩
 have c:∀f:ℕ->O,∑p∈ϑ (2^(K+1)),f p=f 2+∑k∈Icc 1 K,∑p∈ϑ (2^(k+1))\ϑ (2^k),f p:=λf=>by
  have s:ϑ 2={2}:=by ext p;simp only[Ģ,mem_singleton];exact⟨λ ⟨u,v⟩=>le_antisymm u v.two_le,λh=>by subst h;exact⟨le_rfl,oI⟩⟩
  induction K with
  | zero=>simp[s]
  | succ m ih=>
    rw[Ų,gn (by simp)]
    have δ:ϑ (2^(m+1))⊆ϑ (2^(m+2)):=λp a=>
     Ö ⟨(Õ a).1.trans (jB (by norm_num) (by omega)),(Õ a).2⟩
    linarith[ih,sum_sdiff δ (f:=f)]
 constructor
 ·refine(Ú e λ_ _ _=>by positivity).trans ((c _).trans_le ?_)
  have ζ:2*log (4:O)<=3:=by linarith[Ď]
  refine(add_le_add (by linarith[Ď]:log (2:O)/2<=3) (ç λk _=>(g k).trans ζ)).trans_eq ?_
  simp;ring
 ·have ε:(3:O)<=((B+3:ℕ):O):=by exact_mod_cast(by omega:3<=B+3)
  have α:1<=log ((B+3:ℕ):O):=by rw[ke (by linarith)];linarith[jf]
  have o:(K:O)<=2*log ((B+3:ℕ):O):=by
    rcases eq_or_ne B 0 with rfl | hB; · simp only[K,Nat.log_zero_right,ę];linarith
    have:(K:O)*log 2<=log ((B+3:ℕ):O):=by rw[<-log_pow];exact ñ (by positivity) (by exact_mod_cast(iV 2 hB).trans (by omega:B<=B+3))
    nlinarith[ks]
  have β:∑k∈Icc 1 K,(1:O)/k<=log ((max K 1:ℕ):O)+1:=by
    simpa[show Icc 1 K=Ioc 0 K by ext j;simp;omega]using ų 0 K (zero_le K)
  have z:log ((max K 1:ℕ):O)<=log (log ((B+3:ℕ):O))+1:=by
    have r:((max K 1:ℕ):O)<=2*log ((B+3:ℕ):O):=by rw[Nat.cast_max,Ę,max_le_iff];exact⟨o,by linarith⟩
    linarith[ñ (by exact_mod_cast(by omega:0< max K 1)) r,log_mul (by norm_num:(2:O)≠0) (by linarith:log ((B+3:ℕ):O)≠0),Ď]
  refine(Ú e λ_ _ _=>by positivity).trans ((c _).trans_le ?_)
  have l:∑k∈Icc 1 K,(4:O)/k=4*∑k∈Icc 1 K,(1:O)/k:=by rw[Ē];exact á rfl λ_ _=>by ring
  refine(add_le_add le_rfl (ç λk γ=>d k (Í γ).1)).trans ?_
  rw[l];simp only[jZ];linarith
def ŏ (P:Ξ ℕ) (N:ℕ):O:=∑m∈(Icc 1 N).filter (λm=>∀p∈P,¬p∣m),(1:O)/m
lemma ἢ (P:Ξ ℕ) {M N:ℕ} (h:M<=N):ŏ P M<=ŏ P N:=Ú (λm hm=>by simp only[đ,ġ]at hm⊢;exact⟨⟨hm.1.1,hm.1.2.trans h⟩,hm.2⟩) λ_ _ _=>by positivity
lemma Ἔ {P:Ξ ℕ} {p:ℕ} (a:p.Prime) (b:p∉P) (c:∀q∈P,q.Prime) (N:ℕ):ŏ (insert p P) N=ŏ P N-(1/(p:O))*ŏ P (N/p):=by
 have g:=ý ((Icc 1 N).filter (λm=>∀q∈P,¬q∣m)) (λm=>p∣m) (f:=λm:ℕ=>(1:O)/m)
 have n:∑m∈((Icc 1 N).filter (λm=>∀q∈P,¬q∣m)).filter (λm=>¬p∣m),(1:O)/m=ŏ (insert p P) N:=
  á (by ext m;simp only[đ,mem_insert];exact⟨λ ⟨⟨hI,j⟩,n⟩=>⟨hI,λq d=>by rcases d with rfl | d;exact n;exact j q d⟩,λ ⟨hI,j⟩=>⟨⟨hI,λq d=>j q (iE d)⟩,j p (gE rfl)⟩⟩) λ_ _=>rfl
 have j:∑m∈((Icc 1 N).filter (λm=>∀q∈P,¬q∣m)).filter (λm=>p∣m),(1:O)/m=(1/(p:O))*ŏ P (N/p):=by
  rw[ŏ,Ē]
  refine lX (· /p) (p* ·) ?_ ?_ (λm e=>ë (Ë e).2) (λk _=>Đ k a.pos) λm e=>by
    rw[show(m:O)=(p:O)*((m/p:ℕ):O) by exact_mod_cast(ë (Ë e).2).symm];ring
  · intro m e;simp only[đ,ġ]at e⊢
    exact⟨⟨div_pos (Â (by omega) e.2) a.pos,lL e.1.1.2⟩,λq d h=>e.1.2 q d (h.trans (Ă e.2))⟩
  · intro k l;simp only[đ,ġ]at l⊢
    refine⟨⟨⟨gN a.pos l.1.1,(gg p l.1.2).trans (Nat.mul_div_le N p)⟩,λq d h=> ?_⟩,ą p k⟩
    rcases(c q d).dvd_mul.mp h with G | H
    ·exact b (((a.eq_one_or_self_of_dvd q G).resolve_left (c q d).ne_one)▸d)
    ·exact l.2 q d H
 rw[j,n]at g;change _=ŏ P N at g;linarith
lemma Ŵ (P:Ξ ℕ) (a:∀q∈P,q.Prime) (N:ℕ):(∏p∈P,(1-1/(p:O)))*log (N+1:O)<=ŏ P N/\ŏ P N<=(∏p∈P,(1-1/(p:O)))*(log ((max N 1:ℕ):O)+1)+2*∑p∈P,log (p:O)/((p:O)-1):=by
 induction P using È generalizing N with
 | empty=>
  simp only[prod_empty,ĝ,sum_empty,ğ,add_zero,ŏ,notMem_empty,pE,implies_true,filter_true]
  exact⟨Ἁ N,by simpa[show Icc 1 N=Ioc 0 N by ext j;simp;omega]using ų 0 N (zero_le N)⟩
 | @insert p s hp ih=>
  have b:=a p (Ù _ _);have r:=λq t=>a q (Ø t)
  rw[Ἔ b hp r N,prod_insert hp,gn hp]
  have w:(2:O)<=p:=by exact_mod_cast b.two_le
  have l:(0:O)<=1-1/(p:O):=by linarith[show(1:O)/p<=1 by rw[ø (by linarith)];linarith]
  have k:=ih r N
  constructor
  · have:=Ü k.1 l
    have:=Ü (ἢ s (À N p)) (by positivity:(0:O)<=1/p)
    nlinarith
  · have d:ŏ s N-ŏ s (N/p)<=log (p:O)+1:=by
     have g:ŏ s N-ŏ s (N/p)<=∑m∈Ioc (N/p) N,(1:O)/m:=by
       dsimp only[ŏ]
       have o:(Icc 1 (N/p)).filter (λm=>∀q∈s,¬q∣m)⊆(Icc 1 N).filter (λm=>∀q∈s,¬q∣m):=λm c=>by
         simp only[đ,ġ]at c⊢;exact⟨⟨c.1.1,c.1.2.trans (À N p)⟩,c.2⟩
       rw[<-sum_sdiff o]
       have y:((Icc 1 N).filter (λm=>∀q∈s,¬q∣m))\((Icc 1 (N/p)).filter (λm=>∀q∈s,¬q∣m))⊆Ioc (N/p) N:=λm c=>by
         simp only[mem_sdiff,đ,ġ,mem_Ioc]at c⊢
         exact⟨by by_contra h;exact c.2 ⟨⟨c.1.1.1,by omega⟩,c.1.2⟩,c.1.1.2⟩
       linarith[Ú y (f:=λm:ℕ=>(1:O)/m) λ_ _ _=>by positivity]
     refine g.trans ((ų (N/p) N (À N p)).trans ?_)
     split_ifs with h0
     · have v:N<p:=by by_contra H;exact(div_pos (not_lt.mp H) b.pos).ne' h0
       linarith[ñ (by exact_mod_cast(by omega:0< max N 1)) (by exact_mod_cast max_le v.le b.one_le:((max N 1:ℕ):O)<=p)]
     · have x:1<=N/p:=ϰ h0
       have u:(0:O)<N:=by exact_mod_cast(fP x (À N p))
       have h:(N:O)/((N/p:ℕ):O)<=2*p:=by
         rw[ö (by positivity)];have:=lf N p;have:=mod_lt N b.pos
         exact_mod_cast(by nlinarith:N<=2*p*(N/p))
       linarith[ñ (by positivity) h,log_mul (by norm_num:(2:O)≠0) (by linarith:(p:O)≠0),Ď]
    have n:(1/(p:O))*(log (p:O)+1)<=2*(log (p:O)/((p:O)-1)):=by
     rw[mul_div_assoc',one_div_mul_eq_div,ô (by linarith) (by linarith)]
     rcases eq_or_lt_of_le b.two_le with rfl | G
     · norm_num;linarith[ks]
     · have:(3:O)<=p:=by exact_mod_cast G
       have:(1:O)<=log (p:O):=by rw[ke (by linarith)];linarith[jf]
       nlinarith
    have e:0<=∑q∈s,log (q:O)/((q:O)-1):=
     å λq t=>by
       have:(2:O)<=q:=by exact_mod_cast(r q t).two_le
       exact ã (ò (by linarith)) (by linarith)
    have:=Ü k.2 l
    have:=Ü d (by positivity:(0:O)<=1/p)
    have:(0:O)<=1/p:=by positivity
    nlinarith
abbrev ŀ (K N:ℕ):=(Icc 1 N).filter (λn=>c0 n/\n.Coprime K)
def Ş (K N:ℕ):O:=∑n∈ŀ K N,(1:O)/n.totient
lemma Ō (n:ℕ) (a:n≠0):(n.totient:O)/n=∏p∈n.primeFactors,(1-1/(p:O)):=by
 have h:=Ć ((↑):ℚ->O) (hO n);push_cast at h
 have b:(n.totient:O)=(n:O)*∏p∈n.primeFactors,(1-1/(p:O)):=by simpa[one_sub_div,Rat.cast_prod]using h
 rw[b,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr a)]
lemma ś {n:ℕ} (a:c0 n):(1:O)/n.totient=(1/(n:O))*∑d∈n.divisors,(1:O)/d.totient:=by
 have c:n≠0:=a.ne_zero
 have o:(n:O)/n.totient=∏p∈n.primeFactors,(1+1/((p:O)-1)):=by
  rw[<-inv_div,Ō n c,<-Ī]
  refine â rfl λp b=>by
    have:(2:O)<=p:=by exact_mod_cast(ϱ b).two_le
    field_simp[show(p:O)≠0 by linarith,show(p:O)-1≠0 by linarith];ring
 have m:∏p∈n.primeFactors,(1+1/((p:O)-1))=∑d∈n.divisors,(1:O)/d.totient:=by
  rw[ĳ]
  refine lP (λs=>∏p∈s,p) ?_ ?_ ?_ λs j=> ?_
  · intro s j;exact mem_divisors.mpr ⟨(ϵ a)▸ú _ _ id (Ó j),c⟩
  · intro s₁ h s₂ g k
    rw[<-(ŉ λp b=>ϱ (Ó h b)).1,
     <-(ŉ λp b=>ϱ (Ó g b)).1];exact Ć iS k
  · intro d l;obtain⟨f,_⟩:=mem_divisors.mp (mem_coe.mp l)
    exact⟨d.primeFactors,mem_coe.mpr (Ô (iz f c)),ϵ (a.squarefree_of_dvd f)⟩
  · have e:∀p∈s,p.Prime:=λ_ b=>ϱ (Ó j b)
    rw[(ŉ e).2.1,Ė,Į,<-Ī]
    exact â rfl λp b=>by rw[gl (e p b).one_le,Ę,Į]
 rw[<-m,<-o];field_simp[Nat.cast_ne_zero.mpr c]
lemma ŵ (K a N:ℕ) (e:1<=K) (c:2<=a)
  (b:∀p:ℕ,p.Prime->p<=a->p∣K):
  ŏ K.primeFactors N<=Ş K N/\Ş K N<=(1+2/(a:O))*ŏ K.primeFactors N:=by
 have ζ:∀m:ℕ,(∀p∈K.primeFactors,¬p∣m)↔m.Coprime K:=λm=>by
  rw[nt,iL]
  exact⟨λh=>by_contra λh0=>by obtain⟨p,g,z⟩:=gC h0;exact h p (mem_primeFactors.mpr ⟨g,z.trans (Ä K m),by omega⟩) (z.trans (Å K m)),
    λh p g υ=>(ϱ g).not_dvd_one (h▸ς (ϖ g) υ)⟩
 set S:=ŀ K N;set cg:=(Icc 1 N).filter (λm=>m.Coprime K)
 have l:ŏ K.primeFactors N=∑m∈cg,(1:O)/m:=by dsimp only[ŏ,cg];congr 1;ext m;simp only[đ,ζ]
 constructor
 ·rw[l,Ş]
  let u:ℕ->ℕ:=λm=>∏p∈m.primeFactors,p
  have γ:∀m∈cg,u m∈S:=λm ν=>by
    simp only[cg,S,đ,ġ]at ν⊢;have y:=gx m
    have v:∀p∈m.primeFactors,p.Prime:=λ_ g=>ϱ g
    exact⟨⟨fM λp g=>(v p g).pos,(Â (by omega) y).trans ν.1.2⟩,(ŉ v).2.2,ν.2.coprime_dvd_left y⟩
  rw[<-kt γ];refine ç λn o=> ?_
  have ψ:n≠0:=(Ë o).2.1.ne_zero
  have ι:∀(P:Ξ ℕ),(∀p∈P,p.Prime)->∀M:ℕ,∑q∈(Icc 1 M).filter (λq=>q.primeFactors⊆P),(1:O)/q<=∏p∈P,(1-1/(p:O))⁻¹:=by
    intro P;induction P using È with
    | empty=>
     intro _ M;simp only[prod_empty]
     have θ:(Icc 1 M).filter (λq=>q.primeFactors⊆ ∅)⊆{1}:=λq σ=>by
       simp only[đ,ġ,subset_empty,mem_singleton]at σ⊢;by_contra bM
       obtain⟨p,g,z⟩:=gC bM
       exact notMem_empty p (σ.2▸mem_primeFactors.mpr ⟨g,z,by omega⟩)
     exact(Ú θ λ_ _ _=>by positivity).trans (by simp)
    | @insert p s hps ih=>
     intro v M;have w:=v p (Ù _ _);have Z:=λq σ=>v q (Ø σ)
     let f:ℕ×ℕ->ℕ:=λx=>p^x.1*x.2
     have T:(Icc 1 M).filter (λq=>q.primeFactors⊆insert p s)⊆((range (M+1))×ˢ (Icc 1 M).filter (λr=>r.primeFactors⊆s)).image f:=λq σ=>by
       simp only[đ,ġ]at σ;set k:=q.factorization p;set r:=q/p^k
       have φ:p^k∣q:=Nat.ordProj_dvd q p;have B:p^k*r=q:=ë φ
       have h9:k<M+1:=by have:=Nat.lt_two_pow_self (n:=k);have:=Nat.pow_le_pow_left w.two_le k;have:=Â (by omega) φ;omega
       have L:r.primeFactors⊆s:=λt W=>by
         rcases mem_insert.mp (σ.2 (iz (Ă φ) (by omega) W))with rfl | G
         · exfalso
           have as:t^(k+1)∣q:=by rw[pow_succ,<-B];exact mul_dvd_mul_left _ (ϖ W)
           have:=(w.pow_dvd_iff_le_factorization (by omega)).mp as;omega
         · exact G
       exact mem_image.mpr ⟨(k,r),Ð ⟨mem_range.mpr h9,Ì ⟨Î ⟨div_pos (Â (by omega) φ) (pow_pos w.pos _),(À q _).trans σ.1.2⟩,L⟩⟩,B⟩
     have k1:(2:O)<=p:=by exact_mod_cast w.two_le
     have ci:0<1-1/(p:O):=by linarith[show(1:O)/p<=1/2 by rw[ô (by linarith) (by norm_num)];linarith]
     have ce:∑k∈range (M+1),((1:O)/p)^k<=(1-1/(p:O))⁻¹:=by
       rw[geom_sum_eq (by linarith:(1:O)/p≠1),div_eq_mul_inv,show((1:O)/p)^(M+1)-1=-(1-((1:O)/p)^(M+1)) by ring,show(1:O)/p-1=-(1-1/(p:O)) by ring,inv_neg,neg_mul_neg]
       exact mul_le_of_le_one_left (inv_nonneg.mpr ci.le) (by linarith[î (by positivity:(0:O)<=1/p) (M+1)])
     have ε:∑x∈(range (M+1))×ˢ (Icc 1 M).filter (λr=>r.primeFactors⊆s),(1:O)/f x=
         (∑k∈range (M+1),((1:O)/p)^k)*∑r∈(Icc 1 M).filter (λr=>r.primeFactors⊆s),(1:O)/r:=by
       rw[je,ē];exact á rfl λk _=>by rw[Ē];exact á rfl λr _=>by dsimp only[f];push_cast;rw[one_div_pow];ring
     refine(Ú T λ_ _ _=>by positivity).trans ((sum_image_le_of_nonneg λ_ _=>by positivity).trans ?_)
     rw[ε,prod_insert hps];exact é ce (ih Z M) (å λ_ _=>by positivity) (inv_nonneg.mpr ci.le)
  have Q:(cg.filter (λm=>u m=n)).image (· /n)⊆(Icc 1 N).filter (λq=>q.primeFactors⊆n.primeFactors):=λq σ=>by
    obtain⟨m,ν,rfl⟩:=mem_image.mp σ;obtain⟨h7,A⟩:=Ë ν
    have h6:=Í (Ë h7).1;have χ:n∣m:=A▸gx m
    refine Ì ⟨Î ⟨div_pos (Â (by omega) χ) (ϰ ψ),(À m n).trans h6.2⟩,λp g=> ?_⟩
    have υ:=iz (Ă χ) (by omega) g
    exact mem_primeFactors.mpr ⟨ϱ υ,A▸à _ υ,ψ⟩
  have ξ:ĉ (· /n) (cg.filter (λm=>u m=n):Set ℕ):=λcc h5 U h4 ω=>by
    have bM:n∣cc:=(Ë h5).2▸(gx cc:u cc∣cc)
    have h2:n∣U:=(Ë h4).2▸(gx U:u U∣U)
    dsimp only at ω;rw[<-ë bM,<-ë h2,ω]
  have R:∑m∈cg.filter (λm=>u m=n),(1:O)/m=(1/(n:O))*∑q∈(cg.filter (λm=>u m=n)).image (· /n),(1:O)/q:=by
    rw[gq ξ,Ē];refine á rfl λm ν=> ?_
    have χ:n∣m:=(Ë ν).2▸(gx m:u m∣m)
    rw[show(m:O)=(n:O)*((m/n:ℕ):O) by exact_mod_cast(ë χ).symm];ring
  rw[R]
  refine(Ü ((Ú Q λ_ _ _=>by positivity).trans (ι n.primeFactors (λ_ g=>ϱ g) N)) (by positivity)).trans_eq ?_
  rw[Ī,<-Ō n ψ];field_simp[Nat.cast_ne_zero.mpr ψ]
 ·rw[l,Ş]
  have bN:S⊆cg:=λn o=>Ì ⟨(Ë o).1,(Ë o).2.2⟩
  have τ:∑n∈S,(1:O)/n.totient=∑d∈S,(1/((d:O)*d.totient))*∑m∈S.filter (λm=>d*m∈S),(1:O)/m:=by
    have bM:∑n∈S,(1:O)/n.totient=∑n∈S,∑d∈S,if d∣n then(1:O)/((n:O)*d.totient)else 0:=by
     refine á rfl λn o=> ?_;rw[ś (Ë o).2.1,Ē,<-Ĕ]
     refine á ?_ λ_ _=>by ring
     ext d;simp only[đ,mP]
     refine⟨λ ⟨α,_⟩=>⟨?_,α⟩,λ ⟨_,α⟩=>⟨α,(Ë o).2.1.ne_zero⟩⟩
     simp only[S,đ,ġ]at o⊢
     exact⟨⟨ly α (by omega),(Â (by omega) α).trans o.1.2⟩,o.2.1.squarefree_of_dvd α,o.2.2.coprime_dvd_left α⟩
    rw[bM,Ĳ];refine á rfl λd α=> ?_;rw[<-Ĕ,Ē]
    refine lX (· /d) (d* ·) ?_ (λm ν=>Ì ⟨(Ë ν).2,ą d m⟩)
     (λn o=>ë (Ë o).2) (λm _=>Đ m (Í (Ë α).1).1) λn o=>by
       rw[show(n:O)=(d:O)*((n/d:ℕ):O) by exact_mod_cast(ë (Ë o).2).symm];ring
    intro n o;obtain⟨κ,co⟩:=Ë o
    have h3:n/d∈S:=by
     simp only[S,đ,ġ]at κ α⊢;have y:=Ă co
     exact⟨⟨div_pos (Â (by omega) co) (by omega),(À n d).trans κ.1.2⟩,κ.2.1.squarefree_of_dvd y,κ.2.2.coprime_dvd_left y⟩
    exact Ì ⟨h3,(ë co).symm▸κ⟩
  have η:∑d∈S,(1:O)/((d:O)*d.totient)<=1+2/(a:O):=by
    set P:=(ϑ N).filter (λp=>a<p)
    have β:∀p∈P,p.Prime:=λp g=>(Õ (Ë g).1).2
    have δ:∑d∈S,(1:O)/((d:O)*d.totient)<=∏p∈P,(1+1/((p:O)*((p:O)-1))):=by
     rw[ĳ]
     have θ:S⊆P.powerset.image (λs=>∏p∈s,p):=λd α=>by
       simp only[S,đ,ġ]at α
       refine mem_image.mpr ⟨d.primeFactors,Ô λp g=> ?_,ϵ α.2.1⟩
       have w:=ϱ g;have z:=ϖ g
       refine Ì ⟨Ö ⟨(Â (by omega) z).trans α.1.2,w⟩,by_contra λh8=>
         w.not_dvd_one (α.2.2.gcd_eq_one▸ς z (b p w (not_lt.mp h8)))⟩
     have ξ:ĉ (λs=>∏p∈s,p) (P.powerset:Set (Ξ ℕ)):=λs₁ Y s₂ X ω=>by
       rw[<-(ŉ λp g=>β p (Ó Y g)).1,<-(ŉ λp g=>β p (Ó X g)).1];exact Ć iS ω
     refine(Ú θ λ_ _ _=>by positivity).trans ?_;rw[gq ξ]
     refine ç λs Z=>le_of_eq ?_;have v:=λp g=>β p (Ó Z g)
     rw[(ŉ v).2.1,Ė,Ė,<-ī,Į,<-Ī]
     exact â rfl λp g=>by rw[gl (v p g).one_le,Ę,Į]
    have J:∑m∈Ioc a N,(1:O)/((m:O)*((m:O)-1))<=1/(a:O):=by
     have k0:∀n,a<=n->∑m∈Ioc a n,(1:O)/((m:O)*((m:O)-1))=1/(a:O)-1/(n:O):=λn o=>by
       induction n with
       | zero=>omega
       | succ j ihj=>
         rcases eq_or_lt_of_le o with rfl | E; · simp
         rw[show Ioc a (j+1)=insert (j+1) (Ioc a j) by ext m;simp;omega,gn (by simp),ihj (by omega)]
         have hj:(0:O)<j:=by exact_mod_cast(by omega:0<j)
         push_cast;field_simp[hj.ne',show(j:O)+1≠0 by linarith];ring
     rcases le_or_gt N a with H | H
     · rw[show Ioc a N= ∅ by ext m;simp;omega,sum_empty];positivity
     · rw[k0 N H.le];linarith[show(0:O)<=1/(N:O) by positivity]
    have ρ:exp (1/(a:O))<=1+2/(a:O):=by
     have k3:(2:O)<=a:=by exact_mod_cast c
     have W:1/(a:O)<=1/2:=by rw[ô (by linarith) (by norm_num)];linarith
     have bM:1-1/(a:O)<=(exp (1/(a:O)))⁻¹:=by have:=ó (-(1/(a:O)));rw[exp_neg]at this;linarith
     refine((le_inv_comm₀ (by linarith) (ā _)).mp bM).trans ?_;rw[inv_le_iff_one_le_mul₀' (by linarith)]
     have:(0:O)<1/(a:O):=by positivity
     have:2/(a:O)=2*(1/(a:O)):=by ring
     nlinarith
    refine δ.trans ((è (λp g=>by
       have:(2:O)<=p:=by exact_mod_cast(β p g).two_le
       linarith[ã þ (by nlinarith:(0:O)<=(p:O)*((p:O)-1))])
     λp _=>by linarith[ó (1/((p:O)*((p:O)-1)))]).trans ((exp_sum _ _).symm.trans_le ((ð
       ((Ú (λp g=>mem_Ioc.mpr ⟨(Ë g).2,(Õ (Ë g).1).1⟩)
         λm ν _=>ã þ (by
           have:(2:O)<=m:=by exact_mod_cast(by have:=(mem_Ioc.mp ν).1;omega:2<=m)
           nlinarith)).trans J)).trans ρ)))
  rw[τ]
  exact(ç λ_ _=>Ü (Ú ((gr _ _).trans bN) λ_ _ _=>by positivity) (by positivity)).trans
    ((kH _ _ _).symm.trans_le (Û η (å λ_ _=>by positivity)))
lemma Ἐ {a b:O} (d:0<=a) (c:a<=b) (k:ℕ):(k:O)/(k+1:O)*(b^(k+1)-a^(k+1))<=b*(b^k-a^k):=by
 rw[ĸ,ö (by positivity)]
 suffices h:(k+1:O)*b*a^k<=b^(k+1)+k*a^(k+1) by nlinarith[pow_succ' b k]
 induction k with
 | zero=>simp
 | succ m ih=>
  have j:=ä (by linarith:0<=b-a) (sub_nonneg.mpr (ê d c (m+1)))
  have g:=Ü ih d
  have f:a*((m+1:O)*b*a^m)=(m+1:O)*b*a^(m+1):=by rw[pow_succ'];ring
  have e:a*(b^(m+1)+m*a^(m+1))=a*b^(m+1)+m*a^(m+1+1):=by rw[pow_succ' a (m+1)];ring
  rw[pow_succ' b (m+1),pow_succ' a (m+1)];push_cast;nlinarith
lemma ἔ {K c:ℕ} (e:1<=K) (d:2<=c)
  (b:∀p:ℕ,p.Prime->p<=c->p∣K) (N k:ℕ):
  let H:=1+∑p∈K.primeFactors,log (p:O)/((p:O)-1)
  let cK:=(K.totient:O)/K
  ∑n∈ŀ K N,(log (n:O))^k/n.totient<=(1+2*((k+1:ℕ):O)/c)*cK*(log ((max N 1:ℕ):O))^(k+1)/(k+1:O)+4*H*(log ((max N 1:ℕ):O))^k:=by
 intro H cK
 have o:∀p∈K.primeFactors,p.Prime:=λ_ y=>ϱ y
 have g:∏p∈K.primeFactors,(1-1/(p:O))=cK:=(Ō K (by omega)).symm
 have x:1<=H:=le_add_of_nonneg_right (å λp y=>by
  have:(2:O)<=p:=by exact_mod_cast(o p y).two_le
  exact ã (ò (by linarith)) (by linarith))
 have s:∀m:ℕ,cK*log (m+1:O)<=Ş K m:=λm=>(g▸(Ŵ K.primeFactors o m).1).trans (ŵ K c m e d b).1
 have h:∀m:ℕ,Ş K m<=(1+2/(c:O))*cK*log ((max m 1:ℕ):O)+4*H:=λm=>by
  have ζ:=(Ŵ K.primeFactors o m).2;rw[g]at ζ
  have ι:(2:O)<=c:=by exact_mod_cast d
  have:2/(c:O)<=1:=by rw[ø (by linarith)];linarith
  have ε:cK<=1:=by dsimp only[cK];rw[ø (by positivity)];exact_mod_cast kV K
  have γ:ŏ K.primeFactors m<=cK*log ((max m 1:ℕ):O)+2*H:=by dsimp only[H]at ζ⊢;linarith
  have:=(ŵ K c m e d b).2.trans (Ü γ (by positivity))
  nlinarith
 rcases eq_or_ne k 0 with rfl | G
 ·simp only[į,pow_one,ę,Ġ,Ę,Ğ,div_one];exact h N
 ·rcases le_or_gt N 1 with E | C
  · rw[sum_eq_zero λn η=>by
     have:=Í (Ë η).1
     have:n=1:=by omega
     simp[this,zero_pow G]]
    have:0<=log ((max N 1:ℕ):O):=ò (by exact_mod_cast le_max_right N 1);positivity
  · let a:ℕ->O:=λm=>if c0 m/\m.Coprime K then(1:O)/m.totient else 0
    have l:∀m,Ş K m=∑j∈Icc 1 m,a j:=λm=>by dsimp only[Ş,a];rw[Ĕ]
    have w:∑n∈ŀ K N,(log (n:O))^k/n.totient=∑m∈Icc 1 N,a m*(log (m:O))^k:=by
     rw[Ĕ];exact á rfl λ_ _=>by dsimp only[a];split_ifs<;>ring
    have q:∀M:ℕ,1<=M->∑m∈Icc 1 M,a m*(log (m:O))^k=
       Ş K M*(log (M:O))^k-∑m∈Icc 1 (M-1),Ş K m*((log (m+1:O))^k-(log (m:O))^k):=λM θ=>by
     induction M with
     | zero=>omega
     | succ j ih=>
       rcases i4 j with rfl | hj; · simp[zero_pow G]
       rw[Ų,gn (by simp),ih hj,gS,show Icc 1 j=insert j (Icc 1 (j-1)) by ext m;simp;omega,gn (by simp;omega)]
       have β:Ş K (j+1)=Ş K j+a (j+1):=by rw[l,l,Ų,gn (by simp)];ring
       rw[β];push_cast;ring
    rw[w,q N (by omega),max_eq_left (by omega:1<=N)]
    have t:(k:O)/(k+1:O)*(log (N:O))^(k+1)<=∑m∈Icc 1 (N-1),log (m+1:O)*((log (m+1:O))^k-(log (m:O))^k):=by
     have f:∀M:ℕ,1<=M->∑m∈Icc 1 (M-1),((log (m+1:O))^(k+1)-(log (m:O))^(k+1))=(log (M:O))^(k+1):=λM θ=>by
       induction M with
       | zero=>omega
       | succ j ih=>
         rcases i4 j with rfl | hj; · simp[zero_pow (nr k)]
         rw[gS,show Icc 1 j=insert j (Icc 1 (j-1)) by ext m;simp;omega,gn (by simp;omega),ih hj];push_cast;ring
     rw[<-f N (by omega),Ē]
     exact ç λm z=>by
       have r:(1:O)<=m:=by exact_mod_cast(Í z).1
       exact Ἐ (ò r) (ñ (by linarith) (by linarith)) k
    have u:cK*((k:O)/(k+1:O)*(log (N:O))^(k+1))<=∑m∈Icc 1 (N-1),Ş K m*((log (m+1:O))^k-(log (m:O))^k):=by
     refine(Ü t (by positivity)).trans ?_;rw[Ē]
     refine ç λm z=> ?_;have r:(1:O)<=m:=by exact_mod_cast(Í z).1
     rw[<-Ĩ];exact Û (s m) (sub_nonneg.mpr (ê (ò r) (ñ (by linarith) (by linarith)) k))
    have v:=h N;rw[max_eq_left (by omega:1<=N)]at v
    have δ:=Û v (î (ò (show(1:O)<=N by exact_mod_cast(by omega:1<=N))) k)
    have α:((1+2/(c:O))*cK*log (N:O)+4*H)*(log (N:O))^k-cK*((k:O)/(k+1:O)*(log (N:O))^(k+1))=
       (1+2*((k+1:ℕ):O)/c)*cK*(log (N:O))^(k+1)/(k+1:O)+4*H*(log (N:O))^k:=by
     have:(k:O)+1≠0:=by positivity
     have:(c:O)≠0:=by positivity
     push_cast;rw[pow_succ];field_simp;ring
    linarith
lemma ἒ (a:O) (c:0<=a) (b:a<=1) (v:O): ∫l in ċ (0:O) 1,(if l<a then v else 0)=a*v:=by
 rw[show(λl:O=>if l<a then v else 0)=(mK a).indicator (λ_=>v) by ext l;simp[fU],gm measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,iD,Ķ,
  show mK a∩ċ (0:O) 1=ċ 0 a by ext l;simp only[mL,pb,Set.mem_Ioo];exact⟨λ ⟨h1,h2,_⟩=>⟨h2,h1⟩,λ ⟨h1,h2⟩=>⟨h2,h1,h2.trans_le b⟩⟩,
  Measure.real,mn,lu (by linarith)];ring
def Ť (h:O->O) (M l:O):O:=sSup ({0}∪{u∈Ċ 0 M | l<h u})
lemma ἓ {h:O->O} {M:O} (b:0<M) (a:Ĉ h (Č 0)):(∀l,0<=Ť h M l/\Ť h M l<=M)/\Antitone (Ť h M)/\(∀{l u},0<=u->u<Ť h M l->l<h u)/\(∀{l u},u∈Ċ 0 M->l<h u->u<=Ť h M l):=by
 have c:∀l,BddAbove ({0}∪{u∈Ċ 0 M | l<h u}):=λ_=>⟨M,λu d=>by rcases d with rfl | ⟨⟨_,h2⟩,_⟩;exact b.le;exact h2⟩
 have e:∀l,({0}∪{u∈Ċ 0 M | l<h u}).Nonempty:=λ_=>⟨0,gE rfl⟩
 refine⟨λl=>⟨le_csSup (c l) (gE rfl),csSup_le (e l) λu d=>by rcases d with rfl | ⟨⟨_,h2⟩,_⟩;exact b.le;exact h2⟩,
  λj g m=>csSup_le_csSup (c j) (e g) λu d=>by rcases d with rfl | ⟨h1,h2⟩;exact gE rfl;exact iE ⟨h1,m.trans_lt h2⟩,
  λ {l u} d hlt=>by obtain⟨v,k,f⟩:=(lt_csSup_iff (c l) (e l)).mp hlt;rcases k with rfl | ⟨⟨G,_⟩,H⟩;linarith;exact H.trans_le (a d G f.le),
  λ {l u} d hlt=>le_csSup (c l) (iE ⟨d,hlt⟩)⟩
lemma Ÿ {h:O->O} {M:O} (f:0<M)
  (c:Measurable h) (e:∀u,0<=h u/\h u<=1)
  (d:Ĉ h (Č 0)) (b:∀u,u<0\/M<=u->h u=0) (k:ℕ):
  ∫l in ċ (0:O) 1,(Ť h M l)^(k+1)/(k+1:O)=∫u:O,u^k*h u:=by
 obtain⟨m,_,g,j⟩:=ἓ f d
 have t:∫u in Ċ (0:O) M,∫l in ċ (0:O) 1,(if l<h u then u^k else 0)=
    ∫l in ċ (0:O) 1,∫u in Ċ (0:O) M,(if l<h u then u^k else 0):=by
  have:lj (volume.restrict (Ċ (0:O) M)):=⟨by rw[Measure.restrict_apply_univ,nK];exact jk⟩
  have:lj (volume.restrict (ċ (0:O) 1)):=⟨by rw[Measure.restrict_apply_univ,mn];exact jk⟩
  refine integral_integral_swap (č (lM (measurableSet_lt measurable_snd (c.comp measurable_fst)) (measurable_fst.pow_const k) measurable_const).aestronglyMeasurable (M^k) ?_)
  rw[Measure.prod_restrict]
  filter_upwards[i2 (measurableSet_Icc.prod measurableSet_Ioo)] with p hp
  dsimp only[pS];rw[fT];split_ifs
  · rw[ÿ (î hp.1.1 k)];exact ê hp.1.1 hp.1.2 k
  · rw[abs_zero];positivity
 have q:∫u in Ċ (0:O) M,∫l in ċ (0:O) 1,(if l<h u then u^k else 0)=∫u:O,u^k*h u:=by
  simp_rw[show∀u,∫l in ċ (0:O) 1,(if l<h u then u^k else 0)=u^k*h u from λu=>by rw[ἒ (h u) (e u).1 (e u).2,mul_comm]]
  rw[<-gm measurableSet_Icc]
  refine hE (Filter.Eventually.of_forall λu=> ?_)
  by_cases hu:u∈Ċ 0 M; · simp[z hu]
  · rw[gb hu];simp only[pc,not_and_or,not_le]at hu
    dsimp only;rw[b u (hu.imp id le_of_lt),ğ]
 have o:∫l in ċ (0:O) 1,∫u in Ċ (0:O) M,(if l<h u then u^k else 0)=
    ∫l in ċ (0:O) 1,(Ť h M l)^(k+1)/(k+1:O):=by
  refine setIntegral_congr_fun measurableSet_Ioo λl _=> ?_
  have n:=m l
  have r:(λu:O=>if l<h u then u^k else 0)=ᵐ[volume.restrict (Ċ 0 M)] (mK (Ť h M l)).indicator (λu=>u^k):=by
    filter_upwards[i2 measurableSet_Icc,ae_restrict_of_ae (compl_mem_ae_iff.mpr (Real.volume_singleton (a:=Ť h M l)))] with u hu G
    by_cases H:u<Ť h M l
    ·rw[if_pos (g hu.1 H),z (show u∈mK (Ť h M l) from H)]
    ·rw[if_neg λs=>H (lt_of_le_of_ne (j hu s) G),gb (show u∉mK (Ť h M l) from H)]
  rw[hE r,gm measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,show mK (Ť h M l)∩Ċ (0:O) M=iR 0 (Ť h M l) by
     ext u;simp only[mL,pb,pc,jC];exact⟨λ ⟨h1,h2,_⟩=>⟨h2,h1⟩,λ ⟨h1,h2⟩=>⟨h2,h1,h2.le.trans n.2⟩⟩,integral_Ico_eq_integral_Ioc,<-gk n.1,integral_pow];simp
 rw[<-o,<-t,q]
lemma ť {K o:ℕ} (r:2<=o) {a M:O} (m:0<a) (q:0<M)
  (e:∀p:ℕ,p.Prime->p<=o->p∣K)
  {h:O->O} (j:Measurable h) (d:∀u,0<=h u/\h u<=1)
  (b:Ĉ h (Č 0)) (g:∀u,u<0\/M<=u->h u=0):
  let U:Ξ ℕ:=(Icc 1 ⌊exp (M*a)⌋₊).filter (λn:ℕ=>c0 n/\n.Coprime K)
  let H:=1+∑p∈K.primeFactors,log (p:O)/((p:O)-1)
  ((K.totient:O)/K)*a*(∫u:O,h u)-2<= ∑n∈U,h (log (n:O)/a)/(n.totient:O)/\
  ∀k:ℕ,∑n∈U,(log (n:O)/a)^k*h (log (n:O)/a)/(n.totient:O)<=(1+2*((k+1:ℕ):O)/o)*((K.totient:O)/K)*a*(∫u:O,u^k*h u)+4*M^k*H:=by
 intro U H
 have ce:1<=H:=le_add_of_nonneg_right (å λp co=>by
  have:(2:O)<=p:=by exact_mod_cast(ϱ co).two_le
  exact ã (ò (by linarith)) (by linarith))
 rcases i4 K with rfl | hK
 ·simp only[Nat.totient_zero,ę,div_zero,zero_mul,zero_sub]
  refine⟨by linarith[sum_nonneg (s:=U) λn _=>ã (d (log (n:O)/a)).1 (Á n.totient)],λk=> ?_⟩
  have φ:U⊆{1}:=λn x=>by simp only[U,đ,kT,mem_singleton]at x⊢;exact x.2.2
  refine(Ú φ λn x _=>by
    rw[mem_singleton.mp x];simp;exact ä (î le_rfl _) (d 0).1).trans ?_
  simp only[kr,Ę,log_one,zero_div,i8,div_one]
  rcases eq_or_ne k 0 with rfl | G; · simp;linarith[(d 0).2]
  · simp[zero_pow G];positivity
 ·set c:=Ť h M
  obtain⟨t,β,τ,υ⟩:=ἓ q b
  have:lj (volume.restrict (ċ (0:O) 1)):=⟨by rw[Measure.restrict_apply_univ,mn];exact jk⟩
  have η:volume.real (ċ (0:O) 1)=1:=by rw[Measure.real,mn];norm_num
  have z:∀f:ℕ->O,g8 (λl=>∑n∈U,if l<h (log (n:O)/a)then f n else 0) (ċ 0 1):=λf=>
    gK _ λn _=>č (lM measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable |f n|
     (Filter.Eventually.of_forall λ_=>by rw[fT];split_ifs<;>simp)
  have y:∀k:ℕ,∑n∈U,(log (n:O)/a)^k*h (log (n:O)/a)/(n.totient:O)=
     ∫l in ċ (0:O) 1,∑n∈U,if l<h (log (n:O)/a)then(log (n:O)/a)^k/(n.totient:O)else 0:=λk=>by
    rw[gU]
    ·exact á rfl λn _=>by rw[ἒ (h (log (n:O)/a)) (d _).1 (d _).2];ring
    ·exact λn _=>č (lM measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
       |(log (n:O)/a)^k/(n.totient:O)| (Filter.Eventually.of_forall λ_=>by rw[fT];split_ifs<;>simp)
  have ci:∀p∈K.primeFactors,p.Prime:=λ_ co=>ϱ co
  have ν:∏p∈K.primeFactors,(1-1/(p:O))=(K.totient:O)/K:=(Ō K (by omega)).symm
  have ε:∀n∈U,log (n:O)/a∈Ċ 0 M:=λn x=>by
    have⟨hn1,hnM⟩:=Í (Ë x).1
    exact⟨ã (ò (by exact_mod_cast hn1)) m.le,by rw[ö m,hG (by exact_mod_cast(by omega:0<n))];exact(show(n:O)<=⌊exp (M*a)⌋₊ by exact_mod_cast hnM).trans (ď (kW _))⟩
  constructor
  · have χ:=y 0;simp only[į,ĝ,Į]at χ
    have cg:=Ÿ q j d b g 0;simp only[pow_one,į,ĝ,ę,Ġ,div_one]at cg
    rw[show(∑n∈U,h (log (n:O)/a)/(n.totient:O))=∫l in ċ (0:O) 1,∑n∈U,if l<h (log (n:O)/a)then(n.totient:O)⁻¹ else 0 by simpa[one_div]using χ]
    have κ:∀l∈ċ (0:O) 1,((K.totient:O)/K)*a*c l-1<=∑n∈U,if l<h (log (n:O)/a)then(n.totient:O)⁻¹ else 0:=λl _=>by
     set γ:ℕ:=⌊exp (c l*a)⌋₊;set ζ:=ŀ K γ
     have θ:ζ⊆U:=λn x=>by
       simp only[ζ,U,đ,ġ]at x⊢
       exact⟨⟨x.1.1,x.1.2.trans (n7 (ð (Û (t l).2 m.le)))⟩,x.2⟩
     have ρ:∀n∈ζ,¬l<h (log (n:O)/a)->n=γ:=λn x A=>by
       have B:=Í (Ë x).1
       have bM:log (n:O)/a<=c l:=by rw[ö m,hG (by exact_mod_cast(by omega:0<n))];exact(show(n:O)<=γ by exact_mod_cast B.2).trans (ď (kW _))
       have J:c l<=log (n:O)/a:=by_contra λbN=>A (τ (ã (ò (by exact_mod_cast B.1)) m.le) (not_le.mp bN))
       have L:(n:O)=exp (c l*a):=by rw[<-(div_eq_iff m.ne').mp (le_antisymm bM J),exp_log (by exact_mod_cast(by omega:0<n))]
       exact(show⌊exp (c l*a)⌋₊=n by rw[<-L,gH]).symm
     have N:Ş K γ-1<=∑n∈ζ,if l<h (log (n:O)/a)then(n.totient:O)⁻¹ else 0:=by
       have ψ:Ş K γ-∑n∈ζ,(if l<h (log (n:O)/a)then(n.totient:O)⁻¹ else 0)=∑n∈ζ.filter (λn:ℕ=>¬l<h (log (n:O)/a)),(n.totient:O)⁻¹:=by
         change∑n∈ζ,(1:O)/n.totient-_=_;rw[<-ĕ,gj (s:=ζ)]
         exact á rfl λ_ _=>by split_ifs<;>simp[one_div]
       have Q:∑n∈ζ.filter (λn:ℕ=>¬l<h (log (n:O)/a)),(n.totient:O)⁻¹<=1:=by
         refine(Ú (λn x=>mem_singleton.mpr (ρ n (Ë x).1 (Ë x).2)) λ_ _ _=>by positivity).trans ?_
         simp only[kr];rcases eq_or_ne γ 0 with χ | χ; · simp[χ]
         exact inv_le_one_of_one_le₀ (by exact_mod_cast ă (ϰ χ))
       linarith
     have as:((K.totient:O)/K)*a*c l<=Ş K γ:=by
       rw[show((K.totient:O)/K)*a*c l=((K.totient:O)/K)*(c l*a) by ring]
       exact(Ü (by rw[ke (by positivity)];exact(gd _).le) (by positivity)).trans
         ((ν▸(Ŵ K.primeFactors ci γ).1).trans (ŵ K o γ hK r e).1)
     linarith[Ú θ (f:=λn:ℕ=>if l<h (log (n:O)/a)then(n.totient:O)⁻¹ else 0) λ_ _ _=>by split_ifs<;>positivity]
    have v:g8 (λl=>((K.totient:O)/K)*a*c l) (ċ 0 1):=
     (č β.measurable.aestronglyMeasurable M (Filter.Eventually.of_forall λl=>by rw[fT,ÿ (t l).1];exact(t l).2)).const_mul _
    have α:=iW (v.sub (jt 1)) (z λn=>(n.totient:O)⁻¹) measurableSet_Ioo κ
    dsimp only[Pi.sub_apply]at α
    rw[oW v (jt 1),gB,cg,iD,Ķ,η]at α;linarith
  · intro k;rw[y k,<-Ÿ q j d b g k]
    have κ:∀l∈ċ (0:O) 1,(∑n∈U,if l<h (log (n:O)/a)then(log (n:O)/a)^k/(n.totient:O)else 0)<=
       (1+2*((k+1:ℕ):O)/o)*((K.totient:O)/K)*a*((c l)^(k+1)/(k+1:O))+4*M^k*H:=λl _=>by
     set γ:ℕ:=⌊exp (c l*a)⌋₊;set ζ:=ŀ K γ
     have ω:U.filter (λn:ℕ=>l<h (log (n:O)/a))⊆ζ:=λn x=>by
       obtain⟨ξ,P⟩:=Ë x;have⟨hn1,_⟩:=Í (Ë ξ).1
       exact Ì ⟨Î ⟨hn1,jg<| by rw[<-hG (by exact_mod_cast(by omega:0<n))];exact(ö m).mp (υ (ε n ξ) P)⟩,(Ë ξ).2⟩
     rw[<-Ĕ]
     have ι:∑n∈U.filter (λn:ℕ=>l<h (log (n:O)/a)),(log (n:O)/a)^k/(n.totient:O)<=(1/a^k)*∑n∈ζ,(log (n:O))^k/(n.totient:O):=by
       rw[Ē]
       exact(Ú ω λn x _=>ã (î (ã (ò (by exact_mod_cast(Í (Ë x).1).1)) m.le) k) (Á _)).trans_eq
         (á rfl λ_ _=>by rw[div_pow];ring)
     have δ:log ((max γ 1:ℕ):O)<=c l*a:=by
       rcases le_or_gt γ 1 with h1 | h2; · rw[max_eq_right h1,Ę,log_one];exact ä (t l).1 m.le
       · rw[max_eq_left (by omega:1<=γ),hG (by positivity)];exact ď (kW _)
     have w:0<=log ((max γ 1:ℕ):O):=ò (by exact_mod_cast le_max_right γ 1)
     have σ:∑n∈ζ,(log (n:O))^k/(n.totient:O)<=(1+2*((k+1:ℕ):O)/o)*((K.totient:O)/K)*(c l*a)^(k+1)/(k+1:O)+4*H*(M*a)^k:=
       (ἔ hK r e γ k).trans (add_le_add
         (Ý (Ü (ê w δ (k+1)) (by positivity)) (by positivity))
         (Ü (ê w (δ.trans (Û (t l).2 m.le)) k) (by positivity)))
     refine ι.trans ((Ü σ (by positivity)).trans_eq ?_)
     rw[mul_pow,mul_pow,pow_succ a k];field_simp[m.ne']
    have v:g8 (λl=>(c l)^(k+1)/(k+1:O)) (ċ 0 1):=
     č ((β.measurable.pow_const (k+1)).div_const _).aestronglyMeasurable (M^(k+1)/(k+1:O))
       (Filter.Eventually.of_forall λl=>by rw[fT,ÿ (ã (î (t l).1 _) (by positivity))];exact Ý (ê (t l).1 (t l).2 _) (by positivity))
    have α:=iW (z λn=>(log (n:O)/a)^k/(n.totient:O)) ((v.const_mul _).add (jt _)) measurableSet_Ioo κ
    dsimp only[jS]at α
    rwa[mN (v.const_mul _) (jt _),gB,iD,Ķ,η,ĝ]at α
lemma Ľ {ι:Type*} (s:Ξ ι) (d:ι->ℕ) (b:∀i∈s,1<=d i):c0 (∏i∈s,d i)↔
    (∀i∈s,c0 (d i))/\(∀i∈s,∀j∈s,i≠j->Coprime (d i) (d j)):=by
 induction s using È with
 | empty=>simp
 | @insert a t ha ih=>
  rw[prod_insert ha,ĺ,ih λi g=>b i (Ø g),kX]
  constructor
  · rintro⟨h,m,l,c⟩
    refine⟨λi g=>by rcases mem_insert.mp g with rfl | H;exact m;exact l i H,λi g j k f=> ?_⟩
    rcases mem_insert.mp g with rfl | H<;>rcases mem_insert.mp k with rfl | G
    ·exact(f rfl).elim
    ·exact h j G
    ·exact(h i H).symm
    ·exact c i H j G f
  · rintro⟨n,c⟩
    exact⟨λj k=>c a (Ù _ _) j (Ø k) (λe=>ha (e▸k)),
     n a (Ù _ _),λi g=>n i (Ø g),
     λi g j k f=>c i (Ø g) j (Ø k) f⟩
lemma ń {ι M:Type*} [CommMonoid M] (f:ℕ->M) (g:f 1=1)
  (e:∀a b,Coprime a b->f (a*b)=f a*f b)
  (s:Ξ ι) (d:ι->ℕ) (c:c0 (∏i∈s,d i)):
  f (∏i∈s,d i)=∏i∈s,f (d i):=by
 induction s using È with
 | empty=>simp[g]
 | @insert a t ha ih=>
  rw[prod_insert ha]at c⊢
  obtain⟨j,_,h⟩:=ϕ c
  rw[e _ _ j,prod_insert ha,ih h]
abbrev ἁ {ι:Type*} [Fintype ι] {d:ι->ℕ} (H:c0 (∏i,d i)):=ń jz i8 (λ_ _=>gf) univ d H
lemma ň {s:Ξ ℕ} (a:∀p∈s,p.Prime):(∏p∈s,p).primeFactors=s:=by
 induction s using È with
 | empty=>simp
 | @insert p t hp ih=>
  have b:=a p (Ù _ _);have d:∀q∈t,q.Prime:=λq c=>a q (Ø c)
  rw[prod_insert hp,iK b.ne_zero (fM λq c=>(d q c).pos).ne',b.primeFactors,ih d,insert_eq]
lemma ņ {n:ℕ} (a:c0 n):n.divisors=n.primeFactors.powerset.image (λs=>∏p∈s,p):=by
 ext d;rw[mP,mem_image]
 exact⟨λ ⟨hd,hn0⟩=>⟨d.primeFactors,Ô (iz hd hn0),ϵ (a.squarefree_of_dvd hd)⟩,
  λ ⟨s,hs,h⟩=>⟨h▸(ϵ a)▸ú _ _ id (Ó hs),a.ne_zero⟩⟩
lemma Ŋ {P:Ξ ℕ} (hP:∀p∈P,p.Prime):ĉ (λs:Ξ ℕ=>∏p∈s,p) (P.powerset:Set (Ξ ℕ)):=λs₁ H s₂ G heq=>by
 rw[<-ň λp hp=>hP p (Ó H hp),<-ň λp hp=>hP p (Ó G hp)]
 exact Ć iS heq
def ľ (n:ℕ):ℕ:=∏p∈n.primeFactors,(p-2)
lemma Ἄ {a b:ℕ} (c:Coprime a b):ľ (a*b)=ľ a*ľ b:=by
 by_cases ha:a=0; · subst ha;rw[(Nat.coprime_zero_left b).mp c];simp[ľ]
 by_cases hb:b=0; · subst hb;rw[(kT a).mp c];simp[ľ]
 dsimp only[ľ];rw[iK ha hb]
 exact prod_union (disjoint_left.mpr λp d e=>(ϱ d).not_dvd_one
  (c.gcd_eq_one▸ς (ϖ d) (ϖ e)))
lemma ἂ {n:ℕ} (h2:¬2∣n):0<ľ n:=fM λp hp=>by
  have H:p≠2:=λh=>h2 (h▸ϖ hp)
  have:=(ϱ hp).two_le;omega
lemma Ń {n:ℕ} (a:c0 n):n.totient=∏p∈n.primeFactors,(p-1):=by
 conv_lhs=>rw[<-ϵ a]
 rw[ń jz i8 (λ_ _=>gf) _ _ (by rwa[ϵ a])]
 exact â rfl λp b=>gW (ϱ b)
lemma ἆ {n:ℕ} (a:c0 n) (b:¬2∣n): ∑u∈n.divisors,(ľ u:O)=(n.totient:O):=by
 have d:∀p∈n.primeFactors,p.Prime:=λp c=>ϱ c
 rw[ņ a,gq (Ŋ d)]
 rw[á rfl λs f=>show(ľ (∏p∈s,p):O)=∏p∈s,((p:O)-2) by
  have e:=λp c=>d p (Ó f c)
  dsimp only[ľ];rw[ň e,na]
  exact â rfl λp c=>by
    have g:p≠2:=λh=>b (h▸ϖ (Ó f c))
    have:=(e p c).two_le;rw[gl (by omega)];norm_num,<-ĳ,Ń a,Ė]
 exact â rfl λp c=>by rw[gl (d p c).one_le,Ę];ring
lemma Ŭ {n:ℕ} (a:c0 n) (b:¬2∣n):(1:O)/ľ n=(1/(n.totient:O))*∑d∈n.divisors,(1:O)/ľ d:=by
 have f:∀p∈n.primeFactors,p.Prime:=λp c=>ϱ c
 have e:∀p∈n.primeFactors,3<=p:=λp c=>by
  have m:p≠2:=λh=>b (h▸ϖ c)
  have:=(f p c).two_le;omega
 have o:(n.totient:O)/ľ n=∏p∈n.primeFactors,(1+1/((p:O)-2)):=by
  rw[Ń a,ľ,Ė,Ė,<-Ĭ]
  refine â rfl λp c=> ?_
  have q:(3:O)<=p:=by exact_mod_cast e p c
  rw[gl (by have:=e p c;omega),gl (by have:=e p c;omega)]
  push_cast;field_simp[show(p:O)-2≠0 by linarith];ring
 have j:∏p∈n.primeFactors,(1+1/((p:O)-2))=∑d∈n.divisors,(1:O)/ľ d:=by
  rw[ĳ,ņ a,gq (Ŋ f)]
  refine á rfl λs k=> ?_
  dsimp only[ľ];rw[ň λp c=>f p (Ó k c),Ė,Į,<-Ī]
  exact â rfl λp c=>by have:=e p (Ó k c);rw[gl (by omega),Į];norm_num
 have g:(n.totient:O)≠0:=by exact_mod_cast(ă (ϰ a.ne_zero)).ne'
 have l:(ľ n:O)≠0:=by exact_mod_cast(ἂ b).ne'
 rw[<-j,<-o];field_simp
lemma Ő (a R c:ℕ) (b:c+2<=a): ∑p∈(ϑ R).filter (λp=>a<p),(1:O)/((p:O)-c)^2<=1/((a:O)-c-1):=by
 have f:(ϑ R).filter (λp=>a<p)⊆Ioc a R:=λp g=>by
  simp only[đ,Ģ,mem_Ioc]at g⊢;exact⟨g.2,g.1.1⟩
 have e:∀n,a<=n->∑m∈Ioc a n,(1:O)/(((m:O)-c)*((m:O)-c-1))=1/((a:O)-c)-1/((n:O)-c):=λn h=>by
  induction n with
  | zero=>omega
  | succ j ih=>
    rcases eq_or_lt_of_le h with rfl | G
    ·simp
    ·rw[show Ioc a (j+1)=insert (j+1) (Ioc a j) by ext m;simp;omega,gn (by simp),ih (by omega)]
     have l:(c:O)+2<=j:=by exact_mod_cast(by omega:c+2<=j)
     push_cast;rw[show(j:O)+1-c-1=(j:O)-c by ring]
     field_simp[show(j:O)-c≠0 by linarith,show(j:O)+1-c≠0 by linarith];ring
 have d:∑m∈Ioc a R,(1:O)/((m:O)-c)^2<=∑m∈Ioc a R,1/(((m:O)-c)*((m:O)-c-1)):=
  ç λm k=>by
    have:(c:O)+3<=m:=by have:=(mem_Ioc.mp k).1;exact_mod_cast(by omega:c+3<=m)
    rw[sq];exact Þ þ (by nlinarith) (by nlinarith)
 refine(Ú f λ_ _ _=>by positivity).trans (d.trans ?_)
 have q:(c:O)+2<=a:=by exact_mod_cast b
 rcases le_or_gt R a with H | H
 ·rw[show Ioc a R= ∅ by ext m;simp;omega,sum_empty];exact ã þ (by linarith)
 ·rw[e R H.le];have o:(c:O)+2<=R:=by exact_mod_cast(by omega:c+2<=R)
  linarith[Þ þ (by linarith:(0:O)<(a:O)-c-1) (by linarith:(a:O)-c-1<=(a:O)-c),
    ã þ (by linarith:(0:O)<=(R:O)-c)]
lemma Ŧ {K e R c:ℕ} (l:c+2<=e)
  (d:∀p:ℕ,p.Prime->p<=e->p∣K)
  (g:ℕ->O) (k:g 1=1) (j:∀a b,Coprime a b->g (a*b)=g a*g b)
  (h:∀p:ℕ,p.Prime->e<p->(p:O)-c<=g p):
  ∑n∈ŀ K R,(1:O)/(g n)^2<=exp (1/((e:O)-c-1)):=by
 set P:=(ϑ R).filter (λp=>e<p)
 have m:∀p∈P,p.Prime:=λp o=>(Õ (Ë o).1).2
 have v:ŀ K R⊆P.powerset.image (λs=>∏p∈s,p):=λn ε=>by
  obtain⟨γ,r,z⟩:=Ë ε
  refine mem_image.mpr ⟨n.primeFactors,Ô λp o=> ?_,ϵ r⟩
  have t:=ϱ o;have x:=ϖ o
  have β:e<p:=by by_contra hle;exact t.not_dvd_one (z.gcd_eq_one▸ς x (d p t (not_lt.mp hle)))
  exact Ì ⟨Ö ⟨(Â (Í γ).1 x).trans (Í γ).2,t⟩,β⟩
 refine(Ú v λ_ _ _=>by positivity).trans ?_
 rw[gq (Ŋ m)]
 refine(ç λs w=> ?_).trans ((lE (f:=λp:ℕ=>(1:O)/((p:O)-c)^2) P).symm.trans_le ((è (λ_ _=>by positivity)
  λp _=>by linarith[ó (1/((p:O)-c)^2)]).trans ((exp_sum _ _).symm.trans_le (ð (Ő e R c l)))))
 have r:c0 (∏p∈s,p):=(Ľ s id λp o=>(m p (Ó w o)).one_le).mpr
  ⟨λp o=>(m p (Ó w o)).squarefree,λp o q δ α=>(ik (m p (Ó w o)) (m q (Ó w δ))).mpr α⟩
 rw[show∏p∈s,p=∏p∈s,id p from rfl,ń g k j s id r,<-ĭ,Į,<-Ī]
 refine è (λ_ _=>by positivity) λp o=> ?_
 have u:=Ë (Ó w o)
 have y:(0:O)<(p:O)-c:=by have:=u.2;exact_mod_cast(by omega:0<(p:ℤ)-c)
 rw[<-Į];exact Þ þ (sq_pos_of_pos y) (ê y.le (h p (Õ u.1).2 u.2) 2)
lemma ŧ {K d R:ℕ} (f:4<=d) (e:∀p:ℕ,p.Prime->p<=d->p∣K): ∑n∈ŀ K R,(1:O)/(n.totient:O)^2<=exp (2/(d:O)):=by
 have k:=Ŧ (R:=R) (c:=1) (by omega) e (λn=>(n.totient:O)) (by simp)
  (λa b h=>by rw[gf h,ė]) (λp g _=>by rw[gW g,gl g.one_le,Ę])
 have j:(4:O)<=d:=by exact_mod_cast f
 exact k.trans (ð (by push_cast;rw[ô (by linarith) (by linarith)];linarith))
lemma ş {K d R:ℕ} (f:6<=d) (e:∀p:ℕ,p.Prime->p<=d->p∣K): ∑n∈ŀ K R,(1:O)/(ľ n:O)^2<=exp (4/(d:O)):=by
 have k:=Ŧ (R:=R) (c:=2) (by omega) e (λn=>(ľ n:O)) (by simp[ľ])
  (λa b h=>by rw[Ἄ h,ė]) (λp g _=>by dsimp only[ľ];rw[g.primeFactors,prod_singleton,gl (by omega)])
 have j:(6:O)<=d:=by exact_mod_cast f
 exact k.trans (ð (by push_cast;rw[ô (by linarith) (by linarith)];linarith))
lemma ź {ι:Type*} (s:Ξ ι) (a:ι->O) (b:∀i∈s,0<=a i) (c:∀i∈s,a i<=1):1-∑i∈s,a i<=∏i∈s,(1-a i):=by
 induction s using È with
 | empty=>simp
 | @insert i t hi ih=>
  rw[gn hi,prod_insert hi]
  have:=b i (Ù _ _);have:=c i (Ù _ _)
  have:=ih (λj d=>b j (Ø d)) (λj d=>c j (Ø d))
  have:=å λj d=>b j (Ø d)
  nlinarith
lemma š {n K b:ℕ} (e:4<=b)
  (a:∀p:ℕ,p.Prime->p<=b->p∣K) (c:c0 n) (d:n.Coprime K):
  1-2/(b:O)<=(ľ n:O)*n/(n.totient:O)^2/\(ľ n:O)*n/(n.totient:O)^2<=1:=by
 have j:∀p∈n.primeFactors,p.Prime:=λp g=>ϱ g
 have f:∀p∈n.primeFactors,b<p:=λp g=>by
  by_contra hle;exact(j p g).not_dvd_one (d.gcd_eq_one▸ς (ϖ g) (a p (j p g) (not_lt.mp hle)))
 have h:(ľ n:O)*n/(n.totient:O)^2=∏p∈n.primeFactors,(1-1/((p:O)-1)^2):=by
  have l:(n:O)=∏p∈n.primeFactors,(p:O):=by conv_lhs=>rw[<-ϵ c];rw[Ė]
  rw[Ń c,l];dsimp only[ľ]
  rw[Ė,Ė,<-ī,<-ĭ,<-Ĭ]
  refine â rfl λp g=> ?_
  have o:(4:O)<=p:=by have:=f p g;exact_mod_cast(by omega:4<=p)
  rw[gl (by have:=f p g;omega),gl (by have:=f p g;omega)]
  push_cast;field_simp[show(p:O)-1≠0 by linarith];ring
 rw[h];constructor
 ·have s:=ź n.primeFactors (λp=>1/((p:O)-1)^2) (λ_ _=>by positivity) λp g=>by
    have o:(4:O)<=p:=by have:=f p g;exact_mod_cast(by omega:4<=p)
    rw[ø (by nlinarith)];nlinarith
  have k:n.primeFactors⊆(ϑ n).filter (λp=>b<p):=λp g=>
    Ì ⟨Ö ⟨Â (ϰ c.ne_zero) (ϖ g),j p g⟩,f p g⟩
  have m:=(Ú k λ_ _ _=>by positivity).trans (Ő b n 1 (by omega))
  have q:(4:O)<=b:=by exact_mod_cast e
  have r:1/((b:O)-1-1)<=2/(b:O):=by rw[ô (by linarith) (by linarith)];linarith
  linarith
 ·exact prod_le_one (λp g=>by
    have o:(4:O)<=p:=by have:=f p g;exact_mod_cast(by omega:4<=p)
    have:1/((p:O)-1)^2<=1:=by rw[ø (by nlinarith)];nlinarith
    linarith) λp _=>by linarith[show(0:O)<=1/((p:O)-1)^2 by positivity]
lemma Œ (n:ℕ): ∑d∈n.divisors,(Θ d:O)=if n=1 then 1 else 0:=by
 have c:(∑d∈n.divisors,Θ d:ℤ)=if n=1 then 1 else 0:=by
  have a:=Ć (λf:ArithmeticFunction ℤ=>f n) lF
  rwa[lW,jG]at a
 have b:=Ć ((↑):ℤ->O) c;push_cast at b;split_ifs at b⊢<;>simpa using b
lemma Ņ {t:O} (a:0<=t) (b:t<=1):exp t-1<=2*t:=by
 have c:=convexOn_exp.2 (oQ (0:O)) (oQ (1:O)) (by linarith:0<=1-t) a (by ring)
 simp only[Ķ,ğ,Ğ,Ġ,exp_zero]at c
 have:exp 1<3:=lt_trans jf (by norm_num)
 nlinarith
lemma Ň {α β:Type*} [ć β] (I:Ξ α) (S:α->Ξ β)
  (co:β->O) (a:∀x,0<=co x):∑x∈I.biUnion S,co x<=∑p∈I,∑x∈S p,co x:=by
 induction I using È with
 | empty=>simp
 | @insert p t hp ih=>
  rw[biUnion_insert,gn hp]
  have:=lk (s₁:=S p) (s₂:=t.biUnion S) (f:=co)
  linarith[sum_nonneg (s:=S p∩t.biUnion S) λx _=>a x]
lemma ἃ {α:Type*} [ć α] (U:Ξ α)
  (w Y:α->O) (d:∀a∈U,0<=w a) (m:ℕ) (b:O)
  (e:0<∑a∈U,w a) (c:(m:O)*((∑a∈U,w a*Y a)/∑a∈U,w a)<b):
  let S:=∑a∈U,w a
  let μ:=(∑a∈U,w a*Y a)/S
  let G:=(∑a∈U,w a*(Y a)^2)/S
  ∑u∈(Æ (λ_:Ψ m=>U)).filter (λu=>b<∑i,Y (u i)),∏i,w (u i)<=
    (m:O)*G/(b-m*μ)^2*S^m:=by
 intro S μ G
 set Ω:=Æ (λ_:Ψ m=>U)
 have n:0<b-m*μ:=sub_pos.mpr c
 have q:∑a∈U,w a*Y a=μ*S:=(div_eq_iff e.ne').mp rfl
 have β:∑u∈Ω,(∏i,w (u i))*(∑i,(Y (u i)-μ))^2=(m:O)*(∑a∈U,w a*(Y a-μ)^2)*S^(m-1):=by
  have l:∑a∈U,w a*(Y a-μ)=0:=by simp_rw[mul_sub,ĕ,<-ē];rw[q];change μ*S-S*μ=0;ring
  rw[á rfl λu _=>by rw[sq,sum_mul_sum,fR],Ĳ]
  have o:∀i:Ψ m,∑u∈Ω,(∏k,w (u k))*∑j,(Y (u i)-μ)*(Y (u j)-μ)=
     (∑a∈U,w a*(Y a-μ)^2)*S^(m-1):=λi=>by
    simp_rw[Ē];rw[Ĳ]
    have z:∀j:Ψ m,∑u∈Ω,(∏k,w (u k))*((Y (u i)-μ)*(Y (u j)-μ))=
       if j=i then(∑a∈U,w a*(Y a-μ)^2)*S^(m-1)else 0:=λj=>by
     let g:Ψ m->α->O:=λk a=>if k=i/\k=j then w a*(Y a-μ)^2 else if k=i\/k=j then w a*(Y a-μ)else w a
     have v:∀u:Ψ m->α,(∏k,w (u k))*((Y (u i)-μ)*(Y (u j)-μ))=∏k,g k (u k):=λu=>by
       by_cases H:j=i
       · subst H;rw[<-fQ univ _ (ß j),<-fQ univ (λk=>g k (u k)) (ß j),
           â rfl λk p=>show g k (u k)=w (u k) by simp[g,(Ñ p).1]]
         simp only[g,and_self,↓reduceIte];ring
       · rw[<-fQ univ _ (ß i),<-fQ (univ.erase i) _ (Ò ⟨H,ß j⟩),<-fQ univ (λk=>g k (u k)) (ß i),<-fQ (univ.erase i) _ (Ò ⟨H,ß j⟩),
           â rfl λk p=>show g k (u k)=w (u k) by simp[g,(Ñ p).1,(Ñ (Ñ p).2).1]]
         simp only[g,H,nU H,and_false,false_and,true_or,or_true,↓reduceIte];ring
     rw[á rfl λu _=>v u];dsimp only[Ω];rw[<-gD (t:=λ_:Ψ m=>U) (f:=g)]
     split_ifs with H
     · subst H;rw[<-fQ univ _ (ß j)];congr 1
       · exact á rfl λa _=>by simp[g]
       · rw[â rfl λk p=>show∑a∈U,g k a=S from á rfl λa _=>by simp[g,(Ñ p).1],ģ,iB (ß j),Ě,Ç]
     · exact kY (ß i) (by convert l using 1;exact á rfl λa _=>by simp[g,nU H])
    rw[á rfl λj _=>z j,sum_ite_eq' univ i,if_pos (ß i)]
  rw[á rfl λi _=>o i,ĥ,Ě,Ç,Ĝ];ring
 have h:∑a∈U,w a*(Y a-μ)^2<=S*G:=by
  have x:∑a∈U,w a*(Y a-μ)^2=(∑a∈U,w a*(Y a)^2)-S*μ^2:=by
    simp_rw[show∀a,w a*(Y a-μ)^2=w a*(Y a)^2-2*μ*(w a*Y a)+μ^2*w a from λa=>by ring]
    rw[gp,ĕ,<-Ē,<-Ē,q];change _-2*μ*(μ*S)+μ^2*S=_;ring
  rw[x,mul_div_cancel₀ _ e.ne'];nlinarith[í μ]
 have r:(b-m*μ)^2*∑u∈Ω.filter (λu=>b<∑i,Y (u i)),∏i,w (u i)<=
    ∑u∈Ω,(∏i,w (u i))*(∑i,(Y (u i)-μ))^2:=by
  rw[Ē]
  refine(ç λu y=> ?_).trans (Ú (gr _ _) λu y _=>
    ä (æ λi _=>d _ ((É y) i)) (í _))
  have γ:=(Ë y).2
  rw[show∑i:Ψ m,(Y (u i)-μ)=(∑i,Y (u i))-m*μ by rw[fN,ĥ,Ě,Ç,nsmul_eq_mul],ĩ]
  exact Ü (ê n.le (by linarith) 2) (æ λi _=>d _ ((É (Ë y).1) i))
 have s:(m:O)*(∑a∈U,w a*(Y a-μ)^2)*S^(m-1)<=(m:O)*G*S^m:=by
  rcases eq_or_ne m 0 with rfl | E; · simp
  refine(Û (Ü h (Á m)) (by positivity)).trans_eq ?_
  rw[show(m:O)*(S*G)*S^(m-1)=(m:O)*G*(S*S^(m-1)) by ring,<-pow_succ',l9 (ϰ E)]
 rw[ĸ,õ (sq_pos_of_pos n),ĩ];linarith
lemma ř {K l N:ℕ} (o:4<=l)
  (e:∀p:ℕ,p.Prime->p<=l->p∣K)
  (k j:ℕ->O) (d:∀n,0<=k n) (c:∀n,0<=j n)
  (h:∀a b,1<=a->a<=b->k b<=k a) (g:∀a b,1<=a->a<=b->j b<=j a):
  let U:=ŀ K N
  ∑ab∈(U×ˢ U).filter (λab=>¬Coprime ab.1 ab.2),(k ab.1/ab.1.totient)*(j ab.2/ab.2.totient)<=
    (2/(l:O))*(∑a∈U,k a/a.totient)*(∑b∈U,j b/b.totient):=by
 intro U
 set P:=(ϑ N).filter (λp=>l<p)
 have ι:(U×ˢ U).filter (λab=>¬Coprime ab.1 ab.2)⊆
    P.biUnion (λp=>(U.filter (λa=>p∣a))×ˢ (U.filter (λb=>p∣b))):=λab τ=>by
  obtain⟨κ,ξ⟩:=Ë τ;obtain⟨z,B⟩:=Ï κ
  obtain⟨p,q,β⟩:=gC ξ
  have r:=β.trans (Ä _ _);have ν:=β.trans (Å _ _)
  have⟨u,_,t⟩:=Ë z
  have ρ:l<p:=by by_contra hle;exact q.not_dvd_one (t.gcd_eq_one▸ς r (e p q (not_lt.mp hle)))
  exact mem_biUnion.mpr ⟨p,Ì ⟨Ö ⟨(Â (Í u).1 r).trans (Í u).2,q⟩,ρ⟩,Ð ⟨Ì ⟨z,r⟩,Ì ⟨B,ν⟩⟩⟩
 have s:∀p∈P,∀(f:ℕ->O),(∀n,0<=f n)->(∀a b,1<=a->a<=b->f b<=f a)->
    ∑a∈U.filter (λa=>p∣a),f a/a.totient<=(1/((p:O)-1))*∑a∈U,f a/a.totient:=λp δ f η σ=>by
  have q:=(Õ (Ë δ).1).2
  have ε:(U.filter (λa=>p∣a)).image (· /p)⊆U:=λm A=>by
    obtain⟨a,z,rfl⟩:=mem_image.mp A;obtain⟨y,r⟩:=Ë z
    obtain⟨u,w,t⟩:=Ë y;have φ:=Ă r
    exact Ì ⟨Î ⟨div_pos (Â (Í u).1 r) q.pos,(À a p).trans (Í u).2⟩,w.squarefree_of_dvd φ,t.coprime_dvd_left φ⟩
  have ζ:ĉ (· /p) (U.filter (λa=>p∣a):Set ℕ):=λco ω ce ψ θ=>by
    dsimp only at θ;rw[<-ë (Ë ω).2,<-ë (Ë ψ).2,θ]
  trans∑a∈U.filter (λa=>p∣a),(1/((p:O)-1))*(f (a/p)/(a/p).totient)
  · refine ç λa z=> ?_
    obtain⟨y,r⟩:=Ë z;obtain⟨u,w,_⟩:=Ë y
    have x:p*(a/p)=a:=ë r
    have α:(a.totient:O)=((p:O)-1)*(a/p).totient:=by
     have υ:a.totient=(p-1)*(a/p).totient:=by conv_lhs=>rw[<-x];rw[gf (ϕ (x.symm▸w)).1,gW q]
     rw[υ,ė,gl q.one_le,Ę]
    rw[α,one_div_mul_eq_div,div_div,mul_comm ((a/p).totient:O)]
    have γ:(2:O)<=p:=by exact_mod_cast q.two_le
    exact Ý (σ _ _ (div_pos (Â (Í u).1 r) q.pos) (À a p))
     (ä (by linarith) (Á _))
  · rw[<-Ē,<-gq (f:=λm:ℕ=>f m/m.totient) ζ]
    have γ:(2:O)<=p:=by exact_mod_cast q.two_le
    exact Ü (Ú ε λ_ _ _=>ã (η _) (Á _)) (ã þ (by linarith))
 have υ:∑ab∈(U×ˢ U).filter (λab=>¬Coprime ab.1 ab.2),(k ab.1/ab.1.totient)*(j ab.2/ab.2.totient)<=
    ∑p∈P,∑ab∈(U.filter (λa=>p∣a))×ˢ (U.filter (λb=>p∣b)),(k ab.1/ab.1.totient)*(j ab.2/ab.2.totient):=
  (Ú ι λ_ _ _=>ä (ã (d _) (Á _)) (ã (c _) (Á _))).trans
    (Ň P _ _ λ_=>ä (ã (d _) (Á _)) (ã (c _) (Á _)))
 have ci:∑p∈P,∑ab∈(U.filter (λa=>p∣a))×ˢ (U.filter (λb=>p∣b)),(k ab.1/ab.1.totient)*(j ab.2/ab.2.totient)<=
    (∑p∈P,(1:O)/((p:O)-1)^2)*(∑a∈U,k a/a.totient)*(∑b∈U,j b/b.totient):=by
  rw[ē,ē];refine ç λp δ=> ?_
  rw[je];dsimp only;rw[<-sum_mul_sum]
  have γ:(2:O)<=p:=by exact_mod_cast(Õ (Ë δ).1).2.two_le
  refine(é (s p δ k d h) (s p δ j c g)
    (å λ_ _=>ã (c _) (Á _))
    (ä (ã þ (by linarith)) (å λ_ _=>ã (d _) (Á _)))).trans_eq ?_
  rw[mul_mul_mul_comm,<-sq,one_div_pow];ring
 have v:∑p∈P,(1:O)/((p:O)-1)^2<=2/(l:O):=by
  have χ:=Ő l N 1 (by omega);simp only[Ę]at χ
  have cg:(4:O)<=l:=by exact_mod_cast o
  exact χ.trans (by rw[ô (by linarith) (by linarith)];linarith)
 exact υ.trans (ci.trans (Û (Û v
  (å λ_ _=>ã (d _) (Á _))) (å λ_ _=>ã (c _) (Á _))))
lemma Ἅ {K o N m:ℕ} (q:4<=o)
  (l:∀p:ℕ,p.Prime->p<=o->p∣K)
  (c:ℕ->O) (d:∀n,0<=c n) (e:∀a b,1<=a->a<=b->c b<=c a):
  let U:=ŀ K N
  let Ω:=Æ (λ_:Ψ m=>U)
  ∑u∈Ω.filter (λu=>¬c0 (∏i,u i)),∏i,(c (u i)/(u i).totient)<=
    (2*(m:O)^2/(o:O))*(∑n∈U,c n/n.totient)^m:=by
 intro U Ω
 set S:=∑n∈U,c n/n.totient
 have ι:0<=S:=å λ_ _=>ã (d _) (Á _)
 set r:=(univ:Ξ (Ψ m×Ψ m)).filter (λs=>s.1≠s.2)
 have ν:Ω.filter (λu=>¬c0 (∏i,u i))⊆
    r.biUnion (λs=>Ω.filter (λu=>¬Coprime (u s.1) (u s.2))):=λu τ=>by
  obtain⟨γ,z⟩:=Ë τ;have w:=É γ
  rw[Ľ univ u (λi _=>(Í (Ë (w i)).1).1)]at z;push Not at z
  obtain⟨i,_,j,_,θ,β⟩:=z (λi _=>(Ë (w i)).2.1)
  exact mem_biUnion.mpr ⟨(i,j),Ì ⟨ß _,θ⟩,Ì ⟨γ,β⟩⟩
 have y:∀s∈r,∑u∈Ω.filter (λu=>¬Coprime (u s.1) (u s.2)),∏k,(c (u k)/(u k).totient)<=(2/(o:O))*S^m:=λs θ=>by
  have α:s.1≠s.2:=(Ë θ).2
  let η:={k:Ψ m//k≠s.1/\k≠s.2};let σ:=Æ (λ_:η=>U)
  have ζ:fE η=m-2:=by
    have:fE η=((univ.erase s.1).erase s.2).card:=by
     rw[<-pk];exact pF
       ⟨λx=>⟨x.1,Ò ⟨x.2.2,Ò ⟨x.2.1,ß _⟩⟩⟩,
        λx=>⟨x.1,(Ñ (Ñ x.2).2).1,(Ñ x.2).1⟩,λ_=>rfl,λ_=>rfl⟩
    rw[this,iB (Ò ⟨α.symm,ß _⟩),iB (ß _),Ě,Ç];omega
  have ω:2<=m:=by
    simpa using nQ (λb:Bool=>if b then s.1 else s.2) (λa b ξ=>by cases a<;>cases b<;>simp_all[α.symm])
  have δ:∑u∈Ω.filter (λu=>¬Coprime (u s.1) (u s.2)),∏k,(c (u k)/(u k).totient)=
     (∑κ∈(U×ˢ U).filter (λκ=>¬Coprime κ.1 κ.2),(c κ.1/κ.1.totient)*(c κ.2/κ.2.totient))*
     ∑v∈σ,∏k:η,(c (v k)/(v k).totient):=by
    rw[ē];simp_rw[Ē,<-mQ]
    refine lX (λu=>((u s.1,u s.2),λk:η=>u k.1))
     (λx k=>if ρ:k=s.1 then x.1.1 else if h2:k=s.2 then x.1.2 else x.2 ⟨k,ρ,h2⟩) ?_ ?_ ?_ ?_ ?_
    ·intro u τ;obtain⟨γ,β⟩:=Ë τ;have w:=É γ
     exact Ð ⟨Ì ⟨Ð ⟨w _,w _⟩,β⟩,Ê λk=>w k.1⟩
    ·intro x χ;obtain⟨ξ,ψ⟩:=Ï χ;obtain⟨υ,β⟩:=Ë ξ;obtain⟨B,A⟩:=Ï υ
     refine Ì ⟨Ê λk=> ?_,by simp[α.symm,β]⟩
     split_ifs<;>[exact B;exact A;exact É ψ _]
    ·intro u _;funext k;dsimp only;split_ifs with ρ h2;rw[ρ];rw[h2];rfl
    ·intro x _;exact iJ (iJ (by simp) (by simp[α.symm])) (funext λk=>by dsimp only;simp[k.2.1,k.2.2])
    ·intro u _
     rw[<-fQ univ _ (ß s.1),<-fQ (univ.erase s.1) _ (Ò ⟨α.symm,ß s.2⟩),<-Ĩ]
     congr 1;exact oh (λk φ=>(⟨k,(Ñ (Ñ φ).2).1,(Ñ φ).1⟩:η))
       (λ_ _=>ß _) (λ_ _ _ _ h=>Ć kd h) (λk _=>⟨k.1,Ò ⟨k.2.2,Ò ⟨k.2.1,ß _⟩⟩,rfl⟩) (λ_ _=>rfl)
  rw[δ,show∑v∈σ,∏k:η,(c (v k)/(v k).totient)=S^(m-2) by
    dsimp only[σ];rw[<-gD (t:=λ_:η=>U) (f:=λ_ n=>c n/(n.totient:O)),ģ,Ě,ζ]]
  refine(Û (ř (N:=N) q l c c d d e e) (î ι _)).trans_eq ?_
  rw[show(2/(o:O))*S*S*S^(m-2)=(2/(o:O))*(S^2*S^(m-2)) by ring,<-pow_add,show 2+(m-2)=m by omega]
 have ρ:∑u∈Ω.filter (λu=>¬c0 (∏i,u i)),∏k,(c (u k)/(u k).totient)<=
    ∑s∈r,∑u∈Ω.filter (λu=>¬Coprime (u s.1) (u s.2)),∏k,(c (u k)/(u k).totient):=
  (Ú ν λ_ _ _=>æ λ_ _=>ã (d _) (Á _)).trans
    (Ň r _ _ λ_=>æ λ_ _=>ã (d _) (Á _))
 have ε:(r.card:O)<=(m:O)^2:=by
  have:r.card<=(univ:Ξ (Ψ m×Ψ m)).card:=iC _ _
  simp only[Ě,card_prod,Ç]at this
  exact_mod_cast(by simpa[sq]using this:r.card<=m^2)
 exact(ρ.trans ((ç y).trans_eq (by rw[ĥ,Ĝ]))).trans
  ((Û ε (by positivity)).trans_eq (by ring))
structure Ŏ (K:ℕ)where
 f:ℕ->O
 g:ℕ->O
 f1:f 1=1
 g1:g 1=1
 fpos:∀n,c0 n->n.Coprime K->0<f n
 gpos:∀n,c0 n->n.Coprime K->0<g n
 fmul:∀a b,c0 (a*b)->(a*b).Coprime K->f (a*b)=f a*f b
 gmul:∀a b,c0 (a*b)->(a*b).Coprime K->g (a*b)=g a*g b
 fg:∀n,c0 n->n.Coprime K->f n=∑u∈n.divisors,g u
lemma Ŏ.ἣ {ι:Type*} {K:ℕ} (M:Ŏ K) (s:Ξ ι) (d:ι->ℕ)
  (c:c0 (∏i∈s,d i)) (b:(∏i∈s,d i).Coprime K):M.f (∏i∈s,d i)=∏i∈s,M.f (d i):=by
 induction s using È with
 | empty=>simp[M.f1]
 | @insert a t ha ih=>rw[prod_insert ha]at c b⊢;rw[M.fmul _ _ c b,prod_insert ha,ih (ϕ c).2.2 (Nat.coprime_mul_iff_left.mp b).2]
lemma Ŏ.Ἕ {ι:Type*} {K:ℕ} (M:Ŏ K) (s:Ξ ι) (d:ι->ℕ)
  (c:c0 (∏i∈s,d i)) (b:(∏i∈s,d i).Coprime K):M.g (∏i∈s,d i)=∏i∈s,M.g (d i):=by
 induction s using È with
 | empty=>simp[M.g1]
 | @insert a t ha ih=>rw[prod_insert ha]at c b⊢;rw[M.gmul _ _ c b,prod_insert ha,ih (ϕ c).2.2 (Nat.coprime_mul_iff_left.mp b).2]
def Ŀ (ι:Type*) [Fintype ι] (K R:ℕ):Ξ (ι->ℕ):=(Æ (λ_:ι=>Icc 1 R)).filter (λd=>c0 (∏i,d i)/\(∏i,d i).Coprime K/\∏i,d i<=R)
lemma ļ {ι:Type*} [Fintype ι] {K R:ℕ} {d:ι->ℕ} (a:d∈Ŀ ι K R):(∀i,1<=d i)/\c0 (∏i,d i)/\(∏i,d i).Coprime K/\∏i,d i<=R:=by
 obtain⟨e,c,b,f⟩:=Ë a
 exact⟨λi=>(Í (É e i)).1,c,b,f⟩
lemma Ŕ {ι:Type*} [Fintype ι] {K R:ℕ} {v d:ι->ℕ}
  (b:v∈Ŀ ι K R) (a:∀i,1<=d i/\d i∣v i):d∈Ŀ ι K R:=by
 obtain⟨k,g,f,h⟩:=ļ b
 have c:(∏i,d i)∣(∏i,v i):=ù _ _ λi _=>(a i).2
 have e:∏i,d i<=R:=(Â (fM λi _=>k i) c).trans h
 exact Ì ⟨Ê λi=>Î ⟨(a i).1,
  (Â (fM λj _=>(a j).1) (à d (ß i))).trans e⟩,g.squarefree_of_dvd c,f.coprime_dvd_left c,e⟩
def Ļ {r:ℕ} (i₀:Ψ r) (d:{i:Ψ r//i≠i₀}->ℕ) (w0:ℕ):Ψ r->ℕ:=
 λi=>if h:i=i₀ then w0 else d ⟨i,h⟩
lemma Ł {r:ℕ} (a:Ψ r) (d:{i:Ψ r//i≠a}->ℕ) (b:ℕ): ∏i:Ψ r,Ļ a d b i=b*∏i:{i:Ψ r//i≠a},d i:=by
 rw[<-fQ univ _ (ß a)];congr 1
 ·simp[Ļ]
 ·exact oh (λi c=>(⟨i,(Ñ c).1⟩:{i:Ψ r//i≠a})) (λ_ _=>ß _)
    (λ_ _ _ _ h=>Ć kd h) (λi _=>⟨i.1,Ò ⟨i.2,ß _⟩,rfl⟩)
    (λi c=>by simp[Ļ,(Ñ c).1])
lemma ŋ {r:ℕ} (a:Ψ r):fE {i:Ψ r//i≠a}=r-1:=by
 simp[j3]
lemma œ {ι:Type*} (s:Ξ ι) (f:ι->ℕ) (m:ℕ)
  (c:∀i∈s,∀j∈s,i≠j->Coprime (f i) (f j)) (b:∀i∈s,f i∣m):(∏i∈s,f i)∣m:=by
 induction s using È with
 | empty=>simp
 | @insert a t ha ih=>
  rw[prod_insert ha]
  exact(ü λj d=>c a (Ù _ _) j (Ø d) (λe=>ha (e▸d))).mul_dvd_of_dvd_of_dvd
    (b a (Ù _ _)) (ih (λi h j d g=>c i (Ø h) j (Ø d) g) λi h=>b i (Ø h))
lemma Ŝ {n:ℕ} (a:c0 n):(Θ n:O)^2=1:=by
 rw[Γ a];push_cast;simp[<-pow_mul]
lemma ū {ι α:Type*} [Fintype ι] [ć ι] [CommMonoid α] (co:ι×ι->α): ∏p:ι×ι,co p=(∏i,co (i,i))*∏p∈univ.filter (λp:ι×ι=>p.1≠p.2),co p:=by
 rw[<-gs univ (λp:ι×ι=>p.1=p.2) co];congr 1
 symm;exact prod_nbij (λi=>(i,i)) (λ_ _=>by simp) (λ_ _ _ _ h=>(Prod.mk.inj h).1)
  (λp a=>by simp only[mem_coe,đ,ß,ĵ]at a;exact⟨p.1,mem_coe.mpr (ß _),iJ rfl a⟩)
  (λ_ _=>rfl)
lemma ŕ {ι:Type*} [Fintype ι] [ć ι] {K R:ℕ}
  {v u:ι->ℕ} (f:v∈Ŀ ι K R) (c:u∈Ŀ ι K R) (b:∀i,v i∣u i) (co:ℕ->O):
  ∑d∈(Ŀ ι K R).filter (λd=>(∀i,v i∣d i)/\(∀i,d i∣u i)),co (∏i,d i/v i)=
    ∑k∈(∏i,u i/v i).divisors,co k:=by
 obtain⟨m,_,_,_⟩:=ļ f;obtain⟨z,y,_,_⟩:=ļ c
 let q:ι->ℕ:=λi=>u i/v i
 have g:∀i,v i*q i=u i:=λi=>ë (b i)
 have r:(∏i,v i)*(∏i,q i)=∏i,u i:=by rw[<-ī];exact â rfl λi _=>g i
 have l:=(ϕ (r.symm▸y)).2.2
 have h:=(Ľ univ q λi _=>div_pos (Â (z i) (b i)) (m i)).mp l
 refine lP (λd=>∏i,d i/v i) ?_ ?_ ?_ (λ_ _=>rfl)
 ·intro d τ;obtain⟨_,n,o⟩:=Ë τ
  exact mem_divisors.mpr ⟨ù _ _ λi _=>kg (n i) (o i),l.ne_zero⟩
 ·intro ν ρ κ ξ β;dsimp only at β
  obtain⟨_,x,δ⟩:=Ë ρ;obtain⟨_,w,γ⟩:=Ë ξ
  funext i
  have p:∀d:ι->ℕ,(∀j,v j∣d j)->(∀j,d j∣u j)->d i/v i=jc (∏j,d j/v j) (q i):=λd n o=>by
    rw[<-fQ univ (λj=>d j/v j) (ß i),ĩ,
     (û λj ζ=>(h.2 j (ß _) i (ß _) (Ñ ζ).1).coprime_dvd_left (kg (n j) (o j))).gcd_mul_left_cancel,nR (kg (n i) (o i))]
  have η:ν i/v i=κ i/v i:=by rw[p ν x δ,p κ w γ,β]
  rw[<-ë (x i),<-ë (w i),η]
 ·intro k σ;obtain⟨ε,_⟩:=mem_divisors.mp σ
  let d:ι->ℕ:=λi=>v i*jc k (q i)
  have θ:d∈Ŀ ι K R:=Ŕ c λi=>⟨gN (m i) (Nat.gcd_pos_of_pos_right _ (div_pos (Â (z i) (b i)) (m i))),g i▸mul_dvd_mul_left (v i) (Å _ _)⟩
  refine⟨d,mem_coe.mpr (Ì ⟨θ,λi=>ą _ _,λi=>g i▸mul_dvd_mul_left _ (Å _ _)⟩),?_⟩
  dsimp only;rw[â rfl λi _=>Đ _ (m i)]
  have α:∀s:Ξ ι,∏i∈s,jc k (q i)=jc k (∏i∈s,q i):=λs=>by
    induction s using È with
    | empty=>simp
    | @insert a t ha ih=>rw[prod_insert ha,prod_insert ha,ih,(ü λj ζ=>h.2 a (ß _) j (ß _) (λe=>ha (e▸ζ))).gcd_mul]
  exact(α univ).trans (nR ε)
lemma Ἆ {ι:Type*} [Fintype ι] [ć ι]
  {K R:ℕ} (M:Ŏ K) (a:(ι->ℕ)->O):
  let S:=Ŀ ι K R
  let y:(ι->ℕ)->O:=λv=>
    (Θ (∏i,v i):O)*M.g (∏i,v i)* ∑d∈S.filter (λd=>∀i,v i∣d i),a d/M.f (∏i,d i)
  let G:(ι×ι->ℕ)->(ι->ℕ):=λt i=>∏j,t (i,j)
  let H:(ι×ι->ℕ)->(ι->ℕ):=λt j=>∏i,t (i,j)
  let offDiag:Ξ (ι×ι):=univ.filter (λp:ι×ι=>p.1≠p.2)
  (∑d∈S,∑e∈S,if(∀i j:ι,i≠j->Coprime (d i) (e j))then
     a d*a e/M.f (∏i,fG (d i) (e i))else 0)=
    ∑t∈(Ŀ (ι×ι) K R).filter (λt=>G t∈S/\H t∈S),
     (1/∏i,M.g (t (i,i)))*(∏p∈offDiag,(Θ (t p):O)/(M.g (t p))^2)*y (G t)*y (H t):=by
 intro S y G H offDiag
 set h:=Ŀ (ι×ι) K R
 have l:∀t:ι×ι->ℕ,∏p:ι×ι,t p=∏i,G t i:=λt=>oR t
 have δ:∀t:ι×ι->ℕ,∏p:ι×ι,t p=∏j,H t j:=λt=>nS t
 have J:∀d∈S,∀e∈S,(if(∀i j:ι,i≠j->Coprime (d i) (e j))then a d*a e/M.f (∏i,fG (d i) (e i))else 0)=
    ∑t∈h.filter (λt=>(∀i,G t i∣d i)/\(∀j,H t j∣e j)),
     (∏i,M.g (t (i,i)))*(∏p∈offDiag,(Θ (t p):O))*(a d/M.f (∏i,d i))*(a e/M.f (∏i,e i)):=λd T e P=>by
  obtain⟨q,m,c,bN⟩:=ļ T;obtain⟨B,β,z,_⟩:=ļ P
  let ψ:=Æ (λp:ι×ι=>(jc (d p.1) (e p.2)).divisors)
  have h5:ψ=h.filter (λt=>(∀i,G t i∣d i)/\(∀j,H t j∣e j)):=by
    ext t;simp only[ψ,h,Ŀ,ě,đ,ġ,mP,Nat.dvd_gcd_iff]
    constructor
    ·intro ρ
     have ω:=(Ľ univ e (λj _=>B j)).mp β
     have A:=(Ľ univ d (λi _=>q i)).mp m
     have θ:∀i,G t i∣d i:=λi=>œ univ _ _
       (λD _ c5 _ o=>((ω.2 D (ß _) c5 (ß _) o).coprime_dvd_left (ρ (i,D)).1.2).coprime_dvd_right (ρ (i,c5)).1.2) λj _=>(ρ (i,j)).1.1
     have χ:∀j,H t j∣e j:=λj=>œ univ _ _
       (λi₁ _ i₂ _ o=>((A.2 i₁ (ß _) i₂ (ß _) o).coprime_dvd_left (ρ (i₁,j)).1.1).coprime_dvd_right (ρ (i₂,j)).1.1) λi _=>(ρ (i,j)).1.2
     have w:(∏p,t p)∣(∏i,d i):=(l t).symm▸ù _ _ λi _=>θ i
     have co:0<∏i,d i:=fM λi _=>q i
     exact⟨⟨λp=>⟨ly (ρ p).1.1 (q p.1),(Â (q p.1) (ρ p).1.1).trans ((Â co (à d (ß p.1))).trans bN)⟩,m.squarefree_of_dvd w,c.coprime_dvd_left w,(Â co w).trans bN⟩,θ,χ⟩
    ·rintro⟨_,θ,χ⟩ p
     exact⟨⟨(à (λj=>t (p.1,j)) (ß p.2)).trans (θ p.1),
       (à (λi=>t (i,p.2)) (ß p.1)).trans (χ p.2)⟩,(i7 _ (q p.1)).ne'⟩
  have U:∑t∈ψ,(∏i,M.g (t (i,i)))*(∏p∈offDiag,(Θ (t p):O))=
     if∀i j:ι,i≠j->Coprime (d i) (e j)then∏i,M.f (jc (d i) (e i))else 0:=by
    rw[á rfl λt _=>show(∏i,M.g (t (i,i)))*(∏p∈offDiag,(Θ (t p):O))=
     ∏p:ι×ι,if p.1=p.2 then M.g (t p)else(Θ (t p):O) by
       rw[ū];congr 1
       · exact â rfl λ_ _=>by simp
       · exact â rfl λp W=>by simp[(Ë W).2],
     <-gD (t:=λp:ι×ι=>(jc (d p.1) (e p.2)).divisors) (f:=λp u=>if p.1=p.2 then M.g u else(Θ u:O)),ū]
    rw[prod_congr (s₁:=univ) rfl λi _=>show(∑u∈(jc (d i) (e i)).divisors,if(i,i).1=(i,i).2 then M.g u else(Θ u:O))=M.f (jc (d i) (e i)) by
       simp only[↓reduceIte];have w:=(Ä (d i) (e i)).trans (à d (ß i))
       exact(M.fg _ (m.squarefree_of_dvd w) (c.coprime_dvd_left w)).symm]
    rw[prod_congr (s₁:=offDiag) rfl λp W=>show(∑u∈(jc (d p.1) (e p.2)).divisors,if p.1=p.2 then M.g u else(Θ u:O))=
       if Coprime (d p.1) (e p.2)then 1 else 0 by simp only[(Ë W).2,↓reduceIte];exact Œ _]
    by_cases E:∀i j:ι,i≠j->Coprime (d i) (e j)
    ·rw[if_pos E,prod_eq_one λp W=>if_pos (E p.1 p.2 (Ë W).2),Ğ]
    ·rw[if_neg E];push Not at E;obtain⟨i,j,o,h8⟩:=E
     rw[kY (Ì ⟨ß (i,j),o⟩) (if_neg h8),ğ]
  rw[<-h5,<-ē,<-ē,U];split_ifs with E
  · have b:(∏i,M.f (jc (d i) (e i)))*M.f (∏i,fG (d i) (e i))=M.f (∏i,d i)*M.f (∏i,e i):=by
     have A:=(Ľ univ d λk _=>q k).mp m
     have ω:=(Ľ univ e λk _=>B k).mp β
     have σ:c0 (∏i,fG (d i) (e i)):=
       (Ľ univ (λi=>fG (d i) (e i)) λi _=>pL (q i) (B i)).mpr
         ⟨λi _=>by
           rw[Ĺ];intro s bM k6
           have Q:d i≠0:=by have:=q i;omega
           have as:e i≠0:=by have:=B i;omega
           have ci:=(bM.pow_dvd_iff_le_factorization (jH Q as)).mp (by rwa[sq])
           rw[lz Q as]at ci
           have hl:∀{n:ℕ},n≠0->c0 n->n.factorization s<=1:=λhn h7=>by
            by_contra X;exact bM.not_isUnit (h7 s (by rw[<-sq];exact(bM.pow_dvd_iff_le_factorization hn).mpr (by omega)))
           have:=hl Q (A.1 i (ß _));have:=hl as (ω.1 i (ß _))
           change max ((d i).factorization s) ((e i).factorization s)≥2 at ci;omega,
         λi _ j _ o=>((((A.2 i (ß _) j (ß _) o).mul_right (E i j o)).coprime_dvd_right (Ã _ _)).mul_left
           (((E j i o.symm).symm.mul_right (ω.2 i (ß _) j (ß _) o)).coprime_dvd_right (Ã _ _))).coprime_dvd_left (Ã _ _)⟩
     have κ:(∏i,fG (d i) (e i)).Coprime K:=û λi _=>
       ((c.coprime_dvd_left (à d (ß i))).mul_left (z.coprime_dvd_left (à e (ß i)))).coprime_dvd_left (Ã _ _)
     rw[M.ἣ univ _ σ κ,M.ἣ univ d m c,M.ἣ univ e β z,<-ī,<-ī]
     refine â rfl λi _=> ?_
     have cg:=m.squarefree_of_dvd (à d (ß i));have N:=β.squarefree_of_dvd (à e (ß i))
     have φ:=c.coprime_dvd_left (à d (ß i));have ce:=z.coprime_dvd_left (à e (ß i))
     set r:=jc (d i) (e i);set ξ:=d i/r;set ν:=e i/r
     have α:r*ξ=d i:=ë (Ä _ _)
     have ε:r*ν=e i:=ë (Å _ _)
     have υ:fG (d i) (e i)=r*(ξ*ν):=
       j7 (i7 (e i) (q i)) (by
         have hm:r*fG (d i) (e i)=d i*e i:=Nat.gcd_mul_lcm (d i) (e i)
         change r*fG (d i) (e i)=r*(r*(ξ*ν));rw[hm,<-α,<-ε];ring)
     have η:c0 (ξ*ν):=Nat.squarefree_mul_iff.mpr
       ⟨Nat.coprime_div_gcd_div_gcd (i7 _ (q i)),cg.squarefree_of_dvd (α▸Ą _ _),N.squarefree_of_dvd (ε▸Ą _ _)⟩
     have x:(ξ*ν).Coprime K:=(φ.coprime_dvd_left (α▸Ą _ _)).mul_left (ce.coprime_dvd_left (ε▸Ą _ _))
     have τ:c0 (r*(ξ*ν)):=Nat.squarefree_mul_iff.mpr
       ⟨(ϕ (α.symm▸cg)).1.mul_right (ϕ (ε.symm▸N)).1,cg.squarefree_of_dvd (α▸ą _ _),η⟩
     rw[υ,M.fmul _ _ τ ((φ.coprime_dvd_left (α▸ą _ _)).mul_left x),M.fmul _ _ η x,<-α,<-ε,M.fmul _ _ (α.symm▸cg) (α.symm▸φ),M.fmul _ _ (ε.symm▸N) (ε.symm▸ce)];ring
    have h4:=(M.fpos _ m c).ne';have h3:=(M.fpos _ β z).ne'
    have L:M.f (∏i,fG (d i) (e i))≠0:=λh0=>mul_ne_zero h4 h3 (by rw[h0,ğ]at b;exact b.symm)
    field_simp[h4,h3,L];linear_combination a d*a e*b.symm
  · simp
 rw[á rfl λd T=>á rfl λe P=>J d T e P]
 trans∑t∈h,∑d∈S,∑e∈S,if(∀i,G t i∣d i)/\(∀j,H t j∣e j)then
     (∏i,M.g (t (i,i)))*(∏p∈offDiag,(Θ (t p):O))*(a d/M.f (∏i,d i))*(a e/M.f (∏i,e i))else 0
 ·simp_rw[Ĕ];simp_rw[jK (s:=S) (t:=h)]
 trans∑t∈h.filter (λt=>G t∈S/\H t∈S),
    (∏i,M.g (t (i,i)))*(∏p∈offDiag,(Θ (t p):O))*(∑d∈S.filter (λd=>∀i,G t i∣d i),a d/M.f (∏i,d i))*
     (∑e∈S.filter (λe=>∀j,H t j∣e j),a e/M.f (∏i,e i))
 ·rw[Ĕ];refine á rfl λt ρ=> ?_
  obtain⟨cc,_,_,_⟩:=ļ ρ
  by_cases C:G t∈S/\H t∈S
  · rw[if_pos C,Ĕ,Ĕ,Ĩ,ē,Ē]
    refine á rfl λd _=>by rw[<-Ĩ,Ē];exact á rfl λe _=>by by_cases T:∀i,G t i∣d i<;>by_cases P:∀j,H t j∣e j<;>simp[T,P]
  · rw[if_neg C];refine sum_eq_zero λd T=>sum_eq_zero λe P=>if_neg λ ⟨h1,h2⟩=>C
     ⟨Ŕ T λi=>⟨ϰ (prod_ne_zero_iff.mpr λj _=>by have:=cc (i,j);omega),h1 i⟩,
      Ŕ P λj=>⟨ϰ (prod_ne_zero_iff.mpr λi _=>by have:=cc (i,j);omega),h2 j⟩⟩
 refine á rfl λt ρ=> ?_
 obtain⟨_,ζ,γ,_⟩:=ļ (Ë ρ).1
 have X:M.g (∏p,t p)=(∏i,M.g (t (i,i)))*∏p∈offDiag,M.g (t p):=by rw[M.Ἕ univ t ζ γ,ū]
 have Z:∏i,M.g (t (i,i))≠0:=prod_ne_zero_iff.mpr λi _=>(M.gpos _ (ζ.squarefree_of_dvd (à t (ß (i,i)))) (γ.coprime_dvd_left (à t (ß (i,i))))).ne'
 have Y:∏p∈offDiag,M.g (t p)≠0:=prod_ne_zero_iff.mpr λp _=>(M.gpos _ (ζ.squarefree_of_dvd (à t (ß p))) (γ.coprime_dvd_left (à t (ß p)))).ne'
 dsimp only[y];rw[<-l t,<-δ t,X,Ĭ,ĭ]
 set S1:=∑d∈S.filter (λd=>∀i,G t i∣d i),a d/M.f (∏i,d i)
 set S2:=∑e∈S.filter (λe=>∀j,H t j∣e j),a e/M.f (∏i,e i)
 have h1:(Θ (∏p,t p):O)*((∏i,M.g (t (i,i)))*∏p∈offDiag,M.g (t p))*S1*((Θ (∏p,t p):O)*((∏i,M.g (t (i,i)))*∏p∈offDiag,M.g (t p))*S2)=
    (∏i,M.g (t (i,i)))^2*(∏p∈offDiag,M.g (t p))^2*S1*S2:=by
  linear_combination (∏i,M.g (t (i,i)))^2*(∏p∈offDiag,M.g (t p))^2*S1*S2*Ŝ ζ
 rw[mul_assoc _ ((Θ (∏p,t p):O)*_*S1),h1];field_simp[Z,Y]
lemma Š {ι:Type*} [Fintype ι] [ć ι]
  {K R:ℕ} (r:1<=R) (M:Ŏ K) (c Y:(ι->ℕ)->O)
  (b:O) (o:0<=b)
  (m:∀u∈Ŀ ι K R,0<=Y u)
  (a:∀u∈Ŀ ι K R,∀v∈Ŀ ι K R,(∀i,u i∣v i)->Y v<=Y u)
  (l:∀v∈Ŀ ι K R,
    |(Θ (∏i,v i):O)*M.g (∏i,v i)* ∑d∈(Ŀ ι K R).filter (λd=>∀i,v i∣d i),c d/M.f (∏i,d i)| <=b*Y v):
  let S:=Ŀ ι K R
  let y:(ι->ℕ)->O:=λv=>
    (Θ (∏i,v i):O)*M.g (∏i,v i)* ∑d∈S.filter (λd=>∀i,v i∣d i),c d/M.f (∏i,d i)
  |(∑d∈S,∑e∈S,if(∀i j:ι,i≠j->Coprime (d i) (e j))then
     c d*c e/M.f (∏i,fG (d i) (e i))else 0)- ∑u∈S,(y u)^2/M.g (∏i,u i)| <=
    b^2*((∑n∈ŀ K R,(1:O)/(M.g n)^2)^(fE ι*(fE ι-1))-1)* ∑u∈S,(Y u)^2/M.g (∏i,u i):=by
 intro S y
 set ψ:=Ŀ (ι×ι) K R
 set z:(ι×ι->ℕ)->(ι->ℕ):=λt i=>∏j,t (i,j)
 set δ:(ι×ι->ℕ)->(ι->ℕ):=λt j=>∏i,t (i,j)
 set w:Ξ (ι×ι):=univ.filter (λp:ι×ι=>p.1≠p.2)
 rw[Ἆ M c]
 set κ:=ψ.filter (λt=>z t∈S/\δ t∈S)
 set θ:=κ.filter (λt=>¬∀p∈w,t p=1)
 have Q:∑t∈κ.filter (λt=>∀p∈w,t p=1),(1/∏i,M.g (t (i,i)))*(∏p∈w,(Θ (t p):O)/(M.g (t p))^2)*y (z t)*y (δ t)=
    ∑u∈S,(y u)^2/M.g (∏i,u i):=by
  symm;refine lP (λu p=>if p.1=p.2 then u p.1 else 1) ?_ ?_ ?_ ?_
  · intro u W;obtain⟨cc,α,x,ci⟩:=ļ W
    have P:∏p:ι×ι,(if p.1=p.2 then u p.1 else 1)=∏i,u i:=by rw[ū,prod_eq_one λp A=>if_neg (Ë A).2];simp
    refine Ì ⟨Ì ⟨?_,by simpa[z]using W,by simpa[δ]using W⟩,λp A=>if_neg (Ë A).2⟩
    simp only[ψ,Ŀ,đ,ě]
    refine⟨λp=> ?_,P.symm▸α,P.symm▸x,P.symm▸ci⟩
    split_ifs;exact Î ⟨cc _,(Â (fM λk _=>cc k) (à u (ß _))).trans ci⟩;exact Î ⟨le_rfl,r⟩
  · intro _ _ _ _ cg;funext i;simpa using congrFun cg (i,i)
  · intro t bN;obtain⟨as,τ⟩:=Ë bN;obtain⟨_,β,_⟩:=Ë as
    have ρ:z t=λi=>t (i,i):=funext λi=>by
     dsimp only[z];rw[<-fQ univ _ (ß i),prod_eq_one λj hj=>τ (i,j) (Ì ⟨ß _,(Ñ hj).1.symm⟩),Ğ]
    refine⟨λi=>t (i,i),mem_coe.mpr (ρ▸β),funext λp=> ?_⟩
    dsimp only;by_cases h:p.1=p.2
    ·rw[if_pos h,<-p6 p,h]
    ·rw[if_neg h,τ p (Ì ⟨ß _,h⟩)]
  · intro u W;obtain⟨_,α,x,_⟩:=ļ W
    have ho:∏p∈w,(Θ (if p.1=p.2 then u p.1 else 1):O)/(M.g (if p.1=p.2 then u p.1 else 1))^2=1:=
     prod_eq_one λp A=>by simp[(Ë A).2,M.g1]
    dsimp only[z,δ];simp only[prod_ite_eq,prod_ite_eq',ß,↓reduceIte,ho,M.Ἕ univ u α x];ring
 rw[<-ý κ (λt=>∀p∈w,t p=1),Q,add_sub_cancel_left]
 let H (t:ι×ι->ℕ) (i:ι):=t (i,i);let G (t:ι×ι->ℕ) (p:w):=t p.1
 let ω:=(Æ (λ_:w=>ŀ K R)).erase (λ_=>1)
 have υ:∀t∈θ,(H t,G t)∈S×ˢ ω:=λt bN=>by
  obtain⟨as,Z⟩:=Ë bN;obtain⟨N,β,_⟩:=Ë as;obtain⟨J,ξ,L,X⟩:=ļ N
  exact Ð ⟨Ŕ β λi=>⟨J (i,i),à (λj=>t (i,j)) (ß i)⟩,
    Ò ⟨λh1=>Z λp A=>congrFun h1 ⟨p,A⟩,Ê λp=>Ì
     ⟨Î ⟨J p.1,(Â (fM λq _=>J q) (à t (ß p.1))).trans X⟩,ξ.squarefree_of_dvd (à t (ß p.1)),L.coprime_dvd_left (à t (ß p.1))⟩⟩⟩
 have h0:ĉ (λt=>(H t,G t)) (θ:Set _):=λ_ _ _ _ cg=>funext λp=>by
  by_cases h:p.1=p.2
  · rw[<-p6 p,h];exact congrFun (Ć kD cg) p.2
  · exact congrFun (Ć mH cg) ⟨p,Ì ⟨ß _,h⟩⟩
 let co:(ι->ℕ)×(w->ℕ)->O:=λU=>(b^2*(Y U.1)^2/M.g (∏i,U.1 i))*∏p:w,(1:O)/(M.g (U.2 p))^2
 have ν:∀t∈θ,|(1/∏i,M.g (t (i,i)))*(∏p∈w,(Θ (t p):O)/(M.g (t p))^2)*y (z t)*y (δ t)| <=co (H t,G t):=λt bN=>by
  obtain⟨N,β,χ⟩:=Ë (Ë bN).1;obtain⟨_,ξ,_,_⟩:=ļ N
  have B:H t∈S:=(Ï (υ t bN)).1;obtain⟨_,α,x,_⟩:=ļ B
  have ε:|∏p∈w,(Θ (t p):O)/(M.g (t p))^2| <=∏p:w,(1:O)/(M.g (G t p))^2:=by
    rw[abs_prod,lQ,<-nH w]
    refine è (λ_ _=>ï _) λp _=> ?_
    rw[ħ,ÿ (í (M.g (t p.1))),Γ (ξ.squarefree_of_dvd (à t (ß p.1)))]
    push_cast;simp[G]
  have γ:0<∏i,M.g (t (i,i)):=by rw[<-M.Ἕ univ (H t) α x];exact M.gpos _ α x
  have h2:=(l _ β).trans (Ü (a _ B _ β λi=>à (λj=>t (i,j)) (ß i)) o)
  have h3:=(l _ χ).trans (Ü (a _ B _ χ λj=>à (λi=>t (i,j)) (ß j)) o)
  have σ:|y (z t)*y (δ t)| <=b^2*(Y (H t))^2:=by
    rw[Ħ];exact(é h2 h3 (ï _) (ä o (m _ B))).trans_eq (by ring)
  rw[mul_assoc _ (y (z t)),Ħ,Ħ,abs_of_pos (one_div_pos.mpr γ)]
  refine(é (Ü ε (one_div_pos.mpr γ).le) σ (ï _)
    (ä (one_div_pos.mpr γ).le (æ λ_ _=>by positivity))).trans_eq ?_
  dsimp only[co];rw[<-M.Ἕ univ (H t) α x];ring
 have η:∑v∈ω,∏p:w,(1:O)/(M.g (v p))^2=
    (∑n∈ŀ K R,(1:O)/(M.g n)^2)^(fE ι*(fE ι-1))-1:=by
  have ζ:fE w=fE ι*(fE ι-1):=by
    rw[pk]
    have ce:=card_filter_add_card_filter_not (s:=(univ:Ξ (ι×ι))) (λp:ι×ι=>p.1=p.2)
    have φ:(univ.filter (λp:ι×ι=>p.1=p.2)).card=fE ι:=by
     symm;exact mR (λi _=>(i,i)) (λ_ _=>by simp) (λ_ _ _ _ h=>(Prod.mk.inj h).1)
       (λp A=>by simp only[đ,ß,ĵ]at A;exact⟨p.1,ß _,iJ rfl A⟩)
    rw[Ě,card_prod,φ]at ce;change fE ι+w.card=fE ι*fE ι at ce
    have:=Nat.mul_sub_left_distrib (fE ι) (fE ι) 1;rw[Ğ]at this;omega
  have T:(λ_:w=>1)∈Æ (λ_:w=>ŀ K R):=
    Ê λ_=>Ì ⟨Î ⟨le_rfl,r⟩,squarefree_one,jD _⟩
  rw[nx T,<-gD (t:=λ_:w=>ŀ K R) (f:=λ_ n=>(1:O)/(M.g n)^2),ģ,Ě,ζ];simp[M.g1]
 refine(ì _ _).trans ((ç ν).trans ((gq (f:=co) h0).symm.trans_le ?_))
 refine(Ú (λU bM=>by obtain⟨t,bN,rfl⟩:=mem_image.mp bM;exact υ t bN) λU bM _=>by
  obtain⟨_,α,x,_⟩:=ļ (Ï bM).1
  exact ä (ã (ä (í _) (í _)) (M.gpos _ α x).le) (æ λ_ _=>by positivity)).trans_eq ?_
 dsimp only[co];simp_rw[je,<-Ē];rw[<-ē,η,
  show∑u∈S,b^2*(Y u)^2/M.g (∏i,u i)=b^2*∑u∈S,(Y u)^2/M.g (∏i,u i) by rw[fR];exact á rfl λ_ _=>by ring]
 exact mul_right_comm _ _ _
lemma Ů {ι:Type*} [Fintype ι] [ć ι] {K R:ℕ}
  (M:Ŏ K) (y:(ι->ℕ)->O):
  let S:=Ŀ ι K R
  let lam:(ι->ℕ)->O:=λd=>(Θ (∏i,d i):O)*M.f (∏i,d i)*
    ∑w∈S.filter (λw=>∀i,d i∣w i),y w/M.g (∏i,w i)
  ∀v∈S,(Θ (∏i,v i):O)*M.g (∏i,v i)* ∑d∈S.filter (λd=>∀i,v i∣d i),lam d/M.f (∏i,d i)=y v:=by
 intro S lam v δ
 obtain⟨γ,e,n,_⟩:=ļ δ
 set s:=S.filter (λw=>∀i,v i∣w i)
 have x:∑d∈s,lam d/M.f (∏i,d i)=
    ∑w∈s,(y w/M.g (∏i,w i))*∑d∈S.filter (λd=>(∀i,v i∣d i)/\(∀i,d i∣w i)),(Θ (∏i,d i):O):=by
  rw[á rfl λd η=>show lam d/M.f (∏i,d i)=∑w∈s,if∀i,d i∣w i then(y w/M.g (∏i,w i))*(Θ (∏i,d i):O)else 0 by
    obtain⟨ζ,b⟩:=Ë η;obtain⟨_,α,o,_⟩:=ļ ζ
    dsimp only[lam];rw[mul_div_right_comm,mul_div_cancel_right₀ _ (M.fpos _ α o).ne',Ē,<-gj]
    exact á (by ext w;simp only[s,fO];exact⟨λ ⟨l,a⟩=>⟨⟨l,λi=>(b i).trans (a i)⟩,a⟩,λ ⟨⟨l,_⟩,a⟩=>⟨l,a⟩⟩) λ_ _=>by ring,Ĳ]
  exact á rfl λw _=>by rw[<-Ĕ,Ē];exact á (by ext d;simp[s,fO,and_assoc]) λ_ _=>rfl
 have c:∀w∈s,(∑d∈S.filter (λd=>(∀i,v i∣d i)/\(∀i,d i∣w i)),(Θ (∏i,d i):O))=
    if w=v then(Θ (∏i,v i):O)else 0:=λw l=>by
  obtain⟨u,m⟩:=Ë l;obtain⟨_,t,_,_⟩:=ļ u
  have r:(∏i,v i)*(∏i,w i/v i)=∏i,w i:=by rw[<-ī];exact â rfl λi _=>ë (m i)
  have q:=ϕ (r.symm▸t)
  have β:∑d∈S.filter (λd=>(∀i,v i∣d i)/\(∀i,d i∣w i)),(Θ (∏i,d i):O)=
     (Θ (∏i,v i):O)*∑k∈(∏i,w i/v i).divisors,(Θ k:O):=by
    rw[<-ŕ δ u m (λk=>(Θ k:O)),Ē]
    refine á rfl λd η=> ?_;obtain⟨_,b,a⟩:=Ë η
    have p:∏i,d i=(∏i,v i)*∏i,(d i/v i):=by rw[<-ī];exact â rfl λi _=>(ë (b i)).symm
    rw[p,Δ (q.1.coprime_dvd_right (ù _ _ λi _=>kg (b i) (a i)))];push_cast;rfl
  rw[β,Œ]
  by_cases H:w=v
  · subst H;rw[if_pos (prod_eq_one λi _=>oS (γ i)),if_pos rfl,Ğ]
  · have z:∏i,w i/v i≠1:=λκ=>H (funext λi=>by
     have θ:w i/v i=1:=Nat.eq_one_of_dvd_one (κ▸à (λj=>w j/v j) (ß i))
     rw[<-ë (m i),θ,Ğ])
    rw[if_neg z,if_neg H,ğ]
 rw[x,á rfl λw l=>by rw[c w l],sum_eq_single v (λ_ _ ε=>by rw[if_neg ε,mul_zero]) λh=>(h (Ì ⟨δ,λ_=>dvd_rfl⟩)).elim,if_pos rfl]
 rw[show(Θ (∏i,v i):O)*M.g (∏i,v i)*(y v/M.g (∏i,v i)*(Θ (∏i,v i):O))=(Θ (∏i,v i):O)^2*(M.g (∏i,v i)*(y v/M.g (∏i,v i))) by ring,Ŝ e,ĝ,mul_div_cancel₀ _ (M.gpos _ e n).ne']
lemma Ἑ {r K R:ℕ} (c:Ψ r) (y:(Ψ r->ℕ)->O)
  (a:∀w∈Ŀ (Ψ r) K R,0<=y w)
  (b:∀u∈Ŀ (Ψ r) K R,∀w∈Ŀ (Ψ r) K R,(∀i,u i∣w i)->y w<=y u):
  let ci:=Ŀ (Ψ r) K R
  let D0:=Ŀ {i:Ψ r//i≠c} K R
  let Z:({i:Ψ r//i≠c}->ℕ)->O:=λv=>
    ∑w0∈(Icc 1 R).filter (λw0=>Ļ c v w0∈ci),y (Ļ c v w0)/w0.totient
  (∀u∈D0,0<=Z u)/\(∀u∈D0,∀v∈D0,(∀i,u i∣v i)->Z v<=Z u):=by
 intro ci D0 Z
 refine⟨λ_ _=>å λw0 d=>ã (a _ (Ë d).2) (Á _),λu k v _ f=> ?_⟩
 have e:(Icc 1 R).filter (λw0=>Ļ c v w0∈ci)⊆(Icc 1 R).filter (λw0=>Ļ c u w0∈ci):=λw0 d=>by
  obtain⟨j,g⟩:=Ë d
  refine Ì ⟨j,Ŕ g λi=> ?_⟩
  dsimp only[Ļ];split_ifs with h;exact⟨(Í j).1,dvd_rfl⟩;exact⟨(ļ k).1 ⟨i,h⟩,f ⟨i,h⟩⟩
 exact(ç λw0 d=>Ý
  (b _ (Ë (e d)).2 _ (Ë d).2 λi=>by dsimp only[Ļ];split_ifs with h;exact dvd_rfl;exact f ⟨i,h⟩) (Á _)).trans
  (Ú e λw0 d _=>ã (a _ (Ë d).2) (Á _))
lemma Ἂ {r K j R:ℕ} (x:4<=j) (o:1<=R)
  (e:∀p:ℕ,p.Prime->p<=j->p∣K)
  (c:Ψ r) (y:(Ψ r->ℕ)->O)
  (l:∀w∈Ŀ (Ψ r) K R,0<=y w)
  (g:∀u∈Ŀ (Ψ r) K R,∀w∈Ŀ (Ψ r) K R,(∀i,u i∣w i)->y w<=y u):
  let ci:=Ŀ (Ψ r) K R
  let D0:=Ŀ {i:Ψ r//i≠c} K R
  let lam:(Ψ r->ℕ)->O:=λd=>
    (Θ (∏i,d i):O)*(∏i,d i:ℕ)* ∑w∈ci.filter (λw=>∀i,d i∣w i),y w/((∏i,w i).totient:O)
  let z:({i:Ψ r//i≠c}->ℕ)->O:=λv=>
    (Θ (∏i,v i):O)*(ľ (∏i,v i):O)* ∑d∈D0.filter (λd=>∀i,v i∣d i),lam (Ļ c d 1)/((∏i,d i).totient:O)
  let Z:({i:Ψ r//i≠c}->ℕ)->O:=λv=>
    ∑w0∈(Icc 1 R).filter (λw0=>Ļ c v w0∈ci),y (Ļ c v w0)/(w0.totient:O)
  ∀v∈D0,|z v-Z v| <=(2/(j:O)+(exp (2*((r-1:ℕ):O)/j)-1))*Z v:=by
 intro ci D0 lam z Z v Y
 let bN:={i:Ψ r//i≠c}
 obtain⟨k0,S,X,_⟩:=ļ Y
 have φ:∀m:ℕ,c0 m->∑k∈m.divisors,(Θ k:O)*((k:O)/k.totient)=
    (Θ m:O)/m.totient:=λm ψ=>by
  have ω:∀p∈m.primeFactors,p.Prime:=λp ε=>ϱ ε
  rw[ņ ψ,gq (Ŋ ω)]
  have k4:∑s∈m.primeFactors.powerset,(Θ (∏p∈s,p):O)*(((∏p∈s,p:ℕ):O)/((∏p∈s,p).totient:O))=
     ∏p∈m.primeFactors,(1+(-(p:O)/((p:O)-1))):=by
    rw[ĳ];refine á rfl λs hs=> ?_
    have ν:=λp ε=>ω p (Ó hs ε)
    have χ:c0 (∏p∈s,p):=(Ľ s id λp ε=>(ν p ε).one_le).mpr
     ⟨λp ε=>(ν p ε).squarefree,λp ε q hq h4=>(ik (ν p ε) (ν q hq)).mpr h4⟩
    have k6:(Θ (∏p∈s,p):O)=(-1:O)^s.card:=by
     rw[show∏p∈s,p=∏p∈s,id p from rfl,ń (λk=>(Θ k:O)) (by simp) (λa b hc=>by rw[Δ hc,jR]) s id χ,
       show(∏p∈s,(Θ (id p):O))=∏_p∈s,(-1:O) from â rfl λp ε=>by rw[id,iM (ν p ε)];norm_num,ģ]
    rw[<-mul_div_assoc,k6,Ń χ,ň ν]
    push_cast;rw[Ĭ,prod_neg,show(∏p∈s,((p-1:ℕ):O))=∏p∈s,((p:O)-1) from â rfl λp ε=>by rw[gl (ν p ε).one_le,gz]]
  have k7:(Θ m:O)=(-1:O)^m.primeFactors.card:=by
    have h3:c0 (∏p∈m.primeFactors,id p):=by simpa[ϵ ψ]using ψ
    conv_lhs=>rw[<-ϵ ψ]
    rw[show∏p∈m.primeFactors,p=∏p∈m.primeFactors,id p from rfl,ń (λk=>(Θ k:O)) (by simp) (λa b hc=>by rw[Δ hc,jR]) m.primeFactors id h3,
     show(∏p∈m.primeFactors,(Θ (id p):O))=∏_p∈m.primeFactors,(-1:O) from â rfl λp ε=>by rw[id,iM (ω p ε)];norm_num,ģ]
  rw[k4,k7,Ń ψ];push_cast
  rw[show((-1:O)^m.primeFactors.card)/∏p∈m.primeFactors,((p-1:ℕ):O)=∏p∈m.primeFactors,(-1/((p:O)-1)) by
    rw[lV,ģ,show(∏p∈m.primeFactors,((p-1:ℕ):O))=∏p∈m.primeFactors,((p:O)-1) from â rfl λp ε=>by rw[gl (ω p ε).one_le,gz]]]
  refine â rfl λp ε=>by
    have:(2:O)<=p:=by exact_mod_cast(ω p ε).two_le
    field_simp[show(p:O)-1≠0 by linarith];ring
 set σ:=D0.filter (λu=>∀i,v i∣u i)
 have k8:z v=((ľ (∏i,v i):O)*(∏i,v i:ℕ)/((∏i,v i).totient:O)^2)*
    ∑u∈σ,((Θ (∏i,u i/v i):O)/((∏i,u i/v i).totient:O)^2)*Z u:=by
  have L:∑d∈σ,lam (Ļ c d 1)/((∏i,d i).totient:O)=
     ∑u∈σ,(Z u/((∏i,u i).totient:O))*∑d∈D0.filter (λd=>(∀i,v i∣d i)/\(∀i,d i∣u i)),
       (Θ (∏i,d i):O)*(((∏i,d i:ℕ):O)/((∏i,d i).totient:O)):=by
    rw[á rfl λd hd=>show lam (Ļ c d 1)/((∏i,d i).totient:O)=
     ∑u∈σ,if∀i,d i∣u i then(Z u/((∏i,u i).totient:O))*((Θ (∏i,d i):O)*(((∏i,d i:ℕ):O)/((∏i,d i).totient:O)))else 0 by
     obtain⟨_,bM⟩:=Ë hd;dsimp only[lam];rw[Ł,one_mul]
     have a2:∑w∈ci.filter (λw=>∀i,Ļ c d 1 i∣w i),y w/((∏i,w i).totient:O)=∑u∈D0.filter (λu=>∀i,d i∣u i),Z u/((∏i,u i).totient:O):=by
       symm
       rw[show∑u∈D0.filter (λu=>∀i,d i∣u i),Z u/((∏i,u i).totient:O)=
         ∑Q∈(D0.filter (λu=>∀i,d i∣u i)).sigma (λu=>(Icc 1 R).filter (λw0=>Ļ c u w0∈ci)),
           y (Ļ c Q.1 Q.2)/((∏i,Ļ c Q.1 Q.2 i).totient:O) by
         rw[sum_sigma];refine á rfl λu _=>by
           dsimp only[Z];rw[sum_div];exact á rfl λw0 W=>by
            have T:=(ļ (Ë W).2).2.1;rw[Ł]at T⊢
            rw[gf (ϕ T).1];push_cast;ring]
       refine lP (λQ=>Ļ c Q.1 Q.2) ?_ ?_ ?_ (λ_ _=>rfl)
       · intro Q a0;obtain⟨κ,W⟩:=mem_sigma.mp a0
         exact Ì ⟨(Ë W).2,λi=>by dsimp only[Ļ];split_ifs with h;exact one_dvd _;exact(Ë κ).2 ⟨i,h⟩⟩
       · intro a _ b _ A
         exact oG (funext λi=>by simpa[Ļ,i.2]using congrFun A i.1) (heq_of_eq (by simpa[Ļ]using congrFun A c))
       · intro w hw;obtain⟨h9,a4⟩:=Ë hw;obtain⟨τ,h8,cc,υ⟩:=ļ h9
         let u:bN->ℕ:=λi=>w i.1
         have ι:Ļ c u (w c)=w:=funext λi=>by dsimp only[Ļ,u];split_ifs with h;rw[h];rfl
         have γ:w c*∏i,u i=∏i,w i:=by rw[<-Ł,ι]
         have k3:u∈D0:=by
           simp only[D0,Ŀ,đ,nq]
           exact⟨λi=>Î ⟨τ i.1,(Â (fM λk _=>τ k) (à w (ß i.1))).trans υ⟩,h8.squarefree_of_dvd (γ▸Ą _ _),cc.coprime_dvd_left (γ▸Ą _ _),
            (Â (fM λk _=>τ k) (γ▸Ą _ _)).trans υ⟩
         exact⟨⟨u,w c⟩,mem_coe.mpr (mem_sigma.mpr ⟨Ì ⟨k3,λi=>by simpa[Ļ,i.2]using a4 i.1⟩,
           Ì ⟨Î ⟨τ c,(Â (fM λk _=>τ k) (à w (ß c))).trans υ⟩,ι.symm▸h9⟩⟩),ι⟩
     rw[a2,Ē,sum_div,<-gj]
     exact á (by ext u;simp only[σ,fO];exact⟨λ ⟨κ,ρ⟩=>⟨⟨κ,λi=>(bM i).trans (ρ i)⟩,ρ⟩,λ ⟨⟨κ,_⟩,ρ⟩=>⟨κ,ρ⟩⟩) λ_ _=>by ring,Ĳ]
    exact á rfl λu _=>by rw[<-Ĕ,Ē];exact á (by ext d;simp[σ,fO,and_assoc]) λ_ _=>rfl
  have N:∀u∈σ,∑d∈D0.filter (λd=>(∀i,v i∣d i)/\(∀i,d i∣u i)),(Θ (∏i,d i):O)*(((∏i,d i:ℕ):O)/((∏i,d i).totient:O))=
     (Θ (∏i,v i):O)*(((∏i,v i:ℕ):O)/((∏i,v i).totient:O))*((Θ (∏i,u i/v i):O)/((∏i,u i/v i).totient:O)):=λu κ=>by
    obtain⟨δ,α⟩:=Ë κ;obtain⟨_,β,_,_⟩:=ļ δ
    have η:(∏i,v i)*(∏i,u i/v i)=∏i,u i:=by rw[<-ī];exact â rfl λi _=>ë (α i)
    have ce:=ϕ (η.symm▸β)
    rw[<-φ (∏i,u i/v i) ce.2.2,<-ŕ Y δ α (λk=>(Θ k:O)*((k:O)/k.totient)),Ē]
    refine á rfl λd hd=> ?_;obtain⟨_,bM,ρ⟩:=Ë hd
    have h6:∏i,d i=(∏i,v i)*∏i,(d i/v i):=by rw[<-ī];exact â rfl λi _=>(ë (bM i)).symm
    have θ:=ce.1.coprime_dvd_right (ù _ _ λi _=>kg (bM i) (ρ i))
    rw[h6,Δ θ,gf θ];push_cast;ring
  change(Θ (∏i,v i):O)*(ľ (∏i,v i):O)*∑d∈σ,lam (Ļ c d 1)/((∏i,d i).totient:O)=_
  rw[L,á rfl λu κ=>by rw[N u κ],Ē,Ē]
  refine á rfl λu κ=> ?_
  obtain⟨δ,α⟩:=Ë κ;obtain⟨_,β,_,_⟩:=ļ δ
  have η:(∏i,v i)*(∏i,u i/v i)=∏i,u i:=by rw[<-ī];exact â rfl λi _=>ë (α i)
  rw[<-η,gf (ϕ (η.symm▸β)).1,ė]
  rw[show(Θ (∏i,v i):O)*(ľ (∏i,v i):O)*(Z u/(((∏i,v i).totient:O)*((∏i,u i/v i).totient:O))*((Θ (∏i,v i):O)*(((∏i,v i:ℕ):O)/((∏i,v i).totient:O))*((Θ (∏i,u i/v i):O)/((∏i,u i/v i).totient:O))))=(Θ (∏i,v i):O)^2*(((ľ (∏i,v i):O)*(∏i,v i:ℕ)/((∏i,v i).totient:O)^2)*((Θ (∏i,u i/v i):O)/((∏i,u i/v i).totient:O)^2*Z u)) by ring,Ŝ S,ĝ]
 obtain⟨ζ,cg⟩:=Ἑ c y l g
 set P:=(ľ (∏i,v i):O)*(∏i,v i:ℕ)/((∏i,v i).totient:O)^2
 have ξ:=š x e S X
 set co:=∑u∈σ.erase v,((Θ (∏i,u i/v i):O)/((∏i,u i/v i).totient:O)^2)*Z u
 have M:z v-Z v=(P-1)*Z v+P*co:=by
  have k9:∏i,v i/v i=1:=prod_eq_one λi _=>oS (k0 i)
  rw[k8,<-add_sum_erase _ _ (Ì ⟨Y,λ_=>dvd_rfl⟩),k9]
  simp only[l3,oK,i8,Ę,one_pow,div_one,ĝ];ring
 have h2:|co| <=(exp (2*((r-1:ℕ):O)/j)-1)*Z v:=by
  let B:=(Æ (λ_:bN=>ŀ K R)).erase (λ_=>1)
  have h5:(σ.erase v).image (λu i=>u i/v i)⊆B:=λq hq=>by
    obtain⟨u,κ,rfl⟩:=mem_image.mp hq;obtain⟨h4,a1⟩:=Ñ κ
    obtain⟨δ,α⟩:=Ë a1;obtain⟨k1,β,h0,k2⟩:=ļ δ
    exact Ò ⟨λh1=>h4 (funext λi=>by rw[<-ë (α i),congrFun h1 i,Ğ]),
     Ê λi=>Ì ⟨Î ⟨div_pos (Â (k1 i) (α i)) (k0 i),
       (À _ _).trans ((Â (fM λk _=>k1 k) (à u (ß i))).trans k2)⟩,β.squarefree_of_dvd ((Ă (α i)).trans (à u (ß i))),h0.coprime_dvd_left ((Ă (α i)).trans (à u (ß i)))⟩⟩
  have k5:ĉ (λ (u:bN->ℕ) i=>u i/v i) ((σ.erase v):Set _):=λu₁ h₁ u₂ h₂ A=>funext λi=>by
    dsimp only at A;rw[<-ë ((Ë (Ñ (mem_coe.mp h₁)).2).2 i),<-ë ((Ë (Ñ (mem_coe.mp h₂)).2).2 i),congrFun A i]
  have J:∑q∈B,∏i:bN,(1:O)/((q i).totient:O)^2<=exp (2*((r-1:ℕ):O)/j)-1:=by
    have h7:(λ_:bN=>1)∈Æ (λ_:bN=>ŀ K R):=
     Ê λ_=>Ì ⟨Î ⟨le_rfl,o⟩,squarefree_one,jD _⟩
    rw[nx h7,<-gD (t:=λ_:bN=>ŀ K R) (f:=λ_ n=>(1:O)/(n.totient:O)^2),ģ,Ě,ŋ c]
    simp only[i8,Ę,one_pow,div_one,Ĥ]
    have a7:=(ê (å λ_ _=>by positivity) (ŧ (R:=R) x e) (r-1)).trans_eq (by rw[<-İ,show((r-1:ℕ):O)*(2/(j:O))=2*((r-1:ℕ):O)/j by ring])
    linarith
  refine(ì _ _).trans ?_
  trans∑u∈σ.erase v,(∏i:bN,(1:O)/((u i/v i).totient:O)^2)*Z v
  · refine ç λu κ=> ?_
    obtain⟨δ,α⟩:=Ë (Ñ κ).2;obtain⟨_,β,_,_⟩:=ļ δ
    have U:=β.squarefree_of_dvd (ù _ _ λi _=>Ă (α i))
    rw[Ħ,ħ,ÿ (í ((∏i,u i/v i).totient:O)),ÿ (ζ u δ),ἁ U,Ė,<-ĭ,Γ U,Ĭ,Ĥ]
    push_cast;simp only[abs_pow,abs_neg,abs_one,one_pow]
    exact Ü (cg v Y u δ α) (ã þ (æ λ_ _=>í _))
  · rw[<-ē,<-gq (f:=λq:bN->ℕ=>∏i:bN,(1:O)/((q i).totient:O)^2) k5]
    exact Û ((Ú h5 λ_ _ _=>æ λ_ _=>by positivity).trans J) (ζ v Y)
 have as:|P-1| <=2/(j:O):=abs_le.mpr ⟨by linarith[ξ.1],by linarith[ξ.2,show(0:O)<=2/j by positivity]⟩
 refine(M▸Ā _ _).trans ?_
 rw[Ħ,Ħ,ÿ (ζ v Y),ÿ (by positivity:0<=P)]
 linarith[Û as (ζ v Y),é ξ.2 h2 (ï _) þ]
lemma Ż {r K g R:ℕ} (h:6<=g)
  (a:∀p:ℕ,p.Prime->p<=g->p∣K) (c:Ψ r)
  (Z:({i:Ψ r//i≠c}->ℕ)->O)
  (e:∀u∈Ŀ {i:Ψ r//i≠c} K R,0<=Z u)
  (b:∀u∈Ŀ {i:Ψ r//i≠c} K R,∀v∈Ŀ {i:Ψ r//i≠c} K R,(∀i,u i∣v i)->Z v<=Z u):
  let D0:=Ŀ {i:Ψ r//i≠c} K R
  let G:=∑u∈D0,(Z u)^2/((∏i,u i).totient:O)
  let H:=∑u∈D0,(Z u)^2/(ľ (∏i,u i):O)
  G<=H/\H<=exp (4*((r-1:ℕ):O)/g)*G:=by
 intro D0 G H
 let ν:={i:Ψ r//i≠c}
 have z:∀u∈D0,¬2∣∏i,u i:=λu o τ=>
  prime_two.not_dvd_one ((ļ o).2.2.1.gcd_eq_one▸ς τ (a 2 oI (by omega)))
 have l:∀{n:ℕ},c0 n->ľ n<=n.totient:=λξ=>by rw[Ń ξ];dsimp only[ľ];exact iy λ_ _=>by omega
 constructor
 ·exact ç λu o=>Þ (í _) (by exact_mod_cast ἂ (z u o)) (by exact_mod_cast l (ļ o).2.1)
 ·rcases D0.eq_empty_or_nonempty with E | ⟨u0,m⟩
  · simp[H,G,E]
  have ρ:(λ_:ν=>1)∈D0:=Ŕ m λ_=>⟨le_rfl,one_dvd _⟩
  have η:H=∑d∈D0,(1/(((∏i,d i).totient:O)*ľ (∏i,d i)))*
     ∑w∈D0.filter (λw=>(λi=>d i*w i)∈D0),(Z (λi=>d i*w i))^2/((∏i,w i).totient:O):=by
    have υ:H=∑u∈D0,∑d∈D0,if∀i,d i∣u i then(Z u)^2/(((∏i,u i).totient:O)*ľ (∏i,d i))else 0:=by
     refine á rfl λu o=> ?_
     rw[div_eq_mul_one_div,Ŭ (ļ o).2.1 (z u o),<-Ĩ,Ē,<-Ĕ]
     have β:=ŕ ρ o (λ_=>one_dvd _) (λk=>(Z u)^2*(1/((∏i,u i).totient:O))*((1:O)/ľ k))
     simp only[Nat.div_one,one_dvd,implies_true,ĵ]at β
     rw[<-β];exact á rfl λ_ _=>by ring
    rw[υ,Ĳ];refine á rfl λd ε=> ?_
    rw[<-Ĕ,Ē]
    refine lX (λu i=>u i/d i) (λw i=>d i*w i) ?_ (λw ζ=>Ì ⟨(Ë ζ).2,λ_=>ą _ _⟩)
     (λu o=>funext λi=>ë ((Ë o).2 i))
     (λ_ _=>funext λi=>Đ _ ((ļ ε).1 i)) ?_
    ·intro u o;obtain⟨m,x⟩:=Ë o
     exact Ì ⟨Ŕ m λi=>⟨div_pos (Â ((ļ m).1 i) (x i)) ((ļ ε).1 i),Ă (x i)⟩,
       (funext λi=>ë (x i):(λi=>d i*(u i/d i))=u).symm▸m⟩
    ·intro u o;obtain⟨m,x⟩:=Ë o
     have θ:(λi=>d i*(u i/d i))=u:=funext λi=>ë (x i)
     have s:(∏i,d i)*(∏i,u i/d i)=∏i,u i:=by rw[<-ī];exact Ć (Finset.prod univ) θ
     rw[θ,<-s,gf (ϕ (s.symm▸(ļ m).2.1)).1,ė];ring
  have y:D0⊆Æ (λ_:ν=>ŀ K R):=λd ε=>by
    obtain⟨ι,q,δ,κ⟩:=ļ ε
    exact Ê λi=>Ì ⟨Î ⟨ι i,
     (Â (fM λk _=>ι k) (à d (ß i))).trans κ⟩,q.squarefree_of_dvd (à d (ß i)),δ.coprime_dvd_left (à d (ß i))⟩
  have α:∑d∈D0,(1:O)/(((∏i,d i).totient:O)*ľ (∏i,d i))<=exp (4*((r-1:ℕ):O)/g):=by
    trans∑d∈D0,∏i,(1:O)/(ľ (d i):O)^2
    ·refine ç λd ε=> ?_
     obtain⟨_,q,_,_⟩:=ļ ε
     have j:0<(ľ (∏i,d i):O):=by exact_mod_cast ἂ (z d ε)
     have γ:(ľ (∏i,d i):O)=∏i,(ľ (d i):O):=by
       rw[<-Ė];exact_mod_cast ń ľ (by simp[ľ]) (λ_ _ σ=>Ἄ σ) univ d q
     refine(Þ þ (mul_pos j j) (Û (by exact_mod_cast l q) j.le)).trans_eq ?_
     rw[<-sq,γ,Ĭ,Ĥ,ĭ]
    ·refine(Ú y λ_ _ _=>æ λ_ _=>by positivity).trans ?_
     rw[<-gD (t:=λ_:ν=>ŀ K R) (f:=λ_ n=>(1:O)/(ľ n:O)^2),ģ,Ě,ŋ c]
     exact(ê (å λ_ _=>by positivity) (ş h a) _).trans_eq (by rw[<-İ];congr 1;ring)
  rw[η]
  refine(ç λd _=>Ü
    ((ç λw ζ=>Ý (ê (e _ (Ë ζ).2)
     (b w (Ë ζ).1 _ (Ë ζ).2 λ_=>Ą _ _) 2) (Á _)).trans
     (Ú (gr _ _) λ_ _ _=>by positivity)) (by positivity)).trans ?_
  rw[<-ē];exact Û α (å λ_ _=>by positivity)
lemma ἇ {r:ℕ} (a:16<=r):(r:O)^(1/4:O)<=(r:O)/4:=by
 have b:(16:O)<=r:=by exact_mod_cast a
 refine le_of_pow_le_pow_left₀ (by norm_num:4≠0) (by linarith) ?_
 rw[<-ķ,<-hZ (by linarith)];norm_num
 have:(256:O)<=(r:O)^2:=by nlinarith
 rw[show((r:O)/4)^4=(r:O)*(r:O)*(r:O)^2/256 by ring];nlinarith
lemma Ś {g:O->O} {H:O} (G:0<H) (E:Ĉ g (Č 0)) {a b:ℕ} (ha:1<=a) (hab:a<=b):g (log (b:O)/H)<=g (log (a:O)/H):=E (ã (ò (by exact_mod_cast ha)) G.le) (ã (ò (by exact_mod_cast(ha.trans hab))) G.le)
  (Ý (ñ (by exact_mod_cast(by omega:0<a)) (by exact_mod_cast hab)) G.le)
lemma ż {ι:Type*} [Fintype ι] {r K R N:ℕ} {a B:O} (g:0<a) (b:R=⌊exp ((r:O)*a)⌋₊) (f:B<=r)
  {u:ι->ℕ} (d:∀i,u i∈ŀ K N) (c:c0 (∏i,u i)) (e:∑i,log (u i:O)/a<=B):u∈Ŀ ι K R:=by
 have j:∀i,1<=u i:=λi=>(Í (Ë (d i)).1).1
 have h:∏i,u i<=R:=by
  rw[b];refine jg ?_
  have l:log ((∏i,u i:ℕ):O)<=(r:O)*a:=by
    rw[Ė,pj λi _=>by exact_mod_cast(ϰ (by have:=j i;omega)).ne']
    have:=Û (e.trans f) g.le
    rwa[ē,á rfl λi _=>div_mul_cancel₀ _ g.ne']at this
  rw[<-exp_log (show(0:O)<(∏i,u i:ℕ) by exact_mod_cast fM λi _=>j i)]
  exact ð l
 simp only[Ŀ,đ,ě]
 exact⟨λi=>Î ⟨j i,(Â (fM λk _=>j k) (à u (ß i))).trans h⟩,
  c,û λi _=>(Ë (d i)).2.2,h⟩
lemma Ũ {r K o m:ℕ} (j:16<=r) (k:m<=r) (t:4<=o)
  (d:∀p:ℕ,p.Prime->p<=o->p∣K)
  {c:O} (q:0<c) {g:O->O} (l:∀u,0<=g u/\g u<=1)
  (e:Ĉ g (Č 0)) (B:O):
  let U:=ŀ K ⌊exp ((r:O)^(1/4:O)*c)⌋₊
  let S2:=∑n∈U,(g (log (n:O)/c))^2/(n.totient:O)
  let μ:=(∑n∈U,(log (n:O)/c)*(g (log (n:O)/c))^2/(n.totient:O))/S2
  let H:=(∑n∈U,(log (n:O)/c)^2*(g (log (n:O)/c))^2/(n.totient:O))/S2
  0<S2->(m:O)*μ+(r:O)/3<=B->H<=2*(r:O)^(1/2:O)->
  ∑u∈(Æ (λ_:Ψ m=>U)).filter (λu=>¬(c0 (∏i,u i)/\∑i,log (u i:O)/c<=B)),∏i,((g (log (u i:O)/c))^2/((u i).totient:O))<=
    (2*(r:O)^2/(o:O)+18/√(r:O))*S2^m:=by
 intro U S2 μ H α τ ι
 set Ω:=Æ (λ_:Ψ m=>U)
 set w:ℕ->O:=λn=>(g (log (n:O)/c))^2/(n.totient:O)
 have v:∀n,0<=w n:=λn=>ã (í _) (Á _)
 set A:=Ω.filter (λu=>¬c0 (∏i,u i));set cg:=Ω.filter (λu=>B<∑i,log (u i:O)/c)
 have η:Ω.filter (λu=>¬(c0 (∏i,u i)/\∑i,log (u i:O)/c<=B))⊆A∪cg:=λu κ=>by
  obtain⟨ζ,β⟩:=Ë κ;rw[not_and_or,not_le]at β
  exact mem_union.mpr (β.imp (λh=>Ì ⟨ζ,h⟩) (λh=>Ì ⟨ζ,h⟩))
 have υ:∑u∈A,∏i,w (u i)<=(2*(r:O)^2/(o:O))*S2^m:=by
  have ξ:=Ἅ (N:=⌊exp ((r:O)^(1/4:O)*c)⌋₊) (m:=m) t d
    (λn=>(g (log (n:O)/c))^2) (λ_=>í _) λa b ν θ=>ê (l _).1 (Ś q e ν θ) 2
  have:(m:O)<=r:=by exact_mod_cast k
  exact ξ.trans (Û (Ý (by nlinarith) (Á _)) (î α.le _))
 have σ:∑u∈cg,∏i,w (u i)<=(18/√(r:O))*S2^m:=by
  have ρ:(16:O)<=r:=by exact_mod_cast j
  have z:(∑a∈U,w a*(log (a:O)/c))/∑a∈U,w a=μ:=by dsimp only[μ,S2,w];congr 1;exact á rfl λ_ _=>by ring
  have γ:(∑a∈U,w a*(log (a:O)/c)^2)/∑a∈U,w a=H:=by dsimp only[H,S2,w];congr 1;exact á rfl λ_ _=>by ring
  have x:=ἃ U w (λn=>log (n:O)/c) (λ_ _=>v _) m B α (by rw[z];linarith)
  dsimp only at x;rw[z,γ]at x
  have ε:(m:O)*H/(B-(m:O)*μ)^2<=18/√(r:O):=by
    have δ:(m:O)<=r:=by exact_mod_cast k
    have y:H<=2*√(r:O):=by rwa[iq]
    refine(div_le_div₀ (by positivity) (é δ y (ã (å λ_ _=>by positivity) α.le) (by linarith))
     (by positivity) (ê (by linarith) (by linarith:(r:O)/3<=B-m*μ) 2)).trans_eq ?_
    rw[div_eq_div_iff (by positivity) (sqrt_pos.mpr (by linarith)).ne']
    nlinarith[jx (by linarith:(0:O)<=r)]
  exact x.trans (Û ε (î α.le _))
 have:=lk (s₁:=A) (s₂:=cg) (f:=λu=>∏i,w (u i))
 have:=Ú η (f:=λu=>∏i,w (u i)) λ_ _ _=>æ λ_ _=>v _
 have:=sum_nonneg (s:=A∩cg) (f:=λu=>∏i,w (u i)) λ_ _=>æ λ_ _=>v _
 linarith
lemma Ἇ {r K c R:ℕ} (m:16<=r) (z:6<=c) (x:4*r^2<=c)
  (s:1<=R) (b:∀p:ℕ,p.Prime->p<=c->p∣K)
  {a:O} (q:0<a) (o:R=⌊exp ((r:O)*a)⌋₊)
  {g:O->O} (l:∀u,0<=g u/\g u<=1) (h:Ĉ g (Č 0))
  (k:∀u,u<0\/(r:O)^(1/4:O)<=u->g u=0):
  let U:=ŀ K ⌊exp ((r:O)^(1/4:O)*a)⌋₊
  let S2:=∑n∈U,(g (log (n:O)/a))^2/(n.totient:O)
  let μ:=(∑n∈U,(log (n:O)/a)*(g (log (n:O)/a))^2/(n.totient:O))/S2
  let E:=(∑n∈U,(log (n:O)/a)^2*(g (log (n:O)/a))^2/(n.totient:O))/S2
  0<S2->μ<=1/3->E<=2*(r:O)^(1/2:O)->
  let ci:=Ŀ (Ψ r) K R
  let y:(Ψ r->ℕ)->O:=λd=>∏i:Ψ r,g (log (d i:O)/a)
  let lam:(Ψ r->ℕ)->O:=λd=>(Θ (∏i,d i):O)*((∏i,d i:ℕ):O)*
    ∑w∈ci.filter (λw=>∀i,d i∣w i),y w/((∏i,w i).totient:O)
  |(∑d∈ci,∑e∈ci,if(∀i j:Ψ r,i≠j->Coprime (d i) (e j))then
     lam d*lam e/((∏i,fG (d i) (e i):ℕ):O)else 0)-S2^r| <=
    (20*(r:O)^2/(c:O)+20/√(r:O))*S2^r:=by
 intro U S2 μ E ce S bN ci y lam
 have cc:(16:O)<=r:=by exact_mod_cast m
 have as:4*(r:O)^2<=c:=by exact_mod_cast x
 have τ:(0:O)<c:=by exact_mod_cast(by omega:0<c)
 let δ:Ŏ K:={
  f:=λn=>(n:O),g:=λn=>(n.totient:O),f1:=by simp,g1:=by simp
  fpos:=λn ν _=>by exact_mod_cast ϰ ν.ne_zero
  gpos:=λn ν _=>by exact_mod_cast ă (ϰ ν.ne_zero)
  fmul:=λ_ _ _ _=>by push_cast;rfl
  gmul:=λ_ _ ν _=>by rw[gf (ϕ ν).1,ė]
  fg:=λn _ _=>by exact_mod_cast(nN n).symm}
 have ι:∀u∈ci,0<=y u:=λ_ _=>æ λ_ _=>(l _).1
 have κ:∀u∈ci,∀v∈ci,(∀i,u i∣v i)->y v<=y u:=λu θ v co bM=>
  è (λ_ _=>(l _).1) λi _=>Ś q h ((ļ θ).1 i) (Â ((ļ co).1 i) (bM i))
 have ρ:=Ů (R:=R) δ y;dsimp only at ρ
 let γ:(Ψ r->ℕ)->O:=λd=>(Θ (∏i,d i):O)*δ.f (∏i,d i)*
  ∑w∈@ot _ (λw=>∀i,d i∣w i) (λ_=>js) (Ŀ (Ψ r) K R),y w/δ.g (∏i,w i)
 have ξ:γ=lam:=funext λd=>by dsimp only[γ,lam,δ,ci];congr 1;exact á (filter_congr_decidable ..) λ_ _=>rfl
 have β:=Š s δ γ y 1 þ ι κ λv co=>by rw[ρ v co,ĝ,ÿ (ι v co)]
 dsimp only at β
 set α:=∑u∈ci,(y u)^2/((∏i,u i).totient:O)
 rw[show∑u∈Ŀ (Ψ r) K R,((Θ (∏i,u i):O)*δ.g (∏i,u i)* ∑d∈@ot _ (λd=>∀i,u i∣d i) (λ_=>js) (Ŀ (Ψ r) K R),γ d/δ.f (∏i,d i))^2/δ.g (∏i,u i)=α from
  á rfl λu θ=>by rw[ρ u θ],ξ]at β
 dsimp only[δ]at β
 have ζ:∀u∈ci,(y u)^2/((∏i,u i).totient:O)=∏i:Ψ r,((g (log (u i:O)/a))^2/((u i).totient:O)):=λu θ=>by
  dsimp only[y];rw[ἁ (ļ θ).2.1,Ė,<-ĭ,Ĭ]
 set Ω:=Æ (λ_:Ψ r=>U)
 have η:∑u∈Ω,∏i:Ψ r,((g (log (u i:O)/a))^2/((u i).totient:O))=S2^r:=by
  dsimp only[Ω];rw[<-gD (t:=λ_:Ψ r=>U) (f:=λ_ n=>(g (log (n:O)/a))^2/(n.totient:O)),ģ,Ě,Ç]
 have σ:α<=S2^r:=by
  rw[<-η,show α=∑u∈ci.filter (λu=>u∈Ω),∏i,((g (log (u i:O)/a))^2/((u i).totient:O)) by
    rw[gj];refine á rfl λu θ=> ?_
    by_cases H:u∈Ω; · rw[if_pos H,ζ u θ]
    ·rw[if_neg H];simp only[Ω,ě,pI]at H;obtain⟨i,T⟩:=H;obtain⟨A,ω,φ,_⟩:=ļ θ
     have M:(r:O)^(1/4:O)<=log (u i:O)/a:=by
       by_contra G;push Not at G
       exact T (Ì ⟨Î ⟨A i,jg (by rw[<-exp_log (show(0:O)<u i by exact_mod_cast A i)];exact(exp_lt_exp.mpr ((div_lt_iff₀ q).mp G)).le)⟩,ω.squarefree_of_dvd (à u (ß i)),φ.coprime_dvd_left (à u (ß i))⟩)
     dsimp only[y];rw[kY (ß i) (k _ (iE M))];simp]
  exact Ú (λ_ θ=>(Ë θ).2) λ_ _ _=>æ λ_ _=>ã (í _) (Á _)
 have cg:S2^r-(2*(r:O)^2/(c:O)+18/√(r:O))*S2^r<=α:=by
  have J:=Ũ m le_rfl (by omega) b q l h (r:O) ce (by have:=Ü S (Á r);linarith) bN
  have υ:=ý Ω (λu=>c0 (∏i,u i)/\∑i,log (u i:O)/a<=(r:O))
    (λu=>∏i,((g (log (u i:O)/a))^2/((u i).totient:O)))
  rw[η]at υ
  have N:∑u∈Ω.filter (λu=>c0 (∏i,u i)/\∑i,log (u i:O)/a<=(r:O)),∏i,((g (log (u i:O)/a))^2/((u i).totient:O))<=α:=by
    rw[show α=∑u∈ci,∏i,((g (log (u i:O)/a))^2/((u i).totient:O)) from á rfl ζ]
    exact Ú (λu θ=>ż q o le_rfl (É (Ë θ).1) (Ë θ).2.1 (Ë θ).2.2) λ_ _ _=>æ λ_ _=>ã (í _) (Á _)
  linarith
 have ε:(∑n∈ŀ K R,(1:O)/(n.totient:O)^2)^(fE (Ψ r)*(fE (Ψ r)-1))-1<=4*(r:O)^2/(c:O):=by
  rw[Ç]
  have L:((r*(r-1):ℕ):O)<=(r:O)^2:=by exact_mod_cast(by nlinarith[kh r 1]:r*(r-1)<=r^2)
  have P:(∑n∈ŀ K R,(1:O)/(n.totient:O)^2)^(r*(r-1))<=exp (2*(r:O)^2/(c:O)):=
    (ê (å λ_ _=>by positivity) (ŧ (by omega) b) _).trans
     ((exp_nat_mul _ _).symm.trans_le (ð ((Û L (by positivity)).trans_eq (by ring))))
  have W:=Ņ (t:=2*(r:O)^2/(c:O)) (by positivity) (by rw[ø τ];nlinarith)
  linarith[show 2*(2*(r:O)^2/(c:O))=4*(r:O)^2/(c:O) by ring]
 have ψ:|(∑d∈ci,∑e∈ci,if(∀i j:Ψ r,i≠j->Coprime (d i) (e j))then lam d*lam e/((∏i,fG (d i) (e i):ℕ):O)else 0)-α| <=
    (4*(r:O)^2/(c:O))*S2^r:=by
  rw[one_pow,ĝ]at β
  exact(by congr 2;exact á rfl λ_ _=>á rfl λ_ _=>by split_ifs<;>rfl:_=_).trans_le
    (β.trans (é ε σ (å λ_ _=>by positivity) (by positivity)))
 have χ:|α-S2^r| <=(2*(r:O)^2/(c:O)+18/√(r:O))*S2^r:=
  abs_le.mpr ⟨by linarith,by linarith[show(0:O)<=(2*(r:O)^2/(c:O)+18/√(r:O))*S2^r by positivity]⟩
 have B:=Ā ((∑d∈ci,∑e∈ci,if(∀i j:Ψ r,i≠j->Coprime (d i) (e j))then lam d*lam e/((∏i,fG (d i) (e i):ℕ):O)else 0)-α) (α-S2^r)
 rw[Ĵ]at B
 have Q:=Û (add_le_add (Ý (by nlinarith:6*(r:O)^2<=20*(r:O)^2) τ.le)
  (Ý (by norm_num:(18:O)<=20) (iu (r:O)))) (î ce.le r)
 linarith[show(4*(r:O)^2/(c:O))*S2^r+(2*(r:O)^2/(c:O)+18/√(r:O))*S2^r=(6*(r:O)^2/(c:O)+18/√(r:O))*S2^r by ring]
lemma ů {r K b R:ℕ} (s:16<=r) (α:6<=b) (x:4*r^2<=b)
  (q:1<=R) (c:∀p:ℕ,p.Prime->p<=b->p∣K) (l:Ψ r) (y:(Ψ r->ℕ)->O)
  (o:∀d∈Ŀ (Ψ r) K R,0<=y d)
  (m:∀u∈Ŀ (Ψ r) K R,∀w∈Ŀ (Ψ r) K R,(∀i,u i∣w i)->y w<=y u):
  let ci:=Ŀ (Ψ r) K R
  let lam:(Ψ r->ℕ)->O:=λd=>(Θ (∏i,d i):O)*((∏i,d i:ℕ):O)*
    ∑w∈ci.filter (λw=>∀i,d i∣w i),y w/((∏i,w i).totient:O)
  let Z:({i:Ψ r//i≠l}->ℕ)->O:=λv=>
    ∑w0∈(Icc 1 R).filter (λw0=>Ļ l v w0∈ci),y (Ļ l v w0)/(w0.totient:O)
  let H:=∑u∈Ŀ {i:Ψ r//i≠l} K R,(Z u)^2/((∏i,u i).totient:O)
  |(∑d∈ci.filter (λd=>d l=1),∑e∈ci.filter (λe=>e l=1),if(∀i j:Ψ r,i≠j->Coprime (d i) (e j))then lam d*lam e/((∏i,fG (d i) (e i)).totient:O)else 0)-H| <=
    (108*(r:O)^2/(b:O))*H:=by
 intro ci lam Z H
 let ξ:={i:Ψ r//i≠l};set ψ:=Ŀ ξ K R
 have hr:(16:O)<=r:=by exact_mod_cast s
 have k0:4*(r:O)^2<=b:=by exact_mod_cast x
 have γ:(0:O)<b:=by exact_mod_cast(by omega:0<b)
 have as:∀n:ℕ,n.Coprime K->¬2∣n:=λn J X=>
  prime_two.not_dvd_one (J.gcd_eq_one▸ς X (c 2 oI (by omega)))
 let h5:Ŏ K:={
  f:=λn=>(n.totient:O),g:=λn=>(ľ n:O),f1:=by simp,g1:=by simp[ľ]
  fpos:=λn ρ _=>by exact_mod_cast ă (ϰ ρ.ne_zero)
  gpos:=λn ρ J=>by exact_mod_cast ἂ (as n J)
  fmul:=λ_ _ ρ _=>by rw[gf (ϕ ρ).1,ė]
  gmul:=λ_ _ ρ _=>by rw[Ἄ (ϕ ρ).1,ė]
  fg:=λn ρ J=>by exact_mod_cast(ἆ ρ (as n J)).symm}
 have ω:(∑d∈ci.filter (λd=>d l=1),∑e∈ci.filter (λe=>e l=1),if(∀i j:Ψ r,i≠j->Coprime (d i) (e j))then lam d*lam e/((∏i,fG (d i) (e i)).totient:O)else 0)=
    ∑d∈ψ,∑e∈ψ,if(∀i j:ξ,i≠j->Coprime (d i) (e j))then
     lam (Ļ l d 1)*lam (Ļ l e 1)/((∏i,fG (d i) (e i)).totient:O)else 0:=by
  have N:∀(co:(Ψ r->ℕ)->O),∑d∈ci.filter (λd=>d l=1),co d=∑d∈ψ,co (Ļ l d 1):=λco=>by
    symm;refine lP (λd=>Ļ l d 1) ?_ (λ_ _ _ _ M=>funext λi=>by simpa[Ļ,i.2]using congrFun M i.1) ?_ (λ_ _=>rfl)
    ·intro d hd;obtain⟨bN,ce,χ,σ⟩:=ļ hd
     have φ:∏i,Ļ l d 1 i=∏i,d i:=by rw[Ł,ĝ]
     simp only[ci,Ŀ,đ,ě]
     refine⟨⟨λi=> ?_,φ.symm▸ce,φ.symm▸χ,φ.symm▸σ⟩,by simp[Ļ]⟩
     dsimp only[Ļ];split_ifs with h;exact Î ⟨le_rfl,q⟩
     exact Î ⟨bN ⟨i,h⟩,(Â (fM λk _=>bN k) (à d (ß ⟨i,h⟩))).trans σ⟩
    ·intro d hd;obtain⟨h8,h1⟩:=Ë hd;obtain⟨bN,ce,χ,σ⟩:=ļ h8
     let u:ξ->ℕ:=λi=>d i.1
     have M:Ļ l u 1=d:=funext λi=>by dsimp only[Ļ,u];split_ifs with h;rw[h,h1];rfl
     have φ:∏i,u i=∏i,d i:=by have:=Ł l u 1;rw[ĝ,M]at this;exact this.symm
     exact⟨u,mem_coe.mpr (by simp only[ψ,Ŀ,đ,ě];exact⟨λi=>Î ⟨bN i.1,(Â (fM λk _=>bN k) (à d (ß i.1))).trans σ⟩,φ.symm▸ce,φ.symm▸χ,φ.symm▸σ⟩),M⟩
  rw[N];refine á rfl λd _=>by
    rw[N];refine á rfl λe _=> ?_
    have κ:(∀i j:Ψ r,i≠j->Coprime (Ļ l d 1 i) (Ļ l e 1 j))↔(∀i j:ξ,i≠j->Coprime (d i) (e j)):=
     ⟨λh i j U=>by simpa[Ļ,i.2,j.2]using h i.1 j.1 λeq=>U (nF eq),
      λh i j U=>by dsimp only[Ļ];by_cases hi:i=l<;>by_cases hj:j=l<;>simp[hi,hj];exact h ⟨i,hi⟩ ⟨j,hj⟩ λeq=>U (Ć kd eq)⟩
    have cg:(∏i,fG (Ļ l d 1 i) (Ļ l e 1 i))=∏i,fG (d i) (e i):=by
     rw[show(λi=>fG (Ļ l d 1 i) (Ļ l e 1 i))=Ļ l (λi=>fG (d i) (e i)) 1 from funext λi=>by dsimp only[Ļ];split_ifs<;>simp,Ł,ĝ]
    rw[cg];by_cases J:∀i j:ξ,i≠j->Coprime (d i) (e j)
    ·rw[if_pos (κ.mpr J),if_pos J]
    ·rw[if_neg λh=>J (κ.mp h),if_neg J]
 rw[ω]
 obtain⟨η,τ⟩:=Ἑ l y o m
 set δ:=2/(b:O)+(exp (2*((r-1:ℕ):O)/(b:O))-1)
 have k3:((r-1:ℕ):O)<=r:=by exact_mod_cast kh r 1
 have Q:δ<=6*(r:O)/(b:O):=by
  have k2:=Ņ (t:=2*((r-1:ℕ):O)/(b:O)) (by positivity) (by rw[ø γ];nlinarith)
  have X:2/(b:O)<=2*(r:O)/(b:O):=Ý (by linarith) γ.le
  have h3:4*((r-1:ℕ):O)/(b:O)<=4*(r:O)/(b:O):=Ý (by linarith) γ.le
  dsimp only[δ];linarith[show 2*(2*((r-1:ℕ):O)/(b:O))=4*((r-1:ℕ):O)/(b:O) by ring,show 2*(r:O)/(b:O)+4*(r:O)/(b:O)=6*(r:O)/(b:O) by ring]
 have P:0<=δ:=by dsimp only[δ];linarith[mo (by positivity:(0:O)<=2*((r-1:ℕ):O)/b),show(0:O)<=2/b by positivity]
 have h6:δ<=1:=Q.trans (by rw[ø γ];nlinarith)
 have υ:=Ἂ (by omega) q c l y o m;dsimp only at υ
 set z:(ξ->ℕ)->O:=λv=>(Θ (∏i,v i):O)*(ľ (∏i,v i):O)*
  ∑d∈ψ.filter (λd=>∀i,v i∣d i),lam (Ļ l d 1)/((∏i,d i).totient:O)
 have A:∀v∈ψ,|z v| <=(1+δ)*Z v:=λv hv=>by
  have X:=abs_sub_abs_le_abs_sub (z v) (Z v);rw[ÿ (η v hv)]at X;linarith[υ v hv]
 have bM:=Š q h5 (λd=>lam (Ļ l d 1)) Z (1+δ) (by linarith) η τ A;dsimp only[h5]at bM
 set ν:=∑u∈ψ,(z u)^2/(ľ (∏i,u i):O);set β:=∑u∈ψ,(Z u)^2/(ľ (∏i,u i):O)
 have ι:0<=H:=å λ_ _=>by positivity
 have θ:0<=β:=å λ_ _=>ã (í _) (Á _)
 have ε:=Ż α c l Z η τ;dsimp only at ε
 have L:exp (4*((r-1:ℕ):O)/(b:O))-1<=8*(r:O)/(b:O):=by
  have X:=Ņ (t:=4*((r-1:ℕ):O)/(b:O)) (by positivity) (by rw[ø γ];nlinarith)
  have h3:8*((r-1:ℕ):O)/(b:O)<=8*(r:O)/(b:O):=Ý (by linarith) γ.le
  linarith[show 2*(4*((r-1:ℕ):O)/(b:O))=8*((r-1:ℕ):O)/(b:O) by ring]
 have ζ:β<=2*H:=ε.2.trans (Û (by linarith[show 8*(r:O)/(b:O)<=1 by rw[ø γ];nlinarith]) ι)
 have k7:|(∑d∈ψ,∑e∈ψ,if(∀i j:ξ,i≠j->Coprime (d i) (e j))then lam (Ļ l d 1)*lam (Ļ l e 1)/((∏i,fG (d i) (e i)).totient:O)else 0)-ν| <=
    (64*(r:O)^2/(b:O))*H:=by
  have cc:((fE ξ*(fE ξ-1):ℕ):O)<=(r:O)^2:=by
    rw[ŋ l];exact_mod_cast(by nlinarith[kh r 1,kh (r-1) 1]:(r-1)*(r-1-1)<=r^2)
  have Y:(∑n∈ŀ K R,(1:O)/(ľ n:O)^2)^(fE ξ*(fE ξ-1))-1<=8*(r:O)^2/(b:O):=by
    have k4:(∑n∈ŀ K R,(1:O)/(ľ n:O)^2)^(fE ξ*(fE ξ-1))<=exp (4*(r:O)^2/(b:O)):=
     (ê (å λ_ _=>by positivity) (ş α c) _).trans
       ((exp_nat_mul _ _).symm.trans_le (ð ((Û cc (by positivity)).trans_eq (by ring))))
    have X:=Ņ (t:=4*(r:O)^2/(b:O)) (by positivity) (by rw[ø γ];linarith)
    linarith[show 2*(4*(r:O)^2/(b:O))=8*(r:O)^2/(b:O) by ring]
  have B:0<=(∑n∈ŀ K R,(1:O)/(ľ n:O)^2)^(fE ξ*(fE ξ-1))-1:=by
    have W:1∈ŀ K R:=Ì ⟨Î ⟨le_rfl,q⟩,squarefree_one,jD _⟩
    have h0:1<=∑n∈ŀ K R,(1:O)/(ľ n:O)^2:=
     (by simp[ľ]:(1:O)=(1:O)/(ľ 1:O)^2).trans_le (single_le_sum (f:=λn=>(1:O)/(ľ n:O)^2) (λ_ _=>by positivity) W)
    linarith[one_le_pow₀ h0 (n:=fE ξ*(fE ξ-1))]
  exact bM.trans ((é (é (by nlinarith:(1+δ)^2<=4) Y B (by norm_num)) ζ θ (by positivity)).trans_eq (by ring))
 have k6:|ν-β| <=(36*(r:O)^2/(b:O))*H:=by
  rw[show ν-β=∑u∈ψ,((z u)^2-(Z u)^2)/(ľ (∏i,u i):O) by rw[<-fN];exact á rfl λ_ _=>by ring]
  refine(ì _ _).trans ?_
  trans∑u∈ψ,(3*δ)*((Z u)^2/(ľ (∏i,u i):O))
  · refine ç λu hu=> ?_
    rw[ħ,abs_of_nonneg (a:=(ľ (∏i,u i):O)) (Á _),show(z u)^2-(Z u)^2=(z u-Z u)*(z u+Z u) by ring,Ħ,<-mul_div_assoc]
    have h4:|z u+Z u| <=(2+δ)*Z u:=by have:=Ā (z u) (Z u);rw[ÿ (η u hu)]at this;linarith[A u hu]
    exact Ý (((é (υ u hu) h4 (ï _) (ä P (η u hu))).trans_eq (by ring)).trans
     (Û (by nlinarith:δ*(2+δ)<=3*δ) (í _))) (Á _)
  · rw[<-Ē]
    refine(é (by linarith:3*δ<=3*(6*(r:O)/(b:O))) ζ θ (by positivity)).trans ?_
    rw[show 3*(6*(r:O)/(b:O))*(2*H)=(36*(r:O)/(b:O))*H by ring]
    exact Û (Ý (by nlinarith) γ.le) ι
 have k5:|β-H| <=(8*(r:O)^2/(b:O))*H:=by
  rw[ÿ (by linarith[ε.1])]
  exact(by linarith[ε.2]:β-H<=_).trans (Û (L.trans (Ý (by nlinarith) γ.le)) ι)
 have T:=Ā ((∑d∈ψ,∑e∈ψ,if(∀i j:ξ,i≠j->Coprime (d i) (e j))then lam (Ļ l d 1)*lam (Ļ l e 1)/((∏i,fG (d i) (e i)).totient:O)else 0)-ν) (ν-H)
 have S:=Ā (ν-β) (β-H);rw[Ĵ]at T S
 linarith[show(64*(r:O)^2/(b:O))*H+(36*(r:O)^2/(b:O))*H+(8*(r:O)^2/(b:O))*H=(108*(r:O)^2/(b:O))*H by ring]
lemma Ž {r K q R:ℕ} (z:16<=r) (δ:6<=q)
  (m:∀p:ℕ,p.Prime->p<=q->p∣K)
  {c:O} (γ:0<c) (β:R=⌊exp ((r:O)*c)⌋₊)
  {g:O->O} (j:∀u,0<=g u/\g u<=1) (l:Ĉ g (Č 0))
  (α:∀u,u<0\/(r:O)^(1/4:O)<=u->g u=0) (o:Ψ r):
  let U:=ŀ K ⌊exp ((r:O)^(1/4:O)*c)⌋₊
  let S2:=∑n∈U,(g (log (n:O)/c))^2/(n.totient:O)
  let S1:=∑n∈U,g (log (n:O)/c)/(n.totient:O)
  let μ:=(∑n∈U,(log (n:O)/c)*(g (log (n:O)/c))^2/(n.totient:O))/S2
  let c7:=(∑n∈U,(log (n:O)/c)^2*(g (log (n:O)/c))^2/(n.totient:O))/S2
  0<S2->0<S1->μ<=1/3->c7<=2*(r:O)^(1/2:O)->
  let ci:=Ŀ (Ψ r) K R
  let y:(Ψ r->ℕ)->O:=λd=>∏i:Ψ r,g (log (d i:O)/c)
  let Z:({i:Ψ r//i≠o}->ℕ)->O:=λv=>
    ∑w0∈(Icc 1 R).filter (λw0=>Ļ o v w0∈ci),y (Ļ o v w0)/(w0.totient:O)
  let H:=∑u∈Ŀ {i:Ψ r//i≠o} K R,(Z u)^2/((∏i,u i).totient:O)
  H<=S2^(r-1)*S1^2/\S2^(r-1)*S1^2-H<=(6*(r:O)^2/(q:O)+18/√(r:O))*(S2^(r-1)*S1^2):=by
 intro U S2 S1 μ c7 h8 c6 c8 a7 ci y Z H
 let ζ:={i:Ψ r//i≠o};set D0:=Ŀ ζ K R;set ν:=Æ (λ_:ζ=>U)
 set w:ℕ->O:=λn=>(g (log (n:O)/c))^2/(n.totient:O)
 set κ:ℕ->O:=λn=>g (log (n:O)/c)/(n.totient:O)
 set M:O:=(r:O)^(1/4:O)
 have hr:(16:O)<=r:=by exact_mod_cast z
 have h9:(0:O)<q:=by exact_mod_cast(by omega:0<q)
 have b9:M<=(r:O)/4:=ἇ z
 have ξ:∑v∈ν,∏i:ζ,w (v i)=S2^(r-1):=by
  dsimp only[ν];rw[<-gD (t:=λ_:ζ=>U) (f:=λ_ n=>w n),ģ,Ě,ŋ o]
 have B:∀v,Z v=(∏i:ζ,g (log (v i:O)/c))*∑w0∈(Icc 1 R).filter (λw0=>Ļ o v w0∈ci),κ w0:=λv=>by
  dsimp only[Z,κ];rw[Ē];refine á rfl λw0 _=> ?_
  have W:y (Ļ o v w0)=g (log (w0:O)/c)*∏i:ζ,g (log (v i:O)/c):=by
    dsimp only[y];rw[<-fQ univ _ (ß o)];congr 1; · simp[Ļ]
    ·exact oh (λi hi=>(⟨i,(Ñ hi).1⟩:ζ)) (λ_ _=>ß _) (λ_ _ _ _ h=>Ć kd h)
       (λi _=>⟨i.1,Ò ⟨i.2,ß _⟩,rfl⟩) λi hi=>by simp[Ļ,(Ñ hi).1]
  rw[W];ring
 have A:∀n:ℕ,1<=n->c0 n->n.Coprime K->g (log (n:O)/c)≠0->n∈U:=λn hn b2 hc P=>by
  have b4:log (n:O)/c<M:=by by_contra h;exact P (α _ (iE (not_lt.mp h)))
  refine Ì ⟨Î ⟨hn,jg ?_⟩,b2,hc⟩
  rw[<-exp_log (show(0:O)<n by exact_mod_cast hn)];exact(exp_lt_exp.mpr ((div_lt_iff₀ γ).mp b4)).le
 constructor
 ·have h4:∀v∈D0,(Z v)^2/((∏i,v i).totient:O)<=if v∈ν then(∏i:ζ,w (v i))*S1^2 else 0:=λv hv=>by
    rw[B v]
    have h7:∑w0∈(Icc 1 R).filter (λw0=>Ļ o v w0∈ci),κ w0<=S1:=by
     rw[show∑w0∈(Icc 1 R).filter (λw0=>Ļ o v w0∈ci),κ w0=
         ∑w0∈((Icc 1 R).filter (λw0=>Ļ o v w0∈ci)).filter (λw0=>w0∈U),κ w0 by
       symm;rw[gj];refine á rfl λw0 σ=> ?_
       by_cases hU:w0∈U; · rw[if_pos hU]
       · rw[if_neg hU];have k4:=ļ (Ë σ).2
         have ρ:w0∣∏i,Ļ o v w0 i:=by rw[Ł];exact ą _ _
         have P:g (log (w0:O)/c)=0:=by by_contra D;exact hU (A w0 (Í (Ë σ).1).1 (k4.2.1.squarefree_of_dvd ρ) (k4.2.2.1.coprime_dvd_left ρ) D)
         dsimp only[κ];rw[P,zero_div]]
     exact Ú (λ_ h=>(Ë h).2) λ_ _ _=>ã (j _).1 (Á _)
    by_cases G:v∈ν
    ·rw[if_pos G,mul_pow,mul_div_right_comm,ἁ (ļ hv).2.1,Ė,<-ĭ,<-Ĭ]
     exact Ü (ê (å λ_ _=>ã (j _).1 (Á _)) h7 2)
       (æ λ_ _=>ã (í _) (Á _))
    ·rw[if_neg G];simp only[ν,ě,pI]at G;obtain⟨i,hi⟩:=G;obtain⟨ι,ψ,h2,_⟩:=ļ hv
     have P:g (log (v i:O)/c)=0:=by by_contra D;exact hi (A (v i) (ι i) (ψ.squarefree_of_dvd (à v (ß i))) (h2.coprime_dvd_left (à v (ß i))) D)
     rw[kY (ß i) P];simp
  trans∑v∈ν,(∏i:ζ,w (v i))*S1^2
  · refine(ç h4).trans ?_
    rw[<-Ĕ];exact Ú (λ_ h=>(Ë h).2) λ_ _ _=>ä (æ λ_ _=>ã (í _) (Á _)) (í _)
  · rw[<-ē,ξ]
 ·set ε:=ν.filter (λv=>c0 (∏i,v i)/\∑i:ζ,log (v i:O)/c<=(r:O)-M)
  set η:(ζ->ℕ)->O:=λv=>∑w0∈U.filter (λw0=>¬Coprime w0 (∏i,v i)),κ w0
  have φ:ε⊆D0:=λu hu=>ż γ β (by linarith[kG (by linarith:(0:O)<=r) (1/4:O)]) (É (Ë hu).1) (Ë hu).2.1 (Ë hu).2.2
  have τ:∑v∈ν.filter (λv=>¬(c0 (∏i,v i)/\∑i:ζ,log (v i:O)/c<=(r:O)-M)),∏i:ζ,w (v i)<=
     (2*(r:O)^2/(q:O)+18/√(r:O))*S2^(r-1):=by
    let e:Ψ (r-1)≃ζ:=(kp (ŋ o)).symm
    rw[show∑v∈ν.filter (λv=>¬(c0 (∏i,v i)/\∑i:ζ,log (v i:O)/c<=(r:O)-M)),∏i:ζ,w (v i)=
       ∑u∈(Æ (λ_:Ψ (r-1)=>U)).filter (λu=>¬(c0 (∏i,u i)/\∑i,log (u i:O)/c<=(r:O)-M)),∏i:Ψ (r-1),w (u i) by
     symm;refine lP (λu i=>u (e.symm i)) ?_ (λ_ _ _ _ b7=>funext λk=>by simpa using congrFun b7 (e k)) ?_ λu _=>(e.symm.prod_comp (λk=>w (u k))).symm
     · intro u hu;obtain⟨b1,k7⟩:=Ë hu
       refine Ì ⟨Ê λi=>É b1 _,?_⟩
       rwa[e.symm.prod_comp u,e.symm.sum_comp (λk=>log (u k:O)/c)]
     · intro v hv;obtain⟨cg,k7⟩:=Ë hv
       refine⟨λk=>v (e k),mem_coe.mpr (Ì ⟨Ê λk=>É cg _,?_⟩),funext λi=>by simp⟩
       rwa[e.prod_comp v,e.sum_comp (λi=>log (v i:O)/c)]]
    have C:((r-1:ℕ):O)<=r:=by exact_mod_cast kh r 1
    have a8:0<=μ:=ã (å λn hn=>ã (ä (ã (ò (by exact_mod_cast(Í (Ë hn).1).1)) γ.le) (í _)) (Á _)) h8.le
    exact Ũ z (kh r 1) (by omega) m γ j l ((r:O)-M) h8 (by nlinarith) a7
  have h0:∀v∈ε,(∏i:ζ,w (v i))*(S1^2-2*S1*η v)<=(Z v)^2/((∏i,v i).totient:O):=λv hv=>by
    obtain⟨cg,ψ,k8⟩:=Ë hv;have k5:=É cg
    have L:U.filter (λw0=>Coprime w0 (∏i,v i))⊆(Icc 1 R).filter (λw0=>Ļ o v w0∈ci):=λw0 σ=>by
     obtain⟨bN,a1⟩:=Ë σ;obtain⟨k3,k2,a9⟩:=Ë bN
     have ι:∀i,1<=v i:=λi=>(Í (Ë (k5 i)).1).1;have bM:1<=w0:=(Í k3).1
     have ω:w0*∏i,v i<=R:=by
       rw[β];refine jg ?_
       have b5:log (w0:O)<=M*c:=(ñ (by exact_mod_cast bM) ((kA (ā _).le).mp (Í k3).2)).trans_eq (log_exp _)
       have b6:log ((∏i,v i:ℕ):O)<=((r:O)-M)*c:=by
         rw[Ė,pj λi _=>by exact_mod_cast(ϰ (by have:=ι i;omega)).ne']
         have:=Û k8 γ.le;rwa[ē,á rfl λi _=>div_mul_cancel₀ _ γ.ne']at this
       rw[<-exp_log (show(0:O)<(w0*∏i,v i:ℕ) by exact_mod_cast gN bM (fM λi _=>ι i)),
         ė,log_mul (by exact_mod_cast(by omega:w0≠0)) (by exact_mod_cast(fM λi _=>ι i).ne')]
       exact ð (by linarith)
     have as:∏i,Ļ o v w0 i=w0*∏i,v i:=Ł o v w0
     refine Ì ⟨Î ⟨bM,(i6 w0 (fM λi _=>ι i)).trans ω⟩,?_⟩
     simp only[ci,Ŀ,đ,ě]
     refine⟨λi=> ?_,as.symm▸Nat.squarefree_mul_iff.mpr ⟨a1,k2,ψ⟩,
       as.symm▸a9.mul_left (û λk _=>(Ë (k5 k)).2.2),as.symm▸ω⟩
     dsimp only[Ļ];split_ifs with h
     · exact Î ⟨bM,(i6 w0 (fM λk _=>ι k)).trans ω⟩
     · exact Î ⟨ι ⟨i,h⟩,((Â (fM λk _=>ι k) (à v (ß ⟨i,h⟩))).trans (kU _ bM)).trans ω⟩
    have E:=ý U (λw0=>Coprime w0 (∏i,v i)) κ
    have J:S1-η v<=∑w0∈(Icc 1 R).filter (λw0=>Ļ o v w0∈ci),κ w0:=by
     linarith[Ú L (f:=κ) λ_ _ _=>ã (j _).1 (Á _)]
    have T:0<=S1-η v:=by linarith[sum_nonneg (s:=U.filter (λw0=>Coprime w0 (∏i,v i))) (f:=κ) λ_ _=>ã (j _).1 (Á _)]
    rw[B v,mul_pow,mul_div_right_comm,ἁ ψ,Ė,<-ĭ,<-Ĭ]
    exact Ü (by nlinarith[ê T J 2,í (η v)]) (æ λ_ _=>ã (í _) (Á _))
  have ce:∑v∈ν,(∏i:ζ,w (v i))*η v<=(2*(r:O)/(q:O))*S2^(r-1)*S1:=by
    have Q:∀v:ζ->ℕ,η v<=∑i:ζ,∑w0∈U.filter (λw0=>¬Coprime w0 (v i)),κ w0:=λv=>
     (Ú (λw0 σ=>by
       obtain⟨bN,υ⟩:=Ë σ;rw[kX]at υ;push Not at υ;obtain⟨i,_,hi⟩:=υ
       exact mem_biUnion.mpr ⟨i,ß _,Ì ⟨bN,hi⟩⟩) λ_ _ _=>ã (j _).1 (Á _)).trans
     (Ň univ _ κ λ_=>ã (j _).1 (Á _))
    have h1:∑v∈ν,(∏i:ζ,w (v i))*η v<=∑i:ζ,∑v∈ν,(∏k:ζ,w (v k))*∑w0∈U.filter (λw0=>¬Coprime w0 (v i)),κ w0:=by
     refine(ç λv _=>Ü (Q v) (æ λ_ _=>ã (í _) (Á _))).trans_eq ?_
     simp_rw[Ē];exact jK
    have X:∀i:ζ,∑v∈ν,(∏k:ζ,w (v k))*∑w0∈U.filter (λw0=>¬Coprime w0 (v i)),κ w0<=(2/(q:O))*S2^(r-1)*S1:=λi=>by
     let cc:={k:ζ//k≠i};let c5:=Æ (λ_:cc=>U)
     have Y:fE cc=r-2:=by
       have:fE cc=fE ζ-1:=by simp[cc,j3]
       rw[this,ŋ o];omega
     have k9:∑v∈ν,(∏k:ζ,w (v k))*∑w0∈U.filter (λw0=>¬Coprime w0 (v i)),κ w0=
         (∑ab∈(U×ˢ U).filter (λab=>¬Coprime ab.1 ab.2),w ab.1*κ ab.2)*∑u∈c5,∏k:cc,w (u k):=by
       rw[ē];simp_rw[Ē]
       trans∑co∈ν.sigma (λv=>U.filter (λw0=>¬Coprime w0 (v i))),(∏k:ζ,w (co.1 k))*κ co.2
       · rw[sum_sigma]
       · simp_rw[<-mQ]
         refine lX (λco=>((co.1 i,co.2),λk:cc=>co.1 k.1)) (λx=>⟨λk=>if h:k=i then x.1.1 else x.2 ⟨k,h⟩,x.1.2⟩) ?_ ?_ ?_ ?_ ?_
         · intro co b0;obtain⟨cg,σ⟩:=mem_sigma.mp b0;obtain⟨bN,υ⟩:=Ë σ
           exact Ð ⟨Ì ⟨Ð ⟨É cg _,bN⟩,λhc=>υ hc.symm⟩,Ê λk=>É cg k.1⟩
         · intro x hx;obtain⟨S,hu⟩:=Ï hx;obtain⟨as,υ⟩:=Ë S;obtain⟨ha,hb⟩:=Ï as
           refine mem_sigma.mpr ⟨Ê λk=> ?_,Ì ⟨hb,by simp[nt,υ]⟩⟩
           dsimp only;split_ifs<;>[exact ha;exact É hu _]
         · intro co _;exact oG (funext λk=>by dsimp only;split_ifs with h;rw[h];rfl) (heq_of_eq rfl)
         · intro x _;exact iJ (iJ (by simp) rfl) (funext λk=>by dsimp only;simp[k.2])
         · intro co _;rw[<-fQ univ (λk=>w (co.1 k)) (ß i),
            show∏k∈univ.erase i,w (co.1 k)=∏k:cc,w (co.1 k.1) from oh (λk hk=>(⟨k,(Ñ hk).1⟩:cc)) (λ_ _=>ß _)
             (λ_ _ _ _ h=>Ć kd h) (λk _=>⟨k.1,Ò ⟨k.2,ß _⟩,rfl⟩) (λ_ _=>rfl)];ring
     rw[k9,show∑u∈c5,∏k:cc,w (u k)=S2^(r-2) by dsimp only[c5];rw[<-gD (t:=λ_:cc=>U) (f:=λ_ n=>w n),ģ,Ě,Y]]
     have b3:=ř (N:=⌊exp (M*c)⌋₊) (by omega) m (λn=>(g (log (n:O)/c))^2) (λn=>g (log (n:O)/c))
       (λ_=>í _) (λ_=>(j _).1) (λa b ha S=>ê (j _).1 (Ś γ l ha S) 2) (λ_ _ ha S=>Ś γ l ha S)
     refine(Û b3 (î h8.le _)).trans_eq ?_
     rw[show(2/(q:O))*S2*S1*S2^(r-2)=(2/(q:O))*(S2*S2^(r-2))*S1 by ring,<-pow_succ',show r-2+1=r-1 by omega]
    exact((h1.trans (ç λi _=>X i)).trans_eq (by rw[ĥ,Ě,ŋ o,Ĝ])).trans
     ((Û (show((r-1:ℕ):O)<=(r:O) by exact_mod_cast kh r 1) (by positivity)).trans_eq (by ring))
  have a3:∑v∈ε,(∏i:ζ,w (v i))*(S1^2-2*S1*η v)<=H:=
    (ç h0).trans (Ú φ λ_ _ _=>by positivity)
  have a0:∑v∈ε,(∏i:ζ,w (v i))*(S1^2-2*S1*η v)=
     (∑v∈ε,∏i:ζ,w (v i))*S1^2-2*S1*∑v∈ε,(∏i:ζ,w (v i))*η v:=by
    simp_rw[mul_sub];rw[ĕ,<-ē,fR (s:=ε)];congr 1;exact á rfl λ_ _=>by ring
  have χ:∑v∈ε,(∏i:ζ,w (v i))*η v<=(2*(r:O)/(q:O))*S2^(r-1)*S1:=
    (Ú (gr _ _) λ_ _ _=>ä (æ λ_ _=>ã (í _) (Á _))
     (å λ_ _=>ã (j _).1 (Á _))).trans ce
  have θ:=ý ν (λv=>c0 (∏i,v i)/\∑i:ζ,log (v i:O)/c<=(r:O)-M) (λv=>∏i:ζ,w (v i))
  rw[ξ]at θ
  have k1:2*S1*∑v∈ε,(∏i:ζ,w (v i))*η v<=(4*(r:O)^2/(q:O))*(S2^(r-1)*S1^2):=
    ((Ü χ (by linarith)).trans_eq (by ring:2*S1*((2*(r:O)/(q:O))*S2^(r-1)*S1)=(4*(r:O)/(q:O))*(S2^(r-1)*S1^2))).trans
     (Û (Ý (by nlinarith) h9.le) (by positivity))
  have h5:=Û τ (í S1)
  have k6:(∑v∈ε,∏i:ζ,w (v i))*S1^2+
     (∑v∈ν.filter (λv=>¬(c0 (∏i,v i)/\∑i:ζ,log (v i:O)/c<=(r:O)-M)),∏i:ζ,w (v i))*S1^2=S2^(r-1)*S1^2:=by rw[<-add_mul,θ]
  linarith[show(4*(r:O)^2/(q:O))*(S2^(r-1)*S1^2)+(2*(r:O)^2/(q:O)+18/√(r:O))*S2^(r-1)*S1^2=(6*(r:O)^2/(q:O)+18/√(r:O))*(S2^(r-1)*S1^2) by ring]
lemma ἄ {r K h R:ℕ} (l:16<=r) (t:6<=h) (q:4*r^2<=h)
  (o:1<=R) (a:∀p:ℕ,p.Prime->p<=h->p∣K)
  {c:O} (s:0<c) (m:R=⌊exp ((r:O)*c)⌋₊)
  {g:O->O} (k:∀u,0<=g u/\g u<=1) (b:Ĉ g (Č 0))
  (f:∀u,u<0\/(r:O)^(1/4:O)<=u->g u=0):
  let M:O:=(r:O)^(1/4:O)
  let U:=(Icc 1 ⌊exp (M*c)⌋₊).filter (λn=>c0 n/\n.Coprime K)
  let S2:=∑n∈U,(g (log (n:O)/c))^2/(n.totient:O)
  let S1:=∑n∈U,g (log (n:O)/c)/(n.totient:O)
  let μ:=(∑n∈U,(log (n:O)/c)*(g (log (n:O)/c))^2/(n.totient:O))/S2
  let H:=(∑n∈U,(log (n:O)/c)^2*(g (log (n:O)/c))^2/(n.totient:O))/S2
  0<S2->0<S1->μ<=1/3->H<=2*(r:O)^(1/2:O)->
  let ci:=Ŀ (Ψ r) K R
  let y:(Ψ r->ℕ)->O:=λd=>∏i:Ψ r,g (log (d i:O)/c)
  let lam:(Ψ r->ℕ)->O:=λd=>(Θ (∏i,d i):O)*((∏i,d i:ℕ):O)*
    ∑w∈ci.filter (λw=>∀i,d i∣w i),y w/((∏i,w i).totient:O)
  |(∑d∈ci,∑e∈ci,if(∀i j:Ψ r,i≠j->Coprime (d i) (e j))then lam d*lam e/((∏i,fG (d i) (e i):ℕ):O)else 0)-S2^r| <=(20*(r:O)^2/(h:O)+20/√(r:O))*S2^r/\
  ∀i₀:Ψ r,
    |(∑d∈ci.filter (λd=>d i₀=1),∑e∈ci.filter (λe=>e i₀=1),if(∀i j:Ψ r,i≠j->Coprime (d i) (e j))then lam d*lam e/((∏i,fG (d i) (e i)).totient:O)else 0)-S2^(r-1)*S1^2| <=
     (200*(r:O)^2/(h:O)+20/√(r:O))*(S2^(r-1)*S1^2):=by
 intro M U S2 S1 μ H ε ι ξ γ ci y lam
 refine⟨Ἇ l t q o a s m k b f ε ξ γ,λi₀=> ?_⟩
 have α:∀d∈ci,0<=y d:=λ_ _=>æ λ_ _=>(k _).1
 have z:∀u∈ci,∀w∈ci,(∀i,u i∣w i)->y w<=y u:=λu υ w τ θ=>
  è (λ_ _=>(k _).1) λi _=>Ś s b ((ļ υ).1 i) (Â ((ļ τ).1 i) (θ i))
 have σ:=ů l t q o a i₀ y α z
 have η:=Ž l t a s m k b f i₀ ε ι ξ γ
 dsimp only at σ η
 set Z:({i:Ψ r//i≠i₀}->ℕ)->O:=λv=>∑ζ∈(Icc 1 R).filter (λζ=>Ļ i₀ v ζ∈ci),y (Ļ i₀ v ζ)/(ζ.totient:O)
 set x:=∑u∈Ŀ {i:Ψ r//i≠i₀} K R,(Z u)^2/((∏i,u i).totient:O)
 have β:(0:O)<h:=by exact_mod_cast(by omega:0<h)
 have ν:|(∑d∈ci.filter (λd=>d i₀=1),∑e∈ci.filter (λe=>e i₀=1),if(∀i j:Ψ r,i≠j->Coprime (d i) (e j))then lam d*lam e/((∏i,fG (d i) (e i)).totient:O)else 0)-x| <=
    (108*(r:O)^2/(h:O))*(S2^(r-1)*S1^2):=σ.trans (Ü η.1 (by positivity))
 have κ:|x-S2^(r-1)*S1^2| <=(6*(r:O)^2/(h:O)+18/√(r:O))*(S2^(r-1)*S1^2):=
  abs_le.mpr ⟨by linarith[η.2],by linarith[η.1,show(0:O)<=(6*(r:O)^2/(h:O)+18/√(r:O))*(S2^(r-1)*S1^2) by positivity]⟩
 have δ:=Ā ((∑d∈ci.filter (λd=>d i₀=1),∑e∈ci.filter (λe=>e i₀=1),if(∀i j:Ψ r,i≠j->Coprime (d i) (e j))then lam d*lam e/((∏i,fG (d i) (e i)).totient:O)else 0)-x) (x-S2^(r-1)*S1^2)
 rw[Ĵ]at δ
 have ρ:(114*(r:O)^2/(h:O)+18/√(r:O))*(S2^(r-1)*S1^2)<=(200*(r:O)^2/(h:O)+20/√(r:O))*(S2^(r-1)*S1^2):=
  Û (add_le_add (Ý (by nlinarith) β.le)
    (Ý (by norm_num) (iu _))) (by positivity)
 linarith[show(108*(r:O)^2/(h:O))*(S2^(r-1)*S1^2)+(6*(r:O)^2/(h:O)+18/√(r:O))*(S2^(r-1)*S1^2)=(114*(r:O)^2/(h:O)+18/√(r:O))*(S2^(r-1)*S1^2) by ring]
lemma ũ {a b:ℤ} (d:a<=b) {m:ℕ} (e:1<=m) (c:Φ m):
  |(((Icc a b).filter (λn:ℤ=>(n:Φ m)=c)).card:O)-((b-a+1:ℤ):O)/m| <=1:=by
 have:c1 m:=⟨by omega⟩
 have s:0< m:=by omega
 let h:=(c-(a:Φ m)).val
 have w:h< m:=lK _
 let L:=(b-a+1).toNat
 have ε:(L:ℤ)=b-a+1:=jL (by omega)
 let q:=L/m;let f:=L%m
 have u:L=q*m+f:=by rw[ĩ];exact(lf L m).symm
 have o:f< m:=mod_lt L s
 let K:=if h<f then q+1 else q
 have j:((Icc a b).filter (λn:ℤ=>(n:Φ m)=c)).card=K:=by
  rw[<-card_range K];symm
  refine mR (λk _=>a+((k*m+h:ℕ):ℤ)) (λk v=> ?_)
    (λθ _ η _ δ=>Nat.eq_of_mul_eq_mul_right s (by omega)) (λn y=> ?_)
  · rw[mem_range]at v
    have γ:k*m+h<L:=by
     dsimp only[K]at v;split_ifs at v
     · rcases eq_or_lt_of_le (by omega:k<=q)with rfl | H
       · omega
       · have:=lN m H;nlinarith
     · have:=lN m v;nlinarith
    refine Ì ⟨Î ⟨by omega,by omega⟩,?_⟩
    push_cast;rw[ZMod.natCast_self,ğ,Ġ,jj,add_sub_cancel]
  · rw[đ,ġ]at y
    let t:=(n-a).toNat
    have z:(t:ℤ)=n-a:=jL (by omega)
    have g:(t:Φ m)=(h:Φ m):=by
     have ζ:((t:ℤ):Φ m)=(n:Φ m)-(a:Φ m):=by rw[z];push_cast;rfl
     rw[jj,<-y.2];simpa using ζ
    have p:t%m=h:=by
     have:=Ć ZMod.val g
     rwa[nv,nv,Nat.mod_eq_of_lt w]at this
    have l:(t/m)*m+h=t:=by rw[ĩ,<-p];exact lf t m
    refine⟨t/m,mem_range.mpr ?_,by omega⟩
    have β:t/m<=q:=lL (by omega)
    dsimp only[K];split_ifs with H
    ·omega
    ·by_contra G;rw[show t/m=q by omega]at l;omega
 rw[j,<-ε]
 have r:(0:O)< m:=by positivity
 have x:((L:ℤ):O)/m=(q:O)+(f:O)/m:=by
  have:((L:ℤ):O)=(q:O)*m+f:=by exact_mod_cast u
  rw[this,add_div,mul_div_cancel_right₀ _ r.ne']
 have α:(f:O)/m<=1:=(ø r).mpr (by exact_mod_cast o.le)
 rw[x];dsimp only[K];split_ifs<;>(push_cast;rw[abs_le];constructor<;>linarith[show(0:O)<=(f:O)/m by positivity])
lemma ŗ {ι:Type*} [ć ι] (s:Ξ ι) (m:ι->ℕ)
  (c:∀i∈s,∀j∈s,i≠j->Coprime (m i) (m j)):
  Nonempty (Φ (∏i∈s,m i)≃+*(∀i:s,Φ (m i.1))):=by
 induction s using È with
 | empty=>
  rw[prod_empty]
  exact⟨o1 (qf λi=>(l4 i.1 i.2).elim)
    ⟨λa b _=>gI a b,λ_=>⟨0,funext λi=>(l4 i.1 i.2).elim⟩⟩⟩
 | @insert i s hi ih=>
  obtain⟨es⟩:=ih λj d k n g=>c j (Ø d) k (Ø n) g
  have l:Coprime (m i) (∏j∈s,m j):=ü λj d=>
    c i (Ù _ _) j (Ø d) (λe=>hi (e▸d))
  let o:Φ (m i)×(∀j:↥s,Φ (m j.1))≃+*(∀j:↥(insert i s),Φ (m j.1)):=
    {toFun:=λx j=>if h:j.1=i then cast (Ć (λk=>Φ (m k)) h.symm) x.1 else x.2 ⟨j.1,(mem_insert.mp j.2).resolve_left h⟩
     invFun:=λf=>(f ⟨i,Ù _ _⟩,λj=>f ⟨j.1,Ø j.2⟩)
     left_inv:=λ ⟨a,b⟩=>iJ (by simp) (funext λj=>by dsimp only;rw[dif_neg (show j.1≠i from λh=>hi (h▸j.2))])
     right_inv:=λf=>funext λ ⟨j,d⟩=>by dsimp only;split_ifs with h;subst h;rfl;rfl
     map_mul':=λx y=>funext λ ⟨j,d⟩=>by dsimp only;split_ifs with h;subst h;simp;simp[h]
     map_add':=λx y=>funext λ ⟨j,d⟩=>by dsimp only;split_ifs with h;subst h;simp;simp[h]}
  exact⟨((l5 (prod_insert hi)).trans (jl l)).trans
    ((pz (p7 _) es).trans o)⟩
lemma ἤ {W:ℕ} (a:c0 W):Nonempty (Φ W≃+*(∀s:W.primeFactors,Φ s.1)):=by
 obtain⟨e⟩:=ŗ W.primeFactors id λs d t c b=>
  (ik (ϱ d) (ϱ c)).mpr b
 exact⟨(l5 (ϵ a).symm).trans e⟩
lemma ἕ {ι:Type*} [ć ι] (s:Ξ ι) (m:ι->ℕ)
  (b:∀i∈s,∀j∈s,i≠j->Coprime (m i) (m j)) (a:ι->ℤ):
  ∃c:Φ (∏i∈s,m i),∀n:ℤ,(n:Φ (∏i∈s,m i))=c↔∀i∈s,(m i:ℤ)∣n-a i:=by
 obtain⟨e⟩:=ŗ s m b
 refine⟨e.symm (λi=>(a i.1:Φ (m i.1))),λn=> ?_⟩
 rw[<-e.injective.eq_iff,e.apply_symm_apply,funext_iff]
 simp only[map_intCast,Pi.intCast_apply,Subtype.forall]
 exact forall₂_congr λi _=>by rw[eq_comm,ZMod.intCast_eq_intCast_iff_dvd_sub]
lemma ž {ι:Type*} [ć ι] (s:Ξ ι) (m:ι->ℕ)
  (a:∀i∈s,∀j∈s,i≠j->Coprime (m i) (m j)) (u:∀i,(Φ (m i))ˣ):
  ∃U:(Φ (∏i∈s,m i))ˣ,∀p:ℕ,(p:Φ (∏i∈s,m i))=(U:Φ (∏i∈s,m i))↔
     ∀i∈s,(p:Φ (m i))=(u i:Φ (m i)):=by
 obtain⟨e⟩:=ŗ s m a
 let U:=pT e.symm.toRingHom.toMonoidHom
  ⟨λi:s=>(u i.1:Φ (m i.1)),λi=>(↑(u i.1)⁻¹:Φ (m i.1)),
    funext λi=>ou _,funext λi=>ov _⟩
 refine⟨U,λp=> ?_⟩
 have b:e (U:Φ (∏i∈s,m i))=λi:↥s=>(u i.1:Φ (m i.1)):=e.apply_symm_apply _
 rw[<-e.injective.eq_iff,b,funext_iff];simp only[map_natCast,Pi.natCast_apply,Subtype.forall]
lemma ἠ {r W p:ℕ} [c1 W] (d:c0 W)
  (c:∀s∈W.primeFactors,¬s∣p) (h:Ψ r->ℕ):
  ((univ:Ξ (Φ W)).filter (λa=>∀i:Ψ r,IsUnit (a+(h i:Φ W)*p))).card=
    ∏s∈W.primeFactors,(s-(univ.image (λi:Ψ r=>(h i:Φ s))).card):=by
 have:∀s:W.primeFactors,c1 s.1:=λs=>⟨(ϱ s.2).ne_zero⟩
 obtain⟨e⟩:=ἤ d
 let j:∀s:W.primeFactors,Ξ (Φ s.1):=
  λs=>univ.filter (λa=>∀i:Ψ r,IsUnit (a+(h i:Φ s.1)*p))
 have f:∀a:Φ W,(∀i,IsUnit (a+(h i:Φ W)*p))↔e a∈Æ j:=λa=>by
  simp only[ě,j,đ,ß,ĵ]
  exact⟨λg s i=>by simpa using(g i).map (oT (n9 _ s) e.toRingHom),
    λg i=>by simpa using(Pi.isUnit_iff.mpr λs=>by simpa using g s i:IsUnit (e (a+(h i:Φ W)*p))).map e.symm.toRingHom⟩
 rw[mR (λa _=>e a) (λa g=>(f a).mp (Ë g).2) (λ_ _ _ _ h=>e.injective h)
    (λb q=>⟨e.symm b,Ì ⟨ß _,(f _).mpr (by simpa using q)⟩,e.apply_symm_apply b⟩),lA,lQ,<-nH W.primeFactors]
 refine â rfl λs _=> ?_
 have:Fact s.1.Prime:=⟨ϱ s.2⟩
 have m:(p:Φ s.1)≠0:=λo=>c s.1 s.2 ((iZ p s.1).mp o)
 let k:=(univ.image (λi:Ψ r=>(h i:Φ s.1))).image (λx=>-(x*(p:Φ s.1)))
 have l:j s=univ\k:=by
  ext a;simp only[j,k,đ,ß,ĵ,mem_sdiff,mem_image,isUnit_iff_ne_zero,not_exists,not_and]
  exact⟨λg x ⟨i,hxi⟩ hax=>g i (by rw[<-hax,<-hxi,neg_add_cancel]),
    λg i o=>g (h i) ⟨i,rfl⟩ (eq_neg_of_add_eq_zero_left o).symm⟩
 rw[l,lR (subset_univ _),Ě,lS,card_image_of_injective _ λ_ _ n=>mul_right_cancel₀ m (neg_inj.mp n)]
lemma ἡ {r W q:ℕ} [c1 W] (d:c0 W)
  (c:∀s∈W.primeFactors,¬s∣q) (h:Ψ r->ℕ) (a:Ψ r):
  ((univ:Ξ ((Φ W)ˣ)).filter (λu:(Φ W)ˣ=>∀i:Ψ r,IsUnit ((q:Φ W)+((h i:Φ W)-h a)*(u:Φ W)))).card=
    ∏s∈W.primeFactors,(s-(univ.image (λi:Ψ r=>(h i:Φ s))).card):=by
 have:∀s:W.primeFactors,c1 s.1:=λs=>⟨(ϱ s.2).ne_zero⟩
 obtain⟨e⟩:=ἤ d
 let α:(Φ W)ˣ≃*(∀s:W.primeFactors,(Φ s.1)ˣ):=(Units.mapEquiv e.toMulEquiv).trans pU
 let p:∀s:W.primeFactors,Ξ ((Φ s.1)ˣ):=
  λs=>univ.filter (λu:(Φ s.1)ˣ=>∀i:Ψ r,IsUnit ((q:Φ s.1)+((h i:Φ s.1)-h a)*(u:Φ s.1)))
 have j:∀u:(Φ W)ˣ,(∀i,IsUnit ((q:Φ W)+((h i:Φ W)-h a)*(u:Φ W)))↔α u∈Æ p:=λu=>by
  simp only[ě,p,đ,ß,ĵ]
  exact⟨λl s i=>by simpa[α]using(l i).map (oT (n9 _ s) e.toRingHom),
    λl i=>by simpa using(Pi.isUnit_iff.mpr λs=>by simpa[α]using l s i:IsUnit (e ((q:Φ W)+(h i-h a)*u))).map e.symm.toRingHom⟩
 rw[mR (λu _=>α u) (λu l=>(j u).mp (Ë l).2) (λ_ _ _ _ h=>α.injective h)
    (λb ι=>⟨α.symm b,Ì ⟨ß _,(j _).mpr (by simpa using ι)⟩,α.apply_symm_apply b⟩),lA,lQ,<-nH W.primeFactors]
 refine â rfl λs _=> ?_
 have:Fact s.1.Prime:=⟨ϱ s.2⟩
 have v:(q:Φ s.1)≠0:=λδ=>c s.1 s.2 ((iZ q s.1).mp δ)
 let k:=univ.image (λi:Ψ r=>(h i:Φ s.1))
 let β:=k.erase (h a:Φ s.1)
 have o:1<=k.card:=card_pos.mpr ⟨_,mem_image_of_mem _ (ß a)⟩
 let f:Φ s.1->Φ s.1:=λx=>-(q:Φ s.1)*(x-(h a:Φ s.1))⁻¹
 let m:Ξ ((Φ s.1)ˣ):=univ.filter (λu=>(u:Φ s.1)∈β.image f)
 have γ:p s=univ\m:=by
  ext u;simp only[p,m,β,k,đ,ß,ĵ,mem_sdiff,mem_image,jY,isUnit_iff_ne_zero,not_exists,not_and]
  constructor
  · intro l x ⟨n,i,ε⟩ θ
    apply l i;rw[<-θ,ε];dsimp only[f]
    rw[mul_comm (x-(h a:Φ s.1)),Ĩ,inv_mul_cancel₀ (sub_ne_zero.mpr n),Ğ,add_neg_cancel]
  · intro l i δ
    have n:(h i:Φ s.1)≠(h a:Φ s.1):=λw=>v (by simpa[w]using δ)
    have t:=sub_ne_zero.mpr n
    refine l (h i) ⟨n,i,rfl⟩ (Eq.symm (mul_left_cancel₀ t ?_))
    dsimp only[f];rw[mul_comm (-(q:Φ s.1)),<-Ĩ,mul_inv_cancel₀ t,ĝ]
    exact eq_neg_of_add_eq_zero_right δ
 have g:m.card=β.card:=
  (mR (λ (u:(Φ s.1)ˣ) _=>(u:Φ s.1)) (λ_ l=>(Ë l).2) (λ_ _ _ _ h=>lT h)
    λy ζ=>by
     obtain⟨x,η,rfl⟩:=mem_image.mp ζ
     exact⟨Units.mk0 _ (mul_ne_zero (neg_ne_zero.mpr v) (inv_ne_zero (sub_ne_zero.mpr (Ñ η).1))),Ì ⟨ß _,ζ⟩,rfl⟩).trans
    (card_image_of_injOn λ_ _ _ _ w=>sub_left_inj.mp (inv_injective (mul_left_cancel₀ (neg_ne_zero.mpr v) w)))
 rw[γ,lR (subset_univ _),Ě,iI,gW (ϱ s.2),g,iB (mem_image_of_mem _ (ß a))]
 have z:k.card<=s.1:=by simpa[lS]using ji k
 dsimp only[k]at o z⊢;omega
def ł {r:ℕ} (h:Ψ r->ℕ) (T:Ξ ℤ) (W:ℕ)
  (ci:Ξ (Ψ r->ℕ)) (lam:(Ψ r->ℕ)->O) (p:ℕ) (n:ℤ):O:=
 if n∈T/\∀i:Ψ r,IsUnit ((n+(h i:ℤ)*p:ℤ):Φ W)then
  (∑d∈ci.filter (λd=>∀i:Ψ r,(d i:ℤ)∣n+(h i:ℤ)*p),lam d)^2
 else 0
lemma ő {r K t R p:ℕ}
  (a:∀s:ℕ,s.Prime->s<=t->s∣K)
  (u:2*r^2<=t) (v:p.Prime) (w:R<p)
  (h:Ψ r->ℕ) (c:ir h) (b:∀i,h i<=2*r^2)
  {d e:Ψ r->ℕ} (g:(∏i,d i).Coprime K) (l:∏i,d i<=R) (f:∀i,1<=d i)
  {i j:Ψ r} (m:i≠j) {n:ℤ}
  (q:(d i:ℤ)∣n+(h i:ℤ)*p) (o:(e j:ℤ)∣n+(h j:ℤ)*p):
  Coprime (d i) (e j):=by
 rw[iL];by_contra H
 obtain⟨s,y,β⟩:=gC H
 have x:=β.trans (Ä _ _)
 have γ:s<=R:=(Â (fM λk _=>f k) (x.trans (à d (ß i)))).trans l
 have δ:t<s:=by
  by_contra hle;exact y.not_dvd_one (g.gcd_eq_one▸ς (x.trans (à d (ß i))) (a s y (not_lt.mp hle)))
 have z:(s:ℤ)∣((h i:ℤ)-h j)*p:=by
  simpa[sub_mul,add_sub_add_left_eq_sub]using dvd_sub ((Int.natCast_dvd_natCast.mpr x).trans q) ((Int.natCast_dvd_natCast.mpr (β.trans (Å _ _))).trans o)
 have α:s∣((h i:ℤ)-h j).natAbs*p:=by have:=Int.natCast_dvd.mp z;rwa[Int.natAbs_mul,Int.natAbs_natCast]at this
 rcases y.dvd_mul.mp α with h1 | h2
 ·have:=Â (ϰ λε=>m (c (by omega))) h1;have:=b i;have:=b j;omega
 ·have:=(v.eq_one_or_self_of_dvd s h2).resolve_left y.ne_one;omega
lemma Ř {r K R W:ℕ} (g:W∣K)
  {d e:Ψ r->ℕ}
  (b:(∀i,1<=d i)/\c0 (∏i,d i)/\(∏i,d i).Coprime K/\∏i,d i<=R)
  (a:(∀i,1<=e i)/\c0 (∏i,e i)/\(∏i,e i).Coprime K/\∏i,e i<=R)
  (c:∀i j:Ψ r,i≠j->Coprime (d i) (e j)):
  let m:Ψ r->ℕ:=λi=>fG (d i) (e i)
  let Q:=∏i,m i
  (∀i j,i≠j->Coprime (m i) (m j))/\1<=Q/\Q<=R^2/\c0 Q/\Q.Coprime K/\W.Coprime Q:=by
 intro m Q
 have o:∀{f:Ψ r->ℕ},c0 (∏i,f i)->∀i j,i≠j->Coprime (f i) (f j):=λ {f} γ i j l=>
  (ϕ (γ.squarefree_of_dvd (by have:=ú {i,j} univ f (subset_univ _);rwa[prod_pair l]at this))).1
 have h:∀i j,i≠j->Coprime (m i) (m j):=λi j l=>
  ((((o b.2.1 i j l).mul_right (c i j l)).coprime_dvd_right (Ã _ _)).mul_left
    (((c j i l.symm).symm.mul_right (o a.2.1 i j l)).coprime_dvd_right (Ã _ _))).coprime_dvd_left (Ã _ _)
 have p:1<=Q:=fM λi _=>pL (b.1 i) (a.1 i)
 have x:Q<=R^2:=
  (iy λi _=>Â (gN (b.1 i) (a.1 i)) (Ã _ _)).trans
    ((prod_mul_distrib.trans_le (gF b.2.2.2 a.2.2.2)).trans_eq (sq R).symm)
 have k:Q.Coprime K:=û λi _=>
  ((b.2.2.1.coprime_dvd_left (à d (ß i))).mul_left
    (a.2.2.1.coprime_dvd_left (à e (ß i)))).coprime_dvd_left (Ã _ _)
 have w:c0 Q:=by
  have y:∀i,c0 (m i):=λi=>by
    have ι:=b.2.1.squarefree_of_dvd (à d (ß i))
    have θ:=a.2.1.squarefree_of_dvd (à e (ß i))
    rw[Ĺ];intro s q ε
    have v:d i≠0:=by have:=b.1 i;omega
    have u:e i≠0:=by have:=a.1 i;omega
    have α:=(q.pow_dvd_iff_le_factorization (jH v u)).mp (by rwa[sq])
    have γ:(m i).factorization s=max ((d i).factorization s) ((e i).factorization s):=by dsimp only[m];rw[lz v u];rfl
    have δ:∀{n:ℕ},n≠0->c0 n->n.factorization s<=1:=λζ β=>by
     by_contra H;exact q.not_isUnit (β s (by rw[<-sq];exact(q.pow_dvd_iff_le_factorization ζ).mpr (by omega)))
    have:=δ v ι;have:=δ u θ;rw[γ]at α;omega
  have z:∀s:Ξ (Ψ r),c0 (∏i∈s,m i):=λs=>by
    induction s using È with
    | empty=>simp
    | @insert i t hi ih=>
     rw[prod_insert hi,ĺ]
     exact⟨ü λj η=>h i j (λe=>hi (e▸η)),y i,ih⟩
  exact z univ
 exact⟨h,p,x,w,k,(k.coprime_dvd_right g).symm⟩
lemma Ű {α:Type*} {r:ℕ} (S:Ξ α) (P:α->Prop)
  (f:α->Ψ r->ℤ) (g:Ξ (Ψ r->ℕ)) (c:(Ψ r->ℕ)->O):
  ∑x∈S,(if P x then(∑d∈g.filter (λd=>∀i,(d i:ℤ)∣f x i),c d)^2 else 0)=
    ∑d∈g,∑e∈g,c d*c e*((S.filter (λx=>P x/\∀i,((fG (d i) (e i):ℕ):ℤ)∣f x i)).card:O):=by
 have h:∀(a b:ℕ) (z:ℤ),((fG a b:ℕ):ℤ)∣z↔(a:ℤ)∣z/\(b:ℤ)∣z:=λa b z=>by
  rw[lg,lg,lg,Nat.lcm_dvd_iff]
 have j:∀x∈S,(if P x then(∑d∈g.filter (λd=>∀i,(d i:ℤ)∣f x i),c d)^2 else 0)=
    ∑d∈g,∑e∈g,if P x/\∀i,((fG (d i) (e i):ℕ):ℤ)∣f x i then c d*c e else 0:=λx _=>by
  by_cases hP:P x
  · rw[if_pos hP,sq,Ĕ,ē]
    refine á rfl λd _=>by
     rw[Ē];refine á rfl λe _=> ?_
     simp only[hP,ĵ,h,forall_and]
     by_cases hd:∀i,(d i:ℤ)∣f x i<;>by_cases he:∀i,(e i:ℤ)∣f x i<;>simp[hd,he]
  · simp[hP]
 rw[á rfl j,Ĳ]
 refine á rfl λd _=>by
  rw[Ĳ];exact á rfl λe _=>by rw[<-Ĕ,ĥ,Ĝ,ĩ]
lemma Ἒ {r:ℕ} (ci:Ξ (Ψ r->ℕ))
  (c:∀d∈ci,c0 (∏i,d i)) (Q:ℕ) (e:c0 Q):
  ((ci×ˢ ci).filter (λde=>
     (∀i j:Ψ r,i≠j->Coprime (de.1 i) (de.2 j))/\
     (∏i:Ψ r,fG (de.1 i) (de.2 i))=Q)).card<=(3*r)^Q.primeFactors.card:=by
 set co:=(ci×ˢ ci).filter (λde=>
  (∀i j:Ψ r,i≠j->Coprime (de.1 i) (de.2 j))/\(∏i:Ψ r,fG (de.1 i) (de.2 i))=Q)
 rcases eq_or_ne r 0 with rfl | D
 ·rcases co.eq_empty_or_nonempty with E | ⟨de,g⟩
  · simp[E]
  · have ρ:Q=1:=by simpa using(Ë g).2.2.symm
    subst ρ
    simpa using card_le_one.mpr λa _ b _=>iJ (funext λi=>pV i) (funext λi=>pV i)
 have x:∀de∈co,∀s∈Q.primeFactors,∃i:Ψ r,s∣fG (de.1 i) (de.2 i):=λde g s p=>by
  obtain⟨i,_,n⟩:=(Prime.dvd_finsetProd_iff (ϱ p).prime _).mp
    ((Ë g).2.2.symm▸ϖ p)
  exact⟨i,n⟩
 have t:∀de∈co,∀s∈Q.primeFactors,∀i j,
    s∣fG (de.1 i) (de.2 i)->s∣fG (de.1 j) (de.2 j)->i=j:=λde g s p i j n ψ=>by
  obtain⟨w,β,_⟩:=Ë g;obtain⟨A,ω⟩:=Ï w
  by_contra H
  have q:∀{f:Ψ r->ℕ},c0 (∏k,f k)->Coprime (f i) (f j):=λ {f} hf=>
    (ϕ (hf.squarefree_of_dvd (by have:=ú {i,j} univ f (subset_univ _);rwa[prod_pair H]at this))).1
  have γ:Coprime (fG (de.1 i) (de.2 i)) (fG (de.1 j) (de.2 j)):=
    ((((q (c _ A)).mul_right (β i j H)).coprime_dvd_right (Ã _ _)).mul_left
     ((((β j i (nU H)).symm).mul_right (q (c _ ω))).coprime_dvd_right (Ã _ _))).coprime_dvd_left (Ã _ _)
  exact(ϱ p).not_dvd_one (γ.gcd_eq_one▸ς n ψ)
 let φ:={b:Bool×Bool//b≠(false,false)}
 have σ:fE φ=3:=by decide
 let l:(Ψ r->ℕ)×(Ψ r->ℕ)->(Q.primeFactors->φ×Ψ r):=λde s=>
  if G:de∈co then
    let i:=nw (x de G s.1 s.2)
    let b:Bool×Bool:=(decide (s.1∣de.1 i),decide (s.1∣de.2 i))
    have δ:b≠(false,false):=λυ=>by
     rcases(ϱ s.2).dvd_mul.mp ((jm (x de G s.1 s.2)).trans (Ã _ _))with ε | C
     · exact(by simpa[b]using Ć kD υ:¬s.1∣de.1 i) ε
     · exact(by simpa[b]using Ć mH υ:¬s.1∣de.2 i) C
    (⟨b,δ⟩,i)
  else(⟨(true,true),by decide⟩,⟨0,ϰ D⟩)
 have z:ĉ l (co:Set _):=λa ε b δ α=>by
  have o:∀de (g:de∈co) (i:Ψ r) (s:ℕ),(s∈(de.1 i).primeFactors↔∃p:s∈Q.primeFactors,(l de ⟨s,p⟩).2=i/\(l de ⟨s,p⟩).1.1.1=true)/\
     (s∈(de.2 i).primeFactors↔∃p:s∈Q.primeFactors,(l de ⟨s,p⟩).2=i/\(l de ⟨s,p⟩).1.1.2=true):=λde g i s=>by
    obtain⟨w,_,ζ⟩:=Ë g;obtain⟨θ,η⟩:=Ï w
    have y:∀{u:ℕ},u∣fG (de.1 i) (de.2 i)->s∈u.primeFactors->
       ∃p:s∈Q.primeFactors,(l de ⟨s,p⟩).2=i/\s∣u:=λχ v=>by
     have τ:=(ϖ v).trans χ
     have m:s∈Q.primeFactors:=mem_primeFactors.mpr ⟨ϱ v,ζ▸τ.trans (à _ (ß i)),e.ne_zero⟩
     exact⟨m,by simp[l,g,t de g s m _ i (jm (x de g s m)) τ],ϖ v⟩
    refine⟨⟨λh=>let⟨m,n,hd⟩:=y (ie _ _) h;⟨m,n,by simp[l,g]at n⊢;rw[n];exact hd⟩,
     λ ⟨m,n,ht⟩=>by simp only[l,g,↓reduceDIte,decide_eq_true_eq]at n ht;rw[n]at ht;exact mem_primeFactors.mpr ⟨ϱ m,ht,((c _ θ).squarefree_of_dvd (à de.1 (ß i))).ne_zero⟩⟩,
     ⟨λh=>let⟨m,n,hd⟩:=y (gZ _ _) h;⟨m,n,by simp[l,g]at n⊢;rw[n];exact hd⟩,
     λ ⟨m,n,ht⟩=>by simp only[l,g,↓reduceDIte,decide_eq_true_eq]at n ht;rw[n]at ht;exact mem_primeFactors.mpr ⟨ϱ m,ht,((c _ η).squarefree_of_dvd (à de.2 (ß i))).ne_zero⟩⟩⟩
  obtain⟨ξ,ν⟩:=Ï (Ë ε).1
  obtain⟨κ,ι⟩:=Ï (Ë δ).1
  refine iJ (funext λi=> ?_) (funext λi=> ?_)
  · rw[<-ϵ ((c _ ξ).squarefree_of_dvd (à a.1 (ß i))),<-ϵ ((c _ κ).squarefree_of_dvd (à b.1 (ß i)))]
    congr 1;ext s;rw[(o a ε i s).1,(o b δ i s).1,α]
  · rw[<-ϵ ((c _ ν).squarefree_of_dvd (à a.2 (ß i))),<-ϵ ((c _ ι).squarefree_of_dvd (à b.2 (ß i)))]
    congr 1;ext s;rw[(o a ε i s).2,(o b δ i s).2,α]
 simpa[pZ,card_prod,Ç,σ]using jn l (λ_ _=>mem_coe.mpr (ß _)) z
lemma ſ {K d R r:ℕ} (c:∀s:ℕ,s.Prime->s<=d->s∣K): ∑Q∈(Icc 1 (R^2)).filter (λQ=>c0 Q/\Q.Coprime K),((9*(r:O)^2)^Q.primeFactors.card)/(Q.totient:O)<=
    exp (18*(r:O)^2*∑p∈ϑ (R^2)\ϑ d,(1:O)/p):=by
 set γ:=(Icc 1 (R^2)).filter (λQ=>c0 Q/\Q.Coprime K)
 set P:=ϑ (R^2)\ϑ d
 have n:∀s:Ξ ℕ,(∀p∈s,p.Prime)->(∏p∈s,p).totient=∏p∈s,(p-1):=λs=>by
  induction s using È with
  | empty=>intro _;simp
  | @insert p t hpt ih=>
    intro k;have g:=k p (Ù _ _)
    rw[prod_insert hpt,gf (ü λq x=>
     (ik g (k q (Ø x))).mpr λe=>hpt (e▸x)),
     gW g,prod_insert hpt,ih λq x=>k q (Ø x)]
 have j:∀Q∈γ,((9*(r:O)^2)^Q.primeFactors.card)/(Q.totient:O)=
    ∏p∈Q.primeFactors,(9*(r:O)^2/((p:O)-1)):=λQ β=>by
  have δ:(Q.totient:O)=∏p∈Q.primeFactors,((p:O)-1):=by
    conv_lhs=>rw[<-ϵ (Ë β).2.1,n _ λp g=>ϱ g]
    rw[Ė];exact â rfl λp g=>by rw[gl (ϱ g).one_le,Ę]
  rw[δ,Ĭ,ģ]
 have v:ĉ iS (γ:Set ℕ):=λa θ b η z=>by
  rw[<-ϵ (Ë θ).2.1,<-ϵ (Ë η).2.1,z]
 have o:γ.image iS⊆P.powerset:=λS α=>by
  obtain⟨Q,β,rfl⟩:=mem_image.mp α;obtain⟨w,_,m⟩:=Ë β
  refine Ô λp g=> ?_
  have l:=ϱ g;have u:=ϖ g
  have ζ:d<p:=by by_contra hle;exact l.not_dvd_one (m.gcd_eq_one▸ς u (c p l (not_lt.mp hle)))
  exact mem_sdiff.mpr ⟨Ö ⟨(Â (Í w).1 u).trans (Í w).2,l⟩,λh=>by have:=(Õ h).1;omega⟩
 rw[á rfl j,<-gq (f:=λS:Ξ ℕ=>∏p∈S,(9*(r:O)^2/((p:O)-1))) v]
 refine(Ú o λS α _=>æ λp g=>by
  have:(2:O)<=p:=by exact_mod_cast(Õ (mem_sdiff.mp (Ó α g)).1).2.two_le
  exact ã (by positivity) (by linarith)).trans ((lE _).symm.trans_le ?_)
 rw[Ē,exp_sum]
 refine è (λp g=>by
  have:(2:O)<=p:=by exact_mod_cast(Õ (mem_sdiff.mp g).1).2.two_le
  have:0<=9*(r:O)^2/((p:O)-1):=ã (by positivity) (by linarith);linarith) λp g=>by
  have ε:(2:O)<=p:=by exact_mod_cast(Õ (mem_sdiff.mp g).1).2.two_le
  have y:9*(r:O)^2/((p:O)-1)<=18*(r:O)^2*((1:O)/p):=by
    rw[mul_one_div,ô (by linarith) (by linarith)];nlinarith[í (r:O)]
  linarith[ó (18*(r:O)^2*((1:O)/p))]
lemma ű {x m:ℕ} (e:4<=x) (d:1<=m) (c:m<=x) (a:(Φ m)ˣ):
  let P:=(Ioc (x/2) x).filter fH
  |(((Ioc (x/2) x).filter (λp:ℕ=>p.Prime/\(p:Φ m)=a)).card:O)-
    (P.card:O)/m.totient| <=2*(x:O)/m.totient:=by
 intro P
 have f:(0:O)< m.totient:=by exact_mod_cast ă (by omega)
 have g:(m.totient:O)<=m:=by exact_mod_cast kV m
 have u:(1:O)<=(x:O)/m.totient:=(one_le_div f).mpr (g.trans (by exact_mod_cast c))
 have t:(((Ioc (x/2) x).filter (λp:ℕ=>p.Prime/\(p:Φ m)=a)).card:O)<=2*(x:O)/m.totient:=by
  have k:((Ioc (x/2) x).filter (λp:ℕ=>p.Prime/\(p:Φ m)=a)).card<=
     ((Icc ((x/2+1:ℕ):ℤ) x).filter (λn:ℤ=>(n:Φ m)=a)).card:=
    jn (λp:ℕ=>(p:ℤ)) (λp o=>by simp only[mem_coe,đ,mem_Ioc,ġ]at o⊢;exact⟨⟨by omega,by omega⟩,by simpa using o.2.2⟩) (λ_ _ _ _ h=>Int.ofNat.inj h)
  have q:=(abs_le.mp (ũ (a:=((x/2+1:ℕ):ℤ)) (b:=x) (by omega) d (a:Φ m))).2
  have j:(((x:ℤ)-((x/2+1:ℕ):ℤ)+1:ℤ):O)<=x:=by exact_mod_cast(by omega:(x:ℤ)-((x/2+1:ℕ):ℤ)+1<=x)
  have l:(((Ioc (x/2) x).filter (λp:ℕ=>p.Prime/\(p:Φ m)=a)).card:O)<=
     (((Icc ((x/2+1:ℕ):ℤ) x).filter (λn:ℤ=>(n:Φ m)=a)).card:O):=by exact_mod_cast k
  linarith[Ý j (by positivity:(0:O)<=m),Þ (Á x) f g,
    show 2*(x:O)/m.totient=(x:O)/m.totient+(x:O)/m.totient by ring]
 have s:(P.card:O)/m.totient<=2*(x:O)/m.totient:=by
  have r:(P.card:O)<=x:=by exact_mod_cast(iC (Ioc (x/2) x) fH).trans (by rw[oM];omega:(Ioc (x/2) x).card<=x)
  linarith[Ý r f.le,show(0:O)<=(x:O)/m.totient by positivity,show 2*(x:O)/m.totient=(x:O)/m.totient+(x:O)/m.totient by ring]
 rw[abs_le];constructor<;>linarith[fF (α:=O) ((Ioc (x/2) x).filter (λp:ℕ=>p.Prime/\(p:Φ m)=a)).card,ã (fF (α:=O) P.card) f.le]
lemma ἀ {r K ι R W B x f:ℕ}
  (v:c0 W) (t:W∣K) (β:B∣K) (δ:Coprime W B)
  (o:∀s:ℕ,s.Prime->s<=ι->s∣K)
  (η:2*r^2<=ι) (ρ:1<=R) (κ:R<x/2) (σ:ι<x/2)
  (α:∀s∈W.primeFactors,s<=ι) (θ:2*r^2*x<=f)
  (ε:W*R^2<=⌊(x:O)^(1/3:O)⌋₊)
  (h:Ψ r->ℕ) (γ:ir h) (y:∀i,h i<=2*r^2)
  (ci:Ξ (Ψ r->ℕ))
  (c:∀d∈ci,(∀i,1<=d i)/\c0 (∏i,d i)/\(∏i,d i).Coprime K/\∏i,d i<=R)
  (l:(Ψ r->ℕ)->O) (Λ:O) (ζ:0<=Λ) (ξ:∀d∈ci,|l d| <=Λ)
  (M:ℕ->O)
  (ν:∀m∈Icc 1 ⌊(x:O)^(1/3:O)⌋₊,Coprime m B->∀a:(Φ m)ˣ,
    |(((Ioc (x/2) x).filter (λp:ℕ=>p.Prime/\(p:Φ m)=a)).card:O)-(((Ioc (x/2) x).filter fH).card:O)/m.totient| <=M m):
  let P:=(Ioc (x/2) x).filter fH
  let T:=Icc (-(f:ℤ)) (f:ℤ)
  let D:=∏s∈W.primeFactors,(s-(univ.image (λi:Ψ r=>(h i:Φ s))).card)
  let Q1:=∑d∈ci,∑e∈ci,
    if(∀i j:Ψ r,i≠j->Coprime (d i) (e j))then
     l d*l e/((∏i,fG (d i) (e i):ℕ):O)else 0
  let Q2 (i₀:Ψ r):=∑d∈ci.filter (λd=>d i₀=1),∑e∈ci.filter (λe=>e i₀=1),
    if(∀i j:Ψ r,i≠j->Coprime (d i) (e j))then
     l d*l e/((∏i,fG (d i) (e i)).totient:O)else 0
  let dq:=∑m∈(Icc 1 ⌊(x:O)^(1/3:O)⌋₊).filter (λm=>Coprime m B),M m
  ∃w:ℕ->ℤ->O,(∀p∈P,(∀n,0<=w p n)/\(∀n,n∉T->w p n=0)/\(∀n,w p n<=((R:O)*Λ)^2)/\
     |(∑n∈T,w p n)-((D:O)/W)*(2*(f:O)+1)*Q1| <=(W:O)*(∑d∈ci,|l d|)^2)/\
    (∀q∈(Ioc x f).filter fH,
     |(∑p∈P,∑i,w p ((q:ℤ)-(h i:ℤ)*p))-((D:O)/W.totient)*P.card*∑i₀,Q2 i₀| <=(r:O)*W*Λ^2*√((2*(x:O)/W.totient)*exp (18*(r:O)^2*∑s∈ϑ (R^2)\ϑ ι,(1:O)/s)*dq)):=by
 intro P T D Q1 Q2 dq
 have:c1 W:=⟨v.ne_zero⟩
 have υ:1<=W:=ϰ v.ne_zero
 let cp (d e:Ψ r->ℕ):=∀i j:Ψ r,i≠j->Coprime (d i) (e j)
 let L (d e:Ψ r->ℕ):=∏i,fG (d i) (e i)
 refine⟨ł h T W ci l,λp hp=> ?_,λq hq=> ?_⟩
 ·have cc:=(Ë hp).2
  have f6:R<p:=κ.trans (mem_Ioc.mp (Ë hp).1).1
  have m4:∀s∈W.primeFactors,¬s∣p:=λs hs b4=>by
    have:=(cc.eq_one_or_self_of_dvd s b4).resolve_left (ϱ hs).ne_one
    have:=α s hs;have:=(mem_Ioc.mp (Ë hp).1).1;omega
  refine⟨λn=>by dsimp only[ł];split_ifs<;>positivity,
    λn hn=>by dsimp only[ł];rw[if_neg λh=>hn h.1],λn=> ?_,?_⟩
  · dsimp only[ł];split_ifs with dt
    ·set co:=ci.filter (λd=>∀i,(d i:ℤ)∣n+(h i:ℤ)*p)
     have e3:co.card<=R:=by
       have f1:ĉ (λd:Ψ r->ℕ=>∏i,d i) (co:Set _):=λd Y e he e1=>funext λi=>by
         obtain⟨h5,m0⟩:=Ë Y;obtain⟨e2,g9⟩:=Ë he
         have ψ:=c d h5;have a1:=c e e2
         have k5:∀a b,a≠b->Coprime (d a) (e b):=λa b m2=>
           ő o η cc f6 h γ y ψ.2.2.1 ψ.2.2.2 ψ.1 m2 (m0 a) (g9 b)
         dsimp only at e1
         have h1:d i∣e i:=(ü λj hj=>k5 i j (Ñ hj).1.symm).dvd_of_dvd_mul_right
           (by rw[fQ univ e (ß i)];exact e1▸à d (ß i))
         have Z:e i∣d i:=(ü λj hj=>(k5 j i (Ñ hj).1).symm).dvd_of_dvd_mul_right
           (by rw[fQ univ d (ß i)];exact e1.symm▸à e (ß i))
         exact Nat.dvd_antisymm h1 Z
       simpa using jn (λd:Ψ r->ℕ=>∏i,d i) (λd Y=>
         Î ⟨fM λi _=>fP fS ((c d (Ë Y).1).1 i),(c d (Ë Y).1).2.2.2⟩) f1
     have f5:|∑d∈co,l d| <=(R:O)*Λ:=
       (ì _ _).trans ((ç λd Y=>ξ d (Ë Y).1).trans (by
         rw[ĥ,Ĝ];exact Û (by exact_mod_cast e3) ζ))
     rw[<-sq_abs];exact ê (ï _) f5 2
    ·positivity
  · let dm (d e:Ψ r->ℕ):=(T.filter (λn=>(∀i:Ψ r,IsUnit ((n+(h i:ℤ)*p:ℤ):Φ W))/\ ∀i:Ψ r,((fG (d i) (e i):ℕ):ℤ)∣n+(h i:ℤ)*p)).card
    have a5:∑n∈T,ł h T W ci l p n=∑d∈ci,∑e∈ci,l d*l e*(dm d e:O):=by
     rw[á rfl λn hn=>show ł h T W ci l p n=if(∀i:Ψ r,IsUnit ((n+(h i:ℤ)*p:ℤ):Φ W))then
       (∑d∈ci.filter (λd=>∀i,(d i:ℤ)∣n+(h i:ℤ)*p),l d)^2 else 0 by dsimp only[ł];simp[hn]]
     convert Ű T (λn=>∀i:Ψ r,IsUnit ((n+(h i:ℤ)*p:ℤ):Φ W)) (λn i=>n+(h i:ℤ)*p) ci l
    have a8:∀d∈ci,∀e∈ci,|(dm d e:O)-if cp d e then((D:O)/W)*(2*(f:O)+1)/(L d e:O)else 0| <=W:=λd Y e he=>by
     have ψ:=c d Y;have a1:=c e he
     by_cases cK:cp d e
     · rw[if_pos cK]
       obtain⟨X,ω,_,_,_,τ⟩:=Ř t ψ a1 cK
       set m:Ψ r->ℕ:=λi=>fG (d i) (e i);set Q:=∏i,m i
       obtain⟨ds,c5⟩:=ἕ univ m (λi _ j _ h9=>X i j h9) (λi=>-((h i:ℤ)*p))
       let G1:=(univ:Ξ (Φ W)).filter (λa=>∀i:Ψ r,IsUnit (a+(h i:Φ W)*p))
       have m7:G1.card=D:=ἠ v m4 h
       let A:=jl τ
       have a0:dm d e=∑a∈G1,(T.filter (λn:ℤ=>(n:Φ (W*Q))=A.symm (a,ds))).card:=by
         dsimp only[dm];rw[<-oX]
         · congr 1;ext n;simp only[đ,mem_biUnion,G1,ß,ĵ]
           refine⟨λ ⟨hnT,hU,de⟩=>⟨(n:Φ W),λi=>by simpa using hU i,hnT,A.injective (by
             rw[map_intCast,A.apply_symm_apply];exact iJ rfl ((c5 n).mpr λi _=>by simpa[sub_neg_eq_add]using de i))⟩,
            λ ⟨a,haU,hnT,hmod⟩=> ?_⟩
           have Z:=Ć A hmod;rw[map_intCast,A.apply_symm_apply]at Z
           have a4:(n:Φ W)=a:=Ć kD Z
           exact⟨hnT,λi=>by simpa[oU,jR,kF,a4]using haU i,
            λi=>by simpa[sub_neg_eq_add]using(c5 n).mp (Ć mH Z) i (ß i)⟩
         · intro a₁ _ a₂ _ a2;rw[oa,disjoint_left];intro n h1 Z
           exact a2 (Ć kD (A.symm.injective ((Ë h1).2.symm.trans (Ë Z).2)))
       rw[a0,oV,show((D:O)/W)*(2*(f:O)+1)/(L d e:O)= ∑_a∈G1,(((f:ℤ)- -(f:ℤ)+1:ℤ):O)/((W*Q:ℕ):O) by
           rw[fL,m7,nsmul_eq_mul];dsimp only[L,Q,m];push_cast;ring,<-ĕ]
       refine(ì _ _).trans ((ç λa _=>
         ũ (a:=-(f:ℤ)) (b:=f) (by omega) (gN υ ω) _).trans ?_)
       simpa using(by exact_mod_cast(ji G1).trans_eq (lS W):(G1.card:O)<=W)
     · rw[if_neg cK,sub_zero]
       have h0:dm d e=0:=card_eq_zero.mpr (filter_eq_empty_iff.mpr λn _ ⟨_,de⟩=>by
         dsimp only[cp]at cK;push Not at cK;obtain⟨i,j,h9,c9⟩:=cK
         exact c9 (ő o η cc f6 h γ y ψ.2.2.1 ψ.2.2.2 ψ.1 h9
           ((Int.natCast_dvd_natCast.mpr (ie _ _)).trans (de i))
           ((Int.natCast_dvd_natCast.mpr (gZ _ _)).trans (de j))))
       rw[h0,ę,abs_zero];positivity
    rw[a5,show((D:O)/W)*(2*(f:O)+1)*Q1= ∑d∈ci,∑e∈ci,l d*l e*(if cp d e then((D:O)/W)*(2*(f:O)+1)/(L d e:O)else 0) by
       dsimp only[Q1,cp,L];simp_rw[fR];refine á rfl λ_ _=>á rfl λ_ _=>by split_ifs<;>ring,<-ĕ]
    have h6:|∑d∈ci,((∑e∈ci,l d*l e*(dm d e:O))- ∑e∈ci,l d*l e*(if cp d e then((D:O)/W)*(2*(f:O)+1)/(L d e:O)else 0))| <= ∑d∈ci,∑e∈ci,|l d*l e| *(W:O):=
     (ì _ _).trans (ç λd Y=>by
       rw[<-ĕ];exact(ì _ _).trans (ç λe he=>by
         rw[<-mul_sub,Ħ];exact Ü (a8 d Y e he) (ï _)))
    refine h6.trans_eq ?_;simp_rw[Ħ,Ĩ,<-Ē];rw[<-ē,sq,<-ē];ring
 ·rw[Ĳ,Ē,<-ĕ]
  set g0:O:=(W:O)*Λ^2*√((2*(x:O)/W.totient)*exp (18*(r:O)^2*∑s∈ϑ (R^2)\ϑ ι,(1:O)/s)*dq)
  refine(ì _ _).trans ((fC (g:=λ_=>g0) λi₀ _=> ?_).trans_eq
    (by rw[ĥ,Ě,Ç,Ĝ];dsimp only[g0];ring))
  have g2:4<=x:=by omega
  have b7:=mem_Ioc.mp (Ë hq).1;have h7:=(Ë hq).2
  have m3:∀s∈W.primeFactors,¬s∣q:=λs hs b5=>by
    have:=(h7.eq_one_or_self_of_dvd s b5).resolve_left (ϱ hs).ne_one;have:=α s hs;omega
  let D1:=ci.filter (λd=>d i₀=1)
  let φ (p:ℕ) (i:Ψ r):ℤ:=(q:ℤ)+((h i:ℤ)-h i₀)*p
  let dk (d e:Ψ r->ℕ):=(P.filter (λp:ℕ=>(∀i,IsUnit ((φ p i:ℤ):Φ W))/\∀i,((fG (d i) (e i):ℕ):ℤ)∣φ p i)).card
  have a5:∑p∈P,ł h T W ci l p ((q:ℤ)-(h i₀:ℤ)*p)=∑d∈D1,∑e∈D1,l d*l e*(dk d e:O):=by
    rw[á rfl λp hp=>show ł h T W ci l p ((q:ℤ)-(h i₀:ℤ)*p)=
     if(∀i,IsUnit ((φ p i:ℤ):Φ W))then(∑d∈D1.filter (λd=>∀i,(d i:ℤ)∣φ p i),l d)^2 else 0 by
       have e0:(q:ℤ)-(h i₀:ℤ)*p∈T:=by
         have:=(gF (y i₀) (mem_Ioc.mp (Ë hp).1).2).trans θ;exact Î ⟨by omega,by omega⟩
       have k3:∀i:Ψ r,(q:ℤ)-(h i₀:ℤ)*p+(h i:ℤ)*p=φ p i:=λi=>by dsimp only[φ];ring
       dsimp only[ł];simp_rw[k3,e0,true_and]
       by_cases hU:∀i,IsUnit ((φ p i:ℤ):Φ W)
       · rw[if_pos hU,if_pos hU];congr 1;refine á ?_ λ_ _=>rfl;ext d;simp only[D1,fO]
         refine⟨λ ⟨h5,de⟩=>⟨⟨h5,?_⟩,de⟩,λ ⟨⟨h5,_⟩,de⟩=>⟨h5,de⟩⟩
         have ψ:=c d h5
         have m1:d i₀<=R:=(Â (fM λk _=>ψ.1 k) (à d (ß i₀))).trans ψ.2.2.2
         rcases h7.eq_one_or_self_of_dvd _ (Int.natCast_dvd_natCast.mp (by simpa[φ]using de i₀))with h1 | du
         · exact h1
         · omega
       · rw[if_neg hU,if_neg hU]]
    convert Ű P (λp=>∀i,IsUnit ((φ p i:ℤ):Φ W)) φ D1 l
  let ce (m:ℕ):O:=min (M m) (2*(x:O)/m.totient)
  have b1:∀m∈Icc 1 ⌊(x:O)^(1/3:O)⌋₊,Coprime m B->0<=M m:=λm hm hB=>(ï _).trans (ν m hm hB 1)
  have b2:∀m∈Icc 1 ⌊(x:O)^(1/3:O)⌋₊,Coprime m B->0<=ce m:=λm hm hB=>le_min (b1 m hm hB) (by positivity)
  have S:⌊(x:O)^(1/3:O)⌋₊<=x:=Nat.floor_le_of_le
    ((fX (by exact_mod_cast(by omega:1<=x):(1:O)<=x) (by norm_num:(1/3:O)<=1)).trans_eq (kJ _))
  have a8:∀d∈D1,∀e∈D1,|(dk d e:O)-if cp d e then((D:O)/W.totient)*P.card/((L d e).totient:O)else 0| <=
     if cp d e then(W:O)*ce (W*L d e)else 0:=λd Y e he=>by
    obtain⟨h5,f4⟩:=Ë Y;obtain⟨e2,f3⟩:=Ë he
    have ψ:=c d h5;have a1:=c e e2
    by_cases cK:cp d e
    ·rw[if_pos cK,if_pos cK]
     obtain⟨X,ω,a9,_,k4,τ⟩:=Ř t ψ a1 cK
     set m:Ψ r->ℕ:=λi=>fG (d i) (e i);set Q:=∏i,m i
     have bM:W*Q∈Icc 1 ⌊(x:O)^(1/3:O)⌋₊:=Î ⟨gN υ ω,(gg W a9).trans ε⟩
     have U:Coprime (W*Q) B:=δ.mul_left (k4.coprime_dvd_right β)
     have a6:∀i:Ψ r,∃u:(Φ (m i))ˣ,∀p:ℕ,((m i:ℤ)∣φ p i)↔(p:Φ (m i))=u:=λi=>by
       by_cases hi:i=i₀
       · subst hi;have g7:m i=1:=by simp[m,f4,f3]
         exact⟨1,λp=>by rw[g7];simp[gI (p:Φ 1) 1]⟩
       · have a3:1<=m i:=pL (ψ.1 i) (a1.1 i)
         have h8:=k4.coprime_dvd_left (à m (ß i))
         have b6:q.Coprime (m i):=h7.coprime_iff_not_dvd.mpr λg4=>by
           have:=(Â ω (à m (ß i))).trans a9
           have:=((kU _ υ).trans ε).trans S;have:=Â a3 g4;have:=b7.1;omega
         have H:(((h i:ℤ)-h i₀).natAbs).Coprime (m i):=by
           rw[iL];by_contra a2
           obtain⟨s,b4,b5⟩:=gC a2
           have g3:ι<s:=by by_contra hle;exact b4.not_dvd_one (h8.gcd_eq_one▸ς (b5.trans (Å _ _)) (o s b4 (not_lt.mp hle)))
           have e8:((h i:ℤ)-h i₀).natAbs≠0:=λh0=>hi (γ (by exact_mod_cast sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0)))
           have:=Â (ϰ e8) (b5.trans (Ä _ _))
           have:=y i;have:=y i₀;omega
         have k9:IsUnit (q:Φ (m i)):=(fZ q (m i)).mpr b6
         have E:IsUnit (((h i:ℤ)-h i₀:ℤ):Φ (m i)):=by
           have hu:=(fZ _ (m i)).mpr H
           rcases Int.natAbs_eq ((h i:ℤ)-h i₀)with hp | hn
           ·rw[hp];simpa using hu
           ·rw[hn,Int.cast_neg];simpa using hu.neg
         let ud:=E.unit;let u:=(-1:(Φ (m i))ˣ)*k9.unit*ud⁻¹
         refine⟨u,λp=> ?_⟩
         dsimp only[φ];rw[<-ZMod.intCast_zmod_eq_zero_iff_dvd];push_cast
         have k2:(u:Φ (m i))=-((q:Φ (m i))*(↑ud⁻¹:Φ (m i))):=by
           change((-1:Φ (m i))*k9.unit)*↑ud⁻¹=_;rw[k9.unit_spec];ring
         have h4:(ud:Φ (m i))=(h i:Φ (m i))-h i₀:=by dsimp only[ud];rw[E.unit_spec];push_cast;rfl
         refine⟨λh0=> ?_,λc8=>by rw[c8,k2,<-h4,show(q:Φ (m i))+ud*-(q*↑ud⁻¹)=q-q*(ud*↑ud⁻¹) by ring,ou];ring⟩
         have Z:=Ć (λz:Φ (m i)=>(↑ud⁻¹:Φ (m i))*z) (show(ud:Φ (m i))*p=-(q:Φ (m i)) by rw[h4];exact eq_neg_of_add_eq_zero_right h0)
         rw[<-Ĩ,ov,ĝ]at Z;rw[Z,k2];ring
     let ui i:=nw (a6 i)
     have hui i:=jm (a6 i)
     obtain⟨dr,C⟩:=ž univ m (λi _ j _ h9=>X i j h9) ui
     let G2:=(univ:Ξ ((Φ W)ˣ)).filter (λu:(Φ W)ˣ=>∀i:Ψ r,IsUnit ((q:Φ W)+((h i:Φ W)-h i₀)*(u:Φ W)))
     have m6:G2.card=D:=ἡ v m3 h i₀
     let A:=jl τ
     let dn (uW:(Φ W)ˣ):(Φ (W*Q))ˣ:=pT A.symm.toMonoidHom
       ⟨((uW:Φ W),(dr:Φ Q)),((↑uW⁻¹:Φ W),(↑dr⁻¹:Φ Q)),by ext<;>simp,by ext<;>simp⟩
     have hcv uW:A (dn uW:Φ (W*Q))=((uW:Φ W),(dr:Φ Q)):=A.apply_symm_apply _
     have a0:dk d e=∑uW∈G2,((Ioc (x/2) x).filter (λp:ℕ=>p.Prime/\(p:Φ (W*Q))=dn uW)).card:=by
       dsimp only[dk];rw[<-oX]
       · congr 1;ext p;simp only[đ,mem_biUnion,P,G2,ß,ĵ]
         refine⟨λ ⟨⟨hpI,cc⟩,hU,de⟩=> ?_,λ ⟨uW,huW,hpI,cc,hmod⟩=> ?_⟩
         · have b8:p.Coprime W:=cc.coprime_iff_not_dvd.mpr λg6=>by
            have:=α p (mem_primeFactors.mpr ⟨cc,g6,v.ne_zero⟩);have:=(mem_Ioc.mp hpI).1;omega
           have c7:=(fZ p W).mpr b8
           refine⟨c7.unit,λi=>by rw[c7.unit_spec];simpa[φ]using hU i,hpI,cc,A.injective ?_⟩
           rw[map_natCast,hcv];exact iJ c7.unit_spec.symm ((C p).mpr λi _=>(hui i p).mp (de i))
         · have Z:=Ć A hmod;rw[map_natCast,hcv]at Z
           have a4:(p:Φ W)=(uW:Φ W):=Ć kD Z
           exact⟨⟨hpI,cc⟩,λi=>by simpa[φ,oU,Int.cast_sub,jR,kF,a4]using huW i,
            λi=>(hui i p).mpr ((C p).mp (Ć mH Z) i (ß i))⟩
       · intro u₁ _ u₂ _ a2;rw[oa,disjoint_left];intro p h1 Z
         have h3:=Ć A ((Ë h1).2.2.symm.trans (Ë Z).2.2)
         rw[hcv,hcv]at h3;exact a2 (lT (Ć kD h3))
     rw[a0,oV,show((D:O)/W.totient)*P.card/((L d e).totient:O)= ∑_uW∈G2,(P.card:O)/(W*Q).totient by
         rw[fL,m6,Ĝ,gf τ];dsimp only[L,Q,m];push_cast;ring,<-ĕ]
     have G:(G2.card:O)<=W:=by exact_mod_cast((ji G2).trans_eq (iI W)).trans (kV W)
     refine(ì _ _).trans ((ç λuW _=>
       le_min (ν _ bM U (dn uW))
         (ű g2 (gN υ ω) ((Í bM).2.trans S) (dn uW))).trans ?_)
     rw[ĥ,Ĝ];exact Û G (b2 _ bM U)
    ·rw[if_neg cK,if_neg cK,sub_zero]
     have h0:dk d e=0:=card_eq_zero.mpr (filter_eq_empty_iff.mpr λp hp ⟨_,de⟩=>by
       dsimp only[cp]at cK;push Not at cK;obtain⟨i,j,h9,c9⟩:=cK
       have k3:∀k,φ p k=((q:ℤ)-(h i₀:ℤ)*p)+(h k:ℤ)*p:=λk=>by dsimp only[φ];ring
       exact c9 (ő o η (Ë hp).2 (κ.trans (mem_Ioc.mp (Ë hp).1).1)
         h γ y ψ.2.2.1 ψ.2.2.2 ψ.1 h9
         (k3 i▸(Int.natCast_dvd_natCast.mpr (ie _ _)).trans (de i))
         (k3 j▸(Int.natCast_dvd_natCast.mpr (gZ _ _)).trans (de j))))
     rw[h0,ę,abs_zero]
  set N:=(ci×ˢ ci).filter (λcg=>cp cg.1 cg.2)
  set Qs:=(Icc 1 (R^2)).filter (λQ=>c0 Q/\Q.Coprime K)
  have bN:∀cg∈N,L cg.1 cg.2∈Qs:=λcg as=>by
    obtain⟨g5,k5⟩:=Ë as;obtain⟨h1,Z⟩:=Ï g5
    obtain⟨_,m5,f8,f7,J,_⟩:=Ř t (c _ h1) (c _ Z) k5
    exact Ì ⟨Î ⟨m5,f8⟩,f7,J⟩
  have χ:∀Q∈Qs,0<=ce (W*Q):=λQ hQ=>by
    obtain⟨b0,_,J⟩:=Ë hQ
    exact b2 _ (Î ⟨gN υ (Í b0).1,(gg W (Í b0).2).trans ε⟩)
     (δ.mul_left (J.coprime_dvd_right β))
  have c6:|(∑p∈P,ł h T W ci l p ((q:ℤ)-(h i₀:ℤ)*p))-((D:O)/W.totient)*P.card*Q2 i₀| <=
     (W:O)*Λ^2*∑cg∈N,ce (W*L cg.1 cg.2):=by
    rw[a5,show((D:O)/W.totient)*P.card*Q2 i₀= ∑d∈D1,∑e∈D1,l d*l e*(if cp d e then((D:O)/W.totient)*P.card/((L d e).totient:O)else 0) by
       dsimp only[Q2,D1,cp,L];simp_rw[fR];refine á rfl λ_ _=>á rfl λ_ _=>by split_ifs<;>ring,<-ĕ]
    have h6:|∑d∈D1,((∑e∈D1,l d*l e*(dk d e:O))- ∑e∈D1,l d*l e*(if cp d e then((D:O)/W.totient)*P.card/((L d e).totient:O)else 0))| <= ∑d∈D1,∑e∈D1,if cp d e then(W:O)*Λ^2*ce (W*L d e)else 0:=
     (ì _ _).trans (ç λd Y=>by
       rw[<-ĕ];refine(ì _ _).trans (ç λe he=> ?_)
       rw[<-mul_sub,Ħ]
       have f0:|l d*l e| <=Λ^2:=by rw[Ħ,sq];exact é (ξ d (Ë Y).1) (ξ e (Ë he).1) (ï _) ζ
       have h1:=Ü (a8 d Y e he) (ï (l d*l e))
       split_ifs at h1⊢with k5
       · have:=Û f0 (ä (Á W) (χ _ (bN (d,e) (Ì ⟨Ð ⟨(Ë Y).1,(Ë he).1⟩,k5⟩))))
         linarith
       · simpa using h1)
    refine h6.trans ?_;rw[<-mQ,<-Ĕ,Ē]
    exact Ú (λcg as=>by rw[đ,mem_product]at as⊢;exact⟨⟨(Ë as.1.1).1,(Ë as.1.2).1⟩,as.2⟩)
     (λcg as _=>ä (by positivity) (χ _ (bN cg as)))
  have b9:∑cg∈N,ce (W*L cg.1 cg.2)<=∑Q∈Qs,((3*(r:O))^Q.primeFactors.card)*ce (W*Q):=by
    rw[<-kt bN]
    refine ç λQ hQ=> ?_
    rw[á rfl λcg as=>by rw[(Ë as).2],ĥ,Ĝ]
    have f2:N.filter (λcg=>L cg.1 cg.2=Q)=(ci×ˢ ci).filter (λcg=>cp cg.1 cg.2/\L cg.1 cg.2=Q):=by ext cg;simp[N,fO,and_assoc]
    exact Û (by rw[f2];exact_mod_cast Ἒ ci (λd Y=>(c d Y).2.1) Q (Ë hQ).2.1) (χ Q hQ)
  refine c6.trans (Ü (b9.trans ?_) (ä (Á W) (í Λ)))
  rw[<-mO (å λQ hQ=>ä (by positivity) (χ Q hQ))]
  refine sqrt_le_sqrt ?_
  rw[á rfl λQ hQ=>show((3*(r:O))^Q.primeFactors.card)*ce (W*Q)=
    (((3*(r:O))^Q.primeFactors.card)*√(ce (W*Q)))*√(ce (W*Q)) by rw[mul_assoc,jx (χ Q hQ)]]
  refine(jW Qs _ _).trans (é ?_ ?_ (å λ_ _=>í _) (by positivity))
  · refine(ç λQ hQ=> ?_).trans ((fR _ _ _).symm.trans_le (Ü (ſ o) (by positivity)))
    have τ:W.Coprime Q:=((Ë hQ).2.2.coprime_dvd_right t).symm
    rw[mul_pow,i0 (χ Q hQ),<-pow_mul,mul_comm Q.primeFactors.card 2,pow_mul,show(3*(r:O))^2=9*(r:O)^2 by ring]
    have f9:ce (W*Q)<=(2*(x:O)/W.totient)/Q.totient:=(min_le_right _ _).trans_eq (by rw[gf τ];push_cast;ring)
    linarith[Ü f9 (by positivity:0<=(9*(r:O)^2)^Q.primeFactors.card),
     show(9*(r:O)^2)^Q.primeFactors.card*((2*(x:O)/W.totient)/Q.totient)=(2*(x:O)/W.totient)*((9*(r:O)^2)^Q.primeFactors.card/Q.totient) by ring]
  · refine(ç λQ hQ=>by rw[i0 (χ Q hQ)];exact min_le_left _ _).trans
     ((gq λa _ b _ h=>j7 υ h).symm.trans_le
       (Ú (λm hm=>by
         obtain⟨Q,hQ,rfl⟩:=mem_image.mp hm;obtain⟨b0,_,J⟩:=Ë hQ
         exact Ì ⟨Î ⟨gN υ (Í b0).1,(gg W (Í b0).2).trans ε⟩,δ.mul_left (J.coprime_dvd_right β)⟩)
         λm hm _=>b1 m (Ë hm).1 (Ë hm).2))
lemma Ŗ {s c:O} (hs:10^6<=s) {a b:ℕ} (hc:c<=10^6) (hab:a+1<=b):c*s^a<=s^b:=(Û (hc.trans hs) (by positivity)).trans
  ((pow_succ' s a).symm▸pow_le_pow_right₀ (by linarith) hab)
lemma aH {s:O} (hs:10^6<=s) {a b:ℕ} (hab:a<=b):s^a<=s^b:=pow_le_pow_right₀ (by linarith) hab
lemma ŝ {s:O} (a:10^6<=s) {b:ℕ} (c:1<=b):s<=s^b:=by
 simpa using aH a c
lemma Ţ {t:O} (b:0<=t) (a:t<=1/2):exp (-2*t)<=1-t:=by
 have c:1<=(1-t)*exp (2*t):=
  (by nlinarith:(1:O)<=(1-t)*(1+2*t)).trans
    (Ü (by linarith[ó (2*t)]) (by linarith))
 rw[show-2*t=-(2*t) by ring,exp_neg,inv_le_iff_one_le_mul₀' (ā _)];linarith
lemma Ź (N:ℕ) (a:1<=N):∏k∈Icc 2 N,(1-(1:O)/k)=1/N:=by
 induction N with
 | zero=>omega
 | succ m ih=>
  rcases eq_or_lt_of_le (zero_le m)with rfl | hm
  · simp
  · rw[show Icc 2 (m+1)=insert (m+1) (Icc 2 m) by ext k;simp;omega,prod_insert (by simp),ih hm]
    have:(0:O)< m:=by exact_mod_cast hm
    push_cast;field_simp;ring
lemma Ū {W b:ℕ} (c:1<=W) (d:1<=b)
  (a:∀s∈W.primeFactors,s<=b):1/(b:O)<=(W.totient:O)/W:=by
 have e:(0:O)<W:=by exact_mod_cast c
 have f:(W.totient:O)/W=∏p∈W.primeFactors,(1-(1:O)/p):=by
  have l:=Ć (λq:ℚ=>(q:O)) (hO W)
  push_cast at l;rw[l,mul_div_cancel_left₀ _ e.ne']
  exact â rfl λ_ _=>by rw[Į]
 rw[f,<-Ź b d,<-prod_sdiff (λp h=>Î ⟨(ϱ h).two_le,a p h⟩:W.primeFactors⊆Icc 2 b)]
 have j:∀k:ℕ,2<=k->0<=1-(1:O)/k/\1-(1:O)/k<=1:=λk g=>by
  have:(2:O)<=k:=by exact_mod_cast g
  exact⟨by rw[sub_nonneg,ø (by linarith)];linarith,by linarith[show(0:O)<=1/k by positivity]⟩
 exact mul_le_of_le_one_left (æ λp h=>(j p (ϱ h).two_le).1)
  (prod_le_one (λk g=>(j k (Í (mem_sdiff.mp g).1).1).1) (λk g=>(j k (Í (mem_sdiff.mp g).1).1).2))
lemma ō {N:ℕ} {L U:O} (a:U=log L) (b:(N:O)+3<=exp L): ∑p∈ϑ N,(1:O)/p<=4*U+10:=by
 have e:=(ţ N).2
 have c:log ((N+3:ℕ):O)<=L:=by push_cast;exact(hG (by positivity)).mpr b
 have d:log (log ((N+3:ℕ):O))<=U:=a▸ñ (log_pos (by exact_mod_cast(by omega:1<N+3))) c
 linarith
lemma Ŷ {W B a:ℕ} {U:O} (j:2<=a) (e:10<=U) (c:log (a:O)<=U)
  (b:c0 W) (d:∀s∈W.primeFactors,s<=a) (g:B=1\/B.Prime):
  1+∑p∈(W*B).primeFactors,log (p:O)/((p:O)-1)<=4*U^2+2:=by
 have u:B≠0:=by rcases g with rfl | H;exact one_ne_zero;exact H.ne_zero
 let f:ℕ->O:=λp=>log (p:O)/((p:O)-1)
 have m:∀p:ℕ,p.Prime->0<=f p:=λp l=>by
  have:(2:O)<=p:=by exact_mod_cast l.two_le
  exact ã (ò (by linarith)) (by linarith)
 have k:(W*B).primeFactors⊆ϑ a∪B.primeFactors:=λp l=>by
  rw[iK b.ne_zero u,mem_union]at l;rw[mem_union]
  exact l.imp (λv=>Ö ⟨d p v,ϱ v⟩) id
 have n:∑p∈(W*B).primeFactors,f p<=(∑p∈ϑ a,f p)+∑p∈B.primeFactors,f p:=by
  have w:=Ú k (f:=f) λp l _=>
    (mem_union.mp l).elim (λh=>m p (Õ h).2) (λh=>m p (ϱ h))
  have z:=lk (s₁:=ϑ a) (s₂:=B.primeFactors) (f:=f)
  linarith[sum_nonneg (s:=ϑ a∩B.primeFactors) (f:=f) λp l=>m p (Õ (mem_inter.mp l).1).2]
 have q:∑p∈B.primeFactors,f p<=1:=by
  rcases g with rfl | H
  · simp
  · rw[H.primeFactors,kr];have:(2:O)<=B:=by exact_mod_cast H.two_le
    dsimp only[f];rw[ø (by linarith)];exact ga (by linarith)
 have o:∑p∈ϑ a,f p<=6*(2*U+1):=by
  have r:∀p∈ϑ a,f p<=2*(log (p:O)/p):=λp l=>by
    have x:(2:O)<=p:=by exact_mod_cast(Õ l).2.two_le
    dsimp only[f];rw[mul_div_assoc',ô (by linarith) (by linarith)]
    nlinarith[ò (by linarith:(1:O)<=p)]
  have t:(L 2 a:O)<=2*U:=by
    have w:(L 2 a:O)*log 2<=log (a:O):=by
     rw[<-log_pow];exact ñ (by positivity) (by exact_mod_cast iV 2 (by omega))
    nlinarith only[w,c,ks]
  have y:=(ç r).trans_eq (fR _ _ _).symm
  linarith[(ţ a).1]
 nlinarith
lemma Ἓ {r W f:ℕ} {L U:O} (d:16<=r) (g:U=log L) (b:(f:O)+3<=exp L)
  (a:c0 W) (c:∀s∈W.primeFactors,s<=f)
  (h:Ψ r->ℕ) (e:∀i,(h i).Prime/\r<h i/\h i<=2*r^2):
  let H:=∏s∈W.primeFactors,(s-(univ.image (λi=>(h i:Φ s))).card)
  exp (-3*(r:O)^2-2*(r:O)*(4*U+10))<=(H:O)/W:=by
 intro H
 let ω:ℕ->ℕ:=λs=>(univ.image (λi=>(h i:Φ s))).card
 have m:∀s,ω s<=r:=λs=>card_image_le.trans (by simp)
 have w:(H:O)/W=∏s∈W.primeFactors,((s-ω s:ℕ):O)/s:=by
  dsimp only[H,ω];conv_lhs=>arg 2;rw[<-ϵ a]
  rw[Ė,Ė,Ĭ]
 rw[w,<-gs W.primeFactors (λs=>s<=2*r^2)]
 set z:=W.primeFactors.filter (λs=>s<=2*r^2)
 set ζ:=W.primeFactors.filter (λs=>¬s<=2*r^2)
 have o:∀s∈W.primeFactors,ω s<s:=λs k=>by
  have n:=ϱ k;have:c1 s:=⟨n.ne_zero⟩
  by_cases G:s<=r
  · have ρ:(0:Φ s)∉univ.image (λi=>(h i:Φ s)):=by
     rw[mem_image];rintro⟨i,_,ι⟩
     have:=((e i).1.eq_one_or_self_of_dvd s ((iZ (h i) s).mp ι)).resolve_left n.ne_one
     have:=(e i).2.1;omega
    have δ:=card_le_card (s:=univ.image (λi=>(h i:Φ s))) (t:=(univ:Ξ (Φ s)).erase 0)
     λx ν=>Ò ⟨λσ=>ρ (σ▸ν),ß x⟩
    rw[iB (ß _),Ě,lS s]at δ;have:=n.pos;exact lt_of_le_of_lt δ (by omega)
  · have:=m s;omega
 have p:exp (-3*(r:O)^2)<=∏s∈z,((s-ω s:ℕ):O)/s:=by
  have ξ:∏s∈z,(1:O)/s<=∏s∈z,((s-ω s:ℕ):O)/s:=
    è (λ_ _=>by positivity) λs k=>
     Ý (by exact_mod_cast(by have:=o s (Ë k).1;omega:1<=s-ω s)) (Á s)
  have l:∏s∈z,(s:O)<=(4:O)^(2*r^2):=by
    have q:z⊆ϑ (2*r^2):=λs k=>
     Ö ⟨(Ë k).2,ϱ (Ë k).1⟩
    have γ:=Â (fM λs k=>(Õ k).2.pos) (ú _ _ id q)
    exact(show∏s∈z,(s:O)<=∏s∈ϑ (2*r^2),(s:O) by rw[<-Ė,<-Ė];exact_mod_cast γ).trans (ŷ (2*r^2))
  have y:(4:O)^(2*r^2)<=exp (3*(r:O)^2):=by
    have θ:log (4:O)<=3/2:=by rw[show(4:O)=2^2 by norm_num,log_pow];push_cast;linarith[Ď]
    rw[<-ķ,i9 (by norm_num:(0:O)<4),ĩ]
    exact ð (by push_cast;nlinarith[í (r:O)])
  refine le_trans ?_ ξ
  rw[Ĭ,Ĥ,show-3*(r:O)^2=-(3*(r:O)^2) by ring,exp_neg,Į,
    inv_le_inv₀ (ā _) (fM λs k=>by exact_mod_cast(ϱ (Ë k).1).pos)]
  exact l.trans y
 have ε:exp (-2*(r:O)*(4*U+10))<=∏s∈ζ,((s-ω s:ℕ):O)/s:=by
  have η:∀s∈ζ,exp (-2*((r:O)/s))<=((s-ω s:ℕ):O)/s:=λs k=>by
    have n:=ϱ (Ë k).1
    have u:2*r^2<s:=by have:=(Ë k).2;omega
    have j:(0:O)<s:=by exact_mod_cast n.pos
    have β:1-(r:O)/s<=((s-ω s:ℕ):O)/s:=by
     rw[gl (o s (Ë k).1).le,sub_div,div_self j.ne']
     linarith[Ý (by exact_mod_cast m s:(ω s:O)<=r) j.le]
    have v:(r:O)/s<=1/2:=by
     rw[ö j];have:2*(r:O)^2<=s:=by exact_mod_cast u.le
     have:(16:O)<=r:=(by exact_mod_cast d);nlinarith
    exact(Ţ (by positivity) v).trans β
  have κ:∑s∈ζ,(1:O)/s<=4*U+10:=
    (Ú (λs k=>Ö ⟨c s (Ë k).1,ϱ (Ë k).1⟩)
     λ_ _ _=>by positivity).trans (ō g b)
  refine(ð (show-2*(r:O)*(4*U+10)<=-2*(r:O)*∑s∈ζ,(1:O)/s by nlinarith[fF (α:=O) r])).trans ?_
  rw[Ē,exp_sum];exact è (λ_ _=>(ā _).le) λs k=>by
    rw[show-2*(r:O)*((1:O)/s)=-2*((r:O)/s) by ring];exact η s k
 rw[show-3*(r:O)^2-2*(r:O)*(4*U+10)=(-3*(r:O)^2)+(-2*(r:O)*(4*U+10)) by ring,ı]
 exact é p ε (ā _).le (æ λ_ _=>by positivity)
lemma Ἃ {r K x R:ℕ} {c L U:O} {g:O->O}
  (δ:6<=x) (e:∀p:ℕ,p.Prime->p<=x->p∣K)
  (z:0<c) (o:R=⌊exp ((r:O)*c)⌋₊) (j:(r:O)*c=L/10)
  (s:U=log L) (β:1000<=L) (v:(R:O)+3<=exp L)
  (γ:1+∑p∈K.primeFactors,log (p:O)/((p:O)-1)<=4*U^2+2)
  (α:16*U^2+8<=L/2) (l:∀u,0<=g u/\g u<=1):
  let ci:=Ŀ (Ψ r) K R
  let y:(Ψ r->ℕ)->O:=λd=>∏i,g (log (d i)/c)
  let lam:(Ψ r->ℕ)->O:=λd=>
    (Θ (∏i,d i):O)*(∏i,d i:ℕ)* ∑w∈ci.filter (λw=>∀i,d i∣w i),y w/(∏i,w i).totient
  let cc:=4*U+10
  (∀d∈ci,|lam d| <=exp (2*cc+(r:O)*U))/\
  ∑d∈ci,|lam d| <=(R:O)*exp (2*cc+2*(r:O)*U):=by
 intro ci y lam cc
 set ε:=(Icc 1 R).filter (λn=>c0 n/\n.Coprime K)
 set θ:=∑n∈ε,(1:O)/n.totient
 have η:θ<=L:=by
  let χ:O:=(r:O)+1
  let ζ:O->O:=fU (iR (0:O) χ) (λ_=>(1:O))
  have ξ:0<χ:=by positivity
  have υ:∀u,0<=ζ u/\ζ u<=1:=λu=>by dsimp only[ζ,fU];split_ifs<;>norm_num
  have A:Ĉ ζ (Č 0):=λa ha b hb a3=>by
    dsimp only[ζ,fU,jC];by_cases h:b<χ
    ·rw[if_pos ⟨hb,h⟩,if_pos ⟨ha,a3.trans_lt h⟩]
    ·rw[if_neg λh'=>h h'.2];split_ifs<;>norm_num
  have ω:∀u,u<0\/χ<=u->ζ u=0:=λu hu=>by
    dsimp only[ζ,fU,jC];rw[if_neg];rintro⟨_,_⟩;rcases hu with _ | _<;>linarith
  have h0:∫u:O,ζ u=χ:=by
    dsimp only[ζ];rw[gm measurableSet_Ico,iD,Ķ,Ğ,Real.volume_real_Ico_of_le ξ.le,sub_zero]
  have a2:=(ť (by omega) z ξ e (h:=ζ)
    (measurable_const.indicator measurableSet_Ico) υ A ω).2 0
  simp only[į,Ġ,Ę,Ğ,ĝ,h0]at a2
  have h8:ε⊆(Icc 1 ⌊exp (χ*c)⌋₊).filter (λn=>c0 n/\n.Coprime K):=λn hn=>by
    obtain⟨ψ,h2⟩:=Ë hn
    exact Ì ⟨Î ⟨(Í ψ).1,(Í ψ).2.trans
     (o▸n7 (ð (by dsimp only[χ];nlinarith)))⟩,h2⟩
  have h7:θ<=∑n∈(Icc 1 ⌊exp (χ*c)⌋₊).filter (λn=>c0 n/\n.Coprime K),ζ (log n/c)/n.totient:=by
    dsimp only[θ]
    rw[á rfl λ (n:ℕ) hn=>show(1:O)/n.totient=ζ (log n/c)/n.totient by
     have ψ:=Í (Ë hn).1
     have as:log (n:O)/c<χ:=by
       have:log (n:O)/c<=r:=(ö z).mpr ((hG (by exact_mod_cast ψ.1)).mpr
         ((by exact_mod_cast ψ.2:(n:O)<=R).trans (o▸ď (kW _))))
       dsimp only[χ];linarith
     dsimp only[ζ,fU,jC];rw[if_pos ⟨ã (ò (by exact_mod_cast ψ.1)) z.le,as⟩]]
    exact Ú h8 λ_ _ _=>ã (υ _).1 (Á _)
  have a4:(K.totient:O)/K<=1:=by
    by_cases H:K=0; · simp[H]
    ·rw[ø (by exact_mod_cast ϰ H)];exact_mod_cast kV K
  have a5:1+2/(x:O)<=2:=by
    have:(2:O)/x<=1:=(ø (by exact_mod_cast(by omega:0<x))).mpr (by exact_mod_cast(by omega:2<=x))
    linarith
  have k3:c*χ<=L/5:=by
    have k7:(1:O)<=r:=by
     by_contra as;push Not at as
     have k8:r=0:=Nat.lt_one_iff.mp (by exact_mod_cast as)
     rw[k8]at j;simp at j;linarith
    have:c<=L/10:=by linarith[le_mul_of_one_le_left z.le k7]
    dsimp only[χ];nlinarith
  have a1:(1+2/(x:O))*((K.totient:O)/K)*c*χ<=L/2:=by
    have ζ:((K.totient:O)/K)*(c*χ)<=L/5:=by simpa using é a4 k3 (by positivity) (by positivity)
    have:=é a5 ζ (by positivity) (by positivity);linarith
  linarith
 have φ:θ^r<=exp ((r:O)*U):=by
  rw[İ,s,exp_log (by linarith)]
  exact ê (å λ_ _=>by positivity) η r
 have σ:∑t∈Æ (λ_:Ψ r=>ε),∏i:Ψ r,(1:O)/(t i).totient=θ^r:=by
  rw[<-gD (t:=λ_:Ψ r=>ε) (f:=λ_ n=>(1:O)/n.totient),ģ,Ě,Ç]
 have κ:∀d∈ci,|lam d| <=exp (2*cc+(r:O)*U):=λd hd=>by
  obtain⟨ρ,bN,_,ν⟩:=ļ hd
  set m:=∏i,d i
  set co:=ci.filter (λw=>∀i,d i∣w i)
  have k5:|(Θ m:O)| <=1:=by rw[Γ bN];push_cast;simp
  have ι:0<=∑w∈co,y w/(∏i,w i).totient:=å λ_ _=>ã (æ λ_ _=>(l _).1) (Á _)
  have N:(m:O)/m.totient<=exp (2*cc):=by
    have τ:0< m:=fM λi _=>ρ i
    have Z:(m:O)/m.totient=∏p∈m.primeFactors,((p:O)/((p:O)-1)):=by
     have hq:=Ć (λq:ℚ=>(q:O)) (hO m)
     push_cast at hq;rw[hq,div_mul_eq_div_div,div_self (by exact_mod_cast τ.ne'),Į,<-Ī]
     refine â rfl λp S=> ?_
     have k0:(2:O)<=p:=by exact_mod_cast(ϱ S).two_le
     field_simp[show(p:O)≠0 by linarith,show(p:O)-1≠0 by linarith]
    rw[Z]
    have cg:m.primeFactors⊆ϑ R:=λp S=>
     Ö ⟨(Â τ (ϖ S)).trans ν,ϱ S⟩
    have k9:∀p∈m.primeFactors,(p:O)/((p:O)-1)<=exp (2*((1:O)/p)):=λp S=>by
     have k0:(2:O)<=p:=by exact_mod_cast(ϱ S).two_le
     have ζ:(p:O)/((p:O)-1)<=1+2*((1:O)/p):=by
       rw[ö (by linarith)]
       have:(2:O)/p<=1:=(ø (by linarith)).mpr k0
       have:(1+2*((1:O)/p))*((p:O)-1)=p+1-2/p:=by field_simp[show(p:O)≠0 by linarith];ring
       linarith
     exact ζ.trans (by linarith[ó (2*((1:O)/p))])
    have k4:∑p∈m.primeFactors,(1:O)/p<=cc:=
     (Ú cg λ_ _ _=>by positivity).trans (ō s v)
    refine(è (λp S=>by have:(2:O)<=p:=(by exact_mod_cast(ϱ S).two_le);exact ã (by linarith) (by linarith)) k9).trans ?_
    rw[<-exp_sum,<-Ē];exact ð (by linarith)
  have J:∑w∈co,y w/(∏i,w i).totient<=((1:O)/m.totient)*θ^r:=by
    have X:∀w∈co,y w/(∏i,w i).totient<=((1:O)/m.totient)*∏i:Ψ r,(1:O)/(w i/d i).totient:=λw hw=>by
     obtain⟨W,ce⟩:=Ë hw;obtain⟨_,B,_,_⟩:=ļ W
     have Q:∏i,w i=m*∏i,(w i/d i):=by
       rw[<-ī];exact â rfl λi _=>(ë (ce i)).symm
     have h9:=ϕ (Q▸B)
     rw[Q,gf h9.1,ń jz i8 (λ_ _=>gf) univ _ h9.2.2,ė,Ė,Ĭ,Ĥ,<-mul_div_mul_comm,ĝ]
     exact Ý (prod_le_one (λ_ _=>(l _).1) (λ_ _=>(l _).2)) (by positivity)
    have k1:ĉ (λ (w:Ψ r->ℕ) i=>w i/d i) (co:Set (Ψ r->ℕ)):=λw₁ h₁ w₂ h₂ k2=>funext λi=>by
     dsimp only at k2
     rw[<-ë ((Ë (mem_coe.mp h₁)).2 i),<-ë ((Ë (mem_coe.mp h₂)).2 i),congrFun k2 i]
    have Y:co.image (λw i=>w i/d i)⊆Æ (λ_:Ψ r=>ε):=λt ht=>by
     obtain⟨w,hw,rfl⟩:=mem_image.mp ht;obtain⟨W,ce⟩:=Ë hw
     obtain⟨h5,B,T,h6⟩:=ļ W
     exact Ê λi=>Ì ⟨Î ⟨div_pos (Â (h5 i) (ce i)) (ρ i),
       (À _ _).trans ((Â (fM λk _=>h5 k) (à w (ß i))).trans h6)⟩,B.squarefree_of_dvd ((Ă (ce i)).trans (à w (ß i))),T.coprime_dvd_left ((Ă (ce i)).trans (à w (ß i)))⟩
    refine(ç X).trans ((fR _ _ _).symm.trans_le ?_)
    rw[<-σ,<-gq (f:=λt:Ψ r->ℕ=>∏i:Ψ r,(1:O)/(t i).totient) k1]
    exact Ü (Ú Y λ_ _ _=>æ λ_ _=>by positivity) (by positivity)
  dsimp only[lam];rw[Ħ,Ħ,abs_of_nonneg (a:=(m:O)) (Á m),ÿ ι]
  have ζ:=é ((Û k5 (Á m)).trans_eq (one_mul _)) J ι (Á _)
  rw[show(m:O)*(((1:O)/m.totient)*θ^r)=((m:O)/m.totient)*θ^r by ring]at ζ
  exact ζ.trans ((é N φ (by positivity) (ā _).le).trans_eq (exp_add _ _).symm)
 have bM:(ci.card:O)<=(R:O)*exp ((r:O)*U):=by
  have ζ:(ci.card:O)<=(R:O)*∑d∈ci,(1:O)/(∏i,d i).totient:=by
    rw[Ē,show(ci.card:O)=∑_d∈ci,(1:O) by simp]
    refine ç λd hd=> ?_
    obtain⟨ρ,_,_,ν⟩:=ļ hd
    rw[mul_one_div,one_le_div (by exact_mod_cast ă (fM λi _=>ρ i))]
    exact_mod_cast(kV _).trans ν
  have P:ci⊆Æ (λ_:Ψ r=>ε):=λd hd=>by
    obtain⟨ρ,bN,h3,ν⟩:=ļ hd
    exact Ê λi=>Ì ⟨Î ⟨ρ i,
     (Â (fM λk _=>ρ k) (à d (ß i))).trans ν⟩,bN.squarefree_of_dvd (à d (ß i)),h3.coprime_dvd_left (à d (ß i))⟩
  have M:∑d∈ci,(1:O)/(∏i,d i).totient<=θ^r:=by
    rw[á rfl λd hd=>show(1:O)/(∏i,d i).totient=∏i:Ψ r,(1:O)/(d i).totient by
     rw[ń jz i8 (λ_ _=>gf) univ d (ļ hd).2.1,Ė,Ĭ,mq],<-σ]
    exact Ú P λ_ _ _=>æ λ_ _=>by positivity
  exact ζ.trans (Ü (M.trans φ) (Á R))
 refine⟨κ,((ç κ).trans_eq (by rw[ĥ,Ĝ])).trans ?_⟩
 exact(Û bM (ā _).le).trans_eq (by rw[Ĩ,<-ı];congr 2;ring)
lemma ἅ (c b cg a:O): ∀ᶠ x:ℕ in fJ,
    let X:O:=x;let L:=log X;let U:=log L;let s:=L^(1/100:O)
    1000<=L/\10<=U/\1<=log U/\U<=s/\10^6<=s/\100/c<=s/\1000/b<=s/\100*cg<=s/\10000/a<=s:=by
 have d:as (λx:ℕ=>log (x:O)) fJ fJ:=tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have f:=d.eventually (N (1000:O))
 have e:=(tendsto_log_atTop.comp d).eventually (N (10:O))
 have j:=(tendsto_log_atTop.comp (tendsto_log_atTop.comp d)).eventually (N (1:O))
 have h:∀ᶠ x:ℕ in fJ,log (log (x:O))<=(log (x:O))^(1/100:O):=by
  filter_upwards[d.eventually ((isLittleO_log_rpow_atTop (by norm_num:(0:O)<1/100)).bound one_pos),f,e] with x C E G
  dsimp only[p8]at G
  rwa[fT,fT,ĝ,ÿ (by linarith),ÿ (kG (by linarith) _)]at C
 have g:=((tendsto_rpow_atTop (by norm_num:(0:O)<1/100)).comp d).eventually
  (N (max (10^6) (max (100/c) (max (1000/b) (max (100*cg) (10000/a))))))
 filter_upwards[f,e,j,h,g] with x E G D c5 H
 simp only[max_le_iff]at H
 exact⟨E,G,D,c5,H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2⟩
lemma ἐ {r K j:ℕ} {c s U γ α:O} {g:O->O}
  (θ:16<=r) (κ:6<=j) (h:∀p:ℕ,p.Prime->p<=j->p∣K)
  (o:0<c) (ι:10<=U) (η:U<=s) (d:10^6<=s)
  (β:(r:O)<=s^20) (x:(1/2:O)*s^45<=j)
  (ζ:1+∑p∈K.primeFactors,log (p:O)/((p:O)-1)<=4*U^2+2)
  (q:s^35/20<=((K.totient:O)/K)*c)
  (k:Measurable g) (w:∀u,0<=g u/\g u<=1)
  (l:Ĉ g (Č 0)) (e:∀u,u<0\/(r:O)^(1/4:O)<=u->g u=0)
  (y:γ=∫u:O,(g u)^2) (z:α=∫u:O,g u)
  (t:1/(32*s)<=γ) (v:1/s<=α)
  (ε:∫u:O,u*(g u)^2<=(1/4:O)*γ)
  (δ:∫u:O,u^2*(g u)^2<=(r:O)^(1/2:O)*γ):
  let E:=(Icc 1 ⌊exp ((r:O)^(1/4:O)*c)⌋₊).filter (λn=>c0 n/\n.Coprime K)
  let S2:=∑n∈E,(g (log n/c))^2/n.totient
  let S1:=∑n∈E,g (log n/c)/n.totient
  let H:=((K.totient:O)/K)*c*γ
  let G:=((K.totient:O)/K)*c*α
  |S2-H| <=(1/s^20)*H/\|S1-G| <=(1/s^20)*G/\1<=S2/\0<S1/\(∑n∈E,(log n/c)*(g (log n/c))^2/n.totient)/S2<=1/3/\
  (∑n∈E,(log n/c)^2*(g (log n/c))^2/n.totient)/S2<=2*(r:O)^(1/2:O):=by
 intro E S2 S1 H G
 have M:0<s:=by linarith
 have ci:(0:O)<r:=by exact_mod_cast(by omega:0<r)
 have φ:(0:O)<j:=by exact_mod_cast(by omega:0<j)
 set χ:O:=(r:O)^(1/4:O)
 have σ:0<χ:=hH ci _
 have ce:χ<=s^5:=
  (iN ci.le β (by norm_num)).trans_eq (by rw[<-ķ,<-hZ M.le];norm_num)
 have ν:s^34/640<=H:=
  (show s^34/640=s^35/20*(1/(32*s)) by field_simp;ring).trans_le (é q t (by positivity) (by positivity))
 have ρ:s^34/20<=G:=
  (show s^34/20=s^35/20*(1/s) by field_simp).trans_le (é q v (by positivity) (by positivity))
 have ξ:0< H:=lt_of_lt_of_le (by positivity) ν
 have ψ:0< G:=lt_of_lt_of_le (by positivity) ρ
 have h3:=ť (by omega) o σ h k w l e
 have as:=ť (by omega) o σ h (k.pow_const 2)
  (λu=>⟨í _,by nlinarith[w u]⟩)
  (λa ha b hb h8=>ê (w _).1 (l ha hb h8) 2)
  (λu hu=>by rw[e u hu];norm_num)
 set J:=1+∑p∈K.primeFactors,log (p:O)/((p:O)-1)
 have h9:0<=J:=by
  dsimp only[J];linarith[sum_nonneg (s:=K.primeFactors) (f:=λp:ℕ=>log (p:O)/((p:O)-1)) λp hp=>by
    have:(2:O)<=p:=by exact_mod_cast(ϱ hp).two_le
    exact ã (ò (by linarith)) (by linarith)]
 have cc:4*J<=20*s^2:=by nlinarith[ê (by linarith) η 2]
 have k5:2/(j:O)<=1/(2*s^20):=by
  rw[ô φ (by positivity)];linarith[Ŗ d (by norm_num:(8:O)<=10^6) (show 20+1<=45 by omega)]
 have υ:∀{S m:O},s^34/640<=m->m-2<=S->S<=(1+2/(j:O))*m+4*J->|S-m| <=(1/s^20)*m:=by
  intro S m hm cg co
  have N:0< m:=lt_of_lt_of_le (by positivity) hm
  have h0:20*s^2<=(1/(2*s^20))*m:=by
    refine le_trans ?_ (Ü hm (by positivity))
    rw[show(1/(2*s^20))*(s^34/640)=s^14/1280 by field_simp;ring]
    linarith[Ŗ d (by norm_num:(25600:O)<=10^6) (show 2+1<=14 by omega)]
  have X:=Û k5 N.le
  have k4:(2:O)<=20*s^2:=by nlinarith only[d]
  rw[abs_le];constructor
  · linarith only[cg,h0,k4,show(1/s^20)*m=2*((1/(2*s^20))*m) by ring]
  · linarith only[co,cc,h0,X,show(1+2/(j:O))*m=m+(2/(j:O))*m by ring,
     show(1/(2*s^20))*m+(1/(2*s^20))*m=(1/s^20)*m by ring]
 have ω:|S2-H| <=(1/s^20)*H:=by
  have cg:=as.1;have co:=as.2 0;simp only[į,Ġ,Ę,Ğ,ĝ,<-y]at cg co
  exact υ ν cg (by linarith[show(1+2/(j:O))*((K.totient:O)/K)*c*γ=(1+2/(j:O))*H by dsimp only[H];ring])
 have B:|S1-G| <=(1/s^20)*G:=by
  have cg:=h3.1;have co:=h3.2 0;simp only[į,Ġ,Ę,Ğ,ĝ,<-z]at cg co
  exact υ (by linarith[ρ,show(0:O)<=s^34 by positivity]) cg
    (by linarith[show(1+2/(j:O))*((K.totient:O)/K)*c*α=(1+2/(j:O))*G by dsimp only[G];ring])
 have τ:1/s^20<=1/10:=by
  rw[ô (by positivity) (by norm_num)];linarith[ŝ d (show 1<=20 by omega)]
 have A:(9/10:O)*H<=S2:=by linarith[(abs_le.mp ω).1,Û τ ξ.le]
 have bN:(1:O)<=S2:=by linarith[ŝ d (show 1<=34 by omega)]
 have bM:0<S1:=by linarith[(abs_le.mp B).1,Û τ ψ.le]
 have P:(∑n∈E,(log n/c)*(g (log n/c))^2/n.totient)/S2<=1/3:=by
  rw[ö (by linarith)];have T:=as.2 1;simp only[pow_one]at T;push_cast at T
  have k1:4*χ*J<=20*s^7:=by
    have:=é ce cc (by positivity) (by positivity);linarith only[this,show 4*χ*J=χ*(4*J) by ring,show s^5*(20*s^2)=20*s^7 by ring]
  have k3:1+2*((1:O)+1)/j<=11/10:=by
    have:4/(j:O)<=1/10:=by rw[ô φ (by norm_num)];linarith only[x,d,ŝ d (show 1<=45 by omega)]
    linarith only[this]
  have Z:0<=∫u:O,u*(g u)^2:=gV λu=>by
    by_cases hu:u<0; · simp[e u (gE hu)]
    ·push Not at hu;positivity
  have R:(1+2*((1:O)+1)/j)*((K.totient:O)/K)*c*(∫u:O,u*(g u)^2)<=(11/40:O)*H:=by
    have h1:((K.totient:O)/K)*c*(∫u:O,u*(g u)^2)<=(1/4:O)*H:=by
     have:=Ü ε (by positivity:0<=((K.totient:O)/K)*c);dsimp only[H];linarith only[this]
    have:=é k3 h1 (by positivity) (by norm_num)
    linarith only[this,show(1+2*((1:O)+1)/j)*((K.totient:O)/K)*c*(∫u:O,u*(g u)^2)=
     (1+2*((1:O)+1)/j)*(((K.totient:O)/K)*c*(∫u:O,u*(g u)^2)) by ring]
  have Q:20*s^7<=(1/100:O)*H:=
    (by linarith only[Ŗ d (by norm_num:(2000:O)<=10^6) (show 7+1<=33 by omega),Ŗ d (by norm_num:(640:O)<=10^6) (show 33+1<=34 by omega)]:20*s^7<=(1/100:O)*(s^34/640)).trans
     (Ü ν (by norm_num))
  linarith only[T,R,Q,k1,A,ξ]
 have L:(∑n∈E,(log n/c)^2*(g (log n/c))^2/n.totient)/S2<=2*(r:O)^(1/2:O):=by
  rw[ö (by linarith)];have Y:=as.2 2;push_cast at Y
  have k0:4*χ^2*J<=20*s^12:=by
    have:=é ((ê σ.le ce 2).trans_eq (by ring):χ^2<=s^10) cc (by positivity) (by positivity)
    linarith only[this,show 4*χ^2*J=χ^2*(4*J) by ring,show s^10*(20*s^2)=20*s^12 by ring]
  have k2:1+2*((2:O)+1)/j<=3/2:=by
    have:6/(j:O)<=1/2:=by rw[ô φ (by norm_num)];linarith only[x,d,ŝ d (show 1<=45 by omega)]
    linarith only[this]
  have W:(1:O)<=(r:O)^(1/2:O):=ph (by exact_mod_cast(by omega:1<=r)) (by norm_num)
  have R:(1+2*((2:O)+1)/j)*((K.totient:O)/K)*c*(∫u:O,u^2*(g u)^2)<=(3/2:O)*(r:O)^(1/2:O)*H:=by
    have h1:((K.totient:O)/K)*c*(∫u:O,u^2*(g u)^2)<=(r:O)^(1/2:O)*H:=by
     have:=Ü δ (by positivity:0<=((K.totient:O)/K)*c);dsimp only[H];linarith only[this]
    have:=é k2 h1 (ä (by positivity) (gV λ_=>by positivity)) (by norm_num)
    linarith only[this,show(1+2*((2:O)+1)/j)*((K.totient:O)/K)*c*(∫u:O,u^2*(g u)^2)=
     (1+2*((2:O)+1)/j)*(((K.totient:O)/K)*c*(∫u:O,u^2*(g u)^2)) by ring]
  have Q:20*s^12<=(1/10:O)*(r:O)^(1/2:O)*H:=by
    have h1:20*s^12<=(1/10:O)*(s^34/640):=by
     linarith only[Ŗ d (by norm_num:(128000:O)<=10^6) (show 12+1<=34 by omega)]
    have h2:=Û (Ü W (by norm_num:(0:O)<=1/10)) ξ.le
    linarith only[h1,h2,ν]
  have h4:(18/10:O)*(r:O)^(1/2:O)*H<=2*(r:O)^(1/2:O)*S2:=by
    have:=Ü A (by positivity:0<=2*(r:O)^(1/2:O))
    linarith only[this,show 2*(r:O)^(1/2:O)*((9/10:O)*H)=(18/10:O)*(r:O)^(1/2:O)*H by ring]
  have h7:0<=(r:O)^(1/2:O)*H:=by positivity
  linarith only[Y,R,Q,k0,h4,h7]
 exact⟨ω,B,bN,bM,P,L⟩
lemma ἑ {r R W e:ℕ} {X L U y s w A q h a:O}
  (p:0<L) (o:0<X) (g:X=exp L) (b:L=s^100)
  (z:10<=U) (v:U<=s) (d:10^6<=s)
  (t:(r:O)<=s^20) (k:(R:O)<=exp (L/10)) (u:(W:O)<=exp (2*s^45))
  (f:X<=y) (n:A=((e:O)/W)*w^r) (m:exp (-4*s^40)<=A)
  (c:0<=a) (j:a<=(R:O)*exp (2*(4*U+10)+2*(r:O)*U))
  (l:|q-w^r| <=(1/(8*U^4))*w^r)
  (x:|h-((e:O)/W)*(2*(⌊y⌋₊:O)+1)*q| <=(W:O)*a^2):((R:O)*exp (2*(4*U+10)+(r:O)*U))^2<=X^(1/4:O)/\
  |h-2*y*A| <=(1/U^4)*(2*y*A):=by
 set cc:=4*U+10
 have β:0<A:=lt_of_lt_of_le (ā _) m
 have α:0<y:=lt_of_lt_of_le o f
 have ω:cc<=5*s:=by dsimp only[cc];linarith
 have φ:(r:O)*U<=s^21:=by
  have:=é t v (by linarith) (by positivity);linarith[show s^20*s=s^21 by ring]
 constructor
 ·rw[g,<-pM]
  have ρ:(R:O)*exp (2*cc+(r:O)*U)<=exp (L/10+2*cc+(r:O)*U):=
    (Û k (ā _).le).trans_eq (by rw[<-ı];congr 1;ring)
  refine(ê (by positivity) ρ 2).trans ((exp_nat_mul _ 2).symm.trans_le (ð ?_))
  rw[b];linarith[Ŗ d (by norm_num:(500:O)<=10^6) (show 99+1<=100 by omega),
    aH d (show 21<=99 by omega),ŝ d (show 1<=99 by omega)]
 ·set γ:O:=2*(⌊y⌋₊:O)+1
  have θ:(W:O)*a^2<=(1/(4*U^4))*(2*y*A):=by
    have ι:(W:O)*a^2<=exp (L/4):=by
     have ν:a^2<=exp (2*(L/10+2*cc+2*(r:O)*U)):=
       (ê c (j.trans ((Û k (ā _).le).trans_eq
         (by rw[<-ı];congr 1;ring))) 2).trans_eq (exp_nat_mul _ 2).symm
     refine(é u ν (í _) (ā _).le).trans ((exp_add _ _).symm.trans_le (ð ?_))
     rw[b];linarith[Ŗ d (by norm_num:(1000:O)<=10^6) (show 45+1<=100 by omega),
       aH d (show 21<=45 by omega),ŝ d (show 1<=45 by omega)]
    have σ:4*U^4<=exp (s^40):=by
     have:=ê (by linarith) v 4
     linarith[ó (s^40),Ŗ d (by norm_num:(4:O)<=10^6) (show 4+1<=40 by omega)]
    have η:exp (-s^40)<=1/(4*U^4):=by rw[exp_neg,Į];exact inv_anti₀ (by positivity) σ
    have κ:exp (L-4*s^40)<=2*y*A:=by
     have υ:=é f m (ā _).le (by linarith)
     rw[g,<-ı,show L+-4*s^40=L-4*s^40 by ring]at υ;linarith[mul_pos α β]
    refine ι.trans (le_trans ?_ (é η κ (ā _).le (by positivity)))
    rw[<-ı];refine ð ?_;rw[b]
    linarith[Ŗ d (by norm_num:(100:O)<=10^6) (show 40+1<=100 by omega)]
  have ζ:|((e:O)/W)*γ*q-2*y*A| <=(3/(4*U^4))*(2*y*A):=by
    have ξ:|γ-2*y| <=2:=abs_le.mpr ⟨by dsimp only[γ];linarith[gd y],by dsimp only[γ];linarith[ď α.le]⟩
    have τ:(2:O)<=(1/(8*U^4))*(2*y):=by
     have B:=ê (by linarith) v 4
     have υ:8*U^4<=y:=by
       linarith[ó L,g,Ŗ d (by norm_num:(8:O)<=10^6) (show 4+1<=100 by omega)]
     rw[show(1/(8*U^4))*(2*y)=2*(y/(8*U^4)) by ring]
     linarith[(one_le_div (by positivity)).mpr υ]
    have δ:γ<=2*(2*y):=by dsimp only[γ];linarith[ď α.le,mo p.le]
    rw[show((e:O)/W)*γ*q-2*y*A=((e:O)/W)*γ*(q-w^r)+(γ-2*y)*A by rw[n];ring]
    have ψ:|((e:O)/W)*γ*(q-w^r)| <=(1/(4*U^4))*(2*y*A):=by
     rw[Ħ,Ħ,ÿ (by positivity),ÿ (by positivity)]
     exact(é (Ü δ (by positivity)) l (ï _) (by positivity)).trans_eq (by rw[n];ring)
    have χ:|(γ-2*y)*A| <=(1/(8*U^4))*(2*y*A):=by
     rw[Ħ,ÿ β.le];exact(Û (ξ.trans τ) β.le).trans_eq (by ring)
    have ε:=Ā (((e:O)/W)*γ*(q-w^r)) ((γ-2*y)*A)
    have cg:(1/(4*U^4)+1/(8*U^4))*(2*y*A)<=(3/(4*U^4))*(2*y*A):=
     Û (by field_simp;norm_num) (by positivity)
    linarith
  have ε:=Ā (h-((e:O)/W)*γ*q) (((e:O)/W)*γ*q-2*y*A)
  rw[Ĵ]at ε
  linarith[show(1/(4*U^4))*(2*y*A)+(3/(4*U^4))*(2*y*A)=(1/U^4)*(2*y*A) by ring]
set_option maxHeartbeats 400000 in
lemma Ἀ {r W B p:ℕ}
  {m cg l X L U s η γ α ρ θ h g A b d w q f:O}
  (P:16<=r) (ζ:1<=W) (υ:(B:O)≠0)
  (β:((W*B).totient:O)/((W*B:ℕ):O)=((W.totient:O)/W)*((B.totient:O)/B))
  (y:(1/2:O)<=(B.totient:O)/B)
  (as:0< m) (R:0<cg) (σ:0<l)
  (u:0<X) (ν:L=s^100) (Q:10<=U) (co:U<=s)
  (o:10^6<=s) (ci:1000/m<=s) (N:100*cg<=s) (ω:10000/l<=s)
  (z:(r:O)<=s^20) (τ:(W:O)<=exp (2*s^45))
  (κ:(1/10:O)*X/L<=b) (ξ:(r:O)*η=L/10)
  (δ:0<γ) (ε:l*(U/10)*γ<=α^2)
  (k:h=((W*B).totient:O)/((W*B:ℕ):O)*η*α)
  (j:g=((W*B).totient:O)/((W*B:ℕ):O)*η*γ)
  (c:0<h) (e:0<g) (ι:0<ρ) (x:0<θ)
  (bM:|ρ-h| <=(1/s^20)*h)
  (bN:|θ-g| <=(1/s^20)*g)
  (χ:A=((p:O)/W)*θ^r) (φ:exp (-4*s^40)<=A)
  (v:|d-(r:O)*(θ^(r-1)*ρ^2)| <=(1/(8*U^4))*((r:O)*(θ^(r-1)*ρ^2)))
  (ψ:f<=4*U+10) (J:0<=q) (K:q<=cg*X*exp (-m*s^50))
  (M:|w-((p:O)/W.totient)*b*d| <=(r:O)*W*(exp (2*(4*U+10)+(r:O)*U))^2* √((2*X/W.totient)*exp (18*(r:O)^2*f)*q)):
  let cp:=((B.totient:O)/B)*b*(L/10)*(α^2/γ)*A
  |w-cp| <=(1/U^4)*cp:=by
 intro cp
 set cc:=4*U+10
 have h6:0<s:=by linarith
 have k8:0<L:=by rw[ν];positivity
 have b8:0<A:=lt_of_lt_of_le (ā _) φ
 have b6:0<b:=lt_of_lt_of_le (by positivity) κ
 have k3:(0:O)<r:=by exact_mod_cast(by omega:0<r)
 have a4:(W:O)≠0:=by exact_mod_cast(by omega:W≠0)
 have k5:(W.totient:O)≠0:=by exact_mod_cast(ă ζ).ne'
 have a0:0<α^2:=lt_of_lt_of_le (by positivity) ε
 have T:0<cp:=by dsimp only[cp];have:(0:O)<(B.totient:O)/B:=lt_of_lt_of_le (by norm_num) y;positivity
 let S:O:=((p:O)/W.totient)*b*((r:O)*(θ^(r-1)*ρ^2))
 let Z:O:=ρ/h;let cK:O:=θ/g
 have h4:S=cp*(Z^2/cK):=by
  have k6:θ^(r-1)=θ^r/θ:=(eq_div_iff x.ne').mpr (by rw[<-pow_succ,show r-1+1=r by omega])
  dsimp only[S,cp,Z,cK];rw[χ,k,j,β,<-ξ,k6]
  have k4:((W.totient:O)/W*((B.totient:O)/B)*η*α)≠0:=by rw[<-β,<-k];exact c.ne'
  have D:((W.totient:O)/W*((B.totient:O)/B)*η*γ)≠0:=by rw[<-β,<-j];exact e.ne'
  have c7:(B.totient:O)≠0:=λh0=>k4 (by simp[h0])
  have H:η≠0:=λh0=>k4 (by simp[h0])
  have G:α≠0:=λh0=>k4 (by simp[h0])
  field_simp[a4,k5,υ,c7,H,G,x.ne',δ.ne',k4,D]
 have c9:1/s^20<=1/10:=by rw[ô (by positivity) (by norm_num)];linarith[ŝ o (show 1<=20 by omega)]
 have a5:|Z-1| <=1/s^20:=by dsimp only[Z];rwa[div_sub_one c.ne',ħ,abs_of_pos c,ö c]
 have b9:|cK-1| <=1/s^20:=by dsimp only[cK];rwa[div_sub_one e.ne',ħ,abs_of_pos e,ö e]
 have h7:|Z^2/cK-1| <=1/(4*U^4):=by
  have h9:(1/2:O)<=cK:=by linarith[(abs_le.mp b9).1]
  have b5:Z<=2:=by linarith[(abs_le.mp a5).2]
  have b4:0<=Z:=ã ι.le c.le
  have a9:|Z^2-cK| <=4/s^20:=by
    rw[show Z^2-cK=(Z-1)*(Z+1)-(cK-1) by ring]
    have h2:=abs_sub ((Z-1)*(Z+1)) (cK-1)
    rw[Ħ,abs_of_nonneg (a:=Z+1) (by linarith)]at h2
    linarith[é a5 (by linarith:Z+1<=3) (by linarith) (by positivity),show(1/s^20)*3+1/s^20=4/s^20 by ring]
  have b0:|Z^2/cK-1| <=8/s^20:=by
    rw[div_sub_one (by linarith),ħ,abs_of_pos (a:=cK) (by linarith)]
    exact(div_le_div₀ (by positivity) a9 (by norm_num) h9).trans_eq (by ring)
  refine b0.trans ?_
  rw[ô (by positivity) (by positivity)]
  linarith[ê (by linarith) co 4,Ŗ o (by norm_num:(32:O)<=10^6) (show 4+1<=20 by omega)]
 have Y:|S-cp| <=(1/(4*U^4))*cp:=by
  rw[h4,show cp*(Z^2/cK)-cp=cp*(Z^2/cK-1) by ring,Ħ,abs_of_pos T,ĩ]
  exact Û h7 T.le
 have h3:S<=2*cp:=by
  have h2:(1/(4*U^4):O)<=1:=(ø (by positivity)).mpr (by linarith[one_le_pow₀ (by linarith:(1:O)<=U) (n:=4)])
  linarith[(abs_le.mp Y).2,Û h2 T.le]
 have b1:|((p:O)/W.totient)*b*d-S| <=(1/(4*U^4))*cp:=by
  rw[show((p:O)/W.totient)*b*d-S=((p:O)/W.totient)*b*(d-(r:O)*(θ^(r-1)*ρ^2)) by dsimp only[S];ring,
    Ħ,ÿ (by positivity)]
  refine(Ü v (by positivity)).trans ?_
  rw[show((p:O)/W.totient)*b*((1/(8*U^4))*((r:O)*(θ^(r-1)*ρ^2)))=(1/(8*U^4))*S by dsimp only[S];ring]
  linarith[Ü h3 (by positivity:0<=1/(8*U^4)),show(1/(8*U^4))*(2*cp)=(1/(4*U^4))*cp by ring]
 have b7:(r:O)*W*(exp (2*cc+(r:O)*U))^2*
    √((2*X/W.totient)*exp (18*(r:O)^2*f)*q)<=(1/(4*U^4))*cp:=by
  set ce:=s^20+2*s^45+4*cc+2*(r:O)*U+9*(r:O)^2*cc-(m/2)*s^50
  have a7:(2*X/W.totient)*exp (18*(r:O)^2*f)*q<=
     2*X*exp (18*(r:O)^2*cc)*(cg*X*exp (-m*s^50)):=by
    gcongr;exact div_le_self (by positivity) (by exact_mod_cast ă ζ)
  have h8:√(2*X*exp (18*(r:O)^2*cc)*(cg*X*exp (-m*s^50)))=
     X*√(2*cg)*exp (9*(r:O)^2*cc-(m/2)*s^50):=by
    have a6:2*X*exp (18*(r:O)^2*cc)*(cg*X*exp (-m*s^50))=
       X^2*(2*cg)*(exp (9*(r:O)^2*cc-(m/2)*s^50))^2:=by
     rw[<-İ];push_cast
     have h1:exp (18*(r:O)^2*cc)*exp (-m*s^50)=exp (2*(9*(r:O)^2*cc-(m/2)*s^50)):=by
       rw[<-ı];congr 1;ring
     rw[show 2*X*exp (18*(r:O)^2*cc)*(cg*X*exp (-m*s^50))=X^2*(2*cg)*(exp (18*(r:O)^2*cc)*exp (-m*s^50)) by ring,h1]
    rw[a6,og (by positivity:0<=X^2*(2*cg)),og (í X),mO u.le,mO (ā _).le]
  have k2:(r:O)*W*(exp (2*cc+(r:O)*U))^2*
     √((2*X/W.totient)*exp (18*(r:O)^2*f)*q)<=X*√(2*cg)*exp ce:=by
    have h1:=Ü (sqrt_le_sqrt a7) (by positivity:0<=(r:O)*W*(exp (2*cc+(r:O)*U))^2)
    rw[h8]at h1
    have E:(r:O)*W<=exp (s^20+2*s^45):=by
     rw[ı];exact é (z.trans (by linarith only[ó (s^20)])) τ (Á W) (ā _).le
    refine h1.trans ?_
    rw[<-İ];push_cast
    have h2:=Û E (by positivity:0<=exp (2*(2*cc+(r:O)*U))*(X*√(2*cg)*exp (9*(r:O)^2*cc-(m/2)*s^50)))
    rw[mul_assoc ((r:O)*W)]
    refine h2.trans_eq ?_
    rw[show exp (s^20+2*s^45)*(exp (2*(2*cc+(r:O)*U))*(X*√(2*cg)*exp (9*(r:O)^2*cc-(m/2)*s^50)))=X*√(2*cg)*(exp (s^20+2*s^45)*exp (2*(2*cc+(r:O)*U))*exp (9*(r:O)^2*cc-(m/2)*s^50)) by ring,
     <-ı,<-ı];exact Ć (λt=>X*√(2*cg)*exp t) (by dsimp only[ce];ring)
  have k1:X*√(2*cg)*exp ce<=X*(l/(8000*s^3))*exp (-4*s^40):=by
    have h1:√(2*cg)<=(l/(8000*s^3))*exp (s^45):=by
     have a3:√(2*cg)<=s:=sqrt_le_iff.mpr ⟨h6.le,by nlinarith only[o,N]⟩
     have c8:8000/l<=s:=(Ý (by norm_num) σ.le).trans ω
     have hp:=é a3 (Û c8 (by positivity:0<=s^3)) (by positivity) h6.le
     have a8:√(2*cg)*(8000*s^3/l)<=exp (s^45):=by
       linarith[hp,aH o (show 5<=45 by omega),ó (s^45),
         show√(2*cg)*(8000*s^3/l)=√(2*cg)*((8000/l)*s^3) by ring,show s*(s*s^3)=s^5 by ring]
     rw[ĸ,õ (by positivity)]
     have:=Ü a8 σ.le
     rwa[show l*(√(2*cg)*(8000*s^3/l))=√(2*cg)*(8000*s^3) by field_simp[σ.ne']]at this
    have e1:ce+s^45<=-4*s^40:=by
     have c6:cc<=5*s:=by dsimp only[cc];linarith
     have e3:(r:O)*U<=s^21:=by linarith[é z co (by linarith) (by positivity),show s^20*s=s^21 by ring]
     have C:(r:O)^2<=s^40:=by linarith[ê k3.le z 2,show(s^20)^2=s^40 by ring]
     have e0:(r:O)^2*cc<=5*s^41:=by linarith[é C c6 (by dsimp only[cc];linarith) (by positivity),show s^40*(5*s)=5*s^41 by ring]
     have e2:1000<=m*s:=by linarith only[(ö as).mp ci,mul_comm s m]
     have e6:500*s^45<=(m/2)*s^50:=by
       have:=Û (by linarith:(500:O)<=(m/2)*s) (by positivity:0<=s^45)
       have:=Ü (aH o (show 46<=50 by omega)) (by positivity:0<=m/2)
       linarith[show(m/2)*s*s^45=(m/2)*s^46 by ring]
     dsimp only[ce]
     linarith[aH o (show 20<=45 by omega),aH o (show 21<=45 by omega),aH o (show 40<=45 by omega),
       aH o (show 41<=45 by omega),ŝ o (show 1<=45 by omega)]
    refine(Û (Ü h1 u.le) (ā _).le).trans ?_
    rw[show X*(l/(8000*s^3)*exp (s^45))*exp ce=X*(l/(8000*s^3))*exp (ce+s^45) by rw[exp_add];ring]
    gcongr
  have k0:X*(l/(8000*s^3))*exp (-4*s^40)<=(1/(4*U^4))*cp:=by
    have e5:X/100<=b*(L/10):=by
     have:=Û κ (by positivity:0<=L/10)
     rwa[show(1/10:O)*X/L*(L/10)=X/100 by field_simp[k8.ne'];ring]at this
    have c5:l/(8000*s^3)<=(1/(4*U^4))*((1/2:O)*(l*(U/10)))/100:=by
     rw[show(1/(4*U^4))*((1/2:O)*(l*(U/10)))/100=l/(8000*U^3) by field_simp[show U≠0 by linarith];ring]
     gcongr
    have k7:(1/2:O)*b*(L/10)*(l*(U/10))*A<=cp:=by
     dsimp only[cp];gcongr;exact(õ δ).mpr ε
    have h1:=Û (Ü c5 u.le) (ā (-4*s^40)).le
    rw[show X*((1/(4*U^4))*((1/2:O)*(l*(U/10)))/100)*exp (-4*s^40)=(1/(4*U^4))*((1/2:O)*(X/100)*(l*(U/10))*exp (-4*s^40)) by ring]at h1
    refine h1.trans (le_trans ?_ (Ü k7 (by positivity)))
    rw[show(1/2:O)*b*(L/10)*(l*(U/10))*A=(1/2:O)*(b*(L/10))*(l*(U/10))*A by ring]
    gcongr
  exact(k2.trans k1).trans k0
 have a2:=Ā (w-((p:O)/W.totient)*b*d) (((p:O)/W.totient)*b*d-cp)
 have a1:=Ā (((p:O)/W.totient)*b*d-S) (S-cp)
 rw[Ĵ]at a2 a1
 have e7:(3/(4*U^4))*cp<=(1/U^4)*cp:=Û (by field_simp;norm_num) T.le
 linarith[show(1/(4*U^4))*cp+(1/(4*U^4))*cp+(1/(4*U^4))*cp=(3/(4*U^4))*cp by ring]
set_option maxHeartbeats 800000 in
theorem h4: ∀c c₁ c₂ cg d₁:O,0<c->0<c₁->0<c₂->0<cg->0<d₁-> ∀ᶠ x:ℕ in fJ,
     let X:O:=x
     let L:=V X
     let U:=V L
     let y:=c*X*L*V U/U
     let r:=⌊L^(1/5:O)⌋₊
     let P:=(fD (x/2) x).filter fH
     let cc:=(fD x ⌊y⌋₊).filter fH
     let T:=fy (-(⌊y⌋₊:ℤ)) (⌊y⌋₊:ℤ)
     (1/10:O)*X/L<=(P.card:O)->
     ∀(B:ℕ) (M:ℕ->O) (bM:fI ℕ) (g:O->O),(B=1\/B.Prime)->(B:O)<=fB (c₁*√L)->(∀q∈fy 1 ⌊X^(1/3:O)⌋₊,fA q B->∀a:(c2 q)ˣ,
         |(((fD (x/2) x).filter (fun p:ℕ=>p.Prime/\(p:c2 q)=(a:c2 q))).card:O)-(P.card:O)/(q.totient:O)| <=M q)->
       (∑q∈(fy 1 ⌊X^(1/3:O)⌋₊).filter (fun q=>fA q B),M q)<=cg*X*fB (-c₂*√L)->bM.card=r->(∀h∈bM,h.Prime/\r<h/\h<=2*r^2)->Measurable g->(∀u,0<=g u/\g u<=1)->AntitoneOn g (oJ 0)->(∀u,u<0\/(r:O)^(1/4:O)<=u->g u=0)->
       let γ:=∫u:O,(g u)^2
       let α:=∫u:O,g u
       (32*V r)⁻¹<=γ->(∫u:O,u*(g u)^2)<=(1/4)*γ->(∫u:O,u^2*(g u)^2)<=(r:O)^(1/2:O)*γ->d₁*V r*γ<=α^2->
       ∃(w:ℕ->ℤ->O) (A:O),X^(-(1/20:O))<=A/\(∀p∈P,(∀n,0<=w p n)/\(∀n,n∉T->w p n=0)/\(∀n,w p n<=X^(1/4:O))/\
           |(∑n∈T,w p n)-2*y*A| <=(1/U^4)*(2*y*A))/\
         (∀q∈cc,let cp:=(B.totient:O)/(B:O)*(P.card:O)*(L/10)*(α^2/γ)*A
           |(∑p∈P,∑h∈bM,w p ((q:ℤ)-(h:ℤ)*p))-cp| <=(1/U^4)*cp):=by
 intro c c₁ c₂ cg d₁ hc _hc₁ n3 hC b8
 filter_upwards[ἅ c c₂ cg d₁] with x hx
 intro X L U y r P cc T a8 B M bM g hB _hB_exp k5 b3 b0 k7
  hg_meas hg01 hg_anti hg_supp γ α hγ_ge hmom1 hmom2 hα2_ge
 let s:O:=L^(1/100:O)
 obtain⟨G,τ,b7,h6,f,m6,f7,m7,D⟩:=hx
 have ρ:0<L:=by linarith
 have b6:0<s:=by linarith
 have ζ:0<X:=by
  by_contra hle;push Not at hle
  have:L=0:=by dsimp only[L];rw[le_antisymm hle (Á x),log_zero]
  linarith
 have bN:X=exp L:=(exp_log ζ).symm
 have ε:∀k:ℕ,L^((k:O)/100:O)=s^k:=λk=>by
  dsimp only[s];rw[<-ķ,<-hZ ρ.le];congr 1;ring
 have b:L=s^100:=by have:=ε 100;norm_num at this;exact this
 have g2:L^(1/5:O)=s^20:=by have:=ε 20;norm_num at this;exact this
 have e9:L^(9/20:O)=s^45:=by have:=ε 45;norm_num at this;exact this
 have g3:√L=s^50:=by rw[iq];have:=ε 50;norm_num at this;exact this
 let δ:ℕ:=⌊L^(9/20:O)⌋₊
 let C:Ξ ℕ:=(ϑ δ).filter (λp=>¬p∣B)
 let W:ℕ:=∏p∈C,p
 let K:ℕ:=W*B
 let η:O:=(L/10)/r
 let R:ℕ:=⌊exp ((r:O)*η)⌋₊
 have a1:(r:O)=(⌊s^20⌋₊:O):=by dsimp only[r];rw[g2]
 have v:(r:O)<=s^20:=a1▸ď (by positivity)
 have e5:(1/2:O)*s^20<=r:=by linarith[a1,gd (s^20),ŝ f (show 1<=20 by omega)]
 have k1:16<=r:=by exact_mod_cast(by linarith[ŝ f (show 1<=20 by omega)]:(16:O)<=r)
 have o:(0:O)<r:=by exact_mod_cast(by omega:0<r)
 have b2:(δ:O)=(⌊s^45⌋₊:O):=by dsimp only[δ];rw[e9]
 have h7:(δ:O)<=s^45:=b2▸ď (by positivity)
 have b1:(1/2:O)*s^45<=δ:=by linarith[b2,gd (s^45),ŝ f (show 1<=45 by omega)]
 have f0:6<=δ:=by exact_mod_cast(by linarith[ŝ f (show 1<=45 by omega)]:(6:O)<=δ)
 have N:(0:O)<δ:=by exact_mod_cast(by omega:0<δ)
 have k0:(r:O)^2<=s^40:=(ê o.le v 2).trans_eq (by ring)
 have h8:4*r^2<=δ:=by exact_mod_cast(by linarith[Ŗ f (by norm_num:(8:O)<=10^6) (show 40+1<=45 by omega)]:(4*r^2:O)<=δ)
 have co:0<η:=by dsimp only[η];positivity
 have ν:(r:O)*η=L/10:=mul_div_cancel₀ (L/10) o.ne'
 have e0:(1/10:O)*s^80<=η:=by
  dsimp only[η];rw[õ o,b]
  linarith[Ü v (by positivity:(0:O)<=(1/10:O)*s^80),show(1/10:O)*s^80*s^20=s^100/10 by ring]
 have χ:δ<=R:=jg (by
  rw[ν,b]
  linarith[Ŗ f (by norm_num:(10:O)<=10^6) (show 45+1<=100 by omega),ó (s^100/10)])
 have e8:1<=R:=(by omega:1<=δ).trans χ
 have φ:(R:O)<=exp (L/10):=by dsimp only[R];rw[ν];exact ď (kW _)
 have Z:((R^2:ℕ):O)<=exp (L/5):=by
  push_cast;exact(ê (Á R) φ 2).trans_eq (by rw[<-İ];congr 1;ring)
 have a4:((R^2:ℕ):O)+3<=exp L:=by
  have h1:=Ü (by linarith[ó (4*L/5)]:(4:O)<=exp (4*L/5)) (ā (L/5)).le
  rw[<-ı,show L/5+4*L/5=L by ring]at h1
  linarith[mo (by linarith:(0:O)<=L/5)]
 have H:(R:O)+3<=exp L:=by linarith[show(R:O)<=((R^2:ℕ):O) by exact_mod_cast(by nlinarith[e8]:R<=R^2)]
 have E:(δ:O)+3<=exp L:=by linarith[show(δ:O)<=R by exact_mod_cast χ]
 have g1:R<x/2:=by
  have f2:=Û (by linarith[ó (9*L/10)]:(10:O)<=exp (9*L/10)) (ā (L/10)).le
  rw[<-ı,show 9*L/10+L/10=L by ring]at f2
  have h2:X<=2*((x/2:ℕ):O)+1:=by dsimp only[X];exact_mod_cast(by omega:x<=2*(x/2)+1)
  exact_mod_cast(by rw[bN]at h2;linarith[mo (by linarith:(0:O)<=L/10)]:(R:O)<((x/2:ℕ):O))
 have ι:∀p∈C,p.Prime:=λp hp=>(Õ (Ë hp).1).2
 have ξ:c0 W:=(Ľ C id λp hp=>(ι p hp).one_le).mpr
  ⟨λp hp=>(ι p hp).squarefree,λp hp q hq n2=>(ik (ι p hp) (ι q hq)).mpr n2⟩
 have e7:W.primeFactors=C:=ň ι
 have k2:1<=W:=ϰ ξ.ne_zero
 have t:∀p∈W.primeFactors,p<=δ:=λp hp=>(Õ (Ë (e7▸hp)).1).1
 have Q:W.Coprime B:=û λp hp=>by
  rcases hB with rfl | c6
  · exact Nat.coprime_one_right p
  · exact(ik (ι p hp) c6).mpr λe=>(Ë hp).2 (e▸dvd_rfl)
 have l:∀p:ℕ,p.Prime->p<=δ->p∣K:=λp n0 n1=>by
  by_cases cK:p∣B
  · exact dvd_mul_of_dvd_right cK W
  · exact dvd_mul_of_dvd_left (à id (Ì ⟨Ö ⟨n1,n0⟩,cK⟩)) B
 have z:(W:O)<=exp (2*s^45):=by
  have f8:W<=∏p∈ϑ δ,p:=
    Â (fM λp hp=>(Õ hp).2.pos) (ú _ _ id (gr _ _))
  have n4:(W:O)<=(4:O)^δ:=(show(W:O)<=∏p∈ϑ δ,(p:O) by rw[<-Ė];exact_mod_cast f8).trans (ŷ δ)
  have e6:log (4:O)<=2:=by rw[show(4:O)=2^2 by norm_num,log_pow];push_cast;linarith[Ď]
  refine n4.trans ((by rw[<-ķ,i9 (by norm_num:(0:O)<4),ĩ]:(4:O)^δ=exp ((δ:O)*log 4)).trans_le ?_)
  exact ð (by linarith[é h7 e6 (ò (by norm_num:(1:O)<=4)) (by positivity)])
 have g0:W*R^2<=⌊X^(1/3:O)⌋₊:=jg (by
  rw[bN,<-pM];push_cast
  refine((é z (by exact_mod_cast Z) (í _) (ā _).le).trans_eq (exp_add _ _).symm).trans (ð ?_)
  rw[b];linarith[Ŗ f (by norm_num:(20:O)<=10^6) (show 45+1<=100 by omega)])
 have κ:2*r^2*x<=⌊y⌋₊:=jg (by
  have f9:s^99<=s^100*log U/U:=by
    rw[õ (by linarith)]
    have h1:=Ü h6 (by positivity:0<=s^99)
    have h2:=le_mul_of_one_le_right (by positivity:0<=s^100) b7
    linarith[show s^99*s=s^100 by ring]
  have e1:c*s^99*X<=y:=by
    dsimp only[y];rw[b]
    linarith[Ü f9 (by positivity:0<=c*X),
     show c*X*(s^100*log U/U)=c*X*s^100*log U/U by ring,show c*X*s^99=c*s^99*X by ring]
  have p3:100*s^98<=c*s^99:=by
    linarith[Û ((ö hc).mp m6) (by positivity:0<=s^98),show c*s*s^98=c*s^99 by ring]
  push_cast
  exact(Û (by linarith[aH f (show 40<=98 by omega),show(0:O)<=s^98 by positivity]:(2:O)*(r:O)^2<=c*s^99) ζ.le).trans e1)
 have k9:X<=y:=by
  have h1:((2*r^2*x:ℕ):O)<=y:=(by exact_mod_cast κ:((2*r^2*x:ℕ):O)<=⌊y⌋₊).trans (ď (by dsimp only[y];positivity))
  push_cast at h1;linarith[Û (by nlinarith[show(1:O)<=r by exact_mod_cast(by omega:1<=r)]:(1:O)<=2*(r:O)^2) ζ.le]
 let eH:Ψ r≃↥bM:=(kp (by rw[pk];exact b0)).symm
 let h:Ψ r->ℕ:=λi=>(eH i).1
 have ce:∀i:Ψ r,(h i).Prime/\r<h i/\h i<=2*r^2:=λi=>k7 (eH i).1 (eH i).2
 have k6:log (δ:O)<=U:=ñ N (h7.trans (by rw[b];exact aH f (by omega)))
 have f4:log (r:O)<=U:=ñ o (v.trans (by rw[b];exact aH f (by omega)))
 have ω:U/10<=log (r:O):=by
  have f2:L^(1/10:O)=s^10:=by have:=ε 10;norm_num at this;exact this
  have h2:=ñ (hH ρ _) (show L^(1/10:O)<=r by rw[f2];linarith[Ŗ f (by norm_num:(2:O)<=10^6) (show 10+1<=20 by omega)])
  rw[nb ρ]at h2;linarith
 have k4:1+∑p∈K.primeFactors,log (p:O)/((p:O)-1)<=4*U^2+2:=Ŷ (by omega) τ k6 ξ t hB
 have f1:(B:O)≠0:=by rcases hB with rfl | c6;norm_num;exact_mod_cast c6.ne_zero
 have h0:(1/2:O)<=(B.totient:O)/B:=by
  rcases hB with rfl | c6
  · norm_num
  · rw[gW c6,gl c6.one_lt.le,Ę]
    have g4:(2:O)<=B:=(by exact_mod_cast c6.two_le)
    rw[õ (by linarith only[g4])];linarith only[g4]
 have a9:((W*B).totient:O)/((W*B:ℕ):O)=((W.totient:O)/W)*((B.totient:O)/B):=by
  rw[gf Q];push_cast;ring
 have J:s^35/20<=((K.totient:O)/K)*η:=by
  have n5:1/(2*s^45)<=(K.totient:O)/K:=by
    dsimp only[K];rw[a9]
    exact(show 1/(2*s^45)=1/s^45*(1/2) by ring).trans_le
     (é ((Þ þ N h7).trans (Ū k2 (by omega) t)) h0 (by norm_num) (by positivity))
  exact(show s^35/20=1/(2*s^45)*((1/10:O)*s^80) by field_simp;ring).trans_le (é n5 e0 (by positivity) (by positivity))
 have σ:1/(32*s)<=γ:=by rw[Į];exact(inv_anti₀ (by linarith) (by linarith)).trans hγ_ge
 have h9:0<γ:=lt_of_lt_of_le (by positivity) σ
 have as:1/s<=α:=by
  have c9:0<=α:=gV λu=>(hg01 u).1
  have m2:1/(32*U)<=γ:=by rw[Į];exact(inv_anti₀ (by linarith) (by linarith)).trans hγ_ge
  have h1:d₁/320<=α^2:=by
    have:=(é (Ü ω b8.le) m2 (by positivity) (by positivity)).trans hα2_ge
    rwa[show d₁*(U/10)*(1/(32*U))=d₁/320 by field_simp[show U≠0 by linarith];ring]at this
  have h3:(1/s)^2<=d₁/320:=by
    rw[div_pow,one_pow,ô (by positivity) (by norm_num)]
    linarith[Û ((ö b8).mp D) b6.le,show d₁*s*s=d₁*s^2 by ring]
  exact le_of_pow_le_pow_left₀ (by norm_num:2≠0) c9 (h3.trans h1)
 obtain⟨a2,a3,S,Y,c8,b5⟩:=ἐ k1 f0 l co τ h6 f v b1 k4 J
    hg_meas hg01 hg_anti hg_supp rfl rfl σ as hmom1 hmom2
 set c7:=(Icc 1 ⌊exp ((r:O)^(1/4:O)*η)⌋₊).filter (λn=>c0 n/\n.Coprime K)
 set S2:=∑n∈c7,(g (log n/η))^2/n.totient
 set S1:=∑n∈c7,g (log n/η)/n.totient
 set m0:=((K.totient:O)/K)*η*γ
 set m1:=((K.totient:O)/K)*η*α
 have υ:0<S2:=by linarith only[S]
 have a7:=ἄ k1 f0 h8 e8 l co rfl hg01 hg_anti hg_supp υ Y c8 b5
 dsimp only at a7
 set ci:=Ŀ (Ψ r) K R
 let f6:(Ψ r->ℕ)->O:=λd=>∏i,g (log (d i)/η)
 let k8:(Ψ r->ℕ)->O:=λd=>(Θ (∏i,d i):O)*(∏i,d i:ℕ)*
  ∑w∈ci.filter (λw=>∀i,d i∣w i),f6 w/(∏i,w i).totient
 have b9:16*U^2+8<=L/2:=by
  rw[b];linarith[ê (by linarith only[τ]) h6 2,Ŗ f (by norm_num:(50:O)<=10^6) (show 2+1<=100 by omega),show(8:O)<=s^2 by nlinarith only[f]]
 have θ:=Ἃ f0 l co rfl ν rfl G H k4 b9 hg01
 dsimp only at θ
 obtain⟨w,m4,m3⟩:=ἀ ξ (ą W B) (Ą B W) Q l
  (by omega) e8 g1 (lt_of_le_of_lt χ g1) t κ g0 h (λi j e=>eH.injective (nF e)) (λi=>(ce i).2.2)
  ci (λ_ hd=>ļ hd) k8 (exp (2*(4*U+10)+(r:O)*U)) (ā _).le θ.1 M k5
 set g7:ℕ:=∏p∈W.primeFactors,(p-(univ.image (λi=>(h i:Φ p))).card)
 let A:O:=((g7:O)/W)*S2^r
 have k3:exp (-4*s^40)<=(g7:O)/W:=by
  refine(ð ?_).trans (Ἓ k1 rfl E ξ t h ce)
  have m8:(r:O)*(4*U+10)<=5*s^21:=by
    linarith only[é v (by linarith only[h6,f]:4*U+10<=5*s) (by linarith only[τ]) (by positivity),show s^20*(5*s)=5*s^21 by ring]
  linarith only[k0,m8,Ŗ f (by norm_num:(10:O)<=10^6) (show 21+1<=40 by omega)]
 have β:exp (-4*s^40)<=A:=(mul_one _).symm.trans_le (é k3 (one_le_pow₀ S (n:=r)) þ ((ā _).le.trans k3))
 have b4:X^(-(1/20:O))<=A:=by
  rw[bN,<-pM];refine(ð ?_).trans β;rw[b]
  linarith only[Ŗ f (by norm_num:(80:O)<=10^6) (show 40+1<=100 by omega)]
 have ψ:200*(r:O)^2/δ+20/√(r:O)<=1/(8*U^4):=by
  have h1:200*(r:O)^2/δ<=400/s^5:=by
    rw[ô N (by positivity)]
    linarith only[b1,Û k0 (by positivity:0<=s^5),show s^40*s^5=s^45 by ring]
  have h2:20/√(r:O)<=40/s^10:=by
    have m5:(1/2:O)*s^10<=√(r:O):=
     (le_sqrt (by positivity) o.le).mpr (by linarith only[e5,show((1/2:O)*s^10)^2=(1/4:O)*s^20 by ring])
    rw[ô (sqrt_pos.mpr o) (by positivity)];linarith only[m5]
  have n6:=Þ (by norm_num:(0:O)<=40) (by positivity) (aH f (show 5<=10 by omega))
  have g5:440/s^5<=1/(8*U^4):=by
    rw[ô (by positivity) (by positivity)]
    linarith only[ê (by linarith only[τ]) h6 4,Ŗ f (by norm_num:(3520:O)<=10^6) (show 4+1<=5 by omega)]
  linarith only[h1,h2,n6,g5,show 400/s^5+40/s^5=440/s^5 by ring]
 refine⟨w,A,b4,λp hp=> ?_,λq hq=> ?_⟩
 ·obtain⟨e3,a0,e2,e4⟩:=m4 p hp
  have a6:|(∑d∈ci,∑e∈ci,if(∀i j:Ψ r,i≠j->(d i).Coprime (e j))then
       k8 d*k8 e/((∏i,(d i).lcm (e i):ℕ):O)else 0)-S2^r| <=(1/(8*U^4))*S2^r:=
    a7.1.trans (Û (by linarith only[ψ,(show 0<=180*(r:O)^2/δ by positivity),
     (show 0<=20/√(r:O) by positivity),(show 200*(r:O)^2/δ=20*(r:O)^2/δ+180*(r:O)^2/δ by ring)]) (î υ.le r))
  have c5:=ἑ ρ ζ bN b τ h6 f v φ z k9 rfl β (å λ_ _=>ï _) θ.2 a6 e4
  exact⟨e3,a0,λn=>(e2 n).trans c5.1,c5.2⟩
 ·rw[show(∑p∈P,∑m∈bM,w p ((q:ℤ)-(m:ℤ)*p))=∑p∈P,∑i:Ψ r,w p ((q:ℤ)-(h i:ℤ)*p) from
    á rfl λp _=>by rw[<-sum_coe_sort bM];exact(Equiv.sum_comp eH (λm:↥bM=>w p ((q:ℤ)-(m.1:ℤ)*p))).symm]
  have a5:|(∑i₀:Ψ r,∑d∈ci.filter (λd=>d i₀=1),∑e∈ci.filter (λe=>e i₀=1),if(∀i j:Ψ r,i≠j->(d i).Coprime (e j))then k8 d*k8 e/((∏i,(d i).lcm (e i)).totient:O)else 0)-
     (r:O)*(S2^(r-1)*S1^2)| <=(1/(8*U^4))*((r:O)*(S2^(r-1)*S1^2)):=by
    set T0:=S2^(r-1)*S1^2
    rw[show(r:O)*T0=∑_i₀:Ψ r,T0 by rw[fL,Ě,Ç,nsmul_eq_mul],<-ĕ]
    exact(ì _ _).trans ((ç λi₀ _=>(a7.2 i₀).trans (Û ψ (by positivity))).trans_eq (fR _ _ _).symm)
  exact Ἀ k1 k2 f1 a9 h0 n3 hC b8 ζ b
    τ h6 f f7 m7 D v z a8 ν h9
    ((Û (Ü ω b8.le) h9.le).trans hα2_ge) rfl rfl
    (lt_of_lt_of_le (by positivity) (é J as (by positivity) (by positivity)))
    (lt_of_lt_of_le (by positivity) (é J σ (by positivity) (by positivity)))
    Y υ a3 a2 rfl β a5
    ((Ú sdiff_subset λ_ _ _=>by positivity).trans (ō rfl a4))
    (å λm hm=>(ï _).trans (k5 m (Ë hm).1 (Ë hm).2 1))
    (g3▸b3) (m3 q hq)
end bJ
theorem dd:OMA.aJ.H4:=bJ.h4
end
end
theorem OMA.solution:OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1.H1:=OMA.aJ.main da db dc dd
