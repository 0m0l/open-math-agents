import OMAStatements.S_mo_410249
-- Problem: Kahler property and finite covering
-- Upstream: formal-conjectures statements/mo-410249.lean:0 (declaration OMA.S_mo_410249.main)
-- Credit: @magician-blue
-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Geometry/PrescribedPotential/AnalyticSupport.lean (Apache-2.0; the structure ComplexAtlas)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-301200.lean
-- Adapted from Evan Smith (@evnsnclr), Apache-2.0.
noncomputable section
open _root_ renaming Real->Z,Complex->S,Int->P,Nat->O,Fin->H,fderiv->w,OpenPartialHomeomorph->ac,Continuous->ai,TopologicalSpace->aj,continuous_const->ak,ChartedSpace->al,ContDiffAt->ao,contDiff_const->az,IsManifold->aC,congrArg->aE,MeasurableSet->aF,ContDiff->aG,MeasurableSpace->aI,mem_chart_source->aL,DifferentiableAt->aT,smul_eq_mul->aW,UnitAddCircle->a5,chart_mem_atlas->a7,HasFDerivAt->a8,CompactSpace->bc,ContDiffOn->be,ContinuousAt->bk,chartAt->bq,atlas->bw,contDiff_apply->bE,IsOpen->bF,contDiffAt_const->bI,continuous_subtype_val->bJ,BorelSpace->bN,HasDerivAt->bY,norm_nonneg->b5,HasCompactSupport->cj,mul_le_mul_of_nonneg_left->cA,add_zero->cO,continuous_snd->cV,continuous_id->cZ,UnitAddTorus->c9,continuousAt_const->db,sq_nonneg->de,round->du,Measurable->dx,contDiff_id->dy,two_ne_zero->dA,funext->dB,T2Space->dH,tsupport->dJ,NormedAddCommGroup->dK,deriv->dU,Differentiable->d8,ConnectedSpace->d9,rfl->d',contMDiff_const->ec,add_sub_cancel_left->eg,hasDerivAt_id->eo,contDiffOn_const->es,contDiff_iff_contDiffAt->eH,ContinuousOn->eN,continuous_fst->fe,sub_eq_zero->fo,map_smul->fx,mem_of_mem_nhds->fy,ContMDiff->fA,abs_nonneg->fB,sub_zero->fJ,notMem_tsupport_iff_eventuallyEq->fK,sub_self->fL,congrFun->fN,image_eq_zero_of_notMem_tsupport->fO,one_mul->fW,contMDiffOn_of_mem_maximalAtlas->fY,mul_nonneg->fZ,ContMDiffOn->f5,continuous_apply->ga,hasFDerivAt_const->gi,mul_ne_zero->gj,isOpen_lt->go,one_smul->gp,NormedSpace->gJ,mem_chart_target->gK,continuous_finsetSum->gL,isCompact_univ->gV,mul_le_mul_of_nonneg_right->gW,mem_ball_iff_norm->gX,zero_smul->g7,Submodule->g8,Set->ib,map_add->ie,injective_iff_map_eq_zero->ii,sq_eq_sq_iff_eq_or_eq_neg->ij,contDiff_infty_iff_deriv->it,abs_lt->iu,SecondCountableTopology->iM,MeasurableEmbedding->iT,mul_eq_zero->i_,contDiff_norm_sq->jf,not_le->jn,neg_neg->jr,abs_mul->js,BoundedContinuousFunction->jA,fderiv_of_notMem_tsupport->jC,isOpen_univ->jJ,mul_one->jK,PreconnectedSpace->jL,abs_sub_round->jP,Fintype->j',IsCompact->kf,le_abs_self->kw,dist_eq_norm->kx,tendsto_const_nhds->ky,div_self->kS,pow_eq_zero_iff->kT,continuous_iff_continuousAt->lh,mul_div_cancel₀->li,differentiable_id->lj,hasFDerivAt_apply->lk,neg_zero->lF,hasFDerivAt_id->lI,mem_nhdsWithin_of_mem_nhds->lJ,le_trans->lK,real_inner_self_eq_norm_sq->lL,right_ne_zero_of_mul->lN,contDiff_pi->lO,mul_assoc->l5,mul_pow->l8,add_assoc->l9,contMDiffOn_symm_of_mem_maximalAtlas->mb,interior_subset->mH,continuous_norm->mJ,div_mul_eq_mul_div->mO,continuousOn_const->mP,mem_closedBall_zero_iff->nw,integral_complex_ofReal->nA,fderiv_comp->nB,tendsto_iff_norm_sub_tendsto_zero->nL,zero_add->od,mul_comm->og,FiniteDimensional->oh,continuousOn_finsetSum->oi,mul_inv_cancel₀->oj,mul_le_mul->oZ,isOpen_Ioo->o0,hasDerivAt_const->o3,map_neg->pB,abs_of_nonneg->pE,one_pos->pF,zero_le_one->pG,contDiffOn_clm_apply->pH,subset_tsupport->pZ,hasFDerivAt_pi'->p6,measurable_pi_apply->qk,ENNReal->qm,min_le_right->qn,neg_one_smul->qo,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable->qS,sub_eq_add_neg->qV,abs_of_pos->qX,one_add_one_eq_two->qY,contMDiffOn_iff_contDiffOn->qZ,contMDiffAt_iff_contDiffAt->q5,nonneg_of_mul_nonneg_right->q6,nhdsWithin_le_nhds->q8,mem_interior_iff_mem_nhds->rP,tsupport_mul_subset_right->rQ,map_sub->sc,integral_withDensity_eq_integral_toReal_smul₀->sd,IsLocallyConstant->sj,isClosed_tsupport->sk,ContMDiffAt->sn,contMDiffOn_const->sv,round_eq_zero_iff->sx,abs_le->sy,inferInstance->sA,finsum_eq_sum_of_fintype->sB,tsupport_mul_subset_left->sE,pi_norm_le_iff_of_nonneg->sH,measurableSet_closedBall->sI,isManifold_of_contDiffOn->sJ,contDiffAt_id->sK,mem_sphere_zero_iff_norm->sL,map_zero->tX,smul_smul->tZ,contDiffGroupoid->t6,DifferentiableOn->t7,le_of_lt->uc,two_mul->uA,closure_minimal->u5,isOpen_interior->u6,norm_le_pi_norm->u9,chart_source_mem_nhds->vc,tendsto_one_div_add_atTop_nhds_zero_nat->vZ,absurd->v2,norm_mul->v4,ball_prod_same->v5,convex_ball->v6,isClosed_eq->v7,pow_ne_zero->v8,add_comm->v_,norm_pow->wa,neg_ne_zero->wf,one_ne_zero->wh,smul_zero->wO,map_sum->wR,fderiv_id->wS,continuousOn_iff_continuous_restrict->xb,tendsto_nhds_unique->xc,self_mem_nhdsWithin->xd,differentiableAt_id->xj,CompleteSpace->xM,le_div_iff₀->xQ,fderiv_const_apply->yd,measurableSet_ball->ye,subset_rfl->yg,pow_le_pow_left₀->yh,sub_nonneg->yj,pow_lt_pow_left₀->yl,if_neg->ym,if_pos->yn,contDiff_snd->zn,ContDiffBump->zo,contDiff_fst->zp,inv_mul_cancel₀->zt,squeeze_zero->zv,IsClosed->zx,IsOpenQuotientMap->zy,norm_pos_iff->zz,mem_ball_zero_iff->zA,add_apply->AK,sq_abs->AL,mul_le_mul_right->AO,fderiv_add_const->AR,fderiv_sub_const->AS,norm_ne_zero_iff->AT,min_le_left->Bu,le_antisymm->Bv,zero_ne_one->By,starRingEnd->BC,map_ne_zero->BD,normal_exists_closure_subset->BH,tsupport_fderiv_apply_subset->BI,hasDerivAt_iff_tendsto_slope->BN,contDiffAt_norm->BO,mem_groupoid_of_pregroupoid->CT,mul_add->CU,neg_mul->CY,pow_two->C0,Disjoint->C3,interior->C5,disjointed->C7,subset_closure->C8,fderiv_fun_add->C9,mul_nonneg_iff_of_pos_left->Da,lt_of_le_of_ne->Db,zero_pow->Dd,sub_neg_eq_add->De,add_sub_cancel->Df,eq_neg_of_add_eq_zero_left->Dg,sub_add_cancel->Dj,isClosed_univ->Eh,contDiffAt_pi->Ej,norm_smul->EU,isOpen_iInter_of_finite->EZ,mul_div_cancel_right₀->E5,norm_zero->E6,measurable_subtype_coe->E7,add_mul->E8,le_rfl->E_,abs_sub_comm->Fa,le_max_right->Fb,le_add_of_nonneg_right->Fc,exists_compact_between->Fd,tsupport_fderiv_subset->Fe,abs_real_inner_le_norm->Ff,norm_eq_zero->Fg,two_pos->Fk,le_add_of_nonneg_left->Ga,contMDiff_of_tsupport->Gb,le_max_left->Gn,neg_eq_zero->Gp,norm_add_le->Gr,norm_sub_le->Gt,sub_ne_zero->Gu,Quotient->Gv,differentiable_const->Gw,deriv_comp_add_const->Gx,differentiable_apply->Gy,add_sub_cancel_right->Gz,contDiffPregroupoid->G2,disjoint_disjointed->G3,contMDiff_finsetSum->G4,dist_triangle_right->G5,isOpen_iff_mem_nhds->G8,left_ne_zero_of_mul->G9,differentiableAt_pi->G',mul_left_cancel₀->Hf,sub_add_eq_sub_sub->Hi,isPreconnected_Ioo->Hj,isClosed_singleton->Hk,add_nonneg->Hq,abs_add_le->Hs,div_eq_iff->Hy,interior_mem_nhds->HU,disjointed_subset->HW,iUnion_disjointed->HZ,contMDiffAt_const->H0,measurableSet_Icc->H2,mul_pos->H3,div_le_div_iff₀->H4,div_mul_cancel₀->H5,round_add_intCast->H6,IsLocalHomeomorph->Ia,dif_pos->Ib,measurableSet_Ioc->Ig,exists_and_right->Im,isClosed_closure->In,dist_zero_right->IJ,hasFDerivAt_fst->IK,hasFDerivAt_snd->IL,nhdsWithin_univ->IM,exists_eq_right->IN,continuousAt_id->IS,slope_def_field->IT,zero_sub->IU,lt_of_le_of_lt->IW,neg_neg_of_pos->IX,le_top->IY,contDiffOn_fst->IZ,contDiffOn_snd->I0,fderiv_fun_neg->I5,fderiv_fun_mul->I7,div_eq_inv_mul->I8,norm_inv->I9,eq_or_ne->I_,hasDerivAt_pow->Jd,hasFDerivAt_pi->Ji,norm_neg->Jj,not_lt->Jk,lt_of_lt_of_le->Jl,div_le_iff₀->Jo,mul_left_comm->Jq,expNegInvGlue->Jr,lt_trichotomy->Jx,mul_le_one₀->Jy,isOpen_ne_fun->Jz,AddCommGroup->JC,max_eq_right->JD,WithTop->JE,AEMeasurable->JH,div_pow->JJ,mul_neg->JK,inv_pow->JM,trivial->JN,zsmul_eq_mul->JR,fourier->JS,le_sup_right->JT,isClopen_iff->JV,map_pow->JX,inv_div->JY,max_eq_left->J0,map_eq_zero->J5,self_eq_neg->J6,sq_eq_sq₀->J7,sub_le_self->J8,inv_ne_zero->J9,isClosed_le->J_,lt_min->Ka,one_le_two->Kd,smul_apply->Ke,abs_sub_le->Ki,neg_sq->Kj,smul_assoc->Kk,neg_nonneg->Kl
open Complex renaming I->t,imCLM->au,reCLM->av,abs_im_le_norm->bn,exp->bK,abs_re_le_norm->bQ,ofRealCLM->dv,continuous_re->dI,ext->e9,normSq_apply->fj,slitPlane->fC,normSq_eq_norm_sq->f_,continuous_ofReal->ia,add_re->is,re->iI,log->iZ,add_im->jd,cpow_nat_inv_pow->jM,ofReal_re->k8,mul_re->ln,one_mem_slitPlane->lX,reCLM_apply->l6,imCLM_apply->l7,I_mul_I->mz,im->mD,abs_arg_lt_pi_div_two_iff->mR,re_add_im->nK,mul_im->nO,ofReal_im->nP,im_ofReal_mul->ov,norm_exp_ofReal_mul_I->o5,exp_add->pI,neg_re->qr,isOpen_slitPlane->rS,I_sq->t9,I_re->t_,I_im->ua,contDiffAt_log->ud,smul_re->uk,smul_im->ul,volume_preserving_equiv_real_prod->um,re_ofReal_mul->uG,exp_ne_zero->wi,intCast_re->xg,intCast_im->xh,norm_le_abs_re_add_abs_im->xS,norm_mul_exp_arg_mul_I->zC,exp_ofReal_mul_I_re->Bz,exp_ofReal_mul_I_im->BA,sub_re->BE,sub_im->BF,measurable_ofReal->CR,slitPlane_ne_zero->C1,ofReal_ne_zero->Ek,continuous_exp->El,measurable_re->EW,measurable_im->EX,continuous_im->E0,mem_reProdIm->Fh,exp_pi_mul_I->Fl,exp_nat_mul->Gf,ofReal_one->GA,real_smul->G7,norm_real->G_,exp_zero->Hv,one_cpow->Hw,sq_norm->H1,conjCLE->H7,zero_re->H8,exp_log->Ic,arg_inv->Ie,neg_im->Ir,ofReal->IA,log_im->IB
open Pi renaming single->ah,add_apply->cP,smul_apply->di,sub_apply->iC,mul_apply->jm,basis_apply->xR,single_apply->JG,single_smul->J3
open Filter.Eventually renaming of_forall->aw,and->I6
open ContinuousLinearMap renaming comp_apply->aD,add_apply->aP,smul_apply->aZ,proj->bP,neg_apply->da,id->fz,apply->gv,sum_apply->gR,sub_apply->gT,apply_apply->iY,pi->lo,smulRight_apply->rz,inverse_equiv->si,comp_id->u7,fst->wQ,lsmul->Ho,hasFDerivAt->Ii,ext->Ij,lsmul_apply->Iq,le_opENorm->Is,continuous_det->Iu,zero_apply->Iv,compL_apply->Ix,flip_apply->Iy,coe_restrictScalars'->Iz,sub_comp->IC
open MeasureTheory renaming integral_const_mul->aH,IsFiniteMeasure->aK,integral_congr_ae->bA,Integrable->bH,Measure->b9,integral_add->ct,setIntegral_eq_integral_of_forall_compl_eq_zero->eZ,integral_finsetSum->gc,integral_sub->ik,lintegral_abs_det_fderiv_eq_addHaar_image->iq,integral_nonneg->ir,setLIntegral_congr_fun->jv,MemLp->kg,measure_mono_null->kh,measure_eq_zero_iff_ae_notMem->lg,integral_map->ll,integral_neg->mQ,isFiniteMeasure_withDensity_ofReal->oE,integral_zero->qU,lintegral_indicator->su,setLIntegral_mono'->t8,withDensity_apply->u4,integral_mono->u_,ext_of_forall_integral_eq_of_IsFiniteMeasure->v3,integral_mono_of_nonneg->v9,integrable_const->we,convolution_def->xO,integrable_finsetSum->zs,lintegral_mono->zu,integral_const->zw,lintegral_const_mul->AP,ofReal_integral_eq_lintegral_ofReal->Bw,setLIntegral_const->BJ,enorm_integral_le_lintegral_enorm->CW,norm_integral_le_of_norm_le_const->CZ,MeasurePreserving->Di,ae_restrict_iff'->Ef,norm_integral_le_integral_norm->Eg,integral_eq_zero_iff_of_nonneg->Ei,measure_ne_top->Gg,ae_all_iff->Gh,measure_union->Hg,lintegral_lintegral_swap->Hr,isFiniteMeasure_restrict->Ht,ae_of_ae_map->Ih,integral_integral_swap->Ip,lintegral_const_mul_le->It,setIntegral_congr_fun->IP,integral_smul_measure->IR,AEStronglyMeasurable->I3,lintegral_const_mul'->Je,measure_ball_lt_top->Jp,lintegral_add_left->JP,measure_union_null->JZ,integral_prod_mul->J2,ae_of_all->Kf
open OpenPartialHomeomorph renaming trans_source->aU,ofContinuousOpen->Hx,prod_source->HA,trans_target->HB,prod_target->HC
open Metric renaming ball->aV,isOpen_ball->bL,mem_ball_self->b0,closedBall->dw,ball_mem_nhds->eM,mem_nhds_iff->gU,mem_ball->g9,ball_subset_ball->iJ,mem_closedBall->k6,mem_closedBall_self->qR,ball_subset_closedBall->AN,nhds_basis_closedBall->Bx,isClosed_closedBall->CV
open Set renaming mem_preimage->a_,inter_subset_left->bt,inter_subset_right->ck,mem_univ->c7,indicator_of_mem->gk,univ->jB,inter_eq_self_of_subset_right->ld,mem_inter_iff->lW,mem_image_of_mem->mN,mem_iUnion₂->oe,preimage_univ->vd,inter_eq_left->ve,mem_iUnion->w_,mem_iInter->xe,Ioo->yc,indicator_of_notMem->AM,InjOn->C6,inter_eq_self_of_subset_left->Fi,projIcc_of_mem->Gi,MapsTo->Gk,inter_univ->Gm,disjoint_left->Hl,range_comp'->IV,inter_comm->JI
open Finset renaming sum_congr->ba,sum_neg_distrib->fs,sum_add_distrib->ft,sum_eq_zero->fX,sum_sub_distrib->f9,mul_sum->gn,sum_eq_single->lx,univ->pC,mem_univ->pK,sum_comm->uC,sum_mul->vY,sum_induction->v0,mul_prod_erase->Fj,single_le_sum->F_,sum_nonneg->Hp,sum_apply->HV,smul_sum->Io
open HasCompactSupport renaming of_compactSpace->bi,of_support_subset_isCompact->I4
open Function renaming comp_apply->bj,Surjective->ed,surjInv->fw,Injective->ig,surjInv_eq->jQ,Bijective->ql,support_subset_iff'->Ai,comp_def->Gj,ne_iff->Hn
open ContDiffAt renaming comp->bx,congr_of_eventuallyEq->jt
open ENNReal renaming ofReal->b7,ofReal_lt_top->ou,toReal_ofReal->uF,ofReal_le_ofReal->CX,toReal_pos->Go,coe_ne_top->Gq,ofReal_mul->JO
open MeasureTheory.MeasureSpace renaming volume->b8
open MeasureTheory.Measure renaming restrict_apply->b_,map_apply->ep,volume_eq_prod->iW,prod_prod->nN,restrict_restrict->qW,restrict_univ->uE,prod_restrict->uH,restrict_map_of_aemeasurable->wb,map_apply_of_aemeasurable->xN,add_apply->yo,restrict_biUnion_congr->zD,restrict_apply₀'->BG,restrict_restrict'->BK,restrict_mono->EV,map_map->If,real->Jh,ext->JA
open IsManifold renaming subset_maximalAtlas->c_
open UnitAddTorus renaming mFourier->dk,span_mFourier_closure_eq_top->E9,mFourier_zero->Hu
open Real.smoothTransition renaming one_of_one_le->dp,contDiff->dt,zero_of_nonpos->dW,le_one->je,nonneg->jw,pos_denom->Js,monotone->Jt
open HasFDerivAt renaming comp->dr,comp_hasDerivAt->ku,fun_sum->uD
open Fin renaming sum_univ_two->dT,sum_univ_four->ly,forall_fin_two->rR,succAbove->J4
open ProperSpace renaming isCompact_closedBall->et
open Real renaming pi->eK,smoothTransition->fb,norm_eq_abs->km,sin->kn,dist_eq->kQ,cos->k7,pi_pos->nR,sin_sq_add_cos_sq->ow,arccos->sM,sq_sqrt->u8,norm_of_nonneg->xP,continuous_cos->xT,continuous_sin->xU,mul_self_sqrt->H_,abs_le_sqrt->IQ,toNNReal->JQ
open Prod renaming ext->eP,fst->lU,snd->ry
open Subtype renaming ext->e_,range_coe->yb,val->E'
open ContinuousAt renaming comp->fa,cpow->v1
open LinearMap renaming BilinForm->fv,smul_apply->gt,add_apply->gQ,sum_apply->jN,sub_apply->lG,toContinuousLinearMap->nJ,zero_apply->oD,mk₂->oY,toMatrix->pW,det_toMatrix->sz,det_comp->wj,toMatrix_apply->BL,mkContinuous->C4,range->G6
open MulZeroClass renaming mul_zero->fI,zero_mul->iS
open Filter.EventuallyEq renaming fderiv_eq->fP
open ContMDiffAt renaming comp->gq
open Or renaming inr->gx,inl->gy
open IsLocallyConstant renaming iff_eventually_eq->ip
open Submodule renaming mem_sup_left->iN,topologicalClosure_minimal->va,smul_mem->Fo,span_le->F8,mem_top->F9,span->Hh
open SmoothPartitionOfUnity renaming exists_isSubordinate->i'
open Filter renaming Tendsto->ja,atTop->so,inter_mem->tN,eventually_of_mem->C_,univ_mem->Gl
open Topology.IsInducing renaming subtypeVal->jg
open IsAlgClosed renaming exists_pow_nat_eq->j6
open ContinuousMap renaming norm_le->ke,one_apply->Aj,coe_smul->AJ,coe_mk->BM,const->CS,evalCLM->Kb,add_apply->Kh
open LinearEquiv renaming ofInjectiveEndo->kv
open HasDerivAt renaming comp_hasFDerivAt->kz,comp->oO
open Fintype renaming sum_prod_type->kR,sum_sum_type->o4,equivFin->zr
open UnitAddCircle renaming measurePreserving_mk->lM,measure_univ->yk
open ContinuousLinearEquiv renaming coe_coe->l_,isOpen->tY,refl->uB,finTwoArrow->Hz,coe_comp_coe_symm->HD
open MulAction renaming orbitRel->mc
open LinearMap.BilinForm renaming toMatrix->mE,nondegenerate_iff_det_ne_zero->Ik,toMatrix_comp->Il
open MeasurableSet renaming iUnion->nI,disjointed->zq,univ->Dk,univ_pi->Kg
open AddSubgroup renaming mem_zmultiples_iff->nM
open Int renaming abs_lt_one_iff->nQ,units_eq_one_or->H9,one_le_abs->JU,cast_zero->J'
open RingHom renaming id_apply->oF,id->JW
open TopologicalSpace renaming countable_cover_nhdsWithin->p5,MetrizableSpace->Ju,metrizableSpace_of_t3_secondCountable->Jv,metrizableSpaceMetric->Jw,countable_cover_nhds->JB
open DifferentiableAt renaming differentiableWithinAt->q7,comp->zB
open Equiv renaming ofBijective->sw
open MeasureTheory.MemLp renaming toLp_sub->wc,toLp_congr->AQ,toLp_const_smul->Gc,toLp_add->Jf
open WithTop renaming coe_le_coe->xa
open AddCircle renaming coe_sub->xk,equivIoc->Fm
open Matrix renaming det_succ_row_zero->DS,submatrix_apply->EY,cons_val_zero->Gd,det_fin_three->Ge,cons_val_one->Gs,cons_val->Iw
namespace ab
section LinAlg
variable{X Y:Type*}[JC X][Module Z X][JC Y][Module Z Y]
def qL(q:X→ₗ[Z]X→ₗ[Z]Z)(r:Y→ₗ[Z]Y→ₗ[Z]Z)(e f:X)(g h:Y)(x:X)(y:Y):Z:=q x e*r y g+q x f*r y h
def j0(q:X→ₗ[Z]X→ₗ[Z]Z)(r:Y→ₗ[Z]Y→ₗ[Z]Z)(e f:X)(g h:Y)(K l m:Z)(u v:X×Y):Z:=K*q u.1 v.1+l*r u.2 v.2+m*(qL q r e f g h u.1 v.2-qL q r e f g h v.1 u.2)
def jy(q:X→ₗ[Z]X→ₗ[Z]Z)(r:Y→ₗ[Z]Y→ₗ[Z]Z)(u v s f:X×Y):Z:=q u.1 v.1*r s.2 f.2-q u.1 s.1*r v.2 f.2+q u.1 f.1*r v.2 s.2+q v.1 s.1*r u.2 f.2-q v.1 f.1*r u.2 s.2+q s.1 f.1*r u.2 v.2
variable{q:X→ₗ[Z]X→ₗ[Z]Z}{r:Y→ₗ[Z]Y→ₗ[Z]Z}{a c e₁ e₂:X}{b d f e:Y}{K h g:Z}{J:X×Y→ₗ[Z]X×Y}
lemma xK(v:∀s y,q s y=-q y s)(A:∀k,(∀l,j0 q r a c b d K h g k l=0)->k=0)(B:∀k l m n,jy q r (J k) l m n+jy q r k (J l) m n+jy q r k l (J m) n+jy q r k l m (J n)=0)(D:q a c=1)(z:q e₁ e₂=1)(E:q a e₁=0)(F:q a e₂=0)(G:q c e₁=0)(I:q c e₂=0)(s:X):(J (s,0)).2=0:=by
 have L:∀u:Y,(∀n,r u n=0)->u=0:=by intro u M;have:=A (0,u) (λl=>by simp[j0,qL,M]);simpa using aE ry this
 have x:∀k l m:X,q l m•(J (k,0)).2+q m k•(J (l,0)).2+q k l•(J (m,0)).2=0:=by intro k l m;apply L;intro n;have p:=B (k,0) (l,0) (m,0) (0,n);simp only[jy,tX,oD,fI,iS,cO,fJ,od,IU]at p;simp only[ie,fx,gQ,gt,aW];rw[v m k];linarith
 have N:(J (a,0)).2=0:=by have p:=x a e₁ e₂;rwa[z,v e₂ a,F,E,lF,g7,g7,gp,cO,cO]at p
 have Q:(J (c,0)).2=0:=by have p:=x c e₁ e₂;rwa[z,v e₂ c,I,G,lF,g7,g7,gp,cO,cO]at p
 have p:=x s a c;rwa[D,N,Q,wO,wO,gp,cO,cO]at p
lemma xy(v:∀s y,r s y=-r y s)(A:∀k,(∀l,j0 q r a c b d K h g k l=0)->k=0)(B:∀k l m n,jy q r (J k) l m n+jy q r k (J l) m n+jy q r k l (J m) n+jy q r k l m (J n)=0)(D:r b d=1)(z:r f e=1)(E:r b f=0)(F:r b e=0)(G:r d f=0)(I:r d e=0)(s:Y):(J (0,s)).1=0:=by
 have L:∀u:X,(∀n,q u n=0)->u=0:=by intro u M;have:=A (u,0) (λl=>by simp[j0,qL,M]);simpa using aE lU this
 have x:∀k l m:Y,r l m•(J (0,k)).1+r m k•(J (0,l)).1+r k l•(J (0,m)).1=0:=by intro k l m;apply L;intro n;have p:=B (0,k) (0,l) (0,m) (n,0);simp only[jy,tX,oD,fI,iS,cO,fJ,od,IU]at p;simp only[ie,fx,gQ,gt,aW];rw[v m k];linarith
 have N:(J (0,b)).1=0:=by have p:=x b f e;rwa[z,v e b,F,E,lF,g7,g7,gp,cO,cO]at p
 have Q:(J (0,d)).1=0:=by have p:=x d f e;rwa[z,v e d,I,G,lF,g7,g7,gp,cO,cO]at p
 have p:=x s b d;rwa[D,N,Q,wO,wO,gp,cO,cO]at p
lemma Em(v:∀k p,q k p=-q p k)(G:∀l I,r l I=-r I l)(T:K≠0)(U:g≠0)(L:∀s,J (J s)=-s)(M:∀s A,j0 q r a c b d K h g (J s) (J A)=j0 q r a c b d K h g s A)(V:∀s,(∀A,j0 q r a c b d K h g s A=0)->s=0)(D:q a c=1)(W:r b d=1)(aa:∀k,(J (k,0)).2=0)(ad:∀l,(J (0,l)).1=0):(∀k,q k a=0->q k c=0->q (J (k,0)).1 a=0/\q (J (k,0)).1 c=0)/\∃ae ap:Z,J (a,0)=ae•((a,0):X×Y)+ap•((c,0):X×Y):=by
 have E:∀k,q k k=0:=λk=>by linarith[v k k]
 have aq:∀l,r l l=0:=λl=>by linarith[G l l]
 have B:∀k,J (k,0)=((J (k,0)).1,0):=λk=>eP d'<|aa k;have N:∀l,J (0,l)=(0,(J (0,l)).2):=λl=>eP (ad l) d';have ar:∀k l,qL q r a c b d (J (k,0)).1 (J (0,l)).2=qL q r a c b d k l:=by intro k l;have m:=M (k,0) (0,l);rw[B k,N l]at m;simp only[j0,qL,tX,oD,fI,iS,cO,od,fJ]at m;exact Hf U m
 have as:∀k p,q (J (k,0)).1 (J (p,0)).1=q k p:=by intro k p;have m:=M (k,0) (p,0);rw[B k,B p]at m;simp only[j0,qL,tX,oD,fI,iS,cO,fJ]at m;exact Hf T m
 have ax:∀l,(J (0,(J (0,l)).2)).2=-l:=by intro l;have m:=L (0,l);rw[N l]at m;simpa using aE ry m
 have ay:∀k,(J ((J (k,0)).1,0)).1=-k:=by intro k;have m:=L (k,0);rw[B k]at m;simpa using aE lU m
 have Q:∀k,q k a=0->q k c=0->q (J (k,0)).1 a=0/\q (J (k,0)).1 c=0:=by
  intro k x y;have u:∀l,qL q r a c b d (J (k,0)).1 l=0:=by
   intro l;have m:=ar k<|-(J (0,l)).2;have F:(J (0,-(J (0,l)).2)).2=l:=by
    have:((0,-(J (0,l)).2):X×Y)=-(0,(J (0,l)).2):=by simp
    rw[this,pB,Prod.snd_neg,ax,jr]
   rw[F]at m;rw[m];simp[qL,x,y]
  have aM:=u d;have aQ:=u b;simp only[qL,aq,G d b,W]at aM aQ;constructor<;>linarith
 refine⟨Q,?_⟩;set n:X:=(J (a,0)).1 with aS;set z:X:=n-(q n c)•a+(q n a)•c with u;have aY:q z a=0:=by simp only[u,ie,sc,fx,gQ,lG,gt,aW,E,v c a,D];ring
 have a0:q z c=0:=by simp only[u,ie,sc,fx,gQ,lG,gt,aW,E,D];ring
 have a1:∀k,q k a=0->q k c=0->q n k=0:=by
  intro k x y;have m:=as a<|-(J (k,0)).1;have F:(J (-(J (k,0)).1,0)).1=k:=by
   have:((-(J (k,0)).1,0):X×Y)=-((J (k,0)).1,0):=by simp
   rw[this,pB,Prod.fst_neg,ay,jr]
  rw[F]at m;rw[aS,m,pB,v a,(Q k x y).1];simp
 have a2:∀k,q k a=0->q k c=0->q z k=0:=by intro k x y;simp only[u,ie,sc,fx,gQ,lG,gt,aW,a1 k x y,v a k,v c k,x,y];ring
 have a3:∀k,q z k=0:=by intro k;have m:=a2 (k-(q k c)•a+(q k a)•c) (by simp only[ie,sc,fx,gQ,lG,gt,aW,E,v c a,D];ring) (by simp only[ie,sc,fx,gQ,lG,gt,aW,E,D];ring);simpa[aY,a0]using m
 have a4:z=0:=by have:=V (z,0) (λA=>by simp[j0,qL,a3]);simpa using aE lU this
 refine⟨q n c,-q n a,?_⟩;rw[B a];refine eP ?_ (by simp);have a':n=q n c•a-q n a•c:=by
  have bb:n-(q n c)•a+(q n a)•c=0:=u▸a4;have R:n=(n-(q n c)•a+(q n a)•c)+(q n c•a-q n a•c):=by abel
  rw[bb,od]at R;exact R
 simpa[qV]using a'
end LinAlg
section TwoSheets
open MeasureTheory Set
variable{M T:Type*}[aI M][aI T]{ν:b9 M}{h:b9 T}{Φ:M->T}
def lB(Φ:M->T)(U:ib M)(f:M->S):T->S:=Function.extend (λx:U=>Φ x) (λx:U=>f x) 0
lemma qh{U:ib M}(d:iT λx:U=>Φ x)(f:M->S){x:M}(e:x∈U):lB Φ U f (Φ x)=f x:=d.injective.extend_apply (λx:U=>f x) 0 ⟨x,e⟩
lemma uX{U:ib M}(c:iT λx:U=>Φ x){f:M->S}(e:dx f):dx<|lB Φ U f:=c.measurable_extend (e.comp E7) measurable_const
lemma nq(d:dx Φ){U:ib M}(m:aF U)(f:∀A,aF A->ν (U∩Φ⁻¹' A)=h (Φ '' U∩A)){A:ib T}(g:aF A)(k:A⊆Φ '' U):h.restrict A=(ν.restrict<|U∩Φ⁻¹' A).map Φ:=by
 ext B c;rw[ep d c,b_ c,b_<|d c];have l:Φ⁻¹' B∩(U∩Φ⁻¹' A)=U∩Φ⁻¹' (B∩A):=by ext;simp;tauto
 rw[l,f _<|c.inter g,ld<|ck.trans k]
lemma jz(e:dx Φ){a:ib M}(f:aF a)(l:iT λc:a=>Φ c)(m:∀b,aF b->ν (a∩Φ⁻¹' b)=h (Φ '' a∩b)){b:ib T}(g:aF b)(n:b⊆Φ '' a){d:M->S}(r:dx d)(u:bH d ν):IntegrableOn (lB Φ a d) b h/\∫v in b,lB Φ a d v∂h=∫c in a∩Φ⁻¹' b,d c∂ν:=by
 have x:aF<|a∩Φ⁻¹' b:=f.inter<|e g;have p:∀ᵐc∂ν.restrict (a∩Φ⁻¹' b),lB Φ a d (Φ c)=d c:=by filter_upwards[ae_restrict_mem x]with c k using qh l d k.1
 have q:=uX l r;constructor;.rw[IntegrableOn,nq e f m g n,integrable_map_measure q.aestronglyMeasurable e.aemeasurable];exact(u.integrableOn (s:=a∩Φ⁻¹' b)).congr<|p.mono λc k=>k.symm
 rw[nq e f m g n,ll e.aemeasurable q.aestronglyMeasurable];exact bA p
variable[aK ν][aK h]
lemma k_(f:dx Φ)(E:ν.map Φ=(2:qm)•h){a b:ib M}(q:aF a)(m:aF b)(F:C3 a b)(r:iT λn:a=>Φ n)(s:iT λn:b=>Φ n)(u:∀d,aF d->ν (a∩Φ⁻¹' d)=h (Φ '' a∩d))(v:∀d,aF d->ν (b∩Φ⁻¹' d)=h (Φ '' b∩d)){g:M->S}(p:dx g)(l:bH g ν)(G:∀d,aF d->∫n in Φ⁻¹' d,g n∂ν=0):∀ᵐk∂h.restrict (Φ '' a∩Φ '' b),lB Φ a g k+lB Φ b g k=0:=by
 have I:aF<|Φ '' a:=by have:=r.measurableSet_range;rwa[IV Φ,yb]at this
 have J:aF<|Φ '' b:=by have:=s.measurableSet_range;rwa[IV Φ,yb]at this
 have x:=I.inter J;have K:=(jz f q r u x bt p l).1;have L:=(jz f m s v x ck p l).1;refine(K.add L).ae_eq_zero_of_forall_setIntegral_eq_zero λd z _=>?_;rw[qW z];set c:=d∩(Φ '' a∩Φ '' b)with Y;have e:aF c:=z.inter x;have A:c⊆Φ '' a:=λk y=>y.2.1;have B:c⊆Φ '' b:=λk y=>y.2.2;obtain⟨N,Q⟩:=jz f q r u e A p l;obtain⟨R,U⟩:=jz f m s v e B p l;have D:C3 (a∩Φ⁻¹' c)<|b∩Φ⁻¹' c:=F.mono bt bt;have V:(a∩Φ⁻¹' c)∪(b∩Φ⁻¹' c)⊆Φ⁻¹' c:=union_subset ck ck;have W:ν (Φ⁻¹' c)<=ν ((a∩Φ⁻¹' c)∪(b∩Φ⁻¹' c)):=by rw[Hg D<|m.inter<|f e,u _ e,v _ e,ld A,ld B,<-ep f e,E];simp[uA]
 have X:=ae_eq_of_subset_of_measure_ge V W ((q.inter<|f e).union<|m.inter<|f e).nullMeasurableSet<|Gg _ _;change∫k in c,(lB Φ a g k+lB Φ b g k)∂h=0;rw[ct N R,Q,U,<-setIntegral_union D (m.inter<|f e) l.integrableOn l.integrableOn,setIntegral_congr_set X,G c e]
lemma m6(f:dx Φ)(q:ν.map Φ=(2:qm)•h){e:O->ib M}(m:∀a,aF<|e a)(Y:Pairwise λa b=>C3 (e a)<|e b)(G:ν (⋃a,e a)ᶜ=0)(g:∀a,iT λc:e a=>Φ c)(n:∀a d,aF d->ν (e a∩Φ⁻¹' d)=h (Φ '' e a∩d)){k l:M->S}(I:dx k)(J:dx l)(aa:bH k ν)(ad:bH l ν)(ae:bH (λc=>k c*l c) ν)(ap:∀d,aF d->∫c in Φ⁻¹' d,k c∂ν=0)(aq:∀d,aF d->∫c in Φ⁻¹' d,l c∂ν=0)(ar:∀d,aF d->∫c in Φ⁻¹' d,k c*l c∂ν=0):∀ᵐc∂ν,k c*l c=0:=by
 have r:∀a,aF<|Φ '' e a:=λa=>by have:=(g a).measurableSet_range;rwa[IV Φ,yb]at this
 have as:∀a,ν (e a∩Φ⁻¹' (Φ '' e a\⋃b≠a,Φ '' e b))=0:=by
  intro a;set d:=Φ '' e a\⋃b≠a,Φ '' e b with bf;have K:aF d:=(r a).diff<|nI λb=>nI λ_=>r b;have s:ν (Φ⁻¹' d)<=ν (e a∩Φ⁻¹' d):=by
   refine measure_mono_ae ?_;have:∀ᵐc∂ν,c∈⋃a,e a:=by rw[ae_iff];exact G
   filter_upwards[this]with c y L;obtain⟨b,u⟩:=w_.1 y;by_cases p:b=a;.exact⟨p▸u,L⟩
   exact v2 (oe.2 ⟨b,p,mN Φ u⟩) L.2
  have z:ν (Φ⁻¹' d)=2*h d:=by rw[<-ep f K,q];simp
  have v:ν (e a∩Φ⁻¹' d)=h d:=by rw[n a d K,ld diff_subset]
  rw[z,v,uA]at s;rw[v];have A:h d+h d<=h d+0:=by simpa using s
  simpa using(qm.add_le_add_iff_left<|Gg h d).1 A
 have ax:∀a b,b≠a->∀ᵐc∂ν,c∈e a->Φ c∈Φ '' e b->k c*l c=0:=by
  intro a b p;have B:=Y p.symm;have N:=k_ f q (m a) (m b) B (g a) (g b) (n a) (n b) I aa ap;have Q:=k_ f q (m a) (m b) B (g a) (g b) (n a) (n b) J ad aq;have R:=k_ f q (m a) (m b) B (g a) (g b) (n a) (n b) (I.mul J) ae ar;have U:=(r a).inter<|r b;rw[nq f (m a) (n a) U bt]at N Q R;have ay:=Ih f.aemeasurable N;have aM:=Ih f.aemeasurable Q;have aQ:=Ih f.aemeasurable R;have aS:=(Ef<|(m a).inter<|f U).1<|ay.and<|aM.and aQ;filter_upwards[aS]with c y D x;obtain⟨V,W,E⟩:=y ⟨D,mN Φ D,x⟩;obtain⟨X,aY,a0⟩:=x;rw[qh (g a) _ D,<-a0,qh (g b) _ aY]at V W E;have a1:k X=-k c:=by linear_combination V
  have a2:l X=-l c:=by linear_combination W
  simp only[jm,a1,a2]at E;linear_combination E/2
 have a3:=Gh.2 λa=>Gh.2 λb=>Gh.2 λp=>ax a b p;have a4:∀ᵐc∂ν,∀a,c∉e a∩Φ⁻¹' (Φ '' e a\⋃b≠a,Φ '' e b):=Gh.2 λa=>lg.1<|as a;have a':∀ᵐc∂ν,c∈⋃a,e a:=by rw[ae_iff];exact G
 filter_upwards[a3,a4,a']with c s z v;obtain⟨a,F⟩:=w_.1 v;have A:Φ c∈⋃b≠a,Φ '' e b:=by by_contra bb;exact z a ⟨F,mN Φ F,bb⟩
 obtain⟨b,u,x⟩:=oe.1 A;exact s a b u F x
end TwoSheets
section FourierL1
open MeasureTheory Set UnitAddTorus
variable{M:Type*}[aI M]{ν:b9 M}
lemma iH{e:Type*}[aj e][aI e][bN e][HasOuterApproxClosed e]{f:M->e}(k:dx f){d:M->Z}(h:bH d ν)(u:∀b:jA e Z,∫a,b (f a)*d a∂ν=0){l:ib e}(p:aF l):∫a in f⁻¹' l,d a∂ν=0:=by
 haveI:=oE h.2;haveI:=oE h.neg.2;have q:∀(g:M->Z)(_:bH g ν)(b:jA e Z),∫v,b v∂(ν.withDensity λa=>b7<|g a).map f=∫a,max (g a) 0*b (f a)∂ν:=by intro g m b;rw[ll k.aemeasurable b.continuous.measurable.aestronglyMeasurable,sd m.1.aemeasurable.ennreal_ofReal<|aw λ_=>ou];simp[qm.toReal_ofReal']
 have r:∀(g:M->Z)(_:bH g ν)(b:jA e Z),bH (λa=>max (g a) 0*b (f a)) ν:=by intro g m b;exact m.pos_part.mul_bdd (c:=‖b‖) (b.continuous.measurable.comp k).aestronglyMeasurable<|aw λa=>b.norm_coe_le_norm _
 have x:(ν.withDensity λa=>b7<|d a).map f=(ν.withDensity λa=>b7<|(-d) a).map f:=by
  refine v3 λb=>?_;rw[q d h b,q (-d) h.neg b,<-fo,<-ik (r d h b)<|r _ h.neg b];refine(bA<|aw λa=>?_).trans<|u b;have:max (d a) 0-max (-d a) 0=d a:=by
   rcases le_total (d a) 0 with n|n;.rw[JD n,J0<|by linarith];ring
   rw[J0 n,JD<|by linarith];ring
  simp only[Pi.neg_apply];linear_combination(b<|f a)*this
 have s:=aE (λy=>y l) x;simp only[ep k p,u4 _ (k p)]at s;rw[integral_eq_lintegral_pos_part_sub_lintegral_neg_part h.integrableOn,s];simp
lemma n_{e:Type*}[j' e]{g:M->c9 e}(r:dx g){f:M->S}(l:bH f ν)(s:∀h:e->P,∫b,dk h (g b)*f b∂ν=0)(a:C(c9 e,S)):∫b,a (g b)*f b∂ν=0:=by
 have k:∀a:C(c9 e,S),bH (λb=>a (g b)*f b) ν:=λa=>l.bdd_mul (c:=‖a‖) (a.continuous.measurable.comp r).aestronglyMeasurable<|aw λb=>a.norm_coe_le_norm _;let m:C(c9 e,S)→ₗ[S]S:={toFun:=λa=>∫b,a (g b)*f b∂ν,map_add':=λn u=>by rw[<-ct (k n)<|k u];simp[E8],map_smul':=λy n=>by simp only[AJ,di,aW,oF,l5];rw[aH]};have v:∀a,‖m a‖<=(∫b,‖f b‖∂ν)*‖a‖:=λa=>by refine(Eg _).trans ?_;rw[<-integral_mul_const];refine u_ (k a).norm (l.norm.mul_const _) λb=>?_;simp only[v4];rw[og];exact cA (a.norm_coe_le_norm _)<|b5 _
 let p:=m.mkContinuous _ v;have q:(Hh S<|range<|dk (d:=e)).topologicalClosure<=p.toLinearMap.ker:=by refine va _ ?_ p.isClosed_ker;rw[F8];rintro _⟨h,rfl⟩;exact s h
 rw[E9]at q;exact q<|F9 (x:=a)
lemma ns{d:Type*}[j' d]{e:M->c9 d}(h:dx e){g:M->S}(f:bH g ν)(p:∀q:d->P,∫b,dk q (e b)*g b∂ν=0){k:ib (c9 d)}(l:aF k):∫b in e⁻¹' k,g b∂ν=0:=by
 have m:∀a:jA (c9 d) Z,∫b,((a (e b):Z):S)*g b∂ν=0:=λa=>n_ h f p ⟨λr=>((a r:Z):S),by fun_prop⟩;have n:∀a:jA (c9 d) Z,bH (λb=>((a (e b):Z):S)*g b) ν:=λa=>f.bdd_mul (c:=‖a‖) (CR.comp<|a.continuous.measurable.comp h).aestronglyMeasurable (aw λb=>by simpa using a.norm_coe_le_norm (e b));have s:=iH h f.re (λa=>by have:=aE iI<|m a;rw[<-l6,<-av.integral_comp_comm<|n a]at this;simpa using this) l;have u:=iH h f.im (λa=>by have:=aE mD<|m a;rw[<-l7,<-au.integral_comp_comm<|n a]at this;simpa using this) l;apply e9;.rw[<-l6,<-av.integral_comp_comm f.integrableOn];simpa using s
 rw[<-l7,<-au.integral_comp_comm f.integrableOn];simpa using u
end FourierL1
end ab
section FlowPart
open scoped BigOperators ContDiff Matrix Topology
open Set Filter ContinuousLinearMap
namespace ab.Fq
variable{K E G:Type}[aj K][bc K][dK E][gJ Z E][oh Z E][dK G][gJ Z G]
def jR(F:E->G)(b:ai F)(u:C(K,E)):C(K,G):=(⟨F,b⟩:C(E,G)).comp u
def o6:C(K,E→L[Z]G)→L[Z]C(K,E)→L[Z]C(K,G):=LinearMap.mkContinuous₂ (oY Z (λ(a:C(K,E→L[Z]G))(u:C(K,E))=>(⟨λk=>a k<|u k,a.continuous.clm_apply u.continuous⟩:C(K,G))) (by intros;ext;simp[AK]) (by intros;ext;simp) (by intros;ext;simp)<|by intros;ext;simp) 1 (by intro a u;rw[fW];change‖(⟨λk=>a k<|u k,_⟩:C(K,G))‖<=‖a‖*‖u‖;refine(ke (⟨λk=>a k<|u k,a.continuous.clm_apply u.continuous⟩:C(K,G))<|fZ (b5 a)<|b5 u).2 λk=>?_;exact((a k).le_opNorm<|u k).trans<|oZ (a.norm_coe_le_norm k) (u.norm_coe_le_norm k) (b5 _)<|b5 _)
lemma mf{d:E->G}(g:aG Z ∞ d)(a:C(K,E)):a8 (jR d g.continuous) (o6<|jR (w Z d) (g.continuous_fderiv<|by simp) a) a:=by
 rw[hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff];intro f k;have q:=g.continuous_fderiv (by simp);have r:kf<|dw (0:E)<|‖a‖+1:=et _ _;obtain⟨l,s,u⟩:=Metric.uniformContinuousOn_iff.mp (r.uniformContinuousOn_of_continuous q.continuousOn) f k;refine Filter.mem_of_superset (eM a<|Ka s zero_lt_one) ?_;intro c v;have m:‖c-a‖< min l 1:=by simpa[g9,kx]using v
 apply(ke _<|fZ k.le<|b5 _).2;intro b;have n:‖c b-a b‖<=‖c-a‖:=(c-a).norm_coe_le_norm b;have x:a b∈dw (0:E) (‖a‖+1):=by rw[k6,IJ];linarith[a.norm_coe_le_norm b]
 have y:∀e∈dw (a b) ‖c-a‖,e∈dw (0:E) (‖a‖+1):=by intro e h;rw[k6]at h⊢;exact(dist_triangle e (a b) 0).trans (by linarith[show dist (a b) 0<=‖a‖by simpa using a.norm_coe_le_norm b,m.trans_le (qn l 1)])
 have z:∀e:E,a8 (λp=>d p-w Z d (a b) p) (w Z d e-w Z d (a b)) e:=λe=>((g.differentiable (by simp) e).hasFDerivAt).sub<|Ii _;have A:∀e∈dw (a b) ‖c-a‖,‖w Z d e-w Z d (a b)‖<=f:=by intro e h;rw[<-kx];exact(u e (y e h) (a b) x<|(k6.mp h).trans_lt<|m.trans_le<|Bu l 1).le
 have B:=(convex_closedBall (a b) ‖c-a‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (λe _=>(z e).hasFDerivWithinAt) A (qR<|b5<|c-a) (show c b∈dw (a b) ‖c-a‖by simpa[k6,kx]using n);change‖d (c b)-d (a b)-w Z d (a b) (c b-a b)‖<=f*‖c-a‖;rw[sc];calc _=‖(d (c b)-w Z d (a b) (c b))-(d (a b)-w Z d (a b) (a b))‖:=aE norm (by abel)
  _<=f*‖c b-a b‖:=B
  _<=f*‖c-a‖:=cA n k.le
lemma qt(n:O){F:E->G}(b:aG Z ∞ F):aG Z n<|jR (K:=K) F b.continuous:=by
 induction n generalizing G with
  |zero=>exact contDiff_zero.mpr<|lh.mpr λu=>(mf b u).continuousAt
  |succ n f=>rw[O.cast_succ,contDiff_succ_iff_fderiv];have e:=λu:C(K,E)=>mf b u;refine⟨λu=>(e u).differentiableAt,by simp,?_⟩;have g:w Z (jR F b.continuous)=λu:C(K,E)=>o6<|jR (w Z F) (b.continuous_fderiv<|by simp) u:=dB λu=>(e u).fderiv;rw[g];exact(o6 (K:=K) (E:=E) (G:=G)).contDiff.comp<|f<|(contDiff_infty_iff_fderiv.mp b).2
lemma ue{F:E->G}(b:aG Z ∞ F):aG Z ∞<|jR (K:=K) F b.continuous:=contDiff_infty.mpr λn=>qt n b
open MeasureTheory intervalIntegral
abbrev cE:=Icc (-1:Z) 1
lemma qu:(0:Z)∈cE:=by norm_num[cE]
def qs:cE:=⟨1,right_mem_Icc.mpr<|by norm_num⟩
def bT:Z->cE:=projIcc (-1) 1 (by norm_num)
lemma gC:ai bT:=continuous_projIcc
lemma vg(s:cE):bT s=s:=Gi (by norm_num) s.property
lemma o7(s:cE):uIcc (0:Z) (s:Z)⊆cE:=by apply uIcc_subset_Icc qu s.property
variable[xM E]
def me:C(cE,E)→L[Z]C(cE,E):=C4 {toFun:=λu=>⟨λs=>∫r in 0..(s:Z),u (bT r),(differentiable_integral_of_continuous<|u.continuous.comp gC).continuous.comp bJ⟩,map_add':=by intro u v;ext s;exact integral_add ((u.continuous.comp gC).intervalIntegrable _ _)<|(v.continuous.comp gC).intervalIntegrable _ _,map_smul':=by intro a u;ext s;exact intervalIntegral.integral_smul a λr=>u<|bT r} 1 (by intro u;change‖(⟨λs=>∫r in 0..(s:Z),u (bT r),_⟩:C(cE,E))‖<=1*‖u‖;rw[fW];refine(ke _<|b5 _).2 λs=>?_;change‖∫r in 0..(s:Z),u (bT r)‖<=‖u‖;refine(norm_integral_le_of_norm_le_const λr _=>u.norm_coe_le_norm<|bT r).trans ?_;simp only[fJ];exact mul_le_of_le_one_right (b5 _)<|sy.mpr s.property)
def dL:E→L[Z]C(cE,E):=C4 {toFun:=CS _,map_add':=by intros;ext;rfl,map_smul':=by intros;ext;rfl} 1 (by intro x;change‖CS cE x‖<=1*‖x‖;rw[fW];exact(ke _<|b5 _).2 λ_=>E_)
lemma vi{a c:Type}[dK a][gJ Z a][xM a][dK c][gJ Z c]{e:a->c}{f:a}{p:a≃L[Z]c}(J:ao Z ∞ e f)(u:a8 e (p:a→L[Z]c) f)(g:ib a)(h:bF g)(v:f∈g)(q:be Z ∞ e g)(b:ac a c)(r:(b:a->c)=e)(s:f∈b.source):∃d:ib c,bF d/\e f∈d/\d⊆b.target/\be Z ∞ b.symm d:=by
 let x:ib<|a→L[Z]c:=ib.range ((↑):(a≃L[Z]c)->a→L[Z]c);let k:=g∩(w Z e)⁻¹' x;have y:bF k:=(q.continuousOn_fderiv_of_isOpen h<|by simp).isOpen_inter_preimage h tY;have z:f∈k:=⟨v,⟨p,u.fderiv.symm⟩⟩;let d:=b.target∩b.symm⁻¹' k;have A:bF d:=b.continuousOn_symm.isOpen_inter_preimage b.open_target y;have B:e f∈d:=by rw[<-r];exact⟨b.map_source s,by simpa only[a_,b.left_inv s]using z⟩
 refine⟨d,A,B,bt,λD l=>?_⟩;have F:b.symm D∈g:=l.2.1;obtain⟨L,I⟩:=l.2.2;have m:=q.contDiffAt<|h.mem_nhds F;have n:=(m.differentiableAt<|by simp).hasFDerivAt;rw[<-I]at n;rw[<-r]at n m;exact(b.contDiffAt_symm l.1 n m).contDiffWithinAt
def gD(u:C(cE,E))(r:Z):C(cE,E):=⟨λs=>u<|bT<|r*s,u.continuous.comp<|gC.comp<|ak.mul bJ⟩
omit[oh Z E][xM E]in lemma md(u:C(cE,E))(r:Z)(p:E):‖gD u r-dL p‖<=‖u-dL p‖:=(ke _<|b5 _).2 λs=>(u-dL p).norm_coe_le_norm<|bT<|r*s
lemma wn{r:Z}(c:|r|<=1)(s:cE):r*(s:Z)∈cE:=by apply sy.mp;rw[js];exact(oZ c (sy.mpr s.property) (fB _) pG).trans_eq<|fW _
omit[oh Z E]in lemma vh{f:E->E}(m:ai f){k:E}{l d:Z}(e:C(cE,E))(q:|d|<=1)(r:e=dL k+l•me (jR f m e)):gD e d=dL k+(l*d)•me (jR f m<|gD e d):=by
 ext g;let h:cE:=⟨d*(g:Z),wn q g⟩;have s:bT (d*(g:Z))=h:=vg h;have n:=aE (λu:C(cE,E)=>u h) r;change e h=k+l•∫c in 0..(h:Z),f (e<|bT c)at n;change e (bT<|d*(g:Z))=k+(l*d)•∫c in 0..(g:Z),f (e<|bT<|d*(bT c:Z));rw[s,n,mul_smul];congr 2;change(∫c in 0..d*(g:Z),f (e<|bT c))=d•∫c in 0..(g:Z),f (e<|bT<|d*(bT c:Z));have v:(∫c in 0..(g:Z),f (e<|bT<|d*(bT c:Z)))=∫c in 0..(g:Z),f (e<|bT<|d*c):=by apply intervalIntegral.integral_congr;intro c x;have p:=o7 g x;change f (e<|bT<|d*(bT c:Z))=f (e<|bT<|d*c);rw[show bT c=⟨c,p⟩from Gi (by norm_num) p]
 rw[v];symm;simpa only[fI]using(smul_integral_comp_mul_left (λc=>f<|e<|bT c) (a:=0) (b:=g) d)
lemma uK(r:E->E)(N:aG Z ∞ r)(e:E):∃(B:ib E)(b:Z)(p:E×Z->E),bF B/\e∈B/\0<b/\be Z ∞ p (B×ˢyc (-b) b)/\∀c∈B,p (c,0)=c/\∀f∈yc (-b) b,bY (λd=>p (c,d)) (r<|p (c,f)) f:=by
 let g:=C(cE,E);let z:g->g:=λh=>me<|jR r N.continuous h;have bf:aG Z ∞ z:=(me (E:=E)).contDiff.comp<|ue N;let s:(E×Z)×g->(E×Z)×g:=λa=>(a.1,a.2-dL a.1.1-a.1.2•z a.2);let u:(E×Z)×g:=((e,0),dL e);let V:E×Z→L[Z]g:=-(dL.comp (wQ Z E Z)+(snd Z E Z).smulRight (z<|dL e));let bh:((E×Z)×g)≃L[Z]((E×Z)×g):=(uB Z _).skewProd (uB Z _) V;have Q:aG Z ∞ s:=by unfold s;fun_prop
 have W:a8 s (bh:((E×Z)×g)→L[Z]((E×Z)×g)) u:=by
  have bl:=(wQ Z (E×Z) g).hasFDerivAt (x:=u);have ar:=(snd Z (E×Z) g).hasFDerivAt (x:=u);have v:=(dL.comp<|(wQ Z E Z).comp<|wQ Z (E×Z) g).hasFDerivAt (x:=u);have q:=((snd Z E Z).comp<|wQ Z (E×Z) g).hasFDerivAt (x:=u);have bm:=((bf.differentiable (by simp)<|dL e).hasFDerivAt).comp u ar;have R:=bl.prodMk<|(ar.sub v).sub<|q.smul bm;apply R.congr_fderiv;apply Ij;intro F;apply eP;.rfl
  symm;change F.2+V F.1=F.2-dL F.1.1-((0:Z)•(w Z z (dL e) F.2)+F.1.2•z (dL e));simp only[V,neg_apply,AK,aD,rz,g7,od];abel
 have as:s u=((e,0),0):=by simp[s,u]
 let l:=Q.contDiffAt.toOpenPartialHomeomorph s W (by simp);have ax:(l:(E×Z)×g->(E×Z)×g)=s:=d';have X:u∈l.source:=Q.contDiffAt.mem_toOpenPartialHomeomorph_source W (by simp);obtain⟨bo,bp,br,bB,bC⟩:=vi Q.contDiffAt W jB jJ (c7 _) Q.contDiffOn l ax X;let y:=(λa:E×Z=>(a,(0:g)))⁻¹' bo;let k:E×Z->g:=λa=>(l.symm (a,0)).2;have ay:bF y:=bp.preimage<|cZ.prodMk ak;have aM:(e,(0:Z))∈y:=by simpa only[y,a_,<-as]using br
 have aQ:be Z ∞ k y:=(zn.contDiffOn.comp (bC.comp (by fun_prop) λ_ m=>m)<|mapsTo_univ _ _);have bD:k (e,0)=dL e:=by change(l.symm ((e,0),0)).2=_;rw[<-as,<-ax,l.left_inv X]
 have Y:∀a∈y,(a,k a)∈l.source/\s (a,k a)=(a,(0:g)):=by intro a m;have aS:=bB m;have R:=l.right_inv aS;have bM:(l.symm (a,0)).1=a:=aE lU R;have bV:(a,k a)=l.symm (a,0):=eP bM.symm d';rw[bV];exact⟨l.map_target aS,R⟩
 have aY:∀a∈y,k a=dL a.1+a.2•z (k a):=by intro a m;have bX:k a-dL a.1-a.2•z (k a)=0:=aE ry (Y a m).2;exact fo.mp (by rw[Hi,bX])
 obtain⟨I,a0,b1⟩:=gU.mp (l.open_source.mem_nhds X);have b2:∀ᶠa in 𝓝 (e,(0:Z)),a∈y/\dist (k a) (dL e)<I:=by have b3:=aQ.continuousOn.continuousAt<|ay.mem_nhds aM;have q:=b3<|eM (k (e,0)) a0;rw[bD]at q;filter_upwards[ay.mem_nhds aM,q]with a b4 b' using⟨b4,b'⟩
 obtain⟨aa,ca,cb⟩:=gU.mp b2;let A:=min aa I;let b:=A/2;let B:=aV e A;have T:0<A:=Ka ca a0;have D:0<b:=half_pos T;have a1:b<A:=half_lt_self T;have L:∀c∈B,∀f∈aV (0:Z) A,(c,f)∈y/\‖k (c,f)-dL e‖<I:=by
  intro c v f q;have cc:(c,f)∈aV (e,(0:Z)) A:=by rw[<-v5];exact⟨v,q⟩
  have U:=cb<|iJ (Bu aa I) cc;exact⟨U.1,(kx (k (c,f))<|dL e)▸U.2⟩
 have ad:∀f∈yc (-b) b,f∈aV (0:Z) A:=by intro f q;rw[g9,kQ,fJ];exact(iu.mpr q).trans a1
 have a2:b∈aV (0:Z) A:=by simpa[g9,kQ,qX D]using a1
 let p:E×Z->E:=λa=>k a qs;refine⟨B,b,p,bL,b0 T,D,?_,?_⟩;.exact((Kb Z qs (M:=E)).contDiff.comp_contDiffOn aQ).mono λa m=>(L a.1 m.1 a.2<|ad a.2 m.2).1
 intro c v;have ce:=aY (c,0) (L c v 0<|b0 T).1;have cf:p (c,0)=c:=by change k (c,0) qs=c;have U:k (c,0)=dL c:=ce.trans (by rw[g7,cO]);exact aE (λcg:g=>cg qs) U
 refine⟨cf,λf q=>?_⟩;let h:=k (c,b);have a3:=aY (c,b) (L c v b a2).1;have a4:∀d∈yc (-b) b,p (c,d)=h (bT<|d/b):=by
  intro d J;let n:=d/b;have ae:|n|<=1:=by rw[abs_div,qX D,Jo D,fW];exact(iu.mpr J).le
  have ci:b*n=d:=by dsimp[n];field_simp
  have a':=vh N.continuous h ae a3;rw[ci]at a';have m:(c,d)∈y:=(L c v d<|ad d J).1;have cl:((c,d),gD h n)∈l.source:=by
   apply b1;change((c,d),gD h n)∈aV ((e,(0:Z)),dL e) I;rw[<-v5];refine⟨?_,?_⟩;.apply iJ<|qn aa I;rw[<-v5];exact⟨v,ad d J⟩
   rw[g9,kx];exact(md h n e).trans_lt (L c v b a2).2
  have cp:s ((c,d),gD h n)=((c,d),0):=by change((c,d),gD h n-dL c-d•z (gD h n))=_;rw[<-Hi,fo.mpr a']
  have cq:=l.injOn (Y (c,d) m).1 cl<|(Y (c,d) m).2.trans cp.symm;change k (c,d) qs=_;have cr:k (c,d)=gD h n:=aE ry cq;rw[cr];change h (bT<|n*1)=h (bT n);rw[jK]
 have cs:∀d∈yc (-b) b,p (c,d)=c+b•∫a in 0..(d/b),r (h<|bT a):=by
  intro d J;rw[a4 d J];have ae:d/b∈cE:=by apply sy.mp;rw[abs_div,qX D,Jo D,fW];exact(iu.mpr J).le
  have bb:=aE (λcu:g=>cu<|bT<|d/b) a3;change h (bT<|d/b)=c+b•∫a in 0..(bT (d/b):Z),r (h<|bT a)at bb;have cv:((bT (d/b):cE):Z)=d/b:=aE E'<|Gi (by norm_num) ae;simpa only[cv]using bb
 have ap:ai (λa=>r<|h<|bT a):=N.continuous.comp<|h.continuous.comp gC;have cw:=intervalIntegral.integral_hasDerivAt_right (ap.intervalIntegrable 0<|f/b) ap.aestronglyMeasurable.stronglyMeasurableAtFilter ap.continuousAt;have cx:bY (λa:Z=>a/b) (1/b) f:=(eo f).div_const b;have aq:bY (λd=>c+b•∫a in 0..(d/b),r (h<|bT a)) (b•((1/b)•r (h<|bT<|f/b))) f:=by exact((cw.scomp f cx).const_smul b).const_add c
 rw[<-a4 f q]at aq;have cy:b•((1/b)•r (p (c,f)))=r (p (c,f)):=by rw[tZ,mul_one_div_cancel D.ne',gp]
 rw[cy]at aq;exact aq.congr_of_eventuallyEq<|Filter.eventuallyEq_iff_exists_mem.mpr ⟨yc (-b) b,o0.mem_nhds q,λa m=>cs a m⟩
lemma AW{c:ib E}(u:bF c){k:E->E}(U:be Z ∞ k c){e:E}(D:e∈c):∃(g:ib E)(q:Z)(b:E×Z->E),bF g/\e∈g/\g⊆c/\0<q/\be Z ∞ b (g×ˢyc (-q) q)/\∀a∈g,b (a,0)=a/\∀d∈yc (-q) q,b (a,d)∈c/\bY (λV=>b (a,V)) (k<|b (a,d)) d:=by
 obtain⟨v,a0,W⟩:=gU.mp (u.mem_nhds D);let l:zo e:=⟨v/4,v/2,by positivity,by linarith⟩;let G:E->E:=λr=>l r•k r;have X:aG Z ∞ G:=by
  rw[eH];intro r;by_cases I:r∈c;.exact l.contDiffAt.smul<|U.contDiffAt<|u.mem_nhds I
  have s:r∉dJ l:=by rw[l.tsupport_eq];intro x;apply I;apply W;have Y:=k6.mp x;exact IW Y (by change v/2<v;linarith)
  exact bI.congr_of_eventuallyEq ((fK.mp s).mono λm y=>by change G m=(0:E);change l m=0 at y;simp[G,y])
 obtain⟨aa,z,b,ad,J,L,M,F⟩:=uK G X e;have ae:(0:Z)∈yc (-z) z:=⟨IX L,L⟩;let A:=aa×ˢyc (-z) z;have N:bF A:=ad.prod o0;have Q:(e,(0:Z))∈A:=⟨J,ae⟩;have ap:=M.continuousOn.continuousAt<|N.mem_nhds Q;have aq:∀ᶠa in 𝓝 e,a∈c/\G a=k a:=by filter_upwards[u.mem_nhds D,l.eventuallyEq_one]with a h x;exact⟨h,by change l a=1 at x;simp[G,x]⟩
 have ar:∀ᶠf:E×Z in 𝓝 (e,(0:Z)),f∈A/\f.1∈c/\b f∈c/\G (b f)=k (b f):=by
  have as:∀ᶠm in 𝓝 (b (e,0)),m∈c/\G m=k m:=by simpa only[(F e J).1]using aq
  filter_upwards[N.mem_nhds Q,fe.continuousAt (u.mem_nhds D),ap as]with f n ax y using⟨n,ax,y⟩
 obtain⟨p,B,ay⟩:=gU.mp ar;let g:=aV e p;have n:∀a∈g,∀d∈yc (-p) p,(a,d)∈A/\a∈c/\b (a,d)∈c/\G (b (a,d))=k (b (a,d)):=by intro a h d s;apply ay;rw[<-v5];exact⟨h,by simpa[g9,kQ,iu]using s⟩
 have R:(0:Z)∈yc (-p) p:=⟨IX B,B⟩;refine⟨g,p,b,bL,b0 B,λa h=>(n a h 0 R).2.1,B,M.mono λf T=>(n f.1 T.1 f.2 T.2).1,?_⟩;intro a h;refine⟨(F a (n a h 0 R).1.1).1,λd s=>?_⟩;obtain⟨⟨aM,aQ⟩,-,aS,aY⟩:=n a h d s;exact⟨aS,aY▸(F a aM).2 d aQ⟩
end ab.Fq
end FlowPart
namespace ab
section KernelFlow
open Set Filter Topology ContDiff
variable{E:Type*}[dK E][gJ Z E]
lemma kP:(1:JE ℕ∞)+1<=∞:=by exact xa.2 (IY:(1+1:ℕ∞)<=⊤)
lemma fH:(2:JE ℕ∞)<=∞:=by exact xa.2 (IY:(2:ℕ∞)<=⊤)
def dd(A:E->E→L[Z]Z)(x:E):E→L[Z]E→L[Z]Z:=w Z A x-(w Z A x).flip
lemma ff(A:E->E→L[Z]Z)(x u v:E):dd A x u v=w Z A x u v-w Z A x v u:=by simp[dd]
lemma qI{k:E->E}{n g:ib E}{d:Z}{c:E×Z->E}(I:bF n)(J:be Z ∞ k n)(K:bF g)(v:be Z ∞ c (g×ˢyc (-d) d))(x:∀b∈g,∀a∈yc (-d) d,c (b,a)∈n/\bY (λl=>c (b,l)) (k<|c (b,a)) a){b:E}(y:b∈g){a:Z}(z:a∈yc (-d) d)(h:E):bY (λl=>w Z c (b,l) (h,0)) (w Z k (c (b,a))<|w Z c (b,a) (h,0)) a:=by
 have p:bF<|g×ˢyc (-d) d:=K.prod o0;have q:(b,a)∈g×ˢyc (-d) d:=⟨y,z⟩;have A:ao Z ∞ c (b,a):=v.contDiffAt<|p.mem_nhds q;have B:∀e∈g×ˢyc (-d) d,aT Z c e:=λe r=>(v.contDiffAt<|p.mem_nhds r).differentiableAt (by simp);have L:∀f:Z,bY (λl:Z=>(b,l)) ((0:E),(1:Z)) f:=λf=>(o3 f b).prodMk<|eo f;have M:∀e∈g×ˢyc (-d) d,w Z c e (0,1)=k (c e):=by rintro⟨s,f⟩⟨D,F⟩;have u:=(B (s,f) ⟨D,F⟩).hasFDerivAt.comp_hasDerivAt f<|(o3 f s).prodMk<|eo f;exact u.unique (x s D f F).2
 have G:aT Z (w Z c) (b,a):=(A.fderiv_right (m:=1) kP).differentiableAt (by simp);have N:IsSymmSndFDerivAt Z c (b,a):=A.isSymmSndFDerivAt (by simpa using fH);have u:bY (λl=>w Z c (b,l) (h,0)) (w Z (w Z c) (b,a) (0,1) (h,0)) a:=by have:=G.hasFDerivAt.comp_hasDerivAt a<|L a;exact((gv Z E ((h,0):E×Z)).hasFDerivAt.comp_hasDerivAt a this)
 have Q:w Z (w Z c) (b,a) (h,0) (0,1)=w Z k (c (b,a)) (w Z c (b,a) (h,0)):=by
  have R:(λe=>w Z c e (0,1))=ᶠ[𝓝 (b,a)]λe=>k<|c e:=by filter_upwards[p.mem_nhds q]with e r using M e r
  have T:aT Z k<|c (b,a):=(J.contDiffAt<|I.mem_nhds (x b y a z).1).differentiableAt (by simp);have U:=(T.hasFDerivAt.comp (b,a) (B _ q).hasFDerivAt).congr_of_eventuallyEq R;have V:=((gv Z E ((0,1):E×Z)).hasFDerivAt.comp (b,a) G.hasFDerivAt);have:=aE (λW=>W ((h,0):E×Z))<|V.unique U;simpa using this
 rw[<-Q,N.eq];exact u
lemma wD{d:E->E→L[Z]Z}{h:E->E}{y z:ib E}{p:Z}{c:E×Z->E}(A:bF y)(as:be Z ∞ d y)(J:be Z ∞ h y)(ax:∀b∈y,∀u,dd d b (h b) u=0)(G:bF z)(ay:0<p)(K:be Z ∞ c (z×ˢyc (-p) p))(Y:∀a∈z,c (a,0)=a)(L:∀a∈z,∀s∈yc (-p) p,c (a,s)∈y/\bY (λaM=>c (a,aM)) (h<|c (a,s)) s){a:E}(x:a∈z){s:Z}(aQ:s∈yc (-p) p)(B u:E):dd d (c (a,s)) (w Z c (a,s) (B,0)) (w Z c (a,s) (u,0))=dd d a B u:=by
 have aa:(0:Z)∈yc (-p) p:=⟨by linarith,ay⟩;have ad:∀e∈yc (-p) p,bY (λe=>dd d (c (a,e)) (w Z c (a,e) (B,0))<|w Z c (a,e) (u,0)) 0 e:=by
  intro e v;obtain⟨M,aS⟩:=L a x e v;set b:=c (a,e)with N;have ae:ao Z ∞ d b:=as.contDiffAt<|A.mem_nhds M;have aY:aT Z (w Z d) b:=(ae.fderiv_right (m:=1) kP).differentiableAt (by simp);have Q:∀q n,w Z (w Z d) b q n=w Z (w Z d) b n q:=(ae.isSymmSndFDerivAt<|by simpa using fH).eq;have ap:a8 h (w Z h b) b:=((J.contDiffAt<|A.mem_nhds M).differentiableAt<|by simp).hasFDerivAt;have R:=aY.hasFDerivAt;have T:=qI A J G K L x v B;have U:=qI A J G K L x v u;rw[<-N]at T U;set D:=w Z c (a,e) (B,0);set F:=w Z c (a,e) (u,0);have aq:∀q n,w Z (w Z d) b q (h b) n+w Z d b (w Z h b q) n-(w Z (w Z d) b q n (h b)+w Z d b n (w Z h b q))=0:=by
   intro q n;have V:(λk=>w Z d k (h k) n-w Z d k n (h k))=ᶠ[𝓝 b]λ_=>(0:Z):=by filter_upwards[A.mem_nhds M]with k W;rw[<-ff];exact ax k W n
   have X:=(((R.clm_apply ap).clm_apply<|gi n b).sub<|(R.clm_apply<|gi n b).clm_apply ap).unique<|(gi (0:Z) b).congr_of_eventuallyEq V;have:=aE (λr=>r q) X;simp at this;linarith
  have ar:bY (λe=>w Z d<|c (a,e)) (w Z (w Z d) b<|h b) e:=ku (l:=w Z d) e (N▸R) aS;have a0:=((ar.clm_apply T).clm_apply U).sub<|(ar.clm_apply U).clm_apply T;simp only[ff];refine a0.congr_deriv ?_;have bh:=aq D F;have bl:=aq F D;have a1:=aE (λr=>r F)<|Q (h b) D;have a2:=aE (λr=>r D)<|Q (h b) F;have a3:=aE (λr=>r<|h b)<|Q D F;simp only[aP]at a1 a2 a3⊢;rw[<-N];linarith
 have a4:=o0.is_const_of_deriv_eq_zero Hj (λe v=>(ad e v).differentiableAt.differentiableWithinAt) (λe v=>(ad e v).deriv) aQ aa;have a':∀I:E,w Z c (a,0) (I,0)=I:=by
  intro I;have bb:aT Z c (a,0):=(K.contDiffAt<|(G.prod o0).mem_nhds ⟨x,aa⟩).differentiableAt (by simp);have bf:a8 (λk:E=>(k,(0:Z))) ((fz Z E).prod 0) a:=(lI a).prodMk<|gi (0:Z) a;have V:=dr (g:=c) (f:=λk:E=>(k,(0:Z))) a bb.hasFDerivAt bf;have X:(c∘λk:E=>(k,(0:Z)))=ᶠ[𝓝 a]id:=by filter_upwards[G.mem_nhds x]with k W using Y k W
  have:=aE (λr=>r I)<|V.unique<|(lI a).congr_of_eventuallyEq X;simpa using this
 simpa only[Y a x,a']using a4
end KernelFlow
end ab
namespace ab
section LocalDarboux
open Set Filter Topology ContDiff
variable{E:Type}[dK E][gJ Z E]
def kZ(b:E->E→L[Z]Z)(p x:E):E→L[Z]Z:=b p+w Z b p (x-p)
def jG(a:E->E→L[Z]Z)(p x:E):E→L[Z]Z:=a x-kZ a p x
def gI(a:E->E→L[Z]Z)(p:E)(y:E×Z):E→L[Z]E→L[Z]Z:=dd a p+y.2•(dd a y.1-dd a p)
def py(b:E->E→L[Z]Z)(p:E)(y:E×Z):E×Z→L[Z]Z:=(kZ b p y.1+y.2•jG b p y.1).comp<|wQ Z E Z
def fS(a:E->E→L[Z]Z)(p:E)(y:E×Z):E×Z:=(-(gI a p y).inverse (jG a p y.1),1)
lemma EM(A:E->E→L[Z]Z)(x u:E):dd A x u u=0:=by simp[ff]
lemma p_{a:E->E→L[Z]Z}{p b:E}(q:aT Z a b)(c:Z)(d e:E)(l m:Z):dd (py a p) (b,c) (d,l) (e,m)=gI a p (b,c) d e+l*jG a p b e-m*jG a p b d:=by
 have r:a8 (λh:E×Z=>a h.1) ((w Z a b).comp<|.fst Z E Z) (b,c):=dr (g:=a) (f:=lU) (b,c) q.hasFDerivAt IK;have n:a8 (λh:E×Z=>kZ a p h.1) ((w Z a p).comp<|.fst Z E Z) (b,c):=by
  have s:a8 (λk:E=>kZ a p k) (w Z a p) b:=by have:=((w Z a p).hasFDerivAt.comp b<|(lI b).sub_const p).const_add<|a p;simpa[kZ,Gj]using this
  exact dr (g:=λk:E=>kZ a p k) (f:=lU) (b,c) s IK
 have u:=n.add<|(IL (𝕜:=Z) (E:=E) (F:=Z) (p:=(b,c))).smul<|r.sub n;have v:=u.clm_comp<|gi (wQ Z E Z) (b,c);have x:w Z (py a p) (b,c)=_:=a8.fderiv v;rw[ff,x];simp[gI,ff,jG];ring
lemma zh(b:E->E→L[Z]Z)(p:E)(y:E×Z)(u:E):gI b p y u u=0:=by simp[gI,EM]
def mX(e:E->E→L[Z]Z)(W:ib E)(p:E)(s l:Z):Prop:=∃(V:ib E)(a:E->E),bF V/\p∈V/\be Z ∞ a V/\a p=p/\Gk a V W/\∀x∈V,∀u v,gI e p (a x,l) (w Z a x u) (w Z a x v)=gI e p (x,s) u v
lemma mX.o{c:E->E→L[Z]Z}{d:ib E}{e:E}{g h k:Z}(r:mX c d e g h)(s:mX c d e h k):mX c d e g k:=by obtain⟨u,l,m,v,f,n,-,x⟩:=r;obtain⟨y,z,p,A,q,B,D,F⟩:=s;refine⟨u∩l⁻¹' y,z∘l,f.continuousOn.isOpen_inter_preimage m p,⟨v,by simpa[n]using A⟩,q.comp (f.mono bt) λb a=>a.2,by simp[n,B],λb a=>D a.2,λb a G I=>?_⟩;have J:=((q.contDiffAt<|p.mem_nhds a.2).differentiableAt<|by simp).hasFDerivAt.comp b ((f.contDiffAt<|m.mem_nhds a.1).differentiableAt<|by simp).hasFDerivAt;rw[J.fderiv];simpa using(F _ a.2 _ _).trans (x b a.1 G I)
variable[oh Z E]
lemma mG{B:E→L[Z]E→L[Z]Z}(h:∀u,(∀v,B u v=0)->u=0):∃e:E≃L[Z](E→L[Z]Z),(e:E→L[Z]E→L[Z]Z)=B:=by
 have f:ig B.toLinearMap:=by rw[ii];intro u g;exact h u λv=>by simpa using aE (λL=>L v) g
 have k:Module.finrank Z E=Module.finrank Z (E→L[Z]Z):=by rw[<-(nJ (𝕜:=Z) (E:=E) (F':=Z)).finrank_eq];exact(Subspace.dual_finrank_eq (K:=Z) (V:=E)).symm
 exact⟨(B.toLinearMap.linearEquivOfInjective f k).toContinuousLinearEquiv,by ext;rfl⟩
lemma tz{c:E->E→L[Z]Z}{y:ib E}(ae:bF y)(as:be Z ∞ c y){a:E}(b':a∈y)(ca:∀A,(∀z,dd c a A z=0)->A=0)(N:Z):∃I>0,∀l d:Z,|l-N|<I->|d-l|<I->mX c y a l d:=by
 haveI:xM E:=oh.complete Z E;have cb:be Z ∞ (dd c) y:=by have r:be Z ∞ (w Z c) y:=as.fderiv_of_isOpen ae (by simp);refine pH.2 λA=>pH.2 λz=>?_;simp only[ff];exact((r.clm_apply es).clm_apply es).sub<|(r.clm_apply es).clm_apply es
 have cc:Gk (lU:E×Z->E) (y×ˢjB) y:=λh J=>J.1;have a3:be Z ∞ (gI c a)<|y×ˢjB:=by
  have r:=cb.comp IZ cc;refine pH.2 λA=>pH.2 λz=>?_;have L:be Z ∞ (λh:E×Z=>dd c h.1 A z)<|y×ˢjB:=(r.clm_apply es).clm_apply es;have X:(λh:E×Z=>gI c a h A z)=λh=>dd c a A z+h.2*(dd c h.1 A z-dd c a A z):=by ext h;simp[gI]
  rw[X];exact es.add<|I0.mul<|L.sub es
 have a4:aG Z ∞<|kZ c a:=az.add<|(w Z c a).contDiff.comp<|dy.sub az;have a':be Z ∞ (jG c a) y:=as.sub a4.contDiffOn;let ce:=range ((↑):(E≃L[Z](E→L[Z]Z))->E→L[Z]E→L[Z]Z);let U:ib<|E×Z:=(y×ˢjB)∩gI c a⁻¹' ce;have bb:bF<|y×ˢ(jB:ib Z):=ae.prod jJ;have ax:bF U:=a3.continuousOn.isOpen_inter_preimage bb tY;have ay:be Z ∞ (fS c a) U:=by
  intro h J;obtain⟨ap,Y⟩:=J.2;have r:ao Z ∞ (λh=>(gI c a h).inverse) h:=by have:=contDiffAt_map_inverse (𝕜:=Z) (n:=∞) ap;rw[Y]at this;exact this.comp h<|a3.contDiffAt<|bb.mem_nhds J.1
  have L:ao Z ∞ (λh:E×Z=>jG c a h.1) h:=(a'.contDiffAt<|ae.mem_nhds J.1.1).comp h contDiffAt_fst;exact((r.clm_apply L).neg.prodMk bI).contDiffWithinAt
 have cf:be Z ∞ (py c a) U:=by have r:be Z ∞ (λh:E×Z=>kZ c a h.1+h.2•jG c a h.1) U:=((a4.comp zp).contDiffOn).add<|I0.smul<|a'.comp IZ λh J=>J.1.1;exact r.clm_comp es
 have aM:∀b∈y,aT Z c b:=λb D=>(as.contDiffAt<|ae.mem_nhds D).differentiableAt (by simp);have cg:∀h∈U,∀z,dd (py c a) h (fS c a h) z=0:=by
  rintro⟨b,d⟩J⟨bf,ci⟩;obtain⟨ap,Y⟩:=J.2;have r:∀aQ,gI c a (b,d) (fS c a (b,d)).1 aQ=-jG c a b aQ:=by intro aQ;simp only[fS,<-Y,si];simp
  have L:=r (fS c a (b,d)).1;rw[zh]at L;have X:=p_ (p:=a) (aM b J.1.1) d (fS c a (b,d)).1 bf 1 ci;have cl:fS c a (b,d)=((fS c a (b,d)).1,(1:Z)):=d';rw[cl,X,r];have cp:jG c a b (fS c a (b,d)).1=0:=by linarith
  rw[cp];ring
 have bh:∀d:Z,(a,d)∈U:=λd=>⟨⟨b',c7 _⟩,by obtain⟨ap,Y⟩:=mG ca;exact⟨ap,by rw[Y];ext cW bf;simp[gI]⟩⟩;have cq:∀d:Z,fS c a (a,d)=(0,1):=λd=>by simp[fS,jG,kZ]
 obtain⟨Q,u,e,aS,bl,cr,bm,aq,M⟩:=Fq.AW ax ay (bh N);obtain⟨cs,T,bo,cu⟩:=((ay.contDiffAt<|ax.mem_nhds<|bh N).of_le (m:=1)<|by exact_mod_cast IY).exists_lipschitzOnWith;have aY:bF<|Q×ˢyc (-u) u:=aS.prod o0;have bp:(0:Z)∈yc (-u) u:=⟨by linarith,bm⟩;have br:(((a,N),0):(E×Z)×Z)∈Q×ˢyc (-u) u:=⟨bl,bp⟩;have cv:∀ᶠB:(E×Z)×Z in 𝓝 ((a,N),0),B∈Q×ˢyc (-u) u/\e B∈T/\(a,B.1.2+B.2)∈T:=by
  have cw:∀ᶠB in 𝓝 (((a,N),0):(E×Z)×Z),e B∈T:=by have:=(aq.contDiffAt<|aY.mem_nhds br).continuousAt;rw[bk,(M _ bl).1]at this;exact this bo
  have cx:∀ᶠB in 𝓝 (((a,N),0):(E×Z)×Z),(a,B.1.2+B.2)∈T:=by
   have:bk (λB:(E×Z)×Z=>(a,B.1.2+B.2)) ((a,N),0):=by fun_prop
   rw[bk]at this;simp only[cO]at this;exact this bo
  filter_upwards[aY.mem_nhds br,cw,cx]with B cy cz cB using⟨cy,cz,cB⟩
 obtain⟨I,a0,cC⟩:=Metric.eventually_nhds_iff.1 cv;refine⟨I,a0,λl d cF cG=>?_⟩;have aa:∀q∈yc (-I) I,((a,l),q)∈Q×ˢyc (-u) u/\e ((a,l),q)∈T/\(a,l+q)∈T:=by intro q R;refine@cC ((a,l),q) ?_;simp only[Prod.dist_eq,dist_self,kQ,fJ];exact max_lt (max_lt a0 cF)<|iu.2 R
 have bB:(0:Z)∈yc (-I) I:=⟨by linarith,a0⟩;have bC:d-l∈yc (-I) I:=iu.1 cG;have V:d-l∈yc (-u) u:=(aa _ bC).1.2;have a1:(a,l)∈Q:=(aa 0 bB).1.1;have bD:∀F∈Q,∀q∈yc (-u) u,(e (F,q)).2=F.2+q:=by
  intro F W q R;have r:∀x∈yc (-u) u,bY (λx=>(e (F,x)).2-x) 0 x:=by intro x ad;have:=(IL (𝕜:=Z) (p:=e (F,x))).comp_hasDerivAt x ((M F W).2 x ad).2;have L:bY (λx=>(e (F,x)).2-x) _ x:=this.sub<|eo x;exact L.congr_deriv (by simp[fS])
  have X:=o0.is_const_of_deriv_eq_zero Hj (λx ad=>(r x ad).differentiableAt.differentiableWithinAt) (λx ad=>(r x ad).deriv) R bp;simp only[(M F W).1,fJ]at X;linarith
 have cI:e ((a,l),d-l)=(a,d):=by have r:=ODE_solution_unique_of_mem_Ioo (v:=λ_=>fS c a) (s:=λ_=>T) (K:=cs) (f:=λq=>e ((a,l),q)) (g:=λq=>(a,l+q)) (λ_ _=>cu) bB (λq R=>⟨((M _ a1).2 q (aa q R).1.2).2,(aa q R).2.1⟩) (λq R=>⟨by rw[cq];exact(o3 q a).prodMk<|(eo q).const_add l,(aa q R).2.2⟩) (by simp[(M _ a1).1]);have:=r bC;simpa using this
 let k:E->(E×Z)×Z:=λb=>((b,l),d-l);have cK:aG Z ∞ k:=(dy.prodMk az).prodMk az;let a2:ib E:=(λb=>(b,l))⁻¹' Q;have bM:bF a2:=aS.preimage (by fun_prop);have bV:Gk k a2<|Q×ˢyc (-u) u:=λb D=>⟨D,V⟩;refine⟨a2,λb=>(e<|k b).1,bM,a1,zp.comp_contDiffOn<|aq.comp cK.contDiffOn bV,by simp[k,cI],λb D=>(((M _ D).2 _ V).1).1.1,λb D A z=>?_⟩;have cL:a8 e (w Z e<|k b)<|k b:=((aq.contDiffAt<|aY.mem_nhds<|bV D).differentiableAt<|by simp).hasFDerivAt;have cM:a8 k (((fz Z E).prod 0).prod 0) b:=((lI b).prodMk<|gi l b).prodMk<|gi (d-l) b;have bX:a8 (λb=>e<|k b) _ b:=dr (g:=e) (f:=k) b cL cM;have b1:∀G,w Z (λb=>(e<|k b).1) b G=(w Z e (k b) ((G,0),0)).1:=by intro G;rw[(bX.fst).fderiv];simp
 have cN:∀G,(w Z e (k b) ((G,0),0)).2=0:=by
  intro G;have r:(λb=>(e<|k b).2)=ᶠ[𝓝 b]λ_=>d:=by filter_upwards[bM.mem_nhds D]with B cR;rw[bD _ cR _ V];simp
  have L:=aE (λcS=>cS G)<|bX.snd.unique<|(gi d b).congr_of_eventuallyEq r;simpa using L
 have ar:=wD ax cf ay cg aS bm aq (λF W=>(M F W).1) (λF W=>(M F W).2) D V (A,0) (z,0);have cT:b∈y:=(cr D).1.1;have cU:(e<|k b).1∈y:=((M _ D).2 _ V).1.1.1;have b2:∀G,w Z e (k b) ((G,0),0)=((w Z e (k b) ((G,0),0)).1,0):=λG=>eP d'<|cN G;have b3:e (k b)=((e<|k b).1,d):=eP d' (by rw[bD _ D _ V];simp);change dd (py c a) (e<|k b) (w Z e (k b) ((A,0),0)) (w Z e (k b) ((z,0),0))=_ at ar;rw[b2 A,b2 z,p_<|aM b cT]at ar;rw[b1,b1];have b4:=p_ (p:=a) (aM _ cU) d (w Z e (k b) ((A,0),0)).1 (w Z e (k b) ((z,0),0)).1 0 0;rw[<-b3]at b4;rw[b4]at ar;change gI c a ((e<|k b).1,d) _ _=_;rw[<-b3];simpa using ar
lemma xC{e:E->E→L[Z]Z}{f:ib E}(q:bF f)(r:be Z ∞ e f){a:E}(s:a∈f)(u:∀c,(∀g,dd e a c g=0)->c=0):∃(d:ib E)(b:E->E),bF d/\a∈d/\be Z ∞ b d/\b a=a/\Gk b d f/\∀h∈d,∀c g,dd e (b h) (w Z b h c) (w Z b h g)=dd e a c g:=by
 have k:mX e f a 0 1:=by refine isPreconnected_univ.induction₂' (mX e f a) (λl _=>?_) (λ_ _ _ _ _ _ v x=>v.o x) (c7 0)<|c7 1;obtain⟨I,n,k⟩:=tz q r s u l;rw[IM];filter_upwards[eM l n]with p m;rw[g9,kQ]at m;exact⟨k l p (by simpa using n) m,k p l m<|by rwa[Fa]⟩
 obtain⟨d,b,y,z,A,B,D,F⟩:=k;exact⟨d,b,y,z,A,B,D,λh G c g=>by simpa[gI]using F h G c g⟩
end LocalDarboux
section DDC
variable{n:O}
def jZ(n:O):(H n->S)→L[Z](H n->S):=(t•fz S (H n->S)).restrictScalars Z
lemma fg(u:H n->S):jZ n u=t•u:=by simp[jZ]
lemma tE(u:H n->S):jZ n (jZ n u)=-u:=by simp[fg,tZ]
def aN(F:(H n->S)->Z)(p:H n->S):(H n->S)→L[Z]Z:=-(w Z F p).comp (jZ n)
lemma pO{F:(H n->S)->Z}{p:H n->S}(e:ao Z 2 F p)(u v:H n->S):dd (aN F) p u v=w Z (w Z F) p v (jZ n u)-w Z (w Z F) p u (jZ n v):=by have f:aT Z (w Z F) p:=(e.fderiv_right (m:=1)<|by norm_num).differentiableAt (by simp);have g:a8 (aN F) _ p:=(f.hasFDerivAt.clm_comp<|gi (jZ n) p).neg;rw[ff,g.fderiv];simp;ring
lemma nh{F:(H n->S)->Z}{p:H n->S}(e:ao Z 2 F p)(u v:H n->S):dd (aN F) p (jZ n u) (jZ n v)=dd (aN F) p u v:=by have f:∀a b,w Z (w Z F) p a b=w Z (w Z F) p b a:=(e.isSymmSndFDerivAt<|by simp).eq;rw[pO e,pO e,tE,tE,pB,pB,f (jZ n v) u,f (jZ n u) v];ring
lemma wC{F:(H n->S)->Z}{p:H n->S}(d:ao Z 2 F p)(u:H n->S):dd (aN F) p u (jZ n u)=w Z (w Z F) p u u+w Z (w Z F) p (jZ n u) (jZ n u):=by rw[pO d,tE,pB];ring
end DDC
open Set Filter Topology
def vl{a:Type*}[aj a](D:a->a->Z):Prop:=∀z,∃U∈𝓝 z,∀p∈U,∀q∈U,∀r∈U,D p q+D q r=D p r
def lz{a:Type*}[aj a](D:a->a->Z):Prop:=∃F:a->Z,∀z,∃U∈𝓝 z,∀p∈U,∀q∈U,D p q=F q-F p
variable{X Y:Type*}[aj X][aj Y]
lemma vl.Ft[bc Y]{g:X×Y->X×Y->Z}(y:vl g)(u:X):∃a∈𝓝 u,∀c,∃b∈𝓝 c,∀d∈a×ˢb,∀e∈a×ˢb,∀f∈a×ˢb,g d e+g e f=g d f:=by
 have:=gV.induction_on (X:=Y) (p:=λv=>∃a∈𝓝 u,∀c∈v,∃b∈𝓝 c,∀d∈a×ˢb,∀e∈a×ˢb,∀f∈a×ˢb,g d e+g e f=g d f) ⟨jB,Gl,by simp⟩ (λv z A⟨a,h,q⟩=>⟨a,h,λc k=>q c<|A k⟩) (λv z⟨a,h,q⟩⟨B,D,E⟩=>⟨a∩B,tN h D,λc k=>by
  rcases k with k|k;.obtain⟨b,r,s⟩:=q c k;exact⟨b,r,λd l e m f n=>s d ⟨l.1.1,l.2⟩ e ⟨m.1.1,m.2⟩ f ⟨n.1.1,n.2⟩⟩
  obtain⟨b,r,s⟩:=E c k;exact⟨b,r,λd l e m f n=>s d ⟨l.1.2,l.2⟩ e ⟨m.1.2,m.2⟩ f ⟨n.1.2,n.2⟩⟩⟩) (λc _=>by obtain⟨I,F,s⟩:=y (u,c);obtain⟨a,h,b,r,x⟩:=mem_nhds_prod_iff.1 F;refine⟨C5 b,lJ<|HU.2 r,a,h,λJ G=>⟨b,rP.1 G,λd l e m f n=>s d (x l) e (x m) f<|x n⟩⟩);obtain⟨a,h,q⟩:=this;exact⟨a,h,λc=>q c<|c7 c⟩
lemma vl.AX[jL X][bc Y][jL Y]{h:X×Y->X×Y->Z}(N:vl h)(I:X)(v:Y)(V:lz λe b:X=>h (e,v) (b,v))(W:lz λe b:Y=>h (I,e) (I,b)):lz h:=by
 have aa:∀f,∃l∈𝓝 f,∀a∈l,∀d∈l,(lz λe b:Y=>h (a,e) (a,b))->lz λe b:Y=>h (d,e) (d,b):=by intro f;obtain⟨l,q,u⟩:=N.Ft f;refine⟨l,q,λa k d g⟨m,y⟩=>⟨λc=>m c+h (a,c) (d,c),λc=>?_⟩⟩;obtain⟨B,r,s⟩:=u c;obtain⟨D,x,z⟩:=y c;refine⟨B∩D,tN r x,λe n b p=>?_⟩;have E:=s (a,e) ⟨k,n.1⟩ (d,e) ⟨g,n.1⟩ (d,b) ⟨g,p.1⟩;have Q:=s (a,e) ⟨k,n.1⟩ (a,b) ⟨k,p.1⟩ (d,b) ⟨g,p.1⟩;have J:=z e n.2 b p.2;simp only at J⊢;linarith
 have ad:∀f,lz λe b:Y=>h (f,e) (f,b):=by intro f;refine isPreconnected_univ.induction₂' (λa d:X=>(lz λe b:Y=>h (a,e) (a,b))->lz λe b:Y=>h (d,e) (d,b)) (λa _=>?_) (λ_ _ _ _ _ _ ae ap=>ap∘ae) (c7 I) (c7 f) W;obtain⟨l,q,u⟩:=aa a;rw[IM];filter_upwards[q]with d g;exact⟨u a (fy q) d g,u d g a<|fy q⟩
 choose m y using ad;obtain⟨K,aq⟩:=V;refine⟨λF=>K F.1+(m F.1 F.2-m F.1 v),λ⟨f,c⟩=>?_⟩;obtain⟨l,q,u⟩:=N.Ft f;obtain⟨G,R,ar⟩:=aq f;have T:∀a∈l∩G,∀d∈l∩G,∀c,h (a,c) (d,c)=(K d+(m d c-m d v))-(K a+(m a c-m a v)):=by
  intro a k d g c;have as:sj λc=>(m d c-m a c)-h (a,c) (d,c):=by refine(ip _).2 λc=>?_;obtain⟨B,r,s⟩:=u c;obtain⟨D,x,z⟩:=y a c;obtain⟨a0,U,ax⟩:=y d c;filter_upwards[r,x,U]with b E Q J;have ay:=s (a,c) ⟨k.1,fy r⟩ (d,c) ⟨g.1,fy r⟩ (d,b) ⟨g.1,E⟩;have aM:=s (a,c) ⟨k.1,fy r⟩ (a,b) ⟨k.1,E⟩ (d,b) ⟨g.1,E⟩;have L:=z c (fy x) b Q;have M:=ax c (fy U) b J;simp only at L M;linarith
  have aQ:=as.apply_eq_of_preconnectedSpace c v;have aS:=ar a k.2 d g.2;simp only at aQ aS;linarith
 obtain⟨B,r,s⟩:=u c;obtain⟨D,x,z⟩:=y f c;refine⟨(l∩G)×ˢ(B∩D),prod_mem_nhds (tN q R)<|tN r x,?_⟩;rintro⟨a,e⟩⟨k,n⟩⟨d,b⟩⟨g,p⟩;have A:f∈l∩G:=⟨fy q,fy R⟩;have ay:=s (a,e) ⟨k.1,n.1⟩ (f,e) ⟨A.1,n.1⟩ (f,b) ⟨A.1,p.1⟩;have aM:=s (a,e) ⟨k.1,n.1⟩ (f,b) ⟨A.1,p.1⟩ (d,b) ⟨g.1,p.1⟩;have L:=z e n.2 b p.2;have M:=T a k f A e;have aY:=T f A d g b;simp only at L M aY⊢;linarith
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff
variable{n:O}
def bd(n:O)(b c:(H n->S)→L[Z]Z):Z:=∑a,(b (ah a 1)*c (ah a t)-b (ah a t)*c (ah a 1))
lemma aB(a b:(H n->S)→L[Z]Z):bd n a b=-bd n b a:=by simp only[bd,<-fs];exact ba d' λc _=>by ring
lemma c5(a c b:(H n->S)→L[Z]Z):bd n (a+c) b=bd n a b+bd n c b:=by simp only[bd,<-ft,aP];exact ba d' λd _=>by ring
lemma bv(c:Z)(a b:(H n->S)→L[Z]Z):bd n (c•a) b=c*bd n a b:=by simp only[bd,gn,aZ,aW];exact ba d' λd _=>by ring
def pb(f g:(H n->S)->Z)(z:H n->S):Z:=bd n (w Z f z)<|w Z g z
lemma jl:(2:JE ℕ∞)<=∞:=xa.2 (IY:(2:ℕ∞)<=⊤)
lemma gG{a:(H n->S)->Z}(d:aG Z 1 a)(e:cj a)(b:H n->S):∫c,w Z a c b=0:=by have h:ai λc=>w Z a c b:=(d.continuous_fderiv<|by simp).clm_apply ak;have k:cj λc=>w Z a c b:=e.fderiv_apply (𝕜:=Z) b;have:=qS (𝕜:=Z) (μ:=b8) (f:=λ_=>(1:Z)) (g:=a) (v:=b) (by simp) (by simpa using h.integrable_of_hasCompactSupport k) (by simpa using d.continuous.integrable_of_hasCompactSupport e) (by fun_prop) λl _=>d.differentiable (by simp) l;simpa using this
lemma lu{g:(H n->S)->Z}{z:H n->S}(d:ao Z ∞ g z)(u v:H n->S):w Z (w Z g) z u v=w Z (w Z g) z v u:=(d.isSymmSndFDerivAt<|by simpa using jl).eq u v
lemma el{g:(H n->S)->Z}{z:H n->S}(d:ao Z ∞ g z)(v:H n->S):a8 (λy=>w Z g y v) ((gv Z Z v).comp<|w Z (w Z g) z) z:=by have f:aT Z (w Z g) z:=(d.fderiv_right (m:=1)<|by rw[qY];exact jl).differentiableAt (by simp);exact(gv Z Z v).hasFDerivAt.comp z f.hasFDerivAt
lemma rW{c e:(H n->S)->Z}{l:ib (H n->S)}(q:bF l)(r:aG Z ∞ c)(s:be Z ∞ e l)(y:cj c)(u:dJ c⊆l):∫a,pb c e a=0:=by
 have p:∀a,a∉dJ c->∀b,(λa=>c a*w Z e a b)=ᶠ[𝓝 a]λ_=>0:=λa f b=>by filter_upwards[fK.1 f]with G A;simp[A]
 have B:∀b:H n->S,aG Z ∞ λa=>c a*w Z e a b:=λb=>by
  refine eH.2 λa=>?_;by_cases f:a∈dJ c;.exact r.contDiffAt.mul<|((s.contDiffAt<|q.mem_nhds<|u f).fderiv_right (m:=∞)<|by simp).clm_apply bI
  exact bI.congr_of_eventuallyEq<|p a f b
 have h:∀g b:H n->S,aG Z 1 (λa=>c a*w Z e a b)/\cj (λa=>c a*w Z e a b):=λg b=>⟨(B b).of_le<|Kd.trans jl,y.mul_right⟩;have D:∀a,pb c e a=∑d,(w Z (λa=>c a*w Z e a (ah d t)) a (ah d 1)-w Z (λa=>c a*w Z e a (ah d 1)) a (ah d t)):=by
  intro a;rw[pb,bd];refine ba d' λd _=>?_;by_cases f:a∈dJ c;.have v:=s.contDiffAt<|q.mem_nhds<|u f;have x:∀b,a8 (λa=>c a*w Z e a b) _ a:=λb=>((r.differentiable<|by simp) a).hasFDerivAt.mul<|el v b;rw[(x _).fderiv,(x _).fderiv];have:=lu (z:=a) v (ah d 1)<|ah d t;simp only[aP,aZ,aW,aD,iY];rw[this];ring
  have E:w Z c a=0:=by rw[(fK.1 f).fderiv_eq];exact yd 0
  rw[(p a f _).fderiv_eq,(p a f _).fderiv_eq,E];simp
 have k:∀g b:H n->S,bH λa=>w Z (λa=>c a*w Z e a b) a g:=λg b=>((((h g b).1.continuous_fderiv<|by simp).clm_apply ak)).integrable_of_hasCompactSupport<|(h g b).2.fderiv_apply (𝕜:=Z) g;have F:∀d:H n,bH λa=>w Z (λa=>c a*w Z e a (ah d t)) a (ah d 1)-w Z (λa=>c a*w Z e a (ah d 1)) a (ah d t):=λd=>(k _ _).sub<|k _ _;simp_rw[D];rw[gc _ λd _=>F d];refine fX λd _=>?_;rw[ik (k _ _)<|k _ _,gG (h 0 _).1 (h 0 _).2,gG (h 0 _).1 (h 0 _).2,fJ]
lemma DP(c:H n->H n->Z)(d:∀a b,c a b+c b a=0):∑a,∑b,c a b=0:=by
 have h:∑a,∑b,c a b+∑a,∑b,c a b=0:=by nth_rewrite 2[uC];simp_rw[<-ft];exact fX λa _=>fX λb _=>d a b
 linarith
lemma w5{c d:(H n->S)->Z}{a:H n->S}(f:ao Z ∞ c a)(g:ao Z ∞ d a)(e:H n->S):w Z (pb c d) a e=bd n (w Z (w Z c) a e) (w Z d a)+bd n (w Z c a) (w Z (w Z d) a e):=by have h:a8 (pb c d) _ a:=uD λb(_:b∈pC)=>((el f<|ah b 1).mul<|el g<|ah b t).sub<|(el f<|ah b t).mul<|el g<|ah b 1;rw[h.fderiv];simp only[bd,<-ft,gR];refine ba d' λb _=>?_;simp only[aP,gT,aZ,aW,aD,iY];ring
lemma CD{f g h:(H n->S)->Z}{b:H n->S}(q:ao Z ∞ f b)(r:ao Z ∞ g b)(s:ao Z ∞ h b):pb f (pb g h) b+pb g (pb h f) b+pb h (pb f g) b=0:=by
 have u:∀{k d e:(H n->S)->Z},ao Z ∞ d b->ao Z ∞ e b->pb k (pb d e) b=∑c,∑a,(w Z k b (ah c 1)*((w Z (w Z d) b (ah c t) (ah a 1)*w Z e b (ah a t)-w Z (w Z d) b (ah c t) (ah a t)*w Z e b (ah a 1))+(w Z d b (ah a 1)*w Z (w Z e) b (ah c t) (ah a t)-w Z d b (ah a t)*w Z (w Z e) b (ah c t) (ah a 1)))-w Z k b (ah c t)*((w Z (w Z d) b (ah c 1) (ah a 1)*w Z e b (ah a t)-w Z (w Z d) b (ah c 1) (ah a t)*w Z e b (ah a 1))+(w Z d b (ah a 1)*w Z (w Z e) b (ah c 1) (ah a t)-w Z d b (ah a t)*w Z (w Z e) b (ah c 1) (ah a 1)))):=by intro k d e v x;rw[pb,bd];refine ba d' λc _=>?_;rw[w5 v x,w5 v x];simp only[bd,<-ft,gn,<-f9]
 have l:=lu q;have m:=lu r;have p:=lu s;rw[u r s,u s q,u q r];simp_rw[<-ft];refine DP _ λc a=>?_;rw[l (ah a t)<|ah c 1,l (ah a t)<|ah c t,l (ah a 1)<|ah c 1,l (ah a 1)<|ah c t,m (ah a t)<|ah c 1,m (ah a t)<|ah c t,m (ah a 1)<|ah c 1,m (ah a 1)<|ah c t,p (ah a t)<|ah c 1,p (ah a t)<|ah c t,p (ah a 1)<|ah c 1,p (ah a 1)<|ah c t];ring
def sf(u v:H n->S):Z:=∑a,((u a).re*(v a).im-(u a).im*(v a).re)
def rO(a:(H n->S)→L[Z]Z):H n->S:=λb=>⟨a<|ah b t,-a (ah b 1)⟩
lemma j5(v:H n->S):v=∑a,((v a).re•(ah a 1:H n->S)+(v a).im•(ah a t:H n->S)):=by ext c;simp only[HV,cP,di,JG];rw[lx c (λa _ h=>by simp[h.symm])<|by simp];simp[nK]
lemma qQ(a:(H n->S)→L[Z]Z)(v:H n->S):sf (rO a) v=a v:=by
 conv_rhs=>rw[j5 v]
 simp only[wR,ie,fx,aW,sf,rO];exact ba d' λc _=>by ring
lemma mv(a b:(H n->S)→L[Z]Z):sf (rO a) (rO b)=bd n a b:=by simp only[sf,rO,bd];exact ba d' λc _=>by ring
lemma eq_zero_of_sf{d:H n->S}(e:∀f,sf d f=0):d=0:=by ext a;have b:=e<|ah a 1;have c:=e<|ah a t;simp only[sf,JG]at b c;rw[lx a (λh _ g=>by simp[g])<|by simp]at b c;apply e9<;>simp at b c⊢<;>assumption
lemma nG(u c v:H n->S):sf (u-c) v=sf u v-sf c v:=by simp only[sf,<-f9,iC,BE,BF];exact ba d' λd _=>by ring
lemma j4{L:(H n->S)→L[Z](H n->S)}(h:∀u v,sf (L u) (L v)=sf u v):ed L:=by
 have e:ig L.toLinearMap:=by
  intro u v f;have:u-v=0:=eq_zero_of_sf λg=>by rw[nG,<-h u,<-h v];have:L u=L v:=f;rw[this,fL]
  exact fo.1 this
 exact LinearMap.surjective_of_injective e
lemma y9{a:(H n->S)→L[Z](H n->S)}(b:∀g c,sf (a g) (a c)=sf g c)(d e:(H n->S)→L[Z]Z):bd n (d.comp a) (e.comp a)=bd n d e:=by
 have h:∀f:(H n->S)→L[Z]Z,a (rO<|f.comp a)=rO f:=by intro f;refine fo.1<|eq_zero_of_sf λk=>?_;obtain⟨c,rfl⟩:=j4 b k;rw[nG,b,qQ,qQ];simp
 rw[<-mv,<-mv,<-h d,<-h e,b]
def qP(n:O):fv Z<|H n->S:=oY Z sf (λa e b=>by simp only[sf,<-ft,cP,is,jd];exact ba d' λc _=>by ring) (λd a b=>by simp only[sf,aW,gn,di,uk,ul];exact ba d' λc _=>by ring) (λa b f=>by simp only[sf,<-ft,cP,is,jd];exact ba d' λc _=>by ring) (λd a b=>by simp only[sf,aW,gn,di,uk,ul];exact ba d' λc _=>by ring)
lemma xp{a:(H n->S)→L[Z](H n->S)}(e:∀b c,sf (a b) (a c)=sf b c):|a.det|=1:=by
 classical
  let d:=Module.finBasis Z<|H n->S;have h:(qP n).Nondegenerate:=by
   refine⟨λb f=>eq_zero_of_sf f,λb f=>eq_zero_of_sf λc=>?_⟩;have k:sf c b=0:=f c;have l:sf b c=-sf c b:=by simp only[sf,<-fs];exact ba d' λs _=>by ring
   rw[l,k,lF]
  have m:((mE d)<|qP n).det≠0:=(Ik d).1 h;have p:(qP n).comp a.toLinearMap a.toLinearMap=qP n:=by ext b c;exact e _ _
  have g:=aE (λq=>((mE d) q).det) p;simp only[Il d d,Matrix.det_mul,Matrix.det_transpose]at g;have r:(pW d d a.toLinearMap).det=a.det:=by rw[sz]
  rw[r]at g;have:a.det^2=1:=by
   have:(a.det^2-1)*((mE d)<|qP n).det=0:=by linear_combination g
   rcases i_.1 this with e|e;.linarith
   exact v2 e m
  exact(pow_eq_one_iff_of_nonneg (fB _) dA).1 (by rw[AL];exact this)
open scoped Manifold
variable{M:Type*}[aj M][al (H n->S) M]
variable(n M)in def ch:Prop:=∀e∈bw (H n->S) M,∀d∈bw (H n->S) M,∀z∈e.target,e.symm z∈d.source->∀u v,sf (w Z (d∘e.symm) z u) (w Z (d∘e.symm) z v)=sf u v
lemma lb[aC 𝓘(Z,H n->S) ∞ M]{a b:ac M (H n->S)}(e:a∈bw (H n->S) M)(f:b∈bw (H n->S) M){c:H n->S}(g:c∈a.target)(h:a.symm c∈b.source):ao Z ∞ (b∘a.symm) c:=by
 have d:=(t6 ∞ 𝓘(Z,H n->S)).compatible e f;rw[t6,CT]at d;have k:be Z ∞ (b∘a.symm) (a.symm≫ₕb).source:=by simpa[G2]using d.1
 exact k.contDiffAt ((a.symm≫ₕb).open_source.mem_nhds<|by simp[g,h])
variable[aI M][bN M]
def an(e:ac M (H n->S)):b9 M:=(b8.restrict e.target).map e.symm
lemma gH(e:ac M (H n->S)):JH e.symm<|b8.restrict e.target:=e.continuousOn_symm.aemeasurable e.open_target.measurableSet
lemma ee(e:ac M (H n->S)){B:ib M}(c:aF B):an e B=b8 (e.target∩e.symm⁻¹' B):=by rw[an,xN (gH e) c,BG e.open_target.measurableSet.nullMeasurableSet,JI]
lemma tm[aC 𝓘(Z,H n->S) ∞ M](v:ch n M){a b:ac M (H n->S)}(q:a∈bw (H n->S) M)(r:b∈bw (H n->S) M){d:ib M}(m:aF d)(p:d⊆a.source)(e:d⊆b.source):an a d=an b d:=by
 rw[ee a m,ee b m];have s:aF<|a.target∩a.symm⁻¹' d:=by have x:aF<|(a.target.restrict a.symm)⁻¹' d:=(xb.1 a.continuousOn_symm).measurable m;have y:=a.open_target.measurableSet.subtype_image x;convert y using 1;ext f;simp only[lW,a_,mem_image,Subtype.exists,Im,IN];exact⟨λh=>⟨h.1,h.2⟩,λ⟨z,A⟩=>⟨z,A⟩⟩
 have B:C6 (b∘a.symm)<|a.target∩a.symm⁻¹' d:=λf c u k h=>a.symm.injOn c.1 k.1<|b.injOn (e c.2) (e k.2) h;have D:(b∘a.symm) '' (a.target∩a.symm⁻¹' d)=b.target∩b.symm⁻¹' d:=by
  ext u;constructor;.rintro⟨f,c,rfl⟩;exact⟨b.map_source<|e c.2,by simpa[b.left_inv (e c.2)]using c.2⟩
  rintro⟨k,l⟩;refine⟨a<|b.symm u,⟨a.map_source<|p l,?_⟩,?_⟩;.simpa[a.left_inv (p l)]using l
  simp[a.left_inv (p l),b.right_inv k]
 rw[<-D,<-iq b8 s (λf c=>((lb q r c.1<|e c.2).differentiableAt<|by simp).hasFDerivAt.hasFDerivWithinAt) B];rw[jv s (g:=λ_=>1) λf c=>by simp only[xp (v a q b r f c.1<|e c.2),qm.ofReal_one]];simp
lemma h8[aC 𝓘(Z,H n->S) ∞ M][bc M](z:ch n M):∃e:b9 M,aK e/\∀a∈bw (H n->S) M,e.restrict a.source=an a:=by
 rcases isEmpty_or_nonempty M with A|A;.exact⟨0,sA,λa _=>by rw[Measure.eq_zero_of_isEmpty<|an a];simp⟩
 obtain⟨B,D,l⟩:=countable_cover_nhds_of_sigmaCompact (X:=M) (f:=λc=>(bq (H n->S) c).source) λc=>vc _ c;have E:B.Nonempty:=by by_contra d;rw[not_nonempty_iff_eq_empty]at d;subst d;simp only[mem_empty_iff_false,iUnion_of_empty,iUnion_empty]at l;exact empty_ne_univ l
 obtain⟨F,rfl⟩:=D.exists_eq_range E;set g:O->ac M (H n->S):=λb=>bq _ (F b)with G;have I:∀b,g b∈bw (H n->S) M:=λb=>a7 _ _;set h:O->ib M:=C7 λb=>(g b).source with J;have u:∀b,aF<|h b:=λb=>zq (λb=>(g b).open_source.measurableSet) b;have K:∀b,h b⊆(g b).source:=λb=>HW _ b;have L:⋃b,h b=jB:=by rw[J,HZ,<-l];simp[G]
 let e:b9 M:=Measure.sum λb=>(an<|g b).restrict<|h b;have v:∀a∈bw (H n->S) M,e.restrict a.source=an a:=by
  intro a N;ext y m;have k:=m.inter a.open_source.measurableSet;rw[b_ m,Measure.sum_apply _ k];have p:∀b,((an<|g b).restrict<|h b) (y∩a.source)=an a (y∩a.source∩h b):=λb=>by rw[b_ k];exact tm z (I b) N (k.inter<|u b) (λc q=>K b q.2) λc q=>q.1.2
  simp_rw[p];rw[<-measure_iUnion (λV W Q=>((G3 _ Q).mono ck ck)) λb=>k.inter<|u b,<-inter_iUnion,L,Gm,ee a k,ee a m];congr 1;ext R;simp only[lW,a_];exact⟨λd=>⟨d.1,d.2.1⟩,λd=>⟨d.1,d.2,a.map_target d.1⟩⟩
 refine⟨e,?_,v⟩;haveI:IsLocallyFiniteMeasure e:=by
  refine⟨λc=>?_⟩;set a:=bq (H n->S) c;have s:bF<|a.source∩a⁻¹' aV (a c) 1:=a.continuousOn.isOpen_inter_preimage a.open_source bL;refine⟨_,s.mem_nhds ⟨aL _ c,by simp⟩,?_⟩;have p:e (a.source∩a⁻¹' aV (a c) 1)=an a (a.source∩a⁻¹' aV (a c) 1):=by rw[<-v a<|a7 _ c,b_ s.measurableSet];congr 1;ext Y;simp only[lW];tauto
  rw[p,ee a s.measurableSet];refine IW (measure_mono ?_)<|Jp (μ:=b8) (x:=a c) (r:=1);rintro R⟨T,-,U⟩;simpa[a.right_inv T]using U
 infer_instance
lemma oC{d:b9 M}{a:ac M (H n->S)}(e:d.restrict a.source=an a){b:M->Z}(f:I3 b d)(g:∀c,c∉a.source->b c=0):∫c,b c∂d=∫h in a.target,b (a.symm h):=by rw[<-eZ g,e,an,ll<|gH a];have:=f.restrict (s:=a.source);rwa[e]at this
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{n:O}{M:Type*}[aj M][al (H n->S) M]
variable(n)in def cm(D:M->M->Z)(U:ib M)(f:M->Z):Prop:=bF U/\f5 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ f U/\∀p∈U,∀q∈U,D p q=f q-f p
variable(n)in def dZ(D:M->M->Z):Prop:=∀x,∃U f,x∈U/\cm n D U f
def dl(f:M->Z)(p q:M):Z:=f q-f p
lemma cm.b6{D:M->M->Z}{U V:ib M}{f:M->Z}(h:cm n D U f)(g:bF V)(b:V⊆U):cm n D V f:=⟨g,h.2.1.mono b,λp k q m=>h.2.2 p (b k) q<|b m⟩
lemma fc{f:M->Z}(b:fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ f):cm n (dl f) jB f:=⟨jJ,b.contMDiffOn,λ_ _ _ _=>d'⟩
variable(n)in def j(D:M->M->Z)(x:M):(H n->S)→L[Z]Z:=w Z (λz=>D x<|(bq (H n->S) x).symm z)<|bq (H n->S) x x
variable(n)in def br(D c:M->M->Z)(x:M):Z:=bd n (j n D x)<|j n c x
lemma nf{b:M->Z}{a:M}(c:a∉dJ b):j n (dl b) a=0:=by
 have e:=(bq (H n->S) a).left_inv<|aL _ a;have:(λd=>dl b a<|(bq (H n->S) a).symm d)=ᶠ[𝓝 (bq (H n->S) a a)]λ_=>0:=by
  have f:=((bq (H n->S) a).continuousAt_symm<|gK _ a).eventually (p:=λg=>b g=0) (by rw[e];exact fK.1 c);filter_upwards[f]with d h;have k:b a=0:=by by_contra l;exact c<|pZ _ l
  simp[dl,h,k]
 rw[j,this.fderiv_eq];exact yd 0
variable[aC 𝓘(Z,H n->S) ∞ M]
lemma cm.bu{e:M->M->Z}{b:ib M}{c:M->Z}(d:cm n e b c){a:ac M (H n->S)}(f:a∈bw (H n->S) M):bF (a.target∩a.symm⁻¹' b)/\be Z ∞ (c∘a.symm) (a.target∩a.symm⁻¹' b):=by refine⟨a.symm.isOpen_inter_preimage d.1,qZ.1 ?_⟩;exact d.2.1.comp ((mb<|c_ f).mono bt) λh g=>g.2
lemma jj{D:M->M->Z}{f:ib M}{d:M->Z}(g:cm n D f d){b:ac M (H n->S)}(m:b∈bw (H n->S) M){a:M}(h:a∈b.source)(k:a∈f):j n D a=(w Z (d∘b.symm)<|b a).comp (w Z (b∘(bq (H n->S) a).symm)<|bq (H n->S) a a):=by
 set c:=bq (H n->S) a with s;have p:a∈c.source:=aL _ a;have q:=c.map_source p;have l:c.symm (c a)=a:=c.left_inv p;obtain⟨u,v⟩:=g.bu m;have x:a8 (d∘b.symm) (w Z (d∘b.symm)<|b a)<|(b∘c.symm)<|c a:=by rw[bj,l];exact((v.contDiffAt<|u.mem_nhds ⟨b.map_source h,by simpa[b.left_inv h]using k⟩).differentiableAt<|by simp).hasFDerivAt
 have y:a8 (b∘c.symm) (w Z (b∘c.symm)<|c a)<|c a:=((lb (a7 _ a) m q<|by rwa[<-s,l]).differentiableAt<|by simp).hasFDerivAt;have z:=(x.comp (c a) y).sub_const<|d a;refine(z.congr_of_eventuallyEq ?_).fderiv;have A:∀ᶠe in 𝓝 (c a),c.symm e∈f∩b.source:=by refine(c.continuousAt_symm q).eventually_mem ?_;rw[l];exact(g.1.inter b.open_source).mem_nhds ⟨k,h⟩
 filter_upwards[A]with e r;change D a (c.symm e)=d (b.symm<|b<|c.symm e)-d a;rw[g.2.2 a k _ r.1,b.left_inv r.2]
lemma kE(m:ch n M){d e:M->M->Z}{f g:ib M}{h k:M->Z}(p:cm n d f h)(q:cm n e g k){b:ac M (H n->S)}(c:b∈bw (H n->S) M){a:M}(l:a∈b.source)(r:a∈f)(s:a∈g):br n d e a=pb (h∘b.symm) (k∘b.symm) (b a):=by rw[br,jj p c l r,jj q c l s,pb];refine y9 (m _ (a7 _ a) b c _ (gK _ a) ?_) _ _;rwa[(bq (H n->S) a).left_inv<|aL _ a]
omit[aj M][al (H n->S) M][aC 𝓘(Z,H n->S) ∞ M]in lemma xt{c d:(H n->S)->Z}{a:ib (H n->S)}(k:bF a)(e:be Z ∞ c a)(f:be Z ∞ d a):be Z ∞ (pb c d) a:=by have b:∀{g:(H n->S)->Z},be Z ∞ g a->∀h,be Z ∞ (λl=>w Z g l h) a:=λm h=>(m.fderiv_of_isOpen k<|by simp).clm_apply es;unfold pb bd;exact be.sum λp _=>((b e _).mul<|b f _).sub<|(b e _).mul<|b f _
lemma dQ(m:ch n M){g h:M->M->Z}(p:dZ n g)(q:dZ n h):fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞<|br n g h:=by intro c;obtain⟨k,r,s,d⟩:=p c;obtain⟨l,u,v,e⟩:=q c;set a:=bq (H n->S) c;have f:a∈bw (H n->S) M:=a7 _ c;have x:bF<|a.source∩(k∩l):=a.open_source.inter<|d.1.inter e.1;obtain⟨y,z⟩:=(d.b6 (d.1.inter e.1) bt).bu f;obtain⟨-,A⟩:=(e.b6 (d.1.inter e.1) ck).bu f;have B:f5 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ (pb (r∘a.symm) (u∘a.symm)∘a)<|a.source∩(k∩l):=(qZ.2<|xt y z A).comp ((fY<|c_ f).mono bt) λD b=>⟨a.map_source b.1,by simpa[a.left_inv b.1]using b.2⟩;exact(B.congr λD b=>kE m d e f b.1 b.2.1 b.2.2).contMDiffAt<|x.mem_nhds ⟨aL _ c,s,v⟩
variable[aI M][bN M][dH M][bc M]
lemma pJ(E:ch n M){q:b9 M}[aK q]{a:ac M (H n->S)}(r:a∈bw (H n->S) M)(N:q.restrict a.source=an a){u:M->M->Z}(Q:dZ n u){v:ib M}{F d:M->Z}(G:cm n u v F)(h:v⊆a.source)(y:fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ d)(g:dJ d⊆v):∫p,br n (dl d) u p∂q=0:=by
 classical
  have R:dZ n<|dl d:=λp=>⟨jB,d,c7 p,fc y⟩;have T:kf<|dJ d:=(sk d).isCompact;have z:kf<|a '' dJ d:=T.image_of_continuousOn<|a.continuousOn.mono<|g.trans h;set k:(H n->S)->Z:=a.target.indicator (d∘a.symm)with U;have I:∀b,b∉a '' dJ d->k b=0:=by
   intro b e;by_cases l:b∈a.target;.rw[U,gk l];by_contra m;exact e ⟨a.symm b,pZ _ m,a.right_inv l⟩
   exact AM l _
  have A:dJ k⊆a '' dJ d:=u5 (λb e=>by by_contra m;exact e<|I b m) z.isClosed;have J:∀b∈a.target,k=ᶠ[𝓝 b]d∘a.symm:=λb e=>by filter_upwards[a.open_target.mem_nhds e]with K B using gk B _
  have V:aG Z ∞ k:=by
   refine eH.2 λb=>?_;by_cases l:b∈a.target;.obtain⟨W,X⟩:=(fc y).bu r;exact(X.contDiffAt<|W.mem_nhds ⟨l,c7 _⟩).congr_of_eventuallyEq<|J b l
   refine(bI (c:=(0:Z))).congr_of_eventuallyEq ?_;filter_upwards[z.isClosed.isOpen_compl.mem_nhds (x:=b) λ⟨D,f,Y⟩=>l<|Y▸a.map_source (h<|g f)]with K B using I K B
  obtain⟨aa,ad⟩:=G.bu r;have ae:=rW aa V ad (I4 z<|(pZ k).trans A) (A.trans<|by rintro _⟨D,f,rfl⟩;exact⟨a.map_source<|h<|g f,by simpa[a.left_inv (h<|g f)]using g f⟩);have L:∀b,b∉a '' dJ d->pb k (F∘a.symm) b=0:=λb e=>by
   have:w Z k b=0:=by rw[(fK.1 λm=>e<|A m).fderiv_eq];exact yd 0
   simp[pb,this,bd]
  rw[oC N (dQ E R Q).continuous.aestronglyMeasurable λp ap=>by simp[br,nf λm=>ap<|h<|g m,bd]];rw[<-ae,<-eZ (s:=a.target) λb e=>L b<|by rintro⟨D,f,rfl⟩;exact e<|a.map_source<|h<|g f];refine IP a.open_target.measurableSet λb e=>?_;by_cases f:a.symm b∈dJ d;.have:=kE E (fc y) G r (a.map_target e) (c7 _)<|g f;simp only[this,a.right_inv e,pb,(J b e).fderiv_eq]
  have aq:b∉a '' dJ d:=by rintro⟨D,ar,rfl⟩;exact f (by rwa[a.left_inv<|h<|g ar])
  simp only[L b aq,br,nf f,bd];simp
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{n:O}{M:Type*}[aj M][al (H n->S) M]
def y8(b:(H n->S)→L[Z]Z):((H n->S)→L[Z]Z)→ₗ[Z]Z where
 toFun a:=bd n a b
 map_add' a c:=c5 a c b
 map_smul' d a:=bv d a b
lemma zT(D b:M->M->Z)(x:M):br n D b x=-br n b D x:=aB _ _
variable(n)in def wd(b c d e:M->M->Z)(x:M):Z:=br n b c x*br n d e x-br n b d x*br n c e x+br n b e x*br n c d x
variable[aC 𝓘(Z,H n->S) ∞ M]
lemma bU{f:M->Z}(b:fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ f):dZ n<|dl f:=λx=>⟨jB,f,c7 x,fc b⟩
lemma dZ.af{c:M->M->Z}(l:dZ n c)(a:M):aT Z (λd=>c a<|(bq (H n->S) a).symm d)<|bq (H n->S) a a:=by obtain⟨m,p,e,f⟩:=l a;set b:=bq (H n->S) a;have g:=aL (H n->S) a;have q:b.symm (b a)=a:=b.left_inv g;obtain⟨h,r⟩:=f.bu (a7 (H n->S) a);have k:b a∈b.target∩b.symm⁻¹' m:=⟨b.map_source g,by simpa[q]using e⟩;refine(((r.contDiffAt<|h.mem_nhds k).differentiableAt<|by simp).sub_const<|p a).congr_of_eventuallyEq ?_;filter_upwards[h.mem_nhds k]with d s using f.2.2 a e _ s.2
lemma EK{d:Type*}(s:Finset d){D:d->M->M->Z}(h:∀a,dZ n<|D a)(x:M):j n (λp q=>∑a∈s,D a p q) x=∑a∈s,j n (D a) x:=fderiv_fun_sum λa _=>(h a).af x
lemma Ba{b c:M->Z}(e:fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ b)(f:fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ c)(a:M):j n (dl λd=>b d*c d) a=b a•j n (dl c) a+c a•j n (dl b) a:=by
 have g:=(bq (H n->S) a).left_inv<|aL _ a;have h:=((bU e).af a).hasFDerivAt.add_const<|b a;have k:=((bU f).af a).hasFDerivAt.add_const<|c a;have l:=(h.mul k).sub_const<|b a*c a;refine(l.congr_of_eventuallyEq<|aw λm=>?_).fderiv.trans ?_;.simp[dl]
 simp[dl,j,g]
variable[aI M][bN M][dH M][bc M]
lemma no(r:ch n M){k:b9 M}[aK k](z:∀s∈bw (H n->S) M,k.restrict s.source=an s){e:M->M->Z}(h:dZ n e){c:M->Z}(A:fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ c):∫a,br n (dl c) e a∂k=0:=by
 classical
  choose u B v l using h;set m:M->ib M:=λa=>u a∩(bq (H n->S) a).source with T;have p:∀a,bF<|m a:=λa=>(l a).1.inter (bq (H n->S) a).open_source;obtain⟨D,-,E⟩:=gV.elim_nhds_subcover m λa _=>(p a).mem_nhds ⟨v a,aL _ a⟩;obtain⟨d,F⟩:=i' 𝓘(Z,H n->S) (Eh (X:=M)) (λb:D=>m b) (λb=>p b) (by intro a G;obtain⟨I,J,K⟩:=oe.1 (E G);exact w_.2 ⟨⟨I,J⟩,K⟩);have L:∀b,fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞<|d b:=λb=>(d b).contMDiff;have q:∀b,fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ λa=>d b a*c a:=λb=>(L b).mul A;have N:∀a,∑b,d b a=1:=λa=>by rw[<-sB];exact d.sum_eq_one<|c7 a
  have Q:dl c=λx y=>∑b,dl (λa=>d b a*c a) x y:=by funext x y;simp only[dl,f9,<-vY,N,fW]
  have R:∀a,br n (dl c) e a=∑b,br n (dl λa=>d b a*c a) e a:=by intro a;rw[br,Q,EK _ λb=>bU<|q b];exact wR (y8<|j n e a) _ _
  have h:dZ n e:=λa=>⟨u a,B a,v a,l a⟩;simp_rw[R];rw[gc _ λb _=>(dQ r (bU<|q b) h).continuous.integrable_of_hasCompactSupport<|bi _];refine fX λb _=>?_;exact pJ r (a7 _ b.1) (z _<|a7 _ b.1) h ((l b).b6 (p b) bt) ck (q b)<|(sE (f:=d b) (g:=c)).trans<|F b
lemma kp(k:ch n M){e:b9 M}[aK e](s:∀f∈bw (H n->S) M,e.restrict f.source=an f){b:M->M->Z}(l:dZ n b){c d:M->Z}(g:fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ c)(h:fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ d):∫a,d a*br n (dl c) b a∂e=-∫a,c a*br n (dl d) b a∂e:=by
 have u:=no k s l<|h.mul g;have f:∀a,br n (dl λm=>d m*c m) b a=d a*br n (dl c) b a+c a*br n (dl d) b a:=by intro a;rw[br,Ba h g,c5,bv,bv];rfl
 have p:∀{q r:M->Z},fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ q->fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ r->bH (λa=>q a*br n (dl r) b a) e:=λv x=>(v.continuous.mul (dQ k (bU x) l).continuous).integrable_of_hasCompactSupport<|bi _;have y:∫a,(d a*br n (dl c) b a+c a*br n (dl d) b a)∂e=0:=by rw[<-u];exact bA<|aw λa=>(f a).symm
 rw[ct (p h g)<|p g h]at y;linarith
lemma Cm(z:ch n M){f g h:M->M->Z}(A:dZ n f)(B:dZ n g)(D:dZ n h)(b:M):br n (dl<|br n g h) f b+br n (dl<|br n h f) g b+br n (dl<|br n f g) h b=0:=by
 obtain⟨ay,W,k,l⟩:=A b;obtain⟨aM,X,m,p⟩:=B b;obtain⟨aQ,Y,q,r⟩:=D b;set a:=bq (H n->S) b;have E:a∈bw (H n->S) M:=a7 _ b;have s:b∈a.source:=aL _ b;have U:a.symm (a b)=b:=a.left_inv s;have F:∀{d u G:M->M->Z}{c v I:ib M}{e J K:M->Z},dZ n d->dZ n u->cm n d c e->cm n u v J->cm n G I K->b∈c->b∈v->b∈I->br n (dl<|br n d u) G b=pb (pb (e∘a.symm)<|J∘a.symm) (K∘a.symm) (a b):=by intro d u G c v I e J K aa ad x V ae L ap aq;rw[kE z (fc<|dQ z aa ad) ae E s (c7 b) aq,pb,pb];congr 1;refine fP ?_;have ar:a.target∩a.symm⁻¹' (c∩v)∈𝓝 (a b):=(a.symm.isOpen_inter_preimage<|x.1.inter V.1).mem_nhds ⟨a.map_source s,by rw[a_,U];exact⟨L,ap⟩⟩;filter_upwards[ar]with aS y;rw[bj,kE z x V E (a.map_target y.1) y.2.1 y.2.2,a.right_inv y.1]
 have N:∀{d:M->M->Z}{c:ib M}{e:M->Z},cm n d c e->b∈c->ao Z ∞ (e∘a.symm) (a b):=by intro d c e x L;obtain⟨as,ax⟩:=x.bu E;exact ax.contDiffAt<|as.mem_nhds ⟨a.map_source s,by rw[a_,U];exact L⟩
 rw[F B D p r l m q k,F D A r l p q k m,F A B l p r k m q];have aY:=CD (N l k) (N p m)<|N r q;have Q:∀R T:(H n->S)->Z,pb R T (a b)=-pb T R (a b):=λR T=>aB _ _;rw[Q (pb _ _)<|W∘a.symm,Q (pb _ _)<|X∘a.symm,Q (pb _ _)<|Y∘a.symm];linarith
lemma qJ(d:ch n M){g:b9 M}[aK g](y:∀u∈bw (H n->S) M,g.restrict u.source=an u){b e c:M->M->Z}(p:dZ n b)(q:dZ n e)(r:dZ n c){h:M->Z}(l:fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ h):∫a,wd n (dl h) b e c a∂g=0:=by
 have s:∀{k:M->Z},ai k->bH k g:=λv=>v.integrable_of_hasCompactSupport<|bi _;have E:∀{k m x:M->Z},ai k->ai m->ai x->∫a,(k a-m a+x a)∂g=∫a,k a∂g-∫a,m a∂g+∫a,x a∂g:=by intro k m x v F L;rw[ct (f:=λa=>k a-m a) ((s v).sub<|s F)<|s L,ik (s v)<|s F]
 have z:=bU l;have A:=dQ d q r;have B:=dQ d p r;have D:=dQ d p q;have N:=(dQ d z p).continuous;have Q:=(dQ d z q).continuous;have R:=(dQ d z r).continuous;have u:∀a,wd n (dl h) b e c a=br n e c a*br n (dl h) b a-br n b c a*br n (dl h) e a+br n b e a*br n (dl h) c a:=λa=>by rw[wd];ring
 simp_rw[u];have G:=E (A.continuous.mul N) (B.continuous.mul Q)<|D.continuous.mul R;simp only[jm]at G;rw[G,kp d y p l A,kp d y q l B,kp d y r l D];have T:=(l.continuous.mul (dQ d (bU A) p).continuous);have U:=(l.continuous.mul (dQ d (bU B) q).continuous);have V:=(l.continuous.mul (dQ d (bU D) r).continuous);have I:∫a,(h a*br n (dl<|br n e c) b a-h a*br n (dl<|br n b c) e a+h a*br n (dl<|br n b e) c a)∂g=0:=by
  rw[<-qU M Z (μ:=g)];refine bA<|aw λa=>?_;have J:=Cm d p q r a;have m:br n (dl<|br n c b) e a=-br n (dl<|br n b c) e a:=by
   have:j n (dl<|br n c b) a=-j n (dl<|br n b c) a:=by rw[j,j,<-I5];congr 1;funext I;simp[dl,zT c b];ring
   rw[br,this,<-qo Z,bv,br];ring
  rw[m]at J;simp only;linear_combination h a*J
 have K:=E T U V;simp only[jm]at K;rw[K]at I;linarith
end ab
namespace ab
open Matrix
open scoped ComplexOrder
variable{n:O}
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{M:Type*}[aj M][al (H n->S) M]
def KC(c:ac M (H n->S)):Prop:=∀e∈bw (H n->S) M,be Z ∞ (e∘c.symm) (c.target∩c.symm⁻¹' e.source)/\∀z∈c.target∩c.symm⁻¹' e.source,(∀u v,sf (w Z (e∘c.symm) z<|t•u) (w Z (e∘c.symm) z<|t•v)=sf (w Z (e∘c.symm) z u) (w Z (e∘c.symm) z v))/\∀u,u≠0->0<sf (w Z (e∘c.symm) z u) (w Z (e∘c.symm) z<|t•u)
def pf(c:ac M (H n->S))(z:H n->S):fv Z<|H n->S:=(qP n).comp (w Z (bq (H n->S) (c.symm z)∘c.symm) z).toLinearMap (w Z (bq (H n->S) (c.symm z)∘c.symm) z).toLinearMap
lemma zb(c:ac M (H n->S))(z u v:H n->S):pf c z u v=sf (w Z (bq (H n->S) (c.symm z)∘c.symm) z u) (w Z (bq (H n->S) (c.symm z)∘c.symm) z v):=d'
lemma gB(u v:H n->S):sf u v=-sf v u:=by simp only[sf,<-fs];exact ba d' λc _=>by ring
lemma iR{a b:ac M (H n->S)}{c:H n->S}(d:c∈a.target)(e:a.symm c∈b.source):a.target∩a.symm⁻¹' b.source∈𝓝 c:=(a.symm.isOpen_inter_preimage b.open_source).mem_nhds ⟨d,e⟩
lemma KC.ag{a b:ac M (H n->S)}(d:KC a)(e:b∈bw (H n->S) M){c:H n->S}(f:c∈a.target)(g:a.symm c∈b.source):ao Z ∞ (b∘a.symm) c:=(d b e).1.contDiffAt<|iR f g
variable[aC 𝓘(Z,H n->S) ∞ M]
lemma GZ(p:ch n M){a d:ac M (H n->S)}(q:KC a)(g:d∈bw (H n->S) M){b:H n->S}(h:b∈a.target)(x:a.symm b∈d.source)(k l:H n->S):pf a b k l=sf (w Z (d∘a.symm) b k) (w Z (d∘a.symm) b l):=by set c:=bq (H n->S) (a.symm b)with y;have e:a.symm b∈c.source:=aL _ _;have f:c∈bw (H n->S) M:=a7 _ _;have r:=((q.ag f h e).differentiableAt<|by simp).hasFDerivAt;have m:c.symm (c<|a.symm b)=a.symm b:=c.left_inv e;have s:a8 (d∘c.symm) (w Z (d∘c.symm)<|c<|a.symm b)<|(c∘a.symm) b:=((lb f g (c.map_source e)<|by rwa[m]).differentiableAt<|by simp).hasFDerivAt;have u:a8 (d∘a.symm) _ b:=(s.comp b r).congr_of_eventuallyEq (by filter_upwards[iR h e]with z v;simp[c.left_inv v.2]);rw[u.fderiv,zb];exact(p c f d g _ (c.map_source e) (by rwa[m]) _ _).symm
lemma ES(g:ch n M){c:ac M (H n->S)}(h:KC c){z:H n->S}(k:z∈c.target)(u v:H n->S):(λy=>pf c y u v)=ᶠ[𝓝 z]λy=>sf (w Z (bq (H n->S) (c.symm z)∘c.symm) y u)<|w Z (bq (H n->S) (c.symm z)∘c.symm) y v:=by filter_upwards[iR k (aL (H n->S)<|c.symm z)]with y f;exact GZ g h (a7 _ _) f.1 f.2 u v
def IH(n:O):(H n->S)→L[Z](H n->S)→L[Z]Z:=(qP n).toContinuousBilinearMap
lemma CF(h:ch n M){a:ac M (H n->S)}(b:KC a)(c d:H n->S):be Z ∞ (λk=>pf a k c d) a.target:=by intro e f;refine ao.contDiffWithinAt<|jt ?_<|ES h b f c d;have g:=(b.ag (a7 _ _) f<|aL (H n->S)<|a.symm e).fderiv_right (m:=∞) (by simp);exact((IH n).contDiff.contDiffAt.comp e<|g.clm_apply bI).clm_apply<|g.clm_apply bI
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{n:O}{M:Type}[aj M][al (H n->S) M]
variable(n M)in abbrev dh(f:M->Z):Prop:=fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ f
def An(e:M->(H n->S)→L[Z]Z):Prop:=∀x,∃U∈𝓝 x,∃(N:O)(f g:H N->M->Z),(∀k,dh n M<|f k)/\(∀k,dh n M<|g k)/\∀y∈U,e y=∑k,f k y•j n (dl<|g k) y
variable[aC 𝓘(Z,H n->S) ∞ M][dH M][bc M]
lemma lT{b:ib M}(m:bF b){d:M}(r:d∈b){g:M->Z}(u:f5 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ g b):∃p:M->Z,dh n M p/\p=ᶠ[𝓝 d]g:=by
 obtain⟨v,q,y,z⟩:=BH (Hk (x:=d)) m (by simpa using r);obtain⟨A,B,D,E⟩:=BH (Hk (x:=d)) q y;obtain⟨e,F,G,-⟩:=exists_contMDiffMap_zero_one_of_isClosed (n:=⊤) 𝓘(Z,H n->S) (s:=vᶜ) (t:=closure A) q.isClosed_compl In (Hl.2 λa f I=>f<|E I);refine⟨λa=>e a*g a,λa=>?_,?_⟩
 .by_cases f:a∈b;.exact e.contMDiff.contMDiffAt.mul<|u.contMDiffAt<|m.mem_nhds f
  .refine(H0 (c:=(0:Z))).congr_of_eventuallyEq ?_;filter_upwards[In.isOpen_compl.mem_nhds λh=>f<|z h]with k l;have:e k=0:=F λh=>l<|C8 h;simp[this]
 filter_upwards[B.mem_nhds (D d')]with k l;have:e k=1:=G<|C8 l;simp[this]
lemma An.B5{k:M->(H n->S)→L[Z]Z}(q:An k):∃(p:Type)(_:j' p)(f g:p->M->Z),(∀a,dh n M<|f a)/\(∀a,dh n M<|g a)/\∀b,k b=∑a,f a b•j n (dl<|g a) b:=by
 classical
  choose l r s f g u v x using q;obtain⟨m,-,y⟩:=gV.elim_nhds_subcover (λd=>C5<|l d) λd _=>HU.2<|r d;obtain⟨e,z⟩:=i' 𝓘(Z,H n->S) (Eh (X:=M)) (λc:m=>C5<|l c) (λc=>u6) (by intro d A;obtain⟨b,h,B⟩:=oe.1 (y A);exact w_.2 ⟨⟨b,h⟩,B⟩);have D:∀d,∑c,e c d=1:=λd=>by rw[<-sB];exact e.sum_eq_one<|c7 d
  refine⟨Σc:m,H (s c),sA,λa b=>e a.1 b*f a.1 a.2 b,λa=>g a.1 a.2,λa=>(e a.1).contMDiff.mul<|u _ _,λa=>v _ _,λb=>?_⟩;rw[j'.sum_sigma];have E:∀c:m,∑a,(e c b*f c a b)•j n (dl<|g c a) b=e c b•k b:=by
   intro c;by_cases h:b∈l c;.rw[x c b h,Io];exact ba d' λa _=>mul_smul _ _ _
   have:e c b=0:=by by_contra F;exact h<|mH<|z c<|pZ _ F
   simp[this]
  simp only[E,<-Finset.sum_smul,D,gp]
variable[aI M][bN M]
lemma vE(c:ch n M){b:b9 M}[aK b](l:∀d∈bw (H n->S) M,b.restrict d.source=an d){e:Type}[j' e]{f g:e->M->Z}(h:∀a,dh n M<|f a)(k:∀a,dh n M<|g a):∫m,∑a,br n (dl<|f a) (dl<|g a) m∂b=0:=by rw[gc _ λa _=>(dQ c (bU<|h a)<|bU<|k a).continuous.integrable_of_hasCompactSupport<|bi _];exact fX λa _=>no c l (bU<|k a)<|h a
lemma pP(s:ch n M){e:b9 M}[aK e](B:∀u∈bw (H n->S) M,e.restrict u.source=an u){v x:Type}[j' v][j' x]{l m:v->M->Z}{p q:x->M->Z}(f:∀a,dh n M<|l a)(g:∀a,dh n M<|m a)(h:∀a,dh n M<|p a)(k:∀a,dh n M<|q a):∫D,∑a,∑b,wd n (dl<|l a) (dl<|m a) (dl<|p b) (dl<|q b) D∂e=0:=by have y:∀{d:M->Z},ai d->bH d e:=λr=>r.integrable_of_hasCompactSupport<|bi _;have c:∀{d z:M->Z},dh n M d->dh n M z->ai (br n (dl d)<|dl z):=λr E=>(dQ s (bU r)<|bU E).continuous;have A:∀a b,ai<|wd n (dl<|l a) (dl<|m a) (dl<|p b)<|dl<|q b:=λa b=>(((c (f a)<|g a).mul<|c (h b)<|k b).sub<|(c (f a)<|h b).mul<|c (g a)<|k b).add<|(c (f a)<|k b).mul<|c (g a)<|h b;rw[gc _ λa _=>y<|gL _ λb _=>A a b];refine fX λa _=>?_;rw[gc _ λb _=>y<|A a b];exact fX λb _=>qJ s B (bU<|g a) (bU<|h b) (bU<|k b)<|f a
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{n:O}{M:Type}[aj M][al (H n->S) M][aC 𝓘(Z,H n->S) ∞ M]
lemma qH(L:ch n M){x:M}{u:ib M}(N:u∈𝓝 x):∃e,bF e/\x∈e/\e⊆u/\∀(h v:ib M)(d g:M->Z),cm n (dl d) h d->cm n (dl g) v g->e⊆h->e⊆v->(∀y∈e,j n (dl d) y=j n (dl g) y)->∀z∈e,∀A∈e,d A-d z=g A-g z:=by
 set a:=bq (H n->S) x;have r:a∈bw (H n->S) M:=a7 _ x;have B:x∈a.source:=aL _ x;have Q:a.target∩a.symm⁻¹' C5 u∈𝓝 (a x):=(a.symm.isOpen_inter_preimage u6).mem_nhds ⟨a.map_source B,by rw[a_,a.left_inv B];exact rP.2 N⟩;obtain⟨k,R,m⟩:=gU.1 Q;refine⟨a.source∩a⁻¹' aV (a x) k,a.isOpen_inter_preimage bL,⟨B,b0 R⟩,λy F=>?_,?_⟩;.have:=(m F.2).2;rw[a_,a.left_inv F.1]at this;exact mH this
 intro h v d g p D q E T z G A I;have J:∀b∈aV (a x) k,a.symm b∈a.source∩a⁻¹' aV (a x) k:=λb c=>⟨a.map_target (m c).1,by rw[a_,a.right_inv (m c).1];exact c⟩;have s:∀{h:ib M}{d:M->Z},cm n (dl d) h d->a.source∩a⁻¹' aV (a x) k⊆h->∀b∈aV (a x) k,aT Z (d∘a.symm) b:=by intro h d p q b c;obtain⟨U,V⟩:=p.bu r;exact(V.contDiffAt<|U.mem_nhds ⟨(m c).1,q<|J b c⟩).differentiableAt (by simp)
 have W:∀b∈aV (a x) k,w Z (d∘a.symm) b=w Z (g∘a.symm) b:=by intro b c;have l:=J b c;have K:=T _ l;rw[jj p r l.1<|q l,jj D r l.1<|E l,a.right_inv (m c).1]at K;have X:=j4 (L _ (a7 _<|a.symm b) a r _ (gK _<|a.symm b)<|by rw[(bq (H n->S)<|a.symm b).left_inv<|aL _ _];exact l.1);ext Y;obtain⟨aa,rfl⟩:=X Y;exact aE (λad=>ad aa) K
 have ae:=(v6 (a x) k).is_const_of_fderivWithin_eq_zero (𝕜:=Z) (f:=λb=>(d∘a.symm) b-(g∘a.symm) b) (λb c=>((s p q b c).sub<|s D E b c).differentiableWithinAt) (λb c=>by rw[fderivWithin_of_isOpen bL c,fderiv_fun_sub (s p q b c)<|s D E b c,W b c,fL]) G.2 I.2;simp only[bj,a.left_inv G.1,a.left_inv I.1]at ae;linarith
lemma Bg[bc M][dH M](D:ch n M){u:M->(H n->S)→L[Z]Z}(E:∀a,∃h e,a∈h/\cm n (dl e) h e/\∀c∈h,u c=j n (dl e) c):∃v,dZ n v/\∀c,j n v c=u c:=by
 choose h e F m q using E;letI:UniformSpace M:=uniformSpaceOfCompactR1;obtain⟨R,y,G⟩:=lebesgue_number_lemma (gV (X:=M)) (λa=>(m a).1) λa _=>w_.2 ⟨a,F a⟩;choose d z usingλb=>G b<|c7 b;have I:∀a,∃f,a∈f/\cm n (λb g=>e (d b) g-e (d b) b) f (e<|d a):=by intro a;obtain⟨T,J,K,L⟩:=comp_symm_mem_uniformity_sets y;obtain⟨f,N,p,A,r⟩:=qH D (x:=a) (UniformSpace.ball_mem_nhds a J);have k:∀b∈f,f⊆h (d b):=λb l g s=>z b<|L ⟨a,K.symm _ _<|A l,A s⟩;refine⟨f,p,N,(m<|d a).2.1.mono<|k a p,λb l g s=>?_⟩;exact r _ _ _ _ (m<|d b) (m<|d a) (k b l) (k a p) (λc B=>by rw[<-q _ c<|k b l B,<-q _ c<|k a p B]) b l g s
 refine⟨λb g=>e (d b) g-e (d b) b,λa=>?_,λc=>?_⟩;.obtain⟨f,Q,r⟩:=I a;exact⟨f,_,Q,r⟩
 rw[q (d c) c<|z c<|UniformSpace.mem_ball_self c y];rfl
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff Manifold
variable{n:O}{M:Type*}[aj M][al (H n->S) M]
def Lc(c:ac M (H n->S))(y:M):(H n->S)→L[Z](H n->S):=w Z (bq (H n->S) y∘c.symm)<|c y
lemma KC.at{c:ac M (H n->S)}(f:KC c){y:M}(d:y∈c.source):(∀u v,sf (Lc c y<|t•u) (Lc c y<|t•v)=sf (Lc c y u) (Lc c y v))/\∀u,u≠0->0<sf (Lc c y u) (Lc c y<|t•u):=(f _<|a7 _ y).2 (c y) ⟨c.map_source d,by rw[a_,c.left_inv d];exact aL _ y⟩
lemma KC.qv{a:ac M (H n->S)}(e:KC a){b:M}(f:b∈a.source):∃g:(H n->S)≃L[Z](H n->S),(g:(H n->S)→L[Z](H n->S))=Lc a b:=by
 have h:ig (Lc a b).toLinearMap:=by rw[ii];intro c k;by_contra l;have d:=(e.at f).2 c l;have m:Lc a b c=0:=k;rw[m]at d;simp[sf]at d
 exact⟨(kv _ h).toContinuousLinearEquiv,by ext;rfl⟩
def Kc(c:ac M (H n->S))(y:M):(H n->S)→L[Z](H n->S):=(Lc c y).comp<|(jZ n).comp (Lc c y).inverse
lemma KC.jx{c:ac M (H n->S)}(d:KC c){y:M}(e:y∈c.source)(u:H n->S):Kc c y (Lc c y u)=Lc c y (t•u):=by obtain⟨L,f⟩:=d.qv e;rw[Kc,<-f,si];simp[fg]
lemma KC.o8{b:ac M (H n->S)}(c:KC b){e:M}(d:e∈b.source):(∀a,Kc b e (Kc b e a)=-a)/\(∀a f,sf (Kc b e a) (Kc b e f)=sf a f)/\∀a,a≠0->0<sf a (Kc b e a):=by
 have g:ed<|Lc b e:=by obtain⟨k,l⟩:=c.qv d;rw[<-l];exact k.surjective
 refine⟨λa=>?_,λa f=>?_,λa m=>?_⟩;.obtain⟨h,rfl⟩:=g a;rw[c.jx d,c.jx d,tZ,mz,qo,pB]
 .obtain⟨h,rfl⟩:=g a;obtain⟨q,rfl⟩:=g f;rw[c.jx d,c.jx d,(c.at d).1]
 obtain⟨h,rfl⟩:=g a;rw[c.jx d];exact(c.at d).2 h λp=>m (by rw[p,tX])
def Jc(c:ac M (H n->S))(y:M)(a:(H n->S)→L[Z]Z):(H n->S)→L[Z]Z:=-(a.comp<|Kc c y)
lemma KC.GF{c:ac M (H n->S)}(d:KC c){y:M}(e:y∈c.source)(a:(H n->S)→L[Z]Z):Jc c y (Jc c y a)=-a:=by ext u;simp[Jc,(d.o8 e).1]
lemma z9(a b:(H n->S)→L[Z]Z):bd n (-a) (-b)=bd n a b:=by simp[bd]
lemma KC.Fv{c:ac M (H n->S)}(e:KC c){y:M}(f:y∈c.source)(a b:(H n->S)→L[Z]Z):bd n (Jc c y a) (Jc c y b)=bd n a b:=by rw[Jc,Jc,z9,y9 (e.o8 f).2.1]
lemma KC.zH{a:ac M (H n->S)}(e:KC a){b:M}(f:b∈a.source){c:(H n->S)→L[Z]Z}(g:c≠0):0<bd n c (Jc a b c):=by
 obtain⟨h,k,l⟩:=e.o8 f;have m:rO (Jc a b c)=Kc a b (rO c):=by
  refine fo.1<|eq_zero_of_sf λd=>?_;have:d=Kc a b (-(Kc a b d)):=by rw[pB,h,jr]
  rw[nG,qQ];conv_lhs=>rw[this]
  rw[k,qQ,<-this];simp[Jc]
 rw[<-mv,m];refine l _ λp=>g ?_;ext q;rw[<-qQ,p];simp[sf]
lemma Dm{c c':ac M (H n->S)}(e:KC c)(f:KC c'){y:M}(b:y∈c.source)(d:y∈c'.source)(l:aT S (c'∘c.symm) (c y)):Kc c y=Kc c' y:=by
 have g:=c.left_inv b;have m:=c'.left_inv d;have p:=l.hasFDerivAt.restrictScalars Z;have q:a8 (bq (H n->S) y∘c'.symm) (Lc c' y)<|(c'∘c.symm)<|c y:=by rw[bj,g];exact((f.ag (a7 _ y) (c'.map_source d)<|by rw[m];exact aL _ y).differentiableAt<|by simp).hasFDerivAt
 have r:a8 (bq (H n->S) y∘c.symm) _<|c y:=(q.comp (c y) p).congr_of_eventuallyEq (by filter_upwards[iR (c.map_source b) (by rwa[g]:c.symm (c y)∈c'.source)]with x s;simp[c'.left_inv s.2]);have h:∀a,Lc c y a=Lc c' y (w S (c'∘c.symm) (c y) a):=λa=>by rw[Lc,r.fderiv];rfl
 obtain⟨u,v⟩:=e.qv b;ext1 a;obtain⟨k,rfl⟩:∃k,Lc c y k=a:=by rw[<-v];exact u.surjective a
 rw[e.jx b,h,h,f.jx d,fx]
variable[aC 𝓘(Z,H n->S) ∞ M]
lemma KC.bW{c:ac M (H n->S)}(g:KC c){a:M}(e:a∈c.source):sn 𝓘(Z,H n->S) 𝓘(Z,H n->S) ∞ c a:=by
 set b:=bq (H n->S) a with y;have h:b∈bw (H n->S) M:=a7 _ a;have f:a∈b.source:=aL _ a;have k:=b.left_inv f;have p:=c.left_inv e;let d:=c.symm≫ₕb;have l:d.symm (b a)=c a:=by simp[d,k]
 have q:b a∈d.target:=by simp[d,k,e,b.map_source f]
 obtain⟨r,s⟩:=g.qv e;have m:=g.ag h (c.map_source e) (by rwa[p]);have u:ao Z ∞ d.symm<|b a:=by
  refine d.contDiffAt_symm (f₀':=r) q ?_ ?_;.rw[l,s];exact(m.differentiableAt<|by simp).hasFDerivAt
  rw[l];exact m
 have v:=(q5.2 u).comp a<|contMDiffAt_of_mem_maximalAtlas (c_ (I:=𝓘(Z,H n->S)) (n:=∞) h) f;refine v.congr_of_eventuallyEq ?_;filter_upwards[b.open_source.mem_nhds f]with z x;simp[d,b.left_inv x]
lemma kG{c:ac M (H n->S)}(k:KC c){D:M->M->Z}{U:ib M}{f:M->Z}(h:cm n D U f){y:M}(l:y∈U)(b:y∈c.source):(j n D y).comp (Lc c y)=w Z (f∘c.symm) (c y):=by
 set e:=bq (H n->S) y with m;have d:e∈bw (H n->S) M:=a7 _ y;have a:y∈e.source:=aL _ y;have p:=e.left_inv a;have g:=c.left_inv b;have q:w Z (e∘e.symm) (e y)=fz Z _:=by
  have:(e∘e.symm)=ᶠ[𝓝 (e y)]id:=by filter_upwards[e.open_target.mem_nhds (e.map_source a)]with A r using e.right_inv r
  rw[this.fderiv_eq,wS]
 rw[jj h d a l,<-m,q,u7];obtain⟨s,u⟩:=h.bu d;have v:a8 (f∘e.symm) (w Z (f∘e.symm)<|e y)<|(e∘c.symm)<|c y:=by rw[bj,g];exact((u.contDiffAt<|s.mem_nhds ⟨e.map_source a,by rwa[a_,p]⟩).differentiableAt<|by simp).hasFDerivAt
 have x:a8 (e∘c.symm) (Lc c y)<|c y:=((k.ag d (c.map_source b)<|by rwa[g]).differentiableAt<|by simp).hasFDerivAt;refine((v.comp (c y) x).congr_of_eventuallyEq ?_).fderiv.symm;filter_upwards[iR (c.map_source b) (by rwa[g]:c.symm (c y)∈e.source)]with B z;simp[e.left_inv z.2]
lemma xv{a:ac M (H n->S)}(k:KC a){B:M->M->Z}{f:ib M}{l:M->Z}(D:cm n B f l){c:M}(r:c∈a.source)(ap:c∈f)(J:be Z ∞ (l∘a.symm) (a.target∩a.symm⁻¹' f))(K:∀p∈a.target∩a.symm⁻¹' f,∀g e,dd (aN<|l∘a.symm) p g e=0):∃s u,c∈s/\cm n (dl u) s u/\∀d∈s,Jc a d (j n B d)=j n (dl u) d:=by
 have L:bF<|a.target∩a.symm⁻¹' f:=a.symm.isOpen_inter_preimage D.1;obtain⟨h,N,v⟩:=gU.1 (L.mem_nhds (x:=a c) ⟨a.map_source r,by rwa[a_,a.left_inv r]⟩);have E:be Z ∞ (aN<|l∘a.symm)<|aV (a c) h:=((((J.mono v).fderiv_of_isOpen bL (m:=∞)<|by simp).clm_comp es)).neg;obtain⟨q,y⟩:=(v6 (a c) h).exists_forall_hasFDerivAt_of_fderiv_symmetric bL (E.differentiableOn<|by simp) λQ R g e=>by have:=K Q (v R) g e;rw[ff]at this;linarith
 have T:be Z ∞ q<|aV (a c) h:=by rw[contDiffOn_infty_iff_fderiv_of_isOpen bL];exact⟨λp z=>(y p z).differentiableAt.differentiableWithinAt,E.congr λp z=>(y p z).fderiv⟩
 have U:bF<|a.source∩a⁻¹' aV (a c) h:=a.isOpen_inter_preimage bL;have F:cm n (dl<|q∘a) (a.source∩a⁻¹' aV (a c) h)<|q∘a:=⟨U,λd b=>((q5.2<|T.contDiffAt<|bL.mem_nhds b.2).comp d<|k.bW b.1).contMDiffWithinAt,λ_ _ _ _=>d'⟩;refine⟨a.source∩a⁻¹' aV (a c) h,q∘a,⟨r,b0 N⟩,F,λd b=>?_⟩;have V:d∈f:=by have:=(v b.2).2;rwa[a_,a.left_inv b.1]at this
 have W:=kG k F b b.1;have X:=kG k D V b.1;have Y:w Z ((q∘a)∘a.symm) (a d)=aN (l∘a.symm) (a d):=by rw[<-(y _ b.2).fderiv];refine fP ?_;filter_upwards[a.open_target.mem_nhds (a.map_source b.1)]with aq aa;simp[a.right_inv aa]
 obtain⟨ad,ae⟩:=k.qv b.1;ext g;obtain⟨e,rfl⟩:∃e,Lc a d e=g:=by rw[<-ae];exact ad.surjective g
 have G:=aE (λA=>A e)<|W.trans Y;have I:=aE (λA=>A<|t•e) X;simp only[aD,aN,da,fg]at G I;rw[G,<-I,Jc,da,aD,k.jx b.1]
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{n:O}{M:Type*}[aj M][al (H n->S) M]
lemma en[aI M][bN M]{c:b9 M}(g:∀a∈bw (H n->S) M,c.restrict a.source=an a):c.IsOpenPosMeasure:=by
 refine⟨λd e⟨b,h⟩k=>?_⟩;set a:=bq (H n->S) b;have f:an a d=0:=by rw[<-g a<|a7 _ b];exact Bv ((Measure.restrict_apply_le _ _).trans k.le) bot_le
 rw[ee a e.measurableSet]at f;have l:bF<|a.target∩a.symm⁻¹' d:=a.symm.isOpen_inter_preimage e;refine(l.measure_pos b8 ⟨a b,gK _ b,?_⟩).ne' f;rw[a_,a.left_inv<|aL _ b];exact h
variable[aC 𝓘(Z,H n->S) ∞ M][aI M][bN M][dH M][bc M]
end ab
namespace ab
open Matrix
open scoped ComplexOrder
variable{n:O}
def uq(b:(H n->S)->(H n->S)->Z):Z:=∑k,b (ah k 1) (ah k t)
lemma rM(k:H n)(b:H n->S):sf (ah k 1) b=(b k).im:=by rw[sf,lx k (λd _ c=>by simp[c])<|by simp];simp
lemma Ac(k:H n)(b:H n->S):sf (ah k t) b=-(b k).re:=by rw[sf,lx k (λd _ c=>by simp[c])<|by simp];simp
def wg(a b:(H n->S)→L[Z]Z):fv Z<|H n->S:=oY Z (λu v=>a u*b v-a v*b u) (λu f v=>by simp only[ie];ring) (λc u v=>by simp only[fx,aW];ring) (λu v g=>by simp only[ie];ring) (λc u v=>by simp only[fx,aW];ring)
lemma pA(a b:(H n->S)→L[Z]Z)(u v:H n->S):wg a b u v=a u*b v-a v*b u:=d'
lemma pT{b:Type*}[j' b](c d:b->(H n->S)→L[Z]Z)(e f:H n->S):(∑a,wg (c a) (d a)) e f=-(∑a,wg (c a) (d a)) f e:=by simp only[jN,pA,<-fs];exact ba d' λa _=>by ring
lemma vo{b:Type*}[j' b](c d:b->(H n->S)→L[Z]Z):uq (λe f=>(∑a,wg (c a) (d a)) e f)=∑a,bd n (c a) (d a):=by simp only[uq,jN,pA,bd];rw[uC]
def Pf(a:fv Z (H 2->S)):Z:=a (ah 0 1) (ah 0 t)*a (ah 1 1) (ah 1 t)-a (ah 0 1) (ah 1 1)*a (ah 0 t) (ah 1 t)+a (ah 0 1) (ah 1 t)*a (ah 0 t) (ah 1 1)
lemma tK{k:Type*}[j' k](b c:k->(H 2->S)→L[Z]Z):∑a,∑d,(bd 2 (b a) (c a)*bd 2 (b d) (c d)-bd 2 (b a) (b d)*bd 2 (c a) (c d)+bd 2 (b a) (c d)*bd 2 (c a) (b d))=2*Pf (∑a,wg (b a) (c a)):=by
 have l:∀e f g h p q r s:H 2->S,(∑a,wg (b a) (c a)) e f*(∑a,wg (b a) (c a)) g h=∑a,∑d,wg (b a) (c a) e f*wg (b d) (c d) g h:=by intro e f g h _ _ _ _;simp only[jN];rw[Finset.sum_mul_sum]
 have m:2*Pf (∑a,wg (b a) (c a))=(∑a,wg (b a) (c a)) (ah 0 1) (ah 0 t)*(∑a,wg (b a) (c a)) (ah 1 1) (ah 1 t)+(∑a,wg (b a) (c a)) (ah 1 1) (ah 1 t)*(∑a,wg (b a) (c a)) (ah 0 1) (ah 0 t)-((∑a,wg (b a) (c a)) (ah 0 1) (ah 1 1)*(∑a,wg (b a) (c a)) (ah 0 t) (ah 1 t)+(∑a,wg (b a) (c a)) (ah 0 t) (ah 1 t)*(∑a,wg (b a) (c a)) (ah 0 1) (ah 1 1))+((∑a,wg (b a) (c a)) (ah 0 1) (ah 1 t)*(∑a,wg (b a) (c a)) (ah 0 t) (ah 1 1)+(∑a,wg (b a) (c a)) (ah 0 t) (ah 1 1)*(∑a,wg (b a) (c a)) (ah 0 1) (ah 1 t)):=by rw[Pf];ring
 rw[m];simp only[l _ _ _ _ 0 0 0 0,<-ft,<-f9];refine ba d' λa _=>ba d' λd _=>?_;simp only[bd,pA,dT];ring
lemma kN(u v:H n->S):sf u (-v)=-sf u v:=(qP n u).map_neg v
lemma rN(c:Z)(u v:H n->S):sf u (c•v)=c*sf u v:=(qP n u).map_smul c v
lemma eq_of_sf_right{x y:H n->S}(h:∀c,sf c x=sf c y):x=y:=by refine fo.1<|eq_zero_of_sf λc=>?_;rw[nG,gB x,gB y,h,fL]
def Tk(a:fv Z (H n->S))(v:H n->S):H n->S:=λk=>⟨-a (ah k t) v,a (ah k 1) v⟩
lemma nF(b:fv Z (H n->S))(a v:H n->S):sf a (Tk b v)=b a v:=by
 conv_rhs=>rw[j5 a]
 simp only[wR,ie,fx,jN,gQ,gt,aW,sf,Tk];exact ba d' λd _=>by ring
lemma DV{a:fv Z (H 2->S)}(e:∀d b,a d b=-a b d)(l:uq (λd b=>a d b)=0)(b:H 2->S):Tk a (Tk a b)=(-Pf a)•b:=by
 have g:∀c b,a c b=(b 0).re*a c (ah 0 1)+(b 0).im*a c (ah 0 t)+((b 1).re*a c (ah 1 1)+(b 1).im*a c (ah 1 t)):=by
  intro c b;conv_lhs=>rw[j5 b]
  simp only[dT,ie,fx,aW]
 have m:∀d,a d d=0:=λd=>by linarith[e d d]
 have p:=e (ah 0 t)<|ah 0 1;have q:=e (ah 1 t)<|ah 1 1;have r:=e (ah 1 1)<|ah 0 1;have s:=e (ah 1 t)<|ah 0 t;have u:=e (ah 1 t)<|ah 0 1;have v:=e (ah 1 1)<|ah 0 t;have x:a (ah 1 1) (ah 1 t)=-a (ah 0 1) (ah 0 t):=by simp only[uq,dT]at l;linarith
 have h:∀c f,(Tk a c f).re=-a (ah f t) c:=λ_ _=>d';have k:∀c f,(Tk a c f).im=a (ah f 1) c:=λ_ _=>d';ext f;fin_cases f;all_goals apply e9;all_goals simp only[H.zero_eta,H.mk_one,di,uk,ul,aW,h,k];rw[g _<|Tk a b];simp only[h,k,g _ b,m,p,q,r,s,u,v,x,Pf];ring
lemma BU{b:fv Z (H 2->S)}(g:∀a c,b a c=-b c a)(q:uq (λa c=>b a c)=0){d:(H 2->S)->H 2->S}(h:∀a,d (d a)=-a)(r:∀a c,sf (d a) (d c)=sf a c)(f:∀a,a≠0->0<sf a (d a))(s:∀a c,b (d a) (d c)=b a c):Pf b<=0/\(Pf b=0->∀a c,b a c=0):=by
 have u:∀a,d (Tk b a)=Tk b (d a):=λa=>eq_of_sf_right λk=>by have l:=r k<|d<|Tk b a;have m:=s k<|d a;rw[h,kN,nF]at l;rw[h,pB]at m;rw[nF,<-l,<-m]
 have p:∀a,sf (Tk b a) (d<|Tk b a)=-Pf b*sf a (d a):=λa=>by rw[gB,nF,g,jr,u,<-nF,DV g q,rN]
 refine⟨?_,λv a c=>?_⟩
 .have x:(ah 0 1:H 2->S)≠0:=λe=>by simpa using fN e 0
  have z:=p<|ah 0 1;have A:=f _ x;have B:0<=sf (Tk b<|ah 0 1) (d<|Tk b<|ah 0 1):=by
   by_cases e:Tk b (ah 0 1)=0;.rw[e];simp[sf]
   exact(f _ e).le
  nlinarith
 have y:Tk b c=0:=by by_contra e;have:=f _ e;rw[p,v]at this;simp at this
 rw[<-nF,y];simp[sf]
open Set Filter Topology
open scoped ContDiff Manifold
variable{M:Type}[aj M][al (H n->S) M]
lemma w4{b c:M->Z}{a:M}(d:b=ᶠ[𝓝 a]c):j n (dl b) a=j n (dl c) a:=by have f:=(bq (H n->S) a).left_inv<|aL _ a;refine fP ?_;filter_upwards[((bq (H n->S) a).continuousAt_symm<|gK _ a).eventually (p:=λe=>b e=c e) (by rw[f];exact d)]with h g;simp only[dl,g,d.eq_of_nhds]
variable[aC 𝓘(Z,H n->S) ∞ M]
lemma KC.gz{a:ac M (H n->S)}(k:KC a){l:M->M->Z}{g:ib M}{e:M->Z}(m:cm n l g e):be Z ∞ (e∘a.symm)<|a.target∩a.symm⁻¹' g:=by intro c f;set b:=bq (H n->S) (a.symm c);have h:b∈bw (H n->S) M:=a7 _ _;have d:a.symm c∈b.source:=aL _ _;obtain⟨p,q⟩:=m.bu h;have r:ao Z ∞ (e∘b.symm)<|b<|a.symm c:=q.contDiffAt<|p.mem_nhds ⟨b.map_source d,by rw[a_,b.left_inv d];exact f.2⟩;have s:=bx c r<|k.ag h f.1 d;refine(s.congr_of_eventuallyEq ?_).contDiffWithinAt;filter_upwards[iR f.1 d]with v u;simp[b.left_inv u.2]
lemma wT{a:ac M (H n->S)}(c:KC a){d:M->M->Z}{e:ib M}{f:M->Z}(k:cm n d e f){b:M}(l:b∈e)(g:b∈a.source):(Jc a b<|j n d b).comp (Lc a b)=aN (f∘a.symm) (a b):=by ext m;have h:=aE (λp=>p<|t•m)<|kG c k l g;simp only[aD]at h;simp only[Jc,aN,aD,da,c.jx g,fg,h]
lemma KC.uo{a:ac M (H n->S)}(g:KC a){b:M}(h:b∈a.source){d e:(H n->S)→L[Z]Z}(k:d.comp (Lc a b)=e.comp (Lc a b)):d=e:=by
 obtain⟨l,m⟩:=g.qv h;ext f;obtain⟨c,rfl⟩:∃c,Lc a b c=f:=by rw[<-m];exact l.surjective f
 exact aE (λp=>p c) k
lemma An.A3{h:M->(H n->S)→L[Z]Z}(k:∀f,∃g∈𝓝 f,∃(b:Type)(_:j' b)(d e:b->M->Z),(∀a,dh n M<|d a)/\(∀a,dh n M<|e a)/\∀c∈g,h c=∑a,d a c•j n (dl<|e a) c):An h:=by intro f;obtain⟨g,l,b,_,d,e,m,p,q⟩:=k f;refine⟨g,l,j'.card b,λa=>d<|(zr b).symm a,λa=>e<|(zr b).symm a,λa=>m _,λa=>p _,λc r=>?_⟩;rw[q c r];exact((zr b).symm.sum_comp λa=>d a c•j n (dl<|e a) c).symm
lemma Ee[dH M][bc M]{J:M->((H n->S)→L[Z]Z)->(H n->S)→L[Z]Z}(G:∀k,∃b,KC b/\k∈b.source/\∀c∈b.source,J c=Jc b c){z:M->M->Z}(I:dZ n z):An (λc=>J c<|j n z c):=by
 refine An.A3 λk=>?_;obtain⟨b,l,K,L⟩:=G k;obtain⟨e,q,N,r⟩:=I k;have s:bF<|b.source∩e:=b.open_source.inter r.1;have u:k∈b.source∩e:=⟨K,N⟩;have Q:bF<|b.target∩b.symm⁻¹' e:=b.symm.isOpen_inter_preimage r.1;have A:f5 𝓘(Z,H n->S) 𝓘(Z,H n->S) ∞ b<|b.source∩e:=λc g=>(l.bW g.1).contMDiffWithinAt;let d:H n×H 2->(H n->S)→L[Z]Z:=λa=>(if a.2=0 then av else au).comp<|bP (R:=Z) (φ:=λ_:H n=>S) a.1;let p:H n×H 2->H n->S:=λa=>ah a.1<|if a.2=0 then 1 else t;have T:∀v:(H n->S)→L[Z]Z,v=∑a,v (p a)•d a:=by
  intro v;ext B;conv_lhs=>rw[j5 B]
  rw[kR];simp only[wR,ie,fx,gR,dT,aP,aZ,aW];refine ba d' λax _=>?_;simp[d,p];ring
 have V:∀a,f5 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ (λc=>aN (q∘b.symm) (b c)<|p a)<|b.source∩e:=by intro a;have x:be Z ∞ (λW=>aN (q∘b.symm) W<|p a)<|b.target∩b.symm⁻¹' e:=((((l.gz r).fderiv_of_isOpen Q (m:=∞)<|by simp).clm_comp es).neg).clm_apply es;exact(qZ.2 x).comp A λc g=>⟨b.map_source g.1,by rw[a_,b.left_inv g.1];exact g.2⟩
 have E:∀a,f5 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ (λc=>d a<|b c)<|b.source∩e:=λa=>(d a).contMDiff.comp_contMDiffOn A;choose F X Y usingλa=>lT s u<|V a;choose y aa ad usingλa=>lT s u<|E a;have ae:∀ᶠc in 𝓝 k,c∈b.source∩e/\(∀a,F a c=aN (q∘b.symm) (b c) (p a))/\∀a,y a=ᶠ[𝓝 c]λc=>d a<|b c:=I6 (s.mem_nhds u)<|(eventually_all.2 Y).and<|eventually_all.2 λa=>(ad a).eventuallyEq_nhds;refine⟨_,ae,H n×H 2,sA,F,y,X,aa,λc g=>?_⟩;obtain⟨h,x,ap⟩:=g;refine l.uo h.1 ?_;rw[L c h.1,wT l r h.2 h.1];have aq:∀a,(j n (dl<|y a) c).comp (Lc b c)=d a:=λa=>by
  rw[w4<|ap a,kG l (D:=dl λc=>d a<|b c) (U:=b.source∩e) (f:=λc=>d a<|b c) ⟨s,E a,λ_ _ _ _=>d'⟩ h h.1];have ar:((λc=>d a<|b c)∘b.symm)=ᶠ[𝓝 (b c)]d a:=by filter_upwards[b.open_target.mem_nhds (b.map_source h.1)]with ay as;simp[b.right_inv as]
  rw[ar.fderiv_eq];exact(d a).fderiv
 rw[T<|aN (q∘b.symm)<|b c];ext B;simp only[aD,gR,aZ,aW,x];refine ba d' λa _=>?_;rw[<-aq a];rfl
lemma mo{a:ac M (H n->S)}(k:KC a){B:M->M->Z}{l:ib M}{s:M->Z}(D:cm n B l s){E:Type}[j' E]{g h:E->M->Z}(F:∀b,dh n M<|g b)(p:∀b,dh n M<|h b)(K:∀c∈a.source,Jc a c (j n B c)=∑b,g b c•j n (dl<|h b) c){c:M}(L:c∈l)(q:c∈a.source)(u v:H n->S):dd (aN<|s∘a.symm) (a c) u v=(∑b,wg (j n (dl<|g b) c) (j n (dl<|h b) c)) (Lc a c u) (Lc a c v):=by
 have x:∀{d:M->Z},dh n M d->ao Z ∞ (d∘a.symm) (a c):=λy=>(k.gz<|fc y).contDiffAt<|(a.symm.isOpen_inter_preimage jJ).mem_nhds ⟨a.map_source q,c7 _⟩;have N:bF<|a.target∩a.symm⁻¹' l:=a.symm.isOpen_inter_preimage D.1;have Q:a c∈a.target∩a.symm⁻¹' l:=⟨a.map_source q,by rw[a_,a.left_inv q];exact L⟩;have R:aN (s∘a.symm)=ᶠ[𝓝 (a c)]λe=>∑b,(g b∘a.symm) e•w Z (h b∘a.symm) e:=by filter_upwards[N.mem_nhds Q]with e r;have z:=a.map_target r.1;have G:=wT k D r.2 z;rw[K _ z,a.right_inv r.1]at G;rw[<-G];ext f;simp only[aD,gR,aZ,bj];refine ba d' λb _=>?_;have I:=aE (λA=>A f)<|kG k (fc<|p b) (c7 _) z;simp only[aD,a.right_inv r.1]at I;rw[I]
 have T:∀b,a8 (λe=>(g b∘a.symm) e•w Z (h b∘a.symm) e) _<|a c:=λb=>((x<|F b).differentiableAt<|by simp).hasFDerivAt.smul<|(((x<|p b).fderiv_right (m:=1)<|by rw[qY];exact jl).differentiableAt<|by simp).hasFDerivAt;have U:=uD λb(_:b∈pC)=>T b;rw[ff,R.fderiv_eq,U.fderiv];simp only[gR,jN,<-f9];refine ba d' λb _=>?_;have J:∀{d:M->Z},dh n M d->∀f,j n (dl d) c (Lc a c f)=w Z (d∘a.symm) (a c) f:=λy f=>aE (λA=>A f)<|kG k (fc y) (c7 _) q;simp only[aP,aZ,rz,aW,pA,J (F b),J (p b)];rw[lu (x<|p b) u v];ring
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
structure bz(d:O)(X:Type*)[aj X]where
 pL:O
 aA:H pL->ac X (H d->S)
 jh:∀x:X,∃a,x∈(aA a).source
 zE:∀a c,t7 S (aA c∘(aA a).symm)<|(aA a).target∩(aA a).symm⁻¹' (aA c).source
variable{n:O}
lemma mM{a:Type*}[aj a][al (H n->S) a][aC 𝓘(S,H n->S) ω a][bc a]:∃g:bz n a,∀c,g.aA c∈bw (H n->S) a:=by
 obtain⟨b,-,h⟩:=gV.elim_nhds_subcover (λd:a=>(bq (H n->S) d).source) λd _=>vc _ d;refine⟨⟨b.card,λc=>bq _ (b.equivFin.symm c:a),λd=>?_,λc e=>?_⟩,λc=>a7 _ _⟩;.obtain⟨k,l,m⟩:=oe.1 (h<|c7 d);exact⟨b.equivFin ⟨k,l⟩,by simpa using m⟩
 have f:=(t6 ω 𝓘(S,H n->S)).compatible (a7 (H n->S) (b.equivFin.symm c:a))<|a7 (H n->S) (b.equivFin.symm e:a);rw[t6,CT]at f;have p:be S ω (bq (H n->S) (b.equivFin.symm e:a)∘(bq (H n->S) (b.equivFin.symm c:a)).symm) ((bq (H n->S) (b.equivFin.symm c:a)).symm≫ₕbq (H n->S) (b.equivFin.symm e:a)).source:=by simpa[G2]using f.1
 exact p.differentiableOn (by simp)
variable{M:Type*}[aj M][al (H n->S) M]
lemma KC.Fw{c:ac M (H n->S)}(e:KC c){z:H n->S}(f:z∈c.target)(u v:H n->S):pf c z (t•u) (t•v)=pf c z u v:=((e _<|a7 _<|c.symm z).2 z ⟨f,aL _ _⟩).1 u v
lemma KC.Al{c:ac M (H n->S)}(d:KC c){z:H n->S}(e:z∈c.target)(u:H n->S)(f:u≠0):0<pf c z u (t•u):=((d _<|a7 _<|c.symm z).2 z ⟨e,aL _ _⟩).2 u f
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{n:O}{M:Type}[aj M][al (H n->S) M][aC 𝓘(Z,H n->S) ∞ M]
lemma KC.zI{a:ac M (H n->S)}(c:KC a){b:M->Z}(d:fA 𝓘(Z,H n->S) 𝓘(Z,Z) ∞ b):be Z ∞ (b∘a.symm) a.target:=by simpa using c.gz (fc d)
def Jg(A:bz n M)(y:M):((H n->S)→L[Z]Z)->(H n->S)→L[Z]Z:=Jc (A.aA (A.jh y).choose) y
lemma oI{A:bz n M}(e:∀c,KC<|A.aA c){c:H A.pL}{y:M}(f:y∈(A.aA c).source):Jg A y=Jc (A.aA c) y:=by have d:=(A.jh y).choose_spec;have g:=(A.aA (A.jh y).choose).map_source d;have h:aT S (A.aA c∘(A.aA (A.jh y).choose).symm)<|A.aA (A.jh y).choose y:=(A.zE _ c).differentiableAt (iR g<|by rwa[(A.aA _).left_inv d]);funext a;rw[Jg,Jc,Jc,Dm (e _) (e c) d f h]
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{M:Type}[aj M][al (H 2->S) M]{A:bz 2 M}
def eO(A:bz 2 M)(f:M->M->Z)(g:M->Z):Prop:=∃(e:Type)(_:j' e)(c d:e->M->Z),(∀a,dh 2 M<|c a)/\(∀a,dh 2 M<|d a)/\(∀b,Jg A b (j 2 f b)=∑a,c a b•j 2 (dl<|d a) b)/\∀b,g b=∑a,br 2 (dl<|c a) (dl<|d a) b
def En[aI M](b:b9 M)(A:bz 2 M)(u v:M->Z):Z:=∫y,bd 2 (j 2 (dl u) y) (Jg A y<|j 2 (dl v) y)∂b
def bV(k:H 2×H 2):H 2->S:=ah k.1<|if k.2=0 then 1 else t
variable[aC 𝓘(Z,H 2->S) ∞ M]
lemma cH(e:∀d,KC<|A.aA d)(y:M):(∀a,Jg A y (Jg A y a)=-a)/\(∀a b,bd 2 (Jg A y a) (Jg A y b)=bd 2 a b)/\(∀a,a≠0->0<bd 2 a (Jg A y a))/\∀(s h:Z)a b,Jg A y (s•a+h•b)=s•Jg A y a+h•Jg A y b:=by obtain⟨d,f⟩:=A.jh y;rw[oI e f];refine⟨(e d).GF f,(e d).Fv f,λa k=>(e d).zH f k,λs h a b=>?_⟩;ext v;simp only[Jc,da,aD,aP,aZ,aW];ring
lemma oL(d:∀f,KC<|A.aA f)(y:M)(a b:(H 2->S)→L[Z]Z):bd 2 (Jg A y a) b=-bd 2 a (Jg A y b):=by have h:=(cH d y).2.1 a<|Jg A y b;rw[(cH d y).1]at h;rw[<-h,aB _<|-b,<-qo Z b,bv,aB b];ring
lemma vn(d:∀e,KC<|A.aA e)(y:M)(a b:(H 2->S)→L[Z]Z):bd 2 a (Jg A y b)=bd 2 b (Jg A y a):=by rw[aB,oL d,jr]
variable[dH M][bc M]
lemma eO.exists(e:∀a,KC<|A.aA a){f:M->M->Z}(g:dZ 2 f):∃h,eO A f h:=by
 have k:∀c,∃b,KC b/\c∈b.source/\∀d∈b.source,Jg A d=Jc b d:=λc=>by obtain⟨a,l⟩:=A.jh c;exact⟨A.aA a,e a,l,λd m=>oI e m⟩
 obtain⟨n,p,q,r,s,u,v⟩:=(Ee k g).B5;exact⟨_,n,p,q,r,s,u,v,λ_=>d'⟩
omit[dH M][bc M]in lemma eO.kA(c:ch 2 M){d:M->M->Z}{a:M->Z}(e:eO A d a):dh 2 M a:=by obtain⟨k,_,l,m,f,g,-,h⟩:=e;rw[dB h];exact G4 λb _=>dQ c (bU<|f b)<|bU<|g b
omit[dH M][bc M]in lemma eO.iv(l:∀m,KC<|A.aA m){e f D'':M->M->Z}{g h:M->Z}(n:eO A e g)(p:eO A f h)(c:Z)(q:∀a,j 2 D'' a=j 2 e a+c•j 2 f a):eO A D'' λa=>g a+c*h a:=by
 obtain⟨r,_,s,u,v,x,y,z⟩:=n;obtain⟨B,_,d,D,k,E,F,G⟩:=p;have I:∀b,dh 2 M λa=>c*d b a:=λb=>ec.mul<|k b;have J:∀b a,j 2 (dl λa=>c*d b a) a=c•j 2 (dl<|d b) a:=λb a=>by refine(((bU<|k b).af a).hasFDerivAt.const_mul c).congr_of_eventuallyEq (aw λK=>?_)|>.fderiv;simp only[dl];ring
 refine⟨r⊕B,sA,Sum.elim s λb a=>c*d b a,Sum.elim u D,Sum.rec v I,Sum.rec x E,λa=>?_,λa=>?_⟩;.have:=(cH l a).2.2.2 1 c (j 2 e a)<|j 2 f a;rw[gp,gp]at this;rw[q,this,y,F,o4,Io];simp only[Sum.elim_inl,Sum.elim_inr,tZ]
 change g a+c*h a=_;rw[z,G,o4,gn];simp only[Sum.elim_inl,Sum.elim_inr,br,J,bv]
variable[aI M][bN M]{μ:b9 M}[aK μ]
lemma aR{f:M->Z}(h:ai f):bH f μ:=h.integrable_of_hasCompactSupport<|bi _
lemma eO.xX(m:ch 2 M)(u:∀n∈bw (H 2->S) M,μ.restrict n.source=an n){d:M->M->Z}{p:M->Z}(v:eO A d p){c:M->Z}(e:dh 2 M c):∫a,c a*p a∂μ=-∫a,bd 2 (j 2 (dl c) a) (Jg A a<|j 2 d a)∂μ:=by
 obtain⟨E,_,g,h,k,l,x,y⟩:=v;have q:∀{r s:M->Z},dh 2 M r->dh 2 M s->ai (br 2 (dl r)<|dl s):=λz B=>(dQ m (bU z)<|bU B).continuous;have D:∀a,bd 2 (j 2 (dl c) a) (Jg A a<|j 2 d a)=∑b,g b a*br 2 (dl c) (dl<|h b) a:=λa=>by rw[x,aB];change-(y8<|j 2 (dl c) a) _=_;rw[wR,<-fs];refine ba d' λb _=>?_;rw[fx,aW,br,aB<|j 2 (dl c) a];change-(_*bd 2 _ _)=_;ring
 simp only[D,y,gn];rw[gc (f:=λb a=>c a*br 2 (dl<|g b) (dl<|h b) a) _ λb _=>aR<|e.continuous.mul<|q (k b)<|l b,gc (f:=λb a=>g b a*br 2 (dl c) (dl<|h b) a) _ λb _=>aR<|(k b).continuous.mul<|q e<|l b,<-fs];exact ba d' λb _=>kp m u (bU<|l b) (k b) e
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
lemma uL{p:ib (H 2->S)}{h:H 2×H 2->H 2×H 2->(H 2->S)->Z}(B:∀b d,be Z ∞ (h b d) p)(D:∀g∈p,∀c:H 2×H 2->Z,c≠0->0<∑b,∑d,h b d g*c b*c d){m:ib (H 2->S)}(u:m⊆p)(v:kf m):∃q>0,∃n≥0,∀g∈m,∀c:H 2×H 2->Z,q*∑b,c b^2<=∑b,∑d,h b d g*c b*c d/\∑b,∑d,h b d g*c b*c d<=n*∑b,c b^2:=by
 set r:={c:H 2×H 2->Z|∑b,c b^2=1};have x:kf r:=by refine(et (0:H 2×H 2->Z) 1).of_isClosed_subset (v7 (by fun_prop) ak) λc E=>?_;rw[nw,sH pG];intro b;have:=F_ (f:=λb=>c b^2) (λF _=>de _)<|pK b;rw[km,<-sq_le_one_iff_abs_le_one];exact this.trans E.le
 have y:eN (λl:(H 2->S)×(H 2×H 2->Z)=>∑b,∑d,h b d l.1*l.2 b*l.2 d)<|m×ˢr:=oi _ λb _=>oi _ λd _=>(((B b d).continuousOn.comp continuousOn_fst λl k=>u k.1).mul<|by fun_prop).mul (by fun_prop);obtain⟨q,G,I⟩:=(v.prod x).exists_forall_le' y (a:=0) λl k=>D _ (u k.1) _ λJ=>by have:∑b,l.2 b^2=1:=k.2;simp[J]at this
 obtain⟨n,K⟩:=(v.prod x).bddAbove_image y;refine⟨q,G,max n 0,Fb _ _,λg L c=>?_⟩;by_cases k:c=0;.simp[k]
 have s:0<∑b,c b^2:=by obtain⟨b,M⟩:=Hn.1 k;exact Finset.sum_pos' (λF _=>de _) ⟨b,pK _,by have:c b≠0:=M;positivity⟩
 set e:=√(∑b,c b^2);have z:e^2=∑b,c b^2:=u8 s.le;have Q:e≠0:=(Z.sqrt_pos.2 s).ne';have A:(g,λb=>c b/e)∈m×ˢr:=⟨L,by change∑b,(c b/e)^2=1;simp only[JJ,<-Finset.sum_div,z,kS s.ne']⟩;have N:∑b,∑d,h b d g*c b*c d=e^2*∑b,∑d,h b d g*(c b/e)*(c d/e):=by simp only[gn];exact ba d' λb _=>ba d' λd _=>by field_simp
 have R:=I _ A;have T:=(K<|mN _ A).trans<|Gn n 0;rw[N,<-z];exact⟨by nlinarith[de e],by nlinarith[de e]⟩
def lV(k:H 2×H 2):(H 2->S)→L[Z]Z:=(if k.2=0 then av else au).comp<|bP (R:=Z) (φ:=λ_:H 2=>S) k.1
lemma FY(a:(H 2->S)→L[Z]Z):a=∑k,a (bV k)•lV k:=by
 ext v;conv_lhs=>rw[j5 v]
 rw[kR];simp[lV,bV];ring
lemma GY(a b:H 2×H 2):lV a (bV b)=if a=b then 1 else 0:=by obtain⟨c,d⟩:=a;obtain⟨e,f⟩:=b;fin_cases c<;>fin_cases d<;>fin_cases e<;>fin_cases f<;>simp[lV,bV]
lemma rK{c:Type*}[j' c](b:(H 2->S)→L[Z]Z)(d:c->Z)(e:c->(H 2->S)→L[Z]Z):bd 2 b (∑a,d a•e a)=∑a,d a*bd 2 b (e a):=by rw[aB];change-(y8 b) _=_;rw[wR,<-fs];refine ba d' λa _=>?_;rw[fx,aW,aB b,JK];rfl
variable{M:Type}[aj M][al (H 2->S) M]{A:bz 2 M}[aC 𝓘(Z,H 2->S) ∞ M]
lemma w6(f:∀m,KC<|A.aA m)(d:M){g:Type*}[j' g](h e:g->Z)(c:g->(H 2->S)→L[Z]Z):bd 2 (∑b,h b•c b) (Jg A d<|∑a,e a•c a)=∑b,∑a,bd 2 (c b) (Jg A d<|c a)*h b*e a:=by
 have l:∀k(e:g->Z),bd 2 k (Jg A d<|∑a,e a•c a)=∑a,e a*bd 2 k (Jg A d<|c a):=λk e=>by rw[<-jr<|bd 2 _ _,<-oL f,rK,<-fs];exact ba d' λb _=>by rw[oL f];ring
 have n:∀a,bd 2 (∑b,h b•c b) (Jg A d<|c a)=∑b,h b*bd 2 (c b) (Jg A d<|c a):=λa=>by rw[vn f,l];exact ba d' λb _=>by rw[vn f]
 simp only[l,n,gn];rw[uC];exact ba d' λb _=>ba d' λa _=>by ring
variable[dH M][bc M]
lemma tn(B:ch 2 M)(l:∀K,KC<|A.aA K){a:ac M (H 2->S)}(m:a∈bw (H 2->S) M):∃n:H 2×H 2->H 2×H 2->(H 2->S)->Z,(∀d b,be Z ∞ (n d b) a.target)/\(∀d b,∀e∈a.target,n d b e=n b d e)/\(∀e∈a.target,∀u:H 2×H 2->Z,u≠0->0<∑d,∑b,n d b e*u d*u b)/\∀v f,dh 2 M v->dh 2 M f->∀c∈a.source,bd 2 (j 2 (dl v) c) (Jg A c<|j 2 (dl f) c)=∑d,∑b,n d b (a c)*w Z (v∘a.symm) (a c) (bV d)*w Z (f∘a.symm) (a c) (bV b):=by
 let g:M->(H 2->S)→L[Z](H 2->S):=λc=>w Z (a∘(bq (H 2->S) c).symm)<|bq (H 2->S) c c;have L:∀(h:(H 2->S)→L[Z]Z)c,h.comp (g c)=∑b,h (bV b)•(lV b).comp (g c):=λh c=>by
  conv_lhs=>rw[FY h]
  ext f;simp
 refine⟨λd b e=>bd 2 ((lV d).comp<|g<|a.symm e)<|Jg A (a.symm e)<|(lV b).comp<|g<|a.symm e,λd b e p=>?_,λd b e _=>vn l _ _ _,λe p u N=>?_,λv f Q x c k=>?_⟩
 .have k:=a.map_target p;have R:f5 𝓘(Z,H 2->S) 𝓘(Z,H 2->S) ∞ a a.source:=fY<|c_ m;have E:∀b,f5 𝓘(Z,H 2->S) 𝓘(Z,Z) ∞ (λc=>lV b<|a c) a.source:=λb=>(lV b).contMDiff.comp_contMDiffOn R;choose F G T usingλb=>lT a.open_source k<|E b;have I:∀b,∀ᶠc in 𝓝 (a.symm e),j 2 (dl<|F b) c=(lV b).comp (g c):=λb=>by
   filter_upwards[(T b).eventuallyEq_nhds,a.open_source.mem_nhds k]with c y q;rw[w4 y,jj (D:=dl λc=>lV b<|a c) ⟨a.open_source,E b,λ_ _ _ _=>d'⟩ m q q];have U:((λc=>lV b<|a c)∘a.symm)=ᶠ[𝓝 (a c)]lV b:=by filter_upwards[a.open_target.mem_nhds (a.map_source q)]with r z;simp[a.right_inv z]
   rw[U.fderiv_eq,(lV b).fderiv]
  obtain⟨aq,ar,_,V,W,X,Y,aa,-⟩:=eO.exists l (bU<|G b);have ad:dh 2 M λc=>∑s,V s c*br 2 (dl<|F d) (dl<|W s) c:=G4 λs _=>(X s).mul<|dQ B (bU<|G d)<|bU<|Y s;refine((((fc ad).bu m).2.contDiffAt<|by rw[vd,Gm];exact a.open_target.mem_nhds p).congr_of_eventuallyEq ?_).contDiffWithinAt;filter_upwards[(a.continuousAt_symm p).eventually ((I d).and<|I b)]with r⟨y,q⟩;rw[<-y,<-q,aa,rK];rfl
 .have k:=a.map_target p;have ae:ed<|g<|a.symm e:=j4 (B _ (a7 _<|a.symm e) a m _ (gK _ _)<|by rwa[(bq _ _).left_inv<|aL _ _]);rw[<-w6 l];refine(cH l _).2.2.1 _ λap=>N<|dB λd=>?_;obtain⟨f,x⟩:=ae (bV d);have:=aE (λh=>h f) ap;simpa[x,GY]using this
 have J:∀{r},dh 2 M r->j 2 (dl r) c=∑b,w Z (r∘a.symm) (a c) (bV b)•(lV b).comp (g c):=λz=>by rw[jj (fc z) m k<|c7 _];exact L _ c
 rw[J Q,J x,w6 l];simp only[a.left_inv k]
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff
section Fr
open scoped Convolution
open ContinuousLinearMap(lsmul)
variable{V:Type*}[dK V][gJ Z V][oh Z V][MeasureSpace V][bN V][(b8:b9 V).IsAddHaarMeasure]{a d f g r b c:V->Z}
abbrev gZ(g:V->Z):=aG Z ∞ g/\cj g
abbrev kL(b:V->Z)(e:V):=b e+‖e‖*‖w Z b e‖
abbrev tB(a:V->Z)(v k:V)(s:V->Z)(y:V):=w Z (λz=>a z*w Z s z k) y v
lemma nl(h:gZ g)(v:V):gZ λy=>w Z g y v:=⟨(h.1.fderiv_right<|by simp).clm_apply az,(h.2.fderiv Z).comp_left (g:=λl:V→L[Z]Z=>l v) d'⟩
lemma oo(h:gZ f)(k:gZ g):gZ λx=>f x*g x:=⟨h.1.mul k.1,h.2.mul_right⟩
lemma yY(h:gZ b)(k:LocallyIntegrable f)(l:cj f):gZ<|b⋆f:=⟨h.2.contDiff_convolution_left _ h.1 k,h.2.convolution _ l⟩
lemma Bh(h:ai g/\cj g):bH g/\kg g 2:=⟨h.1.integrable_of_hasCompactSupport h.2,h.1.memLp_of_hasCompactSupport h.2⟩
lemma kK(h:gZ g):bH g/\kg g 2:=Bh ⟨h.1.continuous,h.2⟩
lemma FT(h:gZ b):ai (kL b)/\cj (kL b):=⟨h.1.continuous.add<|mJ.mul (h.1.continuous_fderiv<|by simp).norm,h.2.add (h.2.fderiv Z).norm.mul_left⟩
lemma FS(x:V):g x*(c⋆f) x=∫h,c h*(g x*f (x-h)):=by rw[xO,<-aH];congr;ext;simp;ring
lemma Bi(k:bH c)(q:∀h,0<=c h)(m:kg f 2)(s:kg g 2):bH (λe:V×V=>c e.2*(g e.1*f (e.1-e.2)))/\∫h,g h*(c⋆f) h<=(∫l,c l)*((∫h,g h^2)+∫h,f h^2)/2:=by
 have n:bH (λe:V×V=>c e.2*f (e.1-e.2)^2):=k.convolution_integrand (Ho Z Z) m.integrable_sq;have u:=s.integrable_sq.mul_prod k;have v(e:V×V):|c e.2*(g e.1*f (e.1-e.2))|<=(c e.2*f (e.1-e.2)^2+g e.1^2*c e.2)/2:=by rw[js,pE<|q _,js,<-AL<|f _,<-AL<|g _];nlinarith[fZ (q e.2) (de<||g e.1|-|f (e.1-e.2)|)]
 have x:=(n.add u).div_const 2;have p:=x.mono' (((k.1.convolution_integrand (Ho Z Z) m.1).mul s.1.comp_fst).congr<|.of_forall λe=>by simp;ring)<|.of_forall v;have y:∫h,∫l,c l*f (h-l)^2=_:=integral_convolution (Ho Z Z) k m.integrable_sq;simp_rw[FS];refine⟨p,(integral_prod _ p).symm.trans_le<|(u_ p x λe=>(kw _).trans<|v e).trans_eq ?_⟩;simp only[cP];rw[integral_div,ct n u,iW,integral_prod _ n,J2 (g .^2) c,y];simp;ring
lemma HL(k:bH b)(l:∀x,0<=b x)(p:∀x,b (-x)=b x)(m:kg f 2)(n:kg g 2):∫x,g x*(b⋆f) x=∫x,f x*(b⋆g) x:=by simp_rw[FS];rw[Ip (f:=λx h=>b h*(g x*f (x-h))) (Bi k l m n).1,Ip (f:=λx h=>b h*(f x*g (x-h))) (Bi k l n m).1,<-integral_neg_eq_self];congr;ext h;rw[<-integral_sub_right_eq_self _ h];simp[p,og]
lemma FU(h:bH b)(k:∀e,0<=b e)(l:∫e,b e=1)(m:kg f 2)(n:kg (b⋆f) 2):∫e,(b⋆f) e^2<=∫e,f e^2:=by have p:=(Bi h k m n).2;simp_rw[<-sq,l]at p;linarith
lemma Bj(m:gZ b)(e:gZ g)(x v:V):w Z (b⋆g) x v=(b⋆λy=>w Z g y v) x/\w Z (b⋆g) x v=((λy=>w Z b y v)⋆g) x:=by
 have n(f g:V->Z):f⋆g=g⋆f:=by rw[<-convolution_flip];congr;ext;simp
 have k{b g:V->Z}(m:gZ b)(e:gZ g):w Z (b⋆g) x v=(b⋆λy=>w Z g y v) x:=by have a:=(kK m).1.locallyIntegrable;rw[(e.2.hasFDerivAt_convolution_right (Ho Z Z) a (e.1.of_le<|by simp) x).fderiv,convolution_precompR_apply _ a (e.2.fderiv Z)<|e.1.continuous_fderiv<|by simp]
 exact⟨k m e,by rw[n,k e m,n]⟩
lemma HO(v:gZ a)(z:gZ d)(m n:V):∃Q:Z,0<=Q/\∀b p q:V->Z,gZ b->(∀e,0<=b e)->gZ p->ai q->(∀e,|p e|<=q e)->(∀e,|w Z p e m|<=q e)->(∀e,|w Z p e n|<=q e)->∀e,|d e*(b⋆tB a m n p) e-tB a m n (λk=>d k*(b⋆p) k) e|<=Q*(kL b⋆q) e:=by
 have A{g:V->Z}(s:gZ g):∃B,0<=B/\∀e,|g e|<=B:=by obtain⟨B,D⟩:=s.2.exists_bound_of_continuous s.1.continuous;exact⟨B,(b5 _).trans<|D 0,D⟩
 have E:=oo v<|nl z n;have I:=oo v z;obtain⟨ap,aq,ar⟩:=A z;obtain⟨as,ax,ay⟩:=A (nl E m);obtain⟨aM,aQ,aS⟩:=A E;obtain⟨aY,a0,a1⟩:=A (nl I m);obtain⟨x,a2⟩:=v.1.lipschitzWith_of_hasCompactSupport v.2 (by simp);refine⟨ap*(x*‖m‖)+as+aM+aY,by positivity,λb p q u R y a3 T a4 U e=>?_⟩;have W:=FT u;have X(J:V->Z)(K:Z)(D:∀h,|J h|<=K*(kL b h*q (e-h))):|∫h,J h|<=K*(kL b⋆q) e:=by rw[xO,<-aH];exact norm_integral_le_of_norm_le (f:=J) ((W.2.convolutionExists_left_of_continuous_right (Ho Z Z) W.1.locallyIntegrable a3 e).const_mul K)<|.of_forall D
 have L(g:V->Z)(s:∀e,|g e|<=q e):|(b⋆g) e|<=1*(kL b⋆q) e:=X _ 1 λh=>by have:=R h;simp only[Iq,aW,js,pE this,fW];exact oZ (Fc<|by positivity) (s _) (fB _) (by positivity)
 have F:=yY u (kK y).1.locallyIntegrable y.2;have G:=nl y n;have Y:=dB λl=>(Bj u y l n).1;have aa:=nl u m;have ad{g:V->Z}(s:gZ g):=aa.2.convolutionExists_left_of_continuous_right (Ho Z Z) (kK aa).1.locallyIntegrable s.1.continuous e;have a':|((λk=>w Z b k m)⋆λk=>a k*w Z p k n) e-a e*((λk=>w Z b k m)⋆λk=>w Z p k n) e|<=x*‖m‖*(kL b⋆q) e:=by
  rw[xO,xO,<-aH,<-ik (ad<|oo v G)<|(ad G).const_mul _];refine X _ _ λh=>?_;have M:|a (e-h)-a e|<=x*‖h‖:=by simpa[kQ]using a2.dist_le_mul (e-h) e
  have:=(fB _).trans<|T<|e-h;calc _=|w Z b h m| *|a (e-h)-a e| *|w Z p (e-h) n|:=by rw[<-js,<-js];congr 1;simp;ring
   _<=(‖w Z b h‖*‖m‖)*(x*‖h‖)*q (e-h):=by gcongr;exacts[(w Z b h).le_opNorm m,U _]
   _=x*‖m‖*(‖h‖*‖w Z b h‖*q (e-h)):=by ring
   _<=_:=by gcongr;exact Ga<|R h
 have N{f g:V->Z}(bb:gZ f)(s:gZ g)(l k:V):w Z (λe=>f e*g e) l k=f l*w Z g l k+g l*w Z f l k:=by simp[I7 (bb.1.differentiable (by simp) l) (s.1.differentiable (by simp) l)]
 have M:=Bj u (oo v G) e m;have ae:=Y▸nl F n;have bf:(λl=>a l*w Z (λk=>d k*(b⋆p) k) l n)=λl=>a l*d l*(b⋆λk=>w Z p k n) l+a l*w Z d l n*(b⋆p) l:=by ext l;rw[N z F,<-Y];ring
 rw[M.1.symm.trans M.2,tB,bf,C9 ((oo I ae).1.differentiable (by simp) e)<|(oo E F).1.differentiable (by simp) e,AK,N I ae,N E F,(Bj u y e m).1,(Bj u G e m).2];have bh:=oZ (ar e) a' (fB _) aq;have bl:=oZ (ay e) (L _ T) (fB _) ax;have bm:=oZ (aS e) (L _ a4) (fB _) aQ;have bo:=oZ (a1 e) (L _ U) (fB _) a0;rw[<-js]at bh bl bm bo;rw[sy]at*;constructor<;>linarith
lemma HM:∃s:Z,∀h>0,∃k:zo (0:V),k.rIn=h/\k.rOut=2*h/\∫e,kL (k.normed b8) e<=s:=by
 let l:zo (0:V):=⟨1,2,pF,one_lt_two⟩;refine⟨(∫e,l e)⁻¹*∫e,kL l e,λh m=>⟨⟨h,2*h,m,by linarith⟩,d',d',le_of_eq ?_⟩⟩;set k:zo (0:V):=⟨h,2*h,m,by linarith⟩;have p:(k:V->Z)=λn=>l<|h⁻¹•n:=by ext;simp[zo.apply,k,l,m.ne']
 have u:k.normed b8=(∫e,k e)⁻¹•λn=>l<|h⁻¹•n:=by ext;rw[zo.normed_def,p];simp[I8]
 have v:=k.integral_pos (μ:=b8);have x e:kL (k.normed b8) e=(∫e,k e)⁻¹*kL l (h⁻¹•e):=by rw[kL,u,fderiv_const_smul_field,di,di,fderiv_comp_smul];simp only[kL,EU,aW,I9,xP v.le,xP m.le];ring
 have q(g:V->Z):=Measure.integral_comp_smul_of_nonneg b8 g h⁻¹ (hR:=by positivity);have:=l.integral_pos (μ:=b8);simp_rw[x,aH];rw[q<|kL l,p,q,aW,aW];field_simp
lemma HP{s:O->V->Z}(k:∀n,kg (s n) 2)(h:kg f 2)(l:∀n,∫x,s n x^2<=∫x,f x^2)(y:∀ᵐx,ja (s . x) so (𝓝<|f x)):ja (λn=>∫x,(s n x-f x)^2) so<|𝓝 0:=by
 have m n:bH λx=>(s n x+f x)^2:=((k n).add h).integrable_sq;have z n:bH λx=>(s n x-f x)^2:=((k n).sub h).integrable_sq;have p(g:V->Z):0<=∫x,g x^2:=ir λ_=>de _;have q{g:V->Z}(e:bH λx=>g x^2):=Bw e<|.of_forall λ_=>de _;have u:b7 (∫x,(2*f x)^2)<=liminf (λn=>b7<|∫x,(s n x+f x)^2) so:=by simp_rw[λn=>q<|m n,q (h.const_mul 2).integrable_sq];refine(lintegral_mono_ae<|y.mono λx A=>(Tendsto.liminf_eq ?_).ge).trans<|lintegral_liminf_le' λn=>(m n).1.aemeasurable.ennreal_ofReal;rw[uA];exact qm.tendsto_ofReal<|(A.add_const _).pow 2
 simp_rw[l8,aH]at u;refine tendsto_order.2 ⟨λD l=>.of_forall λn=>l.trans_le<|p _,λv E=>?_⟩;have B:∀ᶠn in so,4*(∫x,f x^2)-v<∫x,(s n x+f x)^2:=by
  rcases lt_or_ge (4*(∫x,f x^2)-v) 0 with e|e;.exact .of_forall λn=>e.trans_le<|p _
  exact(eventually_lt_of_lt_liminf<|((qm.ofReal_lt_ofReal_iff<|by linarith).2<|by linarith).trans_le u).mono λn=>(qm.ofReal_lt_ofReal_iff_of_nonneg e).1
 refine B.mono λn F=>?_;have:=bA (μ:=b8)<|.of_forall λx=>(by ring:(s n x-f x)^2+(s n x+f x)^2=2*s n x^2+2*f x^2);rw[ct (z n)<|m n,ct ((k n).integrable_sq.const_mul 2)<|h.integrable_sq.const_mul 2,aH,aH]at this;linarith[l n]
lemma HN{q:Type*}[j' q](k:q->V){u:q×q->V->Z}(T:∀e,gZ<|u e)(as:gZ d)(U:kg r 2)(F:kg f 2)(a4:cj f)(a':∀v,f v=d v*r v)(bb:∀x,gZ x->dJ x⊆dJ d->∫s,r s*∑e,tB (u e) (k e.1) (k e.2) x s=0){z:Z}(bf:0<z)(G:Z):∃bh:Z,∀b:V->Z,gZ b->(∀h,0<=b h)->(∀h,b (-h)=b h)->∫h,b h=1->∫W,kL b W<=G->(∀s,(∀X:q->Z,z*∑l,X l^2<=∑e:q×q,X e.1*(u e s*X e.2))\/w Z (b⋆f) s=0)->∫s,∑l,w Z (b⋆f) s (k l)^2<=bh:=by
 choose A bl bm usingλe:q×q=>HO (T e) as (k e.1)<|k e.2;have Y(g:V->Z):0<=∫h,g h^2:=ir λ_=>de _;have bo:=Y r;have bp:=Y f;set I:=∫h,f h^2;set ax:=∫h,r h^2;have br:0<=∑e,A e:=Hp λe _=>bl e;obtain⟨B,ay⟩:∃B,B=(∑e,A e)*|G|:=⟨_,d'⟩;have bB:0<=B:=ay▸by positivity
 obtain⟨D,aM,bC⟩:=exists_pos_mul_lt bf B;refine⟨B*ax/(z*D)+I,λb y J bD bM bV bX=>?_⟩;have aQ:=(kK y).1;have m:=yY y (F.locallyIntegrable<|by simp) a4;have ce:_<=I:=FU aQ J bM F (kK m).2;have b1{g:V->Z}:=HL (g:=g) aQ J bD F;generalize b⋆f=n at*;set K:=∫s,∑l,w Z n s (k l)^2;have aa h:0<=∑l,w Z n h (k l)^2:=Hp λ_ _=>de _;have b2:0<=K:=ir aa;have aS:=zs (μ:=b8) .univ λl _=>(kK<|nl m<|k l).2.integrable_sq;obtain⟨p,E⟩:∃p,p=λh=>√(n h^2+∑l,w Z n h (k l)^2):=⟨_,d'⟩;have L:ai p/\cj p:=⟨E▸((m.1.continuous.pow 2).add<|gL _ λl _=>(nl m _).1.continuous.pow 2).sqrt,.intro m.2 λh aY=>by simp[E,fO aY,jC Z aY]⟩;have b3 h:|n h|<=p h:=E▸IQ (Fc<|aa h);have a0 l h:|w Z n h (k l)|<=p h:=E▸IQ ((F_ (f:=λl=>w Z n h (k l)^2) (λ_ _=>de _)<|pK l).trans<|Ga<|de _);have cf:∫h,p h^2<=I+K:=by simp_rw[E,λh=>u8<|Hq (de<|n h)<|aa h];rw[ct (kK m).2.integrable_sq aS];gcongr
 have M:=FT y;have ad:=(Bi (Bh M).1 (λW=>Hq (J W)<|by positivity) ((Bh L).2.const_smul D) U.abs).2;rw[convolution_smul]at ad;simp only[di,aW,Pi.abs_apply,AL,l8,Jq _ D,aH]at ad;have b4:bH λh=>|r h| *(kL b⋆p) h:=U.abs.integrable_mul (Bh ⟨M.2.continuous_convolution_left _ M.1 L.1.locallyIntegrable,M.2.convolution _ L.2⟩).2;set ae:=∫h,|r h| *(kL b⋆p) h;have ap:=oo as<|yY y (kK m).1.locallyIntegrable m.2;have N:=bb _ ap sE;have a1 e:=bm e b n p y J m L.1 b3 (a0 e.1)<|a0 e.2;generalize(λv=>d v*(b⋆n) v)=x at ap N a1;have Q e:=oo (T e)<|nl m<|k e.2;have aq e:=(kK<|oo (nl m<|k e.1)<|Q e).1;have ar e:bH λh=>r h*tB (u e) (k e.1) (k e.2) x h:=U.integrable_mul (kK<|nl (oo (T e)<|nl ap _) _).2;have b' e:∫h,w Z n h (k e.1)*(u e h*w Z n h (k e.2))<=A e*ae-∫h,r h*tB (u e) (k e.1) (k e.2) x h:=by
  have R:=nl (Q e)<|k e.1;have cg:=qS (μ:=b8) (aq e) (kK<|oo m R).1 (kK<|oo m<|Q e).1 (λh _=>m.1.differentiable (by simp) h) λh _=>(Q e).1.differentiable (by simp) h;have l:=b1 (kK R).2;simp_rw[og _<|n _]at l;have a2:bH λh=>f h*(b⋆tB (u e) (k e.1) (k e.2) n) h:=F.integrable_mul (kK<|yY y (kK R).1.locallyIntegrable R.2).2;have a3:=u_ ((ar e).sub a2) (b4.const_mul<|A e) λh=>by have:=cA (a1 e h)<|fB<|r h;rw[<-js,sy]at this;simp only[a',iC];linarith
  simp only[iC]at a3;rw[ik (ar e) a2,aH]at a3;linarith
 have ca:z*K<=(∑e,A e)*ae:=by simp_rw[gn]at N;rw[gc _ λe _=>ar e]at N;have:=(u_ (aS.const_mul z) (zs _ λe _=>aq e) λh=>(bX h).elim (. _) λcb=>by simp[cb]).trans<|(gc _ λe _=>aq e).trans_le<|Finset.sum_le_sum λe _=>b' e;rwa[f9,N,fJ,aH,<-vY]at this
 have cc:D*ae<=|G| *(ax+D^2*(I+K))/2:=ad.trans (by have:=Y p;gcongr;exact bV.trans<|kw G);rw[<-sub_le_iff_le_add,xQ<|by positivity];have:=cA cc br;have:=fZ bB bo;have:=cA ca aM.le;have:=gW bC.le<|fZ aM.le<|Hq bp b2;subst ay;linarith
end Fr
lemma Bk{s:Type}[j' s](u:s->H 2->S){p:ib (H 2->S)}(J:bF p){h:s->s->(H 2->S)->Z}(ay:∀d e,be Z ∞ (h d e) p)(bp:∀d e,∀c∈p,h d e c=h e d c)(aM:∀f⊆p,kf f->∃W>0,∀c∈f,∀y:s->Z,W*∑d,y d^2<=∑d,∑e,h d e c*y d*y e){r:(H 2->S)->Z}(aQ:∀f⊆p,kf f->kg r 2 (b8.restrict f))(aS:∀k:(H 2->S)->Z,aG Z ∞ k->cj k->dJ k⊆p->∫c,r c*∑d,∑e,w Z (λb=>h d e b*w Z k b (u e)) c (u d)=0){g:(H 2->S)->Z}(X:aG Z ∞ g)(v:cj g)(L:dJ g⊆p):∃f⊆p,kf f/\∃(M:Z)(D:O->(H 2->S)->Z),(∀a,aG Z ∞<|D a)/\(∀a,dJ (D a)⊆f)/\(∀a,∫c,∑d,w Z (D a) c (u d)^2<=M)/\ja (λa=>∫c,(D a c-g c*r c)^2) so (𝓝 0):=by
 obtain⟨f,z,Y,N⟩:=Fd v J L;obtain⟨aY,aa,a0,a1⟩:=Fd z J N;obtain⟨A,E,a2,-⟩:=exists_contMDiffMap_one_nhds_of_subset_interior (n:=⊤) (modelWithCornersSelf Z<|H 2->S) z.isClosed a0;replace E q(Q:q∈f):A q=1:=E.self_of_nhdsSet q Q;obtain⟨W,a3,a4⟩:=aM f N z;obtain⟨F,br,a'⟩:=v.isCompact.exists_cthickening_subset_open u6 Y;have bb(G:s×s):gZ λb=>A b*h G.1 G.2 b:=have l q(Q:q∉aY):A q*h G.1 G.2 q=0:=by rw[a2 q Q,iS]
 ⟨contDiff_of_contDiffOn_union_of_isOpen (A.contMDiff.contDiff.contDiffOn.mul<|ay _ _) (es.congr l) (compl_subset_iff_union.1<|compl_subset_compl.2 a1) J aa.isClosed.isOpen_compl,.intro aa l⟩;have ad:=(memLp_indicator_iff_restrict (sk g).measurableSet).2<|aQ _ L v;have ae b:g b*r b=g b*(dJ g).indicator r b:=by
  by_cases B:b∈dJ g;.rw[gk B]
  simp[fO B]
 have I:kg (λb=>g b*r b) 2:=by simp_rw[ae];exact ad.mul'<|X.continuous.memLp_top_of_hasCompactSupport v _
 have ap:cj λb=>g b*r b:=v.mul_right;have aq:=I.locallyIntegrable (by simp);obtain⟨bf,bh⟩:=HM (V:=H 2->S);obtain⟨M,bl⟩:=HN u bb ⟨X,v⟩ ad I ap ae (λk ar R=>by
  rw[<-aS k ar.1 ar.2<|R.trans L];have l d e:(λb=>A b*h d e b*w Z k b (u e))=λb=>h d e b*w Z k b (u e):=by
   ext b;by_cases B:b∈dJ k;.rw[E b<|mH<|Y<|R B,fW]
   simp[jC Z B]
  congr;ext c;simp only[tB,l,kR];by_cases x:c∈dJ g;.rw[gk x]
  have l d e:w Z (λb=>h d e b*w Z k b (u e)) c=0:=jC Z λl=>x<|R<|BI Z _<|rQ l;simp[l]) a3 bf;choose m bm T bo usingλa:O=>bh (F/2/(a+1)) (by positivity);have as a:gZ<|(m a).normed b8:=⟨(m a).contDiff_normed,(m a).hasCompactSupport_normed⟩;have U a:=yY (as a) aq ap;have ax a:dJ (convolution ((m a).normed b8) (λb=>g b*r b)<|.lsmul Z Z)⊆f:=by refine u5 ((support_convolution_subset _).trans<|(add_subset_add ?_<|sE.trans' C8).trans<|(ball_add_zero _ _).trans_subset<|(Metric.thickening_subset_cthickening _ _).trans<|a'.trans mH) z.isClosed;rw[zo.support_normed_eq,T];have:F/2/(a+1)<=F/2:=div_le_self (by positivity) (by simp);exact iJ (by linarith)
 refine⟨f,N,z,M,_,λa=>(U a).1,ax,λa=>bl _ (as a) (m a).nonneg_normed (m a).normed_neg (m a).integral_normed (bo a) λc=>?_,HP (λa=>(kK<|U a).2) I (λa=>FU (m a).integrable_normed (m a).nonneg_normed (m a).integral_normed I (kK<|U a).2)<|zo.ae_convolution_tendsto_right_of_locallyIntegrable (K:=2) ?_ (.of_forall λa=>by rw[bm,T]) aq⟩
 .by_cases x:c∈f;.exact .inl λy=>by simpa[kR,E c x,og,Jq]using a4 c x y
  .exact .inr<|jC Z λl=>x<|ax a l
 have:=(vZ (𝕜:=Z)).const_mul F;rw[fI]at this;exact this.congr λa=>by rw[T];field_simp
open Real in lemma HS:∃e b q h:Z->Z,aG Z ∞ e/\aG Z ∞ h/\(∀a,bY e (b a) a/\bY b (q a) a/\4*a*q a+8*b a=h a)/\(∀a≥1,e a=-a⁻¹/\h a=0)/\(∀a≥0,0<=h a)/\∃a≥0,h a≠0:=by
 let c:=fb;have m:d8 Z c:=dt.differentiable (n:=∞) (by simp);let b:=λa=>c a/a^2;have k:aG Z ∞ b:=by have:=@Jr.contDiff ⊤;refine(dB λa=>?_:b=_)▸(Jr.contDiff_polynomial_eval_inv_mul<|.X^2).div (g:=λa=>Jr a+Jr (1-a)) (by fun_prop) λa=>(Js a).ne';simp[b,c,fb];ring
 have e:=λa=>(k.continuous.integral_hasStrictDerivAt 1 a).hasDerivAt.const_add<|-1;have l:∀a,4*a*dU b a+8*b a=4/a*dU c a:=λa=>by
  rcases I_ a 0 with rfl|d;.simp[b]
  rw[show dU b a=_ from((m a).hasDerivAt.div (Jd 2 a)<|v8 2 d).deriv];simp only[b];field_simp;push_cast;ring
 refine⟨_,b,_,_,it.2 ⟨λa=>(e a).differentiableAt,by rwa[dB λa=>(e a).deriv]⟩,?_,λa=>⟨e a,(k.differentiable (by simp) a).hasDerivAt,l a⟩,λa d=>⟨?_,?_⟩,λa d=>fZ (by positivity) Jt.deriv_nonneg,?_⟩;.have:=(it.1 k).2;rw[<-dB l];fun_prop
 .rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=λa=>-a⁻¹) (λr p=>?_)<|k.continuous.intervalIntegrable _ _];.simp
  have p:=(uIcc_of_le d▸p).1;exact(hasDerivAt_inv<|by linarith).neg.congr_deriv (by simp[b,c,dp p])
 .have:IsLocalMax c a:=.of_forall λr=>by simp[c,dp d,je]
  simp[this.deriv_eq_zero]
 obtain⟨a,d,l⟩:=exists_deriv_eq_slope c pF m.continuous.continuousOn m.differentiableOn;exact⟨a,d.1.le,by simp[l,c,d.1.ne']⟩
def i9(a:H 2->S):=‖a 0‖^2+‖a 1‖^2
lemma F6:aG Z ∞ i9:=((bE Z S 0).norm_sq Z).add<|(bE Z S 1).norm_sq Z
lemma HT{e:(H 2->S)->Z}(r:aG Z ∞ e){n h p:Z->Z}(v:∀f,bY n (h f) f)(x:∀f,bY h (p f) f)(c a:H 2->S)(y:∀a,e a=n (i9<|c-a)):∑k,(w Z (w Z e) a (ah k 1) (ah k 1)+w Z (w Z e) a (ah k t) (ah k t))=4*i9 (c-a)*p (i9<|c-a)+8*h (i9<|c-a):=by
 have l:∀d g,(∀b:Z,i9 (c-(a+b•d))=i9 (c-a)+2*g*b+b^2)->w Z (w Z e) a d d=4*g^2*p (i9<|c-a)+2*h (i9<|c-a):=λd g z=>by have q:=eo (𝕜:=Z);have s:=λb=>((q b).smul_const d).const_add a;have u:=λb=>(((q b).const_mul<|2*g).const_add<|i9<|c-a).add<|Jd 2 b;have:=((((r.fderiv_right (m:=∞) E_).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0<|s 0).clm_apply<|o3 0 d).unique ((((x _).comp 0<|u 0).mul<|((q 0).const_mul 2).const_add<|2*g).congr_of_eventuallyEq<|.of_forall λb=>by simpa using((r.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt b<|s b).unique (((v _).comp b<|u b).congr_of_eventuallyEq<|.of_forall λb=>(y _).trans<|aE n<|z b));simp at this;rw[this];ring
 rw[dT,l _ (-(c-a) 0).re,l _ (-(c-a) 0).im,l _ (-(c-a) 1).re,l _ (-(c-a) 1).im];on_goal 1=>simp only[i9,H1,fj,qr,Ir]
 all_goals
  try intro b
  try simp[i9,H1,fj]
  ring
lemma HR{v:ib (H 2->S)}(y:bF v){n:(H 2->S)->Z}(aM:LocallyIntegrableOn n v)(M:∀A:(H 2->S)->Z,aG Z ∞ A->cj A->dJ A⊆v->∫z,n z*∑B,(w Z (w Z A) z (ah B 1) (ah B 1)+w Z (w Z A) z (ah B t) (ah B t))=0){p:H 2->S}(aQ:p∈v):∃E,bF E/\p∈E/\E⊆v/\∃q:(H 2->S)->Z,aG Z ∞ q/\∀ᵐz,z∈E->q z=n z:=by
 obtain⟨N,B,bh,aS,aY,a0,D,Q,a1,d,a2,a3⟩:=HS;let h:=@dw (H 2->S) _;have U:∀{z a d},a<=d->h z a⊆h z d:=Metric.closedBall_subset_closedBall;have R:∀{a z b},0<a->b∉h z a->1<=a⁻¹^2*i9 (z-b):=λ{a z b}k e=>by by_contra! q;rw[JM,inv_mul_lt_one₀<|by positivity,i9]at q;exact e<|Metric.mem_closedBall'.2<|(kx z b).trans_le<|(sH k.le).2<|rR.2 ⟨by nlinarith,by nlinarith⟩
 let f:=λa l=>a⁻¹^4*aS (a⁻¹^2*i9 l);have F:∀a,aG Z ∞<|f a:=λa=>az.mul<|a0.comp<|az.mul F6;have G:∀{a z b},0<a->b∉h z a->f a (z-b)=0:=λk e=>by simp only[f,Q _ (R k e),fI]
 have T:∀a,0<a->cj (f a):=λa k=>.intro (et 0 a) λl e=>by simpa using G k (mt Metric.mem_closedBall_comm.1 e)
 have V:∀a l,f a l=a⁻¹^4*f 1 (a⁻¹•l):=λa l=>by simp[f,i9,l8,CU]
 obtain⟨m,a4⟩:∃m,m*∫l,f 1 l=1:=⟨_,zt ((F 1).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x:=![(√d:S),0]) (T 1 pF) (λl=>fZ (by simp)<|a1 _<|by unfold i9;positivity)<|by simpa[f,i9,u8 a2]using a3).ne'⟩;obtain⟨W,a'⟩:=(F 1).continuous.bounded_above_of_compact_support (T 1 pF);have X:∀a l,|f a l|<=a⁻¹^4*W:=λa l=>by rw[V,js,pE<|by positivity];gcongr;exact a' _
 have Y:Module.finrank Z (H 2->S)=4:=by simp[Module.finrank_pi_fintype]
 obtain⟨r,s,y⟩:=Bx.mem_iff.1 (y.mem_nhds aQ);obtain⟨r,rfl⟩:∃a,r=a+a:=⟨r/2,by ring⟩;replace s:0<r:=by linarith
 let I:=(h p<|r+r).indicator n;have J:bH I:=(integrable_indicator_iff CV.measurableSet).2<|aM.integrableOn_compact_subset y<|et _ _;have bb:∀a,0<a->a<=r->∀z,dist z p<r->∫b,f a (z-b)*I b=∫b,f r (z-b)*I b:=by
  intro a aa bf z bl;have K:∀{u ad:Z->Z},(∀d,bY u (ad d) d)->∀L a d,bY (λd=>a^L*u (a^2*d)) (a^(L+2)*ad (a^2*d)) d:=λM L a d=>(((M _).comp d<|(eo d).const_mul<|a^2).const_mul<|a^L).congr_deriv (by simp only[id];ring);let u:=λb=>a⁻¹^2*N (a⁻¹^2*i9 (z-b))-r⁻¹^2*N (r⁻¹^2*i9 (z-b));have ae:aG Z ∞ u:=by have m:∀a:Z,aG Z ∞ λb=>a⁻¹^2*N (a⁻¹^2*i9 (z-b)):=λa=>az.mul<|aY.comp<|az.mul<|F6.comp<|az.sub dy;exact(m a).sub<|m r
  have ap:∀{b},b∉h z r->b∉h z a:=mt (U bf .);have aq:∀b,b∉h z r->u b=0:=λb e=>by
   have ar:=R s e;have:i9 (z-b)≠0:=λq=>by norm_num[q]at ar
   simp only[u,Q _ ar,Q _ (R aa<|ap e)];field_simp;simp
  have as:h z r⊆h p (r+r):=Metric.closedBall_subset_closedBall' (by linarith);have ax:=λa=>J.bdd_mul ((F a).continuous.comp<|continuous_sub_left z).aestronglyMeasurable<|.of_forall λb=>X a _;rw[<-fo];refine(ik (ax a)<|ax r).symm.trans (.trans (bA (.of_forall λb=>.trans ?_ (aE (n b*.)<|HT ae (λd=>(K (λd=>(D d).1) 2 _ d).fun_sub<|K (λd=>(D d).1) 2 _ d) (λd=>(K (λd=>(D d).2.1) 4 _ d).fun_sub<|K (λd=>(D d).2.1) 4 _ d) z b λ_=>d').symm))<|M _ ae (.intro (et z r) aq)<|(u5 (Ai.2 aq) CV).trans<|as.trans y);trans n b*(f a (z-b)-f r (z-b))
  .by_cases e:b∈h z r;.simp only[I,gk (as e),Gj];ring
   .simp[G s e,G aa (ap e)]
  simp only[f,<-(D _).2.2];ring
 have ay:=AN.trans<|U (z:=p) (by linarith:r<=r+r);refine⟨_,bL,b0 s,ay.trans y,_,az (c:=m).mul<|(T r s).contDiff_convolution_right (Ho Z Z).flip (μ:=b8) J.locallyIntegrable<|F r,?_⟩;filter_upwards[(Besicovitch.vitaliFamily b8).ae_tendsto_average_norm_sub J.locallyIntegrable]with z k e;refine .trans (xc (ky.congr' ?_)<|tendsto_integral_smul_of_tendsto_average_norm_sub (g:=λa b=>m*f a (z-b)) (|m| *W*b8.real (h 0 1)) (k.comp<|Besicovitch.tendsto_filterAt b8 z) (.of_forall λ_=>J.integrableOn) (ky.congr' ?_) ?_ ?_)<|gk (ay e) n;.filter_upwards[Ioc_mem_nhdsGT s]with a k;simp_rw[aW,l5,aH];rw[bb a k.1 k.2 z e];rfl
 all_goals filter_upwards[xd]with a(k:0<a)
 .simp_rw[aH,integral_sub_left_eq_self<|f a,V a,aH,Measure.integral_comp_smul,Y];rw[qX<|by positivity,aW,mul_inv_cancel_left₀<|by positivity,a4]
 .exact Ai.2 λb e=>by rw[G k e,fI]
 intro b;have:0<b8.real (h 0 1):=Go (Metric.measure_closedBall_pos b8 _ pF).ne' measure_closedBall_lt_top.ne;rw[Measure.addHaar_real_closedBall' _ _ k.le,Y,mul_div_mul_right _ _ this.ne',js,mul_div_assoc,I8,<-JM];gcongr;exact X _ _
lemma xF{x:H 2->S}{d:Z}(Q:0<d):∃M:Z,∀e:(H 2->S)->Z,be Z ∞ e (aV x<|4*d)->∫c in aV x d,∫u in aV x d,(e c-e u)^2<=M*∫c in dw x (3*d),‖w Z e c‖^2:=by
 let v:=aV (0:H 2->S)<|2*d;let m:=dw x<|3*d;have:aK<|b8.restrict v:=⟨by simpa using Jp⟩;let A:=(b8.restrict v).prod<|b8.restrict<|Icc (0:Z) 1;let q:=b7<|2*d;have B:q^2≠⊤:=by finiteness
 refine⟨(q^2*A jB).toReal,λe y=>?_⟩;let k z:=‖w Z e z‖ₑ;have D:dx k:=(measurable_fderiv Z e).enorm;let r:=m.indicator (k .^2);have R:dx r:=(D.pow_const 2).indicator sI;have n:=(CW λc=>∫u in aV x d,(e c-e u)^2).trans ((t8 (μ:=b8) ye (g:=λc=>q^2*∫⁻E,r (c+E.2•E.1)∂A) λc F=>by
  refine(CW _).trans ?_;rw[lintegral_prod _<|by fun_prop,<-Je _ _ B,<-su ye,<-lintegral_add_left_eq_self _ c,<-su ye];refine zu λh=>indicator_apply_le' (λG=>?_) λ_=>by simp
  have N:‖h‖<2*d:=by have:=G5 (c+h) c x;simp at this F G;linarith
  have I a l:dist (c+a•h) x<d:=(v6 x d).add_smul_mem F G l;have J a l:c+a•h∈aV x (4*d):=(I a l).trans (by linarith);have K:dx λa:Z=>k<|c+a•h:=by fun_prop
  have n:=(enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (f:=λa:Z=>e<|c+a•h) ((y.of_le<|by simp).comp (by fun_prop) J) pG).trans (t8 (g:=λa=>q*k (c+a•h)) H2 λa l=>by rw[show dU (λa:Z=>e<|c+a•h) a=_ from(((y.contDiffAt<|bL.mem_nhds<|J a l).differentiableAt<|by simp).hasFDerivAt.comp_hasDerivAt a<|((eo a).smul_const h).const_add c).deriv,og,gp];exact(Is _ _).trans<|AO (ofReal_norm h▸CX N.le) _);have p:=qm.lintegral_mul_le_Lp_mul_Lq (b8.restrict<|Icc (0:Z) 1) .two_two K.aemeasurable<|aemeasurable_const (b:=1);simp at p;simp[AP _ K]at n;rw[gk<|by simpa[v],enorm_pow,enorm_sub_rev];refine(pow_le_pow_left' (n.trans<|AO p _) 2).trans ?_;rw[l8,<-qm.rpow_natCast<|_^_,<-qm.rpow_mul];norm_num;exact AO (t8 H2 λa l=>(gk (s:=m) ((I a l).le.trans<|by linarith) (k .^2)).ge) _).trans<|setLIntegral_le_lintegral _ _);rw[Je _ _ B,Hr<|by fun_prop]at n;simp only[lintegral_add_right_eq_self r,lintegral_const,r,su (s:=m) sI]at n;have T:∫⁻z in m,k z^2≠⊤:=by simpa[HasFiniteIntegral]using(((y.continuousOn_fderiv_of_isOpen bL<|by simp).mono<|Metric.closedBall_subset_ball<|by linarith).norm.pow 2).integrableOn_compact (et x<|3*d) (μ:=b8)|>.2.ne
 have p:=integral_toReal (μ:=b8.restrict m) (D.pow_const 2).aemeasurable (by simp[k]);have L:=qm.toReal_mono (by finiteness) n;simp[k]at p L;refine(kw _).trans<|L.trans_eq ?_;simp[m,p];ring
lemma Cn{g:Type*}[aj g][bc g][jL g](c:ib g->ib g->Prop)(y:∀e,∃a∈nhds e,c a a)(z:∀a b,c a b->c b a)(k:∀a b l n,l⊆a->n⊆b->c a b->c l n)(A:∀a b m,bF b->b.Nonempty->c a b->c b m->c a m)(B:∀a l b,c a b->c l b->c (a∪l) b)(D:∀b,c ∅ b):c jB jB:=by
 have E:=jL.induction₂' (λe h=>∃b∈𝓝 h,∃a∈𝓝 e,c b a) (λe=>let⟨a,d,f⟩:=y e;(eventually_mem_nhds_iff.2 d).mono λh v=>⟨⟨a,v,a,d,f⟩,a,d,a,v,f⟩) ⟨λe h K⟨b,q,a,d,f⟩⟨m,F,n,G,I⟩=>⟨m,F,a,d,A m (C5<|b∩n) a u6 ⟨h,rP.2<|tN q G⟩ (k _ _ _ _ yg (mH.trans ck) I)<|k _ _ _ _ (mH.trans bt) yg f⟩⟩;have x(r:Filter g)(f:∀h,∃b∈𝓝 h,∃a∈r,c b a):∃a∈r,c jB a:=gV.induction_on (p:=λJ=>∃a∈r,c J a) ⟨_,Gl,D _⟩ (λ_ _ s⟨a,d,u⟩=>⟨a,d,k _ _ _ _ s yg u⟩) (λ_ _⟨a,d,s⟩⟨b,q,u⟩=>⟨a∩b,tN d q,B _ _ _ (k _ _ _ _ yg bt s)<|k _ _ _ _ yg ck u⟩) λe _=>by simpa using f e
 obtain⟨a,d,f⟩:=x ⊤ λe=>let⟨a,d,f⟩:=x (𝓝 e) (E e);⟨a,d,jB,Gl,z _ _ f⟩;exact mem_top.1 d▸f
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{X Y:Type*}[aj X][aj Y]
def jp(e:ac X Y)(s:Y->Z):X->Z:=e.source.indicator<|s∘e
variable[dH X]{e:ac X Y}{s:Y->Z}
lemma A7(f:cj s)(b:dJ s⊆e.target):dJ (jp e s)⊆e.source/\cj (jp e s):=by have c:=f.isCompact.image_of_continuousOn<|e.continuousOn_symm.mono b;have d:dJ (jp e s)⊆e.symm '' dJ s:=u5 (λg a=>by rw[jp,ib.support_indicator]at a;exact⟨e g,pZ _ a.2,e.left_inv a.1⟩) c.isClosed;exact⟨d.trans<|image_subset_iff.2 λk h=>e.map_target<|b h,c.of_isClosed_subset (sk _) d⟩
lemma DY[al (H 2->S) X](h:f5 𝓘(Z,H 2->S) 𝓘(Z,Z) ∞ (s∘e) e.source)(c:cj s)(d:dJ s⊆e.target):fA 𝓘(Z,H 2->S) 𝓘(Z,Z) ∞<|jp e s:=Gb λ_ a=>by have a:=e.open_source.mem_nhds<|(A7 c d).1 a;exact(h.contMDiffAt a).congr_of_eventuallyEq<|C_ a λg f=>gk f _
def m7(b:ib (H 2->S))(f:(H 2->S)->Z):Prop:=aG Z ∞ f/\cj f/\dJ f⊆b
variable{a:ib (H 2->S)}{g f:(H 2->S)->Z}
lemma Dx(b:m7 a f):∀c∉a,f c=0:=λ_ d=>fO λh=>d<|b.2.2 h
lemma Dy(h:m7 a f):bH f:=h.1.continuous.integrable_of_hasCompactSupport h.2.1
lemma yH(d:bF a)(h:be Z ∞ g a)(b:m7 a f):m7 a λc=>g c*f c:=⟨(Gb (I:=𝓘(Z,H 2->S)) λ_ k=>((h.contDiffAt<|d.mem_nhds<|b.2.2<|rQ k).mul b.1.contDiffAt).contMDiffAt).contDiff,b.2.1.mul_left,rQ.trans b.2.2⟩
lemma A6(h:m7 a f)(v:H 2->S):m7 a λz=>w Z f z v:=⟨(h.1.fderiv_right<|by simp).clm_apply az,h.2.1.fderiv_apply Z v,(BI Z v).trans h.2.2⟩
lemma Cg{m:H 2×H 2->H 2×H 2->(H 2->S)->Z}(n:∀b c,m7 a<|m b c):m7 a (λd=>∑b,∑c,w Z (m b c) d (bV b))/\∫d,∑b,∑c,w Z (m b c) d (bV b)=0:=by let h:((H 2->S)->Z)->Prop:=λf=>m7 a f/\∫d,f d=0;have k:∀f g,h f->h g->h (f+g):=λf g k l=>⟨⟨k.1.1.add l.1.1,k.1.2.1.add l.1.2.1,(tsupport_add f g).trans<|union_subset k.1.2.2 l.1.2.2⟩,(ct (Dy k.1)<|Dy l.1).trans<|by rw[k.2,l.2,cO]⟩;have d:h 0:=⟨⟨az,.zero,by simp[dJ]⟩,by simp⟩;have:=v0 _ h k d λb(_:b∈pC)=>v0 _ h k d λc(_:c∈pC)=>(⟨A6 (n b c)<|bV b,gG ((n b c).1.of_le<|by simp) (n b c).2.1 _⟩:h λd=>w Z (m b c) d<|bV b);simpa only[h,Finset.sum_fn]using this
variable{M:Type}[aj M][al (H 2->S) M]{A:bz 2 M}[aC 𝓘(Z,H 2->S) ∞ M][dH M][bc M]
variable[aI M][bN M]{μ:b9 M}[aK μ]
lemma vw{e:ac M (H 2->S)}(d:μ.restrict e.source=an e){f:M->Z}(h:I3 f μ)(k:∀y∉e.source,f y=0)(l:∀z∉e.target,g z=0)(m:∀z∈e.target,f (e.symm z)=g z):∫y,f y∂μ=∫z,g z:=by rw[oC d h k,<-eZ l];exact IP e.open_target.measurableSet m
lemma xu(as:ch 2 M)(U:∀e∈bw (H 2->S) M,μ.restrict e.source=an e)(aq:∀m,KC<|A.aA m){B:M->Z}(ax:kg B 2 μ)(cg:∀D J,dh 2 M D->eO A (dl D) J->∫c,B c*J c∂μ=0):∃(K:Z)(n:O->M->Z),(∀b,dh 2 M<|n b)/\(∀b,En μ A (n b) (n b)<=K)/\ja (λb=>∫c,(n b c-B c)^2∂μ) so (𝓝 0):=by
 let ar:(M->Z)->Prop:=λy=>ai y/\∃(K:Z)(n:O->M->Z),(∀b,dh 2 M<|n b)/\(∀b,En μ A (n b) (n b)<=K)/\ja (λb=>∫c,(n b c-y c*B c)^2∂μ) so (𝓝 0);have m:∀{f:M->Z},ai f->bH f μ:=aR;have N:∀{E D},dh 2 M E->dh 2 M D->ai λc=>bd 2 (j 2 (dl E) c)<|Jg A c<|j 2 (dl D) c:=λ{E D}a3 z=>by obtain⟨J,cN,_,f,g,ci,cl,e,-⟩:=eO.exists aq (bU z);refine(gL pC λl _=>(ci l).continuous.mul (dQ as (bU<|cl l)<|bU a3).continuous.neg).congr λc=>?_;rw[e,aB];change _=-(y8<|j 2 (dl E) c) _;rw[wR,<-fs];exact ba d' λl _=>by rw[fx,aW,<-JK];rfl
 have cp:∀y ay,ar y->ar ay->ar (y+ay):=by
  rintro y ay⟨a4,K,n,V,cq,cr⟩⟨a',aM,W,aa,cs,cu⟩;have aQ:∀{y s:M->Z},ai y->dh 2 M s->bH (λc=>2*(s c-y c*B c)^2) μ:=λcv F=>((F.continuous.memLp_of_hasCompactSupport<|.of_compactSpace _).sub<|ax.mul (r:=2)<|cv.memLp_top_of_hasCompactSupport (.of_compactSpace _) μ).integrable_sq.const_mul 2;have s:=λb=>(V b).add<|aa b;refine⟨a4.add a',2*K+2*aM,λb=>n b+W b,s,λb=>?_,?_⟩
  .have bM:=(m<|N (V b)<|V b).const_mul 2;have bX:=(m<|N (aa b)<|aa b).const_mul 2;refine(u_ (m<|N (s b)<|s b) (bM.add bX) λc=>?_).trans<|(ct bM bX).le.trans ?_
   .have e:j 2 (dl<|n b+W b) c=j 2 (dl<|n b) c+j 2 (dl<|W b) c:=by rw[j,j,j,<-C9 ((bU<|V b).af c)<|(bU<|aa b).af c];congr 1;funext d;simp only[dl,cP];ring
    obtain⟨-,-,v,b1⟩:=cH aq c;have aS:=b1 1 1 (j 2 (dl<|n b) c)<|j 2 (dl<|W b) c;have cw:∀p,0<=bd 2 p (Jg A c p):=λp=>(I_ p 0).elim (λv=>by simp[v,bd]) λaS=>(v p aS).le;have u:=cw<|(1:Z)•j 2 (dl<|n b) c+(-1:Z)•j 2 (dl<|W b) c;rw[b1]at u;simp only[gp]at aS u;beta_reduce;rw[e,aS];simp only[bd,dT,AK,Ke,aW,cP]at u⊢;linarith
   .rw[aH,aH];have:=cq b;have:=cs b;unfold En at*;linarith
  refine zv (λb=>ir λc=>de _) (λb=>?_) (by simpa using(cr.const_mul 2).add (cu.const_mul 2));rw[<-aH,<-aH,<-ct (aQ a4<|V b)<|aQ a'<|aa b];refine v9 (.of_forall λc=>de _) ((aQ a4<|V b).add<|aQ a'<|aa b)<|.of_forall λc=>?_;have:=de<|(n b c-y c*B c)-(W b c-ay c*B c);simp only[cP];linarith
 have cx:∀e∈bw (H 2->S) M,∀ad,dh 2 M ad->dJ ad⊆e.source->ar ad:=by
  intro e L ad bb F;obtain⟨bf,aY,cy,b2,v⟩:=tn as aq L;have ae:=e.open_target;have bh:∀{G},dh 2 M G->be Z ∞ (G∘e.symm) e.target:=λx=>by simpa using((fc x).bu L).2
  have p:∀{s},m7 e.target s->dh 2 M (jp e s):=λv=>DY (v.1.contMDiff.comp_contMDiffOn<|fY<|c_ L) v.2.1 v.2.2;have Q:∀s:(H 2->S)->Z,∀d∈e.target,jp e s (e.symm d)=s d:=λs d h=>by simp[jp,h]
  have b3:∀s,∀d∈e.target,w Z (jp e s∘e.symm) d=w Z s d:=λs d h=>fP<|C_ (ae.mem_nhds h)<|Q s;have bl:∀{s E},m7 e.target s->dh 2 M E->(∀c∉e.source,bd 2 (j 2 (dl E) c) (Jg A c<|j 2 (dl<|jp e s) c)=0)/\∀d∈e.target,bd 2 (j 2 (dl E)<|e.symm d) (Jg A (e.symm d)<|j 2 (dl<|jp e s)<|e.symm d)=∑k,∑l,bf k l d*w Z (E∘e.symm) d (bV k)*w Z s d (bV l):=λF a3=>by
   refine⟨λc q=>?_,λd h=>?_⟩;.have:=(cH aq c).2.2.2 0 0 0 0;simp only[g7,cO]at this;rw[nf λcz=>q<|(A7 F.2.1 F.2.2).1 cz,this];simp[bd]
   rw[v _ _ a3 (p F) _<|e.map_target h,e.right_inv h,b3 _ d h]
  have R:=A7 (e:=e.symm) (.of_compactSpace ad) F;obtain⟨a0,T,a1,K,s,cB,bm,cC,cF⟩:=Bk bV ae aY cy (λa0 T a1=>by obtain⟨N,a2,K,-,v⟩:=uL aY b2 T a1;exact⟨N,a2,λd h cG=>(v d h cG).1⟩) (r:=B∘e.symm) (λa0 T _=>(MemLp.comp_of_map (by rw[<-an,<-U e L];exact ax.restrict _)<|gH e).mono_measure<|EV T E_) (λD z a2 bo=>by
   have z:m7 e.target D:=⟨z,a2,bo⟩;have bp:=λk l=>yH ae (aY k l)<|A6 z<|bV l;have b4:=(Cg bp).1;have br:=p b4;set ap:=λd=>∑k,∑l,w Z (λc=>bf k l c*w Z D c (bV l)) d (bV k)with cI;obtain⟨J,bB⟩:=eO.exists aq (bU<|p z);have b':=bB.kA as;obtain⟨G,bC⟩:∃G,G=J-jp e ap:=⟨_,d'⟩;have x:dh 2 M G:=bC▸b'.sub br;have bD:=x.continuous.mul br.continuous;have ca:=N x<|p z;have u:∫c,(G*J) c∂μ=∫c,(G*jp e ap) c∂μ:=(bB.xX as U x).trans (by
    have R:=Cg λk l=>yH ae (bh x)<|bp k l;rw[neg_eq_iff_add_eq_zero,v_,<-R.2];refine(ct (m bD)<|m ca).symm.trans<|vw (U e L) (bD.add ca).aestronglyMeasurable (λc q=>?_) (Dx R.1) λd h=>?_;.rw[(bl z x).1 c q];simp[jp,q]
    rw[(bl z x).2 d h,jm,Q ap d h];simp only[cI,gn,<-ft];refine ba d' λk _=>ba d' λl _=>?_;rw[I7 (((bh x).contDiffAt<|ae.mem_nhds h).differentiableAt<|by simp)<|(bp k l).1.contDiffAt.differentiableAt<|by simp];simp only[AK,Ke,aW,bj];ring);rw[<-fo,<-ik (m<|x.continuous.mul b'.continuous)<|m bD,bA (g:=λc=>G c^2)<|.of_forall λc=>by simp only[bC,iC,jm];ring,Ei (λc=>de _)<|m<|x.continuous.pow 2]at u;rw[<-cg _ J (p z) bB,bA (g:=λc=>B c*jp e ap c)<|u.mono λc q=>by have:=kT dA|>.1 q;simp only[fo.1 (bC▸this:(J-jp e ap) c=0)]];exact(vw (U e L) (ax.1.mul br.continuous.aestronglyMeasurable) (λc q=>by simp[jp,q]) (λd h=>mul_eq_zero_of_right _<|Dx b4 d h) λd h=>aE (_*.)<|Q ap d h).symm) (DY (bh bb).contMDiffOn (.of_compactSpace ad) F).contDiff R.2 R.1;obtain⟨cR,a2,aM,cK,cL⟩:=uL aY b2 T a1;have I:∀b,m7 e.target<|s b:=λb=>⟨cB b,a1.of_isClosed_subset (sk _)<|bm b,(bm b).trans T⟩;refine⟨bb.continuous,aM*K,λb=>jp e<|s b,λb=>p<|I b,λb=>?_,?_⟩
  .have cb:=bl (I b)<|p<|I b;let g:=λd=>∑k,∑l,bf k l d*w Z (s b) d (bV k)*w Z (s b) d (bV l);have cc:∀d∉a0,w Z (s b) d=0:=λd h=>jC Z λu=>h<|bm b u;have ce:∀d,0<=g d/\g d<=aM*∑k,w Z (s b) d (bV k)^2:=λd=>by
    by_cases h:d∈a0;.have:=cL d h λk=>w Z (s b) d<|bV k;exact⟨lK (by positivity) this.1,this.2⟩
    simp[g,cc d h]
   rw[En,vw (g:=g) (U e L) (N (p<|I b)<|p<|I b).aestronglyMeasurable cb.1 (λd h=>by simp[g,cc d λu=>h<|T u]) λd h=>by rw[cb.2 d h,b3 _ d h]];refine(v9 (.of_forall λd=>(ce d).1) ((zs _ λk _=>?_).const_mul _)<|.of_forall λd=>(ce d).2).trans<|(aH _ _).le.trans<|cA (cC b) cK;simpa only[sq]using Dy (yH ae (A6 (I b)<|bV k).1.contDiffOn<|A6 (I b)<|bV k)
  refine cF.congr λb=>(vw (U e L) (((p<|I b).continuous.aestronglyMeasurable.sub<|bb.continuous.aestronglyMeasurable.mul ax.1).pow 2) (λc q=>?_) (λd h=>?_) λd h=>?_).symm;.simp[jp,q,fO λu=>q<|F u]
  .simp[jp,h,Dx (I b) d h]
  simp[jp,h]
 obtain⟨R,-,bo⟩:=gV.elim_nhds_subcover (λQ:M=>(bq (H 2->S) Q).source) λQ _=>vc _ Q;obtain⟨cf,cM⟩:=i' 𝓘(Z,H 2->S) Eh (λm:R=>(bq (H 2->S) (m:M)).source) (λm=>(bq _ _).open_source) λc q=>by simpa using bo q
 have:=(v0 _ ar cp ⟨ak,_,λ_ _=>0,λ_=>ec,λ_=>E_,by simp⟩ λm(_:m∈pC)=>cx _ (a7 _ _) _ (cf m).contMDiff<|cM m).2;simpa only[HV,<-sB,cf.sum_eq_one (c7 _),fW]using this
end ab
namespace ab
open MeasureTheory Set Filter Topology Metric ENNReal
open scoped ContDiff Manifold
lemma G0(a:(H 2->S)→L[Z]Z):‖a‖^2<=4*∑b,a (bV b)^2:=by
 refine(yh (b5 _) (a.opNorm_le_bound (M:=∑b,|a (bV b)|) (by positivity) λc=>?_) 2).trans (sq_sum_le_card_mul_sum_sq.trans<|by norm_num[AL]);have e d:=(bQ _).trans<|u9 c d;have f d:=(bn _).trans<|u9 c d;conv_lhs=>rw[j5 c]
 simp only[ie,fx,aW,dT,km,kR,bV];grw[Hs,Hs,Hs,js,js,js,js,e,e,f,f];simp;linarith
variable{M:Type}[aj M][al (H 2->S) M]{A:bz 2 M}[aC 𝓘(Z,H 2->S) ∞ M][dH M][bc M][aI M][bN M]{μ:b9 M}
abbrev wJ(v:M->Z)(a b:b9 M):=∫⁻x,∫⁻y,b7 ((v x-v y)^2)∂b∂a
def DM(μ:b9 M)(A:bz 2 M)(U V:ib M):=∃b:qm,b≠⊤/\∀v,dh 2 M v->wJ v (μ.restrict U) (μ.restrict V)<=b*b7 (En μ A v v)
lemma AG{v:M->Z}(g:ai v)(a:b9 M)[aK a]:bH (λx=>∫y,(v x-v y)^2∂a) a/\wJ v a a=b7 (∫x,∫y,(v x-v y)^2∂a∂a):=by obtain⟨m,k⟩:=gV.exists_bound_of_continuousOn g.continuousOn;have:=g.measurable;have e:bH (λp:M×M=>(v p.1-v p.2)^2)<|a.prod a:=.of_bound (by fun_prop) ((m+m)^2) (.of_forall λp=>by grw[wa,norm_sub_le_of_le (k _ JN)<|k _ JN]);refine⟨e.integral_prod_left,?_⟩;rw[integral_integral e,Bw e<|.of_forall λ_=>de _,wJ,lintegral_lintegral<|by fun_prop]
lemma Bn[aK μ][d9 M](N:ch 2 M)(D:∀b∈bw (H 2->S) M,μ.restrict b.source=an b)(E:∀ap,KC<|A.aA ap):∃e:Z,∀a,dh 2 M a->∫f,∫d,(a f-a d)^2∂μ∂μ<=e*En μ A a a:=by
 have:=en D;let v a d:=bd 2 (j 2 (dl a) d)<|Jg A d<|j 2 (dl a) d;have F a d:0<=v a d:=by
  by_cases l:j 2 (dl a) d=0;.simp[v,l,bd]
  exact((cH E d).2.2.1 _ l).le
 have m h p:DM μ A h p->DM μ A p h:=λ⟨e,l,k⟩=>⟨e,l,λa c=>le_of_eq_of_le (by have:=c.continuous.measurable;rw[wJ,Hr<|by fun_prop];congr! 5;ring)<|k a c⟩;suffices DM μ A jB jB by obtain⟨e,l,k⟩:=this;refine⟨e.toReal,λa c=>?_⟩;have Q:=k a c;rw[uE,(AG c.continuous μ).2,<-ofReal_toReal l,<-JO<|by simp]at Q;exact(ofReal_le_ofReal_iff<|fZ (by simp)<|ir<|F a).1 Q
 refine Cn _ (λf=>?_) m (λh p aq a' G R⟨e,l,k⟩=>⟨e,l,λa c=>.trans (by unfold wJ;gcongr)<|k a c⟩) (λh p T ar as⟨e,l,k⟩I=>by
  obtain⟨y,I,J⟩:=m _ _ I;have R:=ar.measure_ne_zero μ as;refine⟨(μ p)⁻¹*(2*μ T*e+2*μ h*y),by finiteness,λa c=>?_⟩;have:=c.continuous.measurable;let z f:=∫⁻d in p,b7 ((a f-a d)^2)∂μ;have U:dx z:=.lintegral_prod_right (by fun_prop);rw[l5,<-mul_le_iff_le_inv R<|by finiteness,E8,l5 _ e,l5 _ y];grw[<-k a c,<-J a c];trans∫⁻f in h,∫⁻g in T,(2*z f+2*z g)∂μ∂μ;.refine(It _ _).trans<|zu λf=>(It _ _).trans<|zu λg=>?_;rw[og,<-BJ,<-CU,<-JP<|by fun_prop,<-AP _<|by fun_prop];refine zu λd=>?_;rw[<-ofReal_ofNat 2,<-ofReal_add (de _)<|de _,<-JO<|by simp];exact CX (by nlinarith[de (a f-a d-(a d-a g))])
  simp(disch:=fun_prop)only[JP,AP,lintegral_mul_const,BJ];exact le_of_eq<|by ring) (λh aq p⟨e,l,k⟩⟨y,I,J⟩=>⟨e+y,by finiteness,λa c=>(lintegral_union_le _ _ _).trans<|(add_le_add (k a c)<|J a c).trans_eq (E8 _ _ _).symm⟩) λp=>⟨0,by simp,by simp[wJ]⟩;obtain⟨b,B,V⟩:∃b∈bw (H 2->S) M,f∈b.source:=⟨_,a7 _ f,aL _ f⟩;obtain⟨W,bb,K⟩:=isOpen_iff.1 b.open_target _ (b.map_source V);obtain⟨ρ,X,rfl⟩:∃ρ>0,W=4*ρ:=⟨W/4,by positivity,by ring⟩;have q:=(closedBall_subset_ball (x:=b f) (by linarith:3*ρ<4*ρ)).trans K;have Y:=(iJ (x:=b f) (by linarith:ρ<=4*ρ)).trans K;obtain⟨bf,ax,-,ay,aM⟩:=tn N E B;obtain⟨aQ,aS,_,-,aY⟩:=uL ax ay q (et _ _);obtain⟨e,k⟩:=xF (x:=b f) X;let h:=b.source∩b⁻¹' aV (b f) ρ;have G:bF h:=b.isOpen_inter_preimage bL;refine⟨h,G.mem_nhds ⟨V,b0 X⟩,_,ofReal_ne_top (r:=|e| *(4/aQ)),λa c=>?_⟩;have a0:ai<|v a:=by obtain⟨-,bh,_,bl,z,a1,U,b,-⟩:=eO.exists E (bU c);refine(gL pC λaa _=>(a1 aa).continuous.mul (dQ N (bU<|U aa)<|bU c).continuous).neg.congr λd=>?_;change _=bd 2 _ _;rw[b,aB];change _=-(y8<|j 2 (dl a) d) _;simp only[wR,fx];rfl
 have m:=gH b;have a2:b.symm⁻¹' h∩b.target=aV (b f) ρ:=by ext g;have:=@Y g;have:=b.right_inv (x:=g);have:=b.map_target (x:=g);grind
 obtain⟨ad,a3⟩:=AG c.continuous (μ.restrict h);rw[a3,<-JO<|by positivity];rw[<-Measure.restrict_restrict_of_subset (bt:h⊆b.source),D b B,an,wb m G.measurableSet,BK b.open_target.measurableSet,a2]at ad⊢;have:=c.continuous.measurable;have n:=aR (μ:=μ) a0;have L:=setIntegral_le_integral (s:=b.source) n<|.of_forall<|F a;replace n:=n.restrict (s:=b.source);rw[D b B,an]at n L;rw[ll m n.1]at L;replace n:=n.comp_aemeasurable m;replace m:=m.mono_set Y;rw[ll m ad.1,bA<|.of_forall λd=>ll m<|by fun_prop,l5];grw[En,<-(setIntegral_mono_set n (.of_forall λg=>F a _) q.eventuallyLE).trans L];refine CX<|(k (a∘b.symm)<|((fc c).bu B).2.mono λg u=>⟨K u,JN⟩).trans<|oZ (kw e) ?_ (ir λg=>de _)<|fB e;rw[<-aH];refine v9 (.of_forall λg=>de _) ((IntegrableOn.mono_set n q).const_mul _)<|ae_restrict_of_forall_mem sI λg u=>(G0 _).trans ?_;have ae:=aM a a c c _<|b.map_target<|q u;rw[b.right_inv<|q u]at ae;simp only[Function.comp,v,ae];rw[mO,xQ aS];linarith[(aY g u λa4=>w Z (a∘b.symm) g<|bV a4).1]
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
open Complex(I)
abbrev i8:=H 2->S
lemma D7{c:i8->i8}(n:∀a,c (c a)=-a)(p:∀a b,sf (c a) (c b)=sf a b)(q:∀a,a≠0->0<sf a (c a))(a b:i8):sf a b^2<=sf a (c a)*sf b (c b):=by
 have r:∀a k,sf a (c k)=sf k (c a):=λa k=>by rw[<-p,n,kN,<-gB]
 have d:∀e:i8,sf 0 e=0:=λe=>by simp[sf]
 rcases I_ b 0 with rfl|f;.rw[gB,d,d];simp
 have l:∀(g h:Z)(e m d:i8),sf (g•e+h•m) d=g*sf e d+h*sf m d:=λg h e m d=>by change qP 2 _ _=g*qP 2 _ _+h*qP 2 _ _;simp
 have s:0<=sf (sf b (c b)•a+sf a b•c b) (c<|sf b (c b)•a+sf a b•c b):=by by_cases f:sf b (c b)•a+sf a b•c b=0;exacts[by rw[f,d],(q _ f).le]
 rw[l,r a<|_+_,r (c b)<|_+_,l,l,p,n,kN,kN,gB<|c b,gB b a]at s;exact yj.1 ((Da<|q b f).1<|by linarith)
lemma Dn{d:fv Z (H 2->S)}(v:∀a b,d a b=-d b a){c:(H 2->S)->H 2->S}(h:∀a,c (c a)=-a)(k:∀a b,sf (c a) (c b)=sf a b)(m:∀a,a≠0->0<sf a (c a))(x:∀a b,d (c a) (c b)=d a b)(a b:H 2->S):d a b^2<=sf a (c a)*sf b (c b)*(uq (λa b=>d a b)^2-2*Pf d):=by
 obtain⟨f,n⟩:∃f,uq (λa b=>d a b)=2*f:=⟨_/2,by ring⟩;obtain⟨e,g⟩:∃e:fv Z i8,∀a b,e a b=d a b-f*sf a b:=⟨d-f•qP 2,λ_ _=>d'⟩;have p:∀a b,e a b=-e b a:=λa b=>by rw[g,g,v,gB];ring
 have q:=n;simp[uq]at q;have y:uq (λa b=>e a b)=0:=by simp[uq,g,rM];linarith
 have z:Pf e=Pf d-f^2:=by simp[Pf,g,rM,Ac];linear_combination-f*q
 have A:∀a,c (Tk e a)=Tk e (c a):=λa=>eq_of_sf_right λl=>by have r:=k l<|c<|Tk e a;have s:=x l<|c a;have u:=k l<|c a;rw[h,kN]at r u;rw[h,pB]at s;rw[nF,g,<-r,nF,g,<-s,<-u];ring
 have B:=D7 h k m a<|Tk e b;rw[gB<|Tk e b,nF e<|c _,p<|c _,jr,A,<-nF,DV p y,rN,z,nF,g]at B;rw[n];nlinarith[de (d a b-2*f*sf a b),cA (D7 h k m a b) (de f)]
lemma D6{d:Type*}[aI d]{b:b9 d}{e:O->d->Z}{h:d->Z}(k:∀a,kg (e a) 2 b)(l:kg h 2 b)(m:ja (λa=>∫c,e a c^2∂b) so (𝓝 0)):ja (λa=>∫c,e a c*h c∂b) so<|𝓝 0:=by refine squeeze_zero_norm (λa=>(Eg _).trans ?_) (by simpa using(m.rpow_const (p:=1/2)<|gx<|by norm_num).mul_const ((∫c,h c^2∂b)^(1/2:Z)));simpa using integral_mul_norm_le_Lp_mul_Lq (μ:=b) Z.HolderConjugate.two_two (f:=e a) (g:=h) (by simpa using k a) (by simpa using l)
def pm(F:i8->Z)(z:i8):Z:=∑k,(w Z (w Z F) z (ah k 1) (ah k 1)+w Z (w Z F) z (ah k t) (ah k t))
section
variable{W K:ib i8}{F g:i8->Z}
lemma Bm(a:bF W)(e:be Z ∞ F W):eN (pm F) W:=have h:=λv=>((((e.fderiv_of_isOpen a (m:=∞)<|by simp).fderiv_of_isOpen a (m:=∞)<|by simp).continuousOn.clm_apply<|mP (c:=v)).clm_apply<|mP (c:=v));oi _ λ_ _=>(h _).add<|h _
lemma DK(q:bF W)(r:be Z ∞ F W)(f:aG Z ∞ g)(s:cj g)(u:dJ g⊆W):∫a,(F a*pm g a-pm F a*g a)=0:=by
 have v:∀b,∃h:i8->Z,aG Z 1 h/\cj h/\∀a,w Z h a b=F a*w Z (w Z g) a b b-w Z (w Z F) a b b*g a:=λb=>by
  have e:∀a∉dJ g,(λa=>F a*w Z g a b-w Z F a b*g a)=ᶠ[𝓝 a](λ_=>0)/\g=ᶠ[𝓝 a]0:=λa c=>by have l:=fK.1 c;refine⟨?_,l⟩;filter_upwards[l,l.fderiv (𝕜:=Z)]with z d x;simp[d,x]
  have d:∀a∈dJ g,ao Z ∞ F a:=λa c=>r.contDiffAt<|q.mem_nhds<|u c;refine⟨λa=>F a*w Z g a b-w Z F a b*g a,eH.2 λa=>?_,.intro s λa c=>(e a c).1.eq_of_nhds,λa=>?_⟩<;>by_cases c:a∈dJ g;.exact(((d a c).mul ((f.fderiv_right (m:=∞)<|by simp).clm_apply az).contDiffAt).sub<|(((d a c).fderiv_right (m:=∞)<|by simp).clm_apply bI).mul f.contDiffAt).of_le (by simp)
  .exact bI.congr_of_eventuallyEq (e a c).1
  .refine(aE (. b) ((((d a c).differentiableAt<|by simp).hasFDerivAt.mul<|el f.contDiffAt b).sub<|(el (d a c) b).mul (f.differentiable (by simp) a).hasFDerivAt).fderiv).trans ?_;simp;ring
  rw[(e a c).1.fderiv_eq,(e a c).2.fderiv.fderiv_eq,(e a c).2.eq_of_nhds];simp
 choose h n p y using v;have k:=λb=>(((n b).continuous_fderiv<|by simp).clm_apply ak).integrable_of_hasCompactSupport (μ:=b8)<|(p b).fderiv_apply (𝕜:=Z) b;simp only[pm,gn,vY,CU,E8,<-f9,add_sub_add_comm,<-y];rw[gc];exacts[fX λ_ _=>(ct (k _)<|k _).trans<|by rw[gG (n _)<|p _,gG (n _)<|p _,cO],λ_ _=>(k _).add<|k _]
lemma rs(a:kf K)(b:eN F K):kg F 2<|b8.restrict K:=by have:=Ht.2 (a.measure_lt_top (μ:=b8)).ne;obtain⟨c,d⟩:=a.exists_bound_of_continuousOn b;exact .of_bound (b.aestronglyMeasurable_of_isCompact a a.measurableSet) c<|(Ef a.measurableSet).2<|Kf _ d
lemma ER(d:kf K)(p:bF W)(h:K⊆W){k:O->i8->Z}(l:∀b,be Z ∞ (k b) W)(q:kg F 2 (b8.restrict K))(A:ja (λb=>∫a in K,(k b a-F a)^2) so (𝓝 0))(B:ja (λb=>∫a in K,pm (k b) a^2) so (𝓝 0))(f:aG Z ∞ g)(D:cj g)(m:dJ g⊆K):∫a,F a*pm g a=0:=by
 have n:=rs d<|(Bm jJ f.contDiffOn).mono<|subset_univ _;have r:=λb=>(rs d<|(l b).continuousOn.mono h).sub q;have u:=λb=>rs d<|(Bm p<|l b).mono h;have v:∀a∉K,g a=0/\pm g a=0:=λa c=>by have e:w Z (w Z g) a=0:=fO λe=>c<|m<|Fe Z<|Fe Z e;exact⟨fO λe=>c<|m e,by simp[pm,e]⟩
 refine xc ky ((((D6 u (rs d f.continuous.continuousOn) B).sub<|D6 r n A).congr λb=>?_).trans<|by simp);have x:=DK p (l b) f D<|m.trans h;rw[<-eZ (s:=K) λa c=>by simp[v a c]]at x;have y:=(u b).integrable_mul<|rs d f.continuous.continuousOn;have z:=(r b).integrable_mul n;refine((ik y z).symm.trans<|fo.1<|(ik (y.sub z)<|q.integrable_mul n).symm.trans<|(bA<|Kf _ λa=>?_).trans<|(mQ _).trans<|Gp.2 x).trans (eZ λa c=>by simp[v a c]);simp;ring
end
lemma D8{a b:Type*}[aj a][aI a][bN a][aj b][aI b][bN b]{d:a->b}{c:ib a}{e:ib b}(f:eN d c)(g:aF c)(h:aF e):aF<|c∩d⁻¹' e:=Subtype.image_preimage_coe c (d⁻¹' e)▸g.subtype_image ((continuousOn_iff_continuous_domRestrict.1 f).measurable h)
variable{M:Type}[aj M][al (H 2->S) M]{A:bz 2 M}[aC 𝓘(Z,H 2->S) ∞ M][dH M][bc M][aI M][bN M]{μ:b9 M}[aK μ]
lemma EQ(R:∀c∈bw (H 2->S) M,μ.restrict c.source=an c){a:ac M i8}(z:KC a){e:M}(B:e∈a.source){u:ib M}(T:bF u)(U:e∈u):∃h>0,dw (a e) h⊆a.target∩a.symm⁻¹' u/\∃V:NNReal,(b8.restrict<|dw (a e) h).map a.symm<=V•μ/\∀p,b8 p=0->μ (a.source∩a⁻¹' (dw (a e) h∩p))=0:=by
 have v:=a7 (H 2->S) e;have W:=aL i8 e;generalize bq i8 e=c at*;obtain⟨h,D,f⟩:=Bx.mem_iff.1 ((a.symm.isOpen_inter_preimage<|c.open_source.inter T).mem_nhds (x:=a e) ⟨a.map_source B,by rw[a_,a.left_inv B];exact⟨W,U⟩⟩);have n:=et (a e) h;have X:=qR (x:=a e) D.le;refine⟨h,D,λd b=>⟨(f b).1,(f b).2.2⟩,?_⟩;generalize dw (a e) h=q at*;have E:=a.continuousOn_symm.mono λd b=>(f b).1;let r:=w Z<|c∘a.symm;have F:=λd(b:d∈q)=>z.ag v (f b).1 (f b).2.1;have Y:eN (λd=>|(r d).det|) q:=λd b=>(Iu.continuousAt.comp ((F d b).fderiv_right (m:=0)<|by simp).continuousAt).abs.continuousWithinAt;obtain⟨s,G,aa⟩:=n.exists_isMinOn ⟨_,X⟩ Y;have I:JQ |(r s).det|≠0:=(Z.toNNReal_pos.2<|abs_pos.2 λad=>by obtain⟨J,ae,ap⟩:=(g8.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero ad).ne';have:=((z c v).2 s ⟨(f G).1,(f G).2.1⟩).2 J ap;rw[show w Z (c∘a.symm) s J=0 from ae]at this;simp[sf]at this).ne';have K:∀k⊆q,aF k->∫⁻d in k,b7 |(r d).det|=μ (a.source∩a⁻¹' k):=λk l L=>by have y:k⊆(a.symm.trans c).source:=λd b=>⟨(f<|l b).1,(f<|l b).2.1⟩;rw[<-Measure.restrict_eq_self μ (λN g=>a.left_inv g.1▸(y g.2).2:a.source∩a⁻¹' k⊆c.source),R c v,ee c<|D8 a.continuousOn a.open_source.measurableSet L,iq b8 L (λd b=>((F d<|l b).differentiableAt<|by simp).hasFDerivAt.hasFDerivWithinAt)<|(a.symm.trans c).injOn.mono y];exact aE b8<|((a.symm.trans c).image_eq_target_inter_inv_preimage y).trans<|inter_assoc _ _ _
 refine⟨(JQ |(r s).det|)⁻¹,Measure.le_iff.2 λaq Q=>?_,λp ar=>?_⟩;.have l:=D8 E n.measurableSet Q;rw[xN (E.aemeasurable n.measurableSet) Q,BG n.measurableSet.nullMeasurableSet,JI];change _<=((_⁻¹:NNReal):qm)*μ aq;rw[qm.coe_inv I,<-qm.mul_le_iff_le_inv (by simpa using I) Gq,<-BJ];exact(t8 l λd b=>CX<|aa b.1).trans ((K _ bt l).le.trans<|measure_mono λN g=>by simpa[a.left_inv g.1]using g.2.2)
 refine kh ?_<|(K (q∩toMeasurable b8 p) bt<|n.measurableSet.inter<|measurableSet_toMeasurable _ _).symm.trans<|setLIntegral_measure_zero _ _<|kh ck<|(measure_toMeasurable _).trans ar;exactλN g=>⟨g.1,g.2.1,subset_toMeasurable _ _ g.2.2⟩
def Bl(c:ac M i8)(z:i8):Z:=2*∑k,pf c z (ah k 1) (t•ah k 1)^2
lemma F1{d:ac M i8}(k:KC d){e:i8->Z}{a:i8}(l:a∈d.target)(n:ao Z 2 e a){f:Z}(b:∀g h,dd (aN e) a g h^2<=pf d a g (t•g)*pf d a h (t•h)*f):0<=f/\pm e a^2<=Bl d a*f:=by
 have m:=k.Al l (ah 0 1) λp=>by simpa using fN p 0
 refine⟨(Da<|H3 m m).1<|(de _).trans<|b _ _,?_⟩;have b:=λc=>b (ah c 1)<|jZ 2<|ah c 1;have q:∀c:H 2,(ah c t:i8)=t•ah c 1:=λc=>by rw[<-J3,aW,jK]
 simp only[wC n]at b;simp only[fg,k.Fw l]at b;simp only[pm,Bl,dT,q];exact add_sq_le.trans (by linarith[b 0,b 1])
lemma HQ(r:ch 2 M)(N:∀n∈bw (H 2->S) M,μ.restrict n.source=an n)(B:∀e,KC<|A.aA e){D:M->M->Z}{E:M->Z}(F:eO A D E):∃p:M->Z,ai p/\∫a,p a∂μ=∫a,E a^2∂μ/\∀e s u,cm 2 D u s->∀a∈u,a∈(A.aA e).source->0<=p a/\pm (s∘(A.aA e).symm) (A.aA e a)^2<=Bl (A.aA e) (A.aA e a)*p a:=by
 have G:=(F.kA r).continuous.pow 2;obtain⟨aq,_,v,x,h,k,Q,R⟩:=F;have b:∀{c g:M->Z},dh 2 M c->dh 2 M g->ai (br 2 (dl c)<|dl g):=λT U=>(dQ r (bU T)<|bU U).continuous;have I:ai λa=>∑d,∑l,wd 2 (dl<|v d) (dl<|x d) (dl<|v l) (dl<|x l) a:=gL _ λd _=>gL _ λl _=>(((b (h d)<|k d).mul<|b (h l)<|k l).sub<|(b (h d)<|h l).mul<|b (k d)<|k l).add<|(b (h d)<|k l).mul<|b (k d)<|h l;refine⟨_,G.sub I,(ik (aR G)<|aR I).trans<|by rw[pP r N h k h k,fJ];rfl,λe s u y a V f=>?_⟩;have m:=B e;have W:∀a∈(A.aA e).source,_=_:=λa X=>(fN (oI B X) _).symm.trans<|Q a;generalize A.aA e=b at*;obtain⟨Y,aa,ad⟩:=m.o8 f;have J:=((m.gz y).contDiffAt<|(b.symm.isOpen_inter_preimage y.1).mem_nhds ⟨b.map_source f,by rwa[a_,b.left_inv f]⟩).of_le jl;have K:∀c g,pf b (b a) c g=sf (Lc b a c) (Lc b a g):=λc g=>by rw[zb,b.left_inv f];rfl
 have n:=mo m y h k W V f;refine F1 m (b.map_source f) J λae ap=>?_;have L:=Dn (pT (λd=>j 2 (dl<|v d) a) λd=>j 2 (dl<|x d) a) Y aa ad (λc g=>by obtain⟨z,q⟩:=m.qv f;obtain⟨c,rfl⟩:=z.surjective c;obtain⟨g,rfl⟩:=z.surjective g;have q:∀c,z c=Lc b a c:=λc=>aE (. c) q;rw[q,q,m.jx f,m.jx f,<-n,<-n];exact nh J c g) (Lc b a ae)<|Lc b a ap;rw[vo,m.jx f,m.jx f,<-K,<-K,<-n,<-tK]at L;simp only[iC,Pi.pow_apply,R a];exact L
lemma rV(aM:ch 2 M)(W:∀N∈bw (H 2->S) M,μ.restrict N.source=an N)(X:∀q,KC<|A.aA q){E:M->M->Z}(Y:dZ 2 E){aQ:M->Z}(aa:eO A E aQ){r aS:O->M->Z}(ad:∀b,dh 2 M<|r b)(bB:∀b,eO A (dl<|r b)<|aS b)(aY:ja (λb=>∫a,(aQ a+aS b a)^2∂μ) so (𝓝 0)){u:M->Z}(a0:kg u 2 μ)(bC:ja (λb=>∫a,(r b a-u a)^2∂μ) so (𝓝 0)):∃g,dh 2 M g/\g=ᵐ[μ]u:=by
 have ae:∀b{F I},cm 2 E F I->cm 2 (λs m=>E s m+dl (r b) s m) F λa=>I a+r b a:=λb F I v=>⟨v.1,v.2.1.add (ad b).contMDiffOn,λs bD m z=>by simp only[dl,v.2.2 s bD m z];ring⟩;choose m bM a1 z usingλb=>HQ aM W X (aa.iv X (bB b) 1 (D'':=λs m=>E s m+dl (r b) s m) λa=>by rw[gp];exact C9 (Y.af a)<|(bU<|ad b).af a);simp only[fW]at a1;simp only[<-a1]at aY;have a2:∀b a,0<=m b a:=λb a=>let⟨q,Q⟩:=A.jh a;let⟨_,_,h,v⟩:=Y a;(z b q _ _ (ae b v) a h Q).1;have bV:∀d,∃(l:ib M)(g:M->Z),bF l/\d∈l/\f5 𝓘(Z,i8) 𝓘(Z,Z) ∞ g l/\∀ᵐa∂μ,a∈l->g a=u a:=λd=>by
  obtain⟨q,Q⟩:=A.jh d;obtain⟨F,I,bX,B⟩:=Y d;have z:=λb=>z b q _ _<|ae b B;have J:=X q;generalize A.aA q=e at*;obtain⟨ap,b1,n,K,aq,b2⟩:=EQ W J Q B.1 bX;have y:=et (e d) ap;have R:=AN (x:=e d) (ε:=ap);generalize dw (e d) ap=T at*;have a3:=e.symm.isOpen_inter_preimage B.1;have ar:=(e.continuousOn_symm.mono λp k=>(n k).1).aemeasurable (μ:=b8) y.measurableSet;have a4:∀{G:M->Z},bH G μ->(∀a,0<=G a)->bH (λp=>G<|e.symm p) (b8.restrict T)/\∫p in T,G (e.symm p)<=K*∫a,G a∂μ:=λb3 aa=>by have a':=b3.smul_measure_nnreal (c:=K);have bb:=a'.mono_measure aq;refine⟨bb.comp_aemeasurable ar,?_⟩;rw[<-ll ar bb.aestronglyMeasurable];exact(integral_mono_measure aq (Kf _ aa) a').trans (integral_smul_nnreal_measure _ _).le
  have bf:=λb=>J.gz<|ae b B;have b4:eN (Bl e) T:=mP.mul<|oi _ λbh _=>((CF aM J (ah bh 1)<|t•ah bh 1).continuousOn.mono λp k=>(n k).1).pow 2;obtain⟨D,b'⟩:=y.exists_bound_of_continuousOn b4;have bl:=(rs y<|(J.gz B).continuousOn.mono n).add<|((a0.smul_measure (c:=(K:qm)) Gq).mono_measure aq).comp_of_map ar;have:=Ht.2 (y.measure_lt_top (μ:=b8)).ne;obtain⟨l,h,ca,bm,cb,cc,ce⟩:=HR bL (IntegrableOn.locallyIntegrableOn<|IntegrableOn.mono_set (bl.integrable Kd) R) (λcr as cf cg=>ER y a3 n bf bl (zv (λb=>ir λ_=>de _) (λb=>by simpa using(a4 (G:=λa=>(r b a-u a)^2) (((ad b).continuous.memLp_of_hasCompactSupport<|.of_compactSpace _).sub a0).integrable_sq λ_=>de _).2)<|by simpa using bC.const_mul (K:Z)) (zv (λb=>ir λ_=>de _) (λb=>by have bo:=a4 (aR<|bM b)<|a2 b;refine(setIntegral_mono_on (rs y<|(Bm a3<|bf b).mono n).integrable_sq (bo.1.const_mul |D|) y.measurableSet λp k=>?_).trans<|(aH _ _).trans_le<|cA bo.2<|fB D;have:=(z b (e.symm p) (n k).2<|e.map_target (n k).1).2;rw[e.right_inv (n k).1]at this;exact this.trans<|gW ((kw _).trans<|(b' p k).trans<|kw D)<|a2 b _)<|by simpa using(aY.const_mul (K:Z)).const_mul |D|) as cf<|cg.trans R) (b0 b1);have ax:∀a∈e.source∩e⁻¹' l,a∈F/\e a∈T:=λa f=>⟨e.left_inv f.1▸(n<|R<|bm f.2).2,R<|bm f.2⟩;refine⟨e.source∩e⁻¹' l,λa=>cb (e a)-I a,e.isOpen_inter_preimage h,⟨Q,ca⟩,λa f=>((q5.2 cc.contDiffAt).comp a<|J.bW f.1).contMDiffWithinAt.sub<|(B.2.1 a (ax a f).1).mono λg L=>(ax g L).1,?_⟩;filter_upwards[lg.1 (b2 _<|ae_iff.1 ce)]with a f U;have N:=by_contra λv=>f ⟨U.1,(ax a U).2,λci=>v<|ci U.2⟩;simp[N,e.left_inv U.1]
 choose l g h V L ay using bV;have:=en W;have bp:∀d,∀a∈l d,g a a=g d a:=λd a f=>Measure.eqOn_open_of_ae_eq (μ:=μ) ((Ef ((h a).inter<|h d).measurableSet).2<|by filter_upwards[ay d,ay a]with p as D k using(D k.1).trans (as k.2).symm) ((h a).inter<|h d) ((L a).continuousOn.mono bt) ((L d).continuousOn.mono ck) ⟨V a,f⟩;refine⟨λa=>g a a,λd=>((L d).contMDiffAt<|(h d).mem_nhds<|V d).congr_of_eventuallyEq<|C_ ((h d).mem_nhds<|V d)<|bp d,?_⟩;obtain⟨cl,-,cp⟩:=gV.elim_nhds_subcover l λd _=>(h d).mem_nhds<|V d;filter_upwards[(ae_ball_iff cl.countable_toSet).2 λd _=>ay d]with a f;obtain⟨d,cq,br⟩:=oe.1 (cp<|c7 a);exact(bp d a br).trans<|f d cq br
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{M:Type}[aj M][al (H 2->S) M]{A:bz 2 M}[aC 𝓘(Z,H 2->S) ∞ M][dH M][bc M]
omit[dH M][bc M]in lemma eO.nS(g:∀h,KC<|A.aA h){c d e f:M->Z}(k:dh 2 M c)(l:dh 2 M d)(m:eO A (dl c) e)(n:eO A (dl d) f)(b:Z):eO A (dl λa=>c a+b*d a) λa=>e a+b*f a:=m.iv g n b λa=>(((bU k).af a).hasFDerivAt.add<|((bU l).af a).hasFDerivAt.const_mul b).congr_of_eventuallyEq (aw λp=>by simp only[dl,cP];ring)|>.fderiv
variable[aI M][bN M]{μ:b9 M}[aK μ]
omit[aC 𝓘(Z,H 2->S) ∞ M][dH M]in lemma dh.dX{f:M->Z}(b:dh 2 M f):kg f 2 μ:=b.continuous.memLp_of_hasCompactSupport<|bi _
omit[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M][dH M][bc M][bN M][aK μ]in lemma fR{a b:M->Z}(d:kg a 2 μ)(e:kg b 2 μ):inner Z (d.toLp a) (e.toLp b)=∫c,a c*b c∂μ:=by rw[L2.inner_def];refine bA ?_;filter_upwards[d.coeFn_toLp,e.coeFn_toLp]with c f g;simp[f,g,og]
omit[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M][dH M][bc M][bN M][aK μ]in lemma or{f g:M->Z}(d:kg f 2 μ)(e:kg g 2 μ):‖d.toLp f-e.toLp g‖^2=∫y,(f y-g y)^2∂μ:=by rw[<-wc,<-lL,fR];simp only[iC,sq]
lemma wp(d:ch 2 M)(e:∀f∈bw (H 2->S) M,μ.restrict f.source=an f)(k:∀l,KC<|A.aA l){b c g h:M->Z}(m:dh 2 M b)(n:dh 2 M c)(p:eO A (dl b) g)(q:eO A (dl c) h):∫a,b a*h a∂μ=∫a,c a*g a∂μ:=by rw[q.xX d e m,p.xX d e n];simp only[vn k _ (j 2 (dl b) _)]
lemma xW(f:ch 2 M)(g:∀b∈bw (H 2->S) M,μ.restrict b.source=an b){c a d:M->Z}(h:dh 2 M a)(k:eO A (dl c) d):En μ A a c=-∫e,a e*d e∂μ:=by rw[k.xX f g h,jr];rfl
lemma CL[d9 M](p:ch 2 M)(q:∀g∈bw (H 2->S) M,μ.restrict g.source=an g)(m:∀r,KC<|A.aA r):∃d≥0,∀a,dh 2 M a->μ.real jB*∫b,a b^2∂μ-(∫b,a b∂μ)^2<=d*En μ A a a:=by
 obtain⟨d,s⟩:=Bn (μ:=μ) p q m;have n:∀a,0<=En μ A a a:=λa=>ir λb=>by
  by_cases e:j 2 (dl a) b=0;.simp[e,bd]
  exact((cH m b).2.2.1 _ e).le
 refine⟨max d 0,Fb _ _,λa k=>?_⟩;have h:bH a μ:=aR k.continuous;have l:bH (λb=>a b^2) μ:=aR<|k.continuous.pow 2;have g:∀c,∫b,(a c-a b)^2∂μ=μ.real jB*a c^2-2*(∫b,a b∂μ)*a c+∫b,a b^2∂μ:=λc=>by
  have:∀b,(a c-a b)^2=a c^2-2*a c*a b+a b^2:=λb=>by ring
  simp only[this];rw[ct (f:=λb=>a c^2-2*a c*a b) ((we _).sub<|h.const_mul _) l,ik (we _)<|h.const_mul _,zw,aH,aW];ring
 have e:=s a k;simp only[g]at e;rw[ct (f:=λc=>μ.real jB*a c^2-2*(∫b,a b∂μ)*a c) ((l.const_mul _).sub<|h.const_mul _)<|we _,ik (l.const_mul _)<|h.const_mul _,aH,aH,zw,aW]at e;have u:=gW (Gn d 0)<|n a;have v:=fZ (Fb d 0)<|n a;nlinarith
lemma Bs[d9 M](n:ch 2 M)(z:∀E∈bw (H 2->S) M,μ.restrict E.source=an E)(s:∀ax,KC<|A.aA ax){e:M->Z}(h:kg e 2 μ)(T:∀U k,dh 2 M U->eO A (dl U) k->∫a,e a*k a∂μ=0):∃p:Z,e=ᵐ[μ]λ_=>p:=by
 obtain⟨F,ay,V,aM,q⟩:=xu n z s h T;let G:Z->Prop:=λu=>∀B>0,∃(b:M->Z)(c:dh 2 M b),En μ A b b<=u/\‖c.dX.toLp b-h.toLp e‖<=B;have aQ:G<|max F 1:=λB I=>by obtain⟨J,W⟩:=(q.eventually<|gt_mem_nhds<|pow_pos I 2).exists;refine⟨ay J,V J,(aM J).trans<|Gn _ _,?_⟩;rw[<-or (V J).dX h]at W;exact(lt_of_pow_lt_pow_left₀ 2 I.le W).le
 have aS:∀u>0,G u->G (5/8*u):=λu bM X B I=>by
  obtain⟨b,c,N,Y⟩:=X B I;obtain⟨k,q⟩:=eO.exists s (bU c);have aa:=(q.kA n).dX (μ:=μ);set K:=‖aa.toLp k‖;obtain⟨l,m,aY,ad⟩:=X (min B<|u/(4*(K+1))) (by positivity);obtain⟨v,D⟩:=eO.exists s (bU m);have Q:dh 2 M λa=>(1/2:Z)*(b a+1*l a):=ec.mul<|c.add<|ec.mul m;have a0:∫a,l a*k a∂μ=inner Z (m.dX.toLp l-h.toLp e) (aa.toLp k):=by rw[inner_sub_left,fR,fR,T b k c q,fJ]
  have a1:|∫a,l a*k a∂μ|<=u/4:=by rw[a0];refine(Ff _ _).trans<|(gW (ad.trans<|qn _ _)<|b5 _).trans ?_;change u/(4*(K+1))*K<=_;have:0<=K:=b5 _;rw[mO,H4 (by positivity)<|by norm_num];nlinarith
  refine⟨_,Q,?_,?_⟩
  .have a2:eO A (dl λa=>(1/2:Z)*(b a+1*l a)) λa=>k a+1*v a+-(1/2)*(k a+1*v a):=by
    have a3:(λa=>(1/2:Z)*(b a+1*l a))=λa=>b a+1*l a+-(1/2)*(b a+1*l a):=by funext a;ring
    rw[a3];exact(q.nS s c m D 1).nS s (c.add<|ec.mul m) (c.add<|ec.mul m) (q.nS s c m D 1)<|-(1/2)
   have x:∀{p ae:M->Z},dh 2 M p->dh 2 M ae->bH (λa=>p a*ae a) μ:=λap a4=>aR<|ap.continuous.mul a4.continuous;have d:=q.kA n;have L:=D.kA n;rw[xW n z c q]at N;rw[xW n z m D]at aY;have a':=wp n z s c m q D;rw[xW n z Q a2];have bb:(λa=>(1/2:Z)*(b a+1*l a)*(k a+1*v a+-(1/2)*(k a+1*v a)))=λa=>(1/4:Z)*(b a*k a+b a*v a+(l a*k a+l a*v a)):=by funext a;ring
   rw[bb,aH,ct (f:=λa=>b a*k a+b a*v a) (g:=λa=>l a*k a+l a*v a) ((x c d).add<|x c L)<|(x m d).add<|x m L,ct (x c d)<|x c L,ct (x m d)<|x m L,a'];linarith[(sy.1 a1).1]
  have bf:Q.dX.toLp _-h.toLp e=(1/2:Z)•((c.dX.toLp b-h.toLp e)+(m.dX.toLp l-h.toLp e)):=by simp only[<-wc,<-Jf,<-Gc];refine AQ _ _<|aw λa=>?_;simp only[iC,cP,di,aW];ring
  rw[bf,EU,xP<|by norm_num];linarith[Gr (c.dX.toLp b-h.toLp e) (m.dX.toLp l-h.toLp e),ad.trans (Bu _ _)]
 have bh:∀d:O,G<|(5/8)^d*max F 1:=λd=>by
  induction d with
   |zero=>simpa using aQ
   |succ d bl=>rw[pow_succ',l5];exact aS _ (by positivity) bl
 obtain⟨aq,bm,bo⟩:=CL (μ:=μ) n z s;choose b c N Y usingλd:O=>bh d (1/((d:Z)+1)) (by positivity);have ar:ja (λd=>(c d).dX.toLp<|b d) so<|𝓝<|h.toLp e:=nL.2<|zv (λ_=>b5 _) Y vZ;have y:kg (λ_:M=>(1:Z)) 2 μ:=memLp_const 1;have bp:μ.real jB*‖h.toLp e‖^2-inner Z (h.toLp e) (y.toLp _)^2<=0:=by
  have br:ja (λd:O=>aq*((5/8)^d*max F 1)) so<|𝓝 0:=by simpa using((tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(5/8:Z)) (by norm_num)<|by norm_num).mul_const<|max F 1).const_mul aq
  refine le_of_tendsto_of_tendsto (((ar.norm.pow 2).const_mul _).sub<|(ar.inner ky).pow 2) br<|aw λd=>?_;have:=(bo _<|c d).trans<|cA (N d) bm;simp only[<-lL,fR,jK];simpa only[sq]using this
 by_cases R:μ.real jB=0
 .have:μ=0:=by simpa[Jh,qm.toReal_eq_zero_iff]using R
  exact⟨0,by simp[this,Filter.EventuallyEq]⟩
 have bB:0<μ.real jB:=Db measureReal_nonneg<|Ne.symm R;set p:=inner Z (h.toLp e) (y.toLp _)/μ.real jB with ap;have bC:inner Z (y.toLp _) (y.toLp λ_:M=>(1:Z))=μ.real jB:=by rw[fR];simp
 have bD:‖h.toLp e-p•y.toLp _‖^2<=0:=by
  rw[norm_sub_sq_real,inner_smul_right,EU,l8,<-lL<|y.toLp _,bC,km,AL];have E:p*μ.real jB=inner Z (h.toLp e) (y.toLp _):=H5 _ R;rw[<-E]at bp⊢;have:μ.real jB*(‖h.toLp e‖^2-p^2*μ.real jB)<=0:=by nlinarith
  have:=nonpos_of_mul_nonpos_right this bB;nlinarith
 have as:=fo.1<|Fg.1<|kT dA|>.1 (Bv bD<|de _);refine⟨p,?_⟩;rw[<-Gc]at as;refine((MemLp.toLp_eq_toLp_iff _ _).1 as).trans<|aw λa=>?_;simp
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{M:Type}[aj M][al (H 2->S) M]{A:bz 2 M}[aC 𝓘(Z,H 2->S) ∞ M][dH M][bc M]
variable[aI M][bN M]{μ:b9 M}[aK μ]
lemma wL(r:ch 2 M)(s:∀p∈bw (H 2->S) M,μ.restrict p.source=an p)(u:∀v,KC<|A.aA v)(x:0<μ.real jB){l:Z}(J:0<=l)(y:∀h,dh 2 M h->μ.real jB*∫a,h a^2∂μ-(∫a,h a∂μ)^2<=l*En μ A h h){b c f g:M->Z}(d:dh 2 M b)(e:dh 2 M c)(k:eO A (dl b) f)(z:eO A (dl c) g)(B:∫a,b a∂μ=0)(D:∫a,c a∂μ=0)(m:kg f 2 μ)(n:kg g 2 μ):‖(d.dX (μ:=μ)).toLp b-(e.dX (μ:=μ)).toLp c‖<=l/μ.real jB*‖m.toLp f-n.toLp g‖:=by
 have q:dh 2 M λa=>b a+-1*c a:=d.add<|ec.mul e;have E:=y _ q;have F:∫a,(b a+-1*c a)∂μ=0:=by rw[ct (aR d.continuous)<|(aR e.continuous).const_mul<|-1,aH,B,D];simp
 have G:En μ A (λa=>b a+-1*c a) (λa=>b a+-1*c a)=-inner Z ((d.dX (μ:=μ)).toLp b-(e.dX (μ:=μ)).toLp c) (m.toLp f-n.toLp g):=by rw[xW r s q<|k.nS u d e z<|-1,<-wc,<-wc,fR];simp only[iC,CY,fW,qV]
 have I:∫a,(b a+-1*c a)^2∂μ=‖(d.dX (μ:=μ)).toLp b-(e.dX (μ:=μ)).toLp c‖^2:=by rw[or];simp only[CY,fW,qV]
 rw[F,G,I]at E;have K:=(sy.1<|Ff ((d.dX (μ:=μ)).toLp b-(e.dX (μ:=μ)).toLp c)<|m.toLp f-n.toLp g).1;rw[mO,xQ x];have L:μ.real jB*‖(d.dX (μ:=μ)).toLp b-(e.dX (μ:=μ)).toLp c‖^2<=l*(‖(d.dX (μ:=μ)).toLp b-(e.dX (μ:=μ)).toLp c‖*‖m.toLp f-n.toLp g‖):=by nlinarith
 rcases(b5<|(d.dX (μ:=μ)).toLp b-(e.dX (μ:=μ)).toLp c).eq_or_lt with k|k;.rw[<-k,iS];positivity
 exact le_of_mul_le_mul_left (by linarith) k
lemma Aa[d9 M](p:ch 2 M)(x:∀f∈bw (H 2->S) M,μ.restrict f.source=an f)(l:∀F,KC<|A.aA F){r:M->M->Z}{m:M->Z}(G:eO A r m)(y:kg m 2 μ):∃(c a:O->M->Z)(_:∀b,dh 2 M<|c b)(_:∀b,eO A (dl<|c b)<|a b)(I:∀b,kg (a b) 2 μ),ja (λb=>(I b).toLp<|a b) so (𝓝<|-y.toLp m):=by
 have J:∀{r a},eO A r a->∫h,a h∂μ=0:=λ⟨ap,_,aq,ar,K,L,_,f⟩=>by simpa only[f]using vE p x K L
 let N:g8 Z<|Lp Z 2 μ:={carrier:={k|∃c a,dh 2 M c/\eO A (dl c) a/\k=ᵐ[μ]a},zero_mem':=by have n:dh 2 M λ_=>(0:Z):=ec;obtain⟨a,e⟩:=eO.exists l (bU n);refine⟨_,_,n.add<|ec.mul n,e.nS l n n e<|-1,?_⟩;filter_upwards[Lp.coeFn_zero Z 2 μ]with h s;rw[s];simp,add_mem':=by rintro k Q⟨c,a,d,e,f⟩⟨as,ax,z,R,T⟩;refine⟨_,_,d.add<|ec.mul z,e.nS l d z R 1,?_⟩;filter_upwards[Lp.coeFn_add k Q,f,T]with h u v U;rw[u,cP,v,U,fW],smul_mem':=by rintro B k⟨c,a,d,e,f⟩;refine⟨_,_,d.add<|ec.mul d,e.nS l d d e<|B-1,?_⟩;filter_upwards[Lp.coeFn_smul B k,f]with h u v;rw[u,di,v,aW];ring};have V:-y.toLp m∈N.topologicalClosure:=by
  refine g8.neg_mem _ ?_;rw[<-g8.orthogonal_orthogonal_eq_closure,g8.mem_orthogonal];intro q W;have D:(Lp.memLp q).toLp q=q:=Lp.toLp_coeFn _ _;obtain⟨X,Y⟩:=Bs p x l (Lp.memLp q) λc a d e=>by have:=(g8.mem_orthogonal' _ _).1 W _ ⟨c,a,d,e,((e.kA p).dX (μ:=μ)).coeFn_toLp⟩;rwa[<-D,fR]at this
  rw[<-D,fR,bA (g:=λh=>X*m h)<|Y.mono λh s=>by simp only[s],aH,J G,fI]
 obtain⟨k,aa,ad⟩:=mem_closure_iff_seq_limit.1 V;choose c a d E ae using aa;exact⟨c,a,d,E,λb=>((E b).kA p).dX,ad.congr λb=>(Lp.toLp_coeFn (k b)<|Lp.memLp _).symm.trans<|AQ _ _<|ae b⟩
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{M:Type}[aj M][al (H 2->S) M]{A:bz 2 M}[aC 𝓘(Z,H 2->S) ∞ M][dH M][bc M]
lemma vB[d9 M](e:ch 2 M)(n:∀aM,KC<|A.aA aM){F:M->M->Z}(G:dZ 2 F):∃h,dh 2 M h/\dZ 2 (λk l=>F k l+dl h k l)/\eO A (λk l=>F k l+dl h k l) λ_=>0:=by
 letI:aI M:=borel M;haveI:bN M:=⟨d'⟩;obtain⟨c,_,r⟩:=h8 e;haveI:=en r;have I:0<c.real jB:=Go (jJ.measure_pos c univ_nonempty).ne'<|Gg c _;obtain⟨s,J⟩:=eO.exists n G;have Q:=J.kA e;obtain⟨R,v,ad,aQ,D,T⟩:=Aa e r n J (Q.dX (μ:=c));obtain⟨U,aS,aY⟩:=CL (μ:=c) e r n;let h:O->M->Z:=λa b=>R a b-(∫a0,R a a0∂c)/c.real jB;have x:∀a,dh 2 M<|h a:=λa=>(ad a).sub ec;have K:∀a,eO A (dl<|h a)<|v a:=λa=>by
  have:dl (h a)=dl (R a):=by funext k l;simp only[dl,h];ring
  rw[this];exact aQ a
 have ae:∀a,∫b,h a b∂c=0:=λa=>by simp only[h];rw[ik (aR (ad a).continuous)<|we _,zw,aW,li _ I.ne',fL]
 let L:O->Lp Z 2 c:=λa=>(x a).dX.toLp<|h a;have a1:∀a d,‖L a-L d‖<=U/c.real jB*‖(D a).toLp (v a)-(D d).toLp (v d)‖:=λa d=>wL e r n I aS aY (x a) (x d) (K a) (K d) (ae a) (ae d) _ _;have a2:CauchySeq L:=by
  have E:=T.cauchySeq;rw[Metric.cauchySeq_iff]at E⊢;intro a3 bD;have V:0<U/c.real jB+1:=by positivity
  obtain⟨a4,W⟩:=E (a3/(U/c.real jB+1)) (by positivity);refine⟨a4,λa a' d bb=>?_⟩;have:=W a a' d bb;rw[kx,lt_div_iff₀ V]at this;rw[kx];nlinarith[a1 a d,b5 ((D a).toLp (v a)-(D d).toLp (v d))]
 obtain⟨q,ap⟩:=cauchySeq_tendsto_of_complete a2;have aq:(Lp.memLp q).toLp q=q:=Lp.toLp_coeFn _ _;obtain⟨N,z,bf⟩:=rV e r n G J x K (u:=q) (by have:=(nL.1 T).pow 2;rw[Dd dA]at this;refine this.congr λa=>?_;rw[De,<-Jf,<-lL,fR];exact bA<|aw λb=>by simp only[cP];ring) (Lp.memLp q) (by have:=(nL.1 ap).pow 2;rw[Dd dA]at this;refine this.congr λa=>?_;rw[<-or (x a).dX<|Lp.memLp q,aq]);have bh:z.dX.toLp N=q:=by rw[<-aq];exact AQ _ _ bf
 obtain⟨B,X⟩:=eO.exists n (bU z);have ar:eO A (λk l=>F k l+dl N k l) λb=>s b+1*B b:=J.iv n X 1 λb=>by rw[gp];exact((G.af b).hasFDerivAt.add ((bU z).af b).hasFDerivAt).fderiv
 have bl:∀p,dh 2 M p->∫b,p b*(s b+1*B b)∂c=0:=λp m=>by obtain⟨as,Y⟩:=eO.exists n (bU m);have ax:=Y.kA e;have bm:ja (λa=>inner Z (L a)<|ax.dX.toLp as) so<|𝓝<|inner Z q<|ax.dX.toLp as:=ap.inner ky;have bo:ja (λa=>inner Z (m.dX.toLp p)<|(D a).toLp<|v a) so<|𝓝<|inner Z (m.dX.toLp p)<|-Q.dX.toLp s:=ky.inner T;have ay:=xc bm (bo.congr λa=>by rw[fR,fR];exact(wp e r n (x a) m (K a) Y).symm);rw[<-bh,inner_neg_right,fR,fR,wp e r n z m X Y]at ay;simp only[fW,CU];rw[ct (f:=λb=>p b*s b) (g:=λb=>p b*B b) (aR<|m.continuous.mul Q.continuous)<|aR<|m.continuous.mul (X.kA e).continuous,ay,add_neg_cancel]
 have aa:=ar.kA e;have W:=bl _ aa;have bp:∀b,s b+1*B b=0:=by have E:ai λb=>(s b+1*B b)*(s b+1*B b):=aa.continuous.mul aa.continuous;have:=(E.ae_eq_iff_eq c<|ak (y:=(0:Z))).1<|(Ei (λb=>mul_self_nonneg _)<|aR E).1 W;exactλb=>mul_self_eq_zero.1<|fN this b
 refine⟨N,z,λbr=>?_,by simpa only[bp]using ar⟩;obtain⟨bB,p,I,m⟩:=G br;exact⟨bB,λb=>p b+N b,I,m.1,m.2.1.add z.contMDiffOn,λk V l bC=>by simp only[m.2.2 k V l bC,dl];ring⟩
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{M:Type}[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M][dH M][bc M][d9 M]
lemma f8(y:ch 2 M){d:bz 2 M}(f:∀c,KC<|d.aA c){A:M->M->Z}(aq:dZ 2 A):∃u,dh 2 M u/\dZ 2 (λq r=>A q r+dl u q r)/\∃K,dZ 2 K/\∀a,j 2 K a=Jg d a (j 2 (λq r=>A q r+dl u q r) a):=by
 letI:aI M:=borel M;haveI:bN M:=⟨d'⟩;obtain⟨u,ar,D,bl,_,g,h,n,p,L,E⟩:=vB y f aq;replace E:=λa=>(E a).symm;refine⟨u,ar,D,Bg y λa=>?_⟩;set bm:=λq r=>A q r+dl u q r with bo;have N:∀a,∑b,∑e,wd 2 (dl<|g b) (dl<|h b) (dl<|g e) (dl<|h e) a=2*Pf (∑b,wg (j 2 (dl<|g b) a) (j 2 (dl<|h b) a)):=λa=>tK (λb=>j 2 (dl<|g b) a) λb=>j 2 (dl<|h b) a;have Q:∀a,Pf (∑b,wg (j 2 (dl<|g b) a) (j 2 (dl<|h b) a))<=0/\(Pf (∑b,wg (j 2 (dl<|g b) a) (j 2 (dl<|h b) a))=0->∀k l,(∑b,wg (j 2 (dl<|g b) a) (j 2 (dl<|h b) a)) k l=0):=by
  intro a;obtain⟨c,m⟩:=d.jh a;obtain⟨R,T,B,s⟩:=D a;obtain⟨as,ax,ay⟩:=(f c).o8 m;have F:ao Z ∞ (T∘(d.aA c).symm)<|d.aA c a:=((f c).gz s).contDiffAt<|((d.aA c).symm.isOpen_inter_preimage s.1).mem_nhds ⟨(d.aA c).map_source m,by rw[a_,(d.aA c).left_inv m];exact B⟩;refine BU (pT _ _) ((vo _ _).trans<|E a) as ax ay λk l=>?_;obtain⟨U,V⟩:=(f c).qv m;obtain⟨k,rfl⟩:∃G,Lc (d.aA c) a G=k:=by rw[<-V];exact U.surjective k
  obtain⟨l,rfl⟩:∃G,Lc (d.aA c) a G=l:=by rw[<-V];exact U.surjective l
  have z:=mo (f c) s n p (λa I=>by rw[<-oI f I];exact L a) B m;rw[(f c).jx m,(f c).jx m,<-z,<-z,<-fg,<-fg];exact nh (F.of_le jl) k l
 have aM:∀a,∑b,∑e,wd 2 (dl<|g b) (dl<|h b) (dl<|g e) (dl<|h e) a=0:=by
  obtain⟨aQ,bp,W⟩:=h8 y;haveI:=en W;have v:∀{k l:M->Z},dh 2 M k->dh 2 M l->ai (br 2 (dl k)<|dl l):=λaS aY=>(dQ y (bU aS)<|bU aY).continuous;have a0:ai λa=>-∑b,∑e,wd 2 (dl<|g b) (dl<|h b) (dl<|g e) (dl<|h e) a:=(gL _ λb _=>gL _ λe _=>(((v (n b)<|p b).mul<|v (n e)<|p e).sub<|(v (n b)<|n e).mul<|v (p b)<|p e).add<|(v (n b)<|p e).mul<|v (p b)<|n e).neg;have a1:∀a,0<=-∑b,∑e,wd 2 (dl<|g b) (dl<|h b) (dl<|g e) (dl<|h e) a:=λa=>by rw[N];linarith[(Q a).1]
  intro a;by_contra a2;have X:=a0.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ:=aQ) (bi _) a1 (x:=a)<|wf.2 a2;rw[mQ,pP y W n p n p,lF]at X;exact X.false
 obtain⟨c,m⟩:=d.jh a;obtain⟨R,T,B,s⟩:=D a;have a3:bF<|R∩(d.aA c).source:=s.1.inter (d.aA c).open_source;have Y:=s.b6 a3 bt;obtain⟨aa,a4,a',ad,bb⟩:=xv (f c) Y m ⟨B,m⟩ ((f c).gz Y) λae J k l=>by have F:=(d.aA c).map_target J.1;have z:=mo (f c) s n p (λa I=>by rw[<-oI f I];exact L a) J.2.1 F k l;rw[(d.aA c).right_inv J.1]at z;rw[z];refine(Q _).2 ?_ _ _;linarith[N ((d.aA c).symm ae),aM ((d.aA c).symm ae)]
 have bf:bF<|aa∩(d.aA c).source:=ad.1.inter (d.aA c).open_source;exact⟨aa∩(d.aA c).source,a4,⟨a',m⟩,ad.b6 bf bt,λbh ap=>by rw[oI f ap.2];exact bb bh ap.1⟩
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
def a6(a b c d:(H 2->S)→L[Z]Z):Z:=bd 2 a b*bd 2 c d-bd 2 a c*bd 2 b d+bd 2 a d*bd 2 b c
lemma w9(a b c d:(H 2->S)→L[Z]Z):a6 b a c d=-a6 a b c d:=by rw[a6,a6,aB b a];ring
lemma CP(a b c d:(H 2->S)→L[Z]Z):a6 a c b d=-a6 a b c d:=by rw[a6,a6,aB c b];ring
lemma CQ(a b c d:(H 2->S)→L[Z]Z):a6 a b d c=-a6 a b c d:=by rw[a6,a6,aB d c];ring
variable{M:Type}[aj M][al (H 2->S) M]
abbrev aX(M:Type):=M->(H 2->S)→L[Z]Z
def Cl(c:aX M):Prop:=∃D,dZ 2 D/\∀y,j 2 D y=c y
def Ex(c:aX M):Prop:=∃F,dh 2 M F/\∀y,j 2 (dl F) y=c y
section
variable[aC 𝓘(Z,H 2->S) ∞ M]
lemma Ex.cl{a:aX M}(h:Ex a):Cl a:=let⟨F,d,e⟩:=h;⟨dl F,bU d,e⟩
lemma Cl.iv{h k:aX M}(u:Cl h)(v:Cl k)(b c:Z):Cl<|b•h+c•k:=by
 obtain⟨l,m,x⟩:=u;obtain⟨n,p,y⟩:=v;refine⟨λd e=>b*l d e+c*n d e,λq=>?_,λa=>?_⟩;.obtain⟨z,A,B,f⟩:=m q;obtain⟨D,E,F,g⟩:=p q;refine⟨z∩D,λa=>b*A a+c*E a,⟨B,F⟩,f.1.inter g.1,(sv.mul<|f.2.1.mono bt).add<|sv.mul<|g.2.1.mono ck,λd r e s=>?_⟩;simp only[f.2.2 d r.1 e s.1,g.2.2 d r.2 e s.2];ring
 have:=((m.af a).hasFDerivAt.const_mul b).add<|(p.af a).hasFDerivAt.const_mul c;refine this.fderiv.trans ?_;change b•j 2 l a+c•j 2 n a=_;rw[x,y];rfl
lemma Ex.iv{d e:aX M}(l:Ex d)(m:Ex e)(b c:Z):Ex<|b•d+c•e:=by
 obtain⟨f,g,n⟩:=l;obtain⟨h,k,p⟩:=m;refine⟨λa=>b*f a+c*h a,(ec.mul g).add<|ec.mul k,λa=>?_⟩;have:=(((bU g).af a).hasFDerivAt.const_mul b).add<|((bU k).af a).hasFDerivAt.const_mul c;refine(this.congr_of_eventuallyEq<|aw λq=>?_).fderiv.trans ?_;.simp only[dl,cP];ring
 change b•j 2 (dl f) a+c•j 2 (dl h) a=_;rw[n,p];rfl
lemma Cl.wk:Cl (0:aX M):=by refine⟨dl λ_=>0,bU ec,λy=>?_⟩;simp[j,dl]
def Hb(M:Type)[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M]:g8 Z (aX M)where
 carrier:={b|Cl b}
 zero_mem':=Cl.wk
 add_mem' a c:=by simpa using Cl.iv a c 1 1
 smul_mem' d b a:=by simpa using Cl.iv a a d 0
def j9(M:Type)[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M]:g8 Z (aX M)where
 carrier:={b|Ex b}
 zero_mem':=⟨λ_=>0,ec,λe=>by simp[j,dl]⟩
 add_mem' a c:=by simpa using Ex.iv a c 1 1
 smul_mem' d b a:=by simpa using Ex.iv a a d 0
lemma Cl.gl(e:ch 2 M){b c:aX M}(d:Cl b)(f:Cl c):ai λa=>bd 2 (b a)<|c a:=by
 obtain⟨g,h,k⟩:=d;obtain⟨l,m,n⟩:=f;have d:(λa=>bd 2 (b a)<|c a)=br 2 g l:=by funext a;rw[br,k,n]
 rw[d];exact(dQ e h m).continuous
lemma Cl.eC(a:ch 2 M){g h k l:aX M}(c:Cl g)(d:Cl h)(e:Cl k)(f:Cl l):ai λy=>a6 (g y) (h y) (k y)<|l y:=(((c.gl a d).mul<|e.gl a f).sub<|(c.gl a e).mul<|d.gl a f).add<|(c.gl a f).mul<|d.gl a e
end
variable[aI M]
def Nn(b:b9 M)(c d e f:aX M):Z:=∫y,a6 (c y) (d y) (e y) (f y)∂b
def Qq(b:b9 M)(c d:aX M):Z:=∫y,bd 2 (c y) (d y)∂b
variable{μ:b9 M}
lemma c8(a b c d:aX M):Nn μ b a c d=-Nn μ a b c d:=by simp only[Nn,<-mQ,w9 (a _) (b _)]
lemma ek(c a b d:aX M):Nn μ c b a d=-Nn μ c a b d:=by simp only[Nn,<-mQ,CP _ (a _) (b _)]
lemma ez(c d a b:aX M):Nn μ c d b a=-Nn μ c d a b:=by simp only[Nn,<-mQ,CQ _ _ (a _) (b _)]
variable[aC 𝓘(Z,H 2->S) ∞ M][bN M][dH M][bc M][aK μ]
lemma wq(h:ch 2 M){d e a b c:aX M}(n:Cl d)(p:Cl e)(k:Cl a)(l:Cl b)(m:Cl c)(f g:Z):Nn μ (f•d+g•e) a b c=f*Nn μ d a b c+g*Nn μ e a b c:=by rw[Nn,Nn,Nn,<-aH,<-aH,<-ct ((aR<|n.eC h k l m).const_mul f)<|(aR<|p.eC h k l m).const_mul g];refine bA<|aw λq=>?_;simp only[cP,di,a6,c5,bv];ring
lemma q_(f:ch 2 M)(g:∀a∈bw (H 2->S) M,μ.restrict a.source=an a){b c d e:aX M}(h:Ex b)(k:Cl c)(l:Cl d)(m:Cl e):Nn μ b c d e=0:=by obtain⟨x,n,a⟩:=h;obtain⟨y,p,q⟩:=k;obtain⟨z,r,s⟩:=l;obtain⟨A,u,v⟩:=m;have:=qJ f g p r u n;simpa only[Nn,a6,wd,br,a,q,s,v]using this
lemma Do(d:ch 2 M)(e:∀a∈bw (H 2->S) M,μ.restrict a.source=an a){b c:aX M}(f:Ex b)(g:Cl c):Qq μ b c=0:=by obtain⟨m,h,a⟩:=f;obtain⟨n,k,l⟩:=g;have:=no d e k h;simpa only[Qq,br,a,l]using this
variable{A:bz 2 M}
def JF(A:bz 2 M)(b:aX M):aX M:=λy=>Jg A y<|b y
def Hm(A:bz 2 M)(a:aX M):Prop:=Cl a/\Cl (JF A a)
lemma xY(b:∀c,KC<|A.aA c)(a:aX M):JF A (JF A a)=-a:=dB λy=>(cH b y).1 _
lemma tO(e:∀f,KC<|A.aA f)(a b:aX M)(s d:Z):JF A (s•a+d•b)=s•JF A a+d•JF A b:=dB λy=>(cH e y).2.2.2 _ _ _ _
lemma Hm.J(c:∀d,KC<|A.aA d){a:aX M}(h:Hm A a):Hm A<|JF A a:=by
 refine⟨h.2,?_⟩;rw[xY c];have:=Cl.iv h.1 h.1 (-1) 0;rw[g7,cO]at this;have e:-a=(-1:Z)•a:=by funext y;ext v;simp
 rw[e];exact this
lemma Hm.iv(g:∀h,KC<|A.aA h){c d:aX M}(e:Hm A c)(f:Hm A d)(a b:Z):Hm A<|a•c+b•d:=⟨e.1.iv f.1 a b,by rw[tO g];exact e.2.iv f.2 a b⟩
lemma Cl.f8[d9 M](l:ch 2 M)(m:∀n,KC<|A.aA n){c:aX M}(p:Cl c):∃d,Ex d/\Hm A (c+d):=by
 obtain⟨q,e,r⟩:=p;obtain⟨b,f,s,u,v,x⟩:=ab.f8 l m e;have g:∀a,j 2 (λh k=>q h k+dl b h k) a=c a+j 2 (dl b) a:=λa=>by rw[<-r];exact((e.af a).hasFDerivAt.add ((bU f).af a).hasFDerivAt).fderiv
 exact⟨λa=>j 2 (dl b) a,⟨b,f,λ_=>d'⟩,⟨_,s,g⟩,u,v,λa=>by rw[x,g];rfl⟩
lemma HF(c:∀d,KC<|A.aA d)(a b:aX M):Qq μ (JF A a) (JF A b)=Qq μ a b:=by simp only[Qq,JF,(cH c _).2.1]
lemma HE(g:ch 2 M)(r:∀s,KC<|A.aA s){b c d e:aX M}(h:Hm A b)(k:Hm A c)(l:Hm A d)(m:Hm A e):Nn μ (JF A b) c d e+Nn μ b (JF A c) d e+Nn μ b c (JF A d) e+Nn μ b c d (JF A e)=0:=by have n:=aR (μ:=μ)<|h.2.eC g k.1 l.1 m.1;have p:=aR (μ:=μ)<|h.1.eC g k.2 l.1 m.1;have q:=aR (μ:=μ)<|h.1.eC g k.1 l.2 m.1;have u:=aR (μ:=μ)<|h.1.eC g k.1 l.1 m.2;rw[Nn,Nn,Nn,Nn,<-ct n p,<-ct (f:=λy=>a6 (JF A b y) (c y) (d y) (e y)+a6 (b y) (JF A c y) (d y) (e y)) (n.add p) q,<-ct (f:=λy=>a6 (JF A b y) (c y) (d y) (e y)+a6 (b y) (JF A c y) (d y) (e y)+a6 (b y) (c y) (JF A d y) (e y)) ((n.add p).add q) u];rw[<-qU M Z (μ:=μ)];refine bA<|aw λy=>?_;simp only[a6,JF,oL r];ring
lemma Hm.eq_zero_of_Qq(f:ch 2 M)(g:∀d∈bw (H 2->S) M,μ.restrict d.source=an d)(e:∀h,KC<|A.aA h){b:aX M}(c:Hm A b)(k:Qq μ b (JF A b)=0):b=0:=by
 haveI:=en g;have l:∀a,0<=bd 2 (b a) (JF A b a):=λa=>by
  by_cases c:b a=0;.simp[c,bd]
  exact((cH e a).2.2.1 _ c).le
 funext a;by_contra m;have n:=(c.1.gl f c.2).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ:=μ) (bi _) l (x:=a) ((cH e a).2.2.1 _ m).ne';exact n.ne' k
lemma Hm.eq_zero_of_ex(b:ch 2 M)(c:∀d∈bw (H 2->S) M,μ.restrict d.source=an d)(f:∀g,KC<|A.aA g){a:aX M}(e:Hm A a)(h:Ex a):a=0:=e.eq_zero_of_Qq b c f<|Do b c h e.2
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{M:Type}[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M][aI M][bN M][dH M][bc M]{μ:b9 M}[aK μ]
lemma Cl.bg{a b:aX M}(h:Cl a)(d:Cl b):Cl<|a+b:=(Hb M).add_mem h d
lemma Cl.bS{a b:aX M}(h:Cl a)(d:Cl b):Cl<|a-b:=(Hb M).sub_mem h d
lemma Ex.bg{a b:aX M}(h:Ex a)(d:Ex b):Ex<|a+b:=(j9 M).add_mem h d
lemma Ex.bS{a b:aX M}(h:Ex a)(d:Ex b):Ex<|a-b:=(j9 M).sub_mem h d
lemma qw(f:ch 2 M){d e a b c:aX M}(g:Cl d)(h:Cl e)(k:Cl a)(l:Cl b)(m:Cl c):Nn μ (d+e) a b c=Nn μ d a b c+Nn μ e a b c:=by simpa using wq (μ:=μ) f g h k l m 1 1
lemma kU(f:ch 2 M){a b c d e:aX M}(g:Cl a)(h:Cl b)(k:Cl c)(l:Cl d)(m:Cl e):Nn μ a (b+c) d e=Nn μ a b d e+Nn μ a c d e:=by rw[c8<|b+c,qw f h k g l m,c8 a b,c8 a c];ring
lemma oP(f:ch 2 M){a b c d e:aX M}(g:Cl a)(h:Cl b)(k:Cl c)(l:Cl d)(m:Cl e):Nn μ a b (c+d) e=Nn μ a b c e+Nn μ a b d e:=by rw[ek a<|c+d,kU f g k l h m,ek a b c,ek a b d];ring
lemma kV(f:ch 2 M){a b c d e:aX M}(g:Cl a)(h:Cl b)(k:Cl c)(l:Cl d)(m:Cl e):Nn μ a b c (d+e)=Nn μ a b c d+Nn μ a b c e:=by rw[ez a b<|d+e,oP f g h l m k,ez a b c d,ez a b c e];ring
lemma pN(f:ch 2 M)(m:∀a∈bw (H 2->S) M,μ.restrict a.source=an a){g b c d e:aX M}(n:Cl b)(a:Ex (g-b))(h:Cl c)(k:Cl d)(l:Cl e):Nn μ g c d e=Nn μ b c d e:=by have:=qw (μ:=μ) f n a.cl h k l;rwa[q_ f m a h k l,cO,Df]at this
lemma bO(g:ch 2 M)(h:∀k∈bw (H 2->S) M,μ.restrict k.source=an k){u a l b d c δ e:aX M}(m:Cl a)(z:Ex (u-a))(n:Cl b)(v:Ex (l-b))(p:Cl c)(s:Ex (d-c))(q:Cl e)(r:Ex (δ-e)):Nn μ u l d δ=Nn μ a b c e:=by
 have f:∀{x y:aX M},Cl y->Ex (x-y)->Cl x:=λA k=>by have:=A.bg k.cl;rwa[Df]at this
 rw[pN g h m z (f n v) (f p s)<|f q r,<-jr<|Nn μ a l d δ,<-c8 a l,pN g h n v m (f p s)<|f q r,c8 a b,jr,<-jr<|Nn μ a b d δ,<-ek a b d,c8 d a b,pN g h p s m n<|f q r,c8 a c b,jr,ek a b c,jr,<-jr<|Nn μ a b c δ,<-ez a b c δ,ek a δ b,c8 δ a b,pN g h q r m n p,c8 a e b,ek a b e,ez a b c e];ring
def mg(a:g8 Z (aX M))(b:aX M):Prop:=∃x∈a,Ex (b-x)
structure fQ(μ:b9 M)(b c:g8 Z (aX M))(g h k l:aX M)(K s u:Z):Prop where
 fu:∀a∈b,Cl a
 gf:∀a∈c,Cl a
 B8:∀a,Cl a->∃x∈b,∃y∈c,Ex (a-(x+y))
 nX:∀x∈b,∀e∈b,∀p∈b,∀m,Cl m->Nn μ x e p m=0
 nY:∀x∈c,∀e∈c,∀p∈c,∀m,Cl m->Nn μ x e p m=0
 fk:∀x∈b,∀e∈b,∀y∈c,∀q∈c,Nn μ x e y q=Nn μ x e k l*Nn μ g h y q
 ko:g∈b
 oz:h∈b
 j8:k∈c
 mK:l∈c
 te:Nn μ g h k l=1
 om:∀a f,Cl a->Cl f->Qq μ a f=K*Nn μ a f k l+s*Nn μ a f g h-u*(Nn μ a f g k+Nn μ a f h l)
variable{e f:g8 Z (aX M)}{a c b d:aX M}{K h g:Z}
lemma eE(k n l m:aX M):Nn μ l m k n=Nn μ k n l m:=by rw[ek l k m,c8 k l m,ez k l n m,ek k n l];ring
lemma fQ.symm(k:fQ μ e f a c b d K h g):fQ μ f e b d a c h K (-g)where
 fu:=k.gf
 gf:=k.fu
 B8 l p:=by obtain⟨m,q,n,r,A⟩:=k.B8 l p;exact⟨n,r,m,q,by rwa[v_ n m]⟩
 nX:=k.nY
 nY:=k.nX
 fk m q u v n r x y:=by rw[eE,k.fk n r x y m q u v,eE m u,eE b d];exact og _ _
 ko:=k.j8
 oz:=k.mK
 j8:=k.ko
 mK:=k.oz
 te:=by rw[eE];exact k.te
 om l s p z:=by rw[k.om l s p z,ez l s b a,ez l s d c];ring
lemma mg.cl(l:∀k∈e,Cl k){k:aX M}(m:mg e k):Cl k:=by obtain⟨x,p,q⟩:=m;have:=(l x p).bg q.cl;rwa[Df]at this
lemma h_{k:aX M}(l:k∈e):mg e k:=⟨k,l,by rw[fL];exact(j9 M).zero_mem⟩
lemma fQ.DU(k:fQ μ e f a c b d K h g)(r:ch 2 M)(s:∀l∈bw (H 2->S) M,μ.restrict l.source=an l){x x' x'' δ:aX M}(u:mg e x)(v:mg e x')(y:mg e x'')(m:Cl δ):Nn μ x x' x'' δ=0:=by obtain⟨B,n,l⟩:=u;obtain⟨D,p,z⟩:=v;obtain⟨E,q,A⟩:=y;rw[bO r s (k.fu _ n) l (k.fu _ p) z (k.fu _ q) A m (δ:=δ)<|by rw[fL];exact(j9 M).zero_mem];exact k.nX _ n _ p _ q _ m
lemma fQ.GO(k:fQ μ e f a c b d K h g)(n:ch 2 M)(p:∀l∈bw (H 2->S) M,μ.restrict l.source=an l){q r s u:aX M}(F:mg e q)(G:mg e r)(I:mg f s)(J:mg f u):Nn μ q r s u=Nn μ q r b d*Nn μ a c s u:=by
 have m:∀{v:aX M},Ex<|v-v:=λ{v}=>by rw[fL];exact(j9 M).zero_mem
 obtain⟨L,x,l⟩:=F;obtain⟨N,y,B⟩:=G;obtain⟨Q,z,D⟩:=I;obtain⟨R,A,E⟩:=J;rw[bO n p (k.fu _ x) l (k.fu _ y) B (k.gf _ z) D (k.gf _ A) E,bO n p (k.fu _ x) l (k.fu _ y) B (k.gf _ k.j8) m (k.gf _ k.mK) m,bO n p (k.fu _ k.ko) m (k.fu _ k.oz) m (k.gf _ z) D (k.gf _ A) E];exact k.fk _ x _ y _ z _ A
lemma fQ.td(B:fQ μ e f a c b d K h g)(q:ch 2 M)(ae:∀ap∈bw (H 2->S) M,μ.restrict ap.source=an ap){y m r n k p l s:aX M}(I:mg e y)(J:mg e m)(L:mg e r)(V:mg e n)(N:mg f k)(Q:mg f p)(R:mg f l)(W:mg f s):Nn μ (y+k) (m+p) (r+l) (n+s)=Nn μ y m l s-Nn μ y r p s+Nn μ y n p l+Nn μ m r k s-Nn μ m n k l+Nn μ r n k p:=by
 have F:=I.cl B.fu;have D:=J.cl B.fu;have z:=L.cl B.fu;have u:=V.cl B.fu;have G:=N.cl B.gf;have E:=Q.cl B.gf;have A:=R.cl B.gf;have v:=W.cl B.gf;have T:=λ{X Y aa ad:aX M}=>B.DU (x:=X) (x':=Y) (x'':=aa) (δ:=ad) q ae;have U:=λ{X Y aa ad:aX M}=>B.symm.DU (x:=X) (x':=Y) (x'':=aa) (δ:=ad) q ae;rw[qw q F G (D.bg E) (z.bg A)<|u.bg v];simp only[kU q F D E (z.bg A) (u.bg v),kU q G D E (z.bg A) (u.bg v),oP q F D z A (u.bg v),oP q F E z A (u.bg v),oP q G D z A (u.bg v),oP q G E z A (u.bg v),kV q F D z u v,kV q F D A u v,kV q F E z u v,kV q F E A u v,kV q G D z u v,kV q G D A u v,kV q G E z u v,kV q G E A u v];rw[T I J L u,T I J L v,ez y m n l,T I J V A,ek y r p n,ez y r n p,T I L V E,ek y r p s,ez y p n l,ek y n p l,c8 p y l s,ek p l y s,ez p l s y,U Q R W F,c8 m k r n,ek m r k n,ez m r n k,T J L V G,c8 m k r s,ek m r k s,c8 m k l n,ez m k n l,ek m n k l,c8 m k l s];have t1:Nn μ m k l s=0:=by rw[c8 k m,ek k l m,ez k l s m,U N R W D];simp
 have t2:Nn μ k p r n=Nn μ r n k p:=eE _ _ _ _;have t3:Nn μ k p r s=0:=by rw[ez k p s r,U N Q W z,lF]
 have t4:Nn μ k p l n=0:=U N Q R u;have t5:Nn μ k p l s=0:=U N Q R v;linarith
lemma d7{n:aX M}:n∈e⊔j9 M↔mg e n:=by rw[g8.mem_sup];exact⟨λ⟨x,l,z,p,m⟩=>⟨x,l,by rw[<-m,eg];exact p⟩,λ⟨x,l,m⟩=>⟨x,l,_,m,by abel⟩⟩
lemma fQ.Ew(k:fQ μ e f a c b d K h g)(m:ch 2 M)(n:∀A∈bw (H 2->S) M,μ.restrict A.source=an A){R T U V:aX M}(s:Ex (R-a))(u:Ex (T-c))(v:Ex (U-b))(x:Ex (V-d)):fQ μ (e⊔j9 M) (f⊔j9 M) R T U V K h g:=by
 have l:∀{J:aX M},Ex<|J-J:=λ{J}=>by rw[fL];exact(j9 M).zero_mem
 have B:=k.fu _ k.ko;have D:=k.fu _ k.oz;have E:=k.gf _ k.j8;have F:=k.gf _ k.mK;refine⟨λy L=>(d7.1 L).cl k.fu,λy L=>(d7.1 L).cl k.gf,λy q=>?_,λG p W r aa N ad Q=>k.DU m n (d7.1 p) (d7.1 r) (d7.1 N) Q,λG p W r aa N ad Q=>k.symm.DU m n (d7.1 p) (d7.1 r) (d7.1 N) Q,λG p W r X I ax Y=>?_,d7.2 ⟨_,k.ko,s⟩,d7.2 ⟨_,k.oz,u⟩,d7.2 ⟨_,k.j8,v⟩,d7.2 ⟨_,k.mK,x⟩,?_,λy ae q z=>?_⟩;.obtain⟨G,p,X,I,A⟩:=k.B8 y q;exact⟨G,iN p,X,iN I,A⟩
 .have ap:=(d7.1 p).cl k.fu;have aq:=(d7.1 r).cl k.fu;have ar:=(d7.1 I).cl k.gf;have as:=(d7.1 Y).cl k.gf;rw[k.GO m n (d7.1 p) (d7.1 r) (d7.1 I)<|d7.1 Y,bO m n ap l aq l E v F x,bO m n B s D u ar l as l]
 .rw[bO m n B s D u E v F x,k.te]
 rw[k.om y ae q z,bO m n q l z l E v F x,bO m n q l z l B s D u,bO m n q l z l B s E v,bO m n q l z l D u F x]
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{M:Type}[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M][aI M][bN M][dH M][bc M]{μ:b9 M}[aK μ]{A:bz 2 M}{e f:g8 Z (aX M)}{a c b d:aX M}{K h g:Z}
def JL(l:∀m,KC<|A.aA m):aX M→ₗ[Z]aX M where
 toFun:=JF A
 map_add' k n:=by simpa using tO l k n 1 1
 map_smul' p k:=by simpa using tO l k k p 0
def i5(m:∀r,KC<|A.aA r)(l:g8 Z (aX M)):g8 Z (aX M)where
 carrier:={n|n∈l/\Hm A n}
 zero_mem':=⟨l.zero_mem,Cl.wk,by have:JF A (0:aX M)=0:=(JL m).map_zero;rw[this];exact Cl.wk⟩
 add_mem' k p:=⟨l.add_mem k.1 p.1,by simpa using k.2.iv m p.2 1 1⟩
 smul_mem' q n k:=⟨l.smul_mem q k.1,by simpa using k.2.iv m k.2 q 0⟩
lemma uM(k:Z)(l m n p:aX M):Nn μ (k•l) m n p=k*Nn μ l m n p:=by rw[Nn,Nn,<-aH];refine bA<|aw λy=>?_;simp only[di,a6,bv];ring
lemma lP(l:Z)(m k n p:aX M):Nn μ m (l•k) n p=l*Nn μ m k n p:=by rw[c8<|l•k,uM,c8 m k];ring
lemma uN(m:Z)(k n l p:aX M):Nn μ k n (m•l) p=m*Nn μ k n l p:=by rw[ek k<|m•l,lP,ek k n l];ring
lemma yt(n:Z)(k l p m:aX M):Nn μ k l p (n•m)=n*Nn μ k l p m:=by rw[ez k l<|n•m,uN,ez k l p m];ring
lemma AZ(k l m:aX M):Nn μ 0 k l m=0:=by simpa using uM (μ:=μ) 0 0 k l m
lemma GI(k l m:aX M):Nn μ k 0 l m=0:=by simpa using lP (μ:=μ) 0 k 0 l m
lemma xZ(k l m:aX M):Nn μ k l 0 m=0:=by simpa using uN (μ:=μ) 0 k l 0 m
lemma GJ(k l m:aX M):Nn μ k l m 0=0:=by simpa using yt (μ:=μ) 0 k l m 0
lemma fQ.tb(k:fQ μ e f a c b d K h g)(y:ch 2 M)(z:∀B∈bw (H 2->S) M,μ.restrict B.source=an B){p u v x:aX M}(n:p∈e)(q:u∈e)(r:v∈f)(s:x∈f):Qq μ (p+v) (u+x)=K*Nn μ p u b d+h*Nn μ a c v x+g*((Nn μ p a b d*Nn μ a c x b+Nn μ p c b d*Nn μ a c x d)-(Nn μ u a b d*Nn μ a c v b+Nn μ u c b d*Nn μ a c v d)):=by have l:=λ{p}(n:p∈e)=>h_ n;have m:=λ{p}(n:p∈f)=>h_ n;have D:=k.td y z (l n) (l q) (l e.zero_mem) (l e.zero_mem) (m r) (m s) (m k.j8)<|m k.mK;have E:=k.td y z (l n) (l q) (l k.ko) (l k.oz) (m r) (m s) (m f.zero_mem)<|m f.zero_mem;have F:=k.td y z (l n) (l q) (l k.ko) (l e.zero_mem) (m r) (m s) (m f.zero_mem)<|m k.j8;have G:=k.td y z (l n) (l q) (l k.oz) (l e.zero_mem) (m r) (m s) (m f.zero_mem)<|m k.mK;simp only[AZ,GI,xZ,GJ,od,cO,fJ,IU]at D E F G;rw[k.om _ _ ((k.fu _ n).bg<|k.gf _ r)<|(k.fu _ q).bg<|k.gf _ s,D,E,F,G,k.fk _ n _ k.ko _ s _ k.j8,k.fk _ n _ k.oz _ s _ k.mK,k.fk _ q _ k.ko _ r _ k.j8,k.fk _ q _ k.oz _ r _ k.mK];ring
variable[d9 M]
lemma Cl.bs(q:ch 2 M)(n:∀r,KC<|A.aA r){l:g8 Z (aX M)}(s:j9 M<=l)(u:∀k∈l,Cl k){k:aX M}(p:k∈l):∃m∈i5 n l,Ex (m-k):=by obtain⟨m,v,x⟩:=(u k p).f8 q n;exact⟨k+m,⟨l.add_mem p<|s v,x⟩,by rwa[eg]⟩
lemma fQ.Ds(p:fQ μ e f a c b d K h g)(u:ch 2 M)(E:∀n∈bw (H 2->S) M,μ.restrict n.source=an n)(l:∀X,KC<|A.aA X)(Y:j9 M<=e)(aa:j9 M<=f)(ad:Hm A a)(ae:Hm A c):∃(m:(i5 l e×i5 l f)→ₗ[Z]aX M)(v:(i5 l e×i5 l f)→ₗ[Z](i5 l e×i5 l f)),(∀k,m k=(k.1:aX M)+(k.2:aX M))/\(∀k,Hm A<|m k)/\ig m/\∀k,m (v k)=JF A (m k):=by
 obtain⟨m,x⟩:∃m:(i5 l e×i5 l f)→ₗ[Z]aX M,∀k,m k=(k.1:aX M)+(k.2:aX M):=⟨(i5 l e).subtype.coprod (i5 l f).subtype,λ_=>d'⟩;have L:∀k,Hm A<|m k:=λk=>by rw[x];simpa only[gp]using k.1.2.2.iv l k.2.2.2 1 1
 have N:∀q,Hm A q->∃k,m k=q:=by
  intro q Q;obtain⟨a3,ap,s,F,n⟩:=p.B8 q Q.1;obtain⟨y,R,aq⟩:=Cl.bs u l Y p.fu ap;obtain⟨r,B,ar⟩:=Cl.bs u l aa p.gf F;refine⟨(⟨y,R⟩,⟨r,B⟩),?_⟩;have as:Hm A<|q-(y+r):=by
   have G:Hm A<|y+r:=by simpa only[gp]using R.2.iv l B.2 1 1
   have:=Q.iv l G 1<|-1;have ax:q-(y+r)=(1:Z)•q+(-1:Z)•(y+r):=by funext s;ext D;simp;ring
   rw[ax];exact this
  have ay:=as.eq_zero_of_ex u E l (by have:=(n.bS aq).bS ar;convert this using 1;abel);rw[x];exact(fo.1 ay).symm
 have T:ig m:=by
  rw[ii];intro k aM;have U:(k.1:aX M)=-(k.2:aX M):=Dg<|(x k).symm.trans aM;have aQ:(k.1:aX M)∈f:=by rw[U];exact f.neg_mem k.2.2.1
  obtain⟨D,aS⟩:=N _ (k.1.2.2.J l);have aY:Qq μ (k.1:aX M) (JF A k.1)=0:=by
   have n:=p.tb u E k.1.2.1 D.1.2.1 f.zero_mem D.2.2.1;have I:∀z,Cl z->∀s∈f,∀r∈f,Nn μ (k.1:aX M) z s r=0:=λz a0 s F r B=>by rw[ek _ s z,ez _ s r z,p.nY _ aQ _ F _ B _ a0];simp
   rw[cO,<-x,aS,I _ (p.fu _ D.1.2.1) _ p.j8 _ p.mK,I _ ad.1 _ p.j8 _ p.mK,I _ ae.1 _ p.j8 _ p.mK]at n;rw[n];simp only[xZ];ring
  have V:=k.1.2.2.eq_zero_of_Qq u E l aY;have a1:(k.2:aX M)=0:=by rw[<-jr (k.2:aX M),<-U,V,lF]
  exact eP (e_ V)<|e_ a1
 let n:=LinearEquiv.ofInjective m T;have W:∀q∈G6 m,JL l q∈G6 m:=by rintro _⟨k,rfl⟩;exact N _<|(L k).J l
 let v:(i5 l e×i5 l f)→ₗ[Z](i5 l e×i5 l f):=n.symm.toLinearMap∘ₗ((JL l).restrict W)∘ₗn.toLinearMap;have a2:∀k,m (v k)=JF A (m k):=λk=>by have G:n (v k)=(JL l).restrict W (n k):=n.apply_symm_apply _;exact aE E' G
 exact⟨m,v,x,L,T,a2⟩
set_option maxHeartbeats 1600000 in lemma fQ.B7(p:fQ μ e f a c b d K h g)(r:ch 2 M)(z:∀N∈bw (H 2->S) M,μ.restrict N.source=an N)(q:∀cg,KC<|A.aA cg)(bh:j9 M<=e)(bl:j9 M<=f)(I:Hm A a)(J:Hm A c)(Q:Hm A b)(R:Hm A d)(ci:K≠0)(cl:g≠0){ay aM aQ aS:aX M}(a1:ay∈e)(a2:aM∈e)(a3:aQ∈f)(a4:aS∈f)(cp:Nn μ ay aM b d=1)(cq:Nn μ a ay b d=0)(cr:Nn μ a aM b d=0)(cs:Nn μ c ay b d=0)(cu:Nn μ c aM b d=0)(cv:Nn μ a c aQ aS=1)(cw:Nn μ a c b aQ=0)(cx:Nn μ a c b aS=0)(cy:Nn μ a c d aQ=0)(cz:Nn μ a c d aS=0):(∀B∈e,Hm A B->JF A B∈e)/\(∀B∈e,Hm A B->Nn μ B a b d=0->Nn μ B c b d=0->Nn μ (JF A B) a b d=0/\Nn μ (JF A B) c b d=0)/\∃Y x:Z,JF A a=Y•a+x•c:=by
 obtain⟨L,D,V,aY,b2,W⟩:=p.Ds r z q bh bl I J;have cB:∀l m,Qq μ (L l) (L m)=K*Nn μ l.1 m.1 b d+h*Nn μ a c l.2 m.2+g*((Nn μ l.1 a b d*Nn μ a c m.2 b+Nn μ l.1 c b d*Nn μ a c m.2 d)-(Nn μ m.1 a b d*Nn μ a c l.2 b+Nn μ m.1 c b d*Nn μ a c l.2 d)):=λl m=>by rw[V,V];exact p.tb r z l.1.2.1 m.1.2.1 l.2.2.1 m.2.2.1
 obtain⟨u,E⟩:∃u:i5 q e→ₗ[Z]i5 q e→ₗ[Z]Z,∀k s,u k s=Nn μ k s b d:=⟨oY Z (λk s=>Nn μ k s b d) (λk s y=>qw r k.2.2.1 s.2.2.1 y.2.2.1 Q.1 R.1) (λY k y=>uM _ _ _ _ _) (λk y a0=>kU r k.2.2.1 y.2.2.1 a0.2.2.1 Q.1 R.1) λY k y=>lP _ _ _ _ _,λ_ _=>d'⟩;obtain⟨v,T⟩:∃v:i5 q f→ₗ[Z]i5 q f→ₗ[Z]Z,∀k s,v k s=Nn μ a c k s:=⟨oY Z (λk s=>Nn μ a c k s) (λk s y=>oP r I.1 J.1 k.2.2.1 s.2.2.1 y.2.2.1) (λY k y=>uN _ _ _ _ _) (λk y a0=>kV r I.1 J.1 k.2.2.1 y.2.2.1 a0.2.2.1) λY k y=>yt _ _ _ _ _,λ_ _=>d'⟩;obtain⟨aa,ad⟩:∃k:i5 q e,(k:aX M)=a:=⟨⟨a,p.ko,I⟩,d'⟩;obtain⟨ae,ap⟩:∃k:i5 q e,(k:aX M)=c:=⟨⟨c,p.oz,J⟩,d'⟩;obtain⟨aq,a'⟩:∃k:i5 q f,(k:aX M)=b:=⟨⟨b,p.j8,Q⟩,d'⟩;obtain⟨ar,bb⟩:∃k:i5 q f,(k:aX M)=d:=⟨⟨d,p.mK,R⟩,d'⟩;obtain⟨bm,bo⟩:∃as:i5 q e,Ex ((as:aX M)-ay):=let⟨ax,F,N⟩:=Cl.bs r q bh p.fu a1;⟨⟨ax,F⟩,N⟩;obtain⟨bp,br⟩:∃as:i5 q e,Ex ((as:aX M)-aM):=let⟨ax,F,N⟩:=Cl.bs r q bh p.fu a2;⟨⟨ax,F⟩,N⟩;obtain⟨bB,bC⟩:∃as:i5 q f,Ex ((as:aX M)-aQ):=let⟨ax,F,N⟩:=Cl.bs r q bl p.gf a3;⟨⟨ax,F⟩,N⟩;obtain⟨bD,bM⟩:∃as:i5 q f,Ex ((as:aX M)-aS):=let⟨ax,F,N⟩:=Cl.bs r q bl p.gf a4;⟨⟨ax,F⟩,N⟩;have n:∀{bV:aX M},Ex<|bV-bV:=λ{bV}=>by rw[fL];exact(j9 M).zero_mem
 have bX:∀l m,j0 u v aa ae aq ar K h g l m=Qq μ (L l) (L m):=λl m=>by rw[cB];simp only[j0,qL,E,T,ad,ap,a',bb]
 have cC:∀l m x G,jy u v l m x G=Nn μ (L l) (L m) (L x) (L G):=by intro l m x G;have b3:=p.td r z (h_ l.1.2.1) (h_ m.1.2.1) (h_ x.1.2.1) (h_ G.1.2.1) (h_ l.2.2.1) (h_ m.2.2.1) (h_ x.2.2.1)<|h_ G.2.2.1;have X:=λ(k s:i5 q e)(y a0:i5 q f)=>p.fk _ k.2.1 _ s.2.1 _ y.2.1 _ a0.2.1;rw[X,X,X,X,X,X]at b3;rw[V,V,V,V,b3];simp only[jy,E,T]
 have cF:∀l,D (D l)=-l:=λl=>b2 (by rw[W,W,xY q];exact(L.map_neg l).symm);have cG:∀l m,j0 u v aa ae aq ar K h g (D l) (D m)=j0 u v aa ae aq ar K h g l m:=λl m=>by rw[bX,bX,W,W,HF q]
 have b1:∀l,(∀m,j0 u v aa ae aq ar K h g l m=0)->l=0:=λl cI=>by have U:=cI<|D l;rw[bX,W]at U;exact b2<|((aY l).eq_zero_of_Qq r z q U).trans L.map_zero.symm
 have b4:∀l m x G,jy u v (D l) m x G+jy u v l (D m) x G+jy u v l m (D x) G+jy u v l m x (D G)=0:=λl m x G=>by simp only[cC,W];exact HE r q (aY l) (aY m) (aY x)<|aY G
 have b':∀k s,u k s=-u s k:=λk s=>by rw[E,E];exact c8 _ _ _ _
 have ca:∀k s,v k s=-v s k:=λk s=>by rw[T,T];exact ez _ _ _ _
 have cb:u aa ae=1:=by rw[E,ad,ap];exact p.te
 have cc:v aq ar=1:=by rw[T,a',bb];exact p.te
 have cK:u bm bp=1:=by rw[E];exact(bO r z (p.fu _ a1) bo (p.fu _ a2) br Q.1 n R.1 n).trans cp
 have cL:u aa bm=0:=by rw[E,ad];exact(bO r z I.1 n (p.fu _ a1) bo Q.1 n R.1 n).trans cq
 have cM:u aa bp=0:=by rw[E,ad];exact(bO r z I.1 n (p.fu _ a2) br Q.1 n R.1 n).trans cr
 have cN:u ae bm=0:=by rw[E,ap];exact(bO r z J.1 n (p.fu _ a1) bo Q.1 n R.1 n).trans cs
 have cR:u ae bp=0:=by rw[E,ap];exact(bO r z J.1 n (p.fu _ a2) br Q.1 n R.1 n).trans cu
 have cS:v bB bD=1:=by rw[T];exact(bO r z I.1 n J.1 n (p.gf _ a3) bC (p.gf _ a4) bM).trans cv
 have cT:v aq bB=0:=by rw[T,a'];exact(bO r z I.1 n J.1 n Q.1 n (p.gf _ a3) bC).trans cw
 have cU:v aq bD=0:=by rw[T,a'];exact(bO r z I.1 n J.1 n Q.1 n (p.gf _ a4) bM).trans cx
 have cW:v ar bB=0:=by rw[T,bb];exact(bO r z I.1 n J.1 n R.1 n (p.gf _ a3) bC).trans cy
 have cX:v ar bD=0:=by rw[T,bb];exact(bO r z I.1 n J.1 n R.1 n (p.gf _ a4) bM).trans cz
 have ce:∀k,(D (k,0)).2=0:=xK b' b1 b4 cb cK cL cM cN cR;have cY:∀y,(D (0,y)).1=0:=xy ca b1 b4 cc cS cT cU cW cX;obtain⟨c0,Y,x,c1⟩:=Em b' ca ci cl cF cG b1 cb cc ce cY;have cf:∀k:i5 q e,JF A (k:aX M)=((D (k,0)).1:aX M):=λk=>by have U:=W (k,0);rw[V,V,ce k]at U;simpa using U.symm
 refine⟨λB F bf=>?_,λB F bf U c2=>?_,Y,x,?_⟩;.rw[cf ⟨B,F,bf⟩];exact(D _).1.2.1
 .rw[cf ⟨B,F,bf⟩];have X:=c0 ⟨B,F,bf⟩ (by simpa only[E,ad]using U) (by simpa only[E,ap]using c2);simpa only[E,ad,ap]using X
 have U:=aE L c1;rw[W]at U;simpa[V,ad,ap]using U
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
lemma DR{a:((H 2->S)→L[Z]Z)->(H 2->S)→L[Z]Z}(h:∀d,a (a d)=-d)(e:∀d f,bd 2 (a d) (a f)=bd 2 d f)(c b:(H 2->S)→L[Z]Z):a6 c (a c) b (a b)=bd 2 c (a c)*bd 2 b (a b)-bd 2 c b^2-bd 2 c (a b)^2:=by
 have k:bd 2 (a c) b=-bd 2 c (a b):=by have g:=e c<|a b;rw[h]at g;rw[<-g,aB _<|-b,<-qo Z b,bv,aB b];ring
 rw[a6,e,k];ring
lemma fm(a b c:(H 2->S)→L[Z]Z):bd 2 a (b+c)=bd 2 a b+bd 2 a c:=by rw[aB,c5,aB b,aB c];ring
lemma eh(c:Z)(a b:(H 2->S)→L[Z]Z):bd 2 a (c•b)=c*bd 2 a b:=by rw[aB,bv,aB b];ring
lemma oN{a:((H 2->S)→L[Z]Z)->(H 2->S)→L[Z]Z}(p:∀b,a (a b)=-b)(q:∀b e,bd 2 (a b) (a e)=bd 2 b e)(r:∀b,b≠0->0<bd 2 b (a b))(s:∀(v x:Z)b e,a (v•b+x•e)=v•a b+x•a e)(d c:(H 2->S)→L[Z]Z):0<=a6 d (a d) c (a c)/\(a6 d (a d) c (a c)=0->c≠0->∃E F:Z,d=E•c+F•a c):=by
 have G:∀b,0<=bd 2 b (a b):=λb=>by
  by_cases g:b=0;.rw[g];simp[bd]
  exact(r b g).le
 have y:∀b,bd 2 b b=0:=λb=>by have:=aB (n:=2) b b;linarith
 have I:∀b e,bd 2 (a b) e=-bd 2 b (a e):=λb e=>by have g:=q b<|a e;rw[p]at g;rw[<-g,aB _<|-e,<-qo Z e,bv,aB e];ring
 rw[DR p q];set f:=bd 2 c (a c)with z;set h:=bd 2 d (a c)with A;set k:=bd 2 d c with B;set l:=f•d+(-1:Z)•(h•c+(-k)•a c)with u;have J:a l=f•a d+(-1:Z)•(h•a c+k•c):=by rw[u,s,s,p,smul_neg,neg_smul,jr]
 have D:bd 2 l (a l)=f*(bd 2 d (a d)*f-k^2-h^2):=by
  have K:bd 2 c (a d)=h:=by have:=I c d;rw[aB (a c) d]at this;linarith
  have L:bd 2 (a c) (a d)=-k:=by rw[q,aB]
  have M:bd 2 (a c) c=-f:=aB _ _;have N:bd 2 (a c) (a c)=0:=y _;have Q:bd 2 c c=0:=y _;rw[J,u];simp only[c5,fm,bv,eh];rw[K,L,M,N,Q,<-z,<-A,<-B];ring
 by_cases m:c=0
 .refine⟨?_,λ_ g=>v2 m g⟩;have R:f=0:=by rw[z,m];simp[bd]
  have T:k=0:=by rw[B,m];simp[bd]
  have U:a c=0:=by have:=s 0 0 0 0;simpa[m]using this
  have V:h=0:=by rw[A,U];simp[bd]
  rw[R,T,V];simp
 have W:0<f:=r c m;refine⟨?_,λX _=>⟨h/f,-k/f,?_⟩⟩;.have:=G l;rw[D]at this;nlinarith[q6 this W]
 have Y:l=0:=by by_contra aa;have:=r l aa;rw[D,X,fI]at this;exact this.false
 ext ad;have ae:=aE (λap=>ap ad) Y;simp only[u,aP,aZ,aW,Iv]at ae⊢;field_simp;linarith
variable{M:Type}[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M][aI M][bN M][dH M][bc M]{μ:b9 M}[aK μ]{A:bz 2 M}
lemma Hm.sW(k:ch 2 M)(l:∀e∈bw (H 2->S) M,μ.restrict e.source=an e)(d:∀m,KC<|A.aA m){c b:aX M}(f:Hm A c)(g:Hm A b)(n:Nn μ c (JF A c) b (JF A b)=0)(a:M)(p:b a≠0):∃q r:Z,c a=q•b a+r•JF A b a:=by haveI:=en l;have h:=λa=>oN (cH d a).1 (cH d a).2.1 (cH d a).2.2.1 (cH d a).2.2.2 (c a)<|b a;refine(h a).2 ?_ p;by_contra s;have u:=(f.1.eC k f.2 g.1 g.2).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ:=μ) (bi _) (λa=>(h a).1) (x:=a) s;exact u.ne' n
lemma Hm.BR(b:∀e,KC<|A.aA e)(c d:aX M):0<=Nn μ c (JF A c) d (JF A d):=ir λy=>(oN (cH b y).1 (cH b y).2.1 (cH b y).2.2.1 (cH b y).2.2.2 (c y)<|d y).1
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{M:Type}[aj M][al (H 2->S) M]
structure nD(b c:M->Z)(B:aX M):Prop where
 sC:dh 2 M b
 sS:dh 2 M c
 dC:∀y,j 2 (dl b) y=(-c y)•B y
 dS:∀y,j 2 (dl c) y=b y•B y
variable[aC 𝓘(Z,H 2->S) ∞ M][aI M][bN M][dH M][bc M]{μ:b9 M}[aK μ]{A:bz 2 M}
lemma w8(c:Z)(a b d e:(H 2->S)→L[Z]Z):a6 (c•a) b d e=c*a6 a b d e:=by simp only[a6,bv];ring
lemma nD.yw(k:ch 2 M)(l:∀m∈bw (H 2->S) M,μ.restrict m.source=an m){c d:M->Z}{e f g h:aX M}(b:nD c d e)(n:Cl f)(p:Cl g)(q:Cl h):∫a,c a*a6 (e a) (f a) (g a) (h a)∂μ=0/\∫a,d a*a6 (e a) (f a) (g a) (h a)∂μ=0:=by
 constructor;.have:=q_ (μ:=μ) k l ⟨d,b.sS,λ_=>d'⟩ n p q;simpa only[Nn,b.dS,w8]using this
 have:=q_ (μ:=μ) k l ⟨c,b.sC,λ_=>d'⟩ n p q;simp only[Nn,b.dC,w8,CY,mQ,Gp]at this;exact this
lemma nD.uP(u:ch 2 M)(v:∀g∈bw (H 2->S) M,μ.restrict g.source=an g)(p:∀J,KC<|A.aA J){q r:M->Z}{b h c d e:aX M}(x:nD q r (b+h))(y:Hm A c)(z:Cl d)(B:Cl e)(K:∀a f,a6 (h a) f (d a) (e a)=0)(L:∀a,b a≠0->∃l m:Z,c a=l•b a+m•JF A b a):(∫a,q a*a6 (c a) (b a) (d a) (e a)∂μ=0/\∫a,r a*a6 (c a) (b a) (d a) (e a)∂μ=0)/\∫a,q a*a6 (c a) (JF A b a) (d a) (e a)∂μ=0/\∫a,r a*a6 (c a) (JF A b a) (d a) (e a)∂μ=0:=by
 have D:∀a f,a6 ((b+h) a) f (d a) (e a)=a6 (b a) f (d a) (e a):=λa f=>by have:=K a f;simp only[a6,cP,c5]at this⊢;linarith
 have N:∀a,a6 ((b+h) a) (c a) (d a) (e a)=-a6 (c a) (b a) (d a) (e a):=λa=>by rw[D,w9]
 have Q:∀a,a6 ((b+h) a) (JF A c a) (d a) (e a)=a6 (c a) (JF A b a) (d a) (e a):=λa=>by
  rw[D];have R:∀k,bd 2 k k=0:=λk=>by have:=aB (n:=2) k k;linarith
  by_cases s:b a=0
  .have T:JF A b a=0:=by have:=(cH p a).2.2.2 0 0 0 0;simpa[JF,s]using this
   rw[T,s];simp[a6,bd]
  obtain⟨l,m,g⟩:=L a s;have U:JF A c a=l•JF A b a+(-m)•b a:=by change Jg A a (c a)=_;rw[g,(cH p a).2.2.2];change l•Jg A a (b a)+m•Jg A a (Jg A a<|b a)=_;rw[(cH p a).1];ext f;simp[JF]
  rw[U,g];simp only[a6,c5,fm,bv,eh,R,aB (JF A b a) (b a)];ring
 obtain⟨E,F⟩:=x.yw u v y.1 z B;obtain⟨G,I⟩:=x.yw u v y.2 z B;simp only[N,JK,mQ,Gp]at E F;simp only[Q]at G I;exact⟨⟨E,F⟩,G,I⟩
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff
variable{n:O}
lemma tI{F:(H n->S)->S}{z:H n->S}(e:ao Z ∞ F z)(u v:H n->S):w Z (w Z F) z u v=w Z (w Z F) z v u:=(e.isSymmSndFDerivAt<|by simpa using jl).eq u v
lemma eL{F:(H n->S)->S}{z:H n->S}(d:ao Z ∞ F z)(v:H n->S):a8 (λy=>w Z F y v) ((gv Z S v).comp<|w Z (w Z F) z) z:=by have f:aT Z (w Z F) z:=(d.fderiv_right (m:=1)<|by rw[qY];exact jl).differentiableAt (by simp);exact(gv Z S v).hasFDerivAt.comp z f.hasFDerivAt
lemma zg{B:ib (H n->S)}(h:bF B){F:(H n->S)->S}(m:be Z ∞ F B)(p:∀z∈B,∀v,w Z F z (t•v)=t*w Z F z v){z:H n->S}(k:z∈B)(u v:H n->S):w Z (w Z F) z (t•u) v=t*w Z (w Z F) z u v:=by
 have g:=m.contDiffAt<|h.mem_nhds k;have e:(λy=>w Z F y<|t•u)=ᶠ[𝓝 z]λy=>t*w Z F y u:=by filter_upwards[h.mem_nhds k]with y r using p y r u
 have s:=(eL g<|t•u).unique<|((eL g u).const_mul t).congr_of_eventuallyEq e;have l:=aE (λL=>L v) s;simp only[aD,iY,aZ,aW]at l;rw[tI g,l,tI g v u]
lemma qF{b:ib (H n->S)}(l:bF b)(J:Convex Z b){e f:(H n->S)->S}(v:be Z ∞ e b)(x:be Z ∞ f b)(K:∀z∈b,∀g,w Z e z (t•g)=t*w Z e z g)(L:∀z∈b,∀g,w Z f z (t•g)=t*w Z f z g)(h k:H n->S){d:H n->S}(M:d∈b)(N:∀ᶠz in 𝓝 d,w Z e z h*w Z f z k-w Z e z k*w Z f z h=0){z:H n->S}(Q:z∈b):w Z e z h*w Z f z k-w Z e z k*w Z f z h=0:=by
 set y:(H n->S)->S:=λz=>w Z e z h*w Z f z k-w Z e z k*w Z f z h with ax;have R:∀A∈b,∃p:(H n->S)→L[Z]S,a8 y p A/\∀g,p (t•g)=t*p g:=by intro A q;have B:=v.contDiffAt<|l.mem_nhds q;have D:=x.contDiffAt<|l.mem_nhds q;refine⟨_,((eL B h).mul<|eL D k).sub<|(eL B k).mul<|eL D h,λg=>?_⟩;simp only[gT,aP,aZ,aW,aD,iY,zg l v K q,zg l x L q];ring
 let a:S->H n->S:=λc=>d+c•(z-d);have T:∀c,a8 a ((fz Z S).smulRight<|z-d) c:=λc=>((fz Z S).smulRight<|z-d).hasFDerivAt.const_add d;have E:ai a:=ak.add<|cZ.smul ak;have U:bF<|a⁻¹' b:=l.preimage E;have V:Convex Z<|a⁻¹' b:=by
  intro F W c r s u X Y G;have:=J W r X Y G;have aa:a (s•F+u•c)=s•a F+u•a c:=by
   ext ad;have ae:(s:S)+u=1:=by exact_mod_cast G
   simp only[a,cP,di,iC,aW,G7];linear_combination(-(d ad))*ae
  rw[a_,aa];exact this
 have ap:t7 S (y∘a)<|a⁻¹' b:=by intro c r;obtain⟨p,aq,ar⟩:=R (a c) r;have m:=aq.comp c<|T c;refine q7 ?_;rw[differentiableAt_complex_iff_differentiableAt_real];refine⟨m.differentiableAt,?_⟩;rw[m.fderiv];simp[ar]
 have I:a 0=d:=by simp[a]
 have m:a 1=z:=by simp[a]
 have as:=(ap.analyticOnNhd U).eqOn_zero_of_preconnected_of_eventuallyEq_zero V.isPreconnected (z₀:=0) (by rw[a_,I];exact M)<|(E.tendsto' 0 d I).eventually N;have:=as (show(1:S)∈a⁻¹' b by rw[a_,m];exact Q);simpa[m]using this
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{M:Type}[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M][aI M][bN M][dH M][bc M]{A:bz 2 M}
def cv(A:bz 2 M)(b:ac M (H 2->S))(c:aX M)(a:M)(d:H 2->S):S:=(c a (Lc b a d):S)+t*(JF A c a (Lc b a d):S)
lemma AY(c:∀a,KC<|A.aA a){a:H A.pL}{y:M}(d:y∈(A.aA a).source)(e:aX M)(v:H 2->S):JF A e y (Lc (A.aA a) y v)=-e y (Lc (A.aA a) y<|t•v):=by rw[JF,oI c d,Jc,da,aD,(c a).jx d]
lemma Fu(e:∀b,KC<|A.aA b){b:H A.pL}{y:M}(g:y∈(A.aA b).source)(c:aX M)(v:H 2->S):JF A c y (Lc (A.aA b) y<|t•v)=c y (Lc (A.aA b) y v):=by have h:=AY e g (JF A c) v;rw[xY e]at h;have:-c y (Lc (A.aA b) y v)=-JF A c y (Lc (A.aA b) y<|t•v):=h;linarith
lemma Bb(e:∀b,KC<|A.aA b){b:H A.pL}{y:M}(f:y∈(A.aA b).source)(c:aX M)(v:H 2->S):cv A (A.aA b) c y (t•v)=t*cv A (A.aA b) c y v:=by
 have h:=AY e f c v;have g:c y (Lc (A.aA b) y<|t•v)=-JF A c y (Lc (A.aA b) y v):=by linarith
 rw[cv,cv,Fu e f,g];push_cast;linear_combination(-(JF A c y (Lc (A.aA b) y v):S))*mz
lemma n8(l:∀b,KC<|A.aA b){b:H A.pL}{c:M}(m:c∈(A.aA b).source)(d:aX M)(a:H 2->S):cv A (A.aA b) d c a=a 0*cv A (A.aA b) d c (ah 0 1)+a 1*cv A (A.aA b) d c (ah 1 1):=by
 have f:∀g a,cv A (A.aA b) d c (g+a)=cv A (A.aA b) d c g+cv A (A.aA b) d c a:=λg a=>by simp only[cv,ie];push_cast;ring
 have e:∀(h:Z)a,cv A (A.aA b) d c (h•a)=h*cv A (A.aA b) d c a:=λh a=>by simp only[cv,fx,aW];push_cast;ring
 have n:∀k:H 2,(ah k t:H 2->S)=t•ah k 1:=λk=>by rw[<-J3];simp
 conv_lhs=>rw[j5 a]
 rw[dT,f,f,f,e,e,e,e,n,n,Bb l m,Bb l m];conv_rhs=>rw[<-nK<|a 0,<-nK<|a 1]
 ring
lemma pU(f:∀d,KC<|A.aA d){d:H A.pL}{a:M}(k:a∈(A.aA d).source)(e c:aX M):a6 (e a) (JF A e a) (c a) (JF A c a)=0↔cv A (A.aA d) e a (ah 0 1)*cv A (A.aA d) c a (ah 1 1)-cv A (A.aA d) e a (ah 1 1)*cv A (A.aA d) c a (ah 0 1)=0:=by
 obtain⟨z,G,I,B⟩:=cH f a;have J:∀m,bd 2 m m=0:=λm=>by have:=aB (n:=2) m m;linarith
 have s:∀l g:Z,e a=l•c a+g•JF A c a->a6 (e a) (JF A e a) (c a) (JF A c a)=0/\∀b,cv A (A.aA d) e a b=(l-t*g)*cv A (A.aA d) c a b:=by
  intro l g h;have D:JF A e a=l•JF A c a+(-g)•c a:=by change Jg A a (e a)=_;rw[h,B];change l•Jg A a (c a)+g•Jg A a (Jg A a<|c a)=_;rw[z];ext b;simp[JF]
  refine⟨?_,λb=>?_⟩;.rw[D,h];simp only[a6,c5,fm,bv,eh,J,aB (JF A c a) (c a)];ring
  simp only[cv,D,h,aP,aZ,aW];push_cast;linear_combination((g:S)*(JF A c a (Lc (A.aA d) a b):S))*mz
 constructor
 .intro h;by_cases p:c a=0
  .have E:∀b,cv A (A.aA d) c a b=0:=λb=>by rw[cv,AY f k,p];simp
   rw[E,E];simp
  .obtain⟨l,g,F⟩:=(oN z G I B (e a)<|c a).2 h p;rw[(s l g F).2,(s l g F).2];ring
 intro h;by_cases p:∀b,cv A (A.aA d) c a b=0
 .obtain⟨u,v⟩:=(f d).qv k;have:c a=0:=by
   ext q;obtain⟨b,rfl⟩:∃b,Lc (A.aA d) a b=q:=by rw[<-v];exact u.surjective q
   simpa[cv]using aE iI (p b)
  rw[this];simp[a6,bd]
 obtain⟨r,K⟩:∃r:S,∀b,cv A (A.aA d) e a b=r*cv A (A.aA d) c a b:=by
  by_cases x:cv A (A.aA d) c a (ah 0 1)=0
  .have y:cv A (A.aA d) c a (ah 1 1)≠0:=λy=>p λb=>by rw[n8 f k,x,y];ring
   have L:cv A (A.aA d) e a (ah 0 1)=0:=by rw[x,fI,fJ]at h;exact(i_.1 h).resolve_right y
   refine⟨cv A (A.aA d) e a (ah 1 1)/cv A (A.aA d) c a (ah 1 1),λb=>?_⟩;rw[n8 f k e b,n8 f k c b,x,L];field_simp;ring
  refine⟨cv A (A.aA d) e a (ah 0 1)/cv A (A.aA d) c a (ah 0 1),λb=>?_⟩;rw[n8 f k e b,n8 f k c b];field_simp;linear_combination(-(b 1))*h
 refine(s r.re (-r.im) ?_).1;obtain⟨u,v⟩:=(f d).qv k;ext q;obtain⟨b,rfl⟩:∃b,Lc (A.aA d) a b=q:=by rw[<-v];exact u.surjective q
 have:=aE iI<|K b;simpa[cv,ln,qV]using this
lemma Hm.vk(g:∀b,KC<|A.aA b){p:aX M}(E:Hm A p){b:H A.pL}{h:M}(k:h∈(A.aA b).source):∃(l:ib (H 2->S))(q:(H 2->S)->S),l∈𝓝 (A.aA b h)/\l⊆(A.aA b).target/\be Z ∞ q l/\∀c∈l,∀e,w Z q c e=cv A (A.aA b) p ((A.aA b).symm c) e:=by
 obtain⟨⟨W,F,G⟩,X,I,J⟩:=E;obtain⟨r,K,L,m⟩:=F h;obtain⟨s,N,Q,n⟩:=I h;set a:=A.aA b with R;have u:bF<|a.target∩a.symm⁻¹' r:=a.symm.isOpen_inter_preimage m.1;have v:bF<|a.target∩a.symm⁻¹' s:=a.symm.isOpen_inter_preimage n.1;have x:=(g b).gz m;have y:=(g b).gz n;refine⟨(a.target∩a.symm⁻¹' r)∩(a.target∩a.symm⁻¹' s),λc=>((K∘a.symm) c:S)+t*((N∘a.symm) c:S),(u.inter v).mem_nhds ⟨⟨a.map_source k,?_⟩,a.map_source k,?_⟩,λc d=>d.1.1,?_,λc d e=>?_⟩;.rw[a_,a.left_inv k];exact L
 .rw[a_,a.left_inv k];exact Q
 .exact(dv.contDiff.comp_contDiffOn<|x.mono bt).add<|es.mul<|dv.contDiff.comp_contDiffOn<|y.mono ck
 have T:=((x.contDiffAt<|u.mem_nhds d.1).differentiableAt<|by simp).hasFDerivAt;have U:=((y.contDiffAt<|v.mem_nhds d.2).differentiableAt<|by simp).hasFDerivAt;have V:=(dv.hasFDerivAt.comp c T).add<|(dv.hasFDerivAt.comp c U).const_mul t;have z:=a.map_target d.1.1;have B:=aE (λf=>f e)<|kG (g b) m d.1.2 z;have D:=aE (λf=>f e)<|kG (g b) n d.2.2 z;simp only[aD,<-R,a.right_inv d.1.1,G,J]at B D;refine(aE (λf=>f e) V.fderiv).trans ?_;rw[cv,B,D];simp;rfl
lemma Hm.Fs[d9 M](l:∀c,KC<|A.aA c){f g:aX M}(F:Hm A f)(G:Hm A g){y₀:M}(I:∀ᶠb in 𝓝 y₀,a6 (f b) (JF A f b) (g b) (JF A g b)=0)(b:M):a6 (f b) (JF A f b) (g b) (JF A g b)=0:=by
 set r:={b|∀ᶠh in 𝓝 b,a6 (f h) (JF A f h) (g h) (JF A g h)=0}with ae;have J:bF r:=G8.2 λb s=>eventually_eventually_nhds.2 s;have K:zx r:=by
  refine isClosed_of_closure_subset λb s=>?_;obtain⟨c,u⟩:=A.jh b;obtain⟨ap,aq,L,N,Q,m⟩:=F.vk l u;obtain⟨ar,as,R,-,T,n⟩:=G.vk l u;obtain⟨v,U,e⟩:=gU.1 (tN L R);have x:∀a∈aV (A.aA c b) v,(A.aA c).symm a∈(A.aA c).source:=λa d=>(A.aA c).map_target<|N (e d).1;have y:(A.aA c).source∩A.aA c⁻¹' aV (A.aA c b) v∈𝓝 b:=((A.aA c).isOpen_inter_preimage bL).mem_nhds ⟨u,b0 U⟩;obtain⟨h,⟨B,D⟩,V⟩:=mem_closure_iff_nhds.1 s _ y;have W:=λa d=>qF (z:=a) bL (v6 (A.aA c b) v) (Q.mono λa d=>(e d).1) (T.mono λa d=>(e d).2) (λa d X=>by rw[m a (e d).1,m a (e d).1,Bb l<|x a d]) (λa d X=>by rw[n a (e d).2,n a (e d).2,Bb l<|x a d]) (ah 0 1) (ah 1 1) D (by
   have Y:∀ᶠa in 𝓝 (A.aA c h),a6 (f<|(A.aA c).symm a) (JF A f<|(A.aA c).symm a) (g<|(A.aA c).symm a) (JF A g<|(A.aA c).symm a)=0:=by refine((A.aA c).continuousAt_symm<|(A.aA c).map_source B).eventually (p:=λh=>a6 (f h) (JF A f h) (g h) (JF A g h)=0) ?_;rw[(A.aA c).left_inv B];exact V
   filter_upwards[Y,bL.mem_nhds D]with a d q;rw[m a (e q).1,m a (e q).1,n a (e q).2,n a (e q).2];exact(pU l (x a q) f g).1 d) d;change∀ᶠh in 𝓝 b,_;filter_upwards[y]with ax k;have E:=W _ k.2;have aa:=(A.aA c).left_inv k.1;rw[m _ (e k.2).1,m _ (e k.2).1,n _ (e k.2).2,n _ (e k.2).2,aa]at E;exact(pU l k.1 f g).2 E
 have ad:=IsClopen.eq_univ ⟨K,J⟩ ⟨y₀,I⟩;have:b∈r:=by rw[ad];exact c7 b
 exact this.self_of_nhds
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{M:Type}[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M][aI M][bN M][dH M][bc M]{μ:b9 M}[aK μ]{A:bz 2 M}
lemma rG(f:∀g,KC<|A.aA g){a h:aX M}{d e:Z}(k:JF A a=d•a+e•h)(l:a≠0):e≠0:=by
 rintro rfl;refine l<|dB λb=>?_;by_contra m;have p:JF A a b=d•a b:=by rw[k];ext r;simp
 have c:=(cH f b).2.2.1 (a b) m;change 0<bd 2 (a b) (JF A a b)at c;rw[p,eh]at c;have q:bd 2 (a b) (a b)=0:=by have:=aB (n:=2) (a b)<|a b;linarith
 rw[q,fI]at c;exact c.false
lemma CA(e:∀x,KC<|A.aA x){c f b g:aX M}{y h z k:Z}(q:JF A c=y•c+h•f)(r:JF A b=z•b+k•g)(m:Nn μ c f b g=1):0<h*k/\∀a,0<=a6 (c a) (f a) (b a) (g a):=by
 have B:∀d,bd 2 d d=0:=λd=>by have:=aB (n:=2) d d;linarith
 have s:∀a,a6 (c a) (JF A c a) (b a) (JF A b a)=h*k*a6 (c a) (f a) (b a) (g a):=λa=>by rw[q,r];simp only[a6,cP,di,c5,fm,bv,eh,B];rw[aB (f a)<|b a];ring
 have u:∀{d:aX M},(d=0->Nn μ c f b g=0)->d≠0:=λl D=>by rw[l D]at m;exact By m
 have E:=rG e q (u λl=>by rw[l,AZ]);have F:=rG e r (u λl=>by rw[l,xZ]);have G:Nn μ c (JF A c) b (JF A b)=h*k:=by rw[Nn];simp only[s];rw[aH];change h*k*Nn μ c f b g=_;rw[m,jK]
 have v:0<h*k:=Db (G▸Hm.BR e c b) (gj E F).symm;refine⟨v,λa=>?_⟩;have p:=(oN (cH e a).1 (cH e a).2.1 (cH e a).2.2.1 (cH e a).2.2.2 (c a)<|b a).1;change 0<=a6 (c a) (JF A c a) (b a) (JF A b a)at p;rw[s]at p;exact q6 p v
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
def nT{b:Type}[aj b][al (H 2->S) b](f:b->a5)(g:aX b):Prop:=∃d,(∀h,∃c e,h∈c/\cm 2 d c e/\∀a∈c,f a=(e a:a5))/\∀a,j 2 d a=g a
def tq(x:H 4->Z):c9<|H 4:=λb=>(x b:a5)
lemma uZ(d:H 4->Z):C6 tq<|jB.pi λa=>Ioc (d a)<|d a+1:=by
 intro e f g h k;funext a;have l:(e a:a5)=(g a:a5):=fN k a;have m:=f a<|c7 a;have n:=h a<|c7 a;rw[mem_Ioc]at m n;obtain⟨b,c⟩:=nM.1 ((QuotientAddGroup.eq_iff_sub_mem).1 l);simp only[JR,jK]at c;have p:(b:Z)<1:=by linarith
 have q:(-1:Z)<b:=by linarith
 have r:b<1:=by exact_mod_cast p
 have s:-1<b:=by exact_mod_cast q
 have:b=0:=by omega
 rw[this]at c;simp at c;linarith
lemma vW{c:ib (H 4->Z)}(h:aF c)(a:H 4->Z)(e:c⊆jB.pi λb=>Ioc (a b)<|a b+1):b8 (tq '' c)=b8 c:=by
 have f:Di tq (Measure.pi λb=>(b8:b9 Z).restrict<|Ioc (a b)<|a b+1) b8:=measurePreserving_pi _ _ λb=>lM<|a b;have g:aF<|tq '' c:=h.image_of_measurable_injOn f.measurable<|(uZ a).mono e;rw[<-f.measure_preimage g.nullMeasurableSet,<-Measure.restrict_pi_pi,b_<|f.measurable g];change b8 _=_;congr 1;ext k;constructor;.rintro⟨⟨n,l,m⟩,d⟩;rwa[<-uZ a (e l) d m]
 exactλd=>⟨⟨k,d,d'⟩,e d⟩
def rc(z:H 2->S):H 4->Z:=![(z 0).re,(z 0).im,(z 1).re,(z 1).im]
def cr(x:H 4->Z):H 2->S:=![⟨x 0,x 1⟩,⟨x 2,x 3⟩]
lemma GV(z:H 2->S):cr (rc z)=z:=by funext b;fin_cases b<;>rfl
lemma vO(x:H 4->Z):rc (cr x)=x:=by funext b;fin_cases b<;>rfl
lemma rJ:dx rc:=by
 refine measurable_pi_iff.2 λa=>?_;fin_cases a;.exact EW.comp<|qk 0
 .exact EX.comp<|qk 0
 .exact EW.comp<|qk 1
 exact EX.comp<|qk 1
lemma tM:Di rc b8 b8:=by
 refine⟨rJ,(Measure.pi_eq λs d=>?_).symm⟩;have e:∀a b:ib Z,aF a->aF b->b8 (a×ℂb)=b8 a*b8 b:=λa b f g=>by have:=um.measure_preimage (f.prod g).nullMeasurableSet;rw[iW,nN]at this;exact this
 rw[ep rJ<|Kg d];have:rc⁻¹' jB.pi s=jB.pi (![s 0×ℂs 1,s 2×ℂs 3]:H 2->ib S):=by ext z;simp only[a_,mem_univ_pi,H.forall_fin_succ,rR,rc,Fh];simp[Fh,and_assoc]
 rw[this,volume_pi_pi,H.prod_univ_two,H.prod_univ_four];simp only[Gd,Gs,e _ _ (d _) (d _)];ring
def ix:(Σ_:H 2,H 2)≃H 4 where
 toFun s:=![![0,1],![2,3]] s.1 s.2
 invFun k:=![⟨0,0⟩,⟨0,1⟩,⟨1,0⟩,⟨1,1⟩] k
 left_inv:=by decide
 right_inv:=by decide
lemma qC(c:(H 2->S)→L[Z](H 2->S))(d:H 4->(H 2->S)→L[Z]Z)(g:∀e,c e=cr λb=>d b e):|c.det|=|a6 (d 0) (d 1) (d 2) (d 3)|:=by
 let a:=(Pi.basis λ_:H 2=>S.basisOneI).reindex ix;have h:(pW a a c.toLinearMap).det=c.det:=sz a _;have k:a 0=ah 0 1:=by simp[a,ix,xR]
 have l:a 1=ah 0 t:=by simp[a,ix,xR]
 have m:a 2=ah 1 1:=by simp[a,ix,xR]
 have n:a 3=ah 1 t:=by simp[a,ix,xR]
 have p:∀e b,a.repr e b=rc e b:=λe b=>by rw[Module.Basis.repr_reindex_apply];fin_cases b<;>simp[ix,rc,Pi.basis_repr]
 have q:∀b f,pW a a c.toLinearMap b f=d b (a f):=λb f=>by rw[BL,p];change rc (c<|a f) b=_;rw[g,vO]
 rw[<-h];congr 1;rw[DS];simp only[H.sum_univ_succ,Ge,EY,q];simp only[a6,bd,dT,<-k,<-l,<-m,<-n];simp[J4];ring
lemma vV{b:ib (H 2->S)}(g:aF b){c:(H 2->S)->H 4->Z}{e:(H 2->S)->H 4->(H 2->S)→L[Z]Z}(s:∀a∈b,∀d,a8 (λa=>c a d) (e a d) a)(u:C6 c b):aF (c '' b)/\b8 (c '' b)=∫⁻a in b,b7 |a6 (e a 0) (e a 1) (e a 2) (e a 3)|:=by
 let v:(H 4->Z)→ₗ[Z](H 2->S):={toFun:=cr,map_add':=λh m=>by funext d;fin_cases d<;>rfl,map_smul':=λB h=>by funext d;fin_cases d<;>apply e9<;>simp[cr]};let k:=nJ v;have n:∀a∈b,HasFDerivWithinAt (cr∘c) (k.comp<|lo<|e a) b a:=λa f=>(k.hasFDerivAt.comp a<|Ji.2 λd=>s a f d).hasFDerivWithinAt;have p:C6 (cr∘c) b:=λh x m y l=>u x y (by rw[<-vO<|c h,<-vO<|c m];exact aE rc l);have:=iq b8 g n p;have q:(cr∘c) '' b=rc⁻¹' (c '' b):=by
  ext D;constructor;.rintro⟨a,f,rfl⟩;exact⟨a,f,(vO _).symm⟩
  rintro⟨a,f,l⟩;exact⟨a,f,by rw[bj,l,GV]⟩
 have r:aF<|c '' b:=by
  have z:aF<|(cr∘c) '' b:=measurable_image_of_fderivWithin g n p;have A:c '' b=cr⁻¹' ((cr∘c) '' b):=by rw[q,<-preimage_comp];have:rc∘cr=id:=dB vO;rw[this,preimage_id]
  rw[A];exact k.continuous.measurable z
 refine⟨r,?_⟩;rw[<-tM.measure_preimage r.nullMeasurableSet,<-q,<-this];refine jv g λa f=>?_;rw[qC _ (e a) λE=>d']
variable{M:Type}[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M]
lemma tA{l:M->c9 (H 4)}{m:H 4->aX M}(n:∀a,nT (λd=>l d a)<|m a)(c:M):∃(g:H 4->M->M->Z)(e:ib M)(b:H 4->M->Z),c∈e/\e⊆(bq (H 2->S) c).source/\(∀a,cm 2 (g a) e<|b a)/\(∀d∈e,l d=tq λa=>b a d)/\(∀d∈e,∀a,b a d∈Ioc (b a c-1/2) (b a c-1/2+1))/\∀a d,j 2 (g a) d=m a d:=by choose g p q using n;choose h b r k s usingλa=>p a c;have u:∀a,bF<|h a∩b a⁻¹' yc (b a c-1/2) (b a c+1/2):=λa=>(k a).2.1.continuousOn.isOpen_inter_preimage (k a).1 o0;have v:bF<|(bq (H 2->S) c).source∩⋂a,(h a∩b a⁻¹' yc (b a c-1/2) (b a c+1/2)):=(bq (H 2->S) c).open_source.inter<|EZ u;refine⟨g,(bq (H 2->S) c).source∩⋂a,(h a∩b a⁻¹' yc (b a c-1/2) (b a c+1/2)),b,⟨aL _ c,xe.2 λa=>⟨r a,by simp⟩⟩,bt,λa=>(k a).b6 v λd f=>(xe.1 f.2 a).1,λd f=>dB λa=>s a d (xe.1 f.2 a).1,λd f a=>?_,q⟩;have:=(xe.1 f.2 a).2;rw[a_,mem_Ioo]at this;exact⟨this.1,by linarith⟩
lemma mY{c:M->c9 (H 4)}{h:H 4->aX M}(k:∀a,nT (λb=>c b a)<|h a):ai c:=by refine lh.2 λd=>?_;obtain⟨q,l,m,e,-,f,n,-⟩:=tA k d;have g:bF l:=(f 0).1;have:bk (λb=>tq λa=>m a b) d:=continuousAt_pi.2 λa=>(AddCircle.continuous_mk' (1:Z)).continuousAt.comp<|(f a).2.1.continuousOn.continuousAt<|g.mem_nhds e;exact this.congr (by filter_upwards[g.mem_nhds e]with b p using(n b p).symm)
def dn(a:H 4->aX M)(y:M):Z:=a6 (a 0 y) (a 1 y) (a 2 y)<|a 3 y
lemma yV(m:ch 2 M){e:H 4->aX M}{f:H 4->M->M->Z}{g:ib M}{d:H 4->M->Z}(h:∀c,cm 2 (f c) g<|d c)(n:∀c a,j 2 (f c) a=e c a){b:ac M (H 2->S)}(p:b∈bw (H 2->S) M){a:M}(q:a∈b.source)(k:a∈g):dn e a=a6 (w Z (d 0∘b.symm)<|b a) (w Z (d 1∘b.symm)<|b a) (w Z (d 2∘b.symm)<|b a) (w Z (d 3∘b.symm)<|b a):=by have l:=λc r=>kE m (h c) (h r) p q k k;simp only[br,n,pb]at l;simp only[dn,a6,l]
variable[aI M][bN M]
lemma vJ{g:b9 M}{a:ac M (H 2->S)}(l:g.restrict a.source=an a){F:M->qm}(m:dx F){b:ib M}(d:aF b)(n:b⊆a.source):aF (a.target∩a.symm⁻¹' b)/\∫⁻p in b,F p∂g=∫⁻c in a.target∩a.symm⁻¹' b,F (a.symm c):=by
 have h:aF<|a.target∩a.symm⁻¹' b:=by have q:aF<|(a.target.restrict a.symm)⁻¹' b:=(xb.1 a.continuousOn_symm).measurable d;have r:=a.open_target.measurableSet.subtype_image q;convert r using 1;ext c;simp only[lW,a_,mem_image,Subtype.exists,Im,IN];exact⟨λe=>⟨e.1,e.2⟩,λ⟨s,u⟩=>⟨s,u⟩⟩
 refine⟨h,?_⟩;have v:g.restrict b=(an a).restrict b:=by rw[<-l,qW d,Fi n]
 have k:=setLIntegral_indicator (μ:=b8) h (t:=a.target) λc=>F<|a.symm c;rw[Fi bt]at k;rw[v,<-su d,an,lintegral_map' (m.indicator d).aemeasurable<|gH a,<-k];refine jv a.open_target.measurableSet λc x=>?_;by_cases f:a.symm c∈b;.rw[gk f,gk<|show c∈a.target∩a.symm⁻¹' b from⟨x,f⟩]
 rw[AM f,AM λe=>f e.2]
lemma yX(L:ch 2 M){N:b9 M}(ap:∀a∈bw (H 2->S) M,N.restrict a.source=an a){v:M->c9 (H 4)}{r:H 4->aX M}(aq:∀b,nT (λc=>v c b)<|r b)(ar:∀c,0<=dn r c)(as:ai (dn r))(e:M)(ax:dn r e≠0):∃h,bF h/\e∈h/\C6 v h/\∀k⊆h,aF k->b8 (v '' k)=N.withDensity (λc=>b7<|dn r c) k:=by
 obtain⟨bB,n,m,p,z,x,ay,aM,Q⟩:=tA aq e;have aQ:bF n:=(x 0).1;set a:=bq (H 2->S) e with bC;have y:a∈bw (H 2->S) M:=a7 _ e;set l:(H 2->S)->H 4->Z:=λf b=>m b (a.symm f)with R;have T:bF<|a.target∩a.symm⁻¹' n:=((x 0).bu y).1;have U:∀b,be Z ∞ (m b∘a.symm)<|a.target∩a.symm⁻¹' n:=λb=>((x b).bu y).2;have V:∀f∈a.target∩a.symm⁻¹' n,∀b,a8 (λf=>l f b) (w Z (m b∘a.symm) f) f:=λf g b=>(((U b).contDiffAt<|T.mem_nhds g).differentiableAt<|by simp).hasFDerivAt;let aS:(H 4->Z)→ₗ[Z](H 2->S):={toFun:=cr,map_add':=λe c=>by funext b;fin_cases b<;>rfl,map_smul':=λbD e=>by funext b;fin_cases b<;>apply e9<;>simp[cr]};let D:=nJ aS;have W:a e∈a.target∩a.symm⁻¹' n:=by refine⟨a.map_source<|z p,?_⟩;rw[a_,a.left_inv<|z p];exact p
 have aY:ao Z ∞ (cr∘l)<|a e:=D.contDiff.contDiffAt.comp _<|Ej.2 λb=>(U b).contDiffAt<|T.mem_nhds W;let s:(H 2->S)→L[Z](H 2->S):=D.comp<|lo λb=>w Z (m b∘a.symm)<|a e;have a0:a8 (cr∘l) s<|a e:=D.hasFDerivAt.comp _<|Ji.2 λb=>V _ W b;have a1:s.det≠0:=by have E:=qC s (λb=>w Z (m b∘a.symm)<|a e) λa2=>d';rw[<-yV L x Q y (z p) p]at E;intro a3;rw[a3,abs_zero]at E;exact ax<|abs_eq_zero.1 E.symm
 let X:=s.toContinuousLinearEquivOfDetNeZero a1;have Y:HasStrictFDerivAt (cr∘l) (X:(H 2->S)→L[Z](H 2->S))<|a e:=by
  have a4:(X:(H 2->S)→L[Z](H 2->S))=s:=by ext a2;rfl
  rw[a4];exact aY.hasStrictFDerivAt' (f':=s) a0 (by simp)
 set A:=Y.toOpenPartialHomeomorph (cr∘l)with bM;have a':a e∈A.source:=Y.mem_toOpenPartialHomeomorph_source;set h:=n∩(a.source∩a⁻¹' A.source)with bV;have bb:bF h:=aQ.inter<|a.isOpen_inter_preimage A.open_source;have aa:C6 l<|a '' h:=by rintro _⟨c,d,rfl⟩_⟨G,u,rfl⟩B;exact A.injOn d.2.2 u.2.2<|aE cr B
 have I:∀c∈h,v c=tq (l<|a c):=λc d=>by rw[ay c d.1];simp only[R,a.left_inv d.2.1]
 have J:∀c∈h,l (a c)∈jB.pi λb=>Ioc (m b e-1/2)<|m b e-1/2+1:=λc d b _=>by simp only[R,a.left_inv d.2.1];exact aM c d.1 b
 refine⟨h,bb,⟨p,z p,a'⟩,λc d G u B=>?_,λk q ad=>?_⟩;.rw[I c d,I G u]at B;exact a.injOn d.2.1 u.2.1<|aa (mN a d) (mN a u)<|uZ _ (J c d) (J G u) B
 obtain⟨ae,bf⟩:=vJ (ap a y) (F:=λc=>b7<|dn r c) as.measurable.ennreal_ofReal ad λc d=>(q d).2.1;have K:a.target∩a.symm⁻¹' k=a '' k:=by
  ext f;constructor;.rintro⟨g,bh⟩;exact⟨_,bh,a.right_inv g⟩
  rintro⟨c,d,rfl⟩;have:=(q d).2.1;exact⟨a.map_source this,by rw[a_,a.left_inv this];exact d⟩
 have bl:a.target∩a.symm⁻¹' k⊆a.target∩a.symm⁻¹' n:=λf g=>⟨g.1,(q g.2).1⟩;obtain⟨bm,bo⟩:=vV ae (λf g=>V f<|bl g) (aa.mono<|by rw[K];exact image_mono q);have bp:v '' k=tq '' (l '' (a.target∩a.symm⁻¹' k)):=by rw[K,image_image,image_image];exact image_congr λc d=>I c<|q d
 rw[bp,vW bm (λb=>m b e-1/2)<|by rw[K];rintro _⟨_,⟨c,d,rfl⟩,rfl⟩;exact J c<|q d,bo,u4 _ ad,bf];refine jv ae λf g=>?_;have br:=a.map_target g.1;have:=yV L x Q y br (q g.2).1;rw[a.right_inv g.1]at this;rw[<-this,pE<|ar _]
variable[dH M][bc M]
lemma xx(J:ch 2 M){r:b9 M}(K:∀A∈bw (H 2->S) M,r.restrict A.source=an A){m:M->c9 (H 4)}{e:H 4->aX M}(B:∀a,nT (λc=>m c a)<|e a)(L:∀c,0<=dn e c)(N:ai (dn e)):∃l:O->ib M,(∀a,aF<|l a)/\(Pairwise λa D=>C3 (l a)<|l D)/\r.withDensity (λc=>b7<|dn e c) (⋃a,l a)ᶜ=0/\(∀a,iT λd:l a=>m d)/\∀a u,aF u->r.withDensity (λc=>b7<|dn e c) (l a∩m⁻¹' u)=b8 (m '' l a∩u):=by
 haveI:iM M:=al.secondCountable_of_sigmaCompact (H 2->S) M;haveI:Ju M:=Jv M;letI:=Jw M;haveI:PolishSpace M:=sA;choose! n E Q R T using yX J K B L N;obtain⟨F,x,U,V⟩:=p5 (s:={c|dn e c≠0}) (f:=n) λd h=>lJ<|(E d h).mem_nhds<|Q d h;obtain⟨k,G⟩:=((U.image n).insert ∅).exists_eq_range (insert_nonempty _ _);have p:∀b,bF (k b)/\C6 m (k b)/\∀v⊆k b,aF v->b8 (m '' v)=r.withDensity (λc=>b7<|dn e c) v:=λb=>by
  have:k b∈insert ∅ (n '' F):=by rw[G];exact mem_range_self b
  rcases this with q|⟨d,h,q⟩;.rw[q];refine⟨isOpen_empty,injOn_empty _,λv W _=>?_⟩;rw[subset_empty_iff.1 W];simp
  rw[<-q];exact⟨E d<|x h,R d<|x h,T d<|x h⟩
 have y:∀b,aF<|C7 k b:=λb=>zq (λb=>(p b).1.measurableSet) b;have z:∀b,C7 k b⊆k b:=λb=>HW _ b;have I:=(mY B).measurable;refine⟨C7 k,y,λa D X=>G3 _ X,?_,λa=>?_,λa u Y=>?_⟩
 .rw[HZ,u4 _ (nI λb=>(p b).1.measurableSet).compl];refine(jv (g:=λ_=>0) (nI λb=>(p b).1.measurableSet).compl λc aa=>?_).trans (by simp);have:dn e c=0:=by by_contra q;obtain⟨d,h,ad⟩:=oe.1 (V q);have:n d∈insert ∅ (n '' F):=gx ⟨d,h,d'⟩;rw[G]at this;obtain⟨b,ae⟩:=this;exact aa<|w_.2 ⟨b,by rw[ae];exact ad⟩
  simp[this]
 .haveI:=(y a).standardBorel;exact(I.comp E7).measurableEmbedding λap aq ar=>e_<|(p a).2.1 (z a ap.2) (z a aq.2) ar
 rw[<-image_inter_preimage,(p a).2.2 _ (bt.trans<|z a)<|(y a).inter<|I Y]
end ab
namespace ab
open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ContDiff Manifold
lemma uj(n:H 4->P):∫d:c9 (H 4),dk n d=if n=0 then 1 else 0:=by
 split_ifs with h
 .subst h;have e:b8 (jB:ib (c9<|H 4))=1:=by rw[volume_pi,Measure.pi_univ];simp[yk]
  rw[Hu];simp[measureReal_def,e]
 obtain⟨a,f⟩:=Hn.1 h;refine integral_eq_zero_of_add_right_eq_neg (g:=ah a ((1/2/(n a:Z):Z):a5)) ?_;intro x;change dk n (x+ah a ((1/2/(n a:Z):Z):a5))=-dk n x;simp only[dk,BM];rw[<-Fj _ _<|pK a,<-Fj _ _<|pK a];have k:JS (n a) ((x+ah a ((1/2/(n a:Z):Z):a5):c9 (H 4)) a)=-JS (n a) (x a):=by rw[cP,Pi.single_eq_same];exact fourier_add_half_inv_index f pF<|x a
 rw[k,CY];congr 2;refine Finset.prod_congr d' λm l=>?_;rw[cP,Pi.single_eq_of_ne<|Finset.ne_of_mem_erase l,cO]
lemma rZ{c e:b9 (c9<|H 4)}[aK c][aK e](r:∀f,∫a,dk f a∂c=∫a,dk f a∂e):c=e:=by
 have g:∀(k:b9 (c9<|H 4))[aK k](b:C(c9 (H 4),S)),bH b k:=λk _ b=>b.continuous.integrable_of_hasCompactSupport<|bi _;let m:C(c9 (H 4),S)→ₗ[S]S:={toFun:=λb=>∫a,b a∂c-∫a,b a∂e,map_add':=λh l=>by simp only[Kh];rw[ct (g c h)<|g c l,ct (g e h)<|g e l];ring,map_smul':=λu h=>by simp only[AJ,di,aW,oF];rw[aH,aH];ring};have s:∀b,‖m b‖<=(c.real jB+e.real jB)*‖b‖:=λb=>by have h:=CZ (μ:=c)<|aw λa=>b.norm_coe_le_norm a;have l:=CZ (μ:=e)<|aw λa=>b.norm_coe_le_norm a;refine(Gt _ _).trans ?_;linarith
 let n:=m.mkContinuous _ s;have p:(Hh S<|range<|dk (d:=H 4)).topologicalClosure<=n.toLinearMap.ker:=by refine va _ ?_ n.isClosed_ker;rw[F8];rintro _⟨f,rfl⟩;exact fo.2<|r f
 rw[E9]at p;refine v3 λb=>?_;have q:∫a,((b a:Z):S)∂c-∫a,((b a:Z):S)∂e=0:=p<|F9 (x:=(⟨λa=>((b a:Z):S),by fun_prop⟩:C(c9 (H 4),S)));rw[nA,nA,fo]at q;exact_mod_cast q
end ab
namespace ab
open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ContDiff Manifold
variable{M:Type}[aj M][al (H 2->S) M]
lemma z8(n:H 4->P)(x:H 4->Z):dk n (tq x)=bK (((∑a,2*eK*n a*x a:Z):S)*t):=by
 simp only[dk,BM,tq];have:∀a,JS (n a) (x a:a5)=bK ((2*eK*n a*x a:Z)*t):=λa=>by rw[fourier_coe_apply];congr 1;push_cast;ring
 simp only[this];rw[<-S.exp_sum,<-vY];push_cast;rfl
variable[aC 𝓘(Z,H 2->S) ∞ M]
lemma nT.GG{k:M->c9 (H 4)}{v:H 4->aX M}(J:∀b,nT (λc=>k c b)<|v b)(f:H 4->P):nD (λc=>(dk f<|k c).re) (λc=>(dk f<|k c).im) (λc=>∑b,(2*eK*f b)•v b c):=by
 choose D E K using J;have L:∀b,dZ 2<|D b:=λb a=>let⟨l,p,d,m,_⟩:=E b a;⟨l,p,d,m⟩;have N:∀a,∃(g:ib M)(x:M->Z),bF g/\a∈g/\f5 𝓘(Z,H 2->S) 𝓘(Z,Z) ∞ x g/\(∀c∈g,dk f (k c)=bK ((x c:S)*t))/\a8 (λe=>x<|(bq (H 2->S) a).symm e) (∑b,(2*eK*f b)•v b a) (bq (H 2->S) a a):=λa=>by
  choose l p z m Q usingλb=>E b a;have h:bF<|⋂b,l b:=EZ λb=>(m b).1;have R:a∈⋂b,l b:=xe.2 z;refine⟨⋂b,l b,λc=>∑b,2*eK*f b*p b c,h,R,?_,λc q=>?_,?_⟩;.have y:∀b,f5 𝓘(Z,H 2->S) 𝓘(Z,Z) ∞ (λc=>2*eK*f b*p b c)<|⋂b,l b:=λb=>sv.mul<|(m b).2.1.mono<|iInter_subset _ b;simp only[ly];exact(((y 0).add<|y 1).add<|y 2).add<|y 3
  .rw[<-z8];congr 1;exact dB λb=>Q b c<|xe.1 q b
  refine uD λb _=>a8.const_mul ?_ _;have T:a8 (λe=>D b a<|(bq (H 2->S) a).symm e) (v b a)<|bq (H 2->S) a a:=by rw[<-K];exact((L b).af a).hasFDerivAt
  refine(T.add_const<|p b a).congr_of_eventuallyEq ?_;have U:=((bq (H 2->S) a).continuousAt_symm<|gK _ a).eventually_mem (s:=l b) (by rw[(bq (H 2->S) a).left_inv<|aL _ a];exact(m b).1.mem_nhds<|z b);filter_upwards[U]with e r;rw[(m b).2.2 a (z b) _ r];ring
 have A:∀u:Z,(bK<|(u:S)*t).re=k7 u:=Bz;have B:∀u:Z,(bK<|(u:S)*t).im=kn u:=BA;have F:∀{a:M}{g:ib M},bF g->a∈g->∀ᶠe in 𝓝 (bq (H 2->S) a a),(bq (H 2->S) a).symm e∈g:=λ{a g}h d=>((bq (H 2->S) a).continuousAt_symm<|gK _ a).eventually_mem (by rw[(bq (H 2->S) a).left_inv<|aL _ a];exact h.mem_nhds d);refine⟨λa=>?_,λa=>?_,λa=>?_,λa=>?_⟩<;>obtain⟨g,x,h,d,G,n,I⟩:=N a;.refine((Z.contDiff_cos.contMDiff.comp_contMDiffOn G).contMDiffAt<|h.mem_nhds d).congr_of_eventuallyEq ?_;filter_upwards[h.mem_nhds d]with c q;rw[n c q,A];rfl
 .refine((Z.contDiff_sin.contMDiff.comp_contMDiffOn G).contMDiffAt<|h.mem_nhds d).congr_of_eventuallyEq ?_;filter_upwards[h.mem_nhds d]with c q;rw[n c q,B];rfl
 .refine((I.cos.sub_const (dk f<|k a).re).congr_of_eventuallyEq (f₁:=λe=>dl (λc=>(dk f<|k c).re) a<|(bq (H 2->S) a).symm e) ?_).fderiv.trans ?_;.filter_upwards[F h d]with e r;rw[dl,n _ r,A]
  .rw[(bq (H 2->S) a).left_inv<|aL _ a,n a d,B]
 refine((I.sin.sub_const (dk f<|k a).im).congr_of_eventuallyEq (f₁:=λe=>dl (λc=>(dk f<|k c).im) a<|(bq (H 2->S) a).symm e) ?_).fderiv.trans ?_;.filter_upwards[F h d]with e r;rw[dl,n _ r,B]
 rw[(bq (H 2->S) a).left_inv<|aL _ a,n a d,A]
lemma nT.Fz{g:M->a5}{n p:aX M}(s:nT g n)(u:Ex (p-n)):∃v,nT v p:=by
 obtain⟨h,q,x⟩:=s;obtain⟨b,r,y⟩:=u;have z:dZ 2 h:=λk=>let⟨l,d,m,c,_⟩:=q k;⟨l,d,m,c⟩;refine⟨λa=>g a+(b a:a5),λe f=>h e f+dl b e f,λk=>?_,λa=>?_⟩
 .obtain⟨l,d,m,c,A⟩:=q k;refine⟨l,λa=>d a+b a,m,⟨c.1,c.2.1.add r.contMDiffOn,λe B f D=>?_⟩,λa E=>?_⟩;.simp only[c.2.2 e B f D,dl];ring
  .change g a+_=((d a+b a:Z):a5);rw[A a E];exact(AddCircle.coe_add _ _ _).symm
 refine((z.af a).hasFDerivAt.add ((bU r).af a).hasFDerivAt).fderiv.trans ?_;change j 2 h a+j 2 (dl b) a=_;rw[x,y];simp
variable[aI M][bN M][dH M][bc M]{μ:b9 M}[aK μ]{A:bz 2 M}
lemma CM(p q:Z)(a b g c d:(H 2->S)→L[Z]Z):a6 a (p•b+q•g) c d=p*a6 a b c d+q*a6 a g c d:=by simp only[a6,c5,fm,bv,eh];ring
lemma pV(a b c d:(H 2->S)→L[Z]Z):a6 c d a b=a6 a b c d:=by simp only[a6];rw[aB c a,aB c b,aB d a,aB d b];ring
lemma CN(p q e f:Z)(a b c d:(H 2->S)→L[Z]Z):a6 (p•a+q•b) (e•a+f•b) c d=(p*f-q*e)*a6 a b c d:=by
 have k:∀a,bd 2 a a=0:=λa=>by have:=aB (n:=2) a a;linarith
 simp only[a6,c5,fm,bv,eh,k,aB b a];ring
lemma yq(b:∀e,KC<|A.aA e)(a:aX M)(p q:Z):JF A (p•a+q•JF A a)=(-q)•a+p•JF A a:=by rw[tO b,xY b];funext y;ext v;simp;ring
lemma tJ{a b:Z}(c:a≠0\/b≠0):0<a^2+b^2:=by rcases c with h|h<;>positivity
lemma A8(E:ch 2 M)(ad:∀n∈bw (H 2->S) M,μ.restrict n.source=an n)(y:∀ae,KC<|A.aA ae){p q:M->Z}{b c F d e:aX M}{f g:Z}(ap:f≠0\/g≠0)(z:nD p q ((f•b+g•JF A b)+F))(G:Hm A c)(I:Hm A b)(aq:∀a,b a≠0->∃k l:Z,c a=k•b a+l•JF A b a)(J:Cl d)(K:Cl e)(ar:∀a L,a6 (F a) L (d a) (e a)=0):(∫a,p a*a6 (c a) (b a) (d a) (e a)∂μ=0/\∫a,q a*a6 (c a) (b a) (d a) (e a)∂μ=0)/\∫a,p a*a6 (c a) (JF A b a) (d a) (e a)∂μ=0/\∫a,q a*a6 (c a) (JF A b a) (d a) (e a)∂μ=0:=by
 have N:=tJ ap;set r:=f^2+g^2 with B;have as:=yq y b f g;have Q:∀a,JF A (f•b+g•JF A b) a=(-g)•b a+f•JF A b a:=λa=>by rw[as];rfl
 have s:=z.uP E ad y G J K ar (λa ax=>by
  have ay:b a≠0:=λR=>by
   have aM:JF A b a=0:=by have:=(cH y a).2.2.2 0 0 0 0;simpa[JF,R]using this
   exact ax (by simp[R,aM])
  obtain⟨k,l,n⟩:=aq a ay;refine⟨(k*f+l*g)/r,(l*f-k*g)/r,?_⟩;rw[Q,n];ext L;simp only[aP,aZ,aW,cP,di];field_simp;rw[B];ring);have aQ:∀{m:aX M},Cl m->ai λa=>a6 (c a) (m a) (d a)<|e a:=λD=>G.1.eC E D J K;have T:∀{h:M->Z}{m:aX M},ai h->Cl m->bH (λa=>h a*a6 (c a) (m a) (d a) (e a)) μ:=λu D=>aR<|u.mul<|aQ D;have U:∀{h:M->Z},ai h->∫a,h a*a6 (c a) ((f•b+g•JF A b) a) (d a) (e a)∂μ=0->∫a,h a*a6 (c a) (JF A (f•b+g•JF A b) a) (d a) (e a)∂μ=0->∫a,h a*a6 (c a) (b a) (d a) (e a)∂μ=0/\∫a,h a*a6 (c a) (JF A b a) (d a) (e a)∂μ=0:=by
  intro h u aS aY;set v:=∫a,h a*a6 (c a) (b a) (d a) (e a)∂μ with a0;set x:=∫a,h a*a6 (c a) (JF A b a) (d a) (e a)∂μ with a1;have V:∀k l:Z,∫a,h a*a6 (c a) (k•b a+l•JF A b a) (d a) (e a)∂μ=k*v+l*x:=λk l=>by rw[a0,a1,<-aH,<-aH,<-ct ((T u I.1).const_mul k)<|(T u I.2).const_mul l];refine bA<|aw λa=>?_;simp only[CM];ring
  have W:f*v+g*x=0:=by rw[<-V];exact aS
  have X:-g*v+f*x=0:=by rw[<-V];simpa only[Q]using aY
  constructor
  .have:r*v=0:=by rw[B];linear_combination f*W-g*X
   exact(i_.1 this).resolve_left N.ne'
  have:r*x=0:=by rw[B];linear_combination g*W+f*X
  exact(i_.1 this).resolve_left N.ne'
 have a2:ai p:=z.sC.continuous;have a3:ai q:=z.sS.continuous;have Y:=U a2 s.1.1 s.2.1;have aa:=U a3 s.1.2 s.2.2;exact⟨⟨Y.1,aa.1⟩,Y.2,aa.2⟩
lemma D0(q:ch 2 M)(r:∀g∈bw (H 2->S) M,μ.restrict g.source=an g)(h:∀s,KC<|A.aA s){l m:M->Z}{b e f:aX M}{c d:Z}(u:c≠0\/d≠0)(v:nD l m (c•b+d•JF A b))(n:Hm A b)(x:Cl e)(y:Cl f):∫a,l a*a6 (e a) (f a) (b a) (JF A b a)∂μ=0/\∫a,m a*a6 (e a) (f a) (b a) (JF A b a)∂μ=0:=by
 have z:=tJ u;have p:=v.yw q r ((n.iv h (n.J h) c d).2) x y;have g:∀a,a6 ((c•b+d•JF A b) a) (JF A (c•b+d•JF A b) a) (e a) (f a)=(c^2+d^2)*a6 (e a) (f a) (b a) (JF A b a):=λa=>by rw[yq h];change a6 (c•b a+d•JF A b a) ((-d)•b a+c•JF A b a) (e a) (f a)=_;rw[CN,pV<|b a];ring
 have B:∀k:M->Z,∫a,k a*((c^2+d^2)*a6 (e a) (f a) (b a) (JF A b a))∂μ=(c^2+d^2)*∫a,k a*a6 (e a) (f a) (b a) (JF A b a)∂μ:=λk=>by rw[<-aH];exact bA (aw λa=>by ring)
 simp only[g,B,i_,z.ne',false_or]at p;exact p
lemma n7(h:ch 2 M)(k:∀z∈bw (H 2->S) M,μ.restrict z.source=an z)(l:∀D,KC<|A.aA D){m p:M->Z}{c b d:aX M}{q r s u:Z}(E:(q≠0\/r≠0)\/(s≠0\/u≠0))(f:nD m p ((q•c+r•JF A c)+(s•b+u•JF A b)))(v:Hm A d)(x:Hm A c)(g:Hm A b)(F:∀a,c a≠0->∃G I:Z,d a=G•c a+I•JF A c a):(∫a,m a*a6 (d a) (c a) (b a) (JF A b a)∂μ=0/\∫a,p a*a6 (d a) (c a) (b a) (JF A b a)∂μ=0)/\∫a,m a*a6 (d a) (JF A c a) (b a) (JF A b a)∂μ=0/\∫a,p a*a6 (d a) (JF A c a) (b a) (JF A b a)∂μ=0:=by
 by_cases e:q≠0\/r≠0
 .refine A8 h k l e f v x F g.1 g.2 λa y=>?_;change a6 (s•b a+u•JF A b a) y (b a) (JF A b a)=0;have J:∀c,bd 2 c c=0:=λc=>by have:=aB (n:=2) c c;linarith
  simp only[a6,c5,bv,J,aB (JF A b a) (b a)];rw[aB y<|JF A b a,aB y<|b a];ring
 have B:=E.resolve_left e;push Not at e;rw[e.1,e.2,g7,g7,cO,od]at f;exact⟨D0 h k l B f g v.1 x.1,D0 h k l B f g v.1 x.2⟩
lemma A9(I:ch 2 M)(J:∀e∈bw (H 2->S) M,μ.restrict e.source=an e)(z:∀W,KC<|A.aA W){K L:M->Z}{c b r e:aX M}{s u g h:Z}(X:(s≠0\/u≠0)\/(g≠0\/h≠0))(B:nD K L ((s•c+u•JF A c)+(g•b+h•JF A b)))(N:Hm A r)(Q:Hm A e)(D:Hm A c)(E:Hm A b)(R:∀a,c a≠0->∃k l:Z,r a=k•c a+l•JF A c a)(y:∀a,b a≠0->∃k l:Z,e a=k•b a+l•JF A b a){m f:aX M}(F:m=c\/m=JF A c)(v:f=b\/f=JF A b):∫a,K a*a6 (r a) (m a) (e a) (f a)∂μ=0/\∫a,L a*a6 (r a) (m a) (e a) (f a)∂μ=0:=by
 have T:∀{b f e:aX M},(∀a,b a≠0->∃k l:Z,e a=k•b a+l•JF A b a)->(f=b\/f=JF A b)->∀(g h:Z)a x,a6 ((g•b+h•JF A b) a) x (e a) (f a)=0:=by
  intro b f e y v g h a x;have Y:∀c,bd 2 c c=0:=λc=>by have:=aB (n:=2) c c;linarith
  change a6 (g•b a+h•JF A b a) x (e a) (f a)=0;by_cases p:b a=0
  .have aa:JF A b a=0:=by have:=(cH z a).2.2.2 0 0 0 0;simpa[JF,p]using this
   rw[p,aa];simp[a6,bd]
  obtain⟨k,l,ad⟩:=y a p;have G:∃U V:Z,f a=U•b a+V•JF A b a:=by
   rcases v with d|d;.exact⟨1,0,by rw[d];simp⟩
   exact⟨0,1,by rw[d];simp⟩
  obtain⟨U,V,G⟩:=G;rw[ad,G];simp only[a6,c5,fm,bv,eh,Y,aB (JF A b a) (b a),aB x (b a),aB x (JF A b a)];ring
 have ae:Cl f:=by rcases v with d|d<;>rw[d];exacts[E.1,E.2]
 have ap:Cl m:=by rcases F with d|d<;>rw[d];exacts[D.1,D.2]
 by_cases p:s≠0\/u≠0;.have q:=A8 I J z p B N D R Q.1 ae<|T y v g h;rcases F with d|d<;>rw[d];exacts[q.1,q.2]
 have aq:=X.resolve_left p;rw[v_<|s•c+u•JF A c]at B;have q:=A8 I J z aq B Q E y N.1 ap<|T R F s u;simp only[pV (r _) (m _)]at q;rcases v with d|d<;>rw[d];exacts[q.1,q.2]
variable{e f:g8 Z (aX M)}{a c b d:aX M}{K h g:Z}
lemma tU(k:aX M):Ex<|k-k:=by rw[fL];exact(j9 M).zero_mem
lemma fQ.yB[d9 M](k:fQ μ e f a c b d K h g)(p:ch 2 M)(q:∀y∈bw (H 2->S) M,μ.restrict y.source=an y)(z:∀E,KC<|A.aA E)(F:j9 M<=e)(X:K≠0)(G:∀B∈e,Hm A B->JF A B∈e){m r:aX M}(D:m∈e)(I:r∈e)(J:Nn μ m r b d=1)(L:Nn μ a m b d=0)(N:Nn μ c m b d=0):∃l∈e,Hm A l/\Nn μ l a b d=0/\Nn μ l c b d=0/\Nn μ l (JF A l) b d≠0:=by
 obtain⟨l,⟨s,u⟩,Q⟩:=Cl.bs p z F k.fu D;have R:=k.gf _ k.j8;have T:=k.gf _ k.mK;have v:∀n,Cl n->Nn μ l n b d=Nn μ m n b d:=λn U=>bO p q (k.fu _ D) Q U (tU n) R (tU _) T<|tU _;refine⟨l,s,u,?_,?_,λV=>?_⟩;.rw[v _<|k.fu _ k.ko,c8,L,lF]
 .rw[v _<|k.fu _ k.oz,c8,N,lF]
 have x:=k.tb p q s (G l s u) f.zero_mem f.zero_mem;rw[cO,cO,V]at x;simp only[xZ,fI,cO,fJ]at x;have W:=u.eq_zero_of_Qq p q z x;have:=v r<|k.fu _ I;rw[W,AZ,J]at this;exact By this
lemma vm(m:∀n,KC<|A.aA n){l:aX M}{y:M}(p:l y=0):JF A l y=0:=by have:=(cH m y).2.2.2 0 0 0 0;simpa[JF,p]using this
lemma DN(E:∀Q,KC<|A.aA Q){l m r s:aX M}(k:M)(R:l k≠0->∃p q:Z,r k=p•l k+q•JF A l k)(T:m k≠0->∃p q:Z,s k=p•m k+q•JF A m k):∃p q v x:Z,let u:=a6 (l k) (JF A l k) (m k) (JF A m k);(a6 (r k) (l k) (m k) (JF A m k)=-q*u/\a6 (r k) (JF A l k) (m k) (JF A m k)=p*u)/\(a6 (s k) (m k) (l k) (JF A l k)=-x*u/\a6 (s k) (JF A m k) (l k) (JF A l k)=v*u)/\(a6 (r k) (l k) (s k) (m k)=q*x*u/\a6 (r k) (l k) (s k) (JF A m k)=-q*v*u/\a6 (r k) (JF A l k) (s k) (m k)=-p*x*u/\a6 (r k) (JF A l k) (s k) (JF A m k)=p*v*u)/\(u≠0->a6 (r k) (JF A r k) (s k) (JF A s k)=(p^2+q^2)*(v^2+x^2)*u):=by
 have F:∀l,bd 2 l l=0:=λl=>by have:=aB (n:=2) l l;linarith
 by_cases J:l k=0;.refine⟨0,0,0,0,?_⟩;simp[J,vm E J,a6,bd]
 by_cases L:m k=0;.refine⟨0,0,0,0,?_⟩;simp[L,vm E L,a6,bd]
 obtain⟨p,q,G⟩:=R J;obtain⟨v,x,I⟩:=T L;have N:∀{l r:aX M}{p q:Z},r k=p•l k+q•JF A l k->JF A r k=p•JF A l k+(-q)•l k:=by intro l r p q s;change Jg A k (r k)=_;rw[s,(cH E k).2.2.2];change p•Jg A k (l k)+q•Jg A k (Jg A k<|l k)=_;rw[(cH E k).1];ext U;simp[JF]
 refine⟨p,q,v,x,?_,?_,?_,λ_=>?_⟩;.rw[G];generalize l k=y,JF A l k=z,m k=B,JF A m k=D;constructor<;>simp only[a6,c5,bv,F,aB z y]<;>ring
 .rw[I,pV (l k)<|JF A l k,pV (l k)<|JF A l k];generalize l k=y,JF A l k=z,m k=B,JF A m k=D;constructor<;>simp only[a6,fm,eh,c5,bv,F,aB D B]<;>ring
 .rw[G,I];generalize l k=y,JF A l k=z,m k=B,JF A m k=D;refine⟨?_,?_,?_,?_⟩<;>simp only[a6,fm,eh,c5,bv,F,aB z y,aB D B]<;>ring
 rw[N G,N I,G,I];generalize l k=y,JF A l k=z,m k=B,JF A m k=D;simp only[a6,fm,eh,c5,bv,F,aB z y,aB D B];ring
end ab
namespace ab
open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ContDiff Manifold
section
variable{M:Type}[aj M][aI M][bN M]{μ:b9 M}{d:M->Z}
lemma rI(c:ai d)(e:∀y,0<=d y)(g:M->S):∫y,g y∂μ.withDensity (λy=>b7<|d y)=∫y,(d y:S)*g y∂μ:=by rw[sd c.measurable.ennreal_ofReal.aemeasurable<|aw λ_=>ou];refine bA<|aw λy=>?_;simp[uF (e y)]
lemma vD[bc M][dH M][aK μ](e:ai d)(g:∀a,0<=d a){b:M->S}(f:ai b)(h:∀a,d a=0->b a=0):dx (λa=>b a/d a)/\bH (λa=>b a/d a) (μ.withDensity λa=>b7<|d a):=by
 refine⟨f.measurable.div<|CR.comp e.measurable,?_⟩;rw[integrable_withDensity_iff_integrable_smul' e.measurable.ennreal_ofReal<|aw λ_=>ou];refine(f.integrable_of_hasCompactSupport<|bi _).congr<|aw λa=>?_;by_cases c:d a=0;.simp[c,h a c]
 have:(d a:S)≠0:=by exact_mod_cast c
 simp only[uF (g a),G7];field_simp
end
variable{M:Type}[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M][aI M][bN M][dH M][bc M]{μ:b9 M}[aK μ]
lemma Be(F:ch 2 M)(y:∀z∈bw (H 2->S) M,μ.restrict z.source=an z){f:M->c9 (H 4)}{b:H 4->aX M}(d:∀k,nT (λa=>f a k)<|b k)(l:∀a,0<=dn b a)(h:ai (dn b))(G:∀c,∫a,(dn b a:S)*dk c (f a)∂μ=if c=0 then 2 else 0){e m g:M->S}(q:ai e)(I:ai m)(A:ai g)(n:∀a,dn b a=0->e a=0)(J:∀a,dn b a=0->m a=0)(B:∀a,dn b a=0->g a=0)(K:∀a,e a*m a=dn b a*g a)(r:∀c,∫a,dk c (f a)*e a∂μ=0)(L:∀c,∫a,dk c (f a)*m a∂μ=0)(N:∀c,∫a,dk c (f a)*g a∂μ=0)(a:M):g a=0:=by
 haveI:=en y;have s:=(mY d).measurable;obtain⟨aS,Q,R,T,U,V⟩:=xx F y d l h;set p:=μ.withDensity (λa=>b7<|dn b a)with W;haveI:aK p:=oE (h.integrable_of_hasCompactSupport<|bi _).2;have X:p.map f=(2:qm)•b8:=by haveI:aK<|(2:qm)•(b8:b9 (c9<|H 4)):=Measure.smul_finite _ (by simp);refine rZ λc=>?_;rw[ll s.aemeasurable (dk c).continuous.aestronglyMeasurable,rI h l,G,IR,uj];split_ifs<;>simp
 have u:∀{e:M->S},ai e->(∀a,dn b a=0->e a=0)->(∀c,∫a,dk c (f a)*e a∂μ=0)->dx (λa=>e a/dn b a)/\bH (λa=>e a/dn b a) p/\∀v,aF v->∫D in f⁻¹' v,e D/dn b D∂p=0:=λ{e}q n r=>by
  obtain⟨Y,k⟩:=vD (μ:=μ) h l q n;refine⟨Y,k,λv aa=>ns s k (λc=>?_) aa⟩;rw[rI h l,<-r c];refine bA<|aw λa=>?_;by_cases d:dn b a=0;.simp[d,n a d]
  have:(dn b a:S)≠0:=by exact_mod_cast d
  simp only;field_simp
 have x:∀a,e a/dn b a*(m a/dn b a)=g a/dn b a:=λa=>by
  by_cases d:dn b a=0;.simp[d]
  have:(dn b a:S)≠0:=by exact_mod_cast d
  rw[div_mul_div_comm,K];field_simp
 obtain⟨ad,ae,ap⟩:=u q n r;obtain⟨aq,ar,as⟩:=u I J L;obtain⟨aY,ax,ay⟩:=u A B N;have:=m6 s X Q R T U V ad aq ae ar (by simpa only[x]using ax) ap as (by simpa only[x]using ay);rw[W,ae_withDensity_iff h.measurable.ennreal_ofReal]at this;have aM:g=ᵐ[μ]λ_=>0:=by
  filter_upwards[this]with a aQ;by_cases d:dn b a=0;.exact B a d
  have E:=aQ (by simpa using Db (l a) (Ne.symm d));rw[x,div_eq_zero_iff]at E;exact E.resolve_right (by exact_mod_cast d)
 exact fN ((A.ae_eq_iff_eq μ ak).1 aM) a
end ab
namespace ab
open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ContDiff Manifold
section
variable{M:Type}[aj M][aI M][bN M][dH M][bc M]{μ:b9 M}[aK μ]{Φ:M->c9 (H 4)}
lemma tL(f:ai Φ){G:M->Z}(g:ai G)(h:∫y,G y∂μ=0)(k:∀n:H 4->P,n≠0->∫y,(dk n<|Φ y).re*G y∂μ=0/\∫y,(dk n<|Φ y).im*G y∂μ=0)(n:H 4->P):∫y,dk n (Φ y)*(G y:S)∂μ=0:=by
 have d:bH (λy=>dk n (Φ y)*(G y:S)) μ:=(((dk n).continuous.comp f).mul<|ia.comp g).integrable_of_hasCompactSupport<|bi _;by_cases e:n=0;.subst e;rw[Hu];simp only[Aj,fW];rw[nA,h,S.ofReal_zero]
 obtain⟨a,b⟩:=k n e;apply e9;.rw[<-l6,<-av.integral_comp_comm d];simpa using a
 rw[<-l7,<-au.integral_comp_comm d];simpa using b
lemma pz(k:ai Φ){c d:M->S}(g:ai c)(l:ai d)(m:∀b:H 4->P,∫a,dk b (Φ a)*c a∂μ=0)(n:∀b:H 4->P,∫a,dk b (Φ a)*d a∂μ=0)(e f:S)(b:H 4->P):∫a,dk b (Φ a)*(e*c a+f*d a)∂μ=0:=by
 have h:∀{c:M->S},ai c->bH (λa=>dk b (Φ a)*c a) μ:=λg=>(((dk b).continuous.comp k).mul g).integrable_of_hasCompactSupport<|bi _;have p:∀a,dk b (Φ a)*(e*c a+f*d a)=e*(dk b (Φ a)*c a)+f*(dk b (Φ a)*d a):=λa=>by ring
 simp only[p];rw[ct ((h g).const_mul e)<|(h l).const_mul f,aH,aH,m,n];simp
end
variable{M:Type}[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M][aI M][bN M][dH M][bc M]{μ:b9 M}[aK μ]{A:bz 2 M}{e f:g8 Z (aX M)}{a c b d:aX M}{K h g:Z}
lemma zc{r u v s x y:aX M}{z m B n l:Z}(U:m≠0)(V:n≠0)(D:l≠0)(W:v=z•r+m•u)(X:y=B•s+n•x)(k:H 4->P):∃E F G I:Z,(k≠0->(E≠0\/F≠0)\/(G≠0\/I≠0))/\(λJ=>∑p,(2*eK*k p)•(![r,u,l•s,l•x]:H 4->aX M) p J)=(E•r+F•v)+(G•s+I•y):=by
 have q:=Z.pi_ne_zero;refine⟨2*eK*k 0-2*eK*k 1/m*z,2*eK*k 1/m,2*eK*k 2*l-2*eK*k 3*l/n*B,2*eK*k 3*l/n,λY=>?_,?_⟩
 .by_contra L;push Not at L;obtain⟨⟨N,Q⟩,R,T⟩:=L;rw[Q]at N;rw[T]at R;have aa:(k 1:Z)=0:=by simpa[U,q]using Q
  have ad:(k 3:Z)=0:=by simpa[V,q,D]using T
  have ae:(k 0:Z)=0:=by simpa[q]using N
  have ap:(k 2:Z)=0:=by simpa[q,D]using R
  refine Y<|dB λp=>?_;fin_cases p;exacts[by exact_mod_cast ae,by exact_mod_cast aa,by exact_mod_cast ap,by exact_mod_cast ad]
 funext J;ext aq;rw[W,X];simp only[ly,aP,aZ,aW,cP,di,Gd,Gs,Iw];field_simp;ring
set_option maxHeartbeats 1600000 in lemma fQ.A4[d9 M](p:fQ μ e f a c b d K h g)(z:ch 2 M)(F:∀G∈bw (H 2->S) M,μ.restrict G.source=an G)(B:∀bo,KC<|A.aA bo)(ce:j9 M<=e)(cf:j9 M<=f)(l:Hm A a)(ar:Hm A c)(m:Hm A b)(as:Hm A d)(cW:K≠0)(cX:h≠0)(cY:g≠0){bp br bB bC:aX M}(cg:bp∈e)(ci:br∈e)(cl:bB∈f)(cp:bC∈f)(cq:Nn μ bp br b d=1)(cr:Nn μ a bp b d=0)(c0:Nn μ a br b d=0)(cs:Nn μ c bp b d=0)(c1:Nn μ c br b d=0)(cu:Nn μ a c bB bC=1)(cv:Nn μ a c b bB=0)(c2:Nn μ a c b bC=0)(cw:Nn μ a c d bB=0)(c3:Nn μ a c d bC=0){X:Z}(c4:X^2=2){Φ:M->c9 (H 4)}(cx:∀bo,nT (λk=>Φ k bo)<|(![a,c,X•b,X•d]:H 4->aX M) bo):False:=by
 have D:∀u ax ay aM:aX M,Nn μ ay aM u ax=Nn μ u ax ay aM:=eE;obtain⟨bD,-,dY,U,bM⟩:=p.B7 z F B ce cf l ar m as cW cY cg ci cl cp cq cr c0 cs c1 cu cv c2 cw c3;obtain⟨bV,-,d0,V,bX⟩:=p.symm.B7 z F B cf ce m as l ar cX (wf.2 cY) cl cp cg ci (by rw[D];exact cu) (by rw[D];exact cv) (by rw[D];exact c2) (by rw[D];exact cw) (by rw[D];exact c3) (by rw[D];exact cq) (by rw[D];exact cr) (by rw[D];exact c0) (by rw[D];exact cs) (by rw[D];exact c1);obtain⟨c',d1⟩:=CA B bM bX p.te;have cy:U≠0:=G9 c'.ne';have d2:V≠0:=lN c'.ne';have d3:X≠0:=by rintro rfl;norm_num at c4
 obtain⟨Y,aY,v,b1,d4,d5⟩:=p.yB z F B ce cW bD cg ci cq cr cs;obtain⟨G,W,x,dc,d_,ea⟩:=p.symm.yB z F B cf cX bV cl cp (by rw[D];exact cu) (by rw[D];exact cv) (by rw[D];exact cw);have b2:=v.sW z F B l<|p.nX _ aY _ (bD _ aY v) _ p.ko _ l.2;have b3:=x.sW z F B m<|p.nY _ W _ (bV _ W x) _ p.j8 _ m.2;have a0:=bD _ p.ko l;have a1:=bV _ p.j8 m;have cz:Nn μ Y (JF A a) b d=0:=by rw[bM,kU z v.1 (by simpa using Cl.iv l.1 l.1 dY 0) (by simpa using Cl.iv ar.1 ar.1 U 0) m.1 as.1,lP,lP,b1,d4];ring
 have eb:Nn μ G (JF A b) a c=0:=by rw[bX,kU z x.1 (by simpa using Cl.iv m.1 m.1 d0 0) (by simpa using Cl.iv as.1 as.1 V 0) l.1 ar.1,lP,lP,dc,d_];ring
 set u:H 4->aX M:=![a,c,X•b,X•d]with e5;have I:=mY cx;have aQ:∀r:H 4->P,∃N Q R T:Z,(r≠0->(N≠0\/Q≠0)\/(R≠0\/T≠0))/\nD (λk=>(dk r<|Φ k).re) (λk=>(dk r<|Φ k).im) ((N•a+Q•JF A a)+(R•b+T•JF A b)):=λr=>by obtain⟨N,Q,R,T,q,s⟩:=zc (M:=M) cy d2 d3 bM bX r;exact⟨N,Q,R,T,q,s▸nT.GG cx r⟩
 have ef:∀k,a k≠0->∃J L:Z,a k=J•a k+L•JF A a k:=λk _=>⟨1,0,by simp⟩;have ad:=λ{u ax ay aM:aX M}(q:Cl u)(s:Cl ax)(cB:Cl ay)(cC:Cl aM)=>q.eC z s cB cC;have a2:∀k,dn u k=2*a6 (a k) (c k) (b k) (d k):=λk=>by change a6 (a k) (c k) (X•b k) (X•d k)=_;rw[<-c4];simp only[a6,bv,eh];ring
 have b4:∀k,a6 (a k) (JF A a k) (b k) (JF A b k)=U*V/2*dn u k:=λk=>by
  have cy:∀a3,bd 2 a3 a3=0:=λa3=>by have:=aB (n:=2) a3 a3;linarith
  rw[a2,bM,bX];simp only[a6,cP,di,c5,fm,bv,eh,cy];rw[aB (c k)<|b k];ring
 have cF:ai<|dn u:=by have:dn u=λk=>2*a6 (a k) (c k) (b k) (d k):=dB a2;rw[this];exact ak.mul<|ad l.1 ar.1 m.1 as.1
 have ei:∀k,0<=dn u k:=λk=>by rw[a2];exact fZ Fk.le<|d1 k
 have cG:(U*V/2:Z)≠0:=by positivity
 have ej:∀r,∫k,(dn u k:S)*dk r (Φ k)∂μ=if r=0 then 2 else 0:=λr=>by
  split_ifs with h0;.subst h0;rw[Hu];simp only[Aj,jK];rw[nA];simp only[a2];rw[aH];change((2*Nn μ a c b d:Z):S)=2;rw[p.te];simp
  obtain⟨N,Q,R,T,q,s⟩:=aQ r;have a4:=(n7 z F B (q h0) s l l m ef).2;have dd:bH (λk=>(dn u k:S)*dk r (Φ k)) μ:=((ia.comp cF).mul<|(dk r).continuous.comp I).integrable_of_hasCompactSupport<|bi _;have df:∀a':M->Z,∫k,a' k*a6 (a k) (JF A a k) (b k) (JF A b k)∂μ=0->∫k,dn u k*a' k∂μ=0:=λa' b'=>by
   simp only[b4]at b';have:∀k,a' k*(U*V/2*dn u k)=U*V/2*(dn u k*a' k):=λk=>by ring
   simp only[this]at b';rw[aH]at b';exact(i_.1 b').resolve_left cG
  apply e9;.rw[<-l6,<-av.integral_comp_comm dd];simpa using df _ a4.1
  rw[<-l7,<-au.integral_comp_comm dd];simpa using df _ a4.2
 have aS:∀ae∈e,Nn μ Y ae b d=0->∀k∈f,∀bb∈f,∫E,a6 (Y E) (ae E) (k E) (bb E)∂μ=0:=λae cI h0 k bf bb cK=>by have:=p.fk _ aY _ cI _ bf _ cK;rw[h0,iS]at this;exact this
 have dg:∀ae∈f,Nn μ G ae a c=0->∀k∈e,∀bb∈e,∫E,a6 (G E) (ae E) (k E) (bb E)∂μ=0:=λae cI h0 k bf bb cK=>by have:=p.symm.fk _ W _ cI _ bf _ cK;rw[h0,iS]at this;exact this
 have em:=tL (μ:=μ) I (ad v.1 l.1 m.1 m.2) (aS _ p.ko b1 _ p.j8 _ a1) λr h0=>by obtain⟨N,Q,R,T,q,s⟩:=aQ r;exact(n7 z F B (q h0) s v l m b2).1
 have eq:=tL (μ:=μ) I (ad v.1 l.2 m.1 m.2) (aS _ a0 cz _ p.j8 _ a1) λr h0=>by obtain⟨N,Q,R,T,q,s⟩:=aQ r;exact(n7 z F B (q h0) s v l m b2).2
 have er:=tL (μ:=μ) I (ad x.1 m.1 l.1 l.2) (dg _ p.j8 dc _ p.ko _ a0) λr h0=>by obtain⟨N,Q,R,T,q,s⟩:=aQ r;rw[v_]at s;exact(n7 z F B (q h0).symm s x m l b3).1
 have eu:=tL (μ:=μ) I (ad x.1 m.2 l.1 l.2) (dg _ a1 eb _ p.ko _ a0) λr h0=>by obtain⟨N,Q,R,T,q,s⟩:=aQ r;rw[v_]at s;exact(n7 z F B (q h0).symm s x m l b3).2
 have ca:=λ{cb cc:aX M}(ev:cb=a\/cb=JF A a)(ew:cc=b\/cc=JF A b)(ex:Cl cb)(ey:Cl cc)(h0:∫E,a6 (Y E) (cb E) (G E) (cc E)∂μ=0)=>tL (μ:=μ) I (ad v.1 ex x.1 ey) h0 λr h0=>by obtain⟨N,Q,R,T,q,s⟩:=aQ r;exact A9 z F B (q h0) s v x l m b2 b3 ev ew
 have eA:=ca (.inl d') (.inl d') l.1 m.1<|aS _ p.ko b1 _ W _ p.j8;have eB:=ca (.inl d') (.inr d') l.1 m.2<|aS _ p.ko b1 _ W _ a1;have eD:=ca (.inr d') (.inl d') l.2 m.1<|aS _ a0 cz _ W _ p.j8;have eF:=ca (.inr d') (.inr d') l.2 m.2<|aS _ a0 cz _ W _ a1;have aa:=λ{u ax ay aM:aX M}(q:Cl u)(s:Cl ax)(cB:Cl ay)(cC:Cl aM)=>ia.comp<|ad q s cB cC;have dl:=aa v.1 l.1 m.1 m.2;have dm:=aa v.1 l.2 m.1 m.2;have dq:=aa x.1 m.1 l.1 l.2;have ds:=aa x.1 m.2 l.1 l.2;have dz:=aa v.1 l.1 x.1 m.1;have dC:=aa v.1 l.1 x.1 m.2;have dF:=aa v.1 l.2 x.1 m.1;have dG:=aa v.1 l.2 x.1 m.2;have eJ:=pz (μ:=μ) I dm dl eq em 1<|-t;have eQ:=pz (μ:=μ) I ds dq eu er 1<|-t;have eS:=pz (μ:=μ) I dG dz eF eA 1<|-1;have eT:=pz (μ:=μ) I dC dF eB eD 1 1;have dM:=(ak (y:=(1:S))).mul dG|>.add ((ak (y:=(-1:S))).mul dz);have dN:=(ak (y:=(1:S))).mul dC|>.add ((ak (y:=(1:S))).mul dF);have eU:=pz (μ:=μ) I dM dN eS eT ((U*V/2:Z):S)<|-(((U*V/2:Z):S)*t);have bh:=λk=>DN B k (b2 k)<|b3 k;have cL:∀k,dn u k=0->a6 (a k) (JF A a k) (b k) (JF A b k)=0:=λk h0=>by rw[b4,h0,fI]
 have eV:=Be z F cx ei cF ej ((ak.mul dm).add<|ak.mul dl) ((ak.mul ds).add<|ak.mul dq) ((ak.mul dM).add<|ak.mul dN) (λk h0=>by obtain⟨J,L,bl,bm,⟨ap,aq⟩,-⟩:=bh k;simp only[cP,jm,bj,ap,aq,cL k h0];simp) (λk h0=>by obtain⟨J,L,bl,bm,-,⟨ap,aq⟩,-⟩:=bh k;simp only[cP,jm,bj,ap,aq,cL k h0];simp) (λk h0=>by obtain⟨J,L,bl,bm,-,-,⟨ap,aq,cM,cN⟩,-⟩:=bh k;simp only[cP,jm,bj,ap,aq,cM,cN,cL k h0];simp) (λk=>by obtain⟨J,L,bl,bm,⟨ap,aq⟩,⟨cM,cN⟩,⟨cR,cS,cT,cU⟩,-⟩:=bh k;simp only[cP,jm,bj,ap,aq,cM,cN,cR,cS,cT,cU,b4 k];push_cast;ring_nf;simp only[t9];ring) eJ eQ eU;have eW:∀k,dn u k≠0->a6 (Y k) (JF A Y k) (G k) (JF A G k)=0:=λk h0=>by
  obtain⟨J,L,bl,bm,-,-,⟨cR,cS,cT,cU⟩,eX⟩:=bh k;have dO:a6 (a k) (JF A a k) (b k) (JF A b k)≠0:=by rw[b4];exact gj cG h0
  rw[eX dO];have a4:=eV k;simp only[cP,jm,bj,cR,cS,cT,cU]at a4;set eY:=a6 (a k) (JF A a k) (b k) (JF A b k);have e0:((U*V/2*eY:Z):S)*((J+L*t)*(bl+bm*t))=0:=by rw[<-a4];push_cast;ring_nf;simp only[t9];ring
  have e1:=(i_.1 e0).resolve_left (by exact_mod_cast gj cG dO);have dP:∀{J L:Z},(J:S)+L*t=0->J^2+L^2=0:=λ{J L}p=>by have q:=aE iI p;have s:=aE mD p;simp at q s;rw[q,s];ring
  rcases i_.1 e1 with q|q;.rw[dP q];ring
  rw[dP q];ring
 obtain⟨e2,e3⟩:∃k,dn u k≠0:=by
  by_contra dR;push Not at dR;have:Nn μ a c b d=0:=by rw[Nn,<-qU M Z (μ:=μ)];refine bA<|aw λk=>?_;have:=dR k;rw[a2]at this;simpa using this
  rw[p.te]at this;exact wh this
 have e4:=Hm.Fs B v x (y₀:=e2) (by filter_upwards[cF.continuousAt.eventually_ne e3]with k bf using eW k bf);have dS:Nn μ Y (JF A Y) G (JF A G)=0:=by rw[Nn];simp only[e4,qU]
 rw[p.fk _ aY _ (bD _ aY v) _ W _<|bV _ W x]at dS;rcases i_.1 dS with q|q;.exact d5 q
 exact ea (by rw[D];exact q)
lemma fQ.x5[d9 M](k:fQ μ e f a c b d K h g)(l:ch 2 M)(m:∀G∈bw (H 2->S) M,μ.restrict G.source=an G)(E:∀p,KC<|A.aA p)(ap:K≠0)(aq:h≠0)(ar:g≠0){I J L N:aX M}(Q:I∈e)(R:J∈e)(T:L∈f)(U:N∈f)(as:Nn μ I J b d=1)(ax:Nn μ a I b d=0)(ay:Nn μ a J b d=0)(aM:Nn μ c I b d=0)(aQ:Nn μ c J b d=0)(aS:Nn μ a c L N=1)(aY:Nn μ a c b L=0)(a0:Nn μ a c b N=0)(a1:Nn μ a c d L=0)(a2:Nn μ a c d N=0){q:Z}(a3:q^2=2){Φ:M->c9 (H 4)}(a4:∀p,nT (λV=>Φ V p)<|(![a,c,q•b,q•d]:H 4->aX M) p):False:=by
 have y:=k.fu _ k.ko;have z:=k.fu _ k.oz;have B:=k.gf _ k.j8;have D:=k.gf _ k.mK;obtain⟨X,br,a'⟩:=y.f8 l E;obtain⟨Y,bB,bb⟩:=z.f8 l E;obtain⟨aa,bC,bf⟩:=B.f8 l E;obtain⟨ad,bD,bh⟩:=D.f8 l E;have r:Ex<|a+X-a:=by rwa[eg]
 have s:Ex<|c+Y-c:=by rwa[eg]
 have u:Ex<|b+aa-b:=by rwa[eg]
 have v:Ex<|d+ad-d:=by rwa[eg]
 have ae:∀{x F:aX M},Ex (x+F-x)->Ex (q•(x+F)-q•x):=λ{x F}G=>by
  have bl:q•(x+F)-q•x=q•(x+F-x):=by funext V;ext bM;simp only[iC,di,cP,gT,aZ,aP,aW];ring
  rw[bl];exact(j9 M).smul_mem q G
 have bm:∀p,∃W,nT W ((![a+X,c+Y,q•(b+aa),q•(d+ad)]:H 4->aX M) p):=λp=>(a4 p).Fz (by fin_cases p;exacts[r,s,ae u,ae v]);choose W bo using bm;have n:=λbp:aX M=>tU bp;exact(k.Ew l m r s u v).A4 l m E JT JT a' bb bf bh ap aq ar (iN Q) (iN R) (iN T) (iN U) ((bO l m (k.fu _ Q) (n _) (k.fu _ R) (n _) B u D v).trans as) ((bO l m y r (k.fu _ Q) (n _) B u D v).trans ax) ((bO l m y r (k.fu _ R) (n _) B u D v).trans ay) ((bO l m z s (k.fu _ Q) (n _) B u D v).trans aM) ((bO l m z s (k.fu _ R) (n _) B u D v).trans aQ) ((bO l m y r z s (k.gf _ T) (n _) (k.gf _ U)<|n _).trans aS) ((bO l m y r z s B u (k.gf _ T)<|n _).trans aY) ((bO l m y r z s B u (k.gf _ U)<|n _).trans a0) ((bO l m y r z s D v (k.gf _ T)<|n _).trans a1) ((bO l m y r z s D v (k.gf _ U)<|n _).trans a2) a3 (Φ:=λV p=>W p V) bo
lemma qd{M:Type}[aj M][m:al (H 2->S) M][bc M](n:∃k:al (H 2->S) M,@aC S _ (H 2->S) _ _ (H 2->S) _ 𝓘(S,H 2->S) ω M _ k/\∀p∈k.atlas,@KC 2 M _ m p):∃A:bz 2 M,∀l,KC<|A.aA l:=by obtain⟨k,q,r⟩:=n;obtain⟨A,s⟩:=@mM 2 M _ k q _;exact⟨A,λl=>r _<|s l⟩
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff ComplexConjugate
def bs(z:S):S:=z-(du z.re:S)-(du z.im:S)*t
def gs{F:Type*}(f:S->F)(z:S):F:=f<|bs z
variable{F:Type*}
lemma jb(f:S->F)(z:S)(m n:P):gs f (z+m+n*t)=gs f z:=by
 have:bs (z+m+n*t)=bs z:=by simp only[bs,is,jd,xg,xh,ln,nO,t_,ua,fI,jK,iS,cO,fJ,od,H6];push_cast;ring
 rw[gs,this,gs]
lemma tG{x:Z}{m:P}(h:|x-m|<5/8)(c:du x≠m):3/8<=|x-du x|/\3/8<=|x-m|:=by
 have e:=jP x;have f:(1:Z)<=|(du x:Z)-m|:=by have:(1:P)<=|du x-m|:=JU<|Gu.2 c;exact_mod_cast this
 have g:|(du x:Z)-m|<=|x-du x|+|x-m|:=by have:=Ki (du x:Z) x m;rwa[Fa (du x:Z) x]at this
 constructor<;>linarith
lemma CE{d:S->F}{k:F}(c:∀z,3/8<=‖z‖->d z=k){m n:P}{z:S}(l:|z.re-m|<5/8)(p:|z.im-n|<5/8):gs d z=d (z-m-n*t):=by
 have e:∀a b:P,(z-a-b*t).re=z.re-a:=λa b=>by simp
 have f:∀a b:P,(z-a-b*t).im=z.im-b:=λa b=>by simp
 by_cases g:du z.re=m
 .by_cases h:du z.im=n;.rw[gs,bs,g,h]
  .obtain⟨a,b⟩:=tG p h;rw[gs,bs,c _<|a.trans<|(f _ _)▸bn _,c _<|b.trans<|(f _ _)▸bn _]
 obtain⟨a,b⟩:=tG l g;rw[gs,bs,c _<|a.trans<|(e _ _)▸bQ _,c _<|b.trans<|(e _ _)▸bQ _]
lemma DL{c:S->F}{e:F}(f:∀a,3/8<=‖a‖->c a=e)(b:S):gs c=ᶠ[𝓝 b]λa=>c<|a-du b.re-du b.im*t:=by have g:bF {a:S| |a.re-du b.re|<5/8}:=go (dI.sub ak).abs ak;have h:bF {a:S| |a.im-du b.im|<5/8}:=go (E0.sub ak).abs ak;have k:=g.and h;filter_upwards[k.mem_nhds ⟨(jP _).trans_lt<|by norm_num,(jP _).trans_lt<|by norm_num⟩]with a d;exact CE f d.1 d.2
lemma po[dK F][gJ Z F]{a:S->F}{c:F}(d:∀b,3/8<=‖b‖->a b=c)(e:aG Z ∞ a):aG Z ∞<|gs a:=eH.2 λf=>jt (e.comp<|(dy.sub az).sub az).contDiffAt<|DL d f
def sb(z:S):S:=(z^2-(1/256:Z))*conj (z^2+(1/256:Z))
def mq(z:S):Z:=fb<|(64*‖z‖^2-1)/3
def lv(z:S):S:=(1-mq z:Z)*sb z+(mq z:Z)
lemma rp{z:S}(h:‖z‖<=1/8):mq z=0:=by refine dW ?_;nlinarith[b5 z]
lemma AA{z:S}(h:1/4<=‖z‖):mq z=1:=by refine dp ?_;nlinarith[b5 z]
lemma Az(z:S):mq (-z)=mq z:=by rw[mq,mq,Jj]
lemma F4(z:S):lv (-z)=lv z:=by simp only[lv,sb,Az,Kj]
lemma lw{z:S}(h:1/4<=‖z‖):lv z=1:=by rw[lv,AA h];simp
lemma nt{z:S}(h:‖z‖<=1/8):lv z=sb z:=by rw[lv,rp h];simp
lemma Ae:aG Z ∞ lv:=by have a:aG Z ∞ mq:=dt.comp<|((az.mul<|jf Z).sub az).div_const _;have b:aG Z ∞ λz:S=>z^2:=dy.pow 2;have d:aG Z ∞ sb:=(b.sub az).mul<|H7.contDiff.comp<|b.add az;exact((dv.contDiff.comp<|az.sub a).mul d).add<|dv.contDiff.comp a
lemma ya(z:S):(sb z).re=‖z‖^4-(1/256)^2:=by
 have:‖z‖^4=(z.re^2+z.im^2)^2:=by rw[show‖z‖^4=(‖z‖^2)^2 by ring,<-f_,fj];ring
 rw[this,sb];simp only[C0,ln,BE,BF,is,jd,S.conj_re,S.conj_im,nO,k8,nP];ring
lemma jI(a:S):lv a=0↔a^2=(1/256:Z)\/a^2=-(1/256:Z):=by
 have g:sb a=0↔a^2=(1/256:Z)\/a^2=-(1/256:Z):=by rw[sb,i_,fo,J5,add_eq_zero_iff_eq_neg]
 rw[<-g];constructor
 .intro b;by_cases d:‖a‖<=1/8;.rwa[nt d]at b
  .have d:=jn.1 d;have c:=aE iI b;simp only[lv,is,uG,k8,H8,ya]at c;have h:0<=mq a:=jw _;have k:mq a<=1:=je _;have e:(1/8:Z)^4<‖a‖^4:=yl d (by norm_num) (by norm_num);have l:0<‖a‖^4-(1/256)^2:=by norm_num at e⊢;linarith
   exfalso;rcases h.eq_or_lt with f|f;.rw[<-f]at c;linarith
   .nlinarith[fZ (yj.2 k) l.le]
 intro b;have m:‖a‖<=1/8:=by have c:=aE iI b;rw[ya,H8]at c;by_contra n;have e:(1/8:Z)^4<‖a‖^4:=yl (jn.1 n) (by norm_num) (by norm_num);norm_num at c e;linarith
 rw[nt m,b]
def sT:S->S:=gs lv
lemma uz:aG Z ∞ sT:=po (λ_ h=>lw<|lK (by norm_num) h) Ae
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff ComplexConjugate
abbrev T2:=a5×a5
def qT(z:S):T2:=((z.re:a5),(z.im:a5))
lemma dE:zy qT:=by have h:zy ((↑):Z->a5):=QuotientAddGroup.isOpenQuotientMap_mk;exact(h.prodMap h).comp S.equivRealProdCLM.toHomeomorph.isOpenQuotientMap
lemma rl{x y:Z}:(x:a5)=(y:a5)↔∃m:P,y=x+m:=by
 rw[QuotientAddGroup.eq];constructor;.rintro h;obtain⟨m,e⟩:=nM.1 h;exact⟨m,by simp only[JR,jK]at e;linarith⟩
 rintro⟨m,rfl⟩;exact nM.2 ⟨m,by simp⟩
lemma fD{z d:S}:qT z=qT d↔∃m n:P,d=z+m+n*t:=by
 rw[qT,qT,Prod.mk.injEq,rl,rl];constructor;.rintro⟨⟨m,e⟩,n,f⟩;exact⟨m,n,e9 (by simpa using e)<|by simpa using f⟩
 rintro⟨m,n,rfl⟩;exact⟨⟨m,by simp⟩,n,by simp⟩
def dV{F:Type*}(f:S->F)(c:T2):F:=f<|fw dE.surjective c
lemma cQ{F:Type*}{f:S->F}(e:∀z(m n:P),f (z+m+n*t)=f z)(z:S):dV f (qT z)=f z:=by obtain⟨m,n,h⟩:=fD.1 (jQ dE.surjective<|qT z);rw[dV,<-e _ m n,<-h]
lemma kY{F:Type*}[aj F]{f:S->F}(d:∀z(m n:P),f (z+m+n*t)=f z)(g:ai f):ai<|dV f:=by rw[dE.isQuotientMap.continuous_iff];exact g.congr λz=>(cQ d z).symm
lemma gb(z:S)(m n:P):sT (z+m+n*t)=sT z:=jb lv z m n
def Sp:Type:={v:T2×S//v.2^2=dV sT v.1}
instance:aj Sp:=inferInstanceAs(aj {v:T2×S//v.2^2=dV sT v.1})
instance:dH Sp:=inferInstanceAs(dH {v:T2×S//v.2^2=dV sT v.1})
instance:iM Sp:=inferInstanceAs(iM {v:T2×S//v.2^2=dV sT v.1})
lemma f7:ai<|dV sT:=kY gb uz.continuous
instance:bc Sp:=by
 obtain⟨b,c⟩:=gV.exists_bound_of_continuousOn (f:=dV sT) f7.continuousOn;have d:zx {v:T2×S|v.2^2=dV sT v.1}:=v7 (cV.pow 2)<|f7.comp fe;refine isCompact_iff_compactSpace.1<|kf.of_isClosed_subset ((gV (X:=T2)).prod<|et (0:S)<|b+1) d λv e=>⟨c7 _,?_⟩;have g:‖v.2‖^2<=b:=by rw[<-wa,show v.2^2=dV sT v.1 from e];exact c _<|c7 _
 rw[nw];nlinarith[b5 v.2,de (‖v.2‖-1)]
def hS(v:Sp):T2:=v.1.1
def ic(v:Sp):Sp:=⟨(v.1.1,-v.1.2),by simpa using v.2⟩
lemma gN:ai hS:=fe.comp bJ
lemma y0{a b:Sp}(c:hS a=hS b):b=a\/b=ic a:=by
 have e:b.1.2^2=a.1.2^2:=by rw[a.2,b.2];exact aE (dV sT) c.symm
 rcases ij.1 e with d|d;.exact gy<|e_<|eP c.symm d
 exact gx<|e_<|eP c.symm d
lemma rH:ed hS:=λa=>by obtain⟨b,c⟩:=j6 (dV sT a) Fk;exact⟨⟨(a,b),c⟩,d'⟩
def n6(z:S):Z:=1-fb ((64*‖z‖^2-4)/5)
lemma EI{z:S}(h:‖z‖<=1/4):n6 z=1:=by rw[n6,dW<|by nlinarith[b5 z],fJ]
lemma DA{z:S}(h:3/8<=‖z‖):n6 z=0:=by rw[n6,dp<|by nlinarith[b5 z],fL]
lemma yQ:aG Z ∞ n6:=az.sub<|dt.comp<|((az.mul<|jf Z).sub az).div_const _
def dR(b:Z)(z:S):S:=(bK ((eK*b*n6 z:Z)*t)-1)*z
lemma zX(a:Z):aG Z ∞<|dR a:=by have h:aG Z ∞ λz:S=>((eK*a*n6 z:Z):S)*t:=(dv.contDiff.comp<|az.mul yQ).mul az;exact((S.contDiff_exp.comp h).sub az).mul dy
lemma mn(b:Z){z:S}(h:3/8<=‖z‖):dR b z=0:=by rw[dR,DA h];simp
lemma l4{b:Z}(d:b=1\/b=-1){z:S}(h:‖z‖<=1/4):z+dR b z=-z:=by
 rw[dR,EI h];rcases d with r|r;.rw[r,jK,jK,Fl];ring
 have:(((eK*-1*1:Z):S)*t)=-(eK*t):=by push_cast;ring
 rw[r,this,S.exp_neg,Fl];norm_num;ring
lemma ng(b:Z)(z:S):‖z+dR b z‖=‖z‖:=by
 have:z+dR b z=bK ((eK*b*n6 z:Z)*t)*z:=by rw[dR];ring
 rw[this,v4,o5,fW]
lemma FN(b:Z)(z:S):z+dR b z+dR (-b) (z+dR b z)=z:=by
 have d:n6 (z+dR b z)=n6 z:=by rw[n6,n6,ng]
 have e:z+dR b z=bK ((eK*b*n6 z:Z)*t)*z:=by rw[dR];ring
 have f:∀u,u+dR (-b) u=bK ((eK*-b*n6 u:Z)*t)*u:=λu=>by rw[dR];ring
 rw[f,d,e,<-l5,<-pI];have:((eK*-b*n6 z:Z):S)*t+((eK*b*n6 z:Z):S)*t=0:=by push_cast;ring
 rw[this,Hv,fW]
def Rp(b:Z)(z:S):S:=z+gs (dR b) z
lemma lr(a:Z):aG Z ∞<|Rp a:=dy.add<|po (λ_ h=>mn a h)<|zX a
lemma vs(a:Z)(z:S)(m n:P):Rp a (z+m+n*t)=Rp a z+m+n*t:=by rw[Rp,jb,Rp];ring
lemma qO(z:S):z=bs z+(du z.re:P)+(du z.im:P)*t:=by rw[bs];ring
lemma fd(z:S):|(bs z).re|<=1/2/\|(bs z).im|<=1/2:=by
 constructor;.simpa[bs]using jP z.re
 simpa[bs]using jP z.im
lemma jk{d:Type*}{b:S->d}{c:d}(e:∀a,3/8<=‖a‖->b a=c){a:S}(f:|a.re|<=1/2)(g:|a.im|<=1/2):gs b a=b a:=by have:=CE (m:=0) (n:=0) e (z:=a) (by simpa using f.trans_lt (by norm_num)) (by simpa using g.trans_lt (by norm_num));simpa using this
lemma nU(b:Z)(z:S):Rp b z=bs z+dR b (bs z)+(du z.re:P)+(du z.im:P)*t:=by conv_lhs=>rw[qO z,vs,Rp,jk (λ_ h=>mn b h) (fd z).1 (fd z).2]
lemma oc(b:Z){z:S}(d:|z.re|<=1/2)(e:|z.im|<=1/2):|(z+dR b z).re|<=1/2/\|(z+dR b z).im|<=1/2:=by
 by_cases h:3/8<=‖z‖;.rw[mn b h,cO];exact⟨d,e⟩
 have c:‖z+dR b z‖<=1/2:=by rw[ng];linarith
 exact⟨(bQ _).trans c,(bn _).trans c⟩
lemma BZ(b:Z)(z:S):Rp (-b) (Rp b z)=z:=by obtain⟨c,d⟩:=oc b (fd z).1 (fd z).2;rw[nU b z,vs,Rp,jk (λ_ h=>mn (-b) h) c d,FN];exact(qO z).symm
lemma Eb{b:Z}(f:b=1\/b=-1)(a:S):sT (Rp b a)=sT a:=by
 have g:∀d:S,3/8<=‖d‖->lv d=1:=λd c=>lw<|lK (by norm_num) c;obtain⟨h,k⟩:=oc b (fd a).1 (fd a).2;have l:lv (bs a+dR b (bs a))=lv (bs a):=by
  by_cases c:‖bs a‖<=1/4;.rw[l4 f c,F4]
  have e:=(jn.1 c).le;rw[lw e,lw<|by rw[ng];exact e]
 rw[nU,sT,jb,jk g h k,l];rfl
lemma Dp{f:Z}(m:f=1\/f=-1){a:S}(n:sT a=0):¬∃c d:P,Rp f a=a+c+d*t:=by
 rintro⟨c,d,k⟩;have b:lv (bs a)=0:=n;have p:‖bs a‖<=1/4:=by by_contra q;rw[lw (jn.1 q).le]at b;exact wh b
 have r:bs a≠0:=λs=>by rw[s,jI]at b;rcases b with b|b<;>norm_num at b
 rw[nU,l4 m p]at k;have e:-(2:S)*bs a=c+d*t:=by have:=qO a;linear_combination k+this
 have l:‖-(2:S)*bs a‖<=1/2:=by rw[v4];norm_num;linarith
 have g:=(bQ<|-(2:S)*bs a).trans l;have h:=(bn<|-(2:S)*bs a).trans l;rw[e]at g h;simp only[is,jd,xg,xh,ln,nO,t_,ua,fI,jK,iS,cO,fJ,od]at g h;have u:c=0:=by have:|(c:Z)|<1:=g.trans_lt (by norm_num);exact nQ.1 (by exact_mod_cast this)
 have v:d=0:=by have:|(d:Z)|<1:=h.trans_lt (by norm_num);exact nQ.1 (by exact_mod_cast this)
 rw[u,v]at e;simp at e;exact r e
def RT(a:Z):T2->T2:=dV λz=>qT<|Rp a z
lemma BY(a:Z)(z:S)(m n:P):qT (Rp a<|z+m+n*t)=qT (Rp a z):=(fD.2 ⟨m,n,vs a z m n⟩).symm
lemma iP(a:Z)(z:S):RT a (qT z)=qT (Rp a z):=cQ (BY a) z
lemma xn(a:Z):ai<|RT a:=kY (BY a)<|dE.continuous.comp (lr a).continuous
lemma FE(b:Z)(a:T2):RT (-b) (RT b a)=a:=by obtain⟨z,rfl⟩:=dE.surjective a;rw[iP,iP,BZ]
lemma G1{a:Z}(c:a=1\/a=-1)(b:T2):dV sT (RT a b)=dV sT b:=by obtain⟨z,rfl⟩:=dE.surjective b;rw[iP,cQ gb,cQ gb,Eb c]
lemma x0{a:T2}(h:dV sT a≠1):RT 1 a=RT (-1) a:=by
 obtain⟨z,rfl⟩:=dE.surjective a;rw[cQ gb]at h;have c:‖bs z‖<=1/4:=by by_contra e;exact h<|lw (jn.1 e).le
 rw[iP,iP,nU,nU,l4 (gy d') c,l4 (gx d') c]
open Classical in def sg(a:S):Z:=if 0<=a.re then 1 else-1
lemma kO(a:S):sg a=1\/sg a=-1:=by unfold sg;split_ifs<;>simp
lemma rw{a s:S}(h:a^2=s)(e:s=1):a.re≠0:=by rw[e]at h;rcases ij.1 (h.trans (one_pow 2).symm)with r|r<;>rw[r]<;>simp
def gS(v:Sp):Sp:=⟨(RT (sg v.1.2) v.1.1,-v.1.2),by change(-v.1.2)^2=dV sT (RT (sg v.1.2) v.1.1);rw[G1<|kO _,Kj];exact v.2⟩
lemma vr{v:Sp}{b:Z}(f:b=1\/b=-1)(h:v.1.2.re=0\/b=sg v.1.2):RT (sg v.1.2) v.1.1=RT b v.1.1:=by
 rcases h with h|h;.have c:dV sT v.1.1≠1:=λc=>rw v.2 c h;rcases kO v.1.2 with r|r<;>rcases f with e|e<;>rw[r,e];exacts[x0 c,(x0 c).symm]
 rw[h]
lemma x7(a:Sp):gS (gS a)=a:=by
 refine e_<|eP ?_<|jr _;change RT (sg (gS a).1.2) (gS a).1.1=a.1.1;have h:RT (sg (gS a).1.2) (gS a).1.1=RT (-sg a.1.2) (gS a).1.1:=by
  refine vr (v:=gS a) (by rcases kO a.1.2 with r|r<;>rw[r]<;>simp) ?_;by_cases d:a.1.2.re=0;.exact gy (by change(-a.1.2).re=0;simp[d])
  refine gx ?_;change-sg a.1.2=sg (-a.1.2);rcases lt_or_gt_of_ne d with b|b;.rw[sg,sg,ym<|jn.2 b,yn<|by rw[qr];linarith,jr]
  rw[sg,sg,yn b.le,ym<|by rw[qr];linarith]
 rw[h];exact FE _ _
lemma GW(a:Sp):gS a≠a:=λb=>by
 have f:-a.1.2=a.1.2:=aE (λa:Sp=>a.1.2) b;have c:RT (sg a.1.2) a.1.1=a.1.1:=aE (λa:Sp=>a.1.1) b;have g:a.1.2=0:=J6.1 f.symm;have d:dV sT a.1.1=0:=by rw[<-a.2,g];simp
 obtain⟨m,e⟩:=dE.surjective a.1.1;rw[<-e,cQ gb]at d;rw[<-e,iP]at c;obtain⟨h,k,l⟩:=fD.1 c.symm;exact Dp (kO a.1.2) d ⟨h,k,l⟩
lemma lE:ai gS:=by
 refine lh.2 λb=>?_;have e:ai λb:Sp=>b.1.2:=cV.comp bJ;have h:ai λb:Sp=>b.1.1:=fe.comp bJ;have l:∃f:Z,∀ᶠa in 𝓝 b,RT (sg a.1.2) a.1.1=RT f a.1.1:=by
  rcases Jx b.1.2.re 0 with d|d|d;.refine⟨-1,?_⟩;filter_upwards[(dI.comp e).continuousAt.eventually_lt db d]with a c;exact vr (gx d')<|gx (ym<|show¬0<=a.1.2.re from jn.2 c).symm
  .refine⟨1,?_⟩;have g:dV sT b.1.1≠1:=λg=>rw b.2 g d;filter_upwards[(f7.comp h).continuousAt.eventually_ne g]with a c;rcases kO a.1.2 with k|k<;>rw[k];exact(x0 c).symm
  refine⟨1,?_⟩;filter_upwards[db.eventually_lt (dI.comp e).continuousAt d]with a c;exact vr (gy d')<|gx (yn<|show 0<=a.1.2.re from uc c).symm
 obtain⟨f,m⟩:=l;refine jg.continuousAt_iff.2 ?_;exact(((xn f).comp h).continuousAt.congr<|m.mono λa c=>c.symm).prodMk e.neg.continuousAt
def i:Type:=Sp×Sp
instance:aj i:=inferInstanceAs(aj<|Sp×Sp)
instance:dH i:=inferInstanceAs(dH<|Sp×Sp)
instance:bc i:=inferInstanceAs(bc<|Sp×Sp)
instance:iM i:=inferInstanceAs(iM<|Sp×Sp)
def gY(y:i):i:=(gS y.1,y.2)
lemma x8(y:i):gY (gY y)=y:=eP (x7 _) d'
lemma D1(y:i):gY y≠y:=λh=>GW y.1<|aE lU h
lemma oq:ai gY:=(lE.comp fe).prodMk cV
instance:MulAction Pˣ i where
 smul u y:=if u=1 then y else gY y
 one_smul y:=yn d'
 mul_smul u v y:=by
  change(if u*v=1 then y else gY y)=if u=1 then(if v=1 then y else gY y)else gY (if v=1 then y else gY y);rcases H9 u with r|r<;>rcases H9 v with e|e<;>subst r<;>subst e;.simp
  .simp
  .simp
  have:(-1:Pˣ)≠1:=by decide
  simp[this,x8]
lemma px(u:Pˣ)(y:i):u•y=if u=1 then y else gY y:=d'
instance:ContinuousConstSMul Pˣ i where
 continuous_const_smul u:=by
  by_cases h:u=1;.simp only[px,h,if_true];exact cZ
  simp only[px,h,if_false];exact oq
instance:IsCancelSMul Pˣ i where
 right_cancel' d e a f:=by
  have g:∀b:Pˣ,b•a=a->b=1:=λb c=>by by_contra h;rw[px,ym h]at c;exact D1 a c
  have k:(e⁻¹*d)•a=a:=by rw[mul_smul,f,inv_smul_smul]
  exact(inv_mul_eq_one.1<|g _ k).symm
def Mq:Type:=Gv<|mc Pˣ i
instance:aj Mq:=inferInstanceAs(aj<|Gv<|mc Pˣ i)
instance:bc Mq:=inferInstanceAs(bc<|Gv<|mc Pˣ i)
instance:dH Mq:=inferInstanceAs(dH<|Gv<|mc Pˣ i)
instance:iM Mq:=ContinuousConstSMul.secondCountableTopology (Γ:=Pˣ) (T:=i)
def pM(y:i):Mq:=Gv.mk (mc Pˣ i) y
lemma a9:ed pM:=Gv.mk_surjective
lemma bR:IsCoveringMap pM:=(isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G:=Pˣ) (E:=i)).isCoveringMap
lemma iG{y c:i}:pM y=pM c↔c=y\/c=gY y:=by
 change Gv.mk _ _=Gv.mk _ _↔_;rw[Gv.eq,MulAction.orbitRel_apply];constructor
 .rintro⟨u,b⟩;change u•c=y at b;rw[px]at b;split_ifs at b;.exact gy b
  .exact gx (by rw[<-b,x8])
 rintro(rfl|rfl);.exact⟨1,gp _ _⟩
 refine⟨-1,?_⟩;change(-1:Pˣ)•gY y=y;rw[px,ym<|by decide,x8]
lemma CB(x:Mq):ib.Finite {y|pM y=x}:=by obtain⟨y,rfl⟩:=a9 x;refine(ib.toFinite {y,gY y}).subset λd h=>?_;exact iG.1<|Eq.symm h
lemma g6:ai ic:=((fe.comp bJ).prodMk (cV.comp bJ).neg).subtype_mk _
lemma mT(a:Sp)(g:a.1.2≠0):∃d:T2->Sp,(∀b,hS (d b)=b)/\bk d (hS a)/\d (hS a)=a:=by
 have e:a.1.2^2≠0:=v8 2 g;have f:dV sT (hS a)=a.1.2^2:=a.2.symm;let c:T2->S:=λb=>a.1.2*(dV sT b/a.1.2^2)^(((2:O):S)⁻¹);have h:∀b,c b^2=dV sT b:=λb=>by change(a.1.2*_)^2=_;rw[l8,jM _ dA,li _ e]
 have k:c (hS a)=a.1.2:=by change a.1.2*_=_;rw[f,kS e,Hw,jK]
 have l:bk c<|hS a:=by refine db.mul<|v1 (f7.continuousAt.div_const _) db ?_;rw[f,kS e];exact lX
 refine⟨λb=>⟨(b,c b),h b⟩,λb=>d',?_,e_<|eP d' k⟩;exact jg.continuousAt_iff.2<|IS.prodMk l
lemma lD:∃v:Sp,v.1.2=0:=by
 have b:((1/16:Z):S).re=1/16:=k8 _;have d:((1/16:Z):S).im=0:=nP _;have e:sT ((1/16:Z):S)=0:=by rw[sT,jk (c:=1) (λu h=>lw<|lK (by norm_num) h) (by rw[b];norm_num[sy])<|by rw[d];norm_num,jI];left;norm_num
 exact⟨⟨(qT ((1/16:Z):S),0),by simp only[cQ gb,e];norm_num⟩,d'⟩
instance:d9 T2:=dE.surjective.connectedSpace dE.continuous
lemma nH{v:Sp}(h:v.1.2=0):ic v=v:=e_ (eP d'<|by change-v.1.2=v.1.2;simp[h])
instance:jL Sp:=by
 refine preconnectedSpace_iff_clopen.2 λa k=>?_;have l:∀{s:ib Sp},zx s->zx (hS '' s):=λD=>(D.isCompact.image gN).isClosed;have m:=k.compl;have E:hS '' a∪hS '' aᶜ=jB:=by rw[<-image_union,union_compl_self,image_univ,rH.range_eq]
 have F:IsClopen<|hS '' a∩hS '' aᶜ:=by refine⟨(l k.isClosed).inter<|l m.isClosed,G8.2 ?_⟩;rintro _⟨⟨b,e,rfl⟩,u,f,g⟩;have v:u=ic b:=(y0 g.symm).resolve_left λd=>f<|d▸e;have G:b.1.2≠0:=λd=>f (by rw[v,nH d];exact e);obtain⟨x,y,z,A⟩:=mT b G;have I:∀ᶠc in 𝓝 (hS b),x c∈a:=z.eventually_mem (by rw[A];exact k.isOpen.mem_nhds e);have J:∀ᶠc in 𝓝 (hS b),ic (x c)∈aᶜ:=(g6.continuousAt.comp z).eventually_mem (by rw[bj,A,<-v];exact m.isOpen.mem_nhds f);filter_upwards[I,J]with c h n;exact⟨⟨_,h,y c⟩,_,n,y c⟩
 have K:hS '' a∩hS '' aᶜ=∅:=by
  refine(JV.1 F).resolve_right λd=>?_;obtain⟨p,L⟩:=lD;have:hS p∈hS '' a∩hS '' aᶜ:=by rw[d];exact c7 _
  obtain⟨⟨b,e,g⟩,u,f,M⟩:=this;have B:∀{b:Sp},hS b=hS p->b=p:=λ{b}g=>by
   rcases y0 g.symm with q|q;.exact q
   rw[q,nH L]
  exact f (by rw[B M,<-B g];exact e)
 have r:hS '' a=(hS '' aᶜ)ᶜ:=by
  ext c;refine⟨λh n=>?_,λh=>?_⟩;.have:c∈hS '' a∩hS '' aᶜ:=⟨h,n⟩;rw[K]at this;exact this
  have:c∈hS '' a∪hS '' aᶜ:=by rw[E];exact c7 c
  exact this.resolve_right h
 have N:IsClopen<|hS '' a:=⟨l k.isClosed,by rw[r];exact(l m.isClosed).isOpen_compl⟩;rcases JV.1 N with d|d;.exact gy<|image_eq_empty.1 d
 rw[d]at r;exact gx<|compl_empty_iff.1<|image_eq_empty.1<|compl_univ_iff.1 r.symm
instance:d9 Sp:={toNonempty:=⟨lD.choose⟩}
instance:d9 i:=inferInstanceAs(d9<|Sp×Sp)
instance:d9 Mq:=a9.connectedSpace bR.continuous
lemma pq(c:S):C6 qT<|aV c<|1/2:=by
 intro a l b m n;obtain⟨f,g,h⟩:=fD.1 n;have k:‖b-a‖<1:=by have u:=gX.1 l;have v:=gX.1 m;have p:=Gt (b-c)<|a-c;rw[sub_sub_sub_cancel_right]at p;linarith
 have q:b-a=f+g*t:=by rw[h];ring
 have d:=(bQ<|b-a).trans_lt k;have e:=(bn<|b-a).trans_lt k;rw[q]at d e;simp only[is,jd,xg,xh,ln,nO,t_,ua,fI,jK,iS,cO,fJ,od]at d e;have r:f=0:=nQ.1 (by exact_mod_cast d);have s:g=0:=nQ.1 (by exact_mod_cast e);rw[h,r,s];simp
lemma ni(a:S):∃e:ac S T2,e.source=aV a (1/2)/\∀z,e z=qT z:=⟨Hx ((pq a).toPartialEquiv qT _) dE.continuous.continuousOn dE.isOpenMap bL,d',λ_=>d'⟩
lemma nj(a:Sp)(f:a.1.2≠0):∃g:ac Sp T2,a∈g.source/\∀c,g c=hS c:=by
 have l:a.1.2^2≠0:=v8 2 f;have m:dV sT (hS a)=a.1.2^2:=a.2.symm;let d:T2->S:=λb=>(dV sT b/a.1.2^2)^(((2:O):S)⁻¹);have n:∀b,(a.1.2*d b)^2=dV sT b:=λb=>by change(a.1.2*_)^2=_;rw[l8,jM _ dA,li _ l]
 have s:d (hS a)=1:=by change(_:S)^_=_;rw[m,kS l,Hw]
 have p:ai λb=>dV sT b/a.1.2^2:=f7.div_const _;have u:bF {b|dV sT b/a.1.2^2∈fC}:=rS.preimage p;have q:eN d {b|dV sT b/a.1.2^2∈fC}:=λb h=>(v1 p.continuousAt db h).continuousWithinAt;have r:bF<|{b|dV sT b/a.1.2^2∈fC}∩d⁻¹' {e|0<e.re}:=q.isOpen_inter_preimage u<|go ak dI;have v:ai λc:Sp=>c.1.2/a.1.2:=(cV.comp bJ).div_const _;let g:ac Sp T2:={
  toFun:=hS
  invFun:=λb=>⟨(b,a.1.2*d b),n b⟩
  source:=hS⁻¹' ({b|dV sT b/a.1.2^2∈fC}∩d⁻¹' {e|0<e.re})∩(λc:Sp=>c.1.2/a.1.2)⁻¹' {e|0<e.re}
  target:={b|dV sT b/a.1.2^2∈fC}∩d⁻¹' {e|0<e.re}
  map_source':=λc k=>k.1
  map_target':=λb h=>⟨h,by change 0<(a.1.2*d b/a.1.2).re;rw[mul_div_cancel_left₀ _ f];exact h.2⟩
  left_inv':=λc k=>by
   refine e_<|eP d' ?_;change a.1.2*d (hS c)=c.1.2;have x:(a.1.2*d (hS c))^2=c.1.2^2:=(n _).trans c.2.symm;refine(ij.1 x).resolve_right λy=>?_;have z:c.1.2/a.1.2=-d (hS c):=by rw[Hy f,<-neg_eq_iff_eq_neg.2 y.symm.symm];ring
   have A:0<(c.1.2/a.1.2).re:=k.2;have B:0<(d<|hS c).re:=k.1.2;rw[z,qr]at A;linarith
  right_inv':=λb _=>d'
  open_source:=(r.preimage gN).inter ((go ak dI).preimage v)
  open_target:=r
  continuousOn_toFun:=gN.continuousOn
  continuousOn_invFun:=jg.continuousOn_iff.2<|continuousOn_id.prodMk<|mP.mul<|q.mono bt};refine⟨g,⟨⟨?_,?_⟩,?_⟩,λc=>d'⟩;.change dV sT (hS a)/a.1.2^2∈fC;rw[m,kS l];exact lX
 .change 0<(d<|hS a).re;rw[s];exact pF
 change 0<(a.1.2/a.1.2).re;rw[kS f];exact pF
lemma CK{b:S}(k:b^2=(1/256:Z)\/b^2=-(1/256:Z)):∃(d:S→+*S)(e:S->S),(∀f,d (d f)=f)/\ai d/\ai e/\e b≠0/\∀a,‖a‖<=1/8->lv a=d (a-b)*e a:=by
 have g:ai<|BC S:=S.continuous_conj;have l:b≠0:=by rintro rfl;rcases k with c|c<;>norm_num at c
 rcases k with c|c
 .refine⟨JW S,λa=>(a+b)*conj (a^2+(1/256:Z)),λf=>d',cZ,(cZ.add ak).mul<|g.comp<|(cZ.pow 2).add ak,?_,λa h=>?_⟩;.refine gj (by rw[<-uA];exact gj dA l)<|(BD _).2 ?_;rw[c];norm_num
  .rw[nt h,sb,oF];linear_combination(conj<|a^2+(1/256:Z))*c
 refine⟨BC S,λa=>(a^2-(1/256:Z))*conj (a+b),S.conj_conj,g,((cZ.pow 2).sub ak).mul<|g.comp<|cZ.add ak,?_,λa h=>?_⟩;.refine gj ?_ ((BD _).2<|by rw[<-uA];exact gj dA l);rw[c];norm_num
 have m:a^2+(1/256:Z)=(a-b)*(a+b):=by linear_combination c
 rw[nt h,sb,m,map_mul];ring
lemma qG(n:Sp)(A:n.1.2=0):∃(b:S)(k:ac Sp S),n∈k.source/\k n=0/\∀d∈k.source,hS d=qT (b+k d^2)/\‖b+k d^2‖<1/4:=by
 obtain⟨K,L⟩:=dE.surjective (hS n);set b:=bs K with bf;have ar:qT b=hS n:=by rw[<-L];exact fD.2 ⟨_,_,qO K⟩
 have as:lv b=0:=by
  have:dV sT (hS n)=0:=by rw[show dV sT (hS n)=n.1.2^2 from n.2.symm,A];simp
  rw[<-L,cQ gb]at this;exact this
 have M:=(jI b).1 as;have N:‖b‖=1/16:=by
  have:‖b‖^2=(1/16)^2:=by rw[<-wa];rcases M with Q|Q<;>rw[Q]<;>norm_num
  exact(J7 (b5 _)<|by norm_num).1 this
 obtain⟨s,m,G,R,ax,T,ay⟩:=CK M;have U:ai λa=>m a/m b:=ax.div_const _;obtain⟨aM,aQ,aS⟩:=gU.1 ((rS.preimage U).mem_nhds (x:=b)<|by rw[a_,kS T];exact lX);set g:=min aM (1/16)with bh;have aY:0<g:=Ka aQ (by norm_num);have V:∀a∈aV b g,m a/m b∈fC:=λa f=>aS<|iJ (Bu _ _) f;have W:∀a∈aV b g,sT a=s (a-b)*m a:=λa f=>by
  have h:‖a‖<=1/8:=by have y:=(gX.1 f).trans_le<|qn _ _;have u:=Gr (a-b) b;rw[Dj,N]at u;linarith
  rw[<-ay a h];exact jk (c:=1) (λd A=>lw<|lK (by norm_num) A) ((bQ a).trans<|h.trans<|by norm_num) ((bn a).trans<|h.trans<|by norm_num)
 obtain⟨X,a0⟩:=j6 (m b) Fk;let v:S->S:=λa=>X*(m a/m b)^(((2:O):S)⁻¹);have E:∀a,v a^2=m a:=λa=>by change(X*_)^2=_;rw[l8,jM _ dA,a0,li _ T]
 have Y:eN v<|aV b g:=λa f=>(db.mul<|v1 U.continuousAt db<|V a f).continuousWithinAt;have F:∀a∈aV b g,v a≠0:=λa f B=>by have h:=E a;rw[B,Dd dA]at h;exact C1 (V a f) (by rw[<-h,zero_div])
 obtain⟨p,a1,aa⟩:=ni b;have ad:aV b g⊆p.source:=by rw[a1];exact iJ ((qn _ _).trans<|by norm_num)
 have I:∀a∈aV b g,p.symm (qT a)=a:=λa f=>by rw[<-aa];exact p.left_inv<|ad f
 classical
  let q:S->S:=λe=>if‖e^2‖<g then s e*v (b+e^2)else sT (b+e^2)^(((2:O):S)⁻¹);have D:∀{e:S},‖e^2‖<g->b+e^2∈aV b g:=λA=>by rw[gX,eg];exact A
  have a2:∀e,q e^2=dV sT (qT<|b+e^2):=λe=>by
   rw[cQ gb];by_cases h:‖e^2‖<g;.simp only[q,yn h];rw[l8,E,W _<|D h,eg,JX]
   simp only[q,ym h];exact jM _ dA
  let l:Sp->S:=λd=>s<|d.1.2/v (p.symm<|hS d);have J:∀d∈hS⁻¹' (qT '' aV b g),∃a∈aV b g,qT a=hS d/\l d=s (d.1.2/v a)/\l d^2=a-b:=by
   rintro d⟨a,f,k⟩;have h:l d=s (d.1.2/v a):=by simp only[l];rw[<-k,I a f]
   refine⟨a,f,k,h,?_⟩;have y:d.1.2^2=s (a-b)*m a:=by rw[<-W a f,<-cQ gb a,k];exact d.2
   have u:m a≠0:=by rw[<-E];exact v8 2<|F a f
   rw[h,<-JX,JJ,E,y,E5 _ u,G]
  have a3:bF {e:S|‖e^2‖<g}:=go (cZ.pow 2).norm ak;let k:ac Sp S:={
   toFun:=l
   invFun:=λe=>⟨(qT<|b+e^2,q e),a2 e⟩
   source:=hS⁻¹' (qT '' aV b g)
   target:={e|‖e^2‖<g}
   map_source':=λd z=>by obtain⟨a,f,-,-,h⟩:=J d z;change‖l d^2‖<g;rw[h];exact gX.1 f
   map_target':=λe r=>⟨b+e^2,D r,d'⟩
   left_inv':=λd z=>by
    obtain⟨a,f,B,h,y⟩:=J d z;have u:b+l d^2=a:=by rw[y];ring
    have ae:‖l d^2‖<g:=by rw[y];exact gX.1 f
    refine e_<|eP ?_ ?_;.change qT (b+l d^2)=hS d;rw[u,B]
    change q (l d)=d.1.2;simp only[q,yn ae];rw[u,h,G,H5 _<|F a f]
   right_inv':=λe r=>by change s (q e/v (p.symm<|qT<|b+e^2))=e;rw[I _<|D r];simp only[q,yn (show‖e^2‖<g from r)];rw[E5 _<|F _<|D r,G]
   open_source:=(dE.isOpenMap _ bL).preimage gN
   open_target:=a3
   continuousOn_toFun:=by
    have a4:Gk hS (hS⁻¹' (qT '' aV b g)) p.target:=by rintro d⟨a,f,k⟩;rw[<-k,<-aa];exact p.map_source<|ad f
    have ap:Gk (λd=>p.symm<|hS d) (hS⁻¹' (qT '' aV b g))<|aV b g:=by rintro d⟨a,f,k⟩;change p.symm (hS d)∈_;rw[<-k,I a f];exact f
    exact R.comp_continuousOn<|(cV.comp bJ).continuousOn.div (Y.comp (p.continuousOn_symm.comp gN.continuousOn a4) ap) λd z=>F _<|ap z
   continuousOn_invFun:=by have aq:ai λe:S=>b+e^2:=ak.add<|cZ.pow 2;have a':eN q {e|‖e^2‖<g}:=(R.continuousOn.mul<|Y.comp aq.continuousOn λe r=>D r).congr λe r=>yn r;exact jg.continuousOn_iff.2<|(dE.continuous.comp aq).continuousOn.prodMk a'};refine⟨b,k,⟨b,b0 aY,ar⟩,?_,λd z=>?_⟩;.change s (n.1.2/_)=0;rw[A,zero_div,tX]
  obtain⟨a,f,B,h,y⟩:=J d z;change hS d=qT (b+l d^2)/\‖b+l d^2‖<1/4;have u:b+l d^2=a:=by rw[y];ring
  rw[u];refine⟨B.symm,?_⟩;have ae:=(gX.1 f).trans_le<|qn _ _;have bb:=Gr (a-b) b;rw[Dj,N]at bb;linarith
open scoped Manifold
def lq(a:S->S):Prop:=a=id\/∃p,a=λc=>p+c^2
lemma lq.am{a:S->S}(h:lq a):d8 S a:=by
 rcases h with rfl|⟨p,rfl⟩;.exact lj
 exact(Gw p).add<|lj.pow 2
def eR:ib<|ac Sp S:={e|∃a,lq a/\∀u∈e.source,hS u=qT (a<|e u)/\(a=id\/‖a (e u)‖<1/4)}
lemma cD(c:Sp):∃a∈eR,c∈a.source:=by
 by_cases h:c.1.2=0;.obtain⟨m,a,g,-,e⟩:=qG c h;exact⟨a,⟨_,gx ⟨m,d'⟩,λd f=>⟨(e d f).1,gx (e d f).2⟩⟩,g⟩
 obtain⟨a,g,e⟩:=nj c h;obtain⟨k,n⟩:=dE.surjective (hS c);obtain⟨b,p,l⟩:=ni k;have q:k∈b.source:=by rw[p];exact b0 (by norm_num)
 refine⟨a.trans b.symm,⟨id,gy d',λd f=>⟨?_,gy d'⟩⟩,?_⟩;.rw[aU]at f;have r:a d∈b.target:=f.2;change hS d=qT (b.symm<|a d);rw[<-l,b.right_inv r,e]
 rw[aU];refine⟨g,?_⟩;change a c∈b.target;rw[e,<-n,<-l];exact b.map_source q
lemma qa{a Q:S->S}{b:S}(g:bk a b)(h:aT S Q b)(d:∀ᶠc in 𝓝 b,a c^2=Q c)(k:a b≠0):aT S a b:=by
 have l:=BN.1 h.hasDerivAt;have e:a b+a b≠0:=by rw[<-uA];exact gj dA k
 have f:bk (λc=>a c+a b) b:=g.add db;have m:bk (λc=>(a c+a b)⁻¹) b:=f.inv₀ e;have n:=l.mul<|m.tendsto.mono_left q8;refine(BN.2<|n.congr' ?_).differentiableAt;have p:∀ᶠc in 𝓝 b,a c+a b≠0:=f.eventually_ne e;filter_upwards[d.filter_mono q8,p.filter_mono q8]with c q r;rw[IT,IT,<-q,<-d.self_of_nhds,mO];congr 1;rw[show a c^2-a b^2=(a c-a b)*(a c+a b)by ring,l5,oj r,jK]
lemma iL{a c:ac Sp S}(J:a∈eR)(K:c∈eR):t7 S (c∘a.symm) (a.symm.trans c).source:=by
 obtain⟨h,A,L⟩:=J;obtain⟨m,B,M⟩:=K;set k:=(a.symm.trans c).source with N;have p:bF k:=(a.symm.trans c).open_source;have y:eN (c∘a.symm) k:=(a.symm.trans c).continuousOn;have R:C6 (c∘a.symm) k:=(a.symm.trans c).injOn;have T:∀b∈k,qT (m<|(c∘a.symm) b)=qT (h b):=λb e=>by rw[N,aU]at e;have n:a.symm b∈c.source:=e.2;have r:b∈a.target:=e.1;rw[bj,<-(M _ n).1,(L _<|a.map_target r).1,a.right_inv r]
 have x:∀d∈k,∃s,∀ᶠb in 𝓝 d,m ((c∘a.symm) b)=h b+s:=λd f=>by
  have U:bk (λb=>m ((c∘a.symm) b)-h b) d:=(B.am.continuous.continuousAt.comp<|y.continuousAt<|p.mem_nhds f).sub A.am.continuous.continuousAt;refine⟨m ((c∘a.symm) d)-h d,?_⟩;filter_upwards[p.mem_nhds f,U.preimage_mem_nhds (eM _ (ε:=1/2)<|by norm_num)]with b e V;have W:∀g∈k,∃u v:P,m ((c∘a.symm) g)-h g=u+v*t:=λg z=>by obtain⟨u,v,l⟩:=fD.1 (T g z).symm;exact⟨u,v,by rw[l];ring⟩
  have D:∀g∈k,qT (m ((c∘a.symm) g)-h g)=qT 0:=λg z=>by obtain⟨u,v,l⟩:=W g z;exact(fD.2 ⟨u,v,by rw[l];ring⟩).symm
  have:=pq _ V (b0<|by norm_num)<|(D b e).trans (D d f).symm;simp only at this;linear_combination this
 have E:∀d∈k,(c∘a.symm) d≠0\/m=id->aT S (c∘a.symm) d:=λd f q=>by
  obtain⟨s,x⟩:=x d f;have F:aT S (λb=>h b+s) d:=(A.am d).add_const s;rcases B with l|⟨G,l⟩;.refine F.congr_of_eventuallyEq<|x.mono λb e=>?_;rw[l]at e;exact e
  have q:(c∘a.symm) d≠0:=q.resolve_right λn=>by
   rw[l]at n;have r:=fN n 1;have I:=fN n<|-1;simp only[id_eq]at r I;have:(2:S)=0:=by linear_combination I-r
   exact dA this
  refine qa (Q:=λb=>h b+s-G) (y.continuousAt<|p.mem_nhds f) (F.sub_const G) (x.mono λb e=>?_) q;rw[l]at e;rw[<-e];ring
 intro d f;refine q7 ?_;by_cases q:(c∘a.symm) d=0;.refine t7.differentiableAt ((S.differentiableOn_compl_singleton_and_continuousAt_iff<|p.mem_nhds f).1 ⟨λb e=>(E b e.1<|gy λn=>e.2 ?_).differentiableWithinAt,y.continuousAt<|p.mem_nhds f⟩)<|p.mem_nhds f;exact R e.1 f<|n.trans q.symm
 exact E d f<|gy q
instance:al S Sp where
 atlas:=eR
 chartAt v:=(cD v).choose
 mem_chart_source v:=(cD v).choose_spec.2
 chart_mem_atlas v:=(cD v).choose_spec.1
instance:aC 𝓘(S) ω Sp:=sJ _ _ _ λe b c d=>by have h:=(iL c d).contDiffOn (n:=ω) (e.symm.trans b).open_source;simpa using h
def qb(a:Z):Z:=a*(1-fb ((256*a^2-25)/11))
lemma ET{a:Z}(h:|a|<=5/16):qb a=a:=by rw[qb,dW<|by nlinarith[AL a,fB a],fJ,jK]
lemma CI{a:Z}(h:3/8<=|a|):qb a=0:=by rw[qb,dp<|by nlinarith[AL a,fB a],fL,fI]
lemma z_:aG Z ∞ qb:=dy.mul<|az.sub<|dt.comp<|((az.mul<|dy.pow 2).sub az).div_const _
def qq(a:Z):Z:=qb<|a-du a
lemma D9{a:Z}{b:P}(d:|a-b|<5/8):qq a=qb (a-b):=by
 by_cases c:du a=b;.rw[qq,c]
 obtain⟨e,f⟩:=tG d c;rw[qq,CI e,CI f]
lemma qg:aG Z ∞ qq:=eH.2 λa=>by
 have c:bF {b:Z| |b-du a|<5/8}:=go (cZ.sub ak).abs ak;have d:qq=ᶠ[𝓝 a]λb=>qb<|b-du a:=by filter_upwards[c.mem_nhds ((jP a).trans_lt<|by norm_num)]with b e;exact D9 e
 exact(z_.comp<|dy.sub az).contDiffAt.congr_of_eventuallyEq d
lemma CJ(a:Z)(m:P):qq (a+m)=qq a:=by rw[qq,qq,H6];push_cast;congr 1;ring
def ss(a:Z):Z:=1-dU qq a
lemma fE:aG Z ∞ ss:=az.sub (it.1 qg).2
lemma vU(a:Z)(m:P):ss (a+m)=ss a:=by have h:(λa=>qq<|a+m)=qq:=dB λa=>CJ a m;rw[ss,ss];conv_rhs=>rw[<-h,Gx]
lemma oT{a:Z}{m:P}(h:|a-m|<5/16):ss a=0:=by
 have d:bF {a:Z| |a-m|<5/16}:=go (cZ.sub ak).abs ak;have e:qq=ᶠ[𝓝 a]λa=>a-m:=by filter_upwards[d.mem_nhds h]with u b;rw[D9<|lt_trans b<|by norm_num,ET<|uc b]
 have f:dU (λa:Z=>a-(m:Z)) a=1:=((eo a).sub_const _).deriv;rw[ss,e.deriv_eq,f,fL]
lemma uY:∃d:Z,0<d/\∀a,d*|dU ss a|<=1/2:=by
 have f:ai<|dU ss:=(it.1 fE).2.continuous;obtain⟨c,e⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (0:Z) 1) f.continuousOn;have g:∀a(m:P),dU ss (a+m)=dU ss a:=λa m=>by have h:(λa=>ss<|a+m)=ss:=dB λa=>vU a m;conv_rhs=>rw[<-h,Gx]
 have k:0<=c:=(b5 _).trans<|e 0 ⟨E_,pG⟩;refine⟨1/(2*(c+1)),by positivity,λa=>?_⟩;have l:|dU ss a|<=c:=by have:=e (P.fract a) ⟨P.fract_nonneg a,(P.fract_lt_one a).le⟩;rwa[<-g _ ⌊a⌋,P.fract_add_floor,km]at this
 rw[mO,H4 (by positivity)<|by norm_num];linarith
def cd:Z:=uY.choose
lemma oQ:0<cd:=uY.choose_spec.1
lemma Cu(a:Z):cd*|dU ss a|<=1/2:=uY.choose_spec.2 a
def mr(b a:Z):Z:=a-ss a*b
lemma y6(b a:Z):bY (mr b) (1-dU ss a*b) a:=(eo a).sub<|((fE.differentiable<|by simp) a).hasDerivAt.mul_const b
lemma mu{b:Z}(c:|b|<=cd)(a:Z):1/2<=1-dU ss a*b:=by
 have d:|dU ss a*b|<=1/2:=by rw[js,og];exact(gW c<|fB _).trans<|Cu a
 linarith[kw (dU ss a*b)]
lemma j_{a:Z}(c:|a|<=cd):StrictMono<|mr a:=strictMono_of_deriv_pos λb=>by rw[(y6 a b).deriv];linarith[mu c b]
lemma qM{b a:Z}{m:P}(h:|a-m|<5/16):mr b a=a:=by rw[mr,oT h];ring
lemma xD{b:Z}:ed<|mr b:=λy=>by have d:ai<|mr b:=lh.2 λc=>(y6 b c).continuousAt;have e:mr b ⌊y⌋=⌊y⌋:=qM (m:=⌊y⌋) (by simp);have f:mr b (⌊y⌋+1)=⌊y⌋+1:=qM (m:=⌊y⌋+1) (by simp);obtain⟨c,-,g⟩:=intermediate_value_Icc (a:=(⌊y⌋:Z)) (b:=⌊y⌋+1) (by linarith) d.continuousOn (by rw[e,f];exact⟨P.floor_le y,(P.lt_floor_add_one y).le⟩:y∈_);exact⟨c,g⟩
def iF(a y:S):S:=y+t*(ss y.re:S)*a
lemma ta(a y:S):(iF a y).re=mr a.im y.re:=by simp[iF,mr];ring
lemma yy(a y:S):(iF a y).im=y.im+ss y.re*a.re:=by simp[iF]
lemma s_:aG Z ∞ λu:S×S=>iF u.1 u.2:=zn.add<|(az.mul<|dv.contDiff.comp<|fE.comp<|av.contDiff.comp zn).mul zp
lemma wv(a y:S)(m n:P):iF a (y+m+n*t)=iF a y+m+n*t:=by
 have h:(y+m+n*t).re=y.re+m:=by simp
 rw[iF,h,vU,iF];ring
lemma lA{a:S}(k:‖a‖<=cd):ql<|iF a:=by
 have l:|a.im|<=cd:=(bn a).trans k;constructor;.intro n p c;have d:=aE iI c;have e:=aE mD c;rw[ta,ta]at d;rw[yy,yy]at e;have f:=(j_ l).injective d;rw[f]at e;exact e9 f (by linarith)
 intro g;obtain⟨h,m⟩:=xD (b:=a.im) g.re;exact⟨⟨h,g.im-ss h*a.re⟩,e9 (by rw[ta];exact m)<|by rw[yy];simp⟩
lemma tH{y:S}(h:∀m:P,1/4<=|y.re-m|):sT y=1:=by refine lw<|(h<|du y.re).trans ?_;have:=bQ<|bs y;simpa[bs]using this
lemma F3{b:S}(h:‖b‖<=cd)(c:S):sT (iF b c)=sT c:=by
 have e:|b.im|<=cd:=(bn b).trans h;by_cases f:ss c.re=0;.rw[iF,f];simp
 have g:∀a:P,1/4<=|c.re-a|:=λa=>by by_contra d;exact f (oT (m:=a)<|(jn.1 d).trans<|by norm_num)
 rw[tH g,tH λa=>?_];by_contra d;rw[ta,jn,iu]at d;have k:mr b.im (a-1/4)=a-1/4:=qM (m:=a) (by norm_num[iu]);have l:mr b.im (a+1/4)=a+1/4:=qM (m:=a) (by norm_num[iu]);have n:(a:Z)-1/4<c.re:=(j_ e).lt_iff_lt.1 (by rw[k];linarith);have p:c.re<a+1/4:=(j_ e).lt_iff_lt.1 (by rw[l];linarith);exact v2 (g a)<|jn.2<|iu.2 ⟨by linarith,by linarith⟩
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff
def oA(x:S):Z:=1-fb ((256*‖x‖^2-43)/6)
def Xb(x:S):S:=(cd*oA x:Z)*x
lemma tT(x:S):0<=oA x/\oA x<=1:=⟨yj.2<|je _,J8 _<|jw _⟩
lemma EH{x:S}(h:7/16<=‖x‖):oA x=0:=by rw[oA,dp<|by nlinarith[b5 x],fL]
lemma yO{x:S}(h:256*‖x‖^2<=43):oA x=1:=by rw[oA,dW<|by linarith,fJ]
lemma yN:aG Z ∞ oA:=az.sub<|dt.comp<|((az.mul<|jf Z).sub az).div_const _
lemma zO:aG Z ∞ Xb:=(dv.contDiff.comp<|az.mul yN).mul dy
lemma B_{x:S}(h:7/16<=‖x‖):Xb x=0:=by rw[Xb,EH h];simp
lemma EB(x:S):‖Xb x‖<=cd:=by
 by_cases h:7/16<=‖x‖;.rw[B_ h,E6];exact oQ.le
 rw[Xb,v4,G_,km,js,qX oQ,pE (tT x).1];have c:oA x*‖x‖<=1:=Jy (tT x).2 (b5 x) (by linarith);calc cd*oA x*‖x‖=cd*(oA x*‖x‖):=by ring
  _<=cd*1:=cA c oQ.le
  _=cd:=jK _
lemma vQ{x:Z}{m:P}(h:|x-m|<9/16)(c:du x≠m):7/16<=|x-du x|/\7/16<=|x-m|:=by
 have e:=jP x;have f:(1:Z)<=|(du x:Z)-m|:=by have:(1:P)<=|du x-m|:=JU<|Gu.2 c;exact_mod_cast this
 have g:|(du x:Z)-m|<=|x-du x|+|x-m|:=by have:=Ki (du x:Z) x m;rwa[Fa (du x:Z) x]at this
 constructor<;>linarith
lemma wG{e:Type*}{d:S->e}{l:e}(c:∀z,7/16<=‖z‖->d z=l){m n:P}{z:S}(p:|z.re-m|<9/16)(q:|z.im-n|<9/16):gs d z=d (z-m-n*t):=by
 have f:∀a b:P,(z-a-b*t).re=z.re-a:=λa b=>by simp
 have g:∀a b:P,(z-a-b*t).im=z.im-b:=λa b=>by simp
 by_cases h:du z.re=m
 .by_cases k:du z.im=n;.rw[gs,bs,h,k]
  .obtain⟨a,b⟩:=vQ q k;rw[gs,bs,c _<|a.trans<|(g _ _)▸bn _,c _<|b.trans<|(g _ _)▸bn _]
 obtain⟨a,b⟩:=vQ p h;rw[gs,bs,c _<|a.trans<|(f _ _)▸bQ _,c _<|b.trans<|(f _ _)▸bQ _]
lemma ob{d:Type*}{f:S->d}{c:d}(g:∀a,7/16<=‖a‖->f a=c)(b:S):gs f=ᶠ[𝓝 b]λa=>f<|a-du b.re-du b.im*t:=by have h:bF {a:S| |a.re-du b.re|<9/16}:=go (dI.sub ak).abs ak;have k:bF {a:S| |a.im-du b.im|<9/16}:=go (E0.sub ak).abs ak;filter_upwards[(h.and k).mem_nhds ⟨(jP _).trans_lt<|by norm_num,(jP _).trans_lt<|by norm_num⟩]with a e;exact wG g e.1 e.2
lemma jc{a:Type*}[dK a][gJ Z a]{b:S->a}{c:a}(e:∀d,7/16<=‖d‖->b d=c)(f:aG Z ∞ b):aG Z ∞<|gs b:=eH.2 λg=>jt (f.comp<|(dy.sub az).sub az).contDiffAt<|ob e g
def XX:S->S:=gs Xb
lemma nE:aG Z ∞ XX:=jc (λ_ h=>B_ h) zO
lemma yD(x:S)(m n:P):XX (x+m+n*t)=XX x:=jb Xb x m n
lemma kW(x:S):‖XX x‖<=cd:=EB _
def XT:T2->S:=dV XX
lemma rh(x:S):XT (qT x)=XX x:=cQ yD x
lemma xo:ai XT:=kY yD nE.continuous
lemma tS(a:T2):‖XT a‖<=cd:=kW _
def LT(a:S):T2->T2:=dV λy=>qT<|iF a y
lemma Fy(a y:S)(m n:P):qT (iF a<|y+m+n*t)=qT (iF a y):=(fD.2 ⟨m,n,wv a y m n⟩).symm
lemma jo(a y:S):LT a (qT y)=qT (iF a y):=cQ (Fy a) y
lemma xl:ai λu:S×T2=>LT u.1 u.2:=by have h:zy (Prod.map id qT:S×S->S×T2):=zy.id.prodMap dE;rw[h.isQuotientMap.continuous_iff];exact(dE.continuous.comp s_.continuous).congr λu=>(jo u.1 u.2).symm
lemma o9{a:S}(d:‖a‖<=cd):ql<|LT a:=by
 constructor;.intro b g e;obtain⟨c,rfl⟩:=dE.surjective b;obtain⟨m,rfl⟩:=dE.surjective g;rw[jo,jo]at e;obtain⟨h,k,f⟩:=fD.1 e;rw[<-wv]at f;exact fD.2 ⟨h,k,(lA d).1 f⟩
 intro b;obtain⟨l,rfl⟩:=dE.surjective b;obtain⟨c,rfl⟩:=(lA d).2 l;exact⟨qT c,jo a c⟩
lemma Ea{b:S}(c:‖b‖<=cd)(a:T2):dV sT (LT b a)=dV sT a:=by obtain⟨d,rfl⟩:=dE.surjective a;rw[jo,cQ gb,cQ gb,F3 c]
def tw(y:i):Sp×Sp:=(y.1,⟨(LT (XT<|hS y.1)<|hS y.2,y.2.1.2),by change y.2.1.2^2=dV sT (LT _ _);rw[Ea<|tS _];exact y.2.2⟩)
lemma Cs(y:i):hS (tw y).2=LT (XT<|hS y.1) (hS y.2):=d'
lemma xL:ai tw:=by
 have b:ai λy:i=>y.1:=fe;have c:ai λy:i=>y.2:=cV;refine b.prodMk<|ai.subtype_mk (ai.prodMk ?_ ?_) _;.exact xl.comp<|(xo.comp<|gN.comp b).prodMk<|gN.comp c
 exact(cV.comp bJ).comp c
lemma zl:ql tw:=by
 constructor;.rintro⟨a,b⟩⟨h,d⟩c;have k:a=h:=aE lU c;subst k;have e:(tw (a,b)).2=(tw (a,d)).2:=aE ry c;have l:LT (XT<|hS a) (hS b)=LT (XT<|hS a) (hS d):=aE hS e;have m:(tw (a,b)).2.1.2=(tw (a,d)).2.1.2:=aE (λn:Sp=>n.1.2) e;exact eP d'<|e_<|eP ((o9<|tS _).1 l) m
 rintro⟨a,b⟩;obtain⟨f,g⟩:=(o9<|tS<|hS a).2 (hS b);have c:b.1.2^2=dV sT f:=by rw[<-Ea<|tS<|hS a,g];exact b.2
 exact⟨(a,⟨(f,b.1.2),c⟩),eP d'<|e_<|eP g d'⟩
def aJ:i≃ₜSp×Sp:=ai.homeoOfEquivCompactToT2 (f:=sw tw zl) xL
lemma BV(y:i):aJ y=tw y:=d'
lemma iB{e:Type*}[aj e]{f g:e->S}{a:e}(p:bk f a)(q:bk g a)(h:∀ᶠb in 𝓝 a,qT (f b)=qT (g b)):∃(c d:P),∀ᶠb in 𝓝 a,f b=g b+(c+d*t):=by
 obtain⟨c,d,k⟩:=fD.1 h.self_of_nhds.symm;refine⟨c,d,?_⟩;have m:∀b,qT (f b)=qT (g b)->qT (f b-g b)=qT 0:=λb l=>by obtain⟨c,d,k⟩:=fD.1 l.symm;exact(fD.2 ⟨c,d,by rw[k];ring⟩).symm
 filter_upwards[h,(p.sub q).preimage_mem_nhds (eM _ (ε:=1/2)<|by norm_num)]with b l r;have n:=pq _ r (b0<|by norm_num)<|(m b l).trans (m a h.self_of_nhds).symm;simp only[iC]at n;linear_combination n+k
lemma eI{b:ac Sp S}(B:b∈eR){h:S->S}(v:lq h)(x:∀l∈b.source,hS l=qT (h<|b l)){c:S}(q:c∈b.target)(D:sT (h c)=0):c=0/\∃m,h=λE=>m+E^2:=by
 set e:=b.symm c with V;have F:e∈b.source:=b.map_target q;have G:b e=c:=b.right_inv q;have I:e.1.2=0:=by have d:e.1.2^2=dV sT (hS e):=e.2;rw[x e F,G,cQ gb,D]at d;exact kT dA|>.1 d
 obtain⟨r,k,J,K,s⟩:=qG e I;have L:k∈eR:=⟨_,gx ⟨r,d'⟩,λl y=>⟨(s l y).1,gx (s l y).2⟩⟩;have M:c∈(b.symm.trans k).source:=by rw[aU];exact⟨q,J⟩
 have z:=(b.symm.trans k).open_source.mem_nhds M;have A:aT S (k∘b.symm) c:=(iL B L).differentiableAt z;have N:(k∘b.symm) c=0:=K;obtain⟨Q,R,T⟩:=iB (f:=h) (g:=λc=>r+(k∘b.symm) c^2) (a:=c) v.am.continuous.continuousAt (db.add<|A.continuousAt.pow 2) (by filter_upwards[z]with U u;rw[aU]at u;have d:U∈b.target:=u.1;rw[bj,<-(s _ u.2).1,x _<|b.map_target d,b.right_inv d]);have n:bY h 0 c:=by have d:=(((A.hasDerivAt.pow 2).const_add r).add_const<|(Q:S)+R*t).congr_of_eventuallyEq T;rw[N]at d;simpa using d
 rcases v with p|⟨m,p⟩;.rw[p]at n;exact v2 (n.unique<|eo c) By
 refine⟨?_,m,p⟩;rw[p]at n;have d:=n.unique<|((eo c).pow 2).const_add m;simpa using d.symm
lemma yW{B:(H 2->S)→L[Z](H 2->S)→L[Z]Z}(n:∀a b,B a b=-B b a)(u:∀a b,B (t•a) (t•b)=B a b)(I:∀a,a≠0->0<B a (t•a)):∃f:(H 2->S)≃L[Z](H 2->S),∀a b,B (f a) (f b)=sf a b:=by
 have m:∀a,B a a=0:=λa=>by linarith[n a a]
 have v:∀(d:S)(a:H 2->S),d•a=d.re•a+d.im•(t•a):=λd a=>by ext X;apply e9<;>simp<;>ring
 have J:∀a:H 2->S,t•t•a=-a:=λa=>by rw[tZ,mz,qo]
 have x:∀a b,B (t•a) b=-B a (t•b):=λa b=>by have:=u a<|t•b;rw[J,pB]at this;linarith
 have k:∀(d g:S)a b,B (d•a) (g•b)=(d.re*g.re+d.im*g.im)*B a b+(d.re*g.im-d.im*g.re)*B a (t•b):=λd g a b=>by rw[v d a,v g b];simp only[ie,fx,aP,aZ,aW,u,x];ring
 have y:∀a,a≠0->∃l:Z,l≠0/\B ((l:S)•a) (t•(l:S)•a)=1:=λa p=>by
  have q:=I a p;refine⟨(√(B a<|t•a))⁻¹,J9<|Z.sqrt_ne_zero'.2 q,?_⟩;rw[tZ,k,m];simp only[k8,nP,ln,nO,t_,ua];have K:(√(B a<|t•a))⁻¹*(√(B a<|t•a))⁻¹*B a (t•a)=1:=by rw[<-mul_inv,H_ q.le,zt q.ne']
  linear_combination K
 obtain⟨l,Y,r⟩:=y (ah 0 1) (by simp);set c:H 2->S:=(l:S)•ah 0 1 with L;have M:c 1=0:=by simp[L]
 let d:S:=⟨B c<|t•ah 1 1,B c<|ah 1 1⟩;let e:H 2->S:=ah 1 1-d•c;have z:e 1=1:=by simp[e,M]
 have N:B c (d•c)=d.im:=by have:=k 1 d c c;rw[gp,m,r]at this;simpa using this
 have Q:B c (t•d•c)=d.re:=by have:=k 1 (t*d) c c;rw[gp,m,r,mul_smul]at this;simpa using this
 have A:B c e=0:=by change B c (ah 1 1-d•c)=0;rw[sc,N];exact fL _
 have D:B c (t•e)=0:=by change B c (t•(ah 1 1-d•c))=0;rw[smul_sub,sc,Q];exact fL _
 obtain⟨s,aa,R⟩:=y e λT=>by rw[T]at z;simp at z
 set h:H 2->S:=(s:S)•e with ad;have E:B c h=0:=by have:=k 1 s c e;rw[gp,A,D]at this;rw[this];ring
 have F:B c (t•h)=0:=by have:=k 1 (t*s) c e;rw[gp,A,D,mul_smul]at this;rw[this];ring
 have U:B h c=0:=by rw[n,E,lF]
 have V:B h (t•c)=0:=by rw[n,x,F];simp
 let f:(H 2->S)→ₗ[Z](H 2->S):={toFun:=λa=>a 0•c+a 1•h,map_add':=λa b=>by simp only[cP,add_smul];abel,map_smul':=λae a=>by simp only[di,oF,smul_add];rw[Kk,Kk]};have G:∀a b,B (f a) (f b)=sf a b:=λa b=>by change B (a 0•c+a 1•h) (b 0•c+b 1•h)=_;simp only[ie,aP,k,m,r,R,E,F,U,V,sf,dT];ring
 have W:ig f:=by rw[ii];intro a p;refine eq_zero_of_sf λb=>?_;rw[<-G,p,tX];rfl
 exact⟨(kv f W).toContinuousLinearEquiv,λa b=>G a b⟩
open scoped Manifold
abbrev C:=H 2->S
variable{Y M:Type}[aj Y][aj M][al C Y]
structure iO(p:Y->M)(d:ac Y C->C->C→L[Z]C→L[Z]Z):Prop where
 un:∀c∈bw C Y,∀z∈c.target,∃(m:C->C→L[Z]Z)(W:ib C),bF W/\z∈W/\be Z ∞ m W/\∀x∈W,d c x=dd m x
 Ha:∀c∈bw C Y,∀l∈bw C Y,∀z∈c.target,∀y∈l.source,p y=p (c.symm z)->∃e:C->C,ao Z ∞ e z/\e z=l y/\(∀ᶠx in 𝓝 z,p (l.symm<|e x)=p (c.symm x))/\∀u v,d l (e z) (w Z e z u) (w Z e z v)=d c z u v
 J:∀c∈bw C Y,∀z∈c.target,∀u v,d c z (t•u) (t•v)=d c z u v
 Al:∀c∈bw C Y,∀z∈c.target,∀u,u≠0->0<d c z u (t•u)
def iD(p:Y->M)(g:ac Y C->C->C→L[Z]C→L[Z]Z)(e:ac M C):Prop:=∀c∈bw C Y,∀z∈c.target,p (c.symm z)∈e.source->ao Z ∞ (e∘p∘c.symm) z/\∀u v,sf (w Z (e∘p∘c.symm) z u) (w Z (e∘p∘c.symm) z v)=g c z u v
variable{p:Y->M}{a:ac Y C->C->C→L[Z]C→L[Z]Z}
lemma iy{A:C→L[Z]C}{b:C->C->Z}{B:C→L[Z]C→L[Z]Z}(g:∀v,b 0 v=0)(h:∀u v,b (A u) (A v)=B u v)(k:∀u,(∀v,B u v=0)->u=0):∃L:C≃L[Z]C,(L:C→L[Z]C)=A:=by
 have m:ig A.toLinearMap:=by rw[ii];intro u n;refine k u λv=>?_;have q:A u=0:=n;rw[<-h,q,g]
 exact⟨(kv A.toLinearMap m).toContinuousLinearEquiv,by ext;rfl⟩
lemma iO.vj(e:iO p a){b:ac Y C}(f:b∈bw C Y){c:C}(g:c∈b.target){d:C}(h:∀k,a b c d k=0):d=0:=by by_contra l;exact(e.Al b f c g d l).ne'<|h _
lemma pu(v:C):sf 0 v=0:=by simp[sf]
lemma iD.vf(V:iO p a)(W:ai p)(X:ed p){e k:ac M C}(aa:iD p a e)(ad:iD p a k){c:C}(I:c∈e.target)(ae:e.symm c∈k.source):ao Z ∞ (k∘e.symm) c/\∀h y,sf (w Z (k∘e.symm) c h) (w Z (k∘e.symm) c y)=sf h y:=by
 obtain⟨r,z⟩:=X (e.symm c);set f:=bq C r with a2;have A:f∈bw C Y:=a7 _ _;have J:r∈f.source:=aL _ _;set g:=f r with a3;have s:g∈f.target:=f.map_source J;have B:f.symm g=r:=f.left_inv J;have K:p (f.symm g)∈e.source:=by rw[B,z];exact e.map_target I
 obtain⟨n,L⟩:=aa f A g s K;obtain⟨ap,aq⟩:=ad f A g s (by rw[B,z];exact ae);set q:=e∘p∘f.symm with ar;set D:=k∘p∘f.symm with as;have N:q g=c:=by simp only[ar,bj];rw[B,z,e.right_inv I]
 obtain⟨Q,ax⟩:=iy (b:=sf) pu L λh ay=>V.vj A s ay;have u:a8 q (Q:C→L[Z]C) g:=by rw[ax];exact(n.differentiableAt<|by simp).hasFDerivAt
 let d:=n.toOpenPartialHomeomorph q u (by simp);have aM:g∈d.source:=n.mem_toOpenPartialHomeomorph_source u (by simp);have E:c∈d.target:=by rw[<-N];exact n.image_mem_toOpenPartialHomeomorph_target u (by simp)
 have l:d.symm c=g:=by rw[<-N];exact d.left_inv aM
 have v:ao Z ∞ d.symm c:=d.contDiffAt_symm E (f₀':=Q) (by rw[l];exact u) (by rw[l];exact n);have aQ:bk d.symm c:=v.continuousAt;have aS:bk (λm=>p<|f.symm<|d.symm m) c:=by refine W.continuousAt.comp<|fa ?_ aQ;rw[l];exact f.continuousAt_symm s
 have R:(k∘e.symm)=ᶠ[𝓝 c]D∘d.symm:=by
  filter_upwards[aS.preimage_mem_nhds (e.open_source.mem_nhds<|by rw[l];exact K),d.open_target.mem_nhds E]with m F aY;have G:e (p<|f.symm<|d.symm m)=m:=d.right_inv aY;have x:p (f.symm<|d.symm m)=e.symm m:=by
   conv_rhs=>rw[<-G]
   exact(e.left_inv F).symm
  simp only[as,bj];rw[x]
 have T:ao Z ∞ D<|d.symm c:=by rw[l];exact ap
 refine⟨(T.comp c v).congr_of_eventuallyEq R,λh y=>?_⟩;have G:w Z (k∘e.symm) c=(w Z D g).comp (w Z d.symm c):=by rw[R.fderiv_eq,nB c (T.differentiableAt<|by simp)<|v.differentiableAt<|by simp,l]
 have x:∀h,w Z q g (w Z d.symm c h)=h:=λh=>by
  have a0:(q∘d.symm)=ᶠ[𝓝 c]id:=by filter_upwards[d.open_target.mem_nhds E]with m F;exact d.right_inv F
  have U:=a0.fderiv_eq (𝕜:=Z);rw[nB c (by rw[l];exact n.differentiableAt<|by simp)<|v.differentiableAt<|by simp,l,wS]at U;exact aE (λa1:C→L[Z]C=>a1 h) U
 rw[G,aD,aD,aq,<-L,x,x]
lemma iO.yp(G:iO p a)(bo:Ia p)(z:Y):∃u,p z∈u.source/\iD p a u:=by
 obtain⟨m,aM,L⟩:=bo z;set c:=bq C z with cu;have I:c∈bw C Y:=a7 _ _;have aQ:z∈c.source:=aL _ _;set v:=c z with cv;have N:v∈c.target:=c.map_source aQ;obtain⟨ap,cw,bp,Q,br,R⟩:=G.un c I v N;have aS:∀h,(∀n,dd ap v h n=0)->h=0:=λh bB=>G.vj I N λn=>by rw[R _ Q];exact bB n
 obtain⟨T,r,U,aq,ar,bC,bD,aY⟩:=xC bp br Q aS;obtain⟨q,bM⟩:=yW (B:=a c v) (λh n=>by rw[R _ Q,ff,ff];ring) (G.J c I v N) (G.Al c I v N);have a0:∀e∈T,∃J:C≃L[Z]C,a8 r (J:C→L[Z]C) e:=λe V=>by obtain⟨J,bV⟩:=iy (b:=λh n=>dd ap (r e) h n) (λn=>by simp) (aY e V) aS;exact⟨J,by rw[bV];exact((ar.contDiffAt<|U.mem_nhds V).differentiableAt<|by simp).hasFDerivAt⟩
 obtain⟨cx,a1⟩:=a0 v aq;have a2:=ar.contDiffAt<|U.mem_nhds aq;obtain⟨d,as,bX,b1⟩:∃d:ac C C,(∀e,d e=r e)/\v∈d.source/\d.source⊆T:=⟨(a2.toOpenPartialHomeomorph r a1<|by simp).restrOpen T U,λ_=>d',⟨a2.mem_toOpenPartialHomeomorph_source a1<|by simp,aq⟩,ck⟩;have ax:(d:C->C)=r:=dB as;let u:ac M C:=m.symm.trans<|c.trans<|d.symm.trans q.symm.toHomeomorph.toOpenPartialHomeomorph;have b2:∀x,u x=q.symm (d.symm<|c<|m.symm x):=λ_=>d';have a3:∀x,x∈u.source↔x∈m.target/\m.symm x∈c.source/\c (m.symm x)∈d.target:=λx=>by
  simp only[u,aU,lW,a_];constructor;.rintro⟨A,y,D,-⟩;exact⟨A,y,D⟩
  rintro⟨A,y,D⟩;exact⟨A,y,D,c7 _⟩
 have a4:m.symm (p z)=z:=by rw[L];exact m.left_inv aM
 refine⟨u,(a3 _).2 ⟨by rw[L];exact m.map_source aM,by rw[a4];exact aQ,?_⟩,?_⟩;.rw[a4];have:=d.map_source bX;rw[as,bC]at this;exact this
 intro K b3 k b4 b';obtain⟨a',W,X⟩:=(a3 _).1 b';set l:=m.symm (p<|K.symm k)with cy;have ca:l∈m.source:=m.map_target a';have cb:p l=p (K.symm k):=by have:=m.right_inv a';rw[<-L]at this;exact this
 obtain⟨s,aa,E,cc,ce⟩:=G.Ha K b3 c I k b4 l W cb;set F:=d.symm (c l)with cz;have cf:F∈d.source:=d.map_target X;have ad:F∈T:=b1 cf;have cg:r F=c l:=by rw[<-as];exact d.right_inv X
 obtain⟨bb,ay⟩:=a0 F ad;have bf:ao Z ∞ d.symm<|c l:=d.contDiffAt_symm X (f₀':=bb) (by rw[ax];exact ay) (by rw[ax];exact ar.contDiffAt<|U.mem_nhds ad);have ci:c.symm (c l)=l:=c.left_inv W;have cl:bk (λe=>c.symm<|s e) k:=by refine fa ?_ aa.continuousAt;rw[E];exact c.continuousAt_symm<|c.map_source W
 have bh:(u∘p∘K.symm)=ᶠ[𝓝 k]λe=>q.symm<|d.symm<|s e:=by
  filter_upwards[cc,cl.preimage_mem_nhds (m.open_source.mem_nhds<|by rw[E,ci];exact ca),aa.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds<|by rw[E];exact c.map_source W)]with e A y D;have cp:m.symm (p<|c.symm<|s e)=c.symm (s e):=by rw[L];exact m.left_inv y
  simp only[bj];rw[b2,<-A,cp,c.right_inv D]
 have bl:ao Z ∞ d.symm<|s k:=by rw[E];exact bf
 have cq:ao Z ∞ (λe=>d.symm<|s e) k:=bl.comp k aa;have cr:ao Z ∞ (λe=>q.symm<|d.symm<|s e) k:=q.symm.contDiff.contDiffAt.comp k cq;refine⟨cr.congr_of_eventuallyEq bh,λh n=>?_⟩;have A:w Z (u∘p∘K.symm) k=(q.symm:C→L[Z]C).comp ((w Z d.symm<|c l).comp<|w Z s k):=by rw[bh.fderiv_eq];have ae:=(bl.differentiableAt<|by simp).hasFDerivAt.comp k (aa.differentiableAt<|by simp).hasFDerivAt;rw[E]at ae;exact((q.symm:C→L[Z]C).hasFDerivAt.comp k ae).fderiv
 have y:∀h,w Z r F (w Z d.symm (c l) h)=h:=λh=>by
  have cs:(r∘d.symm)=ᶠ[𝓝 (c l)]id:=by filter_upwards[d.open_target.mem_nhds X]with e V;rw[<-ax];exact d.right_inv V
  have bm:=cs.fderiv_eq (𝕜:=Z);have ae:a8 (r∘d.symm) ((bb:C→L[Z]C).comp<|w Z d.symm<|c l)<|c l:=dr (c l) (g:=r) (f:=d.symm) ay (bf.differentiableAt<|by simp).hasFDerivAt;rw[ae.fderiv,wS,<-ay.fderiv]at bm;exact aE (λJ:C→L[Z]C=>J h) bm
 have D:∀h n,sf (q.symm h) (q.symm n)=dd ap v h n:=λh n=>by rw[<-bM,q.apply_symm_apply,q.apply_symm_apply,R _ Q]
 rw[A];change sf (q.symm<|w Z d.symm (c l)<|w Z s k h) (q.symm<|w Z d.symm (c l)<|w Z s k n)=_;rw[D,<-aY F ad,y,y,<-R _<|bD ad,cg,<-E,ce]
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff Manifold
def He:(S×S)≃L[S]C:=(Hz S S).symm
def bG(a:i≃ₜSp×Sp)(b c:ac Sp S):ac i C:=a.toOpenPartialHomeomorph.trans<|(b.prod c).trans He.toHomeomorph.toOpenPartialHomeomorph
variable{Ψ:i≃ₜSp×Sp}{e₁ e₂:ac Sp S}
lemma tF(y:i):bG Ψ e₁ e₂ y=![e₁ (Ψ y).1,e₂ (Ψ y).2]:=d'
lemma fT(u:C):(bG Ψ e₁ e₂).symm u=Ψ.symm (e₁.symm<|u 0,e₂.symm<|u 1):=d'
lemma dD{y:i}:y∈(bG Ψ e₁ e₂).source↔(Ψ y).1∈e₁.source/\(Ψ y).2∈e₂.source:=by
 simp only[bG,aU,lW,a_,HA];constructor;.rintro⟨-,h,-⟩;exact h
 intro h;exact⟨c7 _,h,c7 _⟩
lemma d6{u:C}:u∈(bG Ψ e₁ e₂).target↔u 0∈e₁.target/\u 1∈e₂.target:=by
 simp only[bG,HB,lW,a_,HC];constructor;.rintro⟨⟨-,h⟩,-⟩;exact h
 intro h;exact⟨⟨c7 _,h⟩,c7 _⟩
variable(Ψ)in def tk:ib<|ac i C:={c|∃e₁∈eR,∃e₂∈eR,c=bG Ψ e₁ e₂}
variable(Ψ)in abbrev iQ:al C i where
 atlas:=tk Ψ
 chartAt y:=bG Ψ (cD (Ψ y).1).choose (cD (Ψ y).2).choose
 mem_chart_source y:=dD.2 ⟨(cD (Ψ y).1).choose_spec.2,(cD (Ψ y).2).choose_spec.2⟩
 chart_mem_atlas y:=⟨_,(cD (Ψ y).1).choose_spec.1,_,(cD (Ψ y).2).choose_spec.1,d'⟩
variable(Ψ)in lemma tr:@aC S _ C _ _ C _ 𝓘(S,C) ω i _<|iQ Ψ:=by
 letI:=iQ Ψ;refine sJ _ _ _ ?_;rintro _ _⟨e₁,h,e₂,k,rfl⟩⟨c,l,d,m,rfl⟩;have p:=(iL h l).contDiffOn (n:=ω) (e₁.symm.trans c).open_source;have q:=(iL k m).contDiffOn (n:=ω) (e₂.symm.trans d).open_source;have r:be S ω (bG Ψ c d∘(bG Ψ e₁ e₂).symm) ((bG Ψ e₁ e₂).symm.trans<|bG Ψ c d).source:=by
  have s:aG S ω λa:C=>a 0:=bE S S 0;have u:aG S ω λa:C=>a 1:=bE S S 1;have f:∀a∈((bG Ψ e₁ e₂).symm.trans<|bG Ψ c d).source,a 0∈(e₁.symm.trans c).source/\a 1∈(e₂.symm.trans d).source:=λa b=>by rw[aU]at b⊢;rw[aU];have g:=d6.1 b.1;have e:=dD.1 b.2;rw[fT,Ψ.apply_symm_apply]at e;exact⟨⟨g.1,e.1⟩,g.2,e.2⟩
  have v:=(p.comp s.contDiffOn λa b=>(f a b).1).prodMk<|q.comp u.contDiffOn λa b=>(f a b).2;refine(He.contDiff.comp_contDiffOn v).congr λa b=>?_;rw[bj,tF,fT,Ψ.apply_symm_apply];rfl
 simpa using r
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff
def y7{E F:Type}[dK E][gJ Z E][dK F][gJ Z F](c:E->F)(A:F->F→L[Z]Z)(x:E):E→L[Z]Z:=(A<|c x).comp<|w Z c x
lemma Cp{E:Type}[dK E][gJ Z E]{b:E->E}{A:E->E→L[Z]Z}{z:E}(h:aT Z A (b z))(g:ao Z ∞ b z)(u v:E):dd (y7 b A) z u v=dd A (b z) (w Z b z u) (w Z b z v):=by have k:a8 b (w Z b z) z:=(g.differentiableAt<|by simp).hasFDerivAt;have l:a8 (w Z b) (w Z (w Z b) z) z:=((g.fderiv_right (m:=1) kP).differentiableAt<|by simp).hasFDerivAt;have n:=(h.hasFDerivAt.comp z k).clm_comp l;have p:w Z (y7 b A) z=_:=n.fderiv;have q:w Z (w Z b) z u v=w Z (w Z b) z v u:=(g.isSymmSndFDerivAt<|by simpa using fH).eq u v;rw[ff,ff,p];simp only[aP,aD,Ix,Iy,bj,q];ring
lemma uS{E:Type}[dK E][gJ Z E]{A B:E->E→L[Z]Z}{z:E}(h:A=ᶠ[𝓝 z]B):dd A z=dd B z:=by rw[dd,dd,h.fderiv_eq]
lemma FP{E:Type}[dK E][gJ Z E]{A B:E->E→L[Z]Z}{z:E}(f:aT Z A z)(g:aT Z B z):dd (λx=>A x+B x) z=dd A z+dd B z:=by ext u v;have h:w Z (λx=>A x+B x) z=w Z A z+w Z B z:=(f.hasFDerivAt.add g.hasFDerivAt).fderiv;rw[ff,h];simp only[aP,ff];ring
lemma zY{b:C->C}{F:C->Z}{x:C}(d:aT S b x)(e:aT Z F (b x)):aN (F∘b) x=y7 b (aN F) x:=by have f:w Z b x=(w S b x).restrictScalars Z:=(d.hasFDerivAt.restrictScalars Z).fderiv;ext u;rw[aN,y7,aN,nB x e<|d.restrictScalars Z];simp only[da,aD,fg,f,Iz,fx]
lemma f6{F:C->Z}{x:C}(c:ao Z ∞ F x):ao Z ∞ (aN F) x:=((c.fderiv_right (m:=∞)<|by simp).clm_comp bI).neg
lemma lS{φ:C->C}{F:C->Z}{x:C}(g:∀ᶠy in 𝓝 x,aT S φ y)(c:ao Z ∞ φ x)(d:ao Z ∞ F (φ x))(u v:C):dd (aN<|F∘φ) x u v=dd (aN F) (φ x) (w Z φ x u) (w Z φ x v):=by
 have h:∀ᶠy in 𝓝 (φ x),aT Z F y:=((d.of_le fH).eventually<|by simp).mono λy b=>b.differentiableAt (by simp);have k:aN (F∘φ)=ᶠ[𝓝 x]y7 φ (aN F):=by filter_upwards[g,c.continuousAt.eventually h]with y b l;exact zY b l
 rw[uS k,Cp ((f6 d).differentiableAt<|by simp) c]
lemma kX{F G:C->Z}{x:C}(f:ao Z ∞ F x)(g:ao Z ∞ G x):dd (aN λy=>F y+G y) x=dd (aN F) x+dd (aN G) x:=by
 have e:aN (λy=>F y+G y)=ᶠ[𝓝 x]λy=>aN F y+aN G y:=by filter_upwards[(f.of_le fH).eventually (by simp),(g.of_le fH).eventually (by simp)]with y e h;have:=((e.differentiableAt<|by simp).hasFDerivAt.add (h.differentiableAt<|by simp).hasFDerivAt).fderiv;have k:w Z (λy=>F y+G y) y=w Z F y+w Z G y:=this;ext u;simp only[aN,k,da,aD,aP];ring
 rw[uS e,FP ((f6 f).differentiableAt<|by simp)<|(f6 g).differentiableAt<|by simp]
lemma Bd(l:C→L[Z]Z)(k:Z)(x:C):dd (aN λy=>l y+k) x=0:=by
 have e:aN (λy=>l y+k)=λ_=>-l.comp (jZ 2):=by funext y;rw[aN,AR,l.fderiv]
 ext u v;rw[e,ff];simp
def Ph(p:C):C:=![p 0,iF (XX<|p 0) (p 1)]
lemma Er(p:C):Ph p 0=p 0:=d'
lemma yv(p:C):Ph p 1=iF (XX<|p 0) (p 1):=d'
lemma gA:aG Z ∞ Ph:=by
 have b:aG Z ∞ λu:C=>u 0:=bE Z S 0;have c:aG Z ∞ λu:C=>u 1:=bE Z S 1;refine lO.2 λd=>?_;fin_cases d;.exact b
 exact s_.comp<|(nE.comp b).prodMk c
lemma kC:ql Ph:=by
 constructor;.intro p b h;have f:p 0=b 0:=fN h 0;have g:iF (XX<|p 0) (p 1)=iF (XX<|b 0) (b 1):=fN h 1;rw[<-f]at g;funext c;fin_cases c;exacts[f,(lA<|kW _).1 g]
 intro q;obtain⟨y,k⟩:=(lA<|kW<|q 0).2 (q 1);refine⟨![q 0,y],?_⟩;funext c;fin_cases c;exacts[d',k]
lemma lZ(b a:C):w Z Ph b a=![a 0,a 1+t*((dU ss (b 1).re*(a 1).re:Z):S)*XX (b 0)+t*(ss (b 1).re:S)*w Z XX (b 0) (a 0)]:=by
 have d:a8 (λa:C=>a 0) (bP (R:=Z) (φ:=λ_:H 2=>S) 0) b:=lk 0 b;have e:a8 (λa:C=>a 1) (bP (R:=Z) (φ:=λ_:H 2=>S) 1) b:=lk 1 b;have k:a8 (λa:C=>XX<|a 0) _ b:=dr b (g:=XX) (f:=λa:C=>a 0) ((nE.differentiable<|by simp)<|b 0).hasFDerivAt d;have l:a8 (λa:C=>(a 1).re) _ b:=dr b (g:=iI) (f:=λa:C=>a 1) av.hasFDerivAt e;have m:a8 (λa:C=>ss (a 1).re) _ b:=kz (h₂:=ss) (f:=λa:C=>(a 1).re) b ((fE.differentiable<|by simp) (b 1).re).hasDerivAt l;have n:a8 (λa:C=>(ss (a 1).re:S)) _ b:=dr b (g:=IA) (f:=λa:C=>ss (a 1).re) dv.hasFDerivAt m;have p:=e.add<|(n.const_mul t).mul k;have h:=((gA.differentiable<|by simp) b).hasFDerivAt;have q:=(p6.1 h 0).unique d;have r:=(p6.1 h 1).unique p;funext s;fin_cases s;.exact aE (λc:C→L[Z]S=>c a) q
 refine(aE (λc:C→L[Z]S=>c a) r).trans ?_;simp;ring
lemma FB{a c:C}(d:w Z Ph a c=0):c=0:=by
 rw[lZ]at d;have g:c 0=0:=fN d 0;have e:c 1+t*((dU ss (a 1).re*(c 1).re:Z):S)*XX (a 0)+t*(ss (a 1).re:S)*w Z XX (a 0) (c 0)=0:=fN d 1;rw[g,tX,fI,cO]at e;have h:=aE iI e;have f:=aE mD e;simp at h f;have p:=mu (b:=(XX<|a 0).im) ((bn _).trans<|kW _) (a 1).re;have l:(c 1).re*(1-dU ss (a 1).re*(XX<|a 0).im)=0:=by linear_combination h
 have k:(c 1).re=0:=(i_.1 l).resolve_right (by linarith);rw[k]at f;have m:(c 1).im=0:=by simpa using f
 funext n;fin_cases n;exacts[g,e9 k m]
lemma ra(p:C):∃L:C≃L[Z]C,a8 Ph (L:C→L[Z]C) p:=by
 have c:ig (w Z Ph p).toLinearMap:=by rw[ii];exactλu d=>FB d
 refine⟨(kv _ c).toContinuousLinearEquiv,?_⟩;exact((gA.differentiable<|by simp) p).hasFDerivAt
def c6:C->C:=(sw Ph kC).symm
lemma FC(p:C):c6 (Ph p)=p:=(sw Ph kC).symm_apply_apply p
lemma jE(q:C):Ph (c6 q)=q:=(sw Ph kC).apply_symm_apply q
lemma gE:aG Z ∞ c6:=eH.2 λq=>by obtain⟨L,b⟩:=ra (c6 q);have h:=gA.contDiffAt (x:=c6 q);have d:=h.to_localInverse b (by simp);have e:=(h.hasStrictFDerivAt' b<|by simp).eventually_right_inverse;rw[jE]at d e;refine d.congr_of_eventuallyEq ?_;filter_upwards[e]with y g;exact kC.1<|(jE y).trans g.symm
def gO(m n k l:P):C:=![m+n*t,k+l*t]
lemma vq(p:C)(m n k l:P):Ph (p+gO m n k l)=Ph p+gO m n k l:=by
 funext f;fin_cases f;.rfl
 change iF (XX<|p 0+(m+n*t)) (p 1+(k+l*t))=iF (XX<|p 0) (p 1)+(k+l*t);rw[<-l9,<-l9,yD,wv];ring
lemma ur(q:C)(m n k l:P):c6 (q+gO m n k l)=c6 q+gO m n k l:=by apply kC.1;rw[jE,vq,jE]
def cR(a:H 2):C→L[Z]Z:=av.comp<|bP (R:=Z) (φ:=λ_:H 2=>S) a
def cI(a:H 2):C→L[Z]Z:=au.comp<|bP (R:=Z) (φ:=λ_:H 2=>S) a
lemma nb(a:H 2)(u:C):cR a u=(u a).re:=d'
lemma m_(a:H 2)(u:C):cI a u=(u a).im:=d'
def HH(A:Z)(q:C):Z:=A*(cR 0 q*cR 0 q+cI 0 q*cI 0 q)/4+(cR 1 q*cR 1 q+cI 1 q*cI 1 q)/4+cd*(cI 0 q*cR 1 q-cR 0 q*cI 1 q)/2
lemma iE(A:Z):aG Z ∞<|HH A:=by have a:=(cR 0).contDiff (n:=∞);have b:=(cR 1).contDiff (n:=∞);have c:=(cI 0).contDiff (n:=∞);have d:=(cI 1).contDiff (n:=∞);exact(((az.mul<|(a.mul a).add<|c.mul c).div_const _).add<|((b.mul b).add<|d.mul d).div_const _).add<|(az.mul<|(c.mul b).sub<|a.mul d).div_const _
lemma BQ(A:Z)(q u:C):w Z (HH A) q u=A*((q 0).re*(u 0).re+(q 0).im*(u 0).im)/2+((q 1).re*(u 1).re+(q 1).im*(u 1).im)/2+cd*((q 0).im*(u 1).re+(q 1).re*(u 0).im-(q 0).re*(u 1).im-(q 1).im*(u 0).re)/2:=by have d:=(cR 0).hasFDerivAt (x:=q);have e:=(cR 1).hasFDerivAt (x:=q);have f:=(cI 0).hasFDerivAt (x:=q);have g:=(cI 1).hasFDerivAt (x:=q);have h:=((((d.mul d).add<|f.mul f).const_mul A).mul_const<|1/4).add ((((e.mul e).add<|g.mul g).mul_const<|1/4))|>.add ((((f.mul e).sub<|d.mul g).const_mul cd).mul_const<|1/2);have k:=h.congr_of_eventuallyEq (f₁:=HH A) (aw λq=>by simp only[HH,cP,iC,jm];ring);rw[k.fderiv];simp only[aP,gT,aZ,aW,nb,m_];ring
lemma tu(A:Z)(q u v:C):dd (aN<|HH A) q u v=A*((u 0).re*(v 0).im-(u 0).im*(v 0).re)+((u 1).re*(v 1).im-(u 1).im*(v 1).re)+cd*((u 0).re*(v 1).re-(v 0).re*(u 1).re+(u 0).im*(v 1).im-(v 0).im*(u 1).im):=by
 let e:C→L[Z]C→L[Z]Z:=(A/2)•((cR 0).smulRight (cI 0)-(cI 0).smulRight (cR 0))+(1/2:Z)•((cR 1).smulRight (cI 1)-(cI 1).smulRight (cR 1))+(cd/2)•((cI 0).smulRight (cI 1)-(cR 1).smulRight (cR 0)+(cR 0).smulRight (cR 1)-(cI 1).smulRight (cI 0));have f:∀q u,e q u=A/2*((q 0).re*(u 0).im-(q 0).im*(u 0).re)+1/2*((q 1).re*(u 1).im-(q 1).im*(u 1).re)+cd/2*((q 0).im*(u 1).im-(q 1).re*(u 0).re+(q 0).re*(u 1).re-(q 1).im*(u 0).im):=λq u=>by simp only[e,aP,gT,aZ,rz,aW,nb,m_]
 have h:aN (HH A)=e:=by funext q;ext u;rw[f,aN,da,aD,BQ,fg];simp only[di,aW,ln,nO,t_,ua];ring
 rw[ff,h,e.fderiv,f,f];ring
def mm(x:S):Z:=1-fb ((256*‖x‖^2-38)/4)
lemma Au(x:S):0<=mm x/\mm x<=1:=⟨yj.2<|je _,J8 _<|jw _⟩
lemma yP{x:S}(h:42<=256*‖x‖^2):mm x=0:=by rw[mm,dp<|by linarith,fL]
lemma wA{x:S}(h:7/16<=‖x‖):mm x=0:=yP (by nlinarith[b5 x])
lemma uR{x:S}(h:256*‖x‖^2<=38):mm x=1:=by rw[mm,dW<|by linarith,fJ]
lemma pd:aG Z ∞ mm:=az.sub<|dt.comp<|((az.mul<|jf Z).sub az).div_const _
lemma zU(x:S):mm x*oA x=mm x:=by
 by_cases h:256*‖x‖^2<=43;.rw[yO h,jK]
 rw[yP<|by linarith[jn.1 h],iS]
def ug:S->Z:=gs λx=>mm x*x.im
def Dv:S->Z:=gs λx=>mm x*x.im^2
def EA:S->Z:=gs λx=>mm x*(x.re^2+x.im^2)
lemma zJ:aG Z ∞ ug:=jc (c:=0) (λx h=>by simp[wA h])<|pd.mul au.contDiff
lemma zL:aG Z ∞ Dv:=jc (c:=0) (λx h=>by simp[wA h])<|pd.mul<|au.contDiff.pow 2
lemma zM:aG Z ∞ EA:=jc (c:=0) (λx h=>by simp[wA h])<|pd.mul<|(av.contDiff.pow 2).add<|au.contDiff.pow 2
lemma GP(x:S):ug x*(XX x).im=cd*Dv x:=by
 have h:∀y:S,mm y*y.im*(Xb y).im=cd*(mm y*y.im^2):=λy=>by rw[Xb,ov];linear_combination cd*y.im^2*zU y
 exact h _
def QQ(p:C):Z:=-cd*ug (p 0)*qq (p 1).re-cd^2/2*Dv (p 0)*(1-ss (p 1).re)^2+cd^2/4*EA (p 0)
lemma p7:aG Z ∞ QQ:=by have a:aG Z ∞ λu:C=>u 0:=bE Z S 0;have c:aG Z ∞ λu:C=>(u 1).re:=(cR 1).contDiff;exact(((az.mul<|zJ.comp a).mul<|qg.comp c).sub<|(az.mul<|zL.comp a).mul<|(az.sub<|fE.comp c).pow 2).add<|az.mul<|zM.comp a
lemma rd(p:C)(m n k l:P):QQ (p+gO m n k l)=QQ p:=by
 have f:(p+gO m n k l) 0=p 0+m+n*t:=by simp[gO];ring
 have g:((p+gO m n k l) 1).re=(p 1).re+k:=by simp[gO]
 rw[QQ,QQ,f,g,vU,CJ];simp only[ug,Dv,EA,jb]
def UU(A:Z)(q:C):Z:=HH A q+QQ (c6 q)
lemma hZ:aG Z ∞<|QQ∘c6:=p7.comp gE
lemma ka(A:Z):aG Z ∞<|UU A:=(iE A).add hZ
def gw(p:C):Z:=-cd*ug (p 0)*(1-ss (p 1).re)
lemma qj(a:Z):bY qq (1-ss a) a:=by have:=((qg.differentiable<|by simp) a).hasDerivAt;rwa[show dU qq a=1-ss a by rw[ss];ring]at this
lemma xm(p:C)(v:S):w Z QQ p ![0,v]=gw p*(1-dU ss (p 1).re*(XX<|p 0).im)*v.re:=by
 have e:bY (λc:Z=>(p 1).re+c*v.re) v.re 0:=by simpa using((eo (0:Z)).mul_const v.re).const_add (p 1).re
 have d:(p 1).re+0*v.re=(p 1).re:=by ring
 have f:bY (λc:Z=>qq<|(p 1).re+c*v.re) ((1-ss (p 1).re)*v.re) 0:=oO (h₂:=qq) (0:Z) (by rw[d];exact qj _) e;have g:bY (λc:Z=>ss<|(p 1).re+c*v.re) (dU ss (p 1).re*v.re) 0:=oO (h₂:=ss) (0:Z) (by rw[d];exact((fE.differentiable<|by simp) _).hasDerivAt) e;have h:=((f.const_mul<|-cd*ug (p 0)).sub<|((g.const_sub 1).pow 2).const_mul<|cd^2/2*Dv (p 0)).add_const<|cd^2/4*EA (p 0);have k:bY (λc:Z=>p+c•(![0,v]:C)) ![0,v] 0:=by simpa using((eo (0:Z)).smul_const (![0,v]:C)).const_add p
 have m:bY (λc:Z=>QQ<|p+c•(![0,v]:C)) (w Z QQ p ![0,v]) 0:=ku (l:=QQ) (0:Z) (by rw[g7,cO];exact((p7.differentiable<|by simp) p).hasFDerivAt) k;have n:=m.unique (h.congr_of_eventuallyEq<|aw λc=>by simp[QQ]);rw[n,gw];have:=GP<|p 0;rw[d];push_cast;linear_combination(-cd*(1-ss (p 1).re)*dU ss (p 1).re*v.re)*this
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff
def aQ:C->C→L[Z]Z:=y7 Ph<|aN<|QQ∘c6
lemma Es:(QQ∘c6)∘Ph=QQ:=dB λp=>by simp only[bj,FC]
lemma wU(p u:C):w Z (QQ∘c6) (Ph p) (w Z Ph p u)=w Z QQ p u:=by have h:=nB p ((hZ.differentiable<|by simp)<|Ph p)<|(gA.differentiable<|by simp) p;rw[Es]at h;rw[h];rfl
lemma yG(p u:C):aQ p u=-w Z (QQ∘c6) (Ph p) (t•w Z Ph p u):=by rw[aQ,y7,aD,aN,da,aD,fg]
lemma uv:aG Z ∞ aQ:=by have a:aG Z ∞<|aN<|QQ∘c6:=eH.2 λx=>f6 hZ.contDiffAt;exact(a.comp gA).clm_comp (gA.fderiv_right (m:=∞)<|by simp)
lemma Hd(A:Z)(p u v:C):dd (aN<|UU A) (Ph p) (w Z Ph p u) (w Z Ph p v)=dd (aN<|HH A) (Ph p) (w Z Ph p u) (w Z Ph p v)+dd aQ p u v:=by have e:dd (aN<|UU A) (Ph p)=dd (aN<|HH A) (Ph p)+dd (aN<|QQ∘c6) (Ph p):=kX (iE A).contDiffAt hZ.contDiffAt;rw[e,aQ,Cp ((f6 hZ.contDiffAt).differentiableAt<|by simp) gA.contDiffAt];rfl
lemma yT{d:C->C→L[Z]Z}{b a c:C}(k:aT Z d b){f g:Z}(m:bY (λe:Z=>d (b+e•a) c) f 0)(n:bY (λe:Z=>d (b+e•c) a) g 0):dd d b a c=f-g:=by
 have h:∀a c:C,bY (λe:Z=>d (b+e•a) c) (w Z d b a c) 0:=λa c=>by
  have p:bY (λe:Z=>b+e•a) a 0:=by simpa using((eo (0:Z)).smul_const a).const_add b
  have q:bY (λe:Z=>d<|b+e•a) (w Z d b a) 0:=ku (l:=d) (0:Z) (by rw[g7,cO];exact k.hasFDerivAt) p;simpa using q.clm_apply (o3 (0:Z) c)
 rw[ff,(h a c).unique m,(h c a).unique n]
lemma yu(p:C)(v:S):w Z Ph p ![0,v]=![0,v+t*((dU ss (p 1).re*v.re:Z):S)*XX (p 0)]:=by rw[lZ];funext c;fin_cases c<;>simp
lemma FD(p:C)(b:S):w Z (QQ∘c6) (Ph p) ![0,b]=gw p*b.re:=by
 obtain⟨L,g⟩:=ra p;have c:w Z Ph p (L.symm ![0,b])=![0,b]:=by rw[g.fderiv];exact L.apply_symm_apply _
 set u:=L.symm ![0,b]with m;have h:u 0=0:=by rw[lZ]at c;exact fN c 0
 have f:u=![0,u 1]:=by funext k;fin_cases k;exacts[h,d']
 have l:u 1+t*((dU ss (p 1).re*(u 1).re:Z):S)*XX (p 0)=b:=by rw[f,yu]at c;exact fN c 1
 rw[<-c,wU,f,xm,<-l];simp;ring
lemma FK(p:C)(v:S):aQ p ![0,v]=gw p*(v.im+dU ss (p 1).re*v.re*(XX<|p 0).re):=by
 have h:∀c:S,t•(![0,c]:C)=![0,t*c]:=λc=>by funext e;fin_cases e<;>simp
 rw[yG,yu,h,FD];simp;ring
lemma Du(a:S)(b:Z)(g:cd*|b|<=1/2):1/2<=1-b*(XX a).im+cd*ug a*b:=by
 have c:(XX a).im=cd*oA (bs a)*(bs a).im:=ov _ _;have d:ug a=mm (bs a)*(bs a).im:=d';have e:|oA (bs a)-mm (bs a)|<=1:=sy.2 ⟨by linarith[(tT<|bs a).1,(Au<|bs a).2],by linarith[(tT<|bs a).2,(Au<|bs a).1]⟩;have f:|(bs a).im|<=1:=(fd a).2.trans (by norm_num);have h:|cd*b*((oA (bs a)-mm (bs a))*(bs a).im)|<=1/2:=by rw[js,js,qX oQ,js];have:=Jy e (fB _) f;have k:0<=cd*|b|:=fZ oQ.le<|fB _;nlinarith
 rw[c,d];linarith[kw (cd*b*((oA (bs a)-mm (bs a))*(bs a).im))]
lemma Cf(p:C)(v d:S):dd aQ p ![0,v] ![0,d]=cd*ug (p 0)*dU ss (p 1).re*(v.re*d.im-v.im*d.re):=by
 have f:∀v d:S,bY (λc:Z=>aQ (p+c•(![0,v]:C)) ![0,d]) (cd*ug (p 0)*dU ss (p 1).re*v.re*d.im+(cd*ug (p 0)*dU ss (p 1).re*dU ss (p 1).re+-cd*ug (p 0)*(1-ss (p 1).re)*dU (dU ss) (p 1).re)*v.re*d.re*(XX<|p 0).re) 0:=λv d=>by
  have g:bY (λc:Z=>(p 1).re+c*v.re) v.re 0:=by simpa using((eo (0:Z)).mul_const v.re).const_add (p 1).re
  have e:(p 1).re+0*v.re=(p 1).re:=by ring
  have h:bY (λc:Z=>ss<|(p 1).re+c*v.re) (dU ss (p 1).re*v.re) 0:=oO (h₂:=ss) (0:Z) (by rw[e];exact((fE.differentiable<|by simp) _).hasDerivAt) g;have k:bY (λc:Z=>dU ss<|(p 1).re+c*v.re) (dU (dU ss) (p 1).re*v.re) 0:=oO (h₂:=dU ss) (0:Z) (by rw[e];exact(((it.1 fE).2.differentiable<|by simp) _).hasDerivAt) g;have l:=((h.const_sub 1).const_mul<|-cd*ug (p 0)).mul<|((k.mul_const d.re).mul_const (XX<|p 0).re).const_add d.im;refine(l.congr_of_eventuallyEq<|aw λc=>?_).congr_deriv ?_
  .have m:(p+c•(![0,v]:C)) 0=p 0:=by change p 0+c•(0:S)=p 0;rw[wO,cO]
   have n:((p+c•(![0,v]:C)) 1).re=(p 1).re+c*v.re:=by change(p 1+c•v).re=_;simp
   rw[FK,gw,m,n];rfl
  simp only[e];ring
 rw[yT ((uv.differentiable<|by simp) p) (f v d)<|f d v];ring
lemma EN(x:Z)(e:C){a:S}(y:a≠0):0<dd (aN<|UU x) (Ph e) ![0,a] (t•(![0,a]:C)):=by
 obtain⟨h,z⟩:=ra e;have A:t•(![0,a]:C)=![0,t*a]:=by funext k;fin_cases k<;>simp
 have l:∀a:S,∃c:S,w Z Ph e ![0,c]=![0,a]/\c+t*((dU ss (e 1).re*c.re:Z):S)*XX (e 0)=a:=λa=>by
  have f:w Z Ph e (h.symm ![0,a])=![0,a]:=by rw[z.fderiv];exact h.apply_symm_apply _
  have B:h.symm ![0,a] 0=0:=by rw[lZ]at f;exact fN f 0
  have D:h.symm ![0,a]=![0,h.symm ![0,a] 1]:=by funext k;fin_cases k;exacts[B,d']
  rw[D]at f;refine⟨_,f,?_⟩;rw[yu]at f;exact fN f 1
 obtain⟨c,m,n⟩:=l a;obtain⟨g,p,q⟩:=l (t*a);rw[A,<-m,<-p,Hd,m,p,tu,Cf];set d:=dU ss (e 1).re with E;set X:=XX (e 0)with F;have r:=aE iI n;have s:=aE mD n;have u:=aE iI q;have v:=aE mD q;simp at r s u v;have G:=mu (b:=X.im) ((bn _).trans<|kW _) (e 1).re;have I:=Du (e 0) d<|Cu _;rw[<-E]at G;rw[<-F]at I;have L:0<a.re^2+a.im^2:=by have:=S.normSq_pos.2 y;rw[fj]at this;nlinarith
 have M:a.re^2+a.im^2=(1-d*X.im)*(c.re*g.im-c.im*g.re):=by linear_combination-a.re*r-(c.re-d*c.re*X.im)*v-a.im*s+(c.im+d*c.re*X.re)*u
 have J:0<c.re*g.im-c.im*g.re:=by by_contra K;nlinarith[fZ (by linarith:(0:Z)<=1-d*X.im) (Kl.2<|Jk.1 K)]
 have N:0<(1-d*X.im+cd*ug (e 0)*d)*(c.re*g.im-c.im*g.re):=H3 (by linarith) J;simp;nlinarith
lemma zd{x:S}(h:256*‖x‖^2<=43):bs x=x:=by
 have b:‖x‖<1/2:=by nlinarith[b5 x]
 have c:=iu.1<|(bQ x).trans_lt b;have d:=iu.1<|(bn x).trans_lt b;have e:du x.re=0:=sx.2 ⟨c.1.le,c.2⟩;have f:du x.im=0:=sx.2 ⟨d.1.le,d.2⟩;rw[bs,e,f];simp
def sO:ib C:={p|256*‖p 0‖^2<38}
lemma Dl:bF sO:=go (ak.mul<|(ga 0).norm.pow 2) ak
lemma wy{x:S}(h:256*‖x‖^2<=43):XX x=cd*x:=by rw[XX,gs,zd h,Xb,yO h,jK]
lemma FI{x:S}(h:256*‖x‖^2<38):ug x=x.im/\Dv x=x.im^2/\EA x=x.re^2+x.im^2:=by
 have c:=zd (h.le.trans<|by norm_num);refine⟨?_,?_,?_⟩;.rw[ug,gs,c,uR h.le,fW]
 .rw[Dv,gs,c,uR h.le,fW]
 rw[EA,gs,c,uR h.le,fW]
lemma wx{x:S}(h:256*‖x‖^2<38)(u:S):w Z XX x u=cd*u:=by
 have d:bF {x:S|256*‖x‖^2<38}:=go (ak.mul<|mJ.pow 2) ak;have e:XX=ᶠ[𝓝 x]λx=>(cd:S)*x:=by filter_upwards[d.mem_nhds h]with y f;exact wy (uc f|>.trans (by norm_num))
 have g:a8 (λx:S=>(cd:S)*x) ((cd:S)•fz Z S) x:=(lI (𝕜:=Z) x).const_mul (cd:S);rw[e.fderiv_eq,g.fderiv];rfl
lemma tP{p:C}(h:p∈sO)(u:C):w Z Ph p u=![u 0,u 1+t*((dU ss (p 1).re*(u 1).re:Z):S)*(cd*p 0)+t*(ss (p 1).re:S)*(cd*u 0)]:=by rw[lZ,wy<|uc h|>.trans (by norm_num),wx h]
lemma vI{f:Z->Z}{e:Z}{a:Z}(h:bY f e a)(b:Z):bY (λd:Z=>f<|a+d*b) (e*b) 0:=by
 have g:bY (λd:Z=>a+d*b) b 0:=by simpa using((eo (0:Z)).mul_const b).const_add a
 exact oO (h₂:=f) (0:Z) (by rw[iS,cO];exact h) g
lemma x9(a b:Z):bY (λc:Z=>a+c*b) b 0:=by simpa using((eo (0:Z)).mul_const b).const_add a
lemma y5{p:C}(h:p∈sO)(u:C):∀ᶠb:Z in 𝓝 0,p+b•u∈sO:=by have c:ai λb:Z=>p+b•u:=ak.add<|cZ.smul ak;exact c.continuousAt.preimage_mem_nhds (Dl.mem_nhds<|by rw[g7,cO];exact h)
lemma ws{a:C}(e:a∈sO)(b:C):w Z QQ a b=-cd*(b 0).im*qq (a 1).re-cd*(a 0).im*(1-ss (a 1).re)*(b 1).re-cd^2*(a 0).im*(b 0).im*(1-ss (a 1).re)^2+cd^2*(a 0).im^2*(1-ss (a 1).re)*dU ss (a 1).re*(b 1).re+cd^2/2*((a 0).re*(b 0).re+(a 0).im*(b 0).im):=by
 have f:=x9 (a 0).re (b 0).re;have d:=x9 (a 0).im (b 0).im;have g:=vI (qj (a 1).re) (b 1).re;have h:=vI ((fE.differentiable<|by simp) (a 1).re).hasDerivAt (b 1).re;have k:=(((d.const_mul<|-cd).mul g).sub<|((d.pow 2).const_mul<|cd^2/2).mul<|(h.const_sub 1).pow 2).add<|((f.pow 2).add<|d.pow 2).const_mul<|cd^2/4;have m:bY (λc:Z=>a+c•b) b 0:=by simpa using((eo (0:Z)).smul_const b).const_add a
 have n:bY (λc:Z=>QQ<|a+c•b) (w Z QQ a b) 0:=ku (l:=QQ) (0:Z) (by rw[g7,cO];exact((p7.differentiable<|by simp) a).hasFDerivAt) m;have p:=n.unique (k.congr_of_eventuallyEq<|by filter_upwards[y5 e b]with c q;obtain⟨r,s,u⟩:=FI q;rw[QQ,r,s,u];simp);rw[p];simp;ring
lemma Et{a:C}(d:a∈sO)(b:C):w Z (QQ∘c6) (Ph a) b=cd^2/2*(a 0).re*(b 0).re+cd/2*(-2*cd*(a 0).im*(1-ss (a 1).re)+cd*(a 0).im-2*qq (a 1).re)*(b 0).im-cd*(a 0).im*(1-ss (a 1).re)*(b 1).re:=by
 obtain⟨c,e⟩:=ra a;have f:w Z Ph a (c.symm b)=b:=by rw[e.fderiv];exact c.apply_symm_apply _
 set g:=c.symm b with h;rw[<-f,wU,ws d,tP d];simp;ring
lemma EF{p:C}(h:p∈sO)(v:C):aQ p v=cd^2/2*(p 0).re*(v 0).im-cd/2*(-2*cd*(p 0).im*(1-ss (p 1).re)+cd*(p 0).im-2*qq (p 1).re)*(v 0).re-cd*(p 0).im*(1-ss (p 1).re)*((v 1).im+cd*dU ss (p 1).re*(v 1).re*(p 0).re+cd*ss (p 1).re*(v 0).re):=by rw[yG,Et h,tP h];simp;ring
lemma Aq{a:C}(k:a∈sO)(b c:C):bY (λe:Z=>aQ (a+e•b) c) (cd^2/2*(b 0).re*(c 0).im-cd/2*(-2*cd*((b 0).im*(1-ss (a 1).re)-(a 0).im*dU ss (a 1).re*(b 1).re)+cd*(b 0).im-2*(1-ss (a 1).re)*(b 1).re)*(c 0).re-cd*((b 0).im*(1-ss (a 1).re)-(a 0).im*dU ss (a 1).re*(b 1).re)*((c 1).im+cd*dU ss (a 1).re*(c 1).re*(a 0).re+cd*ss (a 1).re*(c 0).re)-cd*(a 0).im*(1-ss (a 1).re)*(cd*(dU (dU ss) (a 1).re*(b 1).re*(a 0).re+dU ss (a 1).re*(b 0).re)*(c 1).re+cd*dU ss (a 1).re*(b 1).re*(c 0).re)) 0:=by
 have f:=x9 (a 0).re (b 0).re;have d:=x9 (a 0).im (b 0).im;have l:=vI (qj (a 1).re) (b 1).re;have g:=vI ((fE.differentiable<|by simp) (a 1).re).hasDerivAt (b 1).re;have m:=vI (((it.1 fE).2.differentiable<|by simp) (a 1).re).hasDerivAt (b 1).re;have h:=g.const_sub 1;have n:=((f.const_mul<|cd^2/2).mul_const (c 0).im).sub (((((d.const_mul<|-2*cd).mul h).add<|d.const_mul cd).sub<|l.const_mul 2).const_mul (cd/2)|>.mul_const (c 0).re)|>.sub (((d.const_mul cd).mul h).mul<|(((m.const_mul cd).mul_const (c 1).re).mul f).const_add (c 1).im|>.add ((g.const_mul cd).mul_const (c 0).re));refine(n.congr_of_eventuallyEq ?_).congr_deriv ?_;.filter_upwards[y5 k b]with e p;rw[EF p];simp
 simp;ring
lemma vT(A:Z){p:C}(h:p∈sO)(u v:C):dd (aN<|UU A) (Ph p) (w Z Ph p u) (w Z Ph p v)=A*((u 0).re*(v 0).im-(u 0).im*(v 0).re)+((u 1).re*(v 1).im-(u 1).im*(v 1).re):=by rw[Hd,tu,yT ((uv.differentiable<|by simp) p) (Aq h u v)<|Aq h v u,tP h,tP h];simp;ring
def BB(A:Z)(q u:C):Z:=dd (aN<|UU A) q u<|t•u
lemma q9(A:Z)(q u:C):BB A q u=dd (aN<|HH A) q u (t•u)+dd (aN<|QQ∘c6) q u (t•u):=by have d:dd (aN<|UU A) q=dd (aN<|HH A) q+dd (aN<|QQ∘c6) q:=kX (iE A).contDiffAt hZ.contDiffAt;rw[BB,d];rfl
lemma GB(A:Z)(q u:C):BB A q u=BB 0 q u+A*‖u 0‖^2:=by rw[q9,q9,tu,tu,<-f_,fj];simp;ring
lemma pg(b:C)(c d e f:P):dd (aN<|QQ∘c6) (b+gO c d e f)=dd (aN<|QQ∘c6) b:=by
 have g:(QQ∘c6)∘(λa=>a+gO c d e f)=QQ∘c6:=dB λa=>by simp only[bj,ur,rd]
 have h:w Z (λa:C=>a+gO c d e f) b=fz Z C:=((lI (𝕜:=Z) b).add_const _).fderiv;ext k l;have:=lS (φ:=λa=>a+gO c d e f) (F:=QQ∘c6) (x:=b) (aw λm=>(xj (𝕜:=S)).add_const _) (sK.add bI) hZ.contDiffAt k l;rw[g,h]at this;exact this.symm
lemma AU(A:Z)(q u:C)(m n k l:P):BB A (q+gO m n k l) u=BB A q u:=by rw[q9,q9,pg,tu,tu]
lemma Ak(A:Z)(q u:C)(r:Z):BB A q (r•u)=r^2*BB A q u:=by have h:t•(r•u)=r•(t•u):=smul_comm _ _ _;rw[BB,BB,h,(dd (aN<|UU A) q).map_smul,aZ,fx,aW,aW];ring
lemma ok(A:Z):ai λx:C×C=>BB A x.1 x.2:=by have e:aG Z ∞<|aN<|UU A:=eH.2 λx=>f6 (ka A).contDiffAt;have f:ai<|w Z<|aN<|UU A:=e.continuous_fderiv (by simp);have c:ai λx:C×C=>w Z (aN<|UU A) x.1:=f.comp fe;have d:ai λx:C×C=>t•x.2:=((jZ 2).continuous.comp cV).congr λx=>fg _;have:(λx:C×C=>BB A x.1 x.2)=λx=>w Z (aN<|UU A) x.1 x.2 (t•x.2)-w Z (aN<|UU A) x.1 (t•x.2) x.2:=dB λx=>ff _ _ _ _;rw[this];exact((c.clm_apply cV).clm_apply d).sub<|(c.clm_apply d).clm_apply cV
lemma Fp(d:Z)(e a:C)(g:a 0=0)(h:a≠0):0<BB d e a:=by
 have f:a=![0,a 1]:=by funext b;fin_cases b;exacts[g,d']
 have c:a 1≠0:=λc=>h (by rw[f,c];funext b;fin_cases b<;>rfl);have:=EN d (c6 e) c;rw[jE,<-f]at this;exact this
lemma z5(a:C):∃e f g h:P,a+gO e f g h∈dw (0:C) 1:=by
 have d:∀b:S,‖bs b‖<=1:=λb=>by have:=fd b;linarith[xS (bs b)]
 refine⟨-du (a 0).re,-du (a 0).im,-du (a 1).re,-du (a 1).im,?_⟩;rw[nw,sH pG];intro k;fin_cases k
 .have c:(a+gO (-du (a 0).re) (-du (a 0).im) (-du (a 1).re) (-du (a 1).im)) 0=bs (a 0):=by simp[gO,bs];ring
  exact c▸d (a 0)
 have c:(a+gO (-du (a 0).re) (-du (a 0).im) (-du (a 1).re) (-du (a 1).im)) 1=bs (a 1):=by simp[gO,bs];ring
 exact c▸d (a 1)
lemma DD:∃b l:Z,0<b/\0<l/\∀h c:C,l*‖c‖^2<=BB b h c:=by
 set d:ib (C×C):=dw (0:C) 1×ˢMetric.sphere (0:C) 1 with R;have q:kf d:=(et _ _).prod<|isCompact_sphere _ _;have D:∀a∈d,a.2≠0:=λa e f=>by have:=sL.1 e.2;rw[f,E6]at this;exact By this
 obtain⟨k,E⟩:=q.exists_bound_of_continuousOn (ok 0).continuousOn;have x:∃m:Z,0< m/\∀a∈d,BB 0 a.1 a.2<=0->m<=‖a.2 0‖^2:=by
  have F:kf<|d∩{a|BB 0 a.1 a.2<=0}:=q.inter_right<|J_ (ok 0) ak;rcases(d∩{a|BB 0 a.1 a.2<=0}).eq_empty_or_nonempty with f|f;.exact⟨1,pF,λa e r=>v2 (f▸(⟨e,r⟩:a∈d∩{a|BB 0 a.1 a.2<=0}))<|notMem_empty a⟩
  have G:ai λa:C×C=>‖a.2 0‖^2:=((ga 0).comp cV).norm.pow 2;obtain⟨g,n,s⟩:=F.exists_isMinOn f G.continuousOn;refine⟨‖g.2 0‖^2,?_,λa e r=>s ⟨e,r⟩⟩;have:g.2 0≠0:=λI=>v2 n.2<|jn.2<|Fp 0 _ _ I<|D _ n.1;positivity
 obtain⟨m,x,J⟩:=x;have T:0<=|k|:=fB k;set b:=(|k|+1)/m with K;have u:0<b:=by positivity
 have L:∀a∈d,0<BB b a.1 a.2:=λa e=>by
  rw[GB];by_cases f:BB 0 a.1 a.2<=0
  .have y:=(sy.1<|(km _).symm.trans_le<|(E a e).trans<|kw k).1;have v:|k|+1<=b*‖a.2 0‖^2:=by
    calc|k|+1=b*m:=by rw[K];field_simp
     _<=_:=cA (J a e f) u.le
   linarith
  have:=fZ u.le<|de ‖a.2 0‖;linarith[jn.1 f]
 have M:d.Nonempty:=by obtain⟨c,p⟩:=exists_norm_eq C (pG (α:=Z));exact⟨(0,c),qR pG,sL.2 p⟩
 obtain⟨g,n,s⟩:=q.exists_isMinOn M (ok b).continuousOn;refine⟨b,BB b g.1 g.2,u,L _ n,λh c=>?_⟩;by_cases p:c=0;.have:=Ak b h 0 0;rw[p,E6];simp only[wO]at this;rw[this];simp
 obtain⟨l,z,A,B,N⟩:=z5 h;have Q:0<‖c‖:=zz.2 p;have y:‖(‖c‖⁻¹:Z)•c‖=1:=by rw[EU,I9,norm_norm,zt Q.ne']
 have v:BB b g.1 g.2<=BB b (h+gO l z A B) ((‖c‖⁻¹:Z)•c):=s<|show(h+gO l z A B,(‖c‖⁻¹:Z)•c)∈d from⟨N,sL.2 y⟩;rw[AU,Ak,JM,inv_mul_eq_div,xQ<|by positivity]at v;exact v
def bb(z:S):Z:=(1-fb ((4096*‖z‖^2-1)/3))*‖z‖
lemma As{z:S}(h:‖z‖<=1/64):bb z=‖z‖:=by rw[bb,dW<|by nlinarith[b5 z],fJ,fW]
lemma Ch{z:S}(h:1/32<=‖z‖):bb z=0:=by rw[bb,dp<|by nlinarith[b5 z],fL,iS]
lemma FL(z:S):bb (-z)=bb z:=by rw[bb,bb,Jj]
lemma wZ:aG Z ∞ λz:S=>1-fb ((4096*‖z‖^2-1)/3):=az.sub<|dt.comp<|((az.mul<|jf Z).sub az).div_const _
lemma xs{z:S}(h:z≠0):ao Z ∞ bb z:=wZ.contDiffAt.mul<|BO Z h
lemma GS:aG Z ∞ λa:S=>bb<|a^2:=by
 have h:(λa:S=>bb<|a^2)=λa=>(1-fb ((4096*‖a^2‖^2-1)/3))*‖a‖^2:=dB λa=>by rw[bb,wa]
 rw[h];exact(wZ.comp<|dy.pow 2).mul<|jf Z
def ze:H 4->S:=![1/16,-(1/16),t/16,-(t/16)]
lemma AI(a:H 4):‖ze a‖=1/16:=by fin_cases a<;>simp[ze]
lemma F7{a b:H 4}(h:a≠b):1/16<=‖ze a-ze b‖:=by
 have e:=bQ<|ze a-ze b;have f:=bn<|ze a-ze b;have g:1/16<=|(ze a-ze b).re|\/1/16<=|(ze a-ze b).im|:=by fin_cases a<;>fin_cases b<;>first|exact v2 d' h|(simp[ze];done)|(simp[ze];norm_num)
 rcases g with k|k;exacts[k.trans e,k.trans f]
lemma kd(z:S):lv z=0↔∃b,z=ze b:=by
 rw[jI];have d:((1/256:Z):S)=(1/16)^2:=by norm_num
 have e:-((1/256:Z):S)=(t/16)^2:=by rw[JJ,t9];norm_num
 rw[e,d,ij,ij];constructor;.rintro((h|h)|(h|h));exacts[⟨0,h⟩,⟨1,h⟩,⟨2,h⟩,⟨3,h⟩]
 rintro⟨b,rfl⟩;fin_cases b;exacts[gy (gy d'),gy (gx d'),gx (gy d'),gx (gx d')]
def mL(z:S):Z:=∑b,bb (z-ze b)
lemma yM{z:S}{b:H 4}(h:‖z-ze b‖<1/32):mL z=bb (z-ze b):=by refine lx b (λc _ d=>Ch ?_) (by simp);have g:=F7 d;have e:=Gt (z-ze b)<|z-ze c;rw[sub_sub_sub_cancel_left]at e;linarith
lemma qE{z:S}(h:3/32<=‖z‖):mL z=0:=fX λb _=>Ch (by have:=norm_sub_norm_le z<|ze b;rw[AI]at this;linarith)
lemma EG(z:S):mL (-z)=mL z:=by
 have a:∀b:S,bb (-z-b)=bb (z+b):=λb=>by rw[<-FL];congr 1;ring
 simp only[mL,ly,a,ze,Iw];simp only[<-qV,De];ring
lemma m8{z:S}(h:lv z≠0):ao Z ∞ mL z:=by refine ao.sum λc _=>?_;have b:z-ze c≠0:=λb=>h<|(kd z).2 ⟨c,fo.1 b⟩;exact bx z (xs b)<|sK.sub bI
def bp:S->Z:=gs mL
lemma Ck(z:S)(m n:P):bp (z+m+n*t)=bp z:=jb mL z m n
lemma lC(z:S):bp=ᶠ[𝓝 z]λu=>mL<|u-du z.re-du z.im*t:=ob (c:=0) (λu h=>qE<|lK (by norm_num) h) z
lemma rF{z:S}(h:sT z≠0):ao Z ∞ bp z:=by refine jt ?_<|lC z;exact bx (g:=mL) z (m8 h)<|(sK.sub bI).sub bI
lemma DZ{b:Z}(f:b=1\/b=-1)(a:S):bp (Rp b a)=bp a:=by
 have g:∀d:S,3/8<=‖d‖->mL d=0:=λd c=>qE<|lK (by norm_num) c;obtain⟨h,k⟩:=oc b (fd a).1 (fd a).2;have l:mL (bs a+dR b (bs a))=mL (bs a):=by
  by_cases c:‖bs a‖<=1/4;.rw[l4 f c,EG]
  have e:3/32<=‖bs a‖:=lK (by norm_num) (jn.1 c).le;rw[qE e,qE<|by rw[ng];exact e]
 rw[nU,bp,jb,jk g h k,l];rfl
lemma At{a:S}(e:sT a=0):∀ᶠb in 𝓝 a,bp b=bb (b-a):=by
 obtain⟨c,f⟩:=(kd<|bs a).1 e;filter_upwards[lC a,eM a (ε:=1/32) (by norm_num)]with b g h;have d:b-du a.re-du a.im*t-ze c=b-a:=by rw[<-f,bs];ring
 have k:‖b-du a.re-du a.im*t-ze c‖<1/32:=by rw[d];exact gX.1 h
 rw[g,yM k,d]
lemma lq.aO{a:S->S}(b:lq a):aG Z ∞ a:=by
 rcases b with rfl|⟨p,rfl⟩;.exact dy
 exact az.add<|dy.pow 2
lemma eG{c:S->S}(f:lq c){d:S}(h:sT (c d)=0->d=0/\∃b,c=λa=>b+a^2):ao Z ∞ (λa=>bp<|c a) d:=by
 by_cases e:sT (c d)=0
 .obtain⟨rfl,b,rfl⟩:=h e;have k:sT b=0:=by simpa using e
  have l:bk (λa:S=>b+a^2) 0:=(ak.add<|cZ.pow 2).continuousAt;have m:ja (λa:S=>b+a^2) (𝓝 0)<|𝓝 b:=by simpa[bk]using l
  refine GS.contDiffAt.congr_of_eventuallyEq ?_;filter_upwards[m.eventually (At k)]with a n;rw[n,eg]
 exact bx d (g:=bp) (rF e) f.aO.contDiffAt
def PP(b c:S->S)(u:C):C:=![b (u 0),c (u 1)]
lemma dj{a b:S->S}(c:lq a)(d:lq b):aG Z ∞<|PP a b:=by
 refine lO.2 λe=>?_;fin_cases e;.exact c.aO.comp<|bE Z S 0
 exact d.aO.comp<|bE Z S 1
lemma wr{a b:S->S}(c:lq a)(d:lq b):d8 S<|PP a b:=by
 refine differentiable_pi.2 λe=>?_;fin_cases e;.exact c.am.comp<|Gy 0
 exact d.am.comp<|Gy 1
def VV(A e:Z)(b c:S->S)(u:C):Z:=UU A (PP b c u)+e*(bp (b<|u 0)+bp (c<|u 1))
open Classical in def Pc(e:ac Sp S):S->S:=if h:e∈eR then h.choose else id
lemma bZ{e:ac Sp S}(h:e∈eR):lq (Pc e)/\∀u∈e.source,hS u=qT (Pc e<|e u)/\(Pc e=id\/‖Pc e (e u)‖<1/4):=by rw[Pc,Ib h];exact h.choose_spec
lemma on(m q:Z){c d:ac Sp S}(n:c∈eR)(p:d∈eR){b:C}(r:b 0∈c.target)(s:b 1∈d.target):ao Z ∞ (VV m q (Pc c)<|Pc d) b:=by obtain⟨e,u⟩:=bZ n;obtain⟨h,v⟩:=bZ p;have x:=eG e<|eI n e (λa k=>(u a k).1) r;have y:=eG h<|eI p h (λa k=>(v a k).1) s;have z:ao Z ∞ (λa:C=>bp<|Pc c<|a 0) b:=bx b (g:=λl=>bp<|Pc c l) (f:=λa:C=>a 0) x (bE Z S 0).contDiffAt;have A:ao Z ∞ (λa:C=>bp<|Pc d<|a 1) b:=bx b (g:=λl=>bp<|Pc d l) (f:=λa:C=>a 1) y (bE Z S 1).contDiffAt;exact((ka m).comp<|dj e h).contDiffAt.add<|bI.mul<|z.add A
open Classical in def Om(b c:Z)(d:ac i C):C->C→L[Z]C→L[Z]Z:=if a:∃e∈eR,∃f∈eR,d=bG aJ e f then dd (aN<|VV b c (Pc a.choose)<|Pc a.choose_spec.2.choose)else 0
lemma lY(e f:Z){b:ac i C}(g:b∈tk aJ):∃c∈eR,∃d∈eR,b=bG aJ c d/\Om e f b=dd (aN<|VV e f (Pc c)<|Pc d):=by have a:∃c∈eR,∃d∈eR,b=bG aJ c d:=g;refine⟨a.choose,a.choose_spec.1,a.choose_spec.2.choose,a.choose_spec.2.choose_spec.1,a.choose_spec.2.choose_spec.2,?_⟩;rw[Om,Ib a]
lemma BS(d e:Z){a:ac i C}(k:a∈tk aJ){f:C}(l:f∈a.target):∃(g:C->C→L[Z]Z)(b:ib C),bF b/\f∈b/\be Z ∞ g b/\∀c∈b,Om d e a c=dd g c:=by obtain⟨r,m,s,n,p,q⟩:=lY d e k;refine⟨_,a.target,a.open_target,l,λc h=>?_,λc _=>by rw[q]⟩;rw[p]at h;have:=d6.1 h;exact(f6<|on d e m n this.1 this.2).contDiffWithinAt
lemma FA(A b:Z){c:ac i C}(h:c∈tk aJ){z:C}(g:z∈c.target)(u v:C):Om A b c z (t•u) (t•v)=Om A b c z u v:=by obtain⟨p,k,q,l,m,n⟩:=lY A b h;rw[m]at g;have:=d6.1 g;rw[n,<-fg,<-fg];exact nh ((on A b k l this.1 this.2).of_le fH) u v
def ju(f:S->Z)(z:S):Z:=w Z (w Z f) z 1 1+w Z (w Z f) z t t
lemma DJ(B:S→L[Z]S→L[Z]Z)(a:S):B a a+B (t*a) (t*a)=(B 1 1+B t t)*‖a‖^2:=by
 have c:a=a.re•(1:S)+a.im•t:=by apply e9<;>simp
 have d:t*a=(-a.im)•(1:S)+a.re•t:=by apply e9<;>simp
 have e:‖a‖^2=a.re*a.re+a.im*a.im:=by rw[<-f_,fj]
 rw[d,e];conv_lhs=>rw[c]
 simp only[ie,fx,aP,aZ,aW];simp;ring
lemma vz{f:S->Z}(b:H 2){q:C}(e:ao Z ∞ f (q b))(a:C):dd (aN λa:C=>f<|a b) q a (t•a)=ju f (q b)*‖a b‖^2:=by
 let c:C→L[Z]S:=bP (R:=Z) (φ:=λ_:H 2=>S) b;have n:∀a,c a=a b:=λ_=>d';have p:ao Z ∞ (λa:C=>f<|a b) q:=bx q (g:=f) (f:=c) e c.contDiff.contDiffAt;have r:w Z (λa:C=>f<|a b)=ᶠ[𝓝 q]λd=>(w Z f<|c d).comp c:=by have s:∀ᶠd in 𝓝 q,ao Z 2 f (c d):=c.continuous.continuousAt.eventually ((e.of_le fH).eventually<|by simp);filter_upwards[s]with d u;exact(dr d (g:=f) (f:=c) (u.differentiableAt<|by simp).hasFDerivAt c.hasFDerivAt).fderiv
 have v:a8 (w Z f) (w Z (w Z f)<|c q)<|c q:=((e.fderiv_right (m:=1) kP).differentiableAt<|by simp).hasFDerivAt;have l:∀h k,w Z (w Z λa:C=>f<|a b) q h k=w Z (w Z f) (q b) (h b) (k b):=λh k=>by have x:=(dr q (g:=w Z f) (f:=c) v c.hasFDerivAt).clm_comp<|gi (𝕜:=Z) c q;have y:=(x.congr_of_eventuallyEq r).fderiv;rw[y];simp[n]
 rw[pO<|p.of_le fH,l,l,fg,fg];have z:(t•t•a) b=-(a b):=by rw[tZ,mz];simp
 rw[z,pB,De,v_,di,aW];exact DJ _ _
lemma Cy(z:S):ju (λa:S=>‖a‖^2) z=4:=by
 let c:S→L[Z]S→L[Z]Z:=(2:Z)•(av.smulRight av+au.smulRight au);have d:w Z (λa:S=>‖a‖^2)=c:=by
  funext z;have e:(λa:S=>‖a‖^2)=λa=>av a*av a+au a*au a:=dB λa=>by rw[<-f_,fj];rfl
  have f:=(av.hasFDerivAt (x:=z)).mul (av.hasFDerivAt (x:=z))|>.add ((au.hasFDerivAt (x:=z)).mul<|au.hasFDerivAt (x:=z));rw[(f.congr_of_eventuallyEq<|aw λa=>fN e a).fderiv];ext u<;>simp[c]<;>ring
 rw[ju,d,c.fderiv];simp[c];norm_num
lemma tD{f g:S->Z}{z:S}(h:f=ᶠ[𝓝 z]g):ju f z=ju g z:=by have e:w Z f=ᶠ[𝓝 z]w Z g:=h.fderiv;rw[ju,ju,e.fderiv_eq]
lemma qx{d e:S->S}(h:d8 S d)(k:d8 S e)(z:C):∃L:C→L[S]C,a8 (PP d e) L z/\∀u,L u=![dU d (z 0)*u 0,dU e (z 1)*u 1]:=by
 let L:C→L[S]C:=lo λc=>![dU d (z 0),dU e (z 1)] c•bP c;refine⟨L,?_,λu=>by funext c;fin_cases c<;>rfl⟩;refine p6.2 λc=>?_;fin_cases c;.exact kz (h₂:=d) (f:=λu:C=>u 0) z (h<|z 0).hasDerivAt<|lk 0 z
 exact kz (h₂:=e) (f:=λu:C=>u 1) z (k<|z 1).hasDerivAt<|lk 1 z
lemma jO{b c:S->S}(e:d8 S b)(f:d8 S c)(a d:C):w Z (PP b c) a d=![dU b (a 0)*d 0,dU c (a 1)*d 1]:=by obtain⟨k,g,h⟩:=qx e f a;rw[(g.restrictScalars Z).fderiv,<-h];rfl
lemma BT{a b:S->S}(c:d8 S a)(d:d8 S b):aG Z ∞<|PP a b:=by
 refine lO.2 λe=>?_;fin_cases e;.exact(c.contDiff.restrict_scalars Z).comp<|bE Z S 0
 exact(d.contDiff.restrict_scalars Z).comp<|bE Z S 1
lemma Ep{a b:S->S}(c:d8 S a)(d:d8 S b):d8 S<|PP a b:=λz=>(qx c d z).choose_spec.1.differentiableAt
lemma uV{f:S->Z}{φ:S->S}{z:S}(a:d8 S φ)(d:ao Z ∞ f (φ z)):ju (λe=>f<|φ e) z=ju f (φ z)*‖dU φ z‖^2:=by
 have k:ao Z ∞ φ z:=(a.contDiff.restrict_scalars Z).contDiffAt;have b:d8 S (id:S->S):=lj;have l:ao Z ∞ (λu:C=>f<|u 0)<|PP φ id ![z,0]:=bx (PP φ id ![z,0]) (g:=f) (f:=λu:C=>u 0) d (bE Z S 0).contDiffAt;have m:=vz (f:=λe=>f<|φ e) 0 (q:=![z,0]) (d.comp z k) ![1,0];have h:=lS (φ:=PP φ id) (F:=λu:C=>f<|u 0) (x:=![z,0]) (aw λy=>Ep a b y) (BT a b).contDiffAt l ![1,0]<|t•![1,0];have p:w Z (PP φ id) ![z,0] (t•![1,0])=t•w Z (PP φ id) ![z,0] ![1,0]:=by rw[jO a b,jO a b];funext r;fin_cases r<;>simp[og]
 rw[p,vz (f:=f) 0 d,jO a b]at h;have s:=m.symm.trans h;simpa[PP]using s
lemma vH{b:S}(g:b≠0):0<=ju (λc:S=>‖c‖) b:=by
 obtain⟨a,d⟩:=j6 b Fk;have h:a≠0:=λk=>g (by rw[<-d,k];simp);have e:=uV (f:=λc:S=>‖c‖) (φ:=λa:S=>a^2) (z:=a) (lj.pow 2) (BO Z<|by rw[d];exact g);have l:(λa:S=>‖a^2‖)=λa=>‖a‖^2:=dB λa=>wa _ _;simp only[l,d]at e;rw[Cy]at e;have m:dU (λa:S=>a^2) a=2*a:=by simp
 rw[m]at e;have n:0<‖2*a‖^2:=by have:=zz.2<|gj dA h;positivity
 by_contra p;have:=mul_neg_of_neg_of_pos (jn.1 p) n;linarith
lemma uW{f:S->Z}{z:S}(d:ao Z ∞ f z):bk (ju f) z:=by have h:=((d.fderiv_right (m:=∞)<|by simp).fderiv_right (m:=0)<|by simp).continuousAt;exact((h.clm_apply db).clm_apply db).add<|(h.clm_apply db).clm_apply db
lemma AC{f:S->Z}{c b:S}(e:ao Z ∞ f (b-c)):ju (λu=>f<|u-c) b=ju f (b-c):=by
 have h:=uV (φ:=λu=>u-c) (z:=b) (lj.sub_const c) e;have g:dU (λu:S=>u-c) b=1:=by simp
 rw[h,g];simp
lemma F0:∃d:Z,0<=d/\∀a,sT a≠0->-d<=ju bp a:=by
 set h:ib S:=dw (0:S) 1∩{k|∀b,1/64<=‖k-ze b‖}with E;have p:kf h:=(et _ _).inter_right (by rw[setOf_forall];exact isClosed_iInter λb=>J_ ak (cZ.sub ak).norm);have q:eN (ju mL) h:=λk r=>(uW<|m8 λf=>by obtain⟨b,e⟩:=(kd k).1 f;have:=r.2 b;rw[e,fL,E6]at this;norm_num at this).continuousWithinAt;obtain⟨d,s⟩:=p.exists_bound_of_continuousOn q;refine⟨|d|,fB d,λa u=>?_⟩;have l:lv (bs a)≠0:=u;have v:ju bp a=ju mL (bs a):=by
  have x:(λc=>mL<|c-du a.re-du a.im*t)=λc=>mL<|c-((du a.re:S)+du a.im*t):=dB λc=>by rw[sub_sub]
  have m:a-((du a.re:S)+du a.im*t)=bs a:=by rw[bs];ring
  rw[tD<|lC a,x,AC<|by rw[m];exact m8 l,m]
 rw[v];by_cases e:∃b,‖bs a-ze b‖<1/64
 .obtain⟨b,e⟩:=e;have n:bs a-ze b≠0:=λf=>l<|(kd _).2 ⟨b,fo.1 f⟩;have y:mL=ᶠ[𝓝 (bs a)]λc=>(λz:S=>‖z‖)<|c-ze b:=by have A:bF {c:S|‖c-ze b‖<1/64}:=go (cZ.sub ak).norm ak;filter_upwards[A.mem_nhds e]with c g;have g:‖c-ze b‖<1/64:=g;rw[yM<|g.trans<|by norm_num,As g.le]
  rw[tD y,AC<|BO Z n];have:=vH n;linarith[fB d]
 have B:bs a∈h:=by refine⟨?_,λb=>Jk.1 λf=>e ⟨b,f⟩⟩;rw[nw];have:=fd a;linarith[xS (bs a)]
 have D:=(sy.1<|(km _).symm.trans_le<|(s _ B).trans<|kw d).1;exact D
lemma n5{a:ac Sp S}{d:S->S}(r:lq d)(g:∀n∈a.source,hS n=qT (d<|a n)){c:S}(e:c∈a.target)(u:sT (d c)≠0):dU d c≠0:=by
 rcases r with rfl|⟨h,rfl⟩;.simp
 have v:dU (λb:S=>h+b^2) c=2*c:=by simp
 rw[v];refine gj dA λx=>?_;subst x;have y:=a.map_target e;have z:(a.symm 0).1.2≠0:=λA=>by have f:(a.symm 0).1.2^2=dV sT (hS<|a.symm 0):=(a.symm 0).2;rw[g _ y,a.right_inv e,cQ gb,A]at f;exact u (by rw[<-f];simp)
 obtain⟨k,B,p⟩:=nj _ z;have D:bk a.symm 0:=a.continuousAt_symm e;have E:ja (λb:S=>-b) (𝓝 0)<|𝓝 0:=by simpa using(continuous_neg (G:=S)).tendsto 0
 have F:∀ᶠb in 𝓝 (0:S),b∈a.target:=a.open_target.mem_nhds e;have q:∀ᶠb in 𝓝 (0:S),b∈a.target/\a.symm b∈k.source:=F.and<|D.preimage_mem_nhds<|k.open_source.mem_nhds B;have I:=(q.and<|E.eventually q).filter_mono<|q8 (s:={(0:S)}ᶜ);obtain⟨b,⟨⟨l,J⟩,m,K⟩,L⟩:=(I.and xd).exists;have f:hS (a.symm b)=hS (a.symm<|-b):=by rw[g _<|a.map_target l,g _<|a.map_target m,a.right_inv l,a.right_inv m];change qT (h+b^2)=qT (h+(-b)^2);rw[Kj]
 have M:a.symm b=a.symm (-b):=k.injOn J K (by rw[p,p];exact f);have N:b=-b:=a.symm.injOn l m M;exact L<|J6.1 N
lemma AB{b:Z}(F:0<=b)(r:∀d,sT d≠0->-b<=ju bp d){c:Z}(G:0<c){g:ac Sp S}(n:g∈eR){d:S}(p:d∈g.target):0<c/(4*(b+1))*ju (λa=>bp<|Pc g a) d+c/2*‖dU (Pc g) d‖^2:=by
 obtain⟨l,s⟩:=bZ n;set m:=Pc g;have q:=λu v=>(s u v).1;have x:0<c/(4*(b+1)):=by positivity
 by_cases e:sT (m d)=0
 .obtain⟨rfl,f,y⟩:=eI n l q p e;rw[y]at e⊢;have z:sT f=0:=by simpa using e
  have A:ai λa:S=>f+a^2:=ak.add<|cZ.pow 2;have B:ja (λa:S=>f+a^2) (𝓝 0)<|𝓝 f:=by simpa using A.tendsto 0
  have h:(λa:S=>bp<|f+a^2)=ᶠ[𝓝 0]λa=>‖a‖^2:=by filter_upwards[B.eventually (At z),eM (0:S) (ε:=1/8) (by norm_num)]with a h k;have k:=zA.1 k;rw[h,eg,As<|by rw[wa];nlinarith[b5 a],wa]
  rw[tD h,Cy];have:0<=c/2*‖dU (λa:S=>f+a^2) 0‖^2:=by positivity
  linarith
 have h:=zz.2<|n5 l q p e;rw[uV l.am<|rF e];have k:c/(4*(b+1))*(-b)<=c/(4*(b+1))*ju bp (m d):=cA (r _ e) x.le;have D:-(c/4)<=c/(4*(b+1))*(-b):=by
  have:c/(4*(b+1))*(b+1)=c/4:=by field_simp
  nlinarith
 have E:0<‖dU m d‖^2:=by positivity
 nlinarith[gW (D.trans k) E.le]
lemma tx{F G:C->Z}{z:C}(h:F=ᶠ[𝓝 z]G):dd (aN F) z=dd (aN G) z:=by refine uS ?_;filter_upwards[h.fderiv (𝕜:=Z)]with y e;rw[aN,aN,e]
lemma yU{F:C->Z}{z:C}(h:∀ᶠy in 𝓝 z,F y=0):dd (aN F) z=0:=by
 have e:F=ᶠ[𝓝 z]λy=>(0:C→L[Z]Z) y+0:=h.mono λy f=>by rw[f];simp
 rw[tx e,Bd]
lemma zZ(A:Z)(q:C)(m n k l:P):dd (aN<|UU A) (q+gO m n k l)=dd (aN<|UU A) q:=by have c:∀q,dd (aN<|UU A) q=dd (aN<|HH A) q+dd (aN<|QQ∘c6) q:=λq=>kX (iE A).contDiffAt hZ.contDiffAt;rw[c,c,pg];congr 1;ext u v;rw[tu,tu]
def pj(a:H 2):C→L[S]C:=lo λ_=>bP a
lemma Cq{f:S->Z}{c:C->C}{b:C}(a:H 2)(k:ao Z ∞ c b)(r:∀ᶠe in 𝓝 b,aT S (λe=>c e a) e)(s:ao Z ∞ f (c b a))(d h:C):dd (aN λd:C=>f<|d a) (c b) (w Z c b d) (w Z c b h)=dd (aN λe=>f<|c e a) b d h:=by have l:aG Z ∞<|pj a:=(pj a).contDiff.restrict_scalars Z;have m:∀e,a8 (𝕜:=Z) (pj a) ((pj a).restrictScalars Z) e:=λe=>(pj a).hasFDerivAt.restrictScalars Z;have n:ao Z ∞ (λd:C=>f<|d a)<|pj a<|c b:=bx (pj a<|c b) (g:=f) (f:=λd:C=>d a) s (bE Z S a).contDiffAt;have p:=lS (φ:=pj a) (F:=λd:C=>f<|d a) (x:=c b) (aw λu=>(pj a).differentiableAt) l.contDiffAt n (w Z c b d)<|w Z c b h;have q:=lS (φ:=λe=>pj a<|c e) (F:=λd:C=>f<|d a) (x:=b) (r.mono λu v=>G'.2 λz=>v) (l.contDiffAt.comp b k) n d h;have y:w Z (λe=>pj a<|c e) b=((pj a).restrictScalars Z).comp (w Z c b):=(dr b (g:=pj a) (f:=c) (m _) (k.differentiableAt<|by simp).hasFDerivAt).fderiv;rw[(m _).fderiv]at p;rw[y]at q;exact p.trans q.symm
def Bc(f Q:S->S)(c:C->C)(z:C)(a:H 2):Prop:=(∀ᶠx in 𝓝 z,aT S (λx=>c x a) x/\bp (Q<|c x a)=bp (f<|x a))\/((∀ᶠe in 𝓝 (c z a),bp (Q e)=0)/\∀ᶠe in 𝓝 (z a),bp (f e)=0)
lemma Bc.AV{n e:S->S}{c:C->C}{a:C}{d:H 2}(g:Bc n e c a d)(h:Z)(s:ao Z ∞ c a)(u:ao Z ∞ (λk=>bp<|e k) (c a d))(b p:C):dd (aN λb:C=>h*bp (e<|b d)) (c a) (w Z c a b) (w Z c a p)=dd (aN λb:C=>h*bp (n<|b d)) a b p:=by
 rcases g with g|⟨v,x⟩;.rw[Cq (f:=λk=>h*bp (e k)) d s (g.mono λy l=>l.1)<|bI.mul u];rw[tx<|g.mono λy l=>by rw[l.2]]
 have q:∀r:C,bk (λb:C=>b d) r:=λr=>(ga d).continuousAt;rw[yU<|((q<|c a).eventually v).mono λz m=>by rw[m,fI],yU<|((q a).eventually x).mono λz m=>by rw[m,fI]];rfl
lemma FO(h e:Z){b c:S->S}(m:lq b)(n:lq c){d:C}(r:ao Z ∞ (λk=>bp<|b k) (d 0))(s:ao Z ∞ (λk=>bp<|c k) (d 1))(a l:C):dd (aN<|VV h e b c) d a l=dd (aN<|UU h) (PP b c d) (w Z (PP b c) d a) (w Z (PP b c) d l)+(dd (aN λa:C=>e*bp (b<|a 0)) d a l+dd (aN λa:C=>e*bp (c<|a 1)) d a l):=by
 have p:ao Z ∞ (λa:C=>e*bp (b<|a 0)) d:=bI.mul<|bx d (g:=λk=>bp<|b k) (f:=λa:C=>a 0) r (bE Z S 0).contDiffAt;have q:ao Z ∞ (λa:C=>e*bp (c<|a 1)) d:=bI.mul<|bx d (g:=λk=>bp<|c k) (f:=λa:C=>a 1) s (bE Z S 1).contDiffAt;have u:ao Z ∞ (UU h∘PP b c) d:=((ka h).comp<|dj m n).contDiffAt;have v:VV h e b c=λa=>(UU h∘PP b c) a+(e*bp (b<|a 0)+e*bp (c<|a 1)):=dB λa=>by rw[VV,CU];rfl
 rw[v,kX u<|p.add q,kX p q];simp only[aP];rw[lS (aw λx=>wr m n x) (dj m n).contDiffAt (ka h).contDiffAt]
lemma Hc{h p:Z}{d e b c:S->S}(A:lq d)(B:lq e)(u:lq b)(v:lq c){φ Φ:C->C}{a:C}(s:ao Z ∞ φ a)(D:ao Z ∞ (λf=>bp<|d f) (a 0))(E:ao Z ∞ (λf=>bp<|e f) (a 1))(x:ao Z ∞ (λf=>bp<|b f) (φ a 0))(y:ao Z ∞ (λf=>bp<|c f) (φ a 1)){m n k l:P}(z:∀ᶠg in 𝓝 a,PP b c (φ g)=Φ g+gO m n k l)(F:∀q r,dd (aN<|UU h) (Φ a) (w Z Φ a q) (w Z Φ a r)=dd (aN<|UU h) (PP d e a) (w Z (PP d e) a q) (w Z (PP d e) a r))(G:Bc d b φ a 0)(I:Bc e c φ a 1)(q r:C):dd (aN<|VV h p b c) (φ a) (w Z φ a q) (w Z φ a r)=dd (aN<|VV h p d e) a q r:=by
 have J:w Z Φ a=(w Z (PP b c)<|φ a).comp (w Z φ a):=by
  have K:a8 (PP b c∘φ) ((w Z (PP b c)<|φ a).comp<|w Z φ a) a:=dr a (((dj u v).differentiable<|by simp) _).hasFDerivAt (s.differentiableAt<|by simp).hasFDerivAt;have L:Φ=ᶠ[𝓝 a]λg=>(PP b c∘φ) g-gO m n k l:=z.mono λg M=>by change Φ g=PP b c (φ g)-gO m n k l;rw[M,Gz]
  exact((K.sub_const _).congr_of_eventuallyEq L).fderiv
 rw[FO h p u v x y,FO h p A B D E,G.AV p s x,I.AV p s y,<-F,z.self_of_nhds,zZ,J];rfl
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff
def ar(u v:S):Z:=u.re*v.im-u.im*v.re
lemma wt{x:S}(h:‖x‖<1/2)(d:Z):Rp d=ᶠ[𝓝 x]λz=>z+dR d z:=by have f:bF {z:S|‖z‖<1/2}:=go mJ ak;filter_upwards[f.mem_nhds h]with z b;have b:‖z‖<1/2:=b;rw[Rp,jk (λ_ h=>mn d h) ((bQ z).trans b.le)<|(bn z).trans b.le]
lemma Eu{b:S}(m:‖b‖<1/2)(e:Z)(h k:S):ar (w Z (Rp e) b h) (w Z (Rp e) b k)=ar h k:=by
 let d:Z->Z:=λn=>eK*e*(1-fb ((64*n-4)/5));have p:aG Z ∞ d:=az.mul<|az.sub<|dt.comp<|((az.mul dy).sub az).div_const _;obtain⟨l,q⟩:∃l,bY d l (b.re*b.re+b.im*b.im):=⟨_,((p.differentiable<|by simp) _).hasDerivAt⟩;have r:a8 (λa:S=>a.re*a.re+a.im*a.im) _ b:=((av.hasFDerivAt (x:=b)).mul<|av.hasFDerivAt (x:=b)).add<|(au.hasFDerivAt (x:=b)).mul<|au.hasFDerivAt (x:=b);have s:a8 (λa:S=>d<|a.re*a.re+a.im*a.im) _ b:=kz (h₂:=d) (f:=λa:S=>a.re*a.re+a.im*a.im) b q r;have u:a8 (λa:S=>((d (a.re*a.re+a.im*a.im):Z):S)) _ b:=dr b (g:=IA) (f:=λa:S=>d<|a.re*a.re+a.im*a.im) dv.hasFDerivAt s;have v:=(u.mul_const t).cexp.mul<|lI (𝕜:=Z) b;have y:Rp e=ᶠ[𝓝 b]λa=>bK (((d (a.re*a.re+a.im*a.im):Z):S)*t)*id a:=by
  filter_upwards[wt m e]with a z;have A:‖a‖^2=a.re*a.re+a.im*a.im:=by rw[<-f_,fj]
  rw[z,dR,n6,A];simp only[d,id];ring
 rw[(v.congr_of_eventuallyEq y).fderiv];set c:=d (b.re*b.re+b.im*b.im);have B:(bK<|(c:S)*t).re=k7 c:=Bz c;have D:(bK<|(c:S)*t).im=kn c:=BA c;have E:=ow c;generalize bK ((c:S)*t)=F at*;simp[ar,B,D];generalize k7 c=G at*;generalize kn c=I at*;linear_combination(h.re*k.im-h.im*k.re)*E
def ps(b:Z)(p:C):C:=![Rp b (p 0),p 1]
lemma pt(a:Z):aG Z ∞<|ps a:=by
 refine lO.2 λb=>?_;fin_cases b;.exact(lr a).comp<|bE Z S 0
 exact bE Z S 1
lemma vP(c:Z)(b a:C):w Z (ps c) b a=![w Z (Rp c) (b 0) (a 0),a 1]:=by
 have e:=((pt c).differentiable (by simp) b).hasFDerivAt;have h:a8 (λa:C=>a 0) (bP (R:=Z) (φ:=λ_:H 2=>S) 0) b:=lk 0 b;have k:a8 (λa:C=>a 1) (bP (R:=Z) (φ:=λ_:H 2=>S) 1) b:=lk 1 b;have l:a8 (λa:C=>Rp c<|a 0) _ b:=dr b (g:=Rp c) (f:=λa:C=>a 0) (((lr c).differentiable<|by simp)<|b 0).hasFDerivAt h;have m:=(p6.1 e 0).unique l;have n:=(p6.1 e 1).unique k;funext p;fin_cases p;.exact aE (λd:C→L[Z]S=>d a) m
 exact aE (λd:C→L[Z]S=>d a) n
def Te(a:Z)(q:C):C:=Ph<|ps a<|c6 q
lemma p8(a:Z):aG Z ∞<|Te a:=gA.comp<|(pt a).comp gE
lemma jS(q:C):c6 q 0=q 0:=by conv_rhs=>rw[<-jE q,Er]
lemma Ao(a:Z)(q:C):Te a q 0=Rp a (q 0):=by change Rp a (c6 q 0)=_;rw[jS]
lemma B9(b:Z)(q:C):Te b q 1=iF (XX<|Rp b<|q 0) (c6 q 1):=by change iF (XX<|Rp b<|c6 q 0) (c6 q 1)=_;rw[jS]
lemma vt(a:Z)(b:C)(c d e f:P):Te a (b+gO c d e f)=Te a b+gO c d e f:=by
 have g:ps a (c6 b+gO c d e f)=ps a (c6 b)+gO c d e f:=by
  funext h;fin_cases h;.change Rp a (c6 b 0+(c+d*t))=Rp a (c6 b 0)+(c+d*t);rw[<-l9,vs];ring
  rfl
 rw[Te,ur,g,vq,Te]
lemma Ey(c a:Z){q:C}(h:256*‖q 0‖^2<38)(b d:C):dd (aN<|UU c) (Te a q) (w Z (Te a) q b) (w Z (Te a) q d)=dd (aN<|UU c) q b d:=by
 set p:=c6 q with E;have v:Ph p=q:=jE q;have e:p 0=q 0:=jS q;have k:‖q 0‖<1/2:=by nlinarith[b5 (q 0)]
 have x:p∈sO:=by change 256*‖p 0‖^2<38;rw[e];exact h
 have y:ps a p∈sO:=by change 256*‖Rp a (p 0)‖^2<38;rw[e,(wt k a).self_of_nhds,ng];exact h
 have l:a8 c6 (w Z c6 q) q:=(gE.differentiable (by simp) q).hasFDerivAt;have z:a8 (ps a) (w Z (ps a) p) p:=((pt a).differentiable (by simp) p).hasFDerivAt;have m:∀p,a8 Ph (w Z Ph p) p:=λp=>(gA.differentiable (by simp) p).hasFDerivAt;have A:w Z (Te a) q=(w Z Ph<|ps a p).comp ((w Z (ps a) p).comp<|w Z c6 q):=(dr q (g:=Ph) (f:=λq=>ps a<|c6 q) (m _)<|dr q (g:=ps a) (f:=c6) z l).fderiv;have n:∀b,w Z Ph p (w Z c6 q b)=b:=λb=>by have B:(Ph∘c6)=id:=dB λq=>jE q;have r:=(dr q (g:=Ph) (f:=c6) (m _) l).fderiv;rw[B,wS]at r;exact(aE (λc:C→L[Z]C=>c b) r).symm
 have D:=vT c y (w Z (ps a) p<|w Z c6 q b)<|w Z (ps a) p<|w Z c6 q d;have s:=vT c x (w Z c6 q b)<|w Z c6 q d;rw[n,n,v]at s;rw[A,s];refine D.trans ?_;have u:=Eu (by rw[e];exact k:‖p 0‖<1/2) a (w Z c6 q b 0)<|w Z c6 q d 0;rw[vP,vP];simp only[ar]at u;change c*((w Z (Rp a) (p 0)<|w Z c6 q b 0).re*(w Z (Rp a) (p 0)<|w Z c6 q d 0).im-(w Z (Rp a) (p 0)<|w Z c6 q b 0).im*(w Z (Rp a) (p 0)<|w Z c6 q d 0).re)+_=_;rw[u];rfl
lemma Ez(e b:Z)(a m n:C):dd (aN<|UU e) (Te b a) (w Z (Te b) a m) (w Z (Te b) a n)=dd (aN<|UU e) a m n:=by
 by_cases p:256*‖bs (a 0)‖^2<38
 .set h:P:=-du (a 0).re;set k:P:=-du (a 0).im;have v:(a+gO h k 0 0) 0=bs (a 0):=by simp[gO,bs,h,k];ring
  have g:=Ey e b (q:=a+gO h k 0 0) (by rw[v];exact p) m n;have r:w Z (Te b) (a+gO h k 0 0)=w Z (Te b) a:=by have s:(λd=>Te b<|d+gO h k 0 0)=λd=>Te b d+gO h k 0 0:=dB λd=>vt b d _ _ _ _;have l:=aE (λx:C->C=>w Z x a) s;simp only[fderiv_comp_add_right,AR]at l;exact l
  have u:∀a,dd (aN<|UU e) (a+gO h k 0 0)=dd (aN<|UU e) a:=λa=>by have g:∀a,dd (aN<|UU e) a=dd (aN<|HH e) a+dd (aN<|QQ∘c6) a:=λa=>kX (iE e).contDiffAt hZ.contDiffAt;rw[g,g,pg];congr 1;ext m n;rw[tu,tu]
  rwa[vt,r,u,u]at g
 have y:3/8<‖bs (a 0)‖:=by nlinarith[b5 (bs<|a 0),Jk.1 p]
 have s:∀ᶠd in 𝓝 (a 0),Rp b d=d:=by have z:ai λd:S=>d-du (a 0).re-du (a 0).im*t:=(cZ.sub ak).sub ak;filter_upwards[ob (f:=dR b) (c:=0) (λD p=>mn b<|lK (by norm_num) p) (a 0),z.continuousAt.preimage_mem_nhds ((go ak mJ).mem_nhds y)]with d g r;rw[Rp,g,mn b<|uc r,cO]
 have l:Te b=ᶠ[𝓝 a]id:=by
  filter_upwards[(ga (0:H 2)).continuousAt.eventually s]with d A;have g:ps b (c6 d)=c6 d:=by
   funext B;fin_cases B;.change Rp b (c6 d 0)=c6 d 0;rw[jS];exact A
   rfl
  rw[Te,g,jE,id]
 rw[l.fderiv_eq,l.self_of_nhds,wS];rfl
lemma AD{a:S->S}(c:d8 S a){b:S}(h:dU a b≠0):∃d:S->S,ao S ∞ d (a b)/\∀ᶠe in 𝓝 b,d (a e)=e:=by have f:=(c b).hasDerivAt.hasFDerivAt_equiv h;have g:ao S ∞ a b:=c.contDiff.contDiffAt;exact⟨_,g.to_localInverse f<|by simp,(g.hasStrictFDerivAt' f<|by simp).eventually_left_inverse⟩
lemma lt{e:S->S}(q:d8 S e){c d:C->S}{a:C}(r:bk c a)(s:dU e (c a)≠0)(n:∀ᶠb in 𝓝 a,e (c b)=d b):(ao Z ∞ d a->ao Z ∞ c a)/\(ao S ∞ d a->∀ᶠb in 𝓝 a,aT S c b):=by
 obtain⟨h,k,u⟩:=AD q s;have p:c=ᶠ[𝓝 a]λb=>h<|d b:=by filter_upwards[n,r.eventually u]with b v x;rw[<-v,x]
 rw[n.self_of_nhds]at k;constructor;.intro l;exact(bx a (g:=h) (f:=d) (k.restrict_scalars Z) l).congr_of_eventuallyEq p
 intro l;have y:=(bx a (g:=h) (f:=d) k l).congr_of_eventuallyEq p;exact((y.of_le (m:=1)<|by simp).eventually<|by simp).mono λb z=>z.differentiableAt (by simp)
lemma n9{c d:ac Sp S}(m:c∈eR)(n:d∈eR){a:H 2}{e:C}(p:e a∈c.target)(q:c.symm (e a)∈d.source):(∀ᶠb in 𝓝 e,aT S (λb:C=>d<|c.symm<|b a) b)/\ao Z ∞ (λb:C=>d<|c.symm<|b a) e:=by
 have k:e a∈(c.symm.trans d).source:=by rw[aU];exact⟨p,q⟩
 have h:=(c.symm.trans d).open_source;have l:=iL m n;have r:bk (λs:C=>s a) e:=(ga a).continuousAt;constructor;.filter_upwards[r.eventually (h.mem_nhds k)]with b u;exact zB b (g:=d∘c.symm) (f:=λb:C=>b a) (l.differentiableAt<|h.mem_nhds u)<|differentiableAt_apply a b
 have v:ao S ∞ (d∘c.symm)<|e a:=(l.contDiffOn h).contDiffAt<|h.mem_nhds k;exact bx e (g:=d∘c.symm) (f:=λb:C=>b a) (v.restrict_scalars Z) (bE Z S a).contDiffAt
lemma DF(v:Sp):∃e:Z,(e=1\/e=-1)/\∀ᶠu in 𝓝 v,hS (gS u)=RT e (hS u):=by
 have g:ai λv:Sp=>v.1.2:=cV.comp bJ;have k:ai λv:Sp=>v.1.1:=fe.comp bJ;rcases Jx v.1.2.re 0 with h|h|h;.refine⟨-1,gx d',?_⟩;filter_upwards[(dI.comp g).continuousAt.eventually_lt db h]with u d;exact vr (gx d')<|gx (ym<|show¬0<=u.1.2.re from jn.2 d).symm
 .refine⟨1,gy d',?_⟩;have f:dV sT v.1.1≠1:=λf=>rw v.2 f h;filter_upwards[(f7.comp k).continuousAt.eventually_ne f]with u d;change RT (sg u.1.2) u.1.1=RT 1 u.1.1;rcases kO u.1.2 with r|r<;>rw[r];exact(x0 d).symm
 refine⟨1,gy d',?_⟩;filter_upwards[db.eventually_lt (dI.comp g).continuousAt h]with u d;exact vr (gy d')<|gx (yn<|show 0<=u.1.2.re from uc d).symm
lemma Dq{a:Z}(d:a=1\/a=-1){x:S}(h:‖x‖<1/4):Rp a x=-x:=(wt (h.trans<|by norm_num) a).self_of_nhds.trans<|l4 d h.le
def IF:Sp≃ₜSp where
 toFun:=gS
 invFun:=gS
 left_inv:=x7
 right_inv:=x7
 continuous_toFun:=lE
 continuous_invFun:=lE
lemma Ah{b:ac Sp S}(q:b∈eR){d:Sp}(k:gS d∈b.source)(v:d.1.2=0):∃c∈eR,d∈c.source/\∀a,b (gS a)=-t*c a:=by
 obtain⟨x,y,l⟩:=id q;have z:sT (x<|b<|gS d)=0:=by have f:(gS d).1.2^2=dV sT (hS<|gS d):=(gS d).2;rw[(l _ k).1,cQ gb]at f;rw[<-f];change(-d.1.2)^2=0;rw[v];simp
 obtain⟨-,e,rfl⟩:=eI q y (λa m=>(l a m).1) (b.map_source k) z;have A:(λn:S=>e+n^2)≠id:=λf=>by
  have g:=fN f 1;have h:=fN f<|-1;simp only[id_eq]at g h;have:(2:S)=0:=by linear_combination h-g
  exact dA this
 let c:ac Sp S:=IF.toOpenPartialHomeomorph.trans<|b.trans (Homeomorph.mulLeft₀ t S.I_ne_zero).toOpenPartialHomeomorph;have r:∀a,c a=t*b (gS a):=λa=>d';have s:∀a,a∈c.source↔gS a∈b.source:=λa=>by
  simp only[c,aU,lW,a_];constructor;.rintro⟨-,p,-⟩;exact p
  intro p;exact⟨c7 _,p,c7 _⟩
 refine⟨c,⟨λn=>-e+n^2,gx ⟨-e,d'⟩,λa m=>?_⟩,(s d).2 k,λa=>?_⟩
 .obtain⟨f,g⟩:=l _ ((s a).1 m);have g:‖e+b (gS a)^2‖<1/4:=g.resolve_left A;have u:-e+c a^2=-(e+b (gS a)^2):=by rw[r,l8,t9];ring
  refine⟨?_,gx ?_⟩;.have h:hS a=RT (sg (gS a).1.2) (hS<|gS a):=(aE hS<|x7 a).symm;change hS a=qT (-e+c a^2);rw[h,f,iP,u,Dq (kO _) g]
  .change‖-e+c a^2‖<1/4;rw[u,Jj];exact g
 rw[r,<-l5,CY,mz,jr,fW]
lemma vy(a:S)(m n:P):bp (a+(m+n*t))=bp a:=by rw[<-l9,Ck]
lemma Ec(a:S)(m n:P):sT (a+(m+n*t))=sT a:=by rw[<-l9,gb]
lemma Ci{a:S}(h:3/32<‖bs a‖):∀ᶠu in 𝓝 a,bp u=0:=by have c:ai λx:S=>x-du a.re-du a.im*t:=(cZ.sub ak).sub ak;filter_upwards[lC a,c.continuousAt.preimage_mem_nhds ((go ak mJ).mem_nhds h)]with u f g;rw[f,qE<|uc g]
lemma Cj{a:Z}(h:a=1\/a=-1){e:S}(k:∀ᶠb in 𝓝 e,bp b=0)(c d:P):∀ᶠb in 𝓝 (Rp a e+(c+d*t)),bp b=0:=by
 have l:-a=1\/ -a=-1:=by rcases h with f|f<;>rw[f]<;>simp
 have m:ai λb:S=>Rp (-a)<|b-(c+d*t):=(lr<|-a).continuous.comp<|cZ.sub ak;have n:ja (λb:S=>Rp (-a)<|b-(c+d*t)) (𝓝<|Rp a e+(c+d*t))<|𝓝 e:=by have:=m.tendsto<|Rp a e+(c+d*t);simp only[Gz,BZ]at this;exact this
 filter_upwards[n.eventually k]with b g;rw[DZ l]at g;rw[<-g,<-vy (b-(c+d*t)) c d,Dj]
lemma Ev{b:Z}(g:b=1\/b=-1){a:S}(h:‖bs a‖<1/4):∃r,Rp b=ᶠ[𝓝 a]λy=>r-y:=by have l:ai λx:S=>x-du a.re-du a.im*t:=(cZ.sub ak).sub ak;refine⟨2*(du a.re+du a.im*t),?_⟩;filter_upwards[ob (f:=dR b) (c:=0) (λz h=>mn b<|lK (by norm_num) h) a,l.continuousAt.preimage_mem_nhds ((go mJ ak).mem_nhds h)]with x m n;have p:=l4 g<|uc n;rw[Rp,m];linear_combination p
lemma GT{b c:ac Sp S}(D:b∈eR)(E:c∈eR){d:C}(h:d 0∈b.target)(v:gS (b.symm<|d 0)∈c.source){k:Z}(l:k=1\/k=-1){m n:P}(e:∀ᶠa:C in 𝓝 d,Pc c (c<|gS<|b.symm<|a 0)=Rp k (Pc b<|a 0)+(m+n*t)):ao Z ∞ (λa:C=>c<|gS<|b.symm<|a 0) d/\((∀ᶠa:C in 𝓝 d,aT S (λa:C=>c<|gS<|b.symm<|a 0) a/\bp (Pc c<|c<|gS<|b.symm<|a 0)=bp (Pc b<|a 0))\/((∀ᶠx in 𝓝 (c<|gS<|b.symm<|d 0),bp (Pc c x)=0)/\∀ᶠx in 𝓝 (d 0),bp (Pc b x)=0)):=by
 obtain⟨y,K⟩:=bZ D;obtain⟨p,L⟩:=bZ E;have z:∀ᶠa:C in 𝓝 d,bp (Pc c<|c<|gS<|b.symm<|a 0)=bp (Pc b<|a 0):=e.mono λa M=>by rw[M,vy,DZ l]
 have N:bk (λa:C=>a 0) d:=(ga 0).continuousAt;have F:bk (λa:C=>c<|gS<|b.symm<|a 0) d:=fa (g:=c) (f:=λa:C=>gS<|b.symm<|a 0) (c.continuousAt v)<|lE.continuousAt.comp<|fa (g:=b.symm) (f:=λa:C=>a 0) (b.continuousAt_symm h) N;have Q:=b.map_target h;by_cases G:sT (Pc b<|d 0)=0
 .have R:(b.symm<|d 0).1.2=0:=by have q:(b.symm<|d 0).1.2^2=dV sT (hS<|b.symm<|d 0):=(b.symm<|d 0).2;rw[(K _ Q).1,b.right_inv h,cQ gb,G]at q;exact kT dA|>.1 q
  obtain⟨ap,r,s,u⟩:=Ah E v R;obtain⟨T,U⟩:=n9 D r h s;simp only[u]at z⊢;refine⟨bI.mul U,gy ?_⟩;filter_upwards[T,z]with a A B;exact⟨A.const_mul _,B⟩
 have q:sT (Pc c<|c<|gS<|b.symm<|d 0)≠0:=by rw[e.self_of_nhds,Ec,Eb l];exact G
 have r:=n5 p (λV W=>(L V W).1) (c.map_source v) q;have I:aG Z ∞ λa:C=>Pc b<|a 0:=y.aO.comp<|bE Z S 0;have X:=(lt p.am F r e).1<|((lr k).comp I).contDiffAt.add bI;refine⟨X,?_⟩;by_cases s:‖bs (Pc b<|d 0)‖<1/4
 .obtain⟨Y,aa⟩:=Ev l s;have ad:aG S ∞ λa:C=>Pc b<|a 0:=(y.am.contDiff (n:=∞)).comp<|bE S S 0;have ae:∀ᶠa:C in 𝓝 d,Pc c (c<|gS<|b.symm<|a 0)=(Y-Pc b (a 0))+(m+n*t):=by filter_upwards[e,I.continuous.continuousAt.eventually aa]with a A B;rw[A,B]
  exact gy<|((lt p.am F r ae).2<|(bI.sub ad.contDiffAt).add bI).and z
 have u:=Ci<|Jl (by norm_num)<|Jk.1 s;refine gx ⟨?_,y.am.continuous.continuousAt.eventually u⟩;have J:=Cj l u m n;rw[<-e.self_of_nhds]at J;exact p.am.continuous.continuousAt.eventually J
lemma Am{b:S}(e:‖b‖<=cd){c:S}(f:∀a:P,1/4<=|c.re-a|)(a:P):1/4<=|(iF b c).re-a|:=by have d:|b.im|<=cd:=(bn b).trans e;by_contra g;rw[ta,jn,iu]at g;have h:mr b.im (a-1/4)=a-1/4:=qM (m:=a) (by norm_num[iu]);have k:mr b.im (a+1/4)=a+1/4:=qM (m:=a) (by norm_num[iu]);have l:(a:Z)-1/4<c.re:=(j_ d).lt_iff_lt.1 (by rw[h];linarith);have n:c.re<a+1/4:=(j_ d).lt_iff_lt.1 (by rw[k];linarith);exact v2 (f a)<|jn.2<|iu.2 ⟨by linarith,by linarith⟩
lemma yL{a:S}(h:∀m:P,1/4<=|a.re-m|):∀ᶠu in 𝓝 a,bp u=0:=by refine Ci<|Jl (by norm_num)<|(h<|du a.re).trans ?_;have:=bQ<|bs a;simpa[bs]using this
lemma o_{a y:S}(h:ss y.re=0):iF a y=y:=by rw[iF,h];simp
variable{e₁ e₂:ac Sp S}
lemma jq(k:e₁∈eR)(l:e₂∈eR){x:C}(m:x∈(bG aJ e₁ e₂).target):hS ((bG aJ e₁ e₂).symm x).1=qT (Pc e₁<|x 0)/\hS ((bG aJ e₁ e₂).symm x).2=qT (c6 (PP (Pc e₁) (Pc e₂) x) 1):=by
 obtain⟨c,d⟩:=d6.1 m;set y:=(bG aJ e₁ e₂).symm x with n;have e:aJ y=(e₁.symm<|x 0,e₂.symm<|x 1):=by rw[n,fT,aJ.apply_symm_apply]
 have p:y.1=e₁.symm (x 0):=aE lU e;have f:hS y.1=qT (Pc e₁<|x 0):=by rw[p,((bZ k).2 _<|e₁.map_target c).1,e₁.right_inv c]
 refine⟨f,?_⟩;have g:LT (XT<|hS y.1) (hS y.2)=qT (Pc e₂<|x 1):=by have q:(aJ y).2=e₂.symm (x 1):=aE ry e;rw[<-Cs,<-BV,q,((bZ l).2 _<|e₂.map_target d).1,e₂.right_inv d]
 have r:Pc e₂ (x 1)=iF (XX<|Pc e₁<|x 0) (c6 (PP (Pc e₁) (Pc e₂) x) 1):=by have h:=fN (jE<|PP (Pc e₁) (Pc e₂) x) 1;rw[yv,jS]at h;exact h.symm
 rw[r,<-jo,f,rh]at g;exact(o9<|kW _).1 g
lemma GU(z:e₁∈eR)(r:e₂∈eR){c:ac Sp S}(A:c∈eR){b:C}(s:b∈(bG aJ e₁ e₂).target)(B:(aJ<|gY<|(bG aJ e₁ e₂).symm b).2∈c.source){f:Z}{h l:P}(u:bk (λa:C=>c (aJ<|gY<|(bG aJ e₁ e₂).symm a).2) b)(m:∀ᶠa:C in 𝓝 b,Pc c (c (aJ<|gY<|(bG aJ e₁ e₂).symm a).2)=Te f (PP (Pc e₁) (Pc e₂) a) 1+(h+l*t)):ao Z ∞ (λa:C=>c (aJ<|gY<|(bG aJ e₁ e₂).symm a).2) b/\((∀ᶠa:C in 𝓝 b,aT S (λa:C=>c (aJ<|gY<|(bG aJ e₁ e₂).symm a).2) a/\bp (Pc c<|c (aJ<|gY<|(bG aJ e₁ e₂).symm a).2)=bp (Pc e₂<|a 1))\/((∀ᶠv in 𝓝 (c (aJ<|gY<|(bG aJ e₁ e₂).symm b).2),bp (Pc c v)=0)/\∀ᶠv in 𝓝 (b 1),bp (Pc e₂ v)=0)):=by
 obtain⟨D,a3⟩:=bZ z;obtain⟨x,a4⟩:=bZ r;obtain⟨y,U⟩:=bZ A;set e:C->S:=λa=>c6 (PP (Pc e₁) (Pc e₂) a) 1 with a';have V:ai e:=(ga (1:H 2)).comp<|gE.continuous.comp (dj D x).continuous;have E:∀a:C,Pc e₂ (a 1)=iF (XX<|Pc e₁<|a 0) (e a):=λa=>by have k:=fN (jE<|PP (Pc e₁) (Pc e₂) a) 1;rw[yv,jS]at k;exact k.symm
 have F:∀a:C,Te f (PP (Pc e₁) (Pc e₂) a) 1=iF (XX<|Rp f<|Pc e₁<|a 0) (e a):=λa=>B9 _ _;have W:=(bG aJ e₁ e₂).open_target;by_cases G:∃d:P,|(e b).re-d|<5/16
 .obtain⟨d,I⟩:=G;have X:bF {a:C| |(e a).re-d|<5/16}:=go ((dI.comp V).sub ak).abs ak;have J:∀a∈(bG aJ e₁ e₂).target,|(e a).re-d|<5/16->(aJ<|gY<|(bG aJ e₁ e₂).symm a).2=e₂.symm (a 1):=λa n Y=>by
   have p:ss (e a).re=0:=oT Y;set g:=(bG aJ e₁ e₂).symm a with aa;have ad:aJ g=(e₁.symm<|a 0,e₂.symm<|a 1):=by rw[aa,fT,aJ.apply_symm_apply]
   have ae:(aJ g).2=e₂.symm (a 1):=aE ry ad;rw[<-ae];have ap:hS g.2=qT (e a):=(jq z r n).2;have k:∀q,LT q (hS g.2)=hS g.2:=λq=>by rw[ap,jo,o_ p]
   refine e_<|eP ?_ d';change LT (XT<|hS (gY g).1) (hS g.2)=LT (XT<|hS g.1) (hS g.2);rw[k,k]
  have aq:e₂.symm (b 1)∈c.source:=by rw[<-J b s I];exact B
  obtain⟨ar,as⟩:=n9 r A (d6.1 s).2 aq;have K:∀ᶠa in 𝓝 b,a∈(bG aJ e₁ e₂).target/\|(e a).re-d|<5/16:=(W.eventually_mem s).and<|X.eventually_mem I;have L:(λa:C=>c (aJ<|gY<|(bG aJ e₁ e₂).symm a).2)=ᶠ[𝓝 b]λa=>c<|e₂.symm<|a 1:=K.mono λa n=>aE c<|J a n.1 n.2;refine⟨as.congr_of_eventuallyEq L,gy ?_⟩;filter_upwards[K,L.eventually_nhds,ar,m]with a q ax ay aM;refine⟨ay.congr_of_eventuallyEq ax,?_⟩;have p:ss (e a).re=0:=oT q.2;rw[aM,vy,F,o_ p,E,o_ p]
 have M:∀d:P,1/4<=|(e b).re-d|:=λd=>by by_contra u;exact G ⟨d,(jn.1 u).trans<|by norm_num⟩
 have N:=Am (kW<|Pc e₁<|b 0) M;have Q:=Am (kW<|Rp f<|Pc e₁<|b 0) M;rw[<-E]at N;rw[<-F]at Q;have R:∀d:P,1/4<=|(Te f (PP (Pc e₁) (Pc e₂) b) 1+(h+l*t)).re-d|:=λd=>by
  have:=Q<|d-h;push_cast at this;have aQ:(Te f (PP (Pc e₁) (Pc e₂) b) 1+(h+l*t)).re-d=(Te f (PP (Pc e₁) (Pc e₂) b) 1).re-(d-h):=by simp;ring
  rw[aQ];exact this
 have aS:sT (Pc c<|c (aJ<|gY<|(bG aJ e₁ e₂).symm b).2)≠0:=by rw[m.self_of_nhds,tH R];exact wh
 have aY:=n5 y (λa0 a1=>(U a0 a1).1) (c.map_source B) aS;have a2:ao Z ∞ (λa=>Te f (PP (Pc e₁) (Pc e₂) a) 1+(h+l*t)) b:=(((bE Z S (1:H 2)).comp<|(p8 f).comp<|dj D x).contDiffAt).add bI;refine⟨(lt y.am u aY m).1 a2,gx ⟨?_,?_⟩⟩;.have T:=yL R;rw[<-m.self_of_nhds]at T;exact y.am.continuous.continuousAt.eventually T
 exact x.am.continuous.continuousAt.eventually<|yL N
lemma FX(y G:Z){b d:ac i C}(a3:b∈tk aJ)(a4:d∈tk aJ){c:C}(z:c∈b.target)(L:gY (b.symm c)∈d.source):∃u:C->C,ao Z ∞ u c/\u c=d (gY<|b.symm c)/\(∀ᶠa in 𝓝 c,d.symm (u a)=gY (b.symm a))/\∀e A,Om y G d (u c) (w Z u c e) (w Z u c A)=Om y G b c e A:=by
 obtain⟨e₁,r,e₂,v,rfl,a'⟩:=lY y G a3;obtain⟨B,M,I,N,rfl,bb⟩:=lY y G a4;obtain⟨D,bf⟩:=bZ r;obtain⟨E,bh⟩:=bZ v;obtain⟨J,X⟩:=bZ M;obtain⟨K,Y⟩:=bZ N;set b:=bG aJ e₁ e₂ with bl;set d:=bG aJ B I with cc;obtain⟨aa,bm⟩:=d6.1 z;obtain⟨ad,ae⟩:=dD.1 L;have ap:bk (λa=>gY<|b.symm a) c:=oq.continuousAt.comp<|b.continuousAt_symm z;have bo:bk (λa=>d<|gY<|b.symm a) c:=fa (g:=d) (f:=λa=>gY<|b.symm a) (d.continuousAt L) ap;have Q:∀ᶠa in 𝓝 c,gY (b.symm a)∈d.source:=ap.eventually<|d.open_source.eventually_mem L;have aq:∀ᶠa in 𝓝 c,a∈b.target:=b.open_target.eventually_mem z;have ar:∀a,(b.symm a).1=e₁.symm (a 0):=λa=>by
  have bp:aJ (b.symm a)=(e₁.symm<|a 0,e₂.symm<|a 1):=by rw[bl,fT,aJ.apply_symm_apply]
  exact aE lU bp
 obtain⟨h,br,bB⟩:=DF (b.symm c).1;have bC:bk (λa=>(b.symm a).1) c:=by have p:ai λbD:i=>bD.1:=fe;exact p.continuousAt.comp<|b.continuousAt_symm z
 have as:∀ᶠa in 𝓝 c,hS (gS (b.symm a).1)=RT h (hS (b.symm a).1):=bC.eventually bB;have bM:∀ᶠa in 𝓝 c,qT (Pc B<|d (gY<|b.symm a) 0)=qT (Te h (PP (Pc e₁) (Pc e₂) a) 0):=by filter_upwards[Q,aq,as]with a F x R;have T:=(dD.1 F).1;have p:=(X _ T).1;have U:hS (aJ<|gY<|b.symm a).1=RT h (hS (b.symm a).1):=R;rw[U,(jq r v x).1,iP]at p;rw[Ao];exact p.symm
 have bV:∀ᶠa in 𝓝 c,qT (Pc I<|d (gY<|b.symm a) 1)=qT (Te h (PP (Pc e₁) (Pc e₂) a) 1):=by filter_upwards[Q,aq,as]with a F x R;have T:=(dD.1 F).2;have p:=(Y _ T).1;have U:hS (aJ<|gY<|b.symm a).2=LT (XT<|hS<|gS (b.symm a).1) (hS (b.symm a).2):=d';rw[U,R,(jq r v x).1,(jq r v x).2,iP,rh,jo]at p;rw[B9];exact p.symm
 have ax:ai λa=>Te h<|PP (Pc e₁) (Pc e₂) a:=(p8 h).continuous.comp (dj D E).continuous;have V:∀q:H 2,bk (λa=>d (gY<|b.symm a) q) c:=λq=>fa (g:=λe:C=>e q) (f:=λa=>d<|gY<|b.symm a) (ga q).continuousAt bo;obtain⟨ay,aM,aQ⟩:=iB (f:=λa=>Pc B<|d (gY<|b.symm a) 0) (g:=λa=>Te h (PP (Pc e₁) (Pc e₂) a) 0) (J.am.continuous.continuousAt.comp<|V 0) ((ga (0:H 2)).comp ax).continuousAt bM;obtain⟨bX,b1,aS⟩:=iB (f:=λa=>Pc I<|d (gY<|b.symm a) 1) (g:=λa=>Te h (PP (Pc e₁) (Pc e₂) a) 1) (K.am.continuous.continuousAt.comp<|V 1) ((ga (1:H 2)).comp ax).continuousAt bV;have aY:∀a,d (gY<|b.symm a) 0=B (gS<|e₁.symm<|a 0):=λa=>by rw[<-ar];rfl
 obtain⟨a0,a1⟩:=GT r M aa (by rw[<-ar];exact ad) br (m:=ay) (n:=aM) (aQ.mono λa W=>by rw[<-aY,W,Ao];rfl);obtain⟨b2,b3⟩:=GU r v N z ae (V 1) aS;simp only[<-aY]at a0 a1;have a2:ao Z ∞ (λa=>d<|gY<|b.symm a) c:=Ej.2 λq=>by fin_cases q;exacts[a0,b2]
 refine⟨λa=>d<|gY<|b.symm a,a2,d',Q.mono λa W=>d.left_inv W,λe A=>?_⟩;rw[a',bb];have b4:=eG D<|eI r D (λe s=>(bf e s).1) aa;have b':=eG E<|eI v E (λe s=>(bh e s).1) bm;have ca:=eG J<|eI M J (λe s=>(X e s).1)<|B.map_source ad;have cb:=eG K<|eI N K (λe s=>(Y e s).1)<|I.map_source ae;refine Hc (Φ:=λa=>Te h<|PP (Pc e₁) (Pc e₂) a) D E J K a2 b4 b' ca cb (m:=ay) (n:=aM) (k:=bX) (l:=b1) ?_ (λe A=>?_) a1 b3 e A;.filter_upwards[aQ,aS]with a F x;funext q;fin_cases q;exacts[F,x]
 have p:w Z (λa=>Te h<|PP (Pc e₁) (Pc e₂) a) c=(w Z (Te h)<|PP (Pc e₁) (Pc e₂) c).comp (w Z (PP (Pc e₁)<|Pc e₂) c):=(dr c (g:=Te h) (f:=PP (Pc e₁) (Pc e₂)) ((p8 h).differentiable (by simp) _).hasFDerivAt ((dj D E).differentiable (by simp) c).hasFDerivAt).fderiv;rw[p];exact Ez y h _ _ _
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff Manifold
lemma Ct(D E:Z){c p:ac i C}(aY:c∈tk aJ)(a0:p∈tk aJ){b:C}(L:b∈c.target)(W:c.symm b∈p.source):∃q:C->C,ao Z ∞ q b/\q b=p (c.symm b)/\(∀ᶠa in 𝓝 b,p.symm (q a)=c.symm a)/\∀d A,Om D E p (q b) (w Z q b d) (w Z q b A)=Om D E c b d A:=by
 obtain⟨e,M,h,N,rfl,a1⟩:=lY D E aY;obtain⟨r,Q,s,R,rfl,a2⟩:=lY D E a0;obtain⟨F,X⟩:=bZ M;obtain⟨G,Y⟩:=bZ N;obtain⟨I,aa⟩:=bZ Q;obtain⟨J,ad⟩:=bZ R;set c:=bG aJ e h with a3;set p:=bG aJ r s with a4;obtain⟨ae,ap⟩:=d6.1 L;have K:∀a,aJ (c.symm a)=(e.symm<|a 0,h.symm<|a 1):=λa=>by rw[a3,fT,aJ.apply_symm_apply]
 obtain⟨T,U⟩:=dD.1 W;rw[K]at T U;have V:∀ᶠa in 𝓝 b,c.symm a∈p.source:=(c.continuousAt_symm L).eventually<|p.open_source.eventually_mem W;have aq:∀ᶠa in 𝓝 b,a∈c.target:=c.open_target.eventually_mem L;obtain⟨a',ar⟩:=n9 M Q ae T;obtain⟨bb,as⟩:=n9 N R ap U;have ax:∀a,p (c.symm a)=![r (e.symm<|a 0),s (h.symm<|a 1)]:=λa=>by rw[a4,tF,K]
 have bf:∀ᶠa in 𝓝 b,qT (Pc r<|r<|e.symm<|a 0)=qT (Pc e<|a 0):=by filter_upwards[V,aq]with a u v;have B:=(dD.1 u).1;have x:=(d6.1 v).1;rw[K]at B;rw[<-(aa _ B).1,(X _<|e.map_target x).1,e.right_inv x]
 have bh:∀ᶠa in 𝓝 b,qT (Pc s<|s<|h.symm<|a 1)=qT (Pc h<|a 1):=by filter_upwards[V,aq]with a u v;have B:=(dD.1 u).2;have x:=(d6.1 v).2;rw[K]at B;rw[<-(ad _ B).1,(Y _<|h.map_target x).1,h.right_inv x]
 have ay:∀y:H 2,bk (λa:C=>a y) b:=λy=>(ga y).continuousAt;obtain⟨bl,bm,aM⟩:=iB (f:=λa:C=>Pc r<|r<|e.symm<|a 0) (g:=λa:C=>Pc e<|a 0) (I.am.continuous.continuousAt.comp ar.continuousAt) (F.am.continuous.continuousAt.comp<|ay 0) bf;obtain⟨bo,br,aQ⟩:=iB (f:=λa:C=>Pc s<|s<|h.symm<|a 1) (g:=λa:C=>Pc h<|a 1) (J.am.continuous.continuousAt.comp as.continuousAt) (G.am.continuous.continuousAt.comp<|ay 1) bh;let q:C->C:=λa=>![r (e.symm<|a 0),s (h.symm<|a 1)];have aS:ao Z ∞ q b:=Ej.2 λy=>by fin_cases y;exacts[ar,as]
 refine⟨q,aS,(ax b).symm,V.mono λa bB=>?_,λd A=>?_⟩;.change p.symm ![r (e.symm<|a 0),s (h.symm<|a 1)]=_;rw[<-ax];exact p.left_inv bB
 rw[a1,a2];have x:=eG F<|eI M F (λd z=>(X d z).1) ae;have bC:=eG G<|eI N G (λd z=>(Y d z).1) ap;have bD:=eG I<|eI Q I (λd z=>(aa d z).1)<|r.map_source T;have bM:=eG J<|eI R J (λd z=>(ad d z).1)<|s.map_source U;refine Hc (φ:=q) (Φ:=PP (Pc e) (Pc h)) F G I J aS x bC bD bM (m:=bl) (n:=bm) (k:=bo) (l:=br) ?_ (λd A=>d') (gy ?_) (gy ?_) d A;.filter_upwards[aM,aQ]with a u v;funext y;fin_cases y;exacts[u,v]
 .filter_upwards[a',aM]with a u v;exact⟨u,(aE bp v).trans<|vy _ _ _⟩
 filter_upwards[bb,aQ]with a u v;exact⟨u,(aE bp v).trans<|vy _ _ _⟩
lemma vN(y:i):pM (gY y)=pM y:=(iG.2<|gx d').symm
def Fx{M Y:Type}[aj M][al C M][aj Y](p:Y->M):Prop:=∃_:al C Y,aC 𝓘(S,C) ω Y/\∀c∈bw C Y,∀e∈bw C M,be Z ∞ (e∘p∘c.symm) (c.target∩(p∘c.symm)⁻¹' e.source)/\∀z∈c.target∩(p∘c.symm)⁻¹' e.source,(∀u v,sf (w Z (e∘p∘c.symm) z<|t•u) (w Z (e∘p∘c.symm) z<|t•v)=sf (w Z (e∘p∘c.symm) z u) (w Z (e∘p∘c.symm) z v))/\∀u,u≠0->0<sf (w Z (e∘p∘c.symm) z u) (w Z (e∘p∘c.symm) z<|t•u)
variable{Y M N:Type}[aj Y][aj M][aj N][al C Y]{p:Y->M}{q:Y->N}{a:ac Y C->C->C→L[Z]C→L[Z]Z}
lemma iD.mT(D:iO p a)(E:ai p){d:ac M C}(F:iD p a d){c:ac Y C}(u:c∈bw C Y){g:Y}(v:g∈c.source)(G:p g∈d.source):∃r:C->C,ao Z ∞ r (d<|p g)/\r (d<|p g)=c g/\∀ᶠh in 𝓝 (d<|p g),p (c.symm<|r h)=d.symm h:=by
 set e:=c g with X;have s:e∈c.target:=c.map_source v;have x:c.symm e=g:=c.left_inv v;have y:p (c.symm e)∈d.source:=by rw[x];exact G
 obtain⟨l,I⟩:=F c u e s y;set k:=d∘p∘c.symm with J;have K:k e=d (p g):=by simp only[J,bj];rw[x]
 obtain⟨z,L⟩:=iy (b:=sf) pu I λaa Q=>D.vj u s Q;have n:a8 k (z:C→L[Z]C) e:=by rw[L];exact(l.differentiableAt<|by simp).hasFDerivAt
 let f:=l.toOpenPartialHomeomorph k n (by simp);have R:e∈f.source:=l.mem_toOpenPartialHomeomorph_source n (by simp);have A:k e∈f.target:=l.image_mem_toOpenPartialHomeomorph_target n (by simp);have m:f.symm (k e)=e:=f.left_inv R;have B:ao Z ∞ f.symm<|k e:=f.contDiffAt_symm A (f₀':=z) (by rw[m];exact n) (by rw[m];exact l);have T:bk (λh=>p<|c.symm<|f.symm h)<|k e:=by refine E.continuousAt.comp<|fa ?_ B.continuousAt;rw[m];exact c.continuousAt_symm s
 rw[<-K];refine⟨f.symm,B,m,?_⟩;filter_upwards[T.preimage_mem_nhds (d.open_source.mem_nhds<|by rw[m];exact y),f.open_target.mem_nhds A]with h U V;have W:d (p<|c.symm<|f.symm h)=h:=f.right_inv V;conv_rhs=>rw[<-W]
 exact(d.left_inv U).symm
variable[al C M][al C N]
lemma jW[aC 𝓘(Z,C) ∞ M](r:iO p a)(s:ai p)(u:∀b∈bw C M,iD p a b){e:M->Z}{d:ac Y C}(v:d∈bw C Y){c:Y}(x:c∈d.source)(y:ao Z ∞ (e∘p∘d.symm) (d c)):sn 𝓘(Z,C) 𝓘(Z,Z) ∞ e<|p c:=by set b:=bq C (p c)with I;have m:b∈bw C M:=a7 _ _;have h:p c∈b.source:=aL _ _;obtain⟨k,z,A,B⟩:=(u b m).mT r s v x h;have D:ao Z ∞ (λl=>(e∘p∘d.symm)<|k l)<|b<|p c:=bx (b<|p c) (g:=e∘p∘d.symm) (f:=k) (by rw[A];exact y) z;have E:sn 𝓘(Z,C) 𝓘(Z,C) ∞ b<|p c:=(fY<|c_ m).contMDiffAt<|b.open_source.mem_nhds h;refine(gq (p c) (g:=λl=>(e∘p∘d.symm)<|k l) (f:=b) D.contMDiffAt E).congr_of_eventuallyEq ?_;filter_upwards[(b.continuousAt h).eventually B,b.open_source.mem_nhds h]with n F G;change e n=e (p<|d.symm<|k<|b n);rw[F,b.left_inv G]
lemma Co(A:ai p)(B:∀b∈bw C M,iD p a b)[aC 𝓘(Z,C) ∞ M]{g:M->M->Z}{k:ib M}{e:M->Z}(n:cm 2 g k e){c:ac Y C}(D:c∈bw C Y){d:Y}(r:d∈c.source)(s:p d∈k):(j 2 g<|p d).comp (w Z (bq C (p d)∘p∘c.symm)<|c d)=w Z (e∘p∘c.symm) (c d):=by
 set b:=bq C (p d)with E;have u:b∈bw C M:=a7 _ _;have h:p d∈b.source:=aL _ _;have v:c d∈c.target:=c.map_source r;have l:c.symm (c d)=d:=c.left_inv r;have F:=(B b u c D (c d) v<|by rw[l];exact h).1;obtain⟨x,G⟩:=n.bu u;have y:b (p d)∈b.target∩b.symm⁻¹' k:=⟨b.map_source h,by rw[a_,b.left_inv h];exact s⟩;have I:ao Z ∞ (e∘b.symm)<|b<|p d:=G.contDiffAt<|x.mem_nhds y;have J:j 2 g (p d)=w Z (e∘b.symm) (b<|p d):=by
  have K:(λf=>g (p d)<|b.symm f)=ᶠ[𝓝 (b<|p d)]λf=>(e∘b.symm) f-e (p d):=by filter_upwards[x.mem_nhds y]with f m;exact n.2.2 _ s _ m.2
  rw[j,<-E,K.fderiv_eq,AS]
 have L:(e∘p∘c.symm)=ᶠ[𝓝 (c d)](e∘b.symm)∘(b∘p∘c.symm):=by have Q:bk (λf=>p<|c.symm f)<|c d:=A.continuousAt.comp<|c.continuousAt_symm v;filter_upwards[Q.preimage_mem_nhds (b.open_source.mem_nhds<|by rw[l];exact h)]with f m;change e (p<|c.symm f)=e (b.symm<|b<|p<|c.symm f);rw[b.left_inv m]
 have z:(b∘p∘c.symm) (c d)=b (p d):=by simp only[bj,l]
 rw[L.fderiv_eq,J,nB (c d) (by rw[z];exact I.differentiableAt<|by simp)<|F.differentiableAt<|by simp,z]
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff ComplexConjugate
def k9(z:S):S:=((1-mq z)*(z.re+z.im)/16:Z)*(1+t)
lemma vC{z:S}(h:1/4<=‖z‖):k9 z=0:=by rw[k9,AA h];simp
lemma FW(z:S):k9 (-z)=-k9 z:=by rw[k9,k9,Az,<-CY,<-S.ofReal_neg];congr 2;simp only[qr,Ir];ring
lemma z6:aG Z ∞ k9:=by have a:aG Z ∞ mq:=dt.comp<|((az.mul<|jf Z).sub az).div_const _;exact(dv.contDiff.comp<|((az.sub a).mul<|av.contDiff.add au.contDiff).div_const _).mul az
lemma Ed(z:S):(sb z).im=z.re*z.im/64:=by simp[sb,C0];ring
lemma Cz(z:S):‖z‖^4=(z.re^2+z.im^2)^2:=by rw[show‖z‖^4=(‖z‖^2)^2 by ring,<-f_,fj];ring
lemma DG(a:S):k9 a^2≠lv a:=by
 intro d;have g:0<=mq a:=jw _;have h:mq a<=1:=je _;have b:=aE iI d;have e:=aE mD d;have k:(k9 a^2).re=0:=by simp[k9,C0]
 have l:(k9 a^2).im=2*((1-mq a)*(a.re+a.im)/16)^2:=by simp[k9,C0];ring
 have m:(lv a).re=(1-mq a)*(‖a‖^4-(1/256)^2)+mq a:=by rw[lv,is,uG,ya,k8]
 have n:(lv a).im=(1-mq a)*(a.re*a.im/64):=by rw[lv,jd,ov,Ed,nP,cO]
 rw[k,m]at b;rw[l,n]at e;by_cases c:‖a‖<=1/8;.rw[rp c,Cz]at b;rw[rp c]at e;nlinarith
 have p:(1/8:Z)^4<‖a‖^4:=yl (jn.1 c) (by norm_num) (by norm_num);have q:(0:Z)<‖a‖^4-(1/256)^2:=by norm_num at p⊢;linarith
 rcases g.eq_or_lt with f|f;.rw[<-f]at b;linarith
 have:=fZ (yj.2 h) q.le;linarith
def hT:T2->S:=dV<|gs k9
lemma pk(z:S):hT (qT z)=gs k9 z:=cQ (jb k9) z
lemma rL:aG Z ∞<|gs k9:=po (λ_ h=>vC<|lK (by norm_num) h) z6
lemma xz:ai hT:=kY (jb k9) rL.continuous
lemma GX{b:Z}(g:b=1\/b=-1)(d:T2):hT (RT b d)=-hT d:=by
 obtain⟨a,rfl⟩:=dE.surjective d;have h:∀e:S,3/8<=‖e‖->k9 e=0:=λe c=>vC<|lK (by norm_num) c;obtain⟨k,l⟩:=oc b (fd a).1 (fd a).2;have m:k9 (bs a+dR b (bs a))=-k9 (bs a):=by
  by_cases c:‖bs a‖<=1/4;.rw[l4 g c,FW]
  have f:=(jn.1 c).le;rw[vC f,vC<|by rw[ng];exact f,lF]
 rw[iP,pk,pk,nU,jb,jk h k l,m];rfl
def FF(v:Sp):S:=v.1.2+hT (hS v)
lemma rA:ai FF:=(cV.comp bJ).add<|xz.comp gN
lemma sQ(v:Sp):FF v*FF (ic v)≠0:=by
 obtain⟨z,c⟩:=dE.surjective (hS v);have d:v.1.2^2=sT z:=by rw[<-cQ gb,c];exact v.2
 have e:FF v*FF (ic v)=gs k9 z^2-sT z:=by have f:FF (ic v)=-v.1.2+hT (hS v):=d';rw[FF,f,<-c,pk,<-d];ring
 rw[e];exact Gu.2<|DG<|bs z
def RR(v:Sp):S:=FF v/FF (ic v)
lemma wM(v:Sp):ic (ic v)=v:=e_<|eP d'<|jr _
lemma yx(v:Sp):RR (ic v)=(RR v)⁻¹:=by rw[RR,RR,wM,JY]
lemma rf(v:Sp):RR v≠0:=div_ne_zero (G9<|sQ v)<|lN<|sQ v
lemma rC:ai RR:=rA.div (rA.comp g6) λv=>lN<|sQ v
lemma GK(v:Sp):RR (gS v)=RR v:=by
 have b:hT (hS<|gS v)=-hT (hS v):=GX (kO _) _;have c:FF (gS v)=-FF v:=by change-v.1.2+hT (hS<|gS v)=-(v.1.2+hT (hS v));rw[b];ring
 have d:FF (ic<|gS v)=-FF (ic v):=by change-(-v.1.2)+hT (hS<|gS v)=-(-v.1.2+hT (hS v));rw[b];ring
 rw[RR,RR,c,d,neg_div_neg_eq]
lemma tp{e:Type*}[aj e][jL e]{f:e->Z}(l:ai f)(m:∀a,bK (f a*t)=1)(a c:e):f a=f c:=by
 have h:∀a,∃b:P,f a=b*(2*eK):=λa=>by obtain⟨b,g⟩:=S.exp_eq_one_iff.1 (m a);refine⟨b,?_⟩;have:=aE mD g;simpa using this
 have n:sj f:=by
  refine(ip _).2 λa=>?_;filter_upwards[l.continuousAt.preimage_mem_nhds (eM (f a) nR)]with c p;obtain⟨d,k⟩:=h a;obtain⟨b,g⟩:=h c;have q:|f c-f a|<eK:=by simpa[kQ]using p
  have r:|((b-d:P):Z)|<1:=by
   have s:f c-f a=((b-d:P):Z)*(2*eK):=by rw[k,g];push_cast;ring
   rw[s,js,qX Z.two_pi_pos]at q;nlinarith[nR,fB ((b-d:P):Z)]
  have u:b-d=0:=nQ.1 (by exact_mod_cast r);rw[k,g,show b=d by omega]
 exact n.apply_eq_of_preconnectedSpace a c
def qD(a:Z):S:=((k7 a/16:Z):S)+((kn a/16:Z):S)*t
lemma yJ(a:Z):(qD a).re=k7 a/16:=by rw[qD,is,k8,uG];simp
lemma yI(a:Z):(qD a).im=kn a/16:=by rw[qD,jd,nP,ov];simp
lemma pc(a:Z):‖qD a‖=1/16:=by
 have:‖qD a‖^2=(1/16)^2:=by rw[<-f_,fj,yJ,yI];linear_combination(1/256)*ow a
 exact(J7 (b5 _)<|by norm_num).1 this
lemma w7{f:Type*}{b:S->f}{a:S}(c:‖a‖<1/2):gs b a=b a:=by have d:=iu.1<|(bQ a).trans_lt c;have e:=iu.1<|(bn a).trans_lt c;have g:du a.re=0:=sx.2 ⟨d.1.le,d.2⟩;have h:du a.im=0:=sx.2 ⟨e.1.le,e.2⟩;rw[gs,bs,g,h];simp
def rt(a:Z):Z:=√(1-(k7 a+kn a)^2)
lemma D_{a:Z}(h:a∈Icc (-(eK/2)) 0):rt a^2=-(2*k7 a*kn a):=by
 have d:0<=k7 a:=Z.cos_nonneg_of_mem_Icc ⟨h.1,h.2.trans<|by positivity⟩;have e:kn a<=0:=Z.sin_nonpos_of_nonpos_of_neg_pi_le h.2 (by linarith[h.1,nR]);have c:1-(k7 a+kn a)^2=-(2*k7 a*kn a):=by linear_combination-ow a
 rw[rt,u8<|by rw[c];nlinarith[fZ d (Kl.2 e)],c]
def pp(a:Icc (-(eK/2)) 0):Sp:=⟨(qT<|qD a,((rt a/256:Z):S)*(t*(1+t))),by
 change _=dV sT (qT<|qD a);rw[cQ gb];change _=gs lv (qD a);rw[w7<|by rw[pc];norm_num,nt<|by rw[pc];norm_num];have b:=D_ a.2;apply e9;.rw[ya,pc];simp[C0];norm_num
 rw[Ed,yJ,yI];simp[C0];linear_combination(-(2:Z)/65536)*b⟩
lemma wK:ai pp:=by have b:ai λa:Icc (-(eK/2)) 0=>(a:Z):=bJ;have c:ai λa:Z=>rt a:=Z.continuous_sqrt.comp<|ak.sub<|(xT.add xU).pow 2;have d:ai qD:=(ia.comp<|xT.div_const _).add<|(ia.comp<|xU.div_const _).mul ak;exact ai.subtype_mk ((dE.continuous.comp<|d.comp b).prodMk<|(ia.comp<|(c.comp b).div_const _).mul ak) _
lemma BX(a:Icc (-(eK/2)) 0):RR (pp a)=bK ((2*sM (k7 a+kn a):Z)*t):=by
 have e:=D_ a.2;set b:=k7 (a:Z)+kn (a:Z)with c;have f:b^2+rt a^2=1:=by rw[e,c];linear_combination ow (a:Z)
 have g:-1<=b:=by nlinarith[de (rt a)]
 have h:b<=1:=by nlinarith[de (rt a)]
 have k:=Z.cos_arccos g h;have l:kn (sM b)=rt a:=by rw[Z.sin_arccos];rfl
 have d:hT (qT<|qD a)=((b/256:Z):S)*(1+t):=by rw[pk,w7<|by rw[pc];norm_num,k9,rp<|by rw[pc];norm_num,yJ,yI,c];congr 2;ring
 have m:FF (pp a)=(1/256)*(1+t)*(b+rt a*t):=by change((rt a/256:Z):S)*(t*(1+t))+hT (qT<|qD a)=_;rw[d];push_cast;ring
 have n:FF (ic<|pp a)=(1/256)*(1+t)*(b-rt a*t):=by change-(((rt a/256:Z):S)*(t*(1+t)))+hT (qT<|qD a)=_;rw[d];push_cast;ring
 have p:bK ((sM b:Z)*t)=b+rt a*t:=by rw[S.exp_mul_I,<-S.ofReal_cos,<-S.ofReal_sin,k,l]
 have q:(b+rt a*t)*(b-rt a*t)=1:=by
  have:((b^2+rt a^2:Z):S)=1:=by rw[f];simp
  push_cast at this;linear_combination this-(rt a:S)^2*t9
 have r:bK ((2*sM b:Z)*t)=(b+rt a*t)^2:=by rw[<-p,<-Gf];congr 1;push_cast;ring
 rw[r,RR,Hy<|lN<|sQ _,m,n];linear_combination(-(1/256)*(1+t)*(b+rt a*t))*q
lemma wV:¬∃b:Sp->Z,ai b/\∀a,RR a=‖RR a‖*bK (b a*t):=by
 rintro⟨b,k,l⟩;have q:∀a,(‖RR a‖:S)≠0:=λa=>Ek.2<|AT.2<|rf a;have r:=tp (f:=λa=>b a+b (ic a)) (k.add<|k.comp g6) λa=>by have g:=l a;have n:=l<|ic a;rw[yx,I9]at n;have h:RR a*(RR a)⁻¹=1:=oj<|rf a;rw[n]at h;nth_rewrite 1[g]at h;push_cast at h⊢;rw[E8,pI];have m:=oj<|q a;linear_combination h-bK (b a*t)*bK (b (ic a)*t)*m
 have s:ai λc:Icc (-(eK/2)) 0=>2*sM (k7 c+kn c):=ak.mul<|Z.continuous_arccos.comp<|(xT.comp bJ).add<|xU.comp bJ;haveI:jL<|Icc (-(eK/2)) 0:=Subtype.preconnectedSpace isPreconnected_Icc;have u:=tp (f:=λc:Icc (-(eK/2)) 0=>b (pp c)-2*sM (k7 c+kn c)) ((k.comp wK).sub s) λc=>by
  have g:=l<|pp c;have m:‖RR (pp c)‖=1:=by rw[BX,o5]
  rw[m,BX,GA,fW]at g;push_cast at g⊢;rw[sub_mul,S.exp_sub,<-g,kS<|wi _]
 let d:Icc (-(eK/2)) 0:=⟨0,by constructor<;>linarith[nR]⟩;let e:Icc (-(eK/2)) 0:=⟨-(eK/2),by constructor<;>linarith[nR]⟩;have p:=u d e;have v:rt 0=0:=by simp[rt]
 have x:rt (-(eK/2))=0:=by simp[rt]
 have y:ic (pp d)=pp d:=nH (by change((rt 0/256:Z):S)*_=0;rw[v];simp);have z:ic (pp e)=pp e:=nH (by change((rt (-(eK/2))/256:Z):S)*_=0;rw[x];simp);have A:=r (pp d)<|pp e;simp only[y,z]at A;simp[d,e]at p;have:b (pp d)=b (pp e):=by linarith
 simp only[d,e]at this;rw[this]at p;linarith[nR]
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff
variable{e₁ e₂:ac Sp S}
lemma pn(x:C):((bG aJ e₁ e₂).symm x).1=e₁.symm (x 0):=by
 have b:aJ ((bG aJ e₁ e₂).symm x)=(e₁.symm<|x 0,e₂.symm<|x 1):=by rw[fT,aJ.apply_symm_apply]
 exact aE lU b
lemma jH(x:C)(b:x∈(bG aJ e₁ e₂).target):bk (λx:C=>((bG aJ e₁ e₂).symm x).2) x:=by have h:ai λy:i=>y.2:=cV;exact h.continuousAt.comp<|(bG aJ e₁ e₂).continuousAt_symm b
lemma rx(p:e₁∈eR)(l:e₂∈eR){b:ac Sp S}(x:b∈eR){c:C}(h:c∈(bG aJ e₁ e₂).target)(m:((bG aJ e₁ e₂).symm c).2∈b.source):ao Z ∞ (λa:C=>b ((bG aJ e₁ e₂).symm a).2) c:=by
 obtain⟨F,ad⟩:=bZ p;obtain⟨G,ae⟩:=bZ l;obtain⟨q,y⟩:=bZ x;set d:C->S:=λa=>c6 (PP (Pc e₁) (Pc e₂) a) 1 with ap;have r:aG Z ∞ d:=(bE Z S (1:H 2)).comp<|gE.comp<|dj F G;have z:=(bG aJ e₁ e₂).open_target;have n:bk (λa:C=>b ((bG aJ e₁ e₂).symm a).2) c:=fa (g:=b) (f:=λa:C=>((bG aJ e₁ e₂).symm a).2) (b.continuousAt m)<|jH c h;by_cases A:∃e:P,|(d c).re-e|<5/16
 .obtain⟨e,B⟩:=A;have I:bF {a:C| |(d a).re-e|<5/16}:=go ((dI.comp r.continuous).sub ak).abs ak;have D:∀a∈(bG aJ e₁ e₂).target,|(d a).re-e|<5/16->((bG aJ e₁ e₂).symm a).2=e₂.symm (a 1):=λa J K=>by
   have L:ss (d a).re=0:=oT K;set k:=(bG aJ e₁ e₂).symm a with M;have N:aJ k=(e₁.symm<|a 0,e₂.symm<|a 1):=by rw[M,fT,aJ.apply_symm_apply]
   have s:(aJ k).2=e₂.symm (a 1):=aE ry N;rw[<-s];have Q:hS k.2=qT (d a):=(jq p l J).2;refine e_<|eP ?_ d';change hS k.2=LT (XT<|hS k.1) (hS k.2);rw[Q,jo,o_ L]
  have R:e₂.symm (c 1)∈b.source:=by rw[<-D c h B];exact m
  refine(n9 l x (d6.1 h).2 R).2.congr_of_eventuallyEq ?_;filter_upwards[z.eventually_mem h,I.eventually_mem B]with a u v;rw[D a u v]
 have T:∀e:P,1/4<=|(d c).re-e|:=λe=>by by_contra n;exact A ⟨e,(jn.1 n).trans<|by norm_num⟩
 have U:∀ᶠa in 𝓝 c,qT (Pc b<|b ((bG aJ e₁ e₂).symm a).2)=qT (d a):=by filter_upwards[z.eventually_mem h,(jH c h).eventually (b.open_source.eventually_mem m)]with a u v;rw[<-(y _ v).1,(jq p l u).2]
 obtain⟨V,W,E⟩:=iB (f:=λa=>Pc b<|b ((bG aJ e₁ e₂).symm a).2) (g:=d) (q.am.continuous.continuousAt.comp n) r.continuous.continuousAt U;have X:sT (Pc b<|b ((bG aJ e₁ e₂).symm c).2)≠0:=by have s:Pc b (b ((bG aJ e₁ e₂).symm c).2)=d c+(V+W*t):=E.self_of_nhds;rw[s,Ec,tH T];exact wh
 exact(lt q.am n (n5 q (λY aa=>(y Y aa).1) (b.map_source m) X) E).1<|r.contDiffAt.add bI
lemma s6(c a:Sp)(b:a.1.2=0\/XT (hS c)=0):aJ (c,a)=(c,a):=by
 refine eP d'<|e_<|eP ?_ d';change LT (XT<|hS c) (hS a)=hS a;obtain⟨d,f⟩:=dE.surjective (hS a);rw[<-f,jo];rcases b with b|b
 .have g:sT d=0:=by have h:a.1.2^2=dV sT (hS a):=a.2;rw[<-f,cQ gb,b]at h;rw[<-h];simp
  have k:ss d.re=0:=by
   by_contra l;have n:∀e:P,1/4<=|d.re-e|:=λe=>by by_contra p;exact l (oT (m:=e)<|(jn.1 p).trans<|by norm_num)
   rw[tH n]at g;exact wh g
  rw[o_ k]
 rw[b,iF,fI,cO]
lemma ux:∃u:Sp,XT (hS u)=0:=by obtain⟨u,b⟩:=rH (qT 0);refine⟨u,?_⟩;rw[b,rh,wy<|by simp,fI]
end ab
namespace ab
open Set Filter Topology
def ml(A B:S→L[Z]Z):Z:=A 1*B t-A t*B 1
lemma A_(A:S→L[Z]Z)(a:S):A a=a.re*A 1+a.im*A t:=by
 have c:a=a.re•(1:S)+a.im•t:=by apply e9<;>simp
 conv_lhs=>rw[c,ie,fx,fx,aW,aW]
lemma nc(A:S→L[Z]Z)(K:C→L[Z]S):A.comp K=A 1•av.comp K+A t•au.comp K:=by ext u;change A (K u)=A 1*(K u).re+A t*(K u).im;rw[A_];ring
lemma qN(a b c:C→L[Z]Z):bd 2 a (b+c)=bd 2 a b+bd 2 a c:=by rw[aB,c5,aB b,aB c];ring
lemma kq(c:Z)(a b:C→L[Z]Z):bd 2 a (c•b)=c*bd 2 a b:=by rw[aB,bv,aB b];ring
lemma y_(a:C→L[Z]Z):bd 2 a a=0:=by have:=aB a a;linarith
lemma Br(b c d:S→L[Z]Z)(a:C→L[Z]S)(e:C→L[Z]Z):a6 (b.comp a) (c.comp a) (d.comp a) e=0:=by rw[a6,nc b,nc c,nc d];generalize av.comp a=f;generalize au.comp a=g;simp only[c5,bv,qN,kq,y_];rw[aB g f];ring
lemma Bq(c d e f:S→L[Z]Z)(a b:C→L[Z]S):a6 (c.comp a) (d.comp a) (e.comp b) (f.comp b)=ml c d*ml e f*a6 (av.comp a) (au.comp a) (av.comp b) (au.comp b):=by rw[a6,a6,nc c,nc d,nc e,nc f];generalize av.comp a=g;generalize au.comp a=h;generalize av.comp b=k;generalize au.comp b=l;simp only[c5,bv,qN,kq,y_,ml];rw[aB h g,aB l k];ring
lemma wF{ι:Type*}[j' ι](c d:ι->C→L[Z]Z)(m:∀h k,sf h k=∑a,(c a h*d a k-c a k*d a h))(b e:C→L[Z]Z):bd 2 b e=∑a,a6 b e (c a) (d a):=by
 have n:∑a,bd 2 (c a) (d a)=2:=by have f:∀a,bd 2 (c a) (d a)=∑g:H 2,(c a (ah g 1)*d a (ah g t)-c a (ah g t)*d a (ah g 1)):=λa=>d';simp_rw[f];rw[uC];simp_rw[<-m];simp[sf,dT];norm_num
 have p:∑a,(bd 2 b (c a)*bd 2 e (d a)-bd 2 b (d a)*bd 2 e (c a))=bd 2 b e:=by
  have f:∀b l:C→L[Z]Z,bd 2 b l=-l (rO b):=λb l=>by rw[<-mv,gB,qQ]
  have:=m (rO b)<|rO e;rw[mv]at this;rw[this];refine ba d' λa _=>?_;rw[f b,f e,f b,f e];ring
 have q:∑a,a6 b e (c a) (d a)=bd 2 b e*∑a,bd 2 (c a) (d a)-∑a,(bd 2 b (c a)*bd 2 e (d a)-bd 2 b (d a)*bd 2 e (c a)):=by rw[gn,<-f9];exact ba d' λa _=>by rw[a6];ring
 rw[q,n,p];ring
open scoped ContDiff Manifold
variable{Y M:Type}[aj Y][aj M][al C Y][al C M]{p:Y->M}{a:ac Y C->C->C→L[Z]C→L[Z]Z}{R:M->M}
structure pa(p:Y->M)(R:M->M):Prop where
 Dr:ai R
 un:∀y,∃c∈bw C Y,y∈c.source/\∃d∈bw C Y,∃(e:S->C)(k:C->S)(g:Y),aG Z ∞ e/\ao Z ∞ k (c y)/\g∈d.source/\e (k<|c y)=d g/\R (p y)=p g/\∀ᶠx in 𝓝 (c y),R (p<|c.symm x)=p (d.symm<|e<|k x)
variable[aC 𝓘(Z,C) ∞ M]
lemma lQ(q:ai p)(r:∀b∈bw C M,iD p a b){s:M->M->Z}{h:ib M}{e:M->Z}(u:cm 2 s h e){c:ac Y C}(v:c∈bw C Y){d:Y}(l:d∈c.source)(x:p d∈h):ao Z ∞ (e∘p∘c.symm)<|c d:=by
 set b:=bq C (p d)with J;have m:b∈bw C M:=a7 _ _;have f:p d∈b.source:=aL _ _;have n:c d∈c.target:=c.map_source l;have k:c.symm (c d)=d:=c.left_inv l;have y:=(r b m c v (c d) n<|by rw[k];exact f).1;obtain⟨z,A⟩:=u.bu m;have B:b (p d)∈b.target∩b.symm⁻¹' h:=⟨b.map_source f,by rw[a_,b.left_inv f];exact x⟩;have D:ao Z ∞ (e∘b.symm)<|b<|p d:=A.contDiffAt<|z.mem_nhds B;have E:(b∘p∘c.symm) (c d)=b (p d):=by simp only[bj,k]
 have F:(e∘p∘c.symm)=ᶠ[𝓝 (c d)](e∘b.symm)∘(b∘p∘c.symm):=by have G:bk (λg=>p<|c.symm g)<|c d:=q.continuousAt.comp<|c.continuousAt_symm n;filter_upwards[G.preimage_mem_nhds (b.open_source.mem_nhds<|by rw[k];exact f)]with g I;change e (p<|c.symm g)=e (b.symm<|b<|p<|c.symm g);rw[b.left_inv I]
 exact(bx (c d) (by rw[E];exact D) y).congr_of_eventuallyEq F
lemma pa.cJ(x:ai p)(y:∀k∈bw C M,iD p a k){b e:ac Y C}(z:e∈bw C Y){h:S->C}{f:C->S}{c l:Y}(A:aG Z ∞ h)(q:ao Z ∞ f (b c))(B:l∈e.source)(k:h (f<|b c)=e l)(D:∀ᶠm in 𝓝 (b c),R (p<|b.symm m)=p (e.symm<|h<|f m)){E:M->M->Z}{r:ib M}{d:M->Z}(F:cm 2 E r d)(G:p l∈r):ao Z ∞ ((d∘R)∘p∘b.symm) (b c)/\∃I:S→L[Z]Z,w Z ((d∘R)∘p∘b.symm) (b c)=I.comp (w Z f<|b c):=by have s:=lQ x y F z B G;rw[<-k]at s;have u:ao Z ∞ (λn=>(d∘p∘e.symm)<|h n)<|f<|b c:=bx _ (g:=d∘p∘e.symm) s A.contDiffAt;have v:((d∘R)∘p∘b.symm)=ᶠ[𝓝 (b c)](λn=>(d∘p∘e.symm)<|h n)∘f:=D.mono λm J=>aE d J;exact⟨(bx _ u q).congr_of_eventuallyEq v,_,v.fderiv_eq.trans<|nB (b c) (u.differentiableAt<|by simp)<|q.differentiableAt<|by simp⟩
def pl(R:M->M)(D:M->M->Z)(c b:M):Z:=D (R c)<|R b
lemma pa.B6(e:pa p R)(l:iO p a)(f:ai p)(m:ed p)(g:∀b∈bw C M,iD p a b){h:M->M->Z}{c:ib M}{k:M->Z}(d:cm 2 h c k):cm 2 (pl R h) (R⁻¹' c)<|k∘R:=by
 refine⟨d.1.preimage e.Dr,λn q=>?_,λI r J s=>d.2.2 _ r _ s⟩;obtain⟨u,rfl⟩:=m n;obtain⟨K,v,x,L,y,N,Q,z,A,B,D,b,E,F⟩:=e.un u;have G:p z∈c:=by rw[<-E];exact q
 exact(jW l f g v x (pa.cJ f g y A B D b F d G).1).contMDiffWithinAt
lemma pa.oy(c:pa p R)(d:iO p a)(e:ai p)(f:ed p)(g:∀h∈bw C M,iD p a h){b:M->M->Z}(k:dZ 2 b):dZ 2<|pl R b:=λl=>by obtain⟨q,r,m,n⟩:=k (R l);exact⟨_,_,m,c.B6 d e f g n⟩
lemma pa.GM(q:pa p R)(r:iO p a)(f:ai p)(s:ed p)(e:∀g∈bw C M,iD p a g)(u:M):∃D:C→L[Z]S,∀h,dZ 2 h->∃k:S→L[Z]Z,j 2 (pl R h) u=k.comp D:=by obtain⟨d,rfl⟩:=s u;obtain⟨c,l,m,aa,E,ad,F,ae,G,I,J,g,K,L⟩:=q.un d;have v:c d∈c.target:=c.map_source m;have N:c.symm (c d)=d:=c.left_inv m;obtain⟨-,Q⟩:=e _ (a7 _<|p d) c l (c d) v (by rw[N];exact aL _ _);obtain⟨n,T⟩:=iy (b:=sf) pu Q λx U=>r.vj l v U;refine⟨(w Z F<|c d).comp (n.symm:C→L[Z]C),λh V=>?_⟩;obtain⟨ap,aq,y,z⟩:=V (R<|p d);obtain⟨-,k,W⟩:=pa.cJ f e E G I J g L z (by rw[<-K];exact y);refine⟨k,?_⟩;have A:=Co f e (q.B6 r f s e z) l m y;rw[<-T,W]at A;ext x;have B:=aE (λX:C→L[Z]Z=>X<|n.symm x) A;simp only[aD,l_,n.apply_symm_apply]at B;exact B
def AE(q:pa p R)(r:iO p a)(s:ai p)(u:ed p)(v:∀g∈bw C M,iD p a g):g8 Z (aX M)where
 carrier:={x|∃e,dZ 2 e/\∀b,j 2 (pl R e) b=x b}
 zero_mem':=⟨dl λ_=>0,bU ec,λb=>by simp[j,pl,dl]⟩
 add_mem':=by
  rintro x K⟨e,h,g⟩⟨D,E,F⟩;refine⟨λc d=>e c d+D c d,λk=>?_,λb=>?_⟩;.obtain⟨y,z,A,f⟩:=h k;obtain⟨G,I,J,B⟩:=E k;refine⟨y∩G,λb=>z b+I b,⟨A,J⟩,f.1.inter B.1,(f.2.1.mono bt).add<|B.2.1.mono ck,λc l d m=>?_⟩;simp only[f.2.2 c l.1 d m.1,B.2.2 c l.2 d m.2];ring
  have:=(((q.oy r s u v h).af b).hasFDerivAt).add<|((q.oy r s u v E).af b).hasFDerivAt;refine this.fderiv.trans ?_;change j 2 (pl R e) b+j 2 (pl R D) b=_;rw[g,F];rfl
 smul_mem':=by
  rintro n x⟨e,h,g⟩;refine⟨λc d=>n*e c d,λk=>?_,λb=>?_⟩;.obtain⟨y,z,A,f⟩:=h k;refine⟨y,λb=>n*z b,A,f.1,sv.mul f.2.1,λc l d m=>?_⟩;simp only[f.2.2 c l d m];ring
  have:=((q.oy r s u v h).af b).hasFDerivAt.const_mul n;refine this.fderiv.trans ?_;change n•j 2 (pl R e) b=_;rw[g];rfl
variable(h:pa p R)(c:iO p a)(d:ai p)(f:ed p)(b:∀e∈bw C M,iD p a e)
lemma CC{g:aX M}(k:g∈AE h c d f b):Cl g:=by obtain⟨D,l,e⟩:=k;exact⟨_,h.oy c d f b l,e⟩
lemma AF{l m n:aX M}(q:l∈AE h c d f b)(r:m∈AE h c d f b)(s:n∈AE h c d f b)(u:aX M)(g:M):a6 (l g) (m g) (n g) (u g)=0:=by obtain⟨G,k⟩:=h.GM c d f b g;obtain⟨I,v,x⟩:=q;obtain⟨J,y,z⟩:=r;obtain⟨K,A,B⟩:=s;obtain⟨L,D⟩:=k _ v;obtain⟨N,E⟩:=k _ y;obtain⟨Q,F⟩:=k _ A;rw[<-x,<-z,<-B,D,E,F,Br]
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff Manifold
def vb:Sp:=lD.choose
lemma tW:vb.1.2=0:=lD.choose_spec
def ub:Sp:=ux.choose
lemma tV:XT (hS ub)=0:=ux.choose_spec
def rX(m:Mq):Mq:=pM ((fw a9 m).1,vb)
def sY(m:Mq):Sp:=(fw a9 m).2
def rY(m:Mq):Mq:=pM (ub,sY m)
lemma pR(y:i):rX (pM y)=pM (y.1,vb):=by
 have h:pM y=pM (fw a9<|pM y):=(jQ a9<|pM y).symm;rcases iG.1 h with r|r;.rw[rX,r]
 rw[rX,r];exact vN (y.1,vb)
lemma x_(y:i):sY (pM y)=y.2:=by
 have h:pM y=pM (fw a9<|pM y):=(jQ a9<|pM y).symm;rcases iG.1 h with r|r;.rw[sY,r]
 rw[sY,r];rfl
lemma rv(y:i):rY (pM y)=pM (ub,y.2):=by rw[rY,x_]
lemma uy:IsQuotientMap pM:=bR.isQuotientMap a9
lemma xG:ai rX:=by rw[uy.continuous_iff];have h:ai λy:i=>((y.1,vb):i):=(fe.prodMk ak:ai λy:Sp×Sp=>(y.1,vb));exact(bR.continuous.comp h).congr λy=>(pR y).symm
lemma xJ:ai sY:=by rw[uy.continuous_iff];have h:ai λy:i=>y.2:=cV;exact h.congr λy=>(x_ y).symm
lemma xH:ai rY:=by have h:ai λv:Sp=>((ub,v):i):=(ak.prodMk cZ:ai λv:Sp=>(ub,v));exact bR.continuous.comp<|h.comp xJ
lemma oM{c d:ac Sp S}{a b:Sp}(g:b.1.2=0\/XT (hS a)=0){e f:S}(h:c.symm e=a)(k:d.symm f=b):(bG aJ c d).symm ![e,f]=(a,b):=by have l:aJ.symm (a,b)=((a,b):i):=aJ.symm_apply_eq.2 (s6 a b g).symm;exact(aE aJ.symm (eP h k:(c.symm e,d.symm f)=(a,b))).trans l
lemma my{e₁ e₂:ac Sp S}{u v:Sp}(h:v.1.2=0\/XT (hS u)=0)(f:u∈e₁.source)(g:v∈e₂.source):((u,v):i)∈(bG aJ e₁ e₂).source/\bG aJ e₁ e₂ (u,v)=![e₁ u,e₂ v]:=by have d:(aJ ((u,v):i)).1=u:=aE lU<|s6 u v h;have e:(aJ ((u,v):i)).2=v:=aE ry<|s6 u v h;exact⟨(dD (y:=((u,v):i))).2 ⟨d.symm▸f,e.symm▸g⟩,(tF ((u,v):i)).trans<|congrArg₂ (λa b=>(![e₁ a,e₂ b]:C)) d e⟩
lemma vR:@pa i Mq _ _ (iQ aJ) pM rX:=by
 letI:=iQ aJ;refine⟨xG,λb=>?_⟩;obtain⟨a,e,f⟩:=cD (aJ b).1;obtain⟨d,k,l⟩:=cD (aJ b).2;obtain⟨c,m,g⟩:=cD vb;have n:b.1∈a.source:=f;obtain⟨p,q⟩:=my (e₁:=a) (gy tW) n g;have r:b∈(bG aJ a d).source:=dD.2 ⟨f,l⟩;refine⟨bG aJ a d,⟨a,e,d,k,d'⟩,r,bG aJ a c,⟨a,e,c,m,d'⟩,λs=>![s,c vb],λh=>h 0,(b.1,vb),?_,(bE Z S 0).contDiffAt,p,q.symm,pR b,?_⟩;.refine lO.2 λu=>?_;fin_cases u;exacts[dy,az]
 refine aw λh=>?_;rw[pR,pn,oM (gy tW) d'<|c.left_inv g]
lemma vS:@pa i Mq _ _ (iQ aJ) pM rY:=by
 letI:=iQ aJ;refine⟨xH,λd=>?_⟩;obtain⟨a,g,s⟩:=cD (aJ d).1;obtain⟨b,h,u⟩:=cD (aJ d).2;obtain⟨e,v,k⟩:=cD ub;obtain⟨c,l,m⟩:=cD d.2;obtain⟨x,y⟩:=my (e₂:=c) (gx tV) k m;have f:d∈(bG aJ a b).source:=dD.2 ⟨s,u⟩;have n:=(bG aJ a b).map_source f;have p:=(bG aJ a b).left_inv f;have q:((bG aJ a b).symm<|bG aJ a b d).2∈c.source:=by rw[p];exact m
 refine⟨bG aJ a b,⟨a,g,b,h,d'⟩,f,bG aJ e c,⟨e,v,c,l,d'⟩,λz=>![e ub,z],λr=>c ((bG aJ a b).symm r).2,(ub,d.2),?_,rx g h l n q,x,?_,rv d,?_⟩;.refine lO.2 λA=>?_;fin_cases A;exacts[az,dy]
 .exact(aE (λB:i=>(![e ub,c B.2]:C)) p).trans y.symm
 filter_upwards[(jH _ n).eventually (c.open_source.eventually_mem q)]with r D;rw[rv,oM (gx tV) (e.left_inv k)<|c.left_inv D]
section Kuenneth
variable[al C Mq]
lemma dZ.FH{D:Mq->Mq->Z}(h:dZ 2 D)(m:Mq):D m m=0:=by obtain⟨U,f,c,e⟩:=h m;rw[e.2.2 m c m c,fL]
lemma dZ.GN{m n p:Mq->Mq->Z}(q:dZ 2 m)(r:dZ 2 n)(s:dZ 2 p):dZ 2 λa b=>m a b-(n a b+p a b):=λd=>by obtain⟨u,v,x,e⟩:=q d;obtain⟨y,z,A,f⟩:=r d;obtain⟨B,D,E,g⟩:=s d;refine⟨u∩(y∩B),λc=>v c-(z c+D c),⟨x,A,E⟩,e.1.inter<|f.1.inter g.1,(e.2.1.mono bt).sub<|(f.2.1.mono λc h=>h.2.1).add<|g.2.1.mono λc h=>h.2.2,λa k b l=>?_⟩;simp only[e.2.2 a k.1 b l.1,f.2.2 a k.2.1 b l.2.1,g.2.2 a k.2.2 b l.2.2];ring
lemma xA{n:Mq->Mq->Z}(g:lz λc d:i=>n (pM c)<|pM d):lz n:=by
 obtain⟨b,h⟩:=g;have r:ai gY:=oq;have s:sj λa:i=>b (gY a)-b a:=by refine(ip _).2 λe=>?_;obtain⟨p,f,k⟩:=h e;obtain⟨D,q,u⟩:=h (gY e);filter_upwards[f,r.continuousAt.preimage_mem_nhds q]with a v x;have c:=k e (fy f) a v;have d:=u (gY e) (fy q) (gY a) x;simp only[vN]at c d;linarith
 have y:∀a:i,b (gY a)=b a:=λa=>by have:=s.apply_eq_of_preconnectedSpace a<|gY a;simp only[x8]at this;linarith
 have z:∀a:i,b (fw a9<|pM a)=b a:=λa=>by
  have g:pM a=pM (fw a9<|pM a):=(jQ a9<|pM a).symm;rcases iG.1 g with l|l;.rw[l]
  rw[l,y]
 refine⟨λm=>b<|fw a9 m,λm=>?_⟩;obtain⟨a,rfl⟩:=a9 m;obtain⟨p,f,k⟩:=h a;refine⟨pM '' p,bR.isLocalHomeomorph.isOpenMap.image_mem_nhds f,?_⟩;rintro _⟨c,A,rfl⟩_⟨d,B,rfl⟩;simp only[z];exact k c A d B
variable[aC 𝓘(Z,C) ∞ Mq]
lemma dZ.ww{f:Mq->Mq->Z}(q:dZ 2 f)(r:lz f):∃b,dh 2 Mq b/\∀l,j 2 (dl b) l=j 2 f l:=by
 obtain⟨b,m⟩:=r;refine⟨b,λa=>?_,λa=>?_⟩;.obtain⟨s,g,n,h⟩:=q a;obtain⟨u,d,k⟩:=m a;have p:s∈𝓝 a:=h.1.mem_nhds n;refine((h.2.1.contMDiffAt p).add<|H0 (c:=b a-g a)).congr_of_eventuallyEq ?_;filter_upwards[p,d]with e v x;have y:=k a (fy d) e x;rw[h.2.2 a n e v]at y;change b e=g e+(b a-g a);linarith
 obtain⟨u,d,k⟩:=m a;have z:bk (bq C a).symm<|bq C a a:=(bq C a).continuousAt_symm<|gK _ a;have A:=(bq C a).left_inv<|aL _ a;refine fP ?_;filter_upwards[z.preimage_mem_nhds (by rw[A];exact d)]with D B;exact(k a (fy d) _ B).symm
local instance instYPsi:al C i:=iQ aJ
variable{a:ac i C->C->C→L[Z]C→L[Z]Z}
def HX(b:iO pM a)(c:∀e∈bw C Mq,iD pM a e):g8 Z<|aX Mq:=AE vR b bR.continuous a9 c
def HY(b:iO pM a)(c:∀e∈bw C Mq,iD pM a e):g8 Z<|aX Mq:=AE vS b bR.continuous a9 c
lemma DH(k:iO pM a)(l:∀r∈bw C Mq,iD pM a r){u:aX Mq}(B:Cl u):∃D∈HX k l,∃e∈HY k l,Ex (u-(D+e)):=by
 obtain⟨b,f,r⟩:=B;have v:=vR.oy k bR.continuous a9 l f;have x:=vS.oy k bR.continuous a9 l f;have y:=f.GN v x;refine⟨j 2<|pl rX b,⟨b,f,λ_=>d'⟩,j 2<|pl rY b,⟨b,f,λ_=>d'⟩,?_⟩;have m:∀g h:Sp,rX (pM (g,h))=pM (g,vb):=λg h=>pR (g,h);have n:∀g h:Sp,rY (pM (g,h))=pM (ub,h):=λg h=>rv (g,h);have p:lz λc d:i=>(λc d=>b c d-(pl rX b c d+pl rY b c d)) (pM c)<|pM d:=by
  refine vl.AX (X:=Sp) (Y:=Sp) (λs=>?_) ub vb ⟨λ_=>0,λs=>⟨jB,Gl,λc _ d _=>?_⟩⟩ ⟨λ_=>0,λs=>⟨jB,Gl,λc _ d _=>?_⟩⟩;.obtain⟨E,K,F,q⟩:=y (pM s);refine⟨pM⁻¹' E,bR.continuous.continuousAt.preimage_mem_nhds<|q.1.mem_nhds F,λc z d A L p=>?_⟩;have M:=q.2.2 _ z _ A;have N:=q.2.2 _ A _ p;have Q:=q.2.2 _ z _ p;linarith
  .change b (pM (c,vb)) (pM (d,vb))-(b (rX<|pM (c,vb)) (rX<|pM (d,vb))+b (rY<|pM (c,vb)) (rY<|pM (d,vb)))=0-0;rw[m,m,n,n,f.FH];ring
  change b (pM (ub,c)) (pM (ub,d))-(b (rX<|pM (ub,c)) (rX<|pM (ub,d))+b (rY<|pM (ub,c)) (rY<|pM (ub,d)))=0-0;rw[m,m,n,n,f.FH];ring
 obtain⟨G,I,J⟩:=y.ww (xA p);refine⟨G,I,λe=>(J e).trans ?_⟩;have:=(f.af e).hasFDerivAt.sub<|(v.af e).hasFDerivAt.add (x.af e).hasFDerivAt;refine this.fderiv.trans ?_;change j 2 b e-(j 2 (pl rX b) e+j 2 (pl rY b) e)=_;rw[r];rfl
end Kuenneth
open scoped ComplexConjugate
lemma Bo{b:S}(l:b^2=(1/256:Z)\/b^2=-(1/256:Z)):∃(e:S→+*S)(f:S->S),aG Z ∞ e/\(∀d,e d=0->d=0)/\aG Z ∞ f/\f b≠0/\∀a,‖a‖<=1/8->lv a=e (a-b)*f a:=by
 have g:aG Z ∞<|BC S:=H7.contDiff;have m:b≠0:=by rintro rfl;rcases l with c|c<;>norm_num at c
 have n:aG Z ∞ λa:S=>a^2:=dy.pow 2;rcases l with c|c
 .refine⟨JW S,λa=>(a+b)*conj (a^2+(1/256:Z)),dy,λd h=>h,(dy.add az).mul<|g.comp<|n.add az,?_,λa k=>?_⟩;.refine gj (by rw[<-uA];exact gj dA m)<|(BD _).2 ?_;rw[c];norm_num
  .rw[nt k,sb,oF];linear_combination(conj<|a^2+(1/256:Z))*c
 refine⟨BC S,λa=>(a^2-(1/256:Z))*conj (a+b),g,λd h=>(J5 _).1 h,(n.sub az).mul<|g.comp<|dy.add az,?_,λa k=>?_⟩;.refine gj ?_ ((BD _).2<|by rw[<-uA];exact gj dA m);rw[c];norm_num
 have p:a^2+(1/256:Z)=(a-b)*(a+b):=by linear_combination c
 rw[nt k,sb,p,map_mul];ring
lemma Ad{h g:S->S}{b:Z}(l:0<b)(x:eN h (aV 0 b))(r:ao Z ∞ g 0)(y:eN g (aV 0 b))(s:∀a∈aV (0:S) b,h a^2=g a^2)(z:∀a∈aV (0:S) b,g a=0->a=0)(n:g 0=0):ao Z ∞ h 0:=by
 set p:ib S:={c|c.re<Z.log b}with E;have A:IsPreconnected p:=(convex_halfSpace_re_lt _).isPreconnected;have m:Gk bK p<|aV 0 b:=λc d=>by rw[zA,S.norm_exp];exact(Z.lt_log_iff_exp_lt l).1 d
 have u:h 0=0:=by have:=s 0<|b0 l;rw[n,Dd dA]at this;exact kT dA|>.1 this
 have v:∀a∈aV (0:S) b,a≠0->∃c∈p,bK c=a:=λa k e=>by refine⟨iZ a,?_,Ic e⟩;change(iZ a).re<Z.log b;rw[S.log_re];exact Z.log_lt_log (zz.2 e)<|zA.1 k
 have B:=A.eq_or_eq_neg_of_sq_eq (f:=h∘bK) (g:=g∘bK) (x.comp El.continuousOn m) (y.comp El.continuousOn m) (λc d=>s _<|m d) λ{c}d D=>wi c<|z _ (m d) D;rcases B with q|q
 .refine r.congr_of_eventuallyEq ?_;filter_upwards[eM (0:S) l]with a k;by_cases e:a=0;.rw[e,u,n]
  .obtain⟨c,d,rfl⟩:=v a k e;exact q d
 refine r.neg.congr_of_eventuallyEq ?_;filter_upwards[eM (0:S) l]with a k;change h a=-g a;by_cases e:a=0;.rw[e,u,n,lF]
 obtain⟨c,d,rfl⟩:=v a k e;exact q d
lemma wN{a:ac Sp S}(d:a∈eR){b:S}(c:b∈a.target):(a.symm b).1.2^2=sT (Pc a b):=by have e:(a.symm b).1.2^2=dV sT (hS<|a.symm b):=(a.symm b).2;rw[e,((bZ d).2 _<|a.map_target c).1,a.right_inv c,cQ gb]
lemma DQ{e:ac Sp S}(m:e∈eR){k:S}(p:k∈e.target):ao Z ∞ (λa=>(e.symm a).1.2) k:=by
 obtain⟨E,R⟩:=bZ m;have T:ai λU:Sp=>U.1.2:=cV.comp bJ;have F:eN (λa=>(e.symm a).1.2) e.target:=T.comp_continuousOn e.continuousOn_symm;by_cases q:sT (Pc e k)=0
 .obtain⟨rfl,b,G⟩:=eI m E (λr V=>(R r V).1) p q;have I:lv (bs b)=0:=by rw[G]at q;simpa[sT,gs]using q
  obtain⟨W,d,X,Y,aa,v,ad⟩:=Bo ((jI _).1 I);obtain⟨J,ae⟩:=(kd _).1 I;have ap:‖bs b‖=1/16:=by rw[ae,AI]
  obtain⟨aq,K⟩:=j6 (d<|bs b) Fk;have L:aG Z ∞ λa:S=>bs b+a^2:=az.add<|dy.pow 2;have M:aG Z ∞ λa:S=>d (bs b+a^2)/d (bs b):=(aa.comp L).div_const _;have ar:aG Z ∞ λa:S=>b+a^2:=az.add<|dy.pow 2;let s:S->S:=λa=>W a*(aq*bK (iZ (d (bs b+a^2)/d (bs b))/2));have N:∀a,d (bs b+a^2)/d (bs b)∈fC->ao Z ∞ s a:=λa l=>by have as:ao Z ∞ (λa=>iZ<|d (bs b+a^2)/d (bs b)) a:=bx a (g:=iZ) ((ud (n:=∞) l).restrict_scalars Z) M.contDiffAt;exact X.contDiffAt.mul<|bI.mul (as.div_const 2).cexp
  have ax:∀ᶠa:S in 𝓝 0,a∈e.target:=e.open_target.eventually_mem p;have ay:∀ᶠa:S in 𝓝 0,d (bs b+a^2)/d (bs b)∈fC:=M.continuous.continuousAt.eventually (rS.eventually_mem<|by simp[kS v,lX]);have aM:∀ᶠa:S in 𝓝 0,‖bs b+a^2‖<1/8:=by refine L.continuous.norm.continuousAt.eventually_lt db ?_;simp only[ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,Dd,cO];rw[ap];norm_num
  have aQ:∀ᶠa:S in 𝓝 0,sT (b+a^2)=lv (bs b+a^2):=by
   have aS:ja (λa:S=>b+a^2) (𝓝 0)<|𝓝 b:=by simpa using ar.continuous.tendsto 0
   filter_upwards[aS.eventually (ob (f:=lv) (c:=1) (λr y=>lw<|lK (by norm_num) y) b)]with a z;rw[sT,z];congr 1;rw[bs];ring
  obtain⟨bl,Q,u⟩:=Metric.eventually_nhds_iff_ball.1 (ax.and<|ay.and<|aM.and aQ);refine Ad (g:=s) Q (F.mono λa l=>(u a l).1) (N 0 (u 0<|b0 Q).2.1) (λa l=>(N a (u a l).2.1).continuousAt.continuousWithinAt) (λa l=>?_) (λa l aY=>?_) (by simp[s])
  .obtain⟨a0,a1,a2,a3⟩:=u a l;have A:=C1 a1;change(e.symm a).1.2^2=s a^2;have B:bK (iZ (d (bs b+a^2)/d (bs b))/2)^2=d (bs b+a^2)/d (bs b):=by rw[<-Gf,show((2:O):S)*(iZ (d (bs b+a^2)/d (bs b))/2)=iZ (d (bs b+a^2)/d (bs b))by push_cast;ring,Ic A]
   rw[wN m a0,G];change sT (b+a^2)=_;rw[a3,ad _ a2.le,eg,l8,l8,B,K,li _ v,JX]
  .refine Y a<|(i_.1 aY).resolve_right<|gj (λa4=>v ?_)<|wi _;rw[<-K,a4];simp
 have A:(e.symm k).1.2≠0:=λy=>q (by rw[<-wN m p,y];simp);have a':d8 S λa:S=>0+a^2:=(Gw 0).add<|lj.pow 2;have D:aG Z ∞ λr:C=>r 0:=bE Z S 0;have bb:bk (λh:C=>(e.symm<|h 0).1.2) ![k,0]:=fa (g:=λa=>(e.symm a).1.2) (f:=λh:C=>h 0) (F.continuousAt<|e.open_target.mem_nhds p) D.continuous.continuousAt;have bf:∀ᶠh:C in 𝓝 ![k,0],0+(e.symm<|h 0).1.2^2=sT (Pc e<|h 0):=by filter_upwards[D.continuous.continuousAt.eventually (e.open_target.eventually_mem (x:=(![k,0]:C) 0) p)]with h B;rw[od,wN m B]
 have z:=(lt a' bb (by simpa using A) bf).1<|(uz.comp<|E.aO.comp D).contDiffAt;have bh:aG Z ∞ λa:S=>(![a,0]:C):=lO.2 λJ=>by fin_cases J;exacts[dy,az]
 exact bx k (g:=λh:C=>(e.symm<|h 0).1.2) (f:=λa=>![a,0]) z bh.contDiffAt
lemma s7{a:ac Sp S}(d:a∈eR){c:S}(e:c∈a.target):ao Z ∞ (λb=>RR<|a.symm b) c:=by
 obtain⟨k,l⟩:=bZ d;have f:=DQ d e;have g:ao Z ∞ (λb=>hT<|hS<|a.symm b) c:=by refine(rL.comp k.aO).contDiffAt.congr_of_eventuallyEq ?_;filter_upwards[a.open_target.mem_nhds e]with b h;rw[(l _<|a.map_target h).1,a.right_inv h,pk];rfl
 have m:=(f.add g).mul<|(f.neg.add g).inv<|lN<|sQ<|a.symm c;exact m.congr_of_eventuallyEq<|aw λb=>div_eq_mul_inv _ _
variable{M:Type}[aj M][al (H 2->S) M]
def gh(R:M->S)(a b:M):Z:=(R b/R a).arg
lemma yK{b c a:S}(h:a≠0)(e:0<(b/a).re)(f:0<(c/a).re):(c/b).arg=(c/a).arg-(b/a).arg:=by
 have k:b/a≠0:=λd=>by rw[d]at e;simp at e
 have l:c/a≠0:=λd=>by rw[d]at f;simp at f
 have n:=iu.1<|mR.2<|gy e;have p:=iu.1<|mR.2<|gy f;have m:c/b=(c/a)*(b/a)⁻¹:=by rw[JY,div_mul_div_cancel₀ h]
 have g:(b/a)⁻¹.arg=-(b/a).arg:=by rw[Ie,ym];intro d;linarith[nR]
 rw[m,S.arg_mul l (J9 k)<|by rw[g];constructor<;>linarith,g];ring
variable{R:M->S}(hR:fA 𝓘(Z,H 2->S) 𝓘(Z,S) ∞ R)(h0:∀m,R m≠0)
include hR h0
lemma wY(m:M):m∈{a|0<(R a/R m).re}/\cm 2 (gh R) {a|0<(R a/R m).re} λa=>(R a/R m).arg:=by
 have d:ai λa=>R a/R m:=hR.continuous.div_const _;refine⟨by change 0<(R m/R m).re;rw[kS<|h0 m];exact pF,go ak<|dI.comp d,λa c=>?_,λa c p e=>yK (h0 m) c e⟩;have h:R a/R m∈fC:=gy c;have k:ao Z ∞ (λb:S=>(b/R m).arg)<|R a:=by have l:ao Z ∞ (λb:S=>(iZ<|b/R m).im)<|R a:=au.contDiff.contDiffAt.comp (R a)<|bx (R a) (g:=iZ) (f:=λb=>b/R m) ((ud (n:=∞) h).restrict_scalars Z)<|sK.div_const _;simpa only[IB]using l
 exact(gq a (g:=λb:S=>(b/R m).arg) (f:=R) k.contMDiffAt<|hR a).contMDiffWithinAt
lemma rj:dZ 2<|gh R:=λm=>⟨_,_,wY hR h0 m⟩
lemma tj[aC 𝓘(Z,H 2->S) ∞ M][jL M][Nonempty M](T:ch 2 M)(U:Ex (j 2<|gh R)):∃B:M->Z,ai B/\∀m,R m=‖R m‖*bK (B m*t):=by
 obtain⟨b,v,V⟩:=U;have W:∀m,∀ᶠd in 𝓝 m,gh R m d=b d-b m:=λm=>by
  obtain⟨X,D⟩:=wY hR h0 m;set Y:={d|0<(R d/R m).re};set a:=bq (H 2->S) m;have l:=a7 (H 2->S) m;have n:m∈a.source:=aL _ m;obtain⟨x,E⟩:=D.bu l;obtain⟨F,G⟩:=(fc v).bu l;have aa:a m∈a.target∩a.symm⁻¹' Y:=⟨a.map_source n,by rw[a_,a.left_inv n];exact X⟩;obtain⟨s,I,J⟩:=Metric.isOpen_iff.1 x _ aa;have ad:∀c∈aV (a m) s,w Z (λc=>(R (a.symm c)/R m).arg-b (a.symm c)) c=0:=λc p=>by
   have e:=J p;have y:a.symm c∈a.source:=a.map_target e.1;have K:=jj D l y e.2;have L:=jj (fc v) l y<|c7 _;rw[a.right_inv e.1]at K L;have q:=(E.contDiffAt<|x.mem_nhds e).differentiableAt (by simp);have r:=(G.contDiffAt<|F.mem_nhds ⟨e.1,c7 _⟩).differentiableAt (by simp);have q:aT Z (λc=>(R (a.symm c)/R m).arg) c:=q;have r:aT Z (λc=>b<|a.symm c) c:=r;refine Eq.trans (q.hasFDerivAt.sub r.hasFDerivAt).fderiv<|fo.2 ?_;set f:=a.symm c with a4;have ae:(bq (H 2->S) f).symm (bq (H 2->S) f f)∈a.source:=by rw[(bq (H 2->S) f).left_inv<|aL _ f];exact y
   have ap:=j4<|T _ (a7 _ f) a l _ (gK _ f) ae;ext aq;obtain⟨ar,rfl⟩:=ap aq;have as:=aE (λax:(H 2->S)→L[Z]Z=>ax ar)<|K.symm.trans<|(V f).symm.trans L;exact as
  have ay:t7 Z (λc=>(R (a.symm c)/R m).arg-b (a.symm c))<|aV (a m) s:=λc p=>by have e:=J p;have q:aT Z (λc=>(R (a.symm c)/R m).arg) c:=(E.contDiffAt<|x.mem_nhds e).differentiableAt (by simp);have r:aT Z (λc=>b<|a.symm c) c:=(G.contDiffAt<|F.mem_nhds ⟨e.1,c7 _⟩).differentiableAt (by simp);exact(q.sub r).differentiableWithinAt
  have aM:∀c∈aV (a m) s,(R (a.symm c)/R m).arg-b (a.symm c)=(R (a.symm<|a m)/R m).arg-b (a.symm<|a m):=λc p=>bL.is_const_of_fderiv_eq_zero (v6 (a m) s).isPreconnected ay ad p<|b0 I;filter_upwards[a.open_source.mem_nhds n,(a.continuousAt n).preimage_mem_nhds (eM _ I)]with d aQ aS;have aY:=aM _ aS;simp only[a.left_inv aQ,a.left_inv n,kS (h0 m),S.arg_one]at aY;change(R d/R m).arg=_;linarith
 have z:∀m,(‖R m‖:S)≠0:=λm=>Ek.2<|AT.2<|h0 m;have a0:sj λm=>R m/‖R m‖*bK (-(b m*t)):=by
  refine(ip _).2 λm=>?_;filter_upwards[W m]with d N;have h:=zC<|R d/R m;change(R d/R m).arg=_ at N;rw[N,norm_div]at h;have u:R d=‖R d‖/‖R m‖*bK ((b d-b m)*t)*R m:=by rw[<-Hy<|h0 m,<-h];push_cast;ring
  have A:bK ((b d-b m)*t)*bK (-(b d*t))=bK (-(b m*t)):=by rw[<-pI];congr 1;ring
  have a':=z d;have Q:=z m;calc R d/‖R d‖*bK (-(b d*t))=(‖R d‖/‖R m‖*bK ((b d-b m)*t)*R m)/‖R d‖*bK (-(b d*t)):=by rw[<-u]
   _=R m/‖R m‖*(bK ((b d-b m)*t)*bK (-(b d*t))):=by field_simp
   _=_:=by rw[A]
 obtain⟨g⟩:=‹Nonempty M›;set k:=R g/‖R g‖*bK (-(b g*t))with a1;have a2:‖k‖=1:=by
  have h:-((b g:S)*t)=((-b g:Z):S)*t:=by push_cast;ring
  rw[a1,v4,norm_div,h,o5,G_,norm_norm,kS<|AT.2<|h0 g,fW]
 refine⟨λm=>b m+k.arg,v.continuous.add ak,λm=>?_⟩;have h:R m/‖R m‖*bK (-(b m*t))=k:=a0.apply_eq_of_preconnectedSpace m g;have u:=zC k;rw[a2,GA,fW]at u;have A:bK (-(b m*t))*bK (b m*t)=1:=by rw[<-pI,neg_add_cancel,Hv]
 have a3:((b m+k.arg:Z):S)*t=b m*t+k.arg*t:=by push_cast;ring
 rw[a3,pI,u,<-h];have Q:=z m;calc R m=‖R m‖*(R m/‖R m‖)*(bK (-(b m*t))*bK (b m*t)):=by rw[A,jK,li _ Q]
  _=_:=by ring
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff Manifold
section Eta
variable[al C Mq][aC 𝓘(Z,C) ∞ Mq]
local instance instYPsi':al C i:=iQ aJ
variable{a:ac i C->C->C→L[Z]C→L[Z]Z}
def RX(m:Mq):S:=RR (fw a9 m).1
def RY(m:Mq):S:=RR<|sY m
omit[al C Mq][aC 𝓘(Z,C) ∞ Mq]in lemma tQ(y:i):RX (pM y)=RR y.1:=by
 have h:pM y=pM (fw a9<|pM y):=(jQ a9<|pM y).symm;rcases iG.1 h with r|r;.rw[RX,r]
 rw[RX,r];exact GK _
omit[al C Mq][aC 𝓘(Z,C) ∞ Mq]in lemma tR(y:i):RY (pM y)=RR y.2:=by rw[RY,x_]
lemma oB(k:iO pM a)(l:∀q∈bw C Mq,iD pM a q){c:Mq->S}(r:∀d:i,∃h∈bw C i,d∈h.source/\ao Z ∞ (λs=>c<|pM<|h.symm s) (h d)):fA 𝓘(Z,C) 𝓘(Z,S) ∞ c:=λb=>by obtain⟨d,rfl⟩:=a9 b;obtain⟨h,m,n,p⟩:=r d;have u:sn 𝓘(Z,C) 𝓘(Z,Z) ∞ (λb=>(c b).re)<|pM d:=jW k bR.continuous l m n<|av.contDiff.contDiffAt.comp _ p;have v:sn 𝓘(Z,C) 𝓘(Z,Z) ∞ (λb=>(c b).im)<|pM d:=jW k bR.continuous l m n<|au.contDiff.contDiffAt.comp _ p;have x:aG Z ∞ λe:Z×Z=>(e.1:S)+(e.2:S)*t:=(dv.contDiff.comp zp).add<|(dv.contDiff.comp zn).mul az;have y:=gq (pM d) (g:=λe:Z×Z=>(e.1:S)+(e.2:S)*t) (f:=λb=>((c b).re,(c b).im)) x.contMDiff.contMDiffAt<|u.prodMk_space v;exact y.congr_of_eventuallyEq<|aw λb=>(nK<|c b).symm
lemma s8(l:iO pM a)(m:∀n∈bw C Mq,iD pM a n):fA 𝓘(Z,C) 𝓘(Z,S) ∞ RX:=by refine oB l m λc=>?_;obtain⟨b,h,k⟩:=cD (aJ c).1;obtain⟨d,p,q⟩:=cD (aJ c).2;refine⟨bG aJ b d,⟨b,h,d,p,d'⟩,dD.2 ⟨k,q⟩,?_⟩;have r:=s7 h<|b.map_source k;refine(bx (bG aJ b d c) (g:=λs=>RR<|b.symm s) (f:=λe:C=>e 0) r (bE Z S 0).contDiffAt).congr_of_eventuallyEq<|aw λe=>?_;change RX (pM _)=RR (b.symm<|e 0);rw[tQ,pn]
lemma s9(r:iO pM a)(s:∀u∈bw C Mq,iD pM a u):fA 𝓘(Z,C) 𝓘(Z,S) ∞ RY:=by
 refine oB r s λe=>?_;obtain⟨b,l,v⟩:=cD (aJ e).1;obtain⟨c,m,x⟩:=cD (aJ e).2;obtain⟨d,n,y⟩:=cD e.2;have h:e∈(bG aJ b c).source:=dD.2 ⟨v,x⟩;have p:=(bG aJ b c).map_source h;have z:=(bG aJ b c).left_inv h;have k:((bG aJ b c).symm<|bG aJ b c e).2∈d.source:=by rw[z];exact y
 refine⟨bG aJ b c,⟨b,l,c,m,d'⟩,h,?_⟩;refine(bx (bG aJ b c e) (g:=λA=>RR<|d.symm A) (f:=λq:C=>d ((bG aJ b c).symm q).2) (s7 n<|d.map_source k)<|rx l m n p k).congr_of_eventuallyEq ?_;filter_upwards[(jH _ p).eventually (d.open_source.eventually_mem k)]with q B;change RY (pM _)=RR (d.symm<|d _);rw[tR,d.left_inv B]
omit[al C Mq][aC 𝓘(Z,C) ∞ Mq]in lemma A1(m:Mq):RX m≠0:=rf _
omit[al C Mq][aC 𝓘(Z,C) ∞ Mq]in lemma A2(m:Mq):RY m≠0:=rf _
lemma HJ(k:ch 2 Mq)(f:iO pM a)(g:∀h∈bw C Mq,iD pM a h):j 2 (gh RX)∈HX f g/\¬Ex (j 2<|gh RX):=by
 have h:pl rX (gh RX)=gh RX:=by
  have c:∀d,RX (rX d)=RX d:=λd=>by obtain⟨e,rfl⟩:=a9 d;exact(aE RX<|pR e).trans<|(tQ ((e.1,vb):i)).trans (tQ e).symm
  funext q r;rw[pl,gh,gh,c,c]
 refine⟨⟨gh RX,rj (s8 f g) A1,λe=>by rw[h]⟩,λc=>?_⟩;obtain⟨l,m,n⟩:=tj (s8 f g) A1 k c;have p:ai λb:Sp=>((b,vb):i):=(cZ.prodMk ak:ai λb:Sp=>(b,vb));refine wV ⟨λb=>l<|pM (b,vb),m.comp<|bR.continuous.comp p,λb=>?_⟩;have:=n<|pM (b,vb);rwa[show RX (pM (b,vb))=RR b from tQ (b,vb)]at this
lemma HK(k:ch 2 Mq)(f:iO pM a)(g:∀h∈bw C Mq,iD pM a h):j 2 (gh RY)∈HY f g/\¬Ex (j 2<|gh RY):=by
 have h:pl rY (gh RY)=gh RY:=by
  have c:∀d,RY (rY d)=RY d:=λd=>by obtain⟨e,rfl⟩:=a9 d;exact(aE RY<|rv e).trans<|(tR ((ub,e.2):i)).trans (tR e).symm
  funext q r;rw[pl,gh,gh,c,c]
 refine⟨⟨gh RY,rj (s9 f g) A2,λe=>by rw[h]⟩,λc=>?_⟩;obtain⟨l,m,n⟩:=tj (s9 f g) A2 k c;have p:ai λb:Sp=>((ub,b):i):=(ak.prodMk cZ:ai λb:Sp=>(ub,b));refine wV ⟨λb=>l<|pM (ub,b),m.comp<|bR.continuous.comp p,λb=>?_⟩;have:=n<|pM (ub,b);rwa[show RY (pM (ub,b))=RR b from tR (ub,b)]at this
end Eta
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff
def Aw(x:S):Z:=1-fb ((256*‖x‖^2-36)/2)
lemma DB{x:S}(h:‖x‖<=3/8):Aw x=1:=by rw[Aw,dW<|by nlinarith[b5 x],fJ]
lemma EL{x:S}(h:7/16<=‖x‖):Aw x=0:=by rw[Aw,dp<|by nlinarith[b5 x],fL]
lemma ts:aG Z ∞ Aw:=az.sub<|dt.comp<|((az.mul<|jf Z).sub az).div_const _
def rm(l:S→L[Z]Z)(x:S):Z:=-(Aw x*l x)
def kF(l:S→L[Z]Z)(z:S):Z:=l z+gs (rm l) z
lemma rn(l:S→L[Z]Z)(x:S)(h:7/16<=‖x‖):rm l x=0:=by rw[rm,EL h];simp
lemma yR(l:S→L[Z]Z):aG Z ∞<|kF l:=l.contDiff.add<|jc (rn l) (ts.mul l.contDiff).neg
lemma Av(l:S→L[Z]Z)(z:S)(m n:P):kF l (z+m+n*t)=kF l z+l (m+n*t):=by rw[kF,jb,kF,l9 z,ie];ring
lemma EJ(l:S→L[Z]Z)(z:S):kF l z=l (bs z)+rm l (bs z)+l ((du z.re:P)+(du z.im:P)*t):=by
 have h:l z=l (bs z)+l ((du z.re:P)+(du z.im:P)*t):=by rw[<-ie,<-l9];exact aE l<|qO z
 rw[kF,h,gs];ring
lemma yS(l:S→L[Z]Z){x:S}(h:‖x‖<=3/8):l x+rm l x=0:=by rw[rm,DB h];ring
lemma FM(b:S→L[Z]Z)(c:Z)(a:S):kF b (Rp c a)=kF b a:=by
 obtain⟨l,p⟩:=oc c (fd a).1 (fd a).2;have k:kF b (bs a+dR c (bs a))=b (bs a)+rm b (bs a):=by
  by_cases e:‖bs a‖<=3/8
  .have f:‖bs a+dR c (bs a)‖<=3/8:=by rw[ng];exact e
   have g:=(bQ _).trans f;have h:=(bn _).trans f;have d:=wG (rn b) (m:=0) (n:=0) (z:=bs a+dR c (bs a)) (by simpa using g.trans_lt (by norm_num)) (by simpa using h.trans_lt (by norm_num));simp only[J',iS,fJ]at d;rw[kF,d,yS b f,yS b e]
  rw[mn c (jn.1 e).le,cO];have g:=(fd a).1;have h:=(fd a).2;have d:=wG (rn b) (m:=0) (n:=0) (z:=bs a) (by simpa using g.trans_lt (by norm_num)) (by simpa using h.trans_lt (by norm_num));simp only[J',iS,fJ]at d;rw[kF,d]
 rw[nU,Av,k,<-EJ]
open scoped Manifold
lemma iO.ox{f c:Type}[aj f][aj c][al C f]{d:f->c}{g:ac f C->C->C→L[Z]C→L[Z]Z}(h:iO d g)(k:Ia d)(l:ed d):∃m:al C c,aC 𝓘(Z,C) ∞ c/\ch 2 c/\m.atlas={a|iD d g a}:=by
 have n:∀b:c,∃a,b∈a.source/\iD d g a:=λb=>by obtain⟨r,rfl⟩:=l b;exact h.yp k r
 letI m:al C c:={atlas:={a|iD d g a},chartAt:=λb=>(n b).choose,mem_chart_source:=λb=>(n b).choose_spec.1,chart_mem_atlas:=λb=>(n b).choose_spec.2};refine⟨m,sJ _ _ _ λa q p s=>?_,λa p z u v e x=>(iD.vf h k.continuous l p u e x).2,d'⟩;have y:be Z ∞ (q∘a.symm) (a.symm.trans q).source:=λv e=>by rw[aU]at e;exact(iD.vf h k.continuous l p s e.1 e.2).1.contDiffWithinAt
 simpa using y
structure YS(A d:Z)[al C Mq][al C i]:Prop where
 dM:ch 2 Mq
 dY:ch 2 i
 nZ:@iO i Mq _ (iQ aJ) pM (Om A d)
 mh:∀e∈bw C Mq,@iD i Mq _ _ (iQ aJ) pM (Om A d) e
 kc:∀c∈tk aJ,KC (M:=i) c
 om:∀c∈tk aJ,∀y∈c.source,∀u v,sf (Lc c y u) (Lc c y v)=Om A d c (c y) u v
 wz:∀h:ac i Mq,(∀y,h y=pM y)->∀e∈bw C Mq,h.trans e∈bw C i
section
variable[al C Mq][al C i][aC 𝓘(Z,C) ∞ Mq][aC 𝓘(Z,C) ∞ i]{A a:Z}
lemma YS.nW(h:YS A a)(b:i):∃(c:ac i Mq)(d:ac Mq C),(∀b,c b=pM b)/\b∈c.source/\d∈bw C Mq/\pM b∈d.source/\c.trans d∈bw C i/\b∈(c.trans d).source:=by
 obtain⟨c,f,k⟩:=bR.isLocalHomeomorph b;have e:∀b,c b=pM b:=λb=>by rw[k]
 have g:=a7 C<|pM b;refine⟨c,_,e,f,g,aL _ _,h.wz c e _ g,?_⟩;rw[aU];exact⟨f,by rw[a_,e];exact aL _ _⟩
lemma YS.Cd(k:YS A a):fA 𝓘(Z,C) 𝓘(Z,C) ∞ pM:=λc=>by obtain⟨d,b,e,u,l,m,p,f⟩:=k.nW c;have q:=(fY (I:=𝓘(Z,C)) (n:=∞)<|c_ p).contMDiffAt<|(d.trans b).open_source.mem_nhds f;have r:=(mb (I:=𝓘(Z,C)) (n:=∞)<|c_ l).contMDiffAt<|b.open_target.mem_nhds<|b.map_source m;have s:(d.trans b) c=b (pM c):=aE b<|e c;refine(gq c (by rw[s];exact r) q).congr_of_eventuallyEq ?_;filter_upwards[(d.trans b).open_source.mem_nhds f]with g h;rw[aU]at h;change pM g=b.symm (b<|d g);rw[b.left_inv h.2,e]
lemma YS.zR(l:YS A a){c:i}{d:ac i Mq}(e:∀c,d c=pM c)(m:c∈d.source):sn 𝓘(Z,C) 𝓘(Z,C) ∞ d.symm<|pM c:=by
 set b:=bq C (pM c);have g:b∈bw C Mq:=a7 _ _;have f:pM c∈b.source:=aL _ _;have p:=l.wz d e b g;have q:c∈(d.trans b).source:=by rw[aU];exact⟨m,by rw[a_,e];exact f⟩
 have r:=(fY (I:=𝓘(Z,C)) (n:=∞)<|c_ g).contMDiffAt<|b.open_source.mem_nhds f;have h:=(mb (I:=𝓘(Z,C)) (n:=∞)<|c_ p).contMDiffAt<|(d.trans b).open_target.mem_nhds<|(d.trans b).map_source q;have s:(d.trans b) c=b (pM c):=aE b<|e c;rw[s]at h;refine(gq (pM c) h r).congr_of_eventuallyEq ?_;filter_upwards[b.open_source.mem_nhds f]with k u;change d.symm k=d.symm (b.symm<|b k);rw[b.left_inv u]
def gr(D:Mq->Mq->Z)(c b:i):Z:=D (pM c)<|pM b
lemma YS.ti(b:YS A a){d:Mq->Mq->Z}{e:ib Mq}{f:Mq->Z}(c:cm 2 d e f):cm 2 (gr d) (pM⁻¹' e)<|f∘pM:=⟨c.1.preimage bR.continuous,c.2.1.comp b.Cd.contMDiffOn λ_ b=>b,λk g l h=>c.2.2 _ g _ h⟩
lemma YS.m5(c:YS A a){b:Mq->Mq->Z}(d:dZ 2 b):dZ 2<|gr b:=λe=>by obtain⟨h,k,f,g⟩:=d (pM e);exact⟨_,_,f,c.ti g⟩
lemma YS.Ap(e:YS A a){g h:Mq->Mq->Z}(u:dZ 2 g)(v:dZ 2 h)(c:i):br 2 (gr g) (gr h) c=br 2 g h (pM c):=by
 obtain⟨d,b,k,x,y,l,z,B⟩:=e.nW c;obtain⟨K,D,m,n⟩:=u (pM c);obtain⟨L,E,p,q⟩:=v (pM c);rw[kE e.dM n q y l m p,kE e.dY (e.ti n) (e.ti q) z B m p];have F:(d.trans b) c=b (pM c):=aE b<|k c;have r:∀f:Mq->Z,(f∘pM)∘(d.trans b).symm=ᶠ[𝓝 (b<|pM c)]f∘b.symm:=λf=>by
  have G:ja b.symm (𝓝<|b<|pM c)<|𝓝<|pM c:=by have:=b.continuousAt_symm<|b.map_source l;rwa[bk,b.left_inv l]at this
  have I:d.target∈𝓝 (pM c):=d.open_target.mem_nhds (by rw[<-k];exact d.map_source x);filter_upwards[G.eventually I]with s J;change f (pM<|d.symm<|b.symm s)=f (b.symm s);rw[<-k,d.right_inv J]
 rw[pb,pb,F,(r D).fderiv_eq,(r E).fderiv_eq]
lemma YS.Dw(n:YS A a){d e f g:Mq->Mq->Z}(h:dZ 2 d)(k:dZ 2 e)(l:dZ 2 f)(m:dZ 2 g)(b:i):a6 (j 2 (gr d) b) (j 2 (gr e) b) (j 2 (gr f) b) (j 2 (gr g) b)=a6 (j 2 d<|pM b) (j 2 e<|pM b) (j 2 f<|pM b) (j 2 g<|pM b):=by have c:=λ{p q}(r:dZ 2 p)(s:dZ 2 q)=>n.Ap r s b;simp only[br]at c;rw[a6,a6,c h k,c l m,c h l,c k m,c h m,c k l]
end
def rr(a:a5):Z:=(Fm (1:Z) (-(1/2)) a:Z)
lemma zf{x:Z}(h:|x|<1/2):rr (x:a5)=x:=by have c:=iu.1 h;have d:x∈Ioc (-(1/2):Z) (-(1/2)+1):=⟨c.1,by linarith⟩;have e:Fm (1:Z) (-(1/2)) (x:a5)=⟨x,d⟩:=(Equiv.apply_eq_iff_eq_symm_apply _).2 d';rw[rr,e]
variable{M:Type}
def Dc(a:M->a5)(b c:M):Z:=rr<|a c-a b
variable[aj M][al (H 2->S) M]
lemma wl{e:M->a5}{b:ib M}{c:M->Z}(k:bF b)(l:f5 𝓘(Z,H 2->S) 𝓘(Z,Z) ∞ c b)(f:∀a∈b,e a=(c a:a5))(m:∀a∈b,∀d∈b,|c d-c a|<1/2):cm 2 (Dc e) b c:=⟨k,l,λa g d h=>by rw[Dc,f a g,f d h,<-xk,zf<|m a g d h]⟩
def rB(d:M->a5):Prop:=∀y,∃(V:ib M)(F:M->Z),bF V/\y∈V/\f5 𝓘(Z,H 2->S) 𝓘(Z,Z) ∞ F V/\∀a∈V,d a=(F a:a5)
lemma qe{φ:M->a5}{a:ib M}{b:M->Z}(h:bF a){d:M}(k:d∈a)(f:f5 𝓘(Z,H 2->S) 𝓘(Z,Z) ∞ b a)(l:∀c∈a,φ c=(b c:a5)):∃g⊆a,d∈g/\cm 2 (Dc φ) g b:=by have m:bF<|a∩b⁻¹' aV (b d) (1/4):=f.continuousOn.isOpen_inter_preimage h bL;refine⟨_,bt,⟨k,by rw[a_];exact b0<|by norm_num⟩,wl m (f.mono bt) (λc e=>l c e.1) λc e r n=>?_⟩;have p:=e.2;have q:=n.2;rw[a_,g9,kQ,iu]at p q;rw[iu];constructor<;>linarith
lemma rB.DT{a:M->a5}(c:rB a):nT a<|j 2<|Dc a:=by refine⟨_,λd=>?_,λ_=>d'⟩;obtain⟨r,e,f,g,h,b⟩:=c d;obtain⟨k,l,m,n⟩:=qe f g h b;exact⟨k,e,m,n,λp q=>b p<|l q⟩
lemma rB.oy{a:M->a5}(b:rB a):dZ 2<|Dc a:=λc=>by obtain⟨n,d,e,f,g,h⟩:=b c;obtain⟨k,p,l,m⟩:=qe e f g h;exact⟨k,d,l,m⟩
variable[aC 𝓘(Z,H 2->S) ∞ M]
lemma KC.g_{a:ac M (H 2->S)}(e:KC a){b:ib (H 2->S)}(f:bF b){c:(H 2->S)->Z}(g:be Z ∞ c b):f5 𝓘(Z,H 2->S) 𝓘(Z,Z) ∞ (c∘a)<|a.source∩a⁻¹' b:=λh d=>(gq h (g.contDiffAt<|f.mem_nhds d.2).contMDiffAt<|e.bW d.1).contMDiffWithinAt
lemma uT{φ:M->a5}{a:ac M (H 2->S)}(h:KC a){c:M}(f:c∈a.source){d:ib (H 2->S)}(k:bF d)(l:a c∈d){e:(H 2->S)->Z}(m:be Z ∞ e d)(n:∀b∈d,b∈a.target->φ (a.symm b)=(e b:a5)):(j 2 (Dc φ) c).comp (Lc a c)=w Z e (a c):=by
 have p:bF<|a.source∩a⁻¹' d:=a.isOpen_inter_preimage k;obtain⟨v,x,q,r⟩:=qe (φ:=φ) p ⟨f,l⟩ (h.g_ k m) λs g=>by have:=n (a s) g.2<|a.map_source g.1;rwa[a.left_inv g.1]at this
 rw[kG h r q f];refine fP ?_;filter_upwards[a.open_target.mem_nhds (a.map_source f)]with b u;change e (a<|a.symm b)=e b;rw[a.right_inv u]
lemma rB.GH{d:M->a5}(g:∀b,∃a:ac M (H 2->S),KC a/\b∈a.source/\∃c:(H 2->S)->Z,aG Z ∞ c/\∀e∈a.target,d (a.symm e)=(c e:a5)):rB d:=λb=>by obtain⟨a,h,k,c,l,m⟩:=g b;have:=h.g_ jJ l.contDiffOn;rw[vd,Gm]at this;exact⟨_,_,a.open_source,k,this,λn f=>by have:=m (a n)<|a.map_source f;rwa[a.left_inv f]at this⟩
lemma Cr{l m:M->a5}{G:M->Z}(r:∀c,∃a:ac M (H 2->S),KC a/\c∈a.source/\∃e d:(H 2->S)->Z,aG Z ∞ e/\aG Z ∞ d/\∀b∈a.target,l (a.symm b)=(e b:a5)/\m (a.symm b)=((e b+d b:Z):a5)/\G (a.symm b)=d b):Ex<|j 2 (Dc m)-j 2 (Dc l):=by
 have s:fA 𝓘(Z,H 2->S) 𝓘(Z,Z) ∞ G:=λc=>by obtain⟨a,g,f,e,d,n,p,h⟩:=r c;have q:=(g.g_ jJ p.contDiffOn).contMDiffAt (x:=c) (by rw[vd,Gm];exact a.open_source.mem_nhds f);refine q.congr_of_eventuallyEq ?_;filter_upwards[a.open_source.mem_nhds f]with v u;have:=(h (a v)<|a.map_source u).2.2;rwa[a.left_inv u]at this
 refine⟨G,s,λc=>?_⟩;obtain⟨a,g,f,e,d,n,p,h⟩:=r c;refine g.uo f ?_;have q:=uT (φ:=l) g f jJ (c7 _) n.contDiffOn λb _ k=>(h b k).1;have y:=uT (φ:=m) g f jJ (c7 _) (n.add p).contDiffOn λb _ k=>(h b k).2.1;have z:=kG g (fc s) (c7 c) f;have A:G∘a.symm=ᶠ[𝓝 (a c)]d:=by filter_upwards[a.open_target.mem_nhds (a.map_source f)]with b k;exact(h b k).2.2
 rw[z,A.fderiv_eq];change _=(j 2 (Dc m) c-j 2 (Dc l) c).comp (Lc a c);rw[IC,q,y];have B:w Z (λb=>e b+d b) (a c)=w Z e (a c)+w Z d (a c):=fderiv_add (n.contDiffAt.differentiableAt<|by simp) (p.contDiffAt.differentiableAt<|by simp);change _=w Z (λb=>e b+d b) (a c)-_;rw[B,eg]
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
def Qp(G:S->Z):Prop:=aG Z ∞ G/\∀z(m n:P),((G (z+m+n*t):Z):a5)=(G z:a5)
def ph(G:S->Z)(b:T2):a5:=dV (λz=>(G z:a5)) b
lemma j3{G:S->Z}(h:Qp G)(z:S):ph G (qT z)=(G z:a5):=cQ h.2 z
lemma uw(x:Z)(k:P):((x+k:Z):a5)=(x:a5):=by rw[rl];exact⟨-k,by push_cast;ring⟩
def jD(l:S→L[Z]Z):Prop:=∀m n:P,∃k:P,l (m+n*t)=k
lemma co:jD av:=λm n=>⟨m,by simp⟩
lemma cn:jD au:=λm n=>⟨n,by simp⟩
lemma jD.qp{l:S→L[Z]Z}(h:jD l):Qp l:=⟨l.contDiff,λz m n=>by obtain⟨k,e⟩:=h m n;rw[l9,ie,e,uw]⟩
lemma jD.vp{l:S→L[Z]Z}(h:jD l):Qp<|kF l:=⟨yR l,λz m n=>by obtain⟨k,e⟩:=h m n;rw[Av,e,uw]⟩
def tt(b:H 3)(y:i):T2:=![hS y.1,hS y.2,hS (aJ y).2] b
def la(b:H 3)(Q:C):S:=![Q 0,c6 Q 1,Q 1] b
lemma tC(a:H 3):aG Z ∞<|la a:=by fin_cases a;exacts[bE Z S (0:H 2),(bE Z S (1:H 2)).comp gE,bE Z S (1:H 2)]
lemma oX{b a:ac Sp S}(h:b∈eR)(e:a∈eR)(d:H 3){c:C}(f:c∈(bG aJ b a).target):tt d ((bG aJ b a).symm c)=qT (la d<|PP (Pc b) (Pc a) c):=by
 obtain⟨k,l⟩:=jq h e f;fin_cases d;.exact k
 .exact l
 change hS (aJ _).2=qT (Pc a<|c 1);rw[fT,aJ.apply_symm_apply];have g:=(d6.1 f).2;have m:=((bZ e).2 _<|a.map_target g).1;rwa[a.right_inv g]at m
def lH(G:S->Z)(b:H 3)(c d:ac Sp S)(x:C):Z:=G<|la b<|PP (Pc c) (Pc d) x
lemma oa{G:S->Z}(h:aG Z ∞ G)(b:H 3){c d:ac Sp S}(f:c∈eR)(g:d∈eR):aG Z ∞<|lH G b c d:=h.comp<|(tC b).comp<|dj (bZ f).1 (bZ g).1
lemma iz(y:i):∃b∈eR,∃c∈eR,y∈(bG aJ b c).source:=by obtain⟨b,d,e⟩:=cD (aJ y).1;obtain⟨c,f,g⟩:=cD (aJ y).2;exact⟨b,d,c,f,dD.2 ⟨e,g⟩⟩
def pY(G:S->Z)(b:H 3)(y:i):a5:=ph G<|tt b y
variable[al C Mq][al C i][aC 𝓘(Z,C) ∞ i]{A a:Z}
def XF(G:S->Z)(c:H 3):aX i:=j 2<|Dc<|pY G c
omit[al C Mq][al C i][aC 𝓘(Z,C) ∞ i]in lemma oR{d:S->Z}(g:Qp d)(e:H 3){b c:ac Sp S}(h:b∈eR)(k:c∈eR){f:C}(l:f∈(bG aJ b c).target):pY d e ((bG aJ b c).symm f)=(lH d e b c f:a5):=by rw[pY,oX h k e l,j3 g];rfl
lemma YS.yF(k:YS A a){c:S->Z}(f:Qp c)(b:H 3):rB<|pY c b:=rB.GH λl=>by obtain⟨g,d,h,e,m⟩:=iz l;exact⟨_,k.kc _ ⟨g,d,h,e,d'⟩,m,lH c b g h,oa f.1 b d e,λp n=>oR f b d e n⟩
lemma YS.oJ(h:YS A a){G:S->Z}(e:Qp G)(c:H 3):Cl<|XF G c:=⟨_,(h.yF e c).oy,λ_=>d'⟩
lemma YS.mZ(l:YS A a){f:S->Z}(k:Qp f)(d:H 3){b c:ac Sp S}(g:b∈eR)(h:c∈eR){e:i}(m:e∈(bG aJ b c).source):(XF f d e).comp (Lc (bG aJ b c) e)=w Z (lH f d b c) (bG aJ b c e):=uT (l.kc _ ⟨b,g,c,h,d'⟩) m jJ (c7 _) (oa k.1 d g h).contDiffOn λp _ n=>oR k d g h n
lemma YS.qA(m:YS A a){c:S→L[Z]Z}(l:jD c)(b:H 3):Ex<|XF (kF c) b-XF c b:=by refine Cr (G:=λf=>dV (gs<|rm c)<|tt b f) λf=>?_;obtain⟨g,d,h,e,n⟩:=iz f;refine⟨_,m.kc _ ⟨g,d,h,e,d'⟩,n,lH c b g h,lH (gs<|rm c) b g h,oa c.contDiff b d e,oa (jc (rn c) (ts.mul c.contDiff).neg) b d e,λp k=>⟨oR l.qp b d e k,oR l.vp b d e k,?_⟩⟩;simp only[oX d e b k];exact cQ (jb _) _
lemma YS.ri(u:YS A a){b:S→L[Z]Z}(p:jD b):Ex<|XF b 2-XF b 1:=by
 refine Cr (G:=λk=>b<|t*dV (λm=>(ss m.re:S)) (tt 1 k)*XT (tt 0 k)) λk=>?_;obtain⟨g,d,h,e,v⟩:=iz k;have x:aG Z ∞ λc:C=>b<|t*(ss (c6 c 1).re:S)*XX (c 0):=by have y:aG Z ∞ λc:C=>((ss (c6 c 1).re:Z):S):=dv.contDiff.comp<|fE.comp<|av.contDiff.comp<|(bE Z S (1:H 2)).comp gE;exact b.contDiff.comp<|(az.mul y).mul<|nE.comp<|bE Z S (0:H 2)
 refine⟨_,u.kc _ ⟨g,d,h,e,d'⟩,v,lH b 1 g h,λl=>b<|t*(ss (c6 (PP (Pc g) (Pc h) l) 1).re:S)*XX (PP (Pc g) (Pc h) l 0),oa b.contDiff 1 d e,x.comp<|dj (bZ d).1 (bZ e).1,λl n=>⟨oR p.qp 1 d e n,?_,?_⟩⟩
 .rw[oR p.qp 2 d e n];congr 1;set c:=PP (Pc g) (Pc h) l;have q:=fN (jE c) 1;rw[yv,jS]at q;change b (c 1)=b (c6 c 1)+_;rw[<-ie];conv_lhs=>rw[<-q]
  rw[iF]
 simp only[oX d e _ n,rh];rw[cQ (f:=λm:S=>(ss m.re:S)) λr s z=>by
  have:(r+s+z*t).re=r.re+s:=by simp
  rw[this,vU]];rfl
def gP(a:Z)(y:i):Z:=dV (λc=>dV (λz=>QQ ![z,c])<|tt 0 y) (tt 1 y)+a*(dV bp (tt 0 y)+dV bp (tt 2 y))
omit[al C Mq][al C i][aC 𝓘(Z,C) ∞ i]in lemma Ax(a:Z){d e:ac Sp S}(n:d∈eR)(p:e∈eR){g:C}(q:g∈(bG aJ d e).target):VV A a (Pc d) (Pc e) g=HH A (PP (Pc d) (Pc e) g)+gP a ((bG aJ d e).symm g):=by
 have r:∀b c(h k:P),QQ ![c+h+k*t,b]=QQ ![c,b]:=λb c h k=>by have:=rd ![c,b] h k 0 0;rw[<-this];congr 1;ext m;fin_cases m<;>simp[gO,l9]
 have s:∀c b(h k:P),QQ ![c,b+h+k*t]=QQ ![c,b]:=λc b h k=>by have:=rd ![c,b] 0 0 h k;rw[<-this];congr 1;ext m;fin_cases m<;>simp[gO,l9]
 simp only[gP,oX n p _ q,cQ Ck];have u:∀l:S,(λb=>dV (λc=>QQ ![c,b])<|qT l)=λb=>QQ ![l,b]:=λl=>dB λb=>cQ (f:=λc=>QQ ![c,b]) (r b) l;rw[u];rw[cQ (f:=λb=>QQ ![la 0 (PP (Pc d) (Pc e) g),b])<|s _,VV,UU];have v:(![la 0 (PP (Pc d) (Pc e) g),la 1 (PP (Pc d) (Pc e) g)]:C)=c6 (PP (Pc d) (Pc e) g):=dB<|rR.2 ⟨(jS<|PP (Pc d) (Pc e) g).symm,d'⟩;rw[v,l9];rfl
lemma YS.Cc(m:YS A a)(d:Z):dh 2 i<|gP d:=λg=>by obtain⟨b,e,c,f,h⟩:=iz g;have n:=m.kc _ ⟨b,e,c,f,d'⟩;have p:=(bG aJ b c).map_source h;obtain⟨q,r⟩:=d6.1 p;have s:ao Z ∞ (λk=>VV A d (Pc b) (Pc c) k-HH A (PP (Pc b) (Pc c) k))<|bG aJ b c g:=(on A d e f q r).sub<|((iE A).comp<|dj (bZ e).1 (bZ f).1).contDiffAt;refine(gq g s.contMDiffAt<|n.bW h).congr_of_eventuallyEq ?_;filter_upwards[(bG aJ b c).open_source.mem_nhds h]with u l;have:=Ax (A:=A) d e f<|(bG aJ b c).map_source l;rw[(bG aJ b c).left_inv l]at this;change _=VV A d _ _ _-_;rw[this];ring
lemma YS.AV(v:YS A a):∃(y:Type)(_:j' y)(p q:y->i->Z),(∀g,dh 2 i<|p g)/\(∀g,dh 2 i<|q g)/\∀(b:i)(e f:C),sf e f=A*(XF av 0 b e*XF au 0 b f-XF av 0 b f*XF au 0 b e)+(XF av 2 b e*XF au 2 b f-XF av 2 b f*XF au 2 b e)+cd*((XF av 0 b e*XF av 2 b f-XF av 0 b f*XF av 2 b e)+(XF au 0 b e*XF au 2 b f-XF au 0 b f*XF au 2 b e))+∑g,(j 2 (dl<|p g) b e*j 2 (dl<|q g) b f-j 2 (dl<|p g) b f*j 2 (dl<|q g) b e):=by
 obtain⟨m,D⟩:=@mM 2 i _ (iQ aJ) (tr aJ) _;have r:∀h,KC<|m.aA h:=λh=>v.kc _<|D h;have E:=v.Cc a;have X:=Ee (J:=Jg m) (λs=>by obtain⟨h,n⟩:=m.jh s;exact⟨_,r h,n,λb F=>oI r F⟩)<|bU E;obtain⟨y,Y,p,q,K,L,aa⟩:=X.B5;refine⟨y,Y,p,q,K,L,λb M N=>?_⟩;obtain⟨h,n⟩:=m.jh b;obtain⟨Q,T⟩:=(r h).qv n;obtain⟨e,rfl⟩:∃e,Lc (m.aA h) b e=M:=by rw[<-T];exact Q.surjective M
 obtain⟨f,rfl⟩:∃f,Lc (m.aA h) b f=N:=by rw[<-T];exact Q.surjective N
 rw[v.om _ (D h) b n];have ad:=D h;have U:=r h;have ae:∀b∈(m.aA h).source,Jc (m.aA h) b (j 2 (dl<|gP a) b)=∑g,p g b•j 2 (dl<|q g) b:=λb F=>by rw[<-oI r F];exact aa b
 have ap:=mo U (fc E) K L ae (c7 b) n e f;generalize m.aA h=aY at*;obtain⟨c,G,d,I,rfl,aq⟩:=lY A a ad;obtain⟨z,-⟩:=bZ G;obtain⟨B,-⟩:=bZ I;have V:=(bG aJ c d).map_source n;have g:=λ{k:S→L[Z]Z}(ar:jD k)(as:H 3)(l:C)=>aE (λu:C→L[Z]Z=>u l)<|v.mZ ar.qp as G I n;simp only[aD]at g;have W:=((dj z B).contDiffAt (x:=bG aJ c d b)).differentiableAt (by simp);have ax:∀(k:S→L[Z]Z)(l:C),w Z (lH k 0 c d) (bG aJ c d b) l=k (w Z (PP (Pc c)<|Pc d) (bG aJ c d b) l 0):=λk l=>by have:=(k.comp<|bP (R:=Z) (φ:=λ_:H 2=>S) 0).hasFDerivAt.comp _ W.hasFDerivAt;exact aE (λu:C→L[Z]Z=>u l) this.fderiv
 have ay:∀(k:S→L[Z]Z)(l:C),w Z (lH k 2 c d) (bG aJ c d b) l=k (w Z (PP (Pc c)<|Pc d) (bG aJ c d b) l 1):=λk l=>by have:=(k.comp<|bP (R:=Z) (φ:=λ_:H 2=>S) 1).hasFDerivAt.comp _ W.hasFDerivAt;exact aE (λu:C→L[Z]Z=>u l) this.fderiv
 have aM:ao Z ∞ (gP a∘(bG aJ c d).symm)<|bG aJ c d b:=(U.zI E).contDiffAt<|(bG aJ c d).open_target.mem_nhds V;have aQ:VV A a (Pc c) (Pc d)=ᶠ[𝓝 (bG aJ c d b)]λs=>(HH A∘PP (Pc c) (Pc d)) s+(gP a∘(bG aJ c d).symm) s:=by filter_upwards[(bG aJ c d).open_target.mem_nhds V]with s aS;exact Ax a G I aS
 rw[aq,tx aQ,kX ((iE A).comp<|dj z B).contDiffAt aM];change dd (aN<|HH A∘PP (Pc c) (Pc d)) _ e f+dd (aN<|gP a∘(bG aJ c d).symm) _ e f=_;rw[ap,lS (aw λb=>wr z B b) (dj z B).contDiffAt (iE A).contDiffAt,tu];simp only[g co,g cn,ax,ay,jN,pA,l6,l7];ring
variable[aI i][bN i]{μ:b9 i}[aK μ]
lemma CO(b:Z)(c d e f:C→L[Z]Z):a6 c d (b•e) f=b*a6 c d e f:=by simp only[a6,bv,kq];ring
lemma YS.HI(g:YS A a)(u:∀v∈bw C i,μ.restrict v.source=an v){d e:aX i}(q:Cl d)(r:Cl e):Qq μ d e=A*Nn μ d e (XF av 0) (XF au 0)+Nn μ d e (XF av 1) (XF au 1)+cd*(Nn μ d e (XF av 0) (XF av 1)+Nn μ d e (XF au 0) (XF au 1)):=by
 have l:∀{s:aX i},Ex<|s-s:=λ{s}=>by rw[fL];exact(j9 i).zero_mem
 have h:=λx=>g.oJ co.qp x;have k:=λx=>g.oJ cn.qp x;have G:Nn μ d e (XF av 2) (XF au 2)=Nn μ d e (XF av 1) (XF au 1):=bO g.dY u q l r l (h 1) (g.ri co) (k 1)<|g.ri cn;have I:Nn μ d e (XF av 0) (XF av 2)=Nn μ d e (XF av 0) (XF av 1):=bO g.dY u q l r l (h 0) l (h 1)<|g.ri co;have J:Nn μ d e (XF au 0) (XF au 2)=Nn μ d e (XF au 0) (XF au 1):=bO g.dY u q l r l (k 0) l (k 1)<|g.ri cn;rw[<-G,<-I,<-J];obtain⟨K,aa,m,n,L,M,v⟩:=g.AV;have y:∀c,Ex<|j 2<|dl<|m c:=λc=>⟨m c,L c,λ_=>d'⟩;have z:∀c,Ex<|j 2<|dl<|n c:=λc=>⟨n c,M c,λ_=>d'⟩;have N:∀b,bd 2 (d b) (e b)=A*a6 (d b) (e b) (XF av 0 b) (XF au 0 b)+a6 (d b) (e b) (XF av 2 b) (XF au 2 b)+cd*(a6 (d b) (e b) (XF av 0 b) (XF av 2 b)+a6 (d b) (e b) (XF au 0 b) (XF au 2 b))+∑c,a6 (d b) (e b) (j 2 (dl<|m c) b) (j 2 (dl<|n c) b):=λb=>by rw[wF (ι:=H 4⊕K) (Sum.elim ![A•XF av 0 b,XF av 2 b,cd•XF av 0 b,cd•XF au 0 b] λc=>j 2 (dl<|m c) b) (Sum.elim ![XF au 0 b,XF au 2 b,XF av 2 b,XF au 2 b] λc=>j 2 (dl<|n c) b) λQ R=>by rw[v b Q R,o4,ly];simp;ring];rw[o4,ly];simp[CO];ring
 have p:=λ{s T:aX i}(U:Cl s)(V:Cl T)=>aR (μ:=μ)<|q.eC g.dY r U V;have B:=(p (h 0)<|k 0).const_mul A;have D:=p (h 2)<|k 2;have W:bH (λb=>a6 (d b) (e b) (XF av 0 b) (XF av 2 b)+a6 (d b) (e b) (XF au 0 b) (XF au 2 b)) μ:=(p (h 0)<|h 2).add<|p (k 0)<|k 2;have X:bH (λb=>∑c,a6 (d b) (e b) (j 2 (dl<|m c) b) (j 2 (dl<|n c) b)) μ:=integrable_finset_sum _ λc _=>p (y c).cl (z c).cl;have Y:∫b,∑c,a6 (d b) (e b) (j 2 (dl<|m c) b) (j 2 (dl<|n c) b)∂μ=0:=by rw[integral_finset_sum _ λc _=>p (y c).cl (z c).cl];refine fX λc _=>?_;change Nn μ d e (j 2<|dl<|m c) (j 2<|dl<|n c)=0;rw[eE (j 2<|dl<|m c) (j 2<|dl<|n c) d e];exact q_ g.dY u (y c) (z c).cl q r
 rw[Qq];simp_rw[N];have E:=B.add D;have F:=W.const_mul cd;rw[ct (f:=λb=>A*a6 (d b) (e b) (XF av 0 b) (XF au 0 b)+a6 (d b) (e b) (XF av 2 b) (XF au 2 b)+cd*(a6 (d b) (e b) (XF av 0 b) (XF av 2 b)+a6 (d b) (e b) (XF au 0 b) (XF au 2 b))) (E.add F) X,Y,cO,ct (f:=λb=>A*a6 (d b) (e b) (XF av 0 b) (XF au 0 b)+a6 (d b) (e b) (XF av 2 b) (XF au 2 b)) E F,ct B D,aH,aH,ct (p (h 0)<|h 2)<|p (k 0)<|k 2];rfl
end ab
namespace ab
open MeasureTheory Set Filter Topology
instance:aI Sp:=inferInstanceAs(aI {v:T2×S//v.2^2=dV sT v.1})
instance:bN Sp:=inferInstanceAs(bN {v:T2×S//v.2^2=dV sT v.1})
instance IG:IsProbabilityMeasure (b8:b9 T2):=⟨by rw[iW,<-univ_prod_univ,nN,yk,fW]⟩
lemma yC(a:T2):b8 {a}=0:=by
 have c:∀b:a5,b8 {b}=0:=λb=>by rw[<-Metric.closedBall_zero,AddCircle.volume_closedBall];simp
 rw[iW,<-Prod.mk.eta (p:=a),<-singleton_prod_singleton,nN,c,iS]
def pv(a:S)(c:a^2=1)(b:T2):Sp:=⟨(b,a*dV sT b^(((2:O):S)⁻¹)),by change(a*_)^2=_;rw[l8,c,fW,jM _ dA]⟩
lemma fU(a:S)(c:a^2=1):dx<|pv a c:=by have h:dx λb:T2=>(b,a*dV sT b^(((2:O):S)⁻¹)):=measurable_id.prodMk<|(f7.measurable.pow_const _).const_mul _;exact h.subtype_mk
def gg:b9 Sp:=(b8:b9 T2).map (pv 1<|by norm_num)+(b8:b9 T2).map (pv (-1)<|by norm_num)
instance:aK gg:=by unfold gg;infer_instance
lemma DI:gg jB=2:=by rw[gg,yo,ep (fU _ _) Dk,ep (fU _ _) Dk,vd,vd,measure_univ,qY]
lemma nu:dx ic:=g6.measurable
lemma EP:gg.map ic=gg:=by have a:ic∘pv 1 (by norm_num)=pv (-1) (by norm_num):=dB λb=>e_ (eP d'<|by change-(1*_)=-1*_;ring);have c:ic∘pv (-1) (by norm_num)=pv 1 (by norm_num):=dB λb=>e_ (eP d'<|by change-(-1*_)=1*_;ring);rw[gg,Measure.map_add _ _ nu,If nu<|fU _ _,If nu<|fU _ _,a,c,v_]
lemma Bt:b8 {a:T2|dV sT a=0}=0:=by
 have e:{a:T2|dV sT a=0}⊆range λb=>qT<|ze b:=by
  rintro a d;obtain⟨z,rfl⟩:=dE.surjective a;have f:lv (bs z)=0:=by rw[mem_setOf_eq,cQ gb]at d;exact d
  obtain⟨b,g⟩:=(kd _).1 f;refine⟨b,?_⟩;change qT (ze b)=qT z;rw[<-g];exact fD.2 ⟨_,_,qO z⟩
 have h:=((finite_range λb=>qT<|ze b).subset e).countable;rw[<-biUnion_of_singleton {a:T2|dV sT a=0}];exact(measure_biUnion_null_iff h).2 λa _=>yC a
lemma ro:gg {b|b.1.2=0}=0:=by have g:zx {b:Sp|b.1.2=0}:=v7 (cV.comp bJ) ak;have e:=g.measurableSet;have f:∀(a:S)(c:a^2=1),b8 (pv a c⁻¹' {b|b.1.2=0})=0:=λa c=>kh (λd h=>by have k:(pv a c d).1.2=0:=h;have l:(pv a c d).1.2^2=dV sT d:=(pv a c d).2;rw[mem_setOf_eq,<-l,k];simp) Bt;rw[gg,yo,ep (fU _ _) e,ep (fU _ _) e,f,f,cO]
lemma Cx{b:ib Sp}(e:aF b)(l:∀a∈b,a.1.2≠0)(m:C6 hS b){f:ib T2}(r:aF f)(n:hS '' b=f):gg b=b8 f:=by
 rw[gg,yo,ep (fU _ _) e,ep (fU _ _) e,<-Hg _<|fU _ _ e]
 .congr 1;ext g;rw[<-n];constructor
  .rintro(h|h);.exact⟨_,h,d'⟩
   .exact⟨_,h,d'⟩
  .rintro⟨a,k,rfl⟩;have d:a.1.2^2=(pv 1 (by norm_num)<|hS a).1.2^2:=a.2.trans (pv 1 (by norm_num)<|hS a).2.symm;rcases ij.1 d with c|c;.refine gy ?_;have:pv 1 (by norm_num) (hS a)=a:=e_<|eP d' c.symm;rw[a_,this];exact k
   .refine gx ?_;have:pv (-1) (by norm_num) (hS a)=a:=e_ (eP d'<|by rw[c];change-1*_=-(1*_);ring);rw[a_,this];exact k
 refine Hl.2 λg d p=>?_;have c:=aE (λa:Sp=>a.1.2)<|m d p d';have q:(1:S)*dV sT g^(((2:O):S)⁻¹)=-1*dV sT g^(((2:O):S)⁻¹):=c;refine l _ d ?_;change(1:S)*_=0;linear_combination(1/2:S)*q
lemma F5(b:S){e:ib S}(u:aF e)(f:e⊆aV b (1/2)):b8 (qT '' e)=b8 e:=by
 have v:aF<|qT '' e:=u.image_of_continuousOn_injOn dE.continuous.continuousOn<|(pq b).mono f;set n:=Ioc (b.re-1/2) (b.re-1/2+1)×ˢIoc (b.im-1/2) (b.im-1/2+1);have r:=(lM<|b.re-1/2).prod<|lM<|b.im-1/2;rw[uH]at r;have x:=um;have s:∀a∈aV b (1/2),(a.re,a.im)∈n:=λa c=>by have g:=gX.1 c;have p:=iu.1<|(bQ<|a-b).trans_lt g;have q:=iu.1<|(bn<|a-b).trans_lt g;rw[BE]at p;rw[BF]at q;exact⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
 have y:∀a d:S,(a.re,a.im)∈n->(d.re,d.im)∈n->qT a=qT d->d=a:=λa d c h f=>by
  obtain⟨k,l,m⟩:=fD.1 f;have z:=aE iI m;have A:=aE mD m;simp at z A;have p:=c.1;have B:=h.1;have q:=c.2;have D:=h.2;simp only[mem_Ioc]at p B q D;have E:(-1:Z)<k:=by linarith
  have F:(k:Z)<1:=by linarith
  have G:(-1:Z)<l:=by linarith
  have I:(l:Z)<1:=by linarith
  have J:k=0:=by
   have:-1<k:=by exact_mod_cast E
   have:k<1:=by exact_mod_cast F
   omega
  have K:l=0:=by
   have:-1<l:=by exact_mod_cast G
   have:l<1:=by exact_mod_cast I
   omega
  rw[m,J,K];simp
 have g:=r.measure_preimage v.nullMeasurableSet;have L:aF n:=Ig.prod Ig;rw[Measure.restrict_apply' L]at g;rw[show(b8:b9 T2)=(b8:b9 a5).prod b8 from d',<-g,<-iW,<-x.measure_preimage_equiv];congr 1;ext a;constructor;.rintro⟨⟨d,h,m⟩,c⟩;have:=y d a (s _<|f h) c m;rw[this];exact h
 intro c;exact⟨⟨a,c,d'⟩,s _<|f c⟩
open scoped ContDiff Matrix
def b4:Module.Basis (H 4) Z C:=Module.Basis.ofEquivFun (LinearEquiv.ofLinear (R:=Z) (R₂:=Z) (M:=C) (M₂:=H 4->Z) {toFun:=λb=>![(b 0).re,(b 0).im,(b 1).re,(b 1).im],map_add':=λb d=>by ext a;fin_cases a<;>simp,map_smul':=λe b=>by ext a;fin_cases a<;>simp} {toFun:=λc=>![⟨c 0,c 1⟩,⟨c 2,c 3⟩],map_add':=λb d=>by ext a;fin_cases a<;>apply e9<;>simp,map_smul':=λe b=>by ext a;fin_cases a<;>apply e9<;>simp} (by ext a f;fin_cases a<;>fin_cases f<;>simp)<|LinearMap.ext λb=>dB λa=>by fin_cases a<;>apply e9<;>simp)
lemma Ar(u:C):(b4.repr u:H 4->Z)=![(u 0).re,(u 0).im,(u 1).re,(u 1).im]:=d'
lemma Dz(a:H 4):b4 a=![ah 0 1,ah 0 t,ah 1 1,ah 1 t] a:=by apply b4.repr.injective;ext b;rw[Module.Basis.repr_self,Ar];fin_cases b<;>fin_cases a<;>simp[Finsupp.single_apply]
lemma ty(L:C→L[Z]C):L.det=a6 ((cR 0).comp L) ((cI 0).comp L) ((cR 1).comp L) ((cI 1).comp L):=by
 change LinearMap.det (L:C→ₗ[Z]C)=_;rw[<-sz b4];have e:∀c b,pW b4 b4 (L:C→ₗ[Z]C) c b=![(L (b4 b) 0).re,(L (b4 b) 0).im,(L (b4 b) 1).re,(L (b4 b) 1).im] c:=λc b=>by rw[BL,Ar];rfl
 rw[DS];simp only[ly,Ge,EY,e,Dz];simp[J4,a6,bd,dT,nb,m_];ring
lemma vA{g:C→L[Z]C}(ad:∀a f,sf (g<|t•a) (g<|t•f)=sf (g a) (g f))(y:∀a,a≠0->0<sf (g a) (g<|t•a)):0<g.det:=by
 set b:=g (ah 0 1)with B;set c:=g (ah 0 t)with D;set d:=g (ah 1 1)with E;set e:=g (ah 1 t)with F;have G:t•(ah 0 1:C)=ah 0 t:=by ext h;fin_cases h<;>simp
 have ae:t•(ah 1 1:C)=ah 1 t:=by ext h;fin_cases h<;>simp
 have I:g.det=sf b c*sf d e-sf b d*sf c e+sf b e*sf c d:=by rw[ty];simp only[a6,bd,sf,dT,aD,nb,m_,<-B,<-D,<-E,<-F];ring
 have z:0<sf b c:=by have:=y (ah 0 1) (by intro s;have:=fN s 0;simp at this);rwa[G]at this
 set u:=sf b d with J;set v:=sf b e with K;set m:=sf b c with L;let a:C:=![⟨-v,-u⟩,(m:S)];have M:a≠0:=by intro s;have:=aE iI<|fN s 1;simp[a]at this;exact z.ne' this
 have A:∀f:C,g f=(f 0).re•b+(f 0).im•c+(f 1).re•d+(f 1).im•e:=λf=>by
  have:f=(f 0).re•(ah 0 1:C)+(f 0).im•(ah 0 t:C)+(f 1).re•(ah 1 1:C)+(f 1).im•(ah 1 t:C):=by ext h;fin_cases h<;>apply e9<;>simp
  conv_lhs=>rw[this]
  simp only[ie,fx];rfl
 have x:=y a M;rw[A a,A<|t•a]at x;have N:sf ((a 0).re•b+(a 0).im•c+(a 1).re•d+(a 1).im•e) (((t•a) 0).re•b+((t•a) 0).im•c+((t•a) 1).re•d+((t•a) 1).im•e)=m*(sf b c*sf d e-sf b d*sf c e+sf b e*sf c d):=by
  have Q:((t•a) 0).re=u:=by simp[a]
  have R:((t•a) 0).im=-v:=by simp[a]
  have T:((t•a) 1).re=0:=by simp[a]
  have U:((t•a) 1).im=m:=by simp[a]
  have V:(a 0).re=-v:=d';have W:(a 0).im=-u:=d';have X:(a 1).re=m:=by simp[a]
  have Y:(a 1).im=0:=by simp[a]
  rw[Q,R,T,U,V,W,X,Y];have aa:∀(n p k q r l:Z),sf (n•b+p•c+k•d+(0:Z)•e) (q•b+r•c+(0:Z)•d+l•e)=(n*r-p*q)*sf b c+n*l*sf b e+p*l*sf c e-k*q*sf b d-k*r*sf c d+k*l*sf d e:=by intro n p k q r l;simp only[sf,dT,cP,di,is,jd,uk,ul,aW];ring
  rw[aa,<-J,<-K,<-L];ring
 rw[N]at x;rw[I];exact(pos_iff_pos_of_mul_pos x).1 z
lemma FR(p:C):0<(w Z Ph p).det:=by
 rw[ty];have h:=mu (b:=(XX<|p 0).im) ((bn _).trans<|kW _) (p 1).re;have e:a6 ((cR 0).comp<|w Z Ph p) ((cI 0).comp<|w Z Ph p) ((cR 1).comp<|w Z Ph p) ((cI 1).comp<|w Z Ph p)=1-dU ss (p 1).re*(XX<|p 0).im:=by simp[a6,bd,dT,nb,m_,lZ];ring
 rw[e];linarith
lemma FQ{b c:S->S}(d:d8 S b)(e:d8 S c)(a:C):0<=(w Z (PP b c) a).det:=by
 rw[ty];have f:a6 ((cR 0).comp<|w Z (PP b c) a) ((cI 0).comp<|w Z (PP b c) a) ((cR 1).comp<|w Z (PP b c) a) ((cI 1).comp<|w Z (PP b c) a)=((dU b<|a 0).re^2+(dU b<|a 0).im^2)*((dU c<|a 1).re^2+(dU c<|a 1).im^2):=by simp[a6,bd,dT,nb,m_,jO d e];ring
 rw[f];positivity
lemma DC{b c:S->S}(h:lq b)(k:lq c)(a:C):0<=(w Z (λd=>c6<|PP b c d) a).det:=by
 have l:=(gE.contDiffAt (x:=PP b c a)).differentiableAt (by simp);have m:=((dj h k).contDiffAt (x:=a)).differentiableAt (by simp);have n:=(gA.contDiffAt (x:=c6 (PP b c a))).differentiableAt (by simp);have p:aT Z (λd=>c6<|PP b c d) a:=zB a (g:=c6) l m;have q:w Z (PP b c) a=(w Z Ph<|c6<|PP b c a).comp (w Z (λd=>c6<|PP b c d) a):=by rw[<-nB a (g:=Ph) (f:=λd=>c6<|PP b c d) n p];congr 1;funext d;exact(jE _).symm
 have e:=FQ h.am k.am a;rw[q]at e;have r:((w Z Ph<|c6<|PP b c a).comp<|w Z (λd=>c6<|PP b c d) a).det=(w Z Ph<|c6<|PP b c a).det*(w Z (λd=>c6<|PP b c d) a).det:=wj _ _;rw[r]at e;exact q6 e<|FR _
end ab
namespace ab
open MeasureTheory Set Filter Topology
lemma vL{a b:Type*}[aj a][aI a][bN a][aj b][aI b][bN b]{d:a->b}{c:ib a}(h:bF c)(k:eN d c){e:ib b}(l:aF e):aF<|c∩d⁻¹' e:=by
 have m:c∩d⁻¹' e=E' '' (c.restrict d⁻¹' e):=by
  ext n;constructor;.rintro⟨f,g⟩;exact⟨⟨n,f⟩,g,d'⟩
  rintro⟨⟨_,f⟩,g,rfl⟩;exact⟨f,g⟩
 rw[m];exact h.measurableSet.subtype_image<|k.restrict.measurable l
lemma fq(k:Sp)(B:k.1.2≠0):∃(a:ac Sp S)(h:S->Sp)(g:S),k∈a.source/\(∀b∈a.source,hS b=qT (a b))/\(∀b∈a.source,b.1.2≠0)/\a.target⊆aV g (1/4)/\dx h/\(∀c∈a.target,h c=a.symm c)/\gg.restrict a.source=(b8.restrict a.target).map h:=by
 obtain⟨r,K,s⟩:=nj k B;obtain⟨g,L⟩:=dE.surjective (hS k);obtain⟨M,N,Q⟩:=ni g;have R:bF {b:Sp|b.1.2≠0}:=Jz (cV.comp bJ) ak;let u:=r.restrOpen _ R;let f:=M.restrOpen (aV g<|1/4) bL;have v:∀b,u b=hS b:=s;have D:∀c,f c=qT c:=Q;have E:∀c,c∈f.source↔c∈aV g (1/2)/\c∈aV g (1/4):=λc=>by rw[<-N];exact Iff.rfl
 let a:=u.trans f.symm;have l:∀b,b∈a.source↔(b∈r.source/\b.1.2≠0)/\hS b∈f.target:=λb=>by rw[aU];change _/\u b∈f.target↔_;rw[v];exact Iff.rfl
 have T:g∈f.source:=(E _).2 ⟨b0<|by norm_num,b0<|by norm_num⟩;have x:∀b∈a.source,hS b=qT (a b):=λb m=>by have d:=((l b).1 m).2;have e:a b=f.symm (hS b):=aE f.symm<|v b;rw[e,<-D,f.right_inv d]
 have F:a.target⊆aV g (1/4):=λc n=>by have d:=a.map_target n;have e:=((l _).1 d).2;have G:a (a.symm c)=f.symm (hS<|a.symm c):=aE f.symm<|v _;rw[a.right_inv n]at G;rw[G];exact((E _).1<|f.map_target e).2
 classical
  let h:=a.target.piecewise a.symm λ_=>k;have y:dx h:=a.symm.continuousOn.measurable_piecewise mP a.open_target.measurableSet;have z:∀c∈a.target,h c=a.symm c:=λc n=>piecewise_eq_of_mem _ _ _ n;have U:k∈a.source:=(l k).2 ⟨⟨K,B⟩,by rw[<-L,<-D];exact f.map_source T⟩;refine⟨a,h,g,U,x,λb m=>((l b).1 m).1.2,F,y,z,?_⟩;ext p q;rw[b_ q,ep y q,b_<|y q];have V:h⁻¹' p∩a.target=a.target∩a.symm⁻¹' p:=by
   ext c;constructor;.rintro⟨d,e⟩;exact⟨e,by rw[a_,<-z c e];exact d⟩
   rintro⟨d,e⟩;exact⟨by rw[a_,z c d];exact e,d⟩
  rw[V];set A:=a.target∩a.symm⁻¹' p;have I:aF A:=vL a.open_target a.symm.continuousOn q;have J:A⊆aV g (1/2):=λc n=>iJ (by norm_num)<|F n.1;have W:C6 hS<|p∩a.source:=λb m X Y aa=>by have ad:=((l b).1 m.2).1.1;have ae:=((l X).1 Y.2).1.1;exact r.injOn ad ae (by rw[s,s];exact aa)
  have ap:hS '' (p∩a.source)=qT '' A:=by
   ext aq;constructor;.rintro⟨b,⟨d,e⟩,rfl⟩;exact⟨a b,⟨a.map_source e,by rw[a_,a.left_inv e];exact d⟩,(x b e).symm⟩
   rintro⟨c,⟨d,e⟩,rfl⟩;exact⟨a.symm c,⟨e,a.map_target d⟩,by rw[x _<|a.map_target d,a.right_inv d]⟩
  rw[Cx (q.inter a.open_source.measurableSet) (λb m=>((l b).1 m.2).1.2) W (I.image_of_continuousOn_injOn dE.continuous.continuousOn<|(pq g).mono J) ap,F5 g I J]
instance:aI i:=inferInstanceAs(aI<|Sp×Sp)
instance:bN i:=inferInstanceAs(bN<|Sp×Sp)
def D5:b9 i:=(gg.prod gg:b9 (Sp×Sp))
instance:aK D5:=inferInstanceAs(aK<|gg.prod gg)
def Zb:ib i:={y|y.1.1.2=0\/y.2.1.2=0}
lemma Ce:zx Zb:=by have c:ai λv:Sp=>v.1.2:=cV.comp bJ;exact(v7 (c.comp (fe:ai λy:Sp×Sp=>y.1)) ak).union<|v7 (c.comp (cV:ai λy:Sp×Sp=>y.2)) ak
lemma FZ:D5 Zb=0:=by
 have c:(Zb:ib (Sp×Sp))⊆({v:Sp|v.1.2=0}×ˢjB)∪(jB×ˢ{v:Sp|v.1.2=0}):=by rintro y(h|h);exacts[gy ⟨h,c7 _⟩,gx ⟨c7 _,h⟩]
 refine kh c<|JZ ?_ ?_;.change(gg.prod gg) _=0;rw[nN,ro,iS]
 change(gg.prod gg) _=0;rw[nN,ro,fI]
lemma Cv{a b:ac Sp S}{h k:S->Sp}(n:dx h)(p:dx k)(r:∀l∈a.target,h l=a.symm l)(s:∀l∈b.target,k l=b.symm l)(z:gg.restrict a.source=(b8.restrict a.target).map h)(A:gg.restrict b.source=(b8.restrict b.target).map k){d:ib (Sp×Sp)}(q:aF d)(u:∀c∈d,c.1∈a.source/\c.2∈b.source):(gg.prod gg) d=b8 ((λc:Sp×Sp=>(![a c.1,b c.2]:H 2->S)) '' d):=by
 have B:(gg.prod gg) d=((gg.restrict a.source).prod<|gg.restrict b.source) d:=by rw[uH,b_ q];congr 1;exact(ve.2 λc m=>u c m).symm
 rw[B,z,A,Measure.map_prod_map _ _ n p,ep (n.prodMap p) q,uH,b_<|n.prodMap p q,<-iW,<-(volume_preserving_finTwoArrow S).measure_preimage_equiv];congr 1;ext e;constructor;.rintro⟨D,f,g⟩;change e 0∈_ at f;change e 1∈_ at g;have v:((h<|e 0,k<|e 1):Sp×Sp)∈d:=D;rw[r _ f,s _ g]at v;refine⟨_,v,?_⟩;change(![a (a.symm<|e 0),b (b.symm<|e 1)]:H 2->S)=e;rw[a.right_inv f,b.right_inv g];ext E;fin_cases E<;>rfl
 rintro⟨c,m,rfl⟩;obtain⟨f,g⟩:=u c m;have x:=a.map_source f;have y:=b.map_source g;refine⟨?_,x,y⟩;change((h<|a c.1,k<|b c.2):Sp×Sp)∈d;rw[r _ x,s _ y,a.left_inv f,b.left_inv g];exact m
open scoped ContDiff Manifold
variable[al C Mq][al C i][aC 𝓘(Z,C) ∞ i]{A a:Z}{μ:b9 i}[aK μ]
lemma YS.ut(B:YS A a)(D:∀b∈bw C i,μ.restrict b.source=an b):μ Zb=0:=by
 refine measure_null_of_locally_null _ λf W=>?_;obtain⟨g,l,h,m,E⟩:=iz f;have F:=B.kc _ ⟨g,l,h,m,d'⟩;set c:=bG aJ g h with X;set b:=bq C f;have x:b∈bw C i:=a7 C f;have G:f∈b.source:=aL C f;have y:aF<|Zb∩(b.source∩c.source):=Ce.measurableSet.inter (b.open_source.inter c.open_source).measurableSet;refine⟨Zb∩(b.source∩c.source),tN xd<|lJ<|(b.open_source.inter c.open_source).mem_nhds ⟨G,E⟩,?_⟩;have I:μ (Zb∩(b.source∩c.source))=an b (Zb∩(b.source∩c.source)):=by rw[<-D b x,b_ y,ve.2<|show Zb∩(b.source∩c.source)⊆b.source fromλd J=>J.2.1]
 rw[I,ee b y];have K:b8 {d:C|d 0=0\/d 1=0}=0:=by
  have z:∀p:H 2,b8 {d:C|d p=0}=0:=λp=>by rw[volume_pi];exact Measure.pi_hyperplane _ p 0
  exact JZ (z 0)<|z 1
 have L:be Z ∞ (b∘c.symm)<|c.target∩c.symm⁻¹' b.source:=(F b x).1;refine kh (t:=(b∘c.symm) '' ((c.target∩c.symm⁻¹' b.source)∩{d|d 0=0\/d 1=0})) ?_<|addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero b8 ((L.differentiableOn<|by simp).mono bt)<|kh ck K;rintro q⟨M,N,Q,n⟩;refine⟨c<|b.symm q,⟨⟨c.map_source n,by rw[a_,c.left_inv n];exact Q⟩,?_⟩,by rw[bj,c.left_inv n,b.right_inv M]⟩;have e:=dD.1 n;obtain⟨R,T⟩:=bZ l;obtain⟨U,V⟩:=bZ m;rcases N with r|r;.left;have k:=wN l<|g.map_source e.1;rw[g.left_inv e.1]at k;refine(eI l R (λs u=>(T s u).1) (g.map_source e.1) ?_).1;have v:(aJ<|b.symm q).1.1.2=0:=r;rw[<-k,v];simp
 right;have k:=wN m<|h.map_source e.2;rw[h.left_inv e.2]at k;refine(eI m U (λs u=>(V s u).1) (h.map_source e.2) ?_).1;have v:(aJ<|b.symm q).2.1.2=0:=r;rw[<-k,v];simp
def w0(y:i):Z:=a6 (XF av 0 y) (XF au 0 y) (XF av 1 y)<|XF au 1 y
lemma YS.rE(h:YS A a):ai w0:=(h.oJ co.qp 0).eC h.dY (h.oJ cn.qp 0) (h.oJ co.qp 1)<|h.oJ cn.qp 1
lemma pQ{b c:ac Sp S}(h:b∈eR)(k:c∈eR)(e:S→L[Z]Z)(f:C):w Z (lH e 0 b c) f=(e.comp<|bP (R:=Z) (φ:=λ_:H 2=>S) 0).comp (w Z (λd=>c6<|PP (Pc b) (Pc c) d) f)/\w Z (lH e 1 b c) f=(e.comp<|bP (R:=Z) (φ:=λ_:H 2=>S) 1).comp (w Z (λd=>c6<|PP (Pc b) (Pc c) d) f):=by have l:aT Z (λd=>c6<|PP (Pc b) (Pc c) d) f:=((gE.comp<|dj (bZ h).1 (bZ k).1).contDiffAt).differentiableAt (by simp);have g:=λm:H 2=>((e.comp<|bP (R:=Z) (φ:=λ_:H 2=>S) m).hasFDerivAt.comp f l.hasFDerivAt).fderiv;refine⟨?_,g 1⟩;have n:lH e 0 b c=(e.comp<|bP (R:=Z) (φ:=λ_:H 2=>S) 0)∘λd=>c6<|PP (Pc b) (Pc c) d:=dB λd=>aE e (jS<|PP (Pc b) (Pc c) d).symm;rw[n];exact g 0
lemma YS.wX(g:YS A a)(h:i):0<=w0 h:=by
 obtain⟨k,c,l,d,e⟩:=iz h;have p:=g.kc _ ⟨k,c,l,d,d'⟩;obtain⟨b,s⟩:=p.qv e;have u:=vA (p.at e).1 (p.at e).2;set f:=bG aJ k l h;set m:=w Z (λv=>c6<|PP (Pc k) (Pc l) v) f with K;have n:∀{q r:C→L[Z]Z},q.comp (Lc (bG aJ k l) h)=r.comp m->q=r.comp (m.comp (b.symm:C→L[Z]C)):=λ{q r}x=>by ext y;have:=aE (λz:C→L[Z]Z=>z<|b.symm y) x;simp only[aD,<-s,l_,b.apply_symm_apply]at this;exact this
 have B:=n<|(g.mZ co.qp 0 c d e).trans (pQ c d _ f).1;have D:=n<|(g.mZ cn.qp 0 c d e).trans (pQ c d _ f).1;have E:=n<|(g.mZ co.qp 1 c d e).trans (pQ c d _ f).2;have F:=n<|(g.mZ cn.qp 1 c d e).trans (pQ c d _ f).2;rw[w0,B,D,E,F];refine(ty _).symm▸?_;have G:(m.comp (b.symm:C→L[Z]C)).det=m.det*(b.symm:C→L[Z]C).det:=wj _ _;have I:(b:C→L[Z]C).det*(b.symm:C→L[Z]C).det=1:=by have:((b:C→L[Z]C).comp (b.symm:C→L[Z]C)).det=(b:C→L[Z]C).det*(b.symm:C→L[Z]C).det:=wj _ _;rw[<-this,HD];exact LinearMap.det_id
 rw[G];refine fZ (DC (bZ c).1 (bZ d).1 f) ?_;rw[s]at I;by_contra J;nlinarith[mul_neg_of_pos_of_neg u (jn.1 J)]
lemma YS.th(E:YS A a)(e:H 3){h:i->S}{n:ib i}(s:bF n)(F:eN h n)(G:∀c∈n,tt e c=qT (h c)){p:S->Z}(I:aG Z ∞ p):f5 𝓘(Z,C) 𝓘(Z,Z) ∞ (λc=>p<|h c) n:=λc u=>by obtain⟨k,q,l,r,m⟩:=iz c;have J:=E.kc _ ⟨k,q,l,r,d'⟩;set b:=bG aJ k l with U;have v:=b.map_source m;have x:bk b.symm<|b c:=b.continuousAt_symm v;have y:=b.left_inv m;have K:bk (λd=>h<|b.symm d)<|b c:=fa (g:=h) (by rw[y];exact F.continuousAt<|s.mem_nhds u) x;have z:aG Z ∞ λd=>la e<|PP (Pc k) (Pc l) d:=(tC e).comp<|dj (bZ q).1 (bZ r).1;obtain⟨L,M,N⟩:=iB (f:=λd=>h<|b.symm d) (g:=λd=>la e<|PP (Pc k) (Pc l) d) K z.continuous.continuousAt (by filter_upwards[b.open_target.mem_nhds v,x.preimage_mem_nhds (by rw[y];exact s.mem_nhds u)]with d B Q;rw[<-G _ Q,oX q r e B]);have R:ao Z ∞ (λd=>p<|la e (PP (Pc k) (Pc l) d)+(L+M*t))<|b c:=(I.comp<|z.add az).contDiffAt;refine((gq c R.contMDiffAt<|J.bW m).congr_of_eventuallyEq ?_).contMDiffWithinAt;filter_upwards[(b.continuousAt m).eventually N,b.open_source.mem_nhds m]with B D T;rw[b.left_inv T]at D;exact aE p D
lemma yZ:ai λy:i=>y.1:=(fe:ai λy:Sp×Sp=>y.1)
lemma zj:ai λy:i=>y.2:=(cV:ai λy:Sp×Sp=>y.2)
lemma YS.A5(D:YS A a)(a':∀b∈bw C i,μ.restrict b.source=an b){c:i}(s:c∉Zb):∃V:ib i,bF V/\c∈V/\∀u⊆V,aF u->(μ.withDensity λc=>b7<|w0 c) u=D5 u:=by
 obtain⟨bb,bf⟩:=not_or.1 s;obtain⟨k,cr,cs,bh,aq,-,ar,bl,bm,bo⟩:=fq c.1 bb;obtain⟨l,cu,cv,bp,as,-,ax,bB,bC,bD⟩:=fq c.2 bf;set p:ib i:={c|c.1∈k.source/\c.2∈l.source}with cw;have E:bF p:=(k.open_source.preimage yZ).inter<|l.open_source.preimage zj;set b:=bq C c;have G:b∈bw C i:=a7 C c;have bM:eN (λc:i=>k c.1) p:=k.continuousOn.comp yZ.continuousOn λc s=>s.1;have bV:eN (λc:i=>l c.2) p:=l.continuousOn.comp zj.continuousOn λc s=>s.2;have ay:∀{I e J:S},e∈aV I (1/4)->J∈aV I (1/4)->‖J-e‖<1/2:=λ{I e J}v q=>by rw[<-kx];have:=G5 J e I;rw[g9]at v q;linarith
 have aM:∀{f:S→L[Z]Z},jD f->(∀e,|f e|<=‖e‖)->cm 2 (Dc<|pY f 0) p λc=>f<|k c.1:=λ{f}W X=>wl E (D.th 0 E bM (λc s=>aq _ s.1) f.contDiff) (λv x=>by change ph f (hS v.1)=_;rw[aq _ x.1,j3 W.qp]) λv x q Y=>by rw[<-sc];exact(X _).trans_lt<|ay (ar<|k.map_source x.1)<|ar<|k.map_source Y.1
 have aQ:∀{f:S→L[Z]Z},jD f->(∀e,|f e|<=‖e‖)->cm 2 (Dc<|pY f 1) p λc=>f<|l c.2:=λ{f}W X=>wl E (D.th 1 E bV (λc s=>as _ s.2) f.contDiff) (λv x=>by change ph f (hS v.2)=_;rw[as _ x.2,j3 W.qp]) λv x q Y=>by rw[<-sc];exact(X _).trans_lt<|ay (ax<|l.map_source x.2)<|ax<|l.map_source Y.2
 have K:=aM co bQ;have L:=aM cn bn;have M:=aQ co bQ;have N:=aQ cn bn;let y:i->C:=λc=>![k c.1,l c.2];have aS:∀m∈p,m∈b.source->a8 (y∘b.symm) (w Z (y∘b.symm)<|b m) (b m)/\(w Z (y∘b.symm)<|b m).det=w0 m:=λm aa z=>by
  have bX:b m∈b.target∩b.symm⁻¹' p:=⟨b.map_source z,by rw[a_,b.left_inv z];exact aa⟩;have Q:=λ{ad:i->i->Z}{ae:i->Z}(R:cm 2 ad p ae)=>((R.bu G).2.contDiffAt<|(R.bu G).1.mem_nhds bX).differentiableAt (n:=∞) (by simp);have aY:∀{g:C->S}{e:C},aT Z (λd=>(g d).re) e->aT Z (λd=>(g d).im) e->aT Z g e:=λ{g e}b1 b2=>by have b3:=(dv.differentiableAt.comp e b1).add<|(dv.differentiableAt.comp e b2).mul_const t;refine b3.congr_of_eventuallyEq<|aw λd=>?_;exact(nK<|g d).symm
  have a0:aT Z (y∘b.symm)<|b m:=G'.2<|rR.2 ⟨aY (g:=λd=>k (b.symm d).1) (Q K)<|Q L,aY (g:=λd=>l (b.symm d).2) (Q M)<|Q N⟩;refine⟨a0.hasFDerivAt,?_⟩;have T:=λf:C→L[Z]Z=>(f.hasFDerivAt.comp (b m) a0.hasFDerivAt).fderiv;have q:=λ{ad b4:i->i->Z}{ae g:i->Z}(R:cm 2 ad p ae)(b':cm 2 b4 p g)=>kE D.dY R b' G z aa aa;simp only[br,pb]at q;rw[ty,w0,XF,XF,XF,XF,a6,a6,q K L,q M N,q K M,q L N,q K N,q L M,<-T<|cR 0,<-T<|cI 0,<-T<|cR 1,<-T<|cI 1];rfl
 refine⟨p∩b.source,E.inter b.open_source,⟨⟨bh,bp⟩,aL C c⟩,λu r F=>?_⟩;have a1:=gH b;set B:=b.symm⁻¹' u∩b.target with hS;have a2:aF B:=by rw[hS,JI];exact vL b.open_target b.symm.continuousOn F
 have ca:dx λc=>b7<|w0 c:=D.rE.measurable.ennreal_ofReal;have cb:μ.restrict u=((b8.restrict B).map b.symm):=by
  have cc:μ.restrict u=(μ.restrict b.source).restrict u:=by rw[qW F,ve.2 λd h=>(r h).2]
  rw[cc,a' b G,an,wb a1 F,BK b.open_target.measurableSet]
 have ce:JH b.symm<|b8.restrict B:=a1.mono_measure<|EV ck E_;rw[u4 _ F,cb,lintegral_map' ca.aemeasurable ce];have cf:∫⁻d in B,b7 (w0<|b.symm d)=∫⁻d in B,b7 |(w Z (y∘b.symm) d).det|:=jv a2 λd h=>by have:=(aS _ (r h.1).1 (r h.1).2).2;rw[b.right_inv h.2]at this;change b7 _=b7 _;rw[this,pE<|D.wX _]
 rw[cf,iq b8 a2 (λd h=>by have:=(aS _ (r h.1).1 (r h.1).2).1;rw[b.right_inv h.2]at this;exact this.hasFDerivWithinAt) λd h a3 ap a4=>by have cg:k (b.symm d).1=k (b.symm a3).1:=fN a4 0;have ci:l (b.symm d).2=l (b.symm a3).2:=fN a4 1;have cl:=k.injOn (r h.1).1.1 (r ap.1).1.1 cg;have cp:=l.injOn (r h.1).1.2 (r ap.1).1.2 ci;exact b.symm.injOn h.2 ap.2<|eP cl cp];have cq:(y∘b.symm) '' B=y '' u:=by
  ext cx;constructor;.rintro⟨d,h,rfl⟩;exact⟨_,h.1,d'⟩
  rintro⟨m,U,rfl⟩;have z:=(r U).2;exact⟨b m,⟨by rw[a_,b.left_inv z];exact U,b.map_source z⟩,by rw[bj,b.left_inv z]⟩
 rw[cq];exact(Cv bl bB bm bC bo bD F λm U=>(r U).1).symm
lemma YS.HG(h:YS A a)(k:∀d∈bw C i,μ.restrict d.source=an d):μ.withDensity (λb=>b7<|w0 b)=D5:=by classical choose! l m q d usingλ(b:i)(c:b∈(Zbᶜ:ib i))=>h.A5 k c;obtain⟨r,n,u,v⟩:=p5 (f:=l) (s:=(Zbᶜ:ib i)) λb c=>lJ<|(m b c).mem_nhds<|q b c;have p:∀e:b9 i,e Zb=0->e.restrict (⋃x∈r,l x)=e:=λe y=>Measure.restrict_eq_self_of_ae_mem<|kh (λb c=>by by_contra z;exact c<|v z) y;rw[<-p _<|withDensity_absolutelyContinuous μ _<|h.ut k,<-p _ FZ];refine(zD u).2 λb c=>JA λB g=>?_;rw[b_ g,b_ g];exact d b (n c) _ ck<|g.inter (m b<|n c).measurableSet
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
def FG(c:ib Sp)(d:Sp->Z):Prop:=∀a∈eR,∀b∈a.target,a.symm b∈c->ao Z ∞ (λe=>d<|a.symm e) b
def Sc(D:Sp->Sp->Z):Prop:=∀u,∃(U:ib Sp)(f:Sp->Z),bF U/\u∈U/\FG U f/\∀a∈U,∀b∈U,D a b=f b-f a
open Classical in def Dh(D:Sp->Sp->Z)(v:Sp):S→L[Z]Z:=if h:v.1.2≠0 then w Z (λz=>D v<|(fq v h).choose.symm z) ((fq v h).choose v)else 0
lemma uI{m:Type*}[dK m][gJ Z m]{k:Sp->Sp->Z}(V:Sc k){b:Sp}(r:b.1.2≠0){s:m->Sp}{L:m->S}{x₀:m}(E:bk s x₀)(x:s x₀=b)(F:aT Z L x₀)(W:∀ᶠh in 𝓝 x₀,hS (s h)=qT (L h)):w Z (λh=>k b<|s h) x₀=(Dh k b).comp (w Z L x₀):=by
 obtain⟨bh,bl,u,G,-,-,-,-,-⟩:=(fq b r).choose_spec;rw[Dh,Ib r];set a:=(fq b r).choose with bm;have X:bk a<|s x₀:=a.continuousAt (by rw[x];exact u);have I:∀ᶠh in 𝓝 x₀,s h∈a.source:=E.eventually (a.open_source.eventually_mem<|by rw[x];exact u);obtain⟨Y,aa,J⟩:=iB (f:=λh=>a<|s h) (g:=L) (fa (g:=a) X E) F.continuousAt (by filter_upwards[W,I]with h ad ae;rw[<-G _ ae,ad]);have y:=J.self_of_nhds;rw[x]at y;obtain⟨bo,v,ap,z,aq,ar⟩:=V b;obtain⟨d,A,l⟩:=cD b;obtain⟨B,K⟩:=bZ A;have M:=a.map_source u;have D:bk a.symm<|a b:=a.continuousAt_symm M;have n:=a.left_inv u;have N:bk (λe=>d<|a.symm e)<|a b:=fa (g:=d) (d.continuousAt<|by rw[n];exact l) D;have Q:∀ᶠe in 𝓝 (a b),a.symm e∈d.source:=D.eventually (d.open_source.eventually_mem<|by rw[n];exact l);obtain⟨as,ax,R⟩:=iB (f:=λe=>Pc d<|d<|a.symm e) (g:=id) (B.am.continuous.continuousAt.comp N) IS (by filter_upwards[Q,a.open_target.eventually_mem M]with e ay T;rw[<-(K _ ay).1,G _<|a.map_target T,a.right_inv T];rfl);have aM:dU (Pc d) (d<|a.symm<|a b)≠0:=by rw[n];refine n5 B (λaQ aS=>(K aQ aS).1) (d.map_source l) ?_;rw[<-wN A<|d.map_source l,d.left_inv l];exact v8 2 r
 have aY:ao Z ∞ (λe=>d<|a.symm e)<|a b:=by obtain⟨U,a0,a1⟩:=AD B.am aM;have a2:=R.self_of_nhds;have a3:ao Z ∞ (λe:S=>U<|id e+(as+ax*t))<|a b:=bx (a b) (g:=U) (by rw[<-a2];exact a0.restrict_scalars Z)<|sK.add bI;refine a3.congr_of_eventuallyEq ?_;filter_upwards[R,N.eventually a1]with e p q;rw[<-p,q]
 have a4:ao Z ∞ (λe=>k b<|a.symm e)<|a b:=by
  have a':ao Z ∞ (λbb=>v<|d.symm bb)<|d<|a.symm<|a b:=by rw[n];exact aq d A _ (d.map_source l) (by rw[d.left_inv l];exact z)
  refine((bx (a b) a' aY).sub<|bI (c:=v b)).congr_of_eventuallyEq ?_;filter_upwards[Q,D.eventually (ap.eventually_mem<|by rw[n];exact z)]with e p q;change k b (a.symm e)=v (d.symm<|d<|a.symm e)-v b;rw[d.left_inv p,ar b z _ q]
 have bf:(λh=>k b<|s h)=ᶠ[𝓝 x₀](λe=>k b<|a.symm e)∘λh=>L h+(Y+aa*t):=by filter_upwards[J,I]with h p q;change _=k b (a.symm<|L h+_);rw[<-p,a.left_inv q]
 rw[bf.fderiv_eq,nB x₀ (by rw[<-y];exact a4.differentiableAt<|by simp)<|F.add_const _,<-y,AR]
lemma GD{e:Sp->Sp->Z}(n:Sc e){a:Sp}(f:a.1.2≠0){c:S→L[Z]Z}(h:∀(b:ac Sp S),a∈b.source->(∀g∈b.source,hS g=qT (b g))->∀ᶠd in 𝓝 (b a),e a (b.symm d)=c d-c (b a)):Dh e a=c:=by obtain⟨p,q,k,l,-,-,-,-,-⟩:=(fq a f).choose_spec;rw[Dh,Ib f];set b:=(fq a f).choose;have m:(λd=>e a<|b.symm d)=ᶠ[𝓝 (b a)]λd=>c d-c (b a):=h _ k l;rw[m.fderiv_eq,AS];exact c.fderiv
def pr(b:H 2)(y:i):Sp:=![y.1,y.2] b
lemma AH(b:H 2):ai<|pr b:=by fin_cases b;exacts[(fe:ai λy:Sp×Sp=>y.1),(cV:ai λy:Sp×Sp=>y.2)]
def lf(a:H 2)(b:Sp->Sp->Z)(c d:i):Z:=b (pr a c)<|pr a d
lemma CG(k:H 2){p:ib Sp}{g:Sp->Z}(q:FG p g){a d:ac Sp S}(r:a∈eR)(x:d∈eR){e:C}(l:e∈(bG aJ a d).target)(s:pr k ((bG aJ a d).symm e)∈p):ao Z ∞ (λb=>g<|pr k<|(bG aJ a d).symm b) e:=by
 fin_cases k;.have u:∀b,pr 0 ((bG aJ a d).symm b)=a.symm (b 0):=pn;have m:ao Z ∞ (λn=>g<|a.symm n)<|e 0:=q a r _ (d6.1 l).1 (by rw[<-u];exact s);refine(bx e (f:=λb:C=>b 0) m (bE Z S (0:H 2)).contDiffAt).congr_of_eventuallyEq<|aw λb=>?_;exact aE g<|u b
 obtain⟨c,v,h⟩:=cD ((bG aJ a d).symm e).2;have m:ao Z ∞ (λn=>g<|c.symm n)<|c ((bG aJ a d).symm e).2:=q c v _ (c.map_source h) (by rw[c.left_inv h];exact s);refine(bx e (f:=λb:C=>c ((bG aJ a d).symm b).2) m<|rx r x v l h).congr_of_eventuallyEq ?_;filter_upwards[(jH _ l).eventually (c.open_source.eventually_mem h)]with b y;change g ((bG aJ a d).symm b).2=g (c.symm<|c _);rw[c.left_inv y]
variable[al C Mq][al C i][aC 𝓘(Z,C) ∞ i]{A a:Z}{μ:b9 i}[aK μ]
lemma YS.ED(r:YS A a)(d:H 2){n:Sp->Sp->Z}{e:ib Sp}{f:Sp->Z}(s:bF e)(u:FG e f)(v:∀g∈e,∀l∈e,n g l=f l-f g):cm 2 (lf d n) (pr d⁻¹' e) (λh=>f<|pr d h):=by refine⟨s.preimage<|AH d,λh x=>?_,λg m l y=>v _ m _ y⟩;obtain⟨b,p,c,q,k⟩:=iz h;have z:=r.kc _ ⟨b,p,c,q,d'⟩;have B:=CG d u p q ((bG aJ b c).map_source k) (by rw[(bG aJ b c).left_inv k];exact x);refine((gq h B.contMDiffAt<|z.bW k).congr_of_eventuallyEq ?_).contMDiffWithinAt;filter_upwards[(bG aJ b c).open_source.mem_nhds k]with g m;change _=f (pr d<|(bG aJ b c).symm<|bG aJ b c g);rw[(bG aJ b c).left_inv m]
lemma YS.FJ(q:YS A a)(c:i):∃B:H 2->C→L[Z]S,(∀(b:H 2)(f:Sp->Sp->Z),Sc f->(pr b c).1.2≠0->j 2 (lf b f) c=(Dh f<|pr b c).comp (B b))/\∀(b:H 2)(g:S→L[Z]Z),jD g->XF g (![0,1] b) c=g.comp (B b):=by
 obtain⟨r,l,u,m,h⟩:=iz c;have D:=q.kc _ ⟨r,l,u,m,d'⟩;obtain⟨n,Q⟩:=D.qv h;set d:=bG aJ r u with ad;have E:=d.map_source h;have R:=d.left_inv h;let k:H 2->C->S:=λb e=>la (![0,1] b)<|PP (Pc r) (Pc u) e;have F:∀b,aG Z ∞<|k b:=λb=>(tC _).comp<|dj (bZ l).1 (bZ m).1;have G:∀{v:C→L[Z]Z}{x:S→L[Z]Z}{b:H 2},v.comp (Lc d c)=x.comp (w Z (k b)<|d c)->v=x.comp ((w Z (k b)<|d c).comp (n.symm:C→L[Z]C)):=λ{v x b}p=>by ext T;have:=aE (λU:C→L[Z]Z=>U<|n.symm T) p;simp only[aD,<-Q,l_,n.apply_symm_apply]at this;exact this
 refine⟨λb=>(w Z (k b)<|d c).comp (n.symm:C→L[Z]C),λb f I V=>G ?_,λb g W=>G ?_⟩
 .obtain⟨X,J,K,y,Y,p⟩:=I (pr b c);have M:bk (λe=>pr b<|d.symm e)<|d c:=(AH b).continuousAt.comp<|d.continuousAt_symm E;have N:pr b (d.symm<|d c)=pr b c:=by rw[R]
  rw[kG D (q.ED b K Y p) y h,<-uI I V (s:=λe=>pr b<|d.symm e) (L:=k b) M N ((F b).contDiffAt.differentiableAt<|by simp)<|by filter_upwards[d.open_target.mem_nhds E]with e z;have:=oX l m (![0,1] b) z;fin_cases b;exacts[this,this]];have aa:(λe=>f (pr b c)<|pr b<|d.symm e)=ᶠ[𝓝 (d c)]λe=>((λc=>J<|pr b c)∘d.symm) e-J (pr b c):=by filter_upwards[M.eventually (K.eventually_mem<|by change pr b (d.symm<|d c)∈X;rw[N];exact y)]with e z;exact p _ y _ z
  rw[aa.fderiv_eq,AS]
 rw[q.mZ W.qp _ l m h];exact(g.hasFDerivAt.comp (d c)<|((F b).contDiffAt.differentiableAt<|by simp).hasFDerivAt).fderiv
lemma YS.qB(g:YS A a)(n:∀p∈bw C i,μ.restrict p.source=an p){c d e f:Sp->Sp->Z}(y:Sc c)(z:Sc d)(B:Sc e)(D:Sc f):Nn μ (j 2<|lf 0 c) (j 2<|lf 0 d) (j 2<|lf 1 e) (j 2<|lf 1 f)=(∫h,ml (Dh c h) (Dh d h)∂gg)*∫k,ml (Dh e k) (Dh f k)∂gg:=by
 have E:∀ᵐb∂μ,b∉Zb:=lg.1<|g.ut n;have F:dx λb=>b7<|w0 b:=g.rE.measurable.ennreal_ofReal;have G:Nn μ (j 2<|lf 0 c) (j 2<|lf 0 d) (j 2<|lf 1 e) (j 2<|lf 1 f)=∫b,(b7<|w0 b).toReal•(ml (Dh c b.1) (Dh d b.1)*ml (Dh e b.2) (Dh f b.2))∂μ:=by refine bA ?_;filter_upwards[E]with b I;obtain⟨q,r⟩:=not_or.1 I;obtain⟨J,l,m⟩:=g.FJ b;have s:=m 0 _ co;have u:=m 0 _ cn;have v:=m 1 _ co;have x:=m 1 _ cn;change XF av 0 b=_ at s;change XF au 0 b=_ at u;change XF av 1 b=_ at v;change XF au 1 b=_ at x;rw[l 0 _ y q,l 0 _ z q,l 1 _ B r,l 1 _ D r,Bq,uF<|g.wX b,w0,s,u,v,x,aW,og];rfl
 rw[G,<-integral_withDensity_eq_integral_toReal_smul F<|aw λb=>ou,g.HG n];exact J2 (μ:=gg) (ν:=gg) (λh=>ml (Dh c h)<|Dh d h) λk=>ml (Dh e k)<|Dh f k
omit[al C Mq][al C i][aC 𝓘(Z,C) ∞ i]in lemma zk{b c:ac Sp S}(f:b∈eR)(g:c∈eR){d:S}(h:d∈b.target)(k:b.symm d∈c.source):ao Z ∞ (λl=>c<|b.symm l) d:=by
 have e:=(b.symm.trans c).open_source;have m:d∈(b.symm.trans c).source:=by rw[aU];exact⟨h,k⟩
 exact(((iL f g).contDiffOn (n:=∞) e).contDiffAt<|e.mem_nhds m).restrict_scalars Z
def cS(G:S->Z):Sp->Sp->Z:=Dc λu=>ph G<|hS u
omit[al C Mq][al C i][aC 𝓘(Z,C) ∞ i]in lemma jT{d:S->Z}(e:Qp d):Sc<|cS d:=λk=>by
 obtain⟨c,l,r⟩:=cD k;obtain⟨m,n⟩:=bZ l;set b:Sp->Z:=λs=>d (Pc c<|c s)with F;have u:eN b c.source:=(e.1.continuous.comp m.am.continuous).comp_continuousOn c.continuousOn;refine⟨c.source∩b⁻¹' aV (b k) (1/4),b,u.isOpen_inter_preimage c.open_source bL,⟨r,by rw[a_];exact b0<|by norm_num⟩,λG v x y z=>?_,λf p h q=>?_⟩;.exact bx x (g:=λB=>d<|Pc c B) (e.1.comp m.aO).contDiffAt<|zk v l y z.1
 have D:=p.2;have E:=q.2;rw[a_,g9,kQ,iu]at D E;change rr (ph d (hS h)-ph d (hS f))=_;rw[(n _ p.1).1,(n _ q.1).1,j3 e,j3 e,<-xk,zf];rw[iu];change-(1/2)<b h-b f/\b h-b f<1/2;constructor<;>linarith
omit[al C Mq][al C i][aC 𝓘(Z,C) ∞ i]in lemma xV{b:S→L[Z]Z}(f:jD b){d:Sp}(l:d.1.2≠0):Dh (cS b) d=b:=GD (jT f.qp) l λc g h=>by have m:bk (λe=>b e-b (c d))<|c d:=b.continuous.continuousAt.sub db;have n:∀ᶠe in 𝓝 (c d),b e-b (c d)∈aV (0:Z) (1/2):=m.eventually (bL.eventually_mem<|by change b (c d)-b (c d)∈_;rw[fL];exact b0<|by norm_num);filter_upwards[n,c.open_target.eventually_mem (c.map_source g)]with e p k;change rr (ph b (hS<|c.symm e)-ph b (hS d))=_;rw[h _<|c.map_target k,c.right_inv k,h _ g,j3 f.qp,j3 f.qp,<-xk,zf];rwa[g9,IJ]at p
omit[al C Mq][al C i][aC 𝓘(Z,C) ∞ i]in lemma Cw:∀ᵐv∂gg,v.1.2≠0:=lg.1 ro
omit[al C Mq][al C i][aC 𝓘(Z,C) ∞ i]in lemma wE:∫v,ml (Dh (cS av) v) (Dh (cS au) v)∂gg=2:=by
 have:∫v,ml (Dh (cS av) v) (Dh (cS au) v)∂gg=∫_,(1:Z)∂gg:=by refine bA ?_;filter_upwards[Cw]with v c;rw[xV co c,xV cn c];simp[ml]
 rw[this,zw,Jh,DI];simp
def eS(b c:Sp):Z:=(RR c/RR b).arg
omit[al C Mq][al C i][aC 𝓘(Z,C) ∞ i]in lemma x6:Sc eS:=λb=>by have k:ai λc=>RR c/RR b:=rC.div_const _;refine⟨{c|0<(RR c/RR b).re},λc=>(RR c/RR b).arg,go ak<|dI.comp k,by change 0<(RR b/RR b).re;rw[kS<|rf b];exact pF,λe l d m p=>?_,λc q v r=>yK (rf b) q r⟩;have s:RR (e.symm d)/RR b∈fC:=gy p;have u:ao Z ∞ (λh:S=>(iZ<|RR (e.symm h)/RR b).im) d:=au.contDiff.contDiffAt.comp d<|bx d (g:=iZ) (f:=λh=>RR (e.symm h)/RR b) ((ud (n:=∞) s).restrict_scalars Z)<|(s7 l m).div_const _;simpa only[IB]using u
omit[al C Mq][al C i][aC 𝓘(Z,C) ∞ i]in lemma BP{c:Sp}(e:c.1.2≠0):Dh eS (ic c)=-Dh eS c:=by
 have q:(ic c).1.2≠0:=wf.2 e;obtain⟨y,z,k,r,-,-,-,-,-⟩:=(fq c e).choose_spec;set b:=(fq c e).choose with B;have l:=b.map_source k;have g:=b.continuousAt_symm l;have h:=b.left_inv k;have m:∀ᶠd in 𝓝 (b c),hS (b.symm d)=qT d:=by filter_upwards[b.open_target.eventually_mem l]with d f;rw[r _<|b.map_target f,b.right_inv f]
 have n:=uI x6 q (s:=λd=>ic<|b.symm d) (L:=id) (x₀:=b c) (g6.continuousAt.comp g) (by rw[h]) xj m;have p:=uI x6 e (s:=λd=>b.symm d) (L:=id) (x₀:=b c) g h xj m;rw[wS,u7]at n p;rw[<-n,<-p,<-I5];refine fP ?_;have u:bk (λd=>RR (b.symm d)/RR c)<|b c:=(rC.continuousAt.comp g).div_const _;have v:∀ᶠd in 𝓝 (b c),0<(RR (b.symm d)/RR c).re:=(dI.continuousAt.comp u).eventually (lt_mem_nhds<|by change 0<(RR (b.symm<|b c)/RR c).re;rw[h,kS<|rf c];exact pF);filter_upwards[v]with d f;change(RR (ic<|b.symm d)/RR (ic c)).arg=-(RR (b.symm d)/RR c).arg;have x:RR (ic<|b.symm d)/RR (ic c)=(RR (b.symm d)/RR c)⁻¹:=by rw[yx,yx,inv_div_inv,JY]
 have D:=iu.1<|mR.2<|gy f;rw[x,Ie,ym];intro E;linarith[nR]
omit[al C Mq][al C i][aC 𝓘(Z,C) ∞ i]in lemma Ay{l:S→L[Z]Z}(f:jD l):∫v,ml (Dh (cS l) v) (Dh eS v)∂gg=0:=by
 let d:Sp≃ₜSp:=⟨⟨ic,ic,wM,wM⟩,g6,g6⟩;have g:Di d gg gg:=⟨d.continuous.measurable,EP⟩;have h:=g.integral_comp d.measurableEmbedding λv=>ml (Dh (cS l) v)<|Dh eS v;have k:∫v,ml (Dh (cS l)<|d v) (Dh eS<|d v)∂gg=-∫v,ml (Dh (cS l) v) (Dh eS v)∂gg:=by rw[<-mQ];refine bA ?_;filter_upwards[Cw]with v e;change ml (Dh (cS l)<|ic v) (Dh eS<|ic v)=_;rw[BP e,xV f e,xV f<|wf.2 e];simp only[ml,da];ring
 linarith
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
variable{M:Type}[aj M][al (H 2->S) M][aC 𝓘(Z,H 2->S) ∞ M][aI M][bN M][dH M][bc M]{μ:b9 M}[aK μ]{A:bz 2 M}{e f:g8 Z (aX M)}{a c b d:aX M}{K h g:Z}
lemma fQ.us[d9 M](k:fQ μ e f a c b d K h g)(n:ch 2 M)(R:∀p∈bw (H 2->S) M,μ.restrict p.source=an p)(ar:∀a3,KC<|A.aA a3){m:aX M}(F:m∈e)(a4:¬Ex m)(as:Nn μ a m b d=0)(ax:Nn μ c m b d=0):∃p∈e,Nn μ m p b d=1/\Nn μ a p b d=0/\Nn μ c p b d=0:=by
 have z:∀{l:aX M},Ex<|l-l:=λ{l}=>by rw[fL];exact(j9 M).zero_mem
 have s:=k.fu _ F;have G:=k.fu _ k.ko;have B:=k.fu _ k.oz;have I:=k.gf _ k.j8;have J:=k.gf _ k.mK;obtain⟨q,a',X⟩:=s.f8 n ar;have bb:m+q≠0:=λu=>a4 (by have:m=-q:=Dg u;rw[this];exact(j9 M).neg_mem a');have bf:Qq μ (m+q) (JF A<|m+q)≠0:=λu=>bb<|X.eq_zero_of_Qq n R ar u;set D:=JF A (m+q)with bC;have ay:Cl D:=X.2;obtain⟨r,L,v,Y,p⟩:=k.B8 D ay;have x:=k.fu _ L;have N:=k.gf _ Y;have aa:=x.bg N;have ad:Ex<|m+q-m:=by rwa[eg]
 have ae:∀{l y aM aQ:aX M},l∈e->y∈e->aM∈e->Cl aQ->Nn μ l y aM aQ=0:=λQ T bh bl=>k.nX _ Q _ T _ bh _ bl;have bm:Nn μ (m+q) D b d=Nn μ m r b d:=by
  rw[bO n R s ad aa p I z J z,kU n s x N I J];have:Nn μ m v b d=0:=by rw[c8 v m,ek v b m,ez v b d m,k.nY _ Y _ k.j8 _ k.mK _ s];simp
  rw[this,cO]
 have bo:Nn μ (m+q) D a c=0:=by rw[bO n R s ad aa p G z B z,kU n s x N G B,ae F L k.ko B,ek m a v c,ez m a c v,ae F k.ko k.oz N];simp
 have aS:∀{l y:aX M},l∈e->y∈f->Nn μ l m b d=0->Nn μ (m+q) D l y=0:=λ{l y}Q T u=>by have E:=k.fu _ Q;have ap:=k.gf _ T;rw[bO n R s ad aa p E z ap z,kU n s x N E ap,ae F L Q ap,ek m l v y,k.fk _ F _ Q _ Y _ T,c8 l m,u];simp
 have aY:=k.om (m+q) D X.1 ay;rw[bm,bo,aS k.ko k.j8 as,aS k.oz k.mK ax]at aY;set U:=Nn μ m r b d with bp;have bD:U≠0:=λu=>bf (by rw[aY,u];ring);set V:=Nn μ a r b d with br;set W:=Nn μ c r b d with bB;have a0:∀l:aX M,Nn μ l l b d=0:=λl=>by have:=c8 (μ:=μ) l l b d;linarith
 have aq:∀{l:aX M},Cl l->Nn μ l (U⁻¹•(r+((-V)•c+W•a))+(0:Z)•r) b d=U⁻¹*(Nn μ l r b d-V*Nn μ l c b d+W*Nn μ l a b d):=λ{l}E=>by have a1:=Cl.iv B G (-V) W;rw[c8 _ l,wq n (x.bg a1) x E I J,qw n x a1 E I J,wq n B G E I J,c8 l r,c8 l c,c8 l a];ring
 have a2:=k.te;refine⟨U⁻¹•(r+((-V)•c+W•a))+(0:Z)•r,e.add_mem (e.smul_mem _<|e.add_mem L<|e.add_mem (e.smul_mem _ k.oz)<|e.smul_mem _ k.ko)<|e.smul_mem _ L,?_,?_,?_⟩;.rw[aq s,c8 c m,c8 a m,as,ax,<-bp];field_simp;ring
 .rw[aq G,a0,a2,<-br];ring
 rw[aq B,a0,c8 a c,a2,<-bB];ring
end ab
namespace ab
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
instance:aI Mq:=borel Mq
instance:bN Mq:=⟨d'⟩
variable[al C Mq][al C i][aC 𝓘(Z,C) ∞ Mq][aC 𝓘(Z,C) ∞ i]{A a:Z}{μ:b9 i}[aK μ]{ν:b9 Mq}[aK ν]
lemma YS.lB(z:YS A a)(B:∀b∈bw C i,μ.restrict b.source=an b)(D:∀b∈bw C Mq,ν.restrict b.source=an b){c:ac i Mq}(g:∀f,c f=pM f){b:ac Mq C}(r:b∈bw C Mq){d:ib Mq}(k:aF d)(l:d⊆b.source)(E:d⊆c.target):μ (c.source∩pM⁻¹' d)=ν d:=by
 have F:=z.wz c g b r;have s:aF<|c.source∩pM⁻¹' d:=c.open_source.measurableSet.inter<|bR.continuous.measurable k;have m:∀f,f∈(c.trans b).source↔f∈c.source/\pM f∈b.source:=λf=>by rw[aU];change _/\c f∈b.source↔_;rw[g]
 have G:c.source∩pM⁻¹' d⊆(c.trans b).source:=λf u=>(m f).2 ⟨u.1,l u.2⟩;have I:μ (c.source∩pM⁻¹' d)=an (c.trans b) (c.source∩pM⁻¹' d):=by rw[<-B _ F,b_ s,ve.2 G]
 have J:ν d=an b d:=by rw[<-D _ r,b_ k,ve.2 l]
 rw[I,J,ee _ s,ee _ k];congr 1;ext e;constructor
 .rintro⟨h,N,K⟩;have L:=(c.trans b).map_target h;have n:b (pM<|(c.trans b).symm e)=e:=by have:=(c.trans b).right_inv h;change b (c _)=e at this;rwa[g]at this
  have v:=((m _).1 L).2;have M:b.symm e=pM ((c.trans b).symm e):=by rw[<-n,b.left_inv v,n]
  exact⟨by rw[<-n];exact b.map_source v,by rw[a_,M];exact K⟩
 rintro⟨h,p⟩;have q:b.symm e∈c.target:=E p;have x:pM (c.symm<|b.symm e)=b.symm e:=by rw[<-g,c.right_inv q]
 have y:=c.map_target q;refine⟨?_,y,by change pM (c.symm<|b.symm e)∈d;rw[x];exact p⟩;have:=(c.trans b).map_source<|(m<|c.symm<|b.symm e).2 ⟨y,by rw[x];exact l p⟩;change b (c<|c.symm<|b.symm e)∈_ at this;rwa[c.right_inv q,b.right_inv h]at this
lemma YS.EE(k:YS A a)(E:∀g∈bw C i,μ.restrict g.source=an g)(F:∀g∈bw C Mq,ν.restrict g.source=an g):μ.map pM=(2:qm)•ν:=by
 have G:dx pM:=bR.continuous.measurable;have T:∀h:Mq,∃q:ib Mq,bF q/\h∈q/\∀f⊆q,aF f->μ.map pM f=((2:qm)•ν) f:=λh=>by
  obtain⟨e,rfl⟩:=a9 h;obtain⟨c,g,r,I,J,U,-,-⟩:=k.nW e;obtain⟨b,-,s,K,-,-,-,-⟩:=k.nW (gY e);have V:pM e∈c.target:=by rw[<-r];exact c.map_source I
  have W:pM e∈b.target:=by rw[<-vN,<-s];exact b.map_source K
  have X:c.symm (pM e)=e:=by rw[<-r];exact c.left_inv I
  have Y:b.symm (pM e)=gY e:=by rw[<-vN,<-s];exact b.left_inv K
  have aa:bF<|(c.target∩b.target)∩(λn=>(c.symm n,b.symm n))⁻¹' {L:i×i|L.1≠L.2}:=((c.symm.continuousOn.mono bt).prodMk<|b.symm.continuousOn.mono ck).isOpen_inter_preimage (c.open_target.inter b.open_target)<|Jz fe cV;refine⟨_,aa.inter g.open_source,⟨⟨⟨V,W⟩,?_⟩,U⟩,λf p l=>?_⟩;.change c.symm (pM e)≠b.symm (pM e);rw[X,Y];exact(D1 e).symm
  have ad:pM⁻¹' f=(c.source∩pM⁻¹' f)∪(b.source∩pM⁻¹' f):=by
   ext d;refine⟨λu=>?_,λu=>u.elim (λk=>k.2) λk=>k.2⟩;obtain⟨⟨⟨M,N⟩,v⟩,-⟩:=p u;have x:pM (c.symm<|pM d)=pM d:=by rw[<-r,c.right_inv M]
   have y:pM (b.symm<|pM d)=pM d:=by rw[<-s,b.right_inv N]
   have z:c.symm (pM d)≠b.symm (pM d):=v;rcases iG.1 x.symm with B|B;.exact gy ⟨by rw[<-B];exact c.map_target M,u⟩
   rcases iG.1 y.symm with D|D;.exact gx ⟨by rw[<-D];exact b.map_target N,u⟩
   exact v2 (B.trans D.symm) z
  have ae:C3 (c.source∩pM⁻¹' f)<|b.source∩pM⁻¹' f:=Hl.2 λd Q ap=>by
   obtain⟨⟨-,v⟩,-⟩:=p Q.2;have z:c.symm (pM d)≠b.symm (pM d):=v;refine z ?_;have x:c.symm (pM d)=d:=by rw[<-r];exact c.left_inv Q.1
   have y:b.symm (pM d)=d:=by rw[<-s];exact b.left_inv ap.1
   rw[x,y]
  rw[ep G l,ad,Hg ae<|b.open_source.measurableSet.inter<|G l,k.lB E F r J l (λn m=>(p m).2) λn m=>(p m).1.1.1,k.lB E F s J l (λn m=>(p m).2) λn m=>(p m).1.1.2,Measure.smul_apply,aW,uA]
 choose q R aq g using T;obtain⟨ay,ar,as⟩:=JB λh=>(R h).mem_nhds<|aq h;have ax:=(zD (μ:=μ.map pM) (ν:=(2:qm)•ν) (t:=q) ar).2 λh _=>JA λf l=>by rw[b_ l,b_ l];exact g h _ ck<|l.inter (R h).measurableSet
 rwa[as,uE,uE]at ax
lemma YS.yE(d:YS A a)(e:∀b∈bw C i,μ.restrict b.source=an b)(f:∀b∈bw C Mq,ν.restrict b.source=an b){c:Mq->Z}(g:ai c):∫h,c (pM h)∂μ=2*∫k,c k∂ν:=by rw[<-ll bR.continuous.aemeasurable g.aestronglyMeasurable,d.EE e f,IR];simp
lemma YS.kb(e:YS A a)(q:∀b∈bw C i,μ.restrict b.source=an b)(r:∀b∈bw C Mq,ν.restrict b.source=an b){f g h k:Mq->Mq->Z}(l:dZ 2 f)(m:dZ 2 g)(n:dZ 2 h)(p:dZ 2 k):Nn μ (j 2<|gr f) (j 2<|gr g) (j 2<|gr h) (j 2<|gr k)=2*Nn ν (j 2 f) (j 2 g) (j 2 h) (j 2 k):=by have c:∀{d:Mq->Mq->Z},dZ 2 d->Cl (j 2 d):=λ{d}s=>⟨d,s,λ_=>d'⟩;rw[Nn,Nn,<-e.yE q r<|(c l).eC e.dM (c m) (c n)<|c p];exact bA<|aw λu=>e.Dw l m n p u
lemma YS.EC(d:YS A a)(l:∀b∈bw C i,μ.restrict b.source=an b)(m:∀b∈bw C Mq,ν.restrict b.source=an b){e f:Mq->Mq->Z}(g:dZ 2 e)(h:dZ 2 f):Qq μ (j 2<|gr e) (j 2<|gr f)=2*Qq ν (j 2 e) (j 2 f):=by have k:∀{c:Mq->Mq->Z},dZ 2 c->Cl (j 2 c):=λ{c}n=>⟨c,n,λ_=>d'⟩;rw[Qq,Qq,<-d.yE l m<|(k g).gl d.dM<|k h];exact bA<|aw λp=>d.Ap g h p
def aM(l:S→L[Z]Z)(m:Mq):a5:=ph (kF l)<|hS (fw a9 m).1
def bM(l:S→L[Z]Z)(m:Mq):a5:=ph l<|hS<|sY m
omit[al C Mq][al C i][aC 𝓘(Z,C) ∞ Mq][aC 𝓘(Z,C) ∞ i]in lemma vv{l:S→L[Z]Z}(e:jD l)(y:i):aM l (pM y)=pY (kF l) 0 y:=by
 have h:pM y=pM (fw a9<|pM y):=(jQ a9<|pM y).symm;rcases iG.1 h with r|r;.rw[aM,r];rfl
 rw[aM,r];change ph (kF l) (RT (sg y.1.1.2)<|hS y.1)=ph (kF l) (hS y.1);obtain⟨z,g⟩:=dE.surjective (hS y.1);rw[<-g,iP,j3 e.vp,j3 e.vp,FM]
omit[al C Mq][al C i][aC 𝓘(Z,C) ∞ Mq][aC 𝓘(Z,C) ∞ i]in lemma vx(l:S→L[Z]Z)(y:i):bM l (pM y)=pY l 1 y:=by rw[bM,x_];rfl
lemma YS.uu(k:YS A a){g:Mq->a5}(p:rB λd=>g<|pM d):rB g:=λq=>by
 obtain⟨d,rfl⟩:=a9 q;obtain⟨b,z,f,l,-,-,-,-⟩:=k.nW d;obtain⟨r,s,m,u,v,x⟩:=p d;have y:b.symm (pM d)=d:=by rw[<-f];exact b.left_inv l
 refine⟨b.target∩b.symm⁻¹' r,s∘b.symm,b.symm.isOpen_inter_preimage m,⟨by rw[<-f];exact b.map_source l,by rw[a_,y];exact u⟩,λc e=>?_,λc e=>?_⟩
 .have h:pM (b.symm c)=c:=by rw[<-f,b.right_inv e.1]
  have n:=k.zR f<|b.map_target e.1;rw[h]at n;exact(gq c (v.contMDiffAt<|m.mem_nhds e.2) n).contMDiffWithinAt
 have:=x _ e.2;change g (pM<|b.symm c)=_ at this;have h:pM (b.symm c)=c:=by rw[<-f,b.right_inv e.1]
 rw[h]at this;exact this
lemma YS.tf(h:YS A a){l:S→L[Z]Z}(e:jD l):rB<|aM l:=h.uu (by rw[show(λy=>aM l<|pM y)=pY (kF l) 0 from dB λy=>vv e y];exact h.yF e.vp 0)
lemma YS.tg(h:YS A a){l:S→L[Z]Z}(e:jD l):rB<|bM l:=h.uu (by rw[show(λy=>bM l<|pM y)=pY l 1 from dB λy=>vx l y];exact h.yF e.qp 1)
omit[al C Mq][aC 𝓘(Z,C) ∞ Mq][aC 𝓘(Z,C) ∞ i]in lemma kH{l:S→L[Z]Z}(c:jD l):j 2 (gr<|Dc<|aM l)=XF (kF l) 0:=by rw[XF,show gr (Dc<|aM l)=Dc (pY (kF l) 0)from dB λd=>dB λb=>by rw[gr,Dc,Dc,vv c,vv c]]
omit[al C Mq][aC 𝓘(Z,C) ∞ Mq][aC 𝓘(Z,C) ∞ i]in lemma kI(l:S→L[Z]Z):j 2 (gr<|Dc<|bM l)=XF l 1:=by rw[XF,show gr (Dc<|bM l)=Dc (pY l 1)from dB λc=>dB λb=>by rw[gr,Dc,Dc,vx,vx]]
lemma YS.Ca(e:YS A a){b:S→L[Z]Z}(f:jD b):j 2 (Dc<|aM b)∈HX e.nZ e.mh:=by
 have g:∀c,aM b (rX c)=aM b c:=λc=>by obtain⟨d,rfl⟩:=a9 c;exact(aE (aM b)<|pR d).trans<|(vv f ((d.1,vb):i)).trans (vv f d).symm
 refine⟨Dc<|aM b,(e.tf f).oy,λd=>?_⟩;rw[show pl rX (Dc<|aM b)=Dc (aM b)from dB λh=>dB λk=>by rw[pl,Dc,Dc,g,g]]
lemma YS.Cb(e:YS A a){b:S→L[Z]Z}(g:jD b):j 2 (Dc<|bM b)∈HY e.nZ e.mh:=by
 have f:∀c,bM b (rY c)=bM b c:=λc=>by obtain⟨d,rfl⟩:=a9 c;exact(aE (bM b)<|rv d).trans<|(vx b ((ub,d.2):i)).trans (vx b d).symm
 refine⟨Dc<|bM b,(e.tg g).oy,λd=>?_⟩;rw[show pl rY (Dc<|bM b)=Dc (bM b)from dB λh=>dB λk=>by rw[pl,Dc,Dc,f,f]]
omit[al C i][aC 𝓘(Z,C) ∞ i]in lemma zi{L:ac i C->C->C→L[Z]C→L[Z]Z}(G:∀b∈bw C Mq,@iD i Mq _ _ (iQ aJ) pM L b){q:Mq->Mq->Z}(I:dZ 2 q):Sc (λd M=>q (pM (d,vb))<|pM (M,vb))/\Sc (λe N=>q (pM (ub,e))<|pM (ub,N)):=by
 letI:=iQ aJ;have Q:ai λd:Sp=>pM ((d,vb):i):=bR.continuous.comp (cZ.prodMk ak:ai λd:Sp=>(d,vb));have R:ai λe:Sp=>pM ((ub,e):i):=bR.continuous.comp (ak.prodMk cZ:ai λe:Sp=>(ub,e));constructor
 .intro d;obtain⟨T,k,r,h⟩:=I (pM (d,vb));refine⟨_,λd=>k<|pM (d,vb),h.1.preimage Q,r,λb s u l v=>?_,λU x V y=>h.2.2 _ x _ y⟩;obtain⟨m,W,J⟩:=cD vb;obtain⟨z,B⟩:=my (e₁:=b) (gy tW) (b.map_target l) J;have n:=lQ bR.continuous G h (c:=bG aJ b m) ⟨b,s,m,W,d'⟩ z v;rw[B,b.right_inv l]at n;have D:aG Z ∞ λg:S=>(![g,m vb]:C):=lO.2 λE=>by fin_cases E;exacts[dy,az]
  refine(bx u (f:=λg:S=>(![g,m vb]:C)) n D.contDiffAt).congr_of_eventuallyEq<|aw λg=>?_;exact(aE (λF:i=>k<|pM F)<|oM (gy tW) d'<|m.left_inv J).symm
 intro e;obtain⟨T,k,r,h⟩:=I (pM (ub,e));refine⟨_,λe=>k<|pM (ub,e),h.1.preimage R,r,λb s u l v=>?_,λU x V y=>h.2.2 _ x _ y⟩;obtain⟨p,X,K⟩:=cD ub;obtain⟨z,B⟩:=my (e₂:=b) (gx tV) K (b.map_target l);have n:=lQ bR.continuous G h (c:=bG aJ p b) ⟨p,X,b,s,d'⟩ z v;rw[B,b.right_inv l]at n;have D:aG Z ∞ λg:S=>(![p ub,g]:C):=lO.2 λE=>by fin_cases E;exacts[az,dy]
 refine(bx u (f:=λg:S=>(![p ub,g]:C)) n D.contDiffAt).congr_of_eventuallyEq<|aw λg=>?_;exact(aE (λF:i=>k<|pM F)<|oM (gx tV) (p.left_inv K) d').symm
lemma YS.DW(h:YS A a){x:aX Mq}(k:x∈HX h.nZ h.mh):∃(D:Mq->Mq->Z)(E:Sp->Sp->Z),dZ 2 D/\j 2 D=x/\Sc E/\gr D=lf 0 E:=by obtain⟨D,f,e⟩:=k;have s:=@pa.oy i Mq _ _ (iQ aJ) _ _ _ _ _ vR h.nZ bR.continuous a9 h.mh D f;refine⟨_,_,s,dB e,(zi h.mh f).1,dB λg=>dB λb=>?_⟩;change D (rX<|pM g) (rX<|pM b)=D (pM (g.1,vb)) (pM (b.1,vb));rw[pR,pR]
lemma YS.DX(h:YS A a){x:aX Mq}(k:x∈HY h.nZ h.mh):∃(D:Mq->Mq->Z)(E:Sp->Sp->Z),dZ 2 D/\j 2 D=x/\Sc E/\gr D=lf 1 E:=by obtain⟨D,f,e⟩:=k;have s:=@pa.oy i Mq _ _ (iQ aJ) _ _ _ _ _ vS h.nZ bR.continuous a9 h.mh D f;refine⟨_,_,s,dB e,(zi h.mh f).2,dB λg=>dB λb=>?_⟩;change D (rY<|pM g) (rY<|pM b)=D (pM (ub,g.2)) (pM (ub,b.2));rw[rv,rv]
lemma kB{M:Type}[aI M]{ν:b9 M}(c d:Z)(e f g h:aX M):Nn ν e f (c•g) (d•h)=c*d*Nn ν e f g h:=by rw[Nn,Nn,<-aH];refine bA<|aw λy=>?_;simp only[di,a6,bv,kq];ring
def bf(l:S→L[Z]Z):aX Mq:=(√2)⁻¹•j 2 (Dc<|bM l)
lemma YS.GQ(b:YS A a)(c:∀s∈bw C i,μ.restrict s.source=an s)(e:∀s∈bw C Mq,ν.restrict s.source=an s):fQ ν (HX b.nZ b.mh) (HY b.nZ b.mh) (j 2<|Dc<|aM av) (j 2<|Dc<|aM au) (bf av) (bf au) 2 A<|-(cd*√2):=by
 have d:∀{K:aX i},Ex<|K-K:=λ{K}=>by rw[fL];exact(j9 i).zero_mem
 have L:(√2)⁻¹*(√2)⁻¹=(1/2:Z):=by rw[<-mul_inv,H_<|by norm_num];norm_num
 have f:=λ{u:S→L[Z]Z}(v:jD u)=>(b.tf v).oy;have g:=λ{u:S→L[Z]Z}(v:jD u)=>(b.tg v).oy;have x:=λM=>b.oJ co.qp M;have y:=λM=>b.oJ cn.qp M;have U:XF av 0=j 2 (lf 0<|cS av):=d';have V:XF au 0=j 2 (lf 0<|cS au):=d';have W:XF av 1=j 2 (lf 1<|cS av):=d';have X:XF au 1=j 2 (lf 1<|cS au):=d';have Y:∀{h k:aX i},Cl h->Cl k->Nn μ (XF (kF av) 0) (XF (kF au) 0) h k=Nn μ (XF av 0) (XF au 0) h k:=λa' bb=>bO b.dY c (x 0) (b.qA co 0) (y 0) (b.qA cn 0) a' d bb d;refine⟨λm l=>?_,λm l=>?_,λm l=>DH b.nZ b.mh l,λaa z ad B bh N k _=>?_,λaa z ad B bh N k _=>?_,λaa z ad B cc bl ce bm=>?_,b.Ca co,b.Ca cn,Fo _ _<|b.Cb co,Fo _ _<|b.Cb cn,?_,λm bo l bp=>?_⟩;.exact@CC i Mq _ _ (iQ aJ) _ _ _ _ _ vR b.nZ bR.continuous a9 b.mh m l
 .exact@CC i Mq _ _ (iQ aJ) _ _ _ _ _ vS b.nZ bR.continuous a9 b.mh m l
 .refine(bA<|aw λQ=>?_).trans<|qU _ _;exact@AF i Mq _ _ (iQ aJ) _ _ _ _ _ vR b.nZ bR.continuous a9 b.mh _ _ _ z B N k Q
 .refine(bA<|aw λQ=>?_).trans<|qU _ _;exact@AF i Mq _ _ (iQ aJ) _ _ _ _ _ vS b.nZ bR.continuous a9 b.mh _ _ _ z B N k Q
 .obtain⟨br,cf,ae,rfl,ap,aq⟩:=b.DW z;obtain⟨bB,cg,ar,rfl,as,ax⟩:=b.DW B;obtain⟨ci,bC,R,rfl,ay,aQ⟩:=b.DX bl;obtain⟨cl,bD,T,rfl,aS,aY⟩:=b.DX bm;have D:=b.kb c e ae ar R T;have E:=b.kb c e ae ar (g co)<|g cn;have F:=b.kb c e (f co) (f cn) R T;rw[aq,ax,aQ,aY,b.qB c ap as ay aS]at D;rw[aq,ax,kI,kI,W,X,b.qB c ap as (jT co.qp)<|jT cn.qp,wE]at E;rw[kH co,kH cn,Y ⟨_,b.m5 R,λ_=>d'⟩ ⟨_,b.m5 T,λ_=>d'⟩,aQ,aY,U,V,b.qB c (jT co.qp) (jT cn.qp) ay aS,wE]at F;rw[bf,bf,kB,L];linear_combination(-(1/2:Z))*D+(1/4:Z)*(∫a0,ml (Dh bC a0) (Dh bD a0)∂gg)*E+(1/4:Z)*Nn ν (j 2 br) (j 2 bB) (j 2<|Dc<|bM av) (j 2<|Dc<|bM au)*F
 .have bV:=b.kb c e (f co) (f cn) (g co)<|g cn;rw[kH co,kH cn,kI,kI,Y (x 1)<|y 1,U,V,W,X,b.qB c (jT co.qp) (jT cn.qp) (jT co.qp)<|jT cn.qp,wE]at bV;rw[bf,bf,kB,L];linarith
 obtain⟨n,p,bX⟩:=l;obtain⟨q,r,b1⟩:=bp;obtain rfl:j 2 n=m:=dB bX;obtain rfl:j 2 q=bo:=dB b1;have G:Cl<|j 2<|gr n:=⟨_,b.m5 p,λ_=>d'⟩;have I:Cl<|j 2<|gr q:=⟨_,b.m5 r,λ_=>d'⟩;have b2:=b.HI c G I;have J:=λ{u:S→L[Z]Z}(v:jD u)=>b.qA v 0;have b3:=bO b.dY c G d I d (x 0) (J co) (y 0)<|J cn;have b4:=bO b.dY c G d I d (x 0) (J co) (x 1) d;have b':=bO b.dY c G d I d (y 0) (J cn) (y 1) d;have a1:=b.EC c e p r;have D:=b.kb c e p r (f co)<|f cn;have E:=b.kb c e p r (g co)<|g cn;have F:=b.kb c e p r (f co)<|g co;have a2:=b.kb c e p r (f cn)<|g cn;rw[kH co,kH cn,b3]at D;rw[kI,kI]at E;rw[kH co,kI,b4]at F;rw[kH cn,kI,b']at a2;rw[b2,D,E,F,a2]at a1;have ca:∀h:aX Mq,h=(1:Z)•h:=λh=>(gp Z h).symm;have a3:=kB (ν:=ν) 1 (√2)⁻¹ (j 2 n) (j 2 q) (j 2<|Dc<|aM av)<|j 2<|Dc<|bM av;have a4:=kB (ν:=ν) 1 (√2)⁻¹ (j 2 n) (j 2 q) (j 2<|Dc<|aM au)<|j 2<|Dc<|bM au;rw[<-ca,fW]at a3 a4;rw[bf,bf,kB,L,a3,a4];have cb:√2*(√2)⁻¹=(1:Z):=oj (by positivity);linear_combination(-(1/2:Z))*a1-cd*(Nn ν (j 2 n) (j 2 q) (j 2<|Dc<|aM av) (j 2<|Dc<|bM av)+Nn ν (j 2 n) (j 2 q) (j 2<|Dc<|aM au) (j 2<|Dc<|bM au))*cb
end ab
namespace ab
open Set Filter Topology
open scoped ContDiff Manifold
lemma Eo:∃k c:Z,0<k/\∀y∈tk aJ,∀d∈y.target,∀a,a≠0->0<Om k c y d a (t•a):=by
 obtain⟨k,u,ae,x,ap⟩:=DD;obtain⟨z,F,G⟩:=F0;refine⟨k,u/(4*(z+1)),ae,λy r d I a v=>?_⟩;obtain⟨e,A,h,B,r,aq⟩:=lY k (u/(4*(z+1))) r;rw[r]at I;obtain⟨J,K⟩:=d6.1 I;obtain⟨l,ar⟩:=bZ A;obtain⟨n,as⟩:=bZ B;have L:=eG l<|eI A l (λa v=>(ar a v).1) J;have M:=eG n<|eI B n (λa v=>(as a v).1) K;have N:=AB F G x A J;have Q:=AB F G x B K;set c:=u/(4*(z+1));have R:ao Z ∞ (λb=>c*bp (Pc e b))<|d 0:=bI.mul L;have T:ao Z ∞ (λb=>c*bp (Pc h b))<|d 1:=bI.mul M;have U:ao Z ∞ (λa:C=>c*bp (Pc e<|a 0)) d:=bx d (g:=λb=>c*bp (Pc e b)) (f:=λa:C=>a 0) R (bE Z S 0).contDiffAt;have V:ao Z ∞ (λa:C=>c*bp (Pc h<|a 1)) d:=bx d (g:=λb=>c*bp (Pc h b)) (f:=λa:C=>a 1) T (bE Z S 1).contDiffAt;have ax:ao Z ∞ (UU k∘PP (Pc e) (Pc h)) d:=((ka k).comp<|dj l n).contDiffAt;have ay:VV k c (Pc e) (Pc h)=λa=>(UU k∘PP (Pc e) (Pc h)) a+(c*bp (Pc e<|a 0)+c*bp (Pc h<|a 1)):=dB λa=>by rw[VV,CU];rfl
 have W:∀{p:S->Z}{s:S},ao Z ∞ p s->ju (λb=>c*p b) s=c*ju p s:=λ{p s}X=>by
  have aM:w Z (λb=>c*p b)=ᶠ[𝓝 s]λb=>c•w Z p b:=by filter_upwards[(X.of_le fH).eventually (by simp)]with b aQ;exact fderiv_const_mul (aQ.differentiableAt<|by simp) c
  have aS:w Z (λb=>c•w Z p b) s=c•w Z (w Z p) s:=fderiv_const_smul ((X.fderiv_right (m:=1) kP).differentiableAt<|by simp) c;rw[ju,ju,aM.fderiv_eq,aS];simp only[aZ,aW];ring
 have aY:dd (aN<|VV k c (Pc e)<|Pc h) d a (t•a)=BB k (PP (Pc e) (Pc h) d) (w Z (PP (Pc e)<|Pc h) d a)+(c*ju (λb=>bp<|Pc e b) (d 0)*‖a 0‖^2+c*ju (λb=>bp<|Pc h b) (d 1)*‖a 1‖^2):=by
  have a0:w Z (PP (Pc e)<|Pc h) d (t•a)=t•w Z (PP (Pc e)<|Pc h) d a:=by rw[jO l.am n.am,jO l.am n.am];funext D;fin_cases D<;>simp<;>ring
  rw[ay,kX ax<|U.add V,kX U V];simp only[aP];rw[lS (aw λa1=>wr l n a1) (dj l n).contDiffAt (ka k).contDiffAt,a0,vz (f:=λb=>c*bp (Pc e b)) 0 R,vz (f:=λb=>c*bp (Pc h b)) 1 T,W L,W M];rfl
 rw[aq,aY];have a':=ap (PP (Pc e) (Pc h) d)<|w Z (PP (Pc e)<|Pc h) d a;set q:=w Z (PP (Pc e)<|Pc h) d a with Y;have a2:q 0=dU (Pc e) (d 0)*a 0:=by rw[Y,jO l.am n.am];rfl
 have a3:q 1=dU (Pc h) (d 1)*a 1:=by rw[Y,jO l.am n.am];rfl
 have aa:‖q 0‖^2<=‖q‖^2:=yh (b5 _) (u9 q 0) 2;have ad:‖q 1‖^2<=‖q‖^2:=yh (b5 _) (u9 q 1) 2;rw[a2,v4,l8]at aa;rw[a3,v4,l8]at ad;have a4:0<‖a 0‖^2\/0<‖a 1‖^2:=by
  by_contra r;push_neg at r;refine v<|dB λD=>?_;fin_cases D;.exact Fg.1<|kT dA|>.1 (Bv r.1<|de _)
  exact Fg.1<|kT dA|>.1 (Bv r.2<|de _)
 have bb:0<(c*ju (λb=>bp<|Pc e b) (d 0)+u/2*‖dU (Pc e) (d 0)‖^2)*‖a 0‖^2+(c*ju (λb=>bp<|Pc h b) (d 1)+u/2*‖dU (Pc h) (d 1)‖^2)*‖a 1‖^2:=by
  rcases a4 with E|E;.exact add_pos_of_pos_of_nonneg (H3 N E)<|fZ Q.le<|de _
  exact add_pos_of_nonneg_of_pos (fZ N.le<|de _)<|H3 Q E
 nlinarith[cA aa x.le,cA ad x.le]
lemma z4:∃a d:Z,0<a/\@iO i Mq _ (iQ aJ) pM (Om a d)/\@iO i i _ (iQ aJ) id (Om a d):=by
 obtain⟨a,d,x,u⟩:=Eo;letI:=iQ aJ;refine⟨a,d,x,⟨λe b f c=>BS a d b c,λe b y h f c v g k=>?_,λe b f c=>FA a d b c,u⟩,⟨λe b f c=>BS a d b c,λe b y h f c v g k=>?_,λe b f c=>FA a d b c,u⟩⟩;rotate_left;.obtain rfl:v=e.symm f:=k;exact Ct a d b h c g
 rcases iG.1 k.symm with l|l;.rw[l]at g⊢;obtain⟨m,n,p,q,r⟩:=Ct a d b h c g;exact⟨m,n,p,q.mono λz s=>by rw[s],r⟩
 rw[l]at g⊢;obtain⟨m,n,p,q,r⟩:=FX a d b h c g;exact⟨m,n,p,q.mono λz s=>by rw[s,vN],r⟩
lemma Bf:∃(l p:Z)(h:al C Mq)(k:al C i),0<l/\@aC Z _ C _ _ C _ 𝓘(Z,C) ∞ Mq _ h/\@aC Z _ C _ _ C _ 𝓘(Z,C) ∞ i _ k/\@Fx Mq i _ h _ pM/\@YS l p h k:=by
 obtain⟨l,p,E,r,v⟩:=z4;obtain⟨h,F,G,I⟩:=@iO.ox i Mq _ _ (iQ aJ) _ _ r bR.isLocalHomeomorph a9;obtain⟨k,J,K,z⟩:=@iO.ox i i _ _ (iQ aJ) _ _ v (Homeomorph.refl i).isLocalHomeomorph Function.surjective_id;have m:∀c∈h.atlas,@iD i Mq _ _ (iQ aJ) pM (Om l p) c:=λc e=>by rw[I]at e;exact e
 have s:∀c∈k.atlas,@iD i i _ _ (iQ aJ) id (Om l p) c:=λc e=>by rw[z]at e;exact e
 refine⟨l,p,h,k,E,F,J,⟨iQ aJ,tr aJ,λa f c e=>⟨λd b=>(m c e a f d b.1 b.2).1.contDiffWithinAt,λd b=>⟨λg q=>?_,λg x=>?_⟩⟩⟩,?_⟩;.rw[(m c e a f d b.1 b.2).2,(m c e a f d b.1 b.2).2,@iO.J _ _ _ (iQ aJ) _ _ r a f d b.1]
 .rw[(m c e a f d b.1 b.2).2];exact@iO.Al _ _ _ (iQ aJ) _ _ r a f d b.1 g x
 letI:=h;letI:=k;refine⟨G,K,r,m,λa f c e=>⟨λd b=>(s c e a f d b.1 b.2).1.contDiffWithinAt,λd b=>⟨λg q=>?_,λg x=>?_⟩⟩,λa f y A g q=>?_,λu B c e=>?_⟩;.have n:=(s c e a f d b.1 b.2).2;exact(n _ _).trans<|(@iO.J _ _ _ (iQ aJ) _ _ v a f d b.1 g q).trans (n g q).symm
 .have n:=(s c e a f d b.1 b.2).2;exact lt_of_lt_of_eq (@iO.Al _ _ _ (iQ aJ) _ _ v a f d b.1 g x) (n _ _).symm
 .exact(s _ (a7 C y) a f (a y) (a.map_source A)<|by change a.symm (a y)∈_;rw[a.left_inv A];exact aL _ _).2 g q
 change u.trans c∈k.atlas;rw[z];intro a f d b D;have L:a.symm d∈u.source/\u (a.symm d)∈c.source:=by rw[aU]at D;exact D
 have n:=m c e a f d b (by rw[<-B];exact L.2);have M:(u.trans c)∘id∘a.symm=c∘pM∘a.symm:=dB λN=>aE c<|B _;rw[M];exact n
open MeasureTheory
section
variable[al C Mq][al C i][aC 𝓘(Z,C) ∞ Mq][aC 𝓘(Z,C) ∞ i]{A a:Z}{μ:b9 i}[aK μ]{ν:b9 Mq}[aK ν]
lemma YS.wW(b:YS A a)(e:∀g∈bw C i,μ.restrict g.source=an g)(r:∀g∈bw C Mq,ν.restrict g.source=an g){c:S→L[Z]Z}(d:jD c):Nn ν (j 2<|Dc<|aM c) (j 2<|gh RX) (bf av) (bf au)=0/\Nn ν (bf c) (j 2<|gh RY) (j 2<|Dc<|aM av) (j 2<|Dc<|aM au)=0:=by
 have h:∀{k:aX i},Ex<|k-k:=λ{k}=>by rw[fL];exact(j9 i).zero_mem
 have l:=λ{c:S→L[Z]Z}(d:jD c)=>(b.tf d).oy;have m:=λ{c:S→L[Z]Z}(d:jD c)=>(b.tg d).oy;have s:dZ 2<|gh RX:=rj (s8 b.nZ b.mh) A1;have u:dZ 2<|gh RY:=rj (s9 b.nZ b.mh) A2;have x:gr (gh RX)=lf 0 eS:=dB λk=>dB λy=>by rw[gr,gh,tQ,tQ];rfl
 have z:gr (gh RY)=lf 1 eS:=dB λk=>dB λy=>by rw[gr,gh,tR,tR];rfl
 have n:∀c:S→L[Z]Z,XF c 0=j 2 (lf 0<|cS c):=λ_=>d';have p:∀c:S→L[Z]Z,XF c 1=j 2 (lf 1<|cS c):=λ_=>d';have B:Cl<|j 2<|gr<|gh RX:=⟨_,b.m5 s,λ_=>d'⟩;have D:Cl<|j 2<|gr<|gh RY:=⟨_,b.m5 u,λ_=>d'⟩;have f:=λ{c:S→L[Z]Z}(d:jD c)E=>b.oJ d.qp E;constructor
 .have q:=b.kb e r (l d) s (m co)<|m cn;rw[kH d,kI,kI,bO b.dY e (f d 0) (b.qA d 0) B h (f co 1) h (f cn 1) h,x,n,p,p,b.qB e (jT d.qp) x6 (jT co.qp)<|jT cn.qp,Ay d,iS]at q;rw[bf,bf,kB];have:Nn ν (j 2<|Dc<|aM c) (j 2<|gh RX) (j 2<|Dc<|bM av) (j 2<|Dc<|bM au)=0:=by linarith
  rw[this,fI]
 have q:=b.kb e r (l co) (l cn) (m d) u;rw[kH co,kH cn,kI,bO b.dY e (f co 0) (b.qA co 0) (f cn 0) (b.qA cn 0) (f d 1) h D h,z,n,n,p,b.qB e (jT co.qp) (jT cn.qp) (jT d.qp) x6,Ay d,fI]at q;have v:=kB (ν:=ν) (√2)⁻¹ 1 (j 2<|Dc<|aM av) (j 2<|Dc<|aM au) (j 2<|Dc<|bM c)<|j 2<|gh RY;have:Nn ν (j 2<|Dc<|aM av) (j 2<|Dc<|aM au) (j 2<|Dc<|bM c) (j 2<|gh RY)=0:=by linarith
 rw[gp,this,fI]at v;rw[eE];exact v
end
lemma wB:∃d:al C Mq,@aC Z _ C _ _ C _ 𝓘(Z,C) ∞ Mq _ d/\@ch 2 Mq _ d/\@Fx Mq i _ d _ pM/\¬@Fx Mq Mq _ d _ id:=by
 obtain⟨T,U,d,V,s,u,W,v,a⟩:=Bf;refine⟨d,u,a.dM,v,λx=>?_⟩;obtain⟨X,Y,c⟩:=h8 a.dY;obtain⟨aa,ad,b⟩:=h8 a.dM;obtain⟨ae,f⟩:=qd (M:=Mq) (by obtain⟨y,z,A⟩:=x;exact⟨y,z,λB D m g=>A B D m g⟩);have h:=a.GQ c b;obtain⟨n,E⟩:=HJ a.dM a.nZ a.mh;obtain⟨p,F⟩:=HK a.dM a.nZ a.mh;obtain⟨m,g,G,I,J⟩:=h.us a.dM b f n E (a.wW c b co).1 (a.wW c b cn).1;obtain⟨ap,K,L,N,Q⟩:=h.symm.us a.dM b f p F (a.wW c b co).2 (a.wW c b cn).2;have q:√2≠0:=by positivity
 have R:√2^2=(2:Z):=u8 (by norm_num);have r:∀k:S→L[Z]Z,√2•bf k=j 2 (Dc<|bM k):=λk=>by funext e;ext aq;change√2*((√2)⁻¹*_)=_;rw[<-l5,oj q,fW];rfl
 exact h.x5 a.dM b f dA s.ne' (wf.2<|gj oQ.ne' q) n g p K G (a.wW c b co).1 I (a.wW c b cn).1 J ((eE _ _ _ _).trans L) ((eE _ _ _ _).trans (a.wW c b co).2) ((eE _ _ _ _).trans N) ((eE _ _ _ _).trans (a.wW c b cn).2) ((eE _ _ _ _).trans Q) R (Φ:=λe l=>(![aM av e,aM au e,bM av e,bM au e]:H 4->a5) l) λl=>by
  fin_cases l;.exact(a.tf co).DT
  .exact(a.tf cn).DT
  .change nT (bM av)<|√2•bf av;rw[r];exact(a.tg co).DT
  change nT (bM au)<|√2•bf au;rw[r];exact(a.tg cn).DT
end ab
theorem OMA.disproof:¬(type_of%@OMA.S_mo_410249.main):=λa=>by obtain⟨b,m,d,k,f⟩:=ab.wB;exact f<|@a 2 ab.Mq _ _ _ _ b m d ab.i _ ab.pM ab.bR ab.a9 ab.CB k
