import OMAStatements.S_mo_172577
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Subadditive
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.MetricSpace.Contracting
noncomputable section
open Set Filter MeasureTheory OMA.S_mo_172577
open scoped Topology Classical
abbrev R:=ℝ
abbrev C:=ℂ
abbrev F2:=Fin 2
abbrev F3:=Fin 3
abbrev F4:=Fin 4
abbrev E2:=F2->R
abbrev T_:=(⊤:ℕ∞)
abbrev P3:=ContinuousLinearMap.proj (R:=R) (φ:=fun _:F3=>R)
abbrev P2:=ContinuousLinearMap.proj (R:=R) (φ:=fun _:F2=>R)
abbrev S_ {a:Type}[DecidableEq a](i:a):a->R:=Pi.single i 1
lemma C_ {A B:Type*}[TopologicalSpace A][TopologicalSpace B]{f:A->B}(h:∀ x,ContinuousAt f x):Continuous f:=continuous_iff_continuousAt.mpr h
open _root_.Asymptotics renaming isLittleO_iff->yQ
open _root_.Classical renaming choose_spec->rK,choose->tP
open _root_.Complex renaming I->qW,normSq_apply->tR,ofReal_re->tT,ofReal_im->tU,normSq_eq_norm_sq->uJ,normSq->uY,mul_im->uZ,I_im->vC,I_re->vP,add_im->wQ,abs_im_le_norm->xK,ofRealCLM->xU,mul_re->yD,re_add_im->yV,arg->yX,sub_re->zC,sub_im->zD,normSq_pos->zG,ofReal_cos->zJ,ofReal_sin->zK,ofReal_ne_zero->zP,continuous_im->A4,add_re->B6,exp_eq_exp_iff_exists_int->E9,continuous_ofReal->F0,mem_slitPlane_iff->F6,exp->G0,exp_mul_I->G3,imCLM->I6,norm_mul_cos_arg->I7,norm_mul_sin_arg->I8,norm_eq_sqrt_sq_add_sq->J6,continuous_re->N3,exp_ofReal_re->V9,ext->X7,arg_cos_add_sin_mul_I->Y0,im->AM,norm_real->BG,slitPlane->BJ,reCLM->BO,normSq_add_mul_I->BQ,hasDerivAt_log->CU,measurable_arg->CV,neg_pi_lt_arg->DJ,div_ofReal_im->DL,log_im->DR,ofReal_zero->EC,imCLM_apply->EH,ofReal_add->EO,ofReal_mul->EP,normSq_neg->EQ,normSq_mul->ER,norm_ofNat->EU,arg_le_pi->FJ,norm_mul_exp_arg_mul_I->GO,log->HD,re->HR,div_re->HS,continuous_normSq->II,normSq_eq_zero->IU,abs_re_le_norm->IX,I_sq->JA,contDiffAt_log->JB,normSq_nonneg->JL,normSq_ofReal->JN,div_ofReal_re->JO,arg_real_mul->JS,exp_int_mul->KA,conj_ofReal->KB,normSq_div->KE,ofReal_div->KF,ofReal_one->KG,ofReal_pow->KJ,real_smul->KS,exp_zero->KX,mul_conj->KY,exp_add->LA,inv_def->LB,div_im->LF,norm_I->LJ,conj_I->LL,neg_re->LM,neg_im->LN
open _root_.Continuous renaming subtype_mk->E5,prodMk_left->U2,if_le->KW,smul->LC,div->LH,log->LI,neg->LO
open _root_.ContinuousAt renaming zpow₀->P0,comp_continuousWithinAt->EI,comp->KT
open _root_.ContinuousLinearEquiv renaming equivOfInverse->C7
open _root_.ContinuousLinearMap renaming proj->pZ,ext->rA,comp_apply->sA,proj_apply->sJ,smulRight_apply->sP,mul->sY,id->tJ,apply->vK,opNorm_le_bound->wE,coe_coe->wW,opNorm_comp_le->xM,id_apply->xP,compL->yP,le_opNorm->B9,inr->C4,ext_ring->C5,fst->J4,snd->J5,prod_apply->J7,comp_sub->M6,toSpanSingleton_apply->M7,coe_restrictScalars'->N4,comp_id->O2,pi->T6,id_comp->AC,comp_assoc->GM,smulRightL->GN,mul_apply'->GP,sub_comp->HK,coe_fst'->HL,coe_snd'->HM
open _root_.Convex renaming norm_image_sub_le_of_norm_fderiv_le->uH,norm_image_sub_le_of_norm_deriv_le->vG
open _root_.DFunLike renaming coe->vE
open _root_.ENNReal renaming ofReal->qX,ofReal_mul->wT,toReal_mono->wZ,ofReal_le_ofReal->xQ,toReal_ofReal->xS,toReal_pos->D6,ofReal_ne_top->E6,measurable_ofReal->F5,ofReal_lt_top->W0,ofReal_lt_ofReal_iff->Y7,ofReal_eq_zero->CY,ofReal_pos->EX,toReal_sum->EY,toReal_mul->EZ,lt_ofReal_iff_toReal_lt->GH,ofReal_le_ofReal_iff->HN,ofReal_one->KI,sum_ne_top->KL,mul_ne_top->KN,mul_pos->LD,toReal->LK
open _root_.Filter renaming Tendsto->rB,atTop->rN,eventually_gt_atTop->uC,mem_of_superset->wC,eventually_ge_atTop->wI,tendsto_id->yZ,tendsto_atTop_atTop->AT,EventuallyEq->ED
open _root_.Filter.Eventually renaming of_forall->qQ
open _root_.Filter.Tendsto renaming const_mul_atTop_of_neg->yL,const_mul_atTop->GY
open _root_.Fin renaming sum_univ_two->sT,isValue->tX,zero_eta->wM,mk_one->yR,sum_univ_three->AU,cases->GJ,reduceFinMk->HI,cases_zero->HT
open _root_.Finset renaming range->B3,univ->B8,abs_sum_le_sum_abs->F1,mem_insert->G7,sum_congr->Q3,mem_univ->Y8,card_insert_of_notMem->Z0,card_range->BK,sum_apply->CA,sum_const->CL,mem_union_right->CS,sum_range_succ'->CW,sum_sub_distrib->CX,lt_inf'_iff->EV,sum_le_sum->FP,mem_image->GK,mul_sum->HU,inf'_le->HV
open _root_.Function renaming comp_def->uE,comp_apply->wX,iterate_succ_apply'->C6,invFunOn->N9,Injective->S4,iterate_succ_apply->AE,comp->BT,invFunOn_mem->DH,invFunOn_eq->DP,Surjective->JZ,Bijective->KK,support->KZ
open _root_.HasCompactSupport renaming of_support_subset_isCompact->J0
open _root_.HasDerivAt renaming comp_hasFDerivAt->O3,comp->S0,scomp->GV
open _root_.HasFDerivAt renaming comp_hasDerivAt->tV,fun_sum->Z5,comp->CC,sum->HJ,congr_fderiv->IJ
open _root_.Homeomorph renaming symm_apply_eq->IK
open _root_.Int renaming emod_nonneg->R9,emod_lt_of_pos->AK,dvd_of_emod_eq_zero->BX,mul_ediv_add_emod->DG,lt_floor_add_one->DO,toNat_of_nonneg->EB,natAbs_pos->HQ,floor_le->IT
open _root_.LinearMap renaming det_toMatrix'->tY,toMatrix'_apply->uI,toMatrix'->zZ,det->I5,det_id->Q2,det_comp->S5,id->AA,toMatrix'_mulVec->AL,toMatrix'_mul->CD,toMatrix'_id->CT,comp_assoc->JR,comp_id->KR
open _root_.Matrix renaming cons_val_zero->rM,cons_val_one->rW,det_fin_two->uB,mul_apply->A6,nonsing_inv_mul->L3,det_mul->T5,det_fin_three->X6,cons_val->Y9,det_one->AN,smul_apply->BH,cons_val_fin_one->BY,one_apply->CB,mulVec_mulVec->DN,one_mulVec->FH,mul_assoc->GI
open _root_.MeasurableEmbedding renaming subtype_coe->V6
open _root_.MeasurableEquiv renaming finTwoArrow->O0,piFinTwo->BS,piFinSuccAbove->GQ,piCongrLeft->HO
open _root_.MeasurableSet renaming iUnion->zM,iInter->P6,univ_pi->JK,empty->KC,compl->KD,univ->KM
open _root_.MeasureTheory renaming volume->qP,lintegral_image_eq_lintegral_abs_det_fderiv_mul->rY,IntegrableOn->sH,ae_restrict_of_forall_mem->sN,measure_mono_null->sR,integral_const_mul->uT,setIntegral_congr_fun->vM,tendsto_integral_of_dominated_convergence->vV,ofReal_integral_eq_lintegral_ofReal->wH,setIntegral_mono_on->xA,addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero->yF,setLIntegral_congr_fun->yN,setIntegral_eq_integral_of_forall_compl_eq_zero->zA,MeasurePreserving->zU,integral_prod->D0,setLIntegral_mono'->E1,measure_union_null->E4,integral_prod_symm->F9,measure_mono->I0,measure_iUnion_null->J3,volume_preserving_finTwoArrow->K8,setLIntegral_const->M4,volume_preserving_piFinTwo->N5,lintegral_eq_zero_iff->N8,setIntegral_const->O6,integral_add->Q7,integral_sub->Q9,compl_mem_ae_iff->R0,integrableOn_const->S8,setIntegral_nonneg->T0,integral_prod_mul->V7,integral_image_eq_integral_abs_det_fderiv_smul->V8,setIntegral_indicator->W3,setLIntegral_one->X3,setIntegral_mono_set->Y3,volume_measurePreserving_piCongrLeft->AV,volume_preserving_piFinSuccAbove->BR,tendstoUniformlyOn_of_ae_tendsto->BU,ae_restrict_iff'->CR,measure_biUnion_null_iff->DT,integral_mul_const->FE,lintegral_prod_symm->FG,lintegral_prod_mul->FR,ae_restrict_of_ae->GD,measure_singleton->GG,measure_union_le->HA,Integrable->HZ,ae_iff->JD
open _root_.MeasureTheory.Measure renaming prod_restrict->vL,restrict_apply_univ->O1,restrict_eq_zero->BP,measurePreserving_swap->CG,comap_apply->EE,prod_apply->ET,prod_prod->FM,addHaar_image_linearMap->GF,restrict_congr_set->HW,restrict_apply'->IN,prod_apply_symm->IP,real->LS
open _root_.Metric renaming ball->sW,mem_closedBall->tC,ball_mem_nhds->vA,continuousAt_iff->vB,closedBall->vF,mem_closedBall_self->wJ,uniformContinuousOn_iff->xD,ball_subset_ball->yA,tendsto_atTop->yE,isOpen_iff->yW,isOpen_ball->zI,mem_ball->A3,mem_ball_self->B7,cauchySeq_iff->P5,mem_nhdsWithin_iff->R1,mem_nhds_iff->Z3,measure_ball_pos->BZ,continuous_iff->DK
open _root_.Nat renaming cast_nonneg->tW,cast_pos->G5,le_succ->G6,add_sub_cancel'->R3,cast_succ->R5,pos_of_ne_zero->S6,le_add_right->W9,lt_floor_add_one->X9,floor->AJ,ceil->AP,sub_add_cancel->AS,le_ceil->DQ,lt_of_succ_lt->FO,floor_le->FQ,cast_ne_zero->GU,succ_le_succ->GW,le_floor->JC,mul_pos->JP
open OMA.S_mo_172577 renaming radialCone->yU,RiemannianMetric->zN,unitSphere->A9,SmoothAtlas->K7,christoffel->L1,metricMat->X2,HasVolumeEntropy->CP,sphereMeasure->EM,sectionalNum->JF,riemannCoeff->JG,IsGeodesic->KO
open _root_.Or renaming inl->A8,inr->D1
open _root_.Pi renaming single->pY,smul_apply->uX,add_apply->zR,single_apply->A2,sub_apply->B2,neg_apply->FI,mul_apply->FK
open _root_.Prod renaming dist_eq->L5,ext->FL,norm_def->IM,mk->IW,fst->LP,snd->LQ
open _root_.Quotient renaming exact->AO,mk_surjective->IV,sound->LG,mk->LU,eq->LV
open _root_.Real renaming exp->pX,sin->qC,cos->qD,exp_pos->qF,norm_eq_abs->qI,pi->qZ,exp_add->rC,log->rG,sinh->rL,hasDerivAt_exp->rQ,sqrt->rT,continuous_exp->sC,cos_sq_add_sin_sq->sG,exp_le_exp->sI,dist_eq->sK,exp_zero->sM,cosh->sO,abs_sin_le_one->uA,add_one_le_exp->uU,abs_cos_le_one->uV,exp_log->vJ,hasDerivAt_cos->wA,sq_sqrt->wP,cosh_sq_sub_sinh_sq->wU,hasDerivAt_sin->wY,contDiff_exp->xV,cos_add_int_mul_two_pi->xW,sin_add_int_mul_two_pi->xX,log_le_log->yJ,sinh_pos_iff->yY,log_exp->zQ,sqrt_ne_zero'->A7,hasDerivAt_cosh->C0,hasDerivAt_sinh->G4,hasDerivAt_log->J1,pi_pos->K5,exp_neg->L4,tendsto_exp_atBot->L6,one_le_exp->M5,cos_add_pi->M8,sin_add_pi->M9,continuous_sqrt->P4,sqrt_sq->Q4,volume_Ico->S1,contDiff_cos->T8,cos_add->T9,log_mul->U0,sqrt_nonneg->W7,continuous_cos->Z6,continuous_sin->Z7,sin_add->AB,cosh_eq->AD,log_injOn_pos->AQ,exp_injective->AR,differentiableAt_exp->BE,sqrt_le_sqrt->BF,contDiff_sin->BI,sqrt_pos->BN,cos_add_pi_div_two->CE,sin_add_pi_div_two->CF,differentiable_exp->CI,differentiable_cos->CJ,differentiable_sin->CK,log_nonneg->DE,volume_Ioc->DF,sinh_nonneg_iff->DS,cos_add_two_pi->EF,sin_add_two_pi->EG,mul_self_sqrt->ES,sinh_eq->FN,sqrt_le_iff->GR,one_le_cosh->GX,exp_sub->IY,log_pow->IZ
open _root_.Set renaming indicator_of_mem->vN,disjoint_left->vW,indicator_of_notMem->vX,left_mem_Icc->wD,right_mem_Icc->wO,mem_iUnion->xN,uIoc_subset_uIcc->xR,uIcc_subset_Icc->yK,mem_iUnion₂->B5,mem_preimage->G9,Icc_subset_Icc_right->I2,uIcc_of_le->L9,Icc_subset_Icc->Q0,mem_ofPred_eq->U3,mem_univ->U6,sdiff_subset->W8,not_nonempty_iff_eq_empty->X8,Icc_union_Icc_eq_Icc->Y5,Ioc_subset_Icc_self->Z8,inter_eq_right->BC,mem_image->CM,uIoc_of_le->DC,range_domRestrict->DI,InjOn->EK,inter_subset_right->FA,subset_univ->HF,mem_Icc->JE,mem_iInter->KQ
open _root_.Subtype renaming ext->uQ,countable->T7,dist_eq->DD,val_injective->JM,val->JQ
open _root_.Topology renaming IsOpenEmbedding->IL
open _root_.WithTop renaming coe_le_coe->D7
open _root_ renaming fderiv->qA,continuous_const->qB,le_trans->qE,mul_le_mul_of_nonneg_left->qG,HasDerivAt->qH,Continuous->qJ,continuous_iff_continuousAt->qK,lt_of_lt_of_le->qL,mul_le_mul_of_nonneg_right->qN,abs_nonneg->qO,HasFDerivAt->qR,continuous_id->qS,abs_of_pos->qU,lt_of_le_of_lt->qV,continuous_apply->qY,sq_nonneg->rD,abs_mul->rF,smul_eq_mul->rH,DifferentiableAt->rI,mul_le_mul->rO,congr_fun->rP,div_le_div_of_nonneg_right->rR,tendsto_const_nhds->rU,MeasurableSet->rV,hasDerivAt_id->rZ,min_le_right->sB,min_le_left->sD,congrArg->sE,contDiff_const->sF,continuous_subtype_val->sL,le_max_left->sQ,ContDiff->sS,contDiffAt_const->sU,sq_pos_of_pos->sV,le_max_right->sX,IntervalIntegrable->sZ,dist_eq_norm->tA,norm_nonneg->tD,le_rfl->tE,tendsto_one_div_add_atTop_nhds_zero_nat->tF,ContinuousOn->tG,zero_le_one->tI,abs_of_nonneg->tL,one_ne_zero->tM,abs_add_le->tN,mul_comm->tO,intervalIntegrable_const->tQ,sub_zero->tZ,mul_left_cancel₀->uD,hasFDerivAt_const->uF,abs_le->uG,div_lt_iff₀->uK,mul_assoc->uL,div_mul_eq_mul_div->uM,mul_nonneg->uN,tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within->uO,hasFDerivAt_id->uP,zero_lt_one->uR,abs_sub_abs_le_abs_sub->uS,mul_one->uW,map_smul->vD,Measurable->vI,measurable_pi_apply->vO,mul_lt_mul_of_pos_left->vQ,pi_norm_le_iff_of_nonneg->vR,mul_zero->vS,add_neg_cancel->vT,monotoneOn_of_deriv_nonneg->vU,measurable_const->vY,norm_le_pi_norm->vZ,measurableSet_Ico->wF,dist_zero_right->wG,add_zero->wK,antitoneOn_of_deriv_nonpos->wL,div_le_iff₀->wN,lt_of_le_of_ne->wR,isCompact_closedBall->wS,continuous_pi->wV,eventually_nhds_iff->xB,interior_subset->xC,zero_add->xE,continuous_snd->xF,TopologicalSpace->xG,div_eq_mul_inv->xH,isCompact_Icc->xI,measurableSet_Ioc->xJ,continuousOn_const->xO,funext->xT,tendsto_natCast_atTop_atTop->xY,isOpen_lt->yB,deriv->yC,eq_or_lt_of_le->yG,hasDerivAt_iff_hasFDerivAt->yH,convex_Icc->yI,one_mul->yM,inv_mul_cancel_left₀->yO,ContDiffAt->yS,add_sub_cancel_left->yT,cauchySeq_tendsto_of_complete->zB,zpow_neg->zE,hasDerivAt_id'->zF,measurable_pi_lambda->zO,continuous_fst->zT,map_add->zV,sub_eq_add_neg->zW,tendsto_of_tendsto_of_tendsto_of_le_of_le'->zX,div_eq_inv_mul->zY,mul_le_of_le_one_left->A5,mul_nonpos_of_nonpos_of_nonneg->B0,hasDerivAt_const->B1,abs_neg->B4,mul_right_cancel₀->C8,tendsto_nhds_unique->C9,mul_le_of_le_one_right->D2,contDiff_id->D3,exists_nat_gt->D4,fderiv_const_mul->D5,lt_min->D8,zpow_ofNat->D9,neg_add_cancel->E0,div_pos->E7,is_const_of_deriv_eq_zero->F7,mem_interior_iff_mem_nhds->F8,norm_add_le->G8,le_abs_self->H0,div_le_div_iff₀->I1,abs_sub_comm->I3,HasStrictFDerivAt->I4,abs_lt->I9,mul_pos->J2,zero_mul->J8,IsOpen->J9,le_of_lt->K0,mul_nonpos_of_nonneg_of_nonpos->K1,mul_lt_mul_of_pos_right->K2,contDiff_iff_contDiffAt->K3,HasDerivWithinAt->K4,le_antisymm->K9,zero_ne_one->L0,NormedAddCommGroup->L7,ContinuousAt->L8,max_eq_right->M0,abs_le_of_sq_le_sq->M3,continuous_norm->N0,sub_self->N1,norm_smul->N2,Matrix->N7,HasFDerivWithinAt->O4,isCompact_univ_pi->O5,div_mul_cancel₀->O7,measurableSet_Iic->O8,div_le_div_iff_of_pos_right->O9,hasFDerivAt_pi->P7,div_le_one->P8,mul_self_le_mul_self->P9,inter_mem_nhdsWithin->Q1,norm_sub_rev->Q5,IsCompact->Q6,zpow_natCast->Q8,hasFDerivAt_iff_isLittleO->R2,if_pos->R4,le_of_tendsto->R6,le_div_iff₀->R7,le_of_tendsto_of_tendsto->R8,abs_sub->S3,div_nonneg->S7,pow_le_pow_left₀->S9,nhdsWithin->T1,nhdsWithin_le_nhds->T2,Countable->T3,sub_eq_zero->T4,sq_pos_of_ne_zero->U4,sq_abs->U5,not_lt->U7,min_eq_right->U8,Ioo_mem_nhds->U9,differentiableAt_const->V0,measurableSet_Iio->V1,contDiff_snd->V2,convex_closedBall->V3,ciInf_le_of_le->V4,measurableSet_Ioi->V5,OpenPartialHomeomorph->W1,le_mul_of_one_le_left->W4,exists_lt_of_lt_ciSup->W5,exists_lt_of_ciInf_lt->W6,ContDiffOn->X0,add_le_add->X1,smul_smul->X4,sub_nonneg->X5,one_smul->Y1,inv_anti₀->Y2,contDiff_pi->Y4,measurableSet_eq_fun->Y6,not_le->Z1,exists_rat_btwn->Z2,differentiableAt_id->Z9,dif_pos->AF,interior_Icc->AG,Iio_mem_nhds->AH,contDiff_fst->AI,inv_eq_one_div->AW,lt_or_gt_of_ne->AX,le_total->AY,neg_le_abs->AZ,measurable_fst->BA,le_of_eq->BB,le_ciSup_of_le->BD,NormedSpace->BL,sub_pos->BM,abs_of_nonpos->BV,lt_div_iff₀->BW,zero_smul->CN,IsClosed->CO,le_ciSup->CQ,ENNReal->CZ,one_le_div->DA,isClosed_Icc->DB,isClosed_eq->DU,measurable_snd->DV,isClosed_le->DW,isCompact_uIcc->DX,ciInf_le->DY,mul_add->EA,lt_add_of_pos_right->EJ,contDiffAt_pi->EL,ge_of_tendsto->EN,isPreconnected_Icc->FB,ContinuousWithinAt->FC,one_le_two->FD,nonpos_iff_eq_zero->FF,zero_sub->FS,mul_sub->FT,Icc_mem_nhds->FU,measurableSet_Icc->FV,map_sub->FW,add_comm->FX,BddAbove->FY,BddBelow->FZ,le_ciInf->GA,ciSup_le->GB,measurableSet_Ici->GC,if_neg->HB,max_le->HC,min_eq_left->HG,gt_mem_nhds->HH,not_not->HP,ConnectedSpace->HX,lt_trans->HY,norm_mul->IA,le_top->IB,hasDerivAt_inv->IC,le_or_gt->ID,div_lt_one->IE,le_csSup->IF,le_min->IG,dist_triangle4->IH,add_assoc->IQ,CauchySeq->IS,max_lt->JH,abs_div->JI,inv_pos->JJ,pow_ne_zero->JT,zpow_pos->JU,dist_nonneg->JV,ne_of_gt->JW,max_eq_left->JX,norm_sub_le->JY,add_nonneg->KP,Fintype->KU,pow_pos->KV,Finite->LR
open _root_.intervalIntegral renaming integral_eq_sub_of_hasDerivAt->qM,norm_integral_le_of_norm_le_const->qT,integral_mono_on->rJ,integral_const_mul->rS,integral_add_adjacent_intervals->rX,integral_congr->tB,integral_sub->tH,integral_hasDerivAt_right->tK,abs_integral_le_integral_abs->tS,integral_const->vH,integral_of_le->wB,integral_comp_sub_left->xZ,norm_integral_le_of_norm_le->zL,integral_nonneg->zS,continuousOn_primitive_interval'->E8,integral_add->K6,integral_comp_add_right->N6,integral_mono_interval->DM,continuous_primitive->DZ,integral_congr_ae->EW,integral_same->GS,integral_symm->GZ,integral_neg->HE
lemma eB {a E:Type*}[KU a][L7 E][BL R E] {f:E->a->R} {L:E →L[R] (a->R)} {x:E} (h:∀ i:a,qR (fun y=>f y i) ((pZ (R:=R) (φ:=fun _:a=>R) i).comp L) x):qR f L x:=P7.mpr h
lemma eD {a:Type*}[KU a] {g:R->R} {b:R} (i:a) {x:a->R} (hg:qH g b (x i)):qR (fun y:a->R=>g (y i)) (b•pZ (R:=R) (φ:=fun _:a=>R) i) x:=IJ (hg.comp_hasFDerivAt (E:=a->R) x (pZ (R:=R) (φ:=fun _:a=>R) i).hasFDerivAt)
  (rA fun v=>by simp)
abbrev cG:=ℤ×ℤ×ℤ×ℤ
def eJ:cG:=(1,0,0,0)
def eT (q:cG):cG:=(q.1, -q.2.1, -q.2.2.1, -q.2.2.2)
def pR (p q:cG):cG:=(p.1-q.1,p.2.1-q.2.1,p.2.2.1-q.2.2.1,p.2.2.2-q.2.2.2)
def cE (p q:cG):cG:=
 let (a,b,c,d):=p;let (e,f,g,h):=q
 (a*e+3*b*f+5*c*g-15*d*h,a*f+b*e-5*c*h+5*d*g,a*g+c*e+3*b*h-3*d*f,a*h+d*e+b*g-c*f)
def bZ (q:cG):ℤ:=q.1^2-3*q.2.1^2-5*q.2.2.1^2+15*q.2.2.2^2
lemma lH (p q r:cG):cE (cE p q) r=cE p (cE q r):=by rcases p with ⟨a,b,c,d⟩;rcases q with ⟨e,f,g,h⟩;rcases r with ⟨i,j,k,l⟩;simp only[cE,Prod.mk.injEq];refine ⟨by ring,by ring,by ring,by ring⟩
lemma mZ (q:cG):cE q eJ=q:=by rcases q with ⟨a,b,c,d⟩;simp[cE,eJ]
lemma nA (q:cG):cE eJ q=q:=by rcases q with ⟨a,b,c,d⟩;simp[cE,eJ]
lemma nB (q:cG):cE q (eT q)=(bZ q,0,0,0):=by rcases q with ⟨a,b,c,d⟩;simp only[cE,eT,bZ,Prod.mk.injEq];refine ⟨by ring,by ring,by ring,by ring⟩
lemma lI (q:cG):cE (eT q) q=(bZ q,0,0,0):=by rcases q with ⟨a,b,c,d⟩;simp only[cE,eT,bZ,Prod.mk.injEq];refine ⟨by ring,by ring,by ring,by ring⟩
lemma kG (n:ℤ) (q:cG):cE (n,0,0,0) q=(n*q.1,n*q.2.1,n*q.2.2.1,n*q.2.2.2):=by rcases q with ⟨a,b,c,d⟩;simp[cE]
lemma kH (p q:cG):bZ (cE p q)=bZ p*bZ q:=by rcases p with ⟨a,b,c,d⟩;rcases q with ⟨e,f,g,h⟩;simp only[cE,bZ];ring
lemma lJ (q:cG):bZ (eT q)=bZ q:=by rcases q with ⟨a,b,c,d⟩;simp only[eT,bZ];ring
lemma lK {a b:ℤ} (h:(5:ℤ) ∣ a^2-3*b^2):(5:ℤ) ∣ a/\(5:ℤ) ∣ b:=by
 have g:(a % 5)^2 % 5=3*(b % 5)^2 % 5:=by
  have e:=Int.emod_eq_zero_of_dvd h;have i:a=5*(a/5)+a % 5:=(DG a 5).symm;have j:b=5*(b/5)+b % 5:=(DG b 5).symm
  have k:a^2-3*b^2=(a % 5)^2-3*(b % 5)^2+5*(5*(a/5)^2+2*(a/5)*(a % 5)-15*(b/5)^2-6*(b/5)*(b % 5)):=by
   conv_lhs=>rw[i,j]
   ring
  rw[k,Int.add_mul_emod_self_left] at e;omega
 have f:∀ r:ℤ,0<=r->r<5->r=0\/r=1\/r=2\/r=3\/r=4:=by omega
 have l:=f (a % 5) (R9 a (by omega)) (AK a (by omega));have m:=f (b % 5) (R9 b (by omega)) (AK b (by omega))
 have e:a % 5=0/\b % 5=0:=by
  rcases l with c | c | c | c | c<;>rcases m with d | d | d | d | d<;>
   (rw[c,d] at g;omega)
 exact ⟨BX e.1,BX e.2⟩
lemma nC (q:cG):bZ q=0↔q=(0,0,0,0):=by
 refine ⟨?_,fun h=>by subst h;simp[bZ]⟩
 suffices ∀ N:ℕ,∀ q:cG,(q.1^2+q.2.1^2+q.2.2.1^2+q.2.2.2^2).toNat<=N->bZ q=0->q=(0,0,0,0) from fun h=>this _ q tE h
 intro N
 induction N using Nat.strong_induction_on with
 | h N m=>
  intro ⟨a,b,c,d⟩ hle hn
  by_cases k:a=0/\b=0/\c=0/\d=0
  · rcases k with ⟨rfl,rfl,rfl,rfl⟩;rfl
  · have n:(5:ℤ) ∣ a^2-3*b^2:=
     ⟨c^2-3*d^2,by dsimp only[bZ] at hn;linarith⟩
    obtain ⟨⟨e,rfl⟩,⟨f,rfl⟩⟩:=lK n
    have o:(5:ℤ) ∣ c^2-3*d^2:=
     ⟨e^2-3*f^2,by dsimp only[bZ] at hn;linarith⟩
    obtain ⟨⟨g,rfl⟩,⟨i,rfl⟩⟩:=lK o;have p:bZ (e,f,g,i)=0:=by dsimp only[bZ] at hn⊢;linarith
    let j:ℤ:=e^2+f^2+g^2+i^2
    have v:0<j:=by
     have r:0<=j:=by positivity
     rcases yG r with w | s
     · exfalso;apply k
       have:e=0/\f=0/\g=0/\i=0:=by refine ⟨?_,?_,?_,?_⟩<;>nlinarith[rD e,rD f,rD g,rD i]
       rcases this with ⟨rfl,rfl,rfl,rfl⟩;simp
     · exact s
    have t:(5*e)^2+(5*f)^2+(5*g)^2+(5*i)^2=25*j:=by dsimp only[j];ring
    have u:j.toNat<N:=by dsimp only at hle;rw[t] at hle;omega
    have l:=m j.toNat u (e,f,g,i) tE p;simp only[Prod.mk.injEq] at l;rcases l with ⟨rfl,rfl,rfl,rfl⟩;simp
def dN (v:F4->R):N7 (F2) (F2) R:=
 let a:=rT 3;let b:=rT 5
 !![v 0+v 1*a,(v 2+v 3*a)*b;(v 2-v 3*a)*b,v 0-v 1*a]
def eP (q:cG):F4->R:=![(q.1:R),(q.2.1:R),(q.2.2.1:R),(q.2.2.2:R)]
def bC (q:cG):N7 (F2) (F2) R:=dN (eP q)
lemma nD (v:F4->R):(dN v).det=v 0^2-3*v 1^2-5*v 2^2+15*v 3^2:=by have a:rT 3^2=3:=wP (by norm_num);have b:rT 5^2=5:=wP (by norm_num);simp only[dN,Matrix.det_fin_two_of];linear_combination (-(v 1^2)+5*v 3^2)*a+(-(v 2^2)+v 3^2*rT 3^2)*b
lemma kI (q:cG):(bC q).det=(bZ q:R):=by rcases q with ⟨a,b,c,d⟩;rw[bC,nD];simp[eP,bZ]
lemma lL:bC eJ=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[bC,dN,eP,eJ]
lemma kJ (p q:cG):bC (cE p q)=bC p*bC q:=by
 rcases p with ⟨k,c,d,a⟩;rcases q with ⟨l,e,f,b⟩;have g:rT 3^2=3:=wP (by norm_num);have h:rT 5^2=5:=wP (by norm_num)
 ext i j;fin_cases i<;>fin_cases j<;>
  simp[bC,dN,eP,cE,A6,sT]
 · linear_combination (-(c:R)*e+5*(a:R)*b)*g+(-(d:R)*f+(a:R)*b*rT 3^2+((d:R)*b-(f:R)*a)*rT 3)*h
 · linear_combination ((-(c:R)*b+(a:R)*e)*rT 5)*g
 · linear_combination ((-(c:R)*b+(a:R)*e)*rT 5)*g
 · linear_combination (-(c:R)*e+5*(a:R)*b)*g+(-(d:R)*f+(a:R)*b*rT 3^2-((d:R)*b-(f:R)*a)*rT 3)*h
lemma pS:S4 dN:=by
 intro u v h;have a:rT 3≠0:=A7.mpr (by norm_num);have b:rT 5≠0:=A7.mpr (by norm_num);have e:u 0+u 1*rT 3=v 0+v 1*rT 3:=by simpa[dN] using rP (rP h 0) 0
 have f:u 0-u 1*rT 3=v 0-v 1*rT 3:=by simpa[dN] using rP (rP h 1) 1
 have c:(u 2+u 3*rT 3)*rT 5=(v 2+v 3*rT 3)*rT 5:=by simpa[dN] using rP (rP h 0) 1
 have d:(u 2-u 3*rT 3)*rT 5=(v 2-v 3*rT 3)*rT 5:=by simpa[dN] using rP (rP h 1) 0
 have g:=C8 b c;have j:=C8 b d
 ext i;fin_cases i<;>simp only[wM,yR,HI,tX]
 · linarith
 · exact C8 a (by linarith)
 · linarith
 · exact C8 a (by linarith)
def fT (q:cG):Prop:=bZ q=1/\(7:ℤ) ∣ q.1-1/\(7:ℤ) ∣ q.2.1/\(7:ℤ) ∣ q.2.2.1/\(7:ℤ) ∣ q.2.2.2
abbrev aU:={q:cG//fT q}
lemma nE:fT eJ:=by simp[fT,eJ,bZ]
lemma nF {q:cG} (a:fT q):fT (eT q):=by rcases a with ⟨b,c,d,e,f⟩;exact ⟨by rw[lJ,b],c,dvd_neg.mpr d,dvd_neg.mpr e,dvd_neg.mpr f⟩
lemma nG {p q:cG} (o:fT p) (r:fT q):fT (cE p q):=by
 rcases p with ⟨s,A,B,D⟩;rcases q with ⟨t,E,F,G⟩;rcases o with ⟨u,⟨a,v⟩,⟨c,i⟩,⟨d,j⟩,⟨e,k⟩⟩;rcases r with ⟨w,⟨b,x⟩,⟨f,l⟩,⟨g,m⟩,⟨h,n⟩⟩;dsimp only at v i j k x l m n;have y:s=7*a+1:=by linarith
 have z:t=7*b+1:=by linarith
 refine ⟨by rw[kH,u,w,uW],?_,?_,?_,?_⟩<;>
  simp only[cE,y,z,i,l,j,m,k,n]
 · exact ⟨7*a*b+a+b+21*c*f+35*d*g-105*e*h,by ring⟩
 · exact ⟨(7*a+1)*f+c*(7*b+1)-35*d*h+35*e*g,by ring⟩
 · exact ⟨(7*a+1)*g+d*(7*b+1)+21*c*h-21*e*f,by ring⟩
 · exact ⟨(7*a+1)*h+e*(7*b+1)+7*c*g-7*d*f,by ring⟩
instance:Group aU where
 mul p q:=⟨cE p.1 q.1,nG p.2 q.2⟩
 one:=⟨eJ,nE⟩
 inv q:=⟨eT q.1,nF q.2⟩
 mul_assoc p q r:=uQ (lH p.1 q.1 r.1)
 one_mul q:=uQ (nA q.1)
 mul_one q:=uQ (mZ q.1)
 inv_mul_cancel q:=uQ (by change cE (eT q.1) q.1=eJ;rw[lI,q.2.1];rfl)
lemma nH {b a:cG} {N:ℤ} (e:N≠0) (hn1:bZ b=N) (f:bZ a=N) (hc1:7*N ∣ b.1-a.1) (q:7*N ∣ b.2.1-a.2.1) (hc3:7*N ∣ b.2.2.1-a.2.2.1) (r:7*N ∣ b.2.2.2-a.2.2.2):∃ s:aU,cE a s.1=b:=by
 obtain ⟨g,v⟩:=hc1;obtain ⟨i,x⟩:=q;obtain ⟨j,y⟩:=hc3;obtain ⟨k,z⟩:=r;let w:cG:=(g,i,j,k);let t:cG:=cE (eT a) w;let u:cG:=(1+7*t.1,7*t.2.1,7*t.2.2.1,7*t.2.2.2)
 have l:cE (N,0,0,0) u=cE (eT a) b:=by
  rw[kG];have A:b=(a.1+7*N*g,a.2.1+7*N*i,a.2.2.1+7*N*j,a.2.2.2+7*N*k):=by rcases b with ⟨B,D,E,F⟩;rcases a with ⟨m,n,o,p⟩;simp only[Prod.mk.injEq] at v x y z⊢;exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have d:=lI a;rw[f] at d;rcases a with ⟨m,n,o,p⟩;simp only[Prod.mk.injEq,cE,eT] at d;rw[A];dsimp only[u,t,w,cE,eT];simp only[Prod.mk.injEq]
  exact ⟨by linear_combination -d.1,by linear_combination -d.2.1,
            by linear_combination -d.2.2.1,by linear_combination -d.2.2.2⟩
 have G:bZ u=1:=by have h:=sE bZ l;rw[kH,kH,lJ,hn1,f,show bZ (N,0,0,0)=N^2 by simp[bZ]] at h;exact uD (JT 2 e) (by linarith)
 refine ⟨⟨u,G,⟨t.1,by dsimp[u];ring⟩,⟨t.2.1,rfl⟩,⟨t.2.2.1,rfl⟩,⟨t.2.2.2,rfl⟩⟩,?_⟩
 have c:cE (N,0,0,0) (cE a u)=cE (N,0,0,0) b:=by
  have H:cE (N,0,0,0) (cE a u)=cE a (cE (N,0,0,0) u):=by rcases a with ⟨m,n,o,p⟩;rcases u with ⟨J,K,L,O⟩;simp only[cE,Prod.mk.injEq];exact ⟨by ring,by ring,by ring,by ring⟩
  rw[H,l,<-lH,nB,f]
 rw[kG,kG] at c;rcases hq:cE a u with ⟨P,Q,S,T⟩;rcases b with ⟨B,D,E,F⟩;rw[hq] at c;simp only[Prod.mk.injEq] at c⊢;exact ⟨uD e c.1,uD e c.2.1,uD e c.2.2.1,uD e c.2.2.2⟩
def hZ (A:N7 (F2) (F2) R):F4->R:=![A 0 0,A 0 1,A 1 0,A 1 1]
def eE (g:N7 (F2) (F2) R):(F4->R) →ₗ[R] (F4->R) where
 toFun v:=hZ (dN v*g)
 map_add' u v:=by
  ext i;fin_cases i<;>
   simp[hZ,dN,A6,sT]<;>ring
 map_smul' c v:=by
  ext i;fin_cases i<;>
   simp[hZ,dN,A6,sT]<;>ring
lemma nI (g:N7 (F2) (F2) R) (e:g.det=1):|(I5 (eE g))|=60:=by
 let Rlin:(F4->R) →ₗ[R] (F4->R):=
  {toFun:=fun w=>![w 0*g 0 0+w 1*g 1 0,w 0*g 0 1+w 1*g 1 1,w 2*g 0 0+w 3*g 1 0,w 2*g 0 1+w 3*g 1 1]
   map_add':=fun u v=>by ext i;fin_cases i<;>simp<;>ring
   map_smul':=fun c v=>by ext i;fin_cases i<;>simp<;>ring}
 have f:eE g=Rlin.comp (eE 1):=by
  ext v i;fin_cases i<;>
   simp[eE,Rlin,hZ,A6,sT]
 have d:∀ M:N7 (F4) (F4) R,M.det=M 0 0*(M 1 1*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 1*M 3 3-M 2 3*M 3 1)+M 1 3*(M 2 1*M 3 2-M 2 2*M 3 1))-M 0 1*(M 1 0*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 2-M 2 2*M 3 0))+M 0 2*(M 1 0*(M 2 1*M 3 3-M 2 3*M 3 1)-M 1 1*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 1-M 2 1*M 3 0))-M 0 3*(M 1 0*(M 2 1*M 3 2-M 2 2*M 3 1)-M 1 1*(M 2 0*M 3 2-M 2 2*M 3 0)+M 1 2*(M 2 0*M 3 1-M 2 1*M 3 0)):=fun M=>by
  rw[Matrix.det_succ_row_zero,Fin.sum_univ_four];simp only[X6,Matrix.submatrix_apply,tX]
  have h:∀(i:F4) (j:F3),i.succAbove j=
   if j.1< i.1 then ⟨j.1,by omega⟩ else ⟨j.1+1,by omega⟩:=fun i j=>by
   fin_cases i<;>fin_cases j<;>rfl
  simp only[h,Fin.val_zero,Fin.val_one,Fin.val_two,show (3:F4).1=3 from rfl,show (Fin.succ 2:F4)=3 from rfl];norm_num;have k:∀ a:2<4,(⟨2,a⟩:F4)=2:=fun _=>rfl;have b:∀ a:3<4,(⟨3,a⟩:F4)=3:=fun _=>rfl;simp only[k,b];ring
 have q:∀ i j:F4,(pY j (1:R):F4->R) i=if i=j then 1 else 0:=fun i j=>A2 j (1:R) i
 have l:I5 Rlin=1:=by
  have m:g 0 0*g 1 1-g 0 1*g 1 0=1:=by simpa[uB] using e
  rw[<-tY Rlin,d];simp[uI,Rlin];linear_combination (g 0 0*g 1 1-g 0 1*g 1 0+1)*m
 have n:|I5 (eE 1)|=60:=by
  have b:rT 3^2=3:=wP (by norm_num);have o:rT 5^2=5:=wP (by norm_num);have p:(zZ (eE 1)).det=60:=by rw[d];simp[uI,eE,hZ,dN];linear_combination (4*rT 5^2)*b+12*o
  rw[<-tY (eE 1),p];norm_num
 rw[f,S5,l,yM,n]
lemma nJ (g:N7 (F2) (F2) R) (A:g.det=1):∃ q:cG,q≠(0,0,0,0)/\∀ i j:F2,|(bC q*g) i j|<4:=by
 have l:|I5 (eE g)|=60:=nI g A;have D:I5 (eE g)≠0:=fun o=>by rw[o,abs_zero] at l;norm_num at l
 let c:N7 (F4) (F4) R:=zZ (eE g);have s:IsUnit c.det:=by rw[tY];exact D.isUnit
 let e:(F4->R) ≃ₗ[R] (F4->R):=
  {toLinearMap:=eE g
   invFun:=Matrix.mulVec c⁻¹
   left_inv:=fun v=>by change c⁻¹.mulVec ((eE g) v)=v;rw[<-AL (eE g),DN,L3 _ s,FH]
   right_inv:=fun v=>by
    change (eE g) (c⁻¹.mulVec v)=v
    rw[<-AL (eE g),DN,Matrix.mul_nonsing_inv _ s,FH]}
 let d:AddSubgroup (F4->R):=
  {carrier:={v | ∀ i:F4,∃ n:ℤ,v i=(n:R)}
   zero_mem':=fun _=>⟨0,by simp⟩
   add_mem':=fun p E i=>by obtain ⟨m,b⟩:=p i;obtain ⟨n,r⟩:=E i;exact ⟨m+n,by simp[b,r]⟩
   neg_mem':=fun p i=>by obtain ⟨m,b⟩:=p i;exact ⟨-m,by simp[b]⟩}
 have:T3 d:=by let f:d->(F4->ℤ):=fun v i=>tP (v.2 i);refine Function.Injective.countable (f:=f) fun u v G=>uQ (xT fun i=>?_);have H:=rK (u.2 i);have J:=rK (v.2 i);have K:f u i=f v i:=rP G i;have L:(f u i:R)=(f v i:R):=sE _ K;exact (H.trans L).trans J.symm
 let F:Set (F4->R):=univ.pi fun _:F4=>Ico (0:R) 1
 have N:IsAddFundamentalDomain d F qP:=IsAddFundamentalDomain.mk' (JK fun _=>wF).nullMeasurableSet fun x=>by
   let k:F4->R:=fun i=> -(⌊x i⌋:R);have O:k∈d:=fun i=>⟨-⌊x i⌋,by simp[k]⟩;refine ⟨⟨k,O⟩,fun i _=>?_,?_⟩
   · change (-(⌊x i⌋:R))+x i∈Ico (0:R) 1;exact ⟨by linarith[IT (x i)],by linarith[DO (x i)]⟩
   · rintro ⟨P,Q⟩ hmem;refine uQ (xT fun i=>?_);obtain ⟨m,b⟩:=Q i;have hi:P i+x i∈Ico (0:R) 1:=hmem i trivial;rw[b] at hi
     have a5:⌊x i⌋= -m:=Int.floor_eq_iff.mpr
      ⟨by push_cast;linarith[hi.1],by push_cast;linarith[hi.2]⟩
     have a6:(m:R)= -(⌊x i⌋:R):=by
      have:m= -⌊x i⌋:=by omega
      simp[this]
     dsimp[k];linarith
 have T:qP F=1:=by rw[Real.volume_pi_Ico];simp
 let B:Set (F4->R):=univ.pi fun _:F4=>Ioo (-4:R) 4;have U:qP B=qX 4096:=by rw[Real.volume_pi_Ioo];norm_num
 let S:Set (F4->R):=e.symm '' B
 have V:∀ x∈S, -x∈S:=by
  rintro _ ⟨y,a,rfl⟩
  exact ⟨-y,fun i _=>by have:=a i trivial;simp only[mem_Ioo,FI] at this⊢;constructor<;>linarith,
   map_neg e.symm y⟩
 have W:Convex R S:=(convex_pi fun _ _=>convex_Ioo (-4) 4).linear_image e.symm.toLinearMap
 have X:|(I5 e.symm.toLinearMap)|=1/60:=by
  have t:I5 (e.toLinearMap.comp e.symm.toLinearMap)=1:=by
   have:e.toLinearMap.comp e.symm.toLinearMap=AA:=by ext x;simp
   rw[this,Q2]
  rw[S5] at t;have Y:=sE abs t;rw[rF,abs_one,show e.toLinearMap=eE g from rfl,l] at Y;linarith
 have Z:qP S=qX (4096/60):=by
  change qP (e.symm.toLinearMap '' B)=_
  rw[GF qP e.symm.toLinearMap B,X,U,
   <-wT (by norm_num)]
  congr 1;norm_num
 have a0:qP F*2^Module.finrank R (F4->R)<qP S:=by rw[T,yM,Module.finrank_fin_fun,Z];rw[show (2:CZ)^4=qX 16 by norm_num];exact Y7 (by norm_num)|>.mpr (by norm_num)
 obtain ⟨w,a1,a2⟩:=exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure N V W a0;let v:F4->R:=w.1
 choose n r using w.2
 let q:cG:=(n 0,n 1,n 2,n 3)
 have z:eP q=v:=by ext i;fin_cases i<;>simp[eP,q,v,<-r]
 have a3:q≠(0,0,0,0):=fun o=>a1 (uQ (by change v=0;rw[<-z,o];ext i;fin_cases i<;>simp[eP]));obtain ⟨y,a,a4⟩:=a2;have h:hZ (bC q*g)=y:=by rw[bC,z];change e v=y;rw[show v=e.symm y from a4.symm,e.apply_symm_apply]
 refine ⟨q,a3,fun i j=>?_⟩
 fin_cases i<;>fin_cases j
 · have:=a 0 trivial;rw[<-h] at this;exact I9.mpr this
 · have:=a 1 trivial;rw[<-h] at this;exact I9.mpr this
 · have:=a 2 trivial;rw[<-h] at this;exact I9.mpr this
 · have:=a 3 trivial;rw[<-h] at this;exact I9.mpr this
lemma nK:∃ C:R,0<C/\∀ g:N7 (F2) (F2) R,g.det=1->∃ n:aU,∀ i j:F2,|(bC n.1*g) i j|<=C:=by
 let Idx:Type:=Σ N:{k:ℤ//k∈Icc (-32:ℤ) 32/\k≠0},Fin (7*N.1.natAbs)×Fin (7*N.1.natAbs)×Fin (7*N.1.natAbs)×Fin (7*N.1.natAbs);have:LR {k:ℤ//k∈Icc (-32:ℤ) 32/\k≠0}:=((finite_Icc (-32:ℤ) 32).subset fun _ h=>h.1).to_subtype;have:LR Idx:=Finite.instSigma
 let c:∀ q:cG,bZ q∈Icc (-32:ℤ) 32->bZ q≠0->Idx:=fun q v o=>
  let M:ℕ:=7*(bZ q).natAbs;have L:0<M:=JP (by omega) (HQ.mpr o)
  let p:ℤ->Fin M:=fun x=>⟨(x %(M:ℤ)).toNat,by
    have e:(0:ℤ)<(M:ℤ):=Int.natCast_pos.mpr L;have s:=R9 x e.ne';have G:=AK x e
    exact (Int.toNat_lt s).mpr G⟩
  ⟨⟨bZ q,v,o⟩,p q.1,p q.2.1,p q.2.2.1,p q.2.2.2⟩
 let HasRep:Idx->Prop:=fun a=>∃ q:cG,∃(v:bZ q∈Icc (-32:ℤ) 32) (o:bZ q≠0),c q v o=a
 let f:Idx->R:=fun a=>if h:HasRep a then
   let r:=tP h;let A:=(bC r)⁻¹
   8*(|A 0 0|+|A 0 1|+|A 1 0|+|A 1 1|)+1
  else 1
 obtain ⟨C,H⟩:∃ C:R,0<C/\∀ a:Idx,f a<=C:=by have O:(range f).Finite:=Set.finite_range f;rcases O.exists_le with ⟨P,Q⟩;exact ⟨max P 1,qL one_pos (sX _ _),fun a=>qE (Q (f a) ⟨a,rfl⟩) (sQ _ _)⟩
 refine ⟨C,H.1,fun g J=>?_⟩;obtain ⟨q,S,d⟩:=nJ g J;set B:=bC q*g;have l:bZ q≠0:=fun w=>S ((nC q).mp w)
 have D:|(bZ q:R)|<32:=by
  have T:(bZ q:R)=B.det:=by rw[<-kI,T5,J,uW]
  rw[T,uB];have s:|B 0 0*B 1 1|<16:=by rw[rF];nlinarith[d 0 0,d 1 1,qO (B 0 0),qO (B 1 1)]
  have G:|B 0 1*B 1 0|<16:=by rw[rF];nlinarith[d 0 1,d 1 0,qO (B 0 1),qO (B 1 0)]
  linarith[S3 (B 0 0*B 1 1) (B 0 1*B 1 0)]
 have K:bZ q∈Icc (-32:ℤ) 32:=by rw[I9] at D;exact ⟨by exact_mod_cast D.1.le,by exact_mod_cast D.2.le⟩
 let a:=c q K l;have E:HasRep a:=⟨q,K,l,rfl⟩;let r:=tP E;obtain ⟨a9,b0,m⟩:=rK E;have F:bZ r=bZ q:=sE (fun x:Idx=>x.1.1) m;set N:=bZ q
 have t:∀ x y:ℤ,(x %((7*N.natAbs:ℕ):ℤ)).toNat=(y %((7*N.natAbs:ℕ):ℤ)).toNat->7*N ∣ x-y:=fun x y U=>by
  let b:ℤ:=((7*N.natAbs:ℕ):ℤ);have e:0<b:=by dsimp only[b];exact_mod_cast JP (by omega) (HQ.mpr l)
  have V:x % b=y % b:=by have W:=EB (R9 x e.ne');have X:=EB (R9 y e.ne');have Y:((x % b).toNat:ℤ)=((y % b).toNat:ℤ):=sE Int.ofNat U;dsimp only[b] at W X Y⊢;linarith
  have Z:b ∣ x-y:=Int.ModEq.dvd V.symm
  have a0:7*N ∣ b:=by
   have b1:((7*N.natAbs:ℕ):ℤ)=7*(N.natAbs:ℤ):=by push_cast;ring
   rcases Int.natAbs_eq N with h | h
   · exact ⟨1,by change ((7*N.natAbs:ℕ):ℤ)=7*N*1;linarith⟩
   · exact ⟨-1,by change ((7*N.natAbs:ℕ):ℤ)=7*N*(-1);linarith⟩
  exact dvd_trans a0 Z
 have u:((7*(bZ r).natAbs:ℕ):ℤ)=((7*N.natAbs:ℕ):ℤ):=by change ((7*(bZ r).natAbs:ℕ):ℤ)=((7*(bZ q).natAbs:ℕ):ℤ);rw[F]
 have a1:(q.1 %((7*N.natAbs:ℕ):ℤ)).toNat=(r.1 %((7*N.natAbs:ℕ):ℤ)).toNat:=by have h:=sE (fun z:Idx=>z.2.1.1) m.symm;dsimp only[c,a] at h;rwa[u] at h
 have a2:(q.2.1 %((7*N.natAbs:ℕ):ℤ)).toNat=(r.2.1 %((7*N.natAbs:ℕ):ℤ)).toNat:=by have h:=sE (fun z:Idx=>z.2.2.1.1) m.symm;dsimp only[c,a] at h;rwa[u] at h
 have a3:(q.2.2.1 %((7*N.natAbs:ℕ):ℤ)).toNat=(r.2.2.1 %((7*N.natAbs:ℕ):ℤ)).toNat:=by have h:=sE (fun z:Idx=>z.2.2.2.1.1) m.symm;dsimp only[c,a] at h;rwa[u] at h
 have a4:(q.2.2.2 %((7*N.natAbs:ℕ):ℤ)).toNat=(r.2.2.2 %((7*N.natAbs:ℕ):ℤ)).toNat:=by have h:=sE (fun z:Idx=>z.2.2.2.2.1) m.symm;dsimp only[c,a] at h;rwa[u] at h
 obtain ⟨n,a5⟩:=nH l rfl F (t q.1 r.1 a1) (t q.2.1 r.2.1 a2) (t q.2.2.1 r.2.2.1 a3) (t q.2.2.2 r.2.2.2 a4);refine ⟨n,fun i j=>?_⟩;have a6:IsUnit (bC r).det:=by rw[kI,F];exact Ne.isUnit (by exact_mod_cast l)
 have a7:bC n.1*g=(bC r)⁻¹*B:=by dsimp only[B];rw[<-a5,kJ,GI,<-GI (bC r)⁻¹,L3 _ a6,Matrix.one_mul]
 set A:=(bC r)⁻¹;have b2:8*(|A 0 0|+|A 0 1|+|A 1 0|+|A 1 1|)+1<=C:=by have:=H.2 a;simpa only[f,AF E] using this
 rw[a7,A6,sT];have w:|A i 0*B 0 j|<=4* |A i 0|:=by rw[rF];nlinarith[(d 0 j).le,qO (A i 0),qO (B 0 j)]
 have s:|A i 1*B 1 j|<=4* |A i 1|:=by rw[rF];nlinarith[(d 1 j).le,qO (A i 1),qO (B 1 j)]
 have a8:|A i 0*B 0 j+A i 1*B 1 j|<=|A i 0*B 0 j|+|A i 1*B 1 j|:=tN _ _
 fin_cases i<;>(simp only[wM,yR,tX] at w s a8⊢;linarith[qO (A 0 0),qO (A 0 1),qO (A 1 0),qO (A 1 1)])
abbrev H2:={z:C//0<z.im}
def aD:H2:=⟨qW,by simp⟩
lemma dV (A:N7 (F2) (F2) R) (a:A.det=1) (z:H2):(A 1 0:C)*z.1+(A 1 1:C)≠0:=fun b=>by
 have d:A 1 0*z.1.im=0:=by simpa using sE AM b
 have c:A 1 0=0:=(mul_eq_zero.mp d).resolve_right z.2.ne';have e:A 1 1=0:=by simpa[c] using sE HR b
 rw[uB,c,e] at a;norm_num at a
lemma fU (A:N7 (F2) (F2) R) (a:A.det=1) (z:H2):(((A 0 0:C)*z.1+(A 0 1:C))/((A 1 0:C)*z.1+(A 1 1:C))).im=z.1.im/uY ((A 1 0:C)*z.1+(A 1 1:C)):=by
 have b:A 0 0*A 1 1-A 0 1*A 1 0=1:=by simpa[uB] using a
 rw[LF];have c:((A 0 0:C)*z.1+(A 0 1:C)).im*((A 1 0:C)*z.1+(A 1 1:C)).re-((A 0 0:C)*z.1+(A 0 1:C)).re*((A 1 0:C)*z.1+(A 1 1:C)).im=z.1.im:=by simp only[B6,wQ,yD,uZ,tT,tU,J8,wK,tZ];linear_combination z.1.im*b
 rw[<-sub_div,c]
def cQ (A:N7 (F2) (F2) R) (a:A.det=1) (z:H2):H2:=⟨((A 0 0:C)*z.1+(A 0 1:C))/((A 1 0:C)*z.1+(A 1 1:C)),by
  rw[fU A a z]
  exact E7 z.2 (zG.mpr (dV A a z))⟩
lemma lM (z:H2):cQ 1 AN z=z:=by apply uQ;simp[cQ]
lemma kK (A B:N7 (F2) (F2) R) (b:A.det=1) (a:B.det=1) (z:H2):
 cQ (A*B) (by rw[T5,b,a,uW]) z=cQ A b (cQ B a z):=by
 have e:=dV B a z;have c:=dV A b (cQ B a z);have d:=dV (A*B) (by rw[T5,b,a,uW]) z;apply uQ;simp only[cQ,A6,sT,EO,EP] at c d⊢;field_simp[e,c,d];ring
lemma nL (A:N7 (F2) (F2) R) (a:A.det=1) (z w:H2):(cQ A a z).1-(cQ A a w).1=(z.1-w.1)/(((A 1 0:C)*z.1+(A 1 1:C))*((A 1 0:C)*w.1+(A 1 1:C))):=by
 have b:=dV A a z;have c:=dV A a w;have d:(A 0 0:C)*(A 1 1:C)-(A 0 1:C)*(A 1 0:C)=1:=by exact_mod_cast (show A 0 0*A 1 1-A 0 1*A 1 0=1 by simpa[uB] using a)
 dsimp only[cQ];rw[div_sub_div _ _ b c];congr 1;linear_combination (z.1-w.1)*d
def aL (z w:H2):R:=uY (z.1-w.1)/(2*z.1.im*w.1.im)
lemma dW (z w:H2):0<=aL z w:=
 S7 (JL _) (by have _:=z.2;have _:=w.2;positivity)
lemma iQ (z w:H2):aL z w=aL w z:=by simp only[aL,<-EQ (z.1-w.1),neg_sub];ring
lemma gE (z w:H2):aL z w=0↔z=w:=by
 rw[aL,div_eq_zero_iff]
 refine ⟨fun h=>uQ (T4.mp (IU.mp
  (h.resolve_right (by have _:=z.2;have _:=w.2;positivity)))),fun h=>by subst h;left;simp⟩
lemma jG (A:N7 (F2) (F2) R) (a:A.det=1) (z w:H2):aL (cQ A a z) (cQ A a w)=aL z w:=by have b:0<uY ((A 1 0:C)*z.1+(A 1 1:C)):=zG.mpr (dV A a z);have c:0<uY ((A 1 0:C)*w.1+(A 1 1:C)):=zG.mpr (dV A a w);have d:=fU A a z;have e:=fU A a w;dsimp only[aL];rw[nL,KE,ER];change uY (z.1-w.1)/_/(2*(((A 0 0:C)*z.1+(A 0 1:C))/((A 1 0:C)*z.1+(A 1 1:C))).im*(((A 0 0:C)*w.1+(A 0 1:C))/((A 1 0:C)*w.1+(A 1 1:C))).im)=_;rw[d,e];have f:=b.ne';have g:=c.ne';have h:=z.2.ne';have i:=w.2.ne';field_simp[f,g,h,i];rw[uL,mul_div_cancel_right₀ _ (mul_ne_zero (by rwa[tO]) (by rwa[tO]))]
def eW (z:H2):N7 (F2) (F2) R:=
 let s:=rT z.1.im
 !![s,z.1.re/s;0,1/s]
lemma gF (z:H2):(eW z).det=1:=by have a:rT z.1.im≠0:=A7.mpr z.2;simp[eW,uB,a]
lemma lN (z:H2):cQ (eW z) (gF z) aD=z:=by
 have a:(rT z.1.im:C)≠0:=zP.mpr (A7.mpr z.2);have b:(rT z.1.im:C)*(rT z.1.im:C)=(z.1.im:C):=by exact_mod_cast ES z.2.le
 apply uQ;simp only[cQ,eW,aD,Matrix.of_apply,Matrix.cons_val',rM,rW,BY,EC,J8,xE,KF,KG];have c:(rT z.1.im:C)^2=(z.1.im:C):=by rw[sq,b]
 field_simp[a];rw[c];linear_combination yV z.1
lemma iA (z:H2):aL z aD=(z.1.re^2+(z.1.im-1)^2)/(2*z.1.im):=by simp only[aL,aD,tR,zC,zD,vP,vC,uW];ring
lemma lO (R:ℝ):∃ y₁ y₂ M:ℝ,0<y₁/\y₁<=y₂/\0<M/\∀ z:H2,aL z aD<=R->z.1.re∈Icc (-M) M/\z.1.im∈Icc y₁ y₂:=by
 let B:ℝ:=max R 0+1;have b:1<=B:=by dsimp[B];linarith[sX R 0]
 refine ⟨1/(2*B+2),2*B+2,2*B+2,by positivity,?_,by positivity,fun z c=>?_⟩
 · have:1/(2*B+2)<=1:=(P8 (by positivity)).mpr (by linarith);linarith
 · have d:aL z aD<=B:=qE c (by dsimp[B];linarith[sQ R 0]);rw[iA,wN (by have _:=z.2;positivity)] at d;have a:z.1.im<=2*B+2:=by nlinarith[rD z.1.re,z.2]
   have e:1/(2*B+2)<=z.1.im:=by rw[wN (by positivity)];nlinarith[rD z.1.re,rD z.1.im,z.2]
   have f:z.1.re^2<=(2*B+2)^2:=by nlinarith[rD (z.1.im-1),a,z.2,b]
   refine ⟨⟨by nlinarith,by nlinarith⟩,e,a⟩
lemma dJ (γ:aU):(bC γ.1).det=1:=by rw[kI,γ.2.1];simp
def aC (γ:aU) (z:H2):H2:=cQ (bC γ.1) (dJ γ) z
lemma dH (z:H2):aC 1 z=z:=by change cQ (bC eJ) _ z=z;simp[lL,lM]
lemma dK (γ₁ γ₂:aU) (z:H2):aC (γ₁*γ₂) z=aC γ₁ (aC γ₂ z):=by
 change cQ (bC (cE γ₁.1 γ₂.1)) _ z=_;have a:=dJ γ₁;have b:=dJ γ₂;have c:bC (cE γ₁.1 γ₂.1)=bC γ₁.1*bC γ₂.1:=kJ γ₁.1 γ₂.1
 conv_lhs=>simp only[c]
 exact kK (bC γ₁.1) (bC γ₂.1) a b z
lemma dP (γ:aU) (z:H2):aC γ⁻¹ (aC γ z)=z:=by rw[<-dK,inv_mul_cancel,dH]
lemma iB (γ:aU) (z:H2):aC γ (aC γ⁻¹ z)=z:=by rw[<-dK,mul_inv_cancel,dH]
lemma eX (γ:aU) (z w:H2):aL (aC γ z) (aC γ w)=aL z w:=jG (bC γ.1) (dJ γ) z w
lemma fM (γ:aU):qJ (aC γ):=by refine E5 ?_ _;exact ((qB.mul sL).add qB).div ((qB.mul sL).add qB) (fun z=>dV (bC γ.1) (dJ γ) z)
lemma kL (γ:aU) (z:H2) (h:aC γ z=z):γ=1:=by
 set A:=bC γ.1;have u:=dV A (dJ γ) z;have v:A 0 0*A 1 1-A 0 1*A 1 0=1:=by simpa[uB] using dJ γ
 rcases hγ:γ.1 with ⟨a,b,c,d⟩;have w:A 0 0+A 1 1=2*(a:R):=by simp[A,hγ,bC,dN,eP];ring
 have l:(A 0 0:C)*z.1+(A 0 1:C)=z.1*((A 1 0:C)*z.1+(A 1 1:C)):=(div_eq_iff u).mp (sE JQ h);have m:2*A 1 0*z.1.re+(A 1 1-A 0 0)=0:=by have hi:=sE AM l;simp at hi;exact C8 z.2.ne' (by linear_combination -hi)
 have n:A 1 0*(z.1.re^2-z.1.im^2)+(A 1 1-A 0 0)*z.1.re-A 0 1=0:=by have o:=sE HR l;simp at o;linear_combination -o
 obtain ⟨k,D⟩:(7:ℤ) ∣ a-1:=by have:=γ.2.2.1;rwa[hγ] at this
 by_cases f:A 1 0=0
 · have p:A 1 1-A 0 0=0:=by rw[f] at m;linarith
   have x:A 0 1=0:=by rw[f,p] at n;linarith
   have q:b=0:=by
    have:-2*(b:R)*rT 3=0:=by
     have E:(a:R)-(b:R)*rT 3-((a:R)+(b:R)*rT 3)=0:=by simpa[A,hγ,bC,dN,eP] using p
     linarith
    have i:rT 3≠0:=A7.mpr (by norm_num)
    exact_mod_cast (show (b:R)=0 by
     rcases mul_eq_zero.mp this with e | r
     · linarith
     · exact absurd r i)
   have g:c=0/\d=0:=by
    have s:rT 5≠0:=A7.mpr (by norm_num);have i:rT 3≠0:=A7.mpr (by norm_num)
    have e:(c:R)+(d:R)*rT 3=0:=
     (mul_eq_zero.mp (by simpa[A,hγ,bC,dN,eP] using x)).resolve_right s
    have r:(c:R)-(d:R)*rT 3=0:=
     (mul_eq_zero.mp (by simpa[A,hγ,bC,dN,eP] using f)).resolve_right s
    refine ⟨by exact_mod_cast (show (c:R)=0 by linarith),
               by exact_mod_cast (show (d:R)=0 from C8 i (by linarith))⟩
   have t:a^2=1:=by have j:=γ.2.1;rw[hγ] at j;dsimp[bZ] at j;rw[q,g.1,g.2] at j;linarith
   have y:a=1:=by
    rcases sq_eq_one_iff.mp t with e | e;· exact e
    · exfalso
      omega
   exact uQ (by rw[hγ,y,q,g.1,g.2];rfl)
 · exfalso
   have F:4*(a:R)^2-4= -4*A 1 0^2*z.1.im^2:=by
    have e:4*A 1 0*(A 1 0*(z.1.re^2-z.1.im^2)+(A 1 1-A 0 0)*z.1.re-A 0 1)=0:=by rw[n,vS]
    linear_combination -e+(2*A 1 0*z.1.re+(A 1 1-A 0 0))*m-(A 0 0+A 1 1+2*(a:R))*w+4*v
   have B:(a:R)^2<1:=by have G:0<A 1 0^2*z.1.im^2:=J2 (U4 f) (sV z.2);linarith
   have t:a^2<1:=by exact_mod_cast B
   have H:a=0:=by nlinarith
   omega
lemma iR (R:ℝ):{e:aU | aL (aC e aD) aD<=R}.Finite:=by
 let B:ℝ:=max R 0+1;have v:0<B:=by dsimp[B];linarith[sX R 0]
 have l:∀ e:aU,aL (aC e aD) aD<=R->(bC e.1 0 0)^2+(bC e.1 0 1)^2+(bC e.1 1 0)^2+(bC e.1 1 1)^2<=2*B+2:=fun e g=>by
  set A:=bC e.1;have m:0<A 1 0^2+A 1 1^2:=by have:=zG.mpr (dV A (dJ e) aD);simp only[aD,tR,B6,wQ,yD,uZ,tT,tU,vP,vC] at this;nlinarith
  have w:aL (aC e aD) aD=(A 0 0^2+A 0 1^2+A 1 0^2+A 1 1^2-2)/2:=by
   have n:A 0 0*A 1 1-A 0 1*A 1 0=1:=by simpa[uB] using dJ e
   have i:=fU A (dJ e) aD;have j:uY ((A 1 0:C)*qW+(A 1 1:C))=A 1 0^2+A 1 1^2:=by simp[tR];ring
   have o:(((A 0 0:C)*qW+(A 0 1:C))/((A 1 0:C)*qW+(A 1 1:C))).re=(A 0 0*A 1 0+A 0 1*A 1 1)/(A 1 0^2+A 1 1^2):=by rw[HS,j];simp;ring
   rw[iA];change ((((A 0 0:C)*qW+(A 0 1:C))/((A 1 0:C)*qW+(A 1 1:C))).re^2+((((A 0 0:C)*qW+(A 0 1:C))/((A 1 0:C)*qW+(A 1 1:C))).im-1)^2)/(2*(((A 0 0:C)*qW+(A 0 1:C))/((A 1 0:C)*qW+(A 1 1:C))).im)=_;simp only[aD,vC] at i;rw[i,j,o];field_simp[m.ne'];linear_combination -(A 0 0*A 1 1-A 0 1*A 1 0+1)*n
  have y:aL (aC e aD) aD<=B:=qE g (by dsimp[B];linarith[sQ R 0]);linarith
 let M:ℤ:=⌈rT (2*B+2)⌉+1;let k:Set cG:=Icc (-M) M×ˢ(Icc (-M) M×ˢ(Icc (-M) M×ˢIcc (-M) M));have p:k.Finite:=(finite_Icc _ _).prod ((finite_Icc _ _).prod ((finite_Icc _ _).prod (finite_Icc _ _)));refine (p.preimage (JM.injOn)).subset fun e g=>?_;have q:=l e g;rcases hq:e.1 with ⟨a,b,c,d⟩;have r:(bC e.1 0 0)^2+(bC e.1 0 1)^2+(bC e.1 1 0)^2+(bC e.1 1 1)^2=2*(a:ℝ)^2+6*(b:ℝ)^2+10*(c:ℝ)^2+30*(d:ℝ)^2:=by have s:rT 3^2=3:=wP (by norm_num);have t:rT 5^2=5:=wP (by norm_num);rw[hq];simp[bC,dN,eP];linear_combination (2*(b:ℝ)^2+10*(d:ℝ)^2)*s+(2*(c:ℝ)^2+2*(d:ℝ)^2*rT 3^2)*t
 rw[r] at q
 have f:∀ x:ℤ,(x:ℝ)^2<=2*B+2->x∈Icc (-M) M:=fun x u=>by
  have h:|(x:ℝ)|<=(M:ℝ):=by
   have z:|(x:ℝ)|<=rT (2*B+2):=by rw[<-Real.sqrt_sq_eq_abs];exact BF u
   dsimp[M];push_cast;linarith[Int.le_ceil (rT (2*B+2))]
  rw[uG] at h;exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
 change e.1∈k;rw[hq]
 exact ⟨f a (by nlinarith[rD (b:ℝ),rD (c:ℝ),rD (d:ℝ)]),
  f b (by nlinarith[rD (a:ℝ),rD (c:ℝ),rD (d:ℝ)]),
  f c (by nlinarith[rD (a:ℝ),rD (b:ℝ),rD (d:ℝ)]),
  f d (by nlinarith[rD (a:ℝ),rD (b:ℝ),rD (d:ℝ)])⟩
lemma gG (z u w:H2):1+aL z w<=4*(1+aL z u)*(1+aL u w):=by
 suffices ∀ a:H2,∀ b:H2,1+aL a b<=4*(1+aL a aD)*(1+aL aD b) by
  let g:=(eW u)⁻¹;have d:IsUnit (eW u).det:=by rw[gF];simp
  have c:g.det=1:=by have:=sE Matrix.det (L3 (eW u) d);rw[T5,gF,uW,AN] at this;exact this
  have f:cQ g c u=aD:=by
   have e:g*eW u=1:=L3 _ d;have:=(kK g (eW u) c (gF u) aD).symm;rw[lN] at this;rw[this];have i:cQ (g*eW u) (by rw[e];exact AN) aD=aD:=by simp only[e];exact lM aD
   exact i
  have h:=this (cQ g c z) (cQ g c w);rwa[jG,<-f,jG,jG] at h
 intro a b;have j:1+aL a aD=(a.1.re^2+a.1.im^2+1)/(2*a.1.im):=by rw[iA];field_simp[a.2.ne'];ring
 have k:1+aL aD b=(b.1.re^2+b.1.im^2+1)/(2*b.1.im):=by rw[iQ,iA];field_simp[b.2.ne'];ring
 have l:1+aL a b=((a.1.re-b.1.re)^2+a.1.im^2+b.1.im^2)/(2*a.1.im*b.1.im):=by simp only[aL,tR,zC,zD];field_simp[a.2.ne',b.2.ne'];ring
 rw[l,j,k,show 4*((a.1.re^2+a.1.im^2+1)/(2*a.1.im))*((b.1.re^2+b.1.im^2+1)/(2*b.1.im))=2*(a.1.re^2+a.1.im^2+1)*(b.1.re^2+b.1.im^2+1)/
    (2*a.1.im*b.1.im) by field_simp[a.2.ne',b.2.ne'];ring]
 refine rR ?_ (by have _:=a.2;have _:=b.2;positivity);nlinarith[rD (a.1.re+b.1.re),rD (a.1.re*b.1.re),rD (a.1.im*b.1.im),rD a.1.re,rD b.1.re,rD a.1.im,rD b.1.im]
lemma nM (a:H2):∃ r:R,0<r/\∀ b:aU,b≠1->Disjoint {z:H2 | aL z a<r} {z:H2 | aL z (aC b a)<r}:=by
 let S:Set aU:={b:aU | b≠1/\aL (aC b a) a<=20}
 have h:S.Finite:=by
  let k:R:=4*(1+20)*(1+aL a aD);let i:R:=4*(1+aL aD a)*k;refine (iR i).subset fun b ⟨_,hγ⟩=>?_;have d:1+aL (aC b a) aD<=k:=by have l:=gG (aC b a) a aD;have q:=qN (show 4*(1+aL (aC b a) a)<=4*(1+20) by linarith) (by linarith[dW a aD]:0<=1+aL a aD);dsimp[k];linarith
  have A:1+aL (aC b aD) aD<=i:=by have l:=gG (aC b aD) (aC b a) aD;rw[eX] at l;have q:=qG d (by linarith[dW aD a]:0<=4*(1+aL aD a));rw[uL] at l;dsimp[i];linarith
  change aL (aC b aD) aD<=i;linarith
 have B:∀ b∈S,0<aL (aC b a) a:=fun b ⟨e,_⟩=>wR (dW _ _) fun D=>e (kL b a ((gE _ _).mp D.symm))
 obtain ⟨m,n,E⟩:∃ m:R,0<m/\∀ b:aU,b≠1->m<=aL (aC b a) a:=by
  by_cases e:S.Nonempty
  · obtain ⟨j,F,G⟩:=h.toFinset.exists_min_image (fun b=>aL (aC b a) a) (h.toFinset_nonempty.mpr e);have H:j∈S:=h.mem_toFinset.mp F;refine ⟨min (aL (aC j a) a) 20,D8 (B j H) (by norm_num),fun b d=>?_⟩
    by_cases o:aL (aC b a) a<=20
    · have J:b∈S:=⟨d,o⟩;have:aL (aC j a) a<=aL (aC b a) a:=G b (h.mem_toFinset.mpr J);exact qE (sD _ _) this
    · push Not at o;exact qE (sB _ _) o.le
  · refine ⟨20,by norm_num,fun b d=>?_⟩;by_contra s;push Not at s;exact e ⟨b,d,s.le⟩
 let c:R:=min (a.1.im/4) (rT (m*a.1.im^2/32))
 have f:0<c:=D8 (by linarith[a.2])
  (BN.mpr (by have _:=n;have _:=a.2;positivity))
 let r:R:=min (1/4) (c^2/(8*a.1.im^2))
 refine ⟨r,D8 (by norm_num) (by have _:=f;have _:=a.2;positivity),fun b e=>
  vW.mpr fun z K t=>?_⟩
 have d:aL z a<r:=K;have A:aL (aC b⁻¹ z) a<r:=by rw[<-eX b,iB];exact t
 have L:∀ u:H2,aL u a<r->‖u.1-a.1‖<c:=fun u v=>by
  have g:aL u a<1/4:=qL v (sD _ _);have N:u.1.im<4*a.1.im:=by simp only[aL,tR,zC,zD] at g;rw[uK (by have _:=u.2;have _:=a.2;positivity)] at g;nlinarith[rD (u.1.re-a.1.re),rD (u.1.im-2*a.1.im),u.2,a.2]
  have p:aL u a<c^2/(8*a.1.im^2):=qL v (sB _ _);rw[aL,uJ,uK (by have _:=u.2;have _:=a.2;positivity)] at p
  have V:‖u.1-a.1‖^2<c^2:=by
   have:c^2/(8*a.1.im^2)*(2*u.1.im*a.1.im)<c^2:=by
    rw[uM,uK (by have _:=a.2;positivity)];have:2*u.1.im*a.1.im<8*a.1.im^2:=by nlinarith[a.2,N]
    exact vQ this (sV f)
   linarith
  nlinarith[tD (u.1-a.1),f]
 have w:‖z.1-a.1‖<c:=L z d;have x:aL (aC b a) z<r:=by rw[iQ];exact t
 have y:(3/4)*a.1.im<z.1.im/\z.1.im<(5/4)*a.1.im:=by
  have:|z.1.im-a.1.im|<a.1.im/4:=
   qV (by simpa using xK (z.1-a.1))
    (qL w (sD _ _))
  rw[I9] at this;constructor<;>linarith
 have O:(aC b a).1.im<5*a.1.im:=by have g:aL (aC b a) z<1/4:=qL x (sD _ _);simp only[aL,tR,zC,zD] at g;rw[uK (by have _:=(aC b a).2;have _:=z.2;positivity)] at g;nlinarith[rD ((aC b a).1.re-z.1.re),(aC b a).2,y.2]
 have p:aL (aC b a) z<c^2/(8*a.1.im^2):=qL x (sB _ _)
 rw[aL,uJ,
  uK (by have _:=(aC b a).2;have _:=z.2;positivity)] at p
 have W:‖(aC b a).1-z.1‖^2<2*c^2:=by
  have:2*(aC b a).1.im*z.1.im<16*a.1.im^2:=by nlinarith[(aC b a).2,z.2,a.2,O,y.2]
  have q:=vQ this
   (E7 (sV f) (by have _:=a.2;positivity:0<8*a.1.im^2))
  have X:c^2/(8*a.1.im^2)*(16*a.1.im^2)=2*c^2:=by field_simp[a.2.ne'];ring
  linarith
 have P:‖(aC b a).1-z.1‖<2*c:=by nlinarith[tD ((aC b a).1-z.1),f]
 have Q:‖(aC b a).1-a.1‖<3*c:=by
  calc
   ‖(aC b a).1-a.1‖=‖((aC b a).1-z.1)+(z.1-a.1)‖:=by congr 1;ring
   _<=‖(aC b a).1-z.1‖+‖z.1-a.1‖:=G8 _ _
   _<2*c+c:=add_lt_add P w
   _=3*c:=by ring
 have T:a.1.im/4<(aC b a).1.im:=by
  have:|(aC b a).1.im-a.1.im|<3*(a.1.im/4):=
   qV (by simpa using xK ((aC b a).1-a.1))
    (qL Q (qG (sD _ _) (by norm_num)))
  rw[I9] at this;linarith
 have U:aL (aC b a) a<m:=by
  rw[aL,uJ,
   uK (by have _:=(aC b a).2;have _:=a.2;positivity)]
  have Y:c^2<=m*a.1.im^2/32:=by
   calc
    c^2<=(rT (m*a.1.im^2/32))^2:=
     sq_le_sq' (by linarith[f,W7 (m*a.1.im^2/32)]) (sB _ _)
    _=m*a.1.im^2/32:=wP (by positivity)
  have:m*(a.1.im^2/2)<m*(2*(aC b a).1.im*a.1.im):=
   vQ (by nlinarith[a.2,T]) n
  nlinarith[tD ((aC b a).1-a.1),n,sV a.2]
 exact (not_le_of_gt U) (E b e)
lemma kM:∃ d:R,0<d/\∀ z:H2,∃ b:aU,aL (aC b z) aD<=d:=by
 obtain ⟨C,g,h⟩:=nK;refine ⟨4*C^2+1,by positivity,fun z=>?_⟩;obtain ⟨b,k⟩:=h (eW z) (gF z);refine ⟨b,?_⟩;set B:=bC b.1*eW z;have a:B.det=1:=by rw[T5,dJ,gF,uW]
 have l:aC b z=cQ B a aD:=by
  conv_lhs=>rw[<-lN z]
  exact (kK _ _ (dJ b) (gF z) aD).symm
 rw[l,iA];have m:0<B 1 0^2+B 1 1^2:=by have:=zG.mpr (dV B a aD);simp only[aD,tR,B6,wQ,yD,uZ,tT,tU,vP,vC] at this;nlinarith
 have n:B 0 0*B 1 1-B 0 1*B 1 0=1:=by simpa[uB] using a
 have e:uY ((B 1 0:ℂ)*qW+(B 1 1:ℂ))=B 1 0^2+B 1 1^2:=by simp[tR];ring
 have f:=fU B a aD;simp only[aD,vC] at f;have o:((cQ B a aD).1).re=(B 0 0*B 1 0+B 0 1*B 1 1)/(B 1 0^2+B 1 1^2):=by change (((B 0 0:ℂ)*qW+(B 0 1:ℂ))/((B 1 0:ℂ)*qW+(B 1 1:ℂ))).re=_;rw[HS,e];simp;ring
 have p:((cQ B a aD).1).im=1/(B 1 0^2+B 1 1^2):=by rw[<-e];exact f
 have q:((cQ B a aD).1.re^2+((cQ B a aD).1.im-1)^2)/(2*(cQ B a aD).1.im)=(B 0 0^2+B 0 1^2+B 1 0^2+B 1 1^2-2)/2:=by rw[o,p];field_simp[m.ne'];linear_combination -(B 0 0*B 1 1-B 0 1*B 1 0+1)*n
 rw[q];have c:∀ i j:F2,B i j^2<=C^2:=fun i j=>by have:=k i j;nlinarith[qO (B i j),U5 (B i j),g]
 linarith[c 0 0,c 0 1,c 1 0,c 1 1]
def kN:Setoid H2 where
 r z w:=∃ γ:aU,aC γ z=w
 iseqv:=
  {refl:=fun z=>⟨1,dH z⟩
   symm:=fun⟨γ,h⟩=>⟨γ⁻¹,by rw[<-h,dP]⟩
   trans:=fun⟨γ₁,h₁⟩ ⟨γ₂,h₂⟩=>⟨γ₂*γ₁,by rw[dK,h₁,h₂]⟩}
abbrev fF:=Quotient kN
def cA (z:H2):fF:=LU kN z
lemma jH (γ:aU) (z:H2):cA (aC γ z)=cA z:=LG ⟨γ⁻¹,dP γ z⟩
lemma iC:IsOpenMap cA:=fun U b=>by
 change J9 (cA ⁻¹' (cA '' U))
 have c:cA ⁻¹' (cA '' U)=⋃ a:aU,aC a ⁻¹' U:=by
  ext z;simp only[G9,CM,xN];constructor
  · rintro ⟨w,f,d⟩;obtain ⟨a,rfl⟩:=AO d;exact ⟨a⁻¹,by rwa[dP]⟩
  · rintro ⟨a,e⟩;exact ⟨aC a z,e,jH a z⟩
 rw[c];exact isOpen_iUnion fun a=>b.preimage (fM a)
lemma jI:qJ cA:=continuous_quot_mk
lemma iD:JZ cA:=IV
lemma gH:qJ (fun p:H2×H2=>aL p.1 p.2):=by
 refine LH ?_ ?_ (fun p=>by have _:=p.1.2;have _:=p.2.2;positivity)
 · exact II.comp ((sL.comp zT).sub (sL.comp xF))
 · exact (qB.mul (A4.comp (sL.comp zT))).mul (A4.comp (sL.comp xF))
lemma jJ (a:H2):∃ r:R,0<r/\r<a.1.im/2/\∀ b:aU,b≠1->Disjoint {z:H2 | ‖z.1-a.1‖<r} (aC b '' {z:H2 | ‖z.1-a.1‖<r}):=by
 obtain ⟨c,f,g⟩:=nM a;have h:qJ (fun z:H2=>aL z a):=gH.comp (qS.prodMk qB);have i:aL a a=0:=(gE a a).mpr rfl;obtain ⟨d,j,e⟩:=yW.mp (yB h qB) a (by change aL a a<c;rw[i];exact f)
 refine ⟨min d (a.1.im/3),D8 j (by linarith[a.2]),
  qV (sB _ _) (by linarith[a.2]),
  fun b k=>vW.mpr fun z l ⟨w,hw,hgw⟩=>by
   have m:aL z a<c:=e (show dist z a<d from
    qL (by simpa[DD,tA] using l) (sD _ _))
   have n:aL z (aC b a)<c:=by
    rw[<-hgw,eX]
    exact e (show dist w a<d from
     qL (by simpa[DD,tA] using hw) (sD _ _))
   exact vW.mp (g b k) m n⟩
def eY (a:H2):R:=tP (jJ a)
lemma iS (a:H2):0<eY a:=(rK (jJ a)).1
lemma lP (a:H2):eY a<a.1.im/2:=(rK (jJ a)).2.1
lemma lQ (a:H2) {γ:aU} (h:γ≠1):Disjoint {z:H2 | ‖z.1-a.1‖<eY a} (aC γ '' {z:H2 | ‖z.1-a.1‖<eY a}):=(rK (jJ a)).2.2 γ h
def eQ (a:H2):Set H2:={z:H2 | ‖z.1-a.1‖<eY a}
lemma iE (a:H2):J9 (eQ a):=yB (N0.comp (sL.sub qB)) qB
lemma kO (a:H2):a∈eQ a:=by simp[eQ,iS]
lemma kP (a:H2):EK cA (eQ a):=fun b c j d e=>by obtain ⟨f,rfl⟩:=AO e;by_contra g;have h:f≠1:=fun i=>g (by rw[i,dH]);exact vW.mp (lQ a h) d ⟨b,c,rfl⟩
instance:MulAction aU H2 where
 smul:=aC
 one_smul:=dH
 mul_smul:=dK
lemma nN:IsCoveringMap cA:=by
 have b:IsQuotientCoveringMap cA aU:=
  {toIsQuotientMap:=isQuotientMap_quotient_mk'
   continuous_const_smul:=fM
   apply_eq_iff_mem_orbit:=fun{c a}=>by
    exact (LV (r:=kN)).trans
     ⟨fun⟨g,hg⟩=>⟨g⁻¹,by change aC g⁻¹ a=c;rw[<-hg,dP]⟩,
      fun⟨g,hg⟩=>⟨g⁻¹,by rw[<-hg];exact dP g a⟩⟩
   disjoint:=fun e=>⟨eQ e,(iE e).mem_nhds (kO e),
    fun g ⟨x,hx1,hx2⟩=>by
     by_contra d
     exact vW.mp (lQ e d) hx2 hx1⟩}
 exact b.isCoveringMap
instance:T2Space fF:=by
 refine ⟨fun q₁ q₂ hne=>?_⟩;obtain ⟨z₁,rfl⟩:=iD q₁;obtain ⟨z₂,rfl⟩:=iD q₂;let S:Set aU:={γ:aU | aL (aC γ z₁) z₂<=20}
 have hSfin:S.Finite:=by
  let R₁:R:=4*(1+20)*(1+aL z₂ aD);let R₂:R:=4*(1+aL aD z₁)*R₁;refine (iR R₂).subset fun γ hγ=>?_;have hγ':aL (aC γ z₁) z₂<=20:=hγ
  have h1:1+aL (aC γ z₁) aD<=R₁:=by
   have ht:=gG (aC γ z₁) z₂ aD
   have hmul:=qN (show 4*(1+aL (aC γ z₁) z₂)<=4*(1+20) by linarith)
    (by linarith[dW z₂ aD]:0<=1+aL z₂ aD)
   dsimp[R₁];linarith
  have h2:1+aL (aC γ aD) aD<=R₂:=by have ht:=gG (aC γ aD) (aC γ z₁) aD;rw[eX] at ht;have hmul:=qG h1 (by linarith[dW aD z₁]:0<=4*(1+aL aD z₁));rw[uL] at ht;dsimp[R₂];linarith
  change aL (aC γ aD) aD<=R₂;linarith
 have hpos:∀ γ:aU,0<aL (aC γ z₁) z₂:=fun γ=>
  wR (dW _ _) fun h0=>
   hne (by rw[<-(gE _ _).mp h0.symm,jH])
 obtain ⟨m,hm_pos,hm_le⟩:∃ m:R,0<m/\∀ γ:aU,m<=aL (aC γ z₁) z₂:=by
  by_cases hSne:S.Nonempty
  · obtain ⟨γ₀,_,hmin⟩:=hSfin.toFinset.exists_min_image
     (fun γ=>aL (aC γ z₁) z₂) (hSfin.toFinset_nonempty.mpr hSne)
    refine ⟨min (aL (aC γ₀ z₁) z₂) 20,D8 (hpos γ₀) (by norm_num),fun γ=>?_⟩
    by_cases hle:aL (aC γ z₁) z₂<=20
    · exact qE (sD _ _) (hmin γ (hSfin.mem_toFinset.mpr hle))
    · push Not at hle;exact qE (sB _ _) hle.le
  · refine ⟨20,by norm_num,fun γ=>?_⟩;by_contra hlt;push Not at hlt;exact hSne ⟨γ,hlt.le⟩
 let δE:R:=min (z₂.1.im/4) (rT (m*z₂.1.im^2/200))
 have hδEp:0<δE:=
  D8 (by linarith[z₂.2]) (BN.mpr (by have _:=hm_pos;have _:=z₂.2;positivity))
 let ε:R:=min (1/4) (δE^2/(16*z₂.1.im^2));have hε:0<ε:=D8 (by norm_num) (by have _:=hδEp;have _:=z₂.2;positivity)
 have hdisj:∀ γ:aU,∀ w:H2,
  aL w (aC γ z₁)<ε->aL w z₂<ε->False:=fun γ w hu hv=>by
  set q:=aC γ z₁;have hv1:aL w z₂<1/4:=qL hv (sD _ _)
  have him_w:w.1.im<4*z₂.1.im/\(1/3)*z₂.1.im<w.1.im:=by
   simp only[aL,tR,zC,zD] at hv1;rw[uK (by have _:=w.2;have _:=z₂.2;positivity)] at hv1
   exact ⟨by nlinarith[rD (w.1.re-z₂.1.re),w.2,z₂.2],
             by nlinarith[rD (w.1.re-z₂.1.re),w.2,z₂.2]⟩
  have hdw2:‖w.1-z₂.1‖^2<δE^2:=by
   have hv2:aL w z₂<δE^2/(16*z₂.1.im^2):=qL hv (sB _ _);rw[aL,uJ,uK (by have _:=w.2;have _:=z₂.2;positivity)] at hv2;have hb:δE^2/(16*z₂.1.im^2)*(2*w.1.im*z₂.1.im)<δE^2:=by rw[uM,uK (by have _:=z₂.2;positivity)];exact vQ (by nlinarith[z₂.2,him_w.1]:2*w.1.im*z₂.1.im<16*z₂.1.im^2) (sV hδEp)
   linarith
  have him_q:q.1.im<16*z₂.1.im/\(1/9)*z₂.1.im<q.1.im:=by
   have hu1:aL w q<1/4:=qL hu (sD _ _);simp only[aL,tR,zC,zD] at hu1;rw[uK (by have _:=w.2;have _:=q.2;positivity)] at hu1
   exact ⟨by nlinarith[rD (w.1.re-q.1.re),him_w.1,w.2,q.2],
             by nlinarith[rD (w.1.re-q.1.re),him_w.2,w.2,q.2]⟩
  have hdwq:‖w.1-q.1‖^2<8*δE^2:=by
   have hu2:aL w q<δE^2/(16*z₂.1.im^2):=qL hu (sB _ _);rw[aL,uJ,uK (by have _:=w.2;have _:=q.2;positivity)] at hu2
   have hb:δE^2/(16*z₂.1.im^2)*(2*w.1.im*q.1.im)<8*δE^2:=by
    rw[uM,uK (by have _:=z₂.2;positivity)];have hpr:w.1.im*q.1.im<64*z₂.1.im^2:=by nlinarith[him_w.1,him_q.1,w.2,q.2,z₂.2]
    exact (vQ (by linarith[hpr]:2*w.1.im*q.1.im<8*(16*z₂.1.im^2)) (sV hδEp)).trans_eq (by ring)
   linarith
  have hq2:‖q.1-z₂.1‖^2<18*δE^2:=by have htr:=norm_sub_le_norm_sub_add_norm_sub q.1 w.1 z₂.1;rw[Q5 q.1 w.1] at htr;have hsq_tr:=P9 (tD _) htr;nlinarith[rD (‖w.1-q.1‖-‖w.1-z₂.1‖),hdwq,hdw2]
  have hδsq:δE^2<=m*z₂.1.im^2/200:=by have:=P9 hδEp.le (sB (z₂.1.im/4) _);rwa[ES (by have _:=hm_pos;have _:=z₂.2;positivity),<-sq] at this
  have hlt:aL q z₂<m:=by
   rw[aL,uJ,uK (by have _:=q.2;have _:=z₂.2;positivity)]
   have hpr:m*(2*z₂.1.im^2/9)<m*(2*q.1.im*z₂.1.im):=
    vQ (by nlinarith[him_q.2,z₂.2]) hm_pos
   nlinarith[hq2,hδsq,hpr,hm_pos,sV z₂.2]
  linarith[hm_le γ]
 let U₁:Set H2:={u:H2 | aL u z₁<ε};let U₂:Set H2:={v:H2 | aL v z₂<ε}
 have hU₁:J9 U₁:=
  yB (gH.comp (qS.prodMk qB)) qB
 have hU₂:J9 U₂:=
  yB (gH.comp (qS.prodMk qB)) qB
 refine ⟨cA '' U₁,cA '' U₂,iC _ hU₁,iC _ hU₂,
  ⟨z₁,by simp[U₁,(gE _ _).mpr rfl,hε],rfl⟩,
  ⟨z₂,by simp[U₂,(gE _ _).mpr rfl,hε],rfl⟩,
  vW.mpr ?_⟩
 rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,hvu⟩;obtain ⟨γ,hγ⟩:=AO hvu;exact hdisj γ⁻¹ v (by rw[<-eX γ,iB,hγ];exact hu) hv
instance:Nonempty H2:=⟨aD⟩
instance:SecondCountableTopology fF:=by
 refine ⟨⟨(fun U=>cA '' U) '' TopologicalSpace.countableBasis H2,
  (TopologicalSpace.countable_countableBasis H2).image _,?_⟩⟩
 refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom
 · rintro _ ⟨U,hU,rfl⟩;exact iC U (TopologicalSpace.isOpen_of_mem_countableBasis hU)
 · intro q W hqW hWo;obtain ⟨z,rfl⟩:=iD q
   obtain ⟨U,hUb,hzU,hUW⟩:=
    (TopologicalSpace.isBasis_countableBasis H2).exists_subset_of_mem_open
     hqW (hWo.preimage jI)
   exact ⟨cA '' U,⟨U,hUb,rfl⟩,⟨z,hzU,rfl⟩,image_subset_iff.mpr hUW⟩
instance:CompactSpace fF:=by
 obtain ⟨R₀,_,hcoc⟩:=kM;obtain ⟨y₁,y₂,M,hy₁,_,_,hbox⟩:=lO R₀
 let Kℂ:Set C:=(fun p:R×R=>(p.1:C)+(p.2:C)*qW) ''
  (Icc (-M) M×ˢIcc y₁ y₂)
 have hKℂ:Q6 Kℂ:=(xI.prod xI).image (by fun_prop);have hKsub:∀ w∈Kℂ,0<w.im:=by rintro _ ⟨⟨x,y⟩,⟨_,hy⟩,rfl⟩;simp;linarith[hy.1]
 let KH:Set H2:=(fun w:Kℂ=>(⟨w.1,hKsub w.1 w.2⟩:H2)) '' univ
 have hKH:Q6 KH:=
  (isCompact_iff_isCompact_univ.mp hKℂ).image (E5 sL _)
 refine ⟨?_⟩
 have huniv:(univ:Set fF)=cA '' KH:=by
  ext q;simp only[U6,true_iff,CM];obtain ⟨z,rfl⟩:=iD q;obtain ⟨γ,hγ⟩:=hcoc z;obtain ⟨hx,hy⟩:=hbox (aC γ z) hγ
  have hwK:(aC γ z).1∈Kℂ:=
   ⟨((aC γ z).1.re,(aC γ z).1.im),⟨hx,hy⟩,by simp[yV]⟩
  exact ⟨aC γ z,⟨⟨(aC γ z).1,hwK⟩,trivial,rfl⟩,jH γ z⟩
 rw[huniv];exact hKH.image jI
def eK:H2≃ₜE2 where
 toFun z:=![z.1.re,rG z.1.im]
 invFun p:=⟨(p 0:C)+((pX (p 1):R):C)*qW,by simp;exact qF (p 1)⟩
 left_inv z:=uQ (by simp[vJ z.2,yV])
 right_inv p:=by
  ext i;fin_cases i
  · simp
  · change rG (((p 0:C)+((pX (p 1):R):C)*qW).im)=p 1
    rw[wQ,tU,uZ,tT,
     vC,vP];simp[zQ]
 continuous_toFun:=by
  refine wV fun i=>?_;fin_cases i
  · exact N3.comp sL
  · exact LI (A4.comp sL) (fun z=>z.2.ne')
 continuous_invFun:=E5 ((F0.comp (qY 0)).add ((F0.comp (sC.comp (qY 1))).mul qB)) (fun p=>by change 0<((p 0:C)+((pX (p 1):R):C)*qW).im;rw[wQ,tU,uZ,tT,vC,vP];simp[qF])
instance:PathConnectedSpace H2:=eK.symm.surjective.pathConnectedSpace eK.symm.continuous
instance:HX H2:=inferInstance
instance:LocallyPathConnectedSpace H2:=
 ⟨fun z=>⟨fun U=>⟨fun hU=>by
  obtain ⟨O,hOsub,hOo,hzO⟩:=mem_nhds_iff.mp hU
  obtain ⟨r,hr,hball⟩:=yW.mp
   (hOo.preimage eK.symm.continuous) (eK z) (by simpa using hzO)
  refine ⟨eK.symm '' sW (eK z) r,⟨?_,?_⟩,
   by rintro _ ⟨p,hp,rfl⟩;exact hOsub (hball hp)⟩
  · have:eK.symm '' sW (eK z) r=
     eK ⁻¹' sW (eK z) r:=by ext w;simp[IK]
    rw[this];exact eK.continuous.continuousAt.preimage_mem_nhds
     (vA _ hr)
  · exact ((convex_ball (eK z) r).isPathConnected
     ⟨eK z,B7 hr⟩).image eK.symm.continuous,
  fun⟨_,hV,hsub⟩=>wC hV.1 hsub⟩⟩⟩
instance:SimplyConnectedSpace H2:=
 letI:ContractibleSpace H2:=eK.contractibleSpace_iff.mpr inferInstance
 SimplyConnectedSpace.ofContractible H2
instance:HX fF:=
 iD.connectedSpace jI
def aB:W1 H2 E2 where
 toFun z:=![z.1.re,z.1.im]
 invFun p:=⟨(p 0:C)+((if 0<p 1 then p 1 else 1:R):C)*qW,by
  simp only[wQ,tU,uZ,tT,
   vC,uW,vP,vS,wK,xE]
  split_ifs with h
  · exact h
  · exact one_pos⟩
 source:=univ
 target:={p:E2 | 0<p 1}
 map_source' z _:=z.2
 map_target' _ _:=trivial
 left_inv' z _:=uQ (by simp[z.2,yV])
 right_inv' p hp:=by
  have hp1:0<p 1:=hp
  ext i;fin_cases i<;>simp[hp1]
 open_source:=isOpen_univ
 open_target:=yB qB (qY 1)
 continuousOn_toFun:=(wV fun i=>by
  fin_cases i
  · exact N3.comp sL
  · exact A4.comp sL).continuousOn
 continuousOn_invFun:=fun p hp=>by
  have hp1:0<p 1:=hp
  have hmem:{q:E2 | 0<q 1}∈nhds p:=
   (yB qB (qY 1)).mem_nhds hp1
  have hc:qJ (fun q:E2=>(q 0:C)+(q 1:C)*qW):=by fun_prop
  have hca:L8 (fun q:E2=>
   (q 0:C)+((if 0<q 1 then q 1 else 1:R):C)*qW) p:=
   (hc.continuousAt (x:=p)).congr (by
     filter_upwards [hmem] with q hq
     have hq1:0<q 1:=hq;simp[hq1])
  refine Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr ?_;exact hca.continuousWithinAt
abbrev B_:=aB.symm
def fA:K7 2 H2 where
 Idx:=Unit
 chart _:=aB
 covers _:=⟨(),trivial⟩
 smooth_transition _ _:=
  contDiffOn_id.congr fun _ hp=>aB.right_inv hp.2
lemma gI (γ:aU):X0 R T_ (aB∘aC γ∘B_) {p:E2 | 0<p 1}:=by
 set A:=bC γ.1;let a:E2->C:=fun p=>(p 0:C)+(p 1:C)*qW;let b:E2->C:=fun p=>((A 0 0:C)*a p+(A 0 1:C))/((A 1 0:C)*a p+(A 1 1:C));have e:sS R T_ a:=(xU.contDiff.comp ((P2 0).contDiff)).add ((xU.contDiff.comp ((P2 1).contDiff)).mul sF);have h:sS R T_ (fun p=>(A 0 0:C)*a p+(A 0 1:C)):=(sF.mul e).add sF;have j:sS R T_ (fun p=>(A 1 0:C)*a p+(A 1 1:C)):=(sF.mul e).add sF
 have f:X0 R T_ b {p:E2 | 0<p 1}:=fun p c=>by
  have d:0<p 1:=c
  have k:(A 1 0:C)*a p+(A 1 1:C)≠0:=
   dV A (dJ γ) ⟨a p,by simpa[a] using d⟩
  exact ((h.contDiffAt.mul (j.contDiffAt.inv k)).congr_of_eventuallyEq (qQ fun q=>(xH _ _).symm)).contDiffWithinAt
 have l:X0 R T_ (fun p:E2=>![(b p).re,(b p).im]) {p:E2 | 0<p 1}:=contDiffOn_pi.mpr fun i=>by
   fin_cases i
   · exact BO.contDiff.comp_contDiffOn f
   · exact I6.contDiff.comp_contDiffOn f
 refine l.congr fun p c=>?_;have d:0<p 1:=c;have g:(B_ p).1=a p:=by change (p 0:C)+((if 0<p 1 then p 1 else 1:R):C)*qW=_;simp[R4 d,a]
 ext i;fin_cases i
 · change (aC γ (B_ p)).1.re=_;simp[aC,cQ,g,b,A]
 · change (aC γ (B_ p)).1.im=_;simp[aC,cQ,g,b,A]
lemma gJ (γ:aU) {p:E2} (d:0<p 1):
 let A:=bC γ.1;let z:C:=(p 0:C)+(p 1:C)*qW;let w:C:=((A 1 0:C)*z+(A 1 1:C))^(-2:ℤ)
 ∃ L:E2 →L[R] E2,qR (aB∘aC γ∘B_) L p/\(∀ u:E2,L u=![w.re*u 0-w.im*u 1,w.im*u 0+w.re*u 1])/\
  w.re^2+w.im^2=((aC γ ⟨z,by simpa[z] using d⟩).1.im/p 1)^2:=by
 intro A z w;have k:0<z.im:=by simp[z,d]
 let c:H2:=⟨z,k⟩;have e:(A 1 0:C)*z+(A 1 1:C)≠0:=dV A (dJ γ) c;have l:(A 0 0:C)*(A 1 1:C)-(A 0 1:C)*(A 1 0:C)=1:=by exact_mod_cast (show A 0 0*A 1 1-A 0 1*A 1 0=1 by simpa[uB] using dJ γ)
 let a:E2 →L[R] C:=xU.comp (pZ 0)+((sY R C).flip qW).comp
    (xU.comp (pZ 1))
 have f:qH (fun b:C=>((A 0 0:C)*b+(A 0 1:C))/((A 1 0:C)*b+(A 1 1:C))) w z:=by
  have m:qH (fun b:C=>(A 0 0:C)*b+(A 0 1:C)) (A 0 0:C) z:=by simpa using ((rZ z).const_mul (A 0 0:C)).add_const (A 0 1:C)
  have n:qH (fun b:C=>(A 1 0:C)*b+(A 1 1:C)) (A 1 0:C) z:=by simpa using ((rZ z).const_mul (A 1 0:C)).add_const (A 1 1:C)
  refine (m.div n e).congr_deriv ?_;dsimp only[w];simp only[zE,D9,AW];field_simp[e];linear_combination l
 have g:qR (fun q:E2=>((A 0 0:C)*a q+(A 0 1:C))/((A 1 0:C)*a q+(A 1 1:C))) ((sY R C w).comp a) p:=by
  have o:qR (fun b:C=>((A 0 0:C)*b+(A 0 1:C))/((A 1 0:C)*b+(A 1 1:C))) (sY R C w) z:=by have:=f.restrictScalars R;refine (f.hasFDerivAt.restrictScalars R).congr_fderiv ?_;ext b;simp[tO]
  exact o.comp p a.hasFDerivAt
 let L:E2 →L[R] E2:=T6 fun i=>GJ (BO.comp ((sY R C w).comp a))
    (fun _=>I6.comp ((sY R C w).comp a)) i
 have r:qR (aB∘aC γ∘B_) L p:=by
  have s:qR (fun q:E2=>![(((A 0 0:C)*a q+(A 0 1:C))/((A 1 0:C)*a q+(A 1 1:C))).re,(((A 0 0:C)*a q+(A 0 1:C))/((A 1 0:C)*a q+(A 1 1:C))).im]) L p:=P7.mpr fun i=>by
   fin_cases i
   · exact BO.hasFDerivAt.comp p g
   · exact I6.hasFDerivAt.comp p g
  refine s.congr_of_eventuallyEq ?_
  filter_upwards [(yB qB (qY 1)).mem_nhds d] with q t
  have v:0<q 1:=t;have h:(B_ q).1=a q:=by change (q 0:C)+((if 0<q 1 then q 1 else 1:R):C)*qW=_;simp[R4 v,a,tO]
  ext i;fin_cases i
  · change (aC γ (B_ q)).1.re=_;simp[aC,cQ,h,A]
  · change (aC γ (B_ q)).1.im=_;simp[aC,cQ,h,A]
 refine ⟨L,r,fun u=>?_,?_⟩
 · ext i;fin_cases i
   · change (w*a u).re=_;simp[a]
   · change (w*a u).im=_;simp[a];ring
 · have x:w.re^2+w.im^2=(uY ((A 1 0:C)*z+(A 1 1:C)))⁻¹^2:=by
    have:w.re^2+w.im^2=uY w:=by simp[tR];ring
    rw[this];dsimp only[w];simp only[zE,D9];rw[map_inv₀,map_pow];ring
   have j:=fU A (dJ γ) c;have y:c.1.im=p 1:=by simp[c,z]
   rw[y] at j;have B:(aC γ c).1.im=p 1/uY ((A 1 0:C)*z+(A 1 1:C)):=j;rw[B,x];field_simp[d.ne',(zG.mpr e).ne']
def dD (a:H2):W1 fF E2:=
 let U:Set H2:=eQ a;let V:Set fF:=cA '' U;let T:Set E2:={p:E2 | (p 0-a.1.re)^2+(p 1-a.1.im)^2<eY a^2}
 have e:∀ p∈T,0<p 1:=fun p c=>by
  have v:=lP a;have k:=iS a
  have w:(p 1-a.1.im)^2<eY a^2:=
   qV (by nlinarith[rD (p 0-a.1.re)]) c
  have l:|p 1-a.1.im|<eY a:=by nlinarith[U5 (p 1-a.1.im),qO (p 1-a.1.im),k]
  linarith[(I9.mp l).1,a.2]
 have f:∀ z:H2,z∈U↔aB z∈T:=fun z=>by
  have m:(z.1.re-a.1.re)^2+(z.1.im-a.1.im)^2=‖z.1-a.1‖^2:=by rw[<-uJ,tR];simp[sq]
  change ‖z.1-a.1‖<eY a↔(z.1.re-a.1.re)^2+(z.1.im-a.1.im)^2<eY a^2;rw[m]
  exact ⟨fun h=>by nlinarith[tD (z.1-a.1),iS a],
   fun h=>by nlinarith[tD (z.1-a.1),iS a]⟩
 {toFun:=fun q=>if b:q∈V then aB (N9 cA U q) else 0
  invFun:=fun p=>cA (B_ p)
  source:=V
  target:=T
  map_source':=fun _ b=>by simp only[AF b];exact (f _).mp (DH b)
  map_target':=fun p c=>
   ⟨B_ p,(f _).mpr (by rwa[aB.right_inv (e p c)]),rfl⟩
  left_inv':=fun q b=>by simp only[AF b,aB.left_inv trivial];exact DP b
  right_inv':=fun p c=>by
   have d:B_ p∈U:=
    (f _).mpr (by rwa[aB.right_inv (e p c)])
   have b:cA (B_ p)∈V:=⟨_,d,rfl⟩;have g:N9 cA U (cA (B_ p))=B_ p:=(kP a).leftInvOn_invFunOn d;simp only[AF b,g];exact aB.right_inv (e p c)
  open_source:=iC U (iE a)
  open_target:=yB (by fun_prop) qB
  continuousOn_toFun:=by
   have n:=iC U (iE a)
   have o:qJ aB:=wV fun i=>by
    fin_cases i
    · exact N3.comp sL
    · exact A4.comp sL
   rw[continuousOn_open_iff n];intro W r
   have s:V∩(fun q=>if b:q∈V then aB (N9 cA U q) else 0) ⁻¹' W=cA '' (U∩aB ⁻¹' W):=by
    ext q;simp only[mem_inter_iff,G9,CM];constructor
    · rintro ⟨b,j⟩;simp only[AF b] at j;exact ⟨_,⟨DH b,j⟩,DP b⟩
    · rintro ⟨u,⟨d,t⟩,rfl⟩;have b:cA u∈V:=⟨u,d,rfl⟩;have g:N9 cA U (cA u)=u:=(kP a).leftInvOn_invFunOn d;exact ⟨b,by simpa only[AF b,g] using t⟩
   rw[s];exact iC _ ((iE a).inter (r.preimage o))
  continuousOn_invFun:=fun p c=>(jI.continuousAt.comp (aB.continuousOn_invFun.continuousAt (aB.open_target.mem_nhds (e p c)))).continuousWithinAt}
lemma iF (a:H2) {p:E2} (b:p∈(dD a).target):0<p 1:=by
 have e:=lP a;have c:=iS a
 have f:(p 1-a.1.im)^2<eY a^2:=
  qV (by nlinarith[rD (p 0-a.1.re)]) b
 have d:|p 1-a.1.im|<eY a:=by nlinarith[U5 (p 1-a.1.im),qO (p 1-a.1.im),c]
 linarith[(I9.mp d).1,a.2]
lemma nO (a z:H2) (b:z∈eQ a):dD a (cA z)=aB z:=by have c:cA z∈cA '' eQ a:=⟨z,b,rfl⟩;change (if h:cA z∈cA '' eQ a then aB (N9 cA (eQ a) (cA z)) else 0)=_;rw[AF c,(kP a).leftInvOn_invFunOn b]
lemma kQ (z:H2) (j:H2) (b:cA z∈(dD j).source):∃ a:aU,∃ O:Set E2,J9 O/\aB z∈O/\O⊆{p:E2 | 0<p 1}/\∀ p∈O,dD j (cA (B_ p))=aB (aC a (B_ p)):=by
 obtain ⟨w,c,d⟩:=b;obtain ⟨a,e⟩:=AO d.symm;let O:Set E2:={p:E2 | 0<p 1}∩B_ ⁻¹' (aC a ⁻¹' eQ j);have f:J9 O:=aB.continuousOn_invFun.isOpen_inter_preimage aB.open_target ((iE j).preimage (fM a))
 have g:aB z∈O:=
  ⟨z.2,by simp only[G9,aB.left_inv trivial,e];exact c⟩
 refine ⟨a,O,f,g,inter_subset_left,fun p h=>?_⟩;rw[<-jH a (B_ p)];exact nO j _ h.2
def lR:K7 2 fF where
 Idx:=H2
 chart:=dD
 covers q:=by obtain ⟨z₀,rfl⟩:=iD q;exact ⟨z₀,z₀,kO z₀,rfl⟩
 smooth_transition i j:=fun p hp=>by
  have hp_pos:=iF i hp.2;obtain ⟨γ,O,hOo,hzO,_,hOeq⟩:=kQ (B_ p) j hp.1;rw[aB.right_inv hp_pos] at hzO
  exact (((gI γ).contDiffAt
   (aB.open_target.mem_nhds hp_pos)).congr_of_eventuallyEq (by
     filter_upwards [hOo.mem_nhds hzO] with q hq
     exact hOeq q hq)).contDiffWithinAt
def dE:Set H2:={z:H2 | ∀ a:aU,a≠1->aL z aD<aL z (aC a aD)}
lemma kR:aD∈dE:=fun a b=>by rw[(gE aD aD).mpr rfl];exact wR (dW _ _) fun c=>b (kL a aD ((gE _ _).mp c.symm).symm)
lemma jK {γ:aU} (a:γ≠1):Disjoint dE (aC γ '' dE):=vW.mpr fun z b ⟨w,hw,hgw⟩=>by have d:=b γ a;have c:=hw γ⁻¹ (inv_ne_one.mpr a);rw[<-eX γ w aD,<-eX γ w (aC γ⁻¹ aD),hgw,iB] at c;linarith
lemma lS:∃ R_D:R,0<R_D/\∀ z∈dE,aL z aD<=R_D:=by
 obtain ⟨c,d,e⟩:=kM;refine ⟨c,d,fun z f=>?_⟩;obtain ⟨a,g⟩:=e z
 by_cases b:a=1
 · subst b;rwa[dH] at g
 · have h:=f a⁻¹ (inv_ne_one.mpr b);rw[<-eX a z (aC a⁻¹ aD),iB] at h;linarith
lemma jL:J9 dE:=by
 rw[isOpen_iff_forall_mem_open];intro d f;let b:R:=aL d aD+1;let c:Set H2:={z:H2 | aL z aD<b};have g:J9 c:=yB (gH.comp (qS.prodMk qB)) qB;let S:Set aU:={a:aU | a≠1/\aL (aC a aD) aD<=4*(1+b)^2};have i:S.Finite:=(iR (4*(1+b)^2)).subset fun _ h=>h.2;let W:Set H2:=c∩⋂ a∈S,{z:H2 | aL z aD<aL z (aC a aD)}
 refine ⟨W,fun z ⟨hz1,hz2⟩ a j=>?_,g.inter (i.isOpen_biInter fun a _=>yB (gH.comp (qS.prodMk qB)) (gH.comp (qS.prodMk qB))),
  ⟨by dsimp[c,b];linarith,mem_iInter₂.mpr fun a k=>f a k.1⟩⟩
 by_cases e:a∈S
 · exact mem_iInter₂.mp hz2 a e
 · have o:4*(1+b)^2<aL (aC a aD) aD:=Z1.mp fun l=>e ⟨j,l⟩;by_contra m;push Not at m;have n:=gG (aC a aD) z aD;rw[iQ (aC a aD) z] at n;have p:aL z aD<b:=hz1;have q:0<=b:=by dsimp[b];linarith[dW d aD]
   nlinarith[dW z (aC a aD),dW z aD]
def bG:Set E2:=aB '' dE
lemma jM:J9 bG:=by
 have b:bG={p:E2 | 0<p 1}∩B_ ⁻¹' dE:=by
  ext p;simp only[bG,CM,mem_inter_iff,G9];constructor
  · rintro ⟨z,a,rfl⟩;exact ⟨z.2,by rwa[aB.left_inv trivial]⟩
  · rintro ⟨c,a⟩;exact ⟨B_ p,a,aB.right_inv c⟩
 rw[b];exact aB.continuousOn_invFun.isOpen_inter_preimage aB.open_target jL
lemma eU:rV bG:=jM.measurableSet
lemma nP {A B C:R} (b:A≠0\/B≠0):qP {p:E2 | A*(p 0^2+p 1^2)+B*p 0+C=0}=0:=by
 set S:Set E2:={p | A*(p 0^2+p 1^2)+B*p 0+C=0};have a:rV S:=(DU (by fun_prop) qB).measurableSet;let e:R×R≃ᵐE2:=(O0 (α:=R)).symm;have d:zU e (qP.prod qP) qP:=(K8 R).symm;rw[<-d.measure_preimage a.nullMeasurableSet,ET (a.preimage e.measurable)];rcases eq_or_ne A 0 with rfl | f
 · have g:B≠0:=b.resolve_left (HP.mpr rfl);refine (N8 (measurable_measure_prodMk_left (a.preimage e.measurable))).mpr ?_;have i:∀ᵐ x:R∂qP,x≠ -C/B:=by rw[JD];simp
   filter_upwards [i] with x j
   have k:IW x ⁻¹' (e ⁻¹' S)=∅:=by ext y;simp only[G9,mem_empty_iff_false,iff_false];intro h;have l:0*(x^2+y^2)+B*x+C=0:=h;exact j ((eq_div_iff g).mpr (by linarith))
   change qP (IW x ⁻¹' (e ⁻¹' S))=0;rw[k,measure_empty]
 · have m:∀ x:R,qP (IW x ⁻¹' (e ⁻¹' S))=0:=fun x=>by
    let c:R:= -(B*x+C)/A-x^2;let r:R:=rT c
    refine sR (t:={r, -r}) (fun y n=>?_)
     (by have:({r, -r}:Set R)={r}∪{-r}:=by ext;simp[or_comm]
         rw[this];exact K9 (qE (HA _ _) (by simp)) bot_le)
    have l:A*(x^2+y^2)+B*x+C=0:=n;have o:y^2=c:=by dsimp[c];field_simp[f];linarith
    have q:0<=c:=by linarith[rD y]
    have s:y^2=r^2:=by rw[o];exact (wP q).symm
    exact sq_eq_sq_iff_eq_or_eq_neg.mp s
   simp[m]
lemma nQ:qP ({p:E2 | 0<p 1}\⋃ a:aU,aB '' (aC a '' dE))=0:=by
 have:T3 cG:=inferInstance;have:T3 aU:=T7
 let e:aU->Set E2:=fun c=>if f:c=1 then ∅
  else
   let w:=aC c aD
   {p:E2 | (w.1.im-1)*(p 0^2+p 1^2)+2*w.1.re*p 0+(w.1.im-w.1.re^2-w.1.im^2)=0}
 have H:∀ c:aU,qP (e c)=0:=fun c=>by
  by_cases f:c=1
  · simp[e,f]
  · simp only[e,dif_neg f];set w:=aC c aD;have J:w≠aD:=fun h=>f (kL c aD h)
    have K:w.1.im-1≠0\/2*w.1.re≠0:=by
     by_contra h;push Not at h
     exact J (uQ (X7 (by simp[aD];linarith[h.2])
      (by simp[aD];linarith[h.1])))
    exact nP K
 let b:aU->E2->E2:=fun a=>aB∘aC a∘B_
 have N:∀ a c:aU,qP ({p:E2 | 0<p 1}∩b a ⁻¹' e c)=0:=fun a c=>by
  set E:={p:E2 | 0<p 1}∩b a ⁻¹' e c
  have O:rV (e c):=by
   by_cases f:c=1
   · simp[e,f]
   · simp only[e,dif_neg f];exact (DU (by fun_prop) qB).measurableSet
  have P:rV E:=by
   have Q:tG (b a) {p:E2 | 0<p 1}:=(gI a).continuousOn
   exact (by
     have:E=(fun p:{q:E2 | 0<q 1}=>p.1) '' ((fun p:{q:E2 | 0<q 1}=>b a p.1) ⁻¹' e c):=by ext p;simp[E,and_comm]
     rw[this]
     exact (V6 aB.open_target.measurableSet).measurableSet_image.mpr (O.preimage (continuousOn_iff_continuous_domRestrict.mp Q).measurable))
  have T:EK (b a⁻¹) (b a '' E):=fun b1 U b2 V i=>by
   obtain ⟨l,s,rfl⟩:=U;obtain ⟨m,v,rfl⟩:=V;have j:b a⁻¹ (b a l)=l:=by simp[b,aB.left_inv trivial,dP,aB.right_inv s.1]
   have n:b a⁻¹ (b a m)=m:=by simp[b,aB.left_inv trivial,dP,aB.right_inv v.1]
   rw[<-j,<-n,i]
  have W:b a '' E⊆e c:=by rintro _ ⟨p,k,rfl⟩;exact k.2
  have X:∀ q∈b a '' E,0<q 1:=by rintro _ ⟨p,_,rfl⟩;exact (aC a (B_ p)).2
  have Y:=sR W (H c)
  have Z:E=b a⁻¹ '' (b a '' E):=by
   ext p;simp only[CM];constructor
   · intro k;refine ⟨b a p,⟨p,k,rfl⟩,?_⟩;simp[b,aB.left_inv trivial,dP,aB.right_inv k.1]
   · rintro ⟨_,⟨p',y,rfl⟩,rfl⟩
     convert y using 1
     simp[b,aB.left_inv trivial,dP,aB.right_inv y.1]
  have a0:rV (b a '' E):=by
   let A:E2->E2 →L[R] E2:=fun p=>qA R (b a) p;have g:∀ p∈E,O4 (b a) (A p) E p:=fun p k=>by obtain ⟨L,g,_,_⟩:=gJ a k.1;rw[show A p=L from g.fderiv];exact g.hasFDerivWithinAt
   have a1:EK (b a) E:=fun l s m v he=>by
    have j:b a⁻¹ (b a l)=l:=by simp[b,aB.left_inv trivial,dP,aB.right_inv s.1]
    have n:b a⁻¹ (b a m)=m:=by simp[b,aB.left_inv trivial,dP,aB.right_inv v.1]
    rw[<-j,<-n,he]
   have hr:=(measurableEmbedding_of_fderivWithin P g a1).measurableSet_range;rwa[DI] at hr
  let Linv:E2->E2 →L[R] E2:=fun q=>qA R (b a⁻¹) q;have a2:∀ q∈b a '' E,O4 (b a⁻¹) (Linv q) (b a '' E) q:=fun q hq=>by obtain ⟨L,g,_,_⟩:=gJ a⁻¹ (X q hq);rw[show Linv q=L from g.fderiv];exact g.hasFDerivWithinAt
  have B:=rY (μ:=qP) a0 a2 T (fun _=>(1:CZ));rw[<-Z,lintegral_one,O1] at B;rw[B,BP.mpr Y,lintegral_zero_measure]
 refine sR (t:=⋃ p:aU×aU,{q:E2 | 0<q 1}∩b p.1 ⁻¹' e p.2) (fun q ⟨hq1,hqnot⟩=>?_) (J3 fun p=>N p.1 p.2);have D:0<q 1:=hq1;let z:H2:=B_ q;have a3:=aB.right_inv D;let S:Set aU:={a:aU | aL (aC a z) aD<=aL z aD};have o:S.Finite:=by let x:R:=4*(1+aL z aD)*(1+aL aD z);refine (iR x).subset fun a a4=>?_;have a5:=gG (aC a aD) (aC a z) aD;rw[eX] at a5;have b3:aL (aC a z) aD<=aL z aD:=a4;change aL (aC a aD) aD<=x;dsimp[x];nlinarith[dW z aD,dW aD z,dW (aC a z) aD]
 obtain ⟨d,a6,a7⟩:=o.toFinset.exists_min_image (fun a=>aL (aC a z) aD) (o.toFinset_nonempty.mpr ⟨1,by simp[S,dH]⟩);have a8:d∈S:=o.mem_toFinset.mp a6;have r:aC d z∉dE:=fun hD=>hqnot (xN.mpr ⟨d⁻¹,z,⟨aC d z,hD,dP d z⟩,a3⟩);have F:¬∀ c:aU,c≠1->aL (aC d z) aD<aL (aC d z) (aC c aD):=r;push Not at F;clear r;have r:=F;obtain ⟨c,f,a9⟩:=r
 have b0:aL (aC d z) aD<=aL (aC d z) (aC c aD):=by
  have b4:aL (aC d z) aD<=aL (aC (c⁻¹*d) z) aD:=by
   by_cases G:c⁻¹*d∈S
   · exact a7 _ (o.mem_toFinset.mpr G)
   · exact qE a8 (Z1.mp G).le
  have b5:aL (aC (c⁻¹*d) z) aD=aL (aC d z) (aC c aD):=by rw[<-eX c,<-dK,mul_inv_cancel_left]
  linarith
 have i:aL (aC d z) aD=aL (aC d z) (aC c aD):=K9 b0 a9;refine xN.mpr ⟨(d,c),D,?_⟩;simp only[G9,e,dif_neg f,b,wX];set u:=aC d z;set w:=aC c aD;rw[iA] at i;simp only[aL,tR,zC,zD] at i;have j:2*u.1.im≠0:=by have _:=u.2;positivity
 have n:2*u.1.im*w.1.im≠0:=by have _:=u.2;have _:=w.2;positivity
 rw[div_eq_div_iff j n] at i;change (w.1.im-1)*(u.1.re^2+u.1.im^2)+2*w.1.re*u.1.re+(w.1.im-w.1.re^2-w.1.im^2)=0;exact uD j (by linear_combination i)
lemma jN:∃ a:R,0<a/\a<1/4/\∀ z:H2,‖z.1-qW‖<=2*a->z∈dE/\z∈eQ aD:=by
 have c:dE∩eQ aD∈nhds aD:=(jL.inter (iE aD)).mem_nhds ⟨kR,kO aD⟩;obtain ⟨b,g,d⟩:=Z3.mp c;let a:R:=min (b/3) (1/5);have e:0<a:=D8 (by positivity) (by norm_num);refine ⟨a,e,qV (sB _ _) (by norm_num),fun z f=>d ?_⟩;rw[A3,DD,tA];have:2*a<b:=by have:=sD (b/3) (1/5);change a<=b/3 at this;linarith
 exact qV f this
def bI:R:=tP jN
lemma cZ:0<bI:=(rK jN).1
lemma iG:bI<1/4:=(rK jN).2.1
lemma iH {z:H2} (a:‖z.1-qW‖<=2*bI):z∈dE/\z∈eQ aD:=(rK jN).2.2 z a
lemma nR:∃ d:E2->R,sS R T_ d/\(∀ p:E2,0<=d p)/\d ![0,1]=1/\(∀ p:E2,bI^2<=p 0^2+(p 1-1)^2->d p=0)/\∃ M_b:R,0<M_b/\(∀ p:E2,|d p|<=M_b)/\(∀ p:E2,∀ i:F2,|qA R d p (S_ i)|<=M_b)/\(∀ p:E2,∀ i j:F2,|qA R (fun q=>qA R d q (S_ i)) p (S_ j)|<=M_b)/\(∀ p:E2,∀ i j k:F2,|qA R (fun r=>qA R (fun q=>qA R d q (S_ i)) r (S_ j)) p (S_ k)|<=M_b):=by
 let n:ContDiffBump (0:R):=
  {rIn:=bI^2/4
   rOut:=bI^2/2
   rIn_pos:=by have _:=cZ;positivity
   rIn_lt_rOut:=by have:=sV cZ;linarith}
 let b:E2->R:=fun p=>p 0^2+(p 1-1)^2;have o:sS R T_ b:=by dsimp[b];fun_prop
 let d:E2->R:=fun p=>n (b p);have w:sS R T_ d:=n.contDiff.comp o
 have z:∀ p:E2,bI^2/2<=b p->d p=0:=fun p a=>
  n.zero_of_le_dist (by rw[sK,tZ];exact qE a (H0 _))
 have A:∀ p:E2,bI^2<=b p->d p=0:=fun p a=>
  z p (qE (by have:=sV cZ;linarith) a)
 have t:∀{f:E2->R},qJ f->(∀ p:E2,bI^2<=b p->f p=0)->∃ C:R,0<C/\∀ p:E2,|f p|<=C:=by
  intro f J x;let K:Set E2:=univ.pi fun i=>GJ (Icc (-1:R) 1) (fun _=>Icc (0:R) 2) i
  have L:Q6 K:=O5 fun i=>by fin_cases i<;>exact xI
  have N:K.Nonempty:=⟨![0,1],fun i _=>by fin_cases i<;>change _∈Icc _ _<;>norm_num⟩;obtain ⟨B,_,O⟩:=L.exists_isMaxOn N (continuous_abs.comp J).continuousOn;refine ⟨|f B|+1,by positivity,fun p=>?_⟩
  by_cases D:p∈K
  · linarith[show |f p|<=|f B| from O D]
  · have P:bI^2<=b p:=by
     have a2:bI<1:=HY iG (by norm_num)
     have:1<=b p:=by
      by_contra Q;push Not at Q;apply D;intro i _;fin_cases i
      · simp only[wM,HT,JE];exact ⟨by nlinarith[rD (p 1-1)],by nlinarith[rD (p 1-1)]⟩
      · change p 1∈Icc (0:R) 2;rw[JE];exact ⟨by nlinarith[rD (p 0)],by nlinarith[rD (p 0)]⟩
     nlinarith[cZ]
    rw[x p P,abs_zero];positivity
 have S:∀{f:E2->R},(∀ p:E2,bI^2/2<=b p->f p=0)->∀(i:F2) (p:E2),bI^2<=b p->qA R f p (S_ i)=0:=by
  intro f x i p a
  have e:f =ᶠ[nhds p] 0:=by
   have T:J9 {q:E2 | bI^2/2<b q}:=yB qB o.continuous
   have U:bI^2/2<b p:=
    qL (by have:=sV cZ;linarith) a
   filter_upwards [T.mem_nhds U] with q g
   exact x q (K0 g)
  rw[e.fderiv_eq];simp
 let h:F2->E2->R:=fun i p=>qA R d p (S_ i);let l:F2->F2->E2->R:=fun i j p=>qA R (h i) p (S_ j);let u:F2->F2->F2->E2->R:=fun i j k p=>qA R (l i j) p (S_ k)
 have E:∀ i,sS R T_ (h i):=fun i=>
  w.fderiv_right (m:=T_) (by simp)|>.clm_apply sF
 have F:∀ i j,sS R T_ (l i j):=fun i j=>
  (E i).fderiv_right (m:=T_) (by simp)|>.clm_apply sF
 have V:∀ i j k,sS R T_ (u i j k):=fun i j k=>
  (F i j).fderiv_right (m:=T_) (by simp)|>.clm_apply sF
 have G:∀ i p,bI^2/2<b p->h i p=0:=fun i p a=>by
  have e:d =ᶠ[nhds p] 0:=by
   filter_upwards [(yB qB o.continuous).mem_nhds a] with q g
   exact z q (K0 g)
  dsimp[h];rw[e.fderiv_eq];simp
 have H:∀ i j p,bI^2/2<b p->l i j p=0:=fun i j p a=>by
  have e:h i =ᶠ[nhds p] 0:=by
   filter_upwards [(yB qB o.continuous).mem_nhds a] with q g
   exact G i q g
  dsimp[l];rw[e.fderiv_eq];simp
 have W:∀ i j k p,bI^2/2<b p->u i j k p=0:=fun i j k p a=>by
  have e:l i j =ᶠ[nhds p] 0:=by
   filter_upwards [(yB qB o.continuous).mem_nhds a] with q g
   exact H i j q g
  dsimp[u];rw[e.fderiv_eq];simp
 have y:∀ p,bI^2<=b p->bI^2/2<b p:=fun p a=>
  qL (by have:=sV cZ;linarith) a
 clear S;obtain ⟨v,X,Y⟩:=t w.continuous A;have Z:∀ i,∃ C > 0,∀ p,|h i p|<=C:=fun i=>t (E i).continuous fun p a=>G i p (y p a);have a0:∀ i j,∃ C > 0,∀ p,|l i j p|<=C:=fun i j=>t (F i j).continuous fun p a=>H i j p (y p a);have a1:∀ i j k,∃ C > 0,∀ p,|u i j k p|<=C:=fun i j k=>t (V i j k).continuous fun p a=>W i j k p (y p a)
 choose C1 hC1p hC1 using Z
 choose C2 hC2p hC2 using a0
 choose C3 hC3p hC3 using a1
 let Sval:Finset R:={v}∪Finset.univ.image C1∪
  (B8×ˢB8).image (fun p=>C2 p.1 p.2)∪
  (B8×ˢB8×ˢB8).image (fun p=>C3 p.1 p.2.1 p.2.2)
 let M_b:R:=Sval.sup' ⟨v,by simp[Sval]⟩ id;have s:∀ c∈Sval,c<=M_b:=fun c hc=>Finset.le_sup' id hc
 refine ⟨d,w,fun p=>n.nonneg,?_,A,M_b,
  qL X (s v (by simp[Sval])),
  fun p=>qE (Y p) (s v (by simp[Sval])),
  fun p i=>qE (hC1 i p) (s (C1 i) (by simp[Sval])),
  fun p i j=>qE (hC2 i j p) (s (C2 i j) (Finset.mem_union_left _ (CS _ (GK.mpr ⟨(i,j),Y8 _,rfl⟩)))),
  fun p i j k=>qE (hC3 i j k p) (s (C3 i j k) (CS _ (GK.mpr ⟨(i,j,k),Y8 _,rfl⟩)))⟩
 exact n.one_of_mem_closedBall (by
   simp[b]
   have _:=cZ;positivity)
def bV:R:=∫ p in bG,(p 1)^(-2:ℤ)
lemma gK:∃ a b M:R,0<a/\a<=b/\0<M/\∀ p∈bG,p 0∈Icc (-M) M/\p 1∈Icc a b:=by obtain ⟨R_D,_,c⟩:=lS;obtain ⟨a,b,M,d,e,f,g⟩:=lO R_D;refine ⟨a,b,M,d,e,f,?_⟩;rintro _ ⟨z,hz,rfl⟩;exact g z (c z hz)
lemma iT {f:E2->R} (c:tG f bG) {C:R} (d:∀ p∈bG,|f p|<=C):sH f bG qP:=by
 obtain ⟨e,g,M,l,_,m,b⟩:=gK;let K:Set E2:=univ.pi fun i=>GJ (Icc (-M) M) (fun _=>Icc e g) i
 have h:bG⊆K:=fun p a i _=>by
  fin_cases i
  · exact (b p a).1
  · exact (b p a).2
 have j:qP K< ⊤:=by
  have k:Q6 K:=O5 fun i=>by fin_cases i<;>exact xI
  exact k.measure_lt_top
 have n:qP bG< ⊤:=qV (I0 h) j;have:IsFiniteMeasure (qP.restrict bG):=⟨by rwa[O1]⟩;refine Integrable.mono' (integrable_const (max C 0)) (c.aestronglyMeasurable eU) ?_
 filter_upwards [ae_restrict_mem eU] with p a
 rw[qI];exact qE (d p a) (sQ C 0)
lemma gL:sH (fun p:E2=>(p 1)^(-2:ℤ)) bG qP:=by obtain ⟨c,_,_,a,_,_,d⟩:=gK;refine iT (fun p b=>(P0 (qY 1).continuousAt (-2) (A8 (qL a (d p b).2.1).ne')).continuousWithinAt) (C:=c^(-2:ℤ)) fun p b=>?_;have e:c<=p 1:=(d p b).2.1;have f:0<p 1:=qL a e;simp only[zE,D9,abs_inv,qU (sV f)];exact Y2 (sV a) (by nlinarith)
lemma iU:0<bV:=by
 have g:bG.Nonempty:=⟨![0,1],aD,kR,by ext i;fin_cases i<;>rfl⟩;obtain ⟨a,h⟩:=g;obtain ⟨b,j,c⟩:=yW.mp jM a h;obtain ⟨_,d,_,e,k,_,l⟩:=gK;have q:0<d:=qL e k;have m:0<(qP (sW a b)).toReal:=D6 (BZ qP a j).ne' (Metric.isBounded_ball.measure_lt_top).ne;have r:∫ p in sW a b,d^(-2:ℤ)<=∫ p in sW a b,(p 1)^(-2:ℤ):=by refine xA (S8 (hs:=Metric.isBounded_ball.measure_lt_top.ne)) (gL.mono_set c) zI.measurableSet fun p n=>?_;have f:=l p (c n);have o:0<p 1:=qL e f.2.1;simp only[zE,D9];exact Y2 (sV o) (by nlinarith[f.2.2])
 have s:∫ p in sW a b,(p 1)^(-2:ℤ)<=bV:=Y3 gL
   (qQ fun p=>by simp only[zE,D9];positivity)
   (qQ c)
 have t:0< ∫ _ in sW a b,d^(-2:ℤ):=by rw[O6,rH];exact J2 m (by simp only[zE,D9];positivity)
 linarith
lemma nS {f:(F2->ℝ)->ℝ} (N:sS ℝ T_ f) (hsupp:∀ p:F2->ℝ,bI^2<=p 0^2+(p 1-1)^2->f p=0):∫ p in bG,(qA ℝ (fun q=>qA ℝ f q (S_ 0)) p (S_ 0)+qA ℝ (fun q=>qA ℝ f q (S_ 1)) p (S_ 1))=0:=by
 let d:F2->(F2->ℝ)->ℝ:=fun i p=>qA ℝ f p (S_ i);let a:F2->(F2->ℝ)->ℝ:=fun i p=>qA ℝ (d i) p (S_ i)
 have r:∀ i,sS ℝ T_ (d i):=fun i=>
  (N.fderiv_right (m:=T_) (by simp)).clm_apply sF
 have o:∀ i,sS ℝ T_ (a i):=fun i=>
  ((r i).fderiv_right (m:=T_) (by simp)).clm_apply sF
 have k:∀ i p,bI^2<p 0^2+(p 1-1)^2->d i p=0:=fun i p b=>by
  have t:f =ᶠ[nhds p] 0:=by
   have u:J9 {q:F2->ℝ | bI^2<q 0^2+(q 1-1)^2}:=
    yB qB (by fun_prop)
   filter_upwards [u.mem_nhds b] with q v
   exact hsupp q (K0 v)
  dsimp[d];rw[t.fderiv_eq];simp
 have l:∀ i p,bI^2<p 0^2+(p 1-1)^2->a i p=0:=fun i p b=>by
  have t:d i =ᶠ[nhds p] 0:=by
   have u:J9 {q:F2->ℝ | bI^2<q 0^2+(q 1-1)^2}:=
    yB qB (by fun_prop)
   filter_upwards [u.mem_nhds b] with q v
   exact k i q v
  dsimp[a];rw[t.fderiv_eq];simp
 let R:Set (F2->ℝ):=univ.pi fun i=>GJ (Icc (-bI) bI) (fun _=>Icc (1-bI) (1+bI)) i
 have O:R⊆bG:=fun p b=>by
  have H:p 0∈Icc (-bI) bI:=b 0 trivial;have h:p 1∈Icc (1-bI) (1+bI):=b 1 trivial;have P:0<p 1:=by linarith[h.1,iG]
  let z:H2:=⟨(p 0:C)+(p 1:C)*qW,by simp[P]⟩
  have Q:‖z.1-qW‖<=2*bI:=by
   have Z:‖z.1-qW‖^2<=(2*bI)^2:=by rw[<-uJ,tR];simp only[z,zC,zD,B6,wQ,tT,tU,yD,uZ,vP,vC,vS,uW,wK,xE];nlinarith[H.1,H.2,h.1,h.2,cZ]
   nlinarith[tD (z.1-qW),cZ]
  exact ⟨z,(iH Q).1,by ext i;fin_cases i<;> [change z.1.re=p 0;change z.1.im=p 1]<;>simp[z]⟩
 have w:∀ p:F2->ℝ,p∉R->bI^2<p 0^2+(p 1-1)^2:=fun p b=>by
  by_contra n;push Not at n;apply b;intro i _;fin_cases i
  · simp only[wM,HT,JE]
    exact ⟨by nlinarith[rD (p 1-1),cZ],
              by nlinarith[rD (p 1-1),cZ]⟩
  · change p 1∈Icc _ _;rw[JE]
    exact ⟨by nlinarith[rD (p 0),cZ],
              by nlinarith[rD (p 0),cZ]⟩
 have J:∀ i:F2,∫ p in bG,a i p=0:=fun i=>by
  have A:Q6 R:=O5 fun j=>by fin_cases j<;>exact xI
  have S:HZ (a i) qP:=(o i).continuous.integrable_of_hasCompactSupport (J0 A fun p b=>by by_contra B;exact b (l i p (w p B)));have T:∫ p in bG,a i p=∫ p:F2->ℝ,a i p:=zA fun p U=>l i p (w p fun V=>U (O V));rw[T];let e:ℝ×ℝ≃ᵐ(F2->ℝ):=(O0 (α:=ℝ)).symm;have K:zU e (qP.prod qP) qP:=(K8 ℝ).symm;rw[<-K.integral_comp' (a i)];have L:HZ (a i∘e) (qP.prod qP):=(K.integrable_comp_emb e.measurableEmbedding).mpr S;have g:=cZ;have c:∀ x y:ℝ,e (x,y) 0=x/\e (x,y) 1=y:=fun _ _=>⟨rfl,rfl⟩;fin_cases i
  · change ∫ x:ℝ×ℝ,(a 0∘e) x∂(qP.prod qP)=0;rw[F9 (a 0∘e) (by simpa using L)];refine integral_eq_zero_of_ae (qQ fun y=>?_)
    have D:∀ x:ℝ,qH (fun s=>d 0 (e (s,y))) (a 0 (e (x,y))) x:=fun x=>by
     have E:qH (fun s:ℝ=>e (s,y)) (pY 0 (1:ℝ):F2->ℝ) x:=yH.mpr (eB fun j=>by
       fin_cases j
       · exact (uP x).congr_fderiv (C5 (by simp))
       · exact (uF y x).congr_fderiv (C5 (by simp)))
     exact ((r 0).differentiable (by simp) (e (x,y))).hasFDerivAt.comp_hasDerivAt x E
    have F:∀ x:ℝ,x∉Ioc (-2*bI) (2*bI)->a 0 (e (x,y))=0:=fun x W=>l 0 (e (x,y)) (by
       rw[(c x y).1,(c x y).2]
       by_cases h:-2*bI<x
       · have X:2*bI<x:=Z1.mp fun n=>W ⟨h,n⟩;nlinarith[rD (y-1),sV g]
       · nlinarith[rD (y-1),sV g])
    have G:qJ (fun s:ℝ=>e (s,y)):=wV fun j=>by fin_cases j<;> [exact qS;exact qB]
    change ∫ x:ℝ,a 0 (e (x,y))=0
    rw[<-zA F,
     <-wB (by linarith),
     qM (fun x _=>D x)
      (((o 0).continuous.comp G).intervalIntegrable _ _),
     k 0 _ (by rw[(c _ _).1,(c _ _).2];nlinarith[rD (y-1),sV g]),
     k 0 _ (by rw[(c _ _).1,(c _ _).2];nlinarith[rD (y-1),sV g]),
     N1]
  · change ∫ x:ℝ×ℝ,(a 1∘e) x∂(qP.prod qP)=0;rw[D0 (a 1∘e) (by simpa using L)];refine integral_eq_zero_of_ae (qQ fun x=>?_)
    have D:∀ y:ℝ,qH (fun s=>d 1 (e (x,s))) (a 1 (e (x,y))) y:=fun y=>by
     have E:qH (fun s:ℝ=>e (x,s)) (pY 1 (1:ℝ):F2->ℝ) y:=yH.mpr (eB fun j=>by
       fin_cases j
       · exact (uF x y).congr_fderiv (C5 (by simp))
       · exact (uP y).congr_fderiv (C5 (by simp)))
     exact ((r 1).differentiable (by simp) (e (x,y))).hasFDerivAt.comp_hasDerivAt y E
    have F:∀ y:ℝ,y∉Ioc (1-2*bI) (1+2*bI)->a 1 (e (x,y))=0:=fun y Y=>l 1 (e (x,y)) (by
       rw[(c x y).1,(c x y).2]
       by_cases h:1-2*bI<y
       · have X:1+2*bI<y:=Z1.mp fun n=>Y ⟨h,n⟩;nlinarith[rD x,sV g]
       · nlinarith[rD x,sV g])
    have G:qJ (fun s:ℝ=>e (x,s)):=wV fun j=>by fin_cases j<;> [exact qB;exact qS]
    change ∫ y:ℝ,a 1 (e (x,y))=0
    rw[<-zA F,
     <-wB (by linarith),
     qM (fun y _=>D y)
      (((o 1).continuous.comp G).intervalIntegrable _ _),
     k 1 _ (by rw[(c _ _).1,(c _ _).2];nlinarith[rD x,sV g]),
     k 1 _ (by rw[(c _ _).1,(c _ _).2];nlinarith[rD x,sV g]),
     N1]
 have hi:∀ i:F2,sH (a i) bG qP:=fun i=>by
  have A:Q6 R:=O5 fun j=>by fin_cases j<;>exact xI
  exact ((o i).continuous.integrable_of_hasCompactSupport (J0 A fun p b=>by by_contra B;exact b (l i p (w p B)))).integrableOn
 simpa only[a,d,Q7 (hi 0) (hi 1),J 0,J 1] using wK (0:ℝ)
lemma nT (γ:aU) (p:E2) (e:0<p 1):
 let g:=aB∘aC γ∘B_;let h:=(g p) 1
 (∀ i l:F2,|qA R g p (S_ i) l|<=h/p 1)/\
 (∀ i j l:F2,|qA R (fun r=>qA R g r (S_ i) l) p (S_ j)|<=2*h/p 1^2)/\
 (∀ i j k l:F2,|qA R (fun s=>qA R (fun r=>qA R g r (S_ i) l) s
   (S_ j)) p (S_ k)|<=6*h/p 1^3):=by
 intro g h;let A:=bC γ.1
 let f:E2 →L[R] C:=xU.comp (pZ 0)+((sY R C).flip qW).comp
    (xU.comp (pZ 1))
 let a:E2->C:=fun r=>(A 1 0:C)*f r+(A 1 1:C)
 have q:∀ r:E2,0<r 1->a r≠0:=fun r d=>
  dV A (dJ γ) ⟨f r,by simpa[f] using d⟩
 have u:∀ r:E2,0<r 1->‖(a r)^(-2:ℤ)‖=(g r) 1/r 1:=fun r d=>by
  have J:=fU A (dJ γ) ⟨f r,by simpa[f] using d⟩;have v:(B_ r).1=f r:=by change (r 0:C)+((if 0<r 1 then r 1 else 1:R):C)*qW=_;simp[R4 d,f,tO]
  have K:(g r) 1=(aC γ (B_ r)).1.im:=rfl;have N:(g r) 1=r 1/uY (a r):=by rw[K];simp only[aC,cQ,v];simpa[f,a] using J
  rw[N,norm_zpow,zE,show (2:ℤ)=((2:ℕ):ℤ) from rfl,Q8,<-uJ];field_simp[d.ne',(zG.mpr (q r d)).ne']
 have z:|A 1 0|/‖a p‖<=1/p 1:=by rw[I1 (norm_pos_iff.mpr (q p e)) e,yM,<-qU e,<-rF];simpa[a,f] using xK (a p)
 let b:F2->C:=fun i=>if i=0 then 1 else qW
 have w:∀ i,‖b i‖=1:=fun i=>by fin_cases i<;>simp[b]
 have B:∀ r:E2,qR a ((sY R C (A 1 0:C)).comp f) r:=fun r=>((sY R C (A 1 0:C)).hasFDerivAt.comp r f.hasFDerivAt).add_const _
 have O:∀(m:ℤ) (r:E2),0<r 1->∀ j:F2,qA R (fun s=>(a s)^m) r (S_ j)=(m:C)*(A 1 0:C)*b j*(a r)^(m-1):=fun m r d j=>by
  have P:qR (fun o:C=>o^m) (sY R C ((m:C)*(a r)^(m-1))) (a r):=((hasDerivAt_zpow m (a r) (A8 (q r d))).hasFDerivAt.restrictScalars R).congr_fderiv
    (by ext o;simp[tO])
  have Q:qR (fun s=>(a s)^m) _ r:=P.comp r (B r);rw[Q.fderiv]
  fin_cases j<;>simp[f,b]<;>ring
 have S:∀(m:ℤ) (r:E2),0<r 1->rI R (fun s=>(a s)^m) r:=fun m r d=>((hasDerivAt_zpow m (a r) (A8 (q r d))).hasFDerivAt.restrictScalars R|>.comp r (B r)).differentiableAt;let n:F2->(C →L[R] R):=fun l=>if l=0 then BO else I6
 have x:∀ l (o:C),|n l o|<=‖o‖:=fun l o=>by fin_cases l<;> [exact IX o;exact xK o]
 have D:∀ r:E2,0<r 1->∀ i l:F2,qA R g r (S_ i) l=n l (b i*(a r)^(-2:ℤ)):=fun r d i l=>by
  obtain ⟨L,T,U,_⟩:=gJ γ d;have V:(r 0:C)+(r 1:C)*qW=f r:=by simp[f,tO]
  rw[T.fderiv,U]
  fin_cases i<;>fin_cases l<;>simp[n,b,a,A,V]
 have E:∀(l:F2) (c:C) (m:ℤ) (r:E2),0<r 1->∀ j:F2,qA R (fun s=>n l (c*(a s)^m)) r (S_ j)=n l (c*((m:C)*(A 1 0:C)*b j*(a r)^(m-1))):=fun l c m r d j=>by have W:qR (fun s=>n l (c*(a s)^m)) ((n l).comp ((sY R C c).comp (qA R (fun s=>(a s)^m) r))) r:=(n l).hasFDerivAt.comp r ((sY R C c).hasFDerivAt.comp r (S m r d).hasFDerivAt);rw[W.fderiv];simp[O m r d j]
 have F:∀ r:E2,0<r 1->∀ i j l:F2,qA R (fun s=>qA R g s (S_ i) l) r (S_ j)=n l (((-2:C)*(A 1 0:C)*b j*b i)*(a r)^(-3:ℤ)):=fun r d i j l=>by
   have y:(fun s=>qA R g s (S_ i) l) =ᶠ[nhds r] fun s=>n l (b i*(a s)^(-2:ℤ)):=by filter_upwards [aB.open_target.mem_nhds d] with s v;exact D s v i l
   rw[y.fderiv_eq,E l (b i) (-2) r d j];congr 1;norm_num;ring
 have X:∀ i j k l:F2,qA R (fun t=>qA R (fun s=>qA R g s (S_ i) l) t (S_ j)) p (S_ k)=n l (((6:C)*(A 1 0:C)^2*b k*b j*b i)*(a p)^(-4:ℤ)):=fun i j k l=>by
   have y:(fun t=>qA R (fun s=>qA R g s (S_ i) l) t (S_ j)) =ᶠ[nhds p] fun t=>n l (((-2:C)*(A 1 0:C)*b j*b i)*(a t)^(-3:ℤ)):=by filter_upwards [aB.open_target.mem_nhds e] with t Y;exact F t Y i j l
   rw[y.fderiv_eq,E l _ (-3) p e k];congr 1;norm_num;ring
 have G:a p≠0:=q p e;have H:0<=h:=K0 (show 0<(aC γ (B_ p)).1.im from (aC γ _).2);refine ⟨fun i l=>?_,fun i j l=>?_,fun i j k l=>?_⟩
 · rw[D p e i l];exact qE (x l _) (by rw[IA,w,yM,u p e])
 · rw[F p e i j l];refine qE (x l _) ?_;have Z:‖((-2:C)*(A 1 0:C)*b j*b i)*(a p)^(-3:ℤ)‖=2*(|A 1 0|/‖a p‖)*(h/p 1):=by rw[<-u p e];simp only[IA,w,uW,norm_neg,EU,BG,qI,norm_zpow];rw[show (-3:ℤ)= -2-1 by omega,zpow_sub₀ (norm_ne_zero_iff.mpr G),zpow_one];ring
   rw[Z]
   calc
    2*(|A 1 0|/‖a p‖)*(h/p 1)
    <= 2*(1/p 1)*(h/p 1):=
     qN (qG z (by norm_num))
      (S7 H e.le)
    _=2*h/p 1^2:=by field_simp[e.ne']
 · rw[X i j k l];refine qE (x l _) ?_
   have a0:‖((6:C)*(A 1 0:C)^2*b k*b j*b i)*(a p)^(-4:ℤ)‖=6*(|A 1 0|/‖a p‖)^2*(h/p 1):=by
    rw[<-u p e];simp only[IA,norm_pow,w,uW,EU,BG,qI,norm_zpow]
    rw[show (-4:ℤ)= -2-2 by omega,zpow_sub₀ (norm_ne_zero_iff.mpr G),
     show (2:ℤ)=((2:ℕ):ℤ) from rfl,Q8];ring
   rw[a0]
   calc
    6*(|A 1 0|/‖a p‖)^2*(h/p 1)
    <= 6*(1/p 1)^2*(h/p 1):=
     qN (qG
      (S9 (by positivity) z 2) (by norm_num))
      (S7 H e.le)
    _=6*h/p 1^3:=by field_simp[e.ne']
lemma kS (f:E2->R) (g:E2->E2) (r:E2) (a:rI R f (g r)) (b:rI R g r) (i:F2):qA R (f∘g) r (S_ i)=∑ l:F2,qA R g r (S_ i) l*qA R f (g r) (S_ l):=by
 rw[(a.hasFDerivAt.comp r b.hasFDerivAt).fderiv,sA];set v:=qA R g r (S_ i)
 have c:v=v 0•(pY 0 (1:R):E2)+v 1•(pY 1 (1:R):E2):=by ext l;fin_cases l<;>simp
 conv_lhs=>rw[c]
 rw[zV,vD,vD,rH,rH,sT]
lemma nU {a l:R} (b:|a|<=1/400) (c:|l|<=1/25):-((21/20:R)^2)<=pX (-2*a)*(-1-l)/\pX (-2*a)*(-1-l)<= -((19/20:R)^2):=by
 have e:=uG.mp b;have f:=uG.mp c
 have d:pX (1/200:R)<=101/100:=by
  have h:=uU (-1/200:R);have g:pX (1/200:R)*pX (-1/200:R)=1:=by rw[<-rC];norm_num
  nlinarith[qF (1/200:R)]
 have i:pX (-2*a)<=101/100:=
  qE (sI.mpr (by linarith)) d
 have j:99/100<=pX (-2*a):=by linarith[uU (-2*a)]
 exact ⟨by nlinarith,by nlinarith⟩
lemma nV (a:E2->R) (cL:R) (hφ_c:∀ p∈bG,L8 a p) (hint_e1:sH (fun p:E2=>pX (a p)*(p 1)^(-2:ℤ)) bG qP) (hint_e2:sH (fun p:E2=>pX (2*a p)*(p 1)^(-2:ℤ)) bG qP) (harea_eq:∫ p in bG,pX (2*a p)*(p 1)^(-2:ℤ)=bV) (hlam_eq:∫ p in bG,pX (a p)*(p 1)^(-2:ℤ)=bV*cL) (hne:∃ p∈bG,a p≠0):cL<1:=by
 have e:∀ p∈bG,0<p 1:=by rintro p ⟨z, - ,rfl⟩;exact z.2
 obtain ⟨b,d,l⟩:=hne;let c:E2->R:=fun p=>(pX (a p)-1)^2*(p 1)^(-2:ℤ)
 have g:∀ p:E2,c p=(pX (2*a p)*(p 1)^(-2:ℤ)-2*(pX (a p)*(p 1)^(-2:ℤ)))+(p 1)^(-2:ℤ):=fun p=>by
  have m:(pX (a p)-1)^2=pX (2*a p)-2*pX (a p)+1:=by rw[show 2*a p=a p+a p by ring,rC];ring
  dsimp only[c];rw[m];ring
 have h:sH c bG qP:=((hint_e2.sub (hint_e1.const_mul 2)).add gL).congr_fun (fun p _=>(g p).symm) eU;have B:∫ p in bG,c p=2*bV*(1-cL):=by have n:∫ p in bG,c p=∫ p in bG,((pX (2*a p)*(p 1)^(-2:ℤ)-2*(pX (a p)*(p 1)^(-2:ℤ)))+(p 1)^(-2:ℤ)):=vM eU fun p _=>g p;have o:=Q7 (hint_e2.sub (hint_e1.const_mul 2)) gL;have q:=Q9 hint_e2 (hint_e1.const_mul 2);have D:∫ p in bG,2*(pX (a p)*(p 1)^(-2:ℤ))=2*∫ p in bG,pX (a p)*(p 1)^(-2:ℤ):=uT 2 _;have E:∫ p in bG,(p 1)^(-2:ℤ)=bV:=rfl;dsimp only[B2] at o q;linarith
 have i:0<c b:=J2
  (U4 (sub_ne_zero.mpr (by simpa using l)))
  (JU (e b d) (-2))
 have s:L8 c b:=(((sC.continuousAt.comp (hφ_c b d)).sub continuousAt_const).pow 2).mul (P0 (qY 1).continuousAt (-2) (A8 (e b d).ne'));obtain ⟨t,u,v⟩:=yW.mp jM b d;obtain ⟨w,x,y⟩:=vB.mp s (c b/2) (half_pos i);let r:=min t w;have A:0<r:=D8 u x;have j:sW b r⊆bG:=Subset.trans (yA (sD _ _)) v;have k:qP (sW b r)≠⊤:=Metric.isBounded_ball.measure_lt_top.ne;have F:∫ _ in sW b r,c b/2<=∫ p in sW b r,c p:=xA (S8 (hs:=k)) (h.mono_set j) zI.measurableSet fun p f=>by have:=y (qL f (sB _ _));rw[sK] at this;linarith[(I9.mp this).1]
 have G:∫ p in sW b r,c p<=∫ p in bG,c p:=Y3 h (sN eU fun p f=>uN (rD _) (JU (e p f) (-2)).le) (qQ j);have n:0< ∫ _ in sW b r,c b/2:=by rw[O6,rH];exact J2 (D6 (BZ qP b A).ne' k) (half_pos i)
 have H:0<bV:=iU;nlinarith
lemma kT:∃(o:E2->R) (cL:R),X0 R T_ o {p:E2 | 0<p 1}/\(∀(e:aU) (z:H2),o (aB (aC e z))=o (aB z))/\(∀ p:E2,0<p 1->|o p|<=1/50)/\(∀ p:E2,0<p 1->∀ i:F2,p 1* |qA R o p (S_ i)|<=1/50)/\(∀ p:E2,0<p 1->∀ i j:F2,p 1^2* |qA R (fun q=>qA R o q (S_ i)) p (S_ j)|<=1/50)/\(∀ p:E2,0<p 1->∀ i j k:F2,p 1^3* |qA R (fun r=>qA R (fun q=>qA R o q (S_ i)) r (S_ j)) p (S_ k)|<=1)/\(∀ p:E2,0<p 1-> -((21/20:R)^2)<=pX (-2*o p)*(-1-p 1^2*(qA R (fun q=>qA R o q (S_ 0)) p (S_ 0)+qA R (fun q=>qA R o q (S_ 1)) p (S_ 1)))/\pX (-2*o p)*(-1-p 1^2*(qA R (fun q=>qA R o q (S_ 0)) p (S_ 0)+qA R (fun q=>qA R o q (S_ 1)) p (S_ 1)))<= -((19/20:R)^2))/\(∫ p in bG,pX (2*o p)*(p 1)^(-2:ℤ)=bV)/\(∫ p in bG,(qA R (fun q=>qA R o q (S_ 0)) p (S_ 0)+qA R (fun q=>qA R o q (S_ 1)) p (S_ 1))=0)/\0<cL/\cL<1/\(∫ p in bG,pX (o p)*(p 1)^(-2:ℤ)=bV*cL):=by
 obtain ⟨Q,a3,i5,i6,i7,M_b,p0,i8,f4,i9,j0⟩:=nR;let F:R:=1/(800*(M_b+1));have U:0<F:=by positivity
 let t:E2->R:=fun p=>F*Q p;have a7:sS R T_ t:=sF.mul a3
 have d3:∀ p:E2,bI^2<=p 0^2+(p 1-1)^2->t p=0:=
  fun p f=>by simp[t,i7 p f]
 have j1:∀ p:E2,0<=t p/\t p<=1/800:=fun p=>by
  refine ⟨uN U.le (i5 p),?_⟩;have D:=qG (i8 p) U.le;have G:F*M_b<=1/800:=by dsimp[F];rw[uM,I1 (by positivity) (by norm_num)];linarith
  have h3:=qG (H0 (Q p)) U.le;dsimp[t];linarith
 let Bsupp:Set H2:={z:H2 | ‖z.1-qW‖<bI}
 have j2:∀ b9 b2:aU,b9≠b2->∀ z:H2,aC b9 z∈Bsupp->aC b2 z∉Bsupp:=fun b9 b2 a8 z D G=>by
  have j3:=(iH (z:=aC b9 z) (qE (K0 D) (by linarith[cZ]))).1;have d4:=(iH (z:=aC b2 z) (qE (K0 G) (by linarith[cZ]))).1;have K:b9*b2⁻¹≠1:=fun h=>a8 (mul_inv_eq_one.mp h)
  exact vW.mp (jK K) j3
   ⟨aC b2 z,d4,by rw[<-dK,inv_mul_cancel_right]⟩
 have f5:∀ z:H2,z∉Bsupp->t (aB z)=0:=fun z hz=>by refine d3 _ ?_;have j4:bI<=‖z.1-qW‖:=U7.mp hz;have f6:=P9 cZ.le j4;rw[<-sq,<-sq,<-uJ,tR] at f6;have h0:aB z 0=z.1.re:=rfl;have D:aB z 1=z.1.im:=rfl;rw[h0,D];simp only[zC,zD,vP,vC,tZ] at f6;nlinarith
 let A:E2->R:=fun p=>if f:0<p 1 then
   let z:H2:=⟨(p 0:C)+(p 1:C)*qW,by simp[f]⟩
   if P:∃ e:aU,aC e z∈Bsupp then
    t (aB (aC (tP P) z))
   else 0
  else 0
 have d5:∀(e:aU) (z:H2),aC e z∈Bsupp->A (aB z)=t (aB (aC e z)):=fun e z K=>by
  have d6:(⟨(z.1.re:C)+(z.1.im:C)*qW,by simp[z.2]⟩:H2)=z:=
   uQ (by simp[yV])
  have P:∃ V:aU,aC V z∈Bsupp:=⟨e,K⟩;have d7:aB z 0=z.1.re:=rfl;have d8:aB z 1=z.1.im:=rfl;dsimp only[A];simp only[d7,d8,AF z.2,d6,AF P];have c0:tP P=e:=by by_contra a8;exact j2 _ _ a8 z (rK P) K
  rw[c0]
 have c5:∀ z:H2,(∀ e:aU,aC e z∉Bsupp)->A (aB z)=0:=fun z j5=>by
   have d6:(⟨(z.1.re:C)+(z.1.im:C)*qW,by simp[z.2]⟩:H2)=z:=
    uQ (by simp[yV])
   have a8:¬∃ V:aU,aC V z∈Bsupp:=fun⟨V,d9⟩=>j5 V d9;have d7:aB z 0=z.1.re:=rfl;have d8:aB z 1=z.1.im:=rfl;dsimp only[A];simp only[d7,d8,AF z.2,d6,dif_neg a8]
 have f7:∀(e:aU) (z:H2),A (aB (aC e z))=A (aB z):=fun e z=>by
   by_cases P:∃ V:aU,aC V z∈Bsupp
   · obtain ⟨V,d9⟩:=P
     rw[d5 V z d9,d5 (V*e⁻¹) (aC e z)
      (by rwa[<-dK,inv_mul_cancel_right])]
     rw[<-dK,inv_mul_cancel_right]
   · push Not at P;rw[c5 z P,c5 (aC e z) fun V=>by rw[<-dK];exact P (V*e)]
 have j6:∀ z:H2,(∀ e:aU,e≠1->aC e z∉{w:H2 | ‖w.1-qW‖<(3/2)*bI})->A (aB z)=t (aB z):=fun z j7=>by
  by_cases D:z∈Bsupp
  · simpa[dH] using d5 1 z (by simpa[dH] using D)
  · rw[f5 z D,c5 z];intro e K
    by_cases f8:e=1
    · subst f8;rw[dH] at K;exact D K
    · have p1:‖(aC e z).1-qW‖<bI:=K;exact j7 e f8 (show ‖(aC e z).1-qW‖<(3/2)*bI by linarith[cZ])
 have c6:∀ H∈bG,A =ᶠ[nhds H] t:=fun H Z=>by
  filter_upwards [jM.mem_nhds Z] with p f
  obtain ⟨z,hz,rfl⟩:=f;refine j6 z fun e a8 K=>?_;have j8:=(iH (z:=aC e z) (qE (K0 K) (by linarith[cZ]))).1;exact vW.mp (jK a8) j8 ⟨z,hz,rfl⟩
 have c1:∀ H:E2,0<H 1->(∃ e:aU,aC e (B_ H)∈{w:H2 | ‖w.1-qW‖<(3/2)*bI}/\A =ᶠ[nhds H] (t∘aB∘aC e∘B_))\/A =ᶠ[nhds H] 0:=fun H Z=>by
  let W:H2:=B_ H;have p2:=aB.right_inv Z
  by_cases P:∃ e:aU,aC e W∈dE
  · obtain ⟨e,K⟩:=P;have ho:J9 ({p:E2 | 0<p 1}∩B_ ⁻¹' (aC e ⁻¹' dE)):=aB.continuousOn_invFun.isOpen_inter_preimage aB.open_target (jL.preimage (fM e))
    have E:A =ᶠ[nhds H] (t∘aB∘aC e∘B_):=by
     filter_upwards [ho.mem_nhds ⟨Z,K⟩] with p ⟨hp1,hpD⟩
     have D:A p=A (aB (aC e (B_ p))):=by rw[f7,aB.right_inv hp1]
     rw[D];have j9:aB (aC e (B_ p))∈bG:=⟨_,hpD,rfl⟩;exact (c6 _ j9).self_of_nhds
    by_cases a4:‖(aC e W).1-qW‖<(3/2)*bI
    · exact A8 ⟨e,a4,E⟩
    · right;have k0:J9 ({p:E2 | 0<p 1}∩B_ ⁻¹' (aC e ⁻¹' {w:H2 | bI<‖w.1-qW‖})):=aB.continuousOn_invFun.isOpen_inter_preimage aB.open_target ((yB qB (N0.comp (sL.sub qB))).preimage (fM e))
      have k1:bI<‖(aC e W).1-qW‖:=
       qL (by linarith[cZ]) (U7.mp a4)
      filter_upwards [E,k0.mem_nhds ⟨Z,k1⟩] with p k2 ⟨_,hpf⟩
      rw[k2];exact f5 (aC e (B_ p)) (show ¬‖(aC e (B_ p)).1-qW‖<bI from U7.mpr (K0 hpf))
  · right;push Not at P;let Kball:Set H2:={w:H2 | ‖w.1-qW‖<=(5/4)*bI}
    have k3:Kball⊆dE:=fun w hw=>
     (iH (qE hw (by linarith[cZ]))).1
    let Rz:R:=aL W aD+1;let S:Set aU:={e:aU | aL (aC e aD) aD<=4*(4*(1+2)*(1+Rz))*(1+aL aD W)};have k4:S.Finite:=iR _
    let Uz:Set H2:={z:H2 | aL z aD<Rz}∩
     ⋂ e∈S,aC e ⁻¹' {w:H2 | bI<‖w.1-qW‖}
    have k5:J9 Uz:=(yB (gH.comp (qS.prodMk qB)) qB).inter (k4.isOpen_biInter fun e _=>(yB qB (N0.comp (sL.sub qB))).preimage (fM e))
    have k6:W∈Uz:=⟨by dsimp[Rz];linarith,mem_iInter₂.mpr fun e _=>by
     change bI<‖(aC e W).1-qW‖;have p3:(5/4)*bI<‖(aC e W).1-qW‖:=Z1.mp fun k7=>P e (k3 k7)
     linarith[cZ]⟩
    have ho:=aB.continuousOn_invFun.isOpen_inter_preimage aB.open_target k5
    filter_upwards [ho.mem_nhds ⟨Z,k6⟩] with p ⟨hp1,hpU⟩
    rw[<-aB.right_inv hp1];refine c5 _ fun e K=>?_
    by_cases f9:e∈S
    · have k8:bI<‖(aC e (B_ p)).1-qW‖:=mem_iInter₂.mp hpU.2 e f9;exact U7.mpr k8.le K
    · apply f9;set u:=B_ p
      have p4:aL (aC e u) aD<=2:=by
       have hn:‖(aC e u).1-qW‖<1/4:=HY K iG;have p5:3/4<(aC e u).1.im:=by have:=qV (by simpa using xK ((aC e u).1-qW)) hn;linarith[(I9.mp this).1]
       rw[aL,uJ,aD,vC,uW,
        wN (by have _:=(aC e u).2;positivity)]
       nlinarith[tD ((aC e u).1-qW)]
      have D:1+aL (aC e aD) aD<=4*(1+aL (aC e u) aD)*(1+aL u aD):=by have ht:=gG (aC e⁻¹ aD) u aD;rwa[<-eX e (aC e⁻¹ aD) u,iB,iQ aD (aC e u),<-eX e (aC e⁻¹ aD) aD,iB,iQ aD (aC e aD)] at ht
      have p6:aL u aD<Rz:=hpU.1;have p7:0<=Rz:=by dsimp[Rz];linarith[dW W aD]
      change aL (aC e aD) aD<=_;have p8:4*(1+aL (aC e u) aD)*(1+aL u aD)<=4*(1+2)*(1+Rz):=by nlinarith[dW (aC e u) aD,dW u aD]
      have p9:1<=4*(1+aL aD W):=by linarith[dW aD W]
      nlinarith[dW (aC e aD) aD]
 have c7:X0 R T_ A {p:E2 | 0<p 1}:=fun H Z=>by
  rcases c1 H Z with ⟨e,_,E⟩ | E
  · exact ((a7.contDiffAt.comp H ((gI e).contDiffAt (aB.open_target.mem_nhds Z))).congr_of_eventuallyEq E).contDiffWithinAt
  · exact (sU (c:=(0:R)).congr_of_eventuallyEq E).contDiffWithinAt
 have c8:∀ p:E2,0<p 1->0<=A p/\A p<=1/800:=fun p f=>by
  rcases c1 p f with ⟨e,_,E⟩ | E
  · rw[E.self_of_nhds];exact j1 _
  · rw[E.self_of_nhds];exact ⟨tE,by norm_num⟩
 have k9:∀ p:E2,0<p 1->∀ i:F2,p 1* |qA R A p (S_ i)|<=1/50:=fun p f i=>by
  rcases c1 p f with ⟨e,a4,E⟩ | E
  · rw[E.fderiv_eq];set q:=(aB∘aC e∘B_) p
    have q0:q 1<3/2:=by
     have q1:=iG
     have hn:‖(aC e (B_ p)).1-qW‖<3/8:=
      qL a4 (by linarith)
     have:=qV (by simpa using (xK ((aC e (B_ p)).1-qW))) hn;have c9:q 1=(aC e (B_ p)).1.im:=rfl;rw[c9];linarith[(I9.mp this).2]
    obtain ⟨L,hL,l0,g0⟩:=gJ e f
    have l1:(aC e ⟨(p 0:C)+(p 1:C)*qW,by simp[f]⟩).1.im=q 1:=by
     change _=(aC e (B_ p)).1.im;have hs:(B_ p).1=(p 0:C)+(p 1:C)*qW:=by change (p 0:C)+((if 0<p 1 then p 1 else 1:R):C)*qW=_;simp[R4 f]
     exact sE (fun u:H2=>(aC e u).1.im) (uQ hs.symm)
    rw[l1] at g0;have l2:0<q 1:=(aC e (B_ p)).2
    have l3:qR (t∘aB∘aC e∘B_) ((qA R t q).comp L) p:=
     (a7.differentiable (by simp) q).hasFDerivAt.comp p hL
    rw[l3.fderiv,sA];set v:=L (S_ i)
    have l4:v=v 0•S_ 0+v 1•S_ 1:=by ext j;fin_cases j<;>simp
    have g1:|v 0|<=q 1/p 1/\|v 1|<=q 1/p 1:=by
     have q2:v 0^2+v 1^2=(q 1/p 1)^2:=by
      rw[show v=L (S_ i) from rfl,l0]
      fin_cases i<;>(simp only[wM,yR,tX,A2,L0,tM,↓reduceIte,rM,rW,uW,vS,tZ,FS,wK,xE];linarith[g0])
     have g2:0<q 1/p 1:=E7 l2 f
     exact ⟨by nlinarith[U5 (v 0),rD (v 1),qO (v 0),g2],
               by nlinarith[U5 (v 1),rD (v 0),qO (v 1),g2]⟩
    have g3:∀ j:F2,|qA R t q (S_ j)|<=1/800:=fun j=>by
     have:qA R t q (S_ j)=F*qA R Q q (S_ j):=by dsimp[t];rw[D5 (a3.differentiable (by simp) q)];simp
     rw[this,rF,qU U];have D:=qG (f4 q j) U.le;have G:F*M_b<=1/800:=by dsimp[F];rw[uM,I1 (by positivity) (by norm_num)];linarith
     linarith
    rw[l4,zV,vD,vD,rH,rH];have l5:=tN (v 0*qA R t q (S_ 0)) (v 1*qA R t q (S_ 1));rw[rF,rF] at l5
    have q3:|v 0| * |qA R t q (S_ 0)|<=(q 1/p 1)*(1/800):=
     rO g1.1 (g3 0) (qO _) (by positivity)
    have q4:|v 1| * |qA R t q (S_ 1)|<=(q 1/p 1)*(1/800):=
     rO g1.2 (g3 1) (qO _) (by positivity)
    have c2:|v 0*qA R t q (S_ 0)+v 1*qA R t q (S_ 1)|<=
     (q 1/p 1)*(2/800):=by linarith
    calc
     p 1* |v 0*qA R t q (S_ 0)+v 1*qA R t q (S_ 1)|
     <= p 1*((q 1/p 1)*(2/800)):=qG c2 f.le
     _=q 1*(2/800):=by field_simp[f.ne']
     _<=1/50:=by linarith
  · rw[E.fderiv_eq];simp
 have g4:=nT;have b3:=kS
 have g5:∀ q:E2,∀ l:F2,|qA R t q (S_ l)|<=1/800:=fun q l=>by
  have hf:(fun r=>qA R t r (S_ l))=fun r=>F*qA R Q r (S_ l):=by ext r;dsimp[t];rw[D5 (a3.differentiable (by simp) r)];simp
  rw[rP hf q,rF,qU U];refine qE (qG (f4 q l) U.le) ?_;dsimp[F];rw[uM,I1 (by positivity) (by norm_num)];linarith
 have d0:∀ q:E2,∀ l m:F2,|qA R (fun r=>qA R t r (S_ l)) q (S_ m)|<=1/800:=fun q l m=>by
  have hf:(fun r=>qA R t r (S_ l))=fun r=>F*qA R Q r (S_ l):=by ext r;dsimp[t];rw[D5 (a3.differentiable (by simp) r)];simp
  have hd:rI R (fun r=>qA R Q r (S_ l)) q:=
   ((a3.fderiv_right (m:=T_) (by simp)).clm_apply sF).differentiable (by simp) q
  rw[hf,D5 hd];simp only[smul_apply,rH,rF,qU U];refine qE (qG (i9 q l m) U.le) ?_;dsimp[F];rw[uM,I1 (by positivity) (by norm_num)];linarith
 have g6:∀ q:E2,∀ l m n:F2,|qA R (fun s=>qA R (fun r=>qA R t r (S_ l)) s (S_ m)) q (S_ n)|<=1/800:=fun q l m n=>by
  have hf:(fun s=>qA R (fun r=>qA R t r (S_ l)) s (S_ m))=fun s=>F*qA R (fun r=>qA R Q r (S_ l)) s (S_ m):=by
   ext s;have l6:(fun r=>qA R t r (S_ l))=fun r=>F*qA R Q r (S_ l):=by ext r;dsimp[t];rw[D5 (a3.differentiable (by simp) r)];simp
   have hd:rI R (fun r=>qA R Q r (S_ l)) s:=
    ((a3.fderiv_right (m:=T_) (by simp)).clm_apply sF).differentiable (by simp) s
   rw[l6,D5 hd];simp
  have d4:rI R (fun s=>qA R (fun r=>qA R Q r (S_ l)) s (S_ m)) q:=
   ((((a3.fderiv_right (m:=T_) (by simp)).clm_apply sF).fderiv_right
    (m:=T_) (by simp)).clm_apply sF).differentiable (by simp) q
  rw[hf,D5 d4];simp only[smul_apply,rH,rF,qU U];refine qE (qG (j0 q l m n) U.le) ?_;dsimp[F];rw[uM,I1 (by positivity) (by norm_num)];linarith
 have e0:∀ p:E2,0<p 1->∀ i j:F2,p 1^2* |qA R (fun q=>qA R A q (S_ i)) p (S_ j)|<=1/50:=fun p f i j=>by
  rcases c1 p f with ⟨e,a4,E⟩ | E
  · set d:=aB∘aC e∘B_;have a5:=gI e
    have e1:(d p) 1<3/2:=by
     have hn:‖(aC e (B_ p)).1-qW‖<3/8:=
      qL a4 (by linarith[iG])
     have:=qV (by simpa using (xK ((aC e (B_ p)).1-qW))) hn;change (aC e (B_ p)).1.im<3/2;linarith[(I9.mp this).2]
    have e2:0<(d p) 1:=(aC e (B_ p)).2;obtain ⟨X,c3,_⟩:=g4 e p f;let y:F2->E2->R:=fun l q=>qA R t q (S_ l)
    have a0:∀ l,sS R T_ (y l):=fun l=>
     (a7.fderiv_right (m:=T_) (by simp)).clm_apply sF
    have a9:(fun r=>qA R A r (S_ i)) =ᶠ[nhds p] fun r=>∑ l:F2,qA R d r (S_ i) l*y l (d r):=by
     obtain ⟨O,a1,J,a2⟩:=xB.mp E
     filter_upwards [J.mem_nhds a2,aB.open_target.mem_nhds f] with r b0 b4
     have l7:A =ᶠ[nhds r] (t∘d):=xB.mpr ⟨O,a1,J,b0⟩
     rw[l7.fderiv_eq,b3 t d r (a7.differentiable (by simp) _)
      (a5.differentiableOn (by simp) r b4|>.differentiableAt
       (aB.open_target.mem_nhds b4)) i]
    rw[a9.fderiv_eq]
    have l8:∀ l,rI R (fun r=>qA R d r (S_ i) l) p:=fun l=>((EL.mp (((a5.contDiffAt (aB.open_target.mem_nhds f)).fderiv_right
      (m:=T_) (by simp)).clm_apply sU)) l).differentiableAt (by simp)
    have g7:rI R d p:=
     (a5.contDiffAt (aB.open_target.mem_nhds f)).differentiableAt (by simp)
    have l9:∀ l:F2,qR (fun r=>qA R d r (S_ i) l*y l (d r)) (y l (d p)•qA R (fun r=>qA R d r (S_ i) l) p+qA R d p (S_ i) l•qA R (y l∘d) p) p:=fun l=>by have D:=(l8 l).hasFDerivAt;have G:=((a0 l).differentiable (by simp) (d p)).hasFDerivAt.comp p g7.hasFDerivAt;refine (D.mul G).congr_fderiv ?_;ext j;simp[rH,G.fderiv];ring
    have g8:=HJ (u:=B8) fun l _=>l9 l
    have e3:qR (fun r=>∑ l:F2,qA R d r (S_ i) l*y l (d r)) _ p:=
     g8.congr_of_eventuallyEq (qQ fun r=>by simp[CA])
    rw[e3.fderiv]
    have g9:∀ l:F2,p 1^2* |y l (d p)*qA R (fun r=>qA R d r (S_ i) l) p (S_ j)+qA R d p (S_ i) l*qA R (y l∘d) p (S_ j)|<=1/100:=fun l=>by
     rw[b3 (y l) d p ((a0 l).differentiable (by simp) _) g7 j];have ha:|y l (d p)*qA R (fun r=>qA R d r (S_ i) l) p (S_ j)|<=(1/800)*(2*(d p) 1/p 1^2):=by rw[rF];exact rO (g5 (d p) l) (c3 i j l) (qO _) (by norm_num)
     have m0:|∑ m:F2,qA R d p (S_ j) m*qA R (y l) (d p) (S_ m)|<=2*((d p) 1/p 1)*(1/800):=by
      rw[sT]
      have hm:∀ m:F2,|qA R d p (S_ j) m*qA R (y l) (d p) (S_ m)|<=((d p) 1/p 1)*(1/800):=fun m=>by
       rw[rF];exact rO (X j m) (d0 (d p) l m) (qO _)
        (by positivity)
      linarith[tN (qA R d p (S_ j) 0*qA R (y l) (d p) (S_ 0)) (qA R d p (S_ j) 1*qA R (y l) (d p) (S_ 1)),hm 0,hm 1]
     have hb:|qA R d p (S_ i) l*∑ m:F2,qA R d p (S_ j) m*qA R (y l) (d p) (S_ m)|<=((d p) 1/p 1)*(2*((d p) 1/p 1)*(1/800)):=by rw[rF];exact rO (X i l) m0 (qO _) (by positivity)
     have c2:=qE (tN _ _) (X1 ha hb)
     calc
      p 1^2*_
      <= p 1^2*((1/800)*(2*(d p) 1/p 1^2)+
       ((d p) 1/p 1)*(2*((d p) 1/p 1)*(1/800))):=
       qG c2 (rD _)
      _=((d p) 1+(d p) 1^2)/400:=by field_simp[f.ne'];ring
      _<=1/100:=by nlinarith[e2,e1]
    simp only[sT,add_apply,smul_apply,rH];linarith[qG (tN (y 0 (d p)*qA R (fun r=>qA R d r (S_ i) 0) p (S_ j)+qA R d p (S_ i) 0*qA R (y 0∘d) p (S_ j)) (y 1 (d p)*qA R (fun r=>qA R d r (S_ i) 1) p (S_ j)+qA R d p (S_ i) 1*qA R (y 1∘d) p (S_ j))) (rD (p 1)),g9 0,g9 1]
  · have a9:(fun q=>qA R A q (S_ i)) =ᶠ[nhds p] 0:=by
     obtain ⟨O,a1,J,a2⟩:=xB.mp E
     filter_upwards [J.mem_nhds a2] with r b0
     have hr:A =ᶠ[nhds r] 0:=xB.mpr ⟨O,a1,J,b0⟩
     rw[hr.fderiv_eq];simp
    rw[a9.fderiv_eq];simp
 have m1:∀ p:E2,0<p 1->∀ i j k:F2,p 1^3* |qA R (fun r=>qA R (fun q=>qA R A q (S_ i)) r (S_ j)) p (S_ k)|<=1:=fun p f i j k=>by
  rcases c1 p f with ⟨e,a4,E⟩ | E
  · set d:=aB∘aC e∘B_;have a5:=gI e
    have e1:(d p) 1<3/2:=by
     have hn:‖(aC e (B_ p)).1-qW‖<3/8:=
      qL a4 (by linarith[iG])
     have:=qV (by simpa using (xK ((aC e (B_ p)).1-qW))) hn;change (aC e (B_ p)).1.im<3/2;linarith[(I9.mp this).2]
    have e2:0<(d p) 1:=(aC e (B_ p)).2;obtain ⟨X,c3,m2⟩:=g4 e p f;let y:F2->E2->R:=fun l q=>qA R t q (S_ l);let P2:F2->F2->E2->R:=fun l m q=>qA R (y l) q (S_ m)
    have a0:∀ l,sS R T_ (y l):=fun l=>
     (a7.fderiv_right (m:=T_) (by simp)).clm_apply sF
    have e4:∀ l m,sS R T_ (P2 l m):=fun l m=>
     ((a0 l).fderiv_right (m:=T_) (by simp)).clm_apply sF
    let g:F2->F2->E2->R:=fun a l r=>qA R d r (S_ a) l;let B:F2->F2->F2->E2->R:=fun a b l r=>qA R (g a l) r (S_ b)
    have b5:∀ a l r,0<r 1->yS R T_ (g a l) r:=fun a l r hr=>(EL.mp (((a5.contDiffAt (aB.open_target.mem_nhds hr)).fderiv_right
      (m:=T_) (by simp)).clm_apply sU)) l
    have h4:∀ a b l r,0<r 1->yS R T_ (B a b l) r:=fun a b l r hr=>
     (((b5 a l r hr).fderiv_right (m:=T_) (by simp)).clm_apply sU)
    have e5:(fun r=>qA R (fun q=>qA R A q (S_ i)) r (S_ j)) =ᶠ[nhds p] fun r=>(∑ l:F2,B i j l r*y l (d r))+∑ l:F2,∑ m:F2,(g i l r*g j m r)*P2 l m (d r):=by
     obtain ⟨O,a1,J,a2⟩:=xB.mp E
     filter_upwards [J.mem_nhds a2,aB.open_target.mem_nhds f] with r b0 b4
     have a9:(fun s=>qA R A s (S_ i)) =ᶠ[nhds r] fun s=>∑ l:F2,g i l s*y l (d s):=by
      filter_upwards [J.mem_nhds b0,aB.open_target.mem_nhds b4] with s e6 m3
      have hs:A =ᶠ[nhds s] (t∘d):=xB.mpr ⟨O,a1,J,e6⟩
      rw[hs.fderiv_eq,b3 t d s (a7.differentiable (by simp) _)
       ((a5.contDiffAt (aB.open_target.mem_nhds m3)).differentiableAt (by simp)) i]
     rw[a9.fderiv_eq]
     have h5:rI R d r:=
      (a5.contDiffAt (aB.open_target.mem_nhds b4)).differentiableAt (by simp)
     have m4:∀ l:F2,qR (fun s=>g i l s*y l (d s)) (y l (d r)•qA R (g i l) r+g i l r•qA R (y l∘d) r) r:=fun l=>by have D:=(b5 i l r b4).differentiableAt (by simp)|>.hasFDerivAt;have G:=((a0 l).differentiable (by simp) (d r)).hasFDerivAt.comp r h5.hasFDerivAt;refine (D.mul G).congr_fderiv ?_;ext a;simp[rH,G.fderiv];ring
     have e3:qR (fun s=>∑ l:F2,g i l s*y l (d s)) _ r:=
      (HJ (u:=B8) fun l _=>m4 l).congr_of_eventuallyEq (qQ fun s=>by simp[CA])
     rw[e3.fderiv];simp only[sum_apply,add_apply,smul_apply,rH,Finset.sum_add_distrib];congr 1
     · refine Q3 rfl fun l _=>by dsimp[B];ring
     · refine Q3 rfl fun l _=>?_;rw[b3 (y l) d r ((a0 l).differentiable (by simp) _) h5 j,HU];refine Q3 rfl fun m _=>by dsimp[g,P2];ring
    rw[e5.fderiv_eq]
    have b6:rI R d p:=
     (a5.contDiffAt (aB.open_target.mem_nhds f)).differentiableAt (by simp)
    have h6:∀ l:F2,|qA R (fun r=>B i j l r*y l (d r)) p (S_ k)|<=(6*(d p) 1+4*(d p) 1^2)/(800*p 1^3):=fun l=>by
     have D:=(h4 i j l p f).differentiableAt (by simp)|>.hasFDerivAt;have G:=((a0 l).differentiable (by simp) (d p)).hasFDerivAt.comp p b6.hasFDerivAt;have hm:qA R (fun r=>B i j l r*y l (d r)) p (S_ k)=qA R (B i j l) p (S_ k)*y l (d p)+B i j l p*qA R (y l∘d) p (S_ k):=by have hv:=rP (sE vE (D.mul G).fderiv) (S_ k);have m5:qA R (y l∘d) p (S_ k)=((qA R (y l) (d p)).comp (qA R d p)) (S_ k):=rP (sE vE G.fderiv) (S_ k);have e7:qA R (fun r=>B i j l r*y l (d r)) p (S_ k)=B i j l p*((qA R (y l) (d p)).comp (qA R d p)) (S_ k)+y l (d p)*qA R (B i j l) p (S_ k):=hv;rw[e7,<-m5];ring
     rw[hm,b3 (y l) d p ((a0 l).differentiable (by simp) _) b6 k];have ha:|qA R (B i j l) p (S_ k)*y l (d p)|<=(6*(d p) 1/p 1^3)*(1/800):=by rw[rF];exact rO (m2 i j k l) (g5 (d p) l) (qO _) (by positivity)
     have m6:|∑ m:F2,qA R d p (S_ k) m*P2 l m (d p)|<=2*((d p) 1/p 1)*(1/800):=by
      rw[sT];have h0:|qA R d p (S_ k) 0*P2 l 0 (d p)|<=((d p) 1/p 1)*(1/800):=by rw[rF];exact rO (X k 0) (d0 (d p) l 0) (qO _) (by positivity)
      have q5:|qA R d p (S_ k) 1*P2 l 1 (d p)|<=((d p) 1/p 1)*(1/800):=by rw[rF];exact rO (X k 1) (d0 (d p) l 1) (qO _) (by positivity)
      linarith[tN (qA R d p (S_ k) 0*P2 l 0 (d p)) (qA R d p (S_ k) 1*P2 l 1 (d p))]
     have hb:|B i j l p*∑ m:F2,qA R d p (S_ k) m*P2 l m (d p)|<=(2*(d p) 1/p 1^2)*(2*((d p) 1/p 1)*(1/800)):=by rw[rF];exact rO (c3 i j l) m6 (qO _) (by positivity)
     calc
      _<=(6*(d p) 1/p 1^3)*(1/800)+
       (2*(d p) 1/p 1^2)*(2*((d p) 1/p 1)*(1/800)):=
       qE (tN _ _) (X1 ha hb)
      _=(6*(d p) 1+4*(d p) 1^2)/(800*p 1^3):=by field_simp[f.ne'];ring
    have d1:∀ l m:F2,|qA R (fun r=>(g i l r*g j m r)*P2 l m (d r)) p (S_ k)|<=(4*(d p) 1^2+2*(d p) 1^3)/(800*p 1^3):=fun l m=>by
     have m7:=(b5 i l p f).differentiableAt (by simp)|>.hasFDerivAt;have m8:=(b5 j m p f).differentiableAt (by simp)|>.hasFDerivAt;have m9:=m7.mul m8;have h3:=((e4 l m).differentiable (by simp) (d p)).hasFDerivAt.comp p b6.hasFDerivAt;have hm:qA R (fun r=>(g i l r*g j m r)*P2 l m (d r)) p (S_ k)=(B i k l p*g j m p+g i l p*B j k m p)*P2 l m (d p)+(g i l p*g j m p)*qA R (P2 l m∘d) p (S_ k):=by have hv:=rP (sE vE (m9.mul h3).fderiv) (S_ k);have n0:qA R (P2 l m∘d) p (S_ k)=((qA R (P2 l m) (d p)).comp (qA R d p)) (S_ k):=rP (sE vE h3.fderiv) (S_ k);have e7:qA R (fun r=>(g i l r*g j m r)*P2 l m (d r)) p (S_ k)=(g i l p*g j m p)*((qA R (P2 l m) (d p)).comp (qA R d p)) (S_ k)+P2 l m (d p)*(g i l p*B j k m p+g j m p*B i k l p):=hv;rw[e7,<-n0];ring
     rw[hm,b3 (P2 l m) d p ((e4 l m).differentiable (by simp) _) b6 k]
     have n1:|B i k l p*g j m p+g i l p*B j k m p|<=4*(d p) 1^2/p 1^3:=by
      have u1:|B i k l p*g j m p|<=(2*(d p) 1/p 1^2)*((d p) 1/p 1):=by rw[rF];exact rO (c3 i k l) (X j m) (qO _) (by positivity)
      have u2:|g i l p*B j k m p|<=((d p) 1/p 1)*(2*(d p) 1/p 1^2):=by rw[rF];exact rO (X i l) (c3 j k m) (qO _) (by positivity)
      have g8:(2*(d p) 1/p 1^2)*((d p) 1/p 1)+((d p) 1/p 1)*(2*(d p) 1/p 1^2)=4*(d p) 1^2/p 1^3:=by field_simp[f.ne'];ring
      linarith[tN (B i k l p*g j m p) (g i l p*B j k m p)]
     have ha:|(B i k l p*g j m p+g i l p*B j k m p)*P2 l m (d p)|<=(4*(d p) 1^2/p 1^3)*(1/800):=by rw[rF];exact rO n1 (d0 (d p) l m) (qO _) (by positivity)
     have n2:|∑ s:F2,qA R d p (S_ k) s*qA R (P2 l m) (d p) (S_ s)|<=2*((d p) 1/p 1)*(1/800):=by
      rw[sT];have v0:|qA R d p (S_ k) 0*qA R (P2 l m) (d p) (S_ 0)|<=((d p) 1/p 1)*(1/800):=by rw[rF];exact rO (X k 0) (g6 (d p) l m 0) (qO _) (by positivity)
      have v1:|qA R d p (S_ k) 1*qA R (P2 l m) (d p) (S_ 1)|<=((d p) 1/p 1)*(1/800):=by rw[rF];exact rO (X k 1) (g6 (d p) l m 1) (qO _) (by positivity)
      linarith[tN (qA R d p (S_ k) 0*qA R (P2 l m) (d p) (S_ 0)) (qA R d p (S_ k) 1*qA R (P2 l m) (d p) (S_ 1))]
     have n3:|g i l p*g j m p|<=((d p) 1/p 1)^2:=by rw[rF,sq];exact rO (X i l) (X j m) (qO _) (by positivity)
     have hb:|(g i l p*g j m p)*∑ s:F2,qA R d p (S_ k) s*qA R (P2 l m) (d p) (S_ s)|<=((d p) 1/p 1)^2*(2*((d p) 1/p 1)*(1/800)):=by rw[rF];exact rO n3 n2 (qO _) (by positivity)
     calc
      _<=(4*(d p) 1^2/p 1^3)*(1/800)+
       ((d p) 1/p 1)^2*(2*((d p) 1/p 1)*(1/800)):=
       qE (tN _ _) (X1 ha hb)
      _=(4*(d p) 1^2+2*(d p) 1^3)/(800*p 1^3):=by field_simp[f.ne']
    have n4:∀ l,rI R (fun r=>B i j l r*y l (d r)) p:=fun l=>
     ((h4 i j l p f).differentiableAt (by simp)).mul
      (((a0 l).differentiable (by simp) _).comp p b6)
    have n5:∀ l m,rI R (fun r=>(g i l r*g j m r)*P2 l m (d r)) p:=
     fun l m=>(((b5 i l p f).differentiableAt (by simp)).mul
      ((b5 j m p f).differentiableAt (by simp))).mul
      (((e4 l m).differentiable (by simp) _).comp p b6)
    have n6:qA R (fun r=>(∑ l:F2,B i j l r*y l (d r))+∑ l:F2,∑ m:F2,(g i l r*g j m r)*P2 l m (d r)) p (S_ k)=(∑ l:F2,qA R (fun r=>B i j l r*y l (d r)) p (S_ k))+∑ l:F2,∑ m:F2,qA R (fun r=>(g i l r*g j m r)*P2 l m (d r)) p (S_ k):=by have D:=Z5 (u:=B8) fun l _=>(n4 l).hasFDerivAt;have G:=Z5 (u:=B8) fun l _=>Z5 (u:=B8) fun m _=>(n5 l m).hasFDerivAt;have hv:=rP (sE vE (D.add G).fderiv) (S_ k);simp only[add_apply,sum_apply] at hv;exact hv
    rw[n6]
    have c2:|(∑ l:F2,qA R (fun r=>B i j l r*y l (d r)) p (S_ k))+∑ l:F2,∑ m:F2,qA R (fun r=>(g i l r*g j m r)*P2 l m (d r)) p (S_ k)|<=2*((6*(d p) 1+4*(d p) 1^2)/(800*p 1^3))+4*((4*(d p) 1^2+2*(d p) 1^3)/(800*p 1^3)):=by
     refine qE (tN _ _) (X1 ?_ ?_)
     · refine qE (F1 _ _) ?_;rw[sT];linarith[h6 0,h6 1]
     · refine qE (F1 _ _) ?_;rw[sT]
       have s0:=qE (F1 _ _)
        (by rw[sT];linarith[d1 0 0,d1 0 1]:
            ∑ m:F2,|qA R (fun r=>(g i 0 r*g j m r)*P2 0 m (d r)) p
             (S_ k)|<=2*((4*(d p) 1^2+2*(d p) 1^3)/(800*p 1^3)))
       have s1:=qE (F1 _ _)
        (by rw[sT];linarith[d1 1 0,d1 1 1]:
            ∑ m:F2,|qA R (fun r=>(g i 1 r*g j m r)*P2 1 m (d r)) p
             (S_ k)|<=2*((4*(d p) 1^2+2*(d p) 1^3)/(800*p 1^3)))
       linarith
    calc
     p 1^3*_
     <= p 1^3*(2*((6*(d p) 1+4*(d p) 1^2)/(800*p 1^3))+
      4*((4*(d p) 1^2+2*(d p) 1^3)/(800*p 1^3))):=
      qG c2 (by positivity)
     _=(12*(d p) 1+24*(d p) 1^2+8*(d p) 1^3)/800:=by field_simp[f.ne'];ring
     _<=1:=by nlinarith[e2,e1,rD ((d p) 1)]
  · have e5:(fun r=>qA R (fun q=>qA R A q (S_ i)) r (S_ j)) =ᶠ[nhds p] 0:=by
     obtain ⟨O,a1,J,a2⟩:=xB.mp E
     filter_upwards [J.mem_nhds a2] with r b0
     have a9:(fun q=>qA R A q (S_ i)) =ᶠ[nhds r] 0:=by
      filter_upwards [J.mem_nhds b0] with s e6
      have hs:A =ᶠ[nhds s] 0:=xB.mpr ⟨O,a1,J,e6⟩
      rw[hs.fderiv_eq];simp
     rw[a9.fderiv_eq];simp
    rw[e5.fderiv_eq];simp
 obtain ⟨e8,_,_,e9,_,_,f0⟩:=gK;have N:∀ p∈bG,0<p 1:=fun p f=>qL e9 (f0 p f).2.1
 have f1:sH (fun p:E2=>pX (2*A p)*(p 1)^(-2:ℤ)) bG qP:=by
  refine iT (((Real.continuous_exp.comp_continuousOn (xO.mul (c7.mono N).continuousOn)).mul fun p f=>(P0 (qY 1).continuousAt (-2) (A8 (N p f).ne')).continuousWithinAt)) (C:=pX 1*e8^(-2:ℤ)) fun p f=>?_;rw[rF,qU (qF _)]
  have D:pX (2*A p)<=pX 1:=
   sI.mpr (by linarith[(c8 p (N p f)).2])
  have G:|(p 1)^(-2:ℤ)|<=e8^(-2:ℤ):=by simp only[zE,D9,abs_inv,qU (sV (N p f))];exact Y2 (sV e9) (by nlinarith[(f0 p f).2.1])
  exact rO D G (qO _) (qF _).le
 let Y:R:=∫ p in bG,pX (2*A p)*(p 1)^(-2:ℤ);have b1:0<bV:=iU
 have f2:bV<=Y:=xA gL f1 eU fun p f=>by
   have D:1<=pX (2*A p):=M5 (by linarith[(c8 p (N p f)).1]);have G:0<=(p 1)^(-2:ℤ):=by simp only[zE,D9];have _:=N p f;positivity
   simpa using qN D G
 have n7:Y<=pX (1/400)*bV:=by
  rw[bV,<-uT]
  exact xA f1 (gL.const_mul _) eU fun p f=>qN
     (sI.mpr (by linarith[(c8 p (N p f)).2]))
     (by simp only[zE,D9];have _:=N p f;positivity)
 let T:R:= -(1/2)*rG (Y/bV)
 have h7:-(1/800)<=T/\T<=0:=by
  have c9:1<=Y/bV:=(DA b1).mpr f2;have q6:0<=rG (Y/bV):=DE c9;have q7:rG (Y/bV)<=1/400:=by simpa[zQ] using yJ (qL uR c9) ((wN b1).mpr n7)
  dsimp[T];exact ⟨by linarith,by linarith⟩
 let o:E2->R:=fun p=>A p+T;have d2:∀ p:E2,0<p 1->|o p|<=1/400:=fun p f=>by obtain ⟨D,G⟩:=c8 p f;dsimp[o];rw[uG];exact ⟨by linarith[h7.1],by linarith[h7.2]⟩
 have h8:∀ p,qA R o p=qA R A p:=fun p=>fderiv_add_const T;have n8:(1/400:R)<=1/50:=by norm_num
 have h9:∫ p in bG,pX (2*o p)*(p 1)^(-2:ℤ)=bV:=by
  have c0:(fun p:E2=>pX (2*o p)*(p 1)^(-2:ℤ))=fun p=>pX (2*T)*(pX (2*A p)*(p 1)^(-2:ℤ)):=by ext p;dsimp[o];rw[EA,rC];ring
  rw[c0,uT]
  have n9:pX (2*T)=bV/Y:=by
   dsimp[T]
   rw[show 2*(-(1/2)*rG (Y/bV))= -rG (Y/bV) by ring,
    L4,vJ (E7 (qL b1 f2) b1),inv_div]
  rw[n9];change bV/Y*Y=bV;exact O7 bV (qL b1 f2).ne'
 have i0:sH (fun p:E2=>pX (o p)*(p 1)^(-2:ℤ)) bG qP:=by
  refine iT (((Real.continuous_exp.comp_continuousOn ((c7.mono N).continuousOn.add xO)).mul fun p f=>(P0 (qY 1).continuousAt (-2) (A8 (N p f).ne')).continuousWithinAt)) (C:=pX 1*e8^(-2:ℤ)) fun p f=>?_;rw[rF,qU (qF _)]
  refine rO (sI.mpr (by linarith[(uG.mp (d2 p (N p f))).2]))
   ?_ (qO _) (qF _).le
  simp only[zE,D9,abs_inv,qU (sV (N p f))];exact Y2 (sV e9) (by nlinarith[(f0 p f).2.1])
 let cL:R:=(∫ p in bG,pX (o p)*(p 1)^(-2:ℤ))/bV;have i1:∫ p in bG,pX (o p)*(p 1)^(-2:ℤ)=bV*cL:=by dsimp[cL];rw[mul_div_cancel₀ _ b1.ne']
 have o0:0<cL:=by
  refine E7 ?_ b1
  have o1:pX (-1)*bV<=∫ p in bG,pX (o p)*(p 1)^(-2:ℤ):=by
   rw[bV,<-uT]
   exact xA (gL.const_mul _) i0 eU fun p f=>qN
      (sI.mpr (by linarith[(uG.mp (d2 p (N p f))).1]))
      (by simp only[zE,D9];have _:=N p f;positivity)
  exact qL (by positivity) o1
 have o2:∃ H∈bG,o H≠0:=by
  let c4:E2:=![0,1];have i2:c4∈bG:=⟨aD,kR,by ext i;fin_cases i<;>rfl⟩;let b7:E2:=![0,1+(3/2)*bI]
  have i3:b7∈bG:=by
   have q8:0<1+(3/2)*bI:=by linarith[cZ]
   let a6:H2:=⟨((1+(3/2)*bI:R):C)*qW,by
    rw[uZ,tT,tU,vC,vP]
    linarith⟩
   have o3:‖a6.1-qW‖<=2*bI:=by
    have:a6.1-qW=(((3/2)*bI:R):C)*qW:=by dsimp[a6];push_cast;ring
    rw[this,IA,LJ,uW,BG,qI,
     qU (by have _:=cZ;positivity)];linarith[cZ]
   refine ⟨a6,(iH o3).1,?_⟩;ext i;fin_cases i
   · change a6.1.re=0;dsimp only[a6];rw[yD,tT,tU,vP,vC];ring
   · change a6.1.im=1+3/2*bI;dsimp only[a6];rw[uZ,tT,tU,vP,vC];ring
  have o4:o c4=F+T:=by dsimp[o];rw[(c6 c4 i2).self_of_nhds];simp[t,c4,i6]
  have o5:o b7=T:=by
   dsimp[o];rw[(c6 b7 i3).self_of_nhds,
    d3 b7 (by simp[b7];nlinarith[sV cZ]),xE]
  by_cases hc:T=0
  · exact ⟨c4,i2,by rw[o4,hc,wK];exact U.ne'⟩
  · exact ⟨b7,i3,by rw[o5];exact hc⟩
 have o6:cL<1:=nV o cL (fun p f=>((c7.contDiffAt (aB.open_target.mem_nhds (N p f))).continuousAt).add continuousAt_const) i0 (by
    have c0:(fun p:E2=>pX (2*o p)*(p 1)^(-2:ℤ))=fun p=>pX (2*T)*(pX (2*A p)*(p 1)^(-2:ℤ)):=by ext p;dsimp only[o];rw[EA,rC];ring
    rw[c0];exact f1.const_mul _)
  h9 i1 o2
 have b8:∀ i:F2,(fun q=>qA R o q (S_ i))=(fun q=>qA R A q (S_ i)):=fun i=>xT fun q=>sE (fun L:E2 →L[R] R=>L (S_ i)) (h8 q)
 have o7:∀ p:E2,0<p 1-> -((21/20:R)^2)<=pX (-2*o p)*(-1-p 1^2*(qA R (fun q=>qA R o q (S_ 0)) p (S_ 0)+qA R (fun q=>qA R o q (S_ 1)) p (S_ 1)))/\pX (-2*o p)*(-1-p 1^2*(qA R (fun q=>qA R o q (S_ 0)) p (S_ 0)+qA R (fun q=>qA R o q (S_ 1)) p (S_ 1)))<= -((19/20:R)^2):=fun p f=>by
  rw[b8 0,b8 1];have h0:=e0 p f 0 0;have D:=e0 p f 1 1;set f3:=p 1^2*(qA R (fun q=>qA R A q (S_ 0)) p (S_ 0)+qA R (fun q=>qA R A q (S_ 1)) p (S_ 1))
  have o8:|f3|<=1/25:=by
   have:|f3|<=p 1^2* |qA R (fun q=>qA R A q (S_ 0)) p (S_ 0)|+p 1^2* |qA R (fun q=>qA R A q (S_ 1)) p (S_ 1)|:=by dsimp[f3];rw[rF,qU (sV f),<-EA];exact qG (tN _ _) (rD _)
   linarith
  exact nU (d2 p f) o8
 have o9:∫ p in bG,(qA R (fun q=>qA R o q (S_ 0)) p (S_ 0)+qA R (fun q=>qA R o q (S_ 1)) p (S_ 1))=0:=by
  rw[<-nS a7 d3];refine vM eU fun p f=>?_;rw[b8 0,b8 1];obtain ⟨O,a1,J,a2⟩:=xB.mp (c6 p f)
  have i4:∀ i:F2,(fun q=>qA R A q (S_ i)) =ᶠ[nhds p] (fun q=>qA R t q (S_ i)):=fun i=>wC (J.mem_nhds a2) fun q hq=>sE (fun L:E2 →L[R] R=>L (S_ i)) (ED.fderiv_eq (xB.mpr ⟨O,a1,J,hq⟩))
  rw[(i4 0).fderiv_eq,(i4 1).fderiv_eq]
 exact ⟨o,cL,c7.add contDiffOn_const,fun e z=>sE (fun x=>x+T) (f7 e z),fun p f=>qE (d2 p f) n8,fun p f i=>(h8 p).symm▸k9 p f i,fun p f i j=>(b8 i).symm▸e0 p f i j,fun p f i j k=>(b8 i).symm▸m1 p f i j k,o7,h9,o9,o0,o6,i1⟩
def aM:E2->R:=tP kT
def cL:R:=tP (rK kT)
lemma cT:X0 R T_ aM {p:E2 | 0<p 1}/\(∀ a:aU,∀ z:H2,aM (aB (aC a z))=aM (aB z))/\(∀ p:E2,0<p 1->|aM p|<=1/50)/\(∀ p:E2,0<p 1->∀ i:F2,p 1* |qA R aM p (S_ i)|<=1/50)/\(∀ p:E2,0<p 1->∀ i j:F2,p 1^2* |qA R (fun q=>qA R aM q (S_ i)) p (S_ j)|<=1/50)/\(∀ p:E2,0<p 1->∀ i j k:F2,p 1^3* |qA R (fun r=>qA R (fun q=>qA R aM q (S_ i)) r (S_ j)) p (S_ k)|<=1)/\(∀ p:E2,0<p 1-> -((21/20:R)^2)<=pX (-2*aM p)*(-1-p 1^2*(qA R (fun q=>qA R aM q (S_ 0)) p (S_ 0)+qA R (fun q=>qA R aM q (S_ 1)) p (S_ 1)))/\pX (-2*aM p)*(-1-p 1^2*(qA R (fun q=>qA R aM q (S_ 0)) p (S_ 0)+qA R (fun q=>qA R aM q (S_ 1)) p (S_ 1)))<= -((19/20:R)^2))/\(∫ p in bG,pX (2*aM p)*(p 1)^(-2:ℤ)=bV)/\(∫ p in bG,(qA R (fun q=>qA R aM q (S_ 0)) p (S_ 0)+qA R (fun q=>qA R aM q (S_ 1)) p (S_ 1))=0)/\0<cL/\cL<1/\(∫ p in bG,pX (aM p)*(p 1)^(-2:ℤ)=bV*cL):=rK (rK kT)
lemma dX {p:E2} (a:0<p 1):yS R T_ aM p:=cT.1.contDiffAt (aB.open_target.mem_nhds a)
def dQ (p:E2):R:=pX (-2*aM p)*(-1-p 1^2*(qA R (fun q=>qA R aM q (S_ 0)) p (S_ 0)+qA R (fun q=>qA R aM q (S_ 1)) p (S_ 1)))
lemma lT {p:E2} (a:0<p 1):-((21/20:R)^2)<=dQ p/\dQ p<= -((19/20:R)^2):=cT.2.2.2.2.2.2.1 p a
def aK (p:E2):R:=aM p-rG (p 1)
lemma fG {p:E2} (a:0<p 1):yS R T_ aK p:=(dX a).sub ((Real.contDiffAt_log.mpr a.ne').comp p ((P2 1).contDiff.contDiffAt))
lemma fV {p:E2} (a:0<p 1):pX (2*aK p)=pX (2*aM p)/p 1^2:=by dsimp[aK];rw[FT,IY,show 2*rG (p 1)=rG (p 1^2) by rw[IZ];ring,vJ (sV a)]
def bE (p u v:E2):R:=pX (2*aK p)*(u 0*v 0+u 1*v 1)
lemma lU {U:Set E2} (c:∀ p∈U,0<p 1) (a b:F2):X0 R T_ (fun p=>bE p (S_ a) (S_ b)) U:=fun p d=>(((xV.contDiffAt.comp p (sU.mul (fG (c p d)))).mul sU)).contDiffWithinAt
lemma lV (γ:aU) {p:E2} (a:0<p 1) (u v:E2):
 let f:=aB∘aC γ∘B_
 bE (f p) (qA R f p u) (qA R f p v)=bE p u v:=by
 intro f;obtain ⟨L,h,b,c⟩:=gJ γ a
 have i:(⟨(p 0:C)+(p 1:C)*qW,by simpa using a⟩:H2)=
  B_ p:=by
  refine uQ ?_;change _=(p 0:C)+((if 0<p 1 then p 1 else 1:R):C)*qW;simp[R4 a]
 rw[i] at c;have d:(f p) 1=(aC γ (B_ p)).1.im:=rfl;have e:0<(f p) 1:=by rw[d];exact (aC γ (B_ p)).2
 have j:aM (f p)=aM p:=by dsimp[f];rw[cT.2.1 γ (B_ p),aB.right_inv a]
 rw[h.fderiv];have k:(L u) 0*(L v) 0+(L u) 1*(L v) 1=((f p) 1/p 1)^2*(u 0*v 0+u 1*v 1):=by have g:=c;rw[<-d] at g;rw[b u,b v,<-g];simp only[rM,rW];ring
 dsimp only[bE];rw[k,fV e,fV a,j];field_simp[a.ne',e.ne']
def gX:zN fA where
 val _:=bE
 symm _ _ u v _:=by dsimp[bE];ring
 add_left _ _ u₁ u₂ v _:=by dsimp[bE];ring
 smul_left _ _ c u v _:=by dsimp[bE];ring
 pos_def _ x u _ hu:=by
  dsimp[bE];refine J2 (qF _) ?_;have:u 0≠0\/u 1≠0:=by by_contra h;push Not at h;exact hu (by ext i;fin_cases i<;> [exact h.1;exact h.2])
  rcases this with h | h
  · nlinarith[U4 h,rD (u 1)]
  · nlinarith[U4 h,rD (u 0)]
 smooth _ a b:=lU (fun _ hp=>hp) a b
 compat _ _ p u v _ _:=by
  have hev:(aB∘B_) =ᶠ[nhds (aB p)] id:=by
   filter_upwards [aB.open_target.mem_nhds p.2] with q hq
   exact aB.right_inv hq
  change bE (aB p) u v=bE (aB p) (qA R (aB∘B_) (aB p) u) (qA R (aB∘B_) (aB p) v);have hid:qA R (id:E2->E2) (aB p)=tJ R _:=(uP _).fderiv;change bE (aB p) u v=bE (aB p) (qA R (aB∘B_) (aB p) u) (qA R (aB∘B_) (aB p) v);rw[hev.fderiv_eq,hid];rfl
def gM:zN lR where
 val _:=bE
 symm _ _ u v _:=by dsimp[bE];ring
 add_left _ _ u₁ u₂ v _:=by dsimp[bE];ring
 smul_left _ _ c u v _:=by dsimp[bE];ring
 pos_def i x u hx hu:=gX.pos_def () x u (iF i hx) hu
 smooth i a b:=lU (fun _ hp=>iF i hp) a b
 compat i j q u v hqi hqj:=by
  set p:=dD i q;have hpT:p∈(dD i).target:=(dD i).map_source hqi;have hp_pos:0<p 1:=iF i hpT;set z:=B_ p;have hzq:cA z=q:=by change (dD i).symm p=q;exact (dD i).left_inv hqi
  have hzp:=aB.right_inv hp_pos;obtain ⟨γ,O,hOo,hzO,_,hOeq⟩:=kQ z j (by rwa[hzq]);rw[hzp] at hzO
  have hev:((dD j)∘(dD i).symm) =ᶠ[nhds p]
   (aB∘aC γ∘B_):=by
   filter_upwards [hOo.mem_nhds hzO,(dD i).open_target.mem_nhds hpT] with r hrO _
   exact hOeq r hrO
  have hself:dD j q=(aB∘aC γ∘B_) p:=by rw[<-hzq];exact hOeq p hzO
  change bE p u v=bE (dD j q)
   (qA R (dD j∘(dD i).symm) p u)
   (qA R (dD j∘(dD i).symm) p v)
  rw[hev.fderiv_eq,hself,lV γ hp_pos u v]
lemma nW:IsRiemannianCover gX gM cA:=by
 refine ⟨nN,fun z _ j _ e=>?_⟩;obtain ⟨a,O,f,b,_,c⟩:=kQ z j e
 have d:((dD j)∘cA∘B_) =ᶠ[nhds (aB z)] (aB∘aC a∘B_):=by filter_upwards [f.mem_nhds b] with r g;exact c r g
 refine ⟨((gI a).contDiffAt (aB.open_target.mem_nhds z.2)).congr_of_eventuallyEq d,fun u v=>?_⟩;have h:dD j (cA z)=(aB∘aC a∘B_) (aB z):=by simpa[aB.left_inv trivial] using c (aB z) b
 change bE (aB z) u v=bE (dD j (cA z)) (qA R (dD j∘cA∘B_) (aB z) u) (qA R (dD j∘cA∘B_) (aB z) v);rw[d.fderiv_eq,h,lV a z.2 u v]
def bW (a:F2) (x:E2):R:=qA R aK x (S_ a)
lemma nX (a:F2) {x:E2} (b:0<x 1):yS R T_ (bW a) x:=
 ((fG b).fderiv_right (m:=T_) (by simp)).clm_apply sU
lemma jO (a:F2) {x:E2} (b:0<x 1):bW a x=qA R aM x (S_ a)-if a=1 then (x 1)⁻¹ else 0:=by
 have c:qR aM (qA R aM x) x:=
  ((dX b).differentiableAt (by simp)).hasFDerivAt
 have d:qR (fun y:E2=>rG (y 1)) ((x 1)⁻¹ •P2 1) x:=eD 1 (J1 b.ne');have e:qR aK (qA R aM x-(x 1)⁻¹ •P2 1) x:=c.sub d
 dsimp only[bW];rw[e.fderiv];fin_cases a<;>simp
lemma kU {M:Type}[xG M] {A:K7 2 M} (g:zN A) (i:A.Idx) (c:g.val i=bE) (x:E2):X2 g i x=pX (2*aK x)•(1:N7 (F2) (F2) R):=by ext a b;fin_cases a<;>fin_cases b<;>simp[X2,c,bE]
lemma nY {M:Type}[xG M] {A:K7 2 M} (g:zN A) (i:A.Idx) (a:g.val i=bE) (x:E2):(X2 g i x).det=pX (2*aK x)^2:=by rw[kU g i a x,Matrix.det_smul,Fintype.card_fin,AN,uW]
lemma iV {M:Type}[xG M] {A:K7 2 M} (g:zN A) (i:A.Idx) (a:g.val i=bE) (x:E2):rT ((X2 g i x).det)=pX (2*aK x):=by rw[nY g i a x,Q4 (qF _).le]
lemma nZ {M:Type}[xG M] {A:K7 2 M} (g:zN A) (i:A.Idx) (e:g.val i=bE) (x:E2):(X2 g i x)⁻¹=pX (-2*aK x)•(1:N7 (F2) (F2) R):=by
 set c:=X2 g i x;set d:=pX (-2*aK x)•(1:N7 (F2) (F2) R)
 have f:c*d=1:=by
  dsimp only[c,d];rw[kU g i e x];have h:pX (2*aK x)*pX (-2*aK x)=1:=by rw[<-rC];ring_nf;exact sM
  ext a b;fin_cases a<;>fin_cases b<;>
   simp only[A6,sT,BH,CB,rH,wM,yR,tX,L0,tM,↓reduceIte,uW,vS,J8,wK,xE]<;>exact h
 exact Matrix.inv_eq_right_inv f
lemma iI {M:Type}[xG M] {A:K7 2 M} (g:zN A) (i:A.Idx) (e:g.val i=bE) (c a b:F2) {x:E2} (f:0<x 1):partialMetric g i c a b x=if a=b then 2*pX (2*aK x)*bW c x else 0:=by
 dsimp only[partialMetric];rw[e];have d:qR (fun y=>pX (2*aK y)) ((pX (2*aK x)*2)•qA R aK x) x:=by have h:=((fG f).differentiableAt (by simp)).hasFDerivAt;have j:=h.const_mul 2;have k:=(rQ (2*aK x)).comp_hasFDerivAt (E:=E2) x j;exact k.congr_fderiv (rA fun v=>by simp only[smul_apply,rH];ring)
 have l:(fun y=>bE y (S_ 0) (S_ 0))=
  fun y=>pX (2*aK y):=by ext y;simp[bE]
 have m:(fun y=>bE y (S_ 1) (S_ 1))=
  fun y=>pX (2*aK y):=by ext y;simp[bE]
 have n:(fun y=>bE y (S_ 0) (S_ 1))=fun _=>0:=by ext y;simp[bE]
 have o:(fun y=>bE y (S_ 1) (S_ 0))=fun _=>0:=by ext y;simp[bE]
 fin_cases a<;>fin_cases b
 · change qA R (fun y=>bE y (S_ 0) (S_ 0)) x (S_ c)=_;rw[l,d.fderiv];simp only[smul_apply,rH,bW,↓reduceIte];ring
 · change qA R (fun y=>bE y (S_ 0) (S_ 1)) x (S_ c)=_;rw[n];simp
 · change qA R (fun y=>bE y (S_ 1) (S_ 0)) x (S_ c)=_;rw[o];simp
 · change qA R (fun y=>bE y (S_ 1) (S_ 1)) x (S_ c)=_;rw[m,d.fderiv];simp only[smul_apply,rH,bW,↓reduceIte];ring
def eR (k a b:F2) (x:E2):R:=if a=b then if a=k then bW k x else -bW k x else bW (1-k) x
lemma fH {M:Type}[xG M] {A:K7 2 M} (g:zN A) (i:A.Idx) (c:g.val i=bE) (k a b:F2) {x:E2} (d:0<x 1):L1 g i k a b x=eR k a b x:=by
 dsimp only[L1];rw[sT,nZ g i c x,iI g i c a b 0 d,iI g i c b a 0 d,iI g i c 0 a b d,iI g i c a b 1 d,iI g i c b a 1 d,iI g i c 1 a b d];have e:pX (-2*aK x)*pX (2*aK x)=1:=by rw[<-rC];ring_nf;exact sM
 fin_cases k<;>fin_cases a<;>fin_cases b<;>
  (simp only[eR,BH,CB,rH,wM,yR,tX,L0,tM,↓reduceIte,show (1:F2)-0=1 from rfl,show (1:F2)-1=0 from rfl];first
   | linear_combination (bW 0 x)*e
   | linear_combination -(bW 0 x)*e
   | linear_combination (bW 1 x)*e
   | linear_combination -(bW 1 x)*e)
lemma oA {M:Type}[xG M] {A:K7 2 M} (g:zN A) (i:A.Idx) (e:g.val i=bE) {x:E2} (d:0<x 1) (u v:E2):JF g i x u v=dQ x*(g.val i x u u*g.val i x v v-g.val i x u v^2):=by
 have o:∀ k a b:F2,∀ c:F2,qA R (L1 g i k a b) x (S_ c)=qA R (eR k a b) x (S_ c):=fun k a b c=>by
  have z:L1 g i k a b =ᶠ[nhds x] eR k a b:=by
   filter_upwards [aB.open_target.mem_nhds d] with y f
   exact fH g i e k a b f
  rw[z.fderiv_eq]
 have W:qA R (bW 1) x (S_ 0)=qA R (bW 0) x (S_ 1):=by
  have B:=(fG d).isSymmSndFDerivAt (n:=(T_:WithTop ℕ∞))
   (by rw[minSmoothness_of_isRCLikeNormedField];exact D7.mpr (IB:(2:ℕ∞)<=⊤))
  have t:∀ a b:F2,qA R (bW a) x (S_ b)=qA R (qA R aK) x (S_ b) (S_ a):=fun a b=>by
   have D:rI R (qA R aK) x:=
    ((fG d).fderiv_right (m:=T_) (by simp)).differentiableAt (by simp)
   have E:=CC x (vK R R (pY a (1:R)):(E2 →L[R] R) →L[R] R).hasFDerivAt D.hasFDerivAt;exact rP (sE vE E.fderiv) (S_ b)
  rw[t 1 0,t 0 1];exact B.eq (S_ 0) (S_ 1)
 set L:=qA R (bW 0) x (S_ 0)+qA R (bW 1) x (S_ 1);have F:∀ a c:F2,qA R (fun y=> -bW a y) x (S_ c)= -qA R (bW a) x (S_ c):=fun a c=>by have:=(((nX a d).differentiableAt (by simp)).hasFDerivAt.neg).fderiv;exact rP (sE vE this) (S_ c)
 have G:∀ k c a b:F2,JG g i k c a b x=if k=c\/a=b then 0 else (if k=0 then (1:R) else -1)*(if a=0 then -L else L):=fun k c a b=>by
  dsimp only[JG];rw[o k b c a,o k a c b,sT,fH g i e k a 0 d,fH g i e 0 b c d,fH g i e k b 0 d,fH g i e 0 a c d,fH g i e k a 1 d,fH g i e 1 b c d,fH g i e k b 1 d,fH g i e 1 a c d]
  have H:∀ p q r s:F2,qA R (eR p q r) x (S_ s)=if q=r then (if q=p then qA R (bW p) x (S_ s) else -qA R (bW p) x (S_ s)) else qA R (bW (1-p)) x (S_ s):=fun p q r s=>by
   by_cases j:q=r
   · subst j
     by_cases l:q=p
     · subst l;have h:eR q q q=bW q:=xT fun y=>by simp[eR]
       rw[h,R4 rfl,R4 rfl]
     · have h:eR p q q=fun y=> -bW p y:=
        xT fun y=>by simp[eR,l]
       rw[h,R4 rfl,HB l];exact F p s
   · have h:eR p q r=bW (1-p):=xT fun y=>by simp[eR,j]
     rw[h,HB j]
  fin_cases k<;>fin_cases c<;>fin_cases a<;>fin_cases b<;>
   (simp only[H,eR,wM,yR,tX,show (1:F2)-0=1 from rfl,show (1:F2)-1=0 from rfl];norm_num<;>linarith)
 have J:-L=pX (2*aK x)*dQ x:=by
  have K:bW 0 =ᶠ[nhds x] fun y=>qA R aM y (S_ 0):=by
   filter_upwards [aB.open_target.mem_nhds d] with y f
   simpa using jO 0 f
  have N:bW 1 =ᶠ[nhds x] fun y=>qA R aM y (S_ 1)-(y 1)⁻¹:=by
   filter_upwards [aB.open_target.mem_nhds d] with y f
   simpa using jO 1 f
  have O:rI R (fun y=>qA R aM y (S_ 1)) x:=
   (((dX d).fderiv_right (m:=T_) (by simp)).clm_apply
    sU).differentiableAt (by simp)
  have P:qR (fun y:E2=>(y 1)⁻¹) ((-(x 1^2)⁻¹)•P2 1) x:=(IC d.ne').comp_hasFDerivAt x (P2 1).hasFDerivAt;have Q:qA R (bW 1) x (S_ 1)=qA R (fun y=>qA R aM y (S_ 1)) x (S_ 1)+(x 1^2)⁻¹:=by have S:qR (fun y:E2=>qA R aM y (S_ 1)-(y 1)⁻¹) _ x:=O.hasFDerivAt.sub P;rw[N.fderiv_eq,S.fderiv];simp
  have T:qA R (bW 0) x (S_ 0)=qA R (fun y=>qA R aM y (S_ 0)) x (S_ 0):=by rw[K.fderiv_eq]
  dsimp only[L,dQ];rw[T,Q,fV d];have U:pX (2*aM x)*pX (-2*aM x)=1:=by rw[<-rC];ring_nf;exact sM
  set w:=qA R (fun q=>qA R aM q (S_ 0)) x (S_ 0)+qA R (fun q=>qA R aM q (S_ 1)) x (S_ 1);have V:x 1^2≠0:=(sV d).ne'
  rw[show qA R (fun q=>qA R aM q (S_ 0)) x (S_ 0)+(qA R (fun q=>qA R aM q (S_ 1)) x (S_ 1)+(x 1^2)⁻¹)=
   w+(x 1^2)⁻¹ by dsimp[w];ring]
  rw[xH,tO (pX (2*aM x)) (x 1^2)⁻¹,uL,<-uL (pX (2*aM x)),U,yM];field_simp[V];ring
 dsimp only[JF];simp only[sT,G,kU g i e x,BH,CB,rH,tX,L0,tM,or_self,or_true,true_or,↓reduceIte,e,bE];linear_combination (pX (2*aK x)*(u 0*v 1-u 1*v 0)^2)*J
lemma oB:HasNegSectionalCurvature gM:=fun j x a u v b=>by
 rw[oA gM j rfl (iF j a) u v]
 exact mul_neg_of_neg_of_pos (qV (lT (iF j a)).2
  (by norm_num)) b
def fN (y:E2):CZ:=if 0<y 1 then qX (pX (2*aK y)) else 0
lemma pT:vI fN:=by
 have c:J9 {y:E2 | 0<y 1}:=aB.open_target;have f:tG (fun y:E2=>pX (2*aK y)) {y:E2 | 0<y 1}:=fun y a=>(sC.continuousAt.comp (continuousAt_const.mul (fG a).continuousAt)).continuousWithinAt
 have g:vI (fun y:E2=>if 0<y 1 then pX (2*aK y) else 0):=by
  refine measurable_of_isOpen fun V h=>?_;have d:rV ({y:E2 | 0<y 1}∩(fun y=>pX (2*aK y)) ⁻¹' V):=(f.isOpen_inter_preimage c h).measurableSet
  by_cases e:(0:R)∈V
  · have b:(fun y:E2=>if 0<y 1 then pX (2*aK y) else 0) ⁻¹' V=({y:E2 | 0<y 1}∩(fun y=>pX (2*aK y)) ⁻¹' V)∪{y:E2 | 0<y 1}ᶜ:=by
     ext y;by_cases a:0<y 1<;>simp[a,e]
    rw[b];exact d.union c.measurableSet.compl
  · have b:(fun y:E2=>if 0<y 1 then pX (2*aK y) else 0) ⁻¹' V={y:E2 | 0<y 1}∩(fun y=>pX (2*aK y)) ⁻¹' V:=by
     ext y;by_cases a:0<y 1<;>simp[a,e]
    rw[b];exact d
 have b:fN=fun y=>qX (if 0<y 1 then pX (2*aK y) else 0):=by ext y;by_cases a:0<y 1<;>simp[fN,a]
 rw[b];exact F5.comp g
def cR:Measure H2:=(qP.withDensity fN).comap aB
lemma dY:IL aB:=by
 refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
 · refine wV fun i=>?_;fin_cases i
   · exact N3.comp sL
   · exact A4.comp sL
 · intro f g h;exact uQ (X7 (rP h 0) (rP h 1))
 · intro U a
   have b:aB '' U={p:E2 | 0<p 1}∩B_ ⁻¹' U:=by
    ext p;constructor
    · rintro ⟨z,c,rfl⟩;exact ⟨z.2,by simpa[aB.left_inv trivial] using c⟩
    · rintro ⟨d,e⟩;exact ⟨B_ p,e,aB.right_inv d⟩
   rw[b];exact aB.continuousOn_invFun.isOpen_inter_preimage aB.open_target a
lemma gN:MeasurableEmbedding aB:=dY.measurableEmbedding
lemma jP:IsRiemannianVolume gX cR:=fun _ E a _=>by have b:rV (aB '' E):=gN.measurableSet_image.mpr a;dsimp only[cR];rw[EE _ gN.injective (fun S c=>gN.measurableSet_image.mpr c) _ a,withDensity_apply _ b];refine yN b fun y d=>?_;obtain ⟨z,_,rfl⟩:=d;have e:0<aB z 1:=z.2;rw[fN,R4 e,iV gX _ rfl]
def bM (b:H2) (a:R):E2:=pX (-aK (aB b))• ![qD a,qC a]
lemma oC (a:H2):qJ (bM a):=by
 have c:qJ (fun b:R=>(![qD b,qC b]:E2)):=
  wV fun i=>by fin_cases i<;> [exact Z6;exact Z7]
 exact (qB (y:=pX (-aK (aB a)))).smul c
lemma gO (a:H2) (b:R):bM a b∈A9 gX () a:=by
 change bE (aB a) (bM a b) (bM a b)=1;simp only[bE,bM,uX,rH,rM,rW];have c:pX (2*aK (aB a))*pX (-aK (aB a))^2=1:=by rw[sq,<-uL,<-rC,<-rC];ring_nf;exact sM
 have d:=sG b;linear_combination c+pX (2*aK (aB a))*pX (-aK (aB a))^2*d
lemma jQ (f:H2):EK (bM f) (Ico 0 (2*qZ)):=by
 intro a b c d g;have h:pX (-aK (aB f))≠0:=(qF _).ne'
 have j:qD a=qD c:=
  uD h (by simpa[bM] using rP g 0)
 have k:qC a=qC c:=
  uD h (by simpa[bM] using rP g 1)
 have i:G0 ((a:C)*qW)=G0 ((c:C)*qW):=by rw[G3,G3,<-zJ,<-zK,<-zJ,<-zK,j,k]
 rw[E9] at i;obtain ⟨n,l⟩:=i;have m:=sE AM l;have e:a=c+(n:R)*(2*qZ):=by simpa[uL] using m
 have o:n=0:=by
  by_contra p;have s:=K5;rcases AX p with q | r
  · have:(n:R)<= -1:=by exact_mod_cast Int.le_sub_one_of_lt q
    nlinarith[b.1,b.2,d.1,d.2]
  · have:(1:R)<=(n:R):=by exact_mod_cast r
    nlinarith[b.1,b.2,d.1,d.2]
 rw[o] at e;norm_num at e;exact e
lemma iW (d:H2) {v:E2} (k:v∈A9 gX () d):∃ b∈Ico (0:R) (2*qZ),bM d b=v:=by
 set s:=pX (aK (aB d));let a:C:=((s*v 0:R):C)+((s*v 1:R):C)*qW
 have e:‖a‖=1:=by
  have p:pX (2*aK (aB d))*(v 0^2+v 1^2)=1:=by have:bE (aB d) v v=1:=k;dsimp[bE] at this;linarith
  have l:uY a=1:=by
   simp only[a,tR,B6,wQ,tT,tU,yD,uZ,vP,vC,vS,uW,wK,xE];have q:s^2=pX (2*aK (aB d)):=by dsimp[s];rw[sq,<-rC];ring_nf
   nlinarith
  rw[<-Real.sqrt_eq_one.mpr l];rfl
 set c:=yX a;have f:qD c=s*v 0:=by have h:=I7 a;rw[e,yM] at h;simpa[c,a] using h
 have g:qC c=s*v 1:=by have h:=I8 a;rw[e,yM] at h;simpa[c,a] using h
 have r:-qZ<c:=DJ a;have t:c<=qZ:=FJ a;let b:R:=if 0<=c then c else c+2*qZ
 have m:b∈Ico (0:R) (2*qZ):=by
  dsimp[b];split_ifs with h
  · exact ⟨h,by linarith[K5]⟩
  · exact ⟨by linarith,by linarith⟩
 have n:qD b=s*v 0:=by
  dsimp[b];split_ifs with h;· exact f
  · rw[EF];exact f
 have o:qC b=s*v 1:=by
  dsimp[b];split_ifs with h;· exact g
  · rw[EG];exact g
 refine ⟨b,m,?_⟩;have j:pX (-aK (aB d))*s=1:=by dsimp[s];rw[<-rC,E0,sM]
 ext i;fin_cases i
 · dsimp[bM];rw[n,<-uL,j,yM]
 · dsimp[bM];rw[o,<-uL,j,yM]
lemma oD (b:H2) (E:Set E2) (y:rV E):EM gX () b E=qP {a:R | a∈Ico (0:R) (2*qZ)/\bM b a∈E}:=by
 set g:=aB b;set c:=pX (-aK g);have A:0<c:=qF _;set h:Set R:={a:R | a∈Ico (0:R) (2*qZ)/\bM b a∈E};have p:rV h:=wF.inter (y.preimage (oC b).measurable);let P:E2->E2:=fun q=>(q 0)•bM b (q 1)
 let d:E2->E2 →L[R] E2:=fun q=>(P2 0).smulRight (bM b (q 1))+(P2 1).smulRight
   ((q 0*c)• ![-qC (q 1),qD (q 1)])
 have B:∀ q:E2,qR P (d q) q:=fun q=>by
  change qR P (T6 fun i=>(pZ i).comp (d q)) q;refine P7.mpr fun i=>?_;have s:=(P2 0).hasFDerivAt (x:=q);have j:=(P2 1).hasFDerivAt (x:=q);fin_cases i
  · have D:=(wA (q 1)).comp_hasFDerivAt q j;have m:=s.mul (D.const_mul c);exact m.congr_fderiv (rA fun v=>by simp[d,bM,c,g];ring)
  · have F:=(wY (q 1)).comp_hasFDerivAt q j;have m:=s.mul (F.const_mul c);exact m.congr_fderiv (rA fun v=>by simp[d,bM,c,g];ring)
 have G:∀ q:E2,I5 (d q).toLinearMap=c^2*q 0:=fun q=>by
  rw[<-tY,uB];have H:d q (S_ 0) 0=c*qD (q 1):=by simp[d,bM,c,g]
  have J:d q (S_ 1) 0= -(q 0*c*qC (q 1)):=by simp[d,c]
  have K:d q (S_ 0) 1=c*qC (q 1):=by simp[d,bM,c,g]
  have L:d q (S_ 1) 1=q 0*c*qD (q 1):=by simp[d,c]
  simp only[uI,wW,H,J,K,L];linear_combination (c^2*q 0)*sG (q 1)
 let e:R×R≃ᵐE2:=(O0 (α:=R)).symm;have N:zU e (qP.prod qP) qP:=(K8 R).symm;let S:Set E2:=e '' (Ioc (0:R) 1×ˢh);have n:rV S:=e.measurableEmbedding.measurableSet_image.mpr (xJ.prod p)
 have O:EK P S:=by
  rintro _ ⟨⟨r₁,θ₁⟩,⟨hr₁,hθ₁⟩,rfl⟩ _ ⟨⟨r₂,θ₂⟩,⟨hr₂,hθ₂⟩,rfl⟩ heq;have Q:∀ r a,bE g (r•bM b a) (r•bM b a)=r^2:=fun r a=>by have u:bE g (bM b a) (bM b a)=1:=gO b a;dsimp[bE] at u⊢;linear_combination r^2*u
  have a9:r₁^2=r₂^2:=by have:=sE (fun w=>bE g w w) heq;simpa[P,e,Q] using this
  have T:r₁=r₂:=by nlinarith[hr₁.1,hr₂.1]
  subst T
  have U:bM b θ₁=bM b θ₂:=
   smul_right_injective E2 hr₁.1.ne' (by simpa[P,e] using heq)
  exact sE (fun t=>e (r₁,t)) (jQ b hθ₁.1 hθ₂.1 U)
 have V:P '' S={w:E2 | ∃ t∈Ioc (0:R) 1,∃ v∈E∩A9 gX () b,w=t•v}:=by
  ext w;constructor
  · rintro ⟨_,⟨⟨r,a⟩,⟨k,W⟩,rfl⟩,rfl⟩;exact ⟨r,k,bM b a,⟨W.2,gO b a⟩,rfl⟩
  · rintro ⟨t,X,v,⟨Y,Z⟩,rfl⟩;obtain ⟨a,a0,rfl⟩:=iW b Z;exact ⟨e (t,a),⟨(t,a),⟨X,a0,Y⟩,rfl⟩,rfl⟩
 have a1:qP (P '' S)=qX (c^2/2)*qP h:=by
  have j:=rY qP n (fun q _=>(B q).hasFDerivWithinAt) O (fun _=>(1:CZ));simp only[X3,uW] at j;rw[j];have a2:∫⁻ q in S,qX |(d q).toLinearMap.det| ∂qP=∫⁻ q in S,qX (c^2*q 0)∂qP:=by refine yN n fun q hq=>?_;obtain ⟨⟨r,a⟩,⟨k,_⟩,rfl⟩:=hq;have a3:e (r,a) 0=r:=rfl;rw[G,a3,qU (J2 (sV A) k.1)]
  rw[a2]
  have a4:∫⁻ q in S,qX (c^2*q 0)∂qP=∫⁻ z in Ioc (0:R) 1×ˢh,qX (c^2*z.1)∂(qP.prod qP):=by
   rw[<-lintegral_indicator n,<-N.lintegral_comp_emb e.measurableEmbedding,<-lintegral_indicator (xJ.prod p)];congr 1;ext ⟨r,a⟩
   by_cases l:(r,a)∈Ioc (0:R) 1×ˢh
   · have o:e (r,a)∈S:=⟨(r,a),l,rfl⟩;rw[vN o,vN l];rfl
   · have o:e (r,a)∉S:=fun⟨w,hw,hwe⟩=>l (e.injective hwe▸hw);simp[l,o]
  rw[a4,<-vL,lintegral_prod _
   (by fun_prop:vI fun z:R×R=>qX (c^2*z.1)).aemeasurable]
  simp only[lintegral_const,O1];rw[lintegral_mul_const _ (by fun_prop)]
  have a5:∫⁻ r in Ioc (0:R) 1,qX (c^2*r)∂qP=qX (c^2/2):=by
   have a6:sH (fun r:R=>c^2*r) (Ioc 0 1) qP:=((qB.mul continuous_id').continuousOn.integrableOn_compact xI).mono_set Z8;rw[<-wH a6 (sN xJ fun r k=>uN (rD c) k.1.le),<-wB tI]
   have a7:=qM (f:=fun r:R=>c^2*r^2/2) (f':=fun r:R=>c^2*r) (fun r _=>by
     have:=((hasDerivAt_pow 2 r).const_mul (c^2)).div_const 2
     exact this.congr_deriv (by ring))
    ((qB.mul qS).intervalIntegrable 0 1)
   rw[a7];congr 1;ring
  rw[a5]
 dsimp only[EM]
 rw[<-V,a1,iV gX () rfl,<-uL,
  <-wT (by positivity)]
 have a8:(2:ℕ)*pX (2*aK g)*(c^2/2)=1:=by
  push_cast;dsimp[c];have:pX (2*aK g)*pX (-aK g)^2=1:=by rw[sq,<-uL,<-rC,<-rC];ring_nf;exact sM
  linarith
 change qX ((2:ℕ)*pX (2*aK g)*(c^2/2))*qP h=_;rw[a8,KI,yM]
abbrev E3:=F3->R
lemma kV {g:R->R} {A L T:R} (i:0<=T) (_:0<=A) (r:0<L) (hgc:tG g (Icc 0 T)) (hle:∀ t∈Icc 0 T,g t<=A+L*∫ s in (0:R)..t,g s):∀ t∈Icc 0 T,g t<=A*pX (L*t):=by
 intro t f
 suffices ∀ d:R,0<d->g t<=(A+d)*pX (L*t) by
  by_contra v;push Not at v;set j:=(g t-A*pX (L*t))/(2*pX (L*t));have h:=this j (E7 (by linarith) (by positivity));have:j*pX (L*t)=(g t-A*pX (L*t))/2:=by dsimp[j];field_simp[(qF (L*t)).ne']
  linarith
 intro d K;let I:R->R:=fun u=>∫ s in (0:R)..u,g s;let e:R->R:=fun u=>(A+d+L*I u)*pX (-L*u);have n:∀ a∈Icc 0 T,∀ b∈Icc 0 T,sZ g qP a b:=fun a w b x=>(hgc.mono (yK w x)).intervalIntegrable;have y:∀ u∈Ioo 0 T,qH I (g u) u:=fun u c=>by have o:Icc 0 T∈nhds u:=FU c.1 c.2;exact tK (n 0 ⟨tE,i⟩ u ⟨c.1.le,c.2.le⟩) ⟨Icc 0 T,o,hgc.aestronglyMeasurable FV⟩ (hgc.continuousAt o)
 have z:tG I (Icc 0 T):=by have k:=E8 (n 0 ⟨tE,i⟩ T ⟨i,tE⟩) left_mem_uIcc;rwa[L9 i] at k
 have B:tG e (Icc 0 T):=(xO.add (xO.mul z)).mul (sC.comp (qB.mul qS)).continuousOn
 have p:∀ u∈Ioo 0 t,qH e ((L*(g u-(A+d+L*I u)))*pX (-L*u)) u:=fun u c=>by
  have D:u∈Ioo 0 T:=⟨c.1,qL c.2 f.2⟩;have E:=((y u D).const_mul L).const_add (A+d);have F:qH (fun s:R=> -L*s) (-L) u:=by simpa using (rZ u).const_mul (-L)
  have G:=(rQ (-L*u)).comp u F
  exact (E.mul G).congr_deriv
   (by dsimp only[I,uE];rw[show -L*u= -(L*u) by ring];ring)
 have q:e t<=e 0:=by
  rcases yG f.1 with rfl | l
  · exact tE
  · exact wL (yI 0 t) (B.mono (I2 f.2))
     (fun u c=>(p u (by simpa[AG] using c)).differentiableAt.differentiableWithinAt)
     (fun u c=>by
      have m:u∈Ioo 0 t:=by simpa[AG] using c
      rw[(p u m).deriv]
      exact B0 (K1 r.le
        (by linarith[hle u ⟨m.1.le,qE m.2.le f.2⟩]))
       (qF _).le)
     ⟨tE,l.le⟩ ⟨l.le,tE⟩ l.le
 have H:e 0=A+d:=by simp[e,I]
 rw[H] at q;have J:=qN q (qF (L*t)).le;have k:e t*pX (L*t)=A+d+L*I t:=by dsimp[e];rw[uL,<-rC,show -L*t+L*t=0 by ring,sM,uW]
 rw[k] at J;linarith[hle t f]
lemma gP {G:Type*}[L7 G][BL R G][CompleteSpace G] {F₁ F₂:R->G->G} {γ₁ γ₂:R->G} {L ε T:R} (n:0<L) (B:0<=ε) (_:0<=T) (hc₁:qJ γ₁) (o:qJ γ₂) (hd₁:∀ t,qH γ₁ (F₁ t (γ₁ t)) t) (hd₂:∀ t,qH γ₂ (F₂ t (γ₂ t)) t) (hcF₁:qJ fun t=>F₁ t (γ₁ t)) (hcF₂:qJ fun t=>F₂ t (γ₂ t)) (hlip:∀ t,|t|<=T->∀ x y,‖F₁ t x-F₁ t y‖<=L*‖x-y‖) (herr:∀ t,|t|<=T->‖F₁ t (γ₂ t)-F₂ t (γ₂ t)‖<=ε) {t:R} (f:|t|<=T):‖γ₁ t-γ₂ t‖<=(‖γ₁ 0-γ₂ 0‖+ε* |t|)*pX (L* |t|):=by
 have h:∀ a:R,a=1\/a= -1->∀ b:R,0<=b->b<=T->‖γ₁ (a*b)-γ₂ (a*b)‖<=(‖γ₁ 0-γ₂ 0‖+ε*b)*pX (L*b):=by
  intro a p b i D
  have j:|a|=1:=by rcases p with rfl | rfl<;>norm_num
  let u:R->G:=fun s=>γ₁ (a*s)-γ₂ (a*s);let g:R->R:=fun s=>‖u s‖;have d:qJ g:=N0.comp ((hc₁.comp (qB.mul qS)).sub (o.comp (qB.mul qS)))
  suffices hgoal:g b<=(g 0+ε*b)*pX (L*b) by simpa[g,u] using hgoal
  refine kV i (by positivity) n d.continuousOn (fun s e=>?_)
   b ⟨i,tE⟩
  have v:∀ r,qH u (a•(F₁ (a*r) (γ₁ (a*r))-F₂ (a*r) (γ₂ (a*r)))) r:=fun r=>by
    have k:qH (fun q:R=>a*q) a r:=by simpa using (rZ r).const_mul a
    exact (((hd₁ (a*r)).scomp r k).sub ((hd₂ (a*r)).scomp r k)).congr_deriv
     (by rw[smul_sub])
  have w:=qM (fun r _=>v r) ((qB.smul ((hcF₁.comp (qB.mul qS)).sub (hcF₂.comp (qB.mul qS)))).intervalIntegrable 0 s)
  have z:=zL e.1 (g:=fun r=>L*g r+ε) (qQ fun r l=>by
    have m:|a*r|<=T:=by rw[rF,j,yM,tL l.1.le];linarith[l.2,e.2]
    change ‖a•(F₁ (a*r) (γ₁ (a*r))-F₂ (a*r) (γ₂ (a*r)))‖<=L*g r+ε;rw[N2,qI,j,yM]
    calc
     ‖F₁ (a*r) (γ₁ (a*r))-F₂ (a*r) (γ₂ (a*r))‖
     = ‖(F₁ (a*r) (γ₁ (a*r))-F₁ (a*r) (γ₂ (a*r)))+
      (F₁ (a*r) (γ₂ (a*r))-F₂ (a*r) (γ₂ (a*r)))‖:=by congr 1;abel
     _<=_:=qE (G8 _ _) (X1 (hlip _ m _ _) (herr _ m)))
   (((d.intervalIntegrable (μ:=qP) 0 s).const_mul L).add tQ)
  rw[K6 ((d.intervalIntegrable 0 s).const_mul L) tQ,rS,vH,tZ,rH] at z
  have A:u s=u 0+∫ r in (0:R)..s,
   a•(F₁ (a*r) (γ₁ (a*r))-F₂ (a*r) (γ₂ (a*r))):=by rw[w];abel
  have E:s*ε<=ε*b:=by nlinarith[e.2]
  dsimp[g];rw[A];linarith[G8 (u 0) (∫ r in (0:R)..s,a•(F₁ (a*r) (γ₁ (a*r))-F₂ (a*r) (γ₂ (a*r))))]
 rcases AY 0 t with c | c
 · simpa[tL c] using h 1 (A8 rfl) t c (by rwa[tL c] at f)
 · simpa[BV c] using h (-1) (D1 rfl) (-t) (by linarith)
    (by rwa[BV c] at f)
lemma jR {G:Type*}[L7 G][BL R G][CompleteSpace G] (F:R->G->G) (L:R) (Y:0<L) (hFc:qJ fun p:R×G=>F p.1 p.2) (hlip:∀ t x y,‖F t x-F t y‖<=L*‖x-y‖) (J:G):∃ k:R->G,k 0=J/\∀ t:R,qH k (F t (k t)) t:=by
 let e:R:=1/(2*L);have c0:0<e:=by positivity
 have a9:∀ d:R->G->G,qJ (fun p:R×G=>d p.1 p.2)->(∀ t x y,‖d t x-d t y‖<=L*‖x-y‖)->∀ n:ℕ,∃ u:R->G,qJ u/\u 0=J/\∀ t∈Ioo (-(e/2)) ((n:R)*e+e/2),qH u (d t (u t)) t:=by
  intro d A a1
  have b0:∀(h:R) (o:G),∃ u:R->G,qJ u/\u h=o/\∀ t∈Icc (h-e) (h+e),u t=o+∫ s in h..t,d s (u s):=by
   intro h o;let I:Set R:=Icc (h-e) (h+e);have:Nonempty I:=⟨⟨h,by linarith,by linarith⟩⟩
   let j:R->I:=fun s=>⟨max (h-e) (min (h+e) s),
    ⟨sQ _ _,HC (by linarith) (sD _ _)⟩⟩
   have Z:qJ j:=E5 (qB.max (qB.min qS)) _
   let P:BoundedContinuousFunction I G->BoundedContinuousFunction I G:=fun f=>BoundedContinuousFunction.mkOfCompact
     {toFun:=fun t=>o+∫ s in h..t.1,d s (f (j s))
      continuous_toFun:=qB.add ((DZ (fun a b=>(A.comp (qS.prodMk (f.continuous.comp Z))).intervalIntegrable a b) h).comp sL)}
   have c1:ContractingWith (1/2:NNReal) P:=by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr fun B D=>
               (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t=>?_⟩
    rw[tA];have c2:sZ (fun s=>d s (B (j s))) qP h t.1:=(A.comp (qS.prodMk (B.continuous.comp Z))).intervalIntegrable h t.1;have c3:sZ (fun s=>d s (D (j s))) qP h t.1:=(A.comp (qS.prodMk (D.continuous.comp Z))).intervalIntegrable h t.1;change ‖(o+∫ s in h..t.1,d s (B (j s)))-(o+∫ s in h..t.1,d s (D (j s)))‖<=_
    rw[show (o+∫ s in h..t.1,d s (B (j s)))-(o+∫ s in h..t.1,d s (D (j s)))=
     ∫ s in h..t.1,(d s (B (j s))-d s (D (j s))) by rw[tH c2 c3];abel]
    refine qE (qT fun s _=>qE (a1 s _ _) (qG
      (by rw[<-tA];exact BoundedContinuousFunction.dist_coe_le_dist (j s)) Y.le)) ?_
    have c4:|t.1-h|<=e:=uG.mpr ⟨by linarith[t.2.1],by linarith[t.2.2]⟩;have c5:L*e=1/2:=by dsimp[e];field_simp[Y.ne']
    calc
     L*dist B D* |t.1-h|<=L*dist B D*e:=
      qG c4 (uN Y.le JV)
     _=(↑ (1/2:NNReal):R)*dist B D:=by push_cast;linear_combination dist B D*c5
   obtain ⟨f,hf, - , - ⟩:=c1.exists_fixedPoint (BoundedContinuousFunction.const I o) (edist_ne_top _ _)
   have b1:∀ s (c:s∈I),j s=⟨s,c⟩:=fun s c=>
    uQ (by simp[j,U8 c.2,M0 c.1])
   refine ⟨fun s=>f (j s),f.continuous.comp Z,?_,fun t i=>?_⟩
   · have b2:h∈I:=⟨by linarith,by linarith⟩;have U:=(sE (fun g:BoundedContinuousFunction I G=>g ⟨h,b2⟩) hf.eq).symm;change f (j h)=o;rw[b1 h b2,U];simp[P]
   · have U:=(sE (fun g:BoundedContinuousFunction I G=>g ⟨t,i⟩) hf.eq).symm;change f (j t)=_;rw[b1 t i,U];rfl
  have c6:∀ n:ℕ,∃ u:R->G,qJ u/\u 0=J/\∀ t∈Icc (-(e/2)) ((n:R)*e+e/2),u t=J+∫ s in (0:R)..t,d s (u s):=by
   intro n;induction n with
   | zero=>
    obtain ⟨u,K,V,O⟩:=b0 0 J;exact ⟨u,K,V,fun t i=>O t ⟨by linarith[i.1],by linarith[i.2]⟩⟩
   | succ n ih=>
    obtain ⟨u,K,V,O⟩:=ih;set a:R:=(n:R)*e+e/2;have a2:0<a:=by positivity
    obtain ⟨v,c7,b3,c8⟩:=b0 a (u a);let w:R->G:=fun t=>if t<=a then u t else v t
    have a3:qJ w:=KW K c7 qS qB
     (fun t i=>by subst i;exact b3.symm)
    refine ⟨w,a3,by simp[w,a2.le,V],fun t i=>?_⟩;dsimp only[w]
    by_cases Q:t<=a
    · rw[R4 Q,O t ⟨i.1,Q⟩];congr 1;exact tB fun s c=>by exact sE (d s) (R4 (yK ⟨by linarith,a2.le⟩ ⟨i.1,Q⟩ c).2).symm
    · push Not at Q;have c9:t<=a+e:=by dsimp[a];have:=i.2;push_cast at this;linarith
      rw[HB Q.not_ge,c8 t ⟨by linarith,c9⟩,
       O a ⟨by linarith,tE⟩,IQ];congr 1
      have h1:∫ s in (0:R)..a,d s (u s)=∫ s in (0:R)..a,d s (w s):=tB fun s c=>by rw[L9 a2.le] at c;dsimp only[w];rw[R4 c.2]
      have h2:∫ s in a..t,d s (v s)=∫ s in a..t,d s (w s):=tB fun s c=>by
        rw[L9 Q.le] at c;rcases yG c.1 with rfl | d0
        · simp[w,b3]
        · dsimp only[w];rw[HB d0.not_ge]
      have d1:sZ (fun s=>d s (w s)) qP 0 a:=(A.comp (qS.prodMk a3)).intervalIntegrable 0 a;have d2:sZ (fun s=>d s (w s)) qP a t:=(A.comp (qS.prodMk a3)).intervalIntegrable a t;rw[h1,h2,rX d1 d2]
  intro n;obtain ⟨u,K,V,O⟩:=c6 n;have hg:qJ (fun s=>d s (u s)):=A.comp (qS.prodMk K);refine ⟨u,K,V,fun t i=>?_⟩;have hd:qH (fun r=>J+∫ s in (0:R)..r,d s (u s)) (d t (u t)) t:=by simpa using (tK (hg.intervalIntegrable 0 t) (hg.stronglyMeasurableAtFilter qP (nhds t)) hg.continuousAt).const_add J
  exact hd.congr_of_eventuallyEq (by filter_upwards [U9 i.1 i.2] with r l;exact O r ⟨l.1.le,l.2.le⟩)
 have a4:∀ d:R->G->G,qJ (fun p:R×G=>d p.1 p.2)->(∀ t x y,‖d t x-d t y‖<=L*‖x-y‖)->∀(q z:R->G) (T:R),0<=T->tG q (Icc 0 T)->tG z (Icc 0 T)->q 0=z 0->(∀ t∈Icc 0 T,qH q (d t (q t)) t)->(∀ t∈Icc 0 T,qH z (d t (z t)) t)->∀ t∈Icc 0 T,q t=z t:=by
  intro d A a1 q z T W b4 b5 U d3 d4 t i;let g:R->R:=fun s=>‖q s-z s‖;have b6:=continuous_norm.comp_continuousOn (b4.sub b5)
  have b7:=kV W tE Y b6 (fun s c=>by
   have hi:sZ (fun r=>d r (q r)-d r (z r)) qP 0 s:=(((A.comp_continuousOn (continuousOn_id.prodMk b4)).sub (A.comp_continuousOn (continuousOn_id.prodMk b5))).mono (yK ⟨tE,W⟩ c)).intervalIntegrable;have a0:=qM (fun r l=>(d3 r (yK ⟨tE,W⟩ c l)).sub (d4 r (yK ⟨tE,W⟩ c l))) hi;have d5:∫ r in (0:R)..s,(d r (q r)-d r (z r))=q s-z s:=by simpa[U] using a0
   clear a0;rename' d5=>a0;dsimp[g];rw[<-a0,xE,<-rS]
   exact zL c.1 (qQ fun r _=>a1 r _ _) ((b6.mono (yK ⟨tE,W⟩ c)).intervalIntegrable.const_mul L)) t i
  rw[J8] at b7;exact T4.mp (norm_le_zero_iff.mp b7)
 have a5:qJ (fun p:R×G=> -F (-p.1) p.2):=(hFc.comp ((continuous_neg.comp zT).prodMk xF)).neg;have a6:∀ t x y,‖-F (-t) x- -F (-t) y‖<=L*‖x-y‖:=fun t x y=>by rw[show -F (-t) x- -F (-t) y= -(F (-t) x-F (-t) y) by abel,norm_neg];exact hlip _ _ _
 choose up hupc hup0 hupd using fun n=>a9 F hFc hlip n
 choose um humc hum0 humd using fun n=>a9 (fun t x=> -F (-t) x) a5 a6 n
 let E:R->ℕ:=fun t=>AP (|t|/e)+1;have X:∀ t:R,|t|<(E t:R)*e:=fun t=>by dsimp[E];push_cast;have:=DQ (|t|/e);rw[wN c0] at this;linarith
 have b8:∀(m n:ℕ) (t:R),0<=t->t<=(m:R)*e->t<=(n:R)*e->up m t=up n t:=fun m n t i hm hn=>a4 F hFc hlip (up m) (up n) t i (hupc m).continuousOn
   (hupc n).continuousOn (by rw[hup0,hup0])
   (fun s c=>hupd m s ⟨by linarith[c.1],by linarith[c.2]⟩)
   (fun s c=>hupd n s ⟨by linarith[c.1],by linarith[c.2]⟩) t ⟨i,tE⟩
 have b9:∀(m n:ℕ) (t:R),0<=t->t<=(m:R)*e->t<=(n:R)*e->um m t=um n t:=fun m n t i hm hn=>a4 _ a5 a6 (um m) (um n) t i (humc m).continuousOn
   (humc n).continuousOn (by rw[hum0,hum0])
   (fun s c=>humd m s ⟨by linarith[c.1],by linarith[c.2]⟩)
   (fun s c=>humd n s ⟨by linarith[c.1],by linarith[c.2]⟩) t ⟨i,tE⟩
 let k:R->G:=fun t=>if 0<=t then up (E t) t else um (E t) (-t);refine ⟨k,by simp[k,hup0],fun t=>?_⟩;set N:=E t+1;have hN:|t|+e/4<(N:R)*e:=by have:=X t;dsimp[N];push_cast;linarith
 rcases lt_trichotomy 0 t with a7 | rfl | a8
 · have H:k =ᶠ[nhds t] up N:=by
    filter_upwards [U9 a7 (show t<(N:R)*e by linarith[qU a7])] with s c
    simp only[k,R4 c.1.le];exact b8 (E s) N s c.1.le (by linarith[X s,qU c.1]) c.2.le
   rw[H.self_of_nhds];exact (hupd N t ⟨by linarith,by linarith[qU a7]⟩).congr_of_eventuallyEq H
 · have H:k =ᶠ[nhds (0:R)] up 1:=by
    filter_upwards [U9 (show -(e/3)<0 by linarith)
     (show (0:R)<e/3 by linarith)] with s c
    rcases ID 0 s with S | S
    · simp only[k,R4 S]
      exact b8 (E s) 1 s S (by linarith[X s,tL S])
       (by push_cast;linarith[c.2])
    · simp only[k,HB S.not_ge]
      rw[b9 (E s) 1 (-s) (by linarith)
       (by have:=X s;rw[abs_of_neg S] at this;linarith)
       (by push_cast;linarith[c.1])]
      have d6:=a4 _ a5 a6 (um 1) (fun r=>up 1 (-r)) (-s) (by linarith)
       (humc 1).continuousOn ((hupc 1).comp continuous_neg).continuousOn
       (by simp[hum0,hup0])
       (fun r l=>humd 1 r ⟨by linarith[l.1],by push_cast;linarith[l.2,c.1]⟩)
       (fun r l=>by
        exact ((hupd 1 (-r) ⟨by linarith[l.2,c.1],
         by push_cast;linarith[l.1]⟩).scomp r (hasDerivAt_neg r)).congr_deriv (by simp))
       (-s) ⟨by linarith,tE⟩
      simpa using d6
   rw[H.self_of_nhds];exact (hupd 1 0 ⟨by linarith,by push_cast;linarith⟩).congr_of_eventuallyEq H
 · have H:k =ᶠ[nhds t] fun s=>um N (-s):=by
    filter_upwards [U9 (show -((N:R)*e)<t by linarith[abs_of_neg a8]) a8]
     with s c
    simp only[k,HB c.2.not_ge]
    exact b9 (E s) N (-s) (by linarith[c.2])
     (by have:=X s;rw[abs_of_neg c.2] at this;linarith)
     (by linarith[c.1])
   have hd:qH (fun s=>um N (-s)) (F t (um N (-t))) t:=by
    exact ((humd N (-t) ⟨by linarith,by linarith[abs_of_neg a8]⟩).scomp t
     (hasDerivAt_neg t)).congr_deriv (by simp)
   exact (by simpa[H.self_of_nhds] using hd.congr_of_eventuallyEq H)
lemma jS {G:Type*}[L7 G][BL R G][CompleteSpace G] {F:R->G->G} {L:R} (d:0<L) (hFc:qJ fun p:R×G=>F p.1 p.2) (hlip:∀ t x y,‖F t x-F t y‖<=L*‖x-y‖) {γ₁ γ₂:R->G} (e:γ₁ 0=γ₂ 0) (hd₁:∀ t,qH γ₁ (F t (γ₁ t)) t) (hd₂:∀ t,qH γ₂ (F t (γ₂ t)) t):γ₁=γ₂:=by
 ext t;have a:qJ γ₁:=(C_ fun s=>(hd₁ s).continuousAt);have b:qJ γ₂:=(C_ fun s=>(hd₂ s).continuousAt)
 have c:=gP d tE (qO t) a b hd₁ hd₂ (hFc.comp (qS.prodMk a)) (hFc.comp (qS.prodMk b))
  (fun s _=>hlip s) (fun _ _=>by simp) tE
 rw[e,N1,norm_zero,J8,wK,J8] at c;exact T4.mp (norm_le_zero_iff.mp c)
lemma oE {M:R->(E3 →L[R] E3)} {A:E3 →L[R] E3} {t:R} (hd:qH M (A.comp (M t)) t) (hinv:∃ N:E3 →L[R] E3,(M t).comp N=tJ R E3):qH (fun s=>(M s).toLinearMap.det) ((A (S_ 0) 0+A (S_ 1) 1+A (S_ 2) 2)*(M t).toLinearMap.det) t:=by
 obtain ⟨N,c⟩:=hinv
 have d:N.toLinearMap*(M t).toLinearMap=1:=by
  have e:zZ (M t).toLinearMap*zZ N.toLinearMap=1:=by rw[<-CD];change zZ ((M t).comp N).toLinearMap=1;rw[c];exact CT
  apply zZ.injective;rw[CD,mul_eq_one_comm.mp e];exact CT.symm
 let L:R->(E3 →L[R] E3):=fun s=>(M s).comp N;have f:qH L A t:=by have g:qH L ((A.comp (M t)).comp N) t:=((yP R E3 E3 E3).flip N).hasFDerivAt.comp_hasDerivAt t hd;rwa[GM,c,O2] at g
 have a:∀ i j:F3,qH (fun s=>L s (S_ j) i) (A (S_ j) i) t:=fun i j=>(P3 i).hasFDerivAt.comp_hasDerivAt t ((vK R E3 (pY j (1:R):E3):(E3 →L[R] E3) →L[R] E3).hasFDerivAt.comp_hasDerivAt t f);have b:∀ i j:F3,L t (S_ j) i=if j=i then 1 else 0:=fun i j=>by change (M t).comp N (S_ j) i=_;rw[c];simp[A2,eq_comm]
 have h:∀ s,(L s).toLinearMap.det=L s (S_ 0) 0*(L s (S_ 1) 1*L s (S_ 2) 2-L s (S_ 2) 1*L s (S_ 1) 2)-L s (S_ 1) 0*(L s (S_ 0) 1*L s (S_ 2) 2-L s (S_ 2) 1*L s (S_ 0) 2)+L s (S_ 2) 0*(L s (S_ 0) 1*L s (S_ 1) 2-L s (S_ 1) 1*L s (S_ 0) 2):=fun s=>by rw[<-tY,X6];simp[uI];ring
 have k:qH (fun s=>(L s).toLinearMap.det) (A (S_ 0) 0+A (S_ 1) 1+A (S_ 2) 2) t:=by
  have l:=(((a 0 0).mul (((a 1 1).mul (a 2 2)).sub ((a 1 2).mul (a 2 1)))).sub ((a 1 0).mul (((a 0 1).mul (a 2 2)).sub ((a 0 2).mul (a 2 1))))).add ((a 2 0).mul (((a 0 1).mul (a 1 2)).sub ((a 0 2).mul (a 1 1))));have m:=(((a 0 0).mul (((a 1 1).mul (a 2 2)).sub ((a 1 2).mul (a 2 1)))).sub ((a 0 1).mul (((a 1 0).mul (a 2 2)).sub ((a 1 2).mul (a 2 0))))).add ((a 0 2).mul (((a 1 0).mul (a 2 1)).sub ((a 1 1).mul (a 2 0))));clear l;refine (m.congr_of_eventuallyEq (qQ h)).congr_deriv ?_;have n:L t (S_ 0) 0=1:=by simpa using b 0 0
  have o:L t (S_ 1) 1=1:=by simpa using b 1 1
  have p:L t (S_ 2) 2=1:=by simpa using b 2 2
  have q:L t (S_ 1) 0=0:=by rw[b 0 1];simp
  have r:L t (S_ 2) 0=0:=by rw[b 0 2];simp
  have u:L t (S_ 0) 1=0:=by rw[b 1 0];simp
  have v:L t (S_ 2) 1=0:=by rw[b 1 2];simp
  have w:L t (S_ 0) 2=0:=by rw[b 2 0];simp
  have x:L t (S_ 1) 2=0:=by rw[b 2 1];simp
  dsimp only[FK,B2];rw[n,o,p,q,r,u,v,w,x];ring
 have y:∀ s,(M s).toLinearMap.det=(L s).toLinearMap.det*(M t).toLinearMap.det:=fun s=>by rw[<-S5];change _=(((M s).toLinearMap.comp N.toLinearMap).comp (M t).toLinearMap).det;rw[JR,show N.toLinearMap.comp (M t).toLinearMap=AA from d,KR]
 exact (k.mul_const (M t).toLinearMap.det).congr_of_eventuallyEq (qQ y)
structure fO (F:E3->E3) (flow:R->E3->E3):Prop where
 z:∀ w,flow 0 w=w
 d:∀ t w,qH (fun s=>flow s w) (F (flow t w)) t
 a:∀ t s w,flow (t+s) w=flow t (flow s w)
 u:∀{γ:R->E3} {T:R},0<=T->
  (∀ t∈Icc (-T) T,qH γ (F (γ t)) t)->
  ∀ t∈Icc (-T) T,γ t=flow t (γ 0)
 c:sS R 1 (fun p:R×E3=>flow p.1 p.2)
 variational:∀ t w,qH (fun s=>qA R (flow s) w)
  ((qA R F (flow t w)).comp (qA R (flow t) w)) t
 det_pos:∀ t w,0<(qA R (flow t) w).toLinearMap.det
 det_deriv:∀ t w,qH (fun s=>(qA R (flow s) w).toLinearMap.det)
  ((qA R F (flow t w) (S_ 0) 0+
   qA R F (flow t w) (S_ 1) 1+
   qA R F (flow t w) (S_ 2) 2)*
   (qA R (flow t) w).toLinearMap.det) t
lemma oF (G:E3->E3) (j:sS R 1 G) {L:R} (k:0<L) (hGL:∀ w:E3,‖G w‖<=L/\‖qA R G w‖<=L):∃ e:R->E3->E3,(∀ w,e 0 w=w)/\(∀ t w,qH (fun s=>e s w) (G (e t w)) t)/\(∀ t s w,e (t+s) w=e t (e s w))/\sS R 1 (fun p:R×E3=>e p.1 p.2)/\(∀ t w,qH (fun s=>qA R (e s) w) ((qA R G (e t w)).comp (qA R (e t) w)) t):=by
 have a3:∀ x y:E3,‖G x-G y‖<=L*‖x-y‖:=fun x y=>
  uH (fun z _=>j.differentiable (by simp) z)
   (fun z _=>(hGL z).2) convex_univ trivial trivial
 have b2:qJ (fun p:R×E3=>G p.2):=j.continuous.comp xF;have a4:∀ w:E3,∃ γ:R->E3,γ 0=w/\∀ t,qH γ (G (γ t)) t:=fun w=>jR (fun _ x=>G x) L k b2 (fun _=>a3) w;let e:R->E3->E3:=fun t w=>tP (a4 w) t;have S:∀ w,e 0 w=w:=fun w=>(rK (a4 w)).1;have m:∀ t w,qH (fun s=>e s w) (G (e t w)) t:=fun t w=>(rK (a4 w)).2 t;have l:∀ w,qJ (fun t=>e t w):=fun w=>(C_ fun s=>(m s w).continuousAt)
 have c7:∀ t s w,e (t+s) w=e t (e s w):=fun t s w=>rP (jS k b2 (fun _=>a3)
   (γ₁:=fun r=>e (r+s) w) (γ₂:=fun r=>e r (e s w)) (by simp[S])
   (fun r=>((m (r+s) w).scomp r ((rZ r).add_const s)).congr_deriv (by simp))
   (fun r=>m r (e s w))) t
 have a5:∀ t K N,‖e t K-e t N‖<=‖K-N‖*pX (L* |t|):=fun t K N=>by
  simpa[S] using gP (F₁:=fun _=>G) (F₂:=fun _=>G) k tE (qO t) (l K) (l N) (fun s=>m s K) (fun s=>m s N) (j.continuous.comp (l K)) (j.continuous.comp (l N))
   (fun _ _=>a3) (fun _ _=>by simp) tE
 have a0:∀ d T s,|s|<=T->‖e s d‖<=‖d‖+L*T:=fun d T s i=>by
  have b3:=qM (fun r _=>m r d) ((j.continuous.comp (l d)).intervalIntegrable 0 s);rw[S] at b3;have hn:‖e s d-d‖<=L* |s|:=by rw[<-b3];have a6:=qT (a:=0) (b:=s) (C:=L) (f:=fun r=>G (e r d)) fun r _=>(hGL (e r d)).1;rwa[tZ] at a6
  calc
   ‖e s d‖=‖d+(e s d-d)‖:=by congr 1;abel
   _<=‖d‖+‖e s d-d‖:=G8 _ _
   _<=‖d‖+L*T:=by nlinarith
 have b4:qJ (fun p:R×E3=>e p.1 p.2):=by
  rw[DK];rintro ⟨g,d⟩ ε hε;set D:R:=L+pX (L*(|g|+1))+1;have b5:0<D:=by positivity
  let n:=min 1 (ε/(2*D));refine ⟨n,by positivity,fun⟨t,w⟩ B=>?_⟩;rw[L5] at B;have a1:|t-g|<n:=by simpa[sK] using qV (sQ _ _) B
  have O:‖w-d‖<n:=by simpa[tA] using qV (sX _ _) B
  have c8:|t|<=|g|+1:=by linarith[uS t g,show n<=1 from sD _ _]
  have h1:‖e t w-e t d‖<=‖w-d‖*pX (L*(|g|+1)):=qE (a5 t w d) (qG (sI.mpr (qG c8 k.le)) (tD _));have h2:‖e t d-e g d‖<=L* |t-g|:=by rw[<-qM (fun s _=>m s d) ((j.continuous.comp (l d)).intervalIntegrable g t)];exact qT fun _ _=>(hGL _).1
  have E:n*D<=ε/2:=by
   have:=qN (sB 1 (ε/(2*D))) b5.le;have hr:ε/(2*D)*D=ε/2:=by field_simp[b5.ne']
   rwa[hr] at this
  rw[tA,show e t w-e g d=(e t w-e t d)+(e t d-e g d) by abel];have f0:=qE (G8 (e t w-e t d) (e t d-e g d)) (X1 h1 h2);have f1:0<n:=by positivity
  dsimp[D] at E;nlinarith[qF (L*(|g|+1))]
 have a2:qJ (qA R G):=j.continuous_fderiv (by simp)
 have a7:∀ w:E3,∃ M:R->(E3 →L[R] E3),M 0=tJ R E3/\∀ t,qH M ((qA R G (e t w)).comp (M t)) t:=fun w=>jR (fun t U=>(qA R G (e t w)).comp U) L k (((yP R E3 E3 E3).continuous.comp (a2.comp ((l w).comp zT))).clm_apply xF) (fun _ b6 b7=>by
    rw[<-M6]
    exact qE (xM _ _) (qN (hGL _).2 (tD _)))
   (tJ R E3)
 let M:E3->R->(E3 →L[R] E3):=fun w=>tP (a7 w);have a8:∀ w,M w 0=tJ R E3:=fun w=>(rK (a7 w)).1;have F:∀ w t,qH (M w) ((qA R G (e t w)).comp (M w t)) t:=fun w t=>(rK (a7 w)).2 t;have V:∀ w,qJ (M w):=fun w=>(C_ fun s=>(F w s).continuousAt);have W:∀ w,qJ (fun s=>(qA R G (e s w)).comp (M w s)):=fun w=>(((yP R E3 E3 E3).continuous.comp (a2.comp (l w))).clm_apply (V w))
 have c9:∀ w t,‖M w t‖<=‖tJ R E3‖*pX (L* |t|):=fun w t=>by
  simpa[a8] using gP (F₁:=fun s (U:E3 →L[R] E3)=>(qA R G (e s w)).comp U) (F₂:=fun _ _=>0) (γ₁:=M w) (γ₂:=fun _=>0) k tE (qO t) (V w) qB (F w) (fun _=>B1 _ 0) (W w) qB
   (fun _ _ b6 b7=>by
    rw[<-M6]
    exact qE (xM _ _) (qN (hGL _).2 (tD _)))
   (fun _ _=>by simp) tE
 have a9:∀ t d,qR (e t) (M d t) d:=fun t d=>by
  rw[hasFDerivAt_iff_isLittleO_nhds_zero,yQ];intro c hc;set T:=|t|+1;have X:0<T:=by positivity
  set E_T:=pX (L*T);have H:0<E_T:=by positivity
  let o:R:=‖d‖+L*T+E_T+1
  obtain ⟨P,d0,b0⟩:=xD.mp ((wS (0:E3) o).uniformContinuousOn_of_continuous a2.continuousOn)
   (c/(T*E_T^2)) (by positivity)
  filter_upwards [vA (0:E3) (show 0<min 1 (P/E_T) by positivity)] with h hh
  have b8:‖h‖<min 1 (P/E_T):=by simpa using hh
  set Y:=(c/(T*E_T^2))*(E_T*‖h‖)
  have Q:=gP (F₁:=fun s (v:E3)=>qA R G (e s d) v) (F₂:=fun s _=>G (e s (d+h))-G (e s d)) (γ₁:=fun s=>M d s h) (γ₂:=fun s=>e s (d+h)-e s d)
   k (by positivity:0<=Y) X.le
   ((vK R E3 h).continuous.comp (V d))
   ((l (d+h)).sub (l d))
   (fun s=>(vK R E3 h).hasFDerivAt.comp_hasDerivAt s (F d s))
   (fun s=>(m s (d+h)).sub (m s d))
   ((vK R E3 h).continuous.comp (W d))
   ((j.continuous.comp (l (d+h))).sub (j.continuous.comp (l d)))
   (fun s _ f2 f3=>by rw[<-FW];exact qE (B9 _ _) (qN (hGL _).2 (tD _)))
   (fun s i=>by
    set u:=e s (d+h)-e s d
    have f4:‖u‖<=‖h‖*E_T:=qE (by simpa using a5 s (d+h) d)
     (qG (sI.mpr (qG i k.le)) (tD h))
    have d1:‖u‖<P:=by have E:=K2 (qL b8 (sB _ _)) H;rw[O7 _ H.ne'] at E;linarith
    have f5:‖u‖<=E_T:=by have:‖h‖<=1:=K0 (qL b8 (sD _ _));nlinarith
    have b9:=uH (f:=fun z=>G z-qA R G (e s d) z) (s:=segment R (e s d) (e s (d+h)))
     (fun z _=>(j.differentiable (by simp) z).sub (qA R G (e s d)).differentiableAt)
     (C:=c/(T*E_T^2))
     (fun z hz=>by
      have d2:qR (fun q=>G q-qA R G (e s d) q) (qA R G z-qA R G (e s d)) z:=
       (j.differentiable (by simp) z).hasFDerivAt.sub (qA R G (e s d)).hasFDerivAt
      change ‖qA R (fun q=>G q-qA R G (e s d) q) z‖<=_;rw[d2.fderiv];obtain ⟨a,b,_,hb,f6,rfl⟩:=hz
      have d3:‖(a•e s d+b•e s (d+h))-e s d‖<=‖u‖:=by
       rw[show (a•e s d+b•e s (d+h))-e s d=b•u by
        dsimp[u];rw[show a=1-b by linarith,sub_smul,Y1,smul_sub];abel,
        N2,qI,tL hb]
       exact A5 (tD u) (by linarith)
      have d4:e s d∈vF (0:E3) o:=by simp only[tC,wG];dsimp[o];linarith[a0 d T s i]
      have d5:a•e s d+b•e s (d+h)∈vF (0:E3) o:=by simp only[tC,wG];have:=G8 (e s d) ((a•e s d+b•e s (d+h))-e s d);rw[add_sub_cancel] at this;dsimp[o];linarith[a0 d T s i]
      have c0:=b0 _ d5 _ d4 (by rw[tA];exact qV d3 d1)
      rw[tA] at c0;exact c0.le)
     (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    rw[Q5];have d6:(G (e s (d+h))-qA R G (e s d) (e s (d+h)))-(G (e s d)-qA R G (e s d) (e s d))=(G (e s (d+h))-G (e s d))-qA R G (e s d) u:=by simp only[u,FW];abel
    rw[d6] at b9
    exact qE b9 (by dsimp[Y];nlinarith[show 0<c/(T*E_T^2) by positivity]))
   (t:=t) (by dsimp[T];linarith)
  simp only[a8,S,xP,yT,N1,norm_zero,xE] at Q;rw[Q5] at Q;have A:|t|<=T:=by dsimp[T];linarith
  refine qE Q ?_
  calc
   (Y* |t|)*pX (L* |t|)<=(Y*T)*E_T:=
    rO (qG A (by positivity))
     (sI.mpr (qG A k.le))
     (by positivity) (by positivity)
   _=c*‖h‖:=by dsimp[Y];field_simp[X.ne',H.ne']
 have d7:qJ (fun p:R×E3=>M p.2 p.1):=by
  rw[DK];rintro ⟨g,d⟩ ε hε;set T:=|g|+1;have X:0<T:=by positivity
  set E_T:=pX (L*T);have H:0<E_T:=by positivity
  set K_M:=‖tJ R E3‖*E_T+1;have d8:0<K_M:=by positivity
  let o:R:=‖d‖+L*T+E_T+1;set Z:=ε/(2*T*K_M*E_T)
  obtain ⟨P,d0,b0⟩:=xD.mp ((wS (0:E3) o).uniformContinuousOn_of_continuous a2.continuousOn)
   Z (by positivity)
  let n:=min (min 1 (P/E_T)) (ε/(2*(L*K_M+1)));refine ⟨n,by positivity,fun⟨t,w⟩ B=>?_⟩;rw[L5] at B;have a1:|t-g|<n:=by simpa[sK] using qV (sQ _ _) B
  have O:‖w-d‖<n:=by simpa[tA] using qV (sX _ _) B
  have d9:n<=1:=qE (sD _ _) (sD _ _);have A:|t|<=T:=by dsimp[T];linarith[uS t g]
  have c1:∀ s,|s|<=T->‖M d s‖<=K_M:=fun s i=>by refine qE (c9 d s) ?_;have:pX (L* |s|)<=E_T:=sI.mpr (qG i k.le);dsimp[K_M];nlinarith[tD (tJ R E3)]
  have h1:‖M d t-M d g‖<ε/2:=by
   rw[<-qM (fun s _=>F d s) ((W d).intervalIntegrable g t)]
   refine qV (qT fun s i=>by
    have e0:|s|<=T:=by
     have:=xR i;rw[mem_uIcc] at this
     rcases this with ⟨_,_⟩ | ⟨_,_⟩<;>
      exact uG.mpr ⟨by dsimp[T] at A⊢;linarith[(uG.mp A).1,AZ g],
       by dsimp[T] at A⊢;linarith[(uG.mp A).2,H0 g]⟩
    exact qE (xM _ _) (rO (hGL _).2 (c1 s e0) (tD _) k.le)) ?_
   have c2:0<L*K_M+1:=by positivity
   have E:=vQ (qL a1 (sB _ _)) c2;have hr:(L*K_M+1)*(ε/(2*(L*K_M+1)))=ε/2:=by field_simp[c2.ne']
   rw[hr] at E;nlinarith[qO (t-g)]
  have h2:‖M w t-M d t‖<=ε/2:=by
   have Q:=gP (F₁:=fun s (U:E3 →L[R] E3)=>(qA R G (e s w)).comp U) (F₂:=fun s U=>(qA R G (e s d)).comp U)
    (γ₁:=M w) (γ₂:=M d) k (show 0<=Z*K_M by positivity) X.le
    (V w) (V d) (F w) (F d) (W w) (W d)
    (fun _ _ b6 b7=>by
     rw[<-M6]
     exact qE (xM _ _) (qN (hGL _).2 (tD _)))
    (fun s i=>by
     rw[<-HK];have f7:‖e s w-e s d‖<=‖w-d‖*E_T:=qE (a5 s w d) (qG (sI.mpr (qG i k.le)) (tD _));have f8:‖e s w-e s d‖<P:=by have E:=K2 (qL O (qE (sD _ _) (sB _ _))) H;rw[O7 _ H.ne'] at E;linarith
     have f9:‖e s w-e s d‖<=E_T:=by have:‖w-d‖<=1:=qE O.le d9;nlinarith
     have e1:e s d∈vF (0:E3) o:=by simp only[tC,wG];dsimp[o];linarith[a0 d T s i]
     have e2:e s w∈vF (0:E3) o:=by simp only[tC,wG];have:=G8 (e s d) (e s w-e s d);rw[add_sub_cancel] at this;dsimp[o];linarith[a0 d T s i]
     exact qE (xM _ _) (rO (by
        have c3:=b0 _ e2 _ e1 (by rwa[tA])
        rw[tA] at c3;exact c3.le)
        (c1 s i) (tD _) (by positivity)))
    A
   simp only[a8,N1,norm_zero,xE] at Q;refine qE Q ?_
   calc
    (Z*K_M* |t|)*pX (L* |t|)<=(Z*K_M*T)*E_T:=
     rO (qG A (by positivity))
      (sI.mpr (qG A k.le))
      (by positivity) (by positivity)
    _=ε/2:=by dsimp[Z];field_simp[X.ne',d8.ne',H.ne']
  rw[tA,show M w t-M d g=(M w t-M d t)+(M d t-M d g) by abel];linarith[G8 (M w t-M d t) (M d t-M d g)]
 let J:R×E3->(R×E3 →L[R] E3):=fun p=>(J4 R R E3).smulRight (G (e p.1 p.2))+(M p.2 p.1).comp (J5 R R E3)
 have c4:∀ p:R×E3,qR (fun q:R×E3=>e q.1 q.2) (J p) p:=by
  rintro ⟨g,d⟩;rw[hasFDerivAt_iff_isLittleO_nhds_zero,yQ];intro c hc
  obtain ⟨b1,e3,e4⟩:=vB.mp
   ((j.continuous.comp b4).continuousAt (x:=(g,d))) (c/2) (by linarith)
  obtain ⟨c5,e5,e6⟩:=Metric.eventually_nhds_iff.mp (yQ.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp (a9 g d)) (show 0<c/2 by linarith))
  filter_upwards [vA (0:R×E3) (D8 e3 e5)] with ⟨dt,dw⟩ hd
  rw[A3,wG,IM] at hd;have a1:|dt|<min b1 c5:=by simpa using qV (sQ _ _) hd
  have O:‖dw‖<min b1 c5:=qV (sX _ _) hd
  have g0:‖e (g+dt) (d+dw)-e g (d+dw)-dt•G (e g d)‖<=(c/2)* |dt|:=by
   have hi:sZ (fun s=>G (e s (d+dw))) qP g (g+dt):=(j.continuous.comp (l (d+dw))).intervalIntegrable g (g+dt);have e7:sZ (fun _:R=>G (e g d)) qP g (g+dt):=tQ
   rw[<-qM (fun s _=>m s (d+dw)) hi,
    show dt•G (e g d)=∫ _ in g..(g+dt),G (e g d) by rw[vH,yT],
    <-tH hi e7]
   have a6:=qT (a:=g) (b:=g+dt) (C:=c/2) (f:=fun s=>G (e s (d+dw))-G (e g d)) fun s i=>by
     have e8:|s-g|<=|dt|:=by
      have:=xR i;rw[mem_uIcc] at this;have ha:-|dt|<=dt:=neg_abs_le dt;have hb:dt<=|dt|:=H0 dt
      rcases this with ⟨h1,h2⟩ | ⟨h1,h2⟩<;>
       exact uG.mpr ⟨by linarith,by linarith⟩
     have c6:=e4 (show dist (s,d+dw) (g,d)<b1 from
      JH (by rw[sK];exact qV e8 (qL a1 (sD _ _)))
       (by simpa[tA] using qL O (sD _ _)))
     rw[tA] at c6;exact c6.le
   rwa[yT] at a6
  have g1:‖e g (d+dw)-e g d-M d g dw‖<=(c/2)*‖dw‖:=
   e6 (by simpa[tA] using qL O (sB _ _))
  change ‖e (g+dt) (d+dw)-e g d-J (g,d) (dt,dw)‖<=c*‖(dt,dw)‖
  rw[show e (g+dt) (d+dw)-e g d-J (g,d) (dt,dw)=(e (g+dt) (d+dw)-e g (d+dw)-dt•G (e g d))+
   (e g (d+dw)-e g d-M d g dw) by simp only[J,add_apply,sP,HL,sA,HM];abel,IM]
  have g2:|dt|<=max ‖dt‖ ‖dw‖:=by rw[<-qI];exact sQ ‖dt‖ ‖dw‖
  have g3:=sX ‖dt‖ ‖dw‖;nlinarith[G8 (e (g+dt) (d+dw)-e g (d+dw)-dt•G (e g d)) (e g (d+dw)-e g d-M d g dw)]
 have g4:qJ J:=((GN R (R×E3) E3 (J4 R R E3)).continuous.comp (j.continuous.comp b4)).add (((yP R (R×E3) E3 E3).flip (J5 R R E3)).continuous.comp d7)
 refine ⟨e,S,m,c7,contDiff_one_iff_fderiv.mpr ⟨fun p=>(c4 p).differentiableAt,
   by rwa[show qA R (fun p:R×E3=>e p.1 p.2)=J from
    xT fun p=>(c4 p).fderiv]⟩,fun t w=>?_⟩
 have e9:(fun s=>qA R (e s) w)=M w:=xT fun s=>(a9 s w).fderiv;rw[e9,(a9 t w).fderiv];exact F w t
lemma oG (F:E3->E3) (h:sS ℝ 1 F) (b:ContDiffBump (0:ℝ)) (R:ℝ) (i:b.rOut=R) (hstrip:∃ C:ℝ,0<C/\∀ w:E3,|w 1|<=R+1->‖F w‖<=C/\‖qA ℝ F w‖<=C):
 let d:E3->E3:=fun w=>b (w 1)•F w
 ∃ c:ℝ->E3->E3,(∀ w,c 0 w=w)/\(∀ t w,qH (fun s=>c s w) (d (c t w)) t)/\(∀ t s w,c (t+s) w=c t (c s w))/\sS ℝ 1 (fun p:ℝ×E3=>c p.1 p.2)/\(∀ t w,qH (fun s=>qA ℝ (c s) w)
   ((qA ℝ d (c t w)).comp (qA ℝ (c t) w)) t):=by
 intro d;have E:=i▸HY b.rIn_pos b.rIn_lt_rOut;have l:sS ℝ T_ (fun w:E3=>b (w 1)):=(b.contDiff (n:=T_)).comp (pZ (R:=ℝ) (φ:=fun _:F3=>ℝ) 1).contDiff;obtain ⟨C,G,f⟩:=hstrip;have m:qJ (yC b):=(b.contDiff (n:=T_)).continuous_deriv (D7.mpr IB)
 obtain ⟨j,_,o⟩:=(xI (a:= -(R+1)) (b:=R+1)).exists_isMaxOn
  ⟨0,by constructor<;>linarith⟩ (continuous_abs.comp m).continuousOn
 set M_b:ℝ:=|yC b j|+1
 refine oF d ((l.of_le (D7.mpr IB)).smul h)
  (L:=(M_b+1)*C+1) (by positivity) fun w=>?_
 by_cases e:|w 1|<=R+1
 · have g:0<=b (w 1)/\b (w 1)<=1:=⟨b.nonneg,b.le_one⟩;refine ⟨?_,?_⟩
   · dsimp only[d];rw[N2,qI,tL g.1];have:=(f w e).1;nlinarith[show 0<M_b by positivity]
   · have q:qR (fun u:E3=>b (u 1)) (yC b (w 1)•pZ (R:=ℝ) (φ:=fun _:F3=>ℝ) 1) w:=
      eD 1 ((b.contDiff (n:=T_)).differentiable (by simp) (w 1)).hasDerivAt
     have r:qR d (b (w 1)•qA ℝ F w+(yC b (w 1)•pZ (R:=ℝ) (φ:=fun _:F3=>ℝ) 1).smulRight (F w)) w:=
      (q.smul (h.differentiable (by simp) w).hasFDerivAt).congr_fderiv
       (rA fun v=>by simp[FX])
     have x:|yC b (w 1)|<=M_b:=by have H:|yC b (w 1)|<=|yC b j|:=o (uG.mp e);dsimp only[M_b];linarith
     rw[r.fderiv];refine wE _ (by positivity) fun v=>?_;simp only[add_apply,smul_apply,sP,sJ,rH];have y:‖b (w 1)•qA ℝ F w v‖<=C*‖v‖:=by rw[N2,qI,tL g.1];exact qE (A5 (tD _) g.2) (qE (B9 _ _) (qN (f w e).2 (tD _)))
     have z:‖(yC b (w 1)*v 1)•F w‖<=M_b*C*‖v‖:=by
      rw[N2,qI,rF];have A:|v 1|<=‖v‖:=by simpa using vZ v 1
      calc
       |yC b (w 1)| * |v 1| *‖F w‖
       <= (M_b*‖v‖)*C:=rO
        (rO x A (qO _) (by positivity))
        (f w e).1 (tD _) (by positivity)
       _=M_b*C*‖v‖:=by ring
     calc
      ‖b (w 1)•qA ℝ F w v+(yC b (w 1)*v 1)•F w‖
      <= C*‖v‖+M_b*C*‖v‖:=qE (G8 _ _) (X1 y z)
      _<=((M_b+1)*C+1)*‖v‖:=by nlinarith[tD v]
 · push Not at e
   have k:d =ᶠ[nhds w] 0:=by
    filter_upwards [(yB qB (continuous_abs.comp (qY 1))).mem_nhds
     (show R< |w 1| by linarith)] with u B
    have D:R< |u 1|:=B;dsimp only[d];rw[b.zero_of_le_dist (by rw[i,sK,tZ];exact K0 D),CN];rfl
   rw[k.self_of_nhds,k.fderiv_eq];refine ⟨by simp;positivity,by simp;positivity⟩
lemma kW (F:E3->E3) (J:sS R 1 F) (heta:∀ w:E3,|F w 1|<=2) (hstrip:∀ B:R,0<B->∃ C:R,0<C/\∀ w:E3,|w 1|<=B->‖F w‖<=C/\‖qA R F w‖<=C):∃ d:R->E3->E3,fO F d:=by
 let G:ℕ->ContDiffBump (0:R):=fun n=>
  {rIn:=(n:R)+1,rOut:=(n:R)+2
   rIn_pos:=by positivity
   rIn_lt_rOut:=by linarith}
 let o:ℕ->E3->E3:=fun n w=>G n (w 1)•F w;have W:∀(n:ℕ) w,|w 1|<=(n:R)+1->o n w=F w:=fun n w O=>by dsimp only[o];rw[(G n).one_of_mem_closedBall (by simpa[sK] using O),Y1]
 have c3:∀ n:ℕ,∃ e:R->E3->E3,(∀ w,e 0 w=w)/\(∀ t w,qH (fun s=>e s w) (o n (e t w)) t)/\(∀ t s w,e (t+s) w=e t (e s w))/\sS R 1 (fun p:R×E3=>e p.1 p.2)/\(∀ t w,qH (fun s=>qA R (e s) w) ((qA R (o n) (e t w)).comp (qA R (e t) w)) t):=fun n=>oG F J (G n) ((n:R)+2) rfl
   (by simpa[IQ] using hstrip ((n:R)+2+1) (by positivity))
 choose e hψ0 hψd hψ_add hψ_cd hψ_var using c3
 have c4:∀ n w,|o n w 1|<=2:=fun n w=>by change |G n (w 1)*F w 1|<=2;rw[rF,tL (G n).nonneg];exact qE (qN (G n).le_one (qO _)) (by simpa using heta w)
 have Z:∀ n t w,|(e n t w) 1-w 1|<=2* |t|:=fun n t w=>by
  have a0:∀ s,qH (fun r=>(e n r w) 1) (o n (e n s w) 1) s:=fun s=>(P3 1).hasFDerivAt.comp_hasDerivAt s (hψd n s w);have c5:qJ (o n):=(((G n).contDiff (n:=T_)).continuous.comp (qY (1:F3))).smul J.continuous;have c6:qJ (fun s=>o n (e n s w) 1):=(qY (1:F3)).comp (c5.comp ((hψ_cd n).continuous.comp (qS.prodMk qB)));have K:=qM (fun s _=>a0 s) (c6.intervalIntegrable 0 t)
  have a1:|∫ r in (0:R)..t,o n (e n r w) 1|<=2* |t|:=by
   have v:=qT (a:=0) (b:=t) (C:=2) (f:=fun r=>o n (e n r w) 1) fun r _=>by rw[qI];exact c4 n (e n r w)
   rwa[tZ,qI] at v
  have c7:∫ r in (0:R)..t,o n (e n r w) 1=(e n t w) 1-w 1:=by rw[K,hψ0]
  rwa[c7] at a1
 have a6:∀{γ:R->E3} {T:R} (n:ℕ),0<=T->|(γ 0) 1|+2*T<=(n:R)->(∀ t∈Icc (-T) T,qH γ (F (γ t)) t)->∀ t∈Icc (-T) T,γ t=e n t (γ 0):=by
  intro γ T n D f0 k;have a2:tG γ (Icc (-T) T):=fun s j=>(k s j).continuousAt.continuousWithinAt
  have c8:∀ s∈Icc (-T) T,|(γ s) 1|<=(n:R)+1:=fun s j=>by
   have a0:∀ r∈uIcc 0 s,qH (fun q=>(γ q) 1) (F (γ r) 1) r:=fun r E=>(P3 1).hasFDerivAt.comp_hasDerivAt r
     (k r (yK ⟨by linarith,D⟩ j E))
   have hi:sZ (fun r=>F (γ r) 1) qP 0 s:=(((qY 1).comp J.continuous).comp_continuousOn
     (a2.mono (yK ⟨by linarith,D⟩ j))).intervalIntegrable
   have K:=qM a0 hi
   have f1:|(γ s) 1-(γ 0) 1|<=2* |s|:=by
    have a1:=qT (a:=0) (b:=s) (C:=2) (f:=fun r=>F (γ r) 1) fun r _=>by rw[qI];exact heta (γ r)
    rw[tZ,qI] at a1;rwa[<-K]
   linarith[uS ((γ s) 1) ((γ 0) 1),show |s|<=T from uG.mpr j]
  obtain ⟨C,c9,d0⟩:=hstrip ((n:R)+2) (by positivity);have d1:Convex R {u:E3 | |u 1|<=(n:R)+1}:=fun a7 d2 a8 d3 a b ha hb f2=>by change |a*a7 1+b*a8 1|<=(n:R)+1;have h1:|a7 1|<=(n:R)+1:=d2;have h2:|a8 1|<=(n:R)+1:=d3;refine qE (tN _ _) ?_;rw[rF,rF,tL ha,tL hb];nlinarith
  have d4:∀ x y:E3,|x 1|<=(n:R)+1->|y 1|<=(n:R)+1->‖F x-F y‖<=C*‖x-y‖:=fun x y hx hy=>uH (s:={u:E3 | |u 1|<=(n:R)+1})
    (fun z _=>J.differentiable (by simp) z)
    (fun z hz=>(d0 z (by have:|z 1|<=(n:R)+1:=hz;linarith)).2) d1 hy hx
  have a9:∀ i:R,i=1\/i= -1->∀ t∈Icc 0 T,γ (i*t)=e n (i*t) (γ 0):=fun i b0 t H=>by
    have d5:|i|=1:=by rcases b0 with rfl | rfl<;>norm_num
    have P:∀ s∈Icc 0 T,i*s∈Icc (-T) T:=fun s j=>by rcases b0 with rfl | rfl<;>constructor<;>linarith[j.1,j.2]
    have b1:qJ (fun s=>e n s (γ 0)):=(hψ_cd n).continuous.comp (qS.prodMk qB);let g:R->R:=fun s=>‖γ (i*s)-e n (i*s) (γ 0)‖;have b2:tG g (Icc 0 T):=continuous_norm.comp_continuousOn ((a2.comp (qB.mul qS).continuousOn P).sub (b1.comp (qB.mul qS)).continuousOn)
    have v:=kV D tE c9 b2 (fun s j=>by
     rw[xE];have b3:∀ r∈Icc 0 T,|(e n (i*r) (γ 0)) 1|<=(n:R)+1:=fun r E=>by have:=Z n (i*r) (γ 0);linarith[uS ((e n (i*r) (γ 0)) 1) ((γ 0) 1),show |i*r|<=T from uG.mpr (P r E)]
     have d6:∀ r∈uIcc 0 s,qH (fun q=>γ (i*q)-e n (i*q) (γ 0)) (i•(F (γ (i*r))-F (e n (i*r) (γ 0)))) r:=fun r E=>by have Q:=yK ⟨tE,D⟩ j E;have b4:=hψd n (i*r) (γ 0);rw[W n _ (b3 r Q)] at b4;exact ((k _ (P r Q)).sub b4).scomp r (by simpa using (rZ r).const_mul i)
     have d7:tG (fun r=>i•(F (γ (i*r))-F (e n (i*r) (γ 0)))) (Icc 0 T):=(xO (c:=i)).smul ((J.continuous.comp_continuousOn (a2.comp (qB.mul qS).continuousOn P)).sub (J.continuous.comp (b1.comp (qB.mul qS))).continuousOn);have hi:sZ (fun r=>i•(F (γ (i*r))-F (e n (i*r) (γ 0)))) qP 0 s:=(d7.mono (yK ⟨tE,D⟩ j)).intervalIntegrable;have K:=qM d6 hi;simp only[vS,hψ0,N1,tZ] at K;dsimp[g];rw[<-K,<-rS]
     exact zL j.1 (qQ fun r E=>by
       rw[N2,qI,d5,yM];have Q:r∈Icc 0 T:=⟨E.1.le,qE E.2 j.2⟩
       exact d4 _ _ (c8 _ (P r Q)) (b3 r Q))
      ((b2.mono (yK ⟨tE,D⟩ j)).intervalIntegrable.const_mul C)) t H
    rw[J8] at v;exact T4.mp (norm_le_zero_iff.mp v)
  intro t H;rcases AY 0 t with v | v
  · simpa using a9 1 (A8 rfl) t ⟨v,H.2⟩
  · simpa using a9 (-1) (D1 rfl) (-t) ⟨by linarith,by linarith[H.1]⟩
 have d8:∀(m n:ℕ) (t:R) (w:E3),|w 1|+2* |t|<=(m:R)->|w 1|+2* |t|<=(n:R)->e m t w=e n t w:=by
  intro m n t w hm hn
  have h:=a6 (γ:=fun s=>e m s w) (T:=|t|) n (qO t) (by rwa[hψ0])
   (fun s j=>by
    have d9:|(e m s w) 1|<=(m:R)+1:=by linarith[Z m s w,uS ((e m s w) 1) (w 1),show |s|<=|t| from uG.mpr j]
    have k:=hψd m s w;rwa[W m _ d9] at k) t (uG.mp tE)
  rwa[hψ0] at h
 let a3:R->E3->ℕ:=fun t w=>AP (|w 1|+2* |t|)+4;let d:R->E3->E3:=fun t w=>e (a3 t w) t w
 have b5:∀(n:ℕ) (t:R) (w:E3),|w 1|+2* |t|<=(n:R)->d t w=e n t w:=fun n t w hn=>d8 (a3 t w) n t w
   (by dsimp[a3];push_cast;linarith[DQ (|w 1|+2* |t|)]) hn
 have a4:∀(A:R) (l:E3),
  let N:=AP (|l 1|+2* |A|)+4
  ∀ s,|s|<=|A|+1->∀ w,‖w-l‖<1->
   d s w=e N s w/\|(e N s w) 1|<=(N:R):=fun A l s j w O=>by
  let N:=AP (|l 1|+2* |A|)+4;have f3:|w 1-l 1|<1:=qV (by simpa using vZ (w-l) 1) O;have L:|w 1|+2* |s|<=(N:R):=by dsimp[N];push_cast;linarith[DQ (|l 1|+2* |A|),uS (w 1) (l 1)]
  exact ⟨b5 N s w L,
   by linarith[Z N s w,uS ((e N s w) 1) (w 1)]⟩
 have S:∀ w,d 0 w=w:=fun w=>hψ0 _ w
 have b6:∀ t w,qH (fun s=>d s w) (F (d t w)) t:=fun t w=>by
  set N:=AP (|w 1|+2* |t|)+4;have U:=a4 t w
  have X:(fun s=>d s w) =ᶠ[nhds t] (fun s=>e N s w):=by
   filter_upwards [vA t uR] with s j
   have e0:|s-t|<1:=by simpa[sK] using j
   exact (U s (by linarith[uS s t]) w (by simp)).1
  have V:=U t (by linarith) w (by simp);have k:=hψd N t w;rw[W N _ (by linarith[V.2]),<-V.1] at k;exact k.congr_of_eventuallyEq X
 have b7:∀{γ:R->E3} {T:R},0<=T->(∀ t∈Icc (-T) T,qH γ (F (γ t)) t)->∀ t∈Icc (-T) T,γ t=d t (γ 0):=fun{γ T} D k t H=>by
  let N:=AP (|(γ 0) 1|+2*T)+1;have L:|(γ 0) 1|+2*T<=(N:R):=by dsimp[N];push_cast;linarith[DQ (|(γ 0) 1|+2*T)]
  rw[a6 N D L k t H,
   b5 N t (γ 0) (by linarith[show |t|<=T from uG.mpr H])]
 have a5:∀ t s w,d (t+s) w=d t (d s w):=fun t s w=>by
  simpa[S] using b7 (γ:=fun r=>d (r+s) w) (T:=|t|) (qO t)
   (fun r _=>by
    have Y:=tV r (b6 (r+s) w).hasFDerivAt ((zF r).add_const s)
    simpa[uE] using Y)
   t (uG.mp tE)
 have b8:sS R 1 (fun p:R×E3=>d p.1 p.2):=K3.mpr fun⟨A,l⟩=>(hψ_cd (AP (|l 1|+2* |A|)+4)).contDiffAt.congr_of_eventuallyEq (by
     filter_upwards [vA (A,l) uR] with ⟨s,w⟩ hsw
     rw[A3,L5] at hsw;have j:|s-A|<1:=by simpa[sK] using qV (sQ _ _) hsw
     have O:‖w-l‖<1:=by simpa[tA] using qV (sX _ _) hsw
     exact (a4 A l s (by linarith[uS s A]) w O).1)
 have b9:∀ t w,qH (fun s=>qA R (d s) w) ((qA R F (d t w)).comp (qA R (d t) w)) t:=fun t w=>by
  set N:=AP (|w 1|+2* |t|)+4;have U:=a4 t w
  have X:(fun s=>qA R (d s) w) =ᶠ[nhds t] (fun s=>qA R (e N s) w):=by
   filter_upwards [vA t uR] with s j
   have e0:|s-t|<1:=by simpa[sK] using j
   have e1:d s =ᶠ[nhds w] e N s:=Filter.eventually_of_mem (vA w uR) fun u hu=>
     (U s (by linarith[uS s t]) u
      (by simpa[tA] using hu)).1
   exact e1.fderiv_eq
  have V:=U t (by linarith) w (by simp)
  have e2:o N =ᶠ[nhds (e N t w)] F:=by
   filter_upwards [(yB (continuous_abs.comp (qY 1))
    qB).mem_nhds (show |(e N t w) 1|<(N:R)+1 by linarith[V.2])]
    with u hu
   exact W N u (K0 hu)
  have k:=hψ_var N t w;have e3:qA R (d t) w=qA R (e N t) w:=X.self_of_nhds;rw[e2.fderiv_eq,<-V.1,<-e3] at k;exact k.congr_of_eventuallyEq X
 have c0:∀ t w,(qA R (d t) w).comp (qA R (d (-t)) (d t w))=tJ R E3:=fun t w=>by
  have c1:∀ s u,rI R (d s) u:=fun s u=>
   (b8.differentiable (by simp) (s,u)).comp u
    ((V0 s).prodMk Z9)
  have Y:=((c1 t (d (-t) (d t w))).hasFDerivAt.comp (d t w) (c1 (-t) (d t w)).hasFDerivAt).fderiv;have e4:d t∘d (-t)=id:=xT fun u=>by rw[wX,<-a5,vT,S,id]
  have e5:d (-t) (d t w)=w:=by rw[<-a5,E0,S]
  rw[e4,(uP (d t w)).fderiv,e5] at Y;exact Y.symm
 have c2:∀ t w,qH (fun s=>(qA R (d s) w).toLinearMap.det) ((qA R F (d t w) (S_ 0) 0+qA R F (d t w) (S_ 1) 1+qA R F (d t w) (S_ 2) 2)*(qA R (d t) w).toLinearMap.det) t:=fun t w=>oE (b9 t w) ⟨_,c0 t w⟩
 have e6:∀ t w,0<(qA R (d t) w).toLinearMap.det:=fun t w=>by
  have e7:∀ s,(qA R (d s) w).toLinearMap.det≠0:=fun s v=>by
   have h1:((qA R (d s) w).toLinearMap.comp (qA R (d (-s)) (d s w)).toLinearMap).det=1:=by change ((qA R (d s) w).comp _).toLinearMap.det=1;rw[c0 s w];exact Q2
   rw[S5,v,J8] at h1;norm_num at h1
  have v:(0:R)<(qA R (d 0) w).toLinearMap.det:=by rw[show d 0=id from xT S,(uP w).fderiv];change (0:R)<(AA (R:=R) (M:=E3)).det;rw[Q2];exact uR
  by_contra L;push Not at L;have e8:qJ (fun s=>(qA R (d s) w).toLinearMap.det):=(C_ fun s=>(c2 s w).continuousAt);obtain ⟨s,_,e9⟩:=intermediate_value_uIcc e8.continuousOn (mem_uIcc.mpr (D1 ⟨L,v.le⟩));exact e7 s e9
 exact ⟨d,S,b6,a5,b7,b8,b9,e6,c2⟩
def aE (w:E3):E2:=![w 0,pX (w 1)]
lemma cH (w:E3):0<aE w 1:=qF (w 1)
lemma fI:sS R T_ aE:=Y4.mpr fun i=>by
  fin_cases i
  · exact (P3 0).contDiff
  · exact xV.comp ((P3 1).contDiff (n:=T_))
def aS (w:E3):H2:=⟨(w 0:C)+((pX (w 1):R):C)*qW,by rw[wQ,tU,uZ,tT,vC,vP];simp[qF]⟩
lemma bX (w:E3):aB (aS w)=aE w:=by
 ext i;fin_cases i
 · change (aS w).1.re=w 0;simp[aS]
 · change ((w 0:C)+((pX (w 1):R):C)*qW).im=pX (w 1);rw[wQ,tU,uZ,tT,vC,vP,uW,vS,wK,xE]
def aH (w:E3):R:=aM (aE w)
def bH (w:E3):R:=qA R aM (aE w) (S_ 0)
def bF (w:E3):R:=qA R aM (aE w) (S_ 1)
def aT (w:E3):R:=dQ (aE w)
lemma eL:sS R T_ aH:=K3.mpr fun w=>(dX (cH w)).comp w fI.contDiffAt
lemma fP (a:F2):sS R T_ (fun w:E3=>qA R aM (aE w) (S_ a)):=K3.mpr fun w=>
  (((dX (cH w)).fderiv_right (m:=T_) (by simp)).clm_apply
   sU).comp w fI.contDiffAt
lemma fB:sS R T_ aT:=K3.mpr fun w=>by
  have b:∀ a:F2,yS R T_ (fun p:E2=>qA R (fun q=>qA R aM q (S_ a)) p (S_ a)) (aE w):=fun a=>
   ((((dX (cH w)).fderiv_right (m:=T_) (by simp)).clm_apply
    sU).fderiv_right (m:=T_) (by simp)).clm_apply sU
  exact ((xV.contDiffAt.comp _ (sU.mul (dX (cH w)))).mul (sU.sub ((((P2 1).contDiff.pow 2).contDiffAt).mul ((b 0).add (b 1))))).comp w fI.contDiffAt
lemma fC (w:E3):-((21/20:R)^2)<=aT w/\aT w<= -((19/20:R)^2):=lT (cH w)
def aG (w:E3):E3:=
 let y:=pX (w 1);let a:=pX (-aH w)
 ![y*a*qD (w 2),a*qC (w 2),a*(-(y*bH w)*qC (w 2)+(y*bF w-1)*qD (w 2))]
def aQ (w:E3):E3:=
 let y:=pX (w 1);let a:=pX (-aH w)
 ![-y*a*qC (w 2),a*qD (w 2),a*(-(y*bH w)*qD (w 2)-(y*bF w-1)*qC (w 2))]
def aP (_:E3):E3:=![0,0,1]
def cS (w:E3):E3:=![pX (w 1)*qD (w 2),qC (w 2), -qD (w 2)]
lemma iX {f:R->E3} {v:E3} {t:R} (h:∀ i:F3,qH (fun s=>f s i) (v i) t):qH f v t:=yH.mpr (P7.mpr fun i=>(h i).hasFDerivAt)
lemma eM:sS R T_ aG:=by
 have a:sS R T_ (fun w:E3=>pX (w 1)):=xV.comp (P3 1).contDiff;have c:sS R T_ (fun w:E3=>w 2):=(P3 2).contDiff;have b:sS R T_ _:=xV.comp eL.neg;have d:sS R T_ _:=T8.comp c;have e:sS R T_ _:=BI.comp c;refine Y4.mpr fun i=>?_;fin_cases i
 · exact (a.mul b).mul d
 · exact b.mul e
 · exact b.mul (((a.mul (fP 0)).neg.mul e).add (((a.mul (fP 1)).sub sF).mul d))
lemma iJ:sS R T_ aQ:=by
 have a:sS R T_ (fun w:E3=>pX (w 1)):=xV.comp (P3 1).contDiff;have c:sS R T_ (fun w:E3=>w 2):=(P3 2).contDiff;have b:sS R T_ _:=xV.comp eL.neg;have d:sS R T_ _:=T8.comp c;have e:sS R T_ _:=BI.comp c;refine Y4.mpr fun i=>?_;fin_cases i
 · exact (a.neg.mul b).mul e
 · exact b.mul d
 · exact b.mul (((a.mul (fP 0)).neg.mul d).sub (((a.mul (fP 1)).sub sF).mul e))
lemma jT:sS R T_ cS:=by
 have b:sS R T_ (fun w:E3=>w 1):=(P3 1).contDiff;have a:sS R T_ (fun w:E3=>w 2):=(P3 2).contDiff;refine Y4.mpr fun i=>?_;fin_cases i
 · exact (xV.comp b).mul (T8.comp a)
 · exact BI.comp a
 · exact (T8.comp a).neg
lemma jU {f:E2->R} {w:E3} (b:rI R f (aE w)):qA R (fun u=>f (aE u)) w (S_ 0)=qA R f (aE w) (S_ 0)/\qA R (fun u=>f (aE u)) w (S_ 1)=pX (w 1)*qA R f (aE w) (S_ 1)/\qA R (fun u=>f (aE u)) w (S_ 2)=0:=by
 have c:qR aE ((P3 0).smulRight (pY 0 (1:R):E2)+(pZ 1).smulRight (pX (w 1)•(pY 1 (1:R):E2))) w:=eB fun i=>by
   fin_cases i
   · exact (P3 0).hasFDerivAt.congr_fderiv
      (rA fun v=>by simp)
   · exact (eD 1 (rQ (w 1))).congr_fderiv
      (rA fun v=>by simp[tO])
 have a:=(b.hasFDerivAt.comp w c).fderiv;refine ⟨?_,?_,?_⟩
 · have h:qA R (fun u=>f (aE u)) w (S_ 0)=_:=rP (sE vE a) (S_ 0);rw[h];simp
 · have h:qA R (fun u=>f (aE u)) w (S_ 1)=_:=rP (sE vE a) (S_ 1);rw[h];simp
 · have h:qA R (fun u=>f (aE u)) w (S_ 2)=_:=rP (sE vE a) (S_ 2);rw[h];simp
lemma lW (L:E3 →L[R] E3) {C:R} (e:0<=C) (h:∀ i j:F3,|L (S_ j) i|<=C):‖L‖<=3*C:=by
 refine wE L (by positivity) fun v=>?_
 have b:v=v 0•(pY 0 (1:R):E3)+v 1•S_ 1+v 2•S_ 2:=by ext i;fin_cases i<;>simp
 refine (vR (by positivity)).mpr fun i=>?_
 have c:L v i=v 0*L (S_ 0) i+v 1*L (S_ 1) i+v 2*L (S_ 2) i:=by
  have d:L v=v 0•L (S_ 0)+v 1•L (S_ 1)+v 2•L (S_ 2):=by
   conv_lhs=>rw[b]
   rw[zV,zV,vD,vD,vD]
  rw[d];simp only[zR,uX,rH]
 rw[qI,c]
 have a:∀ j:F3,|v j*L (S_ j) i|<=C*‖v‖:=fun j=>by
  rw[rF]
  calc
   |v j| * |L (S_ j) i|<=‖v‖*C:=
    rO (by simpa using vZ v j) (h i j) (qO _) (tD v)
   _=C*‖v‖:=tO _ _
 linarith[tN (v 0*L (S_ 0) i+v 1*L (S_ 1) i) (v 2*L (S_ 2) i),tN (v 0*L (S_ 0) i) (v 1*L (S_ 1) i),a 0,a 1,a 2]
lemma gQ (w:E3):pX (-aH w)<=2:=by
 have h:=(uG.mp (cT.2.2.1 (aE w) (cH w))).1
 have a:pX (-aH w)<=pX (1/2:R):=
  sI.mpr (by dsimp[aH] at*;linarith)
 have b:=uU (-1/2:R);have c:pX (1/2:R)*pX (-1/2:R)=1:=by rw[<-rC];norm_num
 nlinarith[qF (1/2:R)]
lemma oH {w:E3} {B:R} (i:0<B) (f:|w 1|<=B):
 let y:=pX (w 1)
 y<=pX B/\y* |bH w|<=1/\y* |bF w|<=1/\
 (∀ j:F3,|qA R (fun u=>pX (-aH u)) w (S_ j)|<=2*pX B)/\
 (∀(a:F2) (j:F3),|qA R (fun u=>pX (u 1)*qA R aM (aE u) (S_ a)) w
   (S_ j)|<=2*pX B):=by
 intro y;have D:=M5 i.le;have b:0<y:=qF (w 1);have k:y<=pX B:=sI.mpr (uG.mp f).2;have F:y⁻¹<=pX B:=by dsimp[y];rw[<-L4];exact sI.mpr (by linarith[(uG.mp f).1])
 have e:=cT.2.2.2.1 (aE w) (cH w);have h:=cT.2.2.2.2.1 (aE w) (cH w);have l:y* |bH w|<=1/50:=e 0;have G:y* |bF w|<=1/50:=e 1;refine ⟨k,by linarith,by linarith,fun j=>?_,fun a j=>?_⟩
 · have c:=jU ((dX (cH w)).differentiableAt (by simp))
   have n:qR (fun u=>pX (-aH u)) ((-pX (-aH w))•qA R aH w) w:=by
    have o:=(rQ (-aH w)).comp_hasFDerivAt (E:=E3) w
     (eL.differentiable (by simp) w).hasFDerivAt.neg
    exact o.congr_fderiv (rA fun v=>by simp)
   rw[n.fderiv];simp only[smul_apply,rH,rF,B4,qU (qF _)];have H:=gQ w;fin_cases j
   · change pX (-aH w)* |qA R (fun u=>aM (aE u)) w (S_ 0)|<=_;rw[c.1];have d:=qG l (inv_nonneg.mpr b.le);rw[<-uL,inv_mul_cancel₀ b.ne',yM] at d;dsimp[bH] at d;nlinarith[qF (-aH w),qO (bH w)]
   · change pX (-aH w)* |qA R (fun u=>aM (aE u)) w (S_ 1)|<=_;rw[c.2.1,rF,qU b];change pX (-aH w)*(pX (w 1)* |bF w|)<=_;nlinarith[qF (-aH w),qO (bF w)]
   · change pX (-aH w)* |qA R (fun u=>aM (aE u)) w (S_ 2)|<=_;rw[c.2.2,abs_zero,vS];positivity
 · set g:E2->R:=fun p=>qA R aM p (S_ a)
   have q:rI R g (aE w):=
    (((dX (cH w)).fderiv_right (m:=T_) (by simp)).clm_apply
     sU).differentiableAt (by simp)
   have c:=jU q;have r:=eD 1 (rQ (w 1))
   have s:qR (fun u:E3=>pX (u 1)*qA R aM (aE u) (S_ a)) _ w:=
    r.mul ((fP a).differentiable (by simp) w).hasFDerivAt
   rw[s.fderiv];simp only[add_apply,smul_apply,sJ,rH];fin_cases j
   · have t:((pY 0 (1:R):E3) 1)=0:=rfl;simp only[wM,tX,t,vS,wK];change |y*qA R (fun u=>g (aE u)) w (S_ 0)|<=_;rw[c.1,rF,qU b];have d:=qG (h a 0) (inv_nonneg.mpr b.le);have x:y⁻¹*(aE w 1^2* |qA R g (aE w) (S_ 0)|)=y* |qA R g (aE w) (S_ 0)|:=by change y⁻¹*(y^2*_)=_;field_simp[b.ne']
     rw[x] at d;nlinarith[qO (qA R g (aE w) (S_ 0))]
   · have z:((pY 1 (1:R):E3) 1)=1:=rfl;simp only[yR,tX,z,uW];change |y*qA R (fun u=>g (aE u)) w (S_ 1)+g (aE w)*y|<=_;rw[c.2.1];have J:|y*(pX (w 1)*qA R g (aE w) (S_ 1))|<=1/50:=by change |y*(y*_)|<=_;rw[<-uL,<-sq,rF,qU (sV b)];exact h a 1
     have K:|g (aE w)*y|<=1/50:=by rw[tO,rF,qU b];exact e a
     linarith[tN (y*(pX (w 1)*qA R g (aE w) (S_ 1))) (g (aE w)*y)]
   · have A:((pY 2 (1:R):E3) 1)=0:=rfl;simp only[show (⟨2,by omega⟩:F3)=2 from rfl,A,vS,wK];change |y*qA R (fun u=>g (aE u)) w (S_ 2)|<=_;rw[c.2.2,vS,abs_zero];positivity
lemma kX (B:R) (v:0<B):∃ C:R,0<C/\∀ w:E3,|w 1|<=B->(‖aG w‖<=C/\‖qA R aG w‖<=C)/\(‖aQ w‖<=C/\‖qA R aQ w‖<=C):=by
 refine ⟨100*pX (2*B),by positivity,fun w H=>?_⟩;have a0:=M5 v.le;have a1:pX B^2=pX (2*B):=by rw[sq,<-rC];ring_nf
 have m:∀(j:F3) {f g:E3->R},rI R f w->rI R g w->|qA R (fun u=>f u*g u) w (S_ j)|<=|qA R f w (S_ j)| * |g w|+|f w| * |qA R g w (S_ j)|:=fun j {f g} J K=>by have x:=rP (sE vE (J.hasFDerivAt.mul K.hasFDerivAt).fderiv) (S_ j);change qA R (fun u=>f u*g u) w (S_ j)=_ at x;rw[x];simp only[add_apply,smul_apply,rH];refine qE (tN _ _) ?_;rw[rF,rF];linarith
 have z:∀ a:R,
  let F:E3->E3:=fun u=>
   let y:=pX (u 1);let d:=pX (-aH u)
   ![y*d*qD (u 2+a),d*qC (u 2+a),d*(-(y*bH u)*qC (u 2+a)+(y*bF u-1)*qD (u 2+a))]
  ‖F w‖<=100*pX (2*B)/\‖qA R F w‖<=100*pX (2*B):=fun a=>by
  let F:E3->E3:=fun u=>
   let y:=pX (u 1);let d:=pX (-aH u)
   ![y*d*qD (u 2+a),d*qC (u 2+a),d*(-(y*bH u)*qC (u 2+a)+(y*bF u-1)*qD (u 2+a))]
  obtain ⟨L,N,a2,s,A⟩:=oH v H;have a3:=gQ w;have n:0<pX (w 1):=qF _;have e:0<pX (-aH w):=qF _;have t:|qD (w 2+a)|<=1:=uV _;have D:|qC (w 2+a)|<=1:=uA _;let b:E3->R:=fun u=> -(pX (u 1)*bH u);let c:E3->R:=fun u=>pX (u 1)*bF u-1;have a4:|b w|<=1:=by dsimp[b];rw[B4,rF,qU n];exact N
  have a5:|c w|<=2:=by
   dsimp[c];have:|pX (w 1)*bF w|<=1:=by rwa[rF,qU n]
   exact uG.mpr ⟨by linarith[(uG.mp this).1],by linarith[(uG.mp this).2]⟩
  have a6:|b w*qC (w 2+a)+c w*qD (w 2+a)|<=3:=by
   have u1:|b w*qC (w 2+a)|<=1:=by rw[rF];nlinarith[qO (qC (w 2+a))]
   have u2:|c w*qD (w 2+a)|<=2:=by rw[rF];nlinarith[qO (qD (w 2+a))]
   linarith[tN (b w*qC (w 2+a)) (c w*qD (w 2+a))]
  refine ⟨(vR (by positivity)).mpr fun i=>?_,
   qE (lW _ (show (0:R)<=30*pX (2*B) by positivity)
    fun i j=>?_) (by nlinarith[qF (2*B)])⟩
  · rw[qI];fin_cases i
    · change |pX (w 1)*pX (-aH w)*qD (w 2+a)|<=_;rw[rF,rF,qU n,qU e];have O:pX (w 1)*pX (-aH w)<=2*pX B:=by nlinarith
      have:pX (w 1)*pX (-aH w)* |qD (w 2+a)|<=2*pX B:=
       qE (D2 (by positivity) t) O
      nlinarith
    · change |pX (-aH w)*qC (w 2+a)|<=_;rw[rF,qU e];nlinarith[qO (qC (w 2+a))]
    · change |pX (-aH w)*(b w*qC (w 2+a)+c w*qD (w 2+a))|<=_;rw[rF,qU e];nlinarith[qO (b w*qC (w 2+a)+c w*qD (w 2+a))]
  · have h:rI R (fun u=>pX (-aH u)) w:=
     ((xV.comp eL.neg:sS R T_ _).differentiable (by simp) w)
    have l:rI R (fun u:E3=>pX (u 1)) w:=by fun_prop
    have o:rI R (fun u:E3=>qD (u 2+a)) w:=by fun_prop
    have p:rI R (fun u:E3=>qC (u 2+a)) w:=by fun_prop
    have q:rI R b w:=
     (l.mul ((fP 0).differentiable (by simp) w)).neg
    have r:rI R c w:=
     (l.mul ((fP 1).differentiable (by simp) w)).sub (V0 1)
    have P:rI R F w:=differentiableAt_pi.mpr fun k=>by
     fin_cases k
     · exact (l.mul h).mul o
     · exact h.mul p
     · exact h.mul ((q.mul p).add (r.mul o))
    have Q:qA R F w (S_ j) i=qA R (fun u=>F u i) w (S_ j):=by have:=((P3 i).hasFDerivAt.comp w P.hasFDerivAt).fderiv;exact (rP (sE vE this) (S_ j)).symm
    rw[Q]
    have a7:|qA R (fun u:E3=>pX (u 1)) w (S_ j)|<=pX B:=by
     rw[(eD 1 (rQ (w 1))).fderiv]
     fin_cases j<;>simp[qU n,L]<;>positivity
    have a8:|qA R (fun u:E3=>qD (u 2+a)) w (S_ j)|<=1:=by
     have E:=O3 (h₂:=qD) w (wA (w 2+a)) ((P3 2).hasFDerivAt.add_const a);change qR (fun u:E3=>qD (u 2+a)) _ w at E
     rw[E.fderiv];fin_cases j<;>simp[D]
    have a9:|qA R (fun u:E3=>qC (u 2+a)) w (S_ j)|<=1:=by
     have G:=O3 (h₂:=qC) w (wY (w 2+a)) ((P3 2).hasFDerivAt.add_const a);change qR (fun u:E3=>qC (u 2+a)) _ w at G
     rw[G.fderiv];fin_cases j<;>simp[t]
    fin_cases i
    · refine qE (m j (l.mul h) o) ?_;have S:=m j l h;simp only[qU n,qU e] at S
      have b0:|qA R (fun u=>pX (u 1)*pX (-aH u)) w (S_ j)|<=
       4*pX (2*B):=by nlinarith[s j]
      have b1:|pX (w 1)*pX (-aH w)|<=2*pX B:=by rw[rF,qU n,qU e];nlinarith
      nlinarith[qO (qD (w 2+a)),qO (pX (w 1)*pX (-aH w))]
    · refine qE (m j h p) ?_;rw[qU e];nlinarith[s j,qO (qC (w 2+a))]
    · refine qE (m j h ((q.mul p).add (r.mul o))) ?_
      have T:|qA R b w (S_ j)|<=2*pX B:=by
       have U:qR b _ w:=
        (l.mul ((fP 0).differentiable (by simp) w)).hasFDerivAt.neg
       have V:=rP (sE vE U.fderiv) (S_ j);rw[V,neg_apply,B4];exact A 0 j
      have W:|qA R c w (S_ j)|<=2*pX B:=by
       have X:qR c _ w:=
        (l.mul ((fP 1).differentiable (by simp) w)).hasFDerivAt.sub_const 1
       have Y:=rP (sE vE X.fderiv) (S_ j);rw[Y];exact A 1 j
      have b2:|qA R (fun u=>b u*qC (u 2+a)+c u*qD (u 2+a)) w (S_ j)|<=7*pX B:=by change |qA R ((b*fun u=>qC (u 2+a))+(c*fun u=>qD (u 2+a))) w (S_ j)|<=_;rw[fderiv_add (q.mul p) (r.mul o),add_apply];have p1:|qA R (b*fun u=>qC (u 2+a)) w (S_ j)|<=_:=m j q p;have p2:|qA R (c*fun u=>qD (u 2+a)) w (S_ j)|<=_:=m j r o;have q1:|qA R b w (S_ j)| * |qC (w 2+a)|<=2*pX B:=qE (D2 (qO _) D) T;have q2:|qA R c w (S_ j)| * |qD (w 2+a)|<=2*pX B:=qE (D2 (qO _) t) W;nlinarith[tN (qA R (b*fun u=>qC (u 2+a)) w (S_ j)) (qA R (c*fun u=>qD (u 2+a)) w (S_ j)),qO (qA R b w (S_ j)),qO (qA R c w (S_ j)),qO (qC (w 2+a)),qO (qD (w 2+a)),qO (b w),qO (c w)]
      rw[qU e];nlinarith[s j,qO (b w*qC (w 2+a)+c w*qD (w 2+a))]
 have Z:aG=fun u:E3=>
  let y:=pX (u 1);let d:=pX (-aH u)
  ![y*d*qD (u 2+0),d*qC (u 2+0),
   d*(-(y*bH u)*qC (u 2+0)+(y*bF u-1)*qD (u 2+0))]:=by
  ext u i;fin_cases i<;>simp[aG]
 have hH:aQ=fun u:E3=>
  let y:=pX (u 1);let d:=pX (-aH u)
  ![y*d*qD (u 2+qZ/2),d*qC (u 2+qZ/2),d*(-(y*bH u)*qC (u 2+qZ/2)+
    (y*bF u-1)*qD (u 2+qZ/2))]:=by
  ext u i;fin_cases i<;>(simp[aQ,CE,CF];try ring)
 exact ⟨by rw[Z];exact z 0,by rw[hH];exact z (qZ/2)⟩
lemma lX:∃ a:R->E3->E3,fO aG a:=kW aG (eM.of_le (D7.mpr IB)) (fun w=>by
   change |pX (-aH w)*qC (w 2)|<=2;rw[rF,qU (qF _)]
   nlinarith[gQ w,uA (w 2),qF (-aH w)])
  (fun B b=>by
   obtain ⟨C,c,h⟩:=kX B b
   exact ⟨C,c,fun w d=>(h w d).1⟩)
def aA:R->E3->E3:=tP lX
lemma aN:fO aG aA:=rK lX
lemma lY:∃ a:R->E3->E3,fO cS a:=kW cS (jT.of_le (D7.mpr IB))
  (fun w=>by change |qC (w 2)|<=2;linarith[uA (w 2)])
  (fun B b=>by
   refine ⟨10*pX B,by positivity,fun w c=>?_⟩;have g:=M5 b.le;have h:pX (w 1)<=pX B:=sI.mpr (uG.mp c).2
   refine ⟨(vR (by positivity)).mpr fun i=>?_,
    qE (lW _ (show (0:R)<=2*pX B by positivity)
     fun i j=>?_) (by linarith)⟩
   · rw[qI];fin_cases i
     · change |pX (w 1)*qD (w 2)|<=_;rw[rF,qU (qF _)];nlinarith[uV (w 2),qO (qD (w 2))]
     · change |qC (w 2)|<=_;linarith[uA (w 2)]
     · change |-qD (w 2)|<=_;rw[B4];linarith[uV (w 2)]
   · have d:qA R cS w (S_ j) i=qA R (fun u=>cS u i) w (S_ j):=by
      have:=((P3 i).hasFDerivAt.comp w
       (jT.differentiable (by simp) w).hasFDerivAt).fderiv
      exact (rP (sE vE this) (S_ j)).symm
     rw[d];fin_cases i
     · change |qA R (fun u:E3=>pX (u 1)*qD (u 2)) w (S_ j)|<=_;have e:qR (fun u:E3=>pX (u 1)*qD (u 2)) _ w:=(eD 1 (rQ (w 1))).mul (eD 2 (wA (w 2)));rw[e.fderiv]
       fin_cases j<;>simp[rF,qU (qF (w 1))]
       · positivity
       · nlinarith[uV (w 2),qO (qD (w 2))]
       · nlinarith[uA (w 2),qO (qC (w 2))]
     · change |qA R (fun u:E3=>qC (u 2)) w (S_ j)|<=_;rw[(eD 2 (wY (w 2))).fderiv]
       fin_cases j<;>simp
       · positivity
       · positivity
       · linarith[uV (w 2)]
     · change |qA R (fun u:E3=> -qD (u 2)) w (S_ j)|<=_;have f:qR (fun u:E3=> -qD (u 2)) _ w:=(eD 2 (wA (w 2))).neg;rw[f.fderiv]
       fin_cases j<;>simp
       · positivity
       · positivity
       · linarith[uA (w 2)])
def bR:R->E3->E3:=tP lY
lemma dR:fO cS bR:=rK lY
def bK (k:ℤ) (w:E3):E3:=![w 0,w 1,w 2+(k:R)*(2*qZ)]
def bS (w:E3):E3:=![w 0,w 1,w 2+qZ]
def cN (γ:aU) (z:C):R:=
 let A:=bC γ.1
 if 0<A 1 0 then -2*yX ((A 1 0:C)*z+(A 1 1:C))
 else if A 1 0<0 then -2*yX (-((A 1 0:C)*z+(A 1 1:C)))
 else 0
def bD (γ:aU) (w:E3):E3:=
 let a:=aC γ (aS w)
 ![a.1.re,rG a.1.im,w 2+cN γ (aS w).1]
lemma jV (γ:aU) (z:H2):
 let a:C:=((bC γ.1 1 0:R):C)*z.1+((bC γ.1 1 1:R):C)
 qD (cN γ z.1)=(a^(-2:ℤ)).re*uY a/\
 qC (cN γ z.1)=(a^(-2:ℤ)).im*uY a:=by
 intro a;have c:a≠0:=dV (bC γ.1) (dJ γ) z
 have e:∀ b:C,b≠0->G0 (((-2*yX b:R):C)*qW)=b^(-2:ℤ)*(uY b:C):=fun b f=>by
  have g:(‖b‖:C)≠0:=zP.mpr (norm_ne_zero_iff.mpr f)
  have k:G0 ((yX b:C)*qW)=b/(‖b‖:C):=
   (eq_div_iff g).mpr (by rw[tO];exact GO b)
  rw[show ((-2*yX b:R):C)*qW=
   (-2:ℤ)*((yX b:C)*qW) by push_cast;ring,
   KA,k,zE,show (2:ℤ)=((2:ℕ):ℤ) from rfl,
   Q8,uJ]
  push_cast;field_simp[f,g]
 have d:G0 (((cN γ z.1:R):C)*qW)=a^(-2:ℤ)*(uY a:C):=by
  dsimp only[cN];split_ifs with h1 h2
  · exact e a c
  · rw[e (-a) (neg_ne_zero.mpr c),EQ];congr 1;rw[zE,zE,show (2:ℤ)=((2:ℕ):ℤ) from rfl,Q8,Q8,neg_sq]
  · have h:bC γ.1 1 0=0:=by linarith
    have l:bC γ.1 1 1≠0:=fun m=>c (by simp[a,h,m]);simp only[EC,J8,KX,a,h,xE,zE,show (2:ℤ)=((2:ℕ):ℤ) from rfl,Q8,JN];push_cast;field_simp[zP.mpr l]
 rw[G3,<-zJ,<-zK] at d;have i:=sE HR d;have j:=sE AM d;simp only[B6,yD,tT,tU,vP,vC,vS,uW,tZ,wK] at i;simp only[wQ,uZ,tT,tU,vP,vC,vS,uW,wK,xE] at j;exact ⟨i,j⟩
lemma iY (γ:aU) (w:E3):∃ L:E3 →L[R] E3,qR (bD γ) L w/\L (aG w)=aG (bD γ w)/\L (aQ w)=aQ (bD γ w)/\L (aP w)=aP (bD γ w)/\L (cS w)=cS (bD γ w)/\L.toLinearMap.det=pX ((bD γ w) 1-w 1):=by
 let A:=bC γ.1;set z:=aS w;set p:=aE w;have hp:0<p 1:=cH w;let e:ℂ:=(A 1 0:ℂ)*z.1+(A 1 1:ℂ);have H:e≠0:=dV A (dJ γ) z;set c:=uY e;have f:0<c:=zG.mpr H;set a:=cN γ z.1;have J:=jV γ z;have K:(e^(-2:ℤ)).re=qD a/c:=(eq_div_iff f.ne').mpr J.1.symm;have N:(e^(-2:ℤ)).im=qC a/c:=(eq_div_iff f.ne').mpr J.2.symm;set g:=aC γ z;have a1:g.1.im=p 1/c:=by have n:=fU A (dJ γ) z;have c3:z.1.im=p 1:=rP (bX w) 1;rwa[c3] at n
 obtain ⟨s,t,V,_⟩:=gJ γ hp
 let j:E3 →L[R] E2:=(P3 0).smulRight
   (pY 0 (1:R):E2)+
  (pZ 1).smulRight (pX (w 1)•(pY 1 (1:R):E2))
 have c4:qR aE j w:=eB fun i=>by
  fin_cases i
  · exact (P3 0).hasFDerivAt.congr_fderiv
     (rA fun v=>by simp[j])
  · exact (eD 1 (rQ (w 1))).congr_fderiv
     (rA fun v=>by simp[j,tO])
 have a2:qR (fun u=>aB (aC γ (aS u))) (s.comp j) w:=(t.comp w c4).congr_of_eventuallyEq (qQ fun u=>by
   change aB (aC γ (aS u))=aB (aC γ (B_ (aE u)))
   rw[<-bX u,aB.left_inv trivial])
 let a3:E3 →L[R] R:=(P2 0).comp (s.comp j);let W:E3 →L[R] R:=g.1.im⁻¹ •((P2 1).comp (s.comp j));have c5:qR (fun u=>(aC γ (aS u)).1.re) a3 w:=(P2 0).hasFDerivAt.comp w a2;have c6:qR (fun u=>rG (aC γ (aS u)).1.im) W w:=by have hc:qR (fun u=>rG (aC γ (aS u)).1.im) _ w:=O3 w (J1 g.2.ne') ((P2 1).hasFDerivAt.comp w a2);exact hc.congr_fderiv (rA fun v=>by simp[W,g,z])
 let k:E3 →L[R] ℂ:=xU.comp (pZ 0)+((sY R ℂ).flip (((pX (w 1):R):ℂ)*qW)).comp
    (xU.comp (pZ 1))
 have c7:qR (fun u:E3=>(aS u).1) k w:=by have n:=xU.hasFDerivAt.comp w (P3 0).hasFDerivAt;have l:=((sY R ℂ).flip qW).hasFDerivAt.comp w (xU.hasFDerivAt.comp w ((rQ (w 1)).comp_hasFDerivAt w (pZ 1).hasFDerivAt));exact (n.add l).congr_fderiv (rA fun v=>by simp[k];ring)
 let x:E3 →L[R] R:=(-2:R)•(I6.comp ((sY R ℂ ((A 1 0:ℂ)/e)).comp k))
 have c8:qR (fun u=>cN γ (aS u).1) x w:=by
  have a4:∀ m:R,(∀ u:E3,(m:ℂ)*((A 1 0:ℂ)*(aS u).1+(A 1 1:ℂ))∈BJ)->m≠0->qR (fun u=> -2*yX ((m:ℂ)*((A 1 0:ℂ)*(aS u).1+(A 1 1:ℂ)))) x w:=fun m c9 d0=>by
   have d1:qR (fun u=>(m:ℂ)*((A 1 0:ℂ)*(aS u).1+(A 1 1:ℂ))) ((sY R ℂ ((m:ℂ)*(A 1 0:ℂ))).comp k) w:=((sY R ℂ (m:ℂ)).hasFDerivAt.comp w (((sY R ℂ (A 1 0:ℂ)).hasFDerivAt.comp w c7).add_const _)).congr_fderiv
     (rA fun v=>by simp[uL])
   have d2:=((CU (c9 w)).hasFDerivAt.restrictScalars R).comp w d1
   refine ((I6.hasFDerivAt.comp w d2).const_mul (-2:R)|>.congr_of_eventuallyEq
    (qQ fun u=>by simp[DR])).congr_fderiv
    (rA fun v=>?_)
   simp only[x,smul_apply,sA,EH,GP,N4,M7,rH];congr 2;have d3:(m:ℂ)≠0:=zP.mpr d0;have d4:(A 1 0:ℂ)*(aS w).1+(A 1 1:ℂ)=e:=rfl;rw[d4];field_simp[d3,H]
  dsimp only[cN];split_ifs with l h2
  · have X:∀ u:E3,(((1:R):ℂ)*((A 1 0:ℂ)*(aS u).1+(A 1 1:ℂ))).im=A 1 0*pX (u 1):=fun u=>by have:=rP (bX u) 1;change (aS u).1.im=pX (u 1) at this;simp[uZ,this]
    exact (a4 1 (fun u=>F6.mpr (D1
     (by rw[X u];exact (J2 l (qF (u 1))).ne')))
     tM).congr_of_eventuallyEq (qQ fun u=>by simp[A])
  · have X:∀ u:E3,(((-1:R):ℂ)*((A 1 0:ℂ)*(aS u).1+(A 1 1:ℂ))).im=(-A 1 0)*pX (u 1):=fun u=>by have:=rP (bX u) 1;change (aS u).1.im=pX (u 1) at this;simp[uZ,this]
    exact (a4 (-1) (fun u=>F6.mpr (D1
     (by rw[X u];exact (J2 (neg_pos.mpr h2) (qF (u 1))).ne')))
     (by norm_num)).congr_of_eventuallyEq (qQ fun u=>by simp[A])
  · have d5:A 1 0=0:=by linarith
    exact (uF (0:R) w).congr_fderiv
     (rA fun v=>by simp[x,d5])
 let d6:E3 →L[R] R:=P3 2+x;let L:E3 →L[R] E3:=T6 fun i=>if i=0 then a3 else if i=1 then W else d6
 have d7:qR (bD γ) L w:=eB fun i=>by
  fin_cases i
  · exact c5
  · exact c6
  · exact (P3 2).hasFDerivAt.add c8
 have O:pX (w 1)≠0:=(qF _).ne'
 have o:∀ v:E3,L v 0=(qD a*v 0-qC a*(pX (w 1)*v 1))/c/\L v 1=(qC a*v 0+qD a*(pX (w 1)*v 1))/pX (w 1)/\L v 2=v 2-2*A 1 0*((A 1 0*w 0+A 1 1)*(pX (w 1)*v 1)-(A 1 0*pX (w 1))*v 0)/c:=by
  intro v
  have a5:j v=![v 0,pX (w 1)*v 1]:=by ext i;fin_cases i<;>simp[j,tO]
  have a6:=V ![v 0,pX (w 1)*v 1];have B:((A 1 0:ℂ)*((p 0:ℂ)+(p 1:ℂ)*qW)+(A 1 1:ℂ))^(-2:ℤ)=e^(-2:ℤ):=rfl;refine ⟨?_,?_,?_⟩
  · change (s (j v)) 0=_;rw[a5,a6,B,K,N];simp only[rM,rW];field_simp[f.ne']
  · change g.1.im⁻¹*(s (j v)) 1=_;have d8:p 1=pX (w 1):=rfl;rw[a5,a6,B,K,N,a1,d8];simp only[rM,rW];field_simp[f.ne',O]
  · change v 2+(-2)*((A 1 0:ℂ)/e*k v).im=_;have d9:(A 1 0:ℂ)/e*k v=((A 1 0:ℂ)*(starRingEnd ℂ e)*k v)/(c:ℂ):=by have Y:e*starRingEnd ℂ e=(c:ℂ):=KY e;field_simp[H,zP.mpr f.ne'];linear_combination (A 1 0:ℂ)*k v*Y.symm
    rw[d9,DL];have P:z.1.re=w 0:=rP (bX w) 0;have Q:z.1.im=pX (w 1):=rP (bX w) 1;have e0:((A 1 0:ℂ)*(starRingEnd ℂ e)*k v).im=A 1 0*((A 1 0*w 0+A 1 1)*(pX (w 1)*v 1)-(A 1 0*pX (w 1))*v 0):=by simp[e,k,yD,uZ,P,Q,V9];ring
    rw[e0];ring
 set R_d:=A 1 0*w 0+A 1 1;set I_d:=A 1 0*pX (w 1)
 have a7:e=(R_d:ℂ)+(I_d:ℂ)*qW:=by
  have P:z.1.re=w 0:=rP (bX w) 0;have Q:z.1.im=pX (w 1):=rP (bX w) 1;refine X7 ?_ ?_
  · simp[e,R_d,I_d,B6,yD,P,Q]
  · simp[e,R_d,I_d,wQ,uZ,P,Q,V9]
 have a8:c=R_d^2+I_d^2:=by dsimp only[c];rw[a7,BQ]
 have a9:e^(-2:ℤ)=(((R_d^2-I_d^2:R):ℂ)-((2*R_d*I_d:R):ℂ)*qW)/((c^2:R):ℂ):=by
  have Y:e*((R_d:ℂ)-(I_d:ℂ)*qW)=(c:ℂ):=by rw[a7,a8];push_cast;linear_combination -(I_d:ℂ)^2*JA
  have e1:e^2*((R_d:ℂ)-(I_d:ℂ)*qW)^2=((c:ℂ))^2:=by rw[<-mul_pow,Y]
  have l:(((R_d^2-I_d^2:R):ℂ)-((2*R_d*I_d:R):ℂ)*qW)=((R_d:ℂ)-(I_d:ℂ)*qW)^2:=by push_cast;linear_combination -(I_d:ℂ)^2*JA
  rw[zE,show (2:ℤ)=((2:ℕ):ℤ) from rfl,Q8,l,KJ];field_simp[H,zP.mpr f.ne'];exact e1.symm
 have e2:qD a=(R_d^2-I_d^2)/c:=by
  have h:=J.1;rw[a9] at h;rw[JO] at h
  have D:(((R_d^2-I_d^2:R):ℂ)-((2*R_d*I_d:R):ℂ)*qW).re=
   R_d^2-I_d^2:=by simp only[zC,tT,yD,tU,vP,vC,vS,uW,tZ]
  rw[D] at h;rw[h];dsimp only[c,e,A];field_simp[f.ne']
 have e3:qC a= -(2*R_d*I_d)/c:=by
  have h:=J.2;rw[a9] at h;rw[DL] at h
  have hi:(((R_d^2-I_d^2:R):ℂ)-((2*R_d*I_d:R):ℂ)*qW).im=
   -(2*R_d*I_d):=by simp only[zD,tU,uZ,tT,vP,vC,vS,uW,wK,FS]
  rw[hi] at h;rw[h];dsimp only[c,e,A];field_simp[f.ne']
 have b0:aE (bD γ w)=aB g:=by
  ext i;fin_cases i
  · rfl
  · change pX (rG g.1.im)=g.1.im;exact vJ g.2
 have b1:aH (bD γ w)=aH w:=by dsimp only[aH];rw[b0,cT.2.1 γ z,bX]
 have b2:bH w=(qD a*bH (bD γ w)+qC a*bF (bD γ w))/c/\bF w=(-qC a*bH (bD γ w)+qD a*bF (bD γ w))/c:=by
  set q:=aB∘aC γ∘B_;have Z:q p=aE (bD γ w):=by rw[b0];dsimp only[q,wX,p,z];rw[<-bX w,aB.left_inv trivial]
  have b3:(aM∘q) =ᶠ[nhds p] aM:=by
   filter_upwards [aB.open_target.mem_nhds hp] with r D
   change aM (aB (aC γ (B_ r)))=aM r;rw[cT.2.1 γ (B_ r),aB.right_inv D]
  have b4:rI R aM (q p):=
   (dX (by rw[Z];exact cH _)).differentiableAt (by simp)
  have n:=kS aM q p b4 t.differentiableAt 0;have l:=kS aM q p b4 t.differentiableAt 1;have B:((A 1 0:ℂ)*((p 0:ℂ)+(p 1:ℂ)*qW)+(A 1 1:ℂ))^(-2:ℤ)=e^(-2:ℤ):=rfl;rw[b3.fderiv_eq,t.fderiv,sT,V (S_ 0),Z,B,K,N] at n;rw[b3.fderiv_eq,t.fderiv,sT,V (S_ 1),Z,B,K,N] at l;simp only[A2,tX,↓reduceIte,tM,L0,uW,vS,tZ,wK,FS,xE,rM,rW] at n l;exact ⟨by dsimp[bH,bF];rw[n];ring,by dsimp[bH,bF];rw[l];ring⟩
 have b5:∀ b:R, -qD b-2*A 1 0*(R_d*(pX (w 1)*qC b)-I_d*(pX (w 1)*qD b))/c= -qD (b+a):=fun b=>by rw[T9,e2,e3];field_simp[f.ne'];rw[a8];dsimp only[R_d,I_d];ring
 have S:pX ((bD γ w) 1)=pX (w 1)/c:=by change pX (rG g.1.im)=_;rw[vJ g.2,a1];rfl
 have T:(bD γ w) 2=w 2+a:=rfl
 have b6:∀ b:R,
  let d:=pX (-aH w);let y:=pX (w 1)
  L ![y*d*qD b,d*qC b,d*(-(y*bH w)*qC b+(y*bF w-1)*qD b)]=![(y/c)*d*qD (b+a),d*qC (b+a),d*(-((y/c)*bH (bD γ w))*qC (b+a)+
     ((y/c)*bF (bD γ w)-1)*qD (b+a))]:=fun b=>by
  let d:=pX (-aH w);let y:=pX (w 1);set v:E3:=![y*d*qD b,d*qC b,d*(-(y*bH w)*qC b+(y*bF w-1)*qD b)];obtain ⟨E,F,G⟩:=o v;ext i;fin_cases i
  · change L v 0=_;rw[E];simp only[v,rM,rW,T9];dsimp[y];ring
  · change L v 1=_;rw[F];simp only[v,rM,rW,AB];dsimp[y];field_simp[O];ring
  · change L v 2=_;rw[G];have e4:v 0=y*d*qD b:=rfl;have e5:v 1=d*qC b:=rfl;have e6:v 2=d*(-(y*bH w)*qC b+(y*bF w-1)*qD b):=rfl;rw[e4,e5,e6,b2.1,b2.2];have b7:=sE (d*· ) (b5 b);have b8:d*(-(y*((qD a*bH (bD γ w)+qC a*bF (bD γ w))/c))*qC b+y*((-qC a*bH (bD γ w)+qD a*bF (bD γ w))/c)*qD b)=d*(-((y/c)*bH (bD γ w))*qC (b+a)+((y/c)*bF (bD γ w))*qD (b+a)):=by rw[AB,T9];field_simp[f.ne'];ring
    dsimp only[y,R_d,I_d] at b7 b8⊢
    have b9:d*(-(pX (w 1)*((qD a*bH (bD γ w)+qC a*bF (bD γ w))/c))*qC b+(pX (w 1)*((-qC a*bH (bD γ w)+qD a*bF (bD γ w))/c)-1)*qD b)+(-2)*(A 1 0*(R_d*(pX (w 1)*(d*qC b))-I_d*(pX (w 1)*d*qD b)))/c=d*(-(pX (w 1)/c*bH (bD γ w))*qC (b+a)+(pX (w 1)/c*bF (bD γ w)-1)*qD (b+a)):=by
     have a0:c≠0:=f.ne';have e7:d*(-qD b)*c+(-2)*(A 1 0*((A 1 0*w 0+A 1 1)*(pX (w 1)*(d*qC b))-A 1 0*pX (w 1)*(pX (w 1)*d*qD b)))=d*(-qD (b+a))*c:=by have:=sE (· *c) b7;field_simp[a0] at this⊢;linarith
     have e8:d*(-(pX (w 1)*(qD a*bH (bD γ w)+qC a*bF (bD γ w)))*qC b+pX (w 1)*(-qC a*bH (bD γ w)+qD a*bF (bD γ w))*qD b)=d*(-(pX (w 1)*bH (bD γ w))*qC (b+a)+(pX (w 1)*bF (bD γ w))*qD (b+a)):=by have:=sE (· *c) b8;field_simp[a0] at this⊢;linarith
     dsimp only[R_d,I_d];field_simp[a0];linear_combination e7+e8
    change _=d*(-((y/c)*bH (bD γ w))*qC (b+a)+((y/c)*bF (bD γ w)-1)*qD (b+a));dsimp only[d,y,R_d,I_d] at b9⊢;rw[<-b9];ring
 refine ⟨L,d7,?_,?_,?_,?_,?_⟩
 · simpa only[aG,b1,S,T] using b6 (w 2)
 · have U:=b6 (w 2+qZ/2);rw[show w 2+qZ/2+a=(w 2+a)+qZ/2 by ring] at U;simp only[CE,CF] at U
   have hl:(![pX (w 1)*pX (-aH w)* -qC (w 2),pX (-aH w)*qD (w 2),pX (-aH w)*(-(pX (w 1)*bH w)*qD (w 2)+(pX (w 1)*bF w-1)* -qC (w 2))]:E3)=aQ w:=by ext i;fin_cases i<;>(simp[aQ];try ring)
   have D:(![pX (w 1)/c*pX (-aH w)* -qC (w 2+a),pX (-aH w)*qD (w 2+a),pX (-aH w)*(-(pX (w 1)/c*bH (bD γ w))*qD (w 2+a)+(pX (w 1)/c*bF (bD γ w)-1)* -qC (w 2+a))]:E3)=aQ (bD γ w):=by ext i;fin_cases i<;>(simp[aQ,b1,S,T];try ring)
   rw[hl,D] at U;exact U
 · obtain ⟨E,F,G⟩:=o (aP w);ext i;fin_cases i
   · change L (aP w) 0=0;rw[E];simp[aP]
   · change L (aP w) 1=0;rw[F];simp[aP]
   · change L (aP w) 2=1;rw[G];simp[aP]
 · obtain ⟨E,F,G⟩:=o (cS w);ext i;fin_cases i
   · change L (cS w) 0=_;rw[E];simp[cS,S,T,T9];ring
   · change L (cS w) 1=_;rw[F];simp[cS,T,AB];field_simp[O];ring
   · change L (cS w) 2= -qD (w 2+a);rw[G];have:=b5 (w 2);dsimp[cS,R_d,I_d] at this⊢;exact this
 · rw[<-tY,X6];have c0:=o (S_ 0);have c1:=o (S_ 1);have c2:=o (S_ 2);simp only[uI,wW,c0.1,c0.2.1,c0.2.2,c1.1,c1.2.1,c1.2.2,c2.1,c2.2.1,c2.2.2];have e9:(pY 0 (1:R):E3) 0=1:=rfl;have f0:(pY 0 (1:R):E3) 1=0:=rfl;have f1:(pY 0 (1:R):E3) 2=0:=rfl;have f2:(pY 1 (1:R):E3) 0=0:=rfl;have f3:(pY 1 (1:R):E3) 1=1:=rfl;have f4:(pY 1 (1:R):E3) 2=0:=rfl;have f5:(pY 2 (1:R):E3) 0=0:=rfl;have f6:(pY 2 (1:R):E3) 1=0:=rfl;have f7:(pY 2 (1:R):E3) 2=1:=rfl;simp only[e9,f0,f1,f2,f3,f4,f5,f6,f7,vS,uW,tZ,FS,wK,xE,zero_div];rw[IY,S];field_simp[f.ne',O];linear_combination sG a
lemma gR (k:ℤ) (t:R) (w:E3):aA t (bK k w)=bK k (aA t w):=by
 have a:∀ u,aG (bK k u)=aG u:=fun u=>by
  have b:aE (bK k u)=aE u:=by ext i;fin_cases i<;>rfl
  have c:(bK k u) 1=u 1:=rfl;have e:(bK k u) 2=u 2+(k:R)*(2*qZ):=rfl;ext i;dsimp only[aG,aH,bH,bF];rw[b,c,e,xW,xX]
 have f:∀ s,qH (fun r=>bK k (aA r w)) (aG (bK k (aA s w))) s:=fun s=>by
  rw[a];refine iX fun i=>?_;have hi:=(P3 i).hasFDerivAt.comp_hasDerivAt s (aN.d s w);fin_cases i
  · exact hi
  · exact hi
  · simpa[bK] using hi.add_const ((k:R)*(2*qZ))
 exact ((aN.u (qO t) (fun s _=>f s) t (uG.mp tE)).trans
  (by rw[aN.z])).symm
lemma oI (k:ℤ) (t:R) (w:E3):bR t (bK k w)=bK k (bR t w):=by
 have a:∀ s,qH (fun r=>bK k (bR r w)) (cS (bK k (bR s w))) s:=fun s=>by
  have b:cS (bK k (bR s w))=cS (bR s w):=by simp[cS,bK,xW,xX]
  rw[b];refine iX fun i=>?_;have hi:=(P3 i).hasFDerivAt.comp_hasDerivAt s (dR.d s w);fin_cases i
  · exact hi
  · exact hi
  · simpa[bK] using hi.add_const ((k:R)*(2*qZ))
 exact ((dR.u (qO t) (fun s _=>a s) t (uG.mp tE)).trans
  (by rw[dR.z])).symm
lemma oJ (w:E3):aG (bS w)= -aG w:=by
 have a:aE (bS w)=aE w:=by ext i;fin_cases i<;>rfl
 have b:(bS w) 1=w 1:=rfl;have c:(bS w) 2=w 2+qZ:=rfl;ext i;dsimp only[aG,aH,bH,bF,FI];rw[a,b,c,M8,M9];fin_cases i
 · dsimp only[wM,tX,rM];ring
 · dsimp only[yR,tX,rW,rM];ring
 · show pX (-aM (aE w))*(-(pX (w 1)*bH (bS w))* -qC (w 2)+(pX (w 1)*bF (bS w)-1)* -qD (w 2))= -(pX (-aM (aE w))*(-(pX (w 1)*bH w)*qC (w 2)+(pX (w 1)*bF w-1)*qD (w 2)))
   dsimp only[bH,bF];rw[a];ring
lemma pU (w:E3):aQ (bS w)= -aQ w:=by
 have a:aE (bS w)=aE w:=by ext i;fin_cases i<;>rfl
 have b:(bS w) 1=w 1:=rfl;have c:(bS w) 2=w 2+qZ:=rfl;ext i;dsimp only[aQ,aH,bH,bF,FI];rw[a,b,c,M8,M9];fin_cases i
 · dsimp only[wM,tX,rM];ring
 · dsimp only[yR,tX,rW,rM];ring
 · show pX (-aM (aE w))*(-(pX (w 1)*bH (bS w))* -qD (w 2)-(pX (w 1)*bF (bS w)-1)* -qC (w 2))= -(pX (-aM (aE w))*(-(pX (w 1)*bH w)*qD (w 2)-(pX (w 1)*bF w-1)*qC (w 2)))
   dsimp only[bH,bF];rw[a];ring
lemma jW (t:R) (w:E3):aA t (bS w)=bS (aA (-t) w):=by
 have a:∀ s,qH (fun r=>bS (aA (-r) w)) (aG (bS (aA (-s) w))) s:=fun s=>by
  rw[oJ];have b:=(aN.d (-s) w).scomp s (hasDerivAt_neg s);refine iX fun i=>?_;have hi:=(P3 i).hasFDerivAt.comp_hasDerivAt s b;fin_cases i
  · exact hi.congr_deriv (by simp)
  · exact hi.congr_deriv (by simp)
  · exact (hi.add_const qZ).congr_deriv (by simp)
 exact ((aN.u (qO t) (fun s _=>a s) t (uG.mp tE)).trans
  (by simp[aN.z])).symm
lemma lZ (γ:aU) (t:R) (w:E3):aA t (bD γ w)=bD γ (aA t w):=by
 have a:∀ s,qH (fun r=>bD γ (aA r w)) (aG (bD γ (aA s w))) s:=fun s=>by obtain ⟨L,b,c,_,_,_,_⟩:=iY γ (aA s w);rw[<-c];exact b.comp_hasDerivAt s (aN.d s w)
 exact ((aN.u (qO t) (fun s _=>a s) t (uG.mp tE)).trans
  (by rw[aN.z])).symm
lemma oK (γ:aU) (t:R) (w:E3):bR t (bD γ w)=bD γ (bR t w):=by
 have a:∀ s,qH (fun r=>bD γ (bR r w)) (cS (bD γ (bR s w))) s:=fun s=>by obtain ⟨L,b,_,_,_,c,_⟩:=iY γ (bR s w);rw[<-c];exact b.comp_hasDerivAt s (dR.d s w)
 exact ((dR.u (qO t) (fun s _=>a s) t (uG.mp tE)).trans
  (by rw[dR.z])).symm
def aW (g:aU×ℤ) (w:E3):E3:=bK g.2 (bD g.1 w)
lemma oL (w:E3):bD 1 w=w:=by
 have a:bC (1:aU).1 1 0=0:=by change bC eJ 1 0=0;rw[lL];rfl
 ext i;fin_cases i
 · change (aC 1 (aS w)).1.re=w 0;rw[dH];simp[aS]
 · change rG (aC 1 (aS w)).1.im=w 1;rw[dH,show (aS w).1.im=pX (w 1) from rP (bX w) 1,zQ]
 · change w 2+cN 1 (aS w).1=w 2;simp[cN,a]
lemma oM (γ₁ γ₂:aU) (w:E3):∃ k:ℤ,bD γ₁ (bD γ₂ w)=bK k (bD (γ₁*γ₂) w):=by
 set z:=aS w
 have c:aS (bD γ₂ w)=aC γ₂ z:=uQ (by
   change ((aC γ₂ z).1.re:C)+((pX (rG (aC γ₂ z).1.im):R):C)*qW=_
   rw[vJ (aC γ₂ z).2,yV])
 have e:∀(b:R) (d:C),qD b=(d^(-2:ℤ)).re*uY d/\qC b=(d^(-2:ℤ)).im*uY d->G0 ((b:C)*qW)=d^(-2:ℤ)*(uY d:C):=fun b d ⟨hc,hs⟩=>by
   rw[G3,<-zJ,<-zK,hc,hs];refine X7 ?_ ?_
   · simp only[B6,yD,tT,tU,vP,vC,vS,uW,tZ,wK]
   · simp only[wQ,uZ,tT,tU,vP,vC,vS,uW,wK,xE]
 set a:C:=((bC γ₂.1 1 0:R):C)*z.1+((bC γ₂.1 1 1:R):C);set g:C:=((bC γ₁.1 1 0:R):C)*(aC γ₂ z).1+((bC γ₁.1 1 1:R):C);set f:C:=((bC (γ₁*γ₂).1 1 0:R):C)*z.1+((bC (γ₁*γ₂).1 1 1:R):C);have h:g*a=f:=by have j:a≠0:=dV (bC γ₂.1) (dJ γ₂) z;have l:bC (γ₁*γ₂).1=bC γ₁.1*bC γ₂.1:=kJ γ₁.1 γ₂.1;dsimp[f];rw[l];change ((bC γ₁.1 1 0:C)*(((bC γ₂.1 0 0:C)*z.1+(bC γ₂.1 0 1:C))/a)+(bC γ₁.1 1 1:C))*a=_;simp only[A6,sT];push_cast;field_simp[j];dsimp[a];ring
 have m:G0 (((cN γ₂ z.1+cN γ₁ (aC γ₂ z).1:R):C)*qW)=G0 (((cN (γ₁*γ₂) z.1:R):C)*qW):=by rw[EO,add_mul,LA,e _ a (jV γ₂ z),e _ g (jV γ₁ (aC γ₂ z)),e _ f (jV (γ₁*γ₂) z),<-h,ER,EP,mul_zpow];ring
 obtain ⟨k,n⟩:=E9.mp m;have o:cN γ₂ z.1+cN γ₁ (aC γ₂ z).1=cN (γ₁*γ₂) z.1+(k:R)*(2*qZ):=by simpa[uL] using sE AM n
 refine ⟨k,?_⟩;ext i;fin_cases i
 · change (aC γ₁ (aS (bD γ₂ w))).1.re=(aC (γ₁*γ₂) z).1.re;rw[c,dK]
 · change rG (aC γ₁ (aS (bD γ₂ w))).1.im=rG (aC (γ₁*γ₂) z).1.im;rw[c,dK]
 · change (w 2+cN γ₂ z.1)+cN γ₁ (aS (bD γ₂ w)).1=(w 2+cN (γ₁*γ₂) z.1)+(k:R)*(2*qZ);rw[c];linarith
lemma oN (g:aU×ℤ) (w:E3):∃ a:aU×ℤ,aW a (aW g w)=w:=by
 obtain ⟨k,b⟩:=oM g.1⁻¹ g.1 w;refine ⟨(g.1⁻¹, -(g.2+k)),?_⟩
 have c:bD g.1⁻¹ (bK g.2 (bD g.1 w))=bK g.2 (bD g.1⁻¹ (bD g.1 w)):=by ext i;fin_cases i<;>(dsimp only[bD,bK,aS];simp only[tX,rM,rW,Y9];try ring)
 dsimp[aW];rw[c,b,inv_mul_cancel,oL]
 ext i;fin_cases i<;>(simp only[bK,tX,rM,rW,Y9];try (push_cast;ring))
def aO (w:E3):R:=pX (2*aH w-w 1)
def cF (w:E3):R:=pX (-w 1)
lemma oO (t:R) (w:E3):aO (aA t w)*(qA R (aA t) w).toLinearMap.det=aO w:=by
 have p:∀ u:E3,(qA R aG u (S_ 0) 0+qA R aG u (S_ 1) 1+qA R aG u (S_ 2) 2)+qA R (fun v:E3=>2*aH v-v 1) u (aG u)=0:=fun u=>by
  have a:=jU ((dX (cH u)).differentiableAt (by simp))
  have e:∀(i j:F3) {g:R->R} {d:R},(∀ s,aG (u+s•S_ j) i=g s)->qH g d 0->qA R aG u (S_ j) i=d:=fun i j {_ _} q x=>by
   have y:qH (fun s:R=>aG (u+s•S_ j) i) (qA R aG u (S_ j) i) 0:=by
    have f:qH (fun s:R=>u+s•(pY j (1:R):E3)) (S_ j) 0:=by simpa using ((rZ (0:R)).smul_const (pY j (1:R):E3)).const_add u
    have A:qH (fun s:R=>aG (u+s•S_ j)) (qA R aG u (S_ j)) 0:=by
     have B:=tV (0:R)
      (eM.differentiable (by simp) (u+(0:R)•S_ j)).hasFDerivAt f
     rwa[CN,wK] at B
    exact (P3 i).hasFDerivAt.comp_hasDerivAt 0 A
   exact y.unique (x.congr_of_eventuallyEq (qQ q))
  have l:∀ j:F3,qH (fun s:R=>pX (-aH (u+s•S_ j))) (-pX (-aH u)*qA R (fun v=>aM (aE v)) u (S_ j)) 0:=fun j=>by
    have f:qH (fun s:R=>u+s•(pY j (1:R):E3)) (S_ j) 0:=by simpa using ((rZ (0:R)).smul_const (pY j (1:R):E3)).const_add u
    have m:=tV (0:R)
     (eL.differentiable (by simp) (u+(0:R)•S_ j)).hasFDerivAt f
    rw[CN,wK] at m;have D:qH (fun s:R=> -aH (u+s•S_ j)) (-qA R aH u (S_ j)) 0:=m.neg;have n:=(rQ (-aH (u+(0:R)•S_ j))).comp (0:R) D;rw[CN,wK] at n;exact n.congr_deriv (by change _= -pX (-aH u)*qA R aH u (S_ j);ring)
  have E:=e 0 0 (fun s=>by simp[aG])
   (((l 0).const_mul (pX (u 1))).mul_const (qD (u 2)))
  have F:=e 1 1 (fun s=>by simp[aG]) ((l 1).mul_const (qC (u 2)));set b:= -(pX (u 1)*bH u);set c:=pX (u 1)*bF u-1
  have G:=e 2 2 (g:=fun s=>pX (-aH u)*(b*qC (u 2+s)+c*qD (u 2+s))) (fun s=>by
   have H:aE (u+s•S_ 2)=aE u:=by ext i;fin_cases i<;>simp[aE]
   dsimp only[aG,aH,bH,bF,b,c];rw[H];have J:(u+s•(pY 2 (1:R):E3)) 1=u 1:=by simp
   have K:(u+s•(pY 2 (1:R):E3)) 2=u 2+s:=by simp
   simp only[J,K,tX,Y9])
   (by
     have L:=(wY (u 2+0)).comp (0:R) ((rZ 0).const_add (u 2));have N:=(wA (u 2+0)).comp (0:R) ((rZ 0).const_add (u 2))
     simpa using (((L.const_mul b).add (N.const_mul c)).const_mul (pX (-aH u))))
  have O:qA R (fun v:E3=>2*aH v-v 1) u (aG u)=2*(aG u 0*bH u+aG u 1*(pX (u 1)*bF u))-aG u 1:=by
   have h:qR (fun v:E3=>2*aH v-v 1) _ u:=
    ((eL.differentiable (by simp) u).hasFDerivAt.const_mul 2).sub
     (P3 1).hasFDerivAt
   rw[h.fderiv]
   have P:aG u=aG u 0•(pY 0 (1:R):E3)+
    aG u 1•S_ 1+aG u 2•S_ 2:=by ext i;fin_cases i<;>simp
   simp only[sub_apply,smul_apply,sJ,rH]
   conv_lhs=>arg 1;arg 2;rw[P]
   simp only[zV,vD,rH];change 2*(aG u 0*qA R (fun v=>aM (aE v)) u (S_ 0)+aG u 1*qA R (fun v=>aM (aE v)) u (S_ 1)+aG u 2*qA R (fun v=>aM (aE v)) u (S_ 2))-aG u 1=_;rw[a.1,a.2.1,a.2.2];dsimp[bH,bF];ring
  rw[E,F,G,a.1,a.2.1,O];dsimp[aG,b,c,bH,bF];ring
 let k:R->R:=fun s=>aO (aA s w)*(qA R (aA s) w).toLinearMap.det
 have o:∀ s,qH k 0 s:=fun s=>by
  set u:=aA s w
  have h:qR (fun v:E3=>2*aH v-v 1) (qA R (fun v:E3=>2*aH v-v 1) u) u:=
   (((eL.differentiable (by simp) u).const_mul 2).sub
    (P3 1).differentiableAt).hasFDerivAt
  have Q:qH (fun r=>2*aH (aA r w)-(aA r w) 1) (qA R (fun v:E3=>2*aH v-v 1) u (aG u)) s:=
   by simpa[uE] using tV s h (aN.d s w)
  have S:qH (fun r=>aO (aA r w)) (aO u*qA R (fun v:E3=>2*aH v-v 1) u (aG u)) s:=(rQ (2*aH u-u 1)).comp s Q;exact (S.mul (aN.det_deriv s w)).congr_deriv (by linear_combination (aO u*(qA R (aA s) w).toLinearMap.det)*p u)
 have T:=F7 (fun s=>(o s).differentiableAt) (fun s=>(o s).deriv) t 0;have U:k 0=aO w:=by dsimp[k];rw[aN.z,show aA 0=id from xT aN.z,(uP w).fderiv];change aO w*(AA (R:=R) (M:=E3)).det=_;rw[Q2,uW]
 rwa[U] at T
lemma oP (t:R) (w:E3):cF (bR t w)*(qA R (bR t) w).toLinearMap.det=cF w:=by
 have g:∀ u:E3,(qA R cS u (S_ 0) 0+qA R cS u (S_ 1) 1+qA R cS u (S_ 2) 2)-cS u 1=0:=fun u=>by
  have a:∀ i:F3,qA R cS u (S_ i) i=qA R (fun v=>cS v i) u (S_ i):=fun i=>by
   have:=((P3 i).hasFDerivAt.comp u
    (jT.differentiable (by simp) u).hasFDerivAt).fderiv
   exact (rP (sE vE this) (S_ i)).symm
  rw[a 0,a 1,a 2];have b:qA R (fun v:E3=>pX (v 1)*qD (v 2)) u (S_ 0)=0:=by have c:qR (fun v:E3=>pX (v 1)*qD (v 2)) _ u:=(eD 1 (rQ (u 1))).mul (eD 2 (wA (u 2)));rw[c.fderiv];simp
  have h:qA R (fun v:E3=>qC (v 2)) u (S_ 1)=0:=by rw[(eD 2 (wY (u 2))).fderiv];simp
  have j:qA R (fun v:E3=> -qD (v 2)) u (S_ 2)=qC (u 2):=by have c:qR (fun v:E3=> -qD (v 2)) _ u:=(eD 2 (wA (u 2))).neg;rw[c.fderiv];simp
  change qA R (fun v:E3=>pX (v 1)*qD (v 2)) u (S_ 0)+qA R (fun v:E3=>qC (v 2)) u (S_ 1)+qA R (fun v:E3=> -qD (v 2)) u (S_ 2)-qC (u 2)=0;rw[b,h,j];ring
 let e:R->R:=fun s=>cF (bR s w)*(qA R (bR s) w).toLinearMap.det;have f:∀ s,qH e 0 s:=fun s=>by set u:=bR s w;have k:qH (fun r=>cF (bR r w)) (cF u*(-cS u 1)) s:=S0 s (rQ (-u 1)) (((P3 1).hasFDerivAt.comp_hasDerivAt s (dR.d s w)).neg);exact (k.mul (dR.det_deriv s w)).congr_deriv (by linear_combination (cF u*(qA R (bR s) w).toLinearMap.det)*g u)
 have l:=F7 (fun s=>(f s).differentiableAt) (fun s=>(f s).deriv) t 0;have b:e 0=cF w:=by dsimp[e];rw[dR.z,show bR 0=id from xT dR.z,(uP w).fderiv];change cF w*(AA (R:=R) (M:=E3)).det=_;rw[Q2,uW]
 rwa[b] at l
def aJ:Set E3:={w:E3 | aE w∈bG/\w 2∈Ico (0:R) (2*qZ)}
lemma cI:rV aJ:=(eU.preimage fI.continuous.measurable).inter (wF.preimage (vO 2))
def bN:E2×R≃ᵐE3 where
 toFun q:=![q.1 0,q.1 1,q.2]
 invFun w:=(![w 0,w 1],w 2)
 left_inv:=fun⟨_,_⟩=>FL (by ext i;fin_cases i<;>rfl) rfl
 right_inv w:=by ext i;fin_cases i<;>rfl
 measurable_toFun:=zO _ fun i=>by
  fin_cases i
  · exact (vO (0:F2)).comp BA
  · exact (vO (1:F2)).comp BA
  · exact DV
 measurable_invFun:=(zO _ fun i=>by
  fin_cases i<;> [exact vO 0;exact vO 1]).prodMk
  (vO 2)
lemma fW:zU bN (qP.prod qP) qP:=by
 have a:=(BR (fun _:F3=>R) 2).symm;have b:=a.comp CG
 have c:(⇑bN:E2×R->E3)=⇑ ((GQ (fun _:F3=>R) 2).symm)∘Prod.swap:=by ext ⟨p,t⟩ i;fin_cases i<;>rfl
 rwa[<-c] at b
lemma mA:(∀ g₁ g₂:aU×ℤ,g₁≠g₂->Disjoint (aW g₁ '' aJ) (aW g₂ '' aJ))/\qP (univ\⋃ g:aU×ℤ,aW g '' aJ)=0:=by
 have:T3 cG:=inferInstance;have:T3 aU:=T7;have m:∀ u∈aJ,aS u∈dE:=fun u j=>by obtain ⟨z,n,B⟩:=j.1;rwa[<-dY.injective (B.trans (bX u).symm)]
 refine ⟨fun⟨γ₁,k₁⟩ ⟨γ₂,k₂⟩ D=>vW.mpr ?_,?_⟩
 · rintro _ ⟨w₁,hw₁,rfl⟩ ⟨w₂,hw₂,heq⟩;have o:aC γ₁ (aS w₁)=aC γ₂ (aS w₂):=uQ (X7 (rP heq 0).symm (AQ (aC γ₁ _).2 (aC γ₂ _).2 (rP heq 1).symm));have E:γ₁=γ₂:=by by_contra F;have G:γ₁⁻¹*γ₂≠1:=fun h=>F (inv_mul_eq_one.mp h);exact vW.mp (jK G) (m w₁ hw₁) ⟨aS w₂,m w₂ hw₂,by rw[dK];have:=sE (aC γ₁⁻¹) o.symm;rwa[dP] at this⟩
   subst E;have H:aS w₁=aS w₂:=by have:=sE (aC γ₁⁻¹) o;rwa[dP,dP] at this
   have r:w₁ 2+cN γ₁ (aS w₁).1+(k₁:R)*(2*qZ)=w₂ 2+cN γ₁ (aS w₂).1+(k₂:R)*(2*qZ):=(rP heq 2).symm;rw[H] at r;have a0:w₁ 2-w₂ 2=((k₂-k₁:ℤ):R)*(2*qZ):=by push_cast;linarith
   have J:k₁=k₂:=by
    by_contra K;have a1:=K5;rcases AX K with a2 | a3
    · have:(1:R)<=((k₂-k₁:ℤ):R):=by exact_mod_cast (show (1:ℤ)<=k₂-k₁ by omega)
      nlinarith[hw₁.2.1,hw₁.2.2,hw₂.2.1,hw₂.2.2]
    · have:((k₂-k₁:ℤ):R)<= -1:=by exact_mod_cast (show k₂-k₁<= -1 by omega)
      nlinarith[hw₁.2.1,hw₁.2.2,hw₂.2.1,hw₂.2.2]
   exact D (FL rfl J)
 · set b:Set E2:={p:E2 | 0<p 1}\⋃ a:aU,aB '' (aC a '' dE)
   have L:(univ\⋃ g:aU×ℤ,aW g '' aJ)⊆aE ⁻¹' b:=by
    rintro w ⟨_,hnot⟩;refine ⟨cH w,fun N=>hnot ?_⟩;obtain ⟨a,_,⟨z,n,rfl⟩,O⟩:=xN.mp N;have s:aC a z=aS w:=dY.injective (O.trans (bX w).symm);set c:=w 2-cN a z.1;set k:ℤ:=⌊c/(2*qZ)⌋;have e:0<2*qZ:=by linarith[K5]
    let u:E3:=![z.1.re,rG z.1.im,c-(k:R)*(2*qZ)]
    have f:aS u=z:=uQ (by
      change (z.1.re:C)+((pX (rG z.1.im):R):C)*qW=z.1
      rw[vJ z.2,yV])
    have h1:(k:R)*(2*qZ)<=c:=by have:=qN (IT (c/(2*qZ))) e.le;rwa[O7 _ e.ne'] at this
    have r:c<((k:R)+1)*(2*qZ):=by have:=K2 (DO (c/(2*qZ))) e;rwa[O7 _ e.ne'] at this
    refine xN.mpr ⟨(a,k),u,⟨⟨z,n,by rw[<-bX u,f]⟩,
     ⟨by change 0<=c-_;linarith,by change c-_<_;linarith⟩⟩,?_⟩
    ext i;fin_cases i
    · change (aC a (aS u)).1.re=w 0;rw[f,s];simp[aS]
    · change rG (aC a (aS u)).1.im=w 1;rw[f,s,show (aS w).1.im=pX (w 1) from rP (bX w) 1,zQ]
    · change (c-(k:R)*(2*qZ))+cN a (aS u).1+(k:R)*(2*qZ)=w 2;rw[f];dsimp[c];ring
   refine sR L ?_
   have x:rV b:=aB.open_target.measurableSet.diff (zM fun a=>gN.measurableSet_image.mpr (by
      have:aC a '' dE=aC a⁻¹ ⁻¹' dE:=by
       ext z;exact ⟨by rintro ⟨u,j,rfl⟩;simpa[dP] using j,
        fun h=>⟨aC a⁻¹ z,h,by rw[<-dK,mul_inv_cancel,dH]⟩⟩
      rw[this];exact (jL.preimage (fM a⁻¹)).measurableSet))
   let d:E2->E2:=fun p=>![p 0,rG (p 1)]
   have P:qP {p:E2 | ![p 0,pX (p 1)]∈b}=0:=by
    have Q:{p:E2 | ![p 0,pX (p 1)]∈b}=d '' b:=by
     ext p;refine ⟨fun S=>⟨_,S,by ext i;fin_cases i<;>simp[d]⟩,?_⟩;rintro ⟨q,l,rfl⟩
     have T:![d q 0,pX (d q 1)]=q:=by ext i;fin_cases i<;>simp[d,vJ (show 0<q 1 from l.1)]
     change ![d q 0,pX (d q 1)]∈b;rwa[T]
    have U:∀ q∈b,O4 d ((P2 0).smulRight (pY 0 (1:R):E2)+(pZ 1).smulRight ((q 1)⁻¹ •S_ 1)) b q:=fun q l=>(eB fun i=>by
      have V:0<q 1:=l.1;fin_cases i
      · exact (P2 0).hasFDerivAt.congr_fderiv
         (rA fun v=>by simp)
      · exact (eD 1 (J1 V.ne')).congr_fderiv
         (rA fun v=>by simp[tO])).hasFDerivWithinAt
    have W:EK d b:=fun a4 X a5 Y y=>by
     ext i;fin_cases i
     · exact rP y 0
     · exact AQ X.1 Y.1 (rP y 1)
    have A:=rY qP x U W (fun _=>1);simp only[X3,uW] at A;rw[Q,A,setLIntegral_measure_zero _ _ nQ]
   have Z:bN ⁻¹' (aE ⁻¹' b)={p:E2 | ![p 0,pX (p 1)]∈b}×ˢuniv:=by ext ⟨p,t⟩;simp[bN,aE]
   rw[<-fW.measure_preimage (x.preimage fI.continuous.measurable).nullMeasurableSet,Z,FM,P,J8]
lemma oQ {F:E3->E3} {b:R->E3->E3} (e:fO F b) {rho:E3->R} (E:∀ w,0<rho w) (hrho_jac:∀ t w,rho (b t w)*(qA R (b t) w).toLinearMap.det=rho w) (hrho_sym:∀(g:aU×ℤ) (w:E3),rho (aW g w)*pX ((bD g.1 w) 1-w 1)=rho w) (hfl_sym:∀(g:aU×ℤ) (s:R) (w:E3),b s (aW g w)=aW g (b s w)) (t:R) {h:E3->CZ} (Y:∀ g w,h (aW g w)=h w):∫⁻ w in aJ,h (b t w)*qX (rho w)∂qP=∫⁻ w in aJ,h w*qX (rho w)∂qP:=by
 have:T3 cG:=inferInstance;have:T3 aU:=T7
 have p:∀(g:aU×ℤ) (w:E3),∃ L:E3 →L[R] E3,qR (aW g) L w/\rho (aW g w)* |L.toLinearMap.det|=rho w:=fun g w=>by
  obtain ⟨L,Z,_,_,_,_,a0⟩:=iY g.1 w
  refine ⟨L,eB fun i=>by
   have hi:=(P3 i).hasFDerivAt.comp w Z;fin_cases i
   · exact hi
   · exact hi
   · simpa[aW,bK] using hi.add_const ((g.2:R)*(2*qZ)),?_⟩
  rw[a0,qU (qF _)];exact hrho_sym g w
 have G:∀ g:aU×ℤ,S4 (aW g):=fun g k l o=>by
  have a1:aC g.1 (aS k)=aC g.1 (aS l):=uQ (X7 (rP o 0) (AQ (aC g.1 _).2 (aC g.1 _).2 (rP o 1)));have A:aS k=aS l:=by have:=sE (aC g.1⁻¹) a1;rwa[dP,dP] at this
  ext i;fin_cases i
  · simpa[aS] using sE (fun u:H2=>u.1.re) A
  · have q:(aS k).1.im=(aS l).1.im:=sE (fun u:H2=>u.1.im) A;rw[show (aS k).1.im=pX (k 1) from rP (bX k) 1,show (aS l).1.im=pX (l 1) from rP (bX l) 1] at q;exact AR q
  · have H:(k 2+cN g.1 (aS k).1)+(g.2:R)*(2*qZ)=(l 2+cN g.1 (aS l).1)+(g.2:R)*(2*qZ):=rP o 2;have ha:cN g.1 (aS k).1=cN g.1 (aS l).1:=by rw[A]
    change k 2=l 2;linarith
 have J:∀(g:aU×ℤ) (S:Set E3),rV S->rV (aW g '' S):=fun g S hS=>by have hr:=(measurableEmbedding_of_fderivWithin hS (fun w _=>(rK (p g w)).1.hasFDerivWithinAt) (G g).injOn).measurableSet_range;rwa[DI] at hr
 have K:S4 (b t):=fun k l o=>by have:=sE (b (-t)) o;rwa[<-e.a,<-e.a,E0,e.z,e.z] at this
 have N:∀ w,qR (b t) (qA R (b t) w) w:=fun w=>
  ((e.c.differentiable (by simp) (t,w)).comp w
   ((V0 t).prodMk Z9)).hasFDerivAt
 have a2:∫⁻ u in b t '' aJ,h u*qX (rho u)∂qP=∫⁻ w in aJ,h (b t w)*qX (rho w)∂qP:=by rw[rY qP cI (fun w _=>(N w).hasFDerivWithinAt) K.injOn];refine yN cI fun w _=>?_;rw[qU (e.det_pos t w),tO (qX _),uL,<-wT (E _).le,hrho_jac]
 rw[<-a2];obtain ⟨a3,O⟩:=mA;set F_img:=b t '' aJ
 have P:rV F_img:=by
  have:F_img=b (-t) ⁻¹' aJ:=by
   ext u;exact ⟨by rintro ⟨w,m,rfl⟩;simpa[<-e.a,e.z] using m,
    fun j=>⟨b (-t) u,j,by rw[<-e.a,vT,e.z]⟩⟩
  rw[this];exact cI.preimage (e.c.continuous.comp (qB.prodMk qS)).measurable
 let n:aU×ℤ->Set E3:=fun g=>aJ∩aW g ⁻¹' F_img;have B:∀ g,rV (n g):=fun g=>cI.inter (P.preimage (C_ fun w=>(rK (p g w)).1.continuousAt).measurable)
 have a4:∫⁻ u in F_img,h u*qX (rho u)∂qP=∑' g:aU×ℤ,∫⁻ u in F_img∩aW g '' aJ,h u*qX (rho u)∂qP:=by
  rw[<-lintegral_iUnion (fun g=>P.inter (J g _ cI)) (fun d f D=>(a3 d f D).mono FA FA)]
  have a5:F_img\(⋃ g:aU×ℤ,F_img∩aW g '' aJ)⊆univ\⋃ g:aU×ℤ,aW g '' aJ:=fun u j=>
   ⟨trivial,fun H=>j.2 (let ⟨g,hg⟩:=xN.mp H;xN.mpr ⟨g,j.1,hg⟩)⟩
  have a6:(⋃ g:aU×ℤ,F_img∩aW g '' aJ)\F_img⊆∅:=fun u j=>
   let ⟨_,hF,_⟩:=xN.mp j.1;j.2 hF
  have a7:(F_img:Set E3) =ᵐ[qP] ⋃ g:aU×ℤ,F_img∩aW g '' aJ:=ae_eq_set.mpr ⟨sR a5 O,sR a6 measure_empty⟩
  exact setLIntegral_congr a7
 have a8:∀ g,∫⁻ u in F_img∩aW g '' aJ,h u*qX (rho u)∂qP=∫⁻ w in n g,h w*qX (rho w)∂qP:=fun g=>by
  have q:F_img∩aW g '' aJ=aW g '' n g:=by
   ext u;simp only[n,mem_inter_iff,CM,G9]
   exact ⟨by rintro ⟨j,w,m,rfl⟩;exact ⟨w,⟨m,j⟩,rfl⟩,
             by rintro ⟨w,⟨m,j⟩,rfl⟩;exact ⟨j,w,m,rfl⟩⟩
  rw[q,rY qP (B g) (fun w _=>(rK (p g w)).1.hasFDerivWithinAt) (G g).injOn];refine yN (B g) fun w _=>?_;rw[Y g w,tO (qX _),uL,<-wT (E _).le,(rK (p g w)).2]
 have a9:Pairwise (fun d f=>Disjoint (n d) (n f)):=fun d f D=>vW.mpr fun w ⟨_,u₁,hu₁,he1⟩ ⟨_,u₂,hu₂,he2⟩=>by
   have Q:u₁=aW d (b (-t) w):=by have:=sE (b (-t)) he1;rwa[<-e.a,E0,e.z,hfl_sym] at this
   have T:u₂=aW f (b (-t) w):=by have:=sE (b (-t)) he2;rwa[<-e.a,E0,e.z,hfl_sym] at this
   set v:=b (-t) w;have U:∀ u∈aJ,aS u∈dE:=fun u j=>by obtain ⟨z,hz,b0⟩:=j.1;rwa[<-dY.injective (b0.trans (bX u).symm)]
   have V:∀ g:aU×ℤ,aS (aW g v)=aC g.1 (aS v):=fun g=>uQ (by
      change ((aC g.1 (aS v)).1.re:C)+((pX (rG (aC g.1 (aS v)).1.im):R):C)*qW=_
      rw[vJ (aC g.1 _).2,yV])
   have r:d.1=f.1:=by
    by_contra r;have b1:d.1*f.1⁻¹≠1:=fun h=>r (mul_inv_eq_one.mp h);have b2:aC d.1 (aS v)∈dE:=by rw[<-V d,<-Q];exact U u₁ hu₁
    have b3:aC f.1 (aS v)∈dE:=by rw[<-V f,<-T];exact U u₂ hu₂
    exact vW.mp (jK b1) b2
     ⟨aC f.1 (aS v),b3,by rw[dK,dP]⟩
   have hk:d.2=f.2:=by
    have x:v 2+cN d.1 (aS v).1+(d.2:R)*(2*qZ)∈
     Ico 0 (2*qZ):=by simpa[Q,aW,bK,bD] using hu₁.2
    have y:v 2+cN d.1 (aS v).1+(f.2:R)*(2*qZ)∈Ico 0 (2*qZ):=by have:=hu₂.2;rw[T] at this;simpa[aW,bK,bD,<-r] using this
    have c0:((f.2-d.2:ℤ):R)*(2*qZ)=(v 2+cN d.1 (aS v).1+(f.2:R)*(2*qZ))-
     (v 2+cN d.1 (aS v).1+(d.2:R)*(2*qZ)):=by push_cast;ring
    by_contra b4;have c1:=K5;rcases AX b4 with c2 | c3
    · have:(1:R)<=((f.2-d.2:ℤ):R):=by exact_mod_cast (show (1:ℤ)<=f.2-d.2 by omega)
      nlinarith[x.1,x.2,y.1,y.2]
    · have:((f.2-d.2:ℤ):R)<= -1:=by exact_mod_cast (show f.2-d.2<= -1 by omega)
      nlinarith[x.1,x.2,y.1,y.2]
   exact D (FL r hk)
 have b5:qP (aJ\⋃ g,n g)=0:=by
  set W:=univ\⋃ g:aU×ℤ,aW g '' aJ
  refine sR (t:=b t '' W) (fun w ⟨hwD,hnot⟩=>by
   refine ⟨b (-t) w,⟨trivial,fun hm=>hnot ?_⟩,
    by rw[<-e.a,vT,e.z]⟩
   obtain ⟨g,u,b6,b7⟩:=xN.mp hm;obtain ⟨g',b8⟩:=oN g u
   exact xN.mpr ⟨g',hwD,u,b6,by rw[<-b8,b7,hfl_sym,<-e.a,vT,e.z]⟩) ?_
  have b9:rV W:=MeasurableSet.univ.diff (zM fun g=>J g _ cI);have X:=rY qP b9 (fun w _=>(N w).hasFDerivWithinAt) K.injOn (fun _=>1);simp only[X3,uW] at X;rw[X,setLIntegral_measure_zero _ _ O]
 rw[a4,tsum_congr a8,<-lintegral_iUnion B a9]
 exact setLIntegral_congr (ae_eq_set.mpr ⟨by
   exact sR (fun w m=>
    let ⟨_,hp⟩:=xN.mp m.1;m.2 hp.1) measure_empty,b5⟩)
lemma gS {b:E3->R} (e:qJ b):sH b aJ qP:=by
 obtain ⟨f,c,K,d,g,_,h⟩:=gK;have j:0<c:=qL d g
 let k:Set E3:=univ.pi fun i=>if i=0 then Icc (-K) K else if i=1 then Icc (rG f) (rG c)
  else Icc 0 (2*qZ)
 have l:Q6 k:=O5 fun i=>by
  fin_cases i<;>dsimp only[wM,yR,tX]<;>norm_num<;>
   exact xI
 refine (e.continuousOn.integrableOn_compact l).mono_set fun w a=>?_;obtain ⟨m,n,o⟩:=h (aE w) a.1;intro i _;fin_cases i
 · exact m
 · exact ⟨(Real.log_le_iff_le_exp d).mpr n,(Real.le_log_iff_exp_le j).mpr o⟩
 · exact ⟨a.2.1,a.2.2.le⟩
lemma mB {F:E3->E3} {b:R->E3->E3} (m:fO F b) {rho:E3->R} (n:qJ rho) (d:∀ w,0<rho w) (hrho_jac:∀ t w,rho (b t w)*(qA R (b t) w).toLinearMap.det=rho w) (hrho_sym:∀(g:aU×ℤ) (w:E3),rho (aW g w)*pX ((bD g.1 w) 1-w 1)=rho w) (hfl_sym:∀(g:aU×ℤ) (s:R) (w:E3),b s (aW g w)=aW g (b s w)) (t:R) {f:E3->R} (k:vI f) {M:R} (i:∀ w,|f w|<=M) (hinv:∀ g w,f (aW g w)=f w):∫ w in aJ,f (b t w)*rho w=∫ w in aJ,f w*rho w:=by
 set a:R:=max M 0+1;have j:sH rho aJ qP:=gS n;have o:vI (b t):=(m.c.continuous.comp (qB.prodMk qS)).measurable
 have l:∀ g:E3->R,vI g->(∀ w,|g w|<=M)->sH (fun w=>g w*rho w) aJ qP:=fun g v x=>(j.const_mul a).mono' (v.mul n.measurable).aestronglyMeasurable (qQ fun w=>by
    rw[qI,rF,qU (d w)]
    exact qN
     (qE (x w) (by dsimp[a];linarith[sQ M 0])) (d w).le)
 have e:∀ w,0<=f w+a:=fun w=>by have:=(uG.mp (i w)).1;dsimp[a];linarith[sQ M 0]
 have p:=wH (((l _ (k.comp o) fun w=>i _).add (j.const_mul a)).congr_fun
   (fun w _=>by dsimp;ring) cI)
  (qQ fun w=>uN (e _) (d w).le)
 have r:=wH (((l f k i).add (j.const_mul a)).congr_fun
   (fun w _=>by dsimp;ring) cI)
  (qQ fun w=>uN (e _) (d w).le)
 have u:∀ q:E3->R,(∀ w,0<=q w)->(fun w=>qX (q w*rho w))=fun w=>qX (q w)*qX (rho w):=fun q y=>xT fun w=>wT (y w);rw[u _ (fun w=>e _)] at p;rw[u _ e] at r
 have z:qX (∫ w in aJ,(f (b t w)+a)*rho w)=qX (∫ w in aJ,(f w+a)*rho w):=by
  rw[p,r]
  exact oQ m d hrho_jac hrho_sym hfl_sym t
   (h:=fun w=>qX (f w+a)) (fun g w=>by rw[hinv g w])
 have D:∫ w in aJ,(f (b t w)+a)*rho w=∫ w in aJ,(f w+a)*rho w:=by have A:0<=∫ w in aJ,(f (b t w)+a)*rho w:=T0 cI fun w _=>uN (e _) (d w).le;have B:0<=∫ w in aJ,(f w+a)*rho w:=T0 cI fun w _=>uN (e _) (d w).le;simpa[xS A,xS B] using sE LK z
 have E:∫ w in aJ,(f (b t w)+a)*rho w=(∫ w in aJ,f (b t w)*rho w)+a*∫ w in aJ,rho w:=by
  rw[show (fun w=>(f (b t w)+a)*rho w)=
   fun w=>f (b t w)*rho w+a*rho w by ext w;ring,
   Q7 (l (fun w=>f (b t w)) (k.comp o) fun w=>i _)
    (j.const_mul a),uT]
 have G:∫ w in aJ,(f w+a)*rho w=(∫ w in aJ,f w*rho w)+a*∫ w in aJ,rho w:=by
  rw[show (fun w=>(f w+a)*rho w)=fun w=>f w*rho w+a*rho w by ext w;ring,
   Q7 (l f k i) (j.const_mul a),uT]
 linarith
lemma oR (g:aU×ℤ) (w:E3):aO (aW g w)*pX ((bD g.1 w) 1-w 1)=aO w:=by
 have a:aH (aW g w)=aH w:=by
  have b:aE (aW g w)=aB (aC g.1 (aS w)):=by
   ext i;fin_cases i
   · rfl
   · change pX (rG (aC g.1 (aS w)).1.im)=_;exact vJ (aC g.1 _).2
  dsimp[aH];rw[b,cT.2.1,bX]
 dsimp[aO];rw[a,<-rC];have c:(aW g w) 1=(bD g.1 w) 1:=rfl;rw[c];congr 1;ring
lemma gT (g:aU×ℤ) (t:R) (w:E3):aA t (aW g w)=aW g (aA t w):=by dsimp[aW];rw[gR,lZ]
lemma oS (g:aU×ℤ) (t:R) (w:E3):bR t (aW g w)=aW g (bR t w):=by dsimp[aW];rw[oI,oK]
lemma eF:qJ aO:=sC.comp ((qB.mul eL.continuous).sub (qY 1))
lemma iZ (t:R) {f:E3->R} (a:vI f) {M:R} (hM:∀ w,|f w|<=M) (b:∀ g w,f (aW g w)=f w):∫ w in aJ,f (aA t w)*aO w=∫ w in aJ,f w*aO w:=mB aN eF (fun _=>qF _) oO oR gT t a hM b
lemma oT (t:R) {f:E3->R} (a:vI f) {M:R} (hM:∀ w,|f w|<=M) (b:∀ g w,f (aW g w)=f w):∫ w in aJ,f (bR t w)*cF w=∫ w in aJ,f w*cF w:=mB dR (sC.comp (qY 1).neg) (fun _=>qF _) oP (fun g w=>by
   dsimp[cF];rw[<-rC]
   have c:(aW g w) 1=(bD g.1 w) 1:=rfl;rw[c];congr 1;ring)
  oS t a hM b
lemma jX {g:E2->R}:∫ w in aJ,g (aE w)*pX (-w 1)=(2*qZ)*∫ p in bG,g p*(p 1)^(-2:ℤ):=by
 let a:Set E2:={q:E2 | ![q 0,pX (q 1)]∈bG};have j:bN ⁻¹' aJ=a×ˢIco (0:R) (2*qZ):=by ext ⟨q,k⟩;simp[bN,aJ,aE,a]
 rw[<-(fW.restrict_preimage_emb bN.measurableEmbedding aJ).integral_comp bN.measurableEmbedding (fun w=>g (aE w)*pX (-w 1)),j,<-vL];have l:(fun z:E2×R=>g (aE (bN z))*pX (-(bN z) 1))=fun z=>(g ![z.1 0,pX (z.1 1)]*pX (-z.1 1))*(1:R):=by ext ⟨q,k⟩;simp[bN,aE]
 rw[l,V7 (f:=fun q:E2=>g ![q 0,pX (q 1)]*pX (-q 1)) (g:=fun _:R=>(1:R))];have m:∫ _:R in Ico (0:R) (2*qZ),(1:R)=2*qZ:=by simp[show (0:R)<=2*qZ by linarith[K5]]
 rw[m,tO];congr 1;let b:E2->E2:=fun q=>![q 0,pX (q 1)]
 have d:rV a:=
  eU.preimage (by fun_prop:qJ b).measurable
 have n:b '' a=bG:=by
  ext p;refine ⟨by rintro ⟨q,o,rfl⟩;exact o,fun r=>?_⟩;have s:0<p 1:=by obtain ⟨z,_,rfl⟩:=r;exact z.2
  have e:(![p 0,pX (rG (p 1))]:E2)=p:=by ext i;fin_cases i<;>simp[vJ s]
  exact ⟨![p 0,rG (p 1)],by change ![p 0,pX (rG (p 1))]∈bG;rwa[e],
   e⟩
 have t:EK b a:=fun y _ A _ h=>by
  ext i;fin_cases i
  · exact rP h 0
  · exact AR (rP h 1)
 let c:E2->E2 →L[R] E2:=fun q=>(P2 0).smulRight
   (pY 0 (1:R):E2)+
  (pZ 1).smulRight (pX (q 1)•S_ 1)
 have u:∀ q∈a,O4 b (c q) a q:=fun q _=>(eB fun i=>by
   fin_cases i
   · exact (P2 0).hasFDerivAt.congr_fderiv
      (rA fun v=>by simp[c])
   · exact (eD 1 (rQ (q 1))).congr_fderiv
      (rA fun v=>by simp[c,tO])).hasFDerivWithinAt
 have x:∀ q,|(c q).toLinearMap.det|=pX (q 1):=fun q=>by rw[<-tY,uB];simp[uI,c,qU (qF (q 1))]
 rw[<-n,V8 qP d u t];refine vM d fun q _=>?_;rw[x q,rH];change g (b q)*pX (-q 1)=pX (q 1)*(g (b q)*pX (q 1)^(-2:ℤ));simp only[zE,D9,L4];field_simp[(qF (q 1)).ne']
lemma kY:∫ w in aJ,aO w=2*qZ*bV:=by
 have a:∫ w in aJ,aO w=∫ w in aJ,pX (2*aM (aE w))*pX (-w 1):=vM cI fun w _=>by dsimp[aO,aH];rw[zW,rC]
 rw[a,jX (g:=fun p=>pX (2*aM p)),cT.2.2.2.2.2.2.2.1]
lemma mC:∫ w in aJ,cF w=2*qZ*bV:=by
 have a:∫ w in aJ,cF w=∫ w in aJ,(1:R)*pX (-w 1):=
  vM cI fun w _=>by simp[cF]
 rw[a,jX (g:=fun _=>1)];simp[bV]
lemma oU:∫ w in aJ,pX (aH w)*cF w=2*qZ*(bV*cL):=by rw[show (fun w=>pX (aH w)*cF w)=fun w=>pX (aM (aE w))*pX (-w 1) from rfl,jX (g:=fun p=>pX (aM p)),cT.2.2.2.2.2.2.2.2.2.2.2]
def aV (w u:E3):E3:=
 let y:=pX (w 1);let b:=pX (aH w);let a:=b*((u 0/y)*qD (w 2)+u 1*qC (w 2));let j:=b*(-(u 0/y)*qC (w 2)+u 1*qD (w 2))
 ![a,j,u 2-a*aG w 2-j*aQ w 2]
lemma fX (w u:E3):u=aV w u 0•aG w+aV w u 1•aQ w+aV w u 2•aP w:=by
 have a:pX (w 1)≠0:=(qF (w 1)).ne';have b:pX (aH w)*pX (-aH w)=1:=by rw[<-rC,vT,sM]
 have c:=sG (w 2);ext i;fin_cases i
 · show u 0=aV w u 0*aG w 0+aV w u 1*aQ w 0+aV w u 2*0
   dsimp only[aV,aG,aQ,rM,rW]
   calc
    u 0=(pX (aH w)*pX (-aH w))*
     (u 0*(qD (w 2)^2+qC (w 2)^2)):=by rw[b,c];ring
    _=_:=by field_simp[a];ring
 · show u 1=aV w u 0*aG w 1+aV w u 1*aQ w 1+aV w u 2*0
   dsimp only[aV,aG,aQ,rM,rW]
   calc
    u 1=(pX (aH w)*pX (-aH w))*
     (u 1*(qD (w 2)^2+qC (w 2)^2)):=by rw[b,c];ring
    _=_:=by field_simp[a];ring
 · show u 2=aV w u 0*aG w 2+aV w u 1*aQ w 2+(u 2-aV w u 0*aG w 2-aV w u 1*aQ w 2)*1
   ring
lemma eV {w u:E3} {a j b:R} (h:u=a•aG w+j•aQ w+b•aP w):aV w u=![a,j,b]:=by
 have c:pX (w 1)≠0:=(qF (w 1)).ne';have d:pX (aH w)*pX (-aH w)=1:=by rw[<-rC,vT,sM]
 have e:=sG (w 2);have f:u 0=pX (w 1)*pX (-aH w)*(a*qD (w 2)-j*qC (w 2)):=by have:=rP h 0;dsimp[aG,aQ,aP] at this;linarith
 have g:u 1=pX (-aH w)*(a*qC (w 2)+j*qD (w 2)):=by have:=rP h 1;dsimp[aG,aQ,aP] at this;linarith
 have m:u 2=a*aG w 2+j*aQ w 2+b:=by have:=rP h 2;dsimp[aP] at this;linarith
 have k:aV w u 0=a:=by
  change pX (aH w)*((u 0/pX (w 1))*qD (w 2)+u 1*qC (w 2))=a;rw[f,g,uL (pX (w 1)),mul_div_cancel_left₀ _ c]
  calc
   pX (aH w)*(pX (-aH w)*(a*qD (w 2)-j*qC (w 2))*
    qD (w 2)+pX (-aH w)*(a*qC (w 2)+j*qD (w 2))*
    qC (w 2))
   = (pX (aH w)*pX (-aH w))*
    (a*(qD (w 2)^2+qC (w 2)^2)):=by ring
   _=a:=by rw[d,e];ring
 have l:aV w u 1=j:=by
  change pX (aH w)*(-(u 0/pX (w 1))*qC (w 2)+u 1*qD (w 2))=j;rw[f,g,uL (pX (w 1)),mul_div_cancel_left₀ _ c]
  calc
   pX (aH w)*(-(pX (-aH w)*(a*qD (w 2)-j*qC (w 2)))*
    qC (w 2)+pX (-aH w)*(a*qC (w 2)+j*qD (w 2))*
    qD (w 2))
   = (pX (aH w)*pX (-aH w))*
    (j*(qD (w 2)^2+qC (w 2)^2)):=by ring
   _=j:=by rw[d,e];ring
 ext i;fin_cases i
 · exact k
 · exact l
 · change u 2-aV w u 0*aG w 2-aV w u 1*aQ w 2=b;rw[k,l,m];ring
lemma jY {F:E3->E3} {w v r:E3} (a:rI R F w) (hd:∀ i:F3,qH (fun s:R=>F (w+s•v) i) (r i) 0):qA R F w v=r:=by
 have b:qH (fun s:R=>w+s•v) v 0:=by simpa using ((rZ (0:R)).smul_const v).const_add w
 have c:qH (fun s:R=>F (w+s•v)) (qA R F w v) 0:=
  tV (0:R) (by simpa using a.hasFDerivAt) b
 ext i;exact ((P3 i).hasFDerivAt.comp_hasDerivAt 0 c).unique (hd i)
lemma mD (w:E3):qA R aG w (aP w)=aQ w/\qA R aQ w (aP w)= -aG w/\qA R aG w (aQ w)-qA R aQ w (aG w)=(-aT w)•aP w:=by
 have f:∀ s:R,aE (w+s•aP w)=aE w:=fun s=>by ext i;fin_cases i<;>simp[aE,aP]
 have h:∀ s:R,(w+s•aP w) 1=w 1:=fun s=>by simp[aP]
 have j:∀ s:R,(w+s•aP w) 2=w 2+s:=fun s=>by simp[aP]
 have n:qH (fun s:R=>qD (w 2+s)) (-qC (w 2)) 0:=by simpa[uE] using (wA (w 2+0)).comp (0:R) ((zF (0:R)).const_add (w 2))
 have o:qH (fun s:R=>qC (w 2+s)) (qD (w 2)) 0:=by simpa[uE] using (wY (w 2+0)).comp (0:R) ((zF (0:R)).const_add (w 2))
 refine ⟨?_,?_,?_⟩
 · refine jY (eM.differentiable (by simp) w) fun i=>?_;fin_cases i
   · refine (n.const_mul (pX (w 1)*pX (-aH w))).congr_of_eventuallyEq
      (qQ fun s=>?_)|>.congr_deriv (by dsimp[aQ];ring)
     dsimp only[aG,aH];rw[f s,h s,j s];rfl
   · refine (o.const_mul (pX (-aH w))).congr_of_eventuallyEq
      (qQ fun s=>?_)|>.congr_deriv (by dsimp[aQ])
     dsimp only[aG,aH];rw[f s,h s,j s];rfl
   · refine (((o.const_mul (-(pX (w 1)*bH w))).add (n.const_mul (pX (w 1)*bF w-1))).const_mul (pX (-aH w))).congr_of_eventuallyEq (qQ fun s=>?_)
      |>.congr_deriv (by dsimp[aQ];ring)
     show pX (-aH (w+s•aP w))*(-(pX ((w+s•aP w) 1)*bH (w+s•aP w))*qC ((w+s•aP w) 2)+(pX ((w+s•aP w) 1)*bF (w+s•aP w)-1)*qD ((w+s•aP w) 2))=_;dsimp only[aH,bH,bF];rw[f s,h s,j s];rfl
 · refine jY (iJ.differentiable (by simp) w) fun i=>?_;fin_cases i
   · refine (o.const_mul (-pX (w 1)*pX (-aH w))).congr_of_eventuallyEq
      (qQ fun s=>?_)|>.congr_deriv (by dsimp[aG];ring)
     dsimp only[aQ,aH];rw[f s,h s,j s];rfl
   · refine (n.const_mul (pX (-aH w))).congr_of_eventuallyEq
      (qQ fun s=>?_)|>.congr_deriv (by dsimp[aG];ring)
     dsimp only[aQ,aH];rw[f s,h s,j s];rfl
   · refine (((n.const_mul (-(pX (w 1)*bH w))).sub (o.const_mul (pX (w 1)*bF w-1))).const_mul (pX (-aH w))).congr_of_eventuallyEq (qQ fun s=>?_)
      |>.congr_deriv (by dsimp[aG];ring)
     show pX (-aH (w+s•aP w))*(-(pX ((w+s•aP w) 1)*bH (w+s•aP w))*qD ((w+s•aP w) 2)-(pX ((w+s•aP w) 1)*bF (w+s•aP w)-1)*qC ((w+s•aP w) 2))=_;dsimp only[aH,bH,bF];rw[f s,h s,j s];rfl
 · set y:=pX (w 1);set a:=pX (-aH w);set c:=qD (w 2);set b:=qC (w 2);set d:=bH w;set e:=bF w;let B:E2->R:=fun q=>qA R aM q (S_ 0);let D:E2->R:=fun q=>qA R aM q (S_ 1);set p:=qA R B (aE w) (S_ 0);set Q:=qA R B (aE w) (S_ 1);set S:=qA R D (aE w) (S_ 0);set r:=qA R D (aE w) (S_ 1)
   have E:∀{g:E2->R} (F:rI R g (aE w)) (v:E3),qH (fun s:R=>g (aE (w+s•v))) (v 0*qA R g (aE w) (S_ 0)+v 1*y*qA R g (aE w) (S_ 1)) 0:=fun{g} F v=>by
    have G:=jU (w:=w) F;have a1:qH (fun s:R=>w+s•v) v 0:=by simpa using ((rZ (0:R)).smul_const v).const_add w
    have a2:rI R (fun u=>g (aE u)) w:=
     F.comp w (fI.differentiable (by simp) w)
    have hd:qH (fun s:R=>g (aE (w+s•v))) (qA R (fun u=>g (aE u)) w v) 0:=by
     have h0:w+(0:R)•v=w:=by simp
     have a3:qR (fun u=>g (aE u)) (qA R (fun u=>g (aE u)) w)
      (w+(0:R)•v):=by rw[h0];exact a2.hasFDerivAt
     simpa[uE] using tV (0:R) a3 a1
    refine hd.congr_deriv ?_
    have hv:v=v 0•(pY 0 (1:R):E3)+v 1•S_ 1+v 2•S_ 2:=by ext i;fin_cases i<;>simp
    conv_lhs=>rw[hv]
    rw[zV,zV,vD,vD,vD,G.1,G.2.1,G.2.2];dsimp[y];ring
   have a4:rI R aM (aE w):=
    (dX (cH w)).differentiableAt (by simp)
   have a5:rI R B (aE w):=
    (((dX (cH w)).fderiv_right (m:=T_) (by simp)).clm_apply
     sU).differentiableAt (by simp)
   have a6:rI R D (aE w):=
    (((dX (cH w)).fderiv_right (m:=T_) (by simp)).clm_apply
     sU).differentiableAt (by simp)
   have T:∀ v:E3,
    let t:=y*v 1;let k:= -a*(v 0*d+v 1*y*e);let U:=t*d+y*(v 0*p+v 1*y*Q);let V:=t*e+y*(v 0*S+v 1*y*r)
    qA R aG w v=![(t*a+y*k)*c+y*a*(-b*v 2),k*b+a*(c*v 2),k*(-(y*d)*b+(y*e-1)*c)+a*((-U*b-(y*d)*(c*v 2))+(V*c+(y*e-1)*(-b*v 2)))]/\
    qA R aQ w v=![-(t*a+y*k)*b-y*a*(c*v 2),k*c+a*(-b*v 2),k*(-(y*d)*c-(y*e-1)*b)+a*((-U*c-(y*d)*(-b*v 2))-
        (V*b+(y*e-1)*(c*v 2)))]:=fun v=>by
    have h1:qH (fun s:R=>(w+s•v) 1) (v 1) 0:=by simpa using ((rZ (0:R)).mul_const (v 1)).const_add (w 1)
    have W:qH (fun s:R=>(w+s•v) 2) (v 2) 0:=by simpa using ((rZ (0:R)).mul_const (v 2)).const_add (w 2)
    have H:w+(0:R)•v=w:=by simp
    have x:qH (fun s:R=>pX ((w+s•v) 1)) (y*v 1) 0:=by simpa[uE,y] using (rQ ((w+(0:R)•v) 1)).comp (0:R) h1
    have l:qH (fun s:R=>pX (-aH (w+s•v))) (-a*(v 0*d+v 1*y*e)) 0:=by have X:=(rQ (-aM (aE (w+(0:R)•v)))).comp (0:R) (E a4 v).neg;change qH (fun s:R=>pX (-aH (w+s•v))) _ 0 at X;exact X.congr_deriv (by rw[H];dsimp[a,aH,d,e,bH,bF];ring)
    have z:qH (fun s:R=>qD ((w+s•v) 2)) (-b*v 2) 0:=by simpa[uE,b] using (wA ((w+(0:R)•v) 2)).comp (0:R) W
    have A:qH (fun s:R=>qC ((w+s•v) 2)) (c*v 2) 0:=by simpa[uE,c] using (wY ((w+(0:R)•v) 2)).comp (0:R) W
    have Y:qH (fun s:R=>pX ((w+s•v) 1)*bH (w+s•v)) ((y*v 1)*d+y*(v 0*p+v 1*y*Q)) 0:=
     (x.mul (E a5 v)).congr_deriv (by rw[H];rfl)
    have Z:qH (fun s:R=>pX ((w+s•v) 1)*bF (w+s•v)-1) ((y*v 1)*e+y*(v 0*S+v 1*y*r)) 0:=
     ((x.mul (E a6 v)).sub_const 1).congr_deriv (by rw[H];rfl)
    refine ⟨jY (eM.differentiable (by simp) w) fun i=>?_,
     jY (iJ.differentiable (by simp) w) fun i=>?_⟩
    · fin_cases i
      · exact ((x.mul l).mul z).congr_deriv (by simp[y,a,c,b,aH])
      · exact (l.mul A).congr_deriv (by simp[a,b,c,aH])
      · exact (l.mul ((Y.neg.mul A).add (Z.mul z))).congr_deriv
         (by simp[y,a,c,b,d,e,aH,bH,bF];ring)
    · fin_cases i
      · exact ((x.neg.mul l).mul A).congr_deriv (by simp[y,a,c,b,aH];ring)
      · exact (l.mul z).congr_deriv (by simp[a,b,c,aH])
      · exact (l.mul ((Y.neg.mul z).sub (Z.mul A))).congr_deriv
         (by simp[y,a,c,b,d,e,aH,bH,bF])
   rw[(T (aQ w)).1,(T (aG w)).2];have a0:=sG (w 2);have a7:a^2=pX (-2*aM (aE w)):=by dsimp[a,aH];rw[sq,<-rC];congr 1;ring
   have J:aG w 0=y*a*c:=rfl;have K:aG w 1=a*b:=rfl;have L:aG w 2=a*(-(y*d)*b+(y*e-1)*c):=rfl;have N:aQ w 0= -y*a*b:=rfl;have O:aQ w 1=a*c:=rfl;have P:aQ w 2=a*(-(y*d)*c-(y*e-1)*b):=rfl;ext i;fin_cases i
   · dsimp only[B2,uX,aP,wM,tX,rM,rH];rw[J,K,L,N,O,P];ring
   · dsimp only[B2,uX,aP,yR,tX,rW,rM,rH];rw[J,K,L,N,O,P];ring
   · dsimp only[B2,uX,aP,HI,tX,Y9,rH,aT,dQ];rw[J,K,L,N,O,P,<-a7];change _= -(a^2*(-1-y^2*(p+r)))*1;linear_combination a^2*y^2*(p+r)*a0+a^2*a0
lemma iK (w g:E3):
 let b:R->E3:=fun t=>aV (aA t w) (qA R (aA t) w g)
 (∀ t,b t 0=aV w g 0)/\
 (∀ t,qH (fun s=>b s 1) (b t 2) t)/\
 (∀ t,qH (fun s=>b s 2) (-aT (aA t w)*b t 1) t):=by
 intro b;let u:R->E3:=fun t=>qA R (aA t) w g;have n:∀ t,qH u (qA R aG (aA t w) (u t)) t:=fun t=>by simpa[uE,u] using ((vK R E3 g).hasFDerivAt.comp_hasDerivAt t (aN.variational t w))
 have c:∀ t (i:F3),rI R (fun s=>b s i) t:=fun t i=>by
  have h:∀ j:F3,rI R (fun s=>aA s w j) t:=fun j=>((P3 j).hasFDerivAt.comp_hasDerivAt t (aN.d t w)).differentiableAt;have k:∀ j:F3,rI R (fun s=>u s j) t:=fun j=>((P3 j).hasFDerivAt.comp_hasDerivAt t (n t)).differentiableAt;have l:rI R (fun s=>aA s w) t:=(aN.d t w).differentiableAt
  have o:rI R (fun s=>pX (aH (aA s w))) t:=CI.differentiableAt.comp t
    ((eL.differentiable (by simp) _).comp t l)
  have p:rI R (fun s=>pX (-(aA s w 1))) t:=CI.differentiableAt.comp t (h 1).neg
  have q:rI R (fun s=>b s 0) t:=by
   have e:(fun s=>b s 0)=fun s=>pX (aH (aA s w))*((u s 0*pX (-(aA s w 1)))*qD (aA s w 2)+u s 1*qC (aA s w 2)):=by ext s;dsimp[b,aV];rw[L4,xH]
   rw[e];exact o.mul (((k 0).mul p|>.mul (CJ.differentiableAt.comp t (h 2))).add ((k 1).mul (CK.differentiableAt.comp t (h 2))))
  have r:rI R (fun s=>b s 1) t:=by
   have e:(fun s=>b s 1)=fun s=>pX (aH (aA s w))*(-(u s 0*pX (-(aA s w 1)))*qC (aA s w 2)+u s 1*qD (aA s w 2)):=by ext s;dsimp[b,aV];rw[L4,xH]
   rw[e];exact o.mul ((((k 0).mul p).neg.mul (CK.differentiableAt.comp t (h 2))).add ((k 1).mul (CJ.differentiableAt.comp t (h 2))))
  fin_cases i
  · exact q
  · exact r
  · have x:rI R (fun s=>aG (aA s w) 2) t:=(P3 2).differentiableAt.comp t
      ((eM.differentiable (by simp) _).comp t l)
    have y:rI R (fun s=>aQ (aA s w) 2) t:=(P3 2).differentiableAt.comp t
      ((iJ.differentiable (by simp) _).comp t l)
    exact ((k 2).sub (q.mul x)).sub (r.mul y)
 have m:∀ t,yC (fun s=>b s 0) t=0/\yC (fun s=>b s 1) t=b t 2/\yC (fun s=>b s 2) t= -aT (aA t w)*b t 1:=fun t=>by
  set a:=aA t w
  have A:qH (fun s=>aG (aA s w)) (qA R aG a (aG a)) t:=by
   simpa[uE] using (eM.differentiable (by simp) a).hasFDerivAt.comp_hasDerivAt t
    (aN.d t w)
  have B:qH (fun s=>aQ (aA s w)) (qA R aQ a (aG a)) t:=by
   simpa[uE] using (iJ.differentiable (by simp) a).hasFDerivAt.comp_hasDerivAt t
    (aN.d t w)
  have D:=B1 t (aP w);have E:=(((c t 0).hasDerivAt.smul A).add ((c t 1).hasDerivAt.smul B)).add ((c t 2).hasDerivAt.smul D);have e:=(n t).unique (E.congr_of_eventuallyEq (qQ fun s=>fX (aA s w) (u s)))
  have F:qA R aG a (u t)=b t 0•qA R aG a (aG a)+b t 1•qA R aG a (aQ a)+b t 2•aQ a:=by
   conv_lhs=>rw[fX a (u t)]
   rw[zV,zV,vD,vD,vD,(mD a).1]
  rw[F] at e;have G:=(mD a).2.2;have H:(0:E3)=yC (fun s=>b s 0) t•aG a+(yC (fun s=>b s 1) t-b t 2)•aQ a+(yC (fun s=>b s 2) t+aT a*b t 1)•aP a:=by ext i;have hi:=rP e i;have v:=rP G i;change qA R aG a (aQ a) i-qA R aQ a (aG a) i=(-aT a)*aP a i at v;simp only[zR,uX,Pi.zero_apply,rH,vS] at hi;change b t 0*qA R aG a (aG a) i+b t 1*qA R aG a (aQ a) i+b t 2*aQ a i=((b t 0*qA R aG a (aG a) i+yC (fun s=>b s 0) t*aG a i)+(b t 1*qA R aQ a (aG a) i+yC (fun s=>b s 1) t*aQ a i))+(0+yC (fun s=>b s 2) t*aP a i) at hi;change (0:R)=yC (fun s=>b s 0) t*aG a i+(yC (fun s=>b s 1) t-b t 2)*aQ a i+(yC (fun s=>b s 2) t+aT a*b t 1)*aP a i;linear_combination hi-b t 1*v
  have f:=eV H
  have J:aV a 0=![0,0,0]:=
   eV (by simp:(0:E3)=(0:R)•aG a+(0:R)•aQ a+
          (0:R)•aP a)
  rw[J] at f;have L:(0:R)=yC (fun s=>b s 1) t-b t 2:=rP f 1;have N:(0:R)=yC (fun s=>b s 2) t+aT a*b t 1:=rP f 2;exact ⟨(rP f 0).symm,by linarith,by linarith⟩
 refine ⟨fun t=>?_,fun t=>?_,fun t=>?_⟩
 · have K:=F7 (fun s=>c s 0) (fun s=>(m s).1) t 0;have f:u 0=g:=by dsimp[u];rw[show aA 0=id from xT aN.z,(uP w).fderiv];rfl
   exact K.trans (by change aV (aA 0 w) (u 0) 0=_;rw[aN.z,f])
 · simpa[(m t).2.1] using (c t 1).hasDerivAt
 · simpa[(m t).2.2] using (c t 2).hasDerivAt
lemma oV (w b:E3) {t:R} (e:0<=t):|aV (aA (-t) w) (qA R (aA (-t)) w b) 1|<=(|aV w b 1|+|aV w b 2|)*pX ((11/10)*t):=by
 set a:R->E3:=fun s=>aV (aA s w) (qA R (aA s) w b);obtain ⟨_,f,h⟩:=iK w b;have i:a 0=aV w b:=by dsimp[a];rw[aN.z,show aA 0=id from xT aN.z,(uP w).fderiv];rfl
 let g:R->R:=fun s=>pX (-(11/5)*s)*((a (-s) 1)^2+(a (-s) 2)^2)
 have c:∀ s,qH g (pX (-(11/5)*s)*(-(11/5)*((a (-s) 1)^2+(a (-s) 2)^2)-2*(1-aT (aA (-s) w))*(a (-s) 1)*(a (-s) 2))) s:=fun s=>by
  have j:qH (fun r=>a (-r) 1) (-(a (-s) 2)) s:=by simpa[uE] using (f (-s)).comp s (zF s).neg
  have k:qH (fun r=>a (-r) 2) (aT (aA (-s) w)*a (-s) 1) s:=by simpa[uE] using (h (-s)).comp s (zF s).neg
  have l:qH (fun r=>pX (-(11/5)*r)) (-(11/5)*pX (-(11/5)*s)) s:=by simpa[uE,tO] using (rQ (-(11/5)*s)).comp s ((zF s).const_mul (-(11/5)))
  exact (l.mul ((j.pow 2).add (k.pow 2))).congr_deriv (by simp;ring)
 have m:∀ s,yC g s<=0:=fun s=>by
  rw[(c s).deriv];refine K1 (qF _).le ?_;have v:=fC (aA (-s) w)
  have x:0<=1-aT (aA (-s) w)/\1-aT (aA (-s) w)<=11/5:=
   ⟨by nlinarith,by nlinarith⟩
  have y:-2*((a (-s) 1)*(a (-s) 2))<=(a (-s) 1)^2+(a (-s) 2)^2:=by nlinarith[rD (a (-s) 1+a (-s) 2)]
  nlinarith[rD (a (-s) 1),rD (a (-s) 2)]
 have n:g t<=g 0:=antitone_of_deriv_nonpos (fun s=>(c s).differentiableAt) m e
 have o:(a (-t) 1)^2<=((|aV w b 1|+|aV w b 2|)*pX ((11/10)*t))^2:=by
  have d:=qG n (qF ((11/5)*t)).le;have p:pX ((11/5)*t)*pX (-(11/5)*t)=1:=by rw[<-rC];ring_nf;exact sM
  have q:pX ((11/10)*t)^2=pX ((11/5)*t):=by rw[sq,<-rC];congr 1;ring
  dsimp[g] at d;rw[<-uL,p,yM,neg_zero,vS,sM,yM,i] at d;rw[mul_pow,q];have u:(aV w b 1)^2+(aV w b 2)^2<=(|aV w b 1|+|aV w b 2|)^2:=by nlinarith[U5 (aV w b 1),U5 (aV w b 2),qO (aV w b 1),qO (aV w b 2)]
  nlinarith[rD (a (-t) 2),qN u (qF ((11/5)*t)).le]
 exact M3 o (by positivity)
def aR (w:E3) (t:R):R:=aV (aA t w) (qA R (aA t) w (aP w)) 1
def cO (w:E3) (t:R):R:=aV (aA t w) (qA R (aA t) w (aP w)) 2
lemma eZ (w:E3):aR w 0=0/\cO w 0=1/\(∀ t,qA R (aA t) w (aP w)=aR w t•aQ (aA t w)+cO w t•aP (aA t w))/\(∀ t,qH (aR w) (cO w t) t)/\(∀ t,qH (cO w) (-aT (aA t w)*aR w t) t):=by
 have a:aV w (aP w)=![0,0,1]:=
  eV (by simp:aP w=(0:R)•aG w+(0:R)•aQ w+
         (1:R)•aP w)
 have b:qA R (aA 0) w (aP w)=aP w:=by rw[show aA 0=id from xT aN.z,(uP w).fderiv];rfl
 obtain ⟨d,e,f⟩:=iK w (aP w)
 refine ⟨by simp[aR,aN.z,b,a],
            by simp[cO,aN.z,b,a],fun t=>?_,e,f⟩
 have c:=fX (aA t w) (qA R (aA t) w (aP w));have g:aV (aA t w) (qA R (aA t) w (aP w)) 0=0:=by have:=d t;dsimp only at this;rw[this,a];rfl
 rw[g,CN,xE] at c;exact c
lemma oW (k:ℤ) (w:E3) (t:R):aR (bK k w) t=aR w t:=by
 have a:∀ u,qR (bK k) (tJ R E3) u:=fun u=>eB fun i=>by
   fin_cases i
   · exact (P3 0).hasFDerivAt
   · exact (P3 1).hasFDerivAt
   · simpa[bK] using ((P3 2).hasFDerivAt.add_const ((k:R)*(2*qZ)))
 have b:∀ u,rI R (aA t) u:=fun u=>
  (aN.c.comp (sF.prodMk D3)).differentiable (by simp) u
 have d:qA R (aA t∘bK k) w=qA R (aA t) (bK k w):=by rw[(b (bK k w)).hasFDerivAt.comp w (a w)|>.fderiv,O2]
 have e:qA R (bK k∘aA t) w=qA R (aA t) w:=by rw[((a (aA t w)).comp w (b w).hasFDerivAt).fderiv,AC]
 have f:qA R (aA t) (bK k w)=qA R (aA t) w:=by rw[<-d,show aA t∘bK k=bK k∘aA t from xT (gR k t),e]
 dsimp only[aR];rw[f,gR];change aV (bK k (aA t w)) (qA R (aA t) w (aP w)) 1=_;set u:=aA t w;set v:=qA R (aA t) w (aP w)
 have g:aE (bK k u)=aE u:=by ext i;fin_cases i<;>rfl
 dsimp only[aV,aH,rW,rM];rw[g,show (bK k u) 1=u 1 from rfl,show (bK k u) 2=u 2+(k:R)*(2*qZ) from rfl,xX,xW]
lemma dZ (w:E3):(∀{t:R},0<=t->t<=aR w t/\1<=cO w t/\rL ((19/20)*t)/(19/20)<=aR w t/\aR w t<=rL ((21/20)*t)/(21/20))/\(∀{t:R},0<=t->t<=1->|aR w t-t|<=2*t^2)/\(∀{t:R},1<=t->19/20<=cO w t/aR w t/\cO w t/aR w t<=2):=by
 obtain ⟨n,E,_,l,v⟩:=eZ w;have a1:qJ (aR w):=C_ fun s=>(l s).continuousAt;have b6:qJ (cO w):=C_ fun s=>(v s).continuousAt
 have F:∀{t:R},0<=t->0<=aR w t:=fun{t} c=>by
  suffices ∀ j:R,0<j->0<aR w t+j*pX (2*t) by by_contra b7;push Not at b7;have a2:0<(-aR w t)/(2*pX (2*t)):=E7 (by linarith) (by positivity);have:=this _ a2;rw[uM,mul_div_mul_right _ _ (qF (2*t)).ne'] at this;linarith
  intro j a2;let f:R->R:=fun s=>aR w s+j*pX (2*s);let g:R->R:=fun s=>cO w s+2*j*pX (2*s)
  have x:∀ s,qH f (g s) s:=fun s=>(l s).add (((rQ (2*s)).comp s
    ((rZ s).const_mul 2)).const_mul j|>.congr_deriv (by ring))
  have G:∀ s,qH g (-aT (aA s w)*aR w s+4*j*pX (2*s)) s:=fun s=>(v s).add (((rQ (2*s)).comp s
    ((rZ s).const_mul 2)).const_mul (2*j)|>.congr_deriv (by ring))
  let B:Set R:={s∈Icc 0 t | g s<=0}
  have b8:∀ s∈Icc 0 t,0<g s:=by
   by_contra a3;push Not at a3;obtain ⟨b9,c0,c1⟩:=a3;have c2:B.Nonempty:=⟨b9,c0,c1⟩;have c3:CO B:=DB.inter (DW (C_ fun s=>(G s).continuousAt) qB);set y:=sInf B;have A:y∈B:=c3.csInf_mem c2 ⟨0,fun s b=>b.1.1⟩;have f0:0<g 0:=by dsimp[g];rw[E];positivity
   have H:0<y:=wR A.1.1 (fun he=>by rw[<-he] at A;linarith[A.2]);have c4:∀ s∈Ico 0 y,0<=g s:=fun s b=>by by_contra a4;push Not at a4;exact U7.mpr (csInf_le (s:=B) ⟨0,fun r d=>d.1.1⟩ ⟨⟨b.1,qE b.2.le A.1.2⟩,a4.le⟩) b.2
   have c5:∀ s∈Icc 0 y,0<=f s:=fun s b=>by
    have c6:0<f 0:=by dsimp[f];rw[n];positivity
    have i:=vU (yI 0 y) (C_ fun r=>(x r).continuousAt).continuousOn (fun r _=>(x r).differentiableAt.differentiableWithinAt)
     (fun r d=>by rw[(x r).deriv];exact c4 r (by rw[AG] at d;exact ⟨d.1.le,d.2⟩))
     (wD.mpr H.le) b b.1
    linarith
   have f1:=vU (yI 0 y) (C_ fun r=>(G r).continuousAt).continuousOn (fun r _=>(G r).differentiableAt.differentiableWithinAt) (fun r d=>by
     rw[(G r).deriv];have Q:=fC (aA r w);have f2:=c5 r (xC d);have f3:0<j*pX (2*r):=by positivity
     have:-aT (aA r w)*aR w r+4*j*pX (2*r)=(-aT (aA r w))*(aR w r+j*pX (2*r))+
      (4+aT (aA r w))*(j*pX (2*r)):=by ring
     rw[this];nlinarith)
    (wD.mpr H.le) (wO.mpr H.le) H.le
   linarith[A.2]
  have c6:0<f 0:=by dsimp[f];rw[n];positivity
  have i:=vU (yI 0 t) (C_ fun r=>(x r).continuousAt).continuousOn (fun r _=>(x r).differentiableAt.differentiableWithinAt)
   (fun r d=>by rw[(x r).deriv];exact (b8 r (xC d)).le)
   (wD.mpr c) (wO.mpr c) c
  linarith
 have a5:∀{t:R},0<=t->1<=cO w t:=fun{t} c=>by
  have i:=vU (yI 0 t) b6.continuousOn (fun r _=>(v r).differentiableAt.differentiableWithinAt) (fun r d=>by
    rw[(v r).deriv];have Q:=(fC (aA r w)).2
    exact uN (by nlinarith) (F (xC d).1))
   (wD.mpr c) (wO.mpr c) c
  rwa[E] at i
 have S:∀{t:R},0<=t->t<=aR w t:=fun{t} c=>by
  let J:R->R:=fun s=>aR w s-s;have a6:∀ r,qH J (cO w r-1) r:=fun r=>(l r).sub (zF r)
  have i:=vU (f:=J) (yI 0 t) (by dsimp[J];fun_prop)
   (fun r _=>(a6 r).differentiableAt.differentiableWithinAt)
   (fun r d=>by rw[(a6 r).deriv];linarith[a5 (xC d).1])
   (wD.mpr c) (wO.mpr c) c
  dsimp[J] at i;rw[n] at i;linarith
 have a7:∀ e:R,0<e->
  let k:R->R:=fun s=>rL (e*s)/e;let W:R->R:=fun s=>cO w s*k s-aR w s*sO (e*s)
  W 0=0/\
  (∀ s,qH k (sO (e*s)) s)/\
  (∀ s,qH W ((-aT (aA s w)-e^2)*aR w s*k s) s)/\
  rB (fun s=>aR w s/k s) (T1 0 (Ioi 0)) (nhds 1):=by
  intro e a8 k W;have T:∀ s,qH k (sO (e*s)) s:=fun s=>by have m:=((G4 (e*s)).comp s ((rZ s).const_mul e)).div_const e;exact m.congr_deriv (by field_simp[a8.ne'])
  have c7:∀ s,qH (fun r=>sO (e*r)) (e*rL (e*s)) s:=fun s=>by simpa[uE,tO] using (C0 (e*s)).comp s ((zF s).const_mul e)
  have c8:∀ s,qH W ((-aT (aA s w)-e^2)*aR w s*k s) s:=fun s=>((v s).mul (T s)).sub ((l s).mul (c7 s))|>.congr_deriv
    (by dsimp[k];field_simp[a8.ne'];ring)
  have c9:rB (fun s=>aR w s/s) (T1 0 (Ioi 0)) (nhds 1):=by have:=(l 0).tendsto_slope_zero_right;simpa[n,E,rH,inv_mul_eq_div] using this
  have d0:rB (fun s=>k s/s) (T1 0 (Ioi 0)) (nhds 1):=by have:=(T 0).tendsto_slope_zero_right;simpa[k,rH,inv_mul_eq_div] using this
  have a9:rB (fun s=>(aR w s/s)/(k s/s)) (T1 0 (Ioi 0)) (nhds (1/1)):=c9.div d0 tM;rw[div_one] at a9;refine ⟨by simp[W,k,n],T,c8,a9.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (b:0<s)
  rw[div_div_div_cancel_right₀ b.ne']
 obtain ⟨d1,U,V,d2⟩:=a7 (19/20) (by norm_num);obtain ⟨d3,X,Y,d4⟩:=a7 (21/20) (by norm_num)
 have b0:∀{t:R},0<=t->0<=cO w t*(rL ((19/20)*t)/(19/20))-aR w t*sO ((19/20)*t):=fun{t} c=>by
  have i:=vU (yI 0 t) (C_ fun r=>(V r).continuousAt).continuousOn (fun r _=>(V r).differentiableAt.differentiableWithinAt) (fun r d=>by
    rw[(V r).deriv];have Z:0<=r:=(xC d).1;have Q:=(fC (aA r w)).2
    have o:0<=rL ((19/20)*r)/(19/20):=
     S7 (DS.mpr (by positivity)) (by norm_num)
    exact uN (uN (by nlinarith) (F Z)) o)
   (wD.mpr c) (wO.mpr c) c
  rwa[d1] at i
 have b1:∀{t:R},0<=t->cO w t*(rL ((21/20)*t)/(21/20))-aR w t*sO ((21/20)*t)<=0:=fun{t} c=>by
  have i:=wL (yI 0 t) (C_ fun r=>(Y r).continuousAt).continuousOn (fun r _=>(Y r).differentiableAt.differentiableWithinAt) (fun r d=>by
    rw[(Y r).deriv];have Z:0<=r:=(xC d).1;have Q:=(fC (aA r w)).1
    have o:0<=rL ((21/20)*r)/(21/20):=
     S7 (DS.mpr (by positivity)) (by norm_num)
    exact B0 (B0 (by nlinarith)
     (F Z)) o)
   (wD.mpr c) (wO.mpr c) c
  rwa[d3] at i
 have d5:∀{t:R},0<=t->rL ((19/20)*t)/(19/20)<=aR w t:=fun{t} c=>by
  rcases yG c with rfl | p
  · simp[n]
  let K:R->R:=fun s=>rL ((19/20)*s)/(19/20)
  have L:∀{s:R},0<s->0<K s:=fun{s} b=>
   E7 (yY.mpr (by positivity)) (by norm_num)
  have d6:MonotoneOn (fun s=>aR w s/K s) (Ioi 0):=vU (convex_Ioi 0) (fun s (b:0<s)=>(a1.continuousAt.div (U s).continuousAt (L b).ne').continuousWithinAt)
    (fun s b=>((l s).div (U s) (L (by simpa using b)).ne').differentiableAt.differentiableWithinAt)
    (fun s b=>by
     have D:0<s:=by simpa using b
     have hd:qH (fun r=>aR w r/K r) _ s:=(l s).div (U s) (L D).ne'
     rw[hd.deriv];exact S7 (b0 D.le) (rD _))
  have d7:1<=aR w t/K t:=R6 d2 (by
    filter_upwards [Ioo_mem_nhdsGT p] with s b
    exact d6 (mem_Ioi.mpr b.1) (mem_Ioi.mpr p) b.2.le)
  exact (DA (L p)).mp d7
 have b2:∀{t:R},0<=t->aR w t<=rL ((21/20)*t)/(21/20):=fun{t} c=>by
  rcases yG c with rfl | p
  · simp[n]
  let N:R->R:=fun s=>rL ((21/20)*s)/(21/20)
  have O:∀{s:R},0<s->0<N s:=fun{s} b=>
   E7 (yY.mpr (by positivity)) (by norm_num)
  have d8:AntitoneOn (fun s=>aR w s/N s) (Ioi 0):=wL (convex_Ioi 0) (fun s (b:0<s)=>(a1.continuousAt.div (X s).continuousAt (O b).ne').continuousWithinAt)
    (fun s b=>((l s).div (X s) (O (by simpa using b)).ne').differentiableAt.differentiableWithinAt)
    (fun s b=>by
     have D:0<s:=by simpa using b
     have hd:qH (fun r=>aR w r/N r) _ s:=(l s).div (X s) (O D).ne'
     rw[hd.deriv];exact div_nonpos_of_nonpos_of_nonneg (b1 D.le) (rD _))
  have d9:aR w t/N t<=1:=EN d4 (by
    filter_upwards [Ioo_mem_nhdsGT p] with s b
    exact d8 (mem_Ioi.mpr b.1) (mem_Ioi.mpr p) b.2.le)
  exact (P8 (O p)).mp d9
 refine ⟨fun{t} c=>⟨S c,a5 c,d5 c,b2 c⟩,fun{t} c b3=>?_,fun{t} b3=>?_⟩
 · rw[tL (by linarith[S c])]
   have e0:pX (21/20:R)<=4:=by
    have:=uU (-(21/20:R));have hp:pX (21/20:R)*pX (-(21/20:R))=1:=by rw[<-rC,vT,sM]
    have h:=sI.mpr (show (21/20:R)<=2*(11/20) by norm_num)
    have f4:pX (11/20:R)<=20/9:=by
     have m:=uU (-(11/20:R));have u:pX (11/20:R)*pX (-(11/20:R))=1:=by rw[<-rC,vT,sM]
     nlinarith[qF (11/20:R)]
    have f5:pX (2*(11/20:R))=pX (11/20:R)^2:=by rw[sq,<-rC];ring_nf
    have h7:pX (7/20:R)<=20/13:=by
     have m:=uU (-(7/20:R));have u:pX (7/20:R)*pX (-(7/20:R))=1:=by rw[<-rC,vT,sM]
     nlinarith[qF (7/20:R)]
    have e1:pX (21/20:R)=pX (7/20:R)^3:=by rw[pow_three,<-rC,<-rC];congr 1;ring
    rw[e1];exact qE (S9 (qF _).le h7 3) (by norm_num)
   have e2:∀ s∈Icc (0:R) 1,aR w s<=2:=fun s b=>by
    have m:=b2 b.1
    have u:rL ((21/20)*s)<=rL (21/20):=
     Real.sinh_le_sinh.mpr (by linarith[b.2])
    have e3:rL (21/20:R)=(pX (21/20)-pX (-(21/20)))/2:=FN _;have h3:rL ((21/20)*s)<=21/10:=by linarith[qF (-(21/20:R)),e0,u,e3]
    rw[R7 (by norm_num:(0:R)<21/20)] at m;linarith
   have e4:∀ s∈Icc (0:R) 1,cO w s<=1+4*s:=fun s b=>by
    have b4:∀ r,qH (fun q=>cO w q-4*q) (-aT (aA r w)*aR w r-4) r:=
     fun r=>((v r).sub ((zF r).const_mul 4)).congr_deriv (by ring)
    have i:=wL (f:=fun q=>cO w q-4*q) (yI 0 s)
     (by fun_prop) (fun r _=>(b4 r).differentiableAt.differentiableWithinAt)
     (fun r d=>by
      have z:=xC d;rw[(b4 r).deriv]
      nlinarith[(fC (aA r w)).1,e2 r ⟨z.1,qE z.2 b.2⟩,F z.1])
     (wD.mpr b.1) (wO.mpr b.1) b.1
    dsimp at i;linarith[E]
   have b5:∀ r,qH (fun q=>aR w q-q-2*q^2) (cO w r-1-4*r) r:=fun r=>(((l r).sub (zF r)).sub
     (((zF r).pow 2).const_mul 2)).congr_deriv (by ring)
   have i:=wL (f:=fun q=>aR w q-q-2*q^2) (yI 0 t)
    (by fun_prop) (fun r _=>(b5 r).differentiableAt.differentiableWithinAt)
    (fun r d=>by
     have z:=xC d;rw[(b5 r).deriv]
     linarith[e4 r ⟨z.1,qE z.2 b3⟩])
    (wD.mpr c) (wO.mpr c) c
   simp[n] at i;linarith
 · have a0:0<=t:=by linarith
   have P:0<aR w t:=by linarith[S a0]
   refine ⟨?_,?_⟩
   · have hW:=b0 a0;have o:0<rL ((19/20)*t):=yY.mpr (by positivity);have e5:rL ((19/20)*t)<=sO ((19/20)*t):=by rw[FN,AD];linarith[qF (-((19/20)*t))]
     rw[R7 P]
     have m:aR w t*sO ((19/20)*t)<=
      cO w t*(rL ((19/20)*t)/(19/20)):=by linarith
     have u:aR w t*rL ((19/20)*t)<=(cO w t/(19/20))*rL ((19/20)*t):=by
      calc
       aR w t*rL ((19/20)*t)
       <= aR w t*sO ((19/20)*t):=
        qG e5 P.le
       _<=(cO w t/(19/20))*rL ((19/20)*t):=by linarith
     have h3:=le_of_mul_le_mul_right u o;linarith
   · have hW:=b1 a0;have o:0<rL ((21/20)*t):=yY.mpr (by positivity)
     have e6:sO ((21/20)*t)<=(3/2)*rL ((21/20)*t):=by
      rw[AD,FN];set a:=(21/20)*t;have ha:21/20<=a:=by dsimp[a];linarith
      have e7:(5:R)<=pX (2*a):=by
       have m:=uU a;have u:(21/20:R)+1<=pX a:=by linarith
       have h3:pX (2*a)=pX a^2:=by rw[sq,<-rC];congr 1;ring
       have h4:=uU (a/2);have h5:pX (2*a)=pX (a/2)^4:=by rw[show (4:ℕ)=2+2 from rfl,pow_add,sq,<-rC,<-rC];congr 1;ring
       rw[h5];have h6:(61/40:R)<=pX (a/2):=by linarith
       exact qE (by norm_num:(5:R)<=(61/40)^4) (by gcongr)
      have e8:pX a*pX (-a)=1:=by rw[<-rC,vT,sM]
      have e9:pX (2*a)=pX a^2:=by rw[sq,<-rC];congr 1;ring
      have f6:5*pX (-a)<=pX a:=by have:=qN e7 (qF (-a)).le;rw[e9,sq,uL,e8,uW] at this;exact this
      linarith
     rw[wN P]
     have m:(cO w t/(21/20))*rL ((21/20)*t)<=(3/2*aR w t)*rL ((21/20)*t):=by
      calc
       (cO w t/(21/20))*rL ((21/20)*t)
       <= aR w t*sO ((21/20)*t):=by linarith
       _<=(3/2*aR w t)*rL ((21/20)*t):=by nlinarith[qG e6 P.le]
     have u:=le_of_mul_le_mul_right m o;linarith
def aF (a:H2) (b:R):E3:=![a.1.re,rG a.1.im,b]
lemma fQ (a:H2) (b:R):aE (aF a b)=aB a:=by
 ext i;fin_cases i
 · rfl
 · change pX (rG a.1.im)=a.1.im;exact vJ a.2
lemma gU (a:H2) (b:R):aS (aF a b)=a:=
 dY.injective (by rw[bX,fQ])
def aY (u:E2):R:=rT (u 0^2+u 1^2)
def bL (u:E2):R:=((u 0:C)+(u 1:C)*qW).arg
lemma fJ (u:E2):0<=aY u:=W7 _
lemma kZ {u:E2}:aY u=0↔u=0:=by
 refine ⟨fun h=>?_,fun h=>by subst h;simp[aY]⟩
 have a:u 0^2+u 1^2=0:=
  (Real.sqrt_eq_zero (by positivity)).mp h
 ext i;fin_cases i
 · show u 0=0;nlinarith[rD (u 1)]
 · show u 1=0;nlinarith[rD (u 0)]
lemma fK {u:E2} (a:u≠0):0<aY u:=wR (fJ u) (fun h=>a (kZ.mp h.symm))
lemma gV (u:E2):aY u*qD (bL u)=u 0/\aY u*qC (bL u)=u 1:=by
 let z:C:=(u 0:C)+(u 1:C)*qW;have a:‖z‖=aY u:=by rw[J6];simp[z,aY]
 have b:z.re=u 0:=by simp[z]
 have c:z.im=u 1:=by simp[z]
 exact ⟨by rw[<-a,<-b];exact I7 z,
           by rw[<-a,<-c];exact I8 z⟩
lemma jZ {a b:R} (hc:qD a=qD b) (c:qC a=qC b):∃ k:ℤ,a=b+(k:R)*(2*qZ):=by
 have d:G0 ((a:C)*qW)=G0 ((b:C)*qW):=by rw[G3,G3,<-zJ,<-zK,<-zJ,<-zK,hc,c]
 obtain ⟨k,e⟩:=E9.mp d;refine ⟨k,?_⟩;have f:=sE AM e;simp[wQ,uZ] at f;linarith
def bB (a:H2) (u:E2):E2:=aE (aA (aY u) (aF a (bL u)))
def cV (a:H2) (v:E2):H2:=aS (aA (pX (aK (aB a))*aY v) (aF a (bL v)))
lemma iL (a:H2) (v:E2):aB (cV a v)=bB a (pX (aK (aB a))•v):=by
 set c:=pX (aK (aB a));have b:0<c:=qF _
 have d:aY (c•v)=c*aY v:=by
  dsimp[aY]
  rw[show (c*v 0)^2+(c*v 1)^2=c^2*(v 0^2+v 1^2) by ring,
   Real.sqrt_mul (rD c),Q4 b.le]
 have e:bL (c•v)=bL v:=by
  dsimp[bL]
  have:(((c*v 0:R):C)+((c*v 1:R):C)*qW)=
   (c:C)*((v 0:C)+(v 1:C)*qW):=by push_cast;ring
  rw[this,JS _ b]
 dsimp only[cV,bB];rw[bX,d,e]
lemma iM (b:H2) {r:R} (e:0<=r) (a:R):
 let u:E2:=r• ![qD a,qC a]
 aY u=r/\
 (0<r->∃ k:ℤ,bL u=a+(k:R)*(2*qZ))/\
 aE (aA (aY u) (aF b (bL u)))=aE (aA r (aF b a))/\
 aS (aA (aY u) (aF b (bL u)))=aS (aA r (aF b a)):=by
 intro u
 have d:aY u=r:=by
  dsimp[aY,u]
  rw[show (r*qD a)^2+(r*qC a)^2=
   r^2*(qD a^2+qC a^2) by ring,
   sG,uW,Q4 e]
 have f:0<r->∃ k:ℤ,bL u=a+(k:R)*(2*qZ):=fun c=>by
  obtain ⟨g,h⟩:=gV u;rw[d] at g h
  exact jZ
   (uD c.ne' (by simpa[u] using g))
   (uD c.ne' (by simpa[u] using h))
 have j:aE (aA (aY u) (aF b (bL u)))=aE (aA r (aF b a)):=by
  rw[d];rcases yG e with rfl | c
  · simp[aN.z,fQ]
  · obtain ⟨k,l⟩:=f c
    have m:aF b (bL u)=bK k (aF b a):=by ext i;fin_cases i<;>simp[aF,bK,l]
    rw[m,gR];ext i;fin_cases i<;>rfl
 exact ⟨d,f,j,dY.injective
  (by rw[bX,bX,j])⟩
lemma gW (b:H2) {r:R} (c:0<=r) (a:R):bB b (r• ![qD a,qC a])=aE (aA r (aF b a)):=(iM b c a).2.2.1
lemma fY (a:H2) {r:R} (c:0<=r) (b:R):cV a (r•bM a b)=aS (aA r (aF a b)):=by
 refine dY.injective ?_;rw[iL,bX]
 have d:pX (aK (aB a))•(r•bM a b)=r• ![qD b,qC b]:=by
  dsimp[bM];ext i;simp only[uX,rH];have e:pX (aK (aB a))*pX (-aK (aB a))=1:=by rw[<-rC,vT,sM]
  linear_combination r*(![qD b,qC b] i)*e
 rw[d,gW a c b]
lemma oX (a:H2) (v:E2) (t:R):cV a (t•v)=aS (aA (t*(pX (aK (aB a))*aY v)) (aF a (bL v))):=by
 set s:=pX (aK (aB a));have c:0<s:=qF _
 have d:v=(s*aY v)•bM a (bL v):=by
  obtain ⟨g,h⟩:=gV v;have e:s*pX (-aK (aB a))=1:=by dsimp[s];rw[<-rC,vT,sM]
  ext i;fin_cases i
  · show v 0=s*aY v*(pX (-aK (aB a))*qD (bL v))
    linear_combination -g-aY v*qD (bL v)*e
  · show v 1=s*aY v*(pX (-aK (aB a))*qC (bL v))
    linear_combination -h-aY v*qC (bL v)*e
 rcases ID 0 t with f | f
 · have b:t•v=(t*(s*aY v))•bM a (bL v):=by
    conv_lhs=>rw[d]
    rw[X4]
   rw[b,fY a (uN f (uN c.le (fJ v)))]
 · have b:t•v=((-t)*(s*aY v))•bM a (bL v+qZ):=by
    conv_lhs=>rw[d]
    ext i;simp only[bM,uX,rH]
    fin_cases i<;>simp[M8,M9]<;>ring
   rw[b,fY a (uN (by linarith) (uN c.le (fJ v)))]
   have j:aF a (bL v+qZ)=bS (aF a (bL v)):=by ext i;fin_cases i<;>rfl
   have k:=jW ((-t)*(s*aY v)) (aF a (bL v));rw[j,show t*(s*aY v)= -((-t)*(s*aY v)) by ring,k]
   exact dY.injective
    (by rw[bX,bX];ext i;fin_cases i<;>rfl)
lemma oY (w:E3):KO gX (fun t=>aS (aA t w)):=by
 let e:R->E3:=fun t=>aA t w;have m:yC e=aG∘e:=xT fun t=>(aN.d t w).deriv;have x:sS R (1:ℕ) e:=contDiff_one_iff_deriv.mpr ⟨fun t=>(aN.d t w).differentiableAt,m▸eM.continuous.comp (C_ fun t=>(aN.d t w).continuousAt)⟩
 have y:sS R (2:ℕ∞) e:=(contDiff_succ_iff_deriv (n:=(1:ℕ∞))).mpr
   ⟨fun t=>(aN.d t w).differentiableAt,by simp,
    m▸(eM.of_le (by simp)).comp x⟩
 have o:sS R (2:ℕ∞) (fun t=>aE (e t)):=(fI.of_le (D7.mpr IB)).comp y;have q:(aB∘fun t=>aS (e t))=fun t=>aE (e t):=xT fun t=>bX (e t);refine ⟨dY.continuous_iff.mpr (q.symm▸o.continuous),fun t i _=>?_⟩
 cases i
 refine ⟨by change yS R (2:ℕ∞) (aB∘_) t;rw[q];exact o.contDiffAt,fun k=>?_⟩;have h:∀ a:F2,(fun s=>fA.chart () (aS (e s)) a)=fun s=>aE (e s) a:=fun a=>xT fun s=>rP (bX (e s)) a;have j:∀ s,qH (fun r=>aE (e r) 0) (pX (-aK (aE (e s)))*qD (e s 2)) s:=fun s=>by have z:=((P3 0).hasFDerivAt.comp_hasDerivAt s (aN.d s w));refine z.congr_deriv ?_;change pX (e s 1)*pX (-aH (e s))*qD (e s 2)=_;dsimp[aK,aH,aE];rw[zQ,neg_sub,zW,rC]
 have l:∀ s,qH (fun r=>aE (e r) 1) (pX (-aK (aE (e s)))*qC (e s 2)) s:=fun s=>by have A:=((P3 1).hasFDerivAt.comp_hasDerivAt s (aN.d s w));refine ((rQ (e s 1)).comp s A).congr_deriv ?_;change pX (e s 1)*(pX (-aH (e s))*qC (e s 2))=_;dsimp[aK,aH,aE];rw[zQ,neg_sub,zW,rC,uL]
 set p:=aE (e t);set f:=pX (-aK p);set c:=qD (e t 2);set g:=qC (e t 2);have B:bW 0 p=bH (e t):=by simpa[p,bH] using jO 0 (cH (e t))
 have D:bW 1 p=bF (e t)-(pX (e t 1))⁻¹:=by simpa[p,bF,aE] using jO 1 (cH (e t))
 have E:pX (e t 1)*pX (-aH (e t))=f:=by dsimp[f,p,aK,aH,aE];rw[zQ,neg_sub,zW,rC]
 have u:qH (fun r=>e r 2) (f*(-bW 0 p*g+bW 1 p*c)) t:=by have F:=((P3 2).hasFDerivAt.comp_hasDerivAt t (aN.d t w));refine F.congr_deriv ?_;change pX (-aH (e t))*(-(pX (e t 1)*bH (e t))*g+(pX (e t 1)*bF (e t)-1)*c)=_;rw[B,D,<-E];field_simp[(qF (e t 1)).ne']
 have v:qH (fun r=>pX (-aK (aE (e r)))) (-f^2*(bW 0 p*c+bW 1 p*g)) t:=by
  have G:qR aK (qA R aK p) p:=
   ((fG (cH (e t))).differentiableAt (by simp)).hasFDerivAt
  have H:qH (fun r=>aE (e r)) ![f*c,f*g] t:=yH.mpr (eB fun a=>by
    fin_cases a
    · exact (j t).hasFDerivAt
    · exact (l t).hasFDerivAt)
  have J:qH (fun r=>aK (aE (e r))) (f*(bW 0 p*c+bW 1 p*g)) t:=by
   refine (G.comp_hasDerivAt t H).congr_deriv ?_
   have K:(![f*c,f*g]:E2)=(f*c)•S_ 0+(f*g)•S_ 1:=by ext a;fin_cases a<;>simp
   rw[K,zV,vD,vD];dsimp[bW];ring
  have L:=(rQ (-aK p)).comp t J.neg
  exact (show qH (fun r=>pX (-aK (aE (e r)))) _ t from L).congr_deriv
   (by dsimp[f];ring)
 have N:qH (fun r=>qD (e r 2)) (-g*(f*(-bW 0 p*g+bW 1 p*c))) t:=by simpa[uE,g] using (wA (e t 2)).comp t u
 have O:qH (fun r=>qC (e r 2)) (c*(f*(-bW 0 p*g+bW 1 p*c))) t:=by simpa[uE,c] using (wY (e t 2)).comp t u
 have P:yC (yC (fun s=>aE (e s) 0)) t=f^2*(-bW 0 p*(c^2-g^2)-2*bW 1 p*c*g):=by rw[xT fun s=>(j s).deriv];exact ((v.mul N).congr_deriv (by ring)).deriv
 have Q:yC (yC (fun s=>aE (e s) 1)) t=f^2*(-2*bW 0 p*c*g+bW 1 p*(c^2-g^2)):=by rw[xT fun s=>(l s).deriv];exact ((v.mul O).congr_deriv (by ring)).deriv
 rw[h k,sT,sT,sT,h 0,h 1,show fA.chart () (aS (e t))=p from bX (e t),(j t).deriv,(l t).deriv];have S:∀ a b:F2,L1 gX () k a b p=eR k a b p:=fun a b=>fH gX () rfl k a b (cH (e t));simp only[S,eR];fin_cases k
 · dsimp only[wM,tX];rw[P];dsimp;ring
 · dsimp only[yR,tX];rw[Q];dsimp;ring
def bJ (w:E3):E3 →L[R] E2:=(P3 0).smulRight (S_ 0)+(pZ 1).smulRight (pX (w 1)•S_ 1)
lemma gY (w:E3):qR aE (bJ w) w:=eB fun i=>by
  fin_cases i
  · exact (P3 0).hasFDerivAt.congr_fderiv
     (rA fun v=>by simp[bJ])
  · exact (eD 1 (rQ (w 1))).congr_fderiv
     (rA fun v=>by simp[bJ,tO])
lemma eG (w:E3):bJ w (aG w)=pX (-aK (aE w))• ![qD (w 2),qC (w 2)]/\bJ w (aQ w)=pX (-aK (aE w))• ![-qC (w 2),qD (w 2)]/\bJ w (aP w)=0/\∀ u:E3,bE (aE w) (bJ w u) (bJ w u)=(aV w u 0)^2+(aV w u 1)^2:=by
 have b:pX (w 1)*pX (-aH w)=pX (-aK (aE w)):=by dsimp[aK,aH,aE];rw[zQ,neg_sub,zW,rC]
 have c:bJ w (aG w)=pX (-aK (aE w))• ![qD (w 2),qC (w 2)]:=by ext i;fin_cases i<;>(simp[bJ,aG,<-b];try ring)
 have d:bJ w (aQ w)=pX (-aK (aE w))• ![-qC (w 2),qD (w 2)]:=by ext i;fin_cases i<;>(simp[bJ,aQ,<-b];try ring)
 have e:bJ w (aP w)=0:=by ext i;fin_cases i<;>simp[bJ,aP]
 refine ⟨c,d,e,fun u=>?_⟩
 conv_lhs=>rw[fX w u]
 rw[zV,zV,vD,vD,vD,c,d,e,smul_zero,wK];dsimp only[bE,zR,uX,rH,rM,rW];have f:pX (2*aK (aE w))*pX (-aK (aE w))^2=1:=by rw[sq,<-uL,<-rC,<-rC];ring_nf;exact sM
 have g:=sG (w 2);set a:=aV w u 0;set j:=aV w u 1
 calc
  pX (2*aK (aE w))*
   ((a*(pX (-aK (aE w))*qD (w 2))+
    j*(pX (-aK (aE w))* -qC (w 2)))*
    (a*(pX (-aK (aE w))*qD (w 2))+
     j*(pX (-aK (aE w))* -qC (w 2)))+
    (a*(pX (-aK (aE w))*qC (w 2))+
     j*(pX (-aK (aE w))*qD (w 2)))*
    (a*(pX (-aK (aE w))*qC (w 2))+
     j*(pX (-aK (aE w))*qD (w 2))))
  = (pX (2*aK (aE w))*pX (-aK (aE w))^2)*
   ((a^2+j^2)*(qD (w 2)^2+qC (w 2)^2)):=by ring
  _=a^2+j^2:=by rw[f,g];ring
def cB (c:H2) (u:E2):E2 →L[R] E2:=if u=0 then pX (-aK (aB c))•tJ R E2 else
  let r:=aY u;let a:=bL u;let b:=aA r (aF c a);let d:E2 →L[R] R:=qD a•pZ 0+qC a•pZ 1;let e:E2 →L[R] R:=(-qC a)•pZ 0+qD a•pZ 1
  d.smulRight (bJ b (aG b))+e.smulRight ((aR (aF c a) r/r)•bJ b (aQ b))
lemma mE (l:H2) {u:E2} (A:u≠0):qR (bB l) (cB l u) u:=by
  set r:=aY u;set o:=bL u;have F:0<r:=fK A;obtain ⟨L,N⟩:=gV u;let m:R:=if 0<u 0\/u 1≠0 then 1 else -1;let B:R:=if 0<u 0\/u 1≠0 then 0 else qZ;let e:E2 →L[R] ℂ:=(P2 0).smulRight (1:ℂ)+(pZ 1).smulRight qW
  have W:m•e u∈BJ:=by
   rw[F6]
   by_cases h:0<u 0\/u 1≠0
   · simp only[m,h,↓reduceIte,Y1];rcases h with G | z
     · exact A8 (by simp[e,G])
     · exact D1 (by simp[e,z])
   · simp only[m,h,↓reduceIte,neg_one_smul];push Not at h;refine A8 ?_
     have c3:u 0<0:=wR h.1 fun G=>
      A (by ext i;fin_cases i<;> [exact G;exact h.2])
     simp[e];linarith
  let n:E2->R:=fun q=>(m•e q).arg+B;let y:E2 →L[R] R:=qD o•pZ 0+qC o•pZ 1;let t:E2 →L[R] R:=(-qC o/r)•pZ 0+(qD o/r)•pZ 1
  have X:qR aY y u:=by
   have Y:qR (fun q:E2=>q 0^2+q 1^2) ((2*u 0)•P2 0+(2*u 1)•pZ 1) u:=by
    have Z:=(P2 0).hasFDerivAt (x:=u);have p1:=(P2 1).hasFDerivAt (x:=u)
    exact ((Z.pow 2).add (p1.pow 2)).congr_fderiv
     (rA fun v=>by simp)
   have a0:u 0^2+u 1^2≠0:=by intro h;exact F.ne' (by simp[r,aY,h])
   refine ((Real.hasDerivAt_sqrt a0).comp_hasFDerivAt u Y).congr_fderiv (rA fun v=>?_);simp only[y,add_apply,smul_apply,sJ,rH];rw[show rT (u 0^2+u 1^2)=r from rfl,<-L,<-N];field_simp[F.ne'];ring
  have a1:qR n t u:=by
   have z:qR (fun q:E2=>m•e q) (m•e) u:=(e.hasFDerivAt (x:=u)).const_smul m;have a2:=((CU W).hasFDerivAt.restrictScalars R).comp u z;have H:qR (fun q=>(HD (m•e q)).im+B) _ u:=(I6.hasFDerivAt.comp u a2).add_const B
   have a3:qR n _ u:=H.congr_of_eventuallyEq
    (qQ fun q=>by simp[n,DR])
   refine a3.congr_fderiv (rA fun v=>?_)
   have a4:(m:ℂ)≠0:=by dsimp[m];split_ifs<;>norm_num
   have a5:(m•e u)⁻¹*(m•e v)=(e u)⁻¹*e v:=by simp only[KS];field_simp[a4]
   have a6:uY (e u)=r^2:=by
    have:e u=(u 0:ℂ)+(u 1:ℂ)*qW:=by simp[e]
    rw[this,BQ];exact (wP (by positivity)).symm
   simp only[sA,EH,N4,M7,smul_apply,rH];rw[tO (m•e v)];rw[a5,LB,a6];have a7:e u=(u 0:ℂ)+(u 1:ℂ)*qW:=by simp[e]
   have a8:e v=(v 0:ℂ)+(v 1:ℂ)*qW:=by simp[e]
   have a9:((starRingEnd ℂ) (e u)*(((r^2)⁻¹ :R):ℂ)*e v).im=(u 0*v 1-u 1*v 0)/r^2:=by rw[a7,a8];simp only[zV,map_mul,KB,LL,yD,uZ,B6,wQ,LM,LN,tT,tU,vP,vC,xH];ring
   rw[a9];simp only[t,add_apply,smul_apply,sJ,rH];rw[<-L,<-N];field_simp[F.ne'];ring
  have D:∀ q,q≠0->qD (n q)=qD (bL q)/\qC (n q)=qC (bL q):=fun q E=>by
   have O:0<aY q:=fK E;obtain ⟨qc,qs⟩:=gV q
   by_cases h:0<u 0\/u 1≠0
   · have:n q=bL q:=by simp[n,m,B,h,e,bL]
     rw[this];exact ⟨rfl,rfl⟩
   · simp only[n,m,B,h,↓reduceIte,M8,M9]
     have b0:‖(-1:R)•e q‖=aY q:=by
      rw[N2,qI,B4,abs_one,yM];have:e q=(q 0:ℂ)+(q 1:ℂ)*qW:=by simp[e]
      rw[this,J6];simp[aY]
     have Q:=I7 ((-1:R)•e q);have S:=I8 ((-1:R)•e q);rw[b0] at Q S;have b1:((-1:R)•e q).re= -q 0:=by simp[e]
     have H:((-1:R)•e q).im= -q 1:=by simp[e]
     rw[b1,<-qc] at Q;rw[H,<-qs] at S;exact ⟨uD O.ne' (by linarith),uD O.ne' (by linarith)⟩
  obtain ⟨J,b2⟩:=jZ (D u A).1 (D u A).2;let P:E2->E2:=fun q=>aE (aA (aY q) (aF l (n q)))
  have b3:bB l =ᶠ[nhds u] P:=by
   filter_upwards [isOpen_ne.mem_nhds A] with q E
   obtain ⟨k,hk⟩:=jZ (D q E).1 (D q E).2
   have hw:aF l (n q)=bK k (aF l (bL q)):=by ext i;fin_cases i<;>simp[aF,bK,hk]
   dsimp[P,bB];rw[hw,gR];ext i;fin_cases i<;>rfl
  have b4:qR (fun q:E2=>aF l (n q)) (t.smulRight (aP (aF l (n u)))) u:=eB fun i=>by
    fin_cases i
    · exact (uF _ u).congr_fderiv
       (rA fun v=>by simp[aP])
    · exact (uF _ u).congr_fderiv
       (rA fun v=>by simp[aP])
    · exact a1.congr_fderiv (rA fun v=>by simp[aP])
  set j:R×E3->E3:=fun p=>aA p.1 p.2;set a:R×E3:=(r,aF l (n u))
  have K:qR j (qA R j a) a:=
   (aN.c.differentiable (by simp) a).hasFDerivAt
  have b5:qA R j a (1,0)=aG (j a):=by have b6:qH (fun s:R=>(s,a.2)) ((1:R),(0:E3)) r:=((uP r).prodMk (uF a.2 r)).hasDerivAt;have z:qH (fun s:R=>j (s,a.2)) (qA R j a (1,0)) r:=tV (f:=fun s:R=>(s,a.2)) r K b6;exact z.unique (aN.d r a.2)
  have b7:qA R j a (0,aP a.2)=qA R (aA r) a.2 (aP a.2):=by have z:qR (fun w:E3=>j (r,w)) ((qA R j a).comp (C4 R R E3)) a.2:=K.comp a.2 ((uF r a.2).prodMk (uP a.2));exact rP (sE vE z.fderiv.symm) (aP a.2)
  have b8:qR (fun q=>(aY q,aF l (n q))) (y.prod (t.smulRight (aP a.2))) u:=X.prodMk b4;have b9:qR (fun q=>j (aY q,aF l (n q))) ((qA R j a).comp (y.prod (t.smulRight (aP a.2)))) u:=CC (g:=j) u K b8;have c0:qR P ((bJ (j a)).comp ((qA R j a).comp (y.prod (t.smulRight (aP a.2))))) u:=CC (g:=aE) u (gY (j a)) b9;refine (c0.congr_of_eventuallyEq b3).congr_fderiv (rA fun v=>?_)
  have c1:(y v,t v•aP a.2)=y v•((1:R),(0:E3))+t v•((0:R),aP a.2):=by ext<;>simp
  simp only[sA,J7,sP,c1,zV,vD,b5,b7];change y v•bJ (j a) (aG (j a))+t v•bJ (j a) (qA R (aA r) a.2 (aP a.2))=_;rw[(eZ a.2).2.2.1 r,zV,vD,vD,(eG (j a)).2.2.1,smul_zero,wK]
  have T:a.2=bK J (aF l o):=by ext i;fin_cases i<;>(simp[a,aF,bK,b2];try ring)
  have U:j a=bK J (aA r (aF l o)):=by dsimp[j];rw[T,gR]
  have V:∀ b:Bool,(if b then bJ (j a) (aG (j a)) else bJ (j a) (aQ (j a)))=(if b then bJ (aA r (aF l o)) (aG (aA r (aF l o))) else bJ (aA r (aF l o)) (aQ (aA r (aF l o)))):=fun b=>by
   have c2:aE (j a)=aE (aA r (aF l o)):=by rw[U];ext i;fin_cases i<;>rfl
   have h2:(j a) 2=(aA r (aF l o)) 2+(J:R)*(2*qZ):=by rw[U];rfl
   cases b<;>simp[(eG _).1,(eG _).2.1,c2,h2,xW,xX]
  rw[show bJ (j a) (aG (j a))=_ from V true,show bJ (j a) (aQ (j a))=_ from V false,
   show aR a.2 r=aR (aF l o) r by rw[T,oW]]
  simp only[cB,A,↓reduceIte,add_apply,sP,smul_apply,sJ,X4,t,y,rH];congr 2;ring
lemma oZ (l:H2):qJ (cB l):=by
 refine C_ fun t=>?_
 by_cases U:t=0
 · subst U;set S:=aB l;set w:=pX (-aK S);set B:R:=|rG l.1.im|+3;obtain ⟨C,a4,hC⟩:=kX B (by positivity)
   have b5:∀(e r:R),0<=r->r<=1->
    let n:=aA r (aF l e)
    ‖n-aF l e‖<=C*r:=fun e r Y G=>by
    have d1:∀ s∈Icc (0:R) r,|(aA s (aF l e)) 1|<=B:=fun s J=>by
     have d2:∀ q,qH (fun τ=>(aA τ (aF l e)) 1) (aG (aA q (aF l e)) 1) q:=fun q=>(P3 1).hasFDerivAt.comp_hasDerivAt q (aN.d q (aF l e));have d3:=qM (a:=0) (b:=s) (fun q _=>d2 q) ((((qY 1).comp eM.continuous).comp (C_ fun q=>(aN.d q _).continuousAt)).intervalIntegrable _ _)
     have b6:=qT (a:=0) (b:=s) (C:=2) (f:=fun q=>aG (aA q (aF l e)) 1) fun q _=>by
       rw[qI];dsimp[aG];rw[rF];rw[qU (qF _)]
       exact qE (rO (gQ _) (uA _)
        (qO _) (by norm_num)) (by norm_num)
     rw[d3,aN.z,qI,tZ,tL J.1] at b6;have N:(aF l e) 1=rG l.1.im:=rfl;rw[N] at b6;dsimp[B];linarith[uS ((aA s (aF l e)) 1) (rG l.1.im),J.2,G]
    have d4:aA r (aF l e)-aF l e=∫ s in (0:R)..r,aG (aA s (aF l e)):=by have:=qM (a:=0) (b:=r) (f:=fun s=>aA s (aF l e)) (fun s _=>aN.d s (aF l e)) ((eM.continuous.comp (C_ fun s=>(aN.d s (aF l e)).continuousAt)).intervalIntegrable _ _);simpa[aN.z] using this.symm
    change ‖aA r (aF l e)-aF l e‖<=C*r;rw[d4]
    have:=qT (C:=C) fun s J=>
     (hC _ (d1 s (by rw[DC Y] at J;exact ⟨J.1.le,J.2⟩))).1.1
    simpa[tL Y] using this
   have d5:L8 (fun p=>pX (-aK p)) S:=sC.continuousAt.comp (fG l.2).neg.continuousAt;have f8:L8 aE (aF l 0):=fI.continuous.continuousAt;rw[vB];intro D d6;have f9:0<D/4:=by positivity
   obtain ⟨V,g0,d7⟩:=vB.mp d5 (min (D/8) 1) (by positivity);set A:=l.1.im
   have d8:∀(e r:R),0<=r->r<=1->C*r<=1->‖aE (aA r (aF l e))-S‖<=(pX 1*A+1)*(C*r):=fun e r Y G d9=>by
     set n:=aA r (aF l e);have hn:=b5 e r Y G;have b7:0<A:=l.2;have W:|n 0-S 0|<=C*r:=qE (show |n 0-aF l e 0|<=‖n-aF l e‖ from vZ (n-aF l e) 0) hn;have O:|n 1-rG A|<=C*r:=qE (show |n 1-aF l e 1|<=‖n-aF l e‖ from vZ (n-aF l e) 1) hn;have e0:|n 1-rG A|<=1:=qE O d9;refine (vR (by positivity)).mpr fun i=>?_;fin_cases i
     · change ‖n 0-S 0‖<=_;rw[qI];have:0<=pX 1*A*(C*r):=by positivity
       linarith
     · change ‖pX (n 1)-A‖<=_;have hy:pX (rG A)=A:=vJ b7;rw[qI]
       have a5:=vG (f:=pX) (s:=Icc (rG A-1) (rG A+1)) (fun _ _=>BE) (fun s J=>by
         rw[Real.deriv_exp,qI,qU (qF s)]
         exact sI.mpr J.2)
        (yI _ _) (x:=n 1) (y:=rG A)
        (by have T:=uG.mp e0;exact ⟨by linarith[T.1],by linarith[T.2]⟩)
        (⟨by linarith,by linarith⟩)
       simp only[qI] at a5;rw[rC,hy,tO A (pX 1),I3,I3 (rG A)] at a5
       calc
        |pX (n 1)-A|
        <= pX 1*A* |n 1-rG A|:=a5
        _<=pX 1*A*(C*r):=qG O (by positivity)
        _<=(pX 1*A+1)*(C*r):=by nlinarith[show 0<=C*r by positivity]
   have b7:0<A:=l.2;have b8:0<w:=qF _;set K:R:=(pX 1*A+1)*C+2*(w+1)*(C+2)+1;have b9:0<K:=by positivity
   set F:R:=min (1/2) (min (1/(2*C)) (min (V/(2*K)) (D/(8*K))));have e1:0<F:=by positivity
   refine ⟨F,e1,fun u hu=>?_⟩
   by_cases a6:u=0
   · subst a6;simpa using d6
   set r:=aY u;set e:=bL u;set n:=aA r (aF l e);have L:0<r:=fK a6
   have e2:r<=2*‖u‖:=by
    have W:|u 0|<=‖u‖:=by simpa using vZ u 0
    have O:|u 1|<=‖u‖:=by simpa using vZ u 1
    dsimp[r,aY];refine GR.mpr ⟨by positivity,?_⟩;nlinarith[U5 (u 0),U5 (u 1),qO (u 0),qO (u 1),tD u]
   have c0:r<2*F:=qV e2 (by rw[wG] at hu;linarith);have G:r<=1:=by linarith[show F<=1/2 from sD _ _]
   have e3:C*r<=1:=by have:F<=1/(2*C):=qE (sB _ _) (sD _ _);have:=qG this a4.le;field_simp[a4.ne'] at this;nlinarith
   have e4:‖aE n-S‖<V:=by
    have O:=d8 e r L.le G e3;have N:F<=V/(2*K):=qE (sB _ _) (qE (sB _ _) (sD _ _));have h3:K*r<V:=by have a7:r<V/K:=qL c0 (by simpa[mul_div_cancel₀,two_ne_zero] using qG N zero_le_two|>fun h=>qE h (by ring_nf;exact tE));rwa[BW b9,tO] at a7
    have h4:(pX 1*A+1)*(C*r)<=K*r:=by
     have:(pX 1*A+1)*C<=K:=by dsimp[K];nlinarith[b8,a4]
     nlinarith[L]
    linarith
   set j:=pX (-aK (aE n));have a8:|j-w|<min (D/8) 1:=by simpa[sK,j,w] using d7 e4
   have g1:j<=w+1:=by linarith[(I9.mp (qL a8 (sB _ _))).2]
   have g2:|n 2-e|<=C*r:=qE (show |n 2-aF l e 2|<=‖n-aF l e‖ from vZ (n-aF l e) 2) (b5 e r L.le G);set o:=aR (aF l e) r/r;have g3:|o-1|<=2*r:=by have O:=(dZ (aF l e)).2.1 L.le G;dsimp[o];rw[show aR (aF l e) r/r-1=(aR (aF l e) r-r)/r by field_simp[L.ne'],JI,qU L,wN L];nlinarith
   rw[tA]
   refine qV (wE _ (K0 (by linarith:0<D/2))
    fun v=>?_) (by linarith)
   have c1:=(eG n).1;have c2:=(eG n).2.1;simp only[cB,a6,↓reduceIte,sub_apply,add_apply,sP,smul_apply,xP,sJ];refine (vR (by positivity)).mpr fun i=>?_;set g:=n 2-e;have c3:n 2=e+g:=by dsimp[g];ring
   have c4:∀ x:R,|qC x|<=|x|:=fun x=>by
    have:=vG (f:=qC) (s:=univ) (fun _ _=>Real.differentiableAt_sin)
     (fun y _=>by rw[Real.deriv_sin,qI];exact uV y)
     convex_univ (U6 0) (U6 x)
    simpa[qI] using this
   have g4:|qD g-1|<=|g|:=by
    have:=c4 (g/2);have N:qD g-1= -2*qC (g/2)^2:=by have:=Real.cos_two_mul (g/2);have a9:=sG (g/2);rw[show 2*(g/2)=g by ring] at this;linarith
    have b0:|qC (g/2)|<=1:=uA _;rw[N,rF,show |(-2:R)|=2 by norm_num,abs_pow];have:=qG this (qO (qC (g/2)));have:=qN b0 (qO (g/2));rw[JI,show |(2:R)|=2 by norm_num] at*;nlinarith
   have g5:|qC g|<=|g|:=c4 g;have Z:|v 0|<=‖v‖:=by simpa using vZ v 0
   have a0:|v 1|<=‖v‖:=by simpa using vZ v 1
   have a3:|qD e|<=1:=uV e;have c5:|qC e|<=1:=uA e;have e5:|qD (e+g)|<=1:=uV _;have e6:|qC (e+g)|<=1:=uA _
   have c6:2*(w+1)*(C+2)*r<D/4:=by
    have N:F<=D/(8*K):=qE (sB _ _) (qE (sB _ _) (sB _ _));have h3:K*r<D/4:=by have a7:r<(D/4)/K:=qL c0 (qE (qG N zero_le_two) (by ring_nf;exact tE));rwa[BW b9,tO] at a7
    have h4:2*(w+1)*(C+2)*r<=K*r:=qN (by
       dsimp[K];have:0<=(pX 1*A+1)*C:=by positivity
       linarith) L.le
    linarith
   have c7:|j-w|<=D/8:=(qL a8 (sD _ _)).le
   have c8:j* |g|+j* |o-1|<=(w+1)*(C+2)*r:=by
    have e7:j<=w+1:=by linarith[(uG.mp (qL a8 (sB _ _)).le).2]
    have e8:|g|+|o-1|<=(C+2)*r:=by linarith
    rw[<-EA];have e9:0<=w+1:=by linarith[b8]
    exact qE (qN e7 (by positivity))
     (by simpa only[uL] using qG e8 e9)
   fin_cases i
   · change ‖((qD e*v 0+qC e*v 1)•bJ n (aG n)+(-qC e*v 0+qD e*v 1)•(o•bJ n (aQ n))-w•v) 0‖<=_;rw[c1,c2];simp only[zR,B2,uX,rH,rM,qI,c3]
     have b1:(qD e*v 0+qC e*v 1)*(j*qD (e+g))+(-qC e*v 0+qD e*v 1)*(o*(j* -qC (e+g)))-w*v 0=(j*(qD g-1)+(j-w))*v 0-(j*qC g)*v 1+(-qC e*v 0+qD e*v 1)*(-(o-1)*j*qC (e+g)):=by
      have b2:=sG e
      rw[show o*(j* -qC (e+g))=j* -qC (e+g)+
       (-(o-1)*j*qC (e+g)) by ring]
      have:(qD e*v 0+qC e*v 1)*(j*qD (e+g))+(-qC e*v 0+qD e*v 1)*(j* -qC (e+g))=j*qD g*v 0-j*qC g*v 1:=by rw[T9,AB];linear_combination (j*v 0*qD g-j*v 1*qC g)*b2
      linarith
     rw[b1]
     have t1:|(j*(qD g-1)+(j-w))*v 0|<=(j* |g|+D/8)*‖v‖:=by
      rw[rF];refine rO ?_ Z (qO _) (by positivity);refine qE (tN _ _) ?_;rw[rF,qU (qF _)];have b3:|qD g-1|<=|g|:=by linarith
      linarith[qG b3 (qF (-aK (aE n))).le]
     have t2:|(j*qC g)*v 1|<=(j* |g|)*‖v‖:=by
      rw[rF,rF,qU (qF _)]
      exact rO (qG (show |qC g|<=|g| by linarith) (qF (-aK (aE n))).le) a0
       (qO _) (by positivity)
     have t3:|(-qC e*v 0+qD e*v 1)*(-(o-1)*j*qC (e+g))|<=(2*(j* |o-1|))*‖v‖:=by
      have ha:|-qC e*v 0+qD e*v 1|<=2*‖v‖:=by
       have a1:|-qC e*v 0|<=‖v‖:=by rw[rF,B4];exact qE (rO c5 Z (qO _) tI) (by linarith)
       have a2:|qD e*v 1|<=‖v‖:=by rw[rF];exact qE (rO a3 a0 (qO _) tI) (by linarith)
       linarith[tN (-qC e*v 0) (qD e*v 1)]
      have T:|-(o-1)*j*qC (e+g)|<=j* |o-1|:=by rw[rF,rF,B4,qU (qF _)];exact qE (qG e6 (by positivity)) (by linarith)
      rw[rF]
      calc
       _<=(2*‖v‖)*(j* |o-1|):=rO ha T (qO _) (by positivity)
       _=_:=by ring
     have b4:j* |g|+D/8+j* |g|+2*(j* |o-1|)<=D/2:=by linarith[c8,c7,c6,uN (qF (-aK (aE n))).le (qO g),uN (qF (-aK (aE n))).le (qO (o-1))]
     calc
      _<=(j* |g|+D/8+j* |g|+2*(j* |o-1|))*‖v‖:=by
       linarith[S3 ((j*(qD g-1)+(j-w))*v 0) ((j*qC g)*v 1),
        tN ((j*(qD g-1)+(j-w))*v 0-(j*qC g)*v 1)
         ((-qC e*v 0+qD e*v 1)*(-(o-1)*j*qC (e+g)))]
      _<=D/2*‖v‖:=qN b4 (tD v)
   · change ‖((qD e*v 0+qC e*v 1)•bJ n (aG n)+(-qC e*v 0+qD e*v 1)•(o•bJ n (aQ n))-w•v) 1‖<=_;rw[c1,c2];simp only[zR,B2,uX,rH,rW,rM,qI,c3]
     have b1:(qD e*v 0+qC e*v 1)*(j*qC (e+g))+(-qC e*v 0+qD e*v 1)*(o*(j*qD (e+g)))-w*v 1=(j*qC g)*v 0+(j*(qD g-1)+(j-w))*v 1+(-qC e*v 0+qD e*v 1)*((o-1)*j*qD (e+g)):=by
      have b2:=sG e
      rw[show o*(j*qD (e+g))=j*qD (e+g)+
       ((o-1)*j*qD (e+g)) by ring]
      have:(qD e*v 0+qC e*v 1)*(j*qC (e+g))+(-qC e*v 0+qD e*v 1)*(j*qD (e+g))=j*qC g*v 0+j*qD g*v 1:=by rw[T9,AB];linear_combination (j*v 0*qC g+j*v 1*qD g)*b2
      linarith
     rw[b1]
     have t1:|(j*(qD g-1)+(j-w))*v 1|<=(j* |g|+D/8)*‖v‖:=by
      rw[rF];refine rO ?_ a0 (qO _) (by positivity);refine qE (tN _ _) ?_;rw[rF,qU (qF _)];have b3:|qD g-1|<=|g|:=by linarith
      linarith[qG b3 (qF (-aK (aE n))).le]
     have t2:|(j*qC g)*v 0|<=(j* |g|)*‖v‖:=by
      rw[rF,rF,qU (qF _)]
      exact rO (qG (show |qC g|<=|g| by linarith) (qF (-aK (aE n))).le) Z
       (qO _) (by positivity)
     have t3:|(-qC e*v 0+qD e*v 1)*((o-1)*j*qD (e+g))|<=(2*(j* |o-1|))*‖v‖:=by
      have ha:|-qC e*v 0+qD e*v 1|<=2*‖v‖:=by
       have a1:|-qC e*v 0|<=‖v‖:=by rw[rF,B4];exact qE (rO c5 Z (qO _) tI) (by linarith)
       have a2:|qD e*v 1|<=‖v‖:=by rw[rF];exact qE (rO a3 a0 (qO _) tI) (by linarith)
       linarith[tN (-qC e*v 0) (qD e*v 1)]
      have T:|(o-1)*j*qD (e+g)|<=j* |o-1|:=by rw[rF,rF,qU (qF _)];exact qE (qG e5 (by positivity)) (by linarith)
      rw[rF]
      calc
       _<=(2*‖v‖)*(j* |o-1|):=rO ha T (qO _) (by positivity)
       _=_:=by ring
     have b4:j* |g|+(j* |g|+D/8)+2*(j* |o-1|)<=D/2:=by linarith[c8,c7,c6,uN (qF (-aK (aE n))).le (qO g),uN (qF (-aK (aE n))).le (qO (o-1))]
     calc
      _<=(j* |g|+(j* |g|+D/8)+2*(j* |o-1|))*‖v‖:=by
       linarith[tN ((j*qC g)*v 0)
        ((j*(qD g-1)+(j-w))*v 1),
        tN ((j*qC g)*v 0+(j*(qD g-1)+(j-w))*v 1)
         ((-qC e*v 0+qD e*v 1)*((o-1)*j*qD (e+g)))]
      _<=D/2*‖v‖:=qN b4 (tD v)
 ·
   have f0:L8 (qA R (bB l)) t:=by
    let H:R:=if 0<t 0\/t 1≠0 then 1 else -1;let F:R:=if 0<t 0\/t 1≠0 then 0 else qZ;let E:E2 →L[R] ℂ:=(P2 0).smulRight (1:ℂ)+(pZ 1).smulRight qW
    have f1:H•E t∈BJ:=by
     rw[F6]
     by_cases h:0<t 0\/t 1≠0
     · simp only[H,h,↓reduceIte,Y1];rcases h with W | O
       · exact A8 (by simp[E,W])
       · exact D1 (by simp[E,O])
     · simp only[H,h,↓reduceIte,neg_one_smul];push Not at h
       have:t 0<0:=wR h.1 fun W=>
        U (by ext i;fin_cases i<;> [exact W;exact h.2])
       exact A8 (by simp[E];linarith)
    let Q:E2->R:=fun q=>(HD (H•E q)).im+F;let P:E2->E2:=fun q=>aE (aA (aY q) (aF l (Q q)))
    have f2:yS R 1 P t:=by
     have G:yS R 1 aY t:=(Real.contDiffAt_sqrt (by
        intro h;exact U (kZ.mp (by simp[aY,h])))).comp t
        ((((P2 0).contDiff.pow 2).add ((pZ 1).contDiff.pow 2)).contDiffAt)
     have f3:yS R 1 HD (H•E t):=(JB f1).restrict_scalars R;have a3:yS R 1 (fun q:E2=>H•E q) t:=by change yS R 1 (fun q:E2=>H*E q) t;exact sU.mul E.contDiff.contDiffAt
     have f4:yS R 1 Q t:=((I6.contDiff.contDiffAt.comp t (f3.comp t a3)).add sU)
     have f5:yS R 1 (fun q=>aF l (Q q)) t:=EL.mpr fun i=>by fin_cases i<;> [exact sU;exact sU;exact f4]
     exact (fI.contDiffAt.of_le (by simp)).comp t
      (aN.c.contDiffAt.comp t (G.prodMk f5))
    have f6:∀ q:E2,q≠0->bB l q=P q:=fun q X=>by
     have c9:0<aY q:=fK X;obtain ⟨qc,qs⟩:=gV q
     have a9:qD (Q q)=qD (bL q)/\qC (Q q)=qC (bL q):=by
      simp only[Q,DR]
      by_cases h:0<t 0\/t 1≠0
      · simp[H,F,h,E,bL]
      · simp only[H,F,h,↓reduceIte,M8,M9]
        have d0:‖(-1:R)•E q‖=aY q:=by
         rw[N2,qI,B4,abs_one,yM];have:E q=(q 0:ℂ)+(q 1:ℂ)*qW:=by simp[E]
         rw[this,J6];simp[aY]
        have f7:=I7 ((-1:R)•E q);have b0:=I8 ((-1:R)•E q);rw[d0,show ((-1:R)•E q).re= -q 0 by simp[E],<-qc] at f7;rw[d0,show ((-1:R)•E q).im= -q 1 by simp[E],<-qs] at b0;exact ⟨uD c9.ne' (by linarith),uD c9.ne' (by linarith)⟩
     obtain ⟨k,hk⟩:=jZ a9.1 a9.2
     have hw:aF l (Q q)=bK k (aF l (bL q)):=by ext i;fin_cases i<;>simp[aF,bK,hk]
     dsimp[P,bB];rw[hw,gR];ext i;fin_cases i<;>rfl
    exact ((f2.fderiv_right (m:=0) tE).continuousAt).congr (by
      filter_upwards [isOpen_ne.mem_nhds U] with q X
      exact (ED.fderiv_eq (wC (isOpen_ne.mem_nhds X) f6)).symm)
   exact f0.congr (by filter_upwards [isOpen_ne.mem_nhds U] with q X;exact (mE l X).fderiv)
lemma fL (d:H2):(∀ u,I4 (bB d) (cB d u) u)/\qJ (cB d)/\(∀ u,0<(cB d u).toLinearMap.det)/\(∀ u v,v 0^2+v 1^2<=bE (bB d u) (cB d u v) (cB d u v)):=by
 have A:∀ u:E2,u≠0->qR (bB d) (cB d u) u:=fun u k=>mE d k;have B:qJ (cB d):=oZ d
 have G:qR (bB d) (cB d 0) 0:=by
  rw[R2,yQ];intro c H;obtain ⟨J,K,L⟩:=vB.mp B.continuousAt c H
  filter_upwards [vA (0:E2) K] with u k
  by_cases D:u=0
  · subst D;simp[bB,aY,aN.z,fQ]
  have N:∀ t∈Ioo (0:R) 1,qH (fun s:R=>bB d (s•u)-cB d 0 (s•u)) ((cB d (t•u)-cB d 0) u) t:=fun t o=>by
   have O:=smul_ne_zero o.1.ne' D;have x:qH (fun s:R=>s•u) u t:=by simpa using (rZ t).smul_const u
   exact ((A (t•u) O).comp_hasDerivAt t x).sub ((cB d 0).hasFDerivAt.comp_hasDerivAt t x)
  have P:tG (fun s:R=>bB d (s•u)-cB d 0 (s•u)) (Icc 0 1):=by
   refine ContinuousOn.sub ?_ ((cB d 0).continuous.comp (qS.smul qB)).continuousOn
   have y:∀ s∈Icc (0:R) 1,bB d (s•u)=aE (aA (s*aY u) (aF d (bL u))):=fun s Q=>by
     obtain ⟨S,T⟩:=gV u
     have U:s•u=(s*aY u)• ![qD (bL u),qC (bL u)]:=by ext i;fin_cases i<;>simp[<-S,<-T,uL]
     rw[U,gW d (uN Q.1 (fJ u))]
   exact (fI.continuous.comp (aN.c.continuous.comp ((qS.mul qB).prodMk qB))).continuousOn.congr y
  have V:∀ l:R,0<l->l<1->‖(bB d u-cB d 0 u)-(bB d (l•u)-cB d 0 (l•u))‖<=c*‖u‖:=fun l F E=>by
   have h:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=Icc l 1) (f:=fun s:R=>bB d (s•u)-cB d 0 (s•u)) (f':=fun s:R=>(cB d (s•u)-cB d 0) u) (C:=c*‖u‖) (fun t o=>by
     by_cases p:t=1
     · subst p;have x:qH (fun s:R=>s•u) u 1:=by simpa using (rZ (1:R)).smul_const u
       have W:qR (bB d) (cB d ((1:R)•u)) ((1:R)•u):=
        A ((1:R)•u) (by simpa using D)
       have p:=tV (f:=fun s:R=>s•u) (1:R) W x;have X:=tV (f:=fun s:R=>s•u) (1:R) (cB d 0).hasFDerivAt x;have Y:=p.sub X;exact Y.hasDerivWithinAt
     · exact (N t ⟨qL F o.1,wR o.2 p⟩).hasDerivWithinAt)
    (fun t o=>by
     have Z:dist (t•u) 0<J:=by rw[wG,N2,qI,qU (qL F o.1)];rw[A3,wG] at k;exact qV (A5 (tD u) o.2) k
     exact qE (B9 _ u)
      (qN (by simpa[tA] using (L Z).le) (tD u)))
    (yI l 1) (wD.mpr E.le) (wO.mpr E.le)
   simp only[Y1,qI,tL (X5.mpr E.le)] at h;exact qE h (D2 (by positivity) (by linarith))
  have a0:rB (fun l:R=>‖(bB d u-cB d 0 u)-(bB d (l•u)-cB d 0 (l•u))‖) (T1 0 (Ioo 0 1)) (nhds ‖(bB d u-cB d 0 u)-(bB d 0-0)‖):=by have a1:=(P 0 (wD.mpr tI)).mono Ioo_subset_Icc_self;simpa using (rU.sub a1).norm
  have a2:rB (fun n:ℕ=>1/((n:R)+2)) rN (T1 0 (Ioo 0 1)):=uO _ (by
      have o:=(tF (𝕜:=R)).comp (Filter.tendsto_add_atTop_nat 1)
      exact o.congr fun n=>by dsimp only[wX];push_cast;ring)
    (qQ fun n=>⟨by positivity,(IE (by positivity)).mpr (by linarith)⟩)
  have a3:=le_of_tendsto' (a0.comp a2) fun n=>
   V _ (by positivity) ((IE (by positivity)).mpr (by linarith))
  simpa[tZ,sub_right_comm] using a3
 have a4:∀ u,qR (bB d) (cB d u) u:=fun u=>if h:u=0 then h▸G else A u h;have a5:∀ u,I4 (bB d) (cB d u) u:=fun u=>hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (qQ a4) B.continuousAt;refine ⟨a5,B,fun u=>?_,fun u v=>?_⟩
 · by_cases k:u=0
   · subst k;rw[<-tY,uB];simp only[cB,↓reduceIte,uI,wW,smul_apply,xP,uX,rH,A2,tX,L0,tM,uW,vS,tZ];positivity
   · set r:=aY u;set e:=bL u;set g:=aA r (aF d e);have q:0<r:=fK k;have b0:0<aR (aF d e) r/r:=E7 (qL q ((dZ (aF d e)).1 q.le).1) q;rw[<-tY,uB];set m:=pX (-aK (aE g));set j:=aR (aF d e) r/r;have a6:=(eG g).1;have a7:=(eG g).2.1;simp only[cB,k,↓reduceIte,uI,wW,add_apply,sP,smul_apply,sJ,zR,uX,rH,A2,tX,L0,tM];change ((qD e*1+qC e*0)*(bJ g (aG g) 0)+(-qC e*1+qD e*0)*(j*(bJ g (aQ g) 0)))*((qD e*0+qC e*1)*(bJ g (aG g) 1)+(-qC e*0+qD e*1)*(j*(bJ g (aQ g) 1)))-((qD e*0+qC e*1)*(bJ g (aG g) 0)+(-qC e*0+qD e*1)*(j*(bJ g (aQ g) 0)))*((qD e*1+qC e*0)*(bJ g (aG g) 1)+(-qC e*1+qD e*0)*(j*(bJ g (aQ g) 1)))>0;rw[a6,a7];dsimp only[uX,rH,rM,rW]
     have y:((qD e*1+qC e*0)*(m*qD (g 2))+(-qC e*1+qD e*0)*(j*(m* -qC (g 2))))*((qD e*0+qC e*1)*(m*qC (g 2))+(-qC e*0+qD e*1)*(j*(m*qD (g 2))))-((qD e*0+qC e*1)*(m*qD (g 2))+(-qC e*0+qD e*1)*(j*(m* -qC (g 2))))*((qD e*1+qC e*0)*(m*qC (g 2))+(-qC e*1+qD e*0)*(j*(m*qD (g 2))))=m^2*j*(qD e^2+qC e^2)*
       (qD (g 2)^2+qC (g 2)^2):=by ring
     rw[y,sG,sG];simp only[uW];have:0<m:=qF _;positivity
 · by_cases k:u=0
   · subst k;have a8:bB d 0=aB d:=by simp[bB,aY,aN.z,fQ]
     simp only[cB,↓reduceIte,a8,bE,smul_apply,xP,uX,rH];have p:pX (2*aK (aB d))*pX (-aK (aB d))^2=1:=by rw[sq,<-uL,<-rC,<-rC];ring_nf;exact sM
     exact BB (by linear_combination -(v 0^2+v 1^2)*p)
   · set r:=aY u;set e:=bL u;set g:=aA r (aF d e);have q:0<r:=fK k;have b1:1<=aR (aF d e) r/r:=(DA q).mpr ((dZ (aF d e)).1 q.le).1;set a:=qD e*v 0+qC e*v 1;set b:= -qC e*v 0+qD e*v 1;set j:=aR (aF d e) r/r;have y:cB d u v=bJ g (a•aG g+(b*j)•aQ g+(0:R)•aP g):=by simp[cB,k,a,b,j,r,e,g,X4]
     have a9:=eV (w:=g) (u:=a•aG g+(b*j)•aQ g+(0:R)•aP g) rfl;change v 0^2+v 1^2<=bE (aE g) (cB d u v) (cB d u v);rw[y,(eG g).2.2.2,a9];simp only[rM,rW];have b2:a^2+b^2=v 0^2+v 1^2:=by dsimp[a,b];linear_combination (v 0^2+v 1^2)*sG e
     have b3:b^2<=(b*j)^2:=by rw[mul_pow];exact le_mul_of_one_le_right (rD b) (by nlinarith)
     linarith
lemma kA (b:H2):IsExpMap gX b () (cV b):=by
 have o:qJ (cV b):=dY.continuous_iff.mpr (by
    have p:qJ fun u:E2=>bB b (pX (aK (aB b))•u):=(C_ fun u=>((fL b).1 u).continuousAt).comp ((qB:qJ fun _:E2=>pX (aK (aB b))).smul qS)
    exact p.congr fun u=>(iL b u).symm)
 refine ⟨o,by simp[cV,aY,aN.z,gU],fun v=>⟨?_,?_⟩⟩
 · simpa only[oX] using
    let s:=pX (aK (aB b))*aY v
    show KO gX (fun t=>aS (aA (t*s) (aF b (bL v)))) from by
     have e:=oY (aF b (bL v));refine ⟨e.1.comp (qS.mul qB),fun t i _=>?_⟩
     cases i
     obtain ⟨j,w⟩:=e.2 (t*s) () trivial;refine ⟨show yS R (2:ℕ∞) ((fA.chart ()∘fun r=>aS (aA r (aF b (bL v))))∘fun r=>r*s) t from j.comp t ((D3.mul sF).contDiffAt),fun k=>?_⟩
     let f:F2->R->R:=fun a r=>fA.chart ()
      (aS (aA r (aF b (bL v)))) a
     have x:∀ a r,rI R (f a) r:=fun a r=>(((P2 a).contDiff.contDiffAt.comp
       r (e.2 r () trivial).1).differentiableAt (by norm_num))
     have g:∀ a r,yC (fun q=>f a (q*s)) r=s*yC (f a) (r*s):=fun a r=>by have h:=(x a (r*s)).hasDerivAt.comp r ((rZ r).mul_const s);have d:=(show qH (fun q=>f a (q*s)) _ r from h).deriv;rw[d];ring
     have y:rI R (yC (f k)) (t*s):=by
      have l:yS R ((1:ℕ)+1) (f k) (t*s):=((P2 k).contDiff.contDiffAt.comp
        (t*s) j).of_le (by norm_cast)
      rw[contDiffAt_succ_iff_hasFDerivAt] at l;obtain ⟨m,⟨U,A,B⟩,D⟩:=l
      have E:yC (f k) =ᶠ[nhds (t*s)] fun r=>m r 1:=by filter_upwards [A] with r F;exact (B r F).hasDerivAt.deriv
      have d:rI R (fun r=>m r 1) (t*s):=((vK R R (1:R)).contDiff.contDiffAt.comp (t*s) D).differentiableAt tM;exact (d.hasDerivAt.congr_of_eventuallyEq E).differentiableAt
     have G:yC (yC (fun q=>f k (q*s))) t=s^2*yC (yC (f k)) (t*s):=by rw[xT (g k)];have h:=(y.hasDerivAt.comp t ((rZ t).mul_const s)).const_mul s;have d:=(show qH (fun q=>s*yC (f k) (q*s)) _ t from h).deriv;rw[d];ring
     have n:=w k;simp only[sT] at n⊢;change yC (yC (fun q=>f k (q*s))) t+((L1 gX () k 0 0 (fA.chart () (aS (aA (t*s) (aF b (bL v)))))*yC (fun q=>f 0 (q*s)) t*yC (fun q=>f 0 (q*s)) t+L1 gX () k 0 1 (fA.chart () (aS (aA (t*s) (aF b (bL v)))))*yC (fun q=>f 0 (q*s)) t*yC (fun q=>f 1 (q*s)) t)+(L1 gX () k 1 0 (fA.chart () (aS (aA (t*s) (aF b (bL v)))))*yC (fun q=>f 1 (q*s)) t*yC (fun q=>f 0 (q*s)) t+L1 gX () k 1 1 (fA.chart () (aS (aA (t*s) (aF b (bL v)))))*yC (fun q=>f 1 (q*s)) t*yC (fun q=>f 1 (q*s)) t))=0;rw[G,g 0 t,g 1 t];dsimp[f];linear_combination s^2*n
 · set c:=pX (aK (aB b))
   have H:(fun t:R=>fA.chart () (cV b (t•v)))=fun t:R=>bB b ((t*c)•v):=
    xT fun t=>by change aB (cV b (t•v))=_;rw[iL,X4,tO]
   rw[H];have J:qH (fun t:R=>(t*c)•v) (c•v) 0:=by simpa using ((rZ (0:R)).mul_const c).smul_const v
   have K:qR (bB b) (cB b 0) (((0:R)*c)•v):=by simpa using ((fL b).1 (0:E2)).hasFDerivAt
   have L:=K.comp_hasDerivAt (0:R) J;refine L.congr_deriv ?_;simp only[cB,↓reduceIte,smul_apply,xP,X4];have:pX (-aK (aB b))*c=1:=by dsimp[c];rw[<-rC,E0,sM]
   rw[this,Y1]
def fD (j:H2) (u:E2):E2 ≃L[R] E2:=by
 let L:=cB j u;let d:=L.toLinearMap.det;let a:=L (S_ 0) 0;let b:=L (S_ 1) 0;let c:=L (S_ 0) 1;let e:=L (S_ 1) 1;let g:=P2 0;let h:=P2 1;let M:E2 →L[R] E2:=d⁻¹ •((e•g-b•h).smulRight (S_ 0)+((-c)•g+a•h).smulRight (S_ 1));have f:a*e-b*c=d:=by dsimp[d];rw[<-tY,uB];simp[uI,a,b,c,e]
 have k:d≠0:=((fL j).2.2.1 u).ne'
 have l:∀ v:E2,L v=![a*v 0+b*v 1,c*v 0+e*v 1]:=fun v=>by
  have n:v=v 0•S_ 0+v 1•S_ 1:=by ext i;fin_cases i<;>simp
  conv_lhs=>rw[n]
  rw[zV,vD,vD];ext i;fin_cases i<;>simp[a,b,c,e,tO]
 have m:∀ v:E2,M v=![d⁻¹*(e*v 0-b*v 1),d⁻¹*(-c*v 0+a*v 1)]:=fun v=>by ext i;fin_cases i<;>simp[M,g,h,zW]
 exact C7 L M (fun v=>by
   rw[m (L v),l v];ext i;fin_cases i<;>(simp only[wM,yR,tX,rM,rW];field_simp[k])
   · linear_combination v 0*f
   · linear_combination v 1*f)
  (fun v=>by
   rw[l (M v),m v];ext i;fin_cases i<;>(simp only[wM,yR,tX,rM,rW];field_simp[k])
   · linear_combination v 0*f
   · linear_combination v 1*f)
lemma jA (a:H2) (u:E2):∃ e:W1 E2 E2,u∈e.source/\bB a u∈e.target/\(∀ q∈e.source,e q=bB a q)/\(∀ q∈e.source,qR e.symm (fD a q).symm.toContinuousLinearMap (bB a q)):=by
 have c:I4 (bB a) (fD a u:E2 →L[R] E2) u:=(fL a).1 u;let e:=c.toOpenPartialHomeomorph (bB a);have b:∀ q:E2,e q=bB a q:=rP c.toOpenPartialHomeomorph_coe;have f:u∈e.source:=c.mem_toOpenPartialHomeomorph_source;refine ⟨e,f,by rw[<-b u];exact e.map_source f,fun q _=>b q,fun q g=>?_⟩;have d:I4 (bB a) (fD a q:E2 →L[R] E2) q:=(fL a).1 q;have h:bB a q∈e.target:=by rw[<-b q];exact e.map_source g
 have i:=e.open_target.mem_nhds h;have j:rB e.symm (nhds (bB a q)) (nhds q):=by have k:rB e.symm (nhds (bB a q)) (nhds (e.symm (bB a q))):=e.continuousAt_symm h;rwa[show e.symm (bB a q)=q by rw[<-b q,e.left_inv g]] at k
 have l:e.symm =ᶠ[nhds (bB a q)] d.localInverse _ _ q:=by
  filter_upwards [i,j.eventually d.eventually_left_inverse] with y m n
  have o:bB a (e.symm y)=y:=by rw[<-b,e.right_inv m]
  simpa[o] using n.symm
 exact d.to_localInverse.hasFDerivAt.congr_of_eventuallyEq l
lemma iN (j:H2) {a b:R} (_:a<=b) {γ₁ γ₂:R->E2} (h1:tG γ₁ (Icc a b)) (p:tG γ₂ (Icc a b)) (E:γ₁ a=γ₂ a) (k:∀ s∈Icc a b,bB j (γ₁ s)=bB j (γ₂ s)):∀ s∈Icc a b,γ₁ s=γ₂ s:=by
 let S:Set R:={s∈Icc a b | γ₁ s=γ₂ s};have F:CO S:=by refine isSeqClosed_iff_isClosed.mp fun Y x i l=>?_;have m:x∈Icc a b:=isClosed_Icc.mem_of_tendsto l (qQ fun n=>(i n).1);have G:=(h1 x m).tendsto.comp (uO _ l (qQ fun n=>(i n).1));have H:=(p x m).tendsto.comp (uO _ l (qQ fun n=>(i n).1));exact ⟨m,C9 G (H.congr fun n=>((i n).2).symm)⟩
 have Z:IsPreconnected (Icc a b):=FB;by_contra q;push Not at q;obtain ⟨J,o,t⟩:=q;let B:Set R:=Icc a b\S;have u:B.Nonempty:=⟨J,o,fun h=>t h.2⟩;set c:=sInf B;have d:c∈Icc a b:=⟨le_csInf u fun s f=>f.1.1,qE (csInf_le ⟨a,fun s f=>f.1.1⟩ ⟨o,fun h=>t h.2⟩) o.2⟩
 have K:c∈S:=by
  rcases yG d.1 with k | v
  · exact ⟨d,by rw[<-k];exact E⟩
  · refine F.mem_of_tendsto (show rB (fun n:ℕ=>max a (c-1/((n:R)+1))) rN (nhds c) by
      have:rB (fun n:ℕ=>c-1/((n:R)+1)) rN (nhds (c-0)):=rU.sub tF;rw[tZ] at this
      simpa[M0 v.le] using ((rU (x:=a)).max this))
     (qQ fun n=>?_)
    set r:=max a (c-1/((n:R)+1));have w:r<c:=JH v (sub_lt_self c (by positivity));have L:r∈Icc a b:=⟨sQ _ _,qE w.le d.2⟩;by_contra N;exact U7.mpr (csInf_le (s:={s∈Icc a b | s∉S}) ⟨a,fun s f=>f.1.1⟩ ⟨L,N⟩) w
 obtain ⟨e,y,_,z,_⟩:=jA j (γ₁ c);have O:=(h1 c d).eventually (e.open_source.mem_nhds y);have P:=(p c d).eventually (e.open_source.mem_nhds (K.2▸y));obtain ⟨Q,T,U⟩:=R1.mp (O.and P);obtain ⟨s,g,a0⟩:=Real.lt_sInf_add_pos u T
 have V:s∈sW c Q∩Icc a b:=
  ⟨by rw[A3,sK,tL (X5.mpr (csInf_le ⟨a,fun r W=>W.1.1⟩ g))];linarith,
      g.1⟩
 obtain ⟨A,D⟩:=U V;have X:e (γ₁ s)=e (γ₂ s):=by rw[z _ A,z _ D,k s g.1]
 exact g.2 ⟨g.1,e.injOn A D X⟩
lemma lA (u:H2) (a1:E2) {c c':R->E2} {a b:R} (hab:a<=b) (X:tG c' (Icc a b)) (hcd:∀ s∈Icc a b,K4 c (c' s) (Icc a b) s) (hpos:∀ s∈Icc a b,0<c s 1) (h0:bB u a1=c a):∃ f:R->E2,tG f (Icc a b)/\f a=a1/\(∀ s∈Icc a b,bB u (f s)=c s)/\aY (f b-a1)<=∫ s in a..b,rT (bE (c s) (c' s) (c' s)):=by
 have b0:tG c (Icc a b):=fun s d=>(hcd s d).continuousWithinAt;let J:R->R:=fun s=>rT (bE (c s) (c' s) (c' s));have a2:tG J (Icc a b):=fun s d=>by refine EI P4.continuousAt ?_;dsimp[bE];refine ContinuousWithinAt.mul ?_ (((((qY 0).continuousAt.comp_continuousWithinAt (X s d)).mul ((qY 0).continuousAt.comp_continuousWithinAt (X s d)))).add ((((qY 1).continuousAt.comp_continuousWithinAt (X s d)).mul ((qY 1).continuousAt.comp_continuousWithinAt (X s d)))));exact (sC.continuousAt.comp (continuousAt_const.mul (fG (hpos s d)).continuousAt)).comp_continuousWithinAt (b0 s d)
 have b8:∀{k o:R} {f:R->E2},a<=k->k<=o->o<=b->tG f (Icc a o)->(∀ s∈Icc a o,bB u (f s)=c s)->aY (f o-f k)<=∫ s in k..o,J s:=by
  intro k o f K U Y L G
  have d2:∀ s∈Icc k o,K4 f ((fD u (f s)).symm (c' s)) (Icc k o) s:=fun s d=>by
   have a6:s∈Icc a o:=⟨qE K d.1,d.2⟩;have d3:s∈Icc a b:=⟨a6.1,qE d.2 Y⟩;obtain ⟨e,Z,_,a7,d4⟩:=jA u (f s)
   have d5:e.symm∘c =ᶠ[T1 s (Icc k o)] f:=by
    filter_upwards [(L.mono (Icc_subset_Icc_left K) s d).eventually (e.open_source.mem_nhds Z),self_mem_nhdsWithin] with r b9 p
    simp only[wX,<-G r ⟨qE K p.1,p.2⟩,<-a7 _ b9,e.left_inv b9]
   have d6:qR e.symm ((fD u (f s)).symm:E2 →L[R] E2) (c s):=by rw[<-G s a6];exact d4 (f s) Z
   have hd:=d6.comp_hasDerivWithinAt s ((hcd s d3).mono (Q0 K Y));exact hd.congr_of_eventuallyEq d5.symm (by simp[<-G s a6,<-a7 _ Z,e.left_inv Z])
  have d7:∀ s∈Icc k o,aY ((fD u (f s)).symm (c' s))<=J s:=fun s d=>by set v:=(fD u (f s)).symm (c' s);have d8:cB u (f s) v=c' s:=(fD u (f s)).apply_symm_apply (c' s);have c0:=(fL u).2.2.2 (f s) v;rw[d8,G s ⟨qE K d.1,d.2⟩] at c0;exact BF c0
  by_cases c1:f o-f k=0
  · rw[c1,kZ.mpr rfl];exact zS U fun s _=>W7 _
  set y:=f o-f k;have b5:0<aY y:=fK c1;let H:E2 →L[R] R:=(y 0/aY y)•pZ 0+(y 1/aY y)•pZ 1;have d9:∀ v:E2,H v<=aY v:=fun v=>by change (y 0/aY y)*v 0+(y 1/aY y)*v 1<=aY v;rw[uM,uM,<-add_div,wN b5];refine qE (H0 _) (M3 ?_ (uN (fJ v) b5.le));dsimp[aY];rw[mul_pow,wP (by positivity),wP (by positivity)];nlinarith[rD (y 0*v 1-y 1*v 0)]
  have g6:H (f o)-H (f k)=aY y:=by have:H (f o)-H (f k)=H y:=(FW H (f o) (f k)).symm;rw[this];change (y 0/aY y)*y 0+(y 1/aY y)*y 1=aY y;rw[uM,uM,<-add_div,<-sq,<-sq];rw[div_eq_iff b5.ne',<-sq];dsimp[aY];rw[wP (by positivity)]
  let F:R->R:=fun t=>H (f t)- ∫ s in k..t,J s
  have e0:tG F (Icc k o):=(H.continuous.comp_continuousOn (L.mono (Icc_subset_Icc_left K))).sub (E8 ((a2.mono (Q0 K Y)).intervalIntegrable_of_Icc U)
     (by rw[L9 U];exact wD.mpr U)|>.mono (by rw[L9 U]))
  have c2:∀ s∈Ioo k o,qH F (H ((fD u (f s)).symm (c' s))-J s) s:=fun s d=>by
   have A:qH (fun r=>H (f r)) (H ((fD u (f s)).symm (c' s))) s:=(H.hasFDerivAt.comp_hasDerivWithinAt s (d2 s ⟨d.1.le,d.2.le⟩)).hasDerivAt (FU d.1 d.2)
   have w:qH (fun r=>∫ q in k..r,J q) (J s) s:=by
    have a3:Icc a b∈nhds s:=FU (qV K d.1) (qL d.2 Y)
    exact tK ((a2.mono (Q0 K (qE d.2.le Y))).intervalIntegrable_of_Icc d.1.le) (by
       let g:R->R:=fun r=>J (max a (min b r));have e1:qJ g:=a2.comp_continuous (qB.max (qB.min qS)) fun r=>⟨sQ _ _,HC (qE K (qE d.1.le (qE d.2.le Y))) (sD _ _)⟩
       exact ⟨Icc a b,a3,e1.aestronglyMeasurable.restrict.congr (sN FV fun r p=>by
         change J (max a (min b r))=J r
         rw[U8 p.2,M0 p.1])⟩)
     ((a2 s ⟨qE K d.1.le,qE d.2.le Y⟩).continuousAt a3)
   exact A.sub w
  have c3:=wL (yI k o) e0
   (fun s d=>(c2 s (by simpa using d)).differentiableAt.differentiableWithinAt)
   (fun s d=>by
    have P:s∈Ioo k o:=by simpa using d
    rw[(c2 s P).deriv]
    linarith[d9 ((fD u (f s)).symm (c' s)),d7 s ⟨P.1.le,P.2.le⟩])
   (wD.mpr U) (wO.mpr U) U
  dsimp[F] at c3;rw[GS,tZ] at c3;linarith
 obtain ⟨M,hM⟩:∃ M:R,0<=M/\∀ s∈Icc a b,J s<=M:=by obtain ⟨e2,g7,e3⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) a2;exact ⟨J e2,W7 _,fun s d=>e3 d⟩
 let S:Set R:={t∈Icc a b | ∃ f:R->E2,tG f (Icc a t)/\f a=a1/\∀ s∈Icc a t,bB u (f s)=c s}
 have b6:a∈S:=⟨wD.mpr hab,fun _=>a1,xO,rfl,
  fun s d=>by rw[show s=a by linarith[d.1,d.2],h0]⟩
 set j:=sSup S;have B:j∈Icc a b:=⟨IF ⟨b,fun t D=>D.1.2⟩ b6,csSup_le ⟨a,b6⟩ fun t D=>D.1.2⟩
 have a3:j∈S:=by
  rcases yG B.1 with c4 | a8
  · rwa[<-c4]
  have e4:∀ t∈Ico a j,t∈S:=fun t D=>by obtain ⟨V,e5,b1⟩:=exists_lt_of_lt_csSup ⟨a,b6⟩ D.2;obtain ⟨_,f,L,a4,G⟩:=e5;exact ⟨⟨D.1,qE D.2.le B.2⟩,f,L.mono (I2 b1.le),a4,fun s d=>G s ⟨d.1,qE d.2 b1.le⟩⟩
  choose γf hγfc hγf0 hγfp using fun t (D:t∈Ico a j)=>(e4 t D).2
  have e6:∀{k o:R} (A:k∈Ico a j) (w:o∈Ico a j) {s:R},s∈Icc a (min k o)->γf k A s=γf o w s:=fun{k o} A w {s} d=>iN u (IG A.1 w.1) ((hγfc k A).mono (I2 (sD _ _))) ((hγfc o w).mono (I2 (sB _ _))) ((hγf0 k A).trans (hγf0 o w).symm) (fun r p=>(hγfp k A r ⟨p.1,qE p.2 (sD _ _)⟩).trans (hγfp o w r ⟨p.1,qE p.2 (sB _ _)⟩).symm) s d;let E:R->E2:=fun s=>if d:s∈Ico a j then γf s d s else a1;have a9:∀{t:R} (D:t∈Ico a j) {s:R},s∈Icc a t->E s=γf t D s:=fun{t} D {s} d=>by have P:s∈Ico a j:=⟨d.1,qV d.2 D.2⟩;simp only[E,P,↓ reduceDIte];exact e6 P D ⟨d.1,IG tE d.2⟩
  have c5:∀(a0 Q:R),a0∈Ico a j->Q∈Ico a j->‖E Q-E a0‖<=M* |Q-a0|:=fun a0 Q A w=>by
   have e7:∀ v:E2,‖v‖<=aY v:=fun v=>(vR (fJ v)).mpr fun i=>by
     rw[qI];refine M3 ?_ (fJ v);dsimp[aY];rw[wP (by positivity)]
     fin_cases i<;>simp only[wM,yR,tX]<;>
      linarith[rD (v 0),rD (v 1)]
   wlog hle:a0<=Q generalizing a0 Q
   · rw[Q5,I3];exact this Q a0 w A (le_of_not_ge hle)
   rw[a9 w ⟨A.1,hle⟩,a9 w ⟨w.1,tE⟩,tL (X5.mpr hle)];refine qE (e7 _) (qE (b8 A.1 hle (qE w.2.le B.2) (hγfc Q w) (hγfp Q w)) ?_);have hi:=rJ hle ((a2.mono (Q0 A.1 (qE w.2.le B.2))).intervalIntegrable_of_Icc hle) (tQ (μ:=qP)) fun r p=>hM.2 r ⟨qE A.1 p.1,qE p.2 (qE w.2.le B.2)⟩;simpa[tO M] using hi
  let l:ℕ->R:=fun n=>max a (j-1/((n:R)+1))
  have T:∀ n,l n∈Ico a j:=fun n=>
   ⟨sQ _ _,JH a8 (sub_lt_self j (by positivity))⟩
  have b7:rB l rN (nhds j):=by have:rB (fun n:ℕ=>j-1/((n:R)+1)) rN (nhds (j-0)):=rU.sub tF;rw[tZ] at this;simpa[l,M0 a8.le] using (rU (x:=a)).max this
  have e8:IS (fun n=>E (l n)):=by
   rw[P5];intro z c6;have c7:0<M+1:=by linarith[hM.1]
   obtain ⟨N,hN⟩:=P5.mp b7.cauchySeq (z/(M+1)) (by positivity);refine ⟨N,fun m hm n hn=>?_⟩;rw[tA];refine qV (c5 (l n) (l m) (T n) (T m)) ?_;have hd:|l m-l n|<z/(M+1):=by simpa[sK] using hN m hm n hn
   calc
    M* |l m-l n|<=(M+1)* |l m-l n|:=by nlinarith[qO (l m-l n)]
    _<(M+1)*(z/(M+1)):=vQ hd (by linarith[hM.1])
    _=z:=mul_div_cancel₀ z (by linarith[hM.1])
  obtain ⟨a5,c8⟩:=zB e8;let f:R->E2:=fun s=>if s=j then a5 else E s
  have e9:rB f (T1 j (Icc a j)) (nhds a5):=by
   rw[Metric.tendsto_nhdsWithin_nhds];intro z c6;obtain ⟨f0,f1⟩:=yE.mp c8 (z/2) (by positivity);have c7:0<M+1:=by linarith[hM.1]
   obtain ⟨f2,c9⟩:=yE.mp b7 (z/(4*(M+1))) (by positivity);set N:=max f0 f2;refine ⟨z/(4*(M+1)),by positivity,fun s d f3=>?_⟩
   by_cases O:s=j
   · simp[f,O,c6]
   have a6:s∈Ico a j:=⟨d.1,wR d.2 O⟩;simp only[f,O,↓reduceIte]
   have A:dist (E s) (E (l N))<z/2:=by
    rw[tA];have g8:|s-j|<z/(4*(M+1)):=by simpa[sK] using f3
    have g9:|l N-j|<z/(4*(M+1)):=by simpa[sK] using c9 N (sX _ _)
    have f4:|s-l N|<z/(2*(M+1)):=by
     have h3:|l N-j|<z/(4*(M+1)):=by simpa[sK] using c9 N (sX _ _)
     have f5:=abs_sub_le s j (l N);rw[I3 j (l N)] at f5;have c4:z/(4*(M+1))+z/(4*(M+1))=z/(2*(M+1)):=by field_simp[c7.ne'];ring
     linarith
    calc
     ‖E s-E (l N)‖<=M* |s-l N|:=c5 (l N) s (T N) a6
     _<=(M+1)* |s-l N|:=by nlinarith[qO (s-l N)]
     _<(M+1)*(z/(2*(M+1))):=vQ f4 (by linarith[hM.1])
     _=z/2:=by field_simp[show M+1≠0 by linarith[hM.1]]
   linarith[dist_triangle (E s) (E (l N)) a5,f1 N (sQ _ _)]
  have L:tG f (Icc a j):=fun s d=>by
   by_cases O:s=j
   · subst O;exact e9.congr' (qQ fun _=>rfl)|>fun h=>by simpa[FC,f] using h
   · have h4:s<j:=wR d.2 O;set V:=(s+j)/2;have b2:s<V:=by dsimp[V];linarith
     have b3:V∈Ico a j:=⟨by dsimp[V];linarith[d.1],by dsimp[V];linarith⟩
     refine ((hγfc V b3 s ⟨d.1,b2.le⟩).mono_of_mem_nhdsWithin (wC (Q1 _ (AH b2)) fun r p=>⟨p.1.1,p.2.le⟩)).congr_of_eventuallyEq (by
        filter_upwards [Q1 _ (AH b2)] with r p
        have h5:r<V:=p.2;have f6:r≠j:=by linarith[b3.2]
        simp only[f,f6,↓reduceIte];exact a9 b3 ⟨p.1.1,p.2.le⟩)
      (by simp[f,O,a9 b3 ⟨d.1,b2.le⟩])
  have f7:bB u a5=c j:=by have f8:rB (fun n=>bB u (E (l n))) rN (nhds (bB u a5)):=((fL u).1 a5).continuousAt.tendsto.comp c8;have f9:rB (fun n=>c (l n)) rN (nhds (c j)):=(b0 j B).tendsto.comp (uO _ b7 (qQ fun n=>⟨(T n).1,qE (T n).2.le B.2⟩));refine C9 f8 (f9.congr fun n=>?_);rw[a9 (T n) ⟨(T n).1,tE⟩,hγfp (l n) (T n) (l n) ⟨(T n).1,tE⟩]
  exact ⟨B,f,L,by simp[f,a8.ne,E,a8,hγf0 a ⟨tE,a8⟩],fun s d=>by
   by_cases O:s=j
   · simp[f,O,f7]
   · have P:s∈Ico a j:=⟨d.1,wR d.2 O⟩;simp only[f,O,↓reduceIte,E,P,↓ reduceDIte]
     exact hγfp s P s ⟨d.1,tE⟩⟩
 have g1:j=b:=by
  by_contra g2;have b1:=wR B.2 g2;obtain ⟨_,f,L,a4,G⟩:=a3;obtain ⟨e,Z,d0,a7,_⟩:=jA u (f j);rw[G j ⟨B.1,tE⟩] at d0;obtain ⟨δ,h6,hd⟩:=R1.mp ((b0 j B).eventually (e.open_target.mem_nhds d0));set k:=min b (j+δ/2);have b4:j<k:=D8 b1 (by linarith);let W:R->E2:=fun s=>if s<=j then f s else e.symm (c s)
  have d1:∀ s∈Icc j k,c s∈e.target:=fun s d=>
   hd ⟨by rw[A3,sK,tL (by linarith[d.1])]
          linarith[d.2,show k<=j+δ/2 from sB _ _],
    ⟨qE B.1 d.1,qE d.2 (sD _ _)⟩⟩
  have g3:e.symm (c j)=f j:=by rw[<-G j ⟨B.1,tE⟩,<-a7 _ Z,e.left_inv Z]
  have g4:tG W (Icc a k):=by
   have A:tG W (Icc a j):=
    L.congr fun s d=>by simp[W,d.2]
   have w:tG W (Icc j k):=((e.continuousOn_symm.comp (b0.mono (Q0 B.1 (sD _ _))) d1)).congr fun s d=>by
      dsimp[W];split_ifs with h
      · rw[show s=j by linarith[d.1],g3]
      · rfl
   intro s d;rcases lt_trichotomy s j with hl | rfl | hg
   · exact (A s ⟨d.1,hl.le⟩).mono_of_mem_nhdsWithin (Q1 _ (AH hl)|>wC<|fun r p=>⟨p.1.1,p.2.le⟩)
   · rw[show Icc a k=Icc a j∪Icc j k from (Y5 B.1 b4.le).symm,continuousWithinAt_union];exact ⟨A j ⟨d.1,tE⟩,w j ⟨tE,b4.le⟩⟩
   · exact (w s ⟨hg.le,d.2⟩).mono_of_mem_nhdsWithin (Q1 _ (Ioi_mem_nhds hg)|>wC<|fun r p=>⟨p.2.le,p.1.2⟩)
  have g5:k∈S:=⟨⟨qE B.1 b4.le,sD _ _⟩,W,g4,
   by simp[W,B.1,a4],fun s d=>by
    dsimp[W];split_ifs with h
    · exact G s ⟨d.1,h⟩
    · push Not at h;have X:=d1 s ⟨h.le,d.2⟩
      rw[<-a7 _ (e.map_target X),e.right_inv X]⟩
  exact U7.mpr (IF ⟨b,fun t D=>D.1.2⟩ g5) b4
 rw[g1] at a3;obtain ⟨_,f,L,a4,G⟩:=a3;exact ⟨f,L,a4,G,by rw[<-a4];exact b8 tE hab tE L G⟩
lemma fE (e:H2) {p:E2} (k:0<p 1):∃ u:E2,bB e u=p:=by
 set d:=aB e;let c:R->E2:=fun s=>(1-s)•d+s•p
 obtain ⟨g,_,_,h,_⟩:=lA e 0 (a:=0) (b:=1) tI (c:=c) (c':=fun _=>p-d) xO (fun s _=>(yH.mpr (P7.mpr fun i=>(((((B1 s (1:R)).sub (rZ s)).mul_const (d i)).add
    ((rZ s).mul_const (p i))).congr_deriv (by simp;ring)).hasFDerivAt)).hasDerivWithinAt)
  (fun s f=>by
   change 0<(1-s)*d 1+s*p 1;have j:0<d 1:=e.2;rcases yG f.1 with rfl | l
   · simpa using j
   · nlinarith[f.2])
  (by simp[c,d,bB,aY,aN.z,fQ])
 exact ⟨g 1,by simpa[c] using h 1 (wO.mpr tI)⟩
lemma jB (v:H2):S4 (bB v):=by
 intro D V hq;set q:=bB v D;have g2:0<q 1:=cH _;let L:R->E2:=fun s=>bB v ((1-s)•D+s•V);let a9:R->E2:=fun s=>cB v ((1-s)•D+s•V) (V-D)
 have b1:∀ s,qH L (a9 s) s:=fun s=>by
  have hl:qH (fun r:R=>(1-r)•D+r•V) (V-D) s:=by have:=(((B1 s (1:R)).sub (rZ s)).smul_const D).add ((rZ s).smul_const V);exact this.congr_deriv (by ext i;simp;ring)
  exact ((fL v).1 _).hasFDerivAt.comp_hasDerivAt s hl
 have c6:qJ a9:=(((fL v).2.1.comp (((qB.sub qS).smul qB).add (qS.smul qB)))).clm_apply qB;let H:R->R->E2:=fun e s=>(1-e)•L s+e•q
 have c7:∀ e∈Icc (0:R) 1,∃ γ:R->E2,tG γ (Icc 0 1)/\γ 0=D/\∀ s∈Icc (0:R) 1,bB v (γ s)=H e s:=fun e o=>by
   obtain ⟨γ,c8,c9,d0,_⟩:=lA v D (a:=0) (b:=1) tI (c:=H e) (c':=fun s=>(1-e)•a9 s) ((xO (c:=1-e)).smul c6.continuousOn) (fun s _=>(((b1 s).const_smul (1-e)).add_const (e•q)).hasDerivWithinAt) (fun s _=>by
     change 0<(1-e)*(L s 1)+e*q 1;have ha:0<L s 1:=cH _;rcases yG o.1 with rfl | g3
     · simpa using ha
     · nlinarith[o.2])
    (by ext i;simp[H,L,q];ring)
   exact ⟨γ,c8,c9,d0⟩
 choose γf hγfc hγf0 hγfp using fun e (o:e∈Icc (0:R) 1)=>c7 e o
 have b0:∀ j (y:j∈Icc (0:R) 1),∃ Z > 0,∀ e (o:e∈Icc (0:R) 1),|e-j|<Z->γf e o 1=γf j y 1:=by
  intro j y
  choose ef huef htef he_eq _ using fun s:R=>jA v (γf j y s)
  have a1:qJ (fun p:R×R=>H p.1 p.2):=((qB.sub zT).smul ((C_ fun s=>(b1 s).continuousAt).comp xF)).add (zT.smul qB)
  have d1:∀ s∈Icc (0:R) 1,∃ r > 0,(∀ W∈Icc (0:R) 1,|W-s|<r->γf j y W∈(ef s).source)/\(∀ t W,|t-j|<r->|W-s|<r->H t W∈(ef s).target):=fun s u=>by
   obtain ⟨d2,d3,d4⟩:=R1.mp ((hγfc j y s u).eventually ((ef s).open_source.mem_nhds (huef s)));have a5:H j s∈(ef s).target:=by rw[<-hγfp j y s u];exact htef s
   obtain ⟨b2,d5,d6⟩:=Z3.mp ((a1.continuousAt (x:=(j,s))).preimage_mem_nhds ((ef s).open_target.mem_nhds a5))
   refine ⟨min d2 b2,D8 d3 d5,
    fun W d7 h=>d4 ⟨by simpa[sK] using qL h (sD _ _),d7⟩,
    fun t W h1 h2=>d6 (show dist (t,W) (j,s)<b2 from
     JH (by simpa[sK] using qL h1 (sB _ _))
      (by simpa[sK] using qL h2 (sB _ _)))⟩
  choose rf hrf hrf1 hrf2 using fun s (u:s∈Icc (0:R) 1)=>d1 s u
  obtain ⟨F,b3⟩:=isCompact_Icc.elim_finite_subcover (fun s:Icc (0:R) 1=>sW s.1 (rf s.1 s.2/2)) (fun _=>zI) (fun s u=>xN.mpr ⟨⟨s,u⟩,B7 (half_pos (hrf s u))⟩);have b4:F.Nonempty:=by obtain ⟨i,hi,_⟩:=B5.mp (b3 (wD.mpr tI));exact ⟨i,hi⟩
  set E:=F.inf' b4 fun i=>rf i.1 i.2/2;have a3:0<E:=(EV b4).mpr fun i _=>half_pos (hrf i.1 i.2);obtain ⟨N,hN⟩:=D4 (1/E);have G:0<N:=S6 fun h=>by subst h;simp at hN;linarith[one_div_pos.mpr a3]
  have g4:1/(N:R)<E:=by rw[uK (G5.mpr G)];linarith[(uK a3).mp hN]
  have d8:∀ k:Fin N,∃ c∈Icc (0:R) 1,(∀ s∈Icc ((k.1:R)/N) (((k.1+1:ℕ):R)/N),γf j y s∈(ef c).source/\∀ t,|t-j|<E->H t s∈(ef c).target):=fun k=>by
   set a:=(k.1:R)/N;set b:=((k.1+1:ℕ):R)/N;have z:a<=b:=rR (by exact_mod_cast G6 k.1) (tW N);have P:b<=1:=(P8 (G5.mpr G)).mpr (by exact_mod_cast k.2);obtain ⟨i,d9,e2⟩:=B5.mp (b3 ⟨by positivity,qE z P⟩);have g5:E<=rf i.1 i.2/2:=HV _ d9;refine ⟨i.1,i.2,fun s u=>?_⟩
   have b5:|s-i.1|<rf i.1 i.2:=by
    have g6:|s-a|<E:=by
     rw[tL (X5.mpr u.1)];have:b-a=1/(N:R):=by have e3:(N:R)≠0:=GU.mpr G.ne';dsimp[a,b];push_cast;field_simp[e3];ring
     linarith[u.2]
    have g7:|a-i.1|<rf i.1 i.2/2:=by simpa[sK] using e2
    linarith[abs_sub_le s a i.1]
   exact ⟨hrf1 i.1 i.2 s ⟨by linarith[show (0:R)<=a by positivity,u.1],
    qE u.2 P⟩ b5,
    fun t Q=>hrf2 i.1 i.2 t s (qL Q (by linarith[hrf i.1 i.2])) b5⟩
  choose cf _ hcf using d8
  have e4:∀ k:Fin N,∃ d > 0,d<=E/\∀ t,|t-j|<d->(ef (cf k)).symm (H t ((k.1:R)/N))∈(ef ((k.1:R)/N)).source:=fun k=>by
   set a:=(k.1:R)/N
   have z:a<=((k.1+1:ℕ):R)/N:=
    rR (by exact_mod_cast G6 k.1) (tW N)
   have e5:H j a∈(ef (cf k)).target:=(hcf k a ⟨tE,z⟩).2 j (by simp[a3]);have a4:γf j y a∈(ef (cf k)).source:=(hcf k a ⟨tE,z⟩).1
   have S:a∈Icc (0:R) 1:=⟨by positivity,
    qE z ((P8 (G5.mpr G)).mpr (by exact_mod_cast k.2))⟩
   have e6:(ef (cf k)).symm (H j a)=γf j y a:=by rw[<-hγfp j y a S,<-he_eq (cf k) _ a4,(ef (cf k)).left_inv a4]
   have hc:L8 (fun t=>(ef (cf k)).symm (H t a)) j:=KT (g:=(ef (cf k)).symm) (f:=fun t=>H t a) ((ef (cf k)).continuousAt_symm e5) (a1.comp (qS.prodMk qB)).continuousAt
   obtain ⟨d,X,e7⟩:=Z3.mp
    (hc.preimage_mem_nhds ((ef a).open_source.mem_nhds (by rw[e6];exact huef a)))
   exact ⟨min d E,D8 X a3,sB _ _,fun t h=>
    e7 (by simpa[sK] using qL h (sD _ _))⟩
  choose df hdf hdf_le hdf_mem using e4
  have b6:(B8:Finset (Fin N)).Nonempty:=⟨⟨0,G⟩,Y8 _⟩
  set Z:=min E ((B8:Finset (Fin N)).inf' b6 fun k=>
   min (df k) (rf ((k.1:R)/N) ⟨by positivity,
    (P8 (G5.mpr G)).mpr (by exact_mod_cast k.2.le)⟩))
  have e8:0<Z:=D8 a3 ((EV b6).mpr fun k _=>D8 (hdf k) (hrf _ _));refine ⟨Z,e8,fun e o b7=>?_⟩;have T:|e-j|<E:=qL b7 (sD _ _)
  have e9:∀ m:ℕ,(U:m<N)->∀ s∈Icc ((m:R)/N) (((m+1:ℕ):R)/N),γf e o s=(ef (cf ⟨m,U⟩)).symm (H e s):=by
   intro m;induction m with
   | zero=>
    intro U s u;set l:Fin N:=⟨0,U⟩
    have P:((1:ℕ):R)/N<=1:=
     (P8 (G5.mpr G)).mpr (by exact_mod_cast U)
    have z:((0:ℕ):R)/N<=((1:ℕ):R)/N:=by simp
    refine iN v z
     ((hγfc e o).mono (by simpa using I2 P))
     ((ef (cf l)).continuousOn_symm.comp (a1.comp (qB.prodMk qS)).continuousOn
      (fun r J=>(hcf l r (by simpa[l] using J)).2 e T))
     ?_ (fun r J=>by
      have ht:=(hcf l r (by simpa[l] using J)).2 e T;rw[hγfp e o r ⟨by simpa using J.1,qE J.2 P⟩]
      exact ((he_eq (cf l) _ ((ef (cf l)).map_target ht)).symm.trans ((ef (cf l)).right_inv ht)).symm) s u
    have a4:=(hcf l 0 (by simp[l])).1
    have f0:H e (((0:ℕ):R)/N)=bB v (γf j y 0):=by
     have f1:L 0=q:=by simp[L,q]
     ext i;simp[H,f1,q,hγf0];ring
    change γf e o (((0:ℕ):R)/N)=(ef (cf l)).symm (H e (((0:ℕ):R)/N));rw[f0,<-he_eq (cf l) _ a4,(ef (cf l)).left_inv a4];simp[hγf0]
   | succ m ih=>
    intro U s u;set n:Fin N:=⟨m+1,U⟩;set l:Fin N:=⟨m,FO U⟩;set a:=((m+1:ℕ):R)/N;set b:=((m+2:ℕ):R)/N
    have z:a<=b:=
     rR (by exact_mod_cast G6 (m+1)) (tW N)
    have P:b<=1:=(P8 (G5.mpr G)).mpr (by exact_mod_cast U);have S:a∈Icc (0:R) 1:=⟨by positivity,qE z P⟩
    refine iN v z ((hγfc e o).mono (Q0 S.1 P)) ((ef (cf n)).continuousOn_symm.comp (a1.comp (qB.prodMk qS)).continuousOn (fun r J=>(hcf n r J).2 e T)) ?_ (fun r J=>by
      have ht:=(hcf n r J).2 e T;rw[hγfp e o r ⟨qE S.1 J.1,qE J.2 P⟩]
      exact ((he_eq (cf n) _ ((ef (cf n)).map_target ht)).symm.trans ((ef (cf n)).right_inv ht)).symm) s u
    have f2:γf e o a=(ef (cf l)).symm (H e a):=ih (FO U) a ⟨rR
      (by exact_mod_cast G6 m) (tW N),tE⟩
    have b8:|e-j|<min (df n) (rf a S):=qL b7 (qE (sB _ _) (HV _ (Y8 n)));have b9:(ef (cf n)).symm (H e a)∈(ef a).source:=hdf_mem n e (qL b8 (sD _ _))
    have c0:H e a∈(ef a).target:=
     hrf2 a S e a (qL b8 (sB _ _)) (by simp[hrf a S])
    have a6:H e a∈(ef (cf n)).target:=(hcf n a ⟨tE,z⟩).2 e T;have g8:(ef (cf n)).symm (H e a)=(ef a).symm (H e a):=(ef a).injOn b9 ((ef a).map_target c0) (by rw[he_eq a _ b9,<-he_eq (cf n) _ ((ef (cf n)).map_target a6),(ef (cf n)).right_inv a6,(ef a).right_inv c0])
    have f3:(ef (cf n)).symm (H e a)=(ef (cf l)).symm (H e a):=by
     have a5:=(hcf l a ⟨rR
      (by exact_mod_cast G6 m) (tW N),tE⟩).2 e T
     have g9:bB v ((ef (cf l)).symm (H e a))=H e a:=by rw[<-he_eq (cf l) _ ((ef (cf l)).map_target a5),(ef (cf l)).right_inv a5]
     have h0:bB v ((ef (cf n)).symm (H e a))=H e a:=by rw[<-he_eq (cf n) _ ((ef (cf n)).map_target a6),(ef (cf n)).right_inv a6]
     have hl:∀ w∈Icc (0:R) 1,(ef (cf n)).symm (H ((1-w)*j+w*e) a)=(ef (cf l)).symm (H ((1-w)*j+w*e) a):=iN v tI ((ef (cf n)).continuousOn_symm.comp (a1.comp ((((qB.sub qS).mul qB).add (qS.mul qB)).prodMk qB)).continuousOn (fun w Y=>(hcf n a ⟨tE,z⟩).2 _ (by
          rw[show (1-w)*j+w*e-j=w*(e-j) by ring,rF,
           tL Y.1]
          exact qV (A5 (qO _) Y.2) T)))
       ((ef (cf l)).continuousOn_symm.comp (a1.comp ((((qB.sub qS).mul qB).add (qS.mul qB)).prodMk qB)).continuousOn (fun w Y=>(hcf l a ⟨rR
         (by exact_mod_cast G6 m) (tW N),tE⟩).2 _ (by
         rw[show (1-w)*j+w*e-j=w*(e-j) by ring,rF,
          tL Y.1]
         exact qV (A5 (qO _) Y.2) T)))
       (by
         have s1:=(hcf n a ⟨tE,z⟩).1
         have s0:=(hcf l a ⟨rR
          (by exact_mod_cast G6 m) (tW N),tE⟩).1
         have e1:(ef (cf n)).symm (H j a)=γf j y a:=by rw[<-hγfp j y a S,<-he_eq (cf n) _ s1,(ef (cf n)).left_inv s1]
         have e0:(ef (cf l)).symm (H j a)=γf j y a:=by rw[<-hγfp j y a S,<-he_eq (cf l) _ s0,(ef (cf l)).left_inv s0]
         simpa using e1.trans e0.symm)
       (fun w Y=>by
        have c1:|((1-w)*j+w*e)-j|<E:=by
         rw[show (1-w)*j+w*e-j=w*(e-j) by ring,rF,
          tL Y.1]
         exact qV (A5 (qO _) Y.2) T
        have t1:=(hcf n a ⟨tE,z⟩).2 _ c1
        have t0:=(hcf l a ⟨rR
         (by exact_mod_cast G6 m) (tW N),tE⟩).2 _ c1
        rw[<-he_eq (cf n) _ ((ef (cf n)).map_target t1),(ef (cf n)).right_inv t1,<-he_eq (cf l) _ ((ef (cf l)).map_target t0),(ef (cf l)).right_inv t0])
     have f4:=hl 1 ⟨tI,tE⟩;exact (by simpa using f4:(ef (cf n)).symm (H e a)=(ef (cf l)).symm (H e a))
    exact f2.trans f3.symm
  have a7:=Nat.sub_lt G uR;have a8:((N-1+1:ℕ):R)/N=1:=by rw[AS G];exact div_self (GU.mpr G.ne')
  have h1:=e9 (N-1) a7 1 ⟨by
    rw[<-a8];exact rR (by exact_mod_cast G6 (N-1))
     (tW N),by rw[a8]⟩
  have c2:=(hcf ⟨N-1,a7⟩ 1 ⟨by
    rw[<-a8];exact rR (by exact_mod_cast G6 (N-1))
     (tW N),by rw[a8]⟩).1
  have f5:H e 1=bB v (γf j y 1):=by
   rw[hγfp j y 1 ⟨tI,tE⟩];have f6:L 1=q:=by simp[L,q,hq]
   ext i;simp[H,f6];ring
  rw[h1,f5,<-he_eq (cf ⟨N-1,a7⟩) _ c2,(ef (cf ⟨N-1,a7⟩)).left_inv c2]
 have K:(0:R)∈Icc (0:R) 1:=⟨tE,tI⟩;have O:(1:R)∈Icc (0:R) 1:=⟨tI,tE⟩;let A:Set R:={e | ∃ o:e∈Icc (0:R) 1,γf e o 1=γf 0 K 1};let B:Set R:={e | ∃ o:e∈Icc (0:R) 1,γf e o 1≠γf 0 K 1}
 have f7:(1:R)∈A:=by
  by_contra f8
  obtain ⟨x,c3,c4⟩:=(FB (a:=(0:R)) (b:=1)) (interior {e | ∀ o:e∈Icc (0:R) 1,γf e o 1=γf 0 K 1}) (interior {e | ∀ o:e∈Icc (0:R) 1,γf e o 1≠γf 0 K 1}) isOpen_interior isOpen_interior (fun e o=>by
    obtain ⟨Z,a2,X⟩:=b0 e o
    by_cases he:γf e o 1=γf 0 K 1
    · exact A8 (F8.mpr (wC (vA e a2) fun t Q a0=>
        (X t a0 (by simpa[sK] using Q)).trans he))
    · exact D1 (F8.mpr (wC (vA e a2) fun t Q a0=>
        by rw[X t a0 (by simpa[sK] using Q)];exact he)))
   ⟨0,K,F8.mpr (by
     obtain ⟨Z,a2,X⟩:=b0 0 K
     exact wC (vA 0 a2) fun t Q a0=>
      X t a0 (by simpa[sK] using Q))⟩
   ⟨1,O,F8.mpr (by
     obtain ⟨Z,a2,X⟩:=b0 1 O;have f9:γf 1 O 1≠γf 0 K 1:=fun h=>f8 ⟨O,h⟩
     exact wC (vA 1 a2) fun t Q a0=>
      by rw[X t a0 (by simpa[sK] using Q)];exact f9)⟩
  exact (xC c4.2 c3) (xC c4.1 c3)
 obtain ⟨_,c5⟩:=f7
 have g0:γf 0 K 1=V:=by
  have:=iN v tI (γ₂:=fun s=>(1-s)•D+s•V) (hγfc 0 K) (((qB.sub qS).smul qB).add (qS.smul qB)).continuousOn
   (by ext i;simp[hγf0])
   (fun s u=>by rw[hγfp 0 K s u];ext i;simp[H,L]) 1 O
  simpa using this
 have g1:γf 1 O 1=D:=iN v tI (hγfc 1 O) xO
   (hγf0 1 O) (fun s u=>by rw[hγfp 1 O s u];simp[H,q]) 1 O
 rw[g1,g0] at c5;exact c5
lemma pV (a:H2):KK (cV a):=by
 set c:=pX (aK (aB a));refine ⟨fun b d h=>?_,fun z=>?_⟩
 · have e:bB a (c•b)=bB a (c•d):=by dsimp[c];rw[<-iL,<-iL,h]
   have:=jB a e;exact smul_right_injective _ (qF _).ne' this
 · obtain ⟨u,f⟩:=fE a (p:=aB z) z.2;refine ⟨c⁻¹ •u,dY.injective ?_⟩;rw[iL,X4,mul_inv_cancel₀ (qF _).ne',Y1,f]
lemma kB (g:H2) {R:ℝ} (Z:0<R) {o:Set ℝ} (a0:rV o) (hΘ:o⊆Ico (0:ℝ) (2*qZ)):cR (cV g '' yU R (bM g '' o))=∫⁻ n in o,qX (∫ r in (0:ℝ)..R,aR (aF g n) r)∂qP:=by
 let S:Set (F2->ℝ):={q | q 0∈Ioc (0:ℝ) R/\q 1∈o};have a9:rV S:=(xJ.preimage (qY 0).measurable).inter (a0.preimage (qY 1).measurable);let P:(F2->ℝ)->F2->ℝ:=fun q=>aE (aA (q 0) (aF g (q 1)))
 let B:(F2->ℝ)->(F2->ℝ) →L[ℝ] (F2->ℝ):=fun q=>
  let l:=aA (q 0) (aF g (q 1))
  (pZ (R:=ℝ) (φ:=fun _:F2=>ℝ) 0).smulRight
   (bJ l (aG l))+
  (pZ 1).smulRight
   (aR (aF g (q 1)) (q 0)•bJ l (aQ l))
 have b4:∀ q,qR P (B q) q:=fun q=>by
  let G:ℝ×E3->E3:=fun p=>aA p.1 p.2;set m:ℝ×E3:=(q 0,aF g (q 1))
  have a1:qR G (qA ℝ G m) m:=
   (aN.c.differentiable (by simp) m).hasFDerivAt
  have b5:qA ℝ G m (1,0)=aG (G m):=(tV (f:=fun s:ℝ=>(s,m.2)) (q 0) a1 (((uP (q 0)).prodMk (uF m.2 (q 0))).hasDerivAt)).unique (aN.d (q 0) m.2);have b6:qA ℝ G m (0,aP m.2)=qA ℝ (aA (q 0)) m.2 (aP m.2):=rP (sE vE (a1.comp m.2 ((uF (q 0) m.2).prodMk (uP m.2))).fderiv.symm) (aP m.2);have p0:=(pZ (R:=ℝ) (φ:=fun _:F2=>ℝ) 0).hasFDerivAt (x:=q);have p1:=(pZ (R:=ℝ) (φ:=fun _:F2=>ℝ) 1).hasFDerivAt (x:=q)
  have W:qR (fun z:F2->ℝ=>aF g (z 1)) ((pZ 1).smulRight (aP m.2)) q:=eB fun i=>by
    fin_cases i
    · exact (uF _ q).congr_fderiv (rA fun v=>by simp[aP])
    · exact (uF _ q).congr_fderiv (rA fun v=>by simp[aP])
    · exact p1.congr_fderiv (rA fun v=>by simp[aP])
  refine ((gY (G m)).comp q (a1.comp q (p0.prodMk W))).congr_fderiv (rA fun v=>?_)
  have b7:(v 0,v 1•aP m.2)=
   v 0•((1:ℝ),(0:E3))+v 1•((0:ℝ),aP m.2):=by ext<;>simp
  simp only[B,sA,J7,sJ,sP,add_apply];rw[b7,zV,vD,vD,b5,b6,zV,vD,vD];change v 0•bJ (aA (q 0) (aF g (q 1))) (aG (aA (q 0) (aF g (q 1))))+v 1•bJ (aA (q 0) (aF g (q 1))) (qA ℝ (aA (q 0)) (aF g (q 1)) (aP (aF g (q 1))))=_;rw[(eZ _).2.2.1,zV,vD,vD,(eG _).2.2.1,smul_zero,wK,X4]
 have b8:EK P S:=fun H w J E he=>by
  have b9:P H=bB g (H 0• ![qD (H 1),qC (H 1)]):=(gW g w.1.1.le (H 1)).symm;have c0:P J=bB g (J 0• ![qD (J 1),qC (J 1)]):=(gW g E.1.1.le (J 1)).symm;have O:=jB g (b9.symm.trans (he.trans c0));have K:H 0=J 0:=by have:=sE aY O;rwa[(iM g w.1.1.le (H 1)).1,(iM g E.1.1.le (J 1)).1] at this
  rw[K] at O
  have F:H 1=J 1:=jQ g (hΘ w.2) (hΘ E.2) (by
    ext i;simp only[bM,uX,rH];congr 1
    exact uD E.1.1.ne' (rP O i))
  ext i;fin_cases i<;> [exact K;exact F]
 have c1:∀ q∈S,fN (P q)*qX |(B q).toLinearMap.det|=qX (aR (aF g (q 1)) (q 0)):=fun q j=>by
  set l:=aA (q 0) (aF g (q 1));set A:=pX (-aK (aE l));set N:=aR (aF g (q 1)) (q 0);have e6:0<N:=qL j.1.1 ((dZ _).1 j.1.1.le).1
  have hd:(B q).toLinearMap.det=A^2*N:=by
   rw[<-tY,uB];have hX:=(eG l).1;have hH:=(eG l).2.1;have c2:B q (S_ 0) 0=A*qD (l 2):=by simp[B,hX,l,A]
   have c3:B q (S_ 1) 0=N*(A* -qC (l 2)):=by simp[B,hH,l,A,N]
   have c4:B q (S_ 0) 1=A*qC (l 2):=by simp[B,hX,l,A]
   have c5:B q (S_ 1) 1=N*(A*qD (l 2)):=by simp[B,hH,l,A,N]
   simp only[uI,wW,c2,c3,c4,c5];linear_combination A^2*N*sG (l 2)
  have c6:fN (P q)=qX (pX (2*aK (aE l))):=by dsimp[fN,P];rw[R4 (cH l)]
  rw[c6,hd,qU (by have:0<A:=qF _;positivity),
   <-wT (qF _).le]
  congr 1;have:pX (2*aK (aE l))*A^2=1:=by dsimp[A];rw[sq,<-uL,<-rC,<-rC];ring_nf;exact sM
  rw[<-uL,this,yM]
 have b0:rV (aB '' (cV g '' yU R (bM g '' o))):=by
  by_cases Q:o.Nonempty
  · have a2:aB '' (cV g '' yU R (bM g '' o))=P '' S∪{aB g}:=by
     ext p;constructor
     · rintro ⟨_,⟨_,⟨t,U,_,⟨n,F,rfl⟩,rfl⟩,rfl⟩,rfl⟩;rcases yG U.1 with rfl | V
       · exact D1 (by simp[cV,aY,aN.z,gU])
       · exact A8 ⟨![t,n],⟨⟨V,U.2⟩,F⟩,
          by rw[fY g V.le n,bX];rfl⟩
     · rintro (⟨q,j,rfl⟩ | rfl)
       · exact ⟨cV g (q 0•bM g (q 1)),⟨_,⟨q 0,⟨j.1.1.le,j.1.2⟩,_,⟨q 1,j.2,rfl⟩,rfl⟩,rfl⟩,
          by rw[fY g j.1.1.le,bX]⟩
       · obtain ⟨a3,a4⟩:=Q
         exact ⟨g,⟨0,⟨0,⟨tE,Z.le⟩,_,⟨a3,a4,rfl⟩,by simp⟩,
          (kA g).2.1⟩,rfl⟩
    have c7:rV (P '' S):=by
     let eH:(F2->ℝ)≃ₜ{p:F2->ℝ | 0<p 1}:=
      {toFun:=fun u=>⟨bB g u,cH _⟩
       invFun:=fun p=>tP (fE g p.2)
       left_inv:=fun u=>jB g
        (rK (fE g (cH _)))
       right_inv:=fun p=>uQ (rK (fE g p.2))
       continuous_toFun:=E5
        (C_ fun u=>((fL g).1 u).continuousAt) _
       continuous_invFun:=by
        refine C_ fun p=>?_;set u:=tP (fE g p.2);have c8:=rK (fE g p.2);obtain ⟨e,e7,a5,c9,_⟩:=jA g u;rw[c8] at a5;refine ((e.continuousAt_symm a5).comp sL.continuousAt).congr ?_
        filter_upwards [sL.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds a5)] with y X
        exact jB g (by
          change bB g (e.symm y.1)=_
          rw[<-c9 _ (e.map_target X),e.right_inv X,rK (fE g y.2)])}
     let D:(F2->ℝ)->ℝ:=fun u=>if bL u<0 then bL u+2*qZ else bL u;have d0:vI D:=by have a6:vI bL:=CV.comp ((F0.comp (qY 0)).add ((F0.comp (qY 1)).mul qB)).measurable;exact Measurable.ite (V1.preimage a6) (a6.add_const _) a6
     have d1:∀{r n:ℝ},0<r->n∈Ico (0:ℝ) (2*qZ)->D (r• ![qD n,qC n])=n:=fun{r n} K F=>by
      set u:F2->ℝ:=r• ![qD n,qC n];obtain ⟨k,hk⟩:=(iM g K.le n).2.1 K;have d2:=DJ ((u 0:C)+(u 1:C)*qW);have d3:=FJ ((u 0:C)+(u 1:C)*qW);change -qZ<bL u at d2;change bL u<=qZ at d3;have e8:=K5;dsimp[D];split_ifs with hlt
      · have d4:k= -1:=by
         have w:((k:ℝ))<0:=by nlinarith[F.1]
         have E:(-2:ℝ)<(k:ℝ):=by nlinarith[F.2]
         have i1:k<0:=by exact_mod_cast w
         have i2:-2<k:=by exact_mod_cast E
         omega
        rw[hk,d4];push_cast;ring
      · push Not at hlt
        have d5:k=0:=by
         have w:(k:ℝ)<1:=by nlinarith[F.1]
         have E:(-1:ℝ)<(k:ℝ):=by nlinarith[F.2]
         have i1:k<1:=by exact_mod_cast w
         have i2:-1<k:=by exact_mod_cast E
         omega
        rw[hk,d5];simp
     let T:Set (F2->ℝ):={u | aY u∈Ioc (0:ℝ) R/\D u∈o};have d6:rV T:=(xJ.preimage (P4.comp (((qY 0).pow 2).add ((qY 1).pow 2))).measurable).inter (a0.preimage d0)
     have d7:P '' S=JQ '' (eH '' T):=by
      ext p;constructor
      · rintro ⟨q,j,rfl⟩
        refine ⟨⟨P q,cH _⟩,⟨q 0• ![qD (q 1),qC (q 1)],
         ⟨by rw[(iM g j.1.1.le (q 1)).1];exact j.1,
             by rw[d1 j.1.1 (hΘ j.2)];exact j.2⟩,
         uQ (gW g j.1.1.le (q 1))⟩,rfl⟩
      · rintro ⟨_,⟨u,O,rfl⟩,rfl⟩;obtain ⟨hc,hs⟩:=gV u
        have d8:u=aY u• ![qD (D u),qC (D u)]:=by
         have b1:qD (D u)=qD (bL u)/\qC (D u)=qC (bL u):=by dsimp[D];split_ifs<;>simp[EF,EG]
         ext i;fin_cases i<;>simp[b1.1,b1.2,hc,hs]
        exact ⟨![aY u,D u],O,by
         change aE (aA (aY u) (aF g (D u)))=bB g u
         conv_rhs=>rw[d8]
         exact (gW g O.1.1.le (D u)).symm⟩
     rw[d7];exact V6 aB.open_target.measurableSet|>.measurableSet_image.mpr (eH.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr d6)
    rw[a2];exact c7.union (measurableSet_singleton _)
  · rw[X8.mp Q];simp[yU]
 have d9:rV (cV g '' yU R (bM g '' o)):=(gN.measurableSet_image).mp b0
 have e0:cR (cV g '' yU R (bM g '' o))=∫⁻ y in P '' S,fN y∂qP:=by
  dsimp[cR];rw[EE _ dY.injective (fun _ h=>gN.measurableSet_image.mpr h) _ d9,withDensity_apply _ b0]
  by_cases Q:o.Nonempty
  · have a2:aB '' (cV g '' yU R (bM g '' o))=P '' S∪{aB g}:=by
     ext p;constructor
     · rintro ⟨_,⟨_,⟨t,U,_,⟨n,F,rfl⟩,rfl⟩,rfl⟩,rfl⟩;rcases yG U.1 with rfl | V
       · exact D1 (by simp[cV,aY,aN.z,gU])
       · exact A8 ⟨![t,n],⟨⟨V,U.2⟩,F⟩,
          by rw[fY g V.le n,bX];rfl⟩
     · rintro (⟨q,j,rfl⟩ | rfl)
       · exact ⟨cV g (q 0•bM g (q 1)),⟨_,⟨q 0,⟨j.1.1.le,j.1.2⟩,_,⟨q 1,j.2,rfl⟩,rfl⟩,rfl⟩,
          by rw[fY g j.1.1.le,bX]⟩
       · obtain ⟨a3,a4⟩:=Q
         exact ⟨g,⟨0,⟨0,⟨tE,Z.le⟩,_,⟨a3,a4,rfl⟩,by simp⟩,
          (kA g).2.1⟩,rfl⟩
    have h0:qP ({aB g}:Set (F2->ℝ))=0:=GG _;let U1:Set (F2->ℝ):=(P '' S)∪{aB g}
    have e1:(P '' S:Set (F2->ℝ)) =ᵐ[qP] U1:=Filter.eventuallyEq_set.mpr (by
       filter_upwards [R0.mpr h0] with y X
       have e3:y≠aB g:=fun h=>X (Set.mem_singleton_iff.mpr h)
       simp[U1,e3])
    rw[a2,HW e1.symm]
  · have w:o=∅:=X8.mp Q;have E:S=∅:=by ext q;simp[S,w]
    simp[w,E,yU]
 rw[e0,rY qP a9 (fun q _=>(b4 q).hasFDerivWithinAt) b8,
  yN a9 fun q j=>by rw[tO,c1 q j]]
 let L:ℝ×ℝ≃ᵐ(F2->ℝ):=
  {toFun:=fun p=>![p.1,p.2]
   invFun:=fun q=>(q 0,q 1)
   left_inv:=fun⟨_,_⟩=>rfl
   right_inv:=fun q=>by ext i;fin_cases i<;>rfl
   measurable_toFun:=zO _ fun i=>by fin_cases i<;> [exact BA;exact DV]
   measurable_invFun:=(vO 0).prodMk (vO 1)}
 have e4:zU L (qP.prod qP) qP:=by
  have w:=(N5 fun _=>ℝ).symm
  have a7:(⇑L:ℝ×ℝ->F2->ℝ)=⇑ (BS fun _=>ℝ).symm:=by ext ⟨a,b⟩ i;fin_cases i<;>rfl
  rwa[<-a7] at w
 have e5:L ⁻¹' S=Ioc (0:ℝ) R×ˢo:=by ext ⟨r,n⟩;simp[L,S]
 rw[<-(e4.restrict_preimage_emb L.measurableEmbedding S).lintegral_comp_emb L.measurableEmbedding (fun q=>qX (aR (aF g (q 1)) (q 0))),e5,<-vL];have b2:∀ z:ℝ×ℝ,L z 0=z.1/\L z 1=z.2:=fun _=>⟨rfl,rfl⟩;simp only[(fun z=>(b2 z).1),(fun z=>(b2 z).2)]
 rw[FG _ ((show vI fun p:ℝ×ℝ=>qX (aR (aF g p.2) p.1) by
  refine F5.comp ?_
  have a8:qJ (fun p:ℝ×ℝ=>aR (aF g p.1) p.2):=by
   have W:qJ (fun p:ℝ×ℝ=>aF g p.1):=wV fun i=>by fin_cases i<;> [exact qB;exact qB;exact zT]
   have Y:qJ (fun p:ℝ×ℝ=>aA p.2 (aF g p.1)):=aN.c.continuous.comp (xF.prodMk W)
   have b3:qJ (fun p:ℝ×ℝ=>qA ℝ (aA p.2) (aF g p.1) (aP (aF g p.1))):=by
    let G:ℝ×E3->E3:=fun z=>aA z.1 z.2
    have a7:∀ p:ℝ×ℝ,qA ℝ (aA p.2) (aF g p.1) (aP (aF g p.1))=qA ℝ G (p.2,aF g p.1) (0,![0,0,1]):=fun p=>by
     have w:=((aN.c.differentiable (by simp)
      (p.2,aF g p.1)).hasFDerivAt.comp (aF g p.1)
      ((uF p.2 _).prodMk (uP _))).fderiv
     exact rP (sE vE w) ![0,0,1]
    simp only[a7];exact ((aN.c.continuous_fderiv tM).comp (xF.prodMk W)).clm_apply qB
   dsimp only[aR,aV,rW,rM];exact (sC.comp (eL.continuous.comp Y)).mul (((((qY 0).comp b3).div (sC.comp ((qY (1:F3)).comp Y)) (fun _=>(qF _).ne')).neg.mul (Z7.comp ((qY 2).comp Y))).add (((qY (1:F3)).comp b3).mul (Z6.comp ((qY 2).comp Y))))
  exact (a8.comp continuous_swap).measurable).aemeasurable)]
 refine yN a0 fun n _=>?_;have a8:qJ (aR (aF g n)):=C_ fun r=>((eZ _).2.2.2.1 r).continuousAt;rw[wB Z.le];exact (wH (a8.continuousOn.integrableOn_Icc.mono_set Z8) (sN xJ fun r K=>qE K.1.le ((dZ _).1 K.1.le).1)).symm
def bA (x y:H2):R:=aY (tP (fE x (p:=aB y) y.2))
lemma mF (x y:H2) (u:E2) (a:bB x u=aB y):bA x y=aY u:=by dsimp[bA];rw[jB x ((rK (fE x (p:=aB y) y.2)).trans a.symm)]
lemma lB (x:H2) {r:R} (b:0<=r) (a:R):bA x (aS (aA r (aF x a)))=r:=by
 rw[mF x _ (r• ![qD a,qC a])
  (by rw[gW x b a,bX]),(iM x b a).1]
lemma gZ (x y:H2):∃ a:R,aS (aA (bA x y) (aF x a))=y:=by set u:=tP (fE x (p:=aB y) y.2);have b:bB x u=aB y:=rK (fE x (p:=aB y) y.2);exact ⟨bL u,dY.injective (by rw[bX];exact b)⟩
lemma fZ (x y:H2):0<=bA x y:=fJ _
lemma lC (x:H2):bA x x=0:=by simpa[aN.z,gU] using lB x tE 0
lemma kC (x y:H2) {c c':R->E2} {a b:R} (d:a<=b) (hc':tG c' (Icc a b)) (hcd:∀ s∈Icc a b,K4 c (c' s) (Icc a b) s) (hpos:∀ s∈Icc a b,0<c s 1) (hca:c a=aB x) (e:c b=aB y):bA x y<=∫ s in a..b,rT (bE (c s) (c' s) (c' s)):=by
 obtain ⟨f,_,_,g,h⟩:=lA x 0 d hc' hcd hpos
  (by simp[bB,aY,aN.z,fQ,hca])
 rw[mF x y (f b) (by rw[g b (wO.mpr d),e])];simpa using h
lemma lD (w:E3) {t:R} (g:0<=t):bA (aS w) (aS (aA t w))<=t:=by
 let c:R->E2:=fun s=>aE (aA s w);let a:R->E2:=fun s=>bJ (aA s w) (aG (aA s w));have h:∀ s,qH c (a s) s:=fun s=>tV (f:=fun r=>aA r w) s (gY (aA s w)) (aN.d s w)
 have j:qJ a:=by
  have b:qJ (fun s=>aA s w):=C_ fun s=>(aN.d s w).continuousAt;have e:qJ (fun s=>aG (aA s w)):=eM.continuous.comp b;refine wV fun i=>?_;fin_cases i
  · exact ((qY (0:F3)).comp e).congr fun s=>by simp[a,bJ]
  · exact ((sC.comp ((qY (1:F3)).comp b)).mul
     ((qY (1:F3)).comp e)).congr fun s=>by simp[a,bJ,tO]
 have k:∀ s,rT (bE (c s) (a s) (a s))=1:=fun s=>by
  dsimp[c,a];rw[(eG (aA s w)).2.2.2]
  have l:=eV (w:=aA s w)
   (by simp:aG (aA s w)=(1:R)•aG (aA s w)+
       (0:R)•aQ (aA s w)+(0:R)•aP (aA s w))
  rw[l];simp
 refine qE (kC (aS w) (aS (aA t w)) g j.continuousOn (fun s _=>(h s).hasDerivWithinAt) (fun s _=>cH _)
  (by simp[c,aN.z,bX]) (by simp[c,bX])) ?_
 simp[k]
lemma hJ (x y:H2):bA x y=bA y x:=by
 suffices ∀ a b:H2,bA b a<=bA a b from K9 (this y x) (this x y)
 intro a b;obtain ⟨d,e⟩:=gZ a b;set r:=bA a b;set c:=bS (aA r (aF a d))
 have f:aS c=b:=by
  rw[<-e];exact dY.injective
   (by rw[bX,bX];ext i;fin_cases i<;>rfl)
 have g:aS (aA r c)=a:=by
  have h:aA r c=bS (aF a d):=by dsimp only[c];rw[jW,<-aN.a,E0,aN.z]
  rw[h];exact dY.injective
   (by rw[bX];change _=(![a.1.re,a.1.im]:E2);ext i;fin_cases i<;>simp[bS,aE,aF,vJ a.2])
 have j:=lD c (fZ a b);rwa[f,g] at j
lemma iO (x y z:H2):bA x z<=bA x y+bA y z:=by
 obtain ⟨m,V⟩:=gZ x y;obtain ⟨n,W⟩:=gZ y z;set g:=bA x y;set j:=bA y z;let a:R->R:=fun u=>3*u^2-2*u^3;let b:R->R:=fun u=>6*u*(1-u)
 have F:∀ u,qH a (b u) u:=fun u=>((((rZ u).pow 2).const_mul 3).sub (((rZ u).pow 3).const_mul 2)).congr_deriv
   (by dsimp[b];ring)
 have J:∀ u∈Icc (0:R) 1,0<=b u:=fun u e=>by dsimp[b];nlinarith[e.1,e.2]
 let v:R->E2:=fun u=>aE (aA (g*a u) (aF x m));let A:R->E2:=fun u=>aE (aA (j*a (u-1)) (aF y n));let c:R->E2:=fun u=>if u<=1 then v u else A u;let o:R->E2:=fun u=>(g*b u)•bJ (aA (g*a u) (aF x m)) (aG (aA (g*a u) (aF x m)))
 let p:R->E2:=fun u=>(j*b (u-1))•bJ (aA (j*a (u-1)) (aF y n))
   (aG (aA (j*a (u-1)) (aF y n)))
 let k:R->E2:=fun u=>if u<=1 then o u else p u;have K:∀ u,qH v (o u) u:=fun u=>by have E:qH (fun s=>g*a s) (g*b u) u:=(F u).const_mul g;have X:qH (fun s=>aA (g*a s) (aF x m)) ((g*b u)•aG (aA (g*a u) (aF x m))) u:=GV (g₁:=fun r=>aA r (aF x m)) u (aN.d (g*a u) (aF x m)) E;exact ((gY _).comp_hasDerivAt u X).congr_deriv (by simp[o])
 have L:∀ u,qH A (p u) u:=fun u=>by
  have Y:qH (fun s:R=>s-1) 1 u:=(rZ u).sub_const 1
  have E:qH (fun s=>j*a (s-1)) (j*b (u-1)) u:=
   (((S0 (h₂:=a) u (F (u-1)) Y).const_mul j).congr_deriv (by ring))
  have Z:qH (fun s=>aA (j*a (s-1)) (aF y n)) ((j*b (u-1))•aG (aA (j*a (u-1)) (aF y n))) u:=GV (g₁:=fun r=>aA r (aF y n)) u (aN.d (j*a (u-1)) (aF y n)) E;exact ((gY _).comp_hasDerivAt u Z).congr_deriv (by simp[p])
 have N:v 1=aB y:=by dsimp[v,a];norm_num;rw[<-bX,V]
 have O:A 1=aB y:=by dsimp[A,a];norm_num;rw[aN.z,fQ]
 have P:qJ o:=by
  have t:qJ (fun u=>aA (g*a u) (aF x m)):=aN.c.continuous.comp
    ((qB.mul (by dsimp[a];fun_prop)).prodMk qB)
  have G:qJ fun u:R=>g*b u:=by dsimp[b];fun_prop
  have H:qJ fun u:R=>bJ (aA (g*a u) (aF x m)) (aG (aA (g*a u) (aF x m))):=wV fun i=>by
    fin_cases i
    · exact ((qY (0:F3)).comp (eM.continuous.comp t)).congr fun s=>by simp[bJ]
    · exact ((sC.comp ((qY (1:F3)).comp t)).mul
       ((qY (1:F3)).comp (eM.continuous.comp t))).congr fun s=>by simp[bJ,tO]
  exact G.smul H
 have Q:qJ p:=by
  have t:qJ (fun u=>aA (j*a (u-1)) (aF y n)):=aN.c.continuous.comp
    ((qB.mul (by dsimp[a];fun_prop)).prodMk qB)
  have G:qJ fun u:R=>j*b (u-1):=by dsimp[b];fun_prop
  have H:qJ fun u:R=>bJ (aA (j*a (u-1)) (aF y n)) (aG (aA (j*a (u-1)) (aF y n))):=wV fun i=>by
    fin_cases i
    · exact ((qY (0:F3)).comp (eM.continuous.comp t)).congr fun s=>by simp[bJ]
    · exact ((sC.comp ((qY (1:F3)).comp t)).mul
       ((qY (1:F3)).comp (eM.continuous.comp t))).congr fun s=>by simp[bJ,tO]
  exact G.smul H
 have a0:tG k (Icc 0 2):=by
  intro u e;rcases lt_trichotomy u 1 with B | rfl | D
  · exact P.continuousAt.continuousWithinAt.congr_of_eventuallyEq
     (by filter_upwards [T2 (AH B)] with r (l:r<1);simp[k,l.le])
     (by simp[k,B.le])
  · rw[show Icc (0:R) 2=Icc 0 1∪Icc 1 2 from (Y5 tI FD).symm,continuousWithinAt_union]
    refine ⟨P.continuousWithinAt.congr (fun r l=>by simp[k,l.2]) (by simp[k]),
     Q.continuousWithinAt.congr (fun r l=>by
      dsimp[k];split_ifs with h
      · rw[show r=1 by linarith[l.1]];simp[o,p,b]
      · rfl) (by simp[k,o,p,b])⟩
  · exact Q.continuousAt.continuousWithinAt.congr_of_eventuallyEq
     (by filter_upwards [T2 (Ioi_mem_nhds D)] with r (l:1<r)
         simp[k,Z1.mpr l])
     (by simp[k,Z1.mpr D])
 have a1:∀ u∈Icc (0:R) 2,K4 c (k u) (Icc 0 2) u:=fun u _=>by
  rcases lt_trichotomy u 1 with B | rfl | D
  · exact (K u).hasDerivWithinAt.congr_of_eventuallyEq
     (by filter_upwards [T2 (AH B)] with r (l:r<1);simp[c,l.le])
     (by simp[c,B.le])|>.congr_deriv (by simp[k,B.le])
  · rw[show Icc (0:R) 2=Icc 0 1∪Icc 1 2 from (Y5 tI FD).symm]
    have E:K4 c 0 (Icc 0 1) 1:=
     ((K 1).hasDerivWithinAt.congr (fun r l=>by simp[c,l.2]) (by simp[c])).congr_deriv
      (by simp[o,b])
    have h2:K4 c 0 (Icc 1 2) 1:=((L 1).hasDerivWithinAt.congr (fun r l=>by
      dsimp[c];split_ifs with h
      · rw[show r=1 by linarith[l.1],N,O]
      · rfl) (by simp[c,N,O])).congr_deriv (by simp[p,b])
    simpa[k,o,b] using E.union h2
  · exact (L u).hasDerivWithinAt.congr_of_eventuallyEq
     (by filter_upwards [T2 (Ioi_mem_nhds D)] with r (l:1<r)
         simp[c,Z1.mpr l])
     (by simp[c,Z1.mpr D])|>.congr_deriv (by simp[k,Z1.mpr D])
 have S:∀ w:E3,∀ s:R,0<=s->rT (bE (aE w) (s•bJ w (aG w)) (s•bJ w (aG w)))=s:=fun w s hs=>by
   rw[show s•bJ w (aG w)=bJ w (s•aG w) from (vD _ _ _).symm,(eG w).2.2.2]
   have a2:=eV (w:=w)
    (by simp:s•aG w=s•aG w+(0:R)•aQ w+(0:R)•aP w)
   rw[a2];simp[Q4 hs]
 refine qE (kC x z (by norm_num:(0:R)<=2) a0 a1
  (fun u _=>by dsimp[c];split_ifs<;>exact cH _)
  (by simp[c,v,a,aN.z,fQ])
  (by dsimp[c,A,a];norm_num;rw[<-bX,W])) ?_
 let q:R->R:=fun u=>rT (bE (c u) (k u) (k u));have T:∀ u∈Icc (0:R) 1,q u=g*b u:=fun u e=>by simp only[q,c,k,e.2,↓reduceIte,v,o];exact S _ _ (uN (fZ x y) (J u e))
 have U:∀ u∈Ioc (1:R) 2,q u=j*b (u-1):=fun u e=>by simp only[q,c,k,Z1.mpr e.1,↓reduceIte,A,p];exact S _ _ (uN (fZ y z) (J (u-1) ⟨by linarith[e.1],by linarith[e.2]⟩))
 have a3:∫ u in (0:R)..1,q u=g:=by
  rw[tB fun u e=>
   T u (by rwa[L9 tI] at e),
   rS,
   qM (fun u _=>F u)
    ((by dsimp[b];fun_prop:qJ b).intervalIntegrable _ _)]
  dsimp[a];ring
 have a4:∫ u in (1:R)..2,q u=j:=by
  rw[EW (ae_of_all _ fun u e=>
   U u (by rwa[DC FD] at e)),
   rS,
   qM
    (f:=fun u=>a (u-1))
    (fun u _=>(S0 (h₂:=a) u (F (u-1)) ((rZ u).sub_const 1)).congr_deriv (uW _))
    ((by dsimp[b];fun_prop:qJ fun u=>b (u-1)).intervalIntegrable (μ:=qP) 1 2)]
  dsimp[a];ring
 have a5:sZ q qP 0 1:=
  ((by dsimp[b];fun_prop:qJ fun u=>g*b u).intervalIntegrable _ _).congr
   fun u e=>(T u (by rw[DC tI] at e;exact ⟨e.1.le,e.2⟩)).symm
 have a6:sZ q qP 1 2:=
  ((by dsimp[b];fun_prop:qJ fun u=>j*b (u-1)).intervalIntegrable _ _).congr
   fun u e=>(U u (by rwa[DC FD] at e)).symm
 rw[<-rX a5 a6,a3,a4]
lemma mG (γ:aU) (x y:H2):bA (aC γ x) (aC γ y)=bA x y:=by
 suffices ∀(c:aU) (a b:H2),bA (aC c a) (aC c b)<=bA a b from
  K9 (this γ x y) (by
    have h:=this γ⁻¹ (aC γ x) (aC γ y)
    rwa[<-dK,<-dK,inv_mul_cancel,dH,dH] at h)
 intro c a b;obtain ⟨d,e⟩:=gZ a b
 have f:aS (bD c (aF a d))=aC c a:=dY.injective (by
    rw[bX];ext i;fin_cases i
    · change (aC c (aS (aF a d))).1.re=(aC c a).1.re;rw[gU]
    · change pX (rG (aC c (aS (aF a d))).1.im)=(aC c a).1.im
      rw[gU];exact vJ (aC c a).2)
 have g:aS (aA (bA a b) (bD c (aF a d)))=aC c b:=by
  rw[lZ];refine dY.injective ?_;rw[bX];ext i;fin_cases i
  · change (aC c (aS (aA (bA a b) (aF a d)))).1.re=(aC c b).1.re;rw[e]
  · change pX (rG (aC c (aS (aA (bA a b) (aF a d)))).1.im)=(aC c b).1.im;rw[e];exact vJ (aC c b).2
 simpa[f,g] using lD (bD c (aF a d)) (fZ a b)
lemma hO (a:H2) {R:ℝ} (_:0<R):cV a '' yU R (A9 gX () a)={y:H2 | bA a y<=R}:=by
 ext y;constructor
 · rintro ⟨_,⟨t,c,v,d,rfl⟩,rfl⟩;obtain ⟨b,_,rfl⟩:=iW a d;rw[fY a c.1 b];change bA a _<=R;rw[lB a c.1 b];exact c.2
 · intro (hy:bA a y<=R);obtain ⟨b,e⟩:=gZ a y
   exact ⟨bA a y•bM a b,⟨bA a y,⟨fZ a y,hy⟩,bM a b,gO a b,rfl⟩,
    by rw[fY a (fZ a y) b,e]⟩
lemma mH (a:H2):A9 gX () a=bM a '' Ico (0:R) (2*qZ):=by
 ext v;refine ⟨fun c=>by obtain ⟨b,d,rfl⟩:=iW a c;exact ⟨b,d,rfl⟩,
  by rintro ⟨b,_,rfl⟩;exact gO a b⟩
lemma lE (γ:aU) {E:Set H2} (e:rV E):cR (aC γ '' E)=cR E:=by
 have n:rV (aC γ '' E):=by
  let o:H2≃ₜH2:=
   {toFun:=aC γ,invFun:=aC γ⁻¹
    left_inv:=fun z=>by rw[<-dK,inv_mul_cancel,dH]
    right_inv:=fun z=>by rw[<-dK,mul_inv_cancel,dH]
    continuous_toFun:=fM γ,continuous_invFun:=fM γ⁻¹}
  exact o.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr e
 rw[jP () (aC γ '' E) n (HF _),jP () E e (HF _)];let F:E2->E2:=aB∘aC γ∘B_
 have q:aB '' (aC γ '' E)=F '' (aB '' E):=by
  ext p;constructor
  · rintro ⟨_,⟨z,f,rfl⟩,rfl⟩;exact ⟨aB z,⟨z,f,rfl⟩,by simp[F,aB.left_inv trivial]⟩
  · rintro ⟨_,⟨z,f,rfl⟩,rfl⟩;exact ⟨aC γ z,⟨z,f,rfl⟩,by simp[F,aB.left_inv trivial]⟩
 have l:rV (aB '' E):=gN.measurableSet_image.mpr e;have d:∀ p∈aB '' E,0<p 1:=by rintro _ ⟨z,_,rfl⟩;exact z.2
 have r:EK F (aB '' E):=fun g s h t u=>by have v:aB (B_ g)=g:=aB.right_inv (d g s);have w:=aB.right_inv (d h t);have x:=dY.injective u;have:=sE (aC γ⁻¹) x;dsimp[BT] at this;rw[<-dK,<-dK,inv_mul_cancel,dH,dH] at this;rw[<-v,<-w,this]
 have A:∀ p∈aB '' E,O4 F (qA R F p) (aB '' E) p:=fun p j=>by have B:=(gI γ).contDiffAt (aB.open_target.mem_nhds (d p j));exact (B.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
 change ∫⁻ y in aB '' (aC γ '' E),_=∫⁻ y in aB '' E,_;rw[q,rY qP l A r];refine yN l fun p j=>?_;have c:0<p 1:=d p j;let z:H2:=⟨(p 0:C)+(p 1:C)*qW,by simp[c]⟩;have k:B_ p=z:=by apply uQ;change (p 0:C)+((if 0<p 1 then p 1 else 1:R):C)*qW=_;simp only[R4 c,z]
 obtain ⟨L,D,G,H⟩:=gJ γ c
 have J:|(qA R F p).toLinearMap.det|=((F p) 1/p 1)^2:=by
  rw[show qA R F p=L from D.fderiv,<-tY,uB];simp only[G,uI,wW,A2,rM,rW,tX,L0,tM,↓reduceIte,uW,vS,tZ,wK,xE,FS];have K:(F p) 1=(aC γ z).1.im:=by change (aB (aC γ (B_ p))) 1=_;rw[k];rfl
  rw[show ∀ a b:R,a*a- -b*b=a^2+b^2 by intros;ring,H,
   tL (rD _),K]
 have m:0<(F p) 1:=by simp only[F,wX,k];exact (aC γ z).2
 rw[J,iV gX () rfl (F p),iV gX () rfl p,fV m,fV c,<-wT (rD _)];congr 1
 have N:aM (F p)=aM p:=by
  have O:aB z=p:=by change (![z.1.re,z.1.im]:E2)=p;ext i;fin_cases i<;>simp[z]
  simpa only[F,wX,k,O] using cT.2.1 γ z
 rw[N];field_simp[m.ne',c.ne']
lemma jC (x:H2) (R:ℝ):rV {y:H2 | bA x y<=R}:=by
 rcases ID R 0 with d | d
 · rcases lt_or_eq_of_le d with l | rfl
   · convert KC
     ext y;simp[Z1.mpr (qL l (fZ x y))]
   · convert measurableSet_singleton x
     ext y;change bA x y<=0↔y=x;refine ⟨fun h=>?_,fun h=>by subst h;rw[lC]⟩;have m:=K9 h (fZ x y);obtain ⟨b,e⟩:=gZ x y;rw[m,aN.z,gU] at e;exact e.symm
 · rw[<-hO x d,mH]
   have n:yU R (bM x '' Ico (0:ℝ) (2*qZ))={v:F2->ℝ | aY v<=pX (-aK (aB x))*R}:=by
    set c:=pX (-aK (aB x));have a:0<c:=qF _;ext v;constructor
    · rintro ⟨t,f,_,⟨b,_,rfl⟩,rfl⟩;change rT _<=_;simp only[bM,uX,rH,rM,rW]
      rw[show (t*(c*qD b))^2+(t*(c*qC b))^2=
       (c*t)^2*(qD b^2+qC b^2) by ring,
       sG,uW,Q4 (uN a.le f.1)]
      exact qG f.2 a.le
    · intro (j:aY v<=c*R)
      by_cases g:v=0
      · subst g;exact ⟨0,⟨tE,d.le⟩,bM x 0,⟨0,⟨tE,by positivity⟩,rfl⟩,by simp⟩
      set t:=aY v/c
      have f:t∈Icc (0:ℝ) R:=
       ⟨S7 (fJ v) a.le,(wN a).mpr (by linarith)⟩
      obtain ⟨b,e,o⟩:=iW x (v:=t⁻¹ •v) (by
        have u:0<t:=E7 (fK g) a;change bE (aB x) (t⁻¹ •v) (t⁻¹ •v)=1;simp only[bE,uX,rH]
        have p:v 0^2+v 1^2=aY v^2:=
         (wP (by positivity)).symm
        have q:pX (2*aK (aB x))*c^2=1:=by dsimp[c];rw[sq,<-uL,<-rC,<-rC];ring_nf;exact sM
        have k:aY v≠0:=(fK g).ne';have r:v 0*v 0+v 1*v 1=aY v^2:=by linarith[p]
        calc
         pX (2*aK (aB x))*(t⁻¹*v 0*(t⁻¹*v 0)+t⁻¹*v 1*(t⁻¹*v 1))
         = pX (2*aK (aB x))*(t⁻¹^2*(v 0*v 0+v 1*v 1)):=by ring
         _=pX (2*aK (aB x))*c^2*(aY v^2/aY v^2):=by rw[r];dsimp[t];field_simp[k,a.ne']
         _=1:=by rw[q,div_self (JT 2 k),uW])
      exact ⟨t,f,bM x b,⟨b,e,rfl⟩,by rw[o,smul_inv_smul₀ (E7 (fK g) a).ne']⟩
   rw[n];have s:CO {v:F2->ℝ | aY v<=pX (-aK (aB x))*R}:=DW (P4.comp (((qY 0).pow 2).add ((qY 1).pow 2))) qB
   have a:Q6 {v:F2->ℝ | aY v<=pX (-aK (aB x))*R}:=Metric.isCompact_of_isClosed_isBounded s (Metric.isBounded_iff_subset_closedBall 0|>.mpr ⟨pX (-aK (aB x))*R,fun v (j:aY v<=_)=>by
      rw[tC,wG];refine (vR (by positivity)).mpr fun i=>?_;rw[qI];refine qE (M3 ?_ (fJ v)) j;dsimp[aY];rw[wP (by positivity)]
      fin_cases i<;>simp only[wM,yR,tX]<;>
       linarith[rD (v 0),rD (v 1)]⟩)
   exact (a.image (kA x).1).isClosed.measurableSet
lemma eN (x:H2) {R:ℝ} (d:0<R):
 let v:=cR {y:H2 | bA x y<=R}
 v≠0/\v≠⊤/\
 2*qZ*((sO ((19/20)*R)-1)/((19/20)^2))<=v.toReal/\
 v.toReal<=2*qZ*((sO ((21/20)*R)-1)/((21/20)^2)):=by
 intro v;have g:v=∫⁻ b in Ico (0:ℝ) (2*qZ),qX (∫ r in (0:ℝ)..R,aR (aF x b) r)∂qP:=by dsimp[v];rw[<-hO x d,mH,kB x d wF Subset.rfl]
 have h:∀ a:ℝ,0<a->∫ r in (0:ℝ)..R,rL (a*r)/a=(sO (a*R)-1)/a^2:=fun a o=>by
  have p:∀ r:ℝ,qH (fun s=>sO (a*s)/a^2) (rL (a*r)/a) r:=fun r=>(((C0 (a*r)).comp r ((rZ r).const_mul a)).div_const (a^2)).congr_deriv
    (by field_simp[o.ne'])
  rw[qM (fun r _=>p r)
   ((by fun_prop:qJ fun r=>rL (a*r)/a).intervalIntegrable _ _)]
  simp[sub_div]
 set lo:=(sO ((19/20)*R)-1)/((19/20)^2);set hi:=(sO ((21/20)*R)-1)/((21/20)^2);have e:0<lo:=by dsimp[lo];refine E7 ?_ (by norm_num);have:1<sO ((19/20)*R):=Real.one_lt_cosh.mpr (by positivity);linarith
 have c:∀ b:ℝ,lo<=∫ r in (0:ℝ)..R,aR (aF x b) r/\(∫ r in (0:ℝ)..R,aR (aF x b) r)<=hi:=fun b=>by
  have i:qJ (aR (aF x b)):=C_ fun r=>((eZ _).2.2.2.1 r).continuousAt;refine ⟨?_,?_⟩
  · dsimp[lo];rw[<-h (19/20) (by norm_num)]
    exact rJ d.le
     ((by fun_prop:qJ fun r=>rL ((19/20)*r)/(19/20)).intervalIntegrable _ _)
     (i.intervalIntegrable _ _) fun r f=>((dZ _).1 f.1).2.2.1
  · dsimp[hi];rw[<-h (21/20) (by norm_num)]
    exact rJ d.le (i.intervalIntegrable _ _)
     ((by fun_prop:qJ fun r=>rL ((21/20)*r)/(21/20)).intervalIntegrable _ _)
     fun r f=>((dZ _).1 f.1).2.2.2
 have j:qP (Ico (0:ℝ) (2*qZ))=qX (2*qZ):=by rw[S1,tZ]
 have k:qX (2*qZ*lo)<=v:=by
  rw[g]
  calc
   qX (2*qZ*lo)
   = qX lo*qP (Ico (0:ℝ) (2*qZ)):=by rw[j,<-wT e.le,tO]
   _=∫⁻ _ in Ico (0:ℝ) (2*qZ),qX lo∂qP:=
    (M4 _ _).symm
   _<=_:=E1 wF fun b _=>xQ (c b).1
 have l:v<=qX (2*qZ*hi):=by
  have m:=qE e.le (qE (c 0).1 (c 0).2);rw[g]
  calc
   _<=∫⁻ _ in Ico (0:ℝ) (2*qZ),qX hi∂qP:=
    E1 wF fun b _=>xQ (c b).2
   _=qX hi*qP (Ico (0:ℝ) (2*qZ)):=M4 _ _
   _=qX (2*qZ*hi):=by rw[j,<-wT m,tO]
 have q:v≠0:=JW (qL (EX.mpr (by positivity)) k);have n:v≠⊤:=ne_of_lt (qV l W0);refine ⟨q,n,?_,?_⟩
 · simpa[xS (by positivity:0<=2*qZ*lo)] using
    wZ n k
 · have m:0<=hi:=qE e.le (qE (c 0).1 (c 0).2)
   simpa[xS (by positivity:0<=2*qZ*hi)] using
    wZ E6 l
lemma mI {z:H2} {e:R} (u:0<e) (f:aL z aD<=e):bA aD z<=4*(2*e+2)^2:=by
 set Q:R:=2*e;have k:0<Q:=by positivity
 have v:z.1.re^2+(z.1.im-1)^2<=Q*z.1.im:=by
  have l:(z.1.re^2+(z.1.im-1)^2)/(2*z.1.im)<=e:=by dsimp[aL,aD] at f;rw[tR] at f;simp only[zC,zD,vP,vC,tZ,uW,<-sq] at f;exact f
  have:=(wN (J2 two_pos z.2)).mp l;dsimp[Q];linarith
 have w:1/(Q+2)<=z.1.im:=by rw[wN (by positivity)];nlinarith[rD z.1.re,rD z.1.im]
 have x:|z.1.re|+|z.1.im-1|<=2*(Q+2):=by
  have m:z.1.im<=Q+2:=by nlinarith[rD z.1.re]
  refine le_of_sq_le_sq ?_ (by positivity);nlinarith[rD (|z.1.re|-|z.1.im-1|),U5 z.1.re,U5 (z.1.im-1),qG m k.le]
 set a:=aB aD;set b:=aB z;let c:R->E2:=fun s=>(1-s)•a+s•b;have g:∀ s∈Icc (0:R) 1,1/(Q+2)<=c s 1:=fun s d=>by change 1/(Q+2)<=(1-s)*1+s*z.1.im;have j:1/(Q+2)<=1:=(P8 (by positivity)).mpr (by linarith);nlinarith[d.1,d.2]
 refine qE (kC aD z tI (c:=c) (c':=fun _=>b-a) xO (fun s _=>(yH.mpr (P7.mpr fun i=>(((((B1 s (1:R)).sub (rZ s)).mul_const (a i)).add
    ((rZ s).mul_const (b i))).congr_deriv (by simp;ring)).hasFDerivAt)).hasDerivWithinAt)
  (fun s d=>qL (by positivity) (g s d)) (by simp[c,a]) (by simp[c,b])) ?_
 have n:∀ s∈Icc (0:R) 1,rT (bE (c s) (b-a) (b-a))<=4*(Q+2)^2:=fun s d=>by
  have h:0<c s 1:=qL (by positivity) (g s d);refine GR.mpr ⟨by positivity,?_⟩;dsimp[bE];rw[fV h]
  have o:pX (2*aM (c s))<=4:=by
   have y:=(uG.mp (cT.2.2.1 (c s) h)).2
   have j:pX (2*aM (c s))<=pX (1/2:R):=
    sI.mpr (by linarith)
   have A:=uU (-(1/2:R));have B:pX (1/2:R)*pX (-(1/2:R))=1:=by rw[<-rC,vT,sM]
   nlinarith[qF (1/2:R)]
  have p:1/(c s 1)^2<=(Q+2)^2:=by
   rw[wN (sV h)];have j:1<=(Q+2)*c s 1:=by have:=(wN (show (0:R)<Q+2 by positivity)).mp (g s d);linarith
   nlinarith[rD ((Q+2)*c s 1-1)]
  have D:(b-a) 0^2+(b-a) 1^2<=(2*(Q+2))^2:=by
   have q:(b-a) 0=z.1.re:=by change z.1.re-0=_;ring
   have r:(b-a) 1=z.1.im-1:=rfl;rw[q,r];nlinarith[U5 z.1.re,U5 (z.1.im-1),qO z.1.re,qO (z.1.im-1)]
  calc
   pX (2*aM (c s))/c s 1^2*((b-a) 0*(b-a) 0+
    (b-a) 1*(b-a) 1)
   <= (4*(Q+2)^2)*(2*(Q+2))^2:=by refine rO ?_ (by linarith) (by nlinarith) (by positivity);rw[div_eq_mul_one_div];exact rO o p (by positivity) (by norm_num)
   _=(4*(Q+2)^2)^2:=by ring
 have t:tG (fun s=>rT (bE (c s) (b-a) (b-a))) (Icc 0 1):=fun s d=>P4.continuousAt.comp_continuousWithinAt ((sC.continuousAt.comp (continuousAt_const.mul (fG
     (qL (by positivity) (g s d))).continuousAt)).comp_continuousWithinAt
    (by dsimp[c];fun_prop:qJ c).continuousWithinAt|>.mul continuousWithinAt_const)
 have hi:=rJ tI (t.intervalIntegrable_of_Icc tI) (tQ (μ:=qP)) n;simpa using hi
lemma mJ:∃ a:ℝ,0<a/\(∀ z:H2,∃ b:aU,bA (aC b z) aD<=a)/\(∀ z∈dE,bA z aD<=a):=by
 obtain ⟨d,e,f⟩:=kM;obtain ⟨g,k,h⟩:=lS;set R:=max d g;have c:0<R:=lt_max_of_lt_left e;refine ⟨4*(2*R+2)^2,by positivity,fun z=>?_,fun z i=>?_⟩
 · obtain ⟨b,j⟩:=f z;exact ⟨b,by rw[hJ];exact mI c (qE j (sQ _ _))⟩
 · rw[hJ];exact mI c (qE (h z i) (sX _ _))
lemma mK:∃ h:ℝ,∀ p:H2,CP cR (cV p) (A9 gX () p) h:=by
 obtain ⟨o,e8,b1,_⟩:=mJ;let V:ℝ->ℝ:=fun R=>(cR {y:H2 | bA aD y<=R}).toReal;have j:∀{R:ℝ},0<R->0<V R:=fun{R} e=>D6 (eN aD e).1 (eN aD e).2.1
 have H:∀{b f:ℝ},0<b->b<=f->V b<=V f:=fun{b f} _ b2=>
  wZ (eN aD (by linarith)).2.1
   (I0 fun y (D:bA aD y<=b)=>qE D b2)
 have S:∀(x:H2) {R:ℝ},0<R->V R<=(cR {y | bA x y<=R+2*o}).toReal/\(cR {y | bA x y<=R}).toReal<=V (R+2*o):=fun x {R} e=>by
  obtain ⟨q,b3⟩:=b1 x;refine ⟨?_,?_⟩
  · rw[<-lE q (jC x (R+2*o))]
    refine wZ (by
      rw[lE q (jC x (R+2*o))]
      exact (eN x (by positivity)).2.1) (I0 fun y (D:bA aD y<=R)=>?_)
    refine ⟨aC q⁻¹ y,?_,by rw[<-dK,mul_inv_cancel,dH]⟩;change bA x (aC q⁻¹ y)<=R+2*o;rw[<-mG q,<-dK,mul_inv_cancel,dH];linarith[iO (aC q x) aD y,b3]
  · rw[<-lE q (jC x R)];refine wZ (eN aD (by positivity)).2.1 (I0 ?_);rintro _ ⟨y,D:bA x y<=R,rfl⟩;change bA aD (aC q y)<=R+2*o;rw[<-mG q] at D;linarith[iO aD (aC q x) (aC q y),hJ (aC q x) aD]
 set d:ℝ:=1+2*o;have b4:0<d:=by positivity
 set K:ℝ:=6*o+3;have e9:0<K:=by positivity
 have a4:∀{b f:ℝ},0<b->0<f->V (b+f)/V 1<=(V (b+K)/V 1)*(V (f+K)/V 1):=fun{b f} b5 f0=>by
  have a5:∀ F:Finset H2,(∀ z∈F,bA aD z<=b)->(∀ i∈F,∀ g∈F,i≠g->2*d<bA i g)->(F.card:ℝ)<=V (b+d)/V 1:=fun F r s=>by
   rw[R7 (j uR)];have b6:(F:Set H2).PairwiseDisjoint (fun z=>{y:H2 | bA z y<=d}):=fun i _ g _ t=>vW.mpr fun y (f1:bA i y<=d) (hy2:bA g y<=d)=>U7.mpr (by linarith[iO i y g,hJ y g]) (s i ‹_› g ‹_› t)
   have b7:∑ z∈F,cR {y:H2 | bA z y<=d}<=cR {y:H2 | bA aD y<=b+d}:=by
    rw[<-measure_biUnion_finset b6 fun z _=>jC z d];exact I0 fun y D=>by obtain ⟨z,J,f2:bA z y<=d⟩:=B5.mp D;exact qE (iO aD z y) (by linarith[r z J])
   have b8:∑ z∈F,(cR {y:H2 | bA z y<=d}).toReal<=V (b+d):=by rw[<-EY fun z _=>(eN z b4).2.1];exact wZ (eN aD (by positivity)).2.1 b7
   exact qE (by simpa using FP fun z (_:z∈F)=>
                (S z uR).1) b8
  obtain ⟨M,hM⟩:=D4 (V (b+d)/V 1)
  have b9:∃ F:Finset H2,(∀ z∈F,bA aD z<=b)/\(∀ i∈F,∀ g∈F,i≠g->2*d<bA i g)/\(∀ w:H2,bA aD w<=b->∃ z∈F,bA z w<=2*d):=by
   classical
   have c0:∀ k:ℕ,∀ F:Finset H2,k=M-F.card->(∀ z∈F,bA aD z<=b)->(∀ i∈F,∀ g∈F,i≠g->2*d<bA i g)->∃ T:Finset H2,(∀ z∈T,bA aD z<=b)/\(∀ i∈T,∀ g∈T,i≠g->2*d<bA i g)/\(∀ w:H2,bA aD w<=b->∃ z∈T,bA z w<=2*d):=by
    intro k;induction k with
    | zero=>
     intro F Y r s;refine ⟨F,r,s,fun w L=>?_⟩;by_contra U;push Not at U;have Z:w∉F:=fun h=>U7.mpr (by rw[lC];positivity) (U w h)
     have hc:=a5 (insert w F)
      (fun z hz=>by rcases G7.mp hz with rfl | h;exact L;exact r z h)
      (fun i l g B t=>by
       rcases G7.mp l with rfl | O<;>
       rcases G7.mp B with rfl | P
       · exact (t rfl).elim
       · rw[hJ];exact U g P
       · exact U i O
       · exact s i O g P t)
     rw[Z0 Z] at hc;have c1:M<=F.card:=Nat.sub_eq_zero_iff_le.mp Y.symm;have:(M:ℝ)+1<=((F.card+1:ℕ):ℝ):=by exact_mod_cast GW c1
     linarith
    | succ k ih=>
     intro F Y r s
     by_cases a0:∃ w:H2,bA aD w<=b/\∀ z∈F,2*d<bA z w
     · obtain ⟨w,L,a1⟩:=a0;have Z:w∉F:=fun h=>U7.mpr (by rw[lC];positivity) (a1 w h);have f3:F.card<M:=Nat.lt_of_sub_eq_succ Y.symm
       exact ih (insert w F) (by rw[Z0 Z];omega)
        (fun z hz=>by rcases G7.mp hz with rfl | h;exact L;exact r z h)
        (fun i l g B t=>by
         rcases G7.mp l with rfl | O<;>
         rcases G7.mp B with rfl | P
         · exact (t rfl).elim
         · rw[hJ];exact a1 g P
         · exact a1 i O
         · exact s i O g P t)
     · push Not at a0;exact ⟨F,r,s,a0⟩
   exact c0 M ∅ (by simp) (by simp) (by simp)
  obtain ⟨F,r,s,a6⟩:=b9
  have c2:{y:H2 | bA aD y<=b+f}⊆⋃ z∈F,{y:H2 | bA z y<=f+2*d}:=fun y (D:bA aD y<=b+f)=>by
   rcases ID (bA aD y) b with a2 | f4
   · obtain ⟨z,J,f5⟩:=a6 y a2;exact B5.mpr ⟨z,J,show bA z y<=f+2*d by linarith⟩
   · obtain ⟨θ,c3⟩:=gZ aD y;set w:=aS (aA b (aF aD θ));have L:bA aD w<=b:=by rw[lB aD b5.le θ]
     have f6:bA w y<=f:=by
      have:y=aS (aA (bA aD y-b) (aA b (aF aD θ))):=by rw[<-aN.a,sub_add_cancel,c3]
      rw[this];exact qE (lD _ (by linarith)) (by linarith)
     obtain ⟨z,J,f7⟩:=a6 w L;exact B5.mpr ⟨z,J,qE (iO z w y) (by linarith)⟩
  have c4:cR {y:H2 | bA aD y<=b+f}<=∑ z∈F,cR {y:H2 | bA z y<=f+2*d}:=qE (I0 c2) (measure_biUnion_finset_le F _)
  have c5:V (b+f)<=∑ z∈F,(cR {y:H2 | bA z y<=f+2*d}).toReal:=by
   rw[<-EY fun z _=>(eN z (by positivity)).2.1]
   exact wZ (KL.mpr fun z _=>
    (eN z (by positivity)).2.1) c4
  have c6:V (b+f)<=(F.card:ℝ)*V (f+K):=by
   refine qE c5 ?_;have:f+2*d+2*o<=f+K:=by dsimp[d,K];linarith
   simpa using FP fun z (_:z∈F)=>
    qE (S z (by positivity)).2 (H (by positivity) this)
  have c7:(F.card:ℝ)<=V (b+K)/V 1:=qE (a5 F r s)
    (rR (H (by positivity) (by dsimp[d,K];linarith))
     (j uR).le)
  have c8:V (b+f)<=V (b+K)/V 1*V (f+K):=
   qE c6 (qN c7 (j (show 0<f+K by positivity)).le)
  rw[<-mul_div_assoc];exact rR c8 (j uR).le
 set E:ℝ:=V (3*K)/V 1;have a7:1<=E:=(DA (j uR)).mpr (H uR (by dsimp[K,d];linarith));have a8:0<E:=qL uR a7;let G:ℕ->ℝ:=fun n=>if n=0 then 0 else rG (V ((n:ℝ)+K)/V 1);let u:ℕ->ℝ:=fun n=>if n=0 then 0 else rG E+G n
 have c9:∀ n,0<=G n:=fun n=>by
  dsimp[G];split_ifs with h
  · rfl
  · have:(1:ℝ)<=(n:ℝ):=by exact_mod_cast S6 h
    exact DE ((DA (j uR)).mpr (H uR (by linarith)))
 have d0:∀ n,0<=u n:=fun n=>by dsimp[u];split_ifs;exact tE;exact KP (DE a7) (c9 n)
 have W:Subadditive u:=fun m n=>by
  by_cases v:m=0;· simp[u,v]
  by_cases Q:n=0;· simp[u,Q]
  have d1:m+n≠0:=by omega
  have d2:(0:ℝ)<(m:ℝ):=G5.mpr (S6 v);have d3:(0:ℝ)<(n:ℝ):=G5.mpr (S6 Q);have l:=a4 d2 (show (0:ℝ)<(n:ℝ)+K by positivity);have B:=a4 d3 (show (0:ℝ)<2*K by positivity);rw[show (n:ℝ)+K+K=(n:ℝ)+2*K by ring] at l;rw[show 2*K+K=3*K by ring] at B;have a3:0<V ((m:ℝ)+K)/V 1:=E7 (j (by positivity)) (j uR);have d4:0<V ((n:ℝ)+K)/V 1:=E7 (j (by positivity)) (j uR);have h3:V ((m:ℝ)+(n:ℝ)+K)/V 1<=E*(V ((m:ℝ)+K)/V 1)*(V ((n:ℝ)+K)/V 1):=by rw[IQ];refine qE l ?_;have:=qG B a3.le;dsimp[E];linarith
  simp only[u,G,v,Q,d1,↓reduceIte,Nat.cast_add];have d5:=yJ (E7 (j (by positivity)) (j uR)) h3;rw[U0 (J2 a8 a3).ne' d4.ne',U0 a8.ne' a3.ne'] at d5;linarith
 have d6:=W.tendsto_lim ⟨0,by rintro _ ⟨n,rfl⟩;exact S7 (d0 n) (tW n)⟩
 have d7:rB (fun n:ℕ=>G n/(n:ℝ)) rN (nhds W.lim):=by
  have X:rB (fun n:ℕ=>rG E/(n:ℝ)) rN (nhds 0):=rU.div_atTop xY;have d8:rB (fun n:ℕ=>u n/(n:ℝ)-rG E/(n:ℝ)) rN (nhds W.lim):=by simpa only[tZ] using d6.sub X
  refine d8.congr' ?_
  filter_upwards [wI 1] with n Q
  have t:n≠0:=by omega
  simp only[u,t,↓reduceIte,add_div,yT]
 set h:=W.lim
 have d9:rB (fun R:ℝ=>rG (V R)/R) rN (nhds h):=by
  have e0:rB (fun n:ℕ=>rG (V ((n:ℝ)+K))/(n:ℝ)) rN (nhds h):=by
   have l:rB (fun n:ℕ=>G n/(n:ℝ)+rG (V 1)/(n:ℝ)) rN (nhds (h+0)):=d7.add (rU.div_atTop xY);rw[wK] at l;refine l.congr' ?_
   filter_upwards [wI 1] with n Q
   have e1:n≠0:=by omega
   have e2:=Real.log_div (j (R:=(n:ℝ)+K) (by positivity)).ne' (j uR).ne';simp only[G,e1,↓reduceIte,e2];ring
  have a9:∀ c:ℝ,rB (fun R:ℝ=>rG (V ((AJ (R+c):ℝ)+K))/R) rN (nhds h):=fun c=>by
   have e3:rB (fun R:ℝ=>AJ (R+c)) rN rN:=AT.mpr fun N=>⟨(N:ℝ)-c,fun R e=>
     JC (by linarith)⟩
   have l:=e0.comp e3
   have e4:rB (fun R:ℝ=>(AJ (R+c):ℝ)/R) rN (nhds 1):=by
    refine zX (show rB (fun R:ℝ=>1+(c-1)/R) rN (nhds 1) by
      simpa using (rU (x:=(1:ℝ))).add (rU.div_atTop yZ))
     (show rB (fun R:ℝ=>1+c/R) rN (nhds 1) by simpa using (rU (x:=(1:ℝ))).add (rU.div_atTop yZ))
     ?_ ?_
    · filter_upwards [uC (max 0 (-c))] with R e
      have A:0<R:=qV (sQ _ _) e;have X:0<=R+c:=by linarith[qV (sX _ _) e]
      have:=(X9 (R+c)).le;rw[show 1+(c-1)/R=(R+c-1)/R by field_simp[A.ne'];ring];exact rR (by linarith) A.le
    · filter_upwards [uC (max 0 (-c))] with R e
      have A:0<R:=qV (sQ _ _) e;have X:0<=R+c:=by linarith[qV (sX _ _) e]
      have:=FQ X;rw[show 1+c/R=(R+c)/R by field_simp[A.ne']];exact rR this A.le
   have v:=l.mul e4;rw[uW] at v;refine v.congr' ?_
   filter_upwards [uC (max 1 (1-c))] with R e
   have A:0<R:=by linarith[qV (sQ _ _) e]
   have e5:(0:ℝ)<(AJ (R+c):ℝ):=G5.mpr
    (Nat.floor_pos.mpr (by linarith[qV (sX _ _) e]))
   dsimp[BT];field_simp[A.ne',e5.ne']
  refine zX (a9 (-K-1)) (a9 (1-K)) ?_ ?_
  · filter_upwards [uC (K+2)] with R e
    have a2:(AJ (R+(-K-1)):ℝ)+K<=R:=by linarith[FQ (show 0<=R+(-K-1) by linarith)]
    exact rR
     (yJ (j (by positivity)) (H (by positivity) a2)) (by linarith)
  · filter_upwards [uC (K+2)] with R e
    have e6:R<=(AJ (R+(1-K)):ℝ)+K:=by linarith[X9 (R+(1-K))]
    exact rR
     (yJ (j (by linarith)) (H (by linarith) e6)) (by linarith)
 refine ⟨h,fun p=>⟨?_,?_⟩⟩
 · filter_upwards [uC (0:ℝ)] with R e
   rw[hO p e];exact ⟨(eN p e).1,(eN p e).2.1⟩
 · have b0:∀ c:ℝ,rB (fun R:ℝ=>rG (V (R+c))/R) rN (nhds h):=fun c=>by
    have l:=d9.comp (yZ.atTop_add (rU (x:=c)));have B:rB (fun R:ℝ=>1+c/R) rN (nhds 1):=by simpa using (rU (x:=(1:ℝ))).add (rU.div_atTop yZ)
    have v:=l.mul B;rw[uW] at v;refine v.congr' ?_
    filter_upwards [uC (max 1 (1-c))] with R e
    have A:0<R:=by linarith[qV (sQ _ _) e]
    have e7:0<R+c:=by linarith[qV (sX _ _) e]
    dsimp[BT];field_simp[A.ne',e7.ne']
   refine zX (b0 (-2*o)) (b0 (2*o)) ?_ ?_
   · filter_upwards [uC (2*o+1)] with R e
     rw[hO p (by linarith)];have l:=(S p (R:=R-2*o) (by linarith)).1;rw[sub_add_cancel] at l
     simpa[zW,neg_mul] using rR
      (yJ (j (by linarith)) l) (by linarith)
   · filter_upwards [uC (2*o+1)] with R e
     rw[hO p (by linarith)]
     exact rR
      (yJ (D6 (eN p (by linarith)).1
       (eN p (by linarith)).2.1) (S p (by linarith)).2) (by linarith)
def fR:R:=tP mK
lemma mL (a:H2):CP cR (cV a) (A9 gX () a) fR:=rK mK a
lemma hP (r a:R):0<sO r-rL r*qC a:=by
 have b:=wU r;have c:=Real.cosh_pos r
 have d:|rL r|<sO r:=by
  have:rL r^2<sO r^2:=by linarith
  exact I9.mpr ⟨by nlinarith,by nlinarith⟩
 have e:|rL r*qC a|<=|rL r|:=by rw[rF];exact D2 (qO _) (uA a)
 linarith[H0 (rL r*qC a)]
lemma pA (g:H2) (r b:R):
 let D:=sO r-rL r*qC b
 aE (bR r (aF g b))=
  ![g.1.re+g.1.im*(rL r*qD b/D),g.1.im/D]:=by
 set c:=qD b;set e:=qC b;set d:=g.1.im;have h:0<d:=g.2;let D:R->R:=fun t=>sO t-rL t*e;let C:R->R:=fun t=>c/D t;let S:R->R:=fun t=>(e*sO t-rL t)/D t;have f:∀ t,0<D t:=fun t=>hP t b;have j:∀ t,qH D (rL t-sO t*e) t:=fun t=>(C0 t).sub ((G4 t).mul_const e);have F:∀ t,c^2+(e*sO t-rL t)^2=D t^2:=fun t=>by dsimp[D,c,e];linear_combination sG b+(qC b^2-1)*wU t
 have v:∀ t,qH C (C t*S t) t:=fun t=>((B1 t c).div (j t) (f t).ne').congr_deriv
   (by dsimp[C,S];field_simp[(f t).ne'];ring)
 have w:∀ t,qH S (-(C t^2)) t:=fun t=>((((C0 t).const_mul e).sub (G4 t)).div (j t) (f t).ne').congr_deriv (by
     rw[show -(C t^2)=(-c^2)/D t^2 by dsimp only[C];rw[div_pow,neg_div]];refine sE (· /D t^2) ?_;have k:sO t^2-rL t^2=1:=wU t;have x:c^2+e^2=1:=sG b
     dsimp only[D,B2];linear_combination (e^2-1)*k+x)
 have l:qJ C:=qB.div (by dsimp[D];fun_prop) fun t=>(f t).ne';let a:R->R:=fun t=>b- ∫ s in (0:R)..t,C s
 have m:∀ t,qH a (-C t) t:=fun t=>((B1 t b).sub (tK (l.intervalIntegrable _ _)
    (l.stronglyMeasurableAtFilter qP _) l.continuousAt)).congr_deriv (by ring)
 have n:∀ t,qD (a t)=C t/\qC (a t)=S t:=fun t=>by
  let E:R->R:=fun s=>(qD (a s)-C s)^2+(qC (a s)-S s)^2
  have o:∀ s,qH E 0 s:=fun s=>(((((wA (a s)).comp s (m s)).sub (v s)).pow 2).add
    ((((wY (a s)).comp s (m s)).sub (w s)).pow 2)).congr_deriv (by simp;ring)
  have p:E t=0:=(F7 (fun s=>(o s).differentiableAt)
   (fun s=>(o s).deriv) t 0).trans (by simp[E,a,C,S,D,c,e])
  exact ⟨by nlinarith[rD (qD (a t)-C t),rD (qC (a t)-S t)],
            by nlinarith[rD (qD (a t)-C t),rD (qC (a t)-S t)]⟩
 let γ:R->E3:=fun t=>![g.1.re+d*(rL t*c/D t),rG (d/D t),a t]
 have y:∀ t,qH γ (cS (γ t)) t:=fun t=>by
  refine iX fun i=>?_;have z:=vJ (E7 h (f t));fin_cases i
  · refine ((((((G4 t).mul_const c).div (j t) (f t).ne').const_mul d).const_add g.1.re)).congr_deriv ?_;change _=pX (rG (d/D t))*qD (a t);have k:sO t^2=1+rL t^2:=by linarith[wU t]
    rw[z,(n t).1];dsimp only[C];field_simp[(f t).ne'];dsimp only[D,c,e];ring_nf;simp only[k];ring
  · have A:qH (fun s=>d/D s) (-d*(rL t-sO t*e)/D t^2) t:=
     ((B1 t d).div (j t) (f t).ne').congr_deriv (by ring)
    refine ((J1 (E7 h (f t)).ne').comp t A).congr_deriv ?_;change _=qC (a t);rw[(n t).2];dsimp[S];field_simp[h.ne',(f t).ne'];ring
  · exact (m t).congr_deriv (by change -C t= -qD (a t);rw[(n t).1])
 have B:bR r (aF g b)=γ r:=by
  have q:=dR.u (γ:=γ) (T:=|r|) (qO r) (fun t _=>y t) r (uG.mp tE)
  have p:γ 0=aF g b:=by ext i;fin_cases i<;>simp[γ,aF,D,a,d]
  rw[p] at q;exact q.symm
 rw[B];ext i;fin_cases i
 · rfl
 · change pX (rG (d/D r))=d/D r;exact vJ (E7 h (f r))
lemma mM:1/cL<=fR/\1<fR:=by
 have b6:=cT.2.2.2.2.2.2.2.2.2.1;have e8:=cT.2.2.2.2.2.2.2.2.2.2.1
 have e9:∀ j:ℝ,cL<j->1/j<=fR:=fun j c5=>by
  have a1:0<j:=HY b6 c5;obtain ⟨t,m1,_,f0⟩:=mJ;let A:ℝ->E3->ℝ:=fun R w=>∫ r in (0:ℝ)..R,pX (aH (bR r w))
  have a2:∀ R,qJ (A R):=fun R=>by
   refine C_ fun a3=>vB.mpr fun ε m2=>?_;have U:qJ (fun p:ℝ×E3=>pX (aH (bR p.1 p.2))):=sC.comp (eL.continuous.comp dR.c.continuous);have f1:Q6 (uIcc (0:ℝ) R×ˢvF a3 1):=DX.prod (wS a3 1)
   obtain ⟨δ,f2,hd⟩:=xD.mp
    (f1.uniformContinuousOn_of_continuous U.continuousOn) (ε/(|R|+1)) (by positivity)
   refine ⟨min δ 1,D8 f2 uR,fun w hw=>?_⟩;rw[sK];dsimp[A];have c6:∀ u,sZ (fun r=>pX (aH (bR r u))) qP 0 R:=fun u=>(U.comp (U2 u)).intervalIntegrable _ _;rw[<-tH (c6 w) (c6 a3)]
   have c7:=qT (C:=ε/(|R|+1)) (a:=0) (b:=R) (f:=fun r=>pX (aH (bR r w))-pX (aH (bR r a3))) fun r Q=>by
      rw[qI]
      have a4:=hd (r,w) ⟨xR Q,tC.mpr (qL hw (sB _ _)).le⟩ (r,a3) ⟨xR Q,wJ tI⟩
       (by simpa[L5] using qL hw (sD _ _))
      rw[sK] at a4;exact a4.le
   rw[qI,tZ] at c7;refine qV c7 ?_;rw[uM,uK (by positivity)];nlinarith[qO R]
  have f3:∀{R:ℝ},0<R->∫ w in aJ,A R w*cF w=R*(2*qZ*(bV*cL)):=fun{R} K=>by
    have c8:∀ r w,|pX (aH (bR r w))|<=2:=fun r w=>by
     rw[qU (qF _)];have h:=(uG.mp (cT.2.2.1 _ (cH (bR r w)))).2
     have o:pX (aH (bR r w))<=pX (1/2:ℝ):=
      sI.mpr (by dsimp[aH];linarith)
     have L:=uU (-(1/2:ℝ));have h3:pX (1/2:ℝ)*pX (-(1/2:ℝ))=1:=by rw[<-rC,vT,sM]
     nlinarith[qF (1/2:ℝ)]
    have f4:qJ (fun p:ℝ×E3=>pX (aH (bR p.1 p.2))*cF p.2):=(sC.comp (eL.continuous.comp dR.c.continuous)).mul (sC.comp ((qY (1:F3)).comp (xF:qJ fun p:ℝ×E3=>p.2)).neg);have f5:sH cF aJ qP:=gS (sC.comp (qY 1).neg)
    have b1:sH (fun p:ℝ×E3=>pX (aH (bR p.1 p.2))*cF p.2) (Ioc (0:ℝ) R×ˢaJ) (qP.prod qP):=by
     have f6:sH (fun p:ℝ×E3=>(2:ℝ)*cF p.2) (Ioc (0:ℝ) R×ˢaJ) (qP.prod qP):=by
      unfold sH;rw[<-vL];have f7:qP (Ioc (0:ℝ) R)≠⊤:=by rw[DF];exact E6
      exact (S8 (C:=(2:ℝ)) f7 (by simp)).mul_prod f5
     refine f6.mono' f4.aestronglyMeasurable (sN (xJ.prod cI) fun p _=>?_);rw[qI,rF,qU (show 0<cF p.2 from qF _)];exact qN (c8 p.1 p.2) (qF _).le
    unfold sH at b1;rw[<-vL] at b1;have f8:=F9 _ b1;have f9:∫ w in aJ,A R w*cF w=∫ w in aJ,∫ r in Ioc (0:ℝ) R,pX (aH (bR r w))*cF w:=vM cI fun w _=>by dsimp[A];rw[wB K.le,<-FE]
    have g0:∫ r in Ioc (0:ℝ) R,∫ w in aJ,pX (aH (bR r w))*cF w=R*(2*qZ*(bV*cL)):=by
     have g1:∀ r,∫ w in aJ,pX (aH (bR r w))*cF w=2*qZ*(bV*cL):=fun r=>by
      rw[oT (f:=fun u=>pX (aH u)) r (sC.comp eL.continuous).measurable
       (fun u=>by simpa only[dR.z] using c8 0 u)
       (fun g w=>by
        change pX (aM (aE (aW g w)))=pX (aM (aE w))
        have:aE (aW g w)=aB (aC g.1 (aS w)):=by
         ext i;fin_cases i
         · rfl
         · change pX (rG (aC g.1 (aS w)).1.im)=_;exact vJ (aC g.1 (aS w)).2
        rw[this,cT.2.1,bX]),
       oU]
     simp[g1,K0 K]
    rw[f9,<-f8,D0 _ b1,g0]
  set k:ℝ:=1-cL/j;have g2:0<k:=by dsimp[k];rw[BM,IE a1];exact c5
  have g3:∀{R:ℝ},0<R->∃ x∈dE,qX (2*qZ*k)<=qP {e∈Ico (0:ℝ) (2*qZ) | A R (aF x e)<=j*R}:=fun{R} K=>by
   let G:Set E3:={w∈aJ | A R w<=j*R};have a5:rV G:=cI.inter (O8.preimage (a2 R).measurable);have Y:sH cF aJ qP:=gS (sC.comp (qY 1).neg)
   have c9:(j*R)*∫ w in aJ\G,cF w<=R*(2*qZ*(bV*cL)):=by
    rw[<-uT,<-f3 K]
    have d0:sH (fun w=>A R w*cF w) aJ qP:=by
     refine (Y.const_mul (2*R)).mono' ((a2 R).mul (sC.comp (qY 1).neg)).aestronglyMeasurable (sN cI fun w _=>?_)
     have g4:|A R w|<=2*R:=by
      have:=qT (C:=2) (a:=0) (b:=R) (f:=fun r=>pX (aH (bR r w))) fun r _=>by
        rw[qI,qU (qF _)];have h:=(uG.mp (cT.2.2.1 _ (cH (bR r w)))).2
        have o:pX (aH (bR r w))<=pX (1/2:ℝ):=
         sI.mpr (by dsimp[aH];linarith)
        have L:=uU (-(1/2:ℝ));have h3:pX (1/2:ℝ)*pX (-(1/2:ℝ))=1:=by rw[<-rC,vT,sM]
        nlinarith[qF (1/2:ℝ)]
      simpa[A,qU K,tO] using this
     rw[qI,rF,qU (show 0<cF _ from qF _)];exact qN g4 (qF _).le
    refine qE (xA ((Y.mono_set W8).const_mul (j*R)) (d0.mono_set W8) (cI.diff a5) fun w hw=>?_) (Y3 d0 (sN cI fun w _=>uN (zS K.le fun _ _=>(qF _).le) (qF _).le) (qQ fun _ h=>h.1));have g5:j*R<A R w:=Z1.mp fun h=>hw.2 ⟨hw.1,h⟩;exact qN g5.le (qF _).le
   have m3:2*qZ*k*bV<=∫ w in G,cF w:=by
    have g6:=(setIntegral_union disjoint_sdiff_self_right (cI.diff a5) (Y.mono_set fun _ h=>h.1) (Y.mono_set W8)).symm;rw[show G∪aJ\G=aJ from union_sdiff_cancel fun _ h=>h.1,mC] at g6;have m4:∫ w in aJ\G,cF w<=2*qZ*bV*(cL/j):=by rw[<-le_div_iff₀' (J2 a1 K)] at c9;refine qE c9 (BB ?_);field_simp[a1.ne',K.ne']
    dsimp[k];linarith
   let E:Set (F2->ℝ):={q | ![q 0,pX (q 1)]∈bG}
   have b2:rV E:=
    eU.preimage (by fun_prop:qJ fun q:F2->ℝ=>
     ![q 0,pX (q 1)]).measurable
   let N:E3->ℝ:=G.indicator fun w=>cF w;have g7:∫ w in G,cF w=∫ w in aJ,N w:=by dsimp only[N];rw[W3 a5,BC.mpr fun _ h=>h.1]
   have Z:bN ⁻¹' aJ=E×ˢIco (0:ℝ) (2*qZ):=by ext ⟨q,e⟩;simp[bN,aJ,aE,E]
   let gq:(F2->ℝ)->ℝ:=fun q=>(qP {e∈Ico (0:ℝ) (2*qZ) | A R (bN (q,e))<=j*R}).toReal;by_contra d3;push Not at d3
   have d4:∀ q∈E,gq q<2*qZ*k:=fun q l=>by
    obtain ⟨x,b7,d5⟩:=l
    have g8:∀ e,bN (q,e)=aF x e:=fun e=>by
     have h0:x.1.re=q 0:=rP d5 0;have o:x.1.im=pX (q 1):=rP d5 1
     ext i;fin_cases i<;>simp[bN,aF,h0,o]
    have a4:=d3 x b7;simp only[<-g8] at a4
    have g9:qP {e∈Ico (0:ℝ) (2*qZ) | A R (bN (q,e))<=j*R}≠⊤:=
     ne_of_lt (qV (I0 fun _ h=>h.1) (by rw[S1];exact W0))
    exact (GH g9).mp (by simpa only[gq] using a4)
   have h4:∫ w in G,cF w=∫ q in E,gq q*pX (-q 1):=by
    rw[g7,<-(fW.restrict_preimage_emb bN.measurableEmbedding aJ).integral_comp bN.measurableEmbedding N,Z];have V:sH (N∘bN) (E×ˢIco (0:ℝ) (2*qZ)) (qP.prod qP):=by rw[<-Z];exact ((fW.restrict_preimage_emb bN.measurableEmbedding aJ).integrable_comp_emb bN.measurableEmbedding).mpr (Y.indicator a5)
    unfold sH at V;rw[<-vL] at V;rw[<-vL];change ∫ z,(N∘bN) z∂_=_;rw[D0 _ V];refine vM b2 fun q l=>?_;let O:Set ℝ:={e∈Ico (0:ℝ) (2*qZ) | A R (bN (q,e))<=j*R}
    have b8:rV O:=wF.inter (O8.preimage ((a2 R).comp
      (by dsimp[bN];fun_prop:qJ fun e=>bN (q,e))).measurable)
    have b9:∀ e∈Ico (0:ℝ) (2*qZ),N (bN (q,e))=O.indicator (fun _=>pX (-q 1)) e:=fun e W=>by
     have c0:aE (bN (q,e))∈bG:=(show (![q 0,pX (q 1)]:F2->ℝ)=aE (bN (q,e)) by ext i;fin_cases i<;>rfl)▸l;have a6:bN (q,e)∈G↔e∈O:=⟨fun h=>⟨W,h.2⟩,fun h=>⟨⟨c0,h.1⟩,h.2⟩⟩
     by_cases h:e∈O
     · dsimp only[N];rw[vN (a6.mpr h),vN h];rfl
     · dsimp only[N];rw[vX (mt a6.mp h),vX h]
    change ∫ e in Ico (0:ℝ) (2*qZ),N (bN (q,e))=_;rw[vM wF b9,W3 b8,BC.mpr (fun _ h=>h.1),O6,rH];rfl
   have d6:∫ q in E,(2*qZ*k)*pX (-q 1)=2*qZ*k*bV:=by
    rw[uT];have o:=mC
    have L:∫ w in aJ,cF w=(2*qZ)*∫ q in E,pX (-q 1):=by
     rw[<-(fW.restrict_preimage_emb bN.measurableEmbedding aJ).integral_comp bN.measurableEmbedding cF,Z,<-vL]
     have b9:(fun x:(F2->ℝ)×ℝ=>cF (bN x))=fun z=>
      pX (-z.1 1)*(1:ℝ):=by ext ⟨q,e⟩;simp[cF,bN]
     change ∫ z,(fun x:(F2->ℝ)×ℝ=>cF (bN x)) z∂_=_;rw[b9,V7 (f:=fun q:F2->ℝ=>pX (-q 1)) (g:=fun _:ℝ=>(1:ℝ))];have W:∫ _:ℝ in Ico (0:ℝ) (2*qZ),(1:ℝ)=2*qZ:=by simp[show (0:ℝ)<=2*qZ by linarith[K5]]
     rw[W,tO]
    have h5:∫ q in E,pX (-q 1)=bV:=
     uD (by positivity:2*qZ≠0) (L.symm.trans o)
    rw[h5]
   have d7:sH (fun q:F2->ℝ=>pX (-q 1)) E qP:=by
    have h6:∃ B:ℝ,∀ q∈E,|q 0|<=B/\|q 1|<=B:=by
     obtain ⟨a7,a8,h7,h8,_,_,a9⟩:=gK;refine ⟨max h7 (max |rG a7| |rG a8|),fun q l=>?_⟩;obtain ⟨h0,h9,i0⟩:=a9 _ l;refine ⟨qE (uG.mpr h0) (sQ _ _),qE ?_ (sX _ _)⟩;have hl:rG a7<=q 1:=by simpa using yJ h8 h9
     have hu:q 1<=rG a8:=by simpa using yJ (qF _) i0
     exact uG.mpr ⟨by linarith[AZ (rG a7),sQ |rG a7| |rG a8|],
      by linarith[H0 (rG a8),sX |rG a7| |rG a8|]⟩
    obtain ⟨B,hB⟩:=h6
    have a9:E⊆vF 0 (max B 0):=fun q l=>by
     rw[tC,wG];refine (vR (sX B 0)).mpr fun i=>?_;rw[qI];fin_cases i
     · exact qE (hB q l).1 (sQ _ _)
     · exact qE (hB q l).2 (sQ _ _)
    exact (sC.comp (qY 1).neg).continuousOn.integrableOn_compact (wS 0 (max B 0))|>.mono_set a9
   have d8:sH (fun q=>gq q*pX (-q 1)) E qP:=by
    have V:sH (N∘bN) (E×ˢIco (0:ℝ) (2*qZ)) (qP.prod qP):=by rw[<-Z];exact ((fW.restrict_preimage_emb bN.measurableEmbedding aJ).integrable_comp_emb bN.measurableEmbedding).mpr (Y.indicator a5)
    unfold sH at V;rw[<-vL] at V;refine V.integral_prod_left.congr (sN b2 fun q l=>?_);let O:Set ℝ:={e∈Ico (0:ℝ) (2*qZ) | A R (bN (q,e))<=j*R}
    have b8:rV O:=wF.inter (O8.preimage ((a2 R).comp
      (by dsimp[bN];fun_prop:qJ fun e=>bN (q,e))).measurable)
    change ∫ e in Ico (0:ℝ) (2*qZ),N (bN (q,e))=_
    rw[vM wF fun e W=>show
     N (bN (q,e))=O.indicator (fun _=>pX (-q 1)) e by
      have c0:aE (bN (q,e))∈bG:=(show (![q 0,pX (q 1)]:F2->ℝ)=aE (bN (q,e)) by ext i;fin_cases i<;>rfl)▸l;have a6:bN (q,e)∈G↔e∈O:=⟨fun h=>⟨W,h.2⟩,fun h=>⟨⟨c0,h.1⟩,h.2⟩⟩
      by_cases h:e∈O
      · dsimp only[N];rw[vN (a6.mpr h),vN h];rfl
      · dsimp only[N];rw[vX (mt a6.mp h),vX h],
     W3 b8,BC.mpr (fun _ h=>h.1),O6,rH]
    rfl
   have i1:0<qP E:=by
    by_contra h0;have hz:qP E=0:=FF.mp (U7.mp h0);have:∫ q in E,(2*qZ*k)*pX (-q 1)=0:=by rw[BP.mpr hz,integral_zero_measure]
    rw[d6] at this;linarith[J2 (J2 (by positivity:0<2*qZ) g2) iU]
   have i2:∫ q in E,gq q*pX (-q 1)< ∫ q in E,(2*qZ*k)*pX (-q 1):=by rw[<-BM,<-Q9 (d7.const_mul _) d8,integral_pos_iff_support_of_nonneg_ae (sN b2 fun q l=>X5.mpr (qN (d4 q l).le (qF _).le)) ((d7.const_mul _).sub d8)];have i3:E⊆KZ (fun q=>(2*qZ*k)*pX (-q 1)-gq q*pX (-q 1)):=fun q l=>JW (BM.mpr (K2 (d4 q l) (qF _)));simpa[IN b2,BC.mpr i3] using i1
   rw[<-h4,d6] at i2;linarith
  have i4:∀{r0:ℝ},1<=r0->(qZ*k)*(sO r0-1)<=(cR {y:H2 | bA aD y<=j*r0+t}).toReal:=fun{r0} m5=>by
   set R:ℝ:=r0;have K:0<R:=by linarith
   obtain ⟨x,b7,i5⟩:=g3 K;let Θ:Set ℝ:={e∈Ico (0:ℝ) (2*qZ) | A R (aF x e)<=j*R}
   have i6:rV Θ:=wF.inter (O8.preimage ((a2 R).comp
     (wV fun i:F3=>by fin_cases i<;> [exact qB;exact qB;exact qS]:qJ (aF x))).measurable)
   set J:=x.1.im;have b3:0<J:=x.2;let S:Set (F2->ℝ):={q | q 0∈Ioc (0:ℝ) R/\q 1∈Θ};have d9:rV S:=(xJ.preimage (qY 0).measurable).inter (i6.preimage (qY 1).measurable)
   let F:(F2->ℝ)->F2->ℝ:=fun q=>
    let D:=sO (q 0)-rL (q 0)*qC (q 1)
    ![x.1.re+J*(rL (q 0)*qD (q 1)/D),J/D]
   have e0:∀ q,F q=aE (bR (q 0) (aF x (q 1))):=fun q=>(pA x (q 0) (q 1)).symm
   let P₀':(F2->ℝ)->(F2->ℝ) →L[ℝ] (F2->ℝ):=fun q=>
    let r:=q 0;let e:=q 1;let D:=sO r-rL r*qC e;let s:=qC e*sO r-rL r
    (pZ (R:=ℝ) (φ:=fun _:F2=>ℝ) 0).smulRight
     ![J*qD e/D^2,J*s/D^2]+
    (pZ 1).smulRight
     ![J*rL r*(-s)/D^2,J*rL r*qD e/D^2]
   have i7:∀ q:F2->ℝ,qR F (P₀' q) q:=fun q=>by
    set r:=q 0;set e:=q 1;set D:=sO r-rL r*qC e;have b0:0<D:=hP r e;have P:D≠0:=b0.ne';have p0:=(pZ (R:=ℝ) (φ:=fun _:F2=>ℝ) 0).hasFDerivAt (x:=q);have p1:=(pZ (R:=ℝ) (φ:=fun _:F2=>ℝ) 1).hasFDerivAt (x:=q);have i8:=(C0 r).comp_hasFDerivAt q p0;have e1:=(G4 r).comp_hasFDerivAt q p0;have i9:=(wA e).comp_hasFDerivAt q p1;have j0:=(wY e).comp_hasFDerivAt q p1;have j1:=i8.sub (e1.mul j0);have e3:=(IC P).comp_hasFDerivAt q j1;refine eB fun i=>?_;fin_cases i
    · refine (((((e1.mul i9).mul e3).const_mul J).const_add x.1.re).congr_of_eventuallyEq
       (qQ fun p=>by simp[F,xH])).congr_fderiv
       (rA fun v=>?_)
      simp only[P₀',add_apply,sub_apply,smul_apply,sA,sP,sJ,zR,uX,FK,wX,rH];simp only[B2,FK,wX,sJ,wM,rM,AW];have o:sO (q 0)^2-rL (q 0)^2=1:=wU (q 0);have L:qD (q 1)^2+qC (q 1)^2=1:=sG (q 1);dsimp only[r,e,D] at P⊢;field_simp[P];linear_combination v 0*qD (q 1)*o+v 1*rL (q 0)^2*L
    · refine ((e3.const_mul J).congr_of_eventuallyEq
       (qQ fun p=>by simp[F,xH])).congr_fderiv
       (rA fun v=>?_)
      simp only[P₀',add_apply,sub_apply,smul_apply,sA,sP,sJ,zR,uX,rH];simp only[wX,sJ,yR,tX,rW,BY,AW];dsimp only[r,e,D] at P⊢;field_simp[P];ring
   have j2:∀ q∈S,|(P₀' q).toLinearMap.det|=(F q 1)^2*rL (q 0):=fun q l=>by
     set r:=q 0;set e:=q 1;set D:=sO r-rL r*qC e;have b0:0<D:=hP r e;have b4:0<rL r:=yY.mpr l.1.1
     have j3:(P₀' q).toLinearMap.det=(J/D)^2*rL r:=by
      rw[<-tY,uB];simp only[P₀',uI,wW,add_apply,sP,sJ,zR,uX,rH,rM,rW,A2,tX,L0,tM,↓reduceIte];have j4:qD e^2+(qC e*sO r-rL r)^2=D^2:=by dsimp[D];linear_combination sG e+(qC e^2-1)*wU r
      have o:sO (q 0)^2=1+rL (q 0)^2:=by linarith[wU (q 0)]
      have L:qD (q 1)^2=1-qC (q 1)^2:=by linarith[sG (q 1)]
      have P:sO (q 0)-rL (q 0)*qC (q 1)≠0:=b0.ne';clear j4;dsimp only[r,e,D];field_simp[P];ring_nf;simp only[o,L];ring
     rw[j3,qU (by positivity)];rfl
   have j5:EK F S:=fun H o m L he=>by
    have e4:∀ q:F2->ℝ,((F q 0-x.1.re)^2+(F q 1)^2+J^2)/(2*F q 1*J)=sO (q 0):=fun q=>by
     set D:=sO (q 0)-rL (q 0)*qC (q 1);have b0:=hP (q 0) (q 1);simp only[F,rM,rW,yT];have o:sO (q 0)^2=1+rL (q 0)^2:=by linarith[wU (q 0)]
     have L:qD (q 1)^2=1-qC (q 1)^2:=by linarith[sG (q 1)]
     have P:sO (q 0)-rL (q 0)*qC (q 1)≠0:=b0.ne';field_simp[P,b3.ne'];ring_nf;simp only[o,L];ring
    have b5:sO (H 0)=sO (m 0):=by rw[<-e4 H,<-e4 m,he]
    have Q:H 0=m 0:=by
     rw[AD,AD,L4,L4] at b5;have j6:=qF (H 0);have c1:=qF (m 0);have j7:(pX (H 0)-pX (m 0))*(pX (H 0)*pX (m 0)-1)=0:=by field_simp[j6.ne',c1.ne'] at b5;linarith
     have m6:1<pX (H 0)*pX (m 0):=by rw[<-rC];exact Real.one_lt_exp_iff.mpr (by linarith[o.1.1,L.1.1])
     exact AR (T4.mp ((mul_eq_zero.mp j7).resolve_right (by linarith)))
    have hD:sO (H 0)-rL (H 0)*qC (H 1)=sO (m 0)-rL (m 0)*qC (m 1):=by have j8:J/(sO (H 0)-rL (H 0)*qC (H 1))=J/(sO (m 0)-rL (m 0)*qC (m 1)):=rP he 1;have d1:=(hP (H 0) (H 1)).ne';have d2:=(hP (m 0) (m 1)).ne';field_simp[d1,d2,b3.ne'] at j8;linarith
    have b4:rL (m 0)≠0:=(yY.mpr L.1.1).ne';have j9:qC (H 1)=qC (m 1):=by rw[Q] at hD;exact uD b4 (by linarith)
    have c2:qD (H 1)=qD (m 1):=by have c3:=rP he 0;change x.1.re+J*(rL (H 0)*qD (H 1)/_)=x.1.re+J*(rL (m 0)*qD (m 1)/_) at c3;rw[hD,Q] at c3;have d2:=(hP (m 0) (m 1)).ne';field_simp[b3.ne',d2] at c3;exact uD (mul_ne_zero b3.ne' b4) (by linarith)
    have W:H 1=m 1:=jQ x o.2.1 L.2.1 (by ext i;fin_cases i<;>simp[bM,c2,j9])
    ext i;fin_cases i<;> [exact Q;exact W]
   have a9:F '' S⊆aB '' {y:H2 | bA aD y<=j*R+t}:=by
    rintro _ ⟨q,l,rfl⟩;rw[e0 q];set z:=aS (bR (q 0) (aF x (q 1)));refine ⟨z,?_,bX _⟩;change bA aD z<=j*R+t
    have m7:bA x z<=A (q 0) (aF x (q 1)):=by
     let c:ℝ->F2->ℝ:=fun s=>aE (bR s (aF x (q 1)))
     let X:ℝ->F2->ℝ:=fun s=>bJ (bR s (aF x (q 1)))
      (cS (bR s (aF x (q 1))))
     have k0:qJ X:=by
      have U:qJ (fun s=>bR s (aF x (q 1))):=C_ fun s=>(dR.d s _).continuousAt;have hX:qJ (fun s=>cS (bR s (aF x (q 1)))):=jT.continuous.comp U;refine wV fun i=>?_;fin_cases i
      · exact ((qY (0:F3)).comp hX).congr fun s=>by simp[X,bJ]
      · exact ((sC.comp ((qY (1:F3)).comp U)).mul
         ((qY (1:F3)).comp hX)).congr fun s=>by simp[X,bJ,tO]
     refine qE (kC x z l.1.1.le k0.continuousOn (fun s _=>((gY _).comp_hasDerivAt s (dR.d s _)).hasDerivWithinAt)
      (fun s _=>cH _) (by simp[dR.z,fQ])
      (by simp[z,bX])) (BB ?_)
     dsimp[A];refine tB fun s _=>?_;set u:=bR s (aF x (q 1));have k1:X s 0=pX (u 1)*qD (u 2):=by simp[X,u,bJ,cS]
     have k2:X s 1=pX (u 1)*qC (u 2):=by simp[X,u,bJ,cS,tO]
     dsimp only[bE];rw[fV (cH u),k1,k2];change rT (pX (2*aM (aE u))/pX (u 1)^2*((pX (u 1)*qD (u 2))*(pX (u 1)*qD (u 2))+(pX (u 1)*qC (u 2))*(pX (u 1)*qC (u 2))))=pX (aM (aE u))
     have o:pX (2*aM (aE u))/pX (u 1)^2*((pX (u 1)*qD (u 2))*(pX (u 1)*qD (u 2))+(pX (u 1)*qC (u 2))*(pX (u 1)*qC (u 2)))=pX (aM (aE u))^2:=by
      have c1:pX (2*aM (aE u))=pX (aM (aE u))^2:=by rw[sq,<-rC];congr 1;ring
      have c2:qD (u 2)^2=1-qC (u 2)^2:=by linarith[sG (u 2)]
      rw[c1];field_simp[(qF (u 1)).ne'];ring_nf;simp only[c2];ring
     rw[o,Q4 (qF _).le]
    have m8:A (q 0) (aF x (q 1))<=A R (aF x (q 1)):=DM tE l.1.1.le l.1.2 (qQ fun _=>(qF _).le) ((sC.comp (eL.continuous.comp (C_ fun s=>(dR.d s _).continuousAt))).intervalIntegrable _ _);linarith[iO aD x z,hJ x aD,f0 x b7,l.2.2]
   have k3:qX ((qZ*k)*(sO R-1))<=cR {y:H2 | bA aD y<=j*R+t}:=by
    rw[jP () _ (jC aD _) (HF _)];refine qE ?_ (lintegral_mono_set a9);have k4:=rY qP d9 (fun q _=>(i7 q).hasFDerivWithinAt) j5 (fun y=>qX (rT ((X2 gX () y).det)));rw[k4]
    have k5:∀ q∈S,qX ((1/2:ℝ)*rL (q 0))<=qX |(P₀' q).toLinearMap.det| *qX (rT ((X2 gX () (F q)).det)):=fun q l=>by
     have c4:0<F q 1:=by rw[e0];exact cH _
     have b4:0<rL (q 0):=yY.mpr l.1.1
     rw[j2 q l,iV gX () rfl,fV c4,
      <-wT (by positivity)]
     refine xQ ?_;have he:(1/2:ℝ)<=pX (2*aM (F q)):=by have m9:=(uG.mp (cT.2.2.1 (F q) c4)).1;exact qE (by linarith) (uU (2*aM (F q)))
     have:F q 1^2*rL (q 0)*(pX (2*aM (F q))/F q 1^2)=
      pX (2*aM (F q))*rL (q 0):=by field_simp[c4.ne']
     rw[this];exact qN he (yY.mpr l.1.1).le
    refine qE ?_ (E1 d9 k5)
    let T:ℝ×ℝ≃ᵐ(F2->ℝ):=
     {toFun:=fun p=>![p.1,p.2]
      invFun:=fun q=>(q 0,q 1)
      left_inv:=fun⟨_,_⟩=>rfl
      right_inv:=fun q=>by ext i;fin_cases i<;>rfl
      measurable_toFun:=zO _ fun i=>by fin_cases i<;> [exact BA;exact DV]
      measurable_invFun:=(vO 0).prodMk (vO 1)}
    have k6:zU T (qP.prod qP) qP:=by
     have o:=(N5 fun _=>ℝ).symm
     have k7:(⇑T:ℝ×ℝ->F2->ℝ)=⇑ (BS fun _=>ℝ).symm:=by ext ⟨a,b⟩ i;fin_cases i<;>rfl
     rwa[<-k7] at o
    have Z:T ⁻¹' S=Ioc (0:ℝ) R×ˢΘ:=by ext ⟨r,e⟩;simp[T,S]
    have k8:∫⁻ q in S,qX ((1/2:ℝ)*rL (q 0))∂qP=(∫⁻ r in Ioc (0:ℝ) R,qX ((1/2:ℝ)*rL r)∂qP)*qP Θ:=by
     rw[<-(k6.restrict_preimage_emb T.measurableEmbedding S).lintegral_comp_emb T.measurableEmbedding (fun q=>qX ((1/2:ℝ)*rL (q 0))),Z,<-vL]
     have:(fun z:ℝ×ℝ=>qX ((1/2:ℝ)*rL (T z 0)))=
      fun z=>qX ((1/2:ℝ)*rL z.1)*1:=by ext ⟨r,_⟩;simp[T]
     rw[this,FR (f:=fun r:ℝ=>qX ((1/2:ℝ)*rL r)) (g:=fun _:ℝ=>(1:CZ)) (F5.comp (by fun_prop)).aemeasurable aemeasurable_const];simp
    have k9:∫⁻ r in Ioc (0:ℝ) R,qX ((1/2:ℝ)*rL r)∂qP=qX ((1/2:ℝ)*(sO R-1)):=by
     rw[<-wH
      ((by fun_prop:qJ fun r=>(1/2:ℝ)*rL r).continuousOn.integrableOn_Icc.mono_set
       Z8)
      (sN xJ fun r Q=>
       uN (by norm_num) (yY.mpr Q.1).le),
      <-wB K.le,
      rS,
      qM (fun r _=>C0 r)
       (Real.continuous_sinh.intervalIntegrable _ _),Real.cosh_zero]
    rw[k8,k9];have n0:0<=sO R-1:=X5.mpr (GX R)
    calc
     qX ((qZ*k)*(sO R-1))
     = qX ((1/2:ℝ)*(sO R-1))*
      qX (2*qZ*k):=by
      rw[<-wT (by positivity)];congr 1;ring
     _<=_:=mul_le_mul_right i5 _
   have l0:cR {y:H2 | bA aD y<=j*R+t}≠⊤:=
    (eN aD (show 0<j*R+t by positivity)).2.1
   have l1:0<=(qZ*k)*(sO R-1):=
    uN (by positivity) (X5.mpr (GX R))
   have ht:=wZ l0 k3;rw[xS l1] at ht;exact ht
  have l2:rB (fun R:ℝ=>rG ((cR {y:H2 | bA aD y<=j*R+t}).toReal)/(j*R+t)) rN (nhds fR):=by
   have U:rB (fun R:ℝ=>j*R+t) rN rN:=(GY a1 yZ).atTop_add rU;refine ((mL aD).2.comp U).congr' ?_
   filter_upwards [uC (1:ℝ)] with R K
   dsimp[BT];rw[hO aD (by positivity)]
  have l3:rB (fun R:ℝ=>(rG (qZ*k/4)+R)/(j*R+t)) rN (nhds (1/j)):=by
   have e5:rB (fun R:ℝ=>rG (qZ*k/4)/R+1) rN (nhds (0+1)):=(rU.div_atTop yZ).add rU;have e6:rB (fun R:ℝ=>j+t/R) rN (nhds (j+0)):=(rU (x:=j)).add ((rU (x:=t)).div_atTop yZ);rw[xE] at e5;rw[wK] at e6;refine (e5.div e6 a1.ne').congr' ?_
   filter_upwards [uC (1:ℝ)] with R K
   have l4:0<R:=by linarith
   have l5:0<j*R+t:=by positivity
   have l6:0<j+t/R:=by positivity
   show (rG (qZ*k/4)/R+1)/(j+t/R)=(rG (qZ*k/4)+R)/(j*R+t)
   rw[div_eq_div_iff l6.ne' l5.ne'];field_simp[l4.ne']
  have l7:∀ᶠ R:ℝ in rN,(rG (qZ*k/4)+R)/(j*R+t)<=rG ((cR {y:H2 | bA aD y<=j*R+t}).toReal)/(j*R+t):=by
   filter_upwards [wI (2:ℝ)] with R K
   have b5:pX R/4<=sO R-1:=by
    rw[AD]
    have n1:(4:ℝ)<=pX R:=by
     have o:=uU (R/2);have L:(2:ℝ)<=pX (R/2):=by linarith
     have h3:pX (R/2)*pX (R/2)=pX R:=by rw[<-rC];ring_nf
     nlinarith
    have n2:0<pX (-R):=qF (-R);linarith
   have l8:(qZ*k/4)*pX R<=(cR {y:H2 | bA aD y<=j*R+t}).toReal:=
    qE (by nlinarith[qG b5 (by positivity:0<=qZ*k)])
     (i4 (by linarith))
   refine rR ?_ (by positivity);have e7:0<qZ*k/4:=by positivity
   have l9:rG (qZ*k/4)+R=rG (qZ*k/4*pX R):=by rw[U0 e7.ne' (qF R).ne',zQ]
   rw[l9];exact yJ (J2 e7 (qF R)) l8
  exact R8 l3 l2 l7
 have o:1/cL<=fR:=by
  have m0:rB (fun n:ℕ=>1/(cL+1/((n:ℝ)+1))) rN (nhds (1/cL)):=by have hd:=(rU (x:=cL)).add tF;rw[wK] at hd;exact rU.div hd b6.ne'
  exact R6 m0 (qQ fun n:ℕ=>e9 (cL+1/((n:ℝ)+1)) (EJ cL (one_div_pos.mpr (Nat.cast_add_one_pos n))))
 exact ⟨o,qL ((one_lt_div b6).mpr e8) o⟩
lemma pB (g:aU×ℤ) (w:E3):aT (aW g w)=aT w:=by
 have j:∀(k:ℤ) (u:E3),qR (bK k) (tJ R E3) u/\aG (bK k u)=aG u/\aQ (bK k u)=aQ u/\aP (bK k u)=aP u:=fun k u=>by
  refine ⟨eB fun i=>?_,?_,?_,xT fun i=>by fin_cases i<;>rfl⟩
  · fin_cases i
    · exact (P3 0).hasFDerivAt
    · exact (P3 1).hasFDerivAt
    · exact (P3 2).hasFDerivAt.add_const _
  · ext i;dsimp[aG,bK,aH,bH,bF,aE];simp[xW,xX]
  · ext i;dsimp[aQ,bK,aH,bH,bF,aE];simp[xW,xX]
 have a:∀ u:E3,∃ L:E3 →L[R] E3,qR (aW g) L u/\L (aG u)=aG (aW g u)/\L (aQ u)=aQ (aW g u)/\L (aP u)=aP (aW g u):=fun u=>by
  obtain ⟨L,l,m,n,o,_,_⟩:=iY g.1 u;obtain ⟨p,q,r,x⟩:=j g.2 (bD g.1 u)
  exact ⟨L,((show qR (aW g) _ u from p.comp u l).congr_fderiv (AC _)),by simpa[aW,q] using m,
   by simpa[aW,r] using n,by simpa[aW,x] using o⟩
 have y:∀ t:R,aV (aA t (aW g w)) (qA R (aA t) (aW g w) (aQ (aW g w)))=aV (aA t w) (qA R (aA t) w (aQ w)):=fun t=>by
  obtain ⟨A,B,_,D,_⟩:=a w;obtain ⟨b,E,F,G,H⟩:=a (aA t w);have J:qA R (aA t) (aW g w) (aQ (aW g w))=b (qA R (aA t) w (aQ w)):=by have d:qR (aA t∘aW g) ((qA R (aA t) (aW g w)).comp A) w:=((aN.c.comp (sF.prodMk D3)).differentiable tM (aW g w)).hasFDerivAt.comp w B;have K:qR (aW g∘aA t) (b.comp (qA R (aA t) w)) w:=E.comp w ((aN.c.comp (sF.prodMk D3)).differentiable tM w).hasFDerivAt;have N:aA t∘aW g=aW g∘aA t:=xT (gT g t);rw[N] at d;rw[<-D];exact rP (sE vE (d.unique K)) (aQ w)
  rw[J,gT];set v:=qA R (aA t) w (aQ w);set S:=aV (aA t w) v;refine eV ?_
  conv_lhs=>rw[show v=_ from fX (aA t w) v]
  simp only[zV,vD,F,G,H];rfl
 have e:=(iK (aW g w) (aQ (aW g w))).2.2 0;have O:=(iK w (aQ w)).2.2 0;have P:(fun s=>aV (aA s (aW g w)) (qA R (aA s) (aW g w) (aQ (aW g w))) 2)=fun s=>aV (aA s w) (qA R (aA s) w (aQ w)) 2:=xT fun s=>rP (y s) 2;rw[P] at e;have f:=e.unique O
 have h:∀ u:E3,aV (aA 0 u) (qA R (aA 0) u (aQ u)) 1=1:=fun u=>by
   have Q:aV u (aQ u)=![0,1,0]:=
    eV (by simp:aQ u=(0:R)•aG u+(1:R)•aQ u+(0:R)•aP u)
   rw[aN.z,show aA 0=id from xT aN.z,(uP u).fderiv];exact rP Q 1
 change -aT (aA 0 (aW g w))*aV (aA 0 (aW g w)) (qA R (aA 0) (aW g w) (aQ (aW g w))) 1= -aT (aA 0 w)*aV (aA 0 w) (qA R (aA 0) w (aQ w)) 1 at f;rw[h,h,aN.z,aN.z] at f;linarith
lemma lF (w:E3):|qA R aT w (aG w)|<=40/\|qA R aT w (aQ w)|<=40/\qA R aT w (aP w)=0:=by
 set p:=aE w;have f:0<p 1:=cH w;let d:F2->E2->R:=fun a r=>qA R (fun q=>qA R aM q (S_ a)) r (S_ a)
 have j:∀ a,yS R T_ (d a) p:=fun a=>
  ((((dX f).fderiv_right (m:=T_) (by simp)).clm_apply
   sU).fderiv_right (m:=T_) (by simp)).clm_apply sU
 have y:rI R dQ p:=(((xV.contDiffAt.comp p (sU.mul (dX f))).mul (sU.sub ((((P2 1).contDiff.pow 2).contDiffAt).mul
     ((j 0).add (j 1))))).differentiableAt (by simp))
 have l:qA R aT w=(qA R dQ p).comp (bJ w):=(y.hasFDerivAt.comp w (gY w)).fderiv;have z:qA R aT w (aP w)=0:=by rw[l,sA,(eG w).2.2.1,map_zero]
 have n:pX (-2*aM p)<=2:=by
  have X:=(uG.mp (cT.2.2.1 p f)).1;have k:pX (-2*aM p)<=pX (1/2:R):=sI.mpr (by linarith);have o:=uU (-(1/2:R));have Y:pX (1/2:R)*pX (-(1/2:R))=1:=by rw[<-rC,vT,sM]
  nlinarith[qF (1/2:R)]
 have A:∀ b:F2,p 1* |qA R dQ p (S_ b)|<=5:=fun b=>by
  let e:E2:=S_ b
  have k:=((rQ (-2*aM p)).comp_hasFDerivAt p
   (((dX f).differentiableAt (by simp)).hasFDerivAt.const_mul (-2)))
  have B:=((P2 1).hasFDerivAt (x:=p)).pow 2
  have o:=(uF (-1:R) p).sub
   (B.mul (((j 0).differentiableAt (by simp)).hasFDerivAt.add
    ((j 1).differentiableAt (by simp)).hasFDerivAt))
  have D:qA R dQ p e=pX (-2*aM p)*(-2*qA R aM p e)*(-1-p 1^2*(d 0 p+d 1 p))+pX (-2*aM p)*(-(2*p 1*e 1*(d 0 p+d 1 p)+p 1^2*(qA R (d 0) p e+qA R (d 1) p e))):=by have E:qA R dQ p e=_:=rP (sE vE (k.mul o).fderiv) e;rw[E];simp only[d,add_apply,sub_apply,smul_apply,sJ,rH];norm_num;ring
  rw[D];have Z:=cT.2.2.2.1 p f b;have a0:=cT.2.2.2.2.1 p f 0 0;have a1:=cT.2.2.2.2.1 p f 1 1;have a2:=cT.2.2.2.2.2.1 p f 0 0 b;have a3:=cT.2.2.2.2.2.1 p f 1 1 b
  have a4:|e 1|<=1:=by fin_cases b<;>simp[e]
  have F:p 1^2* |d 0 p+d 1 p|<=1/25:=by have:=tN (d 0 p) (d 1 p);dsimp[d];nlinarith[rD (p 1)]
  have G:|-1-p 1^2*(d 0 p+d 1 p)|<=2:=by
   have s:|p 1^2*(d 0 p+d 1 p)|<=1/25:=by rwa[rF,qU (by positivity)]
   rw[uG];constructor<;>linarith[(uG.mp s).1,(uG.mp s).2]
  have a5:p 1* |pX (-2*aM p)*(-2*qA R aM p e)*(-1-p 1^2*(d 0 p+d 1 p))|<=1/5:=by
   rw[rF,rF,rF,qU (qF _),show |(-2:R)|=2 by norm_num]
   have H:p 1*(pX (-2*aM p)*(2* |qA R aM p e|)* |-1-p 1^2*(d 0 p+d 1 p)|)=(pX (-2*aM p)* |-1-p 1^2*(d 0 p+d 1 p)|)*
     (2*(p 1* |qA R aM p e|)):=by ring
   rw[H]
   have J:pX (-2*aM p)* |-1-p 1^2*(d 0 p+d 1 p)|<=4:=
    qE (rO n G (qO _) (by norm_num)) (by norm_num)
   have K:2*(p 1* |qA R aM p e|)<=1/25:=by dsimp[e];linarith
   exact qE (rO J K (by positivity) (by norm_num)) (by norm_num)
  have a6:p 1* |pX (-2*aM p)*(-(2*p 1*e 1*(d 0 p+d 1 p)+p 1^2*(qA R (d 0) p e+qA R (d 1) p e)))|<=24/5:=by
   rw[rF,B4,qU (qF _)]
   have L:p 1* |2*p 1*e 1*(d 0 p+d 1 p)|<=2/25:=by
    rw[rF,rF,rF,show |(2:R)|=2 by norm_num,qU f]
    have:p 1*(2*p 1* |e 1| * |d 0 p+d 1 p|)=
     2* |e 1| *(p 1^2* |d 0 p+d 1 p|):=by ring
    rw[this];have N:2* |e 1|<=2:=by linarith
    exact qE (rO N F (by positivity) (by norm_num)) (by norm_num)
   have O:p 1* |p 1^2*(qA R (d 0) p e+qA R (d 1) p e)|<=2:=by
    rw[rF,qU (by positivity)]
    have:p 1*(p 1^2* |qA R (d 0) p e+qA R (d 1) p e|)=
     p 1^3* |qA R (d 0) p e+qA R (d 1) p e|:=by ring
    rw[this];have:=qG (tN (qA R (d 0) p e) (qA R (d 1) p e)) (pow_nonneg f.le 3);dsimp[d,e] at this⊢;linarith
   have P:p 1* |2*p 1*e 1*(d 0 p+d 1 p)+p 1^2*(qA R (d 0) p e+qA R (d 1) p e)|<=52/25:=by have t:=qG (tN (2*p 1*e 1*(d 0 p+d 1 p)) (p 1^2*(qA R (d 0) p e+qA R (d 1) p e))) f.le;rw[EA (p 1)] at t;exact qE t (by linarith[L,O])
   have:p 1*(pX (-2*aM p)* |2*p 1*e 1*(d 0 p+d 1 p)+p 1^2*(qA R (d 0) p e+qA R (d 1) p e)|)=pX (-2*aM p)*(p 1* |2*p 1*e 1*(d 0 p+d 1 p)+
    p 1^2*(qA R (d 0) p e+qA R (d 1) p e)|):=by ring
   rw[this];exact qE (rO n P (by positivity) (by norm_num)) (by norm_num)
  have:=qG (tN (pX (-2*aM p)*(-2*qA R aM p e)*(-1-p 1^2*(d 0 p+d 1 p))) (pX (-2*aM p)*(-(2*p 1*e 1*(d 0 p+d 1 p)+p 1^2*(qA R (d 0) p e+qA R (d 1) p e))))) f.le;linarith
 have u:∀ g h:R,|g|<=1->|h|<=1->|qA R dQ p (pX (-aK p)• ![g,h])|<=40:=fun g h Q S=>by
   have T:pX (-aK p)=p 1*pX (-aM p):=by dsimp[aK];rw[neg_sub,zW,rC,vJ f]
   have U:pX (-aM p)<=2:=gQ w
   have V:(pX (-aK p)• ![g,h]:E2)=(pX (-aK p)*g)•S_ 0+
    (pX (-aK p)*h)•S_ 1:=by ext i;fin_cases i<;>simp
   rw[V,zV,vD,vD,rH,rH,T]
   have v:∀(b:F2) (c:R),|c|<=1->|p 1*pX (-aM p)*c*qA R dQ p (S_ b)|<=10:=fun b c W=>by
     rw[rF,rF,rF,qU f,qU (qF _)];have:p 1*pX (-aM p)* |c| * |qA R dQ p (S_ b)|=(pX (-aM p)* |c|)*(p 1* |qA R dQ p (S_ b)|):=by ring
     rw[this]
     have k:pX (-aM p)* |c|<=2:=
      qE (rO U W (qO _) (by norm_num)) (by norm_num)
     exact qE (rO k (A b) (by positivity) (by norm_num)) (by norm_num)
   linarith[tN (p 1*pX (-aM p)*g*qA R dQ p (S_ 0)) (p 1*pX (-aM p)*h*qA R dQ p (S_ 1)),v 0 g Q,v 1 h S]
 refine ⟨?_,?_,z⟩
 · rw[l,sA,(eG w).1];exact u _ _ (uV _) (uA _)
 · rw[l,sA,(eG w).2.1];exact u _ _ (by rw[B4];exact uA _) (uV _)
def cW (r:R):R:=max (19/20) (min (21/20) r)
lemma pC:(∀ r,19/20<=cW r/\cW r<=21/20)/\(∀ a b,|cW a^2-cW b^2|<=3* |a-b|):=by
 have c:∀ r,19/20<=cW r/\cW r<=21/20:=fun r=>
  ⟨sQ _ _,HC (by norm_num) (sD _ _)⟩
 refine ⟨c,fun a b=>?_⟩
 have d:|cW a-cW b|<=|a-b|:=by dsimp[cW];rw[uG];constructor<;>cases AY (21/20:R) a<;>cases AY (21/20:R) b<;>simp only[HG,U8, *]<;>cases AY (19/20:R) (if (21/20:R)<=a then 21/20 else a)<;>simp[max_def]<;>split_ifs<;>linarith[(uG.mp (tE:|a-b|<=|a-b|)).1,(uG.mp (tE:|a-b|<=|a-b|)).2]
 have e:|cW a+cW b|<=3:=by rw[qU (by linarith[(c a).1,(c b).1])];linarith[(c a).2,(c b).2]
 rw[show cW a^2-cW b^2=(cW a+cW b)*(cW a-cW b) by ring,
  rF]
 exact rO e d (qO _) (by norm_num)
def dL (T:R) (w:E3) (s r:R):R:= -(cW r)^2-aT (aA (s-T) w)
lemma eS (T:R) (w:E3):qJ (fun p:R×R=>dL T w p.1 p.2)/\∀ s x y:R,‖dL T w s x-dL T w s y‖<=3*‖x-y‖:=by
 refine ⟨(((qB.max (qB.min xF)).pow 2).neg).sub (fB.continuous.comp (aN.c.continuous.comp ((zT.sub qB).prodMk qB))),fun s x y=>?_⟩;simp only[dL,qI]
 rw[show -(cW x^2)-aT (aA (s-T) w)-
  (-(cW y^2)-aT (aA (s-T) w))= -(cW x^2-cW y^2) by ring,B4]
 exact pC.2 x y
def aZ (T:R) (w:E3):R->R:=
 tP (jR (dL T w) 3 (by norm_num)
  (eS T w).1 (eS T w).2 1)
lemma cX (T:R) (w:E3):aZ T w 0=1/\∀ s,qH (aZ T w) (dL T w s (aZ T w s)) s:=
 rK (jR (dL T w) 3 (by norm_num)
  (eS T w).1 (eS T w).2 1)
lemma eO (T:R) (w:E3) {s:R} (l:0<=s):19/20<=aZ T w s/\aZ T w s<=21/20/\qH (aZ T w) (-(aZ T w s)^2-aT (aA (s-T) w)) s:=by
 obtain ⟨m,e⟩:=cX T w;have f:qJ (aZ T w):=C_ fun q=>(e q).continuousAt
 have n:19/20<=aZ T w s:=by
  by_contra u;push Not at u;let S:Set R:={q∈Icc (0:R) s | 19/20<=aZ T w q};have g:(0:R)∈S:=⟨⟨tE,l⟩,by rw[m];norm_num⟩;have i:CO S:=DB.inter (DW qB f);set b:=sSup S;have c:b∈S:=i.csSup_mem ⟨0,g⟩ ⟨s,fun q a=>a.1.2⟩;have d:b<s:=wR c.1.2 fun h=>by linarith[h▸c.2]
  have v:∀ q∈Ioo b s,aZ T w q<19/20:=fun q a=>by by_contra o;push Not at o;exact U7.mpr (IF (s:=S) ⟨s,fun r j=>j.1.2⟩ ⟨⟨qE c.1.1 a.1.le,a.2.le⟩,o⟩) a.1
  have A:=vU (yI b s) f.continuousOn (fun q _=>(e q).differentiableAt.differentiableWithinAt) (fun q a=>by
    rw[AG] at a;rw[(e q).deriv];dsimp[dL,cW];have k:=v q a;rw[U8 (by linarith),JX k.le]
    linarith[(fC (aA (q-T) w)).2])
   (wD.mpr d.le) (wO.mpr d.le) d.le
  linarith[c.2]
 have p:aZ T w s<=21/20:=by
  by_contra x;push Not at x;let S:Set R:={q∈Icc (0:R) s | aZ T w q<=21/20};have g:(0:R)∈S:=⟨⟨tE,l⟩,by rw[m];norm_num⟩;have i:CO S:=DB.inter (DW f qB);set b:=sSup S;have c:b∈S:=i.csSup_mem ⟨0,g⟩ ⟨s,fun q a=>a.1.2⟩;have d:b<s:=wR c.1.2 fun h=>by linarith[h▸c.2]
  have y:∀ q∈Ioo b s,21/20<aZ T w q:=fun q a=>by by_contra t;push Not at t;exact U7.mpr (IF (s:=S) ⟨s,fun r j=>j.1.2⟩ ⟨⟨qE c.1.1 a.1.le,a.2.le⟩,t⟩) a.1
  have B:=wL (yI b s) f.continuousOn (fun q _=>(e q).differentiableAt.differentiableWithinAt) (fun q a=>by
    rw[AG] at a;rw[(e q).deriv];dsimp[dL,cW];have k:=y q a;rw[HG k.le,M0 (by norm_num)]
    linarith[(fC (aA (q-T) w)).1])
   (wD.mpr d.le) (wO.mpr d.le) d.le
  linarith[c.2]
 have z:cW (aZ T w s)=aZ T w s:=by dsimp[cW];rw[U8 p,M0 n]
 exact ⟨n,p,by simpa[dL,z] using e s⟩
lemma jD (T₁ T₂:R) (w:E3) (s:R):aZ T₁ (aA (T₁-T₂) w) s=aZ T₂ w s:=by
 have b:dL T₁ (aA (T₁-T₂) w)=dL T₂ w:=by ext q r;dsimp[dL];rw[<-aN.a];ring_nf
 exact rP (jS (by norm_num:(0:R)<3) (eS T₂ w).1
  (eS T₂ w).2 ((cX T₁ _).1.trans (cX T₂ w).1.symm)
  (fun q=>b▸(cX T₁ _).2 q) (cX T₂ w).2) s
lemma mN {a b:R} (d:a<=b) {r₁ r₂ k:R->R} (hd₁:∀ s∈Icc a b,qH r₁ (-(r₁ s)^2-k s) s) (hd₂:∀ s∈Icc a b,qH r₂ (-(r₂ s)^2-k s) s) (hb₁:∀ s∈Icc a b,19/20<=r₁ s) (i:∀ s∈Icc a b,19/20<=r₂ s):|r₁ b-r₂ b|<=|r₁ a-r₂ a| *pX (-(19/10)*(b-a)):=by
 let E:R->R:=fun s=>pX ((19/5)*(s-a))*(r₁ s-r₂ s)^2;have e:∀ s∈Icc a b,qH E (pX ((19/5)*(s-a))*((19/5-2*(r₁ s+r₂ s))*(r₁ s-r₂ s)^2)) s:=fun s c=>by have j:=(rQ ((19/5)*(s-a))).scomp s (((rZ s).sub_const a).const_mul (19/5));exact (j.mul (((hd₁ s c).sub (hd₂ s c)).pow 2)).congr_deriv (by simp;ring)
 have l:tG E (Icc a b):=fun s c=>(e s c).continuousAt.continuousWithinAt
 have g:=wL (yI a b) l (fun s c=>(e s (xC c)).differentiableAt.differentiableWithinAt) (fun s c=>by
   have f:=xC c;rw[(e s f).deriv]
   exact K1 (qF _).le
    (B0 (by linarith[hb₁ s f,i s f]) (rD _)))
  (wD.mpr d) (wO.mpr d) d
 simp only[E,N1,vS,sM,yM] at g;refine M3 ?_ (by positivity);rw[mul_pow,<-Real.exp_nat_mul,show ((2:ℕ):R)*(-(19/10)*(b-a))= -(19/5)*(b-a) by push_cast;ring];have h:=qG g (qF (-(19/5)*(b-a))).le
 rw[<-uL,<-rC,show -(19/5)*(b-a)+19/5*(b-a)=0 by ring,
  sM,yM] at h
 rw[U5,tO];exact h
def bP (T:R) (w:E3):R:=aZ T w T
lemma kD {T₁ T₂:R} (c:0<=T₁) (f:T₁<=T₂) (w:E3):|bP T₂ w-bP T₁ w|<=(1/10)*pX (-(19/10)*T₁):=by
 have d:=mN c (r₁:=fun s=>aZ T₂ w (s+(T₂-T₁))) (r₂:=aZ T₁ w) (k:=fun s=>aT (aA (s-T₁) w)) (fun s a=>by
   have h:qH (fun q=>aZ T₂ w (q+(T₂-T₁))) _ s:=
    ((eO T₂ w (s:=s+(T₂-T₁)) (by linarith[a.1])).2.2).comp s
     ((rZ s).add_const (T₂-T₁))
   exact h.congr_deriv (by rw[show s+(T₂-T₁)-T₂=s-T₁ by ring];ring))
  (fun s a=>(eO T₁ w a.1).2.2)
  (fun s a=>(eO T₂ w (by linarith[a.1])).1)
  (fun s a=>(eO T₁ w a.1).1)
 have e:|aZ T₂ w (0+(T₂-T₁))-aZ T₁ w 0|<=1/10:=by
  have b:=eO T₂ w (s:=0+(T₂-T₁)) (by linarith)
  rw[(cX T₁ w).1,uG];constructor<;>linarith[b.1,b.2]
 simpa[bP,tZ,show T₁+(T₂-T₁)=T₂ by ring] using
  qE d (qN e (qF _).le)
lemma mO (w:E3):IS (fun n:ℕ=>bP (n:R) w):=by
 rw[P5];intro b i;obtain ⟨N,d⟩:=D4 (max 0 (-rG (10*b)));refine ⟨N,fun m e n f=>?_⟩
 have c:(1/10)*pX (-(19/10)*(min m n:ℕ))<b:=by
  have g:(N:R)<=((min m n:ℕ):R):=by exact_mod_cast IG e f
  have j:-rG (10*b)<((min m n:ℕ):R):=qL (qV (sX _ _) d) g;have h:-(19/10:R)*((min m n:ℕ):R)<rG (10*b):=by have:(0:R)<=((min m n:ℕ):R):=tW _;linarith
  have:=Real.exp_lt_exp.mpr h;rw[vJ (by positivity)] at this;linarith
 rw[sK];rcases AY m n with a | a
 · rw[I3]
   exact qV (kD (tW m) (by exact_mod_cast a) w)
    (by simpa[HG a] using c)
 · exact qV (kD (tW n) (by exact_mod_cast a) w)
    (by simpa[U8 a] using c)
def aI (w:E3):R:=tP (zB (mO w))
lemma gA (w:E3):rB (fun n:ℕ=>bP (n:R) w) rN (nhds (aI w)):=rK (zB (mO w))
lemma mP {T:R} (a:0<=T) (w:E3):|bP T w-aI w|<=(1/10)*pX (-(19/10)*T):=by
 obtain ⟨N,b⟩:=D4 T;refine R6 ((gA w).const_sub (bP T w)).abs ?_
 filter_upwards [wI N] with n c
 rw[I3];exact kD a (qE b.le (by exact_mod_cast c)) w
lemma dF (w:E3):19/20<=aI w/\aI w<=21/20:=⟨EN (gA w) (qQ fun n=>(eO (n:R) w (tW n)).1),R6 (gA w) (qQ fun n=>(eO (n:R) w (tW n)).2.1)⟩
lemma jE (g:aU×ℤ) (w:E3):aI (aW g w)=aI w:=by
 have a:∀ T:R,aZ T (aW g w)=aZ T w:=fun T=>by
  have b:dL T (aW g w)=dL T w:=by ext s r;simp[dL,gT,pB]
  exact jS (by norm_num:(0:R)<3) (eS T w).1
   (eS T w).2 ((cX T _).1.trans (cX T w).1.symm)
   (fun s=>b▸(cX T _).2 s) (cX T w).2
 exact C9 (gA (aW g w))
  ((gA w).congr fun n=>by simp[bP,a])
lemma pD (k:ℤ) (w:E3):aI (bK k w)=aI w:=by
 have:bK k w=aW (1,k) w:=by
  dsimp[aW];congr 1
  have b:bD 1 w=w:=by
   ext i;fin_cases i
   · change (aC 1 (aS w)).1.re=w 0;rw[dH];simp[aS]
   · change rG (aC 1 (aS w)).1.im=w 1;rw[dH];have c:(aS w).1.im=pX (w 1):=by simp[aS,V9]
     rw[c,zQ]
   · change w 2+cN 1 (aS w).1=w 2;have a:(1:aU).1=eJ:=rfl;have d:bC (1:aU).1 1 0=0:=by rw[a];simp[bC,dN,eP,eJ]
     have e:bC (1:aU).1 1 1=1:=by rw[a];simp[bC,dN,eP,eJ]
     dsimp[cN];rw[d,e];simp
  exact b.symm
 rw[this,jE]
lemma pE {T:R} (r:0<=T) (g:E3):∃ M:R,0<M/\∀ b∈vF g 1,∀ a∈vF g 1,∀ s∈Icc (0:R) T,|aZ T b s-aZ T a s|<=M*‖b-a‖:=by
 let d:R->E3->R:=fun s w=>aT (aA (s-T) w)
 have j:sS R 1 (fun p:R×E3=>d p.1 p.2):=
  (fB.of_le (by simp)).comp (aN.c.comp
   ((AI.sub sF).prodMk V2))
 have t:qJ (fun p:R×E3=>qA R (d p.1) p.2):=by
  have:(fun p:R×E3=>qA R (d p.1) p.2)=fun p=>(qA R (fun q:R×E3=>d q.1 q.2) p).comp (C4 R R E3):=by ext ⟨s,w⟩ v;have h:=((j.differentiable tM (s,w)).hasFDerivAt.comp w ((uF s w).prodMk (uP w))).fderiv;exact rP (sE vE h) v
  rw[this];exact ((yP R E3 (R×E3) R).flip (C4 R R E3)).continuous.comp (j.continuous_fderiv tM)
 have u:Q6 (Icc (-T) T×ˢvF g 1):=xI.prod (wS g 1);obtain ⟨m,z⟩:=u.exists_bound_of_continuousOn t.norm.continuousOn;set e:R:=max m 1;have H:0<e:=qL uR (sX _ _);refine ⟨e*(T+1)*pX (3*T),by positivity,fun b A a B s i=>?_⟩
 have D:∀ q,|q|<=T->|d q b-d q a|<=e*‖b-a‖:=fun q k=>by
  have E:=uH (f:=d q) (C:=e) (fun w _=>(j.comp (sF.prodMk D3)).differentiable tM w)
   (fun w F=>qE (by simpa only[norm_norm] using z (q,w) ⟨uG.mp k,F⟩) (sQ m 1))
   (V3 g 1) B A
  simpa[qI] using E
 have n:qJ (aZ T b):=C_ fun q=>((cX T b).2 q).continuousAt;have o:qJ (aZ T a):=C_ fun q=>((cX T a).2 q).continuousAt
 have l:=gP (G:=R) (F₁:=dL T b) (F₂:=dL T a) (γ₁:=aZ T b) (γ₂:=aZ T a) (L:=3) (ε:=e*‖b-a‖) (T:=T)
  (by norm_num) (by positivity) r n o
  (cX T b).2 (cX T a).2
  ((eS T b).1.comp (qS.prodMk n))
  ((eS T a).1.comp (qS.prodMk o))
  (fun q _ x y=>(eS T b).2 q x y)
  (fun q k=>by
   dsimp only[dL];rw[qI,show -(cW (aZ T a q)^2)-aT (aA (q-T) b)-(-(cW (aZ T a q)^2)-aT (aA (q-T) a))=
    -(d q b-d q a) by ring,B4]
   exact D q k) (uG.mpr ⟨by linarith[i.1],i.2⟩)
 rw[(cX T b).1,(cX T a).1,N1,norm_zero,xE,qI] at l;rw[tL i.1] at l;refine qE l ?_
 calc
  e*‖b-a‖*s*pX (3*s)
  <= e*‖b-a‖*(T+1)*pX (3*T):=
   rO (qG (by linarith[i.2]) (by positivity))
    (sI.mpr (by linarith[i.2])) (qF _).le (by positivity)
  _=e*(T+1)*pX (3*T)*‖b-a‖:=by ring
def hQ (T:R) (w v:E3):R:= - ∫ s in (0:R)..T,pX (-2*∫ q in s..T,aZ T w q)*qA R aT (aA (s-T) w) (qA R (aA (s-T)) w v)
def cJ (T:R) (w:E3):E3 →L[R] R:=∑ i:F3,(hQ T w (S_ i))•pZ i
lemma kE (T:R):qJ (fun p:R×E3=>pX (-2*∫ q in p.1..T,aZ T p.2 q))/\qJ (fun p:R×E3=>(qA R aT (aA (p.1-T) p.2)).comp (qA R (aA (p.1-T)) p.2)):=by
 have E:qJ (fun p:R×E3=>(qA R aT (aA (p.1-T) p.2)).comp (qA R (aA (p.1-T)) p.2)):=by
  let g:R->E3->R:=fun s w=>aT (aA (s-T) w)
  have F:sS R 1 (fun p:R×E3=>g p.1 p.2):=
   (fB.of_le (by simp)).comp (aN.c.comp
    ((AI.sub sF).prodMk V2))
  have z:(fun p:R×E3=>(qA R aT (aA (p.1-T) p.2)).comp (qA R (aA (p.1-T)) p.2))=fun p=>(qA R (fun q:R×E3=>g q.1 q.2) p).comp (C4 R R E3):=by
   ext ⟨s,w⟩ v;have H:=((F.differentiable tM (s,w)).hasFDerivAt.comp w ((uF s w).prodMk (uP w))).fderiv
   have J:=((fB.differentiable (by norm_num) (aA (s-T) w)).hasFDerivAt.comp w
    ((aN.c.comp (sF.prodMk D3)).differentiable tM w).hasFDerivAt).fderiv
   exact rP (sE vE (J.symm.trans H)) v
  rw[z];exact ((yP R E3 (R×E3) R).flip (C4 R R E3)).continuous.comp (F.continuous_fderiv tM)
 refine ⟨sC.comp (qB.mul ?_),E⟩;refine C_ fun⟨s₀,w₀⟩=>vB.mpr fun ε a5=>?_;set d:=max |T| (|s₀|+1);have W:0<d:=qL (by positivity) (sX _ _);have l:∀ w,qJ (aZ T w):=fun w=>C_ fun q=>((cX T w).2 q).continuousAt;let g:R->E3->R:=fun s w=>aT (aA (s-T) w);obtain ⟨A,X⟩:=((xI (a:= -d) (b:=d)).prod (wS w₀ 1)).exists_bound_of_continuousOn E.norm.continuousOn;set h:=max A 1;have a6:0<h:=qL uR (sX _ _);set M:=h*(d+1)*pX (3*d);have Y:0<M:=by positivity
 have Z:∀ w∈vF w₀ 1,∀ q∈Icc (-d) d,|aZ T w q-aZ T w₀ q|<=M*‖w-w₀‖:=fun w hw q i=>by
  have a0:∀ e∈Icc (-d) d,|g e w-g e w₀|<=h*‖w-w₀‖:=fun e B=>by
   have K:∀ u,qR (g e) ((qA R aT (aA (e-T) u)).comp (qA R (aA (e-T)) u)) u:=fun u=>
    (fB.differentiable (by norm_num) _).hasFDerivAt.comp u
     ((aN.c.comp (sF.prodMk D3)).differentiable tM u).hasFDerivAt
   have hm:=uH (f:=g e) (C:=h) (fun u _=>(K u).differentiableAt) (fun u m=>by
     rw[(K u).fderiv];have hb:‖(qA R aT (aA (e-T) u)).comp (qA R (aA (e-T)) u)‖<=A:=by simpa only[norm_norm] using X (e,u) ⟨B,m⟩
     exact qE hb (sQ A 1))
    (V3 w₀ 1) (wJ tI) hw
   simpa[qI] using hm
  have N:qJ (aZ T w):=C_ fun r=>((cX T w).2 r).continuousAt;have O:qJ (aZ T w₀):=C_ fun r=>((cX T w₀).2 r).continuousAt
  have P:=gP (G:=R) (F₁:=dL T w) (F₂:=dL T w₀) (γ₁:=aZ T w) (γ₂:=aZ T w₀) (L:=3) (ε:=h*‖w-w₀‖) (T:=d)
   (by norm_num) (by positivity) W.le N O
   (cX T w).2 (cX T w₀).2
   ((eS T w).1.comp (qS.prodMk N))
   ((eS T w₀).1.comp (qS.prodMk O))
   (fun e _ x y=>(eS T w).2 e x y)
   (fun e B=>by
    dsimp only[dL];rw[qI]
    rw[show -(cW (aZ T w₀ e)^2)-aT (aA (e-T) w)-
     (-(cW (aZ T w₀ e)^2)-aT (aA (e-T) w₀))= -(g e w-g e w₀) by ring,B4]
    exact a0 e (uG.mp B)) (uG.mpr i)
  rw[(cX T w).1,(cX T w₀).1,N1,norm_zero,xE,qI] at P;have a7:|q|<=d:=uG.mpr i;refine qE P ?_
  have:h*‖w-w₀‖* |q| *pX (3* |q|)<=h*‖w-w₀‖*(d+1)*pX (3*d):=
   rO (qG (by linarith) (by positivity))
    (sI.mpr (by linarith)) (qF _).le (by positivity)
  dsimp[M];linarith
 obtain ⟨a1,a2⟩:=(xI (a:= -d) (b:=d)).exists_bound_of_continuousOn (l w₀).continuousOn;set j:=max a1 1;have Q:0<j:=qL uR (sX _ _);set n:=min 1 (min (ε/(4*j)) (ε/(4*M*(2*d+1))));refine ⟨n,by positivity,fun⟨s,w⟩ S=>?_⟩;have D:|s-s₀|<n:=by simpa[sK] using qV (sQ _ _) S
 have U:‖w-w₀‖<n:=by simpa[tA] using qV (sX _ _) S
 have k:s∈Icc (-d) d:=by
  have:|s₀|+1<=d:=sX _ _;have:n<=1:=sD _ _
  exact ⟨by linarith[(uG.mp D.le).1,AZ s₀],
            by linarith[(uG.mp D.le).2,H0 s₀]⟩
 have V:s₀∈Icc (-d) d:=by have:|s₀|+1<=d:=sX _ _;exact ⟨by linarith[AZ s₀],by linarith[H0 s₀]⟩
 have o:T∈Icc (-d) d:=by have:|T|<=d:=sQ _ _;exact ⟨by linarith[AZ T],by linarith[H0 T]⟩
 have H:|(∫ q in s..T,aZ T w q)- ∫ q in s..T,aZ T w₀ q|<ε/2:=by
  rw[<-tH ((l w).intervalIntegrable _ _) ((l w₀).intervalIntegrable _ _)]
  have t:=qT (a:=s) (b:=T) (C:=M*‖w-w₀‖) (f:=fun q=>aZ T w q-aZ T w₀ q) fun q i=>by
    rw[qI];have:=xR i
    exact Z w (tC.mpr (by
      simpa[tA] using (qL U (sD _ _)).le)) q
      ⟨qE (IG k.1 o.1) this.1,qE this.2 (HC k.2 o.2)⟩
  rw[qI] at t;have a8:|T-s|<=2*d:=uG.mpr ⟨by linarith[k.2,o.1],by linarith[k.1,o.2]⟩;have a3:‖w-w₀‖<ε/(4*M*(2*d+1)):=qL U (qE (sB _ _) (sB _ _));have:=vQ a3 (show 0<M*(2*d+1) by positivity);have z:M*(2*d+1)*(ε/(4*M*(2*d+1)))=ε/4:=by field_simp[Y.ne',(show (0:R)<2*d+1 by positivity).ne']
  exact qV t (qV
   (qG (show |T-s|<=2*d+1 by linarith) (by positivity))
   (by linarith))
 have J:|(∫ q in s..T,aZ T w₀ q)- ∫ q in s₀..T,aZ T w₀ q|<ε/2:=by
  have a9:=rX ((l w₀).intervalIntegrable (μ:=qP) s s₀) ((l w₀).intervalIntegrable (μ:=qP) s₀ T)
  rw[show (∫ q in s..T,aZ T w₀ q)- ∫ q in s₀..T,aZ T w₀ q=
   ∫ q in s..s₀,aZ T w₀ q by linarith]
  have t:=qT (a:=s) (b:=s₀) (C:=j) (f:=aZ T w₀) fun q i=>by have m:=xR i;exact qE (a2 q ⟨qE (IG k.1 V.1) m.1,qE m.2 (HC k.2 V.2)⟩) (sQ _ _)
  rw[qI,I3] at t;have a4:|s-s₀|<ε/(4*j):=qL D (qE (sB _ _) (sD _ _));have:=vQ a4 Q;have z:j*(ε/(4*j))=ε/4:=by field_simp[Q.ne']
  linarith
 rw[sK];linarith[abs_sub_le (∫ q in s..T,aZ T w q) (∫ q in s..T,aZ T w₀ q) (∫ q in s₀..T,aZ T w₀ q)]
lemma mQ (T:R) (w v:E3):cJ T w v=hQ T w v:=by
 obtain ⟨f,h⟩:=kE T;have hi:∀ u:E3,sZ (fun s=>pX (-2*∫ q in s..T,aZ T w q)*((qA R aT (aA (s-T) w)).comp (qA R (aA (s-T)) w)) u) qP 0 T:=fun u=>(((f.comp (qS.prodMk qB)).mul ((h.comp (qS.prodMk qB)).clm_apply qB)).intervalIntegrable _ _);have k:v=∑ i:F3,v i•S_ i:=by ext j;simp[CA,A2]
 dsimp[cJ,hQ];simp only[AU,add_apply,smul_apply,sJ,rH];rw[show ∀ a b c x y z:R, -a*x+ -b*y+ -c*z= -(x*a+y*b+z*c) by intros;ring];congr 1
 conv_rhs=>rw[k]
 have e:(fun s=>pX (-2*∫ q in s..T,aZ T w q)*qA R aT (aA (s-T) w) (qA R (aA (s-T)) w (∑ i:F3,v i•S_ i)))=fun s=>∑ i:F3,v i*(pX (-2*∫ q in s..T,aZ T w q)*((qA R aT (aA (s-T) w)).comp (qA R (aA (s-T)) w)) (S_ i)):=by ext s;simp only[map_sum,vD,rH,sA,HU];congr 1;ext i;ring
 simp only[AU,sA] at e⊢;dsimp only[sA] at hi;let g:F3->R->R:=fun i s=>pX (-2*∫ q in s..T,aZ T w q)*qA R aT (aA (s-T) w) (qA R (aA (s-T)) w (pY i (1:R)));have d:∀ i,sZ (g i) qP 0 T:=fun i=>hi (pY i (1:R))
 have l:(∫ s in (0:R)..T,(v 0*g 0 s+v 1*g 1 s+v 2*g 2 s))=v 0*(∫ s in (0:R)..T,g 0 s)+v 1*(∫ s in (0:R)..T,g 1 s)+v 2*(∫ s in (0:R)..T,g 2 s):=by
  have m:=K6 ((d 0).const_mul (v 0)) ((d 1).const_mul (v 1));have n:=K6 (((d 0).const_mul (v 0)).add ((d 1).const_mul (v 1))) ((d 2).const_mul (v 2))
  exact n.trans (by rw[m,rS,
   rS,rS])
 exact l.symm.trans (tB fun s _=>(rP e s).symm)
lemma pF (T:R):qJ (cJ T):=by
 obtain ⟨m,n⟩:=kE T
 have d:∀ i:F3,qJ (fun w=>(hQ T w (S_ i))•P3 i):=fun i=>by
  refine LC (M:=R) ?_ (qB:qJ fun _:E3=>P3 i);dsimp[hQ];refine LO ?_;have g:qJ (fun p:R×E3=>pX (-2*∫ q in p.1..T,aZ T p.2 q)*((qA R aT (aA (p.1-T) p.2)).comp (qA R (aA (p.1-T)) p.2)) (S_ i)):=m.mul (n.clm_apply qB);refine C_ fun c=>vB.mpr fun e v=>?_
  obtain ⟨o,r,t⟩:=xD.mp ((DX.prod (wS c 1)).uniformContinuousOn_of_continuous
    g.continuousOn) (e/(|T|+1)) (by positivity)
  refine ⟨min o 1,D8 r uR,fun w h=>?_⟩;rw[sK];have j:∀ u:E3,sZ (fun s=>pX (-2*∫ q in s..T,aZ T u q)*qA R aT (aA (s-T) u) (qA R (aA (s-T)) u (S_ i))) qP 0 T:=fun u=>(g.comp (qS.prodMk qB)).intervalIntegrable (μ:=qP) 0 T;rw[<-tH (j w) (j c)]
  have k:=qT (a:=0) (b:=T) (C:=e/(|T|+1)) (f:=fun s=>(pX (-2*∫ q in s..T,aZ T w q)*qA R aT (aA (s-T) w) (qA R (aA (s-T)) w (S_ i))-pX (-2*∫ q in s..T,aZ T c q)*qA R aT (aA (s-T) c) (qA R (aA (s-T)) c (S_ i)))) fun s l=>by
    rw[qI]
    exact (show |pX (-2*∫ q in s..T,aZ T w q)*((qA R aT (aA (s-T) w)).comp (qA R (aA (s-T)) w)) (S_ i)-pX (-2*∫ q in s..T,aZ T c q)*((qA R aT (aA (s-T) c)).comp (qA R (aA (s-T)) c)) (S_ i)|<e/(|T|+1) by
     simpa[sK] using t (s,w) ⟨xR l,tC.mpr (qL h (sB _ _)).le⟩ (s,c) ⟨xR l,wJ tI⟩
      (by simpa[L5] using qL h (sD _ _))).le
  rw[qI,tZ] at k;refine qV k ?_;rw[uM,uK (by positivity)];nlinarith[qO T]
 unfold cJ;simp only[AU];exact ((d 0).add (d 1)).add (d 2)
lemma mR {T:R} (o:0<=T) (d:E3):qR (bP T) (cJ T d) d:=by
 rw[R2,yQ];intro e a9;obtain ⟨M,O,P⟩:=pE o d;obtain ⟨hE,r⟩:=kE T;let l:R->E3->R:=fun s w=>aT (aA (s-T) w)
 have z:∀ s w,qR (l s) ((qA R aT (aA (s-T) w)).comp (qA R (aA (s-T)) w)) w:=fun s w=>
  (fB.differentiable (by norm_num) _).hasFDerivAt.comp w
   ((aN.c.comp (sF.prodMk D3)).differentiable tM w).hasFDerivAt
 obtain ⟨B,b0,Q⟩:=xD.mp ((xI (a:=0) (b:=T)|>.prod (wS d 1)).uniformContinuousOn_of_continuous r.continuousOn)
  (e/(2*(T+1))) (by positivity)
 set D:=min 1 (min B (e/(2*(T+1)*M^2)))
 filter_upwards [vA d (by positivity:0<D)] with w S
 set h:=w-d;have b1:w=d+h:=by simp[h]
 have t:‖h‖<D:=by simpa[A3,tA,h] using S
 have E:w∈vF d 1:=tC.mpr
  (by simpa[tA,h] using (qL t (sD _ _)).le)
 have m:qJ (aZ T d):=C_ fun s=>((cX T d).2 s).continuousAt;let A:R->R:=fun s=>2*∫ q in (0:R)..s,aZ T d q;have F:∀ s,qH A (2*aZ T d s) s:=fun s=>(tK (m.intervalIntegrable _ _) (m.stronglyMeasurableAtFilter qP _) m.continuousAt).const_mul 2;have G:qJ A:=C_ fun s=>(F s).continuousAt;let i:R->R:=fun s=>aZ T w s-aZ T d s;let g:R->R:=fun s=>pX (A s)*i s+∫ q in (0:R)..s,pX (A q)*qA R aT (aA (q-T) d) (qA R (aA (q-T)) d h)
 let k:R->R:=fun s=>l s w-l s d-
  qA R aT (aA (s-T) d) (qA R (aA (s-T)) d h)
 have v:qJ (fun q=>pX (A q)*qA R aT (aA (q-T) d) (qA R (aA (q-T)) d h)):=(sC.comp G).mul ((r.comp (qS.prodMk qB)).clm_apply qB);have U:∀ s∈Icc (0:R) T,qH g (pX (A s)*(-(i s)^2-k s)) s:=fun s j=>by have x:=((rQ (A s)).comp s (F s)).mul (((eO T w j.1).2.2).sub ((eO T d j.1).2.2));have y:=tK (v.intervalIntegrable (μ:=qP) 0 s) (v.stronglyMeasurableAtFilter qP (nhds s)) v.continuousAt;exact (x.add y).congr_deriv (by dsimp[i,k,l];ring)
 have V:qJ (fun s=>pX (A s)*(-(i s)^2-k s)):=by have W:qJ (aZ T w):=C_ fun s=>((cX T w).2 s).continuousAt;have H:∀ u,qJ (fun s=>l s u):=fun u=>fB.continuous.comp (aN.c.continuous.comp ((qS.sub qB).prodMk qB));exact (sC.comp G).mul (((W.sub m).pow 2).neg.sub (((H w).sub (H d)).sub ((r.comp (qS.prodMk qB)).clm_apply qB)))
 have X:=qM
  (fun s j=>U s (by rwa[L9 o] at j)) (V.intervalIntegrable 0 T)
 have Y:g 0=0:=by simp[g,i,(cX T w).1,(cX T d).1]
 have Z:bP T w-bP T d-cJ T d h=pX (-A T)*g T:=by
  rw[mQ];dsimp[hQ,g,i,bP];rw[EA,<-uL,<-rC,E0,sM,yM,<-rS];have b2:∫ q in (0:R)..T,pX (-A T)*(pX (A q)*qA R aT (aA (q-T) d) (qA R (aA (q-T)) d h))=∫ q in (0:R)..T,pX (-2*∫ p in q..T,aZ T d p)*qA R aT (aA (q-T) d) (qA R (aA (q-T)) d h):=tB fun q _=>by rw[<-uL,<-rC];congr 2;dsimp[A];have:=rX (m.intervalIntegrable (μ:=qP) 0 q) (m.intervalIntegrable (μ:=qP) q T);linarith
  linarith
 rw[qI,Z,<-tZ (g T),<-Y,<-X,<-rS]
 have a0:∀ s∈Icc (0:R) T,|pX (-A T)*(pX (A s)*(-(i s)^2-k s))|<=(e/(T+1))*‖h‖:=fun s j=>by
  rw[<-uL,<-rC,rF,qU (qF _)]
  have a1:pX (-A T+A s)<=1:=Real.exp_le_one_iff.mpr (by
    dsimp[A];have:=rX (m.intervalIntegrable (μ:=qP) 0 s) (m.intervalIntegrable (μ:=qP) s T)
    have b3:0<=∫ q in s..T,aZ T d q:=zS j.2 fun q hq=>
      qE (by norm_num) (eO T d (qE j.1 hq.1)).1
    linarith)
  have b4:(i s)^2<=(e/(2*(T+1)))*‖h‖:=by
   have x:=P w E d (wJ tI) s j;have y:(i s)^2<=(M^2*‖h‖)*‖h‖:=by have:=P9 (qO (i s)) x;rw[<-sq,U5] at this;dsimp[i,h] at this⊢;linarith[show M*‖h‖*(M*‖h‖)=M^2*‖h‖*‖h‖ by ring]
   refine qE y (qN ?_ (tD h));have a2:‖h‖<=e/(2*(T+1)*M^2):=(qL t (qE (sB _ _) (sB _ _))).le;have:=qG a2 (rD M);have b5:M^2*(e/(2*(T+1)*M^2))=e/(2*(T+1)):=by field_simp[O.ne']
   linarith
  have b6:|k s|<=(e/(2*(T+1)))*‖h‖:=by
   set n:=(qA R aT (aA (s-T) d)).comp (qA R (aA (s-T)) d)
   have J:=uH (f:=fun u=>l s u-n u) (s:=vF d (min 1 ‖h‖)) (C:=e/(2*(T+1))) (fun u _=>((z s u).sub n.hasFDerivAt).differentiableAt) (fun u K=>by
     have a3:qA R (fun q=>l s q-n q) u=_:=((z s u).sub n.hasFDerivAt).fderiv;refine le_of_eq_of_le (sE norm a3) ?_;have a4:dist u d<=1:=qE (tC.mp K) (sD _ _);have a5:dist u d<B:=qV (qE (tC.mp K) (sB _ _)) (qL t (qE (sB _ _) (sD _ _)))
     have L:=Q (s,u) ⟨j,a4⟩ (s,d) ⟨j,wJ tI⟩
      (by simpa[L5] using a5)
     rw[tA] at L;exact L.le)
    (V3 _ _) (wJ (by positivity))
    (tC.mpr (IG (tC.mp E)
     (by simp[tA,h])))
   rw[qI] at J;have a6:|k s|=|l s w-n w-(l s d-n d)|:=by dsimp only[k,h,n];simp only[FW,sA];congr 1;ring
   rw[a6];exact J
  have a7:|-(i s)^2-k s|<=(e/(T+1))*‖h‖:=by
   have:|-(i s)^2-k s|<=(i s)^2+|k s|:=by rw[show -(i s)^2-k s= -((i s)^2+k s) by ring,B4];exact qE (tN _ _) (by rw[tL (rD _)])
   have b7:e/(2*(T+1))*‖h‖+e/(2*(T+1))*‖h‖=e/(T+1)*‖h‖:=by
    have a8:T+1≠0:=by positivity
    field_simp[a8];ring
   linarith
  exact qE (rO a1 a7 (qO _) tI) (by linarith)
 have N:=qT (a:=0) (b:=T) (C:=(e/(T+1))*‖h‖) (f:=fun s=>pX (-A T)*(pX (A s)*(-(i s)^2-k s))) fun s j=>by rw[DC o] at j;rw[qI];exact a0 s ⟨j.1.le,j.2⟩
 rw[qI,tZ,tL o] at N;refine qE N ?_;have:e/(T+1)*T<=e:=by rw[uM,wN (by positivity)];nlinarith
 calc
  e/(T+1)*‖h‖*T=(e/(T+1)*T)*‖h‖:=by ring
  _<=e*‖h‖:=qN this (tD h)
def dC (w v:E3):R:=|aV w v 0|+|aV w v 1|+|aV w v 2|
lemma mS {B:R} (p:0<B) {w:E3} (q:|w 1|<=B) (v:E3):dC w v<=60*pX B*‖v‖:=by
 have e:=M5 p.le
 have f:pX (aH w)<=2:=by
  have x:=(uG.mp (cT.2.2.1 _ (cH w))).2
  have y:pX (aH w)<=pX (1/2:R):=
   sI.mpr (by dsimp[aH];linarith)
  have g:=uU (-(1/2:R));have z:pX (1/2:R)*pX (-(1/2:R))=1:=by rw[<-rC,vT,sM]
  nlinarith[qF (1/2:R)]
 have r:(pX (w 1))⁻¹<=pX B:=by rw[<-L4];exact sI.mpr (by linarith[(uG.mp q).1])
 have c:∀ i:F3,|v i|<=‖v‖:=fun i=>by simpa using vZ v i
 have h:|v 0/pX (w 1)|<=pX B*‖v‖:=by rw[xH,rF,qU (JJ.mpr (qF _)),tO];exact rO r (c 0) (qO _) (by positivity)
 have j:=qE (c 1) (W4 (tD v) e)
 have b:|aV w v 0|<=4*pX B*‖v‖/\|aV w v 1|<=4*pX B*‖v‖:=by
  constructor
  · change |pX (aH w)*(v 0/pX (w 1)*qD (w 2)+v 1*qC (w 2))|<=_;rw[rF,qU (qF _)]
    have s:|v 0/pX (w 1)*qD (w 2)|<=pX B*‖v‖:=by
     rw[rF];exact qE (rO h (uV _)
      (qO _) (by positivity)) (by linarith)
    have a:|v 1*qC (w 2)|<=pX B*‖v‖:=by
     rw[rF];exact qE (rO j (uA _)
      (qO _) (by positivity)) (by linarith)
    have a:|v 0/pX (w 1)*qD (w 2)+v 1*qC (w 2)|<=2*pX B*‖v‖:=by linarith[tN (v 0/pX (w 1)*qD (w 2)) (v 1*qC (w 2))]
    exact qE (rO f a (qO _) (by norm_num)) (by linarith)
  · change |pX (aH w)*(-(v 0/pX (w 1))*qC (w 2)+v 1*qD (w 2))|<=_;rw[rF,qU (qF _)]
    have a:|-(v 0/pX (w 1))*qC (w 2)|<=pX B*‖v‖:=by
     rw[rF,B4];exact qE (rO h (uA _)
      (qO _) (by positivity)) (by linarith)
    have s:|v 1*qD (w 2)|<=pX B*‖v‖:=by
     rw[rF];exact qE (rO j (uV _)
      (qO _) (by positivity)) (by linarith)
    have a:|-(v 0/pX (w 1))*qC (w 2)+v 1*qD (w 2)|<=2*pX B*‖v‖:=by linarith[tN (-(v 0/pX (w 1))*qC (w 2)) (v 1*qD (w 2))]
    exact qE (rO f a (qO _) (by norm_num)) (by linarith)
 have k:|aG w 2|<=6/\|aQ w 2|<=6:=by
  have l:|pX (w 1)*bH w|<=1:=by rw[rF,qU (qF _)];exact qE (cT.2.2.2.1 _ (cH w) 0) (by norm_num)
  have m:|pX (w 1)*bF w|<=1:=by rw[rF,qU (qF _)];exact qE (cT.2.2.2.1 _ (cH w) 1) (by norm_num)
  have n:|pX (w 1)*bF w-1|<=2:=
   uG.mpr ⟨by linarith[(uG.mp m).1],by linarith[(uG.mp m).2]⟩
  have o:pX (-aH w)<=2:=gQ w;refine ⟨?_,?_⟩
  · dsimp[aG];rw[rF,qU (qF _)]
    have t:|-(pX (w 1)*bH w)*qC (w 2)|<=1:=by
     rw[rF,B4];exact qE (rO l (uA _)
      (qO _) tI) (by norm_num)
    have u:|(pX (w 1)*bF w-1)*qD (w 2)|<=2:=by
     rw[rF];exact qE (rO n (uV _)
      (qO _) (by norm_num)) (by norm_num)
    have d:|-(pX (w 1)*bH w)*qC (w 2)+(pX (w 1)*bF w-1)*qD (w 2)|<=3:=
     qE (tN _ _) (by linarith)
    exact qE (rO o d (qO _) (by norm_num)) (by norm_num)
  · dsimp[aQ];rw[rF,qU (qF _)]
    have t:|-(pX (w 1)*bH w)*qD (w 2)|<=1:=by
     rw[rF,B4];exact qE (rO l (uV _)
      (qO _) tI) (by norm_num)
    have u:|(pX (w 1)*bF w-1)*qC (w 2)|<=2:=by
     rw[rF];exact qE (rO n (uA _)
      (qO _) (by norm_num)) (by norm_num)
    have d:|-(pX (w 1)*bH w)*qD (w 2)-(pX (w 1)*bF w-1)*qC (w 2)|<=3:=
     qE (S3 _ _) (by linarith)
    exact qE (rO o d (qO _) (by norm_num)) (by norm_num)
 have g:|aV w v 2|<=50*pX B*‖v‖:=by
  change |v 2-aV w v 0*aG w 2-aV w v 1*aQ w 2|<=_
  have A:|aV w v 0*aG w 2|<=24*pX B*‖v‖:=by
   rw[rF];exact qE (rO b.1 k.1 (qO _) (by positivity))
    (by linarith)
  have D:|aV w v 1*aQ w 2|<=24*pX B*‖v‖:=by
   rw[rF];exact qE (rO b.2 k.2 (qO _) (by positivity))
    (by linarith)
  have E:=qE (c 2) (W4 (tD v) e);linarith[S3 (v 2-aV w v 0*aG w 2) (aV w v 1*aQ w 2),S3 (v 2) (aV w v 0*aG w 2),uN (qF B).le (tD v)]
 dsimp[dC];linarith[b.1,b.2,g,uN (qF B).le (tD v)]
lemma mT:(∀{T:R},0<=T->∀ w v:E3,|cJ T w v|<=60*dC w v)/\(∀{T₁ T₂:R},0<=T₁->T₁<=T₂->∀ w v:E3,|cJ T₂ w v-cJ T₁ w v|<=120*dC w v*pX (-(4/5)*T₁)):=by
 have G:∀(w v:E3) {u:R},0<=u->|qA R aT (aA (-u) w) (qA R (aA (-u)) w v)|<=40*dC w v*pX ((11/10)*u):=fun w v {u} d=>by
  set e:=aA (-u) w;set o:=qA R (aA (-u)) w v
  conv_lhs=>rw[show o=_ from fX e o]
  simp only[zV,vD,rH,(lF e).2.2,vS,wK];have N:aV e o 0=aV w v 0:=(iK w v).1 (-u);rw[N];have O:=oV w v d;have P:1<=pX ((11/10)*u):=M5 (by positivity)
  have t1:|aV w v 0*qA R aT e (aG e)|<=40* |aV w v 0| *pX ((11/10)*u):=by
   rw[rF]
   calc
    |aV w v 0| * |qA R aT e (aG e)|
    <= |aV w v 0| *40:=
     qG (lF e).1 (qO _)
    _<=(40* |aV w v 0|)*pX ((11/10)*u):=by rw[tO _ (40:R)];exact le_mul_of_one_le_right (by positivity) P
  have t2:|aV e o 1*qA R aT e (aQ e)|<=40*(|aV w v 1|+|aV w v 2|)*pX ((11/10)*u):=by
   rw[rF]
   calc
    _<=((|aV w v 1|+|aV w v 2|)*pX ((11/10)*u))*40:=
     rO O (lF e).2.1 (qO _) (by positivity)
    _=_:=by ring
  dsimp[dC];linarith[tN (aV w v 0*qA R aT e (aG e)) (aV e o 1*qA R aT e (aQ e))]
 have B:∀{T:R},0<=T->∀ w v:E3,cJ T w v= - ∫ u in (0:R)..T,pX (-2*∫ c in (0:R)..u,bP (T-c) (aA (-c) w))*qA R aT (aA (-u) w) (qA R (aA (-u)) w v):=fun{T} p w v=>by rw[mQ];dsimp[hQ];congr 1;have H:=xZ (f:=fun s=>pX (-2*∫ q in s..T,aZ T w q)*qA R aT (aA (s-T) w) (qA R (aA (s-T)) w v)) T (a:=0) (b:=T);rw[N1,tZ] at H;rw[<-H];refine tB fun u _=>?_;rw[show T-u-T= -u by ring];congr 3;have r:=xZ (f:=aZ T w) T (a:=0) (b:=u);rw[tZ] at r;rw[<-r];refine tB fun c _=>?_;dsimp[bP];have Q:=jD (T-c) T w (T-c);simpa[show T-c-T= -c by ring] using Q.symm
 have J:∀{a b:R},a<=b->∫ u in a..b,pX (-(4/5)*u)<=(5/4)*pX (-(4/5)*a):=fun{a b} a8=>by
   have D:∀ u,qH (fun x=> -(5/4)*pX (-(4/5)*x)) (pX (-(4/5)*u)) u:=fun u=>(((rQ (-(4/5)*u)).comp u
     ((rZ u).const_mul (-(4/5)))).const_mul (-(5/4))).congr_deriv (by simp;ring)
   rw[qM (fun u _=>D u)
    ((by fun_prop:qJ fun u=>pX (-(4/5)*u)).intervalIntegrable _ _)]
   linarith[qF (-(4/5)*b)]
 have K:∀{T u:R},0<=u->u<=T->∀ w v:E3,|pX (-2*∫ c in (0:R)..u,bP (T-c) (aA (-c) w))*qA R aT (aA (-u) w) (qA R (aA (-u)) w v)|<=40*dC w v*pX (-(4/5)*u):=fun{T u} d a9 w v=>by
  rw[rF,qU (qF _)]
  have S:qJ (fun c=>bP (T-c) (aA (-c) w)):=by
   have:(fun c=>bP (T-c) (aA (-c) w))=fun c=>aZ T w (T-c):=by ext c;dsimp[bP];simpa[show T-c-T= -c by ring] using jD (T-c) T w (T-c)
   rw[this];exact (C_ fun q=>((cX T w).2 q).continuousAt).comp (qB.sub qS)
  have b0:(19/20)*u<=∫ c in (0:R)..u,bP (T-c) (aA (-c) w):=by
   have hi:=rJ d (tQ (μ:=qP)) (S.intervalIntegrable _ _) fun c l=>
     (eO (T-c) (aA (-c) w) (by linarith[l.2])).1
   simpa only[vH,tZ,rH,tO u] using hi
  have E:pX (-2*∫ c in (0:R)..u,bP (T-c) (aA (-c) w))<=
   pX (-(19/10)*u):=sI.mpr (by linarith)
  calc
   _<=pX (-(19/10)*u)*(40*dC w v*pX ((11/10)*u)):=
    rO E (G w v d) (qO _) (qF _).le
   _=40*dC w v*(pX (-(19/10)*u)*pX ((11/10)*u)):=by ring
   _=_:=by rw[<-rC];congr 2;ring
 have j:∀ T:R,∀ w v:E3,qJ (fun u:R=>pX (-2*∫ c in (0:R)..u,bP (T-c) (aA (-c) w))*qA R aT (aA (-u) w) (qA R (aA (-u)) w v)):=fun T w v=>by
  obtain ⟨U,V⟩:=kE T
  have W:(fun u:R=>pX (-2*∫ c in (0:R)..u,bP (T-c) (aA (-c) w))*qA R aT (aA (-u) w) (qA R (aA (-u)) w v))=fun u=>pX (-2*∫ q in (T-u)..T,aZ T w q)*((qA R aT (aA ((T-u)-T) w)).comp (qA R (aA ((T-u)-T)) w)) v:=by
   ext u;simp only[sA,show T-u-T= -u by ring];congr 3;have r:=xZ (f:=aZ T w) T (a:=0) (b:=u);rw[tZ] at r;rw[<-r]
   exact tB fun c _=>by
    dsimp[bP];simpa[show T-c-T= -c by ring] using
     jD (T-c) T w (T-c)
  rw[W];exact (U.comp ((qB.sub qS).prodMk qB)).mul ((V.comp ((qB.sub qS).prodMk qB)).clm_apply qB)
 have t:∀ w v,0<=dC w v:=fun w v=>by dsimp[dC];positivity
 refine ⟨fun{T} p w v=>?_,fun{T₁ T₂} k z w v=>?_⟩
 · rw[B p w v,B4];refine qE (tS p) ?_
   refine qE (rJ p ((j T w v).abs.intervalIntegrable _ _)
    ((by fun_prop:qJ fun u=>40*dC w v*pX (-(4/5)*u)).intervalIntegrable _ _)
    fun u d=>K d.1 d.2 w v) ?_
   rw[rS];have k:=J p;simp only[vS,sM,uW] at k;have:=qG k (uN (by norm_num:(0:R)<=40) (t w v));linarith[t w v]
 · set m:R->R:=fun u=>pX (-2*∫ c in (0:R)..u,bP (T₁-c) (aA (-c) w))*qA R aT (aA (-u) w) (qA R (aA (-u)) w v);set g:R->R:=fun u=>pX (-2*∫ c in (0:R)..u,bP (T₂-c) (aA (-c) w))*qA R aT (aA (-u) w) (qA R (aA (-u)) w v);have X:cJ T₂ w v-cJ T₁ w v= -(∫ u in (0:R)..T₁,(g u-m u))- ∫ u in T₁..T₂,g u:=by rw[B (qE k z) w v,B k w v,<-rX ((j T₂ w v).intervalIntegrable 0 T₁) ((j T₂ w v).intervalIntegrable T₁ T₂),tH ((j T₂ w v).intervalIntegrable 0 T₁) ((j T₁ w v).intervalIntegrable 0 T₁)];dsimp[m,g];ring
   rw[X]
   have b1:|∫ u in T₁..T₂,g u|<=50*dC w v*pX (-(4/5)*T₁):=by
    refine qE (tS z) ?_
    refine qE (rJ z ((j T₂ w v).abs.intervalIntegrable _ _)
     ((by fun_prop:qJ fun u=>40*dC w v*pX (-(4/5)*u)).intervalIntegrable _ _)
     fun u d=>K (qE k d.1) d.2 w v) ?_
    rw[rS]
    have:=qG (J z)
     (uN (by norm_num:(0:R)<=40) (t w v))
    linarith
   have b2:|∫ u in (0:R)..T₁,(g u-m u)|<=40*dC w v*pX (-(4/5)*T₁):=by
    have Y:∀ u∈Icc (0:R) T₁,|g u-m u|<=40*dC w v*pX (-(19/10)*T₁)*pX ((11/10)*u):=fun u d=>by
      have n:∀ T:R,qJ (fun c=>bP (T-c) (aA (-c) w)):=fun T=>by
        have:(fun c=>bP (T-c) (aA (-c) w))=fun c=>aZ T w (T-c):=xT fun c=>by dsimp[bP];simpa[show T-c-T= -c by ring] using jD (T-c) T w (T-c)
        rw[this];exact (C_ fun q=>((cX T w).2 q).continuousAt).comp (qB.sub qS)
      set h:=2*∫ c in (0:R)..u,bP (T₁-c) (aA (-c) w);set i:=2*∫ c in (0:R)..u,bP (T₂-c) (aA (-c) w)
      have Z:(19/10)*u<=h:=by
       have:=rJ d.1 (tQ (μ:=qP)) ((n T₁).intervalIntegrable _ _) fun c l=>
         (eO (T₁-c) _ (by linarith[l.2,d.2])).1
       dsimp[h];simp only[vH,tZ,rH] at this;linarith
      have a0:(19/10)*u<=i:=by
       have:=rJ d.1 (tQ (μ:=qP)) ((n T₂).intervalIntegrable _ _) fun c l=>
         (eO (T₂-c) _ (by linarith[l.2,d.2])).1
       dsimp[i];simp only[vH,tZ,rH] at this;linarith
      have a1:|pX (-i)-pX (-h)|<=pX (-(19/10)*u)* |i-h|:=by
       have hm:=vG (f:=fun x=>pX (-x)) (s:=Ici ((19/10)*u)) (fun x _=>(BE.comp x Z9.neg)) (fun x (hx:(19/10)*u<=x)=>by
         have D:qH (fun y=>pX (-y)) (-pX (-x)) x:=
          ((rQ (-x)).comp x (rZ x).neg).congr_deriv (by ring)
         rw[D.deriv,qI,B4,qU (qF _)];have a2:-x<= -(19/10)*u:=by have:(19/10)*u<=x:=hx;linarith
         exact sI.mpr a2)
        (convex_Ici _) Z a0
       simpa[qI] using hm
      have a3:|i-h|<=pX (-(19/10)*T₁)*pX ((19/10)*u):=by
       dsimp[h,i]
       rw[<-FT,rF,show |(2:R)|=2 by norm_num,
        <-tH ((n T₂).intervalIntegrable _ _)
         ((n T₁).intervalIntegrable _ _)]
       have A:=qE (tS d.1) (rJ d.1 (((n T₂).sub (n T₁)).abs.intervalIntegrable (μ:=qP) 0 u)
         ((by fun_prop:qJ fun c=>
              (1/10)*pX (-(19/10)*T₁)*pX ((19/10)*c)).intervalIntegrable (μ:=qP) 0 u)
         fun c l=>by
          have a4:=kD (T₁:=T₁-c) (T₂:=T₂-c)
           (by linarith[l.2,d.2]) (by linarith) (aA (-c) w)
          have E:(1/10:R)*pX (-(19/10)*(T₁-c))=(1/10)*pX (-(19/10)*T₁)*pX ((19/10)*c):=by rw[uL,<-rC];congr 2;ring
          rwa[E] at a4)
       rw[rS] at A
       have F:∀ c,qH (fun x=>(10/19)*pX ((19/10)*x)) (pX ((19/10)*c)) c:=fun c=>(((rQ ((19/10)*c)).comp c
         ((rZ c).const_mul (19/10))).const_mul (10/19)).congr_deriv (by simp;ring)
       rw[qM (fun c _=>F c)
        ((by fun_prop:qJ fun c=>pX ((19/10)*c)).intervalIntegrable _ _),
        vS,sM] at A
       have L:=qF (-(19/10)*T₁);have a5:=qF ((19/10)*u)
       have a6:(1/10:R)*pX (-(19/10)*T₁)*((10/19)*pX ((19/10)*u)-(10/19)*1)=(1/19)*(pX (-(19/10)*T₁)*pX ((19/10)*u))-
        (1/19)*pX (-(19/10)*T₁):=by ring
       rw[a6] at A
       exact qE (qG A (by norm_num:(0:R)<=2))
        (by linarith[L,J2 L a5])
      dsimp only[m,g];rw[<-sub_mul,rF,
       show -2*(∫ c in (0:R)..u,bP (T₂-c) (aA (-c) w))= -i by dsimp[i];ring,
       show -2*(∫ c in (0:R)..u,bP (T₁-c) (aA (-c) w))= -h by dsimp[h];ring]
      calc
       |pX (-i)-pX (-h)| *
        |qA R aT (aA (-u) w) (qA R (aA (-u)) w v)|
       <= (pX (-(19/10)*u)*
        (pX (-(19/10)*T₁)*pX ((19/10)*u)))*
        (40*dC w v*pX ((11/10)*u)):=
        rO (qE a1 (qG a3 (qF _).le))
         (G w v d.1) (qO _) (by positivity)
       _=40*dC w v*pX (-(19/10)*T₁)*pX ((11/10)*u)*
        (pX (-(19/10)*u)*pX ((19/10)*u)):=by ring
       _=_:=by rw[<-rC,show -(19/10)*u+19/10*u=0 by ring,sM,uW]
    refine qE (tS k) ?_
    refine qE (rJ k (((j T₂ w v).sub (j T₁ w v)).abs.intervalIntegrable _ _)
     ((by fun_prop:qJ fun u=>
          40*dC w v*pX (-(19/10)*T₁)*pX ((11/10)*u)).intervalIntegrable _ _)
     Y) ?_
    rw[rS]
    have F:∀ u,qH (fun x=>(10/11)*pX ((11/10)*x)) (pX ((11/10)*u)) u:=fun u=>(((rQ ((11/10)*u)).comp u
      ((rZ u).const_mul (11/10))).const_mul (10/11)).congr_deriv (by simp;ring)
    rw[qM (fun u _=>F u)
     ((by fun_prop:qJ fun u=>pX ((11/10)*u)).intervalIntegrable _ _),
     vS,sM,uW]
    have a7:(10/11:R)*pX ((11/10)*T₁)-10/11<=
     pX ((11/10)*T₁):=by linarith[qF ((11/10)*T₁)]
    have b3:=t w v
    calc
     (40*dC w v*pX (-(19/10)*T₁))*
      ((10/11:R)*pX ((11/10)*T₁)-10/11)
     <= (40*dC w v*pX (-(19/10)*T₁))*pX ((11/10)*T₁):=
      qG a7 (by positivity)
     _=40*dC w v*(pX (-(19/10)*T₁)*pX ((11/10)*T₁)):=by ring
     _=40*dC w v*pX (-(4/5)*T₁):=by rw[<-rC,show -(19/10)*T₁+(11/10)*T₁= -(4/5)*T₁ by ring]
   have:=S3 (-(∫ u in (0:R)..T₁,(g u-m u))) (∫ u in T₁..T₂,g u);rw[B4] at this;linarith[uN (t w v) (qF (-(4/5)*T₁)).le]
lemma dO:sS R 1 aI/\(∀ w:E3,|qA R aI w (aQ w)|<=60/\|qA R aI w (aP w)|<=60)/\(∀{B:R},0<B->∀ w:E3,|w 1|<=B->‖qA R aI w‖<=3600*pX B):=by
 have o:∀{B:R},0<B->∀{w:E3},|w 1|<=B->∀{g j:R},0<=g->g<=j->‖cJ j w-cJ g w‖<=7200*pX B*pX (-(4/5)*g):=fun{B} i {w} b {g j} O P=>
  wE _ (by positivity) fun v=>by
   rw[sub_apply,qI]
   calc
    |cJ j w v-cJ g w v|
    <= 120*(60*pX B*‖v‖)*pX (-(4/5)*g):=
     qE (mT.2 O P w v)
      (qN
       (qG (mS i b v) (by norm_num))
       (qF _).le)
    _=_:=by ring
 have H:∀ w:E3,IS (fun n:ℕ=>cJ (n:R) w):=fun w=>by
  set B:=|w 1|+1;have e:0<B:=by positivity
  have b:|w 1|<=B:=by dsimp[B];linarith
  rw[P5];intro d k
  have p:rB (fun n:ℕ=>7200*pX B*pX (-(4/5)*(n:R))) rN (nhds 0):=by
   simpa using ((L6.comp
    (yL (by norm_num:-(4/5:R)<0)
     xY)).const_mul (7200*pX B))
  obtain ⟨N,J⟩:=(p.eventually (HH k)).exists_forall_of_atTop;refine ⟨N,fun m h n r=>?_⟩;rw[tA];rcases AY m n with t | t
  · rw[Q5];exact qV (o e b (tW m) (by exact_mod_cast t)) (J m h)
  · exact qV (o e b (tW n) (by exact_mod_cast t)) (J n r)
 let c:E3->E3 →L[R] R:=fun w=>tP (zB (H w));have x:∀ w,rB (fun n:ℕ=>cJ (n:R) w) rN (nhds (c w)):=fun w=>rK (zB (H w))
 have l:∀{B:R},0<B->∀{w:E3},|w 1|<=B->∀ n:ℕ,‖cJ (n:R) w-c w‖<=7200*pX B*pX (-(4/5)*(n:R)):=fun{B} i {w} b n=>R6 (((x w).const_sub (cJ (n:R) w)).norm) (by
     filter_upwards [wI n] with m h
     rw[Q5]
     exact o i b (tW n) (by exact_mod_cast h))
 have K:qJ c:=C_ fun a=>vB.mpr fun d k=>by
   set B:=|a 1|+2;have e:0<B:=by positivity
   have p:rB (fun n:ℕ=>7200*pX B*pX (-(4/5)*(n:R))) rN (nhds 0):=by
    simpa using ((L6.comp
     (yL (by norm_num:-(4/5:R)<0)
      xY)).const_mul (7200*pX B))
   obtain ⟨n,r⟩:=(p.eventually (HH (show (0:R)<d/3 by positivity))).exists
   obtain ⟨y,z,A⟩:=vB.mp
    (pF (n:R)).continuousAt (d/3) (by positivity)
   refine ⟨min y 1,D8 z uR,fun w b=>?_⟩
   have Q:|w 1|<=B:=by
    have:|w 1-a 1|<=1:=qE (by simpa using vZ (w-a) 1)
     (by simpa[tA] using (qL b (sB _ _)).le)
    dsimp[B];linarith[uS (w 1) (a 1)]
   have D:|a 1|<=B:=by dsimp[B];linarith
   have d1:dist (c w) (cJ (n:R) w)<=7200*pX B*pX (-(4/5)*(n:R)):=by rw[dist_comm,tA];exact l e Q n
   have d2:dist (cJ (n:R) w) (cJ (n:R) a)<d/3:=A (qL b (sD _ _));have d3:dist (cJ (n:R) a) (c a)<=7200*pX B*pX (-(4/5)*(n:R)):=by rw[tA];exact l e D n
   linarith[IH (c w) (cJ (n:R) w) (cJ (n:R) a) (c a),show 7200*pX B*pX (-(4/5)*(n:R))<d/3 from r]
 have E:∀ a,qR aI (c a) a:=fun a=>by
  rw[R2,yQ];intro d k;obtain ⟨y,z,A⟩:=vB.mp K.continuousAt d k
  filter_upwards [vA a (D8 z uR)] with w b
  have S:∀ n:ℕ,|bP (n:R) w-bP (n:R) a-cJ (n:R) a (w-a)|<=(d+2*(7200*pX (|a 1|+2)*pX (-(4/5)*(n:R))))*‖w-a‖:=fun n=>by
    set B:=|a 1|+2;have e:0<B:=by positivity
    have h:=uH (f:=fun u=>bP (n:R) u-cJ (n:R) a u) (s:=vF a (dist w a)) (fun u _=>((mR (tW n) u).sub (cJ (n:R) a).hasFDerivAt).differentiableAt) (fun u L=>by
      have T:qA R (fun q=>bP (n:R) q-cJ (n:R) a q) u=cJ (n:R) u-cJ (n:R) a:=((mR (tW n) u).sub (cJ (n:R) a).hasFDerivAt).fderiv;rw[T];have U:dist u a<1:=qV (tC.mp L) (qL b (sB _ _));have V:dist u a<y:=qV (tC.mp L) (qL b (sD _ _))
      have W:|u 1|<=B:=by
       have:|u 1-a 1|<=1:=qE (by simpa using vZ (u-a) 1)
        (by simpa[tA] using U.le)
       dsimp[B];linarith[uS (u 1) (a 1)]
      have D:|a 1|<=B:=by dsimp[B];linarith
      have:=IH (cJ (n:R) u) (c u) (c a) (cJ (n:R) a);simp only[tA] at this;rw[Q5 (c a)] at this;have a0:‖c u-c a‖<=d:=by simpa[tA] using (A V).le
      change _<=d+2*(7200*pX B*pX (-(4/5)*(n:R)))
      linarith[l e W n,l e D n])
     (V3 _ _) (wJ JV)
     (tC.mpr tE)
    rw[qI] at h;rw[FW];exact qE (BB (by ring)) h
  have X:rB (fun n:ℕ=>|bP (n:R) w-bP (n:R) a-cJ (n:R) a (w-a)|) rN (nhds |aI w-aI a-c a (w-a)|):=(((gA w).sub (gA a)).sub (((vK R R (w-a)).continuous.tendsto _).comp (x a))).abs
  have Y:rB (fun n:ℕ=>(d+2*(7200*pX (|a 1|+2)*pX (-(4/5)*(n:R))))*‖w-a‖) rN (nhds (d*‖w-a‖)):=by
   have Z:rB (fun n:ℕ=>pX (-(4/5)*(n:R))) rN (nhds 0):=L6.comp (yL
     (by norm_num:-(4/5:R)<0) xY)
   simpa using ((rU.add ((Z.const_mul _).const_mul 2)).mul_const ‖w-a‖)
  rw[qI];exact R8 X Y (qQ S)
 have F:∀ w v:E3,|qA R aI w v|<=60*dC w v:=fun w v=>by rw[(E w).fderiv];exact R6 ((((vK R R v).continuous.tendsto _).comp (x w)).abs) (qQ fun n=>mT.1 (tW n) w v)
 refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun w=>(E w).differentiableAt,
  by simpa[xT fun w=>(E w).fderiv] using K⟩,fun w=>⟨?_,?_⟩,
  fun{B} i w b=>wE _ (by positivity) fun v=>?_⟩
 · have G:aV w (aQ w)=![0,1,0]:=
    eV (by simp:aQ w=(0:R)•aG w+(1:R)•aQ w+(0:R)•aP w)
   simpa[dC,G] using F w (aQ w)
 · have G:aV w (aP w)=![0,0,1]:=
    eV (by simp:aP w=(0:R)•aG w+(0:R)•aQ w+(1:R)•aP w)
   simpa[dC,G] using F w (aP w)
 · rw[qI]
   calc
    |qA R aI w v|<=60*(60*pX B*‖v‖):=
     qE (F w v) (qG (mS i b v) (by norm_num))
    _=_:=by ring
lemma iP (w:E3) (t:R):qH (fun s=>aI (aA s w)) (-(aI (aA t w))^2-aT (aA t w)) t:=by
 have i:qJ (fun s=> -(aI (aA s w))^2-aT (aA s w)):=((dO.1.continuous.comp (aN.c.continuous.comp (qS.prodMk qB))).pow 2).neg.sub (fB.continuous.comp (aN.c.continuous.comp (qS.prodMk qB)))
 have z:∀ x:R,aI (aA x w)-aI w=∫ s in (0:R)..x,(-(aI (aA s w))^2-aT (aA s w)):=fun x=>by
  obtain ⟨N,o⟩:=D4 (|x|+1)
  have A:∀ n ≥ N,|(bP ((n:R)+x) (aA x w)-bP (n:R) w)- ∫ s in (0:R)..x,(-(aI (aA s w))^2-aT (aA s w))|<=|x| *((3/10)*pX (-(19/10)*((n:R)-|x|))):=fun n e=>by
   have j:∀ s∈uIcc (0:R) x,(n:R)-|x|<=(n:R)+s/\0<=(n:R)-|x|:=fun s d=>by
     have B:|s|<=|x|:=by
      rcases AY 0 x with h | h
      · rw[L9 h] at d;rw[tL d.1,tL h];exact d.2
      · rw[uIcc_of_ge h] at d;rw[BV d.2,BV h];linarith[d.1]
     have:|x|+1<(n:R):=qL o (by exact_mod_cast e);exact ⟨by linarith[(uG.mp B).1],by linarith⟩
   have p:∀ s,bP ((n:R)+s) (aA s w)=aZ (n:R) w ((n:R)+s):=fun s=>by
     dsimp[bP]
     simpa[show (n:R)+s-(n:R)=s by ring] using
      jD ((n:R)+s) (n:R) w ((n:R)+s)
   have r:sZ (fun s=> -(aZ (n:R) w ((n:R)+s))^2-aT (aA s w)) qP 0 x:=by have D:qJ (aZ (n:R) w):=C_ fun q=>((cX (n:R) w).2 q).continuousAt;have E:qJ (fun s=> -(aZ (n:R) w ((n:R)+s))^2-aT (aA s w)):=(((D.comp (qB.add qS)).pow 2).neg).sub (fB.continuous.comp (aN.c.continuous.comp (qS.prodMk qB)));exact E.intervalIntegrable (μ:=qP) 0 x
   have F:=qM (f:=fun s=>aZ (n:R) w ((n:R)+s)) (a:=0) (b:=x) (fun s d=>by
     have g:=qE (j s d).2 (j s d).1;have k:=S0 (h₂:=aZ (n:R) w) s (eO (n:R) w g).2.2 ((rZ s).const_add (n:R))
     exact k.congr_deriv (by rw[yT,uW]))
    r
   rw[p x,show bP (n:R) w=aZ (n:R) w ((n:R)+0) by simp[bP],<-F,<-tH r (i.intervalIntegrable (μ:=qP) 0 x)]
   have G:=qT (a:=0) (b:=x) (C:=(3/10)*pX (-(19/10)*((n:R)-|x|))) (f:=fun s=>(-(aZ (n:R) w ((n:R)+s))^2-aT (aA s w))-(-(aI (aA s w))^2-aT (aA s w))) fun s d=>by
     have l:=j s (xR d);have g:=qE l.2 l.1
     rw[qI,<-p s,show -(bP ((n:R)+s) (aA s w)^2)-aT (aA s w)-(-(aI (aA s w)^2)-aT (aA s w))= -(bP ((n:R)+s) (aA s w)+aI (aA s w))*
        (bP ((n:R)+s) (aA s w)-aI (aA s w)) by ring,
      rF,B4]
     have H:|bP ((n:R)+s) (aA s w)+aI (aA s w)|<=3:=by have u:=(eO ((n:R)+s) (aA s w) g);have v:=dF (aA s w);dsimp[bP];rw[qU (by linarith[u.1,v.1])];linarith[u.2.1,v.2]
     have J:(n:R)-|x|<=(n:R)+s:=l.1
     have k:|bP ((n:R)+s) (aA s w)-aI (aA s w)|<=(1/10)*pX (-(19/10)*((n:R)-|x|)):=qE (mP g (aA s w))
       (qG (sI.mpr (by linarith[J])) (by norm_num))
     calc
      _<=3*((1/10)*pX (-(19/10)*((n:R)-|x|))):=
       rO H k (qO _) (by norm_num)
      _=_:=by ring
   simpa[qI,tO] using G
  have y:rB (fun n:ℕ=>pX (-(19/10)*((n:R)-|x|))) rN (nhds 0):=L6.comp (yL
    (by norm_num:-(19/10:R)<0)
    (xY.atTop_add rU))
  have K:rB (fun n:ℕ=>bP ((n:R)+x) (aA x w)) rN (nhds (aI (aA x w))):=by
   rw[yE];intro Q L
   obtain ⟨M,O⟩:=((y.const_mul (1/10:R)).eventually
    (HH (by simpa using L))).exists_forall_of_atTop
   refine ⟨max N M,fun n e=>?_⟩;have m:(n:R)-|x|<=(n:R)+x/\0<=(n:R)-|x|:=by have:|x|+1<(n:R):=qL o (by exact_mod_cast qE (sQ _ _) e);exact ⟨by linarith[AZ x],by linarith⟩
   rw[sK]
   exact qV (mP (qE m.2 m.1) (aA x w))
    (qV (qG (sI.mpr (by linarith[m.1]))
     (by norm_num)) (O n (qE (sX _ _) e)))
  have g:=R8 (((K.sub (gA w)).sub rU).abs)
   (by simpa only[vS] using (y.const_mul (3/10:R)).const_mul |x|)
   (by filter_upwards [wI N] with n e;exact A n e)
  exact T4.mp (abs_nonpos_iff.mp g)
 have P:(fun s=>aI (aA s w))=fun s=>aI w+∫ q in (0:R)..s,(-(aI (aA q w))^2-aT (aA q w)):=
  xT fun s=>by linarith[z s]
 rw[P];exact (tK (i.intervalIntegrable _ _) (i.stronglyMeasurableAtFilter qP _) i.continuousAt).const_add (aI w)
lemma pG (w:E3) {t:R} (e:1<=t):|cO w t/aR w t-aI (aA t w)|<=2*pX (-(19/10)*(t-1)):=by
 obtain ⟨_,_,_,f,g⟩:=eZ w
 have h:=mN e (r₁:=fun s=>cO w s/aR w s) (r₂:=fun s=>aI (aA s w)) (k:=fun s=>aT (aA s w)) (fun s a=>by
   have b:0<aR w s:=qL (by linarith[a.1])
    ((dZ w).1 (by linarith[a.1])).1
   exact ((g s).div (f s) b.ne').congr_deriv (by field_simp[b.ne'];ring))
  (fun s _=>iP w s)
  (fun s a=>((dZ w).2.2 a.1).1)
  (fun s _=>(dF (aA s w)).1)
 have i:|cO w 1/aR w 1-aI (aA 1 w)|<=2:=by
  have c:=(dZ w).2.2 (tE:(1:R)<=1);have d:=dF (aA 1 w)
  rw[uG];constructor<;>linarith[c.1,c.2,d.1,d.2]
 exact qE h (qN i (qF _).le)
def bO:R:=(2*qZ*bV)⁻¹*∫ w in aJ,aI w*aO w
lemma kF:19/20<=bO/\bO<=1:=by
 have j:sH aO aJ qP:=gS eF;have J:0<2*qZ*bV:=J2 (by positivity) iU
 have k:∀{f:E3->R},qJ f->(∀ w,|f w|<=4)->sH (fun w=>f w*aO w) aJ qP:=fun{f} O P=>(j.const_mul 4).mono' (O.mul eF).aestronglyMeasurable (sN cI fun w _=>by
    rw[qI,rF,qU (show 0<aO _ from qF _)]
    exact qN (P w) (qF _).le)
 have Q:∫ w in aJ,(-(aI w)^2-aT w)*aO w=0:=by
  let h:ℕ->E3->R:=fun n w=>(aI (aA (1/((n:R)+1)) w)-aI w)/(1/((n:R)+1))
  have S:∀ n,∫ w in aJ,h n w*aO w=0:=fun n=>by
   have E:(fun w=>h n w*aO w)=fun w=>(1/((n:R)+1))⁻¹*(aI (aA (1/((n:R)+1)) w)*aO w-
     aI w*aO w):=by ext w;dsimp[h];ring
   have u:sH (fun w=>aI w*aO w) aJ qP:=k dO.1.continuous fun w=>by rw[qU (by linarith[(dF w).1])];linarith[(dF w).2]
   have T:sH (fun w=>aI (aA (1/((n:R)+1)) w)*aO w) aJ qP:=k (dO.1.continuous.comp (aN.c.continuous.comp (qB.prodMk qS))) fun w=>by have l:=dF (aA (1/((n:R)+1)) w);rw[qU (by linarith[l.1])];linarith[l.2]
   rw[E,uT,Q9 T u,iZ (1/((n:R)+1)) dO.1.continuous.measurable
     (M:=2) (fun w=>by rw[qU (by linarith[(dF w).1])];linarith[(dF w).2])
     jE,N1,vS]
  have U:∀ n w,‖h n w*aO w‖<=4*aO w:=fun n w=>by
   set v:R:=1/((n:R)+1);have o:0<v:=by positivity
   have V:=vG (f:=fun s=>aI (aA s w)) (s:=Icc 0 v) (C:=4) (fun s _=>(iP w s).differentiableAt) (fun s _=>by
     rw[(iP w s).deriv,qI];have l:=dF (aA s w);have K:=fC (aA s w);have W:(aI (aA s w))^2<=2:=by nlinarith[l.1,l.2]
     have L:-(3/2:R)<=aT (aA s w)/\aT (aA s w)<=0:=
      ⟨by nlinarith[K.1],by nlinarith[K.2]⟩
     rw[uG];constructor<;>linarith[rD (aI (aA s w)),W,L.1,L.2])
    (yI 0 v) (wD.mpr o.le) (wO.mpr o.le)
   simp only[qI,aN.z,tZ,qU o] at V;rw[qI,rF,qU (show 0<aO _ from qF _)]
   exact qN (by dsimp[h,v];rwa[JI,qU o,wN o])
    (qF _).le
  have X:∀ w,rB (fun n=>h n w*aO w) rN (nhds ((-(aI w)^2-aT w)*aO w)):=fun w=>by
   have y:=(hasDerivAt_iff_tendsto_slope_zero.mp (iP w 0)).comp (uO _ tF
     (qQ fun n=>JW (by positivity:(0:R)<1/((n:R)+1))))
   have A:rB (fun n=>h n w) rN (nhds (-(aI w)^2-aT w)):=by simpa[uE,h,aN.z,rH,zY] using y
   exact A.mul rU
  have Y:=vV (fun w=>4*aO w) (fun n=>((dO.1.continuous.comp (aN.c.continuous.comp (qB.prodMk qS))).sub dO.1.continuous|>.div_const _|>.mul eF).aestronglyMeasurable) (j.const_mul 4) (fun n=>qQ (U n)) (qQ X);exact C9 Y ((rU (x:=(0:R))).congr fun n=>(S n).symm)
 have Z:∫ w in aJ,(-aT w)*aO w=2*qZ*bV:=by
  let d:E2->R:=fun p=>qA R (fun q=>qA R aM q (S_ 0)) p (S_ 0)+qA R (fun q=>qA R aM q (S_ 1)) p (S_ 1)
  have E:(fun w=>(-aT w)*aO w)=fun w=>(1+(aE w 1)^2*d (aE w))*pX (-w 1):=by
   ext w;dsimp[aT,dQ,aO,aH,d]
   have:pX (-2*aM (aE w))*pX (2*aM (aE w)-w 1)=
    pX (-w 1):=by rw[<-rC];congr 1;ring
   calc
    -(pX (-2*aM (aE w))*(-1-aE w 1^2*d (aE w)))*
     pX (2*aM (aE w)-w 1)
    = (1+aE w 1^2*d (aE w))*
     (pX (-2*aM (aE w))*pX (2*aM (aE w)-w 1)):=by ring
    _=_:=by rw[this]
  rw[E,jX (g:=fun p=>1+p 1^2*d p)];have F:∀ p∈bG,0<p 1:=by rintro _ ⟨z,_,rfl⟩;exact z.2
  have a0:∫ p in bG,(1+p 1^2*d p)*p 1^(-2:ℤ)=∫ p in bG,(p 1^(-2:ℤ)+d p):=vM eU fun p e=>by
    have a1:p 1≠0:=(F p e).ne';have a2:p 1^(-2:ℤ)=(p 1^2)⁻¹:=by rw[zE];rfl
    rw[a2];field_simp[a1]
  obtain ⟨B,_,_,i,_,_,N⟩:=gK;have a3:sH (fun p:E2=>p 1^(-2:ℤ)) bG qP:=iT (fun p e=>((continuousAt_zpow₀ (p 1) (-2:ℤ) (A8 (F p e).ne')).comp (f:=fun q:E2=>q 1) (qY 1).continuousAt).continuousWithinAt) (C:=B^(-2:ℤ)) fun p e=>by have t:=(N p e).2.1;rw[qU (JU (qL i t) _),zE,zE];change (p 1^2)⁻¹<=(B^2)⁻¹;exact Y2 (KV i 2) (S9 i.le t 2)
  have a4:sH d bG qP:=iT (fun p e=>by
     have y:∀ a:F2,L8 (fun r=>qA R (fun q=>qA R aM q (S_ a)) r (S_ a)) p:=fun a=>(((((dX (F p e)).fderiv_right (m:=T_)
       (by simp)).clm_apply sU).fderiv_right (m:=T_)
       (by simp)).clm_apply sU).continuousAt
     exact ((y 0).add (y 1)).continuousWithinAt)
    (C:=B^(-2:ℤ)) fun p e=>by
     have t:=(N p e).2.1;have G:0<p 1:=qL i t;have b0:=cT.2.2.2.2.1 p G 0 0;have b1:=cT.2.2.2.2.1 p G 1 1;have a9:p 1^2* |d p|<=1:=by have:=qG (tN (qA R (fun q=>qA R aM q (S_ 0)) p (S_ 0)) (qA R (fun q=>qA R aM q (S_ 1)) p (S_ 1))) (rD (p 1));dsimp[d];linarith
     rw[zE];change |d p|<=(B^2)⁻¹;have D:|d p|<=(p 1^2)⁻¹:=by rw[AW,R7 (KV G 2)];linarith
     exact qE D (Y2 (KV i 2) (S9 i.le t 2))
  rw[a0,Q7 a3 a4,show ∫ p in bG,d p=0 from cT.2.2.2.2.2.2.2.2.1,wK];rfl
 have u:sH (fun w=>aI w*aO w) aJ qP:=k dO.1.continuous fun w=>by rw[qU (by linarith[(dF w).1])];linarith[(dF w).2]
 have H:sH (fun w=>aI w^2*aO w) aJ qP:=k (dO.1.continuous.pow 2) fun w=>by have b:=dF w;rw[tL (rD _)];nlinarith[b.1,b.2]
 have a5:sH (fun w=>(-aT w)*aO w) aJ qP:=k fB.continuous.neg fun w=>by have b:=fC w;rw[uG];constructor<;>nlinarith[b.1,b.2]
 have a6:∫ w in aJ,aI w^2*aO w=2*qZ*bV:=by
  have:(fun w=>(-(aI w)^2-aT w)*aO w)=
   fun w=>(-aT w)*aO w-aI w^2*aO w:=by ext w;ring
  rw[this,Q9 a5 H,Z] at Q;linarith
 refine ⟨?_,?_⟩
 · dsimp[bO];rw[<-zY,R7 J,<-kY,<-uT];exact xA (j.const_mul _) u cI fun w _=>qN (dF w).1 (qF _).le
 · have a7:0<=∫ w in aJ,(aI w-1)^2*aO w:=T0 cI fun w _=>uN (rD _) (qF _).le;have a8:(fun w=>(aI w-1)^2*aO w)=fun w=>(aI w^2*aO w+aO w)-2*(aI w*aO w):=by ext w;ring
   have D:=Q9 (H.add j) (u.const_mul 2);have A:=Q7 H j;dsimp only[B2,zR] at D A;rw[a8,D,A,uT,a6,kY] at a7;dsimp[bO];rw[<-zY,P8 J];linarith
def cD (w:E3):R:=aI (bS w)
def cC (w:E3):E3:=aQ w-cD w•aP w
def dM (w:E3):E3:=aQ w+aI w•aP w
lemma mU:sS R T_ bS:=Y4.mpr fun i=>by
  fin_cases i
  · exact (P3 0).contDiff
  · exact (P3 1).contDiff
  · exact (P3 2).contDiff.add sF
lemma gB:sS R 1 cD/\(∀ w,19/20<=cD w/\cD w<=21/20)/\(∀ w t,qH (fun s=>cD (aA s w)) (cD (aA t w)^2+aT (aA t w)) t):=by
 refine ⟨dO.1.comp (mU.of_le (by simp)),
  fun w=>dF (bS w),fun w t=>?_⟩
 have a:(fun s=>cD (aA s w))=fun s=>aI (aA (-s) (bS w)):=by ext s;dsimp[cD];rw[jW (-s) w,neg_neg]
 rw[a]
 have b:=((iP (bS w) (-t)).comp t (rZ t).neg).congr_deriv (show (-(aI (aA (-t) (bS w)))^2-aT (aA (-t) (bS w)))*(-1)=
   aI (aA (-t) (bS w))^2+aT (aA (-t) (bS w)) by ring)
 have c:aI (aA (-t) (bS w))=cD (aA t w):=(rP a t).symm;have d:aT (aA (-t) (bS w))=aT (aA t w):=by rw[jW (-t) w,neg_neg];rfl
 rwa[c,d] at b
lemma mV:∃ e:R->E3->E3,fO cC e:=by
 have f:sS R 1 cC:=
  (iJ.of_le (by simp)).sub (gB.1.smul sF)
 have g:∀ w:E3,|cC w 1|<=2:=fun w=>by
  change |pX (-aH w)*qD (w 2)-cD w*0|<=2;rw[vS,tZ,rF,qU (qF _)]
  exact qE (rO (gQ w) (uV _)
   (qO _) (by norm_num)) (by norm_num)
 refine kW cC f g fun B b=>?_;obtain ⟨c,o,d⟩:=kX B b;refine ⟨c+3600*pX B+3,by positivity,fun w a=>?_⟩
 have h:‖(aP w:E3)‖<=1:=(vR tI).mpr fun i=>by fin_cases i<;>simp[aP]
 have j:‖cC w‖<=c+3600*pX B+3:=by
  refine qE (JY _ _) ?_;rw[N2,qI,qU (by linarith[(gB.2.1 w).1])]
  have:cD w*‖aP w‖<=2:=
   qE (rO (gB.2.1 w).2 h (tD _) (by norm_num)) (by norm_num)
  linarith[(d w a).2.1,qF B]
 have k:qR bS (tJ R E3) w:=eB fun i=>by
   fin_cases i
   · exact (P3 0).hasFDerivAt
   · exact (P3 1).hasFDerivAt
   · exact (P3 2).hasFDerivAt.add_const _
 have l:qR cD (qA R aI (bS w)) w:=((dO.1.differentiable tM (bS w)).hasFDerivAt.comp w k).congr_fderiv (O2 _)
 have m:qR cC (qA R aQ w-(qA R aI (bS w)).smulRight (aP 0)) w:=
  ((iJ.differentiable (by norm_num) w).hasFDerivAt).sub
   (l.smul_const (aP 0))
 refine ⟨j,?_⟩;rw[m.fderiv];refine qE (JY _ _) ?_
 have p:‖(qA R aI (bS w)).smulRight (aP 0)‖<=3600*pX B:=
  wE _ (by positivity) fun v=>by
   rw[sP,N2,qI]
   have n:‖aP 0‖<=1:=by rw[vR tI];intro i;fin_cases i<;>simp[aP]
   refine qE (qG n (qO _)) ?_;rw[uW,<-qI];exact qE (B9 _ v) (qN (dO.2.2 b (bS w) a) (tD v))
 linarith[(d w a).2.2]
def bT:R->E3->E3:=tP mV
lemma dI:fO cC bT:=rK mV
def bU (a:R) (w:E3):E3:=
 let u:=bT (-a) (bS w)
 ![u 0,u 1,u 2-qZ]
lemma eI:(∀ w,bU 0 w=w)/\sS R 1 (fun p:R×E3=>bU p.1 p.2)/\(∀ a w,qH (fun r=>bU r w) (dM (bU a w)) a):=by
 refine ⟨fun w=>by
  dsimp[bU];rw[neg_zero,dI.z]
  ext i;fin_cases i<;>simp[bS],
  ?_,fun a w=>?_⟩
 · have b:sS R 1 (fun p:R×E3=>bT (-p.1) (bS p.2)):=dI.c.comp (AI.neg.prodMk
     ((mU.of_le (by simp)).comp V2))
   exact Y4.mpr fun i=>by
    fin_cases i
    · exact ((pZ 0).contDiff.comp b)
    · exact ((pZ 1).contDiff.comp b)
    · exact ((pZ 2).contDiff.comp b).sub sF
 · set u:=bT (-a) (bS w)
   have f:qH (fun r=>bT (-r) (bS w)) (-cC u) a:=((dI.d (-a) (bS w)).scomp a (rZ a).neg).congr_deriv
     (by change (-1:R)•cC u= -cC u;simp)
   have e:bS (bU a w)=u:=by ext i;fin_cases i<;>simp[bS,bU,u]
   have g:aQ u= -aQ (bU a w):=by rw[<-e];ext i;fin_cases i<;>(dsimp[aQ,bS,aH,bH,bF,aE];simp[M8,M9];try ring)
   have h:cD u=aI (bU a w):=by
    rw[<-e];dsimp[cD]
    have:bS (bS (bU a w))=bK 1 (bU a w):=by ext i;fin_cases i<;>(simp[bS,bK];try ring)
    rw[this,pD]
   have j:-cC u=dM (bU a w):=by
    dsimp[cC,dM];rw[g,h]
    ext i;fin_cases i<;>(dsimp[aP];ring)
   rw[<-j];refine iX fun i=>?_;have hi:=(P3 i).hasFDerivAt.comp_hasDerivAt a f;fin_cases i
   · exact hi
   · exact hi
   · exact hi.sub_const qZ
lemma mW (t:R) (w:E3):qA R (aA t) w (cC w)=pX (- ∫ r in (0:R)..t,cD (aA r w))•cC (aA t w)/\qA R (aA t) w (dM w)=pX (∫ r in (0:R)..t,aI (aA r w))•dM (aA t w):=by
 let F:R->R×R->R×R:=fun s p=>(p.2, -aT (aA s w)*p.1);have k:qJ (fun q:R×(R×R)=>F q.1 q.2):=xF.snd.prodMk ((fB.continuous.comp (aN.c.continuous.comp (zT.prodMk qB))).neg.mul xF.fst)
 have l:∀ s (x y:R×R),‖F s x-F s y‖<=2*‖x-y‖:=fun s x y=>by
  refine HC ?_ ?_
  · change |x.2-y.2|<=2*‖x-y‖;have:|x.2-y.2|<=‖x-y‖:=sX _ _;linarith[tD (x-y)]
  · change |-aT (aA s w)*x.1- -aT (aA s w)*y.1|<=2*‖x-y‖;rw[<-FT,rF]
    have m:|-aT (aA s w)|<=2:=by have b:=fC (aA s w);rw[uG];constructor<;>nlinarith[b.1,b.2]
    exact rO m (sQ _ _) (qO _) (by norm_num)
 have g:∀(v:E3) (q:R->R) (a:aV w v=![0,1,q 0]) (d:∀ s,qH q (-(q s)^2-aT (aA s w)) s),qA R (aA t) w v=pX (∫ r in (0:R)..t,q r)•(aQ (aA t w)+q t•aP (aA t w)):=fun v q a d=>by
   have f:qJ q:=C_ fun s=>(d s).continuousAt;let e:R->R:=fun s=>pX (∫ r in (0:R)..s,q r)
   have h:∀ s,qH e (q s*e s) s:=fun s=>((rQ _).comp s (tK (f.intervalIntegrable _ _) (f.stronglyMeasurableAtFilter qP _)
     f.continuousAt)).congr_deriv (by ring)
   obtain ⟨n,o,A⟩:=iK w v;let γ₁:R->R×R:=fun s=>(aV (aA s w) (qA R (aA s) w v) 1,aV (aA s w) (qA R (aA s) w v) 2);let γ₂:R->R×R:=fun s=>(e s,q s*e s)
   have j:=rP (jS (by norm_num:(0:R)<2) k l
    (γ₁:=γ₁) (γ₂:=γ₂)
    (by
      dsimp[γ₁,γ₂,e];have B:qA R (aA 0) w=tJ R E3:=((uP w).congr_of_eventuallyEq (qQ fun u=>aN.z u)).fderiv
      rw[aN.z,B,xP,a];simp)
    (fun s=>(o s).prodMk (A s))
    (fun s=>(h s).prodMk (((d s).mul (h s)).congr_deriv (by ring)))) t
   have D:aV (aA t w) (qA R (aA t) w v) 0=0:=by simpa[a] using n t
   conv_lhs=>rw[fX (aA t w) (qA R (aA t) w v)]
   rw[D,show aV (aA t w) (qA R (aA t) w v) 1=e t from sE LP j,show aV (aA t w) (qA R (aA t) w v) 2=q t*e t from sE LQ j];rw[CN,xE];ext i;simp only[zR,uX,rH];ring
 refine ⟨?_,?_⟩
 · have:=g (cC w) (fun s=> -cD (aA s w)) (eV (by
      simp[aN.z,cC,zW,neg_smul]))
    (fun s=>(gB.2.2 w s).neg.congr_deriv (by ring))
   simpa[HE,cC,zW,neg_smul] using this
 · exact g (dM w) (fun s=>aI (aA s w))
    (eV (by simp[aN.z,dM]))
    (fun s=>iP w s)
lemma mX (w:E3) (e:R) {t:R} (m:0<=t):|aI (aA t (bT e w))-aI (aA t w)|<=200* |e| *pX (-(19/20)*t)/\|aI (aA (-t) (bU e w))-aI (aA (-t) w)|<=200* |e| *pX (-(19/20)*t):=by
 refine ⟨?_,?_⟩
 · have g:∀ r,qH (fun s=>aI (aA t (bT s w))) (pX (- ∫ q in (0:R)..t,cD (aA q (bT r w)))*qA R aI (aA t (bT r w)) (cC (aA t (bT r w)))) r:=fun r=>by have i:qR (aA t) (qA R (aA t) (bT r w)) (bT r w):=((aN.c.comp (sF.prodMk D3)).differentiable tM (bT r w)).hasFDerivAt;have j:=(dO.1.differentiable tM (aA t (bT r w))).hasFDerivAt.comp_hasDerivAt r (i.comp_hasDerivAt r (dI.d r w));exact j.congr_deriv (by rw[(mW t (bT r w)).1,vD,rH])
   have h:=vG (f:=fun s=>aI (aA t (bT s w))) (s:=univ) (fun r _=>(g r).differentiableAt) (fun r _=>by
     rw[(g r).deriv,qI,rF,qU (qF _)];have p:qJ (fun q=>cD (aA q (bT r w))):=gB.1.continuous.comp (aN.c.continuous.comp (qS.prodMk qB));have u:(19/20)*t<=∫ q in (0:R)..t,cD (aA q (bT r w)):=by have hi:=rJ m (tQ (μ:=qP)) (p.intervalIntegrable _ _) fun q _=>(gB.2.1 _).1;simpa only[vH,tZ,rH,tO t] using hi
     have k:pX (- ∫ q in (0:R)..t,cD (aA q (bT r w)))<=
      pX (-(19/20)*t):=sI.mpr (by linarith)
     set a:=aA t (bT r w)
     have l:|qA R aI a (cC a)|<=200:=by
      dsimp[cC];rw[FW,vD,rH];have b:=dO.2.1 a;have n:=gB.2.1 a;have:|cD a*qA R aI a (aP a)|<=130:=by rw[rF,qU (by linarith[n.1])];exact qE (rO n.2 b.2 (qO _) (by norm_num)) (by norm_num)
      linarith[S3 (qA R aI a (aQ a)) (cD a*qA R aI a (aP a)),b.1]
     calc
      _<=pX (-(19/20)*t)*200:=
       rO k l (qO _) (qF _).le
      _=200*pX (-(19/20)*t):=tO _ _)
    convex_univ (U6 0) (U6 e)
   simp only[qI,dI.z,tZ] at h;exact qE h (BB (by ring))
 · have g:∀ r,qH (fun s=>aI (aA (-t) (bU s w))) (pX (∫ q in (0:R)..(-t),aI (aA q (bU r w)))*qA R aI (aA (-t) (bU r w)) (dM (aA (-t) (bU r w)))) r:=fun r=>by have i:qR (aA (-t)) (qA R (aA (-t)) (bU r w)) (bU r w):=((aN.c.comp (sF.prodMk D3)).differentiable tM (bU r w)).hasFDerivAt;have j:=(dO.1.differentiable tM (aA (-t) (bU r w))).hasFDerivAt.comp_hasDerivAt r (i.comp_hasDerivAt r (eI.2.2 r w));exact j.congr_deriv (by rw[(mW (-t) (bU r w)).2,vD,rH])
   have h:=vG (f:=fun s=>aI (aA (-t) (bU s w))) (s:=univ) (fun r _=>(g r).differentiableAt) (fun r _=>by
     rw[(g r).deriv,qI,rF,qU (qF _)];have v:qJ (fun q=>aI (aA q (bU r w))):=dO.1.continuous.comp (aN.c.continuous.comp (qS.prodMk qB));have u:(19/20)*t<=∫ q in (-t)..(0:R),aI (aA q (bU r w)):=by have hi:=rJ (neg_nonpos.mpr m) (tQ (μ:=qP)) (v.intervalIntegrable _ _) fun q _=>(dF _).1;simpa only[vH,sub_neg_eq_add,xE,rH,tO t] using hi
     have k:pX (∫ q in (0:R)..(-t),aI (aA q (bU r w)))<=pX (-(19/20)*t):=by rw[GZ];exact sI.mpr (by linarith)
     set a:=aA (-t) (bU r w)
     have l:|qA R aI a (dM a)|<=200:=by
      dsimp[dM];rw[zV,vD,rH];have b:=dO.2.1 a;have o:=dF a;have:|aI a*qA R aI a (aP a)|<=130:=by rw[rF,qU (by linarith[o.1])];exact qE (rO o.2 b.2 (qO _) (by norm_num)) (by norm_num)
      linarith[tN (qA R aI a (aQ a)) (aI a*qA R aI a (aP a)),b.1]
     calc
      _<=pX (-(19/20)*t)*200:=
       rO k l (qO _) (qF _).le
      _=200*pX (-(19/20)*t):=tO _ _)
    convex_univ (U6 0) (U6 e)
   simp only[qI,eI.1,tZ] at h;exact qE h (BB (by ring))
def cM (a:ℕ->R):R:=⨅ N:ℕ,⨆ k:ℕ,a (N+k)
def cU (a:ℕ->R):R:=⨆ N:ℕ,⨅ k:ℕ,a (N+k)
lemma gD {a:ℕ->R} (b:∀ n,19/20<=a n) (d:∀ n,a n<=21/20):(19/20<=cU a/\cU a<=cM a/\cM a<=21/20)/\(cU a=cM a->rB a rN (nhds (cM a)))/\(∀ c:R,c<cM a->∃ n:ℕ,c<a n)/\(∀ c:R,cU a<c->∃ n:ℕ,a n<c):=by
 have e:∀ N,FY (range fun k:ℕ=>a (N+k)):=
  fun N=>⟨21/20,by rintro _ ⟨k,rfl⟩;exact d _⟩
 have f:∀ N,FZ (range fun k:ℕ=>a (N+k)):=
  fun N=>⟨19/20,by rintro _ ⟨k,rfl⟩;exact b _⟩
 have o:FZ (range fun N:ℕ=>⨆ k:ℕ,a (N+k)):=
  ⟨19/20,by rintro _ ⟨N,rfl⟩;exact BD (e N) 0 (b N)⟩
 have p:FY (range fun N:ℕ=>⨅ k:ℕ,a (N+k)):=
  ⟨21/20,by rintro _ ⟨N,rfl⟩;exact V4 (f N) 0 (d N)⟩
 have s:∀ N M:ℕ,(⨅ k:ℕ,a (N+k))<=⨆ k:ℕ,a (M+k):=fun N M=>
  qE (DY (f N) M) (by rw[FX N M];exact CQ (e M) N)
 refine ⟨⟨BD p 0 (GA fun k=>b _),GB fun N=>GA fun M=>s N M,V4 o 0 (GB fun k=>d _)⟩,fun w=>yE.mpr fun g q=>?_,fun c h=>?_,fun c h=>?_⟩
 · have t:cM a-g<cU a:=by linarith
   obtain ⟨i,u⟩:=W5 t;obtain ⟨j,v⟩:=W6 (sub_lt_self (cM a) q|>fun _=>EJ (cM a) q);refine ⟨max i j,fun n r=>?_⟩
   have x:cM a-g<a n:=qL u (by
     have:=DY (f i) (n-i)
     rwa[R3 (qE (sQ _ _) r)] at this)
   have y:a n<cM a+g:=qV (by
     have:=CQ (e j) (n-j)
     rwa[R3 (qE (sX _ _) r)] at this) v
   rw[sK,I9];constructor<;>linarith
 · have l:c< ⨆ k:ℕ,a (0+k):=qL h (DY o 0);obtain ⟨k,m⟩:=W5 l;exact ⟨0+k,m⟩
 · have l:(⨅ k:ℕ,a (0+k))<c:=qV (CQ p 0) h;obtain ⟨k,m⟩:=W6 l;exact ⟨0+k,m⟩
lemma lG {a b:ℕ->R} (f:∀ n,19/20<=a n/\a n<=21/20) (hb:∀ n,19/20<=b n/\b n<=21/20) (hd:rB (fun n=>a n-b n) rN (nhds 0)):cM a=cM b/\cU a=cU b:=by
 have l:∀ x:ℕ->R,(∀ n,x n<=21/20)->∀ N,FY (range fun k:ℕ=>x (N+k)):=
  fun x c N=>⟨21/20,by rintro _ ⟨k,rfl⟩;exact c _⟩
 have m:∀ x:ℕ->R,(∀ n,19/20<=x n)->∀ N,FZ (range fun k:ℕ=>x (N+k)):=
  fun x c N=>⟨19/20,by rintro _ ⟨k,rfl⟩;exact c _⟩
 have g:∀{x y:ℕ->R},(∀ n,19/20<=x n/\x n<=21/20)->(∀ n,19/20<=y n/\y n<=21/20)->rB (fun n=>x n-y n) rN (nhds 0)->cM x<=cM y/\cU y<=cU x:=fun{x y} c o p=>by
  refine ⟨le_of_forall_pos_le_add fun d h=>?_,le_of_forall_pos_le_add fun d h=>?_⟩
  · obtain ⟨M,i⟩:=yE.mp p d h;rw[<-sub_le_iff_le_add];refine GA fun N=>?_;rw[sub_le_iff_le_add]
    refine V4 ⟨19/20,by rintro _ ⟨K,rfl⟩;exact BD (l x (fun n=>(c n).2) K) 0 (c K).1⟩
     (max N M) (GB fun k=>?_)
    have j:x (max N M+k)<=y (max N M+k)+d:=by have:=i (max N M+k) (qE (sX _ _) (W9 _ _));rw[sK,tZ] at this;linarith[(uG.mp this.le).2]
    refine qE j (add_le_add_left ?_ d);have:=CQ (l y (fun n=>(o n).2) N) (max N M+k-N);rwa[R3 (qE (sQ _ _) (W9 _ _))] at this
  · obtain ⟨M,i⟩:=yE.mp p d h;refine GB fun N=>?_;have j:(⨅ k:ℕ,y (N+k))<=(⨅ k:ℕ,x (max N M+k))+d:=by rw[<-sub_le_iff_le_add];refine GA fun k=>?_;have e:=i (max N M+k) (qE (sX _ _) (W9 _ _));rw[sK,tZ] at e;have hi:=DY (m y (fun n=>(o n).1) N) (max N M+k-N);rw[R3 (qE (sQ _ _) (W9 _ _))] at hi;linarith[(uG.mp e.le).1]
    exact qE j (add_le_add_left (CQ
     ⟨21/20,by rintro _ ⟨K,rfl⟩;exact V4 (m x (fun n=>(c n).1) K) 0 (c K).2⟩
     (max N M)) d)
 have e:rB (fun n=>b n-a n) rN (nhds 0):=by simpa using hd.neg
 exact ⟨K9 (g f hb hd).1 (g hb f e).1,K9 (g hb f e).2 (g f hb hd).2⟩
def cY (a:R) (w:E3):R:=∫ r in (0:R)..1,aI (aA (a*r) w)
def aX (a:R) (w:E3) (n:ℕ):R:=((n:R)+1)⁻¹*∫ t in (0:R)..((n:R)+1),aI (aA (a*t) w)
def cP (w:E3):R:=cM (aX 1 w)
def eA (w:E3):R:=cM (aX (-1) w)
lemma bQ (d:R):(∀ n,qJ (fun w=>aX d w n))/\(∀ w n,19/20<=aX d w n/\aX d w n<=21/20)/\(∀ w n,aX d w n=((n:R)+1)⁻¹*∑ j∈B3 (n+1),cY d ((aA d)^[j] w))/\(∀ g w n,aX d (aW g w) n=aX d w n)/\vI (fun w=>cM (aX d w))/\vI (fun w=>cU (aX d w)):=by
 have s:qJ (fun p:R×E3=>aI (aA (d*p.1) p.2)):=dO.1.continuous.comp (aN.c.continuous.comp ((qB.mul zT).prodMk xF))
 have A:∀ n,qJ (fun w=>aX d w n):=fun n=>qB.mul (C_ fun v=>vB.mpr fun F Y=>by
    set T:R:=(n:R)+1;have i:0<T:=by positivity
    obtain ⟨P,Q,B⟩:=xD.mp ((DX (a:=0) (b:=T)|>.prod (wS v 1)).uniformContinuousOn_of_continuous s.continuousOn)
     (F/(T+1)) (by positivity)
    refine ⟨min P 1,D8 Q uR,fun w G=>?_⟩;have H:∀ u,sZ (fun t=>aI (aA (d*t) u)) qP 0 T:=fun u=>(s.comp (U2 u)).intervalIntegrable _ _;rw[sK,<-tH (H w) (H v)]
    have J:=qT (a:=0) (b:=T) (C:=F/(T+1)) (f:=fun t=>aI (aA (d*t) w)-aI (aA (d*t) v)) fun t K=>by
      rw[qI]
      have L:=B (t,w) ⟨xR K,tC.mpr (qL G (sB _ _)).le⟩ (t,v) ⟨xR K,wJ tI⟩
       (by simpa[L5] using qL G (sD _ _))
      rw[sK] at L;exact L.le
    rw[qI,tZ,qU i] at J;refine qV J ?_
    rw[uM,uK (by positivity)];linarith)
 have o:∀ w n,19/20<=aX d w n/\aX d w n<=21/20:=fun w n=>by
  set T:R:=(n:R)+1;have i:0<T:=by positivity
  have hi:sZ (fun t=>aI (aA (d*t) w)) qP 0 T:=(s.comp (U2 w)).intervalIntegrable 0 T;have D:=rJ i.le (tQ (μ:=qP)) hi fun t _=>(dF _).1;have S:=rJ i.le hi (tQ (μ:=qP)) fun t _=>(dF _).2;simp only[vH,tZ,rH] at D S;dsimp[aX];change 19/20<=T⁻¹*_/\T⁻¹*_<=21/20;rw[<-zY,R7 i,wN i];exact ⟨by linarith,by linarith⟩
 have U:∀ w (m:ℕ),∫ t in (0:R)..(m:R),aI (aA (d*t) w)=∑ j∈B3 m,cY d ((aA d)^[j] w):=fun w m=>by
  induction m with
  | zero=>
   simp
  | succ k V=>
   have hi:∀ a b:R,sZ (fun t=>aI (aA (d*t) w)) qP a b:=fun a b=>(s.comp (qS.prodMk qB)).intervalIntegrable (μ:=qP) a b;rw[R5,<-rX (hi 0 k) (hi k (k+1)),V,Finset.sum_range_succ];congr 1;have O:=N6 (f:=fun t=>aI (aA (d*t) w)) (k:R) (a:=0) (b:=1);rw[xE,FX 1 (k:R)] at O;rw[<-O];dsimp[cY];refine tB fun r _=>?_
   have W:∀ j:ℕ,(aA d)^[j] w=aA (d*(j:R)) w:=fun j=>by
    induction j with
    | zero=>
     simp[aN.z]
    | succ l X=>
     rw[C6,X,<-aN.a];congr 1;push_cast;ring
   rw[W k,<-aN.a];congr 2;ring
 refine ⟨A,o,fun w n=>by dsimp[aX];rw[<-R5,U w (n+1)],
  fun g w n=>by simp[aX,gT,jE],
  measurable_of_Iio fun c=>by
   have E:{w | cM (aX d w)<c}=⋃(N:ℕ) (m:ℕ),⋂(k:ℕ),{w | aX d w (N+k)<=c-1/((m:R)+1)}:=by
    ext w;simp only[U3,xN,KQ]
    have x:∀ N,FY (range fun k:ℕ=>aX d w (N+k)):=
     fun N=>⟨21/20,by rintro _ ⟨k,rfl⟩;exact (o w _).2⟩
    have y:FZ (range fun N:ℕ=>⨆ k:ℕ,aX d w (N+k)):=
     ⟨19/20,by rintro _ ⟨N,rfl⟩;exact BD (x N) 0 (o w N).1⟩
    constructor
    · intro h;obtain ⟨N,q⟩:=W6 h;obtain ⟨m,e⟩:=D4 (1/(c- ⨆ k:ℕ,aX d w (N+k)));have B:1/((m:R)+1)<c- ⨆ k:ℕ,aX d w (N+k):=by rw[uK (by positivity)];have:=(uK (BM.mpr q)).mp e;nlinarith[BM.mpr q]
      exact ⟨N,m,fun k=>by linarith[CQ (x N) k]⟩
    · rintro ⟨N,m,e⟩;have D:(⨆ k:ℕ,aX d w (N+k))<=c-1/((m:R)+1):=GB e;exact qV (DY y N) (by linarith[show (0:R)<1/((m:R)+1) by positivity])
   rw[show (fun w=>cM (aX d w)) ⁻¹' Iio c={w | cM (aX d w)<c} from rfl,E];exact zM fun N=>zM fun m=>P6 fun k=>O8.preimage (A (N+k)).measurable,
  measurable_of_Ioi fun c=>by
   have E:{w | c<cU (aX d w)}=⋃(N:ℕ) (m:ℕ),⋂(k:ℕ),{w | c+1/((m:R)+1)<=aX d w (N+k)}:=by
    ext w;simp only[U3,xN,KQ]
    have y:∀ N,FZ (range fun k:ℕ=>aX d w (N+k)):=
     fun N=>⟨19/20,by rintro _ ⟨k,rfl⟩;exact (o w _).1⟩
    have x:FY (range fun N:ℕ=>⨅ k:ℕ,aX d w (N+k)):=
     ⟨21/20,by rintro _ ⟨N,rfl⟩;exact V4 (y N) 0 (o w N).2⟩
    constructor
    · intro h;obtain ⟨N,q⟩:=W5 h;obtain ⟨m,e⟩:=D4 (1/((⨅ k:ℕ,aX d w (N+k))-c));have B:1/((m:R)+1)<(⨅ k:ℕ,aX d w (N+k))-c:=by rw[uK (by positivity)];have:=(uK (BM.mpr q)).mp e;nlinarith[BM.mpr q]
      exact ⟨N,m,fun k=>by linarith[DY (y N) k]⟩
    · rintro ⟨N,m,e⟩;have D:c+1/((m:R)+1)<=⨅ k:ℕ,aX d w (N+k):=GA e;exact qL (by linarith[show (0:R)<1/((m:R)+1) by positivity]) (CQ x N)
   rw[show (fun w=>cU (aX d w)) ⁻¹' Ioi c={w | c<cU (aX d w)} from rfl,E]
   exact zM fun N=>zM fun m=>P6 fun k=>GC.preimage (A (N+k)).measurable⟩
lemma fS:(∀ d:R,(d=1\/d= -1)->∀ s w,cM (aX d (aA s w))=cM (aX d w)/\cU (aX d (aA s w))=cU (aX d w))/\(∀ e w,cP (bT e w)=cP w/\cU (aX 1 (bT e w))=cU (aX 1 w))/\(∀ g w,eA (bU g w)=eA w/\cU (aX (-1) (bU g w))=cU (aX (-1) w)):=by
 have i:∀(d:R) (u:E3),qJ (fun t=>aI (aA (d*t) u)):=fun d u=>dO.1.continuous.comp (aN.c.continuous.comp ((qB.mul qS).prodMk qB));refine ⟨fun d m s w=>lG ((bQ d).2.1 _) ((bQ d).2.1 _) ?_,fun e w=>lG ((bQ 1).2.1 _) ((bQ 1).2.1 _) ?_,fun g w=>lG ((bQ (-1)).2.1 _) ((bQ (-1)).2.1 _) ?_⟩
 · have r:d*d=1:=by rcases m with rfl | rfl<;>norm_num
   have j:∀ n:ℕ,|aX d (aA s w) n-aX d w n|<=(4* |s|)/((n:R)+1):=fun n=>by
    set T:R:=(n:R)+1;have h:0<T:=by positivity
    set a:=d*s;have v:(fun t=>aI (aA (d*t) (aA s w)))=fun t=>aI (aA (d*(t+a)) w):=by ext t;rw[<-aN.a];congr 2;dsimp[a];rw[EA,<-uL,r,yM]
    dsimp[aX];change |T⁻¹*_-T⁻¹*_|<=(4* |s|)/T;rw[<-FT,rF,qU (JJ.mpr h),<-zY,O9 h,v,N6 (f:=fun t=>aI (aA (d*t) w)) a,xE];have hi:∀ p q:R,sZ _ qP p q:=fun p q=>(i d w).intervalIntegrable p q;have E:=rX (hi 0 a) (hi a (T+a));have F:=rX (hi 0 T) (hi T (T+a))
    have y:(∫ t in a..(T+a),aI (aA (d*t) w))- ∫ t in (0:R)..T,aI (aA (d*t) w)=(∫ t in T..(T+a),aI (aA (d*t) w))-
     ∫ t in (0:R)..a,aI (aA (d*t) w):=by linarith
    rw[y]
    have o:∀ p q:R,|∫ t in p..q,aI (aA (d*t) w)|<=2* |q-p|:=fun p q=>by
     simpa[qI] using qT
      (a:=p) (b:=q) (C:=2) (f:=fun t=>aI (aA (d*t) w)) fun t _=>by rw[qI,qU (by linarith[(dF (aA (d*t) w)).1])];linarith[(dF (aA (d*t) w)).2]
    have z:|a|=|s|:=by dsimp[a];rcases m with rfl | rfl<;>simp
    have A:=o T (T+a);have B:=o 0 a;simp only[yT,tZ,z] at A B;linarith[S3 (∫ t in T..(T+a),aI (aA (d*t) w)) (∫ t in (0:R)..a,aI (aA (d*t) w))]
   exact squeeze_zero_norm (fun n=>by simpa only[qI] using j n)
    (by simpa[xH] using tF.const_mul (4* |s|))
 · have j:∀ n:ℕ,|aX 1 (bT e w) n-aX 1 w n|<=(400* |e|)/((n:R)+1):=fun n=>by
    set T:R:=(n:R)+1;have h:0<T:=by positivity
    dsimp[aX];change |T⁻¹*_-T⁻¹*_|<=(400* |e|)/T;rw[<-FT,rF,qU (JJ.mpr h),<-zY,O9 h,<-tH ((i 1 (bT e w)).intervalIntegrable _ _) ((i 1 w).intervalIntegrable _ _)];refine qE (tS h.le) ?_
    refine qE (rJ h.le (((i 1 (bT e w)).sub (i 1 w)).abs.intervalIntegrable _ _)
     ((by fun_prop:qJ fun t=>200* |e| *pX (-(19/20)*t)).intervalIntegrable _ _)
     fun t k=>by simpa using (mX w e k.1).1) ?_
    rw[rS]
    have l:∀ t,qH (fun x=> -(20/19)*pX (-(19/20)*x)) (pX (-(19/20)*t)) t:=fun t=>(((rQ _).comp t ((rZ t).const_mul (-(19/20)))).const_mul
      (-(20/19))).congr_deriv (by simp;ring)
    rw[qM (fun t _=>l t)
     ((by fun_prop:qJ fun t=>pX (-(19/20)*t)).intervalIntegrable _ _),
     vS,sM]
    have D:-(20/19:R)*pX (-(19/20)*T)- -(20/19)<=2:=by linarith[qF (-(19/20)*T)]
    nlinarith[qO e]
   exact squeeze_zero_norm (fun n=>by simpa only[qI] using j n)
    (by simpa[xH] using tF.const_mul (400* |e|))
 · have j:∀ n:ℕ,|aX (-1) (bU g w) n-aX (-1) w n|<=(400* |g|)/((n:R)+1):=fun n=>by
    set T:R:=(n:R)+1;have h:0<T:=by positivity
    dsimp[aX];change |T⁻¹*_-T⁻¹*_|<=(400* |g|)/T;rw[<-FT,rF,qU (JJ.mpr h),<-zY,O9 h,<-tH ((i (-1) (bU g w)).intervalIntegrable _ _) ((i (-1) w).intervalIntegrable _ _)];refine qE (tS h.le) ?_
    refine qE (rJ h.le (((i (-1) (bU g w)).sub (i (-1) w)).abs.intervalIntegrable _ _)
     ((by fun_prop:qJ fun t=>200* |g| *pX (-(19/20)*t)).intervalIntegrable _ _)
     fun t k=>by simpa using (mX w g k.1).2) ?_
    rw[rS]
    have l:∀ t,qH (fun x=> -(20/19)*pX (-(19/20)*x)) (pX (-(19/20)*t)) t:=fun t=>(((rQ _).comp t ((rZ t).const_mul (-(19/20)))).const_mul
      (-(20/19))).congr_deriv (by simp;ring)
    rw[qM (fun t _=>l t)
     ((by fun_prop:qJ fun t=>pX (-(19/20)*t)).intervalIntegrable _ _),
     vS,sM]
    have D:-(20/19:R)*pX (-(19/20)*T)- -(20/19)<=2:=by linarith[qF (-(19/20)*T)]
    nlinarith[qO g]
   exact squeeze_zero_norm (fun n=>by simpa only[qI] using j n)
    (by simpa[xH] using tF.const_mul (400* |g|))
def bY (a:R) (g:E3->R):ℕ->E3->R
 | 0,_=>
  0
 | k+1,w=>
  max 0 (g w+bY a g k (aA a w))
lemma pH (a:R) {g:E3->R} (p:vI g) {M:R} (y:0<M) (hM:∀ w,|g w|<=M) (z:∀ γ w,g (aW γ w)=g w):(∀ N w,0<bY a g N w↔∃ m:ℕ,1<=m/\m<=N/\0< ∑ j∈B3 m,g ((aA a)^[j] w))/\(∀ N,0<=∫ w in aJ,{u | 0<bY a g N u}.indicator g w*aO w):=by
 have A:∀ k w,bY a g k w<=bY a g (k+1) w:=fun k=>by
  induction k with
  | zero=>
   intro w;exact sQ 0 _
  | succ l b=>
   intro w;exact max_le_max_left 0 (add_le_add_right (b (aA a w)) (g w))
 have q:∀(K:ℕ) (u:E3),(∃ r ≤ K,bY a g K u=∑ j∈B3 r,g ((aA a)^[j] u))/\(∀ r ≤ K,∑ j∈B3 r,g ((aA a)^[j] u)<=bY a g K u):=fun K=>by
  induction K with
  | zero=>
   intro u;exact ⟨⟨0,tE,by simp[bY]⟩,fun r d=>by rw[Nat.eq_zero_of_le_zero d];simp[bY]⟩
  | succ L b=>
   intro u;dsimp[bY];refine ⟨?_,fun r d=>?_⟩
   · by_cases s:0<=g u+bY a g L (aA a u)
     · obtain ⟨r,d,e⟩:=(b (aA a u)).1;refine ⟨r+1,GW d,?_⟩;rw[M0 s,e,CW,FX];simp[AE]
     · exact ⟨0,Nat.zero_le _,by rw[JX (le_of_not_ge s)];simp⟩
   · cases r with
     | zero=>
      simp
     | succ m=>
      rw[CW,FX];have:=(b (aA a u)).2 m (Nat.le_of_succ_le_succ d);simp only[AE] at*;exact le_max_of_le_right (add_le_add_right this (g u))
 have B:∀ N w,0<bY a g N w↔∃ m:ℕ,1<=m/\m<=N/\0< ∑ j∈B3 m,g ((aA a)^[j] w):=fun N w=>⟨fun h=>by
   obtain ⟨r,d,e⟩:=(q N w).1;have X:r≠0:=fun t=>by simp[t,e] at h
   exact ⟨r,by omega,d,e▸h⟩,
   fun⟨m,_,hm,hms⟩=>qL hms ((q N w).2 m hm)⟩
 have D:sH aO aJ qP:=gS eF
 have E:∀ N,vI (bY a g N)/\(∀ w,|bY a g N w|<=(N:R)*M)/\(∀ γ w,bY a g N (aW γ w)=bY a g N w):=fun N=>by
  induction N with
  | zero=>
   exact ⟨vY,fun _=>by simp[bY],fun _ _=>rfl⟩
  | succ k b=>
   refine ⟨vY.max (p.add (b.1.comp (aN.c.continuous.comp (qB.prodMk qS)).measurable)),
    fun w=>?_,fun γ w=>by simp[bY,z,gT,b.2.2]⟩
   have F:0<=bY a g (k+1) w:=sQ 0 _;rw[tL F];dsimp[bY];refine HC (by positivity) ?_;rw[R5,add_mul,yM];linarith[(uG.mp (hM w)).2,(uG.mp (b.2.1 (aA a w))).2]
 refine ⟨B,fun N=>?_⟩
 cases N with
 | zero=>
  simp[bY]
 | succ k=>
  have G:∀ w,bY a g (k+1) w-bY a g (k+1) (aA a w)<={u | 0<bY a g (k+1) u}.indicator g w:=fun w=>by
   by_cases h:0<bY a g (k+1) w
   · rw[vN (show w∈{u | 0<bY a g (k+1) u} from h)];have Y:bY a g (k+1) w=g w+bY a g k (aA a w):=by dsimp[bY] at h⊢;exact M0 (K0 (by rwa[lt_max_iff,or_iff_right (lt_irrefl _)] at h))
     linarith[A k (aA a w)]
   · rw[vX (show w∉{u | 0<bY a g (k+1) u} from h)];have t:bY a g (k+1) w=0:=K9 (U7.mp h) (sQ 0 _);have Z:0<=bY a g (k+1) (aA a w):=sQ 0 _;linarith
  obtain ⟨i,n,H⟩:=E (k+1)
  have o:∀{f:E3->R},vI f->∀ C:R,(∀ w,|f w|<=C)->sH (fun w=>f w*aO w) aJ qP:=fun{f} J C O=>(D.const_mul C).mono' (J.mul eF.measurable).aestronglyMeasurable (sN cI fun w _=>by
     rw[qI,rF,qU (show 0<aO _ from qF _)]
     exact qN (O w) (qF _).le)
  have v:=o i (((k+1:ℕ):R)*M) n;have x:=o (i.comp (aN.c.continuous.comp (qB.prodMk qS)).measurable) (((k+1:ℕ):R)*M) fun w=>n (aA a w);have P:rV {u | 0<bY a g (k+1) u}:=V5.preimage i
  have Q:=o (p.indicator P) M fun w=>by by_cases S:w∈{u | 0<bY a g (k+1) u}<;>simp[S,hM w,y.le]
  have T:=xA (v.sub x) Q cI fun w _=>by change bY a g (k+1) w*aO w-bY a g (k+1) (aA a w)*aO w<=_;rw[<-sub_mul];exact qN (G w) (qF _).le
  have U:=Q9 v x;have V:=iZ a i n H;have W:∫ w in aJ,(bY a g (k+1) w*aO w-bY a g (k+1) (aA a w)*aO w)=0:=U.trans (T4.mpr V.symm);exact qE (BB W.symm) T
def dT:Set E3:={w | cU (aX 1 w)=cP w/\cU (aX (-1) w)=eA w/\cP w=eA w}
lemma jF:rV dT/\qP dTᶜ=0:=by
 have c4:rV dT:=(Y6 (bQ 1).2.2.2.2.2 (bQ 1).2.2.2.2.1).inter ((Y6 (bQ (-1)).2.2.2.2.2 (bQ (-1)).2.2.2.2.1).inter (Y6 (bQ 1).2.2.2.2.1 (bQ (-1)).2.2.2.2.1));have F:sH aO aJ qP:=gS eF
 have b0:∀{E:Set E3},rV E->∫ w in aJ,E.indicator (fun _=>(1:R)) w*aO w<=0->qP (aJ∩E)=0:=fun{E} c5 c6=>by
  have V:∀ w,0<=E.indicator (fun _=>(1:R)) w*aO w:=fun w=>
   uN (by by_cases h:w∈E<;>simp[h]) (qF _).le
  have hi:sH (fun w=>E.indicator (fun _=>(1:R)) w*aO w) aJ qP:=F.mono' ((vY.indicator c5).mul eF.measurable).aestronglyMeasurable (sN cI fun w _=>by by_cases h:w∈E<;>simp[h,aO,(qF _).le]);have Z:=K9 c6 (T0 cI fun w _=>V w);have W:∀ᵐ w∂(qP.restrict aJ),E.indicator (fun _=>(1:R)) w*aO w=0:=(integral_eq_zero_iff_of_nonneg_ae (sN cI fun w _=>V w) hi).mp Z;rw[CR cI] at W;refine sR (fun w ⟨hw1,hw2⟩=>fun h=>?_) (JD.mp W);have:=h hw1;simp[hw2,aO] at this
 have q:∀ d,vI (cY d)/\(∀ w,|cY d w|<=2)/\(∀ e w,cY d (aW e w)=cY d w):=fun d=>⟨by
    have a0:cY d=fun w=>aX d w 0:=by ext w;simp[aX,cY]
    rw[a0];exact ((bQ d).1 0).measurable,
   fun w=>by
    have b:=(bQ d).2.1 w 0;simp only[aX,Nat.cast_zero,xE,inv_one,yM] at b
    dsimp[cY];rw[uG];constructor<;>linarith[b.1,b.2],
   fun e w=>by simp[cY,gT,jE]⟩
 have a1:∀ d:R,(d=1\/d= -1)->qP {w∈aJ | cU (aX d w)≠cM (aX d w)}=0:=fun d b1=>by
   let E:ℚ×ℚ->Set E3:=fun p=>if p.1<p.2 then
     {w | cU (aX d w)<(p.1:R)/\(p.2:R)<cM (aX d w)}
    else ∅
   have H:{w∈aJ | cU (aX d w)≠cM (aX d w)}⊆⋃ p:ℚ×ℚ,aJ∩E p:=fun w ⟨t,J⟩=>by
    have a2:=wR (gD (fun n=>((bQ d).2.1 w n).1) (fun n=>((bQ d).2.1 w n).2)).1.2.1 J;obtain ⟨O,y,a3⟩:=Z2 a2;obtain ⟨P,A,a4⟩:=Z2 a3;have a5:O<P:=by exact_mod_cast A
    exact xN.mpr ⟨(O,P),t,by simp[E,a5,y,a4]⟩
   refine sR H (J3 fun p=>?_);dsimp only[E];split_ifs with hp
   · set S:Set E3:={w | cU (aX d w)<(p.1:R)/\(p.2:R)<cM (aX d w)};have o:rV S:=(V1.preimage (bQ d).2.2.2.2.2).inter (V5.preimage (bQ d).2.2.2.2.1)
     have v:∀ e w,aW e w∈S↔w∈S:=fun e w=>by
      have B:aX d (aW e w)=aX d w:=xT ((bQ d).2.2.2.1 e w)
      show (cU (aX d (aW e w))<_/\_<cM (aX d (aW e w)))↔_
      rw[B];rfl
     have D:∀ j:ℕ,∀ w,(aA d)^[j] w∈S↔w∈S:=fun j=>by
      induction j with
      | zero=>
       intro w;rfl
      | succ k Q=>
       intro w;rw[C6,
        show aA d ((aA d)^[k] w)∈S↔(aA d)^[k] w∈S by simp[S,(fS.1 d b1 d _).1,(fS.1 d b1 d _).2],Q]
     have b2:∀ f:E3->R,vI f->(∀ w,|f w|<=|((p.1:R))|+|(p.2:R)|+3)->(∀ e w,f (aW e w)=f w)->(∀ w∈S,∃ m ≥ 1,0< ∑ j∈B3 m,f ((aA d)^[j] w))->0<=∫ w in aJ,S.indicator f w*aO w:=fun f T U c7 c8=>by
       set g:=S.indicator f;set M:=|(p.1:R)|+|(p.2:R)|+3;have a6:0<M:=by positivity
       have a7:=T.indicator o
       have b3:∀ w,|g w|<=M:=fun w=>by by_cases h:w∈S<;>simp[g,h,U w,a6.le]
       have c9:∀ e w,g (aW e w)=g w:=fun e w=>by
        by_cases h:w∈S
        · simp[g,h,(v e w).mpr h,c7]
        · simp[g,h,mt (v e w).mp h]
       obtain ⟨d0,V⟩:=pH d a7 a6 b3 c9
       have ht:∀ w,rB (fun N=>{u | 0<bY d g N u}.indicator g w*aO w) rN (nhds (g w*aO w)):=fun w=>by
        by_cases x:w∈S
        · obtain ⟨m,d1,f3⟩:=c8 w x;refine rU.congr' ?_
          filter_upwards [wI m] with N hN
          have d2:w∈{u | 0<bY d g N u}:=(d0 N w).mpr ⟨m,d1,hN,by
           have d3:∑ j∈B3 m,g ((aA d)^[j] w)=∑ j∈B3 m,f ((aA d)^[j] w):=Q3 rfl fun j _=>vN ((D j w).mpr x) f
           rwa[d3]⟩
          rw[vN d2]
        · have Z:∀ N,{u | 0<bY d g N u}.indicator g w*aO w=0:=fun N=>by
           by_cases h:w∈{u | 0<bY d g N u}<;>simp[h,g,x]
          simp only[Z,g,vX x,J8];exact rU
       have a8:=vV (fun w=>M*aO w) (fun N=>by
         have d4:∀ K,vI (bY d g K):=fun K=>by
          induction K with
          | zero=>
           exact vY
          | succ l d5=>
           exact vY.max (a7.add (d5.comp (aN.c.continuous.comp (qB.prodMk qS)).measurable))
         exact ((a7.indicator (V5.preimage (d4 N))).mul eF.measurable).aestronglyMeasurable)
        (F.const_mul M)
        (fun N=>qQ fun w=>by
         rw[qI,rF,qU (show 0<aO _ from qF _)]
         exact qN
          (by by_cases h:0<bY d g N w<;>simp[h,b3 w,a6.le])
          (qF _).le)
        (qQ ht)
       exact EN a8 (qQ V)
     have y:=b2 (fun w=>cY d w-(p.2:R)) ((q d).1.sub vY)
      (fun w=>qE (S3 _ _) (by linarith[(q d).2.1 w,qO (p.1:R)]))
      (fun e w=>by simp[(q d).2.2])
      (fun w x=>by
       obtain ⟨n,hn⟩:=(gD (fun k=>((bQ d).2.1 w k).1) (fun k=>((bQ d).2.1 w k).2)).2.2.1 _ x.2;refine ⟨n+1,by omega,?_⟩;rw[(bQ d).2.2.1,<-zY,BW (by positivity)] at hn
       simp only[CX,CL,BK,nsmul_eq_mul,R5];linarith)
     have A:=b2 (fun w=>(p.1:R)-cY d w) (vY.sub (q d).1)
      (fun w=>qE (S3 _ _) (by linarith[(q d).2.1 w,qO (p.2:R)]))
      (fun e w=>by simp[(q d).2.2])
      (fun w x=>by
       obtain ⟨n,hn⟩:=(gD (fun k=>((bQ d).2.1 w k).1) (fun k=>((bQ d).2.1 w k).2)).2.2.2 _ x.1;refine ⟨n+1,by omega,?_⟩;rw[(bQ d).2.2.1,<-zY,uK (by positivity)] at hn
       simp only[CX,CL,BK,nsmul_eq_mul,R5];linarith)
     set M:=|(p.1:R)|+|(p.2:R)|+3
     have b4:∀ f:E3->R,vI f->(∀ w,|f w|<=M)->sH (fun w=>S.indicator f w*aO w) aJ qP:=fun f T U=>(F.const_mul M).mono' ((T.indicator o).mul eF.measurable).aestronglyMeasurable (sN cI fun w _=>by
        rw[qI,rF,qU (show 0<aO _ from qF _)]
        exact qN
         (by by_cases h:w∈S<;>simp[h,U w];positivity) (qF _).le)
     have a9:=KP y A
     have d6:=Q7 (b4 (fun u=>cY d u-(p.2:R)) ((q d).1.sub vY)
      (fun w=>qE (S3 _ _) (by dsimp[M];linarith[(q d).2.1 w,qO (p.1:R),qO (p.2:R)])))
      (b4 (fun u=>(p.1:R)-cY d u) (vY.sub (q d).1)
       (fun w=>qE (S3 _ _) (by dsimp[M];linarith[(q d).2.1 w,qO (p.1:R),qO (p.2:R)])))
     rw[<-d6] at a9
     have B:(fun w=>S.indicator (fun u=>cY d u-(p.2:R)) w*aO w+S.indicator (fun u=>(p.1:R)-cY d u) w*aO w)=fun w=>((p.1:R)-(p.2:R))*(S.indicator (fun _=>(1:R)) w*aO w):=by ext w;by_cases h:w∈S<;>simp[h];ring
     rw[B,uT] at a9;have d7:(p.1:R)-(p.2:R)<0:=sub_neg.mpr (by exact_mod_cast hp);exact b0 o (nonpos_of_mul_nonneg_right a9 d7)
   · simp
 have b5:∀(d:R) (hd:d=1\/d= -1) {S:Set E3},rV S->(∀ e w,aW e w∈S↔w∈S)->(∀ s w,aA s w∈S↔w∈S)->∫ w in aJ,S.indicator (fun u=>cM (aX d u)) w*aO w=∫ w in aJ,S.indicator (cY d) w*aO w:=fun d hd {S} o v D=>by
   have d8:∀ n:ℕ,∫ w in aJ,S.indicator (fun u=>aX d u n) w*aO w=∫ w in aJ,S.indicator (cY d) w*aO w:=fun n=>by
    have B:(fun w=>S.indicator (fun u=>aX d u n) w*aO w)=fun w=>((n:R)+1)⁻¹*∑ j∈B3 (n+1),S.indicator (cY d) ((aA d)^[j] w)*aO w:=by
     ext w
     have X:∀ j:ℕ,(aA d)^[j] w∈S↔w∈S:=fun j=>by
      induction j with
      | zero=>
       rfl
      | succ k Q=>
       rw[C6,D,Q]
     by_cases h:w∈S
     · rw[vN h,(bQ d).2.2.1,uL,Finset.sum_mul];congr 1;exact Q3 rfl fun j _=>by rw[vN ((X j).mpr h)]
     · rw[vX h,J8]
       symm;rw[mul_eq_zero];right;refine Finset.sum_eq_zero fun j _=>?_
       rw[vX (mt (X j).mp h),J8]
    have d9:∀ j:ℕ,∫ w in aJ,S.indicator (cY d) ((aA d)^[j] w)*aO w=∫ w in aJ,S.indicator (cY d) w*aO w:=fun j=>by
     have X:∀ w,(aA d)^[j] w=aA (d*(j:R)) w:=fun w=>by
      induction j with
      | zero=>
       simp[aN.z]
      | succ k Q=>
       rw[C6,Q,<-aN.a];congr 1;push_cast;ring
     simp_rw [X]
     exact iZ _ ((q d).1.indicator o) (M:=2)
      (fun w=>by by_cases h:w∈S<;>simp[h,(q d).2.1 w])
      (fun e w=>by
       by_cases h:w∈S
       · simp[h,(v e w).mpr h,(q d).2.2]
       · simp[h,mt (v e w).mp h])
    have e0:∀ j∈B3 (n+1),sH (fun w=>S.indicator (cY d) ((aA d)^[j] w)*aO w) aJ qP:=fun j _=>(F.const_mul 2).mono' ((((q d).1.indicator o).comp ((aN.c.continuous.comp (qB.prodMk qS)).measurable.iterate j)).mul eF.measurable).aestronglyMeasurable (sN cI fun w _=>by
       rw[qI,rF,qU (show 0<aO _ from qF _)]
       exact qN
        (by by_cases h:(aA d)^[j] w∈S<;>simp[h,(q d).2.1])
        (qF _).le)
    rw[B,uT,integral_finsetSum _ e0];simp only[d9,CL,BK,nsmul_eq_mul,R5];rw[yO (by positivity)]
   have W:∀ᵐ w∂(qP.restrict aJ),rB (fun n=>S.indicator (fun u=>aX d u n) w*aO w) rN (nhds (S.indicator (fun u=>cM (aX d u)) w*aO w)):=by
    rw[CR cI]
    filter_upwards [R0.mpr (by simpa using a1 d hd)] with w x t
    have a0:cU (aX d w)=cM (aX d w):=HP.mp fun J=>x ⟨t,J⟩
    by_cases h:w∈S
    · simp only[vN h];exact ((gD (fun n=>((bQ d).2.1 w n).1) (fun n=>((bQ d).2.1 w n).2)).2.1 a0).mul rU
    · simp[vX h]
   have a8:=vV (fun w=>2*aO w) (fun n=>((((bQ d).1 n).measurable.indicator o).mul eF.measurable).aestronglyMeasurable) (F.const_mul 2) (fun n=>qQ fun w=>by
     change ‖S.indicator (fun u=>aX d u n) w*aO w‖<=_;rw[qI,rF,qU (show 0<aO _ from qF _)];refine qN ?_ (qF _).le
     by_cases h:w∈S
     · have b:=(bQ d).2.1 w n;simp only[vN h];rw[qU (by linarith[b.1])];linarith[b.2]
     · simp[vX h]) W
   exact C9 a8 (rU.congr fun n=>(d8 n).symm)
 have e1:∀ w,cY (-1) w=cY 1 (aA (-1) w):=fun w=>by
  dsimp[cY];have hc:=xZ (f:=fun r=>aI (aA (1*r) (aA (-1) w))) 1 (a:=0) (b:=1);rw[N1,tZ] at hc;rw[<-hc];exact tB fun r _=>by rw[<-aN.a];congr 2;ring
 have b6:∀{S:Set E3},rV S->(∀ e w,aW e w∈S↔w∈S)->(∀ s w,aA s w∈S↔w∈S)->∫ w in aJ,S.indicator cP w*aO w=∫ w in aJ,S.indicator eA w*aO w:=fun{S} o v D=>by
   unfold cP eA;rw[b5 1 (A8 rfl) o v D,b5 (-1) (D1 rfl) o v D]
   have B:(fun w=>S.indicator (cY (-1)) w*aO w)=fun w=>S.indicator (cY 1) (aA (-1) w)*aO w:=by
    ext w;by_cases h:w∈S
    · simp[h,(D (-1) w).mpr h,e1]
    · simp[h,mt (D (-1) w).mp h]
   rw[B,iZ (-1) ((q 1).1.indicator o) (M:=2)
    (fun w=>by by_cases h:w∈S<;>simp[h,(q 1).2.1 w])
    (fun e w=>by
     by_cases h:w∈S
     · simp[h,(v e w).mpr h,(q 1).2.2]
     · simp[h,mt (v e w).mp h])]
 have b7:∀(a b:E3->R),vI a->vI b->(∀ w,|a w|<=2)->(∀ w,|b w|<=2)->(∀ e w,a (aW e w)=a w/\b (aW e w)=b w)->(∀ s w,a (aA s w)=a w/\b (aA s w)=b w)->(∀{S:Set E3},rV S->(∀ e w,aW e w∈S↔w∈S)->(∀ s w,aA s w∈S↔w∈S)->∫ w in aJ,S.indicator a w*aO w=∫ w in aJ,S.indicator b w*aO w)->qP {w∈aJ | a w<b w}=0:=fun a b b8 b9 e2 e3 c0 c1 e4=>by
   have H:{w∈aJ | a w<b w}⊆⋃ p:ℚ×ℚ,if p.1<p.2 then aJ∩{w | a w<(p.1:R)/\(p.2:R)<b w} else ∅:=fun w ⟨t,a2⟩=>by
     obtain ⟨O,y,a3⟩:=Z2 a2;obtain ⟨P,A,a4⟩:=Z2 a3;have a5:O<P:=by exact_mod_cast A
     exact xN.mpr ⟨(O,P),by simp[a5,t,y,a4]⟩
   refine sR H (J3 fun p=>?_);split_ifs with hp
   · set S:Set E3:={w | a w<(p.1:R)/\(p.2:R)<b w};have o:rV S:=(V1.preimage b8).inter (V5.preimage b9)
     have he:=e4 o
      (fun e w=>by simp[S,(c0 e w).1,(c0 e w).2])
      (fun s w=>by simp[S,(c1 s w).1,(c1 s w).2])
     have G:∀ f:E3->R,vI f->∀ C:R,0<=C->(∀ w,|f w|<=C)->sH (fun w=>S.indicator f w*aO w) aJ qP:=fun f T C hC U=>(F.const_mul C).mono' ((T.indicator o).mul eF.measurable).aestronglyMeasurable (sN cI fun w _=>by
        rw[qI,rF,qU (show 0<aO _ from qF _)]
        exact qN
         (by by_cases h:w∈S<;>simp[h,U w,hC]) (qF _).le)
     have y:∫ w in aJ,S.indicator (fun _=>(p.2:R)) w*aO w<=∫ w in aJ,S.indicator b w*aO w:=xA (G _ vY |(p.2:R)| (qO _) fun _=>tE)
       (G b b9 2 (by norm_num) e3) cI fun w _=>
       qN (by by_cases h:w∈S<;>simp[h];exact h.2.le)
        (qF _).le
     have A:∫ w in aJ,S.indicator a w*aO w<=∫ w in aJ,S.indicator (fun _=>(p.1:R)) w*aO w:=
      xA (G a b8 2 (by norm_num) e2)
       (G _ vY |(p.1:R)| (qO _) fun _=>tE)
       cI fun w _=>
       qN (by by_cases h:w∈S<;>simp[h];exact h.1.le)
        (qF _).le
     have Y:∫ w in aJ,S.indicator (fun _=>(p.2:R)) w*aO w-S.indicator (fun _=>(p.1:R)) w*aO w<=0:=by rw[Q9 (G _ vY |(p.2:R)| (qO _) fun _=>tE) (G _ vY |(p.1:R)| (qO _) fun _=>tE)];linarith
     have B:(fun w=>S.indicator (fun _=>(p.2:R)) w*aO w-S.indicator (fun _=>(p.1:R)) w*aO w)=fun w=>((p.2:R)-(p.1:R))*(S.indicator (fun _=>(1:R)) w*aO w):=by ext w;by_cases h:w∈S<;>simp[h];ring
     rw[B,uT] at Y;exact b0 o (nonpos_of_mul_nonpos_right Y (BM.mpr (by exact_mod_cast hp)))
   · simp
 have c2:∀ w,|cP w|<=2:=fun w=>by have b:=(gD (fun n=>((bQ 1).2.1 w n).1) (fun n=>((bQ 1).2.1 w n).2)).1;dsimp[cP];rw[qU (by linarith[b.1,b.2.1])];linarith[b.2.2]
 have c3:∀ w,|eA w|<=2:=fun w=>by have b:=(gD (fun n=>((bQ (-1)).2.1 w n).1) (fun n=>((bQ (-1)).2.1 w n).2)).1;dsimp[eA];rw[qU (by linarith[b.1,b.2.1])];linarith[b.2.2]
 have e5:qP (aJ∩dTᶜ)=0:=by
  have e6:aJ∩dTᶜ ⊆{w∈aJ | cU (aX 1 w)≠cM (aX 1 w)}∪({w∈aJ | cU (aX (-1) w)≠cM (aX (-1) w)}∪({w∈aJ | cP w<eA w}∪{w∈aJ | eA w<cP w})):=by
   intro w ⟨t,hng⟩;dsimp[dT,cP,eA] at hng
   by_cases y:cU (aX 1 w)=cM (aX 1 w)
   · by_cases A:cU (aX (-1) w)=cM (aX (-1) w)
     · have J:cP w≠eA w:=fun Y=>hng ⟨y,A,Y⟩;rcases AX J with hl | hg
       · exact D1 (D1 (A8 ⟨t,hl⟩))
       · exact D1 (D1 (D1 ⟨t,hg⟩))
     · exact D1 (A8 ⟨t,A⟩)
   · exact A8 ⟨t,y⟩
  refine sR e6 (E4 (a1 1 (A8 rfl)) (E4 (a1 (-1) (D1 rfl)) (E4 (b7 cP eA (bQ 1).2.2.2.2.1 (bQ (-1)).2.2.2.2.1 c2 c3
     (fun e w=>⟨by simp only[cP,xT ((bQ 1).2.2.2.1 e w)],
      by simp only[eA,xT ((bQ (-1)).2.2.2.1 e w)]⟩)
     (fun s w=>⟨(fS.1 1 (A8 rfl) s w).1,(fS.1 (-1) (D1 rfl) s w).1⟩)
     (fun o hs hf=>b6 o hs hf))
    (b7 eA cP (bQ (-1)).2.2.2.2.1 (bQ 1).2.2.2.2.1 c3 c2
     (fun e w=>⟨by simp only[eA,xT ((bQ (-1)).2.2.2.1 e w)],
      by simp only[cP,xT ((bQ 1).2.2.2.1 e w)]⟩)
     (fun s w=>⟨(fS.1 (-1) (D1 rfl) s w).1,(fS.1 1 (A8 rfl) s w).1⟩)
     (fun o hs hf=>(b6 o hs hf).symm)))))
 refine ⟨c4,?_⟩;have:T3 cG:=inferInstance;have:T3 aU:=T7
 have H:dTᶜ ⊆(univ\⋃ g:aU×ℤ,aW g '' aJ)∪⋃ g:aU×ℤ,aW g '' (aJ∩dTᶜ):=fun w e7=>by
  by_cases h:w∈⋃ g:aU×ℤ,aW g '' aJ
  · obtain ⟨g,u,e8,rfl⟩:=xN.mp h;exact D1 (xN.mpr ⟨g,u,⟨e8,fun e9=>e7 (by simpa only[dT,U3,cP,eA,xT ((bQ 1).2.2.2.1 g u),xT ((bQ (-1)).2.2.2.1 g u)] using e9)⟩,rfl⟩)
  · exact A8 ⟨U6 w,h⟩
 refine sR H (E4 mA.2 (J3 fun g=>?_))
 have f0:Differentiable R (aW g):=fun u=>by
  obtain ⟨L,f1,_,_,_,_,_⟩:=iY g.1 u
  have f2:qR (bK g.2) (tJ R E3) (bD g.1 u):=eB fun i=>by
    fin_cases i
    · exact (P3 0).hasFDerivAt
    · exact (P3 1).hasFDerivAt
    · exact (P3 2).hasFDerivAt.add_const _
  exact (f2.comp u f1).differentiableAt
 exact yF qP f0.differentiableOn e5
lemma mY (p:E3):∃ s:E3 ≃L[R] E3,(s:E3 →L[R] E3)=(P3 0).smulRight (cC p)+(pZ 1).smulRight (aG p)+(pZ 2).smulRight (dM p):=by
 let e:F3->E3 →L[R] R:=fun i=>pZ i;let l:E3 →L[R] E3:=(e 0).smulRight (cC p)+(e 1).smulRight (aG p)+(e 2).smulRight (dM p);set y:=pX (p 1);set j:=pX (aH p);let h:E3 →L[R] R:=j•((y⁻¹*qD (p 2))•e 0+qC (p 2)•e 1);let f:E3 →L[R] R:=j•((-(y⁻¹*qC (p 2)))•e 0+qD (p 2)•e 1);let g:E3 →L[R] R:=e 2-aG p 2•h-aQ p 2•f;have m:∀ w,h w=aV p w 0:=fun w=>by simp[h,aV,e,y,j,xH];ring
 have n:∀ w,f w=aV p w 1:=fun w=>by simp[f,aV,e,y,j,xH];ring
 have t:∀ w,g w=aV p w 2:=fun w=>by simp[g,m w,n w,aV,e];ring
 set d:R:=aI p+cD p;have x:0<d:=by linarith[(dF p).1,(gB.2.1 p).1]
 have k:d≠0:=x.ne';let o:E3 →L[R] E3:=(d⁻¹ •(aI p•f-g)).smulRight (![1,0,0]:E3)+h.smulRight (![0,1,0]:E3)+(d⁻¹ •(cD p•f+g)).smulRight (![0,0,1]:E3)
 have q:∀ w:E3,o w=![d⁻¹*(aI p*aV p w 1-aV p w 2),aV p w 0,d⁻¹*(cD p*aV p w 1+aV p w 2)]:=fun w=>by
  have z:∀(a b c:R),a•(![1,0,0]:E3)+b•(![0,1,0]:E3)+c•(![0,0,1]:E3)=![a,b,c]:=fun a b c=>by ext i;fin_cases i<;>simp
  change (d⁻¹*(aI p*f w-g w))•(![1,0,0]:E3)+h w•(![0,1,0]:E3)+(d⁻¹*(cD p*f w+g w))•(![0,0,1]:E3)=_;rw[m w,n w,t w,z]
 have r:∀ v:E3,l v=v 1•aG p+(v 0+v 2)•aQ p+(aI p*v 2-cD p*v 0)•aP p:=fun v=>by change v 0•cC p+v 1•aG p+v 2•dM p=_;ext i;dsimp only[cC,dM,zR,B2,uX,rH];ring
 refine ⟨C7 l o (fun v=>?_) (fun u=>?_),rfl⟩
 · rw[q,eV (r v)]
   have A:d⁻¹*(aI p*(v 0+v 2)-(aI p*v 2-cD p*v 0))=v 0:=by
    have:aI p*(v 0+v 2)-(aI p*v 2-cD p*v 0)=d*v 0:=by dsimp[d];ring
    rw[this,yO k]
   have B:d⁻¹*(cD p*(v 0+v 2)+(aI p*v 2-cD p*v 0))=v 2:=by
    have:cD p*(v 0+v 2)+(aI p*v 2-cD p*v 0)=d*v 2:=by dsimp[d];ring
    rw[this,yO k]
   ext i;fin_cases i<;>simp[A,B]
 · rw[q,r];conv_rhs=>rw[fX p u]
   set a:=aV p u 0;set b:=aV p u 1;set c:=aV p u 2
   have D:d⁻¹*(aI p*b-c)+d⁻¹*(cD p*b+c)=b:=by
    have:d⁻¹*(aI p*b-c)+d⁻¹*(cD p*b+c)=d⁻¹*(d*b):=by dsimp[d];ring
    rw[this,yO k]
   have E:aI p*(d⁻¹*(cD p*b+c))-cD p*(d⁻¹*(aI p*b-c))=c:=by
    have:aI p*(d⁻¹*(cD p*b+c))-cD p*(d⁻¹*(aI p*b-c))=d⁻¹*(d*c):=by dsimp[d];ring
    rw[this,yO k]
   change a•aG p+(d⁻¹*(aI p*b-c)+d⁻¹*(cD p*b+c))•aQ p+(aI p*(d⁻¹*(cD p*b+c))-cD p*(d⁻¹*(aI p*b-c)))•aP p=a•aG p+b•aQ p+c•aP p;rw[D,E]
lemma hY (F:E3->E3) (c:R->E3->E3) (hcd:sS R 1 (fun z:R×E3=>c z.1 z.2)) (i:∀ w,c 0 w=w) (hdt:∀ w,qH (fun s=>c s w) (F w) 0) {G:Type}[L7 G][BL R G] (a:G->R) (b:G->E3) (d:G →L[R] R) (e:G →L[R] E3) (x:G) (hax:a x=0) (j:qR a d x) (k:qR b e x):qR (fun y=>c (a y) (b y)) (d.smulRight (F (b x))+e) x:=by
 set g:R×E3:=(0,b x);have h:=(hcd.differentiable tM g).hasFDerivAt;have l:qA R (fun z:R×E3=>c z.1 z.2) g (1,0)=F (b x):=(tV (f:=fun s:R=>(s,b x)) (0:R) h (((uP (0:R)).prodMk (uF (b x) (0:R))).hasDerivAt)).unique (hdt (b x));have m:∀ v:E3,qA R (fun z:R×E3=>c z.1 z.2) g (0,v)=v:=fun v=>by have n:qR (fun w=>c 0 w) _ (b x):=h.comp (b x) ((uF (0:R) (b x)).prodMk (uP (b x)));have o:qR (fun w=>c 0 w) (tJ R E3) (b x):=(uP (b x)).congr_of_eventuallyEq (qQ fun w=>i w);exact rP (sE vE (n.unique o)) v
 have p:qR (fun z:R×E3=>c z.1 z.2) (qA R (fun z:R×E3=>c z.1 z.2) g) (a x,b x):=by rw[hax];exact h
 refine (p.comp x (j.prodMk k)).congr_fderiv (rA fun u=>?_)
 have q:(d u,e u)=d u•((1:R),(0:E3))+((0:R),e u):=by ext<;>simp
 simp only[sA,J7,q,zV,vD,l,m,add_apply,sP]
lemma pI (p:E3):
 let a:F3->E3 →L[R] R:=fun i=>pZ i
 qR (fun q:E3=>bU (q 2) (aA (q 1) (bT (q 0) p)))
  ((a 0).smulRight (cC p)+(a 1).smulRight (aG p)+
   (a 2).smulRight (dM p)) 0:=by
 intro a
 have b:=hY cC bT dI.c dI.z
  (fun w=>by simpa[dI.z] using dI.d 0 w)
  (a 0) (fun _=>p) (a 0) (0:E3 →L[R] E3) (0:E3) rfl (a 0).hasFDerivAt
  (uF p (0:E3))
 have e:=hY aG aA aN.c aN.z
  (fun w=>by simpa[aN.z] using aN.d 0 w)
  (a 1) (fun q=>bT (q 0) p) (a 1) _ (0:E3) rfl (a 1).hasFDerivAt b
 have f:=hY dM bU eI.2.1 eI.1
  (fun w=>by simpa[eI.1] using eI.2.2 0 w)
  (a 2) (fun q=>aA (q 1) (bT (q 0) p)) (a 2) _ (0:E3) rfl (a 2).hasFDerivAt e
 exact f.congr_fderiv (rA fun v=>by simp[a,dI.z,aN.z];abel)
lemma pJ (p:E3):∃ m:R,0<m/\qP (sW (0:E3) m∩(fun q:E3=>bU (q 2) (aA (q 1) (bT (q 0) p))) ⁻¹' dTᶜ)=0:=by
 let a:E3->E3:=fun q=>bU (q 2) (aA (q 1) (bT (q 0) p));let f:F3->E3 →L[R] R:=fun i=>pZ i;have b:sS R 1 a:=eI.2.1.comp ((f 2).contDiff.prodMk (aN.c.comp ((f 1).contDiff.prodMk (dI.c.comp ((f 0).contDiff.prodMk sF)))));have n:=pI p;obtain ⟨o,r⟩:=mY p;have g:I4 a (o:E3 →L[R] E3) 0:=by have s:=(b.contDiffAt (x:=0)).hasStrictFDerivAt tM;rw[n.fderiv,<-r] at s;exact s
 let d:=g.toOpenPartialHomeomorph a;have t:∀ q,d q=a q:=rP g.toOpenPartialHomeomorph_coe;obtain ⟨k,z,A⟩:=yW.mp d.open_source 0 g.mem_toOpenPartialHomeomorph_source;have B:(qA R a 0).toLinearMap.det≠0:=by rw[n.fderiv,<-r];exact o.toLinearEquiv.isUnit_det'.ne_zero
 have u:qJ (fun q:E3=>(qA R a q).toLinearMap.det):=by have D:qJ (fun q:E3=>zZ (qA R a q).toLinearMap):=wV fun i=>wV fun j=>(qY i).comp ((b.continuous_fderiv tM).clm_apply (qB:qJ fun _:E3=>(pY j (1:R):E3)));simpa only[tY] using D.matrix_det
 obtain ⟨l,E,F⟩:=yW.mp (isOpen_ne.preimage u) 0 B;refine ⟨min k l,D8 z E,?_⟩;set S:=sW (0:E3) (min k l)∩a ⁻¹' dTᶜ;have v:rV S:=zI.measurableSet.inter (jF.1.compl.preimage b.continuous.measurable);have w:sW (0:E3) (min k l)⊆d.source:=Subset.trans (yA (sD _ _)) A
 have G:EK a S:=fun U H V J K=>
  d.injOn (w H.1) (w J.1) (by rw[t,t,K])
 have L:qP (a '' S)=0:=
  sR (by rintro _ ⟨q,e,rfl⟩;exact e.2) jF.2
 have N:=rY qP v (fun q _=>(b.differentiable tM q).hasFDerivAt.hasFDerivWithinAt) G (fun _=>(1:CZ))
 have O:∫⁻ q in S,qX |(qA R a q).toLinearMap.det|=0:=by
  have P:∫⁻ _ in a '' S,(1:CZ)=0:=by rw[X3];exact L
  simpa only[uW,P] using N.symm
 have y:∀ᵐ q∂(qP.restrict S),qX |(qA R a q).toLinearMap.det|=0:=(N8 (F5.comp u.abs.measurable)).mp O;rw[CR v] at y;have Q:S⊆{q | ¬(q∈S->qX |(qA R a q).toLinearMap.det|=0)}:=fun q e h=>by have T:=F (yA (sB _ _) e.1);linarith[CY.mp (h e),abs_pos.mpr T]
 exact sR Q (JD.mp y)
lemma pK (p:E3):
 let e:F3->E3 →L[R] R:=fun i=>pZ i;let c:E3 →L[R] E3:=(e 0).smulRight (cC p)+(e 1).smulRight (aG p)+(e 2).smulRight (dM p);let d:=J4 R R E3;let f:=J5 R R E3
 ∃ j:(R×E3) ≃L[R] (R×E3),
  d.prod (d.smulRight (cC p)+c.comp f)=(j:(R×E3) →L[R] (R×E3)):=by
 intro e c d f;obtain ⟨b,h⟩:=mY p
 refine ⟨C7 (d.prod (d.smulRight (cC p)+c.comp f)) (d.prod ((b.symm:E3 →L[R] E3).comp (f-d.smulRight (cC p)))) (fun⟨a,v⟩=>FL rfl (by
    change b.symm (a•cC p+c v-a•cC p)=v;have g:c v=b v:=by change c v=(b:E3 →L[R] E3) v;rw[h]
    rw[yT,g];exact b.symm_apply_apply v))
  (fun⟨a,u⟩=>FL rfl (by
    change a•cC p+c (b.symm (u-a•cC p))=u;have g:c (b.symm (u-a•cC p))=b (b.symm (u-a•cC p)):=by change c _=(b:E3 →L[R] E3) _;rw[h]
    rw[g,b.apply_symm_apply];abel)),rfl⟩
lemma pL (p:E3):
 let b:F3->E3 →L[R] R:=fun i=>pZ i;let f:E3 →L[R] E3:=(b 0).smulRight (cC p)+(b 1).smulRight (aG p)+(b 2).smulRight (dM p);let a:=J4 R R E3;let e:=J5 R R E3
 qR (fun z:R×E3=>(z.1,bT (z.2 0) (bU (z.2 2) (aA (z.2 1) (bT z.1 p)))))
  (a.prod (a.smulRight (cC p)+f.comp e)) (0,0):=by
 intro b f a e;have g w:qH (bT · w) (cC w) 0:=by simpa[dI.z] using dI.d 0 w
 have k w:qH (aA · w) (aG w) 0:=by simpa[aN.z] using aN.d 0 w
 have l w:qH (bU · w) (dM w) 0:=by simpa[eI.1] using eI.2.2 0 w
 let q i:=(b i).comp e;have h:=dI.z p;have j:=(sE (aA 0) h).trans (aN.z p);have m:=(sE (bU 0) j).trans (eI.1 p);have n:=(hY cC bT dI.c dI.z g a _ a 0 (0,0) rfl a.hasFDerivAt (uF p _)).congr_fderiv (wK _);have o:=(hY aG aA aN.c aN.z k (q 1) _ (q 1) _ (0,0) rfl (q 1).hasFDerivAt n).congr_fderiv (sE (fun w=>(q 1).smulRight (aG w)+_) h);have r:=(hY dM bU eI.2.1 eI.1 l (q 2) _ (q 2) _ (0,0) rfl (q 2).hasFDerivAt o).congr_fderiv (sE (fun w=>(q 2).smulRight (dM w)+_) j)
 have s:=(hY cC bT dI.c dI.z g (q 0) _ (q 0) _ (0,0) rfl (q 0).hasFDerivAt r).congr_fderiv ((sE (fun w=>(q 0).smulRight (cC w)+_) m).trans (show _=a.smulRight (cC p)+f.comp e by
    have t:f.comp e=(q 0).smulRight (cC p)+(q 1).smulRight (aG p)+(q 2).smulRight (dM p):=rA fun _=>rfl
    rw[t];abel))
 exact a.hasFDerivAt.prodMk s
lemma pM (p:E3):∃ a:(R×E3) ≃L[R] (R×E3),I4 (fun z:R×E3=>(z.1,bT (z.2 0) (bU (z.2 2) (aA (z.2 1) (bT z.1 p))))) (a:(R×E3) →L[R] (R×E3)) (0,0):=by let e:R×E3->R×E3:=fun z=>(z.1,bT (z.2 0) (bU (z.2 2) (aA (z.2 1) (bT z.1 p))));let b:F3->E3 →L[R] R:=fun i=>pZ i;have f:sS R 1 e:=AI.prodMk (dI.c.comp (((b 0).contDiff.comp V2).prodMk (eI.2.1.comp (((b 2).contDiff.comp V2).prodMk (aN.c.comp (((b 1).contDiff.comp V2).prodMk (dI.c.comp (AI.prodMk sF))))))));obtain ⟨a,g⟩:=pK p;refine ⟨a,?_⟩;have d:=(f.contDiffAt (x:=(0,0))).hasStrictFDerivAt tM;rw[(pL p).fderiv,g] at d;exact d
lemma pN (p:E3):∃(a r:R),0<a/\0<r/\qP (sW (0:E3) a∩(fun q:E3=>bU (q 2) (aA (q 1) (bT (q 0) p))) ⁻¹' dTᶜ)=0/\∀(b:R) (z:E3),|b|<r->z∈sW p r->∃ q∈sW (0:E3) a,bT (q 0) (bU (q 2) (aA (q 1) (bT b p)))=z:=by
 obtain ⟨k,l,m⟩:=pJ p;obtain ⟨F,d⟩:=pM p;let e:R×E3->R×E3:=fun z=>(z.1,bT (z.2 0) (bU (z.2 2) (aA (z.2 1) (bT z.1 p))));let c:=d.toOpenPartialHomeomorph e;have g:∀ z,c z=e z:=rP d.toOpenPartialHomeomorph_coe;obtain ⟨n,o,s⟩:=yW.mp c.open_source (0,0) d.mem_toOpenPartialHomeomorph_source;set a:=min k n;have h:0<a:=D8 l o;have t:J9 (c '' sW (0,0) a):=c.isOpen_image_of_subset_source zI (Subset.trans (yA (sB _ _)) s);have u:((0:R),p)∈c '' sW (0,0) a:=⟨(0,0),B7 h,by simp[g,e,dI.z,aN.z,eI.1]⟩;obtain ⟨r,v,w⟩:=yW.mp t (0,p) u;have x:qP (sW (0:E3) a∩(fun q:E3=>bU (q 2) (aA (q 1) (bT (q 0) p))) ⁻¹' dTᶜ)=0:=sR (fun _ i=>And.intro (yA (sD _ _) i.1) i.2) m;refine ⟨a,r,h,v,x,fun b z y A=>?_⟩
 obtain ⟨B,D,f⟩:=w (show dist (b,z) (0,p)<r from
  JH (by simpa[sK] using y) A)
 rcases B with ⟨j,q⟩;rw[g] at f;have E:j=b:=sE LP f;subst E;refine ⟨q,?_,sE LQ f⟩;rw[A3,wG]
 exact qV (sX ‖j‖ ‖q‖)
  (by simpa[L5,wG] using D)
lemma pO (p:E3):∃ c:R,∃ r:R,0<r/\qP {z∈sW p r | cP z≠c}=0:=by
 obtain ⟨b,r,w,x,J,K⟩:=pN p;let l:E3->E3:=fun q=>bU (q 2) (aA (q 1) (bT (q 0) p));let f:F3->E3 →L[R] R:=fun i=>pZ i;have L:vI l:=(eI.2.1.continuous.comp ((f 2).continuous.prodMk (aN.c.continuous.comp ((f 1).continuous.prodMk (dI.c.continuous.comp ((f 0).continuous.prodMk qB)))))).measurable;set g:=min b r;have a4:0<g:=D8 w x
 let m:E3≃ᵐE3:=
  {toFun:=fun q=>![q 2,q 0,q 1]
   invFun:=fun q=>![q 1,q 2,q 0]
   left_inv:=fun q=>by ext i;fin_cases i<;>rfl
   right_inv:=fun q=>by ext i;fin_cases i<;>rfl
   measurable_toFun:=zO _ fun i=>by fin_cases i<;>exact vO _
   measurable_invFun:=zO _ fun i=>by fin_cases i<;>exact vO _}
 have N:zU m qP qP:=by
  let y:F3 ≃ F3:=
   {toFun:=![1,2,0],invFun:=![2,0,1]
    left_inv:=fun i=>by fin_cases i<;>rfl
    right_inv:=fun i=>by fin_cases i<;>rfl}
  have h1:=AV (fun _:F3=>R) y
  have O:(⇑m:E3->E3)=⇑ (HO (fun _:F3=>R) y):=by ext q i;fin_cases i<;>rfl
  rwa[O]
 let d:E2×R≃ᵐE3:=bN.trans m;have A:zU d (qP.prod qP) qP:=N.comp fW;have B:rV (sW (0:E3) b∩l ⁻¹' dTᶜ):=zI.measurableSet.inter (jF.1.compl.preimage L);set j:=d ⁻¹' (sW (0:E3) b∩l ⁻¹' dTᶜ);have n:rV j:=B.preimage d.measurable;have D:(qP.prod qP) j=0:=by dsimp only[j];rw[A.measure_preimage B.nullMeasurableSet];exact J
 rw[IP n] at D;have P:=(N8 (measurable_measure_prodMk_right n)).mp D;have Q:∃ o∈Ioo (-g) g,qP ((fun a:E2=>(a,o)) ⁻¹' j)=0:=by by_contra E;push Not at E;have S:qP (Ioo (-g) g)=0:=sR (fun o T=>E o T) (JD.mp P);rw[Real.volume_Ioo,CY] at S;linarith
 obtain ⟨e,U,V⟩:=Q;have F:|e|<g:=I9.mpr U;set k:=bT e p;refine ⟨eA k,r,x,?_⟩;let W:E3->E3:=fun q=>bT (q 0) (bU (q 2) (aA (q 1) k));have X:sS R 1 W:=dI.c.comp ((f 0).contDiff.prodMk (eI.2.1.comp ((f 2).contDiff.prodMk (aN.c.comp ((f 1).contDiff.prodMk sF)))));let t:Set E2:=(fun a:E2=>(a,e)) ⁻¹' j;let Bad:Set E3:={q∈sW (0:E3) b | ![q 1,q 2]∈t}
 have Y:qP Bad=0:=by
  have Z:d ⁻¹' Bad⊆t×ˢIoo (-b) b:=by
   rintro ⟨a,s⟩ h
   have a0:|s|<b:=by
    simpa[d,bN,m] using qV (vZ (d (a,s)) 0)
      (by simpa[wG] using h.1)
   have G:![a 0,a 1]∈t:=h.2;rw[show (![a 0,a 1]:E2)=a by ext i;fin_cases i<;>rfl] at G;exact ⟨G,I9.mp a0⟩
  have a1:rV Bad:=zI.measurableSet.inter ((n.preimage (measurable_id.prodMk vY)).preimage
    (zO _ fun i=>by fin_cases i<;>exact vO _))
  rw[<-A.measure_preimage a1.nullMeasurableSet];exact sR Z (by rw[FM,V,J8])
 refine sR ?_ (yF qP (X.differentiable tM).differentiableOn Y);rintro z ⟨hzb,hzne⟩;obtain ⟨q,v,H⟩:=K e z (qL F (sB _ _)) hzb;refine ⟨q,⟨v,?_⟩,H⟩;change d (![q 1,q 2],e)∈sW (0:E3) b∩l ⁻¹' dTᶜ;rw[show d (![q 1,q 2],e)=![e,q 1,q 2] by ext i;fin_cases i<;>rfl]
 refine ⟨by
   rw[A3,wG];refine (pi_norm_lt_iff w).mpr fun i=>?_;rw[qI];fin_cases i
   · exact qL F (sD _ _)
   · exact qV (by simpa using vZ q 1) (by simpa using v)
   · exact qV (by simpa using vZ q 2) (by simpa using v),
   fun a2=>hzne ?_⟩
 set u:=bU (q 2) (aA (q 1) k);have a3:u∈dT:=a2;rw[<-H,(fS.2.1 (q 0) u).1,a3.2.2,(fS.2.2 (q 2) (aA (q 1) k)).1];exact (fS.1 (-1) (D1 rfl) (q 1) k).1
lemma pP:qP {w:E3 | ¬rB (aX 1 w) rN (nhds bO)}=0:=by
 have o:=pO;let U:R->Set E3:=fun c=>{x | ∃ r:R,0<r/\qP {z∈sW x r | cP z≠c}=0}
 have B:∀ c,J9 (U c):=fun c=>yW.mpr fun x ⟨r,d,e⟩=>⟨r,d,fun y i=>⟨r-dist y x,BM.mpr i,sR (show {z∈sW y (r-dist y x) | cP z≠c}⊆{z∈sW x r | cP z≠c} from fun z D=>
     ⟨Metric.ball_subset_ball' (by linarith) D.1,D.2⟩) e⟩⟩
 have H:∀{f j:R},f≠j->∀ x,¬(x∈U f/\x∈U j):=fun{f j} q x ⟨⟨r₁,hr₁,hz₁⟩,⟨r₂,hr₂,hz₂⟩⟩=>by
   set r:=min r₁ r₂;have d:0<r:=D8 hr₁ hr₂
   have s:sW x r⊆{z∈sW x r₁ | cP z≠f}∪{z∈sW x r₂ | cP z≠j}:=fun z e=>by
     by_cases h:cP z=f
     · exact D1 ⟨yA (sB _ _) e,by rw[h];exact q⟩
     · exact A8 ⟨yA (sD _ _) e,h⟩
   have J:=sR s (E4 hz₁ hz₂);exact (Metric.isOpen_ball.measure_pos qP ⟨x,B7 d⟩).ne' J
 obtain ⟨a,K,L,N⟩:=o 0
 have O:∀ x:E3,x∈U a:=fun x=>by
  by_contra P;let V:Set E3:=⋃ c∈({c:R | c≠a}:Set R),U c;have Q:J9 V:=isOpen_biUnion fun c _=>B c
  obtain ⟨y,_,i⟩:=isPreconnected_univ (U a) V (B a) Q (fun z _=>by
    obtain ⟨c,r,d,e⟩:=o z
    by_cases h:c=a
    · exact A8 (h▸⟨r,d,e⟩)
    · exact D1 (B5.mpr ⟨c,h,r,d,e⟩))
   ⟨0,U6 _,K,L,N⟩
   ⟨x,U6 _,by
    obtain ⟨c,r,d,E⟩:=o x
    exact B5.mpr ⟨c,fun h=>P (h▸⟨r,d,E⟩),r,d,E⟩⟩
  obtain ⟨c,q,S⟩:=B5.mp i.2;exact H q.symm y ⟨i.1,S⟩
 choose rf hrf hrfz using O
 have u:qP {z:E3 | cP z≠a}=0:=by
  have W:∀ m:ℕ,qP {z∈vF (0:E3) (m:R) | cP z≠a}=0:=fun m=>by
    obtain ⟨F,X⟩:=(wS (0:E3) (m:R)).elim_finite_subcover (fun x=>sW x (rf x)) (fun _=>zI) (fun x _=>xN.mpr ⟨x,B7 (hrf x)⟩);have Y:{z∈vF (0:E3) (m:R) | cP z≠a}⊆⋃ x∈F,{z∈sW x (rf x) | cP z≠a}:=fun z ⟨hz1,hz2⟩=>by obtain ⟨x,Z,a0⟩:=B5.mp (X hz1);exact B5.mpr ⟨x,Z,a0,hz2⟩
    exact sR Y ((DT F.countable_toSet).mpr fun x _=>hrfz x)
  have s:{z:E3 | cP z≠a}⊆⋃ m:ℕ,{z∈vF (0:E3) (m:R) | cP z≠a}:=fun z e=>by obtain ⟨m,hm⟩:=D4 ‖z‖;exact xN.mpr ⟨m,by simpa[wG] using hm.le,e⟩
  exact sR s (J3 W)
 have a1:a=bO:=by
  have G:sH aO aJ qP:=gS eF
  have k:∫ w in aJ,cP w*aO w=a*(2*qZ*bV):=by
   have a2:(fun w=>cP w*aO w) =ᵐ[qP.restrict aJ] fun w=>a*aO w:=by
    filter_upwards [GD (R0.mpr u)] with w g
    rw[HP.mp g]
   rw[integral_congr_ae a2,uT,kY]
  have a3:∀ n:ℕ,∫ w in aJ,aX 1 w n*aO w=∫ w in aJ,aI w*aO w:=fun n=>by
   set T:R:=(n:R)+1;have v:0<T:=by positivity
   dsimp[aX];change ∫ w in aJ,(T⁻¹*∫ t in (0:R)..T,_)*_=_;simp only[uL,uT]
   have l:sH (fun p:R×E3=>aI (aA p.1 p.2)*aO p.2) (Ioc (0:R) T×ˢaJ) (qP.prod qP):=by
    have a4:sH (fun p:R×E3=>(2:R)*aO p.2) (Ioc (0:R) T×ˢaJ) (qP.prod qP):=by
     unfold sH;rw[<-vL];have a5:qP (Ioc (0:R) T)≠⊤:=by rw[DF];exact E6
     exact (S8 (C:=(2:R)) a5 (by simp)).mul_prod G
    refine a4.mono' ((dO.1.continuous.comp aN.c.continuous).mul (eF.comp xF)).aestronglyMeasurable (sN (xJ.prod cI) fun p _=>by
      have b:=dF (aA p.1 p.2)
      rw[qI,rF,qU (show 0<aO _ from qF _),
       qU (by linarith[b.1])]
      exact qN (by linarith[b.2]) (qF _).le)
   unfold sH at l;rw[<-vL] at l;have a6:=F9 _ l;have hl:∫ w in aJ,(∫ t in (0:R)..T,aI (aA (1*t) w))*aO w=∫ w in aJ,∫ t in Ioc (0:R) T,aI (aA t w)*aO w:=vM cI fun w _=>by simp only[yM,wB v.le,<-FE]
   have d:∫ t in Ioc (0:R) T,∫ w in aJ,aI (aA t w)*aO w=T*∫ w in aJ,aI w*aO w:=by
    have a7:∀ t,∫ w in aJ,aI (aA t w)*aO w=∫ w in aJ,aI w*aO w:=fun t=>iZ t dO.1.continuous.measurable (M:=2) (fun w=>by
       have b:=dF w;rw[qU (by linarith[b.1])];linarith[b.2])
      jE
    rw[vM xJ fun t _=>a7 t,O6,rH,LS,DF,tZ,xS v.le]
   rw[hl,<-a6,D0 _ l,d,yO v.ne']
  have a8:=vV (fun w=>2*aO w) (fun n=>(((bQ 1).1 n).mul eF).aestronglyMeasurable) (G.const_mul 2) (fun n=>qQ fun w=>by
    have b:=(bQ 1).2.1 w n;change ‖aX 1 w n*aO w‖<=_;rw[qI,rF,qU (show 0<aO _ from qF _),qU (by linarith[b.1])]
    exact qN (by linarith[b.2]) (qF _).le)
   (GD (by
     filter_upwards [R0.mpr jF.2] with w g
     have g:w∈dT:=HP.mp g
     exact ((gD (fun n=>((bQ 1).2.1 w n).1) (fun n=>((bQ 1).2.1 w n).2)).2.1 g.1).mul rU))
  have A:∫ w in aJ,cP w*aO w=∫ w in aJ,aI w*aO w:=C9 a8 (rU.congr fun n=>(a3 n).symm);have a9:0<2*qZ*bV:=J2 (by positivity) iU;dsimp[bO];rw[<-A,k,tO a,yO a9.ne']
 rw[a1] at u;refine sR (fun w b0=>?_) (E4 jF.2 u)
 by_cases k:w∈dT
 · refine D1 fun A=>b0 ?_;rw[<-A];exact (gD (fun n=>((bQ 1).2.1 w n).1) (fun n=>((bQ 1).2.1 w n).2)).2.1 k.1
 · exact A8 k
lemma pQ {w:E3} (hw:rB (aX 1 w) rN (nhds bO)):rB (fun n:ℕ=>rG (aR w ((n:R)+1))/((n:R)+1)) rN (nhds bO):=by
 obtain ⟨_,_,_,k,m⟩:=eZ w;have o:qJ (aR w):=C_ fun s=>(k s).continuousAt;have p:qJ (cO w):=C_ fun s=>(m s).continuousAt;have e:qJ (fun s=>aI (aA s w)):=dO.1.continuous.comp (aN.c.continuous.comp (qS.prodMk qB));set C:=|rG (aR w 1)|+6
 have q:∀ n:ℕ,1<=n->|rG (aR w ((n:R)+1))/((n:R)+1)-aX 1 w n|<=C/((n:R)+1):=fun n h=>by
  set T:R:=(n:R)+1;have g:1<=T:=by dsimp[T];linarith[show (1:R)<=(n:R) by exact_mod_cast h]
  have l:0<T:=by linarith
  have i:tG (fun s=>cO w s/aR w s) (uIcc 1 T):=fun s d=>by
   rw[L9 g] at d
   have j:0<aR w s:=qL (by linarith[d.1])
    ((dZ w).1 (by linarith[d.1])).1
   exact (p.continuousAt.div o.continuousAt j.ne').continuousWithinAt
  have B:=qM (f:=fun s=>rG (aR w s)) (a:=1) (b:=T) (fun s d=>by
    rw[L9 g] at d
    have j:0<aR w s:=qL (by linarith[d.1])
     ((dZ w).1 (by linarith[d.1])).1
    exact ((J1 j.ne').comp s (k s)).congr_deriv
     (by rw[xH,tO]))
   (i.intervalIntegrable)
  have D:=rX (e.intervalIntegrable (μ:=qP) 0 1) (e.intervalIntegrable (μ:=qP) 1 T)
  have E:|∫ s in (1:R)..T,(cO w s/aR w s-aI (aA s w))|<=3:=by
   refine qE (tS g) ?_;have r:sZ (fun s=>|cO w s/aR w s-aI (aA s w)|) qP 1 T:=(i.sub e.continuousOn).abs.intervalIntegrable
   refine qE (rJ g r
    ((by fun_prop:qJ fun s=>2*pX (-(19/10)*(s-1))).intervalIntegrable _ _)
    fun s d=>pG w d.1) ?_
   have t:∀ s,qH (fun x=> -(20/19)*pX (-(19/10)*(x-1))) (2*pX (-(19/10)*(s-1))) s:=fun s=>(((rQ _).comp s (((rZ s).sub_const 1).const_mul (-(19/10)))).const_mul
     (-(20/19))).congr_deriv (by simp;ring)
   have u:∀ s,qH (fun x:R=> -(20/19:R)*pX (-(19/10:R)*(x-1))) (2*pX (-(19/10:R)*(s-1))) s:=fun s=>by
    have v:qH (fun x:R=> -(19/10:R)*(x-1)) (-(19/10:R)) s:=
     (((rZ s).sub_const 1).const_mul (-(19/10:R))).congr_deriv (by ring)
    have y:=(S0 (h₂:=pX) s (rQ (-(19/10:R)*(s-1))) v).const_mul (-(20/19:R));exact y.congr_deriv (by ring)
   clear t
   rw[qM (fun s _=>u s)
    ((by fun_prop:qJ fun s=>2*pX (-(19/10)*(s-1))).intervalIntegrable _ _)]
   simp only[N1,vS,sM];linarith[qF (-(19/10)*(T-1))]
  have F:|∫ s in (0:R)..1,aI (aA s w)|<=2:=by
   simpa[qI] using qT
    (a:=0) (b:=1) (C:=2) (f:=fun s=>aI (aA s w)) fun s _=>by have b:=dF (aA s w);rw[qI,qU (by linarith[b.1])];linarith[b.2]
  dsimp[aX];simp only[yM];change |rG (aR w T)/T-T⁻¹*∫ s in (0:R)..T,aI (aA s w)|<=C/T;rw[<-zY,<-sub_div,JI,qU l];refine rR ?_ l.le;have z:rG (aR w T)- ∫ s in (0:R)..T,aI (aA s w)=rG (aR w 1)-(∫ s in (0:R)..1,aI (aA s w))+∫ s in (1:R)..T,(cO w s/aR w s-aI (aA s w)):=by rw[tH i.intervalIntegrable (e.intervalIntegrable 1 T)];linarith
  rw[z];dsimp[C];linarith[tN (rG (aR w 1)- ∫ s in (0:R)..1,aI (aA s w)) (∫ s in (1:R)..T,(cO w s/aR w s-aI (aA s w))),S3 (rG (aR w 1)) (∫ s in (0:R)..1,aI (aA s w))]
 have A:rB (fun n:ℕ=>rG (aR w ((n:R)+1))/((n:R)+1)-aX 1 w n) rN (nhds 0):=squeeze_zero_norm' (by
    filter_upwards [wI 1] with n h
    simpa only[qI] using q n h)
    (by simpa only[vS,mul_one_div] using tF.const_mul C)
 simpa using A.add hw
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172577.main) := by
 intro c8;let Bad3:Set E3:={w | ¬rB (aX 1 w) rN (nhds bO)}
 have Y:rV Bad3:=by
  have:Bad3={w | ∀ k:ℕ,∃ N:ℕ,∀ n ≥ N,|aX 1 w n-bO|<1/((k:ℝ)+1)}ᶜ:=by ext w;simp only[Bad3,mem_compl_iff,U3,yE,sK];refine not_congr ⟨fun h k=>h _ (by positivity),fun h ε c9=>?_⟩;obtain ⟨k,hk⟩:=D4 (1/ε);obtain ⟨N,hN⟩:=h k;refine ⟨N,fun n hn=>qL (hN n hn) ?_⟩;rw[wN (by positivity)];have:=(uK c9).mp hk;linarith
  have d0:{w | ∀ k:ℕ,∃ N:ℕ,∀ n ≥ N,|aX 1 w n-bO|<1/((k:ℝ)+1)}=⋂ k:ℕ,⋃ N:ℕ,⋂ n:ℕ,{w | N<=n->|aX 1 w n-bO|<1/((k:ℝ)+1)}:=by ext w;simp
  rw[this,d0];refine KD (P6 fun k=>zM fun N=>P6 fun n=>?_)
  by_cases h:N<=n
  · have:{w | N<=n->|aX 1 w n-bO|<1/((k:ℝ)+1)}=
     {w | |aX 1 w n-bO|<1/((k:ℝ)+1)}:=by ext w;simp[h]
    rw[this];exact V1.preimage ((((bQ 1).1 n).sub qB).abs.measurable)
  · have:{w | N<=n->|aX 1 w n-bO|<1/((k:ℝ)+1)}=univ:=by ext w;simp[h]
    rw[this];exact KM
 have a5:(qP.prod qP) (bN ⁻¹' Bad3)=0:=by rw[fW.measure_preimage Y.nullMeasurableSet];exact pP
 rw[ET (Y.preimage bN.measurable)] at a5;have d1:=(N8 (measurable_measure_prodMk_left (Y.preimage bN.measurable))).mp a5;have d2:∃ q:F2->ℝ,qP (IW q ⁻¹' (bN ⁻¹' Bad3))=0:=by by_contra a6;push Not at a6;have Q:qP (sW (0:F2->ℝ) 1)=0:=sR (fun q _=>a6 q) (JD.mp d1);exact (Metric.isOpen_ball.measure_pos qP ⟨0,B7 uR⟩).ne' Q
 obtain ⟨S,d3⟩:=d2;let e:H2:=⟨⟨S 0,pX (S 1)⟩,qF (S 1)⟩
 have d4:∀ d:ℝ,bN (S,d)=aF e d:=fun d=>by ext i;fin_cases i<;>simp[bN,aF,e]
 have d5:0<(fR-bO)/2:=by linarith[kF.2,mM.2]
 obtain ⟨δ,d6,d7⟩:=c8 2 (by omega) fF lR gM oB
  H2 fA gX cA nW cR jP
  e () trivial (cV e) (kA e) fR (mL e)
  ((fR-bO)/2) d5
 let fn:ℕ->ℝ->ℝ:=fun n d=>rG (aR (aF e d) ((n:ℝ)+1))/((n:ℝ)+1)
 have d8:∀ n,qJ (fn n):=fun n=>by
  set T:ℝ:=(n:ℝ)+1;have a7:0<T:=by positivity
  have D:qJ (fun d:ℝ=>aR (aF e d) T):=by
   have U:qJ (aF e):=wV fun i=>by fin_cases i<;> [exact qB;exact qB;exact qS]
   have V:qJ (fun d:ℝ=>qA ℝ (aA T) (aF e d) (aP (aF e d))):=by have d9:sS ℝ 1 (aA T):=aN.c.comp (sF.prodMk D3);exact ((d9.continuous_fderiv tM).comp U).clm_apply qB
   have W:qJ (fun d:ℝ=>aA T (aF e d)):=(aN.c.continuous.comp (qB.prodMk qS)).comp U;dsimp[aR,aV,aH];exact (sC.comp (eL.continuous.comp W)).mul (((((qY (0:F3)).comp V).div (sC.comp ((qY (1:F3)).comp W)) (fun _=>(qF _).ne')).neg.mul (Z7.comp ((qY (2:F3)).comp W))).add (((qY (1:F3)).comp V).mul (Z6.comp ((qY (2:F3)).comp W))))
  exact (D.log fun d=>(qL a7 ((dZ _).1 a7.le).1).ne').div_const T
 have e0:∀ᵐ d:ℝ∂qP,d∈Ico (0:ℝ) (2*qZ)->rB (fun n=>fn n d) rN (nhds bO):=by
  filter_upwards [R0.mpr d3] with d l _
  have e1:rB (aX 1 (aF e d)) rN (nhds bO):=by rw[<-d4 d];exact HP.mp l
  exact pQ e1
 obtain ⟨J,Z,e2,a8,e3⟩:=BU (fun n=>(d8 n).stronglyMeasurable) stronglyMeasurable_const wF
  (by rw[S1];exact E6) e0 (show 0<min (δ/2) 1 by positivity)
 set o:Set ℝ:=Ico (0:ℝ) (2*qZ)\J;have E:rV o:=measurableSet_Ico.diff e2;have G:o⊆Ico (0:ℝ) (2*qZ):=W8
 have X:0<qP o/\qP o< ⊤:=by
  refine ⟨?_,qV (I0 G) (by rw[S1];exact W0)⟩;have e4:=Set.sdiff_union_of_subset Z;have a9:qP (Ico (0:ℝ) (2*qZ))<=qP o+qP J:=by rw[<-e4];exact HA o J
  by_contra Q;have hz:qP o=0:=FF.mp (U7.mp Q);rw[hz,xE,S1,tZ] at a9;have s:=qE a9 (qE a8 (xQ (sB _ _)));have h2:=(HN tI).mp s;linarith[Real.two_le_pi]
 set C:Set (F2->ℝ):=bM e '' o;have b0:C⊆A9 gX () e:=by rintro _ ⟨d,_,rfl⟩;exact gO e d
 have b1:rV C:=by
  have e5:vI (fun v:F2->ℝ=>
   let w:F2->ℝ:=pX (aK (aB e))•v;let a:=yX ((w 0:ℂ)+(w 1:ℂ)*qW)
   if 0<=a then a else a+2*qZ):=by
   have A:vI (fun v:F2->ℝ=>yX (((pX (aK (aB e))*v 0:ℝ):ℂ)+((pX (aK (aB e))*v 1:ℝ):ℂ)*qW)):=
    CV.comp (by fun_prop:qJ fun v:F2->ℝ=>
     ((pX (aK (aB e))*v 0:ℝ):ℂ)+
     ((pX (aK (aB e))*v 1:ℝ):ℂ)*qW).measurable
   exact Measurable.ite (GC.preimage A) A (A.add vY)
  have e6:C=A9 gX () e∩(fun v:F2->ℝ=>
    let w:F2->ℝ:=pX (aK (aB e))•v;let a:=yX ((w 0:ℂ)+(w 1:ℂ)*qW)
    if 0<=a then a else a+2*qZ) ⁻¹' o:=by
   have b2:∀ d∈Ico (0:ℝ) (2*qZ),
    (let w:F2->ℝ:=pX (aK (aB e))•bM e d
     let a:=yX ((w 0:ℂ)+(w 1:ℂ)*qW)
     if 0<=a then a else a+2*qZ)=d:=fun d l=>by
    have U:pX (aK (aB e))•bM e d=![qD d,qC d]:=by dsimp[bM];rw[X4,<-rC,vT,sM,Y1]
    dsimp only;rw[U];simp only[rM,rW];set a:ℝ:=yX ((qD d:ℂ)+(qC d:ℂ)*qW);change (if 0<=a then a else a+2*qZ)=d
    by_cases b3:d<=qZ
    · have A:a=d:=by
       change yX _=_
       rw[zJ,zK,
        Y0 ⟨by linarith[l.1,K5],b3⟩]
      rw[A,R4 l.1]
    · push Not at b3
      have A:a=d-2*qZ:=by
       change yX _=_
       rw[<-Real.cos_sub_two_pi d,<-Real.sin_sub_two_pi d,zJ,zK,
        Y0 ⟨by linarith,by linarith[l.2]⟩]
      rw[A,HB (by linarith[l.2])];ring
   ext v;constructor
   · rintro ⟨d,l,rfl⟩;refine ⟨gO e d,?_⟩;rw[G9,b2 d (G l)];exact l
   · rintro ⟨V,b4⟩;obtain ⟨d,a0,rfl⟩:=iW e V;rw[G9,b2 d a0] at b4;exact ⟨d,b4,rfl⟩
  have a1:CO (A9 gX () e):=
   DU (by dsimp[bE];fun_prop:qJ fun v:F2->ℝ=>
          bE (aB e) v v) qB
  rw[e6];exact a1.measurableSet.inter (E.preimage e5)
 have e7:EM gX () e (A9 gX () e\C)<qX δ:=by
  have a1:CO (A9 gX () e):=
   DU (by dsimp[bE];fun_prop:qJ fun v:F2->ℝ=>
          bE (aB e) v v) qB
  rw[oD e _ (a1.measurableSet.diff b1)]
  have e8:{d:ℝ | d∈Ico (0:ℝ) (2*qZ)/\bM e d∈A9 gX () e\C}=J:=by
   ext d;constructor
   · rintro ⟨a0,_,e9⟩;by_contra f0;exact e9 ⟨d,⟨a0,f0⟩,rfl⟩
   · intro a2;refine ⟨Z a2,gO e d,?_⟩;rintro ⟨h5,b5,K⟩;exact b5.2 (jQ e (G b5) (Z a2) K▸a2)
  rw[e8]
  exact qV a8
   ((Y7 d6).mpr (qV (sD _ _) (by linarith)))
 have f1:CP cR (cV e) C bO:=by
  have L:∀ R:ℝ,0<R->0<cR (cV e '' yU R C)/\cR (cV e '' yU R C)< ⊤:=fun R p=>by
    refine ⟨?_,qV (I0 (Set.image_mono (show yU R C⊆yU R (A9 gX () e) from fun v ⟨t,F,u,hu,hvu⟩=>⟨t,F,u,b0 hu,hvu⟩))) (by rw[hO e p];exact (eN e p).2.1.lt_top)⟩;rw[kB e p E G]
    have f2:∀ d∈o,qX (R^2/2)<=qX (∫ r in (0:ℝ)..R,aR (aF e d) r):=fun d _=>by
     refine xQ ?_;have D:qJ (aR (aF e d)):=C_ fun r=>((eZ _).2.2.2.1 r).continuousAt;have hm:=rJ p.le (qS.intervalIntegrable (μ:=qP) 0 R) (D.intervalIntegrable (μ:=qP) 0 R) fun r z=>((dZ _).1 z.1).1
     have b6:∫ r in (0:ℝ)..R,(r:ℝ)=R^2/2:=by
      have b6:=qM (f:=fun x:ℝ=>x^2/2) (f':=fun x:ℝ=>x)
       (fun x _=>by simpa using (hasDerivAt_pow 2 x).div_const (2:ℝ))
       (qS.intervalIntegrable 0 R)
      linarith
     exact qE (BB b6.symm) hm
    refine qL ?_ (E1 E f2);rw[M4];exact LD (EX.mpr (by positivity)).ne' X.1.ne'
  refine ⟨by filter_upwards [uC (0:ℝ)] with R p
             exact ⟨(L R p).1.ne',(L R p).2.ne⟩,
   yE.mpr fun B h6=>?_⟩
  set g:ℝ:=min (B/2) (1/2);have f3:0<g:=by positivity
  have f4:0<bO-g:=by have:g<=1/2:=sB _ _;linarith[kF.1]
  obtain ⟨O,b7⟩:=Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp e3 g f3)
  have b8:∀(w:E3) {a b:ℝ},0<=a->a<=b->aR w a<=aR w b:=fun w {a b} A a3=>vU (yI a b) (C_ fun r=>((eZ w).2.2.2.1 r).continuousAt).continuousOn (fun r _=>((eZ w).2.2.2.1 r).differentiableAt.differentiableWithinAt) (fun r z=>by
     rw[((eZ w).2.2.2.1 r).deriv]
     linarith[((dZ w).1 (qE A (xC z).1)).2.1])
    (wD.mpr a3) (wO.mpr a3) a3
  set y:ℝ:=(qP o).toReal;have b9:0<y:=D6 X.1.ne' X.2.ne;have f5:rB (fun R:ℝ=>(rG y-2*(bO-g))/R) rN (nhds 0):=rU.div_atTop (yZ:rB (fun R:ℝ=>R) rN rN)
  have f6:rB rT rN rN:=AT.mpr fun b:ℝ=>⟨(max b 0)^2,fun R p=>by
    have f7:0<=max b 0:=sX _ _
    exact qE (sQ b 0) (by rw[<-Q4 f7];exact BF p)⟩
  have f8:rB (fun R:ℝ=>(rG y+(bO+g))/R+2/rT R) rN (nhds 0):=by have t1:rB (fun R:ℝ=>(rG y+(bO+g))/R) rN (nhds 0):=rU.div_atTop yZ;have t2:rB (fun R:ℝ=>(2:ℝ)/rT R) rN (nhds 0):=rU.div_atTop f6;simpa using t1.add t2
  obtain ⟨c0,f9⟩:=(f5.eventually (U9 (show -(B/2)<0 by linarith)
   (by linarith:(0:ℝ)<B/2))).exists_forall_of_atTop
  obtain ⟨c1,g0⟩:=(f8.eventually (U9 (show -(B/2)<0 by linarith)
   (by linarith:(0:ℝ)<B/2))).exists_forall_of_atTop
  refine ⟨max ((O:ℝ)+3) (max c0 c1),fun R p=>?_⟩;have h7:(O:ℝ)+3<=R:=qE (sQ _ _) p;have j:0<R:=by linarith[tW (α:=ℝ) O]
  set m:=AJ R;have h8:=FQ j.le;have g1:R<(m:ℝ)+1:=X9 R;have h9:O+2<=m:=JC (by push_cast;linarith);set k:=m-2;have g2:O<=k:=by omega
  have i0:(k:ℝ)+1<=R-1:=by
   have:((k+2:ℕ):ℝ)=(m:ℝ):=by exact_mod_cast AS (by omega:2<=m)
   push_cast at this;linarith
  have g3:R-2<=(k:ℝ)+1:=by
   have:((k+2:ℕ):ℝ)=(m:ℝ):=by exact_mod_cast AS (by omega:2<=m)
   push_cast at this;linarith
  have c2:0<=(k:ℝ)+1:=by positivity
  have c3:∀ d∈o,pX ((bO-g)*(R-2))<=∫ r in (0:ℝ)..R,aR (aF e d) r/\(∫ r in (0:ℝ)..R,aR (aF e d) r)<=R*pX ((bO+g)*(R+1)):=fun d l=>by
    set w:=aF e d;have D:qJ (aR w):=C_ fun r=>((eZ w).2.2.2.1 r).continuousAt;have c4:|fn k d-bO|<g:=by simpa[sK,I3] using b7 k g2 d l
    have c5:|fn m d-bO|<g:=by simpa[sK,I3] using b7 m (by omega) d l
    have g4:pX ((bO-g)*((k:ℝ)+1))<=aR w ((k:ℝ)+1):=by
     have s:bO-g<rG (aR w ((k:ℝ)+1))/((k:ℝ)+1):=by dsimp[fn] at c4;linarith[(I9.mp c4).1]
     rw[BW (by positivity)] at s
     have a4:0<aR w ((k:ℝ)+1):=
      qL (by positivity) ((dZ w).1 (by positivity)).1
     rw[<-vJ a4];exact sI.mpr s.le
    have g5:aR w ((m:ℝ)+1)<=pX ((bO+g)*((m:ℝ)+1)):=by
     have s:rG (aR w ((m:ℝ)+1))/((m:ℝ)+1)<bO+g:=by dsimp[fn] at c5;linarith[(I9.mp c5).2]
     rw[uK (by positivity)] at s
     have a4:0<aR w ((m:ℝ)+1):=
      qL (by positivity) ((dZ w).1 (by positivity)).1
     rw[<-vJ a4];exact sI.mpr s.le
    refine ⟨?_,?_⟩
    · have i1:=rX (D.intervalIntegrable (μ:=qP) 0 ((k:ℝ)+1)) (D.intervalIntegrable (μ:=qP) ((k:ℝ)+1) R);have Q:0<=∫ r in (0:ℝ)..((k:ℝ)+1),aR w r:=zS c2 fun r z=>qE z.1 ((dZ w).1 z.1).1
      have s:(R-((k:ℝ)+1))*aR w ((k:ℝ)+1)<=∫ r in ((k:ℝ)+1)..R,aR w r:=by
       simpa using rJ (by linarith) (tQ (μ:=qP))
        (D.intervalIntegrable _ _) fun r z=>b8 w c2 z.1
      have i2:aR w ((k:ℝ)+1)<=(R-((k:ℝ)+1))*aR w ((k:ℝ)+1):=
       W4 (qE (qF _).le g4) (by linarith)
      have c6:pX ((bO-g)*(R-2))<=pX ((bO-g)*((k:ℝ)+1)):=sI.mpr (qG g3 f4.le);linarith
    · have s:∫ r in (0:ℝ)..R,aR w r<=R*aR w ((m:ℝ)+1):=by simpa using rJ j.le (D.intervalIntegrable _ _) (tQ (μ:=qP)) fun r z=>b8 w z.1 (qE z.2 g1.le)
      have g6:0<bO+g:=by linarith[kF.1]
      have c6:pX ((bO+g)*((m:ℝ)+1))<=pX ((bO+g)*(R+1)):=
       sI.mpr (qG (by linarith) g6.le)
      exact qE s (qG (qE g5 c6) j.le)
  set H:=(cR (cV e '' yU R C)).toReal
  have g7:y*pX ((bO-g)*(R-2))<=H:=by
   have K:qX (pX ((bO-g)*(R-2)))*qP o<=cR (cV e '' yU R C):=by rw[kB e j E G,<-M4];exact E1 E fun d l=>xQ (c3 d l).1
   have F:=wZ (L R j).2.ne K;rw[EZ,xS (qF _).le,tO] at F;exact F
  have g8:H<=y*(R*pX ((bO+g)*(R+1))):=by
   have K:cR (cV e '' yU R C)<=qX (R*pX ((bO+g)*(R+1)))*qP o:=by rw[kB e j E G,<-M4];exact E1 E fun d l=>xQ (c3 d l).2
   have F:=wZ (KN E6 X.2.ne) K;rw[EZ,xS (by positivity),tO] at F;exact F
  have i3:bO-B<rG H/R:=by
   have s:(rG y-2*(bO-g))/R+(bO-g)<=rG H/R:=by
    have P:=yJ (by positivity) g7;rw[U0 b9.ne' (qF _).ne',zQ] at P;have hd:=rR P j.le
    have g9:(rG y+(bO-g)*(R-2))/R=
     (rG y-2*(bO-g))/R+(bO-g):=by field_simp[j.ne'];ring
    linarith
   have h2:=(f9 R (qE (sQ c0 c1) (qE (sX _ _) p))).1;linarith[show g<=B/2 from sD _ _]
  have i4:rG H/R<bO+B:=by
   have s:rG H/R<=(rG y+(bO+g))/R+2/rT R+(bO+g):=by
    have P:=yJ (D6 (L R j).1.ne' (L R j).2.ne) g8
    rw[U0 b9.ne' (by positivity),U0 j.ne' (qF _).ne',
     zQ] at P
    have i5:rG R/R<=2/rT R:=by
     have c7:rT R^2=R:=wP j.le
     have h3:rG R<=2*rT R:=by
      conv_lhs=>rw[<-c7,IZ,Nat.cast_ofNat]
      have:=Real.log_le_sub_one_of_pos (BN.mpr j);linarith
     have h4:0<rT R:=BN.mpr j
     calc
      rG R/R<=(2*rT R)/(rT R^2):=by rw[c7];exact rR h3 j.le
      _=2/rT R:=by field_simp[h4.ne']
    have hd:=rR P j.le;have g9:(rG y+(rG R+(bO+g)*(R+1)))/R=(rG y+(bO+g))/R+rG R/R+(bO+g):=by field_simp[j.ne'];ring
    linarith
   have h2:=(g0 R (qE (qE (sX _ _) (sX _ _)) p)).2;linarith[show g<=B/2 from sD _ _]
  rw[sK,I9];exact ⟨by linarith,by linarith⟩
 have i6:=d7 C b0 b1 e7 bO f1;linarith[kF.2,mM.2]
end
