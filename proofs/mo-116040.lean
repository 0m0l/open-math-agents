import OMAStatements.S_mo_116040
-- Problem: Invariant curves of rational functions
-- Upstream: statements/mo-116040.lean (OMA.S_mo_116040.main)
-- Credit: @magician-blue
-- Sources of ported code: https://github.com/google-deepmind/formal-papers-2025/blob/main/arxiv/2512.00278/Papers/arxiv_2512_00278/AnalyticSpectralDecomp.lean https://www.math.univ-toulouse.fr/~buff/Preprints/Conjugacy/Conjugacy.pdf https://github.com/lefttosolve2/open-math-agents/blob/main/{proofs/erdos-1117,proofs/mo-390620,reductions/InverseGalois.inverse_galois_problem.variants.complex_rational_functions.R1}.lean https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/Schoenflies/InitialPair.lean https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/{Geometry/Manifold/Instances/OnePoint/Basic,Geometry/Manifold/Complex/Chart,Analysis/Complex/RiemannSurface/IdentityTheorem,Algebra/Polynomial/Derivative,Analysis/Polynomial/Order,Analysis/Complex/Poisson/Basic,Analysis/Complex/Poisson/Integral,Topology/Compactness/LocalComparison,Analysis/PDE/Harnack/Basic,Analysis/PDE/Harnack/Convergence,Topology/ConnectedComponents,Analysis/Complex/Conformal/Inverse/Function,Analysis/Complex/Conformal/ImageSimplyConnected}.lean https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Complex/Liouville.lean https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/{Analysis/Complex/InjectiveEntireIsAffine,Analysis/Complex/CasoratiWeierstrass,Topology/Covering/UniversalCover,Geometry/Manifold/SmoothCoveringMap}.lean https://github.com/openai/math/blob/HEAD/lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Compact/Cover.lean https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/{Complex/UnimodularLevelCurves/BlaschkeQuotient,CoronaCauchyBeltrami/RiemannUniformization/PlanarHarmonic,CoronaCauchyBeltrami/RiemannUniformization/SurfaceHarmonic,CoronaCauchyBeltrami/RiemannUniformization/Monodromy,CoronaCauchyBeltrami/RiemannUniformization/GreenFunction,CoronaCauchyBeltrami/RiemannUniformization/SchwarzAlternating,CoronaCauchyBeltrami/RiemannUniformization/ParabolicDipole,CoronaCauchyBeltrami/RiemannUniformization}.lean https://arxiv.org/abs/1502.07336 https://arxiv.org/abs/1108.1900 https://arxiv.org/abs/2102.01019 https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/RiemannMapping.lean
open Filter
open scoped Topology NNReal ENNReal
open _root_ renaming Nat->O
open _root_ renaming Real->Z
open _root_ renaming Complex->o
open OnePoint renaming some->W7,infty->W9,coe_injective->Xh,infty_ne_coe->X7,ne_infty_iff_exists->Yc,coe_ne_infty->Y6,map->Zf,rec->BB,continuous_coe->BP,denseRange_coe->IS,isOpenEmbedding_coe->OA
open _root_ renaming OnePoint->W8,starRingEnd->Xa,TopologicalSpace->Xb,congrArg->Xc,AnalyticAt->Xd,RatFunc->Xe,ChartedSpace->Xf,ContinuousOn->Xg,SimplyConnectedSpace->Xk,mdifferentiableAt_iff_differentiableAt->Xn,Continuous->Xo,Polynomial->Xp,IsManifold->Xr,mem_sphere_zero_iff_norm->Xs,AnalyticOnNhd->Xu,IsCoprime->Xw,analyticAt_const->Xx,starRingEnd_self_apply->Xy,continuousOn_const->Xz,self_mem_nhdsWithin->X0,IsOpen->X1,MDifferentiableAt->X2,finsum_eq_sum_of_support_subset->X3,mul_le_mul_of_nonneg_left->X4,ContinuousAt->X5,congrFun->X9,analyticAt_id->Ya,mem_ball_zero_iff->Yb,eventually_of_mem->Yd,pow_ne_zero->Ye,continuous_subtype_val->Yf,norm_nonneg->Yg,IntermediateField->Yi,analyticOrderAt->Yj,continuous_const->Yk,ContMDiff->Yl,ContDiff->Ym,ConnectedSpace->Yn,mem_closedBall_zero_iff->Yo,poissonKernel->Yp,Filter->Ys,differentiableAt_const->Yt,T2Space->Yw,isOpen_iff_mem_nhds->Yz,sub_eq_zero->Y2,CircleIntegrable->Y4,mul_assoc->Y8,mul_ne_zero->Zd,if_neg->Zg,le_max_right->Zh,IsCoveringMap->Zi,contMDiffAt_symm_of_mem_maximalAtlas->Zm,one_le_two->Zo,ContMDiffAt->Zq,eventually_nhdsWithin_iff->Zv,norm_pos_iff->Zw,abs_of_pos->Z2,mul_comm->Z3,continuous_iff_continuousAt->Z4,differentiableAt_id->Z5,eventuallyConst_iff_exists_eventuallyEq->Z6,mul_right_cancel₀->Z7,contMDiffAt_of_mem_maximalAtlas->AB,contMDiffAt_iff_contDiffAt->AC,mul_le_mul_of_nonneg_right->AD,isCompact_closedBall->AE,isPreconnected_iff_subset_of_disjoint->AF,Subgroup->AH,isClosed_singleton->AI,LocallyPathConnectedSpace->AJ,contMDiffOn_symm_of_mem_maximalAtlas->AK,continuous_id->AL,le_max_left->AM,MeromorphicAt->AS,dvd_mul_right->AT,finsum_mem_eq_finite_toFinset_sum->AU,one_mul->AV,one_ne_zero->AW,DiscreteTopology->AY,norm_ne_zero_iff->BC,one_pos->BD,mem_sphere_iff_norm->BI,lt_of_le_of_ne->BL,dist_eq_norm->BQ,interior_subset->BS,NormedAddCommGroup->BV,Tendsto->BW,mdifferentiableAt_atlas_symm->CB,subset_closure->CE,Diffeomorph->CK,isOpen_ne->CL,isPreconnected_univ->CM,frontier->CR,div_eq_iff->CX,analyticOrderAt_congr->DB,le_antisymm->DD,map_mul->DE,deriv->DJ,IsOpenMap->DP,PreconnectedSpace->DQ,contMDiffOn_of_mem_maximalAtlas->DR,continuousOn_univ->DS,isOpen_interior->DT,modelWithCornersSelf_coe->DU,BddAbove->DW,Nonempty->DY,cofinite->EA,smul_eq_mul->EC,zero_pow->ED,Differentiable->EG,add_comm->EM,half_pos->EN,Finite->ER,add_left_cancel->ET,if_pos->EV,max_eq_right->EW,mem_nhds_iff->EX,sub_ne_zero->EY,div_mul_cancel₀->FD,inferInstance->FE,sub_eq_iff_eq_add->FF,not_not->FJ,continuousOn_of_locally_continuousOn->FN,isOpen_univ->FU,continuousWithinAt_union->FV,dvd_mul_left->FW,sub_sub_sub_cancel_right->FX,ContinuousWithinAt->GD,PathConnectedSpace->GG,dvd_rfl->GI,isUnit_iff_ne_zero->GK,le_rfl->GM,mem_of_superset->GO,meromorphicOrderAt->GP,subset_antisymm->GQ,circleIntegrable_const->GY,tendsto_nhdsWithin_iff->GZ,FiniteDimensional->HB,IsConnected->HC,IsLocalHomeomorph->HD,NormedSpace->HE,closure->HG,mul_one->HH,poissonKernel_def->HI,Ioo_mem_nhdsGT->HJ,DifferentiableAt->HW,ENNReal->HX,FundamentalGroup->HY,abs_of_nonneg->II,interior->IK,le_div_iff₀->IL,nonZeroDivisors_le_comap_nonZeroDivisors_of_injective->IN,HasDerivAt->IR,add_le_add->IV,sub_nonneg->IW,AddSubgroup->IX,ContMDiffOn->JA,EventuallyConst->JC,MeasurableSpace->JD,closure_minimal->JH,connectedComponentIn_subset->JI,continuousAt_id->JJ,div_ne_zero->JK,extChartAt_coe_symm->JL,map_one->JM,mul_inv_rev->JN,mul_pow->JO,sq_nonneg->JP,orderOf_dvd_iff_pow_eq_one->KA,MulAut->KD,add_zero->KE,le_sup_right->KF,mul_left_cancel₀->KH,norm_mul->KI,unitInterval->KJ,zero_add->KK,div_eq_mul_inv->KO,sub_add_cancel->KQ,tendstoLocallyUniformlyOn_iff_forall_isCompact->KW,heq_of_eq->LB,mem_ball_iff_norm->LC,Disjoint->LR,Group->LS,convex_ball->LX,dist_triangle->LY,le_abs_self->MA,le_csSup->MB,le_sup_left->MC,max_eq_left->MD,min_le_left->ME,sub_zero->MG,mem_codiscreteWithin_iff_forall_mem_nhdsNE->MK,IsPathConnected->MV,closure_ball->NA,contMDiffAt_iff->NB,dist_comm->NC,false->NE,inter_mem->NG,isDiscrete_iff_forall_mem_exists_isOpen->NI,min_le_right->NJ,norm_sub_rev->NK,IsClosed->NN,algebraMap->NR,map_div₀->NT,map_zero->NU,mul_zero->NV,infinite_of_mem_nhds->OC,div_eq_div_iff->OE,eventually_all->OF,extChartAt_coe->OG,hasDerivAt_pow->OH,not_lt->OI,abs_one->OP,analyticOrderAt_pow->OQ,continuousAt_inv₀->OS,dif_neg->OT,div_pos->OU,mul_eq_zero->OV,norm_sub_le->OW,tendsto_nhds_unique_of_eventuallyEq->OX,zero_le_one->OY,zero_lt_one->OZ,zero_ne_one->PA,MeasurableSet->PF,Monotone->PG,circleMap->PJ,cocompact->PK,continuousAt_const->PL,div_le_iff₀->PM,div_mul_eq_mul_div->PN,eq_of_heq->PO,hasDerivAt_id->PP,meromorphicOn_univ->PQ,mul_left_comm->PR,nhdsNE_le_cofinite->PS,pow_orderOf_eq_one->PT,zero_mul->PV,BorelSpace->QE,div_lt_div_iff₀->QL,inv_mul_cancel₀->QM,map_pow->QN,max_le_max->QO,pow_mul->QQ,top_le_iff->QS,TopCat->QX,contMDiff_id->QY,le_of_not_gt->QZ,zsmul_eq_mul->RA,even_iff_two_dvd->RE,hasDerivAt_const->RF,isCompact_sphere->RG,norm_sub_norm_le->RH,coclosedCompact_eq_cocompact->RK,eq_or_ne->RL,sub_self->RM,abs_le->RV,continuous_generateFrom_iff->RX,inv_ne_zero->RY,map_ofNat->RZ,map_sub->SA,norm_zero->SB,tendsto_inv₀_nhdsNE_zero->SM,MonoidWithZero->SS,WeaklyLocallyCompactSpace->SX,eventually_mem_nhdsWithin->SZ,eventually_top->TA,inv_eq_of_mul_eq_one_left->TE,inv_eq_one_div->TF,isPreconnected_closed_iff->TG,mem_interior_iff_mem_nhds->TH,norm_le_norm_add_norm_sub->TJ,orderOf_dvd_of_pow_eq_one->TK,Nontrivial->TP,abs_nonneg->TT,eq_div_iff->TV,isManifold_of_contDiffOn->TX,mul_nonneg->TZ,one_div_le_one_div_of_le->UA,pow_nonneg->UB,tendsto_inv₀_cobounded->UC,LipschitzWith->UJ,div_self->UO,image_mem_map->UP,limUnder->UR,map_inv->US,mdifferentiableAt_const->UT,mem_closedBall_iff_norm->UU,mul_lt_mul_of_neg_right->UW,mul_pos->UX,neg_injective->UZ,norm_div->VA,univ_mem->VB,contMDiffOn_chart_symm->VF,isOpen_compl_singleton->VG,le_add_of_nonneg_right->VH,CompactSpace->VI,abs_lt->VN,contDiffWithinAt_univ->VO,half_lt_self->VP,lt_of_not_ge->VS,mul_le_of_le_one_left->VT,mul_neg_of_pos_of_neg->VU,isPreconnected_range->WB,mem_closure_iff_nhds->WC,ne_of_mem_of_not_mem->WD,DecidableEq->WH,Meromorphic->WI,dif_pos->WM,disjoint_disjointed->WN,eventually_ge_atTop->WQ,inf_le_left->WR,map_ne_zero->WS,mul_sub->WT,neg_lt_zero->WW,partialSups->WX,two_ne_zero->WY,Opposite->XA,disjoint_nhds_nhds->XB,insert->XC,le_ciSup->XD,mul_smul->XE,pow_succ->XF,tendsto_const_nhds->XG,False->XH,Measurable->XI,PseudoMetricSpace->XL,contMDiffOn_chart->XO,inv_nonneg->XP,isOpen_Iio->XQ,measurableSet_Ioi->XR,mul_inv_cancel₀->XS,mul_le_mul->XT,nhdsWithin->XU,reduceDIte->XV,sub_nonpos->XW,tsum_congr->XX,PosMulStrictMono->XY,finsum_eq_single->YA,mul_div_mul_left->YB,mul_right_cancel->YC,NeZero->YD,add_assoc->YE,add_le_add_left->YF,chartAt_self_eq->YG,dslope->YH,inv_inv->YI,isCompact_range->YJ,lt_irrefl->YM,lt_min->YN,orderOf->YP,pow_two->YQ,sub_smul_dslope->YS,analyticAt_inv->YT,inv_mul_cancel->YV,inv_mul_eq_div->YW,le_partialSups->YX,lt_of_lt_of_le->YY,sub_eq_add_neg->ZB
open Path.Homotopic.Quotient renaming mk->Xi,cast_heq->Zj,trans_assoc->Zy,mk_trans->AA,refl->CD,ind->ES,refl_trans->HL,trans_refl->HM,map_comp->HR,mk_cast->IB,cast_rfl_rfl->RS
open Filter renaming map->Xj,map_map->Yh,image_mem_map->BN,map_congr->CF,map_inf_principal_preimage->CJ,disjoint_iff->FA,mem_of_superset->FS,mem_inf_principal->IP,iInter_mem->TL
open Subtype renaming ext->Xl,val->X8,val_injective->RD
open IsManifold renaming chart_mem_maximalAtlas->Xv,maximalAtlas->Zz,of_le->DC,subset_maximalAtlas->FR
open OpenPartialHomeomorph renaming coe_trans->Yx,trans_symm_eq_symm_trans_symm->Zk,trans_source->BE,symm_source->BH,symm_symm->IF
open Set renaming range->Yy,mem_range_self->Y3,disjoint_left->EQ,mem_univ->FM,disjoint_right->FT,mem_iUnion->GS,MapsTo->MJ,finite_singleton->ML,mem_sdiff->RT,univ->RU,mem_singleton_iff->SV,encard_le_encard->TR,mem_image_of_mem->TS,InjOn->WK,ext->WL,EqOn->XN,toFinite->XZ
open Function renaming comp_apply->Y1,Commute->Zx,invFunOn->AG,Injective->DO,comp_def->FQ,update->GW,Semiconj->IC,End->VK
open Polynomial renaming mem_nthRootsFinset->Y5,eval_map_apply->Z8,nthRootsFinset->EI,leadingCoeff->FB,leadingCoeff_ne_zero->FL,aeval->IG,coeff_eq_zero_of_natDegree_lt->JE,leadingCoeff_map_of_injective->JF,eval->JQ,mapRingHom->JR,natDegree_eq_zero_of_isUnit->JW,map_mul->LK,map_sub->LL,map_C->MR,natDegree_mul_le->NO,map_injective->ON,nodup_roots->PH
open ChartedSpace renaming locallyPathConnectedSpace->Y7,locallyCompactSpace->KX
open TopCat renaming stalkToFiber->Y9,subsheafToTypes->AP,of->HN,stalkToFiber_germ->QJ,LocalPredicate->RJ
open RatFunc renaming eval->Za,num_mul_eq_mul_denom_iff->AN,num_div_denom->DZ,X->EP,monic_denom->LW,algebraMap_eq_C->QI,denom_div_dvd->RC,eval_mul->TQ,C->UK
open RingHom renaming id->Zb
open Metric renaming ball->Ze,cobounded_eq_cocompact->BK,ball_mem_nhds->BO,eventually_nhds_iff->CC,mem_ball_self->CT,mem_ball->EF,isOpen_iff->EH,tendsto_nhds->HK,isOpen_ball->IA,tendstoUniformlyOn_iff->OD,mem_nhds_iff->SI
open Eventually renaming of_forall->Zn,eventually_nhds->BX,and->KL,frequently->PY
open Option renaming some->Zr,map->XJ
open Function.LeftInverse renaming injective->Zt
open RatFunc.Luroth renaming algEquiv->Zu,algEquiv_apply->CS,eq_adjoin_generator->JX,generator_ne_C->LM,generator->MX
open MvPolynomial renaming aeval->Z1,comp_aeval_apply->MI
open Complex renaming analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt->Z9,conj_ofReal->AQ,exp->AR,normSq_eq_norm_sq->AX,normSq->BT,analyticAt_iff_eventually_differentiableAt->BZ,conj_eq_iff_re->DN,normSq_apply->EK,ofReal_injective->EZ,continuous_re->FY,sq_norm->HA,ofReal_one->HP,continuous_ofReal->HV,norm_real->IE,continuous_conj->IY,ext->IZ,ofReal_ne_zero->JV,sub_re->LD,differentiableOn_dslope->MT,re->MU,isOpenQuotientMap_pow->NX,mul_conj->NY,conj_im->OJ,conj_re->OK,isPrimitiveRoot_exp->OL,mul_im->PC,mul_re->PD,sub_im->PE,ofReal_intCast->QT,exp_ne_zero->RN,ofReal_zero->RO,normSq_pos->SC,ofReal_add->SD,ofReal_div->SE,ofReal_pow->SF,ofReal_sub->SG,im->SN,norm_conj->SP,ofReal_re->SQ,I->UD,exp_log->UE,add_im->VC,add_re->VD,ofReal->VE,arg->WE,log->WG
open IsAlgClosed renaming splits->AZ,exists_pow_nat_eq->DA,exists_root->HZ
open Multiset renaming mem_toFinset->BA,toFinset_card_of_nodup->MQ
open Path.Homotopic renaming Quotient->BF
open Subgroup renaming zpowers->BG,index_dvd_of_le->ID,subset_closure->IU,mem_zpowers->KU,closure_le->LO,zpowers_le->LP,smul_mem_pointwise_smul->MM,mem_normalizer_fintype->MS,normalizer_eq_top_iff->MZ,normalizer->RI,closure->SW
open Finset renaming sum_congr->BJ,prod_ne_zero_iff->FK,sum_le_sum->IQ,lcm_ne_zero_iff->KB,sum_le_sum_of_subset_of_nonneg->LI,sum_fiberwise_of_maps_to->NM,mem_insert_of_mem->QG,card_eq_sum_ones->QU,sum_eq_single->RQ,sum_erase_add->RR,lcm_dvd_iff->SR,mem_filter->TM,sum_insert->TN,sum_const->UH,mul_sum->VJ
open Module renaming finrank->BU,finrank_pos->MP
open MulAut renaming conj->BY,conj_apply->TO
open Filter.EventuallyEq renaming eq_of_nhds->CA
open IntermediateField renaming finrank_eq_one_iff_eq_top->CG,mem_adjoin_pair_right->HO,mem_adjoin_pair_left->HQ,mem_bot->LU,mem_top->LV
open Prod renaming fst->CN,ext->DM,snd->GH,ext_iff->XK
open Real renaming dist_eq->CO,log->CQ,norm_eq_abs->DV,rpow_natCast->GC,rpow_nonneg->GX,rpow_pos_of_pos->HF,norm_of_nonneg->HS,sqrt->HU,exp_pos->LN,mul_rpow->NP,rpow_mul->NQ,exp->PI,log_nonpos->PZ,pi_pos->QA,rpow_le_rpow_of_nonpos->QB,log_neg->SJ,pi->VY,log_exp->XM
open QuotientGroup renaming mk->CV,leftRel_apply->DH,mk_surjective->DI
open Classical renaming propDecidable->CY,arbitrary->EO
open Equiv renaming ofBijective->CZ,Perm->JB,ext->RP
open ENNReal renaming ofReal->DL,ofReal_mul->SH,coe_pos->UF
open FundamentalGroup renaming mapOfEq->DX,mapOfEq_apply->KM
open ContinuousMap renaming id->EE
open MeromorphicOn renaming divisor->FG
open Equiv.Perm renaming mul_apply->FZ,card_fixedPoints_modEq->LG
open Fintype renaming ofFinite->GF,card->RB
open AnalyticAt renaming comp->GR
open Path renaming Homotopic->IT,refl->LJ
open Frequently renaming of_forall->KC
open MulAction renaming stabilizer->KN,IsPretransitive->OM,exists_smul_eq->PB
open EuclideanDomain renaming gcd_isUnit_iff->KR,gcd_dvd_right->KY,gcd_dvd_left->LH
open Homeomorph renaming addRight->KS
open PathConnectedSpace renaming somePath->KT
open TopologicalSpace renaming generateFrom->KV,coinduced->VZ
open Sigma renaming ext->KZ,ext_iff->MY
open ContinuousAt renaming comp->LF
open Finite renaming of_injective->MH,injective_iff_surjective->NL
open Filter.Eventually renaming mono->MO
open Option.some renaming inj->MW
open Int renaming fract->NZ,fract_add_floor->UI,fract_lt_one->VW,fract_nonneg->VX
open Submodule renaming span->OO
open ContDiffAt renaming analyticAt->PW
open Continuous renaming subtype_mk->PX
open And renaming intro->QD
open Bornology renaming le_cofinite->QF
open MonoidHom renaming map_zpowers->QH
open Infinite renaming natEmbedding->QV
open Set.Finite renaming preimage->QW
open False renaming elim->UG
open NNReal renaming coe_pos->VL
open Quotient renaming map->VM
open Prod.mk renaming inj->WJ
open Multiplicative renaming toAdd->WZ
section
open Polynomial Function Set Topology TopologicalSpace OnePoint Asymptotics Bornology Metric Complex IsManifold Classical MeasureTheory CategoryTheory TopCat Opposite InnerProductSpace Real OMA.S_mo_116040
alias Xm:=sphere_subset_closedBall
alias Xq:=mem_range_self
alias Xt:=ball_subset_closedBall
alias X6:=closedBall_subset_closedBall
alias Yq:=isOpen_ball
alias Yr:=harmonicAt_congr_nhds
alias Yu:=eq_empty_iff_forall_notMem
alias Yv:=inter_subset_right
alias Y0:=mem_singleton_iff
alias Zc:=mem_ball_self
alias Zl:=leadingCoeff_ne_zero
alias Zs:=nhds_basis_closedBall
alias Z0:=mem_univ
alias AO:=mem_insert_of_mem
alias BM:=ncard_eq_toFinset_card
alias BR:=harmonicOnNhd_const
alias CH:=exists_eq_X_add_C_of_natDegree_le_one
alias CI:=sphere_disjoint_ball
alias CW:=natDegree_le_of_dvd
alias DF:=finite_singleton
alias DG:=mem_image_of_mem
alias DK:=mem_singleton
alias EB:=inter_subset_left
alias EJ:=sdiff_subset
alias EL:=eval_mul
alias EU:=closedBall_subset_ball
alias FC:=circleAverage_mono
alias FH:=closedBall_sdiff_ball
alias FI:=infinite_range_of_injective
alias FO:=image_mono
alias GA:=dvd_iff_isRoot
alias GB:=eq_C_of_natDegree_eq_zero
alias GJ:=isPreconnected_ball
alias GN:=mem_closedBall_self
alias GV:=mem_insert
alias IJ:=eval_C
alias IM:=mem_preimage
alias JG:=ball_subset_ball
alias JS:=rootMultiplicity_mul
alias JT:=rootMultiplicity_pos
alias JU:=singleton_subset_iff
alias JY:=ball_mem_nhds
alias JZ:=natDegree_pow
alias KG:=mem_iUnion
alias KP:=isClosed_closedBall
alias LA:=circleAverage_congr_sphere
alias LQ:=circleAverage_smul
alias LZ:=eq_C_of_natDegree_le_zero
alias MF:=not_nonempty_iff_eq_empty
alias MN:=rootMultiplicity_eq_zero
alias ND:=eval_sub
alias NH:=inter_subset_inter_left
alias NS:=indicator_of_mem
alias NW:=natDegree_linear
alias OB:=circleAverage_fun_smul
alias OR:=circleAverage_fun_add
alias QC:=continuous_coe
alias QK:=circleAverage_const
alias QP:=mem_iUnion₂
alias QR:=subset_univ
alias RW:=circleAverage_sub
alias SK:=eval_X
alias SY:=coeff_eq_zero_of_natDegree_lt
alias TB:=harmonicAt_const
alias TD:=image_subset_iff
alias TI:=natDegree_mul_le
alias TU:=derivative_of_natDegree_zero
alias TW:=eval_add
alias TY:=mem_ball
alias UL:=X_sub_C_ne_zero
alias UM:=ae_restrict_mem
alias UN:=count_roots
alias UQ:=isOpen_setOfPred_harmonicAt
alias UY:=natDegree_eq_zero_of_isUnit
alias VQ:=isClosed_infty
alias VR:=isUnit_iff_degree_eq_zero
alias VV:=range_nonempty
alias WA:=integrable_indicator_iff
alias WO:=eq_rootMultiplicity_map
alias WP:=eval_pow
alias WU:=natDegree_derivative_le
alias WV:=natDegree_derivative_lt
alias YK:=leadingCoeff_linear
alias YL:=lintegral_const_mul
alias YO:=natDegree_linear_le
alias YR:=reflect_eq_zero_iff
alias YU:=derivative_ne_zero
alias YZ:=natDegree_C_mul_le
alias ZA:=norm_exp
end
noncomputable section
open _root_ renaming nhdsWithin_le_nhds->ZC,OpenPartialHomeomorph->ZD,mem_chart_source->ZI,chartAt->ZJ,MDifferentiable->ZK
open OMA.S_mo_116040 renaming IsAnalyticJordanCurve->ZE,evalRat->ZF
open Function renaming Involutive->ZG
open InnerProductSpace renaming HarmonicOnNhd->ZH
open Metric renaming closedBall->ZL
abbrev ZM:=modelWithCornersSelf o o
open _root_ renaming ZM->L
open _root_ renaming OnePoint->W,RatFunc->H,starRingEnd->t
namespace OMA.S_mo_116040
lemma Q4(z:o):1<=HU (1+‖z‖^2):=by norm_num
lemma R9(z w:o):chordalDist (W7 z) (W7 w)<=2*‖w-z‖:=by
 change 2*‖z-w‖/(HU (1+‖z‖^2)*HU (1+‖w‖^2))<=_;rw[NK z w];exact div_le_self (by positivity)
  (one_le_mul_of_one_le_of_one_le (Q4 z) (Q4 w))
lemma N9(z:o){r:Z}(hr:0< r):∃ ε>0,∀ w:W o,chordalDist (W7 z) w<ε→∃ v:o,w=W7 v/\‖v-z‖< r:=by
 let s:=HU (1+‖z‖^2);let b:=1+‖z‖;have c:0<s:=by dsimp[s];positivity
 have f:0<b:=by dsimp[b];positivity
 refine ⟨2*r/(s*(b+r)),by positivity,?_⟩;intro w a;cases w with
 | infty=>
  have j:=(QL c (by positivity)).mp a
  nlinarith
 | coe v=>
  refine ⟨v,rfl,?_⟩
  by_contra! e
  let d:=‖v-z‖
  have i:HU (1+‖v‖^2)<=b+d:=by
   have l:HU (1+‖v‖^2)<=1+‖v‖:=by rw[Real.sqrt_le_left (by positivity)];nlinarith[Yg v]
   have m:‖v‖<=‖z‖+d:=by simpa[NK z v] using (TJ z v)
   linarith
  have g:(2*d)*(s*(b+r))<(2*r)*(s*HU (1+‖v‖^2)):=by apply (QL (by positivity) (by positivity)).mp;simpa only[chordalDist,NK z v] using a
  have k:(2*r)*(s*HU (1+‖v‖^2))≤(2*r)*(s*(b+d)):=by gcongr
  have h:0<=(2*s*b)*(d-r):=TZ (by positivity) (IW.mpr e)
  nlinarith
lemma G3{f:Z->o}{a:Z}(i:Xd Z f a):∃ g:o->o,Xd o g (a:o)/\∀ᶠ t:Z in 𝓝 a,g (t:o)=f t:=by
 have ⟨p,r,b⟩:=i;have ⟨d,c,e⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp b.r_pos;let q:=FormalMultilinearSeries.ofScalars o (λn=>p.coeff n);have h:(d:HX)<=q.radius:=q.le_radius_of_tendsto<| tendsto_of_tendsto_of_tendsto_of_le_of_le XG
   (p.summable_norm_mul_pow (e.trans_le b.r_le)).tendsto_atTop_zero (λ_=>by positivity)
   λn=>by rw[FormalMultilinearSeries.ofScalars_norm,FormalMultilinearSeries.coeff];exact AD (by simp) (UB d.coe_nonneg n)
 have j:0<q.radius:=YY c h;refine ⟨λz=>q.sum (z-(a:o)),((q.hasFPowerSeriesOnBall j).analyticAt).comp_of_eq
  (Ya.sub Xx) (RM _),?_⟩
 filter_upwards[BO a (VL.mpr (UF.mp c))] with t l;have m:t-a∈Metric.eball (0:Z) r:=by
  rw[Metric.mem_eball,edist_dist,dist_zero_right,DV];apply lt_trans _ e;rw[<- ENNReal.ofReal_coe_nnreal];exact ENNReal.ofReal_lt_ofReal_iff (VL.mpr (UF.mp c)) |>.2
   (by simpa[CO] using l)
 have k:f t=p.sum (t-a):=by simpa using b.sum m
 rw[<- SG,k];unfold FormalMultilinearSeries.sum;exact XX λn=>by rw[q.apply_eq_pow_smul_coeff,p.apply_eq_pow_smul_coeff];dsimp only[q];rw[FormalMultilinearSeries.coeff_ofScalars];simp
lemma Si{γ:Z->o}{t:Z}(e:Xd Z γ t)(m:DJ γ t≠0):∃ S:o->o,Xd o S (γ t)/\∀ᶠ s in 𝓝 t,S (γ s)=Xa o (γ s):=by
 have ⟨G,a,d⟩:=G3 e;have b:(λs:Z=>G (s:o)) =ᶠ[𝓝 t] γ:=d;have h:=b.eq_of_nhds;have i:=a.differentiableAt.hasDerivAt.comp_ofReal;have c:DJ G (t:o)≠0:=by have n:=(i.congr_of_eventuallyEq b.symm).deriv;simpa[n] using m
 have g:=(Complex.conjCLE.toContinuousLinearMap.analyticAt (γ t)).comp e;have ⟨H,j,k⟩:=G3 g;let L:=a.hasStrictDerivAt.localInverse _ _ _ c;have l:=a.analyticAt_localInverse c;have f:(λz=>L (G z)) =ᶠ[𝓝 (t:o)] id:=HasStrictDerivAt.eventually_left_inverse ..;refine ⟨H∘ L,h▸j.comp_of_eq l f.eq_of_nhds,?_⟩;filter_upwards[d,k,HV.continuousAt.tendsto.eventually f]
  with s p q r
 calc
  H (L (γ s))=H (L (G (s:o))):=Xc (λw=>H (L w)) p.symm
  _=H (s:o):=Xc H r
  _=Xa o (γ s):=q
lemma P2{γ:Z->o}(d:ZE γ){t:Z}{U:Set Z}(k:X1 U)(u:t∈U):∀ᶠ z in 𝓝[Yy γ] (γ t),z∈γ '' U:=by
 let:Fact (0<(1:Z)):=⟨OZ⟩;have n:Function.Periodic γ (1:Z):=d.2.1;let c:Z->AddCircle (1:Z):=(↑);let F:AddCircle (1:Z)->o:=n.lift;have g:Xo F:=(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:Z))).continuous_iff.mpr
   (DS.mp d.1.continuousOn)
 have f:c '' Set.Ico 0 1=RU:=by simpa using AddCircle.coe_image_Ico_eq (1:Z) (0:Z)
 have h:DO F:=by intro a b l;obtain ⟨x,v,rfl⟩:=f.ge (FM a);obtain ⟨y,w,rfl⟩:=f.ge (FM b);exact Xc c (d.2.2.1 v w l)
 have m:X1 (c '' U):=QuotientAddGroup.isOpenMap_coe U k;have ⟨O,i,e⟩:=(g.isClosedEmbedding h).isEmbedding.isInducing.isOpen_iff.mp m;have j:γ t∈O:=by change F (c t)∈O;rw[<- Set.mem_preimage,e];exact TS c u
 filter_upwards[mem_nhdsWithin_of_mem_nhds (i.mem_nhds j),X0]
  with z A B
 obtain ⟨s,rfl⟩:=B;have q:=e▸(show c s∈F ⁻¹' O from A);have ⟨r,hr,p⟩:=q;exact ⟨r,hr,Xc F p⟩
lemma Iv{γ:Z->o}{t:Z}{a b:o->o}(i:IR γ (DJ γ t) t)(j:DJ γ t≠0)(e:Xd o a (γ t))(f:Xd o b (γ t))(g:∀ᶠ s in 𝓝 t,a (γ s)=b (γ s)):a =ᶠ[𝓝 (γ t)] b:=by
 apply (e.frequently_eq_iff_eventually_eq f).mp;intro h;have k:=(i.tendsto_nhdsNE j).eventually h;have l:∀ᶠ s in 𝓝[≠] t,a (γ s)=b (γ s):=g.filter_mono ZC;have ⟨s,c,d⟩:=(k.and l).exists;exact c d
lemma R3{γ:Z->o}(b:ZE γ)(z:Yy γ):∃ (S:o->o) (r:Z),0< r∧ Xu o S (Ze (z:o) r)∧∀ w∈Ze (z:o) r,w∈Yy γ->S w=Xa o w:=by
 have ⟨t,d⟩:=z.property;have ⟨S,f,g⟩:=Si (b.1 t (FM _)) (b.2.2.2 t);have ⟨U,h,i,l⟩:=EX.mp g;have e:∀ᶠ w in 𝓝[Yy γ] (γ t),S w=Xa o w:=(P2 b i l).mono λ_ ⟨s,k,j⟩=>j▸h k;have ⟨r,hr,c⟩:=CC.mp
  (f.eventually_analyticAt.and (Zv.mp e))
 refine ⟨S,r,hr,?_,?_⟩;·intro w a;exact (c (d.symm▸a)).1
 ·intro w a m;exact (c (d.symm▸a)).2 m
lemma O3{C:Set o}{f:o->o}(u:∀ z∈C,∃ᶠ w in 𝓝[≠] z,w∈C)(x:∀ i:C,∃ (F:o->o) (r:Z),0< r∧ Xu o F (Ze (i:o) r)∧∀ w∈Ze (i:o) r,w∈C->F w=f w):∃ (U:Set o) (G:o->o),X1 U/\C⊆U/\Xu o G U∧ XN G f C:=by
 classical
 choose F r hr k l using x;let B (i:C):=Ze (i:o) (r i/3);have e (i:C):B i⊆Ze (i:o) (r i):=Metric.ball_subset_ball (by linarith[hr i]);have d (i:C):(i:o)∈B i:=CT (OU (hr i) (by norm_num));have m (i j:C) (D:r i<=r j) {z:o} (c:z∈B i) (g:z∈B j):F i z=F j z:=by
  have q (w:o) (b:w∈B i):w∈Ze (j:o) (r j):=by have E:=EF.mp b;have y:=EF.mp c;have A:=EF.mp g;rw[NC z (i:o)] at y;exact EF.mpr ((LY _ (i:o) _).trans_lt (by linarith[LY (i:o) z (j:o)]))
  apply (k i).mono (e i) |>.eqOn_of_preconnected_of_frequently_eq
   ((k j).mono q) (LX (i:o) (r i/3)).isPreconnected (d i) ?_ c
  have v:∀ᶠ w in 𝓝[≠] (i:o),w∈B i:=mem_nhdsWithin_of_mem_nhds (BO _ (OU (hr i) (by norm_num)));exact ((u i i.2).and_eventually v).mono λw b↦
   (l i w (e i b.2) b.1).trans (l j w (q w b.2) b.1).symm
 let U:= ⋃ i,B i;have t:X1 U:=isOpen_iUnion λ_=>IA;have s:C⊆U:=λz a=>GS.mpr ⟨⟨z,a⟩,d ⟨z,a⟩⟩;let G (z:o):=if a:z∈U then F (GS.mp a).choose z else 0
 have n (i:C) {z:o} (c:z∈B i):G z=F i z:=by
  have a:z∈U:=GS.mpr ⟨i,c⟩;simp only[G,WM a];let j:=(GS.mp a).choose;have g:=(GS.mp a).choose_spec;exact (le_total (r j) (r i)).elim (λh=>m j i h g c)
   (λh=>(m i j h c g).symm)
 refine ⟨U,G,t,s,?_,?_⟩
 ·intro z a;have ⟨i,p⟩:=GS.mp a;exact (k i z (e i p)).congr<|MO (IA.mem_nhds p)
   (λ_ b=>(n i b).symm)
 ·intro z a;let i:C:=⟨z,a⟩;exact (n i (d i)).trans (l i z (e i (d i)) a)
lemma P3{γ:Z->o}(a:ZE γ):∃ (U:Set o) (S:o->o),X1 U/\Yy γ⊆U/\Xu o S U∧∀ z∈Yy γ,S z=Xa o z:=by
 apply O3 ?_ (R3 a);rintro _ ⟨t,rfl⟩;exact ((a.1 t (FM _)).differentiableAt.hasDerivAt.tendsto_nhdsNE
  (a.2.2.2 t)).frequently (KC Y3)
lemma E9{P Q:Xp o}{s:Set o}(h:MJ (ZF P Q) (W7 '' s) (W7 '' s)):∀ z∈s,Q.eval z≠0/\P.eval z/Q.eval z∈s:=by
 intro z d;have ⟨w,c,b⟩:=h (TS W7 d);change Zr w=(if Q.eval z=0 then none else Zr (P.eval z/Q.eval z)) at b;by_cases a:Q.eval z=0;·simp[a] at b
 ·have e:=MW (by simpa only[Zg a] using b);exact ⟨a,e▸c⟩
lemma Os{P Q:Xp o}{γ:Z->o}(i:ZE γ)(f:MJ (ZF P Q) (W7 '' Yy γ)
  (W7 '' Yy γ)){S:o->o}(b:Xu o S (Yy γ))(c:∀ z∈Yy γ,S z=Xa o z)(t:Z):(λz=>S (P.eval z/Q.eval z)) =ᶠ[𝓝 (γ t)]
  (λz=>(P.map (Xa o)).eval (S z)/(Q.map (Xa o)).eval (S z)):=by
 let g:=λz=>P.eval z/Q.eval z;have e (z:o) (l:z∈Yy γ):g z∈Yy γ:=(E9 f z l).2;have a:γ t∈Yy γ:=Y3 t;have d:=(E9 f (γ t) a).1;refine Iv
  ((i.1 t (FM _)).differentiableAt.hasDerivAt) (i.2.2.2 t)
  ((b _ (e _ a)).comp ((P.differentiable.analyticAt _).div (Q.differentiable.analyticAt _) d))
  ?_ ?_
 ·have j:Xd o (λz=>(P.map (Xa o)).eval (S z)) (γ t):=((P.map (Xa o)).differentiable.analyticAt _).comp (b _ a);have k:Xd o (λz=>(Q.map (Xa o)).eval (S z)) (γ t):=((Q.map (Xa o)).differentiable.analyticAt _).comp (b _ a);apply j.div k;rw[c _ a,Z8];exact (WS (Xa o)).2 d
 ·apply Zn;intro s;have h:γ s∈Yy γ:=Y3 s;rw[c _ (e _ h),c _ h,Z8,Z8];exact NT (Xa o) _ _
lemma Iz{f:o->o}{z:o}(h:Xd o f z):Xd o ((t o)∘f∘(t o)) (t o z):=by
 rw[BZ] at h ⊢;have a:BW (t o) (𝓝 (t o z)) (𝓝 z):=by
  simpa using
   (IY.continuousAt (x:=t o z)).tendsto
 exact (a.eventually h).mono λ_ b=>differentiableAt_conj_conj_iff.mpr b
lemma Nm{γ:Z->o}(d:ZE γ){S:o->o}(b:Xu o S (Yy γ))(c:∀ z∈Yy γ,S z=Xa o z)(t:Z):(λz=>Xa o (S (Xa o (S z)))) =ᶠ[𝓝 (γ t)] id:=by
 have a:γ t∈Yy γ:=Y3 t;have e:Xd o ((Xa o)∘ S∘(Xa o)) (S (γ t)):=by rw[c _ a];exact Iz (b _ a)
 refine Iv
  ((d.1 t (FM _)).differentiableAt.hasDerivAt) (d.2.2.2 t)
  (e.comp (b _ a)) Ya (Zn λs=> ?_)
 simp only[c _ (Y3 s),Xy,id_eq]
lemma Lw{X:Type*}[XL X]{F:W8 o->W8 o}{π:X->W8 o}{K:Set X}(i:IsCompact K)(s:Xo π)(h:MJ π K (Yy W7)){p:o}{c:o->X}(I:X5 c p)(l:∀ᶠ z in 𝓝 p,π (c z)=W7 z)(B:O->X->X)(j:∀ n,IC π (B n) (F^[n]))(d:∀ n,B n (c p)∈K)(t:∀ ε>0,∀ᶠ w in 𝓝 (c p),∀ n,dist (B n (c p)) (B n w)<ε):InFatouSet F (W7 p):=by
 intro ε Y;let g:W8 o->o:=λz=>z.getD 0;have H (x:X) (S:x∈K):X5 (g∘π) x:=by obtain ⟨z,f⟩:=h S;apply LF _ (s.continuousAt (x:=x));rw[<- f,OnePoint.continuousAt_coe];exact JJ
 obtain ⟨a,A,P⟩:=Metric.mem_uniformity_dist.mp
  (i.uniformContinuousAt_of_continuousAt (g∘π) H
   (Metric.dist_mem_uniformity (EN Y)))
 have L:=OnePoint.isOpen_range_coe.preimage s;obtain ⟨b,C,G⟩:=i.exists_thickening_subset_open L h;have J:=I.tendsto.eventually (t (min a b) (YN A C));obtain ⟨r,hr,D⟩:=CC.mp (l.and J);have N:=l.self_of_nhds;obtain ⟨Z,V,W⟩:=N9 p hr;refine ⟨Z,V,λw R n=> ?_⟩;obtain ⟨z,rfl,f⟩:=W w R;obtain ⟨U,E⟩:=D (y:=z) (by simpa[BQ] using f);have k:=E n;obtain ⟨u,m⟩:=h (d n);obtain ⟨v,q⟩:=G (Metric.mem_thickening_iff.mpr
  ⟨B n (c p),d n,by rw[NC];exact k.trans_le (NJ _ _)⟩)
 have M:F^[n] (W7 p)=W7 u:=by rw[<- N,<- j n (c p),<- m]
 have T:F^[n] (W7 z)=W7 v:=by rw[<- U,<- j n (c z),<- q]
 have Q:dist u v<ε/2:=by have e:=(P (k.trans_le (ME _ _))) (d n);change dist (g (π (B n (c p)))) (g (π (B n (c z))))<ε/2 at e;rw[<- m,<- q] at e;exact e
 rw[M,T];exact (R9 _ _).trans_lt (by rw[NC,BQ] at Q;linarith)
lemma P7{X:Type*}[XL X]{F:W o->W o}{π:X->W o}{K:Set X}(c:IsCompact K)(j:Xo π)(k:MJ π K (Yy W7)){p:o}{lift:o->X}(f:X5 lift p)(g:∀ᶠ z in 𝓝 p,π (lift z)=W7 z)(a:∀ n:O,∃ B:X->X,UJ 1 B/\IC π B (F^[n])/\B (lift p)∈K):InFatouSet F (W7 p):=by
 choose B d e b using a;refine Lw c j k f g B e b ?_;intro l i;filter_upwards[(PL (y:=lift p) |>.dist JJ).eventually_lt
  (PL (y:=l)) (by simpa using i)] with w h n
 exact (by simpa using (d n).dist_le_mul (lift p) w:dist (B n (lift p)) (B n w)<=dist (lift p) w).trans_lt h
section Vj
open Polynomial
open scoped IntermediateField
def Az(P Q:o[X]):H o:=NR o[X] (H o) P/NR o[X] (H o) Q
lemma B0{P Q:o[X]}(c:Xw P Q)(b:Q≠0):max (Az P Q).num.natDegree (Az P Q).denom.natDegree= max P.natDegree Q.natDegree:=by
 let r:=Az P Q;have h:=(AN (x:=r) b).mpr rfl;have e:=c.dvd_of_dvd_mul_right (h▸AT P r.denom);have d:=c.symm.dvd_of_dvd_mul_left (h▸FW Q r.num);have f:=r.isCoprime_num_denom.dvd_of_dvd_mul_right (h.symm▸AT r.num Q);have g:r.denom ∣ Q:=RC _ _;have j:r.num.natDegree=P.natDegree:=by
  by_cases a:P=0
  ·have k:r.num=0:=by rw[a,PV] at h;exact (OV.mp h).resolve_right b
   simp[a,k]
  ·have hr:r.num≠0:=by intro i;rw[i,PV] at h;exact (Zd a r.denom_ne_zero) h.symm
   exact (CW f a).antisymm (CW e hr)
 rw[j,(CW g b).antisymm (CW d r.denom_ne_zero)]
lemma Np{K L:Type*}[Field K][Field L][Algebra K L]{P:K[X]}{d:O}(a:P.natDegree<=d){x y:L}(hy:y≠0):Z1 ![x,y] (P.homogenize d)=aeval (x/y) P*y^d:=by
 rw[MvPolynomial.aeval_def,<- MvPolynomial.eval_map,<- Polynomial.homogenize_map];rw[Polynomial.eval_homogenize (Polynomial.natDegree_map_le.trans a) _ (by simpa using hy)];simp
lemma Jt{P:o[X]}{d:O}(b:P.natDegree<=d){A B:o[X]}{z:o}(a:B.eval z≠0):(Z1 ![A,B] (P.homogenize d)).eval z= P.eval (A.eval z/B.eval z)*B.eval z^d:=by
 change (IG z) (Z1 ![A,B] (P.homogenize d))=_;rw[MI];have c:(λi=>IG z (![A,B] i))= ![A.eval z,B.eval z]:=by funext i;fin_cases i<;>simp
 rw[c,Np b a,Polynomial.coe_aeval_eq_eval]
lemma Rv{P Q A B:o[X]}(e:Q≠0):let d:=max A.natDegree B.natDegree
 Az (Z1 ![P,Q] (A.homogenize d))
  (Z1 ![P,Q] (B.homogenize d))= aeval (Az P Q) A/aeval (Az P Q) B:=by
 let r:=Az P Q;let d:=max A.natDegree B.natDegree;let ι:=IsScalarTower.toAlgHom o o[X] (H o);have a:ι Q≠0:=RatFunc.algebraMap_ne_zero e;have f:(λi=>ι (![P,Q] i))= ![ι P,ι Q]:=by funext i;fin_cases i<;>rfl
 have b (C:o[X]) (c:C.natDegree<=d):ι (Z1 ![P,Q] (C.homogenize d))=aeval r C*(ι Q)^d:=by rw[MI,f];exact Np c a
 change ι (Z1 ![P,Q] (A.homogenize d))/
  ι (Z1 ![P,Q] (B.homogenize d))=_
 rw[b A (AM _ _),b B (Zh _ _),mul_div_mul_right _ _ (Ye _ a)]
lemma Ki{P Q:o[X]}(c:Xw P Q)(d:0< max P.natDegree Q.natDegree)(w:W o):((ZF P Q) ⁻¹' {w}).encard<=(↑(max P.natDegree Q.natDegree):ℕ∞)+1:=by
 have b:Q≠0:=by intro b;have j:=c.isUnit_of_dvd (by simp[b]);simp[b,JW j] at d
 have m:∃ H:o[X],H≠0/\H.natDegree<=max P.natDegree Q.natDegree∧∀ z:o,ZF P Q (W7 z)=w->H.eval z=0:=by
  induction w using BB with
  | infty=>
   refine ⟨Q,b,Zh _ _,λz a=> ?_⟩
   by_contra h
   change (if Q.eval z=0 then none else Zr (P.eval z/Q.eval z))=none at a
   simp[h] at a
  | coe w=>
   refine ⟨P-C w*Q,?_,?_,λz a=> ?_⟩
   ·intro h;have e:=Y2.mp h;have s:=c.symm.isUnit_of_dvd ⟨C w,e.trans (Z3 _ _)⟩;have f:=JW s;have l:P.natDegree=0:=by rw[e];simpa[f] using NO (p:=C w) (q:=Q)
    simp[l,f] at d
   ·exact (Polynomial.natDegree_sub_le _ _).trans
     (QO GM (by simpa using (NO (p:=C w) (q:=Q))))
   ·change (if Q.eval z=0 then none else Zr (P.eval z/Q.eval z))=Zr w at a;by_cases h:Q.eval z=0;·simp[h] at a
    have u:=MW (by simpa only[Zg h] using a);simp[show P.eval z=w*Q.eval z from (CX h).mp u]
 have ⟨H,i,g,n⟩:=m;let R:Set o:=H.roots.toFinset;have k:R.encard<=(↑(max P.natDegree Q.natDegree):ℕ∞):=by
  rw[show R=(↑H.roots.toFinset:Set o) from rfl,Set.encard_coe_eq_coe_finsetCard];exact_mod_cast (Polynomial.card_le_degree_of_subset_roots
   (λz a=>BA.mp a)).trans g
 have r:(ZF P Q) ⁻¹' {w}⊆XC (none:W o) (W7 '' R):=by
  intro x t;induction x using BB with
  | infty=>exact Set.mem_insert _ _
  | coe z=>exact Set.mem_insert_of_mem _ ⟨z,BA.mpr ((Polynomial.mem_roots i).mpr (n z t)),rfl⟩
 exact (TR r).trans
  ((Set.encard_insert_le _ _).trans (YF
   ((Set.encard_image_le _ _).trans k) _))
lemma A2{P Q:o[X]}(a:Xw P Q)(b:0< max P.natDegree Q.natDegree)(w:W o):((ZF P Q) ⁻¹' {w}).Finite:=by
 apply Set.finite_of_encard_le_coe (k:=max P.natDegree Q.natDegree+1);simpa using Ki a b w
lemma R2{P Q R S:o[X]}(b:Xw P Q)(d:Xw R S)(a:0< max P.natDegree Q.natDegree)(c:0< max R.natDegree S.natDegree)(w:W o × W o):((λz:W o × W o=>(ZF P Q z.1,ZF R S z.2)) ⁻¹' {w}).encard≤(↑((max P.natDegree Q.natDegree+1)*(max R.natDegree S.natDegree+1)):ℕ∞):=by
 rw[show (λz:W o × W o=>(ZF P Q z.1,ZF R S z.2)) ⁻¹' {w}=(ZF P Q ⁻¹' {w.1}) ×ˢ (ZF R S ⁻¹' {w.2}) by ext z;simp[XK],Set.encard_prod,Nat.cast_mul];exact mul_le_mul' (by simpa using Ki b a w.1)
  (by simpa using Ki d c w.2)
end Vj
section Vz
open Function
lemma Mx{X Y ι:Type*}{T:X->Y}{N:O}(n:∀ y:Y,(T ⁻¹' {y}).encard<=(↑N:ℕ∞)){B:Ys Y}[B.NeBot]{l:ι->Ys X}(m:∀ i,Xj T (l i)=B)(p:Pairwise (LR on l)):ER ι:=by
 by_contra h;let:Infinite ι:=not_finite_iff_infinite.mp h;let j:Fin (N+1)->ι:=λa=>QV ι a.val;have t:DO j:=(QV ι).injective.comp Fin.val_injective;have k:Pairwise (LR on (l∘j)):=λ_ _ c=>p (t.ne c);have ⟨S,o,f⟩:=k.exists_mem_filter_of_disjoint;have s (i:Fin (N+1)):T '' S i∈B:=m (j i)▸BN (o i);have ⟨y,w⟩:=Filter.nonempty_of_mem (TL.mpr s);have g (i:Fin (N+1)):∃ x∈S i,T x=y:=Set.mem_iInter.mp w i;choose x e q using g;have v:DO x:=by intro a b r;by_contra c;exact EQ.mp (f c) (e a) (r▸e b)
 have u:Yy x⊆T ⁻¹' {y}:=by rintro _ ⟨i,rfl⟩;exact q i
 have d:=v.encard_range.trans ((TR u).trans (n y));rw[ENat.card_eq_coe_fintype_card,Fintype.card_fin] at d;have z:=ENat.natCast_le_natCast.mp d;omega
lemma My{X Y ι:Type*}[Xb X][Yw X]{T:X->Y}{N:O}(m:∀ y:Y,(T ⁻¹' {y}).encard<=(↑N:ℕ∞)){B:Ys Y}{w:Y}(d:(B ⊓ 𝓟 ({w}ᶜ : Set Y)).NeBot){l:ι->Ys X}{p:ι->X}(e:∀ i,l i<=𝓝 (p i))(r:∀ i,T (p i)=w)(g:∀ i,Xj T (l i)=B)(n:∀ ⦃i j⦄,i≠j->p i=p j→ LR (l i ⊓ 𝓟 ({p i}ᶜ : Set X)) (l j ⊓ 𝓟 ({p j}ᶜ : Set X))):ER ι:=by
 let:(B ⊓ 𝓟 ({w}ᶜ : Set Y)).NeBot:=d;let f (i:ι):=l i ⊓ 𝓟 (T ⁻¹' ({w}ᶜ : Set Y));have c (i:ι):Xj T (f i)=B ⊓ 𝓟 ({w}ᶜ : Set Y):=by rw[CJ,g]
 have a (i:ι):f i<=l i ⊓ 𝓟 ({p i}ᶜ : Set X):=by refine inf_le_inf_left _ (Filter.principal_mono.mpr ?_);intro x s o;have t:=SV.mp o;exact s (t▸r i)
 apply Mx m c;intro i j q;by_cases h:p i=p j;·exact (n q h).mono (a i) (a j)
 ·have b (k:ι):f k<=𝓝 (p k):=WR.trans (e k);exact (XB.mpr h).mono (b i) (b j)
end Vz
section U9
open Set
lemma Mr{u:o->o}{a:o}{n:O}(i:Xd o u a)(j:u a≠0)(c:0<n):∃ r:o->o,Xd o r a/\r a≠0∧∀ᶠ z in 𝓝 a,(r z)^n=u z:=by
 have ⟨b,d⟩:=DA (u a) c;have l:b≠0:=by intro g;exact j (d.symm.trans (by simp[g,Nat.ne_of_gt c]))
 have f:Xd o (λz:o=>z^n) b:=Ya.pow n;have e:DJ (λz:o=>z^n) b≠0:=by rw[(OH n b).deriv];exact Zd (Nat.cast_ne_zero.mpr (Nat.ne_of_gt c)) (Ye _ l)
 let R:o->o:=f.hasStrictDerivAt.localInverse _ _ _ e;have k:Xd o R (u a):=by simpa only[d] using f.analyticAt_localInverse e
 have m:∀ᶠ x in 𝓝 (u a),(R x)^n=x:=by simpa only[d] using f.hasStrictDerivAt.eventually_right_inverse e
 have h:=i.continuousAt.tendsto.eventually m;refine ⟨λz=>R (u z),k.comp i,?_,h⟩;intro g;exact j ((CA h).symm.trans
  (by simp[g,Nat.ne_of_gt c]))
lemma D4{h:o->o}{a:o}(l:Xd o h a)(p:¬ ∀ᶠ z in 𝓝 a,h z=h a):∃ (n:O) (e:o->o),0<n/\Xd o e a/\e a=0∧ DJ e a≠0/\∀ᶠ z in 𝓝 a,h z=h a+(e z)^n:=by
 have v:Xd o (λz=>h z-h a) a:=l.sub Xx;have q:¬ ∀ᶠ z in 𝓝 a,h z-h a=0:=by simpa only[Y2] using p
 have ⟨n,u,w,d,c⟩:=v.exists_eventuallyEq_pow_smul_nonzero_iff.mpr q;have b:0<n:=by
  by_contra b;have m:=Nat.eq_zero_of_not_pos b;have g:=CA c;have:u a=0:=by simpa[m] using g.symm
  exact d this
 have ⟨r,hr,s,t⟩:=Mr w d b;let e:o->o:=λz=>(z-a)*r z;have j:Xd o e a:=(Ya.sub Xx).mul hr;have k:e a=0:=by simp[e]
 have f:DJ e a=r a:=by have i:=((PP a).sub_const a).fun_mul hr.differentiableAt.hasDerivAt;simpa using i.deriv
 refine ⟨n,e,b,j,k,f▸s,?_⟩;filter_upwards[c,t] with z x y;calc
  h z=h a+(z-a)^n*u z:=(FF.mp x).trans (EM _ _)
  _=h a+(e z)^n:=by rw[JO,y]
lemma Gx{n:O}(e:0<n){x y:o}(c:x^n=y^n):∃ d:o,d^n=1/\x=d*y:=by
 by_cases a:y=0
 ·have b:x=0:=by by_contra b;exact Ye n b (by simpa only[a,ED (Nat.ne_of_gt e)] using c)
  exact ⟨1,one_pow n,by simp[b,a]⟩
 ·refine ⟨x/y,?_,?_⟩;·rw[div_pow,c,UO (Ye n a)]
  ·exact (FD x a).symm
lemma Eh{f:o->o}{a:o}(b:Xd o f a)(c:¬ ∀ᶠ z in 𝓝 a,f z=f a):Xj f (𝓝 a)= 𝓝 (f a):=b.continuousAt.tendsto.antisymm (b.eventually_constant_or_nhds_le_map_nhds_aux.resolve_left c)
lemma F7{f:o->o}{a:o}(c:Xd o f a)(b:DJ f a≠0):Xj f (𝓝 a)= 𝓝 (f a):=by
 apply Eh c;intro h;exact b ((RF a (f a)).congr_of_eventuallyEq h).deriv
lemma Qa{n:O}(a:0<n):Xj (λz:o=>z^n) (𝓝 0)= 𝓝 0:=by
 let:YD n:=⟨a.ne'⟩;simpa only[ED a.ne'] using (NX n).isOpenMap.map_nhds_eq
  ((AL.pow n).continuousAt (x:=(0:o)))
lemma I4{f g:o->o}{a:o}(k:Xd o f a)(m:Xd o g a)(q:¬ ∀ᶠ z in 𝓝 a,f z=f a):∃ (n:O) (G:o->o),0<n/\Xd o G 0/\G 0=g a∧ Xj (λz=>(f z,g z)) (𝓝 a)= Xj (λz:o=>(f a+z^n,G z)) (𝓝 0):=by
 have ⟨n,e,p,b,d,c,l⟩:=D4 k q;let L:=b.hasStrictDerivAt.localInverse _ _ _ c;have i:∀ᶠ z in 𝓝 a,L (e z)=z:=b.hasStrictDerivAt.eventually_left_inverse c;have h:L 0=a:=by simpa only[d] using EventuallyEq.eq_of_nhds i
 have j:Xd o L 0:=by simpa only[d] using b.analyticAt_localInverse c
 refine ⟨n,g∘ L,p,(h.symm▸m).comp j,by simp[h],?_⟩;calc
  _=Xj ((λz:o=>(f a+z^n,g (L z)))∘e) (𝓝 a):=by apply CF;filter_upwards[l,i] with z r s;simp[r,s]
  _=_:=by rw[<- Yh,F7 b c,d];rfl
lemma N2(c:o)(G:o->o)(n:O){k:O}(a:0<k):Xj (λz:o=>(c+z^n,G z)) (𝓝 0)= Xj (λz:o=>(c+z^(k*n),G (z^k))) (𝓝 0):=by
 calc
  _=Xj (λz:o=>(c+z^n,G z))
   (Xj (λz:o=>z^k) (𝓝 0)):=by rw[Qa a]
  _=_:=by change Xj (λz:o=>(c+(z^k)^n,G (z^k))) (𝓝 0)=_;simp only[QQ]
lemma Pd(c:o){G H:o->o}(r:Xd o G 0)(v:Xd o H 0)(B:G 0=H 0){n:O}(b:0<n):let F:o->o × o:=λz=>(c+z^n,G z)
 let K:o->o × o:=λz=>(c+z^n,H z)
 let l:=Xj F (𝓝 0)
 let m:=Xj K (𝓝 0)
 l=m∨LR (l ⊓ 𝓟 ({(c,G 0)}ᶜ : Set (o × o)))
  (m ⊓ 𝓟 ({(c,G 0)}ᶜ : Set (o × o))):=by
 let F:o->o × o:=λz=>(c+z^n,G z);let K:o->o × o:=λz=>(c+z^n,H z);let R:={a:o // a∈EI n (1:o)};have p (a:R):(a:o)^n=1:=(Y5 b 1).mp a.property;have L (a:R):(a:o)≠0:=by intro e;have h:=p a;simp[e,ED b.ne'] at h
 have u (a:R):Xd o (λz=>G ((a:o)*z)) 0:=by
  apply GR (f:=λz:o=>(a:o)*z) (g:=G);·simpa using r
  ·exact Xx.mul Ya
 by_cases k:∃ a:R,(λz=>G ((a:o)*z)) =ᶠ[𝓝 0] H
 ·have ⟨a,j⟩:=k;left;have w:Xj (λz:o=>(a:o)*z) (𝓝 0)= 𝓝 0:=by
   have C:DJ (λz:o=>(a:o)*z) 0=a:=by simp
   have y:Xd o (λz:o=>(a:o)*z) 0:=Xx.mul Ya;simpa using F7 y (C.trans_ne (L a))
  calc
   _=Xj (F∘λz:o=>(a:o)*z) (𝓝 0):=by rw[<- Yh,w]
   _=_:=by apply CF;filter_upwards[j] with z d;simp[F,JO,p a,d]
 ·right;have x (a:R):∀ᶠ z in 𝓝[≠] (0:o),G ((a:o)*z)≠H z:=((u a).eventually_eq_or_eventually_ne v).resolve_left (λh=>k ⟨a,h⟩);have hV:=OF.mpr x;have E (A:o->o) (q:A 0=G 0):(λz:o=>(c+z^n,A z)) ⁻¹' {(c,G 0)}ᶜ = ({0}ᶜ : Set o):=by
   ext z;by_cases d:z=0;·simp[d,ED b.ne',q]
   ·have M:c+z^n≠c:=by simpa using Ye n d
    simp[d]
  rw[<- CJ,<- CJ,show K ⁻¹' {(c,G 0)}ᶜ = {0}ᶜ from E H B.symm];refine FA.mpr ⟨_,BN X0,_,BN hV,EQ.mpr ?_⟩;rintro _ ⟨s,_,rfl⟩ ⟨t,J,e⟩;have D:=ET (Xc CN e.symm);have ⟨a,j,I⟩:=Gx b D;let i:R:=⟨a,(Y5 b 1).mpr j⟩;exact J i (by simpa only[i,<- I] using Xc GH e.symm)
lemma Na{f g h k:o->o}{a b:o}(w:Xd o f a)(A:Xd o g a)(B:Xd o h b)(D:Xd o k b)(x:¬ ∀ᶠ z in 𝓝 a,f z=f a)(C:¬ ∀ᶠ z in 𝓝 b,h z=h b)(y:f a=h b)(F:g a=k b):let l:=Xj (λz=>(f z,g z)) (𝓝 a)
 let m:=Xj (λz=>(h z,k z)) (𝓝 b)
 l=m∨LR (l ⊓ 𝓟 ({(f a,g a)}ᶜ : Set (o × o)))
  (m ⊓ 𝓟 ({(f a,g a)}ᶜ : Set (o × o))):=by
 have ⟨m,G,c,p,r,E⟩:=I4 w A x;have ⟨n,H,d,t,v,j⟩:=I4 B D C;rw[E,j,<- y,N2 (f a) G m d,N2 (f a) H n c,Nat.mul_comm m n];have q:Xd o (λz:o=>G (z^n)) 0:=by
  apply GR (f:=λz:o=>z^n);·simpa[ED d.ne'] using p
  ·exact Ya.pow n
 have u:Xd o (λz:o=>H (z^m)) 0:=by
  apply GR (f:=λz:o=>z^m);·simpa[ED c.ne'] using t
  ·exact Ya.pow m
 have e:G ((0:o)^n)=g a:=by simpa[ED d.ne'] using r
 have i:H ((0:o)^m)=k b:=by simpa[ED c.ne'] using v
 have s:=e.trans (F.trans i.symm);simpa only[e] using Pd (f a) q u s (Nat.mul_pos d c)
lemma Mq{g:o->o}(l:Xd o g 0){n:O}(b:0<n)(q:∀ a:o,a^n=1->(λz=>g (a*z)) =ᶠ[𝓝 0] g):∃ G:o->o,Xd o G 0/\G 0=g 0∧(λz=>G (z^n)) =ᶠ[𝓝 0] g:=by
 let R:={a:o // a∈EI n (1:o)};let h:o->o:=λw=>(DA w b).choose;have A (w:o):h w^n=w:=(DA w b).choose_spec;let G:o->o:=g∘ h;have B:∀ᶠ z in 𝓝 (0:o),∀ a:R,g ((a:o)*z)=g z:=OF.mpr λa=>q a ((Y5 b 1).mp a.property);have c:(λz=>G (z^n)) =ᶠ[𝓝 0] g:=by filter_upwards[B] with z f;have ⟨a,N,v⟩:=Gx b (A (z^n));change g (h (z^n))=g z;rw[v];exact f ⟨a,(Y5 b 1).mpr N⟩
 have i:G 0=g 0:=by simpa[ED b.ne'] using c.eq_of_nhds
 have m:X5 G 0:=by change Xj G (𝓝 0)<=𝓝 (G 0);rw[i,<- Qa b,Yh,CF (show (G∘λz:o=>z^n) =ᶠ[𝓝 0] g from c)];exact l.continuousAt
 have s:∀ᶠ z in 𝓝 (0:o),Xd o g z∧(λt=>G (t^n)) =ᶠ[𝓝 z] g:=l.eventually_analyticAt.and (BX c);have C:=s;have D:=Qa b▸BN C;refine ⟨G,Z9 ?_ m,i,c⟩;have u:∀ᶠ w in 𝓝[≠] (0:o),w≠0:=X0;filter_upwards[ZC D,u] with w H I;obtain ⟨z,f,rfl⟩:=H;have M:z≠0:=by intro E;exact I (by simp[E,ED b.ne'])
 let p:o->o:=λt=>t^n;have e:Xd o p z:=Ya.pow _;have d:DJ p z≠0:=by rw[(OH n z).deriv];exact Zd (Nat.cast_ne_zero.mpr b.ne') (Ye _ M)
 let L:=e.hasStrictDerivAt.localInverse _ _ _ d;have j:Xd o L (z^n):=e.analyticAt_localInverse d;have k:L (z^n)=z:=EventuallyEq.eq_of_nhds (e.hasStrictDerivAt.eventually_left_inverse d);have x:=e.hasStrictDerivAt.eventually_right_inverse d;apply AnalyticAt.differentiableAt;refine ((k.symm▸f.1).comp j).congr ?_;have r:BW L (𝓝 (z^n)) (𝓝 z):=by have F:=j.continuousAt.tendsto;rwa[k] at F
 filter_upwards[r.eventually f.2,x] with y J K;exact J.symm.trans (Xc G K)
lemma V2{g:o->o}{a:o}(f:(λz=>g (a*z)) =ᶠ[𝓝 0] g)(m:O):(λz=>g (a^m*z)) =ᶠ[𝓝 0] g:=by
 induction m with
 | zero=>simp
 | succ m h=>
  have b:X5 (λz:o=>a^m*z) 0:=(Yk.mul AL).continuousAt
  have c:BW (λz:o=>a^m*z) (𝓝 0) (𝓝 0):=by simpa using b.tendsto
  filter_upwards[c.eventually f,h] with z d e
  simpa only[pow_succ',Y8] using d.trans e
lemma T4{G:o->o}(e:Xd o G 0)(c:o){n:O}(b:0<n)(r:∀ a:o,a^n=1->a≠1→¬ (λz=>G (a*z)) =ᶠ[𝓝 0] G):∃ U∈𝓝 (0:o),WK (λz:o=>(c+z^n,G z)) U:=by
 let R:={a:o // a∈EI n (1:o)};have q (a:R):∀ᶠ z in 𝓝[≠] (0:o),(a:o)≠1->G ((a:o)*z)≠G z:=by
  by_cases m:(a:o)=1;·simp[m]
  have p:Xd o (λz=>G ((a:o)*z)) 0:=by
   apply GR (f:=λz:o=>(a:o)*z) (g:=G);·simpa using e
   ·exact Xx.mul Ya
  exact ((p.eventually_eq_or_eventually_ne e).resolve_left
   (r a ((Y5 b 1).mp a.property) m)).mono λ_ h _=>h
 let U:Set o:={z | z≠0->∀ a:R,(a:o)≠1->G ((a:o)*z)≠G z};have u:=Zv.mp (OF.mpr q);refine ⟨U,u,?_⟩;intro s _ t w j;have v:=ET (Xc CN j);have ⟨a,x,d⟩:=Gx b v;by_cases k:t=0;·simp[k,d]
 by_cases l:a=1;·simpa[l] using d
 let i:R:=⟨a,(Y5 b 1).mpr x⟩;exact UG (w k i l (by simpa only[i,<- d] using Xc GH j))
lemma Ig{f g:o->o}{a:o}(B:Xd o f a)(C:Xd o g a)(F:¬ ∀ᶠ z in 𝓝 a,f z=f a):∃ (n:O) (G:o->o) (U:Set o),0<n/\Xd o G 0/\G 0=g a∧ U∈𝓝 0/\WK (λz:o=>(f a+z^n,G z)) U∧ Xj (λz=>(f z,g z)) (𝓝 a)= Xj (λz:o=>(f a+z^n,G z)) (𝓝 0):=by
 classical
 let P (n:O):Prop:=∃ G:o->o,0<n/\Xd o G 0/\G 0=g a∧ Xj (λz=>(f z,g z)) (𝓝 a)= Xj (λz:o=>(f a+z^n,G z)) (𝓝 0);have i:=I4 B C F;let n:=Nat.find i;obtain ⟨G,d,e,j,p⟩:P n:=Nat.find_spec i;have y (b:o) (r:b^n=1) (K:b≠1)
  (J:(λz=>G (b*z)) =ᶠ[𝓝 0] G):XH:=by
  let k:=YP b;have c:=(isOfFinOrder_iff_pow_eq_one.mpr ⟨n,d,r⟩).orderOf_pos;have M:=BL c (Ne.symm (mt orderOf_eq_one_iff.mp K));have ⟨l,q⟩:=TK r;have D:0<l:=by by_contra h;simp[q,Nat.eq_zero_of_not_pos h] at d
  have E:l<n:=by nlinarith
  have x (s:o) (L:s^k=1):(λz=>G (s*z)) =ᶠ[𝓝 0] G:=by let:YD k:=⟨c.ne'⟩;obtain ⟨m,_,rfl⟩:=(IsPrimitiveRoot.orderOf b).eq_pow_of_pow_eq_one L;exact V2 J m
  have ⟨H,u,v,t⟩:=Mq e c x;apply Nat.find_min i E;refine ⟨H,D,u,v.trans j,?_⟩;rw[N2 (f a) H l c,<- q,p];exact CF (t.mono λz I=>by simp[I])
 have ⟨U,A,w⟩:=T4 e (f a) d y;exact ⟨n,G,U,d,e,j,A,w,p⟩
lemma Kz{f L:o->o}{a:o}{n:O}(k:Xd o f a)(g:X5 L a)(h:L a≠0)(l:0<n)(d:(λz=>L z^n) =ᶠ[𝓝 a] f):Xd o L a:=by
 let p:o->o:=λz=>z^n;have c:Xd o p (L a):=Ya.pow n;have b:DJ p (L a)≠0:=by rw[(OH n (L a)).deriv];exact Zd (Nat.cast_ne_zero.mpr l.ne') (Ye _ h)
 let R:=c.hasStrictDerivAt.localInverse _ _ _ b;have e:p (L a)=f a:=d.eq_of_nhds;have j:Xd o R (f a):=e▸c.analyticAt_localInverse b;have i:∀ᶠ z in 𝓝 (L a),R (p z)=z:=c.hasStrictDerivAt.eventually_left_inverse b;apply (j.comp k).congr;filter_upwards[d,g.tendsto.eventually i] with z m q;change R (f z)=L z;rw[<- m];exact q
lemma Rn{X Y:Type*}[Xb X][DY X][Xb Y][Yw Y]{f:X->Y}{s:Set X}(h:IsCompact s)(g:Xg f s)(b:InjOn f s):Xg (AG f s) (f '' s):=by
 rw[continuousOn_iff_isClosed];intro F e;refine ⟨f '' (F∩s),(h.inter_left e).image_of_continuousOn (g.mono Yv)
  |>.isClosed,?_⟩
 ext y;constructor;·rintro ⟨d,x,a,rfl⟩;rw[IM,b.leftInvOn_invFunOn a] at d;exact ⟨⟨x,⟨d,a⟩,rfl⟩,⟨x,a,rfl⟩⟩
 ·rintro ⟨⟨x,⟨i,c⟩,rfl⟩,-⟩;exact ⟨by rw[IM,b.leftInvOn_invFunOn c];exact i,⟨x,c,rfl⟩⟩
lemma En{f g G:o->o}{a c:o}(e:Xd o f a)(v:Xd o g a)(C:Xd o G 0)(T:¬ ∀ᶠ z in 𝓝 a,f z=f a)(t:f a=c)(N:g a=G 0){n:O}(i:0<n){U:Set o}(M:U∈𝓝 0)(S:WK (λz:o=>(c+z^n,G z)) U)(R:Xj (λz=>(f z,g z)) (𝓝 a)≤ Xj (λz:o=>(c+z^n,G z)) (𝓝 0)):∃ L:o->o,Xd o L a/\L a=0∧(λz=>(c+L z^n,G (L z))) =ᶠ[𝓝 a] (λz=>(f z,g z)):=by
 let p:o->o × o:=λz=>(f z,g z);let q:o->o × o:=λz=>(c+z^n,G z);have x:=KL M C.eventually_analyticAt;have ⟨r,hr,k⟩:=Metric.nhds_basis_closedBall.mem_iff.mp x;let D:=Metric.closedBall (0:o) r;have w:0∈D:=Metric.mem_closedBall_self hr.le;have l:=S.mono (λ_ b=>(k b).1);have A:Xg q D:=(Yk.add (AL.pow n)).continuousOn.prodMk (λz b↦
   (k b).2.continuousAt.continuousWithinAt)
 let I:=AG q D;let L:=I∘p;have E:=Rn (AE _ _) A l;have d:∀ᶠ z in 𝓝 a,p z∈q '' D:=R (BN (Metric.closedBall_mem_nhds _ hr));have m:=d.mono λ_ b=>(surjOn_image q D).rightInvOn_invFunOn b;have B:L a=0:=by
  have K:p a=q 0:=by simp[p,q,t,N,ED i.ne']
  exact (Xc I K).trans (l.leftInvOn_invFunOn w)
 have j (z:o) (P:Xd o f z) (Q:Xd o g z)
  (b:∀ᶠ y in 𝓝 z,p y∈q '' D):X5 L z:=(E _ b.self_of_nhds).tendsto.comp (GZ.mpr
   ⟨(P.continuousAt.prodMk Q.continuousAt).tendsto,b⟩)
 refine ⟨L,Z9
  ?_ (j a e v d),B,m⟩
 have H:=(e.eventually_eq_or_eventually_ne (Xx:Xd o (λ_:o=>f a) a))
  |>.resolve_left T
 have J:∀ᶠ z in 𝓝 a,Xd o f z/\Xd o g z∧(∀ᶠ y in 𝓝 z,p y∈q '' D)/\(q∘ L) =ᶠ[𝓝 z] p:=e.eventually_analyticAt.and (v.eventually_analyticAt.and
   ((BX d).and (BX m)))
 filter_upwards[ZC J,H] with z b W;have s:(λy=>L y^n) =ᶠ[𝓝 z] (λy=>f y-c):=by filter_upwards[b.2.2.2] with y V;exact eq_sub_of_add_eq' (Xc CN V)
 have F:L z≠0:=by intro h;have u:=s.eq_of_nhds;rw[h,ED i.ne'] at u;exact W ((Y2.mp u.symm).trans t.symm)
 exact (Kz (b.1.sub Xx)
  (j z b.1 b.2.1 b.2.2.1) F i s).differentiableAt
lemma E8{L:o->o}{a:o}(f:Xd o L a)(i:¬ ∀ᶠ z in 𝓝 a,L z=L a):∀ᶠ z in 𝓝 a,Xj L (𝓝 z)= 𝓝 (L z):=by
 have ⟨r,hr,e⟩:=CC.mp f.eventually_analyticAt;have c:Xu o L (Ze a r):=λz b=>e (EF.mp b);filter_upwards[BO a hr] with z b;apply Eh (c z b);intro h;have d:=c.eqOn_of_preconnected_of_eventuallyEq
  (g:=λ_:o=>L z) (λ_ _=>Xx) (LX a r).isPreconnected b h
 apply i;filter_upwards[BO a hr] with t j;exact (d j).trans (d (CT hr)).symm
lemma K1{f g G L:o->o}{a c:o}{n:O}(j:Xd o L a)(l:¬ ∀ᶠ z in 𝓝 a,f z=f a)(d:(λz=>(c+L z^n,G (L z))) =ᶠ[𝓝 a] (λz=>(f z,g z))):let q:o->o × o:=λz=>(c+z^n,G z)
 let p:o->o × o:=λz=>(f z,g z)
 ∀ᶠ z in 𝓝 a,(p z,Xj p (𝓝 z))=(q (L z),Xj q (𝓝 (L z))):=by
 have e:¬ ∀ᶠ z in 𝓝 a,L z=L a:=by intro h;apply l;have i:=Xc CN d.eq_of_nhds;filter_upwards[d,h] with z b m;exact (Xc CN b).symm.trans (by simpa only[m] using i)
 filter_upwards[BX d,E8 j e] with z b k;refine DM (EventuallyEq.eq_of_nhds b).symm ?_;calc
  _=Xj ((λt:o=>(c+t^n,G t))∘ L) (𝓝 z):=CF (EventuallyEq.symm b)
  _=_:=by rw[<- Yh,k]
lemma J8{f g h k:o->o}{a b:o}(x:Xd o f a)(y:Xd o g a)(S:Xd o h b)(T:Xd o k b)(c:¬ ∀ᶠ z in 𝓝 a,f z=f a)(A:¬ ∀ᶠ z in 𝓝 b,h z=h b)(R:f a=h b)(W:g a=k b)(O:Xj (λz=>(f z,g z)) (𝓝 a)= Xj (λz=>(h z,k z)) (𝓝 b)){V:Set o}(hV:V∈𝓝 a):∀ᶠ z in 𝓝 b,∃ t∈V,(f t,g t)=(h z,k z)∧ Xj (λw=>(f w,g w)) (𝓝 t)=Xj (λw=>(h w,k w)) (𝓝 z):=by
 have ⟨n,G,U,B,l,m,v,p,s⟩:=Ig x y c;have P:=O.symm.trans s;have ⟨L,r,C,e⟩:=En x y l c rfl m.symm B v p s.le;have ⟨K,q,E,H⟩:=En S T l A R.symm
   (W.symm.trans m.symm) B v p P.le
 have D:¬ ∀ᶠ z in 𝓝 a,L z=L a:=by intro h;apply c;have J:=Xc CN e.eq_of_nhds;filter_upwards[e,h] with z i j;exact (Xc CN i).symm.trans (by simpa only[j] using J)
 have N:Xj L (𝓝 a)= 𝓝 0:=by rw[Eh r D,C]
 have Q:=KL hV (K1 r c e);have F:=N▸BN Q;have M:BW K (𝓝 b) (𝓝 0):=by have d:=q.continuousAt.tendsto;rwa[E] at d
 filter_upwards[M.eventually F,K1 q A H] with z i j;have ⟨t,d,I⟩:=i;have u:((f t,g t),Xj (λw=>(f w,g w)) (𝓝 t))=((h z,k z),Xj (λw=>(h w,k w)) (𝓝 z)):=by rw[d.2,I];exact j.symm
 exact ⟨t,d.1,Xc CN u,Xc GH u⟩
end U9
section Vh
open Function Set Topology TopologicalSpace
section Vg
variable {D Y:Type*} [Xb D]
def Af(Φ:O->D->Y):=
 {p:Y × Ys Y // ∃ n a,(Φ n a,Xj (Φ n) (𝓝 a))=p}
namespace Af
variable (Φ:ℕ->D->Y)
def stage(n:O)(a:D):Af Φ:=⟨(Φ n a,Xj (Φ n) (𝓝 a)),n,a,rfl⟩
def center(x:Af Φ):Y:=x.1.1
def punctured(x:Af Φ):Ys Y:=x.1.2 ⊓ 𝓟 {center Φ x}ᶜ
lemma Bu(x:Af Φ):∃ n a,stage Φ n a=x:=by have ⟨n,a,h⟩:=x.2;exact ⟨n,a,Xl h⟩
instance:Xb (Af Φ):=⨆ n,VZ (stage Φ n) ‹Xb D›
lemma isOpen_iff{s:Set (Af Φ)}:X1 s↔∀ n,X1 (stage Φ n ⁻¹' s):=by simp only[isOpen_iSup_iff,isOpen_coinduced]
lemma continuous_iff{Z:Type*}[Xb Z]{f:Af Φ->Z}:Xo f↔∀ n,Xo (f∘stage Φ n):=by simp only[continuous_iSup_dom,continuous_coinduced_dom]
lemma Gn(n:O):Xo (stage Φ n):=continuous_iSup_rng (i:=n) continuous_coinduced_rng
lemma continuous_center[Xb Y](a:∀ n,Xo (Φ n)):Xo (center Φ):=(continuous_iff Φ).mpr a
lemma Jc(d:∀ ⦃m n a b⦄,stage Φ m a=stage Φ n b→∀ V∈𝓝 a,∀ᶠ z in 𝓝 b,∃ t∈V,stage Φ m t=stage Φ n z)(m:O):DP (stage Φ m):=by
 intro V hV;apply (isOpen_iff Φ).mpr;intro n;apply Yz.mpr;intro b f;have ⟨a,e,c⟩:=f;exact d c V (hV.mem_nhds e)
lemma Nb[Yn D](c:∀ n,(range (stage Φ n)∩range (stage Φ (n+1))).Nonempty):Yn (Af Φ):=by
 have b:=IsConnected.iUnion_of_chain
  (λn=>isConnected_range (Gn Φ n)) c
 rw[show (⋃ n,range (stage Φ n))=univ from
  eq_univ_of_forall λx=>by have ⟨n,a,h⟩:=Bu Φ x;exact KG.mpr ⟨n,a,h⟩] at b
 exact connectedSpace_iff_univ.mpr b
def advance(T:Y->Y)(b:∀ n,Φ (n+1)=T∘ Φ n)(x:Af Φ):Af Φ:=⟨(T (center Φ x),Xj T x.1.2),by obtain ⟨n,a,rfl⟩:=Bu Φ x;refine ⟨n+1,a,?_⟩;rw[b,<- Yh];rfl⟩
lemma To(T:Y->Y)(b:∀ n,Φ (n+1)=T∘ Φ n)(n:O)(a:D):advance Φ T b (stage Φ n a)=stage Φ (n+1) a:=by apply Xl;change (T (Φ n a),Xj T (Xj (Φ n) (𝓝 a)))=(Φ (n+1) a,Xj (Φ (n+1)) (𝓝 a));rw[b,Yh];rfl
lemma Vc(T:Y->Y)(a:∀ n,Φ (n+1)=T∘ Φ n):Xo (advance Φ T a):=by refine (continuous_iff Φ).mpr λn=> ?_;simpa only[FQ,To] using Gn Φ (n+1)
lemma Ry[Xb Y][Yw Y](J:∀ n,Xo (Φ n))(r:∀ n,DP (stage Φ n))(p:∀ n a,∀ᶠ z in 𝓝 a,Φ n z= Φ n a->z=a)(C:∀ ⦃x y:Af Φ⦄,x≠y->center Φ x=center Φ y→ LR (punctured Φ x) (punctured Φ y)):Yw (Af Φ):=by
 refine t2Space_iff_disjoint_nhds.mpr λx y e=> ?_;by_cases d:center Φ x=center Φ y
 ·obtain ⟨m,a,rfl⟩:=Bu Φ x;obtain ⟨n,b,rfl⟩:=Bu Φ y;have ⟨S,k,R,i,g⟩:=FA.mp (C e d);have w (j:O) (c:D) {E:Set Y} (q:E∈punctured Φ (stage Φ j c)):∀ᶠ z in 𝓝 c,Φ j z≠Φ j c->Φ j z∈E:=by change E∈Xj (Φ j) (𝓝 c) ⊓ 𝓟 ({Φ j c}ᶜ : Set Y) at q;filter_upwards[Filter.mem_map'.mp (IP.mp q)] with z I e;exact I (by simpa using e)
  have G:=w m a k;have H:=w n b i;let V:Set D:={z | (Φ m z= Φ m a->z=a)/\(Φ m z≠Φ m a->Φ m z∈S)};let W:Set D:={z | (Φ n z= Φ n b->z=b)/\(Φ n z≠Φ n b->Φ n z∈R)};have hV:=(p m a).and G;have F:=(p n b).and H;refine FA.mpr ⟨stage Φ m '' V,(r m).image_mem_nhds hV,stage Φ n '' W,(r n).image_mem_nhds F,EQ.mpr ?_⟩;rintro _ ⟨t,A,rfl⟩ ⟨u,B,v⟩;have l:Φ n u= Φ m t:=Xc (center Φ) v;by_cases f:Φ m t= Φ m a;·have o:Φ n u= Φ n b:=l.trans (f.trans d);exact e (A.1 f▸B.1 o▸v.symm)
  ·have o:Φ n u≠Φ n b:=λh=>f (l.symm.trans (h.trans d.symm));exact EQ.mp g (A.2 f) (l▸B.2 o)
 ·have s:=continuous_center Φ J;have ⟨S,k,R,i,g⟩:=FA.mp (XB.mpr d);exact FA.mpr ⟨_,s.continuousAt (x:=x) k,_,s.continuousAt (x:=y) i,g.preimage (center Φ)⟩
lemma Uu[Xb Y][Yw Y]{T:Y->Y}{N:O}(h:∀ y:Y,(T ⁻¹' {y}).encard<=(↑N:ℕ∞))(c:∀ n,Φ (n+1)=T∘ Φ n)(e:∀ n,Xo (Φ n))(j:∀ ⦃x y:Af Φ⦄,x≠y->center Φ x=center Φ y→ LR (punctured Φ x) (punctured Φ y))(w:Af Φ)(o:(punctured Φ w).NeBot):((advance Φ T c) ⁻¹' {w}).Finite:=by
 let b:=((advance Φ T c) ⁻¹' {w});have d (x:b):advance Φ T c x.val=w:=x.property;have f (x:b):x.val.val.2<=𝓝 (center Φ x.val):=by have ⟨n,a,k⟩:=Bu Φ x.val;rw[<- k];exact (e n).continuousAt
 have i (x:b):T (center Φ x.val)=center Φ w:=Xc (center Φ) (d x);have g (x:b):Xj T x.val.val.2=w.val.2:=Xc (λx:Af Φ=>x.val.2) (d x);have:ER b:=My h o f i g
  (λ_ _ m l=>j (RD.ne m) l)
 exact XZ _
end Af
end Vg
section Tm
variable {Y:Type*} [Xb Y]
lemma Ff{E:Type*}[Xb E](e:ZD Y E){F:Ys Y}(a:e.source∈F):Xj e.symm (Xj e F)=F:=by
 rw[Yh];have b:e.symm∘e =ᶠ[F] id:=MO a λx c=>e.left_inv c;rw[CF b,Filter.map_id]
lemma S4{E:Type*}[Xb E](e:ZD Y E){F:Ys Y}{w:Y}(b:w∈e.source)(a:e.source∈F):Xj e (F ⊓ 𝓟 ({w}ᶜ : Set Y))= Xj e F ⊓ 𝓟 ({e w}ᶜ : Set E):=by
 rw[<- CJ];congr 1;apply Filter.ext;intro S;rw[IP,IP];apply Filter.eventually_congr;filter_upwards[a] with z c;simp only[IM,mem_compl_iff,Y0,e.injOn.eq_iff c b]
variable {V:Set ℂ} (hV:X1 V) (Ψ:ℕ->ℂ->Y)
abbrev Ar(V:Set o)(Ψ:O->o->Y):O->V->Y:=λn z=>Ψ n z
def Bv(V:Set o)(Ψ:O->o->Y):Prop:=(∀ (n:O) (a:o),a∈V->X5 (Ψ n) a)∧∀ w:Y,∃ e:ZD Y (o × o),w∈e.source∧∀ n a,a∈V->Ψ n a∈e.source→ Xd o (λz=>(e (Ψ n z)).1) a∧ Xd o (λz=>(e (Ψ n z)).2) a∧¬ ∀ᶠ z in 𝓝 a,(e (Ψ n z)).1=(e (Ψ n a)).1
omit [Xb Y] in
include hV in
lemma M4(n:O)(a:V):Xj ((Ar V Ψ) n) (𝓝 a)=Xj (Ψ n) (𝓝 (a:o)):=by change Xj ((Ψ n)∘X8) (𝓝 a)=_;rw[<- Yh,hV.isOpenEmbedding_subtypeVal.map_nhds_eq]
omit [Xb Y] in
include hV in
lemma Qg(m n:O)(a b:V):Af.stage (Ar V Ψ) m a=Af.stage (Ar V Ψ) n b↔ Ψ m a= Ψ n b/\Xj (Ψ m) (𝓝 (a:o))=Xj (Ψ n) (𝓝 (b:o)):=by
 calc
  _↔(Af.stage (Ar V Ψ) m a).val=(Af.stage (Ar V Ψ) n b).val:=⟨Xc X8,Xl⟩
  _↔_:=by change (Ψ m a,Xj ((Ar V Ψ) m) (𝓝 a))=(Ψ n b,Xj ((Ar V Ψ) n) (𝓝 b))↔_;rw[XK,M4 hV Ψ,M4 hV Ψ]
lemma Bv.Lo(b:Bv V Ψ)(n:O):Xo ((Ar V Ψ) n):=by apply Z4.mpr;intro a;exact (b.1 n a a.property).comp Yf.continuousAt
include hV in
lemma Bv.Jc(c:Bv V Ψ)(m:O):DP (Af.stage (Ar V Ψ) m):=by
 apply Af.Jc (Ar V Ψ);intro i j a b v U C;have ⟨l,y⟩:=(Qg hV Ψ i j a b).mp v;have ⟨e,f,g⟩:=c.2 (Ψ i a);have k:=l▸f;have ⟨F,H,G⟩:=g i a a.property f;have ⟨I,K,J⟩:=g j b b.property k;have p:=Xc (λw=>e w) l;have A:=Xc (Xj e) y;let W:Set o:=X8 '' U∩(Ψ i) ⁻¹' e.source;have E:W∈𝓝 (a:o):=by refine NG ?_ ((c.1 i a a.property).eventually_mem (e.open_source.mem_nhds f));exact hV.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr C
 have x:=J8 F H I K G J
  (Xc CN p) (Xc GH p) A E
 have s:=(c.1 j b b.property).eventually_mem (e.open_source.mem_nhds k);filter_upwards[Yf.continuousAt.eventually x,Yf.continuousAt.eventually s] with z N r;obtain ⟨_,⟨⟨t,L,rfl⟩,q⟩,D,B⟩:=N;refine ⟨t,L,(Qg hV Ψ i j t z).mpr ⟨e.injOn q r D,?_⟩⟩;have h (n:O) (u:V) (M:Ψ n u∈e.source):e.source∈Xj (Ψ n) (𝓝 (u:o)):=(c.1 n u u.property).eventually_mem (e.open_source.mem_nhds M);have d:=Xc (Xj e.symm) B;change Xj e.symm (Xj (e∘ Ψ i) (𝓝 (t:o)))= Xj e.symm (Xj (e∘ Ψ j) (𝓝 (z:o))) at d;rw[<- Yh,<- Yh,Ff e (h i t q),Ff e (h j z r)] at d;exact d
lemma Bv.Rp(b:Bv V Ψ)(n:O)(a:V):∀ᶠ z in 𝓝[≠] (a:o),Ψ n z≠Ψ n a:=by
 have ⟨e,d,c⟩:=b.2 (Ψ n a);have ⟨g,_,h⟩:=c n a a.property d;refine ((g.eventually_eq_or_eventually_ne Xx).resolve_left h).mono ?_;exact λ_ i f=>i (Xc (λw=>(e w).1) f)
lemma Bv.V3(c:Bv V Ψ)(n:O)(a:V):∀ᶠ z in 𝓝 a,(Ar V Ψ) n z=(Ar V Ψ) n a->z=a:=by have b:=Zv.mp (c.Rp Ψ n a);filter_upwards[Yf.continuousAt.eventually b] with z f d;exact Xl (by_contra λe=>f e d)
include hV in
lemma Bv.V4(c:Bv V Ψ)(x:Af (Ar V Ψ)):(Af.punctured (Ar V Ψ) x).NeBot:=by
 obtain ⟨n,a,rfl⟩:=Af.Bu (Ar V Ψ) x;change (Xj ((Ar V Ψ) n) (𝓝 a) ⊓ 𝓟 ({Ψ n a}ᶜ : Set Y)).NeBot;rw[M4 hV Ψ];have b:=c.Rp Ψ n a;have d:Xj (Ψ n) (𝓝[≠] (a:o))≤ Xj (Ψ n) (𝓝 (a:o)) ⊓ 𝓟 ({Ψ n a}ᶜ : Set Y):=le_inf (Filter.map_mono ZC) (Filter.le_principal_iff.mpr b);exact (show (Xj (Ψ n) (𝓝[≠] (a:o))).NeBot from FE).mono d
include hV in
lemma Bv.Su(m:Bv V Ψ){x y:Af (Ar V Ψ)}(C:x≠y)(d:Af.center (Ar V Ψ) x=Af.center (Ar V Ψ) y):LR (Af.punctured (Ar V Ψ) x) (Af.punctured (Ar V Ψ) y):=by
 obtain ⟨i,a,rfl⟩:=Af.Bu (Ar V Ψ) x;obtain ⟨j,b,rfl⟩:=Af.Bu (Ar V Ψ) y;change Ψ i a= Ψ j b at d;have ⟨e,c,p⟩:=m.2 (Ψ i a);have h:=d▸c;have ⟨s,v,t⟩:=p i a a.property c;have ⟨z,B,A⟩:=p j b b.property h;have l:=Xc (λw=>e w) d;have g (n:O) (u:V) (D:Ψ n u∈e.source):e.source∈Xj (Ψ n) (𝓝 (u:o)):=(m.1 n u u.property).eventually_mem (e.open_source.mem_nhds D);obtain r | q:=Na s v z B t A
  (Xc CN l) (Xc GH l)
 ·exfalso;apply C;refine (Qg hV Ψ i j a b).mpr ⟨d,?_⟩;have k:=Xc (Xj e.symm) r;change Xj e.symm (Xj (e∘ Ψ i) (𝓝 (a:o)))= Xj e.symm (Xj (e∘ Ψ j) (𝓝 (b:o))) at k;rw[<- Yh,<- Yh,Ff e (g i a c),Ff e (g j b h)] at k;exact k
 ·apply Filter.disjoint_of_map (f:=e);change LR (Xj e (Xj ((Ar V Ψ) i) (𝓝 a) ⊓ 𝓟 ({Ψ i a}ᶜ : Set Y)))
   (Xj e (Xj ((Ar V Ψ) j) (𝓝 b) ⊓ 𝓟 ({Ψ j b}ᶜ : Set Y)))
  rw[M4 hV Ψ i a,M4 hV Ψ j b,S4 e c (g i a c),S4 e h (g j b h),Yh,Yh,<- l];exact q
include hV in
lemma Bv.t2Space[Yw Y](a:Bv V Ψ):Yw (Af (Ar V Ψ)):=Af.Ry (Ar V Ψ) (a.Lo Ψ)
  (a.Jc hV Ψ) (a.V3 Ψ) (λ_ _=>a.Su hV Ψ)
include hV in
lemma Bv.Rq(D:Bv V Ψ)(j:O)(a:V)(e:ZD Y (o × o))(ha:Ψ j a∈e.source)(o0:Xd o (λz=>(e (Ψ j z)).1) (a:o)∧ Xd o (λz=>(e (Ψ j z)).2) (a:o)∧¬ ∀ᶠ z in 𝓝 (a:o),(e (Ψ j z)).1=(e (Ψ j a)).1):∃ (K:Set o) (c:o) (n:O) (G:o->o),X1 K/\0<n/\Xu o G K∧∃ (mO:K) (d:K->Af (Ar V Ψ)),(mO:o)=0∧ IsOpenEmbedding d/\d mO=Af.stage (Ar V Ψ) j a/\∀ z:K,Af.center (Ar V Ψ) (d z)∈e.source∧ e (Af.center (Ar V Ψ) (d z))=(c+(z:o)^n,G z):=by
 classical
 let f:o->o:=λt=>(e (Ψ j t)).1;let g:o->o:=λt=>(e (Ψ j t)).2;obtain ⟨hf,hg,r⟩:Xd o f a/\Xd o g a∧¬ ∀ᶠ t in 𝓝 (a:o),f t=f a:=o0;have ⟨n,G,U,hn,Q,h0,Z,R,p0⟩:=Ig hf hg r;let q:o->o × o:=λt=>(f a+t^n,G t);have ⟨L,p,M,C⟩:=En hf hg Q r rfl h0.symm hn Z R p0.le;have e0:¬ ∀ᶠ z in 𝓝 (a:o),L z=L a:=by intro h;apply r;have j0:=Xc CN C.eq_of_nhds;filter_upwards[C,h] with z I w0;exact (Xc CN I).symm.trans (by simpa only[w0] using j0)
 let B (t:o):Prop:=(e (Ψ j t),Xj (e∘ Ψ j) (𝓝 t))=(q (L t),Xj q (𝓝 (L t)));have hB:∀ᶠ t in 𝓝 (a:o),B t:=K1 p r C;have n0:=E8 p e0;have X:BW L (𝓝 (a:o)) (𝓝 0):=by have k:=p.continuousAt.tendsto;rwa[M] at k
 have i0:∀ᶠ t in 𝓝 (a:o),Ψ j t∈e.source:=(D.1 j a a.property).eventually_mem (e.open_source.mem_nhds ha);let d0:Set o:={t | t∈V/\Ψ j t∈e.source/\L t∈U∧ Xd o G (L t)/\Xd o L t/\Xj L (𝓝 t)= 𝓝 (L t)/\B t};have h0:d0∈𝓝 (a:o):=KL (hV.mem_nhds a.property) (i0.and
  ((X.eventually Z).and ((X.eventually Q.eventually_analyticAt).and
   (p.eventually_analyticAt.and (n0.and hB)))))
 have ⟨W,i,a0,t0⟩:=EX.mp h0;let b:W->o:=λt=>L t;have T:DP b:=by
  intro S F;apply Yz.mpr;rintro _ ⟨t,v0,rfl⟩;have k:Xj L (𝓝 (t:o))= 𝓝 (b t):=(i t.property).2.2.2.2.2.1;have u0:Xj b (𝓝 t)= 𝓝 (b t):=by change Xj (L∘X8) (𝓝 t)=_;rw[<- Yh,a0.isOpenEmbedding_subtypeVal.map_nhds_eq,k]
  exact u0▸BN (F.mem_nhds v0)
 let K:Set o:=Yy b;have l0:X1 K:=T.isOpen_range;let π:W->K:=λt=>⟨b t,t,rfl⟩;have x:Surjective π:=by rintro ⟨z,t,rfl⟩;exact ⟨t,rfl⟩
 have m0:Xo b:=by apply Z4.mpr;intro t;exact (i t.property).2.2.2.2.1.continuousAt.comp Yf.continuousAt
 have c0:Xo π:=m0.subtype_mk _;have z0:DP π:=T.subtype_mk _;let l:W->V:=λt=>⟨t,(i t.property).1⟩;have f0:Xo l:=Yf.subtype_mk _;have g0:DP l:=a0.isOpenEmbedding_subtypeVal.isOpenMap.subtype_mk _;let s:W->Af (Ar V Ψ):=Af.stage (Ar V Ψ) j∘l;have F:Xo s:=(Af.Gn (Ar V Ψ) j).comp f0;have r0:DP s:=(D.Jc hV Ψ j).comp g0;have A (t:W):e (Ψ j t)=q (b t):=Xc CN (i t.property).2.2.2.2.2.2;have J (t:W):Xj (e∘ Ψ j) (𝓝 (t:o))=Xj q (𝓝 (b t)):=Xc GH (i t.property).2.2.2.2.2.2;have m (t:W):Ψ j t∈e.source:=(i t.property).2.1;have N (t:W):e.source∈Xj (Ψ j) (𝓝 (t:o)):=(D.1 j t (i t.property).1).eventually_mem (e.open_source.mem_nhds (m t));have s0 (t u:W) (he:b t=b u):s t=s u:=by apply (Qg hV Ψ j j (l t) (l u)).mpr;refine ⟨e.injOn (m t) (m u) ((A t).trans (he▸(A u).symm)),?_⟩;have P:=Xc (Xj e.symm) ((J t).trans (he▸(J u).symm));rw[<- Yh,<- Yh,Ff e (N t),Ff e (N u)] at P;exact P
 let y:K->W:=Function.surjInv x;have b0:Function.RightInverse y π:=Function.rightInverse_surjInv x;let d:K->Af (Ar V Ψ):=s∘y;have E:d∘π=s:=by funext t;exact s0 _ t (Xc X8 (b0 (π t)))
 have q0:IsOpenQuotientMap π:=⟨x,c0,z0⟩;have x0:Xo d:=q0.continuous_comp_iff.mp (E.symm▸F);have y0:DP d:=IsOpenMap.of_comp c0 x (E.symm▸r0);have H (z:K):e (Af.center (Ar V Ψ) (d z))=q z:=by change e (Ψ j (y z))=q z;rw[A,show b (y z)=z from Xc X8 (b0 z)]
 have k0:Injective d:=by
  intro z w I;have hw (v:K):(v:o)∈U:=by have ⟨t,k⟩:=v.property;exact k▸(i t.property).2.2.1
  apply Xl (R (hw z) (hw w) ?_);change q z=q w;rw[<- H,<- H,I]
 let oY:W:=⟨a,t0⟩;refine ⟨K,f a,n,G,l0,hn,?_,π oY,d,M,IsOpenEmbedding.of_continuous_injective_isOpenMap x0 k0 y0,X9 E oY,λz=>⟨m _,H z⟩⟩;rintro z ⟨t,rfl⟩;exact (i t.property).2.2.2.1
end Tm
end Vh
section Wo
open Filter Function Set Topology Polynomial OnePoint
namespace Ad
section
section Charts
variable {𝕜:Type*} [NontriviallyNormedField 𝕜]
def affineChart:ZD (W 𝕜) 𝕜 where
 toFun x:=x.elim 0 id
 invFun z:=z
 source:={(∞ : W 𝕜)}ᶜ
 target:=univ
 map_source' _ _:=Z0 _
 map_target' z _:=coe_ne_infty z
 left_inv' x a:=by
  induction x using BB with
  | infty=>exact absurd rfl a
  | coe z=>rfl
 right_inv' _ _:=rfl
 open_source:=VQ.isOpen_compl
 open_target:=FU
 continuousOn_toFun:=by
  refine VQ.isOpen_compl.continuousOn_iff.2 λx a=> ?_;induction x using BB with
  | infty=>exact absurd rfl a
  | coe z=>exact continuousAt_coe.2 JJ
 continuousOn_invFun:=QC.continuousOn
@[simp]
lemma Vb:(affineChart:ZD (W 𝕜) 𝕜).source={(∞ : W 𝕜)}ᶜ :=(rfl)
@[simp]
lemma Uk(z:𝕜):affineChart (z:W 𝕜)=z:=(rfl)
@[simp]
lemma W1:affineChart (∞ : W 𝕜)=0:=(rfl)
@[simp]
lemma Ud(z:𝕜):affineChart.symm z=(z:W 𝕜):=(rfl)
lemma Fv{x:W 𝕜}(hx:x≠(∞ : W 𝕜)):((affineChart x:𝕜):W 𝕜)=x:=(Ud _).symm.trans (affineChart.left_inv (by rwa[Vb]))
variable [ProperSpace 𝕜]
open scoped Classical in
def invChart:ZD (W 𝕜) 𝕜 where
 toFun x:=x.elim 0 (·⁻¹)
 invFun w:=if w=0 then ∞ else ((w⁻¹:𝕜):W 𝕜)
 source:={((0:𝕜):W 𝕜)}ᶜ
 target:=univ
 map_source' _ _:=Z0 _
 map_target' w _:=by
  split_ifs with hw;·exact infty_ne_coe 0
  ·exact λh=>RY hw (coe_injective h)
 left_inv' x b:=by
  induction x using BB with
  | infty=>simp
  | coe z=>
   have c:z≠0:=λh=>b (Xc _ h)
   simp[c]
 right_inv' w _:=by by_cases hw:w=0<;>simp[hw]
 open_source:=VG
 open_target:=FU
 continuousOn_toFun:=by
  refine VG.continuousOn_iff.2 λx b=> ?_;induction x using BB with
  | infty=>
   refine continuousAt_infty'.2 ?_
   rw[RK,<- BK]
   exact UC
  | coe z=>
   have c:z≠0:=λh=>b (Xc _ h)
   exact continuousAt_coe.2 (OS c)
 continuousOn_invFun:=by
  refine DS.2 (Z4.2 λw=> ?_);rcases RL w 0 with rfl | hw
  ·rw[<- continuousWithinAt_compl_self,GD];simp only[↓reduceIte];have h:BW (λv:𝕜=>((v⁻¹:𝕜):W 𝕜)) (𝓝[≠] 0)
    (𝓝 (∞ : W 𝕜)):=by
    refine tendsto_coe_infty.comp ?_;rw[RK,<- BK];exact SM
   refine h.congr' (eventually_nhdsWithin_of_forall λv a=> ?_);simp[show v≠0 from a]
  ·refine (QC.continuousAt.comp (OS hw)).congr ?_;filter_upwards[CL.mem_nhds hw] with v a;simp[a]
@[simp]
lemma W2:(invChart:ZD (W 𝕜) 𝕜).source={((0:𝕜):W 𝕜)}ᶜ :=(rfl)
@[simp]
lemma W3:(invChart:ZD (W 𝕜) 𝕜).target=univ:=(rfl)
@[simp]
lemma W6(z:𝕜):invChart (z:W 𝕜)=z⁻¹:=(rfl)
@[simp]
lemma Wc:invChart (∞ : W 𝕜)=0:=(rfl)
@[simp]
lemma S2:invChart.symm (0:𝕜)=(∞ : W 𝕜):=by simp[invChart]
@[simp]
lemma Jv{w:𝕜}(a:w≠0):invChart.symm w=((w⁻¹:𝕜):W 𝕜):=by simp[invChart,a]
lemma Vm(x:W 𝕜):(invChart x)⁻¹=affineChart x:=by induction x using BB<;>simp
lemma Q6:(affineChart:ZD (W 𝕜) 𝕜)∘invChart.symm=λw=>w⁻¹:=by funext w;rw[Y1,<- Vm,invChart.right_inv (by simp)]
end Charts
def chart(b:Bool):ZD (W o) o:=Bool.rec affineChart invChart b
@[simp] lemma Jd(b:Bool):(chart b).target=RU:=by cases b<;>rfl
lemma Ci(w:W o):∃ b,w∈(chart b).source:=by
 induction w using BB with
 | infty=>exact ⟨true,X7 0⟩
 | coe z=>exact ⟨NE,Y6 z⟩
def Ez(b:Bool)(d:O)(P:o[X]):o[X]:=Bool.rec P (P.reflect d) b
lemma Sg{P:o[X]}{d:O}(c:P.natDegree<=d){z:o}(b:z≠0):(P.reflect d).eval z=P.eval z⁻¹*z^d:=by
 let:Invertible z⁻¹:=invertibleOfNonzero (RY b);have a:=Polynomial.eval₂_reflect_mul_pow (Zb o) z⁻¹ d P c;rw[invOf_eq_inv,YI,eval₂_id,eval₂_id] at a;rw[<- a,inv_pow,Y8,QM (Ye _ b),HH]
lemma L5(P:o[X])(d:O):(P.reflect d).eval 0=P.coeff d:=by rw[<- Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_reflect,Polynomial.revAt_zero]
lemma Q2{P Q:o[X]}(a:0< max P.natDegree Q.natDegree):P.coeff (max P.natDegree Q.natDegree)≠0∨Q.coeff (max P.natDegree Q.natDegree)≠0:=by
 by_cases h:Q.natDegree<=P.natDegree
 ·left;rw[MD h,<- FB];have b:P≠0:=by intro b;rw[MD h,b,natDegree_zero] at a;exact (Nat.lt_irrefl _) a
  exact FL.mpr b
 ·right;have d:=le_of_lt (VS h);rw[EW d,<- FB];have c:Q≠0:=by intro c;rw[EW d,c,natDegree_zero] at a;exact (Nat.lt_irrefl _) a
  exact FL.mpr c
lemma Kg{P Q:o[X]}(e:Xw P Q)(f:0< max P.natDegree Q.natDegree)(b:Bool)(z:o):let d:=max P.natDegree Q.natDegree
 (Ez b d P).eval z≠0∨(Ez b d Q).eval z≠0:=by
 have c (w:o):P.eval w≠0∨Q.eval w≠0:=by have ⟨A,B,h⟩:=e;by_contra a;push Not at a;have g:=Xc (JQ w) h;simp[a.1,a.2] at g
 cases b
 ·exact c z
 ·by_cases h:z=0;·subst z;change (P.reflect _).eval 0≠0∨(Q.reflect _).eval 0≠0;rw[L5,L5];exact Q2 f
  ·change (P.reflect _).eval z≠0∨(Q.reflect _).eval z≠0;rw[Sg (AM _ _) h,Sg (Zh _ _) h];exact (c z⁻¹).imp (λi=>Zd i (Ye _ h))
    (λj=>Zd j (Ye _ h))
def B7(a b:o):W o:=if b=0 then (∞ : W o) else ((a/b:o):W o)
lemma Ro(P Q:o[X])(z:o):ZF P Q (W7 z)=B7 (P.eval z) (Q.eval z):=rfl
lemma Lf{P Q:o[X]}(e:0< max P.natDegree Q.natDegree):let d:=max P.natDegree Q.natDegree
 evalRat P Q none=B7 (P.coeff d) (Q.coeff d):=by
 dsimp only;by_cases h:Q.natDegree<P.natDegree;·rw[MD h.le,JE h];change (if Q.natDegree<P.natDegree then none else _)=_;simp[h,B7];rfl
 ·have c:P.natDegree<=Q.natDegree:=QZ h;have b:Q≠0:=by intro b;rw[EW c,b,Polynomial.natDegree_zero] at e;exact (Nat.lt_irrefl _) e
  have f:=FL.mpr b;rw[EW c,<- FB];rcases c.eq_or_lt with a | a;·change (if Q.natDegree<P.natDegree then none else _)=_;rw[<- a,<- FB];simp[B7,f];rfl
  ·rw[JE a];change (if Q.natDegree<P.natDegree then none else _)=_;simp[B7,h,ne_of_lt a,f];rfl
lemma T2{P Q:o[X]}(f:0< max P.natDegree Q.natDegree)(b:Bool)(z:o):let d:=max P.natDegree Q.natDegree
 ZF P Q ((chart b).symm z)= B7 ((Ez b d P).eval z) ((Ez b d Q).eval z):=by
 cases b
 ·exact rfl
 ·by_cases a:z=0;·subst z;change ZF P Q (invChart.symm (0:o))= B7 ((P.reflect _).eval 0) ((Q.reflect _).eval 0);rw[S2,L5,L5];exact Lf f
  ·change ZF P Q (invChart.symm z)= B7 ((P.reflect _).eval z) ((Q.reflect _).eval z);rw[Jv a,Ro,Sg (AM _ _) a,Sg (Zh _ _) a];have e:z^max P.natDegree Q.natDegree≠0:=Ye _ a;by_cases c:Q.eval z⁻¹=0;·simp[B7,c]
   ·simp[B7,Zd c e,c,mul_div_mul_right _ _ e]
lemma Mc(a b:o):B7 a b∈(chart NE).source↔b≠0:=by by_cases h:b=0<;>simp[chart,B7]
lemma M8{a b:o}(h:a≠0∨b≠0):B7 a b∈(chart true).source↔a≠0:=by
 by_cases c:b=0;·have d:=h.resolve_right (not_not_intro c);simp[chart,B7,c,d]
 ·simp[chart,B7,c]
lemma J6{a b:o}(h:b≠0):B7 a b=(chart NE).symm (a/b):=by simp[chart,B7,h]
lemma Kn{a b:o}(h:a≠0):B7 a b=(chart true).symm (b/a):=by
 by_cases c:b=0;·simp[chart,B7,c]
 ·have d:b/a≠0:=JK c h;simp[chart,B7,c,d]
lemma I1{P Q:o[X]}(j:Xw P Q)(i:0< max P.natDegree Q.natDegree){b c:Bool}{z:o}(f:ZF P Q ((chart b).symm z)∈(chart c).source):∃ g:o->o,Xd o g z∧(λw=>ZF P Q ((chart b).symm w)) =ᶠ[𝓝 z] (λw=>(chart c).symm (g w)):=by
 let d:=max P.natDegree Q.natDegree;let A:=Ez b d P;let B:=Ez b d Q;have e (w:o):ZF P Q ((chart b).symm w)=B7 (A.eval w) (B.eval w):=T2 i b w;rw[e] at f;cases c
 ·have a:B.eval z≠0:=(Mc _ _).mp f;refine ⟨λw=>A.eval w/B.eval w,(A.differentiable.analyticAt _).div (B.differentiable.analyticAt _) a,?_⟩;filter_upwards[B.continuous.continuousAt.eventually_ne a] with w h;exact (e w).trans (J6 h)
 ·have a:A.eval z≠0:=(M8 (Kg j i b z)).mp f;refine ⟨λw=>B.eval w/A.eval w,(B.differentiable.analyticAt _).div (A.differentiable.analyticAt _) a,?_⟩;filter_upwards[A.continuous.continuousAt.eventually_ne a] with w h;exact (e w).trans (Kn h)
lemma B2{P Q:o[X]}(d:Xw P Q)(j:0< max P.natDegree Q.natDegree):Xo (ZF P Q):=by
 apply Z4.mpr;intro w;have ⟨b,a⟩:=Ci w;have ⟨c,n⟩:=Ci (ZF P Q w);let e:=chart b;let E:=chart c;have f:ZF P Q ((chart b).symm (e w))∈(chart c).source:=by rwa[e.left_inv a]
 have ⟨g,l,k⟩:=I1 d j f;have h:=(E.symm.continuousAt (by simp[E])).comp l.continuousAt;have i:=h.congr k.symm;apply (i.comp (e.continuousAt a)).congr;filter_upwards[e.open_source.mem_nhds a] with z m;exact Xc (ZF P Q) (e.left_inv m)
lemma Ed{P Q:o[X]}(a:Xw P Q)(e:0< max P.natDegree Q.natDegree){b c:Bool}{z:o}(d:ZF P Q ((chart b).symm z)∈(chart c).source):Xd o ((chart c)∘ZF P Q∘(chart b).symm) z:=by
 have ⟨g,h,f⟩:=I1 a e d;apply h.congr;filter_upwards[f] with w i;change g w=(chart c) (ZF P Q ((chart b).symm w));rw[i,(chart c).right_inv (by simp)]
def Et(F:o->W o)(z:o):Prop:=X5 F z/\∀ b,F z∈(chart b).source→ Xd o (λw=>chart b (F w)) z
lemma Ph{g:o->o}{z:o}(a:Xd o g z):Et (W7∘g) z:=by
 refine ⟨BP.continuousAt.comp a.continuousAt,?_⟩;intro b c;cases b
 ·exact a
 ·have d:g z≠0:=by intro h;exact c (show (W7 (g z):W o)∈{W7 (0:o)} from by rw[h];exact Set.mem_singleton _)
  exact a.inv d
lemma Et.Wp{F:o->W o}{z:o}{P Q:o[X]}(a:Et F z)(h:Xw P Q)(i:0< max P.natDegree Q.natDegree):Et (ZF P Q∘F) z:=by
 refine ⟨(B2 h i).continuousAt.comp a.1,?_⟩;intro c r;have ⟨b,d⟩:=Ci (F z);let e:=chart b;let E:=chart c;have k:ZF P Q ((chart b).symm (e (F z)))∈(chart c).source:=by rwa[e.left_inv d]
 have ⟨g,n,m⟩:=I1 h i k;have p:=n.comp (f:=λw=>e (F w)) (a.2 b d);apply p.congr;have l:=(a.2 b d).continuousAt.tendsto;filter_upwards[l.eventually m,a.1.eventually_mem (e.open_source.mem_nhds d)]
  with w j q
 change g (e (F w))=E (ZF P Q (F w));rw[e.left_inv q] at j;rw[j,E.right_inv (by simp[E])]
lemma Im{F:o->W o}{z:o}{P Q:o[X]}(b:Et F z)(a:Xw P Q)(c:0< max P.natDegree Q.natDegree)(n:O):Et ((ZF P Q)^[n]∘F) z:=by
 induction n with
 | zero=>exact b
 | succ n d=>
  simpa only[Function.iterate_succ',Function.comp_assoc] using d.Wp a c
end
end Ad
end Wo
section Wi
open Set Function Polynomial Topology Ad
open scoped ENNReal
variable {P Q:ℂ[X]} {S:ℂ->ℂ} {V:Set ℂ}
lemma Uv{X:Type*}{F:X->X}(a:∀ y,(F ⁻¹' {y}).Finite)(n:O)(y:X):((F^[n]) ⁻¹' {y}).Finite:=by
 induction n with
 | zero=>simp
 | succ n b=>
  exact b.preimage' (λw _=>a w)
lemma Ef{X:Type*}{F:o->X}{a:o}(c:(F ⁻¹' {F a}).Finite):¬ ∀ᶠ z in 𝓝 a,F z=F a:=by
 intro h;let E:=F ⁻¹' {F a} \ {a};have b:NN E:=(c.subset Set.sdiff_subset).isClosed;have d:a∈Eᶜ :=by simp[E]
 have f:∀ᶠ z in 𝓝[≠] a,z≠a:=X0;have e:∀ᶠ k in 𝓝[≠] a,XH:=by
  filter_upwards[ZC h,ZC (b.isOpen_compl.mem_nhds d),f]
   with z g i j
  exact i ⟨g,j⟩
 exact (show (𝓝[≠] a:Ys o).NeBot from FE).ne (Filter.empty_mem_iff_bot.mp e)
lemma Mm(a:Xw P Q):Xw (P.map (t o)) (Q.map (t o)):=a.map (JR (t o))
lemma Mn(P:o[X]):(P.map (t o)).natDegree=P.natDegree:=Polynomial.natDegree_map_eq_of_injective
  (show Injective (t o) from Zt Xy) P
lemma Nc(P Q:o[X])(w:W o):ZF (P.map (t o)) (Q.map (t o)) (Zf (t o) w)= Zf (t o) (ZF P Q w):=by
 let c:=t o;have b:Injective c:=Zt Xy;induction w using BB with
 | infty=>
  change (if (Q.map c).natDegree<(P.map c).natDegree then none
   else if (P.map c).natDegree=(Q.map c).natDegree
   then Zr ((P.map c).leadingCoeff/(Q.map c).leadingCoeff) else Zr 0)= XJ c (if Q.natDegree<P.natDegree then none
   else if P.natDegree= Q.natDegree then Zr (P.leadingCoeff/Q.leadingCoeff)
   else Zr 0)
  rw[Mn,Mn,JF b,JF b]
  split_ifs<;>simp
 | coe z=>
  change (if (Q.map c).eval (c z)=0 then none
   else Zr ((P.map c).eval (c z)/(Q.map c).eval (c z)))= XJ c (if Q.eval z=0 then none else Zr (P.eval z/Q.eval z))
  rw[Z8,Z8]
  by_cases a:Q.eval z=0
  ·simp[a]
  ·rw[Zg ((WS c).mpr a),Zg a];simp
def As(P Q:o[X])(S:o->o)(n:O)(z:o):W o × W o:=((ZF P Q)^[n] (W7 z),(ZF (P.map (t o)) (Q.map (t o)))^[n] (W7 (S z)))
def Oz(P Q:o[X])(w:W o × W o):W o × W o:=(ZF P Q w.1,ZF (P.map (t o)) (Q.map (t o)) w.2)
def H9(w:W o × W o):W o × W o:=(Zf (t o) w.2,Zf (t o) w.1)
lemma Rh(P Q:o[X]):Zx H9 (Oz P Q):=by
 intro z;refine DM ?_ (Nc P Q z.1).symm;change Zf (t o)
  (ZF (P.map (t o)) (Q.map (t o)) z.2)= ZF P Q (Zf (t o) z.2)
 have a (A:o[X]):(A.map (t o)).map (t o)=A:=by ext n;simp
 rw[<- Nc,a,a]
lemma Qd(P Q:o[X])(S:o->o)(n:O):As P Q S (n+1)= Oz P Q∘As P Q S n:=by funext z;simp only[As,Oz,Y1,Function.iterate_succ_apply']
lemma Gj(e:Xw P Q)(f:0< max P.natDegree Q.natDegree)(l:Xu o S V):(∀ (n:O) (a:o),a∈V->X5 (As P Q S n) a)∧∀ w:W o × W o,∃ b c:Bool,w∈((chart b).prod (chart c)).source∧∀ n a,a∈V->As P Q S n a∈((chart b).prod (chart c)).source→ Xd o (λz=>(((chart b).prod (chart c)) (As P Q S n z)).1) a∧ Xd o (λz=>(((chart b).prod (chart c)) (As P Q S n z)).2) a∧¬ ∀ᶠ z in 𝓝 a,(((chart b).prod (chart c)) (As P Q S n z)).1=(((chart b).prod (chart c)) (As P Q S n a)).1:=by
 have h (n:O) (a:o):Et (λz=>(As P Q S n z).1) a:=Im (Ph Ya) e f n;have r:0< max (P.map (Xa o)).natDegree (Q.map (Xa o)).natDegree:=by simpa using f
 have i (n:O) (a:o) (d:a∈V):Et (λz=>(As P Q S n z).2) a:=Im (Ph (l _ d)) (Mm e) r n;refine ⟨λn a d=>(h n a).1.prodMk (i n a d).1,?_⟩;intro w;have ⟨b,p⟩:=Ci w.1;have ⟨c,q⟩:=Ci w.2;refine ⟨b,c,⟨p,q⟩,?_⟩;intro n a d m;have ⟨g,t⟩:=m;refine ⟨(h n a).2 b g,(i n a d).2 c t,?_⟩;let F:o->W o:=λz=>(As P Q S n z).1;have k:(F ⁻¹' {F a}).Finite:=by
  change (W7 ⁻¹' ((ZF P Q)^[n] ⁻¹' {F a})).Finite;exact QW Xh.injOn
   (Uv (A2 e f) n (F a))
 intro s;apply Ef k;have j:=(h n a).1.eventually_mem ((chart b).open_source.mem_nhds g);filter_upwards[s,j] with z u v;exact (chart b).injOn v g u
lemma Cs(d:Xw P Q)(h:0< max P.natDegree Q.natDegree)(g:Xu o S V):Bv V (As P Q S):=by
 have ⟨e,f⟩:=Gj d h g;refine ⟨e,λw=> ?_⟩;have ⟨b,c,i,a⟩:=f w;exact ⟨(chart b).prod (chart c),i,a⟩
lemma Mi(f:Xw P Q)(i:0< max P.natDegree Q.natDegree)(hV:X1 V)(g:Xu o S V)(x:Af (Ar V (As P Q S))):∃ (b d:Bool) (K:Set o) (c:o) (n:O) (G:o->o),X1 K/\0<n/\Xu o G K∧∃ (mO:K) (e:K->Af (Ar V (As P Q S))),(mO:o)=0/\IsOpenEmbedding e/\e mO=x/\∀ z:K,let y:=Af.center (Ar V (As P Q S)) (e z)
    y∈((chart b).prod (chart d)).source∧((chart b).prod (chart d)) y=(c+(z:o)^n,G z):=by
 obtain ⟨j,a,rfl⟩:=Af.Bu
  (Ar V (As P Q S)) x
 let Ψ:=As P Q S;have ⟨b,d,h,q⟩:=(Gj f i g).2 (Ψ j a);have ⟨K,c,n,G,p,s,m,mO,e,k,t,r,l⟩:=(Cs f i g).Rq hV Ψ j a
   ((chart b).prod (chart d)) h (q j a a.property h)
 exact ⟨b,d,K,c,n,G,p,s,m,mO,e,k,t,r,l⟩
def Bf(V:Set o)(P Q:o[X])(S:o->o):Af (Ar V (As P Q S))→ Af (Ar V (As P Q S)):=Af.advance (Ar V (As P Q S)) (Oz P Q)
  (λn=>Xc (λg:o->W o × W o=>λz:V=>g z)
   (Qd P Q S n))
lemma Gm:Xo (Bf V P Q S):=Af.Vc _ _ _
lemma Dj:IC
  (λx=>(Af.center (Ar V (As P Q S)) x).1)
  (Bf V P Q S) (ZF P Q):=λ_=>rfl
lemma Pq(b:Xw P Q)(c:0< max P.natDegree Q.natDegree)(hV:X1 V)(d:Xu o S V)(w:Af (Ar V (As P Q S))):((Bf V P Q S) ⁻¹' {w}).Finite:=by
 have a:=Cs b c d;have e:0< max (P.map (t o)).natDegree (Q.map (t o)).natDegree:=by simpa using c
 exact Af.Uu _
  (R2 b (Mm b) c e) _
  (a.Lo (As P Q S))
  (λ_ _=>a.Su hV (As P Q S)) w
  (a.V4 hV (As P Q S) w)
lemma Kt{γ:Z->o}(n:Xw P Q)(v:0< max P.natDegree Q.natDegree)(w:ZE γ)(c:MJ (ZF P Q) (W7 '' Yy γ) (W7 '' Yy γ))(hV:X1 V)(a:Yy γ⊆V)(g:Xu o S V)(i:∀ z∈Yy γ,S z=Xa o z)(t:Z):let x:V:=⟨γ t,a (Y3 t)⟩
 let y:V:=⟨P.eval (γ t)/Q.eval (γ t),a (E9 c _ (Y3 t)).2⟩
 Bf V P Q S
  (Af.stage (Ar V (As P Q S)) 0 x)= Af.stage (Ar V (As P Q S)) 0 y:=by
 let p:=γ t;let F:o->o:=λz=>P.eval z/Q.eval z;let x:V:=⟨p,a (Y3 t)⟩;let y:V:=⟨F p,a (E9 c _ (Y3 t)).2⟩;change Bf V P Q S
  (Af.stage (Ar V (As P Q S)) 0 x)= Af.stage (Ar V (As P Q S)) 0 y
 apply (Qg hV (As P Q S) 1 0 x y).mpr;have b:=(E9 c _ (Y3 t)).1;have r:(Q.map (Xa o)).eval (S p)≠0:=by rw[i _ (Y3 t),Z8];exact (WS (Xa o)).mpr b
 have f:=Q.continuous.continuousAt.eventually_ne b;have m:∀ᶠ z in 𝓝 p,(Q.map (Xa o)).eval (S z)≠0:=((Q.map (Xa o)).continuous.continuousAt.comp (g _ x.property).continuousAt).eventually_ne r;have s:=Os w c (g.mono a) i t;have j:As P Q S 1 =ᶠ[𝓝 p] As P Q S 0∘F:=by
  filter_upwards[f,m,s] with z d e u;change ((if Q.eval z=0 then none else Zr (P.eval z/Q.eval z)),(if (Q.map (Xa o)).eval (S z)=0 then none
    else Zr ((P.map (Xa o)).eval (S z)/(Q.map (Xa o)).eval (S z))))=(Zr (F z),Zr (S (F z)))
  rw[Zg d,Zg e,show S (F z)=(P.map (Xa o)).eval (S z)/(Q.map (Xa o)).eval (S z) from u]
 have l:Xd o F p:=(P.differentiable.analyticAt _).div (Q.differentiable.analyticAt _) b;have k:¬ ∀ᶠ z in 𝓝 p,F z=F p:=by
  intro h;let D:o->W o:=ZF P Q∘W7;have q:(D ⁻¹' {D p}).Finite:=by change (W7 ⁻¹' (ZF P Q ⁻¹' {D p})).Finite;exact QW Xh.injOn (A2 n v (D p))
  apply Ef q;filter_upwards[h,f] with z d e;change (if Q.eval z=0 then none else Zr (F z))=(if Q.eval p=0 then none else Zr (F p));rw[Zg e,Zg b,d]
 refine ⟨j.eq_of_nhds,?_⟩;rw[CF j,<- Yh,Eh l k]
end Wi
section Us
open Set Function Topology Polynomial Ad
lemma E0{f L:o->o}{a:o}{n:O}(g:Xd o f a)(b:0<n)(e:∀ᶠ z in 𝓝 a,X5 L z)(c:(λz=>L z^n) =ᶠ[𝓝 a] f):Xd o L a:=by
 by_cases j:L a=0
 ·rcases g.eventually_eq_zero_or_eventually_ne_zero with d | d;·apply (Xx:Xd o (λ_:o=>(0:o)) a).congr;filter_upwards[c,d] with z h q;exact ((pow_eq_zero_iff b.ne').mp (h.trans q)).symm
  ·apply Z9
    _ e.self_of_nhds
   filter_upwards[ZC e,ZC g.eventually_analyticAt,ZC (BX c),d] with z l k i m
   have h:L z≠0:=by intro p;exact m ((EventuallyEq.eq_of_nhds i).symm.trans (by simp[p,ED b.ne']))
   exact (Kz k l h b i).differentiableAt
 ·exact Kz g e.self_of_nhds j b c
lemma Ad.H4{b c:Bool}{z:o}(a:(chart b).symm z∈(chart c).source):Xd o ((chart c)∘(chart b).symm) z:=by
 cases b<;>cases c
 ·exact Ya
 ·have d:z≠0:=by intro h;subst z;exact a (by rfl)
  exact Ya.inv d
 ·have d:z≠0:=by intro h;subst z;change invChart.symm (0:o)∈affineChart.source at a;rw[S2] at a;exact a rfl
  change Xd o ((affineChart:ZD (W o) o)∘invChart.symm) z;rw[Q6];exact Ya.inv d
 ·exact Ya.congr (Zn λw↦
   ((chart true).right_inv (by simp:w∈(chart true).target)).symm)
lemma Ny{E X:Type*}[Xb E][Xb X]{K:Set E}(c:X1 K)(mO:K){a:K->X}(h:IsOpenEmbedding a):∃ e:ZD X E,e.target=K/\a mO∈e.source∧∀ z:K,e.symm (z:E)=a z:=by
 let:DY K:=⟨mO⟩;let b:=h.toOpenPartialHomeomorph a;let d:=c.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (X8:K->E);let e:=b.symm.trans d;have g:e.target=K:=by rw[show e=b.symm.trans d from rfl,OpenPartialHomeomorph.trans_target];have i:b.symm.target=univ:=h.toOpenPartialHomeomorph_source a;have j:=c.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_target _;rw[i,preimage_univ,inter_univ,j];exact Subtype.range_coe
 have f (z:K):e.symm (z:E)=a z:=by change b (d.symm (z:E))=a z;rw[c.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv (X8:K->E)];rfl
 refine ⟨e,g,?_,f⟩;rw[<- f mO];exact e.map_target (g.symm▸mO.property)
lemma Lc{X:Type*}[Xb X]{π:X->W o}{A:X->X}{F:W o->W o}(t:Xo A)(r:IC π A F)(a b:ZD X o){d h:Bool}{e i:o}{m n:O}(D:0<n)(q:∀ w∈a.target,π (a.symm w)∈(chart d).source∧ chart d (π (a.symm w))=e+w^m)(E:∀ w∈b.target,chart h (π (b.symm w))=i+w^n){z:o}(p:z∈a.target)(B:A (a.symm z)∈b.source)(u:Xd o (chart h∘F∘(chart d).symm) (e+z^m)):Xd o (b∘A∘a.symm) z:=by
 let L:o->o:=b∘A∘a.symm;let g:o->o:=chart h∘F∘(chart d).symm;have C:Xd o (λw=>g (e+w^m)-i) z:=(u.comp (f:=λw:o=>e+w^m) (Xx.add (Ya.pow m))).sub
   Xx
 have k (w:o) (c:w∈a.target):X5 (A∘a.symm) w:=t.continuousAt.comp (a.symm.continuousAt c);have l:∀ᶠ w in 𝓝 z,w∈a.target/\A (a.symm w)∈b.source:=KL (a.open_target.mem_nhds p)
   ((k z p).eventually_mem (b.open_source.mem_nhds B))
 have v:∀ᶠ w in 𝓝 z,X5 L w:=by filter_upwards[l] with w c;have s:X5 ((b:X->o)∘(A∘a.symm)) w:=LF (b.continuousAt (x:=A (a.symm w)) c.2) (k w c.1);exact s
 apply E0 C D v;filter_upwards[l] with w c;have y:(chart d).symm (e+w^m)=π (a.symm w):=by rw[<- (q w c.1).2,(chart d).left_inv (q w c.1).1]
 have j:=E (L w) (b.map_source c.2);change chart h (π (b.symm (b (A (a.symm w)))))=i+L w^n at j;rw[b.left_inv c.2,r] at j;change L w^n=chart h (F ((chart d).symm (e+w^m)))-i;rw[y];exact eq_sub_of_add_eq' j.symm
lemma Af.Q3{D Y:Type*}[Xb D]{Φ:O->D->Y}{T:Y->Y}(b:∀ n,Φ (n+1)=T∘ Φ n)(n k:O)(a:D):(Af.advance Φ T b)^[n] (Af.stage Φ k a)= Af.stage Φ (k+n) a:=by
 induction n with
 | zero=>rfl
 | succ n c=>
  rw[Function.iterate_succ_apply',c,Af.To]
  rfl
lemma Pr{V:Set o}{P Q:o[X]}{S:o->o}{γ:Z->o}(i:Xw P Q)(l:0< max P.natDegree Q.natDegree)(p:ZE γ)(d:MJ (ZF P Q) (W7 '' Yy γ) (W7 '' Yy γ))(hV:X1 V)(f:HC V)(c:Yy γ⊆V)(j:Xu o S V)(k:∀ z∈Yy γ,S z=t o z):Yn (Af (Ar V (As P Q S))):=by
 let:Yn V:=isConnected_iff_connectedSpace.mp f;apply Af.Nb;intro n;let Φ:=Ar V (As P Q S);let A:=Bf V P Q S;let a:V:=⟨γ 0,c (Y3 0)⟩;let b:V:=⟨P.eval (γ 0)/Q.eval (γ 0),c (E9 d _ (Y3 0)).2⟩;have m:Af.stage Φ 1 a=Af.stage Φ 0 b:=by have h:=Kt i l p d hV c j k 0;change Bf V P Q S (Af.stage Φ 0 a)= Af.stage Φ 0 b at h;exact h
 have e:A^[n] (Af.stage Φ 1 a)=Af.stage Φ (n+1) a:=by unfold A Bf;simpa[Nat.add_comm] using Af.Q3 _ n 1 a
 have g:A^[n] (Af.stage Φ 0 b)=Af.stage Φ n b:=by unfold A Bf;simpa using Af.Q3 _ n 0 b
 exact ⟨_,⟨⟨b,rfl⟩,⟨a,e.symm.trans ((Xc (A^[n]) m).trans g)⟩⟩⟩
end Us
section Ut
open Set Function Filter Topology Polynomial Ad
open scoped Manifold ContDiff
variable {V:Set ℂ} {P Q:ℂ[X]} {S:ℂ->ℂ}
abbrev At(V:Set o)(P Q:o[X])(S:o->o):=Af (Ar V (As P Q S))
abbrev An(V:Set o)(P Q:o[X])(S:o->o):At V P Q S->W o × W o:=Af.center (Ar V (As P Q S))
lemma Ee(a:Xw P Q)(c:0< max P.natDegree Q.natDegree)(b:Xu o S V):Xo (An V P Q S):=Af.continuous_center _
  ((Cs a c b).Lo _)
structure Fa (V:Set o) (P Q:o[X]) (S:o->o)
 (x:At V P Q S) where
 coord:ZD (At V P Q S) o
 first:Bool
 second:Bool
 offset:o
 exponent:O
 branch:o->o
 mem_source:x∈coord.source
 exponent_pos:0<exponent
 ab6:Xu o branch coord.target
 formula (z:o) (hz:z∈coord.target):let w:=An V P Q S (coord.symm z)
  w∈((chart first).prod (chart second)).source∧((chart first).prod (chart second)) w=(offset+z^exponent,branch z)
lemma Fa.Fh{x:At V P Q S}(d:Fa V P Q S x)(z:o)(a:z∈d.coord.target):(An V P Q S (d.coord.symm z)).1∈(chart d.first).source∧ chart d.first (An V P Q S (d.coord.symm z)).1= d.offset+z^d.exponent:=⟨(d.formula z a).1.1,(Xc CN (d.formula z a).2)⟩
lemma Fa.second_formula{x:At V P Q S}(d:Fa V P Q S x)(z:o)(a:z∈d.coord.target):(An V P Q S (d.coord.symm z)).2∈(chart d.second).source∧ chart d.second (An V P Q S (d.coord.symm z)).2=d.branch z:=⟨(d.formula z a).1.2,(Xc GH (d.formula z a).2)⟩
lemma Fa.Rd{x:At V P Q S}(d:Fa V P Q S x){y:At V P Q S}(hy:y∈d.coord.source):(An V P Q S y).1∈(chart d.first).source:=by
 simpa only[d.coord.left_inv hy] using
  (d.Fh (d.coord y) (d.coord.map_source hy)).1
def Dd(g:Xw P Q)(p:0< max P.natDegree Q.natDegree)(hV:X1 V)(k:Xu o S V)(x:At V P Q S):Fa V P Q S x:=by
 have r:DY (Fa V P Q S x):=by have ⟨d,f,K,c,n,G,j,s,h,v,w,_,u,q,m⟩:=Mi g p hV k x;have ⟨e,a,l,i⟩:=Ny j v u;refine ⟨⟨e,d,f,c,n,G,q▸l,s,a▸h,?_⟩⟩;intro z t;have b:z∈K:=a▸t;rw[i ⟨z,b⟩];exact m ⟨z,b⟩
 exact Classical.choice r
abbrev A5(a:Xw P Q)(c:0< max P.natDegree Q.natDegree)(hV:X1 V)(b:Xu o S V):Xf o (At V P Q S) where
 atlas:=range (λx=>(Dd a c hV b x).coord)
 chartAt x:=(Dd a c hV b x).coord
 mem_chart_source x:=(Dd a c hV b x).mem_source
 chart_mem_atlas x:=Xq x
lemma Jl{X:Type*}[Xb X][Xf o X](h:∀ e e':ZD X o,e∈atlas o X->e'∈atlas o X→∀ z∈(e.symm.trans e').source,Xd o (e'∘e.symm) z):Xr L ω X:=by
 apply TX;intro e e' a b;simpa only[DU,modelWithCornersSelf_coe_symm,id_comp,comp_id,preimage_id,range_id,inter_univ,Yx] using
  (show ContDiffOn o ω (e'∘e.symm) (e.symm.trans e').source from
   λz c=>(h e e' a b z c).contDiffAt.contDiffWithinAt)
lemma Qc(c:Xw P Q)(e:0< max P.natDegree Q.natDegree)(hV:X1 V)(d:Xu o S V):letI:=A5 c e hV d
 Xr L ω (At V P Q S):=by
 let:=A5 c e hV d;apply Jl;rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z a;let b:=Dd c e hV d x;let f:=Dd c e hV d y;have ⟨a,g⟩:=a;apply Lc (π:=λw=>(An V P Q S w).1)
  (A:=id) (F:=id) AL
  (λ_=>rfl) b.coord f.coord f.exponent_pos b.Fh
  (λw h=>(f.Fh w h).2) a g
 apply Ad.H4;rw[<- (b.Fh z a).2,(chart b.first).left_inv (b.Fh z a).1];exact f.Rd g
lemma De{X Y:Type*}[Xb X][Xb Y][Xf o X][Xf o Y]{f:X->Y}{x:X}(a:X5 f x)(h:Xd o (ZJ o (f x)∘f∘(ZJ o x).symm) (ZJ o x x)):Zq L L ω f x:=by
 refine NB.mpr ⟨a,?_⟩;simpa only[OG,JL,DU,modelWithCornersSelf_coe_symm,id_comp,comp_id] using h.contDiffAt.contDiffWithinAt
lemma G0(c:Xw P Q)(d:0< max P.natDegree Q.natDegree)(hV:X1 V)(e:Xu o S V):letI:=A5 c d hV e
 Yl L L ω (Bf V P Q S):=by
 let:=A5 c d hV e;intro x;let A:=Bf V P Q S;let a:=Dd c d hV e x;let b:=Dd c d hV e (A x);apply De Gm.continuousAt;have f:=a.coord.map_source a.mem_source;apply Lc Gm
  Dj a.coord b.coord b.exponent_pos a.Fh
  (λw g=>(b.Fh w g).2) f
 ·rw[a.coord.left_inv a.mem_source];exact b.mem_source
 ·rw[<- (a.Fh _ f).2];apply Ad.Ed c d;rw[(chart a.first).left_inv (a.Fh _ f).1,a.coord.left_inv a.mem_source];exact b.Rd b.mem_source
def Ad.Hq(w:W o):Bool:=(Ci w).choose
lemma Ad.Dv(w:W o):w∈(chart (Hq w)).source:=(Ci w).choose_spec
abbrev Ad.chartedSpace:Xf o (W8 o) where
 atlas:=range chart
 chartAt w:=chart (Hq w)
 mem_chart_source:=Dv
 chart_mem_atlas w:=Xq (Hq w)
local instance:Xf o (W o):=Ad.chartedSpace
lemma Ad.isManifold:Xr L ω (W o):=by apply Jl;rintro _ _ ⟨b,rfl⟩ ⟨c,rfl⟩ z a;exact H4 a.2
lemma Ad.Bt(a:Xw P Q)(b:0< max P.natDegree Q.natDegree):Yl L L ω (ZF P Q):=by
 intro x;apply De (Ad.B2 a b).continuousAt;change Xd o
  (chart (Hq (ZF P Q x))∘ZF P Q∘(chart (Hq x)).symm)
  (chart (Hq x) x)
 apply Ed a b;rw[(chart (Hq x)).left_inv (Dv x)];exact Dv _
lemma Fo{f:o->W o}{g:o->o}{b c:Bool}{z:o}(j:Xd o g z)(i:f z∈(chart c).source)(e:∀ᶠ w in 𝓝 z,f w∈(chart b).source/\chart b (f w)=g w):Xd o (λw=>chart c (f w)) z:=by
 have h:=e.self_of_nhds;have d (w:o) (a:f w∈(chart b).source/\chart b (f w)=g w):(chart b).symm (g w)=f w:=by rw[<- a.2,(chart b).left_inv a.1]
 have k:=H4 (by rw[d z h];exact i);apply (k.comp j).congr;filter_upwards[e] with w a;change chart c ((chart b).symm (g w))=chart c (f w);rw[d w a]
lemma G1(a:Xw P Q)(e:0< max P.natDegree Q.natDegree)(hV:X1 V)(c:Xu o S V):letI:=A5 a e hV c
 Yl L L ω (λw=>(An V P Q S w).1):=by
 let:=A5 a e hV c;intro x;let d:=Dd a e hV c x;let π:=λw=>(An V P Q S w).1;apply De (Ee a e c).fst.continuousAt;change Xd o (λz=>chart (Hq (π x)) (π (d.coord.symm z))) (d.coord x);have f:=d.coord.map_source d.mem_source;apply Fo (b:=d.first)
  (g:=λz=>d.offset+z^d.exponent) (Xx.add (Ya.pow _))
 ·rw[d.coord.left_inv d.mem_source];exact Dv _
 ·filter_upwards[d.coord.open_target.mem_nhds f] with z h;exact d.Fh z h
lemma Gs(a:Xw P Q)(e:0< max P.natDegree Q.natDegree)(hV:X1 V)(c:Xu o S V):letI:=A5 a e hV c
 Yl L L ω (λw=>(An V P Q S w).2):=by
 let:=A5 a e hV c;intro x;let d:=Dd a e hV c x;let π:=λw=>(An V P Q S w).2;apply De (Ee a e c).snd.continuousAt;change Xd o (λz=>chart (Hq (π x)) (π (d.coord.symm z))) (d.coord x);have f:=d.coord.map_source d.mem_source;apply Fo (b:=d.second) (d.ab6 _ f);·rw[d.coord.left_inv d.mem_source];exact Dv _
 ·filter_upwards[d.coord.open_target.mem_nhds f] with z g;exact d.second_formula z g
end Ut
section Uc
open Set Function Filter Topology Polynomial Ad
open scoped Manifold ContDiff
lemma Hj{γ:Z->o}(h:ZE γ):∃ (U:Set o) (S:o->o) (r:U ≃ₜ U),X1 U/\HC U∧ Yy γ⊆U/\Xu o S U∧(∀ z∈Yy γ,S z=Xa o z)∧(∀ z:U,(r z:o)=Xa o (S z))/\ZG r:=by
 have ⟨V,S,hV,p,f,b⟩:=P3 h;let R:o->o:=λz=>Xa o (S z);let E:Set o:={z | R (R z)=z};let O:=V∩IK E;let W:=O∩R ⁻¹' O;have c (z:o) (a:z∈V):X5 R z:=IY.continuousAt.comp (f z a).continuousAt;have i (z:o) (a:z∈Yy γ):R z=z:=by change Xa o (S z)=z;rw[b z a,Xy]
 have j:X1 O:=hV.inter DT;have q:Yy γ⊆O:=by
  rintro _ ⟨t,rfl⟩;exact ⟨p (Xq t),TH.mpr
   (Nm h (f.mono p) b t)⟩
 have v:=Yz.mpr λz a↦
  NG (j.mem_nhds a.1) ((c z a.1.1) (j.mem_nhds a.2))
 have s:Yy γ⊆W:=λz a↦
  ⟨q a,show R z∈O by rw[i z a];exact q a⟩
 have d (z:o) (a:z∈W):R (R z)=z:=show z∈E from BS a.1.2;have u:MapsTo R W W:=by intro z a;exact ⟨a.2,show R (R z)∈O by rw[d z a];exact a.1⟩
 let U:=connectedComponentIn W (γ 0);have m:=s (Xq 0);have l:U⊆V:=λ_ a=>(JI W (γ 0) a).1.1;have e:MapsTo R U U:=by have g:Xg R W:=λz a=>(c z a.1.1).continuousWithinAt;intro z a;have n:=g.image_connectedComponentIn_subset m (DG R a);rw[i _ (Xq 0)] at n;exact connectedComponentIn_mono (γ 0) (mapsTo_iff_image_subset.mp u) n
 have k:Xo (λz:U=>(⟨R z,e z.property⟩:U)):=by have g:Xg R U:=λz a=>(c z (l a)).continuousWithinAt;exact (continuousOn_iff_continuous_domRestrict.mp g).subtype_mk _
 let r:U ≃ₜ U:=
  {toFun:=λz=>⟨R z,e z.property⟩
   invFun:=λz=>⟨R z,e z.property⟩
   left_inv:=λz=>Xl (d z (JI W (γ 0) z.property))
   right_inv:=λz=>Xl (d z (JI W (γ 0) z.property))
   continuous_toFun:=k
   continuous_invFun:=k }
 have w:=isConnected_range (DS.mp h.1.continuousOn);exact ⟨U,S,r,v.connectedComponentIn,isConnected_connectedComponentIn_iff.mpr m,w.isPreconnected.subset_connectedComponentIn (Xq 0) s,f.mono l,b,λ_=>rfl,r.left_inv⟩
variable {D Y:Type*} [Xb D]
def Af.M3(Φ:O->D->Y)(T:Y->Y)(r:D ≃ₜ D)(h:∀ n,Semiconj (Φ n) r T)(x:Af Φ):Af Φ:=⟨(T (center Φ x),Xj T x.val.2),by obtain ⟨n,a,rfl⟩:=Bu Φ x;refine ⟨n,r a,DM (h n a) ?_⟩;change Xj (Φ n) (𝓝 (r a))=Xj T (Xj (Φ n) (𝓝 a));rw[<- r.map_nhds_eq,Yh,Yh,(h n).comp_eq]⟩
lemma Af.Ev(Φ:O->D->Y)(T:Y->Y)(r:D ≃ₜ D)(h:∀ n,Semiconj (Φ n) r T)(n:O)(a:D):M3 Φ T r h (stage Φ n a)=stage Φ n (r a):=by
 apply Xl;refine DM (h n a).symm ?_;change Xj T (Xj (Φ n) (𝓝 a))=Xj (Φ n) (𝓝 (r a));rw[<- r.map_nhds_eq,Yh,Yh,(h n).comp_eq]
lemma Af.Ql(Φ:O->D->Y)(T:Y->Y)(r:D ≃ₜ D)(h:∀ n,Semiconj (Φ n) r T):Xo (M3 Φ T r h):=by
 apply (continuous_iff Φ).mpr;intro n;simpa only[FQ,Ev] using
  (Gn Φ n).comp r.continuous
variable {V:Set ℂ} {P Q:ℂ[X]} {S:ℂ->ℂ}
variable (r:V ≃ₜ V) (hr:∀ z:V,(r z:ℂ)=Xa ℂ (S z)) (jU:Involutive r)
include hr jU in
lemma Nn(n:O):Semiconj (Ar V (As P Q S) n) r H9:=by
 intro a;change As P Q S n (r a)=H9 (As P Q S n a);induction n with
 | zero=>
  have h:=hr (r a)
  rw[jU a] at h
  have b:S (r a)=t o a:=by simpa using (Xc (t o) h).symm
  exact DM (Xc W7 (hr a)) (Xc W7 b)
 | succ n c=>
  rw[Qd,comp_apply,comp_apply,c,Rh]
def Bo(P Q:o[X])(r:V ≃ₜ V)(hr:∀ z:V,(r z:o)=t o (S z))(jU:ZG r):At V P Q S->At V P Q S:=Af.M3 _ H9 r
  (Nn r hr jU)
lemma E1:Xo (Bo P Q r hr jU):=Af.Ql _ _ _ _
lemma E4:ZG (Bo P Q r hr jU):=by intro x;obtain ⟨n,a,rfl⟩:=Af.Bu _ x;rw[Bo,Af.Ev,Af.Ev,jU]
lemma Pe:Zx (Bo P Q r hr jU) (Bf V P Q S):=by intro x;obtain ⟨n,a,rfl⟩:=Af.Bu _ x;simp only[Bo,Bf,Af.To,Af.Ev]
lemma Ew{γ:Z->o}(c:Yy γ⊆V)(b:∀ z∈Yy γ,S z=Xa o z)(t:Z):let a:V:=⟨γ t,c (Xq t)⟩
 let x:=Af.stage (Ar V (As P Q S)) 0 a
 Bo P Q r hr jU x=x:=by
 dsimp only;rw[Bo,Af.Ev];congr 1;apply Xl;rw[hr];rw[b _ (Xq t),Xy]
lemma Ad.Wb(b:Bool)(w:W o):chart b (Zf (t o) w)=t o (chart b w):=by
 cases b
 ·induction w using BB with
  | infty=>change (0:o)=t o 0;simp
  | coe z=>rfl
 ·induction w using BB with
  | infty=>change (0:o)=t o 0;simp
  | coe z=>exact (map_inv₀ (t o) z).symm
lemma Ad.Nq(b:Bool)(w:W o):Zf (t o) w∈(chart b).source↔w∈(chart b).source:=by
 cases b
 ·induction w using BB with
  | infty=>rfl
  | coe z=>
   change ((t o z:o):W o)≠W9↔(z:W o)≠W9
   simp
 ·induction w using BB with
  | infty=>rfl
  | coe z=>
   change ((t o z:o):W o)≠((0:o):W o)↔(z:W o)≠((0:o):W o)
   simp
lemma Hg(g:Xw P Q)(i:0< max P.natDegree Q.natDegree)(hV:X1 V)(h:Xu o S V)(x:At V P Q S):letI:=A5 g i hV h
 let R:=Bo P Q r hr jU
 Xd o ((Xa o)∘ZJ o (R x)∘R∘(ZJ o x).symm)
  (ZJ o x x):=by
 let R:=Bo P Q r hr jU;let a:=Dd g i hV h x;let c:=Dd g i hV h (R x);let z:=a.coord x;let L:o->o:=(Xa o)∘c.coord∘R∘a.coord.symm;let f:o->W o:=λw=>(An V P Q S (a.coord.symm w)).2;have e:=a.coord.map_source a.mem_source;have u:=a.coord.left_inv a.mem_source;have l (w:o) (d:w∈a.coord.target):X5 (R∘a.coord.symm) w:=(E1 (P:=P) (Q:=Q) r hr jU).continuousAt.comp
   (a.coord.symm.continuousAt d)
 have k:R (a.coord.symm z)∈c.coord.source:=u.symm▸c.mem_source;have j:∀ᶠ w in 𝓝 z,w∈a.coord.target/\R (a.coord.symm w)∈c.coord.source:=(a.coord.open_target.eventually_mem e).and
   ((l z e).eventually_mem (c.coord.open_source.mem_nhds k))
 have t:∀ᶠ w in 𝓝 z,X5 L w:=by filter_upwards[j] with w d;have p:X5 ((c.coord:At V P Q S->o)∘(R∘a.coord.symm)) w:=LF (c.coord.continuousAt (x:=R (a.coord.symm w)) d.2) (l w d.1);exact IY.continuousAt.comp p
 have s (w:o):(An V P Q S (R (a.coord.symm w))).1= Zf (Xa o) (f w):=rfl;have q:Xd o (λw=>chart c.first (f w)) z:=by
  apply Fo (b:=a.second) (a.ab6 _ e);·apply (Ad.Nq _ _).mp;exact c.Rd k
  ·filter_upwards[a.coord.open_target.mem_nhds e] with w d;exact a.second_formula w d
 apply E0 (q.sub Xx) c.exponent_pos t;filter_upwards[j] with w d;have m:=(c.Fh (c.coord (R (a.coord.symm w))) (c.coord.map_source d.2)).2;rw[c.coord.left_inv d.2,s w,Ad.Wb] at m;have n:=Xc (Xa o) m;rw[Xy,map_add,QN] at n;exact eq_sub_of_add_eq' n.symm
end Uc
section Vl
open Set Function Filter Topology Polynomial
variable {V:Set ℂ} {P Q:ℂ[X]} {S:ℂ->ℂ} {γ:ℝ->ℂ}
def B4(P Q:o[X])(S:o->o)(a:range γ⊆V)(t:Z):At V P Q S:=Af.stage (Ar V (As P Q S)) 0
  ⟨γ t,a (Xq _)⟩
lemma Fz(b:Xo γ)(a:range γ⊆V):Xo (B4 P Q S a):=(Af.Gn _ 0).comp (b.subtype_mk _)
lemma Gp(b:Periodic γ 1)(a:range γ⊆V):Periodic (B4 P Q S a) 1:=by intro t;exact Xc (Af.stage _ 0) (Xl (b t))
lemma H8(e:InjOn γ (Ico 0 1))(a:range γ⊆V):InjOn (B4 P Q S a) (Ico 0 1):=by
 intro t c u d b;exact e c d (Xh
  (Xc (λx=>(An V P Q S x).1) b))
lemma Hl(b:ZE γ)(a:range γ⊆V):IsCompact (range (B4 P Q S a)):=(Gp b.2.1 a).compact_of_continuous AW
  (Fz (DS.mp b.1.continuousOn) a)
lemma Du(l:Xw P Q)(p:0< max P.natDegree Q.natDegree)(v:ZE γ)(c:BijOn (ZF P Q) (W7 '' range γ) (W7 '' range γ))(hV:X1 V)(n:Xu o S V)(d:range γ⊆V)(m:∀ z∈range γ,S z=Xa o z):let C:=range (B4 P Q S d)
 BijOn (Bf V P Q S) C C:=by
 let g:=B4 P Q S d;let A:=Bf V P Q S;let π:=λx=>(An V P Q S x).1;let C:=range g;let D:=W7 '' range γ;have a:BijOn π C D:=by
  refine ⟨?_,?_,?_⟩;·rintro _ ⟨t,rfl⟩;exact ⟨γ t,Xq t,rfl⟩
  ·rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ h;have e:=Xh h;exact Xc (Af.stage _ 0) (Xl e)
  ·rintro _ ⟨_,⟨t,rfl⟩,rfl⟩;exact ⟨g t,Xq t,rfl⟩
 have i:MapsTo A C C:=by
  rintro _ ⟨t,rfl⟩;have ⟨u,h⟩:=(E9 c.mapsTo _ (Xq t)).2;exact ⟨u,(Xc (Af.stage _ 0) (Xl h)).trans
   (Kt l p v c.mapsTo hV d n m t).symm⟩
 have f:Semiconj π A (ZF P Q):=Dj;refine ⟨i,λx b y k e=>a.injOn b k
  (c.injOn (a.mapsTo b) (a.mapsTo k) ((f x).symm.trans
   ((Xc π e).trans (f y)))),?_⟩
 intro x b;have ⟨z,r,s⟩:=c.surjOn (a.mapsTo b);have ⟨w,j,q⟩:=a.surjOn r;exact ⟨w,j,a.injOn (i j) b ((f w).trans (q▸s))⟩
lemma Ix(hV:X1 V)(d:range γ⊆V)(t:Z):∃ b:o->At V P Q S,b (γ t)=B4 P Q S d t/\X5 b (γ t)∧∀ᶠ z in 𝓝 (γ t),(An V P Q S (b z)).1=W7 z:=by
 let Φ:=Ar V (As P Q S);let a:V:=⟨γ t,d (Xq t)⟩;let f:=Af.stage Φ 0;let b:o->At V P Q S:=Subtype.val.extend f (λ_=>f a);have c (z:V):b z=f z:=RD.extend_apply f _ z;refine ⟨b,c a,?_,?_⟩;·apply (hV.isOpenEmbedding_subtypeVal.continuousAt_iff (x:=a)).mp;have g:b∘X8=f:=funext c;rw[g];exact (Af.Gn Φ 0).continuousAt
 ·filter_upwards[hV.mem_nhds a.property] with z e;rw[show b z=f ⟨z,e⟩ from c ⟨z,e⟩];rfl
end Vl
section Wn
open Asymptotics Bornology Filter Function Metric Polynomial Set Topology
lemma Gt{n:ℕ}{f:o->o}(a:EG o f)(b:f =O[cobounded o] (· ^ n)):∃ p:Xp o,p.natDegree<=n/\f=p.eval:=by
 induction n generalizing f with
 | zero=>
  have d:f =O[PK o] (1:o->Z):=by rw[<- BK];refine b.trans<|isBigO_of_le _ λ_=> ?_;simp
  obtain ⟨c,rfl⟩:=a.exists_eq_const_of_bounded
   (a.continuous.isBounded_range_iff_isBigO.mpr d)
  exact ⟨C c,by simp,by ext;simp⟩
 | succ n i=>
  have h:(f · - f 0) =O[cobounded o] (· ^ (n+1)):=by refine b.sub<|(isBigO_const_one o (f 0) _).trans ?_;simpa using isBigO_pow_pow_cobounded_of_le (R:=o) (Nat.zero_le (n+1))
  have j:YH f 0 =O[cobounded o] (· ^ n):=by
   refine ((isBigO_refl (·⁻¹) _).mul h).congr' ?_ ?_;all_goals
    filter_upwards[eventually_ne_cobounded (0:o)]
    grind [dslope_of_ne,slope_def_field]
  have e:=differentiableOn_univ.mp
   ((MT (VB:(univ:Set o)∈𝓝 0)).mpr a.differentiableOn)
  have ⟨q,g,k⟩:=i e j
  refine ⟨X*q+C (f 0),?_,?_⟩
  ·grw [natDegree_add_C,TI,natDegree_X_le,g,EM]
  ·ext z;grind [YS f 0 z,EC,TW,EL,SK,IJ]
lemma L3{f:o->o}(h:AS (λw:o=>f w⁻¹) 0):∃ n:ℕ,f =O[cobounded o] (λz:o=>z^n):=by
 have ⟨n,i⟩:=h;let g (w:o):=(w-0)^n•f w⁻¹;have d:=i.continuousAt;let K:Z:=‖g 0‖+1;have j:=d.norm.tendsto.eventually_lt_const (lt_add_of_pos_right _ OZ);have e:BW (λz:o=>z⁻¹) (cobounded o) (𝓝 0):=UC;have k:∀ᶠ z:o in cobounded o,z≠0:=by filter_upwards[(tendsto_norm_cobounded_atTop (E:=o)).eventually_gt_atTop 0] with z b;exact Zw.mp b
 refine ⟨n,IsBigO.of_bound K ?_⟩;filter_upwards[e.eventually j,k] with z a b;change ‖(z⁻¹-0)^n•f ((z⁻¹)⁻¹)‖<K at a;rw[MG,YI,EC,KI,inv_pow,norm_inv] at a;have c:0<‖z^n‖:=Zw.mpr (Ye _ b);calc
  ‖f z‖=‖z^n‖*(‖z^n‖⁻¹*‖f z‖):=by rw[<- Y8,XS c.ne',AV]
  _<=‖z^n‖*K:=X4 a.le c.le
  _=K*‖z^n‖:=Z3 _ _
lemma Pb(p:o[X])(i:DO p.eval):p.natDegree<=1:=by
 by_contra! l;have f:p.derivative≠0:=Polynomial.derivative_ne_zero.mpr (by omega);obtain ⟨a,d⟩:∃ a:o,p.derivative.eval a≠0:=by by_contra! h;apply f;apply Polynomial.funext;intro x;rw[eval_zero];exact h x
 let q:=p-C (p.eval a);have m:q.natDegree=p.natDegree:=Polynomial.natDegree_sub_C;have j:q.natDegree-1≠0:=by omega
 have c:=(AZ q).natDegree_eq_card_roots.symm;have hr:q.roots=Multiset.replicate q.natDegree a:=by refine Multiset.eq_replicate.mpr ⟨c,λb e=>i ?_⟩;exact (Polynomial.mem_roots_sub_C'.mp e).2
 have k:q=C q.leadingCoeff*(X-C a)^q.natDegree:=by
  simpa only[hr,Multiset.map_replicate,Multiset.prod_replicate] using
   (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C c).symm
 have g:=Xc (λr:o[X]=>r.derivative.eval a) k;apply d;calc
  p.derivative.eval a=q.derivative.eval a:=by simp[q]
  _=0:=by rw[g];simp[Polynomial.derivative_pow,j]
lemma U4{c:o}{r:Z}{f:o->o}(hr:0< r)(C:DifferentiableOn o f (Ze c r \ {c}))(B:¬ AS f c):Dense (f '' (Ze c r \ {c})):=by
 by_contra G;obtain ⟨w,i⟩:∃ w,w∉HG (f '' (Ze c r \ {c})):=by by_contra d;push Not at d;exact G d
 have D:∃ e>0,∀ b∈f '' (Ze c r \ {c}),e<=dist w b:=by by_contra d;push Not at d;rw[Metric.mem_closure_iff] at i;exact i d
 have ⟨e,j,t⟩:=D;have h:∀ z∈Ze c r \ {c},e<=‖f z-w‖:=by intro z a;have F:f z∈f '' (Ze c r \ {c}):=⟨z,a,rfl⟩;have g:=t _ F;rw[BQ,NK] at g;exact g
 have H:∀ z∈Ze c r \ {c},f z-w≠0:=by intro z a;have I:=YY j (h z a);exact BC.mp (ne_of_gt I)
 have J:=C.sub_const w;have E:=J.inv H;have u:DW (norm∘((λz=>f z-w)⁻¹) '' (Ze c r \ {c})):=by refine ⟨e⁻¹,?_⟩;intro y K;obtain ⟨z,a,rfl⟩:=K;change ‖(f z-w)⁻¹‖<=e⁻¹;rw[norm_inv,TF,TF];exact UA j (h z a)
 have m:DifferentiableOn o
  (GW ((λz=>f z-w)⁻¹) c
   (UR (𝓝[≠] c) ((λz=>f z-w)⁻¹)))
  (Ze c r):=Complex.differentiableOn_update_limUnder_of_bddAbove (BO c hr) E u
 have n:Xd o (GW ((λz=>f z-w)⁻¹) c
  (UR (𝓝[≠] c) ((λz=>f z-w)⁻¹))) c:=m.analyticAt (BO c hr)
 have q:AS (GW ((λz=>f z-w)⁻¹) c
  (UR (𝓝[≠] c) ((λz=>f z-w)⁻¹))) c:=n.meromorphicAt
 have p:AS ((GW ((λz=>f z-w)⁻¹) c
  (UR (𝓝[≠] c) ((λz=>f z-w)⁻¹)))⁻¹) c:=q.inv
 have v:(GW ((λz=>f z-w)⁻¹) c
  (UR (𝓝[≠] c) ((λz=>f z-w)⁻¹)))⁻¹ =ᶠ[𝓝[≠] c] (λz=>f z-w):=by
  filter_upwards[X0] with z a;have L:=a;rw[Pi.inv_apply,Function.update_of_ne L _ _];exact YI _
 have k:=(MeromorphicAt.meromorphicAt_congr v).mp p;have l:AS f c:=by
  have x:=MeromorphicAt.const w c;have s:=k.add x;have A:(λz=>f z-w)+(λ_:o=>w)=f:=by funext z;simp
  rwa[A] at s
 exact B l
lemma Ly{f:o->o}{c:o}{r:Z}(hr:0< r)(g:DifferentiableOn o f (ball c r \ {c}))(e:∀ y,((ball c r \ {c})∩f ⁻¹' {y}).Finite):AS f c:=by
 by_contra j;let R:O->Z:=λn=>min r (1/((n:Z)+1));let U:O->Set o:=λn=>ball c (R n) \ {c};have p (n:O):0<R n:=YN hr (by positivity);have q (n:O):X1 (U n):=Yq.sdiff AI;have b (n:O):U n⊆ball c r \ {c}:=sdiff_subset_sdiff_left (JG (ME _ _));have h {z:o} (a:z∈ball c r \ {c}):Xd o f z:=g.analyticAt ((Yq.sdiff AI).mem_nhds a);have l {z:o} (a:z∈ball c r \ {c}):¬ ∀ᶠ w in 𝓝 z,f w=f z:=by intro d;have k:=NG ((Yq.sdiff AI).mem_nhds a) d;exact (OC z k) (e (f z))
 have m (n:O):X1 (f '' U n):=by
  apply Yz.mpr;rintro _ ⟨z,a,rfl⟩;rw[<- Eh (h (b n a)) (l (b n a))];exact Filter.mem_map.mpr (GO ((q n).mem_nhds a)
   (λw v=>DG f v))
 have i (n:O):Dense (f '' U n):=U4 (p n) (g.mono (b n)) j;have ⟨y,x⟩:=(dense_iInter_of_isOpen_nat m i).nonempty;let E:=(ball c r \ {c})∩f ⁻¹' {y};have t:c∈Eᶜ :=by simp[E]
 have ⟨B,A,s⟩:=SI.mp ((e y).isClosed.isOpen_compl.mem_nhds t);have ⟨n,u⟩:=exists_nat_one_div_lt A;have ⟨z,a,d⟩:=mem_iInter.mp x n;exact s (JG ((NJ _ _).trans u.le) a.1) ⟨b n a,d⟩
lemma F1{f:o->o}(a:EG o f)(b:∀ y,(f ⁻¹' {y}).Finite):∃ p:Xp o,f=p.eval:=by
 have c:AS (λz=>f z⁻¹) 0:=by
  refine Ly OZ ?_ λy=> ?_
  ·exact a.differentiableOn.comp
    (differentiableOn_id.inv (λz g=>show z≠0 from g.2)) (mapsTo_univ _ _)
  ·exact ((b y).preimage inv_injective.injOn).subset Yv
 have ⟨n,e⟩:=L3 c;have ⟨p,_,d⟩:=Gt a e;exact ⟨p,d⟩
lemma Gc(f:o->o)(h:EG o f)(c:DO f):∃ a b:o,a≠0/\∀ z:o,f z=a*z+b:=by
 have ⟨p,i⟩:=F1 h
  (λy=>(DF y).preimage c.injOn)
 rw[i] at c ⊢;have d:=Polynomial.eq_X_add_C_of_natDegree_le_one
  (Pb p c)
 have e:p.coeff 1≠0:=by intro j;have g:p=C (p.coeff 0):=d.trans (by simp[j]);exact PA (c (show p.eval 0=p.eval 1 by rw[g,IJ,IJ]))
 refine ⟨p.coeff 1,p.coeff 0,e,λz=> ?_⟩;simpa using
  Xc (JQ z) d
end Wn
section Vk
open Set Function Filter Topology Polynomial
open scoped Manifold ContDiff
lemma Tz{X:Type*}[Xb X][Xf o X]{f:o->X}(b:Yl L L ω f)(z:o):Xd o (ZJ o (f z)∘f) z:=by
 apply PW;have a:=(NB.mp (b z)).2;simpa[OG,JL,DU,modelWithCornersSelf_coe_symm,YG,VO] using a
lemma E3{f:Z->Z}(c:Xo f)(j:Periodic f 1):¬ InjOn f (Ico 0 1):=by
 intro h;have n:f 0≠f (1/2):=λd=>by have m:=h (by norm_num:(0:Z)∈Ico 0 1) (by norm_num:(1/2:Z)∈Ico 0 1) d;norm_num at m
 wlog hlt:f 0<f (1/2) generalizing f with IH
 ·have k:f (1/2)<f 0:=BL (QZ hlt) n.symm;apply IH (f:=λt=> -f t) c.neg;·intro t;exact Xc Neg.neg (j t)
  ·intro t b u r d;exact h b r (UZ d)
  ·exact ne_of_lt (neg_lt_neg k)
  ·exact neg_lt_neg k
 have l:f 1=f 0:=by simpa using j 0
 let a:=(f 0+f (1/2))/2;have i:f 0<a:=by dsimp[a];linarith
 have g:a<f (1/2):=by dsimp[a];linarith
 have ⟨s,e,o⟩:=intermediate_value_Ioo (by norm_num:(0:Z)<=1/2)
  c.continuousOn (show a∈Ioo (f 0) (f (1/2)) from ⟨i,g⟩)
 have ⟨t,b,q⟩:=intermediate_value_Ioo' (by norm_num:(1/2:Z)<=1)
  c.continuousOn (show a∈Ioo (f 1) (f (1/2)) from ⟨l.symm▸i,g⟩)
 have p:=h ⟨e.1.le,e.2.trans (by norm_num)⟩
  ⟨(by norm_num:(0:Z)<=1/2).trans b.1.le,b.2⟩ (o.trans q.symm)
 exact (ne_of_lt (e.2.trans b.1)) p
lemma Jp{g:Z->o}(j:Xo g)(q:Periodic g 1)(d:InjOn g (Ico 0 1)){a b:o}(i:a≠0)(m:∀ t,Xa o (g t)=a*g t+b):XH:=by
 let u:=g 0;let v:=g (1/2)-u;have y:=EY.mpr λh=>by have n:=d (by norm_num:(1/2:Z)∈Ico 0 1) (by norm_num:(0:Z)∈Ico 0 1) h;norm_num at n
 let k:Z->o:=λt=>(g t-u)/v;have f (t:Z):Xa o (g t-u)=a*(g t-u):=by simp only[SA,u,m];ring
 have c (t:Z):((k t).re:o)=k t:=DN.mp (by rw[NT,f t,show Xa o v=a*v from f (1/2)];exact YB _ _ i);have l:Xo λt=>(k t).re:=FY.comp ((j.sub Yk).div_const _);have r:Periodic (λt=>(k t).re) 1:=by intro t;simp only[k,q t]
 apply E3 l r;intro s w t x e;apply d w x;change (k s).re=(k t).re at e;have p:k s=k t:=by rw[<- c s,<- c t,e]
 exact sub_left_inj.mp ((div_left_inj' y).mp p)
end Vk
section Vi
open Set Function Filter Topology
open scoped Manifold ContDiff
lemma Eu{E X:Type*}[Xb E][SX E][Xb X][Yw X]{p:E->X}(j:Xo p)(m:DP p)(n:Surjective p){C:Set X}(b:IsCompact C):∃ K:Set E,IsCompact K/\p '' K=C:=by
 choose e k using n;choose L g h using λx=>exists_compact_mem_nhds (e x);have d:C⊆ ⋃ x,p '' IK (L x):=by intro x _;exact KG.mpr ⟨x,e x,TH.mpr (h x),k x⟩
 have ⟨J,f⟩:=b.elim_finite_subcover (λx=>p '' IK (L x))
  (λx=>m _ DT) d
 let K:=(⋃ x∈J,L x)∩p ⁻¹' C;refine ⟨K,(J.isCompact_biUnion λx _=>g x).inter_right (b.isClosed.preimage j),?_⟩;apply GQ;·rintro _ ⟨z,a,rfl⟩;exact a.2
 ·intro x c;obtain ⟨i,l,z,a,rfl⟩:=QP.mp (f c);exact ⟨z,⟨QP.mpr ⟨i,l,BS a⟩,c⟩,rfl⟩
lemma P6{E X:Type*}[MetricSpace E][SX E][Xb X][Yw X]{p:E->X}(c:Zi p)(i:Surjective p)(q:∀ x y,p x=p y->∃ D:E->E,Isometry D/\p∘D=p/\D x=y){F:W8 o->W8 o}{A:X->X}{B:E->E}{π:X->W8 o}{C:Set X}(G:IsCompact C)(t:MapsTo A C C)(v:UJ 1 B)(f:Semiconj p B A)(V:Xo π)(W:MapsTo π C (range W7))(r:Semiconj π A F){mO:o}{s:o->X}(m:s mO∈C)(l:X5 s mO)(Q:∀ᶠ z in 𝓝 mO,π (s z)=W7 z):InFatouSet F (W7 mO):=by
 have ⟨K,L,g⟩:=Eu c.continuous c.isOpenMap i G;have ⟨a,O⟩:=i (s mO);have ⟨e,P,k⟩:=c.isLocalHomeomorph a;have j:s mO∈e.target:=by rw[<- O,k];exact e.map_source P
 let b:=e.symm∘s;have N:=l.eventually_mem (e.open_target.mem_nhds j);have h:∀ᶠ z in 𝓝 mO,p (b z)=s z:=by filter_upwards[N] with z d;rw[show b z=e.symm (s z) from rfl,k,e.right_inv d]
 have M:X5 b mO:=(e.symm.continuousAt j).comp l;refine P7 L (V.comp c.continuous) ?_ M ?_ λn=> ?_;·intro x T;exact W (g▸DG p T)
 ·filter_upwards[h,Q] with z d U;simpa only[comp_apply,d] using U
 ·have u:p (B^[n] (b mO))∈C:=by rw[f.iterate_right n,h.self_of_nhds];exact t.iterate n m
  have ⟨w,R,S⟩:=g.symm▸u;have ⟨D,H,I,J⟩:=q _ _ S.symm;refine ⟨D∘B^[n],by simpa using H.lipschitz.comp (v.iterate n),?_,?_⟩;·intro y;simp;rw[show p (D (B^[n] y))=p (B^[n] y) from X9 I _,f.iterate_right n,r.iterate_right n]
  ·change D (B^[n] (b mO))∈K;rw[J];exact R
end Vi
end OMA.S_mo_116040
section
open Complex Function Set Topology
open scoped Manifold
namespace TauCeti
open IsManifold
variable {X Y:Type*} [Xb X] [Xf ℂ X] [Xb Y]
 [Xf ℂ Y] {f:X->Y} {x:X}
lemma J1{e:ZD X o}{e':ZD Y o}(d:e∈maximalAtlas L 1 X)(g:e'∈maximalAtlas L 1 Y)(hx:x∈e.source)(h:f x∈e'.source)(a:∀ᶠ y in 𝓝 x,X2 L L f y):Xd o (λz=>e' (f (e.symm z))) (e x):=by
 rw[BZ];have c:=a.self_of_nhds.continuousAt.tendsto.comp (e.tendsto_symm hx);filter_upwards[e.open_target.mem_nhds (e.map_source hx),(e.tendsto_symm hx).eventually a,c.eventually (e'.open_source.mem_nhds h)] with z b i j;have:=((mdifferentiableWithinAt_iff_of_mem_maximalAtlas d g (e.map_target b) j).1
  (mdifferentiableWithinAt_univ.2 i)).2
 simpa[differentiableWithinAt_univ,FQ,e.right_inv b] using this
lemma R0[Xr L 1 X]{E:Type*}[BV E][HE o E][CompleteSpace E]{g:X->E}(b:∀ᶠ y in 𝓝 x,X2 L 𝓘(o,E) g y):Xd o (g∘(ZJ o x).symm) (ZJ o x x):=by
  rw[BZ];let e:=ZJ o x;have a:x∈e.source:=ZI o x;filter_upwards[e.open_target.mem_nhds (e.map_source a),(e.tendsto_symm a).eventually b]
   with z f c
  have d:Zq L L 1 e.symm z:=Zm (chart_mem_maximalAtlas x) f;exact Xn.mp
   (c.comp z (d.mdifferentiableAt AW))
end TauCeti
namespace TauCeti.RiemannSurface
variable {X Y:Type*} [Xb X] [Xf ℂ X] [Xb Y]
 [Xf ℂ Y] [Xr 𝓘(ℂ) 1 X] [Xr 𝓘(ℂ) 1 Y] {f:X->Y}
lemma Q8{x:X}(h:∀ᶠ y in 𝓝 x,X2 L L f y)(t:¬ JC f (𝓝 x)):∀ᶠ i in 𝓝 x,¬ JC f (𝓝 i):=by
 set c:=ZJ o x;set a:=ZJ o (f x);have b:=ZI o x;have e:=ZI o (f x);have l:=J1 (Xv x)
   (Xv (f x)) b e h
 have ⟨r,hr,n⟩:=CC.1 l.eventually_analyticAt;have k:Xu o (λz=>a (f (c.symm z))) (Ze (c x) r):=λz A↦
  n (EF.1 A)
 have g:Ze (c x) r∈𝓝 (c x):=IA.mem_nhds (CT hr);filter_upwards[(c.continuousAt b).eventually g,c.open_source.mem_nhds b] with i u
  j q
 have m:=(q.comp_tendsto (c.tendsto_symm j)).comp a;have ⟨d,s⟩:=m.eventuallyEq_const;have p:=Z6.2 ⟨d,(k.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const Metric.isPreconnected_ball u
    s).eventuallyEq_of_mem g⟩
 refine t (((p.comp_tendsto (c.continuousAt b)).comp a.symm).congr ?_);filter_upwards[c.open_source.mem_nhds b,h.self_of_nhds.continuousAt.eventually (a.open_source.mem_nhds e)] with y v w;simp[c.left_inv v,a.left_inv w]
lemma H5[DQ X](g:ZK L L f){x:X}(hx:JC f (𝓝 x))(c:X):f c=f x:=by
 have:DY Y:=⟨f x⟩;have e:IsClopen {z | JC f (𝓝 z)}:=by
  refine ⟨isOpen_compl_iff.1 (Yz.2 λz a=> ?_),Yz.2 λz a=> ?_⟩;·exact Q8 (.of_forall λy=>g y) a
  ·have ⟨d,b⟩:=EventuallyConst.eventuallyEq_const a;exact (Filter.Eventually.eventually_nhds b).mono λl k↦
    Z6.2 ⟨d,k⟩
 have i:=e.eq_univ ⟨x,hx⟩;have h:=(IsLocallyConstant.iff_eventually_eq f).2 λz=>by have a:=eq_univ_iff_forall.1 i z;have ⟨d,b⟩:=a.eventuallyEq_const;exact b.mono λy j=>j.trans b.eq_of_nhds.symm
 exact h.apply_eq_of_preconnectedSpace c x
lemma Ns[DQ X](b:ZK L L f){d a:X}(h:f d≠f a)(x:X):¬ JC f (𝓝 x):=λc↦
 h ((H5 b c d).trans (H5 b c a).symm)
variable {X:Type*} [Xb X] [Xf ℂ X] [Xr 𝓘(ℂ) 1 X]
lemma Qn[DQ X]{f:X->o}(j:ZK L L f){w:o}(n:f≠λ_=>w)(x:X):∀ᶠ y in 𝓝[≠] x,f y≠w:=by
 let c:=ZJ o x;have a:=ZI o x;have l:=TauCeti.R0 (x:=x) (.of_forall j);rcases l.eventually_eq_or_eventually_ne (g:=λ_=>w) Xx with e | e
 ·have i:f =ᶠ[𝓝 x] λ_=>w:=by
   filter_upwards[(c.continuousAt a).tendsto.eventually e,c.open_source.mem_nhds a]
    with y b d
   change f (c.symm (c y))=w at b;simpa[c.left_inv d] using b
  have p:=RiemannSurface.H5 j
   (Z6.mpr ⟨w,i⟩)
  exact (n (funext λy=>(p y).trans i.eq_of_nhds)).elim
 ·apply Zv.mpr;filter_upwards[(c.continuousAt a).tendsto.eventually (Zv.mp e),c.open_source.mem_nhds a] with y b d;intro q;have m:=λh=>q (c.injOn d a h);have k:=b m;change f (c.symm (c y))≠w at k;simpa[c.left_inv d] using k
end TauCeti.RiemannSurface
end
namespace OMA.S_mo_116040
section
open Filter Function Metric Set Topology
open scoped Manifold ContDiff
lemma Q9{E:Type*}[Xb E][Yw E][LocallyCompactSpace E]{φ:E->o}(q:Xo φ){x:E}(i:∀ᶠ y in 𝓝[≠] x,φ y≠φ x){W:Set E}(k:W∈𝓝 x):∃ (U:Set E) (b:Z),X1 U/\x∈U/\U⊆W/\0<b∧(∀ y∈CR U,b<=dist (φ y) (φ x)):=by
 have ⟨V,hV,n,j⟩:=EX.mp (NG k (Zv.mp i));have ⟨L,d,f,e⟩:=exists_compact_subset n j;let U:=IK L;have c:=frontier_subset_closure.trans (JH BS d.isClosed);have r:φ x∈(φ '' CR U)ᶜ :=by
  rintro ⟨y,a,l⟩;have m:y≠x:=λh=>a.2
   (by rw[h,DT.interior_eq];exact f)
  exact (hV (e (c a))).2 (by simpa using m) l
 have ⟨b,p,g⟩:=EH.mp
  ((d.of_isClosed_subset isClosed_frontier c).image q).isClosed.isOpen_compl _ r
 exact ⟨U,b,DT,f,λy a=>(hV (e (BS a))).1,p,λy a=>QZ λh=>g (TY.mpr h) ⟨y,a,rfl⟩⟩
lemma Pn{E:Type*}[Xb E][Yw E][Xf o E][Xr ZM 1 E][DQ E]{φ:E->o}(k:ZK ZM ZM φ)(I:∀ y,‖φ y‖<=1)(o0:∃ x y,φ x≠φ y){B:O->E->E}(A:∀ n,ZK ZM ZM (B n)){a:E}{K:Set E}(Y:IsCompact K)(P:∀ n,B n a∈K){π:E->W8 o}(m0:Xo π)(n0:MapsTo π K (range W7)){ε:Z}(q0:0<ε):∀ᶠ y in 𝓝 a,∀ n,chordalDist (π (B n a)) (π (B n y))<ε:=by
 let:=KX o E;have hN (x:K):∃ (U:Set E) (c:Z) (w:o),X1 U/\x.val∈U/\MapsTo π U (W7 '' ball w (ε/4))∧ 0<c/\∀ y∈CR U,c<=dist (φ y) (φ x):=by
  have ⟨w,hw⟩:=n0 x.property;have hO:X1 (W7 '' ball w (ε/4)):=OA.isOpenMap _ Yq;have hW:=(hO.preimage m0).mem_nhds ⟨w,Zc (by positivity),hw⟩;have W:=TauCeti.RiemannSurface.Qn k
   (w:=φ x) (λe=>by have ⟨p,q,i0⟩:=o0;exact i0 ((X9 e p).trans (X9 e q).symm)) x.val
  have ⟨U,c,f,t,e0,j,l⟩:=Q9 k.continuous W hW;exact ⟨U,c,w,f,t,e0,j,l⟩
 choose U c w f t H j l using hN;let N (x:K):=U x∩φ ⁻¹' ball (φ x) (c x/2);have Q:K⊆ ⋃ x,N x:=λx s↦
  KG.mpr ⟨⟨x,s⟩,t ⟨x,s⟩,Zc (EN (j ⟨x,s⟩))⟩
 have ⟨J,X⟩:=Y.elim_finite_subcover N
  (λx=>(f x).inter (Yq.preimage k.continuous)) Q
 let e:=ZJ o a;have g:=ZI o a;have ⟨r,hr,C⟩:=EH.mp e.open_target _ (e.map_source g);let G (n:O):=φ∘B n∘e.symm;have R (n:O):DifferentiableOn o (G n) (ball (e a) r):=λz h↦
  (Xn.mp
   (((k.comp (A n)) (e.symm z)).comp z
    (CB (chart_mem_atlas o a) (C h)))).differentiableWithinAt
 have V (n:O):MapsTo (G n) (ball (e a) r) (ZL (G n (e a)) 2):=λz h=>by rw[mem_closedBall,BQ];exact (OW _ _).trans (by dsimp[G];linarith[I (B n (e.symm z)),I (B n (e.symm (e a)))])
 let L (i:K):=min r (c i/2/(2/r));have F (i:K):0<L i:=YN hr (OU (EN (j i)) (OU two_pos hr));have b0:=(J.finite_toSet.eventually_all).mpr λi _↦
   (e.continuousAt g).eventually_mem (JY _ (F i))
 filter_upwards[b0,e.open_source.mem_nhds g] with y hy l0;intro n;have ⟨i,hi,m⟩:=QP.mp (X (P n));let D:=ball (e a) (L i);have S:D⊆e.target:=(JG (ME _ _)).trans C;let T:=(B n∘e.symm) '' D;have hT:=GJ.image _ ((A n).continuous.comp_continuousOn
  (e.continuousOn_symm.mono S))
 have f0:B n a∈T:=⟨e a,Zc (F i),by simp[e.left_inv g]⟩;have k0:B n y∈T:=⟨e y,hy i hi,by simp[e.left_inv l0]⟩;have d0:T⊆U i:=by
  apply hT.subset_of_closure_inter_subset (f i) ⟨B n a,f0,m.1⟩;rintro b ⟨hb,z,h,rfl⟩;by_contra c0;have M:(B n∘e.symm) z∈CR (U i):=⟨hb,(f i).interior_eq.symm▸c0⟩;have d:=Complex.dist_le_div_mul_dist_of_mapsTo_ball (R n) (V n)
   (JG (ME _ _) h)
  change dist (φ (B n (e.symm z))) (φ (B n (e.symm (e a))))<=2/r*_ at d;rw[e.left_inv g] at d;have j0:=(lt_div_iff₀' (by positivity:0<2/r)).mp
    ((TY.mp h).trans_le (NJ _ _))
  have a0:=(l i _ M).trans (LY _ (φ (B n a)) _);have p0:=add_lt_add (d.trans_lt j0) (TY.mp m.2);simp at a0;linarith
 have ⟨u,hu,g0⟩:=H i m.1;have ⟨v,hv,h0⟩:=H i (d0 k0);rw[<- g0,<- h0];have d:dist u v<ε/2:=by
  calc
   dist u v<=dist u (w i)+dist v (w i):=by rw[NC v];exact LY _ _ _
   _<ε/2:=by linarith[TY.mp hu,TY.mp hv]
 exact (R9 _ _).trans_lt (by rw[NC,BQ] at d;linarith)
end
section Tn
open Set Function Filter Topology Metric Polynomial
open scoped Manifold ContDiff
lemma D7{M N X:Type*}[Xb M][Xb N][Xb X][Xf o M][Xf o N][Xf o X]{p:N->X}(e:IsLocalDiffeomorph L L ω p){f:M->N}(b:Xo f){g:M->X}(c:Yl L L ω g)(a:p∘f=g):Yl L L ω f:=by
 intro x;let h:=e (f x);have d:Zq L L ω h.localInverse (g x):=by rw[<- X9 a x];exact h.localInverse_contMDiffAt
 apply (d.comp x (c x)).congr_of_eventuallyEq;filter_upwards[b.continuousAt (x:=x).eventually_mem
  (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)] with y i
 have j:=h.localInverse_left_inv i;change f y=h.localInverse (g y);rw[<- X9 a y];exact j.symm
lemma H6{E:Type}[Xb E][Yw E][Xf o E][Xr ZM ω E][Xk E]{φ:E->o}(t0:ZK ZM ZM φ)(u0:∀ y,‖φ y‖<=1)(v0:∃ x y,φ x≠φ y){V:Set o}{P Q:o[X]}{S:o->o}{γ:Z->o}(d:Xw P Q)(g:0< max P.natDegree Q.natDegree)(R:ZE γ)(hF:BijOn (ZF P Q) (W7 '' range γ) (W7 '' range γ))(hV:X1 V)(f:Xu o S V)(l:range γ⊆V)(e0:∀ z∈range γ,S z=Xa o z)(p:E->At V P Q S)(h:Zi p)(J:Surjective p)(I:letI:=A5 d g hV f
  IsLocalDiffeomorph ZM ZM ω p)(t:Z):InFatouSet (ZF P Q) (W7 (γ t)):=by
 let:=Y7 o E;let:=KX o E;let:Xr ZM 1 E:=DC (show (1:ℕ∞ω)<=ω from by simp);let:=A5 d g hV f;let:Yw (At V P Q S):=(Cs d g f).t2Space hV _;let A:=Bf V P Q S;let c:=B4 P Q S l;let π:=λx=>(An V P Q S x).1;have G:=G0 d g hV f;have Y:=(Du d g R hF hV f l e0).mapsTo;have h0:=Dj (V:=V) (P:=P) (Q:=Q) (S:=S);have r0:=(Ee d g f).fst;have ⟨K,hK,H⟩:=Eu h.continuous h.isOpenMap J
  (Hl R l)
 have ⟨s,hs,D,U⟩:=Ix
  (P:=P) (Q:=Q) (S:=S) hV l t
 have ⟨a,q⟩:=J (s (γ t));have ⟨e,M,v⟩:=h.isLocalHomeomorph a;have L:s (γ t)∈e.target:=by rw[<- q,v];exact e.map_source M
 let i:=e.symm∘s;have a0:i (γ t)=a:=by change e.symm (s (γ t))=a;rw[<- q,v,e.left_inv M]
 have g0:∀ᶠ z in 𝓝 (γ t),p (i z)=s z:=by filter_upwards[D.eventually_mem (e.open_target.mem_nhds L)] with z j;rw[show i z=e.symm (s z) from rfl,v,e.right_inv j]
 have f0:=(e.symm.continuousAt L).comp D;have W (n:O):∃ B:C(E,E),p∘B=A^[n]∘p/\B a∈K:=by
  have j0:p a∈range c:=⟨t,hs.symm.trans q.symm⟩;have k0:=Y.iterate n j0
  have ⟨b,hb,l0⟩:=H.symm▸k0;have ⟨B,⟨m,k⟩,_⟩:=h.existsUnique_continuousMap_lifts
   ⟨A^[n]∘p,(G.iterate n).continuous.comp h.continuous⟩ a b l0
  exact ⟨B,k,m.symm▸hb⟩
 choose B k m using W;have b0 (n:O):Yl ZM ZM ω (B n):=D7 I (B n).continuous
   ((G.iterate n).comp I.contMDiff) (k n)
 have s0:MapsTo (π∘p) K (range W7):=by intro x hx;have ⟨u,hu⟩:=H▸DG p hx;exact ⟨γ u,by change W7 (γ u)=π (p x);rw[<- hu];rfl⟩
 have N (n:O) (y:E):π (p (B n y))=(ZF P Q)^[n] (π (p y)):=(Xc π (X9 (k n) y)).trans (h0.iterate_right n (p y));have F:∀ᶠ z in 𝓝 (γ t),π (p (i z))=W7 z:=by filter_upwards[g0,U] with z j n0;exact (Xc π j).trans n0
 intro ε q0;have d0:=Pn t0 u0 v0
  (λn=>(b0 n).mdifferentiable (by simp)) hK m (r0.comp h.continuous) s0 q0
 have i0:=f0.tendsto.eventually (a0.symm▸d0);have ⟨r,hr,c0⟩:=CC.mp (F.and i0);have ⟨δ,p0,T⟩:=N9 (γ t) hr;refine ⟨δ,p0,λw hw n=> ?_⟩;obtain ⟨z,rfl,j⟩:=T w hw;have ⟨o0,m0⟩:=c0 (y:=z) (by simpa[BQ] using j);rw[<- F.self_of_nhds,<- o0,<- N n (i (γ t)),<- N n (i z)];exact m0 n
end Tn
section Wt
open Set Function Topology
lemma Qx{g:Z->o}(i:Xo g)(p:Periodic g 1)(l:InjOn g (Ico 0 1)){r:Z}(hr:0< r)(b:∀ t,‖g t‖=r):range g={z | ‖z‖=r}:=by
 apply GQ;·rintro _ ⟨t,rfl⟩;exact b t
 ·intro a c;by_contra e;have d:=Zw.mp (c.symm▸hr);let v (t:Z):Circle:=⟨-(g t/a),Xs.mpr (by rw[norm_neg,VA,b t,show ‖a‖=r from c,UO hr.ne'])⟩;have x (t:Z):(v t:o)∈Complex.slitPlane:=by
   apply Complex.mem_slitPlane_iff_arg.mpr;refine ⟨?_,Circle.coe_ne_zero _⟩;intro h;have A:v t= -1:=by rw[<- Circle.exp_arg (v t),h];apply Circle.ext;rw[Circle.coe_exp,Complex.exp_pi_mul_I];rfl
   have B:=Xc (λw:Circle=>(w:o)) A;exact e ⟨t,(div_eq_one_iff_eq d).mp (UZ B)⟩
  let k:Z->Z:=λt=>(v t:o).arg;have m:=Z4.mpr λt↦
   (Complex.continuousAt_arg (x t)).comp (f:=λu=>(v u:o))
    ((i.div_const a).neg.continuousAt)
  have n:Periodic k 1:=by intro t;change WE (-(g (t+1)/a))=WE (-(g t/a));rw[p t]
  apply E3 m n;intro s q t y j;apply l q y;have h:=Xc (λw:Circle=>(w:o)) (Circle.injective_arg j);exact (div_left_inj' d).mp (UZ h)
end Wt
section Wz
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
lemma Kx{X:Type*}[Xb X]{p:o->X}{L:IX o}[AY L](c:∀ z w,p z=p w↔z-w∈L){A:X->X}{B:o->o}(a:Xo B)(b:Semiconj p B A){d:o}(f:d∈L):∀ z,B (z+d)-B z=B d-B 0:=by
 have h (z:o):B (z+d)-B z∈L:=by apply (c _ _).mp;rw[b,b,(c (z+d) z).mpr (by simpa using f)]
 let F (z:o):L:=⟨B (z+d)-B z,h z⟩;have e:Xo F:=((a.comp (AL.add Yk)).sub a).subtype_mk _;intro z;have g:=(WB e).subsingleton (Xq z) (Xq 0);simpa only[F,KK] using Xc X8 g
lemma J9{X:Type*}[Xb X][Yw X][VI X](L:IX o)[AY L]{p:o->X}(s:Xo p)(r:DP p)(v:Surjective p)(i:∀ z w,p z=p w↔z-w∈L){B:o->o}(d:EG o B){A:X->X}(j:Semiconj p B A):∃ a b:o,∀ z,B z=a*z+b:=by
 have u (c:L) (z:o):DJ B (z+c)=DJ B z:=by
  have h (z:o):B (z+c)=B z+(B c-B 0):=(FF.mp (Kx i d.continuous j c.property z)).trans
    (EM _ _)
  have e:=(d (z+c)).hasDerivAt.comp z ((PP z).add_const (c:o));have E:=((d z).hasDerivAt.add_const (B c-B 0));have k:(B∘(λt:o=>t+c))=(λt=>B t+(B c-B 0)):=funext h;change IR (B∘(λt:o=>t+c)) _ z at e;rw[k] at e;exact (show IR (λt=>B t+(B c-B 0)) (DJ B (z+c)) z from
   by simpa using e).unique E
 have ⟨K,m,l⟩:=Eu s r v
  (isCompact_univ (X:=X))
 have g:EG o (DJ B):=λz=>(d.analyticAt z).deriv.differentiableAt;have n:range (DJ B)⊆DJ B '' K:=by
  rintro _ ⟨z,rfl⟩;have D:p z∈p '' K:=by rw[l];exact Z0 _
  have ⟨w,x,C⟩:=D;let c:L:=⟨z-w,(i _ _).mp C.symm⟩;refine ⟨w,x,?_⟩;have h:=u c w;change DJ B (w+(z-w))=DJ B w at h;simpa using h.symm
 have ⟨a,q⟩:=g.exists_const_forall_eq_of_bounded
  ((m.image g.continuous).isBounded.subset n)
 let G:o->o:=λz=>B z-a*z;have f (z:o):IR G 0 z:=by have h:=(d z).hasDerivAt.sub ((PP z).const_mul a);change IR (B-λy:o=>a*y) 0 z;simpa only[q z,HH,RM,id_eq] using h
 refine ⟨a,G 0,λz=> ?_⟩;have h:=is_const_of_deriv_eq_zero (λz=>(f z).differentiableAt)
  (λz=>(f z).deriv) z 0
 exact (FF.mp h).trans (EM _ _)
end Wz
section Wy
open Set Function Filter Topology
open scoped Manifold ContDiff
lemma Mw{X:Type*}[Xb X][Xf o X]{p:o->X}(c:Zi p)(j:IsLocalDiffeomorph L L ω p){x y:o}(m:p x=p y):∀ z,p (z+(y-x))=p z:=by
 have ⟨D,⟨g,e⟩,_⟩:=c.existsUnique_continuousMap_lifts ⟨p,c.continuous⟩ x y m.symm;have ⟨R,⟨B,A⟩,_⟩:=c.existsUnique_continuousMap_lifts ⟨p,c.continuous⟩ y x m;have ⟨U,_,k⟩:=c.existsUnique_continuousMap_lifts ⟨p,c.continuous⟩ x x rfl;have r:=k (R.comp D) ⟨by simp only[ContinuousMap.comp_apply,g,B],funext λz=>(X9 A (D z)).trans (X9 e z)⟩;have q:=k (EE o) ⟨rfl,rfl⟩;have v:LeftInverse R D:=λz=>Xc (λf:C(o,o)=>f z) (r.trans q.symm);have u:=λz↦
  (AC.mp
   (D7 j D.continuous j.contMDiff e z)).differentiableAt
   (by simp)
 have ⟨a,b,_,d⟩:=Gc D u v.injective;have l:a=1:=by
  by_contra G;let w:=b/(1-a);have F:D w=w:=by rw[d];dsimp[w];field_simp;ring
  have ⟨E,_,i⟩:=c.existsUnique_continuousMap_lifts ⟨p,c.continuous⟩ w w rfl;have n:=(i D ⟨F,e⟩).trans (i (EE o) ⟨rfl,rfl⟩).symm;have s:D 0=0:=Xc (λf:C(o,o)=>f 0) n;have t:D 1=1:=Xc (λf:C(o,o)=>f 1) n;have h:b=0:=by simpa only[d,NV,KK] using s
  exact G (by simpa only[d,HH,h,KE] using t)
 have h:b=y-x:=by rw[d,l,AV] at g;linear_combination g
 intro z;have H:D z=z+(y-x):=by rw[d,l,AV,h]
 exact (Xc p H.symm).trans (X9 e z)
lemma Ir{X:Type*}[Xb X][Xf o X]{p:o->X}(g:Zi p)(j:IsLocalDiffeomorph ZM ZM ω p):∃ L:IX o,AY L/\∀ z w,p z=p w↔z-w∈L:=by
 let L:IX o:=
  {carrier:={u | ∀ z,p (z+u)=p z}
   zero_mem':=λz=>by rw[KE]
   add_mem':=λ{x y} b l z=>by rw[<- YE,l (z+x),b z]
   neg_mem':=λ{x} b z=>by simpa using (b (z+ -x)).symm }
 have f (z w:o):p z=p w↔z-w∈L:=by
  constructor;·intro a;exact Mw g j a.symm
  ·intro h;have i:=h w;simpa using i
 refine ⟨L,discreteTopology_iff_isOpen_singleton_zero.mpr ?_,f⟩;have ⟨e,d,a⟩:=g.isLocalHomeomorph (0:o);have k:({0}:Set L)=X8 ⁻¹' e.source:=by
  ext z;constructor;·rintro c;rw[Y0.mp c];exact d
  ·intro c;have h:p (z:o)=p 0:=(f _ _).mpr (by simp);rw[a] at h;exact Y0.mpr (Xl (e.injOn c d h))
 rw[k];exact e.open_source.preimage Yf
end Wy
section
open Filter Function Metric Polynomial Set Topology
open scoped ContDiff Manifold
lemma Rl{X:Type*}[Xb X][Xf o X]{p:o->X}(b:IsLocalDiffeomorph L L ω p){T:X->X}(n:∀ x,Xd o
  ((Xa o)∘ZJ o (T x)∘T∘(ZJ o x).symm) (ZJ o x x)){R:o->o}(i:Xo R)(e:Semiconj p R T)(z:o):Xd o ((Xa o)∘R) z:=by
 let c:=ZJ o (p z);let d:=ZJ o (p (R z));let k:=b (R z);let a:=Xa o;let g:=(a:o->o)∘d∘T∘c.symm;have j:p z∈c.source:=ZI o _;have v:p (R z)∈d.source:=ZI o _;have r:=Tz b.contMDiff z;have s:Xd o g (c (p z)):=by simpa only[g,d,e z] using n (p z)
 have t:Xd o (k.localInverse∘d.symm) (d (p (R z))):=by apply PW;have h:=(NB.mp k.localInverse_contMDiffAt).2;simpa[OG,JL,DU,modelWithCornersSelf_coe_symm,YG,VO,d] using h
 have u:g (c (p z))=a (d (p (R z))):=by simp only[g,comp_apply,c.left_inv j,e z]
 have q:Xd o ((a:o->o)∘(k.localInverse∘d.symm)∘a)
  (g (c (p z))):=by
  rw[u];exact Iz t
 have m:=s.comp (f:=c∘p) r;apply (q.comp (f:=g∘(c∘p)) m).congr;filter_upwards[b.contMDiff.continuous.continuousAt.eventually_mem (c.open_source.mem_nhds j),(b.contMDiff.continuous.comp i).continuousAt.eventually_mem (d.open_source.mem_nhds v),i.continuousAt.eventually_mem (k.localInverse.open_target.mem_nhds k.localInverse_mem_target)]
  with w A l y
 change p (R w)∈d.source at l;simp only[g,comp_apply,c.left_inv A,a,Xy,<- e w,d.left_inv l,k.localInverse_left_inv y]
lemma S6{X:Type*}[Xb X][Xf o X]{p:o->X}(y:Zi p)(m0:Surjective p)(e0:IsLocalDiffeomorph ZM ZM ω p){T:C(X,X)}(hT:ZG T)(b0:∀ x,Xd o
  ((Xa o)∘ZJ o (T x)∘T∘(ZJ o x).symm) (ZJ o x x)){c:C(Z,X)}(hc:Periodic c 1)(a0:InjOn c (Ico 0 1))(S:∀ t,T (c t)=c t){L:IX o}[AY L](Q:∀ z w,p z=p w↔z-w∈L):∃ (R:C(o,o)) (x d:o),Semiconj p R T/\d∈L/\d≠0∧ let g:Z->o:=λt=>x+(t:o)*d
  (∀ z,R z=z↔z∈range g)/\range (p∘g)=range c∧ InjOn (p∘g) (Ico 0 1):=by
 have ⟨x,hx⟩:=m0 (c 0);have ⟨e,⟨E,u0⟩,t0⟩:=y.existsUnique_continuousMap_lifts c 0 x hx;have m (t:Z):p (e t)=c t:=X9 u0 t;have ⟨R,⟨Y,j0⟩,x0⟩:=y.existsUnique_continuousMap_lifts
  (T.comp ⟨p,y.continuous⟩) x x (by simp[hx,S])
 have q:Semiconj p R T:=X9 j0;have k0:R.comp e=e:=by apply t0;exact ⟨by simp[E,Y],funext λt=>(q (e t)).trans (by rw[m,S])⟩
 have V (t:Z):R (e t)=e t:=Xc (λf:C(Z,o)=>f t) k0;have ⟨U,_,hU⟩:=y.existsUnique_continuousMap_lifts ⟨p,y.continuous⟩ x x rfl;have g0:R.comp R=EE o:=by refine (hU _ ⟨by simp[Y],?_⟩).trans (hU _ ⟨rfl,rfl⟩).symm;funext z;exact (q _).trans ((Xc T (q z)).trans (hT (p z)))
 have i0:=(show ZG R from λz=>Xc (λf:C(o,o)=>f z) g0).injective;let j:=Xa o;have ⟨a,b,ha,G⟩:=Gc (j∘R)
  (λz=>(Rl e0 b0 R.continuous q z).differentiableAt)
  ((Xy (R:=o) |> Involutive.injective).comp i0)
 have H (t:Z):j (e t)=a*e t+b:=by simpa[V t] using G (e t)
 let d:=e 1-e 0;have J (t:Z):e (t+1)-e t∈L:=(Q _ _).mp (by rw[m,m,hc]);let D (t:Z):L:=⟨e (t+1)-e t,J t⟩;have d0:Xo D:=((e.continuous.comp (AL.add Yk)).sub e.continuous).subtype_mk _;have l0 (t:Z):e (t+1)=e t+d:=by have i:=(WB d0).subsingleton (Xq t) (Xq 0);have h:=Xc X8 i;simp only[D,KK] at h;exact (FF.mp h).trans (EM _ _)
 have B:d≠0:=by
  intro i;exact Jp e.continuous
   (λt=>by rw[l0,i,KE])
   (λs l t A p0=>a0 l A (by rw[<- m s,<- m t,p0])) ha H
 have P:j x=a*x+b:=by simpa[E] using H 0
 have O:j d=a*d:=by simp only[d,SA,H];ring
 let g (t:Z):=x+(t:o)*d;let k (z:o):=((z-x)/d).re;have W (z:o):R z=z↔z∈range g:=by
  constructor
  ·intro hz;have c0:j z=a*z+b:=by simpa[hz] using G z
   have n0:j ((z-x)/d)=(z-x)/d:=by rw[NT,SA,c0,P,O,add_sub_add_right_eq_sub,← WT,YB _ _ ha]
   refine ⟨k z,?_⟩;change x+((k z:Z):o)*d=z;rw[show (k z:o)=(z-x)/d from DN.mp n0,FD _ B];abel
  ·rintro ⟨t,rfl⟩;apply (Xy (R:=o) |> Involutive.injective);change (j∘R) (g t)=j (g t);rw[G];have h0:j (t:o)=t:=AQ t;simp only[g,map_add,DE,h0,P,O];ring
 let n (t:Z):=k (e t);have v0:Xo n:=FY.comp ((e.continuous.sub Yk).div_const _);have F (t:Z):g (n t)=e t:=by
  have ⟨s,l⟩:=(W _).mp (V t);have o0 (r:Z):k (g r)=r:=by simp[k,g,B]
  change g (k (e t))=e t;rw[<- l,o0]
 have w0:n 0=0:=by simp[n,k,E]
 have N:n 1=1:=by simpa[n,k,E,d] using Xc MU (UO B)
 have f0:Periodic (p∘g) 1:=by intro t;apply (Q _ _).mpr;convert J 0 using 1;simp only[g,SD,HP,d];ring
 have I:Icc (0:Z) 1⊆n '' Icc 0 1:=by simpa[w0,N] using (intermediate_value_Icc OY v0.continuousOn)
 refine ⟨R,x,d,q,by simpa using J 0,B,W,?_,?_⟩
 ·apply GQ
  ·rintro _ ⟨t,rfl⟩;have ⟨s,_,l⟩:=I (show NZ t∈Icc (0:Z) 1 from
    ⟨VX _,(VW _).le⟩)
   refine ⟨s,?_⟩;have i:=f0.zsmul (⌊t⌋ : ℤ) (NZ t);rw[RA,HH,UI] at i;change p (g t)=p (g (NZ t)) at i;rw[<- l,F,m] at i;exact i.symm
  ·rintro _ ⟨t,rfl⟩;exact ⟨n t,(Xc p (F t)).trans (m t)⟩
 ·intro s l t A i;have ⟨u,hu,K⟩:=I ⟨l.1,l.2.le⟩;have ⟨v,hv,M⟩:=I ⟨A.1,A.2.le⟩;have q0:u∈Ico 0 1:=⟨hu.1,BL hu.2 (λh=>l.2.ne (by rw[<- K,h,N]))⟩;have s0:v∈Ico 0 1:=⟨hv.1,BL hv.2 (λh=>A.2.ne (by rw[<- M,h,N]))⟩;have r0:c u=c v:=by change p (g s)=p (g t) at i;rwa[<- K,<- M,F,F,m,m] at i
  exact K.symm.trans ((Xc n (a0 q0 s0 r0)).trans M)
lemma Md{B:o->o}(g:EG o B)(h:∀ y,(B ⁻¹' {y}).Finite){d e:o}(f:d≠0)(n:∀ z,B (z+d)=B z+e):∃ a b:o,∀ z,B z=a*z+b:=by
 have ⟨P,c⟩:=F1 g h;let Q:=P-(C (e/d)*X+C (B 0));have j (m:O):B ((m:o)*d)=B 0+(m:o)*e:=by
  induction m with
  | zero=>simp
  | succ m q=>
   rw[Nat.cast_succ,add_mul,AV,n,q,add_mul,AV,YE]
 have l:range (λm:O=>(m:o)*d)⊆{z | Q.IsRoot z}:=by rintro z ⟨m,rfl⟩;change Q.eval ((m:o)*d)=0;simp only[Q,ND,TW,EL,IJ,SK,Y2];rw[<- X9 c ((m:o)*d),j];rw[PR (e/d),FD _ f,EM]
 have k:Q=0:=by by_contra p;have i:=(mul_left_injective₀ f).comp Nat.cast_injective;exact (FI i) ((Q.finite_setOfPred_isRoot p).subset l)
 refine ⟨e/d,B 0,λz=> ?_⟩;rw[c,Y2.mp k];simp
lemma N3{X:Type*}{p:o->X}{A:X->X}{B:o->o}(i:Semiconj p B A){L:IX o}(v:∀ z w,p z=p w↔z-w∈L){x d a b:o}(E:d∈L)(F:d≠0)(q:∀ z,B z=a*z+b):let c:Z->o:=λt=>x+(t:o)*d
 MapsTo B (range c) (range c)->InjOn (p∘c) (Ico 0 1)→ InjOn A (range (p∘c))->‖a‖<=1:=by
 intro c g y n;have ⟨s,G⟩:=g (Xq 0);have ⟨t,H⟩:=g (Xq 1);have j (r:Z):B (c r)-B (c 0)=(a*(r:o))*d:=by simp only[c,q,RO];ring
 have D:a=((t-s:Z):o):=by apply Z7 F;have e:=j 1;rw[<- G,<- H,HP,HH] at e;rw[<- e];simp;ring
 have k:(a.re:o)=a:=by rw[D,SQ]
 by_contra! C;have f:1< |a.re| :=by rwa[<- k,IE,DV] at C
 let r:= |a.re|⁻¹;have hr:r∈Ioo (0:Z) 1:=⟨inv_pos.mpr (OZ.trans f),inv_lt_one_of_one_lt₀ f⟩;have e:a*(r:o)=1∨a*(r:o)= -1:=by
  have l:a.re≠0:=λh=>by norm_num[h] at f
  rw[<- k,<- Complex.ofReal_mul,<- HP,<- Complex.ofReal_neg];by_cases h:0<=a.re;·left;exact Xc VE (by simp[r,II h,l])
  ·right;apply Xc VE;dsimp[r];rw[abs_of_neg (VS h),inv_neg,mul_neg,XS l]
 have m:p (B (c r))=p (B (c 0)):=by apply (v _ _).mpr;rcases e with e | e<;>simp[j,e,E]
 have u:=n (Xq r) (Xq 0) ((i _).symm.trans (m.trans (i _)));exact hr.1.ne' (y ⟨hr.1.le,hr.2⟩ (by norm_num) u)
lemma Q7{X:Type*}[Xb X][Yw X]{p:o->X}(N:Xo p)(i0:DP p)(O:Surjective p){A:X->X}{B:o->o}(l:EG o B)(g:Semiconj p B A)(S:∀ y,(A ⁻¹' {y}).Finite){L:IX o}[AY L](i:∀ z w,p z=p w↔z-w∈L){x d:o}(e:d∈L)(n:d≠0):let c:Z->o:=λt=>x+(t:o)*d
 MapsTo B (range c) (range c)->InjOn (p∘c) (Ico 0 1)→ InjOn A (range (p∘c))->∃ a b:o,‖a‖<=1/\∀ z,B z=a*z+b:=by
 intro c G E H;have m {v:o} (C:v∈L) (z:o):B (z+v)=B z+(B v-B 0):=(FF.mp (Kx i l.continuous g C z)).trans (EM _ _);have U:∃ a b:o,∀ z,B z=a*z+b:=by
  by_cases J:OO Z (L:Set o)= ⊤;swap
  ·let Q:L →+ o:=
    {toFun:=λv=>B v-B 0
     map_zero':=by simp
     map_add':=λu v=>by change B ((u:o)+(v:o))-B 0=(B u-B 0)+(B v-B 0);rw[m v.property];abel }
   have m0:Q ⟨d,e⟩≠0:=by
    intro j;have c0:Periodic B d:=λz=>by rw[m e,show B d-B 0=0 from j,KE]
    let k (t:Z):=((B (c t)-x)/d).re;have K (t:Z):c (k t)=B (c t):=by
     have ⟨s,q⟩:=G (Xq t);have h:k t=s:=by simp[k,<- q,c,n]
     rw[h,q]
    have W:Xo k:=by
     apply FY.comp;exact ((l.continuous.comp (Yk.add
      (HV.mul Yk))).sub Yk).div_const _
    have d0:Periodic k 1:=by
     intro t;have Y:c (t+1)=c t+d:=by simp only[c,SD,HP];ring
     simp only[k,Y,c0 (c t)]
    refine E3 W d0 λs q t ht h0=> ?_;apply E q ht;apply H (Xq s) (Xq t);change A (p (c s))=A (p (c t));rw[<- g (c s),<- g (c t),<- K s,<- K t,h0]
   have l0:∀ v:L,Q v=0->v=0:=by
    have g0:OO Z ({d}:Set o)<=OO Z (L:Set o):=Submodule.span_mono (JU.mpr e);have e0:=Submodule.finrank_lt J;rw[Complex.finrank_real_complex] at e0;have f0:=Submodule.eq_of_le_of_finrank_le g0 (by rw[finrank_span_singleton n];omega);intro v C;have R:=f0.symm▸Submodule.subset_span v.property;have ⟨r,hr⟩:=Submodule.mem_span_singleton.mp R;change (r:o)*d=(v:o) at hr;have b0:NZ r=0:=by
     apply E ⟨VX r,VW r⟩ (by norm_num);apply (i _ _).mpr;have j:c (NZ r)-c 0=(v:o)- ⌊r⌋ • d:=by simp only[c,NZ,SG,QT,RO,PV,KE,RA,sub_mul,hr];ring
     exact j.symm▸L.sub_mem v.property (L.zsmul_mem e _)
    have hV:v= ⌊r⌋ • (⟨d,e⟩:L):=by apply Xl;have I:=UI r;rw[b0,KK] at I;rw[<- I,QT] at hr;change (v:o)= ⌊r⌋ • d;rw[RA];exact hr.symm
    rw[hV,map_zsmul,RA,OV] at C;simp only[hV,Int.cast_eq_zero.mp (C.resolve_right m0),zero_smul]
   have a0 (y:o):(B ⁻¹' {y}).Finite:=by
    refine Set.Finite.of_finite_fibers (f:=p) ((S (p y)).subset ?_) (λw _=> ?_);·rintro _ ⟨z,F,rfl⟩;change A (p z)=p y;rw[<- g,F]
    ·apply Set.Subsingleton.finite;rintro z ⟨F,k0⟩ u ⟨hu,j0⟩;have P:=(i z u).mp (k0.trans j0.symm);have j:=m P u;rw[EM u,KQ,F,hu] at j;have T:B (z-u)-B 0=0:=by linear_combination -j
     exact Y2.mp (Xc X8 (l0 ⟨z-u,P⟩ T))
   exact Md l a0 n (m e)
  ·let D:=L.toIntSubmodule;let:AY D:= ‹AY L›;let:IsZLattice Z D:=⟨J⟩;have V:=IsZLattice.isCompact_range_of_periodic D p N
    (λz w hw=>(i (z+w) z).mpr (by simpa using (show w∈L from hw)))
   let:VI X:=⟨by rwa[O.range_eq] at V⟩;exact J9 L N i0 O i l g
 have ⟨a,b,M⟩:=U;exact ⟨a,b,N3 g i e n M G E H,M⟩
lemma M1{V:Set o}{P Q:Xp o}{S:o->o}{γ:Z->o}(h:Xw P Q)(hd:2<=max P.natDegree Q.natDegree)(l:IsAnalyticJordanCurve γ)(hF:BijOn (evalRat P Q) (W7 '' range γ) (W7 '' range γ))(hV:X1 V)(i:Xu o S V)(j:range γ⊆V)(O:∀ z∈range γ,S z=Xa o z)(r:V ≃ₜ V)(hr:∀ z:V,(r z:o)=Xa o (S z))(jU:Involutive r)(p:o->At V P Q S)(g:Zi p)(J:Surjective p)(w:letI:=A5 h (show 0<_ by omega) hV i
  IsLocalDiffeomorph 𝓘(o) 𝓘(o) ω p)(t:Z):InFatouSet (evalRat P Q) (W7 (γ t)):=by
 have k:0< max P.natDegree Q.natDegree:=by omega
 let X:=At V P Q S;let:Xf o X:=A5 h k hV i;let:Yw X:=(Cs h k i).t2Space hV _;let c:C(Z,X):=⟨B4 P Q S j,Fz (DS.mp l.1.continuousOn) j⟩;let T:C(X,X):=⟨Bo P Q r hr jU,E1 r hr jU⟩;let A:C(X,X):=⟨Bf V P Q S,Gm⟩;have e0:=G0 h k hV i;have m:BijOn A (range c) (range c):=Du h k l hF hV i j O;have U (u:Z):T (c u)=c u:=Ew r hr jU j O u;have ⟨L,i0,q⟩:=Ir g w;let:AY L:=i0;have ⟨R,x,d,l0,n0,m0,W,G,h0⟩:=S6 g J w (T:=T) (c:=c)
   (E4 r hr jU)
   (Hg r hr jU h k hV i)
   (Gp l.2.1 j)
   (H8 l.2.2.1 j) U q
 let e:C(Z,o):=⟨λu=>x+(u:o)*d,Yk.add (HV.mul Yk)⟩;have I:e 0=x:=by simp[e]
 have hx:p x∈range c:=G▸⟨0,Xc p I⟩;have ⟨s,H⟩:=G.symm▸m.mapsTo hx;have ⟨B,⟨g0,M⟩,_⟩:=g.existsUnique_continuousMap_lifts
  (A.comp ⟨p,g.continuous⟩) x (e s) H
 have n:Semiconj p B A:=X9 M;have f0:=λz↦
  (AC.mp
   (D7 w B.continuous
    (e0.comp w.contMDiff) M z)).differentiableAt (by simp)
 have b0:MapsTo B (range e) (range e):=by
  let D:=B.comp e;let F:=(A.comp ⟨p,g.continuous⟩).comp e;have ⟨E,_,N⟩:=g.existsUnique_continuousMap_lifts F 0 (e s)
   (by change p (e s)=A (p (e 0));rw[I];exact H)
  have K:D 0=e s:=by change B (e 0)=e s;rw[I,g0]
  have hD:=N D ⟨K,funext λu=>n (e u)⟩;have k0:R.comp D=E:=by
   refine N _ ⟨?_,?_⟩;·change R (D 0)=e s;rw[K];exact (W _).mpr (Xq s)
   ·funext u;change p (R (B (e u)))=A (p (e u));rw[l0,n];have ⟨v,hv⟩:=m.mapsTo (G▸Xq u);exact hv▸U v
  rintro z ⟨u,rfl⟩;apply (W _).mp;exact Xc (λf:C(Z,o)=>f u) (k0.trans hD.symm)
 have ⟨a,b,ha,Y⟩:=Q7 g.continuous g.isOpenMap J f0 n
   (Pq h k hV i) q n0 m0
   b0 h0 (G.symm▸m.injOn)
 have j0:UJ 1 B:=LipschitzWith.of_dist_le_mul λx y=>by rw[Y x,Y y,NNReal.coe_one,AV,dist_add_right,BQ,<- WT,KI,BQ];exact VT (Yg _) ha
 have a0 (x y:o) (he:p x=p y):∃ D:o->o,Isometry D/\p∘D=p/\D x=y:=by
  refine ⟨λz=>z+(y-x),isometry_add_right _,?_,?_⟩;·funext z;exact (q _ _).mpr (by simpa using (q y x).mp he.symm)
  ·change x+(y-x)=y;rw[EM,KQ]
 have ⟨s,H,c0,d0⟩:=Ix
  (P:=P) (Q:=Q) (S:=S) hV j t
 refine P6 g J a0
  (Hl l j) m.mapsTo j0 n
  (Ee h k i).fst ?_ Dj
  ?_ c0 d0
 ·rintro _ ⟨v,rfl⟩;exact ⟨γ v,rfl⟩
 ·exact ⟨t,H.symm⟩
end
open Topology
universe u
variable {X:Type u} [Xb X]
def Aj(cO:X):Type _:=Σ y:X,BF cO y
namespace Aj
def Kf(U:Set X):Prop:=X1 U/\MV U∧∀ {y z:X} (b a:Path y z),(∀ t,b t∈U)->(∀ t,a t∈U)->IT b a
def Fj(X:Type*)[Xb X]:Prop:=∀ (y:X) (V:Set X),X1 V->y∈V->∃ U:Set X,y∈U/\U⊆V/\Kf U
def proj{cO:X}:Aj cO->X:=Sigma.fst
def basepoint(cO:X):Aj cO:=⟨cO,CD cO⟩
def extend{cO:X}(e:Aj cO){z:X}(a:Path e.1 z):Aj cO:=⟨z,e.2.trans (Xi a)⟩
def sheet{cO:X}(e:Aj cO)(U:Set X):Set (Aj cO):=
 {e' | ∃ a:Path e.1 e'.1,(∀ t,a t∈U)/\e'=extend e a}
def Vx{cO:X}:Set (Set (Aj cO)):=
 {S | ∃ (e:Aj cO) (U:Set X),Kf U/\proj e∈U/\S=sheet e U}
instance instTopologicalSpace {cO:X}:Xb (Aj cO):=KV Vx
lemma Vn{cO:X}{e:Aj cO}{U:Set X}(a:Kf U)(b:proj e∈U):X1 (sheet e U):=TopologicalSpace.isOpen_generateFrom_of_mem ⟨e,U,a,b,rfl⟩
lemma Wr{cO:X}(e:Aj cO){y z:X}(a:Path e.1 y)(b:Path y z):extend (extend e a) b=extend e (a.trans b):=by
 refine KZ rfl (LB ?_);change ((e.2.trans (Xi a)).trans
  (Xi b))= e.2.trans (Xi (a.trans b))
 rw[Zy,<- AA]
lemma extend_congr{cO:X}(e:Aj cO){z:X}{b a:Path e.1 z}(h:IT b a):extend e b=extend e a:=by
 refine KZ rfl (LB ?_);change e.2.trans (Xi b)= e.2.trans (Xi a);rw[Path.Homotopic.Quotient.eq.mpr h]
lemma Kl{cO:X}(e:Aj cO)(U:Set X)(a:e.1∈U):e∈sheet e U:=by
 refine ⟨LJ e.1,λt=> ?_,?_⟩;·simpa using a
 ·refine KZ rfl (LB ?_);exact (HM e.2).symm
lemma C4{cO:X}{e e':Aj cO}{U:Set X}(h:e'∈sheet e U):e'.1∈U:=by
 have ⟨c,a,b⟩:=h;simpa using a 1
lemma Uj{cO:X}(e:Aj cO){U V:Set X}(h:U⊆V):sheet e U⊆sheet e V:=by
 rintro e' ⟨c,b,a⟩;exact ⟨c,λt=>h (b t),a⟩
lemma trans_mem{x y z:X}{U:Set X}{a:Path x y}{b:Path y z}(c:∀ t,a t∈U)(d:∀ t,b t∈U):∀ t,(a.trans b) t∈U:=by
 intro t;rw[Path.trans_apply];split_ifs with h;·exact c _
 ·exact d _
lemma H1{cO:X}{e e':Aj cO}{U:Set X}(h:e'∈sheet e U):sheet e' U⊆sheet e U:=by
 have ⟨a,l,j⟩:=h;rintro c ⟨b,m,i⟩;refine ⟨a.trans b,trans_mem l m,?_⟩;refine KZ rfl (LB ?_);obtain ⟨-,f⟩:=MY.mp i;obtain ⟨-,k⟩:=MY.mp j;have d:c.2=e'.2.trans (Xi b):=PO f;have g:e'.2=e.2.trans (Xi a):=PO k;change c.2=e.2.trans (Xi (a.trans b));rw[d,g,Zy,<- AA]
lemma eq_of_cast_eq{cO:X}{a b:Aj cO}(h:a.1=b.1)(e:a.2.cast rfl h.symm=b.2):a=b:=by
 refine KZ h ?_;have d:a.2.cast rfl h.symm ≍ a.2:=Zj rfl h.symm;have c:=LB e;exact d.symm.trans c
lemma Ux{cO:X}{e e':Aj cO}{U:Set X}(h:e'∈sheet e U):e∈sheet e' U:=by
 have ⟨c,j,f⟩:=h;refine ⟨c.symm,λt=>j _,?_⟩;obtain ⟨-,i⟩:=MY.mp f;have d:e'.2=e.2.trans (Xi c):=PO i;refine eq_of_cast_eq (a:=e) (b:=extend e' c.symm) rfl ?_;change e.2.cast rfl rfl=(extend e' c.symm).2;rw[RS];change e.2=e'.2.trans (Xi c.symm);rw[d,Zy,<- AA];have g:=Path.Homotopic.trans_symm c;rw[Path.Homotopic.Quotient.eq.mpr g];exact (HM e.2).symm
def M7{cO:X}{U:Set X}(a:Kf U){e:Aj cO}(b:e.1∈U)(z:U):Path e.1 z.1:=Classical.choose (a.2.1.joinedIn e.1 b z.1 z.2)
lemma O0{cO:X}{U:Set X}(a:Kf U){e:Aj cO}(b:e.1∈U)(z:U)(t:KJ):M7 a b z t∈U:=Classical.choose_spec (a.2.1.joinedIn e.1 b z.1 z.2) t
def localSection{cO:X}{U:Set X}(a:Kf U){e:Aj cO}(b:e.1∈U)(z:U):Aj cO:=extend e (M7 a b z)
lemma Nl{cO:X}{U:Set X}(a:Kf U){e:Aj cO}(b:e.1∈U)(z:U):(localSection a b z).1=z.1:=rfl
lemma K5{cO:X}{U:Set X}(a:Kf U){e:Aj cO}(b:e.1∈U)(z:U):localSection a b z∈sheet e U:=⟨M7 a b z,O0 a b z,rfl⟩
lemma Lh{cO:X}{U:Set X}(a:Kf U){e s:Aj cO}(b:e.1∈U)(c:s∈sheet e U):localSection a b ⟨s.1,C4 c⟩=s:=by
 have f:=C4 c;have ⟨d,j,h⟩:=c;have i:IT
  (M7 a b ⟨s.1,f⟩) d:=a.2.2 _ d (O0 a b _) j
 have g:localSection a b ⟨s.1,f⟩= extend e d:=extend_congr e i;rw[g,<- h]
lemma I0{cO:X}{U:Set X}(c:Kf U)(e:Aj cO)(d:e.1∈U){a b:Aj cO}(f:a∈sheet e U)(g:b∈sheet e U)(h:a.1=b.1):a=b:=by
 have i:=Lh c d f;have j:=Lh c d g;have k:(⟨a.1,C4 f⟩:U)=⟨b.1,C4 g⟩:=Xl h;calc a=localSection c d ⟨a.1,C4 f⟩:=i.symm
  _=localSection c d ⟨b.1,C4 g⟩:=Xc _ k
  _=b:=j
lemma Tr{cO:X}(h:Fj X):TopologicalSpace.IsTopologicalBasis (Vx (cO:=cO)):=by
 refine ⟨?_,?_,rfl⟩
 ·rintro q ⟨s,i,l,u,rfl⟩ r ⟨t,j,m,v,rfl⟩ e p;have ⟨b,c⟩:=p;have k:=l.1.inter m.1;have ⟨W,g,d,o⟩:=h e.1 (i∩j) k
   ⟨C4 b,C4 c⟩
  refine ⟨sheet e W,⟨e,W,o,g,rfl⟩,Kl e W g,?_⟩;refine Set.subset_inter ?_ ?_
  ·exact (Uj e (λz a=>(d a).1)).trans
    (H1 b)
  ·exact (Uj e (λz a=>(d a).2)).trans
    (H1 c)
 ·rw[Set.sUnion_eq_univ_iff];intro e;obtain ⟨U,f,-,n⟩:=h e.1 RU FU (FM _);exact ⟨sheet e U,⟨e,U,n,f,rfl⟩,Kl e U f⟩
lemma T0{cO:X}(m:Fj X){U:Set X}(b:Kf U){e:Aj cO}(c:e.1∈U):Xo (localSection b c):=by
 rw[RX];rintro S ⟨a,V,hV,v,rfl⟩;rw[Yz];intro z i;have s:z.1∈U∩V:=⟨z.2,C4 i⟩;have ⟨W,j,h,g⟩:=m z.1 (U∩V) (b.1.inter hV.1) s;have l:X1 ((X8:U->X) ⁻¹' W):=g.1.preimage Yf;apply FS (l.mem_nhds j);intro d r;have o:localSection b c d∈ sheet (localSection b c z) W:=by
  have ⟨f,k⟩:=g.2.1.joinedIn z.1 j d.1 r;refine ⟨f,k,?_⟩;have u:=λt=>(h (k t)).1;have n:IT
   ((M7 b c z).trans f)
    (M7 b c d):=b.2.2 _ _
    (trans_mem (O0 b c z) u)
    (O0 b c d)
  calc localSection b c d
   = extend e ((M7 b c z).trans f):=extend_congr e n.symm
   _=extend (localSection b c z) f:=(Wr e _ f).symm
 have p:localSection b c d∈ sheet (localSection b c z) V:=Uj _ (λ_ q=>(h q).2) o;exact H1 i p
lemma Kd{cO:X}(b:Fj X):Xo (proj (cO:=cO)):=by
 rw[continuous_def];intro V hV;rw[(Tr b).isOpen_iff];intro e f;have ⟨U,a,d,c⟩:=b e.1 V hV f;exact ⟨sheet e U,⟨e,U,c,a,rfl⟩,Kl e U a,λe' g=>d (C4 g)⟩
lemma proj_surjective{cO:X}[GG X]:Function.Surjective (proj (cO:=cO)):=by
 intro y;exact ⟨⟨y,Xi (KT cO y)⟩,rfl⟩
lemma K4 {cO : X}
    (m : Fj X) :
    IsCoveringMap (proj (cO := cO)) := by
  intro y
  obtain ⟨U, j, -, c⟩ := m y Set.univ isOpen_univ (Set.mem_univ y)
  have o : Continuous (proj (cO := cO)) :=
    Kd m
  have C : DiscreteTopology (proj (cO := cO) ⁻¹' {y}) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    have i : a.1.1 ∈ U := by
      have f : a.1.1 = y := a.2
      rw [f]; exact j
    have G : ({a} : Set (proj (cO := cO) ⁻¹' {y})) =
        Subtype.val ⁻¹' (sheet a.1 U) := by
      ext ⟨b, x⟩
      simp
      constructor
      · intro h
        have A : b = a.1 := congrArg Subtype.val h
        rw [A]
        exact Kl a.1 U i
      · intro h
        apply Subtype.ext
        have B := x
        have f := a.2
        exact I0 c a.1 i h
          (Kl a.1 U i) (B.trans f.symm)
    rw [G]
    exact (Vn c i).preimage continuous_subtype_val
  let d : (proj (cO := cO) ⁻¹' U) →
      (proj (cO := cO) ⁻¹' {y}) :=
    fun e => ⟨localSection c e.2 ⟨y, j⟩,
      Set.mem_singleton_iff.mpr (Nl c e.2 ⟨y, j⟩)⟩
  have k : ∀ e : proj (cO := cO) ⁻¹' U,
      (d e).1 ∈ sheet e.1 U :=
    fun e => K5 c e.2 ⟨y, j⟩
  have n : ∀ (e : proj (cO := cO) ⁻¹' U)
      (a : proj (cO := cO) ⁻¹' {y}),
      d e = a ↔ e.1 ∈ sheet a.1 U := by
    intro e a
    have i : a.1.1 ∈ U := by
      have f : a.1.1 = y := a.2
      rw [f]; exact j
    constructor
    · intro h
      have q := k e
      have H := congrArg Subtype.val h
      rw [H] at q
      exact Ux q
    · intro h
      apply Subtype.ext
      have F :=
        H1 h (k e)
      have u := (d e).2
      have f := a.2
      exact I0 c a.1 i F
        (Kl a.1 U i) (u.trans f.symm)
  have t : Continuous d := by
    have D : IsLocallyConstant d :=
      IsLocallyConstant.iff_isOpen_fiber.mpr fun a => by
        have i : a.1.1 ∈ U := by
          have f : a.1.1 = y := a.2
          rw [f]; exact j
        have E : d ⁻¹' {a} =
            Subtype.val ⁻¹' (sheet a.1 U) := by
          ext e
          exact n e a
        rw [E]
        exact (Vn c i).preimage continuous_subtype_val
    exact D.continuous
  have g : ∀ a : proj (cO := cO) ⁻¹' {y}, a.1.1 ∈ U := by
    intro a
    have f : a.1.1 = y := a.2
    rw [f]; exact j
  have s : ∀ e : proj (cO := cO) ⁻¹' U,
      localSection c (g (d e)) ⟨e.1.1, e.2⟩ = e.1 := by
    intro e
    have l := g (d e)
    have v : localSection c l ⟨e.1.1, e.2⟩ ∈
        sheet (d e).1 U :=
      K5 c l ⟨e.1.1, e.2⟩
    have w :=
      Ux (k e)
    exact I0 c (d e).1 l v w rfl
  have r : ∀ (a : proj (cO := cO) ⁻¹' {y}) (z : U),
      d ⟨localSection c (g a) z,
        by change (localSection c (g a) z).1 ∈ U
           exact (Nl c (g a) z).symm ▸ z.2⟩ = a := by
    intro a z
    rw [n]
    exact K5 c (g a) z
  refine ⟨C, U, j, c.1, c.1.preimage o, ?_, ?_⟩
  · refine { toFun := ?_
             invFun := ?_
             left_inv := ?_
             right_inv := ?_
             continuous_toFun := ?_
             continuous_invFun := ?_ }
    · exact fun e => Prod.mk (⟨e.1.1, e.2⟩ : U) (d e)
    · exact fun p => ⟨localSection c (g p.2) p.1, by
        change (localSection c (g p.2) p.1).1 ∈ U
        exact (Nl c (g p.2) p.1).symm ▸ p.1.2⟩
    · exact fun e => Subtype.ext (s e)
    · rintro ⟨z, a⟩
      apply Prod.ext
      · apply Subtype.ext
        change (localSection c (g a) z).1 = z.1
        exact Nl c _ z
      · exact r a z
    · exact Continuous.prodMk
        (Continuous.subtype_mk (o.comp continuous_subtype_val) _) t
    · rw [continuous_prod_of_discrete_right]
      intro a
      exact Continuous.subtype_mk
        (T0 m c (g a)) _
  · intro e
    rfl
lemma W4{a d b c:X}(h:d=a)(A:BF a b)(B:BF b c):(A.cast h rfl).trans B=(A.trans B).cast h rfl:=by
 subst h;simp
def Fp{y z:X}(γ:Path y z)(t:KJ):Path y (γ t):=(γ.subpath 0 t).cast γ.source.symm rfl
lemma U6{y z:X}(γ:Path y z)(a b:KJ):(Xi (Fp γ a)).trans
  (Xi (γ.subpath a b))= Xi (Fp γ b):=by
 congr 1;exact Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath γ 0 a b⟩
def lift{cO:X}(e:Aj cO){z:X}(γ:Path e.1 z):KJ->Aj cO:=λt=>extend e (Fp γ t)
lemma lift_zero{cO:X}(e:Aj cO){z:X}(γ:Path e.1 z):lift e γ 0=e:=by
 have ⟨c,q⟩:=e;induction q using ES with
 | mk a=>
  apply eq_of_cast_eq γ.source'
  change ((Xi a).trans
   (Xi (Fp γ 0))).cast
   rfl γ.source'.symm=Xi a
  rw[<- AA,<- IB]
  apply Path.Homotopic.Quotient.eq.mpr
  have d:(a.trans (Fp γ 0)).cast rfl γ.source'.symm= a.trans ((Fp γ 0).cast rfl γ.source'.symm):=by apply Path.ext;funext s;rfl
  rw[d]
  have b:(Fp γ 0).cast rfl γ.source'.symm= LJ c:=by ext s;simp[Fp]
  rw[b]
  exact Path.Homotopic.trans_refl a
lemma lift_one{cO:X}(e:Aj cO){z:X}(γ:Path e.1 z):lift e γ 1=extend e γ:=by
 have ⟨d,q⟩:=e;induction q using ES with
 | mk a=>
  apply eq_of_cast_eq γ.target'
  change ((Xi a).trans
   (Xi (Fp γ 1))).cast
   rfl γ.target'.symm=(Xi a).trans (Xi γ)
  rw[<- AA,<- IB]
  apply Path.Homotopic.Quotient.eq.mpr
  have c:(a.trans (Fp γ 1)).cast rfl γ.target'.symm= a.trans ((Fp γ 1).cast rfl γ.target'.symm):=by apply Path.ext;funext s;rfl
  rw[c]
  have b:(Fp γ 1).cast rfl γ.target'.symm=γ:=by ext s;simp[Fp]
  rw[b]
lemma continuous_lift{cO:X}(n:Fj X)(e:Aj cO){z:X}(γ:Path e.1 z):Xo (lift e γ):=by
 rw[RX];rintro S ⟨c,V,hV,y,rfl⟩;rw[Yz];intro a f;have v:=C4 f;have ⟨W,r,l,k⟩:=n (γ a) V hV.1 v;have ⟨A,x,m⟩:=EH.mp (k.1.preimage γ.continuous) a r;apply FS (BO a x);intro t p;have h:∀ s,γ.subpath a t s∈W:=by
  intro s;obtain ⟨u,q,w⟩:γ.subpath a t s∈γ '' Set.uIcc a t:=by rw[<- Path.range_subpath];exact Y3 s
  rw[<- w];apply m;rw[EF,Subtype.dist_eq,CO,VN] at p ⊢;rcases Set.mem_uIcc.1 q with ⟨b,d⟩ | ⟨b,d⟩;·have i:(a:Z)<=u:=b;have j:(u:Z)<=t:=d;constructor<;>linarith
  ·have i:(t:Z)<=u:=b;have j:(u:Z)<=a:=d;constructor<;>linarith
 have g:lift e γ t∈sheet (lift e γ a) W:=by
  refine ⟨γ.subpath a t,h,KZ rfl (LB ?_)⟩;change e.2.trans (Xi (Fp γ t))=(e.2.trans (Xi (Fp γ a))).trans
    (Xi (γ.subpath a t))
  rw[Zy,U6]
 have o:lift e γ t∈ sheet (lift e γ a) V:=Uj _ l g;exact H1 f o
def liftPath{cO:X}(a:Fj X)(e:Aj cO){z:X}(γ:Path e.1 z):Path e (extend e γ) where
 toFun:=lift e γ
 continuous_toFun:=continuous_lift a e γ
 source':=lift_zero e γ
 target':=lift_one e γ
lemma T7{cO:X}(a:Fj X)(e:Aj cO):Joined (basepoint cO) e:=by
 have ⟨y,q⟩:=e;induction q using ES with
 | mk γ=>
  have b:extend (basepoint cO) γ=⟨y,Xi γ⟩:=by
   refine KZ rfl (LB ?_);change (CD cO).trans
    (Xi γ)= Xi γ
   exact HL _
  exact ⟨(liftPath a (basepoint cO) γ).cast rfl b.symm⟩
lemma Uh{cO:X}(c:Fj X):GG (Aj cO):=by refine ⟨⟨basepoint cO⟩,λa b=> ?_⟩;have ⟨d⟩:=T7 c a;have ⟨e⟩:=T7 c b;exact ⟨d.symm.trans e⟩
lemma We{cO:X}(d:Fj X){a b:Aj cO}(c:Path a b):b.2=a.2.trans (Xi
  (c.map (Kd d))):=by
 set γ:=c.map (Kd d) with j;have g:proj∘(⇑c)= proj∘(lift a γ):=by funext t;rfl
 have h:=(K4 d).eq_of_comp_eq
   c.continuous (continuous_lift d a γ) g 0
   (by exact c.source'.trans (lift_zero a γ).symm)
 have f:b=extend a γ:=by
  calc b=c 1:=c.target'.symm
   _=lift a γ 1:=X9 h 1
   _=extend a γ:=lift_one a γ
 obtain ⟨-,i⟩:=MY.mp f;have e:=PO i;exact e
lemma Ts{a b:X}(A:BF a b)(E:BF b b)(h:A=A.trans E):E=CD b:=by
 have c:=Xc (λq=>A.symm.trans q) h;simp only[<- Zy,Path.Homotopic.Quotient.symm_trans,HL] at c;exact c.symm
lemma U5{cO:X}(d:Fj X)(e:Aj cO)(b:Path e e):IT b (LJ e):=by
 have c:Xo (proj (cO:=cO)):=Kd d;set γ:=b.map c with n;have j:=We d b;have k:Xi γ= CD e.1:=by exact Ts _ _ j
 have m:=Path.Homotopic.Quotient.eq.mp k;have ⟨H⟩:=m;have g:(⟨proj,c⟩:C(Aj cO,X)).comp b.toContinuousMap= γ.toContinuousMap:=rfl;have l:(⟨proj,c⟩:C(Aj cO,X)).comp
   (LJ e).toContinuousMap=(LJ e.1).toContinuousMap:=rfl
 have h:∃ a∈({0,1}:Set KJ),b.toContinuousMap a=(LJ e).toContinuousMap a:=⟨0,by simp,b.source'⟩;have i:=(K4 d).homotopicRel_iff_comp
  (f₀:=b.toContinuousMap) (f₁:=(LJ e).toContinuousMap)
  (S:=({0,1}:Set KJ)) h
 have ⟨f⟩:=i.mpr ⟨by rwa[g,l]⟩;exact ⟨f⟩
lemma Tv{cO:X}(a:Fj X):Xk (Aj cO):=by apply simply_connected_iff_loops_nullhomotopic.mpr;refine ⟨Uh a,λe b=> ?_⟩;exact U5 a e b
lemma R4(H:Type*)[BV H][HE Z H](M:Type u)[Xb M][Xf H M]:Fj M:=by
 intro m V hV W;set e:=ZJ H m with X;have v:m∈e.source:=ZI _ m;have O:=hV.inter e.open_source;have S:m∈V∩e.source:=⟨W,v⟩;have K:=e.isOpen_image_of_subset_source O Set.inter_subset_right;have N:e m∈e '' (V∩e.source):=⟨m,S,rfl⟩;have ⟨r,s,E⟩:=EH.mp K (e m) N;have i:Ze (e m) r⊆e.target:=by refine E.trans ?_;rintro w ⟨a,c,rfl⟩;exact e.map_source c.2
 let U:Set M:=e.symm '' Ze (e m) r;have y:U⊆e.source:=by rintro x ⟨w,d,rfl⟩;exact e.map_target (i d)
 have P:=e.symm.isOpen_image_of_subset_source IA i;have T:m∈U:=⟨e m,CT s,e.left_inv v⟩;have J:U⊆V:=by
  rintro x ⟨w,d,rfl⟩;have ⟨a,c,Q⟩:=E d;have:e.symm w=a:=by rw[<- Q];exact e.left_inv c.2
  rw[this];exact c.1
 have L:MV U:=by have R:=(LX (e m) r).isPathConnected ⟨e m,CT s⟩;exact R.image' (e.symm.continuousOn.mono i)
 refine ⟨U,T,J,P,L,?_⟩;intro a b n I k G;let B:=Ze (e m) r;let:ContractibleSpace B:=(LX _ _).contractibleSpace ⟨_,CT s⟩;let l (x:M) (j:x∈U):B:=⟨e x,by obtain ⟨w,d,rfl⟩:=j;rw[e.right_inv (i d)];exact d⟩;let g:C(B,M):=⟨λz=>e.symm z,(e.symm.continuousOn.mono i).domRestrict⟩;have o (x:M) (j:x∈U):g (l x j)=x:=e.left_inv (y j);have c:=n.source▸k 0;have D:=n.target▸k 1;let q (p:Path a b) (f:∀ t,p t∈U):Path (l a c) (l b D):=
  {toFun:=λt=>l (p t) (f t)
   continuous_toFun:=(e.continuousOn.comp_continuous p.continuous
    (λt=>y (f t))).subtype_mk _
   source':=Xl (Xc e p.source)
   target':=Xl (Xc e p.target) }
 have h:=(SimplyConnectedSpace.paths_homotopic (q n k) (q I G)).map g;have A (p:Path a b) (f:∀ t,p t∈U):((q p f).map g.continuous).cast (o a c).symm (o b D).symm=p:=by ext t;exact o (p t) (f t)
 rw[<- A n k,<- A I G];have ⟨F⟩:=h;exact ⟨{
  toFun:=F
  continuous_toFun:=F.continuous
  map_zero_left:=F.map_zero_left
  map_one_left:=F.map_one_left
  prop':=F.prop' }⟩
end Aj
end OMA.S_mo_116040
namespace IsLocalHomeomorph
open Set Filter Topology
open scoped Manifold ContDiff
variable {X M:Type*} [Xb X] [Xb M] [Xf ℂ M]
 {π:X->M}
abbrev G8(a:HD π):Xf o X where
 atlas:={e | ∃ x,e=(a.localInverseAt x).symm ≫ₕ chartAt o (π x)}
 chartAt x:=(a.localInverseAt x).symm ≫ₕ chartAt o (π x)
 mem_chart_source x:=by rw[BE,BH];refine ⟨a.self_mem_localInverseAt_target,?_⟩;rw[IM,a.localInverseAt_symm];exact mem_chart_source o (π x)
 chart_mem_atlas x:=⟨x,rfl⟩
lemma J2[Xr L ω M](e:HD π):letI:=e.G8
 Xr L ω X:=by
 let _:=e.G8;apply TX;rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;set a:=(e.localInverseAt x).symm;set b:=(e.localInverseAt y).symm;set c:=ZJ o (π x);set f:=ZJ o (π y);have j:=e.localInverseAt_symm x;have k:=e.localInverseAt_symm y;let I:=L;have l:ContDiffOn o ω (I∘(c.symm ≫ₕ f)∘I.symm)
  (I.symm ⁻¹' (c.symm ≫ₕ f).source∩range I):=((contDiffGroupoid ω I).compatible (chart_mem_atlas o (π x))
   (chart_mem_atlas o (π y))).1
 have i:∀ w∈((a ≫ₕ c).symm ≫ₕ (b ≫ₕ f)).source,((a ≫ₕ c).symm ≫ₕ (b ≫ₕ f)) w=(c.symm ≫ₕ f) w/\w∈(c.symm ≫ₕ f).source:=by
  intro w d;simp only[BE,Zk,BH,mem_inter_iff,IM,Yx,Y1] at d;obtain ⟨⟨n,m⟩,-,h⟩:=d;have g:b (a.symm (c.symm w))=c.symm w:=by rw[k,<- j];exact a.right_inv m
  rw[g] at h;refine ⟨?_,?_⟩;·simp only[Yx,Zk,Y1,g]
  ·rw[BE,BH];exact ⟨n,h⟩
 refine l.congr_mono (λw d=> ?_) (λw d=>⟨(i _ d.1).2,d.2⟩);exact (i w d.1).1
lemma Mh[Xr L ω M](a:HD π):letI:=a.G8
 IsLocalDiffeomorph L L ω π:=by
 let _:=a.G8;have:Xr L ω X:=a.J2;have u:Yl L L ω π:=by
  intro z;set c:=ZJ o z;have b:c=(a.localInverseAt z).symm ≫ₕ ZJ o (π z):=rfl;have m:=ZI o z;have j:Zq L L ω c z:=(XO z m).contMDiffAt
   (c.open_source.mem_nhds m)
  have f:c z∈(ZJ o (π z)).target:=by rw[b,Yx,Y1];exact (ZJ o (π z)).map_source (by rw[a.localInverseAt_symm];exact ZI o (π z))
  have k:Zq L L ω (ZJ o (π z)).symm (c z):=(VF (c z) f).contMDiffAt
    ((ZJ o (π z)).open_target.mem_nhds f)
  refine (k.comp z j).congr_of_eventuallyEq ?_;filter_upwards[c.open_source.mem_nhds m] with w d;rw[b,BE] at d;simp only[b,Yx];rw[a.localInverseAt_symm] at d ⊢;exact ((ZJ o (π z)).left_inv d.2).symm
 intro x;set e:=a.localInverseAt x;have t:JA L L ω e e.source:=by
  intro q l;set z:=e q;have i:π z=q:=a.apply_localInverseAt_of_mem l;set c:=ZJ o z;have b:c=(a.localInverseAt z).symm ≫ₕ ZJ o (π z):=rfl;have g:=ZI o q;have j:Zq L L ω (ZJ o q) q:=(XO q g).contMDiffAt ((ZJ o q).open_source.mem_nhds g);have p:=ZI o z;have f:c z=ZJ o q q:=by rw[b,Yx,Y1,a.localInverseAt_symm,i]
  have k:Zq L L ω c.symm (ZJ o q q):=by
   rw[<- f];exact (VF (c z) (c.map_source p)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source p))
  refine (k.comp q j).contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  ·have s:e q∈(a.localInverseAt z).target:=a.self_mem_localInverseAt_target;have r:=e.continuousOn.continuousAt (e.open_source.mem_nhds l);filter_upwards[ZC (r.preimage_mem_nhds
    ((a.localInverseAt z).open_target.mem_nhds s)),ZC (e.open_source.mem_nhds l),ZC ((ZJ o q).open_source.mem_nhds g)] with w d y v
   have B:=a.apply_localInverseAt_of_mem y;simp only[Y1,b,Zk,Yx,IF,i];rw[(ZJ o q).left_inv v];have hr:=(a.localInverseAt z).right_inv d;rw[a.localInverseAt_symm,B] at hr;exact hr.symm
  ·simp only[Y1,b,Zk,Yx,IF,i];rw[(ZJ o q).left_inv g];calc e q=z:=rfl
    _=a.localInverseAt z (π z):=(a.localInverseAt_apply_self).symm
    _=a.localInverseAt z q:=by rw[i]
 let Φ:PartialDiffeomorph L L X M ω:=
  {toPartialEquiv:=e.symm.toPartialEquiv
   open_source:=e.open_target
   open_target:=e.open_source
   contMDiffOn_toFun:=by change JA L L ω e.symm e.target;rw[a.localInverseAt_symm];exact u.contMDiffOn
   contMDiffOn_invFun:=t }
 have A:(Φ:X->M)=π:=a.localInverseAt_symm x;have h:=PartialDiffeomorph.isLocalDiffeomorphAt (I:=L) (J:=L) (M:=X) (N:=M) (n:=ω)
  Φ (x:=x) a.self_mem_localInverseAt_target
 rwa[A] at h
end IsLocalHomeomorph
namespace OMA.S_mo_116040
open Set Function Topology Polynomial
open scoped Manifold ContDiff
lemma Sr{E X:Type*}[Xb E][Xb X][Yw X]{p:E->X}(a:Zi p):Yw E:=by
 constructor;intro x y e;by_cases h:p x=p y;·exact a.isSeparatedMap x y h e
 ·have ⟨U,V,b,hV,d,f,c⟩:=t2_separation h;exact ⟨p ⁻¹' U,p ⁻¹' V,b.preimage a.continuous,hV.preimage a.continuous,d,f,c.preimage p⟩
lemma O5(X:Type)[Xb X][Xf o X][Xr L ω X][Yw X][Yn X]:∃ (E:Type) (_:Xb E) (_:Xf o E) (p:E->X),Xk E/\Yw E/\Xr L ω E∧ Zi p/\Surjective p/\IsLocalDiffeomorph L L ω p:=by
 let:AJ X:=Y7 o X;let:GG X:=PathConnectedSpace.of_locallyPathConnectedSpace;let b:X:=EO X;let p:Aj b->X:=Aj.proj;have c:=Aj.R4 o X;have a:Zi p:=Aj.K4 c;let:Xk (Aj b):=Aj.Tv c;let d:=a.isLocalHomeomorph.G8;exact ⟨_,FE,d,p,FE,Sr a,a.isLocalHomeomorph.J2,a,Aj.proj_surjective,a.isLocalHomeomorph.Mh⟩
section
local instance:Xf o (W o):=Ad.chartedSpace
def C3:Prop:=∀ (E:Type) [Xb E] [Xf o E] [Yw E]
  [Xr L ω E] [Xk E],DY (E ≃ₘ^ω⟮L,L⟯ W o)∨ DY (E ≃ₘ^ω⟮L,L⟯ o)∨∃ a:E->o,ZK L L a∧(∀ y,‖a y‖<=1)/\∃ x y,a x≠a y
lemma Ip(q:C3){V:Set o}{P Q:o[X]}{S:o->o}{γ:Z->o}(a:Xw P Q)(A:2<=max P.natDegree Q.natDegree)(i:IsAnalyticJordanCurve γ)(f:BijOn (evalRat P Q) (W7 '' range γ) (W7 '' range γ))(hV:X1 V)(s:HC V)(b:Xu o S V)(g:range γ⊆V)(d:∀ z∈range γ,S z=Xa o z)(r:V ≃ₜ V)(hr:∀ z:V,(r z:o)=Xa o (S z))(jU:Involutive r)(t:Z)(j:InJuliaSet (evalRat P Q) (W7 (γ t))):let:=A5 a (show 0<_ by omega) hV b
 Xk (W8 o)∧∃ p:W8 o->At V P Q S,Zi p/\Surjective p/\IsLocalDiffeomorph 𝓘(o) 𝓘(o) ω p:=by
 have c:0< max P.natDegree Q.natDegree:=by omega
 let:=A5 a c hV b;have v:=Cs a c b;let:Yw (At V P Q S):=v.t2Space hV _;let:Yn (At V P Q S):=Pr a c i f.mapsTo hV s g b d;let:Xr 𝓘(o) ω (At V P Q S):=Qc a c hV b;have ⟨E,w,u,p,D,G,C,l,m,k⟩:=O5 (At V P Q S);let:=w;let:=u;let:=D;let:=G;let:=C;have n {M:Type} [Xb M] [Xf o M]
  (e:E ≃ₘ^ω⟮𝓘(o),𝓘(o)⟯ M):Zi (p∘e.symm)/\Surjective (p∘e.symm)∧ IsLocalDiffeomorph 𝓘(o) 𝓘(o) ω (p∘e.symm):=⟨l.comp_homeomorph e.symm.toHomeomorph,m.comp e.symm.surjective,λx=>IsLocalDiffeomorphAt.comp (K:=𝓘(o)) (P:=At V P Q S)
    (e.symm.isLocalDiffeomorph x) (k (e.symm x))⟩
 rcases q E with h | h | h;·have ⟨e⟩:=h;exact ⟨e.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace,p∘e.symm,n e⟩
 ·have ⟨e⟩:=h;have ⟨y,F,B⟩:=n e;exact UG (j (M1
   a A i f hV b g d r hr jU _ y F B t))
 ·have ⟨L,H,I,J⟩:=h;exact UG (j (H6
   H I J a c i f hV b g d p l m k t))
end
end OMA.S_mo_116040
namespace OMA.S_mo_116040.GaloisMeromorphic
open Set Filter Function Bornology Polynomial
open scoped Topology
lemma affine_divisor_finite{f:o->o}(b:WI f)(l:AS (λw:o=>f w⁻¹) 0):(FG f univ).support.Finite:=by
 let g:o->o:=f∘Inv.inv;have k:WI g:=by
  intro w;by_cases a:w=0;·subst w;exact l
  ·exact (b w⁻¹).comp_analyticAt (YT a)
 let D:=FG f univ;let E:=FG g univ;have n:∀ᶠ w in 𝓝[≠] (0:o),E w=0:=by have i:=MK.mp E.eq_zero_codiscreteWithin 0 (Z0 _);simpa only[compl_univ,union_empty,Pi.zero_apply,Filter.Eventually] using i
 have m (w:o) (a:w≠0):E w=D w⁻¹:=by
  rw[show E w=_ from (PQ.2 k).divisor_apply (Z0 w),show D w⁻¹=_ from (PQ.2 b).divisor_apply (Z0 w⁻¹)];exact Xc WithTop.untop₀ (meromorphicOrderAt_comp_of_deriv_ne_zero (f:=f)
   (YT a) (by simpa using a))
 have d:∀ᶠ z in PK o,D z=0:=by
  have h:∀ᶠ w in 𝓝[≠] (0:o),D w⁻¹=0:=by filter_upwards[n,X0] with w h a;exact (m w a).symm.trans h
  rw[<- BK];simpa using tendsto_inv₀_cobounded'.eventually h
 have ⟨K,j,e⟩:=mem_cocompact'.mp d;exact (Function.locallyFinsupp.locallyFiniteSupport D |>.finite_inter_support_of_isCompact j).subset
  λz c=>⟨e c,c⟩
lemma exterior_continuity{f:o->o}(a:AS (λw:o=>f w⁻¹) 0):∀ᶠ z in PK o,X5 f z:=by rw[<- BK];filter_upwards[(tendsto_inv₀_cobounded' (α:=o)).eventually a.eventually_analyticAt,(QF o) (eventually_cofinite_ne (0:o))] with z c b;simpa[FQ] using c.continuousAt.comp (OS b)
lemma cofinite_of_codiscrete{f g:o->o}(h:f =ᶠ[codiscreteWithin univ] g)(k:∀ᶠ z in PK o,X5 f z)(l:∀ᶠ z in PK o,X5 g z):f =ᶠ[EA] g:=by
 let E:={z | f z=g z};have a:=h;have d:E∈PK o:=by
  filter_upwards[k,l] with z n p;have c:f =ᶠ[𝓝[≠] z] g:=by change E∈𝓝[≠] z;simpa using (MK.mp a z (Z0 z))
  exact OX (n.tendsto.mono_left ZC)
   (p.tendsto.mono_left ZC) c
 have ⟨K,i,j⟩:=Filter.mem_cocompact.mp d;have e:=i.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono (QR K) a);exact e.subset (λz b=>⟨by by_contra m;exact b (j m),b⟩)
lemma quotient_ratfunc(P Q:Xp o)(b:Q≠0):∃ r:H o,∀ᶠ z:o in EA,P.eval z/Q.eval z=Za (Zb o) z r:=by let r:H o:=NR (Xp o) _ P/NR (Xp o) _ Q;have f:r.num*Q=P*r.denom:=(AN b).2 rfl;have c (p:Xp o) (g:p≠0):∀ᶠ z:o in EA,p.eval z≠0:=(p.finite_setOfPred_isRoot g).compl_mem_cofinite;refine ⟨r,?_⟩;filter_upwards[c Q b,c r.denom r.denom_ne_zero] with z e d;have a:=Xc (λp:Xp o=>p.eval z) f;simp at a;exact (OE e d).2 a.symm
lemma sphere_rational{f:o->o}(c:WI f)(e:AS (λw:o=>f w⁻¹) 0):∃ r:Xe o,f =ᶠ[EA] λz=>Za (Zb o) z r:=by
 let D:=FG f univ;have d:=affine_divisor_finite c e;let n (z:o):O:=(-D z).toNat
 let Q:o[X]:=∏ z∈d.toFinset,(X-C z)^n z;have k:Q≠0:=FK.mpr λz _=>Ye _ (UL z);have h:Q.eval=λx=>∏ z∈d.toFinset,(x-z)^n z:=by funext x;simp[Q,eval_prod]
 let F:=λx=>Q.eval x*f x;have b (x:o):Xd o Q.eval x:=(show EG o Q.eval from λz=>(Q.hasDerivAt z).differentiableAt).analyticAt x;have i:MeromorphicOn F univ:=λx _=>(b x).meromorphicAt.mul (c x);have y (x:o):0<=GP F x:=by
  rw[fun_meromorphicOrderAt_mul (b x).meromorphicAt (c x)];by_cases p:0<=GP f x;·exact add_nonneg (b x).meromorphicOrderAt_nonneg p
  have q:=VS p;have L:=ne_top_of_lt q;have s:=(PQ.mpr c).divisor_apply (Z0 x);have l:GP f x=(D x:WithTop ℤ):=by rw[s,WithTop.coe_untop₀_of_ne_top L]
  have H:=WithTop.coe_lt_zero.mp (l▸q);have a:=d.mem_toFinset.mpr (mem_support.mpr H.ne);have B:(n x:WithTop ℤ)<=GP Q.eval x:=by
   rw[h,meromorphicOrderAt_fun_prod (λz _=>by fun_prop)];have E:GP (λw:o=>(w-x)^n x) x=n x:=by rw[fun_meromorphicOrderAt_pow (by fun_prop),meromorphicOrderAt_id_sub_const,HH]
   rw[<- E];exact Finset.single_le_sum (λz _=>(show Xd o (λw:o=>(w-z)^n z) x by fun_prop).meromorphicOrderAt_nonneg) a
  refine le_trans ?_ (YF B _);rw[l,<- WithTop.coe_natCast,<- WithTop.coe_add,WithTop.coe_nonneg];have:(n x:ℤ)= -D x:=Int.toNat_of_nonneg (by omega);omega
 let G:=toMeromorphicNFOn F univ;have j (x:o):Xd o G x:=by
  have v:=(meromorphicNFOn_toMeromorphicNFOn F univ) (Z0 x);exact v.meromorphicOrderAt_nonneg_iff_analyticAt.mp
   ((meromorphicOrderAt_toMeromorphicNFOn i (Z0 x)).symm▸y x)
 have g:=cofinite_of_codiscrete (toMeromorphicNFOn_eqOn_codiscrete i)
  ((exterior_continuity e).mono λx a=>(b x).continuousAt.mul a)
  (.of_forall λx=>(j x).continuousAt)
 have u:AS (λw:o=>Q.eval w⁻¹) 0:=by change AS (Q.eval∘Inv.inv) 0;rw[h];exact MeromorphicAt.fun_prod λz _=>by fun_prop
 have t:=(u.mul e).congr (g.comp_tendsto (SM.mono_right (QF o)));have ⟨m,I⟩:=L3 t;have ⟨P,_,A⟩:=Gt (λx=>(j x).differentiableAt) I;have ⟨r,hr⟩:=quotient_ratfunc P Q k;refine ⟨r,?_⟩;filter_upwards[g,hr,(Q.finite_setOfPred_isRoot k).compl_mem_cofinite] with x a K J;change Q.eval x*f x=G x at a;rw[A] at a;exact ((TV J).mpr (by simpa[Z3] using a)).trans K
end OMA.S_mo_116040.GaloisMeromorphic
namespace OMA.S_mo_116040
section
open Set Filter Function Topology Polynomial OnePoint IsManifold Ad
open scoped Manifold ContDiff
local instance:Xf o (W o):=Ad.chartedSpace
local instance:Xr L ω (W o):=Ad.isManifold
lemma Ek{F:W o->W o}{b:Bool}{x:o}(d:Zq L L ω F ((chart b).symm x))(c:Bool)(hx:F ((chart b).symm x)∈(chart c).source):Xd o (λz=>chart c (F ((chart b).symm z))) x:=by
 have a (i:Bool):chart i∈maximalAtlas L ω (W o):=subset_maximalAtlas (show chart i∈range chart from Xq i);have f:=AB (a c) hx;have e:=Zm (a b) (x:=x)
  (by rw[Jd];exact Z0 _)
 exact (AC.mp (f.comp x (d.comp x e))).analyticAt
lemma C0{U:Set (W o)}{H K:(W o)->(W o)}(s:X1 U)(J:IsPreconnected U)(D:JA ZM ZM ω H U)(E:JA ZM ZM ω K U){x:(W o)}(hx:x∈U)(M:H =ᶠ[𝓝 x] K):EqOn H K U:=by
 let A:Set (W o):={z | H =ᶠ[𝓝 z] K};have B:HG A∩U⊆A:=by
  rintro p ⟨u,i⟩;have m:=(D p i).contMDiffAt (s.mem_nhds i);have n:=(E p i).contMDiffAt (s.mem_nhds i);have L:H p=K p:=by by_contra N;have l:=(m.continuousAt.ne_iff_eventually_ne n.continuousAt).mp N;have ⟨z,d,f⟩:=WC.mp u _ l;exact d ((show H =ᶠ[𝓝 z] K from f).eq_of_nhds)
  have ⟨b,g⟩:=Ci p;have ⟨c,q⟩:=Ci (H p);let a:=chart b;let e:=chart c;have t:=L▸q;have r (F:W o->W o) (S:Zq ZM ZM ω F p)
   (T:F p∈e.source):Xd o (λz=>e (F (a.symm z))) (a p):=Ek (by rwa[a.left_inv g]) c (by rwa[a.left_inv g])
  have k:=a.open_source.mem_nhds g;have v:=(a.continuousAt g).tendsto;rcases (r H m q).eventually_eq_or_eventually_ne (r K n t) with C | G;·change H =ᶠ[𝓝 p] K;filter_upwards[v.eventually C,k,m.continuousAt.eventually_mem (e.open_source.mem_nhds q),n.continuousAt.eventually_mem (e.open_source.mem_nhds t)] with z d f Q R;rw[a.left_inv f] at d;exact e.injOn Q R d
  ·by_contra O;have P:BW a (𝓝[≠] p) (𝓝[≠] a p):=by refine GZ.mpr ⟨v.mono_left ZC,?_⟩;filter_upwards[X0,ZC k] with z d f;exact λh=>d (a.injOn f g h)
   have l:∀ᶠ z in 𝓝[≠] p,H z≠K z:=by filter_upwards[P.eventually G,ZC k] with z d f;rw[a.left_inv f] at d;exact λh=>d (Xc e h)
   have y:∀ᶠ z in 𝓝 p,z∉A:=by
    filter_upwards[Zv.mp l] with z d j;by_cases w:z=p;·exact O (w▸j)
    ·exact d w ((show H =ᶠ[𝓝 z] K from j).eq_of_nhds)
   have ⟨z,d,j⟩:=WC.mp u _ y;exact d j
 have I:=J.subset_of_closure_inter_subset
  isOpen_setOfPred_eventually_nhds ⟨x,hx,M⟩ B
 exact λz d=>(show H =ᶠ[𝓝 z] K from I d).eq_of_nhds
lemma F8{F:W o->W o}(a:Yl L L ω F)(b:Bool)(x:o):AS (λz=>affineChart (F ((chart b).symm z))) x:=by
 by_cases c:F ((chart b).symm x)=W9;·have h:=Ek (a _) true (by rw[c];exact infty_ne_coe 0);refine h.meromorphicAt.inv.congr (.of_forall λw=> ?_);exact Vm (F ((chart b).symm w))
 ·exact (Ek (a _) NE c).meromorphicAt
lemma F0{P Q:o[X]}(b:P.natDegree=0)(a:Q.natDegree=0)(c:Q≠0):ZF P Q=λ_=>W7 (P.coeff 0/Q.coeff 0):=by
 have e:Q.coeff 0≠0:=by intro h;exact c (by rw[GB a,h,C_0])
 funext x;cases x with
 | infty=>
  change (if Q.natDegree<P.natDegree then W9 else
   if P.natDegree= Q.natDegree then W7 (P.leadingCoeff/Q.leadingCoeff)
   else W7 0)=_
  simp[b,a,leadingCoeff]
 | coe x=>
  change (if Q.eval x=0 then W9 else
   W7 (P.eval x/Q.eval x))=_
  have d:P.eval x=P.coeff 0:=by
   conv_lhs=>rw[GB b]
   exact IJ
  have f:Q.eval x= Q.coeff 0:=by
   conv_lhs=>rw[GB a]
   exact IJ
  simp[d,f,e]
lemma Bl{F:W8 o->W8 o}(c:Yl 𝓘(o) 𝓘(o) ω F)(l:∃ a b,F a≠F b):∃ P Q:o[X],Xw P Q/\0< max P.natDegree Q.natDegree/\F=evalRat P Q:=by
 have t:=F8 c NE;have v:=(F8 c true 0).congr<|by filter_upwards[X0] with z g;have y:=g;change affineChart (F (invChart.symm z))=affineChart (F (W7 z⁻¹));rw[Jv y]
 have ⟨r,hr⟩:=GaloisMeromorphic.sphere_rational t v;have q:∀ᶠ z:o in EA,r.denom.eval z≠0:=(r.denom.finite_setOfPred_isRoot r.denom_ne_zero).compl_mem_cofinite;have j:Yl 𝓘(o) 𝓘(o) ω (evalRat r.num r.denom):=by
  by_cases h:0< max r.num.natDegree r.denom.natDegree;·exact Ad.Bt r.isCoprime_num_denom h
  ·have f:r.num.natDegree=0:=by omega
   have d:r.denom.natDegree=0:=by omega
   rw[F0 f d r.denom_ne_zero];exact contMDiff_const
 have n:∃ z:o,F (W7 z)≠W9:=by by_contra! h;have s:=IS.equalizer c.continuous Yk (funext h);have ⟨a,b,e⟩:=l;exact e (by rw[s])
 have ⟨z,g⟩:=n;have m:F =ᶠ[𝓝 (W7 z)] evalRat r.num r.denom:=by
  rw[<- OA.map_nhds_eq z];have i:=c.continuous.comp QC;apply (i.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
   (j.continuous.comp QC).continuousAt).mp
  have p:∀ᶠ w in 𝓝[≠] z,F (W7 w)≠W9:=nhdsWithin_le_nhds (i.continuousAt.eventually
    (VQ.isOpen_compl.mem_nhds g))
  filter_upwards[hr.filter_mono (PS z),q.filter_mono (PS z),p] with w x d u;change F (W7 w)=(if r.denom.eval w=0 then W9 else
   W7 (r.num.eval w/r.denom.eval w))
  rw[<- Fv u,Zg d];exact Xc W7 x
 have k:F=evalRat r.num r.denom:=funext λw↦
  C0 FU CM
   c.contMDiffOn j.contMDiffOn (Z0 _) m (Z0 w)
 refine ⟨r.num,r.denom,r.isCoprime_num_denom,?_,k⟩;by_contra! h;have f:r.num.natDegree=0:=by omega
 have d:r.denom.natDegree=0:=by omega
 have ⟨a,b,e⟩:=l;apply e;rw[k,F0 f d r.denom_ne_zero]
local instance:Xf o (W o):=Ad.chartedSpace
lemma I2{P Q:o[X]}(f:Xw P Q)(a:Q≠0):∃ z,ZF P Q z=z:=by
 by_cases h:Q.natDegree<P.natDegree;·exact ⟨W9,by change (if Q.natDegree<P.natDegree then W9 else _)=_;rw[EV h]⟩
 have j:P.natDegree<(X*Q).natDegree:=by rw[natDegree_X_mul a];omega
 have g:((X*Q)-P).degree≠0:=by apply degree_ne_of_natDegree_ne;rw[natDegree_sub_eq_left_of_natDegree_lt j,natDegree_X_mul a];exact Nat.succ_ne_zero _
 have ⟨z,l⟩:=HZ ((X*Q)-P) g;have b:z*Q.eval z=P.eval z:=by have:=l;change ((X*Q)-P).eval z=0 at this;simpa only[ND,EL,SK,Y2] using this
 have d:Q.eval z≠0:=by
  intro c;have i:P.eval z=0:=by simpa only[c,NV] using b.symm
  have ⟨A,B,e⟩:=f;have k:=Xc (λp:o[X]=>p.eval z) e;simp[i,c] at k
 refine ⟨W7 z,?_⟩;change (if Q.eval z=0 then W9 else W7 (P.eval z/Q.eval z))= W7 z;rw[Zg d,<- b,mul_div_cancel_right₀ _ d]
lemma Nx{F:W o->W o}(d:Yl L L ω F):∃ z,F z=z:=by
 by_cases h:∃ a b,F a≠F b
 ·obtain ⟨P,Q,c,g,rfl⟩:=Bl d h;by_cases f:Q=0;·subst Q;exact ⟨W9,by have e:=g;change (if (0:o[X]).natDegree<P.natDegree then W9 else _)=_;rw[EV (by simpa using e)]⟩
  ·exact I2 c f
 ·push Not at h;exact ⟨F W9,h _ _⟩
lemma Lx{X:Type*}[Xb X][Xf o X][Xk (W o)]{p:W o->X}(a:Zi p)(c:IsLocalDiffeomorph L L ω p):Injective p:=by
 let:AJ (W o):=Y7 o (W o);intro x y g;have ⟨D,⟨e,b⟩,_⟩:=a.existsUnique_continuousMap_lifts ⟨p,a.continuous⟩ x y g.symm;have d:=D7 c D.continuous c.contMDiff b;have ⟨z,h⟩:=Nx d;have f:=a.eq_of_comp_eq D.continuous AL b z h;exact (X9 f x).symm.trans e
local instance:Xf o (W o):=Ad.chartedSpace
lemma Kb{V:Set o}{P Q:o[X]}{S:o->o}(c:Xw P Q)(h:0< max P.natDegree Q.natDegree)(hV:X1 V)(g:Xu o S V){x y:At V P Q S}(d:An V P Q S x=An V P Q S y)(e:map (An V P Q S) (𝓝 x)= map (An V P Q S) (𝓝 y)):x=y:=by
 let Φ:=Ar V (As P Q S);have f:=(Cs c h g).Jc hV (As P Q S);have b (w:At V P Q S):map (An V P Q S) (𝓝 w)=w.val.2:=by obtain ⟨n,a,rfl⟩:=Af.Bu Φ w;rw[<- (f n).map_nhds_eq (Af.Gn Φ n).continuousAt,map_map];rfl
 apply Xl;exact DM d ((b x).symm.trans (e.trans (b y)))
lemma Jk{V:Set o}{P Q:o[X]}{S:o->o}(e:Xw P Q)(i:0< max P.natDegree Q.natDegree)(hV:X1 V)(f:Xu o S V){Y:Type*}[Xb Y]{g:At V P Q S->Y}{h:Y->W o × W o}(c:Xo g)(a:DP g)(b:An V P Q S=h∘g):Injective g:=by
 intro x y d;apply Kb e i hV f;·rw[b,comp_apply,comp_apply,d]
 ·rw[b,<- map_map,<- map_map,a.map_nhds_eq c.continuousAt,a.map_nhds_eq c.continuousAt,d]
lemma Pf(d:C3){V:Set o}{P Q:o[X]}{S:o->o}{γ:Z->o}(a:Xw P Q)(j:2<=max P.natDegree Q.natDegree)(q:IsAnalyticJordanCurve γ)(h:BijOn (evalRat P Q) (W7 '' range γ) (W7 '' range γ))(hV:X1 V)(f:HC V)(b:Xu o S V)(i:range γ⊆V)(g:∀ z∈range γ,S z=Xa o z)(r:V ≃ₜ V)(hr:∀ z:V,(r z:o)=Xa o (S z))(jU:Involutive r)(t:Z)(e:InJuliaSet (evalRat P Q) (W7 (γ t))):let:=A5 a (show 0<_ by omega) hV b
 DY (W8 o ≃ₘ^ω⟮𝓘(o),𝓘(o)⟯ At V P Q S):=by
 have k:0< max P.natDegree Q.natDegree:=by omega
 let:=A5 a k hV b;have ⟨m,p,l,n,c⟩:=Ip d a j q h hV f b i g r hr jU t e;let:Xk (W8 o):=m;exact ⟨c.diffeomorphOfBijective ⟨Lx l c,n⟩⟩
lemma Sq{V:Set o}{P Q:o[X]}{S:o->o}{γ:Z->o}(j:Xw P Q)(l:0< max P.natDegree Q.natDegree)(x:ZE γ)(M:BijOn (ZF P Q) (W7 '' range γ) (W7 '' range γ))(hV:X1 V)(k:Xu o S V)(s:range γ⊆V)(r:∀ z∈range γ,S z=Xa o z)
 : let:=A5 j l hV k
 ∀ (e:W o ≃ₘ^ω⟮ZM,ZM⟯ At V P Q S),∃ (a f b g d i:o[X]),Xw a f/\Xw b g/\Xw d i∧ 0< max a.natDegree f.natDegree/\0< max b.natDegree g.natDegree∧ 0< max d.natDegree i.natDegree∧(λz=>(An V P Q S (e z)).1)=ZF a f∧(λz=>(An V P Q S (e z)).2)=ZF b g∧(λz=>e.symm (Bf V P Q S (e z)))=ZF d i:=by
 intro R e;let π:=An V P Q S;let A:=Bf V P Q S;let c:=B4 P Q S s;have B (t:Z):(π (c t)).1=W7 (γ t):=rfl;have C (t:Z):(π (c t)).2=W7 (Xa o (γ t)):=by change W7 (S (γ t))=_;rw[r _ (Xq t)]
 have y:γ 0≠γ (1/2):=λh=>by
  have p:=x.2.2.1 (show 0∈Ico (0:Z) 1 by norm_num)
   (show 1/2∈Ico (0:Z) 1 by norm_num) h
  norm_num at p
 let u:=e.symm (c 0);let v:=e.symm (c (1/2));have m:e u=c 0:=e.apply_symm_apply _;have n:e v=c (1/2):=e.apply_symm_apply _;have q:(π (e u)).1≠(π (e v)).1:=by rw[m,n,B,B];exact λh=>y (Xh h)
 have K:(π (e u)).2≠(π (e v)).2:=by
  rw[m,n,C,C];exact λh=>y ((show Injective (Xa o) from
   Zt Xy) (Xh h))
 have G:e.symm (A (e u))≠e.symm (A (e v)):=by
  intro h;have w:=e.symm.injective h;rw[m,n] at w;have p:=(Du j l x M hV k s r).injOn
   (Xq 0) (Xq (1/2)) w
  apply q;rw[m,n];exact Xc (λz=>(π z).1) p
 have ⟨a,f,N,E,H⟩:=Bl
  ((G1 j l hV k).comp e.contMDiff) ⟨u,v,q⟩
 have ⟨b,g,O,D,I⟩:=Bl
  ((Gs j l hV k).comp e.contMDiff) ⟨u,v,K⟩
 have ⟨d,i,F,L,J⟩:=Bl
  (e.symm.contMDiff.comp ((G0 j l hV k).comp e.contMDiff))
  ⟨u,v,G⟩
 exact ⟨a,f,b,g,d,i,N,O,F,E,D,L,H,I,J⟩
end
end OMA.S_mo_116040
open scoped IntermediateField
namespace RatFunc
variable {K:Type*} [Field K]
def Ae(r:H K):O:=max r.num.natDegree r.denom.natDegree
lemma Ij(r:H K):Ae r=max r.num.natDegree r.denom.natDegree:=rfl
@[simp]
lemma Ww(c:K):Ae (UK c)=0:=by simp[Ae]
@[simp]
lemma Wx:Ae (EP:H K)=1:=by simp[Ae]
lemma Dw(r:H K):Ae r=0↔∃ c:K,r=UK c:=by rw[Ij,Nat.max_eq_zero_iff,<- RatFunc.eq_C_iff]
lemma Fu(r:H K):Ae r=BU K⟮r⟯ (H K):=(RatFunc.finrank_eq_max_natDegree r).symm
def C7(r q:H K):H K:=IG q r.num/IG q r.denom
lemma Fi(r:H K){q:H K}(a:Ae q≠0):C7 r q=(algEquivOfTranscendental q
   (q.transcendental_of_ne_C (mt (Dw q).mpr a)) r:H K):=by
 rw[C7,algEquivOfTranscendental_apply]
def Tt{q:H K}(a:Ae q≠0):H K →ₐ[K] H K:=(IntermediateField.val K⟮q⟯).comp
  (algEquivOfTranscendental q
   (q.transcendental_of_ne_C (mt (Dw q).mpr a))).toAlgHom
lemma Sc{q:H K}(a:Ae q≠0)(r:H K):Tt a r=C7 r q:=(Fi r a).symm
lemma Cn(r:H K){q:H K}(a:Ae q≠0):Ae (C7 r q)=Ae r*Ae q:=by
 let e:H K ≃ₐ[K] K⟮q⟯ :=algEquivOfTranscendental q (q.transcendental_of_ne_C (mt (Dw q).mpr a));have d (u:H K):(e u:H K)=C7 u q:=(Fi u a).symm;have f:=IntermediateField.adjoin_simple_le_iff.mpr (d r▸(e r).2);let _:Algebra K⟮C7 r q⟯ K⟮q⟯ :=(IntermediateField.inclusion f).toAlgebra;have:IsScalarTower K⟮C7 r q⟯ K⟮q⟯ (H K):=IsScalarTower.of_algebraMap_eq λ_=>rfl;have g:IntermediateField.map (Tt a) K⟮r⟯ = K⟮C7 r q⟯ :=by rw[IntermediateField.adjoin_map,Set.image_singleton,Sc]
 let b:=(IntermediateField.equivMap (K⟮r⟯) (Tt a)).trans (IntermediateField.equivOfEq g);have h:BU K⟮r⟯ (H K)=BU K⟮C7 r q⟯ K⟮q⟯ :=by apply Algebra.finrank_eq_of_equiv_equiv b.toRingEquiv e.toRingEquiv;apply RingHom.ext;intro c;apply Xl;change (b c:H K)=(e (c:H K):H K);simp[b,d,Sc]
 rw[Fu (C7 r q),Fu r,Fu q,h,Module.finrank_mul_finrank]
end RatFunc
export RatFunc (Ae Ij C7 Cn Dw Fu)
namespace OMA.S_mo_116040
section
open Set Filter Function Topology Polynomial
open scoped IntermediateField
lemma Sp{r s:H o}(h:(λz=>Za (Zb o) z r) =ᶠ[EA]
  (λz=>Za (Zb o) z s)):r=s:=by
 let p:=r.num*s.denom-s.num*r.denom;have a (q:o[X]) (d:q≠0):∀ᶠ z:o in EA,q.eval z≠0:=(q.finite_setOfPred_isRoot d).compl_mem_cofinite;have j:p=0:=by
  by_contra c;have ⟨z,b⟩:=(a p c |>.and ((a r.denom r.denom_ne_zero).and
   ((a s.denom s.denom_ne_zero).and h))).exists
  rcases b with ⟨f,g,i,e⟩;change r.num.eval z/r.denom.eval z=s.num.eval z/s.denom.eval z at e;apply f;simpa only[p,ND,EL,Y2] using (OE g i).mp e
 exact ((AN s.denom_ne_zero).mp (Y2.mp j)).trans
  (DZ s)
abbrev Aa(r:H o):W o->W o:=ZF r.num r.denom
lemma Je{P Q:o[X]}(a:Q≠0):(λz=>Za (Zb o) z (Az P Q)) =ᶠ[EA]
  λz=>P.eval z/Q.eval z:=by
 let r:=Az P Q;have b:r.num*Q=P*r.denom:=(AN a).mpr rfl;filter_upwards[(Q.finite_setOfPred_isRoot a).compl_mem_cofinite,(r.denom.finite_setOfPred_isRoot r.denom_ne_zero).compl_mem_cofinite] with z d hr;change r.num.eval z/r.denom.eval z=P.eval z/Q.eval z;have c:=Xc (λp:o[X]=>p.eval z) b;exact (OE hr d).mpr (by simpa using c)
lemma Mp{F G:W o->W o}(a:Xo F)(b:Xo G)(h:(λz:o=>F (W7 z)) =ᶠ[EA] λz=>G (W7 z)):F=G:=by
 apply IS.equalizer a b;funext z;exact OX
  ((a.comp BP).continuousAt.tendsto.mono_left ZC)
  ((b.comp BP).continuousAt.tendsto.mono_left ZC)
  (h.filter_mono (PS z))
lemma B3(r:H o):Xo (Aa r):=by
 by_cases a:0<Ae r;·exact Ad.B2 r.isCoprime_num_denom a
 ·have b:r.num.natDegree=0:=by rw[Ij] at a;omega
  have c:r.denom.natDegree=0:=by rw[Ij] at a;omega
  change Xo (ZF r.num r.denom);rw[F0 b c r.denom_ne_zero];exact Yk
lemma Ba{P Q:o[X]}(b:Xw P Q)(c:0< max P.natDegree Q.natDegree)(a:Q≠0):ZF P Q=Aa (Az P Q):=by
 apply Mp (Ad.B2 b c)
  (B3 _)
 let r:=Az P Q;filter_upwards[Je (P:=P) a,(Q.finite_setOfPred_isRoot a).compl_mem_cofinite,(r.denom.finite_setOfPred_isRoot r.denom_ne_zero).compl_mem_cofinite] with z d e hr;change (if Q.eval z=0 then W9 else W7 (P.eval z/Q.eval z))=(if r.denom.eval z=0 then W9 else W7 (r.num.eval z/r.denom.eval z));rw[Zg (show Q.eval z≠0 from e),Zg (show r.denom.eval z≠0 from hr)];exact Xc W7 d.symm
lemma Em:Injective Aa:=by intro r s h;apply Sp;filter_upwards[(r.denom.finite_setOfPred_isRoot r.denom_ne_zero).compl_mem_cofinite,(s.denom.finite_setOfPred_isRoot s.denom_ne_zero).compl_mem_cofinite] with z hr b;have a:=X9 h (W7 z);change (if r.denom.eval z=0 then W9 else W7 (r.num.eval z/r.denom.eval z))=(if s.denom.eval z=0 then W9 else W7 (s.num.eval z/s.denom.eval z)) at a;rw[Zg (show r.denom.eval z≠0 from hr),Zg (show s.denom.eval z≠0 from b)] at a;exact Xh a
lemma A6{P Q:o[X]}(a:Xw P Q)(b:0< max P.natDegree Q.natDegree):Q≠0:=by
 intro d;subst Q;have c:=isCoprime_zero_right.mp a;simp[UY c] at b
lemma Rm{r:H o}(hr:Ae r≠0){B:Set o}(b:B.Finite):{z:o | Za (Zb o) z r∈B}.Finite:=by
 have d:=r.denom.finite_setOfPred_isRoot r.denom_ne_zero;have c (y:o):{z:o | Aa r (W7 z)=W7 y}.Finite:=by
  exact (A2 r.isCoprime_num_denom (Nat.pos_of_ne_zero hr)
   (W7 y)).preimage Xh.injOn
 refine (d.union (b.biUnion (λy _=>c y))).subset ?_;intro z e;by_cases a:r.denom.eval z=0;·exact Or.inl a
 ·refine Or.inr (QP.mpr ⟨_,e,?_⟩);change (if r.denom.eval z=0 then W9 else
   W7 (r.num.eval z/r.denom.eval z))=_
  rw[Zg a];rfl
lemma Bc(r q:H o)(l:Ae q≠0):Aa (C7 r q)=Aa r∘Aa q:=by
 let d:=max r.num.natDegree r.denom.natDegree;let A:=Z1 ![q.num,q.denom] (r.num.homogenize d);let B:=Z1 ![q.num,q.denom] (r.denom.homogenize d);have k:Az A B=C7 r q:=by rw[show C7 r q= aeval q r.num/aeval q r.denom from rfl,Rv q.denom_ne_zero];simp only[Az,DZ]
 have c:∀ᶠ z:o in EA,q.denom.eval z≠0:=(q.denom.finite_setOfPred_isRoot q.denom_ne_zero).compl_mem_cofinite;have e:∀ᶠ z:o in EA,r.denom.eval (q.num.eval z/q.denom.eval z)≠0:=(Rm l
   (r.denom.finite_setOfPred_isRoot r.denom_ne_zero)).compl_mem_cofinite
 have g (z:o) (b:q.denom.eval z≠0)
  (j:r.denom.eval (q.num.eval z/q.denom.eval z)≠0):B.eval z≠0:=by
  rw[Jt (Zh _ _) b];exact Zd j (Ye _ b)
 have i:B≠0:=by have ⟨z,n,p⟩:=(c.and e).exists;intro h;exact g z n p (by simp[h])
 apply Mp (B3 _)
  ((B3 _).comp (B3 _))
 have m:∀ᶠ z:o in EA,(C7 r q).denom.eval z≠0:=((C7 r q).denom.finite_setOfPred_isRoot
   (C7 r q).denom_ne_zero).compl_mem_cofinite
 filter_upwards[c,e,m,Je (P:=A) i]
  with z a s t f
 change (if (C7 r q).denom.eval z=0 then W9 else
  W7 ((C7 r q).num.eval z/(C7 r q).denom.eval z))= Aa r (if q.denom.eval z=0 then W9 else
   W7 (q.num.eval z/q.denom.eval z))
 rw[Zg t,Zg a];change W7 ((C7 r q).num.eval z/(C7 r q).denom.eval z)=(if r.denom.eval (q.num.eval z/q.denom.eval z)=0 then W9 else
   W7 (r.num.eval (q.num.eval z/q.denom.eval z)/
    r.denom.eval (q.num.eval z/q.denom.eval z)))
 rw[Zg s];apply Xc W7;rw[k] at f;rw[show (C7 r q).num.eval z/(C7 r q).denom.eval z= A.eval z/B.eval z from f];rw[Jt (AM _ _) a,Jt (Zh _ _) a,mul_div_mul_right _ _ (Ye _ a)]
lemma P1{P Q R T H K:o[X]}(e:Xw P Q)(m:0< max P.natDegree Q.natDegree)(f:Xw R T)(i:0< max R.natDegree T.natDegree)(d:Xw H K)(g:0< max H.natDegree K.natDegree)(h:Semiconj (ZF H K) (ZF P Q) (ZF R T)):max P.natDegree Q.natDegree=max R.natDegree T.natDegree:=by
 let a:=Az P Q;let b:=Az R T;let c:=Az H K;have k:=A6 e m;have l:=A6 f i;have j:=A6 d g;have q:Ae a=max P.natDegree Q.natDegree:=B0 e k;have r:=B0 f l;have s:Ae c=max H.natDegree K.natDegree:=B0 d j;have p:C7 c a=C7 b c:=by apply Em;rw[Bc c a (by omega:Ae a≠0),Bc b c (by omega:Ae c≠0)];rw[<- Ba e m k,← Ba f i l,<- Ba d g j];exact funext h
 have n:=Xc Ae p;rw[Cn _ (by omega:Ae a≠0),Cn _ (by omega:Ae c≠0),Z3
   (Ae b) (Ae c)] at n
 exact q.symm.trans ((Nat.eq_of_mul_eq_mul_left (by omega) n).trans r)
open Ad
open scoped Manifold ContDiff
local instance:Xf o (W o):=Ad.chartedSpace
lemma F6{P Q:o[X]}(d:Xw P Q)(h:0< max P.natDegree Q.natDegree):DP (ZF P Q):=by
 let F:=ZF P Q;apply isOpenMap_iff_nhds_le.mpr;intro x;have ⟨b,f⟩:=Ci x;have ⟨c,a⟩:=Ci (F x);let e:=chart b;let k:=chart c;let g:o->o:=k∘F∘e.symm;have i:=e.left_inv f;have p:Xd o g (e x):=Ed d h (b:=b) (c:=c) (z:=e x)
  (by change F (e.symm (e x))∈k.source;rw[i];exact a)
 have q:=Ad.B2 d h;have l:=(q.continuousAt.tendsto.comp (e.tendsto_symm f)).eventually (k.open_source.mem_nhds a);have t:¬ ∀ᶠ z in 𝓝 (e x),g z=g (e x):=by
  intro j;let H:o->W o:=F∘e.symm;have m:(H ⁻¹' {H (e x)}).Finite:=by
   change (e.symm ⁻¹' (F ⁻¹' {H (e x)})).Finite;have s:Injective e.symm:=by rw[<- injOn_univ,<- Jd b,<- BH];exact e.symm.injOn
   exact (A2 d h (H (e x))).preimage s.injOn
  apply Ef m;filter_upwards[j,l] with z w u;exact k.injOn u (by change F (e.symm (e x))∈_;rw[i];exact a) w
 have r:=Eh p t;have v:g (e x)=k (F x):=by simp only[g,comp_apply,i]
 have n:k.symm∘g =ᶠ[𝓝 (e x)] F∘e.symm:=by filter_upwards[l] with z j;exact k.left_inv j
 rw[<- e.symm_map_nhds_eq f,Yh,<- CF n,← Yh,r,v,k.symm_map_nhds_eq a]
lemma La{P Q:o[X]}(a:Xw P Q)(b:0< max P.natDegree Q.natDegree):Surjective (ZF P Q):=by
 have d:=(F6 a b).isOpen_range;have c:=(YJ (Ad.B2 a b)).isClosed;exact range_eq_univ.mp (IsClopen.eq_univ ⟨c,d⟩ (VV _))
lemma Db(e:W8 o ≃ₜ W8 o)(R:Yl ZM ZM ω e):Yl ZM ZM ω e.symm:=by
 intro x;let y:=e.symm x;let b:=Ad.Hq y;let c:=Ad.Hq x;let E:=chart b;let K:=chart c;have p:=Ad.Dv y;have i:=Ad.Dv x;have m:e y=x:=e.apply_symm_apply x;let g:o->o:=K∘e∘E.symm;let L:o->o:=E∘e.symm∘K.symm;have t:=E.left_inv p;have J:=K.left_inv i;have v:g (E y)=K x:=by simp only[g,comp_apply,t,m]
 have j:L (K x)=E y:=by simp only[L,comp_apply,J,y]
 have I:Xd o g (E y):=Ek (R _) c
  (by change e (E.symm (E y))∈K.source;rw[t,m];exact i)
 have W:∀ᶠ w in 𝓝 (E y),e (E.symm w)∈K.source:=by have z:=e.continuous.continuousAt.tendsto.comp (E.tendsto_symm p);rw[m] at z;exact z.eventually (K.open_source.mem_nhds i)
 have C:¬ ∀ᶠ w in 𝓝 (E y),g w=g (E y):=by
  have H:((λw:o=>w) ⁻¹' {E y}).Finite:=by simp
  intro h;apply Ef H;filter_upwards[h,W] with w d Y;have X:=K.injOn Y i (d.trans v);have h:=e.injective (X.trans m.symm);have Z:w∈E.target:=by rw[Jd];exact Z0 _
  exact (E.right_inv Z).symm.trans (Xc E h)
 have ⟨n,u,V,l,a0,q,T⟩:=D4 I C;have s:∀ᶠ w in 𝓝 (K x),e.symm (K.symm w)∈E.source:=(e.symm.continuous.continuousAt.tendsto.comp (K.tendsto_symm i)).eventually
   (E.open_source.mem_nhds p)
 have k:∀ᶠ w in 𝓝 (K x),X5 L w:=by
  filter_upwards[s] with w d;have r:w∈K.target:=by rw[Jd];exact Z0 _
  have Q:=(e.symm.continuous.continuousAt (x:=K.symm w)).comp (K.symm.continuousAt r);have F:X5 E ((e.symm∘K.symm) w):=E.continuousAt d;exact F.comp Q
 have G:g∘ L =ᶠ[𝓝 (K x)] id:=by
  filter_upwards[s] with w d;change K (e (E.symm (E (e.symm (K.symm w)))))=w;have r:w∈K.target:=by rw[Jd];exact Z0 _
  rw[E.left_inv d,e.apply_symm_apply,K.right_inv r]
 have N:Xd o (u∘ L) (K x):=by
  apply E0 (f:=λw:o=>w-K x)
   (Ya.sub Xx) V
  ·have a:=k.self_of_nhds.tendsto;rw[j] at a;filter_upwards[k,a.eventually l.eventually_analyticAt] with w d P;exact P.continuousAt.comp d
  ·have a:=k.self_of_nhds.tendsto;rw[j] at a;filter_upwards[a.eventually T,G] with w A B;change g (L w)=w at B;rw[v,B] at A;exact eq_sub_of_add_eq' A.symm
 let U:=l.hasStrictDerivAt.localInverse _ _ _ q;have O:=l.analyticAt_localInverse q;have S:=l.hasStrictDerivAt.eventually_left_inverse q;have a:=k.self_of_nhds.tendsto;rw[j] at a;have M:Xd o L (K x):=by
  have D:Xd o U ((u∘ L) (K x)):=by simpa only[Y1,j] using O
  exact (D.comp N).congr (a.eventually S)
 exact De e.symm.continuous.continuousAt M
lemma Sa:Aa (EP:H o)=id:=by
 funext z;cases z with
 | infty=>
  change ZF (EP:H o).num (EP:H o).denom W9=_
  simp[ZF,id]
  rfl
 | coe x=>
  change ZF (EP:H o).num (EP:H o).denom (W7 x)=_
  simp[ZF,id]
  rfl
lemma Nr{P Q:o[X]}(b:Xw P Q){z:o}(c:P.eval z=0):Q.eval z≠0:=by
 intro d;have ⟨A,B,h⟩:=b;have a:=Xc (JQ z) h;simp only[TW,EL,c,d,NV,KE,eval_one] at a;exact PA a
lemma R8{P Q:o[X]}(c:Xw P Q)(g:0< max P.natDegree Q.natDegree):P.derivative*Q-P*Q.derivative≠0:=by
 intro h;have d:=Y2.mp h;by_cases e:P.natDegree=0
 ·have f:Q.natDegree≠0:=by omega
  have b:=YU.mpr f;have a:=c.symm.dvd_of_dvd_mul_left
   (d▸FW Q P.derivative)
  exact (not_le_of_gt (WV f)) (CW a b)
 ·have b:P.derivative≠0:=YU.mpr e;have a:=c.dvd_of_dvd_mul_right
   (d.symm▸AT P Q.derivative)
  exact (not_le_of_gt (WV e)) (CW a b)
lemma Ot{p:o[X]}(h:∀ z,p.IsRoot z->¬ p.derivative.IsRoot z):p.Separable:=by
 rw[separable_def,<- KR,VR];by_contra b;have ⟨z,a⟩:=HZ _ b;exact h z (a.dvd (LH _ _)) (a.dvd (KY _ _))
def Al(g:H o):W o->o[X]
 | W9=>g.denom
 | W7 y=>g.num-C y*g.denom
def Ac(g:H o)(z:W o):O:=let p:=Al g (Aa g z)
 match z with
 | W9=>Ae g-p.natDegree
 | W7 x=>p.rootMultiplicity x
def Ct(g:H o):o[X]:=g.num.derivative*g.denom-g.num*g.denom.derivative
lemma Es(P Q:o[X])(c:o):(P-C c*Q).derivative*Q-(P-C c*Q)*Q.derivative= P.derivative*Q-P*Q.derivative:=by rw[derivative_sub,derivative_C_mul];ring
lemma Do{g:H o}(a:0<Ae g):Ct g≠0:=R8 g.isCoprime_num_denom a
lemma Bg{g:H o}(a:0<Ae g)(y:W o):Al g y≠0:=by
 cases y with
 | infty=>exact g.denom_ne_zero
 | coe y=>
  intro h
  change g.num-C y*g.denom=0 at h
  apply Do a
  rw[Ct,<- Es _ _ y,h]
  simp
lemma Bq(g:H o)(x:o)(y:W o):(Al g y).IsRoot x↔Aa g (W7 x)=y:=by
 cases y with
 | infty=>
  change g.denom.eval x=0↔(if g.denom.eval x=0 then W9 else
    W7 (g.num.eval x/g.denom.eval x))=W9
  split_ifs with h<;>simp_all
 | coe y=>
  change (g.num-C y*g.denom).eval x=0↔(if g.denom.eval x=0 then W9 else
    W7 (g.num.eval x/g.denom.eval x))=W7 y
  rw[ND,EL,IJ,Y2]
  by_cases a:g.denom.eval x=0
  ·rw[EV a,a,NV];exact ⟨λc=>(Nr g.isCoprime_num_denom c a).elim,λb=>(X7 _ b).elim⟩
  ·rw[Zg a];exact ⟨λh=>Xc W7 ((CX a).mpr h),λh=>(CX a).mp (Xh h)⟩
lemma H0{P Q:o[X]}{x:o}(b:P≠0)(hx:P.IsRoot x)(j:Q.eval x≠0):(P.derivative*Q-P*Q.derivative).rootMultiplicity x=P.rootMultiplicity x-1:=by
 have ⟨A,c,e⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P b x;have m:=(JT b).mpr hx;let k:=P.rootMultiplicity x-1;let L:=(X-C x:o[X]);have i:P=L^(k+1)*A:=by rw[show k+1=P.rootMultiplicity x by dsimp only[k];omega];exact c
 let B:=(C ((k:o)+1)*A+L*A.derivative)*Q-L*A*Q.derivative;have a:B.eval x≠0:=by
  have d:A.eval x≠0:=λh=>e (GA.mpr h);have g:(k:o)+1≠0:=by exact_mod_cast (Nat.succ_ne_zero k)
  simp[B,L,d,j,g]
 have f:B≠0:=λh=>a (by simp[h]);have l:P.derivative*Q-P*Q.derivative=B*L^k:=by rw[i,derivative_mul,derivative_pow_succ,show L.derivative=1 by simp[L],HH,XF];ring
 rw[l];rw[rootMultiplicity_mul_X_sub_C_pow f,MN a,KK]
lemma E6{g:H o}(f:0<Ae g)(x:o):Ac g (W7 x)-1=(Ct g).rootMultiplicity x:=by
 let P:=g.num;let Q:=g.denom;by_cases b:Q.eval x=0;·have d:P.eval x≠0:=Nr g.isCoprime_num_denom.symm b;have c:=(Bq g x W9).mp b;change (Al g (Aa g (W7 x))).rootMultiplicity x-1=(P.derivative*Q-P*Q.derivative).rootMultiplicity x;rw[c];rw[show P.derivative*Q-P*Q.derivative= -(Q.derivative*P-Q*P.derivative) by ring];rw[<- UN (a:=x) (-(Q.derivative*P-Q*P.derivative)),roots_neg,UN];exact (H0 g.denom_ne_zero b d).symm
 ·let y:=P.eval x/Q.eval x;let S:=P-C y*Q;have c:Aa g (W7 x)=W7 y:=Zg b;have e:=Bg f (W7 y);have h:=(Bq g x (W7 y)).mpr c;change (Al g (Aa g (W7 x))).rootMultiplicity x-1=(P.derivative*Q-P*Q.derivative).rootMultiplicity x;rw[c,<- Es P Q y];exact (H0 e h b).symm
lemma Dk(g:H o)(y:W o):(Al g y).natDegree<=Ae g:=by
 cases y with
 | infty=>exact Zh _ _
 | coe y=>
  exact (natDegree_sub_le _ _).trans (QO GM (YZ y g.denom))
lemma Tg{g:H o}(a:0<Ae g):g.num≠0:=by apply RatFunc.num_ne_zero;intro h;rw[h,<- NU (UK:o →+* H o),RatFunc.Ww] at a;omega
lemma C5{g:H o}(b:0<Ae g)(y:W o):(Al g y).natDegree<Ae g↔ Aa g W9=y:=by
 let d:=Ae g;let p:=Al g y;have e:p.natDegree<d↔p.coeff d=0:=by
  refine ⟨SY,λh=>BL (Dk g y) ?_⟩;intro i;have c:p.coeff p.natDegree=0:=by rwa[i]
  exact (Zl.mpr (Bg b y)) c
 change p.natDegree<d↔ZF g.num g.denom Option.none=y;rw[e,Ad.Lf b];have f:g.num.coeff d≠0∨g.denom.coeff d≠0:=Ad.Q2 b;cases y with
 | infty=>
  change g.denom.coeff d=0↔Ad.B7 (g.num.coeff d) (g.denom.coeff d)=_
  simp[Ad.B7]
 | coe y=>
  change (g.num-C y*g.denom).coeff d=0↔ Ad.B7 (g.num.coeff d) (g.denom.coeff d)=W7 y
  rw[coeff_sub,coeff_C_mul,Y2]
  by_cases a:g.denom.coeff d=0
  ·simp[Ad.B7,a,f.resolve_right (λh=>h a)]
  ·have h:g.num.coeff d/g.denom.coeff d=y↔g.num.coeff d=y*g.denom.coeff d:=CX a;simpa[Ad.B7,a] using h.symm
lemma Aw{g:H o}(a:0<Ae g)(z:W o):0<Ac g z:=by
 cases z with
 | infty=>
  exact Nat.sub_pos_of_lt ((C5 a _).mpr rfl)
 | coe x=>
  exact (JT (Bg a _)).mpr
   ((Bq g x _).mpr rfl)
lemma L7{g:H o}(b:0<Ae g){A:Type*}[Infinite A]{j:A->o}(l:Injective j):∃ y:A,let p:=Al g (W7 (j y))
  p.natDegree=Ae g/\p.Separable∧ Aa g W9≠W7 (j y):=by
 let F:=Aa g;let k:=W7∘j;let B:=XC (F W9) ((F∘W7) '' {z | (Ct g).IsRoot z});have e:B.Finite:=(((Ct g).finite_setOfPred_isRoot
  (Do b)).image _).insert _
 obtain ⟨_,⟨y,rfl⟩,c⟩:=(FI (Xh.comp l)).exists_notMem_finite e;let p:=Al g (k y);have a:F W9≠k y:=by intro h;apply c;change k y∈B;rw[<- h];exact GV _ _
 have f:=(Dk g _).antisymm
   (OI.mp ((C5 b _).not.mpr a))
 refine ⟨y,f,Ot λz d i=> ?_,a⟩;apply c;refine AO _ ⟨z,?_,(Bq g z _).mp d⟩;rw[Ct,<- Es _ _ (j y)];change (p.derivative*g.denom-p*g.denom.derivative).eval z=0;simp[show p.eval z=0 from d,show p.derivative.eval z=0 from i]
lemma B9(r:H o)(e:Ae r≠0)(f:Injective (Aa r)):Ae r=1:=by
 have c:=Nat.pos_of_ne_zero e;have ⟨y,a,b,_⟩:=L7 c (j:=id) injective_id;let p:=Al r (W7 y);change p.natDegree=Ae r at a;change p.Separable at b;have d:p.roots.toFinset.card<=1:=by
  apply Finset.card_le_one_iff_subsingleton.mpr;intro z k w g;have h (x:o) (i:x∈p.roots.toFinset):Aa r (W7 x)=W7 y:=(Bq r x _).mp
    ((mem_roots (Bg c _)).mp (BA.mp i))
  exact Xh (f ((h z k).trans (h w g).symm))
 rw[MQ (PH b),← (AZ p).natDegree_eq_card_roots,a] at d;omega
local instance:Xf o (W o):=Ad.chartedSpace
lemma Ma{r:H o}(hr:Ae r≠0):DP (Aa r):=F6 r.isCoprime_num_denom (Nat.pos_of_ne_zero hr)
lemma Ml{V:Set o}{P Q:o[X]}{S:o->o}(q:Xw P Q)(A:0< max P.natDegree Q.natDegree)(hV:X1 V)(r:Xu o S V)(e:W o ≃ₜ At V P Q S)(u v:Xe o)(E:Ae u≠0)(I:(λz=>(An V P Q S (e z)).1)=Aa u)(J:(λz=>(An V P Q S (e z)).2)=Aa v):o⟮u,v⟯ = ⊤ :=by
 let L:=o⟮u,v⟯;have j:u∈L:=HQ o u v;have k:v∈L:=HO o u v;have f:L≠ ⊥ :=by intro h;have F:u∈(⊥ : Yi o (Xe o)):=h▸j;have ⟨a,t⟩:=LU.mp F;exact E ((Dw u).mpr ⟨a,by simpa only[QI] using t.symm⟩)
 let w:=MX L;have s:L= o⟮w⟯ :=JX;have i:Ae w≠0:=by intro h;exact LM f ((Dw w).mp h)
 let d:=(Zu f).symm ⟨u,j⟩;let c:=(Zu f).symm ⟨v,k⟩;have l:C7 d w=u:=by have b:=Xc X8 ((Zu f).apply_symm_apply ⟨u,j⟩);rw[CS] at b;exact b
 have p:C7 c w=v:=by have b:=Xc X8 ((Zu f).apply_symm_apply ⟨v,k⟩);rw[CS] at b;exact b
 have m:Aa u=Aa d∘Aa w:=l▸Bc d w i;have n:Aa v=Aa c∘Aa w:=p▸Bc c w i;let g:=Aa w∘e.symm;let h:=λz=>(Aa d z,Aa c z);have B:An V P Q S=h∘g:=by
  funext x;have b:=e.apply_symm_apply x;refine DM ?_ ?_;·change (An V P Q S x).1=(Aa d∘Aa w) (e.symm x);rw[<- m,<- I];exact Xc (λy=>(An V P Q S y).1) b.symm
  ·change (An V P Q S x).2=(Aa c∘Aa w) (e.symm x);rw[<- n,<- J];exact Xc (λy=>(An V P Q S y).2) b.symm
 have C:Injective g:=Jk q A hV r
  ((B3 w).comp e.symm.continuous)
  ((Ma i).comp e.symm.isOpenMap) B
 have D:Injective (Aa w):=by intro x y H;apply e.injective;apply C;simpa only[g,comp_apply,e.symm_apply_apply] using H
 have G:=B9 w i D;exact s.trans (CG.mp
  ((Fu w).symm.trans G))
local instance:Xf o (W o):=Ad.chartedSpace
lemma Il{X Y:Type*}[Xb X][Xb Y][Xf o X][Xf o Y][Xr L ω X][Xr L ω Y]{f:X->Y}(j:Yl L L ω f){x:X}{a:ZD X o}{b:ZD Y o}(d:a∈atlas o X)(h:b∈atlas o Y)(hx:x∈a.source)(k:f x∈b.source):Xd o (b∘f∘a.symm) (a x):=by
 have e:Zq L L ω a.symm (a x):=Zm (FR d) (a.map_source hx);have c:Zq L L ω b (f x):=AB (FR h) k;have l:=(j _).comp _ e;have i:=Xc f (a.left_inv hx);rw[<- i] at c;have g:=c.comp (a x) l;exact (AC.mp g).analyticAt
lemma Se{X:Type*}[Xb X][Xf o X][Xr ZM ω X]{R:X->X}(j:Xo R)(t:∀ x,Xd o
  ((Xa o)∘ZJ o (R x)∘R∘(ZJ o x).symm) (ZJ o x x))(e:CK ZM ZM (W o) X ω):Yl ZM ZM ω (Zf (Xa o)∘e.symm∘R∘e):=by
 let:Xr ZM ω (W o):=Ad.isManifold;let s:=Zf (Xa o);let F:=s∘e.symm∘R∘e;have K:=Complex.conjCLE.toHomeomorph.onePointCongr.continuous;have v:=K.comp (e.symm.contMDiff.continuous.comp (j.comp e.contMDiff.continuous));intro p;let x:=e p;let y:=R x;let a:=ZJ o p;let b:=ZJ o x;let c:=ZJ o y;let k:=Ad.chart (Ad.Hq (F p));have d:=ZI o p;have h:=ZI o x;have l:=ZI o y;have I:=Ad.Dv (F p);have J:e.symm y∈k.source:=by apply (Ad.Nq _ _).mp;exact I
 let f:=b∘e∘a.symm;let g:=(Xa o)∘c∘R∘b.symm;let H:=k∘e.symm∘c.symm;have C:=Il e.contMDiff (chart_mem_atlas o p) (chart_mem_atlas o x) d h;have m:f (a p)=b x:=by simp only[f,comp_apply,a.left_inv d,x]
 have D:=t x;have E:g (b x)=Xa o (c y):=by simp only[g,comp_apply,b.left_inv h,y]
 have w:=Il e.symm.contMDiff
  (chart_mem_atlas o y) (show k∈range chart from Xq _) l J
 have L:Xd o ((Xa o)∘H∘(Xa o)) (g (b x)):=by rw[E];exact Iz w
 have G:=(m.symm▸D).comp C;have A:Xd o ((Xa o)∘H∘(Xa o)) ((g∘f) (a p)):=by rwa[comp_apply,m]
 apply De (f:=F) v.continuousAt;change Xd o (k∘F∘a.symm) (a p);apply (A.comp G).congr;have i:=e.contMDiff.continuous.continuousAt.tendsto.comp (a.tendsto_symm d);have u:=j.continuousAt.tendsto.comp i;filter_upwards[i.eventually (b.open_source.mem_nhds h),u.eventually (c.open_source.mem_nhds l)] with z n r;change e (a.symm z)∈b.source at n;change R (e (a.symm z))∈c.source at r;have B (q:W o):k (s q)=Xa o (k q):=Ad.Wb _ q;simp only[H,g,f,F,comp_apply,b.left_inv n,Xy,c.left_inv r,B]
lemma Ii{γ:Z->o}(b:ZE γ){A B C D:Z}(k:A≠0)(h:∀ t,A*BT (γ t)+B*(γ t).re+C*(γ t).im=D):IsCircle (range γ):=by
 let c:o:=⟨-B/(2*A),-C/(2*A)⟩;have l:=Z4.mpr λt↦
  (b.1 t (Z0 t)).continuousAt
 have d (t:Z):‖γ t-c‖=‖γ 0-c‖:=by
  have a:A*‖γ t-c‖^2=A*‖γ 0-c‖^2:=by
   rw[HA,HA];have e (z:o):A*BT (z-c)= A*BT z+B*z.re+C*z.im+A*BT c:=by simp only[EK,LD,PE,c];field_simp;ring
   rw[e,e,h,h]
  have q:=KH k a;nlinarith[Yg (γ t-c),Yg (γ 0-c)]
 have hr:0<‖γ 0-c‖:=by
  apply Zw.mpr;intro f;have i:=d (1/2);rw[f,SB,norm_eq_zero] at i;have n:=(Y2.mp f).trans (Y2.mp i).symm;have a:=b.2.2.1 (show 0∈Ico (0:Z) 1 by norm_num)
   (show 1/2∈Ico (0:Z) 1 by norm_num) n
  norm_num at a
 refine ⟨c,‖γ 0-c‖,hr,?_⟩;have j:=Qx (g:=λt=>γ t-c)
  (l.sub Yk) (λt=>Xc (· - c) (b.2.1 t))
  (λs m t p a=>b.2.2.1 m p (sub_left_inj.mp a)) hr d
 ext z;have a:z-c∈range (λt=>γ t-c)↔z∈range γ:=by simp
 rw[<- a,j];rfl
lemma Ih{γ:Z->o}(g:ZE γ){P Q:o[X]}(j:max P.natDegree Q.natDegree<=1)(q:∀ t,ZF P Q (W7 (γ t))=W7 (Xa o (γ t))):IsCircle (range γ):=by
 rw[max_le_iff] at j;obtain ⟨a,b,rfl⟩:=CH j.2;obtain ⟨c,d,rfl⟩:=CH j.1;have k (t:Z):(a*γ t+b)*Xa o (γ t)=c*γ t+d:=by
  have f:=q t;change (if (C a*X+C b).eval (γ t)=0 then none else
   Zr ((C c*X+C d).eval (γ t)/(C a*X+C b).eval (γ t)))= Zr (Xa o (γ t)) at f
  have r:(C a*X+C b).eval (γ t)≠0:=by
   intro E;have B:(none:Option o)=Zr (Xa o (γ t)):=by simpa only[EV E] using f
   cases B
  rw[Zg r] at f;have z:=(CX r).mp (MW f);simpa only[TW,EL,IJ,SK,Z3 (Xa o (γ t))] using z.symm
 have x:a≠0:=by
  rintro rfl;have p:b≠0:=by
   rintro rfl;have f:=q 0;have v:ZF (C c*X+C d) (C (0:o)*X+C 0) (W7 (γ 0))= W9:=by change (if (C (0:o)*X+C 0).eval (γ 0)=0 then none else _)=(none:Option o);simp
   rw[v] at f;exact X7 _ f
  have i (t:Z):Xa o (γ t)=(c/b)*γ t+d/b:=by
   have e:b*Xa o (γ t)=c*γ t+d:=by simpa using k t
   calc
    _=(c*γ t+d)/b:=(TV p).mpr (by simpa only[Z3 b] using e)
    _=_:=by rw[add_div,mul_div_right_comm]
  have y:c≠0:=by
   rintro rfl;have m:=i 0;have n:=i (1/2);simp only[zero_div,PV] at m n;have w:Injective (Xa o):=Zt Xy;have e:=w (m.trans n.symm);have u:=g.2.2.1 (show 0∈Ico (0:Z) 1 by norm_num)
    (show 1/2∈Ico (0:Z) 1 by norm_num) e
   norm_num at u
  exact Jp (DS.mp g.1.continuousOn)
   g.2.1 g.2.2.1 (JK y p) i
 have D (t:Z):a.re*BT (γ t)+(b.re-c.re)*(γ t).re+(b.im+c.im)*(γ t).im=d.re:=by have e:=Xc MU (k t);simp only[PD,PC,VD,VC,OK,OJ] at e;rw[EK];linear_combination e
 have A (t:Z):a.im*BT (γ t)+(b.im-c.im)*(γ t).re+(-b.re-c.re)*(γ t).im=d.im:=by have e:=Xc SN (k t);simp only[PD,PC,VD,VC,OK,OJ] at e;rw[EK];linear_combination e
 by_cases l:a.re=0;·have s:a.im≠0:=λh=>x (IZ (by simpa using l) (by simpa using h));exact Ii g s A
 ·exact Ii g l D
local instance:Xf o (W o):=Ad.chartedSpace
lemma Cj{r:H o}(d:Ae r=1):Injective (Aa r):=by
 have hr:Ae r≠0:=by omega
 have c:=CG.mp
  ((Fu r).symm.trans d)
 have a:(EP:H o)∈o⟮r⟯ :=by rw[c];exact LV
 let e:=RatFunc.algEquivOfTranscendental r
  (r.transcendental_of_ne_C (mt (Dw r).mpr hr))
 let s:=e.symm ⟨EP,a⟩;have f:C7 s r=EP:=by rw[RatFunc.Fi s hr];exact Xc X8 (e.apply_symm_apply ⟨EP,a⟩)
 have h:=Bc s r hr;rw[f,Sa] at h;have b:LeftInverse (Aa s) (Aa r):=by intro x;exact X9 h.symm x
 exact b.injective
lemma Ka{V:Set o}{P Q a b:o[X]}{S:o->o}{γ:Z->o}(h:Xw P Q)(k:0< max P.natDegree Q.natDegree)(Y:IsAnalyticJordanCurve γ)(hV:X1 V)(i:Xu o S V)(H:range γ⊆V)(F:∀ z∈range γ,S z=Xa o z)(r:V ≃ₜ V)(hr:∀ z:V,(r z:o)=Xa o (S z))(jU:Involutive r)(c:Xw a b)(C:max a.natDegree b.natDegree=1):let:=A5 h k hV i
 ∀ (e:CK 𝓘(o) 𝓘(o) (W8 o) (At V P Q S) ω),(λz=>(An V P Q S (e z)).1)=evalRat a b→ IsCircle (range γ):=by
 intro b0 e w;let π:=An V P Q S;let f:W8 o->W8 o:=λz=>(π (e z)).1;let g:W8 o->W8 o:=λz=>(π (e z)).2;have m:f=evalRat a b:=w;have d:0< max a.natDegree b.natDegree:=by omega
 have l:=A6 c d;have T:=(B0 c l).trans C;have u:Injective f:=by change Injective (λz=>(An V P Q S (e z)).1);rw[w,Ba c d l];exact Cj T
 have M:=m.symm▸F6 c d;have s:=(G1 h k hV i).comp e.contMDiff;have N:=m.symm▸La c d;let A:=(CZ f ⟨u,N⟩).toHomeomorphOfContinuousOpen s.continuous M;have E:=Db A s;let R:=Bo P Q r hr jU;have a0 (x:At V P Q S):(π (R x)).1= Zf (Xa o) (π x).2:=rfl;have K:Injective g:=by
  intro x y I;have O:f (e.symm (R (e x)))=f (e.symm (R (e y))):=by simpa only[f,e.apply_symm_apply,a0] using Xc (Zf (Xa o)) I
  exact e.injective ((E4 r hr jU).injective
   (e.symm.injective (u O)))
 have G:=((Gs h k hV i).comp e.contMDiff).comp E;have n:=K.comp A.symm.injective;have ⟨U,W,j,v,p⟩:=Bl G
  ⟨W9,W7 0,n.ne (X7 0)⟩
 let B:=Az U W;have q:=A6 j v;have d0:Ae B=max U.natDegree W.natDegree:=B0 j q;have D:=p.trans (Ba j v q);have L:=D▸n;have c0:=B9 B (by omega) L;refine Ih Y (P:=U) (Q:=W) (by omega) ?_;intro t;rw[<- p];let x:=B4 P Q S H t;let z:=e.symm x;have J:A z=W7 (γ t):=by change (π (e (e.symm x))).1=_;rw[e.apply_symm_apply];rfl
 rw[<- J];change g (A.symm (A z))=_;rw[A.symm_apply_apply];change (π (e (e.symm x))).2=_;rw[e.apply_symm_apply];exact Xc W7 (F _ (Xq t))
open scoped nonZeroDivisors
local instance:Xf o (W o):=Ad.chartedSpace
abbrev Ag:W o->W o:=Zf (t o)
lemma By:ZG Ag:=by
 intro z;cases z with
 | infty=>rfl
 | coe z=>exact Xc W7 (Xy z)
lemma S3{a b c d:o}(h:a*d-b*c≠0):Xw (C a*X+C b) (C c*X+C d):=by
 let e:=a*d-b*c;have f:C (-c)*(C a*X+C b)+C a*(C c*X+C d)=C e:=by simp only[e,map_neg,SA,DE];ring
 refine ⟨C e⁻¹*C (-c),C e⁻¹*C a,?_⟩;rw[Y8,Y8,<- mul_add,f,<- DE,QM h,JM]
lemma P9{a b c d:o}(h:a*d-b*c≠0):max (C a*X+C b).natDegree (C c*X+C d).natDegree=1:=by
 apply DD (max_le YO YO);by_cases e:c=0
 ·have f:a≠0:=by rintro rfl;simp[e] at h
  exact (NW f).symm.le.trans (AM _ _)
 ·exact (NW e).symm.le.trans (Zh _ _)
def Hn{a b c d:o}(h:a*d-b*c≠0):CK L L (W o) (W o) ω:=by
 let P:=C a*X+C b;let Q:=C c*X+C d;have f:Xw P Q:=S3 h;have k:max P.natDegree Q.natDegree=1:=P9 h;have g:0< max P.natDegree Q.natDegree:=k.symm▸Nat.zero_lt_one;have j:=A6 f g;have l:Injective (ZF P Q):=by
  rw[Ba f g j];exact Cj
   ((B0 f j).trans k)
 have i:=Ad.Bt f g;let e:=(CZ (ZF P Q) ⟨l,La f g⟩)
  |>.toHomeomorphOfContinuousOpen i.continuous (F6 f g)
 exact ⟨e.toEquiv,i,Db e i⟩
lemma T8{a b c d:o}(h:a*d-b*c≠0)(z:W o):Hn h z=ZF (C a*X+C b) (C c*X+C d) z:=rfl
lemma Fw{a b c d:o}(h:a*d-b*c≠0)(z:o):Hn h (W7 z)= if c*z+d=0 then W9 else W7 ((a*z+b)/(c*z+d)):=by
 change (if (C c*X+C d).eval z=0 then W9 else
  W7 ((C a*X+C b).eval z/(C c*X+C d).eval z))=_
 rw[TW,EL,IJ,SK,IJ,TW,EL,IJ,SK,IJ]
lemma Rs{a b c d:o}(h:a*d-b*c≠0)(f:c≠0):Hn h W9=W7 (a/c):=by
 change (if (C c*X+C d).natDegree<(C a*X+C b).natDegree then W9
  else if (C a*X+C b).natDegree=(C c*X+C d).natDegree then
   W7 ((C a*X+C b).leadingCoeff/(C c*X+C d).leadingCoeff)
  else W7 0)=_
 rw[NW f,YK f];by_cases e:a=0;·simp[e]
 ·simp[NW e,YK e]
lemma Iw{x y z:o}(f:x≠y)(g:x≠z)(i:y≠z):∃ e:CK L L (W o) (W o) ω,e (W7 0)=W7 x∧ e (W7 1)=W7 y∧ e W9=W7 z:=by
 have a:=EY.mpr f.symm;have c:=EY.mpr i.symm;have b:=EY.mpr g.symm;have h:(z*(y-x))*(z-y)-(x*(z-y))*(y-x)≠0:=by convert Zd (Zd b a) c using 1;ring
 refine ⟨Hn h,?_,?_,?_⟩;·rw[Fw];simp[c]
 ·rw[Fw];have d:y-x+(z-y)=z-x:=by ring
  simp only[HH,d,Zg b];apply Xc W7;apply (CX b).mpr;ring
 ·rw[Rs h a];simp[a]
lemma M0{F:W8 o->W8 o}(r:Yl 𝓘(o) 𝓘(o) ω F)(l:Injective F)(n:F (W7 0)=W7 0)(y:F (W7 1)=W7 1)(c:F W9=W9):F=id:=by
 have ⟨P,Q,i,m,f⟩:=Bl r
  ⟨W9,W7 0,l.ne (X7 0)⟩
 have e:=A6 i m;have s:=f.trans (Ba i m e);have w:Ae (Az P Q)=max P.natDegree Q.natDegree:=B0 i e;have A:=B9 (Az P Q)
  (by rw[w];omega) (s▸l)
 have B:Q.natDegree<P.natDegree:=by
  rw[f] at c;change (if Q.natDegree<P.natDegree then W9
   else if P.natDegree= Q.natDegree then W7 (P.leadingCoeff/Q.leadingCoeff)
   else W7 0)=W9 at c
  split_ifs at c with h;·exact h
  ·exact (Y6 _ c).elim
  ·exact (Y6 _ c).elim
 have q:Q.natDegree<=0:=by omega
 have p:P.natDegree<=1:=by omega
 obtain ⟨a,b,rfl⟩:=CH p;rw[LZ q] at f e;generalize Q.coeff 0=d at*;have g:d≠0:=λh=>e (by simp[h]);have j (z:o):F (W7 z)=W7 ((a*z+b)/d):=by
  rw[f];change (if (C d).eval z=0 then W9 else
   W7 ((C a*X+C b).eval z/(C d).eval z))=_
  simp[g]
 have v:=Xh ((j 0).symm.trans n);have t:=Xh ((j 1).symm.trans y);have k:b=0:=by simpa[g] using v
 have u:a=d:=by have x:=(CX g).mp t;simpa[k] using x
 funext z;cases z with
 | infty=>exact c
 | coe z=>rw[j,k,u];simp[g]
def Au:Set (W o):={z | Ag z=z}
lemma N4{f:Z->W o}(r:Xo f)(D:Periodic f 1)(v:InjOn f (Ico 0 1))(j:∀ t,Ag (f t)=f t):range f=Au:=by
 refine GQ (range_subset_iff.mpr j) ?_;intro z F;by_contra B;have d (e:CK L L (W o) (W o) ω)
  (p:e z=W9) (n:Zx Ag (e:W o->W o)):XH:=by
  let g:Z->W o:=e∘f;let k:Z->Z:=MU∘Ad.affineChart∘g;have l (t:Z):g t≠W9:=by intro c;exact B ⟨t,e.injective (c.trans p.symm)⟩
  have u:=e.contMDiff.continuous.comp r;have x:Xo k:=FY.comp (Z4.mpr λt↦
   (Ad.affineChart.continuousAt (by simpa using l t)).comp u.continuousAt)
  have y:=λt=>Xc
   (MU∘Ad.affineChart∘e) (D t)
  have b (t:Z):(W7 (Ad.affineChart (g t)):W o)=g t:=Ad.Fv (l t);have i (t:Z):(k t:o)=Ad.affineChart (g t):=by
   apply DN.mp;apply Xh;exact (Xc Ag (b t)).trans
    (((n (f t)).trans (Xc e (j t))).trans (b t).symm)
  apply E3 x y;intro s E t c q;apply v E c;apply e.injective;change g s=g t;rw[<- b s,<- b t,<- i s,<- i t,q]
 cases z with
 | infty=>exact d (Diffeomorph.refl L _ _) rfl (λ_=>rfl)
 | coe a=>
  have m:=Xh F
  have h:(0:o)*(-a)-1*1≠0:=by norm_num
  refine d (Hn h) ?_ ?_
  ·simp[Fw]
  ·intro w;simp only[T8];have A:=Nc (C (0:o)*X+C 1) (C (1:o)*X+C (-a)) w;simpa[m] using A.symm
lemma Ri{V:Set o}{P Q:o[X]}{S:o->o}{γ:Z->o}(j:Xw P Q)(n:0< max P.natDegree Q.natDegree)(d:ZE γ)(hV:X1 V)(l:Xu o S V)(a:range γ⊆V)(s:∀ z∈range γ,S z=Xa o z)(r:V ≃ₜ V)(hr:∀ z:V,(r z:o)=Xa o (S z))(jU:ZG r):let:=A5 j n hV l
 DY (CK ZM ZM (W8 o) (At V P Q S) ω)→∃ e:CK ZM ZM (W8 o) (At V P Q S) ω,(∀ z,Bo P Q r hr jU (e z)=e (Ag z))∧ range (e.symm∘B4 P Q S a)=Au:=by
 intro b0 ⟨b⟩;let:Xr ZM ω (At V P Q S):=Qc j n hV l;let R:=Bo P Q r hr jU;let c:=B4 P Q S a;let f:=b.symm∘c;have M:=b.symm.injective.comp_injOn
  (H8 d.2.2.1 a)
 have k:=(Set.Ico_infinite (OZ:(0:Z)<1)).image M;have ⟨v,O,C⟩:=(k.sdiff (ML W9)).nonempty;have ⟨A,W,q⟩:=((k.sdiff
  ((ML W9).insert v))).nonempty
 have ⟨z',a0,g⟩:=((k.sdiff
  (((ML W9).insert A).insert v))).nonempty
 obtain ⟨x,rfl⟩:=Yc.mp (by simpa using C);obtain ⟨y,rfl⟩:=Yc.mp (show A≠W9 from by intro h;exact q (by simp[h]));obtain ⟨z,rfl⟩:=Yc.mp (show z'≠W9 from by intro h;exact g (by simp[h]));have T:x≠y:=λh=>q (by simp[h]);have U:x≠z:=λh=>g (by simp[h]);have Y:y≠z:=λh=>g (by simp[h]);have ⟨m,E,G,D⟩:=Iw T U Y;let e:=m.trans b;have H (w:W8 o) (p:m w∈f '' Ico (0:Z) 1):R (e w)=e w:=by
  have ⟨t,_,N⟩:=p;have K:e w=c t:=by change b (m w)=c t;rw[<- N];exact b.apply_symm_apply _
  rw[K];exact Ew r hr jU a s t
 let F:=Ag∘e.symm∘R∘e;have B:=Se
  (E1 r hr jU)
  (Hg r hr jU j n hV l) e
 have J:=By.injective.comp (e.symm.injective.comp
  ((E4 r hr jU).injective.comp e.injective))
 have i (w:W8 o) (p:m w∈f '' Ico (0:Z) 1):F w=Ag w:=by change Ag (e.symm (R (e w)))=_;rw[H w p,e.symm_apply_apply]
 have I:=M0 B J
  ((i _ (E.symm▸O)).trans (Xc W7 (NU (Xa o))))
  ((i _ (G.symm▸W)).trans (Xc W7 (JM (Xa o))))
  (i _ (D.symm▸a0))
 have u (w:W8 o):R (e w)=e (Ag w):=by
  have h:=X9 I w;apply e.symm.injective;exact (By.injective (h.trans (By w).symm)).trans
   (e.symm_apply_apply _).symm
 refine ⟨e,u,N4
  (e.symm.contMDiff.continuous.comp (Fz
   (DS.mp d.1.continuousOn) a))
  (Gp d.2.1 a |>.comp e.symm)
  (e.symm.injective.comp_injOn (H8 d.2.2.1 a)) ?_⟩
 intro t;have h:=u (e.symm (c t));have L:R (c t)=c t:=Ew r hr jU a s t;rw[e.apply_symm_apply,L] at h;exact e.injective (h.symm.trans (e.apply_symm_apply (c t)).symm)
def A0:H o →+* H o:=RatFunc.mapRingHom (JR (t o))
  (IN _
   (ON _ (Zt Xy)))
lemma Go(P Q:o[X]):A0 (Az P Q)= Az (P.map (t o)) (Q.map (t o)):=RatFunc.map_apply_div (JR (t o))
  (IN _
   (ON _ (Zt Xy))) P Q
lemma Bm{f:H o}(d:Ae f≠0)(z:W o):Aa (A0 f) (Ag z)=Ag (Aa f z):=by
 have h:Az f.num f.denom=f:=DZ f;have e:0< max f.num.natDegree f.denom.natDegree:=Nat.pos_of_ne_zero d;have b:0< max (f.num.map (t o)).natDegree (f.denom.map (t o)).natDegree:=by simpa using e
 have a:=Mm f.isCoprime_num_denom;have c:=Ba a b (A6 a b);calc
  Aa (A0 f) (Ag z)= ZF (f.num.map (t o)) (f.denom.map (t o)) (Ag z):=by rw[c,<- Go,h]
  _=Ag (Aa f z):=Nc _ _ _
lemma Qe{V:Set o}{P Q:o[X]}{S:o->o}{γ:Z->o}(d:Xw P Q)(hd:2<=max P.natDegree Q.natDegree)(s:IsAnalyticJordanCurve γ)(o9:¬ IsCircle (range γ))(hF:BijOn (evalRat P Q) (W7 '' range γ) (W7 '' range γ))(hV:X1 V)(i:Xu o S V)(l:range γ⊆V)(q:∀ z∈range γ,S z=Xa o z)(r:V ≃ₜ V)(hr:∀ z:V,(r z:o)=Xa o (S z))(jU:Involutive r):let:=A5 d (show 0<_ by omega) hV i
 DY (CK 𝓘(o) 𝓘(o) (W8 o) (At V P Q S) ω)→∃ (u g:Xe o),2<=Ae u∧ Ae g=max P.natDegree Q.natDegree∧ A0 g=g∧ BijOn (Aa g) Au Au∧ BijOn (Aa u) Au (W7 '' range γ)∧(∀ x∈Au,∃ W∈𝓝 x,InjOn (Aa u) W)∧ Semiconj (Aa u) (Aa g) (evalRat P Q)∧ o⟮u,A0 u⟯ = ⊤ :=by
 intro v0 q0;have j:0< max P.natDegree Q.natDegree:=by omega
 have ⟨e,G,U⟩:=Ri d j s hV i l q r hr jU q0;have ⟨A,B,b0,c0,J,K,m,M,n,D,N,E,C,L,j0⟩:=Sq d j s hF hV i l q e;let u:=Az A B;let v:=Az b0 c0;let g:=Az J K;let T:=Bf V P Q S;let π:=An V P Q S;let c:=B4 P Q S l;have O:=A6 m D;have d0:=A6 M N;have R:=A6 n E;have u0:Ae u=max A.natDegree B.natDegree:=B0 m O;have l0:Ae g=max J.natDegree K.natDegree:=B0 n R;have hu:2<=Ae u:=by
  by_contra! h;have h':max A.natDegree B.natDegree=1:=by omega
  exact o9 (Ka d j s hV i
   l q r hr jU m h' e C)
 have H:=Ba m D O;have a0:=Ba M N d0;have Y:=Ba n E R;have k (z:W8 o):Aa u z=(π (e z)).1:=X9 (C.trans H).symm z;have p (z:W8 o):Aa g z=e.symm (T (e z)):=X9 (j0.trans Y).symm z;have f0:Zx Ag (Aa g):=by intro z;apply e.injective;have jV:=G (Aa g z);have jZ:=G z;change e (Ag (Aa g z))=e (Aa g (Ag z));rw[<- jV,p,e.apply_symm_apply,p,e.apply_symm_apply,<- jZ];exact Pe r hr jU (e z)
 have h0:A0 g=g:=by apply Em;funext z;have h:=Bm (f:=g) (by omega) (Ag z);rw[By] at h;exact h.trans ((f0 (Ag z)).trans (Xc _ (By z)))
 have i0:v=A0 u:=by apply Em;funext z;have h:=Bm (f:=u) (by omega) (Ag z);rw[By,k] at h;rw[h,<- G z,<- a0,<- L];exact (By _).symm
 have p0:Semiconj (Aa u) (Aa g) (evalRat P Q):=by intro z;rw[k,p,e.apply_symm_apply,k];exact Dj (e z)
 have g0:Ae g=max P.natDegree Q.natDegree:=by rw[l0];apply P1 n E d j m D;rwa[H,Y]
 have F:BijOn e Au (range c):=by
  rw[<- U];refine ⟨?_,e.injective.injOn,?_⟩;·rintro _ ⟨t,rfl⟩;exact ⟨t,(e.apply_symm_apply (c t)).symm⟩
  ·rintro _ ⟨t,rfl⟩;exact ⟨e.symm (c t),⟨t,rfl⟩,e.apply_symm_apply _⟩
 have e0:BijOn e.symm (range c) Au:=by rw[<- U,range_comp];exact e.symm.injective.injOn.bijOn_image
 have k0:=EqOn.bijOn_iff (λz _=>(p z).symm) |>.mp
   (e0.comp ((Du
    d j s hF hV i l q).comp F))
 have t0:BijOn (λx=>(π x).1) (range c) (W7 '' range γ):=by
  refine ⟨?_,?_,?_⟩;·rintro _ ⟨t,rfl⟩;exact ⟨γ t,Xq t,rfl⟩
  ·rintro _ ⟨t,rfl⟩ _ ⟨w,rfl⟩ h;exact Xc (λa:V=>Af.stage _ 0 a)
    (Xl (Xh h))
  ·rintro _ ⟨_,⟨t,rfl⟩,rfl⟩;exact ⟨c t,Xq t,rfl⟩
 have m0:=EqOn.bijOn_iff (λz _=>(k z).symm) |>.mp (t0.comp F);have n0:∀ z∈Au,∃ W∈𝓝 z,InjOn (Aa u) W:=by let I:=Af.stage (Ar V (As P Q S)) 0;have o0:=((Cs d j i).Jc hV (As P Q S) 0).isOpen_range;intro z hz;have ⟨t,ht⟩:=F.mapsTo hz;have s0:z∈e ⁻¹' range I:=⟨⟨γ t,l (Xq t)⟩,ht⟩;refine ⟨e ⁻¹' range I,(o0.preimage e.contMDiff.continuous).mem_nhds s0,?_⟩;rintro x ⟨a,ha⟩ y ⟨b,hb⟩ he;rw[k,k,<- ha,<- hb] at he;have r0:=Xl (Xh he);exact e.injective (ha.symm.trans ((Xc I r0).trans hb))
 refine ⟨u,g,hu,g0,h0,k0,m0,n0,p0,?_⟩;rw[<- i0];exact Ml d j hV i e.toHomeomorph u v (by omega)
  (C.trans H) (L.trans a0)
lemma Lk{P Q:o[X]}(j:Xw P Q)(a:Q.Monic):(Az P Q).num=P/\(Az P Q).denom= Q:=by
 let f:=Az P Q;have c:=(AN (x:=f) a.ne_zero).mpr rfl;have p:=j.symm.dvd_of_dvd_mul_left (c▸FW Q f.num);have m:f.denom ∣ Q:=RC P Q;have e:f.denom= Q:=by
  have l:=CW m a.ne_zero;have ⟨A,b⟩:=p;have i:A≠0:=λh=>f.denom_ne_zero (by simp[b,h]);rw[b,natDegree_mul a.ne_zero i] at l;have d:A.natDegree=0:=by omega
  have g:=(LW f).leadingCoeff;rw[b,leadingCoeff_mul,a.leadingCoeff,AV] at g;have k:A=1:=by conv_lhs=>rw[LZ d.le,<- d,coeff_natDegree,g,JM]
  rw[b,k,HH]
 have n:f.num=P:=by rw[e] at c;exact Z7 a.ne_zero c
 exact ⟨n,e⟩
lemma Fx{g:H o}(b:A0 g=g):g.num.map (t o)=g.num/\g.denom.map (t o)=g.denom:=by
 have a:=(Go g.num g.denom).symm.trans
  ((Xc A0 (DZ g)).trans b)
 have h:=Lk (Mm g.isCoprime_num_denom)
  ((LW g).map (t o))
 rw[a] at h;exact ⟨h.1.symm,h.2.symm⟩
lemma Tb{g:H o}(n:0<Ae g)(l:A0 g=g)(b:BijOn (Aa g) Au Au):∃ y:Z,let p:=g.num-C (y:o)*g.denom
  p.natDegree=Ae g/\p.Separable∧ p.map (t o)=p∧∃! z:o,p.IsRoot z/\t o z=z:=by
 let F:=Aa g;let j (y:Z):W o:=W7 (y:o);have ⟨y,i,m,k⟩:=L7 n EZ;let p:=Al g (j y);have c (z:o):p.IsRoot z↔F (W7 z)=j y:=Bq g z _;have f:j y∈Au:=Xc W7 (AQ y);have ⟨x,d,a⟩:=b.surjOn f;obtain ⟨z,rfl⟩:=Yc.mp (λh=>k (h▸a));refine ⟨y,i,m,?_,z,⟨(c z).mpr a,Xh d⟩,?_⟩;·have h:=Fx l;simp[MR,AQ,h.1,h.2]
 ·rintro w ⟨q,e⟩;exact Xh (b.injOn (Xc W7 e) d ((c w).mp q |>.trans a.symm))
lemma Mu(i:C3){P Q:o[X]}{γ:Z->o}(b:Xw P Q)(h:2<=max P.natDegree Q.natDegree)(a:ZE γ)(l:¬ IsCircle (range γ))(d:BijOn (ZF P Q) (W7 '' range γ) (W7 '' range γ))(t:Z)(j:InJuliaSet (ZF P Q) (W7 (γ t))):∃ (u g:H o),2<=Ae u∧ Ae g=max P.natDegree Q.natDegree∧ A0 g=g∧ BijOn (Aa g) Au Au∧ BijOn (Aa u) Au (W7 '' range γ)∧(∀ x∈Au,∃ W∈𝓝 x,InjOn (Aa u) W)∧ Semiconj (Aa u) (Aa g) (ZF P Q)∧ o⟮u,A0 u⟯ = ⊤ :=by
 have ⟨V,S,r,hV,k,f,e,c,hr,jU⟩:=Hj a;exact Qe b h a l d hV e f c r hr jU
  (Pf i b h a d hV k e f c r hr jU t j)
def Iy:Prop:=∀ {G b:Type} [LS G] [ER G] [ER b] [MulAction G b]
  [FaithfulSMul G b] [OM G b]
  (d:KD G) (s:b ≃ b) (c:b),ZG d->ZG s→(∀ (a:G) (x:b),s (a•x)=d a•s x)→ s c=c->(∀ x,s x=x->x=c)→∀ M:AH G,KN G c<=M->∀ a∈M,d a∈M
lemma Tl{E X D Y:Type}[Xb E][Xb X][Xb D][Xb Y]{p:E->X}{r:D->Y}(b:Zi p)(hr:Zi r){f:E->D}{g:X->Y}(d:Xo f)(c:Xo g)(h:r∘f=g∘p){x:X}{y:Y}(i:g x=y)(γ:HY X x)(e:p ⁻¹' {x}):let F:p ⁻¹' {x}->r ⁻¹' {y}:=λa↦
  ⟨f a.val,(X9 h a.val).trans ((Xc g a.property).trans i)⟩
 hr.monodromy (DX ⟨g,c⟩ i γ) (F e)=F (b.monodromy γ e):=by
 apply hr.monodromy_eq_of_map_eq ((b.liftPathQuotient γ e).map ⟨f,d⟩);rw[<- HR];have m:(⟨r,hr.continuous⟩:C(D,Y)).comp ⟨f,d⟩=(⟨g,c⟩:C(X,Y)).comp ⟨p,b.continuous⟩:=ContinuousMap.ext (X9 h);apply PO;have n:HEq
  ((b.liftPathQuotient γ e).map ((⟨r,hr.continuous⟩:C(D,Y)).comp ⟨f,d⟩))
  ((b.liftPathQuotient γ e).map ((⟨g,c⟩:C(X,Y)).comp ⟨p,b.continuous⟩)):=by rw[m]
 refine n.trans ?_;rw[HR,b.map_liftPathQuotient,KM];have k:=e.property;have l:=(b.monodromy γ e).property;have j:=Path.Homotopic.Quotient.map_cast γ.toPath (hx:=k) (hy:=l)
  (f:=⟨g,c⟩)
 exact (LB j).trans ((Zj _ _).trans
  ((Zj _ _).trans
   (Zj _ _)).symm)
lemma O7(R:Iy){E D X:Type}[Xb E][Xb D][Xb X][GG E]{p:E->X}{r:D->X}{q:E->D}(d:Zi p)(hr:Zi r)(hq:Xo q)(I:r∘q=p){f:E->E}{n:X->X}(a0:Xo f)(w:Xo n)(b0:ZG f)(H:p∘f=n∘p){x:X}(hx:n x=x)[ER (p ⁻¹' {x})](o:p ⁻¹' {x})(N:f o.val= o.val)(W:∀ i:p ⁻¹' {x},f i.val=i.val->i= o){i:p ⁻¹' {x}}(hi:q i.val=q o.val):q (f i.val)=q o.val:=by
 let J:=p ⁻¹' {x};let m:=d.monodromyPerm x;let G:=m.range;let u (e:J):J:=⟨f e.val,(X9 H e.val).trans ((Xc n e.property).trans hx)⟩;have g:ZG u:=λa=>Xl (b0 a.val);let s:JB J:=⟨u,u,g,g⟩;let Q (e:J):r ⁻¹' {x}:=⟨q e.val,(X9 I e.val).trans e.property⟩;have S (γ:HY X x) (e:J):m (DX ⟨n,w⟩ hx γ) (s e)=s (m γ e):=Tl d d a0 w H hx γ e;have L (γ:HY X x) (e:J):hr.monodromy γ (Q e)= Q (m γ e):=by
  have U:=I;have t:DX ⟨id,AL⟩ (x:=x) rfl γ=γ:=by rw[KM];change (γ.toPath.map (EE X)).cast rfl rfl=γ.toPath;obtain ⟨P⟩:=γ.toPath;congr 1
  have hn:=Tl d hr hq AL U (x:=x) rfl γ e;exact (Xc (λl:HY X x=>hr.monodromy l (Q e)) t.symm).trans hn
 let:OM G J:=⟨λa b=>by
  let O:BF a.val b.val:= .mk (KT _ _);let γ:HY X x:=(O.map ⟨p,d.continuous⟩).cast a.property.symm b.property.symm;refine ⟨⟨m γ,⟨γ,rfl⟩⟩,?_⟩;change d.monodromy γ a=b;apply d.monodromy_eq_of_map_eq O;exact PO ((Zj _ _).trans
   (Zj _ _)).symm⟩
 let:FaithfulSMul G J:=⟨λh=>Xl (RP h)⟩;have B:s*s=1:=RP g;have C:s⁻¹=s:=by rw[<- mul_left_inj s,YV,B]
 have T (a:G):BY s a.val∈G:=by obtain ⟨γ,y⟩:=a.property;refine ⟨DX ⟨n,w⟩ hx γ,RP λe=> ?_⟩;rw[TO,FZ,FZ,C,<- y,← S,show s (s e)=e from g e]
 let z (a:G):G:=⟨BY s a.val,T a⟩;have v:ZG z:=by intro a;apply Xl;change BY s (BY s a.val)=a.val;rw[<- MulAut.mul_apply,<- DE,B,JM,MulAut.one_apply]
 let A:KD G:=⟨⟨z,z,v,v⟩,λa b=>Xl ((BY s).map_mul a.val b.val)⟩;have K (a:G) (j:J):s (a•j)=A a•s j:=by change s (a.val j)=(BY s a.val) (s j);rw[TO,FZ,FZ,C,show s (s j)=j from g j]
 have F (a:G) {j k:J} (t:Q j= Q k):Q (a•j)= Q (a•k):=by obtain ⟨γ,y⟩:=a.property;change Q (a.val j)= Q (a.val k);rw[<- y,<- L,<- L,t]
 let M:AH G:=
  {carrier:={a | Q (a•o)= Q o}
   one_mem':=by simp
   mul_mem':=λ{a b} c Z=>(F a Z).trans c
   inv_mem':=λ{a} c=>by change Q (a⁻¹•o)= Q o;simpa using (F a⁻¹ c).symm }
 have V:KN G o<=M:=λa c=>Xc Q (MulAction.mem_stabilizer_iff.mp c);obtain ⟨a,c⟩:=PB G o i;have Y:a∈M:=by change Q (a•o)= Q o;rw[c];exact Xl hi
 have c0:=R A s o v g K (Xl N)
  (λj hj=>W j (Xc X8 hj)) M V a Y
 have t:=(Xc s c).symm.trans
  ((K a o).trans (Xc (A a• ·) (Xl N)))
 exact Xc X8 ((Xc Q t).trans c0)
open scoped Pointwise
universe u
lemma G4{a:Type*}[ER a](s:a->a)(e:ZG s)(b:Odd (Nat.card a)):∃ x,s x=x:=by
 classical
 let:=GF a;let:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩;let S:VK a:=s;have d:S^2^1=1:=funext e;have h:=LG (n:=1) d;by_contra! c;let:IsEmpty S.fixedPoints:=⟨λx=>c x x.property⟩;rw[Fintype.card_of_isEmpty (α:=S.fixedPoints)] at h;rw[Nat.card_eq_fintype_card,Nat.odd_iff] at b;exact (by decide:¬ (0 ≡ 1 [MOD 2])) (h.symm.trans b)
lemma N8{G:Type*}[LS G](α:KD G)(f:ZG α)(H:AH G)(c:∀ a∈H,α a∈H):H.map α.toMonoidHom=H:=by
 ext a;constructor;·rintro ⟨b,e,rfl⟩;exact c b e
 ·intro d;exact ⟨α a,c a d,f a⟩
def Jz{G:Type*}[LS G](α:KD G)(d:ZG α)(W:AH G)(c:∀ a∈W,α a∈W):KD W:=
 {toFun:=λx=>⟨α x.val,c x.val x.property⟩
  invFun:=λx=>⟨α x.val,c x.val x.property⟩
  left_inv:=λx=>Xl (d x.val)
  right_inv:=λx=>Xl (d x.val)
  map_mul':=λa b=>Xl (DE α a.val b.val) }
lemma Of{G:Type*}[LS G](d:G)(a:Odd (YP d)):∃ n:O,(d^n)^2=d:=by
 have ⟨k,c⟩:=a;refine ⟨k+1,?_⟩;have b:(k+1)*2=YP d+1:=by omega
 rw[<- QQ,b,XF,PT,AV]
lemma Lj{G:Type*}[LS G](α:KD G)(f:ZG α)(j:Odd (Nat.card G))(M:AH G)(g:∀ a,α a=a->a∈M):∀ a∈M,α a∈M:=by
 intro a k;let d:=a*(α a)⁻¹;have l:α d=d⁻¹:=by rw[DE,US,f,JN,YI]
 have ⟨n,o⟩:=Of d (j.of_dvd_nat (orderOf_dvd_natCard d));let b:=d^n;have h:=(YQ b).symm.trans o;have p:α b=b⁻¹:=by rw[QN,l,inv_pow]
 let c:=b*α a;have e:α c=c:=by
  rw[DE,p,f];calc
   b⁻¹*a=b⁻¹*(d*α a):=by simp[d]
   _=b*α a:=by rw[<- h];group
 have m:a=c*(α a)⁻¹*c:=by
  calc
   a=d*α a:=by simp[d]
   _=(b*α a)*(α a)⁻¹*(b*α a):=by rw[<- h];group
 have i:=Xc α m;rw[DE,DE,US,e,f] at i;exact i▸M.mul_mem (M.mul_mem (g c e) (M.inv_mem k)) (g c e)
lemma Ty{G:Type*}[LS G][ER G](α:KD G)(e:ZG α)(H W:AH G)(g:H<=W)(n:Odd H.index)(m:∀ a∈H,α a∈H)(o:∀ a∈W,α a∈W)(l:∀ a,a⁻¹*α a∈H->a∈H):∀ a,a⁻¹*α a∈W->a∈W:=by
 intro a p;let d:W:=⟨a⁻¹*α a,p⟩;let c:=H.subgroupOf W;let b:=Jz α e W o;have v:ZG b:=λx=>Xl (e x.val);have r:d*b d=1:=by apply Xl;change (a⁻¹*α a)*α (a⁻¹*α a)=1;rw[DE,US,e];group
 let f:W ⧸ c->W ⧸ c:=VM (λx=>d*b x) (by intro x y h;apply DH.mpr;have j:=DH.mp h;rw[JN,Y8,inv_mul_cancel_left,<- US,<- DE];exact m _ j);have s:ZG f:=by
  intro x;induction x using QuotientGroup.induction_on with
  | _ x=>
   change (↑(d*b (d*b x)):W ⧸ c)=x
   rw[DE,v,<- Y8,r,AV]
 have k:=n.of_dvd_nat (Subgroup.relIndex_dvd_index_of_le g);have ⟨x,t⟩:=G4 f s k;obtain ⟨x,rfl⟩:=DI x;have i:=QuotientGroup.eq.mp t.symm;change (x:G)⁻¹*((a⁻¹*α a)*α x)∈H at i;have q:(a*(x:G))⁻¹*α (a*(x:G))∈H:=by rw[JN,DE];simpa only[Y8] using i
 have u:=g (l _ q);simpa using W.mul_mem u (W.inv_mem x.property)
lemma Sy{G:Type*}[LS G][ER G][Fact (Nat.Prime 2)](α:KD G)(h:ZG α):∃ P:Sylow 2 G,∀ x∈P,α x∈P:=by
 let f:Sylow 2 G->Sylow 2 G:=λP=>α•P;have c:α*α=1:=by ext x;exact h x
 have d:ZG f:=by intro P;change α•(α•P)=P;rw[<- XE,c,one_smul]
 have a:Odd (Nat.card (Sylow 2 G)):=by apply Nat.not_even_iff_odd.mp;simpa only[RE] using (not_dvd_card_sylow 2 G)
 have ⟨P,b⟩:=G4 f d a;refine ⟨P,λx g=> ?_⟩;have e:=MM x α (P:AH G) g;exact b▸e
lemma Ji{G:Type*}[LS G][ER G](α:KD G)(n:ZG α)(H M:AH G)(k:H<M)(r:2 ∣ Nat.card G)(U:Odd H.index)(J:∀ a∈H,α a∈H)(I:∀ B:AH G,B<=M->B ⊔ B.map α.toMonoidHom≠ ⊤ -> B<=H)(L:∀ a∈M,a^2=1->a∈H):∃ Q:AH G,Q.Normal/\Q≠ ⊥ /\ Q<=H/\∀ a∈Q,α a∈Q:=by
 let:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩;let p:=Jz α n H J;have m0:ZG p:=λx=>Xl (n x.val);have ⟨P,V⟩:=Sy p m0;let S:=(P:AH H).map H.subtype;let T:Set G:={x | x∈S/\x^2=1};let Q:=SW T;have t:S<=H:=Subgroup.map_subtype_le _;have s:Q<=S:=(LO S).mpr λ_ f=>f.1;have a0:=s.trans t;have Z:=P.isPGroup'.map H.subtype;have o:∀ x∈T,α x∈T:=by rintro x ⟨⟨y,hy,rfl⟩,f⟩;refine ⟨⟨p y,V y hy,rfl⟩,?_⟩;rw[<- QN,f,JM]
 have l0:∀ x∈Q,α x∈Q:=by intro x f;have d0:=(LO (Q.comap α.toMonoidHom)).mpr λz i=>IU (o z i);exact d0 f
 have K:2 ∣ Nat.card H:=by have h:=H.index_mul_card;rw[<- h] at r;exact (Nat.prime_two.dvd_mul.mp r).resolve_left (by rw[<- RE];exact Nat.not_even_iff_odd.mpr U)
 have Y:=P.dvd_card_of_dvd_card K;have ⟨z,i⟩:=exists_prime_orderOf_dvd_card' (G:=P) 2 Y;have j0:z^2=1:=by have he:=PT z;rwa[i] at he
 let u:G:=z.val.val;have i0:u∈T:=by refine ⟨⟨z.val,z.property,rfl⟩,?_⟩;exact Xc (λx:P=>x.val.val) j0
 have h0:Q≠ ⊥ :=by intro h;have f0:u=1:=Subgroup.mem_bot.mp (h▸IU i0);have g0:z=1:=Xl (Xl f0);rw[g0,orderOf_one] at i;omega
 let N:=RI T;have C (m:G) (e:m∈M):∃ v:H,(v:G)*m∈N:=by
  let c:KD G:=BY m;let B:=Q.map c.toMonoidHom;have A:B<=H:=by
   change (SW T).map c.toMonoidHom<=H;rw[MonoidHom.map_closure,LO];rintro _ ⟨a,d,rfl⟩;apply L;·change c a∈M;exact M.mul_mem (M.mul_mem e (k.le (t d.1))) (M.inv_mem e)
   ·change (c a)^2=1;rw[<- QN,d.2,JM]
  have X:IsPGroup 2 (B.subgroupOf H):=((Z.to_le s).map c.toMonoidHom).comap_subtype;have ⟨j,W⟩:=X.exists_le_sylow;have ⟨v,l⟩:=PB H j P;refine ⟨v,MS ?_⟩;intro a d;have q:c a∈B:=⟨a,IU d,rfl⟩;let g:H:=⟨c a,A q⟩;have b0:g∈(j:AH H):=W q;have h:=MM g (BY v:KD H)
   (j:AH H) b0
  rw[<- Sylow.coe_subgroup_smul,l] at h;have F:(((BY v) g:H):G)=((v:G)*m)*a*((v:G)*m)⁻¹:=by change (v:G)*(m*a*m⁻¹)*(v:G)⁻¹=_;group
  refine ⟨⟨(BY v) g,h,F⟩,?_⟩;change ((BY ((v:G)*m)) a)^2=1;rw[<- QN,d.2,JM]
 let D:=M ⊓ N;have E:¬ D<=H:=by intro h;apply k.not_ge;intro m e;have ⟨v,l⟩:=C m e;have e0:(v:G)*m∈D:=⟨M.mul_mem (k.le v.property) e,l⟩;simpa using H.mul_mem (H.inv_mem v.property) (h e0)
 have k0:∀ a∈N,α a∈N:=by intro a d;apply MS;intro b hb;have c0:=(Subgroup.mem_set_normalizer_iff.mp d (α b)).mp (o b hb);have h:=o _ c0;rw[DE,DE,US,n] at h;exact h
 have w:D ⊔ D.map α.toMonoidHom= ⊤ :=by by_contra h;exact E (I D WR h)
 have O:=QS.mp (w▸sup_le inf_le_right (by rintro x ⟨a,d,rfl⟩;exact k0 a d.2));have R:Q.Normal:=MZ.mp
  (QS.mp (O▸Subgroup.normalizer_le_normalizer_closure T))
 exact ⟨Q,R,h0,a0,l0⟩
lemma Pa{G:Type*}[LS G][ER G](α:KD G)(K:ZG α)(H M:AH G)(i:H<=M)(w:Odd H.index)(t:∀ a∈H,α a∈H){a:G}(d:a^2=1)(s:BG a ⊔ (BG a).map α.toMonoidHom= ⊤):∀ x∈M,α x∈M:=by
 let b:=α a;have D:b^2=1:=by rw[<- QN,d,JM]
 have B:=TE (by simpa only[YQ] using d);have j:=TE (by simpa only[YQ] using D);let c:=a*b;let C:=BG c;let A:=BG a;have L:α c=c⁻¹:=by rw[DE,show α b=a from K a,JN,B,j]
 have E:BY a c=c⁻¹:=by
  calc
   a*(a*b)*a⁻¹=(a*a)*(b*a⁻¹):=by group
   _=(a*b)⁻¹:=by rw[<- YQ,d,AV,JN,j]
 have p:A<=RI (C:Set G):=by apply LP.mpr;apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr;rw[show C=BG c from rfl,QH];change BG ((BY a) c)=BG c;rw[E,Subgroup.zpowers_inv]
 have f:C ⊔ A= ⊤ :=by apply QS.mp;rw[<- s,QH];refine sup_le KF (LP.mpr ?_);have n:=(KF:A<=C ⊔ A) (KU a);have o:=(MC:C<=C ⊔ A) (KU c);simpa[c] using (C ⊔ A).mul_mem ((C ⊔ A).inv_mem n) o
 have v:C.Normal:=by apply MZ.mp;exact QS.mp (f▸sup_le Subgroup.le_normalizer p)
 let:C.Normal:=v;have u:C.index ∣ 2:=by
  calc
   C.index=C.relIndex (C ⊔ A):=by rw[f,Subgroup.relIndex_top_right]
   _=C.relIndex A:=Subgroup.relIndex_sup_left A C
   _ ∣ Nat.card A:=(C.subgroupOf A).index_dvd_card
   _ ∣ 2:=by rw[Nat.card_zpowers];exact TK d
 have q:C ⊔ H= ⊤ :=by
  apply Subgroup.index_eq_one.mp;have r:(C ⊔ H).index ∣ 2:=(ID MC).trans u;have g:Odd (C ⊔ H).index:=w.of_dvd_nat (ID KF);rcases (Nat.dvd_prime Nat.prime_two).mp r with h | h;·exact h
  ·rw[h,Nat.odd_iff] at g;exact (by decide:¬ (2 % 2=1)) g |>.elim
 have m (x:G) (e:x∈C):α x=x⁻¹:=by obtain ⟨k,rfl⟩:=Subgroup.mem_zpowers_iff.mp e;rw[map_zpow,L,inv_zpow]
 intro x e;have F:x∈(C:Set G)*(H:Set G):=by rw[<- Subgroup.coe_mul_of_right_le_normalizer_left C H Subgroup.le_normalizer_of_normal,q];exact Subgroup.mem_top x
 obtain ⟨y,I,z,l,rfl⟩:=Set.mem_mul.mp F;have J:y∈M:=by simpa using M.mul_mem e (M.inv_mem (i l))
 rw[DE,m y I];exact M.mul_mem (M.inv_mem J) (i (t z l))
lemma J4{G:Type*}[LS G][ER G](α:KD G)(l:ZG α)(H:AH G)(g:∀ x∈H,α x∈H)(f:∀ x,x⁻¹*α x∈H->x∈H):Odd H.index:=by
 classical
 let c:=G ⧸ H;let:=GF c;let:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩;let s:VK c:=VM α (by intro x y h;apply DH.mpr;rw[<- US,<- DE];exact g _ (DH.mp h));have b (x:G):s (CV x)=CV (α x):=rfl;have i:ZG s:=by intro x;obtain ⟨a,rfl⟩:=DI x;rw[b,b,l]
 let o:s.fixedPoints:=⟨CV (1:G),by change s (CV (1:G))=CV (1:G);rw[b,JM]⟩;let:Unique s.fixedPoints:=⟨⟨o⟩,λx=>Xl (by
  have ⟨a,e⟩:=DI x.val;have h:CV (α a)=(CV a:c):=by rw[<- b,e];exact x.property
  have k:=f a (QuotientGroup.eq.mp h.symm);rw[<- e];exact QuotientGroup.eq.mpr (by simpa using H.inv_mem k))⟩
 have d:=LG (n:=1) (show s^2^1=1 from funext i);have j:RB s.fixedPoints=1:=Fintype.card_unique;rw[j] at d;rw[Subgroup.index_eq_card,Nat.card_eq_fintype_card,Nat.odd_iff];exact d
def Hf(G:Type*)[LS G]:Prop:=∀ (b:KD G),ZG b->∀ H:AH G,Odd H.index→(∀ a∈H,b a∈H)->(∀ a,a⁻¹*b a∈H->a∈H)→∀ M:AH G,H<=M->∀ a∈M,b a∈M
lemma Rt{G:Type*}[LS G][ER G]{H:AH G}(b:H≠ ⊤):Nat.card H<Nat.card G:=by
 let:=GF G;let:=GF H;rw[Nat.card_eq_fintype_card,Nat.card_eq_fintype_card];apply Fintype.card_lt_of_injective_not_surjective (↑) Subtype.coe_injective;intro h;apply b;exact QS.mp λa _=>by obtain ⟨x,rfl⟩:=h a;exact x.property
lemma Vd{G:Type*}[LS G][ER G](α:KD G)(k:ZG α)(H M N:AH G)[N.Normal](c:N<=H)(y:∀ a∈N,α a∈N)(t:Odd H.index)(q:∀ a∈H,α a∈H)(p:∀ a,a⁻¹*α a∈H->a∈H)(g:H<=M)(v:Hf (G ⧸ N)):∀ a∈M,α a∈M:=by
 let j:=QuotientGroup.mk' N;let b:=QuotientGroup.congr N N α (N8 α k N y);have l (x:G):b (j x)=j (α x):=QuotientGroup.congr_mk' N N α _ x;have f:Surjective j:=DI;have s:ZG b:=by intro x;obtain ⟨a,rfl⟩:=f x;rw[l,l,k]
 have d (D:AH G) (o:N<=D):(D.map j).comap j=D:=by rw[Subgroup.comap_map_eq,show j.ker=N from QuotientGroup.ker_mk' N,sup_of_le_left o]
 have u:Odd (H.map j).index:=by rw[<- Subgroup.index_comap_of_surjective (H.map j) f,d H c];exact t
 have r:∀ a∈H.map j,b a∈H.map j:=by rintro _ ⟨a,e,rfl⟩;exact ⟨α a,q a e,rfl⟩
 have m:∀ a,a⁻¹*b a∈H.map j->a∈H.map j:=by intro x w;obtain ⟨a,rfl⟩:=f x;have i:a⁻¹*α a∈(H.map j).comap j:=w;rw[d H c] at i;exact ⟨a,p a i,rfl⟩
 intro a e;have h:=v b s (H.map j) u r m (M.map j) (Subgroup.map_mono g)
  (j a) ⟨a,e,rfl⟩
 have n:α a∈(M.map j).comap j:=h;rwa[d M (c.trans g)] at n
lemma Sn{G:Type u}[LS G][ER G](α:KD G)(c:ZG α)(H:AH G)(i:Odd H.index)(e:∀ a∈H,α a∈H)(m:∀ a,a⁻¹*α a∈H->a∈H)(v:∀ {K:Type u} [LS K] [ER K],Nat.card K<Nat.card G→ Hf K)(S:∀ W:AH G,W.index<H.index->Odd W.index→(∀ a∈W,α a∈W)->(∀ a,a⁻¹*α a∈W->a∈W)→∀ M:AH G,W<=M->∀ a∈M,α a∈M)(M:AH G)(f:H<=M):∀ a∈M,α a∈M:=by
 by_contra! Q;have ⟨a,j,k⟩:=Q;have Z:=BL f (by intro h;apply k;exact h▸e a (h.symm▸j));let E:=M.map α.toMonoidHom;let W:=M ⊓ E;have n:H<=W:=by intro x b;exact ⟨f b,⟨α x,f (e x b),c x⟩⟩
 have A:∀ x∈W,α x∈W:=by
  rintro x ⟨b,hw⟩;have ⟨y,hy,g⟩:=hw;change α y=x at g;have i0:α x=y:=by rw[<- g,c]
  exact ⟨i0.symm▸hy,⟨x,b,rfl⟩⟩
 have c0:W=H:=by by_contra e0;have d0:=BL n (Ne.symm e0);have O:=i.of_dvd_nat (ID n);have I:=Ty α c H W n i e A m;exact k (S W (Subgroup.index_strictAnti d0) O A I M WR a j)
 have t (B:AH G) (s:B<=M)
  (o:B ⊔ B.map α.toMonoidHom≠ ⊤):B<=H:=by
  let L:=B ⊔ B.map α.toMonoidHom;have T:∀ x∈L,α x∈L:=by
   have l0:α.toMonoidHom.comp α.toMonoidHom=MonoidHom.id G:=MonoidHom.ext c;have p:L.map α.toMonoidHom=L:=by rw[Subgroup.map_sup,Subgroup.map_map,l0,Subgroup.map_id,sup_comm]
   exact λx b=>p▸⟨x,b,rfl⟩
  let l:=Jz α c L T;have D:ZG l:=λx=>Xl (c x.val);let d:=H.subgroupOf L;let q:=M.subgroupOf L;have r:∀ x:L,x⁻¹*l x∈d->x∈d:=λx b=>m x b;have w:∀ x∈d,l x∈d:=λx b=>e x b;have Y:=J4 l D d w r;have P:d<=q:=λ_ b=>f b;have F:=v (Rt o) l D d Y w r q P;intro x b;let xL:L:=⟨x,(MC:B<=L) b⟩;have h0:=s b;have k0:=F xL h0;rw[<- c0];exact ⟨s b,⟨α x,k0,c x⟩⟩
 have R:2 ∣ Nat.card G:=by
  by_contra C;have ho:=Nat.not_even_iff_odd.mp (by rwa[RE]);exact k (Lj α c ho M (λx b↦
   f (m x (by rw[b,YV];exact H.one_mem))) a j)
 by_cases z:∃ x∈M,x∉H/\x^2=1
 ·have ⟨x,b,g0,f0⟩:=z;have b0:BG x ⊔ (BG x).map α.toMonoidHom= ⊤ :=by by_contra h;exact g0 (t _ (LP.mpr b) h (KU x))
  exact k (Pa α c H M f i e f0 b0 a j)
 ·have J:∀ x∈M,x^2=1->x∈H:=λx b g=>FJ.mp λC=>z ⟨x,b,C,g⟩;have ⟨N,X,U,V,j0⟩:=Ji α c H M Z R i e t J;let:N.Normal:=X;have o:Nat.card (G ⧸ N)<Nat.card G:=by
   have hc:1<Nat.card N:=by
    apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr;refine ⟨Nat.card_pos.ne',?_⟩;intro g;have a0:=(Nat.card_eq_one_iff_unique.mp g).1;apply U;exact (Subgroup.eq_bot_iff_forall N).mpr λx b↦
     Xc X8 (a0.elim (⟨x,b⟩:N) 1)
   have hp:=Nat.pos_of_ne_zero N.index_ne_zero_of_finite;have p:=N.index_mul_card;exact p▸lt_mul_of_one_lt_right hp hc
  exact k (Vd α c H M N V j0 i e m f (v o) a j)
lemma Ug{G:Type u}[LS G][ER G]:Hf G:=by
 let P (n:O):=∀ (K:Type u) [LS K] [ER K],Nat.card K=n->Hf K;have f (n:O):P n:=by
  induction n using Nat.strong_induction_on with
  | h n l=>
   intro K _ _ j b k
   let Q (m:O):=∀ H:AH K,H.index=m->Odd H.index→(∀ a∈H,b a∈H)->(∀ a,a⁻¹*b a∈H->a∈H)→∀ M:AH K,H<=M->∀ a∈M,b a∈M
   have g (m:O):Q m:=by
    induction m using Nat.strong_induction_on with
    | h m o=>
     intro H i e d c
     refine Sn b k H e d c ?_ ?_
     ·intro L _ _ h;exact l _ (h.trans_eq j) L rfl
     ·intro W h;exact o _ (h.trans_eq i) W rfl
   intro H
   exact g H.index H rfl
 exact f (Nat.card G) G rfl
lemma S5:Iy:=by
 intro G m _ _ _ _ _ _ c s b i _ e j k;let H:=KN G b;have g:∀ a∈H,c a∈H:=by intro a d;change a•b=b at d;change c a•b=b;simpa only[d,j] using (e a b).symm
 have f:∀ a,a⁻¹*c a∈H->a∈H:=by
  intro a d;have l:c a•b=a•b:=by have h:=Xc (a• ·) d;simpa only[smul_smul,mul_inv_cancel_left] using h
  exact k _ (by rw[e,j,l])
 exact Ug c i H (J4 c i H g f) g f
open scoped BigOperators
lemma Ob(P Q:o[X]):(P*Q.derivative).coeff (P.natDegree+Q.natDegree-1)= P.leadingCoeff*Q.leadingCoeff*Q.natDegree:=by
 rcases a:Q.natDegree with _ | n;·simp[TU a]
 ·rw[Nat.add_succ_sub_one,coeff_mul_add_eq_of_natDegree_le GM
   ((WU Q).trans_eq (by omega)),coeff_derivative,leadingCoeff,leadingCoeff,a,Nat.cast_add_one,Y8]
lemma Mb(P Q:o[X]):(P*Q.derivative).natDegree<=P.natDegree+Q.natDegree-1:=by
 by_cases h:Q.natDegree=0;·simp[TU h]
 ·have a:=TI (p:=P) (q:=Q.derivative);have b:=WU Q;omega
lemma I8{P Q:o[X]}(b:P≠0)(c:Q≠0)(d:P.natDegree≠Q.natDegree):(P.derivative*Q-P*Q.derivative).natDegree=P.natDegree+Q.natDegree-1:=by
 apply natDegree_eq_of_le_of_coeff_ne_zero;·have a:=Mb Q P;have f:=Mb P Q;rw[Z3 Q,EM Q.natDegree] at a;exact (natDegree_sub_le _ _).trans (max_le a f)
 ·rw[coeff_sub,Ob,Z3 P.derivative,EM P.natDegree,Ob];have e:Q.leadingCoeff*P.leadingCoeff*(P.natDegree:o)-
   P.leadingCoeff*Q.leadingCoeff*(Q.natDegree:o)=((P.natDegree:o)-Q.natDegree)*P.leadingCoeff*Q.leadingCoeff:=by ring
  rw[e];exact Zd (Zd (EY.mpr (by exact_mod_cast d))
   (Zl.mpr b)) (Zl.mpr c)
lemma Th{g:H o}(h:0<Ae g):(Ct g).natDegree=Ae g+(Al g (Aa g W9)).natDegree-1:=by
 let P:=g.num;let Q:=g.denom;let d:=max P.natDegree Q.natDegree;let S:=Al g (Aa g W9);have i:=Tg h;have f:=g.denom_ne_zero;change (P.derivative*Q-P*Q.derivative).natDegree=d+S.natDegree-1;by_cases a:Q.natDegree<P.natDegree
 ·have b:S= Q:=by have c:Aa g W9=W9:=EV a;simp[S,c,Al,Q]
  rw[I8 i f a.ne.symm,b,show d=P.natDegree from MD a.le]
 ·by_cases e:P.natDegree= Q.natDegree
  ·let y:=P.leadingCoeff/Q.leadingCoeff;have b:S=P-C y*Q:=by
    have c:Aa g W9=W7 y:=by
     change (if Q.natDegree<P.natDegree then W9 else
      if P.natDegree= Q.natDegree then W7 (P.leadingCoeff/Q.leadingCoeff)
      else W7 0)=_
     rw[Zg a,EV e]
    rw[show S=Al g (Aa g W9) from rfl,c];rfl
   have n:S≠0:=Bg h _;have l:S.natDegree<d:=(C5 h _).mpr rfl;have k:d= Q.natDegree:=EW ((OI.mp a));have m:=(k▸l).ne;have j:=I8 n f m;rw[b,Es] at j;rw[j,k,EM Q.natDegree,<- b]
  ·have b:S=P:=by
    have c:Aa g W9=W7 0:=by
     change (if Q.natDegree<P.natDegree then W9 else
      if P.natDegree= Q.natDegree then W7 (P.leadingCoeff/Q.leadingCoeff)
      else W7 0)=_
     rw[Zg a,Zg e]
    simp[S,c,Al,P]
   rw[I8 i f e,b,show d= Q.natDegree from EW (OI.mp a),EM]
lemma Jj{p:o[X]}{f:W o->O}(a:∀ x:o,f (W7 x)=p.rootMultiplicity x):∑ᶠ z,f z=p.natDegree+f W9:=by
 classical
 let e:o ↪ W o:=⟨W7,Xh⟩;let s:=p.roots.toFinset.map e;have b:W9∉s:=by simp[s,e]
 have c:Function.support f⊆(↑(XC W9 s):Set (W o)):=by
  intro z d;cases z with
  | infty=>simp
  | coe x=>
   apply QG
   apply Finset.mem_map.mpr
   refine ⟨x,BA.mpr ?_,rfl⟩
   rw[<- Multiset.count_pos,UN,<- a]
   exact Nat.pos_of_ne_zero d
 rw[X3 f c,TN b,EM];congr 1;rw[show s=p.roots.toFinset.map e from rfl,Finset.sum_map];simp_rw[show ∀ x,f (e x)=p.rootMultiplicity x from a,<- UN];rw[Multiset.toFinset_sum_count_eq,(AZ p).natDegree_eq_card_roots]
lemma Cz{g:H o}(e:0<Ae g)(y:W o):(∑ᶠ z:W o,(Aa g ⁻¹' {y}).indicator (Ac g) z)= Ae g:=by
 let p:=Al g y;let f:=(Aa g ⁻¹' {y}).indicator (Ac g);have c (z:W o) (h:Aa g z=y):f z=Ac g z:=Set.indicator_of_mem (show z∈Aa g ⁻¹' {y} from h) _;have b (z:W o) (h:Aa g z≠y):f z=0:=Set.indicator_of_notMem (show z∉Aa g ⁻¹' {y} from h) _;have d (x:o):f (W7 x)=p.rootMultiplicity x:=by
  by_cases h:Aa g (W7 x)=y;·rw[c _ h];change (Al g (Aa g (W7 x))).rootMultiplicity x=_;rw[h]
  ·rw[b _ h];exact (MN (λj=>h ((Bq g x y).mp j))).symm
 rw[Jj d];have a:=Dk g y;by_cases h:Aa g W9=y
 ·rw[c _ h];change p.natDegree+(Ae g-
   (Al g (Aa g W9)).natDegree)=Ae g
  rw[h];exact Nat.add_sub_of_le a
 ·have i:=mt (C5 e y).mp h;rw[b _ h,KE];exact DD a (OI.mp i)
lemma F5{g:H o}(a:0<Ae g):(∑ᶠ z:W o,(Ac g z-1))=2*Ae g-2:=by rw[Jj (E6 a),Th a];let d:=Ae g;let n:=(Al g (Aa g W9)).natDegree;have b:=(C5 a _).mpr rfl;change d+n-1+(d-n-1)=2*d-2;omega
lemma Bi{g:H o}(a:0<Ae g):{z | Ac g z≠1}.Finite:=by
 let W:=Ct g;refine ((W.finite_setOfPred_isRoot (Do a)).image
  W7).insert W9 |>.subset ?_
 intro z b;cases z with
 | infty=>exact GV _ _
 | coe x=>
  apply AO
  refine ⟨x,?_,rfl⟩
  apply (JT (Do a)).mp
  rw[<- E6 a]
  exact Nat.sub_pos_of_lt (BL (Aw a _) (Ne.symm b))
lemma Lz{g:H o}(b:0<Ae g)(y:W o):((Aa g) ⁻¹' {y}).ncard<=Ae g:=by have c:=A2 g.isCoprime_num_denom b y;have a:=Cz b y;rw[<- finsum_mem_def] at a;rw[AU _ c] at a;rw[BM _ c,<- a,QU];exact IQ λz _=>Aw b z
lemma Jo{g:H o}(c:0<Ae g)(y:W o)(d:∀ z,Aa g z=y->Ac g z=1):((Aa g) ⁻¹' {y}).ncard=Ae g:=by
 have b:=A2 g.isCoprime_num_denom c y;have a:=Cz c y;rw[<- finsum_mem_def] at a;rw[AU _ b] at a;rw[BM _ b,<- a,QU];refine BJ rfl λz e=> ?_;exact (d z (b.mem_toFinset.mp e)).symm
lemma Bk(r:H o):∀ᶠ z:o in EA,r.denom.eval₂ (Zb o) z≠0:=(r.denom.finite_setOfPred_isRoot r.denom_ne_zero).compl_mem_cofinite
lemma Sh(r:H o):∀ᶠ z:o in EA,Za (Zb o) z r⁻¹=(Za (Zb o) z r)⁻¹:=by
 by_cases hr:r=0;·simp[hr]
 filter_upwards[Bk r,Bk r⁻¹] with z c d;have h:Za (Zb o) z r⁻¹*Za (Zb o) z r=1:=by rw[<- TQ (Zb o) z d c,QM hr,RatFunc.eval_one]
 have b:Za (Zb o) z r≠0:=by intro a;rw[a,NV] at h;exact PA h
 simpa using (TV b).mpr h
lemma Is{u g r:Xe o}(hr:r∈o⟮u,g⟯):∃ H:o × o->o,∀ᶠ z:o in EA,Za (Zb o) z r= H (Za (Zb o) z u,Za (Zb o) z g):=by
 refine IntermediateField.adjoin_induction (F:=o)
  (p:=λa _=>∃ H:o × o->o,∀ᶠ z:o in EA,Za (Zb o) z a= H (Za (Zb o) z u,Za (Zb o) z g))
  ?_ ?_ ?_ ?_ ?_ hr
 ·intro a c;rcases mem_insert_iff.mp c with k | k;·subst a;exact ⟨CN,Zn λ_=>rfl⟩
  ·rw[Y0] at k;subst a;exact ⟨GH,Zn λ_=>rfl⟩
 ·intro a;refine ⟨λ_=>a,Zn λz=> ?_⟩;rw[QI,RatFunc.eval_C,RingHom.id_apply]
 ·rintro a b _ _ ⟨A,c⟩ ⟨B,e⟩;refine ⟨λv=>A v+B v,?_⟩;filter_upwards[c,e,Bk a,Bk b] with z d j f i;rw[RatFunc.eval_add (Zb o) z f i,d,j]
 ·rintro a _ ⟨A,c⟩;refine ⟨λv=>(A v)⁻¹,?_⟩;filter_upwards[c,Sh a] with z d h;rw[h,d]
 ·rintro a b _ _ ⟨A,c⟩ ⟨B,e⟩;refine ⟨λv=>A v*B v,?_⟩;filter_upwards[c,e,Bk a,Bk b] with z d j f i;rw[TQ (Zb o) z f i,d,j]
lemma D8{u g:Xe o}(l:o⟮u,g⟯ = ⊤):∃ B:Set (W o),B.Finite∧ InjOn (λz=>(Aa u z,Aa g z)) Bᶜ :=by
 have p:EP∈o⟮u,g⟯ :=l.symm▸LV;have ⟨H,n⟩:=Is p;let d:={z:o | z=H (Za (Zb o) z u,Za (Zb o) z g)∧ u.denom.eval z≠0/\g.denom.eval z≠0};have m:d∈(EA:Ys o):=by filter_upwards[n,Bk u,Bk g] with z e E D;exact ⟨by simpa using e,E,D⟩
 let B:=XC W9 (W7 '' dᶜ);have k:B.Finite:=((mem_cofinite.mp m).image W7).insert _;refine ⟨B,k,?_⟩;intro x G y I j;have f (v:W o) (i:v∈Bᶜ):∃ a:o,v=W7 a/\a∈d:=by have F:v≠W9:=λh=>i (h▸GV _ _);obtain ⟨a,rfl⟩:=Yc.mp F;refine ⟨a,rfl,?_⟩;by_contra h;exact i (AO _ ⟨a,h,rfl⟩)
 obtain ⟨a,rfl,q,t,s⟩:=f x G;obtain ⟨b,rfl,w,C,A⟩:=f y I;have c (r:Xe o) (z:o) (e:r.denom.eval z≠0):Aa r (W7 z)=W7 (Za (Zb o) z r):=by
  change (if r.denom.eval z=0 then W9 else
   W7 (r.num.eval z/r.denom.eval z))=_
  rw[Zg e];rfl
 apply Xc W7;rw[q,w];congr 1;exact DM
  (Xh (by simpa only[c u a t,c u b C] using Xc CN j))
  (Xh (by simpa only[c g a s,c g b A] using Xc GH j))
lemma F2{u g f:Xe o}(i:0<Ae g)(q:Ae f=Ae g)(M:o⟮u,g⟯ = ⊤)(W:Semiconj (Aa u) (Aa g) (Aa f))(a b:W8 o)(K:Aa f a=Aa u b):∃ z,Aa u z=a/\Aa g z=b:=by
 let U:=Aa u;let G:=Aa g;let F:=Aa f;let y:=λz=>(U z,G z);have l:=q.symm▸i;have ⟨B,E,hi⟩:=D8 M;let C:=G '' (B∪{z | Ac g z≠1});have H:=(E.union (Bi i)).image G;have O (v:W8 o) (r:v∉C):∀ w,F w=U v->(w,v)∈range y:=by
  let s:=G ⁻¹' {v};let t:=F ⁻¹' {U v};let e:s->t:=λz=>⟨U z.val,((W z.val).symm.trans (Xc U z.property))⟩;have hs:=A2 g.isCoprime_num_denom i v;have ht:=A2 f.isCoprime_num_denom l (U v);let:=hs.to_subtype;let:=ht.to_subtype;have p:Injective e:=by
   intro z A k;have n (x:s):x.val∈Bᶜ :=λj↦
    r ⟨x.val,Or.inl j,x.property⟩
   exact Xl (hi (n z) (n A)
    (DM (Xc X8 k) (z.property.trans A.property.symm)))
  have Q:Nat.card t<=Nat.card s:=by
   rw[Nat.card_coe_set_eq,Nat.card_coe_set_eq,Jo i v (λz d↦
    FJ.mp λh=>r ⟨z,Or.inr h,d⟩),<- q]
   exact Lz l (U v)
  have I:=DD (Nat.card_le_card_of_injective e p) Q;have Y:=((Nat.bijective_iff_injective_and_card e).mpr ⟨p,I⟩).2;intro w m;have ⟨z,d⟩:=Y ⟨w,m⟩;exact ⟨z.val,DM (Xc X8 d) z.property⟩
 have hp:=(B3 u).prodMk
   (B3 g)
 have J:=(YJ hp).isClosed;have d0:(a,b)∈range y:=by
  rw[<- J.closure_eq,mem_closure_iff];intro N S a0;have ⟨L,R,P,T,Z,hb,X⟩:=isOpen_prod_iff.mp S a b a0;let V:=R∩U ⁻¹' (F '' L);have hV:=T.inter
   ((F6 f.isCoprime_num_denom l L P).preimage (B3 u))
  have b0:b∈V:=⟨hb,⟨a,Z,K⟩⟩;have ⟨c,hc⟩:=IS.exists_mem_open hV ⟨b,b0⟩;have c0:=OC c ((hV.preimage BP).mem_nhds hc);have ⟨x,j,D⟩:=c0.exists_notMem_finite (H.preimage Xh.injOn);have ⟨w,m,k⟩:=j.2;exact ⟨(w,W7 x),X ⟨m,j.1⟩,O _ D w k⟩
 have ⟨z,d⟩:=d0;exact ⟨z,Xc CN d,Xc GH d⟩
def Ai(ν:W o->O):ℚ:=2-∑ᶠ z,(1-(ν z:ℚ)⁻¹)
lemma Dy{g:Xe o}(l:0<Ae g){ν μ:W8 o->O}(J:∀ z,0<ν z)(c0:∀ z,0<μ z)(d0:{z | ν z≠1}.Finite)(m:{z | μ z≠1}.Finite)(U:∀ z,μ (Aa g z) ∣ ν z*Ac g z):Ai ν<=Ae g*Ai μ∧(Ai ν=Ae g*Ai μ↔∀ z,μ (Aa g z)=ν z*Ac g z):=by
 classical
 let G:=Aa g;let e:=Ac g;let d:=Ae g;let A (z:W8 o):ℚ:=1-(ν z:ℚ)⁻¹;let B (w:W8 o):ℚ:=1-(μ w:ℚ)⁻¹;let E (z:W8 o):ℚ:=e z-(1:ℚ);let T (z:W8 o):ℚ:=(e z:ℚ)*B (G z);have u:∀ z,0<e z:=Aw l;have f:=Bi l;have k:=m.preimage' (λw _=>A2 g.isCoprime_num_denom l w);have y:HasFiniteSupport A:=d0.subset λz c=>by intro b;exact c (by simp[A,b])
 have e0:HasFiniteSupport B:=m.subset λz c=>by intro b;exact c (by simp[B,b])
 have F:HasFiniteSupport E:=f.subset λz c=>by intro b;exact c (by simp[E,e,b])
 have H:HasFiniteSupport T:=k.subset λz c=>by intro b;have a0:μ (G z)=1:=b;exact c (by simp[T,B,a0])
 have X:(∑ᶠ z,E z)=2*(d:ℚ)-2:=by
  let n (z:W8 o):=e z-1;have hn:support n⊆(↑f.toFinset:Set (W8 o)):=by intro z c;exact f.mem_toFinset.mpr (λb=>c (by simp[n,e,b]))
  have b:support E⊆(↑f.toFinset:Set (W8 o)):=by intro z c;exact f.mem_toFinset.mpr (λb=>c (by simp[E,e,b]))
  have q:=F5 l;change (∑ᶠ z,n z)=2*d-2 at q;rw[X3 n hn] at q;have Z:2<=2*d:=by dsimp only[d];omega
  rw[X3 E b];calc
   (∑ z∈f.toFinset,E z)=((∑ z∈f.toFinset,n z:O):ℚ):=by
    rw[Nat.cast_sum];exact BJ rfl λz _↦
     (Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (u z).ne')).symm
   _=_:=by rw[q,Nat.cast_sub Z];push_cast;rfl
 have Y:(∑ᶠ z,T z)=(d:ℚ)*∑ᶠ w,B w:=by
  have M:support T⊆(↑k.toFinset:Set (W8 o)):=λz c=>k.mem_toFinset.mpr (λh=>c (by have b:μ (G z)=1:=h;simp[T,B,b]));have Q:support B⊆(↑m.toFinset:Set (W8 o)):=λz c=>m.mem_toFinset.mpr (λb=>c (by simp[B,b]));rw[X3 T M,X3 B Q];rw[<- NM (g:=G)
   (λz c=>m.mem_toFinset.mpr (k.mem_toFinset.mp c)) T,VJ]
  refine BJ rfl λw hw=> ?_;have i:=A2 g.isCoprime_num_denom l w;have W:k.toFinset.filter (λz=>G z=w)=i.toFinset:=by ext z;rw[TM,k.mem_toFinset,i.mem_toFinset];change (μ (G z)≠1/\G z=w)↔G z=w;exact ⟨And.right,λb=>⟨b.symm▸m.mem_toFinset.mp hw,b⟩⟩
  rw[W];have I:=Cz l w;rw[<- finsum_mem_def,AU _ i] at I;calc
   (∑ z∈i.toFinset,T z)=∑ z∈i.toFinset,(e z:ℚ)*B w:=BJ rfl λz c=>by have b:G z=w:=i.mem_toFinset.mp c;simp only[T,b]
   _=(d:ℚ)*B w:=by rw[<- Finset.sum_mul,<- Nat.cast_sum,I]
 let D:=λz=>T z-E z;have C:HasFiniteSupport D:=H.sub F;have p (z:W8 o):D z<=A z/\(D z=A z↔μ (G z)=ν z*e z):=by
  have v:(0:ℚ)<μ (G z):=by exact_mod_cast c0 (G z)
  have x:(0:ℚ)<ν z:=by exact_mod_cast J z
  have b:D z=1-(e z:ℚ)/(μ (G z):ℚ):=by rw[KO];ring
  have b0:μ (G z)<=ν z*e z:=Nat.le_of_dvd (Nat.mul_pos (J z) (u z)) (U z);constructor;·rw[b];apply sub_le_sub_left;rw[IL v,YW,PM x];exact_mod_cast (b0.trans_eq (Z3 (ν z) (e z)))
  ·rw[b];unfold A;rw[sub_right_inj,CX v.ne',YW,TV x.ne'];norm_cast;rw[Z3];exact eq_comm
 let S:=(support A)∪support D;have j:S.Finite:=y.union C;have R:(∑ᶠ z,D z)<=∑ᶠ z,A z:=finsum_le_finsum' C y λz=>(p z).1;have t:(∑ᶠ z,D z)=(∑ᶠ z,A z)↔∀ z,D z=A z:=by
  refine ⟨λh z=> ?_,finsum_congr⟩;by_cases c:z∈S
  ·have K:support A⊆(↑j.toFinset:Set (W8 o)):=λa s=>j.mem_toFinset.mpr (Or.inl s);have L:support D⊆(↑j.toFinset:Set (W8 o)):=λa s=>j.mem_toFinset.mpr (Or.inr s);rw[X3 D L,X3 A K] at h;have N:∑ a∈j.toFinset,(A a-D a)=0:=by rw[Finset.sum_sub_distrib,h,RM]
   exact (Y2.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (λa _=>IW.mpr (p a).1)).mp N z (j.mem_toFinset.mpr c))).symm
  ·have P:A z=0:=FJ.mp (λh=>c (Or.inl h));have V:D z=0:=FJ.mp (λh=>c (Or.inr h));rw[P,V]
 have r:(∑ᶠ z,D z)=(d:ℚ)*(∑ᶠ w,B w)-(2*(d:ℚ)-2):=by rw[show (∑ᶠ z,D z)=(∑ᶠ z,T z)-(∑ᶠ z,E z) from finsum_sub_distrib H F,Y,X]
 unfold Ai;change 2-(∑ᶠ z,A z)<=(d:ℚ)*(2-∑ᶠ w,B w)∧(2-(∑ᶠ z,A z)=(d:ℚ)*(2-∑ᶠ w,B w)↔∀ z,μ (G z)=ν z*e z);refine ⟨by rw[r] at R;linarith,?_⟩;refine ⟨λh z=>(p z).2.mp (t.mp ?_ z),λh=> ?_⟩;·rw[r];linarith
 ·have b:=t.mpr λz=>(p z).2.mpr (h z);rw[r] at b;linarith
open scoped ENNReal
def E5:W o->Bool
 | W9=>true
 | W7 _=>NE
lemma H7(x:W o):x∈(chart (E5 x)).source:=by
 cases x with
 | infty=>exact X7 0
 | coe x=>exact Y6 x
lemma Rw{P:o[X]}{d:O}(a:P≠0)(b:P.natDegree<=d):(P.reflect d).rootMultiplicity 0=d-P.natDegree:=by
 rw[rootMultiplicity_eq_natTrailingDegree'];refine DD (natTrailingDegree_le_of_ne_zero ?_) (le_natTrailingDegree
  (YR.not.mpr a) ?_)
 ·rw[coeff_reflect,revAt_le (Nat.sub_le _ _),Nat.sub_sub_self b,coeff_natDegree];exact Zl.mpr a
 ·intro i c;rw[coeff_reflect,revAt_le (c.le.trans (Nat.sub_le _ _))];exact SY (by omega)
lemma Qk{P:o[X]}(a:P≠0)(x:o):Yj P.eval x=P.rootMultiplicity x:=by
 have ⟨Q,b,c⟩:=P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd a x;refine (P.differentiable.analyticAt x).analyticOrderAt_eq_natCast.mpr
  ⟨Q.eval,Q.differentiable.analyticAt x,λh=>c (GA.mpr h),.of_forall λz=> ?_⟩
 conv_lhs=>rw[b]
 simp
lemma Ie{P Q:o[X]}(c:P≠0){z:o}(b:Q.eval z≠0):Yj (λw=>P.eval w/Q.eval w) z=P.rootMultiplicity z:=by
 have a:Xd o (λw=>(Q.eval w)⁻¹) z:=(Q.differentiable.analyticAt z).inv b;change Yj (P.eval*λw=>(Q.eval w)⁻¹) z=_;rw[analyticOrderAt_mul (P.differentiable.analyticAt z) a,a.analyticOrderAt_eq_zero.mpr (RY b),KE,Qk c]
lemma S9 (b:Bool) (d:ℕ) (P Q:ℂ[X]) (a:ℂ):_root_.OMA.S_mo_116040.Ad.Ez b d (P-C a*Q)= _root_.OMA.S_mo_116040.Ad.Ez b d P-C a*_root_.OMA.S_mo_116040.Ad.Ez b d Q:=by
 cases b with
 | false=>rfl
 | true=>
  change (P-C a*Q).reflect d=P.reflect d-C a*Q.reflect d
  ext n
  simp
lemma A7 {g:RatFunc ℂ} (o:0<RatFunc.Ae g)
 (x:OnePoint ℂ):let b:=E5 x
 let c:=E5 (Aa g x)
 let z:=(chart b) x
 let G:=(chart c)∘Aa g∘(chart b).symm
 analyticOrderAt (fun w=>G w-G z) z=Ac g x:=by
 let P:=g.num
 let Q:=g.denom
 let d:=RatFunc.Ae g
 let y:=Aa g x
 let b:=E5 x
 let c:=E5 y
 let z:=(chart b) x
 let G:=(chart c)∘Aa g∘(chart b).symm
 let e:=_root_.OMA.S_mo_116040.Ad.Ez b d
 let A:=e P
 let B:=e Q
 let S:=Al g y
 have p:=Bg o y
 have t:e S≠0:=by
  dsimp only[e]
  cases b with
  | false=>exact p
  | true=>exact reflect_eq_zero_iff.not.mpr p
 have s:(e S).rootMultiplicity z=Ac g x:=by
  cases x with
  | coe x=>rfl
  | infty=>
   exact Rw p (Dk g y)
 have u:=(chart b).left_inv (H7 x)
 have k (w:ℂ):Aa g ((chart b).symm w)= _root_.OMA.S_mo_116040.Ad.B7 (A.eval w) (B.eval w):=_root_.OMA.S_mo_116040.Ad.T2 o b w
 have v:y=_root_.OMA.S_mo_116040.Ad.B7 (A.eval z) (B.eval z):=by
  change Aa g x=_
  rw[<- u]
  exact k z
 have D:=H7 y
 have r:G z=(chart c) y:=congrArg (chart c) (congrArg (Aa g) u)
 cases h:y with
 | infty=>
  have f:c=true:=by simp[c,h,E5]
  have m:_root_.OMA.S_mo_116040.Ad.B7 (A.eval z) (B.eval z)∈(chart true).source:=by rwa[<- v,<- f]
  have i:=(_root_.OMA.S_mo_116040.Ad.M8
   (_root_.OMA.S_mo_116040.Ad.Kg g.isCoprime_num_denom o b z)).mp m
  have n:G z=0:=by rw[r,f,h];exact Wc
  have j:(fun w=>G w-G z) =ᶠ[𝓝 z] (fun w=>(e S).eval w/A.eval w):=by
   filter_upwards[A.continuous.continuousAt.eventually_ne i] with w q
   have l:e S=B:=by rw[show S=Al g y from rfl,h];rfl
   rw[n,sub_zero,l]
   change (chart c) (Aa g ((chart b).symm w))=_
   rw[k,f,_root_.OMA.S_mo_116040.Ad.Kn q,(chart true).right_inv (by simp)]
  exact (analyticOrderAt_congr j).trans
   ((Ie t i).trans (congrArg Nat.cast s))
 | coe a=>
  have f:c=false:=by simp[c,h,E5]
  have m:_root_.OMA.S_mo_116040.Ad.B7 (A.eval z) (B.eval z)∈(chart false).source:=by rwa[<- v,<- f]
  have i:=(_root_.OMA.S_mo_116040.Ad.Mc _ _).mp m
  have n:G z=a:=by rw[r,f,h];exact Uk a
  have j:(fun w=>G w-G z) =ᶠ[𝓝 z] (fun w=>(e S).eval w/B.eval w):=by
   filter_upwards[B.continuous.continuousAt.eventually_ne i] with w q
   have l:e S=A-C a*B:=by
    rw[show S=Al g y from rfl,h]
    exact S9 b d P Q a
   rw[n,l,eval_sub,eval_mul,eval_C]
   change (chart c) (Aa g ((chart b).symm w))-a=_
   rw[k,f,_root_.OMA.S_mo_116040.Ad.J6 q,(chart false).right_inv (by simp)]
   field_simp
  exact (analyticOrderAt_congr j).trans
   ((Ie t i).trans (congrArg Nat.cast s))
def Ah(x:W o):ZD (W o) o:=chart (E5 x)
def Ax(F:W o->W o)(x:W o):o->o:=Ah (F x)∘F∘(Ah x).symm
lemma A9(x:W o):x∈(Ah x).source:=H7 x
lemma Cu(F:W o->W o)(x:W o):Ax F x (Ah x x)=Ah (F x) (F x):=by change Ah (F x) (F ((Ah x).symm (Ah x x)))=_;rw[(Ah x).left_inv (A9 x)]
lemma Bh{r:H o}(hr:0<Ae r)(x:W o):Xd o (Ax (Aa r) x) (Ah x x):=by
 apply Ed r.isCoprime_num_denom hr;change Aa r ((Ah x).symm (Ah x x))∈(Ah (Aa r x)).source;rw[(Ah x).left_inv (A9 x)];exact A9 _
lemma L0(F G:W o->W o)(c:Xo G)(x:W o):Ax (F∘G) x =ᶠ[𝓝 (Ah x x)]
  Ax F (G x)∘Ax G x:=by
 let a:=Ah x;let b:=Ah (G x);have d:=(c.continuousAt (x:=x)).tendsto.comp (a.tendsto_symm (A9 x));filter_upwards[d.eventually (b.open_source.mem_nhds (A9 (G x)))] with w e;exact (Xc (λy=>Ah (F (G x)) (F y)) (b.left_inv e)).symm
lemma Er{r q:H o}(hr:0<Ae r)(b:0<Ae q)(x:W o):Yj
  (λw=>Ax (Aa r∘Aa q) x w-
   Ax (Aa r∘Aa q) x (Ah x x))
  (Ah x x)=(Ac r (Aa q x)*Ac q x:O):=by
 let F:=Aa r;let G:=Aa q;let a:=Ah x x;let B:=Ax F (G x);let A:=Ax G x;have f:=Bh b x;have g:Xd o (B · - B (A a)) (A a):=by have h:=Bh hr (G x);rw[show A a=Ah (G x) (G x) from Cu G x];exact h.sub Xx
 have j:=B2 q.isCoprime_num_denom b;have c:=L0 F G j x;have i:=c.eq_of_nhds;calc
  _=Yj ((B · - B (A a))∘A) a:=by apply DB;filter_upwards[c] with w k;exact congrArg₂ Sub.sub k i
  _=_:=by
   have d:Yj (A · - A a) a=Ac q x:=A7 b x;have e:Yj (B · - B (A a)) (A a)=Ac r (G x):=by rw[show A a=Ah (G x) (G x) from Cu G x];exact A7 hr (G x)
   rw[g.analyticOrderAt_comp f,d,e,ENat.natCast_mul]
lemma Bb{f:o->o}{a:o}{n:O}(q:Xd o f a)(j:Yj (f · - f a) a=(n:ℕ∞)):∃ e:o->o,Xd o e a/\e a=0/\DJ e a≠0∧∀ᶠ w in 𝓝 a,f w=f a+(e w)^n:=by
 have s:¬ ∀ᶠ w in 𝓝 a,f w=f a:=by intro h;have t:=analyticOrderAt_eq_top.mpr (h.mono λw c=>Y2.mpr c);exact ENat.natCast_ne_top n (j.symm.trans t)
 have ⟨k,e,_,b,g,d,i⟩:=OMA.S_mo_116040.D4 q s;have p:Yj e a=1:=by simpa[g] using b.analyticOrderAt_sub_eq_one_of_deriv_ne_zero d
 have m:Yj (e^k) a=(k:ℕ∞):=by rw[OQ b,p,nsmul_one]
 have l:(f · - f a) =ᶠ[𝓝 a] e^k:=i.mono λw c=>by simp[c]
 have r:k=n:=by exact_mod_cast m.symm.trans ((DB l).symm.trans j)
 exact ⟨e,b,g,d,r▸i⟩
lemma Fg{f g:o->o}{a:o}{n:O}(c:0<n)(k:Xd o f a)(l:Xd o g a)(h:∀ᶠ w in 𝓝 a,f w^n=g w^n):∃ b:o,b^n=1/\(λw=>f w) =ᶠ[𝓝 a] (λw=>b*g w):=by
 let R:={b:o // b∈EI n (1:o)};by_contra! d;have i (b:R):∀ᶠ w in 𝓝[≠] a,f w≠(b:o)*g w:=(k.eventually_eq_or_eventually_ne (Xx.mul l)).resolve_left
   (d b ((Y5 c 1).mp b.property))
 have e:∀ᶠ r in 𝓝[≠] a,XH:=by filter_upwards[ZC h,OF.mpr i] with w m p;have ⟨b,q,j⟩:=OMA.S_mo_116040.Gx c m;exact p ⟨b,(Y5 c 1).mpr q⟩ j
 exact e.exists.choose_spec
lemma Py{s t:o->o}{a:o}{p q m n:O}(Q:Xd o s a)(S:Xd o t a)(R:s a=0)(h0:t a=0)(N:Yj s a=(p:ℕ∞))(P:Yj t a=(q:ℕ∞))(f0:0<p)(g0:0<q)(hn:0<n)(E:∀ᶠ w in 𝓝 a,s w^m=t w^n)(a0:∃ V∈𝓝 a,InjOn (λw=>(s w,t w)) (V \ {a})):Nat.Coprime p q:=by
 obtain ⟨V,hV,Z⟩:=a0;obtain ⟨e,i,k,j,hS⟩:=Bb Q (by simpa[R] using N);let L:=i.hasStrictDerivAt.localInverse _ _ _ j;have G:=i.hasStrictDerivAt.eventually_left_inverse j;have J:∀ᶠ w in 𝓝 (0:o),e (L w)=w:=by simpa only[k] using i.hasStrictDerivAt.eventually_right_inverse j
 have y:L 0=a:=by simpa only[k] using G.self_of_nhds
 have F:Xd o L 0:=by simpa only[k] using i.analyticAt_localInverse j
 have z:BW L (𝓝 0) (𝓝 a):=y▸F.continuousAt;let T:=t∘ L;have hT:Xd o T 0:=(y.symm▸S).comp F;have A:T 0=0:=by simp[T,y,h0]
 have U:Yj T 0=(q:ℕ∞):=by have e0:T∘e =ᶠ[𝓝 a] t:=G.mono λw b=>Xc t b;have h:=analyticOrderAt_comp_of_deriv_ne_zero (f:=T) i j;rw[DB e0,k,P] at h;exact h.symm
 obtain ⟨r,hr,_,_,I⟩:=Bb hT (by simpa[A] using U);have hM:p*m=q*n:=by
  have h:=DB (show s^m =ᶠ[𝓝 a] t^n from E);rw[OQ Q,OQ S,N,P] at h;have W:((m*p:O):ℕ∞)=((n*q:O):ℕ∞):=by simpa using h
  exact_mod_cast (show ((p*m:O):ℕ∞)=((q*n:O):ℕ∞) by simpa only[Z3] using W)
 have K:∀ᶠ w in 𝓝 (0:o),s (L w)=w^p:=by filter_upwards[z.eventually hS,J] with w b j0;simpa only[R,KK,j0] using b
 have b0:∀ᶠ w in 𝓝 (0:o),r w^(q*n)=w^(q*n):=by filter_upwards[z.eventually E,K,I] with w b k0 g;rw[A,KK] at g;change t (L w)=r w^q at g;rw[k0,g,<- QQ,<- QQ,hM] at b;exact b.symm
 obtain ⟨D,_,q0⟩:=Fg (Nat.mul_pos g0 hn) hr Ya b0;by_contra hc;let d:=p.gcd q;have B:0<d:=Nat.gcd_pos_of_pos_left _ f0;let:YD d:=⟨B.ne'⟩;obtain ⟨c,u⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot o d;have o0:=(u.pow_eq_one_iff_dvd p).mpr (Nat.gcd_dvd_left p q);have p0:=(u.pow_eq_one_iff_dvd q).mpr (Nat.gcd_dvd_right p q);have m0:c≠0:=λh=>(PA:(0:o)≠1)
  (by simpa[h,ED B.ne'] using u.pow_eq_one)
 have n0:=u.ne_one (BL B λh=>hc h.symm);have hZ:BW (λw:o=>c*w) (𝓝 0) (𝓝 0):=by have X:Xo (λw:o=>c*w):=Yk.mul AL;simpa using X.continuousAt (x:=(0:o)) |>.tendsto
 have d0:∀ᶠ w in 𝓝 (0:o),t (L w)=(D*w)^q:=by filter_upwards[I,q0] with w g l0;rw[A,KK] at g;simpa only[T,comp_apply,id_eq,l0] using g
 have H:∀ᶠ w in 𝓝 (0:o),L w∈V/\e (L w)=w∧ s (L w)=w^p/\t (L w)=(D*w)^q:=(z.eventually hV).and (J.and (K.and d0));have Y:∀ᶠ _w in 𝓝[≠] (0:o),XH:=by
  filter_upwards[ZC H,ZC (hZ.eventually H),X0] with w b l C;have M (v:o) (hv:v≠0) (i0:e (L v)=v):L v≠a:=λh=>hv (i0.symm.trans (h▸k));have c0:=Z (show L w∈V \ {a} from ⟨b.1,M w C b.2.1⟩)
   (show L (c*w)∈V \ {a} from ⟨l.1,M _ (Zd m0 C) l.2.1⟩) (by
    apply DM;·change s (L w)=s (L (c*w));rw[b.2.2.1,l.2.2.1,JO,o0,AV]
    ·change t (L w)=t (L (c*w));rw[b.2.2.2,l.2.2.2,PR D c w,JO c,p0,AV])
  exact n0 (Z7 C
   (l.2.1.symm.trans ((Xc e c0).symm.trans (b.2.1.trans (AV w).symm))))
 exact Y.exists.choose_spec
lemma Dl{u g f:H o}(b:0<Ae u)(e:0<Ae g)(d:0<Ae f)(h:Semiconj (Aa u) (Aa g) (Aa f))(x:W o):Ac f (Aa u x)*Ac u x= Ac u (Aa g x)*Ac g x:=by
 have c:Aa u∘Aa g= Aa f∘Aa u:=funext h;have a:=Er b e x;rw[c,Er d b x] at a;exact_mod_cast a
lemma Fc{u g f:Xe o}(c:0<Ae u)(i:0<Ae g)(M:0<Ae f)(e0:o⟮u,g⟯ = ⊤)(h:Semiconj (Aa u) (Aa g) (Aa f))(x:W8 o):Nat.Coprime (Ac u x) (Ac g x):=by
 let U:=Aa u;let G:=Aa g;let F:=Aa f;let E:=Ah x;let a:=E x;let S:=Ax U x;let T:=Ax G x;let A:=Ax F (U x);let B:=Ax U (G x);have m:=Bh c x;have n:=Bh i x;have I:S a=Ah (U x) (U x):=Cu U x;have J:T a=Ah (G x) (G x):=Cu G x;have R:Xd o A (S a):=I.symm▸Bh M (U x);have X:Xd o B (T a):=J.symm▸Bh c (G x);have W:Yj (A · - A (S a)) (S a)=Ac f (U x):=by rw[I];exact A7 M (U x)
 have Y:Yj (B · - B (T a)) (T a)=Ac u (G x):=by rw[J];exact A7 c (G x)
 have ⟨e,d,L,s,hE⟩:=Bb R W;have ⟨k,j,N,t,hK⟩:=Bb X Y;have K:A∘ S =ᶠ[𝓝 a] B∘T:=by have Q:=L0 F U (B2 u.isCoprime_num_denom c) x;have C:=L0 U G (B2 g.isCoprime_num_denom i) x;rw[show U∘G=F∘U from funext h] at C;exact Q.symm.trans C
 have i0:∀ᶠ w in 𝓝 a,e (S w)^Ac f (U x)= k (T w)^Ac u (G x):=by have hc:A (S a)=B (T a):=K.eq_of_nhds;filter_upwards[K,m.continuousAt.tendsto.eventually hE,n.continuousAt.tendsto.eventually hK] with w b r0 s0;change A (S w)=B (T w) at b;rw[r0,s0,hc] at b;exact ET b
 have j0:Yj (e∘ S) a=Ac u x:=by rw[d.analyticOrderAt_comp m,show Yj e (S a)=1 by simpa[L] using d.analyticOrderAt_sub_eq_one_of_deriv_ne_zero s,AV];exact A7 c x
 have l0:Yj (k∘T) a=Ac g x:=by rw[j.analyticOrderAt_comp n,show Yj k (T a)=1 by simpa[N] using j.analyticOrderAt_sub_eq_one_of_deriv_ne_zero t,AV];exact A7 i x
 apply Py (d.comp m) (j.comp n) L N j0 l0
  (Aw c x) (Aw i x)
  (Aw c (G x)) i0
 have ⟨p,Z,f0⟩:=D8 e0;let z:=d.hasStrictDerivAt.localInverse _ _ _ s;let P:=j.hasStrictDerivAt.localInverse _ _ _ t;have b0:=d.hasStrictDerivAt.eventually_left_inverse s;have g0:=j.hasStrictDerivAt.eventually_left_inverse t;have q:=E.tendsto_symm (A9 x);have r (w:o):w∈E.target:=by simp[E,Ah]
 have o0:=B2 u.isCoprime_num_denom c;have d0:=B2 g.isCoprime_num_denom i;let V:={w:o | E.symm w∈(p \ {x})ᶜ ∧ U (E.symm w)∈(Ah (U x)).source∧ G (E.symm w)∈(Ah (G x)).source∧ z (e (S w))=S w/\P (k (T w))=T w};refine ⟨V,?_,?_⟩
 ·have a0:(p \ {x})ᶜ ∈ 𝓝 x:=((Z.subset EJ).isClosed.isOpen_compl).mem_nhds (by simp);have n0:=((o0.continuousAt (x:=x)).tendsto.comp q).eventually
   ((Ah (U x)).open_source.mem_nhds (A9 (U x)))
  have c0:=((d0.continuousAt (x:=x)).tendsto.comp q).eventually
   ((Ah (G x)).open_source.mem_nhds (A9 (G x)))
  exact (q.eventually a0).and (n0.and (c0.and
   ((m.continuousAt.tendsto.eventually b0).and (n.continuousAt.tendsto.eventually g0))))
 ·intro v l w b D;have H (y:o) (O:y∈V \ {a}):E.symm y∈pᶜ :=by
   intro q0;exact O.1.1 ⟨q0,λp0=>O.2
    ((E.right_inv (r y)).symm.trans (Xc E p0))⟩
  have k0:=l.1.2.2.2.1.symm.trans
   ((Xc z (Xc CN D)).trans b.1.2.2.2.1)
  have m0:=l.1.2.2.2.2.symm.trans
   ((Xc P (Xc GH D)).trans b.1.2.2.2.2)
  have h0:=f0 (H v l) (H w b) (DM
   ((Ah (U x)).injOn l.1.2.1 b.1.2.1 k0)
   ((Ah (G x)).injOn l.1.2.2.1 b.1.2.2.1 m0))
  exact E.symm.injOn (r v) (r w) h0
def Bp(u:H o)(a:0<Ae u)(y:W o):O:=(A2 u.isCoprime_num_denom a y).toFinset.lcm (Ac u)
lemma Dm{u:H o}(a:0<Ae u)(y:W o)(k:O):Bp u a y ∣ k↔∀ z,Aa u z=y->Ac u z ∣ k:=by
 rw[Bp,SR];exact forall_congr' λz↦
  imp_congr ((A2 u.isCoprime_num_denom a y).mem_toFinset) Iff.rfl
lemma Ea{u:H o}(a:0<Ae u)(x:W o):Ac u x ∣ Bp u a (Aa u x):=(Dm a _ _).mp GI x rfl
lemma K9{u:H o}(a:0<Ae u)(y:W o):0<Bp u a y:=by apply Nat.pos_of_ne_zero;exact KB.mpr λz _=>(Aw a z).ne'
lemma El{u:H o}(a:0<Ae u):{y | Bp u a y≠1}.Finite:=by
 refine ((Bi a).image (Aa u)).subset ?_;intro y c;by_contra h;apply c;exact Nat.dvd_one.mp ((Dm a y 1).mpr λz d↦
  by simp[show Ac u z=1 from FJ.mp λb=>h ⟨z,b,d⟩])
def Ey(u:H o)(a:0<Ae u)(x:W o):O:=Bp u a (Aa u x)/Ac u x
lemma Fd{u:H o}(a:0<Ae u)(x:W o):Ey u a x*Ac u x= Bp u a (Aa u x):=Nat.div_mul_cancel (Ea a x)
lemma K8{u:H o}(a:0<Ae u)(x:W o):0<Ey u a x:=by apply Nat.pos_of_ne_zero;intro h;have b:=Fd a x;rw[h,PV] at b;exact (K9 a _).ne' b.symm
lemma F4{u:H o}(a:0<Ae u):{x | Ey u a x≠1}.Finite:=by
 refine ((El a).preimage'
  (λy _=>A2 u.isCoprime_num_denom a y)).subset ?_
 intro x c h;have b:=h;exact c (Nat.dvd_one.mp (by rw[<- b,<- Fd a x];exact AT _ _))
def Ak(g:H o)(ν:W o->O)(z:W o):O:=let n:=ν (Aa g z)
 n/n.gcd (Ac g z)
lemma G2{n m k:O}(a:0< m):n/n.gcd m ∣ k↔n ∣ m*k:=by rw[Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left n m) (Nat.gcd_pos_of_pos_right n a)];refine ⟨λh=>h.trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right n m) k),λh=> ?_⟩;rw[<- Nat.gcd_mul_right];exact Nat.dvd_gcd (AT n k) h
lemma Bn{g:H o}(a:0<Ae g)(ν:W o->O)(x:W o)(k:O):Ak g ν x ∣ k↔ν (Aa g x) ∣ Ac g x*k:=G2 (Aw a x)
lemma Ta{p q m n:O}(c:0< m)(h:p*m=q*n)(a:p.Coprime q):n/n.gcd m=p:=by
 have b:p*n.gcd m=n:=by rw[<- Nat.gcd_mul_left,h,Nat.gcd_mul_right,a.gcd_eq_one,AV]
 exact Nat.div_eq_of_eq_mul_left (Nat.gcd_pos_of_pos_right _ c) b.symm
lemma Fm{u g f:H o}(a:0<Ae u)(c:0<Ae g)(r:Ae f=Ae g)(n:o⟮u,g⟯ = ⊤)(h:Semiconj (Aa u) (Aa g) (Aa f)):Ak f (Bp u a)=Bp u a∧ Ak g (Ey u a)=Ey u a:=by
 let U:=Aa u;let G:=Aa g;let F:=Aa f;let e:=Bp u a;let m:=Ey u a;have b:=r.symm▸c;have p (x:W o):Ac u (G x)/(Ac u (G x)).gcd (Ac f (U x))= Ac u x:=Ta (Aw b _)
   (by simpa only[Z3] using Dl a c b h x)
   (Fc a c b n h x)
 have s:Ak f e=e:=by
  funext y;have i k:e y ∣ k↔Ak f e y ∣ k:=by
   rw[Bn b];rw[Dm,Dm];constructor
   ·intro l z A;have ⟨x,d,t⟩:=F2 c r n h y z A.symm;change U x=y at d;change G x=z at t;have j:=(G2 (k:=k) (Aw b (U x))).mp
     (by rw[p x];exact l x d)
    rwa[d,t] at j
   ·intro l x d;have w:=(h x).trans (Xc F d);have j:=l (G x) w;rw[<- d] at j;have v:=(G2 (Aw b (U x))).mpr j;rwa[p x] at v
  exact Nat.dvd_antisymm ((i _).mp GI) ((i _).mpr GI)
 refine ⟨s,?_⟩;funext x;have q (z:W o) (k:O):m z ∣ k↔e (U z) ∣ Ac u z*k:=Nat.div_dvd_iff_dvd_mul (Ea a z) (Aw a z);have i k:Ak g m x ∣ k↔m x ∣ k:=by
  rw[Bn c,q,q,<- Y8,← Dl a c b h,Y8,show U (G x)=F (U x) from h x];exact (Bn b e (U x) _).symm.trans
   (by rw[s])
 exact Nat.dvd_antisymm ((i _).mpr GI) ((i _).mp GI)
lemma Gr{g:H o}(l:2<=Ae g){ν:W o->O}(b:∀ z,0<ν z)(a:{z | ν z≠1}.Finite)(f:Ak g ν=ν):0<=Ai ν∧(Ai ν=0→∀ x,ν (Aa g x)=ν x*Ac g x):=by
 have c:0<Ae g:=by omega
 have e (x:W o):ν (Aa g x) ∣ ν x*Ac g x:=by rw[Z3];apply (Bn c ν x (ν x)).mp;rw[f]
 have ⟨j,i⟩:=Dy c b b a a e;refine ⟨?_,λh=>i.mp (by simp[h])⟩;by_contra! h;have d:(1:ℚ)<Ae g:=by exact_mod_cast (show 1<Ae g by omega)
 have k:=VU (sub_pos.mpr d) h;nlinarith only[j,k]
end
section
open Function Set Polynomial
open scoped BigOperators
lemma N6{g:H o}(h:0<Ae g)(c:A0 g=g)(z:W o):Ac g (Ag z)=Ac g z:=by
 have d:=Bm h.ne' z;rw[c] at d;have ⟨f,b⟩:=Fx c;have e (y:W o):Al g (Ag y)=(Al g y).map (t o):=by
  cases y with
  | infty=>exact b.symm
  | coe a=>
   change g.num-C ((t o) a)*g.denom=(g.num-C a*g.denom).map (t o)
   rw[LL,LK,MR,f,b]
 cases z with
 | infty=>rfl
 | coe a=>
  change (Al g (Aa g (Ag (W7 a)))).rootMultiplicity
   ((t o) a)=(Al g (Aa g (W7 a))).rootMultiplicity a
  rw[d,e]
  exact (WO (LeftInverse.injective Xy) a).symm
lemma Tw{g:H o}(b:0<Ae g)(ν μ:W o->O)(z:W o):Ak g (λw=>(ν w).lcm (μ w)) z=(Ak g ν z).lcm (Ak g μ z):=by
 have a k:Ak g (λw=>(ν w).lcm (μ w)) z ∣ k↔(Ak g ν z).lcm (Ak g μ z) ∣ k:=by simp only[Bn b,Nat.lcm_dvd_iff]
 exact Nat.dvd_antisymm ((a _).mpr GI) ((a _).mp GI)
lemma Mk{g:H o}(c:0<Ae g)(a:A0 g=g)(ν:W o->O)(z:W o):Ak g (ν∘Ag) z=Ak g ν (Ag z):=by
 have b:=Bm c.ne' z;rw[a] at b;simp only[Ak,comp_apply,b,N6 c a]
lemma R6{g:H o}(a:0<Ae g)(c:A0 g=g){ν:W o->O}(b:Ak g ν=ν):Ak g (λz=>(ν z).lcm (ν (Ag z)))= λz=>(ν z).lcm (ν (Ag z)):=by
 funext z;change Ak g (λw=>(ν w).lcm ((ν∘Ag) w)) z=_;rw[Tw a,Mk a c,b]
lemma Gd{ν:W o->O}(g:∀ z,0<ν z)(a:{z | ν z≠1}.Finite):(0<=Ai ν->{z | ν z≠1}.ncard<=4)∧(0<Ai ν->{z | ν z≠1}.ncard<=3):=by
 let A (z:W o):ℚ:=1-(ν z:ℚ)⁻¹;have i:support A⊆(↑a.toFinset:Set (W o)):=λz b=>a.mem_toFinset.mpr (λh=>b (by simp[A,h]));have f (z:W o) (b:z∈a.toFinset):(1/2:ℚ)<=A z:=by
  have m:ν z≠1:=a.mem_toFinset.mp b;have j:(2:ℚ)<=(ν z:ℚ):=by exact_mod_cast (show 2<=ν z from by have:=g z;omega)
  have k:(ν z:ℚ)⁻¹<=(1/2:ℚ):=by rw[TF,div_le_div_iff₀ (by linarith) (by norm_num)];simpa using j
  linarith
 have c:({z | ν z≠1}.ncard:ℚ)*(1/2)<=∑ᶠ z,A z:=by rw[X3 A i,BM _ a];simpa using IQ f
 have d:(0:ℚ)<=Ai ν→({z | ν z≠1}.ncard:ℚ)<=4:=by change 0<=2-(∑ᶠ z,A z)->_;intro h;linarith only[c,h]
 have e:(0:ℚ)<Ai ν→({z | ν z≠1}.ncard:ℚ)<4:=by change 0<2-(∑ᶠ z,A z)->_;intro h;linarith only[c,h]
 refine ⟨λh=> ?_,λh=> ?_⟩;·exact_mod_cast d h
 ·have l:{z | ν z≠1}.ncard<4:=by exact_mod_cast e h
  omega
def Br(k:O)(ν:W o->O)(z:W o):O:=k-k/ν z
lemma S8{k:O}{ν:W o->O}(z:W o)(b:0<ν z)(a:ν z ∣ k):(Br k ν z:ℚ)=(k:ℚ)*(1-(ν z:ℚ)⁻¹):=by
 rw[Br,Nat.cast_sub (Nat.div_le_self _ _),Nat.cast_div a (by exact_mod_cast b.ne'),WT,HH,KO]
lemma S7{k x y e:O}(hx:0<x)(h:0<e)(hy:y=x*e)(b:y ∣ k):k*(e-1)+(k-k/x)=e*(k-k/y):=by
 have c:(k/y)*e=k/x:=by
  have f:=hy.symm▸AT x e;have g:y/x=e:=by rw[hy,Nat.mul_div_cancel_left _ hx]
  simpa only[g] using Nat.div_mul_div b f
 have a (n:O):((k-k/n:O):ℤ)=(k:ℤ)-(k/n:O):=Nat.cast_sub (Nat.div_le_self _ _);apply Int.ofNat_inj.mp;simp only[Nat.cast_add,Nat.cast_mul,a,Nat.cast_sub (show 1<=e by omega)];have d:(k/y:O)*(e:ℤ)=(k/x:O):=by exact_mod_cast c
 linear_combination d
def Ds:W o->o[X]
 | W9=>1
 | W7 a=>X-C a
lemma Ga(z:W o):Ds z≠0:=by
 cases z with
 | infty=>exact AW
 | coe a=>exact UL a
open Classical in
lemma Oq(x:o)(y:W o):(Ds y).rootMultiplicity x=if y=W7 x then 1 else 0:=by
 cases y with
 | infty=>simp[Ds]
 | coe a=>simp[Ds,rootMultiplicity_X_sub_C,eq_comm]
lemma Ha{p:o[X]}(a:p≠0)(x:o)(n:O):(p^n).rootMultiplicity x=n*p.rootMultiplicity x:=by
 induction n with
 | zero=>simp
 | succ n b=>
  rw[XF,JS (Zd (Ye _ a) a),b,Nat.succ_mul]
lemma Ll {ι:Type*} (s:Finset ι) (p:ι->ℂ[X])
 (h:∀ i∈s,p i≠0) (x:ℂ):(∏ i∈s,p i).rootMultiplicity x=∑ i∈s,(p i).rootMultiplicity x:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert i s a d=>
  have b j (c:j∈s):=h j (Finset.mem_insert_of_mem c)
  rw[Finset.prod_insert a,Finset.sum_insert a,rootMultiplicity_mul (mul_ne_zero (h i (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr b)),d b]
lemma Jx{A B:o[X]}(b:A≠0)(a:B≠0)(h:∀ x,A.rootMultiplicity x=B.rootMultiplicity x):∃ c:o,c≠0/\A=C c*B:=by
 have e:A.roots=B.roots:=Multiset.ext.mpr λx=>by simpa using h x
 refine ⟨A.leadingCoeff/B.leadingCoeff,JK (Zl.mpr b) (Zl.mpr a),?_⟩;let r:=(B.roots.map λx=>X-C x).prod;have d:=(AZ B).eq_prod_roots;calc
  A=C A.leadingCoeff*r:=by conv_lhs=>rw[(AZ A).eq_prod_roots,e]
  _=C (A.leadingCoeff/B.leadingCoeff)*(C B.leadingCoeff*r):=by rw[<- Y8,<- DE,FD _ (Zl.mpr a)]
  _=C (A.leadingCoeff/B.leadingCoeff)*B:=Xc (_* ·) d.symm
def A4(k:O)(ν:W o->O)(a:{z | ν z≠1}.Finite):o[X]:=∏ z∈a.toFinset,Ds z^Br k ν z
lemma C8(k:O)(ν:W o->O)(a:{z | ν z≠1}.Finite):A4 k ν a≠0:=FK.mpr λz _=>Ye _ (Ga z)
lemma Ge(k:O)(ν:W o->O)(a:{z | ν z≠1}.Finite)(x:o):(A4 k ν a).rootMultiplicity x=Br k ν (W7 x):=by
 rw[A4,Ll _ _ (λz _↦
  Ye _ (Ga z))]
 simp only[Ha (Ga _),Oq];rw[RQ (W7 x)];·simp
 ·intro z _ d;simp[d]
 ·intro h;have c:=FJ.mp λb=>h (a.mem_toFinset.mpr b);simp[Br,c]
lemma Op{g:H o}(a:0<Ae g)(k:O)(ν:W o->O)(b:{z | ν z≠1}.Finite)(x:o):(∏ z∈b.toFinset,Al g z^Br k ν z).rootMultiplicity x= Ac g (W7 x)*Br k ν (Aa g (W7 x)):=by
 let y:=Aa g (W7 x);rw[Ll _ _ (λz _=>Ye _ (Bg a z)),RQ y];·rw[Ha (Bg a y),Z3];rfl
 ·intro z _ e;have hr:=λh=>e ((Bq g x z).mp h).symm;simp[Ha (Bg a z),MN hr]
 ·intro h;have d:=FJ.mp λc=>h (b.mem_toFinset.mpr c);simp[Br,d]
lemma Ps{g:H o}(a:0<Ae g){k:O}{ν:W o->O}(f:∀ z,0<ν z)(e:∀ z,ν z ∣ k)(b:{z | ν z≠1}.Finite)(d:∀ z,ν (Aa g z)=ν z*Ac g z):∃ c:o,c≠0/\(Ct g)^k*A4 k ν b= C c*∏ z∈b.toFinset,Al g z^Br k ν z:=by
 refine Jx
  (Zd (Ye _ (Do a)) (C8 k ν b))
  (FK.mpr λz _=>Ye _ (Bg a z)) ?_
 intro x;rw[JS (Zd (Ye _ (Do a))
  (C8 k ν b)),Ha (Do a),Ge,Op a,← E6 a]
 exact S7 (f _) (Aw a _) (d _) (e _)
lemma Lt{ν:W o->O}(c:∀ z,0<ν z)(a:{z | ν z≠1}.Finite):∃ k>0,∀ z,ν z ∣ k:=by
 refine ⟨a.toFinset.lcm ν,Nat.pos_of_ne_zero (KB.mpr
  λz _=>(c z).ne'),λz=> ?_⟩
 by_cases b:ν z=1;·rw[b];exact one_dvd _
 ·exact Finset.dvd_lcm (a.mem_toFinset.mpr b)
lemma Hc{k:O}{ν:W o->O}(e:∀ z,0<ν z)(c:∀ z,ν z ∣ k)(a:{z | ν z≠1}.Finite)(d:Ai ν=0):(∑ z∈a.toFinset,Br k ν z)=2*k:=by
 have b:=Y2.mp d |>.symm;have f:support (λz=>1-(ν z:ℚ)⁻¹)⊆(↑a.toFinset:Set (W o)):=λz g=>a.mem_toFinset.mpr λh=>g (by simp[h]);rw[X3 _ f] at b;apply Nat.cast_injective (R:=ℚ);push_cast;simp only[S8 _ (e _) (c _)];rw[<- VJ,b,Z3]
lemma Sw{g:H o}{x:o}(b:g.denom.eval x≠0)(z:W o):(Al g z).eval x= g.denom.eval x*(Ds z).eval (g.num.eval x/g.denom.eval x):=by
 cases z with
 | infty=>simp[Al,Ds]
 | coe a=>simp[Al,Ds];field_simp
def A1(g:H o)(x:o):o:=g.num.eval x/g.denom.eval x
lemma D5{g:H o}{x:o}(a:g.denom.eval x≠0):IR (A1 g) ((Ct g).eval x/(g.denom.eval x)^2) x:=by have h:=(g.num.hasDerivAt x).div (g.denom.hasDerivAt x) a;change IR (g.num.eval/g.denom.eval) _ x;simpa only[Ct,ND,EL] using h
lemma Mj{g:H o}(n:0<Ae g){k:O}{ν:W o->O}(f:∀ z,0<ν z)(d:∀ z,ν z ∣ k)(a:{z | ν z≠1}.Finite)(j:Ai ν=0)(h:∀ z,ν (Aa g z)=ν z*Ac g z):∃ c:o,c≠0/\∀ x,g.denom.eval x≠0→(DJ (A1 g) x)^k*(A4 k ν a).eval x= c*(A4 k ν a).eval (A1 g x):=by
 have ⟨c,m,i⟩:=Ps n f d a h;refine ⟨c,m,λx b=> ?_⟩;have l:(∏ z∈a.toFinset,Al g z^Br k ν z).eval x= g.denom.eval x^(2*k)*(A4 k ν a).eval (A1 g x):=by rw[eval_prod];simp_rw[WP,Sw b,JO];rw[Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Hc f d a j];simp only[A4,A1,eval_prod,WP]
 have e:=Xc (JQ x) i;rw[EL,WP,EL,IJ,l] at e;rw[(D5 b).deriv,div_pow,PN,CX (Ye _ (Ye _ b)),← QQ];simpa only[PR,Z3] using e
lemma Ub{k:O}{ν:W o->O}(a:0<k)(z:W o)(c:0<ν z)(b:ν z ∣ k):Br k ν z<k:=Nat.sub_lt a (Nat.div_pos (Nat.le_of_dvd a b) c)
lemma Km{k:O}{ν:W o->O}(d:0<k)(c:∀ z,0<ν z)(a:∀ z,ν z ∣ k)(b:{z | ν z≠1}.Finite)(x:o):(A4 k ν b).rootMultiplicity x<k:=by
 rw[Ge];exact Ub d _ (c _) (a _)
lemma I7{k:O}{ν:W o->O}(i:∀ z,0<ν z)(e:∀ z,ν z ∣ k)(a:{z | ν z≠1}.Finite)(g:Ai ν=0):(A4 k ν a).natDegree+Br k ν W9=2*k:=by
 classical
 have d (z:W o):(Ds z).natDegree=if z=W9 then 0 else 1:=by cases z<;>simp[Ds]
 rw[A4,natDegree_prod _ _
  (λz _=>Ye _ (Ga z))]
 simp only[JZ,d,mul_ite,NV,HH];rw[<- Hc i e a g];by_cases b:W9∈a.toFinset
 ·have f:(∑ z∈a.toFinset,if z=W9 then 0 else Br k ν z)=∑ z∈a.toFinset.erase W9,Br k ν z:=by rw[<- RR _ _ b,EV rfl,KE];refine BJ rfl λz c=> ?_;rw[Zg (Finset.mem_erase.mp c).1]
  rw[f,RR _ _ b]
 ·have m:ν W9=1:=FJ.mp λh=>b (a.mem_toFinset.mpr h);rw[show Br k ν W9=0 by simp[Br,m],KE];refine BJ rfl λz c=> ?_;have l:z≠W9:=λj=>b (j▸c);simp[l]
def B5(k:O)(ν:W o->O)(a:{z | ν z≠1}.Finite)(x:o):Z:=(‖(A4 k ν a).eval x‖^(1/(k:Z)))⁻¹
lemma N7{g:H o}(p:0<Ae g){k:O}{ν:W o->O}(q:0<k)(l:∀ z,0<ν z)(h:∀ z,ν z ∣ k)(b:{z | ν z≠1}.Finite)(j:Ai ν=0)(f:∀ z,ν (Aa g z)=ν z*Ac g z):∃ a:Z,0<a/\∀ x,g.denom.eval x≠0->(A4 k ν b).eval x≠0→(A4 k ν b).eval (A1 g x)≠0→‖DJ (A1 g) x‖*B5 k ν b (A1 g x)= a*B5 k ν b x:=by
 have ⟨c,n,i⟩:=Mj p l h b j f;refine ⟨‖c‖^(1/(k:Z)),HF (Zw.mpr n) _,λx s m e=> ?_⟩;have r:(k:Z)≠0:=by exact_mod_cast q.ne'
 have d:=Xc (λz:o=>‖z‖^(1/(k:Z))) (i x s);simp only[KI,norm_pow,NP (Yg _) (Yg _),NP (UB (Yg _) _) (Yg _)] at d;rw[<- GC,<- NQ (Yg _),mul_one_div_cancel r,Real.rpow_one] at d;simpa only[B5,<- KO,OE
  (HF (Zw.mpr e) _).ne'
  (HF (Zw.mpr m) _).ne'] using d
end
section
open Filter Function Metric Polynomial Set MeasureTheory
open scoped Topology BigOperators
lemma Qu{E:Type*}[BV E][HE Z E][HB Z E][TP E][JD E][QE E]{μ:Measure E}[μ.IsAddHaarMeasure]{p:Z}(f: -(BU Z E:Z)<p)(x:E)(r:Z):IntegrableOn (λy=>‖y-x‖^p) (ball x r) μ:=by
 have c:=(MP (R:=Z) (M:=E));have a:IntegrableOn (λy:E=>‖y‖^p) (ball (0:E) r) μ:=by
  apply integrableOn_ball_of_norm_le_rpow c (C:=1) (α:= -p) (by linarith);·exact .of_forall λy=>by simp[II (GX (Yg y) p)]
  ·exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
 let e:E ≃ₜ E:=KS (-x);have d:=measurePreserving_add_right μ (-x);have b:e ⁻¹' ball 0 r=ball x r:=by ext y;simp[e,ZB]
 simp only[ZB];rw[<- b];exact (d.integrableOn_comp_preimage e.measurableEmbedding).mpr a
lemma Mg{E:Type*}[BV E][HE Z E][HB Z E][TP E][JD E][QE E]{μ:Measure E}[μ.IsAddHaarMeasure]{p R:Z}(i:p< -(BU Z E:Z))(c:0<R):IntegrableOn (λy:E=>‖y‖^p) (ZL 0 R)ᶜ μ:=by
 let f:=(Ioi R).indicator (λy:Z=>y^p);rw[<- WA KP.measurableSet.compl];have e:(ZL (0:E) R)ᶜ.indicator (λy:E=>‖y‖^p)=f∘norm:=by funext y;simp[f,indicator]
 rw[e];change Integrable (λx:E=>f ‖x‖) μ;rw[integrable_fun_norm_addHaar μ];let d:=BU Z E;have h:1<=d:=MP (R:=Z) (M:=E);have b:Integrable ((Ioi R).indicator (λt:Z=>t^((d:Z)-1+p))):=(WA XR).mpr (integrableOn_Ioi_rpow_of_lt (by linarith) c);refine b.integrableOn.congr_fun (λt g=> ?_) XR;by_cases a:R<t;·simp only[f,NS (show t∈Ioi R from a),EC];rw[<- GC,<- Real.rpow_add (mem_Ioi.mp g)];congr 1;norm_cast
 ·simp[f,indicator_of_notMem (show t∉Ioi R from a)]
lemma O2{P:o[X]}(g:P≠0):∃ C>0,∃ R>0,∀ z:o,R<‖z‖->C*‖z‖^P.natDegree<=‖P.eval z‖:=by
 have f:=P.roots.toFinset.finite_toSet
  |>.subset λz d=>BA.mpr d
 have ⟨R,p,j⟩:=f.isBounded.exists_pos_norm_lt;have n:=Zw.mpr (Zl.mpr g);refine ⟨‖P.leadingCoeff‖/2^P.natDegree,by positivity,2*R,by positivity,λz d=> ?_⟩;have e (a:o) (k:a∈P.roots):‖z‖/2<=‖z-a‖:=by linarith[j a k,TJ a z,NK a z]
 have i (s:Multiset o) (c:∀ a∈s,a∈P.roots):(‖z‖/2)^s.card<=‖(s.map (z- ·)).prod‖:=by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons a s m=>
   rw[Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,KI,pow_succ']
   exact XT (e a (c _ (Multiset.mem_cons_self _ _)))
    (m λb l=>c _ (Multiset.mem_cons_of_mem l)) (by positivity) (Yg _)
 rw[show ‖P.leadingCoeff‖/2^P.natDegree*‖z‖^P.natDegree=‖P.leadingCoeff‖*(‖z‖/2)^P.natDegree by rw[div_pow];ring];rw[(AZ P).eval_eq_prod_roots,KI,(AZ P).natDegree_eq_card_roots];exact X4 (i P.roots λ_ h=>h) (Yg _)
lemma Qv{E:Type*}[BV E][HE Z E][HB Z E][TP E][JD E][QE E]{μ:Measure E}[μ.IsAddHaarMeasure](i:E →ₗᵢ[Z] o){P:o[X]}(g:P≠0){p:Z}(k:p<0)(v:∀ x:E,-(BU Z E:Z)<(P.rootMultiplicity (i x):Z)*p)(u:(P.natDegree:Z)*p< -(BU Z E:Z)):Integrable (λx=>‖P.eval (i x)‖^p) μ:=by
 let b (x:E):=‖P.eval (i x)‖^p;have l:XI b:=((P.continuous.comp i.continuous).norm.measurable.pow_const _);have n:LocallyIntegrable b μ:=by
  intro x;let m:=P.rootMultiplicity (i x);have ⟨Q,w,z⟩:=P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd g (i x);have A:=λh=>z (GA.mpr h);let C:=‖Q.eval (i x)‖/2;have d:0<C:=by positivity
  have q:=(isOpen_lt Yk (Q.continuous.comp i.continuous).norm).mem_nhds
    (VP (Zw.mpr A))
  have ⟨R,a,c⟩:=SI.mp q;refine ⟨ball x R,JY _ a,?_⟩;have e:=(Qu (μ:=μ) (v x) x R).const_mul (C^p);refine e.mono' l.aestronglyMeasurable.restrict ?_;filter_upwards[UM measurableSet_ball] with y F;have t:‖P.eval (i y)‖=‖y-x‖^m*‖Q.eval (i y)‖:=by rw[w,EL,WP,ND,SK,IJ,KI,norm_pow,<- SA,i.norm_map]
  rw[HS (GX (Yg _) _),t,NP (UB (Yg _) _) (Yg _),<- GC,← NQ (Yg _),Z3];exact AD (QB d (c F).le k.le)
   (GX (Yg _) _)
 have ⟨C,d,R,a,c⟩:=O2 g;have B:IntegrableOn b (ZL 0 R)ᶜ μ:=by
  have e:=(Mg (μ:=μ) u a).const_mul (C^p);refine e.mono' l.aestronglyMeasurable.restrict ?_;filter_upwards[UM KP.measurableSet.compl] with x D;have j:R<‖x‖:=by simpa using D
  have f:=c (i x) (by simpa using j);rw[i.norm_map] at f;have G:=a.trans j;have r:0<C*‖x‖^P.natDegree:=by positivity
  calc
   ‖b x‖=‖P.eval (i x)‖^p:=HS (GX (Yg _) _)
   _<=(C*‖x‖^P.natDegree)^p:=QB r f k.le
   _=_:=by rw[NP d.le (UB (Yg _) _),<- GC,← NQ (Yg _)]
 have s:=(n.integrableOn_isCompact (AE (0:E) R)).union B;rwa[union_compl_self,integrableOn_univ] at s
lemma Hy{E:Type*}[BV E][HE Z E][HB Z E][TP E][JD E][QE E]{μ:Measure E}[μ.IsAddHaarMeasure](i:E →ₗᵢ[Z] o){k:O}{ν:W o->O}(f:0<k)(c:∀ z,0<ν z)(b:∀ z,ν z ∣ k)(a:{z | ν z≠1}.Finite)(n:Ai ν=0):Integrable (λx=>(B5 k ν a (i x))^BU Z E) μ:=by
 let d:=BU Z E;let A:=A4 k ν a;have g:0<(k:Z):=by exact_mod_cast f
 have s:=MP (R:=Z) (M:=E);have e:0<(d:Z):=by exact_mod_cast s
 have l:k<A.natDegree:=by have m:=I7 c b a n (k:=k);have t:=Nat.div_pos (Nat.le_of_dvd f (b W9)) (c W9);change A.natDegree+(k-k/ν W9)=2*k at m;omega
 have r (x:E): -(d:Z)<(A.rootMultiplicity (i x):Z)*(-(d:Z)/k):=by
  have h:(A.rootMultiplicity (i x):Z)<k:=by exact_mod_cast Km f c b a (i x)
  rw[<- mul_div_assoc,lt_div_iff₀ g,Z3 (-(d:Z))];exact UW h (WW.mpr e)
 have j:(A.natDegree:Z)*(-(d:Z)/k)< -(d:Z):=by
  have h:(k:Z)<A.natDegree:=by exact_mod_cast l
  rw[<- mul_div_assoc,div_lt_iff₀ g];exact (UW h (WW.mpr e)) |>.trans_eq (Z3 _ _)
 have q:=Qv i (C8 k ν a)
  (μ:=μ) (p:= -(d:Z)/k) (div_neg_of_neg_of_pos (WW.mpr e) g) r j
 convert q using 1;funext x;change ((‖A.eval (i x)‖^(1/(k:Z)))⁻¹)^d=‖A.eval (i x)‖^(-(d:Z)/k);rw[<- Real.rpow_neg (Yg _),<- GC,<- NQ (Yg _)];congr 1;ring
end
open Filter Function Set MeasureTheory TopologicalSpace
open scoped Topology ENNReal BigOperators
lemma Ol{E:Type*}[BV E][HE Z E][HB Z E][JD E][QE E]{μ:Measure E}[μ.IsAddHaarMeasure]{f:E->E}{X Y:Set E}(T:PF X)(V:PF Y)(R:MapsTo f X Y){n:O}(r:∀ y∈Y,(X∩f ⁻¹' {y}).ncard=n)(N:∀ y∈Y,(X∩f ⁻¹' {y}).Finite)(Q:∀ x∈X,∃ U,X1 U/\x∈U/\InjOn f U){L:E->E →L[Z] E}(P:∀ x∈X,HasFDerivAt f (L x) x)(w:E->ℝ≥0∞)(H:XI w):∫⁻ x in X,DL |(L x).det| * w (f x) ∂μ=(n:ℝ≥0∞)*∫⁻ y in Y,w y ∂μ:=by
 rcases X.eq_empty_or_nonempty with rfl | q
 ·by_cases h:Y= ∅;·simp[h]
  ·have ⟨y,e⟩:=nonempty_iff_ne_empty.mpr h;have hn:=r y e;simp_all
 let:=q.to_subtype;choose U G hm hi using λx:X=>Q x x.2;have ⟨u,hu⟩:=eq_open_union_nat U G;have M:X⊆ ⋃ k,U (u k):=by rw[hu];exact λx c=>KG.mpr ⟨⟨x,c⟩,hm ⟨x,c⟩⟩
 let A (k:O):=X∩U (u k);let D:=disjointed A;have z: ⋃ k,D k=X:=by rw[iUnion_disjointed];simpa[inter_iUnion] using inter_eq_left.mpr M
 have p (k:O):D k⊆X:=(disjointed_le _ _).trans EB;have l:=MeasurableSet.disjointed (λk=>T.inter (G (u k)).measurableSet);have m (k:O):InjOn f (D k):=(hi (u k)).mono ((disjointed_le _ _).trans Yv);have t (k:O) (x:E) (c:x∈D k):HasFDerivWithinAt f (L x) (D k) x:=(P x (p k c)).hasFDerivWithinAt;have o (k:O):PF (f '' D k):=measurable_image_of_fderivWithin (l k) (t k) (m k);have K (y:E) (e:y∈Y):(∑' k,(f '' D k).indicator w y)=(n:ℝ≥0∞)*w y:=by
  let B:={k | y∈f '' D k};let I:=X∩f ⁻¹' {y};have a0 (k:B):∃ x,x∈D k/\f x=y:=k.2;choose v d C using a0;let g (k:B):I:=⟨v k,p k (d k),C k⟩;have F:Bijective g:=by
   constructor
   ·intro i j b0;by_contra q;have c0:v i=v j:=Xc X8 b0;exact (EQ.mp (WN A (λh=>q (Xl h))))
     (d i) (c0▸d j)
   ·intro x;have ⟨k,b⟩:=KG.mp (show (x:E)∈ ⋃ k,D k from z.symm▸x.2.1);let i:B:=⟨k,⟨x,b,x.2.2⟩⟩;exact ⟨i,Xl (m k (d i) b ((C i).trans (show f x=y from x.2.2).symm))⟩
  let:=(N y e).to_subtype;let:ER B:=MH g F.1;have a:B.Finite:=XZ _;have J:B.ncard=n:=(Nat.card_congr (CZ g F)).trans (r y e);have W (k:O) (b:k∉a.toFinset):(f '' D k).indicator w y=0:=indicator_of_notMem (show y∉f '' D k from λh=>b (a.mem_toFinset.mpr h)) _;have S (k:O) (b:k∈a.toFinset):(f '' D k).indicator w y=w y:=NS (show y∈f '' D k from a.mem_toFinset.mp b) _;rw[tsum_eq_sum (s:=a.toFinset) W];rw[BJ rfl S,UH,nsmul_eq_mul,← BM _ a,J]
 calc
  _=∑' k,∫⁻ x in D k,DL |(L x).det| * w (f x) ∂μ:=by rw[<- z,lintegral_iUnion l (WN A)]
  _=∑' k,∫⁻ y in f '' D k,w y ∂μ:=XX λk↦
   (lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (l k) (t k) (m k) w).symm
  _=∫⁻ y in Y,∑' k,(f '' D k).indicator w y ∂μ:=by
   rw[lintegral_tsum];·apply XX;intro k;rw[lintegral_indicator (o k),Measure.restrict_restrict (o k),inter_eq_left.mpr (TD.mpr λx c=>R (p k c))]
   ·exact λk=>(H.indicator (o k)).aemeasurable
  _=_:=by rw[setLIntegral_congr_fun V K,YL _ H]
section
open Polynomial
def Qf(A:o[X]):Set (W o):=W7 '' {z | A.IsRoot z}
lemma Ju{A:o[X]}(a:A≠0):(Qf A).Finite:=by apply Finite.image _;exact A.roots.toFinset.finite_toSet.subset λz b=>BA.mpr ((mem_roots a).mpr b)
def Co(g:H o)(A:o[X]):Set (W o):=
 {W9,Aa g W9,W7 0}∪Qf A∪ Aa g '' Qf A∪Aa g '' {z | Ac g z≠1}
lemma Gu{g:H o}(b:0<Ae g){A:o[X]}(a:A≠0):(Co g A).Finite:=((((DF _).insert _).insert _).union (Ju a) |>.union
  ((Ju a).image _)).union ((Bi b).image _)
lemma Hb{g:H o}{A:o[X]}{x:o}(hx:Aa g (W7 x)∉Co g A):g.denom.eval x≠0/\A.eval x≠0/\A.eval (A1 g x)≠0∧ Ac g (W7 x)=1:=by
 have b:g.denom.eval x≠0:=by intro h;apply hx;rw[(Bq g x W9).mp h];exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
 have c:Aa g (W7 x)=W7 (A1 g x):=Zg b;refine ⟨b,λa=>hx (Or.inl (Or.inr ⟨_,⟨x,a,rfl⟩,rfl⟩)),?_,?_⟩;·intro a;exact hx (Or.inl (Or.inl (Or.inr ⟨_,a,c.symm⟩)))
 ·by_contra h;exact hx (Or.inr ⟨_,h,rfl⟩)
lemma Gy{P:o[X]}(a:P.map (t o)=P)(x:Z):t o (P.eval (x:o))=P.eval (x:o):=by rw[<- Z8,a,AQ]
lemma Hz{g:H o}(c:A0 g=g)(x:Z):((A1 g x).re:o)=A1 g x:=by have ⟨a,b⟩:=Fx c;apply DN.mp;change t o (g.num.eval (x:o)/g.denom.eval (x:o))=g.num.eval _/g.denom.eval _;rw[NT,Gy a,Gy b]
lemma Uy{g:H o}(e:A0 g=g){x:Z}(d:g.denom.eval (x:o)≠0):‖DJ (A1 g) (x:o)‖= |(DJ (A1 g) (x:o)).re| :=by
 have ⟨c,a⟩:=Fx e;have f:(Ct g).map (t o)=Ct g:=by simp only[Ct,LL,LK,<- Polynomial.derivative_map,c,a]
 rw[(D5 d).deriv];have b:t o ((Ct g).eval (x:o)/(g.denom.eval (x:o))^2)=(Ct g).eval (x:o)/(g.denom.eval (x:o))^2:=by rw[NT,QN,Gy f,Gy a]
 exact (Xc norm (DN.mp b).symm).trans (by rw[IE,DV])
lemma G9(x:Z):W7 (x:o)∈Au:=by change W7 (t o (x:o))=_;rw[AQ]
lemma R7(k:O)(ν:W o->O)(a:{z | ν z≠1}.Finite)(x:o):0<=B5 k ν a x:=by
 exact XP.mpr (GX (Yg _) _)
lemma Nt{k:O}{ν:W o->O}{a:{z | ν z≠1}.Finite}{x:o}(h:(A4 k ν a).eval x≠0):0<B5 k ν a x:=inv_pos.mpr (HF (Zw.mpr h) _)
lemma Kc{g:Xe o}(w:0<Ae g)(i:A0 g=g)(s:BijOn (Aa g) Au Au){k:O}{ν:W o->O}(S:0<k)(M:∀ z,0<ν z)(I:∀ z,ν z ∣ k)(d:{z | ν z≠1}.Finite)(K:Ai ν=0){a:Z}(P:∀ x,g.denom.eval x≠0->(A4 k ν d).eval x≠0→(A4 k ν d).eval (A1 g x)≠0→‖DJ (A1 g) x‖*B5 k ν d (A1 g x)= a*B5 k ν d x):a=1:=by
 let A:=A4 k ν d;let F:=Aa g;let j (x:Z):=W7 (x:o);let B:=Co g A;let X:=(F∘j ⁻¹' B)ᶜ;let Y:=(j ⁻¹' B)ᶜ;let f (x:Z):=(A1 g x).re;let c (x:Z):=B5 k ν d (x:o);have e:Injective j:=Xh.comp EZ;have q:=Gu w (C8 k ν d);have r:((F∘j) ⁻¹' B).Finite:=by rw[preimage_comp];exact (q.preimage' (λy _=>A2 g.isCoprime_num_denom w y)).preimage e.injOn
 have E:(j ⁻¹' B).Finite:=q.preimage e.injOn;have u:PF X:=r.measurableSet.compl;have l (x:Z) (b:x∈X):=Hb (A:=A) (x:=(x:o)) b;have h (x:Z) (b:x∈X):F (j x)=j (f x):=(Zg (l x b).1:F (j x)=W7 (A1 g x)).trans
   (Xc W7 (Hz i x).symm)
 have v:BijOn f X Y:=by
  refine ⟨λx b=> ?_,λx b z n R=> ?_,λy C=> ?_⟩;·change j (f x)∉B;rw[<- h x b];exact b
  ·exact e (s.injOn (G9 x) (G9 z)
    ((h x b).trans ((Xc j R).trans (h z n).symm)))
  ·have ⟨z,n,p⟩:=s.surjOn (G9 y);cases z with
   | infty=>
    have m:j y∈B:=by change W7 (y:o)∈B;rw[<- p];exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
    exact (C m).elim
   | coe z=>
    have T:Xa o z=z:=Xh n
    obtain ⟨x,rfl⟩:=Complex.conj_eq_iff_real.mp T
    have b:x∈X:=by intro m;apply C;change W7 (y:o)∈B;rw[<- p];exact m
    exact ⟨x,b,e ((h x b).symm.trans p)⟩
 have G (x:Z) (b:x∈X):IR f (DJ (A1 g) (x:o)).re x:=((D5 (l x b).1).differentiableAt.hasDerivAt).real_of_complex;have J (x:Z) (b:x∈X): |(DJ (A1 g) (x:o)).re| * c (f x)=a*c x:=by have H:=l x b;rw[<- Uy i H.1];change ‖DJ (A1 g) (x:o)‖*B5 k ν d ((f x:Z):o)=_;rw[show ((f x:Z):o)=A1 g x from Hz i x];exact P _ H.1 H.2.1 H.2.2.1
 have t:∫ x,c x=a*∫ x,c x:=by
  calc
   ∫ x,c x=∫ x in f '' X,c x:=by rw[v.image_eq,E.countable.measure_restrict_compl volume]
   _=∫ x in X,|(DJ (A1 g) (x:o)).re| * c (f x):=by
    exact integral_image_eq_integral_abs_deriv_smul u (λx b=>(G x b).hasDerivWithinAt)
     v.injOn c
   _=∫ x in X,a*c x:=setIntegral_congr_fun u J
   _=a*∫ x,c x:=by rw[r.countable.measure_restrict_compl volume,integral_const_mul]
 have L:Integrable c:=by
  simpa using Hy
   (μ:=(volume:Measure Z)) Complex.ofRealLI S M I d K
 have U:0<∫ x,c x:=by
  apply (integral_pos_iff_support_of_nonneg (λx=>R7 _ _ _ _) L).mpr;have N:{x:Z | A.eval (x:o)=0}.Finite:=((Ju (C8 k ν d)).preimage e.injOn).subset
    λx b=>⟨(x:o),b,rfl⟩
  have Q:({x:Z | A.eval (x:o)=0}ᶜ : Set Z)⊆support c:=λ_ b↦
   (Nt b).ne'
  have t:(volume:Measure Z) {x:Z | A.eval (x:o)=0}ᶜ = (volume:Measure Z) univ:=by rw[<- Measure.restrict_apply_univ,N.countable.measure_restrict_compl volume]
  have D:0<(volume:Measure Z) univ:=by simp
  exact D.trans_le (t▸measure_mono Q)
 nlinarith
open Topology Ad
lemma Ur(g:H o)(A:o[X]):W9∈Co g A:=Or.inl (Or.inl (Or.inl (Or.inl rfl)))
lemma Sm(g:H o)(A:o[X]):Aa g W9∈Co g A:=Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
lemma U2(g:H o)(A:o[X]):W7 0∈Co g A:=Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
lemma P0{g:H o}(b:0<Ae g){z:o}(a:g.denom.eval z≠0)(f:Ac g (W7 z)=1):DJ (A1 g) z≠0:=by
 have d:=E6 b z;have c:(Ct g).eval z≠0:=by intro h;have e:=(JT (Do b)).mpr h;omega
 rw[(D5 a).deriv];exact JK c (Ye _ a)
def Hi(d:o):o →L[Z] o:=((1:o →L[o] o).smulRight d).restrictScalars Z
lemma Sf(d:o):(Hi d).det=‖d‖^2:=by
 have h:(Hi d:o →ₗ[Z] o)=Algebra.lmul Z o d:=by ext z;exact Z3 _ _
 change LinearMap.det (Hi d:o →ₗ[Z] o)=_;rw[h,<- Algebra.norm_apply,Algebra.norm_complex_apply,AX]
lemma Kr{g:Xe o}(j:0<Ae g){k:O}{ν:W8 o->O}(hk:0<k)(d0:∀ z,0<ν z)(Q:∀ z,ν z ∣ k)(d:{z | ν z≠1}.Finite)(S:Ai ν=0){a:Z}(f0:∀ x,g.denom.eval x≠0->(A4 k ν d).eval x≠0→(A4 k ν d).eval (A1 g x)≠0→‖DJ (A1 g) x‖*B5 k ν d (A1 g x)= a*B5 k ν d x):a^2=Ae g:=by
 let A:=A4 k ν d;let F:=Aa g;let B:=Co g A;let f:=A1 g;let t:=B5 k ν d;let Y:=(W7 ⁻¹' B)ᶜ;let X:=f ⁻¹' Y;let L (x:o):=Hi (DJ f x);let w (x:o):=DL (t x^2);have m:=C8 k ν d;have u:=Gu j m;have s:=u.preimage Xh.injOn;have E:=s.isClosed.isOpen_compl;have hf:=g.num.continuous.measurable.div g.denom.continuous.measurable;have q (x:o):x∈X↔F (W7 x)∉B:=by
  change W7 (A1 g x)∉B↔Aa g (W7 x)∉B;by_cases r:g.denom.eval x=0;·rw[show A1 g x=0 by simp[A1,r],(Bq g x W9).mp r];simp only[not_iff_not];exact iff_of_true (U2 g A) (Ur g A)
  ·rw[show Aa g (W7 x)=W7 (A1 g x) from Zg r]
 have j0:Xᶜ.Finite:=by
  have i0:Xᶜ = W7 ⁻¹' (F ⁻¹' B):=by ext x;simp[q x]
  rw[i0];exact (u.preimage' (λy _=>A2 g.isCoprime_num_denom j y)).preimage
   Xh.injOn
 have i (x:o) (b:x∈X):=Hb (A:=A) (q x |>.mp b);have hL (x:o) (b:x∈X):HasFDerivAt f (L x) x:=((D5 (i x b).1).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars Z;have D:=hf E.measurableSet;have p:XI w:=by unfold w t B5;fun_prop
 have e0 (y:o) (c:y∈Y):∀ z,z∈F ⁻¹' {W7 y}->Ac g z=1:=by intro z l;by_contra h;exact c (Or.inr ⟨z,h,l⟩)
 have C (y:o) (c:y∈Y):X∩f ⁻¹' {y}=W7 ⁻¹' (F ⁻¹' {W7 y}):=by
  ext x;constructor;·rintro ⟨b,rfl⟩;exact Zg (i x b).1
  ·intro b;have G:=(q x).mpr (b.symm▸c);exact ⟨G,Xh ((Zg (i x G).1).symm.trans b)⟩
 have H (y:o) (c:y∈Y):W7 '' (X∩f ⁻¹' {y})=F ⁻¹' {W7 y}:=by
  rw[C y c];refine image_preimage_eq_of_subset λz l=> ?_;cases z with
  | infty=>
   exact (c (show W7 y∈B from l▸Sm g A)).elim
  | coe a=>exact ⟨a,rfl⟩
 have P (y:o) (c:y∈Y):(X∩f ⁻¹' {y}).ncard=Ae g:=by rw[<- ncard_image_of_injective _ Xh,H y c];exact Jo j _ (e0 y c)
 have V (y:o) (c:y∈Y):(X∩f ⁻¹' {y}).Finite:=by rw[C y c];exact (A2 g.isCoprime_num_denom j _).preimage Xh.injOn
 have c0 (x:o) (b:x∈X):∃ U,X1 U/\x∈U/\InjOn f U:=by
  have n:=i x b;have m:=(g.num.differentiable.analyticAt x).div (g.denom.differentiable.analyticAt x) n.1;have v:=m.hasStrictDerivAt.hasStrictFDerivAt_equiv
   (P0 j n.1 n.2.2.2)
  let e:=v.toOpenPartialHomeomorph f;exact ⟨e.source,e.open_source,v.mem_toOpenPartialHomeomorph_source,e.injOn⟩
 have b0:=Ol (μ:=(volume:Measure o)) D E.measurableSet
  (show MapsTo f X Y from λ_ h=>h) P V c0 hL w p
 have R (x:o) (b:x∈X):DL |(L x).det| * w (f x)=DL (a^2)*w x:=by have h:=i x b;rw[show (L x).det=‖DJ f x‖^2 from Sf _,II (JP _)];rw[<- SH (JP _),<- JO,f0 x h.1 h.2.1 h.2.2.1,JO,SH (JP _)]
 have I:(volume:Measure o).restrict X=volume:=by simpa using j0.countable.measure_restrict_compl volume
 have W:Integrable (λx=>t x^2):=by
  simpa using Hy
   (μ:=(volume:Measure o)) (LinearIsometry.id:o →ₗᵢ[Z] o) hk d0 Q d S
 have M:=W.lintegral_lt_top;have a0:0<∫⁻ x,w x:=by
  apply (lintegral_pos_iff_support p).mpr;have g0:Y⊆support w:=by intro x b l;have T:=λh=>b (Or.inl (Or.inl (Or.inr ⟨x,h,rfl⟩)));exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (Nt T))).ne' l
  have J:(volume:Measure o) Y=(volume:Measure o) univ:=by rw[<- Measure.restrict_apply_univ,s.countable.measure_restrict_compl volume]
  have K:0<(volume:Measure o) univ:=by simp
  exact K.trans_le (J▸measure_mono g0)
 have h0:DL (a^2)*(∫⁻ x,w x)=(Ae g:ℝ≥0∞)*(∫⁻ x,w x):=by
  calc
   _=∫⁻ x in X,DL (a^2)*w x:=by rw[I,YL _ p]
   _=∫⁻ x in X,DL |(L x).det| * w (f x):=lintegral_congr_ae ((UM D).mono λx b=>(R x b).symm)
   _=_:=by rwa[s.countable.measure_restrict_compl volume] at b0
 have N:=ENNReal.mul_left_inj a0.ne' M.ne |>.mp h0;simpa[ENNReal.toReal_ofReal (JP _)] using Xc ENNReal.toReal N
lemma Gg{g:H o}(j:2<=Ae g)(s:A0 g=g)(n:BijOn (Aa g) Au Au){ν:W o->O}(c:∀ z,0<ν z)(b:{z | ν z≠1}.Finite)(q:Ak g ν=ν):0<Ai ν:=by
 have f:0<Ae g:=by omega
 have ⟨r,p⟩:=Gr j c b q;refine BL r λd=> ?_;have ⟨k,h,e⟩:=Lt c b;have ⟨a,_,i⟩:=N7 f h c e b d.symm
  (p d.symm)
 have l:=Kc f s n h c e b d.symm i;have m:=Kr f h c e b d.symm i;have t:(2:Z)<=Ae g:=by exact_mod_cast j
 rw[l] at m;linarith
lemma Ku{u:H o}(a:0<Ae u)(y:W o):Bp u a y=1↔∀ x,Aa u x=y->Ac u x=1:=by rw[<- Nat.dvd_one,Dm];exact forall_congr' λx=>imp_congr_right λ_=>Nat.dvd_one
lemma K7{u:H o}(a:0<Ae u)(y:W o):0<(Aa u ⁻¹' {y}).ncard:=by have ⟨x,b⟩:=La u.isCoprime_num_denom a y;exact (ncard_pos (A2 u.isCoprime_num_denom a y)).mpr ⟨x,b⟩
lemma Ox{u:H o}(a:0<Ae u)(y:W o):(∑ x∈(A2 u.isCoprime_num_denom a y).toFinset,(Ac u x-1))= Ae u-(Aa u ⁻¹' {y}).ncard:=by
 let s:=A2 u.isCoprime_num_denom a y;have b:=Cz a y;rw[<- finsum_mem_def,AU _ s] at b;have c (x:W o) (_:x∈s.toFinset):1<=Ac u x:=Aw a x;rw[Finset.sum_tsub_distrib _ c,b,BM _ s];simp
lemma Fn{u:H o}(c:0<Ae u)(B:Finset (W o))(h:∀ x,Ac u x≠1->Aa u x∈B):(∑ y∈B,(Ae u-(Aa u ⁻¹' {y}).ncard))=2*Ae u-2:=by
 classical
 let F:=Aa u;let D (x:W o):=Ac u x-1;have a:=B.finite_toSet.preimage' (λy _=>A2 u.isCoprime_num_denom c y);have j:support D⊆(↑a.toFinset:Set (W o)):=λx d=>a.mem_toFinset.mpr (h x (λb=>d (by simp[D,b])));have e:=F5 c;rw[X3 _ j,<- NM (g:=F)
  (λx d=>a.mem_toFinset.mp d) D] at e
 rw[<- e];refine BJ rfl λy k=> ?_;have f:=A2 u.isCoprime_num_denom c y;have i:a.toFinset.filter (λx=>F x=y)=f.toFinset:=by ext x;rw[TM,a.mem_toFinset,f.mem_toFinset];change (F x∈B/\F x=y)↔F x=y;exact ⟨And.right,λb=>⟨b.symm▸k,b⟩⟩
 rw[i];exact (Ox c y).symm
lemma M5{u:H o}(l:2<=Ae u):2<={y | Bp u (by omega) y≠1}.ncard:=by
 let d:=Ae u;have b:0<d:=by omega
 have a:=El b;have c (x:W o) (j:Ac u x≠1):Aa u x∈a.toFinset:=a.mem_toFinset.mpr (λh=>j ((Ku b _).mp h x rfl));have f:=Fn b a.toFinset c;have e:(∑ y∈a.toFinset,(d-(Aa u ⁻¹' {y}).ncard))<=a.toFinset.card*(d-1):=by
  simpa using (IQ (s:=a.toFinset) λy _↦
   Nat.sub_le_sub_left (K7 b y) d)
 by_contra! i;rw[BM _ a] at i;have g:a.toFinset.card<=1:=by omega
 have k:=Nat.mul_le_mul_right (d-1) g;rw[f] at e;omega
lemma Fe{u:H o}(a:0<Ae u){y x:W o}(h:Aa u ⁻¹' {y}={x}):Bp u a y=Ae u:=by
 have b:=Cz a y;rw[h,YA _ x (λz c=>by simp[c]),NS (DK x)] at b;apply Nat.dvd_antisymm;·apply (Dm a y _).mpr;intro z c;have e:=h▸(show z∈Aa u ⁻¹' {y} from c);rw[Y0.mp e,b]
 ·have d:x∈Aa u ⁻¹' {y}:=h.symm▸DK x;rw[<- b,<- show Aa u x=y from d];exact Ea a x
lemma Kq{u:H o}(c:0<Ae u){a b:W o}(j:a≠b)(h:{y | Bp u c y≠1}={a,b}):(∃ x,Aa u ⁻¹' {a}={x})/\(∃ x,Aa u ⁻¹' {b}={x})∧ Bp u c a=Ae u/\Bp u c b=Ae u:=by
 classical
 let B:Finset (W o):={a,b};have g (x:W o) (d:Ac u x≠1):Aa u x∈B:=by have e:Aa u x∈{y | Bp u c y≠1}:=λk=>d ((Ku c _).mp k x rfl);rw[h] at e;simpa[B] using e
 have i:=Fn c B g;have n:=K7 c a;have p:=K7 c b;have l:=Lz c a;have m:=Lz c b;simp[B,j] at i;have ⟨x,d⟩:=ncard_eq_one.mp (show (Aa u ⁻¹' {a}).ncard=1 by omega);have ⟨z,f⟩:=ncard_eq_one.mp (show (Aa u ⁻¹' {b}).ncard=1 by omega);exact ⟨⟨x,d⟩,⟨z,f⟩,Fe c d,Fe c f⟩
end
lemma Fl{u:Xe o}(i:0<Ae u)(x:W8 o)(z:∃ W∈𝓝 x,InjOn (Aa u) W):Ac u x=1:=by
 let U:=Aa u;let e:=Ah x;let k:=Ah (U x);let a:=e x;let F:=Ax U x;let n:=Ac u x;have Q:=Aw i x;by_contra R;have O:1<n:=by change n≠1 at R;omega
 have ⟨c,K,M,L,D⟩:=Bb
  (Bh i x) (A7 i x)
 have ⟨W,H,I⟩:=z;have p:=e.tendsto_symm (A9 x);have G:=(Ad.B2 u.isCoprime_num_denom i).continuousAt.tendsto.comp p;let V:={w | w∈e.target/\e.symm w∈W/\U (e.symm w)∈k.source∧ F w=F a+c w^n};have hV:V∈𝓝 a:=by
  have E:=e.open_target.mem_nhds (e.map_source (A9 x));filter_upwards[E,p.eventually H,G.eventually (k.open_source.mem_nhds (A9 (U x))),D]
   with w j X S T
  exact ⟨j,X,S,T⟩
 have A:=M▸F7 K L;have m:=A▸UP hV;let f:=AR (2*VY*UD/n);have s:=OL n Q.ne';have Y:f≠1:=by simpa using s.pow_ne_one_of_pos_of_lt (l:=1) AW O
 have B:BW (λw:o=>f*w) (𝓝 0) (𝓝 0):=by have P:Xo (λw:o=>f*w):=Yk.mul AL;simpa using (P.continuousAt (x:=0)).tendsto
 have C:∀ᶠ w in 𝓝[≠] (0:o),w∈c '' V/\f*w∈c '' V/\w≠0:=by have t:∀ᶠ w in 𝓝[≠] (0:o),w∈c '' V:=ZC m;have v:∀ᶠ w in 𝓝[≠] (0:o),f*w∈c '' V:=ZC (B.eventually m);exact t.and (v.and X0)
 have ⟨w,⟨b,g,q⟩,⟨d,h,r⟩,j⟩:=C.exists;have y:F b=F d:=by rw[g.2.2.2,h.2.2.2,q,r,JO,s.pow_eq_one,AV]
 have N:=I g.2.1 h.2.1 (k.injOn g.2.2.1 h.2.2.1 y);have J:=e.symm.injOn g.1 h.1 N;apply Y;apply Z7 j;rw[AV,<- r,<- J,q]
section
open Polynomial
open scoped IntermediateField
def Be(u:H o)(a:0<Ae u)(ν:W o->O)(y:W o):O:=(A2 u.isCoprime_num_denom a y).toFinset.lcm
  (λx=>Ac u x*ν x)
lemma Df{u:H o}(a:0<Ae u)(ν:W o->O)(y:W o)(k:O):Be u a ν y ∣ k↔∀ x,Aa u x=y->Ac u x*ν x ∣ k:=by
 rw[Be,SR];exact forall_congr' λx↦
  imp_congr ((A2 u.isCoprime_num_denom a y).mem_toFinset) Iff.rfl
lemma Ib{u:H o}(a:0<Ae u){ν:W o->O}(b:∀ x,0<ν x)(y:W o):0<Be u a ν y:=Nat.pos_of_ne_zero (KB.mpr λx _↦
  (Nat.mul_pos (Aw a x) (b x)).ne')
lemma Hk{u:H o}(b:0<Ae u){ν:W o->O}(e:{x | ν x≠1}.Finite):{y | Be u b ν y≠1}.Finite:=by
 refine (((Bi b).union e).image
  (Aa u)).subset ?_
 intro y g;by_contra h;apply g;refine Nat.dvd_one.mp ((Df b ν y 1).mpr λx c=> ?_);have d:Ac u x=1:=by by_contra a;exact h ⟨x,Or.inl a,c⟩
 have f:ν x=1:=by by_contra a;exact h ⟨x,Or.inr a,c⟩
 simp[d,f]
lemma Eo{u:H o}(a:0<Ae u)(ν:W o->O)(x:W o):Be u a ν (Aa u x)= Ac u x*Ak u (Be u a ν) x:=by
 set c:=Be u a ν;have b:Ac u x ∣ c (Aa u x):=(AT (Ac u x) (ν x)).trans
   ((Df a ν _ _).mp GI x rfl)
 simp only[Ak,Nat.gcd_eq_right b];exact (Nat.mul_div_cancel' b).symm
lemma H3{u:H o}(a:0<Ae u)(ν:W o->O)(x:W o):ν x ∣ Ak u (Be u a ν) x:=by
 have h:=(Df a ν _ _).mp GI x rfl;rwa[Eo a ν x,Nat.mul_dvd_mul_iff_left (Aw a x)] at h
lemma Ov{g:H o}{ν:W o->O}(a:∀ x,0<ν x)(x:W o):0<Ak g ν x:=by
 exact Nat.div_pos (Nat.gcd_le_left _ (a _)) (Nat.gcd_pos_of_pos_left _ (a _))
lemma O8{g:H o}(b:0<Ae g){ν:W o->O}(a:{x | ν x≠1}.Finite):{x | Ak g ν x≠1}.Finite:=by
 refine (a.preimage' (λy _=>A2 g.isCoprime_num_denom b y)).subset ?_;intro x c h;exact c (by simp[Ak,show ν (Aa g x)=1 from h])
lemma No{u g f:H o}(d:0<Ae u)(c:0<Ae g)(b:0<Ae f)(h:Semiconj (Aa u) (Aa g) (Aa f))(ν:W o->O):Ak g (Ak u ν)= Ak u (Ak f ν):=by
 funext x;have a k:Ak g (Ak u ν) x ∣ k↔ Ak u (Ak f ν) x ∣ k:=by simp only[Bn d,Bn c,Bn b,h x,<- Y8,Dl d c b h x]
 exact Nat.dvd_antisymm ((a _).mpr GI) ((a _).mp GI)
lemma Ep{u g f:H o}(a:0<Ae u)(b:0<Ae g)(r:Ae f=Ae g)(n:o⟮u,g⟯ = ⊤)(h:Semiconj (Aa u) (Aa g) (Aa f)){ν:W o->O}(A:Ak g ν=ν):Ak f (Be u a ν)=Be u a ν:=by
 let U:=Aa u;let G:=Aa g;let F:=Aa f;have d:=r.symm▸b;have q (x:W o) (k:O):Ac u (G x)*ν (G x) ∣ Ac f (U x)*k↔ Ac u x*ν x ∣ k:=by
  have t (l:O):ν (G x) ∣ Ac g x*l↔ν x ∣ l:=by rw[<- Bn b,A]
  constructor;·intro e;have w:=(AT (Ac u (G x)) (ν (G x))).trans e;have p:=Nat.mul_dvd_mul_left (Ac u x) w;rw[Z3 (Ac u x) (Ac u (G x)),PR,← Y8,Dl a b d h x,Y8,Nat.mul_dvd_mul_iff_left (Aw a (G x))] at p;have v:=Fc a b d n h x;have ⟨l,i⟩:=v.dvd_of_dvd_mul_left p;rw[i,<- Y8,Dl a b d h x,Y8,Nat.mul_dvd_mul_iff_left (Aw a (G x))] at e;exact i▸Nat.mul_dvd_mul_left _ ((t l).mp e)
  ·intro e;have ⟨l,i⟩:=e;rw[i,Y8 (Ac u x),<- Y8 (Ac f (U x)),Dl a b d h x,Y8,Nat.mul_dvd_mul_iff_left (Aw a (G x))];exact (t _).mpr (AT _ _)
 funext y;have m k:Ak f (Be u a ν) y ∣ k↔ Be u a ν y ∣ k:=by
  rw[Bn d,Df,Df];constructor;·intro j x c;apply (q x k).mp;change U x=y at c;rw[c];exact j (G x) ((h x).trans (Xc F c))
  ·intro j z B;have ⟨x,c,s⟩:=F2 b r n h y z B.symm;change U x=y at c;change G x=z at s;simpa only[c,s] using (q x k).mpr (j x c)
 exact Nat.dvd_antisymm ((m _).mpr GI) ((m _).mp GI)
def Dx{u:H o}(b:0<Ae u)(ν:W o->O)(x:W o):O:=let a:=Ak u (Be u b ν)
 (a x).lcm (a (Ag x))
lemma Oo{u:H o}(a:0<Ae u)(ν:W o->O)(x:W o):Dx a ν (Ag x)=Dx a ν x:=by
 rw[Dx,Dx,By x,Nat.lcm_comm]
lemma T1{u:H o}(a:0<Ae u)(ν:W o->O)(x:W o):ν x ∣ Dx a ν x:=(H3 a ν x).trans (Nat.dvd_lcm_left _ _)
lemma Po{u:H o}(a:0<Ae u){ν:W o->O}(d:{x | ν x≠1}.Finite):{x | Dx a ν x≠1}.Finite:=by
 let b:=Ak u (Be u a ν);have c:=O8 a (Hk a d);refine (c.union (c.preimage By.injective.injOn)).subset ?_;intro x j;by_contra h;have ⟨e,g⟩:=not_or.mp h;have f:b x=1:=FJ.mp e;have i:b (Ag x)=1:=FJ.mp g;exact j (by change (b x).lcm (b (Ag x))=1;simp[f,i])
lemma Ni{X:Type*}{S:O->Set X}(a:PG S)(c:∀ n,(S n).Finite){k:O}(b:∀ n,(S n).ncard<=k):∃ N,(⋃ n,S n)=S N:=by
 obtain ⟨_,⟨N,rfl⟩,d⟩:=BddAbove.exists_isGreatest_of_nonempty
  (S:=range λn=>(S n).ncard) ⟨k,by rintro _ ⟨n,rfl⟩;exact b n⟩
  (VV _)
 refine ⟨N,GQ (iUnion_subset λn=> ?_) (subset_iUnion S N)⟩;have e:S N=S (max n N):=eq_of_subset_of_ncard_le (a (Zh _ _)) (d ⟨_,rfl⟩) (c _);exact (a (AM n N)).trans e.symm.subset
lemma Sk{X:Type*}{w:O->X->O}(l:PG w)(a:(⋃ n,{x | w n x≠1}).Finite)(g:∀ x,∃ k,∀ n,w n x<=k):∃ N,w (N+1)=w N:=by
 let S:= ⋃ n,{x | w n x≠1};choose B f using g;let b (n:O):=∑ x∈a.toFinset,w n x;have i:DW (range b):=by refine ⟨∑ x∈a.toFinset,B x,?_⟩;rintro _ ⟨n,rfl⟩;exact IQ (λx _=>f x n)
 obtain ⟨_,⟨N,rfl⟩,j⟩:=i.exists_isGreatest_of_nonempty (VV _);refine ⟨N,funext λx=> ?_⟩;by_cases e:x∈S
 ·have d (y:X):w N y<=w (N+1) y:=l (Nat.le_succ N) y;refine (OI.mp λm=> ?_).antisymm (d x);exact (Finset.sum_lt_sum (λy _=>d y) ⟨x,a.mem_toFinset.mpr e,m⟩).not_ge
   (j (show b (N+1)∈range b from Xq _))
 ·have c (n:O):w n x=1:=by by_contra h;exact e (KG.mpr ⟨n,h⟩)
  rw[c,c]
def Ic(w:O->W o->O):Set (W o):=
 {x | ¬ ∃ k,∀ n,w n x<=k}
lemma G7{g:H o}(a:0<Ae g){w:O->W o->O}(c:∀ n x,0<w n x)(b:∀ n,Ak g (w n)=w n):Aa g ⁻¹' Ic w⊆Ic w:=by
 intro x f;rintro ⟨k,e⟩;refine f ⟨Ac g x*k,λn=> ?_⟩;have d:=(Bn a (w n) x (w n x)).mp (by rw[b n]);exact (Nat.le_of_dvd (Nat.mul_pos (Aw a x) (c n x)) d).trans
  (Nat.mul_le_mul_left _ (e n))
lemma Ht{u g f:Xe o}(a:0<Ae u)(hg:2<=Ae g)(r:Ae f=Ae g)(z:o⟮u,g⟯ = ⊤)(h:Semiconj (Aa u) (Aa g) (Aa f))(J:A0 g=g)(S:BijOn (Aa g) Au Au)(Z:Surjective (Aa u)):(∃ ν μ:W8 o->O,(∀ x,0<ν x)/\(∀ y,0<μ y)∧{x | ν x≠1}.Finite/\{y | μ y≠1}.Finite∧ 0<Ai ν∧ Ak g ν=ν/\Ak f μ=μ∧(∀ x,ν (Ag x)=ν x)∧∀ x,μ (Aa u x)=ν x*Ac u x)∨∃ A B:Set (W8 o),A.Nonempty/\A.Finite/\B.Finite∧ Aa u ⁻¹' A=B/\Aa f ⁻¹' A⊆A∧ Aa g ⁻¹' B⊆B/\MapsTo Ag B B:=by
 let U:=Aa u;have d:0<Ae g:=by omega
 have M:0<Ae f:=r.symm▸d;let w (n:O):=(Dx a)^[n] (Ey u a);let v (n:O):=Be u a (w n);have c (n:O):w (n+1)=Dx a (w n):=iterate_succ_apply' _ _ _;have T (n:O) (x:W8 o):w n x ∣ w (n+1) x:=by rw[c];exact T1 a (w n) x
 have b (n:O):∀ x,0<w n x:=by
  induction n with
  | zero=>exact K8 a
  | succ n i=>
   intro x
   rw[c,Dx]
   exact Nat.lcm_pos (Ov (Ib a i) x)
    (Ov (Ib a i) (Ag x))
 have e (n:O):{x | w n x≠1}.Finite:=by
  induction n with
  | zero=>exact F4 a
  | succ n i=>rw[c];exact Po a i
 have q (n:O):Ak g (w n)=w n:=by
  induction n with
  | zero=>exact (Fm a d r z h).2
  | succ n i=>
   rw[c]
   apply R6 d J
   rw[No a d M h,Ep a d r z h i]
 have D (n:O):∀ x,0<v n x:=Ib a (b n);have F (n:O):Ak f (v n)=v n:=Ep a d r z h (q n);have I (n:O):0<Ai (w n):=Gg hg J S
   (b n) (e n) (q n)
 have C:PG w:=monotone_nat_of_le_succ λn x=>Nat.le_of_dvd (b (n+1) x) (T n x);have P:PG (λn=>{x | w n x≠1}):=by intro n m a0 x p W;exact p (DD ((C a0 x).trans_eq W) (b n x))
 have ⟨K,Y⟩:=Ni P e
  (λn=>(Gd (b n) (e n)).2 (I n))
 have E:(⋃ n,{x | w n x≠1}).Finite:=by rw[Y];exact e K
 by_cases H:∀ x,∃ k,∀ n,w n x<=k
 ·have ⟨N,V⟩:=Sk C E H;have t:=(c N).symm.trans V;refine Or.inl ⟨w N,v N,b N,D N,e N,Hk a (e N),I N,q N,F N,λx=> ?_,λx=> ?_⟩
  ·exact (X9 t (Ag x)).symm.trans
    ((Oo a (w N) x).trans (X9 t x))
  ·have j:=H3 a (w N) x;have R:Ak u (v N) x ∣ w N x:=by rw[<- t];exact Nat.dvd_lcm_left _ _
   change Be u a (w N) (U x)=_;rw[Eo a (w N) x];exact (Z3 _ _).trans (Xc (· * Ac u x) (Nat.dvd_antisymm R j))
 ·let A:=Ic v;let B:=Ic w;have s:U ⁻¹' A=B:=by
   ext x;change (¬ ∃ k,∀ n,v n (U x)<=k)↔(¬ ∃ k,∀ n,w n x<=k);apply not_congr;constructor;·rintro ⟨k,l⟩;refine ⟨k,λn=> ?_⟩;have j:=(Df a (w n) _ _).mp GI x rfl;exact (Nat.le_of_dvd (D n (U x)) ((FW _ _).trans j)).trans (l n)
   ·rintro ⟨k,l⟩;refine ⟨Ac u x*k,λn=> ?_⟩;change Be u a (w n) (U x)<=_;rw[Eo a (w n) x];apply Nat.mul_le_mul_left;have j:Ak u (v n) x ∣ w (n+1) x:=by rw[c];exact Nat.dvd_lcm_left _ _
    exact (Nat.le_of_dvd (b (n+1) x) j).trans (l (n+1))
  have G:B.Finite:=E.subset λx p=>by by_contra X;refine p ⟨1,λn=> ?_⟩;exact le_of_eq (FJ.mp λhn=>X (KG.mpr ⟨n,hn⟩))
  have Q:U '' B=A:=by rw[<- s,Z.image_preimage]
  obtain ⟨x,p⟩:B.Nonempty:=not_forall.mp H;have b0:x∈U ⁻¹' A:=s.symm▸p;refine Or.inr ⟨A,B,⟨U x,b0⟩,Q▸G.image U,G,s,G7 M D F,G7 d b q,?_⟩;intro y hy;rintro ⟨k,l⟩;refine hy ⟨k,λn=> ?_⟩;have L:=Oo a (w n) y;rw[<- c] at L;exact (C (Nat.le_succ n) y).trans (L▸l (n+1))
lemma Am{u:H o}(a:0<Ae u):Surjective (Aa u):=La u.isCoprime_num_denom a
lemma C1{u:H o}(b:0<Ae u){x y:W o}(h:Aa u ⁻¹' {y}={x}):Ac u x=Ae u:=by
 have a:=Cz b y;rw[h,YA _ x (λz c=>by simp[c]),NS (DK x)] at a;exact a
lemma Qy{g:H o}(w:2<=Ae g){B:Set (W o)}(b:B.Finite)(i:Aa g ⁻¹' B⊆B):BijOn (Aa g) B B∧(∀ x∈B,Ac g x=Ae g)/\B.ncard<=2:=by
 let G:=Aa g;have h:0<Ae g:=by omega
 have c:=(Am h).image_preimage B;have q:=(Xc ncard c.symm).le.trans (ncard_image_le (b.subset i));have r:=eq_of_subset_of_ncard_le i q b;rw[r] at c;have l:=injOn_of_ncard_image_eq (Xc ncard c) b;have k (x:W o) (a:x∈B):Ac g x=Ae g:=by apply C1 h;ext z;change (G z=G x)↔z=x;refine ⟨λd=>l (i (show G z∈B from ?_)) a d,Xc G⟩;rw[d];exact c▸DG G a
 refine ⟨⟨λx a=>c▸DG G a,l,λy u=> ?_⟩,k,?_⟩;·exact c.symm▸u
 ·let D:=Ae g;let e (x:W o):=Ac g x-1;have j:=Bi h;have t:=λx a↦
   j.mem_toFinset.mpr (by change Ac g x≠1;rw[k x (b.mem_toFinset.mp a)];omega)
  have n:=F5 h;rw[X3 e (s:=j.toFinset) (by intro x a;apply j.mem_toFinset.mpr;intro d;exact a (by simp[e,d]))] at n
  have m:=LI (f:=e) t (λ_ _ _=>Nat.zero_le _);have p:(∑ x∈b.toFinset,e x)=B.ncard*(D-1):=by
   calc
    _=∑ v∈b.toFinset,(D-1):=BJ rfl λx a=>by simp only[e,k x (b.mem_toFinset.mp a),D]
    _=_:=by simp only[UH,nsmul_eq_mul,Nat.cast_id,BM B b]
  rw[p,n,show 2*D-2=2*(D-1) by dsimp only[D];omega] at m;exact (Nat.mul_le_mul_right_iff (by dsimp only[D];omega:0<D-1)).mp m
lemma Fk{g:H o}(m:0<Ae g){a b:o}(l:Aa g (W7 a)=W7 b)(f:Ac g (W7 a)=Ae g):∃ c:o,c≠0/\Al g (W7 b)=C c*(X-C a)^Ae g:=by
 let p:=Al g (W7 b);let d:=Ae g;have j:p≠0:=Bg m _;change (Al g (Aa g (W7 a))).rootMultiplicity a=d at f;rw[l] at f;have ⟨q,e,_⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd j a;rw[f] at e;have k:q≠0:=by rintro rfl;simp at e;exact j e
 have h:=Dk g (W7 b);change p.natDegree<=d at h;rw[e,natDegree_mul (Ye _ (UL a)) k,(monic_X_sub_C a).natDegree_pow,natDegree_X_sub_C,HH] at h;have i:=GB (show q.natDegree=0 by omega);refine ⟨q.coeff 0,λn=>k (by rw[i,n,NU]),?_⟩;exact e.trans ((Z3 _ _).trans (Xc (· * (X-C a)^d) i))
lemma Uf{z a:o}(d:a.im≠0)(h:‖z-a‖=‖z-t o a‖):t o z=z:=by
 have b:=Xc (· ^ 2) h;simp only[HA,EK,LD,PE,OK,OJ] at b;have c:z.im*a.im=0:=by nlinarith only[b]
 have e:=(OV.mp c).resolve_right d;exact IZ (by simp) (by simp[e])
lemma Nj{g:Xe o}(Z:2<=Ae g)(Q:A0 g=g)(K:BijOn (Aa g) Au Au){a b:o}(r:a.im≠0)(w:Aa g (W7 a)=W7 b)(N:Aa g (W7 (Xa o a))= W7 (Xa o b))(H:Ac g (W7 a)=Ae g)(I:Ac g (W7 (Xa o a))=Ae g):XH:=by
 have f:0<Ae g:=by omega
 let d:=Ae g;let A:=Xa o a;let B:=Xa o b;have ⟨c,V,F⟩:=Fk f w H;have ⟨e,_,G⟩:=Fk f N I;have ⟨y,l,R,_,x,⟨Y,u⟩,v⟩:=Tb f Q K;let p:=g.num-C (y:o)*g.denom;change p.natDegree=d at l;have E:‖(y:o)-b‖=‖(y:o)-B‖:=by rw[<- SP ((y:o)-b),SA,AQ]
 have n (z:o) (i:p.IsRoot z):‖c‖*‖z-a‖^d=‖e‖*‖z-A‖^d:=by
  have T:g.num.eval z=(y:o)*g.denom.eval z:=by simpa[p,Y2] using i
  have m (t k q:o)
   (O:Al g (W7 q)=C k*(X-C t)^d):‖k‖*‖z-t‖^d=‖(y:o)-q‖*‖g.denom.eval z‖:=by
   have j:=Xc (λP:o[X]=>P.eval z) O;simp only[Al,ND,EL,IJ,WP,SK,T,<- sub_mul] at j;simpa using (Xc norm j).symm
  rw[m a c b F,m A e B G,E]
 have D:‖x-a‖=‖x-A‖:=by rw[<- SP (x-a),SA,u]
 have U:x≠a:=λh=>r (by have j:=Xc SN (show Xa o a=a from h▸u);simp at j;linarith);have M:‖c‖=‖e‖:=by have h:=n x Y;rw[<- D] at h;exact Z7 (Ye _ (BC.mpr (EY.mpr U))) h
 have J (z:o) (i:p.IsRoot z):Xa o z=z:=by
  have h:=n z i;rw[<- M] at h;apply Uf r;exact (pow_left_inj₀ (Yg _) (Yg _) f.ne').mp
   (KH (BC.mpr V) h)
 have W:p≠0:=λh=>by simpa[h] using l.trans_ne f.ne'
 have S:p.roots.toFinset⊆{x}:=by intro z i;rw[Finset.mem_singleton];have s:=(mem_roots W).mp (BA.mp i);exact v z ⟨s,J z s⟩
 have L:p.roots.toFinset.card<=1:=by simpa using Finset.card_le_card S
 rw[MQ (PH R),← (AZ p).natDegree_eq_card_roots,l] at L;omega
lemma Ks{g:H o}(p:2<=Ae g)(l:A0 g=g)(t:BijOn (Aa g) Au Au){B:Set (W o)}(k:B.Finite)(s:Aa g ⁻¹' B⊆B)(i:MapsTo Ag B B):B⊆Au:=by
 intro z c;by_contra d;have ⟨w,j,u⟩:=Qy p k s;have v:z≠Ag z:=λh=>d h.symm;have r:=eq_of_subset_of_ncard_le (insert_subset c (JU.mpr (i c)))
   (by simpa[ncard_pair v] using u) k
 cases z with
 | infty=>exact d rfl
 | coe a=>
  have x:a.im≠0:=λA=>d (by change W7 (Xa o a)=W7 a;congr 1;exact IZ (by simp) (by simp[A]))
  have e:=w.mapsTo c
  rw[<- r] at e
  have q:Aa g (W7 a)≠W9:=by intro h;rw[h] at e;simp at e
  have ⟨b,m⟩:=Yc.mp q
  have y:0<Ae g:=by omega
  have n:=Bm y.ne' (W7 a) (f:=g)
  rw[l,<- m] at n
  exact Nj p l t x m.symm n
   (j _ c) (j _ (i c))
lemma Gf{u g f:Xe o}(Q:2<=Ae u)(m:2<=Ae g)(K:Ae f=Ae g)(E:o⟮u,g⟯ = ⊤)(h:Semiconj (Aa u) (Aa g) (Aa f))(k:A0 g=g)(j:BijOn (Aa g) Au Au)(s:InjOn (Aa u) Au)(P:∀ x∈Au,Ac u x=1):∃ ν μ:W o->O,(∀ x,0<ν x)/\(∀ y,0<μ y)∧{x | ν x≠1}.Finite/\{y | μ y≠1}.Finite∧ 0<Ai ν/\0<Ai μ∧ Ak g ν=ν/\Ak f μ=μ∧(∀ x,ν (Ag x)=ν x)∧∀ x,μ (Aa u x)=ν x*Ac u x:=by
 have b:0<Ae u:=by omega
 have l:=Am b;rcases Ht b m K E h k j l with
  ⟨ν,μ,q,n,r,p,i,N,M,J,e⟩ |
  ⟨A,B,⟨y,R⟩,_,v,H,_,w,C⟩
 ·have D:=(Dy b q n r p
   (λx=>(e x).dvd)).2.mpr e
  have G:0<Ai μ:=by
   by_contra! F;rw[D] at i;exact (mul_nonpos_of_nonneg_of_nonpos (by positivity:(0:ℚ)<=Ae u)
    F).not_gt i
  exact ⟨ν,μ,q,n,r,p,i,G,N,M,J,e⟩
 ·exfalso;have t:=Ks m k j v w C;have ⟨x,c⟩:=l y;have d (z:W o) (a:Aa u z=y):z∈Au:=by apply t;rw[<- H];change Aa u z∈A;rwa[a]
  have I:Aa u ⁻¹' {y}={x}:=by ext z;exact ⟨λa=>s (d z a) (d x c) (a.trans c.symm),λa=>a.symm▸c⟩
  have L:=C1 b I;rw[P x (d x c)] at L;omega
end
open scoped IntermediateField
lemma G5{u g f:Xe o}(H:2<=Ae u)(V:2<=Ae g)(G:Ae f=Ae g)(w:o⟮u,g⟯ = ⊤)(h:Semiconj (Aa u) (Aa g) (Aa f))(N:A0 g=g)(L:BijOn (Aa g) Au Au)(K:InjOn (Aa u) Au)(oR:∀ x∈Au,Ac u x=1):∃ ν μ:W8 o->O,(∀ x,0<ν x)/\(∀ y,0<μ y)∧{x | ν x≠1}.Finite/\{y | μ y≠1}.Finite∧ 0<Ai ν/\0<Ai μ∧ Ak g ν=ν/\Ak f μ=μ∧(∀ x,ν (Ag x)=ν x)∧(∀ x,μ (Aa u x)=ν x*Ac u x)∧({y | μ y≠1}.ncard=3∨∃ a b,a≠b/\{y | μ y≠1}={a,b}/\μ a=μ b):=by
 have c:0<Ae u:=by omega
 have W:0<Ae g:=by omega
 let m:=Ey u c;let j:=Bp u c;let U:=Aa u;let S:={y | j y≠1};have M:2<=S.ncard:=M5 H;by_cases R:S.ncard<=2
 ·have ⟨a,b,C,q⟩:=ncard_eq_two.mp (M.antisymm' R);have ⟨⟨x,I⟩,⟨y,k⟩,B,E⟩:=Kq c C q;have r (z:W8 o):m z=1:=by
   have e:=Fd c z;change m z*Ac u z=j (U z) at e;have s:j (U z)=Ac u z:=by
    change Bp u c (U z)=Ac u z;by_cases p:U z∈S
    ·rw[q] at p;rcases (mem_insert_iff.mp p) with D | T;·have X:z∈U ⁻¹' {a}:=D;have d:z=x:=Y0.mp (I▸X);rw[D,B,d,C1 c I]
     ·have F:U z=b:=T;have Y:z∈U ⁻¹' {b}:=F;have d:z=y:=Y0.mp (k▸Y);rw[F,E,d,C1 c k]
    ·have A:Bp u c (U z)=1:=FJ.mp p;rw[A];exact (Nat.dvd_one.mp (A▸Ea c z)).symm
   exact Nat.eq_of_mul_eq_mul_right (Aw c z)
    (e.trans (s.trans (AV _).symm))
  have v:=Fm c W G w h;have i:0<Ai m:=by simp[Ai,r]
  have n z:=(Fd c z).symm;have d0:=(Dy c (K8 c)
   (K9 c) (F4 c)
   (El c) (λz=>(n z).dvd)).2.mpr n
  have l:0<Ai j:=by rw[d0] at i;exact (mul_pos_iff_of_pos_left (by positivity)).mp i
  exact ⟨m,j,K8 c,K9 c,F4 c,El c,i,l,v.2,v.1,λz=>(r _).trans (r z).symm,n,Or.inr ⟨a,b,C,q,B.trans E.symm⟩⟩
 ·have ⟨ν,μ,a0,J,b0,t,i,l,c0,Z,Q,e⟩:=Gf H V G w h N L K oR;have P:S⊆{y | μ y≠1}:=by intro y k s;apply k;apply Nat.dvd_one.mp;rw[<- s];apply (Dm c y _).mpr;intro z d;change U z=y at d;rw[<- d,e];exact FW _ _
  have f0:=(Gd J t).2 l;have e0:=ncard_le_ncard P t;exact ⟨ν,μ,a0,J,b0,t,i,l,c0,Z,Q,e,Or.inl (by omega)⟩
section
open Polynomial
open scoped Classical
def A8(i j k:O)(y:W o):O:=if y=W7 0 then i else
  if y=W7 1 then j else if y=W9 then k else 1
lemma Pl{i j k:O}(a:0< i)(b:0<j)(c:0<k)(y:W o):0<A8 i j k y:=by
 unfold A8;split_ifs<;>omega
lemma Pp(i j k:O):{z | A8 i j k z≠1}.Finite:=by
 refine (((DF (W9:W o)).insert
  (W7 1)).insert (W7 0)).subset ?_
 intro y b;by_contra h;have a:y≠W7 0/\y≠W7 1/\y≠W9:=by simpa using h
 exact b (by simp[A8,a.1,a.2.1,a.2.2])
lemma L2(i j k:O):Ai (A8 i j k)=(i:ℚ)⁻¹+(j:ℚ)⁻¹+(k:ℚ)⁻¹-1:=by
 let s:Finset (W o):={W7 0,W7 1,W9};let b (y:W o):=1-(A8 i j k y:ℚ)⁻¹;have c:=Y6 (1:o);have d:=Y6 (0:o);have e:support b⊆(↑s:Set (W o)):=by
  intro y f;by_contra h;have a:y≠W7 0/\y≠W7 1/\y≠W9:=by simpa[s] using h
  exact f (by simp[b,A8,a.1,a.2.1,a.2.2])
 change 2-(∑ᶠ y,b y)=_;rw[X3 b e];simp[s,b,A8,c,d,c.symm,d.symm];ring
lemma Qm{p q:o[X]}{c:o}{n:O}(b:p≠0)(e:0<n)(a:p=C c*q^n):(n ∣ p.natDegree)/\∀ x,n ∣ p.rootMultiplicity x:=by
 have d:c≠0:=by rintro rfl;simp at a;exact b a
 have g:q≠0:=by rintro rfl;simp[e.ne'] at a;exact b a
 constructor;·rw[a,natDegree_C_mul_of_isUnit (GK.mpr d),JZ];exact AT _ _
 ·intro x;have f:=a▸b;rw[a,JS f,rootMultiplicity_C,KK,Ha g];exact AT _ _
lemma D2{P Q:o[X]}(i:Q≠0)(d:∀ z,P.eval z=0->Q.eval z≠0):Xw P Q:=by
 let g:=EuclideanDomain.gcd P Q;have b:g ∣ P:=LH _ _;have c:g ∣ Q:=KY _ _;apply KR.mp;by_contra e;have f:=λh=>e (VR.mpr h);have ⟨x,a⟩:=HZ g f;exact d x (GA.mp ((GA.mpr a).trans b))
  (GA.mp ((GA.mpr a).trans c))
lemma B8{P Q A B C₀:o[X]}{i j k D:O}{a b c:o}(G:Xw P Q)(q:Q≠0)(I:max P.natDegree Q.natDegree=D)(H:0<D)(t:0< i)(u:0<j)(v:0<k)(U:i ∣ D)(V:j ∣ D)(W:k ∣ D)(S:(D:ℚ)*((i:ℚ)⁻¹+(j:ℚ)⁻¹+(k:ℚ)⁻¹-1)=2)(R:P=C a*A^i)(M:P-Q=C b*B^j)(L:Q=C c*C₀^k):∃ g:Xe o,Ae g=D∧∀ z,Ac g z=A8 i j k (Aa g z):=by
 let g:Xe o:=NR o[X] (Xe o) P/NR o[X] (Xe o) Q;let s:=Q.leadingCoeff⁻¹;have E:=GK.mpr (RY (Zl.mpr q));have n:gcd P Q=1:=by rw[<- normalize_gcd,normalize_eq_one];exact gcd_isUnit_iff_isRelPrime.mpr G.isRelPrime
 have d:g.num=C s*P:=by simp[g,s,n]
 have m:g.denom=C s*Q:=by simp[g,s,RatFunc.denom_div _ q,n]
 have h:Ae g=D:=by rw[Ij,d,m,natDegree_C_mul_of_isUnit E,natDegree_C_mul_of_isUnit E,I]
 have r:=h.symm▸H;let ν:=A8 i j k;have N (y:W8 o) (l:y∈({W7 0,W7 1,W9}:Set (W8 o))):∃ F p,Al g y=C F*p^ν y:=by
  rcases l with rfl | f | f
  ·refine ⟨s*a,A,?_⟩;have e:ν (W7 0)=i:=by simp[ν,A8]
   rw[e];simp only[Al,NU,PV,MG,d];rw[R,<- Y8,<- DE]
  ·subst y;refine ⟨s*b,B,?_⟩;have e:ν (W7 1)=j:=by norm_num[ν,A8]
   rw[e];simp only[Al,JM,AV,d,m];rw[<- WT,M,<- Y8,<- DE]
  ·subst y;refine ⟨s*c,C₀,?_⟩;have e:ν W9=k:=by simp[ν,A8]
   rw[e];change g.denom=_;rw[m,L,<- Y8,<- DE]
 have J (z:W8 o):ν (Aa g z) ∣ Ac g z:=by
  let y:=Aa g z;by_cases l:y∈({W7 0,W7 1,W9}:Set (W8 o))
  ·have ⟨T,p,f⟩:=N y l;have w:=Qm (Bg r y)
    (Pl t u v y) f
   have e:ν y ∣ D:=by unfold ν A8;split_ifs<;>first | assumption | exact one_dvd _
   cases z with
   | infty=>
    change ν y ∣ Ae g-(Al g y).natDegree
    rw[h]
    exact Nat.dvd_sub e w.1
   | coe x=>exact w.2 x
  ·have d:y≠W7 0/\y≠W7 1/\y≠W9:=by simpa using l
   change ν y ∣ _;simp[ν,A8,d.1,d.2.1,d.2.2]
 refine ⟨g,h,λz=> ?_⟩;have f:=(Dy r (ν:=λ_=>1) (μ:=ν)
  (λ_=>Nat.one_pos) (Pl t u v) (by simp)
  (Pp i j k) (by simpa using J)).2
 have K:Ai (λ_=>1)= Ae g*Ai ν:=by rw[h,L2,S];simp[Ai]
 simpa using (f.mp K z).symm
lemma O4{n:O}(d:0<n):∃ g:H o,Ae g=n∧∀ z,Ac g z=A8 n 1 n (Aa g z):=by
 refine B8
  (P:=X^n) (Q:=1) (A:=X) (B:=X^n-1) (C₀:=1)
  (a:=1) (b:=1) (c:=1) (D:=n)
  isCoprime_one_right AW (by simp) d d Nat.one_pos d
  GI (one_dvd _) GI ?_ (by simp) (by simp) (by simp)
 field_simp;ring
lemma Nw{n:O}(m:0<n):∃ g:Xe o,Ae g=2*n∧∀ z,Ac g z=A8 2 2 n (Aa g z):=by
 let Z:o[X]:=X^n;let P:=(Z+1)^2;let Q:=C (4:o)*Z;have f:Z.natDegree=n:=by simp[Z]
 have e:Q≠0:=Zd (C_ne_zero.mpr (by norm_num)) (Ye _ X_ne_zero);have h:Xw P Q:=by
  apply D2 e;intro z d l;have p:z^n=0:=by simpa[Q,Z] using l
  simp[P,Z,p] at d
 have i:max P.natDegree Q.natDegree=2*n:=by
  have d:P.natDegree=2*n:=by rw[show P=(Z+C 1)^2 by simp[P],JZ,natDegree_add_C,f]
  have k:Q.natDegree=n:=by rw[show Q=C (4:o)*Z from rfl,natDegree_C_mul_of_isUnit (GK.mpr (by norm_num)),f]
  rw[d,k,MD (by omega)]
 have j:P-Q=C 1*(Z-1)^2:=by simp only[Q,RZ,JM];ring
 refine B8
  (A:=Z+1) (B:=Z-1) (C₀:=X) (a:=1) (b:=1) (c:=4)
  h e i (by omega) (by decide) (by decide) m
  (AT 2 n) (AT 2 n) (FW n 2) ?_ (by simp[P]) j rfl
 norm_num;field_simp
lemma Mf:∃ g:H o,Ae g=12∧∀ z,Ac g z=A8 3 2 3 (Aa g z):=by
 let a:o:=UD*(HU 3:o);have f:a^2= -3:=by rw[JO,Complex.I_sq,<- SF,Real.sq_sqrt (by norm_num)];norm_num
 have q:a≠0:=λh=>by norm_num[h] at f
 let A:o[X]:=X^4+C (2*a)*X^2+1;let B:o[X]:=X^4-C (2*a)*X^2+1;let P:=A^3;let Q:=B^3;have k:A.natDegree=4:=by dsimp[A];compute_degree!
 have d:B.natDegree=4:=by dsimp[B];compute_degree!
 have e:Q≠0:=Ye _ (by intro h;simp[h] at d);have m:Xw P Q:=by
  apply D2 e;intro z s t;have i:z^4+(2*a)*z^2+1=0:=by simpa[P,A] using s
  have r:z^4-(2*a)*z^2+1=0:=by simpa[Q,B] using t
  have l:4*a*z^2=0:=by linear_combination i-r
  have u:z=0:=by have j:(4:o)*a≠0:=Zd (by norm_num) q;simpa using (OV.mp l).resolve_left j
  simp[u] at i
 have n:P-Q=C (12*a)*(X*(X^4-1))^2:=by
  have p:(C a:o[X])^2= -3:=by rw[<- QN,f,map_neg,RZ]
  simp only[P,Q,A,B,DE,RZ];linear_combination 16*C a*X^6*p
 exact B8
  (A:=A) (B:=X*(X^4-1)) (C₀:=B)
  (a:=1) (b:=12*a) (c:=1) m e
  (by simp[P,Q,k,d]) (by decide)
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by norm_num) (by simp[P]) n (by simp[Q])
lemma Mt:∃ g:Xe o,Ae g=24∧∀ z,Ac g z=A8 3 2 4 (Aa g z):=by
 let A:o[X]:=X^8+14*X^4+1;let B:o[X]:=X^12-33*X^8-33*X^4+1;let H:o[X]:=X*(X^4-1);let P:=A^3;let Q:=C (108:o)*H^4;have i:A.natDegree=8:=by dsimp[A];compute_degree!
 have f:H.natDegree=5:=by dsimp[H];compute_degree!
 have h:Q≠0:=Zd (C_ne_zero.mpr (by norm_num))
  (Ye _ (by intro d;simp[d] at f))
 have j:Xw P Q:=by
  apply D2 h;intro z m n;have e:z^8+14*z^4+1=0:=by simpa[P,A] using m
  have d:z=0∨z^4=1:=by simpa[Q,H,Y2] using n
  rcases d with rfl | d;·norm_num at e
  ·rw[show z^8=(z^4)^2 by rw[<- QQ],d] at e;norm_num at e
 have l:P-Q=C 1*B^2:=by simp only[Q,H,B,JM,RZ,AV];ring
 have k:max P.natDegree Q.natDegree=24:=by simp[P,Q,JZ,i,f,natDegree_C_mul_of_isUnit (GK.mpr (by norm_num:(108:o)≠0))]
 exact B8
  (A:=A) (B:=B) (C₀:=H) (a:=1) (b:=1) (c:=108) j h k
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by norm_num) (by simp[P]) l rfl
lemma Me:∃ g:Xe o,Ae g=60∧∀ z,Ac g z=A8 3 2 5 (Aa g z):=by
 let Y:o[X]:=X^5;let R:=Y^2+11*Y-1;let F:=X*R;let H:=Y^4-228*Y^3+494*Y^2+228*Y+1;let T:=Y^6+522*Y^5-10005*Y^4-10005*Y^2-522*Y+1;let P:=H^3;let Q:=C (-1728:o)*F^5;have l:H.natDegree=20:=by dsimp[H,Y];compute_degree!
 have e:F.natDegree=11:=by dsimp[F,R,Y];compute_degree!
 have f:Q≠0:=Zd (C_ne_zero.mpr (by norm_num))
  (Ye _ (by intro d;simp[d] at e))
 have i:Xw P Q:=by
  apply D2 f;intro z p q;let y:=z^5;have h:y^4-228*y^3+494*y^2+228*y+1=0:=by simpa[P,H,Y] using p
  have k:z=0∨y^2+11*y-1=0:=by simpa[Q,F,R,Y,Y2] using q
  rcases k with rfl | hr;·norm_num at h
  ·have d:(3125:o)-34375*y=0:=by linear_combination h-(y^2-239*y+3124)*hr
   have n:y=1/11:=by linear_combination -d/34375
   norm_num[n] at hr
 have m:P-Q=C 1*T^2:=by simp only[Q,F,R,T,Y,map_neg,RZ,JM,AV];ring
 have j:max P.natDegree Q.natDegree=60:=by rw[natDegree_C_mul_of_isUnit (GK.mpr (by norm_num:(-1728:o)≠0)),JZ,JZ,l,e];norm_num
 exact B8
  (A:=H) (B:=T) (C₀:=F) (a:=1) (b:=1) (c:= -1728) i f j
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by norm_num) (by simp[P]) m rfl
open scoped Manifold ContDiff
local instance:Xf o (W o):=Ad.chartedSpace
lemma Dp{ν:W o->O}(q:∀ z,0<ν z)(e:{z | ν z≠1}.Finite){a b c:W o}(x:a≠b)(y:a≠c)(C:b≠c){i j k:O}(K:2<=i)(L:2<=j)(M:2<=k)(w:i<=ν a)(B:j<=ν b)(D:k<=ν c)(p:(i:ℚ)⁻¹+(j:ℚ)⁻¹+(k:ℚ)⁻¹<=1):Ai ν<=0:=by
 classical
 let A (z:W o):ℚ:=1-(ν z:ℚ)⁻¹;have g (n:O) (F:0<n) (z:W o) (d:n<=ν z):(ν z:ℚ)⁻¹<=(n:ℚ)⁻¹:=by
  have G:0<(n:ℚ):=by exact_mod_cast F
  have H:(n:ℚ)<=ν z:=by exact_mod_cast d
  simpa using UA G H
 have m (z:W o):0<=A z:=by have E:=g 1 BD z (q z);simpa[A] using E
 have u:support A⊆(↑e.toFinset:Set (W o)):=λz d=>e.mem_toFinset.mpr (λh=>d (by simp[A,h]));let s:Finset (W o):={a,b,c};have r:s⊆e.toFinset:=by
  intro z d;have v:z=a∨z=b∨z=c:=by simpa[s] using d
  rcases v with rfl | rfl | rfl<;>apply e.mem_toFinset.mpr<;>change ν _≠1<;>omega
 have t:A a+A b+A c<=∑ᶠ z,A z:=by rw[X3 A u];have h:=LI (f:=A) r (λz _ _=>m z);simpa[s,x,y,C,YE] using h
 have I:=g i (by omega) a w;have J:=g j (by omega) b B;have l:=g k (by omega) c D;change 2-(∑ᶠ z,A z)<=0;linarith only[p,I,J,l,t]
lemma Lm{ν:W o->O}(g:∀ z,0<ν z)(f:{z | ν z≠1}.Finite){a b c:W o}(i:a≠b)(j:a≠c)(k:b≠c)(m:2<=ν a)(n:ν a<=ν b)(p:ν b<=ν c)(e:0<Ai ν):ν a=2/\(ν b=2∨(ν b=3/\ν c<=5)):=by
 have q:ν a=2:=by
  by_contra h;have d:3<=ν a:=by omega
  exact e.not_ge (Dp g f i j k
   (by decide) (by decide) (by decide) d (d.trans n) (d.trans (n.trans p)) (by norm_num))
 refine ⟨q,?_⟩;by_cases r:ν b=2;·exact Or.inl r
 have l:ν b=3:=by
  by_contra h;have d:4<=ν b:=by omega
  exact e.not_ge (Dp g f i j k
   (by decide) (by decide) (by decide) m d (d.trans p) (by norm_num))
 refine Or.inr ⟨l,?_⟩;by_contra! h;exact e.not_ge (Dp g f i j k
  (by decide) (by decide) (by decide) m l.ge (by omega:6<=ν c) (by norm_num))
lemma L9{a b c:W o}(C:a≠b)(D:a≠c)(E:b≠c):∃ e:CK L L (W o) (W o) ω,e (W7 0)=a/\e (W7 1)=b/\e W9=c:=by
 let s:Set (W o):={a,b,c};have A:=((DF c).insert b).insert a;have ⟨p,F⟩:=(A.preimage Xh.injOn).exists_notMem;have u:(0:o)*(-p)-1*1≠0:=by norm_num
 let m:=OMA.S_mo_116040.Hn u;have B:m (W7 p)=W9:=by rw[OMA.S_mo_116040.Fw];simp
 have g (z:W o) (d:z∈s):m z≠W9:=by intro i;apply F;change W7 p∈s;exact m.injective (i.trans B.symm)▸d
 have ⟨x,j⟩:=Yc.mp (g a (by simp[s]));have ⟨y,k⟩:=Yc.mp (g b (by simp[s]));have ⟨z,d⟩:=Yc.mp (g c (by simp[s]));have f {v w:W o} {l n:o} (G:W7 l=m v)
  (H:W7 n=m w) (h:v≠w):l≠n:=λi↦
  h (m.injective (G.symm.trans ((Xc W7 i).trans H)))
 have ⟨e,q,r,t⟩:=OMA.S_mo_116040.Iw
  (f j k C) (f j d D) (f k d E)
 refine ⟨e.trans m.symm,?_,?_,?_⟩;·change m.symm (e (W7 0))=a;rw[q,j,m.symm_apply_apply]
 ·change m.symm (e (W7 1))=b;rw[r,k,m.symm_apply_apply]
 ·change m.symm (e W9)=c;rw[t,d,m.symm_apply_apply]
lemma Lv(e:CK L L (W o) (W o) ω):∃ r:H o,0<Ae r/\Aa r=e∧∀ z,Ac r z=1:=by
 have g:∃ x y,e x≠e y:=⟨W7 0,W9,λa=>Y6 0 (e.injective a)⟩;have ⟨P,Q,b,c,f⟩:=Bl e.contMDiff g;have d:=OMA.S_mo_116040.A6 b c;let r:=OMA.S_mo_116040.Az P Q;have hr:0<Ae r:=by rw[Ij,OMA.S_mo_116040.B0 b d];exact c
 have a:=(f.trans (OMA.S_mo_116040.Ba b c d)).symm;exact ⟨r,hr,a,λz=>Fl hr z
  ⟨univ,VB,a.symm▸e.injective.injOn⟩⟩
lemma B6{ν:W o->O}{a b c:W o}(E:a≠b)(F:a≠c)(I:b≠c)(C:{z | ν z≠1}⊆{a,b,c}){i j k:O}(D:ν a=i)(H:ν b=j)(J:ν c=k)(B:∃ g:Xe o,0<Ae g∧∀ z,Ac g z=A8 i j k (Aa g z)):∃ g:Xe o,0<Ae g∧∀ z,Ac g z=ν (Aa g z):=by
 have ⟨e,l,m,n⟩:=L9 E F I;have ⟨r,u,A,N⟩:=Lv e;have ⟨g,f,x⟩:=B;have M (z:W o):ν (e z)=A8 i j k z:=by
  by_cases v:z=W7 0;·subst z;simp[l,D,A8]
  by_cases t:z=W7 1;·subst z;simp[m,H,A8]
  by_cases s:z=W9;·subst z;simp[n,J,A8]
  have L:ν (e z)=1:=by
   by_contra h;have K:=C h;rcases K with d | d | d;·exact v (e.injective (d.trans l.symm))
   ·exact t (e.injective (d.trans m.symm))
   ·exact s (e.injective (d.trans n.symm))
  simp[A8,v,t,s,L]
 let G:=C7 r g;have q:0<Ae G:=by rw[Cn _ f.ne'];exact Nat.mul_pos u f
 have p:=OMA.S_mo_116040.Bc r g f.ne';refine ⟨G,q,λz=> ?_⟩;have w:=Er u f z;rw[<- p,N,AV] at w;have y:Ac G z=Ac g z:=by exact_mod_cast (A7 q z).symm.trans w
 rw[y,x,p,A,comp_apply,M]
lemma Qr{ν:W o->O}(g:{z | ν z≠1}.Finite)(f:{z | ν z≠1}.ncard=3):∃ a b c:W o,a≠b/\a≠c/\b≠c/\{z | ν z≠1}={a,b,c}∧ ν a<=ν b/\ν b<=ν c:=by
 let S:={z | ν z≠1};have ⟨a,j,h⟩:=exists_min_image S ν g ((ncard_pos g).mp (by simp[f]));have r:(S \ {a}).ncard=2:=by rw[ncard_sdiff_singleton_of_mem j];exact Xc (· - 1) f
 have ⟨b,c,n,d⟩:=ncard_eq_two.mp r;have m:=d.symm▸GV b _;have p:=d.symm▸AO _ (DK c);have i:S={a,b,c}:=by rw[<- d,insert_sdiff_singleton,insert_eq_of_mem j]
 have k:a≠b:=λe=>m.2 (e▸DK a);have l:a≠c:=λe=>p.2 (e▸DK a);by_cases q:ν b<=ν c;·exact ⟨a,b,c,k,l,n,i,h b m.1,q⟩
 ·exact ⟨a,c,b,l,k,n.symm,i.trans (by ext z;simp[or_comm]),h c p.1,le_of_not_ge q⟩
lemma It{ν:W o->O}(i:∀ y,0<ν y)(p:{y | ν y≠1}.Finite)(B:0<Ai ν)(C:{y | ν y≠1}.ncard=3∨∃ a b,a≠b/\{y | ν y≠1}={a,b}/\ν a=ν b):∃ g:Xe o,0<Ae g∧∀ z,Ac g z=ν (Aa g z):=by
 rcases C with D | ⟨a,b,e,t,f⟩
 ·have ⟨a,b,c,e,l,m,q,v,w⟩:=Qr p D;have E:2<=ν a:=by have f:=q.symm▸GV a _;have K:=i a;change ν a≠1 at f;omega
  obtain ⟨n,F | ⟨r,J⟩⟩:=Lm i p e l m E v w B;·apply B6 e l m q.subset n F (rfl:ν c=ν c);have ⟨g,j,d⟩:=Nw (i c);exact ⟨g,j.symm▸Nat.mul_pos (by decide) (i c),d⟩
  ·have k:{z | ν z≠1}⊆{b,a,c}:=by rw[q];intro x I;simp at*;tauto
   have A:ν c=3∨ν c=4∨ν c=5:=by omega
   rcases A with h | h | h;·apply B6 e.symm m l k r n h;have ⟨g,j,d⟩:=Mf;exact ⟨g,by omega,d⟩
   ·apply B6 e.symm m l k r n h;have ⟨g,j,d⟩:=Mt;exact ⟨g,by omega,d⟩
   ·apply B6 e.symm m l k r n h;have ⟨g,j,d⟩:=Me;exact ⟨g,by omega,d⟩
 ·have ⟨c,u⟩:=p.exists_notMem;have s:=t▸u;have G:a≠c:=λf=>s (f▸GV _ _);have H:c≠b:=λf=>s (f.symm▸AO _ (DK b));have k:{z | ν z≠1}⊆{a,c,b}:=by rw[t];intro x I;simp at*;tauto
  apply B6 G e H k rfl (FJ.mp u) f.symm;have ⟨g,j,d⟩:=O4 (i a);exact ⟨g,j.symm▸i a,d⟩
open Topology
lemma Oi{r:H o}(hr:0<Ae r){U:Set (W8 o)}(q:∀ z,Aa r z∈U->Ac r z=1):IsCoveringMapOn (Aa r) U:=by
 let F:=Aa r;have h:=B3 r;refine h.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  (λz _=>A2 r.isCoprime_num_denom hr z) ?_
 apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr;intro x v;let e:=Ah x;let A:=Ax F x;let a:=e x;obtain ⟨k,l,_,m,p⟩:=Bb
  (Bh hr x) ((A7 hr x).trans (by rw[q x v]))
 let L:=l.hasStrictDerivAt.localInverse _ _ _ m;have n:=l.hasStrictDerivAt.eventually_left_inverse m;have f:=e.continuousAt (A9 x);let V:={z | z∈e.source/\A (e z)=A a+k (e z)/\L (k (e z))=e z};have hV:V∈𝓝 x:=by filter_upwards[e.open_source.mem_nhds (A9 x),f.eventually p,f.eventually n] with z b u t;exact ⟨b,by simpa using u,t⟩
 obtain ⟨W,j,i,y⟩:=EX.mp hV;refine ⟨W,i.mem_nhds y,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  ⟨h.comp Yf,?_,(Ma hr.ne').comp i.isOpenMap_subtype_val⟩⟩
 intro z w s;have b:=j z.property;have c:=j w.property;have d:A (e z.val)=A (e w.val):=by change Ah (F x) (F (e.symm (e z.val)))= Ah (F x) (F (e.symm (e w.val)));rw[e.left_inv b.1,e.left_inv c.1];exact Xc _ s
 rw[b.2.1,c.2.1] at d;have g:=Xc L (ET d);rw[b.2.2,c.2.2] at g;exact Xl (e.injOn b.1 c.1 g)
lemma M2{B:Set (W o)}(b:B.Finite)(g:W9∈B):MV Bᶜ :=by
 have f:=b.preimage Xh.injOn;have d:=f.countable.isPathConnected_compl_of_one_lt_rank
  (E:=o) (by rw[Complex.rank_real_complex];exact Nat.one_lt_ofNat)
 have c:W7 '' (W7 ⁻¹' B)ᶜ = Bᶜ :=by
  ext z;constructor;·rintro ⟨w,h,rfl⟩;exact h
  ·intro a;obtain ⟨w,rfl⟩:=Yc.mp (λe:z=W9=>a (e.symm▸g));exact ⟨w,a,rfl⟩
 rw[<- c];exact d.image' BP.continuousOn
lemma Pm(j0:Iy){u g:Xe ℂ}(hu:0<Ae u)(k:0<Ae g)(s0:A0 g=g)(T:BijOn (Aa g) Au Au)(o0:ℂ⟮u,A0 u⟯ = ⊤):ℂ⟮u,g⟯ = ⊤ :=by
 let L:=ℂ⟮u,g⟯;let G:=Aa g;have c0:=HQ ℂ u g;have H:=HO ℂ u g;have m:L≠ ⊥ :=by intro h;have ⟨a,F⟩:=LU.mp (h▸H:g∈(⊥ : Yi ℂ (Xe ℂ)));exact k.ne' ((Dw g).mpr ⟨a,by simpa using F.symm⟩)
 let w:=MX L;let W:=Aa w;have hW:L=ℂ⟮w⟯ :=JX;have n:=Nat.pos_of_ne_zero λh↦
  LM m ((Dw w).mp h)
 let A:=(Zu m).symm ⟨u,c0⟩;let e:=(Zu m).symm ⟨g,H⟩;have h0:C7 A w=u:=by have c:=Xc X8 ((Zu m).apply_symm_apply ⟨u,c0⟩);rw[CS] at c;exact c
 have N:C7 e w=g:=by have c:=Xc X8 ((Zu m).apply_symm_apply ⟨g,H⟩);rw[CS] at c;exact c
 have O:0<Ae e:=by rw[<- N,Cn _ n.ne'] at k;exact Nat.pos_of_mul_pos_right k
 have a0:=h0▸Bc A w n.ne';have E:G=Aa e∘W:=by change Aa g=_;rw[<- N,Bc e w n.ne']
 have V (z:W8 ℂ):G (Ag z)=Ag (G z):=by simpa only[s0] using Bm k.ne' z (f:=g)
 have ⟨D,hD,q0⟩:=D8 o0;let B:=XC (G W9) (G '' (D∪{z | Ac g z≠1}∪{z | Ac w z≠1})∪Aa e '' {z | Ac e z≠1});have S:B.Finite:=(((hD.union (Bi k)).union
  (Bi n)).image G |>.union
  ((Bi O).image (Aa e))).insert _
 let U:=(B∪Ag '' B)ᶜ;have Y:Uᶜ.Finite:=by rw[show Uᶜ = B∪Ag '' B by exact compl_compl _];exact S.union (S.image Ag)
 have P:MapsTo Ag U U:=by
  intro z d c;rcases c with c | ⟨v,hv,c⟩;·exact d (Or.inr ⟨Ag z,c,By z⟩)
  ·have b0:=Xc Ag c;rw[By,By] at b0;exact d (Or.inl (b0▸hv))
 have C (z:W8 ℂ) (d:G z∈U):z∉D/\Ac g z=1/\Ac w z=1:=by have c:z∉D∪{z | Ac g z≠1}∪{z | Ac w z≠1}:=λh=>d (Or.inl (AO _ (Or.inl ⟨z,h,rfl⟩)));simpa only[mem_union,mem_ofPred_eq,not_or,FJ,and_assoc] using c
 have hp:=Oi k (λz d=>(C z d).2.1);have hr:=Oi O (U:=U) λz d=>by by_contra h;exact d (Or.inl (AO _ (Or.inr ⟨z,h,rfl⟩)))
 have n0:=Y.preimage' (λy _=>A2 g.isCoprime_num_denom k y);have p0:W9∈G ⁻¹' Uᶜ :=λI=>I (Or.inl (GV _ _));have r0:MV (G ⁻¹' U):=by simpa using M2 n0 p0
 let j (x:Z):=W7 (x:ℂ);have hj:=Xh.comp EZ;have ⟨b,hb⟩:=(Y.preimage hj.injOn).exists_notMem;let y:=j b;have hy:=FJ.mp hb;have e0:y∈Au:=Xc W7 (AQ b);have ⟨x,J,s⟩:=T.surjOn e0;change G x=y at s;have d0:G x∈U:=by rwa[s]
 let R:=Aa e;let p:=U.restrictPreimage G;let r:=U.restrictPreimage R;let q:(G ⁻¹' U)->(R ⁻¹' U):=λa↦
  ⟨W a.val,by change R (W a.val)∈U;rw[<- show G a.val=R (W a.val) from X9 E a.val];exact a.property⟩
 have hq:Xo q:=((B3 w).comp Yf).subtype_mk _;have m0:r∘q=p:=funext λa=>Xl (X9 E a.val).symm;let K:U->U:=λa=>⟨Ag a.val,P a.property⟩;let t:(G ⁻¹' U)->(G ⁻¹' U):=λa↦
  ⟨Ag a.val,show G (Ag a.val)∈U by rw[V];exact P a.property⟩
 have X:=Complex.conjCLE.toHomeomorph.onePointCongr.continuous;have x0:Xo K:=(X.comp Yf).subtype_mk _;have v0:Xo t:=(X.comp Yf).subtype_mk _;have z0:ZG t:=λa=>Xl (By a.val);have t0:p∘t=K∘p:=funext λa=>Xl (V a.val);let l:U:=⟨y,hy⟩;have i0:K l=l:=Xl e0;let g0 (a:W8 ℂ) (F:G a=y):p ⁻¹' {l}:=⟨⟨a,show G a∈U by rwa[F]⟩,Xl F⟩;let:ER (G ⁻¹' {y}:Set (W8 ℂ)):=(A2 g.isCoprime_num_denom k y).to_subtype;let:ER (p ⁻¹' {l}:Set (G ⁻¹' U)):=MH
  (λa=>(⟨a.val.val,Xc X8 a.property⟩:G ⁻¹' {y})) (λa b c↦
   Xl (Xl (Xc (λv:G ⁻¹' {y}=>v.val) c)))
 let:GG (G ⁻¹' U:Set (W8 ℂ)):=isPathConnected_iff_pathConnectedSpace.mp r0;let o:=g0 x s;have ho:t o.val= o.val:=Xl J;have u0 (i:p ⁻¹' {l}) (I:t i.val=i.val):i= o:=Xl (Xl (T.injOn (Xc X8 I) J
   ((Xc X8 i.property).trans s.symm)))
 have y0 (z:W8 ℂ) (d:W z=W x):z=x:=by
  have f0:=(X9 E z).trans ((Xc _ d).trans ((X9 E x).symm.trans s));let i:=g0 z f0;have w0:=Xc X8
   (O7 j0 hp.isCoveringMap_restrictPreimage
    hr.isCoveringMap_restrictPreimage hq m0 v0 x0 z0 t0 i0 o ho u0
    (i:=i) (Xl d))
  have B0:Aa u z=Aa u x:=by rw[a0];exact Xc (Aa A) d
  have M (v:W8 ℂ):Aa (A0 u) v= Ag (Aa u (Ag v)):=by have c:=Bm hu.ne' (Ag v) (f:=u);rwa[By v] at c
  have l0:Aa (A0 u) z=Aa (A0 u) x:=by rw[M,M,show Ag x=x from J,a0];exact Xc (Ag∘Aa A) w0
  exact q0 (C z (show G z∈U by rwa[f0])).1 (C x d0).1 (DM B0 l0)
 have k0:W ⁻¹' {W x}={x}:=by ext z;exact ⟨y0 z,λd=>(Y0.mp d).symm▸rfl⟩
 have Q:=C1 n k0;rw[(C x d0).2.2] at Q;exact hW.trans (CG.mp
  ((Fu w).symm.trans Q.symm))
lemma I5(f:C3){P Q:o[X]}{γ:Z->o}(a:Xw P Q)(p:2<=max P.natDegree Q.natDegree)(s:ZE γ)(v:¬ IsCircle (range γ))(l:BijOn (ZF P Q) (W7 '' range γ) (W7 '' range γ))(t:Z)(h:InJuliaSet (ZF P Q) (W7 (γ t))):∃ (u g:H o),2<=Ae u∧ Ae g=max P.natDegree Q.natDegree∧ A0 g=g∧ BijOn (Aa g) Au Au∧ BijOn (Aa u) Au (W7 '' range γ)∧(∀ x∈Au,∃ W∈𝓝 x,InjOn (Aa u) W)∧ C7 u g=C7 (Az P Q) u∧ o⟮u,g⟯ = ⊤ :=by
 have ⟨u,g,r,q,c,b,i,n,j,m⟩:=Mu f a p s v l t h;have d:0< max P.natDegree Q.natDegree:=by omega
 have e:0<Ae g:=by omega
 have k:C7 u g=C7 (Az P Q) u:=by apply Em;rw[Bc u g e.ne',Bc _ u (by omega:Ae u≠0),← Ba a d (A6 a d)];exact funext j
 exact ⟨u,g,r,q,c,b,i,n,k,Pm S5 (by omega) e c b m⟩
lemma Jq{r s:H o}(hr:0<Ae r)(a:0<Ae s)(x:W o):Ac (C7 r s) x= Ac r (Aa s x)*Ac s x:=by
 have c:0<Ae (C7 r s):=by rw[Cn _ a.ne'];exact Nat.mul_pos hr a
 have b:=Er hr a x;rw[<- OMA.S_mo_116040.Bc _ _ a.ne'] at b;exact_mod_cast (A7 c x).symm.trans b
lemma N0{r s:Xe o}(hr:0<Ae r)(z:0<Ae s){x y:W8 o}(V:Aa r y=Aa s x)(R:Ac r y ∣ Ac s x):let a:=Ah x x
 let b:=Ah y y
 let T:=Ax (Aa r) y
 let S:=Ax (Aa s) x
 let n:=Ac r y
 ∃ L:o->o->o,(∀ c:o,c^n=1->L c a=b/\Xd o (L c) a∧ T∘ L c =ᶠ[𝓝 a] S)∧(∀ c h:o,c^n=1->h^n=1->L c =ᶠ[𝓝 a] L h->c=h)∧∀ M:o->o,M a=b->Xd o M a->T∘M =ᶠ[𝓝 a] S→∃ c:o,c^n=1/\M =ᶠ[𝓝 a] L c:=by
 let a:=Ah x x;let b:=Ah y y;let T:=Ax (Aa r) y;let S:=Ax (Aa s) x;let n:=Ac r y;have hn:=Aw hr y;have ⟨m,O⟩:=R;have e0:0< m:=Nat.pos_of_ne_zero λd0↦
  (Aw z x).ne' (by simp[O,d0])
 have ⟨u,g,k,f,q⟩:=Bb
  (Bh hr y) (A7 hr y)
 have ⟨v,C,P,f0,j⟩:=Bb
  (Bh z x) (A7 z x)
 change Xd o u b at g;change u b=0 at k;change v a=0 at P;change ∀ᶠ w in 𝓝 b,T w=T b+u w^n at q;rw[O] at j;change ∀ᶠ w in 𝓝 a,S w=S a+v w^(n*m) at j;have F:T b=S a:=by change Ax (Aa r) y b=Ax (Aa s) x a;rw[Cu,Cu,V]
 let K:=g.hasStrictDerivAt.localInverse _ _ _ f;have W:Xd o K 0:=by simpa only[k] using g.analyticAt_localInverse f
 have I:=g.hasStrictDerivAt.eventually_left_inverse f;have b0:∀ᶠ w in 𝓝 (0:o),u (K w)=w:=by simpa only[k] using g.hasStrictDerivAt.eventually_right_inverse f
 have X:K 0=b:=by have e:=(show (λw=>K (u w)) =ᶠ[𝓝 b] id from I).eq_of_nhds;rwa[k] at e
 let A (c w:o):=c*v w^m;let L (c:o):=K∘A c;have l (c:o):A c a=0:=by simp[A,P,ED e0.ne']
 have E (c:o):Xd o (A c) a:=Xx.mul (C.pow m);have Y (c:o):BW (A c) (𝓝 a) (𝓝 0):=l c▸(E c).continuousAt;have G (c:o):L c a=b:=by simp[L,l,X]
 have t (c:o):u∘ L c =ᶠ[𝓝 a] A c:=(Y c).eventually b0;refine ⟨L,?_,?_,?_⟩;·intro c i;have H:=(l c▸W).comp (E c);refine ⟨G c,H,?_⟩;have Q:BW (L c) (𝓝 a) (𝓝 b):=G c▸H.continuousAt;filter_upwards[Q.eventually q,j,t c] with w d B f;change T (L c w)=S w;change u (L c w)=A c w at f;rw[d,B,F,f,show A c w=c*v w^m from rfl,JO,i,AV,<- QQ,Z3 m n]
 ·intro c h _ _ e;have c0:=C.eventually_eq_zero_or_eventually_ne_zero.resolve_left λha↦
    f0 ((RF a (0:o)).congr_of_eventuallyEq ha).deriv
  have Z:∀ᶠ w in 𝓝[≠] a,A c w=A h w/\v w≠0:=by filter_upwards[c0,ZC e,ZC (t c),ZC (t h)] with w d g0 i i0;exact ⟨i.symm.trans ((Xc u g0).trans i0),d⟩
  have ⟨w,d,D⟩:=Z.exists;exact Z7 (Ye _ D) d
 ·intro M p J U;change M a=b at p;have N:BW M (𝓝 a) (𝓝 b):=p▸J.continuousAt;have a0:∀ᶠ w in 𝓝 a,(u (M w))^n=(v w^m)^n:=by filter_upwards[N.eventually q,j,U] with w d B e;change T (M w)=S w at e;rw[d,B,F] at e;rw[<- QQ,Z3 m n];exact ET e
  have ⟨c,i,h0⟩:=OMA.S_mo_116040.Fg hn
   ((p▸g).comp J) (C.pow m) a0
  refine ⟨c,i,?_⟩;filter_upwards[N.eventually I,h0] with w d D;exact d.symm.trans (Xc K D)
lemma Og(v:C3){P Q:o[X]}{γ:Z->o}(b:Xw P Q)(m:2<=max P.natDegree Q.natDegree)(I:ZE γ)(T:¬ IsCircle (range γ))(B:BijOn (ZF P Q) (W7 '' range γ) (W7 '' range γ))(t:Z)(w:InJuliaSet (ZF P Q) (W7 (γ t))):∃ (u g f a:Xe o) (ν μ:W o->O),2<=Ae u/\2<=Ae g∧ Ae f=Ae g/\0<Ae a∧ Aa f=ZF P Q∧ Semiconj (Aa u) (Aa g) (Aa f)∧ A0 g=g/\o⟮u,g⟯ = ⊤ ∧ BijOn (Aa g) Au Au∧ BijOn (Aa u) Au (W7 '' range γ)∧(∀ x∈Au,Ac u x=1)∧ Ak g ν=ν/\Ak f μ=μ∧(∀ x,ν (Ag x)=ν x)∧(∀ x,μ (Aa u x)=ν x*Ac u x)∧∀ z,Ac a z=μ (Aa a z):=by
 have ⟨u,g,s,q,k,h,c,C,y,i⟩:=I5 v b m I T B t w;let f:=OMA.S_mo_116040.Az P Q;have n:0< max P.natDegree Q.natDegree:=by omega
 have j:=OMA.S_mo_116040.A6 b n;have e:=(OMA.S_mo_116040.B0 b j).trans q.symm;have F:=(OMA.S_mo_116040.Ba b n j).symm;have l:Semiconj (Aa u) (Aa g) (Aa f):=by have p:=Xc Aa y;rw[OMA.S_mo_116040.Bc u g (by omega),OMA.S_mo_116040.Bc _ u (by omega)] at p;exact X9 p
 have r:=q.symm▸m;have G:0<Ae u:=by omega
 have d:=λx H=>Fl G x (C x H);have ⟨ν,μ,_,L,_,N,_,M,S,R,E,A,D⟩:=G5 s r e i l
   k h c.injOn d
 have ⟨a,J,K⟩:=It L N M D;exact ⟨u,g,f,a,ν,μ,s,r,e,J,F,l,k,i,h,c,d,S,R,E,A,K⟩
end
open CategoryTheory TopCat
lemma Jh{X:QX}[Xk X][AJ X]{T:X->Type}(P:RJ T)(l:let F:=(AP P).presheaf
  ∀ x,∃ U:Opens X,x∈U/\∀ y (hy:y∈U),Bijective (F.germ U y hy))(x:X)(g:((AP P).presheaf.stalk x:Type)):∃ f:∀ y:X,T y,P.pred (U:= ⊤) (λy=>f y)∧ f x=Y9 P x g:=by
 let F:=(AP P).presheaf;have t:=TopCat.Presheaf.EtaleSpace.isCoveringMap_base l;have ⟨s,⟨u,n⟩,_⟩:=t.existsUnique_continuousMap_lifts (EE X) x ⟨x,g⟩ rfl;have d (y:X):(s y).base=y:=X9 n y;let f (y:X):T y:=d y▸Y9 P (s y).base (s y).germ;have m {U:Opens X} {z:F.EtaleSpace} (a:z.base∈U)
  {w:X} (k:z.base=w) (b:F.obj (Opposite.op U))
  (e:z.germ=F.germ U z.base a b):(k▸Y9 P z.base z.germ:T w)=b.1 ⟨w,k▸a⟩:=by
  subst w;rw[e];exact QJ P U z.base a b
 refine ⟨f,P.locality _ (λy=> ?_),?_⟩
 ·have ⟨U,_,b,e⟩:=TopCat.Presheaf.EtaleSpace.exists_section_of_tendsto
   (s.continuous.continuousAt (x:=(y:X))).tendsto
  have p:∀ᶠ z in 𝓝 (y:X),∃ a:z∈U,f z=b.1 ⟨z,a⟩:=e.mono λz ⟨a,q⟩=>⟨d z▸a,m a (d z) b q⟩
  have ⟨V,j,r,hy⟩:=EX.mp p
  let c:Opens X:=⟨V,r⟩
  have i:c<=U:=λz a=>(j a).choose
  let ι:c ⟶ (⊤ : Opens X):=homOfLE le_top
  refine ⟨c,hy,ι,?_⟩
  have h:(λz:c=>f (ι z:(⊤ : Opens X)))=(λz:c=>b.1 ((homOfLE i) z:U)):=by funext z;exact (j z.property).choose_spec
  rw[h]
  exact P.res (homOfLE i) b.1 b.2
 ·have o (z:F.EtaleSpace) (h:z.base=x) (a:z=⟨x,g⟩):(h▸Y9 P z.base z.germ:T x)=Y9 P x g:=by subst z;rfl
  exact o _ (d x) u
open Opposite
lemma Sl{X:QX}[LocallyConnectedSpace X](F:X.Presheaf (Type))(n:O)(e:∀ x:X,Fin n ≃ (F.stalk x:Type))(c:∀ (U:Opens X),HC (U:Set X)→∀ x (hx:x∈U),Injective (F.germ U x hx)):∀ x,∃ U:Opens X,x∈U/\∀ y (hy:y∈U),Bijective (F.germ U y hy):=by
 intro x;choose V u f q using λi:Fin n=>F.exists_germ_eq (e x i);have l:=TL.mpr λi=>(V i).isOpen.mem_nhds (u i);have ⟨W,m,o,a,d⟩:=locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp FE x _ l;let U:Opens X:=⟨W,o⟩;let j (i:Fin n):U ⟶ V i:=homOfLE λw s=>(mem_iInter.mp (m s)) i;let b (i:Fin n):=F.map (j i).op (f i);have g (i:Fin n):F.germ U x a (b i)=e x i:=(F.germ_res_apply (j i) x a (f i)).trans (q i);refine ⟨U,a,λy hy=>⟨c U d y hy,?_⟩⟩;have p:=λi k h=>(e x).injective ((g i).symm.trans
  ((Xc (F.germ U x a) h).trans (g k)))
 have h:=(NL (f:=λi↦
  (e y).symm (F.germ U y hy (b i)))).mp
   ((e y).symm.injective.comp ((c U d y hy).comp p))
 intro t;have ⟨i,r⟩:=h ((e y).symm t);exact ⟨b i,(e y).symm.injective r⟩
section
open scoped Manifold ContDiff
local instance Vu:Xf o (W o):=Ad.chartedSpace
def Ca(R S:(W o)->(W o)):RJ (X:=(HN (W o))) (λx=>{y:(W o) // R y=S x}):=TopCat.PrelocalPredicate.sheafify
  {pred:=λ{U} f=>∃ H:(W o)->(W o),JA L L ω H (U:Set (W o))∧∀ x:U,H x=(f x).val
   res:=by intro U V i f c;have ⟨H,b,a⟩:=c;exact ⟨H,b.mono i.le,λx=>a ⟨x.val,i.le x.property⟩⟩ }
lemma Ko[Xk (W o)]{R S:(W o)->(W o)}(x y:(W o))(d:let P:=Ca R S
  ∃ a:(AP P).presheaf.stalk x,(Y9 P x a).val=y)(e:let F:=(AP (Ca R S)).presheaf
  ∀ z,∃ U:Opens (HN (W o)),z∈U/\∀ w (c:w∈U),Bijective (F.germ U w c)):∃ H:(W o)->(W o),Yl L L ω H/\H x=y/\R∘H=S:=by
 let P:=Ca R S;let:AJ (W o):=Y7 o (W o);have ⟨a,m⟩:=d;have ⟨f,n,h⟩:=Jh P e x a;let H (z:(W o)):=(f z).val;refine ⟨H,?_,(Xc X8 h).trans m,funext λz=>(f z).property⟩;intro z;have l:z∈(⊤ : Opens (HN (W o))):=trivial;have ⟨U,b,i,K,j,g⟩:=n ⟨z,l⟩;have k:H =ᶠ[𝓝 z] K:=by filter_upwards[U.isOpen.mem_nhds b] with w c;exact (g ⟨w,c⟩).symm
 exact ((j z b).contMDiffAt (U.isOpen.mem_nhds b)).congr_of_eventuallyEq k
open IsManifold
local instance U7:Xf o (W o):=Ad.chartedSpace
local instance Vp:Xr L ω (W o):=Ad.isManifold
abbrev Bs(R S:(W o)->(W o)):=(AP (Ca R S)).presheaf
def Cb{R S:(W o)->(W o)}(x:(W o))(g:((Bs R S).stalk x:Type))(H:(W o)->(W o)):Prop:=∃ (U:Opens (HN (W o))) (a:x∈U) (f:((Bs R S).obj (op U):Type)),(Bs R S).germ U x a f=g/\∀ z:U,H z=(f.1 z).val
lemma Jb{R S:(W o)->(W o)}{U:Opens (HN (W o))}(f:((Bs R S).obj (op U):Type)):∃ H:(W o)->(W o),JA L L ω H (U:Set (W o))∧∀ z:U,H z=(f.1 z).val:=by
 classical
 let H (z:(W o)):=if b:z∈U then (f.1 ⟨z,b⟩).val else z
 refine ⟨H,λz b=> ?_,λz=>WM z.property⟩;have ⟨V,a,i,K,e,d⟩:=f.2 ⟨z,b⟩;have g:H =ᶠ[𝓝 z] K:=by filter_upwards[V.isOpen.mem_nhds a] with w c;exact (WM (i.le c)).trans (d ⟨w,c⟩).symm
 exact (((e z a).contMDiffAt (V.isOpen.mem_nhds a)).congr_of_eventuallyEq g).contMDiffWithinAt
lemma U1{R S:(W o)->(W o)}{U:Opens (HN (W o))}{H:(W o)->(W o)}(b:JA L L ω H (U:Set (W o)))(a:EqOn (R∘H) S (U:Set (W o))):∃ f:((Bs R S).obj (op U):Type),∀ z:U,H z=(f.1 z).val:=by
 let f (z:U):{v:(W o) // R v=S z}:=⟨H z,a z.property⟩;let P:=Ca R S;have c:P.pred f:=λz=>⟨U,z.property,𝟙 _,H,b,λ_=>rfl⟩;exact ⟨⟨f,c⟩,λ_=>rfl⟩
lemma Qt{R S:(W o)->(W o)}(x:(W o))(g:((Bs R S).stalk x:Type)):∃ H:(W o)->(W o),Zq L L ω H x∧ R∘H =ᶠ[𝓝 x] S/\Cb x g H:=by
 have ⟨U,a,f,e⟩:=(Bs R S).exists_germ_eq g;have ⟨H,d,b⟩:=Jb f;refine ⟨H,(d x a).contMDiffAt (U.isOpen.mem_nhds a),?_,U,a,f,e,b⟩;filter_upwards[U.isOpen.mem_nhds a] with z c;exact (Xc R (b ⟨z,c⟩)).trans (f.1 ⟨z,c⟩).property
lemma In{R S:(W8 o)->(W8 o)}{x:(W8 o)}{H:(W8 o)->(W8 o)}(e:Zq L L ω H x)(d:R∘H =ᶠ[𝓝 x] S):∃ g:((Bs R S).stalk x:Type),Cb x g H:=by
 have h:=(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp e;have ⟨W,b,i,c⟩:=EX.mp (h.and d);let U:Opens (HN (W8 o)):=⟨W,i⟩;have ⟨f,j⟩:=U1 (U:=U) (R:=R) (S:=S)
  (λz a=>(b a).1.contMDiffWithinAt) (λz a=>(b a).2)
 exact ⟨(Bs R S).germ U x c f,U,c,f,rfl,j⟩
lemma Cb.value{R S:(W o)->(W o)}{x:(W o)}{g:((Bs R S).stalk x:Type)}{H:(W o)->(W o)}(h:Cb x g H):H x=(Y9 (Ca R S) x g).val:=by
 obtain ⟨U,b,f,rfl,a⟩:=h;rw[QJ];exact a ⟨x,b⟩
lemma Cb.eq_iff{R S:(W8 o)->(W8 o)}{x:(W8 o)}{g k:((Bs R S).stalk x:Type)}{H K:(W8 o)->(W8 o)}(y:Cb x g H)(A:Cb x k K):g=k↔H =ᶠ[𝓝 x] K:=by
 let F:=Bs R S;obtain ⟨U,p,f,rfl,n⟩:=y;obtain ⟨V,q,b,rfl,m⟩:=A;constructor;·intro l;have ⟨W,c,i,j,h⟩:=F.germ_eq x p q f b l;filter_upwards[W.isOpen.mem_nhds c] with z a;have w:=Xc (λs:(F.obj (op W):Type)=>(s.1 ⟨z,a⟩).val) h;exact (n ⟨z,i.le a⟩).trans (w.trans (m ⟨z,j.le a⟩).symm)
 ·intro h;have t:∀ᶠ z in 𝓝 x,z∈U/\z∈V/\H z=K z:=by filter_upwards[U.isOpen.mem_nhds p,V.isOpen.mem_nhds q,h] with z v hV l;exact ⟨v,hV,l⟩
  have ⟨W,e,u,c⟩:=EX.mp t;let d:Opens (HN (W8 o)):=⟨W,u⟩;let i:d ⟶ U:=homOfLE λ_ a=>(e a).1;let j:d ⟶ V:=homOfLE λ_ a=>(e a).2.1;have r:F.map i.op f=F.map j.op b:=by apply Xl;funext z;apply Xl;exact (n ⟨z,i.le z.property⟩).symm.trans ((e z.property).2.2.trans (m ⟨z,j.le z.property⟩))
  exact (F.germ_res_apply i x c f).symm.trans
   ((Xc (λs=>F.germ d x c s) r).trans (F.germ_res_apply j x c b))
local instance Ws:Xf o (W o):=Ad.chartedSpace
local instance W0:Xr L ω (W o):=Ad.isManifold
lemma Jy(x:(W o)):(Ah x).target=RU:=Ad.Jd _
lemma D9(x:(W o)):Ah x∈maximalAtlas L ω (W o):=subset_maximalAtlas (Xq (E5 x))
lemma Dg{H:(W o)->(W o)}{x:(W o)}(f:Zq L L ω H x):Xd o (Ax H x) (Ah x x):=by
 let a:=Ah x;let b:=Ah (H x);have d:=Zm (D9 x)
  (a.map_source (A9 x))
 have g:=AB (D9 (H x))
  (A9 (H x))
 have c:=a.left_inv (A9 x);have e:Zq L L ω b ((H∘a.symm) (a x)):=by rwa[comp_apply,c]
 exact (AC.mp
  (e.comp (a x) ((show Zq L L ω H (a.symm (a x)) by rwa[c]).comp _ d))).analyticAt
lemma Cl{H K:(W o)->(W o)}{x:(W o)}(i:X5 H x)(k:X5 K x)(h:H x=K x):Ax H x =ᶠ[𝓝 (Ah x x)] Ax K x↔H =ᶠ[𝓝 x] K:=by
 let a:=Ah x;let b:=Ah (H x);have e:=A9 x;have f:=b.open_source.mem_nhds (A9 (H x));constructor;·intro d;have g:=(a.continuousAt e).tendsto.eventually d;filter_upwards[g,a.open_source.mem_nhds e,i.tendsto.eventually f,k.tendsto.eventually (h▸f)] with z c m j l;change b (H (a.symm (a z)))=Ah (K x) (K (a.symm (a z))) at c;rw[a.left_inv m,<- h] at c;exact b.injOn j l c
 ·intro d;filter_upwards[(a.tendsto_symm e).eventually d] with z c;change b (H (a.symm z))=Ah (K x) (K (a.symm z));rw[<- h,c]
lemma Ho(F G:(W o)->(W o)){x:(W o)}(d:X5 G x):Ax (F∘G) x =ᶠ[𝓝 (Ah x x)]
  Ax F (G x)∘Ax G x:=by
 let a:=Ah x;let b:=Ah (G x);have e:=d.tendsto.comp (a.tendsto_symm (A9 x));filter_upwards[e.eventually (b.open_source.mem_nhds (A9 (G x)))] with w c;change G (a.symm w)∈b.source at c;change Ah (F (G x)) (F (G (a.symm w)))= Ah (F (G x)) (F (b.symm (b (G (a.symm w)))));rw[b.left_inv c]
lemma Ja{R S H:(W o)->(W o)}{x:(W o)}(a:X5 H x)(b:X5 R (H x))(c:X5 S x)(e:R (H x)=S x):Ax R (H x)∘Ax H x =ᶠ[𝓝 (Ah x x)]
  Ax S x↔R∘H =ᶠ[𝓝 x] S:=by
 have d:=Ho R H a;exact ⟨λh=>(Cl (b.comp a) c e).mp (d.trans h),λh=>d.symm.trans ((Cl (b.comp a) c e).mpr h)⟩
lemma Ou{L:o->o}{x y:(W o)}(f:Xd o L (Ah x x))(c:L (Ah x x)=Ah y y):∃ H:(W o)->(W o),Zq ZM ZM ω H x/\H x=y∧ Ax H x =ᶠ[𝓝 (Ah x x)] L:=by
 let a:=Ah x;let b:=Ah y;let H:=b.symm∘ L∘a;have l:=A9 x;have e:=A9 y;have g:=AB (D9 x) l;have i:=Zm (D9 y) (b.map_source e);have j:=c▸i;have d:H x=y:=by change b.symm (L (a x))=y;rw[c,b.left_inv e]
 refine ⟨H,j.comp x ((AC.mpr f.contDiffAt).comp x g),d,?_⟩;have h (z:o):z∈a.target:=by rw[Jy];trivial
 have k (z:o):z∈b.target:=by rw[Jy];trivial
 exact Zn λz=>by change Ah (H x) (b.symm (L (a (a.symm z))))=L z;rw[d,a.right_inv (h z),b.right_inv (k (L z))]
local instance Vt:Xf o (W o):=Ad.chartedSpace
local instance Wf:Xr L ω (W o):=Ad.isManifold
lemma Tf{R S:(W o)->(W o)}(U:Opens (HN (W o)))(h:HC (U:Set (W o)))(x:(W o))(hx:x∈U):Injective ((Bs R S).germ U x hx):=by
 intro f g i;have ⟨H,d,a⟩:=Jb f;have ⟨K,e,b⟩:=Jb g;have j:=(Cb.eq_iff
  (show Cb x ((Bs R S).germ U x hx f) H from
   ⟨U,hx,f,rfl,a⟩)
  (show Cb x ((Bs R S).germ U x hx g) K from
   ⟨U,hx,g,rfl,b⟩)).mp i
 have c:=C0 U.isOpen h.isPreconnected d e hx j;apply Xl;funext z;exact Xl ((a z).symm.trans ((c z.property).trans (b z)))
local instance V8:Xf o (W o):=Ad.chartedSpace
local instance Wm:Xr L ω (W o):=Ad.isManifold
lemma Ia{r s:Xe o}(hr:0<Ae r)(w:0<Ae s)(x:(W o))(y:{y:(W o) // Aa r y=Aa s x})(D:Ac r y ∣ Ac s x):let P:=Ca (Aa r) (Aa s)
 DY ({b:o // b^Ac r y=1} ≃
  {g:((AP P).presheaf.stalk x:Type) //
   Y9 P x g=y}):=by
 let R:=Aa r;let S:=Aa s;let P:=Ca R S;let F:=Bs R S;let Z:={b:o // b^Ac r y=1};have t:=Ad.B2 r.isCoprime_num_denom hr;have v:=Ad.B2 s.isCoprime_num_denom w;have ⟨L,M,I,Q⟩:=N0 hr w y.property D;have O (b:Z):∃ (H:(W o)->(W o)) (g:(F.stalk x:Type)),H x=y/\Zq ZM ZM ω H x/\Cb x g H∧ Ax H x =ᶠ[𝓝 (Ah x x)] L b:=by
  have ⟨i,A,B⟩:=M b b.property;have ⟨H,c,d,n⟩:=Ou A i;have T:=d.symm▸y.property;have C:Ax R (H x)∘Ax H x =ᶠ[𝓝 (Ah x x)]
   Ax S x:=by
   rw[d];exact (n.fun_comp (Ax R y)).trans B
  have E:=(Ja c.continuousAt t.continuousAt v.continuousAt T).mp C;have ⟨g,e⟩:=In c E;exact ⟨H,g,d,c,e,n⟩
 choose H g h c e j using O;let q (b:Z):{g:(F.stalk x:Type) // Y9 P x g=y}:=⟨g b,Xl ((e b).value.symm.trans (h b))⟩;refine ⟨CZ q ⟨?_,?_⟩⟩
 ·intro b f l;have U:=Xc X8 l;have G:=((e b).eq_iff (e f)).mp U;have N:=(Cl (c b).continuousAt (c f).continuousAt
   ((h b).trans (h f).symm)).mpr G
  exact Xl (I b f b.property f.property ((j b).symm.trans (N.trans (j f))))
 ·intro a;have ⟨K,k,u,m⟩:=Qt x a.val;have d:=m.value.trans (Xc X8 a.property);have l:=u.eq_of_nhds;have p:=(Ja k.continuousAt t.continuousAt v.continuousAt l).mpr u;rw[d] at p;have i:Ax K x (Ah x x)=Ah y y:=by rw[Cu,d]
  have ⟨b,V,J⟩:=Q _ i (Dg k) p;let z:Z:=⟨b,V⟩;refine ⟨z,Xl (((e z).eq_iff m).mpr ?_)⟩;exact (Cl (c z).continuousAt k.continuousAt
   ((h z).trans d.symm)).mp ((j z).trans J.symm)
lemma Te{r s:H o}(hr:0<Ae r)(j:0<Ae s)(h:∀ x y,Aa r y=Aa s x→ Ac r y ∣ Ac s x)(x:(W o)):DY (Fin (Ae r) ≃
  ((Bs (Aa r) (Aa s)).stalk x:Type)):=by
 let R:=Aa r;let S:=Aa s;let P:=Ca R S;let F:=Bs R S;let Y:={y:(W o) // R y=S x};let Z (y:Y):={c:o // c^Ac r y=1};let E (y:Y):=(Ia hr j x y (h x y y.property)).some;let e:(Σ y:Y,Z y) ≃ (F.stalk x:Type):=(Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv (λg=>Y9 P x g));let f:=A2 r.isCoprime_num_denom hr (S x);let:Fintype Y:=f.fintype;let (y:Y):YD (Ac r y):=⟨(Aw hr y).ne'⟩;have b (y:Y):DY (rootsOfUnity (Ac r y) o ≃ Z y):=by refine ⟨(rootsOfUnityEquivNthRoots o _).trans (Equiv.subtypeEquivRight λc=> ?_)⟩;exact Polynomial.mem_nthRoots (Aw hr y)
 let (y:Y):Fintype (Z y):= @Fintype.ofEquiv _ _ (GF _) (b y).some;have d (y:Y):RB (Z y)=Ac r y:=by rw[<- Nat.card_eq_fintype_card,<- Nat.card_congr (b y).some,Complex.card_rootsOfUnity]
 have a:=Cz hr (S x);rw[<- finsum_mem_def,AU _ f] at a;have i:RB (Σ y:Y,Z y)=Ae r:=by rw[Fintype.card_sigma];simp_rw[d];rw[<- a];exact (Finset.sum_subtype f.toFinset (λ_=>f.mem_toFinset) _).symm
 exact ⟨(Fintype.equivFinOfCardEq i).symm.trans e⟩
local instance V6:Xf o (W o):=Ad.chartedSpace
lemma I3[Xk (W o)]{r s:Xe o}(hr:0<Ae r)(c:0<Ae s)(a:∀ x y,Aa r y=Aa s x→ Ac r y ∣ Ac s x){x y:W o}(b:Aa r y=Aa s x):∃ H:W o->W o,Yl L L ω H/\H x=y∧ Aa r∘H=Aa s:=by
 let R:=Aa r;let S:=Aa s;let F:=Bs R S;let:AJ (W o):=Y7 o (W o);have d:=Sl F (Ae r)
  (λz=>(Te hr c a z).some) (Tf (R:=R) (S:=S))
 let e:=(Ia hr c x ⟨y,b⟩ (a x y b)).some;let g:=e ⟨1,one_pow _⟩;exact Ko x y
  ⟨g.val,Xc X8 g.property⟩ d
open Polynomial
local instance Wk:Xf o (W o):=Ad.chartedSpace
lemma Cd{H:W o->W o}(e:Yl L L ω H)(f:∃ x y,H x≠H y):∃ r:Xe o,0<Ae r/\Aa r=H:=by
 have ⟨P,Q,a,c,d⟩:=Bl e f;have b:=A6 a c;let r:=Az P Q;exact ⟨r,by rwa[Ij,B0 a b],(d.trans (Ba a c b)).symm⟩
lemma C6[Xk (W o)]{r s:Xe o}(hr:0<Ae r)(i:0<Ae s)(k:∀ x y,Aa r y=Aa s x→ Ac r y ∣ Ac s x){x y:W o}(m:Aa r y=Aa s x):∃ h:Xe o,0<Ae h/\Aa h x=y∧ Aa r∘Aa h=Aa s:=by
 have ⟨H,l,t,d⟩:=I3 hr i k m;have c:=Am i;have ⟨a,n⟩:=c W9;have ⟨b,p⟩:=c (W7 0);have j:H a≠H b:=by intro h;have e:=Xc (Aa r) h;rw[<- comp_apply (f:=Aa r) (g:=H),← comp_apply (f:=Aa r) (g:=H),d,n,p] at e;exact X7 0 e
 obtain ⟨q,u,rfl⟩:=Cd l ⟨a,b,j⟩;exact ⟨q,u,t,d⟩
lemma Hv{r s t:H o}(a:0<Ae s)(h:Aa r∘Aa s=Aa t):C7 r s=t:=by
 apply Em;rwa[Bc _ _ a.ne']
lemma Qo[Xk (W o)]{u g f e:Xe o}{ν μ:W o->O}(i:0<Ae u)(m:0<Ae g)(J:0<Ae e)(E:Semiconj (Aa u) (Aa g) (Aa f))(D:Ak g ν=ν)(s:∀ x,μ (Aa u x)=ν x*Ac u x)(v:∀ z,Ac e z=μ (Aa e z)):∃ c F:Xe o,0<Ae c/\Ae F=Ae g∧ Aa u∘Aa c=Aa e∧ Semiconj (Aa c) (Aa F) (Aa g)∧ Semiconj (Aa e) (Aa F) (Aa f)∧∀ z,Ac c z=ν (Aa c z):=by
 let x:W o:=W9;have ⟨y,I⟩:=Am i (Aa e x);have B (a b:W o) (h:Aa u b=Aa e a):Ac u b ∣ Ac e a:=by rw[v,<- h,s];exact FW _ _
 have ⟨c,d,_,j⟩:=C6 i J B I;have l (z:W o):Aa u (Aa c z)= Aa e z:=X9 j z;have n (z:W o):Ac c z=ν (Aa c z):=by have h:=Jq i d z;rw[Hv d j,v,<- l,s,Z3 (ν _)] at h;exact (Nat.eq_of_mul_eq_mul_left (Aw i _) h).symm
 let k:=C7 g c;have G:0<Ae k:=by rw[Cn _ d.ne'];exact Nat.mul_pos m d
 have t:=Bc g c d.ne';have A (a b:W o) (h:Aa c b=Aa k a):Ac c b ∣ Ac k a:=by rw[n,h,t,comp_apply,show k=C7 g c from rfl,Jq m d,n];apply (Bn m ν _ _).mp;rw[D]
 have ⟨w,H⟩:=Am d (Aa k x);have ⟨F,q,_,r⟩:=C6 d G A H;have p:Semiconj (Aa c) (Aa F) (Aa g):=X9 (r.trans t);have C:Ae F=Ae g:=by have h:=Xc Ae (Hv q r);rw[Cn _ q.ne',show k=C7 g c from rfl,Cn _ d.ne',Z3 (Ae g)] at h;exact Nat.eq_of_mul_eq_mul_left d h
 refine ⟨c,F,d,C,j,p,λz=> ?_,n⟩;rw[<- l,<- l,p z];exact E _
local instance Wg:Xf o (W o):=Ad.chartedSpace
lemma L8{r:H o}(hr:0<Ae r):∃ c:(W o),∀ z,Aa r z=c->Ac r z=1:=by have ⟨c,a⟩:=((Bi hr).image (Aa r)).exists_notMem;exact ⟨c,λz b=>FJ.mp λh=>a ⟨z,h,b⟩⟩
lemma Gq[Xk (W o)]{r s:Xe o}(hr:0<Ae r)(A:0<Ae s){H K:(W o)->(W o)}(c:Yl L L ω H)(d:Yl L L ω K)(h:Aa r∘H=Aa s)(u:Aa r∘K=Aa s){x:(W o)}(w:H x=K x)(f:Ac r (H x)=1):H=K:=by
 let y:{y:(W o) // Aa r y=Aa s x}:=⟨H x,X9 h x⟩;have q:Ac r y ∣ Ac s x:=by change Ac r (H x) ∣ Ac s x;simp[f]
 let e:=(Ia hr A x y q).some;have n:Aa r∘H =ᶠ[𝓝 x] Aa s:=h.eventuallyEq;have p:Aa r∘K =ᶠ[𝓝 x] Aa s:=u.eventuallyEq;have ⟨a,j⟩:=In (c x) n;have ⟨b,k⟩:=In (d x) p;let l:{g // Y9 (Ca (Aa r)
  (Aa s)) x g=y}:=⟨a,Xl j.value.symm⟩
 let m:{g // Y9 (Ca (Aa r)
  (Aa s)) x g=y}:=⟨b,Xl (k.value.symm.trans w.symm)⟩
 have i (z:{B:o // B^Ac r y=1}):z.val=1:=by simpa[y,f] using z.property
 have v:=Xc X8 (e.symm.injective
  (Xl ((i (e.symm l)).trans (i (e.symm m)).symm)))
 have t:=C0 FU CM
  c.contMDiffOn d.contMDiffOn (Z0 x) ((j.eq_iff k).mp v)
 exact funext λz=>t (Z0 z)
lemma Qs[Xk (W o)]{c:H o}(d:0<Ae c){μ:(W o)->O}(e:∀ z,Ac c z=μ (Aa c z)){x y:(W o)}(j:Aa c y=Aa c x):∃ m:H o,Ae m=1/\Aa m x=y∧ Aa c∘Aa m=Aa c:=by
 have i (a b:(W o)) (h:Aa c b=Aa c a):Ac c b ∣ Ac c a:=by rw[e,h,<- e]
 have ⟨m,g,k,f⟩:=C6 d d i j;have h:=Xc Ae (Hv g f);rw[Cn _ g.ne'] at h;exact ⟨m,Nat.eq_of_mul_eq_mul_left d (h.trans (HH _).symm),k,f⟩
lemma Q5(g:H o):(A0 g).num=g.num.map (t o)∧(A0 g).denom=g.denom.map (t o):=by
 have h:=Lk (Mm g.isCoprime_num_denom)
  ((LW g).map (t o))
 have a:Az g.num g.denom=g:=DZ g;rw[<- Go,a] at h;exact h
lemma Ej(g:H o):Ae (A0 g)=Ae g:=by have ⟨a,b⟩:=Q5 g;rw[Ij,a,b,Mn,Mn,Ij]
lemma Rx{g:H o}(f:0<Ae g)(z:W o):Ac (A0 g) (Ag z)=Ac g z:=by
 have b:=Bm f.ne' z;have ⟨e,d⟩:=Q5 g;have c (y:W o):Al (A0 g) (Ag y)=(Al g y).map (t o):=by
  cases y with
  | infty=>exact d
  | coe a=>
   change (A0 g).num-C ((t o) a)*(A0 g).denom=(g.num-C a*g.denom).map (t o)
   rw[LL,LK,MR,e,d]
 cases z with
 | infty=>
  change Ae (A0 g)-
   (Al (A0 g) (Aa (A0 g) (Ag W9))).natDegree= Ae g-(Al g (Aa g W9)).natDegree
  rw[Ej,b,c,Mn]
 | coe a=>
  change (Al (A0 g)
   (Aa (A0 g) (Ag (W7 a)))).rootMultiplicity
    ((t o) a)=(Al g (Aa g (W7 a))).rootMultiplicity a
  rw[b,c]
  exact (WO (LeftInverse.injective Xy) a).symm
lemma Bw:ZG Ag:=By
local instance V7:Xf o (W o):=Ad.chartedSpace
lemma Oc(e:W o ≃ₜ W o)(a:Yl L L ω e):Yl L L ω e.symm:=Db e a
lemma Qq{f g:o->o}{a:o}{n:O}(e:0<n)(c:Xd o f a)(d:Xd o g a)(h:∀ᶠ w in 𝓝 a,f w^n=g w^n):∃ b:o,b^n=1/\f =ᶠ[𝓝 a] (λw=>b*g w):=Fg e c d h
local instance Wd:Xf o (W o):=Ad.chartedSpace
lemma Nz{r:H o}(hr:0<Ae r):∃ c∈Au,∀ z,Aa r z=c->Ac r z=1:=by
 let b:Z->(W o):=λx=>W7 (x:o);have d:=Xh.comp EZ;have e:=(Bi hr).image (Aa r);obtain ⟨_,⟨a,rfl⟩,g⟩:=(FI d).exists_notMem_finite e;have f:b a∈Au:=by change W7 ((t o) (a:o))=W7 (a:o);simp
 exact ⟨b a,f,λz i=>FJ.mp λh=>g ⟨z,h,i⟩⟩
lemma Sj[Xk (W o)]{e:Xe o}(f:0<Ae e){ν:(W o)->O}(F:∀ z,ν (Ag z)=ν z)(n:∀ z,Ac e z=ν (Aa e z)):∃ m:Xe o,Ae m=1∧ let T:=Aa m∘Ag
  ZG T/\Semiconj (Aa e) T Ag/\∃ x,T x=x:=by
 let C:=A0 e;let d:=Aa e;have w:0<Ae C:=by rwa[Ej]
 have l (z:(W o)):Aa C z=Ag (d (Ag z)):=by have h:=Bm f.ne' (Ag z);rwa[Bw z] at h
 have v (z:(W o)):Ac C z=Ac e (Ag z):=by have h:=Rx f (Ag z);rwa[Bw z] at h
 have ⟨c,I,E⟩:=Nz f;have ⟨p,j⟩:=Am f c;change d p=c at j;have A (a b:(W o)) (J:d b=Aa C a):Ac e b ∣ Ac C a:=by rw[v,n b];change ν (d b) ∣ Ac e (Ag a);rw[J,l,F];exact dvd_of_eq (n _).symm
 have H:d p=Aa C (Ag p):=by rw[l,Bw,j];exact I.symm
 have ⟨m,i,K,B⟩:=C6 f w A H;let T:=Aa m∘Ag;have q:T p=p:=K;have g:=λz↦
  (X9 B (Ag z)).trans (Bm f.ne' z)
 have u:0<Ae (A0 m):=by rwa[Ej]
 have s:Yl ZM ZM ω (T∘T):=by
  have G:T∘T=Aa m∘Aa (A0 m):=by funext z;have h:=Bm i.ne' (Ag z);rw[Bw z] at h;exact Xc (Aa m) h.symm
  rw[G];exact (Ad.Bt m.isCoprime_num_denom i).comp
   (Ad.Bt (A0 m).isCoprime_num_denom u)
 have y:d∘(T∘T)= d:=by funext z;exact (g (T z)).trans ((Xc Ag (g z)).trans (Bw (d z)))
 have k:(T∘T) p=id p:=by simp[q]
 have t:=Gq f f s QY y rfl
  k (E _ ((Xc d k).trans j))
 have r:ZG T:=X9 t;have D:Injective (Aa m):=by intro a b L;apply Bw.injective;apply r.injective;change Aa m (Ag (Ag a))=Aa m (Ag (Ag b));rwa[Bw,Bw]
 exact ⟨m,B9 m i.ne' D,r,g,p,q⟩
local instance Vv:Xf o (W o):=Ad.chartedSpace
def Ap(d:H o):AH (JB (W o)) where
 carrier:={m | (∀ z,Aa d (m z)=Aa d z)∧ Yl L L ω m/\Yl L L ω m.symm}
 one_mem':=⟨λ_=>rfl,QY,QY⟩
 mul_mem' a b:=⟨λz=>(a.1 _).trans (b.1 z),a.2.1.comp b.2.1,b.2.2.comp a.2.2⟩
 inv_mem' {m} c:=⟨λz=>by simpa using (c.1 (m.symm z)).symm,c.2.2,c.2.1⟩
lemma Ap.contMDiff{a:H o}(m:Ap a):Yl L L ω (λz:(W o)=>m•z):=m.property.2.1
lemma Ap.projection{a:H o}(m:Ap a)(z:(W o)):Aa a (m•z)=Aa a z:=m.property.1 z
lemma Ap.ext{a:H o}{m n:Ap a}(h:∀ z:(W o),m•z=n•z):m=n:=Xl (RP h)
lemma Ap.Tj[Xk (W o)]{a:H o}(l:0<Ae a){μ:(W o)->O}(f:∀ z,Ac a z=μ (Aa a z)){x y:(W o)}(j:Aa a y=Aa a x):∃ m:Ap a,m•x=y:=by
 have ⟨d,i,k,h⟩:=Qs l f j;have c:0<Ae d:=by omega
 have b:=Ad.Bt d.isCoprime_num_denom c;let e:JB (W o):=CZ (Aa d)
  ⟨Cj i,Am c⟩
 let E:=e.toHomeomorphOfContinuousOpen b.continuous
  (F6 d.isCoprime_num_denom c)
 have g:=Oc E b;exact ⟨⟨e,X9 h,b,g⟩,k⟩
lemma Ap.finite[Xk (W o)]{a:H o}(b:0<Ae a):ER (Ap a):=by
 have ⟨c,d⟩:=L8 b;have ⟨x,g⟩:=Am b c;let:Fintype {y:(W o) // Aa a y=c}:=(A2 a.isCoprime_num_denom b c).fintype;let f (m:Ap a):{y:(W o) // Aa a y=c}:=⟨m•x,(Ap.projection m x).trans g⟩;refine MH f λm n e=> ?_;have h:=Gq b b (Ap.contMDiff m) (Ap.contMDiff n)
  (funext (Ap.projection m)) (funext (Ap.projection n))
  (Xc X8 e) (d _ (f m).property)
 exact Ap.ext (X9 h)
lemma Ap.exists_fixedPoint{e:H o}(m:Ap e):∃ z:(W o),m•z=z:=by
 have a:=m.val.injective;have ⟨d,_,b⟩:=Cd (Ap.contMDiff m)
  ⟨W9,W7 0,a.ne (X7 0)⟩
 have ⟨z,c⟩:=I2 d.isCoprime_num_denom d.denom_ne_zero;exact ⟨z,(X9 b z).symm.trans c⟩
lemma Gi[Xk (W o)]{e:Xe o}(f:0<Ae e){μ:(W o)->O}(r:∀ z,Ac e z=μ (Aa e z)){H K:(W o)->(W o)}(t:Yl L L ω H)(k:Yl L L ω K)(i:Surjective K)(g:Aa e∘H=Aa e∘K):∃! m:Ap e,∀ z,H z=m•K z:=by
 let n:=Aa e;have h:=(Am f).comp i;have ⟨c,y⟩:=L8 f;have ⟨x,G⟩:=h c;have ⟨a,A⟩:=h W9;have ⟨b,B⟩:=h (W7 0);have s:(n∘K) a≠(n∘K) b:=λD=>X7 0 (A.symm.trans (D.trans B));have I:=Ad.Bt e.isCoprime_num_denom f;have ⟨q,F,l⟩:=Cd (I.comp k) ⟨a,b,s⟩;have ⟨d,C⟩:=Ap.Tj f r (X9 g x);have w:=(Ap.contMDiff d).comp k;have p:=(funext λz=>Ap.projection d (K z)).trans l.symm;have u:=(X9 g x).trans G;have j:=Gq f F t w (g.trans l.symm) p
  C.symm (y _ u)
 refine ⟨d,X9 j,λm E=>Ap.ext λz=> ?_⟩;obtain ⟨v,rfl⟩:=i z;exact (E v).symm.trans (X9 j v)
local instance Wl:Xf o (W o):=Ad.chartedSpace
lemma Le{P V:o->o}{a:o}{n:O}(C:0<n)(y:Xd o P a)(hV:Xd o V a)(e:V a=a)(x:Yj (P · - P a) a=(n:ℕ∞))(A:P∘V =ᶠ[𝓝 a] P):DJ V a^n=1/\(DJ V a=1->V =ᶠ[𝓝 a] id):=by
 have ⟨u,b,_,f,j⟩:=Bb y x;have m:BW V (𝓝 a) (𝓝 a):=by simpa only[e] using hV.continuousAt.tendsto
 have B:∀ᶠ z in 𝓝 a,u (V z)^n=u z^n:=by filter_upwards[m.eventually j,j,A] with z g i c;change P (V z)=P z at c;rw[g,i] at c;exact ET c
 have r:Xd o u (V a):=by rwa[e]
 have ⟨t,D,d⟩:=Qq C (r.comp hV) b B;have v:=(r.differentiableAt.hasDerivAt.comp a hV.differentiableAt.hasDerivAt).deriv;have w:=(b.differentiableAt.hasDerivAt.const_mul t).deriv;have p:=d.deriv_eq;rw[v,w,e,Z3 t] at p;have l:=KH f p;refine ⟨l▸D,λh=> ?_⟩;have E:=l.symm.trans h;rw[E] at d;let k:=b.hasStrictDerivAt.localInverse _ _ _ f;have q:=b.hasStrictDerivAt.eventually_left_inverse f;filter_upwards[d,q,m.eventually q] with z s g i;rw[AV] at s;exact i.symm.trans ((Xc k s).trans g)
lemma L1[Xk (W o)]{r s:H o}(hr:0<Ae r)(w:0<Ae s){M:W o->W o}(b:Yl L L ω M)(i:Aa r∘M=Aa r)(u:Aa s∘M=Aa s){p:W o}(e:M p=p)(k:Nat.Coprime (Ac r p) (Ac s p)):M=id:=by
 let V:=Ax M p;let a:=Ah p p;have hV:=Dg (b p);have v:V a=a:=by rw[show V a=Ah (M p) (M p) from Cu M p,e]
 have d (q:H o) (c:0<Ae q)
  (h:Aa q∘M=Aa q):DJ V a^Ac q p=1/\(DJ V a=1->V =ᶠ[𝓝 a] id):=by
  have g:=Ad.B2 q.isCoprime_num_denom c;have f:=(Ja (b p).continuousAt g.continuousAt
   g.continuousAt (X9 h p)).mpr h.eventuallyEq
  rw[e] at f;exact Le (Aw c p)
   (Bh c p) hV v (A7 c p) f
 have x:=(d r hr i).1;have y:=(d s w u).1;have m:=k.gcd_eq_one▸Nat.dvd_gcd
  ((KA).mpr x) ((KA).mpr y)
 have l:DJ V a=1:=by simpa using (KA.mp m)
 have j:Ax id p =ᶠ[𝓝 a] id:=Zn λz=>(Ah p).right_inv (by rw[Jy];trivial);have t:=(Cl (b p).continuousAt JJ e).mp
  (((d r hr i).2 l).trans j.symm)
 have n:=C0 FU CM
  b.contMDiffOn QY.contMDiffOn (Z0 p) t
 exact funext λz=>n (Z0 z)
end
lemma Ld{c G f:H o}(k:0<Ae c)(q:0<Ae G)(j:0<Ae f){ν:W o->O}(l:Ak f ν=ν)(g:∀ x,Ac c x=ν (Aa c x))(h:Semiconj (Aa c) (Aa G) (Aa f))(x:W o):Nat.Coprime (Ac c x) (Ac G x):=by
 let y:=Aa c x;let a:=ν (Aa f y);let b:=Ac f y;let d:=a.gcd b;let m:=Ac c x;let n:=Ac G x;have p:=X9 l y;have s:m=a/d:=(g x).trans p.symm;have i:d*m=a:=by rw[s];exact Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
 have e:=Dl k q j h x;rw[g (Aa G x),h x] at e;change b*m=a*n at e;have r:b=d*n:=by apply Nat.eq_of_mul_eq_mul_right (Aw k x);change b*m=(d*n)*m;rw[e,<- i];ac_rfl
 apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right a (Aw j y));rw[<- Nat.gcd_mul_left,i,<- r,HH]
lemma Ng{G X:Type*}[LS G][ER G][MulAction G X]{F T:X->X}(c:G ≃* G)(a:G)(f:∀ g x,F (g•x)=c g•F x)(h:∀ x,F (T x)=a•T (F x)):∃ n:O,0<n/\(∀ g:G,Zx F^[n] (g• ·))/\Zx F^[n] T:=by
 let τ:JB (G × Bool):=
  {toFun:=λ(g,b)=>(if b then c g*a else c g,b)
   invFun:=λ(g,b)=>(c.symm (if b then g*a⁻¹ else g),b)
   left_inv:=by rintro ⟨g,b⟩;cases b<;>simp
   right_inv:=by rintro ⟨g,b⟩;cases b<;>simp }
 let C (y:G × Bool) (x:X):=y.1•(if y.2 then T x else x);have i (y:G × Bool) (x:X):F (C y x)=C (τ y) (F x):=by have ⟨g,b⟩:=y;cases b<;>simp[C,τ,f,h,XE]
 have e (n:O) (y:G × Bool) (x:X):F^[n] (C y x)=C (τ^[n] y) (F^[n] x):=by
  induction n with
  | zero=>rfl
  | succ n j=>
   rw[iterate_succ_apply',j,i,iterate_succ_apply',iterate_succ_apply']
 let n:=YP τ;have d (y:G × Bool):τ^[n] y=y:=by rw[<- Equiv.Perm.coe_pow,show τ^n=1 from PT τ];rfl
 refine ⟨n,orderOf_pos τ,⟨λg x=> ?_,λx=> ?_⟩⟩;·simpa[d,C] using e n (g,NE) x
 ·simpa[d,C] using e n (1,true) x
section
open scoped Manifold ContDiff
local instance Vf:Xf o (W o):=Ad.chartedSpace
lemma Rc[Xk (W o)]{c F f:H o}(h:0<Ae c)(e:0<Ae F){μ:(W o)->O}(r:∀ z,Ac c z=μ (Aa c z))(l:Semiconj (Aa c) (Aa F) (Aa f))(n:∀ z,Nat.Coprime (Ac c z) (Ac F z)):∃ w:Ap c ≃* Ap c,∀ a z,Aa F (a•z)=w a•Aa F z:=by
 let G:=Ap c;let Φ:=Aa F;have m:=Ad.Bt F.isCoprime_num_denom e;have g:=Am e;have j (a:G):∃! b:G,∀ z,Φ (a•z)=b•Φ z:=by
  apply Gi h r (m.comp (Ap.contMDiff a)) m g;funext z;exact (l (a•z)).trans
   ((Xc (Aa f) (Ap.projection a z)).trans (l z).symm)
 let q (a:G):G:=(j a).exists.choose;have d (a:G) (z:(W o)):Φ (a•z)=q a•Φ z:=(j a).exists.choose_spec z;let i:G →* G:=
  {toFun:=q
   map_one':=Ap.ext λz=>by obtain ⟨x,rfl⟩:=g z;simpa using (d (1:G) x).symm
   map_mul':=λa b=>Ap.ext λz=>by
    obtain ⟨x,rfl⟩:=g z;calc
     q (a*b)•Φ x= Φ ((a*b)•x):=(d (a*b) x).symm
     _=(q a*q b)•Φ x:=by rw[XE,d a,d b,XE] }
 have k:=(injective_iff_map_eq_one i).mpr λa s=>by
  have ⟨z,t⟩:=Ap.exists_fixedPoint a;have v:=funext (Ap.projection a);have u:Φ∘(λp=>a•p)= Φ:=by funext p;exact (d a p).trans (show (i a:G)•Φ p= Φ p by rw[s,one_smul])
  exact Ap.ext λp=>(X9
   (L1 h e (Ap.contMDiff a) v u t (n z)) p).trans
   (one_smul G p).symm
 let:ER G:=Ap.finite h;exact ⟨MulEquiv.ofBijective i ⟨k,NL.mp k⟩,d⟩
lemma O6[Xk (W o)]{u g c b F m:Xe o}{μ:(W o)->O}(y:0<Ae g)(A:0<Ae b)(f:0<Ae F)(d:0<Ae m)(n:∀ z,Ac b z=μ (Aa b z))(s:A0 g=g)(t:Aa u∘Aa c=Aa b)(h:Semiconj (Aa c) (Aa F) (Aa g))(k:Semiconj (Aa c) (Aa m∘Ag) Ag):let T:=Aa m∘Ag
 ∃ a:Ap b,∀ z,Aa F (T z)=a•T (Aa F z):=by
 let T:=Aa m∘Ag;let Φ:=Aa F;let H:=Φ∘Aa m;let K:=Aa m∘Aa (A0 F);have e:0<Ae (A0 F):=by rwa[Ej]
 have p:=(Ad.Bt F.isCoprime_num_denom f).comp
   (Ad.Bt m.isCoprime_num_denom d)
 have q:=(Ad.Bt m.isCoprime_num_denom d).comp
   (Ad.Bt (A0 F).isCoprime_num_denom e)
 have l:=(Am d).comp
  (Am e)
 have i (z:(W o)):H (Ag z)= Φ (T z):=rfl;have j (z:(W o)):K (Ag z)=T (Φ z):=Xc (Aa m) (Bm f.ne' z);have r:Aa b∘H=Aa b∘K:=by rw[<- t];funext z;obtain ⟨x,rfl⟩:=Bw.surjective z;change Aa u (Aa c (H (Ag x)))= Aa u (Aa c (K (Ag x)));rw[i,j,h (T x),k x,k (Φ x),h x];apply Xc (Aa u);have w:=Bm y.ne' (Aa c x);rwa[s] at w
 have ⟨a,v⟩:=(Gi A n p q l r).exists;exact ⟨a,λz=>(i z).symm.trans ((v (Ag z)).trans (Xc (a• ·) (j z)))⟩
open Topology
local instance V9:Xf o (W o):=Ad.chartedSpace
lemma Nu{P L:o->o}{a:o}{n:O}(i:0<n)(E:Xd o P a)(S:Xd o (L∘P) a)(D:Yj (P · - P a) a=(n:ℕ∞)):Xd o L (P a):=by
 have ⟨u,b,j,c,F⟩:=Bb E D;let k:=b.hasStrictDerivAt.localInverse _ _ _ c;have m:Xd o k 0:=by simpa only[j] using b.analyticAt_localInverse c
 have p:k 0=a:=by
  simpa only[j] using (show k (u a)=a from
   (show k∘u =ᶠ[𝓝 a] id from b.hasStrictDerivAt.eventually_left_inverse c).eq_of_nhds)
 have K:BW k (𝓝 0) (𝓝 a):=by simpa only[p] using m.continuousAt.tendsto
 let g:=(L∘P)∘k;have J:=(show Xd o (L∘P) (k 0) by rwa[p]).comp m;have H:∀ᶠ w in 𝓝 (0:o),u (k w)=w:=by simpa only[j] using b.hasStrictDerivAt.eventually_right_inverse c
 have h:∀ᶠ w in 𝓝 (0:o),g w=L (P a+w^n):=by filter_upwards[K.eventually F,H] with w d M;change L (P (k w))=_;rw[d,M]
 have B (e:o) (N:e^n=1):(λw=>g (e*w)) =ᶠ[𝓝 0] g:=by
  have I:BW (e* ·) (𝓝 (0:o)) (𝓝 0):=by have s:X5 (e* ·) (0:o):=PL.mul JJ;simpa using s.tendsto
  filter_upwards[I.eventually h,h] with w Q R;rw[Q,R,JO,N,AV]
 have ⟨G,y,_,t⟩:=Mq J i B;have v:(λw:o=>L (P a+w)) =ᶠ[𝓝 0] G:=by
  let:YD n:=⟨i.ne'⟩;have C:Xj (λz:o=>z^n) (𝓝 0)= 𝓝 0:=by
   simpa only[ED i.ne'] using (NX n).isOpenMap.map_nhds_eq
    ((AL.pow n).continuousAt (x:=(0:o)))
  rw[<- C];exact (t.trans h).symm
 have l:Xd o (λw:o=>w-P a) (P a):=Ya.sub Xx;have A:Xd o G ((λw:o=>w-P a) (P a)):=by simpa using y
 have r:BW (λw:o=>w-P a) (𝓝 (P a)) (𝓝 0):=by simpa using l.continuousAt.tendsto
 have q:=GR (f:=λw:o=>w-P a) A l;apply q.congr;filter_upwards[r.eventually v] with w d;rw[EM,KQ] at d;exact d.symm
lemma K0{H:(W o)->(W o)}{x:(W o)}(c:X5 H x)(b:Xd o (Ax H x) (Ah x x)):Zq L L ω H x:=by
 have ⟨K,a,d,e⟩:=Ou b (Cu H x);exact a.congr_of_eventuallyEq
  ((Cl c a.continuousAt d.symm).mp e.symm)
lemma Ik{r s:Xe o}(hr:0<Ae r)(e:0<Ae s)(l:∀ x y,Aa r x=Aa r y→ Aa s x=Aa s y):∃ h:Xe o,0<Ae h∧ Aa h∘Aa r=Aa s:=by
 let R:=Aa r;let S:=Aa s;have c:=Am hr;let H (z:(W o)):=S ((c z).choose);have d:H∘R=S:=funext λz=>l _ z (c (R z)).choose_spec;have j:Xo R:=Ad.B2 r.isCoprime_num_denom hr;have t:Xo S:=Ad.B2 s.isCoprime_num_denom e;have q:=(F6 r.isCoprime_num_denom hr).isQuotientMap j c;have m:Xo H:=q.continuous_iff.mpr (d.symm▸t);have n:Yl L L ω H:=by
  intro y;obtain ⟨x,rfl⟩:=c y;apply K0 m.continuousAt;have i:=Ho H R (x:=x) j.continuousAt;rw[d] at i;have k:=(Bh e x).congr i;have h:=Nu (Aw hr x)
   (Bh hr x) k (A7 hr x)
  rwa[Cu] at h
 have f:Surjective H:=by apply Surjective.of_comp (g:=R);rw[d];exact Am e
 have ⟨a,u⟩:=f W9;have ⟨b,v⟩:=f (W7 0);have p:H a≠H b:=by rw[u,v];exact X7 0
 have ⟨h,A,w⟩:=Cd n ⟨a,b,p⟩;exact ⟨h,A,w.symm▸d⟩
open IsManifold
local instance Vo:Xf o (W o):=Ad.chartedSpace
local instance V5:Xr L ω (W o):=Ad.isManifold
lemma Jf{H K:(W o)->(W o)}{p:(W o)}(d:Zq L L ω H p)(e:Zq L L ω K p)(j:∃ᶠ z in 𝓝[≠] p,H z=K z):H =ᶠ[𝓝 p] K:=by
 have i:H p=K p:=by by_contra f;exact j (ZC ((d.continuousAt.ne_iff_eventually_ne e.continuousAt).mp f))
 rcases (Dg d).eventually_eq_or_eventually_ne
  (Dg e) with k | f
 ·exact (Cl d.continuousAt e.continuousAt i).mp k
 let a:=Ah p;have c:=A9 p;have l:BW a (𝓝[≠] p) (𝓝[≠] a p):=by refine GZ.mpr ⟨(a.continuousAt c).tendsto.mono_left ZC,?_⟩;filter_upwards[X0,ZC (a.open_source.mem_nhds c)] with z b g;exact λh=>b (a.injOn g c h)
 exfalso;apply j;filter_upwards[l.eventually f,ZC (a.open_source.mem_nhds c)] with z b g;change Ah (H p) (H (a.symm (a z)))≠ Ah (K p) (K (a.symm (a z))) at b;rw[<- i,a.left_inv g] at b;exact λh=>b (Xc (Ah (H p)) h)
lemma N5{r:H o}(hr:0<Ae r):Ag∘Aa r∘Ag=Aa (A0 r):=by funext z;have h:=Bm hr.ne' (Ag z);rw[Bw] at h;exact h.symm
lemma Ck{H:(W o)->(W o)}(e:Yl L L ω H)(c:Surjective H):Yl L L ω (Ag∘H∘Ag):=by
 have ⟨a,f⟩:=c W9;have ⟨b,g⟩:=c (W7 0);have d:H a≠H b:=by rw[f,g];exact X7 0
 obtain ⟨r,hr,rfl⟩:=Cd e ⟨a,b,d⟩;have h:0<Ae (A0 r):=by rwa[Ej]
 rw[N5 hr];exact Ad.Bt (A0 r).isCoprime_num_denom h
lemma Iu[Xk (W8 o)]{f m:Xe o}{γ:Z->o}(C:0<Ae f)(n:0<Ae m)(b0:ZE γ)(j:ZG (Aa m∘Ag))(u:∀ p,(Aa m∘Ag) p=p→ Aa f p∈W7 '' range γ)(D:∀ p,(Aa m∘Ag) p=p→∃ᶠ z in 𝓝[≠] p,(Aa m∘Ag) z=z)(O:∀ a:Ap f,∃ p,(Aa m∘Ag) p=p/\(Aa m∘Ag) (a•p)=a•p):∀ a:Ap f,∃ b:Ap f,∀ z,(Aa m∘Ag) (a•z)=b•(Aa m∘Ag) z:=by
 let T:=Aa m∘Ag;have x:ZG T:=j;let c:=Aa f;let H:=Ag∘ c∘T;have A:=Ad.Bt f.isCoprime_num_denom C;have l:=Ad.Bt m.isCoprime_num_denom n;have i:=Ck
  (A.comp l) ((Am C).comp
   (Am n))
 have ⟨U,S,_,X,Q,R⟩:=P3 b0;let e:=Ad.chart NE;let B:=e.symm∘ S∘e∘ c;have s:e∈maximalAtlas ZM ω (W8 o):=subset_maximalAtlas (Xq NE);have I {p:(W8 o)} (g:T p=p):H p=B p:=by have ⟨v,q,d⟩:=u p g;change W7 v= c p at d;change Ag (c (T p))=W7 (S (e (c p)));rw[g,<- d,show e (W7 v)=v from rfl,R v q];rfl
 have y (p:(W8 o)) (g:T p=p):H =ᶠ[𝓝 p] B:=by
  have ⟨v,q,d⟩:=u p g;change W7 v= c p at d;have V:=d▸Y6 v;have G:=(AB s V).comp p (A p);have J:Xd o S (e (c p)):=by rw[<- d,show e (W7 v)=v from rfl];exact Q v (X q)
  have F:=(AC.mpr J.contDiffAt).comp p G;have W (w:o):w∈e.target:=by rw[Ad.Jd];trivial
  have K:=(Zm s (W _)).comp p F;exact Jf (i p) K ((D p g).mono λ_ r=>I r)
 have E (a:Ap f):H∘(a• ·)=H:=by
  have ⟨p,hx,hy⟩:=O a;have M:H∘(a• ·) =ᶠ[𝓝 p] H:=by have h:=((Ap.contMDiff a p).continuousAt.tendsto).eventually (y (a•p) hy);filter_upwards[h,y p hx] with z r a0;have Y:=Xc (e.symm∘ S∘e) (Ap.projection a z);exact r.trans (Y.trans a0.symm)
  have L:=C0 FU CM
   (i.comp (Ap.contMDiff a)).contMDiffOn i.contMDiffOn (Z0 p) M
  exact funext λz=>L (Z0 z)
 have t (a:Ap f):Yl ZM ZM ω (λz:(W8 o)=>T (a•T z)):=by
  have N:=Ck
   ((Ap.contMDiff a).comp l)
   (a.val.surjective.comp (Am n))
  exact l.comp N
 intro a;let k:JB (W8 o):=⟨T,T,j,j⟩;let b:JB (W8 o):=k*a.val*k;have P (z:(W8 o)):c (b z)= c z:=by apply Bw.injective;have d:=X9 (E a) (T z);change Ag (c (T (a•T z)))=Ag (c (T (T z))) at d;rwa[x] at d
 refine ⟨⟨b,P,t a,t a⁻¹⟩,λz=> ?_⟩;change T (a•z)=T (a•T (T z));rw[x]
local instance Vw:Xf o (W o):=Ad.chartedSpace
lemma Kj[Xk (W8 o)]{u i d m:Xe o}{γ:Z->o}{μ:(W8 o)->O}(e0:ZE γ)(f0:0<Ae i)(f:0<Ae d)(hm:0<Ae m)(q:Aa u∘Aa i=Aa d)(F:SurjOn (Aa u) Au (W7 '' range γ))(M:∀ z,Ac d z=μ (Aa d z))(p:ZG (Aa m∘Ag))(a0:Semiconj (Aa i) (Aa m∘Ag) Ag)(X:∀ a:Ap d,∃ b:Ap d,∀ z,(Aa m∘Ag) (a•z)=b•(Aa m∘Ag) z):IsCircle (range γ):=by
 let T:=Aa m∘Ag;have W:ZG T:=p;let c:=Aa d;have r (z:(W8 o)):Aa u (Aa i z)= c z:=X9 q z;have I:=a0;let S:=Ag∘ c∘T;have H:0<Ae (A0 m):=by rwa[Ej]
 have L:0<Ae (A0 d):=by rwa[Ej]
 have G:S=Aa (A0 d)∘Aa (A0 m):=by funext z;have E:=Bm hm.ne' (Ag z);have jZ:=Bm f.ne' (T z);rw[Bw z] at E;change Ag (c (T z))=_;rw[<- jZ];exact Xc (Aa (A0 d)) E.symm
 have Y:=G.symm▸(Ad.Bt (A0 d).isCoprime_num_denom L).comp
   (Ad.Bt (A0 m).isCoprime_num_denom H)
 have D:=Am f;have l:Surjective S:=Bw.surjective.comp (D.comp p.surjective);have ⟨a,ha⟩:=l W9;have ⟨b,hb⟩:=l (W7 0);have R:S a≠S b:=by rw[ha,hb];exact X7 0
 have ⟨s,hs,j⟩:=Cd Y ⟨a,b,R⟩;have U (x y:(W8 o)) (e:c x= c y):Aa s x=Aa s y:=by have ⟨g,hg⟩:=Ap.Tj f M e;have ⟨k,B⟩:=X g;change ∀ z,T (g•z)=k•T z at B;rw[j,<- hg];change Ag (c (T (g•y)))=Ag (c (T y));rw[B];exact Xc Ag (Ap.projection k (T y))
 have ⟨h,hh,w⟩:=Ik f hs U;let A:=Ag∘Aa h;have n (z:(W8 o)):A (c z)= c (T z):=by change Ag (Aa h (c z))= c (T z);have e:=X9 (w.trans j) z;change Aa h (c z)=Ag (c (T z)) at e;rw[e,Bw]
 have J:ZG A:=by intro z;obtain ⟨x,rfl⟩:=D z;rw[n,n,W]
 have V:=J.injective.of_comp;have N:=B9 h hh.ne' V;refine Ih e0 (P:=h.num) (Q:=h.denom) N.le λt=> ?_;have ⟨v,hv,b0⟩:=F ⟨γ t,Xq t,rfl⟩;have ⟨z,C⟩:=Am f0 v;have K:=hv;have d0:=(X9 q z).symm.trans
  ((Xc (Aa u) C).trans b0)
 have c0:c (T z)= c z:=by rw[<- r (T z),<- r z,I z,C,K]
 change Aa h (W7 (γ t))=Ag (W7 (γ t));rw[<- d0];exact (X9 (w.trans j) z).trans (Xc Ag c0)
open Polynomial
lemma Dh{m:Xe o}(J:Ae m=1)(i:(Aa m∘Ag) (W7 0)=W9)(k:(Aa m∘Ag) W9=W7 0)(D:∃ p,(Aa m∘Ag) p=p):∃ c:Z,0<c/\∀ z:o,z≠0→(Aa m∘Ag) (W7 z)= W7 ((c:o)/(Xa o) z):=by
 let P:=m.num;let Q:=m.denom;have B:max P.natDegree Q.natDegree=1:=J;have t:evalRat P Q (W7 0)=W9:=by change evalRat P Q (W7 ((Xa o) (0:o)))=W9 at i;simpa only[NU] using i
 have f:evalRat P Q W9=W7 0:=k;have G:Q.eval 0=0:=by by_contra h;have y:W7 (P.eval 0/Q.eval 0)=W9:=(Zg h).symm.trans t;exact Y6 _ y
 have ⟨q,b,r⟩:=CH
  ((Zh _ _).trans B.le:Q.natDegree<=1)
 have H:b=0:=by simpa[r] using G
 have g:Q=C q*X:=by simpa[H] using r
 have s:q≠0:=λh=>m.denom_ne_zero (show Q=0 by simp[g,h]);have u:Q.natDegree=1:=by rw[g,natDegree_C_mul s,natDegree_X]
 have F:P.natDegree=0:=by
  by_contra h;have n:P.natDegree=1:=by omega
  have x:P≠0:=by intro I;simp[I] at n
  change (if Q.natDegree<P.natDegree then W9 else
   if P.natDegree= Q.natDegree then W7 (P.leadingCoeff/Q.leadingCoeff)
   else W7 0)=W7 0 at f
  rw[u,n,Zg (YM _),EV rfl] at f;exact JK (Zl.mpr x)
   (Zl.mpr m.denom_ne_zero) (Xh f)
 let a:=P.coeff 0;have E:P=C a:=by simpa using LZ F.le
 have l (z:o) (e:z≠0):(Aa m∘Ag) (W7 z)= W7 ((a/q)/(Xa o) z):=by
  let w:=(Xa o) z;have d:w≠0:=λh=>e ((LeftInverse.injective Xy)
   (h.trans (NU (Xa o)).symm))
  change evalRat P Q (W7 w)=_;rw[E,g];change (if (C q*X).eval w=0 then W9 else
   W7 ((C a).eval w/(C q*X).eval w))=_
  rw[EL,IJ,IJ,SK,Zg (Zd s d)];exact Xc W7 (div_div a q w).symm
 have ⟨p,j⟩:=D;have v:p≠W9:=by rintro rfl;exact Y6 _ (k.symm.trans j)
 obtain ⟨z,rfl⟩:=Yc.mp v;have e:z≠0:=by rintro rfl;exact X7 _ (i.symm.trans j)
 have d:(Xa o) z≠0:=λh=>e ((LeftInverse.injective Xy)
  (h.trans (NU (Xa o)).symm))
 have A:a/q=(BT z:o):=by have h:=(CX d).mp (Xh ((l z e).symm.trans j));exact h.trans (NY z)
 exact ⟨BT z,SC.mpr e,λw d=>by rw[l w d,A]⟩
lemma On{f:Xe o}{c:o}(w:c≠0)(B:‖c‖≠1)(p:Zx (Aa f) (Zf (c* ·))):Ae f<=1:=by
 let F:=Aa f;let P:=f.num;let Q:=f.denom;have r:({z:o | Q.IsRoot z}∪{0}).Finite:=(Q.finite_setOfPred_isRoot f.denom_ne_zero).union (DF _);have ⟨x,k⟩:=r.exists_notMem;have I:x≠0:=λh=>k (Or.inr h);have u:=λh=>k (Or.inl h);let y:=P.eval x/Q.eval x;have b (n:O):F (W7 (c^n*x))=W7 (c^n*y):=by
  induction n with
  | zero=>
   simp
   exact Zg (show f.denom.eval x≠0 from u)
  | succ n H=>
   rw[pow_succ',Y8 c,Y8 c]
   exact (p (W7 (c^n*x))).trans (Xc (Zf (c* ·)) H)
 let A:=P-C (y/x)*X*Q;have v (n:O):A.IsRoot (c^n*x):=by
  have g:Q.eval (c^n*x)≠0:=by intro G;have j:=b n;rw[show F (W7 (c^n*x))=W9 from EV G] at j;exact X7 _ j
  have a:=Xh ((Zg g:F (W7 (c^n*x))= W7 (P.eval (c^n*x)/Q.eval (c^n*x))).symm.trans (b n));change A.eval (c^n*x)=0;simp only[A,ND,EL,IJ,SK,Y2];rw[(CX g).mp a];have E:(y/x)*(c^n*x)=c^n*y:=by field_simp
  rw[E]
 have l:A=0:=by
  by_contra D;have s:Injective (λn:O=>c^n*x):=by intro n m a;have e:=Xc norm (Z7 I a);simp at e;exact pow_right_injective₀ (Zw.mpr w) B e
  exact ((FI s).mono (range_subset_iff.mpr v)).not_finite
   (A.finite_setOfPred_isRoot D)
 have d:=Y2.mp l;have q:Q ∣ P:=by rw[d];exact FW _ _
 have i:Q.natDegree=0:=UY (f.isCoprime_num_denom.symm.isUnit_of_dvd q);have t:P.natDegree<=1:=by
  rw[d];calc
   _<=(C (y/x)*X).natDegree+Q.natDegree:=TI
   _<=(X:o[X]).natDegree+Q.natDegree:=Nat.add_le_add_right (YZ _ _) _
   _=1:=by simp[i]
 change max P.natDegree Q.natDegree<=1;rw[i,max_zero];exact t
local instance Vr:Xf o (W o):=Ad.chartedSpace
lemma F3{p q:W o}(h:p≠q):∃ e:CK L L (W o) (W o) ω,e (W7 0)=p/\e W9=q:=by
 have ⟨r,hr⟩:=((DF q).insert p).exists_notMem;have ⟨e,b,_,c⟩:=L9
  (λa:p=r=>hr (a▸GV p _)) h
  (λa:r=q=>hr (a.symm▸AO _ (DK q)))
 exact ⟨e,b,c⟩
lemma Ra{f:H o}(d:0<Ae f)(n:O):∃ g:H o,Ae g=Ae f^n∧ Aa g=(Aa f)^[n]:=by
 induction n with
 | zero=>exact ⟨EP,RatFunc.Wx,Sa⟩
 | succ n e=>
  have ⟨g,b,c⟩:=e
  have a:=b▸pow_pos d _
  refine ⟨C7 f g,?_,?_⟩
  ·rw[Cn _ a.ne',b,pow_succ']
  ·rw[Bc _ _ a.ne',c,iterate_succ']
local instance Vq:Xf o (W o):=Ad.chartedSpace
lemma Cy{e:JB (W o)}(d:Yl L L ω e)(f:Yl L L ω e.symm){m:H o}(g:Ae m=1):∃ r:H o,Ae r=1∧ Aa r∘Ag=e.symm∘(Aa m∘Ag)∘e:=by
 let C:=Ag∘e∘Ag;have h:0<Ae m:=by omega
 have c:=f.comp
  ((Ad.Bt m.isCoprime_num_denom h).comp
   (Ck d e.surjective))
 have a:=e.symm.injective.comp
  ((Cj g).comp
   (Bw.injective.comp (e.injective.comp Bw.injective)))
 have ⟨r,hr,b⟩:=Cd c
  ⟨W9,W7 0,a.ne (X7 0)⟩
 refine ⟨r,B9 r hr.ne' (b.symm▸a),?_⟩;rw[b];funext z;change e.symm (Aa m (Ag (e (Ag (Ag z)))))=_;rw[Bw];rfl
lemma I6{m n:Xe o}(hm:Ae m=1)(hn:Ae n=1)(hT:ZG (Aa m∘Ag))(X:ZG (Aa n∘Ag))(R:∃ p,(Aa m∘Ag) p=p)(Q:∃ p,(Aa n∘Ag) p=p)(F:∀ p,(Aa m∘Ag) p=p→(Aa n∘Ag) p≠p):∃ (e:CK ZM ZM (W8 o) (W8 o) ω) (c:o),c≠0/\‖c‖≠1∧ e.symm∘(Aa m∘Ag)∘(Aa n∘Ag)∘e= Zf (c* ·):=by
 let T:=Aa m∘Ag;let S:=Aa n∘Ag;have C:ZG T:=hT;have H:ZG S:=X;let L:=T∘ S;have f0:0<Ae m:=by omega
 have K:0<Ae n:=by omega
 have V:Yl ZM ZM ω L:=(Ad.Bt m.isCoprime_num_denom f0).comp
   (Ck
    (Ad.Bt n.isCoprime_num_denom K)
    (Am K))
 have U:Injective L:=C.injective.comp H.injective;have ⟨r,_,W⟩:=Cd V
  ⟨W9,W7 0,U.ne (X7 0)⟩
 have ⟨p,hp⟩:=I2 r.isCoprime_num_denom r.denom_ne_zero;have i0:T (S p)=p:=(X9 W p).symm.trans hp;let q:=T p;have A:S p=q:=(C (S p)).symm.trans (Xc T i0);have a0:T q=p:=C p;have Z:S q=p:=A▸H p;have j0:p≠q:=by intro k;exact F p k.symm (A.trans k.symm)
 have ⟨e,E,l⟩:=F3 j0;have ⟨m',d0,e0⟩:=Cy e.contMDiff e.symm.contMDiff hm;have ⟨n',g0,h0⟩:=Cy e.contMDiff e.symm.contMDiff hn;let f:=Aa m'∘Ag;let d:=Aa n'∘Ag;have j (z:(W8 o)):f z=e.symm (T (e z)):=X9 e0 z;have i (z:(W8 o)):d z=e.symm (S (e z)):=X9 h0 z;have M:e.symm p=W7 0:=(Xc e.symm E.symm).trans (e.symm_apply_apply _);have N:e.symm q=W9:=(Xc e.symm l.symm).trans (e.symm_apply_apply _);have v:f (W7 0)=W9:=by rw[j,E,<- show q=T p from rfl,N]
 have u:f W9=W7 0:=by rw[j,l,a0,M]
 have t:d (W7 0)=W9:=by rw[i,E,A,N]
 have s:d W9=W7 0:=by rw[i,l,Z,M]
 have ⟨x,O⟩:=R;have ⟨y,hy⟩:=Q;have P:f (e.symm x)=e.symm x:=by rw[j,e.apply_symm_apply];exact Xc e.symm O
 have k0:d (e.symm y)=e.symm y:=by rw[i,e.apply_symm_apply];exact Xc e.symm hy
 have ⟨a,ha,B⟩:=Dh d0 v u ⟨e.symm x,P⟩;have ⟨b,D,w⟩:=Dh g0 t s ⟨e.symm y,k0⟩;change ∀ z:o,z≠0->f (W7 z)=W7 ((a:o)/(Xa o) z) at B;change ∀ z:o,z≠0->d (W7 z)=W7 ((b:o)/(Xa o) z) at w;have b0:a≠b:=by
  intro k;have Y (z:(W8 o)):f z=d z:=by
   cases z with
   | infty=>exact u.trans s.symm
   | coe z=>
    by_cases g:z=0
    ·exact g.symm▸v.trans t.symm
    ·rw[B z g,w z g,k]
  apply F x O;apply e.symm.injective;have J:=(i (e.symm x)).symm.trans ((Y (e.symm x)).symm.trans P);rw[e.apply_symm_apply] at J;exact J
 let c:o:=(↑(a/b):o);have I:0<a/b:=OU ha D;refine ⟨e,c,JV.mpr I.ne',?_,?_⟩;·rw[show ‖c‖=a/b by rw[IE,DV,Z2 I]];exact λh=>b0 ((CX D.ne').mp h |>.trans (AV b))
 ·funext z;have G:f (d z)=Zf (c* ·) z:=by
   cases z with
   | infty=>rw[s,v];rfl
   | coe z=>
    by_cases g:z=0
    ·subst z;rw[t,u];exact Xc W7 (NV c).symm
    ·have c0:(b:o)≠0:=JV.mpr D.ne';have l0:(Xa o) z≠0:=λh=>g
      ((LeftInverse.injective Xy) (h.trans (NU (Xa o)).symm))
     rw[w z g,B _ (JK c0 l0)];apply Xc W7;change (a:o)/(Xa o) ((b:o)/(Xa o) z)=c*z;rw[NT,AQ,Xy,show c=(a:o)/(b:o) from SE _ _];field_simp
  rw[j,i,e.apply_symm_apply] at G;exact G
lemma Hs{m n f:Xe o}(P:Ae m=1)(Q:Ae n=1)(U:2<=Ae f)(J:ZG (Aa m∘Ag))(H:ZG (Aa n∘Ag))(r:∃ p,(Aa m∘Ag) p=p)(q:∃ p,(Aa n∘Ag) p=p)(B:Zx (Aa f) (Aa m∘Ag))(A:Zx (Aa f) (Aa n∘Ag)):∃ p,(Aa m∘Ag) p=p/\(Aa n∘Ag) p=p:=by
 by_contra! u;have ⟨e,c,M,N,I⟩:=I6 P Q J H r q u;let F:=Aa f;let T:=Aa m∘Ag;let S:=Aa n∘Ag;let D:=Zf (c* ·);let G:=e.symm∘F∘e;have i:0<Ae f:=by omega
 have C:Yl ZM ZM ω G:=e.symm.contMDiff.comp
  ((Ad.Bt f.isCoprime_num_denom i).comp e.contMDiff)
 have k:Surjective G:=e.symm.surjective.comp
  ((Am i).comp e.surjective)
 have ⟨a,K⟩:=k W9;have ⟨b,L⟩:=k (W7 0);have t:G a≠G b:=by rw[K,L];exact X7 0
 have ⟨g,V,l⟩:=Cd C ⟨a,b,t⟩;have j (z:(W o)):e (D z)=T (S (e z)):=by have h:=Xc e (X9 I z).symm;change e (D z)=e (e.symm (T (S (e z)))) at h;rwa[e.apply_symm_apply] at h
 have d (z:(W o)):e (G z)=F (e z):=e.apply_symm_apply _;have s:Zx G D:=by intro z;apply e.injective;change e (G (D z))=e (D (G z));rw[d,j,j,d];exact (B (S (e z))).trans (Xc T (A (e z)))
 have R:=On M N (l.symm▸s);have O:Ae g=1:=by omega
 have E:=l▸Cj O;have w:Injective F:=by
  intro x y h;have v:G (e.symm x)=G (e.symm y):=by apply e.injective;change e (G (e.symm x))=e (G (e.symm y));rwa[d,d,e.apply_symm_apply,e.apply_symm_apply]
  exact e.symm.injective (E v)
 have:=B9 f i.ne' w;omega
local instance Vy:Xf o (W o):=Ad.chartedSpace
lemma Hw[Xk (W8 o)](L:C3)(N:∀ (m:Xe o),Ae m=1→ let T:=Aa m∘Ag
  ZG T->∀ p,T p=p->∃ᶠ z in 𝓝[≠] p,T z=z):¬ (type_of% @OMA.S_mo_116040.main):=by
 rintro ⟨P,Q,γ,V,hd,x,E,X,t,Z⟩;have ⟨u,g,f,j,ν,μ,hu,hg,hf,c,_,f0,e0,_,_,y,_,l0,k0,g0,hU,e⟩:=Og L V hd x E X t Z;have G:0<Ae g:=by omega
 have i0:0<Ae f:=by omega
 have ⟨n0,F,J,o0,w,M,A,K⟩:=Qo (by omega:0<Ae u) G c f0 l0 hU e;have ⟨m,q,h,l,p,I⟩:=Sj J g0 K;let T:=Aa m∘Ag;have i:0<Ae F:=by omega
 have r:0<Ae m:=by omega
 have ⟨σ,m0⟩:=Rc c i e A
  (Ld c i i0 k0 e A)
 have ⟨a,ha⟩:=O6 G c i r e e0 w M l;let:ER (Ap j):=Ap.finite c;have ⟨n,hn,b0,c0⟩:=Ng σ a m0 ha;have ⟨k,hk,H⟩:=Ra i n;have O:2<=Ae k:=by rw[hk];exact (by omega:2<=Ae F).trans (Nat.le_self_pow hn.ne' _)
 have D:=H.symm▸c0;have C (b:Ap j):Zx (Aa k) (b• ·):=H.symm▸b0 b;have Y (z:W8 o) (v:T z=z):Aa j z∈W7 '' range γ:=by have hR:=(l z).symm.trans (Xc (Aa n0) v);rw[<- X9 w z];exact y.mapsTo hR
 have a0 (b:Ap j):∃ z,T z=z/\T (b•z)=b•z:=by
  have ⟨s,hs,j0⟩:=Cy
   (Ap.contMDiff b) (Ap.contMDiff b⁻¹) q
  let S:=Aa s∘Ag;have d (z:W8 o):S z=b⁻¹•T (b•z):=X9 j0 z;have U:ZG S:=by intro z;rw[d (S z),d z,smul_inv_smul,show T (T (b•z))=b•z from h (b•z),inv_smul_smul]
  have R:∃ z,S z=z:=by refine ⟨b⁻¹•p,?_⟩;rw[d,smul_inv_smul,show T p=p from I]
  have W:Zx (Aa k) S:=by intro z;rw[d,d,C b⁻¹,D,C b]
  have ⟨z,v,h0⟩:=Hs q hs O
   h U ⟨p,I⟩ R D W
  have B:S z=z:=h0;rw[d] at B;refine ⟨z,v,?_⟩;simpa using Xc (b• ·) B
 have d0:=Iu c r x h
  Y (N m q h) a0
 exact E (Kj x J c r w
  y.surjOn e h l d0)
local instance Ve:Xf o (W o):=Ad.chartedSpace
lemma Pt(m:Xe o)(K:Ae m=1)(G:ZG (Aa m∘Ag))(p:W o)(L:(Aa m∘Ag) p=p):∃ᶠ z in 𝓝[≠] p,(Aa m∘Ag) z=z:=by
 let T:=Aa m∘Ag;by_cases h:∃ q,T q≠q
 ·have ⟨q,j⟩:=h;have ⟨e,r,v⟩:=F3 j.symm;have ⟨s,M,N⟩:=Cy
   e.contMDiff e.symm.contMDiff K
  let S:=Aa s∘Ag;have b (z:W o):S z=e.symm (T (e z)):=X9 N z;have n:S (W7 0)=W9:=by rw[b,r,<- v,e.symm_apply_apply]
  have l:S W9=W7 0:=by rw[b,v,show T (T q)=q from G q,<- r,e.symm_apply_apply]
  have a:S (e.symm p)=e.symm p:=by rw[b,e.apply_symm_apply,show T p=p from L]
  have ⟨c,_,i⟩:=Dh
   M n l ⟨e.symm p,a⟩
  change ∀ z:o,z≠0->S (W7 z)= W7 ((c:o)/(Xa o) z) at i;have D:e.symm p≠W9:=by intro d;rw[d,l] at a;exact Y6 _ a
  have ⟨z,k⟩:=Yc.mp D;rw[<- k] at a;have g:z≠0:=by rintro rfl;rw[n] at a;exact X7 _ a
  have H:(c:o)=BT z:=by
   rw[i z g] at a;have f:(Xa o) z≠0:=by simpa using g
   exact ((CX f).mp (Xh a)).trans (NY z)
  let w (t:Z):=z*PJ 0 1 t;have Q:Xo w:=by dsimp[w,PJ];fun_prop
  have B:w 0=z:=by simp[w,PJ]
  have E (t:Z):S (W7 (w t))=W7 (w t):=by
   have y:‖w t‖=‖z‖:=by simp[w]
   have f:=BC.mp (y▸BC.mpr g);rw[i _ f];apply Xc W7;rw[CX (show (Xa o) (w t)≠0 by simpa using f),NY,H,<- HA z,<- HA (w t),y]
  have I:BW (W7∘w) (𝓝[≠] 0) (𝓝[≠] (e.symm p)):=by
   refine GZ.mpr ⟨?_,?_⟩;·rw[<- k,<- B];exact (BP.comp Q).continuousAt.tendsto.mono_left ZC
   ·rw[<- k];have J:∀ᶠ t:Z in 𝓝[≠] 0,t∈Ioo (-VY) VY:=ZC (Ioo_mem_nhds (neg_neg_of_pos QA) QA);filter_upwards[J,X0] with t A O;intro d;apply O;rw[<- B] at d;exact eq_of_circleMap_eq AW (by
     rw[MG,VN];exact ⟨by linarith[A.1,QA],by linarith[A.2,QA]⟩)
     (KH g (Xh d))
  have C:BW e (𝓝[≠] (e.symm p)) (𝓝[≠] p):=by
   exact ((e.toHomeomorph.map_punctured_nhds_eq (e.symm p)).trans
    (Xc (λx=>𝓝[≠] x) (e.apply_symm_apply p))).le
  have F:∃ᶠ u in 𝓝[≠] (e.symm p),S u=u:=I.frequently (KC E);exact C.frequently (F.mono λu P↦
   e.symm.injective ((b u).symm.trans P |>.trans (e.symm_apply_apply u).symm))
 ·exact KC λq=>not_ne_iff.mp (λj=>h ⟨q,j⟩)
end
lemma Sv(b:C3):¬ (type_of% @OMA.S_mo_116040.main):=by
 rintro ⟨P,Q,γ,c,f,a,i,d,t,e⟩;have ⟨V,S,r,hV,g,k,j,h,hr,jU⟩:=Hj a;let:Xk (W o):=(Ip b c f a d hV g j k h r hr jU t e).1;exact Hw b Pt
  ⟨P,Q,γ,c,f,a,i,d,t,e⟩
end OMA.S_mo_116040
section
namespace TauCeti
open Complex Filter InnerProductSpace Metric MeasureTheory Real
lemma Ru{c w z:o}(h:‖w-c‖<=‖z-c‖):0<=Yp c w z:=by exact div_nonneg (IW.2 (by gcongr)) (by positivity)
lemma D0{c w:o}{s:Set o}(a:w∉s):Xg (Yp c w) s:=by refine ContinuousOn.div (by fun_prop) (by fun_prop) λz b=> ?_;simpa[Y2] using WD b a
lemma So{c w y:o}{R d:Z}(b:0<d)(a:w∈ZL c |R|)(hy:y∈sphere c |R|)(e:d<=dist w y):Yp c w y<=(R^2-‖w-c‖^2)/d^2:=by
 rw[HI,BI.1 hy,sq_abs,FX,← BQ y w,NC y w];refine div_le_div_of_nonneg_left (IW.2 ?_) (by positivity) (by gcongr);rw[<- sq_abs R];gcongr;exact UU.1 a
def A3(g:o->Z)(c:o)(R:Z)(w:o):Z:=circleAverage (Yp c w•g) c R
lemma Ch(g:o->Z)(c:o)(R:Z)(w:o):A3 g c R w=circleAverage (Yp c w•g) c R:=by rw[A3]
lemma I9{a b:o->Z}{c:o}{R:Z}{w:o}(e:Y4 a c R)(f:Y4 b c R)(g:w∉sphere c |R|):A3 (a+b) c R w= A3 a c R w+A3 b c R w:=by
 have d:=D0 (c:=c) g;rw[Ch,Ch,Ch];convert circleAverage_add (e.continuousOn_smul d) (f.continuousOn_smul d) using 1;congr 1;ext z;simp[mul_add]
@[simp] lemma M6(a:Z)(g:o->Z)(c:o)(R:Z)(w:o):A3 (a•g) c R w= a•A3 g c R w:=by
 simpa[Ch] using
  (LQ (a:=a) (f:=Yp c w•g) (c:=c) (R:=R))
lemma D1{g:o->Z}{c:o}{R:Z}(m:Y4 g c R):ZH (A3 g c R) (ball c R):=by
 let a:o->Z:=λz=>g (z+c);have e:Y4 a 0 R:=by
  have p:(λd:Z=>a (PJ 0 R d))=(λd:Z=>g (PJ c R d)):=by funext d;simp only[a,PJ];congr 1;ring
  simpa only[Y4,p] using m
 have n:Y4 (λb=>(a b:o)) 0 R:=by simp only[Y4,intervalIntegrable_iff] at e ⊢;exact Complex.ofRealCLM.integrable_comp e
 let F:o->o:=λw=>circleAverage
  (λb=>herglotzRieszKernel 0 w b•(a b:o)) 0 R
 have j:Xu o F (ball (0:o) R):=analyticOnNhd_circleAverage_herglotzRieszKernel_smul n;have q (z:o):A3 g c R z=A3 a 0 R (z-c):=by rw[Ch,<- circleAverage_map_add_const];simp only[a];congr 1;funext b;simp[HI]
 intro w f;have i:w-c∈ball (0:o) R:=by simpa[BQ] using f
 have l:(A3 g c R) =ᶠ[nhds w]
  λz=>(F (z-c)).re:=by
  filter_upwards[Yq.mem_nhds f] with z r;have h:z-c∈ball (0:o) R:=by simpa[BQ] using r
  rw[q,Ch,poissonKernel_eq_re_herglotzRieszKernel];exact (re_circleAverage_herglotzRieszKernel_smul e h).symm
 have k:Xd o (λz=>F (z-c)) w:=by convert (j (w-c) i).comp_sub c using 1;simp
 exact (Yr l).2 k.harmonicAt_re
@[simp] lemma Dt{c:o}{R:Z}{w:o}(d:w∈ball c |R|)(a:Z):A3 (λ_:o=>a) c R w=a:=by
 have b:ZH (λ_:o=>a) (ZL c |R|):=λ_ _=>TB a;rw[Ch];simpa using b.circleAverage_poissonKernel_smul d
@[simp] lemma Sd{c:o}{R:Z}{w:o}(b:w∈ball c |R|):circleAverage (Yp c w) c R=1:=by
 have a:Yp c w•(λ_:o=>(1:Z))=Yp c w:=by ext y;simp
 simpa only[Ch,a] using Dt b 1
lemma J5{g:o->Z}{c:o}{R:Z}{w:o}(f:Y4 g c R)(d:w∈ball c |R|)(a:Z):A3 g c R w-a= circleAverage (λy=>Yp c w y*(g y-a)) c R:=by
 have b:=D0 (c:=c) (FT.mp CI d);have h:=f.continuousOn_smul b;have e:Y4 (Yp c w•λ_:o=>a) c R:=Xz.circleIntegrable'.continuousOn_smul b;conv_lhs=>rw[<- Dt d a]
 rw[Ch,Ch,<- RW h e];congr 1;ext y;simp[WT]
lemma F9{a b:o->Z}{c:o}{R:Z}{w:o}(g:Y4 a c R)(h:Y4 b c R)(e:w∈ball c |R|)(i:∀ z∈sphere c |R|,a z<=b z):A3 a c R w<=A3 b c R w:=by
 have d:=D0 (c:=c) (FT.mp CI e);have j:∀ z∈sphere c |R|,(Yp c w•a) z<=(Yp c w•b) z:=by
  intro z f;exact X4 (i z f)
   (Ru ((LC.1 e).le.trans (BI.1 f).ge))
 exact FC (g.continuousOn_smul d) (h.continuousOn_smul d) j
lemma Rz{g:o->Z}{c w y z:o}{R C b a:Z}(j:0<a)(k:0<=b)(e:w∈ball c |R|)(hy:y∈sphere c |R|)(p:dist w z<=a/2)(h: |g y-g z| <= C)(l:dist y z<a-> |g y-g z| < b):|Yp c w y*(g y-g z)| ≤ b*Yp c w y+(R^2-‖w-c‖^2)/(a/2)^2*C:=by
 have d:=Ru ((LC.1 e).le.trans (BI.1 hy).ge);have f:0<=(R^2-‖w-c‖^2)/(a/2)^2:=by have n:=LC.mp e;exact div_nonneg (by nlinarith[Yg (w-c),sq_abs R]) (JP _)
 rw[abs_mul,II d];by_cases m:dist y z<a
 ·rw[Z3 b];exact (X4 (l m).le d).trans
   (VH (TZ f ((TT _).trans h)))
 ·have i:Yp c w y<=(R^2-‖w-c‖^2)/(a/2)^2:=So (EN j) (Xt e) hy (by linarith[LY y w z,NC y w]);exact (XT i h (TT _) f).trans
   (le_add_of_nonneg_left (TZ k d))
lemma He{g:o->Z}{c z:o}{R:Z}(d:Xg g (sphere c |R|))(n:z∈sphere c |R|):BW (A3 g c R) (XU z (ball c |R|)) (nhds (g z)):=by
 obtain ⟨C,t⟩:=(RG c |R|).exists_bound_of_continuousOn
  (d.sub Xz)
 have l:=(RG c |R|).uniformContinuousOn_of_continuous d;rw[Metric.uniformContinuousOn_iff] at l;rw[HK];intro b h;obtain ⟨j,k,p⟩:=l (b/2) (EN h);let B:o->Z:=λw=>(R^2-‖w-c‖^2)/(j/2)^2;have s:B z=0:=by
  have E:‖z-c‖= |R| :=by simpa using n
  simp[B,E]
 have r:BW (λw=>B w*C) (XU z (ball c |R|)) (nhds 0):=by
  have v:Xo (λw=>B w*C):=by fun_prop
  simpa[s] using (v.tendsto z).mono_left ZC
 have D:=r.eventually_lt_const (EN h);have A:∀ᶠ w in XU z (ball c |R|),dist w z<=j/2:=eventually_nhdsWithin_of_eventually_nhds (closedBall_mem_nhds z (EN k));filter_upwards[X0,D,A] with w e F q;have u:=D0 (c:=c) (FT.mp CI e);have x:Y4 (λy=>Yp c w y*(g y-g z)) c R:=(u.mul (d.sub Xz)).circleIntegrable';rw[CO,J5 d.circleIntegrable' e];calc
  |circleAverage (λy=>Yp c w y*(g y-g z)) c R| ≤ circleAverage (λy=> |Yp c w y*(g y-g z)|) c R:=abs_circleAverage_le_circleAverage_abs
  _<=circleAverage (λy=>b/2*Yp c w y+B w*C) c R:=FC x.fun_abs (by fun_prop) λy i↦
    Rz k (EN h).le e i q
     (by simpa using t y i) (by simpa[CO] using p y i z n)
  _=b/2+B w*C:=by have m:=OB (a:=b/2) (f:=Yp c w) (c:=c) (R:=R);simp only[EC,Sd e,HH] at m;rw[OR (by fun_prop) (by fun_prop),QK,m]
  _<b:=by linarith
lemma B1{g:o->Z}{c:o}{r:Z}(hr:0< r)(l:Xg g (sphere c r)):∃ H:o->Z,ZH H (ball c r)/\Xg H (ZL c r)∧ XN H g (sphere c r):=by
 classical
 let H (w:o):=if w∈ball c r then A3 g c r w else g w
 have h:Xg g (sphere c |r|):=by rwa[Z2 hr]
 have f:ZH H (ball c r):=λw a↦
  (Yr (Yd (Yq.mem_nhds a)
   λ_ e=>EV e)).2 (D1 h.circleIntegrable' w a)
 have b:XN H g (sphere c r):=λw a↦
  Zg (EQ.mp CI a)
 refine ⟨H,f,λw a=> ?_,b⟩;by_cases j:w∈ball c r;·exact (f.continuousOn.continuousAt (Yq.mem_nhds j)).continuousWithinAt
 ·have d:w∈sphere c r:=FH (x:=c) (ε:=r)▸⟨a,j⟩;have k:ball c r∪sphere c r=ZL c r:=by norm_num
  rw[<- k,FV,GD,b d];refine ⟨?_,?_⟩
  ·have i:=He h (show w∈sphere c |r| by rwa[Z2 hr]);rw[Z2 hr] at i;exact i.congr'
    (Yd X0 λ_ e=>(EV e).symm)
  ·exact (l w d).congr b (b d)
end TauCeti
namespace TauCeti
open Complex Filter Function InnerProductSpace Metric Set Topology Real
structure SubharmonicOn (u:o->Z) (U:Set o):Prop where
 continuousOn:Xg u U
 jG:∀ x∈U,∃ᶠ r in 𝓝[>] 0,u x<=circleAverage u x r
variable {u v w h:ℂ->ℝ} {U V:Set ℂ}
lemma SubharmonicOn.mono(b:SubharmonicOn u U)(a:V⊆U):SubharmonicOn u V:=⟨b.continuousOn.mono a,λx c=>b.jG x (a c)⟩
lemma _root_.InnerProductSpace.HarmonicOnNhd.Cc(a:ZH u U):SubharmonicOn u U:=by
 refine ⟨a.continuousOn,λx d=>PY ?_⟩;have ⟨h,g,b⟩:=Zs.mem_iff.mp
  ((UQ (f:=u)).mem_nhds (a x d))
 filter_upwards[HJ g] with r hr;have c:ZL x |r| ⊆ {y | HarmonicAt u y}:=by rw[Z2 hr.1];exact (X6 hr.2.le).trans b
 exact ((show ZH u (ZL x |r|) from λy e=>c e).circleAverage_eq).ge
lemma SubharmonicOn.congr(c:SubharmonicOn u U)(d:X1 U)(h:EqOn v u U):SubharmonicOn v U:=by
 refine ⟨c.continuousOn.congr h,λx a=> ?_⟩;have ⟨i,f,g⟩:=Zs.mem_iff.mp (d.mem_nhds a);refine ((c.jG x a).and_eventually (HJ f)).mono
  λr ⟨hr,b⟩=> ?_
 have e:sphere x |r| ⊆ U:=Xm.trans ((X6 (by simpa[Z2 b.1]
   using b.2.le)).trans g)
 rwa[h a,LA (h.mono e)]
lemma M9(h:∀ x∈U,∃ V,X1 V/\x∈V/\SubharmonicOn u (U∩V)):SubharmonicOn u U:=by
 refine ⟨FN λx a=> ?_,λx a=> ?_⟩;·have ⟨V,hV,c,b⟩:=h x a;exact ⟨V,hV,c,b.continuousOn⟩
 ·obtain ⟨V,-,c,b⟩:=h x a;exact b.jG x ⟨a,c⟩
lemma SubharmonicOn.Dq(c:SubharmonicOn v U)(d:X1 U)(f:Xg w U)(e:∀ y∈U,v y<=w y){x:o}(hx:x∈U)(g:w x=v x):∃ᶠ r in 𝓝[>] 0,w x<=circleAverage w x r:=by
 have ⟨k,i,j⟩:=Zs.mem_iff.mp (d.mem_nhds hx);refine ((c.jG x hx).and_eventually (HJ i)).mono
  λr ⟨hr,b⟩=> ?_
 have a:sphere x |r| ⊆ U:=Xm.trans ((X6 (by simpa[Z2 b.1]
   using b.2.le)).trans j)
 rw[g];exact hr.trans (FC (c.continuousOn.mono a).circleIntegrable'
  (f.mono a).circleIntegrable' λy h=>e y (a h))
lemma SubharmonicOn.sup(c:SubharmonicOn u U)(d:SubharmonicOn v U)(b:X1 U):SubharmonicOn (u ⊔ v) U:=by
 have a:=c.continuousOn.sup d.continuousOn;refine ⟨a,λx e=> ?_⟩;rcases le_total (v x) (u x) with h | h;·exact c.Dq b a (λ_ _=>MC) e (sup_eq_left.2 h)
 ·exact d.Dq b a (λ_ _=>KF) e (sup_eq_right.2 h)
lemma SubharmonicOn.const_smul(a:SubharmonicOn u U){c:Z}(b:0<=c):SubharmonicOn (c•u) U:=by
 refine ⟨a.continuousOn.const_smul c,λx d=>(a.jG x d).mono
  λr hr=> ?_⟩
 rw[LQ,Pi.smul_apply,EC,EC];exact X4 hr b
lemma SubharmonicOn.Qi(b:SubharmonicOn u U)(a:ZH h U)(i:X1 U):SubharmonicOn (u-h) U:=by
 refine ⟨b.continuousOn.sub a.continuousOn,λx g=> ?_⟩;have ⟨m,k,l⟩:=Zs.mem_iff.mp (i.mem_nhds g);refine ((b.jG x g).and_eventually (HJ k)).mono
  λr ⟨hr,e⟩=> ?_
 have d:ZL x |r| ⊆ U:=by rw[Z2 e.1];exact (X6 e.2.le).trans l
 have c {f:o->Z} (j:Xg f U):Y4 f x r:=(j.mono (Xm.trans d)).circleIntegrable';rw[RW (c b.continuousOn) (c a.continuousOn),(a.mono d).circleAverage_eq];exact sub_le_sub_right hr _
lemma Un(x:o)(r:Z):circleAverage (λz=>‖z‖^2) x r=‖x‖^2+r^2:=by
 let g (z:o):Z:=((2*t o x)*(z-x)).re;have b:ZH g (ZL x |r|):=λz _↦
  (show Xd o (λw=>(2*t o x)*(w-x)) z by fun_prop).harmonicAt_re
 have c:EqOn (λz:o=>‖z‖^2) (λz=>(‖x‖^2+r^2)+g z)
  (sphere x |r|):=by
  intro z e;have d:=BI.mp e;have a:=Complex.normSq_add (z-x) x;rw[KQ,AX,AX,AX,d,sq_abs] at a;change ‖z‖^2=‖x‖^2+r^2+g z;rw[a];simp only[g,PD,PC,Complex.re_ofNat,Complex.im_ofNat,PV,MG];ring
 rw[LA c,OR
  (GY _ _ _) (b.continuousOn.mono Xm).circleIntegrable',QK,b.circleAverage_eq]
 simp[g]
lemma SubharmonicOn.Jn(d:X1 U)(v:Bornology.IsBounded U)(K:SubharmonicOn u U)(L:Xg u (HG U))(E:ZH h U)(F:Xg h (HG U))(H:∀ x∈CR U,u x<=h x):∀ x∈HG U,u x<=h x:=by
 intro x m;by_contra! I;let w:=u-h;have l:=K.Qi E d;have M:=L.sub F;have N:0<w x:=sub_pos.mpr I;have j:=v.isCompact_closure;have ⟨B,s⟩:=j.exists_bound_of_continuousOn
  (show Xg (λz:o=>‖z‖^2) (HG U) by fun_prop)
 have t (z:o) (c:z∈HG U):‖z‖^2<=B:=(MA _).trans (s z c);let a:=w x/(2*(max B 0+1));have b:0<a:=OU N (by positivity);have A:a*B<w x:=by
  calc
   a*B<=a*max B 0:=X4 (AM _ _) b.le
   _<a*(2*(max B 0+1)):=mul_lt_mul_of_pos_left
    (by linarith[Zh B 0]) b
   _=w x:=FD _ (by positivity)
 let f (z:o):=w z+a*‖z‖^2;have k:Xg f (HG U):=M.add (show Xg (λz:o=>a*‖z‖^2) (HG U) by fun_prop);have ⟨z,c,p⟩:=j.exists_isMaxOn ⟨x,m⟩ k;have n:z∈U:=by by_contra J;have O:w z<=0:=XW.mpr (H z (d.frontier_eq▸⟨c,J⟩));have C:w x<=f x:=VH (by positivity);have D:f z<=a*B:=(add_le_of_nonpos_left O).trans (X4 (t z c) b.le);exact (C.trans ((p m).trans D)).not_gt A
 have ⟨T,Q,R⟩:=Zs.mem_iff.mp (d.mem_nhds n);have ⟨r,hr,g⟩:=((l.jG z n).and_eventually (HJ Q)).exists;have e:sphere z |r| ⊆ U:=Xm.trans ((X6 (by simpa[Z2 g.1]
   using g.2.le)).trans R)
 have G:Y4 (λy:o=>a*‖y‖^2) z r:=by fun_prop
 have i:circleAverage f z r<=f z:=circleAverage_mono_on_of_le_circle (k.mono (e.trans CE)).circleIntegrable'
   λy P=>p (CE (e P))
 have q:circleAverage (λy:o=>a*‖y‖^2) z r= a*(‖z‖^2+r^2):=by rw[<- EC,<- Un z r,<- OB];rfl
 rw[show f=λy=>w y+a*‖y‖^2 from rfl,OR (l.continuousOn.mono e).circleIntegrable' G,q] at i;have S:0<a*r^2:=UX b (pow_pos g.1 _);change _<=w z+a*‖z‖^2 at i;linarith
lemma SubharmonicOn.Hu{c:o}{r:Z}(i:SubharmonicOn u (ball c r))(e:Xg u (ZL c r))(g:ZH h (ball c r))(b:Xg h (ZL c r))(d:∀ z∈sphere c r,u z<=h z):∀ z∈ZL c r,u z<=h z:=by
 rcases lt_trichotomy r 0 with hr | rfl | hr;·simp[closedBall_eq_empty.mpr hr]
 ·simpa using d
 ·have a:=NA c hr.ne';have f:CR (ball c r)=sphere c r:=by rw[Yq.frontier_eq,a,FH]
  rw[<- a] at e b ⊢;exact i.Jn Yq isBounded_ball e g b (f.symm▸d)
end TauCeti
open Complex Function InnerProductSpace Metric Real Set Topology
variable {X ι R:Type*} [Xb X]
section MonoidWithZero
variable [SS R]
 {s:Set X} {u:ι->X->R} {l:Ys ι}
lemma IsPreconnected.If[PartialOrder R][XY R](q:IsPreconnected s)(p:∀ x∈s,∃ V∈𝓝[s] x,∃ C:R,0<C∧∀ᶠ i in l,∀ y∈V,u i y<=C*u i x/\u i x<=C*u i y){x y:X}(hx:x∈s)(hy:y∈s):∃ C:R,0<C/\∀ᶠ i in l,u i x<=C*u i y:=by
 let P (a b:X):=∃ C:R,0<C/\∀ᶠ i in l,u i a<=C*u i b;refine q.induction₂' P (λa k=> ?_) (λa b c _ _ _=> ?_) hx hy;·have ⟨V,hV,C,f,h⟩:=p a k;filter_upwards[hV] with b g;exact ⟨⟨C,f,h.mono λi d=>(d b g).2⟩,⟨C,f,h.mono λi d=>(d b g).1⟩⟩
 ·rintro ⟨A,e,m⟩ ⟨B,j,n⟩;refine ⟨A*B,?_,?_⟩;·exact UX e j
  ·filter_upwards[m,n] with i d o;simpa only[Y8] using d.trans (X4 o e.le)
lemma IsPreconnected.K2[LinearOrder R][XY R][MulPosMono R](n:IsPreconnected s){K:Set X}(E:IsCompact K)(a:K⊆s){p:X}(k:p∈s)(G:∀ᶠ i in l,0<=u i p)(c:∀ x∈s,∃ V∈𝓝[s] x,∃ C:R,0<C∧∀ᶠ i in l,∀ y∈V,u i y<=C*u i x/\u i x<=C*u i y):∃ C:R,1<=C/\∀ᶠ i in l,∀ x∈K,u i x<=C*u i p/\u i p<=C*u i x:=by
 let Q (t:R × ι) (x:K):=u t.2 x<=t.1*u t.2 p/\u t.2 p<=t.1*u t.2 x;have N (x:K):∀ᶠ z:(R × ι) × K in (atTop ×ˢ l) ×ˢ 𝓝 x,Q z.1 z.2:=by
  have ⟨V,hV,A,e,M⟩:=c x (a x.property);have ⟨B,_,U⟩:=n.If c (a x.property) k;have ⟨D,g,O⟩:=n.If c k (a x.property);have F:∀ᶠ y:K in 𝓝 x,(y:X)∈V:=by have h:=nhdsWithin_mono (x:X) a hV;rwa[nhdsWithin_eq_map_subtype_coe x.property] at h
  have b:=WQ (max (A*B) (D*A));filter_upwards[(b.prod_mk (G.and (M.and (U.and O)))).prod_mk F] with t d;have ⟨⟨f,m,L,W,P⟩,S⟩:=d;have ⟨b0,Y⟩:=L t.2 S;have H:u t.1.2 t.2<=(A*B)*u t.1.2 p:=by rw[Y8];exact b0.trans (X4 W e.le)
  have j:u t.1.2 p<=(D*A)*u t.1.2 t.2:=by rw[Y8];exact P.trans (X4 Y g.le)
  have w:=UX g e;have a0:=QZ λZ↦
   (VU w Z).not_ge (m.trans j)
  exact ⟨H.trans (AD ((AM ..).trans f) m),j.trans (AD ((Zh ..).trans f) a0)⟩
 let:VI K:=isCompact_iff_compactSpace.1 E;have q:∀ᶠ t:(R × ι) × K in (atTop ×ˢ l) ×ˢ 𝓝ˢ (univ:Set K),Q t.1 t.2:=isCompact_univ.mem_prod_nhdsSet_of_forall λx _=>N x;have o:=q.curry.mono λ_ d x=>d.self_of_nhdsSet x (Z0 x);have ⟨_,b,_,I,h⟩:=eventually_prod_iff.1 o;have ⟨C,v,r⟩:=((WQ (1:R)).and b).exists;exact ⟨C,v,I.mono λ_ J x T=>h r J ⟨x,T⟩⟩
end MonoidWithZero
namespace TauCeti
lemma Uz{u:o->Z}{a z:o}{r:Z}(hr:0< r)(n:ZH u (ZL a r))(m:∀ y∈ZL a r,0<=u y)(t:z∈ball a (r/2)):u z<=4*u a/\u a<=4*u z:=by
 have C:=JG (half_le_self hr.le) t;have D:z∈ball a |r| :=by rwa[Z2 hr]
 have p:Xg u (sphere a |r|):=by rw[Z2 hr];exact n.continuousOn.mono Xm
 have A:=(show ZH u (ZL a |r|) by rwa[Z2 hr]).circleAverage_eq;have s:=n.circleAverage_poissonKernel_smul C;have i (y:o) (b:y∈sphere a |r|):(1/3:Z)<=Yp a z y/\Yp a z y<=4:=by
  have d:‖y-a‖=r:=by simpa[Z2 hr] using BI.mp b
  have B:=LC.mp t;have x:‖y-z‖<=3*r/2:=by have h:=OW (y-a) (z-a);rw[FX,d] at h;linarith
  have g:r/2<=‖y-z‖:=by have h:=RH (y-a) (z-a);rw[FX,d] at h;linarith
  have j:0<‖y-z‖^2:=pow_pos ((EN hr).trans_le g) _;rw[HI,FX,d];constructor;·apply (IL j).2;nlinarith[sq_le_sq' (by linarith: -(3*r/2)<=‖y-z‖) x,sq_le_sq' (by linarith[Yg (z-a)]: -(r/2)<=‖z-a‖) B.le]
  ·apply (PM j).2;nlinarith[sq_le_sq' (by linarith: -‖y-z‖<=r/2) g,JP ‖z-a‖]
 have w:=D0 (c:=a) (FT.mp CI D);have l (c:Z):circleAverage (λy=>c*u y) a r=c*u a:=by
  simpa only[EC,A] using
   (OB (a:=c) (f:=u) (c:=a) (R:=r))
 have k (c:Z):Y4 (λy=>c*u y) a r:=(Xz.mul p).circleIntegrable';have q:=p.circleIntegrable'.continuousOn_smul w;have v:=FC (k (1/3)) q λy b↦
  AD (i y b).1
   (m y (Xm (by simpa[Z2 hr] using b)))
 have e:=FC q (k 4) λy b↦
  AD (i y b).2
   (m y (Xm (by simpa[Z2 hr] using b)))
 rw[l,s] at v;rw[l,s] at e;exact ⟨e,by linarith⟩
lemma K3{ι:Type*}{l:Ys ι}[l.NeBot]{F:ι->o->Z}{f:o->Z}{U:Set o}(p:X1 U)(g:∀ᶠ i in l,ZH (F i) U)(k:TendstoLocallyUniformlyOn F f l U):ZH f U:=by
 intro x H;have ⟨r,hr,d⟩:=Zs.mem_iff.mp (p.mem_nhds H);have G:=(KW p).mp k
  (ZL x r) d (AE x r)
 have s:sphere x |r| ⊆ U:=by rw[Z2 hr];exact Xm.trans d
 have q:=(k.continuousOn (g.mono λi a=>a.continuousOn).frequently).mono s;have E:f =ᶠ[𝓝 x] A3 f x r:=by
  filter_upwards[JY x hr] with z t;have c:z∈ball x |r| :=by rwa[Z2 hr]
  have B:BW (λi=>A3 (F i) x r z) l (𝓝 (A3 f x r z)):=by
   rw[HK];intro u I;have J:=OD.mp G (u/2) (EN I);filter_upwards[g,J] with i a D;have h:=(a.continuousOn.mono s).circleIntegrable';have j:=q.circleIntegrable';have e:=GY (u/2) x r;have n:=FT.mp CI c;have m (y:o) (b:y∈sphere x |r|):=VN.mp (CO (f y) (F i y)▸(D y (by rw[<- Z2 hr];exact Xm b)));have v:=F9 j (h.add e) c λy b=>by have C:=m y b;rw[Pi.add_apply];linarith
   have w:=F9 h (j.add e) c λy b=>by have C:=m y b;rw[Pi.add_apply];linarith
   rw[I9 h e n,Dt c] at v;rw[I9 j e n,Dt c] at w;rw[CO,VN];constructor<;>linarith
  have A:=g.mono λi a=>(a.mono d).circleAverage_poissonKernel_smul t;exact tendsto_nhds_unique (k.tendsto_at (d (Xt t)))
   ((tendsto_congr' A).mp B)
 exact (Yr E).2
  (D1 q.circleIntegrable' x (Zc hr))
lemma _root_.IsCompact.S1{K U:Set o}(m:IsCompact K)(n:X1 U)(p:IsPreconnected U)(c:K⊆U):∃ C,0<=C/\∀ u:o->Z,ZH u U->(∀ z∈U,0<=u z)→∀ x∈K,∀ y∈K,u x<=C*u y:=by
 rcases K.eq_empty_or_nonempty with rfl | ⟨i,g⟩;·exact ⟨0,GM,by simp⟩
 let F:={u:o->Z // ZH u U/\∀ z∈U,0<=u z};have r (a:o) (q:a∈U):∃ V∈𝓝[U] a,∃ C:Z,0<C∧∀ᶠ u:F in ⊤,∀ z∈V,u.val z<=C*u.val a/\u.val a<=C*u.val z:=by
  have ⟨D,e,f⟩:=Zs.mem_iff.mp (n.mem_nhds q);refine ⟨ball a (D/2),ZC (JY a (EN e)),4,by norm_num,TA.2 λu z B=> ?_⟩;exact Uz e (u.property.1.mono f)
   (λw t=>u.property.2 w (f t)) B
 have ⟨C,k,h⟩:=p.K2
  (u:=λu:F=>u.val) (l:= ⊤) m c (c g)
  (TA.2 λu=>u.property.2 i (c g)) r
 have b:=OY.trans k;refine ⟨C*C,TZ b b,?_⟩;intro u s j x v y A;have d:=TA.1 h (⟨u,s,j⟩:F);rw[Y8];exact (d x v).1.trans (X4 (d y A).2 b)
variable {ι:Type*} [SemilatticeSup ι] [DY ι] {F:ι->ℂ->ℝ} {U:Set ℂ}
lemma Gb(e:X1 U)(r:IsPreconnected U)(c:∀ i,ZH (F i) U)(b:∀ x∈U,PG λi=>F i x){cO:o}(j:cO∈U)(f:DW (range λi=>F i cO)):TendstoLocallyUniformlyOn F (λx=> ⨆ i,F i x) atTop U:=by
 refine (KW e).2 λK d q=> ?_;have ⟨C,B,k⟩:=(q.insert cO).S1 e r (insert_subset_iff.2 ⟨j,d⟩);have s:∀ m n,m<=n->∀ x∈K,F n x-F m x<=C*(F n cO-F m cO):=λm n t x a↦
  k (F n-F m) ((c n).sub (c m)) (λz v=>IW.2 (b z v t)) x
   (AO _ a) cO (GV _ _)
 have l:=tendsto_atTop_ciSup (b cO j) f;have g:∀ m n,∀ x∈K,F n x<=F m x+C*((⨆ i,F i cO)-F m cO):=by intro m n x a;have h:=s m (n ⊔ m) KF x a;have A:F (n ⊔ m) cO<= ⨆ i,F i cO:=XD f _;nlinarith[b x (d a) (MC:n<=n ⊔ m)]
 have p:∀ x∈K,DW (range λi=>F i x):=λx a↦
  ⟨_,forall_mem_range.2 λn=>g (EO ι) n x a⟩
 refine OD.2 λy w=> ?_;have u:∀ᶠ m in atTop,C*((⨆ i,F i cO)-F m cO)<y:=by
  have:BW (λm=>C*((⨆ i,F i cO)-F m cO)) atTop
   (𝓝 (C*((⨆ i,F i cO)- ⨆ i,F i cO))):=(XG.sub l).const_mul C
  exact this.eventually (gt_mem_nhds (by simpa using w))
 filter_upwards[u] with m D x a;rw[CO,II (IW.2 (XD (p x a) m))];linarith[ciSup_le λn=>g m n x a]
lemma Re(b:X1 U)(c:IsPreconnected U)(a:∀ i,ZH (F i) U)(e:∀ x∈U,PG λi=>F i x){cO:o}(f:cO∈U)(d:DW (range λi=>F i cO)):ZH (λx=> ⨆ i,F i x) U:=K3 b (.of_forall a)
  (Gb b c a e f d)
lemma E7{U:Set o}{u:o->Z}{a:o}(g:X1 U)(i:a∈U)(h:IsPreconnected U)(k:ZH u U)(c:IsMaxOn u U a):EqOn u (Function.const o (u a)) U:=by
 intro x d;let K:Set o:={x,a};have e:IsCompact K:=isCompact_singleton.insert x;have f:=insert_subset_iff.mpr ⟨d,JU.mpr i⟩;have ⟨C,_,j⟩:=e.S1 g h f;have b:=j ((λ_=>u a)-u) ((BR (u a)).sub k)
  (λz l=>IW.mpr (c l)) x (GV _ _) a
  (AO _ (DK _))
 simp only[Pi.sub_apply,RM,NV] at b;exact (c d).antisymm (XW.mp b)
end TauCeti
namespace TauCeti
open Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold
lemma Mr{u:o->o}{a:o}{n:O}(i:Xd o u a)(j:u a≠0)(c:0<n):∃ r:o->o,Xd o r a/\r a≠0∧∀ᶠ z in 𝓝 a,(r z)^n=u z:=by
 have ⟨b,d⟩:=DA (u a) c;have l:b≠0:=by intro g;exact j (d.symm.trans (by simp[g,Nat.ne_of_gt c]))
 have f:Xd o (λz:o=>z^n) b:=Ya.pow n;have e:DJ (λz:o=>z^n) b≠0:=by rw[(OH n b).deriv];exact Zd (Nat.cast_ne_zero.mpr (Nat.ne_of_gt c)) (Ye _ l)
 let R:o->o:=f.hasStrictDerivAt.localInverse _ _ _ e;have k:Xd o R (u a):=by simpa only[d] using f.analyticAt_localInverse e
 have m:∀ᶠ x in 𝓝 (u a),(R x)^n=x:=by simpa only[d] using f.hasStrictDerivAt.eventually_right_inverse e
 have h:=i.continuousAt.tendsto.eventually m;refine ⟨λz=>R (u z),k.comp i,?_,h⟩;intro g;exact j ((CA h).symm.trans
  (by simp[g,Nat.ne_of_gt c]))
lemma D4{h:o->o}{a:o}(l:Xd o h a)(p:¬ ∀ᶠ z in 𝓝 a,h z=h a):∃ (n:O) (e:o->o),0<n/\Xd o e a/\e a=0∧ DJ e a≠0/\∀ᶠ z in 𝓝 a,h z=h a+(e z)^n:=by
 have v:Xd o (λz=>h z-h a) a:=l.sub Xx;have q:¬ ∀ᶠ z in 𝓝 a,h z-h a=0:=by simpa only[Y2] using p
 have ⟨n,u,w,d,c⟩:=v.exists_eventuallyEq_pow_smul_nonzero_iff.mpr q;have b:0<n:=by
  by_contra b;have m:=Nat.eq_zero_of_not_pos b;have g:=CA c;have:u a=0:=by simpa[m] using g.symm
  exact d this
 have ⟨r,hr,s,t⟩:=Mr w d b;let e:o->o:=λz=>(z-a)*r z;have j:Xd o e a:=(Ya.sub Xx).mul hr;have k:e a=0:=by simp[e]
 have f:DJ e a=r a:=by have i:=((PP a).sub_const a).fun_mul hr.differentiableAt.hasDerivAt;simpa using i.deriv
 refine ⟨n,e,b,j,k,f▸s,?_⟩;filter_upwards[c,t] with z x y;calc
  h z=h a+(z-a)^n*u z:=(FF.mp x).trans (EM _ _)
  _=h a+(e z)^n:=by rw[JO,y]
lemma Eh{f:o->o}{a:o}(b:Xd o f a)(c:¬ ∀ᶠ z in 𝓝 a,f z=f a):Xj f (𝓝 a)= 𝓝 (f a):=b.continuousAt.tendsto.antisymm (b.eventually_constant_or_nhds_le_map_nhds_aux.resolve_left c)
lemma F7{f:o->o}{a:o}(c:Xd o f a)(b:DJ f a≠0):Xj f (𝓝 a)= 𝓝 (f a):=by
 apply Eh c;intro h;exact b ((RF a (f a)).congr_of_eventuallyEq h).deriv
lemma Pz{f:o->o}{U:Set o}(L:DifferentiableOn o f U)(q:X1 U)(B:InjOn f U){z:o}(m:z∈U):DJ f z≠0:=by
 have M:=L.analyticAt (q.mem_nhds m);have r:∀ᶠ w in 𝓝 z,w∈U:=q.mem_nhds m;have R:¬ ∀ᶠ w in 𝓝 z,f w=f z:=by
  intro h;have j:∀ᶠ w in 𝓝[≠] z,w∈U/\f w=f z/\w≠z:=by filter_upwards[r.filter_mono ZC,h.filter_mono ZC,X0] with w a k g;exact ⟨a,k,g⟩
  have ⟨w,a,k,g⟩:=j.exists;exact g (B a m k)
 have ⟨n,e,P,y,K,J,A⟩:=D4 M R;have Q:n=1:=by
  by_contra g;have N:1<n:=by omega
  let V:={w∈U | f w=f z+e w^n};have hV:=r.and A;have G:=K▸F7 y J;have p:=G▸UP hV;let c:=AR (2*VY*UD/n);have C:=OL n P.ne';have S:c≠1:=by simpa using C.pow_ne_one_of_pos_of_lt (l:=1) AW N
  have H:BW (λw:o=>c*w) (𝓝 0) (𝓝 0):=by have O:Xo (λw:o=>c*w):=Yk.mul AL;simpa using (O.continuousAt (x:=0)).tendsto
  have j:∀ᶠ w in 𝓝[≠] (0:o),w∈e '' V/\c*w∈e '' V/\w≠0:=by have E:∀ᶠ w in 𝓝[≠] (0:o),w∈e '' V:=ZC p;have F:∀ᶠ w in 𝓝[≠] (0:o),c*w∈e '' V:=ZC (H.eventually p);exact E.and (F.and X0)
  have ⟨w,⟨b,s,t⟩,⟨d,u,v⟩,a⟩:=j.exists;have i:f b=f d:=by rw[s.2,u.2,t,v,JO,C.pow_eq_one,AV]
  have I:=B s.1 u.1 i;exact S (Z7 a (by rw[AV,<- v,<- I,t]))
 have i:f =ᶠ[𝓝 z] (λw=>f z+e w):=by filter_upwards[A] with w a;simpa[Q] using a
 have D:=(y.differentiableAt.hasDerivAt.const_add (f z)).congr_of_eventuallyEq i;rwa[D.deriv]
lemma OpenPartialHomeomorph.Uo{e:ZD o o}(b:DifferentiableOn o e e.source):DifferentiableOn o e.symm e.target:=by
 intro w a;exact (e.hasDerivAt_symm a (Pz b e.open_source e.injOn (e.map_target a))
  (b.differentiableAt (e.open_source.mem_nhds (e.map_target a))).hasDerivAt)
   |>.differentiableAt.differentiableWithinAt
variable {X:Type*} [Xb X] [Xf ℂ X]
variable {e e':OpenPartialHomeomorph X ℂ} {x:X}
open IsManifold
lemma L4(a:e∈maximalAtlas L 1 X)(b:e'∈maximalAtlas L 1 X):DifferentiableOn o (e'∘e.symm) (e.symm ≫ₕ e').source:=by
 exact (((DR b).comp
  ((AK a).mono EB)
  Yv).contDiffOn).differentiableOn AW
lemma Um(a:e∈maximalAtlas L 1 X)(b:e'∈maximalAtlas L 1 X)(hx:x∈e.source)(c:x∈e'.source):Xd o (e'∘e.symm) (e x):=(L4 a b).analyticAt<|(e.symm ≫ₕ e').open_source.mem_nhds (e.toPartialEquiv.mem_symm_trans_source hx c)
end TauCeti
open scoped ContDiff Manifold
namespace TauCeti
variable {X:Type*} [Xb X]
lemma Fb[DQ X]{U:Set X}{p:X}(n:p∈CR U){t b:Set X}(o:NN t)(q:NN b)(j:Uᶜ ⊆ t∪b)(k:Uᶜ ∩ (t∩b)= ∅)(f:CR U∩b= ∅):Uᶜ ∩ b= ∅ :=by
 have g {x:X} (u:x∈b) (d:x∈HG U):x∈IK U:=of_not_not λe=>(Yu.1 f) x
   ⟨(⟨d,e⟩:x∈HG U \ IK U),u⟩
 have h:Uᶜ ∩ b=(IK U)ᶜ ∩ b:=by ext x;exact ⟨λa=>⟨λe=>a.1 (BS e),a.2⟩,λa=>⟨λc=>a.1 (g a.2 (CE c)),a.2⟩⟩
 have m:Uᶜ ∩ b=(HG U)ᶜ ∩ tᶜ :=by
  ext x;refine ⟨λa=>⟨λd=>a.1 (BS (g a.2 d)),λs=> ?_⟩,λa=> ?_⟩;·exact (Yu.1 k) x ⟨a.1,s,a.2⟩
  ·have c:x∉U:=λc=>a.1 (CE c);exact ⟨c,(j c).resolve_left a.2⟩
 have i:IsClopen (Uᶜ ∩ b):=⟨h▸DT.isClosed_compl.inter q,m▸isClosed_closure.isOpen_compl.inter o.isOpen_compl⟩;by_contra l;have r:=i.eq_univ (Set.nonempty_iff_ne_empty.mpr l);exact (Yu.1 f) p ⟨n,(r▸Z0 p:p∈Uᶜ ∩ b).2⟩
lemma Jm[DQ X]{U:Set X}(o:X1 U)(w:IsPreconnected (CR U)):IsPreconnected Uᶜ :=by
 rcases (CR U).eq_empty_or_nonempty with h | ⟨p,l⟩
 ·rcases frontier_eq_empty_iff.mp h with rfl | rfl;·simpa using CM
  ·simpa using isPreconnected_empty
 have j:CR U⊆Uᶜ :=λx c=>by rw[o.frontier_eq] at c;exact c.2
 rw[TG];intro t d e f g ⟨a,q,r⟩ ⟨b,s,v⟩;by_contra z;have i:=MF.1 z;have u:¬((CR U∩t).Nonempty/\(CR U∩d).Nonempty):=λ⟨m,n⟩=>by have ⟨x,c⟩:=TG.1 w t d e f (j.trans g) m n;exact (Yu.1 i) x ⟨j c.1,c.2⟩
 by_cases k:(CR U∩d).Nonempty
 ·have y:CR U∩t= ∅ :=MF.1 λh=>u ⟨h,k⟩;exact (Yu.1 (Fb l
   f e (by rwa[union_comm]) (by rwa[inter_comm d t]) y)) a ⟨q,r⟩
 ·exact (Yu.1 (Fb l
   e f g i (MF.1 k))) b ⟨s,v⟩
lemma Oj{s:Set X}(h:NN s){V:X->Set X}(f:∀ x∈s,V x∈𝓝 x)(g:∀ x∈s,V x \ {x}⊆sᶜ){w:Set X}(i:X1 w):X1 (w \ s∪{x | x∈s/\V x \ {x}⊆w}):=by
 refine Yz.2 λy a=> ?_;rcases a with a | ⟨b,c⟩;·exact FS ((i.inter h.isOpen_compl).mem_nhds a) subset_union_left
 ·refine FS (f y b) λz d=> ?_;rcases RL z y with rfl | e;·exact Or.inr ⟨b,c⟩
  ·exact Or.inl ⟨c ⟨d,e⟩,g y b ⟨d,e⟩⟩
lemma O9[DQ X]{s:Set X}(p:NN s)(A:IsDiscrete s)(h:∀ x∈s,∀ U∈𝓝 x,∃ V∈𝓝 x,V⊆U/\HC (V \ {x})):IsPreconnected sᶜ :=by
 have hV:∀ x∈s,∃ V∈𝓝 x,V \ {x}⊆sᶜ /\ HC (V \ {x}):=by intro x a;have ⟨u,g,q⟩:=NI.1 A x a;have k:=(q.symm▸DK x:x∈u∩s).1;have ⟨V,hV,t,w⟩:=h x a u (g.mem_nhds k);refine ⟨V,hV,λy e c=>e.2 ?_,w⟩;simpa[<- q] using QD (t e.1) c
 choose! V n f m using hV;rw[AF];intro u v g r o j;have C (x:X) (a:x∈s):V x \ {x}⊆u∨V x \ {x}⊆v:=AF.1 (m x a).isPreconnected u v g r
   ((f x a).trans o) (subset_empty_iff.1<|j▸NH _ (f x a))
 have B (x:X) (a:x∈s) (k:V x \ {x}⊆u) (D:V x \ {x}⊆v):XH:=by have ⟨z,l⟩:=(m x a).nonempty;exact (Yu.1 j) z ⟨f x a l,k l,D l⟩
 rcases AF.1 CM _ _
  (Oj p n f g)
  (Oj p n f r)
  (λy _=>by
   by_cases c:y∈s;·exact (C y c).imp (λh=>Or.inr ⟨c,h⟩) λh=>Or.inr ⟨c,h⟩
   ·exact (o c).imp (λh=>Or.inl ⟨h,c⟩) λh=>Or.inl ⟨h,c⟩)
  (by
   refine Yu.2 λy ⟨_,b,d⟩=> ?_;rcases b with b | b<;>rcases d with d | d;·exact (Yu.1 j) y ⟨b.2,b.1,d.1⟩
   ·exact (b.2 d.1).elim
   ·exact (d.2 b.1).elim
   ·exact B y b.1 b.2 d.2) with h | h
 ·exact Or.inl λy e=>((h (Z0 y)).resolve_right λi=>e i.1).1
 ·exact Or.inr λy e=>((h (Z0 y)).resolve_right λi=>e i.1).1
end TauCeti
namespace Complex.Uniformization
open Complex InnerProductSpace Real
lemma Gz{X Y:Type*}[Xb Y][Yw Y][BV X][HE Z X][ProperSpace X]{f:X->Y}{x:X}{s:Z}(b:0<s)(a:Xg f (ZL x s)):HG (f '' ball x s)=f '' ZL x s:=GQ
  (JH (FO Xt)
   ((AE x s).image_of_continuousOn a).isClosed)
  (by rw[<- NA x b.ne'] at a ⊢; exact a.image_closure)
structure Av (S:Type*) [Xb S] [Xf o S]
 [Xr L 1 S] (p:S) where
 chart:ZD S o
 jQ:chart∈Zz L 1 S
 mem_source:p∈chart.source
 jY:chart p=0
 lO:ZL (0:o) 2⊆chart.target
namespace Av
section Basic
variable {S:Type*} [Xb S] [Xf ℂ S] [Xr 𝓘(ℂ) 1 S]
variable {p:S} (d:Av S p)
def disc(r:Z):Set S:=d.chart.symm '' ball (0:o) r
def closedDisc(r:Z):Set S:=d.chart.symm '' ZL (0:o) r
def circle(r:Z):Set S:=d.chart.symm '' sphere (0:o) r
@[simp]
lemma symm_zero:d.chart.symm 0=p:=by rw[<- d.jY,d.chart.left_inv d.mem_source]
lemma closedBall_subset_target{r:Z}(hr:r<=2):ZL (0:o) r⊆d.chart.target:=(X6 hr).trans d.lO
lemma Bx{r:Z}(hr:r<=2):ball (0:o) r⊆d.chart.target:=Xt.trans (d.closedBall_subset_target hr)
lemma Gw{r:Z}(hr:r<=2):d.closedDisc r⊆d.chart.source:=λ_ ⟨_,a,h⟩=>h▸d.chart.map_target (d.closedBall_subset_target hr a)
lemma Ay(r:Z):d.disc r⊆d.closedDisc r:=FO Xt
lemma Cm(r:Z):d.circle r⊆d.closedDisc r:=FO Xm
lemma closedDisc_mono{r s:Z}(h:r<=s):d.closedDisc r⊆d.closedDisc s:=FO (X6 h)
lemma C9{r:Z}(hr:r<=2):d.disc r⊆d.chart.source:=(d.Ay r).trans (d.Gw hr)
lemma D6{r:Z}(hr:r<=2):X1 (d.disc r):=d.chart.symm.isOpen_image_of_subset_source Yq (d.Bx hr)
lemma Cr{r:Z}(hr:r<=2):IsCompact (d.closedDisc r):=(AE (0:o) r).image_of_continuousOn
  (d.chart.continuousOn_symm.mono (d.closedBall_subset_target hr))
lemma Fr{r:Z}(hr:r<=2):IsCompact (d.circle r):=(RG (0:o) r).image_of_continuousOn
  (d.chart.continuousOn_symm.mono
   (Xm.trans (d.closedBall_subset_target hr)))
lemma Cp{r:Z}(hr:0< r):p∈d.disc r:=⟨0,Zc hr,d.symm_zero⟩
lemma K6{s:Set o}(a:s⊆d.chart.target){x:S}:x∈d.chart.symm '' s↔x∈d.chart.source/\d.chart x∈s:=⟨λ⟨_,b,h⟩=>h▸⟨d.chart.map_target (a b),by rwa[d.chart.right_inv (a b)]⟩,λ⟨c,h⟩=>⟨d.chart x,h,d.chart.left_inv c⟩⟩
lemma Bz{r:Z}(hr:r<=2){x:S}:x∈d.disc r↔x∈d.chart.source/\‖d.chart x‖< r:=by rw[disc,d.K6 (d.Bx hr),Yb]
lemma Cg{r:Z}(hr:r<=2){x:S}:x∈d.closedDisc r↔x∈d.chart.source/\‖d.chart x‖<=r:=by rw[closedDisc,d.K6 (d.closedBall_subset_target hr),Yo]
lemma Dc{r:Z}(hr:r<=2){x:S}:x∈d.circle r↔x∈d.chart.source/\‖d.chart x‖=r:=by rw[circle,d.K6 (Xm.trans (d.closedBall_subset_target hr)),Xs]
lemma Hh{x:S}(hx:x∈d.chart.source):d.chart x=0↔x=p:=⟨λh=>by rw[<- d.chart.left_inv hx,h,d.symm_zero],λh=>h▸d.jY⟩
lemma Ue[Yw S]{r:Z}(a:0< r)(b:r<=2):HG (d.disc r)=d.closedDisc r:=Gz a
  (d.chart.continuousOn_symm.mono (d.closedBall_subset_target b))
lemma Tq[Yw S]{r:Z}(b:0< r)(a:r<=2):CR (d.disc r)=d.circle r:=by rw[(d.D6 a).frontier_eq,d.Ue b a];ext x;simp only[RT,d.Cg a,d.Bz a,d.Dc a];grind
end Basic
end Av
lemma E2{S:Type*}[Xb S][Xf o S][Xr L 1 S](p:S){W:Set S}(k:W∈𝓝 p):∃ d:Av S p,d.closedDisc 2⊆W:=by
 let c:=ZJ o p;have f:=ZI o p;have ⟨r,hr,i⟩:=Zs.mem_iff.mp<| NG ((c.continuousAt_symm (c.map_source f)).preimage_mem_nhds
   ((c.left_inv f).symm▸k)) (c.open_target.mem_nhds (c.map_source f))
 let s:o:=((r/2:Z):o);have m:=JV.mpr (EN hr).ne';let a:=((Homeomorph.mulLeft₀ s m).trans (KS (c p))).symm;let e:=c.trans a.toOpenPartialHomeomorph;have j:e∈Zz L 1 S:=by
  apply e.mem_maximalAtlas_of_contMDiffOn
  ·have l:Ym o 1 a:=by change Ym o 1 (λz=>s⁻¹*(z+ -(c p)));fun_prop
   exact (l.contMDiff.contMDiffOn (s:=univ)).comp
    ((DR (Xv p)).mono
     (show e.source⊆c.source from EB)) (mapsTo_univ _ _)
  ·exact (AK (Xv p)).comp
    ((by fun_prop:Ym o 1 λz=>s*z+c p).contMDiff.contMDiffOn.mono
     EB) Yv
 have g {z} (b:z∈ZL (0:o) 2):a.symm z∈ZL (c p) r:=by
  simpa[a,s,Z2 hr] using
   (by nlinarith[Yo.mp b]:r/2*‖z‖<=r)
 exact ⟨⟨e,j,⟨f,trivial⟩,by simp[e,a,KS],λ_ b=>⟨trivial,(i (g b)).2⟩⟩,λ_ ⟨_,b,h⟩=>h▸(i (g b)).1⟩
lemma Ok{S:Type*}[Xb S][Xf o S][Xr L 1 S][Yn S]{Z:Set S}(m:NN Z)(n:∀ z∈Z,∃ V∈𝓝 z,V∩Z={z}):IsPreconnected (Zᶜ : Set S):=TauCeti.O9 m
  (NI.mpr λz c↦
   let ⟨V,hV,g⟩:=n z c
   let ⟨W,j,k,u⟩:=EX.mp hV
   ⟨W,k,WL λ_↦
    ⟨λ⟨i,l⟩=>g▸⟨j i,l⟩,λh=>h▸⟨u,c⟩⟩⟩)
  λx _ _ f=>by
   have ⟨d,q⟩:=E2 x f;have b:ball (0:o) 1 \ {0}⊆d.chart.target:=EJ.trans (d.Bx Zo);have r:d.chart.symm '' (ball (0:o) 1 \ {0})=d.disc 1 \ {x}:=WL λy=>by simp only[d.K6 b,RT,d.Bz Zo,Yb,Y0,and_assoc];exact and_congr_right λt=>and_congr_right λ_=>by rw[d.Hh t]
   have p:cexp '' {z:o | z.re<0}=ball (0:o) 1 \ {0}:=WL λz↦
    ⟨λ⟨w,s,h⟩=>h▸⟨by simpa[Complex.norm_exp] using s,RN w⟩,λ⟨e,a⟩=>⟨WG z,by
      simpa[Complex.log_re] using SJ (Zw.mpr a)
       (Yb.mp e),UE a⟩⟩
   exact ⟨d.disc 1,(d.D6 Zo).mem_nhds (d.Cp BD),(d.Ay 1).trans ((d.closedDisc_mono Zo).trans q),r▸(p▸IsConnected.image ⟨⟨-1,by simp⟩,(convex_halfSpace_re_lt 0).isPreconnected⟩
     _ Complex.continuous_exp.continuousOn).image _
     (d.chart.continuousOn_symm.mono b)⟩
lemma J3{S:Type*}[Xb S][Xf o S][Xr L 1 S][Yw S][Yn S]{p:S}(d:Av S p){r:Z}(e:0< r)(f:r<2):IsPreconnected ((d.closedDisc r)ᶜ : Set S):=by
 have j: ⋃ s:Ioo r 2,(d.disc s.1)ᶜ = (d.closedDisc r)ᶜ :=WL λx=>by
  simp;refine ⟨λ⟨s,g,c⟩ b=>c (FO (EU g.1) b),λb=> ?_⟩;by_cases c:x∈d.chart.source;·simp only[d.Cg f.le,not_le] at b;exact ⟨min ‖d.chart x‖ ((r+2)/2),⟨by grind,by grind⟩,λh=>by grind [(d.Bz (by grind)).mp h]⟩
  ·exact ⟨(r+2)/2,⟨by grind,by grind⟩,λh=>c (d.C9 (by grind) h)⟩
 exact j▸isPreconnected_iUnion
  ⟨d.chart.symm 2,mem_iInter.mpr λ⟨s,_,a⟩ h=>by
   linarith[show (2:Z)<s by
    simpa[d.chart.right_inv (d.lO (show (2:o)∈ZL 0 2 by simp))]
     using ((d.Bz a.le).mp h).2]⟩
  λ⟨s,i,a⟩=>TauCeti.Jm
   (d.D6 a.le)<|d.Tq (e.trans i) a.le▸(isPreconnected_sphere (by simp) 0 s).image _
     (d.chart.continuousOn_symm.mono
      (Xm.trans (d.closedBall_subset_target a.le)))
end Complex.Uniformization
namespace Complex.Uniformization
open Complex Filter Function InnerProductSpace MeasureTheory Metric Real Set Topology
lemma Mz{u:o->Z}{g:o->o}{z:o}(e:HarmonicAt u (g z))(a:Xd o g z):HarmonicAt (u∘g) z:=by
 have ⟨r,hr,d⟩:=EH.mp (UQ u) (g z) e;have ⟨F,b,c⟩:=HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq d;exact (Yr<|Yd
  (a.continuousAt.preimage_mem_nhds (JY (g z) hr)) λ_ f=>c f).1
  ((b (g z) (Zc hr)).comp a).harmonicAt_re
lemma P5{u:o->Z}{g:o->o}{U V:Set o}(d:ZH u U)(b:Xu o g V)(c:MapsTo g V U):ZH (u∘g) V:=λz a=>Mz (d (g z) (c a)) (b z a)
lemma Gk{u:o->Z}{U:Set o}(d:Xg u U)(n:∀ x∈U,∃ R>0,ZL x R⊆U/\∀ s∈Ioo 0 R,∀ H:o->Z,ZH H (ball x s)->Xg H (ZL x s)→ EqOn H u (sphere x s)->u x<=H x):TauCeti.SubharmonicOn u U:=by
 refine ⟨d,λx q=>PY ?_⟩;have ⟨R,j,k,m⟩:=n x q;filter_upwards[HJ j] with r hr;have p:=Xm.trans ((X6 hr.2.le).trans k);have ⟨H,a,b,c⟩:=TauCeti.B1 hr.1 (d.mono p);have h:HarmonicContOnCl H (ball x r):=⟨a,NA x hr.1.ne'▸b⟩;have g:=h.circleAverage_poissonKernel_smul (Zc hr.1);have f:circleAverage (Yp x x•H) x r=circleAverage u x r:=by
  apply LA;rw[Z2 hr.1];intro z e;have l:=BI.mp e;have i:Yp x x z=1:=by rw[HI,RM,SB,ED WY,MG,MG,UO (Ye _ (l.trans_ne hr.1.ne'))]
  simp[i,c e]
 exact (m r hr H a b c).trans_eq (g.symm.trans f)
lemma Rj{u:o->Z}{g:ZD o o}{U V:Set o}(C:DifferentiableOn o g g.source)(hV:X1 V)(i:V⊆g.source)(n:MapsTo g V U)(e:TauCeti.SubharmonicOn u U):TauCeti.SubharmonicOn (u∘g) V:=by
 have t:=(TauCeti.OpenPartialHomeomorph.Uo C).analyticOnNhd g.open_target;refine Gk
  (e.continuousOn.comp (g.continuousOn.mono i) n) λx D=> ?_
 have ⟨R,B,f⟩:=Zs.mem_iff.mp (hV.mem_nhds D);refine ⟨R,B,f,λs d H w z A=> ?_⟩;have p:=(X6 d.2.le).trans f;have a:=p.trans i;have m:=g.continuousOn.mono a;have k:=g.isOpen_image_of_subset_source Yq (Xt.trans a);have c:=Gz d.1 m;have l:=c▸TD.mpr (a.trans g.mapsTo);have j:=c▸TD.mpr (p.trans n);have r:=GN (x:=x) d.1.le;simpa[g.left_inv (a r)] using (e.mono (CE.trans j)).Jn k
  (((AE x s).image_of_continuousOn m).isBounded.subset
   (FO Xt))
  (e.continuousOn.mono j)
  (P5 w (t.mono (CE.trans l))
   (by rintro _ ⟨y,b,rfl⟩;rwa[g.left_inv (a (Xt b))]))
  (z.comp (g.continuousOn_symm.mono l)
   (c▸by rintro _ ⟨y,b,rfl⟩;rwa[g.left_inv (a b)]))
  (λ_ q=>by
   rw[k.frontier_eq,c] at q;obtain ⟨⟨y,b,rfl⟩,v⟩:=q;simpa[g.left_inv (a b)] using
    (A (FH (x:=x) (ε:=s)▸⟨b,λh=>v ⟨y,h,rfl⟩⟩)).ge)
  (g x) (c▸⟨x,r,rfl⟩)
lemma Ow{f:o->o}{U:Set o}(b:X1 U)(a:Xu o f U):TauCeti.SubharmonicOn (λz=>‖f z‖) U:=by
 refine ⟨a.continuousOn.norm,λz g=> ?_⟩;let c:=t o (f z)/(‖f z‖:o);have d:‖c‖<=1:=by simpa[c] using div_le_one_of_le₀ GM (Yg (f z))
 exact (HarmonicOnNhd.Cc (u:=λw=>(c*f w).re) λw e↦
  (Xx.mul (a w e)).harmonicAt_re).Dq b
   a.continuousOn.norm (λw _=>(Complex.re_le_norm _).trans<| KI c (f w)▸VT (Yg _) d) g<|by
  rw[PN,Complex.conj_mul',<- SF,<- SE,SQ,sq];by_cases h:f z=0<;>simp
lemma Gv{u:o->Z}{c:o}{r M:Z}(hr:0< r)(C:TauCeti.SubharmonicOn u (ball c r \ {c}))(D:Xg u (ZL c r \ {c}))(s:∃ B:Z,∀ z∈ball c r \ {c},u z<=B)(y:∀ z∈sphere c r,u z<=M):∀ z∈ball c r \ {c},u z<=M:=by
 have ⟨B,q⟩:=s;intro z n;have k:=Zw.mpr (EY.mpr n.2);refine ge_of_tendsto (x:=𝓝[>] (0:Z))
  (by simpa using ((show Xo λε:Z=>M+ε*(CQ r-CQ ‖z-c‖) by fun_prop).tendsto 0).mono_left ZC)
  (SZ.mono λε (p:0<ε)=> ?_)
 let b:=min (‖z-c‖/2) (r*PI ((M-B)/ε));have f:0<b:=YN (EN k) (UX hr (LN _));have H:b<‖z-c‖:=(ME _ _).trans_lt (VP k);let A:=ball c r \ ZL c b;have i:X1 A:=Yq.sdiff KP;have g:HG A⊆ZL c r \ ball c b:=JH
  (sdiff_subset_sdiff Xt Xt)
  (KP.sdiff Yq)
 have d:=g.trans (sdiff_subset_sdiff_right (JU.mpr (Zc f)));have j:∀ w∈A,w≠c:=λ_ a h=>a.2 (h▸GN f.le);refine (C.mono (V:=A) λw a=>⟨a.1,j w a⟩).Jn
  (h:=λw=>M+ε*(CQ r-CQ ‖w-c‖))
  i (isBounded_ball.subset EJ) (D.mono d)
  (λw a=>(TB M).add (((TB _).sub
   ((Ya.sub Xx).harmonicAt_log_norm
    (EY.mpr (j w a)))).const_smul))
  (by fun_prop (disch:=exact λw a=>BC.mpr (EY.mpr (d a).2)))
  (λw a=> ?_) z (CE ⟨n.1,mt UU.mp H.not_ge⟩)
 have ⟨l,E⟩:=i.frontier_eq▸a;have ⟨F,G⟩:=g l;by_cases e:w∈ball c r
 ·have v:‖w-c‖=b:=BI.mp
   (FH (x:=c) (ε:=b)▸⟨FJ.mp λh=>E ⟨e,h⟩,G⟩)
  have t:=X4 ((Real.log_le_log f (NJ _ _)).trans_eq
   (by rw[Real.log_mul hr.ne' (LN _).ne',XM])) p.le
  rw[mul_add,mul_div_cancel₀ _ p.ne'] at t
  rw[v];linarith[q w ⟨e,(d l).2⟩]
 ·have m:w∈sphere c r:=FH (x:=c) (ε:=r)▸⟨F,e⟩;simpa[BI.mp m] using y w m
lemma Oh{u:o->Z}{c:o}{r:Z}(hr:0< r)(d:ZH u (ball c r \ {c}))(y:∃ B:Z,∀ z∈ball c r \ {c},|u z| <= B):∃ v:o->Z,ZH v (ball c r)/\EqOn v u (ball c r \ {c}):=by
 have ⟨B,s⟩:=y;have b:=EN hr;have e:ZL c (r/2) \ {c}⊆ball c r \ {c}:=sdiff_subset_sdiff_left (EU (VP hr));have l:=(sdiff_subset_sdiff_left Xt).trans e;have ⟨H,j,k,t⟩:=TauCeti.B1 b<| d.continuousOn.mono λz a=>e ⟨Xm a,λ(h:z=c)=>b.ne (by simpa[h] using a)⟩;have ⟨M,x⟩:=(AE c (r/2)).exists_bound_of_continuousOn k;have m:=(d.mono l).sub (j.mono EJ);have n:=(d.continuousOn.mono e).sub (k.mono EJ);have A:=Gv (M:=0) b
  (m.Cc.sup m.neg.Cc (Yq.sdiff AI))
  (n.sup n.neg)
  ⟨B+M,λz a=>by
   simpa only[Pi.sup_apply,Pi.neg_apply,Pi.sub_apply,<- abs_eq_max_neg] using
    (abs_sub (u z) (H z)).trans
     (IV (s z (l a)) (DV _▸x z (Xt a.1)))⟩
  λz a=>by simp[t a]
 refine ⟨λz=>if z=c then H c else u z,λz a=> ?_,λ_ a=>Zg a.2⟩;by_cases i:z=c
 ·subst i;refine (Yr<|Yd (JY z b) λw f=> ?_).2
   (j z (Zc b))
  by_cases g:w=z;·simp[g]
  ·obtain ⟨p,q⟩:u w<=H w/\H w<=u w:=by simpa using A w ⟨f,g⟩
   exact (Zg g).trans (DD p q)
 ·exact (Yr<|Yd (CL.mem_nhds i)
   λ_ f=>Zg f).2 (d z ⟨a,i⟩)
lemma R5{g:o->Z}{m M:Z}(n:Xg g (sphere (0:o) 1))(k:∀ b∈sphere (0:o) 1,m<=g b/\g b<=M){e h:o}(r:e∈sphere (0:o) (1/2:Z))(s:h∈sphere (0:o) (1/2:Z)):TauCeti.A3 g 0 1 e-TauCeti.A3 g 0 1 h≤(2/3:Z)*(M-m):=by
 have p:∀ {f:o->Z} (a:Z),Xg f (sphere (0:o) 1)→(∀ b∈sphere (0:o) 1,a<=f b)->∀ w∈sphere (0:o) (1/2:Z),(1/3:Z)*(circleAverage f 0 1-a)<=TauCeti.A3 f 0 1 w-a:=by
  intro f a v u w j;have i:Xg f (sphere (0:o) |(1:Z)|):=by simpa using v
  have q:w∈ball (0:o) |(1:Z)| :=by rw[OP,Yb,Xs.mp j];norm_num
  rw[TauCeti.J5 i.circleIntegrable' q a];conv_lhs=>rw[<- QK a 0 1,<- RW i.circleIntegrable'
   (GY a 0 1),<- EC,<- LQ]
  have l:=i.sub (Xz (c:=a));refine FC (Xz.smul l).circleIntegrable'
   ((TauCeti.D0 (disjoint_right.mp CI q)).mul
    l).circleIntegrable' λb d↦
   AD ?_ (IW.mpr (u b (by simpa using d)))
  rw[OP] at d;rw[Xs] at d j;have x:0<‖b-w‖:=by linarith[RH b w]
  rw[HI,MG,MG,d,j,div_le_div_iff₀ (by positivity) (by positivity)];nlinarith[OW b w]
 have t:=p (-M) (n.const_smul (-1:Z)) (λb d=>by simpa using (k b d).2) e r;simp only[LQ,TauCeti.M6,EC] at t;linarith[p m n (λb d=>(k b d).1) h s]
end Complex.Uniformization
namespace Complex.Uniformization
open Complex Filter Function InnerProductSpace Metric Real Set Topology
open scoped ContDiff Manifold
lemma Fs{S:Type*}[Xb S](e:ZD S o){U:Set S}(a:X1 U):X1 (e.symm ⁻¹' U∩e.target):=by
 rw[inter_comm];exact e.continuousOn_symm.isOpen_inter_preimage e.open_target a
def Jw(g:o->Z)(r:Z)(w:o):Z:=if ‖w‖< r then TauCeti.A3 g 0 r w else g w
lemma Ui{g:o->Z}{r:Z}(hr:0< r)(f:Xg g (ZL 0 r)):ZH (Jw g r) (ball 0 r)/\Xg (Jw g r) (ZL 0 r):=by
 have d:=Z2 hr;have h:=d.symm▸f.mono Xm;have e:ZH (Jw g r) (ball 0 r):=λz b↦
  (Yr<|Yd (Yq.mem_nhds b) λ_ a↦
   EV (Yb.mp a)).2<| TauCeti.D1 h.circleIntegrable' z
    (b)
 refine ⟨e,λz b=> ?_⟩;by_cases c:‖z‖< r
 ·exact (e.continuousOn.continuousAt
   (Yq.mem_nhds (Yb.mpr c))).continuousWithinAt
 ·rw[<- inter_union_sdiff (ZL 0 r) (ball 0 r),FV];refine ⟨?_,((f z b).mono EJ).congr
   (λ_ a=>Zg (mt Yb.mpr a.2)) (Zg c)⟩
  rw[GD,Jw,Zg c];exact ((TauCeti.He h<|by
   rw[d,Xs];exact (Yo.mp b).antisymm (OI.mp c)).mono_left<| nhdsWithin_mono _ (d.symm▸Yv)).congr'<| Yd X0 λ_ a↦
    (EV (Yb.mp a.2)).symm
section V1
variable {S:Type*} [Xb S] [Xf ℂ S]
def Aq(u:S->Z)(U:Set S):Prop:=∀ e∈Zz L 1 S,ZH (u∘e.symm) (e.symm ⁻¹' U∩e.target)
def Ao(u:S->Z)(U:Set S):Prop:=Xg u U∧∀ e∈Zz L 1 S,TauCeti.SubharmonicOn (u∘e.symm) (e.symm ⁻¹' U∩e.target)
lemma Aq.mono{u:S->Z}{U V:Set S}(c:Aq u U)(a:V⊆U):Aq u V:=λe b=>(c e b).mono (NH _ (preimage_mono a))
lemma Ao.mono{u:S->Z}{U V:Set S}(b:Ao u U)(a:V⊆U):Ao u V:=⟨b.1.mono a,λe c=>(b.2 e c).mono (NH _ (preimage_mono a))⟩
lemma Cx(c:Z)(U:Set S):Aq (λ_:S=>c) U:=λ_ _=>BR c
lemma Aq.add{u v:S->Z}{U:Set S}(b:Aq u U)(c:Aq v U):Aq (u+v) U:=λe a=>(b e a).add (c e a)
lemma Aq.sub{u v:S->Z}{U:Set S}(b:Aq u U)(c:Aq v U):Aq (u-v) U:=λe a=>(b e a).sub (c e a)
lemma Aq.neg{u:S->Z}{U:Set S}(b:Aq u U):Aq (-u) U:=λe a=>(b e a).neg
lemma Aq.const_smul{u:S->Z}{U:Set S}(b:Aq u U)(c:Z):Aq (c•u) U:=λe a=>(b e a).const_smul (c:=c)
lemma Ao.const_smul{u:S->Z}{U:Set S}(a:Ao u U){c:Z}(b:0<=c):Ao (c•u) U:=⟨a.1.const_smul c,λe d=>(a.2 e d).const_smul b⟩
lemma Aq.congr{u v:S->Z}{U:Set S}(b:X1 U)(d:Aq u U)(f:EqOn v u U):Aq v U:=λe c z a=>(Yr<| Yd ((Fs e b).mem_nhds a) λ_ g=>f g.1).2
  (d e c z a)
lemma Ao.congr{u v:S->Z}{U:Set S}(c:X1 U)(a:Ao u U)(b:EqOn v u U):Ao v U:=⟨a.1.congr b,λe d=>(a.2 e d).congr (Fs e c) λ_ f=>b f.1⟩
lemma Ao.sup{u v:S->Z}{U:Set S}(d:X1 U)(b:Ao u U)(c:Ao v U):Ao (u ⊔ v) U:=⟨b.1.sup c.1,λe a=>(b.2 e a).sup (c.2 e a) (Fs e d)⟩
lemma Da{u:S->Z}{U:Set S}(g:∀ x∈U,∃ e∈Zz L 1 S,x∈e.source/\HarmonicAt (u∘e.symm) (e x)):Aq u U:=λe c z a↦
 let ⟨e',d,b,f⟩:=g (e.symm z) a.1
 (Yr (f₂:=(u∘e'.symm)∘(e'∘e.symm))<| Yd ((e.symm.trans e').open_source.mem_nhds ⟨a.2,b⟩) λw h=>by
   simp only[comp_apply,e'.left_inv (show e.symm w∈e'.source from h.2)]).2<| Mz f<|by
   simpa[e.right_inv a.2] using TauCeti.Um c d (e.map_target a.2) b
lemma J7{u:S->Z}{U:Set S}(i:∀ x∈U,∃ V,X1 V/\x∈V/\V⊆U∧∃ e∈Zz L 1 S,V⊆e.source/\TauCeti.SubharmonicOn (u∘e.symm) (e '' V)):Ao u U:=⟨FN λx p↦
  let ⟨V,b,d,_,e,_,h,m⟩:=i x p
  ⟨V,b,d,(m.continuousOn.comp (e.continuousOn.mono (Yv.trans h))
   λy f=>⟨y,f.2,rfl⟩).congr λ_ f=>by simp[e.left_inv (h f.2)]⟩,λe k=>TauCeti.M9 λz j=>by
  have ⟨V,b,d,_,e',l,g,n⟩:=i (e.symm z) j.1;let W:=e.symm ⁻¹' V∩e.target;have c:=Fs e b;exact ⟨W,c,⟨d,j.2⟩,((Rj
   (TauCeti.L4 k l) c (λ_ a=>⟨a.2,g a.1⟩)
   (show MapsTo (e.symm.trans e') W (e' '' V) from λw a=>⟨e.symm w,a.1,rfl⟩)
   n).congr c λ_ a=>by simp only[comp_apply,OpenPartialHomeomorph.trans_apply,e'.left_inv (g a.1)]).mono Yv⟩⟩
variable [Xr 𝓘(ℂ) 1 S]
lemma Aq.continuousOn{u:S->Z}{U:Set S}(b:Aq u U):Xg u U:=FN λx _↦
  let c:=ZJ o x
  ⟨c.source,c.open_source,ZI o x,((b c (Xv x)).continuousOn.comp
    (c.continuousOn.mono Yv) λ_ a↦
     ⟨by simpa[c.left_inv a.2] using a.1,c.map_source a.2⟩).congr
    λ_ a=>by simp[c.left_inv a.2]⟩
lemma Aq.Cc{u:S->Z}{U:Set S}(a:Aq u U):Ao u U:=⟨a.continuousOn,λe b=>(a e b).Cc⟩
lemma Ao.Qh{u h:S->Z}{U:Set S}(d:X1 U)(c:Ao u U)(b:Aq h U):Ao (u-h) U:=⟨c.1.sub b.continuousOn,λe a↦
  (c.2 e a).Qi (b e a) (Fs e d)⟩
lemma Iq{u:S->Z}{U:Set S}(g:∀ x∈U,∃ V,X1 V/\x∈V/\V⊆U/\Ao u V):Ao u U:=J7 λx i↦
 let ⟨V,f,j,e,h⟩:=g x i
 let c:=ZJ o x
 ⟨V∩c.source,f.inter c.open_source,⟨j,ZI o x⟩,EB.trans e,c,Xv x,Yv,(h.2 c (Xv x)).mono λ_ ⟨_,⟨b,a⟩,d⟩↦
   d▸⟨by simpa[c.left_inv a] using b,c.map_source a⟩⟩
lemma Q0{u:S->Z}{U:Set S}(a:∀ x∈U,∃ V,X1 V/\x∈V/\V⊆U/\Aq u V):Aq u U:=Da λx d↦
 let ⟨_,_,e,_,b⟩:=a x d
 let c:=ZJ o x
 ⟨c,Xv x,ZI o x,b c (Xv x) (c x)
   ⟨by simpa[c.left_inv (ZI o x)] using e,c.map_source (ZI o x)⟩⟩
lemma J0{f:S->o}{U:Set S}(a:X1 U)(g:MDifferentiableOn L L f U):Ao (λx=>‖f x‖) U:=J7 λx i↦
 let c:=ZJ o x
 have b:=c.isOpen_image_of_subset_source (a.inter c.open_source) Yv
 ⟨U∩c.source,a.inter c.open_source,⟨i,ZI o x⟩,EB,c,Xv x,Yv,Ow b<|DifferentiableOn.analyticOnNhd
   (λ_ ⟨y,⟨d,e⟩,h⟩=>h▸(Xn.mp
    (((by rw[c.left_inv e];exact (g y d).mdifferentiableAt (a.mem_nhds d):X2 L L f (c.symm (c y)))).comp (c y)
     (CB (chart_mem_atlas o x)
      (c.map_source e)))).differentiableWithinAt) b⟩
lemma Ao.Lr{u:S->Z}{U:Set S}(m:X1 U)(E:IsPreconnected U)(i:Ao u U){cO:S}(G:cO∈U)(p:∀ x∈U,u x<=u cO):∀ x∈U,u x=u cO:=by
 have C:X1 {x∈U | u x=u cO}:=Yz.mpr λy ⟨F,v⟩=>by
  have ⟨d,n⟩:=E2 y (m.mem_nhds F);refine GO ((d.D6 Zo).mem_nhds (d.Cp BD))
   λx b=>⟨(d.Ay 1).trans ((d.closedDisc_mono Zo).trans n) b,?_⟩
  by_cases t:x=y;·exact t▸v
  ·have ⟨s,I⟩:=(d.Bz Zo).mp b;let z:=d.chart x;have c:=Zw.mpr λh=>t ((d.Hh s).mp h);have g:ZL (0:o) ‖z‖⊆d.chart.symm ⁻¹' U∩d.chart.target:=λw a↦
    let r:=X6 (by linarith) a
    ⟨n ⟨w,r,rfl⟩,d.lO r⟩
   have q:=(i.2 d.chart d.jQ).continuousOn.mono g;have ⟨e,f⟩:=Ui c q;set H:=Jw (u∘d.chart.symm) ‖z‖;have l:∀ w∈sphere (0:o) ‖z‖,H w=(u∘d.chart.symm) w:=λ_ a=>Zg (Xs.mp a).not_lt;have k:∀ w∈ZL (0:o) ‖z‖,H w<=u cO:=e.Cc.Hu f (BR _) Xz
     λw a=>l w a▸p _ (g (Xm a)).1
   have j:=(k 0 (GN c.le)).antisymm<|by
    simpa[v] using ((i.2 d.chart d.jQ).mono
     (Xt.trans g)).Hu q e f
     (λ_ a=>(l _ a).ge) 0 (GN c.le)
   have D:=(TauCeti.E7 Yq
    (Zc c) GJ e λw a↦
     (k w (Xt a)).trans_eq j.symm).of_subset_closure f
    Xz Xt (NA (0:o) c.ne').ge
   simpa[H,Jw,z,d.chart.left_inv s,j] using
    D (Yo.mpr GM)
 exact (AF.mp E {x∈U | u x=u cO} {x∈U | u x<u cO}
  C (i.1.isOpen_inter_preimage m XQ)
  (λx b=>(p x b).eq_or_lt.imp (QD b) (QD b))
  (Yu.mpr λ_ ⟨_,⟨_,A⟩,_,B⟩=>B.ne A)).elim
  (λh x b=>(h b).2) λh=>absurd (h G).2 (YM _)
lemma Aq.Up{u:S->Z}{U:Set S}(a:X1 U)(b:IsPreconnected U)(d:Aq u U){cO:S}(g:cO∈U)(c:∀ x∈U,u cO<=u x):∀ x∈U,u x=u cO:=λx e=>neg_inj.mp<|d.neg.Cc.Lr a b g
  (λy f=>neg_le_neg (c y f)) x e
def Cq{p:S}(d:Av S p)(v:S->Z)(x:S):Z:=@dite _ (x∈d.disc 1) (CY _)
  (λ_=>TauCeti.A3 (v∘d.chart.symm) 0 1 (d.chart x))
  (λ_=>v x)
lemma Cf{p:S}(d:Av S p)(v:S->Z){x:S}(hx:x∈d.disc 1):Cq d v x=TauCeti.A3 (v∘d.chart.symm) 0 1 (d.chart x):=WM hx
lemma Bd{p:S}(d:Av S p)(v:S->Z){x:S}(hx:x∉d.disc 1):Cq d v x=v x:=OT hx
lemma Js{p:S}(d:Av S p){v:S->Z}(a:Xg v (d.circle 1)):Xg (v∘d.chart.symm) (sphere (0:o) |(1:Z)|):=by
 rw[OP];exact a.comp (d.chart.continuousOn_symm.mono
  (Xm.trans (d.closedBall_subset_target Zo)))
  λz b=>⟨z,b,rfl⟩
lemma Od{p:S}(d:Av S p){v:S->Z}(c:Xg v (d.circle 1)):ZH (Cq d v∘d.chart.symm) (ball (0:o) 1):=λz b↦
 (Yr<|Yd (Yq.mem_nhds b) λw a=>by
  simp only[comp_apply,Cf d v ⟨w,a,rfl⟩,d.chart.right_inv (d.Bx Zo a)]).2<| TauCeti.D1 (Js d c).circleIntegrable'
   z b
lemma Ke{p:S}(d:Av S p){v:S->Z}(b:Xg v (d.circle 1)):Aq (Cq d v) (d.disc 1):=Da λ_ a↦
  ⟨d.chart,d.jQ,d.C9 Zo a,Od d b _
    (Yb.mpr ((d.Bz Zo).mp a).2)⟩
lemma Ln[Yw S]{p:S}(d:Av S p){v:S->Z}{U:Set S}(b:Xg v U)(e:d.closedDisc 1⊆U):Xg (Cq d v) U:=by
 have c:=(Ui BD<|b.comp
  (d.chart.continuousOn_symm.mono (d.closedBall_subset_target Zo))
  λz i=>e ⟨z,i,rfl⟩).2
 refine (@ContinuousOn.if _ _ _ _ _ _ _ (λx=>x∈d.disc 1) (λ_=>CY _)
  (λx a=> ?_)
  ((c.comp (d.chart.continuousOn.mono (d.Gw Zo)) λ_ a↦
   Yo.mpr ((d.Cg Zo).mp a).2).mono<|by
   simpa only[ofPred_mem_eq,d.Ue BD Zo] using Yv)
  (b.mono EB)).congr λx _=>by
   by_cases h:x∈d.disc 1;·simp[Cf d v h,h,Jw,((d.Bz Zo).mp h).2]
   ·simp[Bd d v h,h]
 have ⟨g,f⟩:=(d.Dc Zo).mp (d.Tq BD Zo▸a.2);simp[Jw,f,d.chart.left_inv g]
lemma Tk{p:S}(d:Av S p){v:S->Z}{U:Set S}(e:Ao v U)(j:d.closedDisc 1⊆U)(x:S):v x<=Cq d v x:=by
 by_cases b:x∈d.disc 1
 ·have c:ZL (0:o) 1⊆d.chart.symm ⁻¹' U∩d.chart.target:=λz a↦
   ⟨j ⟨z,a,rfl⟩,d.closedBall_subset_target Zo a⟩
  have ⟨k,g⟩:=(d.Bz Zo).mp b
  have f:=(e.2 d.chart d.jQ).continuousOn.mono c
  have ⟨h,i⟩:=Ui BD f
  simpa[Cf d v b,Jw,g,d.chart.left_inv k] using
   ((e.2 d.chart d.jQ).mono (Xt.trans c)).Hu
    f h i (λ_ a=>by simp[Jw,(Xs.mp a).not_lt])
    (d.chart x) (Xt (Yb.mpr g))
 ·rw[Bd d v b]
lemma Tp{p:S}(d:Av S p){u v:S->Z}(c:Xg u (d.circle 1))(e:Xg v (d.circle 1))(b:∀ x,u x<=v x)(x:S):Cq d u x<=Cq d v x:=by
 by_cases a:x∈d.disc 1
 ·rw[Cf d u a,Cf d v a];exact TauCeti.F9 (Js d c).circleIntegrable'
   (Js d e).circleIntegrable'
   (by rw[OP,Yb];exact ((d.Bz Zo).mp a).2)
   λ_ _=>b _
 ·rw[Bd d u a,Bd d v a];exact b x
lemma Hd[Yw S]{p:S}(d:Av S p){v:S->Z}{U:Set S}(j:X1 U)(a:Ao v U)(c:d.closedDisc 1⊆U):Ao (Cq d v) U:=have g:=Ln d a.1 c
 ⟨g,λe h↦
  have f:Xg (Cq d v∘e.symm) (e.symm ⁻¹' U∩e.target):=g.comp (e.continuousOn_symm.mono Yv) λ_ b=>b.1
  ⟨f,λz b=>by
   by_cases i:e.symm z∈d.disc 1
   ·exact ((Ke d (a.1.mono ((d.Cm 1).trans c))
     e h).Cc).jG z ⟨i,b.2⟩
   ·exact (a.2 e h).Dq (Fs e j) f
     (λw _=>Tk d a c (e.symm w)) b (Bd d v i)⟩⟩
def Ft(a:Set (S->Z))(x:S):Z:=sSup ((λv=>v x) '' a)
lemma Rg{U:Set S}(hU:X1 U)(i0:IsPreconnected U){a:Set (S->Z)}(c0:a.Nonempty)(C:∀ v∈a,Ao v U)(e0:∀ v∈a,∀ w∈a,v ⊔ w∈a)(b0:∀ v∈a,∀ (p:S) (d:Av S p),d.closedDisc 1⊆U->Cq d v∈a):((∀ x∈U,DW ((λv=>v x) '' a))/\Aq (Ft a) U)∨(∀ x∈U,¬ DW ((λv=>v x) '' a)):=by
 let P (x:S):=DW ((λv=>v x) '' a);have J {v:O->S->Z} (l:∀ n,v n∈a) (n:O):WX v n∈a:=(partialSups_apply v n)▸Finset.sup'_induction _ _ e0 λi _=>l i;have A {p:S} {d:Av S p} (e:d.closedDisc 1⊆U) {f} (hf:f∈a):=(C f hf).1.mono ((d.Cm 1).trans e);have E {p:S} {d:Av S p} (e:d.closedDisc 1⊆U) {w:O->S->Z}
  (j:∀ n,w n∈a) (hm:PG w) {L:o} (R:L∈ball (0:o) 1)
  (H:P (d.chart.symm L)):(∀ z∈ball (0:o) 1,DW (range λn=>Cq d (w n) (d.chart.symm z)))∧ ZH (λz=> ⨆ n,Cq d (w n) (d.chart.symm z)) (ball (0:o) 1):=let hF n:=Od d (A e (j n))
  let B _ _ _ _ h:=Tp d (A e (j _)) (A e (j _)) (λy=>hm h y) _
  let ⟨M,h0⟩:=H
  let Y:DW (range λn=>Cq d (w n) (d.chart.symm L)):=⟨M,forall_mem_range.mpr λn=>h0 ⟨_,b0 _ (j n) p d e,rfl⟩⟩
  ⟨λ_ c=>((TauCeti.Gb Yq
   GJ hF B R Y).tendsto_at c).bddAbove_range,TauCeti.Re Yq GJ hF B R Y⟩
 have T {p:S} (d:Av S p) (e:d.closedDisc 1⊆U) {N F:o}
  (jV:N∈ball (0:o) 1) (jZ:F∈ball (0:o) 1)
  (H:P (d.chart.symm N)):P (d.chart.symm F):=by
  by_contra o0;choose v l s0 using show ∀ n:O,∃ v∈a,(n:Z)<=v (d.chart.symm F) from λn↦
   let ⟨_,⟨v,l,rfl⟩,n0⟩:=not_bddAbove_iff.mp o0 n;⟨v,l,n0.le⟩
  have ⟨M,B⟩:=(E e (J l) (WX v).monotone jV H).1 _ jZ;have ⟨n,hn⟩:=exists_nat_gt M;exact hn.not_ge<|(s0 n).trans ((YX v n _).trans
   ((Tk d (C _ (J l n)) e _).trans (B ⟨n,rfl⟩)))
 have d0 {Q:S->Prop} (hQ:∀ (p:S) (d:Av S p),d.closedDisc 1⊆U->Q p→∀ z∈ball (0:o) 1,Q (d.chart.symm z)):X1 {x∈U | Q x}:=Yz.mpr λx ⟨v0,u0⟩=>by
   have ⟨d,e⟩:=E2 x (hU.mem_nhds v0);have b:=(d.closedDisc_mono Zo).trans e;exact GO ((d.D6 Zo).mem_nhds (d.Cp BD))
    λ_ ⟨z,c,h⟩=>h▸⟨(d.Ay 1).trans b ⟨z,c,rfl⟩,hQ x d b u0 z c⟩
 have g:(0:o)∈ball (0:o) 1:=Zc BD;rcases AF.mp i0 {x∈U | P x} {x∈U | ¬ P x}
  (d0 λ_ d b k _ c=>T d b g c (by simpa using k))
  (d0 λ_ d b k _ c l0=>k (by simpa using T d b c g l0))
  (λx t=>(em (P x)).imp (QD t) (QD t))
  (Yu.mpr λ_ ⟨_,⟨_,r⟩,_,G⟩=>G r) with r | G
 ·refine .inl ⟨λx t=>(r t).2,Da λp k=> ?_⟩;have ⟨d,e⟩:=E2 p (hU.mem_nhds k);have b:=(d.closedDisc_mono Zo).trans e;obtain ⟨s,-,q0,p0⟩:=exists_seq_tendsto_sSup (c0.image λv=>v p) (r k).2;choose v l t0 using p0;let w:=WX v;have j:=J l;let W (z:o):Z:= ⨆ n,Cq d (w n) (d.chart.symm z);have ⟨f0,X⟩:=E b j w.monotone g (by simpa using (r k).2);have I {u:O->S->Z} (hu:∀ n,u n∈a) {z} (c:z∈ball (0:o) 1):(⨆ n,Cq d (u n) (d.chart.symm z))<=Ft a (d.chart.symm z):=ciSup_le λn=>MB (r ((d.Ay 1).trans b ⟨z,c,rfl⟩)).2
    ⟨_,b0 _ (hu n) p d b,rfl⟩
  have j0:W 0=Ft a p:=DD (by simpa[W] using I j g)<| le_of_tendsto' q0 λn=>(t0 n).symm▸(YX v n p).trans
     ((Tk d (C _ (j n)) b p).trans<|by simpa[W] using XD (f0 _ g) n)
  have k0:∀ z∈ball (0:o) 1,Ft a (d.chart.symm z)=W z:=λz c=>by
   refine DD (csSup_le (c0.image _) ?_) (I j c);rintro _ ⟨v',r0,rfl⟩;let w' n:=w n ⊔ v';have D n:w' n∈a:=e0 _ (j n) _ r0;let m (y:o):Z:= ⨆ n,Cq d (w' n) (d.chart.symm y);have ⟨V,g0⟩:=E b D
    (λ_ _ h q=>sup_le_sup_right (w.monotone h q) _) g (by simpa using (r k).2)
   have a0 {y} (K:y∈ball (0:o) 1):W y<=m y:=ciSup_mono (V _ K) λn↦
     Tp d (A b (j n)) (A b (D n)) (λ_=>MC) _
   have w0:=(a0 g).antisymm (j0.symm▸by simpa[m] using I D g);have m0:W z=m z:=by
    have h:=TauCeti.E7 Yq g
     GJ (X.sub g0) (λy K=>by change W y-m y<=W 0-m 0;linarith[a0 K]) c
    change W z-m z=W 0-m 0 at h;linarith
   exact ((KF.trans (Tk d (C _ (D 0)) b _)).trans
    (XD (V _ c) 0)).trans_eq m0.symm
  refine ⟨d.chart,d.jQ,d.mem_source,?_⟩;rw[d.jY];exact (Yr<|Yd (Yq.mem_nhds g) k0).2 (X 0 g)
 ·exact .inr λx t=>(G t).2
end V1
end Complex.Uniformization
namespace OMA.S_mo_116040.Ad
open Set Function OnePoint
open scoped Manifold ContDiff
local instance:Xf o (W o):=chartedSpace
local instance:Xr L ω (W o):=isManifold
lemma chart_mem_maximalAtlas(b:Bool):chart b∈Zz L ω (W o):=FR (Xq b)
lemma Mo(b:Bool):Yl L L ω (chart b).symm:=by rw[<- contMDiffOn_univ,<- Jd b];exact AK (chart_mem_maximalAtlas b)
lemma C2{M:Type*}[Xb M][Xf o M]{f:M->W o}{x:M}(hx:f x≠W9):X2 L L f x↔ X5 f x/\X2 L L (affineChart∘f) x:=by
 have b:=hx;constructor
 ·intro a;exact ⟨a.continuousAt,((AB (chart_mem_maximalAtlas NE) b)
   |>.mdifferentiableAt (by simp)).comp x a⟩
 ·rintro ⟨c,a⟩;refine ((((Mo NE _).mdifferentiableAt (by simp)).comp x a)
   |>.congr_of_eventuallyEq) ?_
  filter_upwards[c.eventually_mem ((chart NE).open_source.mem_nhds b)] with y d;exact (chart NE).left_inv d |>.symm
lemma Rf{M:Type*}[Xb M][Xf o M]{f:M->o}{x:M}:X2 L L (λy=>(f y:W o)) x↔ X2 L L f x:=by
 constructor
 ·exact λa=>((C2
   (f:=λy:M=>(f y:W o)) (x:=x) (coe_ne_infty (f x))).mp a).2
 ·exact λa=>((Mo NE (f x)).mdifferentiableAt (by simp)).comp x a
end OMA.S_mo_116040.Ad
namespace Complex.Uniformization
open Complex Filter Function InnerProductSpace Metric Real Set Topology
open OMA.S_mo_116040
open scoped Manifold
local instance:Xf o (W o):=Ad.chartedSpace
section Cocycle
def Pu{S G:Type*}(a:S->Set S)(b:S->S->S->G):Type _:=S × G
variable {S G:Type*} [Xb S] [LS G] {U:S->Set S} {τ:S->S->S->G}
def U3(e:Pu U τ):S:=CN (α:=S) (β:=G) e
def Pw(e:Pu U τ):G:=GH (α:=S) (β:=G) e
def Oa(U:S->Set S)(τ:S->S->S->G)(x:S)(h:G)(z:S):Pu U τ:=((z,h*(τ x z z)⁻¹):S × G)
instance:Xb (Pu U τ):=KV
  {T | ∃ (x:S) (h:G) (W:Set S),X1 W/\W⊆U x/\T= Oa U τ x h '' W}
end Cocycle
lemma Nf{S G Y:Type*}[Xb S][AJ S][Xk S][LS G](d:G->Y->Y)(R:∀ u A y,d (u*A) y=d u (d A y))(U:S->Set S)(m:∀ x,X1 (U x))(f:∀ x,x∈U x)(s:S->S->Y)(O:∀ x z,z∈U x->∀ u A:G,(∀ᶠ w in 𝓝 z,d u (s x w)=d A (s x w))->u= A)(M:∀ x y z,z∈U x∩U y->∃ g:G,∀ᶠ w in 𝓝 z,d g (s x w)=s y w):∃ F:S->Y,∀ x:S,∃ g:G,∀ᶠ z in 𝓝 x,F z=d g (s x z):=by
 classical
 let:Xb G:= ⊥;let:AY G:=⟨rfl⟩;let τ:S->S->S->G:=λx y z↦
  if h:z∈U x∩U y then (M x y z h).choose else 1
 have o:∀ x y z,z∈U x∩U y->∀ᶠ w in 𝓝 z,d (τ x y z) (s x w)=s y w:=λx y z c=>by simp only[τ,WM c];exact (M x y z c).choose_spec
 have d0:=λx y z c=>by
  filter_upwards[((m x).inter (m y)).mem_nhds c,(o x y z c).eventually_nhds] with
   w t b0
  exact O x w t.1 _ _ ((o x y w t).and b0 |>.mono λ_ ⟨p,q⟩=>p.trans q.symm)
 have E:∀ x y w z,z∈U x->z∈U y->z∈U w->τ y w z*τ x y z=τ x w z:=λx y w z J k t=>O x z J _ _<|by filter_upwards[o x y z ⟨J,k⟩,o y w z ⟨k,t⟩,o x w z ⟨J,t⟩] with v p q X;rw[R,p,q,X]
 have L:∀ {x h W},X1 W->W⊆U x->X1 (Oa U τ x h '' W):=λr n=>TopologicalSpace.GenerateOpen.basic _ ⟨_,_,_,r,n,rfl⟩;have a0:Zi (U3 (U:=U) (τ:=τ)):=by
  have:DY (S->Pu U τ):=⟨λz=>(z,1)⟩;refine IsCoveringMap.mk _ _ (λx=>(m x).trivializationDiscrete
   (λi=>Oa U τ x i '' U x) (U x) (λi W n=>⟨λr=> ?_,λr=> ?_⟩)
   (λ_=>InjOn.image_of_comp (injOn_id _)) (λ_ _ k=>⟨_,DG _ k,rfl⟩)
   (λi j c0=> ?_) ?_) f
  ·suffices U3 ⁻¹' W∩Oa U τ x i '' U x= Oa U τ x i '' W by rw[this];exact L r n
   ext e;exact ⟨by rintro ⟨H,z,_,rfl⟩;exact ⟨z,H,rfl⟩,by rintro ⟨z,c,rfl⟩;exact ⟨c,z,n c,rfl⟩⟩
  ·have Z:Xg (Oa U τ x i) (U x):=λz c↦
    ContinuousAt.continuousWithinAt<|TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr<|by
     rintro _ ⟨y,jZ,m0,V,C,rfl⟩ ⟨B,K,j0⟩;rcases WJ j0 with ⟨k0,I⟩;subst B;have T:jZ=i*(τ x y z)⁻¹:=YC (b:=(τ y z z)⁻¹)<|by rw[I,<- E x y z z c (C K) (f z),JN,Y8]
     filter_upwards[(m x).mem_nhds c,V.mem_nhds K,d0 x y z ⟨c,C K⟩] with
      w g0 Q h0
     refine ⟨w,Q,DM rfl ?_⟩;dsimp only[Oa];rw[T,<- E x y w w g0 (C Q) (f w),JN,<- Y8,h0]
   convert Z.isOpen_inter_preimage (m x) r using 1
   ext y;exact ⟨λk=>⟨n k,k,DG _ (n k)⟩,λh=>h.2.1⟩
  ·refine disjoint_left.mpr λ_ ⟨y,_,p⟩ ⟨z,_,q⟩=> ?_;rcases WJ (p.trans q.symm) with ⟨rfl,hf⟩;exact c0 (YC hf)
  ·intro e H;exact KG.mpr ⟨Pw e*τ x (U3 e) (U3 e),U3 e,H,DM rfl (mul_inv_cancel_right (Pw e) _)⟩
 have ⟨D⟩:=(FE:DY S);obtain ⟨l,⟨-,l0⟩,-⟩:=a0.existsUnique_continuousMap_lifts (EE S) D (Oa U τ D 1 D) rfl;have P:=X9 l0;refine ⟨λz=>d (Pw (l z)) (s z z),λx=>⟨Pw (l x),?_⟩⟩;have e0:l x∈Oa U τ x (Pw (l x)) '' U x:=⟨x,f x,DM (P x).symm (by
   have f0:=mul_left_cancel (a:=τ x x x)<|by simpa using E x x x x (f x) (f x) (f x)
   simp[Oa,Pw,f0])⟩
 filter_upwards[(l.continuous.continuousAt (x:=x)).preimage_mem_nhds
  ((L (m x) Subset.rfl).mem_nhds e0)] with z ⟨B,i0,N⟩
 have k0:B=z:=(Xc U3 N).trans (P z);subst B;have I:Pw (l z)=Pw (l x)*(τ x z z)⁻¹:=(Xc Pw N).symm;rw[I,<- (o x z z ⟨i0,f z⟩).self_of_nhds,<- R,inv_mul_cancel_right]
lemma Oe{φ:o->o}{U:Set o}(a:X1 U)(g:IsPreconnected U)(e:DifferentiableOn o φ U)(i:∀ z∈U,(φ z).re=0){mO:o}(f:mO∈U):∀ z∈U,φ z=φ mO:=λz j=>by
 refine a.is_const_of_fderiv_eq_zero g e (λw b=> ?_) j f;have d:=((e w b).differentiableAt (a.mem_nhds b)).hasDerivAt;have c:=(reCLM.hasFDerivAt.comp w (d.hasFDerivAt.restrictScalars Z)).unique
  ((hasFDerivAt_const (0:Z) w).congr_of_eventuallyEq (Yd (a.mem_nhds b) i))
 have h:DJ φ w=0:=IZ
  (by simpa using Xc (· (1:o)) c) (by simpa using Xc (· I) c)
 rw[d.hasFDerivAt.fderiv,h];ext;simp
section Wa
variable {S:Type*} [Xb S] [Xf ℂ S] [Xr 𝓘(ℂ) 1 S]
lemma Jg{p:S}(d:Av S p):d.disc 1⊆d.closedDisc 2:=(d.Ay 1).trans (FO (X6 (by norm_num)))
lemma Pg{p:S}(d:Av S p){x:S}(hx:x∈d.disc 1):d.chart.symm (d.chart x)=x:=d.chart.left_inv (d.C9 (by norm_num) hx)
lemma Eb{p:S}(d:Av S p){x:S}(hx:x∈d.disc 1):d.chart x∈ball (0:o) 1:=Yb.mpr ((d.Bz (by norm_num)).mp hx).2
lemma Rk{p:S}(d:Av S p){x:S}(hx:x∈d.disc 1)(a:x≠p):d.chart x≠0:=λh=>a ((d.Hh (d.C9 (by norm_num) hx)).mp h)
lemma Qj{p:S}(d:Av S p){z:o}(a:z∈ball (0:o) 1)(b:z≠0):d.chart.symm z≠p:=λh=>b<|by
 have:=Xc d.chart h;rwa[d.chart.right_inv (d.Bx (by norm_num) a),d.jY] at this
lemma Io{p:S}(d:Av S p){g:o->o}{x:S}(hx:x∈d.disc 1)(b:HW o g (d.chart x)):X2 L L (g∘d.chart) x:=have a:=d.C9 (by norm_num) hx
 (Xn.mpr b).comp x
  (((DR d.jQ x a).mdifferentiableWithinAt
   AW).mdifferentiableAt (d.chart.open_source.mem_nhds a))
lemma Kh{p:S}(d:Av S p){f:S->o}{z:o}(c:z∈ball (0:o) 1)(b:X2 L L f (d.chart.symm z)):HW o (f∘d.chart.symm) z:=have a:=d.Bx (by norm_num) c
 Xn.mp<|b.comp z<|((AK d.jQ z a).mdifferentiableWithinAt
   AW).mdifferentiableAt (d.chart.open_target.mem_nhds a)
lemma T3[Yw S]{p:S}{u:S->Z}(g:Aq u {p}ᶜ)(x:S)(h:x≠p):∃ (a:Av S x) (b:o->o),a.closedDisc 2⊆{p}ᶜ ∧ Xu o b (ball (0:o) 1)∧∀ z∈ball (0:o) 1,(b z).re=u (a.chart.symm z):=by
 have ⟨a,c⟩:=E2 x (CL.mem_nhds h);have ⟨b,e,f⟩:=((g a.chart a.jQ).mono λz d↦
  ⟨c (Jg a ⟨z,d,rfl⟩),a.Bx (by norm_num) d⟩
  : ZH (u∘a.chart.symm) (ball (0:o) 1)).exists_analyticOnNhd_ball_re_eq
 exact ⟨a,b,c,e,f⟩
def Td[WH S]{p:S}(d:Av S p)(a:∀ x,x≠p->Av S x)(x:S):Set S:=if h:x=p then d.disc 1 else (a x h).disc 1
lemma Om[WH S]{p:S}(d:Av S p)(a:∀ x,x≠p->Av S x)(x:S):x∈Td d a x:=by
 dsimp only[Td];split_ifs with h;·exact h▸d.Cp BD
 ·exact (a x h).Cp BD
lemma L6[WH S][Yw S][Xk S]{G Y:Type*}[LS G]{p:S}(d:Av S p)(c:∀ x,x≠p->Av S x)(n:∀ x (h:x≠p),(c x h).closedDisc 2⊆{p}ᶜ)(b:G->Y->Y)(E:∀ e f y,b (e*f) y=b e (b f y))(H:∀ y,b 1 y=y)(s:S->S->Y)(q:∀ x w,w∈Td d c x->w≠p->∀ e f,b e (s x w)=b f (s x w)->e= f)(A:∀ x y z (a:Av S z),a.disc 1⊆(Td d c x∩Td d c y) \ {p}→∃ g,∀ w∈a.disc 1,b g (s x w)=s y w):∃ F:S->Y,∀ x,∃ g,∀ᶠ z in 𝓝 x,F z=b g (s x z):=by
 have:AJ S:=Y7 o S;have i:∀ x,X1 (Td d c x):=λx=>by dsimp only[Td];split_ifs<;>exact Av.D6 _ (by norm_num)
 refine Nf b E (Td d c) i
  (Om d c) s (λx z D e f B=> ?_) (λx y z ⟨t,u⟩=> ?_)
 ·have ⟨W,j,v,l⟩:=EX.mp (NG B ((i x).mem_nhds D));have ⟨a,k⟩:=E2 z (v.mem_nhds l);by_cases m:z=p;·subst z;have r:=k (Jg a ⟨1/2,by norm_num,rfl⟩);exact q x _ (j r).2 (Qj a (by norm_num) (by norm_num)) _ _ (j r).1
  ·exact q x z (j l).2 m _ _ (j l).1
 ·by_cases m:z=p
  ·subst z;have I:=by_contra λh↦
    n x h (Jg _ (by simpa[Td,h] using t)) rfl
   have J:=by_contra λh↦
    n y h (Jg _ (by simpa[Td,h] using u)) rfl
   subst x y;exact ⟨1,Zn λ_=>H _⟩
  ·have ⟨a,k⟩:=E2 z
    ((((i x).inter (i y)).sdiff AI).mem_nhds ⟨⟨t,u⟩,m⟩)
   have ⟨g,C⟩:=A x y z a ((Jg a).trans k)
   exact ⟨g,Yd ((a.D6 (by norm_num)).mem_nhds
    (a.Cp BD)) C⟩
end Wa
lemma Ms{S:Type*}[Xb S][Xf o S][Xr ZM 1 S][Yw S][Xk S]{p:S}(d:Av S p){u:S->Z}(T:Aq u {p}ᶜ)(J:∃ h:o->Z,ZH h (ball (0:o) 1)∧∀ z∈ball (0:o) 1 \ {0},h z=u (d.chart.symm z)+CQ ‖z‖):∃ f:S->o,ZK ZM ZM f/\f p=0∧∀ x:S,x≠p->‖f x‖=PI (-u x):=by
 classical
 have ⟨L,R,Q⟩:=J;have ⟨t,K,E⟩:=R.exists_analyticOnNhd_ball_re_eq;change ∀ z∈ball (0:o) 1,(t z).re=L z at E;choose j D P M N using T3 T;let s:S->S->o:=λx y↦
  if h:x=p then d.chart y*AR (-t (d.chart y))
  else AR (-D x h ((j x h).chart y))
 have C:∀ x y,y∈Td d j x->X2 ZM ZM (s x) y:=by
  intro x y a;rcases RL x p with rfl | h
  ·simp only[Td] at a;simpa only[s,↓XV,comp_def] using Io d a
    (g:=λz=>z*AR (-t z))
    (Z5.mul ((K _ (Eb d a)).differentiableAt.neg.cexp))
  ·simp only[Td,OT h] at a;simpa only[s,OT h,comp_def] using Io (j x h) a
    (g:=λz=>AR (-D x h z))
    ((M x h _ (Eb _ a)).differentiableAt.neg.cexp)
 have r:∀ x y,y∈Td d j x->y≠p->‖s x y‖=PI (-u y):=by
  intro x y a B;rcases RL x p with rfl | h;·simp only[Td] at a;have G:=Eb d a;have F:=Rk d a B;simp only[s,↓XV,KI,ZA,neg_re,E _ G,Q _ ⟨G,F⟩,Pg d a,neg_add,Real.exp_add,Real.exp_neg,Real.exp_log (Zw.mpr F)];field_simp
  ·simp only[Td,OT h] at a;simp only[s,OT h,ZA,neg_re,N x h _ (Eb _ a),Pg _ a]
 have A:=λx y a B=>BC.mp (r x y a B▸(LN _).ne');have ⟨f,v⟩:=L6 d j P
  (λ(c:Circle) (z:o)=>(c:o)*z) (λ_ _ _=>by simp[Y8]) (λ_=>by simp) s
  (λx w m U _ _ h=>Xl (Z7 (A x w m U) h))
  (λx y z k q=>by
   let i:o->o:=λb=>s y (k.chart.symm b)/s x (k.chart.symm b);have W:DifferentiableOn o i (ball (0:o) 1):=λb l↦
    have e:=q ⟨b,l,rfl⟩
    ((Kh k l (C y _ e.1.2)).div
     (Kh k l (C x _ e.1.1))
     (A x _ e.1.1 e.2)).differentiableWithinAt
   have I:∀ b∈ball (0:o) 1,‖i b‖=1:=λb l=>by have e:=q ⟨b,l,rfl⟩;simp[i,r y _ e.1.2 e.2,r x _ e.1.1 e.2]
   have H:=I 0 (Zc BD);refine ⟨⟨i 0,Xs.mpr H⟩,λw m=> ?_⟩;have O:=eqOn_of_isPreconnected_of_isMaxOn_norm (LX (0:o) 1).isPreconnected
    Yq W (Zc BD) (λb l=>by simp[I b l,H])
    (Eb k m)
   change i 0*s x w=s y w;rw[show i 0=i (k.chart w) from O.symm];simp[i,Pg k m,FD _ (A x w (q m).1.1 (q m).2)])
 refine ⟨f,λx=> ?_,?_,λx V=> ?_⟩
 ·have ⟨g,n⟩:=v x;exact ((Xn.mpr
   ((Yt (g:o)).mul Z5)).comp x
    (C x x (Om d j x))).congr_of_eventuallyEq n
 ·have ⟨g,n⟩:=v p;simpa[s,d.jY] using n.self_of_nhds
 ·have ⟨g,n⟩:=v x;rw[n.self_of_nhds,KI,Circle.norm_coe,AV];exact r x x (Om d j x) V
lemma Nh{S:Type*}[Xb S][Xf o S][Xr ZM 1 S][Yw S][Xk S]{p:S}(d:Av S p){U:S->Z}{c:o}(R:c≠0)(hU:Aq U {p}ᶜ)(a0:∃ h:o->Z,ZH h (ball (0:o) 1)∧∀ z∈ball (0:o) 1 \ {0},h z=U (d.chart.symm z)-(c/z).re):∃ F:S->W8 o,ZK ZM ZM F/\F p=W9∧(∀ x:S,x≠p->F x≠W9)∧(∀ x:S,x≠p->(Ad.affineChart (F x)).re=U x)∧∃ g:o->o,Xu o g (ball (0:o) 1)∧∀ z∈ball (0:o) 1 \ {0},Ad.affineChart (F (d.chart.symm z))=c/z+g z:=by
 classical
 have ⟨b0,f0,V⟩:=a0;have ⟨v,B,A⟩:=f0.exists_analyticOnNhd_ball_re_eq;change ∀ z∈ball (0:o) 1,(v z).re=b0 z at A;choose l Hx e0 c0 d0 using T3 hU;let s:S->S->o:=λx y↦
  if h:x=p then if y=p then 0 else c/d.chart y+v (d.chart y)
  else Hx x h ((l x h).chart y)
 have E:∀ x y,y∈Td d l x->y≠p->(s x y).re=U y:=by
  intro x y a r;rcases RL x p with rfl | h;·simp only[Td] at a;have W:=Eb d a;have h0:=Rk d a r;simp only[s,↓XV,Zg r,add_re,A _ W,V _ ⟨W,h0⟩,Pg d a];ring
  ·simp only[Td,OT h] at a;simp only[s,OT h,d0 x h _ (Eb _ a),Pg _ a]
 have H:∀ x y,y∈Td d l x->y≠p->X2 ZM ZM (s x) y:=by
  intro x y a r;rcases RL x p with rfl | h
  ·simp only[Td] at a;refine (Io d a
    (((Yt c).div Z5 (Rk d a r)).add
     (B _ (Eb d a)).differentiableAt)).congr_of_eventuallyEq ?_
   filter_upwards[CL.mem_nhds r] with w n;simp[s,n]
  ·simp only[Td,OT h] at a;simpa only[s,OT h,comp_def] using Io (l x h) a
    (c0 x h _ (Eb _ a)).differentiableAt
 have ⟨f,O⟩:=L6 d l e0
  (λ(t:Multiplicative Z) (z:o)=>z+((WZ t:Z):o)*I)
  (λ_ _ _=>by simp;ring) (λ_=>by simp) s
  (λ_ _ _ _ _ _ h=>Multiplicative.toAdd.injective (ofReal_injective
   (Z7 I_ne_zero (ET h))))
  (λx y z m L=>by
   let φ:o->o:=λk=>s y (m.chart.symm k)-s x (m.chart.symm k);have i0:DifferentiableOn o φ (ball (0:o) 1):=λk u↦
    have i:=L ⟨k,u,rfl⟩
    ((Kh m u (H y _ i.1.2 i.2)).sub
     (Kh m u (H x _ i.1.1 i.2))).differentiableWithinAt
   have Y:∀ k∈ball (0:o) 1,(φ k).re=0:=λk u=>by have i:=L ⟨k,u,rfl⟩;simp[φ,E y _ i.1.2 i.2,E x _ i.1.1 i.2]
   refine ⟨Multiplicative.ofAdd (φ 0).im,λw j=> ?_⟩;have C:=Oe Yq (LX (0:o) 1).isPreconnected
    i0 Y (Zc BD) (m.chart w) (Eb m j)
   have b:φ 0=((φ 0).im:o)*I:=IZ (by simp[Y 0 (Zc BD)]) (by simp);rw[b] at C;simp only[φ,Pg m j] at C;simp;linear_combination -C)
 have K:∀ x,x≠p->(f x).re=U x:=λx q=>by have ⟨g,D⟩:=O x;simp[D.self_of_nhds,E x x (Om d l x) q]
 have J:∀ x,x≠p->X2 ZM ZM f x:=λx q=>by
  have ⟨g,D⟩:=O x;exact ((Xn.mpr
   (Z5.add (Yt _))).comp x
    (H x x (Om d l x) q)).congr_of_eventuallyEq D
 let φ:o->o:=λz=>f (d.chart.symm z)-(c/z+v z);have T:∀ {w:o},reCLM w<0->AR w∈ball (0:o) 1/\AR w≠0:=λj=>⟨by simpa[ZA] using j,RN _⟩;have j0:=Oe (φ:=λw=>φ (AR w))
  (isOpen_lt reCLM.continuous Yk)
  (convex_halfSpace_lt reCLM.isLinear 0).isPreconnected
  (λw j=>have ⟨e,b⟩:=T j
   (((Kh d e (J _ (Qj d e b))).sub
    (((Yt c).div Z5 b).add
     (B _ e).differentiableAt)).comp w
    Complex.differentiableAt_exp).differentiableWithinAt)
  (λw j=>by have ⟨e,b⟩:=T j;simp only[φ,sub_re,add_re,K _ (Qj d e b),A _ e,V _ ⟨e,b⟩];ring)
  (mO:= -1) (by simp)
 let g:o->o:=λz=>v z+φ (AR (-1));have Q:Xu o g (ball (0:o) 1):=λz hz=>(B z hz).add Xx;have P:∀ z∈ball (0:o) 1 \ {(0:o)},f (d.chart.symm z)=c/z+g z:=λz ⟨e,b⟩=>by have M:=j0 (WG z) (by simpa[log_re] using SJ (Zw.mpr b) (Yb.mp e));rw[UE b] at M;linear_combination M
 let F:S->W8 o:=λx=>if x=p then W9 else (f x:W8 o)
 refine ⟨F,λx=> ?_,by simp[F],λx h=>by simp[F,h],λx h=>by simp[F,h,K x h],g,Q,λz ⟨e,b⟩=>by simp[F,Zg (Qj d e b),P z ⟨e,b⟩]⟩;by_cases q:x=p
 ·subst x;have N:HW o (λz=>c+z*g z) 0:=(Yt c).add
   (Z5.mul (Q 0 (Zc BD)).differentiableAt)
  refine MDifferentiableAt.congr_of_eventuallyEq
   (((Ad.Mo true _).mdifferentiableAt (by simp)).comp p
    (Io d (g:=λz=>z/(c+z*g z)) (d.Cp BD)<|by rw[d.jY];exact Z5.div N (by simpa using R))) ?_
  filter_upwards[(d.D6 (by norm_num)).mem_nhds (d.Cp BD),(d.chart.continuousAt d.mem_source).eventually
    (by rw[d.jY];exact N.continuousAt.eventually_ne (by simpa using R))]
   with w G g0
  by_cases n:w=p;·subst w;simp[F,d.jY,Ad.chart]
  ·have X:=Rk d G n;change F w=Ad.invChart.symm (d.chart w/(c+d.chart w*g (d.chart w)));rw[Ad.Jv (JK X g0)];simp only[F,Zg n,show f w=c/d.chart w+g (d.chart w) by simpa[Pg d G] using P _ ⟨Eb d G,X⟩,inv_div];congr 1;field_simp
 ·refine (Ad.Rf.mpr
   (J x q)).congr_of_eventuallyEq ?_
  filter_upwards[CL.mem_nhds q] with w n;simp[F,n]
end Complex.Uniformization
namespace Complex.Uniformization
open Complex Filter Function InnerProductSpace Metric OnePoint Real Set TauCeti Topology
open OMA.S_mo_116040
open scoped Manifold
local instance:Xf o (W o):=Ad.chartedSpace
def Ky(S:Type*)[Xb S][Xf o S]:Prop:=∀ u:S->Z,Ao u univ->(∃ B:Z,∀ x:S,u x<=B)→∀ x y:S,u x=u y
def Bj(S:Type*)[Xb S][Xf o S][Xr L 1 S]:Prop:=∀ (q:S) (d:Av S q) (r:Z),0< r->r<2→∀ (u:S->Z),Ao u (d.closedDisc r)ᶜ → Xg u (d.disc r)ᶜ →(∃ B:Z,∀ x∈(d.disc r)ᶜ,u x<=B)→∀ M:Z,(∀ x∈d.circle r,u x<=M)→∀ x∈(d.disc r)ᶜ,u x<=M
section Wu
variable {S:Type*} [Xb S] [Xf ℂ S] [Xr 𝓘(ℂ) 1 S]
def Dn{p:S}(d:Av S p):Set (S->Z):=
 {v:S->Z | Ao v ({p}ᶜ : Set S)∧(∃ K:Set S,IsCompact K/\∀ x∉K,v x<=0)∧(∃ C:Z,∀ x∈d.disc 1 \ {p},v x+CQ ‖d.chart x‖<=C)}
lemma G6{p:S}(d:Av S p){z:o}(b:‖z‖<=2)(a:z≠0):d.chart.symm z≠p:=λh↦
 a (by simpa[d.chart.right_inv (d.closedBall_subset_target GM (Yo.mpr b)),d.jY] using Xc d.chart h)
lemma Q1[Yw S]{p:S}(d:Av S p){r:Z}(a:0< r)(hr:r<=2){x:S}(b:x∈d.closedDisc r)(c:x∉d.disc r):x∈d.circle r:=by
 rw[<- d.Tq a hr,(d.D6 hr).frontier_eq,d.Ue a hr];exact ⟨b,c⟩
lemma Oy{p:S}(d:Av S p){r:Z}(hr:0<=r):(d.circle r).Nonempty:=⟨d.chart.symm (r:o),(r:o),by rw[Xs,IE,HS hr],rfl⟩
lemma Hm[Yw S]{p:S}(d:Av S p){r:Z}(hr:r<=2):X1 (d.closedDisc r)ᶜ :=(d.Cr hr).isClosed.isOpen_compl
lemma Qb{U:Set S}(g:X1 U)(f:IsPreconnected U){u:S->Z}(i:Aq u U)(b:∀ x∈U,0<=u x){a:S}(e:a∈U)(h:u a≠0):∀ x∈U,0<u x:=λx c↦
 (b x c).lt_or_eq.resolve_right λd=>h
  ((i.Up g f c (λy j=>by rw[<- d];exact b y j)
   a e).trans d.symm)
omit [Xr 𝓘(o) 1 S] in
lemma Tx{u v:S->Z}{U:Set S}(D:X1 U)(f:Ao u U)(g:Ao v U):Ao (u+v) U:=⟨f.1.add g.1,λe b↦
  Gk ((f.2 e b).continuousOn.add (g.2 e b).continuousOn)
   λx E=>by
    have ⟨R,C,o⟩:=Zs.mem_iff.mp
     ((inter_comm _ _▸e.continuousOn_symm.isOpen_inter_preimage e.open_target D).mem_nhds
      E)
    refine ⟨R,C,o,λs c H z A B=> ?_⟩;have d:=(X6 c.2.le).trans o;have p:=(f.2 e b).continuousOn.mono d;have q:=(g.2 e b).continuousOn.mono d;have ⟨F,m,i,j⟩:=TauCeti.B1 c.1
      (p.mono Xm)
    have ⟨G,n,k,l⟩:=TauCeti.B1 c.1
      (q.mono Xm)
    have h:x∈ZL x s:=GN c.1.le;have r:=((f.2 e b).mono (Xt.trans d)).Hu
     p m i (λ_ a=>(j a).ge) x h
    have t:=((g.2 e b).mono (Xt.trans d)).Hu
     q n k (λ_ a=>(l a).ge) x h
    have y:=(m.add n).Cc.Hu (i.add k) z A
     (λw a=>by rw[Pi.add_apply,j a,l a,B a];rfl) x h
    simp only[Y1,Pi.add_apply] at r t y ⊢; linarith⟩
def Nk{p:S}(d:Av S p)(x:S):Z:=@ite _ (x∈d.disc 1 \ {p}) (CY _) (-CQ ‖d.chart x‖) 0
lemma Jr{p:S}(d:Av S p):(0:S->Z)∈Dn d:=⟨(Cx 0 _).Cc,⟨∅,isCompact_empty,λ_ _=>GM⟩,⟨0,λx a=>by
   simpa using PZ (Yg _)
    ((d.Bz (by norm_num)).mp a.1).2.le⟩⟩
lemma Tc[Yw S]{p:S}(d:Av S p):Nk d∈Dn d:=by
 have k:Aq (λx=> -CQ ‖d.chart x‖) (d.disc 2 \ {p}):=Da λx a=>by
   have f:=d.C9 GM a.1;refine ⟨d.chart,d.jQ,f,(Yr ?_).2
    (Ya.harmonicAt_log_norm λj=>a.2 ((d.Hh f).mp j)).neg⟩
   filter_upwards[d.chart.open_target.mem_nhds (d.chart.map_source f)] with z g;simp[d.chart.right_inv g]
 refine ⟨Iq λx a=> ?_,⟨d.closedDisc 1,d.Cr (by norm_num),λx a=>by simp[Nk,show x∉d.disc 1 \ {p} from λh=>a (d.Ay 1 h.1)]⟩,⟨0,λx a=>by simp only[Nk,EV a,neg_add_cancel,GM]⟩⟩;by_cases i:x∈d.closedDisc 1
 ·have c:X1 (d.disc 2 \ {p}):=(d.D6 GM).sdiff AI;obtain ⟨z,g,rfl⟩:=i;refine ⟨d.disc 2 \ {p},c,⟨⟨z,EU (by norm_num) g,rfl⟩,a⟩,λ_ b=>b.2,(k.Cc.sup c
    (Cx 0 _).Cc).congr c λy b=> ?_⟩
  by_cases e:y∈d.disc 1
  ·have m:=PZ (Yg _) ((d.Bz (by norm_num)).mp e).2.le;simp only[Nk,EV (show y∈d.disc 1 \ {p} from ⟨e,b.2⟩)];exact (MD (by linarith)).symm
  ·have n:=Real.log_nonneg (OI.mp λh↦
    e ((d.Bz (by norm_num)).mpr ⟨d.C9 GM b.1,h⟩))
   simp only[Nk,Pi.sup_apply,Zg (show y∉d.disc 1 \ {p} from λh=>e h.1)]
   exact (EW (by linarith)).symm
 ·have c:=Hm d (r:=1) (by norm_num);refine ⟨(d.closedDisc 1)ᶜ,c,i,λy b l↦
   b ((Y0.mp l).symm▸ d.Ay 1 (d.Cp BD)),(Cx 0 _).Cc.congr c λy b=>by simp[Nk,show y∉d.disc 1 \ {p} from λh=>b (d.Ay 1 h.1)]⟩
lemma Ul[Yw S]{p:S}(d:Av S p){v w:S->Z}(j:v∈Dn d)(n:w∈Dn d):v ⊔ w∈Dn d:=by
 have ⟨m,⟨e,g,k⟩,b,l⟩:=j;have ⟨r,⟨f,i,o⟩,c,q⟩:=n;refine ⟨m.sup CL r,⟨e∪f,g.union i,λx a=>max_le (k x (a∘Or.inl)) (o x (a∘Or.inr))⟩,⟨max b c,λx a=> ?_⟩⟩;rcases max_choice (v x) (w x) with h | h<;>simp only[Pi.sup_apply,h];·exact (l x a).trans (AM _ _)
 ·exact (q x a).trans (Zh _ _)
lemma Uw[Yw S]{p:S}(d:Av S p){v:S->Z}(k:v∈Dn d){q:S}(a:Av S q)(e:a.closedDisc 1⊆({p}ᶜ : Set S)):Cq a v∈Dn d:=by
 have ⟨f,⟨K,i,l⟩,C,m⟩:=k;have ⟨c,j⟩:=(a.Cr (by norm_num)).exists_bound_of_continuousOn
  ((Ln a f.1 e).mono e)
 refine ⟨Hd a CL f e,⟨K∪a.closedDisc 1,i.union (a.Cr (by norm_num)),λx b=>by rw[Bd a v λh=>b (Or.inr (a.Ay 1 h))];exact l x (b∘Or.inl)⟩,⟨max c C,λx b=> ?_⟩⟩;by_cases g:x∈a.disc 1;·have n:=(MA _).trans (j x (a.Ay 1 g));have o:=PZ (Yg _) ((d.Bz (by norm_num)).mp b.1).2.le;linarith[AM c C]
 ·rw[Bd a v g];exact (m x b).trans (Zh c C)
lemma Kk[Yw S][Yn S](p:S):IsPreconnected ({p}ᶜ : Set S):=Ok AI λz a↦
  ⟨univ,VB,by simp[Y0.mp a]⟩
lemma Uq[Yw S][Yn S]{p:S}(d:Av S p):((∀ x∈({p}ᶜ : Set S),DW ((λv=>v x) '' Dn d))∧ Aq (Ft (Dn d)) ({p}ᶜ : Set S))∨∀ x∈({p}ᶜ : Set S),¬ DW ((λv=>v x) '' Dn d):=Rg CL (Kk p) ⟨0,Jr d⟩
  (λ_ a=>a.1) (λ_ a _ e=>Ul d a e)
  (λ_ a _ b c=>Uw d a b c)
lemma Lg{p:S}(d:Av S p){v:S->Z}(k:v∈Dn d){M:Z}(g:∀ x∈d.circle 1,v x<=M):∀ z∈ball (0:o) 1 \ {(0:o)},v (d.chart.symm z)+CQ ‖z‖<=M:=by
 obtain ⟨e,-,C,m⟩:=k;have b:∀ z∈ZL (0:o) 1 \ {(0:o)},d.chart.symm z≠p:=λz a↦
  G6 d ((Yo.mp a.1).trans (by norm_num)) a.2
 let f:o->Z:=λz=>v (d.chart.symm z)+CQ ‖z‖;have l:TauCeti.SubharmonicOn (v∘d.chart.symm) (ball (0:o) 1 \ {(0:o)}):=(e.2 d.chart d.jQ).mono λz a↦
   ⟨b z ⟨Xt a.1,a.2⟩,d.Bx (by norm_num) a.1⟩
 have j:TauCeti.SubharmonicOn f (ball (0:o) 1 \ {(0:o)}):=(l.Qi (λz a=>(Ya.harmonicAt_log_norm a.2).neg)
   (Yq.sdiff AI)).congr (Yq.sdiff AI)
   λz _=>by simp[f]
 have i:=(e.1.comp (d.chart.continuousOn_symm.mono
   (EJ.trans (d.closedBall_subset_target (by norm_num)))) λz a=>b z a).add
   (continuousOn_id.norm.log λz a=>BC.mpr a.2)
 have h:∃ B:Z,∀ z∈ball (0:o) 1 \ {(0:o)},f z<=B:=⟨C,λz ⟨c,n⟩=>by
  simpa[d.chart.right_inv (d.Bx (by norm_num) c)] using
   m _ ⟨⟨z,c,rfl⟩,b z ⟨Xt c,n⟩⟩⟩
 exact Gv BD j i h λz a=>by simpa[Xs.mp a] using g _ ⟨z,a,rfl⟩
end Wu
section Hyperbolic
variable {S:Type*} [Xb S] [Xf ℂ S] [Xr 𝓘(ℂ) 1 S] [Yw S]
lemma T6[Yn S]{p:S}(d:Av S p)(i:∀ x∈({p}ᶜ : Set S),DW ((λv=>v x) '' Dn d))(f:Aq (Ft (Dn d)) ({p}ᶜ : Set S)):(∀ x:S,x≠p->0<Ft (Dn d) x)∧(∃ h:o->Z,ZH h (ball (0:o) 1)∧∀ z∈ball (0:o) 1 \ {0},h z=Ft (Dn d) (d.chart.symm z)+CQ ‖z‖):=by
 let g:=Ft (Dn d);have l:∀ z∈ZL (0:o) 1 \ {(0:o)},d.chart.symm z≠p:=λz a↦
  G6 d ((Yo.mp a.1).trans (by norm_num)) a.2
 have k:∀ z∈ball (0:o) 1 \ {(0:o)},-CQ ‖z‖<=g (d.chart.symm z):=λz ⟨b,e⟩=>by
   have m:=l z ⟨Xt b,e⟩;have h:Nk d (d.chart.symm z)<=g (d.chart.symm z):=MB (i _ m) ⟨Nk d,Tc d,rfl⟩;simpa only[Nk,EV (show d.chart.symm z∈d.disc 1 \ {p} from
    ⟨⟨z,b,rfl⟩,m⟩),d.chart.right_inv (d.Bx (by norm_num) b)] using h
 have q:0<g (d.chart.symm (1/2:o)):=by have h:=k (1/2:o) ⟨by norm_num,by norm_num⟩;have y:CQ ‖(1/2:o)‖<0:=SJ (by norm_num) (by norm_num);linarith
 refine ⟨Qb CL (Kk p) f
  (λx c=>MB (i x c) ⟨0,Jr d,rfl⟩)
  (G6 d (by norm_num) (by norm_num)) q.ne',?_⟩
 let ad4:o->Z:=λz=>g (d.chart.symm z)+CQ ‖z‖;have r:ZH ad4 (ball (0:o) 1 \ {(0:o)}):=λz ⟨b,e⟩↦
  (f d.chart d.jQ z ⟨l z ⟨Xt b,e⟩,d.Bx (by norm_num) b⟩).add (Ya.harmonicAt_log_norm e)
 have j:d.circle 1⊆({p}ᶜ : Set S):=λ_ ⟨z,a,h⟩↦
  h▸G6 d (by rw[Xs.mp a];norm_num)
   (by rintro rfl;simp at a)
 have ⟨M,t⟩:=(d.Fr (by norm_num:(1:Z)<=2)).exists_bound_of_continuousOn
  (f.continuousOn.mono j)
 have ⟨h,s,u⟩:=Oh BD r
  ⟨|M|,λz a=>by
   have w:g (d.chart.symm z)<=M-CQ ‖z‖:=csSup_le ⟨0,0,Jr d,rfl⟩<|by
     rintro _ ⟨v,n,rfl⟩;linarith[Lg d n (λx c↦
      (MB (i x (j c)) ⟨v,n,rfl⟩).trans
       ((MA _).trans (t x c))) z a]
   rw[II (by dsimp only[ad4];linarith[k z a])];exact (by dsimp only[ad4];linarith:ad4 z<=M).trans (MA _)⟩
 exact ⟨h,s,λz a=>u a⟩
lemma Vs[Xk S]{p:S}(d:Av S p)(i:∀ x∈({p}ᶜ : Set S),DW ((λv=>v x) '' Dn d))(b:Aq (Ft (Dn d)) ({p}ᶜ : Set S)):∃ f:S->o,ZK L L f/\f p=0∧(∀ x≠p,‖f x‖=PI (-Ft (Dn d) x))/\∀ x,‖f x‖<1:=by
 have ⟨j,g⟩:=T6 d i b;have ⟨f,h,e,c⟩:=Ms d b g;refine ⟨f,h,e,c,λx=> ?_⟩;by_cases a:x=p;·simp[a,e]
 ·rw[c x a,Real.exp_lt_one_iff];linarith[j x a]
end Hyperbolic
section Parabolic
variable {S:Type*} [Xb S] [Xf ℂ S] [Xr 𝓘(ℂ) 1 S] [Yw S]
lemma Qw[Yn S]{p:S}(c:Av S p)(H0:∀ x∈({p}ᶜ : Set S),¬ DW ((λv=>v x) '' Dn c)):Ky S:=λu r ⟨B,hB⟩ x y=>by
 classical
 let W:Set S:=(c.closedDisc (1/2:Z))ᶜ;let E:Set S:=(c.disc (1/2:Z))ᶜ;have g:X1 W:=Hm c (by norm_num);have V:IsPreconnected W:=J3 c (by norm_num) (by norm_num);have l:W⊆E:=λz d U=>d (c.Ay _ U);have i0:∀ {z},z∈E->z∈W∨z∈c.circle (1/2:Z):=λa0↦
  (em _).symm.imp_right λh=>Q1 c (by norm_num) (by norm_num) h a0
 have ⟨j,_,c0⟩:=(c.Fr (by norm_num:(1/2:Z)<=2)).exists_isMaxOn
   (Oy c (by norm_num)) (r.1.mono (QR _))
 have G0:∀ z∈c.closedDisc (1/2:Z),u z<=u j:=by
  rintro _ ⟨w,k,rfl⟩;exact ((r.2 c.chart c.jQ).mono λζ b0↦
   ⟨trivial,c.Bx (by norm_num) b0⟩).Hu
   ((r.1.mono (QR _)).comp
    (c.chart.continuousOn_symm.mono (c.closedBall_subset_target (by norm_num)))
    λ_ _=>Z0 _)
   (BR (u j)) Xz (λζ b0=>c0 ⟨ζ,b0,rfl⟩) w k
 have y0:∀ z∈W,u z<=u j:=by
  by_contra! ⟨d0,m0,w0⟩;let i:Set (S->Z):=
   {w:S->Z | Ao w W/\Xg w E∧(∀ z∈c.circle (1/2:Z),w z<=0)/\∀ z,w z<=1}
  have I:(0:S->Z)∈i:=⟨(Cx 0 W).Cc,Xz,λ_ _=>GM,λ_=>OY⟩;have V0:∀ a∈i,∀ b∈i,a ⊔ b∈i:=λa e b L↦
   ⟨e.1.sup g L.1,e.2.1.sup L.2.1,λz d=>max_le (e.2.2.1 z d) (L.2.2.1 z d),λz=>max_le (e.2.2.2 z) (L.2.2.2 z)⟩
  have U0:∀ a∈i,∀ (q:S) (f:Av S q),f.closedDisc 1⊆W->Cq f a∈i:=λa e q f A=>by
   refine ⟨Hd f g e.1 A,λz a0=> ?_,λz d=> ?_,λz=>(Tp f (e.2.1.mono ((f.Cm 1).trans
     (A.trans l))) Xz e.2.2.2 z).trans_eq<|by
      by_cases Y:z∈f.disc 1;·rw[Cf f _ Y];exact TauCeti.Dt (a:=1) (by rw[OP,Yb];exact ((f.Bz (by norm_num)).mp Y).2)
      ·exact Bd f _ Y⟩
   ·by_cases C:z∈W
    ·exact ((Ln f e.1.1 A).continuousAt
      (g.mem_nhds C)).continuousWithinAt
    ·have o0:z∈(f.closedDisc 1)ᶜ :=λh=>C (A h);refine (e.2.1 z a0).congr_of_eventuallyEq ?_
      (Bd f a λh=>o0 (f.Ay 1 h))
     filter_upwards[ZC
      ((Hm f (by norm_num)).mem_nhds o0)] with w k
     exact Bd f a λh=>k (f.Ay 1 h)
   ·rw[Bd f a λh↦
     (A (f.Ay 1 h)) (c.Cm _ d)]
    exact e.2.2.1 z d
  have X:∀ z∈W,DW ((λa=>a z) '' i):=λz _↦
   ⟨1,by rintro _ ⟨a,e,rfl⟩;exact e.2.2.2 z⟩
  have s:c.circle 1⊆W:=λ_ ⟨z,d,h⟩ E0=>by
   have o:=((c.Cg (by norm_num)).mp (h▸E0)).2;rw[c.chart.right_inv (c.closedBall_subset_target (by norm_num)
    (Xm d)),Xs.mp d] at o
   norm_num at o
  have T:=s ⟨1,by simp,rfl⟩;have u0:=((Rg g V ⟨0,I⟩ (λ_ e=>e.1) V0 U0).resolve_right
    λC0=>C0 _ T (X _ T)).2
  let P:S->Z:=Ft i;have J:0<B-u j:=by linarith[hB d0]
  let R:S->Z:=λz=>(B-u j)⁻¹*(u z-u j);have I0:R∈i:=⟨(((r.mono (QR _)).Qh g
    (Cx (u j) W)).const_smul (XP.mpr J.le)).congr g
    λ_ _=>rfl,Xz.mul ((r.1.mono (QR _)).sub Xz),λz d=>mul_nonpos_of_nonneg_of_nonpos (XP.mpr J.le)
     (XW.mpr (c0 d)),λz=>by dsimp only[R];rw[inv_mul_le_iff₀ J];linarith[hB z]⟩
  have T0:=Qb g V u0
   (λz d=>MB (X z d) ⟨0,I,rfl⟩) m0
   ((UX (inv_pos.mpr J) (sub_pos.mpr w0)).trans_le
    (MB (X d0 m0) ⟨R,I0,rfl⟩)).ne'
  have ⟨v0,N0,O0⟩:=(c.Fr (by norm_num:(1:Z)<=2)).exists_isMinOn
    (Oy c OY) (u0.continuousOn.mono s)
  let α:Z:=P v0;have P0:=T0 v0 (s N0);refine H0 _ (G6 c (by norm_num) AW) ⟨CQ 2/α,?_⟩;rintro _ ⟨v,hv,rfl⟩;let D:S->Z:=v ⊔ 0;have k0:=Ul c hv (Jr c);have ⟨G,⟨K,hK,J0⟩,_⟩:=k0;have F:E⊆({p}ᶜ : Set S):=λz d hp↦
   d ((Y0.mp hp).symm▸c.Cp (by norm_num))
  have ⟨t,Q,f0⟩:=(c.Fr (by norm_num:(1:Z)<=2)).exists_isMaxOn
    (Oy c OY)
    (G.1.mono (s.trans (l.trans F)))
  have ⟨xm,M0,L0⟩:=(c.Fr (by norm_num:(1/2:Z)<=2)).exists_isMaxOn
    (Oy c (by norm_num))
    (G.1.mono λz d=>F λU=>by linarith[((c.Dc (by norm_num)).mp d).2,((c.Bz (by norm_num)).mp U).2])
  let M:Z:=D t;let m:Z:=D xm;have j0:0<=m:=Zh (v xm) 0;have X0:m<=M+CQ 2:=by
   have ⟨zm,z0,A0⟩:=M0;have H:=Xs.mp z0;have o:=Lg c k0 (λ_ d=>f0 d) zm
    ⟨by rw[Yb,H];norm_num,λh0=>by rw[Y0.mp h0,SB] at H;norm_num at H⟩
   rw[A0,H,Real.log_div AW WY,Real.log_one,zero_sub] at o;linarith
  have e0:∀ a∈i,∀ z∈W,D z+m*a z<=m:=λa e=>by
   by_contra! ⟨z,C,F0⟩;let n:S->Z:=λw=>D w+m*a w;have S0:=(Tx g (G.mono (l.trans F))
     (e.1.const_smul j0)).congr g λ_ _=>rfl
   have s0:Xg n E:=(G.1.mono F).add (Xz.mul e.2.1);have r0:∀ w∈c.circle (1/2:Z),n w<=m:=λw k=>by have:D w<=m:=L0 k;dsimp only[n];nlinarith[e.2.2.1 w k]
   have t0:∀ w,w∉K->n w<=m:=λw k=>by dsimp only[n];nlinarith[J0 w k,e.2.2.2 w]
   have n0:=by_contra λh=>by linarith[t0 z h]
   have h0:NN E:=(c.D6 (by norm_num)).isClosed_compl;have ⟨mO,x0,p0⟩:=(hK.inter_right h0).exists_isMaxOn
    ⟨z,n0,l C⟩ (s0.mono Yv)
   have R0:=F0.trans_le (p0 ⟨n0,l C⟩);have B0:=(i0 x0.2).resolve_right λhC=>by linarith[r0 mO hC]
   have N:=S0.Lr g V B0 λw K0↦
    if l0:w∈K then p0 ⟨l0,l K0⟩ else (t0 w l0).trans R0.le
   have ⟨ξ,q0,Q0⟩:=Set.not_subset.mp λh↦
    ((isClopen_iff.mp ⟨closure_subset_iff_isClosed.mp h,g⟩).resolve_left
     (Set.Nonempty.ne_empty ⟨_,T⟩)▸Z0 p:p∈W)
     (c.Ay _ (c.Cp (by norm_num)))
   have g0:=JH l h0;have b1:=Set.EqOn.of_subset_closure (show EqOn n (λ_=>n mO) W from N)
    (s0.mono g0) Xz CE Subset.rfl q0
   linarith[r0 ξ ((i0 (g0 q0)).resolve_left Q0)]
  have W0:M+m*P t<=m:=by
   rcases j0.lt_or_eq with O | O
   ·have o:P t<=(m-M)/m:=csSup_le ⟨0,0,I,rfl⟩<|by rintro _ ⟨a,e,rfl⟩;rw[IL O];linarith[e0 a e t (s Q)]
    rw[IL O] at o;linarith
   ·have:=e0 0 I t (s Q);simp only[<- O] at this ⊢; linarith
  have a1:α<=P t:=O0 Q;have D0:M<=CQ 2/α:=by rw[IL P0];nlinarith[show M<=m by nlinarith]
  exact ((AM (v _) 0).trans (f0 ⟨1,by simp,rfl⟩)).trans D0
 have N:=r.Lr FU CM (Z0 j) λz _↦
  if d:z∈c.closedDisc (1/2:Z) then G0 z d else y0 z d
 exact (N x (Z0 x)).trans (N y (Z0 y)).symm
lemma Pc(t:Ky S):Bj S:=by
 intro q d r l b u E D ⟨B,p⟩ M A;classical
 let v:S->Z:=λx=>if x∈d.disc r then M else max (u x) M
 have f:∀ x∈d.closedDisc r,v x=M:=λx H=>by
  by_cases n:x∈d.disc r;·simp[v,n]
  ·simp[v,A x (Q1 d l b.le H n)]
 have m:Xg v univ:=by
  rw[show (univ:Set S)=(d.disc r)ᶜ ∪ d.closedDisc r by ext y;simp;exact (em (y∈d.disc r)).symm.imp_right λh=>d.Ay r h];exact (continuousOn_union_iff_of_isClosed (d.D6 b.le).isClosed_compl
   (d.Cr b.le).isClosed).mpr
   ⟨(D.sup (Xz (c:=M))).congr λy a=>by simp[v,show y∉d.disc r from a],Xz.congr λy a=>f y a⟩
 have F:Ao v univ:=⟨m,λe C=>by
  have i:Xg (v∘e.symm) (e.symm ⁻¹' (univ:Set S)∩e.target):=m.comp (e.continuousOn_symm.mono Yv) λ_ _=>trivial;refine ⟨i,λz o=> ?_⟩;by_cases j:e.symm z∈d.closedDisc r
  ·exact ((BR M).Cc).Dq
    (by simpa using e.open_target) i
    (λw _=>by by_cases G:e.symm w∈d.disc r<;>simp[v,G]) o (f _ j)
  ·have k:=Hm d b.le;exact (((E.sup k (Cx M _).Cc).congr k λy a=>by
    simp[v,show y∉d.disc r from λs=>a (d.Ay r s)]).2
    e C).jG z ⟨j,o.2⟩⟩
 intro x I;have g:=t v F ⟨max B M,λy=>by
  by_cases a:y∈d.disc r;·simp[v,a]
  ·simp only[v,Zg a];exact QO (p y a) GM⟩ x q
 rw[f q (d.Ay r (d.Cp l))] at g;simp only[v,Zg (show x∉d.disc r from I)] at g;exact (AM (u x) M).trans_eq g
end Parabolic
section Wh
variable {S:Type*} [Xb S] [Xf ℂ S] [Xr 𝓘(ℂ) 1 S] [Yw S]
lemma Pv[Xk S]:(∃ f:S->o,ZK L L f/\(∀ x,‖f x‖<=1)∧∃ x y,f x≠f y)∨(Ky S/\Bj S):=by
 have ⟨p⟩:=(FE:DY S);have ⟨d,_⟩:=E2 p VB;rcases Uq d with ⟨i,e⟩ | n
 ·have ⟨f,j,l,k,g⟩:=Vs d i e;let q:=d.chart.symm 1;have m:q≠p:=by
   have h:=d.chart.right_inv (d.Bx GM
    (show 1∈ball (0:o) 2 by simp))
   change d.chart q=1 at h;intro a;rw[a,d.jY] at h;exact PA h
  refine Or.inl ⟨f,j,λx=>(g x).le,q,p,?_⟩;intro a;have c:=k q m;rw[a,l,SB] at c;exact (LN _).ne' c.symm
 ·have b:=Qw d n;exact Or.inr ⟨b,Pc b⟩
end Wh
end Complex.Uniformization
namespace Complex.Uniformization
open Complex Filter Function InnerProductSpace Metric OnePoint Real Set TauCeti Topology
open OMA.S_mo_116040
open scoped Manifold
local instance:Xf o (W o):=Ad.chartedSpace
section Va
variable {S:Type*} [Xb S] [Xf ℂ S] [Xr 𝓘(ℂ) 1 S]
lemma Px{p:S}(d:Av S p){h:S->Z}{r:Z}(hr:r<=2)(a:Xg h (d.circle r)):Xg (h∘d.chart.symm) (sphere (0:o) r):=a.comp (d.chart.continuousOn_symm.mono
  (Xm.trans (d.closedBall_subset_target hr))) λz b=>⟨z,b,rfl⟩
lemma Ss{p:S}(d:Av S p){h:S->Z}(a:Xg h (d.circle 1)):Y4 (h∘d.chart.symm) 0 1:=(OP (α:=Z)▸Px d (by norm_num) a).circleIntegrable'
lemma Ls{p:S}(d:Av S p){r:Z}(m:0<=r)(g:r<=2){f:S->Z}(c:Xg f (d.circle r)):∃ b∈d.circle r,∃ a∈d.circle r,∀ x∈d.circle r,f b<=f x/\f x<=f a:=by
 have e:(d.circle r).Nonempty:=⟨d.chart.symm r,r,by simp[m],rfl⟩;have ⟨b,i,l⟩:=(d.Fr g).exists_isMinOn e c;have ⟨a,j,k⟩:=(d.Fr g).exists_isMaxOn e c;exact ⟨b,i,a,j,λx h=>⟨l h,k h⟩⟩
lemma Nv{p:S}(d:Av S p){r:Z}(hr:r<=2):d.closedDisc r=d.disc r∪d.circle r:=by ext x;simp[d.Cg hr,d.Bz hr,d.Dc hr,le_iff_lt_or_eq,and_or_left]
lemma Wj{p:S}(d:Av S p){r:Z}(hr:r<=2):(d.disc r)ᶜ = (d.closedDisc r)ᶜ ∪ d.circle r:=by
 ext x;by_cases a:x∈d.chart.source<;>
  simp[d.Bz hr,d.Cg hr,d.Dc hr,a,OI,le_iff_lt_or_eq,eq_comm]
 tauto
lemma O1{p:S}(d:Av S p){x:S}(hx:x∈d.disc 1):d.chart x∈ball (0:o) |(1:Z)| :=by simpa using ((d.Bz (by norm_num)).mp hx).2
lemma Fy{p:S}(d:Av S p){h:S->Z}(b:Xg h (d.circle 1)):Xg (Cq d h) (d.closedDisc 1):=by
 have e:=Nv d (r:=1) (by norm_num);intro x l;by_cases c:x∈d.disc 1
 ·exact ((Ke d b).continuousOn.continuousAt
   ((d.D6 (by norm_num)).mem_nhds c)).continuousWithinAt
 ·have f:x∈d.circle 1:=(e▸l).resolve_left c;have ⟨g,m⟩:=(d.Dc (by norm_num)).mp f;rw[e];simp_rw[FV,GD,Bd d h c];refine ⟨?_,(b x f).congr' (Yd X0 λy a↦
   (Bd d h λi=>by linarith[((d.Bz (by norm_num)).mp i).2,((d.Dc (by norm_num)).mp a).2]).symm)⟩
  have k:=TauCeti.He
   (OP (α:=Z)▸Px d (by norm_num) b) (by simpa using m)
  have j:=tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((d.chart.continuousAt g).mono_left ZC)
    (Yd X0 λ_ a=>O1 d a)
  simpa[d.chart.left_inv g] using (k.comp j).congr'
   (Yd X0 λ_ a=>(Cf d h a).symm)
lemma Wq{p:S}(d:Av S p){b c:S->Z}(f:Xg b (d.circle 1))(e:Xg c (d.circle 1))(x:S):Cq d (b+c) x=Cq d b x+Cq d c x:=by
 by_cases a:x∈d.disc 1
 ·rw[Cf d _ a,Cf d _ a,Cf d _ a];exact TauCeti.I9 (Ss d f) (Ss d e)
   (by simpa using ((d.Bz (by norm_num)).mp a).2.ne)
 ·simp[Bd d _ a]
lemma U8{p:S}(d:Av S p)(a:Z)(h:S->Z)(x:S):Cq d (a•h) x=a*Cq d h x:=by
 by_cases b:x∈d.disc 1;·rw[Cf d _ b,Cf d _ b];exact TauCeti.M6 a (h∘d.chart.symm) 0 1 (d.chart x)
 ·simp[Bd d _ b]
lemma Lq{p:S}(d:Av S p){h:S->Z}{M:Z}(b:Xg h (d.circle 1))(a:∀ x∈d.circle 1,h x<=M){x:S}(hx:x∈d.disc 1):Cq d h x<=M:=by
 rw[Cf d h hx,<- TauCeti.Dt (O1 d hx) M];exact TauCeti.F9 (Ss d b) (GY M 0 1)
  (O1 d hx) λz c=>a _ ⟨z,by rwa[OP] at c,rfl⟩
lemma R1{p:S}(d:Av S p){h:S->Z}{m M:Z}(e:Xg h (d.circle 1))(b:∀ x∈d.circle 1,m<=h x/\h x<=M){x:S}(hx:x∈d.closedDisc 1):m<=Cq d h x/\Cq d h x<=M:=by
 by_cases a:x∈d.disc 1
 ·have f:=Lq d (e.const_smul (-1:Z)) (M:= -m)
   (λy c=>by simpa using (b y c).1) a
  rw[U8] at f
  exact ⟨by linarith,Lq d e (λy c=>(b y c).2) a⟩
 ·rw[Bd d h a];exact b x ((Nv d (r:=1) (by norm_num)▸hx).resolve_left a)
lemma P8(n:Bj S){p:S}(d:Av S p){u:S->Z}(f:Ao u (d.closedDisc (1/2))ᶜ)(D:∃ B:Z,∀ x∈(d.closedDisc (1/2))ᶜ,u x<=B){M:Z}(A:∀ J∈d.circle (1/2),∀ ε>0,∀ᶠ x in 𝓝[(d.closedDisc (1/2))ᶜ] J,u x<=M+ε):∀ x∈(d.closedDisc (1/2))ᶜ,u x<=M:=by
 intro x H;refine le_of_forall_pos_le_add λε I=> ?_;let U:Set S:={y:S | ∀ᶠ z in 𝓝 y,z∈(d.closedDisc (1/2))ᶜ -> u z<=M+ε};have s:X1 U:=Yz.mpr λ_ h=>h.eventually_nhds;let O:Set o:=ball (0:o) 1∩d.chart.symm ⁻¹' U;have q:X1 O:=(d.chart.continuousOn_symm.mono
  (d.Bx (by norm_num))).isOpen_inter_preimage Yq s
 have l:sphere (0:o) (1/2)⊆O:=λz k↦
  ⟨by rw[Yb,Xs.mp k];norm_num,Zv.mp (A _ ⟨z,k,rfl⟩ ε I)⟩
 have ⟨w,⟨⟨E,F⟩,G⟩,C⟩:=(((AE (0:o) 1).diff (Yq (x:=(0:o)) (ε:=1/2))).diff
   q).exists_isMinOn
   ⟨(1:o),⟨by simp,by simp;norm_num⟩,λh=>by simpa using h.1⟩
   continuous_norm.continuousOn
 have L:=BL (OI.mp (by simpa using F)) λh↦
  G (l (Xs.mpr h.symm))
 have N:=Yo.mp E;let r:=(1/2+‖w‖)/2;have hr:1/2< r/\r<1:=⟨by dsimp only[r];linarith,by dsimp only[r];linarith⟩;have e:∀ y∈d.closedDisc r,y∈(d.closedDisc (1/2))ᶜ -> u y<=M+ε:=λy a i=>by
  have ⟨j,v⟩:=(d.Cg (by linarith)).mp a;have K:=not_le.mp λh↦
   i ((d.Cg (by norm_num)).mpr ⟨j,h⟩)
  have c:=by_contra λc=>by have:‖w‖<=‖d.chart y‖:=C ⟨⟨Yo.mpr (by linarith),by simp;linarith⟩,c⟩;dsimp only[r] at v;linarith
  exact (by simpa[d.chart.left_inv j] using c.2:y∈U).self_of_nhds i
 by_cases g:x∈d.disc r;·exact e x (d.Ay r g) H
 ·have b:(d.disc r)ᶜ ⊆ (d.closedDisc (1/2))ᶜ :=compl_subset_compl.mpr (FO (EU hr.1));exact n p d r (by linarith) (by linarith) u
   (f.mono ((compl_subset_compl.mpr (d.Ay r)).trans b))
   (f.1.mono b) (D.imp λB m y a=>m y (b a)) (M+ε)
   (λy a=>e y (d.Cm r a) λt=>by linarith[((d.Dc (by linarith)).mp a).2,((d.Cg (by norm_num)).mp t).2]) x g
lemma Sx[Yw S]{p:S}(d:Av S p){g:S->Z}{m M:Z}(hg:Xg g (d.circle (1/2)))(F:∀ j∈d.circle (1/2),m<=g j/\g j<=M){k:S}(L:k∈d.circle (1/2)){ε:Z}(s0:0<ε):∃ b:S->Z,(∀ v,Ao v (d.closedDisc (1/2))ᶜ → Ao (v+b) (d.closedDisc (1/2))ᶜ)∧(∃ B,∀ x∈(d.closedDisc (1/2))ᶜ,b x<=B)∧(∀ j∈d.circle (1/2),∀ᶠ x in 𝓝[(d.closedDisc (1/2))ᶜ] j,b x<=g j)∧(∀ᶠ x in 𝓝[(d.closedDisc (1/2))ᶜ] k,g k-ε<b x):=by
 have ⟨O,N⟩:=(d.Dc (by norm_num)).mp L;let a:=d.chart k;have a0:a≠0:=λh=>by simp[a,h] at N
 let w:o->Z:=λz=>(1-a/z).re;have d0:∀ z:o,z≠0->w z*(2*‖z‖^2)=‖z‖^2-1/4+‖z-a‖^2:=λz u=>by
   have E:BT a=1/4:=by rw[AX,show ‖a‖=1/2 from N];norm_num
   simp only[w,LD,Complex.one_re,Complex.div_re,<- AX];field_simp[(SC.mpr u).ne'];simp only[EK,LD,PE] at E ⊢;ring_nf at E ⊢; linarith
 have e0:∀ z:o,1/2<=‖z‖->0<=w z:=λz u=>by have:=d0 z (BC.mp (by linarith));nlinarith[JP (‖z‖-1/2)]
 have ⟨u0,q0,r0⟩:=Metric.continuousWithinAt_iff.mp
  (Px d (by norm_num) hg a (Xs.mpr N))
  (ε/2) (EN s0)
 let n:=min u0 (1/2);have p0:0<n:=YN q0 (by norm_num);have x0:n<=1/2:=NJ _ _;let A:=2*(M-m+1)/n^2;have i0:0<A:=OU (by linarith[F k L]) (sq_pos_of_pos p0);let e:o->Z:=λz=>g k-ε/2-A*w z;have h0:ZH e ({0}ᶜ : Set o):=(BR _).sub (HarmonicOnNhd.const_smul (c:=A) λ_ u↦
   (Xx.sub (Xx.div Ya u)).harmonicAt_re)
 have g0:∀ z:o,1/2<=‖z‖->‖z‖<=1->n<=‖z-a‖->e z< m:=λz o0 v0 w0=>by
  have:=d0 z (BC.mp (by linarith));have h3:n^2/2<=w z:=by nlinarith[JP (‖z‖-1/2),JP (‖z-a‖-n),X4 (show ‖z‖^2<=1 by nlinarith) (e0 z o0)]
  have h4:=X4 h3 i0.le;rw[show A*(n^2/2)=M-m+1 by dsimp only[A];field_simp] at h4;dsimp only[e];linarith[(F k L).2]
 have P:∀ {y},y∈d.chart.source->d.chart y≠0->X5 (λx=>e (d.chart x)) y:=λq H=>(h0 _ H).1.continuousAt.comp (d.chart.continuousAt q);let b:S->Z:=λx=> @ite _ (x∈d.disc 1) (CY _) (max (e (d.chart x)) m) m;have W:∀ x∈(d.closedDisc (1/2))ᶜ,b x<=max (g k-ε/2) m:=λx t=>by
  by_cases i:x∈d.disc 1
  ·simp only[b,EV i];have:=e0 (d.chart x) (not_le.mp λh=>t ((d.Cg (by norm_num)).mpr
    ⟨d.C9 (by norm_num) i,h⟩)).le
   exact QO (by dsimp only[e];nlinarith) GM
  ·simp[b,Zg i]
 refine ⟨b,λv hv=> ?_,⟨_,W⟩,λj J=> ?_,?_⟩
 ·have R:NN (d.closedDisc (1/2)):=(d.Cr (by norm_num)).isClosed;have X:∀ {y},y∈d.chart.source->y∈(d.closedDisc (1/2))ᶜ -> d.chart y≠0:=λq I H=>I ((d.Cg (by norm_num)).mpr ⟨q,by simp[H]⟩);have U:∀ {V},X1 V->V⊆(d.closedDisc (1/2))ᶜ →(∀ y∈V,b y=m)->Ao (v+b) V:=λl G k0↦
   ((hv.mono G).Qh l (Cx (-m) _)).congr l
    λy f=>by simp[k0 y f]
  refine Iq λx t=> ?_;by_cases i:x∈d.disc 1
  ·let C:=d.disc 1 \ d.closedDisc (1/2);have D:X1 C:=(d.D6 (by norm_num)).sdiff R;have t0:Aq (λy=>e (d.chart y)) C:=Da λy ⟨c0,I⟩↦
     have q:=d.C9 (by norm_num) c0
     ⟨d.chart,d.jQ,q,(Yr<|Eventually.mono (d.chart.open_target.mem_nhds
       (d.chart.map_source q)) λz u=>Xc e (d.chart.right_inv u)).2
      (h0 _ (X q I))⟩
   have T:Ao v C:=hv.mono λ_ h=>h.2;refine ⟨C,D,⟨i,t⟩,λ_ h=>h.2,((T.Qh D t0.neg).sup D
     (T.Qh D (Cx (-m) C))).congr D λy f=> ?_⟩
   simp only[b,Pi.add_apply,EV f.1,Pi.sup_apply,Pi.sub_apply,sub_neg_eq_add];exact (max_add_add_left (v y) (e (d.chart y)) m).symm
  ·by_cases b0:x∈d.closedDisc 1
   ·let Q:=d.chart.source \ d.closedDisc (1/2);have j0:=d.chart.open_source.sdiff R;let V:={y∈Q | e (d.chart y)< m};have l:X1 V:=ContinuousOn.isOpen_inter_preimage (s:=Q)
     (λy f=>(P f.1 (X f.1 f.2)).continuousWithinAt) j0 XQ
    have ⟨m0,l0⟩:=(d.Dc (by norm_num)).mp
     ((Nv d (r:=1) (by norm_num)▸b0).resolve_left i)
    refine ⟨V,l,⟨⟨m0,t⟩,g0 _ (by linarith) l0.le
     (by linarith[RH (d.chart x) a])⟩,λ_ h=>h.1.2,U l (λ_ h=>h.1.2) λy f=>by by_cases c0:y∈d.disc 1<;>simp[b,EW f.2.le]⟩
   ·have l:X1 (d.closedDisc 1)ᶜ :=(d.Cr (by norm_num)).isClosed.isOpen_compl;have G:(d.closedDisc 1)ᶜ ⊆ (d.closedDisc (1/2))ᶜ :=compl_subset_compl.mpr (FO (X6 (by norm_num)));exact ⟨(d.closedDisc 1)ᶜ,l,b0,G,U l G λy f↦
     Zg λhD=>f (d.Ay 1 hD)⟩
 ·have ⟨f0,K⟩:=(d.Dc (by norm_num)).mp J;by_cases Y:‖d.chart j-a‖<n
  ·have E:=r0 (Xs.mpr K)
    (by rw[BQ];exact Y.trans_le (ME _ _))
   simp only[comp_apply,a,d.chart.left_inv f0,d.chart.left_inv O,CO,VN] at E
   exact Yd X0 λx t↦
    (W x t).trans (max_le (by linarith) (F j J).1)
  ·filter_upwards[ZC<|(P f0 λh=>by simp[h] at K).preimage_mem_nhds
     (XQ.mem_nhds (g0 _ K.ge (by linarith) (OI.mp Y)))] with x hx
   change e (d.chart x)< m at hx
   by_cases i:x∈d.disc 1<;>simp[b,EW hx.le,(F j J).1]
 ·filter_upwards[ZC<|(P O a0).preimage_mem_nhds
   (isOpen_Ioi.mem_nhds (by change g k-ε<e a;simp[e,w,UO a0];linarith)),ZC<|(d.D6 (r:=1) (by norm_num)).mem_nhds
    ((d.Bz (by norm_num)).mpr ⟨O,by linarith⟩)] with x n0 i
  simp only[b,EV i]
  exact n0.trans_le (AM _ _)
def Sz{p:S}(d:Av S p)(g:S->Z):Set (S->Z):=
 {v:S->Z | Ao v (d.closedDisc (1/2))ᶜ ∧(∃ B:Z,∀ x∈(d.closedDisc (1/2))ᶜ,v x<=B)∧∀ a∈d.circle (1/2),∀ b>0,∀ᶠ x in 𝓝[(d.closedDisc (1/2))ᶜ] a,v x<=g a+b}
def Ce{p:S}(d:Av S p)(g:S->Z)(x:S):Z:=@ite _ (x∈(d.closedDisc (1/2))ᶜ) (CY _)
  (Ft (Sz d g) x) (g x)
lemma Rr{p:S}(d:Av S p)(g:S->Z){x:S}(hx:x∈d.circle (1/2)):Ce d g x=g x:=Zg λa=>a (d.Cm _ hx)
lemma Dr[Yw S][Yn S](a0:Bj S){p:S}(d:Av S p){g:S->Z}(J:Xg g (d.circle (1/2))):Aq (Ce d g) (d.closedDisc (1/2))ᶜ ∧ Xg (Ce d g) (d.disc (1/2))ᶜ ∧(∀ x∈d.circle (1/2),Ce d g x=g x)∧(∃ B:Z,∀ x∈(d.disc (1/2))ᶜ,|Ce d g x| <= B):=by
 let i:=(d.closedDisc (1/2))ᶜ;let N:=d.circle (1/2);let e:=Sz d g;have D:X1 i:=(d.Cr (by norm_num)).isClosed.isOpen_compl;obtain ⟨u0,-,t0,-,A⟩:=Ls d (by norm_num) (by norm_num) J;let j:=g u0;let t:=g t0;have F:(λ_:S=>j)∈e:=⟨(Cx j i).Cc,⟨j,λ_ _=>GM⟩,λc b s l=>Zn λ_=>by linarith[(A c b).1]⟩;have Y:∀ v∈e,∀ x∈i,v x<=t:=λv a↦
  P8 a0 d a.1 a.2.1 λc b s l↦
   (a.2.2 c b s l).mono λ_ h=>h.trans (by linarith[(A c b).2])
 have q0:∀ v∈e,∀ w∈e,v ⊔ w∈e:=λv a w W↦
  ⟨a.1.sup D W.1,let ⟨L,O⟩:=a.2.1;let ⟨M,P⟩:=W.2.1
   ⟨max L M,λx m=>QO (O x m) (P x m)⟩,λc b s l↦
    ((a.2.2 c b s l).and (W.2.2 c b s l)).mono λ_ h=>max_le h.1 h.2⟩
 have p0:∀ v∈e,∀ (q:S) (f:Av S q),f.closedDisc 1⊆i→ Cq f v∈e:=λv a q f I↦
  ⟨Hd f D a.1 I,a.2.1.imp λB hB x k=>by
    by_cases c0:x∈f.disc 1
    ·exact Lq f (a.1.1.mono ((f.Cm 1).trans I))
      (λy n=>hB y (I (f.Cm 1 n))) c0
    ·rw[Bd f v c0];exact hB x k,λc b s l=>by
    filter_upwards[a.2.2 c b s l,ZC<|(f.Cr (by norm_num)).isClosed.isOpen_compl.mem_nhds
      λV=>I V (d.Cm _ b)] with x m s0
    rwa[Bd f v λhD=>s0 (f.Ay 1 hD)]⟩
 have R:∀ x∈i,DW ((λv=>v x) '' e):=λx m↦
  ⟨t,by rintro _ ⟨v,a,rfl⟩;exact Y v a x m⟩
 have n0:Aq (Ft e) i:=by
  rcases Rg D (J3 d (by norm_num) (by norm_num))
   ⟨_,F⟩ (λv a=>a.1) q0 p0 with ⟨-,K⟩ | r0
  ·exact K
  ·have b0:d.chart.symm (1:o)∈i:=λV=>by have G:=((d.Cg (by norm_num)).mp V).2;rw[d.chart.right_inv (d.closedBall_subset_target (r:=1) (by norm_num) (by simp))] at G;norm_num at G
   exact (r0 _ b0 (R _ b0)).elim
 have K:Aq (Ce d g) i:=n0.congr D λx m=>by dsimp only[Ce];exact EV m
 have H:∀ x∈N,Ce d g x=g x:=λx m=>Rr d g m;have j0:∀ c∈N,BW (Ft e) (𝓝[i] c) (𝓝 (g c)):=λc b=>by
  rw[HK];intro s l;have ⟨E,l0,k0,f0,h0⟩:=Sx d J A b l;have ⟨Q,m0,⟨M,P⟩,g0,i0⟩:=Sx d J.neg (λz u=>⟨neg_le_neg (A z u).2,neg_le_neg (A z u).1⟩)
    b l
  have o0:E∈e:=⟨KK E▸l0 0 (Cx 0 i).Cc,k0,λz u e0 d0=>(f0 z u).mono λ_ h=>by linarith⟩;filter_upwards[h0,i0,X0] with x G T k;have x0:E x<=Ft e x:=MB (R x k) ⟨E,o0,rfl⟩;have v0:Ft e x<= -Q x:=csSup_le ⟨j,_,F,rfl⟩<|by
   rintro _ ⟨v,a,rfl⟩;have ⟨L,O⟩:=a.2.1;have w0:v x+Q x<=0:=P8 a0 d (m0 v a.1)
    ⟨L+M,λy n=>IV (O y n) (P y n)⟩
    (λz u e0 d0=>((a.2.2 z u e0 d0).and (g0 z u)).mono λ_ ⟨G,T⟩↦
     by simp at T;change v _+Q _<=_;linarith) x k
   linarith
  simp at T;rw[CO,VN];exact ⟨by linarith,by linarith⟩
 have U:(d.disc (1/2))ᶜ = i∪N:=Wj d (by norm_num);refine ⟨K,λx X=> ?_,H,max |j| |t|,λx X=> ?_⟩
 ·rcases U▸X with k | C;·exact (K.continuousOn.continuousAt (D.mem_nhds k)).continuousWithinAt
  ·rw[U];simp_rw[FV,GD,H x C];exact ⟨(j0 x C).congr'
    (Yd X0 λ_ n=>(EV n).symm),(J x C).congr'
     (Yd X0 λ_ n=>(H _ n).symm)⟩
 ·have hb:j<=Ce d g x/\Ce d g x<=t:=by
   rcases U▸X with k | C;·dsimp only[Ce];rw[EV k];exact ⟨MB (R x k) ⟨λ_=>j,F,rfl⟩,csSup_le ⟨j,_,F,rfl⟩ (by rintro _ ⟨v,a,rfl⟩;exact Y v a x k)⟩
   ·rw[H x C];exact A x C
  exact RV.mpr ⟨by linarith[neg_abs_le j,AM |j| |t|],by linarith[MA t,Zh |j| |t|]⟩
lemma Wv(c:Bj S){p:S}(d:Av S p){u:S->Z}(f:Aq u (d.closedDisc (1/2))ᶜ)(e:Xg u (d.disc (1/2))ᶜ)(h:∃ B,∀ x∈(d.disc (1/2))ᶜ,|u x| <= B){m M:Z}(g:∀ x∈d.circle (1/2),m<=u x/\u x<=M):∀ x∈(d.disc (1/2))ᶜ,m<=u x/\u x<=M:=by
 have ⟨B,b⟩:=h;have j:=c p d (1/2) (by norm_num) (by norm_num) u f.Cc e
  ⟨B,λx a=>(RV.mp (b x a)).2⟩ M λx a=>(g x a).2
 have i:=c p d (1/2) (by norm_num) (by norm_num) (-u) f.neg.Cc e.neg
  ⟨B,λx a=>neg_le.mp (RV.mp (b x a)).1⟩ (-m) λx a=>neg_le_neg (g x a).1
 exact λx a=>⟨neg_le_neg_iff.mp (i x a),j x a⟩
lemma N1[Yw S][Yn S](b:Bj S){p:S}(d:Av S p){g u:S->Z}(o:Xg g (d.circle (1/2)))(n:Aq u (d.closedDisc (1/2))ᶜ)(r:Xg u (d.disc (1/2))ᶜ)(q:∃ B,∀ x∈(d.disc (1/2))ᶜ,|u x| <= B)(s:∀ x∈d.circle (1/2),u x=g x):∀ x∈(d.disc (1/2))ᶜ,u x=Ce d g x:=by
 have ⟨l,j,k,e,i⟩:=Dr b d o;have ⟨c,f⟩:=q;have h:=Wv b d (n.sub l) (r.sub j)
  ⟨c+e,λx a=>(abs_sub _ _).trans (IV (f x a) (i x a))⟩
  (m:=0) (M:=0) λx a=>by simp[s x a,k x a]
 exact λx a=>Y2.mp (DD (h x a).2 (h x a).1)
lemma S0[Yw S][Yn S](c:Bj S){p:S}(d:Av S p){a b:S->Z}(f:Xg a (d.circle (1/2)))(g:Xg b (d.circle (1/2)))(l:∀ x∈d.circle (1/2),a x= b x):∀ x∈(d.disc (1/2))ᶜ,Ce d a x=Ce d b x:=by
 have ⟨h,i,j,k⟩:=Dr c d f;exact N1 c d g h i k λx e=>(j x e).trans (l x e)
lemma T5[Yw S][Yn S](b:Bj S){p:S}(d:Av S p){c e:S->Z}(f:Xg c (d.circle (1/2)))(g:Xg e (d.circle (1/2))):∀ x∈(d.disc (1/2))ᶜ,Ce d (c+e) x=Ce d c x+Ce d e x:=by
 have ⟨l,m,n,h,j⟩:=Dr b d f;have ⟨o,q,r,i,k⟩:=Dr b d g;exact λx s=>(N1 b d (f.add g) (l.add o) (m.add q)
  ⟨h+i,λy a=>(abs_add_le _ _).trans (IV (j y a) (k y a))⟩
  (λy a=>by simp[n y a,r y a]) x s).symm
lemma P4[Yw S][Yn S](c:Bj S){p:S}(d:Av S p)(a:Z){g:S->Z}(e:Xg g (d.circle (1/2))):∀ x∈(d.disc (1/2))ᶜ,Ce d (a•g) x=a*Ce d g x:=by
 have ⟨f,h,i,B,j⟩:=Dr c d e;exact λx k=>(N1 c d (e.const_smul a) (f.const_smul a)
  (h.const_smul a) ⟨|a| * B,λy b=>by simpa using X4 (j y b) (TT a)⟩
  (λy b=>by simp[i y b]) x k).symm
lemma Sb[Yw S][Yn S](a:Bj S){p:S}(d:Av S p){g:S->Z}{m M:Z}(i:Xg g (d.circle (1/2)))(e:∀ x∈d.circle (1/2),m<=g x/\g x<=M):∀ x∈(d.disc (1/2))ᶜ,m<=Ce d g x/\Ce d g x<=M:=by
 have ⟨j,f,h,c⟩:=Dr a d i;exact Wv a d j f c λx b=>h x b▸e x b
def Eg{p:S}(d:Av S p)(h:S->Z):S->Z:=Ce d (Cq d h)
@[simp]
lemma W5{p:S}(d:Av S p)(h:S->Z)(x:S):Eg d h x=Ce d (Cq d h) x:=rfl
lemma Gl{p:S}(d:Av S p):d.circle 1⊆(d.disc (1/2))ᶜ :=λx b a=>by linarith[((d.Dc (by norm_num)).mp b).2,((d.Bz (by norm_num)).mp a).2]
lemma D3{p:S}(d:Av S p):d.circle (1/2)⊆d.closedDisc 1:=FO (Xm.trans (X6 (by norm_num)))
lemma Di{p:S}(d:Av S p){h:S->Z}(a:Xg h (d.circle 1)):Xg (Cq d h) (d.circle (1/2)):=(Fy d a).mono (D3 d)
lemma Tu[Yw S][Yn S](f:Bj S){p:S}(d:Av S p){c e:S->Z}(b:Xg c (d.circle 1))(a:Xg e (d.circle 1)):∀ x∈(d.disc (1/2))ᶜ,Eg d (c+e) x=Eg d c x+Eg d e x:=λx g↦
  (S0 f d (Di d (b.add a))
   ((Di d b).add (Di d a))
   (λy _=>Wq d b a y) x g).trans
  (T5 f d (Di d b) (Di d a) x g)
lemma U0[Yw S][Yn S](c:Bj S){p:S}(d:Av S p)(a:Z){h:S->Z}(b:Xg h (d.circle 1)):∀ x∈(d.disc (1/2))ᶜ,Eg d (a•h) x=a*Eg d h x:=λx e↦
 (S0 c d (Di d (b.const_smul a))
  ((Di d b).const_smul a) (λy _=>U8 d a h y) x e).trans
 (P4 c d a (Di d b) x e)
lemma T9[Yw S][Yn S](b:Bj S){p:S}(d:Av S p){h:S->Z}{m M:Z}(a:Xg h (d.circle 1))(c:∀ x∈d.circle 1,m<=h x/\h x<=M){x:S}(hx:x∈(d.disc (1/2))ᶜ):m<=Eg d h x/\Eg d h x<=M:=Sb b d (Di d a)
  (λ_ e=>R1 d a c (D3 d e)) x hx
lemma Ua[Yw S][Yn S](j:Bj S){p:S}(d:Av S p){h:S->Z}{m M:Z}(a:Xg h (d.circle 1))(e:∀ x∈d.circle 1,m<=h x/\h x<=M):∃ q:Z × Z,m<=q.1/\q.2<=M/\q.2-q.1<=(2/3:Z)*(M-m)∧∀ x∈d.circle 1,q.1<=Eg d h x/\Eg d h x<=q.2:=by
 have g:=Di d a;have ⟨o,b,i,c,k⟩:=Ls d (by norm_num) (by norm_num) g;have f:d.circle (1/2)⊆d.disc 1:=FO (Xm.trans (EU (by norm_num)));refine ⟨(Cq d h o,Cq d h i),(R1 d a e (D3 d b)).1,(R1 d a e (D3 d c)).2,?_,λx l=>Sb j d g k x (Gl d l)⟩;rw[Cf d h (f c),Cf d h (f b)];exact R5 (Px d (by norm_num) a)
  (λr n=>e _ ⟨r,n,rfl⟩)
  (Xs.mpr ((d.Dc (by norm_num)).mp c).2)
  (Xs.mpr ((d.Dc (by norm_num)).mp b).2)
lemma Pk[Yw S][Yn S](g:Bj S){p:S}(d:Av S p){b:S->Z}(P:Xg b (d.circle 1)):∃ (h:S->Z) (c:Z),Xg h (d.circle 1)∧∀ x∈d.circle 1,Eg d h x+b x=h x+c:=by
 let e:O->S->Z:=λk=>(Eg d)^[k] b;have l:∀ k,Xg (e k) (d.circle 1):=Nat.rec P λk E=>by rw[show e (k+1)=Eg d (e k) from iterate_succ_apply' _ k b];exact (Dr g d (Di d E)).2.1.mono (Gl d)
 obtain ⟨F,G,V,-,a0⟩:=Ls d (by norm_num) (by norm_num) P;let B:(k:O)->{q:Z × Z // ∀ x∈d.circle 1,q.1<=e k x/\e k x<=q.2}:=Nat.rec ⟨(b F,b V),a0⟩ λk q↦
   let h:=Ua g d (l k) q.2
   ⟨h.choose,by simpa only[e,iterate_succ_apply'] using h.choose_spec.2.2.2⟩
 let m:O->Z:=λk=>(B k).1.1;let M:O->Z:=λk=>(B k).1.2;have C:∀ k,m k<=m (k+1)/\M (k+1)<=M k∧ M (k+1)-m (k+1)<=(2/3:Z)*(M k-m k):=λk↦
  let h:=(Ua g d (l k) (B k).2).choose_spec
  ⟨h.1,h.2.1,h.2.2.1⟩
 have d0:∀ k,M k-m k<=(2/3:Z)^k*(M 0-m 0):=Nat.rec (by simp) λk E=>by have:=(C k).2.2;rw[XF];nlinarith
 have R:=λj k↦
  (monotone_nat_of_le_succ (λi=>(C i).1) (AM j k)).trans
   ((((B _).2 F G).1.trans ((B _).2 F G).2).trans
    (antitone_nat_of_succ_le (λi=>(C i).2.1) (Zh j k)))
 let c:Z:=sSup (range m);have b0:∀ k,m k<=c/\c<=M k:=λk↦
  ⟨MB ⟨M 0,by rintro _ ⟨j,rfl⟩;exact R j 0⟩ ⟨k,rfl⟩,csSup_le ⟨m 0,0,rfl⟩ (by rintro _ ⟨j,rfl⟩;exact R j k)⟩
 let u:O->Z:=λk=>(2/3:Z)^k*(M 0-m 0);have D:Summable u:=(summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _;have w:∀ k,∀ x∈d.circle 1,‖e k x-c‖<=u k:=λk x n=>by rw[DV,RV];have v:=(B k).2 x n;have I:=b0 k;have J:=d0 k;constructor<;>linarith
 let h:S->Z:=λx=>∑' k,(e k x-c);have A:Xg h (d.circle 1):=continuousOn_tsum (λk=>(l k).sub Xz) D w;refine ⟨h,c,A,λx n=> ?_⟩;have o:=Gl d n;have T:∀ {s t},Xg s (d.circle 1)->Xg t (d.circle 1)→ Eg d (s-t) x=Eg d s x-Eg d t x:=λW H=>by have:=Tu g d H (W.sub H) x o;rw[add_sub_cancel] at this;linarith
 have Q:=λa↦
  have L:=T9 g d Xz (m:=a) (M:=a)
   (λ_ _=>⟨GM,GM⟩) o
  DD L.2 L.1
 let f:O->S->Z:=λN y=>∑ k∈Finset.range N,(e k y-c);have r:∀ N,Xg (f N) (d.circle 1):=λN↦
  continuousOn_finsetSum _ λk _=>(l k).sub Xz
 have e0:∀ N,Eg d (f N) x+b x=f N x+e N x:=by
  intro N;induction N with
  | zero=>simpa[f,e] using Q 0
  | succ N E=>
   have v:f (N+1)=f N+(e N-λ_=>c):=by ext z;simp only[f,Pi.add_apply,Pi.sub_apply,Finset.sum_range_succ]
   have I:=Tu g d (r N)
    ((l N).sub (Xz (c:=c))) x o
   rw[<- v,T (l N) Xz,Q c] at I
   have J:=X9 v x
   have h4:=X9 (iterate_succ_apply' (Eg d) N b) x
   simp at J;change e (N+1) x=_ at h4;linarith
 refine eq_of_forall_dist_le λU h0=> ?_;have ⟨N,X,Y⟩:=((tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum_nat D w) (U/3)
   (by positivity)).and (HK.mp D.tendsto_atTop_zero (U/3)
   (by positivity))).exists
 have K:=λy hy↦
  (CO _ _▸X y hy).le
 have c0:=T9 g d (A.sub (r N))
  (λz hz=>RV.mp (K z hz)) o
 rw[T A (r N)] at c0;have f0:=RV.mp<|(DV _▸w N x n).trans<|(MA _).trans<| by simpa using Y.le
 have g0:=RV.mp (K x n);have ht:=e0 N;rw[CO,RV];constructor<;>linarith
end Va
end Complex.Uniformization
namespace Complex.Uniformization
open Complex Filter Function InnerProductSpace Metric OnePoint Real Set TauCeti Topology
open OMA.S_mo_116040
open scoped Manifold ContDiff ComplexConjugate
local instance:Xf o (W o):=Ad.chartedSpace
local instance:Xr L 1 (W o):=by let:=Ad.isManifold;exact DC (show (1:ℕ∞ω)<=ω from by simp)
section V0
variable {S:Type*} [Xb S] [Xf ℂ S] [Xr 𝓘(ℂ) 1 S]
omit [Xr 𝓘(o) 1 S] in
lemma Ti{e:ZD S o}(b:e∈Zz L 1 S){z:o}(a:z∈e.target):X2 L L e.symm z:=((AK b z a).mdifferentiableWithinAt
  AW).mdifferentiableAt (e.open_target.mem_nhds a)
lemma Pj[Yw S][Xk S](m:Bj S)(p:S):∃ (F:S->W8 o) (K:Set S) (B:Z),IsCompact K/\ZK ZM ZM F/\F p=infty∧(∀ x:S,x≠p->F x≠infty)∧(∀ x∉K,x≠p/\‖Ad.affineChart (F x)‖<=B)∧∀ (u:S->W8 o) (a:o),ZK ZM ZM u->u p≠infty→∃ v:o,∀ f:S->o,f p=v→(∀ᶠ x in 𝓝 p,x≠p→ f x=(Ad.affineChart (F x)-a)*(Ad.affineChart (u x)-Ad.affineChart (u p)))→ X2 ZM ZM f p:=by
 classical
 have ⟨d,_⟩:=E2 p VB;let n:o->o->Z:=λc z=>(c/z-conj c*z).re;have E0:Xg d.chart (d.circle (1/2)):=d.chart.continuousOn.mono ((d.Cm _).trans
   (d.Gw (by norm_num)))
 have w1:∀ x∈d.circle (1/2),d.chart x≠0:=λx e j=>by have h:=((d.Dc (by norm_num)).mp e).2;rw[j,SB] at h;norm_num at h
 have J:∀ c,Xg (n c∘d.chart) (d.circle (1/2)):=λc↦
  continuous_re.comp_continuousOn
   ((Xz.div E0 w1).sub (Xz.mul E0))
 have ⟨jV,e0,f0,X0⟩:=Pk m d
  ((Dr m d (J 1)).2.1.mono (Gl d))
 have ⟨jZ,u0,g0,Z0⟩:=Pk m d
  ((Dr m d (J (-I))).2.1.mono (Gl d))
 obtain ⟨a,b,s1,t1⟩:∃ a b:Z,(a≠0∨b≠0)/\a*e0+b*u0=0:=if x0:e0=0 then ⟨1,0,.inl AW,by simp[x0]⟩
  else ⟨-u0,e0,.inr x0,by ring⟩
 let k:o:=a-b*I;have z1:k≠0:=λj=>s1.elim
  (λha=>ha<|by simpa[k] using Xc MU j)
  (λhb=>hb<|by simpa[k] using Xc SN j)
 have D1:n k∘d.chart=a•(n 1∘d.chart)+b•(n (-I)∘d.chart):=by ext x;dsimp only[n,comp_apply,Pi.add_apply,Pi.smul_apply,EC];set z:=d.chart x;rw[show (a-b*I)/z-conj ((a:o)-b*I)*z=(a:o)*(1/z-conj (1:o)*z)+(b:o)*(-I/z-conj (-I)*z) by simp;ring,add_re,re_ofReal_mul,re_ofReal_mul]
 have h0:ZH (n k) ({(0:o)}ᶜ):=λ_ i↦
  ((Xx.div Ya i).sub (Xx.mul Ya)).harmonicAt_re
 let h:S->Z:=a•jV+b•jZ;have V:=(f0.const_smul a).add (g0.const_smul b);have P:=Dr m d
  ((Fy d V).mono (D3 d))
 have Q:=Dr m d (J k);have t0:=((Ke d V) d.chart d.jQ).mono λz i↦
   ⟨⟨z,i,rfl⟩,d.Bx (r:=1) (by norm_num) i⟩
 let T:S->Z:=λx=>Cq d h x+n k (d.chart x);let H:S->Z:=λx=>Ce d (Cq d h) x+Ce d (n k∘d.chart) x;have a1:∀ x∈d.disc 1 \ d.closedDisc (1/2),H x=T x:=by
  let K:Set o:=ZL 0 1 \ ball 0 (1/2);let A:Set o:=ball 0 1 \ ZL 0 (1/2);let w:o->Z:=λz=>H (d.chart.symm z)-Cq d h (d.chart.symm z)-n k z;have X:IsCompact K:=(AE 0 1).diff Yq;have i0:IK K=A:=by rw[show K=ZL 0 1∩(ball 0 (1/2))ᶜ from rfl,interior_inter,interior_closedBall _ AW,interior_compl,NA _ (by norm_num)];rfl
  have j0:K⊆d.chart.target:=EJ.trans (d.closedBall_subset_target (by norm_num));have K0:K⊆({(0:o)}ᶜ : Set o):=λz i j↦
   i.2 (by rw[Y0.mp j];exact Zc (by norm_num))
  have k1:ZH (H∘d.chart.symm) A:=((P.1.add Q.1) d.chart d.jQ).mono λz ⟨O,K1⟩↦
    have a0:=d.Bx (r:=1) (by norm_num) O
    ⟨λv1=>K1 (Yo.mpr
     (d.chart.right_inv a0▸((d.Cg (by norm_num)).mp v1).2)),a0⟩
  have j1:=(k1.sub (t0.mono EJ)).sub
   (h0.mono λz i=>K0 ⟨Xt i.1,λh=>i.2 (Xt h)⟩)
  have N0:=(((P.2.1.add Q.2.1).comp (d.chart.continuousOn_symm.mono j0) λz i E↦
    i.2 (Yb.mpr (d.chart.right_inv (j0 i)▸((d.Bz (by norm_num)).mp E).2))).sub
    ((Fy d V).comp (d.chart.continuousOn_symm.mono j0)
     λz i=>⟨z,i.1,rfl⟩)).sub (h0.continuousOn.mono K0)
  have H0:∀ z∈CR K,w z=0:=λz i=>by
   rw[X.isClosed.frontier_eq,i0] at i;simp only[K,A,RT,Yo,Yb,not_and,OI,not_le] at i;by_cases W:‖z‖<1
   ·have D:z∈sphere (0:o) (1/2):=Xs.mpr (DD (i.2 W) i.1.2);dsimp only[w,H];rw[P.2.2.1 _ ⟨z,D,rfl⟩,Q.2.2.1 _ ⟨z,D,rfl⟩,comp_apply,d.chart.right_inv (d.closedBall_subset_target (r:=1/2) (by norm_num)
      (Xm D))];ring
   ·have D:z∈sphere (0:o) 1:=Xs.mpr (DD i.1.1 (OI.mp W));set x:=d.chart.symm z;have a0:=d.closedBall_subset_target (r:=1) (by norm_num) (Xm D);have G:=Gl d ⟨z,D,rfl⟩;have F0:=X0 x ⟨z,D,rfl⟩;have G0:=Z0 x ⟨z,D,rfl⟩;have M0:Eg d h x=a*Eg d jV x+b*Eg d jZ x:=by rw[Tu m d (f0.const_smul a) (g0.const_smul b) x G,U0 m d a f0 x G,U0 m d b g0 x G]
    simp at M0 F0 G0;have C1:n k z=0:=by dsimp only[n];rw[KO,inv_eq_conj (Xs.mp D),show conj k*z=conj (k*conj z) by simp,sub_re,conj_re,RM]
    dsimp only[w,H];rw[Bd d h λE=>by
     have h':=((d.Bz (by norm_num)).mp E).2;rw[d.chart.right_inv a0,Xs.mp D] at h';exact YM _ h',C1,M0,D1,T5 m d ((J 1).const_smul a)
      ((J (-I)).const_smul b) x G,P4 m d a (J 1) x G,P4 m d b (J (-I)) x G]
    dsimp only[h,Pi.add_apply,Pi.smul_apply];linear_combination a*F0+b*G0+t1
  intro x ⟨hxD,E1⟩;have P0:=d.C9 (by norm_num) hxD;have y0:=JH BS X.isClosed;have q0:CR (IK K)⊆CR K:=by rw[DT.frontier_eq,CR];exact sdiff_subset_sdiff_left (closure_mono BS)
  have s0:ZH w (IK K):=λy t=>j1 y (i0▸t);have r1:=s0.Cc.Jn DT
   (X.isBounded.subset BS) (N0.mono y0)
   (BR 0) Xz (λ_ t=>(H0 _ (q0 t)).le)
  have q1:=s0.neg.Cc.Jn DT
   (X.isBounded.subset BS) (N0.neg.mono y0)
   (BR 0) Xz (λy t=>by change -w y<=0;rw[H0 y (q0 t),neg_zero])
  have p0:d.chart x∈IK K:=i0.symm▸⟨Yb.mpr ((d.Bz (by norm_num)).mp hxD).2,λN↦
    E1 ((d.Cg (by norm_num)).mpr ⟨P0,Yo.mp N⟩)⟩
  have j:=(r1 _ (CE p0)).antisymm
   (neg_nonpos.mp (q1 _ (CE p0)))
  dsimp only[w] at j;rw[d.chart.left_inv P0] at j;dsimp only[T];linarith
 have v0:d.closedDisc (1/2)⊆d.disc 1:=λx e↦
  (d.Bz (by norm_num)).mpr ⟨d.Gw (by norm_num) e,by linarith[((d.Cg (by norm_num)).mp e).2]⟩
 let U:S->Z:=λx=>if x∈d.disc 1 then T x else H x
 have o0:∀ x∈(d.closedDisc (1/2))ᶜ,U x=H x:=λx Y=>by
  dsimp only[U];split_ifs with hxD;·exact (a1 x ⟨hxD,Y⟩).symm
  ·rfl
 have c1:Aq U {p}ᶜ :=by
  have C0:X1 (d.closedDisc (1/2))ᶜ :=(d.Cr (by norm_num)).isClosed.isOpen_compl;have z0:X1 (d.disc 1 \ {p}):=(d.D6 (by norm_num)).sdiff AI;refine Q0 λx F1=> ?_;by_cases hxD:x∈d.disc 1
  ·refine ⟨_,z0,⟨hxD,F1⟩,λ_ t=>t.2,(((Ke d V).mono EJ).add
     (Da λy ⟨G1,I1⟩=> ?_)).congr z0 λ_ t↦
      EV t.1⟩
   have l0:=d.C9 (by norm_num) G1
   refine ⟨d.chart,d.jQ,l0,(Yr ?_).2
    (h0 _ λj=>I1 ((d.Hh l0).mp j))⟩
   filter_upwards[d.chart.open_target.mem_nhds (d.chart.map_source l0)] with z i
   simp[d.chart.right_inv i]
  ·exact ⟨_,C0,λh=>hxD (v0 h),λy t H1=>t ((Y0.mp H1).symm▸ d.Ay _ (d.Cp (r:=1/2) (by norm_num))),(P.1.add Q.1).congr C0 o0⟩
 have h1:∃ hp:o->Z,ZH hp (ball 0 1)∧∀ z∈ball (0:o) 1 \ {0},hp z=U (d.chart.symm z)-(k/z).re:=⟨λz=>Cq d h (d.chart.symm z)-(conj k*z).re,t0.sub λ_ _=>(Xx.mul Ya).harmonicAt_re,λz ⟨O,_⟩=>by have hxD:d.chart.symm z∈d.disc 1:=⟨z,O,rfl⟩;dsimp only[U,T,n];rw[EV hxD,d.chart.right_inv (d.Bx (r:=1) (by norm_num) O),sub_re];ring⟩;have ⟨F,A0,n1,B0,m1,g,y1,b1⟩:=Nh d z1 c1 h1;let f:S->o:=Ad.affineChart∘F;have ⟨V0,d1⟩:=P.2.2.2;have ⟨W0,f1⟩:=Q.2.2.2;let M:Z:=max 0 (V0+W0);have w0:∀ x∈(d.disc 1)ᶜ,|(f x).re| <= M:=λx e=>by have Y:=λh=>e (v0 h);have G:=λh=>Y (d.Ay _ h);dsimp only[f,comp_apply];rw[m1 x λj=>e (j▸d.Cp BD),o0 x Y];exact ((abs_add_le _ _).trans (IV (d1 x G) (f1 x G))).trans (Zh _ _)
 have d0:d.circle 1⊆(d.disc 1)ᶜ :=λx e E=>by linarith[((d.Dc (by norm_num)).mp e).2,((d.Bz (by norm_num)).mp E).2]
 let c:Z:=π/(2*(M+1));have D0:0<c:=by positivity
 have r0:∀ σ:Z,|σ| = 1->∃ C:Z,∀ x∈(d.disc 1)ᶜ,σ*(f x).im<=C:=λσ M1=>by
  let l:Z:=σ*c;let L:S->o:=λx=>1/(AR (I*l*f x)+1);have R:∀ x∈(d.disc 1)ᶜ,1<‖AR (I*l*f x)+1‖:=λx e=>by
   have N:=re_le_norm (AR (I*l*f x)+1);rw[add_re,one_re,exp_re,show (I*l*f x).re= -l*(f x).im by simp,show (I*l*f x).im=l*(f x).re by simp] at N;have u1: |l| * M<π/2:=by rw[abs_mul,M1,AV,Z2 D0,PN,QL (by positivity) two_pos];nlinarith[pi_pos]
   linarith[UX (LN (-l*(f x).im)) (cos_pos_of_mem_Ioo (VN.mp<|by rw[abs_mul];exact (X4 (w0 x e) (TT l)).trans_lt u1))]
  have S0:∀ x∈(d.disc 1)ᶜ,‖L x‖<1:=λx e=>by dsimp only[L];rw[VA,norm_one,div_lt_one (by linarith[R x e])];exact R x e
  have T0:∀ x∈(d.disc 1)ᶜ,X2 ZM ZM L x:=λx e↦
   MDifferentiableAt.comp (g:=λζ:o=>1/(AR (I*l*ζ)+1)) x
    (Xn.mpr ((Yt 1).div
     (((Yt _).mul Z5).cexp.add (Yt 1))
     (Zw.mp (by linarith[R x e]))))
    (((Ad.C2
     (B0 x λj=>e (j▸d.Cp BD))).mp (A0 x)).2)
  have R0:Xg (λx=>‖L x‖) (d.disc 1)ᶜ :=λx e↦
   (T0 x e).continuousAt.norm.continuousWithinAt
  have ⟨cO,oW,g1⟩:=(d.Fr (by norm_num)).exists_isMaxOn
   ⟨d.chart.symm 1,1,by simp,rfl⟩ (R0.mono d0)
  let r:Z:=‖L cO‖;have L0:0< r:=by dsimp only[r];rw[VA,norm_one];exact OU BD (by linarith[R cO (d0 oW)])
  have A1:=m p d 1 BD (by norm_num) (λx=>‖L x‖)
    (J0
     (d.Cr (by norm_num)).isClosed.isOpen_compl λx e↦
      (T0 x λE=>e (d.Ay 1 E)).mdifferentiableWithinAt)
    R0 ⟨1,λx e=>(S0 x e).le⟩ r λ_ e=>g1 e
  refine ⟨-CQ ((1-r)/r)/c,λx e=>(IL D0).mpr ?_⟩;set w:=AR (I*l*f x);have N:=A1 x e;dsimp only[L] at N;rw[VA,norm_one,PM (by linarith[R x e])] at N;have h2:(1-r)/r<=PI (-l*(f x).im):=by rw[<- show ‖w‖=PI (-l*(f x).im) by rw[ZA];simp,PM L0];nlinarith[(norm_add_le w 1).trans (by simp:‖w‖+‖(1:o)‖<=‖w‖+1)]
  have I0:=log_le_log (OU (by linarith[S0 cO (d0 oW)]) L0) h2;rw[XM] at I0;dsimp only[l] at I0;linarith
 have ⟨b0,e1⟩:=r0 1 OP;have ⟨c0,i1⟩:=r0 (-1) (by simp);refine ⟨F,d.closedDisc 1,M+max b0 c0,d.Cr (by norm_num),A0,n1,B0,λx e=>have hxD:x∈(d.disc 1)ᶜ :=λE=>e (d.Ay 1 E)
   ⟨λj=>hxD (j▸d.Cp BD),(norm_le_abs_re_add_abs_im (f x)).trans (IV (w0 x hxD) (RV.mpr
     ⟨by linarith[i1 x hxD,Zh b0 c0],by linarith[e1 x hxD,AM b0 c0]⟩))⟩,λu a n0 N1=> ?_⟩
 let q:o->o:=λz=>Ad.affineChart (u (d.chart.symm z))-Ad.affineChart (u p);let s:Set o:=ball 0 1∩d.chart.symm ⁻¹' {x | u x≠infty};have hs:=NG (Yq.mem_nhds (Zc BD))
  ((d.chart.continuousAt_symm (d.jY▸d.chart.map_source d.mem_source)).preimage_mem_nhds
   ((CL.preimage n0.continuous).mem_nhds (by rwa[d.symm_zero])))
 have x1:DifferentiableOn o (YH q 0) s:=(MT hs).mpr λz ⟨O,L1⟩↦
   ((Xn.mp
    (((Ad.C2 L1).mp (n0 _)).2.comp z
     (Ti d.jQ (d.Bx (r:=1) (by norm_num) O)))).sub
    (Yt _)).differentiableWithinAt
 let m0:o->o:=λz=>(k+z*(g z-a))*YH q 0 z;have B1:=(show X2 ZM ZM m0 (d.chart p) by
   rw[d.jY];exact Xn.mpr
    (((Yt k).add (Z5.mul
     ((y1 0 (Zc BD)).differentiableAt.sub (Yt a)))).mul
     (x1.differentiableAt hs))).comp p
   (((DR d.jQ p
    d.mem_source).mdifferentiableWithinAt AW).mdifferentiableAt
    (d.chart.open_source.mem_nhds d.mem_source))
 refine ⟨k*YH q 0 0,λK o1 l1=>B1.congr_of_eventuallyEq ?_⟩;filter_upwards[(d.D6 (by norm_num)).mem_nhds (d.Cp BD),l1]
  with w hw p1
 by_cases O0:w=p;·subst w;simp[m0,d.jY,o1]
 ·have k0:=d.C9 (by norm_num) hw;have J1:=λj=>O0 ((d.Hh k0).mp j);have W:Ad.affineChart (F w)=k/d.chart w+g (d.chart w):=by
   simpa[d.chart.left_inv k0] using b1 (d.chart w)
    ⟨Yb.mpr ((d.Bz (by norm_num)).mp hw).2,J1⟩
  have h2:Ad.affineChart (u w)-Ad.affineChart (u p)=d.chart w*YH q 0 (d.chart w):=by simpa[q,d.chart.left_inv k0] using (YS q 0 (d.chart w)).symm
  rw[p1 O0,comp_apply,W,h2];dsimp only[m0];field_simp;ring
lemma Hr[Yw S][Xk S](hL:Ky S)(V:Bj S):∃ F:S->W8 o,ZK ZM ZM F/\DO F:=by
 classical
 have ⟨p⟩:=(FE:DY S);have ⟨F,K,B,hK,q,J,j,R,e0⟩:=Pj V p;refine ⟨F,q,λg d L=> ?_⟩;by_contra r;have l:g≠p:=λi=>by subst i;exact j d (Ne.symm r) (L.symm.trans J)
 have E:d≠p:=λi=>by subst i;exact j g r (L.trans J)
 have ⟨v,K',B',n0,D,k0,A,P,g0⟩:=Pj V g;let f:S->o:=Ad.affineChart∘F;let m:S->o:=Ad.affineChart∘v;let a:o:=f g;let b:o:=m p;have ⟨i0,f0⟩:=e0 v a D (A p l.symm);have ⟨j0,l0⟩:=g0 F b q (j g l);let H:S->o:=λx=>if x=p then i0 else if x=g then j0 else (f x-a)*(m x-b)
 have M:ZK ZM ZM H:=λx=>by
  by_cases b0:x=p
  ·subst x;exact f0 H (EV rfl) (Yd (CL.mem_nhds l.symm)
    λw (t:w≠g) s=>by simp[H,f,m,b,s,t])
  ·by_cases c0:x=g
   ·subst x;exact l0 H (by simp[H,l]) (Yd (CL.mem_nhds l)
     λw (s:w≠p) t=>by simp[H,f,m,a,s,t,Z3])
   ·refine ((((Ad.C2 (j x b0)).mp (q x)).2.sub
     (UT (c:=a))).mul (((Ad.C2
     (A x c0)).mp (D x)).2.sub
     (UT (c:=b)))).congr_of_eventuallyEq ?_
    filter_upwards[CL.mem_nhds b0,CL.mem_nhds c0] with w s t
    simp[H,f,m,s,t]
 have ⟨d0,h0⟩:=(hK.union n0).exists_bound_of_continuousOn M.continuous.continuousOn;let C:Z:=max d0 ((B+‖a‖)*(B'+‖b‖));have T:∀ x:S,‖H x‖<=C:=λx=>by
  by_cases k:x∈K∪K';·exact (h0 x k).trans (AM _ _)
  ·rw[mem_union,not_or] at k;have n:‖f x-a‖<=B+‖a‖:=(OW _ _).trans (IV (R x k.1).2 GM);simp only[H,Zg (R x k.1).1,Zg (P x k.2).1,KI];exact (XT n ((OW _ _).trans (IV (P x k.2).2 GM))
    (Yg _) ((Yg _).trans n)).trans (Zh _ _)
 have O:∀ {G:S->o},ZK ZM ZM G->(∀ x,‖G x‖<=C)→∀ x,(G x).re=(G d).re:=λ{G} hG hM x↦
  hL _ (Da (u:=λz=>(G z).re) λz _↦
   let e:=ZJ o z
   ⟨e,Xv z,ZI o z,(DifferentiableOn.analyticAt (λw N=>(Xn.mp
     ((hG _).comp w (Ti (Xv z)
      N))).differentiableWithinAt)
     (e.open_target.mem_nhds
      (e.map_source (ZI o z)))).harmonicAt_re⟩).Cc
   ⟨C,λz=>(re_le_norm _).trans (hM z)⟩ x d
 have m0:∀ x:S,H x=0:=λx=>(IZ (O M T x) (by
  simpa using O (λy=>(Xn.mpr
   ((Yt (-I)).mul Z5)).comp y (M y))
   (λy=>by simpa using T y) x):H x=H d).trans
  (by simp[H,E,Ne.symm r,a,f,L])
 have X:∀ {y:W8 o} {c:o},y≠infty→ Ad.affineChart y=c->y=(c:W8 o):=λo0 Y=>by obtain ⟨z,rfl⟩:=ne_infty_iff_exists.mp o0;rw[Ad.Uk] at Y;rw[Y]
 let U:Set S:={x | x≠p/\x≠g};have W:X1 U:=CL.inter CL;by_cases a0:∃ y∈U,F y≠(a:W8 o)
 ·have ⟨y,q0,r0⟩:=a0;exact RiemannSurface.Ns D
   (show v g≠v d by rw[k0];exact (A d (Ne.symm r)).symm) y
   (Z6.mpr ⟨b,GO
    ((W.inter (CL.preimage q.continuous)).mem_nhds ⟨q0,r0⟩)
    λw ⟨⟨n,Q⟩,p0⟩=>by have i:=m0 w;simp only[H,Zg n,Zg Q,OV,Y2] at i;exact (i.imp (X (j w n)) (X (A w Q))).resolve_left p0⟩)
 ·exact RiemannSurface.Ns q
   (show F p≠F d by rw[J];exact (j d E).symm) d
   (Z6.mpr ⟨a,GO
    (W.mem_nhds ⟨E,Ne.symm r⟩) λw N=>by_contra λh=>a0 ⟨w,N,h⟩⟩)
end V0
end Complex.Uniformization
namespace TauCeti
open Complex Filter Function Metric Set Topology
open scoped Manifold ContDiff
lemma _root_.DifferentiableOn.invFunOn{f:o->o}{U:Set o}(g:DifferentiableOn o f U)(c:X1 U)(h:InjOn f U):DifferentiableOn o (AG f U) (f '' U):=by
 rintro _ ⟨z,d,rfl⟩;have b:=g.analyticAt (c.mem_nhds d);have a:=Pz g c h d;let L:=b.hasStrictDerivAt.localInverse _ _ _ a;have e:=b.analyticAt_localInverse a;have i:(AG f U) =ᶠ[𝓝 (f z)] L:=by
  have j:(L∘f) =ᶠ[𝓝 z] id:=b.hasStrictDerivAt.eventually_left_inverse a;have m:L (f z)=z:=j.eq_of_nhds;filter_upwards[e.continuousAt.tendsto.eventually (show U∈𝓝 (L (f z)) by
   rw[m];exact c.mem_nhds d),b.hasStrictDerivAt.eventually_right_inverse a]
   with y k l
  exact (Xc (AG f U) l.symm).trans (h.leftInvOn_invFunOn k)
 exact (e.congr i.symm).differentiableAt.differentiableWithinAt
lemma Ec{a:Set o}{g:o->o}(l:X1 a)(e:DifferentiableOn o g a)(f:InjOn g a):X1 (g '' a):=by
 refine Yz.mpr ?_;rintro _ ⟨z,c,rfl⟩;have b:=l.mem_nhds c;rcases (e.analyticAt b).eventually_constant_or_nhds_le_map_nhds with d | i
 ·have ⟨w,⟨h,j⟩,k⟩:=((d.and b).filter_mono ZC).and
   (SZ (s:={z}ᶜ)) |>.exists
  exact absurd (f j c h) k
 ·exact i (UP b)
lemma _root_.MDifferentiable.contMDiff{X Y:Type*}[Xb X][Xf o X][Xr L 1 X][Xb Y][Xf o Y][Xr L 1 Y]{f:X->Y}(a:ZK L L f):Yl L L ω f:=by
 intro x;refine NB.mpr ⟨(a x).continuousAt,?_⟩;have h:=TauCeti.J1
  (Xv x) (Xv (f x))
  (ZI o x) (ZI o (f x)) (.of_forall a)
 simpa only[OG,JL,DU,modelWithCornersSelf_coe_symm,id_comp,comp_id,range_id,id_eq,FQ] using
   (h.contDiffAt.contDiffWithinAt:ContDiffWithinAt o ω _ univ _)
lemma Kp{X:Type*}[Xb X][Xf o X][Xr L 1 X]{f:X->o}(h:ZK L L f)(i:Injective f):DP f:=by
 intro W e;refine Yz.mpr ?_;rintro _ ⟨x,m,rfl⟩;let c:=ZJ o x;let V:=c.target∩c.symm ⁻¹' W;have hV:=c.continuousOn_symm.isOpen_inter_preimage c.open_target e;have b:=ZI o x;have n:c x∈V:=⟨c.map_source b,by simpa[c.left_inv b] using m⟩;have d:DifferentiableOn o (f∘c.symm) V:=λz a↦
  (Xn.mp ((h (c.symm z)).comp z
   (CB (chart_mem_atlas o x) a.1))).differentiableWithinAt
 have k:=Ec hV d
  (λz a w l g=>c.symm.injOn a.1 l.1 (i g))
 have j:f x∈(f∘c.symm) '' V:=⟨c x,n,by simp[c.left_inv b]⟩;exact GO (k.mem_nhds j) (by rintro _ ⟨z,a,rfl⟩;exact ⟨c.symm z,a.2,rfl⟩)
def Gh{X Y:Type*}[Xb X][Xf o X][Xr ZM ω X][Xb Y][Xf o Y][Xr ZM ω Y]{f:X->Y}(l:ZK ZM ZM f)(h:Function.Bijective f):CK ZM ZM X Y ω where
 toEquiv:=CZ f h
 contMDiff_toFun:=by have:Xr ZM 1 X:=DC (show (1:ℕ∞ω)<=ω by simp);have:Xr ZM 1 Y:=DC (show (1:ℕ∞ω)<=ω by simp);exact l.contMDiff
 contMDiff_invFun:=by
  have:Xr ZM 1 X:=DC (show (1:ℕ∞ω)<=ω by simp);have:Xr ZM 1 Y:=DC (show (1:ℕ∞ω)<=ω by simp);let e:=CZ f h;have M:ZK ZM ZM e.symm:=by
   intro y;let x:=e.symm y;have m:f x=y:=e.apply_symm_apply y;let c:=ZJ o x;let a:=ZJ o y;let U:Set o:=c.target∩c.symm ⁻¹' (f ⁻¹' a.source);have t:X1 U:=c.continuousOn_symm.isOpen_inter_preimage c.open_target
     (a.open_source.preimage l.continuous)
   have j:c x∈U:=⟨c.map_source (ZI o x),by rw[IM,IM,c.left_inv (ZI o x),m];exact ZI o y⟩;let g:o->o:=a∘f∘c.symm;have v:DifferentiableOn o g U:=by intro z B;have b:X2 ZM ZM c.symm z:=CB (chart_mem_atlas o x) B.1;have d:X2 ZM ZM f (c.symm z):=l (c.symm z);have k:X2 ZM ZM a (f (c.symm z)):=mdifferentiableAt_atlas (chart_mem_atlas o y) B.2;have H:X2 ZM ZM g z:=k.comp z (d.comp z b);exact (Xn.mp H).differentiableWithinAt
   have i:InjOn g U:=by intro n r q s I;have b:f (c.symm n)=f (c.symm q):=a.injOn r.2 s.2 I;have d:c.symm n=c.symm q:=h.1 b;exact c.symm.injOn r.1 s.1 d
   have u:X1 (g '' U):=TauCeti.Ec t v i;have p:a y∈g '' U:=⟨c x,j,by simp only[g,Y1,c.left_inv (ZI o x),m]⟩;have L:HW o (AG g U) (a y):=(v.invFunOn t i).differentiableAt (u.mem_nhds p);have D:X2 ZM ZM
    (c.symm∘AG g U∘a) y:=by
    have b:X2 ZM ZM a y:=mdifferentiableAt_atlas (chart_mem_atlas o y) (ZI o y);have d:X2 ZM ZM (AG g U) (a y):=Xn.mpr L;have k:X2 ZM ZM c.symm (AG g U (a y)):=by
     have E:AG g U (a y)=c x:=by
      have K:g (c x)=a y:=by simp only[g,Y1,c.left_inv (ZI o x),m]
      rw[<- K];exact i.leftInvOn_invFunOn j
     rw[E];exact CB (chart_mem_atlas o x) j.1
    exact k.comp y (d.comp y b)
   refine D.congr_of_eventuallyEq ?_;have G:X1 (a.source∩a ⁻¹' (g '' U)):=a.continuousOn.isOpen_inter_preimage a.open_source u;have O:y∈a.source∩a ⁻¹' (g '' U):=⟨ZI o y,p⟩;filter_upwards[G.mem_nhds O] with w ⟨N,z,C,A⟩;have J:f (c.symm z)=w:=a.injOn C.2 N A;have F:e.symm w=c.symm z:=h.1 ((e.apply_symm_apply w).trans J.symm);simp only[Y1,<- A,i.leftInvOn_invFunOn C,F]
  exact M.contMDiff
end TauCeti
open scoped Pointwise
namespace Complex
lemma Nd{U:Set o}(i:X1 U)(l:IsSimplyConnected U)(k:U≠univ):∃ f:o->o,MapsTo f U (ball 0 1)/\InjOn f U/\DifferentiableOn o f U:=by
 rw[ne_univ_iff_exists_notMem] at k;have ⟨a,u⟩:=k;let s (z:o):=z-a;have p (z:o) (b:z∈U):s z≠0:=EY.mpr (WD b u);have ⟨g,A,m⟩:=exists_continuousOn_pow_eq l i
  ((AL.sub Yk).continuousOn:Xg s U)
  (λ⟨z,b,c⟩=>p z b c) WY
 have d:LeftInverse (λw:o=>w^2+a) g:=λz=>by change g z^2+a=z;rw[m z];exact KQ z a
 have j (z:o) (b:z∈U):g z≠0:=λh=>p z b (by simpa[h] using (m z).symm);have n (z:o) (b:z∈U):HW o g z:=by
  have H:HasStrictDerivAt g (2*g z)⁻¹ z:=by
   apply HasStrictDerivAt.of_local_left_inverse (f:=λw:o=>w^2+a);·exact A.continuousAt (i.mem_nhds b)
   ·simpa using (hasStrictDerivAt_pow 2 (g z)).add_const a
   ·simp[j z b]
   ·exact .of_forall d
  exact H.hasDerivAt.differentiableAt
 have t:=TauCeti.Ec i
  (λz b=>(n z b).differentiableWithinAt) d.injective.injOn
 have q:X1 ((λw:o=> -w) '' (g '' U)):=(Homeomorph.neg o).isOpenMap _ t;have ⟨x,D⟩:=l.nonempty;have ⟨r,hr,B⟩:=EH.mp q (-g x) ⟨_,⟨x,D,rfl⟩,rfl⟩;have e (z:o) (b:z∈U):r<=‖g z-(-g x)‖:=by
  by_contra! h;obtain ⟨_,⟨w,F,rfl⟩,c⟩:=B (TY.mpr (by rwa[BQ]));have E:w=z:=by
   have C:g w^2=g z^2:=by rw[<- c,neg_sq]
   exact (d w).symm.trans ((Xc (· + a) C).trans (d z))
  exact j z b (by rw[E] at c;linear_combination -c/2)
 let f (z:o):=(↑(r/2):o)/(g z-(-g x));have v (z:o) (b:z∈U):g z-(-g x)≠0:=Zw.mp (hr.trans_le (e z b));refine ⟨f,?_,?_,λz b↦
  ((Yt _).div ((n z b).sub_const _) (v z b)).differentiableWithinAt⟩
 ·intro z b;rw[Yb,VA,norm_real,HS (EN hr).le,div_lt_one₀ (hr.trans_le (e z b))];linarith[e z b]
 ·intro y G z b c;apply d.injective;simpa[f,KO,hr.ne'] using c
end Complex
namespace OMA.S_mo_116040
open Function Set Filter Topology Metric Polynomial
open scoped Manifold ContDiff
local instance:Xf o (W o):=Ad.chartedSpace
local instance:Xr L ω (W o):=Ad.isManifold
lemma St:C3:=by
 intro E _ _ _ _ _;let:Xr ZM 1 E:=DC (show (1:ℕ∞ω)<=ω from by simp);rcases Complex.Uniformization.Pv (S:=E) with h | ⟨z,A⟩;·exact Or.inr (Or.inr h)
 have ⟨F,j,l⟩:=Complex.Uniformization.Hr z A;by_cases m:Surjective F;·exact Or.inl ⟨TauCeti.Gh j ⟨l,m⟩⟩
 ·have ⟨a,B⟩:=not_forall.mp m;have ⟨b,C⟩:=(DF a).exists_notMem;have ⟨e,_,I⟩:=F3 (show b≠a from C);let H:=e.symm∘F;have w:=(e.symm.contMDiff.mdifferentiable (by simp)).comp j;have f (x:E):H x≠W9:=λh=>B ⟨x,by rw[<- I,<- h,show H x=e.symm (F x) from rfl,e.apply_symm_apply]⟩;let G:E->o:=Ad.affineChart∘H;have c:ZK ZM ZM G:=λx↦
   ((Ad.C2 (f x)).mp (w x)).2
  have d:Injective G:=λx y g=>l (e.symm.injective
   ((Ad.Fv (f x)).symm.trans
    ((Xc W7 g).trans (Ad.Fv (f y)))))
  by_cases p:Surjective G;·exact Or.inr (Or.inl ⟨TauCeti.Gh c ⟨d,p⟩⟩)
  have n:=TauCeti.Kp c d;have i:=n.isOpen_range;have r:IsOpenEmbedding G:= .of_continuous_injective_isOpenMap c.continuous d n;have L:=r.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace;have ⟨k,t,s,q⟩:=Complex.Nd
   i L (λh=>p (range_eq_univ.mp h))
  let D:=k∘G;have u:=λx↦
   (Xn.mpr
    ((q _ (Xq x)).differentiableAt (i.mem_nhds (Xq x)))).comp x (c x)
  have v:Injective D:=λx y h=>d (s (Xq x) (Xq y) h);have K:=OC _ (i.mem_nhds (Xq (EO E)));obtain ⟨_,⟨x,rfl⟩,J⟩:=K.exists_notMem_finite (DF (G (EO E)));refine Or.inr (Or.inr ⟨D,u,λy=> ?_,x,EO E,?_⟩);·exact (Yb.mp (t (Xq y))).le
  ·exact v.ne (λg=>J (Y0.mpr (Xc G g)))
end OMA.S_mo_116040
end
end
theorem OMA.disproof:¬ (type_of% @OMA.S_mo_116040.main):=OMA.S_mo_116040.Sv OMA.S_mo_116040.St
