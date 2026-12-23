import OMAStatements.S_oeis_a102297
noncomputable section
open AddSubgroup renaming index_eq_card->Jn
open Additive renaming ofMul->Ie,toMul->Pd,rec->SR
open AdjoinRoot renaming powerBasis->MU,root->On,powerBasis_dim->Rt,eval₂_root->TC
open AlgEquiv renaming mul_apply->Ij,injective->Ik,one_apply->IK,coe_toAlgHom_injective->Pt,ext->SW
open Algebra renaming norm->GH,intNorm->HT,norm_natCast->H7,adjoin_induction->IX,norm_eq_prod_automorphisms->Lv,norm_ne_zero_iff->L2,subset_adjoin->MV,adjoin->O9,norm_eq_prod_embeddings->Pq,coe_norm_int->P0,algebraMap_intNorm->Q8,smul_def->So,norm_algebraMap->Ss,linearMap->VE,trace->XO
open Algebra.IsQuadraticExtension renaming finrank_eq_two->HD
open Asymptotics renaming isBigO_iff->O5,isBigO_of_le->XL
open Bornology renaming IsBounded->L4
open CharP renaming char_is_prime->L5,cast_eq_zero_iff->O6,charP_iff_prime_eq_zero->PV,quotient->Xf
open ClassGroup renaming mk0->FC,mk0_eq_one_iff->Gw,mk0_surjective->Hh
open Classical renaming choice->Kt
open Complex renaming norm_real->I3,I->Kr,norm_eq_one_of_pow_eq_one->LD,norm_natCast->LM,norm_intCast->Nk,normSq_eq_norm_sq->Rs,conj_eq_iff_re->SQ,exp_nat_mul->Uv,conj_ofReal->Uw,ofReal_sub->UV,ofReal_cos->UW,ofReal_sin->UX,ofReal_cpow->WB,ofReal_pow->Xs,ofReal_natCast->Xv,abs_re_le_norm->Xw,ofReal_re->Ym,ext->YO,log->YR,exp->YS,exp_log->Zq
open Con renaming coe_mul->PT
open CyclotomicField renaming isCyclotomicExtension->HA
open ENNReal renaming ofReal->Ll,ofReal_lt_ofReal_iff->MG,toReal_ofReal->Pv,toReal_mono->Qs,toReal_pos->QQ,toReal_mul->QR,ofReal_one->QY,ofReal_ne_top->Tv,mul_ne_top->UR,add_ne_top->US,toReal_add->UT
open Equiv renaming mulLeft->Kz,tsum_eq->MN,sum_comp->QU,mulRight->QX,ofBijective->RA,coe_fn_symm_mk->TV,inv->Um,coe_fn_mk->WG
open Fact renaming out->IC
open FaithfulSMul renaming algebraMap_injective->Fg
open Filter renaming eventually_ge_atTop->QA,Tendsto->VO,atTop->Yl
open Fin renaming ext->Un,castLE->Vc
open Finite renaming of_injective->IZ
open FiniteField renaming pow_card_sub_one_eq_one->JA,sum_pow_lt_card_sub_one->Og,cast_card_eq_zero->PY,frobeniusAlgEquivOfAlgebraic->Ty,trace_to_zmod_nondegenerate->TL,card->V4
open Finset renaming range->Fm,prod_congr->Fu,mem_univ->Fx,prod_mul_distrib->FI,univ->FN,sum_congr->FU,mem_filter->F1,prod_insert->GG,sum_eq_single->GN,mul_sum->GR,induction_on->GS,card_univ->GU,sum_sub_distrib->GX,sum_const->G1,sum_add_distrib->G_,prod_pow->He,mem_range->Hm,mem_image->HP,sum_le_sum->H5,sum_mul->H6,mul_prod_erase->In,mem_erase->Ir,mem_insert_self->II,mem_product->IL,mem_insert_of_mem->IU,prod_const->I4,sum_insert->Jt,prod_ne_zero_iff->JN,prod_range_succ->J0,prod_pow_eq_pow_sum->J1,sum_range_succ->Kk,Icc->Ln,Ico->Lr,dvd_sum->Lt,prod_eq_single->Lz,prod_coe_sort->LL,add_sum_erase->LN,prod_fiberwise_of_maps_to->LR,prod_div_distrib->Mc,card_pair->Mf,eq_of_subset_of_card_le->Mh,prod_eq_one->Mt,subset_univ->Mu,sum_nonneg->MX,sum_range_eq_add_Ico->M0,prod_multiset_count->Nf,mem_Ico->Nh,prod_dvd_of_coprime->Ni,mem_singleton->Nj,prod_pair->NN,prod_le_prod->N2,sum_eq_zero->Oq,prod_range_succ'->ON,prod_empty->O3,mem_insert->O4,card_image_of_injective->PI,single_le_sum->P1,sum_coe_sort->Qt,prod_nonneg->QT,abs_sum_le_sum_abs->Rq,card_range->Rz,insert_eq_of_mem->Sb,mem_image_of_mem->Sc,prod_eq_zero_iff->Sf,sum_apply->Sk,prod_inv_distrib->St,dvd_prod_of_mem->SM,sum_range_succ'->SZ,disjoint_filter->S4,sum_comm->Tm,prod_bij->Tr,prod_singleton->TA,prod_le_prod'->TT,sum_div->TU,prod_product'->T5,notMem_empty->Us,card_le_card->UB,prod_subset->U0,mem_biUnion->U8,sum_attach->Vo,sum_subset->VB,sum_empty->V3,prod_zpow->We,card_pos->WE,prod_pos->WM,mem_Icc->Xd,inf'_le->Xe,le_sup->XK,ext->Zg
open Finset.HasAntidiagonal renaming mem_antidiagonal->I8,antidiagonal->JB
open Finsupp renaming finsetSum_apply->H1,single_eq_of_ne->Iw,single_apply->KH,zero_apply->Ot,add_apply->O_,equivFunOnFinite->RX,sum_fintype->UC,smul_apply->U6,sub_apply->VI
open Fintype renaming card->Fa,ofFinite->GT,card_congr->G9,sum_equiv->H9,prod_equiv->Ii,linearCombination_apply->I_,card_units->Jb,bijective_iff_injective_and_card->Kn,card_fin->Kq,card_fun->Md,card_le_of_injective->MC,linearCombination->N0,ofEquiv->Om,card_prod->Pf,card_coe->PC,card_ne_zero->PW,linearIndependent_iff->P6,card_pi->Qj,card_subtype_compl->QS,card_subtype_eq->R4,sum_bijective->Tx,one_lt_card->Ut,sum_sigma->Vp
open FractionalIdeal renaming coe_mk0->OG,mem_coeIdeal->Qi,coeIdeal_absNorm->Vm,mk0->Y6
open Function renaming Injective->F6,Surjective->Hq,comp_apply->K4,Bijective->Q4,onFun->TN
open Ideal renaming absNorm->E6,span->E7,span_singleton_eq_bot->Fy,mem_span_singleton->Fz,span_singleton_mul_span_singleton->FB,liesOver_iff->FO,span_singleton_pow->F4,exists_maximal_ideal_liesOver_of_isIntegral->Gg,prod_normalizedFactors_eq_self->Gh,map->Gk,relNorm->Gq,isPrime_of_prime->GI,ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn->GK,dvd_iff_le->GP,absNorm_span_singleton->GW,isCoprime_iff_sup_eq->Ha,ramificationIdxIn_eq_ramificationIdx->HJ,subset_span->HS,absNorm_eq_zero_iff->H4,span_singleton_eq_span_singleton->H8,inertiaDegIn_eq_inertiaDeg->If,mem_map_iff_of_surjective->Im,isCoprime_iff_exists->Iq,span_le->IA,map_isPrime_of_equiv->Jf,one_eq_top->Jk,prime_of_isPrime->Jl,relNorm_eq_pow_of_isMaximal->JU,prod_span_singleton->Kj,map_span->KF,mem_map_of_mem->KJ,eq_bot_of_liesOver_bot->KX,mul_mem_right->K3,absNorm_apply->K5,zero_eq_bot->LS,pointwise_smul_def->L1,relNorm_singleton->Mg,comap_bot_of_injective->ME,absNorm_relNorm->MT,span_singleton_eq_top->MY,ramificationIdx_tower->M4,absNorm_mem->M5,card_inertia_eq_ramificationIdxIn->Na,span_singleton_le_span_singleton->Nl,map_ne_bot_of_ne_bot->Nq,isUnit_iff->NJ,exists_smul_eq_of_isGaloisGroup->NP,absNorm_pos_of_nonZeroDivisors->N1,span_singleton_one->N_,span_singleton_mul_right_unit->Oa,dvd_span_singleton->Ob,absNorm_eq_one_iff->Oc,relNorm_eq_bot_iff->Oi,finite_setOfPred_absNorm_le₀->Op,span_singleton_mul_left_unit->Oz,pow_le_pow_right->O8,span_singleton_le_iff_mem->Pp,mul_bot->PS,inertiaDeg_pos->P4,eq_top_iff_one->P5,mem_comap->Ql,mem_sup_right->Qy,eq_top_of_isUnit_mem->Q3,span_singleton_prime->Q_,absNorm_bot->RE,map_top->RS,map_mul->RT,sub_mem->R0,submodule_span_eq->Sg,pow_mem_of_mem->T4,quotientEquiv->Uu,quotEquivOfEq->Uy,mul_top->UJ,map_map->UL,mem_bot->UM,mul_le_right->UY,mem_sup_left->U9,mul_mem_left->Va,quotientMap->Vt,top_mul->XJ,map_pow->XQ,add_mem->XV,map_bot->XX,mk_ker->Yw,map_id->Yz
open Ideal.IsDedekindDomain renaming ramificationIdx_eq_normalizedFactors_count->JQ
open Ideal.IsMaximal renaming of_liesOver_isMaximal->NO
open Ideal.IsPrime renaming under->Ka,smul_iff->Yv
open Ideal.Quotient renaming mk->Fb,eq_zero_iff_mem->Fq,field->GO,mk_surjective->IM,eq->KR,lift->K9
open Int renaming castRingHom->FP,not_even_iff_odd->HO,natAbs_pow->HU,modEq_iff_dvd->Ia,cast_natCast->IW,natAbs_natCast->Ja,odd_iff->Jw,natAbs_le_of_dvd_ne_zero->JF,natCast_natAbs->Ks,natCast_dvd_natCast->KS,toNat_of_nonneg->K6,mul_ediv_add_emod->LB,eq_pow_of_mul_eq_pow_odd->MD,emod_nonneg->MH,isUnit_iff->Nd,not_odd_iff_even->Nu,cast_pow->NK,natCast_ne_zero->N5,isCoprime_two_right->OJ,modEq_iff_add_fac->Pz,isCoprime_iff_nat_coprime->P7,coe_castRingHom->Qu,cast_mul->QG,emod_lt_of_pos->Ra,induction_on->Sv,emod_eq_zero_of_dvd->Sy,dvd_of_emod_eq_zero->Sz,cast_smul_eq_zsmul->SS,isCoprime_two_left->S5,natCast_modEq_iff->TE,natAbs_mul->TW,one_le_abs->T0,sq_of_isCoprime->UD,pow_dvd_pow_iff->UE,cast_sub->Vz,mul_emod->VG,even_or_odd->WP,le_of_dvd->X2,cast_one->Yu,cast_sum->YC,even_iff->YD,cast_neg->YE,natAbs->Za
open IntermediateField renaming fixedField->KY,finrank_fixedField_eq_card->Su,fixingSubgroup_fixedField->SI,mem_bot->XF
open IsCyclic renaming exists_ofOrder_eq_natCard->Lq,exists_generator->NZ
open IsCyclotomicExtension renaming zeta_spec->FK,isGalois->HQ,zeta->It,finrank->Jv,adjoin_roots->JL,exists_isPrimitiveRoot->Me,adjoin_primitive_root_eq_top->Q5,autEquivPow->Vk
open IsCyclotomicExtension.Rat renaming galEquivZMod->E_,galEquivZMod_smul_of_pow_eq->F3,isCMField->Gd,isIntegralClosure_adjoin_singleton_of_prime->N9,finrank->OU,adjoin_singleton_eq_top->SE,torsionOrder_eq->Tl
open IsDedekindDomain renaming primesOver_finite->JK,HeightOneSpectrum->J7,exists_forall_sub_mem_ideal->Sl
open IsDedekindDomain.HeightOneSpectrum renaming intValuation_eq_one_iff->Kf
open IsGalois renaming card_aut_eq_finrank->GY,of_fixedField_normal_subgroup->KK,tower_top_of_isGalois->PO
open IsGaloisGroup renaming of_isFractionRing->HG
open IsIntegral renaming of_pow->J3,exists_multiple_integral_of_isLocalization->Qz,prod->Zx,pow->ZA,sub->ZB
open IsIntegralClosure renaming MulSemiringAction->Hg
open IsPrimitiveRoot renaming of_map_of_injective->Li,iff_orderOf->M3,orderOf->Sa,integralPowerBasis_dim->TZ,powerBasis_gen->Wb,toInteger_coe->Wp,mk_of_lt->XP,iff->Y7
open IsScalarTower renaming algebraMap_apply->FM,of_algebraMap_eq->Iv,toAlgHom->Ph
open LinearEquiv renaming symm_apply_apply->MJ,ofLinearMap->Yh
open LinearMap renaming zero_apply->KI,mem_ker->M2,toMatrixAlgEquiv->No,ext->Oh,ker->RZ,smul_apply->T2,sum_apply->UA,toMatrix->U5,finrank_range_of_inj->Wd,toMatrix_apply->XU,add_apply->Y9,sub_apply->Y_,range->Zy,mul->ZC
open List renaming all_eq_true->Mi,mem_range->Nr,range->OA,prod_replicate->Qv,sum_cons->RU,ofFn_const->Tn
open Metric renaming tendsto_atTop->KE,closedBall->KO,mem_closedBall->Tu,eball->Vv
open Module renaming finrank->Fl,finrank_mul_finrank->Iu
open Module.End renaming mul_apply->HN
open Module.Finite renaming trans->N4
open MonoidAlgebra renaming single->Fp,mapRingHom->FW,coeff_single->Gr,coeff_mapRingHom->G3,coeff_sum->Hy,coeff_single_mul_eq_mul_coeff->HE,single_mul_single->Il,induction_linear->Is,ext->I6,coeff_zero->JC,singleOneRingHom->Ku,coeff_add->OO,mapRingHom_single->Pr,single_pow->RW,coeffEquiv->RY,coeff_sub->Sx,smul_single->XC,lift_single->XD,coeff_smul->X0,coeff_mul->Yj,lift->Zb
open MonoidHom renaming mrange->PL,snd->XW,toAdditive->YV,mem_ker->Zn,coe_mk->Zu,inr->ZD
open MulChar renaming pow_apply_coe->Kl,ringHomComp_ne_one_iff->Ma,one_apply_coe->MS,ringHomComp_apply->NY,ringHomComp_pow->OK,injective_ringHomComp->PZ,pow_apply'->QV,ringHomComp_inv->R_,ringHomCompHom->SP,ext->Wo
open MulEquiv renaming apply_symm_apply->Gf
open MulSemiringAction renaming toRingEquiv->FG,toRingHom->QI
open Multiplicative renaming toAdd->PU,ofAdd->TR
open Multiset renaming mem_toFinset->FJ,count_eq_zero->Lc,count_pos->Lu,prod_dvd_prod_of_le->MI,count_add->Oy,le_iff_count->Px,exists_mem_of_ne_zero->PJ,count_cons_of_ne->Rv,count_replicate->R1,count_cons_self->R2,mem_map->Sr,toFinset_cons->S3,count_nsmul->T6,prod_zero->U7,prod_cons->Vb,mem_add->V_,count->Xc
open NNReal renaming coe_one->OX
open Nat renaming card_eq_fintype_card->Fk,sub_add_cancel->FH,cast_nonneg->FR,mul_le_mul_left->Ga,not_dvd_of_pos_of_lt->GD,pos_of_ne_zero->GF,card->GQ,factorial_ne_zero->G6,pow_le_pow_right->Hd,cast_one->Hv,cast_ne_zero->Hw,mod_eq_of_lt->Hx,cast_pos->HI,le_of_dvd->HM,coprime_primes->HW,prime_iff_prime_int->H0,pow_le_pow_left->H3,mul_le_mul_right->Ib,odd_iff->Io,cast_pow->IG,choose->IJ,mod_add_div->IP,totient_prime->I5,choose_mul_factorial_mul_factorial->Jc,eq_of_mul_eq_mul_left->Jp,div_add_mod->JE,cast_mul->JZ,mul_lt_mul_of_pos_left->J2,prime_dvd_prime_iff_eq->J5,div_mul_le_self->J9,digits_eq_cons_digits_div->KG,add_sub_cancel'->K7,mul_pos->Lh,factorial_succ->Lp,eq_of_mul_eq_mul_right->Ls,div_lt_iff_lt_mul->LA,ordProj_mul_ordCompl_eq_self->LO,cast_add->LP,mul_div_cancel'->L7,card_congr->L9,le_mul_of_pos_right->L_,zero_le->Mo,cast_sub->Ms,factorization_le_iff_dvd->MF,mul_lt_mul_of_pos_right->M1,dvd_one->Ng,pow_le_pow_iff_right->Od,cast_succ->Oe,eq_zero_of_le_zero->O7,mul_le_mul->Pa,sub_pos_of_lt->Pg,totient_prime_pow->Pw,choose_zero_right->Py,cast_eq_zero->PB,succ_ne_zero->PD,le_induction->PF,mod_lt->PG,le_add_right->PH,eq_one_of_mul_eq_one_right->PN,choose_one_right->P2,dvd_of_mul_dvd_mul_right->Qm,succ_pos->QE,dvd_of_mul_dvd_mul_left->QH,cast_sum->QJ,factorial_dvd_factorial->QK,one_le_pow->QW,add_mul_mod_self_left->Rr,dvd_prime_pow->RD,cast_zero->RP,exists_prime_and_dvd->RR,lt_succ_self->R5,strong_induction_on->R8,div_eq_of_lt->R9,add_sub_cancel_left->Se,card_zpowers->Sn,exists_eq_add_of_le->Sw,div_div_eq_div_mul->SN,dvd_of_mod_eq_zero->S0,ordProj_dvd->Tq,factorization_def->Tz,le_div_iff_mul_le->TF,cast_le->TM,cast_ofNat->TQ,coprime_ordCompl->TX,add_mul_div_left->TY,mod_eq_sub_mod->U1,modEq_iff_dvd'->U_,floor_le->Vl,mul_comm->Vr,succ_mul->Vs,factorial_pos->Vu,cast_dvd_cast->Vw,cast_two->VH,dvd_gcd->Wl,le_succ->Wm,div_pos->Wn,Coprime->Ww,div_lt_self->WH,choose_self->WJ,totient_mul->WO,mul_div_le->Xg,sub_le->Xn,dvd_prime->X3,sub_self->Yx,totient->YQ,mul_sub->YZ,mod_le->Zf
open Ne renaming symm->SK
open NumberField renaming RingOfIntegers->EZ,maximalRealSubfield->Fe,InfinitePlace->Fw,IsCMField->Gz,mixedEmbedding->Hb,IsTotallyComplex->IY,isTotallyComplex_of_algebra->M9
open NumberField.ComplexEmbedding renaming conjugate->Nm,conjugate_coe_eq->Vj,isReal_iff->WX
open NumberField.InfinitePlace renaming card_eq_nrRealPlaces_add_nrComplexPlaces->JJ,card_add_two_mul_card_eq_rank->KN,mk->Si,mk_eq_iff->Sj,prod_eq_abs_norm->SX,mult->UU,pos_iff->Vi,norm_embedding_eq->V0,mk_conjugate_eq->Wu,embedding_mk_eq->Wv,mk_embedding->Xk
open NumberField.IsCMField renaming ringOfIntegersComplexConj->E9,complexConj->Ge,unitsComplexConj->Gs,complexEmbedding_complexConj->Jd,unitsComplexConj_eq_self_iff->Je,complexConj_apply_eq_self->LI,realUnits->Qw,complexConj_eq_self_iff->SH,unitsMulComplexConjInv_apply->T3,unitsMulComplexConjInv->VA,mem_realUnits_iff->W1
open NumberField.IsTotallyComplex renaming isComplex->JX,nrRealPlaces_eq_zero->NI,complexEmbedding_not_isReal->Sm
open NumberField.RingOfIntegers renaming mapAlgEquiv->E5,rank->H2,basis->YW,ext->Zh
open NumberField.Units renaming unitLattice->IE,torsion->Jo,rank->J4,logEmbedding->Kv,fundSystem->KW,exist_unique_eq_mul_prod->SV,basisUnitLattice->U4,torsionOrder->V5,mem_torsion->Wt
open NumberField.Units.dirichletUnitTheorem renaming logSpace->Hl,w₀->Ke,unitLattice_span_eq_top->Pe,logEmbedding_component->Pn
open NumberField.mixedEmbedding renaming mixedSpace->HX,norm->J8,mem_span_fractionalIdealLatticeBasis->N7,normAtAllPlaces->Qo,norm_smul->RO
open NumberField.mixedEmbedding.fundamentalCone renaming preimageOfMemIntegerSet->Fr,expMapBasis->FA,integerSet->HV,preimageOfMemIntegerSet_mixedEmbedding->IN,integerSetEquiv->Ki,mixedEmbedding_preimageOfMemIntegerSet->KV,integerSetEquiv_apply_fst->MB,intNorm_coe->MZ,intNorm->OH,smul_mem_iff_mem->O1,expMapBasis_pos->Po,normLeOne->PP,expMap_apply->Qh,paramSet->RM,expMap->SJ,subset_interior_normLeOne->Ti,closure_normLeOne_subset->Tw,continuous_expMapBasis->TO,isBounded_normLeOne->UF,expMapBasis_apply''->UI,interior_paramSet->Vg,mem_integerSet->V2,completeBasis->Wk,compactSet->W_,mem_normLeOne->X9
open Or renaming inr->KC,inl->Nb
open Pell.Solution₁ renaming x_mul->Ns,y_mul->Nt,mk->VF,y_pow_succ_pos->Wx,x_pow_pos->X1,x->Zv,y->Zw
open Pi renaming add_apply->Mw,single_eq_of_ne->Ov,single->V8,smul_apply->X5
open Polynomial renaming aeval->Hz,X_pow_sub_C_ne_zero->Kw,coeff_X_pow->Le,C->NL,aeval_X->Ou,X->Pb,coeff_C_mul->Pc,mem_nthRootsFinset->PX,finsetSum_coeff->QZ,cyclotomic_eq_prod_X_sub_primitiveRoots->Q9,eq_one_of_monic_natDegree_zero->Tp,coeff_eq_zero_of_natDegree_lt->TB,natDegree_X_pow_sub_C->TI,hom_eval₂->T1,monic_mul_leadingCoeff_inv->Uo,isUnit_iff_degree_eq_zero->Ux,eval_map->Uz,aeval_C->U2,natDegree_modByMonic_lt->U3,separable_X_pow_sub_C'->Vh,IsRoot->Vx,leadingCoeff_ne_zero->VZ,natDegree_cyclotomic->V1,natDegree_le_of_dvd->V6,degree_eq_natDegree->V7,modByMonic_add_div->Wq,natDegree_C_mul_le->Wr,aeval_algHom_apply->Ws,monic_X_pow_sub_C->WI,eval->WN,natDegree_map_le->WV,natDegree_sum_le->WW,cyclotomic_prime->WZ,natDegree_X_pow->Xj,aeval_monomial->XE,map_cyclotomic->XG,eval_finsetSum->XH,nthRootsFinset->XI,natDegree_one->XR,natDegree_mul->XS,induction_on'->XT,card_nthRoots->X4,map_monomial->Yi,card_roots'->Yy,coeff_zero->YK,coeff_map->YT,mem_roots->YU,aeval_def->YX,eval_prod->YY,map_add->Zc,map_id->Zm
open Polynomial.cyclotomic renaming irreducible_rat->G7,monic->WY
open PowerSeries renaming coeff->FT,coeff_mk->ID,coeff_mul->Km,mk->Xh
open Prod renaming ext->O0,snd->Xa,snd_mul->YA,pow_snd->YB,fst->YN
open Quotient renaming out->JY,out_eq->Tj,sound->TP
open QuotientAddGroup renaming induction_on->P3,eq_zero_iff->WL,mk->Y8
open RCLike renaming star_def->Qk
open Real renaming norm_of_nonneg->GE,rpow_nonneg->G2,norm_eq_abs->Hc,log->Hi,rpow_le_rpow_of_exponent_le->H_,dist_eq->Jj,sin->JW,cos->KD,rpow_natCast->LK,one_add_rpow_hasFPowerSeriesOnBall_zero->Mb,exp->Nc,exp_pos->OW,rpow_mul->PQ,rpow_one->RN,enorm_eq_ofReal_abs->RV,log_le_log->Tk,rpow_def_of_pos->TS,rpow_add->UK,rpow_neg_one->Vn,log_mul->Vq,exp_le_exp->WD,pi_ne_zero->WF,rpow_neg->XM,exp_log->Ys,log_exp->Yt,pi_pos->YM
open Ring renaming choose->FV,choose_smul_choose->R6,map_choose->To
open Ring.HasFiniteQuotients renaming finiteQuotient->F5
open RingEquiv renaming injective->I0,apply_symm_apply->Q6,toRingHom_eq_coe->Xm,ext->XY,ofLeftInverse->Yf,ofBijective->YL
open RingHom renaming comp_apply->Kx,mem_ker->LJ,ker->LQ,quotientKerEquivOfSurjective->N3,ext->OL,injective->RF,ext_int->WK,id->Xl
open Set renaming singleton_subset_iff->Gt,mem_singleton_iff->Hj,univ->I2,image_singleton->Jq,range->KP,mem_iUnion->Lm,mem_vadd_set->NH,mem_univ->OV,toFinite->O2,Ioc->PR,Ioi->QD,indicator->RQ,finite_coe_iff->UZ,mem_singleton->Vy,uIcc_of_le->Xb,mem_Ioi->YP,Ici->Zj,uIcc->Zz
open Subalgebra renaming add_mem->Ow,mul_mem->Ox,algebraMap_mem->Ru
open Subgroup renaming subset_closure->JP,mem_zpowers_iff->KA,inv_mem->Lk,eq_top_of_card_eq->Np,mul_mem->NM,card_mul_index->OM,card_subgroup_dvd_card->Ps,zpowers->PK,zpowers_le->Qx,closure_induction->Q2,prod_mem->RC,one_mem->Sh,index_dvd_card->Sq,index_eq_card->SY,zpow_mem->VC,pow_mem->V9,mem_top->Wa
open Submodule renaming span->Ip,cardQuot->Lo,IsPrincipal->MR,neg_mem->OY,span_zero_singleton->P8,mem_top->RB,eq_top_of_finrank_eq->Wc,mem_toAddSubgroup->WU,smul_mem->Zd,zero_mem->Ze,coe_add->Zk,span_le->Zl,mem_sup->Zo
open Submonoid renaming coe_mul->OZ,coe_one->Rw
open SubmonoidClass renaming coe_pow->IH,coe_finsetProd->Js
open Subsingleton renaming elim->M6
open Subtype renaming ext->Fd,val->Hk,val_injective->HC
open Subtype.mk renaming inj->KB
open Sum renaming inl->Ol,inr->QB
open Summable renaming of_nonneg_of_le->IV,of_norm_bounded->Jz,tsum_finsetSum->OI
open UniqueFactorizationMonoid renaming normalizedFactors->FS,prime_of_normalized_factor->Gc,dvd_of_mem_normalizedFactors->GA,irreducible_of_normalized_factor->Hn,normalizedFactors_mul->Ju,exists_mem_normalizedFactors_of_dvd->Kd,normalize_normalized_factor->K8,prod_normalizedFactors->LG,normalizedFactors_irreducible->Qg,normalizedFactors_one->Rx,normalizedFactors_pow->Ry,induction_on_prime->R7
open Units renaming val_mul->GB,val_pow_eq_pow_val->GC,ext->Hr,val_one->JV,map->J_,val->L8,val_neg->MO,val_zpow_eq_zpow_val->Nn,inv_mul->UN,mapEquiv->Xi,mul_inv->XZ,ne_zero->X6,mk0->Yg
open ZMod renaming natCast_eq_zero_iff->Gi,natCast_zmod_val->Gv,isUnit_iff_coprime->Hf,intCast_zmod_eq_zero_iff_dvd->Hs,castHom->Ic,natCast_self->I7,val_natCast->JO,val_lt->Kg,val_neg_of_ne_zero->KQ,coe_unitOfCoprime->Ld,val_natCast_of_lt->Lf,natCast_eq_natCast_iff->Lg,card->Lj,val_coe_unit_coprime->LF,nontrivial_iff->L6,val_injective->Mv,card_units->MK,intCast_eq_intCast_iff_dvd_sub->Of,unitOfCoprime->Os,natCast_eq_natCast_iff'->Qn,val_add->QC,intCast_eq_intCast_iff->QF,card_units_eq_totient->Q7,val_eq_zero->Sd,chineseRemainder->TD,val_one->VD,pow_card->XN
open ZSpan renaming fundamentalDomain->I9,measure_fundamentalDomain_ne_zero->M_,fundamentalDomain_isBounded->OT,floor->Wj
open _root_ renaming ENNReal->EX,NNReal->EY,Real->E0,Rat->E1,Int->E2,Nat->E3,Complex->E4,IsCyclotomicExtension->E8,mem_nonZeroDivisors_of_ne_zero->Fc,map_mul->Ff,congrArg->Fh,ZMod->Fi,IsPrimitiveRoot->Fj,map_pow->Fn,NumberField->Fo,MonoidAlgebra->Fs,mul_comm->Ft,mul_le_mul_of_nonneg_left->Fv,map_one->FD,pow_mul->FE,dvd_mul_of_dvd_left->FL,NeZero->FQ,map_natCast->FX,mul_le_mul_of_nonneg_right->FY,Ideal->FZ,mul_assoc->F0,one_mul->F7,mul_one->F8,mul_pow->F9,IsCoprime->F_,pow_ne_zero->Gb,map_sub->Gj,dvd_pow_self->Gl,map_ne_zero_iff->Gm,orderOf_dvd_of_pow_eq_one->Gn,norm_nonneg->Go,dvd_mul_of_dvd_right->Gp,pow_succ->Gu,mul_left_cancel₀->Gx,mul_right_cancel₀->Gy,nsmul_eq_mul->GJ,one_pow->GM,mul_ne_zero->GV,zpow_natCast->GZ,pow_add->G0,map_prod->G4,ClassGroup->G5,map_intCast->G8,IsDedekindDomain->Ho,Polynomial->Hp,smul_eq_mul->Ht,pow_right_comm->Hu,ringChar->HB,norm_mul->HF,lipschitzOnWith_iff_dist_le_mul->HH,Finset->HK,LSeries->HL,pow_succ'->HR,Summable->HY,charZero_of_injective_algebraMap->Ig,GaussianInt->Ih,lt_of_lt_of_le->Ix,div_le_div_of_nonneg_right->Iy,abs_nonneg->Iz,orderOf->IB,zero_le_one->IF,mul_inv_cancel->IQ,summable_of_hasFiniteSupport->IR,primitiveRoots->IS,map_add->IT,abs_of_pos->I1,mem_primitiveRoots->Jg,LipschitzOnWith->Jh,inv_mul_cancel₀->Ji,pow_pos->Jm,mul_le_mul->Jr,FiniteDimensional->Jx,MulSemiringAction->Jy,dvd_mul_right->JD,pow_card_eq_one->JG,dvd_mul_left->JH,map_sum->JI,pow_orderOf_eq_one->JM,pow_le_pow_left₀->JR,Subgroup->JS,pow_one->JT,norm_tsum_le_tsum_norm->J6,mul_inv_cancel_left->Kb,sub_dvd_pow_sub_pow->Kc,CyclotomicField->Kh,IsGalois->Ko,isGalois_of_isSplittingField_X_pow_sub_C->Kp,isSplittingField_AdjoinRoot_X_pow_sub_C->Ky,sub_eq_zero->KL,pow_dvd_pow->KM,pow_le_pow_right₀->KT,MulChar->KU,dist_le_pi_dist->KZ,mul_div_cancel₀->K0,algebraMap_galRestrict_apply->K1,sub_self->K_,map_zero->La,X_pow_sub_C_irreducible_of_prime_pow->Lb,dist_pi_le_iff->Lw,norm_pow->Lx,inv_mul_cancel->Ly,jacobiSum_ringHomComp->LC,isIntegral_algebraMap_iff->LH,min_le_right->LU,le_max_left->LV,mul_add->LW,pow_zero->LX,zero_pow->LY,map_dvd->LZ,mul_inv_cancel_right->L0,mul_left_comm->L3,add_comm->Mj,mul_mul_mul_comm->Mk,summable_subtype_iff_indicator->Ml,map_nsmul->Mm,zpow_mul->Mn,le_antisymm->Mp,norm_add_le->Mq,DecidableEq->Mr,dist_eq_norm->Mx,mul_nonneg->My,eq_zero_of_pow_eq_zero->Mz,tsum_congr->MA,zero_add->ML,summable_geometric_of_lt_one->MM,abs_of_nonneg->MP,IsGaloisGroup->MQ,le_rfl->MW,dvd_add->M7,isUnit_of_dvd_one->M8,min_le_left->Nv,IsUnit->Nw,eq_inv_of_mul_eq_one_right->Nx,norm_sum_le->Ny,div_eq_mul_inv->Nz,starRingEnd->NA,mul_right_comm->NB,one_le_pow₀->NC,IsDomain->ND,Irreducible->NE,neg_one_mul->NF,autAdjoinRootXPowSubCEquiv->NG,le_max_right->NQ,mul_sub->NS,abs_mul->NT,norm_sub_norm_le->NU,jacobiSum->NV,map_neg->NW,orderOf_eq_card_of_forall_mem_zpowers->NX,if_pos->N6,left_ne_zero_of_mul->N8,norm_div->Oj,pow_ne_one_of_lt_orderOf->Ok,inv_pow->Oo,add_le_add->OB,if_neg->OC,pow_nonneg->OD,div_mul_eq_mul_div->OE,IsIntegral->OF,div_le_iff₀->OP,dist_nonneg->OQ,one_ne_zero->OR,mul_dvd_mul->OS,tsum_fintype->Pj,ContinuousOn->Pk,lt_or_gt_of_ne->Pl,div_pow->Pm,autAdjoinRootXPowSubCEquiv_root->Pu,le_mul_of_one_le_left->PA,norm_sub_le->P9,mul_div_cancel_left₀->P_,lowerBounds->Qa,right_ne_zero_of_mul->Qb,binomialSeries_apply->Qc,eq_inv_mul_of_mul_eq->Qd,exists_prime_orderOf_dvd_card->Qe,pow_le_pow_of_le_one->Qf,map_eq_zero_iff->Qp,mul_inv_cancel₀->Qq,mul_left_cancel->Qr,mul_geom_sum->QM,geom_sum_mul->QN,zsmul_eq_mul->QO,dvd_trans->QP,sub_zero->Rb,symmDiff->Rc,div_eq_inv_mul->Rd,congrFun->Re,zero_sub->Rf,add_zero->Rg,gaussSum->Rh,pow_left_injective->Ri,div_eq_iff->Rj,pow_dvd_pow_of_dvd->Rk,mem_eball_zero_iff->Rl,hasSum_geometric_of_lt_one->Rm,zpow_add->Rn,eq_neg_of_add_eq_zero_left->Ro,inv_eq_of_mul_eq_one_right->Rp,measurableSet_Ioi->RG,dvd_sub->RH,div_eq_one_iff_eq->RI,map_multiset_prod->RJ,IntermediateField->RK,sq_pos_of_ne_zero->RL,summable_sigma_of_nonneg->R3,norm_neg->SA,div_self->SB,mul_lt_mul_of_pos_right->SC,IsMulTorsionFree->SD,Nonempty->SF,orderOf_dvd_card->SG,dif_neg->S6,add_mul->S7,neg_eq_iff_add_eq_zero->S8,mul_le_of_le_one_right->S9,norm_sub_rev->S_,dvd_sub_left->Ta,CommMonoid->Tb,Algebra->Tc,Nontrivial->Td,zero_dvd_iff->Te,CommSemiring->Tf,inv_le_iff_one_le_mul₀->Tg,le_of_pow_le_pow_left₀->Th,FractionalIdeal->Ts,div_mul_cancel₀->Tt,mul_div_cancel_right₀->TG,mul_le_of_le_one_left->TH,eq_mul_inv_iff_mul_eq->TJ,le_of_mul_le_mul_left->TK,frontier->T7,lt_of_le_of_ne->T8,sub_sub_cancel->T9,add_sub_cancel->T_,div_le_self->Ua,two_ne_zero->Ub,inv_ne_zero->Uc,div_sub_one->Ud,add_sub_cancel_right->Ue,inv_mul_cancel_right->Uf,mul_inv_rev->Ug,PowerSeries->Uh,isIntegral_one->Ui,map_div₀->Uj,zpow_one->Uk,one_lt_pow₀->Ul,dvd_neg->Up,smul_zero->Uq,map_zsmul->Ur,tendsto_nhds_unique->UG,hasSum_nat_add_iff'->UH,orderOf_units->UO,natCast_zsmul->UP,IsScalarTower->UQ,NormedAddCommGroup->Vd,div_le_one->Ve,Associated->Vf,abs_div->VJ,isCompact_univ_pi->VK,dif_pos->VL,tsum_subtype->VM,inv_le_comm₀->VN,continuousOn_tsum->VP,sub_mul->VQ,CharZero->VR,orderOf_injective->VS,FractionRing->VT,algebraMap_int_eq->VU,le_trans->VV,one_smul->VW,rootsOfUnity->VX,zpow_sub_one->VY,lt_min->Wf,norm_prod->Wg,mul_right_cancel->Wh,sq_nonneg->Wi,le_div_iff₀->Wy,zero_lt_one->Wz,le_abs_self->WA,tsum_nonneg->WC,interior_subset->WQ,norm_le_pi_norm->WR,LSeriesSummable->WS,div_le_div_iff₀->WT,sub_div->W2,mul_pos->W3,AddChar->W4,abs_pow->W5,add_pow->W6,abs_inv->W7,map_inv->W8,inv_inv->W9,BorelSpace->Xo,interior->Xp,abs_le->Xq,neg_add_cancel->Xr,half_pos->Xt,CharP->Xu,pow_eq_pow_mod->Xx,HasSum->Xy,isUnit_one->Xz,sub_add_cancel->XA,AdjoinRoot->XB,MeasurableSet->X7,LipschitzWith->X8,mul_div_assoc->X_,frobenius_def->Ya,geom_sum₂_mul->Yb,inv_injective->Yc,AddCommMonoid->Yd,pow_left_inj₀->Ye,add_assoc->Yk,Prime->Yn,frobenius->Yo,smul_smul->Yp,map_zpow₀->Yq,zpow_add₀->Yr,neg_mul->YF,summable_sum->YG,one_div->YH,powMonoidHom->YI,sq_abs->YJ,le_csSup->Y0,smul_sub->Y1,one_zpow->Y2,map_zpow->Y3,zpow_sub->Y4,pow_sub₀->Y5,neg_sq->Zi,IsEmpty->Zp,dvd_rfl->Zr,mul_neg->Zs,inv_one->Zt
open nonZeroDivisors renaming ne_zero->HZ,coe_ne_zero->QL
namespace Consecutive
section
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
 NumberField.InfinitePlace NumberField.Units
open MeasureTheory Set Filter
open scoped Pointwise nonZeroDivisors ENNReal NNReal Real Classical
section LatticeGeometry
variable {E:Type*} [Vd E] [NormedSpace E0 E] [Jx E0 E]
 [MeasureSpace E] [Xo E] [Measure.IsAddHaarMeasure (volume:Measure E)]
omit [FiniteDimensional E0 E] [MeasureSpace E] [BorelSpace E]
 [Measure.IsAddHaarMeasure (volume:Measure E)] in
lemma Av {T:Set E} {D:E0} (_hD:0<=D)
  {a b:E} (ha:a∈T) (hb:b ∉ T) (w:‖a - b‖<=D) :
  ∃ z∈T7 T,‖a - z‖<=D/\‖b - z‖<=D:=by
 let g:E0->E:=fun t=>(1 - t)•a+t•b
 have j:Continuous g:=by fun_prop
 have y:g 0=a:=by simp[g]
 have a4:g 1=b:=by simp[g]
 let S:Set E0:={t∈Icc (0:E0) 1 | g t∈T}
 have o:S.Nonempty:=⟨0,⟨MW,IF⟩,by rwa[y]⟩
 have f:BddAbove S:=⟨1,fun _ ht=>ht.1.2⟩;let c:E0:=sSup S
 have l:0<=c:=Y0 f ⟨⟨MW,IF⟩,by rwa[y]⟩
 have d:c<=1:=csSup_le o fun _ ht=>ht.1.2
 have u:g c∈closure T:=by rw[Metric.mem_closure_iff];intro ε a2;obtain⟨δ,a0,p⟩:=Metric.continuousAt_iff.mp j.continuousAt ε a2;obtain⟨t,x,a5⟩:=exists_lt_of_lt_csSup o (sub_lt_self c a0);have a3:t<=c:=Y0 f x;refine⟨g t,x.2,?_⟩;rw[dist_comm];apply p;rw[Jj,abs_lt];constructor <;> linarith
 have h:g c ∉ Xp T:=by
  intro n
  by_cases h1:c=1
  ·rw[h1,a4] at n;exact hb (WQ n)
  ·have a1:c < 1:=T8 d h1;have s:IsOpen (g ⁻¹' Xp T):=isOpen_interior.preimage j;obtain⟨δ,a0,v⟩:=Metric.isOpen_iff.mp s c n;let i:=min 1 (c+δ / 2)
   have e:c < i:=Wf a1 (by linarith)
   have k:i∈Metric.ball c δ:=by rw[Metric.mem_ball,Jj,I1 (sub_pos.mpr e)];have :i<=c+δ / 2:=LU _ _;linarith
   have r:g i∈T:=WQ (v k)
   have m:i∈S:=⟨⟨by linarith,Nv _ _⟩,r⟩
   exact not_le_of_gt e (Y0 f m)
 refine⟨g c,⟨u,h⟩,?_,?_⟩
 ·have q:a - g c=c•(a - b):=by simp[g,sub_smul,Y1];abel
  rw[q,_root_.norm_smul,GE l]
  calc
   c*‖a - b‖<=1*D:=Jr d w (Go _) IF
   _=D:=F7 D
 ·have q:b - g c=-(1 - c)•(a - b):=by simp[g,sub_smul,Y1];abel
  rw[q,_root_.norm_smul,SA,GE (sub_nonneg.mpr d)]
  calc
   (1 - c)*‖a - b‖<=1*D:=
    Jr (by linarith) w (Go _) IF
   _=D:=F7 D
omit [BorelSpace E] in
lemma Az {k:E3} {L:EY} {D:E0} (_hD:0<=D)
  {e:(Fin k->E0)->E} (a5:Jh L e (I2.pi fun _=>Icc (0:E0) 1)) :
  ∃ C:E0,0<=C/\∀ R:E0,1<=R ->
   volume {y:E | ∃ t∈I2.pi (fun _:Fin k=>Icc (0:E0) 1),‖y - R•e t‖<=D}<=
    Ll (C*R^k):=by
 let c:EX:=volume (KO (0:E) (L+D));have l:c≠⊤:=(Metric.isBounded_closedBall.measure_lt_top).ne
 refine⟨2^k*c.toReal,by positivity,fun R hR=>?_⟩
 let N:E3:=Nat.ceil R
 have d:0 < N:=Nat.ceil_pos.mpr (by linarith)
 have s:R<=(N:E0):=Nat.le_ceil R
 have r:(N:E0)<=2*R:=by
  have v:(N:E0) < R+1:=Nat.ceil_lt_add_one (by linarith)
  linarith
 let a (g:Fin k->Fin N):Fin k->E0:=fun i=>((g i:E3):E0) / (N:E0)
 have j (g:Fin k->Fin N):a g∈I2.pi (fun _:Fin k=>Icc (0:E0) 1):=by
  intro i _
  refine⟨by positivity,?_⟩
  exact(Ve (HI.mpr d)).mpr (TM.mpr (g i).2.le)
 have w:{y:E | ∃ t∈I2.pi (fun _:Fin k=>Icc (0:E0) 1),‖y - R•e t‖<=D} ⊆
   ⋃ g:Fin k->Fin N,KO (R•e (a g)) (L+D):=by
  rintro y ⟨t,ht,hy⟩
  let b:Fin k->Fin N:=fun i =>
   ⟨min (N - 1) ⌊t i*(N:E0)⌋₊,Nat.lt_of_le_of_lt (Nv _ _) (Nat.sub_lt d one_pos)⟩
  refine Lm.mpr ⟨b,?_⟩;rw[Tu,Mx]
  have o:dist t (a b)<=1 / (N:E0):=by
   rw[Lw (by positivity)]
   intro i;rw[Jj];have z:=ht i (OV i);have f:0<=t i*(N:E0):=My z.1 (FR _);have h:(0:E0) < (N:E0):=HI.mpr d
   by_cases v:⌊t i*(N:E0)⌋₊<=N - 1
   ·have n:((b i:E3):E0)=(⌊t i*(N:E0)⌋₊:E0):=by
     simp[b,min_eq_right v]
    rw[show a b i=(⌊t i*(N:E0)⌋₊:E0) / (N:E0) by simp[a,n]]
    have a7:(⌊t i*(N:E0)⌋₊:E0)<=t i*(N:E0):=Vl f;have a6:t i*(N:E0) < (⌊t i*(N:E0)⌋₊:E0)+1:=Nat.lt_floor_add_one _;rw[Xq];constructor
    ·rw[le_sub_iff_add_le,<- neg_div,<- add_div,OP h];linarith
    ·rw[sub_le_iff_le_add,<- add_div,Wy h];linarith
   ·have a3:N<=⌊t i*(N:E0)⌋₊:=by omega
    have n:((b i:E3):E0)=((N - 1:E3):E0):=by simp[b,min_eq_left (by omega:N - 1<=⌊t i*(N:E0)⌋₊)]
    rw[show a b i=((N - 1:E3):E0) / (N:E0) by simp[a,n]]
    have q:1<=t i:=by have h1:(N:E0)<=(⌊t i*(N:E0)⌋₊:E0):=TM.mpr a3;have h2:(⌊t i*(N:E0)⌋₊:E0)<=t i*(N:E0):=Vl f;nlinarith
    have a0:t i=1:=Mp z.2 q
    rw[a0,Ms d,Hv,W2,SB h.ne',
     T9,MP (by positivity)]
  have m:‖e t - e (a b)‖<=(L:E0) / (N:E0):=by
   have h1:=a5.dist_le_mul t ht (a b) (j b);rw[Mx] at h1
   calc
    ‖e t - e (a b)‖<=(L:E0)*dist t (a b):=h1
    _<=(L:E0)*(1 / (N:E0)):=Fv o L.2
    _=(L:E0) / (N:E0):=by ring
  have p:‖R•e t - R•e (a b)‖<=L:=by
   rw[<- Y1,_root_.norm_smul,GE (by linarith)]
   calc
    R*‖e t - e (a b)‖<=R*((L:E0) / (N:E0)):=
      Fv m (by linarith)
    _=(L:E0)*(R / (N:E0)):=by ring
    _<=(L:E0)*1:=Fv
      ((Ve (HI.mpr d)).mpr s) L.2
    _=L:=F8 _
  calc
   ‖y - R•e (a b)‖=‖(y - R•e t)+(R•e t - R•e (a b))‖:=by abel_nf
   _<=‖y - R•e t‖+‖R•e t - R•e (a b)‖:=Mq _ _
   _<=D+L:=OB hy p
   _=L+D:=Mj _ _
 calc
  volume {y:E | ∃ t∈I2.pi (fun _:Fin k=>Icc (0:E0) 1),‖y - R•e t‖<=D}
   <=volume (⋃ g:Fin k->Fin N,KO (R•e (a g)) (L+D)):=measure_mono w
  _<=∑ g:Fin k->Fin N,volume (KO (R•e (a g)) (L+D)):=measure_iUnion_fintype_le _ _
  _=(N^k:E3)*c:=by
    have a4 (g:Fin k->Fin N) :
      volume (KO (R•e (a g)) (L+D))=c:=by
     have a2:KO (R•e (a g)) (L+D)=
       (R•e (a g))+ᵥ KO (0:E) (L+D):=by
      ext x;simp only [Tu,Mx,NH,vadd_eq_add,Rb];constructor
      ·intro hx
       exact⟨x - R•e (a g),by simpa using hx,T_ _ _⟩
      ·rintro⟨y,hy,rfl⟩
       simpa using hy
     rw[a2,measure_vadd]
    simp[a4,Kq]
  _<=Ll (2^k*c.toReal*R^k):=by
    have u:((N^k:E3):EX)*c=Ll (((N^k:E3):E0)*c.toReal):=by rw[ENNReal.ofReal_mul (FR _),ENNReal.ofReal_natCast,ENNReal.ofReal_toReal l]
    rw[u];apply ENNReal.ofReal_le_ofReal
    have a1:((N^k:E3):E0)<=(2*R)^k:=by rw[IG];exact JR (FR _) r k
    calc
     ((N^k:E3):E0)*c.toReal<=(2*R)^k*c.toReal:=FY a1 ENNReal.toReal_nonneg
     _=2^k*c.toReal*R^k:=by rw[F9];ring
lemma AZ {ι:Type*} [Fintype ι] [Mr ι]
  (b:Module.Basis ι E0 E) (v:E) {S:Set E} (_hS_meas:X7 S)
  (a4:L4 S)
  {M:Type*} [Fintype M] (γ:M->(Fin (Fl E0 E - 1)->E0)->E)
  (L:M->EY)
  (aa:∀ m,Jh (L m) (γ m) (I2.pi fun _=>Icc (0:E0) 1))
  (ag:T7 S ⊆ ⋃ m,γ m '' I2.pi (fun _=>Icc (0:E0) 1)) :
  let Λ:=(Ip E2 (KP b)).toAddSubgroup;let F:=I9 b
  ∃ C:E0,∀ R:E0,1<=R ->
   |((GQ {x:Λ // v+x.1∈R•S}:E0) -
     (volume S).toReal / (volume F).toReal*R^Fl E0 E)|<=
    C*R^(Fl E0 E - 1):=by
 classical
 intro Λ F;have ae:X7 F:=ZSpan.fundamentalDomain_measurableSet b;have a2:L4 F:=OT b;have ai:volume F≠0:=M_ b;have n:volume F≠⊤:=a2.measure_lt_top.ne;have a3:0 < (volume F).toReal:=QQ ai n
 obtain⟨D,hD_pos,hD_bd⟩:∃ D:E0,0 < D/\∀ f∈F,‖f‖<=D:=by obtain⟨C,hC⟩:=isBounded_iff_forall_norm_le.mp a2;exact⟨max C 1,Ix Wz (NQ _ _),fun f hf=>(hC f hf).trans (LV _ _)⟩
 have p (m:M):=Az (E:=E) hD_pos.le (aa m);choose Cm hCm_nn hCm_bd using p;refine⟨(∑ m:M,Cm m) / (volume F).toReal,fun R hR=>?_⟩
 have e:0 < R:=by linarith
 have a7:volume S≠⊤:=a4.measure_lt_top.ne
 have ab:L4 (R•S):=by obtain⟨C,hC⟩:=isBounded_iff_forall_norm_le.mp a4;refine isBounded_iff_forall_norm_le.mpr ⟨R*max C 0,?_⟩;rintro _ ⟨w,hw,rfl⟩;rw[_root_.norm_smul,GE e.le];exact Fv ((hC w hw).trans (LV _ _)) e.le
 have b0:Finite {x:Λ // v+x.1∈R•S}:=by
  have a8:L4 {x:E | v+x∈R•S}:=by
   obtain⟨C,hC⟩:=isBounded_iff_forall_norm_le.mp ab;refine isBounded_iff_forall_norm_le.mpr ⟨C+‖v‖,fun x hx=>?_⟩
   calc
    ‖x‖=‖(v+x) - v‖:=by abel_nf
    _<=‖v+x‖+‖v‖:=P9 _ _
    _<=C+‖v‖:=OB (hC _ hx) MW
  have a6:({x:E | v+x∈R•S} ∩ (Ip E2 (KP b):Set E)).Finite:=ZSpan.setFinite_inter b a8;have :Finite ↑({x:E | v+x∈R•S} ∩ (Ip E2 (KP b):Set E)):=a6.to_subtype
  exact IZ (fun a:{x:Λ // v+x.1∈R•S} =>
   (⟨a.1.1,a.2,a.1.2⟩:↑({x:E | v+x∈R•S} ∩ (Ip E2 (KP b):Set E))))
   (fun d g h=>Fd (Fd (KB h)))
 let :Fintype {x:Λ // v+x.1∈R•S}:=GT _;let U:Set E:=⋃ x:{x:Λ // v+x.1∈R•S},(v+x.1.1)+ᵥ F
 have a5:volume U=(GQ {x:Λ // v+x.1∈R•S}:EX)*volume F:=by
  rw[Fk]
  have ao:Pairwise (TN Disjoint
    fun x:{x:Λ // v+x.1∈R•S}=>(v+x.1.1)+ᵥ F):=by
   intro d g b8;rw[TN,Set.disjoint_left];intro y b4 b6;obtain⟨fa,bc,ay⟩:=NH.mp b4;obtain⟨fb,bd,az⟩:=NH.mp b6
   have b7:d.1.1+fa=g.1.1+fb:=by have h1:(v+d.1.1)+fa=(v+g.1.1)+fb:=ay.trans az.symm;rw[Yk,Yk] at h1;exact add_left_cancel h1
   have ar:(-d.1.1:E)+(d.1.1+fa)=fa:=by abel
   have aq:(-g.1.1:E)+(d.1.1+fa)=fb:=by rw[b7];abel
   have al:(⟨-d.1.1,neg_mem d.1.2⟩:Ip E2 (KP b))+ᵥ (d.1.1+fa)∈F:=by show (-d.1.1:E)+(d.1.1+fa)∈F;rwa[ar]
   have af:(⟨-g.1.1,neg_mem g.1.2⟩:Ip E2 (KP b))+ᵥ (d.1.1+fa)∈F:=by show (-g.1.1:E)+(d.1.1+fa)∈F;rwa[aq]
   have ac:=Fh Hk
    ((ZSpan.exist_unique_vadd_mem_fundamentalDomain b (d.1.1+fa)).unique al af)
   exact b8 (Fd (Fd (neg_injective ac)))
  rw[measure_iUnion ao (fun _=>ae.const_vadd _)];simp[measure_vadd,Pj]
 have r:volume (R•S)=Ll (R^Fl E0 E)*volume S:=by rw[Measure.addHaar_smul volume R S,I1 (Jm e _)]
 have a1:Rc U (R•S) ⊆
   ⋃ m:M,{y:E | ∃ t∈I2.pi (fun _:Fin (Fl E0 E - 1)=>Icc (0:E0) 1),
    ‖y - R•γ m t‖<=D}:=by
  have q:T7 (R•S)=R•T7 S:=by let h:E ≃ₜ E:=Homeomorph.smulOfNeZero R e.ne';exact(h.image_frontier S).symm
  intro y hy
  have an:∃ z∈T7 (R•S),‖y - z‖<=D:=by
   rcases hy with ⟨b5,ad⟩ | ⟨hyRS,ak⟩
   ·obtain⟨x,ba⟩:=Lm.mp b5;obtain⟨f,aj,ap⟩:=NH.mp ba
    have u:‖(v+x.1.1) - y‖<=D:=by
     have :(v+x.1.1) - y=-f:=by rw[<- ap];change(v+x.1.1) - ((v+x.1.1)+f)=-f;abel
     rw[this,SA];exact hD_bd f aj
    obtain⟨z,hz,_,bb⟩:=Av hD_pos.le x.2 ad u;exact⟨z,hz,bb⟩
   ·let j:Ip E2 (KP b):=Wj b (y - v);let f:E:=ZSpan.fract b (y - v);have aj:f∈F:=ZSpan.fract_mem_fundamentalDomain b (y - v)
    have ax:j.1+f=y - v:=by change(Wj b (y - v):E)+((y - v) - (Wj b (y - v):E))=y - v;abel
    have ah:v+j.1 ∉ R•S:=by intro av;apply ak;refine Lm.mpr ⟨⟨⟨j.1,j.2⟩,av⟩,NH.mpr ⟨f,aj,?_⟩⟩;change(v+j.1)+f=y;rw[Yk,ax,T_]
    have u:‖y - (v+j.1)‖<=D:=by
     have :y - (v+j.1)=f:=by rw[<- sub_sub,<- ax];abel
     rw[this];exact hD_bd f aj
    obtain⟨z,hz,b3,_⟩:=Av hD_pos.le hyRS ah u;exact⟨z,hz,b3⟩
  obtain⟨z,hz,b9⟩:=an;rw[q] at hz;obtain⟨w,hw,rfl⟩:=hz;obtain⟨m,hm⟩:=Lm.mp (ag hw);obtain⟨t,ht,rfl⟩:=hm;exact Lm.mpr ⟨m,t,ht,b9⟩
 have k:volume (Rc U (R•S))<=
   Ll ((∑ m:M,Cm m)*R^(Fl E0 E - 1)):=by
  calc
   volume (Rc U (R•S))
    <=volume (⋃ m:M,{y:E | ∃ t∈I2.pi (fun _=>Icc (0:E0) 1),‖y - R•γ m t‖<=D}):=measure_mono a1
   _<=∑ m:M,volume {y:E | ∃ t∈I2.pi (fun _=>Icc (0:E0) 1),‖y - R•γ m t‖<=D}:=measure_iUnion_fintype_le _ _
   _<=∑ m:M,Ll (Cm m*R^(Fl E0 E - 1)):=H5 fun m _=>hCm_bd m R hR
   _=Ll ((∑ m:M,Cm m)*R^(Fl E0 E - 1)):=by rw[<- ENNReal.ofReal_sum_of_nonneg (fun m _=>My (hCm_nn m) (by positivity)),<- H6]
 have o:volume U≠⊤:=by rw[a5];exact UR (ENNReal.natCast_ne_top _) n
 have i:volume (R•S)≠⊤:=by rw[r];exact UR Tv a7
 have a9:|(volume U).toReal - (volume (R•S)).toReal|<=
   (volume (Rc U (R•S))).toReal:=by
  have h1:volume U<=volume (R•S)+volume (Rc U (R•S)):=
   (measure_mono fun y hy=>by
    by_cases h:y∈R•S
    ·exact Nb h
    ·exact KC (Nb ⟨hy,h⟩)).trans (measure_union_le _ _)
  have h2:volume (R•S)<=volume U+volume (Rc U (R•S)):=
   (measure_mono fun y hy=>by
    by_cases h:y∈U
    ·exact Nb h
    ·exact KC (KC ⟨hy,h⟩)).trans (measure_union_le _ _)
  have c:volume (Rc U (R•S))≠⊤:=(lt_of_le_of_lt k ENNReal.ofReal_lt_top).ne;have b1:=Qs (US.mpr ⟨i,c⟩) h1;have b2:=Qs (US.mpr ⟨o,c⟩) h2;rw[UT i c] at b1;rw[UT o c] at b2;rw[Xq];constructor <;> linarith
 have l:(volume (Rc U (R•S))).toReal<=(∑ m:M,Cm m)*R^(Fl E0 E - 1):=
  (Qs Tv k).trans_eq
   (Pv (My (MX fun m _=>hCm_nn m) (by positivity)))
 have a0:(volume U).toReal=
   (GQ {x:Λ // v+x.1∈R•S}:E0)*(volume F).toReal:=by
  rw[a5,QR,ENNReal.toReal_natCast]
 have s:(volume (R•S)).toReal=
   R^Fl E0 E*(volume S).toReal:=by
  rw[r,QR,Pv (by positivity)]
 have am:=Iy (a9.trans l) a3.le;rw[a0,s] at am
 have au:|((GQ {x:Λ // v+x.1∈R•S}:E0)*(volume F).toReal - R^Fl E0 E*(volume S).toReal)| / (volume F).toReal=
   |((GQ {x:Λ // v+x.1∈R•S}:E0) -
    (volume S).toReal / (volume F).toReal*R^Fl E0 E)|:=by
  calc
   _=|((GQ {x:Λ // v+x.1∈R•S}:E0)*(volume F).toReal -
     R^Fl E0 E*(volume S).toReal)| / |(volume F).toReal|:=by rw[I1 a3]
   _=_:=by rw[<- VJ];congr 1;field_simp
 rw[au] at am
 have aw:(∑ m:M,Cm m)*R^(Fl E0 E - 1) / (volume F).toReal=
   (∑ m:M,Cm m) / (volume F).toReal*R^(Fl E0 E - 1):=by ring
 linarith
end LatticeGeometry
section NormLeOneFrontier
lemma B1 (B:E0) :
  Jh ⟨Nc B,(OW B).le⟩ Nc (Icc (-B) B):=by
 apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun _ _=>Real.differentiableAt_exp)
  (fun x hx=>?_) (convex_Icc (-B) B)
 rw[Real.deriv_exp,Real.nnnorm_of_nonneg (OW x).le];exact Subtype.mk_le_mk.mpr (WD.mpr hx.2)
lemma AT (K:Type*) [Field K] [Fo K] :
  ∃ L:EY,Jh L (FA (K:=K))
   (I2.pi fun _:Fw K=>Icc (0:E0) 1):=by
 classical
 let Q:Set (Fw K->E0):=I2.pi fun _=>Icc (0:E0) 1;let a:(Fw K->E0) →L[E0] (Fw K->E0):=(Wk K).equivFunL.symm.toContinuousLinearMap;have d:X8 ‖a‖₊ a:=a.lipschitz;have e:L4 (a '' Q):=((VK fun _=>isCompact_Icc).image a.continuous).isBounded;obtain⟨B,k⟩:=isBounded_iff_forall_norm_le.mp e;let B':E0:=max B 0;have h:0<=B':=NQ _ _
 have c (x:Fw K->E0) (i:x∈Q) (w:Fw K) :
   a x w / (w.mult:E0)∈Icc (-B') B':=by
  have f:‖a x w‖<=B':=(WR (a x) w).trans ((k _ ⟨x,i,rfl⟩).trans (LV _ _))
  have b:(1:E0)<=(w.mult:E0):=by
   have :1<=w.mult:=by unfold UU;split_ifs <;> decide
   exact_mod_cast this
  have g:|a x w / (w.mult:E0)|<=B':=by
   rw[VJ,I1 (by linarith:(0:E0) < w.mult)]
   exact Ua (Iz _) b |>.trans (by simpa [Hc] using f)
  exact abs_le.mp g
 let Lex:EY:=⟨Nc B',(OW B').le⟩;refine⟨Lex*‖a‖₊,?_⟩;rw[HH];intro x i y l
 rw[Lw (by positivity)]
 intro w;change dist (SJ (a x) w) (SJ (a y) w)<=_;rw[Qh,Qh,<- Rd,<- Rd];have m:=(B1 B').dist_le_mul _ (c x i w) _ (c y l w)
 have b:(1:E0)<=(w.mult:E0):=by
  have :1<=w.mult:=by unfold UU;split_ifs <;> decide
  exact_mod_cast this
 have n:dist (a x w / (w.mult:E0)) (a y w / (w.mult:E0))<=dist (a x) (a y):=by
  rw[Jj,<- W2,VJ,I1 (by linarith:(0:E0) < w.mult)]
  exact(Ua (Iz _) b).trans
   (by simpa [Jj] using KZ (a x) (a y) w)
 have j:=d.dist_le_mul x y;push_cast
 calc
  dist (Nc (a x w / w.mult)) (Nc (a y w / w.mult))
   <=(Lex:E0)*dist (a x w / w.mult) (a y w / w.mult):=m
  _<=(Lex:E0)*dist (a x) (a y):=Fv n Lex.2
  _<=(Lex:E0)*(‖a‖₊*dist x y):=Fv j Lex.2
  _=(Lex:E0)*‖a‖₊*dist x y:=by ring
lemma Bj :
  X8 (NNReal.mk (2*π+2*π) (by positivity))
   (fun g:E0=>(KD (2*π*g):E4)+Kr*JW (2*π*g)):=by
 rw[lipschitzWith_iff_dist_le_mul];intro a b;rw[Mx]
 have d:‖((KD (2*π*a):E4) - KD (2*π*b))‖<=2*π* |a - b|:=by
  rw[<- UV,I3,Hc];have f:=Real.lipschitzWith_cos.dist_le_mul (2*π*a) (2*π*b)
  simpa [Jj,<- NS,NT,I1 Real.two_pi_pos] using f
 have e:‖Kr*((JW (2*π*a):E4) - JW (2*π*b))‖<=2*π* |a - b|:=by
  rw[HF,Complex.norm_I,F7,<- UV,I3,Hc];have f:=Real.lipschitzWith_sin.dist_le_mul (2*π*a) (2*π*b)
  simpa [Jj,<- NS,NT,I1 Real.two_pi_pos] using f
 have c:((KD (2*π*a):E4)+Kr*JW (2*π*a)) - ((KD (2*π*b):E4)+Kr*JW (2*π*b))=((KD (2*π*a):E4) - KD (2*π*b))+
   Kr*((JW (2*π*a):E4) - JW (2*π*b)):=by ring
 rw[c]
 calc
  ‖((KD (2*π*a):E4) - KD (2*π*b))+Kr*((JW (2*π*a):E4) - JW (2*π*b))‖
   <=‖((KD (2*π*a):E4) - KD (2*π*b))‖+‖Kr*((JW (2*π*a):E4) - JW (2*π*b))‖:=Mq _ _
  _<=2*π* |a - b| +2*π* |a - b|:=OB d e
  _=(2*π+2*π)*dist a b:=by rw[Jj];ring
lemma BI (z:E4) :
  ∃ d∈Icc (0:E0) 1,
   z=(‖z‖:E4)*((KD (2*π*d):E4)+Kr*JW (2*π*d)):=by
 by_cases hz:z=0
 ·exact⟨0,⟨MW,IF⟩,by simp[hz]⟩
 ·let a:=z.arg;have g:-π < a:=Complex.neg_pi_lt_arg z;have f:a<=π:=Complex.arg_le_pi z;let d:E0:=if 0<=a then a / (2*π) else (a+2*π) / (2*π)
  have c:d∈Icc (0:E0) 1:=by
   dsimp only [d]
   split_ifs with h
   ·exact⟨div_nonneg h (by positivity),(Ve Real.two_pi_pos).mpr (by linarith [YM])⟩
   ·exact⟨div_nonneg (by linarith [YM]) (by positivity),
                         (Ve Real.two_pi_pos).mpr (by linarith)⟩
  refine⟨d,c,?_⟩
  have e:(KD (2*π*d):E4)+Kr*JW (2*π*d)=
    (KD a:E4)+Kr*JW a:=by
   dsimp only [d]
   split_ifs with h
   ·rw[K0 _ Real.two_pi_pos.ne']
   ·rw[K0 _ Real.two_pi_pos.ne',Real.cos_add_two_pi,Real.sin_add_two_pi]
  rw[e];have b:=Complex.norm_mul_cos_add_sin_mul_I z;rw[<- UW,<- UX,Ft (JW _:E4) Kr] at b;exact b.symm
lemma AG (K:Type*) [Field K] [Fo K] :
  Fl E0 (HX K)=Fl E1 K:=by
 change Fl E0 (({w:Fw K // IsReal w}->E0) ×
  ({w:Fw K // IsComplex w}->E4))=Fl E1 K
 rw[Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,G1,GU,Ht,Complex.finrank_real_complex,Ft _ 2];exact card_add_two_mul_card_eq_rank K
set_option maxHeartbeats 600000 in
lemma Ar (K:Type u) [Field K] [Fo K]
  [IY K] :
  ∃ (M:Type u) (_:Fintype M)
   (γ:M->(Fin (Fl E0 (HX K) - 1)->E0)->HX K)
   (L:M->EY),
   (∀ m,Jh (L m) (γ m) (I2.pi fun _=>Icc (0:E0) 1)) /\
   T7 (PP K) ⊆ ⋃ m,γ m '' I2.pi (fun _=>Icc (0:E0) 1):=by
 let w₀:=Ke (K:=K);have ag:nrRealPlaces K=0:=NI K
 have j:Zp {w:Fw K // IsReal w}:=by rw[<- Fintype.card_eq_zero_iff];exact ag
 have ae:Fa (Fw K)=nrComplexPlaces K:=by have:=card_eq_nrRealPlaces_add_nrComplexPlaces (K:=K);omega
 have ak:Fl E0 (HX K)=2*Fa (Fw K):=by have h1:=card_add_two_mul_card_eq_rank (K:=K);rw[ag,ML,<- ae] at h1;rw[AG,h1]
 let Face:=Option (Unit ⊕ ({w:Fw K // w≠w₀} × Bool));obtain⟨g,ax⟩:=AT K;let an:Set (Fw K->E0):=I2.pi fun _=>Icc (0:E0) 1
 obtain⟨M_exp,hM_exp⟩:∃ M:E0,0<=M/\∀ y∈an,∀ w,FA y w<=M:=by
  obtain⟨C,hC⟩:=isBounded_iff_forall_norm_le.mp
   (((VK fun _=>isCompact_Icc).image
    (TO K)).isBounded)
  exact⟨max C 0,NQ _ _,fun y hy w =>
   (WA _).trans ((WR _ w).trans ((hC _ ⟨y,hy,rfl⟩).trans (LV _ _)))⟩
 have ai (e:Fw K) : Fa (Fin (Fl E0 (HX K) - 1))=
   Fa ({w:Fw K // w≠e} ⊕ Fw K):=by
  rw[Kq,Fintype.card_sum,QS,R4,ak];have bc:0 < Fa (Fw K):=Fintype.card_pos;omega
 let f (e:Fw K) : Fin (Fl E0 (HX K) - 1) ≃ {w:Fw K // w≠e} ⊕ Fw K:=Fintype.equivOfCardEq (ai e);let a1 (c:E0) (y:Fw K->E0) (θ:Fw K->E0):HX K:=(fun w=>(j.false w).elim,fun w=>((c*FA y w.1:E0):E4)*((KD (2*π*θ w.1):E4)+Kr*JW (2*π*θ w.1)))
 let l:EY:=⟨2*π+2*π,by positivity⟩
 let a3:EY:=⟨M_exp+g+M_exp*l,add_nonneg (add_nonneg hM_exp.1 g.2) (My hM_exp.1 l.2)⟩
 have v {k:E3}
   (cF:(Fin k->E0)->E0) (yF:(Fin k->E0)->(Fw K->E0))
   (x:(Fin k->E0)->(Fw K->E0))
   (hc_mem:∀ t∈I2.pi (fun _:Fin k=>Icc (0:E0) 1),cF t∈Icc (0:E0) 1)
   (n:∀ t∈I2.pi (fun _:Fin k=>Icc (0:E0) 1),yF t∈an)
   (hc_lip:Jh 1 cF (I2.pi fun _=>Icc (0:E0) 1))
   (hy_lip:Jh 1 yF (I2.pi fun _=>Icc (0:E0) 1))
   (ap:Jh 1 x (I2.pi fun _=>Icc (0:E0) 1)) :
   Jh a3 (fun t=>a1 (cF t) (yF t) (x t))
    (I2.pi fun _=>Icc (0:E0) 1):=by
  rw[HH];intro a a0 d a7;rw[Prod.dist_eq,max_le_iff];constructor
  ·rw[Lw (by positivity)];intro w;exact(j.false w).elim
  ·rw[Lw (by positivity)]
   intro w;rw[Mx];set p:=cF a*FA (yF a) w.1;set a4:=cF d*FA (yF d) w.1;set a5:E4:=(KD (2*π*x a w.1):E4)+Kr*JW (2*π*x a w.1);set q:E4:=(KD (2*π*x d w.1):E4)+Kr*JW (2*π*x d w.1)
   have b1:‖q‖=1:=by have h:=Complex.norm_cos_add_sin_mul_I (2*π*x d w.1);rw[<- UW,<- UX,Ft (JW _:E4) Kr] at h;exact h
   have aj:|p|<=M_exp:=by
    have av:=hc_mem a a0;have b6:=hM_exp.2 (yF a) (n a a0) w.1;have a2:0<=FA (yF a) w.1:=(Po _ _).le;rw[MP (My av.1 a2)]
    calc
     cF a*FA (yF a) w.1
      <=1*M_exp:=Jr av.2 b6 a2 IF
     _=M_exp:=F7 _
   have b4:|p - a4|<=(M_exp+g)*dist a d:=by
    have h1:p - a4=(cF a - cF d)*FA (yF a) w.1+
      cF d*(FA (yF a) w.1 -
       FA (yF d) w.1):=by ring
    rw[h1]
    have b7:|cF a - cF d|<=dist a d:=by simpa [Jj] using hc_lip.dist_le_mul a a0 d a7
    have b8:|FA (yF a) w.1 -
      FA (yF d) w.1|<=(g:E0)*dist a d:=by
     have ha:=KZ (FA (yF a))
      (FA (yF d)) w.1
     have hb:=ax.dist_le_mul (yF a) (n a a0) (yF d) (n d a7);have hc:=hy_lip.dist_le_mul a a0 d a7;rw[Jj] at ha
     calc
      _<=dist (FA (yF a)) (FA (yF d)):=ha
      _<=(g:E0)*dist (yF a) (yF d):=hb
      _<=(g:E0)*(1*dist a d):=Fv hc g.2
      _=(g:E0)*dist a d:=by ring
    have b5:=hc_mem d a7;have a2:=(Po (yF a) w.1).le;have aw:=hM_exp.2 (yF a) (n a a0) w.1
    calc
     |(cF a - cF d)*FA (yF a) w.1+
       cF d*(FA (yF a) w.1 - FA (yF d) w.1)|
      <=|cF a - cF d| *FA (yF a) w.1+
       cF d* |FA (yF a) w.1 - FA (yF d) w.1|:=by
       refine(abs_add_le _ _).trans ?_;rw[NT,NT,MP a2,MP b5.1]
     _<=dist a d*M_exp+1*((g:E0)*dist a d):=
       OB (Jr b7 aw a2 OQ)
        (Jr b5.2 b8 (Iz _) IF)
     _=(M_exp+g)*dist a d:=by ring
   have au:‖a5 - q‖<=(l:E0)*dist a d:=by
    have h1:=Bj.dist_le_mul (x a w.1) (x d w.1);have h2:=KZ (x a) (x d) w.1;have h3:=ap.dist_le_mul a a0 d a7;rw[Mx] at h1
    calc
     ‖a5 - q‖<=(l:E0)*dist (x a w.1) (x d w.1):=h1
     _<=(l:E0)*dist (x a) (x d):=Fv h2 l.2
     _<=(l:E0)*(1*dist a d):=Fv h3 l.2
     _=(l:E0)*dist a d:=by ring
   have ay:(p:E4)*a5 - (a4:E4)*q=
     (p:E4)*(a5 - q)+((p - a4:E0):E4)*q:=by push_cast;ring
   change ‖(p:E4)*a5 - (a4:E4)*q‖<=(a3:E0)*dist a d;rw[ay]
   calc
    ‖(p:E4)*(a5 - q)+((p - a4:E0):E4)*q‖
     <=‖(p:E4)*(a5 - q)‖+‖((p - a4:E0):E4)*q‖:=Mq _ _
    _=|p| *‖a5 - q‖+ |p - a4| *1:=by rw[HF,HF,I3,I3,Hc,Hc,b1]
    _<=M_exp*((l:E0)*dist a d)+(M_exp+g)*dist a d:=
      OB (Jr aj au (Go _) hM_exp.1) (by linarith)
    _=(a3:E0)*dist a d:=by change _=(M_exp+(g:E0)+M_exp*(l:E0))*dist a d;ring
 let aa:(Fin (Fl E0 (HX K) - 1)->E0)->HX K:=fun t =>
  a1 1
   (fun w=>if hw:w=w₀ then 0 else t ((f w₀).symm (Ol ⟨w,hw⟩)))
   (fun w=>t ((f w₀).symm (QB w)))
 let a6 (e:{w:Fw K // w≠w₀}) (b:Bool) : (Fin (Fl E0 (HX K) - 1)->E0)->HX K:=fun t =>
  a1 (t ((f e.1).symm (Ol ⟨w₀,e.2.symm⟩)))
   (fun w=>if w=w₀ then 0 else if hw:w=e.1 then (if b then 1 else 0)
    else t ((f e.1).symm (Ol ⟨w,hw⟩)))
   (fun w=>t ((f e.1).symm (QB w)))
 have ac:Jh a3 aa (I2.pi fun _=>Icc (0:E0) 1):=by
  refine v
   (fun _=>1)
   (fun t w=>if hw:w=w₀ then 0 else t ((f w₀).symm (Ol ⟨w,hw⟩)))
   (fun t w=>t ((f w₀).symm (QB w))) ?_ ?_ ?_ ?_ ?_
  ·intro _ _;exact⟨IF,MW⟩
  ·intro t ht w _;dsimp only;split_ifs
   ·exact⟨MW,IF⟩
   ·exact ht _ (OV _)
  ·exact(LipschitzWith.const 1).lipschitzOnWith.weaken IF
  ·rw[HH];intro a _ d _;rw[OX,F7,Lw OQ];intro w;split_ifs
   ·simp[OQ]
   ·exact KZ a d _
  ·rw[HH];intro a _ d _;rw[OX,F7,Lw OQ];intro w;exact KZ a d _
 have a9 (e:{w:Fw K // w≠w₀}) (b:Bool) :
   Jh a3 (a6 e b) (I2.pi fun _=>Icc (0:E0) 1):=by
  refine v
   (fun t=>t ((f e.1).symm (Ol ⟨w₀,e.2.symm⟩)))
   (fun t w=>if w=w₀ then 0 else if hw:w=e.1 then (if b then 1 else 0)
    else t ((f e.1).symm (Ol ⟨w,hw⟩)))
   (fun t w=>t ((f e.1).symm (QB w))) ?_ ?_ ?_ ?_ ?_
  ·intro t ht;exact ht _ (OV _)
  ·intro t ht w _;dsimp only;split_ifs
   ·exact⟨MW,IF⟩
   ·exact⟨IF,MW⟩
   ·exact⟨MW,IF⟩
   ·exact ht _ (OV _)
  ·rw[HH];intro a _ d _;rw[OX,F7];exact KZ a d _
  ·rw[HH];intro a _ d _;rw[OX,F7,Lw OQ];intro w;split_ifs <;> simp[OQ,KZ]
  ·rw[HH];intro a _ d _;rw[OX,F7,Lw OQ];intro w;exact KZ a d _
 let γ:Face->(Fin (Fl E0 (HX K) - 1)->E0)->HX K
  | none=>fun _=>0
  | some (Ol ())=>aa
  | some (QB (e,b))=>a6 e b
 refine⟨Face,inferInstance,γ,fun _=>a3,?_,?_⟩
 ·intro m
  rcases m with _ | ⟨⟨⟩ | ⟨e,b⟩⟩
  ·exact LipschitzWith.const 0 |>.lipschitzOnWith |>.weaken (NNReal.zero_le_coe)
  ·exact ac
  ·exact a9 e b
 ·
  intro z hz;have ba:z∈Qo ⁻¹' (W_ K):=Tw K hz.1
  have al:z ∉ Qo ⁻¹'
    (FA '' Xp (RM K)):=
   fun h=>hz.2 (Ti K h)
  obtain⟨c,hc,_,⟨y,hy,rfl⟩,hzy⟩:=ba
  have ar:∀ w:Fw K,∃ θ∈Icc (0:E0) 1,(z.2 ⟨w,JX w⟩)=
    ((c*FA y w:E0):E4)*
     ((KD (2*π*θ):E4)+Kr*JW (2*π*θ)):=by
   intro w;obtain⟨θ,b9,az⟩:=BI (z.2 ⟨w,JX w⟩)
   have b3:‖z.2 ⟨w,JX w⟩‖=c*FA y w:=by
    have h1:=Re hzy w
    have bb:Qo z w=‖z.2 ⟨w,JX w⟩‖:=by rw[normAtAllPlaces_apply,normAtPlace_apply_of_isComplex (JX w)]
    rw[<- bb];exact h1.symm
   rw[b3] at az;exact⟨θ,b9,az⟩
  choose θ ad af using ar
  have b0:y w₀=0:=by have h:=hy w₀ (OV _);dsimp only at h;simp only [w₀] at h;simpa using h
  have n (w:Fw K) (hw:w≠w₀):y w∈Icc (0:E0) 1:=by have h:=hy w (OV _);dsimp only at h;simp only [w₀] at hw;rwa[OC hw] at h
  have aq (c':E0) (y':Fw K->E0) (hc':c'=c) (hy':y'=y) :
    a1 c' y' θ=z:=by
   subst hc';subst hy';ext w
   ·exact(j.false w).elim
   ·exact(af w.1).symm
  by_cases hc0:c=0
  ·refine Lm.mpr ⟨none,fun _=>0,fun _ _=>⟨MW,IF⟩,?_⟩;change(0:HX K)=z;ext w
   ·exact(j.false w).elim
   ·rw[af w.1,hc0,zero_mul,Complex.ofReal_zero,zero_mul];rfl
  ·have ah:0 < c:=T8 hc.1 (SK hc0);let r:Fw K->E0:=fun w=>if w=w₀ then Hi c else y w
   have am:FA r=Qo z:=by
    rw[UI];have h0:r w₀=Hi c:=N6 rfl;rw[h0,Ys ah,<- hzy];congr 2;ext w;by_cases h:w=w₀
    ·simp[r,w₀,h,b0]
    ·simp[r,w₀,h]
   have o:r ∉ Xp (RM K):=fun hint =>
    al ⟨r,hint,am⟩
   rw[Vg,Set.mem_univ_pi] at o
   push Not at o
   obtain⟨s,ab⟩:=o
   by_cases hw10:s=w₀
   ·subst hw10
    have a8:¬ Hi c < 0:=by simpa [r,w₀] using ab
    have av:c=1:=Mp hc.2 (by
     have:=WD.mpr (not_lt.mp a8)
     rwa[Real.exp_zero,Ys ah] at this)
    let t:Fin (Fl E0 (HX K) - 1)->E0:=fun i =>
     match f w₀ i with
     | Ol w=>y w.1
     | QB w=>θ w
    refine Lm.mpr ⟨some (Ol ()),t,?_,?_⟩
    ·intro i _;dsimp only [t]
     cases h:f w₀ i with
     | inl w=>exact n w.1 w.2
     | inr w=>exact ad w
    ·dsimp only [γ,aa]
     have h1:(fun w=>if hw:w=w₀ then (0:E0) else t ((f w₀).symm (Ol ⟨w,hw⟩)))=y:=by
      ext w;split_ifs with hw
      ·subst hw;exact b0.symm
      ·simp[t]
     have h2:(fun w=>t ((f w₀).symm (QB w)))=θ:=by ext w;simp[t]
     rw[h1,h2];exact aq 1 y av.symm rfl
   ·have a8:¬ (0 < y s/\y s < 1):=by
     dsimp only [r] at ab;simp only [w₀] at hw10;simp only [w₀,OC hw10,Set.mem_Ioo] at ab;exact ab
    have ao:y s=0\/y s=1:=by
     have hm:=n s hw10
     rcases not_and_or.mp a8 with h | h
     ·exact Nb (Mp (not_lt.mp h) hm.1)
     ·exact KC (Mp hm.2 (not_lt.mp h))
    let b:Bool:=decide (y s=1)
    have b2:(if b then (1:E0) else 0)=y s:=by
     rcases ao with h | h
     ·simp[b,h]
     ·simp[b,h]
    let e:{w:Fw K // w≠w₀}:=⟨s,hw10⟩
    let t:Fin (Fl E0 (HX K) - 1)->E0:=fun i =>
     match f s i with
     | Ol w=>if w.1=w₀ then c else y w.1
     | QB w=>θ w
    refine Lm.mpr ⟨some (QB (e,b)),t,?_,?_⟩
    ·intro i _;dsimp only [t]
     cases h:f s i with
     | inl w =>
      dsimp only
      by_cases hw0':w.1=w₀
      ·rw[N6 hw0'];exact hc
      ·rw[OC hw0'];exact n w.1 hw0'
     | inr w=>exact ad w
    ·dsimp only [γ,a6]
     have h1:t ((f e.1).symm (Ol ⟨w₀,e.2.symm⟩))=c:=by simp[t,e]
     have h2:(fun w=>if w=w₀ then (0:E0) else if hw:w=e.1 then
       (if b then (1:E0) else 0) else t ((f e.1).symm (Ol ⟨w,hw⟩)))=y:=by
      ext w
      by_cases hw0':w=w₀
      ·rw[N6 hw0',hw0',b0]
      ·rw[OC hw0']
       by_cases a8:w=e.1
       ·rw[VL a8,a8];exact b2
       ·rw[S6 a8];simp[t,e,hw0']
     have h3:(fun w=>t ((f e.1).symm (QB w)))=θ:=by ext w;simp[t,e]
     rw[h1,h2,h3];exact aq c y rfl rfl
end NormLeOneFrontier
section RayClasses
def _a (K:Type*) [Field K] [Fo K] (q:E3):Submonoid (FZ (EZ K)) where
 carrier:={I | F_ I (E7 {(q:EZ K)})}
 one_mem':=isCoprime_one_left
 mul_mem':=fun ha hb=>ha.mul_left hb
lemma _b {K:Type*} [Field K] [Fo K] {q:E3} (h:2<=q)
  (I:_a K q):I.1≠⊥:=by
 intro d
 have c:E7 {(q:EZ K)}=⊤:=by have e:=I.2;rw[d] at e;exact NJ.mp (isCoprime_zero_left.mp e)
 have f:Nw (q:EZ K):=MY.mp c
 have a:Nw (GH E2 (q:EZ K)):=
  isUnit_iff_exists_inv.mpr ⟨GH E2 ((f.unit⁻¹:(EZ K)ˣ):EZ K),by
   rw[<- Ff]
   have b:(q:EZ K)*((f.unit⁻¹:(EZ K)ˣ):EZ K)=1:=by simp
   rw[b,FD]⟩
 rw[H7,H2] at a;have e:(q:E2)^Fl E1 K=1\/(q:E2)^Fl E1 K=-1:=Nd.mp a
 have g:(2:E2)<=(q:E2)^Fl E1 K:=by
  calc
   (2:E2)<=(q:E2):=by omega
   _=(q:E2)^1:=(JT _).symm
   _<=(q:E2)^Fl E1 K:=
    KT (by omega) Module.finrank_pos
 omega
def _E (K:Type*) [Field K] [Fo K] (q n:E3):Con (_a K q) where
 r I J:=∃ α β:EZ K,(q:EZ K)^n ∣ α - 1/\(q:EZ K)^n ∣ β - 1 /\E7 {α}*I.1=E7 {β}*J.1
 iseqv:=
  {refl:=fun I=>⟨1,1,by simp,by simp,rfl⟩
   symm:=fun ⟨α,β,o,p,h⟩=>⟨β,α,p,o,h.symm⟩
   trans:=fun ⟨c,b,g,f,h₁⟩ ⟨a,d,i,e,h₂⟩=>by
    refine⟨a*c,b*d,?_,?_,?_⟩
    ·have :a*c - 1=a*(c - 1)+(a - 1):=by ring
     rw[this];exact M7 (Gp g _) i
    ·have :b*d - 1=b*(d - 1)+(b - 1):=by ring
     rw[this];exact M7 (Gp e _) f
    ·rw[<- FB,F0,h₁,<- F0,Ft (E7 {a}),F0,h₂,<- F0,FB]}
 mul':=fun {l m k j} ⟨c,b,g,f,h₁⟩ ⟨a,d,i,e,h₂⟩=>by
  refine⟨c*a,b*d,?_,?_,?_⟩
  ·have :c*a - 1=c*(a - 1)+(c - 1):=by ring
   rw[this];exact M7 (Gp i _) g
  ·have :b*d - 1=b*(d - 1)+(b - 1):=by ring
   rw[this];exact M7 (Gp e _) f
  ·change E7 {c*a}*(l.1*k.1)=E7 {b*d}*(m.1*j.1);rw[<- FB,<- FB,Mk,h₁,h₂,Mk]
abbrev _f (K:Type*) [Field K] [Fo K] (q n:E3):=(_E K q n).Quotient
lemma _J (K:Type*) [Field K] [Fo K] {q n:E3}
  (hq:2<=q) (_hn:1<=n) :
  Finite (_f K q n) /\
  ∀ I:_a K q,∃ J:_a K q,
   (_E K q n).toQuotient (I*J)=1:=by
 classical
 have a4:E7 {(q:EZ K)^n}≠⊥:=by
  intro h0;have aq:(q:EZ K)^n=0:=Fy.mp h0;have :(q:EZ K)=0:=Mz aq
  exact(by omega:q≠0) (PB.mp this)
 have a7:Finite (EZ K ⧸ E7 {(q:EZ K)^n}):=F5 a4;let :Fintype (EZ K ⧸ E7 {(q:EZ K)^n}):=GT _;let :Fintype (EZ K ⧸ E7 {(q:EZ K)^n})ˣ:=inferInstance;let h:=classNumber K;let x:=Fa (EZ K ⧸ E7 {(q:EZ K)^n})ˣ;have t:0 < h:=classNumber_pos K;have o:0 < x:=Fintype.card_pos
 have p (I:_a K q) :
   ∃ γ:EZ K,(q:EZ K)^n ∣ γ - 1/\(I.1)^(h*x)=E7 {γ}:=by
  have ao:I.1∈(FZ (EZ K))⁰:=Fc (_b hq I);have ae:FC (⟨I.1,ao⟩:(FZ (EZ K))⁰)^h=1:=JG;rw[<- Fn,Gw] at ae;obtain⟨α,am⟩:=ae;have a6:I.1^h=E7 {α}:=am
  have j:F_ (E7 {α}) (E7 {(q:EZ K)^n}):=by have h1:F_ (I.1^h) (E7 {(q:EZ K)}):=I.2.pow_left;rw[a6] at h1;rw[<- F4];exact h1.pow_right
  have z:Nw (Fb (E7 {(q:EZ K)^n}) α):=by
   rw[Iq] at j;obtain⟨a,ha,b,hb,a1⟩:=j;obtain⟨r,rfl⟩:=Fz.mp ha;refine isUnit_iff_exists_inv.mpr ⟨Fb _ r,?_⟩;rw[<- Ff,Ft α r]
   have ai:r*α - 1=-b:=by linear_combination a1
   have s:r*α - 1∈E7 {(q:EZ K)^n}:=by rw[ai];exact OY _ hb
   have:=Fq.mpr s;rwa[Gj,FD,KL] at this
  refine⟨α^x,?_,?_⟩
  ·have a9:z.unit^x=1:=JG
   have aj:Fb (E7 {(q:EZ K)^n}) (α^x)=1:=by
    have:=Fh L8 a9
    simpa [Fn] using this
   have s:α^x - 1∈E7 {(q:EZ K)^n}:=
    Fq.mp (by rw[Gj,aj,FD,K_])
   exact Fz.mp s
  ·rw[FE,a6,F4]
 constructor
 ·
  let e (I:_a K q):G5 (EZ K):=FC ⟨I.1,Fc (_b hq I)⟩
  have a2:∀ c:G5 (EZ K),(∃ I:_a K q,e I=c) ->
    ∃ J:_a K q,e J=c⁻¹:=by
   rintro c ⟨I,rfl⟩;refine⟨I^(h*x - 1),?_⟩;obtain⟨γ,ak,y⟩:=p I
   have h1:e I*e (I^(h*x - 1))=1:=by
    have w:I*I^(h*x - 1)=I^(h*x):=by rw[<- HR,FH (Lh t o)]
    change FC _*FC _=1;rw[<- Ff]
    have a5:(⟨I.1,Fc (_b hq I)⟩:(FZ (EZ K))⁰)*⟨(I^(h*x - 1)).1,Fc (_b hq (I^(h*x - 1)))⟩=
      ⟨E7 {γ},Fc (by
       rw[<- y];exact Gb _ (_b hq I))⟩:=by
     apply Fd;change I.1*(I^(h*x - 1)).1=E7 {γ};rw[IH,<- HR,FH (Lh t o),y]
    rw[a5,Gw];exact⟨γ,rfl⟩
   exact Nx h1
  have l:∀ α:EZ K,F_ (E7 {α}) (E7 {(q:EZ K)^n}) ->
    Nw (Fb (E7 {(q:EZ K)^n}) α):=by
   intro α j;rw[Iq] at j;obtain⟨a,ha,b,hb,a1⟩:=j;obtain⟨r,rfl⟩:=Fz.mp ha;refine isUnit_iff_exists_inv.mpr ⟨Fb _ r,?_⟩;rw[<- Ff,Ft α r]
   have s:r*α - 1∈E7 {(q:EZ K)^n}:=by rw[show r*α - 1=-b by linear_combination a1];exact OY _ hb
   have:=Fq.mpr s;rwa[Gj,FD,KL] at this
  let JOf (c:G5 (EZ K)):_a K q:=if h:∃ I:_a K q,e I=c then (a2 c h).choose else 1
  have m (I:_a K q):MR (I.1*(JOf (e I)).1):=by
   have a8:∃ I':_a K q,e I'=e I:=⟨I,rfl⟩;have hJ:JOf (e I)=(a2 (e I) a8).choose:=VL a8
   have w:e I*e (JOf (e I))=1:=by rw[hJ,(a2 (e I) a8).choose_spec];exact IQ _
   change FC _*FC _=1 at w;rw[<- Ff,Gw] at w;exact w
  let d (I:_a K q):EZ K:=(m I).principal.choose;have i (I:_a K q):E7 {d I}=I.1*(JOf (e I)).1:=(m I).principal.choose_spec.symm
  have g (I:_a K q) :
    F_ (E7 {d I}) (E7 {(q:EZ K)^n}):=by
   rw[i I,<- F4];exact(I.2.mul_left (JOf (e I)).2).pow_right
  let ad:_f K q n ->G5 (EZ K) × (EZ K ⧸ E7 {(q:EZ K)^n})ˣ:=fun C =>
   (e (JY C),(l (d (JY C)) (g (JY C))).unit)
  have a0:F6 ad:=by
   intro u v a5;have h1:e (JY u)=e (JY v):=Fh YN a5;have h2:(l (d (JY u)) (g (JY u))).unit=(l (d (JY v)) (g (JY v))).unit:=Fh Xa a5;let f:=JY u;let k:=JY v;let J:=JOf (e f);have an:JOf (e k)=J:=Fh JOf h1.symm
   have a3:Fb (E7 {(q:EZ K)^n}) (d f)=
     Fb (E7 {(q:EZ K)^n}) (d k):=by
    have af:=Fh L8 h2
    simpa [IsUnit.unit_spec] using af
   have ab:=g f;obtain⟨a,ha,b,hb,a1⟩:=Iq.mp ab;obtain⟨r,rfl⟩:=Fz.mp ha
   have ac:(q:EZ K)^n ∣ r*d f - 1:=by
    have s:r*d f - 1∈E7 {(q:EZ K)^n}:=by rw[show r*d f - 1=-b by linear_combination a1];exact OY _ hb
    exact Fz.mp s
   have ap:(q:EZ K)^n ∣ r*d k - 1:=by
    have aa:Fb (E7 {(q:EZ K)^n}) (r*d k - r*d f)=0:=by rw[Gj,Ff,Ff,a3,K_]
    have hd:(q:EZ K)^n ∣ r*d k - r*d f:=Fz.mp (Fq.mp aa)
    have ag:r*d k - 1=(r*d k - r*d f)+(r*d f - 1):=by ring
    rw[ag];exact M7 hd ac
   have ah:(_E K q n).r f k:=by refine⟨r*d k,r*d f,ap,ac,?_⟩;rw[<- FB,<- FB,F0,F0];congr 1;have al:J.1≠⊥:=_b hq J;apply Gy al;rw[F0,F0,<- i f,Ft (E7 {d f}),<- an,<- i k]
   rw[<- Tj u,<- Tj v];exact TP ah
  exact IZ ad a0
 ·intro I;obtain⟨γ,ak,y⟩:=p I;refine⟨I^(h*x - 1),?_⟩;apply TP
  refine⟨1,γ,by simp,ak,?_⟩
  rw[OZ,IH,Rw,Jk,<- HR,FH (Lh t o),y,N_,XJ,UJ]
set_option maxHeartbeats 800000 in
lemma BY (K:Type*) [Field K] [Fo K] [IY K]
  {q n:E3} (hq:2<=q) (hn:1<=n) :
  ∃ κ:E0,0 < κ/\∀ C:_f K q n,∃ B:E0,∀ X:E0,1<=X ->
   |((GQ {I:_a K q // (_E K q n).toQuotient I=C /\
     (E6 I.1:E0)<=X}:E0) - κ*X)|<=
    B*X^(1 - (Fl E1 K:E0)⁻¹):=by
 classical
 have aq:E7 {(q:EZ K)^n}≠⊥:=by
  intro h0;have :(q:EZ K)=0:=Mz (Fy.mp h0)
  exact(by omega:q≠0) (PB.mp this)
 have bt:Finite (EZ K ⧸ E7 {(q:EZ K)^n}):=F5 aq;let :Fintype (EZ K ⧸ E7 {(q:EZ K)^n}):=GT _;let mkQ:=Fb (E7 {(q:EZ K)^n});let H:HK (EZ K ⧸ E7 {(q:EZ K)^n}):=FN.filter fun r=>∃ u:(EZ K)ˣ,mkQ (u:EZ K)=r;have cn:0 < H.card:=WE.mpr ⟨1,F1.mpr ⟨Fx _,1,FD _⟩⟩;let d:=Fl E1 K;have ap:0 < d:=Module.finrank_pos;have az:Fl E0 (HX K)=d:=AG K;let l:=(volume (PP K)).toReal;let a8:=(volume (I9 (latticeBasis K))).toReal
 have bk:0 < l:=by
  apply QQ
  ·rw[volume_normLeOne];have cc:Ll (regulator K)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (regulator_pos K);have cq:(NNReal.pi:EX)≠0:=ENNReal.coe_ne_zero.mpr NNReal.pi_ne_zero;exact GV (GV (Gb _ Ub) (Gb _ cq)) cc
  ·exact(UF K).measure_lt_top.ne
 have ab:0 < a8:=
  QQ (M_ _)
   (OT _).measure_lt_top.ne
 let κ:E0:=(H.card:E0)*l / ((torsionOrder K:E0)*((q:E0)^n)^d*a8)
 have b8:0 < κ:=by
  have cp:0 < (torsionOrder K:E0):=HI.mpr (torsionOrder_pos K)
  have cm:(0:E0) < (q:E0):=by positivity
  positivity
 obtain⟨M,cr,γ,L,b3,bf⟩:=Ar K;refine⟨κ,b8,fun C=>?_⟩;let b7:_a K q:=JY C;obtain⟨J,a7⟩:=(_J K hq hn).2 b7;have aw:J.1∈(FZ (EZ K))⁰:=Fc (_b hq J);have i:(0:E0) < (E6 J.1:E0):=HI.mpr (N1 ⟨J.1,aw⟩)
 have c7 (h:EZ K ⧸ E7 {(q:EZ K)^n}) :
   ∃ v:EZ K,v∈J.1/\mkQ v=h:=by
  obtain⟨r,rfl⟩:=IM h
  have ar:F_ J.1 (E7 {(q:EZ K)^n}):=by rw[<- F4];exact J.2.pow_right
  rw[Iq] at ar;obtain⟨a,ha,b,hb,bg⟩:=ar;refine⟨a*r,K3 r J.1 ha,?_⟩
  have ce:a*r - r=-(b*r):=by linear_combination r*bg
  have b4:a*r - r∈E7 {(q:EZ K)^n}:=by rw[ce];exact OY _ (K3 r _ hb)
  have h0:=Fq.mpr b4;rwa[Gj,KL] at h0
 choose vOf hv_mem hv_mk using c7;let c:(FZ (EZ K))⁰:=⟨E7 {(q:EZ K)^n}*J.1,mul_mem (Fc aq) aw⟩;let j:(Ts (EZ K)⁰ K)ˣ:=Y6 K c;let g:=fractionalIdealLatticeBasis K j
 have bl:(volume (I9 g)).toReal=
   ((q:E0)^n)^d*(E6 J.1:E0)*a8:=by
  rw[volume_fundamentalDomain_fractionalIdealLatticeBasis,QR];congr 1
  rw[OG,Vm,Pv (by positivity)]
  change((E6 (E7 {(q:EZ K)^n}*J.1):E3):E0)=_;rw[Ff,GW,Fn,H7,H2,HU,HU,Ja];push_cast;rw[Hu]
 have ai (h:EZ K ⧸ E7 {(q:EZ K)^n}):=
  AZ g (Hb K (vOf h:EZ K))
   (measurableSet_normLeOne K) (UF K) γ L b3 bf
 choose Ch hCh using ai;let ak:E0:=(∑ h∈H,max (Ch h) 0)*(E6 J.1:E0)^(1 - (d:E0)⁻¹) / (torsionOrder K:E0);refine⟨ak,fun X hX=>?_⟩
 have bd:0 < X:=by linarith
 have bm:1<=X*(E6 J.1:E0):=by have h1:(1:E0)<=(E6 J.1:E0):=Nat.one_le_cast.mpr (N1 ⟨J.1,aw⟩);nlinarith
 let R:E0:=(X*(E6 J.1:E0))^((d:E0)⁻¹)
 have bb:1<=R:=Real.one_le_rpow bm (by positivity)
 have a2:R^d=X*(E6 J.1:E0):=by rw[<- LK,<- PQ (by positivity),Ji (Hw.mpr ap.ne'),RN]
 have ag:R^(d - 1)=(X*(E6 J.1:E0))^(1 - (d:E0)⁻¹):=by
  rw[<- LK,<- PQ (by positivity),Ms ap,Hv]
  congr 1;field_simp
 have ay : GQ {I:_a K q // (_E K q n).toQuotient I=C/\(E6 I.1:E0)<=X}*torsionOrder K=
   ∑ h∈H,GQ {x:(Ip E2 (KP g)).toAddSubgroup //
    Hb K (vOf h:EZ K)+x.1∈R•PP K}:=by
  have au:(_E K q n).toQuotient b7=C:=Tj C
  have a5 (I:_a K q) : (_E K q n).toQuotient I=C↔
    ∃ α:EZ K,(q:EZ K)^n ∣ α - 1/\I.1*J.1=E7 {α}:=by
   constructor
   ·intro bv
    have h1:(_E K q n).toQuotient (I*J)=1:=by rw[PT,bv,<- au,<- PT];exact a7
    obtain⟨α,β,a3,bu,be⟩:=Quotient.exact h1;rw[OZ,Rw,F8] at be
    have a9:MR (I.1*J.1):=by
     have c9:MR (I.1*J.1)↔FC (⟨I.1*J.1,mul_mem (Fc (_b hq I)) aw⟩:(FZ (EZ K))⁰)=1:=(Gw _).symm;rw[c9]
     have ch:α≠0:=by
      intro h0;subst h0;simp only [Rf,Up] at a3
      have br:(q:EZ K) ∣ 1:=(Gl (q:EZ K) (by omega)).trans a3
      have b6:E7 {(q:EZ K)}=⊤:=MY.mpr (M8 br);exact _b hq ⟨⊥,isCoprime_zero_left.mpr (NJ.mpr b6)⟩ rfl
     have cb:β≠0:=by
      intro h0;subst h0;simp only [Rf,Up] at bu
      have br:(q:EZ K) ∣ 1:=(Gl (q:EZ K) (by omega)).trans bu
      have b6:E7 {(q:EZ K)}=⊤:=MY.mpr (M8 br);exact _b hq ⟨⊥,isCoprime_zero_left.mpr (NJ.mpr b6)⟩ rfl
     let cg:(FZ (EZ K))⁰:=⟨E7 {α},Fc (mt Fy.mp ch)⟩;let cj:(FZ (EZ K))⁰:=⟨E7 {β},Fc (mt Fy.mp cb)⟩;let co:(FZ (EZ K))⁰:=⟨I.1*J.1,mul_mem (Fc (_b hq I)) aw⟩;have bq:FC cg=1:=(Gw _).mpr ⟨α,rfl⟩;have bx:FC cj=1:=(Gw _).mpr ⟨β,rfl⟩;have ac:FC (cg*co)=FC cj:=Fh FC (Fd be);rw[Ff,bq,F7,bx] at ac;exact ac
    obtain⟨γ,cl⟩:=a9;rw[cl,FB] at be;obtain⟨u,hu⟩:=H8.mp be;refine⟨γ*(u:EZ K),?_,?_⟩
    ·have bc:mkQ α=1:=by
      have:=Fq.mpr (Fz.mpr a3);rwa[Gj,FD,KL] at this
     have bh:mkQ β=1:=by have:=Fq.mpr (Fz.mpr bu);rwa[Gj,FD,KL] at this
     have an:=Fh mkQ hu;rw[Ff,Ff,bc,F7,bh] at an
     exact Fz.mp (Fq.mp
      (by rw[Gj,Ff,an,FD,K_]))
    ·rw[cl,Oa u.isUnit]
   ·rintro⟨α,a3,hIJ⟩
    have h1:(_E K q n).toQuotient (I*J)=1:=by
     apply TP
     refine⟨1,α,by simp,a3,?_⟩
     rw[OZ,Rw,hIJ,N_,XJ,F8]
    have h2:(_E K q n).toQuotient I*(_E K q n).toQuotient J=
      (_E K q n).toQuotient b7*(_E K q n).toQuotient J:=by
     rw[<- PT,<- PT,h1,a7]
    obtain⟨J',ci⟩:=(_J K hq hn).2 J;have h3:=Fh (·*(_E K q n).toQuotient J') h2;rw[F0,F0,<- PT,ci,F8,F8] at h3;exact h3.trans au
  let af (A:FZ (EZ K)):Prop:=J.1 ∣ A/\(E6 A:E0)<=X*(E6 J.1:E0) /\∃ α:EZ K,(q:EZ K)^n ∣ α - 1/\A=E7 {α}
  have c2:GQ {I:_a K q // (_E K q n).toQuotient I=C/\(E6 I.1:E0)<=X}=
    GQ {A:(FZ (EZ K))⁰ // af A.1}:=by
   refine L9
    {toFun:=fun ⟨I,bv,hInorm⟩ =>
      ⟨⟨I.1*J.1,mul_mem (Fc (_b hq I)) aw⟩,⟨I.1,Ft _ _⟩,
       by rw[Ff,JZ];exact FY hInorm i.le,
       (a5 I).mp bv⟩
     invFun:=fun ⟨A,hA⟩ =>
      let av:=hA.1;let ba:=hA.2.1;let α:=hA.2.2.choose;have a3:(q:EZ K)^n ∣ α - 1:=hA.2.2.choose_spec.1;have ao:A.1=E7 {α}:=hA.2.2.choose_spec.2;let a6:FZ (EZ K):=av.choose;have c4:A.1=J.1*a6:=av.choose_spec
      have ad:F_ (E7 {α}) (E7 {(q:EZ K)}):=by
       have h1:(q:EZ K) ∣ α - 1:=(Gl (q:EZ K) (by omega)).trans a3
       obtain⟨t,ht⟩:=h1;rw[Iq]
       exact⟨α,HS rfl,-(q:EZ K)*t,
        Fz.mpr ⟨-t,by ring⟩,by linear_combination ht⟩
      have am:F_ a6 (E7 {(q:EZ K)}):=by rw[<- ao,c4] at ad;exact ad.of_mul_left_right
      ⟨⟨a6,am⟩,
       (a5 ⟨a6,am⟩).mpr ⟨α,a3,by rw[Ft,<- c4,ao]⟩,
       by
        have cf:(E6 a6:E0)*(E6 J.1:E0)<=X*(E6 J.1:E0):=by rw[<- JZ,<- Ff,Ft a6,<- c4];exact ba
        exact le_of_mul_le_mul_right cf i⟩
     left_inv:=fun ⟨I,_,_⟩=>by
      apply Fd;apply Fd;dsimp only;have aj:=(⟨I.1,Ft I.1 J.1⟩:J.1 ∣ I.1*J.1).choose_spec
      exact Gx (_b hq J) (by rw[<- aj,Ft])
     right_inv:=fun ⟨A,hA⟩=>by
      apply Fd;apply Fd;change hA.1.choose *J.1=A.1
      rw[Ft,<- hA.1.choose_spec]}
  have bp:GQ {A:(FZ (EZ K))⁰ // af A.1}*torsionOrder K=
    GQ {a:HV K // (Fr a:EZ K)∈J.1 /\J8 (a:HX K)<=X*(E6 J.1:E0) /\
     mkQ (Fr a:EZ K)∈H}:=by
   rw[torsionOrder,<- Nat.card_prod];refine L9 ?_
   refine
    {toFun:=fun ⟨⟨A,hA⟩,ζ⟩ =>
      let a9:MR A.1:=let ⟨α,_,a3⟩:=hA.2.2;⟨α,a3⟩;let a:HV K:=(Ki K).symm (⟨A,a9⟩,ζ)
      have o:E7 {(Fr a:EZ K)}=A.1:=by
       have h1:=MB a
       simpa [a] using h1.symm
      ⟨a,
       Ob.mp (by rw[o];exact hA.1),
       by
        rw[<- MZ]
        have a1:(OH a:E3)=E6 A.1:=by rw[<- o,GW];rfl
        rw[a1];exact hA.2.1,
       by
        obtain⟨α,a3,ao⟩:=hA.2.2;rw[ao] at o;obtain⟨u,hu⟩:=H8.mp o.symm;refine F1.mpr ⟨Fx _,u,?_⟩
        have bz:mkQ α=1:=by have:=Fq.mpr (Fz.mpr a3);rwa[Gj,FD,KL] at this
        rw[<- hu,Ff,bz,F7]⟩
     invFun:=fun ⟨a,haJ,haNorm,haH⟩ =>
      let p:=Ki K a;have a4:(p.1.1:FZ (EZ K))=E7 {(Fr a:EZ K)}:=MB a
      ⟨⟨p.1.1,
       by rw[a4,Ob];exact haJ,
       by
        rw[a4,GW];have a1:(GH E2 (Fr a:EZ K)).natAbs=OH a:=rfl
        rw[a1,MZ];exact haNorm,
       by
        obtain⟨u,hu⟩:=(F1.mp haH).2;let β:EZ K:=(Fr a:EZ K)*((u⁻¹:(EZ K)ˣ):EZ K);refine⟨β,?_,?_⟩
        ·have c1:mkQ β=1:=by
          dsimp only [β];rw[Ff,<- hu,<- Ff,<- GB,IQ,JV,FD]
         exact Fz.mp (Fq.mp
          (by rw[Gj,c1,FD,K_]))
        ·rw[a4,Oa u⁻¹.isUnit]⟩,p.2⟩
     left_inv:=fun ⟨⟨A,hA⟩,ζ⟩=>by
      apply O0
      ·apply Fd;dsimp only;simp
      ·dsimp only;simp
     right_inv:=fun ⟨a,_,_,_⟩=>by
      apply Fd;dsimp only;simp}
  have k (z:HX K) :
    z∈R•PP K↔
     z∈fundamentalCone K/\J8 z<=X*(E6 J.1:E0):=by
   have s:0 < R:=by linarith
   constructor
   ·rintro⟨w,hw,rfl⟩;rw[X9] at hw;refine⟨(O1 s.ne').mpr hw.1,?_⟩;rw[RO,I1 s,a2]
    exact(Fv hw.2 (by positivity)).trans (by linarith)
   ·rintro⟨hfc,hnorm⟩;refine⟨R⁻¹•z,?_,smul_inv_smul₀ s.ne' z⟩;rw[X9];refine⟨(O1 (Uc s.ne')).mpr hfc,?_⟩;rw[RO,I1 (inv_pos.mpr s),Oo,a2]
    exact(inv_mul_le_iff₀ (by positivity)).mpr (by linarith)
  have e (x:(Ip E2 (KP g)).toAddSubgroup) :
    ∃ δ:EZ K,δ∈c.1/\Hb K (δ:EZ K)=x.1:=by
   have bs:x.1∈Hb K '' (j:Set K):=(N7 K j).mp x.2;obtain⟨y,b9,bo⟩:=bs
   have ae:y∈(c.1:Ts (EZ K)⁰ K):=by simpa [j,OG] using b9
   rw[Qi] at ae;obtain⟨δ,a0,rfl⟩:=ae;exact⟨δ,a0,bo⟩
  have ah (h:EZ K ⧸ E7 {(q:EZ K)^n}) (α:EZ K) (haJ:α∈J.1) (haMod:mkQ α=h) :
    Hb K (α - vOf h:EZ K)∈(Ip E2 (KP g)).toAddSubgroup:=by
   have al:α - vOf h∈c.1:=by
    have cd:(q:EZ K)^n ∣ α - vOf h:=
     Fz.mp (Fq.mp
      (by rw[Gj,haMod,hv_mk h,K_]))
    have bi:α - vOf h∈J.1:=J.1.sub_mem haJ (hv_mem h);have c5:F_ J.1 (E7 {(q:EZ K)}):=J.2
    have ar:F_ (E7 {(q:EZ K)^n}) J.1:=by rw[<- F4];exact c5.symm.pow_left
    have ca:E7 {(q:EZ K)^n}*J.1=E7 {(q:EZ K)^n} ⊓ J.1:=Ideal.mul_eq_inf_of_isCoprime ar;rw[show c.1=E7 {(q:EZ K)^n}*J.1 from rfl,ca];exact⟨Fz.mpr cd,bi⟩
   rw[WU,N7];refine⟨algebraMap (EZ K) K (α - vOf h),?_,rfl⟩
   have b4:algebraMap (EZ K) K (α - vOf h)∈(c.1:Ts (EZ K)⁰ K):=by rw[Qi];exact⟨α - vOf h,al,rfl⟩
   simpa [j,OG] using b4
  have bj (h:EZ K ⧸ E7 {(q:EZ K)^n}) : GQ {a:HV K // (Fr a:EZ K)∈J.1 /\J8 (a:HX K)<=X*(E6 J.1:E0) /\mkQ (Fr a:EZ K)=h}=
    GQ {x:(Ip E2 (KP g)).toAddSubgroup //
     Hb K (vOf h:EZ K)+x.1∈R•PP K}:=by
   refine L9
    {toFun:=fun ⟨a,haJ,haNorm,haMod⟩ =>
      let α:EZ K:=Fr a
      ⟨⟨Hb K (α - vOf h:EZ K),ah h α haJ haMod⟩,by
       rw[<- IT,show ((vOf h:EZ K):K)+((α - vOf h:EZ K):K)=(α:K) by push_cast;ring]
       rw[KV,k]
       exact⟨a.2.1,haNorm⟩⟩
     invFun:=fun ⟨x,hx⟩ =>
      let δ:EZ K:=(e x).choose;have a0:δ∈E7 {(q:EZ K)^n}*J.1:=(e x).choose_spec.1;have b2:Hb K (δ:EZ K)=x.1:=(e x).choose_spec.2;let α:EZ K:=vOf h+δ
      have aa:Hb K (α:EZ K)=Hb K (vOf h:EZ K)+x.1:=by rw[<- b2,<- IT];rfl
      have b5:Hb K (α:EZ K)∈HV K:=by rw[V2];exact⟨(k _).mp (aa ▸ hx) |>.1,α,rfl⟩
      ⟨⟨Hb K (α:EZ K),b5⟩,
       by
        rw[IN]
        exact J.1.add_mem (hv_mem h) (UY a0),
       by
        have h1:Hb K (α:EZ K)∈R•PP K:=by rwa[aa]
        exact((k _).mp h1).2,
       by
        rw[IN,IT,hv_mk h];have c8:mkQ δ=0:=Fq.mpr (Ideal.mul_le_left a0)
        rw[c8,Rg]⟩
     left_inv:=fun ⟨a,haJ,_,haMod⟩=>by
      apply Fd;apply Fd;dsimp only;have b1 (u w:EZ K) : Hb K ((u+w:EZ K):K)=Hb K (u:EZ K)+Hb K (w:EZ K):=IT (Hb K) (u:K) (w:K)
      have aj:=(e ⟨Hb K
       (((Fr a:EZ K) - vOf h:EZ K):K),
       ah h (Fr a:EZ K) haJ haMod⟩).choose_spec.2
      rw[b1,aj,<- IT,
       show ((vOf h:EZ K):K)+(((Fr a:EZ K) - vOf h:EZ K):K)=
        ((Fr a:EZ K):K) by push_cast;ring,
       KV]
     right_inv:=fun ⟨x,_⟩=>by
      apply Fd;apply Fd;dsimp only;rw[IN,add_sub_cancel_left]
      exact(e x).choose_spec.2}
  rw[c2,bp];let c6:={a:HV K // (Fr a:EZ K)∈J.1 /\J8 (a:HX K)<=X*(E6 J.1:E0) /\mkQ (Fr a:EZ K)∈H}
  have c3 (h:EZ K ⧸ E7 {(q:EZ K)^n}) :
    Finite {a:HV K // (Fr a:EZ K)∈J.1 /\J8 (a:HX K)<=X*(E6 J.1:E0) /\
     mkQ (Fr a:EZ K)=h}:=by
   have :Finite {I:(FZ (EZ K))⁰ // E6 I.1<=⌊X*(E6 J.1:E0)⌋₊}:=Op _
   let f:{a:HV K // (Fr a:EZ K)∈J.1 /\J8 (a:HX K)<=X*(E6 J.1:E0) /\mkQ (Fr a:EZ K)=h} ->
     {I:(FZ (EZ K))⁰ // E6 I.1<=⌊X*(E6 J.1:E0)⌋₊} × torsion K:=
    fun x=>(⟨⟨E7 {(Fr x.1:EZ K)},
      Fc (mt Fy.mp
       (HZ (Fr x.1).2))⟩,
     by
      rw[GW];change OH x.1<=⌊X*(E6 J.1:E0)⌋₊
      refine(Nat.le_floor_iff (by positivity)).mpr ?_
      rw[MZ]
      exact x.2.2.1⟩,
     (Ki K x.1).2)
   refine IZ f (fun a b bg=>?_);apply Fd;apply(Ki K).injective;refine O0 (Fd ?_) (Fh (fun z=>z.2) bg);exact Fh (fun z=>z.1.1) bg
  have bw:c6 ≃ Σ h:H,{a:HV K // (Fr a:EZ K)∈J.1 /\J8 (a:HX K)<=X*(E6 J.1:E0) /\mkQ (Fr a:EZ K)=h.1}:=
   {toFun:=fun ⟨a,ha1,ha2,ha3⟩=>⟨⟨mkQ (Fr a:EZ K),ha3⟩,⟨a,ha1,ha2,rfl⟩⟩
    invFun:=fun ⟨h,a,ha1,ha2,ha3⟩=>⟨a,ha1,ha2,ha3 ▸ h.2⟩
    left_inv:=fun ⟨_,_,_,_⟩=>rfl
    right_inv:=fun ⟨⟨_,_⟩,_,_,_,rfl⟩=>rfl}
  rw[L9 bw,Nat.card_sigma];simp_rw[bj];exact Qt H (fun h=>GQ {x:(Ip E2 (KP g)).toAddSubgroup // Hb K (vOf h:EZ K)+x.1∈R•PP K})
 have ax:(H.card:E0)*(l / (volume (I9 g)).toReal*R^d) /
   (torsionOrder K:E0)=κ*X:=by
  rw[bl,a2];have ct:(E6 J.1:E0)≠0:=i.ne';have cs:a8≠0:=ab.ne'
  have cv:((q:E0)^n)^d≠0:=by positivity
  have cu:(torsionOrder K:E0)≠0:=Hw.mpr (torsionOrder_ne_zero K);dsimp only [κ];field_simp
 have b0 :
   |((GQ {I:_a K q // (_E K q n).toQuotient I=C /\
     (E6 I.1:E0)<=X}:E0)*(torsionOrder K:E0)) -
    (H.card:E0)*(l / (volume (I9 g)).toReal*R^d)|<=
   (∑ h∈H,max (Ch h) 0)*R^(d - 1):=by
  have c0:((GQ {I:_a K q // (_E K q n).toQuotient I=C /\(E6 I.1:E0)<=X}:E0)*(torsionOrder K:E0))=
    ∑ h∈H,(GQ {x:(Ip E2 (KP g)).toAddSubgroup //
     Hb K (vOf h:EZ K)+x.1∈R•PP K}:E0):=by
   exact_mod_cast ay
  rw[c0,<- GJ,<- G1,<- GX,H6];refine(Rq _ _).trans (H5 fun h _=>?_);have hh:=hCh h R bb;rw[az] at hh
  exact hh.trans (FY (LV _ _) (by positivity))
 have m:(0:E0) < (torsionOrder K:E0):=HI.mpr (torsionOrder_pos K);have bn:=Iy b0 m.le
 have ck:|((GQ {I:_a K q // (_E K q n).toQuotient I=C /\(E6 I.1:E0)<=X}:E0)*(torsionOrder K:E0)) - (H.card:E0)*(l / (volume (I9 g)).toReal*R^d)| / (torsionOrder K:E0)=
   |((GQ {I:_a K q // (_E K q n).toQuotient I=C /\
    (E6 I.1:E0)<=X}:E0) - κ*X)|:=by
  calc
   _=|((GQ {I:_a K q // (_E K q n).toQuotient I=C /\(E6 I.1:E0)<=X}:E0)*(torsionOrder K:E0)) - (H.card:E0)*(l / (volume (I9 g)).toReal*R^d)| /
    |(torsionOrder K:E0)|:=by rw[I1 m]
   _=_:=by rw[<- VJ,W2,TG _ m.ne',ax]
 rw[ck,ag,Real.mul_rpow bd.le i.le] at bn
 calc
  _<=(∑ h∈H,max (Ch h) 0)*(X^(1 - (d:E0)⁻¹)*(E6 J.1:E0)^(1 - (d:E0)⁻¹)) / (torsionOrder K:E0):=bn
  _=ak*X^(1 - (d:E0)⁻¹):=by dsimp only [ak];ring
end RayClasses
end
section
open NumberField Filter Topology MeasureTheory Set Complex
open scoped Real BigOperators nonZeroDivisors Classical
section FiniteAbelianDual
lemma Bu (Q:Type*) [CommGroup Q] [Fintype Q]
  (a1:Odd (Fa Q)) :
  ∃ (D:Type) (_:Fintype D) (_:AddCommGroup D) (χ:D->(Q →* E4)),Fa D=Fa Q /\(∀ g,χ 0 g=1) /\(∀ c g,‖χ c g‖=1) /\(∀ c g,χ (-c) g=star (χ c g)) /\(∀ c:D,c≠0->-c≠c) /\(∀ c:D,∑ g:Q,χ c g=if c=0 then (Fa Q:E4) else 0) /\
   (∀ g:Q,∑ c:D,χ c g=if g=1 then (Fa Q:E4) else 0):=by
 obtain⟨v,ab,m,hm,⟨e⟩⟩:=CommGroup.equiv_prod_multiplicative_zmod_of_finite Q;let :Fintype v:=ab
 have (i:v):FQ (m i):=⟨by have:=hm i;omega⟩
 let D:=(i:v)->Fi (m i)
 have r:Fa D=Fa Q:=by rw[G9 e.toEquiv];simp[D,Qj]
 have a2 (i:v):Odd (m i):=a1.of_dvd_nat <| by
  rw[<- r,Qj,<- Lj (m i)];exact SM _ (Fx i)
 let d (i:v) (a:Fi (m i)):E4:=exp (2*π*I*((a.val:E0) / m i))
 have n (i:v) (a b:Fi (m i)):d i (a+b)=d i a*d i b:=by
  dsimp only [d];rw[<- exp_add];let k:E3:=(a.val+b.val) / m i
  have a9:((a+b).val:E4)+m i*k=a.val+b.val:=by exact_mod_cast (by rw[QC,Mj];exact JE (a.val+b.val) (m i))
  have a5:2*π*I*(((a+b).val:E0) / m i) -
    (2*π*I*((a.val:E0) / m i)+2*π*I*((b.val:E0) / m i))=((-k:E2):E4)*(2*π*I):=by
   have a6:(m i:E4)≠0:=Hw.mpr (NeZero.ne _)
   have a8:((a+b).val:E4) - a.val - b.val=m i*(-k:E4):=by linear_combination a9
   calc
    _=2*π*I*((((a+b).val:E4) - a.val - b.val) / m i):=by push_cast;ring
    _=_:=by rw[a8,P_ _ a6];push_cast;ring
  rw[eq_add_of_sub_eq a5,exp_add,exp_int_mul_two_pi_mul_I,F7]
 have f (i:v):d i 0=1:=by simp[d]
 have o (i:v) (a:Fi (m i)):‖d i a‖=1:=by
  rw[show d i a=exp (((2*π*((a.val:E0) / m i):E0):E4)*I) by dsimp only [d];congr 1;push_cast;ring]
  exact norm_exp_ofReal_mul_I _
 have t (i:v) (a:Fi (m i)):d i (-a)=star (d i a):=
  Gy (exp_ne_zero _) <| by
   rw[<- n,Xr,f,Qk,Ft,mul_conj,normSq_eq_norm_sq,o];norm_num
 have q (i:v) {a:Fi (m i)} (ha:a≠0):d i a≠1:=by
  intro h;obtain⟨k,hk⟩:=exp_eq_one_iff.mp h;have a7:(2*π*I:E4)≠0:=GV (GV Ub (ofReal_ne_zero.mpr WF)) I_ne_zero
  have a4:(a.val:E0) / m i=k:=by
   exact_mod_cast Gx a7 (show (2*π*I)*(((a.val:E0) / m i:E0):E4)=
    (2*π*I)*((k:E0):E4) by push_cast;linear_combination hk)
  have hv:0 < a.val:=GF fun h0=>ha (by rw[<- Gv a,h0,RP])
  have :(0:E2) < k/\k < 1:=
   ⟨by exact_mod_cast a4 ▸ div_pos (HI.mpr hv) (HI.mpr (NeZero.pos _)),
       by exact_mod_cast a4 ▸ (div_lt_one (HI.mpr (NeZero.pos _))).mpr (Nat.cast_lt.mpr a.val_lt)⟩
  omega
 let χ (c:D):Q →* E4:=
  {toFun:=fun g=>∏ i:v,d i (c i*PU (e g i))
   map_one':=by simp[f]
   map_mul':=fun _ _=>by simp only [Ff,Pi.mul_apply,toAdd_mul,LW,n,FI]}
 have w (x a0:D) (g:Q):χ (x+a0) g=χ x g*χ a0 g:=by change(∏ i:v,d i ((x i+a0 i)*_))=_;simp only [S7,n,FI];rfl
 have a3 (g:Q):χ 0 g=1:=Mt fun i _=>by change d i (0*_)=1;rw[zero_mul,f]
 refine⟨D,inferInstance,inferInstance,χ,r,a3,?_,?_,?_,?_,?_⟩
 ·intro c g;change ‖∏ i,d i _‖=1;rw[Wg];exact Mt fun i _=>o i _
 ·intro c g;change(∏ i:v,d i ((-c i)*_))=star (∏ i,_)
  rw[Qk,G4];exact Fu rfl fun i _=>by rw[YF,t,Qk]
 ·intro c hc aa;apply hc;ext i
  exact((Hf 2 (m i)).mpr (Nat.coprime_two_left.mpr (a2 i))).mul_right_eq_zero.mp <| by
   rw[TQ,two_mul,<- S8];exact Re aa i
 ·intro c;split_ifs with hc
  ·subst hc;simp[a3]
  ·obtain⟨l,u⟩:∃ i:v,c i≠0:=by by_contra h;push Not at h;exact hc (funext h)
   let s:Q:=e.symm fun i=>if i=l then TR (1:Fi (m i)) else 1
   have z:χ c s≠1:=by
    have y:χ c s=d l (c l):=by
     change ∏ i,d i (c i*PU (e (e.symm _) i))=_
     rw[e.apply_symm_apply,Lz l (fun j _ hj=>by simp[hj,f])
      (fun h=>(h (Fx _)).elim)];simp
    exact y.symm ▸ q l u
   exact Gx (sub_ne_zero.mpr z) <| by
    linear_combination (by rw[GR];exact H9 (Kz s) _ _ fun g=>(Ff (χ c) s g).symm : χ c s*∑ g:Q,χ c g=∑ g:Q,χ c g)
 ·intro g;split_ifs with hg
  ·subst hg;simp[r]
  ·obtain⟨l,u⟩:∃ i:v,e g i≠1:=by
    by_contra h;push Not at h;exact hg (e.injective (funext fun i=>by rw[FD];exact h i))
   let p:D:=fun i=>if h:i=l then h ▸ (1:Fi (m l)) else 0
   have z:χ p g≠1:=by
    have y:χ p g=d l (PU (e g l)):=by
     change ∏ i,d i (p i*_)=_
     rw[Lz l (fun j _ hj=>by simp[p,hj,f])
      (fun h=>(h (Fx _)).elim)];simp[p]
    exact y.symm ▸ q l fun h0=>u (by simpa using Fh TR h0)
   exact Gx (sub_ne_zero.mpr z) <| by
    linear_combination (by rw[GR];exact H9 (Equiv.addLeft p) _ _ fun c=>(w p c g).symm : χ p g*∑ c:D,χ c g=∑ c:D,χ c g)
end FiniteAbelianDual
section AnalyticHelpers
lemma BT {α:Type*} [Mr α] (S:HK α)
  (f:α->E3->E4) (l:∀ a∈S,HY (fun m=>‖f a m‖)) :
  HY (fun e:S->E3=>‖∏ a:S,f a.1 (e a)‖) /\
  ∏ a∈S,(∑' m:E3,f a m)=∑' e:S->E3,∏ a:S,f a.1 (e a):=by
 induction S using GS with
 | empty =>
  have :Unique ((∅:HK α)->E3):=⟨⟨fun x=>(Us _ x.2).elim⟩,fun _=>funext fun x=>(Us _ x.2).elim⟩
  exact⟨IR (O2 _),by rw[O3,Pj];simp⟩
 | @insert a S ha ih =>
  have k:=l a (II _ _);obtain⟨c,j⟩:=ih fun b hb=>l b (IU hb)
  let i:(E3 × (S->E3)) ≃ (↑(insert a S)->E3):=
   {toFun:=fun p x=>if h:x.1=a then p.1 else p.2 ⟨x.1,(O4.mp x.2).resolve_left h⟩
    invFun:=fun e=>(e ⟨a,II _ _⟩,fun y=>e ⟨y.1,IU y.2⟩)
    left_inv:=fun ⟨m,g⟩=>O0 (by simp) (funext fun y=>by simp[show y.1≠a from fun h=>ha (h ▸ y.2)])
    right_inv:=fun e=>funext fun x=>by
     dsimp only;split_ifs with h
     ·congr 1;exact Fd h.symm
     ·rfl}
  have d (p:E3 × (S->E3)):∏ x:↑(insert a S),f x.1 (i p x)=f a p.1*∏ y:S,f y.1 (p.2 y):=by
   rw[<- In FN _ (Fx (⟨a,II _ _⟩:↑(insert a S)))];congr 1
   ·simp[i]
   ·let o:S ≃ (FN:HK ↑(insert a S)).erase ⟨a,II _ _⟩:=
     {toFun:=fun y=>⟨⟨y.1,IU y.2⟩,
       Ir.mpr ⟨fun h=>ha ((KB h:y.1=a) ▸ y.2),Fx _⟩⟩
      invFun:=fun x=>⟨x.1.1,(O4.mp x.1.2).resolve_left fun h=>(Ir.mp x.2).1 (Fd h)⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl}
    rw[<- LL ((FN:HK ↑(insert a S)).erase _)];refine(Ii o _ _ fun y=>?_).symm;have n:y.1≠a:=fun h=>ha (h ▸ y.2);change f y.1 (p.2 y)=f y.1 (if h:y.1=a then p.1 else p.2 ⟨y.1,_⟩);simp[n]
  refine⟨?_,?_⟩
  ·rw[<- i.summable_iff]
   exact(k.mul_of_nonneg c (fun _=>Go _) (fun _=>Go _)).congr fun p=>by
    rw[K4,d,HF]
  ·rw[GG ha,j,tsum_mul_tsum_of_summable_norm k c,<- MN i];exact MA fun p=>(d p).symm
lemma Am {α β:Type*} [Vd β] [CompleteSpace β]
  {f:α->β} (P:α->Prop) [DecidablePred P] (a:HY f) :
  (∑' x:{x // P x},f x.1)+(∑' x:{x // ¬ P x},f x.1)=∑' x,f x:=by
 have c:(∑' x:{x // P x},f x.1)=∑' x,({y | P y}.indicator f x):=VM {y | P y} f;have b:(∑' x:{x // ¬ P x},f x.1)=∑' x,({y | ¬ P y}.indicator f x):=VM {y | ¬ P y} f;rw[c,b]
 exact((a.indicator {y | P y}).tsum_add (a.indicator {y | ¬ P y})).symm.trans
  (MA fun x=>by by_cases h:P x <;> simp[RQ,h])
lemma AB {b:E0} (x:0 < b) {h:E0->E4}
  (e:Pk h (PR 1 (1+b)))
  (p:∀ s∈PR 1 (1+b),exp (h s)=1) :
  ∀ s∈PR 1 (1+b),h s=h (1+b):=by
 intro s m
 have u:1+b∈PR 1 (1+b):=⟨by linarith,MW⟩
 have a (t:E0) (f:t∈PR 1 (1+b)):(h t).re=0/\∃ n:E2,(h t).im / (2*π)=n:=by
  obtain⟨n,w⟩:=exp_eq_one_iff.mp (p t f)
  refine⟨by rw[w];simp,n,?_⟩
  rw[w];simp[Ft]
 obtain⟨i,k⟩:=(a s m).2;obtain⟨g,j⟩:=(a (1+b) u).2
 have c:i=g:=by
  by_contra hne
  have d:Set.Icc s (1+b) ⊆ PR 1 (1+b):=fun t f=>⟨Ix m.1 f.1,f.2⟩;have y:Pk (fun t=>(h t).im / (2*π)) (Set.Icc s (1+b)):=(continuous_im.comp_continuousOn (e.mono d)).div_const _
  have l:(min i g:E0)+1 / 2∈Zz ((h s).im / (2*π)) ((h (1+b)).im / (2*π)):=by
   rw[k,j,Zz,Set.mem_Icc]
   have r:((min i g:E2):E0)+1<=((max i g:E2):E0):=by exact_mod_cast Int.add_one_le_iff.mpr (min_lt_max.mpr hne)
   rw[Int.cast_min,Int.cast_max] at r;constructor <;> linarith
  obtain⟨t,f,o⟩:=intermediate_value_uIcc (by rwa[Xb m.2]) l
  obtain⟨v,q⟩:=(a t (d (by rwa[Xb m.2] at f))).2
  have :(2*min i g+1:E2)=2*v:=by exact_mod_cast (by linarith [o.symm.trans q]:(2*(min i g:E0)+1)=2*v)
  omega
 apply YO
 ·rw[(a s m).1,(a (1+b) u).1]
 ·exact(div_left_inj' (GV Ub WF)).mp (by rw[k,j,c])
lemma Bk {f:E3->E4} {d:E3} (hd:2<=d)
  {B:E0} (hB:0<=B)
  (w:∀ N:E3,1<=N->‖∑ k∈Ln 1 N,f k‖<=B*(N:E0)^(1 - (d:E0)⁻¹))
  (a4:∀ s:E0,1 < s->WS f s) :
  ∃ (a:E4) (C:E0),0<=C /\
   ∀ s:E0,1 < s->s<=2->‖HL f s - a‖<=C*(s - 1):=by
 let r:E0:=1 - (d:E0)⁻¹
 have j:(0:E0) < d:=by positivity
 have v:0<=r:=sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega:1<=d)))
 have a0:r < 1:=by linarith [inv_pos.mpr j]
 let S (t:E0):E4:=∑ k∈Ln 1 ⌊t⌋₊,f k;let φ (s t:E0):E4:=(t:E4)^(-((s:E4)+1))
 have i (t:E0) (ht:1<=t):‖S t‖<=B*t^r:=
  (w ⌊t⌋₊ (Nat.le_floor (by exact_mod_cast ht))).trans
   (Fv (Real.rpow_le_rpow (FR _) (Vl (by linarith)) v) hB)
 have z:(fun n:E3=>∑ k∈Ln 1 n,f k)=O[Yl] (fun n:E3=>(n:E0)^r):=
  O5.mpr ⟨B,by
   filter_upwards [QA 1] with n hn
   rw[GE (G2 (FR _) _)];exact w n hn⟩
 have a1:LocallyIntegrableOn S (Zj 1):=by
  simpa [S] using locallyIntegrableOn_mul_sum_Icc f (m:=1) IF (g:=fun _:E0=>(1:E4))
   (continuousOn_const.locallyIntegrableOn measurableSet_Ici)
 have h (s:E0) (hs:1<=s):IntegrableOn (fun t:E0=>S t*φ s t) (QD 1):=by
  have a3:LocallyIntegrableOn (fun t:E0=>S t*φ s t) (Zj 1):=
   a1.mul_continuousOn (fun t ht =>
    (continuousAt_ofReal_cpow_const _ _ (KC (zero_lt_one.trans_le ht).ne')).continuousWithinAt) isLocallyClosed_Ici
  refine(a3.integrableOn_of_isBigO_atTop (g:=fun t=>t^(r - s - 1)) ?_
   (by rw[integrableAtFilter_rpow_atTop_iff];linarith)).mono_set Set.Ioi_subset_Ici_self
  refine O5.mpr ⟨B,?_⟩
  filter_upwards [QA (1:E0)] with t ht
  have b:0 < t:=by linarith
  rw[HF,norm_cpow_eq_rpow_re_of_pos b,show (-((s:E4)+1)).re=-(s+1) by simp,GE (G2 b.le _)]
  calc
   ‖S t‖*t^(-(s+1))<=B*t^r*t^(-(s+1)):=FY (i t ht) (G2 b.le _)
   _=B*t^(r - s - 1):=by rw[F0,<- UK b];congr 2;ring
 let c:E0:=(2*(d:E0))⁻¹
 have u:0 < c:=by positivity
 have l (s t:E0) (hs:1<=s) (ht:1 < t) :
   ‖φ s t - (t:E4)^(-(2:E4))‖<=(s - 1)*c⁻¹*t^(c - 2):=by
  have b:0 < t:=by linarith
  have p:Hi t<=c⁻¹*t^c:=by
   have h1:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos b c);rw[Real.log_rpow b] at h1
   calc
    Hi t=c⁻¹*(c*Hi t):=by field_simp
    _<=c⁻¹*t^c:=Fv (by linarith) (inv_nonneg.mpr u.le)
  rw[show φ s t - (t:E4)^(-(2:E4))=((t^(-(s+1)) - t^(-(2:E0)):E0):E4) by
     dsimp only [φ];rw[UV,WB b.le,WB b.le];push_cast;norm_num,
   norm_real,Hc,
   abs_of_nonpos (sub_nonpos.mpr (H_ ht.le (by linarith))),neg_sub,
   show t^(-(2:E0)) - t^(-(s+1))=t^(-(2:E0))*(1 - Nc (-((s - 1)*Hi t))) by
    rw[NS,F8,TS b,TS b,<- Real.exp_add];congr 2;ring]
  have x:1 - Nc (-((s - 1)*Hi t))<=(s - 1)*Hi t:=by linarith [Real.add_one_le_exp (-((s - 1)*Hi t))]
  calc
   _<=t^(-(2:E0))*((s - 1)*Hi t):=Fv x (G2 b.le _)
   _<=t^(-(2:E0))*((s - 1)*(c⁻¹*t^c)):=
     Fv (Fv p (by linarith)) (G2 b.le _)
   _=(s - 1)*c⁻¹*(t^(-(2:E0))*t^c):=by ring
   _=(s - 1)*c⁻¹*t^(c - 2):=by rw[<- UK b];congr 2;ring
 let a:E4:=∫ t in QD (1:E0),S t*(t:E4)^(-(2:E4))
 have y:IntegrableOn (fun t:E0=>t^(r+c - 2)) (QD 1):=
  integrableOn_Ioi_rpow_of_lt (by dsimp only [r,c];have :(0:E0) < (d:E0)⁻¹:=inv_pos.mpr j;field_simp;linarith) Wz
 let e:E0:=∫ t in QD (1:E0),t^(r+c - 2);have a6:0<=e:=setIntegral_nonneg RG fun _ ht=>G2 (zero_le_one.trans ht.le) _
 refine⟨a,‖a‖+2*B*c⁻¹*e,by positivity,fun s hs1 hs2=>?_⟩
 let o:E4:=∫ t in QD (1:E0),S t*φ s t
 have a2:HL f s=(s:E4)*o:=
  LSeries_eq_mul_integral f v (s:=(s:E4)) (by simpa using a0.trans hs1) (a4 s hs1) z
 have q:‖o - a‖<=B*c⁻¹*e *(s - 1):=by
  have a5:IntegrableOn (fun t:E0=>S t*(t:E4)^(-(2:E4))) (QD 1):=by convert h 1 MW using 2;dsimp only [φ];norm_num
  rw[show o - a=∫ t in QD (1:E0),S t*(φ s t - (t:E4)^(-(2:E4))) by
   rw[<- integral_sub (h s hs1.le) a5]
   exact setIntegral_congr_fun RG fun _ _=>by ring]
  calc
   _<=∫ t in QD (1:E0),‖S t*(φ s t - (t:E4)^(-(2:E4)))‖:=norm_integral_le_integral_norm _
   _<=∫ t in QD (1:E0),(B*c⁻¹*(s - 1))*t^(r+c - 2):=by
     refine setIntegral_mono_on
      (((h s hs1.le).sub a5).norm.congr (.of_forall fun _=>by simp[NS]))
      (y.const_mul _) RG fun t ht=>?_
     have b:0 < t:=zero_lt_one.trans ht;rw[HF]
     calc
      _<=(B*t^r)*((s - 1)*c⁻¹*t^(c - 2)):=
        Jr (i t ht.le) (l s t hs1.le ht) (Go _)
         (My hB (G2 b.le _))
      _=(B*c⁻¹*(s - 1))*(t^r*t^(c - 2)):=by ring
      _=(B*c⁻¹*(s - 1))*t^(r+c - 2):=by rw[<- UK b];congr 2;ring
   _=B*c⁻¹*e *(s - 1):=by rw[integral_const_mul];ring
 rw[show HL f s - a=((s - 1:E0):E4)*a+(s:E4)*(o - a) by rw[a2];push_cast;ring]
 calc
  _<=‖((s - 1:E0):E4)*a‖+‖(s:E4)*(o - a)‖:=Mq _ _
  _=(s - 1)*‖a‖+s*‖o - a‖:=by rw[HF,HF,norm_real,norm_real,GE (by linarith),GE (by linarith)]
  _<=(s - 1)*‖a‖+2*(B*c⁻¹*e *(s - 1)):=
    OB MW (Jr hs2 q (Go _) (by positivity))
  _=(‖a‖+2*B*c⁻¹*e)*(s - 1):=by ring
lemma _p {z:E4} (b:‖z‖=1) {x:E0} (a:0<=x) (y:E0) :
  ‖z*((x^y:E0):E4)‖=x^y:=by
 rw[HF,b,F7,norm_real,GE (G2 a _)]
lemma _H (E:Type*) [Field E] [Fo E] {q:E3} (a:2<=q) (N:E3) : Finite {I:_a E q // E6 I.1<=N}:=have :Finite {I:(FZ (EZ E))⁰ // E6 I.1<=N}:=Op N
 IZ
  (fun x:{I:_a E q // E6 I.1<=N} =>
   (⟨⟨x.1.1,Fc (_b a x.1)⟩,x.2⟩ :
    {I:(FZ (EZ E))⁰ // E6 I.1<=N}))
  (fun _ _ h=>Fd (Fd (Fh (fun z=>z.1.1) h)))
lemma _r {E:Type*} [Field E] [Fo E] {q:E3} (c:2<=q)
  {a:_a E q} (b:a.1.IsPrime):2<=E6 a.1:=by
 have e:=mt H4.mp (_b c a);have d:=mt Oc.mp b.ne_top;omega
lemma Aq {N:E3} (a:2<=N) {s:E0} (b:1<=s):(N:E0)^(-s)<=2⁻¹:=
 calc
  (N:E0)^(-s)<=(2:E0)^(-s):=Real.rpow_le_rpow_of_nonpos zero_lt_two (by exact_mod_cast a) (by linarith)
  _<=(2:E0)^(-(1:E0)):=H_ one_le_two (by linarith)
  _=2⁻¹:=Vn _
lemma A5 {z:E4} (e:‖z‖=1) {r:E0} (b:0<=r) (f:r<=2⁻¹) (k:E3) : HY (fun m:E3=>‖(z*(r:E4))^(m+k+1) / ((m+k+1:E3):E4)‖) /\
  ∑' m:E3,‖(z*(r:E4))^(m+k+1) / ((m+k+1:E3):E4)‖<=2*r^(k+1):=by
 have d (m:E3):‖(z*(r:E4))^(m+k+1) / ((m+k+1:E3):E4)‖<=r^(k+1)*r^m:=by
  rw[Oj,Lx,HF,e,F7,norm_real,GE b,norm_natCast,
   show r^(m+k+1)=r^(k+1)*r^m by rw[<- G0];congr 1;omega]
  exact Ua (by positivity) (by exact_mod_cast QE (m+k))
 have a:HY (fun m:E3=>r^(k+1)*r^m):=
  (MM b (by linarith)).mul_left _
 have c:=IV (fun _=>Go _) d a;refine⟨c,(c.tsum_le_tsum d a).trans ?_⟩
 rw[tsum_mul_left,tsum_geometric_of_lt_one b (by linarith)]
 have :(1 - r)⁻¹<=2:=by rw[VN (by linarith) two_pos];linarith
 nlinarith [OD b (k+1)]
end AnalyticHelpers
section OddRayDensityMain
lemma Cj (E:Type*) [Field E] [Fo E]
  {q:E3} (hq:2<=q) (ψ:_a E q →* E4) (k:∀ I,‖ψ I‖=1)
  {s:E0} (hs:1 < s)
  (b:HY (fun I:_a E q=>(E6 I.1:E0)^(-s))) :
  let i:={a:_a E q // a.1.IsPrime};let c (a:i) (m:E3):E4:=(ψ a.1*(((E6 a.1.1:E0)^(-s):E0):E4))^(m+1) / ((m+1:E3):E4)
  (∀ a:i,HY (fun m:E3=>‖c a m‖) /\∑' m:E3,‖c a m‖<=2*(E6 a.1.1:E0)^(-s)) /\
  HY (fun a:i=>‖∑' m:E3,c a m‖) /\
  (∑' I:_a E q,ψ I*(((E6 I.1:E0)^(-s):E0):E4))=
   exp (∑' a:i,∑' m:E3,c a m):=by
 intro i c;let z (I:_a E q):E0:=(E6 I.1:E0)^(-s);let g (I:_a E q):E4:=ψ I*(z I:E4);have l (a:i):z a.1<=2⁻¹:=Aq (_r hq a.2) hs.le
 have j (a:i):‖g a.1‖ < 1:=by rw[_p (k _) (FR _)];linarith [l a]
 have d (a:i):HY (fun m:E3=>‖c a m‖) /\
   ∑' m:E3,‖c a m‖<=2*z a.1:=by
  simpa [c,z] using A5 (k a.1) (G2 (FR _) _) (l a) 0
 have o:HY (fun a:i=>‖∑' m:E3,c a m‖):=
  IV (fun _=>Go _)
   (fun a=>(J6 (d a).1).trans (d a).2)
   ((b.comp_injective HC).mul_left 2)
 refine⟨d,o,?_⟩
 have n (N:E3):{a:i | E6 a.1.1<=N}.Finite:=have:=_H E hq N
  UZ.mp (IZ
   (fun x:{a:i // E6 a.1.1<=N}=>(⟨x.1.1,x.2⟩:{I:_a E q // E6 I.1<=N}))
   (fun _ _ h=>Fd (Fd (KB h))))
 let S (N:E3):HK i:=(n N).toFinset;have r (N:E3) (a:i):a∈S N↔E6 a.1.1<=N:=(n N).mem_toFinset
 have w:VO (fun N:E3 =>
   exp (∑ a∈S N,∑' m:E3,c a m)) Yl (𝓝 (exp (∑' a:i,∑' m:E3,c a m))):=by
  refine continuous_exp.continuousAt.tendsto.comp (KE.mpr fun ε a5=>?_);obtain⟨F,hF⟩:=KE.mp o.of_norm.hasSum ε a5
  exact⟨F.sup (fun a=>E6 a.1.1),fun N hN=>hF (S N) fun a a6 =>
   (r N a).mpr ((XK (f:=fun a:i=>E6 a.1.1) a6).trans hN)⟩
 let sm (N:E3) (I:_a E q):Prop:=∀ a∈FS I.1,E6 a<=N
 have a0 (N:E3):exp (∑ a∈S N,∑' m:E3,c a m)=∑' I:{I // sm N I},g I.1:=by
  rw[exp_sum]
  have a7 (a:i):exp (∑' m:E3,c a m)=∑' m:E3,g a.1^m:=by
   have hz:=j a
   rw[show ∑' m:E3,c a m=-log (1 - g a.1) from
     (MA fun m=>by simp[c,g,z]).trans (hasSum_taylorSeries_neg_log' hz).tsum_eq,
    exp_neg,Zq (sub_ne_zero.mpr fun h=>by rw[<- h,norm_one] at hz;exact lt_irrefl 1 hz),
    tsum_geometric_of_norm_lt_one hz]
  simp_rw[a7]
  rw[(BT (S N) _ fun a _=>by
   simpa [Lx] using MM (Go _) (j a)).2]
  let a8:(S N->E3) ≃ {I // sm N I}:=
   {toFun:=fun e=>⟨∏ a:S N,a.1.1^e a,fun P hP=>by
     have u:=Gc P hP;have v:=GA hP;rw[Js] at v;obtain⟨a,_,t⟩:=(u.dvd_finsetProd_iff _).mp v;rw[IH] at t;have y:=Jl (_b hq a.1.1) a.1.2;rw[associated_iff_eq.mp (u.irreducible.associated_of_dvd y.irreducible (u.dvd_of_dvd_pow t))]
     exact(r N a.1).mp a.2⟩
    invFun:=fun I a=>(FS I.1.1).count a.1.1.1
    left_inv:=fun e=>by
     ext a
     have ad (T:HK (S N)) :
       FS (∏ Q∈T,(Q.1.1^e Q:_a E q).1)=
        ∑ Q∈T,e Q•{Q.1.1.1}:=by
      induction T using GS with
      | empty=>rw[O3,V3,Rx]
      | @insert Q T hQT ihT =>
       rw[GG hQT,Jt hQT,Ju
        (_b hq _) (JN.mpr fun R _=>_b hq _),
        ihT,IH,Ry,
        Qg
         (Jl (_b hq Q.1.1) Q.1.2).irreducible,normalize_eq]
     dsimp only
     rw[Js,ad FN,Multiset.count_sum',
      GN a (fun Q _ hQne=>by
       simp[show a.1.1.1≠Q.1.1.1 from fun h=>hQne (Fd (Fd (Fd h.symm)))])
       (fun h=>(h (Fx _)).elim)]
     simp
    right_inv:=fun I=>by
     apply Fd;apply Fd;rw[Js,<- Gh (_b hq I.1)]
     have a9:(FS I.1.1).toFinset ⊆
       (S N).image (fun a:i=>a.1.1):=fun P hP=>by
      rw[FJ] at hP;obtain⟨K,a1⟩:=GA hP;refine HP.mpr ⟨⟨⟨P,(a1 ▸ I.1.2).of_mul_left_left⟩,GI (Gc P hP)⟩,(r N _).mpr (I.2 P hP),rfl⟩
     calc
      _=∏ a∈S N,a.1.1^Xc a.1.1 (FS I.1.1):=by rw[<- LL (S N)];exact Fu rfl fun _ _=>IH _ _
      _=∏ P∈(S N).image (fun a:i=>a.1.1),
         P^Xc P (FS I.1.1):=by
        rw[Finset.prod_image fun _ _ _ _ h=>Fd (Fd h)]
      _=_:=by
        rw[Nf]
        exact(U0 a9 fun P _ hnot=>by
         rw[Lc.mpr (mt FJ.mpr hnot),LX]).symm}
  rw[<- MN a8];refine MA fun e=>?_;dsimp only [a8,WG,g,z];rw[G4,Js,G4,Nat.cast_prod,<- Real.finsetProd_rpow FN _ (fun _ _=>FR _),ofReal_prod,<- FI];refine Fu rfl fun a _=>?_;rw[Fn,IH,Fn,IG,<- LK,<- PQ (FR _),Ft (e a:E0) (-s),PQ (FR _),LK,Xs,F9]
 have a2:VO (fun N:E3=>∑' I:{I // sm N I},g I.1) Yl (𝓝 (∑' I,g I)):=by
  rw[KE];intro ε a5
  have p:HY g:=Jz b fun I =>
   (_p (k I) (FR _) _).le
  obtain⟨F,hF⟩:=KE.mp b.hasSum (ε / 2) (Xt a5);refine⟨F.sup (fun I=>E6 I.1),fun N hN=>?_⟩
  rw[Mx,show (∑' I:{I // sm N I},g I.1) - (∑' I,g I)=-(∑' I:{I // ¬ sm N I},g I.1) by
   rw[<- Am (sm N) p];abel,SA]
  have a4:∀ I∈F,sm N I:=fun I hIF P hP=>by
   obtain⟨K,a1⟩:=GA hP
   have a3:1<=E6 K:=GF (mt H4.mp fun h0 =>
    _b hq I (by rw[a1,h0,PS]))
   exact(by rw[a1,Ff];exact L_ _ a3:E6 P<=E6 I.1).trans
    ((XK (f:=fun I:_a E q=>E6 I.1) hIF).trans hN)
  have ae:‖∑' I:{I // ¬ sm N I},g I.1‖<=∑' I:{I // ¬ sm N I},z I.1:=
   (J6 (p.norm.subtype _)).trans
    ((p.norm.subtype _).tsum_le_tsum (fun I=>(_p (k I.1) (FR _) _).le)
     (b.subtype _))
  have ac:∑ I∈F,z I<=∑' I:{I // sm N I},z I.1:=by
   let F':HK {I // sm N I}:=F.attach.map ⟨fun x=>⟨x.1,a4 x.1 x.2⟩,fun _ _ h=>Fd (KB h)⟩
   rw[show ∑ I∈F,z I=∑ I∈F',z I.1 by simp only [F',Finset.sum_map];exact(Vo F z).symm]
   exact(b.subtype _).sum_le_tsum F' fun _ _=>G2 (FR _) _
  have aa:=Am (sm N) b
  have ab:=abs_lt.mp (by simpa [Jj] using hF F Finset.Subset.rfl)
  linarith
 exact UG (a2.congr fun N=>(a0 N).symm) w
lemma Ax (E:Type*) [Field E] [Fo E]
  (Q:FZ (EZ E)) (g:Q.IsPrime) (d:Q≠⊥) :
  ∃ p f:E3,p.Prime/\1<=f/\E6 Q=p^f/\(p:EZ E)∈Q /\
   ∀ c:E3,c.Prime->(c:EZ E)∈Q->c=p:=by
 have :Q.IsMaximal:=g.isMaximal d;let :Field (EZ E ⧸ Q):=GO Q;have :Finite (EZ E ⧸ Q):=F5 d;let :Fintype (EZ E ⧸ Q):=GT _;let p:=HB (EZ E ⧸ Q);obtain⟨b,e,a⟩:=V4 (EZ E ⧸ Q) p
 refine⟨p,b.1,e,b.2,?_,Fq.mp (by simp),fun c hp' hmem=>?_⟩
 ·rw[K5,Lo,Jn];change GQ (EZ E ⧸ Q)=p^b.1;rw[Fk];exact a
 ·have :Xu (EZ E ⧸ Q) c:=(PV hp').mpr (by simpa using Fq.mpr hmem)
  exact CharP.eq (EZ E ⧸ Q) this (ringChar.charP _)
lemma Bs (E:Type*) [Field E] [Fo E]
  {q:E3} (hq:2<=q) {B:E3} (hB:B≠0) :
  let b:={a:_a E q // a.1.IsPrime}
  HY (fun a:{a:b // ¬ Nat.Prime (E6 a.1.1)\/E6 a.1.1 ∣ B} =>
   (E6 a.1.1.1:E0)⁻¹):=by
 intro b
 have a1:Finite {a:b // E6 a.1.1 ∣ B}:=have:=_H E hq B
  IZ
   (fun x:{a:b // E6 a.1.1 ∣ B} =>
    (⟨x.1.1,HM (GF hB) x.2⟩:{I:_a E q // E6 I.1<=B}))
   (fun _ _ h=>Fd (Fd (KB h)))
 have c (p:E3) (hp:p.Prime) :
   Finite {a:b // (p:EZ E)∈a.1.1}/\GQ {a:b // (p:EZ E)∈a.1.1}<=Fl E1 E:=by
  have j:E7 {(p:EZ E)}≠⊥:=fun h0=>hp.ne_zero (PB.mp (Fy.mp h0));let e:=(FS (E7 {(p:EZ E)})).toFinset
  have r (a:{a:b // (p:EZ E)∈a.1.1}):a.1.1.1∈e:=by
   rw[FJ]
   obtain⟨Q,hQ,t⟩:=Kd j
    (Jl (_b hq a.1.1) a.1.2).irreducible
    (GP.mpr (IA.mpr (Gt.mpr a.2)))
   rwa[associated_iff_eq.mp t]
  let inj:{a:b // (p:EZ E)∈a.1.1}->e:=fun x=>⟨x.1.1.1,r x⟩;have u:F6 inj:=fun _ _ h=>Fd (Fd (Fd (KB h)));have a2:Finite {a:b // (p:EZ E)∈a.1.1}:=IZ inj u;let :Fintype {a:b // (p:EZ E)∈a.1.1}:=GT _;refine⟨a2,?_⟩;rw[Fk]
  have v:Fa {a:b // (p:EZ E)∈a.1.1}<=e.card:=by simpa [PC] using MC inj u
  refine v.trans ?_
  have l:∏ Q∈e,E6 Q<=p^Fl E1 E:=by
   have i:(∏ Q∈e,Q) ∣ E7 {(p:EZ E)}:=by
    rw[<- Gh j,Nf]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun Q hQ =>
     Gl Q (Multiset.count_ne_zero.mpr (FJ.mp hQ))
   rw[<- G4,<- show E6 (E7 {(p:EZ E)})=p^Fl E1 E by
    rw[GW,H7,H2,HU,Ja]]
   obtain⟨K,hK⟩:=i;rw[hK,Ff]
   exact L_ _ (GF (mt H4.mp fun h0 =>
    j (by rw[hK,h0,PS])))
  have y (Q:FZ (EZ E)) (hQ:Q∈e):p<=E6 Q:=by
   have k:=FJ.mp hQ;have n:=Gc Q k;obtain⟨a4,f,_,hf,w,_,a0⟩:=Ax E Q (GI n) n.ne_zero
   rw[w,<- a0 p hp (Gt.mp (IA.mp (GP.mp
    (GA k))))]
   exact Nat.le_self_pow (by omega) p
  exact(Od hp.one_lt).mp <|
   calc
    p^e.card=∏ _Q∈e,p:=by simp
    _<=∏ Q∈e,E6 Q:=TT y
    _<=p^Fl E1 E:=l
 have d:HY (fun a:{a:b // ¬ Nat.Prime (E6 a.1.1)} =>
   (E6 a.1.1.1:E0)⁻¹):=by
  choose pOf fOf hpOf hfOf hnormOf hmemOf _ using fun a:b =>
   Ax E a.1.1 a.2 (_b hq a.1)
  let eP:{a:b // ¬ Nat.Prime (E6 a.1.1)} ->Σ p:{p:E3 // p.Prime},{a:b // (p.1:EZ E)∈a.1.1}:=fun x=>⟨⟨pOf x.1,hpOf x.1⟩,⟨x.1,hmemOf x.1⟩⟩
  have g:HY (fun z:Σ p:{p:E3 // p.Prime},{a:b // (p.1:EZ E)∈a.1.1} =>
    ((z.1.1:E0)^2)⁻¹):=by
   refine(R3 fun _=>by positivity).mpr ⟨fun p=>by
    have:=(c p.1 p.2).1;exact IR (O2 _),?_⟩
   refine IV (fun _=>WC fun _=>by positivity) (fun p=>?_)
    (((Real.summable_nat_pow_inv.mpr (by norm_num:1 < 2)).comp_injective HC).mul_left
                                         (Fl E1 E:E0))
   have:=(c p.1 p.2).1;let :Fintype {a:b // (p.1:EZ E)∈a.1.1}:=GT _;rw[Pj];dsimp only;rw[G1,GU,GJ,<- Fk]
   exact FY (TM.mpr (c p.1 p.2).2) (by positivity)
  have o:F6 eP:=fun _ _ h =>
   Fd (Fh (fun z:Σ p:{p:E3 // p.Prime},{a:b // (p.1:EZ E)∈a.1.1}=>z.2.1) h)
  refine IV (fun _=>by positivity) (fun x=>?_) (g.comp_injective o)
  have a3:2<=fOf x.1:=by
   have:=hfOf x.1;by_contra hlt
   exact x.2 (by rw[hnormOf x.1,show fOf x.1=1 by omega,JT];exact hpOf x.1)
  exact inv_anti₀ (by have:=(hpOf x.1).pos;positivity) <| by
   dsimp only [K4,eP];rw[hnormOf x.1,IG]
   exact KT (by exact_mod_cast (hpOf x.1).one_lt.le) a3
 have m:HY (fun a:{a:b // E6 a.1.1 ∣ B}=>(E6 a.1.1.1:E0)⁻¹):=IR (O2 _);let f (a:b):E0:=(E6 a.1.1:E0)⁻¹;have h1:HY ({a:b | ¬ Nat.Prime (E6 a.1.1)}.indicator f):=(Ml (f:=f) (s:=_)).mp d;have h2:HY ({a:b | E6 a.1.1 ∣ B}.indicator f):=(Ml (f:=f) (s:=_)).mp m
 exact(Ml (f:=f)
  (s:={a:b | ¬ Nat.Prime (E6 a.1.1)\/E6 a.1.1 ∣ B})).mpr
  (IV (fun _=>Set.indicator_nonneg (fun _ _=>by positivity) _)
   (fun a=>by
    by_cases hA:¬ Nat.Prime (E6 a.1.1) <;> by_cases hB':E6 a.1.1 ∣ B <;>
     simp[RQ,hA,hB',f])
   (h1.add h2))
set_option maxHeartbeats 800000 in
lemma Ac
  (E:Type*) [Field E] [Fo E] [IY E]
  {q n:E3} (hq:2<=q) (hn:1<=n)
  {Q:Type*} [CommGroup Q] [Fintype Q] (d7:Odd (Fa Q))
  (Φ:_a E q →* Q) (cb:Hq Φ)
  (bp:∀ (I:_a E q) (α:EZ E),(q:EZ E)^n ∣ α - 1->I.1=E7 {α}->Φ I=1)
  (B:E3) (hB:B≠0) :
  ∃ (δ C:E0),0 < δ/\∀ g:Q,∀ s:E0,1 < s->s < 1+δ ->HY (fun b:{b:_a E q // b.1.IsPrime/\Nat.Prime (E6 b.1) /\¬ (E6 b.1 ∣ B)/\Φ b=g}=>(E6 b.1.1:E0)^(-s)) /\
   |(∑' b:{b:_a E q // b.1.IsPrime/\Nat.Prime (E6 b.1) /\
     ¬ (E6 b.1 ∣ B)/\Φ b=g},(E6 b.1.1:E0)^(-s)) -
    (Fa Q:E0)⁻¹*Hi ((s - 1)⁻¹)|<=C:=by
 obtain⟨e7,d5⟩:=_J E hq hn;let :Fintype (_f E q n):=GT _
 have ci:∀ I J:_a E q,(_E E q n).r I J->Φ I=Φ J:=by
  rintro I J ⟨α,β,dp,dt,heq⟩
  have br (γ:EZ E) (ej:(q:EZ E)^n ∣ γ - 1) :
    F_ (E7 {γ}) (E7 {(q:EZ E)}):=by
   obtain⟨t,ht⟩:=(Gl (q:EZ E) (by omega)).trans ej
   exact Iq.mpr ⟨γ,HS rfl,-(q:EZ E)*t,
    Fz.mpr ⟨-t,by ring⟩,by linear_combination ht⟩
  let dy:_a E q:=⟨E7 {α},br α dp⟩;let dv:_a E q:=⟨E7 {β},br β dt⟩;have h1:=Fh Φ (Fd heq:dy*I=dv*J)
  simpa [Ff,bp dy α dp rfl,bp dv β dt rfl] using h1
 let a9:_f E q n →* Q:=(_E E q n).lift Φ (fun {I J} h=>ci I J h);have b5 (I:_a E q):a9 ((_E E q n).toQuotient I)=Φ I:=rfl;obtain⟨D,dk,df,χ,e6,c6,w,cy,d4,d3,c4⟩:=Bu Q d7;let :Fintype D:=dk;let :AddCommGroup D:=df
 have cg (c:D) (hc:c≠0):∑ C:_f E q n,χ c (a9 C)=0:=by
  obtain⟨g,hg⟩:∃ g:Q,χ c g≠1:=by
   by_contra h;push Not at h
   have h1:=d3 c;simp only [hc,↓reduceIte,h,G1,GU,GJ,F8] at h1;exact(Hw.mpr PW:(Fa Q:E4)≠0) h1
  obtain⟨cm,rfl⟩:=cb g;obtain⟨dx,d1⟩:=d5 cm;let cu:_f E q n:=(_E E q n).toQuotient cm;let c0:_f E q n:=(_E E q n).toQuotient dx
  have cx:cu*c0=1:=by rw[<- PT];exact d1
  let c8:_f E q n ≃ _f E q n:=
   {toFun:=(cu*·),invFun:=(c0*·)
    left_inv:=fun C=>by dsimp only;rw[<- F0,Ft c0 cu,cx,F7]
    right_inv:=fun C=>by dsimp only;rw[<- F0,cx,F7]}
  have dd:χ c (Φ cm)*∑ C:_f E q n,χ c (a9 C)=
    ∑ C:_f E q n,χ c (a9 C):=by
   rw[GR]
   exact H9 c8 _ _ fun C=>by dsimp only [c8,WG];rw[Ff,Ff,b5]
  exact Gx (sub_ne_zero.mpr hg) (by linear_combination dd)
 have cz:2<=Fl E1 E:=by have:=KN E;have:=NI E;have:=JJ E;have :0 < Fa (NumberField.InfinitePlace E):=Fintype.card_pos;omega
 obtain⟨κ,cp,bu⟩:=BY E hq hn;choose B_ray hB_ray using bu;let ag:E0:=∑ C:_f E q n,max (B_ray C) 0;have b6:0<=ag:=MX fun _ _=>NQ _ _;let a4 (k:E3):={I:_a E q // E6 I.1=k}
 let a8 (C:_f E q n) (N:E3):=
  {I:_a E q // (_E E q n).toQuotient I=C/\(E6 I.1:E0)<=N}
 let nr (I:_a E q) (s:E0):E0:=(E6 I.1:E0)^(-s);let z (c:D) (s:E0) (I:_a E q):E4:=χ c (Φ I)*(nr I s:E4)
 have e5 (k:E3):Finite (a4 k):=have:=_H E hq k
  IZ (fun x:a4 k=>(⟨x.1,x.2.le⟩:{I:_a E q // E6 I.1<=k}))
   (fun _ _ h=>Fd (KB h))
 let (k:E3):Fintype (a4 k):=GT _;let a (c:D) (k:E3):E4:=∑ I:a4 k,χ c (Φ I.1)
 have aw (c:D) (N:E3) :
   ∑ k∈Ln 1 N,a c k=∑ C:_f E q n,(GQ (a8 C N):E4)*χ c (a9 C):=by
  have:=_H E hq N;let :Fintype {I:_a E q // E6 I.1<=N}:=GT _
  let e1:(Σ k:Ln 1 N,a4 k.1) ≃ {I:_a E q // E6 I.1<=N}:=
   {toFun:=fun ⟨k,I,hIk⟩=>⟨I,hIk ▸ (Xd.mp k.2).2⟩
    invFun:=fun ⟨I,hIN⟩=>⟨⟨E6 I.1,Xd.mpr
     ⟨GF (mt H4.mp (_b hq I)),hIN⟩⟩,⟨I,rfl⟩⟩
    left_inv:=fun ⟨⟨_,_⟩,_,rfl⟩=>rfl
    right_inv:=fun ⟨_,_⟩=>rfl}
  have eh (C:_f E q n):Finite (a8 C N):=
   IZ (fun x:a8 C N=>(⟨x.1,by exact_mod_cast x.2.2⟩:{I:_a E q // E6 I.1<=N}))
    (fun _ _ h=>Fd (KB h))
  let (C:_f E q n):Fintype (a8 C N):=GT _
  let e2:(Σ C:_f E q n,a8 C N) ≃ {I:_a E q // E6 I.1<=N}:=
   {toFun:=fun ⟨_,I,_,hN⟩=>⟨I,by exact_mod_cast hN⟩
    invFun:=fun ⟨I,hN⟩=>⟨(_E E q n).toQuotient I,⟨I,rfl,by exact_mod_cast hN⟩⟩
    left_inv:=fun ⟨_,_,rfl,_⟩=>rfl
    right_inv:=fun ⟨_,_⟩=>rfl}
  have h1:∑ k∈Ln 1 N,a c k=∑ I:{I:_a E q // E6 I.1<=N},χ c (Φ I.1):=by rw[<- H9 e1 (fun p=>χ c (Φ p.2.1)) (fun I=>χ c (Φ I.1)) (fun ⟨_,_,_⟩=>rfl),Vp,Qt (Ln 1 N) (fun k=>a c k)]
  rw[h1,<- H9 e2 (fun p=>χ c (Φ p.2.1)) (fun I=>χ c (Φ I.1)) (fun ⟨_,_,_,_⟩=>rfl),Vp];refine FU rfl fun C _=>?_
  simp_rw[show ∀ x:a8 C N,χ c (Φ x.1)=χ c (a9 C) from fun x=>by rw[<- b5,x.2.1]]
  rw[G1,GU,GJ,Fk]
 have af (k:E3):a 0 k=((GQ (a4 k):E0):E4):=by dsimp only [a];simp_rw[c6];rw[G1,GU,GJ,F8,Fk];norm_cast
 have bv (C:_f E q n) (N:E3) (hN:1<=N) :
   |(GQ (a8 C N):E0) - κ*N|<=max (B_ray C) 0*(N:E0)^(1 - (Fl E1 E:E0)⁻¹):=
  (hB_ray C N (by exact_mod_cast hN)).trans (FY (LV _ _) (G2 (FR _) _))
 have ah (N:E3) (hN:1<=N) :
   |(∑ k∈Ln 1 N,(GQ (a4 k):E0)) - ((Fa (_f E q n):E0)*κ)*N|<=
    ag*(N:E0)^(1 - (Fl E1 E:E0)⁻¹):=by
  rw[show ∑ k∈Ln 1 N,(GQ (a4 k):E0)=∑ C:_f E q n,(GQ (a8 C N):E0) by
    simpa [af,c6,Complex.re_sum] using Fh Complex.re (aw 0 N),
   show ((Fa (_f E q n):E0)*κ)*N=∑ _C:_f E q n,κ*N by simp[F0],
   <- GX,H6]
  exact(Rq _ _).trans (H5 fun C _=>bv C N hN)
 have b8 (c:D) (hc:c≠0) (N:E3) (hN:1<=N) :
   ‖∑ k∈Ln 1 N,a c k‖<=ag*(N:E0)^(1 - (Fl E1 E:E0)⁻¹):=by
  rw[aw c N,<- Rb (∑ C:_f E q n,_),
   <- (by rw[<- GR,cg c hc,mul_zero]:∑ C:_f E q n,((κ*N:E0):E4)*χ c (a9 C)=0),
   <- GX,H6]
  refine(Ny _ _).trans (H5 fun C _=>?_)
  rw[show (GQ (a8 C N):E4)*χ c (a9 C) - ((κ*N:E0):E4)*χ c (a9 C)=
    (((GQ (a8 C N):E0) - κ*N:E0):E4)*χ c (a9 C) by push_cast;ring,
   HF,norm_real,Hc,w,F8]
  exact bv C N hN
 have cw:(fun N:E3=>∑ k∈Ln 1 N,(GQ (a4 k):E0))=O[Yl] fun N:E3=>(N:E0)^(1:E0):=by
  refine O5.mpr ⟨(Fa (_f E q n):E0)*κ+ag,?_⟩
  filter_upwards [QA 1] with N hN
  have h1:=(abs_le.mp (ah N hN)).2
  have ei:(N:E0)^(1 - (Fl E1 E:E0)⁻¹)<=N:=by
   have de:(0:E0) < Fl E1 E:=HI.mpr (by omega)
   exact(H_ (by exact_mod_cast hN) (by linarith [inv_pos.mpr de])).trans_eq (RN _)
  rw[GE (MX fun _ _=>FR _),RN,GE (FR _)];nlinarith
 have ap (c:D) (s:E0) (hs:1 < s):WS (a c) (s:E4):=
  LSeriesSummable_of_sum_norm_bigO (r:=1) ((XL Yl fun N=>by
   rw[GE (MX fun _ _=>Go _),GE (MX fun _ _=>FR _)]
   exact H5 fun k _=>(Ny _ _).trans_eq (by simp[w,Fk])).trans cw)
   IF (by simpa using hs)
 let eI:_a E q ≃ Σ k:E3,a4 k:=
  {toFun:=fun I=>⟨E6 I.1,⟨I,rfl⟩⟩,invFun:=fun p=>p.2.1
   left_inv:=fun _=>rfl,right_inv:=fun ⟨_,_,rfl⟩=>rfl}
 have e (s:E0) (hs:1 < s):HY (fun I:_a E q=>nr I s):=by
  have e8:HY (fun k:E3=>(GQ (a4 k):E0)*(k:E0)^(-s)):=
   (ap 0 s hs).norm.congr fun k=>by
    rcases k with _ | k
    ·simp[LSeries.term_zero,Real.zero_rpow (by linarith:-s≠0)]
    ·rw[LSeries.term_of_ne_zero (PD k),af,Oj,norm_real,GE (FR _),norm_natCast_cpow_of_pos (QE k),Ym,Nz,<- XM (FR _)]
  have cc:HY (fun p:Σ k:E3,a4 k=>nr p.2.1 s):=
   (R3 fun _=>G2 (FR _) _).mpr
    ⟨fun _=>IR (O2 _),e8.congr fun k=>by
     have :∑ x:a4 k,nr x.1 s=(GQ (a4 k):E0)*(k:E0)^(-s):=by rw[FU rfl fun x _=>show nr x.1 s=(k:E0)^(-s) by dsimp only [nr];rw[x.2],G1,GU,GJ,Fk]
     rw[Pj];exact this.symm⟩
  exact(cc.comp_injective eI.injective).congr fun _=>rfl
 have ai (c:D) (s:E0) (hs:1 < s):HL (a c) (s:E4)=∑' I:_a E q,z c s I:=by
  have da:HY (z c s):=Jz (e s hs) fun I =>
   (_p (w c (Φ I)) (FR _) _).le
  rw[<- MN eI.symm];change _=∑' p:(Σ k:E3,a4 k),(z c s ∘ eI.symm) p
  rw[(da.comp_injective eI.symm.injective).tsum_sigma'
   (fun _=>IR (O2 _))]
  unfold HL;refine MA fun k=>?_
  rcases k with _ | k
  ·have :Zp (a4 0):=⟨fun ⟨I,h0⟩=>_b hq I (H4.mp h0)⟩;simp[LSeries.term_zero]
  ·rw[Pj,LSeries.term_of_ne_zero (PD k),TU];refine FU rfl fun I _=>?_;dsimp only [K4,eI,TV,z,nr];rw[I.2,Nz,<- cpow_neg,WB (FR _),ofReal_neg];norm_cast
 let a2:={b:_a E q // b.1.IsPrime};let a0 (c:D) (s:E0) (b:a2) (m:E3):E4:=z c s b.1^(m+1) / ((m+1:E3):E4);let i (c:D) (s:E0):E4:=∑' b:a2,∑' m:E3,a0 c s b m;have ay (c:D) (s:E0) (hs:1 < s):=Cj E hq ((χ c).comp Φ) (fun I=>w c (Φ I)) hs (e s hs);have j (c:D) (s:E0) (hs:1 < s) (b:a2) : HY (fun m=>‖a0 c s b m‖)/\∑' m,‖a0 c s b m‖<=2*nr b.1 s:=(ay c s hs).1 b;have ak (c:D) (s:E0) (hs:1 < s):HY (fun b=>‖∑' m,a0 c s b m‖):=(ay c s hs).2.1;have au (c:D) (s:E0) (hs:1 < s):HL (a c) (s:E4)=exp (i c s):=(ai c s hs).trans (ay c s hs).2.2
 have bx (s:E0) (hs:1 < s):1<=∏ c:D,‖HL (a c) (s:E4)‖:=by
  rw[<- Wg,show ∏ c:D,HL (a c) (s:E4)=exp (∑ c:D,i c s) by
   rw[exp_sum];exact Fu rfl fun c _=>au c s hs,norm_exp]
  refine Real.one_le_exp ?_
  rw[show ∑ c:D,i c s=∑' b:a2,∑ c:D,∑' m:E3,a0 c s b m from
    (OI fun c _=>(ak c s hs).of_norm).symm,
   re_tsum (Jz (YG fun c _=>ak c s hs) fun _=>Ny _ _)]
  refine WC fun b=>?_;rw[<- OI fun c _=>(j c s hs b).1.of_norm,re_tsum (YG fun c _=>(j c s hs b).1.of_norm)];refine WC fun m=>?_
  have dl:∑ c:D,a0 c s b m=
    (∑ c:D,χ c (Φ b.1^(m+1)))*(((nr b.1 s^(m+1) / ((m+1:E3):E0)):E0):E4):=by
   dsimp only [a0,z];rw[<- TU,H6,Nz,H6];refine FU rfl fun c _=>?_;rw[F9,Fn,<- Xs];push_cast;ring
  rw[dl,c4];split_ifs
  ·rw[<- Xv,<- ofReal_mul,Ym];positivity
  ·simp
 let v:E0:=(Fa (_f E q n):E0)*κ;have b9:0 < v:=W3 (HI.mpr Fintype.card_pos) cp
 have bf:VO (fun s:E0=>(s - 1)*HL (a 0) (s:E4)) (𝓝[>] 1) (𝓝 (v:E4)):=by
  have cf:VO (fun N:E3=>(∑ k∈Ln 1 N,(GQ (a4 k):E0)) / N) Yl (𝓝 v):=by
   rw[KE];intro ε ec
   have db:VO (fun N:E3=>ag*(N:E0)^(-(Fl E1 E:E0)⁻¹)) Yl (𝓝 0):=by
    simpa using ((tendsto_rpow_neg_atTop (inv_pos.mpr (by positivity:(0:E0) < Fl E1 E))).comp
                                                          tendsto_natCast_atTop_atTop).const_mul ag
   obtain⟨e4,dg⟩:=KE.mp db ε ec;refine⟨max e4 1,fun N hN=>?_⟩;have eb:1<=N:=(NQ _ _).trans hN
   have an:(0:E0) < N:=HI.mpr (by omega)
   rw[Jj,div_sub' an.ne',VJ,I1 an,Ft (N:E0) v];have du:=dg N ((LV _ _).trans hN);rw[Jj,Rb,MP (My b6 (G2 an.le _))] at du
   calc
    _<=ag*(N:E0)^(1 - (Fl E1 E:E0)⁻¹) / N:=Iy (ah N eb) an.le
    _=ag*(N:E0)^(-(Fl E1 E:E0)⁻¹):=by rw[X_,Real.rpow_sub an,RN,div_div,Ft ((N:E0)^_),<- div_div,SB an.ne',YH,<- XM an.le]
    _ < ε:=du
  exact(LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg
   (fun k=>(GQ (a4 k):E0)) cf (fun _=>FR _)).congr fun s =>
   Fh _ ((LSeries_congr fun {k} _=>(af k).symm) (s:E4))
 obtain⟨aa,b1,hL0_near⟩:∃ aa:E0,0 < aa/\aa<=1/\∀ s:E0,1 < s->s < 1+aa ->
   v / 2<=((s - 1)*HL (a 0) (s:E4)).re/\‖(s - 1)*HL (a 0) (s:E4)‖<=2*v:=by
  obtain⟨δ,ea,dj⟩:=Metric.tendsto_nhdsWithin_nhds.mp bf (v / 2) (Xt b9);refine⟨min δ 1,Wf ea Wz,LU _ _,fun s a3 av=>?_⟩
  have e9:‖(s - 1)*HL (a 0) (s:E4) - (v:E4)‖ < v / 2:=by simpa [Mx] using dj a3 (by rw[Jj,I1 (sub_pos.mpr a3)];exact Ix (by linarith) (Nv _ _))
  have ce:|((s - 1)*HL (a 0) (s:E4)).re - v| < v / 2:=by have h1:=Xw ((s - 1)*HL (a 0) (s:E4) - v);simp only [sub_re,Ym] at h1;linarith
  have h1:=NU ((s - 1)*HL (a 0) (s:E4)) (v:E4);rw[norm_real,GE b9.le] at h1
  exact⟨by linarith [(abs_lt.mp ce).1],by linarith⟩
 choose d C_lip hC_lip_nn ab using fun c:{c:D // c≠0} =>
  Bk cz b6 (b8 c.1 c.2) (ap c.1)
 have b2 (c:{c:D // c≠0}):VO (fun s:E0=>HL (a c.1) (s:E4)) (𝓝[>] 1) (𝓝 (d c)):=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero' (Eventually.of_forall fun _=>Go _)
   (eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset (Iio_mem_nhds one_lt_two) fun s av a3=>ab c s a3 (le_of_lt av)))
   (by simpa using (((continuous_id.sub (continuous_const (y:=(1:E0)))).tendsto (1:E0)).mono_left nhdsWithin_le_nhds).const_mul (C_lip c))
 have bn (c:{c:D // c≠0}):d ⟨-c.1,fun h=>c.2 (neg_eq_zero.mp h)⟩=star (d c):=by
  let c':{c:D // c≠0}:=⟨-c.1,fun h=>c.2 (neg_eq_zero.mp h)⟩
  refine UG (b2 c') ((continuous_star.continuousAt.tendsto.comp (b2 c)).congr'
   (eventually_nhdsWithin_of_forall fun s hs=>?_))
  dsimp only [K4];rw[ai c'.1 s hs,ai c.1 s hs];change NA E4 _=_
  rw[conj_tsum];exact MA fun I=>by
   dsimp only [z];rw[Ff,conj_ofReal,<- Qk,cy]
 have a5 (a6:{c:D // c≠0}):d a6≠0:=by
  intro cq;let ac:{c:D // c≠0}:=⟨-a6.1,fun h=>a6.2 (neg_eq_zero.mp h)⟩
  have dc:d ac=0:=by rw[bn a6,cq,star_zero]
  let bz (c:D):E0:=if hc:c=0 then 1 else ‖d ⟨c,hc⟩‖+C_lip ⟨c,hc⟩+1
  have bj (c:D):1<=bz c:=by
   dsimp only [bz];split_ifs with hc;· exact MW
   ·linarith [Go (d ⟨c,hc⟩),hC_lip_nn ⟨c,hc⟩]
  let ao:E0:=∏ c:D,bz c;let a1:E0:=(2*v)*C_lip a6*C_lip ac*ao
  have c2:0<=a1:=by
   have:=hC_lip_nn a6;have:=hC_lip_nn ac
   have :0<=ao:=QT fun c _=>by linarith [bj c]
   positivity
  let s:E0:=1+min (aa / 2) ((2*(a1+1))⁻¹)
  have a3:1 < s:=by linarith [Wf (Xt b1) (inv_pos.mpr (by linarith:(0:E0) < 2*(a1+1)))]
  have dh:s < 1+aa:=by linarith [Nv (aa / 2) ((2*(a1+1))⁻¹)]
  have av:s<=2:=by linarith [hL0_near.1]
  let R:HK D:=(((FN:HK D).erase 0).erase a6.1).erase ac.1
  have bg:∏ c:D,‖HL (a c) (s:E4)‖=
    ‖HL (a 0) (s:E4)‖*(‖HL (a a6.1) (s:E4)‖*(‖HL (a ac.1) (s:E4)‖*
     ∏ c∈R,‖HL (a c) (s:E4)‖)):=by
   rw[<- In _ _ (Fx (0:D)),<- In _ _ (Ir.mpr ⟨a6.2,Fx _⟩),<- In _ _ (Ir.mpr ⟨d4 a6.1 a6.2,Ir.mpr ⟨ac.2,Fx _⟩⟩)]
  have e0:‖HL (a 0) (s:E4)‖<=(2*v) / (s - 1):=by
   have h1:=(hL0_near.2 s a3 dh).2
   rw[show (s:E4) - 1=((s - 1:E0):E4) by push_cast;rfl,HF,norm_real,GE (by linarith)] at h1
   exact(le_div_iff₀' (sub_pos.mpr a3)).mpr h1
  have cd:∏ c∈R,‖HL (a c) (s:E4)‖<=ao:=by
   refine(N2 (g:=bz) (fun _ _=>Go _) fun c hc_mem=>?_).trans ?_
   ·have bm:c≠0:=(Ir.mp (Ir.mp (Ir.mp hc_mem).2).2).1;dsimp only [bz];rw[S6 bm];have h1:=ab ⟨c,bm⟩ s a3 av;have h2:=NU (HL (a c) (s:E4)) (d ⟨c,bm⟩)
    have h3:=S9 (hC_lip_nn ⟨c,bm⟩) (by linarith:s - 1<=1)
    linarith
   ·rw[show ao=(∏ c∈FN \ R,bz c)*(∏ c∈R,bz c) from (Finset.prod_sdiff (Mu R)).symm]
    exact PA (QT fun c _=>by linarith [bj c])
     (Finset.one_le_prod fun c _=>bj c)
  have e3:∏ c:D,‖HL (a c) (s:E4)‖<=a1*(s - 1):=by
   rw[bg,show a1*(s - 1)=((2*v) / (s - 1))*((C_lip a6*(s - 1))*((C_lip ac*(s - 1))*ao)) by
    dsimp only [a1];field_simp [sub_ne_zero.mpr a3.ne']]
   refine Jr e0 (Jr (by simpa [cq] using ab a6 s a3 av)
                        (Jr (by simpa [dc] using ab ac s a3 av) cd (QT fun _ _=>Go _)
                        (My (hC_lip_nn ac) (by linarith)))
                        (by positivity) (My (hC_lip_nn a6) (by linarith))) (by positivity) (by positivity)
  have dn:a1*(s - 1) < 1:=
   calc
    a1*(s - 1)<=a1*(2*(a1+1))⁻¹:=
      Fv (by linarith [LU (aa / 2) ((2*(a1+1))⁻¹)]) c2
    _ < (a1+1)*(2*(a1+1))⁻¹:=SC (by linarith) (inv_pos.mpr (by linarith))
    _=1 / 2:=by field_simp [show a1+1≠0 by linarith]
    _ < 1:=by norm_num
  linarith [bx s a3]
 have bq (c:D):Pk (fun s:E0=>i c s) (QD 1):=by
  intro ds cs;let al:E0:=(1+ds) / 2
  have bi:1 < al:=by dsimp only [al];linarith [YP.mp cs]
  have c5 (b:a2) {s:E0} (hs:al<=s):nr b.1 s<=nr b.1 al:=
   H_ (by exact_mod_cast (by have:=_r hq b.2;omega:1<=E6 b.1.1))
    (neg_le_neg hs)
  have bs:Pk (fun s:E0=>i c s) (Zj al):=by
   refine VP (u:=fun b:a2=>2*nr b.1 al) (fun b=>?_)
    (((e al bi).comp_injective HC).mul_left 2) (fun b s hs=>?_)
   ·have dm:nr b.1 al<=2⁻¹:=Aq (_r hq b.2) bi.le
    refine VP (u:=fun m:E3=>nr b.1 al^(m+1)) (fun m=>?_)
     ((MM (G2 (FR _) _) (by linarith)).mul_left _ |>.congr
                            fun m=>by rw[HR]) (fun m s hs=>?_)
    ·refine ContinuousOn.div_const (ContinuousOn.pow (continuousOn_const.mul (continuous_ofReal.comp_continuousOn
      fun s _=>((Real.continuousAt_const_rpow (by have:=_r hq b.2;positivity)).comp
                                                  continuous_neg.continuousAt).continuousWithinAt)) _) _
    ·dsimp only [a0];rw[Oj,Lx,_p (w _ _) (FR _),LM]
     exact(Ua (by positivity) (by exact_mod_cast QE m)).trans
      (JR (G2 (FR _) _) (c5 b hs) _)
   ·have a3:1 < s:=Ix bi hs;have h1:=(J6 (j c s a3 b).1).trans (j c s a3 b).2;linarith [c5 b hs]
  exact(bs.continuousAt (Ici_mem_nhds (by dsimp only [al];linarith [YP.mp cs]))).continuousWithinAt
 have bl (c:{c:D // c≠0}):∃ (ax Cc:E0),0 < ax/\∀ s:E0,1 < s->s<=1+ax ->
   ‖i c.1 s‖<=Cc:=by
  let ax:E0:=min (1 / 2) (‖d c‖ / (2*(C_lip c+1)))
  have bb:0 < ax:=Wf (by norm_num) (div_pos (norm_pos_iff.mpr (a5 c)) (by linarith [hC_lip_nn c]))
  let b0 (s:E0):E4:=i c.1 s - log (HL (a c.1) (s:E4) / d c) - log (d c)
  have bh (s:E0) (hs:s∈PR 1 (1+ax)):‖HL (a c.1) (s:E4) / d c - 1‖<=1 / 2:=by
   have av:s<=2:=by linarith [hs.2,Nv (1 / 2:E0) (‖d c‖ / (2*(C_lip c+1)))]
   rw[Ud (a5 c),Oj]
   calc
    ‖HL (a c.1) (s:E4) - d c‖ / ‖d c‖
     <=(C_lip c*(s - 1)) / ‖d c‖:=Iy (ab c s hs.1 av) (Go _)
    _<=((C_lip c+1)*(‖d c‖ / (2*(C_lip c+1)))) / ‖d c‖:=by
      refine Iy (Jr (by linarith)
                        (by linarith [hs.2,LU (1 / 2:E0) (‖d c‖ / (2*(C_lip c+1)))])
                        (by linarith [hs.1]) (by linarith [hC_lip_nn c])) (Go _)
    _=1 / 2:=by
      have :C_lip c+1≠0:=by linarith [hC_lip_nn c]
      have :‖d c‖≠0:=norm_ne_zero_iff.mpr (a5 c);field_simp
  have ct (s:E0) (hs:s∈PR 1 (1+ax)):HL (a c.1) (s:E4) / d c∈slitPlane:=by left;have h1:=(Xw (HL (a c.1) (s:E4) / d c - 1)).trans (bh s hs);simp only [sub_re,one_re] at h1;linarith [(abs_le.mp h1).1]
  have ck:Pk (fun s:E0=>HL (a c.1) (s:E4)) (PR 1 (1+ax)):=(continuous_exp.comp_continuousOn ((bq c.1).mono fun _ hs=>hs.1)).congr fun s hs=>au c.1 s hs.1
  have cj:Pk b0 (PR 1 (1+ax)):=
   (((bq c.1).mono fun _ hs=>hs.1).sub fun s hs =>
    (continuousAt_clog (ct s hs)).comp_continuousWithinAt
     (f:=fun x:E0=>HL (a c.1) (x:E4) / d c) ((ck s hs).div_const _)).sub continuousOn_const
  have d0 (s:E0) (hs:s∈PR 1 (1+ax)):exp (b0 s)=1:=by
   dsimp only [b0];rw[exp_sub,exp_sub,<- au c.1 s hs.1,Zq (slitPlane_ne_zero (ct s hs)),Zq (a5 c)]
   have ef:HL (a c.1) (s:E4)≠0:=by rw[au c.1 s hs.1];exact exp_ne_zero _
   field_simp [a5 c,ef]
  have d2:=AB bb cj d0;refine⟨ax,‖b0 (1+ax)‖+‖log (d c)‖+1,bb,fun s a3 av=>?_⟩
  rw[show i c.1 s=b0 (1+ax)+log (d c)+log (HL (a c.1) (s:E4) / d c) by
   rw[<- d2 s ⟨a3,av⟩];dsimp only [b0];ring]
  have dr:=norm_log_one_add_half_le_self (bh s ⟨a3,av⟩);rw[T_] at dr;linarith [Mq (b0 (1+ax)+log (d c)) (log (HL (a c.1) (s:E4) / d c)),Mq (b0 (1+ax)) (log (d c)),bh s ⟨a3,av⟩]
 choose cv C_fn b7 hP_fn_bd using bl;have bk:HY (fun b:a2=>nr b.1 2):=(e 2 one_lt_two).comp_injective HC;let a7:E0:=2*∑' b:a2,nr b.1 2
 have bt (c:D) (s:E0) (hs:1 < s):‖i c s - ∑' b:a2,z c s b.1‖<=a7:=by
  have c1:HY (fun b:a2=>z c s b.1):=
   Jz ((e s hs).comp_injective HC) fun b =>
    (_p (w _ _) (FR _) _).le
  rw[show i c s - ∑' b:a2,z c s b.1=∑' b:a2,((∑' m:E3,a0 c s b m) - a0 c s b 0) by
   rw[<- (ak c s hs).of_norm.tsum_sub c1];exact MA fun _=>by simp[a0]]
  have bc (b:a2):‖(∑' m:E3,a0 c s b m) - a0 c s b 0‖<=2*nr b.1 2:=by
   rw[show (∑' m:E3,a0 c s b m) - a0 c s b 0=∑' m:E3,a0 c s b (m+1) by
    rw[(j c s hs b).1.of_norm.tsum_eq_zero_add];ring]
   obtain⟨ed,ee⟩:=A5 (w c (Φ b.1)) (G2 (FR _) _)
    (Aq (_r hq b.2) hs.le) 1
   refine((J6 ed).trans ee).trans (Fv ?_ zero_le_two);dsimp only [nr];rw[<- LK,<- PQ (FR _)]
   exact H_
    (by exact_mod_cast (by have:=_r hq b.2;omega:1<=E6 b.1.1)) (by push_cast;linarith)
  have c9:=IV (fun _=>Go _) bc (bk.mul_left 2);exact((J6 c9).trans (c9.tsum_le_tsum bc (bk.mul_left 2))).trans_eq (tsum_mul_left)
 let BadP:={b:a2 // ¬ Nat.Prime (E6 b.1.1)\/E6 b.1.1 ∣ B};have aj:HY (fun b:BadP=>(E6 b.1.1.1:E0)⁻¹):=Bs E hq hB;let ae:E0:=∑' b:BadP,(E6 b.1.1.1:E0)⁻¹
 let δ:E0:=(FN:HK (Option {c:D // c≠0})).inf' (by simp)
  (fun o=>match o with | none=>aa | some c=>cv c)
 have b7:0 < δ:=by rw[Finset.lt_inf'_iff];rintro (_ | c) _;exacts [b1,b7 c]
 have co:δ<=aa:=Xe _ (Fx none);have cr (c:{c:D // c≠0}):δ<=cv c:=Xe _ (Fx (some c))
 let ar:E0:=max |Hi (v / 2)| |Hi (2*v)|
 let ad:E0:=∑ c∈(FN:HK D).erase 0,if hc:c=0 then 0 else max (C_fn ⟨c,hc⟩) 0+a7+ae;refine⟨δ,(Fa Q:E0)⁻¹*(ar+a7+ae+ad),b7,fun g s a3 av=>?_⟩;let Good (b:a2):Prop:=Nat.Prime (E6 b.1.1)/\¬ (E6 b.1.1 ∣ B);let Fiber:={b:_a E q // b.1.IsPrime/\Nat.Prime (E6 b.1)/\¬ (E6 b.1 ∣ B)/\Φ b=g};have az:HY (fun b:a2=>nr b.1 s):=(e s a3).comp_injective HC;refine⟨(e s a3).comp_injective HC,?_⟩;let Fsum:E0:=∑' b:Fiber,nr b.1 s;let l (c:D):E4:=∑' b:{b:a2 // Good b},z c s b.1.1;have be (c:D):HY (fun b:{b:a2 // Good b}=>z c s b.1.1):=Jz (az.subtype _) fun b=>(_p (w _ _) (FR _) _).le
 have bw:∑ c:D,χ c g⁻¹*l c=((Fa Q:E0):E4)*(Fsum:E4):=by
  simp_rw[l,<- tsum_mul_left];rw[<- OI fun c _=>(be c).mul_left _]
  have d9 (b:{b:a2 // Good b}) :
    ∑ c:D,χ c g⁻¹*z c s b.1.1=if Φ b.1.1=g then ((Fa Q:E0):E4)*(nr b.1.1 s:E4) else 0:=by
   simp_rw[show ∀ c:D,χ c g⁻¹*z c s b.1.1=χ c (g⁻¹*Φ b.1.1)*(nr b.1.1 s:E4) from
    fun c=>by dsimp only [z];rw[<- F0,<- Ff],<- H6,c4]
   have dz:g⁻¹*Φ b.1.1=1↔Φ b.1.1=g:=inv_mul_eq_one.trans eq_comm
   by_cases eg:Φ b.1.1=g <;> simp[dz,eg]
  simp_rw[d9];rw[ofReal_tsum,<- tsum_mul_left]
  let dw:{b:{b:a2 // Good b} // Φ b.1.1=g} ≃ Fiber:=
   {toFun:=fun x=>⟨x.1.1.1,x.1.1.2,x.1.2.1,x.1.2.2,x.2⟩
    invFun:=fun x=>⟨⟨⟨x.1,x.2.1⟩,x.2.2.1,x.2.2.2.1⟩,x.2.2.2.2⟩
    left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  rw[<- MN dw,
   show (fun b:{b:a2 // Good b}=>if Φ b.1.1=g then ((Fa Q:E0):E4)*(nr b.1.1 s:E4) else 0)=
    RQ {b | Φ b.1.1=g} (fun b=>((Fa Q:E0):E4)*(nr b.1.1 s:E4)) by ext;simp[RQ],
   <- VM]
  rfl
 have am (c:D):‖i c s - l c‖<=a7+ae:=by
  have c1:HY (fun b:a2=>z c s b.1):=Jz az fun b=>(_p (w _ _) (FR _) _).le;have c3:(∑' b:a2,z c s b.1) - l c=∑' b:{b:a2 // ¬ Good b},z c s b.1.1:=sub_eq_of_eq_add' (Am Good c1).symm
  have cn:‖∑' b:{b:a2 // ¬ Good b},z c s b.1.1‖<=ae:=by
   let dq:{b:a2 // ¬ Good b} ≃ BadP:=Equiv.subtypeEquivRight fun _=>by dsimp only [Good];tauto
   rw[<- MN dq.symm]
   have ca (b:BadP):‖z c s b.1.1‖<=(E6 b.1.1.1:E0)⁻¹:=by
    rw[_p (w _ _) (FR _),<- Vn]
    exact H_
     (by exact_mod_cast (by have:=_r hq b.1.2;omega:1<=E6 b.1.1.1)) (by linarith)
   have c7:=IV (fun _=>Go _) ca aj;exact(J6 c7).trans (c7.tsum_le_tsum ca aj)
  calc
   ‖i c s - l c‖=‖(i c s - ∑' b:a2,z c s b.1)+((∑' b:a2,z c s b.1) - l c)‖:=by rw[sub_add_sub_cancel]
   _<=‖i c s - ∑' b:a2,z c s b.1‖+‖(∑' b:a2,z c s b.1) - l c‖:=Mq _ _
   _<=a7+ae:=OB (bt c s a3) (c3 ▸ cn)
 have d8:‖i 0 s - (Hi ((s - 1)⁻¹):E4)‖<=ar:=by
  have d6:(i 0 s).im=0:=by
   dsimp only [i];rw[im_tsum (ak 0 s a3).of_norm];refine(MA fun b=>?_).trans tsum_zero;rw[im_tsum (j 0 s a3 b).1.of_norm]
   exact(MA fun m=>by
    dsimp only [a0,z];rw[c6,F7,<- Xs,<- Xv,<- ofReal_div,ofReal_im]).trans tsum_zero
  have cl:=hL0_near.2 s a3 (Ix av (by linarith [co]))
  have aq:0 < s - 1:=sub_pos.mpr a3
  have ba:‖(s - 1)*HL (a 0) (s:E4)‖=(s - 1)*‖HL (a 0) (s:E4)‖:=by rw[show (s:E4) - 1=((s - 1:E0):E4) by push_cast;rfl,HF,norm_real,GE aq.le]
  have bd:v / 2*(s - 1)⁻¹<=‖HL (a 0) (s:E4)‖:=by rw[mul_inv_le_iff₀ aq];linarith [cl.1.trans (re_le_norm _),ba]
  have ch:‖HL (a 0) (s:E4)‖<=2*v*(s - 1)⁻¹:=by rw[le_mul_inv_iff₀ aq];linarith [cl.2,ba]
  have bo:0 < v / 2*(s - 1)⁻¹:=by positivity
  rw[show i 0 s - (Hi ((s - 1)⁻¹):E4)=(((i 0 s).re - Hi ((s - 1)⁻¹):E0):E4) from
    YO (by simp) (by simp[d6]),norm_real,Hc,
   show (i 0 s).re=Hi ‖HL (a 0) (s:E4)‖ by rw[au 0 s a3,norm_exp,Yt],Xq]
  constructor
  ·have h1:=Tk bo bd
   rw[Vq (by positivity) (Uc aq.ne')] at h1
   linarith [neg_abs_le (Hi (v / 2)),LV |Hi (v / 2)| |Hi (2*v)|]
  ·have h1:=Tk (bo.trans_le bd) ch
   rw[Vq (by positivity) (Uc aq.ne')] at h1
   linarith [WA (Hi (2*v)),NQ |Hi (v / 2)| |Hi (2*v)|]
 have b4:(0:E0) < Fa Q:=HI.mpr Fintype.card_pos
 have b3:‖((Fa Q:E0):E4)*(Fsum:E4) - (Hi ((s - 1)⁻¹):E4)‖<=
   ar+a7+ae+ad:=by
  rw[<- bw,<- LN _ _ (Fx (0:D)),c6,F7,
   show l 0+(∑ c∈(FN:HK D).erase 0,χ c g⁻¹*l c) - (Hi ((s - 1)⁻¹):E4)=(i 0 s - (Hi ((s - 1)⁻¹):E4))+(l 0 - i 0 s)+
    ∑ c∈(FN:HK D).erase 0,χ c g⁻¹*l c by ring]
  have h2:‖∑ c∈(FN:HK D).erase 0,χ c g⁻¹*l c‖<=ad:=by
   refine(Ny _ _).trans (H5 fun c hc_mem=>?_);have bm:c≠0:=(Ir.mp hc_mem).1;rw[S6 bm,HF,w,F7];have di:=P9 (i c s) (i c s - l c);rw[T9] at di
   linarith [am c,(hP_fn_bd ⟨c,bm⟩ s a3 (by linarith [cr ⟨c,bm⟩])).trans (LV _ (0:E0))]
  have h0:=Mq (i 0 s - (Hi ((s - 1)⁻¹):E4)) (l 0 - i 0 s);rw[S_ (l 0)] at h0
  linarith [Mq ((i 0 s - (Hi ((s - 1)⁻¹):E4))+(l 0 - i 0 s))
   (∑ c∈(FN:HK D).erase 0,χ c g⁻¹*l c),d8,am 0]
 rw[<- ofReal_mul,<- UV,norm_real,Hc] at b3;change |Fsum - (Fa Q:E0)⁻¹*Hi ((s - 1)⁻¹)|<=_
 calc
  |Fsum - (Fa Q:E0)⁻¹*Hi ((s - 1)⁻¹)|
   =|(Fa Q:E0)*Fsum - Hi ((s - 1)⁻¹)| / Fa Q:=by rw[<- I1 b4,<- VJ,W2,I1 b4,P_ _ b4.ne',Rd]
  _<=(ar+a7+ae+ad) / Fa Q:=Iy b3 b4.le
  _=(Fa Q:E0)⁻¹*(ar+a7+ae+ad):=Rd _ _
end OddRayDensityMain
end
lemma Bm (x:E2) (n:E3) :
  ∃ d t:E2,(∑ i∈Fm n,x^i)=n+(x - 1)*d /\
   2*d=n*((n:E2) - 1)+(x - 1)*t:=by
 induction n with
 | zero=>exact⟨0,0,by simp,by simp⟩
 | succ n ih =>
  obtain⟨d,t,h,e⟩:=ih;refine⟨n+x*d,t+2*d,?_,?_⟩
  ·rw[geom_sum_succ,h,Oe];ring
  ·rw[Oe];linear_combination e
lemma B_ {p q:E3} (b:p.Prime) (f:Odd q)
  {x y:E2} (e:x^p - y^q=1) (h:¬ (p:E2) ∣ y) :
  ∃ a:E2,x - 1=a^q:=by
 obtain⟨d,_,j,_⟩:=Bm x p
 have c:(x - 1)*(∑ i∈Fm p,x^i)=y^q:=by rw[QM];linear_combination e
 have g:¬ (p:E2) ∣ x - 1:=by
  intro k
  exact h ((H0.mp b).dvd_of_dvd_pow (c ▸
   (FL k (∑ i∈Fm p,x^i))))
 apply Int.eq_pow_of_mul_eq_pow_odd_left _ f c;rw[j];exact((H0.mp b).irreducible.coprime_iff_not_dvd.mpr g).symm.add_mul_left_right d
lemma factors {p q:E3} (k:p.Prime) (op:Odd p) (m:q.Prime) (o:Odd q)
  {x y:E2} (e:x^p - y^q=1) (h:(p:E2) ∣ y) :
  (∃ a:E2,x - 1=(p:E2)^(q - 1)*a^q) /\
  ∃ u:E2,(∑ i∈Fm p,x^i)=p*u^q:=by
 have :Fact p.Prime:=⟨k⟩
 have h1:(p:E2) ∣ x - 1:=by
  have he:x^p ≡ x [ZMOD p]:=by rw[<- QF,NK];exact XN _
  rw[<- Ia];apply Int.ModEq.trans _ he
  rw[Ia,show x^p - 1=y^q by linear_combination e]
  exact dvd_pow h m.ne_zero
 obtain⟨r,j⟩:=h1;obtain⟨d,t,v,ht⟩:=Bm x p
 have pd:(p:E2) ∣ d:=by
  apply(OJ.mpr (show Odd (p:E2) by exact_mod_cast op)).dvd_of_dvd_mul_left
  rw[ht,j]
  exact⟨(p:E2) - 1+r*t,by ring⟩
 obtain⟨w,hw⟩:=pd;let f:=1+r*d
 have l:(∑ i∈Fm p,x^i)=p*f:=by
  rw[v,j]
  unfold f
  ring
 have n:F_ (p:E2) f:=⟨-r*w,1,by unfold f;rw[hw];ring⟩
 have c:F_ r f:=⟨-d,1,by unfold f;ring⟩
 have g:F_ ((x - 1)*p) f:=by rw[j];exact(n.mul_left c).mul_left n
 have z:(x - 1)*p*f=y^q:=by rw[F0,<- l,QM];linear_combination e
 obtain⟨⟨b,hb⟩,⟨u,hu⟩⟩:=MD g o z
 refine⟨?_,⟨u,by rw[l,hu]⟩⟩
 have pb:(p:E2) ∣ b:=(H0.mp k).dvd_of_dvd_pow
  (show (p:E2) ∣ b^q by rw[<- hb];exact JH _ _)
 obtain⟨a,s⟩:=pb
 refine⟨a,Gy (show (p:E2)≠0 by exact_mod_cast k.ne_zero) ?_⟩
 rw[hb,s,F9,NB,<- Gu,FH m.pos]
lemma gap {a b k:E3} (e:1<=a) (c:a < b) (d:2<=k) :
  a^k+2 < b^k:=by
 induction k,d using PF with
 | base=>nlinarith [show a+1<=b from c]
 | succ k d ih =>
  rw[Gu,Gu];nlinarith [Ga (a^k) c.le]
lemma Du {x m:E3} (e:2<=x) (g:2<=m) :
  ∃ a p:E3,2<=a/\p.Prime/\x^m=a^p:=by
 obtain⟨p,c,d,b⟩:=RR (show m≠1 by omega)
 have f:d≠0:=by rintro rfl;simp at b;omega
 refine⟨x^d,p,e.trans ?_,c,?_⟩
 ·simpa using Hd (show 0 < x by omega) (show 1<=d by omega)
 ·rw[b,Vr,FE]
lemma ES
  (c:∀ a b q:E3,2<=a->2<=b->q.Prime->Odd q ->a^2+1=b^q->False)
  (BQ:∀ a b p:E3,2<=a->2<=b->p.Prime->Odd p ->a^p+1=b^2->a^p=8)
  (d:∀ (p q:E3) (x y:E2),p.Prime->q.Prime->Odd p->Odd q->q < p ->x≠0->y≠0->x^p - y^q=1->False)
  (x m y n:E3) (s:2<=x) (r:2<=m) (o:2<=y) (u:2<=n)
  (eq:x^m+1=y^n):x^m=8/\y^n=9:=by
 obtain⟨a,p,j,i,h⟩:=Du s r;obtain⟨b,q,l,g,k⟩:=Du o u;rw[h,k] at eq ⊢
 by_cases same:p=q
 ·subst q
  have t:a < b:=by
   by_contra! he
   have:=H3 he p;omega
  have:=gap (by omega) t i.two_le
  omega
 rcases i.eq_two_or_odd with rfl | op
 ·exact(c a b q j l g (g.odd_of_ne_two (SK same)) eq).elim
 have op:=Io.mpr op
 rcases g.eq_two_or_odd with rfl | f
 ·have:=BQ a b p j l i op eq;omega
 have f:=Io.mpr f
 have e:(a:E2)^p+1=(b:E2)^q:=by exact_mod_cast eq
 exfalso
 rcases Pl same with lt | gt
 ·exact d q p b a g i f op lt (by omega) (by omega) (by linarith)
 ·apply d p q (-a) (-b) i g op f gt (by omega) (by omega)
  rw[op.neg_pow,f.neg_pow];linarith
lemma Ez {q:E3} (c:q.Prime) (b:Odd q) (y:E2)
  (h:y≠0) (d:y≠-1):y^q+1 < (y+1)^q:=by
 have a (t:E3) (ht:1<=t):(t:E2)^q+1 < (t+1:E2)^q:=by
  have :t^q+2 < (t+1)^q:=gap ht (R5 t) c.two_le
  exact_mod_cast (show t^q+1 < (t+1)^q by omega)
 rcases Pl h with hy | hy
 ·let t:=(-y-1).toNat
  have z:y=-((t:E2)+1):=by unfold t;omega
  have w:y+1=-(t:E2):=by omega
  rw[w,z,b.neg_pow,b.neg_pow]
  have:=a t (by unfold t;omega)
  linarith
 ·simpa [K6 hy.le] using a y.toNat (by omega)
lemma Df {p q:E3} (op:Odd p) (c:Odd q) (lt:q < p)
  (b:E2) (g:b≠0):(b^q - 1)^p<=(b^p - 1)^q:=by
 let d:=p - q;have e:q+d=p:=Nat.add_sub_of_le lt.le
 rcases Pl g with hn | hp
 ·let a:=-b
  have f:1<=a:=by unfold a;omega
  have j:1<=a^d:=NC f;have i:1<=a^q:=NC f
  have h:(a^p+1)^q<=(a^q+1)^p:=by
   calc
    _<=((a^q+1)*a^d)^q:=by apply c.strictMono_pow.monotone;rw[S7,<- G0,e,F7];linarith
    _=(a^q+1)^q*(a^q)^d:=by rw[F9,Hu a d q]
    _<=(a^q+1)^q*(a^q+1)^d:=by exact Fv (JR (by omega) (by omega) _) (by positivity)
    _=_:=by rw[<- G0,e]
  rw[show b=-a by unfold a;ring,op.neg_pow,c.neg_pow,
   show -a^q - 1=-(a^q+1) by ring,show -a^p - 1=-(a^p+1) by ring,
   op.neg_pow (a^q+1),c.neg_pow (a^p+1)]
  exact neg_le_neg h
 ·have k:1<=b^d:=NC (by omega)
  have l:1<=b^q:=NC (by omega)
  calc
   _=(b^q - 1)^q*(b^q - 1)^d:=by rw[<- G0,e]
   _<=(b^q - 1)^q*(b^q)^d:=by
    exact Fv (JR (by omega) (by omega) _)
     (OD (by omega) _)
   _=((b^q - 1)*b^d)^q:=by rw[F9,Hu b d q]
   _<=_:=by apply c.strictMono_pow.monotone;rw[VQ,<- G0,e,F7];linarith
lemma Aa {p q:E3} {x y:E2} (op:Odd p) (a:Odd q)
  (e:x^p - y^q=1):(-y)^q - (-x)^p=1:=by
 rw[a.neg_pow,op.neg_pow];linarith
lemma AC {p q:E3} (m:p.Prime) (i:q.Prime) (op:Odd p)
  (a:Odd q) (lt:q < p) {x y:E2} (l:x≠0) (k:y≠0)
  (e:x^p - y^q=1):(q:E2) ∣ x:=by
 by_contra hn
 obtain⟨c,o⟩:=B_ i op (Aa op a e) (by simpa using hn)
 let b:=-c
 have g:b^p=y+1:=by unfold b;rw[op.neg_pow];linarith
 have d:y≠-1:=by
  intro h;rw[h,a.neg_pow,GM] at e
  exact Gb p l (by linarith)
 have n:b≠0:=by intro h;rw[h,LY m.ne_zero] at g;omega
 have j:x < b^q:=by apply op.pow_lt_pow.mp;rw[Hu,g];linarith [Ez i a y k d]
 have f:=op.strictMono_pow.monotone (show x<=b^q - 1 by omega)
 have h:=Df op a lt b n;rw[g,Ue] at h
 exact(show x^p<=y^q from f.trans h).not_gt (by linarith)
lemma DJ {p q n:E3} (b:p.Prime) (e:q.Prime) (lt:q < p)
  (i:0 < n) (v:E2) (h:(q:E2)^n ∣ v^p - 1):(q:E2)^n ∣ v - 1:=by
 have c:(v:Fi (q^n))^p=1:=by
  rw[<- NK,<- Yu (R:=Fi (q^n)),Of,IG]
  simpa using dvd_neg.mpr h
 let u:(Fi (q^n))ˣ:=⟨v,(v:Fi (q^n))^(p-1),
  by rw[<- HR,FH b.pos,c],
  by rw[<- Gu,FH b.pos,c]⟩
 have j:u^p=1:=Hr (by rw[GC];exact c)
 have a:p.Coprime (YQ (q^n)):=by
  rw[Pw e i]
  exact(((HW b e).mpr lt.ne').pow_right _).mul_right
   (b.coprime_iff_not_dvd.mpr (fun d =>
    (not_le.mpr (show q - 1 < p by omega)) (HM (by have:=e.two_le;omega) d)))
 have f:=Wl (Gn j)
  (Gn (ZMod.pow_totient u))
 rw[a.gcd_eq_one,Ng,orderOf_eq_one_iff] at f;have g:(1:Fi (q^n))=v:=Fh L8 f.symm;rw[<- Yu (R:=Fi (q^n)),Of,IG] at g;exact g
lemma Qa {p q:E3} (i:p.Prime) (f:q.Prime) (op:Odd p)
  (a:Odd q) (lt:q < p) {x y:E2} (m:x≠0) (u:y≠0)
  (e:x^p - y^q=1) :
  q^(p - 1)+q<=x.natAbs/\q^(p - 1)<=(y+1).natAbs:=by
 have j:3<=q:=by have:=f.two_le;rw[Io] at a;omega
 have r:=AC i f op a lt m u e
 obtain⟨⟨b,hb⟩,⟨v,hv⟩⟩:=factors f a i op (Aa op a e)
  (show (q:E2) ∣ -x by simpa)
 have hn:-y - 1≠0:=by
  intro h
  rw[show y=-1 by omega,a.neg_pow,GM] at e
  exact Gb p m (by linarith)
 have g:=QM (-y) q;rw[hv] at g
 have a1:q^(p - 1)<=(-y - 1).natAbs:=by
  have:=JF (show (q:E2)^(p - 1) ∣ -y - 1 from ⟨_,hb⟩) hn
  simpa [HU] using this
 have l:q^2<=q^(p - 1):=Hd f.pos (by omega)
 refine⟨?_,by omega⟩
 have k:v≠1:=by
  intro h;rw[h,GM,F8] at g
  have o:=Fh Za (show (-y)^q=(-y - 1)*q+1 by linarith)
  rw[HU,Int.natAbs_neg] at o
  have hs:y.natAbs^q<=(-y-1).natAbs*q+1:=by
   rw[o]
   have he:((-y-1)*(q:E2)).natAbs=(-y-1).natAbs*q:=by simp[TW]
   omega
  have a2:q+2<=y.natAbs:=by nlinarith [show (-y-1).natAbs<=y.natAbs+1 by omega]
  have h2:=Hd (show 0 < y.natAbs by omega) (show 2<=q by omega)
  nlinarith [Ib q (show (-y-1).natAbs<=y.natAbs+1 by omega)]
 obtain⟨d,t,s,ht⟩:=Bm (-y) q
 have z:(q:E2) ∣ d:=by
  apply(OJ.mpr (show Odd (q:E2) by exact_mod_cast a)).dvd_of_dvd_mul_left
  rw[ht,hb]
  exact M7 (JD _ _) (FL
   (FL (Gl _ (by omega)) _) _)
 obtain⟨w,hw⟩:=z
 have vd:(q:E2)^(p-1) ∣ v - 1:=by
  apply DJ i f lt (by omega)
  refine⟨b^p*w,Gx (show (q:E2)≠0 by omega) ?_⟩
  rw[NS,<- hv,s,hb,hw];ring
 have vb:=JF vd (sub_ne_zero.mpr k);rw[HU,Ja] at vb
 have xe:-x=q*b*v:=by
  apply op.pow_injective;change(-x)^p=((q:E2)*b*v)^p;have h:=Aa op a e;rw[hb] at g;rw[F9,F9]
  have c:(q:E2)^p=q^(p - 1)*(q:E2):=by rw[<- Gu,FH i.pos]
  rw[c];linear_combination -g - h
 have a0:q*v.natAbs<=x.natAbs:=by
  have:=JF (show (q:E2)*v ∣ -x from
   ⟨b,by rw[xe];ring⟩) (neg_ne_zero.mpr m)
  simpa [TW] using this
 have n:q^(p - 1)<=v.natAbs+1:=by omega
 nlinarith [Ga q n,Ga (q^(p-1)) j]
lemma _8 {R:Type} [CommRing R] [BinomialRing R] (r:R) (k:E3) :
  ((k:R)+1)*FV r (k+1)=FV r k*(r - k):=by
 simpa [Nat.choose_succ_self_right,GJ] using
  R6 r (Wm k)
lemma C_ {p q:E3} (b:q.Prime) (k:E3) :
  (q:E0)^k*k.factorial*FV ((p:E0) / q) k=
   ((∏ i∈Fm k,((p:E2) - q*i):E2):E0):=by
 have h:(q:E0)≠0:=by exact_mod_cast b.ne_zero
 induction k with
 | zero=>simp
 | succ k ih =>
  rw[J0,QG,<- ih,Lp,Gu];push_cast;have a:=_8 ((p:E0) / q) k;field_simp at a;linear_combination (q:E0)^k*k.factorial*a
lemma DE {p q d:E3} (k:E3) (g:q.Coprime d)
  (f:d ∣ k.factorial) :
  (d:E2) ∣ ∏ i∈Fm k,((p:E2) - q*i):=by
 obtain⟨u,v,j⟩:=g.isCoprime;let z:=u*(p:E2)
 have e:(p:E2) ≡ q*z [ZMOD d]:=by
  rw[Ia]
  exact⟨-v*p,by unfold z;linear_combination (p:E2)*j⟩
 have c (n:E3):(∏ i∈Fm n,((p:E2) - q*i)) ≡
   (q:E2)^n*((n.factorial:E2)*FV z n) [ZMOD d]:=by
  induction n with
  | zero=>simp
  | succ n ih =>
   rw[J0,Lp,Gu];push_cast;refine(ih.mul (e.sub (Int.ModEq.refl ((q:E2)*n)))).trans ?_;apply Fh (fun a:E2=>a % d);linear_combination -((q:E2)^n*q*n.factorial)*_8 z n
 have h:=Ia.mp (c k).symm
 have b:(d:E2) ∣ k.factorial:=by exact_mod_cast f
 exact(Ta (Gp (FL b _) _)).mp h
def _c (q k:E3):=k+k.factorial.factorization q
lemma Dy {p q:E3} (l:p.Prime) (b:q.Prime) (lt:q < p) (k:E3) :
  ∃ c:E2,(q:E0)^_c q k*FV ((p:E0) / q) k=c/\¬ (q:E2) ∣ c:=by
 let d:=k.factorial / q^k.factorial.factorization q;have f:q^k.factorial.factorization q*d=k.factorial:=LO _ _
 obtain⟨c,g⟩:=DE (p:=p) k (TX b (G6 k))
  (show d ∣ k.factorial from ⟨_,by rw[Ft,f]⟩)
 refine⟨c,?_,?_⟩
 ·have j:d≠0:=by
   intro e
   exact G6 k (by rw[<- f,e,mul_zero])
  apply Gx (show (d:E0)≠0 by exact_mod_cast j)
  have e:=C_ (p:=p) b k;change _=(d:E2)*c at g;rw[g,QG,IW,<- f,JZ,IG] at e;rw[_c,G0];linear_combination e
 ·intro h
  have m:¬ (q:E2) ∣ p:=by exact_mod_cast b.coprime_iff_not_dvd.mp ((HW b l).mpr lt.ne)
  have a (n:E3):¬ (q:E2) ∣ ∏ i∈Fm n,((p:E2) - q*i):=by
   induction n with
   | zero=>simpa [<- isUnit_iff_dvd_one] using (H0.mp b).not_isUnit
   | succ n ih =>
    rw[J0];intro o
    exact m ((Ta (JD (q:E2) (n:E2))).mp
     (((H0.mp b).dvd_or_dvd o).resolve_left ih))
  exact a k (g.symm ▸ Gp h d)
section
open Polynomial
variable {R:Type*} [CommRing R]
lemma CJ [ND R] {p:E3} (c:p.Prime) {b:R} (a:Fj b p)
  (x:R):(∏ z∈IS p R,(x-z))=∑ i∈Fm p,x^i:=by
 have :Fact p.Prime:=⟨c⟩;have e:=Fh (evalRingHom x) (cyclotomic_eq_prod_X_sub_primitiveRoots a);rw[cyclotomic_prime] at e
 simpa using e.symm
lemma AU [Ho R] [VR R] {p q:E3} (e:p.Prime)
  {k:R} (c:Fj k p) {x u:R} (hx:(p:R)^2 ∣ x-1)
  (hf:(∑ i∈Fm p,x^i)=p*u^q) :
  ∃ α:R,(1-k)*α=x-k/\F_ α (p:R) /\
   ∃ A:FZ R,E7 {α}=A^q:=by
 classical
 obtain⟨t,ht⟩:=hx
 have j (z:R) (g:z∈IS p R):1-z ∣ (p:R):=by rw[<- neg_sub,neg_dvd];exact((Jg e.pos).mp g).sub_one_dvd_natCast e.one_lt
 unfold Dvd.dvd at j
 choose! w hw using j;let f (z:R):=1+p*(w z*t)
 have r (z:R) (g:z∈IS p R):(1-z)*f z=x-z:=by
  unfold f
  linear_combination -ht - (p:R)*t*(hw z g)
 have y (z:R):F_ (f z) (p:R):=by exact⟨1,-(w z*t),by unfold f;ring⟩
 have o:∀ a∈IS p R,∀ b∈IS p R,a≠b ->
   F_ (E7 {f a}) (E7 {f b}):=by
  intro a v b hb s;rw[Ideal.isCoprime_span_singleton_iff];have roots (z:R) (g:z∈IS p R):z∈nthRootsFinset p (1:R):=(mem_nthRootsFinset e.pos 1).mpr ((Jg e.pos).mp g).pow_eq_one
  have h:=c.nthRootsFinset_pairwise_associated_sub_one_sub_of_prime e
   (roots a v) (roots b hb) s
  obtain⟨d,hd⟩:=h.symm.dvd.trans (c.sub_one_dvd_natCast e.one_lt);obtain⟨m,n,hm⟩:=y a;refine⟨m-n*d*(1-a),n*d*(1-b),?_⟩;linear_combination hm - n*hd - n*d*(r a v)+n*d*(r b hb)
 have prod:(∏ z∈IS p R,f z)=u^q:=by
  apply Gx (show (p:R)≠0 by exact_mod_cast e.ne_zero)
  have h1:(∏ z∈IS p R,(1-z))=(p:R):=by rw[CJ e c];simp
  rw[<- hf,<- h1,<- FI,<- CJ e c x];exact Fu rfl r
 have l:(∏ z∈IS p R,E7 {f z})=E7 {u}^q:=by rw[Kj,prod,F4]
 have g:=(Jg e.pos).mpr c;exact⟨f k,r k g,y k,Finset.exists_eq_pow_of_mul_eq_pow_of_coprime o l k g⟩
lemma Cb [Ho R] [VR R] {p q:E3} (g:p.Prime) (a:q.Prime)
  (op:Odd p) (c:Odd q) (lt:q < p) {x y:E2} (i:x≠0) (j:y≠0)
  (e:x^p - y^q=1) {d:R} (f:Fj d q) :
  ∃ α:R,(1-d)*α=-(y:R)-d/\F_ α (q:R) /\
   ∃ A:FZ R,E7 {α}=A^p:=by
 obtain⟨⟨b,hb⟩,⟨u,hu⟩⟩:=factors a c g op (Aa op c e)
  (dvd_neg.mpr (AC g a op c lt i j e))
 have k:=a.two_le
 have h:(q:E2)^2 ∣ -y-1:=by
  rw[hb]
  exact FL (KM _ (by omega)) _
 apply AU a f (u:=(u:R))
 ·simpa using LZ (FP R) h
 ·simpa using Fh (FP R) hu
end
section
section
variable {R:Type*} [CommRing R] [Ho R]
lemma By {l:E3} (c:l.Prime) {b:R} (a:Fj b l)
  {P:FZ R} [P.IsMaximal] (h:(l:R) ∉ P) :
  Fj (Fb P b) l:=by
 apply isPrimitiveRoot_of_mem_nthRootsFinset c
 ·rw[PX c.pos,<- Fn,a.pow_eq_one,FD]
 ·intro e;apply h
  have d:b-1∈P:=by rw[<- Fq,Gj,FD,e,K_]
  exact P.mem_of_dvd (a.sub_one_dvd_natCast c.one_lt) d
lemma CD {l:E3} (c:l.Prime) {d:R} (a:Fj d l)
  {P:FZ R} [P.IsMaximal] [Fintype (R ⧸ P)] (h:(l:R) ∉ P) :
  l ∣ Fa (R ⧸ P) - 1:=by
 let:=GO P;have b:=By c a h;exact b.dvd_of_pow_eq_one _ (JA _ (b.ne_zero c.ne_zero))
lemma BX (T:FZ R →* FZ R) (A:FZ R) (e:A≠0)
  (a:∀ P:FZ R,Yn P->P ∣ A->∃ g:R,T P=E7 {g}) :
  ∃ b:R,T A=E7 {b}:=by
 induction A using R7 with
 | h₁=>exact(e rfl).elim
 | h₂ I hI =>
  refine⟨1,?_⟩;rw[NJ.mp hI,<- Jk,FD,N_,Jk]
 | h₃ I P hi hp ih =>
  obtain⟨b,d⟩:=ih hi fun Q hQ hd=>a Q hQ (Gp hd P);obtain⟨g,c⟩:=a P hp (JD _ _)
  exact⟨g*b,by rw[Ff,c,d,FB]⟩
lemma De {α c:R} {A P:FZ R} {n:E3} (d:n≠0)
  (g:F_ α c) (a:E7 {α}=A^n) (b:Yn P) (f:P ∣ A) :
  c ∉ P:=by
 have e:α∈P:=by rw[<- Pp,a,<- GP];exact dvd_pow f d
 obtain⟨u,v,i⟩:=g;intro h
 exact b.not_isUnit (NJ.mpr (P.eq_top_iff_one.mpr
  (i ▸ P.add_mem (P.mul_mem_left u e) (P.mul_mem_left v h))))
variable {ι:Type*} [Fintype ι]
def Ay (a:ι->R ≃+*R) (w:ι->E3):FZ R →* FZ R where
 toFun I:=∏ i,(Gk (a i) I)^(w i)
 map_one':=by apply Mt;intro i _;rw[Jk,RS,<- Jk,GM]
 map_mul' I J:=by simp only [RT,F9,FI]
omit [IsDedekindDomain R] in
lemma Cr (a:ι->R ≃+*R) (w:ι->E3) (α:R) :
  Ay a w (E7 {α})=E7 {∏ i,(a i α)^(w i)}:=by
 simp[Ay,KF,F4,Kj]
lemma BL (e:ι->R ≃+*R) (w:ι->E3) {n:E3} (k:n≠0)
  {α c:R} {A:FZ R} (m:F_ α c) (d:E7 {α}=A^n)
  (a:∀ P:FZ R,Yn P->c ∉ P ->∃ g:R,Ay e w P=E7 {g}) :
  ∃ (b:R) (u:Rˣ),(∏ i,(e i α)^(w i))=b^n*u:=by
 have f:∃ b:R,Ay e w A=E7 {b}:=by
  by_cases hA:A=0
  ·have j:α=0:=by
    rw[hA,LY k] at d;exact Fy.mp d
   subst α
   by_cases h:∀ i,w i=0
   ·exact⟨1,by simp[Ay,h,Jk]⟩
   push Not at h
   obtain⟨i,l⟩:=h
   exact⟨0,by
    simp only [Ay,Zu,OneHom.coe_mk,hA,Fy.mpr
     (rfl:(0:R)=0)]
    exact Finset.prod_eq_zero (Fx i) (by simp[l])⟩
  exact BX _ A hA fun P hp hd=>a P hp (De k m d hp hd)
 obtain⟨b,f⟩:=f;have j:=Cr e w α;rw[d,Fn,f,F4,H8] at j;obtain⟨u,o⟩:=j;exact⟨b,u,o.symm⟩
end
open NumberField NumberField.IsCMField
lemma C4 {K:Type*} [Field K] [Fo K] [Gz K]
  {l n:E3} [FQ l] [E8 {l} E1 K] (i:Odd l) (e:Odd n)
  (j:l.Coprime n) {a b:EZ K} (u:(EZ K)ˣ) (m:a=b^n*u) :
  ∃ v:(EZ K)ˣ,a*(E9 K b)^n=
   E9 K a*(b*v)^n:=by
 have c:(GQ (Jo K)).Coprime n:=by change(V5 K).Coprime n;rw[Tl (n:=l),OC (Nat.not_even_iff_odd.mpr i)];exact e.coprime_two_left.mul_left j
 obtain⟨v,h⟩:=(powCoprime c).surjective (unitsMulComplexConjInv K u);have k:(v.val:(EZ K)ˣ)^n=u*(Gs K u)⁻¹:=Fh Hk h
 have g:(v.val:(EZ K)ˣ)^n*Gs K u=u:=by rw[k,Uf]
 have f:(v.val:EZ K)^n*E9 K (u:EZ K)=(u:EZ K):=by have d:=Fh L8 g;rw[GB,GC] at d;exact d
 refine⟨v.val,?_⟩;rw[m,Ff,Fn,F9];linear_combination -(b^n*(E9 K b)^n)*f
end
section
variable {F R:Type*} [Field F] [Fintype F] [CommRing R]
lemma D7 {m:E3} (h:m < Fa F - 1) (e:0 < m) :
  (∑ x:F,x^m*(1-x)⁻¹)=(m:F):=by
 classical
 have b:(∑ x:F,(1-x)⁻¹)=0:=by
  refine((Equiv.subLeft (1:F)).sum_comp (fun x=>x⁻¹)).trans ?_;refine(QU (Um F) (fun x=>x)).trans ?_
  simpa using Og F 1 (by omega)
 have c:(∑ x:F,∑ i∈Fm m,x^i)=0:=by
  rw[Tm]
  exact Oq fun i hi =>
   Og F i ((Hm.mp hi).trans h)
 have d (x:F):x^m*(1-x)⁻¹=
   (1-x)⁻¹ - (∑ i∈Fm m,x^i)+(if x=1 then (m:F) else 0):=by
  split
  ·subst x;simp
  ·rename_i hn
   have a:=sub_ne_zero.mpr (SK hn);apply Gy a;rw[Rg,VQ,F0,Ji a];linear_combination -(QN x m)
 simp_rw[d];rw[G_,GX,b,c];simp
lemma CU (f:R →+*F) (χ:KU F R) (c:∀ x,f (χ x)=x⁻¹)
  {a:E3} (d:0 < a) (g:a+1 < Fa F - 1) :
  f (NV (χ^a) χ)=-((a+1:E3):F):=by
 let m:=Fa F - 1 - a
 have e:0 < m:=by unfold m;omega
 have b (x:F):(x⁻¹)^a=x^m:=by
  by_cases h:x=0
  ·simp[h,d.ne',e.ne']
  apply Gy (Gb a h)
  rw[Oo,Ji (Gb a h),<- G0,
   show m+a=Fa F - 1 by unfold m;omega]
  exact(JA x h).symm
 simp only [NV,JI,Ff,QV χ d.ne',Fn,c,b]
 rw[D7 (by unfold m;omega) e,<- add_eq_zero_iff_eq_neg,<- LP,
  show m+(a+1)=Fa F by unfold m;omega,PY]
lemma Ey {r:E3} [Fact r.Prime] [Xu F r]
  (χ:KU F R) (b:W4 F R) (c:∀ x,b (x^r)=b x) (a:E3) :
  Rh (χ^(a*r)) b=Rh (χ^a) b:=by
 rw[FE];apply Tx (Yo F r) (bijective_frobenius F r);intro x;rw[Ya,c,Fn,QV _ (IC:r.Prime).ne_zero]
lemma Dw {a r:E3} (b:1 < r) (d:0 < a) (i:¬ r ∣ a+1) :
  (r.digits (a+1)).sum=(r.digits a).sum+1:=by
 have h:=IP a r
 have j:=PG a (by omega:0 < r)
 have e:a % r+1 < r:=by
  by_contra! h1
  exact i ⟨a/r+1,by rw[LW,F8];omega⟩
 have c:(a+1)/r=a/r:=by apply Nat.div_eq_of_lt_le <;> rw[Ft] <;> first | omega | rw[LW,F8];omega
 have f:=IP (a+1) r;rw[c] at f
 have g:(a+1) % r=a % r+1:=by omega
 rw[KG b (PD a),KG b d.ne',RU,RU,c,g];omega
lemma DS [ND R] {r:E3} (d:r.Prime) [Xu F r]
  (g:R →+*F) (χ:KU F R) (m:∀ x,g (χ x)=x⁻¹)
  (q:IB χ=Fa F - 1) (e:W4 F R)
  (l:∀ x,e (x^r)=e x) {a:E3} (f:0 < a) (i:a < Fa F - 1) :
  ∃ u:R,g u≠0/\Rh χ e^(r.digits a).sum=Rh (χ^a) e *u:=by
 have :Fact r.Prime:=⟨d⟩
 induction a using R8 with
 | h a ih =>
  by_cases hd:r ∣ a
  ·have c:=WH f d.one_lt;have j:=Nat.div_mul_cancel hd;have b:0 < a/r:=Wn (HM f hd) d.pos;obtain⟨u,k,n⟩:=ih _ c b (c.trans i);refine⟨u,k,?_⟩;rw[KG d.one_lt f.ne',Nat.mod_eq_zero_of_dvd hd,RU,ML,n];have o:=Ey χ e l (a/r);rw[j] at o;rw[o]
  obtain _ | a:=a
  ·omega
  by_cases h:a=0
  ·subst a
   exact⟨1,by simp,by simp[Nat.digits_of_lt r 1 OR d.one_lt]⟩
  have b:=GF h
  obtain⟨u,k,j⟩:=ih a (by omega) b (by omega)
  have s:g (NV (χ^a) χ)≠0:=by rw[CU g χ m b i,neg_ne_zero,Ne,O6 F r];exact hd
  have p:χ^a*χ≠1:=by rw[<- Gu];exact Ok f.ne' (q.symm ▸ i)
  refine⟨NV (χ^a) χ*u,by rw[Ff];exact GV s k,?_⟩
  rw[Dw d.one_lt b hd,Gu,j,NB,<- jacobiSum_mul_nontrivial p,<- Gu,F0]
end
lemma D3 {r:E3} (b:1 < r) (a:E3) :
  (r.digits a).sum=a%r+(r.digits (a/r)).sum:=by
 by_cases ha:a=0
 ·simp[ha]
 rw[KG b ha,RU]
lemma Dk {r l b:E3} (h:1 < r) (g:b < l) (f:E3) : l*(r.digits (b*r^f/l)).sum+(b*r^f)%l=
  b+(r-1)*∑ i∈Fm f,(b*r^i)%l:=by
 induction f with
 | zero=>simp[R9 g,Hx g]
 | succ f ih =>
  let t:=b*r^f
  have e:t*r/l/r=t/l:=by rw[SN,Ft l r,Ft t r,Nat.mul_div_mul_left _ _ (by omega)]
  have c:=IP (t*r/l) r;rw[e] at c;rw[Gu,<- F0,D3 h,e,Kk];change l*(t*r/l%r+(r.digits (t/l)).sum)+t*r%l=b+(r-1)*((∑ i∈Fm f,(b*r^i)%l)+t%l);have d:=IP t l;have a:=IP (t*r) l;change l*(r.digits (t/l)).sum+t%l=_ at ih
  zify [show 1<=r by omega] at c d a ih ⊢
  linear_combination ih+(l:E2)*c+a - (r:E2)*d
lemma Db {r l b a f:E3} (d:1 < r) (c:b < l)
  (e:l*a+b=b*r^f) :
  l*(r.digits a).sum=(r-1)*∑ i∈Fm f,(b*r^i)%l:=by
 have h:=Dk d c f
 rw[<- e,Mj (l*a),TY _ _ (by omega:0 < l),R9 c,ML,Rr,Hx c] at h
 omega
lemma CL {r:E3} (b:1 < r) (f:E3) :
  (r.digits (r^f-1)).sum=f*(r-1):=by
 induction f with
 | zero=>simp
 | succ f ih =>
  have a:=QW f r (by omega)
  have c:r^(f+1)-1=(r-1)+r*(r^f-1):=by rw[HR,Nat.mul_sub_left_distrib,F8];have:=Ga r a;omega
  rw[c,D3 b,TY _ _ (by omega:0 < r),R9
   (by omega:r-1 < r),ML,ih,Rr,
   Hx (by omega:r-1 < r),Vs,Mj]
lemma Eb {r f:E3} (b:1 < r) (j:0 < f) (h:2 < r^f) :
  (r.digits (r^f-2)).sum+1=f*(r-1):=by
 have g:=Gl r j.ne'
 have e:¬ r ∣ r^f - 1:=by
  intro i;have d:=Nat.dvd_sub g i
  rw[show r^f - (r^f-1)=1 by omega,Ng] at d
  omega
 have a:=CL b f
 have c:r^f-1=r^f-2+1:=by omega
 rw[c,Dw b (by omega) (c ▸ e)] at a
 exact a
lemma Em {F R s:Type*} [Field F] [Fintype F] [CommRing R] [ND R]
  [Tb s] [SD s] {r f l a b:E3} (q:r.Prime) [Xu F r]
  (y:0 < f) (hc:Fa F=r^f) (m:R →+*F)
  (χ:KU F R) (j:∀ x,m (χ x)=x⁻¹) (p:IB χ=Fa F - 1)
  (d:W4 F R) (t:∀ x,d (x^r)=d x) (hp:d.IsPrimitive)
  (v:R →* s) (z:∀ u,m u≠0->v u=1)
  (ha:0 < a) (ht:a < Fa F - 1) (hb:b < l) (he:l*a+b=b*r^f) :
  v (Rh (χ^a) d^l)=v (r:R)^(∑ i∈Fm f,(b*r^i)%l):=by
 have c (n:E3) (hn:0 < n) (hn':n < Fa F - 1) :
   v (Rh (χ^n) d)=v (Rh χ d)^(r.digits n).sum:=by
  obtain⟨u,hu,o⟩:=DS q m χ j p d t hn hn';rw[<- Fn,o,Ff,z _ hu,F8]
 have g:2 < r^f:=by omega
 have w:χ≠1:=by intro h;rw[h,orderOf_one] at p;omega
 have k:=Fh v (gaussSum_mul_gaussSum_pow_orderOf_sub_one w hp)
 rw[Ff,Ff,z (χ (-1)) (by rw[j];simp),F7,p,hc,IG,Fn,
  show r^f-1-1=r^f-2 by omega,c _ (by omega) (by omega),Ft,<- Gu,
  Eb q.one_lt y g,Ft f,FE] at k
 have e:=Ri y.ne' k;rw[Fn,c _ ha ht,<- FE,Ft _ l,Db q.one_lt hb he,FE,e]
section
variable {F R:Type*} [Field F] [Fintype F] [CommRing R] [ND R]
lemma AK (d:R →+*F) {z:R} {N m:E3}
  (o:Fj z N) (n:Fj (d z) N)
  (p:m*N=Fa F - 1) :
  ∃ χ:KU F R,(∀ x,d (χ x)=(x⁻¹)^m)/\IB χ=N:=by
 classical
 have c:0 < m*N:=by rw[p];have:=Ut (α:=F);omega
 have l:0 < m:=Nat.pos_of_mul_pos_right c;have s:0 < N:=Nat.pos_of_mul_pos_left c;have :FQ N:=⟨s.ne'⟩
 have unique (u v:R) (hu:u^N=1) (hv:v^N=1) (h:d u=d v):u=v:=by obtain⟨i,q,rfl⟩:=o.eq_pow_of_pow_eq_one hu;obtain⟨j,w,rfl⟩:=o.eq_pow_of_pow_eq_one hv;rw[Fn,Fn] at h;rw[n.pow_inj q w h]
 have lift (x:F):∃ y:R,d y=(x⁻¹)^m/\(x=0->y=0)/\(x≠0->y^N=1):=by
  by_cases h:x=0
  ·exact⟨0,by simp[h,l.ne']⟩
  obtain⟨i,_,q⟩:=n.eq_pow_of_pow_eq_one
   (show ((x⁻¹)^m)^N=1 by
    rw[<- FE,p,JA _ (Uc h)])
  exact⟨z^i,by rw[Fn,q],fun e=>(h e).elim,fun _=>by
   rw[<- FE,Ft,FE,o.pow_eq_one,GM]⟩
 choose g hg hg0 hg1 using lift;have b:=hg0 0 rfl
 let χ:KU F R:={
  toFun:=g
  map_one':=unique _ _ (hg1 1 OR) (GM _) (by simp[hg])
  map_mul':=by
   intro x y
   by_cases f:x=0
   ·simp[f,b]
   by_cases hy:y=0
   ·simp[hy,b]
   exact unique _ _ (hg1 _ (GV f hy)) (by rw[F9,hg1 x f,hg1 y hy,F7])
    (by rw[Ff,hg,hg,hg,mul_inv,F9])
  map_nonunit':=fun a h=>hg0 a (by simpa using h)}
 refine⟨χ,hg,Nat.dvd_antisymm (Gn ?_) ?_⟩
 ·apply Wo;intro x;rw[Kl,MS];exact hg1 _ x.ne_zero
 ·obtain⟨x,f⟩:=Lq (α:=Fˣ);rw[Fk,Jb] at f
  have t:χ x^IB χ=1:=by rw[<- Kl χ _ x,JM,MS]
  have k:=Fh d t;rw[Fn,show d (χ x)=((x:F)⁻¹)^m from hg x,FD,<- FE,Oo,inv_eq_one] at k;have r:=Gn k;rw[UO,f,<- p] at r;exact QH l r
lemma CF (b:R →+*F) {z:R}
  (c:Fj z (Fa F - 1))
  (a:Fj (b z) (Fa F - 1)) :
  ∃ χ:KU F R,(∀ x,b (χ x)=x⁻¹)/\IB χ=Fa F - 1:=by
 simpa using AK b c a (F7 _)
omit [IsDomain R] in
lemma BS (F:Type*) [Field F] [Fintype F] {z:R}
  (d:Fj z (HB F)) :
  ∃ b:W4 F R,b.IsPrimitive/\∀ x,b (x^HB F)=b x:=by
 have :Fact (HB F).Prime:=⟨L5 F _⟩;let :Tc (Fi (HB F)) F:=ZMod.algebra _ _;let e:=AddChar.zmodChar (HB F) d.pow_eq_one;let b:=e.compAddMonoidHom (XO (Fi (HB F)) F).toAddMonoidHom;refine⟨b,AddChar.IsPrimitive.of_ne_one ?_,?_⟩
 ·obtain⟨a,c⟩:=TL F OR;rw[F7] at c;have f:e.IsPrimitive:=AddChar.zmodChar_primitive_of_primitive_root _ d;exact AddChar.ne_one_iff.mpr ⟨a,fun h=>c ((f.zmod_char_eq_one_iff _ _).mp h)⟩
 ·intro x
  have h:=Algebra.trace_eq_of_algEquiv
   (Ty (Fi (HB F)) F) x
  change XO (Fi (HB F)) F (x^Fa (Fi (HB F)))=_ at h;rw[Lj] at h;exact Fh e h
end
section
variable {F S R:Type*} [Field F] [Fintype F] [CommRing S] [CommRing R] [ND R]
def _e (a:KU F S) (l:E3):S:=a (-1)*Fa F*∏ i∈Lr 1 (l-1),NV a (a^i)
lemma BD (b:S →+*R) (g:F6 b)
  {l:E3} (i:2<=l) {a:KU F S} (e:IB a=l)
  {c:W4 F R} (f:c.IsPrimitive) :
  b (_e a l)=Rh (a.ringHomComp b) c^l:=by
 have h:IB (a.ringHomComp b)=l:=(VS (SP b) (PZ g) a).trans e
 have d:=gaussSum_pow_eq_prod_jacobiSum (χ:=a.ringHomComp b) (by omega) f
 rw[h] at d;rw[d,_e,Ff,Ff,FX,G4];simp only [OK,LC,NY]
set_option maxHeartbeats 800000 in
lemma C0 {r:Type*} [Tb r] [SD r]
  {l f a b:E3} (hl:2<=l) (hf:0 < f)
  (hc:Fa F=HB F^f) (d:S →+*R) (hi:F6 d)
  (c:R →+*F) {z t:R} (p:Fj z (Fa F - 1))
  (n:Fj (c z) (Fa F - 1)) (ht:Fj t (HB F))
  {g:KU F S} (ho:IB g=l) (w:∀ x:F,c (d (g x))=(x⁻¹)^a)
  (v:R →* r) (hv:∀ u,c u≠0->v u=1)
  (ha:0 < a) (hu:a < Fa F - 1) (hb:b < l) (he:l*a+b=b*HB F^f) :
  v (d (_e g l))=
   v (HB F:R)^(∑ i∈Fm f,(b*HB F^i)%l):=by
 have :FQ (Fa F - 1):=⟨by omega⟩
 obtain⟨χ,o,q⟩:=CF c p n;obtain⟨ψ,y,s⟩:=BS F ht
 have eq:g.ringHomComp d=χ^a:=by
  have h (ρ:KU F R) (x:Fˣ):ρ x^(Fa F - 1)=1:=by rw[<- Fn,JA _ x.ne_zero,FD]
  apply Wo;intro x;obtain⟨i,h₁,k⟩:=p.eq_pow_of_pow_eq_one (h (g.ringHomComp d) x);obtain⟨j,h₂,m⟩:=p.eq_pow_of_pow_eq_one (h (χ^a) x)
  have e:c z^i=c z^j:=by rw[<- Fn,<- Fn,k,m,NY,w,Kl,Fn,o]
  rw[<- k,<- m,n.pow_inj h₁ h₂ e]
 rw[BD d hi hl ho y,eq];exact Em (L5 F _) hf hc c χ o q ψ s y v hv ha hu hb he
lemma D9 [VR R] {χ a:KU F R}
  (d:χ≠1) (c:a≠1) (e:χ*a≠1) :
  NV χ a*NV χ⁻¹ a⁻¹=Fa F:=by
 let f:=algebraMap R (VT R);have b:F6 f:=IsFractionRing.injective _ _
 have g:HB (VT R)≠HB F:=by simpa only [ringChar.eq_zero] using (CharP.ringChar_ne_zero_of_finite F).symm
 apply b;rw[Ff,FX,<- LC,<- LC,<- R_,<- R_];apply jacobiSum_mul_jacobiSum_inv g
 ·exact(Ma b).mpr d
 ·exact(Ma b).mpr c
 ·rw[<- MulChar.ringHomComp_mul];exact(Ma b).mpr e
lemma Bo [VR R] {a:KU F R} {l:E3}
  (e:2<=l) (c:IB a=l) :
  _e a l*_e a⁻¹ l=(Fa F:R)^l:=by
 have b:a≠1:=by intro h;rw[h,orderOf_one] at c;omega
 have h:a (-1)*a⁻¹ (-1)=1:=by rw[<- MulChar.mul_apply,IQ,MulChar.one_apply (isUnit_one.neg)]
 have d (i:E3) (hi:i∈Lr 1 (l-1)) :
   NV a (a^i)*NV a⁻¹ (a⁻¹^i)=Fa F:=by
  rw[Nh] at hi;rw[Oo];apply D9 b
  ·exact Ok (by omega) (by omega)
  ·rw[<- HR]
   exact Ok (by omega) (by omega)
 rw[_e,_e,Mk,Mk (a (-1)) _ (a⁻¹ (-1)),h,F7,<- FI,Fu rfl d,I4,
  Nat.card_Ico,<- sq,<- G0,show 2+(l-1-1)=l by omega]
end
section
open IsDedekindDomain
section
variable {S R:Type*} [CommRing S] [Ho S] [CommRing R] [Ho R]
lemma DG (P:J7 S) (Q:J7 R)
  (g:S →+*R) (u:F6 g) (v:Q.asIdeal.comap g=P.asIdeal)
  {x y:S} (q:y≠0) (h:Q.intValuation (g x)=Q.intValuation (g y)) :
  P.intValuation x=P.intValuation y:=by
 let j:=algebraMap S (VT S);have p:F6 j:=IsFractionRing.injective _ _;have i:j y≠0:=(Gm j p).mpr q;have t:=Q.intValuation_ne_zero (g y) ((Gm g u).mpr q)
 have e (a:S):Q.intValuation (g a)=1↔P.intValuation a=1:=by rw[Kf,Kf,<- v,Ql]
 obtain⟨n,d,c⟩:=P.exists_primeCompl_mul_eq_or_mul_eq (j x / j y);have k:=(P.intValuation_eq_one_iff_mem_primeCompl _).mpr d.property
 have l (a b:S) (c:j x / j y*j a=j b) : P.intValuation a=P.intValuation b->P.intValuation a=1 ->
   P.intValuation x=P.intValuation y:=by
  rw[OE,Rj i,Ft (j b),<- Ff,<- Ff] at c;have m:=Fh P.intValuation (p c);intro o s;rw[Ff,Ff,<- o,s,F8,F8] at m;exact m
 have f (a b:S) (c:j x / j y*j a=j b) :
   P.intValuation a=1↔P.intValuation b=1:=by
  rw[OE,Rj i,Ft (j b),<- Ff,<- Ff] at c;have m:=Fh Q.intValuation (Fh g (p c));rw[Ff,Ff,Ff,Ff,h] at m;rw[<- e,<- e,Gx t m]
 rcases c with c|c
 ·exact l _ _ c (k.trans ((f _ _ c).mp k).symm) k
 ·have r:=(f _ _ c).mpr k;exact l _ _ c (r.trans k.symm) r
end
lemma Eh {R E:Type*} [CommRing R] [ND R] [Field E]
  (f:R →+*E) {z:R} {N:E3} (b:Fj z N)
  (e:(N:E)≠0):Fj (f z) N:=by
 have d:0 < N:=by by_contra! h;simp[O7 h] at e
 apply XP _ d (by rw[<- Fn,b.pow_eq_one,FD])
 intro i l c k;have a:z^i≠1:=(Y7 d).mp b |>.2 i l c
 have g:(∑ j∈Fm N,(z^i)^j)=0:=by apply Gy (sub_ne_zero.mpr a);rw[QN,Hu,b.pow_eq_one,GM,K_,zero_mul]
 apply e
 simpa [JI,Fn,k] using Fh f g
set_option maxHeartbeats 1000000 in
lemma CB {F E S R s:Type*} [Field F] [Fintype F] [Field E] [Finite E]
  [CommRing S] [CommRing R] [ND R] [Tb s] [SD s]
  {l f a b:E3} (hl:2<=l) (hf:0 < f) (hc:Fa F=HB F^f)
  (o:S →+*R) (hi:F6 o) (c:R →+*E) (j:F →+*E)
  (base:∀ x,c (o x)∈j.range) {z t:R} (hz:Fj z (Fa F - 1))
  (ht:Fj t (HB F)) {r:KU F S} (ho:IB r=l)
  (a1:∀ x:F,c (o (r x))=j ((x⁻¹)^a)) (v:R →* s) (hv:∀ u,c u≠0->v u=1)
  (ha:0 < a) (hu:a < Fa F - 1) (hb:b < l) (he:l*a+b=b*HB F^f) :
  v (o (_e r l))=
   v (HB F:R)^(∑ i∈Fm f,(b*HB F^i)%l):=by
 classical
 let A:=j.range.comap c
 have hn:((Fa F - 1:E3):E)≠0:=by
  rw[<- FX j,ne_eq,Qp j j.injective,
   Ms (by omega),PY,Hv]
  simp
 have q:=Eh c hz hn
 have hm:z∈A:=by
  obtain⟨g,hg⟩:=Lq (α:=Fˣ);rw[Fk,Jb] at hg;have m:=Sa (g:F);rw[UO,hg] at m
  have :FQ (Fa F - 1):=⟨by omega⟩
  obtain⟨i,_,a0⟩:=(m.map_of_injective j.injective).eq_pow_of_pow_eq_one q.pow_eq_one
  exact⟨(g:F)^i,by rw[Fn,a0]⟩
 have y:t∈A:=by
  have :Fact (HB F).Prime:=⟨L5 F _⟩
  have :Xu E (HB F):=by constructor;intro n;rw[<- FX j,Qp j j.injective,O6 F (HB F)]
  refine⟨1,?_⟩;apply injective_frobenius E (HB F);rw[FD,FD,Ya,<- Fn,ht.pow_eq_one,FD]
 let ρ:A →+*j.range:=(c.comp A.subtype).codRestrict _ (fun x=>x.property);let e:=Yf (Function.leftInverse_invFun j.injective);let p:=e.symm.toRingHom.comp ρ
 have factor (x:A):j (p x)=c x:=by exact Fh Hk (e.apply_symm_apply (ρ x))
 let k:S →+*A:=o.codRestrict A base;let w:A →* s:=v.comp A.subtype.toMonoidHom;have hk:F6 k:=fun _ _ h=>hi (Fh Hk h)
 have hw (u:A) (hu:p u≠0):w u=1:=by apply hv;change c (u:R)≠0;rw[<- factor,ne_eq,Qp j j.injective];exact hu
 have d (x:F):p (k (r x))=(x⁻¹)^a:=by apply j.injective;rw[factor];exact a1 x
 have h1:Fj (⟨z,hm⟩:A) (Fa F - 1):=Li (f:=A.subtype) hz HC
 have h2:Fj (p ⟨z,hm⟩) (Fa F - 1):=by apply Li (f:=j) _ j.injective;rw[factor];exact q
 have h3:Fj (⟨t,y⟩:A) (HB F):=Li (f:=A.subtype) ht HC;have H:=C0 hl hf hc k hk p h1 h2 h3 ho d w hw ha hu hb he;change _=v (A.subtype (HB F:A))^_ at H;rw[FX] at H;exact H
end
section
open NumberField IsDedekindDomain
set_option maxHeartbeats 1200000 in
lemma CN {K F:Type*} [Field K] [Fo K] [Field F] [Fintype F]
  (P:J7 (EZ K)) (k:EZ K →+*F) (ker:LQ k=P.asIdeal)
  (n:Hq k)
  {l f a b:E3} (hl:2<=l) (hf:0 < f) (hc:Fa F=HB F^f)
  {s:KU F (EZ K)} (ho:IB s=l)
  (a0:∀ x:F,k (s x)=(x⁻¹)^a)
  (ha:0 < a) (hu:a < Fa F - 1) (hb:b < l) (z:l*a+b=b*HB F^f) :
  P.intValuation (_e s l)=
   P.intValuation (HB F:EZ K)^(∑ i∈Fm f,(b*HB F^i)%l):=by
 classical
 let r:=HB F;let N:=Fa F - 1;have q:0 < r:=(L5 F _).pos
 have t:0 < N:=by unfold N;omega
 have :FQ (r*N):=⟨(Lh q t).ne'⟩;have :FQ r:=⟨q.ne'⟩;have :FQ N:=⟨t.ne'⟩;let L:=Kh (r*N) K;let g:=algebraMap (EZ K) (EZ L);have w:F6 g:=Fg _ _
 have o:LQ g<=P.asIdeal:=by intro x hx;rw[LJ,Qp g w] at hx;rw[hx];exact P.asIdeal.zero_mem
 obtain⟨I,hI,d⟩:=Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P.asIdeal o
 have m:I≠⊥:=by intro z;exact P.ne_bot (d.symm.trans (z ▸ ME g w))
 let Q:J7 (EZ L):=⟨I,hI,m⟩;have :I.IsMaximal:=hI.isMaximal m;let E:=EZ L ⧸ I;let :Field E:=GO I;have :Finite E:=F5 m;let ρ:=Fb I;let e:=N3 n;let j:F →+*E:=(Vt I g (ker.trans d.symm).le).comp e.symm.toRingHom
 have c (y:EZ K):j (k y)=ρ (g y):=by have hy:e.symm (k y)=Fb (LQ k) y:=RingHom.quotientKerEquivOfSurjective_symm_apply n y;change Vt I g (ker.trans d.symm).le (e.symm (k y))=_;rw[hy,Ideal.quotientMap_mk]
 have p:=FK (r*N) K L;have hz:=(p.pow (Lh q t) (show r*N=r*N from rfl)).toInteger_isPrimitiveRoot;have ht:=(p.pow (Lh q t) (show r*N=N*r from Ft _ _)).toInteger_isPrimitiveRoot;let v:=Q.intValuation.toMonoidWithZeroHom.toMonoidHom;have hv (u:EZ L) (h:ρ u≠0):v u=1:=Kf.mpr fun h'=>h (Fq.mpr h')
 have H:=CB hl hf hc g w ρ j (fun x=>⟨k x,c x⟩) hz ht ho
  (fun x=>(c (s x)).symm.trans (Fh j (a0 x))) v hv ha hu hb z
 rw[<- Fn]
 apply DG P Q g w d (Gb _ (by exact_mod_cast q.ne'))
 rw[Fn,FX,Fn];exact H
end
section
open scoped Pointwise
open NumberField IsDedekindDomain IsCyclotomicExtension.Rat
lemma DO {G:Type*} [Mr G] (w:G->E3)
  (g:E3->G) (s:HK E3) :
  ∑ x∈s.image g,w x<=∑ i∈s,w (g i):=by
 induction s using GS with
 | empty=>simp
 | @insert x s hx ih =>
  rw[Finset.image_insert,Jt hx]
  by_cases h:g x∈s.image g
  ·rw[Sb h];omega
  rw[Jt h];omega
open scoped Classical in
lemma EN {R G:Type*} [CommRing R] [Ho R] [Group G] [Fintype G]
  [Jy G R] (P:J7 R) (w:G->E3) (x:R)
  (h:∀ a:G,a•x∈P.asIdeal^
   (∑ f:G with f⁻¹•P.asIdeal=a⁻¹•P.asIdeal,w f)) :
  (∏ a:G,(a⁻¹•P.asIdeal)^(w a)) ∣ E7 {x}:=by
 let g (a:G):=a⁻¹•P.asIdeal;let s:=FN.image g
 let W (I:FZ R):=∑ a:G with g a=I,w a
 have e:(∏ I∈s,I^W I)=∏ a:G,(g a)^(w a):=by
  rw[<- LR (s:=FN) (t:=s) (g:=g)
   (fun i c=>Sc g c) (fun a=>(g a)^(w a))]
  apply Fu rfl;intro I _
  unfold W
  rw[<- J1];apply Fu rfl;intro a d;rw[(F1.mp d).2]
 have b (I:FZ R) (c:I∈s):I.IsMaximal:=by
  obtain⟨a,_,rfl⟩:=HP.mp c;apply((Yv _).mpr P.isPrime).isMaximal;intro e;apply P.ne_bot
  simpa [g,Ideal.smul_bot] using Fh (fun J:FZ R=>a•J) e
 change(∏ a:G,(g a)^(w a)) ∣ _;rw[<- e];apply Ni
 ·intro I c J j ne;have:=b I c;have:=b J j;exact(Ideal.isCoprime_of_isMaximal ne).pow
 ·intro I c;obtain⟨a,_,rfl⟩:=HP.mp c;rw[Ob];change x∈(a⁻¹•P.asIdeal)^W (g a);rw[L1,<- XQ,<- L1,Ideal.mem_inv_pointwise_smul_iff];exact h a
variable {K:Type*} [Field K] [Fo K] {l:E3} [FQ l]
  [E8 {l} E1 K]
def _d (l:E3) [FQ l] (K:Type*) [Field K] [Fo K]
  [E8 {l} E1 K] (a:Gal(K/E1)):=
 (E_ l K a).val.val
open scoped Classical in
lemma D4 {p f:E3} [Fact p.Prime] (P:FZ (EZ K)) [P.IsMaximal]
  [P.LiesOver (E7 {(p:E2)})] (j:p.Coprime l) (m:0 < f)
  (k:l ∣ p^f-1) (b:Gal(K/E1)) :
  (∑ c:Gal(K/E1) with c⁻¹•P=b⁻¹•P,_d l K c)<=
  ∑ i∈Fm f,(_d l K b*p^i)%l:=by
 let a:=E_ l K;let u:=Os p j;let g (i:E3):=a.symm (u^i*a b)
 have t:u^f=1:=by apply Hr;rw[GC,Ld,<- IG,JV];have o:0 < p^f:=Jm (IC:p.Prime).pos f;have q:=(Gi (p^f-1) l).mpr k;rwa[Ms o,Hv,KL] at q
 have d:(FN.filter fun c:Gal(K/E1)=>c⁻¹•P=b⁻¹•P) ⊆
   (Fm f).image g:=by
  intro c h;have s:=(F1.mp h).2
  have r:c*b⁻¹∈MulAction.stabilizer Gal(K/E1) P:=by rw[MulAction.mem_stabilizer_iff,mul_smul,<- s,smul_inv_smul]
  have n:=mem_zpowers_galEquivZMod_of_mem_stabilizer l K p P j r
  obtain⟨i,v,e⟩:=HP.mp
   ((isOfFinOrder_of_finite u).mem_zpowers_iff_mem_range_orderOf.mp n)
  refine HP.mpr ⟨i,Hm.mpr ((Hm.mp v).trans_le
   (HM m (Gn t))),?_⟩
  apply a.injective
  unfold g
  rw[a.apply_symm_apply,e];change a (c*b⁻¹)*a b=_;rw[<- Ff,Uf]
 refine(Finset.sum_le_sum_of_subset d).trans ((DO (_d l K) g _).trans ?_);apply le_of_eq;apply FU rfl;intro i _;change(a (a.symm (u^i*a b))).val.val=_;rw[a.apply_symm_apply,Ft,GB,GC,Ld,<- IG,<- Gv (a b).val,<- JZ];exact JO _ _
end
section
open scoped Pointwise
open NumberField IsDedekindDomain IsCyclotomicExtension.Rat
variable {K F:Type*} [Field K] [Fo K] {l:E3} [FQ l]
  [E8 {l} E1 K] [Field F] [Fintype F]
lemma _T (b:2<=l) (a:Gal(K/E1)) :
  0 < _d l K a/\_d l K a < l:=by
 have :Td (Fi l):=L6.mpr (by omega)
 exact⟨GF (fun h=>(E_ l K a).ne_zero
  ((Sd _).mp h)),Kg _⟩
lemma A3 (b:Gal(K/E1)) {a:KU F (EZ K)}
  (d:IB a=l) :
  b•_e a l=_e (a^_d l K b) l:=by
 let c:=QI Gal(K/E1) (EZ K) b
 have e:a.ringHomComp c=a^_d l K b:=by
  apply Wo;intro x;rw[Kl]
  have h:a x^l=1:=by rw[<- d,<- Kl,JM,MS]
  exact F3 l K b h
 change c _=_;rw[<- e,_e,_e,Ff,Ff,FX,G4];simp only [OK,LC,NY]
omit [NeZero l] [IsCyclotomicExtension {l} E1 K] in
lemma DU (a:Gal(K/E1)) (I:FZ (EZ K)) :
  E6 (a•I)=E6 I:=by
 let e:=FG Gal(K/E1) (EZ K) a;exact(L9 (Uu I (a•I) e rfl).toEquiv).symm
set_option maxHeartbeats 600000 in
lemma EH (i:2<=l) (P:FZ (EZ K)) (p:E6 P=Fa F)
  {c:KU F (EZ K)} (f:IB c=l) :
  E6 (∏ a:Gal(K/E1),(a⁻¹•P)^_d l K a)=
  E6 (E7 {_e c l}):=by
 have :Ko E1 K:=HQ {l} E1 K;let j:=(E_ l K).symm (-1)
 have m (a:Gal(K/E1)):_d l K (j*a)=l - _d l K a:=by
  let u:=E_ l K a
  have :Td (Fi l):=L6.mpr (by omega)
  have :FQ u.val:=⟨u.ne_zero⟩
  unfold _d j
  rw[Ff,Gf,YF,F7,MO];exact KQ u.val
 have e:(∑ a:Gal(K/E1),_d l K a)*2=Fl E2 (EZ K)*l:=by
  have h:=QU (Kz j) (_d l K);rw[mul_two]
  nth_rw 1 [<- h]
  rw[<- G_]
  calc
   _=∑ _:Gal(K/E1),l:=by apply FU rfl;intro a _;change _d l K (j*a)+_=_;rw[m,FH (_T i a).2.le]
   _=_:=by simp[H2,<- GY,Fk]
 have o:_d l K j=l-1:=by
  have h:=m 1;rw[F8] at h
  have n:_d l K 1=1:=by
   unfold _d
   rw[FD,JV,ZMod.val_one_eq_one_mod,Hx i]
  rwa[n] at h
 have g:c^_d l K j=c⁻¹:=by
  rw[o,<- f];apply Wh (b:=c)
  rw[Ly,<- Gu,FH (by omega:1<=IB c),JM]
 let I:=E7 {_e c l}
 have d:I*(j•I)=E7 {((Fa F:EZ K)^l)}:=by
  unfold I
  rw[L1,KF,Jq,FB];change E7 {_e c l*j•_e c l}=_;rw[A3 j f,g,Bo i f]
 have k:=Fh E6 d;rw[Ff,DU,<- sq,<- F4,Fn,Ideal.absNorm_span_natCast] at k
 apply Ri (by decide:(2:E3)≠0)
 rw[G4];simp only [Fn,DU,p];rw[J1,<- FE,e,FE];exact k.symm
end
section
open scoped Pointwise
open NumberField IsDedekindDomain IsCyclotomicExtension.Rat
variable {K F:Type*} [Field K] [Fo K] {l:E3} [FQ l]
  [E8 {l} E1 K] [Field F] [Fintype F]
set_option maxHeartbeats 1200000 in
lemma A9 (t:l.Prime) (P:J7 (EZ K))
  (i:EZ K →+*F) (ker:LQ i=P.asIdeal) (w:Hq i)
  (hc:E6 P.asIdeal=Fa F) (j:(l:EZ K) ∉ P.asIdeal)
  {m:E3} (u:m*l=Fa F - 1)
  {d:KU F (EZ K)} (s:IB d=l) (a2:∀ x:F,i (d x)=(x⁻¹)^m) :
  (∏ c:Gal(K/E1),(c⁻¹•P.asIdeal)^_d l K c)=
   E7 {_e d l}:=by
 classical
 let p:=HB F;obtain⟨f,hp,y⟩:=V4 F p;have :Fact p.Prime:=⟨hp⟩
 have a1:p.Coprime l:=by apply hp.coprime_iff_not_dvd.mpr;intro v;apply j;rw[<- ker,LJ,FX,O6 F p];exact v
 have :P.asIdeal.LiesOver (E7 {(p:E2)}):=by constructor;ext a;change a∈E7 {(p:E2)}↔algebraMap E2 (EZ K) a∈P.asIdeal;rw[Fz,<- ker,LJ,VU,Qu,G8,CharP.intCast_eq_zero_iff F p]
 have h1:=Ut (α:=F)
 have k:0 < m:=by
  by_contra! h
  rw[O7 h,zero_mul] at u;omega
 have r:l ∣ p^(f:E3)-1:=⟨m,by rw[Ft,u,y]⟩
 have v:(∏ c:Gal(K/E1),(c⁻¹•P.asIdeal)^_d l K c) ∣
   E7 {_e d l}:=by
  apply EN;intro c;let b:=_d l K c;obtain⟨n,hb⟩:=_T t.two_le c
  have a0:(IB d).Coprime b:=by rw[s];exact(LF (E_ l K c)).symm
  have e:IB (d^b)=l:=a0.orderOf_pow.trans s
  have g (x:F):i ((d^b) x)=(x⁻¹)^(m*b):=by rw[QV d n.ne',Fn,a2,FE]
  have z:m*b < Fa F - 1:=by rw[<- u];exact J2 hb k
  have he:l*(m*b)+b=b*p^(f:E3):=by rw[<- y,Ft l,NB,u,Ft b];have h:Fa F - 1+1=Fa F:=FH h1.le;rw[<- Vs,Nat.succ_eq_add_one,h]
  have hv:=CN P i ker w t.two_le f.pos y e g
   (Lh k n) z hb he
  apply O8 (I:=P.asIdeal) (D4 P.asIdeal a1 f.pos r c);rw[A3 c s,<- P.intValuation_le_pow_iff_mem,hv,<- Fn,P.intValuation_le_pow_iff_mem];apply Ideal.pow_mem_pow;rw[<- ker,LJ,FX,ringChar.Nat.cast_ringChar]
 have hn:=EH t.two_le P.asIdeal hc s;obtain⟨J,hJ⟩:=v;rw[hJ,Ff] at hn
 have hg:_e d l≠0:=by
  intro he;have hh:=Bo t.two_le s;rw[he,zero_mul] at hh
  exact Gb l (by exact_mod_cast Fintype.card_pos.ne') hh.symm
 have q:E6 (E7 {_e d l})≠0:=by rw[Ne,H4,Fy];exact hg
 rw[hJ,Ff] at q
 have o:=Oc.mp (Gx
  (N8 q) (hn.symm.trans (F8 _).symm))
 rw[hJ,o,UJ]
set_option maxHeartbeats 1600000 in
lemma En (c:l.Prime) (P:FZ (EZ K)) (b:Yn P) (a:(l:EZ K) ∉ P) :
  ∃ g:EZ K,(∏ f:Gal(K/E1),(f⁻¹•P)^_d l K f)=E7 {g}:=by
 let v:J7 (EZ K):=⟨P,GI b,b.ne_zero⟩;have :P.IsMaximal:=v.isMaximal;let:=GO P;have :Finite (EZ K ⧸ P):=F5 b.ne_zero;let:=GT (EZ K ⧸ P);have d:=(FK l E1 K).toInteger_isPrimitiveRoot;obtain⟨m,k⟩:=CD c d a;have h:m*l=Fa (EZ K ⧸ P)-1:=(Ft m l).trans k.symm;obtain⟨j,e,i⟩:=AK (Fb P) d (By c d a) h
 exact⟨_e j l,A9 c v (Fb P) Yw IM
  (Fk (α:=EZ K ⧸ P)) a h i e⟩
end
section
open NumberField IsCyclotomicExtension.Rat
variable {K:Type*} [Field K] [Fo K] {l:E3} [FQ l]
  [E8 {l} E1 K]
lemma Ds {q:E3} (o:q.Prime) (n:q.Coprime l)
  {a b:EZ K} (h:(q:EZ K) ∣ a^q-b^q):(q:EZ K)^2 ∣ a^q-b^q:=by
 by_cases hu:Nw (q:EZ K)
 ·exact(hu.pow _).dvd
 have :Fact q.Prime:=⟨o⟩;let I:=E7 {(q:EZ K)};let c:=Fb I;have :Xu (EZ K ⧸ I) q:=Xf _ q hu;let i:=(E_ l K).symm (Os q n);let d:=FG Gal(K/E1) (EZ K) i
 have j (x:EZ K):c (d x)=(c x)^q:=by
  have e:=FK l E1 K
  have f:x∈O9 E2 ({e.toInteger}:Set (EZ K)):=by rw[SE e];trivial
  change c (d x)=Yo _ q (c x)
  induction f using IX with
  | mem y hy =>
   obtain rfl:=Hj.mp hy;change c (i•e.toInteger)=(c e.toInteger)^q;rw[F3 l K i e.toInteger_isPrimitiveRoot.pow_eq_one]
   unfold i
   rw[Gf,Ld,JO,<- Xx q e.toInteger_isPrimitiveRoot.pow_eq_one,Fn]
  | algebraMap z=>simp
  | add x y _ _ f hy=>rw[IT,IT,IT,IT,f,hy]
  | mul x y _ _ f hy=>rw[Ff,Ff,Ff,Ff,f,hy]
 have m:c (d a)=c (d b):=by rw[j,j,<- Fn,<- Fn,KR,Fz];exact h
 have k:(q:EZ K) ∣ d a - d b:=Fz.mp (KR.mp m)
 have g:(q:EZ K) ∣ a-b:=by simpa using LZ d.symm k
 rw[sq,<- Yb];exact OS (dvd_geom_sum₂_self g) g
section
variable {R:Type*} [CommRing R]
lemma Dq {x a b c d:R} (h:x^2 ∣ a-(1-x*b))
  (e:x^2 ∣ c-(1-x*d)):x^2 ∣ a*c - (1-x*(b+d)):=by
 obtain⟨u,g⟩:=h;obtain⟨v,f⟩:=e
 exact⟨u*c+(1-x*b)*v+b*d,by linear_combination c*g+(1-x*b)*f⟩
lemma Dr {x a b:R} (h:x^2 ∣ a-(1-x*b)) (n:E3) :
  x^2 ∣ a^n-(1-x*(n*b)):=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw[Gu a n,Oe,S7,F7];exact Dq ih h
lemma B7 {a:Type*} [Fintype a] (x:R) (z:a->R) (w:a->E3) (n:E3) :
  x^2 ∣ (∏ i,(1-x*z i)^(w i))^n - (1-x*(n*∑ i,w i*z i)):=by
 classical
 apply Dr;generalize (FN:HK a)=s
 induction s using GS with
 | empty=>simp
 | @insert i s hi ih =>
  rw[GG hi,Jt hi]
  exact Dq (Dr (by simp) _) ih
end
lemma Ex {q:E3} (m:q.Prime) (k:q.Coprime l) {a b c d:EZ K}
  (h:a*d^q=b*c^q) (f:(q:EZ K) ∣ a-1) (j:(q:EZ K) ∣ b-1)
  (g:F_ (q:EZ K) d):(q:EZ K)^2 ∣ a-b:=by
 have i:(q:EZ K) ∣ d^q - c^q:=by
  convert (RH (FL j (c^q)) (FL f (d^q))) using 1
  linear_combination h
 have e:=Ds m k i;apply g.pow.dvd_of_dvd_mul_left (y:=d^q)
 convert FL e (-b) using 1
 linear_combination h
end
section
open NumberField IsCyclotomicExtension.Rat IsCMField
variable {K:Type*} [Field K] [Fo K] {l:E3} [FQ l]
  [E8 {l} E1 K]
open scoped Classical in
lemma A_ (a:l.Prime) {z:EZ K} (d:Fj z l) :
  ∃ c:EZ K →ₗ[E2] E2,∀ y:EZ K,Fj y l ->
   c y=if y=z then 1 else 0:=by
 have h:=d.map_of_injective (f:=algebraMap (EZ K) K)
  (Fg (EZ K) K)
 let B:=h.integralPowerBasis
 have g:B.dim=l-1:=by rw[show B=_ from rfl,TZ,I5 a]
 have m:B.gen=z:=h.integralPowerBasis_gen.trans (Wp h)
 let o:Fin B.dim:=⟨0,by have:=a.two_le;omega⟩
 refine⟨(B.basis.coord o).comp (ZC E2 (EZ K) (z^(l-1))),?_⟩;intro y j;obtain⟨i,q,rfl⟩:=d.eq_pow_of_pow_eq_one j.pow_eq_one;obtain _ | i:=i
 ·exact(j.ne_one a.one_lt (LX _)).elim
 let k:Fin B.dim:=⟨i,by omega⟩
 have n:z^(l-1)*z^(i+1)=B.basis k:=by rw[B.basis_eq_pow,m,HR,<- F0,<- Gu,FH a.pos,d.pow_eq_one,F7]
 change B.basis.coord o (z^(l-1)*z^(i+1))=_;rw[n,Module.Basis.coord_apply,Module.Basis.repr_self,KH]
 have b:k=o↔z^(i+1)=z:=by
  constructor
  ·intro e;have p:i=0:=Fh Fin.val e;simp[p]
  ·intro e;have:=d.pow_inj q a.one_lt (e.trans (JT _).symm)
   exact Un (show i=0 by omega)
 simp only [b]
variable [Gz K]
omit [IsCyclotomicExtension {l} E1 K] in
lemma A6 {z:EZ K} (a:Fj z l) :
  E9 K z*z=1:=by
 let u:=(a.isUnit (NeZero.ne l)).unit
 have c:u∈Jo K:=by
  apply(CommGroup.mem_torsion u).mpr
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨l,NeZero.pos l,Hr
   (by rw[GC];exact a.pow_eq_one)⟩
 have b:Gs K u*u=1:=by rw[show Gs K u=u⁻¹ from unitsComplexConj_torsion K ⟨u,c⟩,Ly]
 exact Fh L8 b
set_option maxHeartbeats 900000 in
lemma Cs (m:l.Prime) (ol:Odd l) {z:EZ K} (r:Fj z l) :
  ∃ c:EZ K →ₗ[E2] E2,c (∑ d:Gal(K/E1),(_d l K d:EZ K)*(d⁻¹•z)) -
   c (∑ d:Gal(K/E1),(_d l K d:EZ K)*
    E9 K (d⁻¹•z))=1:=by
 classical
 have :Td (Fi l):=L6.mpr m.ne_one;let b:=E_ l K;let w:=_d l K;let y (d:Gal(K/E1)):=d⁻¹•z;let j:=E9 K
 have o (d:Gal(K/E1)):Fj (y d) l:=
  r.map_of_injective (f:=FG Gal(K/E1) (EZ K) d⁻¹)
   (I0 _)
 have u (d:Gal(K/E1)):y d=z^w d⁻¹:=F3 l K _ r.pow_eq_one
 have inj:F6 y:=by intro d τ e;rw[u,u] at e;have h:=r.pow_inj (_T m.two_le d⁻¹).2 (_T m.two_le τ⁻¹).2 e;exact Yc (b.injective (Hr (Mv _ h)))
 obtain⟨k,hk⟩:=ol
 have p:k+1 < l:=by have:=m.two_le;omega
 have q:=(m.coprime_iff_not_dvd.mpr (GD
  (QE k) p)).symm
 let s:=b.symm (Os (k+1) q);let t:=b.symm (-b s)
 have hs:w s=k+1:=by change(b (b.symm _)).val.val=_;rw[b.apply_symm_apply,Ld,JO,Hx p]
 have ht:w t=k:=by have :FQ (b s).val:=⟨(b s).ne_zero⟩;change(b (b.symm _)).val.val=_;rw[b.apply_symm_apply,MO,KQ];change l - w s=_;omega
 have hj:j (y t)=y s:=by
  have hn:w t⁻¹=l - w s⁻¹:=by
   have :FQ (b s⁻¹).val:=⟨(b s⁻¹).ne_zero⟩;change(b t⁻¹).val.val=l - (b s⁻¹).val.val
   have x:b t⁻¹=-b s⁻¹:=by simp[t]
   rw[x,MO,KQ]
  apply Gy ((o t).ne_zero m.ne_zero);rw[show j (y t)*y t=1 from A6 (o t),u s,u t,<- G0,hn,K7 (_T m.two_le s⁻¹).2.le,r.pow_eq_one]
 obtain⟨c,hc⟩:=A_ m (o s)
 have n (g:Gal(K/E1)->EZ K) (hg:∀ i,Fj (g i) l)
   (gi:F6 g) (i:Gal(K/E1)) (hi:g i=y s) :
   c (∑ a,(w a:EZ K)*g a)=w i:=by
  rw[JI,GN i]
  ·rw[<- GJ,Mm,hc _ (hg i),N6 hi,GJ,F8]
  ·intro a _ v;rw[<- GJ,Mm,hc _ (hg a),OC (fun h=>v (gi (h.trans hi.symm))),Uq]
  simp
 refine⟨c,?_⟩;have h1:=n y o inj s rfl
 have h2:=n (j ∘ y) (fun i=>(o i).map_of_injective j.injective)
  (j.injective.comp inj) t hj
 rw[hs] at h1;rw[ht] at h2
 exact sub_eq_iff_eq_add.mpr (h1.trans ((show ((k+1:E3):E2)=1+k by omega).trans
  (Fh (1+·) h2.symm)))
end
section
open NumberField IsCMField
variable {K:Type*} [Field K] [Fo K] {l n:E3} [FQ l]
  [E8 {l} E1 K]
lemma Ee (e:l.Prime) (d:n≠0) {α:EZ K} {A:FZ (EZ K)}
  (f:F_ α (l:EZ K)) (c:E7 {α}=A^n) :
  ∃ (b:EZ K) (u:(EZ K)ˣ),
   (∏ a:Gal(K/E1),(a⁻¹•α)^_d l K a)=b^n*u:=by
 exact BL (fun a:Gal(K/E1) =>
  FG Gal(K/E1) (EZ K) a⁻¹) (_d l K) d f c
  (fun P hp hc=>En e P hp hc)
variable [Gz K]
omit [IsCyclotomicExtension {l} E1 K] in
lemma EF (c:Odd l) {z:EZ K} (a:Fj z l) :
  (1-z)^(2*l)=(1-E9 K z)^(2*l):=by
 let j:=E9 K
 have h:1-j z=-j z*(1-z):=by linear_combination -A6 a
 have b:(-j z)^(2*l)=1:=by rw[Ft 2 l,FE,c.neg_pow,<- Fn,a.pow_eq_one,FD];norm_num
 rw[h,F9,b,F7]
set_option maxHeartbeats 900000 in
lemma D_ (q:l.Prime) (i:Odd l) (k:n.Prime) (e:Odd n)
  (hc:n.Coprime l) {z:EZ K} (r:Fj z l) {x:E2}
  {α:EZ K} {A:FZ (EZ K)} (h:(1-z)*α=1-(x:EZ K)*z)
  (cp:F_ α (l:EZ K)) (p:E7 {α}=A^n) :
  let D:=(∏ a:Gal(K/E1),(1-(x:EZ K)*(a⁻¹•z))^_d l K a)^(2*l)
  ∃ c d:EZ K,D*d^n=E9 K D*c^n /\
   d ∣ E9 K D:=by
 let w:=_d l K;let y (a:Gal(K/E1)):=a⁻¹•z;let j:=E9 K;let C:=∏ a,(1-y a)^w a;let B:=∏ a:Gal(K/E1),(a⁻¹•α)^w a;let E:=∏ a,(1-(x:EZ K)*y a)^w a;let t:=2*l
 have o:E=C*B:=by
  unfold E C B
  rw[<- FI];apply Fu rfl;intro a _;rw[<- F9];have m:=Fh (FG Gal(K/E1) (EZ K) a⁻¹) h;rw[Ff,Gj,FD,Gj,FD,Ff,G8] at m;exact Fh (·^w a) m.symm
 have hC:C^t=(j C)^t:=by
  unfold C
  rw[G4,<- He,<- He];apply Fu rfl;intro a _
  have s:Fj (y a) l:=
   r.map_of_injective (f:=FG Gal(K/E1) (EZ K) a⁻¹)
    (I0 _)
  rw[Fn,Gj,FD,Hu _ _ t,Hu (1-j (y a)) _ t,EF i s]
 obtain⟨b,u,g⟩:=Ee q k.ne_zero cp p;change B=b^n*u at g;obtain⟨v,hv⟩:=C4 i e hc.symm u g;refine⟨(b*v)^t,(j b)^t,?_,?_⟩
 ·change E^t*((j b)^t)^n=j (E^t)*((b*v)^t)^n;rw[Fn,Hu (j b) t n,Hu (b*(v:EZ K)) t n,<- F9,<- F9,o,Ff,F0,F0,hv,F9 C,F9 (j C),hC]
 ·change(j b)^t ∣ j (E^t);rw[Fn];refine Rk ?_ _;apply LZ;rw[o,g];exact Gp (FL (Gl _ k.ne_zero) _) _
end
section
open scoped Pointwise
open NumberField IsCyclotomicExtension.Rat IsDedekindDomain
variable {K F:Type*} [Field K] [Fo K] [Field F] [Fintype F]
  {l:E3} [FQ l] [E8 {l} E1 K]
set_option maxHeartbeats 800000 in
lemma Dg (m:l.Prime) {a:KU F (EZ K)} (d:IB a=l)
  (b:Gal(K/E1)) :
  ∃ c:EZ K,_e a l^_d l K b=
   (b•_e a l)*c^l:=by
 let k:=_d l K b;obtain⟨o,j⟩:=_T m.two_le b;have q:=(LF (E_ l K b)).symm
 have g:IB (a^k)=l:=(show (IB a).Coprime k by rw[d];exact q).orderOf_pow.trans d
 let r:=HB F;have :FQ r:=⟨(L5 F _).ne_zero⟩;let L:=Kh r K;let f:=algebraMap (EZ K) (EZ L);have h:F6 f:=Fg _ _
 obtain⟨p,e,_⟩:=BS F
  (FK r K L).toInteger_isPrimitiveRoot
 let χ:=a.ringHomComp f;have n:IB χ=l:=(VS (SP f) (PZ h) a).trans d;refine⟨∏ i∈Lr 1 k,NV a (a^i),?_⟩;apply h;rw[A3 b d,Fn,Ff,Fn,BD f h m.two_le d e,BD f h m.two_le g e,Hu,gaussSum_pow_eq_prod_jacobiSum_aux χ p o (n.symm ▸ j),F9,G4];simp only [OK,LC,χ,k]
lemma CT (P:FZ (EZ K)) {g:EZ K}
  (c:(∏ a:Gal(K/E1),(a⁻¹•P)^_d l K a)=E7 {g}) (b:Gal(K/E1)) :
  (∏ a:Gal(K/E1),(a⁻¹•P)^_d l K (a*b))=E7 {b•g}:=by
 have h:=Fh (b•·) c;rw[Finset.smul_prod',L1 (E7 {g}),KF,Jq] at h;refine Eq.trans ?_ h;symm;rw[<- Equiv.prod_comp (QX b)];apply Fu rfl;intro a _;simp only [show (QX b) a=a*b from rfl,smul_pow',Ug,Yp,Kb]
def _t (l:E3) [FQ l] [E8 {l} E1 K]
  (a:Gal(K/E1)->E3) (c:Gal(K/E1)):E3:=
 ∑ b,_d l K (c*b)*a b
set_option maxHeartbeats 800000 in
lemma Dt (j:l.Prime) (P:FZ (EZ K)) {e:KU F (EZ K)}
  (i:IB e=l)
  (k:(∏ d:Gal(K/E1),(d⁻¹•P)^_d l K d)=E7 {_e e l})
  (a:Gal(K/E1)->E3) :
  ∃ c:EZ K,(∏ d:Gal(K/E1),(d⁻¹•P)^_t l a d)*E7 {c}^l=
   E7 {_e e l}^_t l a 1:=by
 choose f hf using Dg j i;refine⟨∏ b,f b^a b,?_⟩
 have h (b:Gal(K/E1)) :
   (∏ d:Gal(K/E1),(d⁻¹•P)^_d l K (d*b))*E7 {f b}^l=
    E7 {_e e l}^_d l K b:=by
  rw[CT P k b,F4,F4,FB,hf]
 have g:=Fu (s₁:=FN) rfl
  (fun b _=>Fh (·^a b) (h b))
 simp only [F9,FI,<- He,<- FE] at g
 unfold _t
 simp only [F7,<- J1];rw[Finset.prod_comm,<- Kj,<- He]
 simpa only [<- F4,FE,He,Hu _ l] using g
lemma Ci {R:Type*} [CommRing R] [Ho R]
  {I:FZ R} {g a b:R} {l u v:E3} (i:l≠0) (m:g≠0)
  {J:FZ R}
  (d:I^l*J*E7 {a}^l=E7 {g}^(l*u+v))
  (o:J*E7 {b}^l=E7 {g}^v) :
  ∃ c:R,I=E7 {c}:=by
 have e:E7 {g}≠0:=fun h=>m (Fy.mp h);have j:I^l*J*E7 {a}^l≠0:=d ▸ Gb _ e;have p:=Qb (N8 j)
 have f:E7 {a}≠0:=by intro h;rw[h,LY i,mul_zero] at j;contradiction
 have k:I*E7 {a}=E7 {g^u*b}:=by apply Ri i;dsimp only;rw[<- FB,<- F4,F9,F9,<- FE,Ft u l];apply Gx p;rw[G0,<- o] at d;rw[L3 J (I^l),<- F0,d,L3 J]
 have n:a ∣ g^u*b:=by rw[<- Fz,<- Pp,<- k];exact UY
 obtain⟨c,q⟩:=n;refine⟨c,Gy f ?_⟩;rw[k,q,Ft a,FB]
set_option maxHeartbeats 1000000 in
lemma B8 (f:l.Prime) (a b w:Gal(K/E1)->E3)
  (hw:∀ i,_t l a i=l*w i+_t l b i)
  (P:FZ (EZ K)) (o:Yn P) (e:(l:EZ K) ∉ P) :
  ∃ g:EZ K,(∏ i:Gal(K/E1),(i⁻¹•P)^w i)=E7 {g}:=by
 let v:J7 (EZ K):=⟨P,GI o,o.ne_zero⟩;have :P.IsMaximal:=v.isMaximal;let:=GO P;have :Finite (EZ K ⧸ P):=F5 o.ne_zero;let:=GT (EZ K ⧸ P);have n:=(FK l E1 K).toInteger_isPrimitiveRoot;obtain⟨m,x⟩:=CD f n e;have q:m*l=Fa (EZ K ⧸ P)-1:=(Ft m l).trans x.symm;obtain⟨s,p,j⟩:=AK (Fb P) n (By f n e) q
 have h:=A9 f v (Fb P) Yw IM
  (Fk (α:=EZ K ⧸ P)) e q j p
 have t:_e s l≠0:=by
  intro y;have r:=Bo f.two_le j;rw[y,zero_mul] at r
  exact Gb l (by exact_mod_cast Fintype.card_pos.ne') r.symm
 obtain⟨c,k⟩:=Dt f P j h a;obtain⟨d,z⟩:=Dt f P j h b;simp only [hw,G0,Ft l (w _),FE,FI,He] at k;rw[<- FE,Ft (w 1),<- G0] at k;exact Ci f.ne_zero t (u:=w 1) (v:=_t l b 1) k z
lemma B6 (f:l.Prime) (a b w:Gal(K/E1)->E3)
  (h:∀ c,_t l a c=l*w c+_t l b c)
  {n:E3} (e:n≠0) {α:EZ K} {A:FZ (EZ K)}
  (g:F_ α (l:EZ K)) (d:E7 {α}=A^n) :
  ∃ (t:EZ K) (u:(EZ K)ˣ),(∏ c:Gal(K/E1),(c⁻¹•α)^w c)=t^n*u:=by
 exact BL (fun c:Gal(K/E1) =>
  FG Gal(K/E1) (EZ K) c⁻¹) w e g d
  (B8 f a b w h)
end
section
open NumberField IsCMField
variable {K:Type*} [Field K] [Fo K] [Gz K] {l n:E3}
  [FQ l] [E8 {l} E1 K]
omit [IsCyclotomicExtension {l} E1 K] in
lemma Ec (f:Odd l) (b:Odd n) (g:n.Coprime l)
  {z:EZ K} (c:Fj z l) :
  ∃ a:EZ K,1-z=(1-E9 K z)*a^n:=by
 have h:(-z)^(2*l)=1:=by rw[Ft 2 l,FE,f.neg_pow,c.pow_eq_one];norm_num
 have d:=(b.coprime_two_right.mul_right g).of_dvd_right (Gn h);obtain⟨m,e⟩:=exists_pow_eq_self_of_coprime d;refine⟨(-z)^m,?_⟩;rw[Hu,e];linear_combination -A6 c
set_option maxHeartbeats 1000000 in
lemma C7 (hl:l.Prime) (m:Odd l) (hn:n.Prime) (g:Odd n)
  (q:n.Coprime l) {z:EZ K} (hz:Fj z l) {x:E2}
  {α:EZ K} {A:FZ (EZ K)} (h:(1-z)*α=(x:EZ K)-z)
  (cp:F_ α (l:EZ K)) (s:E7 {α}=A^n)
  (a b w:Gal(K/E1)->E3) (hw:∀ e,_t l a e=l*w e+_t l b e) :
  let D:=∏ e:Gal(K/E1),((x:EZ K)-(e⁻¹•z))^w e
  ∃ c d:EZ K,D*d^n=E9 K D*c^n /\
   c^n ∣ D/\d^n ∣ E9 K D:=by
 let j:=E9 K;let y (e:Gal(K/E1)):=e⁻¹•z;let C:=∏ e,(1-y e)^w e;let B:=∏ e:Gal(K/E1),(e⁻¹•α)^w e;let D:=∏ e,((x:EZ K)-y e)^w e
 have k:D=C*B:=by
  unfold D C B
  rw[<- FI];apply Fu rfl;intro e _;rw[<- F9];have o:=Fh (FG Gal(K/E1) (EZ K) e⁻¹) h;rw[Ff,Gj,FD,Gj,G8] at o;exact Fh (·^w e) o.symm
 have hy (e:Gal(K/E1)):Fj (y e) l:=
  hz.map_of_injective (f:=FG Gal(K/E1) (EZ K) e⁻¹)
   (I0 _)
 choose r hr using fun e=>Ec m g q (hy e);let R:=∏ e,(r e)^w e
 have p:C=j C*R^n:=by
  unfold C R
  rw[G4,<- He,<- FI];apply Fu rfl;intro e _;rw[Fn,Gj,FD,hr e,F9,Hu (r e)]
 obtain⟨t,u,i⟩:=B6 hl a b w hw hn.ne_zero cp s;change B=t^n*u at i;obtain⟨v,hv⟩:=C4 m g q.symm u i;refine⟨R*(t*v),j t,?_,?_,?_⟩
 ·change D*(j t)^n=j D*(R*(t*v))^n;rw[k,Ff,F0,hv,F9 R]
  nth_rw 1 [p]
  ring
 ·change(R*(t*v))^n ∣ D;rw[k,p,i,F9 R,F9 t];exact OS (JH _ _) (OS Zr (v.isUnit.pow _).dvd)
 ·change(j t)^n ∣ j D;rw[<- Fn];apply LZ;rw[k,i];exact Gp (JD _ _) _
end
section
open NumberField IsCyclotomicExtension.Rat
variable {K:Type*} [Field K] [Fo K] {l:E3} [FQ l]
  [E8 {l} E1 K]
def IntegralWeight (l:E3) [FQ l] [E8 {l} E1 K]
  (w:Gal(K/E1)->E3):Prop:=
 ∃ a b:Gal(K/E1)->E3,∀ c,_t l a c=l*w c+_t l b c
lemma IntegralWeight.add {u v:Gal(K/E1)->E3} (j:IntegralWeight l u)
  (g:IntegralWeight l v):IntegralWeight l (u+v):=by
 obtain⟨a,b,f⟩:=j;obtain⟨c,d,i⟩:=g;refine⟨a+c,b+d,fun e=>?_⟩
 have h (x y:Gal(K/E1)->E3) :
   _t l (x+y) e=_t l x e+_t l y e:=by
  simp only [_t,Mw,LW,G_]
 rw[h,h,f,i,Mw,LW];omega
lemma Cf {a:Type*} (s:HK a) (w:a->Gal(K/E1)->E3)
  (h:∀ i∈s,IntegralWeight l (w i)):IntegralWeight l (∑ i∈s,w i):=by
 classical
 induction s using GS with
 | empty =>
  rw[V3]
  exact⟨0,0,fun _=>by simp⟩
 | @insert i s hi ih =>
  rw[Jt hi]
  exact(h i (II _ _)).add
   (ih (fun j hj=>h j (IU hj)))
def _S (l:E3) [FQ l] [E8 {l} E1 K]
  (r s a:Gal(K/E1)):E3:=
 if l<=_d l K (a*r)+_d l K (a*s) then 1 else 0
lemma BW {r s t:Gal(K/E1)}
  (b:(E_ l K t).val=(E_ l K r).val+(E_ l K s).val) :
  IntegralWeight l (_S l r s):=by
 classical
 let e (i j:Gal(K/E1)):E3:=if j=i then 1 else 0;refine⟨e r+e s,e t,fun a=>?_⟩
 have h (i:Gal(K/E1)):_t l (e i) a=_d l K (a*i):=by simp[_t,e]
 have g:_t l (e r+e s) a=_t l (e r) a+_t l (e s) a:=by simp only [_t,Mw,LW,G_]
 rw[g,h,h,h]
 have f:_d l K (a*t)=(_d l K (a*r)+_d l K (a*s))%l:=by
  unfold _d
  rw[Ff,GB,b,LW,QC,Ff,Ff,GB,GB]
 have c:=Kg (E_ l K (a*r)).val;have d:=Kg (E_ l K (a*s)).val;change _d l K (a*r) < l at c;change _d l K (a*s) < l at d;rw[f,_S]
 split
 ·rename_i hl
  rw[U1 hl,Hx (by omega),F8]
  omega
 ·rw[Hx (by omega),mul_zero,ML]
lemma Ed (c:l.Prime) {r s t:Gal(K/E1)}
  (f:(E_ l K t).val=(E_ l K r).val+(E_ l K s).val) (b:Gal(K/E1)) :
  _S l r s b+_S l r s ((E_ l K).symm (-1)*b)=1:=by
 have :Td (Fi l):=L6.mpr c.ne_one;let j:=(E_ l K).symm (-1)
 have d (a:Gal(K/E1)):_d l K (j*a)=l-_d l K a:=by
  have :FQ (E_ l K a).val:=⟨(E_ l K a).ne_zero⟩
  unfold _d j
  rw[Ff,Gf,YF,F7,MO,KQ]
 have e:_d l K (b*r)+_d l K (b*s)≠l:=by intro h;apply(E_ l K (b*t)).ne_zero;apply(Sd _).mp;rw[Ff,GB,f,LW,QC,<- GB,<- GB,<- Ff,<- Ff];exact(Fh (· % l) h).trans (Nat.mod_self l)
 have g:=(_T c.two_le (b*r)).2;have i:=(_T c.two_le (b*s)).2;rw[_S,_S,F0,F0,d,d];split_ifs <;> omega
end
lemma EA {x z y:E4} (e:8<=‖x‖+1) (d:‖z‖=1) (a:‖y‖=1) :
  ‖YR ((x-z)/(x-y))‖<=6/(‖x‖+1):=by
 have h:‖x‖-1<=‖x-y‖:=by simpa [a] using NU x y
 have f:x-y≠0:=norm_pos_iff.mp (by linarith)
 have b:‖(y-z)/(x-y)‖<=4/(‖x‖+1):=by
  rw[Oj,WT (by linarith) (by linarith)]
  have :‖y-z‖<=2:=by simpa [d,a,one_add_one_eq_two] using P9 y z
  nlinarith [Go x]
 have c:4/(‖x‖+1)<=1/2:=by rw[OP (by linarith)];linarith
 rw[show (x-z)/(x-y)=1+(y-z)/(x-y) by field_simp;ring]
 refine(Complex.norm_log_one_add_half_le_self (b.trans c)).trans ?_
 convert Fv b (by norm_num:(0:E0)<=3/2) using 1
 ring
set_option maxHeartbeats 600000 in
lemma Ef {b:Type*} [Fintype b] {p:E3} (n:0 < p)
  {x:E4} (a:8<=‖x‖+1) {z y:b->E4} (k:∀ i,‖z i‖=1)
  (l:∀ i,‖y i‖=1) (w:b->E3) (t:∑ i,w i<=p)
  {α:E4} (o:‖α‖=1)
  (s:α^p=∏ i,((x-z i)/(x-y i))^w i) :
  ∃ m:E4,m^p=1/\‖α-m‖<=12/(‖x‖+1):=by
 let f (i:b):=(x-z i)/(x-y i);let L:=∑ i,(w i:E4)*YR (f i)
 have d:(0:E0) < p:=by exact_mod_cast n
 have r:‖L‖<=(p:E0)*(6/(‖x‖+1)):=by
  refine(Ny _ _).trans ?_
  calc
   _<=∑ i,(w i:E0)*(6/(‖x‖+1)):=by
    apply H5;intro i _;rw[HF,LM]
    exact Fv (EA a (k i) (l i)) (by positivity)
   _<=_:=by rw[<- H6,<- QJ];gcongr
 have j:‖-L/(p:E4)‖<=6/(‖x‖+1):=by rw[Oj,SA,LM,OP d,Ft];exact r
 have e:6/(‖x‖+1)<=1:=by rw[OP (by linarith)];linarith
 have q (i:b):f i≠0:=div_ne_zero
  (sub_ne_zero.mpr (fun h=>by rw[h,k] at a;norm_num at a))
  (sub_ne_zero.mpr (fun h=>by rw[h,l] at a;norm_num at a))
 have c:YS L=α^p:=by
  rw[s]
  unfold L
  rw[Complex.exp_sum]
  exact Fu rfl (fun i _=>by rw[Uv,Zq (q i)])
 refine⟨α*YS (-L/p),?_,?_⟩
 ·have g:(p:E4)≠0:=by exact_mod_cast n.ne'
  rw[F9,<- Uv,K0 _ g,Complex.exp_neg,<- c,Qq (Complex.exp_ne_zero _)]
 ·rw[S_,<- mul_sub_one,HF,o,F7];refine(Complex.norm_exp_sub_one_le (j.trans e)).trans ?_
  convert Fv j (by norm_num:(0:E0)<=2) using 1
  ring
section
open NumberField
variable {K:Type*} [Field K] [Fo K]
def _u (a:K →ₐ[E1] E4):EZ K →+*E4:=a.toRingHom.comp (algebraMap (EZ K) K)
lemma BC (a:K →ₐ[E1] E4):F6 (_u a):=a.injective.comp (Fg (EZ K) K)
lemma AQ (a:EZ K) :
  (∏ b:K →ₐ[E1] E4,‖_u b a‖)=|(GH E2 a:E0)|:=by
 change(∏ b:K →ₐ[E1] E4,‖b (a:K)‖)=_;rw[<- Wg,<- Pq,eq_ratCast,<- P0,Complex.norm_ratCast];simp
lemma DK {a b:EZ K} {p:E3} (f:b≠0) (d:a^p ∣ b) :
  (∏ c:K →ₐ[E1] E4,‖_u c a‖)^p<=∏ c:K →ₐ[E1] E4,‖_u c b‖:=by
 rw[AQ,AQ,<- W5,<- NK,<- Fn]
 have h:=JF (LZ (GH E2) d)
  (L2.mpr f)
 have e:|GH E2 (a^p)|<=|GH E2 b|:=by rw[<- Ks,<- Ks];exact_mod_cast h
 exact_mod_cast e
set_option maxHeartbeats 800000 in
lemma B9 (g:K →ₐ[E1] E4) {a b c d:EZ K} (l:b≠0) (k:d≠0)
  (i:a*d≠c*b) (p:∀ e:K →ₐ[E1] E4,‖_u e a / _u e b‖=1)
  (m:∀ e:K →ₐ[E1] E4,‖_u e c / _u e d‖=1) :
  1<=‖_u g a / _u g b - _u g c / _u g d‖*2^(Fl E1 K)*
   ((∏ e:K →ₐ[E1] E4,‖_u e b‖)*∏ e:K →ₐ[E1] E4,‖_u e d‖):=by
 classical
 let f (e:K →ₐ[E1] E4):=‖_u e a / _u e b - _u e c / _u e d‖
 have j (e:K →ₐ[E1] E4) :
   ‖_u e (a*d-c*b)‖=f e *(‖_u e b‖*‖_u e d‖):=by
  have n:=(Gm _ (BC e)).mpr l;have o:=(Gm _ (BC e)).mpr k
  unfold f
  rw[<- HF,<- HF,Gj,Ff,Ff];congr 1;field_simp
 have h:1<=∏ e:K →ₐ[E1] E4,‖_u e (a*d-c*b)‖:=by rw[AQ];exact_mod_cast T0 (L2.mpr (sub_ne_zero.mpr i))
 simp only [j,FI] at h
 refine h.trans (FY ?_ (by positivity))
 rw[<- In _ f (Fx g)];apply Fv _ (Go _)
 calc
  _<=∏ _∈FN.erase g,(2:E0):=by
   apply N2 (fun _ _=>Go _);intro e _
   exact(P9 _ _).trans (by rw[p,m];norm_num)
  _<=_:=by
   rw[I4]
   apply KT (by norm_num)
   simp
end
section
open NumberField IsCMField IsCyclotomicExtension.Rat
section BinomialHelpers
lemma Bc (q n k:E3) (b:q.Prime) :
  (q:E1)^k*k.factorial*FV ((n:E1) / q) k=
   ((∏ i∈Fm k,((n:E2) - q*i):E2):E1):=by
 have h:(q:E1)≠0:=by exact_mod_cast b.ne_zero
 induction k with
 | zero=>simp
 | succ k ih =>
  rw[J0,QG,<- ih,Lp,Gu];push_cast;have a:=_8 ((n:E1) / q) k;field_simp at a;linear_combination (q:E1)^k*k.factorial*a
lemma CR (n q d k:E3) (g:q.Coprime d)
  (f:d ∣ k.factorial) :
  (d:E2) ∣ ∏ i∈Fm k,((n:E2) - q*i):=by
 obtain⟨u,v,j⟩:=g.isCoprime;let z:=u*(n:E2)
 have e:(n:E2) ≡ q*z [ZMOD d]:=by
  rw[Ia]
  exact⟨-v*n,by unfold z;linear_combination (n:E2)*j⟩
 have c (m:E3):(∏ i∈Fm m,((n:E2) - q*i)) ≡
   (q:E2)^m*((m.factorial:E2)*FV z m) [ZMOD d]:=by
  induction m with
  | zero=>simp
  | succ m ih =>
   rw[J0,Lp,Gu];push_cast;refine(ih.mul (e.sub (Int.ModEq.refl ((q:E2)*m)))).trans ?_;apply Fh (fun a:E2=>a % d);linear_combination -((q:E2)^m*q*m.factorial)*_8 z m
 have h:=Ia.mp (c k).symm
 have b:(d:E2) ∣ k.factorial:=by exact_mod_cast f
 exact(Ta (Gp (FL b _) _)).mp h
lemma CQ {q:E3} (g:q.Prime) (n k:E3) :
  ∃ c:E2,(q:E1)^_c q k*FV ((n:E1) / q) k=c:=by
 let d:=k.factorial / q^k.factorial.factorization q;have b:q^k.factorial.factorization q*d=k.factorial:=LO _ _
 obtain⟨c,f⟩:=CR n q d k (TX g (G6 k))
  (show d ∣ k.factorial from ⟨_,by rw[Ft,b]⟩)
 refine⟨c,?_⟩
 have e:d≠0:=fun a=>G6 k (by rw[<- b,a,mul_zero])
 apply Gx (show (d:E1)≠0 by exact_mod_cast e)
 have a:=Bc q n k g;change _=(d:E2)*c at f;rw[f,QG,IW,<- b,JZ,IG] at a;rw[_c,G0];linear_combination a
lemma CY (q a b:E3) :
  _c q a+_c q b<=_c q (a+b):=by
 have d:a.factorial*b.factorial ∣ (a+b).factorial:=by
  have:=Jc (PH a b);rw[Se] at this
  exact⟨(a+b).choose a,by linarith⟩
 have c:=(MF (Nat.mul_ne_zero (G6 a)
  (G6 b)) (G6 (a+b))).mpr d q
 rw[Nat.factorization_mul (G6 a) (G6 b),O_] at c
 unfold _c
 omega
lemma Bf (q:E3) {a b:E3} (h:a < b) :
  _c q a < _c q b:=by
 have c:a.factorial ∣ b.factorial:=QK h.le
 have d:=(MF (G6 a)
  (G6 b)).mpr c q
 unfold _c
 omega
lemma Cy {q:E3} (b:q.Prime) (m:E3) :
  (q - 1)*_c q m<=q*m:=by
 have l:=b.two_le
 have n:(q - 1)*m.factorial.factorization q<=m:=by
  have c:∀ j:E3,1<=j ->
    (q - 1)*∑ i∈Lr 1 (j+1),m / q^i+m / q^j<=m:=by
   intro j o
   induction j with
   | zero=>omega
   | succ j ihj =>
    by_cases hj0:j=0
    ·subst hj0
     have e:Lr 1 2={1}:=by decide
     rw[e,Finset.sum_singleton,JT];have f:=Xg m q
     have a:(q - 1)*(m / q)+m / q=q*(m / q):=by zify [b.pos];ring
     linarith
    ·rw[Finset.sum_Ico_succ_top (by omega)]
     have f:q*(m / q^(j+1))<=m / q^j:=by rw[Gu,<- SN];exact Xg (m / q^j) q
     have a:(q - 1)*(m / q^(j+1))+m / q^(j+1)=q*(m / q^(j+1)):=by zify [b.pos];ring
     have:=ihj (by omega)
     nlinarith
  by_cases hm0:m=0
  ·subst hm0;simp
  ·obtain⟨k,hk⟩:∃ k,m < q^(k+1):=⟨m,(Nat.lt_pow_self b.one_lt).trans_le
    (Hd b.pos (by omega))⟩
   have :Fact q.Prime:=⟨b⟩
   have d:Nat.log q m < k+2:=
    (Nat.log_lt_of_lt_pow hm0 hk).trans (by omega)
   have g:m.factorial.factorization q=∑ i∈Lr 1 (k+2),m / q^i:=by rw[Tz _ b,padicValNat_factorial d]
   rw[g]
   have h:=c (k+1) (by omega)
   exact VV (PH _ _) h
 unfold _c
 have :(q - 1)*m+m=q*m:=by
  zify [b.pos]
  ring
 nlinarith
lemma Be (r:E0) (g:0<=r) (k:E3) :
  |FV r k|<=(-1:E0)^k*FV (-r) k:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  have b:(0:E0) < (k:E0)+1:=by positivity
  have f:=_8 r k;have e:=_8 (-r) k
  have c:|FV r (k+1)|=|FV r k| * |r - k| / ((k:E0)+1):=by rw[eq_div_iff b.ne',Ft,<- I1 b,<- NT,f,NT]
  have d:(-1:E0)^(k+1)*FV (-r) (k+1)=
    ((-1:E0)^k*FV (-r) k)*(r+k) / ((k:E0)+1):=by
   rw[eq_div_iff b.ne']
   calc
    (-1:E0)^(k+1)*FV (-r) (k+1)*((k:E0)+1)
      =(-1:E0)^(k+1)*(((k:E0)+1)*FV (-r) (k+1)):=by ring
    _=(-1:E0)^(k+1)*(FV (-r) k*(-r - k)):=by rw[e]
    _=((-1:E0)^k*FV (-r) k)*(r+k):=by rw[Gu];ring
  rw[c,d];apply Iy _ b.le
  have a:|r - k|<=r+k:=by rw[Xq];constructor <;> linarith [FR (α:=E0) k]
  exact Jr ih a (Iz _) (VV (Iz _) ih)
lemma Cd (r:E0) (a:0<=r) (k:E3) : 0<=(-1:E0)^k*FV (-r) k:=VV (Iz _) (Be r a k)
lemma Cq (m k:E3) :
  (-1:E0)^k*FV (-(m:E0)) k<=2^(m+k):=by
 have j:(-1:E0)^k*FV (-(m:E0)) k=
   if m=0 then (if k=0 then 1 else 0) else (IJ (m+k - 1) k:E0):=by
  induction k with
  | zero=>simp
  | succ k ih =>
   by_cases hm:m=0
   ·subst hm;simp
   ·simp only [hm,↓reduceIte] at ih ⊢
    have l:(0:E0) < (k:E0)+1:=by positivity
    have o:=_8 (-(m:E0)) k
    have a:(-1:E0)^(k+1)*FV (-(m:E0)) (k+1)*((k:E0)+1)=
      ((-1:E0)^k*FV (-(m:E0)) k)*((m:E0)+k):=by
     calc
      (-1:E0)^(k+1)*FV (-(m:E0)) (k+1)*((k:E0)+1)
        =(-1:E0)^(k+1)*(((k:E0)+1)*FV (-(m:E0)) (k+1)):=by ring
      _=(-1:E0)^(k+1)*(FV (-(m:E0)) k*(-(m:E0) - k)):=by rw[o]
      _=((-1:E0)^k*FV (-(m:E0)) k)*((m:E0)+k):=by rw[Gu];ring
    rw[ih] at a
    have g:(m+(k+1) - 1).choose (k+1)*(k+1)=
      (m+k - 1).choose k*(m+k):=by
     have p:1<=m:=by omega
     have d:m+(k+1) - 1=(m+k - 1)+1:=by omega
     have c:(m+k - 1)+1=m+k:=by omega
     rw[d]
     have n:=Jc (show k+1<=(m+k - 1)+1 by omega)
     have i:=Jc (show k<=m+k - 1 by omega)
     rw[Nat.add_sub_add_right] at n
     have f:((m+k - 1)+1).choose (k+1)*(k+1)*(k.factorial*(m+k - 1 - k).factorial)=
       (m+k - 1).choose k*(m+k)*(k.factorial*(m+k - 1 - k).factorial):=by
      calc
       ((m+k - 1)+1).choose (k+1)*(k+1)*(k.factorial*(m+k - 1 - k).factorial)
         =((m+k - 1)+1).choose (k+1)*(k+1).factorial*(m+k - 1 - k).factorial:=by rw[Lp];ring
       _=((m+k - 1)+1).factorial:=n
       _=(m+k)*(m+k - 1).factorial:=by rw[Lp,c]
       _=(m+k)*((m+k - 1).choose k*k.factorial*(m+k - 1 - k).factorial):=by rw[i]
       _=(m+k - 1).choose k*(m+k)*(k.factorial*(m+k - 1 - k).factorial):=by ring
     exact Ls
      (Lh (Vu k) (Vu _)) f
    have b:((IJ (m+(k+1) - 1) (k+1):E0))*((k:E0)+1)=
      (IJ (m+k - 1) k:E0)*((m:E0)+k):=by
     exact_mod_cast g
    exact Gy l.ne' (a.trans b.symm)
 rw[j]
 split_ifs with hm l
 ·exact NC (by norm_num:(1:E0)<=2)
 ·positivity
 ·have h:(m+k - 1).choose k<=2^(m+k - 1):=Nat.choose_le_two_pow (m+k - 1) k
  have e:2^(m+k - 1)<=2^(m+k):=Hd (by decide) (by omega)
  exact_mod_cast h.trans e
lemma Bb (r:E0) {t:E0} (d:0<=t) (b:t < 1) :
  Xy (fun k=>((-1:E0)^k*FV (-r) k)*t^k) ((1 - t)^(-r)):=by
 have f:(-t)∈Vv (0:E0) 1:=by
  rw[Rl,RV,abs_neg,MP d,<- QY]
  exact(MG (by norm_num)).mpr b
 have c:=(Mb (a:=-r)).hasSum f
 have e:(1+(0+-t))=1 - t:=by ring
 rw[e] at c;refine c.congr_fun fun k=>?_;simp only [Qc,Ht,Tn,Qv]
 rw[show (-t)^k=(-1:E0)^k*t^k by rw[<- F9];ring]
 ring
lemma BM (r:E0) {w:E4} (d:‖w‖ < 1) :
  Xy (fun k=>(FV r k:E4)*w^k) ((1+w)^(r:E4)):=by
 have c:w∈Vv (0:E4) 1:=by
  rw[Rl,<- ofReal_norm,<- QY]
  exact(MG (by norm_num)).mpr d
 have b:=(Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a:=(r:E4))).hasSum c;rw[ML] at b;refine b.congr_fun fun k=>?_;simp only [Qc,Ht,Tn,Qv]
end BinomialHelpers
section PowerSeriesConstruction
variable {K:Type*} [Field K] [Fo K]
def _B (r:E1) (u:K):Uh K:=Xh fun n=>algebraMap E1 K (FV r n)*u^n
def _q (r:E0):Uh E0:=Xh fun n=>(-1:E0)^n*FV (-r) n
lemma CK (a b:E0) :
  _q a*_q b=_q (a+b):=by
 ext k;rw[Km];simp only [_q,ID,neg_add];rw[Ring.add_choose_eq k (Commute.all (-a) (-b)),GR];apply FU rfl;intro d c;rw[<- I8.mp c,G0];ring
lemma Br {b:Type*} (s:HK b) (r:b->E0) :
  ∏ i∈s,_q (r i)=_q (∑ i∈s,r i):=by
 classical
 induction s using GS with
 | empty =>
  ext k
  cases k with
  | zero=>simp[_q]
  | succ k=>simp[_q]
 | @insert a s ha ih =>
  rw[GG ha,Jt ha,ih];exact CK (r a) (∑ i∈s,r i)
lemma Ba {e:Type*} (s:HK e) (q:E3)
  (b:e->E3) (u:e->K) (g:K →ₐ[E1] E4) (h:∀ i∈s,‖g (u i)‖<=1) (k:E3) :
  ‖g (FT k (∏ i∈s,_B ((b i:E1) / q) (u i)))‖<=
   FT k (∏ i∈s,_q ((b i:E0) / q)):=by
 classical
 induction s using GS generalizing k with
 | empty =>
  cases k with
  | zero=>simp
  | succ k=>simp
 | @insert a s ha ih =>
  rw[GG ha,GG ha,Km,Km,JI];refine(Ny _ _).trans (H5 fun kl _=>?_);rw[Ff,HF]
  have f:‖g (FT kl.1 (_B ((b a:E1) / q) (u a)))‖<=
    FT kl.1 (_q ((b a:E0) / q)):=by
   simp only [_B,_q,ID,Ff,Fn,AlgHom.commutes,HF,Lx]
   have j:‖algebraMap E1 E4 (FV ((b a:E1) / q) kl.1)‖=
     |FV ((b a:E0) / q) kl.1|:=by
    have d:algebraMap E1 E0 (FV ((b a:E1) / q) kl.1)=
      FV ((b a:E0) / q) kl.1:=by
     rw[To (algebraMap E1 E0)];simp
    have c:algebraMap E1 E4 (FV ((b a:E1) / q) kl.1)=
      ((FV ((b a:E0) / q) kl.1:E0):E4):=by
     rw[<- d];exact(Complex.ofReal_ratCast _).symm
    rw[c,I3,Hc]
   rw[j]
   exact(S9 (Iz _)
    (pow_le_one₀ (Go _) (h a (II _ _)))).trans
    (Be _ (by positivity) kl.1)
  exact Jr f (ih (fun i hi=>h i (IU hi)) kl.2)
   (Go _)
   (by simp only [_q,ID];exact Cd _ (by positivity) kl.1)
lemma Co {r:Type*} (s:HK r) (q:E3)
  (b:r->E3) (u:r->K) (d:K →ₐ[E1] E4) (j:∀ i∈s,‖d (u i)‖<=1)
  {t:E0} (p:|t| < 1) :
  Xy (fun k=>d (FT k (∏ i∈s,_B ((b i:E1) / q) (u i)))*(t:E4)^k)
   (∏ i∈s,(1+d (u i)*(t:E4))^(((b i:E0) / q:E0):E4)):=by
 classical
 induction s using GS with
 | empty =>
  rw[O3,O3]
  have :(fun k=>d (FT k (1:Uh K))*(t:E4)^k)=
    fun k=>if k=0 then (1:E4) else 0:=by
   ext k;cases k <;> simp
  rw[this];exact hasSum_ite_eq 0 1
 | @insert a s ha ih =>
  rw[GG ha,GG ha]
  have n:‖d (u a)*(t:E4)‖ < 1:=by rw[HF,I3,Hc];exact(TH (Iz t) (j a (II _ _))).trans_lt p
  have x:Xy (fun k=>d (FT k (_B ((b a:E1) / q) (u a)))*(t:E4)^k)
    ((1+d (u a)*(t:E4))^(((b a:E0) / q:E0):E4)):=by
   refine(BM ((b a:E0) / q) n).congr_fun fun k=>?_;simp only [_B,ID,Ff,Fn,AlgHom.commutes]
   have w:algebraMap E1 E4 (FV ((b a:E1) / q) k)=
     FV (((b a:E0) / q:E0):E4) k:=by
    rw[To (algebraMap E1 E4)];congr 1;simp
   have h:((FV ((b a:E0) / q) k:E0):E4)=FV (((b a:E0) / q:E0):E4) k:=To Complex.ofRealHom ((b a:E0) / q) k;rw[w,<- h,F9];ring
  have f:HY fun k =>
    ‖d (FT k (_B ((b a:E1) / q) (u a)))*(t:E4)^k‖:=by
   have l:=(Bb ((b a:E0) / q) (Iz t) p).summable;refine l.of_nonneg_of_le (fun _=>Go _) fun k=>?_;rw[HF,Lx,I3,Hc]
   have e:=Ba {a} q b u d (fun i hi=>by
    rw[Nj.mp hi];exact j a (II _ _)) k
   simp only [TA,_q,ID] at e;exact FY e (OD (Iz t) k)
  have v:=ih (fun i hi=>j i (IU hi))
  have g:HY fun k =>
    ‖d (FT k (∏ i∈s,_B ((b i:E1) / q) (u i)))*(t:E4)^k‖:=by
   have l:=(Bb (∑ i∈s,(b i:E0) / q) (Iz t) p).summable;refine l.of_nonneg_of_le (fun _=>Go _) fun k=>?_;rw[HF,Lx,I3,Hc];have e:=Ba s q b u d (fun i hi=>j i (IU hi)) k;rw[Br s (fun i=>(b i:E0) / q),_q,ID] at e;exact FY e (OD (Iz t) k)
  have c:=tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm f g;have o:=(summable_norm_sum_mul_antidiagonal_of_summable_norm f g).of_norm;rw[x.tsum_eq,v.tsum_eq] at c;rw[c];refine o.hasSum.congr_fun fun k=>?_;rw[Km,JI,H6];apply FU rfl;intro y m;rw[Ff,<- I8.mp m,G0];ring
lemma CV {l:Type*} (s:HK l) {q:E3} (p:q.Prime)
  (b:l->E3) (u:l->EZ K) (k:E3) :
  ∃ c:EZ K,(q:K)^(_c q k)*
   FT k (∏ i∈s,_B ((b i:E1) / q) (u i:K))=(c:K):=by
 classical
 induction s using GS generalizing k with
 | empty =>
  cases k with
  | zero=>exact⟨1,by simp[_c]⟩
  | succ k=>exact⟨0,by simp⟩
 | @insert a s ha ih =>
  rw[GG ha,Km,GR]
  have d (kl:E3 × E3) (hkl:kl∈JB k) :
    ∃ c:EZ K,(q:K)^(_c q k)*(FT kl.1 (_B ((b a:E1) / q) (u a:K))*
     FT kl.2 (∏ i∈s,_B ((b i:E1) / q) (u i:K)))=(c:K):=by
   obtain⟨h,j⟩:=CQ p (b a) kl.1;obtain⟨n,g⟩:=ih kl.2
   have o:_c q kl.1+_c q kl.2<=_c q k:=by rw[<- I8.mp hkl];exact CY q kl.1 kl.2
   let e:=_c q k - (_c q kl.1+_c q kl.2);refine⟨(q:EZ K)^e *(h:EZ K)*(u a)^kl.1*n,?_⟩
   have m:_c q k=e+_c q kl.1+_c q kl.2:=by omega
   have f:(q:K)^(_c q kl.1)*
     algebraMap E1 K (FV ((b a:E1) / q) kl.1)=(h:K):=by
    have:=Fh (algebraMap E1 K) j
    simpa [Ff,Fn] using this
   simp only [_B,ID,Ff,Fn,FX,G8];rw[m,G0,G0]
   calc
    (q:K)^e *(q:K)^(_c q kl.1)*(q:K)^(_c q kl.2)*(algebraMap E1 K (FV ((b a:E1) / q) kl.1)*(u a:K)^kl.1*FT kl.2 (∏ i∈s,_B ((b i:E1) / q) (u i:K)))
      =(q:K)^e *((q:K)^(_c q kl.1)*algebraMap E1 K (FV ((b a:E1) / q) kl.1))*(u a:K)^kl.1*((q:K)^(_c q kl.2)*
        FT kl.2 (∏ i∈s,_B ((b i:E1) / q) (u i:K))):=by ring
    _=(q:K)^e *(h:K)*(u a:K)^kl.1*(n:K):=by rw[f,g]
  choose c hc using d;refine⟨∑ kl∈(JB k).attach,c kl.1 kl.2,?_⟩;change _=algebraMap (EZ K) K _;rw[JI,<- Vo (JB k)];exact FU rfl fun kl _=>hc kl.1 kl.2
lemma CW {r:Type*} (s:HK r) {q:E3} (w:q.Prime)
  (d:r->E3) (u:r->EZ K) (k:E3) :
  ∃ c:EZ K,(q:K)^k*(k.factorial:K)*FT k (∏ i∈s,_B ((d i:E1) / q) (u i:K))=(c:K) /\
   (q:EZ K) ∣ c - (∑ i∈s,(d i:EZ K)*u i)^k:=by
 classical
 induction s using GS generalizing k with
 | empty =>
  cases k with
  | zero=>exact⟨1,by simp,by simp⟩
  | succ k=>exact⟨0,by simp,by simp⟩
 | @insert a s ha ih =>
  rw[GG ha,Jt ha,Km,GR]
  have e (n:E3) :
    ∃ c1:EZ K,(q:K)^n*(n.factorial:K)*FT n (_B ((d a:E1) / q) (u a:K))=(c1:K) /\
     (q:EZ K) ∣ c1 - ((d a:EZ K)*u a)^n:=by
   let P:E2:=∏ j∈Fm n,((d a:E2) - q*j);refine⟨(P:EZ K)*(u a)^n,?_,?_⟩
   ·have h:=Fh (algebraMap E1 K) (Bc q (d a) n w);simp only [Ff,Fn,FX,G8] at h;simp only [_B,ID,Ff,Fn,G8]
    calc
     (q:K)^n*(n.factorial:K)*(algebraMap E1 K (FV ((d a:E1) / q) n)*(u a:K)^n)
       =((q:K)^n*(n.factorial:K)*
        algebraMap E1 K (FV ((d a:E1) / q) n))*(u a:K)^n:=by ring
     _=(P:K)*(u a:K)^n:=by rw[h]
   ·have v:(q:E2) ∣ P - (d a:E2)^n:=by
     have l:P ≡ (d a:E2)^n [ZMOD q]:=by
      unfold P
      clear ih
      induction n with
      | zero=>simp
      | succ n ihn =>
       rw[J0,Gu];refine ihn.mul ?_;rw[Ia]
       exact⟨n,by ring⟩
     exact Ia.mp l.symm
    have p:(q:EZ K) ∣ (P:EZ K) - (d a:EZ K)^n:=by simpa using LZ (FP (EZ K)) v
    rw[F9,<- VQ];exact FL p _
  choose c1 hc1 hc1m using e;choose c2 hc2 hc2m using ih;refine⟨∑ b∈JB k,(IJ k b.1:EZ K)*c1 b.1*c2 b.2,?_,?_⟩
  ·change _=algebraMap (EZ K) K _;rw[JI];apply FU rfl;intro b o;have m:=I8.mp o
   have t:((b.1+b.2).factorial:K)=
     (IJ (b.1+b.2) b.1:K)*(b.1.factorial:K)*(b.2.factorial:K):=by
    have f:=Jc (PH b.1 b.2);rw[Se] at f;exact_mod_cast f.symm
   rw[<- m,G0,t];simp only [Ff,FX]
   calc
    (q:K)^b.1*(q:K)^b.2*((IJ (b.1+b.2) b.1:K)*(b.1.factorial:K)*(b.2.factorial:K))*(FT b.1 (_B ((d a:E1) / q) (u a:K))*FT b.2 (∏ i∈s,_B ((d i:E1) / q) (u i:K)))
      =(IJ (b.1+b.2) b.1:K)*((q:K)^b.1*(b.1.factorial:K)*FT b.1 (_B ((d a:E1) / q) (u a:K)))*
       ((q:K)^b.2*(b.2.factorial:K)*
        FT b.2 (∏ i∈s,_B ((d i:E1) / q) (u i:K))):=by ring
    _=(IJ (b.1+b.2) b.1:K)*(c1 b.1:K)*(c2 b.2:K):=by rw[hc1,hc2]
  ·rw[W6,<- Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j=>((d a:EZ K)*u a)^i*(∑ i∈s,(d i:EZ K)*u i)^j*(IJ k i:EZ K)),
    <- GX]
   apply Lt;intro b _
   have g:(IJ k b.1:EZ K)*c1 b.1*c2 b.2 - ((d a:EZ K)*u a)^b.1*(∑ i∈s,(d i:EZ K)*u i)^b.2*(IJ k b.1:EZ K)=
     (IJ k b.1:EZ K)*((c1 b.1 - ((d a:EZ K)*u a)^b.1)*c2 b.2+
      ((d a:EZ K)*u a)^b.1*(c2 b.2 - (∑ i∈s,(d i:EZ K)*u i)^b.2)):=by ring
   rw[g]
   exact Gp (M7 (FL (hc1m b.1) _)
    (Gp (hc2m b.2) _)) _
end PowerSeriesConstruction
lemma Cl {K:Type*} [Field K] [Fo K] {l q:E3} [FQ l]
  [E8 {l} E1 K] (g:q.Prime) (v:q.Coprime l)
  {a:EZ K} {m:E3} (h:(q:EZ K) ∣ a^m):(q:EZ K) ∣ a:=by
 have c:∀ b:EZ K,(q:EZ K) ∣ b^q->(q:EZ K) ∣ b:=by
  intro b u
  by_cases hu:Nw (q:EZ K)
  ·exact hu.dvd
  have :Fact q.Prime:=⟨g⟩;let I:=E7 {(q:EZ K)};let d:=Fb I;have :Xu (EZ K ⧸ I) q:=Xf _ q hu;let k:=(E_ l K).symm (Os q v);let j:=FG Gal(K/E1) (EZ K) k
  have r (x:EZ K):d (j x)=(d x)^q:=by
   have e:=FK l E1 K
   have i:x∈O9 E2 ({e.toInteger}:Set (EZ K)):=by rw[SE e];trivial
   change d (j x)=Yo _ q (d x)
   induction i using IX with
   | mem y hy =>
    obtain rfl:=Hj.mp hy;change d (k•e.toInteger)=(d e.toInteger)^q;rw[F3 l K k e.toInteger_isPrimitiveRoot.pow_eq_one]
    unfold k
    rw[Gf,Ld,JO,<- Xx q e.toInteger_isPrimitiveRoot.pow_eq_one,Fn]
   | algebraMap z=>simp
   | add x y _ _ i hy=>rw[IT,IT,IT,IT,i,hy]
   | mul x y _ _ i hy=>rw[Ff,Ff,Ff,Ff,i,hy]
  have t:d (j b)=0:=by rw[r,<- Fn,Fq,Fz];exact u
  have p:(q:EZ K) ∣ j b:=Fz.mp (Fq.mp t)
  simpa using LZ j.symm p
 induction m using R8 with
 | h m ih =>
  cases m with
  | zero =>
   rw[LX] at h;exact h.trans (one_dvd a)
  | succ m =>
   by_cases hm:m+1<=1
   ·simpa [show m=0 by omega] using h
   ·have f:(q:EZ K) ∣ (a^((m+q) / q))^q:=by
     rw[<- FE]
     have n:m+1<=(m+q) / q*q:=by have:=Nat.lt_div_mul_add (a:=m+q) g.pos;have s:=g.two_le;omega
     exact h.trans (KM a n)
    have o:(m+q) / q < m+1:=by rw[LA g.pos];have:=g.two_le;nlinarith
    exact ih _ o (c _ f)
lemma As {K:Type*} [Field K] [Fo K] {l q:E3} [FQ l]
  [E8 {l} E1 K] (v:q.Prime) (oq:Odd q) (hc:q.Coprime l)
  {w:K} (hw:w^q=1):w=1:=by
 by_contra hne
 have j:OF E2 w:=J3 v.pos (by rw[hw];exact Ui)
 let w₀:EZ K:=⟨w,j⟩;have b:w₀^q=1:=Fd hw;have g:w₀≠1:=fun h=>hne (Fh Hk h)
 have a5:(q:EZ K) ∣ (1 - w₀)^q:=by
  have f:(1 - w₀)^q=1 - w₀^q+∑ i∈Lr 1 q,
    (IJ q i:EZ K)*(-w₀)^i:=by
   have h1:(1 - w₀)^q=∑ i∈Fm (q+1),(IJ q i:EZ K)*(-w₀)^i:=by rw[sub_eq_add_neg,Mj,W6];apply FU rfl;intro i _;rw[GM,F8,Ft]
   rw[h1,Kk,M0 _ v.pos];simp[oq.neg_pow];ring
  rw[f,b,K_,ML];apply Lt;intro i hi;have a4:=Nh.mp hi
  have m:q ∣ q.choose i:=v.dvd_choose_self (by omega) a4.2
  exact FL (Vw m) _
 have a0:(q:EZ K) ∣ 1 - w₀:=Cl v hc a5
 have c:∑ i∈Fm q,w₀^i=0:=by
  have y:(w₀ - 1)*∑ i∈Fm q,w₀^i=0:=by rw[QM,b,K_]
  exact(mul_eq_zero.mp y).resolve_left (sub_ne_zero.mpr g)
 have n:(q:EZ K)=∑ i∈Fm q,(1 - w₀^i):=by rw[GX,c,Rb,G1,Rz,GJ,F8]
 obtain⟨t,ht⟩:=a0
 have s:∀ i:E3,(q:EZ K)^2 ∣ (1 - w₀^i) - (i:EZ K)*(1 - w₀):=by
  intro i
  induction i with
  | zero=>simp
  | succ i ihi =>
   have a3:(1 - w₀^(i+1)) - ((i+1:E3):EZ K)*(1 - w₀)=
     ((1 - w₀^i) - (i:EZ K)*(1 - w₀)) - (1 - w₀)*(1 - w₀^i):=by
    push_cast;rw[Gu];ring
   rw[a3];apply RH ihi;have x:(q:EZ K) ∣ 1 - w₀:=⟨t,ht⟩;have a7:(q:EZ K) ∣ 1 - w₀^i:=x.trans (one_sub_dvd_one_sub_pow w₀ i);rw[sq];exact OS x a7
 have a2:(q:EZ K)^2 ∣ (q:EZ K):=by
  have a:(q:EZ K)^2 ∣ ∑ i∈Fm q,((1 - w₀^i) - (i:EZ K)*(1 - w₀)):=Lt fun i _=>s i;rw[GX,<- n,<- H6] at a
  have z:(q:EZ K) ∣ ∑ i∈Fm q,(i:EZ K):=by
   have a1:∑ i∈Fm q,i=q*(q - 1) / 2:=Finset.sum_range_id q;obtain⟨k,hk⟩:=oq
   have r:∑ i∈Fm q,i=q*k:=by
    rw[a1,hk,show 2*k+1 - 1=2*k by omega,
     show (2*k+1)*(2*k)=2*((2*k+1)*k) by ring,
     Nat.mul_div_cancel_left _ (by decide)]
   refine⟨(k:EZ K),?_⟩;have:=Fh (Nat.cast (R:=EZ K)) r
   simpa [QJ,JZ] using this
  have e:(q:EZ K)^2 ∣ (∑ i∈Fm q,(i:EZ K))*(1 - w₀):=by rw[sq];exact OS z ⟨t,ht⟩
  exact(Ta e).mp a
 obtain⟨u,hu⟩:=a2
 have a6:(q:EZ K)*u=1:=by
  apply Gx (show (q:EZ K)≠0 by exact_mod_cast v.ne_zero)
  rw[F8,<- F0,<- sq,<- hu]
 have d:=Fh (GH E2) a6;rw[Ff,FD,H7] at d;have p:(q:E2)^(Fl E2 (EZ K)) ∣ 1:=⟨GH E2 u,d.symm⟩
 have a8:1<=Fl E2 (EZ K):=by rw[H2];exact Module.finrank_pos.nat_succ_le
 have o:(q:E2) ∣ 1:=(Gl (q:E2) (by omega)).trans p
 exact v.not_dvd_one (by exact_mod_cast o)
set_option maxHeartbeats 2000000 in
lemma Er {p q:E3} [Fact p.Prime] (hq:q.Prime) (op:Odd p) (oq:Odd q)
  (c6:59<=q) (lt:q < p)
  {K:Type*} [Field K] [Fo K] [E8 {p} E1 K] [Gz K]
  {z:EZ K} (hz:Fj z p)
  {x y:E2} (hx:x≠0) (hy:y≠0) (e:x^p - y^q=1)
  (o:Gal(K/E1)->E3)
  (aq:∀ l,o (((Ge K).restrictScalars E1)*l)=o l)
  (ca:∃ l,o l≠0)
  (bz:q ∣ ∑ l,o l)
  (cl:∑ l,o l<=q*(p - 1) / 2)
  (bx:∃ α:K,α^q=∏ l:Gal(K/E1),((x:K) - (l (z:K)))^(o l)) :
  ∀ l,q ∣ o l:=by
 classical
 have hp:p.Prime:=IC;have :FQ p:=⟨hp.ne_zero⟩;let j:Gal(K/E1):=(Ge K).restrictScalars E1;have bo (a:K):j a=Ge K a:=rfl;have bb:q.Coprime p:=(HW hq hp).mpr lt.ne;obtain⟨α,bq⟩:=bx;obtain⟨m,a6⟩:=bz
 have b8:0 < m:=by
  by_contra hm0
  have bp:m=0:=by omega
  rw[bp,mul_zero] at a6;obtain⟨bi,cd⟩:=ca;have:=P1 (f:=o) (fun _ _=>Mo _) (Fx bi);omega
 have bd:2*m<=p - 1:=by have :q*m<=q*(p - 1) / 2:=a6 ▸ cl;have h2:=J9 (q*(p - 1)) 2;nlinarith [hq.pos]
 have cq:=(Qa hp hq op oq lt hx hy e).1
 have bc:(q:E0)^(p - 1)<=|(x:E0)|:=by
  have h1:q^(p - 1)<=x.natAbs:=by omega
  have h2:(q:E0)^(p - 1)<=(x.natAbs:E0):=by exact_mod_cast h1
  have h3:(x.natAbs:E0)=|(x:E0)|:=by
   have :((x.natAbs:E2):E0)=|(x:E0)|:=by rw[Ks,Int.cast_abs]
   exact(IW x.natAbs).symm.trans this
  rw[<- h3];exact h2
 have cc:(4:E0)<=|(x:E0)|:=by
  have ct:(59:E0)^2<=(q:E0)^(p - 1):=by
   calc
    (59:E0)^2<=(q:E0)^2:=JR (by norm_num) (by exact_mod_cast c6) 2
    _<=(q:E0)^(p - 1):=KT (by exact_mod_cast hq.one_le) (by omega)
  linarith
 have ae:(x:E0)≠0:=by exact_mod_cast hx
 have b7:(x:K)≠0:=by exact_mod_cast hx
 have ch:|(1 / (x:E0))|<=1/4:=by
  rw[YH,W7]
  exact(VN (abs_pos.mpr ae) (by norm_num)).mpr (by linarith)
 have au:|(1 / (x:E0))| < 1:=by linarith
 let w:K:=α / (x:K)^m
 have r:w^q=∏ l:Gal(K/E1),(1 - (l (z:K)) / (x:K))^(o l):=by
  unfold w
  rw[Pm,bq,<- FE,Ft m q,<- a6,<- J1,<- Mc];apply Fu rfl;intro l _;rw[<- Pm,W2,SB b7]
 have ao:OF E2 α:=by
  have a0:OF E2 (∏ l:Gal(K/E1),((x:K) - l (z:K))^(o l)):=by refine Zx _ fun l _=>ZA ?_ _;refine ZB (isIntegral_intCast x) ?_;change OF E2 (l (algebraMap (EZ K) K z));exact(z.2).map l
  rw[<- bq] at a0;exact J3 hq.pos a0
 let a4:EZ K:=⟨α,ao⟩;let u (l:Gal(K/E1)):EZ K:=-(l•z)
 have v (l:Gal(K/E1)):(u l:K)=-(l (z:K)):=by change -(algebraMap (EZ K) K (l•z))=-(l (algebraMap (EZ K) K z));rfl
 let F:Uh K:=∏ l:Gal(K/E1),_B ((o l:E1) / q) (u l:K)
 have a3 (n:K →ₐ[E1] E4) (l:Gal(K/E1)):‖n (u l:K)‖=1:=by
  rw[v,NW,SA]
  have hr:Fj (n (l (z:K))) p:=
   ((hz.map_of_injective (Fg (EZ K) K)).map_of_injective
    l.injective).map_of_injective n.injective
  exact hr.norm'_eq_one hp.ne_zero
 have aj:w≠0:=by
  intro h0;rw[h0,LY hq.ne_zero] at r;obtain⟨l,_,co⟩:=Sf.mp r.symm;have h1:=Mz co;let n:=(Kt (inferInstance:SF (K →+*E4))).toRatAlgHom
  have h2:n (1 - l (z:K) / (x:K))=0:=by rw[h1,La]
  rw[Gj,FD,Uj,G8] at h2
  have h3:‖n (l (z:K))‖=|(x:E0)|:=by
   have :n (l (z:K))=(x:E4):=
    (RI (by exact_mod_cast hx:(x:E4)≠0)).mp (sub_eq_zero.mp h2).symm
   rw[this,Nk]
  have h4:=a3 n l;rw[v,NW,SA] at h4;linarith
 have ak:j w=w:=by
  have ad:(j w)^q=w^q:=by rw[<- Fn,r,G4];refine Ii (Kz j) _ _ fun l=>?_;rw[Fn,Gj,FD,Uj,G8];change(1 - (j (l (z:K))) / (x:K))^(o l)=(1 - ((j*l) (z:K)) / (x:K))^(o (j*l));rw[aq l];rfl
  have hu:(j w / w)^q=1:=by rw[Pm,ad,SB (Gb q aj)]
  exact(RI aj).mp (As hq oq bb hu)
 have bl (n:K →ₐ[E1] E4) :
   Xy (fun k=>n (FT k F)*((1 / (x:E0):E0):E4)^k) (n w):=by
  have hs:=Co FN q o (fun l=>(u l:K)) n
   (fun l _=>(a3 n l).le) au
  set S:=∏ l:Gal(K/E1),(1+n (u l:K)*((1 / (x:E0):E0):E4))^(((o l:E0) / q:E0):E4)
  have b3:S^q=(n w)^q:=by
   unfold S
   rw[<- He,<- Fn,r,G4];apply Fu rfl;intro l _;rw[<- Complex.cpow_nat_mul,Fn,Gj,FD,Uj,G8,v,NW]
   have c3:(q:E4)*(((o l:E0) / q:E0):E4)=((o l:E3):E4):=by
    push_cast
    exact K0 _ (by exact_mod_cast hq.ne_zero)
   rw[c3,Complex.cpow_natCast];congr 1;push_cast;ring
  have a9:NA E4 (n w)=n w:=by have hc:=Jd K n.toRingHom w;change n (j w)=NA E4 (n w) at hc;rw[<- hc,ak]
  have ap:NA E4 S=S:=by
   unfold S
   rw[G4];refine Ii (Kz j) _ _ fun l=>?_;change NA E4 ((1+n (u l:K)*((1 / (x:E0):E0):E4))^(((o l:E0) / q:E0):E4))=(1+n (u (j*l):K)*((1 / (x:E0):E0):E4))^(((o (j*l):E0) / q:E0):E4);rw[aq l]
   have c0:NA E4 (1+n (u l:K)*((1 / (x:E0):E0):E4))=
     1+n (u (j*l):K)*((1 / (x:E0):E0):E4):=by
    rw[IT,FD,Ff,Uw,v,v,NW,NW,NW];congr 3;exact(Jd K n.toRingHom (l (z:K))).symm
   have cu:0 < (1+n (u l:K)*((1 / (x:E0):E0):E4)).re:=by
    have br:‖n (u l:K)*((1 / (x:E0):E0):E4)‖ < 1:=by rw[HF,a3 n l,F7,I3,Hc];exact au
    have h1:=(abs_lt.mp ((Xw (n (u l:K)*((1 / (x:E0):E0):E4))).trans_lt
     br)).1
    have h2:(1+n (u l:K)*((1 / (x:E0):E0):E4)).re=
      1+(n (u l:K)*((1 / (x:E0):E0):E4)).re:=by simp
    linarith
   have ax:(1+n (u l:K)*((1 / (x:E0):E0):E4)).arg≠Real.pi:=by intro cm;have cr:=Complex.arg_eq_pi_iff.mp cm;linarith
   have c7:=Fh (NA E4)
    (Complex.cpow_conj (1+n (u l:K)*((1 / (x:E0):E0):E4))
     (((o l:E0) / q:E0):E4) ax)
   rw[c0,Uw,Complex.conj_conj] at c7;exact c7
  have a2:n w=((n w).re:E4):=(SQ.mp a9).symm;have ag:S=(S.re:E4):=(SQ.mp ap).symm
  have ar:(S.re)^q=((n w).re)^q:=by
   have h1:((S.re:E4)^q)=(((n w).re:E4)^q):=by rw[<- ag,<- a2,b3]
   exact_mod_cast h1
  have az:S.re=(n w).re:=oq.pow_injective ar
  have a7:S=n w:=by rw[ag,a2,az]
  rw[<- a7];exact hs
 choose c hc using fun k=>CV FN hq o u k;let P:EZ K:=∑ k∈Fm (m+1),(q:EZ K)^(_c q m - _c q k)*c k*(x:EZ K)^(m - k);let β:EZ K:=(q:EZ K)^(_c q m)*a4 - P
 have aa (n:K →ₐ[E1] E4):‖_u n β‖ < 1:=by
  have ay:_u n β=((q:E4)^(_c q m)*(x:E4)^m)*
    (n w - ∑ k∈Fm (m+1),
     n (FT k F)*((1 / (x:E0):E0):E4)^k):=by
   have hP:_u n P=((q:E4)^(_c q m)*(x:E4)^m)*
     ∑ k∈Fm (m+1),
      n (FT k F)*((1 / (x:E0):E0):E4)^k:=by
    unfold P
    rw[JI,GR];apply FU rfl;intro k hk;have c9:k<=m:=Nat.lt_succ_iff.mp (Hm.mp hk)
    have c2:_c q k<=_c q m:=by
     rcases c9.eq_or_lt with rfl | bw
     ·exact MW
     ·exact(Bf q bw).le
    have cf:n (c k:K)=(q:E4)^(_c q k)*n (FT k F):=by
     have:=Fh n (hc k)
     simpa [Ff,Fn,FX] using this.symm
    change n (((q:EZ K)^(_c q m - _c q k)*c k*(x:EZ K)^(m - k):EZ K):K)=_;simp only [Ff,Fn,FX,G8,cf]
    have be:(x:E4)≠0:=by exact_mod_cast hx
    have b1:(q:E4)^(_c q m - _c q k)*(q:E4)^(_c q k)=
      (q:E4)^(_c q m):=by
     rw[<- G0,FH c2]
    have b0:(x:E4)^m*((1 / (x:E0):E0):E4)^k=(x:E4)^(m - k):=by push_cast;rw[YH,Oo,mul_inv_eq_iff_eq_mul₀ (Gb k be),<- G0,FH c9]
    calc
     (q:E4)^(_c q m - _c q k)*((q:E4)^(_c q k)*n (FT k F))*(x:E4)^(m - k)
       =((q:E4)^(_c q m - _c q k)*(q:E4)^(_c q k))*
         (x:E4)^(m - k)*n (FT k F):=by ring
     _=(q:E4)^(_c q m)*((x:E4)^m*((1 / (x:E0):E0):E4)^k)*
         n (FT k F):=by rw[b1,b0]
     _=(q:E4)^(_c q m)*(x:E4)^m*
         (n (FT k F)*((1 / (x:E0):E0):E4)^k):=by ring
   have b9:_u n ((q:EZ K)^(_c q m)*a4)=
     (q:E4)^(_c q m)*(x:E4)^m*n w:=by
    change n (((q:EZ K)^(_c q m)*a4:EZ K):K)=_;simp only [Ff,Fn,FX];change(q:E4)^(_c q m)*n α=(q:E4)^(_c q m)*(x:E4)^m*n (α / (x:K)^m);rw[Uj,Fn,G8]
    have be:(x:E4)^m≠0:=Gb m (by exact_mod_cast hx)
    field_simp [be]
   unfold β
   rw[Gj,b9,hP,NS]
  rw[ay,HF,HF,Lx,Lx,LM,Nk]
  have bk:‖n w - ∑ k∈Fm (m+1),n (FT k F)*((1 / (x:E0):E0):E4)^k‖<=
    4^(m+1)* |(1 / (x:E0))|^(m+1):=by
   have h1:=(UH (m+1)).mpr (bl n)
   have ck:2* |(1 / (x:E0))| < 1:=by linarith
   have bf:=(Rm (by positivity:0<=2* |(1 / (x:E0))|) ck).mul_left
    ((2:E0)^m*(2* |(1 / (x:E0))|)^(m+1))
   have c5:∀ i:E3,‖n (FT (i+(m+1)) F)*((1 / (x:E0):E0):E4)^(i+(m+1))‖<=
     ((2:E0)^m*(2* |(1 / (x:E0))|)^(m+1))*(2* |(1 / (x:E0))|)^i:=by
    intro i;rw[HF,Lx,I3,Hc]
    have bt:=Ba FN q o (fun l=>(u l:K)) n
     (fun l _=>(a3 n l).le) (i+(m+1))
    have b2:∑ l:Gal(K/E1),((o l:E0) / q)=(m:E0):=by
     rw[<- TU,<- QJ,a6,JZ,
      P_ _ (by exact_mod_cast hq.ne_zero)]
    rw[Br FN (fun l=>(o l:E0) / q),b2,_q,ID] at bt;have cp:=bt.trans (Cq m (i+(m+1)))
    calc
     ‖n (FT (i+(m+1)) F)‖* |(1 / (x:E0))|^(i+(m+1))
       <=2^(m+(i+(m+1)))* |(1 / (x:E0))|^(i+(m+1)):=FY cp (OD (Iz _) _)
     _=((2:E0)^m*(2* |(1 / (x:E0))|)^(m+1))*(2* |(1 / (x:E0))|)^i:=by rw[F9,F9,G0,G0,G0];ring
   refine(h1.norm_le_of_bounded bf c5).trans ?_
   have bs:(1 - 2* |(1 / (x:E0))|)⁻¹<=2:=by
    rw[VN (by linarith) (by norm_num)]
    linarith
   calc
    (2:E0)^m*(2* |(1 / (x:E0))|)^(m+1)*(1 - 2* |(1 / (x:E0))|)⁻¹
      <=(2:E0)^m*(2* |(1 / (x:E0))|)^(m+1)*2:=
       Fv bs (by positivity)
    _=4^(m+1)* |(1 / (x:E0))|^(m+1):=by
       rw[F9,show (4:E0)=2*2 by norm_num,F9,Gu (2:E0) m]
       ring
  have am:(q:E0)^(_c q m)* |(x:E0)|^m*‖n w - ∑ k∈Fm (m+1),n (FT k F)*((1 / (x:E0):E0):E4)^k‖<=
    (q:E0)^(_c q m)*4^(m+1) / |(x:E0)|:=by
   have h1:=Fv bk
    (by positivity:0<=(q:E0)^(_c q m)* |(x:E0)|^m)
   refine h1.trans_eq ?_;rw[YH,W7,Oo,Gu |(x:E0)| m];have bg:|(x:E0)|≠0:=abs_ne_zero.mpr ae;field_simp [bg]
  refine am.trans_lt ?_;rw[div_lt_one (abs_pos.mpr ae)]
  suffices hlt_nat:q^(_c q m)*4^(m+1) < q^(p - 1) by
   have hR:(q:E0)^(_c q m)*4^(m+1) < (q:E0)^(p - 1):=by exact_mod_cast hlt_nat
   exact hR.trans_le bc
  apply lt_of_pow_lt_pow_left₀ (q - 1) (Mo _);rw[F9,<- FE,<- FE,<- FE];have hE:=Cy hq m
  have h1:q^(_c q m*(q - 1))<=q^(q*m):=
   Hd hq.pos (by rw[Ft];exact hE)
  have h4:4^((m+1)*(q - 1))<=16^(m*(q - 1)):=by
   rw[show (16:E3)=4^2 by norm_num,<- FE]
   exact Hd (by decide) (by nlinarith)
  have cn:16^(m*(q - 1)) < q^(m*(q - 2)):=by
   rw[Ft m (q - 1),Ft m (q - 2),FE,FE];apply Nat.pow_lt_pow_left _ b8.ne'
   have b4:16^(q - 1)=16*16^(q - 2):=by rw[<- HR,show q - 2+1=q - 1 by omega]
   have aw:16*16^(q - 2) < 59^(q - 2):=by
    have bm:16*16^(q - 2) < (3*16)^(q - 2):=by
     rw[F9]
     have h3:16 < 3^(q - 2):=
      (show 16 < 3^3 by decide).trans_le (Hd (by decide) (by omega))
     exact M1 h3 (by positivity)
    exact bm.trans_le (H3 (by decide) (q - 2))
   exact(b4 ▸ aw).trans_le (H3 c6 (q - 2))
  have cg:q*m+m*(q - 2)<=(p - 1)*(q - 1):=by
   have :q*m+m*(q - 2)=2*m*(q - 1):=by zify [show 1<=q by omega,show 2<=q by omega];ring
   rw[this];exact Ib (q - 1) bd
  calc
   q^(_c q m*(q - 1))*4^((m+1)*(q - 1))
     <=q^(q*m)*16^(m*(q - 1)):=Pa h1 h4
   _ < q^(q*m)*q^(m*(q - 2)):=J2 cn (by positivity)
   _=q^(q*m+m*(q - 2)):=(G0 _ _ _).symm
   _<=q^((p - 1)*(q - 1)):=Hd hq.pos cg
 have an:β=0:=by
  by_contra b5
  have ce:(1:E0)<=∏ n:K →ₐ[E1] E4,‖_u n β‖:=by rw[AQ];exact_mod_cast T0 (L2.mpr b5)
  have cb:∏ n:K →ₐ[E1] E4,‖_u n β‖ < 1:=by
   have c8:SF (K →ₐ[E1] E4):=⟨(Kt (inferInstance:SF (K →+*E4))).toRatAlgHom⟩
   simpa using Finset.prod_lt_prod_of_nonempty (s:=FN)
    (f:=fun n:K →ₐ[E1] E4=>‖_u n β‖) (g:=fun _=>(1:E0))
    (fun n _=>norm_pos_iff.mpr ((Gm _ (BC n)).mpr b5))
    (fun n _=>aa n) Finset.univ_nonempty
  linarith
 have bh:(q:EZ K) ∣ c m:=by
  have bn:P=(q:EZ K)^(_c q m)*a4:=(sub_eq_zero.mp an).symm
  have ba:P=c m+∑ k∈Fm m,
    (q:EZ K)^(_c q m - _c q k)*c k*(x:EZ K)^(m - k):=by
   unfold P
   rw[Kk,Yx,Yx,LX,LX,F7,F8,Mj]
  have ai:(q:EZ K) ∣ P:=by
   rw[bn]
   have cs:1<=_c q m:=by unfold _c;omega
   exact FL (Gl _ (by omega)) _
  have a5:(q:EZ K) ∣ ∑ k∈Fm m,
    (q:EZ K)^(_c q m - _c q k)*c k*(x:EZ K)^(m - k):=by
   apply Lt;intro k hk;have bw:=Bf q (Hm.mp hk)
   exact FL (FL (Gl _ (by omega)) _) _
  rw[ba] at ai;exact(dvd_add_left a5).mp ai
 obtain⟨c1,bu,al⟩:=CW FN hq o u m
 have b6:(q:EZ K) ∣ c1:=by
  let d:=m.factorial / q^(m.factorial.factorization q);have hd:q^(m.factorial.factorization q)*d=m.factorial:=LO _ _
  have c4:c1=(d:EZ K)*c m:=by
   apply Fg (EZ K) K;simp only [Ff,FX,<- bu,<- hc m];rw[_c,G0]
   have ci:(m.factorial:K)=(q:K)^(m.factorial.factorization q)*(d:K):=by exact_mod_cast hd.symm
   rw[ci];ring
  rw[c4];exact Gp bh _
 have a8:(q:EZ K) ∣ (∑ l:Gal(K/E1),(o l:EZ K)*u l)^m:=(dvd_sub_right b6).mp al;have a5:(q:EZ K) ∣ ∑ l:Gal(K/E1),(o l:EZ K)*u l:=Cl hq bb a8;intro l;have a1:Fj (l•z) p:=hz.map_of_injective (f:=FG Gal(K/E1) (EZ K) l) (I0 _);obtain⟨ab,ah⟩:=A_ hp a1
 have bv:F6 (fun a:Gal(K/E1)=>a•z):=by
  intro a b bj;dsimp only at bj;rw[F3 p K a hz.pow_eq_one,F3 p K b hz.pow_eq_one] at bj
  exact(E_ p K).injective (Hr (Mv _
   (hz.pow_inj (Kg _) (Kg _) bj)))
 obtain⟨t,ht⟩:=a5;have ac:=Fh ab ht
 rw[show (q:EZ K)*t=(q:E2)•t by simp[QO],Ur,JI] at ac
 have af:∑ a:Gal(K/E1),ab ((o a:EZ K)*u a)=-(o l:E2):=by
  rw[GN l]
  ·unfold u
   rw[Zs,NW,<- GJ,Mm,ah _ a1,N6 rfl,GJ,F8]
  ·intro a _ b5
   unfold u
   have av:Fj (a•z) p:=
    hz.map_of_injective (f:=FG Gal(K/E1) (EZ K) a)
     (I0 _)
   rw[Zs,NW,<- GJ,Mm,ah _ av,OC (fun h=>b5 (bv h)),Uq,neg_zero]
  ·simp
 rw[af,Ht] at ac;have cj:(q:E2) ∣ -(o l:E2):=⟨ab t,ac⟩;exact_mod_cast dvd_neg.mp cj
end
section
section PrimitiveIdempotent
variable {G:Type*} [CommGroup G] [Fintype G]
structure PrimIdem (R:Type*) [CommRing R] where
 val:R
 idem:val*val=val
 ne_zero:val≠0
 field_prop:∀ x:R,val*x=0\/∃ y:R,y*(val*x)=val
def _L {R:Type*} [CommRing R] (t:R):R:=3*t^2 - 2*t^3
lemma CZ {R:Type*} [CommRing R] (t:R) :
  _L t - t=(t^2 - t)*(1 - 2*t):=by
 unfold _L;ring
lemma Cg {R:Type*} [CommRing R] (t:R) :
  (_L t)^2 - _L t=(t^2 - t)^2*(4*t^2 - 4*t - 3):=by
 unfold _L;ring
lemma BZ {R:Type*} [CommRing R] {q:R} {t:R}
  (h:q ∣ t^2 - t) (k:E3) :
  q ∣ (_L^[k] t) - t/\q^(2^k) ∣ (_L^[k] t)^2 - (_L^[k] t):=by
 induction k with
 | zero=>simpa using h
 | succ k ih =>
  rw[Function.iterate_succ_apply'];set s:=_L^[k] t;have b:q ∣ q^(2^k):=Gl q (Gb k Ub);have a:q ∣ s^2 - s:=b.trans ih.2;constructor
  ·have c:_L s - t=(_L s - s)+(s - t):=by ring
   rw[c,CZ];exact M7 (FL a _) ih.1
  ·rw[Cg,Gu,FE];exact FL (Rk ih.2 2) _
lemma At {q m:E3} [FQ q] (o:1<=m) :
  let e:=Ic (Gl q (by omega:m≠0)) (Fi q)
  let i:Fs (Fi (q^m)) G →+*Fs (Fi q) G:=FW G e
  Hq i /\
  ∀ z:Fs (Fi (q^m)) G,i z=0 ->
   (q:Fs (Fi (q^m)) G) ∣ z:=by
 classical
 intro e i;have :FQ (q^m):=inferInstance
 have a (z:Fs (Fi (q^m)) G) (g:G) :
   (i z).coeff g=e (z.coeff g):=by
  simp[i]
 constructor
 ·intro y;refine⟨∑ g:G,Fp g ((y.coeff g).val:Fi (q^m)),?_⟩;apply I6;ext g;rw[a,Hy,H1];rw[GN g]
  ·simp[e]
  ·intro h _ f;simp[f]
  ·intro h;exact(h (Fx g)).elim
 ·intro z l
  have d (g:G):(q:Fi (q^m)) ∣ z.coeff g:=by
   have p:e (z.coeff g)=0:=by rw[<- a,l,JC,Ot]
   have j:q ∣ (z.coeff g).val:=by
    have n:((z.coeff g).val:Fi q)=0:=by
     have :e ((z.coeff g).val:Fi (q^m))=0:=by rwa[Gv]
     simpa [e] using this
    exact(Gi _ _).mp n
   obtain⟨c,k⟩:=j;refine⟨(c:Fi (q^m)),?_⟩;rw[<- Gv (z.coeff g),k,JZ]
  choose c k using d;refine⟨∑ g:G,Fp g (c g),?_⟩;apply I6;ext g;rw[GR,Hy,H1]
  have b:(q:Fs (Fi (q^m)) G)=Fp 1 (q:Fi (q^m)):=by rw[<- FX (Ku (R:=Fi (q^m)) (M:=G))];rfl
  rw[GN g]
  ·rw[b,Il,F7,Gr,KH,N6 rfl,<- k g]
  ·intro h _ f;rw[b,Il,F7,Gr,KH,OC f]
  ·intro h;exact(h (Fx g)).elim
lemma BP {q m:E3} [FQ q] (s:1<=m)
  (e:Fs (Fi q) G) (t:e *e=e) :
  ∃ e':Fs (Fi (q^m)) G,e'*e'=e' /\
   FW G (Ic (Gl q (by omega:m≠0)) (Fi q)) e'=e:=by
 obtain⟨b,h⟩:=At (G:=G) (q:=q) s
 let r:=Ic (Gl q (by omega:m≠0)) (Fi q)
 let o:Fs (Fi (q^m)) G →+*Fs (Fi q) G:=FW G r;obtain⟨n,i⟩:=b e
 have c:(q:Fs (Fi (q^m)) G) ∣ n^2 - n:=by apply h;rw[Gj,Fn,i,sq,t,K_]
 obtain⟨d,g⟩:=BZ c m;refine⟨_L^[m] n,?_,?_⟩
 ·have l:((q:Fs (Fi (q^m)) G))^(2^m)=0:=by
   have f:m<=2^m:=Nat.le_of_lt Nat.lt_two_pow_self
   have k:(q:Fi (q^m))^(2^m)=0:=by rw[<- IG,Gi];exact Nat.pow_dvd_pow q f
   have a:((q:Fs (Fi (q^m)) G))^(2^m)=
     Ku ((q:Fi (q^m))^(2^m)):=by
    rw[Fn,FX]
   rw[a,k,La]
  rw[l,Te] at g;rw[<- sq];exact sub_eq_zero.mp g
 ·have j:o (q:Fs (Fi (q^m)) G)=0:=by
   rw[FX]
   have a:(q:Fs (Fi q) G)=
     Ku (q:Fi q):=by rw[FX]
   rw[a,I7,La]
  obtain⟨w,u⟩:=d;have p:=Fh o u;rw[Gj,Ff,j,zero_mul,KL,i] at p;exact p
lemma DI {q m:E3} [FQ q] (hm:1<=m)
  (e:PrimIdem (Fs (Fi q) G))
  (a:Fs (Fi (q^m)) G)
  (l:a*a=a)
  (h:FW G
   (Ic (Gl q (by omega:m≠0)) (Fi q)) a=e.val)
  (x:Fs (Fi (q^m)) G)
  (hx:e.val*FW G
   (Ic (Gl q (by omega:m≠0)) (Fi q)) x≠0) :
  ∃ y:Fs (Fi (q^m)) G,y*(a*x)=a:=by
 obtain⟨b,s⟩:=At (G:=G) (q:=q) hm
 let π:=Ic (Gl q (by omega:m≠0)) (Fi q)
 let Φ:Fs (Fi (q^m)) G →+*Fs (Fi q) G:=FW G π;obtain⟨d,c⟩:=(e.field_prop (Φ x)).resolve_left hx;obtain⟨p,z⟩:=b d;let r:=a - p*(a*x)
 have u:Φ r=0:=by
  unfold r
  rw[Gj,Ff,Ff,h,z,c,K_]
 have j:(q:Fs (Fi (q^m)) G) ∣ r:=s r u
 have a1:r^m=0:=by
  obtain⟨w,hw⟩:=j;rw[hw,F9]
  have a0:((q:Fs (Fi (q^m)) G))^m=0:=by
   have i:((q:Fs (Fi (q^m)) G))^m=
     Ku ((q:Fi (q^m))^m):=by
    rw[Fn,FX]
   rw[i,<- IG,I7,La]
  rw[a0,zero_mul]
 have t:a*r=r:=by
  unfold r
  rw[NS,l,show a*(p*(a*x))=p*((a*a)*x) by ring,l]
 have v:∀ k:E3,a*r^(k+1)=r^(k+1):=by intro k;rw[HR,<- F0,t]
 refine⟨(∑ k∈Fm m,r^k)*p,?_⟩
 have g:(∑ k∈Fm m,r^k)*(1 - r)=1 - r^m:=by
  rw[show (∑ k∈Fm m,r^k)*(1 - r)=-((∑ k∈Fm m,r^k)*(r - 1)) by ring,QN]
  ring
 have o:(∑ k∈Fm m,r^k)*(p*(a*x))=
   (∑ k∈Fm m,r^k)*(a - r):=by
  congr 1;unfold r;ring
 rw[F0,o]
 have h2:(∑ k∈Fm m,r^k)*(a - r)=
   a*((∑ k∈Fm m,r^k)*(1 - r)):=by
  have n:(∑ k∈Fm m,r^k)*(a - r)=(∑ k∈Fm m,r^k)*a - (∑ k∈Fm m,r^k)*r:=NS _ _ _
  have f:a*((∑ k∈Fm m,r^k)*(1 - r))=
    a*(∑ k∈Fm m,r^k) - a*((∑ k∈Fm m,r^k)*r):=by
   rw[NS,F8,NS]
  rw[n,f,Ft (∑ k∈Fm m,r^k) a,L3 a,t]
 rw[h2,g,a1,Rb,F8]
end PrimitiveIdempotent
section CyclicSplit
variable {G:Type*} [CommGroup G] [Fintype G] [IsCyclic G]
set_option maxHeartbeats 1200000 in
lemma BU {q:E3} [Fact q.Prime] (ay:¬ q ∣ Fa G) :
  ∃ (ι:Type) (_:Fintype ι) (_:Mr ι) (F:ι->Type)
   (_:∀ i,Field (F i)) (_:∀ i,Fintype (F i)),
   SF (Fs (Fi q) G ≃+*∀ i,F i):=by
 classical
 have hq:q.Prime:=IC;let n:=Fa G;have hn:0 < n:=Fintype.card_pos;obtain⟨g,hg⟩:=NZ (α:=G);let R:=Fs (Fi q) G;let φ:Hp (Fi q) →ₐ[Fi q] R:=Hz (Fp g (1:Fi q))
 have o:Hq φ:=by
  intro x
  have b4 (a:G):∃ k:E3,g^k=a:=by
   obtain⟨z,hz⟩:=hg a;have b1:g^n=1:=JG;refine⟨(z % (n:E2)).toNat,?_⟩
   have b5:g^((z % (n:E2)).toNat:E2)=g^z:=by
    have bg:0<=z % (n:E2):=MH z (by exact_mod_cast hn.ne')
    rw[K6 bg]
    conv_rhs=>rw[<- LB z (n:E2)]
    rw[Rn,Mn,GZ,b1,Y2,F7]
   simpa [<- GZ,hz] using b5
  choose k hk using b4;refine⟨∑ a:G,NL (x.coeff a)*Pb^(k a),?_⟩;rw[JI]
  have hx:x=∑ a:G,Fp a (x.coeff a):=by
   apply I6;ext a;rw[Hy,H1,GN a]
   ·simp
   ·intro b _ aj;simp[aj]
   ·intro h;exact(h (Fx a)).elim
  rw[hx];apply FU rfl;intro a _;rw[Ff,Fn,U2,Ou,RW,GM,hk a,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,F7,XC,Ht,F8,<- hx]
 let P:Hp (Fi q):=Pb^n - 1
 have a6:P∈LQ φ.toRingHom:=by rw[LJ];change φ (Pb^n - 1)=0;rw[Gj,Fn,FD,Ou,RW,GM,JG];exact K_ _
 have aa:P.Monic:=WI 1 hn.ne';have a7:P.natDegree=n:=TI;have m:P≠0:=aa.ne_zero;obtain⟨h0,b2⟩:=IsPrincipalIdealRing.principal (LQ φ.toRingHom)
 have a0:h0 ∣ P:=by
  have :P∈E7 ({h0}:Set (Hp (Fi q))):=by rw[<- Sg,<- b2];exact a6
  exact Fz.mp this
 have a4:h0≠0:=fun h=>m (by rw[h,Te] at a0;exact a0)
 let h:Hp (Fi q):=NL h0.leadingCoeff⁻¹*h0
 have l:h.Monic:=by have:=Uo a4;rwa[Ft] at this
 have j:LQ φ.toRingHom=E7 {h}:=by
  rw[b2,Sg];apply Mp
  ·rw[Nl]
   exact⟨NL h0.leadingCoeff,by
    unfold h
    rw[Ft (NL h0.leadingCoeff⁻¹) h0,F0,<- Ff,Ji (VZ.mpr a4),FD,F8]⟩
  ·rw[Nl];exact⟨NL h0.leadingCoeff⁻¹,Ft _ _⟩
 have a3:h ∣ P:=by have :P∈E7 {h}:=j ▸ a6;exact Fz.mp this
 let :Fintype R:=Om (G->Fi q) (RX.symm.trans RY.symm)
 have ad:h.natDegree=n:=by
  have bj:h.natDegree<=n:=a7 ▸ V6 a3 m
  have bi:n<=h.natDegree:=by
   have ak:Fa R=q^n:=by rw[G9 RY,G9 RX,Md,Lj]
   let ev:(Fin h.natDegree->Fi q)->R:=fun c =>
    φ (∑ i:Fin h.natDegree,NL (c i)*Pb^i.val)
   have ab:Hq ev:=by
    intro y;obtain⟨f,rfl⟩:=o y;let r:=f %ₘ h
    have bc:φ r=φ f:=by
     have a5:f - r∈LQ φ.toRingHom:=by
      rw[j,Fz];refine⟨f /ₘ h,?_⟩;have b3:=Wq f h
      unfold r;linear_combination -b3
     rw[LJ,Gj] at a5;exact(sub_eq_zero.mp a5).symm
    refine⟨fun i=>r.coeff i.val,?_⟩
    unfold ev
    rw[<- bc];congr 1
    have ao:r.natDegree < h.natDegree\/r=0:=by
     by_cases hr0:r=0
     ·exact KC hr0
     ·left
      have bb:0 < h.natDegree:=by
       by_contra h0'
       have bf:h.natDegree=0:=by omega
       have h1:h=1:=Tp l bf
       have ag:(1:Hp (Fi q))∈LQ φ.toRingHom:=by rw[j,h1];exact HS rfl
       rw[LJ,FD] at ag
       have ba:(1:R)≠0:=by intro ax;have:=Fh (fun f:R=>f.coeff 1) ax;simp at this
       exact ba ag
      exact U3 f l (by
       intro h1;rw[h1,XR] at bb;omega)
    ext k;rw[QZ]
    by_cases hk:k < h.natDegree
    ·rw[GN ⟨k,hk⟩]
     ·simp[Pc,Le]
     ·intro i _ aj;have az:i.val≠k:=fun h=>aj (Un h);simp[Pc,Le,SK az]
     ·intro ac;exact(ac (Fx _)).elim
    ·rw[Oq]
     ·rcases ao with hlt | hr0
      ·exact(TB (by omega)).symm
      ·simp[hr0]
     ·intro i _
      have aj:k≠i.val:=by omega
      simp[Pc,Le,aj]
   have p:Fa R<=Fa (Fin h.natDegree->Fi q):=Fintype.card_le_of_surjective ev ab;rw[ak,Md,Kq,Lj] at p;exact(Od hq.one_lt).mp p
  omega
 have am:LQ φ.toRingHom=E7 {P}:=by
  rw[j];obtain⟨u,hu⟩:=a3
  have ae:u≠0:=fun h0'=>m (by rw[hu,h0',mul_zero])
  have ap:u.natDegree=0:=by have:=XS l.ne_zero ae;rw[<- hu,a7,ad] at this;omega
  have af:Nw u:=Ux.mpr
   (by rw[V7 ae,ap];rfl)
  exact H8.mpr ⟨af.unit,hu.symm⟩
 have an:P.Separable:=Vh q n 1 ay OR;have aq:Squarefree P:=an.squarefree;let a9:=FS P
 have w:a9.Nodup:=by
  rw[Multiset.nodup_iff_count_le_one];intro d
  by_contra bk
  have h2:2<=a9.count d:=by omega
  have ac:d∈a9:=Lu.mp (by omega)
  have a5:{d,d}<=a9:=by
   rw[Px];intro a
   by_cases ha:a=d
   ·subst ha;simpa using h2
   ·simp[ha]
  have a2:d*d ∣ a9.prod:=by
   have:=MI a5
   simpa using this
  have av:d*d ∣ P:=a2.trans (LG m).dvd
  exact(Hn d ac).not_isUnit
   (aq d av)
 let fs:HK (Hp (Fi q)):=⟨a9,w⟩
 have s:Vf (∏ f∈fs,f) P:=by rw[Finset.prod_eq_multiset_prod,Multiset.map_id'];exact LG m
 have a1 (a b:fs) (ah:a≠b):F_ a.1 b.1:=by
  have a8:NE a.1:=Hn a.1 a.2;have au:NE b.1:=Hn b.1 b.2
  have t:¬ Vf a.1 b.1:=by
   intro b9;have al:=K8 a.1 a.2;have ai:=K8 b.1 b.2
   have be:a.1=b.1:=by rw[<- al,<- ai,normalize_eq_normalize_iff_associated.mpr b9]
   exact ah (Fd be)
  exact EuclideanDomain.isCoprime_of_dvd (fun h=>a8.ne_zero h.1) fun d hdu _ hda hdb=>by
   obtain⟨c,hc⟩:=hda
   rcases a8.isUnit_or_isUnit hc with hu | hc_u
   ·exact hdu hu
   ·have aw:Vf d a.1:=⟨hc_u.unit,by rw[hc_u.unit_spec,<- hc]⟩
    obtain⟨c2,b8⟩:=hdb
    rcases au.isUnit_or_isUnit b8 with hu2 | hc2_u
    ·exact hdu hu2
    ·have ar:Vf d b.1:=⟨hc2_u.unit,by rw[hc2_u.unit_spec,<- b8]⟩
     exact(t (aw.symm.trans ar)).elim
 have b6:Pairwise (TN F_
   fun f:fs=>E7 ({f.1}:Set (Hp (Fi q)))):=by
  intro a b ah;obtain⟨u,v,bd⟩:=a1 a b ah
  change F_ (E7 ({a.1}:Set (Hp (Fi q))))
   (E7 ({b.1}:Set (Hp (Fi q))))
  rw[Iq];exact⟨u*a.1,Fz.mpr ⟨u,Ft _ _⟩,v*b.1,Fz.mpr ⟨v,Ft _ _⟩,bd⟩
 have b0:(⨅ f:fs,E7 ({f.1}:Set (Hp (Fi q))))=E7 {P}:=by
  ext x;simp only [Ideal.mem_iInf,Fz];rw[<- s.dvd_iff_dvd_left];constructor
  ·intro hx
   exact Ni
    (fun a ha b hb ah=>a1 ⟨a,ha⟩ ⟨b,hb⟩ (fun h=>ah (Fh Hk h)))
    (fun a ha=>hx ⟨a,ha⟩)
  ·intro hx f;exact(SM id f.2).trans hx
 have b7 (f:fs):(E7 ({f.1}:Set (Hp (Fi q)))).IsMaximal:=
  PrincipalIdealRing.isMaximal_of_irreducible
   (Hn f.1 f.2)
 have (f:fs):(E7 ({f.1}:Set (Hp (Fi q)))).IsMaximal:=b7 f;let (f:fs):Field (Hp (Fi q) ⧸ E7 ({f.1}:Set (Hp (Fi q)))):=GO _;let e1:Hp (Fi q) ⧸ E7 {P} ≃+*R:=(Uy am.symm).trans (N3 o);let e2:Hp (Fi q) ⧸ E7 {P} ≃+*∀ f:fs,Hp (Fi q) ⧸ E7 ({f.1}:Set (Hp (Fi q))):=(Uy b0.symm).trans (Ideal.quotientInfRingEquivPiQuotient _ b6);let e:R ≃+*∀ f:fs,Hp (Fi q) ⧸ E7 ({f.1}:Set (Hp (Fi q))):=e1.symm.trans e2
 have bh (f:fs):Finite (Hp (Fi q) ⧸ E7 ({f.1}:Set (Hp (Fi q)))):=
  Finite.of_surjective (fun x:R=>e x f) (fun y=>by
   obtain⟨x,hx⟩:=e.surjective (V8 f y);refine⟨x,?_⟩;change e x f=y
   rw[hx,Pi.single_eq_same])
 exact⟨fs,inferInstance,inferInstance,fun f=>Hp (Fi q) ⧸ E7 ({f.1}:Set (Hp (Fi q))),fun f=>inferInstance,fun f=>GT _,⟨e⟩⟩
end CyclicSplit
end
section
open NumberField IsCMField IsCyclotomicExtension.Rat
section CycloUnits
variable {K:Type*} [Field K] [Fo K]
def Ai (a:Gal(K/E1)):(EZ K)ˣ ≃* (EZ K)ˣ:=Xi (FG Gal(K/E1) (EZ K) a).toMulEquiv
lemma CG (a:Gal(K/E1)) (u:(EZ K)ˣ) : ((Ai a u:(EZ K)ˣ):EZ K)=a•(u:EZ K):=rfl
lemma DN (a b:Gal(K/E1)) (u:(EZ K)ˣ) :
  Ai (a*b) u=Ai a (Ai b u):=by
 apply Hr;exact mul_smul a b (u:EZ K)
lemma DQ (u:(EZ K)ˣ):Ai (1:Gal(K/E1)) u=u:=by apply Hr;exact VW Gal(K/E1) (u:EZ K)
def _K {p:E3} (z:EZ K):JS (EZ K)ˣ:=Subgroup.closure {u:(EZ K)ˣ | u=-1\/(u:EZ K)=z \/∃ a:E3,¬ p ∣ a/\(u:EZ K)*(1 - z)=1 - z^a}
def _G [Gz K] {p:E3} (z:EZ K):JS (EZ K)ˣ:=_K (p:=p) z ⊓ Qw K
def _w (p q:E3) (z:EZ K):JS (EZ K)ˣ where
 carrier:={u:(EZ K)ˣ | u∈_K (p:=p) z /\∃ r:EZ K,(q:EZ K)^2 ∣ (u:EZ K) - r^q}
 one_mem':=⟨Sh _,1,by simp⟩
 mul_mem':=by
  rintro a b ⟨ha,c,d⟩ ⟨hb,g,j⟩;refine⟨NM _ ha hb,c*g,?_⟩;rw[GB,F9]
  have e:(a:EZ K)*(b:EZ K) - c^q*g^q=
    ((a:EZ K) - c^q)*(b:EZ K)+c^q*((b:EZ K) - g^q):=by ring
  rw[e];exact M7 (FL d _) (Gp j _)
 inv_mem':=by
  rintro a ⟨ha,c,d⟩;refine⟨Lk _ ha,?_⟩
  by_cases hq0:q=0
  ·subst hq0
   have k:(a:EZ K)=1:=by
    simp only [RP,LY (by decide:2≠0),LX,Te] at d
    exact sub_eq_zero.mp d
   have f:((a⁻¹:(EZ K)ˣ):EZ K)=1:=by have h:((a⁻¹:(EZ K)ˣ):EZ K)*(a:EZ K)=1:=a.inv_mul;rwa[k,F8] at h
   exact⟨1,by simp[f]⟩
  ·let b:EZ K:=((a⁻¹:(EZ K)ˣ):EZ K);refine⟨b*c^(q - 1),?_⟩;have m:b*(a:EZ K)=1:=a.inv_mul
   have o:(q:EZ K)^2 ∣ b*c^q - 1:=by
    have l:b*c^q - 1=-(b*((a:EZ K) - c^q)):=by linear_combination m
    rw[l,Up];exact Gp d _
   have i:(b*c^(q - 1))^q=b*(b*c^q)^(q - 1):=by rw[F9,F9,<- FE,<- FE,<- F0,<- HR,FH (GF hq0),Ft (q - 1) q]
   change(q:EZ K)^2 ∣ b - (b*c^(q - 1))^q
   rw[i,show b - b*(b*c^q)^(q - 1)=-(b*((b*c^q)^(q - 1) - 1)) by ring,Up]
   have n:(b*c^q - 1) ∣ (b*c^q)^(q - 1) - 1:=by simpa using Kc (b*c^q) 1 (q - 1)
   exact Gp (o.trans n) _
lemma _F {p:E3} [Fact p.Prime] [E8 {p} E1 K]
  {z:EZ K} (t:Fj z p) (e:Gal(K/E1)) {u:(EZ K)ˣ}
  (hu:u∈_K (p:=p) z):Ai e u∈_K (p:=p) z:=by
 have w:p.Prime:=IC;have :FQ p:=⟨w.ne_zero⟩
 induction hu using Q2 with
 | mem x hx =>
  rcases hx with rfl | hx | ⟨a,ha,hxa⟩
  ·refine JP (Nb ?_);apply Hr;simp[CG]
  ·have a1:(Ai e x:EZ K)=z^((E_ p K e).val.val):=by
    rw[CG,hx,F3 p K e t.pow_eq_one]
   have a0:Nw z:=t.isUnit w.ne_zero;have m:a0.unit∈_K (p:=p) z:=JP (KC (Nb rfl))
   have s:Ai e x=a0.unit^((E_ p K e).val.val):=by apply Hr;rw[a1,GC];rfl
   rw[s];exact V9 _ m _
  ·let c:=(E_ p K e).val.val
   have b:¬ p ∣ c:=by
    have n:0 < c:=GF fun h0 =>
     (E_ p K e).ne_zero ((Sd _).mp h0)
    have r:c < p:=Kg _;exact GD n r
   have d:¬ p ∣ c*a:=fun hd =>
    (w.dvd_mul.mp hd).elim b ha
   have j:(Ai e x:EZ K)*(1 - z^c)=1 - z^(c*a):=by have h1:=Fh (FG Gal(K/E1) (EZ K) e) hxa;simp only [Ff,Gj,FD,Fn] at h1;have a4:(FG Gal(K/E1) (EZ K) e) z=z^c:=F3 p K e t.pow_eq_one;rw[a4,<- FE] at h1;exact h1
   have k:c.Coprime p:=(w.coprime_iff_not_dvd.mpr b).symm;have h:(c*a).Coprime p:=(w.coprime_iff_not_dvd.mpr d).symm;obtain⟨v,a3⟩:=t.associated_sub_one_pow_sub_one_of_coprime k;obtain⟨q,a2⟩:=t.associated_sub_one_pow_sub_one_of_coprime h
   have o:(v:EZ K)*(1 - z)=1 - z^c:=by linear_combination -a3
   have i:(q:EZ K)*(1 - z)=1 - z^(c*a):=by linear_combination -a2
   have g:v∈_K (p:=p) z:=JP (KC (KC ⟨c,b,o⟩));have f:q∈_K (p:=p) z:=JP (KC (KC ⟨c*a,d,i⟩));have l:(1 - z:EZ K)≠0:=sub_ne_zero.mpr (t.ne_one w.one_lt).symm
   have s:Ai e x=q*v⁻¹:=by apply Hr;rw[GB];apply Gy (show (v:EZ K)≠0 from v.ne_zero);rw[F0,v.inv_mul,F8];apply Gy l;rw[F0,o,j,i]
   rw[s];exact NM _ f (Lk _ g)
 | one=>rw[FD];exact Sh _
 | mul x y _ _ hx hy=>rw[Ff];exact NM _ hx hy
 | inv x _ hx=>rw[W8];exact Lk _ hx
lemma AF {p q:E3} [Fact p.Prime] [E8 {p} E1 K]
  {z:EZ K} (e:Fj z p) (a:Gal(K/E1)) {u:(EZ K)ˣ}
  (d:u∈_w p q z):Ai a u∈_w p q z:=by
 refine⟨_F e a d.1,?_⟩;obtain⟨f,b⟩:=d.2;refine⟨a•f,?_⟩;have c:=LZ (FG Gal(K/E1) (EZ K) a) b;rw[Fn,FX,Gj,Fn] at c;exact c
lemma BH {p q:E3} [Fact p.Prime] (hq:q.Prime) (op:Odd p) (lt:q < p)
  [E8 {p} E1 K] {z:EZ K} (hz:Fj z p) :
  ∃ η:(EZ K)ˣ,η∈_K (p:=p) z/\η ∉ _w p q z:=by
 classical
 have hp:p.Prime:=IC;have :FQ p:=⟨hp.ne_zero⟩;have ah:q.Coprime p:=(HW hq hp).mpr lt.ne;have h:¬ p ∣ q:=hp.coprime_iff_not_dvd.mp ah.symm
 have l:¬ p ∣ 2*q:=fun hd =>
  (hp.dvd_mul.mp hd).elim
   (fun h2=>by obtain⟨k,hk⟩:=op;have:=HM (by decide) h2;have:=hp.two_le;omega)
   h
 have ab:(2*q).Coprime p:=(hp.coprime_iff_not_dvd.mpr l).symm;obtain⟨uq,bl⟩:=hz.associated_sub_one_pow_sub_one_of_coprime ah;obtain⟨az,bd⟩:=hz.associated_sub_one_pow_sub_one_of_coprime ab
 have a7:(uq:EZ K)*(1 - z)=1 - z^q:=by linear_combination -bl
 have ae:(az:EZ K)*(1 - z)=1 - z^(2*q):=by linear_combination -bd
 let η:(EZ K)ˣ:=az*uq⁻¹
 have ag:η∈_K (p:=p) z:=
  NM _ (JP (KC (KC ⟨2*q,l,ae⟩)))
   (Lk _ (JP (KC (KC ⟨q,h,a7⟩))))
 have ac:(η:EZ K)=1+z^q:=by
  have ai:(1 - z^q:EZ K)≠0:=by intro h0;have bn:z^q=1:=(sub_eq_zero.mp h0).symm;exact h (hz.dvd_of_pow_eq_one q bn)
  apply Gy ai;rw[<- a7,<- F0]
  have a8:(η:EZ K)*(uq:EZ K)=(az:EZ K):=by unfold η;rw[GB,F0,uq.inv_mul,F8]
  rw[a8,ae,a7,Ft 2 q,FE,sq];ring
 refine⟨η,ag,?_⟩;rintro⟨_,γ,bb⟩;rw[ac] at bb
 have r:(q:EZ K) ∣ (1+z)^q - (1+z^q):=by
  have o:(1+z)^q=∑ i∈Fm (q+1),(IJ q i:EZ K)*z^i:=by rw[Mj,W6];apply FU rfl;intro i _;rw[GM,F8,Ft]
  rw[o,Kk,M0 _ hq.pos];simp only [Py,LX,F7,WJ,Hv]
  have s:1+∑ x∈Lr 1 q,(q.choose x:EZ K)*z^x+z^q - (1+z^q)=
    ∑ x∈Lr 1 q,(q.choose x:EZ K)*z^x:=by ring
  rw[s];apply Lt;intro i hi;have ao:=Nh.mp hi
  exact FL (Vw (hq.dvd_choose_self (by omega) ao.2)) _
 have ap:(q:EZ K) ∣ (1+z)^q - γ^q:=by
  have o:(1+z)^q - γ^q=((1+z)^q - (1+z^q))+((1+z^q) - γ^q):=by ring
  rw[o]
  exact M7 r ((Gl (q:EZ K) (by decide:2≠0)).trans bb)
 have ak:(q:EZ K)^2 ∣ (1+z)^q - γ^q:=Ds hq ah ap
 have b2:(q:EZ K)^2 ∣ (1+z)^q - (1+z^q):=by
  have o:(1+z)^q - (1+z^q)=((1+z)^q - γ^q) - ((1+z^q) - γ^q):=by ring
  rw[o];exact RH ak bb
 let f:Hp E2:=∑ i∈Lr 1 q,NL (((q.choose i / q:E3):E2))*Pb^i
 have aq:(q:EZ K)*Hz z f=(1+z)^q - (1+z^q):=by
  unfold f
  rw[JI,GR]
  have o:(1+z)^q=∑ i∈Fm (q+1),(IJ q i:EZ K)*z^i:=by rw[Mj,W6];apply FU rfl;intro i _;rw[GM,F8,Ft]
  rw[o,Kk,M0 _ hq.pos];simp only [Py,LX,F7,WJ,Hv]
  have s:1+∑ x∈Lr 1 q,(q.choose x:EZ K)*z^x+z^q - (1+z^q)=
    ∑ x∈Lr 1 q,(q.choose x:EZ K)*z^x:=by ring
  rw[s];apply FU rfl;intro i hi;have ao:=Nh.mp hi;rw[Ff,Fn,U2,Ou,<- F0];congr 1
  have a5:q*(q.choose i / q)=q.choose i:=
   L7 (hq.dvd_choose_self (by omega) ao.2)
  have a2:(q:EZ K)*((q.choose i / q:E3):EZ K)=(q.choose i:EZ K):=by exact_mod_cast a5
  change(q:EZ K)*(((q.choose i / q:E3):E2):EZ K)=(q.choose i:EZ K);rw[IW];exact a2
 have b3:(q:EZ K) ∣ Hz z f:=by
  obtain⟨t,ht⟩:=b2
  refine⟨t,Gx (show (q:EZ K)≠0 by exact_mod_cast hq.ne_zero) ?_⟩
  rw[aq,ht,sq,F0]
 have m:¬ Nw (q:EZ K):=by
  intro hu;have ba:(q:EZ K)*((hu.unit⁻¹:(EZ K)ˣ):EZ K)=1:=hu.unit.mul_inv;have aj:=Fh (GH E2) ba;rw[Ff,FD,H7] at aj
  have a9:Fl E2 (EZ K)≠0:=by rw[H2];exact Module.finrank_pos.ne'
  have b5:(q:E2) ∣ 1:=
   (Gl (q:E2) a9).trans
    ⟨GH E2 ((hu.unit⁻¹:(EZ K)ˣ):EZ K),aj.symm⟩
  exact hq.not_dvd_one (by exact_mod_cast b5)
 obtain⟨b,e,a6⟩:=Ideal.exists_le_maximal (E7 {(q:EZ K)})
  (Ideal.span_singleton_ne_top m)
 have :b.IsMaximal:=e;let F:=EZ K ⧸ b;let π:EZ K →+*F:=Fb b;let fF:Hp F:=f.map (FP F);have a4:(q:EZ K)∈b:=a6 (HS rfl)
 have b9 (d:Gal(K/E1)):Vx fF (π (d•z)):=by
  have be:Hz (d•z) f=d•Hz z f:=by let ρ:=(FG Gal(K/E1) (EZ K) d).toRingHom;have o:=T1 f (algebraMap E2 (EZ K)) ρ z;have h2:ρ.comp (algebraMap E2 (EZ K))=algebraMap E2 (EZ K):=WK _ _;rw[h2] at o;exact o.symm
  have b8:(q:EZ K) ∣ Hz (d•z) f:=by
   rw[be];have o:=LZ (FG Gal(K/E1) (EZ K) d) b3
   simpa using o
  have ad:Hz (d•z) f∈b:=by obtain⟨t,ht⟩:=b8;rw[ht];exact b.mul_mem_right t a4
  have b4:π (Hz (d•z) f)=0:=Fq.mpr ad
  unfold fF
  rw[Vx,Uz,<- b4];have h2:π.comp (FP (EZ K))=FP F:=WK _ _;have o:=T1 f (FP (EZ K)) π (d•z);rw[h2] at o;exact o.symm
 have a1:fF.coeff (q - 1)=1:=by
  unfold fF f
  rw[YT,QZ];rw[GN (q - 1)]
  ·have bk:=hq.two_le
   have bj:q.choose (q - 1) / q=1:=by rw[Nat.choose_symm_of_eq_add (show q=(q - 1)+1 by omega),P2,Nat.div_self hq.pos]
   simp[Le,bj]
  ·intro i _ b7;simp[Le,SK b7]
  ·intro ad;have bk:=hq.two_le
   exact(ad (Nh.mpr ⟨by omega,by omega⟩)).elim
 have au:fF≠0:=fun h0=>by
  have:=Fh (fun g:Hp F=>g.coeff (q - 1)) h0;rw[a1,YK] at this;exact OR this
 have bf:fF.natDegree<=q - 1:=by
  unfold fF
  refine WV.trans ?_
  unfold f
  refine(WW _ _).trans ?_;rw[Finset.fold_max_le];refine⟨Mo _,fun i hi=>?_⟩;have ao:=Nh.mp hi;refine(Wr _ _).trans ?_;rw[Xj];omega
 have aa:F6 (fun d:Gal(K/E1)=>π (d•z)):=by
  intro d y bm
  by_contra b7
  have a3:d•z - y•z∈b:=by
   have :π (d•z - y•z)=0:=by rw[Gj,KL];exact bm
   exact Fq.mp this
  have a0:d•z≠y•z:=by
   intro an;rw[F3 p K d hz.pow_eq_one,F3 p K y hz.pow_eq_one] at an
   exact b7 ((E_ p K).injective (Hr (Mv _
    (hz.pow_inj (Kg _) (Kg _) an))))
  have av:d•z - y•z ∣ (p:EZ K):=by
   have j:Nw (y•z):=
    (hz.map_of_injective (f:=FG Gal(K/E1) (EZ K) y)
     (I0 _)).isUnit hp.ne_zero
   let w:EZ K:=(d•z)*((j.unit⁻¹:(EZ K)ˣ):EZ K)
   have am:w^p=1:=by
    unfold w
    rw[F9]
    have o:(d•z)^p=1:=
     (hz.map_of_injective (f:=FG Gal(K/E1) (EZ K) d)
      (I0 _)).pow_eq_one
    have ay:(y•z)^p=1:=by
     have:=(hz.map_of_injective (f:=FG Gal(K/E1) (EZ K) y)
      (I0 _)).pow_eq_one
     exact this
    have h2:(((j.unit⁻¹:(EZ K)ˣ):EZ K))^p=1:=by
     apply Gy (show (y•z)^p≠0 by rw[ay];exact OR)
     rw[<- F9,F7,ay];have :((j.unit⁻¹:(EZ K)ˣ):EZ K)*(y•z)=1:=j.unit.inv_mul;rw[this,GM]
    rw[o,h2,F8]
   have n:((j.unit⁻¹:(EZ K)ˣ):EZ K)*(y•z)=1:=j.unit.inv_mul
   have b0:w≠1:=by intro bg;apply a0;have af:=Fh (·*(y•z)) bg;dsimp only [w] at af;rw[F0,n,F8,F7] at af;exact af
   have b1:w - 1 ∣ (p:EZ K):=sub_one_dvd_natCast_of_pow_eq_one am b0
   have an:d•z - y•z=(w - 1)*(y•z):=by unfold w;rw[VQ,F7,F0,n,F8]
   rw[an];obtain⟨c,hc⟩:=b1
   exact⟨c*((j.unit⁻¹:(EZ K)ˣ):EZ K),by
    rw[F0,L3 (y•z) c,Ft (y•z),n,F8,hc]⟩
  have aw:(p:EZ K)∈b:=by obtain⟨t,ht⟩:=av;rw[ht];exact b.mul_mem_right t a3
  obtain⟨u,v,bh⟩:=(HW hq hp).mpr lt.ne |>.isCoprime
  have al:(1:EZ K)∈b:=by
   have a2:(u:EZ K)*(q:EZ K)+(v:EZ K)*(p:EZ K)=1:=by exact_mod_cast bh
   rw[<- a2];exact b.add_mem (b.mul_mem_left _ a4) (b.mul_mem_left _ aw)
  exact e.ne_top (Q3 b al Xz)
 have s:(FN.image (fun d:Gal(K/E1)=>π (d•z))).val ⊆ fF.roots:=by intro a ha;rw[Finset.mem_val,HP] at ha;obtain⟨d,_,rfl⟩:=ha;exact(YU au).mpr (b9 d)
 have bc:Fa Gal(K/E1)<=fF.roots.card:=by
  have o:(FN.image (fun d:Gal(K/E1)=>π (d•z))).card=Fa Gal(K/E1):=by rw[PI _ aa,GU]
  rw[<- o];have ar:(FN.image (fun d:Gal(K/E1)=>π (d•z))).val.Nodup:=Finset.nodup _;exact Multiset.card_le_card ((Multiset.le_iff_subset ar).mpr s)
 have b6:Fa Gal(K/E1)=p - 1:=by rw[G9 (E_ p K).toEquiv,Jb,Lj]
 have ax:fF.roots.card<=fF.natDegree:=Yy fF
 have bi:q - 1 < p - 1:=by have:=hq.two_le;omega
 omega
end CycloUnits
end
section
open NumberField IsCMField IsCyclotomicExtension.Rat
section GoodIdempotent
variable {K:Type*} [Field K] [Fo K]
def _g (p:E3) [FQ p] [E8 {p} E1 K]
  (g:(Fi p)ˣ):(EZ K)ˣ ≃* (EZ K)ˣ:=
 Ai ((E_ p K).symm g)
lemma Aj (p:E3) [FQ p] [E8 {p} E1 K]
  (g h:(Fi p)ˣ) (u:(EZ K)ˣ) :
  _g p (g*h) u=_g p g (_g p h u):=by
 unfold _g;rw[Ff,DN]
lemma BE (p:E3) [FQ p] [E8 {p} E1 K]
  (u:(EZ K)ˣ) :
  _g p 1 u=u:=by
 unfold _g;rw[FD,DQ]
def _l (p:E3) [FQ p] [E8 {p} E1 K]
  (a:Fs E2 (Fi p)ˣ) (u:(EZ K)ˣ):(EZ K)ˣ:=
 ∏ g:(Fi p)ˣ,(_g p g u)^(a.coeff g)
lemma Dz (p:E3) [FQ p] [E8 {p} E1 K]
  (a b:Fs E2 (Fi p)ˣ) (u:(EZ K)ˣ) :
  _l p (a+b) u=_l p a u*_l p b u:=by
 simp[_l,<- FI,Rn]
lemma CP (p:E3) [FQ p] [E8 {p} E1 K]
  (g:(Fi p)ˣ) (c:E2) (u:(EZ K)ˣ) :
  _l p (Fp g c) u=(_g p g u)^c:=by
 simp[_l,Gr,KH]
def _I (K:Type*) [Field K] [Fo K] (q:E3):JS (EZ K)ˣ:=(YI q:(EZ K)ˣ →* (EZ K)ˣ).range
lemma Aw {q:E3} {u:(EZ K)ˣ} : u∈_I K q↔∃ w:(EZ K)ˣ,w^q=u:=Iff.rfl
lemma _1 {p:E3} (a:p.Prime) (op:Odd p):2 < p:=by obtain⟨k,rfl⟩:=op;have:=a.two_le;omega
lemma _9 {m:E3} (a:m.Prime) (c:Odd m):(2:Fi m)≠0:=by
 intro b
 have:=HM (by decide) ((Gi 2 m).mp (by simpa using b))
 have:=_1 a c;omega
lemma _O {R G:Type*} [Tf R] [Group G]
  (g:G) (c:R) (x:Fs R G) (k:G) :
  (Fp g c*x).coeff k=c*x.coeff (g⁻¹*k):=by
 classical
 induction x using Is with
 | zero=>simp
 | add _ _ a b=>simp[LW,a,b]
 | single h d =>
  simp only [Il,Gr,KH]
  by_cases heq:g*h=k
  ·rw[N6 heq,N6 (Qd heq)]
  ·rw[OC heq,OC fun h'=>heq (by rw[h',Kb]),mul_zero]
lemma _k {R:Type*} [Tf R] {p:E3} [FQ p]
  (f:(Fi p)ˣ->R) (k:(Fi p)ˣ) :
  (∑ g:(Fi p)ˣ,Fp g (f g)).coeff k=f k:=by
 simp[Hy,H1,Gr,KH]
lemma Bd {R:Type*} [Tf R] {p:E3}
  {x:Fs R (Fi p)ˣ} (h:Fp (-1:(Fi p)ˣ) (1:R)*x=x)
  (k:(Fi p)ˣ):x.coeff (-k)=x.coeff k:=by
 have a:=Fh (fun y:Fs R (Fi p)ˣ=>y.coeff (-k)) h;rw[_O] at a;simpa using a.symm
lemma AP {R:Type*} [Tf R] {p:E3} [FQ p]
  {x:Fs R (Fi p)ˣ}
  (h:(∑ g:(Fi p)ˣ,Fp g (1:R))*x=0) :
  ∑ k:(Fi p)ˣ,x.coeff k=0:=by
 have a:=Fh (fun y:Fs R (Fi p)ˣ=>y.coeff (1:(Fi p)ˣ)) h;rw[H6,Hy,H1,JC,Ot] at a
 rwa[H9 (Um (Fi p)ˣ) _ (fun k=>x.coeff k) fun g=>by
  rw[_O,F7,F8];rfl] at a
def B5 {p q:E3} [FQ p] [FQ q] (r:Fs (Fi q) (Fi p)ˣ) : Fs E2 (Fi p)ˣ:=∑ g:(Fi p)ˣ,Fp g ((r.coeff g).val:E2)
lemma CA {p q:E3} [FQ p] [FQ q] (r:Fs (Fi q) (Fi p)ˣ) :
  FW (Fi p)ˣ (FP (Fi q)) (B5 r)=r:=by
 apply I6;ext g;rw[G3,B5,_k];simp
lemma AX (u:(EZ K)ˣ) :
  GH E1 (u:K)=1\/GH E1 (u:K)=-1:=by
 rw[<- P0 (u:EZ K)]
 rcases Nd.mp (u.isUnit.map (GH E2)) with h | h <;> simp[h]
lemma Bh {p:E3} [Fact p.Prime] [E8 {p} E1 K]
  {d:K} (c:Fj d p) (e:Gal(K/E1)) :
  e d=d^(E_ p K e).val.val:=by
 have f:p.Prime:=IC;have :FQ p:=⟨f.ne_zero⟩;let b:EZ K:=⟨d,c.isIntegral f.pos⟩
 have a:=Fh (algebraMap (EZ K) K)
  (F3 p K e (x:=b) (Fd c.pow_eq_one))
 rw[Fn] at a;exact a
lemma _m {p:E3} [Fact p.Prime] (op:Odd p)
  [E8 {p} E1 K] :
  let :Gz K:=Gd K (S:={p})
   ⟨p,rfl,by have:=(IC:p.Prime).two_le;obtain⟨k,i⟩:=op;omega⟩
  (E_ p K).symm (-1:(Fi p)ˣ)=(Ge K).restrictScalars E1:=by
 have c:p.Prime:=IC;have :FQ p:=⟨c.ne_zero⟩;have :Gz K:=Gd K (S:={p}) ⟨p,rfl,_1 c op⟩;intro;let j:Gal(K/E1):=(Ge K).restrictScalars E1;obtain⟨d,a⟩:=Me E1 K (Vy p) c.ne_zero;apply(E_ p K).injective;rw[Gf];ext
 have g:j d=d⁻¹:=(Kt (inferInstance:SF (K →+*E4))).injective <| by
  let e:K →+*E4:=Kt inferInstance
  have b:‖e d‖=1:=LD
   (by rw[<- Fn,a.pow_eq_one,FD]) c.ne_zero
  simp[j,e,Jd,Complex.inv_def,Rs,b]
 have h:d^((E_ p K j).val.val+1)=1:=by rw[Gu,<- Bh a j,g,Ji (a.ne_zero c.ne_zero)]
 have f:(((E_ p K j).val.val+1:E3):Fi p)=0:=(Gi _ p).mpr (a.dvd_of_pow_eq_one _ h);rw[LP,Gv,Hv] at f
 simpa using (Ro f).symm
lemma _v {p:E3} [Fact p.Prime] (op:Odd p)
  [E8 {p} E1 K] (u:(EZ K)ˣ) :
  let :Gz K:=Gd K (S:={p})
   ⟨p,rfl,_1 IC op⟩
  _g p (-1:(Fi p)ˣ) u=Gs K u:=by
 have a:p.Prime:=IC;have :FQ p:=⟨a.ne_zero⟩;intro;apply Hr;apply Fg (EZ K) K;change((E_ p K).symm (-1)) (u:K)=(Ge K) (u:K);rw[_m (K:=K) op];rfl
lemma _6 {p q:E3} [Fact p.Prime] (e:q.Prime) (f:Odd q)
  (d:q < p) [E8 {p} E1 K] :
  Jo K<=_I K q:=by
 have c:q.Coprime p:=((IC:p.Prime).coprime_iff_not_dvd.mpr (GD e.pos d)).symm
 have a:F6 (fun x:Jo K=>x^q):=fun x y h=>by
  have b:(((x*y⁻¹:Jo K).1:(EZ K)ˣ):K)^q=1:=by
   have g:(x*y⁻¹).1^q=1:=Fh Hk
    (show (x*y⁻¹)^q=1 by dsimp only at h;rw[F9,Oo,h,IQ])
   simpa using Fh (fun u:(EZ K)ˣ=>((u:EZ K):K)) g
  exact mul_inv_eq_one.mp <| Fd <| Hr <|
   Fg (EZ K) K (As e f c b)
 intro u j;obtain⟨v,i⟩:=Finite.injective_iff_surjective.mp a ⟨u,j⟩;exact⟨v.1,Fh Hk i⟩
abbrev Af (K:Type*) [Field K] [Fo K] (q:E3):=ModN (Additive (EZ K)ˣ) q
abbrev _h (q:E3) (u:(EZ K)ˣ):Af K q:=ModN.mkQ q (Ie u)
lemma A0 {q:E3} {M:Type*} [Yd M] [Module (Fi q) M]
  {f g:Af K q →ₗ[Fi q] M} (h:∀ u:(EZ K)ˣ,f (_h q u)=g (_h q u)) :
  f=g:=
 Oh fun x=>by
  induction x using P3 with | H u =>
  induction u using SR with | ofMul u=>exact h u
lemma _A (q:E3) (u:(EZ K)ˣ) :
  _h q u=0↔u∈_I K q:=by
 change Y8 (Ie u)=0↔∃ w:(EZ K)ˣ,w^q=u;rw[WL]
 exact⟨fun ⟨w,hw⟩=>⟨Pd w,Fh Pd (show q•w=Ie u by simpa [UP] using hw)⟩,
  fun ⟨w,h⟩=>⟨Ie w,by subst h;change(q:E2)•Ie w=_;rw[UP];rfl⟩⟩
lemma Bz (q:E3) (u v:(EZ K)ˣ) :
  _h q u=_h q v↔∃ w:(EZ K)ˣ,u=v*w^q:=by
 rw[<- KL,<- Gj,show Ie u - Ie v=Ie (v⁻¹*u) by
  rw[Ft];rfl,_A,Aw]
 exact exists_congr fun w=>⟨fun h=>by rw[h,Kb],fun h=>by rw[h,inv_mul_cancel_left]⟩
def A4 (p q:E3) [FQ p]
  [E8 {p} E1 K] (g:(Fi p)ˣ) :
  Module.End (Fi q) (Af K q):=
 ModN.liftEquiv'.symm
  ⟨(ModN.mkQ q).comp (YV (_g p g).toMonoidHom),fun x=>by
   induction x using SR with | ofMul u =>
   exact(_A q _).mpr ⟨_g p g u,rfl⟩⟩
lemma Ao (p q:E3) [FQ p] [E8 {p} E1 K]
  (g:(Fi p)ˣ) (u:(EZ K)ˣ) :
  A4 p q g (_h q u)=_h q (_g p g u):=rfl
def Au (p q:E3) [FQ p]
  [E8 {p} E1 K] :
  Fs (Fi q) (Fi p)ˣ →+*Module.End (Fi q) (Af K q):=
 Zb (Fi q) (Module.End (Fi q) (Af K q)) (Fi p)ˣ
  {toFun:=A4 p q
   map_one':=A0 fun u=>Fh (_h q) (BE p u)
   map_mul':=fun g h=>A0 fun u=>Fh (_h q) (Aj p g h u)}
lemma An {p q:E3} [FQ p] [E8 {p} E1 K]
  (g:(Fi p)ˣ) (c:Fi q) :
  Au (K:=K) p q (Fp g c)=c•A4 p q g:=
 XD _ g c
lemma _D {p q:E3} [FQ p] [E8 {p} E1 K]
  (d:Fs E2 (Fi p)ˣ) (u:(EZ K)ˣ) :
  Au p q (FW (Fi p)ˣ (FP (Fi q)) d)
   (_h q u)=_h q (_l p d u):=by
 induction d using Is with
 | zero=>rw[La,La,KI];simp[_l];rfl
 | add _ _ a b=>rw[IT,IT,Y9,a,b,Dz,<- IT];rfl
 | single g c =>
  rw[Pr,CP,An,T2,Ao,Qu,SS (Fi q),<- Ur];rfl
lemma Ah {p:E3} [Fact p.Prime] (op:Odd p)
  [E8 {p} E1 K] :
  Fa (Fw K)=(p - 1) / 2:=by
 have a:p.Prime:=IC;have :Gz K:=Gd K (S:={p}) ⟨p,rfl,_1 a op⟩;have c:=KN (K:=K);have b:=JJ (K:=K);rw[NI K,ML] at c b;rw[<- b,Jv K (G7 a.pos),I5 a] at c;omega
lemma Dj {p q:E3} [Fact p.Prime] (s:q.Prime) (op:Odd p) (t:Odd q)
  (n:q < p) [E8 {p} E1 K] :
  ∃ hfin:Fintype (Af K q),
   @Fa (Af K q) hfin=q^((p - 1) / 2 - 1):=by
 classical
 have :FQ q:=⟨s.ne_zero⟩;have m:=_6 (K:=K) s t n;let l (u:(EZ K)ˣ):=SV K u;let b (u:(EZ K)ˣ):Fin (J4 K)->E2:=(l u).choose.2
 have a (u:(EZ K)ˣ) (r:Jo K) (f:Fin (J4 K)->E2)
   (h:u=(r:(EZ K)ˣ)*∏ i,(KW K i)^(f i)):f=b u:=
  Fh Xa ((l u).choose_spec.2 ⟨r,f⟩ h)
 have j (u v:(EZ K)ˣ):b (u*v)=b u+b v:=
  (a _ ((l u).choose.1*(l v).choose.1) (b u+b v) <| by
   conv_lhs=>rw[(l u).choose_spec.1,(l v).choose_spec.1]
   push_cast;rw[Mk,<- FI]
   congr 1;exact Fu rfl fun i _=>by rw[Mw,Rn]).symm
 let o:Af K q →+ (Fin (J4 K)->Fi q):=
  ModN.liftEquiv.symm ⟨{
   toFun:=fun x i=>((b (Pd x) i:E2):Fi q)
   map_zero':=funext fun i=>by change((b 1 i:E2):Fi q)=0;rw[<- a 1 1 0 (by simp)];simp
   map_add':=fun x y=>funext fun i=>by
    change((b (Pd x*Pd y) i:E2):Fi q)=_
    rw[j,Mw,Int.cast_add];rfl},
   fun _=>funext fun _=>by simp[GJ]⟩
 have k:Q4 o:=⟨(injective_iff_map_eq_zero o).mpr fun x hx=>by
   induction x using P3 with | H u =>
   induction u using SR with | ofMul u =>
   change _h q u=0;rw[_A];choose g hg using fun i=>(Hs _ _).mp (Re hx i);obtain⟨c,d⟩:=m (l u).choose.1.2;change c^q=_ at d;refine⟨c*∏ i,(KW K i)^(g i),?_⟩;change(c*∏ i,(KW K i)^(g i))^q=u;rw[F9,d,<- He];conv_rhs=>rw[(l u).choose_spec.1]
   congr 1;exact Fu rfl fun i _=>by rw[<- GZ,<- Mn,Ft (g i),<- hg i],
  fun y=>by
   let f:Fin (J4 K)->E2:=fun i=>((y i).val:E2);refine⟨_h q (∏ i,(KW K i)^(f i)),funext fun i=>?_⟩
   change((b _ i:E2):Fi q)=y i;rw[<- a _ 1 f (by simp)];simp[f]⟩
 let e:=RA o k;refine⟨Om _ e.symm,?_⟩;rw[@G9 _ _ (Om _ e.symm) _ e,Md,Kq,Lj,J4,Ah (K:=K) op]
def _N {p:E3} [FQ p] [E8 {p} E1 K]
  (a:K →+*E4) (g:(Fi p)ˣ):Fw K:=
 Si (a.comp ((E_ p K).symm g).toRingHom)
lemma Ae {p:E3} [Fact p.Prime] (op:Odd p)
  [E8 {p} E1 K] (c:K →+*E4) :
  Hq (_N (p:=p) c) /\
   ∀ g h:(Fi p)ˣ,_N (p:=p) c g=_N (p:=p) c h↔g=h\/g=-h:=by
 have t:p.Prime:=IC;have :FQ p:=⟨t.ne_zero⟩;have :Gz K:=Gd K (S:={p}) ⟨p,rfl,_1 t op⟩;let d (g:(Fi p)ˣ):Gal(K/E1):=(E_ p K).symm g;obtain⟨u,i⟩:=Me E1 K (Vy p) t.ne_zero
 have j (h:(Fi p)ˣ) : Nm (c.comp (d h).toRingHom)=c.comp (d (-h)).toRingHom:=
  OL fun x=>by
   change NA E4 (c (d h x))=c (d (-h) x)
   rw[<- Jd K c (d h x),
    show d (-h)=d (-1)*d h by rw[<- Ff,NF],Ij]
   exact Fh c (Fh (fun f:Gal(K/E1)=>f (d h x)) (_m (K:=K) op).symm)
 refine⟨fun w=>?_,fun g h=>⟨fun s=>?_,fun hgh=>?_⟩⟩
 ·obtain⟨k,e,l⟩:=(i.map_of_injective c.injective).eq_pow_of_pow_eq_one
   (by rw[<- Fn,i.pow_eq_one,FD]:(w.embedding u)^p=1)
  have m:(k:Fi p)≠0:=fun h0=>GD
   (GF fun hk0=>by
    subst hk0;exact i.ne_one t.one_lt (w.embedding.injective (by simpa using l.symm)))
   e ((Gi k p).mp h0)
  let g:(Fi p)ˣ:=Yg (k:Fi p) m
  have s:({c.comp (d g).toRingHom with commutes':=fun r=>by simp}:K →ₐ[E1] E4)=
    {w.embedding with commutes':=fun r=>by simp}:=
   AlgHom.ext_of_adjoin_eq_top
    (Q5 (n:=p) (A:=E1) (B:=K) i)
    fun x hx=>by
     rw[Hj] at hx;rw[hx];change c (d g u)=w.embedding u;rw[Bh i (d g),Gf,show g.val.val=k from Lf e,Fn,l]
  have q:c.comp (d g).toRingHom=w.embedding:=OL fun x=>Fh (fun f:K →ₐ[E1] E4=>f x) s
  exact⟨g,by rw[_N,q,Xk]⟩
 ·have o (a b:(Fi p)ˣ) (h1:c.comp (d a).toRingHom=c.comp (d b).toRingHom):a=b:=
   (E_ p K).symm.injective <| SW fun x =>
    c.injective (Fh (fun f:K →+*E4=>f x) h1)
  rcases (Sj).mp s with h1 | h1
  ·exact Nb (o g h h1)
  ·rw[j g] at h1;exact KC (neg_eq_iff_eq_neg.mp (o (-g) h h1))
 ·rcases hgh with rfl | rfl
  ·rfl
  ·exact Sj.mpr (KC (by rw[j (-h),neg_neg]))
lemma BK {α:Type*} [Yd α] {p:E3} [Fact p.Prime] (op:Odd p)
  [E8 {p} E1 K] (b:K →+*E4) (f:Fw K->α) :
  ∑ g:(Fi p)ˣ,f (_N (p:=p) b g)=2•∑ w:Fw K,f w:=by
 classical
 have k:p.Prime:=IC;have :FQ p:=⟨k.ne_zero⟩;obtain⟨c,j⟩:=Ae (K:=K) op b
 rw[<- Finset.sum_fiberwise_of_maps_to (g:=_N (p:=p) b) (t:=FN)
  (fun _ _=>Fx _),Finset.smul_sum]
 refine FU rfl fun w _=>?_;obtain⟨a,rfl⟩:=c w
 have d:FN.filter (fun h=>_N (p:=p) b h=_N (p:=p) b a)={a,-a}:=by ext h;simp[j]
 have i:a≠-a:=fun h=>a.ne_zero <| (mul_eq_zero.mp (show (2:Fi p)*a.val=0 by
  have e:(a:Fi p)=-(a:Fi p):=Fh L8 h;linear_combination e)).resolve_left
  (_9 k op)
 rw[FU rfl fun h hh=>by rw[(F1.mp hh).2],G1,d,Mf i]
def Ce {α R:Type*} [Fintype α] [Mr α] [CommRing R]
  (d:α) :
  RZ (N0 R fun _:α=>(1:R)) ≃ₗ[R] ({a:α // a≠d}->R):=
 let inv (g:{a:α // a≠d}->R) (a:α):R:=if h:a=d then -∑ b,g b else g ⟨a,h⟩
 have e (f:α->R):∑ x:{a:α // a≠d},f x.1=∑ x∈FN.erase d,f x:=
  (Finset.sum_bij (fun x hx=>⟨x,(Ir.mp hx).1⟩) (fun _ _=>Fx _)
   (fun _ _ _ _ h=>Fh Hk h)
   (fun y _=>⟨y.1,Ir.mpr ⟨y.2,Fx _⟩,rfl⟩) (fun _ _=>rfl)).symm
 Yh
  {toFun:=fun f a=>f.1 a.1,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
  {toFun:=fun g=>⟨inv g,by
    simp only [M2,I_,Ht,F8]
    rw[<- LN _ _ (Fx d),show inv g d=-∑ b,g b from VL rfl,<- e (inv g),FU rfl fun x _=>show inv g x.1=g x from S6 x.2,Xr]⟩
   map_add':=fun k j=>Fd <| funext fun a=>by
    by_cases ha:a=d
    ·simp only [inv,ha,↓reduceDIte,Zk,Mw,G_];ring
    ·simp[inv,ha]
   map_smul':=fun c g=>Fd <| funext fun a=>by
    by_cases ha:a=d <;> simp[inv,ha,GR]}
  (Oh fun g=>funext fun a=>S6 a.2)
  (Oh fun f=>Fd <| funext fun a=>by
   change inv (fun b=>f.1 b.1) a=f.1 a
   by_cases ha:a=d
   ·rw[show inv (fun b=>f.1 b.1) a=-∑ b:{x:α // x≠d},f.1 b.1 from VL ha,ha,e];have i:=f.2;simp only [M2,I_,Ht,F8] at i;rw[<- LN _ _ (Fx d)] at i;exact(Ro i).symm
   ·exact S6 ha)
lemma AD {R S a b:Type*} [CommRing R] [CommRing S]
  [AddCommGroup a] [Module R a] [AddCommGroup b] [Module S b]
  (f:R →+*S) (i:a →ₛₗ[f] b) (d:Module.End R a) (e:Module.End S b)
  (l:∀ x,i (d x)=e (i x)) (P:Hp R) (x:a) :
  i (Hz d P x)=Hz e (P.map f) (i x):=by
 have j:∀ k y,i ((d^k) y)=(e^k) (i y):=fun k=>by
  induction k with
  | zero=>intro;rfl
  | succ k ih=>intro y;simp only [HR,HN,l,ih]
 induction P using XT with
 | add _ _ g h=>simp[Zc,g,h]
 | monomial n c=>simp[Yi,XE,j]
def Bp {R:Type*} [CommRing R] {p:E3} [FQ p]
  [E8 {p} E1 K] (c:(Fi p)ˣ->R) :
  Module.End R (Fw K->R):=
 {toFun:=fun f w=>∑ g,c g*f (w.comap ((E_ p K).symm g).toRingHom)
  map_add':=fun _ _=>funext fun _=>by simp[LW,G_]
  map_smul':=fun a _=>funext fun _=>by simp[GR,L3]}
def _0 {R S:Type*} [CommRing R] [CommRing S] (f:R →+*S) : (Fw K->R) →ₛₗ[f] (Fw K->S):=
 {toFun:=fun v w=>f (v w)
  map_add':=fun _ _=>funext fun _=>IT f _ _
  map_smul':=fun c _=>funext fun _=>Ff f c _}
lemma AR {R S:Type*} [CommRing R] [CommRing S] {p:E3} [FQ p]
  [E8 {p} E1 K] (f:R →+*S) (c:(Fi p)ˣ->R) (v:Fw K->R) :
  _0 (K:=K) f (Bp c v)=Bp (f ∘ c) (_0 f v):=
 funext fun _=>by simp[_0,Bp,JI]
lemma A7 {p q:E3} [Fact p.Prime] (hq:q.Prime)
  (op:Odd p) (oq:Odd q) [E8 {p} E1 K]
  (e:Fs (Fi q) (Fi p)ˣ)
  (bh:e≠0) (b2:e *e=e)
  (b3:Fp (-1:(Fi p)ˣ) (1:Fi q)*e=e)
  (b7:(∑ g:(Fi p)ˣ,Fp g (1:Fi q))*e=0) :
  Au (K:=K) p q e≠0:=by
 classical
 have hp:p.Prime:=IC;have :FQ p:=⟨hp.ne_zero⟩;have :FQ q:=⟨hq.ne_zero⟩;have :Gz K:=Gd K (S:={p}) ⟨p,rfl,_1 hp op⟩;intro ay;let θ:=B5 e
 have ah (u:(EZ K)ˣ):∃ v:(EZ K)ˣ,_l p θ u=v^q:=by have h0:=Fh (fun f=>f (_h q u)) ay;rw[<- CA e,_D,KI,_A] at h0;obtain⟨v,hv⟩:=h0;exact⟨v,hv.symm⟩
 let t (g:(Fi p)ˣ) (w:Fw K):=w.comap ((E_ p K).symm g).toRingHom
 have a5 (g h:(Fi p)ˣ) (w:Fw K):t g (t h w)=t (h*g) w:=by ext x;change w (((E_ p K).symm h) (((E_ p K).symm g) x))=w (((E_ p K).symm (h*g)) x);rw[Ff];rfl
 have a2 (w:Fw K):t 1 w=w:=by ext x;change w (((E_ p K).symm 1) x)=w x;rw[FD];rfl
 let V:=RZ (N0 E0 fun _:Fw K=>(1:E0))
 have a4 (f:Fw K->E0):f∈V↔∑ w:Fw K,f w=0:=by simp[V,M2,I_]
 let d (u:(EZ K)ˣ) (w:Fw K):E0:=(w.mult:E0)*Hi (w (u:K))
 have aa (w:Fw K) (u:(EZ K)ˣ):0 < w (u:K):=
  (Vi (w:=w)).mpr
   ((Gm _ (Fg (EZ K) K)).mpr u.ne_zero)
 have m (u:(EZ K)ˣ):∑ w:Fw K,d u w=0:=by
  have b0:∏ w:Fw K,(w (u:K))^w.mult=1:=by
   have h1:=SX (u:K)
   rcases AX u with h | h <;> simpa [h] using h1
  have au:=Fh Hi b0;rw[Real.log_one,Real.log_prod fun w _=>Gb _ (aa w u).ne'] at au
  simpa [d,Real.log_pow] using au
 let ak:=Bp (K:=K) (p:=p) (fun g=>(θ.coeff g:E0))
 have ax (f:Fw K->E0) (hf:f∈V):ak f∈V:=by
  rw[a4] at hf ⊢;change ∑ w,∑ g,(θ.coeff g:E0)*f (t g w)=0;rw[Tm];refine Oq fun g _=>?_
  have be:Q4 (t g):=
   ⟨fun _ _ h=>by simpa [a5,a2] using Fh (t g⁻¹) h,
   fun w=>⟨t g⁻¹ w,by rw[a5,Ly,a2]⟩⟩
  rw[<- GR,Tx (t g) be _ _ fun _=>rfl,hf,mul_zero]
 have a9 (u:(EZ K)ˣ):ak (d u)=d (_l p θ u):=funext fun w=>by
  suffices ∀ s:HK (Fi p)ˣ,d (∏ g∈s,(_g p g u)^(θ.coeff g)) w=∑ g∈s,(θ.coeff g:E0)*d u (t g w) from (this FN).symm
  intro s;induction s using Finset.cons_induction with
  | empty=>simp[d]
  | cons a s _ ih =>
   have bb (x y:(EZ K)ˣ):d (x*y) w=d x w+d y w:=by simp only [d,GB,Ff,Vq (aa w x).ne' (aa w y).ne',LW]
   have b6 (x:(EZ K)ˣ) (n:E2):d (x^n) w=(n:E0)*d x w:=by
    have b4:(((x^n:(EZ K)ˣ):EZ K):K)=(((x:EZ K):K))^n:=by let f:(EZ K)ˣ →* Kˣ:=J_ (algebraMap (EZ K) K).toMonoidHom;change(f (x^n):K)=((f x:K))^n;rw[Y3,Nn]
    simp only [d,b4,Yq,Real.log_zpow];ring
   rw[Finset.prod_cons,bb,ih,Finset.sum_cons,b6];congr 2;simp only [d,(JX _).mult_eq_two];rfl
 let w₀:=Ke (K:=K);let z:V ≃ₗ[E0] Hl K:=Ce w₀;let aq:=ak.restrict ax;have a7 (u:(EZ K)ˣ) : z ⟨d u,(a4 _).mpr (m u)⟩=Kv K (Ie u):=funext fun w=>(Pn u w).symm;let r:=J4 K;let b:Module.Basis (Fin r) E2 (IE K):=U4 K
 let i:Hl K →ₗ[E0]
   Hl K:=
  (z.toLinearMap.comp aq).comp z.symm.toLinearMap
 have a0 (x:IE K) :
   ∃ y:IE K,i x.1=(q:E2)•y.1:=by
  obtain⟨u,_,hu⟩:=x.2
  induction u using SR with | ofMul u =>
  obtain⟨v,hv⟩:=ah u;refine⟨⟨Kv K (Ie v),⟨Ie v,RB,rfl⟩⟩,?_⟩;rw[<- hu];change i (Kv K (Ie u))=_;rw[<- a7 u]
  have bf:aq ⟨d u,(a4 _).mpr (m u)⟩=⟨d (v^q),(a4 _).mpr (m (v^q))⟩:=
   Fd (by change ak (d u)=d (v^q);rw[a9,hv])
  change z (aq (z.symm (z _)))=_;rw[MJ,bf,a7 (v^q)];change Kv K (q•Ie v)=_;rw[Mm,<- UP]
 let a1:Module.End E2 (IE K):=
  {toFun:=fun x=>⟨i x.1,by obtain⟨y,hy⟩:=a0 x;rw[hy];exact Zd _ _ y.2⟩
   map_add':=fun x y=>Fd (i.map_add x.1 y.1)
   map_smul':=fun n x=>Fd (i.toAddMonoidHom.map_zsmul n x.1)}
 let A:Matrix (Fin r) (Fin r) E2:=U5 b b a1
 have ag:A.charpoly.map (FP (Fi q))=Pb^r:=by
  rw[<- Matrix.charpoly_map]
  have bg:A.map (FP (Fi q))=0:=by ext j k;obtain⟨y,hy⟩:=a0 (b k);have bd:a1 (b k)=(q:E2)•y:=Fd hy;simp only [Matrix.map_apply,Matrix.zero_apply];refine(Hs _ _).mpr ?_;change(q:E2) ∣ U5 b b a1 j k;rw[XU,bd,map_smul,U6,Ht];exact JD _ _
  rw[bg,Matrix.charpoly_zero,Kq]
 have am:Hz a1 A.charpoly=0:=by
  have aw:=Ws (No b).toAlgHom a1 A.charpoly;rw[show (No b).toAlgHom a1=A from rfl,Matrix.aeval_self_charpoly A] at aw
  exact(No b).injective (by rw[La];exact aw.symm)
 have an:Hz i (A.charpoly.map (FP E0))=0:=by
  let av:IE K →ₛₗ[FP E0]
    Hl K:=
   {toFun:=Hk,map_add':=fun _ _=>rfl
    map_smul':=fun c x=>by simp[SS]}
  have b8:Ip E0 (IE K:Set _)<=RZ (Hz i (A.charpoly.map (FP E0))):=
   Zl.mpr fun y hy=>by
    change Hz i (A.charpoly.map (FP E0)) (av ⟨y,hy⟩)=0;rw[<- AD _ av a1 i (fun _=>rfl) A.charpoly ⟨y,hy⟩,am,KI,La]
  rw[Pe] at b8;exact Oh fun y=>b8 trivial
 let l:K →+*E4:=Kt inferInstance;obtain⟨a3,ao⟩:=Ae (K:=K) op l;let v (w:Fw K):E2:=((e.coeff (a3 w).choose⁻¹).val:E2)
 have ac (h:(Fi p)ˣ):v (_N l h)=((e.coeff h⁻¹).val:E2):=by
  rcases (ao _ h).mp (a3 (_N l h)).choose_spec with he | he
  ·simp only [v,he]
  ·simp only [v,he,inv_neg,Bd b3]
 have ad:(q:E2) ∣ ∑ w:Fw K,v w:=by
  have :Fact q.Prime:=⟨hq⟩
  have b5:(2:Fi q)*((∑ w:Fw K,v w:E2):Fi q)=0:=by
   have h2:=BK (K:=K) op l v;rw[GJ,TQ] at h2;have h3:=Fh (FP (Fi q)) h2.symm;simp only [Ff,map_ofNat,Qu] at h3;rw[h3];push_cast;simp_rw[ac,IW,Gv]
   exact(H9 (Um (Fi p)ˣ) _ (fun k=>e.coeff k) fun _=>rfl).trans
    (AP b7)
  exact(Hs _ _).mp
   ((mul_eq_zero.mp b5).resolve_left (_9 hq oq))
 let o (w:Fw K):E2:=if w=w₀ then v w - ∑ w',v w' else v w
 have ae:∑ w:Fw K,o w=0:=by rw[<- LN _ _ (Fx w₀),show o w₀=v w₀ - ∑ w',v w' from N6 rfl,FU rfl fun w hw=>OC (Ir.mp hw).1];have:=LN FN v (Fx w₀);linarith
 have af (h:(Fi p)ˣ):((o (_N l h):E2):Fi q)=e.coeff h⁻¹:=by
  have ar:((∑ w',v w':E2):Fi q)=0:=(Hs _ _).mpr ad;dsimp only [o];split_ifs
  ·rw[Vz,ar,Rb,ac];simp
  ·rw[ac];simp
 let b1:=Bp (K:=K) (p:=p) (fun g=>θ.coeff g)
 let az:V:=⟨fun w=>(o w:E0),(a4 _).mpr (by exact_mod_cast ae)⟩
 have al:Hz b1 A.charpoly o=0:=funext fun w=>Int.cast_injective (α:=E0) <| by
  let b9:Hl K →ₗ[E0] (Fw K->E0):=V.subtype.comp z.symm.toLinearMap
  have h1:=Re (AD (FP E0) (_0 _) b1 ak
   (fun g=>AR _ _ g) A.charpoly o) w
  have h2:=Re (AD (Xl E0) b9 i ak
   (fun y=>by change(z.symm (z (aq (z.symm y)))).1=_;rw[MJ];rfl)
   (A.charpoly.map (FP E0)) (z az)) w
  rw[Zm,an,KI,La,
   show b9 (z az)=_0 (FP E0) o by
    change(z.symm (z az)).1=_;rw[MJ];rfl] at h2
  exact(h1.trans h2.symm).trans (by simp)
 let ab:=Bp (K:=K) (p:=p) (fun g=>e.coeff g);let a8:Fw K->Fi q:=_0 (FP (Fi q)) o
 have a6:(ab^r) a8=0:=by
  have h:=AD (FP (Fi q)) (_0 _) b1 ab
   (fun g=>by
    rw[AR];congr 2;ext a
    change((B5 e).coeff a:Fi q)=e.coeff a;rw[B5,_k];simp)
   A.charpoly o
  rw[al,La,ag,Fn,Ou] at h;exact h.symm
 let Φ (f:Fw K->Fi q):Fs (Fi q) (Fi p)ˣ:=∑ h:(Fi p)ˣ,Fp h (f (_N l h⁻¹))
 have ai:Φ a8=e:=by apply I6;ext k;rw[_k];simpa [a8,_0] using af k⁻¹
 have aj (f:Fw K->Fi q):Φ (ab f)=e *Φ f:=by
  apply I6;ext k;rw[_k]
  have bc:(e *Φ f).coeff k=∑ g,e.coeff g*(Φ f).coeff (g⁻¹*k):=by
   conv_lhs=>rw[show e=∑ g,Fp g (e.coeff g) from by
    apply I6;ext a;exact(_k _ a).symm]
   simp[H6,Hy]
  rw[bc];refine FU rfl fun g _=>?_
  have ba:t g (_N l k⁻¹)=_N l (k⁻¹*g):=by ext x;change ‖l (((E_ p K).symm k⁻¹) (((E_ p K).symm g) x))‖=‖l (((E_ p K).symm (k⁻¹*g)) x)‖;rw[Ff];rfl
  rw[_k,Ug,W9];exact Fh (e.coeff g*f ·) ba
 have ap:∀ n,Φ ((ab^n) a8)=e:=fun n=>by
  induction n with
  | zero=>exact ai
  | succ n ih=>rw[HR,HN,aj,ih,b2]
 exact bh (by rw[<- ap r,a6];simp[Φ])
lemma BV {p q:E3} [Fact p.Prime] (hq:q.Prime) (op:Odd p) (oq:Odd q)
  (bn:q < p) (c8:¬ q ∣ p - 1) [E8 {p} E1 K]
  {z:EZ K} (hz:Fj z p) :
  let :Gz K:=Gd K (S:={p})
   ⟨p,rfl,by have:=(IC:p.Prime).two_le;obtain⟨k,hk⟩:=op;omega⟩
  ∃ (e:PrimIdem (Fs (Fi q) (Fi p)ˣ)) (u:(EZ K)ˣ),Fp (-1:(Fi p)ˣ) (1:Fi q)*e.val=e.val /\(∑ g:(Fi p)ˣ,Fp g (1:Fi q))*e.val=0 /\u∈_G (p:=p) z /\u ∉ _I K q /\
   ∀ (θ:Fs E2 (Fi p)ˣ),FW (Fi p)ˣ (FP (Fi q)) θ=e.val ->(∀ v:(EZ K)ˣ,∃ c∈_G (p:=p) z,∃ w:(EZ K)ˣ,_l p θ v=c*w^q) /\(∀ c∈_w p q z,∃ w:(EZ K)ˣ,_l p θ c=w^q) /\
    (∃ w:(EZ K)ˣ,_l p θ u=u*w^q):=by
 classical
 have hp:p.Prime:=IC;have :FQ p:=⟨hp.ne_zero⟩;have :FQ q:=⟨hq.ne_zero⟩;have :Fact q.Prime:=⟨hq⟩;have :Gz K:=Gd K (S:={p}) ⟨p,rfl,_1 hp op⟩;intro;let R:=Fs (Fi q) (Fi p)ˣ
 obtain⟨I,hIfin,hIdec,F,hFfield,hFfin,⟨splitE⟩⟩:=
  BU (G:=(Fi p)ˣ) (q:=q) (by rwa[MK p])
 let jR:R:=Fp (-1:(Fi p)ˣ) (1:Fi q);let NR:R:=∑ g:(Fi p)ˣ,Fp g (1:Fi q);let pi (i:I) (c:F i):R:=splitE.symm (V8 i c);let j (i:I):R:=pi i 1
 have t (x:R) (i:I):x*j i=pi i (splitE x i):=
  splitE.injective <| funext fun k=>by
   by_cases hk:k=i
   ·subst hk;simp[j,pi]
   ·simp[j,pi,Ov hk]
 have a1 (i:I) (a b:F i):pi i a*pi i b=pi i (a*b):=
  splitE.injective <| funext fun k=>by
   by_cases hk:k=i
   ·subst hk;simp[pi]
   ·simp[pi,Ov hk]
 have a0 (i:I):j i*j i=j i:=by rw[t];simp[j,pi]
 have aq (i:I):j i≠0:=fun h0=>by
  have:=Fh (fun x=>splitE x i) h0;simp[j,pi] at this
 have ay (i k:I) (bs:i≠k):j i*j k=0:=by rw[t];simp[j,pi,Ov bs.symm]
 have b4:∑ i:I,j i=1:=splitE.injective <| funext fun k=>by
  rw[JI,Sk,FD,Pi.one_apply,GN k]
  ·simp[j,pi]
  ·intro i _ bs;simp[j,pi,Ov bs.symm]
  ·intro h;exact(h (Fx k)).elim
 let aw (i:I):PrimIdem R:=
  {val:=j i,idem:=a0 i,ne_zero:=aq i
   field_prop:=fun x=>by
    by_cases hx:splitE x i=0
    ·exact Nb (by rw[Ft,t,hx];simp[pi])
    ·exact KC ⟨pi i (splitE x i)⁻¹,by
      rw[Ft (j i) x,t,a1,Ji hx]⟩}
 let d:HK I:=FN.filter fun i=>splitE jR i=1/\splitE NR i=0
 have ag (i:I) (hi:i∈d):jR*j i=j i:=by rw[t,(F1.mp hi).2.1]
 have af (i:I) (hi:i∈d):NR*j i=0:=by rw[t,(F1.mp hi).2.2];simp[pi]
 have bg:∏ i∈d,Fa (F i)=q^((p - 1) / 2 - 1):=by
  let Reven:={x:R // jR*x=x/\NR*x=0}
  have ab (x:R):(jR*x=x/\NR*x=0)↔∀ i:I,i ∉ d->splitE x i=0:=
   ⟨fun ⟨hj,hN⟩ i hi=>by
    by_contra hx
    have h1:splitE jR i*splitE x i=splitE x i:=by simpa using Fh (fun y=>splitE y i) hj
    have h2:splitE NR i*splitE x i=0:=by simpa using Fh (fun y=>splitE y i) hN
    exact hi (F1.mpr ⟨Fx _,
     Gy hx (by rw[h1,F7]),(mul_eq_zero.mp h2).resolve_right hx⟩),
   fun h=>⟨splitE.injective <| funext fun i=>by
     by_cases hi:i∈d
     ·simp[(F1.mp hi).2.1]
     ·simp[h i hi],
    splitE.injective <| funext fun i=>by
     by_cases hi:i∈d
     ·simp[(F1.mp hi).2.2]
     ·simp[h i hi]⟩⟩
  let c4:Reven ≃ (∀ i:d,F i.1):=
   {toFun:=fun x i=>splitE x.1 i.1
    invFun:=fun f=>⟨splitE.symm fun i=>if hi:i∈d then f ⟨i,hi⟩ else 0,
     (ab _).mpr fun i hi=>by rw[Q6];exact S6 hi⟩
    left_inv:=fun x=>Fd <| splitE.injective <| funext fun i=>by
     rw[Q6];split_ifs with hi
     ·rfl
     ·exact((ab x.1).mp x.2 i hi).symm
    right_inv:=fun f=>funext fun i=>by simp[i.2]}
  let a6:K →+*E4:=Kt inferInstance;obtain⟨s,av⟩:=Ae (K:=K) op a6;let W0:=RZ (N0 (Fi q) fun _:Fw K=>(1:Fi q));let w₀:=Ke (K:=K)
  have c1 (x:Reven) (g:(Fi p)ˣ):x.1.coeff (s (_N a6 g)).choose=x.1.coeff g:=by
   rcases (av _ g).mp (s (_N a6 g)).choose_spec with he | he
   ·rw[he]
   ·rw[he,Bd x.2.1]
  let cd:Reven ≃ W0:=
   {toFun:=fun x=>⟨fun w=>x.1.coeff (s w).choose,by
     simp only [W0,M2,I_,Ht,F8];have h2:=BK (K:=K) op a6 (fun w=>x.1.coeff (s w).choose);rw[GJ,TQ,FU rfl fun g _=>c1 x g,AP x.2.2] at h2
     exact(mul_eq_zero.mp h2.symm).resolve_left (_9 hq oq)⟩
    invFun:=fun f=>⟨∑ g,Fp g (f.1 (_N a6 g)),
     ⟨by
      apply I6;ext k;rw[_O,F7,_k,_k]
      exact Fh f.1 ((av _ k).mpr (KC (by simp))),
     by
      apply I6;ext k
      rw[H6,Hy,H1,JC,Ot,
       H9 ((Um (Fi p)ˣ).trans (QX k)) _
        (fun h=>f.1 (_N a6 h)) fun g=>by
         rw[_O,F7,_k];rfl]
      have bz:=f.2;simp only [W0,M2,I_,Ht,F8] at bz
      rw[BK (K:=K) op a6 f.1,bz,Uq]⟩⟩
    left_inv:=fun x=>Fd <| by
     apply I6;ext k;rw[_k];exact c1 x k
    right_inv:=fun f=>Fd <| funext fun w=>by
     change(∑ g,Fp g (f.1 (_N a6 g))).coeff (s w).choose=f.1 w
     rw[_k];exact Fh f.1 (s w).choose_spec}
  let :Fintype Reven:=Om _ c4.symm
  calc
   ∏ i∈d,Fa (F i)
    =Fa Reven:=by rw[G9 c4,Qj];exact(LL d fun i=>Fa (F i)).symm
   _=q^((p - 1) / 2 - 1):=by rw[G9 cd,G9 (Ce (R:=Fi q) w₀).toEquiv,Md,Lj,QS,R4,Ah (K:=K) op]
 let n:=Au (K:=K) p q;have ba:=_6 (K:=K) hq oq bn
 have ar:n jR=1:=A0 fun v=>by
  change Au p q (Fp (-1) 1) (_h q v)=_h q v;rw[An,VW,Ao,_v (K:=K) op,Bz];have bm:=Lk _ (VA K v).2;rw[T3,Ug,W9,Ft] at bm;obtain⟨w,hw⟩:=ba bm;change w^q=_ at hw
  exact⟨w,by rw[hw,Kb]⟩
 have bc:n NR=0:=by
  let bj:Fs E2 (Fi p)ˣ:=∑ g:(Fi p)ˣ,Fp g (1:E2)
  have b7:FW (Fi p)ˣ (FP (Fi q)) bj=NR:=by simp[bj,NR,JI,Pr]
  refine A0 fun v=>?_;change Au p q NR (_h q v)=0;rw[<- b7,_D,_A];apply ba
  have au:((_l p bj v:(EZ K)ˣ):K)=algebraMap E1 K (GH E1 (v:K)):=by
   have bo:_l p bj v=∏ g:(Fi p)ˣ,_g p g v:=
    Fu rfl fun g _=>by rw[_k,Uk]
   rw[bo,Units.coe_prod,G4];have :Ko E1 K:=HQ {p} E1 K;rw[Lv E1 (v:K)];exact Ii (E_ p K).symm _ _ fun _=>rfl
  rw[Wt];intro w;rw[au]
  rcases AX v with h | h <;> simp[h,<- V0]
 have ad (i:I) (hi:i ∉ d):n (j i)=0:=by
  have c0:splitE jR i≠1\/splitE NR i≠0:=by by_contra h;push Not at h;exact hi (F1.mpr ⟨Fx _,h.1,h.2⟩)
  rcases c0 with hj | hN
  ·have bi:jR*j i=-j i:=by
    have cb:jR*jR=1:=by rw[Il];simp;rfl
    have bu:splitE jR i*splitE jR i=1:=by simpa using Fh (fun x=>splitE x i) cb
    rw[t,(mul_self_eq_one_iff.mp bu).resolve_left hj];change splitE.symm (V8 i (-1))=-splitE.symm (V8 i 1);rw[Pi.single_neg,NW]
   have c2:(2:Fi q)•n (j i)=0:=by rw[two_smul,<- S8,<- NW,<- bi,Ff,ar,F7]
   exact(smul_eq_zero.mp c2).resolve_left (_9 hq oq)
  ·have hy:pi i (splitE NR i)⁻¹*NR*j i=j i:=by
    rw[F0,t,a1,Ji hN]
   rw[<- hy,Ff,Ff,bc,mul_zero,zero_mul]
 let a9 (i:I):=Zy (n (j i));obtain⟨bq,bk⟩:=Dj (K:=K) hq op oq bn;let :Fintype (Af K q):=bq
 let b2:Af K q ≃ ∀ i:d,a9 i.1:=
  {toFun:=fun x i=>⟨n (j i.1) x,⟨x,rfl⟩⟩
   invFun:=fun f=>∑ i:d,(f i).1
   left_inv:=fun x=>by
    have br:∑ i:I,n (j i) x=x:=by simpa [JI,UA] using Fh (fun r=>n r x) b4
    change ∑ i:d,n (j i.1) x=x
    conv_rhs=>rw[<- br]
    rw[Qt d (fun i=>n (j i) x)]
    exact VB (Mu _) fun i _ hi=>by rw[ad i hi,KI]
   right_inv:=fun f=>funext fun i=>Fd <| by
    change n (j i.1) (∑ k:d,(f k).1)=(f i).1;rw[JI,GN i]
    ·obtain⟨y,hy⟩:=(f i).2;rw[<- hy,<- HN,<- Ff,a0]
    ·intro k _ c6;obtain⟨y,hy⟩:=(f k).2;rw[<- hy,<- HN,<- Ff,ay i.1 k.1 (fun h=>c6 (Fd h.symm)),La,KI]
    ·intro hi;exact(hi (Fx i)).elim}
 let al (i:I) (c:F i) (m:a9 i):a9 i:=
  ⟨n (pi i c) m.1,by
   obtain⟨y,hy⟩:=m.2
   exact⟨n (pi i c) y,by
    rw[<- hy,<- HN,<- HN,<- Ff n,<- Ff n,Ft (j i)]⟩⟩
 have aa (i:I) (m:a9 i) (hm:m≠0):F6 (fun c:F i=>al i c m):=by
  intro ao an c9;by_contra b1
  have h0:n (pi i (ao - an)) m.1=0:=by
   rw[show pi i (ao - an)=pi i ao - pi i an by simp[pi,Pi.single_sub],Gj,Y_]
   exact sub_eq_zero.mpr (Fh Hk c9)
  obtain⟨y,hy⟩:=m.2
  exact hm <| Fd <| by
   calc
    m.1=n (j i) m.1:=by rw[<- hy,<- HN,<- Ff,a0]
    _=n (pi i (ao - an)⁻¹) (n (pi i (ao - an)) m.1):=by rw[<- HN,<- Ff,a1,Ji (sub_ne_zero.mpr b1)]
    _=0:=by rw[h0,La]
 have ai (i:I) (hi:i∈d):Fa (F i)<=Fa (a9 i):=by
  have b1:=A7 (K:=K) hq op oq (j i) (aq i) (a0 i)
   (ag i hi) (af i hi)
  have ca:∃ m:a9 i,m≠0:=by
   by_contra h;push Not at h
   exact b1 <| Oh fun x=>Fh Hk (h ⟨n (j i) x,⟨x,rfl⟩⟩)
  obtain⟨m,hm⟩:=ca;exact MC _ (aa i m hm)
 have bw:∏ i∈d,Fa (a9 i)=∏ i∈d,Fa (F i):=by rw[bg,<- bk,G9 b2,Qj];exact(LL d (fun i=>Fa (a9 i))).symm
 have a7 (i:I) (hi:i∈d) (m:a9 i) (hm:m≠0) :
   Hq (fun c:F i=>al i c m):=by
  have b6:Fa (a9 i)=Fa (F i):=by
   by_contra b1
   have bv:∏ k∈d,Fa (F k) < ∏ k∈d,Fa (a9 k):=by
    rw[<- In _ _ hi,<- In _ _ hi]
    exact Ix
     (M1 (T8 (ai i hi) (SK b1))
      (WM fun _ _=>Fintype.card_pos))
     (Ga _ (TT fun k hk=>ai k (Finset.mem_of_mem_erase hk)))
   omega
  exact((Kn _).mpr ⟨aa i m hm,b6.symm⟩).2
 have a3 (v:(EZ K)ˣ) (hv:v∈_K (p:=p) z) :
   ∃ c∈_G (p:=p) z,_h q c=_h q v:=by
  let w:(EZ K)ˣ:=v*Gs K v;let k:E3:=(q+1) / 2
  have c5:2*k=q+1:=by obtain⟨m,hm⟩:=oq;omega
  have be:w∈Qw K:=by
   rw[<- Je,Ff,Ft];congr 1
   rw[<- _v (K:=K) op,<- _v (K:=K) op,
    <- Aj,show (-1:(Fi p)ˣ)*(-1)=1 by simp,BE]
  refine⟨w^k,V9 (_G (p:=p) z)
   ⟨NM _ hv (by rw[<- _v (K:=K) op v];exact _F hz _ hv),be⟩ k,?_⟩
  have bp:_h q (Gs K v)=_h q v:=by
   rw[<- _v (K:=K) op v]
   simpa [n,jR,An,Ao] using Fh (fun f=>f (_h q v)) ar
  have c7:q•_h q v=0:=by rw[<- Mm];exact(_A q (v^q)).mpr ⟨v,rfl⟩
  change ModN.mkQ q (k•(Ie v+Ie (Gs K v)))=_h q v;rw[Mm,IT];change k•(_h q v+_h q (Gs K v))=_h q v;rw[bp,<- two_nsmul,<- mul_nsmul',Ft k 2,c5,add_nsmul,one_nsmul,c7,ML]
 have aj (H:JS (EZ K)ˣ) (hH:∀ g u,u∈H->_g p g u∈H)
   (r:R) (v:(EZ K)ˣ) (hv:v∈H):∃ c∈H,n r (_h q v)=_h q c:=
  ⟨_l p (B5 r) v,RC _ fun g _=>VC _ (hH g v hv) _,
   by conv_lhs=>rw[<- CA r];exact _D (B5 r) v⟩
 obtain⟨o,a5,a8⟩:=BH hq op bn hz
 have b8:∃ l∈d,
   ∀ c∈_w p q z,n (j l) (_h q o)≠_h q c:=by
  by_contra hall;push Not at hall
  choose c am b0 using fun i:d=>hall i.1 i.2
  have bf:_h q o=_h q (∏ i:d,c i):=by have bd:=b2.left_inv (_h q o);change ∑ i:d,n (j i.1) (_h q o)=_h q o at bd;rw[<- bd];simp_rw[b0];rw[<- JI];exact Fh (ModN.mkQ q) (ofMul_prod FN c).symm
  obtain⟨w,hw⟩:=(Bz q o _).mp bf;obtain⟨_,γ,cc⟩:=RC (_w p q z) fun i _=>am i;refine a8 ⟨a5,γ*(w:EZ K),?_⟩;rw[hw,GB,GC,F9,<- VQ];exact FL cc _
 obtain⟨l,a2,a4⟩:=b8;let ae:a9 l:=⟨n (j l) (_h q o),⟨_h q o,rfl⟩⟩
 have ak:ae≠0:=fun h0=>a4 1 (Sh _) <| by
  simpa [ae,_h] using Fh Hk h0
 obtain⟨w₀,ac,b9⟩:=a3 o a5;let u:(EZ K)ˣ:=_l p (B5 (j l)) w₀
 have bl:u∈_G (p:=p) z:=by
  have az (g:(Fi p)ˣ):_g p g w₀∈Qw K:=by rw[<- Je,<- _v (K:=K) op,<- Aj,Ft (-1:(Fi p)ˣ) g,Aj,_v (K:=K) op,(Je K w₀).mpr ac.2]
  exact RC (_G (p:=p) z) fun g _ =>
   VC (_G (p:=p) z) ⟨_F hz _ ac.1,az g⟩ _
 have b3:_h q u=ae.1:=by
  change _h q (_l p (B5 (j l)) w₀)=n (j l) (_h q o)
  conv_rhs=>rw[<- b9,<- CA (j l)]
  exact(_D (B5 (j l)) w₀).symm
 have ap:u ∉ _I K q:=fun hpow =>
  ak <| Fd <| by rw[<- b3];exact(_A q u).mpr hpow
 refine⟨aw l,u,ag l a2,af l a2,bl,ap,fun θ ah=>⟨?_,?_,?_⟩⟩
 ·intro v;obtain⟨cF,bt⟩:=a7 l a2 ae ak ⟨n (j l) (_h q v),⟨_h q v,rfl⟩⟩
  have au:n (j l) (_h q v)=n (pi l cF*j l) (_h q o):=by simpa [al,ae,Ff,HN] using (Fh Hk bt).symm
  obtain⟨bx,ax,b5⟩:=aj _ (fun g _=>_F hz _)
   (pi l cF*j l) o a5
  obtain⟨c,am,b0⟩:=a3 bx ax
  obtain⟨w,hw⟩:=(Bz q (_l p θ v) c).mp <| by
   rw[<- _D θ v,ah];exact au.trans (b5.trans b0.symm)
  exact⟨c,am,w,hw⟩
 ·intro c hc
  have c3:(⟨n (j l) (_h q c),⟨_h q c,rfl⟩⟩:a9 l)=0:=by
   by_contra b1
   obtain⟨cF,bt⟩:=a7 l a2 _ b1 ae
   have au:n (j l) (_h q o)=n (pi l cF*j l) (_h q c):=by simpa [al,ae,Ff,HN] using (Fh Hk bt).symm
   obtain⟨c',bb,bh⟩:=aj _ (fun g _=>AF hz _)
    (pi l cF*j l) c hc
   exact a4 c' bb (au.trans bh)
  obtain⟨w,hw⟩:=(_A q (_l p θ c)).mp <| by
   rw[<- _D θ c,ah];exact Fh Hk c3
  exact⟨w,hw.symm⟩
 ·exact(Bz q (_l p θ u) u).mp <| by
   rw[<- _D θ u,ah];change n (j l) (_h q u)=_h q u;rw[b3];change n (j l) (n (j l) (_h q o))=_;rw[<- HN,<- Ff,a0]
end GoodIdempotent
end
section
open NumberField IsCMField Polynomial Filter Topology
open scoped BigOperators nonZeroDivisors Classical
section Helpers
lemma AS (F:Type*) [Field F] [Fo F]
  {q:E3} (hq:2<=q) (c:G5 (EZ F)) :
  ∃ I:_a F q,
   FC ⟨I.1,Fc (_b hq I)⟩=c:=by
 obtain⟨A,r⟩:=Hh c⁻¹;have e:=HZ A.2
 have f:E7 {(q:EZ F)}≠⊥:=fun h0=>by
  have :q=0:=PB.mp (Fy.mp h0);omega
 have o:=GV e f;let s:=(FS (A.1*E7 {(q:EZ F)})).toFinset;let a (P:FZ (EZ F)):=(FS A.1).count P
 have b:∀ P∈s,Yn P:=fun P hP =>
  Gc P (FJ.mp hP)
 have t (P:s):∃ x:EZ F,x∈P.1^a P.1/\x ∉ P.1^(a P.1+1):=by
  by_contra hall;push Not at hall
  have a1:P.1^a P.1*⊤=P.1^a P.1*P.1:=by rw[UJ,<- Gu];exact Mp (fun x hx=>hall x hx) (O8 (Wm _))
  exact(GI (b P.1 P.2)).ne_top
   (Gx (Gb _ (b P.1 P.2).ne_zero) a1).symm
 choose x hx_in hx_not using t
 obtain⟨y,hy⟩:=Sl (R:=EZ F)
  (s:=s) (fun P=>P) (fun P=>a P+1) b (fun _ _ _ _ h=>h) x
 have i (P:FZ (EZ F)) (hP:P∈s):y ∉ P^(a P+1):=fun hmem =>
  hx_not ⟨P,hP⟩ (by simpa [T9] using R0 _ hmem (hy P hP))
 have m:y≠0:=fun hy0=>by
  have k:E7 {(q:EZ F)}≠⊤:=fun htop=>by
   have h1:=Oc.mpr htop;rw[GW,H7,H2,HU,Ja] at h1
   exact(Ul (by omega:1 < q) Module.finrank_pos.ne').ne' h1
  obtain⟨P,d⟩:=PJ
   (show FS (E7 {(q:EZ F)})≠0 from fun h0 =>
    k (by rw[<- Gh f,h0,U7,Jk]))
  exact i P (FJ.mpr
   ((Ju e f).symm ▸ V_.mpr (KC d)))
   (hy0 ▸ Ze _)
 obtain⟨J,hJ⟩:A.1 ∣ E7 {y}:=by
  rw[<- Gh e,Nf];refine Ni (fun P hP Q hQ hne=>?_) (fun P hP=>?_)
  ·have z:=Gc P (FJ.mp hP);have v:=Gc Q (FJ.mp hQ)
   exact((Ha.mpr (((GI z).isMaximal z.ne_zero).coprime_of_ne
    ((GI v).isMaximal v.ne_zero) hne)).pow_left).pow_right
  ·have u:P∈s:=FJ.mpr
    ((Ju e f).symm ▸
     V_.mpr (Nb (FJ.mp hP)))
   exact GP.mpr (IA.mpr (Gt.mpr
    (by simpa [XA] using XV _ (O8 (Wm _) (hy P u)) (hx_in ⟨P,u⟩))))
 have g:J≠⊥:=fun h0=>m (Fy.mp (by rw[hJ,h0,PS]))
 have n:F_ J (E7 {(q:EZ F)}):=by
  rw[Ha]
  by_contra hntop
  have l:J ⊔ E7 {(q:EZ F)}≠⊥:=fun h0=>g (le_bot_iff.mp (h0 ▸ le_sup_left))
  obtain⟨P,d⟩:=PJ
   (show FS (J ⊔ E7 {(q:EZ F)})≠0 from fun h0 =>
    hntop (by rw[<- Gh l,h0,U7,Jk]))
  have j:=GP.mp (GA d)
  obtain⟨Q,hQ,p⟩:=Kd o
   (Gc P d).irreducible
   ((GP.mpr (le_sup_right.trans j)).trans (JH _ _))
  have a0:P^a P ∣ A.1:=by
   rw[<- Gh e,<- Multiset.prod_replicate]
   exact MI (Px.mpr fun R=>by
    by_cases h:R=P
    ·simp[a,h]
    ·rw[R1,OC (SK h)];exact Mo _)
  exact i P (FJ.mpr (associated_iff_eq.mp p ▸ hQ))
   (GP.mp (show P^(a P+1) ∣ E7 {y} by
    rw[hJ,Gu];exact OS a0 (GP.mpr (le_sup_left.trans j)))
    (HS rfl))
 refine⟨⟨J,n⟩,?_⟩
 have w:FC A*FC ⟨J,Fc g⟩=1:=by rw[<- Ff,show A*⟨J,Fc g⟩=⟨E7 {y},Fc (mt Fy.mp m)⟩ from Fd hJ.symm,Gw];exact⟨y,rfl⟩
 rw[r,inv_mul_eq_one] at w;exact w.symm
lemma AV (F:Type*) [Field F] [Fo F] [IY F]
  {x:F} (l:x≠0):0 < GH E1 x:=by
 have d:((GH E1 x:E0):E4)=∏ c:F →+*E4,c x:=by
  rw[show ((GH E1 x:E0):E4)=(algebraMap E1 E4) (GH E1 x) by norm_cast,Pq E1 E4 x]
  exact Ii
   {toFun:=AlgHom.toRingHom,invFun:=RingHom.toRatAlgHom,
    left_inv:=fun _=>AlgHom.ext fun _=>rfl,right_inv:=fun _=>OL fun _=>rfl}
   _ _ fun _=>rfl
 let b (w:Fw F):HK (F →+*E4):={w.embedding,Nm w.embedding}
 have e:Set.PairwiseDisjoint (FN:HK (Fw F)) b:=fun f _ g _ hne =>
  Finset.disjoint_left.mpr fun c h1 h2=>by
   simp only [b,O4,Nj] at h1 h2
   have i:∀ w:Fw F,c=w.embedding\/c=Nm w.embedding->Si c=w:=
    fun w h=>by rcases h with rfl | rfl <;> simp[Wu]
   exact hne ((i f h1).symm.trans (i g h2))
 have k:(FN:HK (Fw F)).biUnion b=FN:=by
  ext c;simp only [U8,Fx,true_and,iff_true]
  exact⟨Si c,by rcases Wv c with h | h <;> simp[b,h]⟩
 have j:∏ c:F →+*E4,c x=((∏ w:Fw F,‖w.embedding x‖^2:E0):E4):=by
  rw[<- k,Finset.prod_biUnion e,Complex.ofReal_prod];refine Fu rfl fun w _=>?_
  rw[NN (fun h=>Sm w.embedding
   (WX.mpr h.symm)),Vj,
   Complex.mul_conj,Rs]
 have a:(GH E1 x:E0)=∏ w:Fw F,‖w.embedding x‖^2:=Complex.ofReal_injective (d.trans j)
 exact_mod_cast a ▸ WM fun (w:Fw F) _ =>
  Jm (norm_pos_iff.mpr ((Gm _ w.embedding.injective).mpr l)) 2
lemma BB (F:Type*) [Field F] [Fo F] [IY F]
  {q n:E3} (k:2<=q) (l:1<=n) {α:EZ F} (d:(q:EZ F)^n ∣ α - 1) :
  E6 (E7 {α}) ≡ 1 [MOD q^n]:=by
 have c:α≠0:=fun h0=>by
  rw[h0,Rf,Up] at d;have h:=Int.natAbs_dvd_natAbs.mpr (LZ (GH E2) d);rw[Fn,H7,H2,FD,HU,HU,Ja,Int.natAbs_one,Ng] at h
  exact(Ul (Ul (by omega:1 < q) Module.finrank_pos.ne') (by omega)).ne' h
 have a:0 < GH E2 α:=by
  have:=AV F (by exact_mod_cast c:(α:F)≠0)
  rw[<- P0] at this;exact_mod_cast this
 obtain⟨β,g⟩:=d;let b:=YW F
 have f:(GH E2 α:Fi (q^n))=1:=by
  rw[Algebra.norm_eq_matrix_det b,
   show α=1+((q^n:E3):E2)•β by rw[QO,IW];push_cast;linear_combination g,
   IT,FD,Ur]
  change(FP (Fi (q^n))) (Matrix.det _)=1
  rw[RingHom.map_det,show (FP (Fi (q^n))).mapMatrix
   (1+((q^n:E3):E2)•Algebra.leftMulMatrix b β)=1 by
    ext i j;simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,Ht,IT,Ff,eq_intCast,IW,I7,zero_mul,Rg]
    by_cases hij:i=j <;> simp[Matrix.one_apply,hij],
   Matrix.det_one]
 rw[<- Lg,Hv]
 have e:((E6 (E7 {α}):E2):Fi (q^n))=1:=by rw[GW,Int.natAbs_of_nonneg a.le];exact f
 simpa using e
lemma BN {q n:E3} (f:q.Prime) (oq:Odd q) (hn:2<=n) :
  let a:JS (Fi (q^n))ˣ:=
   (J_ (Ic (Gl q (by omega:n≠0)) (Fi q)).toMonoidHom).ker
  GQ a=q^(n - 1) /\
  ∀ H:JS a,H.index=q ->
   ∀ x:a,x∈H↔Ic (KM q hn) (Fi (q^2)) x.1.1=1:=by
 have :FQ q:=⟨f.ne_zero⟩;have :FQ (q^n):=⟨Gb n f.ne_zero⟩;have :FQ (q^2):=⟨Gb 2 f.ne_zero⟩;intro a
 let φ:(Fi (q^n))ˣ →* (Fi q)ˣ:=
  J_ (Ic (Gl q (by omega:n≠0)) (Fi q)).toMonoidHom
 have p:Hq φ:=fun y =>
  have a5:Ww y.1.val q:=
   (Hf _ _).mp (by rw[Gv];exact y.isUnit)
  ⟨((Hf _ _).mpr (a5.pow_right n)).unit,Hr (by simp[φ])⟩
 have b:GQ a=q^(n - 1):=by
  have a8:=OM a
  have ac:a.index=Fa (Fi q)ˣ:=by rw[SY,Fk];exact G9 (QuotientGroup.quotientKerEquivOfSurjective φ p).toEquiv
  rw[ac,Fk,Q7,Fk,Q7,
   Pw f (by omega),I5 f] at a8
  rw[Fk]
  exact Ls (by have:=f.two_le;omega) a8
 refine⟨b,?_⟩
 have a9 (k:E3):∃ m:E3,¬ q ∣ m/\(1+q)^(q^k)=1+m*q^(k+1):=by
  induction k with
  | zero=>exact⟨1,f.not_dvd_one,by ring⟩
  | succ k ih =>
   obtain⟨m,hm,v⟩:=ih
   have af:3<=q:=by obtain⟨t,ht⟩:=oq;have:=f.two_le;omega
   have a7:(1+m*q^(k+1))^q=
     1+m*q^(k+2)+∑ i∈Fm (q - 1),
      (m*q^(k+1))^(i+2)*IJ q (i+2):=by
    rw[Mj 1,W6,show q+1=q - 1+1+1 by omega,SZ,SZ]
    simp only [GM,F8,LX,Py,Nat.cast_id]
    have h1:(m*q^(k+1))^1*IJ q 1=m*q^(k+2):=by rw[JT,P2];ring
    have ad:∑ x∈Fm (q - 1),(m*q^(k+1))^(x+1+1)*q.choose (x+1+1)=∑ i∈Fm (q - 1),(m*q^(k+1))^(i+2)*q.choose (i+2):=rfl;rw[h1,ad];ring
   have o:q^(k+3) ∣ ∑ i∈Fm (q - 1),
     (m*q^(k+1))^(i+2)*IJ q (i+2):=by
    refine Lt fun i hi=>?_;rw[Hm] at hi;rw[F9,<- FE]
    by_cases hiq:i+2=q
    ·rw[hiq]
     exact(KM q (by nlinarith:k+3<=(k+1)*q)).trans
      (FL (JH _ _) _)
    ·rw[HR q (k+2)]
     exact Ft _ (IJ q (i+2)) ▸ OS
      (f.dvd_choose_self (by omega) (by omega))
      ((KM q (by nlinarith:k+2<=(k+1)*(i+2))).trans (JH _ _))
   obtain⟨r,hr⟩:=o;refine⟨m+r*q,fun hd=>hm ((Nat.dvd_add_left (JH q r)).mp hd),?_⟩;rw[Gu,FE,v,a7,hr];ring
 have u:Nw ((1+q:E3):Fi (q^n)):=
  (Hf _ _).mpr
   ((Mj 1 q ▸ (Nat.coprime_self_add_left (m:=q) (n:=1)).mpr (Nat.coprime_one_left q)).pow_right n)
 let g:a:=⟨u.unit,Hr (by
  change Ic (Gl q (by omega:n≠0)) (Fi q) ((1+q:E3):Fi (q^n))=1
  rw[FX,LP,Hv,I7,Rg])⟩
 have a6:IB g=q^(n - 1):=by
  obtain⟨j,aa,c⟩:=(RD f).mp
   (b ▸ Fk (α:=a) ▸ SG (x:=g))
  suffices j=n - 1 by rw[c,this]
  by_contra ab
  have a0:((1+q:E3):Fi (q^n))^(q^j)=1:=by
   simpa [g] using Fh (fun x:a=>(x.1.1:Fi (q^n)))
    (c ▸ JM g:g^(q^j)=1)
  obtain⟨m,hm,v⟩:=a9 j;rw[<- IG,v,LP,Hv,add_eq_left] at a0
  have a4:q^(j+2) ∣ m*q^(j+1):=
   (KM q (by omega:j+2<=n)).trans ((Gi _ _).mp a0)
  rw[Gu,Ft (q^(j+1)) q] at a4;exact hm (Qm (Jm f.pos _) a4)
 let P:JS a:=PK (g^q)
 have l:GQ P=q^(n - 2):=by
  rw[Sn,orderOf_pow,a6,
   Nat.gcd_eq_right (Gl q (by omega:n - 1≠0)),
   show q^(n - 1)=q^(n - 2)*q by rw[<- Gu,show n - 2+1=n - 1 by omega],
   Nat.mul_div_cancel _ f.pos]
 have a2 (K:JS a) (hPK:P<=K) (hK:K≠⊤):K=P:=by
  obtain⟨j,aa,c⟩:=(RD f).mp (b ▸ Ps K)
  have a1:GQ P<=GQ K:=by
   rw[Fk,Fk]
   exact MC (fun z:P=>(⟨z.1,hPK z.2⟩:K))
    fun _ _ h=>Fd (KB h)
  have ae:n - 2<=j:=(Od f.one_lt).mp (by rwa[l,c] at a1)
  have ab:j≠n - 1:=fun h=>hK (Np K (by rw[c,h,b]))
  exact(Subgroup.eq_of_le_of_card_ge hPK (by rw[l,c,show j=n - 2 by omega])).symm
 let K2:JS a:=(J_ (Ic (KM q hn) (Fi (q^2))).toMonoidHom).ker.comap a.subtype
 have d (y:a):y∈K2↔Ic (KM q hn) (Fi (q^2)) y.1.1=1:=by simp only [K2,Subgroup.mem_comap,Subgroup.coe_subtype,Zn,Units.ext_iff,Units.coe_map,JV];rfl
 have s:K2=P:=a2 K2
  (Qx.mpr ((d _).mpr (by
   obtain⟨m,_,v⟩:=a9 1;rw[JT] at v
   rw[show (g^q).1.1=((1+q)^q:E3) by simp[g],FX,v,LP,Hv,JZ,I7,mul_zero,Rg])))
  (fun htop=>by
   have h1:=(d g).mp (htop ▸ Wa g)
   rw[show g.1.1=((1+q:E3):Fi (q^n)) by simp[g],FX,LP,Hv,add_eq_left] at h1
   have:=HM f.pos ((Gi _ _).mp h1)
   nlinarith [f.two_le])
 intro H e x
 have a3:H=P:=a2 H
  (Qx.mpr (by
   have w:Fa (a ⧸ H)=q:=by rw[<- Fk,<- SY,e]
   have h1:(g:a ⧸ H)^q=1:=by simpa [w] using (JG (x:=(g:a ⧸ H)))
   rwa[<- QuotientGroup.mk_pow,QuotientGroup.eq_one_iff] at h1))
  (fun htop=>f.ne_one (by rw[htop,Subgroup.index_top] at e;exact e.symm))
 rw[a3,<- s,d]
lemma _3 {R:Type*} [Tb R] {q:E3} (c:q.Prime)
  {x:R} (b:x^q=1) (a:x≠1):Fj x q:=
 M3.mpr
  ((c.eq_one_or_self_of_dvd _ (Gn b)).resolve_left (mt orderOf_eq_one_iff.mp a))
lemma _4 {F:Type*} [Field F] [Fo F] {r:E3} (e:r.Prime)
  {d:EZ F} (a:Fj (d:F) r) {P:FZ (EZ F)}
  (b:(r:EZ F) ∉ P):Fb P d≠1:=fun h1=>by
 obtain⟨c,f⟩:=(a.of_map_of_injective (Fg (EZ F) F)).sub_one_dvd_natCast e.one_lt
 exact b (f ▸ K3 _ _ (KR.mp (by simpa using h1)))
lemma _R {F:Type*} [Field F] [Fo F] {r:E3} (g:r.Prime)
  {f:EZ F} (d:Fj (f:F) r) {P:FZ (EZ F)} (i:P.IsPrime) (a:P≠⊥)
  (h:(r:EZ F) ∉ P):r ∣ E6 P - 1:=by
 have :P.IsMaximal:=i.isMaximal a;let :Field (EZ F ⧸ P):=GO P;have :Finite (EZ F ⧸ P):=F5 a;let :Fintype (EZ F ⧸ P):=GT _
 have b:(Fb P f)^r=1:=by rw[<- Fn];exact Fh _ (Fd d.pow_eq_one)
 have j:Nw (Fb P f):=
  isUnit_iff_ne_zero.mpr fun h0=>zero_ne_one (by rwa[h0,LY g.ne_zero] at b)
 have c:IB j.unit=r:=
  (g.eq_one_or_self_of_dvd _ (Gn (Hr (by simpa using b)))).resolve_left
   (fun h1=>_4 g d h (Fh L8 (orderOf_eq_one_iff.mp h1)))
 have e:r ∣ Fa (EZ F ⧸ P)ˣ:=c ▸ SG
 rwa[show Fa (EZ F ⧸ P)ˣ=E6 P - 1 by
  rw[Jb,K5,Lo,Jn,<- Fk];rfl] at e
lemma _W {F:Type*} [Field F] [Fo F]
  {r:E3} (d:r.Prime) {P:FZ (EZ F)} (a:(E6 P).Prime)
  (c:E6 P≠r):(r:EZ F) ∉ P:=fun hrP=>by
 have b:=LZ E6 (GP.mpr (IA.mpr (Gt.mpr hrP)));rw[GW,H7,H2,HU,Ja] at b;exact c ((J5 a d).mp (a.dvd_of_dvd_pow b))
lemma _Z {F:Type*} [Field F] [Fo F]
  {q B:E3} (g:q.Prime) (d:q ∣ B) {P:FZ (EZ F)} (f:P.IsPrime)
  (a:(E6 P).Prime) (c:¬ E6 P ∣ B) :
  F_ P (E7 {(q:EZ F)}):=by
 rw[Ha]
 by_contra hntop
 have b:P≠⊥:=fun h0=>a.ne_zero (h0 ▸ RE);have e:(q:EZ F)∈P:=((f.isMaximal b).eq_of_le hntop le_sup_left).symm ▸ Qy (HS rfl);exact _W g a (fun heq=>c (heq ▸ d)) e
lemma _P {M E:Type*} [Field M] [Fo M]
  [Field E] [Fo E] [Tc M E] {Q:FZ (EZ E)} (j:Q.IsPrime)
  (f:(E6 Q).Prime) :
  let P:=Q.under (EZ M)
  P.IsPrime/\P≠⊥/\Gq (EZ M) Q=P/\E6 P=E6 Q:=by
 have g:Q≠⊥:=fun h0=>f.ne_zero (h0 ▸ RE);have :Q.IsPrime:=j;have :Q.IsMaximal:=j.isMaximal g;let P:=Q.under (EZ M);have c:Q.LiesOver P:=⟨rfl⟩;have e:P.IsPrime:=Ka (EZ M) Q
 have d:P≠⊥:=fun h0=>by
  have :Q.LiesOver (⊥:FZ (EZ M)):=h0 ▸ c;exact g (KX (EZ M) Q)
 have :P.IsMaximal:=e.isMaximal d;have a:=JU Q P
 have b:E6 Q=(E6 P)^Q.inertiaDeg (EZ M):=by rw[<- MT (EZ M),a,Fn]
 have i:Q.inertiaDeg (EZ M)=1:=by
  by_contra hne
  exact Nat.Prime.not_prime_pow (by have:=P4 Q (EZ M);omega) (b ▸ f)
 have h:Gq (EZ M) Q=P:=by rw[a,i,JT]
 exact⟨e,d,h,by change E6 P=_;rw[<- h,MT]⟩
lemma Ap {c a B:E0} (i:0 < c) (d:0 < a) :
  ∃ s:E0,1 < s/\s < 1+c/\B < a*Hi ((s - 1)⁻¹):=by
 let s:E0:=1+min (c / 2) (Nc (-(B / a+1)))
 have f:1 < s:=by dsimp only [s];linarith [Wf (Xt i) (OW (-(B / a+1)))]
 have h:s < 1+c:=by dsimp only [s];linarith [Nv (c / 2) (Nc (-(B / a+1)))]
 have b:s - 1<=Nc (-(B / a+1)):=by dsimp only [s];linarith [LU (c / 2) (Nc (-(B / a+1)))]
 have g:B / a+1<=Hi ((s - 1)⁻¹):=by
  calc
   B / a+1=Hi (Nc (B / a+1)):=(Yt _).symm
   _<=Hi ((s - 1)⁻¹):=Tk (OW _)
     ((le_inv_comm₀ (OW _) (sub_pos.mpr f)).mpr (by rwa[Real.exp_neg] at b))
 have e:=Fv g d.le;rw[LW,K0 _ d.ne',F8] at e
 exact⟨s,f,h,by linarith⟩
lemma _Y {G:Type*} [Monoid G] {x:G} {N e:E3}
  (a:x^N=1) (b:e % N=1 % N):x^e=x:=by
 have h (n:E3):x^n=x^(n % N):=by conv_lhs=>rw[<- JE n N,G0,FE,a,GM,F7]
 rw[h e,b,<- h 1,JT]
lemma AJ {M:Type*} [Field M] [Fo M]
  {q:E3} (hq:q.Prime) (oq:Odd q)
  {m:EZ M} (az:Fj (m:M) q)
  {a:(EZ M)ˣ} (aw:∀ b:M,b^q≠(a:M)) :
  have a5:NE (X^q - C (a.1:M)):=by
   have bb:q≠2:=fun h=>by subst h;obtain⟨k,hk⟩:=oq;omega
   simpa using Lb hq bb 1 aw
  let :Fact (NE (X^q - C (a.1:M))):=⟨a5⟩;let E:=XB (X^q - C (a.1:M))
  have b2:Fo E:=by have bc:Jx M E:=(MU (Kw hq.pos _)).finite;have :Jx E1 E:=N4 M E;exact {to_charZero:=Ig (algebraMap M E).injective}
  ∀ (d:_a M q),d.1.IsPrime->(E6 d.1).Prime ->(∀ e:FZ (EZ E),e.IsPrime->e.LiesOver d.1->E6 e=E6 d.1 ->∃ b:EZ M ⧸ d.1,b^q=Fb d.1 a.1) /\
   ((∃ b:EZ M ⧸ d.1,b^q=Fb d.1 a.1) ->(∀ e:FZ (EZ E),e.IsPrime->e.LiesOver d.1 ->E6 e=E6 d.1/\Gq (EZ M) e=d.1) /\
    GQ {e:FZ (EZ E) // e.IsPrime/\e.LiesOver d.1}=q):=by
 intro a5 b7 E b2 d j ad;have :FQ q:=⟨hq.ne_zero⟩;let b5:=MU (Kw hq.pos (a.1:M));have :Jx M E:=b5.finite
 have aa:Fl M E=q:=by rw[b5.finrank,Rt,TI]
 have l:(IS q M).Nonempty:=⟨(m:M),(Jg hq.pos).mpr az⟩;have :(X^q - C (a.1:M)).IsSplittingField M E:=Ky l a5;have :Ko M E:=Kp l a5 E;let ak:E:=On (X^q - C (a.1:M))
 have a0:ak^q=algebraMap M E (a.1:M):=by have h0:=TC (X^q - C (a.1:M));simp only [eval₂_sub,eval₂_X_pow,eval₂_C] at h0;exact sub_eq_zero.mp h0
 let α:EZ E:=⟨ak,J3 hq.pos (a0.symm ▸ a.1.2.algebraMap)⟩;have r:α^q=algebraMap (EZ M) (EZ E) a.1:=Fd a0;have a6:d.1≠⊥:=_b hq.two_le d;have :d.1.IsPrime:=j;have :d.1.IsMaximal:=j.isMaximal a6;let :Field (EZ M ⧸ d.1):=GO d.1;have :Finite (EZ M ⧸ d.1):=F5 a6;let :Fintype (EZ M ⧸ d.1):=GT _
 have a4:(q:EZ M) ∉ d.1:=fun hq_mem =>
  j.ne_top (top_le_iff.mp (Ha.mp d.2 ▸
   sup_le MW (IA.mpr (Gt.mpr hq_mem))))
 let i (e:FZ (EZ E)) (h:e.LiesOver d.1):(EZ M ⧸ d.1) →+*(EZ E ⧸ e):=
  K9 d.1 ((Fb e).comp (algebraMap (EZ M) (EZ E))) fun x hx=>by
   simp only [Kx,Fq];rwa[(FO e d.1).mp h] at hx
 constructor
 ·intro e a3 p n
  have a1:e≠⊥:=fun h0=>ad.ne_zero (by rw[<- n,h0,RE])
  have :e.IsMaximal:=a3.isMaximal a1;let :Field (EZ E ⧸ e):=GO e;have :Finite (EZ E ⧸ e):=F5 a1;let :Fintype (EZ E ⧸ e):=GT _;let f:=i e p
  have ag:Fa (EZ M ⧸ d.1)=Fa (EZ E ⧸ e):=by simp only [<- Fk];exact n.symm
  obtain⟨b,hb⟩:=((Kn f).mpr ⟨f.injective,ag⟩).2
   (Fb e α)
  exact⟨b,f.injective (by rw[Fn,hb,<- Fn,r];rfl)⟩
 ·rintro⟨b,hb⟩;obtain⟨o,rfl⟩:=IM b;obtain⟨c,v,g⟩:=Gg (S:=EZ E) d.1;have a9:c.IsPrime:=v.isPrime;let :Field (EZ E ⧸ c):=GO c;let ac:=i c g
  have ah:(Fb c α)^q=(Fb c (algebraMap (EZ M) (EZ E) o))^q:=by
   rw[<- Fn,r,<- Fn]
   simpa [ac,i] using (show ac (Fb d.1 (o^q))=ac (Fb d.1 a.1) by
    rw[Fn,hb]).symm
  have ae:Fj (Fb c (algebraMap (EZ M) (EZ E) m)) q:=
   _3 hq
    (by rw[<- Fn,<- Fn,show m^q=1 from Fd az.pow_eq_one,FD,FD])
    (fun h1=>_4 hq az a4
     (ac.injective (by simpa [ac,i] using h1)))
  have a7:∏ k∈Fm q,
    (Fb c α - (Fb c (algebraMap (EZ M) (EZ E) m))^k*
     Fb c (algebraMap (EZ M) (EZ E) o))=0:=by
   have b3:=Fh (WN (Fb c α))
    (X_pow_sub_C_eq_prod ae hq.pos rfl : (X^q - C ((Fb c (algebraMap (EZ M) (EZ E) o))^q))=_)
   simp only [eval_sub,eval_X_pow,eval_C,eval_prod,eval_X,ah,K_] at b3;exact b3.symm
  obtain⟨af,_,b8⟩:=Sf.mp a7
  have s:α - algebraMap (EZ M) (EZ E) (m^af*o)∈c:=by rwa[<- Fq,Gj,Ff,Ff,Fn,Fn]
  let G:=Gal(E/M);let eG:VX q M ≃* G:=NG l a5;let ao (w:G) (I:FZ (EZ E)):FZ (EZ E):=I.map (E5 w).toRingHom
  have aj:F6 (fun w:G=>ao w c):=fun w τ hst=>by
   let ρ:=τ⁻¹*w
   have am {y:EZ E} (hy:y∈c):E5 ρ y∈c:=by
    dsimp only at hst
    have b4:E5 w y∈ao τ c:=by rw[<- hst];exact KJ _ hy
    obtain⟨z,hz,ba⟩:=(Im (E5 τ).toRingHom
     (E5 τ).surjective).mp b4
    have b9:E5 τ (E5 ρ y)=E5 w y:=
     Fd (by change τ (τ⁻¹ (w y))=w y;rw[<- Ij,IQ,IK])
    exact(E5 τ).injective (b9.trans ba.symm) ▸ hz
   let η:=eG.symm ρ
   have a2:((η.1:Mˣ):M)^q=1:=by simpa [GC] using Fh L8 η.2
   let u:EZ M:=⟨((η.1:Mˣ):M),J3 hq.pos (a2.symm ▸ Ui)⟩
   have ar:E5 ρ α=algebraMap (EZ M) (EZ E) u*α:=Fd
    ((show ρ ak=((η:Mˣ):M)•ak by simpa [eG,η,ak] using Pu l a5 η).trans
     (So _ _))
   have b1:algebraMap (EZ M) (EZ E) u*α - algebraMap (EZ M) (EZ E) (m^af*o)∈c:=by rw[<- ar,<- show E5 ρ (algebraMap (EZ M) (EZ E) (m^af*o))=algebraMap (EZ M) (EZ E) (m^af*o) from Fd (ρ.commutes _),<- Gj];exact am s
   have b6:(algebraMap (EZ M) (EZ E) (u - 1))*α∈c:=by rw[Gj,FD];convert R0 c b1 s using 1;ring
   have an:α ∉ c:=fun av=>j.ne_top (Q3 d.1
    ((FO c d.1).mp g ▸
     (r ▸ T4 c av q hq.pos:algebraMap (EZ M) (EZ E) a.1∈c)) a.isUnit)
   have al:u=1:=by
    by_contra hne1
    exact _4 hq
     (_3 (x:=(u:M)) hq a2 (fun h=>hne1 (Fd h)))
     a4 (by
      rw[<- KL,<- FD (Fb d.1),<- Gj,Fq]
      exact(FO c d.1).mp g ▸
       (a9.mem_or_mem b6).resolve_right an)
   exact(inv_mul_eq_one.mp (by
    calc
     ρ=eG η:=(eG.apply_symm_apply ρ).symm
     _=1:=by rw[show η=1 from Fd (Hr (Fh Hk al)),FD])).symm
  have ab:Fa G=q:=by rw[<- Fk];exact(GY M E).trans aa
  let :Jy G (EZ E):=Hg (EZ M) M E (EZ E);have :MQ G (EZ M) (EZ E):=HG G (EZ M) (EZ E) M E
  have ai (w:G):ao w c∈d.1.primesOver (EZ E):=by
   refine⟨Jf (E5 w).toRingEquiv,(FO _ _).mpr ?_⟩;ext x;simp only [Ql,ao]
   rw[Im (E5 w).toRingEquiv.toRingHom
    (E5 w).surjective,
    (FO c d.1).mp g,Ql]
   have ax:E5 w (algebraMap (EZ M) (EZ E) x)=algebraMap (EZ M) (EZ E) x:=Fd (w.commutes _);exact⟨fun hx=>⟨_,hx,ax⟩,fun ⟨y,hy,h⟩=>((E5 w).injective (h.trans ax.symm)) ▸ hy⟩
  have b0:q<=(d.1.primesOver (EZ E)).ncard:=by
   calc
    q=(I2:Set G).ncard:=by rw[Set.ncard_univ,Fk,ab]
    _=((fun w:G=>ao w c) '' I2).ncard:=(Set.ncard_image_of_injective _ aj).symm
    _<=(d.1.primesOver (EZ E)).ncard:=
      Set.ncard_le_ncard (by rintro _ ⟨w,_,rfl⟩;exact ai w)
       (JK d.1 (EZ E))
  have a8:=GK d.1 (EZ E) G;rw[Fk,ab] at a8;have au:0 < d.1.ramificationIdxIn (EZ E):=GF (Ideal.ramificationIdxIn_ne_zero G);have aq:0 < d.1.inertiaDegIn (EZ E):=(If d.1 c G) ▸ P4 c (EZ M);have t:(d.1.primesOver (EZ E)).ncard=q:=Mp ((L_ _ (Lh au aq)).trans_eq a8) b0
  have ap:d.1.inertiaDegIn (EZ E)=1:=by rw[t] at a8;have:=Jp hq.pos (a8.trans (F8 q).symm);nlinarith
  refine⟨fun e a3 p=>?_,(Set.ncard_def _).symm.trans t⟩;have :e.IsMaximal:=NO e d.1
  have ay:Gq (EZ M) e=d.1:=by rw[JU e d.1,(If d.1 e G).symm,ap,JT]
  exact⟨by rw[<- MT (EZ M),ay],ay⟩
lemma Al {a m:E3} (h:a.Coprime m) (c:1<=m) :
  ∃ r:E3,r*a % m=1 % m:=by
 have :FQ m:=⟨by omega⟩
 have b:=(Hf a m).mpr h;refine⟨(b.unit⁻¹:(Fi m)ˣ).1.val,?_⟩;rw[<- Qn,JZ,Hv,Gv];exact b.unit.inv_mul
lemma AA {M E:Type*} [Field M] [Fo M] [Field E] [Fo E]
  [Tc M E] [Ko M E] {q k:E3} (p:1<=q) {β:EZ E}
  (l:(q:EZ E)^k ∣ β - 1) :
  (q:EZ M)^k ∣ HT (EZ M) (EZ E) β - 1:=by
 have g:algebraMap (EZ M) (EZ E) (HT (EZ M) (EZ E) β)=
   ∏ b:Gal(E / M),E5 b β:=by
  apply Fd;have n:=Fh (algebraMap M E) (Q8 (K:=M) (L:=E) (A:=EZ M) (B:=EZ E) β);rw[Lv] at n;change(algebraMap (EZ E) E) (algebraMap (EZ M) (EZ E) (HT (EZ M) (EZ E) β))=(algebraMap (EZ E) E) (∏ b:Gal(E / M),E5 b β);rw[<- FM (EZ M) (EZ E) E,FM (EZ M) M E,n,G4];rfl
 have a (T:HK Gal(E / M)) :
   (q:EZ E)^k ∣ (∏ b∈T,E5 b β) - 1:=by
  induction T using GS with
  | empty=>simp
  | @insert b T m ih =>
   rw[GG m,show E5 b β*(∏ j∈T,E5 j β) - 1=(E5 b β - 1)*(∏ j∈T,E5 j β)+
    ((∏ j∈T,E5 j β) - 1) by ring]
   obtain⟨c,o⟩:=l
   exact M7 (FL ⟨E5 b c,by
    simpa [Gj,FD,Ff,Fn,FX] using Fh (E5 b) o⟩ _) ih
 obtain⟨d,hd⟩:(q:EZ E)^k ∣ algebraMap (EZ M) (EZ E) (HT (EZ M) (EZ E) β - 1):=by rw[Gj,FD,g];exact a FN
 have i:((q:M)^k)≠0:=Gb k (Hw.mpr (by omega))
 have e:algebraMap M E ((HT (EZ M) (EZ E) β - 1:M) / ((q:M)^k))=(d:E):=by
  rw[Uj,Fn,FX,Rj (Gb k (Hw.mpr (by omega)))]
  have h:=Fh (algebraMap (EZ E) E) hd;simp only [Gj,FD,Ff,Fn,FX,<- FM (EZ M) (EZ E) E,FM (EZ M) M E] at h;rw[Gj,FD,h,Ft]
 have f:OF E2 ((HT (EZ M) (EZ E) β - 1:M) / ((q:M)^k)):=(LH (algebraMap M E).injective).mp (e.symm ▸ d.2);exact⟨⟨_,f⟩,Fd (((Rj i).mp rfl).trans (Ft _ _))⟩
def _X {Q:Type*} [Group Q] [Fintype Q] (S:Submonoid Q):JS Q where
 carrier:=S.carrier
 mul_mem':=S.mul_mem'
 one_mem':=S.one_mem'
 inv_mem':=fun {x} hx=>by
  rw[show x⁻¹=x^(Fa Q - 1) from Rp
   (by rw[<- HR,FH Fintype.card_pos,JG])]
  exact S.pow_mem hx _
lemma Ag {M:Type*} [Field M] [Fo M] [IY M]
  {q n B:E3} (hq:q.Prime) (hn:1<=n) (hB:B≠0) (ba:q ∣ B)
  {Q:Type*} [CommGroup Q] [Fintype Q] (ad:Odd (Fa Q))
  (ap:∀ r:E3,r.Prime->r ∣ Fa Q->r=q)
  (Φ:_a M q →* Q) (af:Hq Φ)
  (a2:∀ (I:_a M q) (α:EZ M),(q:EZ M)^n ∣ α - 1->I.1=E7 {α}->Φ I=1)
  {aq:(EZ M)ˣ}
  {f:Type*} [Field f] [Tc M f] [Fo f] [IY f] [Ko M f]
  (e:∀ (c:_a M q),c.1.IsPrime->(E6 c.1).Prime ->(∀ d:FZ (EZ f),d.IsPrime->d.LiesOver c.1->E6 d=E6 c.1 ->∃ b:EZ M ⧸ c.1,b^q=Fb c.1 aq.1) /\
   ((∃ b:EZ M ⧸ c.1,b^q=Fb c.1 aq.1) ->(∀ d:FZ (EZ f),d.IsPrime->d.LiesOver c.1 ->E6 d=E6 c.1/\Gq (EZ M) d=c.1) /\GQ {d:FZ (EZ f) // d.IsPrime/\d.LiesOver c.1}=q)) :
  ∃ (i:_a f q →* _a M q),(∀ I,(i I).1=Gq (EZ M) I.1) /\let j:JS Q:=_X (PL (Φ.comp i))
   (j.index=1\/j.index=q) /\
   (∀ g:Q,(j.index=1\/g ∉ j) ->
    ∃ c:_a M q,c.1.IsPrime/\(E6 c.1).Prime /\
     ¬ (E6 c.1 ∣ B)/\Φ c=g/\¬ ∃ b:EZ M ⧸ c.1,b^q=Fb c.1 aq.1):=by
 have ai (I:_a f q):F_ (Gq (EZ M) I.1) (E7 {(q:EZ M)}):=by
  obtain⟨b0,b4,bk,b6,bg⟩:=Zo.mp
   ((Ha.mp I.2).symm ▸ RB:(1:EZ f)∈_)
  obtain⟨w,hw⟩:=Fz.mp b6
  obtain⟨b1,an⟩:=AA (M:=M) (E:=f) hq.pos
   (⟨-w,by rw[JT];linear_combination bg - hw⟩:(q:EZ f)^1 ∣ b0 - 1)
  rw[JT] at an
  rw[Ha,P5,
   <- show HT (EZ M) (EZ f) b0 - (q:EZ M)*b1=1 by linear_combination an]
  exact R0 _ (U9 (Ideal.intNorm_mem_spanNorm (R:=EZ M) b4))
   (Qy (K3 b1 _ (HS rfl)))
 let i:_a f q →* _a M q:=
  {toFun:=fun I=>⟨Gq (EZ M) I.1,ai I⟩
   map_one':=Fd (FD (Gq (EZ M)))
   map_mul':=fun I J=>Fd (Ff (Gq (EZ M)) I.1 J.1)}
 let ac:_a f q →* Q:=Φ.comp i;let j:JS Q:=_X (PL ac)
 let ab:_a f q →* j:=
  {toFun:=fun I=>⟨ac I,⟨I,rfl⟩⟩
   map_one':=Fd (FD ac)
   map_mul':=fun I J=>Fd (Ff ac I J)}
 refine⟨i,fun _=>rfl,?_⟩
 have ag:Odd (Fa j):=ad.of_dvd_nat (by
  rw[<- Fk,<- Fk];exact Ps j)
 obtain⟨a0,b3,a7,u⟩:=Ac M hq.two_le hn ad Φ af a2 B hB
 obtain⟨v,bb,aj,z⟩:=
  Ac f hq.two_le hn ag ab (fun ⟨_,I,hI⟩=>⟨I,Fd hI⟩)
   (fun I β bd hI=>Fd (a2 (i I) (HT (EZ M) (EZ f) β)
    (AA hq.pos bd) (by simp[i,hI,Mg]))) B hB
 let IsPowM (c:_a M q):Prop:=∃ b:EZ M ⧸ c.1,b^q=Fb c.1 aq.1;let PM (g:Q):={c:_a M q // c.1.IsPrime/\(E6 c.1).Prime /\¬ (E6 c.1 ∣ B)/\Φ c=g};let PE (g:j):={d:_a f q // d.1.IsPrime/\(E6 d.1).Prime /\¬ (E6 d.1 ∣ B)/\ab d=g}
 have o (g:j) (s:E0) (y:1 < s) (hsE:s < 1+v) :
   (∑' d:PE g,(E6 d.1.1:E0)^(-s))=
    (q:E0)*∑' c:{c:PM g.1 // IsPowM c.1},(E6 c.1.1.1:E0)^(-s):=by
  have ao:=(z g s y hsE).1
  have al (d:PE g):d.1.1.LiesOver (i d.1).1/\(i d.1).1.IsPrime /\
    E6 (i d.1).1=E6 d.1.1/\IsPowM (i d.1):=by
   obtain⟨ak,_,bc,aa⟩:=_P (M:=M) d.2.1 d.2.2.1;have m:(i d.1).1=d.1.1.under (EZ M):=bc;refine⟨m ▸ ⟨rfl⟩,m ▸ ak,m ▸ aa,?_⟩
   exact(e (i d.1) (m ▸ ak) ((m ▸ aa).symm ▸ d.2.2.1)).1
    d.1.1 d.2.1 (m ▸ ⟨rfl⟩) (m ▸ aa).symm
  let am:PE g ≃ Σ c:{c:PM g.1 // IsPowM c.1},{d:FZ (EZ f) // d.IsPrime/\d.LiesOver c.1.1.1}:=
   {toFun:=fun d =>
     let h:=al d
     ⟨⟨⟨i d.1,h.2.1,h.2.2.1.symm ▸ d.2.2.1,h.2.2.1.symm ▸ d.2.2.2.1,Fh Hk d.2.2.2.2⟩,h.2.2.2⟩,⟨d.1.1,d.2.1,h.1⟩⟩
    invFun:=fun ⟨c,d⟩ =>
     have k:=((e c.1.1 c.1.2.1 c.1.2.2.1).2 c.2).1 d.1 d.2.1 d.2.2
     have l:=_Z hq ba d.2.1
      (k.1.symm ▸ c.1.2.2.1) (k.1.symm ▸ c.1.2.2.2.1)
     ⟨⟨d.1,l⟩,d.2.1,k.1.symm ▸ c.1.2.2.1,k.1.symm ▸ c.1.2.2.2.1,
      Fd (by
       change Φ (i ⟨d.1,l⟩)=g.1
       rw[show i ⟨d.1,l⟩=c.1.1 from Fd k.2];exact c.1.2.2.2.2)⟩
    left_inv:=fun _=>Fd (Fd rfl)
    right_inv:=fun ⟨c,d⟩=>by
     have k:=((e c.1.1 c.1.2.1 c.1.2.2.1).2 c.2).1 d.1 d.2.1 d.2.2;refine Sigma.ext (Fd (Fd (Fd k.2))) ?_
     have b9:∀ {aw au:FZ (EZ M)} (_:aw=au)
       (a:{d:FZ (EZ f) // d.IsPrime/\d.LiesOver aw})
       (b:{d:FZ (EZ f) // d.IsPrime/\d.LiesOver au}),a.1=b.1->HEq a b:=by
      rintro P _ rfl ⟨a,_⟩ ⟨b,_⟩ rfl;rfl
     exact b9 k.2 _ _ rfl}
  rw[<- MN am.symm];change ∑' p:(Σ c:{c:PM g.1 // IsPowM c.1},{d:FZ (EZ f) // d.IsPrime/\d.LiesOver c.1.1.1}),((fun d:PE g=>(E6 d.1.1:E0)^(-s)) ∘ am.symm) p=_
  have av (c:{c:PM g.1 // IsPowM c.1}):Finite {d:FZ (EZ f) // d.IsPrime/\d.LiesOver c.1.1.1}:=by have :c.1.1.1.IsMaximal:=c.1.2.1.isMaximal (_b hq.two_le c.1.1);exact UZ.mpr (JK c.1.1.1 (EZ f))
  rw[(ao.comp_injective am.symm.injective).tsum_sigma' (fun c=>by
   have:=av c;exact IR (O2 _)),<- tsum_mul_left]
  refine MA fun c=>?_;have:=av c;let :Fintype {d:FZ (EZ f) // d.IsPrime/\d.LiesOver c.1.1.1}:=GT _;rw[Pj]
  have ar (d:{d:FZ (EZ f) // d.IsPrime/\d.LiesOver c.1.1.1}) : ((fun b7:PE g=>(E6 b7.1.1:E0)^(-s)) ∘ am.symm) ⟨c,d⟩=
    (E6 c.1.1.1:E0)^(-s):=by
   dsimp only [K4,am,TV];rw[(((e c.1.1 c.1.2.1 c.1.2.2.1).2 c.2).1 d.1 d.2.1 d.2.2).1]
  rw[FU rfl (fun d _=>ar d),G1,GU,GJ,<- Fk,((e c.1.1 c.1.2.1 c.1.2.2.1).2 c.2).2]
 have a3:j.index<=q:=by
  by_contra hgt;push Not at hgt
  have a8:Fa j*j.index=Fa Q:=by have:=OM j;rwa[Fk,Fk] at this
  have b5:0 < (Fa j:E0)⁻¹ - (q:E0)*(Fa Q:E0)⁻¹:=by
   rw[sub_pos,<- Nz,div_lt_iff₀ (HI.mpr Fintype.card_pos),Ft,<- Nz,lt_div_iff₀ (HI.mpr Fintype.card_pos)]
   exact_mod_cast (by rw[<- a8,Ft (Fa j)]
                      exact M1 hgt Fintype.card_pos:q*Fa j < Fa Q)
  obtain⟨s,y,a9,ax⟩:=Ap (Wf a7 aj) b5 (B:=(q:E0)*b3+bb)
  have hM:=u 1 s y (Ix a9 (by linarith [Nv a0 v]))
  have hE:=z 1 s y (Ix a9 (by linarith [LU a0 v]))
  have b2:=o 1 s y (Ix a9 (by linarith [LU a0 v]))
  have a5:(∑' c:{c:PM 1 // IsPowM c.1},(E6 c.1.1.1:E0)^(-s))<=∑' c:PM 1,(E6 c.1.1:E0)^(-s):=
   Summable.tsum_le_tsum_of_inj Hk HC
    (fun _ _=>G2 (FR _) _) (fun _=>MW)
    (hM.1.comp_injective HC) hM.1
  have az:=(abs_le.mp hE.2).1;rw[b2] at az;simp only [OneMemClass.coe_one] at az;have bl:=Fv (abs_le.mp hM.2).2 (FR q:(0:E0)<=q);have be:=Fv a5 (FR q:(0:E0)<=q);linarith
 have t:j.index=1\/j.index=q:=by
  have ay:j.index ∣ Fa Q:=Fk (α:=Q) ▸ Sq j
  by_cases h1:j.index=1
  ·exact Nb h1
  ·obtain⟨r,hr,a6⟩:=RR h1;rw[ap r hr (a6.trans ay)] at a6
   exact KC (Mp a3 (HM
    (GF fun h0=>PW (zero_dvd_iff.mp (h0 ▸ ay))) a6))
 refine⟨t,fun g hgood_g=>?_⟩
 by_contra hall;push Not at hall
 have a1:∀ c:PM g,IsPowM c.1:=fun c=>hall c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
 rcases hgood_g with hidx1 | hg_not
 ·have ae:g∈j:=by rw[show j=⊤ from Subgroup.index_eq_one.mp hidx1];trivial
  have ah:Fa j=Fa Q:=by have:=OM j;rwa[hidx1,F8,Fk,Fk] at this
  have b5:0 < (q:E0)*(Fa Q:E0)⁻¹ - (Fa j:E0)⁻¹:=by
   rw[ah,show (q:E0)*(Fa Q:E0)⁻¹ - (Fa Q:E0)⁻¹=
    ((q:E0) - 1)*(Fa Q:E0)⁻¹ by ring]
   exact W3 (by have :(1:E0) < q:=Nat.one_lt_cast.mpr hq.one_lt;linarith)
    (inv_pos.mpr (HI.mpr Fintype.card_pos))
  obtain⟨s,y,a9,ax⟩:=Ap (Wf a7 aj) b5 (B:=(q:E0)*b3+bb)
  have hM:=u g s y (Ix a9 (by linarith [Nv a0 v]))
  have hE:=z ⟨g,ae⟩ s y (Ix a9 (by linarith [LU a0 v]))
  have b2:=o ⟨g,ae⟩ s y (Ix a9 (by linarith [LU a0 v]))
  have bf:(∑' c:{c:PM g // IsPowM c.1},(E6 c.1.1.1:E0)^(-s))=∑' c:PM g,(E6 c.1.1:E0)^(-s):=MN (Equiv.subtypeUnivEquiv a1) (fun c:PM g=>(E6 c.1.1:E0)^(-s));have b8:=(abs_le.mp hE.2).2;rw[b2,bf] at b8;have bj:=Fv (abs_le.mp hM.2).1 (FR q:(0:E0)<=q);linarith
 ·have :Zp (PM g):=⟨fun c=>by
   have :c.1.1.IsMaximal:=c.2.1.isMaximal (_b hq.two_le c.1);obtain⟨d,x,a4⟩:=Gg (S:=EZ f) c.1.1;have k:=((e c.1 c.2.1 c.2.2.1).2 (a1 c)).1 d x.isPrime a4
   have l:=_Z hq ba x.isPrime
    (k.1.symm ▸ c.2.2.1) (k.1.symm ▸ c.2.2.2.1)
   exact hg_not ⟨⟨d,l⟩,by
    change Φ (i ⟨d,l⟩)=g
    rw[show i ⟨d,l⟩=c.1 from Fd k.2];exact c.2.2.2.2⟩⟩
  obtain⟨s,y,bi,ax⟩:=Ap a7
   (inv_pos.mpr (HI.mpr (Fintype.card_pos (α:=Q)))) (B:=b3)
  have bh:=(abs_le.mp (u g s y bi).2).1;rw[tsum_empty] at bh;linarith
lemma Bl {a:Type*} [Field a] [Fo a] [IY a]
  {p q:E3} (hp:p.Prime) (m:q.Prime) (oq:Odd q)
  (d:(EZ a)ˣ) (c:Fj (d.1:a) q)
  (s:∀ b:_a a q,(E6 b.1:Fi (q^2))=1)
  (g:∀ η:a,η^q≠(d.1:a)):False:=by
 have :FQ q:=⟨m.ne_zero⟩;have :FQ (q^2):=⟨Gb 2 m.ne_zero⟩
 have a1:q≠2:=fun h=>by subst h;obtain⟨k,hk⟩:=oq;omega
 have f:NE (X^q - C (d.1:a)):=by simpa using Lb m a1 1 g
 have :Fact (NE (X^q - C (d.1:a))):=⟨f⟩;let F:=XB (X^q - C (d.1:a));have :Jx a F:=(MU (Kw m.pos _)).finite;have :Jx E1 F:=N4 a F;have :Fo F:={to_charZero:=Ig (algebraMap a F).injective};have :IY F:=M9 a F;have l:(IS q a).Nonempty:=⟨(d.1:a),(Jg m.pos).mpr c⟩;have :(X^q - C (d.1:a)).IsSplittingField a F:=Ky l f;have :Ko a F:=Kp l f F
 obtain⟨y,_,i,a0⟩:=
  Ag m MW (GV hp.ne_zero m.ne_zero) (JH q p)
   (by simp:Odd (Fa PUnit.{1}))
   (fun r hr h=>(hr.ne_one (Ng.mp (by simpa using h))).elim)
   (1:_a a q →* PUnit.{1}) (fun _=>⟨1,rfl⟩) (fun _ _ _ _=>rfl)
   (AJ m oq c g)
 have w:=i.resolve_right fun hq1=>m.ne_one (Ng.mp (by
  have:=Sq (_X (PL ((1:_a a q →* PUnit.{1}).comp y)))
  rwa[hq1,Nat.card_unique] at this))
 obtain⟨b,a2,_,_,_,z⟩:=a0 PUnit.unit (Nb w);have e:=_b m.two_le b;have :b.1.IsMaximal:=a2.isMaximal e;let :Field (EZ a ⧸ b.1):=GO b.1;have :Finite (EZ a ⧸ b.1):=F5 e;let :Fintype (EZ a ⧸ b.1):=GT _
 have n:q^2 ∣ Fa (EZ a ⧸ b.1)ˣ:=by
  rw[show Fa (EZ a ⧸ b.1)ˣ=E6 b.1 - 1 by
   rw[Jb,K5,Lo,Jn,<- Fk];rfl]
  exact(U_ (GF (mt H4.mp e))).mp
   ((Lg _ _ _).mp (by simpa using s b)).symm
 obtain⟨a3,v⟩:=NZ (α:=(EZ a ⧸ b.1)ˣ)
 have j:(Fb b.1 d.1)^q=1:=by rw[<- Fn];exact Fh _ (Fd c.pow_eq_one)
 have x:Nw (Fb b.1 d.1):=
  isUnit_iff_ne_zero.mpr fun h0=>zero_ne_one (by rwa[h0,LY m.ne_zero] at j)
 obtain⟨k,hk⟩:=KA.mp (v x.unit)
 have u:(Fa (EZ a ⧸ b.1)ˣ:E2) ∣ k*(q:E2):=by
  rw[<- Fk,<- NX v]
  exact orderOf_dvd_iff_zpow_eq_one.mpr (by rw[Mn,hk,GZ];exact Hr (by simpa using j))
 have o:((q:E2)^2) ∣ k*(q:E2):=
  (by exact_mod_cast n:((q:E2)^2) ∣ (Fa (EZ a ⧸ b.1)ˣ:E2)).trans u
 rw[pow_two] at o
 obtain⟨t,ht⟩:=Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast m.ne_zero:(q:E2)≠0) o
 exact z ⟨((a3^t:(EZ a ⧸ b.1)ˣ):EZ a ⧸ b.1),by
  rw[<- GC,<- GZ,<- Mn,Ft,<- ht,hk,IsUnit.unit_spec]⟩
def BG (L M:Type*) [Field L] [Fo L] [Field M] [Fo M]
  [Tc L M] {q:E3} (a:2<=q):_a M q →* G5 (EZ L) where
 toFun I:=FC ⟨Gq (EZ L) I.1,Fc (Oi.not.mpr (_b a I))⟩
 map_one':=by
  rw[show (⟨Gq (EZ L) (1:_a M q).1,_⟩:(FZ (EZ L))⁰)=1 from
   Fd (FD (Gq (EZ L))),FD]
 map_mul' I J:=by
  rw[show (⟨Gq (EZ L) (I*J).1,_⟩:(FZ (EZ L))⁰)=⟨Gq (EZ L) I.1,_⟩*⟨Gq (EZ L) J.1,_⟩ from
   Fd (Ff (Gq (EZ L)) I.1 J.1),Ff]
end Helpers
section Main
set_option maxHeartbeats 1200000 in
lemma Bv {p q n:E3} [Fact p.Prime] (u:q.Prime) (_op:Odd p) (oq:Odd q)
  (dz:q < p) (cd:¬ q ∣ p - 1) (hn:2<=n)
  {K:Type*} [Field K] [Fo K] [E8 {p} E1 K] [Gz K]
  (c3:(EZ (Fe K))ˣ)
  (cx:J_ (algebraMap (EZ (Fe K)) (EZ K)).toMonoidHom c3 ∉ _I K q) :
  let L:=Fe K;let bj:=Fa (G5 (EZ L));let a:=bj.factorization q;let m:=bj / q^a
  let v:JS (G5 (EZ L)):=
   {carrier:={c | c^(q^a)=1}
    mul_mem':=fun hx hy=>by show (_*_)^(q^a)=1;rw[F9,hx,hy,F7]
    one_mem':=GM _
    inv_mem':=fun hx=>by show _⁻¹^(q^a)=1;rw[Oo,hx,Zt]}
  let a0:G5 (EZ L) →* v:=
   {toFun:=fun c=>⟨c^m,by
     show (c^m)^(q^a)=1;rw[<- FE,Ft,L7 (Tq bj q)]
     exact JG⟩
    map_one':=Fd (GM _)
    map_mul':=fun x y=>Fd (F9 _ _ _)}
  let GoodL (i:FZ (EZ L)):Prop:=i.IsPrime/\(E6 i).Prime/\p*q^n ∣ E6 i - 1 /\¬ ∃ b:EZ L ⧸ i,b^q=Fb i c3.1
  ∀ c:v,(∃ (i:FZ (EZ L)) (hne:i≠⊥),GoodL i /\a0 (FC ⟨i,Fc hne⟩)=c) \/
   (∃ (a4 a5:FZ (EZ L)) (h1:a4≠⊥) (h2:a5≠⊥),GoodL a4/\GoodL a5 /\
    a0 (FC ⟨a5,Fc h2⟩)*
     (a0 (FC ⟨a4,Fc h1⟩))⁻¹=c):=by
 have hp:p.Prime:=IC;have :FQ p:=⟨hp.ne_zero⟩;have :FQ q:=⟨u.ne_zero⟩;have :FQ (p*q):=⟨GV hp.ne_zero u.ne_zero⟩;have :FQ (q^n):=⟨Gb n u.ne_zero⟩;have :FQ (q^2):=⟨Gb 2 u.ne_zero⟩
 have dr:q≠2:=fun h=>by subst h;obtain⟨k,hk⟩:=oq;omega
 have aa:p.Coprime q:=(HW hp u).mpr dz.ne';intro L bj a m v a0 GoodL;let M:=Kh q K;have dh:E8 {q} K M:=HA q K
 have :Fo M:=
  {to_charZero:=Ig (algebraMap K M).injective
   to_finiteDimensional:=N4 K M}
 have :IY M:=M9 K M;have d8:=FK p E1 K;have b0:=FK q K M;have ay:=d8.map_of_injective (algebraMap K M).injective;let bz:EZ M:=ay.toInteger;let g:EZ M:=b0.toInteger;have bf:Fj (bz:M) p:=ay;have e:Fj (g:M) q:=b0
 have d9:E8 {p*q} E1 M:=by
  refine⟨?_,fun x=>?_⟩
  ·intro k hk _;rw[Hj] at hk;subst k;refine⟨algebraMap K M (It p E1 K)*It q K M,M3.mpr ?_⟩
   have ho:=(Commute.all (algebraMap K M (It p E1 K))
    (It q K M)).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rw[<- ay.eq_orderOf,<- b0.eq_orderOf];exact aa)
   rwa[<- ay.eq_orderOf,<- b0.eq_orderOf] at ho
  ·have df (y:K):algebraMap K M y ∈
     O9 E1 {b:M | ∃ k:E3,k∈({p*q}:Set E3)/\k≠0/\b^k=1}:=by
    refine IX ?_
     (fun r=>by rw[<- FM E1 K M];exact Ru _ r)
     (fun _ _ _ _ ha hb=>by rw[IT];exact Ow _ ha hb)
     (fun _ _ _ _ ha hb=>by rw[Ff];exact Ox _ ha hb)
     (JL (S:={p}) (A:=E1) y)
    rintro b ⟨k,hk,_,hbk⟩;rw[Hj] at hk;subst k
    exact MV ⟨p*q,rfl,GV hp.ne_zero u.ne_zero,
     by rw[FE,<- Fn,hbk,FD,GM]⟩
   refine IX ?_ df
    (fun _ _ _ _ ha hb=>Ow _ ha hb)
    (fun _ _ _ _ ha hb=>Ox _ ha hb)
    (JL (S:={q}) (A:=K) x)
   rintro b ⟨k,hk,_,hbk⟩;rw[Hj] at hk;subst k
   exact MV ⟨p*q,rfl,GV hp.ne_zero u.ne_zero,
    by rw[Ft,FE,hbk,GM]⟩
 have b3:Fl E1 M=(p - 1)*(q - 1):=by have:=Jv (n:=p*q) M (G7 (W3 hp.pos u.pos));rwa[WO aa,I5 hp,I5 u] at this
 have cs:Fl E1 K=p - 1:=by have:=Jv (n:=p) K (G7 hp.pos);rwa[I5 hp] at this
 have ao:Fl K M=q - 1:=
  Jp (by have:=hp.two_le;omega:0 < p - 1)
   (by have:=Iu E1 K M;rwa[cs,b3] at this)
 have c9:Fl L M=2*(q - 1):=by rw[<- Iu L K M,HD L K,ao]
 let a2:JS (Fi (q^n))ˣ:=
  (J_ (Ic (Gl q (by omega:n≠0)) (Fi q)).toMonoidHom).ker
 obtain⟨d0,d1⟩:=BN u oq hn
 have al:Fa a2=q^(n - 1):=by rwa[<- Fk]
 have am:∀ r:E3,r.Prime->r ∣ Fa v->r=q:=fun r hr hrdvd=>by
  have :Fact r.Prime:=⟨hr⟩;obtain⟨x,hx⟩:=Qe r hrdvd
  exact(J5 hr u).mp
   (hr.dvd_of_dvd_pow (hx ▸ Gn (Fd x.2:x^(q^a)=1)))
 have cy:Odd (Fa (v × a2)):=by
  rw[Pf,al]
  exact(Io.mpr (by
   by_contra heven
   exact dr (am 2 Nat.prime_two (S0 (by omega))).symm)).mul oq.pow
 have co:q.Coprime m:=u.coprime_iff_not_dvd.mpr fun ⟨t,ht⟩=>by
  have bx:q^(a+1) ∣ bj:=⟨t,by
   calc
    bj=q^a*m:=(L7 (Tq bj q)).symm
    _=q^a*(q*t):=by rw[ht]
    _=q^(a+1)*t:=by rw[Gu];ring⟩
  have ea:a+1<=a:=(u.pow_dvd_iff_le_factorization (Fintype.card_pos (α:=G5 (EZ L))).ne').mp bx;omega
 have b5:Hq a0:=fun c=>by
  obtain⟨r,hr⟩:=Al (co.pow_left a).symm (QW a q u.pos)
  exact⟨c.1^r,Fd (by
   show (c.1^r)^m=c.1;rw[<- FE]
   exact _Y c.2 hr)⟩
 have ag (I:_a M q):(E6 I.1:Fi q)=1:=by
  change(Nat.castRingHom (Fi q)) (E6 I.1)=1;rw[<- Gh (_b u.two_le I),RJ,RJ];refine Multiset.prod_eq_one fun x hx=>?_;obtain⟨eb,dk,rfl⟩:=Sr.mp hx;obtain⟨P,bp,rfl⟩:=Sr.mp dk;have bi:=Gc P bp;have bm:=GI bi
  have cr:F_ P (E7 {(q:EZ M)}):=by obtain⟨e9,e5⟩:=GA bp;exact(e5 ▸ I.2).of_mul_left_left
  have c1:(q:EZ M) ∉ P:=fun hq_mem=>bm.ne_top (top_le_iff.mp
   (Ha.mp cr ▸ sup_le MW (IA.mpr (Gt.mpr hq_mem))))
  obtain⟨k,hk⟩:=_R u e bm bi.ne_zero c1;have e8:1<=E6 P:=GF (mt H4.mp bi.ne_zero)
  rw[show E6 P=1+q*k by omega,IT,FD,Ff,eq_natCast,I7,zero_mul,Rg]
 have bb (I:_a M q):Nw (E6 I.1:Fi (q^n)):=
  (Hf _ _).mpr
   (((Hf _ _).mp (ag I ▸ Xz)).pow_right n)
 let d2:_a M q →* a2:=
  {toFun:=fun I=>⟨(bb I).unit,Hr (by simp[ag I])⟩
   map_one':=Fd (Hr (by simp))
   map_mul':=fun I J=>Fd (Hr (by simp[Ff]))}
 let b2:_a M q →* v:=a0.comp (BG L M u.two_le);let Φ:_a M q →* v × a2:=b2.prod d2
 have av (I:_a M q) (α:EZ M) (hI:I.1=E7 {α}):b2 I=1:=by
  have di:FC ⟨Gq (EZ L) I.1,Fc (Oi.not.mpr (_b u.two_le I))⟩=1:=
   (Gw _).mpr ⟨HT (EZ L) (EZ M) α,by rw[hI,Mg]⟩
  simp[b2,BG,di]
 have cc:∀ (I:_a M q) (α:EZ M),(q:EZ M)^n ∣ α - 1 ->I.1=E7 {α}->Φ I=1:=fun I α dw hI=>O0 (av I α hI)
  (Fd (Hr (by
   change(E6 I.1:Fi (q^n))=1;rw[hI,<- Hv,Lg]
   exact BB M u.two_le (by omega) dw)))
 have br:Hq Φ:=by
  rintro⟨c,t⟩
  have an:q.Coprime (q - 1):=u.coprime_iff_not_dvd.mpr
   (GD (by have:=u.two_le;omega) (by have:=u.two_le;omega))
  have ct (s:a2):∃ I:_a M q,Φ I=(1,s):=by
   have bt:Ww (Fl E1 M) (q^(n - 1)):=by rw[b3];exact(((u.coprime_iff_not_dvd.mpr cd).mul_right an).symm).pow_right (n - 1)
   obtain⟨r,hr⟩:=Al bt (QW (n - 1) q u.pos);let s':a2:=s^r;let k:E3:=s'.1.1.val
   have ce:(k:Fi q)=1:=by
    simpa [k,ZMod.castHom_apply] using (Fh L8 s'.2 :
     Ic (Gl q (by omega:n≠0)) (Fi q) s'.1.1=1)
   have cz:F_ (E7 {(k:EZ M)}) (E7 {(q:EZ M)}):=by
    obtain⟨dq,dm,e2⟩:=Nat.isCoprime_iff_coprime.mpr
     ((Hf _ _).mp (ce ▸ Xz))
    rw[Ha,P5,
     <- show ((dq:EZ M)*(k:EZ M)+(dm:EZ M)*(q:EZ M))=1 by exact_mod_cast e2]
    exact XV _ (U9 (Va _ _ (HS rfl)))
     (Qy (Va _ _ (HS rfl)))
   refine⟨⟨E7 {(k:EZ M)},cz⟩,O0 (av _ (k:EZ M) rfl) ?_⟩
   ·apply Fd;apply Hr;change(E6 (E7 {(k:EZ M)}):Fi (q^n))=s.1.1;rw[GW,H7,H2,HU,Ja,IG,Gv]
    exact Fh (fun x:a2=>x.1.1) (by
     show (s^r)^Fl E1 M=s;rw[<- FE]
     exact _Y (al ▸ JG) hr)
  have cq:Ww (Fl L M) (q^a):=by rw[c9];exact((oq.coprime_two_right.mul_right an).symm).pow_right a
  obtain⟨d,hd⟩:=Al cq (QW a q u.pos);obtain⟨dx,dv⟩:=b5 (c^d);obtain⟨J,d6⟩:=AS L u.two_le dx
  have b6:F_ (J.1.map (algebraMap (EZ L) (EZ M))) (E7 {(q:EZ M)}):=by
   rw[<- show (E7 {(q:EZ L)}).map (algebraMap (EZ L) (EZ M))=E7 {(q:EZ M)} by
    rw[KF,Jq,FX],
    Ha,<- Ideal.map_sup,Ha.mp J.2,RS]
  let ap:_a M q:=⟨J.1.map (algebraMap (EZ L) (EZ M)),b6⟩
  have bu:b2 ap=c:=by
   have bs:Fl (EZ L) (EZ M)=Fl L M:=
    (@IsFractionRing.finrank_eq (EZ L) L (EZ M) M _ _ _ _ _ _ _ _ _
     (Iv fun _=>rfl) _ _ _).symm
   have e7:FC ⟨Gq (EZ L) ap.1,Fc (Oi.not.mpr (_b u.two_le ap))⟩=
     FC ⟨J.1,Fc (_b u.two_le J)⟩^Fl L M:=by
    rw[<- Fn];congr 1
    exact Fd (by
     change Gq (EZ L) ap.1=J.1^Fl L M
     rw[Ideal.relNorm_algebraMap (EZ M) J.1,bs])
   change a0 (FC ⟨Gq (EZ L) ap.1,_⟩)=c;rw[e7,Fn,d6,dv,<- FE];exact _Y (Fd c.2) hd
  obtain⟨dp,d5⟩:=ct (t*(d2 ap)⁻¹)
  exact⟨ap*dp,by rw[Ff,d5];exact O0 (by simp[Φ,bu]) (by simp[Φ])⟩
 let ai:(EZ K)ˣ:=J_ (algebraMap (EZ L) (EZ K)).toMonoidHom c3;let a8:(EZ M)ˣ:=J_ (algebraMap (EZ L) (EZ M)).toMonoidHom c3;have c5:(a8.1:M)=algebraMap K M (ai.1:K):=FM L K M (c3.1:L)
 have a3 (y:K) (hy:y^q=(ai.1:K)^(q - 1)):False:=by
  have ca:(ai.1:K)≠0:=by exact_mod_cast ai.ne_zero
  let γ:K:=(ai.1:K) / y
  have a9:γ^q=(ai.1:K):=by
   rw[Pm,hy,show (ai.1:K)^q=(ai.1:K)*(ai.1:K)^(q - 1) by
    rw[<- HR,FH u.pos],TG _ (Gb _ ca)]
  have bd:γ≠0:=fun h0=>ca (by rw[<- a9,h0,LY u.ne_zero])
  have b4:OF E2 γ⁻¹:=J3 u.pos (by
   rw[Oo,a9,Rp (by
    rw[<- Ff];exact(Fh (algebraMap (EZ K) K) ai.val_inv).trans (FD _))]
   exact(ai⁻¹.1:EZ K).2)
  exact cx (Aw.mpr
   ⟨{val:=⟨γ,J3 u.pos (a9.symm ▸ ai.1.2)⟩,inv:=⟨γ⁻¹,b4⟩,val_inv:=Fd (Qq bd),inv_val:=Fd (Ji bd)},Hr (Fd a9)⟩)
 have ar:∀ b:M,b^q≠(a8.1:M):=fun b hb=>a3 (GH K b) (by
  have:=Fh (GH K) hb
  rwa[Fn,c5,Ss,ao] at this)
 have a6:NE (X^q - C (a8.1:M)):=by simpa using Lb u dr 1 ar
 have :Fact (NE (X^q - C (a8.1:M))):=⟨a6⟩;let l:=XB (X^q - C (a8.1:M));let cg:=MU (Kw u.pos (a8.1:M));have :Jx M l:=cg.finite
 have cb:Fl M l=q:=by rw[cg.finrank,Rt,TI]
 have :Jx E1 l:=N4 M l;have :Fo l:={to_charZero:=Ig (algebraMap M l).injective};have :IY l:=M9 M l;have a1:(IS q M).Nonempty:=⟨(g:M),(Jg u.pos).mpr e⟩;have :(X^q - C (a8.1:M)).IsSplittingField M l:=Ky a1 a6;have :Ko M l:=Kp a1 a6 l
 have c0:∀ r:E3,r.Prime->r ∣ Fa (v × a2)->r=q:=fun r hr hrdvd=>by
  rw[Pf,al] at hrdvd
  rcases hr.dvd_mul.mp hrdvd with h1 | h2
  ·exact am r hr h1
  ·exact(J5 hr u).mp (hr.dvd_of_dvd_pow h2)
 obtain⟨d3,bk,ak,a7⟩:=
  Ag u (by omega) (GV hp.ne_zero u.ne_zero) (JH q p)
   cy c0 Φ br cc (AJ u oq e ar)
 let bl:_a l q →* v × a2:=Φ.comp d3;let ad:JS (v × a2):=_X (PL bl);let IsPowM (w:_a M q):Prop:=∃ b:EZ M ⧸ w.1,b^q=Fb w.1 a8.1
 have ah (hidx:ad.index=q):∃ b7:v,(b7,(1:a2)) ∉ ad:=by
  by_contra hall;push Not at hall
  let bh:JS a2:=ad.comap (ZD v a2)
  have be:∀ x:v × a2,x∈ad↔x.2∈bh:=fun ⟨c,t⟩ =>
   ⟨fun hx=>by simpa [bh] using ad.mul_mem (hall c⁻¹) hx,
   fun hx=>by simpa [bh] using ad.mul_mem (hall c) hx⟩
  have c6:bh.index=q:=by rw[<- Subgroup.index_comap_of_surjective (f:=XW v a2) bh Prod.snd_surjective,show bh.comap (XW v a2)=ad from Subgroup.ext fun x=>(be x).symm,hidx]
  have ci (ae:_a l q):(E6 ae.1:Fi (q^2))=1:=by
   have h1:=(d1 bh c6 (bl ae).2).mp ((be (bl ae)).mp ⟨ae,rfl⟩)
   have dt:((bl ae).2.1.1:Fi (q^n))=(E6 (Gq (EZ M) ae.1):Fi (q^n)):=by change(E6 (d3 ae).1:Fi (q^n))=_;rw[bk ae]
   rwa[dt,MT (EZ M),FX] at h1
  have ac:g^q=1:=Fd e.pow_eq_one
  let b1:(EZ M)ˣ:=
   {val:=g,inv:=g^(q - 1),
    val_inv:=by rw[<- HR,FH u.pos,ac],
    inv_val:=by rw[<- Gu,FH u.pos,ac]}
  let aw:(EZ l)ˣ:=J_ (algebraMap (EZ M) (EZ l)).toMonoidHom b1;have o:Fj (aw.1:l) q:=e.map_of_injective (algebraMap M l).injective
  by_cases aj:∃ η:l,η^q=(aw.1:l)
  ·obtain⟨η,ab⟩:=aj
   let cn:VX q M:=⟨J_ (algebraMap (EZ M) M).toMonoidHom b1,
    Hr (by simp[b1,e.pow_eq_one])⟩
   let σ:Gal(l / M):=NG a1 a6 cn;have bv:σ (On (X^q - C (a8.1:M)))=(g:M)•On (X^q - C (a8.1:M)):=Pu a1 a6 cn
   have bn:η≠0:=fun h0=>o.ne_zero u.ne_zero (by rw[<- ab,h0,LY u.ne_zero])
   have b9:(σ η / η)^q=1:=by rw[Pm,<- Fn,ab,show σ (aw.1:l)=(aw.1:l) from σ.commutes (g:M),SB (o.ne_zero u.ne_zero)]
   obtain⟨b,d7,bg⟩:=o.eq_pow_of_pow_eq_one b9
   have cj:σ≠1:=fun h1=>e.ne_one u.one_lt
    (Fh (fun z:VX q M=>((z.1:Mˣ):M))
     ((NG a1 a6).injective (h1.trans (FD _).symm)))
   have cm:PK σ=⊤:=by
    have bq:GQ Gal(l / M)=q:=(GY M l).trans cb
    have dl:IB σ ∣ q:=
     Nat.dvd_trans (by rw[Fk];exact SG) (dvd_of_eq bq)
    have dj:IB σ=q:=(u.eq_one_or_self_of_dvd _ dl).resolve_left (mt orderOf_eq_one_iff.mp cj)
    exact Np _ (by rw[Sn,dj,bq])
   have af (x:l) (hx:σ x=x):x∈KP (algebraMap M l):=by
    let S:JS Gal(l / M):=
     {carrier:={τ | τ x=x}
      one_mem':=IK x
      mul_mem':=fun {dg dd} h1 h2=>by change dg (dd x)=x;rw[h2,h1]
      inv_mem':=fun {τ} h=>by change τ⁻¹ x=x;conv_lhs=>rw[<- h];exact τ.symm_apply_apply x}
    have dc:S=⊤:=top_le_iff.mp (cm ▸ Qx.mpr hx)
    have c4:x∈(⊥:RK M l):=by
     rw[<- IsGalois.fixedField_top (F:=M) (E:=l)]
     exact fun τ=>by show τ.1∈S;rw[dc];trivial
    exact XF.mp c4
   by_cases hb0:b=0
   ·obtain⟨bc,de⟩:=af η ((RI bn).mp (by rw[hb0,LX] at bg;exact bg.symm))
    have ax:bc^q=(g:M):=
     (algebraMap M l).injective (by rw[Fn,de,ab];rfl)
    have aq:Fj bc (q^2):=by
     obtain⟨j,e0,c8⟩:=(RD u).mp (Gn
      (by rw[pow_two,FE,ax,e.pow_eq_one]:bc^(q^2)=1))
     have e6:j=2:=by
      by_contra hjne
      exact e.ne_one u.one_lt (ax.symm.trans (orderOf_dvd_iff_pow_eq_one.mp
       (c8 ▸ (KM q (by omega:j<=1)).trans (by rw[JT]))))
     exact M3.mpr (e6 ▸ c8)
    let F2:=IntermediateField.adjoin E1 ({bc}:Set M)
    have ds:minpoly E1 bc=Polynomial.cyclotomic (q^2) E1:=
     (minpoly.eq_of_irreducible_of_monic (G7 (Jm u.pos 2))
      (by rw[YX,<- Uz,XG]
          exact aq.isRoot_cyclotomic (Jm u.pos 2))
      (WY (q^2) E1)).symm
    have ch:Fl E1 F2=q*(q - 1):=by
     rw[IntermediateField.adjoin.finrank (J3 (Jm u.pos 2) (aq.pow_eq_one.symm ▸ Ui)),
      ds,V1,Pw u (by decide:0 < 2)];simp
    exact cd (Qm (by have:=u.two_le;omega:0 < q - 1)
                     (by rw[<- ch,<- b3,<- Iu E1 F2 M];exact JD _ _))
   ·obtain⟨r,hr⟩:=Al ((u.coprime_iff_not_dvd.mpr
     (GD (GF hb0) d7)).symm) u.pos
    let β:l:=On (X^q - C (a8.1:M)) / η^r
    have db:σ β=β:=by
     dsimp only [β]
     rw[Uj,Fn,bv,So,
      show σ η=(aw.1:l)^b*η by rw[bg,Tt _ bn],
      F9,<- FE,Ft b r,_Y o.pow_eq_one hr]
     exact mul_div_mul_left _ _ (o.ne_zero u.ne_zero)
    obtain⟨d4,da⟩:=af β db
    have cv:(a8.1:M)=d4^q*(g:M)^r:=(algebraMap M l).injective (by
     rw[Ff,Fn,Fn,da];dsimp only [β]
     rw[Pm,<- FE,Ft r q,FE,ab,
      show (On (X^q - C (a8.1:M)):l)^q=algebraMap M l (a8.1:M) from
       sub_eq_zero.mp (by have h0:=TC (X^q - C (a8.1:M));simp only [eval₂_sub,eval₂_X_pow,eval₂_C] at h0;exact h0)]
     exact(Tt _ (Gb r (o.ne_zero u.ne_zero))).symm)
    have ck:=Fh (GH K) cv
    have c2:GH K (g:M)=1:=
     As u oq aa.symm (by rw[<- Fn,e.pow_eq_one,FD])
    rw[c5,Ss,ao,Ff,Fn,Fn,c2,GM,F8] at ck;exact a3 (GH K d4) ck.symm
  ·push Not at aj
   exact Bl hp u oq aw o ci aj
 have cp (c:v) (w:_a M q) (hpr:w.1.IsPrime) (hell:(E6 w.1).Prime)
   (hndvd_pq:¬ (E6 w.1 ∣ p*q)) (bo:Φ w=(c,1)) (hnot_pow:¬ IsPowM w) :
   ∃ (i:FZ (EZ L)) (hne:i≠⊥),GoodL i /\
    a0 (FC ⟨i,Fc hne⟩)=c:=by
  obtain⟨bw,au,cf,b8⟩:=_P (M:=L) hpr hell;let i:FZ (EZ L):=w.1.under (EZ L)
  have cl:q^n ∣ E6 w.1 - 1:=by
   have h1:(E6 w.1:Fi (q^n))=1:=Fh (fun x:v × a2=>x.2.1.1) bo
   exact(U_ hell.one_lt.le).mp ((Lg _ _ _).mp (by simpa using h1)).symm
  have cw:p ∣ E6 w.1 - 1:=
   _R hp bf hpr (_b u.two_le w)
    (_W hp hell fun heq=>hndvd_pq (heq ▸ JD p q))
  have ba:¬ ∃ b:EZ L ⧸ i,b^q=Fb i c3.1:=fun ⟨b,hb⟩ =>
   hnot_pow ⟨K9 i ((Fb w.1).comp (algebraMap (EZ L) (EZ M)))
    (fun _ hx=>by simp only [Kx,Fq];exact hx) b,
    by rw[<- Fn,hb];rfl⟩
  refine⟨i,au,⟨bw,b8.symm ▸ hell,b8.symm ▸ (aa.pow_right n).mul_dvd_of_dvd_of_dvd cw cl,ba⟩,?_⟩;have h1:a0 (FC ⟨Gq (EZ L) w.1,_⟩)=c:=Fh YN bo
  rwa[show (⟨Gq (EZ L) w.1,_⟩:(FZ (EZ L))⁰)=⟨i,Fc au⟩ from
   Fd cf] at h1
 have az (d:v) (hd:ad.index=1\/(d,(1:a2)) ∉ ad) :
   ∃ (i:FZ (EZ L)) (hne:i≠⊥),GoodL i /\
    a0 (FC ⟨i,Fc hne⟩)=d:=by
  obtain⟨w,h1,h2,h3,h4,h5⟩:=a7 (d,1) hd;exact cp d w h1 h2 h3 h4 h5
 intro c
 rcases ak with hidx1 | hidxq
 ·exact Nb (az c (Nb hidx1))
 ·by_cases hc:(c,(1:a2))∈ad
  ·obtain⟨b7,c7⟩:=ah hidxq
   have cu:(c*b7,(1:a2)) ∉ ad:=fun hmem =>
    c7 (by simpa using ad.mul_mem (ad.inv_mem hc) hmem)
   obtain⟨a4,du,e3,e4⟩:=az b7 (KC c7);obtain⟨a5,dn,dy,e1⟩:=az (c*b7) (KC cu)
   exact KC ⟨a4,a5,du,dn,e3,dy,by rw[e4,e1,L0]⟩
  ·exact Nb (az c (KC hc))
end Main
end
section
open NumberField IsCMField Polynomial IsCyclotomicExtension.Rat UniqueFactorizationMonoid
open scoped nonZeroDivisors Pointwise
section Helpers
lemma AI {G:Type*} [Group G] {g:G} {i j:E3}
  (k:i < IB g) (f:j < IB g) (d:g^i=g^j):i=j:=by
 have c:∀ a b,b < IB g->g^a=g^b->a < b->False:=fun a b hb hab h=>by
  have e:=Gn (Qr (a:=g^a)
   (by rw[<- G0,K7 h.le,F8,hab]))
  have:=HM (by omega) e;omega
 rcases lt_trichotomy i j with h | h | h
 ·exact(c i j f d h).elim
 ·exact h
 ·exact(c j i k d.symm h).elim
lemma Cw {L F:Type*} [Field L] [Fo L] [Field F] [Fo F]
  [Tc L F] (b:Gal(F / L)) {m:E3} (p:0 < m) (e:IB b=m)
  (α:EZ F) (k:∏ i∈Fm m,((b^i) (α:F))=1) :
  ∃ β:EZ F,β≠0/\(α:F)*b (β:F)=(β:F):=by
 classical
 have o:F6 (fun i:Fin m=>(b^i.1).toAlgHom):=fun i j h =>
  Un (AI (e ▸ i.2) (e ▸ j.2) (Pt h))
 have s:=(linearIndependent_algHom_toLinearMap L F F).comp _ o;let c:Fin m->F:=fun i=>∏ j∈Fm i.1,(b^j) (α:F)
 have q:c ⟨0,p⟩=1:=by simp[c]
 have t:∑ i:Fin m,c i•(b^i.1).toAlgHom.toLinearMap≠0:=fun h0 =>
  OR (q.symm.trans (P6.mp s c h0 ⟨0,p⟩))
 obtain⟨y,hy⟩:∃ y:F,(∑ i:Fin m,c i•(b^i.1).toAlgHom.toLinearMap) y≠0:=by by_contra h;push Not at h;exact t (Oh h)
 let a:F:=∑ i:Fin m,c i*(b^i.1) y
 have f:a≠0:=by simpa [a,UA,T2,Ht] using hy
 have g:(α:F)*b a=a:=by
  dsimp only [a];rw[JI,GR]
  have n (i:Fin m):(α:F)*b (c i*(b^i.1) y)=
    (∏ j∈Fm (i.1+1),(b^j) (α:F))*(b^(i.1+1)) y:=by
   rw[Ff,<- F0,ON];simp only [LX,IK,c,G4];rw[Ft (α:F),<- Ij,<- HR]
   congr 2;exact Fu rfl fun j _=>by rw[HR,Ij]
  simp_rw[n]
  let u:Fin m ≃ Fin m:=
   {toFun:=fun i=>if h:i.1+1 < m then ⟨i.1+1,h⟩ else ⟨0,p⟩
    invFun:=fun j=>if j.1=0 then ⟨m - 1,by omega⟩ else ⟨j.1 - 1,by omega⟩
    left_inv:=fun ⟨i,hi⟩=>by
     by_cases h:i+1 < m
     ·simp[h]
     ·ext;simp[h];omega
    right_inv:=fun ⟨j,hj⟩=>by
     by_cases h:j=0
     ·subst h;ext;simp[FH p]
     ·ext;simp[h,FH (GF h),hj]}
  refine H9 u _ _ fun i=>?_
  by_cases h:i.1+1 < m
  ·simp[u,h,c]
  ·have r:i.1+1=m:=by omega
   rw[show u i=⟨0,p⟩ from S6 h,q,r,k,F7,F7,LX,IK,<- e,JM,IK]
 obtain⟨⟨d,hd⟩,hint⟩:=Qz
  (nonZeroDivisors E2) (Rₘ:=E1) a (Algebra.IsIntegral.isIntegral a)
 have l:OF E2 ((d:F)*a):=by simpa [So] using hint
 refine⟨⟨(d:F)*a,l⟩,fun h0 =>
  GV (Int.cast_ne_zero.mpr (HZ hd)) f (Fh Hk h0),?_⟩
 change(α:F)*b ((d:F)*a)=(d:F)*a;rw[Ff,G8,L3,g]
lemma _n {R:Type*} [CommRing R] (e:R ≃+*R) {I:FZ R} (a:I≠⊥) :
  Gk e.toRingHom I≠⊥:=fun h0=>a <| by
 have h:=Fh (Gk e.symm.toRingHom) h0;rw[UL,XX,show e.symm.toRingHom.comp e.toRingHom=Xl R from OL e.symm_apply_apply,Yz] at h;exact h
def AO {R:Type*} [CommRing R] [Ho R]
  (e:R ≃+*R):(FZ R)⁰ →* G5 R where
 toFun I:=FC ⟨Gk e.toRingHom I.1,Fc (_n e (HZ I.2))⟩
 map_one':=by
  rw[show (⟨Gk e.toRingHom (1:(FZ R)⁰).1,_⟩:(FZ R)⁰)=1 from
   Fd (by simp[Jk,RS]),FD]
 map_mul' I J:=by
  rw[show (⟨Gk e.toRingHom (I*J).1,_⟩:(FZ R)⁰)=⟨Gk e.toRingHom I.1,Fc (_n e (HZ I.2))⟩*⟨Gk e.toRingHom J.1,Fc (_n e (HZ J.2))⟩ from
   Fd (RT e.toRingHom I.1 J.1),Ff]
lemma AM {R:Type*} [CommRing R] [Ho R]
  (e:R ≃+*R) {I J:(FZ R)⁰} (f:FC I=FC J) :
  AO e I=AO e J:=by
 obtain⟨b,c⟩:=Hh (FC J)⁻¹
 have d (X:(FZ R)⁰) (hX:FC (X*b)=1):AO e (X*b)=1:=by
  obtain⟨a,i⟩:=(Gw _).mp hX
  exact(Gw _).mpr ⟨e a,by
   change Gk e.toRingHom (X.1*b.1)=E7 {e a}
   rw[i,KF,Jq];rfl⟩
 have h:=d I (by rw[Ff,f,c,IQ])
 have g:=d J (by rw[Ff,c,IQ])
 rw[Ff] at h g;exact Wh (h.trans g.symm)
def _M {R:Type*} [CommRing R] [Ho R]
  (e:R ≃+*R):G5 R →* G5 R where
 toFun c:=AO e (Hh c).choose
 map_one':=(AM e ((Hh _).choose_spec.trans (FD _).symm)).trans (FD _)
 map_mul' a b:=(AM e (by
  rw[Ff,(Hh a).choose_spec,(Hh b).choose_spec]
  exact(Hh _).choose_spec)).trans (Ff _ _ _)
lemma _y {R:Type*} [CommRing R] [Ho R]
  (e:R ≃+*R) (I:(FZ R)⁰) (a:Gk e.toRingHom I.1≠⊥) :
  _M e (FC I)=FC ⟨Gk e.toRingHom I.1,Fc a⟩:=
 AM e (Hh _).choose_spec
lemma Bn {R:Type*} [CommRing R] [Ho R]
  (b a:R ≃+*R) (c:G5 R) :
  _M (b.trans a) c=_M a (_M b c):=by
 obtain⟨I,rfl⟩:=Hh c;rw[_y (b.trans a) I (_n _ (HZ I.2)),_y b I (_n _ (HZ I.2)),_y a _ (_n _ (_n _ (HZ I.2)))];congr 1;apply Fd;change Gk (a.toRingHom.comp b.toRingHom) I.1=Gk a.toRingHom (Gk b.toRingHom I.1);rw[UL]
def C8 (p:E3) [Fact p.Prime] (K:Type*) [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K] (g:(Fi p)ˣ) :
  Gal(Fe K / E1):=by
 have :FQ p:=⟨(IC:p.Prime).ne_zero⟩;let b:Gal(K / E1):=(E_ p K).symm g
 have a (d:Gal(K / E1)) (x:Fe K):d (x:K)∈Fe K:=by
  rw[<- SH]
  have c:(Ge K).restrictScalars E1*d=d*(Ge K).restrictScalars E1:=
   (E_ p K).injective (by simp[Ft])
  exact(Fh (fun f:Gal(K / E1)=>f (x:K)) c).trans
   (Fh d (LI K x))
 exact
  {toFun:=fun x=>⟨b (x:K),a b x⟩
   invFun:=fun x=>⟨b⁻¹ (x:K),a b⁻¹ x⟩
   left_inv:=fun x=>Fd (by simp)
   right_inv:=fun x=>Fd (by simp)
   map_mul':=fun x y=>Fd (Ff b _ _)
   map_add':=fun x y=>Fd (IT b _ _)
   commutes':=fun q=>Fd (b.commutes q)}
lemma DX (p:E3) [Fact p.Prime] (K:Type*) [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K] (g h:(Fi p)ˣ) :
  C8 p K (g*h)=C8 p K g*C8 p K h:=by
 have :FQ p:=⟨(IC:p.Prime).ne_zero⟩;ext x;exact(Fh (fun f:Gal(K / E1)=>f (x:K)) (Ff (E_ p K).symm g h))
lemma DB (p:E3) [Fact p.Prime] (op:Odd p) (K:Type*) [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K] :
  C8 p K (-1)=1:=by
 have :FQ p:=⟨(IC:p.Prime).ne_zero⟩;ext x;change(E_ p K).symm (-1) (x:K)=(x:K);rw[_m (K:=K) op];exact LI K x
def _i (p:E3) [Fact p.Prime] (K:Type*) [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K] (g:(Fi p)ˣ) :
  EZ (Fe K) ≃+*EZ (Fe K):=
 (E5 (C8 p K g)).toRingEquiv
def BO (p:E3) [Fact p.Prime] (K:Type*) [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K] (g:(Fi p)ˣ) :
  G5 (EZ (Fe K)) →* G5 (EZ (Fe K)):=
 _M (_i p K g)
lemma Ew (p:E3) [Fact p.Prime] (K:Type*) [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K] (g:(Fi p)ˣ)
  (I:(FZ (EZ (Fe K)))⁰)
  (a:Gk (_i p K g).toRingHom I.1≠⊥) :
  BO p K g (FC I)=FC ⟨Gk (_i p K g).toRingHom I.1,Fc a⟩:=
 _y (_i p K g) I a
lemma EB (p:E3) [Fact p.Prime] (K:Type*) [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K] (g h:(Fi p)ˣ)
  (c:G5 (EZ (Fe K))) :
  BO p K (g*h) c=BO p K g (BO p K h c):=by
 rw[BO,show _i p K (g*h)=(_i p K h).trans (_i p K g) from
  XY fun x=>Fd (Fh (fun f:Gal(Fe K / E1)=>f x.1) (DX p K g h)),
  Bn];rfl
def Cz (p:E3) [Fact p.Prime] (K:Type*) [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K]
  (a:Fs E2 (Fi p)ˣ) (c:G5 (EZ (Fe K))) :
  G5 (EZ (Fe K)):=
 ∏ g:(Fi p)ˣ,BO p K g c^(a.coeff g)
def _j (p N:E3) [Fact p.Prime] [FQ N] (K:Type*) [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K]
  (r:Fs (Fi N) (Fi p)ˣ) (c:G5 (EZ (Fe K))) :
  G5 (EZ (Fe K)):=
 ∏ g:(Fi p)ˣ,BO p K g c^(r.coeff g).val
lemma AY {p N:E3} [Fact p.Prime] [FQ N] {K:Type*} [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K]
  (r:Fs (Fi N) (Fi p)ˣ) (a b:G5 (EZ (Fe K))) :
  _j p N K r (a*b)=_j p N K r a*_j p N K r b:=by
 simp only [_j,Ff,F9,FI]
lemma B2 {p N:E3} [Fact p.Prime] [FQ N] {K:Type*} [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K]
  (r:Fs (Fi N) (Fi p)ˣ) (c:G5 (EZ (Fe K))) :
  _j p N K r c⁻¹=(_j p N K r c)⁻¹:=by
 simp only [_j,W8,Oo,St]
lemma AW {p N:E3} [Fact p.Prime] [FQ N] {K:Type*} [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K]
  (r:Fs (Fi N) (Fi p)ˣ) :
  _j p N K r 1=1:=by
 simp only [_j,FD,GM,Finset.prod_const_one]
lemma _V {G:Type*} [CommGroup G] {N:E3} [FQ N]
  {x:G} (b:x^N=1) (a:E3):x^(a % N)=x^a:=by
 conv_rhs=>rw[<- JE a N,G0,FE,b,GM,F7]
lemma AN {p N:E3} [Fact p.Prime] [FQ N] {K:Type*} [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K]
  (a b:Fs (Fi N) (Fi p)ˣ) {c:G5 (EZ (Fe K))}
  (d:c^N=1) :
  _j p N K (a+b) c=_j p N K a c*_j p N K b c:=by
 simp only [_j,<- FI];refine Fu rfl fun g _=>?_
 rw[OO,O_,<- G0,QC,
  _V (by rw[<- Fn,d,FD])]
lemma AL {p N:E3} [Fact p.Prime] [FQ N] {K:Type*} [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K]
  (g:(Fi p)ˣ) (a:Fi N) (c:G5 (EZ (Fe K))) :
  _j p N K (Fp g a) c=BO p K g c^a.val:=by
 rw[_j,Lz g]
 ·simp[Gr]
 ·intro _ _ b;simp[Gr,b]
 ·exact fun h=>(h (Fx g)).elim
lemma A2 {p N:E3} [Fact p.Prime] [FQ N] {K:Type*} [Field K] [Fo K]
  [E8 {p} E1 K] [Gz K]
  (b a:Fs (Fi N) (Fi p)ˣ) {c:G5 (EZ (Fe K))}
  (f:c^N=1) :
  _j p N K (b*a) c=_j p N K b (_j p N K a c):=by
 have e (r:Fs (Fi N) (Fi p)ˣ):(_j p N K r c)^N=1:=by
  rw[_j,<- He]
  exact Mt fun g _=>by
   rw[<- FE,Ft _ N,FE,<- Fn,f,FD,GM]
 induction b using Is with
 | zero=>rw[zero_mul];simp[_j]
 | add x y hx hy=>rw[S7,AN _ _ f,AN _ _ (e a),hx,hy]
 | single j h =>
  induction a using Is with
  | zero=>rw[mul_zero];simp[_j]
  | add x y hx hy=>rw[LW,AN _ _ f,AN _ _ f,AY,hx,hy]
  | single i d =>
   rw[Il,AL,AL,AL,Fn,<- EB,<- FE,Ft d.val h.val,ZMod.val_mul]
   exact _V (by rw[<- Fn,f,FD]) _
lemma AH {R:Type*} [CommRing R] [ND R] [Mr R]
  {c:E3} (d:c.Prime) {a:R} (e:Fj a c) (y:R) :
  have :FQ c:=⟨d.ne_zero⟩
  ∏ b:(Fi c)ˣ,(y - a^b.val.val)=∑ i∈Fm c,y^i:=by
 have :FQ c:=⟨d.ne_zero⟩;have :Fact c.Prime:=⟨d⟩;intro
 have l:∏ b:(Fi c)ˣ,(y - a^b.val.val)=∏ z∈IS c R,(y - z):=
  Tr (fun (b:(Fi c)ˣ) _=>a^b.val.val)
   (fun b _=>(Jg d.pos).mpr (e.pow_of_coprime _ (LF b)))
   (fun f _ g _ h=>Hr (Mv c (e.pow_inj (Kg f.val) (Kg g.val) h)))
   (fun z hz=>by
    obtain⟨k,n,rfl⟩:=e.eq_pow_of_pow_eq_one ((Jg d.pos).mp hz).pow_eq_one
    have m:k≠0:=fun h0=>((Jg d.pos).mp hz).ne_one d.one_lt (by simp[h0])
    have o:=(Hf k c).mpr
     (d.coprime_iff_not_dvd.mpr (GD (GF m) n)).symm
    exact⟨o.unit,Fx _,by change a^(k:Fi c).val=_;rw[Lf n]⟩)
   (fun _ _=>rfl)
 rw[l];have j:=Fh (WN y) (Q9 e);rw[WZ R c,XH,YY] at j
 simpa using j.symm
lemma _2 {R:Type*} [CommRing R] [ND R] [Mr R]
  {p c a:E3} (u:p.Prime) (h:c.Prime) (r:p ∣ c - 1) (t:¬ p ∣ a)
  {d e:R} (l:Fj d p) (m:Fj e c) :
  have :FQ c:=⟨h.ne_zero⟩
  ∏ b:(Fi c)ˣ,(1 - d^a*e^b.val.val)=1:=by
 have :FQ c:=⟨h.ne_zero⟩;have :Fact c.Prime:=⟨h⟩;intro
 have g:(d^a)^(c - 1)=1:=by obtain⟨k,v⟩:=r;rw[v,<- FE,Ft a,F0,FE,l.pow_eq_one,GM]
 have j:(d^a)^c=d^a:=by rw[<- FH h.pos,G0,g,F7,JT]
 let y:R:=d^(p - a % p)
 have f:d^a*y=1:=by
  rw[<- G0,show a+(p - a % p)=p*(a / p+1) by
   have:=JE a p;have:=PG a u.pos
   have :p*(a / p+1)=p*(a / p)+p:=by ring
   omega,FE,l.pow_eq_one,GM]
 have n:y≠1:=fun s=>t (l.dvd_of_pow_eq_one a (by simpa [s] using f))
 have o:y^c=y:=by
  have s:(d^a*y)^c=1:=by rw[f,GM]
  rw[F9,j] at s
  calc
   y^c=(d^a*y)*y^c:=by rw[f,F7]
   _=y*(d^a*y^c):=by ring
   _=y:=by rw[s,F8]
 have q:∑ i∈Fm c,y^i=1:=
  Gx (sub_ne_zero.mpr n) (by rw[QM,o,F8])
 calc
  ∏ b:(Fi c)ˣ,(1 - d^a*e^b.val.val)
   =∏ b:(Fi c)ˣ,(d^a*(y - e^b.val.val)):=
     Fu rfl fun _ _=>by rw[NS,f]
  _=(∏ _:(Fi c)ˣ,d^a)*(∏ b:(Fi c)ˣ,(y - e^b.val.val)):=FI
  _=1:=by rw[I4,GU,MK c,g,AH h m y,q,F8]
lemma _7 {R:Type*} [CommRing R] [ND R] [Mr R]
  {c:E3} (d:c.Prime) {a:R} (e:Fj a c) :
  have :FQ c:=⟨d.ne_zero⟩
  ∏ b:(Fi c)ˣ,(1 - a^b.val.val)=(c:R):=by
 have :FQ c:=⟨d.ne_zero⟩;intro
 simpa using AH d e 1
lemma Cn {a m:E3} (h:a.Coprime m) (c:1<=m) :
  ∃ r:E3,r*a % m=1 % m:=by
 have :FQ m:=⟨by omega⟩
 have b:=(Hf a m).mpr h;refine⟨(b.unit⁻¹:(Fi m)ˣ).1.val,?_⟩;rw[<- Qn,JZ,Hv,Gv];exact b.unit.inv_mul
lemma Ad {F E:Type*} [Field F] [Fo F]
  [Field E] [Fo E] [Tc F E] {r:E3} (t:r.Prime)
  [E8 {r} F E] [Jy Gal(E / F) (EZ E)]
  (h:∀ (g:Gal(E / F)) (x:EZ E),((g•x:EZ E):E)=g (x:E))
  {d:FZ (EZ E)} (j:d.IsPrime) (k:(r:EZ E) ∉ d) :
  d.inertia Gal(E / F)=⊥:=by
 have :FQ r:=⟨t.ne_zero⟩;rw[Subgroup.eq_bot_iff_forall];intro g u;have o:=FK r F E;let f:EZ E:=o.toInteger;have a:Fj (f:E) r:=o;have l:g•f - f∈d:=u f
 have q:((g•f:EZ E):E)^r=1:=by rw[h,<- Fn,a.pow_eq_one,FD]
 obtain⟨b,v,m⟩:=a.eq_pow_of_pow_eq_one q
 have e:g•f=f^b:=Fg (EZ E) E (by rw[Fn];exact m.symm)
 have w:b=1:=by
  by_contra hne
  have z:b≠0:=fun h0=>by
   rw[h0,LX] at e;have y:g (f:E)=1:=(h g f).symm.trans (Fh Hk e);exact a.ne_one t.one_lt (g.injective (y.trans (FD g).symm))
  have s:(b - 1).Coprime r:=
   (t.coprime_iff_not_dvd.mpr (GD (by omega) (by omega))).symm
  have n:Fj (f^(b - 1)) r:=(a.of_map_of_injective (Fg (EZ E) E)).pow_of_coprime _ s
  rw[show g•f - f=f*(f^(b - 1) - 1) by
   rw[e,NS,F8,<- HR,FH (by omega)]] at l
  have i:f ∉ d:=fun h0=>j.ne_top <| (P5 d).mpr <| by
   simpa [show f^r=1 from Fd a.pow_eq_one] using T4 d h0 r t.pos
  obtain⟨c,hc⟩:=n.sub_one_dvd_natCast t.one_lt;exact k (hc ▸ K3 c d ((j.mem_or_mem l).resolve_left i))
 rw[w,JT] at e;have p:g (It r F E)=It r F E:=(h g f).symm.trans (Fh Hk e)
 exact Pt ((o.powerBasis F).algHom_ext (by
  simpa [Wb] using p))
lemma Bi {p q n w:E3} [Fact p.Prime] (oq:Odd q)
  (a5:w.Prime)
  {K:Type*} [Field K] [Fo K] [E8 {p} E1 K] [Gz K]
  (a:Type*) [Field a] [Fo a] [Tc K a] [E8 {w} K a]
  (b:RK (Fe K) a)
  (a3:Ko (Fe K) b)
  (a4:Fl (Fe K) b=q^n)
  (c:FZ (EZ (Fe K))) (s:c.IsPrime) (o:c≠⊥)
  (y:(w:EZ (Fe K)) ∉ c) :
  c.ramificationIdxIn (EZ b)=1:=by
 have :Ko (Fe K) b:=a3;have :FQ p:=⟨(IC:p.Prime).ne_zero⟩;have :FQ w:=⟨a5.ne_zero⟩;have :Ko K a:=HQ {w} K a;have :c.IsPrime:=s;have :c.IsMaximal:=s.isMaximal o;obtain⟨g,j,v⟩:=Gg (S:=EZ b) c;have :g.IsMaximal:=j;have :g.IsPrime:=j.isPrime;have :g.LiesOver c:=v;obtain⟨e,h,m⟩:=Gg (S:=EZ a) g;have :e.IsMaximal:=h;have :e.IsPrime:=h.isPrime;have :e.LiesOver g:=m;have :UQ (EZ (Fe K)) (EZ b) (EZ a):=Iv fun _=>rfl;have f:e.LiesOver c:=Ideal.LiesOver.trans e g c;let d:FZ (EZ K):=e.under (EZ K);have i:e.LiesOver d:=⟨rfl⟩;have l:d.IsPrime:=Ka (EZ K) e
 have z:e≠⊥:=fun h0=>by
  have :(⊥:FZ (EZ a)).LiesOver c:=h0 ▸ f
  exact o ((FO (⊥:FZ (EZ a)) c).mp this ▸
   ME _ (Fg _ _))
 have k:d≠⊥:=fun h0=>by
  have :e.LiesOver (⊥:FZ (EZ K)):=h0 ▸ i;exact z (KX (EZ K) e)
 have :d.IsPrime:=l;have :d.IsMaximal:=l.isMaximal k
 have :d.LiesOver c:=by rw[FO,(FO e c).mp f];ext _;rfl
 have u:(w:EZ a) ∉ e:=fun hmem=>y <| by
  rw[(FO e c).mp f];show algebraMap (EZ (Fe K)) (EZ a) (w:EZ (Fe K))∈e;rwa[FX]
 let :Jy Gal(a / K) (EZ a):=Hg (EZ K) K a (EZ a);have :MQ Gal(a / K) (EZ K) (EZ a):=HG _ _ _ K a;have :Finite (EZ K ⧸ d):=F5 k
 have a2:e.ramificationIdx (EZ K)=1:=by rw[<- HJ d e Gal(a / K),<- Na (G:=Gal(a / K)) d e,Ad a5 (K1 (EZ K)) h.isPrime u];simp
 have :UQ (EZ (Fe K)) (EZ K) (EZ a):=Iv fun _=>rfl;have a8:g.ramificationIdx (EZ (Fe K))*e.ramificationIdx (EZ b)=e.ramificationIdx (EZ (Fe K)):=(M4 g e).symm;have a7:d.ramificationIdx (EZ (Fe K))*e.ramificationIdx (EZ K)=e.ramificationIdx (EZ (Fe K)):=(M4 d e).symm;rw[a2,F8] at a7;have a1:g.ramificationIdx (EZ (Fe K)) ∣ d.ramificationIdx (EZ (Fe K)):=⟨_,(a8.trans a7.symm).symm⟩;let :Jy Gal(K / Fe K) (EZ K):=Hg (EZ (Fe K)) (Fe K) K (EZ K);have :MQ Gal(K / Fe K) (EZ (Fe K)) (EZ K):=HG _ _ _ (Fe K) K;have t:=GK c (EZ K) Gal(K / Fe K);rw[GY (Fe K) K,HD (Fe K) K,HJ c d Gal(K / Fe K)] at t
 have a6:d.ramificationIdx (EZ (Fe K)) ∣ 2:=
  ⟨(c.primesOver (EZ K)).ncard*c.inertiaDegIn (EZ K),by rw[<- t];ring⟩
 let :Jy Gal(b / Fe K) (EZ b):=Hg (EZ (Fe K)) (Fe K) b (EZ b);have :MQ Gal(b / Fe K) (EZ (Fe K)) (EZ b):=HG _ _ _ (Fe K) b;have r:=GK c (EZ b) Gal(b / Fe K);rw[GY (Fe K) b,a4] at r
 have a0:c.ramificationIdxIn (EZ b) ∣ q^n:=
  ⟨(c.primesOver (EZ b)).ncard*c.inertiaDegIn (EZ b),by rw[<- r];ring⟩
 have x:c.ramificationIdxIn (EZ b) ∣ 2:=(HJ c g Gal(b / Fe K)) ▸ a1.trans a6;exact Ng.mp (((oq.coprime_two_right).pow_left n).gcd_eq_one ▸ Wl a0 x)
lemma B3 {p h:E3} [Fact p.Prime] (f:h.Prime) (q:p≠h)
  {K:Type*} [Field K] [Fo K] [E8 {p} E1 K] [Gz K]
  (b:FZ (EZ (Fe K))) (g:b.IsPrime)
  (e:(h:EZ (Fe K))∈b) :
  b.ramificationIdx E2=1:=by
 have r:p.Prime:=IC;have :FQ p:=⟨r.ne_zero⟩;have :FQ h:=⟨f.ne_zero⟩;have :b.IsPrime:=g
 have :b.IsMaximal:=g.isMaximal fun h0 =>
  (Hw.mpr f.ne_zero) (by rwa[h0,UM] at e)
 obtain⟨a,d,j⟩:=Gg (S:=EZ K) b;have :a.IsMaximal:=d;have :a.IsPrime:=d.isPrime;have :a.LiesOver b:=j;let l:FZ E2:=E7 {(h:E2)}
 have k:l.IsPrime:=(Q_ (N5.mpr f.ne_zero)).mpr
  (H0.mp f)
 have i:l.IsMaximal:=k.isMaximal (mt Fy.mp (N5.mpr f.ne_zero));have :l.IsPrime:=k;have :l.IsMaximal:=i;have :Ko E1 K:=HQ {p} E1 K
 have :b.LiesOver l:=by
  rw[FO]
  exact i.eq_of_le (Ka E2 b).ne_top
   (IA.mpr (Gt.mpr (by
    show algebraMap E2 (EZ (Fe K)) (h:E2)∈b;simpa using e)))
 have c:a.LiesOver l:=Ideal.LiesOver.trans a b l;have :a.LiesOver l:=c
 have m:(p:EZ K) ∉ a:=fun hp_in=>by
  have n:(p:E2)∈l:=by
   rw[(FO a l).mp c]
   show algebraMap E2 (EZ K) (p:E2)∈a;simpa using hp_in
  exact q ((J5 f r).mp (KS.mp (Fz.mp n))).symm
 let :Jy Gal(K / E1) (EZ K):=Hg E2 E1 K (EZ K);have :MQ Gal(K / E1) E2 (EZ K):=HG _ _ _ E1 K;have :Finite (E2 ⧸ l):=Finite.of_equiv (Fi h) (Int.quotientSpanNatEquivZMod h).symm
 have o:a.ramificationIdx E2=1:=by rw[<- HJ l a Gal(K / E1),<- Na (G:=Gal(K / E1)) l a,Ad r (K1 E2) d.isPrime m];simp
 exact PN ((M4 b a).symm.trans o)
lemma _o {R:Type*} [CommRing R] [Ho R]
  {P I:FZ R} (d:I≠⊥) (a:P≠⊥) (b:P.IsPrime) (c:P ∣ I) :
  P∈normalizedFactors I:=
 Multiset.mem_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors a d).mp c)
  (by rw[normalizedFactors_irreducible (Jl a b).irreducible];simp)
lemma Bg {R:Type*} [CommRing R] [Ho R]
  {P I J:FZ R} (c:P.IsPrime) (a:P≠⊥) (d:I≠⊥)
  (e:(normalizedFactors I).count P=1) (f:I=P*J):¬ P ∣ J:=fun hdvd=>by
 have b:J≠⊥:=fun h0=>d (by rw[f,h0,PS])
 rw[f,normalizedFactors_mul a b,Oy,
  show (normalizedFactors P).count P=1 by
   rw[normalizedFactors_irreducible (Jl a c).irreducible];simp] at e
 have:=Lu.mpr (_o b a c hdvd);omega
lemma _U {α:Type*} [Tb α] [Mr α]
  (s:Multiset α):s.prod=∏ a∈s.toFinset,a^s.count a:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | @cons a s ih =>
  by_cases ha:a∈s
  ·rw[Vb,ih,S3,Sb (FJ.mpr ha),<- In _ _ (FJ.mpr ha),<- In _ _ (FJ.mpr ha),<- F0,<- HR,R2]
   congr 1;exact Fu rfl fun b hb=>by rw[Rv (Finset.ne_of_mem_erase hb)]
  ·rw[Vb,ih,S3,
    GG (by rwa[FJ]),R2,
    Lc.mpr ha,ML,JT]
   congr 1;exact Fu rfl fun b hb=>by
    rw[Rv fun h=>ha (by rwa[<- h,<- FJ])]
def D1 {R:Type*} [CommRing R] (e:R ≃+*R):FZ R →* FZ R where
 toFun:=Gk e.toRingHom
 map_one':=by rw[Jk];exact RS e.toRingHom
 map_mul':=RT e.toRingHom
lemma BJ {S:Type*} [CommRing S] [Ho S] [Module.Free E2 S]
  (e:S ≃+*S) (I:FZ S) :
  E6 (Gk e.toRingHom I)=E6 I:=by
 rw[K5,K5,Lo,Lo,Jn,Jn];exact L9 (Uu I (Gk e.toRingHom I) e rfl).toEquiv.symm
end Helpers
section Main
set_option maxHeartbeats 3600000 in
lemma B0 {p q n:E3} [Fact p.Prime] (hq:q.Prime) (op:Odd p) (oq:Odd q)
  (mb:q < p) (hn:1<=n)
  {K:Type*} [Field K] [Fo K] [E8 {p} E1 K] [Gz K]
  {z:EZ K} (hz:Fj z p)
  (e:PrimIdem (Fs (Fi q) (Fi p)ˣ))
  (cl:Fs (Fi (q^n)) (Fi p)ˣ)
  (ew:cl*cl=cl)
  (ek:FW (Fi p)ˣ
   (Ic (Gl q (by omega:n≠0)) (Fi q)) cl=e.val)
  (u:(EZ K)ˣ) (en:(EZ (Fe K))ˣ)
  (ep:J_ (algebraMap (EZ (Fe K)) (EZ K)).toMonoidHom en=u)
  (jv:u∈_K (p:=p) z)
  (he_u:∀ θ:Fs E2 (Fi p)ˣ,FW (Fi p)ˣ (FP (Fi q)) θ=e.val ->∃ w:(EZ K)ˣ,_l p θ u=u*w^q)
  {m:E3} (hm_exp:∀ c:G5 (EZ (Fe K)),(c^m)^(q^n)=1)
  (a6:FZ (EZ (Fe K))) (bi:a6≠⊥) (cd:a6.IsPrime)
  (ij:(E6 a6).Prime)
  (hpqn:p*q^n ∣ E6 a6 - 1)
  (hu_not_mod:¬ ∃ b:EZ (Fe K) ⧸ a6,b^q=Fb a6 en.1) :
  let :FQ (q^n):=⟨Gb n hq.ne_zero⟩
  _j p (q^n) K cl
   (FC ⟨a6,Fc bi⟩^m)=1:=by
 classical
 have hp:p.Prime:=IC;have :FQ p:=⟨hp.ne_zero⟩;have :FQ q:=⟨hq.ne_zero⟩;have :FQ (q^n):=⟨Gb n hq.ne_zero⟩;intro;let L:=Fe K;let a4:E3:=E6 a6;have al:a4.Prime:=ij;have :FQ a4:=⟨al.ne_zero⟩;have :Fact a4.Prime:=⟨al⟩;have :FQ (p*a4):=⟨GV hp.ne_zero al.ne_zero⟩;have di:p ∣ a4 - 1:=QP (JD p (q^n)) hpqn;have ct:q^n ∣ a4 - 1:=QP (JH (q^n) p) hpqn
 have e2:p < a4:=by have:=HM (Pg al.one_lt) di;omega
 have b7:p.Coprime a4:=(HW hp al).mpr e2.ne;let o:=Kh a4 K;have :Fo o:={to_charZero:=Ig (algebraMap K o).injective};have cw:=FK p E1 K;have dc:=FK a4 K o;have ec:=cw.map_of_injective (algebraMap K o).injective;let ae:EZ o:=ec.toInteger;let a1:EZ o:=dc.toInteger;have b0:Fj (ae:o) p:=ec;have ag:Fj (a1:o) a4:=dc
 have i0:E8 {p*a4} E1 o:=by
  refine⟨?_,fun x=>?_⟩
  ·intro k hk _;rw[Hj] at hk;subst k
   refine⟨(ae:o)*(a1:o),
    by rw[F9,FE,b0.pow_eq_one,GM,F7,Ft,FE,ag.pow_eq_one,GM],
    fun l hl=>?_⟩
   have ly:(ae:o)^(l*a4)=1:=by
    have h:=Fh (·^a4) hl
    rw[GM,F9,F9,<- FE,<- FE,
     show (a1:o)^(l*a4)=1 by rw[Ft,FE,ag.pow_eq_one,GM],F8] at h
    exact h
   have m5:(a1:o)^(l*p)=1:=by
    have h:=Fh (·^p) hl
    rw[GM,F9,F9,<- FE,<- FE,
     show (ae:o)^(l*p)=1 by rw[Ft,FE,b0.pow_eq_one,GM],F7] at h
    exact h
   exact b7.mul_dvd_of_dvd_of_dvd (b7.dvd_of_dvd_mul_right (b0.dvd_of_pow_eq_one _ ly))
    (b7.symm.dvd_of_dvd_mul_right (ag.dvd_of_pow_eq_one _ m5))
  ·refine IX
    (fun b ⟨k,hk,_,hbk⟩=>by
     rw[Hj] at hk;subst k
     exact MV ⟨p*a4,rfl,GV hp.ne_zero al.ne_zero,
      by rw[Ft,FE,hbk,GM]⟩)
    (fun y=>IX
     (fun b ⟨k,hk,_,hbk⟩=>by
      rw[Hj] at hk;subst k
      exact MV ⟨p*a4,rfl,GV hp.ne_zero al.ne_zero,
       by rw[FE,<- Fn,hbk,FD,GM]⟩)
     (fun r=>by rw[<- FM];exact Ru _ r)
     (fun _ _ _ _ ha hb=>by rw[IT];exact Ow _ ha hb)
     (fun _ _ _ _ ha hb=>by rw[Ff];exact Ox _ ha hb)
     (JL (S:={p}) (A:=E1) y))
    (fun _ _ _ _ ha hb=>Ow _ ha hb)
    (fun _ _ _ _ ha hb=>Ox _ ha hb)
    (JL (S:={a4}) (A:=K) x)
 have:=Iv (R:=E1) (S:=L) (A:=o) (fun r=>by
  rw[FM L K o,<- FM E1 L K,<- FM E1 K o])
 have fx:Fl E1 o=(p - 1)*(a4 - 1):=by rw[Jv (n:=p*a4) o (G7 (W3 hp.pos al.pos)),WO b7,I5 hp,I5 al]
 have eg:Fl E1 K=p - 1:=by rw[Jv (n:=p) K (G7 hp.pos),I5 hp]
 have fd:Fl K o=a4 - 1:=
  Jp (by have:=hp.two_le;omega:0 < p - 1)
   (by rw[<- eg,Iu E1 K o,fx,eg])
 have da:Fl L o=2*(a4 - 1):=by rw[<- Iu L K o,HD L K,fd]
 have :Ko E1 o:=HQ {p*a4} E1 o;have :Ko L o:=PO E1 L o;let ck:Gal(o / E1) ≃* (Fi (p*a4))ˣ:=Vk o (G7 (W3 hp.pos al.pos));let a9:Gal(o / E1) ≃* (Fi p)ˣ × (Fi a4)ˣ:=ck.trans ((Xi (TD b7).toMulEquiv).trans MulEquiv.prodUnits)
 have aw (σ:Gal(o / E1)) : σ (ae:o)=(ae:o)^(a9 σ).1.val.val /\
   σ (a1:o)=(a1:o)^(a9 σ).2.val.val:=by
  have eb (w:o) (hw:w^(p*a4)=1):σ w=w^(ck σ).val.val:=by have lb:=FK (p*a4) E1 o;obtain⟨k,_,rfl⟩:=lb.eq_pow_of_pow_eq_one hw;rw[Fn,<- FE,Ft k,FE];exact Fh (·^k) (lb.autToPow_spec E1 σ).symm
  have fj {d:E3} {w:o} (hw:w^d=1) (k:E3):w^k=w^(k % d):=by conv_lhs=>rw[<- JE k d,G0,FE,hw,GM,F7]
  have i2:=Fh (TD b7) (Gv (ck σ).val);rw[FX] at i2;refine⟨?_,?_⟩
  ·rw[eb _ (by rw[FE,b0.pow_eq_one,GM]),fj b0.pow_eq_one,<- JO,<- Prod.fst_natCast (α:=Fi p) (β:=Fi a4),Fh YN i2];rfl
  ·rw[eb _ (by rw[Ft,FE,ag.pow_eq_one,GM]),fj ag.pow_eq_one,<- JO,<- Prod.snd_natCast (α:=Fi p) (β:=Fi a4),Fh Xa i2];rfl
 have cx (σ:Gal(o / E1)) (x:K) : σ (algebraMap K o x)=algebraMap K o ((E_ p K).symm (a9 σ).1 x):=
  AlgHom.congr_fun ((cw.powerBasis E1).algHom_ext
   (f:=σ.toAlgHom.comp (Ph E1 K o))
   (g:=(Ph E1 K o).comp ((E_ p K).symm (a9 σ).1).toAlgHom) (by
    change σ (ae:o)=algebraMap K o ((E_ p K).symm (a9 σ).1 (It p E1 K));have co:=cw.autToPow_spec E1 ((E_ p K).symm (a9 σ).1)
    rw[show cw.autToPow E1 ((E_ p K).symm (a9 σ).1)=(a9 σ).1 from
     Gf (E_ p K) _] at co
    rw[(aw σ).1,<- co,Fn];rfl)) x
 have ao:(1:(Fi p)ˣ)≠-1:=fun h=>by
  have h2:(2:Fi p)=0:=by have:=Fh L8 h;push_cast at this;linear_combination this
  have:=HM (by decide) ((Gi 2 p).mp h2)
  have:=hp.two_le;obtain⟨k,hk⟩:=op;omega
 have kt:(-1:(Fi p)ˣ).val.val=p - 1:=by
  change(-1:Fi p).val=p - 1
  rw[show (-1:Fi p)=((p - 1:E3):Fi p) by
   rw[Ms hp.pos,Hv,I7,Rf],Lf (by omega)]
 have f9:(E_ p K).symm (-1)=(Ge K).restrictScalars E1:=_m (K:=K) op
 have c9 (σ:Gal(o / E1)) : (∀ x:L,σ (algebraMap L o x)=algebraMap L o x)↔
   ((a9 σ).1=1\/(a9 σ).1=-1):=by
  have k7 (τ:Gal(o / E1)) (h:(a9 τ).1=1\/(a9 τ).1=-1) (x:L) :
    τ (algebraMap L o x)=algebraMap L o x:=by
   rw[FM L K o,cx];congr 1
   rcases h with h1 | hm
   ·rw[h1,FD,IK]
   ·rw[hm,f9];exact LI K x
  refine⟨fun gd=>?_,k7 σ⟩;let S1:HK Gal(o / E1):=FN.filter fun τ=>(a9 τ).1=1\/(a9 τ).1=-1;let S2:HK Gal(o / E1):=FN.filter fun τ=>∀ x:L,τ (algebraMap L o x)=algebraMap L o x
  have iu:S1 ⊆ S2:=fun τ jd =>
   F1.mpr ⟨Fx _,k7 τ (F1.mp jd).2⟩
  have kx:S1.card=2*(a4 - 1):=by
   rw[Finset.card_bij (t:=({1,-1}:HK (Fi p)ˣ) ×ˢ FN) (fun τ _=>a9 τ)
    (fun τ jd=>IL.mpr ⟨by simp[(F1.mp jd).2],Fx _⟩)
    (fun _ _ _ _ h=>a9.injective h)
    (fun ab hab=>⟨a9.symm ab,F1.mpr ⟨Fx _,by simpa using (IL.mp hab).1⟩,a9.apply_symm_apply ab⟩),
    Finset.card_product,Mf ao,GU,MK a4]
  have kw:S2.card=2*(a4 - 1):=by
   let la:Gal(o / L) ≃ S2:=
    {toFun:=fun τ=>⟨τ.restrictScalars E1,F1.mpr ⟨Fx _,τ.commutes⟩⟩
     invFun:=fun ⟨τ,jd⟩=>{toRingEquiv:=τ.toRingEquiv,commutes':=(F1.mp jd).2}
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
   rw[<- PC,<- Fk,<- L9 la,(GY L o).trans da]
  have e1:σ∈S1:=(Mh iu (by omega)) ▸ F1.mpr ⟨Fx _,gd⟩
  exact(F1.mp e1).2
 let dp (a:(Fi p)ˣ) (ha:a=1\/a=-1) (b:(Fi a4)ˣ):Gal(o / L):=
  {toRingEquiv:=(a9.symm (a,b)).toRingEquiv
   commutes':=(c9 (a9.symm (a,b))).mpr (by simpa using ha)}
 have bs (a ha b):(dp a ha b).restrictScalars E1=a9.symm (a,b):=by ext _;rfl
 obtain⟨a3,c6⟩:=NZ (α:=(Fi a4)ˣ)
 have b2:IB a3=a4 - 1:=by rw[NX c6,Fk,MK a4]
 have br (b:(Fi a4)ˣ):∃ k < a4 - 1,a3^k=b:=by
  obtain⟨j,rfl⟩:=KA.mp (c6 b);have ji:(0:E2) < ((a4 - 1:E3):E2):=HI.mpr (Pg al.one_lt)
  refine⟨(j % ((a4 - 1:E3):E2)).toNat,by have:=Ra j ji;have:=MH j ji.ne';omega,?_⟩
  have kg:a3^(((a4 - 1:E3):E2)*(j / ((a4 - 1:E3):E2)))=1:=by rw[Mn,GZ,<- b2,JM,Y2]
  rw[<- GZ,K6 (MH j ji.ne')]
  conv_rhs=>rw[<- LB j ((a4 - 1:E3):E2),Rn,kg,F7]
 let M:E3:=(a4 - 1) / q^n;have cs:q^n*M=a4 - 1:=L7 ct;have k3:0 < M:=Wn (HM (Pg al.one_lt) ct) (Jm hq.pos n);let ay:JS (Fi a4)ˣ:=(YI (q^n)).range
 have bl (k:E3):a3^k∈ay↔q^n ∣ k:=by
  refine⟨fun ⟨x,hx⟩=>?_,fun ⟨r,hr⟩=>⟨a3^r,by change(a3^r)^(q^n)=_;rw[<- FE,Ft,hr]⟩⟩
  obtain⟨j,rfl⟩:=KA.mp (c6 x)
  have h1:a3^(((q^n:E3):E2)*j - (k:E2))=1:=by rw[Y4,Ft ((q^n:E3):E2) j,Mn,GZ,GZ];change(a3^j)^(q^n) / a3^k=1;rw[show (a3^j)^(q^n)=a3^k from hx,div_self']
  have l8:((q^n:E3):E2) ∣ (q^n:E2)*j - (k:E2):=QP (KS.mpr ct) (b2 ▸ orderOf_dvd_iff_zpow_eq_one.mpr h1)
  exact KS.mp (by simpa using RH (JD ((q^n:E3):E2) j) l8)
 have d7 {c3 bq:E3} (h1:c3 < q^n) (h2:bq < q^n)
   (hc:a3^c3*(a3^bq)⁻¹∈ay):c3=bq:=by
  have f4:∀ a b,a < q^n->b<=a->a3^a*(a3^b)⁻¹∈ay->a=b:=fun a b ha hba h=>by
   have iu:a3^(a - b)∈ay:=by rwa[eq_mul_inv_of_mul_eq (show a3^(a - b)*a3^b=a3^a by rw[<- G0,FH hba])]
   have hd:=(bl (a - b)).mp iu
   by_contra k4;have:=HM (by omega) hd;omega
  rcases le_total bq c3 with h | h
  ·exact f4 c3 bq h1 h hc
  ·exact(f4 bq c3 h2 h (by simpa [Ug] using ay.inv_mem hc)).symm
 have cy:Fa ay=M:=by
  rw[<- Kq M]
  exact(Fintype.card_of_bijective
   (f:=fun i:Fin M=>(⟨a3^(q^n*i.1),(bl _).mpr (JD _ _)⟩:ay))
   ⟨fun i j hij=>Un (Jp (Jm hq.pos n)
     (AI (by rw[b2,<- cs];exact J2 i.2 (Jm hq.pos n))
             (by rw[b2,<- cs];exact J2 j.2 (Jm hq.pos n)) (Fh Hk hij))),
   fun ⟨x,hx⟩=>by
    obtain⟨k,m6,rfl⟩:=br x;obtain⟨r,rfl⟩:=(bl k).mp hx
    exact⟨⟨r,by by_contra hge;push Not at hge;have:=cs ▸ Ga (q^n) hge;omega⟩,rfl⟩⟩).symm
 let cn:JS Gal(o / L):=
  {carrier:={σ | (a9 (σ.restrictScalars E1)).2∈ay}
   mul_mem':=fun {a b} ha hb=>by
    show (a9 ((a*b).restrictScalars E1)).2∈ay
    rw[show (a*b).restrictScalars E1=a.restrictScalars E1*b.restrictScalars E1 from by ext _;rfl,Ff]
    exact ay.mul_mem ha hb
   one_mem':=by
    show (a9 ((1:Gal(o / L)).restrictScalars E1)).2∈ay
    rw[show (1:Gal(o / L)).restrictScalars E1=1 from by ext _;rfl,FD];exact ay.one_mem
   inv_mem':=fun {a} ha=>by
    show (a9 (a⁻¹.restrictScalars E1)).2∈ay
    rw[show a⁻¹.restrictScalars E1=(a.restrictScalars E1)⁻¹ from by ext _;rfl,W8]
    exact ay.inv_mem ha}
 have kb:cn.Normal:=⟨fun a ha g=>by
  have fs:g*a=a*g:=SW fun x=>Fh (fun f:Gal(o / E1)=>f x)
   (a9.injective (show a9 (g.restrictScalars E1*a.restrictScalars E1)=
    a9 (a.restrictScalars E1*g.restrictScalars E1) by rw[Ff,Ff,Ft]))
  rw[fs,L0];exact ha⟩
 let a0:RK L o:=KY cn;have:=Iv (R:=L) (S:=a0) (A:=o) (fun _=>rfl);have :Fo a0:={to_charZero:=Ig (algebraMap L a0).injective};have :Ko L a0:=KK cn
 let jm:cn ≃ ({1,-1}:HK (Fi p)ˣ) × ay:=
  {toFun:=fun ⟨σ,h7⟩ =>
    (⟨(a9 (σ.restrictScalars E1)).1,by simpa using (c9 (σ.restrictScalars E1)).mp σ.commutes⟩,
    ⟨(a9 (σ.restrictScalars E1)).2,h7⟩)
   invFun:=fun ⟨⟨a,ha⟩,⟨b,hb⟩⟩ =>
    let g7:a=1\/a=-1:=by simpa using ha
    ⟨dp a g7 b,by
     show (a9 ((dp a g7 b).restrictScalars E1)).2∈ay
     rw[bs a g7 b];simpa using hb⟩
   left_inv:=fun ⟨σ,_⟩=>Fd <| SW fun x =>
    Fh (fun f:Gal(o / E1)=>f x) (by
     show a9.symm ((a9 (σ.restrictScalars E1)).1,(a9 (σ.restrictScalars E1)).2)=σ.restrictScalars E1
     rw[Prod.mk.eta,a9.symm_apply_apply])
   right_inv:=fun ⟨⟨a,_⟩,⟨b,_⟩⟩=>by apply O0 <;> apply Fd <;> simp[bs]}
 have hf:Fa cn=2*M:=by rw[G9 jm,Pf,PC,Mf ao,cy]
 have cv:Fl L a0=q^n:=by
  have :UQ L a0 o:=Iv fun _=>rfl;have i9:=Iu L a0 o;rw[Su cn,Fk,hf,da,<- cs] at i9
  exact Ls (by omega:0 < 2*M) (by linarith)
 let b5:Gal(o / E1):=a9.symm (1,a3);let fq:Gal(o / L):=dp 1 (Nb rfl) a3
 have f7 (ψ:Gal(o / E1)) (x:a0):ψ (x:o)∈a0:=fun ⟨σ,h7⟩=>by
  have fs:σ.restrictScalars E1*ψ=ψ*σ.restrictScalars E1:=a9.injective (by rw[Ff,Ff,Ft])
  change(σ.restrictScalars E1*ψ) (x:o)=ψ (x:o);rw[fs,Ij,show σ.restrictScalars E1 (x:o)=(x:o) from x.2 ⟨σ,h7⟩]
 let τ:Gal(a0 / L):=
  {toFun:=fun x=>⟨b5 (x:o),f7 b5 x⟩
   invFun:=fun x=>⟨b5⁻¹ (x:o),f7 b5⁻¹ x⟩
   left_inv:=fun x=>Fd (by simp),right_inv:=fun x=>Fd (by simp)
   map_mul':=fun _ _=>Fd (Ff b5 _ _),map_add':=fun _ _=>Fd (IT b5 _ _)
   commutes':=fun x=>Fd (fq.commutes x)}
 have bd (k:E3) (x:a0):((τ^k) x:o)=(b5^k) (x:o):=by
  induction k with
  | zero=>simp
  | succ k ih=>rw[HR,HR,Ij,Ij];exact Fh b5 ih
 have cf (k:E3):(fq^k).restrictScalars E1=b5^k:=by
  induction k with
  | zero=>ext _;rfl
  | succ k ih=>rw[Gu,Gu,<- ih];rfl
 have fa:IB τ=q^n:=by
  have ea (k:E3):τ^k=1↔q^n ∣ k:=by
   refine⟨fun h1=>?_,fun hdvd=>?_⟩
   ·have bx:fq^k∈cn:=by
     rw[<- SI cn]
     exact fun x=>by
      have:=Fh (fun f:Gal(a0 / L)=>(f x:o)) h1;rwa[bd,IK,<- cf k] at this
    change(a9 ((fq^k).restrictScalars E1)).2∈ay at bx;rw[cf k,Fn] at bx;simp[b5] at bx;exact(bl k).mp bx
   ·have bx:fq^k∈cn:=by
     show (a9 ((fq^k).restrictScalars E1)).2∈ay;rw[cf k,Fn];simp[b5,(bl k).mpr hdvd]
    ext x;change((τ^k) x:o)=(x:o);rw[bd,<- cf k];exact x.2 ⟨fq^k,bx⟩
  exact orderOf_eq_of_pow_and_pow_div_prime (Jm hq.pos n) ((ea _).mpr Zr) fun r hr hrdvd hdiv1=>by
   have:=(J5 hr hq).mp (hr.dvd_of_dvd_pow hrdvd);subst r;have:=HM (Wn (HM (Jm hq.pos n) hrdvd) hq.pos) ((ea _).mp hdiv1);have:=WH (Jm hq.pos n) hq.one_lt;omega
 let bn (g:(Fi p)ˣ):Gal(o / E1):=a9.symm (g,1)
 have cz (a b:(Fi a4)ˣ):(a.val.val*b.val.val) % a4=(a*b).val.val:=by rw[<- JO,show ((a.val.val*b.val.val:E3):Fi a4)=(a*b).val by push_cast;simp]
 have c2 (aa:FZ (EZ o)) (d1:aa.IsPrime) (b4:(a4:EZ o)∈aa) :
   1 - a1∈aa:=by
  have e1:∏ b:(Fi a4)ˣ,(1 - a1^b.val.val)∈aa:=(_7 al (ag.of_map_of_injective (Fg (EZ o) o))).symm ▸ b4;obtain⟨b,_,js⟩:=d1.prod_mem_iff.mp e1;obtain⟨r,hr⟩:=Cn (LF b) al.pos
  have iz:(a1^b.val.val)^r=a1:=by rw[<- FE,Ft b.val.val r,<- JE (r*b.val.val) a4,G0,FE,show a1^a4=1 from Fd ag.pow_eq_one,GM,F7,hr,Hx al.one_lt,JT]
  obtain⟨c,hc⟩:=(show 1 - a1^b.val.val ∣ 1 - a1 by
   conv_rhs=>rw[<- iz]
   simpa [GM] using Kc 1 (a1^b.val.val) r)
  exact hc ▸ K3 c aa js
 have gl:Fj (z:K) p:=hz.map_of_injective (Fg (EZ K) K)
 have fi:Ge K (z:K)=(z:K)^(p - 1):=by
  have iv:=F3 p K ((Ge K).restrictScalars E1) hz.pow_eq_one
  rw[show E_ p K ((Ge K).restrictScalars E1)=-1 by rw[<- f9,Gf],kt] at iv
  exact(Fh (algebraMap (EZ K) K) iv).trans (Fn _ _ _)
 obtain⟨cm,_,du⟩:=cw.eq_pow_of_pow_eq_one gl.pow_eq_one
 have ib:¬ p ∣ cm:=fun ⟨k,hk⟩ =>
  gl.ne_one hp.one_lt (by rw[<- du,hk,FE,cw.pow_eq_one,GM])
 have fb:algebraMap (EZ K) (EZ o) z=ae^cm:=
  Fg (EZ o) o (by
   rw[Fn];change algebraMap K o (z:K)=(ae:o)^cm;rw[<- du,Fn];rfl)
 have er:algebraMap (EZ K) (EZ o) (E9 K z)=ae^(cm*(p - 1)):=
  Fg (EZ o) o (by
   rw[Fn];change algebraMap K o (Ge K (z:K))=(ae:o)^(cm*(p - 1))
   rw[fi,Fn,<- du,Fn,<- FE];rfl)
 have dr (α:(EZ a0)ˣ) (h:∏ i∈Fm (q^n),(τ^i) (α.1:a0)=1) :
   ∏ i∈Fm (q^n),(τ^i) ((α⁻¹).1:a0)=1:=by
  have i9:(∏ i∈Fm (q^n),(τ^i) (α.1:a0))*
    (∏ i∈Fm (q^n),(τ^i) ((α⁻¹).1:a0))=1:=by
   rw[<- FI]
   exact Mt fun i _=>by
    rw[<- Ff,show (α.1:a0)*((α⁻¹).1:a0)=1 by
     rw[<- Ff,XZ,FD],FD]
  rwa[h,F7] at i9
 have ju:∀ v:(EZ K)ˣ,v∈_K (p:=p) z ->
   ∃ α:(EZ a0)ˣ,(∏ i∈Fm (q^n),(τ^i) (α.1:a0)=1) /\
    (∀ aa:FZ (EZ o),aa.IsPrime->(a4:EZ o)∈aa ->Fb aa (algebraMap (EZ a0) (EZ o) α.1)=
     Fb aa (algebraMap (EZ K) (EZ o) (v*Gs K v).1)^M):=by
  intro v hv
  induction hv using Q2 with
  | one=>exact⟨1,by simp,fun _ _ _=>by simp⟩
  | mul x y _ _ ihx ihy =>
   obtain⟨h8,kr,kf⟩:=ihx;obtain⟨m3,lp,m8⟩:=ihy
   refine⟨h8*m3,by simp only [GB,Ff,FI,kr,lp,F8],fun aa bg bm=>?_⟩
   rw[GB,Ff,Ff,kf aa bg bm,m8 aa bg bm,<- F9,<- Ff,<- Ff];congr 3;simp only [Ff,GB];ring
  | inv x _ ihx =>
   obtain⟨h8,kr,kf⟩:=ihx;refine⟨h8⁻¹,dr h8 kr,fun aa bg bm=>?_⟩
   have f5:Fb aa (algebraMap (EZ a0) (EZ o) (h8⁻¹).1)*
     Fb aa (algebraMap (EZ a0) (EZ o) h8.1)=1:=by
    rw[<- Ff,<- Ff,UN,FD,FD]
   have gh:Fb aa (algebraMap (EZ K) (EZ o) (x⁻¹*Gs K x⁻¹).1)^M*
     Fb aa (algebraMap (EZ K) (EZ o) (x*Gs K x).1)^M=1:=by
    rw[<- F9,<- Ff,<- Ff,show (x⁻¹*Gs K x⁻¹).1*(x*Gs K x).1=1 by
     rw[<- GB,W8,Mk,Ly,Ly,F7,JV],
     FD,FD,GM]
   rw[kf aa bg bm] at f5;exact(isUnit_iff_exists_inv'.mpr ⟨_,gh⟩).mul_right_cancel (f5.trans gh.symm)
  | mem x hx =>
   rcases hx with rfl | hxz | ⟨a,ha_ndvd,hxa⟩
   ·refine⟨1,by simp,fun _ _ _=>?_⟩
    rw[show ((-1:(EZ K)ˣ)*Gs K (-1)).1=1 by
     rw[show Gs K (-1)=-1 from Hr (by
      change E9 K (-1:EZ K)=-1;simp)];simp]
    simp
   ·refine⟨1,by simp,fun _ _ _=>?_⟩
    have h1:(x*Gs K x).1=1:=
     Fg (EZ K) K (by
      rw[GB,Ff,FD];change(x.1:K)*Ge K (x.1:K)=1
      rw[hxz,fi,<- HR,FH hp.pos,gl.pow_eq_one])
    rw[h1];simp
   ·have ia (d:E3) (hd:¬ p ∣ d) :
      ∃ l7:(EZ a0)ˣ,(∏ i∈Fm (q^n),(τ^i) (l7.1:a0)=1) /\
       (∀ aa:FZ (EZ o),aa.IsPrime->(a4:EZ o)∈aa ->Fb aa (algebraMap (EZ a0) (EZ o) l7.1)=
        Fb aa (algebraMap (EZ K) (EZ o)
         ((1 - z^d)*E9 K (1 - z^d)))^M):=by
     have ef:¬ p ∣ cm*d:=fun hdvd=>(hp.dvd_mul.mp hdvd).elim ib hd;let η:EZ o:=1 - ae^(cm*d)*a1;let e7:EZ o:=∏ σ:cn,E5 (σ.1.restrictScalars E1) η
     have fy:(e7:o)∈a0:=fun σ=>by
      show σ.1 (e7:o)=(e7:o);simp only [e7,G4];exact Ii (Kz σ) _ _ fun _=>rfl
     let f0:EZ a0:=⟨⟨(e7:o),fy⟩,(LH (algebraMap a0 o).injective).mp e7.2⟩
     have dn:∏ i∈Fm (q^n),(τ^i) (f0:a0)=1:=by
      apply(algebraMap a0 o).injective;rw[G4,FD]
      have g5 (i:E3):algebraMap a0 o ((τ^i) (f0:a0))=
        ∏ σ:cn,((b5^i*σ.1.restrictScalars E1) (η:o)):=by
       change((τ^i) f0.1:o)=_;rw[bd];change(b5^i) (e7:o)=_;simp only [e7,G4];rfl
      simp_rw[g5,<- T5]
      have gq:(∏ p'∈Fm (q^n) ×ˢ (FN:HK cn),(b5^p'.1*p'.2.1.restrictScalars E1) (η:o))=∏ ab∈(({1,-1}:HK (Fi p)ˣ) ×ˢ (FN:HK (Fi a4)ˣ)),(1 - (ae:o)^(cm*d*ab.1.val.val)*(a1:o)^ab.2.val.val):=
       Tr (fun (p':E3 × cn) _=>a9 (b5^p'.1*p'.2.1.restrictScalars E1))
        (fun ⟨_,⟨σ,_⟩⟩ _=>IL.mpr ⟨by
         rw[Ff,Fn];simp[b5,(c9 (σ.restrictScalars E1)).mp σ.commutes],Fx _⟩)
        (fun ⟨c3,⟨ki,k0⟩⟩ fr ⟨bq,⟨kk,k2⟩⟩ fu heq=>by
         have h2:=Fh Xa heq;simp only [Ff,Fn,YA,YB,b5,Gf] at h2
         have eo:a3^c3*(a3^bq)⁻¹∈ay:=by
          rw[show a3^c3*(a3^bq)⁻¹=(a9 (kk.restrictScalars E1)).2*((a9 (ki.restrictScalars E1)).2)⁻¹ by
           rw[TJ,NB,h2,Ft (a3^bq),L0]]
          exact ay.mul_mem k2 (ay.inv_mem k0)
         have g2:=d7 (Hm.mp (IL.mp fr).1)
          (Hm.mp (IL.mp fu).1) eo
         subst g2
         exact O0 rfl (Fd (SW fun y =>
          Fh (fun f:Gal(o / E1)=>f y) (Qr (a9.injective heq)))))
        (fun ⟨a',b'⟩ hab=>by
         obtain⟨k,_,rfl⟩:=br b';let i:=k % q^n
         have hh:a3^(k - i)∈ay:=
          (bl (k - i)).mpr ⟨k / q^n,by have:=JE k (q^n);omega⟩
         have g7:a'=1\/a'=-1:=by simpa using (IL.mp hab).1
         let kp:=dp a' g7 (a3^(k - i))
         refine⟨⟨i,⟨kp,by show (a9 (kp.restrictScalars E1)).2∈ay;rw[bs a' g7];simpa using hh⟩⟩,IL.mpr ⟨Hm.mpr (PG k (Jm hq.pos n)),Fx _⟩,?_⟩
         simp only [Ff,Fn,kp,bs a' g7];apply O0
         ·simp[b5]
         ·simp only [YA,YB,b5,Gf]
          rw[<- G0,K7 (Zf k (q^n))])
        (fun _ _=>by
         dsimp only [η];simp only [Gj,FD,Ff,Fn]
         rw[(aw _).1,(aw _).2,<- FE,Ft _ (cm*d),Ff,Fn])
      rw[gq,Finset.prod_product,NN ao];simp only [JV,VD,F8,kt]
      rw[_2 hp al di ef b0 ag,
       _2 hp al di (fun hdvd=>(hp.dvd_mul.mp hdvd).elim ef fun h=>by
        have:=hp.two_le;exact GD (by omega) (by omega) h) b0 ag,F8]
     have dw:Nw f0:=by
      have h1:∏ i∈Fm (q^n),E5 (τ^i) f0=1:=
       Fg (EZ a0) a0 (by rw[G4,FD];exact dn)
      rw[<- FH (Jm hq.pos n),ON] at h1
      exact isUnit_iff_exists_inv'.mpr ⟨_,by
       rwa[show E5 (τ^0) f0=f0 from Fd (by change(τ^0) f0.1=f0.1;simp)] at h1⟩
     refine⟨dw.unit,dn,fun aa d1 b4=>?_⟩;have c1:Fb aa a1=1:=(KR.mpr (c2 aa d1 b4)).symm;rw[show algebraMap (EZ a0) (EZ o) dw.unit.1=e7 from Fd rfl];dsimp only [e7];rw[G4]
     have g6 (σ:cn):Fb aa (E5 (σ.1.restrictScalars E1) η)=
       Fb aa (1 - ae^(cm*d*(jm σ).1.1.val.val)):=by
      have ll:E5 (σ.1.restrictScalars E1) η=1 - ae^(cm*d*(jm σ).1.1.val.val)*a1^(a9 (σ.1.restrictScalars E1)).2.val.val:=
       Fg (EZ o) o (by
        change(σ.1.restrictScalars E1) (1 - (ae:o)^(cm*d)*(a1:o))=_;rw[Gj,FD,Ff,Fn,(aw _).1,(aw _).2,<- FE,Ft _ (cm*d)]
        push_cast;rfl)
      simp only [ll,Gj,FD,Ff,Fn,c1,GM,F8]
     simp_rw[g6]
     rw[Ii jm _ (fun ab:({1,-1}:HK (Fi p)ˣ) × ay =>
       Fb aa (1 - ae^(cm*d*ab.1.1.val.val))) (fun _=>rfl),
      Fintype.prod_prod_type]
     simp_rw[I4,GU,cy]
     rw[LL ({1,-1}:HK (Fi p)ˣ)
       (fun a=>Fb aa (1 - ae^(cm*d*a.val.val))^M),
      NN ao,JV,VD,F8,kt,<- F9,<- Ff]
     congr 2;rw[Ff,Gj,FD,Fn,fb,<- FE,Gj,FD,Fn,Gj,FD,Fn,er,<- FE];congr 1;congr 1;ring
    obtain⟨l1,lr,lz⟩:=ia a ha_ndvd;obtain⟨i1,ln,lw⟩:=ia 1 (fun h=>hp.ne_one (Ng.mp h))
    refine⟨l1*i1⁻¹,by simp only [GB,Ff,FI,lr,dr i1 ln,F8],fun aa bg bm=>?_⟩
    have lf:(x*Gs K x).1*((1 - z)*E9 K (1 - z))=
      (1 - z^a)*E9 K (1 - z^a):=by
     have gu:(Gs K x).1*E9 K (1 - z)=
       E9 K (1 - z^a):=by
      change E9 K x.1*_=_;rw[<- Ff,hxa]
     rw[GB];linear_combination (E9 K (1 - z))*(Gs K x).1*hxa+(1 - z^a)*gu
    have jt:Fb aa (algebraMap (EZ K) (EZ o) (x*Gs K x).1)^M*Fb aa (algebraMap (EZ a0) (EZ o) i1.1)=
      Fb aa (algebraMap (EZ a0) (EZ o) l1.1):=by
     rw[lw aa bg bm,lz aa bg bm,<- F9,<- Ff,<- Ff,JT,lf]
    rw[GB,Ff,Ff,<- jt,F0,
     show Fb aa (algebraMap (EZ a0) (EZ o) i1.1)*
      Fb aa (algebraMap (EZ a0) (EZ o) (i1⁻¹).1)=1 by
      rw[<- Ff,<- Ff,XZ,FD,FD],F8]
 obtain⟨bp,hj,fk⟩:=ju u jv
 have gp (aa:FZ (EZ o)) (bg:aa.IsPrime) (bm:(a4:EZ o)∈aa) : Fb aa (algebraMap (EZ a0) (EZ o) bp.1)=
   Fb aa (algebraMap (EZ L) (EZ o) en.1)^(2*M):=by
  rw[fk aa bg bm,show (u*Gs K u).1=algebraMap (EZ L) (EZ K) (en.1^2) by
   rw[(Je K u).mpr ⟨en,ep⟩,GB,<- sq,Fn,<- ep];rfl,
   <- FM (EZ L) (EZ K) (EZ o),Fn,Fn,<- FE]
 have bv (k:E3):(a1:o)^k=(a1:o)^(k % a4):=by conv_lhs=>rw[<- JE k a4,G0,FE,ag.pow_eq_one,GM,F7]
 let c5:EZ o:=∏ h:ay,(1 - a1^h.1.val.val)
 have fg:(c5:o)∈a0:=fun σ=>by
  show σ.1 (c5:o)=(c5:o);simp only [c5,G4];let fo:ay:=⟨(a9 (σ.1.restrictScalars E1)).2,σ.2⟩;refine Ii (Kz fo) _ _ fun h=>?_;change(σ.1.restrictScalars E1) (1 - (a1:o)^h.1.val.val)=1 - (a1:o)^(fo.1*h.1).val.val;rw[Gj,FD,Fn,(aw _).2,<- FE,bv,cz]
 let a7:EZ a0:=⟨⟨(c5:o),fg⟩,(LH (algebraMap a0 o).injective).mp c5.2⟩;let b9:EZ o:=∏ h:ay,(∑ j∈Fm a3.val.val,(a1^h.1.val.val)^j)
 have ev:(b9:o)∈a0:=fun σ=>by
  show σ.1 (b9:o)=(b9:o);simp only [b9,G4];let fo:ay:=⟨(a9 (σ.1.restrictScalars E1)).2,σ.2⟩;refine Ii (Kz fo) _ _ fun h=>?_;simp only [JI];refine FU rfl fun j _=>?_;change(σ.1.restrictScalars E1) (((a1:o)^h.1.val.val)^j)=((a1:o)^(fo.1*h.1).val.val)^j;rw[Fn];congr 1;rw[Fn,(aw _).2,<- FE,bv,cz]
 let b6:EZ a0:=⟨⟨(b9:o),ev⟩,(LH (algebraMap a0 o).injective).mp b9.2⟩;have gz:algebraMap (EZ a0) (EZ o) b6=b9:=Fd rfl
 have ey:E5 τ a7=b6*a7:=
  Fg (EZ a0) a0 <| (algebraMap a0 o).injective <| by
   change b5 (c5:o)=(b9:o)*(c5:o);simp only [c5,b9,G4,<- FI];refine Fu rfl fun h _=>?_;simp only [Gj,FD,Fn,JI]
   rw[(aw b5).2,<- FE,show (a9 b5).2=a3 by simp[b5],Ft a3.val.val,FE,geom_sum_mul_neg]
 have d2:∏ i∈Fm (q^n),E5 (τ^i) a7=(a4:EZ a0):=by
  apply Fg (EZ a0) a0;apply(algebraMap a0 o).injective;rw[G4,G4,FX,FX]
  have g5 (i:E3):algebraMap a0 o (algebraMap (EZ a0) a0 (E5 (τ^i) a7))=
    ∏ h:ay,(1 - (a1:o)^(a3^i*h.1).val.val):=by
   change((τ^i) a7.1:o)=_;rw[bd];change(b5^i) (c5:o)=_;simp only [c5,G4];refine Fu rfl fun h _=>?_;change(b5^i) (1 - (a1:o)^h.1.val.val)=_
   rw[Gj,FD,Fn,(aw (b5^i)).2,<- FE,
    show (a9 (b5^i)).2=a3^i by rw[Fn];simp[b5],bv,cz]
  rw[Fu rfl fun i _=>g5 i,<- T5,<- _7 al ag]
  refine Tr (fun (p':E3 × ay) _=>a3^p'.1*p'.2.1) (fun _ _=>Fx _)
   (fun ⟨c3,h₁⟩ fr ⟨bq,h₂⟩ fu heq=>by
    have eo:a3^c3*(a3^bq)⁻¹∈ay:=by
     rw[show a3^c3*(a3^bq)⁻¹=h₂.1*h₁.1⁻¹ by
      rw[TJ,NB,heq,Ft (a3^bq),L0]]
     exact ay.mul_mem h₂.2 (ay.inv_mem h₁.2)
    have g2:=d7 (Hm.mp (IL.mp fr).1)
     (Hm.mp (IL.mp fu).1) eo
    subst g2;exact O0 rfl (Fd (Qr heq)))
   (fun b _=>by
    obtain⟨k,_,rfl⟩:=br b;let i:=k % q^n
    exact⟨⟨i,⟨a3^(k - i),(bl (k - i)).mpr ⟨k / q^n,by have:=JE k (q^n);omega⟩⟩⟩,IL.mpr ⟨Hm.mpr (PG k (Jm hq.pos n)),Fx _⟩,
     by rw[<- G0,K7 (Zf k (q^n))]⟩)
   (fun _ _=>rfl)
 have g8:Nw b6:=by
  have dj:∏ i∈Fm (q^n),E5 (τ^i) b6=1:=by
   have h1:=Fh (E5 τ) d2;rw[FX,G4] at h1
   have g6 (i:E3):E5 τ (E5 (τ^i) a7)=
     E5 (τ^i) b6*E5 (τ^i) a7:=by
    rw[show E5 τ (E5 (τ^i) a7)=E5 (τ^i) (E5 τ a7) from
     Fd (by change(τ*τ^i) a7.1=(τ^i*τ) a7.1;rw[pow_mul_comm']),ey,Ff]
   simp_rw[g6,FI,d2] at h1;exact Gy (Hw.mpr al.ne_zero) (h1.trans (F7 _).symm)
  rw[<- FH (Jm hq.pos n),ON] at dj
  exact isUnit_iff_exists_inv'.mpr ⟨_,by
   rwa[show E5 (τ^0) b6=b6 from Fd (by change(τ^0) b6.1=b6.1;simp)] at dj⟩
 have bu:E7 {a7}^(q^n)=E7 {(a4:EZ a0)}:=by
  have h5 (i:E3):E7 {E5 (τ^i) a7}=E7 {a7}:=by
   induction i with
   | zero=>rw[show E5 (τ^0) a7=a7 from Fd (by change(τ^0) a7.1=a7.1;simp)]
   | succ i ih =>
    rw[show E5 (τ^(i+1)) a7=
       E5 (τ^i) b6*E5 (τ^i) a7 by
      rw[show E5 (τ^(i+1)) a7=E5 (τ^i) (E5 τ a7) from
       Fd (by change(τ^(i+1)) a7.1=(τ^i*τ) a7.1;rw[Gu]),ey,Ff],
     Oz (g8.map _),ih]
  rw[<- Rz (q^n),<- I4,Fu rfl fun i _=>(h5 i).symm,Kj,d2]
 have fv (aa:FZ (EZ o)) (bg:aa.IsPrime) (bm:(a4:EZ o)∈aa) : Fb aa (algebraMap (EZ a0) (EZ o) b6)=
   (Fb aa (a3.val.val:EZ o))^M:=by
  have c1:Fb aa a1=1:=(KR.mpr (c2 aa bg bm)).symm;rw[gz];dsimp only [b9];rw[G4,<- cy,<- GU,<- I4];refine Fu rfl fun h _=>?_;rw[JI];simp_rw[Fn,c1,GM,G1,Rz,GJ,F8,FX]
 obtain⟨β,gg,jz⟩:=Cw τ (Jm hq.pos n) fa bp.1 hj;have de:bp.1*E5 τ β=β:=Fg (EZ a0) a0 jz
 have f1:Gk (E5 τ).toRingEquiv.toRingHom (E7 {β})=
   E7 {β}:=by
  rw[KF,Jq];change E7 {E5 τ β}=E7 {β}
  rw[show E5 τ β=(bp⁻¹).1*β by
    rw[<- F7 (E5 τ β),<- UN bp,F0,de],
   Oz bp⁻¹.isUnit]
 have bf:E7 {β}≠⊥:=mt Fy.mp gg
 have gi:a7≠0:=fun h0=>(Hw.mpr al.ne_zero) <| Fy.mp <| by
  rw[<- bu,h0,Fy.mpr rfl,<- LS,LY (Gb n hq.ne_zero),LS]
 have c0:E7 {a7}≠⊥:=mt Fy.mp gi;let :Jy Gal(a0 / L) (EZ a0):=Hg (EZ L) L a0 (EZ a0);have :MQ Gal(a0 / L) (EZ L) (EZ a0):=HG _ _ _ L a0
 have ic:PK τ=⊤:=
  Np _ (by rw[Sn,fa,GY L a0,cv])
 have b8 (ψ:Gal(a0 / L)) (I:FZ (EZ a0)) : ψ•I=Gk (E5 ψ).toRingEquiv.toRingHom I:=
  Fh (fun f=>Gk f I) (OL fun x =>
   Fg (EZ a0) a0 (K1 (EZ L) ψ x))
 have e6 (ψ:Gal(a0 / L)):ψ•E7 {β}=E7 {β}:=by
  obtain⟨k,rfl⟩:=KA.mp (ic ▸ Wa ψ);have k5:τ•E7 {β}=E7 {β}:=(b8 τ _).trans f1
  have lh:τ⁻¹•E7 {β}=E7 {β}:=by conv_lhs=>rw[<- k5];rw[<- mul_smul,Ly,VW]
  induction k using Sv with
  | zero=>simp
  | succ k ih=>rw[Rn,Uk,mul_smul,k5,ih]
  | pred k ih=>rw[VY,mul_smul,lh,ih]
 let pZ:FZ E2:=E7 {(a4:E2)}
 have j7:pZ.IsMaximal:=
  ((Q_ (N5.mpr al.ne_zero)).mpr (H0.mp al)).isMaximal
   (mt Fy.mp (N5.mpr al.ne_zero))
 have c7 {𝔭:FZ (EZ L)} (bg:𝔭.IsPrime) (am:(a4:EZ L)∈𝔭):𝔭.LiesOver pZ:=by
  rw[FO]
  exact j7.eq_of_le (Ka E2 𝔭).ne_top
   (IA.mpr (Gt.mpr (by show algebraMap E2 (EZ L) (a4:E2)∈𝔭;simpa using am)))
 have cr {𝔭:FZ (EZ L)} (bg:𝔭.IsPrime) (am:(a4:EZ L)∈𝔭) :
   (normalizedFactors (E7 {(a4:EZ L)})).count 𝔭=1:=by
  have :𝔭.IsPrime:=bg;have :𝔭.LiesOver pZ:=c7 bg am
  have h1:Gk (algebraMap E2 (EZ L)) pZ=E7 {(a4:EZ L)}:=by simp[pZ,KF]
  rw[<- h1,<- JQ pZ 𝔭
   (h1 ▸ mt Fy.mp (Hw.mpr al.ne_zero))]
  exact B3 al e2.ne 𝔭 bg am
 have d5 (𝔭:FZ (EZ L)) (ai:𝔭.IsPrime) (b4:(a4:EZ L)∈𝔭) :
   ∃ a2:FZ (EZ a0),a2.IsPrime/\a2.LiesOver 𝔭 /\Gq (EZ L) a2=𝔭 /\
    Fb a2 bp.1*(Fb a2 b6)^
     ((normalizedFactors (E7 {β})).count a2)=1 /\
    (∀ ac:FZ (EZ a0),ac.IsPrime->ac.LiesOver 𝔭->ac=a2):=by
  have :𝔭.IsPrime:=ai
  have b1:𝔭≠⊥:=fun h0=>(Hw.mpr al.ne_zero) (by rwa[h0,UM] at b4)
  have :𝔭.IsMaximal:=ai.isMaximal b1;obtain⟨a2,au,an⟩:=Gg (S:=EZ a0) 𝔭;have :a2.IsMaximal:=au;have :a2.IsPrime:=au.isPrime;have :a2.LiesOver 𝔭:=an
  have cc:a2≠⊥:=fun h0=>by
   have :(⊥:FZ (EZ a0)).LiesOver 𝔭:=h0 ▸ an
   exact b1 ((FO (⊥:FZ (EZ a0)) 𝔭).mp this ▸
    ME _ (Fg _ _))
  have e8:(normalizedFactors (E7 {(a4:EZ a0)})).count a2=𝔭.ramificationIdxIn (EZ a0):=by
   have f8:(normalizedFactors (Gk (algebraMap (EZ L) (EZ a0)) 𝔭)).count a2=
     𝔭.ramificationIdxIn (EZ a0):=by
    rw[HJ 𝔭 a2 Gal(a0 / L),JQ 𝔭 a2 (Nq b1)]
   obtain⟨km,j6⟩:=GP.mpr (IA.mpr (Gt.mpr b4));have ed:E7 {(a4:EZ L)}≠⊥:=mt Fy.mp (Hw.mpr al.ne_zero)
   have j1:km≠⊥:=fun h0=>ed (by rw[j6,h0,PS])
   have dz:=Bg ai b1 ed (cr ai b4) j6
   have dm:¬ a2 ∣ Gk (algebraMap (EZ L) (EZ a0)) km:=fun hdvd =>
    dz <| GP.mpr <| by
     rw[(FO a2 𝔭).mp an];exact fun x hx=>GP.mp hdvd (KJ _ hx)
   have he:E7 {(a4:EZ a0)}=
     Gk (algebraMap (EZ L) (EZ a0)) 𝔭*Gk (algebraMap (EZ L) (EZ a0)) km:=by
    rw[<- RT,<- j6,KF,Jq,FX]
   rw[he,normalizedFactors_mul (Nq b1) (Nq j1),
    Oy,f8,Lc.mpr fun hm =>
     dm (dvd_of_mem_normalizedFactors hm),Rg]
  have c4:q^n*(normalizedFactors (E7 {a7})).count a2=𝔭.ramificationIdxIn (EZ a0):=by rw[<- e8,<- bu,normalizedFactors_pow,T6]
  have e9:a7∈a2:=au.isPrime.mem_of_pow_mem (q^n) <| by
   have f4:E7 {(a4:EZ a0)}<=a2:=IA.mpr (Gt.mpr (by
    have lq:algebraMap (EZ L) (EZ a0) (a4:EZ L)∈a2:=by rw[(FO a2 𝔭).mp an] at b4;exact b4
    simpa using lq))
   exact f4 (by rw[<- bu,F4];exact HS rfl)
  have dy:1<=(normalizedFactors (E7 {a7})).count a2:=
   Nat.succ_le_iff.mpr (Lu.mpr
    (_o c0 cc au.isPrime
     (GP.mpr (IA.mpr (Gt.mpr e9)))))
  have d0:=GK 𝔭 (EZ a0) Gal(a0 / L);rw[GY L a0,cv] at d0;have jq:0 < (𝔭.primesOver (EZ a0)).ncard:=(Set.ncard_pos (JK 𝔭 (EZ a0))).mpr ⟨a2,au.isPrime,an⟩
  have jr:0 < 𝔭.inertiaDegIn (EZ a0):=by rw[If 𝔭 a2 Gal(a0 / L)];exact P4 a2 (EZ L)
  have fz:𝔭.ramificationIdxIn (EZ a0)=q^n:=Mp
   (by have :1<=(𝔭.primesOver (EZ a0)).ncard*𝔭.inertiaDegIn (EZ a0):=Lh jq jr;nlinarith)
   (c4 ▸ L_ _ dy)
  have ca:(normalizedFactors (E7 {a7})).count a2=1:=
   Jp (Jm hq.pos n) (by rw[F8,c4,fz])
  have gk:(𝔭.primesOver (EZ a0)).ncard=1:=
   PN (Ls (Jm hq.pos n) (by rw[fz] at d0;linarith))
  have gj:𝔭.inertiaDegIn (EZ a0)=1:=
   Jp (Jm hq.pos n) (by rw[fz,gk,F7] at d0;linarith)
  have i6:∀ ac:FZ (EZ a0),ac.IsPrime->ac.LiesOver 𝔭->ac=a2:=fun ac df be=>by
   obtain⟨Q0,l5⟩:=Set.ncard_eq_one.mp gk;have h1:a2=Q0:=Hj.mp (l5 ▸ (⟨au.isPrime,an⟩:a2∈𝔭.primesOver (EZ a0)));have h2:ac=Q0:=Hj.mp (l5 ▸ (⟨df,be⟩:ac∈𝔭.primesOver (EZ a0)));exact h2.trans h1.symm
  have jo:Gq (EZ L) a2=𝔭:=by rw[JU a2 𝔭,<- If 𝔭 a2 Gal(a0 / L),gj,JT]
  have cp (x:EZ a0):E5 τ x - x∈a2:=by
   have hs:Gk (E5 τ).toRingEquiv.toRingHom a2=a2:=
    i6 _ (Jf (E5 τ).toRingEquiv) <| by
     rw[FO];ext y
     rw[Ql,Im (E5 τ).toRingEquiv.toRingHom
      (E5 τ).toRingEquiv.surjective]
     have gd:E5 τ (algebraMap (EZ L) (EZ a0) y)=algebraMap (EZ L) (EZ a0) y:=Fd (τ.commutes y)
     refine⟨fun hy=>⟨algebraMap (EZ L) (EZ a0) y,by rw[(FO a2 𝔭).mp an] at hy;exact hy,gd⟩,fun ⟨w,hw,hwy⟩=>?_⟩
     rw[(FO a2 𝔭).mp an];show algebraMap (EZ L) (EZ a0) y∈a2;exact((E5 τ).injective (hwy.trans gd.symm)) ▸ hw
   have kh:Hq (algebraMap (EZ L ⧸ 𝔭) (EZ a0 ⧸ a2)):=by
    let :Field (EZ L ⧸ 𝔭):=GO 𝔭;let :Field (EZ a0 ⧸ a2):=GO a2
    have lj:Fl (EZ L ⧸ 𝔭) (EZ a0 ⧸ a2)=1:=by have:=Ideal.inertiaDeg'_algebraMap 𝔭 a2;rw[Ideal.inertiaDeg'_eq_inertiaDeg,<- If 𝔭 a2 Gal(a0 / L),gj] at this;exact this.symm
    have ls:(VE (EZ L ⧸ 𝔭) (EZ a0 ⧸ a2)).range=⊤:=
     Wc (by
      rw[Wd (RF _),Module.finrank_self,lj])
    exact fun y=>show y∈(VE (EZ L ⧸ 𝔭) (EZ a0 ⧸ a2)).range from ls ▸ RB
   obtain⟨l9,kl⟩:=kh (Fb a2 x);obtain⟨y,rfl⟩:=IM l9
   have jf:x - algebraMap (EZ L) (EZ a0) y∈a2:=by rw[<- Fq,Gj,KL];exact kl.symm
   have ee:E5 τ (x - algebraMap (EZ L) (EZ a0) y)∈a2:=hs ▸ KJ _ jf
   rw[Gj,show E5 τ (algebraMap (EZ L) (EZ a0) y)=algebraMap (EZ L) (EZ a0) y from
    Fd (τ.commutes y)] at ee
   rw[show E5 τ x - x=
    (E5 τ x - algebraMap (EZ L) (EZ a0) y) - (x - algebraMap (EZ L) (EZ a0) y) by ring]
   exact R0 a2 ee jf
  have ga:Fb a2 bp.1*(Fb a2 b6)^
    ((normalizedFactors (E7 {β})).count a2)=1:=by
   let k:=(normalizedFactors (E7 {β})).count a2;obtain⟨lc,i8⟩:=GP.mpr (IA.mpr (Gt.mpr e9));have ex:=Bg au.isPrime cc c0 ca i8
   obtain⟨s,ks,dl⟩:=SetLike.not_le_iff_exists.mp (fun f4 =>
    ex ((Jl cc au.isPrime).dvd_of_dvd_pow (GP.mpr f4)):¬ lc^k<=a2)
   have fp:a2^k ∣ E7 {β}:=by
    rw[<- Gh bf]
    have f4:Multiset.replicate k a2<=normalizedFactors (E7 {β}):=
     Px.mpr fun x=>by
      by_cases hx:x=a2
      ·subst hx;simp[k]
      ·simp[R1,SK hx]
    simpa using MI f4
   have i5:s*β∈E7 {a7^k}:=
    (show E7 {s}*E7 {β}<=E7 {a7^k} by
     rw[<- F4,i8,F9,Ft (a2^k)]
     exact Ideal.mul_mono (IA.mpr (Gt.mpr ks)) (GP.mp fp))
     (by rw[FB];exact HS rfl)
   obtain⟨γ,dh⟩:=Fz.mp i5;have j4:s≠0:=fun h0=>dl (h0.symm ▸ a2.zero_mem)
   have gm:γ≠0:=fun h0=>GV j4 gg (by rw[dh,h0,mul_zero])
   have ho:γ ∉ a2:=fun l2=>by
    have kc:=Fh (fun I:FZ (EZ a0)=>(normalizedFactors I).count a2)
     (show E7 {s}*E7 {β}=E7 {a7}^k*E7 {γ} by
      rw[FB,F4,FB,dh])
    have kz:(normalizedFactors (E7 {s})).count a2=0:=Lc.mpr fun hm=>dl (GP.mp (dvd_of_mem_normalizedFactors hm) (HS rfl));rw[normalizedFactors_mul (mt Fy.mp j4) bf,normalizedFactors_mul (Gb k c0) (mt Fy.mp gm),normalizedFactors_pow,Oy,Oy,T6,ca,F8,kz] at kc
    have:=Lu.mpr (_o (mt Fy.mp gm)
     cc au.isPrime (GP.mpr (IA.mpr (Gt.mpr l2))))
    change 0+k=k+_ at kc;omega
   have lv:bp.1*b6^k*s*E5 τ γ=E5 τ s*γ:=by
    have fl:=Fh (E5 τ) dh;rw[Ff,Ff,Fn,ey,F9] at fl
    exact Gx (Gb k gi) <| by
     calc
      a7^k*(bp.1*b6^k*s*E5 τ γ)
       =bp.1*s*(b6^k*a7^k*E5 τ γ):=by ring
      _=E5 τ s*(s*(bp.1*E5 τ β)):=by rw[<- fl];ring
      _=a7^k*(E5 τ s*γ):=by rw[de,dh];ring
   have k9:=Fh (Fb a2) lv;simp only [Ff,Fn,KR.mpr (cp s),KR.mpr (cp γ)] at k9;let :Field (EZ a0 ⧸ a2):=GO a2
   exact Gy (GV (mt Fq.mp dl)
    (mt Fq.mp ho)) (by rw[F7];linear_combination k9)
  exact⟨a2,au.isPrime,an,jo,ga,i6⟩
 let ak:HK (FZ (EZ L)):=(normalizedFactors (E7 {(a4:EZ L)})).toFinset
 have bh:∀ 𝔭∈ak,𝔭.IsPrime/\(a4:EZ L)∈𝔭:=fun 𝔭 ar =>
  let hm:=FJ.mp ar
  ⟨GI (prime_of_normalized_factor 𝔭 hm),GP.mp (dvd_of_mem_normalizedFactors hm) (HS rfl)⟩
 have dv {𝔭:FZ (EZ L)} (bg:𝔭.IsPrime) (am:(a4:EZ L)∈𝔭):𝔭∈ak:=
  FJ.mpr (_o
   (mt Fy.mp (Hw.mpr al.ne_zero))
   (fun h0=>(Hw.mpr al.ne_zero) (by rwa[h0,UM] at am))
   bg (GP.mpr (IA.mpr (Gt.mpr am))))
 let ba (𝔭:FZ (EZ L)):FZ (EZ a0):=if h:𝔭.IsPrime/\(a4:EZ L)∈𝔭 then (d5 𝔭 h.1 h.2).choose else ⊤
 have c8 (𝔭:FZ (EZ L)) (bg:𝔭.IsPrime) (am:(a4:EZ L)∈𝔭) : (ba 𝔭).IsPrime/\(ba 𝔭).LiesOver 𝔭/\Gq (EZ L) (ba 𝔭)=𝔭 /\
   Fb (ba 𝔭) bp.1*(Fb (ba 𝔭) b6)^
    ((normalizedFactors (E7 {β})).count (ba 𝔭))=1 /\
   (∀ a2:FZ (EZ a0),a2.IsPrime->a2.LiesOver 𝔭->a2=ba 𝔭):=by
  rw[show ba 𝔭=(d5 𝔭 bg am).choose from VL ⟨bg,am⟩];exact(d5 𝔭 bg am).choose_spec
 let bc (𝔭:FZ (EZ L)):E3:=(normalizedFactors (E7 {β})).count (ba 𝔭)
 have iw:∃ J:FZ (EZ L),J≠⊥ /\
   E7 {HT (EZ L) (EZ a0) β}=J^(q^n)*∏ 𝔭∈ak,𝔭^bc 𝔭:=by
  let bo:=normalizedFactors (E7 {β});let e3:HK (FZ (EZ L)):=bo.toFinset.image (fun a2=>a2.under (EZ L));let dg:=e3.filter (fun 𝔭=>(a4:EZ L) ∉ 𝔭);let jg:=e3.filter (fun 𝔭=>(a4:EZ L)∈𝔭)
  have j2:E7 {HT (EZ L) (EZ a0) β}=
    ∏ a2∈bo.toFinset,(Gq (EZ L) a2)^(bo.count a2):=by
   rw[<- Mg,<- Gh bf,_U,G4];exact Fu rfl fun _ _=>Fn _ _ _
  rw[j2,<- LR (g:=fun a2=>a2.under (EZ L)) (t:=e3)
    (fun _ h=>Sc _ h),
   show e3=dg ∪ jg by rw[Finset.union_comm];exact(Finset.filter_union_filter_not_eq _ e3).symm,
   Finset.prod_union (S4.mpr fun _ _ h1 h2=>h1 h2)]
  have g1:∀ 𝔭∈dg,∃ m_p:E3,(∏ a2∈bo.toFinset.filter (fun a2=>a2.under (EZ L)=𝔭),(Gq (EZ L) a2)^(bo.count a2))=
    (𝔭^m_p)^(q^n):=fun 𝔭 ar=>by
   obtain⟨g0,gr⟩:=F1.mp ar;obtain⟨a8,af,ah⟩:=HP.mp g0;have em:a8.IsPrime:=GI (prime_of_normalized_factor a8 (FJ.mp af));have ei:a8≠⊥:=(prime_of_normalized_factor a8 (FJ.mp af)).ne_zero;have ai:𝔭.IsPrime:=ah ▸ Ka (EZ L) a8;have cb:a8.LiesOver 𝔭:=⟨ah.symm⟩
   have b1:𝔭≠⊥:=fun h0=>by
    have :a8.LiesOver (⊥:FZ (EZ L)):=h0 ▸ cb;exact ei (KX (EZ L) a8)
   have :𝔭.IsPrime:=ai;have :𝔭.IsMaximal:=ai.isMaximal b1
   have f6 (ac:FZ (EZ a0)) (df:ac.IsPrime) (be:ac.LiesOver 𝔭):bo.count ac=bo.count a8:=by
    have :a8.IsPrime:=em;have :a8.LiesOver 𝔭:=cb;have :ac.IsPrime:=df;have :ac.LiesOver 𝔭:=be;obtain⟨ψ,lu⟩:=NP 𝔭 a8 ac Gal(a0 / L)
    have h6:bo=bo.map (fun I=>ψ•I):=by
     have k1:(bo.map (fun I=>ψ•I)).prod=E7 {β}:=by
      rw[show (bo.map (fun I=>ψ•I)).prod=ψ•bo.prod by
       rw[b8 ψ,show (fun I:FZ (EZ a0)=>ψ•I)=D1 (E5 ψ).toRingEquiv from
        funext (b8 ψ)]
       exact(RJ _ bo).symm,Gh bf,e6 ψ]
     have m7:=normalizedFactors_prod_of_prime (m:=bo.map (fun I=>ψ•I)) fun I hI=>by
      obtain⟨Q1,m4,rfl⟩:=Sr.mp hI;have gc:=prime_of_normalized_factor Q1 m4
      have k8:ψ•Q1≠⊥:=fun h0=>gc.ne_zero (by have:=Fh (fun X=>ψ⁻¹•X) h0;simpa using this)
      rw[b8 ψ Q1] at k8 ⊢;have :Q1.IsPrime:=GI gc;exact Jl k8 (Jf (E5 ψ).toRingEquiv)
     rwa[k1] at m7
    rw[<- lu];conv_lhs=>rw[h6]
    exact Multiset.count_map_eq_count' _ bo (fun ma m9 h=>by have:=Fh (fun X=>ψ⁻¹•X) h;simpa using this) a8
   have cu:=JK 𝔭 (EZ a0)
   have fw:bo.toFinset.filter (fun a2=>a2.under (EZ L)=𝔭)=cu.toFinset:=by
    ext ac;simp only [F1,FJ,Set.Finite.mem_toFinset]
    exact⟨fun ⟨hm,hu⟩=>⟨GI (prime_of_normalized_factor ac hm),⟨hu.symm⟩⟩,
     fun ⟨df,be⟩=>⟨by rw[<- Lu,f6 ac df be,Lu];exact FJ.mp af,((FO ac 𝔭).mp be).symm⟩⟩
   refine⟨bo.count a8,?_⟩;rw[fw]
   have hi (ac:FZ (EZ a0)) (jn:ac∈cu.toFinset) :
     (Gq (EZ L) ac)^(bo.count ac)=𝔭^(𝔭.inertiaDegIn (EZ a0)*bo.count a8):=by
    obtain⟨df,be⟩:=cu.mem_toFinset.mp jn;have :ac.IsPrime:=df;have :ac.LiesOver 𝔭:=be;have :ac.IsMaximal:=NO ac 𝔭;rw[JU ac 𝔭,<- If 𝔭 ac Gal(a0 / L),f6 ac df be,<- FE]
   rw[Fu rfl hi,I4,<- FE,<- Set.ncard_eq_toFinset_card _ cu];have lx:𝔭.ramificationIdxIn (EZ a0)=1:=Bi (p:=p) oq al o a0 (KK cn) cv 𝔭 ai b1 gr;have d0:=GK 𝔭 (EZ a0) Gal(a0 / L);rw[GY L a0,cv,lx,F7] at d0
   rw[<- FE,show 𝔭.inertiaDegIn (EZ a0)*bo.count a8*(𝔭.primesOver (EZ a0)).ncard=
    bo.count a8*((𝔭.primesOver (EZ a0)).ncard*𝔭.inertiaDegIn (EZ a0)) by ring,d0]
  choose m_p hm_p using g1;let J:FZ (EZ L):=∏ 𝔭∈dg.attach,𝔭.1^m_p 𝔭.1 𝔭.2
  have ft:J≠⊥:=by
   dsimp only [J];rw[<- LS,JN];intro 𝔭 _;apply Gb;obtain⟨a8,af,ah⟩:=HP.mp (F1.mp 𝔭.2).1;intro h0;rw[LS] at h0
   have :a8.LiesOver (⊥:FZ (EZ L)):=⟨by rw[<- h0,ah]⟩
   exact(prime_of_normalized_factor a8 (FJ.mp af)).ne_zero (KX (EZ L) a8)
  refine⟨J,ft,?_⟩;congr 1
  ·rw[<- Finset.prod_attach dg,<- He];exact Fu rfl fun 𝔭 _=>hm_p 𝔭.1 𝔭.2
  ·have dt:jg ⊆ ak:=fun 𝔭 ar=>by
    obtain⟨e1,am⟩:=F1.mp ar;obtain⟨a8,af,ah⟩:=HP.mp e1;have :a8.IsPrime:=GI (prime_of_normalized_factor a8 (FJ.mp af));exact dv (ah ▸ Ka (EZ L) a8) am
   rw[<- U0 dt]
   ·refine Fu rfl fun 𝔭 ar=>?_;obtain⟨ai,am⟩:=bh 𝔭 (dt ar);have co:=c8 𝔭 ai am
    have kv:bo.toFinset.filter (fun a2=>a2.under (EZ L)=𝔭)={ba 𝔭}:=by ext ac;simp only [F1,FJ,Nj];refine⟨fun ⟨hm,hu⟩=>co.2.2.2.2 ac (GI (prime_of_normalized_factor ac hm)) ⟨hu.symm⟩,?_⟩;rintro rfl;obtain⟨a8,af,ah⟩:=HP.mp (F1.mp ar).1;have m2:=co.2.2.2.2 a8 (GI (prime_of_normalized_factor a8 (FJ.mp af))) ⟨ah.symm⟩;exact⟨m2 ▸ FJ.mp af,((FO (ba 𝔭) 𝔭).mp co.2.1).symm⟩
    rw[kv,TA,co.2.2.1]
   ·intro 𝔭 ar ld
    rw[show bc 𝔭=0 from Lc.mpr fun e1=>by
     obtain⟨ai,am⟩:=bh 𝔭 ar
     exact ld (F1.mpr ⟨HP.mpr ⟨ba 𝔭,FJ.mpr e1,((FO (ba 𝔭) 𝔭).mp (c8 𝔭 ai am).2.1).symm⟩,am⟩),LX]
 have :Ko E1 K:=HQ {p} E1 K
 have lm:Ko E1 L:=by
  let j8:JS Gal(K / E1):=PK ((Ge K).restrictScalars E1)
  have ky:j8.Normal:=⟨fun a ha g=>by
   rw[show g*a=a*g from (E_ p K).injective (by rw[Ff,Ff,Ft]),L0];exact ha⟩
  have gn (x:K):x∈L↔x∈KY j8:=
   ⟨fun hx ⟨_,h7⟩=>by
    obtain⟨k,rfl⟩:=KA.mp h7;change(((Ge K).restrictScalars E1)^k) x=x;clear h7;have l0:((Ge K).restrictScalars E1) x=x:=LI K ⟨x,hx⟩
    have kq:((Ge K).restrictScalars E1)⁻¹ x=x:=by conv_lhs=>rw[<- l0];rw[<- Ij,Ly,IK]
    induction k using Sv with
    | zero=>simp
    | succ k ih=>rw[Rn,Uk,Ij,l0,ih]
    | pred k ih=>rw[VY,Ij,kq,ih],
   fun hx=>(SH K x).mp (hx ⟨(Ge K).restrictScalars E1,Subgroup.mem_zpowers _⟩)⟩
  have :Ko E1 (KY j8):=KK j8
  let eL:L ≃ₐ[E1] KY j8:=
   {toFun:=fun x=>⟨x.1,(gn x.1).mp x.2⟩,invFun:=fun x=>⟨x.1,(gn x.1).mpr x.2⟩,
    left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,
    map_mul':=fun _ _=>rfl,map_add':=fun _ _=>rfl,commutes':=fun _=>rfl}
  exact IsGalois.of_algEquiv eL.symm
 have dd:∀ 𝔭∈ak,∃ g:(Fi p)ˣ,Gk (_i p K g).toRingHom a6=𝔭:=fun 𝔭 ar=>by
  obtain⟨ai,am⟩:=bh 𝔭 ar;let :Jy Gal(L / E1) (EZ L):=Hg E2 E1 L (EZ L);have :MQ Gal(L / E1) E2 (EZ L):=HG _ _ _ E1 L;have :a6.IsPrime:=cd;have :𝔭.IsPrime:=ai;have :a6.LiesOver pZ:=c7 cd (M5 a6);have :𝔭.LiesOver pZ:=c7 ai am;obtain⟨fn,kn⟩:=NP pZ a6 𝔭 Gal(L / E1);let g:(Fi p)ˣ:=E_ p K (fn.liftNormal K)
  have j9:C8 p K g=fn:=by ext x;change(E_ p K).symm (E_ p K (fn.liftNormal K)) (x:K)=(fn x:K);rw[MulEquiv.symm_apply_apply];exact fn.liftNormal_commutes K x
  refine⟨g,?_⟩;rw[<- kn,<- j9]
  exact Fh (fun f=>Gk f a6) (OL fun x =>
   Fg (EZ L) L (K1 E2 (C8 p K g) x).symm)
 have fm:ak.card=(p - 1) / 2:=by
  have jy:Fl E1 L=(p - 1) / 2:=by have:=Iu E1 L K;rw[HD L K,eg] at this;omega
  have gw:E7 {(a4:EZ L)}=∏ 𝔭∈ak,𝔭:=by
   rw[<- Gh (mt Fy.mp (Hw.mpr al.ne_zero)),_U]
   exact Fu rfl fun 𝔭 ar=>by
    obtain⟨bg,am⟩:=bh 𝔭 ar;rw[cr bg am,JT]
  have gx:∀ 𝔭∈ak,E6 𝔭=a4:=fun 𝔭 ar=>by
   obtain⟨g,rfl⟩:=dd 𝔭 ar;exact BJ (_i p K g) a6
  have iy:a4^ak.card=a4^((p - 1) / 2):=by rw[<- I4,<- Fu rfl gx,<- G4,<- gw,GW,H7,H2,jy,HU,Ja]
  exact Nat.pow_right_injective al.two_le iy
 have j5 (g:(Fi p)ˣ):Gk (_i p K g).toRingHom a6∈ak:=
  dv (Jf (_i p K g)) (by
   have h1:=KJ (_i p K g).toRingHom (M5 a6);rwa[FX] at h1)
 have eh (𝔭:FZ (EZ L)) (ar:𝔭∈ak) :
   (FN.filter (fun g:(Fi p)ˣ=>Gk (_i p K g).toRingHom a6=𝔭)).card=2:=by
  have ke (bt:FZ (EZ L)) (el:bt∈ak) :
    2<=(FN.filter (fun g:(Fi p)ˣ=>Gk (_i p K g).toRingHom a6=bt)).card:=by
   obtain⟨cq,ig⟩:=dd bt el
   have ii:cq≠-cq:=fun h=>ao (by have:=Fh (·*cq⁻¹) h;simpa using this)
   have ir:Gk (_i p K (-cq)).toRingHom a6=bt:=by
    rw[show _i p K (-cq)=_i p K cq from XY fun x=>Fd <| by
     change C8 p K (-cq) (x:L)=C8 p K cq (x:L)
     rw[<- NF cq,DX,DB p op K,F7]];exact ig
   rw[<- Mf ii]
   exact UB fun x hx=>F1.mpr ⟨Fx _,by
    rcases O4.mp hx with rfl | hx2
    ·exact ig
    ·rw[Nj.mp hx2];exact ir⟩
  have gb:∑ bt∈ak,
    (FN.filter (fun g:(Fi p)ˣ=>Gk (_i p K g).toRingHom a6=bt)).card=p - 1:=by
   rw[<- Finset.card_biUnion (fun a _ b _ hab =>
     S4.mpr fun _ _ h1 h2=>hab (h1.symm.trans h2)),
    show ak.biUnion (fun bt=>FN.filter (fun g:(Fi p)ˣ=>Gk (_i p K g).toRingHom a6=bt))=
     FN from Zg fun g=>by
      simp only [U8,F1,Fx,true_and,iff_true]
      exact⟨_,j5 g,rfl⟩,GU,MK p]
  have jl:2*((p - 1) / 2)=p - 1:=by obtain⟨k,hk⟩:=op;omega
  by_contra hne2
  have ik:=Finset.sum_lt_sum (fun bt el=>ke bt el) ⟨𝔭,ar,by have:=ke 𝔭 ar;omega⟩
  rw[G1,Ht,fm,Ft,jl,gb] at ik;omega
 obtain⟨J,ft,fh⟩:=iw;let ce:G5 (EZ L):=FC ⟨a6,Fc bi⟩^m;have et:ce^(q^n)=1:=hm_exp _
 have ip:∏ g:(Fi p)ˣ,(BO p K g ce)^(bc (Gk (_i p K g).toRingHom a6))=1:=by
  have e5:(∏ 𝔭∈ak,𝔭^bc 𝔭)^2=
    ∏ g:(Fi p)ˣ,(Gk (_i p K g).toRingHom a6)^(bc (Gk (_i p K g).toRingHom a6)):=by
   rw[<- LR (g:=fun g:(Fi p)ˣ=>Gk (_i p K g).toRingHom a6)
    (t:=ak) (fun g _=>j5 g),<- He]
   refine Fu rfl fun 𝔭 ar=>?_
   rw[Fu rfl (fun g hg=>by rw[(F1.mp hg).2]),I4,eh 𝔭 ar]
  have gy:E7 {HT (EZ L) (EZ a0) β^2}=
    (J^2)^(q^n)*∏ g:(Fi p)ˣ,(Gk (_i p K g).toRingHom a6)^(bc (Gk (_i p K g).toRingHom a6)):=by
   rw[<- F4,fh,F9,<- e5,<- FE,Ft (q^n) 2,FE]
  have i3 (g:(Fi p)ˣ):Gk (_i p K g).toRingHom a6≠⊥:=_n _ bi;let sJ:(FZ (EZ L))⁰:=⟨J^2,Fc (Gb 2 ft)⟩;let sG (g:(Fi p)ˣ):(FZ (EZ L))⁰:=⟨Gk (_i p K g).toRingHom a6,Fc (i3 g)⟩;let gf:(FZ (EZ L))⁰:=sJ^(q^n)*∏ g:(Fi p)ˣ,sG g^(bc (Gk (_i p K g).toRingHom a6))
  have h4:gf.1=E7 {HT (EZ L) (EZ a0) β^2}:=by rw[gy];change(J^2)^(q^n)*(∏ g:(Fi p)ˣ,sG g^_).1=_;congr 1;simp[sG]
  have es:(FC gf)^m=1:=by rw[(Gw gf.2).mpr ⟨HT (EZ L) (EZ a0) β^2,h4⟩,GM]
  dsimp only [gf] at es;rw[Ff,Fn,G4,F9,<- FE,Ft (q^n) m,FE,hm_exp (FC sJ),F7,<- He] at es;rw[<- es];refine Fu rfl fun g _=>?_;dsimp only [ce,sG,BO];rw[Fn,Fn,<- FE,<- FE,Ft m,_y (_i p K g) ⟨a6,Fc bi⟩ (i3 g)]
 have :a6.IsPrime:=cd;have :a6.IsMaximal:=cd.isMaximal bi;obtain⟨a5,d6,ax⟩:=Gg (S:=EZ K) a6;have :a5.IsMaximal:=d6;have :a5.IsPrime:=d6.isPrime;have :a5.LiesOver a6:=ax;let :Field (EZ L ⧸ a6):=GO a6;let :Field (EZ K ⧸ a5):=GO a5;have :Finite (EZ L ⧸ a6):=F5 bi;let :Fintype (EZ L ⧸ a6):=GT _
 have d8:Fa (EZ L ⧸ a6)=a4:=by change Fa (EZ L ⧸ a6)=E6 a6;rw[K5,Lo,Jn,<- Fk];rfl
 let ch:(EZ L ⧸ a6) →+*(EZ K ⧸ a5):=
  K9 a6 ((Fb a5).comp (algebraMap (EZ L) (EZ K))) fun x hx=>by
   simp only [Kx,Fq];rw[(FO a5 a6).mp ax] at hx;exact hx
 have cj:Q4 ch:=by
  refine⟨ch.injective,fun y=>?_⟩;obtain⟨x,rfl⟩:=IM y
  have f2:Fb a5 z∈KP ch:=by
   have je:Fa (EZ L ⧸ a6)ˣ=a4 - 1:=by rw[Jb,d8]
   have :Fact p.Prime:=⟨hp⟩;obtain⟨ω,f3⟩:=Qe (G:=(EZ L ⧸ a6)ˣ) p (je.symm ▸ di)
   have gv:Fj (ch ω.1) p:=
    ⟨by rw[<- Fn,<- GC,<- f3,JM,JV,FD],fun k hk=>f3 ▸ Gn
        (Hr (ch.injective (by simpa [GC] using hk)))⟩
   have iq:(Fb a5 z)^p=1:=by rw[<- Fn,hz.pow_eq_one,FD]
   obtain⟨k,_,ku⟩:=gv.eq_pow_of_pow_eq_one iq
   exact⟨ω.1^k,by rw[Fn,ku]⟩
  have kj:=N9 gl
  have jk:x∈O9 E2 ({z}:Set (EZ K)):=by
   obtain⟨⟨wK,hwK⟩,hwyK⟩:=kj.isIntegral_iff.mp x.2
   have m1:(x:K)∈(O9 E2 ({z}:Set (EZ K))).map (Ph E2 (EZ K) K):=by rw[AlgHom.map_adjoin,Jq];change wK=(x:K) at hwyK;rwa[<- hwyK]
   obtain⟨w,hw,ko⟩:=m1;exact(Fg (EZ K) K ko) ▸ hw
  exact IX
   (fun a ha=>by rw[Hj.mp ha];exact f2)
   (fun r=>⟨(r:EZ L ⧸ a6),by simp⟩)
   (fun _ _ _ _ ha hb=>by rw[IT];exact ch.range.add_mem ha hb)
   (fun _ _ _ _ ha hb=>by rw[Ff];exact ch.range.mul_mem ha hb) jk
 have l3:Xu (EZ K ⧸ a5) a4:=(PV al).mpr <|
  Fq.mpr <| by
   have h1:(a4:EZ L)∈a6:=M5 a6;rw[(FO a5 a6).mp ax] at h1;simpa using h1
 let b3:Fi a4 ≃+*(EZ K ⧸ a5):=
  YL (Ic Zr (EZ K ⧸ a5)) (by
   have :Fintype (EZ K ⧸ a5):=Om (EZ L ⧸ a6) (RA ch cj)
   exact(Kn _).mpr ⟨RF _,by
    rw[Lj a4,<- G9 (RA ch cj),d8]⟩)
 let g4:(EZ K ⧸ a5) ≃+*Fi a4:=b3.symm;have bk (x:(Fi a4)ˣ):∃ t:E3,a3^t=x:=let ⟨t,_,ht⟩:=br x;⟨t,ht⟩;let bw (x:(Fi a4)ˣ):Fi (q^n):=((bk x).choose:Fi (q^n))
 have bj (t:E3):bw (a3^t)=(t:Fi (q^n)):=by
  have lg:((a4 - 1:E3):E2) ∣ ((bk (a3^t)).choose:E2) - (t:E2):=by rw[<- b2,orderOf_dvd_iff_zpow_eq_one,Y4,GZ,GZ,(bk (a3^t)).choose_spec,IQ]
  have ie:=(Hs _ (q^n)).mpr
   (QP (KS.mpr ct) lg)
  push_cast at ie;exact sub_eq_zero.mp ie
 have gs (x y:(Fi a4)ˣ):bw (x*y)=bw x+bw y:=by obtain⟨tx,rfl⟩:=bk x;obtain⟨ty,rfl⟩:=bk y;rw[<- G0,bj,bj,bj,LP]
 have d4:bw 1=0:=by simpa using bj 0
 let az (v:(EZ K)ˣ):(Fi a4)ˣ:=J_ (g4.toRingHom.comp (Fb a5)).toMonoidHom v;let bb (v:(EZ K)ˣ):Fi (q^n):=bw (az v)
 have bz (k6 kd:(EZ K)ˣ):bb (k6*kd)=bb k6+bb kd:=by dsimp only [bb,az];rw[Ff,gs]
 have ds (v:(EZ K)ˣ) (k:E2):bb (v^k)=(k:Fi (q^n))*bb v:=by
  have l4:bb v⁻¹=-bb v:=eq_neg_of_add_eq_zero_right <| by
   rw[<- bz,IQ];simp[bb,az,d4]
  induction k using Sv with
  | zero=>simp[bb,az,d4]
  | succ k ih=>rw[Rn,Uk,bz,ih];push_cast;ring
  | pred k ih=>rw[VY,bz,ih,l4];push_cast;ring
 obtain⟨ad,ci,aq⟩:=Gg (S:=EZ o) a5;have :ad.IsMaximal:=ci;have :ad.IsPrime:=ci.isPrime;have :ad.LiesOver a5:=aq
 have i7:(a4:EZ o)∈ad:=by
  have h1:(a4:EZ L)∈a6:=M5 a6
  have h2:(a4:EZ K)∈a5:=by rw[(FO a5 a6).mp ax] at h1;simpa using h1
  rw[(FO ad a5).mp aq] at h2;simpa using h2
 let d3:(EZ K ⧸ a5) →+*(EZ o ⧸ ad):=
  K9 a5 ((Fb ad).comp (algebraMap (EZ K) (EZ o))) fun x hx=>by
   simp only [Kx,Fq];rw[(FO ad a5).mp aq] at hx;exact hx
 have ja (g:(Fi p)ˣ) : ((bc (Gk (_i p K g).toRingHom a6):E3):Fi (q^n))=
   (-2:Fi (q^n))*bb (_g p g⁻¹ u):=by
  let ap:FZ (EZ L):=Gk (_i p K g).toRingHom a6;have g9:ap.IsPrime:=Jf (_i p K g)
  have ix:(a4:EZ L)∈ap:=by have h1:=KJ (_i p K g).toRingHom (M5 a6);rwa[FX] at h1
  have fe:=c8 ap g9 ix;let aj:FZ (EZ o):=Gk (E5 (bn g)).toRingEquiv.toRingHom ad;have dk:aj.IsPrime:=Jf (E5 (bn g)).toRingEquiv
  have ff:(a4:EZ o)∈aj:=by have h3:=KJ (E5 (bn g)).toRingEquiv.toRingHom i7;rwa[FX] at h3
  have eu:aj.LiesOver (ba ap):=⟨(fe.2.2.2.2 (aj.under (EZ a0))
   (Ka (EZ a0) aj) <| by
    rw[FO];ext x;change x∈ap↔algebraMap (EZ L) (EZ o) x∈aj;dsimp only [aj,ap]
    rw[Im (E5 (bn g)).toRingEquiv.toRingHom
      (E5 (bn g)).toRingEquiv.surjective,
     Im (_i p K g).toRingHom (_i p K g).surjective]
    have fc (y:EZ L):E5 (bn g) (algebraMap (EZ L) (EZ o) y)=
      algebraMap (EZ L) (EZ o) (_i p K g y):=Fd <| by
     change bn g (algebraMap L o y)=algebraMap L o (C8 p K g y);rw[FM L K o,FM L K o,cx];change algebraMap K o ((E_ p K).symm (a9 (bn g)).1 (y:K))=algebraMap K o ((E_ p K).symm g (y:K));simp[bn]
    constructor
    ·rintro⟨y,hy,rfl⟩;refine⟨algebraMap (EZ L) (EZ o) y,?_,fc y⟩
     have h1:algebraMap (EZ L) (EZ K) y∈a5:=by rw[(FO a5 a6).mp ax] at hy;exact hy
     rw[(FO ad a5).mp aq] at h1
     simpa [FM (EZ L) (EZ K) (EZ o)] using h1
    ·rintro⟨w,hw,ko⟩;let y:=(_i p K g).symm x;have li:_i p K g y=x:=(_i p K g).apply_symm_apply x
     have l6:algebraMap (EZ L) (EZ o) y∈ad:=
      ((E5 (bn g)).injective (ko.trans (by rw[<- li,fc]))) ▸ hw
     refine⟨y,?_,li⟩;rw[(FO a5 a6).mp ax];show algebraMap (EZ L) (EZ K) y∈a5;rw[(FO ad a5).mp aq]
     simpa [FM (EZ L) (EZ K) (EZ o)] using l6).symm⟩
  let j0:(EZ a0 ⧸ ba ap) →+*(EZ o ⧸ aj):=
   K9 (ba ap) ((Fb aj).comp (algebraMap (EZ a0) (EZ o))) fun x hx=>by
    simp only [Kx,Fq];rw[(FO aj (ba ap)).mp eu] at hx;exact hx
  have jb:Fb aj (algebraMap (EZ L) (EZ o) en.1)^(2*M)*
    (Fb aj (a3.val.val:EZ o))^(M*bc ap)=1:=by
   have h1:=Fh j0 fe.2.2.2.1;simp only [Ff,Fn,FD] at h1;change Fb aj (algebraMap (EZ a0) (EZ o) bp.1)*Fb aj (algebraMap (EZ a0) (EZ o) b6)^bc ap=1 at h1;rwa[gp aj dk ff,fv aj dk ff,<- FE] at h1
  let ez:(EZ o ⧸ aj) →+*(EZ o ⧸ ad):=
   K9 aj ((Fb ad).comp (E5 (bn g)⁻¹).toRingEquiv.toRingHom)
    fun x hx=>by
     simp only [Kx,Fq];dsimp only [aj] at hx;obtain⟨y,hy,rfl⟩:=(Im _ (E5 (bn g)).toRingEquiv.surjective).mp hx;change E5 (bn g)⁻¹ (E5 (bn g) y)∈ad
     rwa[show E5 (bn g)⁻¹ (E5 (bn g) y)=y from
      Fd (by change((bn g)⁻¹*bn g) (y:o)=y;simp)]
  have dq:=Fh ez jb;simp only [Ff,Fn,FD] at dq
  have jj:ez (Fb aj (algebraMap (EZ L) (EZ o) en.1))=Fb ad (algebraMap (EZ K) (EZ o) (_g p g⁻¹ u).1):=
   Fh (Fb ad) <| Fd <| by
    rw[FM (EZ L) (EZ K) (EZ o),show algebraMap (EZ L) (EZ K) en.1=u.1 from Fh L8 ep];change(bn g)⁻¹ (algebraMap K o (u.1:K))=algebraMap K o ((_g p g⁻¹ u).1:K)
    rw[cx,show (a9 (bn g)⁻¹).1=g⁻¹ by rw[W8];simp[bn]];rfl
  have jw:ez (Fb aj (a3.val.val:EZ o))=Fb ad (a3.val.val:EZ o):=by change Fb ad (E5 (bn g)⁻¹ (a3.val.val:EZ o))=_;rw[FX]
  rw[jj,jw] at dq
  have e4:(az (_g p g⁻¹ u))^(2*M)*a3^(M*bc ap)=1:=
   Hr <| (RF (d3.comp b3.toRingHom)) <| by
    simp only [Kx,Xm,GB,GC,JV,Ff,Fn,FD]
    have h1:d3 ((b3:Fi a4 →+*EZ K ⧸ a5) (az (_g p g⁻¹ u)).1)=
      Fb ad (algebraMap (EZ K) (EZ o) (_g p g⁻¹ u).1):=by
     change d3 (b3 (b3.symm _))=_;rw[b3.apply_symm_apply];rfl
    have h2:d3 ((b3:Fi a4 →+*EZ K ⧸ a5) a3.1)=Fb ad (a3.val.val:EZ o):=by conv_lhs=>rw[<- Gv a3.1,FX,FX,<- FX (Fb ad)]
    change d3 _^(2*M)*d3 _^(M*bc ap)=1;rw[h1,h2];exact dq
  obtain⟨t,ht⟩:=bk (az (_g p g⁻¹ u));rw[<- ht,<- FE,<- G0] at e4
  have ej:q^n ∣ 2*t+bc ap:=QH k3 <| by
   rw[Ft M (q^n),cs,show M*(2*t+bc ap)=t*(2*M)+M*bc ap by ring,<- b2]
   exact Gn e4
  have lk:((2*t+bc ap:E3):Fi (q^n))=0:=(Gi _ _).mpr ej;push_cast at lk
  rw[show bb (_g p g⁻¹ u)=(t:Fi (q^n)) by dsimp only [bb];rw[<- ht,bj]]
  linear_combination lk
 have d9 {R:Type} [Semiring R] (f:(Fi p)ˣ->R) (g:(Fi p)ˣ) :
   (∑ h:(Fi p)ˣ,Fp h (f h)).coeff g=f g:=by
  rw[Hy,H1,GN g]
  ·simp[Gr]
  ·intro _ _ k4;exact Iw k4.symm
  ·exact fun h=>(h (Fx g)).elim
 let av:Fs (Fi (q^n)) (Fi p)ˣ:=∑ g:(Fi p)ˣ,Fp g (bb (_g p g⁻¹ u));have e0 (g:(Fi p)ˣ):av.coeff g=bb (_g p g⁻¹ u):=d9 _ g
 have il:_j p (q^n) K av ce=1:=by
  have jx:_j p (q^n) K ((-2:Fi (q^n))•av) ce=1:=by
   rw[<- ip];dsimp only [_j];refine Fu rfl fun g _=>?_
   rw[X0,U6,Ht,e0,<- ja g,JO,
    _V (by rw[<- Fn,et,FD])]
  have cg:Nw (-2:Fi (q^n)):=((Hf 2 (q^n)).mpr (oq.coprime_two_right.symm.pow_right n)).neg;let ka:Fs (Fi (q^n)) (Fi p)ˣ:=Fp 1 cg.unit⁻¹.val
  have h9:ka*((-2:Fi (q^n))•av)=av:=by
   rw[Algebra.mul_smul_comm,show ka*av=cg.unit⁻¹.val•av from by
     ext g;change(Fp 1 cg.unit⁻¹.val*av).coeff g=cg.unit⁻¹.val*av.coeff g
     exact HE g (by intro _ _;simp),
    Yp,show (-2:Fi (q^n))*cg.unit⁻¹.val=1 by rw[Ft];exact cg.unit.inv_mul,VW]
  rw[<- h9,A2 _ _ et,jx,AW]
 let db:Fi (q^n) →+*Fi q:=Ic (Gl q (by omega:n≠0)) (Fi q)
 have j3:e.val*FW (Fi p)ˣ db av≠0:=fun hzero=>by
  let θ:Fs E2 (Fi p)ˣ:=∑ g:(Fi p)ˣ,Fp g ((e.val.coeff g).val:E2);have dx (g:(Fi p)ˣ):θ.coeff g=((e.val.coeff g).val:E2):=d9 _ g
  obtain⟨w,hw⟩:=he_u θ (by ext g;rw[G3,dx g];simp)
  have jc:db (bb (_l p θ u))=db (bb u):=by rw[hw,bz,show w^q=w^(q:E2) from (GZ w q).symm,ds,IT,Ff,G8,IW,I7,zero_mul,Rg]
  have i4:(e.val*FW (Fi p)ˣ db av).coeff 1=db (bb u):=by
   have io:(e.val*FW (Fi p)ˣ db av).coeff 1=
     ∑ g:(Fi p)ˣ,e.val.coeff g*db (bb (_g p g u)):=by
    rw[Yj,UC _ _ (fun _=>by simp)]
    refine FU rfl fun g _=>?_
    rw[UC _ _ (fun _=>by simp),GN g⁻¹]
    ·rw[N6 (IQ g),G3,e0,W9]
    ·exact fun b _ k4=>OC fun h=>k4 (Nx h)
    ·exact fun h=>(h (Fx g⁻¹)).elim
   rw[io,<- jc];dsimp only [_l]
   have g3:∀ S:HK (Fi p)ˣ,bb (∏ g∈S,_g p g u^θ.coeff g)=
     ∑ g∈S,(θ.coeff g:Fi (q^n))*bb (_g p g u):=fun S=>by
    induction S using GS with
    | empty=>simp[bb,az,d4]
    | @insert g S hg ih=>rw[GG hg,Jt hg,bz,ds,ih]
   rw[g3,JI]
   exact FU rfl fun g _=>by rw[Ff,dx,G8,IW,Gv]
  have h0:db (bb u)=0:=by have h1:=Fh (fun f:Fs (Fi q) (Fi p)ˣ=>f.coeff 1) hzero;rwa[i4,JC] at h1
  obtain⟨t,ht⟩:=bk (az u)
  rw[show bb u=(t:Fi (q^n)) by dsimp only [bb];rw[<- ht,bj],FX] at h0
  obtain⟨r,hr⟩:=(Gi t q).mp h0;let bK:EZ K ⧸ a5:=b3 (a3^r).1;obtain⟨bL,m0⟩:=cj.2 bK;refine hu_not_mod ⟨bL,ch.injective ?_⟩;rw[Fn,m0]
  have jh:bK^q=Fb a5 u.1:=g4.injective <| by
   rw[Fn,show g4 bK=(a3^r).1 from b3.symm_apply_apply _]
   exact Fh L8 (show (a3^r)^q=az u by rw[<- FE,Ft r q,<- hr,ht])
  rw[jh];change Fb a5 u.1=Fb a5 (algebraMap (EZ L) (EZ K) en.1);rw[<- ep];rfl
 obtain⟨lo,jp⟩:=DI (G:=(Fi p)ˣ) hn e cl ew ek av j3;change _j p (q^n) K cl ce=1;rw[<- jp,<- F0,A2 _ _ et,il,AW]
lemma Bw {p q:E3} [Fact p.Prime] (hq:q.Prime) (op:Odd p) (oq:Odd q)
  (ab:q < p) (a9:¬ q ∣ p - 1)
  {K:Type*} [Field K] [Fo K] [E8 {p} E1 K] [Gz K]
  {z:EZ K} (hz:Fj z p)
  (e:PrimIdem (Fs (Fi q) (Fi p)ˣ))
  (u:(EZ K)ˣ) (t:u∈_G (p:=p) z) (hu_not:u ∉ _I K q)
  (he_u:∀ θ:Fs E2 (Fi p)ˣ,FW (Fi p)ˣ (FP (Fi q)) θ=e.val ->∃ w:(EZ K)ˣ,_l p θ u=u*w^q)
  (θ:Fs E2 (Fi p)ˣ)
  (af:FW (Fi p)ˣ (FP (Fi q)) θ=e.val)
  (B:FZ (EZ (Fe K))) (hB_ne:B≠⊥)
  (hBq:FC ⟨B,Fc hB_ne⟩^q=1) :
  Cz p K θ (FC ⟨B,Fc hB_ne⟩)=1:=by
 classical
 have :FQ q:=⟨hq.ne_zero⟩;let L:=Fe K;let a1:=Fa (G5 (EZ L));let a:=a1.factorization q;let m:=a1 / q^a;let r:G5 (EZ L):=FC ⟨B,Fc hB_ne⟩
 by_cases ha0:a=0
 ·have ac:q.Coprime a1:=hq.coprime_iff_not_dvd.mpr fun hd=>by
   have :0 < a:=Nat.Prime.factorization_pos_of_dvd hq PW hd;omega
  have ah:r=1:=orderOf_eq_one_iff.mp <| Ng.mp <|
   ac.gcd_eq_one ▸ Wl (Gn hBq) (Gn JG)
  change Cz p K θ r=1;simp[Cz,ah]
 ·let n:E3:=max a 2;have ad:2<=n:=NQ a 2;have ag:a<=n:=LV a 2
  have aa:1<=n:=by omega
  have :FQ (q^n):=⟨Gb n hq.ne_zero⟩;obtain⟨a5,a0⟩:=(W1 K u).mp t.2;have i:J_ (algebraMap (EZ L) (EZ K)).toMonoidHom a5=u:=Hr a0;obtain⟨b,l,d⟩:=BP (G:=(Fi p)ˣ) (q:=q) aa e.val e.idem
  have a2 (c:G5 (EZ L)):(c^m)^(q^n)=1:=by
   have h1:(c^m)^(q^a)=1:=by rw[<- FE,Ft,L7 (Tq a1 q)];exact JG
   rw[show q^n=q^a*q^(n - a) by rw[<- G0,K7 ag],FE,h1,GM]
  have a7:=B0 hq op oq ab aa hz e b l d
   u a5 i t.1 he_u a2
  have a3:r^(q^a)=1:=by rw[show q^a=q*q^(a - 1) by rw[<- HR,FH (GF ha0)],FE,hBq,GM]
  have y:_j p (q^n) K b r=1:=by
   rcases Bv hq op oq ab a9 ad a5 (by rwa[i]) ⟨r,a3⟩ with
    ⟨a4,j,o,x⟩ | ⟨s,v,h1,h2,hg1,hg2,x⟩
   ·have a6:FC ⟨a4,Fc j⟩^m=r:=Fh Hk x;rw[<- a6];exact a7 a4 j o.1 o.2.1 o.2.2.1 o.2.2.2
   ·have a6:FC ⟨v,Fc h2⟩^m*(FC ⟨s,Fc h1⟩^m)⁻¹=r:=Fh Hk x;rw[<- a6,AY,B2,a7 v h2 hg2.1 hg2.2.1 hg2.2.2.1 hg2.2.2.2,a7 s h1 hg1.1 hg1.2.1 hg1.2.2.1 hg1.2.2.2,Zt,F8]
  rw[<- y];dsimp only [Cz,_j];refine Fu rfl fun g _=>?_
  have ae:(BO p K g r)^q=1:=by rw[<- Fn,hBq,FD]
  have a8:((θ.coeff g:E2):Fi q)=(((b.coeff g).val:E3):Fi q):=by
   have h1:((θ.coeff g:E2):Fi q)=e.val.coeff g:=by simpa [G3] using Fh (fun f:Fs (Fi q) (Fi p)ˣ=>f.coeff g) af
   have h2:(((b.coeff g).val:E3):Fi q)=e.val.coeff g:=by
    have h:=Fh (fun f:Fs (Fi q) (Fi p)ˣ=>f.coeff g) d;rw[G3] at h
    rwa[show Ic (Gl q (by omega:n≠0)) (Fi q) (b.coeff g)=
     (((b.coeff g).val:E3):Fi q) by
     conv_lhs=>rw[<- Gv (b.coeff g)];exact FX _ _] at h
   exact h1.trans h2.symm
  obtain⟨k,hk⟩:=(Hs (θ.coeff g - ((b.coeff g).val:E2)) q).mp
   (by rw[Vz,IW,a8,K_])
  rw[show θ.coeff g=((b.coeff g).val:E2)+(q:E2)*k by linear_combination hk,Rn,GZ,Mn,GZ,ae,Y2,F8]
end Main
end
lemma DL {p q s:E3} (t:3<=q) (v:4*q^2<=p)
  (r:s<=p/q^2*(q-1)) {M:E0} (l:(q:E0)^(p-1)<=M) :
  (24*2^(q-1):E0)^p*M^((q-1)*s) < M^p:=by
 have b:(2:E0)<=q:=by exact_mod_cast (show 2<=q by omega)
 have a:(2:E0)^(p-1)<=M:=(JR (by norm_num) b _).trans l
 have n:1<=M:=(NC (by norm_num:(1:E0)<=2)).trans a
 have m:(24*2^(q-1):E0)^q < M:=by
  calc
   _<=((2:E0)^5*2^(q-1))^q:=by gcongr;norm_num
   _ < (2:E0)^(p-1):=by
    rw[<- G0,<- FE]
    apply pow_lt_pow_right₀ (by norm_num)
    have h:(5+(q-1))*q+1 < p:=by
     rw[show 5+(q-1)=q+4 by omega]
     nlinarith
    omega
   _<=_:=a
 let k:=p/q^2;have f:k*q^2<=p:=J9 _ _
 have e:(q-1)*s<=k*(q-1)^2:=by rw[sq,<- F0,Ft k,F0];exact Ga _ r
 have o:(q-1)*s<=p:=e.trans ((Ga k
  (H3 (Xn q 1) 2)).trans f)
 have d:p<=q*(p-(q-1)*s):=by
  have w:q*((q-1)*s)<=(q-1)*p:=by
   calc
    _<=q*(k*(q-1)^2):=Ga _ e
    _=(q-1)*(k*q*(q-1)):=by ring
    _<=(q-1)*(k*q*q):=by gcongr;omega
    _<=_:=by rw[F0 k,<- sq];exact Ga _ f
  rw[YZ]
  have u:(q-1)*p+p=q*p:=by rw[<- Vs,show (q-1).succ=q by omega]
  omega
 have i:0 < p-(q-1)*s:=by
  by_contra! h
  rw[O7 h,mul_zero] at d;nlinarith
 have c:=pow_lt_pow_left₀ m (by positivity) i.ne'
 rw[<- FE] at c
 have g:(1:E0)<=24*2^(q-1):=one_le_mul_of_one_le_of_one_le
  (by norm_num) (NC (by norm_num))
 have j:=SC ((KT g d).trans_lt c)
  (Jm (by linarith:0 < M) ((q-1)*s))
 rwa[<- G0,FH o] at j
section
open NumberField IsCMField
variable {K:Type*} [Field K] [Fo K] [Gz K]
lemma Bq (b:K →ₐ[E1] E4) (a:EZ K) :
  ‖_u b (E9 K a)‖=‖_u b a‖:=by
 change ‖b.toRingHom (Ge K (a:K))‖=‖b.toRingHom (a:K)‖;rw[complexEmbedding_complexConj,Complex.norm_conj]
set_option maxHeartbeats 1200000 in
lemma Eu {l:Type*} [Fintype l] (d:K →ₐ[E1] E4) {x:E2} (g:8<=‖(x:E4)‖+1)
  {p:E3} (m:0 < p) (w:l->E3) (y:∑ i,w i<=p)
  (z:l->EZ K) (e:∀ c:K →ₐ[E1] E4,∀ i,‖_u c (z i)‖=1)
  {D a b:EZ K} (o:D=∏ i,((x:EZ K)-z i)^w i)
  (v:D*b^p=E9 K D*a^p)
  (f:b^p ∣ E9 K D) :
  D≠0/\b≠0/\(∀ c:K →ₐ[E1] E4,‖_u c a / _u c b‖=1) /\
  (∏ c:K →ₐ[E1] E4,‖_u c b‖)^p<=(‖(x:E4)‖+1)^(Fl E1 K*∑ i,w i) /\
  ∃ r:E4,r^p=1/\‖_u d a / _u d b - r‖<=12/(‖(x:E4)‖+1):=by
 let j:=E9 K
 have k:D≠0:=by rw[o];apply JN.mpr;intro i _;apply Gb;intro h;have q:=Fh (_u d) (sub_eq_zero.mp h);rw[G8] at q;rw[q,e] at g;norm_num at g
 have n:j D≠0:=(Gm _ j.injective).mpr k
 have u:b≠0:=by rintro rfl;rw[LY m.ne',Te] at f;exact n f
 have t (c:K →ₐ[E1] E4) :
   (_u c a / _u c b)^p=_u c D / _u c (j D):=by
  rw[Pm,div_eq_div_iff (Gb _ ((Gm _ (BC c)).mpr u))
   ((Gm _ (BC c)).mpr n),Ft,<- Fn,<- Fn,<- Ff,<- Ff]
  exact Fh (_u c) v.symm
 have s (c:K →ₐ[E1] E4):‖_u c a / _u c b‖=1:=by
  apply Ye (Go _) IF m.ne' |>.mp
  rw[<- Lx,t,Oj,Bq,SB (norm_ne_zero_iff.mpr
   ((Gm _ (BC c)).mpr k)),GM]
 refine⟨k,u,s,?_,?_⟩
 ·apply(DK n f).trans
  calc
   _<=∏ _:K →ₐ[E1] E4,(‖(x:E4)‖+1)^(∑ i,w i):=by
    apply N2 (fun _ _=>Go _);intro c _;rw[Bq,o,G4,Wg,<- J1];apply N2 (fun _ _=>Go _);intro i _;rw[Fn,Gj,G8,Lx]
    exact JR (Go _) ((P9 _ _).trans (by rw[e])) _
   _=_:=by rw[I4,<- FE,Ft];simp
 ·apply Ef m g (e d) (fun i=>(Bq d (z i)).trans (e d i)) w y (s d);rw[t,o,G4,G4,G4,<- Mc];apply Fu rfl;intro i _;simp only [Fn,Gj,G8,Pm,j]
end
lemma Es {r:E0} {m n:E3} (h:m<=n)
  (l:(m:E0) - 1<=r) (u:r<=m):|FV r n|<=1:=by
 induction m generalizing r n with
 | zero =>
  simp only [RP,Rf] at l u
  induction n with
  | zero=>simp
  | succ n ih =>
   have e:=Fh abs (_8 r n)
   rw[NT,NT,I1 (show 0 < (n:E0)+1 by positivity)] at e
   apply TK _ (show 0 < (n:E0)+1 by positivity)
   rw[e,F8]
   simpa using Jr (ih (Mo _))
    (show |r - n|<=(n:E0)+1 by rw[Xq];constructor <;> linarith)
    (Iz _) IF
 | succ m ih =>
  obtain _ | n:=n
  ·omega
  push_cast at l u
  have e:=R6 r (show 1<=n+1 by omega)
  rw[P2,GJ,Ring.choose_one_right,Nat.add_sub_cancel,Hv,LP,Hv] at e;have a:=Fh abs e
  rw[NT,NT,I1 (show 0 < (n:E0)+1 by positivity)] at a
  apply TK _ (show 0 < (n:E0)+1 by positivity)
  rw[a]
  have b:(m:E0)<=n:=by exact_mod_cast Nat.le_of_succ_le_succ h
  exact Jr (by rw[Xq];constructor <;> linarith)
   (ih (by omega) (by linarith) (by linarith)) (Iz _) (by positivity)
lemma DA {r t:E0} {m:E3} (l:(m:E0) - 1<=r) (u:r<=m)
  (g:|t|<=1/4) :
  |(1+t)^r - ∑ i∈Fm (m+1),FV r i*t^i|<=
   2* |t|^(m+1):=by
 have c:|t| < 1:=by linarith
 have f:t∈Vv (0:E0) 1:=by
  rw[Rl,RV,<- QY]
  exact MG (by norm_num) |>.mpr c
 have e:Xy (fun i=>FV r i*t^i) ((1+t)^r):=by
  simpa only [Qc,Ht,Tn,Qv,ML] using
   (Mb (a:=r)).hasSum f
 have d:=(Rm (Iz t) c).mul_left (|t|^(m+1));have b:=(UH (m+1)).mpr e;rw[<- Hc];refine(b.norm_le_of_bounded d ?_).trans ?_
 ·intro i;rw[Hc,NT,W5,Mj i,G0]
  exact TH (by positivity) (Es (by omega) l u)
 ·rw[Ft]
  exact FY ((Tg (by linarith:0 < 1 - |t|)).mpr
                    (by linarith)) (by positivity)
lemma Ep {q:E3} (b:Odd q) {w z:E0}
  (d:0<=z) (a:1/2<=z^q) (j:0<=w) :
  |w-z|<=2* |w^q - z^q|:=by
 have e:0 < q:=b.pos
 have c:1/2<=z^(q-1):=by
  rcases le_total z 1 with h | h
  ·exact a.trans (Qf d h (by omega))
  ·exact VV (by norm_num:(1:E0)/2<=1) (NC h)
 have g:1/2<=∑ i∈Fm q,w^i*z^(q-1-i):=by
  refine c.trans ?_
  simpa using P1 (f:=fun i=>w^i*z^(q-1-i))
   (fun i _=>by positivity) (Hm.mpr e)
 rw[<- Yb,NT,MP (by linarith:0<=∑ i∈Fm q,w^i*z^(q-1-i)),<- F0]
 exact PA (Iz _) (by linarith)
lemma DT {p q m:E3} (b:Odd q) (j:m+1<=p)
  (l:(m:E0) - 1<=(p:E0)/q) (u:(p:E0)/q<=m)
  {w t:E0} (f:|t|<=1/4) (n:(p:E0)*|t|<=1/2)
  (e:w^q=(1+t)^p - t^p) :
  |w - ∑ i∈Fm (m+1),FV ((p:E0)/q) i*t^i|<=
   4* |t|^(m+1):=by
 let z:=(1+t)^((p:E0)/q);have k:=abs_le.mp f
 have a:0<=1+t:=by linarith
 have d:z^q=(1+t)^p:=by
  unfold z
  rw[<- Real.rpow_mul_natCast a,Tt _ (by exact_mod_cast b.pos.ne'),LK]
 have o:1/2<=(1+t)^p:=by
  have:=Fv (neg_le_abs t) (FR (α:=E0) p)
  linarith [one_add_mul_le_pow (by linarith:-2<=t) p]
 have r:0<=w:=by
  apply b.strictMono_pow.le_iff_le.mp;rw[LY b.pos.ne',e]
  have c:=Qf (Iz t) (by linarith:|t|<=1)
   (show 1<=p by omega)
  rw[JT,<- W5] at c;linarith [WA (t^p)]
 have h:=Ep b (G2 a ((p:E0)/q)) (d.symm ▸ o) r;change |w - z|<=2* |w^q - z^q| at h;rw[d,e,sub_right_comm,K_,Rf,abs_neg,W5] at h
 have g:=Qf (Iz t) (by linarith:|t|<=1) j
 refine(abs_sub_le w z _).trans ?_
 unfold z at*
 linarith [DA l u f]
lemma Di {p q m:E3} (y:p.Prime) (k:q.Prime)
  (lt:q < p) (hm:0 < m) {a:E2} (r:a≠0) (b:E2) :
  1<=|(q:E0)^_c q m*((b:E0) - (a:E0)^m*
   ∑ i∈Fm (m+1),FV ((p:E0)/q) i*(a:E0)⁻¹^i)|:=by
 choose c hc hn using Dy y k lt;let D:=_c q m;let f (i:E3):=(q:E2)^(D - _c q i)*c i*a^(m-i)
 have d:StrictMono (_c q):=by
  intro i j e
  have l:=(MF (G6 i)
   (G6 j)).mpr (QK e.le) q
  exact Nat.add_lt_add_of_lt_of_le e l
 have v:(q:E2) ∣ ∑ i∈Fm m,f i:=by
  apply Lt;intro i o
  exact FL (FL
   (Gl _ (Pg (d (Hm.mp o))).ne') _) _
 have s:(q:E2) ∣ (q:E2)^D*b:=
  FL (Gl _ (by unfold D _c;omega)) _
 let z:=(q:E2)^D*b - ∑ i∈Fm (m+1),f i
 have u:z≠0:=by
  intro n;have g:=sub_eq_zero.mp n;rw[g,Kk] at s;have t:=(dvd_add_right v).mp s
  exact hn m (by simpa [f,D] using t)
 have n:(z:E0)=(q:E0)^D*((b:E0) - (a:E0)^m*
   ∑ i∈Fm (m+1),FV ((p:E0)/q) i*(a:E0)⁻¹^i):=by
  unfold z
  rw[Vz,QG,NK,IW,YC,NS,GR,GR];congr 1;apply FU rfl;intro i o;have h:i<=m:=Nat.le_of_lt_succ (Hm.mp o);have l:_c q i<=D:=d.monotone h
  unfold f
  push_cast
  rw[<- hc,Oo,Y5 _ (by exact_mod_cast k.ne_zero:(q:E0)≠0) l,
   Y5 _ (by exact_mod_cast r:(a:E0)≠0) h]
  have w:(q:E0)≠0:=by exact_mod_cast k.ne_zero
  have x:(a:E0)≠0:=by exact_mod_cast r
  field_simp
 rw[<- n];exact_mod_cast (show (1:E2)<=|z| from Int.add_one_le_of_lt (abs_pos.mpr u))
lemma EG {p q m:E3} (a:q.Prime) (b:3<=q) (f:5<=p)
  (g:m=p/q+1) (e:¬ q ∣ p) :
  4*q^_c q m < q^(p-1)/\2*p<=q^(p-1):=by
 have :Fact q.Prime:=⟨a⟩
 have l:=sub_one_mul_padicValNat_factorial_lt_of_ne_zero q (n:=m) (by rw[g];exact PD _)
 have d:=Ib (padicValNat q m.factorial) (show 2<=q-1 by omega)
 have j:=IP p q;have k:p % q≠0:=fun h=>e (S0 h);have c:=Ib (p/q) b
 have i:_c q m+2<=p-1:=by rw[_c,Tz _ a];omega
 constructor
 ·refine Ix ?_ (Hd a.pos i);rw[G0,Ft]
  exact J2 (by nlinarith) (Jm a.pos _)
 ·have h (n:E3) (h3:3<=n):2*n<=q^(n-1):=by
   induction n,h3 using PF with
   | base=>norm_num;nlinarith
   | succ n h ih =>
    rw[show n+1-1=n-1+1 by omega,Gu]
    nlinarith
  exact h p (by omega)
lemma DC {p q m:E3} (c:p<=q*m) {a x y:E2}
  (d:a≠0) (h:x-1=a^q) (e:x^p - y^q=1) :
  let A:=((x-1:E2):E0);let w:=(y:E0) / (a:E0)^p
  w^q=(1+A⁻¹)^p - (A⁻¹)^p/\A^m*w=((a^(q*m-p)*y:E2):E0):=by
 have b:(a:E0)≠0:=by exact_mod_cast d
 have i:(x:E0) - 1=(a:E0)^q:=by exact_mod_cast h
 have g:(x:E0)^p - (y:E0)^q=1:=by exact_mod_cast e
 dsimp;rw[h,NK];constructor
 ·have f:1+((a:E0)^q)⁻¹=(x:E0) / (a:E0)^q:=by
   field_simp;linarith
  rw[f,Pm,Pm,<- FE,<- FE,Ft p q,Oo,<- FE];field_simp;linarith
 ·push_cast;rw[Y5 _ b c,<- FE];ring
lemma B4 {p q:E3} (r:p.Prime) (b:q.Prime) (op:Odd p)
  (o:Odd q) (lt:q < p) {x y:E2} (hx:x≠0) (hy:y≠0)
  (e:x^p - y^q=1):(p:E2) ∣ y:=by
 by_contra h
 obtain⟨a,ha⟩:=B_ r o e h
 have g:3<=q:=by have:=b.two_le;rw[Io] at o;omega
 have j:5<=p:=by rw[Io] at op;omega
 let m:=p/q+1;have nd:=b.coprime_iff_not_dvd.mp ((HW b r).mpr lt.ne);obtain⟨hd,a0⟩:=EG b g j (show m=p/q+1 from rfl) nd;have bx:=(Qa r b op o lt hx hy e).1
 have v:a≠0:=by intro he;rw[he,LY b.ne_zero] at ha;omega
 have hA:x-1≠0:=by omega
 let A:=((x-1:E2):E0);let D:=(q:E0)^_c q m
 have hD:4*D < |A|:=by
  have s:4*q^_c q m < (x-1).natAbs:=by omega
  unfold A D
  exact_mod_cast (show (4:E2)*q^_c q m < |x-1| by rw[<- Ks];exact_mod_cast s)
 have hP:2*(p:E0)<=|A|:=by
  have s:2*p<=(x-1).natAbs:=by omega
  unfold A
  exact_mod_cast (show (2:E2)*p<=|x-1| by rw[<- Ks];exact_mod_cast s)
 have h5:(5:E0)<=p:=by exact_mod_cast j
 have d:0 < |A|:=by linarith
 have ht:|A⁻¹|<=1/4:=by rw[W7,Tg d];linarith
 have w:(p:E0)*|A⁻¹|<=1/2:=by rw[W7,<- Nz,OP d];linarith
 have hm:0 < m:=QE _
 have z:m+1<=p:=by
  have:=Ib (p/q) g;have:=J9 p q
  unfold m
  nlinarith
 have n:p<=q*m:=by
  unfold m
  rw[LW,F8];have:=IP p q;have:=PG p b.pos;omega
 have c:(0:E0) < q:=by exact_mod_cast b.pos
 have l:(m:E0)-1<=(p:E0)/q:=by
  rw[Wy c]
  unfold m
  push_cast;rw[Ue];exact_mod_cast J9 p q
 have u:(p:E0)/q<=m:=by rw[OP c,Ft];exact_mod_cast n
 obtain⟨ew,eb⟩:=DC n v ha e;have i:=DT o z l u ht w ew;have k:=Di r b lt hm hA (a^(q*m-p)*y);rw[<- eb,<- NS,NT,NT,I1 (Jm c _),W5] at k;have t:0 < D:=Jm c _
 have f:=k.trans (Fv
  (Fv i (OD d.le m)) t.le)
 change 1<=D*(|A|^m*(4* |A⁻¹|^(m+1))) at f;rw[W7,Oo,Gu _ m] at f;field_simp at f;linarith
lemma CE (p q:E3) (f:3<=q) (h:p^(q-1) ≡ 1 [MOD q^2]) :
  p % (q^2)=(p % q)^q % (q^2):=by
 let r:=p % q;let d:=p / q;have c:p=r+q*d:=(IP p q).symm
 have b (n:E3):∃ t:E3,p^(n+1)=
   r^(n+1)+(n+1)*r^n*q*d+q^2*t:=by
  induction n with
  | zero=>exact⟨0,by simpa using c⟩
  | succ n ih =>
   obtain⟨t,a⟩:=ih;refine⟨t*p+(n+1)*r^n*d^2,?_⟩;rw[Gu p (n+1),a,c];ring
 obtain⟨t,a⟩:=b (q-1)
 rw[FH (by omega:1<=q)] at a
 have e:=h.mul_right p
 rw[<- Gu,FH (by omega:1<=q),F7] at e
 apply e.symm.trans
 rw[a,show r^q+q*r^(q-1)*q*d+q^2*t=r^q+q^2*(r^(q-1)*d+t) by ring]
 exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
set_option maxHeartbeats 2000000 in
lemma Ev :
  (OA 59).all (fun q=>q < 3 || (OA q).all fun r =>
   (OA 4).all fun k =>
    let p:=r^q % (q^2)+q^2*k
    p<=q || p^(q-1) % (q^2) != 1 || (q^((p-1) % 128)*(q^128)^((p-1) / 128)) % (p^2) != 1)=true:=by
 decide+kernel
lemma Dm {p q:E3} (m:3<=q) (d:q < p) (j:p < 4*q^2)
  (e:p^(q-1) ≡ 1 [MOD q^2]) (f:q^(p-1) ≡ 1 [MOD p^2]) :
  59<=q:=by
 by_contra! h
 have i:p / q^2 < 4:=(LA (by positivity)).mpr j
 have b:=Mi.mp Ev q (Nr.mpr h);simp only [Bool.or_eq_true,decide_eq_true_eq] at b
 have g:=Mi.mp (b.resolve_left (by omega)) (p%q)
  (Nr.mpr (PG _ (by omega)))
 have k:=Mi.mp g (p/q^2) (Nr.mpr i)
 have a:p^(q-1) % (q^2)=1:=Eq.trans e (Hx (by nlinarith))
 have c:q^(p-1) % (p^2)=1:=Eq.trans f (Hx (by nlinarith))
 have l:q^((p-1) % 128)*(q^128)^((p-1) / 128)=q^(p-1):=by rw[<- FE,<- G0,IP]
 simp[l,<- CE p q m e,IP,d.not_ge,a,c] at k
def CI (q p:E3):E3:=let a:=q^128 % (p^2)
 (q^((p-1)%128)*(a^((p-1)/128%128)*(a^128 % (p^2))^((p-1)/128/128))) % (p^2)
lemma C1 (q p:E3):CI q p=q^(p-1) % (p^2):=by
 let a:=q^128 % (p^2)
 have h (b t:E3) :
   b^(t%128)*(b^128 % (p^2))^(t/128) ≡ b^t [MOD p^2]:=by
  apply((Nat.ModEq.refl _).mul ((Nat.mod_modEq (b^128) (p^2)).pow (t/128))).trans;rw[<- FE,<- G0,IP]
 exact((Nat.ModEq.refl _).mul (h a ((p-1)/128))).trans (h q (p-1))
set_option maxHeartbeats 8000000 in
lemma Et :
  (OA 59).all (fun q=>q < 5 || q%2 != 1 || (OA q).all fun r =>
   (OA 60).all fun k =>
    let p:=r^q % (q^2)+q^2*k
    p<=q || p^(q-1) % (q^2) != 1 || CI q p != 1)=true:=by
 decide+kernel
lemma Da {p q:E3} (l:5<=q) (f:Odd q) (d:q < p) (k:p < 60*q^2)
  (e:p^(q-1) ≡ 1 [MOD q^2]) (g:q^(p-1) ≡ 1 [MOD p^2]) :
  59<=q:=by
 by_contra! h
 have j:p / q^2 < 60:=(LA (by positivity)).mpr k
 have b:=Mi.mp Et q (Nr.mpr h);simp[Io.mp f,l.not_gt] at b
 have i:=b (p%q) (PG _ (by omega)) (p/q^2) j
 have a:p^(q-1) % (q^2)=1:=Eq.trans e (Hx (by nlinarith))
 have c:q^(p-1) % (p^2)=1:=Eq.trans g (Hx (by nlinarith))
 simp[C1,<- CE p q (by omega) e,IP,d.not_ge,a,c] at i
lemma _x {a b c:E2} (g:0 < a) (f:F_ a b)
  (h:a*b=c^2):∃ r:E2,a=r^2:=by
 obtain⟨r,d⟩:=UD f h
 exact⟨r,d.elim id (fun e=>by linarith [Wi r])⟩
lemma DD (x:E2):x^2 % 4=0\/x^2 % 4=1:=by rcases WP x with ⟨k,h⟩ | ⟨k,h⟩ <;> rw[h] <;> ring_nf <;> omega
lemma BA (x y:E2) (p:0 < x) (o:0<=y) (h:x^2 - 3*y^2=1) :
  ∃ a b:E2,0 < a/\0<=b/\a^2 - 3*b^2=1 /\((x=2*a^2 - 1/\y=2*a*b) \/
   (x % 4=2/\y=2*a*(a+2*b) - 1)):=by
 let s:Pell.Solution₁ 3:=VF 2 1 (by decide)
 have g:Pell.IsFundamental s:=by
  refine⟨by change(1:E2) < 2;decide,by change(0:E2) < 1;decide,?_⟩
  intro t ht;change 2<=t.x;omega
 let t:Pell.Solution₁ 3:=VF x y h;obtain⟨n,l⟩:=g.eq_pow_of_nonneg (a:=t) p o;obtain⟨k,c⟩:=Nat.even_or_odd' n;let r:=s^k
 have hr:0<=r.y:=by
  unfold r
  cases k with
  | zero=>simp
  | succ k=>exact(Wx g.x_pos g.2.1 k).le
 have e:=r.prop;refine⟨r.x,r.y,X1 g.x_pos k,hr,e,?_⟩;have j:x=(s^n).x:=Fh Zv l;have i:y=(s^n).y:=Fh Zw l
 have f:s^(2*k)=r*r:=by rw[Vr,FE,sq]
 rcases c with c | c
 ·left;rw[c,f,Ns] at j;rw[c,f,Nt] at i;constructor <;> linarith
 ·right;rw[c,Gu,f,Ns,Ns,Nt] at j;rw[c,Gu,f,Nt,Ns,Nt] at i;have v:s.x=2:=rfl;have sy:s.y=1:=rfl;rw[v,sy] at j i
  have u:Even (r.x*r.y):=by
   by_contra hn'
   have d:=HO.mp hn';obtain⟨m,hb⟩:=Int.odd_mul.mp d;have q:Odd (r.x^2):=m.pow;have z:Odd (r.y^2):=hb.pow;rw[Jw] at q z;omega
  obtain⟨w,hw⟩:=u;constructor
  ·have :x=2+4*(3*r.y^2+3*w):=by linarith
   omega
  ·linarith
lemma C2 {a b r:E2} (j:0 < a) (h:a^2 - 2*b^2=1)
  (e:a=r^2):a=1:=by
 by_contra hn
 have n:=DD r
 have l:a % 4=1:=by
  rw[<- e] at n
  have :Odd a:=by
   by_contra ho
   obtain⟨k,c⟩:=Nu.mp ho;rw[c] at h;ring_nf at h;omega
  rw[Jw] at this;omega
 obtain⟨k,c⟩:∃ k:E2,a=4*k+1:=⟨a/4,by omega⟩
 have g:F_ (a-1) (2*k+1):=by refine⟨-(k+1),2*k+1,?_⟩;rw[c];ring
 obtain⟨d,m⟩:=_x (by omega:0 < a-1) g
  (show (a-1)*(2*k+1)=b^2 by rw[c] at h ⊢;linarith)
 have f:(r-d)*(r+d)=1:=by linarith
 have o:=Nd.mp (M8 (show r-d ∣ 1 from ⟨_,f.symm⟩))
 have i:=Nd.mp (M8 (show r+d ∣ 1 from ⟨_,by rw[Ft,f]⟩))
 have :r=-1\/r=0\/r=1:=by omega
 rcases this with hr|hr|hr <;> rw[hr] at e <;> norm_num at e <;> omega
lemma DF {x m r:E2} (hx:0 < x) (h:2*x^2 - m^2=1)
  (hr:x=2*r^2 - 1):x=1:=by
 obtain⟨z,hz,hm⟩:∃ z:E2,z^2=m^2/\(2*x-z) % 4=1:=by
  have om:Odd m:=by
   by_contra hn
   obtain⟨k,j⟩:=Nu.mp hn;rw[j] at h;ring_nf at h;omega
  rw[Jw] at om
  by_cases e:(2*x-m) % 4=1
  ·exact⟨m,rfl,e⟩
  ·exact⟨-m,Zi _,by omega⟩
 let A:=2*x-z;let B:=z-x
 have hA:0 < A:=by
  unfold A
  by_contra! hn
  nlinarith [My (show 0<=z-2*x by omega) (show 0<=z+2*x by omega)]
 have eq:A^2 - 2*B^2=1:=by unfold A B;linarith
 obtain⟨k,j⟩:∃ k:E2,A=4*k+1:=⟨A/4,by unfold A;omega⟩
 have n:F_ (2*k+1) (A-1):=⟨2*k+1,-(k+1),by rw[j];ring⟩
 have e:(2*k+1)*(A-1)=B^2:=by rw[j] at eq ⊢;linarith
 obtain⟨a,g⟩:=_x (by omega:0 < 2*k+1) n e
 have t:A=2*a^2-1:=by omega
 have da:a ∣ B:=by
  have i:a^2 ∣ B^2:=⟨A-1,by rw[<- e,g]⟩
  exact(UE (by decide:2≠0)).mp i
 obtain⟨b,o⟩:=da
 have f:a≠0:=by intro y;rw[y] at g;norm_num at g;omega
 have u:b^2=A-1:=by apply Gx (Gb 2 f);rw[o,g] at e;linear_combination -e
 have v:Even b:=by
  by_contra hn
  have ob:Odd (b^2):=(HO.mp hn).pow;rw[Jw] at ob;omega
 obtain⟨d,i⟩:=v
 have c:a^2 - 2*d^2=1:=by rw[i] at u;linarith
 have q:x=A+B:=by unfold A B;ring
 rw[i] at o
 have prod:a*(a+d)=r^2:=by linarith
 have p:F_ a (a+d):=⟨a+2*d,-2*d,by linarith⟩
 have aa:|a|=1:=by
  rcases Pl f with hn | hn
  ·rw[abs_of_neg hn]
   obtain⟨w,l⟩:=_x (neg_pos.mpr hn) p.neg_left.neg_right
    (show -a*-(a+d)=r^2 by rwa[neg_mul_neg])
   exact C2 (b:=d) (neg_pos.mpr hn) (by rw[Zi];exact c) l
  ·rw[I1 hn];obtain⟨w,l⟩:=_x hn p prod;exact C2 hn c l
 have a2:a^2=1:=by rw[<- YJ,aa,GM]
 have s:d=0:=by nlinarith
 rw[s] at o;linarith
lemma Ca {x y m:E2} (j:0 < x) (i:0<=y)
  (h:x^2 - 3*y^2=1) (n:x=m^2):x=1:=by
 obtain⟨a,b,d,k,e,g⟩:=BA x y j i h
 rcases g with ⟨f,_⟩ | ⟨f,_⟩
 ·obtain⟨r,_,_,_,_,c⟩:=BA a b d k e
  rcases c with ⟨c,_⟩ | ⟨c,_⟩
  ·have:=DF (m:=m) d (by linarith) c
   rw[this] at f;linarith
  ·have l:a^2 % 4=0:=by rw[sq,VG,c];decide
   have:=DD m;omega
 ·have:=DD m;omega
lemma Ei {x y a:E2} (hx:0 < x) (hy:0<=y)
  (h:x^2 - 3*y^2=1) (ha:y=2*a^2-1):y=1:=by
 obtain⟨u,v,z,hv,e,he⟩:=BA x y hx hy h
 rcases he with ⟨_,n⟩ | ⟨_,n⟩
 ·rw[F0] at n;omega
 have prod:u*(u+2*v)=a^2:=by linarith
 have i:F_ u v:=⟨u,-3*v,by linarith⟩
 rcases WP u with ev | od
 ·obtain⟨k,hk⟩:=ev
  have ea:Even a:=by
   by_contra hn
   have q:Odd (a^2):=(HO.mp hn).pow;rw[<- prod,hk,Jw] at q;ring_nf at q;omega
  obtain⟨l,hl⟩:=ea
  have ck:F_ k v:=
   i.of_isCoprime_of_dvd_left ⟨2,by omega⟩
  have cp:F_ (k+v) k:=by
   obtain⟨s,t,ht⟩:=ck
   exact⟨t,s-t,by linear_combination ht⟩
  have hp:(k+v)*k=l^2:=by rw[hk,hl] at prod;linarith
  obtain⟨w,hw⟩:=_x (by omega:0 < k+v) cp hp
  obtain⟨c,d,j,hd,g,hf⟩:=BA (2*u+3*v) (u+2*v)
   (by omega) (by omega) (by linarith)
  rcases hf with ⟨_,b⟩ | ⟨_,b⟩
  ·have p:F_ c d:=⟨c,-3*d,by linarith⟩
   obtain⟨r,o⟩:=_x j p (show c*d=w^2 by linarith)
   have h3:=Ca j hd g o
   have h0:d=0:=by rw[h3] at g;nlinarith
   rw[h0] at b;linarith
  ·rw[F0] at b;omega
 ·have j:F_ u (u+2*v):=by
   simpa [Mj] using ((OJ.mpr od).mul_right i).add_mul_left_right 1
  obtain⟨r,o⟩:=_x z j prod;have f:=Ca z hv e o
  have m:v=0:=by rw[f] at e;nlinarith
  rw[f,m] at n;linarith
lemma EE {y x:E2} (p:2<=y) (e:y^3+1=x^2):y=2:=by
 have j:(y+1)*(y^2-y+1)=x^2:=by linarith
 have i:(3:E2) ∣ y+1:=by
  by_contra hn
  have n:Yn (3:E2):=by exact_mod_cast H0.mp Nat.prime_three
  have c:=(n.irreducible.coprime_iff_not_dvd.mpr hn).symm.add_mul_left_right (y-2)
  rw[show 3+(y+1)*(y-2)=y^2-y+1 by ring] at c
  obtain⟨b,f⟩:=_x (by nlinarith:0 < y^2-y+1) c.symm
   (by rw[Ft];exact j)
  have k:=YJ b
  rcases le_or_gt |b| (y-1) with h | h
  ·nlinarith [Iz b]
  ·have :y<=|b|:=by omega
   nlinarith
 obtain⟨s,q⟩:=i
 have g:(3:E2) ∣ x:=by
  apply(UE (by decide:2≠0)).mp
  refine⟨s*(3*s^2-3*s+1),?_⟩
  rw[<- e,show y=3*s-1 by omega]
  ring
 obtain⟨t,m⟩:=g
 have l:s*(3*s^2-3*s+1)=t^2:=by
  rw[show y=3*s-1 by omega,m] at e
  linarith
 have c:F_ s (3*s^2-3*s+1):=⟨3-3*s,1,by ring⟩
 obtain⟨a,o⟩:=_x (by omega:0 < s) c l
 have pos:0 < 3*s^2-3*s+1:=by nlinarith [Wi (2*s-1)]
 obtain⟨b,f⟩:=_x pos c.symm (show (3*s^2-3*s+1)*s=t^2 by rwa[Ft])
 have d:b≠0:=by intro h;rw[h] at f;linarith
 have:=Ei (x:=2*|b|) (y:=2*s-1) (a:=a)
  (by have:=abs_pos.mpr d;omega) (by omega) (by nlinarith [YJ b]) (by omega)
 omega
lemma Dd (a b:E2) (n:E3) :
  ∃ d:E2,a^(n+1) - b^(n+1)=
   (a-b)*(((n:E2)+1)*b^n+(a-b)*d):=by
 induction n with
 | zero=>exact⟨0,by simp⟩
 | succ n ih =>
  obtain⟨d,c⟩:=ih;refine⟨a*d+(n+1)*b^n,?_⟩;rw[Oe,Gu a (n+1),Gu b (n+1)];linear_combination a*c
lemma CX {q:E3} (f:q.Prime) (k:Odd q)
  {a b c:E2} (h:a^q - b^q=c^2) (s:F_ c a)
  (m:¬ (q:E2) ∣ c):∃ r:E2,a - b=r^2:=by
 have t:b<=a:=le_of_not_gt fun hlt=>by linarith [k.pow_lt_pow.mpr hlt,Wi c]
 obtain⟨d,e⟩:=Dd a b (q-1);rw[FH f.pos,Ms f.pos,Hv,XA,h] at e;have j:a-b ∣ c^2:=⟨_,e⟩;have g:=((H0.mp f).irreducible.coprime_iff_not_dvd.mpr m).symm;have l:=(s.pow_left).of_isCoprime_of_dvd_left j
 have p:F_ (a-b) b:=by
  obtain⟨u,v,n⟩:=l
  exact⟨u+v,v,by linear_combination n⟩
 have i:=(((g.pow_left).of_isCoprime_of_dvd_left j).mul_right
  (show F_ (a-b) (b^(q-1)) from p.pow_right)).add_mul_left_right d
 obtain⟨r,o⟩:=UD i e.symm
 exact⟨r,o.elim id (fun h'=>by linarith [Wi r])⟩
open Pell Solution₁ in
lemma CO (u y x:E2) (hu:1 < u) (hy:2<=y) (v:0 < x)
  (c:Even y) (he:y+1=u^2) (k:E3) (hk:k≠0)
  (e:x^2 - y*(y^k)^2=1):False:=by
 let s:Solution₁ y:=Solution₁.mk u 1 (by linarith)
 have hs:IsFundamental s:=by
  refine⟨hu,by change(0:E2) < 1;decide,?_⟩
  intro t z;change u<=t.x;have w:=y_ne_zero_of_one_lt_x z
  have o:1<=t.y^2:=by have:=RL w;omega
  nlinarith [t.prop,Fv o (show 0<=y by omega)]
 let t:Solution₁ y:=Solution₁.mk x (y^k) e
 obtain⟨n,hn⟩:=hs.eq_pow_of_nonneg (a:=t) v (OD (by omega) _)
 have b (m:E3):(s^(m+1)).x=(s^m).x*u+y*(s^m).y /\
   (s^(m+1)).y=(s^m).x+(s^m).y*u:=by
  rw[Gu,x_mul,y_mul];simp[s]
 have inv (m:E3):Odd (s^m).x/\((s^m).y % 2=(m:E2) % 2):=by
  have q:Odd u:=by
   by_contra h
   have f:Even (u^2):=(Nu.mp h).pow_of_ne_zero (by decide)
   rw[<- he] at f;exact HO.mpr c.add_one f
  induction m with
  | zero=>simp
  | succ m ih =>
   rw[(b m).1,(b m).2,Oe];refine⟨(ih.1.mul q).add_even (c.mul_right _),?_⟩;have g:=Jw.mp ih.1;rw[Int.add_emod,VG,Jw.mp q,g,ih.2];omega
 have p:(s^n).y=y^k:=by rw[<- hn];rfl
 have l:=(inv n).2;rw[p,YD.mp (c.pow_of_ne_zero hk)] at l
 obtain⟨m,rfl⟩:2 ∣ n:=by omega
 have r (j:E3):u ∣ (s^(2*j)).y:=by
  induction j with
  | zero=>simp
  | succ j ih =>
   rw[show 2*(j+1)=2*j+1+1 by omega,(b _).2,(b (2*j)).1]
   exact M7 (M7 (JH _ _) (Gp ih _)) (JH _ _)
 have i:F_ u y:=⟨u,-1,by linarith⟩
 have d:=(show F_ u (y^k) from i.pow_right).isUnit_of_dvd (by rw[<- p];exact r m)
 rcases Nd.mp d with h | h <;> omega
lemma DW {x y:E2} {q:E3} (m:q.Prime) (c:Odd q)
  (n:2<=x) (k:x^2 - y^q=1):Odd x/\Even y:=by
 have f:Odd x:=by
  by_contra hn
  have i:=Nu.mp hn;have l:=IsCoprime.add_one_sub_one_of_two_dvd (even_iff_two_dvd.mp i)
  obtain⟨⟨b,hb⟩,⟨a,ha⟩⟩:=MD l c
   (show (x+1)*(x-1)=y^q by linarith)
  have d:0 < a:=c.pow_pos_iff.mp (by omega)
  have g:a < b:=c.pow_lt_pow.mp (by omega)
  have h:(a.toNat:E2)^q+2 < (b.toNat:E2)^q:=by exact_mod_cast (gap (a:=a.toNat) (b:=b.toNat) (by omega) (by omega) m.two_le)
  rw[K6 d.le,K6 (by omega:0<=b)] at h
  omega
 refine⟨f,?_⟩
 by_contra hn
 have j:Odd (y^q):=(HO.mp hn).pow;have e:=(show Odd (x^2) from f.pow).sub_odd j;rw[k] at e;exact HO.mpr odd_one e
lemma EW {x y:E2} {q:E3} (d:q.Prime) (c:Odd q)
  (j:2<=x) (f:2<=y) (h:Even y) (e:x^2 - y^q=1) :
  (q:E2) ∣ x:=by
 by_contra hn
 have i:F_ x y:=⟨x,-(y^(q-1)),by
  rw[YF,<- Gu,FH d.pos];linarith⟩
 obtain⟨u,l⟩:=CX d c (b:=-1)
  (by rw[c.neg_pow,GM];linarith) i hn
 let v:=|u|
 have g:y+1=v^2:=by unfold v;rw[YJ];linarith
 have a:1 < v:=by have m:0<=v:=Iz _;nlinarith
 obtain⟨k,rfl⟩:=c;have:=d.two_le
 apply CO v y x a f (by omega) h g k (by omega)
 rw[HR y,FE,Hu] at e;exact e
lemma BF {x y t:E2} {q:E3} (l:q.Prime) (oq:Odd q)
  (j:5<=q) (hy:2<=y) (e:x^2 - y^q=1)
  (hd:(q:E2) ∣ x) (ht:x+1=2*t) (p:Odd t):False:=by
 have hc:F_ (2*(x-1)) t:=by
  have h2:=S5.mpr p;apply h2.mul_left;obtain⟨u,v,s⟩:=h2
  exact⟨-u,v+2*u,by linear_combination s - u*ht⟩
 obtain⟨⟨a,ha⟩,⟨b,hb⟩⟩:=MD hc oq
  (show 2*(x-1)*t=y^q by linear_combination e - (x-1)*ht)
 have i:(b^2)^q - a^q=(t-2)^2:=by rw[Hu,<- hb,<- ha];linarith
 have a1:F_ (t-2) (b^2):=by
  have k:F_ (t-2) t:=by
   obtain⟨u,v,s⟩:=S5.mpr p
   exact⟨-u,v+u,by linear_combination s⟩
  exact(k.of_isCoprime_of_dvd_right (show b ∣ t by rw[hb];exact Gl _ l.ne_zero)).pow_right
 have m:¬ (q:E2) ∣ t-2:=by
  intro d
  have h3:(q:E2) ∣ 3:=by
   rw[show (3:E2)=x - 2*(t-2) by omega]
   exact RH hd (Gp d _)
  have:=X2 (by decide:(0:E2) < 3) h3
  omega
 obtain⟨c,a0⟩:=CX l oq i a1 m
 have nz:a≠0:=by
  intro h;rw[h,LY l.ne_zero] at ha
  rw[show x=1 by omega] at e
  exact Gb q (show y≠0 by omega) (by linarith)
 have ea:Even a:=by
  by_contra hn
  have o:Odd (a^q):=(HO.mp hn).pow;rw[<- ha,Jw] at o;omega
 have r:2*b.natAbs<=a.natAbs:=by
  have hp:(b.natAbs:E2)^2 - a=(c.natAbs:E2)^2:=by simpa [YJ] using a0
  have hs:b.natAbs≠c.natAbs:=by intro h;rw[h] at hp;omega
  have a2:b.natAbs % 2=c.natAbs % 2:=by
   rw[YD] at ea
   have f (z:E2):z^2 % 2=z % 2:=by
    rw[sq,VG]
    rcases Int.emod_two_eq_zero_or_one z with h | h <;> rw[h] <;> decide
   have g:b^2 % 2=c^2 % 2:=by omega
   rw[f,f] at g;omega
  suffices (2:E2)*b.natAbs<=a.natAbs by exact_mod_cast this
  have lo:-(a.natAbs:E2)<=a:=by omega
  have hi:a<=(a.natAbs:E2):=by omega
  rcases Pl hs with h | h
  ·have g:(b.natAbs:E2)+2<=c.natAbs:=by omega
   nlinarith [sq_le_sq₀ (by omega:(0:E2)<=b.natAbs+2) (by omega:(0:E2)<=c.natAbs) |>.mpr g]
  ·have g:(c.natAbs:E2)+2<=b.natAbs:=by omega
   nlinarith [FY g (show 0<=(b.natAbs:E2)+c.natAbs by omega)]
 have g:=H3 r q;rw[F9,<- HU,<- HU,<- hb,<- ha] at g
 have w:32<=2^q:=Hd (n:=2) (by decide) j
 have:=(Ib t.natAbs w).trans g;rw[Jw] at p;omega
lemma EU (y x q:E3) (j:2<=y) (k:2<=x) (c:q.Prime)
  (a:Odd q) (i:y^q+1=x^2):q=3:=by
 by_contra hn
 have b:5<=q:=by have:=c.two_le;rw[Io] at a;omega
 have e:(x:E2)^2 - (y:E2)^q=1:=by
  have h:(y:E2)^q+1=(x:E2)^2:=by exact_mod_cast i
  linarith
 obtain⟨f,g⟩:=DW c a (by omega) e
 have d:=EW c a (by omega) (by omega) g e
 rw[Jw] at f
 by_cases h:Odd (((x:E2)+1) / 2)
 ·exact BF c a b (by omega) e d (by omega) h
 ·rw[Jw] at h
  exact BF c a b (x:=-(x:E2)) (y:=y) (t:=(-(x:E2)+1) / 2)
   (by omega) (by rwa[Zi]) (dvd_neg.mpr d) (by omega) (by rw[Jw];omega)
section
open Zsqrtd
lemma Ek (u:Ihˣ):(u:Ih)^4=1:=by
 have h:=(norm_eq_one_iff' (d:=-1) (by decide) (u:Ih)).mpr u.isUnit
 rw[norm_def] at h
 have a:(u:Ih).re=0\/(u:Ih).im=0:=by
  by_contra! e
  have c:=RL e.1;have b:=RL e.2;nlinarith
 rw[show 4=2*2 by rfl,FE,sq,sq]
 ext <;> simp only [re_mul,im_mul,re_one,im_one] <;>
  rcases a with e | e <;> rw[e] at h ⊢ <;> ring_nf at h ⊢ <;>
  first | assumption | nlinarith
lemma EV (z:Ih) {q:E3} (a:Odd q):z.re ∣ (z^q).re:=by
 obtain⟨k,rfl⟩:=a
 induction k with
 | zero=>simp
 | succ k ih =>
  obtain⟨d,b⟩:=ih
  rw[show 2*(k+1)+1=2*k+1+2 by omega,G0,sq,re_mul,im_mul,b]
  exact⟨d*(z*z).re - (z^(2*k+1)).im*(2*z.im),by ring⟩
lemma D5 (v:E2) (f:Even v) {m:E3} (d:Odd m) :
  ∃ a b:E2,Odd b/\((⟨1,v⟩:Ih)^m).re=1+v^2*a /\
   ((⟨1,v⟩:Ih)^m).im=v*b:=by
 obtain⟨k,rfl⟩:=d
 induction k with
 | zero=>exact⟨0,1,odd_one,by simp,by simp⟩
 | succ k ih =>
  obtain⟨a,b,e,c,g⟩:=ih
  refine⟨a - 1 - v^2*a - 2*b,b+(2*(1+v^2*a) - v^2*b),
   e.add_even ((even_two.mul_right _).sub ((f.pow_of_ne_zero (by decide)).mul_right _)),?_⟩
  rw[show 2*(k+1)+1=2*k+1+2 by omega,G0,sq]
  simp only [re_mul,im_mul,c,g];constructor <;> ring
lemma EI (v:E2) (e:Even v) {m:E3} (g:Odd m) (k:E3) :
  ∃ a b:E2,Odd a /\((⟨1,v⟩:Ih)^(2^(k+1)*m)).re=1+2^k*v^2*a /\
   ((⟨1,v⟩:Ih)^(2^(k+1)*m)).im=2^(k+1)*v*b:=by
 obtain⟨w,hw⟩:2 ∣ v:=even_iff_two_dvd.mp e
 induction k with
 | zero =>
  obtain⟨a,b,h,c,d⟩:=D5 v e g;refine⟨2*(a+2*w^2*a^2) - b^2,(1+v^2*a)*b,(even_two.mul_right _).sub_odd h.pow,?_⟩;rw[JT,Vr,FE,sq];simp only [re_mul,im_mul,c,d];rw[hw];constructor <;> ring
 | succ k ih =>
  obtain⟨a,b,f,c,d⟩:=ih;refine⟨a+2*(2^k*w^2*a^2 - 2^k*b^2),(1+2^k*v^2*a)*b,f.add_even (even_two.mul_right _),?_⟩
  rw[show 2^(k+1+1)*m=2^(k+1)*m*2 by ring,FE,sq]
  simp only [re_mul,im_mul,c,d];rw[hw];constructor <;> ring
lemma ER (v:E2) (l:Even v) {q:E3} (f:Odd q) (o:2<=q)
  (c:((⟨1,v⟩:Ih)^q).re=1):v=0:=by
 obtain⟨k,m,d,n⟩:=Nat.exists_eq_two_pow_mul_odd (show q - 1≠0 by omega)
 cases k with
 | zero =>
  rw[LX,F7] at n;rw[Io] at d f;omega
 | succ k =>
  obtain⟨a,b,e,h,i⟩:=EI v l d k
  rw[show q=2^(k+1)*m+1 by omega,Gu,re_mul,h,i] at c
  change(1+2^k*v^2*a)*1+-1*(2^(k+1)*v*b)*v=1 at c
  have j:(2:E2)^k*v^2*(a - 2*b)=0:=by linear_combination c
  have g:a - 2*b≠0:=by rw[Jw] at e;omega
  by_contra hne
  exact(GV (GV (Gb _ (by decide)) (Gb _ hne)) g) j
lemma ED (x y:E2) (b:Even x) {q:E3} (a:Odd q)
  (e:x^2+1=y^q):∃ z:Ih,z^q=⟨1,x⟩:=by
 let t:Ih:=⟨1,x⟩
 have d:F_ t (star t):=by obtain⟨w,g⟩:=b;refine⟨⟨1,-w⟩,⟨0,-w⟩,?_⟩;ext <;> simp[t,g];ring
 have c:t*star t=(y:Ih)^q:=by rw[<- norm_eq_mul_conj,<- NK,<- e];congr 1;simp[t,norm_def];ring
 obtain⟨z,u,f⟩:=exists_associated_pow_of_mul_eq_pow' d c;refine⟨z*(u:Ih)^q,?_⟩;rw[F9,<- FE];obtain⟨k,rfl⟩:=a
 rw[show (2*k+1)*(2*k+1)=4*(k*k+k)+1 by ring,Gu (u:Ih),FE (u:Ih),Ek,GM,F7]
 exact f
lemma ET (z:Ih) (x:E2) (n:Even x) {q:E3} (e:Odd q)
  (j:z^q=⟨1,x⟩):z.re=1/\Even z.im:=by
 have k:=EV z e;rw[j] at k;have l:=Nd.mp (M8 (show z.re ∣ 1 from k))
 have i:Even z.im:=by
  by_contra hn
  have m:=HO.mp hn
  have c:Odd z.re:=by rcases l with h | h <;> simp[h]
  have g:Even z.norm:=by rw[norm_def];exact(c.mul c).sub_odd ((odd_neg_one.mul m).mul m)
  have f:=g.pow_of_ne_zero (show q≠0 by rw[Io] at e;omega)
  change Even ((normMonoidHom z)^q) at f;rw[<- Fn,j] at f;change Even (1*1 - -1*x*x) at f
  exact HO.mpr (by simpa using
                   (n.mul_left x).one_add:Odd (1*1 - -1*x*x)) f
 refine⟨?_,i⟩
 rcases l with h | h
 ·exact h
 have d:(⟨1,-z.im⟩:Ih)=-z:=by ext <;> simp[h]
 obtain⟨a,b,_,c,_⟩:=D5 (-z.im) i.neg e;rw[d,e.neg_pow,j,re_neg] at c;change -1=1+(-z.im)^2*a at c;obtain⟨w,o⟩:=i;rw[o] at c
 have :4*(w^2*a)=(-2:E2):=by linear_combination -c
 omega
lemma EP (x y q:E3) (t:2<=x) (_hy:2<=y) (m:q.Prime) (i:Odd q)
  (eq:x^2+1=y^q):False:=by
 have b:=m.two_le
 have e:(x:E2)^2+1=(y:E2)^q:=by exact_mod_cast eq
 have c:Even (x:E2):=by
  by_contra hn
  obtain⟨k,l⟩:=HO.mp hn
  have n:Even (y:E2):=by
   by_contra h
   have j:Odd ((y:E2)^q):=(HO.mp h).pow;rw[<- e,l,Jw] at j;ring_nf at j;omega
  obtain⟨w,s⟩:=n
  have d:(4:E2) ∣ (y:E2)^q:=by
   apply QP _ (KM (y:E2) b)
   exact⟨w^2,by rw[s];ring⟩
  rw[<- e,l] at d;ring_nf at d;omega
 obtain⟨z,f⟩:=ED x y c i e;obtain⟨r,p⟩:=ET z x c i f
 have a:(⟨1,z.im⟩:Ih)=z:=by ext <;> simp[r]
 have o:=ER z.im p i b (by rw[a,f])
 rw[o] at a;have g:z=1:=a.symm;rw[g,GM] at f;have :(0:E2)=x:=Fh Zsqrtd.im f;omega
end
lemma Eo {a:E2} {q:E3} (h:a ≡ 1 [ZMOD q]) :
  a^q ≡ 1 [ZMOD (q:E2)^2]:=by
 obtain⟨t,d⟩:=Pz.mp h.symm
 have b (n:E3):∃ u:E2,a^n=1+n*(q:E2)*t+q^2*u:=by
  induction n with
  | zero=>exact⟨0,by simp⟩
  | succ n ih =>
   obtain⟨u,c⟩:=ih;refine⟨n*t^2+u*a,?_⟩;rw[Gu,c,d,Oe];ring
 obtain⟨u,c⟩:=b q
 exact(Pz.mpr ⟨t+u,by rw[c];ring⟩).symm
lemma CC {p q:E3} (j:p.Prime) (d:q.Prime) (c:p≠q)
  (g:Odd q) {x a:E2} (l:x - 1=(p:E2)^(q - 1)*a^q)
  (k:(q:E2)^2 ∣ x):(p:E2)^(q - 1) ≡ 1 [ZMOD (q:E2)^2]:=by
 have :Fact q.Prime:=⟨d⟩
 have m:F_ (p:E2) (q:E2):=by simpa [P7] using (HW j d).mpr c
 have b:(p:E2)^(q - 1)*(-a)^q ≡ 1 [ZMOD (q:E2)^2]:=by
  rw[g.neg_pow,Zs,<- l,Ia]
  simpa using k
 have i:(-a)^q ≡ -a [ZMOD q]:=by rw[<- QF,NK];exact XN _
 have f:=(Int.ModEq.pow_card_sub_one_eq_one d m).mul i;rw[F7] at f
 have h:=f.symm.trans (b.of_dvd (Gl _ (by decide)))
 have e:=(Eo h).mul_left ((p:E2)^(q - 1));rw[F8] at e;exact e.symm.trans b
lemma DH {p q:E3} (g:p.Prime) (e:q.Prime) (t:5<=q)
  (n:q < p) (bound:p < 4*q^2)
  (a:(p:E2) ≡ 1 [ZMOD q]\/(q:E2) ≡ 1 [ZMOD p])
  (s:(p:E2)^(q - 1) ≡ 1 [ZMOD (q:E2)^2]):False:=by
 have h:(p:E2) ≡ 1 [ZMOD q]:=by
  rcases a with h | h
  ·exact h
  ·have l:=Ia.mp h.symm
   have:=X2 (by omega:0 < (q:E2) - 1) l
   omega
 have f:=s.mul_right p
 rw[<- Gu,FH (by omega:1<=q),F7] at f
 obtain⟨k,i⟩:=Pz.mp ((Eo h).symm.trans f)
 have b:(p:E2) < 4*(q:E2)^2:=by exact_mod_cast bound
 have pos:0 < (q:E2)^2:=by positivity
 have v:1<=k:=by
  by_contra! hk'
  nlinarith
 have u:k < 4:=by
  by_contra! hk'
  nlinarith
 have op:=g.odd_of_ne_two (by omega)
 have j:=e.odd_of_ne_two (by omega)
 have o:Odd ((q:E2)^2):=(show Odd (q:E2) by exact_mod_cast j).pow
 rw[Jw] at o;rw[Io] at op
 have m:k=2:=by
  have :k=1\/k=2\/k=3:=by omega
  rcases this with h | h | h <;> rw[h] at i <;> omega
 have w:¬ 3 ∣ q:=by
  intro d
  rcases (X3 e).mp d with h | h <;> omega
 have r:(3:E2) ∣ p:=by
  rw[i,m]
  have c:(q:E2) % 3=1\/(q:E2) % 3=2:=by omega
  have div:=Int.emod_add_mul_ediv (q:E2) 3
  rcases c with h | h <;> rw[h] at div <;> rw[<- div] <;> ring_nf <;> omega
 rcases (X3 g).mp (show 3 ∣ p by exact_mod_cast r) with h | h <;> omega
lemma BQ (a b p:E3) (d:2<=a) (f:2<=b) (e:p.Prime) (op:Odd p)
  (c:a^p+1=b^2):a^p=8:=by
 have h:=EU a b p d f e op c;subst p
 have g:=EE (y:=a) (x:=b) (by omega) (by exact_mod_cast c)
 norm_num[show a=2 by omega]
lemma DY
  (a:∀ (p q:E3) (x y:E2),p.Prime->q.Prime->Odd p->Odd q->q < p ->x≠0->y≠0->x^p - y^q=1->(q:E2) ∣ x ->q^(p - 1)+q<=x.natAbs->q^(p - 1)<=(y+1).natAbs ->(p:E2) ∣ y/\5<=q/\(q:E2)^2 ∣ x /\((p:E2) ≡ 1 [ZMOD q]\/(q:E2) ≡ 1 [ZMOD p])/\p < 4*q^2) :
  ∀ x m y n:E3,2<=x->2<=m->2<=y->2<=n->x^m+1=y^n ->
   x^m=8/\y^n=9:=by
 apply ES EP BQ;intro p q x y c b op d lt h g e;have k:=AC c b op d lt h g e;obtain⟨l,i⟩:=Qa c b op d lt h g e;obtain⟨o,j,r,f,bound⟩:=a p q x y c b op d lt h g e k l i;obtain⟨⟨_,ha⟩,_⟩:=factors c op b d e o;exact DH c b j lt bound f (CC c b lt.ne' d ha r)
section
open NumberField IsCMField
lemma Dp {R:Type*} [CommRing R] {n t:E3} {x:E2}
  (e:n.Coprime t) {u v:R} (c:R →ₗ[E2] E2) (g:c u - c v=1)
  (h:(n:R)^2 ∣ (x:R)*(t*(u-v))):(n:E2)^2 ∣ x:=by
 have f:F_ (n:E2) (t:E2):=by simpa [P7] using e
 apply f.pow_left.dvd_of_dvd_mul_right;obtain⟨d,a⟩:=h;refine⟨c d,?_⟩;rw[<- IG,<- GJ,<- GJ,<- QO] at a;have b:=Fh c a;rw[Ur,Mm,Mm,Gj,g,Ht,GJ,GJ,F8,IG] at b;exact b
set_option maxHeartbeats 1200000 in
lemma Ea {K:Type*} [Field K] [Fo K] [Gz K]
  {l n:E3} [FQ l] [E8 {l} E1 K]
  (q:l.Prime) (r:Odd l) (u:n.Prime) (f:Odd n) (p:n.Coprime l)
  {z:EZ K} (i:Fj z l) {x:E2} (hx:(n:E2) ∣ x)
  {α:EZ K} {A:FZ (EZ K)}
  (he:(1-E9 K z)*α=(x:EZ K)-E9 K z)
  (cp:F_ α (l:EZ K)) (ha:E7 {α}=A^n) :
  (n:E2)^2 ∣ x:=by
 let j:=E9 K;let w:=_d l K;let y (e:Gal(K/E1)):=e⁻¹•z;let t:=2*l;let X:EZ K:=x;let D:=(∏ e,(1-X*y e)^w e)^t
 have h:(1-z)*α=1-(x:EZ K)*z:=by linear_combination -z*he+(1-α)*A6 i
 obtain⟨a,b,eq,v⟩:=D_ q r u f p i h cp ha;change D*b^n=j D*a^n at eq;change b ∣ j D at v
 have k:(n:EZ K) ∣ X:=by simpa using LZ (FP (EZ K)) hx
 have s:=B7 X y w t;have h2:=B7 X (j ∘ y) w t
 have hD:(n:EZ K) ∣ D-1:=by
  convert RH ((k.trans (Gl _ (by decide:2≠0))).trans s)
   (FL k (t*∑ e,w e*y e)) using 1
  unfold D
  ring
 have hj:(n:EZ K) ∣ j D - 1:=by simpa using LZ j hD
 have o:F_ (n:EZ K) (j D):=by
  obtain⟨d,g⟩:=hj
  exact⟨-d,1,by linear_combination g⟩
 have g:=Ex u p eq hD hj (o.of_isCoprime_of_dvd_right v)
 have hm:j D=(∏ e,(1-X*(j ∘ y) e)^w e)^t:=by simp only [D,X,Fn,G4,Gj,FD,Ff,G8,K4]
 rw[hm] at g;obtain⟨c,m⟩:=Cs q r i;apply Dp (f.coprime_two_right.mul_right p) c m
 convert RH ((Rk k 2).trans (RH s h2)) g using 1
 change X*((t:EZ K)*((∑ e,w e*y e)-(∑ e,w e*(j ∘ y) e)))=_
 unfold D
 ring
set_option maxHeartbeats 900000 in
lemma Cp {p q:E3} (a:p.Prime) (c:q.Prime) (op:Odd p) (d:Odd q)
  (f:p≠q) {x y:E2} (e:x^p-y^q=1) (r:(q:E2) ∣ x) (n:(p:E2) ∣ y) :
  (q:E2)^2 ∣ x:=by
 have :FQ p:=⟨a.ne_zero⟩;let K:=Kh p E1
 have :E8 {p} E1 K:=by
  have l:=HA p E1
  convert l using 1
  ·rfl
  ·exact M6 _ _
 have g:2 < p:=by have:=a.two_le;rw[Io] at op;omega
 have :Gz K:=Gd K (S:={p}) ⟨p,rfl,g⟩;have h:=(FK p E1 K).toInteger_isPrimitiveRoot;have s:=h.map_of_injective (E9 K).injective;obtain⟨⟨b,hb⟩,⟨u,hu⟩⟩:=factors a op c d e n
 have i:3<=q:=by have:=c.two_le;rw[Io] at d;omega
 have k:(p:E2)^2 ∣ x-1:=by
  rw[hb]
  exact FL (KM _ (by omega)) _
 obtain⟨α,o,m,A,j⟩:=AU a s (x:=(x:EZ K)) (u:=(u:EZ K))
  (q:=q) (by simpa using LZ (FP (EZ K)) k)
  (by simpa using Fh (FP (EZ K)) hu)
 exact Ea a op c d ((HW c a).mpr f.symm) h r o m j
lemma _5 {p q:E3} (b:p.Prime) (c:q.Prime) (op:Odd p)
  (a:Odd q) (lt:q < p) {x y:E2} (f:x≠0) (g:y≠0)
  (e:x^p-y^q=1):(q:E2)^2 ∣ x/\(p:E2)^2 ∣ y:=by
 have d:=AC b c op a lt f g e;have h:=B4 b c op a lt f g e
 exact⟨Cp b c op a lt.ne' e d h,
  dvd_neg.mp (Cp c b a op lt.ne (Aa op a e)
   (dvd_neg.mpr h) (dvd_neg.mpr d))⟩
lemma CS {p q:E3} (d:p.Prime) (f:q.Prime) (op:Odd p)
  (c:Odd q) (lt:q < p) {x y:E2} (g:x≠0) (h:y≠0)
  (e:x^p-y^q=1) :
  p^(q-1) ≡ 1 [MOD q^2]/\q^(p-1) ≡ 1 [MOD p^2]:=by
 obtain⟨i,j⟩:=_5 d f op c lt g h e;obtain⟨⟨a,ha⟩,_⟩:=factors d op f c e (B4 d f op c lt g h e)
 obtain⟨⟨b,hb⟩,_⟩:=factors f c d op (Aa op c e)
  (dvd_neg.mpr (AC d f op c lt g h e))
 constructor
 ·exact TE.mp (by push_cast;exact CC d f lt.ne' c ha i)
 ·exact TE.mp (by push_cast;exact CC f d lt.ne op hb (dvd_neg.mpr j))
end
section
open NumberField IsCMField
variable {K:Type*} [Field K] [Fo K]
set_option maxHeartbeats 900000 in
lemma DR {p q s t:E3} (u:3<=q) (hp:4*q^2<=p)
  (x:s+t<=p/q^2*(q-1)) {M:E0} (l:(q:E0)^(p-1)<=M)
  (hr:Fl E1 K=q-1) (f:K →ₐ[E1] E4) {a b c d:EZ K}
  (hb:b≠0) (r:d≠0)
  (hu:∀ e:K →ₐ[E1] E4,‖_u e a / _u e b‖=1)
  (y:∀ e:K →ₐ[E1] E4,‖_u e c / _u e d‖=1)
  (v:(∏ e:K →ₐ[E1] E4,‖_u e b‖)^p<=M^((q-1)*s))
  (w:(∏ e:K →ₐ[E1] E4,‖_u e d‖)^p<=M^((q-1)*t))
  {i:E4} (o:‖_u f a / _u f b - i‖<=12/M)
  (hc:‖_u f c / _u f d - i‖<=12/M):a*d=c*b:=by
 by_contra h
 have n:0 < M:=Ix (by positivity) l
 have g:=B9 f hb r h hu y;rw[hr] at g
 have z:‖_u f a / _u f b - _u f c / _u f d‖<=24/M:=by
  refine(norm_sub_le_norm_sub_add_norm_sub _ i _).trans ?_;rw[S_ i]
  convert OB o hc using 1
  ring
 have k:=g.trans (FY
  (FY z (by positivity)) (by positivity))
 rw[OE,OE,Wy n,F7] at k;have m:=JR n.le k p;rw[F9,F9 (∏ e:K →ₐ[E1] E4,‖_u e b‖)] at m
 have j:=Jr v w (by positivity) (by positivity)
 rw[<- G0,<- LW] at j
 exact(DL u hp x l).not_ge
  (m.trans (Fv j (by positivity)))
variable [Gz K]
set_option maxHeartbeats 1600000 in
lemma EC {p q:E3} [FQ q] [E8 {q} E1 K]
  (o:p.Prime) (g:q.Prime) (op:Odd p) (oq:Odd q) (a2:4*q^2<=p)
  {x:E2} (hx:(q:E0)^(p-1)<=‖(x:E4)‖+1)
  {z:EZ K} (hz:Fj z q)
  {α:EZ K} {A:FZ (EZ K)} (h:(1-z)*α=(x:EZ K)-z)
  (cp:F_ α (q:EZ K)) (ha:E7 {α}=A^p)
  {f:Type*} [Fintype f] (w:f->Gal(K/E1)->E3)
  (hi:∀ i,IntegralWeight q (w i))
  (hw:∀ i j,(∑ c,w i c)+(∑ c,w j c)<=p/q^2*(q-1))
  (d:let D:=fun i=>∏ c:Gal(K/E1),((x:EZ K)-(c⁻¹•z))^w i c
   ∀ i j,D i*E9 K (D j)=D j*E9 K (D i)->i=j) :
  Fa f<=p:=by
 classical
 have s:3<=q:=by have:=g.two_le;rw[Io] at oq;omega
 have lt:q < p:=by nlinarith
 have hc:=(HW o g).mpr lt.ne'
 have h8:8<=‖(x:E4)‖+1:=by
  apply VV _ hx
  have a1:(2:E0)<=q:=by exact_mod_cast g.two_le
  exact(by norm_num:(8:E0)<=2^3).trans ((JR (by norm_num) a1 3).trans
           (KT (by linarith) (by omega)))
 let j:=E9 K;let y (c:Gal(K/E1)):=c⁻¹•z;let D (i:f):=∏ c:Gal(K/E1),((x:EZ K)-y c)^w i c
 have m (i:f):∃ a b:EZ K,D i*b^p=j (D i)*a^p /\
   a^p ∣ D i/\b^p ∣ j (D i):=by
  obtain⟨u,v,n⟩:=hi i;exact C7 g oq o op hc hz h cp ha u v _ n
 choose a b n hd hf using m
 have hy (τ:K →ₐ[E1] E4) (c:Gal(K/E1)):‖_u τ (y c)‖=1:=by
  apply LD _ g.ne_zero
  unfold y
  rw[<- Fn,<- smul_pow',hz.pow_eq_one,smul_one,FD]
 have hs (i:f):∑ c,w i c<=p:=by
  refine(PH _ _).trans ((hw i i).trans ?_)
  exact(Ga _ (show q-1<=q^2 by nlinarith [Xn q 1])).trans (J9 _ _)
 let c:=(Kt (inferInstance:SF (K →+*E4))).toRatAlgHom;have e (i:f):=Eu c h8 o.pos (w i) (hs i) y hy rfl (n i) (hf i);choose ω a3 hclose using fun i=>(e i).2.2.2.2;have hr:=(OU q K).trans (I5 g)
 have l:F6 ω:=by
  intro i k a4;have h1:=(e i).2.2.2.1;have h2:=(e k).2.2.2.1;rw[hr] at h1 h2
  have h3:=DR s a2 (hw i k) hx hr c (e i).2.1 (e k).2.1
   (e i).2.2.1 (e k).2.2.1 h1 h2 (hclose i) (a4.symm ▸ hclose k)
  apply d i k;change D i*j (D k)=D k*j (D i);apply Gy (Gb p (GV (e i).2.1 (e k).2.1));rw[F9];have h4:=Fh (·^p) h3;rw[F9,F9] at h4;linear_combination j (D k)*b k^p*n i - j (D i)*b i^p*n k+j (D i)*j (D k)*h4
 let T:=XI p (1:E4)
 have a0:Fa f<=T.card:=by rw[<- GU,<- PI _ l];apply UB;intro r t;obtain⟨i,_,rfl⟩:=HP.mp t;exact(PX o.pos 1).mpr (a3 i)
 exact a0.trans ((Multiset.toFinset_card_le _).trans (X4 p 1))
end
section
open NumberField IsCMField IsCyclotomicExtension.Rat
variable {K:Type*} [Field K] [Fo K] [Gz K] {q:E3} [FQ q]
omit [IsCMField K] [NeZero q] in
lemma El {x:E2} (e:x≠0) {t:E3} {u v:EZ K}
  (h:(x:EZ K)^2 ∣ (x:EZ K)*(t*(u-v))) (c:EZ K →ₗ[E2] E2) :
  x ∣ (t:E2)*(c u-c v):=by
 rw[sq,mul_dvd_mul_iff_left (by exact_mod_cast e:(x:EZ K)≠0)] at h
 obtain⟨d,a⟩:=h;rw[<- GJ,<- QO] at a;have b:=Fh c a;rw[Ur,Mm,Gj,Ht,GJ] at b;exact⟨c d,b⟩
lemma DZ {a:Type*} [Fintype a] (x:E2) (y:a->EZ K)
  (b:∀ i,Fj (y i) q) (w:a->E3) :
  (x:EZ K)^2 ∣ (∏ i,((x:EZ K)-y i)^w i)^(2*q) -
   (1-(x:EZ K)*((2*q:E3)*∑ i,w i*E9 K (y i))):=by
 let j:=E9 K
 have c (i:a):((x:EZ K)-y i)^(2*q)=(1-(x:EZ K)*j (y i))^(2*q):=by
  have h:(x:EZ K)-y i=-y i*(1-(x:EZ K)*j (y i)):=by linear_combination -(x:EZ K)*A6 (b i)
  rw[h,F9,show (-y i)^(2*q)=1 by rw[FE,Zi,<- FE,Ft 2,FE,(b i).pow_eq_one,GM],F7]
 convert B7 (x:EZ K) (fun i=>j (y i)) w (2*q) using 2
 rw[<- He,<- He]
 exact Fu rfl fun i _=>by
  rw[Hu _ (w i),c,Hu _ (w i)]
variable [E8 {q} E1 K]
set_option maxHeartbeats 1800000 in
lemma Dn (hq:q.Prime) {z:EZ K} (o:Fj z q)
  (x:E2) (a b:Gal(K/E1)->E3)
  (hs:2*q*((∑ k,a k)+(∑ k,b k)) < x.natAbs)
  (he:let D:=fun w:Gal(K/E1)->E3=>∏ k,((x:EZ K)-(k⁻¹•z))^w k
   D a*E9 K (D b)=D b*E9 K (D a)) :
  ∀ k,let l:=(E_ q K).symm (-1)*k
    a k+b l=b k+a l:=by
 classical
 let j:=E9 K;let y (k:Gal(K/E1)):=k⁻¹•z;let D (w:Gal(K/E1)->E3):=∏ k,((x:EZ K)-y k)^w k;let S (w:Gal(K/E1)->E3):=∑ k,(w k:EZ K)*y k;let X:=(x:EZ K);let t:=2*q
 have p (k:Gal(K/E1)):Fj (y k) q:=
  o.map_of_injective (f:=FG Gal(K/E1) (EZ K) k⁻¹)
   (I0 _)
 have h1 (w:Gal(K/E1)->E3):X^2 ∣ D w^t - (1-X*(t*j (S w))):=by simp only [S,JI,Ff,FX];exact DZ x y p w
 have h2 (w:Gal(K/E1)->E3):X^2 ∣ j (D w)^t - (1-X*(t*S w)):=by
  have hj (r:EZ K):j (j r)=r:=Zh (complexConj_apply_apply K _)
  simpa only [Fn,Gj,FD,Ff,FX,X,G8,hj] using
   LZ j (h1 w)
 have hm (v w:Gal(K/E1)->E3) :
   X^2 ∣ (D v*j (D w))^t - (1-X*(t*(j (S v)+S w))):=by
  obtain⟨d,hd⟩:=h1 v;obtain⟨e,a0⟩:=h2 w;rw[F9]
  exact⟨d*j (D w)^t+(1-X*(t*j (S v)))*e+(t*j (S v))*(t*S w),
   by linear_combination j (D w)^t*hd+(1-X*(t*j (S v)))*a0⟩
 change D a*j (D b)=D b*j (D a) at he
 have h3:X^2 ∣ X*(t*((j (S a)+S b)-(j (S b)+S a))):=by
  have h4:=RH (hm a b) (hm b a);rw[he] at h4
  convert h4 using 1
  ring
 intro k;let n:=E_ q K;let l:=n.symm (-1)*k
 have inj:F6 y:=by
  intro u v h
  unfold y at h
  rw[F3 q K _ o.pow_eq_one,F3 q K _ o.pow_eq_one] at h
  exact Yc (n.injective (Hr (Mv _
   (o.pow_inj (Kg _) (Kg _) h))))
 have hj:j (y l)=y k:=by
  have :Td (Fi q):=L6.mpr hq.ne_one;have :FQ (n k⁻¹).val:=⟨(n k⁻¹).ne_zero⟩
  have hn:n l⁻¹=-n k⁻¹:=by simp[l]
  apply Gy ((p l).ne_zero hq.ne_zero);rw[show j (y l)*y l=1 from A6 (p l)];have hw (u:Gal(K/E1)):y u=z^(n u⁻¹).val.val:=F3 q K _ o.pow_eq_one;rw[hw,hw,hn,MO,KQ,<- G0,K7 (Kg _).le,o.pow_eq_one]
 obtain⟨c,hc⟩:=A_ hq (p k)
 have m (w:Gal(K/E1)->E3) (g:Gal(K/E1)->EZ K) (hg:∀ i,Fj (g i) q)
   (gi:F6 g) (i:Gal(K/E1)) (hi:g i=y k) :
   c (∑ u,(w u:EZ K)*g u)=w i:=by
  rw[JI,GN i]
  ·rw[<- GJ,Mm,hc _ (hg i),N6 hi,GJ,F8]
  ·intro u _ hu;rw[<- GJ,Mm,hc _ (hg u),OC (fun h=>hu (gi (h.trans hi.symm))),Uq]
  simp
 have s (w:Gal(K/E1)->E3):c (j (S w))=w l:=by
  simp only [S,JI j,Ff j,FX j]
  exact m w (j ∘ y) (fun i=>(p i).map_of_injective j.injective)
   (j.injective.comp inj) l hj
 have hw (w:Gal(K/E1)->E3):c (S w)=w k:=m w y p inj k rfl
 have h5:=El (x:=x) (by omega) h3 c
 rw[IT,IT,s,s,hw,hw] at h5;have bound (w:Gal(K/E1)->E3) (u:Gal(K/E1)):w u<=∑ v,w v:=P1 (f:=w) (fun _ _=>Mo _) (Fx u);have h6:=bound a k;have h7:=bound b k;have h8:=bound a l;have h9:=bound b l
 have ht:0 < t:=Lh (by decide) hq.pos
 change a k+b l=b k+a l
 by_contra h
 have hh:=JF h5 (GV (by exact_mod_cast ht.ne') (by omega))
 rw[TW,Ja] at hh
 exact hs.not_ge (hh.trans (Ga t (by omega)))
end
section
open NumberField IsCMField IsCyclotomicExtension.Rat
lemma D6 {p q:E3} (b:3<=q) (c:4*q^2<=p) :
  2*q*p+1 < q^(p-1):=by
 have h:6<=p:=by nlinarith
 have a (n:E3) (hn:6<=n):2*n*n+1 < 3^(n-1):=by
  induction n,hn using PF with
  | base=>decide
  | succ n hn ih =>
   rw[show n+1-1=n-1+1 by omega,Gu]
   nlinarith
 exact(Nat.add_le_add_right (Ib p (Ga 2
  (show q<=p by nlinarith))) 1).trans_lt
  ((a p h).trans_le (H3 b _))
set_option maxHeartbeats 1200000 in
lemma D8 {p q:E3} (n:p.Prime) (d:q.Prime) (op:Odd p) (g:Odd q)
  (f:4*q^2<=p) {x y:E2} (r:x≠0) (o:y≠0) (e:x^p-y^q=1)
  {K:Type*} [Field K] [Fo K] [FQ q] [E8 {q} E1 K]
  {m:Type*} [Fintype m] (w:m->Gal(K/E1)->E3)
  (hi:∀ i,IntegralWeight q (w i))
  (t:∀ i j,(∑ a,w i a)+(∑ a,w j a)<=p/q^2*(q-1))
  (c:∀ i j,(∀ a,let s:=(E_ q K).symm (-1)*a
   w i a+w j s=w j a+w i s)->i=j) :
  Fa m<=p:=by
 have b:3<=q:=by have:=d.two_le;rw[Io] at g;omega
 have lt:q < p:=by nlinarith
 have :Gz K:=Gd K (S:={q}) ⟨q,rfl,b⟩;have k:=(FK q E1 K).toInteger_isPrimitiveRoot;obtain⟨α,h,cp,A,u⟩:=Cb n d op g lt r o e k;rw[<- YE] at h;have hb:=(Qa n d op g lt r o e).2
 have v:q^(p-1)<=(-y).natAbs+1:=by omega
 have l:(q:E0)^(p-1)<=‖((-y:E2):E4)‖+1:=by
  rw[Nk]
  exact_mod_cast (show (q:E2)^(p-1)<=|-y|+1 by
   rw[<- Ks]
   exact_mod_cast v)
 apply EC n d op g f l k h cp u w hi t;intro D i j he;apply c i j;apply Dn d k (-y) (w i) (w j) _ he
 have z:=(t i j).trans ((Ga (p/q^2)
  (show q-1<=q^2 by nlinarith [Xn q 1])).trans (J9 _ _))
 exact(Ga (2*q) z).trans_lt (by have:=D6 b f;omega)
end
section
open NumberField IsCMField IsCyclotomicExtension.Rat
variable {K:Type*} [Field K] [Fo K] [E8 {3} E1 K] [Gz K]
omit [IsCyclotomicExtension {3} E1 K] in
lemma Cv {z:EZ K} (b:Fj z 3) :
  E9 K z≠z:=by
 intro h;have a:=A6 b;rw[h,<- sq] at a
 exact(by decide:¬3 ∣ 2) (b.dvd_of_pow_eq_one _ a)
lemma Bt (b:K →ₐ[E1] E4) {z:EZ K} (k:Fj z 3)
  {u:EZ K} (l:u≠0):1<=‖_u b u‖:=by
 classical
 let j:=E9 K;let g:=(b.toRingHom.comp (Ge K).toRingHom).toRatAlgHom;have d (a:EZ K):_u g a=_u b (j a):=rfl
 have c:b≠g:=by intro e;apply Cv k;exact BC b ((d z).symm.trans (Fh (fun f=>_u f z) e.symm))
 have e:({b,g}:HK (K →ₐ[E1] E4))=FN:=by
  apply Mh (Mu _);rw[Mf c];have i:=OU 3 K
  simpa [i] using (show
   YQ 3<=2 by decide)
 have h:1<=∏ m:K →ₐ[E1] E4,‖_u m u‖:=by rw[AQ];exact_mod_cast T0 (L2.mpr l)
 rw[<- e,NN c,d,Bq] at h;nlinarith [Go (_u b u)]
open scoped Classical in
omit [IsCMField K] in
lemma D2 :
  IntegralWeight 3 (fun c:Gal(K/E1)=>if c=1 then 1 else 0):=by
 let b:=E_ 3 K;let j:=b.symm (-1)
 have h:(b 1).val=(b j).val+(b j).val:=by
  simp only [j,FD,Gf,JV,MO]
  decide
 have k:(fun c:Gal(K/E1)=>if c=1 then 1 else 0)=_S 3 j j:=by
  funext c
  have g:c=1\/c=j:=by
   have f:∀ a:(Fi 3)ˣ,a=1\/a=-1:=by decide
   rcases f (b c) with ha|ha
   ·exact Nb (b.injective (ha.trans (FD b).symm))
   ·exact KC (b.injective (ha.trans (b.apply_symm_apply _).symm))
  have d:j≠1:=fun h1=>by
   have :(-1:(Fi 3)ˣ)=1:=(b.apply_symm_apply _).symm.trans ((Fh b h1).trans (FD _))
   exact(by decide:(-1:(Fi 3)ˣ)≠1) this
  have l:_d 3 K j=2:=by
   change(b (b.symm _)).val.val=_;rw[b.apply_symm_apply]
   decide
  have e:_d 3 K 1=1:=by
   unfold _d
   rw[FD]
   decide
  have i:j*j=1:=b.injective (by simp[j])
  rcases g with rfl | rfl <;> simp[_S,l,e,d,i]
 rw[k];exact BW h
open scoped Classical in
lemma Ej {p:E3} (k:p.Prime) (op:Odd p) (lt:3 < p)
  {x y:E2} (t:x≠0) (q:y≠0) (e:x^p-y^3=1)
  {z:EZ K} (f:Fj z 3) :
  ∃ a b u:EZ K,-(y:EZ K)-z=u*a^p /\
   -(y:EZ K)-E9 K z=u*b^p:=by
 obtain⟨α,h,w,A,o⟩:=Cb k (by decide) op (by decide) lt t q e f
 rw[<- YE] at h;obtain⟨r,s,hw⟩:=D2 (K:=K)
 obtain⟨a,b,n,m,_⟩:=C7 (by decide) (by decide) k op
  ((HW k (by decide)).mpr lt.ne') f h w o r s _ hw
 have c:(∏ d:Gal(K/E1),(((-y:E2):EZ K)-d⁻¹•z)^(if d=1 then 1 else 0:E3))=
   -(y:EZ K)-z:=by
  rw[Lz 1]
  ·simp
  ·intro d _ g;simp[g]
  simp
 rw[c,Gj,NW,G8] at n;rw[c] at m;obtain⟨u,i⟩:=m
 have l:-(y:EZ K)-z≠0:=by
  intro hh;have j:=(sub_eq_zero.mp hh).symm
  exact Cv f (by rw[j,NW,G8])
 have v:=N8 (i ▸ l:a^p*u≠0);refine⟨a,b,u,i.trans (Ft _ _),Gy v ?_⟩;rw[<- n,i];ring
end
lemma C5 {u:E4} (e:‖u‖=1) {p:E3}
  (b:2<=p) (h:(p:E0)*‖u-1‖<=1/2) :
  ‖u-1‖<=‖u^p-1‖:=by
 have c (i:E3):‖u^i-1‖<=(i:E0)*‖u-1‖:=by rw[<- QN,HF];apply FY _ (Go _);apply(Ny _ _).trans;simp[Lx,e]
 have a:‖(∑ i∈Fm p,u^i)-(p:E4)‖<=(p:E0)*(1/2):=by
  have d:(p:E4)=∑ _∈Fm p,(1:E4):=by simp
  rw[d,<- GX];apply(Ny _ _).trans
  calc
   _<=∑ _∈Fm p,(1/2:E0):=by
    apply H5;intro i f;apply(c i).trans
    exact(FY (TM.mpr (Hm.mp f).le)
     (Go _)).trans h
   _=_:=by simp
 rw[<- QN,HF];apply PA (Go _);rw[S_] at a;have:=(NU (p:E4) (∑ i∈Fm p,u^i)).trans a;rw[LM] at this
 linarith [show (2:E0)<=p by exact_mod_cast b]
lemma EQ {a b:E4} {p:E3} (e:2<=p) (l:‖a‖=‖b‖)
  (i:1<=‖a-b‖) (o:‖a-b‖<=2) (n:4*(p:E0)<=‖b‖)
  (j:‖a^p-b^p‖<=2):False:=by
 have k:(2:E0)<=p:=by exact_mod_cast e
 have c:0 < ‖b‖:=by linarith
 have d:=norm_pos_iff.mp c
 have f:‖a/b‖=1:=by rw[Oj,l,SB c.ne']
 have h:(p:E0)*‖a/b-1‖<=1/2:=by rw[Ud d,Oj,<- X_,OP c];nlinarith
 have g:=C5 f e h;rw[Ud d,Pm,Ud (Gb _ d),Oj,Oj,Lx,WT c (Jm c _)] at g
 have m:‖b‖^2<=‖b‖^p:=KT (by linarith) e
 nlinarith [FY i (Jm c p).le,FY j c.le]
lemma EL {p:E3} (c:36<=p) {x y:E2} (h:3^(p-1)<=x.natAbs)
  (e:x^p-y^3=1):2*(4*p)^p+1<=y.natAbs:=by
 have f (n:E3) (hn:36<=n):(16*n)^3<=3^(n-1):=by
  induction n,hn using PF with
  | base=>decide
  | succ n hn ih =>
   rw[show n+1-1=n-1+1 by omega,Gu 3 (n-1)]
   have a:=H3 (show 3*(n+1)<=4*n by omega) 3
   nlinarith [Mo (n^3)]
 have a:=H3 ((f p c).trans h) p
 have d:x.natAbs^p<=(y.natAbs+1)^3:=by
  have b:x.natAbs^p<=y.natAbs^3+1:=by rw[<- HU,<- HU];omega
  nlinarith [Mo y.natAbs,Mo (y.natAbs^2)]
 rw[Hu] at a
 have b:(16*p)^p<=y.natAbs+1:=Th (by decide:3≠0) (by omega)
  (a.trans d)
 have g:4<=4^p:=by simpa using Hd (by decide:0 < 4) (show 1<=p by omega)
 rw[show 16*p=4*(4*p) by ring,F9] at b
 have i:0 < (4*p)^p:=by positivity
 nlinarith
section
open NumberField IsCyclotomicExtension.Rat Polynomial
variable {q:E3} [Fact q.Prime] {L:Type*} [Field L] [Fo L]
  [FQ (q-1)] [E8 {q-1} E1 L]
set_option maxHeartbeats 800000 in
lemma Cx {m:L} (a:Fj m (q-1)) :
  ∃ (e:EZ L →+*Fi q) (χ:KU (Fi q) (EZ L)) (u:(Fi q)ˣ),
   (∀ x,e (χ x)=x⁻¹)/\χ u=a.toInteger:=by
 obtain⟨g,n⟩:=Lq (α:=(Fi q)ˣ);rw[Fk,Jb,Lj] at n
 have c:Fj (g:Fi q) (q-1):=by rw[<- n,<- UO];exact Sa _
 have :FQ ((q-1:E3):Fi q):=by
  have o:=(IC:q.Prime).one_lt
  exact⟨fun h=>(by rw[Gi] at h
                   exact(GD (by omega) (by omega)) h)⟩
 let B:=a.integralPowerBasis
 have s:aeval (g:Fi q) (minpoly E2 B.gen)=0:=by rw[show B.gen=a.toInteger from a.integralPowerBasis_gen,<- minpoly.algebraMap_eq (A:=E2) (Fg (EZ L) L),show algebraMap (EZ L) L a.toInteger=m from rfl,<- cyclotomic_eq_minpoly a (NeZero.pos _),aeval_def,<- eval_map,VU,map_cyclotomic_int];exact(isRoot_cyclotomic_iff.mpr c)
 let e:=(B.lift (g:Fi q) s).toRingHom
 have j:e a.toInteger=g:=by rw[<- a.integralPowerBasis_gen];exact B.lift_gen _ s
 have b:=a.toInteger_isPrimitiveRoot
 obtain⟨χ,f,r⟩:=CF e (z:=a.toInteger)
  (by rw[Lj];exact b) (by rw[Lj,j];exact c)
 refine⟨e,χ,g⁻¹,f,?_⟩
 have l:χ (g⁻¹:(Fi q)ˣ)^(q-1)=1:=by rw[Lj] at r;rw[<- r,<- Kl,JM,MS]
 obtain⟨i,p,d⟩:=b.eq_pow_of_pow_eq_one l
 have k:(g:Fi q)^i=g:=by rw[<- j,<- Fn,d,f,j,Units.val_inv_eq_inv_val,W9]
 rw[<- d,<- pow_mod_orderOf,show IB a.toInteger=q-1 from b.eq_orderOf.symm,Hx p]
 by_cases o:1 < q-1
 ·rw[c.pow_inj p o (k.trans (JT _).symm),JT]
 ·have h:q-1=1:=by omega
  rw[h,JT] at l
  exact(d.trans l).trans (by simpa [h] using b.pow_eq_one.symm)
end
section
open NumberField IsCyclotomicExtension.Rat
section
variable {G R:Type*} [Group G] [Fintype G] [CommRing R] (χ:G →* R)
def _s (v:G->E3):R:=∑ a,χ a*(v a:R)
lemma Cu (v:G->E3) (a:G) :
  _s χ (fun b=>v (b*a))=χ a⁻¹*_s χ v:=by
 unfold _s
 rw[GR];symm;rw[<- QU (QX a)];apply FU rfl;intro b _;change χ a⁻¹*(χ (b*a)*_)=_;rw[Ff,<- F0,L3,<- Ff,Ly,FD,F8];rfl
end
variable {q:E3} [Fact q.Prime] {K:Type*} [Field K] [Fo K]
  [E8 {q} E1 K]
  {R:Type*} [CommRing R] [VR R] [ND R]
set_option maxHeartbeats 900000 in
lemma C6 (l:2 < q) (f:R →+*Fi q) (χ:Gal(K/E1) →* R)
  (e:∀ a,f (χ a)=(E_ q K a).val⁻¹) :
  _s χ (_S q 1 1)≠0:=by
 let w:=_d q K;let c:=E_ q K
 have j:Fa Gal(K/E1)=q-1:=by rw[G9 c.toEquiv,Jb,Lj]
 have g:_s χ w≠0:=by
  intro h
  have i:f (_s χ w)=((q-1:E3):Fi q):=by
   unfold _s
   rw[JI]
   have r (a:Gal(K/E1)):f (χ a*(w a:R))=1:=by
    rw[Ff,FX,e]
    exact(Fh ((c a).val⁻¹*·) (Gv _)).trans
     (Ji (c a).ne_zero)
   simp only [r,G1,GU,j,GJ,F8]
  rw[h,La,eq_comm,Gi] at i
  exact(GD (by omega) (by omega)) i
 have m:(2:Fi q)≠0:=by
  rw[<- VH (R:=Fi q)];intro h;rw[Gi] at h
  exact GD (by decide) l h
 let d:=c.symm (Yg 2 m)
 have p (a:Gal(K/E1)):w a+w a=q*_S q 1 1 a+w (a*d):=by
  have o:w (a*d)=(w a+w a)%q:=by
   change(c (a*d)).val.val=_
   rw[Ff,GB,show (c d).val=2 by simp[d],mul_two,QC]
   rfl
  have t:w a < q:=(_T (by omega) a).2
  rw[o,_S,F8];change w a+w a=q*(if q<=w a+w a then 1 else 0)+_
  split
  ·rename_i h
   rw[U1 h,Hx (by omega),F8]
   omega
  rw[Hx (by omega),mul_zero,ML]
 have b:(2:R)*_s χ w=
   q*_s χ (_S q 1 1)+χ d⁻¹*_s χ w:=by
  rw[<- Cu]
  unfold _s
  rw[GR,GR,<- G_];apply FU rfl;intro a _
  have h:(w a:R)+w a=q*_S q 1 1 a+(w (a*d):R):=by exact_mod_cast p a
  linear_combination χ a*h
 intro h;rw[h,mul_zero,ML] at b;have n:=Gy g b
 have k:(2:R)^(q-1)=1:=by rw[n,<- Fn,<- j,<- Fk,pow_card_eq_one',FD]
 have s:(2:E3)^(q-1)=1:=by exact_mod_cast k
 exact(Ul (by decide:1 < (2:E3)) (by omega:q-1≠0)).ne' s
end
section
open NumberField IsCyclotomicExtension.Rat
variable {q:E3} [Fact q.Prime] {K:Type*} [Field K] [Fo K]
  [E8 {q} E1 K]
lemma BR (f:2 < q) (a:Gal(K/E1)) :
  IntegralWeight q (_S q a a)/\∀ c,
   _S q a a c+_S q a a ((E_ q K).symm (-1)*c)=1:=by
 let b:=E_ q K
 have e:(2:Fi q)≠0:=by
  rw[<- VH (R:=Fi q)];intro h;rw[Gi] at h
  exact GD (by decide) f h
 let t:=b.symm (Yg 2 e *b a)
 have d:(b t).val=(b a).val+(b a).val:=by simp[t,two_mul]
 exact⟨BW d,Ed IC d⟩
set_option maxHeartbeats 1600000 in
lemma DP (k:2 < q) : let j:=(E_ q K).symm (-1)
  ∃ w:Fin (q-1).totient->Gal(K/E1)->E3,(∀ i,IntegralWeight q (w i)) /\(∀ i,IntegralWeight q (fun a=>w i (j*a))) /\(∀ i a,w i a+w i (j*a)=1) /\
   ∀ c:Fin (q-1).totient->E2,
    (∀ a,∑ i,c i*((w i a:E2) - w i (j*a))=0)->∀ i,c i=0:=by
 have :FQ (q-1):=⟨by omega⟩
 let L:=Kh (q-1) E1
 have :E8 {q-1} E1 L:=by
  have ht:=HA (q-1) E1
  convert ht using 1
  ·rfl
  ·exact M6 _ _
 have f:=FK (q-1) E1 L;obtain⟨u,x,g,t,z⟩:=Cx f;let b:=E_ q K;let j:=b.symm (-1)
 let χ:Gal(K/E1) →* EZ L:={
  toFun a:=x (b a).val
  map_one':=by simp
  map_mul':=by intros;simp}
 have m (a:Gal(K/E1)):u (χ a)=(b a).val⁻¹:=t _
 have hj:χ j=-1:=by
  have p:j*j=1:=b.injective (by simp[j])
  have hn:χ j≠1:=by
   intro h;have n:=m j
   rw[h,FD,show b j=-1 by simp[j],MO,JV,inv_neg,Zt] at n
   have y:(2:Fi q)=0:=by linear_combination n
   rw[<- VH (R:=Fi q),Gi] at y
   exact GD (by decide) k y
  exact(sq_eq_one_iff.mp (show χ j^2=1 by rw[sq,<- Ff,p,FD])).resolve_left hn
 let B:=f.integralPowerBasis;let e:Fin (q-1).totient ≃ Fin B.dim:=finCongr f.integralPowerBasis_dim.symm;let r (i:Fin (q-1).totient):=((b.symm g)^i.val)⁻¹;let w (i:Fin (q-1).totient):=_S q (r i) (r i)
 have o (i:Fin (q-1).totient) :
   (fun a=>w i (j*a))=_S q (j*r i) (j*r i):=by
  funext a
  have h:j*a=a*j:=b.injective (by simp[Ft])
  simp only [w,_S,h,F0]
 refine⟨w,fun i=>(BR k _).1,fun i=>?_,fun i=>(BR k _).2,?_⟩
 ·rw[o];exact(BR k _).1
 let U:=_s χ (_S q 1 1);have hU:U≠0:=C6 k u χ m
 have v (i:Fin (q-1).totient) :
   _s χ (w i)=B.basis (e i)*U:=by
  have h:=Cu χ (_S q 1 1) (r i)
  have n:χ (r i)⁻¹=B.basis (e i):=by
   have hh:χ (b.symm g)=f.toInteger:=by change x (b (b.symm g)).val=_;rw[b.apply_symm_apply,z]
   unfold r
   rw[W9,Fn,hh,B.basis_eq_pow,f.integralPowerBasis_gen];rfl
  rw[n] at h
  simpa only [w,U,_S,F8] using! h
 have s (i:Fin (q-1).totient) :
   _s χ (fun a=>w i (j*a))=-(B.basis (e i)*U):=by
  have h:=Cu χ (w i) j
  have p:j⁻¹=j:=b.injective (by simp[j])
  have d (a:Gal(K/E1)):a*j=j*a:=b.injective (by simp[Ft])
  simpa only [d,p,hj,NF,v] using h
 intro c hc
 have l:(∑ i,(c i:EZ L)*(_s χ (w i) - _s χ (fun a=>w i (j*a))))=0:=by
  simp only [_s,<- GX,GR];rw[Tm];apply Oq;intro a _
  have h:(∑ i,(c i:EZ L)*((w i a:EZ L)-w i (j*a)))=0:=by exact_mod_cast hc a
  rw[<- mul_zero (χ a),<- h,GR]
  exact FU rfl fun i _=>by ring
 have h0:∑ i,c i•B.basis (e i)=0:=by
  apply Gy (show 2*U≠0 from GV (by norm_num) hU)
  rw[zero_mul,H6,<- l];apply FU rfl;intro i _;rw[v,s,QO];ring
 exact P6.mp (B.basis.linearIndependent.comp e e.injective) c h0
end
lemma Dl (n r k:E3) (y:0 < k) :
  ∃ (I:Type) (_:Fintype I) (f:I->Fin n->E2),Fa I=n.choose k*(2^k*(r+1-k)) /\
   F6 f/\∀ x,∑ i,(f x i).natAbs<=r:=by
 classical
 let S:=(FN:HK (Fin n)).powersetCard k;let I:=Σ s:S,(↥s.val->Bool) × Fin (r+1-k);have l (s:S):s.val.card=k:=(Finset.mem_powersetCard.mp s.property).2;have o (s:S):s.val.Nonempty:=WE.mp ((l s).symm ▸ y);let m (s:S):=s.val.min' (o s);have j (s:S):m s∈s.val:=Finset.min'_mem _ _;let g (x:I) (i:Fin n):=1+if i=m x.1 then x.2.2.val else 0
 let f (x:I) (i:Fin n):E2:=
  if h:i∈x.1.val then
   if x.2.1 ⟨i,h⟩ then (g x i:E2) else -(g x i:E2)
  else 0
 have a (x:I) (i:Fin n):(f x i).natAbs=if i∈x.1.val then g x i else 0:=by
  unfold f
  split_ifs <;> simp
 have p (x:I) (i:Fin n):f x i≠0↔i∈x.1.val:=by
  rw[<- Int.natAbs_ne_zero,a]
  by_cases h:i∈x.1.val
  ·rw[N6 h]
   exact iff_of_true (by unfold g;omega) h
  ·simp[h]
 refine⟨I,inferInstance,f,?_,?_,?_⟩
 ·rw[show Fa I=_ from Fintype.card_sigma];simp only [Pf,Md,Fintype.card_bool,Kq,PC,l,G1,GU,Ht];simp[S]
 ·rintro⟨s,b,u⟩ ⟨t,c,v⟩ e
  have w:s=t:=Fd (Zg fun i =>
   (p ⟨s,b,u⟩ i).symm.trans ((by rw[e]:f ⟨s,b,u⟩ i≠0↔f ⟨t,c,v⟩ i≠0).trans
                                 (p ⟨t,c,v⟩ i)))
  subst t;have q:=Fh Za (Re e (m s));rw[a,a,N6 (j s),N6 (j s)] at q
  have z:u=v:=Un (by simpa [g] using q)
  subst v
  have d:b=c:=by
   funext i;have h:=Re e i.val;simp only [f,VL i.property,Subtype.coe_eta,g] at h
   cases hb:b i <;> cases hc:c i <;> simp[hb,hc] at h ⊢ <;> omega
  rw[d]
 ·intro x;simp only [a,<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter];simp only [g,G_,G1,Ht,F8,l,Finset.sum_ite_eq',N6 (j x.1)];have:=x.2.2.isLt;omega
section
open NumberField IsCyclotomicExtension.Rat
variable {q:E3} [FQ q] {K:Type*} [Field K] [Fo K]
  [E8 {q} E1 K]
lemma IntegralWeight.smul {w:Gal(K/E1)->E3} (a:IntegralWeight q w) (k:E3) :
  IntegralWeight q (k•w):=by
 induction k with
 | zero=>exact⟨0,0,fun _=>by simp⟩
 | succ k ih=>rw[succ_nsmul];exact ih.add a
set_option maxHeartbeats 1500000 in
lemma Ck {p:E3} (hp:p.Prime) (o:q.Prime) (op:Odd p) (oq:Odd q)
  (s:4*q^2<=p) {x y:E2} (hx:x≠0) (hy:y≠0) (e:x^p-y^q=1)
  {d:Type*} [Fintype d] (f:d->Fin (q-1).totient->E2) (hf:F6 f)
  (hs:∀ i,∑ t,(f i t).natAbs<=p/q^2):Fa d<=p:=by
 have :Fact q.Prime:=⟨o⟩;let L:=Kh q E1
 have :E8 {q} E1 L:=by
  have ht:=HA q E1
  convert ht using 1
  ·rfl
  ·exact M6 _ _
 have n:2 < q:=by have:=o.two_le;rw[Io] at oq;omega
 let ρ:=E_ q L;let j:=ρ.symm (-1)
 have hj (c:Gal(L/E1)):j*(j*c)=c:=by apply ρ.injective;simp[j]
 obtain⟨v,hv,z,g,l⟩:=DP (K:=L) n;let u (t:Fin (q-1).totient) (c:Gal(L/E1)):=v t (j*c);let r (i:d) (t:Fin (q-1).totient):=(f i t).toNat•v t+(-f i t).toNat•u t;let w (i:d):=∑ t,r i t;have hw (i:d):IntegralWeight q (w i):=Cf _ _ (fun t _=>((hv t).smul _).add ((z t).smul _))
 have k (i:d) (c:Gal(L/E1)):w i c+w i (j*c)=∑ t,(f i t).natAbs:=by simp only [w,Sk,<- G_];apply FU rfl;intro t _;have h:v t c+v t (j*c)=1:=g t c;simp only [r,Mw,X5,Ht,u,hj];rw[add_add_add_comm,<- LW,<- LW,h,Mj (v t (j*c)),h,F8,F8];omega
 have hb (i:d):(∑ c,w i c)+(∑ c,w i c)<=p/q^2*(q-1):=by
  nth_rw 2 [<- QU (Kz j) (w i)]
  rw[<- G_]
  have hc:Fa Gal(L/E1)=q-1:=by rw[G9 ρ.toEquiv,Jb,Lj]
  calc
   _<=∑ _:Gal(L/E1),p/q^2:=H5 fun c _=>(k i c).le.trans (hs i)
   _=_:=by rw[G1,GU,hc,Ht,Ft]
 refine D8 hp o op oq s hx hy e w hw (fun a b=>by have:=hb a;have:=hb b;omega) ?_
 intro a b he
 have m (i:d) (c:Gal(L/E1)) :
   (w i c:E2)-w i (j*c)=∑ t,f i t*((v t c:E2)-v t (j*c)):=by
  simp only [w,Sk,QJ,<- GX];apply FU rfl;intro t _;simp only [r,Mw,X5,Ht,u,hj,LP,JZ]
  have h:((f i t).toNat:E2) - (-f i t).toNat=f i t:=by omega
  linear_combination ((v t c:E2)-v t (j*c))*h
 have hc (c:Gal(L/E1)) :
   ∑ t,(f a t-f b t)*((v t c:E2)-v t (j*c))=0:=by
  simp only [VQ,GX,<- m];have h:w a c+w b (j*c)=w b c+w a (j*c):=he c;omega
 exact hf (funext fun t=>sub_eq_zero.mp (l _ hc t))
lemma DM {p:E3} (l:p.Prime) (g:q.Prime) (op:Odd p) (c:Odd q)
  (b:4*q^2<=p) {x y:E2} (i:x≠0) (h:y≠0) (e:x^p-y^q=1)
  (k:E3) (m:0 < k) :
  (q-1).totient.choose k*(2^k*(p/q^2+1-k))<=p:=by
 obtain⟨I,n,f,a,d,j⟩:=Dl (q-1).totient (p/q^2) k m;rw[<- a];exact Ck l g op c b i h e f d j
end
def AE (n:E3):=(if 2 ∣ n then 8 else 1)*(if 3 ∣ n then 2 else 1)
lemma CH {n m:E3} (h:n ∣ m):AE n<=AE m:=by
 unfold AE
 have a (d:2 ∣ n):=QP d h;have b (d:3 ∣ n):=QP d h;split_ifs <;> first | decide | contradiction | solve_by_elim
lemma DV {p n:E3} (a:p.Prime) (h:¬ p ∣ n) :
  p^3*AE n<=(p-1)^4*AE (p*n):=by
 by_cases hp2:p=2
 ·subst p
  unfold AE
  rw[OC h,N6 (JD 2 n)];split_ifs <;> first | decide | omega
 by_cases hp3:p=3
 ·subst p
  unfold AE
  rw[OC h,N6 (JD 3 n)];split_ifs <;> first | decide | omega
 apply Pa _ (CH (JH _ _))
 have b:5<=p:=by have:=a.two_le;have:=a.odd_of_ne_two hp2;rw[Io] at this;omega
 obtain⟨k,c⟩:=Sw b
 rw[c,show 5+k-1=4+k by omega]
 ring_nf;omega
lemma Dc (n:E3):n^3<=n.totient^4*AE n:=by
 induction n using induction_on_primes with
 | zero=>simp
 | one=>norm_num[AE]
 | prime_mul p n hp ih =>
  rw[F9];apply(Ga _ ih).trans
  by_cases h:p ∣ n
  ·rw[Nat.totient_mul_of_prime_of_dvd hp h,F9,F0]
   exact Pa (Hd hp.pos (by decide))
    (Ga _ (CH (JH _ _)))
  ·rw[Nat.totient_mul_of_prime_of_not_dvd hp h,F9,L3,Ft ((p-1)^4),F0];exact Ga _ (DV hp h)
set_option maxHeartbeats 3000000 in
lemma Dx :
  (OA 256).all (fun n=>n < 58 || 4*n<=n.totient^2)=true:=by
 decide+kernel
lemma Dh {n:E3} (c:58<=n):4*n<=n.totient^2:=by
 by_cases h:n < 256
 ·have b:=Mi.mp Dx n (Nr.mpr h)
  simpa [c.not_gt] using b
 have a:AE n<=16:=by unfold AE;split_ifs <;> decide
 have d:=(Dc n).trans (Ga _ a)
 have b:((4*n)^2)*16<=n^3:=by nlinarith [Ib (n^2) (not_lt.mp h)]
 have e:=Nat.le_of_mul_le_mul_right (b.trans d) (by decide)
 nlinarith
lemma D0 {q:E3} (j:59<=q) :
  5*q^2<=(q-1).totient.choose 4*16:=by
 let n:=(q-1).totient
 have h:4*(q-1)<=n^2:=Dh (by omega)
 have c:12<=n:=by nlinarith [show 58<=q-1 by omega]
 have a:3*(q-1)<=n*(n-3):=by rw[YZ n];have:=Ga n c;rw[sq] at h;omega
 have b:3*(q-1)<=(n-1)*(n-2):=by
  apply a.trans
  obtain⟨k,e⟩:=Sw (show 3<=n by omega)
  rw[e,show 3+k-1=2+k by omega,show 3+k-2=1+k by omega,
   show 3+k-3=k by omega]
  nlinarith
 have f:n.descFactorial 4=24*n.choose 4:=by rw[Nat.descFactorial_eq_factorial_mul_choose];rfl
 have i:(3*(q-1))*(3*(q-1))<=24*n.choose 4:=by
  rw[<- f];apply(Pa a b).trans;simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,F8]
  exact le_of_eq (by ring)
 change 5*q^2<=n.choose 4*16
 have d:5*q^2<=6*(q-1)^2:=by
  have g:=FH (show 1<=q by omega)
  nlinarith [Ga (q-1) (show 58<=q-1 by omega)]
 exact d.trans (by nlinarith)
lemma CM {p q:E3} (f:p.Prime) (b:q.Prime) (op:Odd p) (d:Odd q)
  (a:59<=q) {x y:E2} (g:x≠0) (i:y≠0) (e:x^p-y^q=1) :
  p < 4*q^2:=by
 by_contra! big
 have :FQ q:=⟨b.ne_zero⟩
 have h:=DM f b op d big g i e 4 (by decide)
 let r:=p/q^2
 have l:4<=r:=(TF (by positivity)).mpr big
 have c:p < (r+1)*q^2:=(LA (by positivity)).mp (R5 _)
 have j:=Ib (r+1-4) (D0 a);rw[<- F0] at h
 have k:(r+1)*q^2<=5*q^2*(r+1-4):=by
  rw[NB 5]
  exact Ib _ (by omega)
 exact c.not_ge (k.trans (j.trans h))
lemma Eg (n d r:E3) (a:d<=n) :
  ∃ f:(Fin d->Fin (2*(r/d)+1))->Fin n->E2,
   F6 f/\∀ x,∑ i,(f x i).natAbs<=r:=by
 let F (x:Fin d->Fin (2*(r/d)+1)) (i:Fin n):E2:=if h:i.val < d then (x ⟨i.val,h⟩).val - (r/d:E3) else 0
 have b (x:Fin d->Fin (2*(r/d)+1)) (i:Fin d) :
   F x (Vc a i)=(x i).val - (r/d:E3):=by simp[F]
 refine⟨F,?_,?_⟩
 ·intro x y e;funext i;have h:=Re e (Vc a i);rw[b,b] at h
  exact Un (by omega)
 intro x;let s:=FN.image (Vc a)
 have g:s.card<=d:=by simpa using (Finset.card_image_le (f:=Vc a)
  (s:=FN))
 rw[<- VB (Mu s) (fun i _ c=>by
  have h:¬i.val < d:=fun h=>c (HP.mpr
   ⟨⟨i.val,h⟩,Fx _,Un rfl⟩)
  simp[F,h])]
 calc
  _<=∑ _∈s,r/d:=by apply H5;intro i c;obtain⟨j,_,rfl⟩:=HP.mp c;rw[b];have:=(x j).isLt;omega
  _<=_:=by rw[G1,Ht,Ft];exact(Ga _ g).trans (J9 _ _)
lemma EK {p q:E3} [FQ q] (c:p.Prime) (l:q.Prime)
  (op:Odd p) (b:Odd q) (a:4*q^2<=p)
  {x y:E2} (i:x≠0) (g:y≠0) (e:x^p-y^q=1)
  (d:E3) (j:d<=(q-1).totient):(2*(p/q^2/d)+1)^d<=p:=by
 obtain⟨f,k,h⟩:=Eg _ _ (p/q^2) j
 simpa only [Md,Kq] using Ck c l op b a i g e f k h
lemma EO :
  (OA 59).all (fun n=>n < 10 || 4<=n.totient)=true:=by decide+kernel
lemma EM {p q:E3} (u:p.Prime) (d:q.Prime) (op:Odd p) (i:Odd q)
  (w:5<=q) (m:q < 59) {x y:E2} (o:x≠0) (n:y≠0) (e:x^p-y^q=1) :
  p < 60*q^2:=by
 have :FQ q:=⟨d.ne_zero⟩
 by_contra! h
 let r:=p/q^2
 have hr:60<=r:=(TF (by positivity)).mpr h
 have s:p < (r+1)*q^2:=(LA (by positivity)).mp (R5 _)
 have j:=EK u d op i (by nlinarith:4*q^2<=p) o n e
 by_cases h10:q < 11
 ·have a:q=5\/q=7:=by
   have z:q≠9:=fun h=>(by subst q;exact(by decide:¬ Nat.Prime 9) d)
   rw[Io] at i;omega
  have c:2<=(q-1).totient:=by rcases a with h'|h' <;> rw[h'] <;> decide
  have b:r^2<=p:=(H3 (by unfold r;omega) 2).trans (j 2 c)
  have f:q^2<=49:=by rcases a with h'|h' <;> rw[h'] <;> decide
  nlinarith [Ga (r+1) f]
 have c:4<=(q-1).totient:=by
  have b:=Mi.mp EO (q-1) (Nr.mpr (by omega))
  simpa [show ¬q-1 < 10 by omega] using b
 let t:=2*(r/4)+1;have b:t^4<=p:=j 4 c
 have f:r+1<=3*t:=by unfold t;omega
 have l:30<=t:=by unfold t;omega
 have v:q^2<=58^2:=H3 (by omega) _
 have g:3*58^2<=t^3:=(by decide:3*58^2<=30^3).trans (H3 l _)
 have k:(r+1)*q^2<=t^4:=by apply(Pa f v).trans;rw[Ft 3 t,F0,HR t 3];exact Ga _ g
 exact s.not_ge (k.trans b)
section
open NumberField IsCMField
set_option maxHeartbeats 1400000 in
lemma Do {p:E3} (n:p.Prime) (op:Odd p) (t:36<=p)
  {x y:E2} (hx:x≠0) (hy:y≠0) (e:x^p-y^3=1):False:=by
 let K:=Kh 3 E1
 have :E8 {3} E1 K:=by
  have ht:=HA 3 E1
  convert ht using 1
  ·rfl
  ·exact M6 _ _
 have :Gz K:=Gd K (S:={3}) ⟨3,rfl,by decide⟩
 let d:=(Kt (inferInstance:SF (K →+*E4))).toRatAlgHom;let f:=_u d;let j:=E9 K;let z:=(FK 3 E1 K).toInteger;have g:Fj z 3:=(FK 3 E1 K).toInteger_isPrimitiveRoot
 obtain⟨a,b,u,ha,hb⟩:=Ej n op (by omega) hx hy e g
 have he:u*(a^p-b^p)=j z-z:=by linear_combination hb-ha
 have hn:u*(a^p-b^p)≠0:=he.symm ▸ sub_ne_zero.mpr (Cv g);have h1:1<=‖f u‖:=Bt d g (N8 hn);have v:=Qb hn;have h3:1<=‖f (a^p-b^p)‖:=Bt d g v
 have h4:‖f z‖=1:=by
  apply LD _ (by decide:3≠0)
  rw[<- Fn,g.pow_eq_one,FD]
 have h5:‖f (j z)‖=1:=(Bq d z).trans h4
 have h6:‖f u‖*‖f (a^p-b^p)‖<=2:=by
  rw[<- HF,<- Ff,he,Gj]
  exact(P9 _ _).trans (by rw[h5,h4];norm_num)
 have hu:‖f u‖<=2:=by nlinarith
 have r:‖f (a^p-b^p)‖<=2:=by nlinarith
 have h7:a-b≠0:=fun h=>v (by rw[sub_eq_zero.mp h,K_])
 have l:1<=‖f (a-b)‖:=Bt d g h7
 have m:‖f (a-b)‖<=2:=by obtain⟨c,hc⟩:=Kc a b p;have w:=Bt d g (Qb (hc ▸ v:(a-b)*c≠0));rw[hc,Ff,HF] at r;change 1<=‖f c‖ at w;nlinarith
 have i:‖f a‖=‖f b‖:=by
  have o:‖f (u*b^p)‖=‖f (u*a^p)‖:=by rw[<- ha,<- hb];have o:=Bq d (-(y:EZ K)-z);rw[Gj (E9 K),NW,G8] at o;exact o
  rw[Ff,Ff,HF,HF,Fn,Fn,Lx,Lx] at o
  exact(Ye (Go _) (Go _) n.ne_zero).mp
   (Gx (by linarith:‖f u‖≠0) o.symm)
 have hs:=(Qa n (by decide) op (by decide) (by omega) hx hy e).1
 have k:=EL t (by omega) e
 have s:4*(p:E0)<=‖f b‖:=by
  have h8:=NU (f (-(y:EZ K))) (f (j z));rw[<- Gj,hb,Ff,HF,Fn,Lx,h5,NW,SA,G8,Nk] at h8
  have h9:2*(4*(p:E0))^p+1<=|(y:E0)|:=by
   have q:(2:E2)*(4*p)^p+1<=|y|:=by rw[<- Ks];exact_mod_cast k
   exact_mod_cast q
  apply Th n.ne_zero (Go _);nlinarith [FY hu (OD (Go (f b)) p)]
 rw[Gj] at l m;rw[Gj,Fn,Fn] at r;exact EQ n.two_le i l m s r
lemma C3 {p q:E3} (c:p.Prime) (g:q.Prime) (op:Odd p) (a:Odd q)
  (lt:q < p) {x y:E2} (d:x≠0) (f:y≠0) (e:x^p-y^q=1) :
  59<=q/\p < 4*q^2/\q < 4*p^2:=by
 have b:59<=q:=by
  obtain⟨k,i⟩:=CS c g op a lt d f e
  by_cases h3:q=3
  ·subst q
   by_cases big:36<=p
   ·exact(Do c op big d f e).elim
   exact Dm (by decide) lt (by omega) k i
  have j:5<=q:=by have:=g.two_le;rw[Io] at a;omega
  by_contra! h
  exact h.not_ge (Da j a lt (EM c g op a j h d f e) k i)
 exact⟨b,CM c g op a b d f e,by nlinarith⟩
end
section
open NumberField IsCMField IsCyclotomicExtension.Rat
open scoped nonZeroDivisors
lemma A1 {K:Type*} [Field K] [Fo K] (a b:EZ K) : ((a*b:EZ K):K)=(a:K)*(b:K):=rfl
def _z (p:E3) [Fact p.Prime]
  {K:Type*} [Field K] [Fo K] [E8 {p} E1 K]
  (b:Fs E2 (Fi p)ˣ) (a:K):K:=
 ∏ g:(Fi p)ˣ,((E_ p K).symm g a)^(b.coeff g)
lemma Ak {p:E3} [Fact p.Prime]
  {K:Type*} [Field K] [Fo K] [E8 {p} E1 K]
  (c:Fs E2 (Fi p)ˣ) (a b:K) :
  _z p c (a*b)=_z p c a*_z p c b:=by
 dsimp only [_z];rw[<- FI]
 refine Fu rfl fun g _=>by rw[Ff,mul_zpow]
lemma Ct {p:E3} [Fact p.Prime]
  {K:Type*} [Field K] [Fo K] [E8 {p} E1 K]
  (c b:Fs E2 (Fi p)ˣ) {a:K} (d:a≠0) :
  _z p (c+b) a=_z p c a*_z p b a:=by
 dsimp only [_z];rw[<- FI]
 refine Fu rfl fun g _=>by
  rw[OO,O_,Yr ((Gm _ (Ik _)).mpr d)]
lemma Bx {p:E3} [Fact p.Prime]
  {K:Type*} [Field K] [Fo K] [E8 {p} E1 K]
  (g:(Fi p)ˣ) (c:E2) (a:K) :
  _z p (Fp g c) a=((E_ p K).symm g a)^c:=by
 dsimp only [_z];rw[Lz g]
 ·simp[Gr]
 ·intro h _ b;rw[show (Fp g c).coeff h=0 from Iw b,zpow_zero]
 ·intro h;exact(h (Fx g)).elim
lemma Dv {p:E3} [Fact p.Prime]
  {K:Type*} [Field K] [Fo K] [E8 {p} E1 K]
  (b:Fs E2 (Fi p)ˣ) (a:K) (k:E3) :
  _z p b (a^k)=(_z p b a)^k:=by
 dsimp only [_z];rw[<- He]
 refine Fu rfl fun g _=>by rw[Fn,<- GZ,<- Mn,Ft,Mn,GZ]
lemma A8 {p:E3} [Fact p.Prime]
  {K:Type*} [Field K] [Fo K] [E8 {p} E1 K]
  (d b:Fs E2 (Fi p)ˣ) {a:K} (k:a≠0) :
  _z p (d*b) a=_z p d (_z p b a):=by
 have j:∀ o:Fs E2 (Fi p)ˣ,_z p o a≠0:=fun o =>
  JN.mpr fun g _=>zpow_ne_zero _ ((Gm _ (Ik _)).mpr k)
 induction d using Is with
 | zero =>
  rw[zero_mul];simp[_z]
 | add n l f i =>
  rw[S7,Ct _ _ k,Ct _ _ (j b),f,i]
 | single g c =>
  rw[Bx]
  have e (h:(Fi p)ˣ):(Fp g c*b).coeff h=c*b.coeff (g⁻¹*h):=
   HE (g⁻¹*h) (by
    intro m _;exact⟨fun hm=>Qd hm,fun hm=>by rw[hm,Kb]⟩)
  dsimp only [_z];rw[G4,<- We];refine Ii (Kz g⁻¹) _ _ fun h=>?_;change((E_ p K).symm h) a^(Fp g c*b).coeff h=((E_ p K).symm g) (((E_ p K).symm (g⁻¹*h)) a^b.coeff (g⁻¹*h))^c;rw[e,Yq,<- Ij,<- Ff,Kb,<- Mn,Ft (b.coeff (g⁻¹*h)) c]
lemma C9 {p:E3} [Fact p.Prime]
  {K:Type*} [Field K] [Fo K] [E8 {p} E1 K]
  (c:Fs E2 (Fi p)ˣ) (u:(EZ K)ˣ) :
  _z p c (u.1:K)=((_l p c u).1:K):=by
 dsimp only [_z,_l]
 have a:∀ S:HK (Fi p)ˣ,((∏ g∈S,_g p g u^c.coeff g:(EZ K)ˣ).1:K)=
   ∏ g∈S,((E_ p K).symm g (u.1:K))^c.coeff g:=fun S=>by
  induction S using GS with
  | empty=>simp
  | @insert g S hg ih =>
   rw[GG hg,GG hg,GB,A1,ih];congr 1
   have e:∀ k:E2,(((_g p g u^k:(EZ K)ˣ).1:EZ K):K)=
     ((E_ p K).symm g (u.1:K))^k:=fun k=>by
    have b:((_g p g u).1:K)=(E_ p K).symm g (u.1:K):=rfl
    have d:((J_ (algebraMap (EZ K) K).toMonoidHom (_g p g u^k):Kˣ):K)=
      ((E_ p K).symm g (u.1:K))^k:=by
     rw[Y3,Nn];exact Fh (·^k) b
    exact d
   exact e (c.coeff g)
 exact(a FN).symm
set_option maxHeartbeats 1600000 in
lemma EJ {p q:E3} (hp:p.Prime) (hq:q.Prime) (op:Odd p) (oq:Odd q)
  (lt:q < p) {x y:E2} (hx:x≠0) (hy:y≠0) (e:x^p - y^q=1) :
  (p:E2) ≡ 1 [ZMOD q]:=by
 classical
 by_cases hdvd:q ∣ p - 1
 ·obtain⟨k,hk⟩:=hdvd;have ff:1<=p:=hp.one_le;rw[Ia];refine⟨-k,?_⟩
  have :(p:E2) - 1=(q:E2)*(k:E2):=by
   have :p=q*k+1:=by omega
   exact_mod_cast (show (p:E2) - 1=(q*k:E3) by omega)
  linarith
 exfalso;obtain⟨f2,_,_⟩:=C3 hp hq op oq lt hx hy e;obtain⟨en,eu⟩:=_5 hp hq op oq lt hx hy e;have :Fact p.Prime:=⟨hp⟩;have :FQ p:=⟨hp.ne_zero⟩;have :FQ q:=⟨hq.ne_zero⟩
 have et:2 < p:=by obtain⟨k,hk⟩:=op;have:=hp.two_le;omega
 have fe:3<=q:=by omega
 let K:=Kh p E1
 have :E8 {p} E1 K:=by
  have ht:=HA p E1
  convert ht using 1
  ·rfl
  ·exact M6 _ _
 have :Gz K:=Gd K (S:={p}) ⟨p,rfl,et⟩;let L:=Fe K;let z:EZ K:=(FK p E1 K).toInteger;have hz:Fj z p:=(FK p E1 K).toInteger_isPrimitiveRoot;have be:Fj (z:K) p:=hz.map_of_injective (Fg (EZ K) K)
 obtain⟨⟨b,hb⟩,⟨u_f,hu_f⟩⟩:=factors hp op hq oq e ((Gl _ (by decide:2≠0)).trans eu)
 have dq:(p:E2)^2 ∣ x - 1:=by rw[hb];exact FL (KM _ (by omega)) _
 obtain⟨α,ap,_,A,dp⟩:=AU hp hz (x:=(x:EZ K)) (u:=(u_f:EZ K))
  (q:=q) (by simpa using LZ (FP (EZ K)) dq)
  (by simpa using Fh (FP (EZ K)) hu_f)
 have bp:x≠1:=fun h1=>by
  rw[h1,GM] at e;exact hy (Mz (by linarith:y^q=0))
 have ac:α≠0:=fun h0=>by
  rw[h0,mul_zero] at ap
  have ds:(x:K)=(z:K):=by have:=Fh (algebraMap (EZ K) K) ap;rw[La,Gj,G8] at this;exact(sub_eq_zero.mp this.symm)
  have es:(x:K)^p=1:=by rw[ds,be.pow_eq_one]
  have cm:x^p=1:=by exact_mod_cast es
  have h1:x=1:=op.pow_injective (by dsimp only;rw[cm,GM])
  exact bp h1
 let B:FZ (EZ L):=Gq (EZ L) A;let a0:EZ L:=HT (EZ L) (EZ K) α
 have ar:algebraMap (EZ L) (EZ K) a0=α*E9 K α:=by
  apply Fg (EZ K) K;rw[Ff,<- FM (EZ L) (EZ K) K,FM (EZ L) L K];have bd:algebraMap (EZ L) L a0=GH L (α:K):=Q8 (K:=L) (L:=K) α;rw[bd];change algebraMap L K (GH L (α:K))=(α:K)*Ge K (α:K);have :Ko E1 K:=HQ {p} E1 K;have :Ko L K:=PO E1 L K;rw[Lv L (α:K)]
  have dg:Fa Gal(K / L)=2:=by rw[<- Fk,GY L K,HD L K]
  have bo:Ge K≠1:=fun h1=>by
   have ew:Ge K (z:K)=(z:K):=by rw[h1];rfl
   have bk:Ge K (z:K)=(z:K)⁻¹:=by
    have t:=F3 p K ((Ge K).restrictScalars E1) hz.pow_eq_one
    have e2:E_ p K ((Ge K).restrictScalars E1)=-1:=by rw[<- _m (K:=K) op,Gf]
    rw[e2] at t
    have dx:((-1:(Fi p)ˣ).val.val)=p - 1:=by
     have :(-1:Fi p)=((p - 1:E3):Fi p):=by rw[Ms hp.pos,Hv,I7,Rf]
     change(-1:Fi p).val=p - 1
     rw[this,Lf (by omega)]
    rw[dx] at t;have cz:Ge K (z:K)=(z:K)^(p - 1):=(Fh (algebraMap (EZ K) K) t).trans (Fn _ _ _);rw[cz];apply eq_inv_of_mul_eq_one_left;rw[<- Gu,FH hp.pos,be.pow_eq_one]
   have er:(z:K)^2=1:=by rw[sq];conv_rhs=>rw[<- Qq (be.ne_zero hp.ne_zero)];rw[<- bk,ew]
   have dt:p ∣ 2:=be.dvd_of_pow_eq_one 2 er
   have:=HM (by decide) dt;omega
  have dv:(FN:HK Gal(K / L))={1,Ge K}:=by symm;apply Mh (Mu _);rw[GU,dg,Mf bo.symm]
  rw[dv,NN bo.symm,IK]
 have ct:a0≠0:=fun h0=>by
  rw[h0,La] at ar;have bv:E9 K α≠0:=(Gm (E9 K) (Ik _)).mpr ac;exact GV ac bv ar.symm
 have a1:E7 {a0}=B^q:=by rw[<- Mg (EZ L) α,dp,Fn]
 have aq:B≠⊥:=fun h0=>by
  rw[h0,<- LS,LY hq.ne_zero,LS] at a1;exact ct (Fy.mp a1)
 have eo:FC ⟨B,Fc aq⟩^q=1:=by
  rw[<- Fn]
  exact(Gw _).mpr ⟨a0,by simpa [IH] using a1.symm⟩
 obtain⟨j,d4,cw,cx,c9,db,bc⟩:=BV hq op oq lt hdvd hz;let b4:Fs E2 (Fi p)ˣ:=∑ g:(Fi p)ˣ,Fp g ((j.val.coeff g).val:E2)
 have a6 (g:(Fi p)ˣ):b4.coeff g=((j.val.coeff g).val:E2):=by
  dsimp only [b4];rw[Hy,H1,GN g]
  ·simp[Gr]
  ·intro h _ cq;exact Iw cq.symm
  ·intro h;exact(h (Fx g)).elim
 let aj:E2:=∑ g:(Fi p)ˣ,b4.coeff g
 have d9:(aj:Fi q)=0:=by
  have h1:=Fh (fun f:Fs (Fi q) (Fi p)ˣ=>f.coeff 1) cx;rw[JC,Ot,H6,Hy,H1] at h1
  have eg:∑ g:(Fi p)ˣ,(Fp g (1:Fi q)*j.val).coeff 1=
    ∑ g:(Fi p)ˣ,j.val.coeff g:=by
   refine H9 (Um (Fi p)ˣ) _ _ fun g=>?_
   have hc:(Fp g (1:Fi q)*j.val).coeff 1=1*j.val.coeff g⁻¹:=
    HE g⁻¹ (by
     intro m _;exact⟨fun hm=>Nx hm,fun hm=>by rw[hm,IQ]⟩)
   rw[hc,F7];rfl
  rw[eg] at h1;dsimp only [aj];rw[YC]
  convert h1 using 1
  refine FU rfl fun g _=>?_;rw[a6 g];simp
 let θ:Fs E2 (Fi p)ˣ:=b4 - Fp 1 aj
 have a5:FW (Fi p)ˣ (FP (Fi q)) θ=j.val:=by
  ext g;dsimp only [θ];rw[Gj,Sx,VI,G3,a6 g,G3]
  have f1:(FP (Fi q)) ((Fp (1:(Fi p)ˣ) aj).coeff g)=0:=by
   by_cases hg:g=1
   ·subst hg;simp[Gr,d9]
   ·rw[show (Fp (1:(Fi p)ˣ) aj).coeff g=0 from Iw hg,La]
  rw[f1,Rb];simp
 have b1:∑ g:(Fi p)ˣ,θ.coeff g=0:=by
  dsimp only [θ];simp_rw[Sx,VI];rw[GX]
  have h1:∑ g:(Fi p)ˣ,(Fp (1:(Fi p)ˣ) aj).coeff g=aj:=by
   rw[GN (1:(Fi p)ˣ)]
   ·simp[Gr]
   ·intro h _ cq;exact Iw cq
   ·intro h;exact(h (Fx _)).elim
  rw[h1];exact K_ aj
 have cu:Cz p K θ (FC ⟨B,Fc aq⟩)=1:=
  Bw hq op oq lt hdvd hz j d4 c9 db
   (fun f3 e9=>(bc f3 e9).2.2) θ a5 B aq eo
 let a2 (g:(Fi p)ˣ):E3:=(θ.coeff g).toNat;let l (g:(Fi p)ˣ):E3:=(-θ.coeff g).toNat
 have av (g:(Fi p)ˣ):θ.coeff g=(a2 g:E2) - (l g:E2):=by dsimp only [a2,l];omega
 have b5 (g:(Fi p)ˣ):Gk (_i p K g).toRingHom B≠⊥:=fun h0=>by
  have ej:B=⊥:=by have:=Fh (Gk (_i p K g).symm.toRingHom) h0;rw[UL,XX] at this;have ez:(_i p K g).symm.toRingHom.comp (_i p K g).toRingHom=Xl _:=OL (_i p K g).symm_apply_apply;rwa[ez,Yz] at this
  exact aq ej
 let bu (g:(Fi p)ˣ):(FZ (EZ L))⁰:=⟨Gk (_i p K g).toRingHom B,Fc (b5 g)⟩;let a9:(FZ (EZ L))⁰:=∏ g:(Fi p)ˣ,bu g^a2 g;let a4:(FZ (EZ L))⁰:=∏ g:(Fi p)ˣ,bu g^l g
 have d6:FC a9=FC a4:=by apply eq_of_mul_inv_eq_one;rw[<- cu];dsimp only [a9,a4,Cz];rw[G4,G4,<- St,<- FI];refine Fu rfl fun g _=>?_;rw[Fn,Fn,av g,Y4,GZ,GZ];dsimp only [bu];rw[Ew p K g ⟨B,Fc aq⟩ (b5 g)]
 obtain⟨ax,c8⟩:=Hh (FC a4)⁻¹
 have d1:FC (a4*ax)=1:=by rw[Ff,c8,IQ]
 have df:FC (a9*ax)=1:=by rw[Ff,d6,c8,IQ]
 obtain⟨a7,bl⟩:=(Gw (a4*ax).2).mp d1;obtain⟨au,bi⟩:=(Gw (a9*ax).2).mp df
 have bq:a7≠0:=fun h0=>by
  rw[h0,P8] at bl;exact QL _ bl
 have e4:au≠0:=fun h0=>by
  rw[h0,P8] at bi;exact QL _ bi
 have b8:E7 {a7}*a9.1=E7 {au}*a4.1:=by
  have dj:(a4*ax).1*a9.1=(a9*ax).1*a4.1:=by simp only [OZ];ring
  rw[bl,bi] at dj;exact dj
 have bh:E7 {a7^q*∏ g:(Fi p)ˣ,(_i p K g a0)^a2 g}=
   E7 {au^q*∏ g:(Fi p)ˣ,(_i p K g a0)^l g}:=by
  have cj:=Fh (·^q) b8;rw[F9,F9,F4,F4] at cj
  have bm (f:(Fi p)ˣ->E3) : (∏ g:(Fi p)ˣ,bu g^f g).1^q=
    E7 {∏ g:(Fi p)ˣ,(_i p K g a0)^f g}:=by
   have h1:(∏ g:(Fi p)ˣ,bu g^f g).1=∏ g:(Fi p)ˣ,(bu g).1^f g:=by rw[Js];exact Fu rfl fun g _=>IH _ _
   rw[h1,<- He,<- Kj];refine Fu rfl fun g _=>?_;rw[<- FE,Ft (f g) q,FE,<- F4];congr 1;change(Gk (_i p K g).toRingHom B)^q=E7 {_i p K g a0};rw[<- XQ,<- a1,KF,Jq];rfl
  rw[bm a2,bm l,FB,FB] at cj;exact cj
 obtain⟨bs,e6⟩:=H8.mp bh.symm;let v:(EZ K)ˣ:=J_ (algebraMap (EZ L) (EZ K)).toMonoidHom bs;let β:K:=(algebraMap (EZ L) K au) / (algebraMap (EZ L) K a7)
 have ce:_z p θ (((α*E9 K α:EZ K):K))=(v.1:K)*β^q:=by
  have bf:=Fh (algebraMap (EZ L) K) e6;simp only [Ff,Fn,G4] at bf
  have c3 (g:(Fi p)ˣ):algebraMap (EZ L) K (_i p K g a0)=
    (E_ p K).symm g (((α*E9 K α:EZ K):K)):=by
   have h1:algebraMap (EZ L) K (_i p K g a0)=algebraMap L K (C8 p K g (a0:L)):=rfl;rw[h1]
   have h2:algebraMap L K (a0:L)=((α*E9 K α:EZ K):K):=by rw[<- ar];rfl
   rw[<- h2];rfl
  simp_rw[c3] at bf;have ea:algebraMap (EZ L) K a7≠0:=(Gm _ (Fg (EZ L) K)).mpr bq
  have ad:(((α*E9 K α:EZ K):K))≠0:=by
   push_cast
   exact GV ((Gm _ (Fg (EZ K) K)).mpr ac)
    ((Gm _ (Fg (EZ K) K)).mpr
     ((Gm (E9 K) (Ik _)).mpr ac))
  have aw:∏ g:(Fi p)ˣ,((E_ p K).symm g (((α*E9 K α:EZ K):K)))^l g≠0:=
   JN.mpr fun g _ =>
    Gb _ ((Gm _ (Ik _)).mpr ad)
  have cg:_z p θ (((α*E9 K α:EZ K):K))=(∏ g:(Fi p)ˣ,((E_ p K).symm g (((α*E9 K α:EZ K):K)))^a2 g) /
    (∏ g:(Fi p)ˣ,((E_ p K).symm g (((α*E9 K α:EZ K):K)))^l g):=by
   dsimp only [_z];rw[<- Mc]
   refine Fu rfl fun g _=>by rw[av g,zpow_sub₀ ((Gm _ (Ik _)).mpr ad),GZ,GZ]
  rw[cg];dsimp only [β,v];rw[Pm,Rj aw];have f5:((J_ (algebraMap (EZ L) (EZ K)).toMonoidHom bs).1:K)=algebraMap (EZ L) K bs.1:=rfl;rw[f5];have e8:=Gb q ea;apply Gx e8
  calc
   algebraMap (EZ L) K a7^q*∏ g:(Fi p)ˣ,((E_ p K).symm g ((α*E9 K α:EZ K):K))^a2 g
    =algebraMap (EZ L) K au^q*(∏ g:(Fi p)ˣ,((E_ p K).symm g ((α*E9 K α:EZ K):K))^l g)*algebraMap (EZ L) K bs.1:=bf.symm
   _=(algebraMap (EZ L) K a7^q*(algebraMap (EZ L) K au^q / algebraMap (EZ L) K a7^q))*
      (algebraMap (EZ L) K bs.1*∏ g:(Fi p)ˣ,
       ((E_ p K).symm g ((α*E9 K α:EZ K):K))^l g):=by
     rw[K0 _ e8];ring
   _=algebraMap (EZ L) K a7^q*(algebraMap (EZ L) K bs.1*(algebraMap (EZ L) K au^q / algebraMap (EZ L) K a7^q)*
      ∏ g:(Fi p)ˣ,
       ((E_ p K).symm g ((α*E9 K α:EZ K):K))^l g):=by ring
 have dl (g:(Fi p)ˣ):∃ w:(EZ K)ˣ,(w.1:EZ K)*(1 - z)=1 - ((E_ p K).symm g•z):=by
  have t:=F3 p K ((E_ p K).symm g) hz.pow_eq_one;rw[Gf] at t;rw[t]
  obtain⟨a,ha⟩:1 - z ∣ 1 - z^g.val.val:=by simpa [GM] using Kc 1 z g.val.val
  let r:E3:=(g⁻¹).val.val
  have f4:(z^g.val.val)^r=z:=by
   rw[<- FE]
   have ef:g.val.val*r % p=1:=by
    have hc:((g.val.val*r:E3):Fi p)=1:=by dsimp only [r];push_cast;rw[Gv,Gv];exact Qq (X6 g)
    rw[<- JO,hc,VD]
   conv_lhs=>rw[<- JE (g.val.val*r) p,G0,FE,hz.pow_eq_one,GM,F7,ef,JT]
  obtain⟨b_w,hb_w⟩:1 - z^g.val.val ∣ 1 - z:=by
   conv_rhs=>rw[<- f4]
   simpa [GM] using Kc 1 (z^g.val.val) r
  have bx:(1 - z:EZ K)≠0:=sub_ne_zero.mpr (hz.ne_one hp.one_lt).symm
  have ek:a*b_w=1:=Gx bx (by linear_combination -hb_w - ha*b_w)
  have ey:Nw a:=isUnit_iff_exists_inv.mpr ⟨b_w,ek⟩
  exact⟨ey.unit,by change a*(1 - z)=_;rw[Ft,<- ha]⟩
 choose wg hwg using dl;let ao:(EZ K)ˣ:=∏ g:(Fi p)ˣ,wg g^θ.coeff g;let az:(EZ K)ˣ:=ao*Gs K ao
 have a8:((1 - z:EZ K):K)≠0:=by push_cast;exact sub_ne_zero.mpr (be.ne_one hp.one_lt).symm
 have ai:_z p θ ((1 - z:EZ K):K)=(ao.1:K):=by
  have e3 (g:(Fi p)ˣ):(E_ p K).symm g ((1 - z:EZ K):K)=
    ((wg g).1:K)*((1 - z:EZ K):K):=by
   have h1:=Fh (algebraMap (EZ K) K) (hwg g);rw[Ff,Gj,FD] at h1;change(E_ p K).symm g (algebraMap (EZ K) K (1 - z))=algebraMap (EZ K) K (wg g).1*algebraMap (EZ K) K (1 - z);rw[Gj,FD] at h1 ⊢;rw[h1,Gj,FD];rfl
  have ak (a:K) (ha:a≠0) (f:(Fi p)ˣ->E2) :
    ∏ g:(Fi p)ˣ,a^f g=a^(∑ g:(Fi p)ˣ,f g):=by
   have hS:∀ S:HK (Fi p)ˣ,∏ g∈S,a^f g=a^(∑ g∈S,f g):=fun S=>by
    induction S using GS with
    | empty=>simp
    | @insert g S hg ih=>rw[GG hg,Jt hg,Yr ha,ih]
   exact hS FN
  dsimp only [_z];simp_rw[e3,mul_zpow];rw[FI,ak _ a8,b1,zpow_zero,F8]
  have d5:∀ S:HK (Fi p)ˣ,((∏ g∈S,wg g^θ.coeff g:(EZ K)ˣ).1:K)=
    ∏ g∈S,((wg g).1:K)^θ.coeff g:=fun S=>by
   induction S using GS with
   | empty=>simp
   | @insert g S hg ih =>
    rw[GG hg,GG hg,GB,A1,ih];congr 1
    have el:((J_ (algebraMap (EZ K) K).toMonoidHom (wg g^θ.coeff g):Kˣ):K)=
      ((wg g).1:K)^θ.coeff g:=by
     rw[Y3,Nn];rfl
    exact el
  exact(d5 FN).symm
 have co:_z p θ (((1 - z)*E9 K (1 - z):EZ K):K)=(az.1:K):=by
  rw[A1,Ak,ai]
  have bj:_z p θ ((E9 K (1 - z):EZ K):K)=
    ((Gs K ao).1:K):=by
   have dn (g:(Fi p)ˣ):(E_ p K).symm g (Ge K ((1 - z:EZ K):K))=
     Ge K ((E_ p K).symm g ((1 - z:EZ K):K)):=by
    have h1:(E_ p K).symm g*(Ge K).restrictScalars E1=(Ge K).restrictScalars E1*(E_ p K).symm g:=
     (E_ p K).injective (by rw[Ff,Ff,Ft])
    exact Fh (fun f:Gal(K / E1)=>f ((1 - z:EZ K):K)) h1
   dsimp only [_z];change ∏ g:(Fi p)ˣ,((E_ p K).symm g (Ge K ((1 - z:EZ K):K)))^θ.coeff g=_;simp_rw[dn];simp_rw[<- Yq (Ge K)];rw[<- G4];change Ge K (_z p θ ((1 - z:EZ K):K))=_;rw[ai];rfl
  rw[bj];rfl
 let ξ:EZ K:=((x:EZ K) - z)*E9 K ((x:EZ K) - z)
 have b7:ξ=((1 - z)*E9 K (1 - z))*(α*E9 K α):=by
  dsimp only [ξ]
  have hc:E9 K ((x:EZ K) - z)=
    E9 K (1 - z)*E9 K α:=by
   rw[<- Ff,ap]
  rw[hc,<- ap];ring
 have an:(ξ:K)≠0:=by
  rw[b7];push_cast
  have h1:((E9 K (1 - z):EZ K):K)≠0:=by change Ge K ((1 - z:EZ K):K)≠0;exact(Gm _ (Ik _)).mpr a8
  have h2:(α:K)≠0:=(Gm _ (Fg (EZ K) K)).mpr ac
  have h3:((E9 K α:EZ K):K)≠0:=by change Ge K (α:K)≠0;exact(Gm _ (Ik _)).mpr h2
  exact GV (GV a8 h1) (GV h2 h3)
 have c0:_z p θ (ξ:K)=((az*v:(EZ K)ˣ).1:K)*β^q:=by rw[b7,A1,Ak,co,ce,show ((az*v:(EZ K)ˣ).1:K)=(az.1:K)*(v.1:K) from A1 az.1 v.1,F0]
 obtain⟨c,c6,eb,dz⟩:=(bc θ a5).1 (az*v);let γ:K:=(eb.1:K)*_z p θ β
 have ay:_z p (θ*θ) (ξ:K)=(c.1:K)*γ^q:=by rw[A8 _ _ an,c0,Ak,C9,dz,GB,GC,Dv];push_cast;dsimp only [γ];rw[F9];ring
 have ch:(q:EZ K)^2 ∣ ξ - 1:=by
  have ee:(q:EZ K)^2 ∣ (x:EZ K):=by simpa using LZ (FP (EZ K)) en
  have ex:z*E9 K z=1:=by
   apply Fg (EZ K) K;rw[Ff,FD];have t:=F3 p K ((Ge K).restrictScalars E1) hz.pow_eq_one
   have e2:E_ p K ((Ge K).restrictScalars E1)=-1:=by rw[<- _m (K:=K) op,Gf]
   rw[e2] at t
   have dx:((-1:(Fi p)ˣ).val.val)=p - 1:=by
    have :(-1:Fi p)=((p - 1:E3):Fi p):=by rw[Ms hp.pos,Hv,I7,Rf]
    change(-1:Fi p).val=p - 1
    rw[this,Lf (by omega)]
   rw[dx] at t;have cz:Ge K (z:K)=(z:K)^(p - 1):=(Fh (algebraMap (EZ K) K) t).trans (Fn _ _ _);change(z:K)*Ge K (z:K)=1;rw[cz,<- HR,FH hp.pos,be.pow_eq_one]
  have ck:ξ - 1=(x:EZ K)*((x:EZ K) - z - E9 K z):=by dsimp only [ξ];rw[Gj,G8];linear_combination ex
  rw[ck];exact FL ee _
 have ca:c∈_w p q z:=by
  let ab (g:(Fi p)ˣ):E3:=((θ*θ).coeff g).toNat;let aa (g:(Fi p)ˣ):E3:=(-((θ*θ).coeff g)).toNat
  have bb (g:(Fi p)ˣ):(θ*θ).coeff g=(ab g:E2) - (aa g:E2):=by dsimp only [ab,aa];omega
  let o:EZ K:=∏ g:(Fi p)ˣ,((E_ p K).symm g•ξ)^ab g;let i:EZ K:=∏ g:(Fi p)ˣ,((E_ p K).symm g•ξ)^aa g
  have bn (f:(Fi p)ˣ->E3):(q:EZ K)^2 ∣ (∏ g:(Fi p)ˣ,((E_ p K).symm g•ξ)^f g) - 1:=by
   have e0:∀ S:HK (Fi p)ˣ,
     (q:EZ K)^2 ∣ (∏ g∈S,((E_ p K).symm g•ξ)^f g) - 1:=fun S=>by
    induction S using GS with
    | empty=>simp
    | @insert g S hg ih =>
     rw[GG hg]
     have ev:(q:EZ K)^2 ∣ ((E_ p K).symm g•ξ) - 1:=by have:=LZ (QI Gal(K / E1) (EZ K) ((E_ p K).symm g)) ch;rw[Fn,FX,Gj,FD] at this;exact this
     have em:(q:EZ K)^2 ∣ ((E_ p K).symm g•ξ)^f g - 1:=
      ev.trans (by simpa using Kc ((E_ p K).symm g•ξ) 1 (f g))
     have dh:((E_ p K).symm g•ξ)^f g*(∏ a∈S,((E_ p K).symm a•ξ)^f a) - 1=(((E_ p K).symm g•ξ)^f g - 1)*(∏ a∈S,((E_ p K).symm a•ξ)^f a)+
       ((∏ a∈S,((E_ p K).symm a•ξ)^f a) - 1):=by ring
     rw[dh];exact M7 (FL em _) ih
   exact e0 FN
  have cp:(q:EZ K)^2 ∣ o - 1:=bn ab;have cb:(q:EZ K)^2 ∣ i - 1:=bn aa
  have al:(i:K)≠0:=by
   dsimp only [i];push_cast
   exact JN.mpr fun g _ =>
    Gb _ ((Gm _ (Ik _)).mpr an)
  have bt:_z p (θ*θ) (ξ:K)=(o:K) / (i:K):=by
   dsimp only [_z,o,i];push_cast;rw[<- Mc]
   refine Fu rfl fun g _=>by
    rw[bb g,zpow_sub₀ ((Gm _ (Ik _)).mpr an),GZ,GZ];rfl
  let da:K:=(i:K)*γ
  have b0:da^q=((i^(q - 1)*o*(c⁻¹).1:EZ K):K):=by
   have h1:(i:K)*(c.1:K)*γ^q=(o:K):=by have:=bt.symm.trans ay;rw[Rj al] at this;linear_combination -this
   have d2:((c⁻¹).1:K)*(c.1:K)=1:=by rw[<- A1,UN];rfl
   have h2:γ^q=(o:K) / (i:K)*((c⁻¹).1:K):=by
    have dr:(c.1:K)≠0:=(Gm _ (Fg (EZ K) K)).mpr
     (X6 c)
    rw[Ft _ ((c⁻¹).1:K)];apply Gx dr;apply Gx al;rw[<- F0 (c.1:K) ((c⁻¹).1:K),Ft (c.1:K) ((c⁻¹).1:K),d2,F7,K0 _ al];linear_combination h1
   dsimp only [da];rw[F9,h2];push_cast
   have dd:(i:K)^q=(i:K)^(q - 1)*(i:K):=by rw[<- Gu,FH hq.pos]
   rw[dd,F0 ((i:K)^(q - 1)),<- F0 (i:K) ((o:K) / (i:K)),K0 _ al];ring
  have cy:OF E2 da:=J3 hq.pos (b0 ▸ (i^(q - 1)*o*(c⁻¹).1).2);let δ:EZ K:=⟨da,cy⟩
  have cd:δ^q=i^(q - 1)*o*(c⁻¹).1:=
   Fg (EZ K) K (by rw[Fn];exact b0)
  have b9:c⁻¹∈_w p q z:=by
   refine⟨Lk _ c6.1,δ,?_⟩
   rw[cd,show (c⁻¹).1 - i^(q - 1)*o*(c⁻¹).1=
    -((c⁻¹).1*(i^(q - 1)*o - 1)) by ring,Up]
   have eh:(q:EZ K)^2 ∣ i^(q - 1) - 1:=
    cb.trans (by simpa using Kc i 1 (q - 1))
   have cc:(q:EZ K)^2 ∣ i^(q - 1)*o - 1:=by
    rw[show i^(q - 1)*o - 1=(i^(q - 1) - 1)*o+(o - 1) by ring]
    exact M7 (FL eh _) cp
   exact Gp cc _
  simpa using Lk _ b9
 obtain⟨ec,dy⟩:=(bc θ a5).2.1 c ca;let η:K:=(ec.1:K)*_z p θ γ
 have c1:_z p (θ*θ*θ) (ξ:K)=η^q:=by rw[F0,A8 _ _ an,ay,Ak,C9,dy,GC,Dv];push_cast;dsimp only [η];rw[F9]
 let n:Fs E2 (Fi p)ˣ:=(1+Fp (-1:(Fi p)ˣ) 1)*(θ*θ*θ)
 have b3:((x:K) - (z:K))≠0:=by
  intro h0;have ds:(x:K)=(z:K):=sub_eq_zero.mp h0
  have cm:x^p=1:=by
   have :(x:K)^p=1:=by rw[ds,be.pow_eq_one]
   exact_mod_cast this
  exact bp (op.pow_injective (by dsimp only;rw[cm,GM]))
 have cl:_z p n ((x:K) - (z:K))=η^q:=by rw[<- c1];dsimp only [n];rw[Ft,A8 _ _ b3];congr 1;rw[Ct _ _ b3,show (1:Fs E2 (Fi p)ˣ)=Fp 1 1 from rfl,Bx,Bx,FD,IK,Uk,Uk,_m (K:=K) op];dsimp only [ξ];push_cast;rfl
 have c5 (g:(Fi p)ˣ):n.coeff (-g)=n.coeff g:=by
  have h1:Fp (-1:(Fi p)ˣ) (1:E2)*n=n:=by dsimp only [n];rw[<- F0,LW,F8,Il,NF,neg_neg,F8,Mj];rfl
  have hc:=Fh (fun f:Fs E2 (Fi p)ˣ=>f.coeff (-g)) h1
  rw[HE g (by
   intro m _;exact⟨fun hm=>Qr (a:=(-1:(Fi p)ˣ)) (by rw[hm,NF]),
                                                    fun hm=>by rw[hm,NF]⟩),F7] at hc
  exact hc.symm
 have d0:FW (Fi p)ˣ (FP (Fi q)) n=(2:Fi q)•j.val:=by
  dsimp only [n];rw[Ff,Ff,Ff,IT,FD,a5,j.idem,j.idem]
  have de:FW (Fi p)ˣ (FP (Fi q))
    (Fp (-1:(Fi p)ˣ) 1)=Fp (-1:(Fi p)ˣ) (1:Fi q):=by
   ext g;rw[G3]
   by_cases hg:g=-1
   ·subst hg;simp[Gr]
   ·rw[show (Fp (-1:(Fi p)ˣ) (1:E2)).coeff g=0 from Iw hg,show (Fp (-1:(Fi p)ˣ) (1:Fi q)).coeff g=0 from Iw hg,La]
  rw[de,S7,F7,cw,two_smul]
 have cs:∃ ba:(Fi p)ˣ,¬ (q:E2) ∣ n.coeff ba:=by
  by_contra hall
  push Not at hall
  have h0:FW (Fi p)ˣ (FP (Fi q)) n=0:=by ext g;rw[G3,JC];exact(Hs (n.coeff g) q).mpr (hall g)
  rw[d0] at h0
  have ei:(2:Fi q)≠0:=by
   intro h2
   have:=HM (by decide) ((Gi 2 q).mp h2)
   omega
  have f0:j.val=0:=by have :Fact q.Prime:=⟨hq⟩;have h1:=Fh ((2:Fi q)⁻¹•·) h0;rw[Yp,Ji ei,VW,Uq] at h1;exact h1
  exact j.ne_zero f0
 have bz:∑ g:(Fi p)ˣ,n.coeff g=0:=by
  have cr (a b:Fs E2 (Fi p)ˣ) :
    ∑ g:(Fi p)ˣ,(a*b).coeff g=(∑ g:(Fi p)ˣ,a.coeff g)*(∑ g:(Fi p)ˣ,b.coeff g):=by
   induction a using Is with
   | zero=>simp
   | add fa fb dm e1 =>
    simp_rw[S7,OO,O_,G_,dm,e1,S7]
   | single g c =>
    have hc (h:(Fi p)ˣ):(Fp g c*b).coeff h=c*b.coeff (g⁻¹*h):=
     HE (g⁻¹*h) (by
      intro m _;exact⟨fun hm=>Qd hm,fun hm=>by rw[hm,Kb]⟩)
    simp_rw[hc,<- GR]
    have hs:∑ h:(Fi p)ˣ,(Fp g c).coeff h=c:=by
     rw[GN g]
     ·simp[Gr]
     ·intro h _ cq;exact Iw cq
     ·intro h;exact(h (Fx g)).elim
    rw[hs];congr 1;exact H9 (Kz g⁻¹) _ _ fun _=>rfl
  dsimp only [n];rw[cr,cr,cr,b1,mul_zero,mul_zero]
 let af (d:Gal(K / E1)):E3:=(n.coeff (E_ p K d) % (q:E2)).toNat;let ah (d:Gal(K / E1)):E3:=((-n.coeff (E_ p K d)) % (q:E2)).toNat
 have ed:(∑ d:Gal(K / E1),af d)+(∑ d:Gal(K / E1),ah d)<=q*(p - 1):=by
  rw[<- G_]
  have du (d:Gal(K / E1)):af d+ah d<=q:=by
   dsimp only [af,ah];have ag:(0:E2) < q:=HI.mpr hq.pos;have h1:=MH (n.coeff (E_ p K d)) ag.ne';have h2:=MH (-n.coeff (E_ p K d)) ag.ne'
   have e5:(n.coeff (E_ p K d) % (q:E2))+
     ((-n.coeff (E_ p K d)) % (q:E2))<=q:=by
    by_cases hd:(q:E2) ∣ n.coeff (E_ p K d)
    ·have fg:n.coeff (E_ p K d) % (q:E2)=0:=Sy hd;have fd:(-n.coeff (E_ p K d)) % (q:E2)=0:=Sy (dvd_neg.mpr hd);omega
    ·have f6:n.coeff (E_ p K d) % (q:E2)≠0:=fun h=>hd (Sz h);have f8:=Ra (n.coeff (E_ p K d)) ag
     have f9:(-n.coeff (E_ p K d)) % (q:E2)=(q:E2) - n.coeff (E_ p K d) % (q:E2):=by
      have bw:(q:E2) ∣ ((q:E2) - n.coeff (E_ p K d) % (q:E2)) - (-n.coeff (E_ p K d)):=by
       have cg:=LB (n.coeff (E_ p K d)) (q:E2)
       exact⟨n.coeff (E_ p K d) / (q:E2)+1,by linarith⟩
      have c7:(-n.coeff (E_ p K d)) % (q:E2)=((q:E2) - n.coeff (E_ p K d) % (q:E2)) % (q:E2):=Ia.mpr bw
      have cf:((q:E2) - n.coeff (E_ p K d) % (q:E2)) % (q:E2)=(q:E2) - n.coeff (E_ p K d) % (q:E2):=
       Int.emod_eq_of_lt (by omega) (by omega)
      exact c7.trans cf
     omega
   omega
  calc
   ∑ d:Gal(K / E1),(af d+ah d)
    <=∑ _:Gal(K / E1),q:=H5 fun d _=>du d
   _=q*(p - 1):=by rw[G1,GU,G9 (E_ p K).toEquiv,MK p,Ht,Ft]
 have a3:∀ (s:E2),(s=1\/s=-1) ->(∑ d:Gal(K / E1),((s*n.coeff (E_ p K d)) % (q:E2)).toNat)<=q*(p - 1) / 2 ->
   False:=by
  intro s hs ep;let Θ (d:Gal(K / E1)):E3:=((s*n.coeff (E_ p K d)) % (q:E2)).toNat;have ag:(0:E2) < q:=HI.mpr hq.pos;have ae (d:Gal(K / E1)):(Θ d:E2)=(s*n.coeff (E_ p K d)) % (q:E2):=K6 (MH _ ag.ne')
  have d3 (d:Gal(K / E1)):Θ d < q:=by have:=Ra (s*n.coeff (E_ p K d)) ag;have:=ae d;omega
  have br (d:Gal(K / E1)):Θ (((Ge K).restrictScalars E1)*d)=Θ d:=by
   dsimp only [Θ]
   rw[Ff,show E_ p K ((Ge K).restrictScalars E1)=-1 from by
    rw[<- _m (K:=K) op,Gf],NF,c5]
  obtain⟨ba,cv⟩:=cs;let bg:=(E_ p K).symm ba
  have b6:∃ d,Θ d≠0:=⟨bg,fun h0=>by
   have dw:(s*n.coeff ba) % (q:E2)=0:=by have h1:=ae bg;simp only [bg,Gf] at h1;rw[h0,RP] at h1;exact h1.symm
   have am:(q:E2) ∣ s*n.coeff ba:=Sz dw
   rcases hs with rfl | rfl
   ·rw[F7] at am;exact cv am
   ·rw[NF,Up] at am;exact cv am⟩
  have b2:q ∣ ∑ d:Gal(K / E1),Θ d:=by
   suffices (q:E2) ∣ ∑ d:Gal(K / E1),(Θ d:E2) by
    rw[<- QJ] at this;exact KS.mp this
   have cn:(q:E2) ∣ ∑ d:Gal(K / E1),((Θ d:E2) - s*n.coeff (E_ p K d)):=by
    refine Lt fun d _=>?_;rw[ae d]
    exact⟨-(s*n.coeff (E_ p K d) / (q:E2)),by
     have:=LB (s*n.coeff (E_ p K d)) (q:E2);linarith⟩
   have c4:∑ d:Gal(K / E1),s*n.coeff (E_ p K d)=0:=by rw[<- GR,H9 (E_ p K).toEquiv (fun d=>n.coeff (E_ p K d)) (fun g=>n.coeff g) (fun _=>rfl),bz,mul_zero]
   rw[GX,c4,Rb] at cn;exact cn
  have ci:∃ e7:K,e7^q=∏ d:Gal(K / E1),((x:K) - d (z:K))^(Θ d):=by
   let dk (d:Gal(K / E1)):E2:=(s*n.coeff (E_ p K d)) / (q:E2);let di:K:=∏ d:Gal(K / E1),((x:K) - d (z:K))^(-dk d);refine⟨η^s*di,?_⟩;rw[F9,<- GZ,<- Mn,Ft s (q:E2),Mn,GZ,<- cl]
   have d8:(_z p n ((x:K) - (z:K)))^s=
     ∏ d:Gal(K / E1),((x:K) - d (z:K))^(s*n.coeff (E_ p K d)):=by
    dsimp only [_z];rw[<- We];refine Ii (E_ p K).symm.toEquiv _ _ fun g=>?_;change((E_ p K).symm g ((x:K) - (z:K))^n.coeff g)^s=((x:K) - (E_ p K).symm g (z:K))^(s*n.coeff (E_ p K ((E_ p K).symm g)));rw[Gf,Gj,G8,<- Mn,Ft _ s]
   rw[d8];dsimp only [di];rw[<- He,<- FI];refine Fu rfl fun d _=>?_
   have d7:((x:K) - d (z:K))≠0:=by
    have h1:((x:K) - d (z:K))=d ((x:K) - (z:K)):=by rw[Gj,show d (x:K)=(x:K) from G8 d x]
    rw[h1];exact(Gm _ (Ik _)).mpr b3
   rw[<- GZ,<- Mn,<- Yr d7,<- GZ,ae d];congr 1;dsimp only [dk];have cg:=LB (s*n.coeff (E_ p K d)) (q:E2);linarith
  have c2:=Er hq op oq f2 lt hz hx hy e Θ br b6 b2 ep ci;obtain⟨d,dc⟩:=b6;have fc:=HM (GF dc) (c2 d);have f7:=d3 d;omega
 by_cases h1:(∑ d:Gal(K / E1),af d)<=q*(p - 1) / 2
 ·exact a3 1 (Nb rfl) (by simpa [af] using h1)
 ·exact a3 (-1) (KC rfl) (by
   have h2:∑ d:Gal(K / E1),ah d<=q*(p - 1) / 2:=by omega
   simpa [ah] using h2)
lemma catalan :
  ∀ x m y n:E3,2<=x->2<=m->2<=y->2<=n->x^m+1=y^n ->
   x^m=8/\y^n=9:=by
 apply DY;intro p q x y c i op b lt f g e _ _ _;obtain⟨j,a,_⟩:=C3 c i op b lt f g e;obtain⟨d,h⟩:=_5 c i op b lt f g e
 exact⟨(Gl _ (by decide:2≠0)).trans h,by omega,d,Nb (EJ c i op b lt f g e),a⟩
end
end Consecutive
theorem OMA.solution : type_of% @OMA.S_oeis_a102297.main := Consecutive.catalan
