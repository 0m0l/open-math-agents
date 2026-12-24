import OMAStatements.S_mo_207238
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.Tactic.NormNum.Prime
open scoped ModularForm Manifold
noncomputable section
open AdjoinRoot renaming of->Vi,powerBasis_gen->WT,eval₂_root->G3,powerBasis->Gg,root->Uo
open Algebra renaming norm->KK,adjoin->Zo,leftMulMatrix->ZG,norm_eq_matrix_det->YZ
open Algebra renaming leftMulMatrix_eq_repr_mul->Wm,norm_algebraMap->Gn,smul_def->UE
open ArithmeticFunction renaming ofPowerSeries->KA,mul_apply->XM
open Asymptotics renaming isBigO_of_le->ZR,isBigO_iff->Xh
open Classical renaming propDecidable->Xg,choose_spec->Gm,choose->Un
open Complex renaming I->J7,normSq->Jg,exp->Jl,mul_im->Jt,ofReal_intCast->JL,norm_exp->JP
open Complex renaming norm_real->JQ,mul_re->JT,ofReal_im->Kz,exp_nat_mul->KQ,ofReal_ne_zero->V4
open Complex renaming exp_add->Vc,normSq_pos->Vw,norm_exp_ofReal_mul_I->VD,ofReal_natCast->VV
open Complex renaming im_ofReal_mul->Z5,ofReal_re->Za,sq_norm->Y3,ofReal_add->Y9,ext->Yd,I_sq->Yl
open Complex renaming I_re->Ym,I_im->Yn,sin_ofReal_re->YB,sin_ofReal_im->YC,mul_conj->YG
open Complex renaming isPrimitiveRoot_exp->YT,cpow_def_of_ne_zero->YU,ofReal_inv->YW,ofReal_div->YX
open Complex renaming add_im->YY,exp_mul_I->Xd,exp_eq_one_iff->Xs,normSq_ofReal->XE
open Complex renaming normSq_nonneg->XF,cos_ofReal_re->XG,cos_ofReal_im->XH,ofReal_zero->W3
open Complex renaming ofReal_pow->We,ofReal_one->Wf,normSq_mul->Wg,I_ne_zero->Wq,sin->WJ,cos->WK
open Complex renaming arg->WL,arg_ofReal_of_nonneg->WS,one_im->WY,inv_re->WZ,im->G0,div_im->G1
open Complex renaming add_re->G2,normSq_eq_norm_sq->Ga,norm_natCast->GZ,normSq_conj->Ua
open Complex renaming exp_ne_zero->Ub,ofRealCLM->Uz,zero_im->UJ
open CongruenceSubgroup renaming Gamma1->VM,Gamma1_mem->Y2
open ContinuousAlgEquiv renaming refl_apply->Yg
open Equiv renaming mulLeft₀->V5,prodComm->Vn,mulRight₀->WB,mulLeft₀_apply->GY
open Filter renaming cocompact->KP,mem_cocompact->YM,Tendsto->XY,eventually_atTop->Gz,atTop->GI
open Filter.Eventually renaming of_forall->Kr
open Fin renaming sum_univ_eq_sum_range->Vy,sum_univ_two->Z6,ext->Gl,ext_iff->UD
open Finset renaming range->QS,sum_congr->QT,mem_range->QW,mem_filter->QY,univ->J2,mem_univ->J5
open Finset renaming mul_sum->J6,ne_of_mem_erase->Ja,Icc->Jd,mem_erase->Jf,filter->Jk
open Finset renaming mem_product->Jm,add_sum_erase->Jo,sum_mul->Jx,mem_Icc->Jy,sum_const->JC
open Finset renaming mem_image->JE,card_univ->JW,sum_comm->JX,sum_insert->K5,mem_insert->K6
open Finset renaming card_erase_of_mem->Ka,sum_bij->Kd,sum_range_succ->Kk,mem_singleton->Kp
open Finset renaming mem_insert_of_mem->Kx,image->KE,induction_on->KL,sum_fiberwise_of_maps_to->KW
open Finset renaming sum_add_distrib->Vl,mem_insert_self->Vm,sum_eq_zero->Vx
open Finset renaming card_eq_sum_card_image->VG,mem_of_mem_erase->VJ,sum_subset->Zb,sum_product'->Zn
open Finset renaming mem_sdiff->Zr,eq_of_subset_of_card_le->Zs,card_pair->Zt
open Finset renaming card_image_of_injective->Zu,card_range->ZL,sum_singleton->ZP,card_le_card->ZW
open Finset renaming sum_le_card_nsmul->Y1,sum_product->Yc,sum_neg_distrib->Ys,sum_le_sum->Yt
open Finset renaming sum_filter->Yu,mem_Ico->Yv,sum_range_zero->YF,sum_image->YH,notMem_empty->YS
open Finset renaming sum_range_succ'->Xy,Ico->Xz,sum_pair->XC,card_bij->XD,card_singleton->XL
open Finset renaming card_filter_add_card_filter_not->XX,sum_filter_add_sum_filter_not->W7
open Finset renaming card_product->W8,subset_univ->Wk,mem_subtype->Wl,card_empty->Ww
open Finset renaming card_sdiff_of_subset->WX,mem_image_of_mem->Gx,card_eq_sum_ones->Gy
open Finset renaming sum_sub_distrib->GH,sum_const_zero->GX,sum_eq_single->U7,single_le_sum->U8
open Finset renaming card_image_le->U9,notMem_erase->Um,sum_mul_sum->Ux,sum_ite_eq'->Uy
open Finset renaming sum_nonneg->UC,sum_union->UH,sum_range->UI,sum_bij'->UM
open Fintype renaming sum_bijective->K8,card->Vb,card_prod->VI,card_congr->Z3,sum_equiv->Z9
open Fintype renaming card_fin->Zm,sum_prod_type->YA,sum_prod_type'->Xr
open Fintype renaming bijective_iff_injective_and_card->XB,card_units->Wd,card_option->U6
open Fintype renaming sum_congr->Uw,ofFinite->UB
open FourierTransform renaming fourier->Vv
open Function renaming Periodic->Jq,rightInverse_invFun->Kg,comp_apply->Kt,Injective->KF
open Function renaming leftInverse_invFun->VT,invFun->Z8,Bijective->YV,Surjective->GW,uncurry->Uu
open Function renaming support->Uv
open Function.Periodic renaming qParam->Jb
open Ideal renaming mem_span_singleton->JY,mem_map_iff_of_surjective->Kw,span->KR,mem_map_of_mem->Vh
open Ideal renaming map->VL,subset_span->ZN,span_singleton_eq_span_singleton->ZQ
open Ideal renaming span_singleton_prime->X4,mem_bot->Gw,ext->GG
open Int renaming emod_nonneg->Jc,toNat_of_nonneg->Jh,mul_ediv_add_emod->Js,emod_lt_of_pos->Ju
open Int renaming natAbs_of_nonneg->JA,emod_eq_zero_of_dvd->JN,cast_natCast->JO,castRingHom->Kn
open Int renaming cast_mul->Kq,dvd_of_emod_eq_zero->KC,ofNat_eq_natCast->V3,emod_eq_of_lt->Va
open Int renaming ofNat_dvd->Ve,induction_on->Vk,cast_one->Vr,ofNat->VS,cast_sub->Z2
open Int renaming toNat_natCast->Zf,toNat_lt->Zg,cast_zero->Zl,cast_ofNat->ZD
open Int renaming isCoprime_iff_nat_coprime->ZE,cast_injective->ZF,add_mul_emod_self_right->ZO
open Int renaming coe_castRingHom->Y8,mul_emod_right->Yk,cast_pow->YD,cast_neg->YE
open Int renaming emod_add_mul_ediv->YL,zero_emod->YO,emod_emod->YP,sub_emod->X2,add_emod->X3
open Int renaming mul_emod->XR,natAbs_pos->Wc,eq_one_or_neg_one_of_mul_eq_one'->Wp,natAbs_eq->Wv
open Int renaming cast_sum->WR,ofNat_toNat->Gf,mul_add_emod_self_right->Gk,tendsto_coe_cofinite->GU
open Int renaming natAbs_sq->GV,natCast_dvd_natCast->U5,ediv_eq_zero_of_lt->Uj,cast_add->Uk
open Int renaming card_Icc->Ul,mul_add_ediv_left->Ut
open IntermediateField renaming subset_adjoin->JG,adjoin->Kc,adjoin_le_iff->Vg
open IsCoprime renaming of_isCoprime_of_dvd_right->KV
open IsDedekindDomain renaming HeightOneSpectrum->K4
open IsDedekindDomain.HeightOneSpectrum renaming algebraMap_adicCompletion->Zh
open IsDedekindDomain.HeightOneSpectrum renaming valuation_lt_one_iff_mem->Zk,ext->Yb
open IsDedekindDomain.HeightOneSpectrum renaming denseRange_algebraMap->WI
open IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers renaming isUnit_iff_valued_eq_one->Km
open IsDiscreteValuationRing renaming maximalIdeal->J9,eq_unit_mul_pow_irreducible->Y0
open IsDiscreteValuationRing renaming irreducible_iff_uniformizer->Uh,exists_irreducible->Ui
open IsFractionRing renaming to_map_eq_zero_iff->ZU
open IsLocalRing renaming ResidueField->Kl,maximalIdeal->KD,residue->KG,notMem_maximalIdeal->Yf
open IsLocalRing renaming residue_eq_zero_iff->W6,mem_maximalIdeal->Wo
open IsLocalization renaming sec->G9
open IsUnit renaming of_mul_eq_one->XW
open Matrix renaming SpecialLinearGroup->Ji,det_fin_two_of->Kf,mul_apply->Ky,of->KU,det_fin_two->KY
open Matrix renaming cons_val_zero->KZ,cons_val_one->V7,GeneralLinearGroup->Vt,of_apply->VK
open Matrix renaming map_apply->WH
open Matrix.GeneralLinearGroup renaming upperRightHom->J8,mk''->GS
open Matrix.SpecialLinearGroup renaming mapGL->JI,toGL->X1,map->Xc,map_apply_coe->GP,coe_neg->GQ
open Matrix.SpecialLinearGroup renaming coe_GL_coe_matrix->GR
open MeasureTheory renaming Integrable->Vq,integral_congr_ae->Y7
open MeasureTheory.Integrable renaming mono'->XK
open Metric renaming mem_closedBall->GO,closedBall->UA
open ModularForm renaming SL_slash_apply->JB,slash_def->ZC
open Module renaming finrank->Zq
open MonoidHom renaming coe_mk->VF
open MulChar renaming map_nonunit->VO,one_apply->Xb
open Multiplicative renaming toAdd->Ko
open Nat renaming cast_ne_zero->Jp,prime_dvd_prime_iff_eq->JF,pos_of_ne_zero->JJ,Coprime->KB
open Nat renaming cast_nonneg->KM,Prime->KN,prime_iff_prime_int->KX,gcd->V6,card_eq_fintype_card->Vd
open Nat renaming cast_mul->Vp,mod_lt->VC,cast_pos->VH,le_pred_of_lt->VR,div_add_mod->VU
open Nat renaming totient_prime->Zd,dvd_prime_pow->Ze,le_of_dvd->Zi,exists_prime_and_dvd->Zj
open Nat renaming strong_induction_on->ZB,mem_divisorsAntidiagonal->ZK,cast_ofNat->ZV
open Nat renaming succ_ne_zero->ZZ,mul_div_cancel'->Y6,mul_div_cancel_left->Yq,cast_lt->Yr
open Nat renaming coprime_ordCompl->YR,card_congr->Xf,eq_of_mul_eq_mul_left->Xl,totient->Xn
open Nat renaming succ_sub_succ->Xo,gcd_dvd_right->Xp,add_sub_of_le->Xq,gcd_dvd_left->XA
open Nat renaming cast_sub->XQ,lt_succ_iff->XV,div_lt_of_lt_mul->Wb,card_zmod->Wu,mul_mod_right->WN
open Nat renaming cast_pow->WO,cast_one->WP,card->WQ,mod_eq_of_lt->WW,mul_mod->G8,ordProj_dvd->Gd
open Nat renaming le_add_left->Ge,dvd_gcd_mul_iff_dvd_mul->Gj,cast_zero->GM,cast_succ->GN
open Nat renaming pow_right_injective->U4,sub_zero->Ud,dvd_of_mod_eq_zero->Ue,cast_add->Uf
open Nat renaming card_Icc->Ug,mul_dvd_mul_right->Us
open Nat.Prime renaming factorization_pos_of_dvd->Xa
open NumberField renaming RingOfIntegers->J3
open OMA.S_mo_207238 renaming cyclotomicSubfield->J4,widthOneCuspMatrix->K9,gamma1GL->Z0
open OMA.S_mo_207238 renaming gamma0GL->Z1,firstCuspCoeff->Y5
open OMA.S_mo_207238 renaming HasOnlyPAndPlusMinusOnePrimeFactors->Yz
open OneHom renaming coe_mk->ZA
open Pi renaming smul_apply->Vf,add_apply->X9
open Polynomial renaming cyclotomic->Jv,aeval->Jz,X->Ku,C->Kv,eq_C_of_natDegree_eq_zero->KH
open Polynomial renaming natDegree_cyclotomic->KS,map_cyclotomic->V2,coeff_X_pow->Zp,aeval_X_pow->Ya
open Polynomial renaming aeval_map_algebraMap->Yi,eval₂_eq_eval_map->Yp,aeval_algHom_apply->Yy
open Polynomial renaming aeval_C->YN,natDegree_mul->X0,coeff_C_mul->Xi,coeff_sub->Xw,aeval_def->Xx
open Polynomial renaming cyclotomic_eq_minpoly_rat->XJ,eval₂->XU,degree_eq_natDegree->Wj
open Polynomial renaming monic_X_pow_sub_C->Wt,cyclotomic_prime->WA,finsetSum_coeff->WG
open Polynomial renaming leadingCoeff->WV,isUnit_iff->Gc,coeff_one->Gi,eval_mul->Gs,eval_map->Gt
open Polynomial renaming eval_add->Gv,coeff_X->GC,coe_one->GD,aeval_X->GF,eval_X->GK,eval->Uc
open PowerBasis renaming basis_eq_pow->Xe
open PowerSeries renaming invOfUnit->VX,coeff_one->Zz,mul_invOfUnit->YQ,coeff_mul->Xk,coeff->W2
open Prod renaming ext->Zy,fst->W5,snd->WF
open Rat renaming ringOfIntegersEquiv->J0,num_div_den->Gb,mul_den_eq_num->UL
open Real renaming pi->QX,exp->JK,exp_nonneg->JS,sqrt->JZ,norm_eq_abs->K0,pi_pos->Kj,exp_zero->VE
open Real renaming norm_of_nonneg->VW,rpow_nonneg->Z4,pi_ne_zero->XO,exp_le_exp->XP
open Real renaming sin_pi_div_three->XS,cos_pi_div_three->XT,tsum_eq_tsum_fourier_of_rpow_decay->XZ
open Real renaming fourier_real_eq->W4,exp_lt_one_iff->Wi,sq_sqrt->WD,exp_add->WE,sin_pi_sub->G6
open Real renaming cos_pi_sub->G7,summable_abs_int_rpow->Gh,rpow_neg->GB,fourierChar_apply->U3
open Real renaming rpow_natCast->UK
open RingHom renaming coe_mk->VB,map_det->UF,ext_int->UG
open Set renaming mem_singleton->Zc
open SlashAction renaming slash_mul->K3,slash_one->G5
open SubNegMonoid renaming zsmul_succ'->Vs,zsmul_neg'->Vz
open Subgroup.IsArithmetic renaming isCusp_iff_isCusp_SL2Z->Kh
open Subtype renaming ext->KJ,val->Zx,val_injective->Yx
open Units renaming ext->V9,val_inv_eq_inv_val->VA,mul_inv->VY,mk0->ZJ,inv_mul->Y4,val->YI
open Units renaming val_mul->YK,val_pow_eq_pow_val->Xj,val_one->Gp,val_mk0->Gq
open UpperHalfPlane renaming qExpansion->QU,ofComplex->QV,IsBoundedAtImInfty->QZ
open UpperHalfPlane renaming ofComplex_apply_of_im_pos->Jj,ofComplex_apply_of_im_nonpos->Jw
open UpperHalfPlane renaming denom->JR,analyticAt_cuspFunction_zero->JV,specialLinearGroup_apply->K7
open UpperHalfPlane renaming hasSum_qExpansion->Ke,IsZeroAtImInfty->Ki,isBoundedAtImInfty_iff->KT
open UpperHalfPlane renaming cuspFunction->Zv,isZeroAtImInfty_iff->Xu,coe_smul_of_det_pos->Xv
open UpperHalfPlane renaming qExpansion_coeff->XN,atImInfty->Ws,coe_mk->WM,num->G4
open Valuation renaming map_add->Z7,map_sub->Ye,ne_zero_iff->Yo,map_neg->W9
open Valuation renaming map_add_eq_of_lt_right->Wa
open Valued renaming v->JD
open WeierstrassCurve renaming variableChange_def->JH,valuation_Δ_aux->JM
open WeierstrassCurve renaming valuation_Δ_aux_eq_of_isIntegral->JU,baseChange->Kb,IsIntegral->V8
open WeierstrassCurve renaming localPowerSeries->VN,VariableChange->VZ,integralModel_a₆_eq->Zw
open WeierstrassCurve renaming map_variableChange->ZI,variableChange_Δ->ZM,b₄->ZX,b₂->ZY
open WeierstrassCurve renaming IsMinimal->Yw,integralModel_a₄_eq->X5,integralModel_a₃_eq->X6
open WeierstrassCurve renaming integralModel_a₂_eq->X7,integralModel_a₁_eq->X8,localPolynomial->Xt
open WeierstrassCurve renaming integralModel->XI,map_map->Wh,map_Δ->Wn,c₄->Wx,b₈->Wy,b₆->Wz
open WeierstrassCurve.Affine renaming equation_iff->Vo
open WithZero renaming exp->KI,exp_nsmul->Vu,ne_zero_iff_exists->VQ,exp_lt_exp->ZT,exp_zero->Yh
open WithZero renaming exp_injective->Xm,exp_add->Wr,exp_le_exp->GJ,exp_neg->Ur
open ZMod renaming intCast_zmod_eq_zero_iff_dvd->J1,natCast_zmod_val->Je,natCast_eq_zero_iff->Jn
open ZMod renaming val_natCast_of_lt->Jr,pow_card_sub_one_eq_one->Ks,natCast_self->KO,card->Vj
open ZMod renaming card_units->VP,natCast_eq_natCast_iff'->ZH,val->ZS,val_lt->Yj,natCast_mod->YJ
open ZMod renaming val_mul->WC,val_natCast->WU,pow_card->GA
open legendreSym renaming mod->U2
open minpoly renaming algHom_eq->Uq
private abbrev aI:=ZMod 941
private abbrev aJ:=ZMod 97
private abbrev aK:=DirichletCharacter ℂ 941
private abbrev aL:=WeierstrassCurve
private abbrev aM:=IntermediateField
private abbrev aN:=Polynomial
private abbrev aO:=@CuspForm
private abbrev aP:=@IsCoprime
private abbrev aQ:=@IsPrimitiveRoot
private abbrev aR:=@Summable
private abbrev aS:=@HasSum
private abbrev aT:=@congrArg
private abbrev aV:=@congr_arg₂
private abbrev aW:=@mul_left_cancel₀
private abbrev aX:=@mul_right_cancel₀
private abbrev aY:=@mul_ne_zero
private abbrev aZ:=@pow_ne_zero
private abbrev e0:=@div_ne_zero
private abbrev e3:=@mdifferentiable_const
private abbrev e4:=@algebraMap
private abbrev e5:=@isUnit_iff_ne_zero
private abbrev e6:=Fin 2
private abbrev e7:=Fin 6
private abbrev e8:=@IsIntegral
private abbrev eB:=@IsSquare
private abbrev eD:=Subgroup
private abbrev eE:=@le_trans
private abbrev eF:=@lt_trans
private abbrev eG:=@le_of_lt
private abbrev eH:=@lt_of_le_of_lt
private abbrev eI:=@lt_of_lt_of_le
private abbrev eJ:=@le_antisymm
private abbrev eK:=@mul_nonneg
private abbrev eL:=@div_nonneg
private abbrev eM:=@mul_pos
private abbrev eN:=@div_pos
private abbrev eO:=@add_pos
private abbrev eP:=@sq_nonneg
private abbrev eQ:=@norm_nonneg
private abbrev eR:=@mul_le_mul_of_nonneg_left
private abbrev eS:=@mul_le_mul_of_nonneg_right
private abbrev eT:=@div_le_div_of_nonneg_right
private abbrev eU:=@continuous_const
private abbrev eV:=@zero_lt_one
private abbrev eW:=@zero_lt_two
private abbrev eX:=@dvd_refl
private abbrev eY:=@dvd_trans
private abbrev eZ:=@dvd_zero
private abbrev Q00:=@eq_or_ne
private abbrev Q01:=@lt_or_ge
private abbrev Q02:=@le_total
private abbrev Q03:=@funext
private abbrev Q04:=@absurd
private abbrev Q05:=WeierstrassCurve ℚ
private abbrev Q06:=DirichletCharacter
private abbrev Q07:=Real.sqrt 3
private abbrev Q08:=@tsum_mul_left
private abbrev Q09:=@tsum_mul_right
private abbrev Q0a:=@Continuous
private abbrev Q0b:=Ji (Fin 2) ℤ
private abbrev Q0c:=Vt (Fin 2) ℝ
private abbrev Q0d:=J4 941
private abbrev Q0e:=@mul_eq_zero
private abbrev Q0f:=@sub_ne_zero
private abbrev Q0g:=@one_ne_zero
private abbrev Q0h:=@zero_ne_one
private abbrev Q0i:=@inv_ne_zero
private abbrev Q0j:=@sub_nonneg
private abbrev Q0k:=@sub_pos
private abbrev Q0l:=@inv_pos
private abbrev Q0m:=@pow_pos
private abbrev Q0n:=@pow_nonneg
private abbrev Q0o:=@not_lt
private abbrev Q0p:=@not_le
private abbrev Q0q:=@Classical.byContradiction
private lemma Py:KN 941:=by norm_num
private lemma LQ:KN 97:=by norm_num
private instance EF:Fact (KN 941):=⟨Py⟩
private instance EO:Fact (KN 97):=⟨LQ⟩
private lemma MF : 97≠941∧¬((97:ℤ) ≡ 1 [ZMOD (941:ℤ)])∧¬((97:ℤ) ≡ -1 [ZMOD (941:ℤ)]):=by
 refine⟨by norm_num,?_,?_⟩<;>rw[Int.modEq_iff_dvd]<;>norm_num
private lemma DM {T:ℚ}(_hT:T≠0) (DB:(97:ℤ)∣T.num) : ¬Yz 941 T:=by
 rintro⟨k,m,q,e,hq,c6⟩
 have xT:∀i:Fin m,¬((97:ℤ)∣(q i:ℤ)):=λi hd=>by
  have Lv:97∣q i:=U5.mp hd;rcases (hq i).1.eq_one_or_self_of_dvd 97 Lv with h1 | Dg
  · norm_num at h1
  · rcases (hq i).2 with hc | hc
    · rw[←Dg] at hc;exact MF.2.1 hc
    · rw[←Dg] at hc;exact MF.2.2 hc
 let CO:ℤ:=(941:ℤ)^k.toNat*∏i:Fin m,(q i:ℤ)^(e i).toNat
 let Ta:ℤ:=(941:ℤ)^(-k).toNat*∏i:Fin m,(q i:ℤ)^(-e i).toNat
 have MG:∀(n:ℕ) (a:ℤ),n≠0->(n:ℚ)^a=((n:ℤ)^a.toNat:ℚ)/((n:ℤ)^(-a).toNat:ℚ):=by
  intro n a hn;have hnq:(n:ℚ)≠0:=Jp.mpr hn
  have dL:((n:ℤ)^(-a).toNat:ℚ)≠0:=by push_cast;exact aZ _ hnq
  rw[eq_div_iff dL];push_cast
  rw[←zpow_natCast (n:ℚ) (-a).toNat,←zpow_natCast (n:ℚ) a.toNat,←zpow_add₀ hnq];congr 1;omega
 have bN:T=(CO:ℚ)/(Ta:ℚ):=by
  rw[c6,MG 941 k (by norm_num)]
  have hpr:(∏i:Fin m,(q i:ℚ)^(e i)) =(∏i:Fin m,((q i:ℤ)^(e i).toNat:ℚ)) /
    (∏i:Fin m,((q i:ℤ)^(-e i).toNat:ℚ)):=by
   rw[←Finset.prod_div_distrib];exact Finset.prod_congr rfl λi _=>MG (q i) (e i) (hq i).1.ne_zero
  rw[hpr,div_mul_div_comm];simp[CO,Ta]
 have Ed:(Ta:ℚ)≠0:=by
  simp only[Ta,Kq,YD,JO,Int.cast_prod]
  exact aY (aZ _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr λi _ =>
    aZ _ (Jp.mpr (hq i).1.ne_zero))
 have yU:T.num*Ta=CO*(T.den:ℤ):=by
  have Ao:(T.num:ℚ)/(T.den:ℚ)=(CO:ℚ)/(Ta:ℚ):=by rw[Gb];exact bN
  rw[div_eq_div_iff (Jp.mpr T.pos.ne') Ed] at Ao;exact_mod_cast Ao
 have Az:Prime (97:ℤ):=KX.mp LQ;have E9:(97:ℤ)∣CO*(T.den:ℤ):=yU▸dvd_mul_of_dvd_left DB Ta
 rcases Az.dvd_or_dvd E9 with lN | SV
 · rcases Az.dvd_or_dvd lN with h1 | h2
   · have:=Az.dvd_of_dvd_pow h1;norm_num at this
   · obtain⟨i,_,hi⟩:=Prime.exists_mem_finset_dvd Az h2
     exact xT i (Az.dvd_of_dvd_pow hi)
 · have hnd:¬(97∣T.den):=λhd =>
    Nat.not_coprime_of_dvd_of_dvd (by norm_num:1<97) (Int.natCast_dvd.mp DB) hd T.reduced
   exact hnd (U5.mp SV)
private def Pc (x y:ℕ×ℕ):ℕ×ℕ :=((x.1*y.1+941*941-x.2*y.2)%941,(x.1*y.2+x.2*y.1+941*941-x.2*y.2)%941)
private def F7:ℕ->ℕ×ℕ
 | 0=>(1,0)
 | n+1=>Pc (F7 n) (537,807)
private def Fu (r:ℕ):ℕ :=(758*(2*(F7 r).1+941-(F7 r).2))%941
private def Pt (r:ℕ):ℤ :=if r=0∨r=471 then 1 else if r%3=0 then 2 else -1
private structure Rh where
 c0:aJ
 c1:aJ
 c2:aJ
 c3:aJ
private lemma Rh.ext {a b:Rh}(h0:a.c0=b.c0)(h1:a.c1=b.c1) (h2:a.c2=b.c2) (h3:a.c3=b.c3):a=b:=by
 cases a;cases b;simp_all
private def Hx (x:Rh):Rh :=⟨-x.c3,x.c0-10*x.c3,x.c1-20*x.c3,x.c2-10*x.c3⟩
private def PV (x y:Rh):Rh :=
 let y1:=Hx y;let y2:=Hx y1;let y3:=Hx y2
 ⟨x.c0*y.c0+x.c1*y1.c0+x.c2*y2.c0+x.c3*y3.c0,
 x.c0*y.c1+x.c1*y1.c1+x.c2*y2.c1+x.c3*y3.c1,
 x.c0*y.c2+x.c1*y1.c2+x.c2*y2.c2+x.c3*y3.c2,
 x.c0*y.c3+x.c1*y1.c3+x.c2*y2.c3+x.c3*y3.c3⟩
private instance v1:CommRing Rh where
 zero:=⟨0,0,0,0⟩
 one:=⟨1,0,0,0⟩
 add a b:=⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2,a.c3+b.c3⟩
 neg a:=⟨-a.c0,-a.c1,-a.c2,-a.c3⟩
 sub a b:=⟨a.c0-b.c0,a.c1-b.c1,a.c2-b.c2,a.c3-b.c3⟩
 nsmul n a:=⟨n•a.c0,n•a.c1,n•a.c2,n•a.c3⟩
 zsmul k a:=⟨k•a.c0,k•a.c1,k•a.c2,k•a.c3⟩
 natCast n:=⟨n,0,0,0⟩
 intCast k:=⟨k,0,0,0⟩
 mul:=PV
 add_assoc _ _ _:=Rh.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
 zero_add _:=Rh.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
 add_zero _:=Rh.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
 nsmul_zero _:=Rh.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
 nsmul_succ _ _:=Rh.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
 zsmul_zero' _:=Rh.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
 zsmul_succ' n _:=Rh.ext (Vs n _) (Vs n _) (Vs n _) (Vs n _)
 zsmul_neg' n _:=Rh.ext (Vz n _) (Vz n _) (Vz n _) (Vz n _)
 neg_add_cancel _:=Rh.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel
   _)
 add_comm _ _:=Rh.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
 sub_eq_add_neg _ _:=Rh.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
   (sub_eq_add_neg _ _)
 natCast_zero:=Rh.ext GM rfl rfl rfl
 natCast_succ n:=Rh.ext (GN n) (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm
 intCast_ofNat n:=Rh.ext (JO n) rfl rfl rfl
 intCast_negSucc n:=Rh.ext (Int.cast_negSucc n) neg_zero.symm neg_zero.symm neg_zero.symm
 left_distrib a b c:=by
  change PV a ⟨b.c0+c.c0,b.c1+c.c1,b.c2+c.c2,b.c3+c.c3⟩ =
   ⟨(PV a b).c0+(PV a c).c0,(PV a b).c1+(PV a c).c1,
   (PV a b).c2+(PV a c).c2,(PV a b).c3+(PV a c).c3⟩
  simp only[PV,Hx];exact Rh.ext (by ring) (by ring) (by ring) (by ring)
 right_distrib a b c:=by
  change PV ⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2,a.c3+b.c3⟩ c =
   ⟨(PV a c).c0+(PV b c).c0,(PV a c).c1+(PV b c).c1,
   (PV a c).c2+(PV b c).c2,(PV a c).c3+(PV b c).c3⟩
  simp only[PV,Hx];exact Rh.ext (by ring) (by ring) (by ring) (by ring)
 zero_mul a:=by change PV ⟨0,0,0,0⟩ a=⟨0,0,0,0⟩;simp[PV]
 mul_zero a:=by change PV a ⟨0,0,0,0⟩=⟨0,0,0,0⟩;simp[PV,Hx]
 mul_assoc a b c:=by
  change PV (PV a b) c=PV a (PV b c)
  simp only[PV,Hx];exact Rh.ext (by ring) (by ring) (by ring) (by ring)
 one_mul a:=by change PV ⟨1,0,0,0⟩ a=a;cases a;simp[PV]
 mul_one a:=by change PV a ⟨1,0,0,0⟩=a;cases a;simp[PV,Hx]
 mul_comm a b:=by
  change PV a b=PV b a;simp only[PV,Hx];exact Rh.ext (by ring) (by ring) (by ring) (by ring)
private def N6:Rh:=⟨0,1,0,0⟩
private def P8 (a b:ℕ×ℕ×ℕ×ℕ):ℕ×ℕ×ℕ×ℕ :=
 let (a0,a1,a2,a3):=a;let (b0,b1,b2,b3):=b
 ((a0*(b0)+a1*(96*b3)+a2*(96*b2+10*b3)+a3*(96*b1+10*b2+17*b3))%97,
 (a0*(b1)+a1*(b0+87*b3)+a2*(87*b2+2*b3)+a3*(87*b1+2*b2+83*b3))%97,
 (a0*(b2)+a1*(b1+77*b3)+a2*(b0+77*b2+93*b3)+a3*(77*b1+93*b2+51*b3))%97,
 (a0*(b3)+a1*(b2+87*b3)+a2*(b1+87*b2+80*b3)+a3*(b0+87*b1+80*b2+69*b3))%97)
private def PN (t:ℕ×ℕ×ℕ×ℕ):Rh:=⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩
private lemma RT (a b:ℕ×ℕ×ℕ×ℕ) : PN a*PN b=PN (P8 a b):=by
 rcases a with ⟨a0,a1,a2,a3⟩;rcases b with ⟨b0,b1,b2,b3⟩
 change PV (PN _) (PN _)=PN _;simp only[PN,P8,PV,Hx,YJ,Uf,Vp,ZV];have jZ:(97:aJ)=0:=KO 97
 refine Rh.ext ?_ ?_ ?_ ?_
 · linear_combination
    -((1)*((a1:aJ)*(b3:aJ))+(1)*((a2:aJ)*(b2:aJ))+(1)*((a3:aJ)*(b1:aJ))+(1)*((a3:aJ)*(b3:aJ)))*jZ
 · linear_combination
    -((1)*((a1:aJ)*(b3:aJ))+(1)*((a2:aJ)*(b2:aJ))+(-1)*((a2:aJ)*(b3:aJ))+(1)*((a3:aJ)*(b1:aJ))+(-1)*
     ((a3:aJ)*(b2:aJ))+(9)*((a3:aJ)*(b3:aJ)))*jZ
 · linear_combination
    -((1)*((a1:aJ)*(b3:aJ))+(1)*((a2:aJ)*(b2:aJ))+(-1)*((a2:aJ)*(b3:aJ))+(1)*((a3:aJ)*(b1:aJ))+(-1)*
     ((a3:aJ)*(b2:aJ))+(16)*((a3:aJ)*(b3:aJ)))*jZ
 · linear_combination
    -((1)*((a1:aJ)*(b3:aJ))+(1)*((a2:aJ)*(b2:aJ))+(1)*((a3:aJ)*(b1:aJ))+(7)*((a3:aJ)*(b3:aJ)))*jZ
private lemma DF (m n:ℕ)(a b c:ℕ×ℕ×ℕ×ℕ) (ha:N6^m=PN a) (hb:N6^n=PN b) (hc:P8 a b=c) :
  N6^(m+n)=PN c:=by
 rw[pow_add,ha,hb,RT,hc]
private lemma PO {m n:ℕ}(k:ℕ){a b:ℕ×ℕ×ℕ×ℕ}(c:ℕ×ℕ×ℕ×ℕ)
  (h1:N6^m=PN a) (h2:N6^n=PN b) (hs:m+n=k∧P8 a b=c) :
  N6^k=PN c:=hs.1▸DF m n a b c h1 h2 hs.2
private lemma LO:N6^941=(1:Rh):=by
 have h1:N6^1=PN (0,1,0,0):=pow_one N6;have h2:=PO 2 (0,0,1,0) h1 h1 (by norm_num[P8])
 have h4:=PO 4 (96,87,77,87) h2 h2 (by norm_num[P8])
 have h8:=PO 8 (57,16,79,49) h4 h4 (by norm_num[P8])
 have nK:=PO 16 (90,82,49,66) h8 h8 (by norm_num[P8])
 have a7:=PO 32 (38,41,96,92) nK nK (by norm_num[P8])
 have h64:=PO 64 (50,86,59,42) a7 a7 (by norm_num[P8])
 have g3:=PO 128 (48,62,92,52) h64 h64 (by norm_num[P8])
 have g0:=PO 256 (30,5,17,34) g3 g3 (by norm_num[P8])
 have cV:=PO 512 (55,23,20,63) g0 g0 (by norm_num[P8])
 have cU:=PO 768 (11,73,70,48) cV g0 (by norm_num[P8])
 have cS:=PO 896 (19,92,71,19) cU g3 (by norm_num[P8])
 have cR:=PO 928 (66,49,82,90) cS a7 (by norm_num[P8])
 have cQ:=PO 936 (49,79,16,57) cR h8 (by norm_num[P8])
 have Rz:=PO 940 (87,77,87,96) cQ h4 (by norm_num[P8])
 have NP:=PO 941 (1,0,0,0) Rz h1 (by norm_num[P8]);exact NP
private lemma HT : Jz N6 (Jv 941 ℤ)=(0:Rh):=by
 have Dc:(N6-1)*Jz N6 (Jv 941 ℤ)=0:=by
  rw[WA (R:=ℤ) (p:=941),map_sum]
  have Nf:(∑i∈QS 941,(Jz N6) ((Ku:aN ℤ)^i)) =∑i∈QS 941,N6^i :=QT rfl λi _=>by rw[map_pow,GF]
  rw[Nf,mul_comm,geom_sum_mul,LO,sub_self]
 have rC:N6-1=PN (96,1,0,0):=by
  change Rh.mk (0-1) (1-0) (0-0) (0-0)=PN (96,1,0,0);have jZ:(97:aJ)=0:=KO 97
  exact Rh.ext (by simp[PN];linear_combination -jZ) (by simp[PN]) rfl rfl
 have Hn:PN (66,57,39,30)*(N6-1)=(1:Rh):=by
  rw[rC,RT,show P8 (66,57,39,30) (96,1,0,0)=(1,0,0,0) by
   unfold P8;norm_num]
  rfl
 calc Jz N6 (Jv 941 ℤ)
     = (PN (66,57,39,30)*(N6-1))*Jz N6 (Jv 941 ℤ):=by rw[Hn,one_mul]
   _=0:=by rw[mul_assoc,Dc,mul_zero]
private def HI (n:ℕ):ℕ×ℕ×ℕ×ℕ :=if n<16 then
  if n<8 then
   if n<4 then
    if n<2 then
     if n<1 then(1,0,0,0) else(0,1,0,0)
    else
     if n<3 then(0,0,1,0) else(0,0,0,1)
   else
    if n<6 then
     if n<5 then(96,87,77,87) else(10,2,93,80)
    else
     if n<7 then(17,83,51,69) else(28,6,61,40)
  else
   if n<12 then
    if n<10 then
     if n<9 then(57,16,79,49) else(48,52,6,74)
    else
     if n<11 then(23,84,27,42) else(55,88,20,92)
   else
    if n<14 then
     if n<13 then(5,8,91,70) else(27,81,63,70)
    else
     if n<15 then(27,6,39,42) else(55,92,39,7)
 else
  if n<24 then
   if n<20 then
    if n<18 then
     if n<17 then(90,82,49,66) else(31,12,23,68)
    else
     if n<19 then(29,30,10,22) else(75,3,75,81)
   else
    if n<22 then
     if n<21 then(16,41,32,41) else(56,91,94,10)
    else
     if n<23 then(87,53,85,91) else(6,50,76,48)
  else
   if n<28 then
    if n<26 then
     if n<25 then(49,11,60,81) else(16,15,40,26)
    else
     if n<27 then(71,47,77,71) else(26,40,82,46)
   else
    if n<30 then
     if n<29 then(51,51,90,10) else(87,48,45,87)
    else
     if n<31 then(10,90,54,48) else(49,15,3,59)
private def Rb (n:ℕ):ℕ×ℕ×ℕ×ℕ :=if n<15 then
  if n<7 then
   if n<3 then
    if n<1 then
     (1,0,0,0)
    else
     if n<2 then(38,41,96,92) else(50,86,59,42)
   else
    if n<5 then
     if n<4 then(32,7,20,48) else(48,62,92,52)
    else
     if n<6 then(60,19,45,56) else(23,15,85,46)
  else
   if n<11 then
    if n<9 then
     if n<8 then(34,14,2,59) else(30,5,17,34)
    else
     if n<10 then(73,33,22,44) else(48,64,9,22)
   else
    if n<13 then
     if n<12 then(69,76,84,69) else(75,81,45,65)
    else
     if n<14 then(67,1,46,7) else(24,53,45,3)
 else
  if n<22 then
   if n<18 then
    if n<16 then
     (19,63,83,95)
    else
     if n<17 then(55,23,20,63) else(29,96,34,18)
   else
    if n<20 then
     if n<19 then(87,86,82,75) else(91,35,93,67)
    else
     if n<21 then(52,96,93,85) else(16,37,28,78)
  else
   if n<26 then
    if n<24 then
     if n<23 then(65,31,89,23) else(83,49,1,11)
    else
     if n<25 then(11,73,70,48) else(40,62,30,6)
   else
    if n<28 then
     if n<27 then(29,0,57,2) else(74,20,44,96)
    else
     if n<29 then(19,92,71,19) else(66,49,82,90)
private lemma ME:∀j:ℕ,j<32->N6^j=PN (HI j):=by
 have h0:N6^0=PN (1,0,0,0):=rfl;have h1:N6^1=PN (0,1,0,0):=pow_one N6
 have h2:=PO 2 (0,0,1,0) h1 h1 (by norm_num[P8]);have h3:=PO 3 (0,0,0,1) h2 h1 (by norm_num[P8])
 have h4:=PO 4 (96,87,77,87) h3 h1 (by norm_num[P8])
 have h5:=PO 5 (10,2,93,80) h4 h1 (by norm_num[P8])
 have h6:=PO 6 (17,83,51,69) h5 h1 (by norm_num[P8])
 have h7:=PO 7 (28,6,61,40) h6 h1 (by norm_num[P8])
 have h8:=PO 8 (57,16,79,49) h7 h1 (by norm_num[P8])
 have h9:=PO 9 (48,52,6,74) h8 h1 (by norm_num[P8])
 have RP:=PO 10 (23,84,27,42) h9 h1 (by norm_num[P8])
 have jV:=PO 11 (55,88,20,92) RP h1 (by norm_num[P8])
 have jU:=PO 12 (5,8,91,70) jV h1 (by norm_num[P8])
 have kR:=PO 13 (27,81,63,70) jU h1 (by norm_num[P8])
 have h14:=PO 14 (27,6,39,42) kR h1 (by norm_num[P8])
 have h15:=PO 15 (55,92,39,7) h14 h1 (by norm_num[P8])
 have nK:=PO 16 (90,82,49,66) h15 h1 (by norm_num[P8])
 have h17:=PO 17 (31,12,23,68) nK h1 (by norm_num[P8])
 have h18:=PO 18 (29,30,10,22) h17 h1 (by norm_num[P8])
 have EN:=PO 19 (75,3,75,81) h18 h1 (by norm_num[P8])
 have EC:=PO 20 (16,41,32,41) EN h1 (by norm_num[P8])
 have h21:=PO 21 (56,91,94,10) EC h1 (by norm_num[P8])
 have h22:=PO 22 (87,53,85,91) h21 h1 (by norm_num[P8])
 have nF:=PO 23 (6,50,76,48) h22 h1 (by norm_num[P8])
 have h24:=PO 24 (49,11,60,81) nF h1 (by norm_num[P8])
 have h25:=PO 25 (16,15,40,26) h24 h1 (by norm_num[P8])
 have h26:=PO 26 (71,47,77,71) h25 h1 (by norm_num[P8])
 have h27:=PO 27 (26,40,82,46) h26 h1 (by norm_num[P8])
 have h28:=PO 28 (51,51,90,10) h27 h1 (by norm_num[P8])
 have mL:=PO 29 (87,48,45,87) h28 h1 (by norm_num[P8])
 have h30:=PO 30 (10,90,54,48) mL h1 (by norm_num[P8])
 have h31:=PO 31 (49,15,3,59) h30 h1 (by norm_num[P8]);intro j hj;rcases Q01 j 16 with _ | _
 · interval_cases j
   · exact h0
   · exact h1
   · exact h2
   · exact h3
   · exact h4
   · exact h5
   · exact h6
   · exact h7
   · exact h8
   · exact h9
   · exact RP
   · exact jV
   · exact jU
   · exact kR
   · exact h14
   · exact h15
 · interval_cases j
   · exact nK
   · exact h17
   · exact h18
   · exact EN
   · exact EC
   · exact h21
   · exact h22
   · exact nF
   · exact h24
   · exact h25
   · exact h26
   · exact h27
   · exact h28
   · exact mL
   · exact h30
   · exact h31
private lemma TL:∀k:ℕ,k<30->N6^(32*k)=PN (Rb k):=by
 have b0:N6^0=PN (1,0,0,0):=rfl
 have b1:N6^32=PN (38,41,96,92) :=
  DF 31 1 _ _ (38,41,96,92) (ME 31 (by norm_num)) (show N6^1=PN (0,1,0,0) from pow_one N6)
   (by norm_num[HI,P8])
 have b2:=PO 64 (50,86,59,42) b1 b1 (by norm_num[P8])
 have b3:=PO 96 (32,7,20,48) b2 b1 (by norm_num[P8])
 have b4:=PO 128 (48,62,92,52) b3 b1 (by norm_num[P8])
 have b5:=PO 160 (60,19,45,56) b4 b1 (by norm_num[P8])
 have b6:=PO 192 (23,15,85,46) b5 b1 (by norm_num[P8])
 have b7:=PO 224 (34,14,2,59) b6 b1 (by norm_num[P8])
 have b8:=PO 256 (30,5,17,34) b7 b1 (by norm_num[P8])
 have b9:=PO 288 (73,33,22,44) b8 b1 (by norm_num[P8])
 have b10:=PO 320 (48,64,9,22) b9 b1 (by norm_num[P8])
 have b11:=PO 352 (69,76,84,69) b10 b1 (by norm_num[P8])
 have b12:=PO 384 (75,81,45,65) b11 b1 (by norm_num[P8])
 have b13:=PO 416 (67,1,46,7) b12 b1 (by norm_num[P8])
 have b14:=PO 448 (24,53,45,3) b13 b1 (by norm_num[P8])
 have b15:=PO 480 (19,63,83,95) b14 b1 (by norm_num[P8])
 have b16:=PO 512 (55,23,20,63) b15 b1 (by norm_num[P8])
 have b17:=PO 544 (29,96,34,18) b16 b1 (by norm_num[P8])
 have b18:=PO 576 (87,86,82,75) b17 b1 (by norm_num[P8])
 have b19:=PO 608 (91,35,93,67) b18 b1 (by norm_num[P8])
 have b20:=PO 640 (52,96,93,85) b19 b1 (by norm_num[P8])
 have b21:=PO 672 (16,37,28,78) b20 b1 (by norm_num[P8])
 have b22:=PO 704 (65,31,89,23) b21 b1 (by norm_num[P8])
 have b23:=PO 736 (83,49,1,11) b22 b1 (by norm_num[P8])
 have b24:=PO 768 (11,73,70,48) b23 b1 (by norm_num[P8])
 have b25:=PO 800 (40,62,30,6) b24 b1 (by norm_num[P8])
 have b26:=PO 832 (29,0,57,2) b25 b1 (by norm_num[P8])
 have b27:=PO 864 (74,20,44,96) b26 b1 (by norm_num[P8])
 have b28:=PO 896 (19,92,71,19) b27 b1 (by norm_num[P8])
 have b29:=PO 928 (66,49,82,90) b28 b1 (by norm_num[P8]);intro k hk;rcases Q01 k 15 with _ | _
 · interval_cases k
   · exact b0
   · exact b1
   · exact b2
   · exact b3
   · exact b4
   · exact b5
   · exact b6
   · exact b7
   · exact b8
   · exact b9
   · exact b10
   · exact b11
   · exact b12
   · exact b13
   · exact b14
 · interval_cases k
   · exact b15
   · exact b16
   · exact b17
   · exact b18
   · exact b19
   · exact b20
   · exact b21
   · exact b22
   · exact b23
   · exact b24
   · exact b25
   · exact b26
   · exact b27
   · exact b28
   · exact b29
private def Rc (acc x:ℕ×ℕ×ℕ×ℕ)(w:ℕ):ℕ×ℕ×ℕ×ℕ :=((acc.1+w*x.1)%97,(acc.2.1+w*x.2.1)%97,
 (acc.2.2.1+w*x.2.2.1)%97,(acc.2.2.2+w*x.2.2.2)%97)
private def Dw (r:ℕ):ℕ :=if r=0∨r=471 then 1 else if r%3=0 then 2 else 96
private lemma MM (r:ℕ) : ((Pt r:ℤ):Rh)=PN (Dw r,0,0,0):=by
 have jZ:(97:aJ)=0:=KO 97;unfold Pt Dw;split_ifs
 · change Rh.mk ((1:ℤ):aJ) 0 0 0=_;exact Rh.ext (by simp[PN]) rfl rfl rfl
 · change Rh.mk ((2:ℤ):aJ) 0 0 0=_;exact Rh.ext (by simp[PN]) rfl rfl rfl
 · change Rh.mk ((-1:ℤ):aJ) 0 0 0=_
   exact Rh.ext (by simp[PN];linear_combination -jZ) rfl rfl rfl
private def Fg (n:ℕ):Rh :=∑r∈QS n,((Pt r:ℤ):Rh)*N6^(Fu r)
private def MD (r:ℕ)(st:(ℕ×ℕ)×(ℕ×ℕ×ℕ×ℕ)) : (ℕ×ℕ)×(ℕ×ℕ×ℕ×ℕ) :=
 let e:=(758*(2*st.1.1+941-st.1.2))%941;let xp:=P8 (Rb (e/32)) (HI (e%32))
 (Pc st.1 (537,807),Rc st.2 xp (Dw r))
private lemma R9 (r:ℕ)(u u':ℕ×ℕ)(a a':ℕ×ℕ×ℕ×ℕ) (hu:F7 r=u) (hs:Fg r=PN a) (Hr:MD r (u,a)=(u',a')) :
  F7 (r+1)=u'∧Fg (r+1)=PN a':=by
 have h1:Pc u (537,807)=u':=aT W5 Hr
 have h2:Rc a (P8 (Rb (((758*(2*u.1+941-u.2))%941)/32))
   (HI (((758*(2*u.1+941-u.2))%941)%32))) (Dw r)=a' :=
  aT WF Hr
 refine⟨by rw[F7,hu,h1],?_⟩
 rw[←h2,Fg,Kk,←Fg,hs,MM];set e:=(758*(2*u.1+941-u.2))%941;have gI:Fu r=e:=by simp[Fu,hu,e]
 have he_lt:e<941:=VC _ (by norm_num);have hxe:N6^e=PN (P8 (Rb (e/32)) (HI (e%32))):=by
  conv_lhs=>rw[←VU e 32]
  exact DF _ _ _ _ _ (TL (e/32) (by omega)) (ME (e%32) (VC e (by norm_num))) rfl
 rw[gI,hxe];rcases a with ⟨a0,a1,a2,a3⟩
 rcases P8 (Rb (e/32)) (HI (e%32)) with ⟨x0,x1,x2,x3⟩
 set w:=Dw r
 have kF:PN (a0,a1,a2,a3)+PN (w,0,0,0)*PN (x0,x1,x2,x3) =
   Rh.mk ((a0:aJ)+(w:aJ)*x0) ((a1:aJ)+(w:aJ)*x1) ((a2:aJ)+(w:aJ)*x2) ((a3:aJ)+(w:aJ)*x3):=by
  have hm:PN (w,0,0,0)*PN (x0,x1,x2,x3) =Rh.mk ((w:aJ)*x0) ((w:aJ)*x1) ((w:aJ)*x2) ((w:aJ)*x3):=by
   change PV (PN (w,0,0,0)) (PN (x0,x1,x2,x3))=_;simp only[PV,PN,GM,zero_mul,add_zero]
  rw[hm];rfl
 rw[kF];simp only[Rc,PN,YJ,Uf,Vp]
private def CK:ℕ->ℕ->(ℕ×ℕ)×(ℕ×ℕ×ℕ×ℕ)->(ℕ×ℕ)×(ℕ×ℕ×ℕ×ℕ)
 | _,0,s=>s
 | r,k+1,s=>CK (r+1) k (MD r s)
private lemma LP:∀(k r:ℕ)(u u':ℕ×ℕ)(a a':ℕ×ℕ×ℕ×ℕ),F7 r=u->Fg r=PN a->CK r k (u,a)=(u',a')->
  F7 (r+k)=u'∧Fg (r+k)=PN a'
 | 0,r,_,_,_,_,hu,ha,hs=>⟨by simpa using hu.trans (aT W5 hs),
    by simpa using ha.trans (aT (PN∘WF) hs)⟩
 | k+1,r,u,u',a,a',hu,ha,hs=>by
   obtain⟨h1,h2⟩:=R9 r u _ a _ hu ha rfl
   simpa[Nat.add_assoc,Nat.add_comm 1 k] using LP k (r+1) _ u' _ a' h1 h2 hs
private lemma Fd {P:Prop}(k r r1:ℕ)(u u':ℕ×ℕ)(a a':ℕ×ℕ×ℕ×ℕ) (hr:r+k=r1) (h:F7 r=u∧Fg r=PN a)
  (hs:CK r k (u,a)=(u',a')) (k2:F7 r1=u'∧Fg r1=PN a'->P):P :=
 k2 (by rw[←hr];exact LP k r u u' a a' h.1 h.2 hs)
private lemma mM:F7 240=(268,731)∧Fg 240=PN (12,46,13,21):=by
 have h:F7 0=(1,0)∧Fg 0=PN (0,0,0,0):=⟨rfl,by simp[Fg];rfl⟩
 refine Fd 24 0 24 (1,0) (769,267) (0,0,0,0) (67,64,72,61) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 24 48 (769,267) (640,597) (67,64,72,61) (31,19,30,68) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 48 72 (640,597) (588,74) (31,19,30,68) (42,16,79,3) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 72 96 (588,74) (495,298) (42,16,79,3) (34,49,2,76) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 96 120 (495,298) (910,402) (34,49,2,76) (32,79,27,28) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 120 144 (910,402) (567,622) (32,79,27,28) (69,9,55,89) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 144 168 (567,622) (823,661) (69,9,55,89) (2,87,11,90) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 168 192 (823,661) (15,137) (2,87,11,90) (13,46,74,41) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 192 216 (15,137) (363,322) (13,46,74,41) (24,30,74,73) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 216 240 (363,322) (268,731) (24,30,74,73) (12,46,13,21) (by norm_num) h ?_ λh=>?_
 swap
 · exact h
 all_goals rfl
private lemma Ra:Fg 472=(0:Rh):=by
 have h:=mM
 refine Fd 24 240 264 (268,731) (564,12) (12,46,13,21) (50,13,5,40) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 264 288 (564,12) (475,406) (50,13,5,40) (14,28,84,66) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 288 312 (475,406) (921,346) (14,28,84,66) (25,78,3,44) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 312 336 (921,346) (453,854) (25,78,3,44) (93,68,20,54) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 336 360 (453,854) (832,115) (93,68,20,54) (84,76,84,24) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 360 384 (832,115) (276,397) (84,76,84,24) (48,1,70,50) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 384 408 (276,397) (853,96) (48,1,70,50) (52,56,47,35) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 408 432 (853,96) (796,230) (52,56,47,35) (44,4,68,40) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 24 432 456 (796,230) (229,524) (44,4,68,40) (56,20,5,39) (by norm_num) h ?_ λh=>?_
 swap
 refine Fd 16 456 472 (229,524) (404,134) (56,20,5,39) (0,0,0,0) (by norm_num) h ?_ λh=>?_
 swap
 · exact h.2.trans (Rh.ext rfl rfl rfl rfl)
 all_goals rfl
private def PF:aN ℤ :=∑r∈QS 472,Kv (Pt r)*Ku^(Fu r)
private lemma RI:Jz N6 PF=(0:Rh):=by simp only[PF,map_sum,map_mul,YN,Ya];exact Ra
private def UR:ℂ :=Jl (2*(QX:ℂ)*J7/(941:ℂ))
private lemma Po:aQ UR 941 :=YT 941 (by norm_num)
private lemma RH:UR∈Q0d :=JG ℚ {UR} (Zc UR)
private def Pn:Q0d :=⟨UR,RH⟩
private lemma F3:aQ Pn 941:=by
 refine IsPrimitiveRoot.of_map_of_injective (f:=(Q0d).val) ?_ Yx
 exact Po
private lemma Hf:minpoly ℚ Pn=Jv 941 ℚ :=(XJ F3 (by norm_num)).symm
private lemma Fs:e8 ℤ Pn:=by
 refine⟨Jv 941 ℤ,Jv.monic 941 ℤ,?_⟩
 have h:=F3.isRoot_cyclotomic (by norm_num)
 rw[Polynomial.IsRoot.def,←Polynomial.map_cyclotomic_int] at h;rwa[Gt] at h
private lemma Dn:minpoly ℤ Pn=Jv 941 ℤ:=by
 have h1:=minpoly.isIntegrallyClosed_eq_field_fractions' ℚ Fs;rw[Hf] at h1
 apply Polynomial.map_injective (e4 ℤ ℚ) ZF
 rw[←h1,V2]
private lemma Nz : Zo ℚ ({Pn}:Set (Q0d))=⊤:=by
 rw[eq_top_iff];rintro⟨y,hy⟩ _;have fQ:e8 ℚ UR:=by
  refine⟨Jv 941 ℚ,Jv.monic 941 ℚ,?_⟩
  have h:=Po.isRoot_cyclotomic (by norm_num);rw[Polynomial.IsRoot.def,←V2 941 (e4 ℚ ℂ),Gt] at h
  exact h
 have CQ:y∈Zo ℚ ({UR}:Set ℂ):=by
  let A:=Zo ℚ ({UR}:Set ℂ)
  have wQ:∀a:A,e8 ℚ a:=λ⟨x,hx⟩=>by
   have hx':e8 ℚ x :=Algebra.adjoin_induction (λz hz=>by rw[Set.mem_singleton_iff.mp hz];exact fQ)
     (λq=>isIntegral_algebraMap) (λ_ _ _ _=>IsIntegral.add)
     (λ_ _ _ _=>IsIntegral.mul) hx
   exact(isIntegral_algHom_iff A.val Yx).mp hx'
  have:Algebra.IsIntegral ℚ A:=⟨wQ⟩
  have yH:IsField A:=isField_of_isIntegral_of_isField' (Field.toIsField ℚ)
  let F:aM ℚ ℂ :={A.toSubring with
    algebraMap_mem':=A.algebraMap_mem
    inv_mem':=λx hx=>by
     by_cases RF:x=0
     · subst RF;rw[inv_zero];exact A.zero_mem
     · rcases yH.mul_inv_cancel (a:=⟨x,hx⟩) (λh=>RF (aT Zx h)) with ⟨b,hb⟩
       rw[inv_eq_of_mul_eq_one_right (aT Zx hb)];exact b.2}
  have L6:Q0d≤F:=by change Kc ℚ _≤F;rw[Vg];rintro _ rfl;exact Algebra.subset_adjoin (Zc UR)
  exact L6 hy
 rw[Algebra.adjoin_singleton_eq_range_aeval] at CQ ⊢;rcases CQ with ⟨P,hP⟩
 refine⟨P,KJ ?_⟩
 have LY:=Yy (Q0d).val Pn P;exact LY.symm.trans hP
private def NI : PowerBasis ℚ (Q0d) :=(Zo.powerBasis' (Fs.tower_top (R:=ℤ))).map
  ((Subalgebra.equivOfEq _ _ Nz).trans Subalgebra.topEquiv)
private lemma Sv:NI.gen=Pn:=by simp[NI,Zo.powerBasis'_gen]
private lemma Rd:NI.dim=940:=by change (minpoly ℚ Pn).natDegree=940;rw[Hf,KS,Zd Py]
private instance jX : Module.Finite ℚ (Q0d) :=NI.finite
private lemma LG : Zq ℚ (Q0d)=940:=by rw[NI.finrank,Rd]
private lemma Mh : ∃m:ℤ,KK ℚ (Jz Pn PF)=(m:ℚ)∧(97:ℤ)∣m:=by
 let K:=Q0d;let AZ:=Zo ℤ ({Pn}:Set K)
 let MN:PowerBasis ℤ AZ:=Zo.powerBasis' Fs;have Rq:(MN.gen:K)=Pn :=aT Zx (Zo.powerBasis'_gen Fs)
 have fA:minpoly ℤ MN.gen=Jv 941 ℤ:=by
  have Dg:=Uq AZ.val Yx MN.gen;have LY:AZ.val MN.gen=Pn:=Rq;rw[←Dg,LY,Dn]
 have zZ:NI.dim=MN.dim:=by rw[Rd];change 940=(minpoly ℤ Pn).natDegree;rw[Dn,KS,Zd Py]
 have Eb:0<MN.dim:=by change 0<(minpoly ℤ Pn).natDegree;rw[Dn,KS,Zd Py];norm_num
 let bZ:Module.Basis (Fin MN.dim) ℤ AZ:=MN.basis
 let bQ:Module.Basis (Fin MN.dim) ℚ K:=NI.basis.reindex (finCongr zZ)
 have TB:∀i:Fin MN.dim,((bZ i:AZ):K)=bQ i:=λi=>by
  simp only[bZ,bQ,Module.Basis.reindex_apply,Xe,SubmonoidClass.coe_pow,Rq,Sv]
  rfl
 let xZ:AZ:=Jz MN.gen PF;have EX:(xZ:K)=Jz Pn PF:=by
  have h:=(Yy AZ.val MN.gen PF).symm;exact h.trans (aT (λz=>Jz z PF) Rq)
 let m:ℤ:=KK ℤ xZ;refine⟨m,?_,?_⟩
 · rw[←EX,YZ bQ]
   have y7:(m:ℚ)=((ZG bZ xZ).map (Kn ℚ)).det:=by
    have hd:=UF (Kn ℚ) (ZG bZ xZ);simpa[m,YZ bZ] using hd
   rw[y7];congr 1;ext i j;simp only[WH,Y8,Wm]
   have Nf:((xZ*bZ j:AZ):K) =∑k:Fin MN.dim,((bZ.repr (xZ*bZ j) k:ℤ):ℚ)•bQ k:=by
    have pG:=aT (Zx:AZ->K) (bZ.sum_repr (xZ*bZ j));rw[AddSubmonoidClass.coe_finsetSum] at pG
    refine pG.symm.trans (QT rfl λk _=>?_)
    change (((bZ.repr (xZ*bZ j) k)•bZ k:AZ):K)=_
    rw[SetLike.val_smul,TB k,zsmul_eq_mul,Rat.smul_def,Rat.cast_intCast]
   have Lq:(xZ:K)*bQ j=((xZ*bZ j:AZ):K):=by rw[←TB j];rfl
   rw[Lq,Nf,map_sum];simp[map_smul,Module.Basis.repr_self,Finsupp.single_apply]
 · have Rx:Jz N6 (minpoly ℤ MN.gen)=0:=by
    rw[fA];exact HT
   let φ:AZ →+* Rh:=(MN.lift N6 Rx).toRingHom;have hφ_gen:φ MN.gen=N6:=MN.lift_gen N6 Rx
   have hφ_x:φ xZ=0:=by
    have MI:φ xZ=Jz N6 PF:=by
     change φ (Jz MN.gen PF)=Jz N6 PF;rw[PF,map_sum,map_sum,map_sum];refine QT rfl λr _=>?_
     simp only[map_mul,map_pow,GF,hφ_gen,eq_intCast,map_intCast]
    rw[MI];exact RI
   let M:Matrix (Fin MN.dim) (Fin MN.dim) Rh :=(ZG bZ xZ).transpose.map (Kn Rh)
   let v:Fin MN.dim->Rh:=λi=>φ (bZ i)
   have hMv:M.mulVec v=0:=by
    ext j;simp only[M,v,Matrix.mulVec,dotProduct,WH,Matrix.transpose_apply,Y8,Wm,Pi.zero_apply]
    have Lt:∑i:Fin MN.dim,φ ((bZ.repr (xZ*bZ j) i)•bZ i)=0:=by
     rw[←map_sum,bZ.sum_repr,map_mul,hφ_x,zero_mul]
    refine(QT rfl λi _=>?_).trans Lt
    rw[map_zsmul,zsmul_eq_mul]
   have yP:M.det•v=0:=by
    calc M.det•v=(M.det•(1:Matrix (Fin MN.dim) (Fin MN.dim) Rh)).mulVec v:=by
          rw[Matrix.smul_mulVec,Matrix.one_mulVec]
      _=(M.adjugate*M).mulVec v:=by rw[Matrix.adjugate_mul]
      _=M.adjugate.mulVec (M.mulVec v):=(Matrix.mulVec_mulVec _ _ _).symm
      _=0:=by rw[hMv,Matrix.mulVec_zero]
   have k5:M.det=(m:Rh):=by
    have h1:((Kn Rh).mapMatrix (ZG bZ xZ).transpose).det =Kn Rh (ZG bZ xZ).transpose.det :=
     (UF (Kn Rh) _).symm
    simpa[M,m,YZ bZ,Matrix.det_transpose] using h1
   let i0:Fin MN.dim:=⟨0,Eb⟩;have Rg:v i0=1:=by dsimp only[v,bZ,i0];rw[Xe,pow_zero,map_one]
   have hφ_m:(m:Rh)=0:=by have h0:=congrFun yP i0;rw[k5,Vf,smul_eq_mul,Rg,mul_one] at h0;exact h0
   exact(J1 m 97).mp (aT Rh.c0 hφ_m)
private def Ps:Q0d :=∑s:aI,Pn^((732*s.val*s.val)%941)
private lemma NF (a b:ℕ)(h:a%941=b%941) : (a:aI)=(b:aI) :=(ZH a b 941).mpr h
private lemma PH (a:ℕ)(h:¬(941∣a)):(a:aI)≠0:=by rwa[Ne,Jn]
private lemma Hs :
  let ψ:aI->Q0d :=λx=>Pn^((732*x.val)%941)
  (∀x y:aI,ψ (x+y)=ψ x*ψ y) ∧
  (∑x:aI,ψ x=0) ∧
  Ps=∑s:aI,ψ (s*s):=by
 intro ψ
 have EH:∀n:ℕ,Pn^(n%941)=Pn^n:=λn=>by
  conv_rhs=>rw[←VU n 941]
  rw[pow_add,pow_mul,F3.pow_eq_one,one_pow,one_mul]
 refine⟨λx y=>?_,?_,?_⟩
 · dsimp only[ψ]
   rw[EH,EH,EH,←pow_add,ZMod.val_add,←EH (732*_),←EH (732*x.val+_)];congr 1
   rw[←Nat.mul_add,G8,Nat.mod_mod,←G8]
 · have wX:(732:aI)≠0:=PH 732 (by norm_num)
   have HA:∑x:aI,ψ x=∑y:aI,Pn^y.val :=Z9 (V5 (732:aI) wX) _ _ λx=>by
     dsimp only[ψ,GY]
     have hv:((732:aI)*x).val=(732*x.val)%941:=by rw[WC,show (732:aI).val=732 from Jr (by norm_num)]
     simp only[GY,hv]
   rw[HA];have zQ:∑y:aI,Pn^y.val=∑i∈QS 941,Pn^i:=by
    rw[UI];exact Z9 (ZMod.finEquiv 941).symm _ _ λ_=>rfl
   rw[zQ];exact F3.geom_sum_eq_zero (by norm_num)
 · refine QT rfl λs _=>?_
   dsimp only[ψ];rw[WC];congr 1;rw[mul_assoc,G8 732 (s.val*s.val%941),Nat.mod_mod,←G8]
private lemma Dy (ψ:ZMod 941->Q0d) (Qn:ψ 0=1) (hψ_sum:∑x:ZMod 941,ψ x=0) (c:ZMod 941) (hc:c≠0) :
  (∑t∈J2.erase (0:ZMod 941),ψ (c*(t*t))) =
  if ∃r:ZMod 941,c=r*r then(∑s:ZMod 941,ψ (s*s))-1
  else -(∑s:ZMod 941,ψ (s*s))-1:=by
 have wZ:(2:ZMod 941)≠0:=PH 2 (by norm_num)
 have Mu:∀r:ZMod 941,r≠0->(Jk (λt:ZMod 941=>t*t=r*r) (J2.erase 0)).card=2:=by
  intro r HS;have hf:Jk (λt:ZMod 941=>t*t=r*r) (J2.erase 0) ={r,-r}:=by
   ext t;simp only[QY,Jf,J5,and_true,K6,Kp]
   exact⟨λ⟨_,h⟩=>mul_self_eq_mul_self_iff.mp h,λh=>h.elim (λh=>by rw[h];exact⟨HS,rfl⟩)
       (λh=>by rw[h];exact⟨neg_ne_zero.mpr HS,neg_mul_neg r r⟩)⟩
  have SD:r ≠ -r:=λh=>HS ((mul_eq_zero.mp
   (show (2:ZMod 941)*r=0 by linear_combination h)).resolve_left wZ)
  rw[hf,Zt SD]
 split_ifs with hcs
 · rcases hcs with ⟨r,rfl⟩
   have HS:r≠0:=λh=>hc (by simp[h])
   have MQ:∑t:ZMod 941,ψ (r*r*(t*t))=∑s:ZMod 941,ψ (s*s) :=K8 (λt=>r*t) (V5 r HS).bijective _ _
     (λt=>aT ψ (by ring))
   have h1:ψ (r*r*((0:ZMod 941)*0)) +∑t∈J2.erase (0:ZMod 941),ψ (r*r*(t*t)) =
     ∑t:ZMod 941,ψ (r*r*(t*t)) :=
    Jo J2 (λt:ZMod 941=>ψ (r*r*(t*t))) (J5 (0:ZMod 941))
   rw[mul_zero,mul_zero,Qn] at h1;linear_combination h1.trans MQ
 · let CJ:=KE (λt:ZMod 941=>t*t) (J2.erase 0)
   let LS:=KE (λt:ZMod 941=>c*(t*t)) (J2.erase 0)
   have qI:(∑t∈J2.erase (0:ZMod 941),ψ (t*t)) =2*∑y∈CJ,ψ y:=by
    rw[←KW (t:=CJ) (λt ht=>Gx _ ht),J6];refine QT rfl λy hy=>?_
    rcases JE.mp hy with ⟨r,hr,rfl⟩
    rw[QT rfl (λt ht=>aT ψ (QY.mp ht).2),JC,Mu r (Ja hr),two_nsmul,two_mul]
   have AC:(∑t∈J2.erase (0:ZMod 941),ψ (c*(t*t))) =2*∑y∈LS,ψ y:=by
    rw[←KW (t:=LS) (λt ht=>Gx _ ht),J6];refine QT rfl λy hy=>?_
    rcases JE.mp hy with ⟨r,hr,rfl⟩
    have ST:Jk (λt:ZMod 941=>c*(t*t)=c*(r*r)) (J2.erase 0) =
      Jk (λt:ZMod 941=>t*t=r*r) (J2.erase 0):=by
     ext t;simp[hc]
    rw[QT rfl (λt ht=>aT ψ (QY.mp ht).2),JC,ST,Mu r (Ja hr),two_nsmul,two_mul]
   have jH:Disjoint CJ LS:=Finset.disjoint_left.mpr λy CS gB=>by
    rcases JE.mp CS with ⟨r,_,rfl⟩
    rcases JE.mp gB with ⟨s,hs,hsr⟩
    have x9:s≠0:=Ja hs;refine hcs ⟨r*s⁻¹,?_⟩;have l0:s*s⁻¹=1:=mul_inv_cancel₀ x9
    calc c=c*((s*s⁻¹)*(s*s⁻¹)):=by rw[l0];ring
      _=(c*(s*s))*(s⁻¹*s⁻¹):=by ring
      _=(r*r)*(s⁻¹*s⁻¹):=by rw[hsr]
      _=(r*s⁻¹)*(r*s⁻¹):=by ring
   have dY:2*CJ.card=940:=by
    have AX:(J2.erase (0:ZMod 941)).card =∑y∈CJ,(Jk (λt:ZMod 941=>t*t=y)
       (J2.erase (0:ZMod 941))).card :=
     VG (λt:ZMod 941=>t*t) _
    have E5:∀y∈CJ,(Jk (λt:ZMod 941=>t*t=y) (J2.erase (0:ZMod 941))).card=2:=by
     intro y hy;rcases JE.mp hy with ⟨r,hr,rfl⟩
     exact Mu r (Ja hr)
    have R6:(J2.erase (0:ZMod 941)).card=940:=by rw[Ka (J5 (0:ZMod 941)),JW,Vj]
    rw[R6,QT rfl E5,JC,smul_eq_mul] at AX;omega
   have gY:LS.card=CJ.card:=by
    have z1:LS=KE (λy=>c*y) CJ:=by
     ext y;simp only[LS,CJ,JE]
     exact⟨λ⟨t,ht,hty⟩=>⟨t*t,⟨t,ht,rfl⟩,hty⟩,λ⟨z,⟨t,ht,htz⟩,CP⟩=>⟨t,ht,by rw[htz];exact CP⟩⟩
    rw[z1];exact Zu _ (mul_right_injective₀ hc)
   have vL:CJ ∪ LS=J2.erase 0:=by
    refine Zs (λy hy=>?_) ?_
    · rcases Finset.mem_union.mp hy with hy | hy
      · rcases JE.mp hy with ⟨r,hr,rfl⟩
        exact Jf.mpr ⟨aY (Ja hr) (Ja hr),J5 _⟩
      · rcases JE.mp hy with ⟨s,hs,rfl⟩
        exact Jf.mpr ⟨aY hc (aY (Ja hs) (Ja hs)),J5 _⟩
    · rw[Finset.card_union_of_disjoint jH,Ka (J5 (0:ZMod 941)),JW,Vj];omega
   have jW:=Jo J2 ψ (J5 0);rw[hψ_sum,Qn] at jW;have h0g:=Jo J2 (λs:ZMod 941=>ψ (s*s)) (J5 0)
   rw[mul_zero,Qn] at h0g
   have vN:(∑y∈CJ,ψ y)+(∑y∈LS,ψ y) = -1:=by rw[←UH jH,vL];linear_combination jW
   linear_combination AC+qI+2*vN-h0g
private lemma HF :
  let S0:Finset (ZMod 941):={97,-97};let Mo:Finset (ZMod 941):=J2\S0
  (∀u:ZMod 941,u*u+1=0↔u∈S0) ∧
  S0.card=2 ∧
  (Jk (λu=>∃r:ZMod 941,u*u+1=r*r) Mo).card=469 ∧
  (Jk (λu=>¬ ∃r:ZMod 941,u*u+1=r*r) Mo).card=470:=by
 intro S0 Mo
 have Ex:(97:ZMod 941)*97+1=0:=by have h:=NF (97*97+1) 0 (by norm_num);push_cast at h;exact h
 have n8:(97:ZMod 941) ≠ -97:=λh =>
  PH 194 (by norm_num) (by
   have:(97:ZMod 941)+97=0:=by linear_combination h
   simpa[show (194:ZMod 941)=97+97 by norm_num] using this)
 have DV:∀u:ZMod 941,u*u+1=0↔u∈S0:=λu=>by
  simp only[S0,K6,Kp]
  exact⟨λhu=>mul_self_eq_mul_self_iff.mp (by linear_combination hu-Ex),
     λh=>h.elim (λh=>h▸Ex) (λh=>by rw[h,neg_mul_neg];exact Ex)⟩
 have Ry:S0.card=2:=Zt n8
 have TH:(2:ZMod 941)*471=1:=by have h:=NF (2*471) 1 (by norm_num);push_cast at h;exact h
 have wZ:(2:ZMod 941)≠0:=PH 2 (by norm_num);have EB:(471:ZMod 941)≠0:=PH 471 (by norm_num)
 let V:Finset (ZMod 941):=(J2.erase 0)\S0;have kI:V.card=938:=by
  have Dd:S0⊆J2.erase (0:ZMod 941):=λx hx =>
   Jf.mpr ⟨λh0=>by
    have RP:(1:ZMod 941)=0:=by have HS:=(DV x).mpr hx;rw[h0,mul_zero,zero_add] at HS;exact HS
    exact Q0g RP,J5 _⟩
  rw[WX Dd,Ry,Ka (J5 (0:ZMod 941)),JW,Vj]
 let f:ZMod 941->ZMod 941:=λv=>(471:ZMod 941)*(v-v⁻¹)
 let ML:=Jk (λu=>∃r:ZMod 941,u*u+1=r*r) Mo;have SQ:KE f V=ML:=by
  ext u;simp only[JE,V,ML,Mo,QY,Zr,Jf,J5,true_and];constructor
  · rintro⟨v,⟨⟨Rg,_⟩,gD⟩,rfl⟩
    have j3:f v*f v+1=((471:ZMod 941)*(v+v⁻¹)) *((471:ZMod 941)*(v+v⁻¹)):=by
     have uJ:v*v⁻¹=1:=mul_inv_cancel₀ Rg;dsimp only[f]
     calc (471:ZMod 941)*(v-v⁻¹)*(471*(v-v⁻¹))+1
         = 471*471*((v-v⁻¹)*(v-v⁻¹))+(2*471)*(2*471)*(v*v⁻¹):=by rw[TH,uJ];ring
       _=_:=by ring
    refine⟨λrP=>?_,471*(v+v⁻¹),j3⟩
    have MH:f v*f v+1=0:=(DV _).mpr rP;rw[j3,mul_self_eq_zero,Q0e] at MH
    have Rl:v+v⁻¹=0:=MH.resolve_left EB
    exact gD ((DV v).mp (by
     have:=aT (v * ·) Rl
     rwa[mul_add,mul_inv_cancel₀ Rg,mul_zero] at this))
  · rintro⟨rP,r,hr⟩
    have HS:r≠0:=λh=>rP ((DV u).mp (by simpa[h] using hr))
    have R3:(r-u)*(r+u)=1:=by linear_combination -hr
    have Rg:r+u≠0:=λh=>Q0h (by rw[h,mul_zero] at R3;exact R3)
    refine⟨r+u,⟨⟨Rg,trivial⟩,λgD=>?_⟩,?_⟩
    · have CB:(r+u)*(r+u)+1=0:=(DV _).mpr gD
      have h2r:(2:ZMod 941)*r*(r+u)=0:=by linear_combination CB+R3
      exact HS ((mul_eq_zero.mp ((mul_eq_zero.mp h2r).resolve_right Rg)).resolve_left wZ)
    · dsimp only[f]
      rw[inv_eq_of_mul_eq_one_left R3]
      calc (471:ZMod 941)*(r+u-(r-u))=(2*471)*u:=by ring
        _=u:=by rw[TH,one_mul]
 have hSp:ML.card=469:=by
  have AX:=VG f V;have Mu:∀u∈KE f V,(Jk (λv=>f v=u) V).card=2:=by
   intro u hu;rcases JE.mp hu with ⟨v,hv,rfl⟩
   have Rg:v≠0:=Ja (Zr.mp hv).1;have gD:v∉S0:=(Zr.mp hv).2
   have hnv : -v⁻¹∈V:=by
    refine Zr.mpr ⟨Jf.mpr ⟨neg_ne_zero.mpr (Q0i Rg),J5 _⟩,λhS=>gD ((DV v).mp ?_)⟩
    have h1:(-v⁻¹)*(-v⁻¹)+1=0:=(DV _).mpr hS;have uJ:v*v⁻¹=1:=mul_inv_cancel₀ Rg
    calc v*v+1=v*v+(v*v⁻¹)*(v*v⁻¹):=by rw[uJ];ring
      _=(v*v)*((-v⁻¹)*(-v⁻¹)+1):=by ring
      _=0:=by rw[h1,mul_zero]
   have ST:Jk (λw=>f w=f v) V={v,-v⁻¹}:=by
    ext w;simp only[QY,K6,Kp];constructor
    · rintro⟨hw,hfw⟩
      have LV:w≠0:=Ja (Zr.mp hw).1;have Dd:w-w⁻¹=v-v⁻¹:=aW EB hfw
      have Dc:(w-v)*(w*v+1)=0:=by
       have hww:w*w⁻¹=1:=mul_inv_cancel₀ LV;have uJ:v*v⁻¹=1:=mul_inv_cancel₀ Rg
       calc (w-v)*(w*v+1)
           = w*v*(w-v)+w*(v*v⁻¹)-v*(w*w⁻¹):=by rw[hww,uJ];ring
         _=w*v*((w-w⁻¹)-(v-v⁻¹)):=by ring
         _=0:=by rw[Dd,sub_self,mul_zero]
      rcases mul_eq_zero.mp Dc with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · right
        have hwv:w*v = -1:=by linear_combination h2
        calc w=(w*v)*v⁻¹:=by rw[mul_assoc,mul_inv_cancel₀ Rg,mul_one]
          _ = -v⁻¹:=by rw[hwv];ring
    · rintro(rfl | rfl)
      · exact⟨hv,rfl⟩
      · exact⟨hnv,by dsimp only[f];rw[inv_neg,inv_inv];ring⟩
   have rJ:v ≠ -v⁻¹:=λh=>gD ((DV v).mp (by
    have gO:v*v = -v⁻¹*v:=aT (λz=>z*v) h;rw[neg_mul,inv_mul_cancel₀ Rg] at gO
    linear_combination gO))
   rw[ST,Zt rJ]
  rw[QT rfl Mu,JC,smul_eq_mul,SQ,kI] at AX;omega
 have Ti:Mo.card=939:=by rw[WX (Wk S0),JW,Vj,Ry]
 have hSm:(Jk (λu=>¬ ∃r:ZMod 941,u*u+1=r*r) Mo).card=470:=by
  have:=XX (s:=Mo) (λu=>∃r:ZMod 941,u*u+1=r*r)
  change ML.card+_=Mo.card at this;omega
 exact⟨DV,Ry,hSp,hSm⟩
private lemma Me:Ps^2=(941:Q0d):=by
 classical
 let ψ:ZMod 941->Q0d :=λx=>Pn^((732*x.val)%941)
 obtain⟨hψ_add,hψ_sum,hg⟩:=Hs;change (∀x y,ψ (x+y)=ψ x*ψ y) at hψ_add;change (∑x,ψ x)=0 at hψ_sum
 change Ps=∑s,ψ (s*s) at hg;have Qn:ψ 0=1:=by simp[ψ]
 have MY:Ps^2=Ps +∑u:ZMod 941,∑t∈J2.erase (0:ZMod 941),ψ ((u*u+1)*(t*t)):=by
  rw[sq,hg];simp_rw[Jx,J6,←hψ_add];rw[JX]
  have Ml:=(Jo J2 (λt:ZMod 941=>∑x:ZMod 941,ψ (x*x+t*t)) (J5 (0:ZMod 941))).symm;rw[Ml]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact QT rfl λx _=>by rw[mul_zero,add_zero]
  · refine(QT rfl λt ht=>?_).trans JX
    have kW:t≠0:=Ja ht;refine(Z9 (WB t kW) _ _ λu=>?_).symm
    exact aT ψ (show (u*u+1)*(t*t)=u*t*(u*t)+t*t by ring)
 rw[MY];obtain⟨DV,cB,c7,c8⟩:=HF;let S0:Finset (ZMod 941):={97,-97};let Mo:Finset (ZMod 941):=J2\S0
 let ML:=Jk (λu=>∃r:ZMod 941,u*u+1=r*r) Mo;let Tb:=Jk (λu=>¬ ∃r:ZMod 941,u*u+1=r*r) Mo
 have Dq:(∑u:ZMod 941,∑t∈J2.erase (0:ZMod 941),ψ ((u*u+1)*(t*t))) =
   (∑u∈S0,∑t∈J2.erase (0:ZMod 941),ψ ((u*u+1)*(t*t))) +
   (∑u∈ML,∑t∈J2.erase (0:ZMod 941),ψ ((u*u+1)*(t*t))) +
   (∑u∈Tb,∑t∈J2.erase (0:ZMod 941),ψ ((u*u+1)*(t*t))):=by
  rw[add_assoc,W7 Mo (λu=>∃r:ZMod 941,u*u+1=r*r),←UH Finset.disjoint_sdiff,
   Finset.union_sdiff_of_subset (Wk S0)]
 have Rg:(∑u∈S0,∑t∈J2.erase (0:ZMod 941),ψ ((u*u+1)*(t*t))) =2*940:=by
  have E5:∀u∈S0,(∑t∈J2.erase (0:ZMod 941),ψ ((u*u+1)*(t*t)))=940:=λu hu=>by
   have h0u:u*u+1=0:=(DV u).mpr hu
   have R6:(J2.erase (0:ZMod 941)).card=940:=by rw[Ka (J5 (0:ZMod 941)),JW,Vj]
   simp only[h0u,zero_mul,Qn,JC,R6,nsmul_one];norm_num
  rw[QT rfl E5,JC,cB,nsmul_eq_mul];norm_num
 have hvp:(∑u∈ML,∑t∈J2.erase (0:ZMod 941),ψ ((u*u+1)*(t*t))) =469*(Ps-1):=by
  rw[QT rfl λu hu=>by
   have hm:=QY.mp hu
   rw[Dy ψ Qn hψ_sum _ (λh=>(Zr.mp hm.1).2 ((DV u).mp h)),if_pos hm.2,←hg]]
  rw[JC,show ML.card=469 by convert c7,nsmul_eq_mul,ZV]
 have hvm:(∑u∈Tb,∑t∈J2.erase (0:ZMod 941),ψ ((u*u+1)*(t*t))) =470*(-Ps-1):=by
  rw[QT rfl λu hu=>by
   have hm:=QY.mp hu
   rw[Dy ψ Qn hψ_sum _ (λh=>(Zr.mp hm.1).2 ((DV u).mp h)),if_neg hm.2,←hg]]
  rw[JC,show Tb.card=470 by convert c8,nsmul_eq_mul,ZV]
 rw[Dq,Rg,hvp,hvm,hg];ring
private structure Fp2 where
 a:aI
 b:aI
private lemma Fp2.ext {x y:Fp2}(ha:x.a=y.a)(hb:x.b=y.b):x=y:=by cases x;cases y;simp_all
private instance g7:Fintype Fp2 :=Fintype.ofEquiv (aI×aI) {
   toFun:=λp=>⟨p.1,p.2⟩,invFun:=λx=>(x.a,x.b),
   left_inv:=λ_=>rfl,right_inv:=λ_=>rfl}
private def P9 (x:Fp2):aI:=x.a*x.a-x.a*x.b+x.b*x.b
private def Pw (x:Fp2):aI:=2*x.a-x.b
private def Pp (x:Fp2):Fp2:=⟨x.a-x.b,-x.b⟩
private instance Sn:CommRing Fp2 where
 zero:=⟨0,0⟩
 one:=⟨1,0⟩
 add x y:=⟨x.a+y.a,x.b+y.b⟩
 neg x:=⟨-x.a,-x.b⟩
 sub x y:=⟨x.a-y.a,x.b-y.b⟩
 nsmul n x:=⟨n•x.a,n•x.b⟩
 zsmul k x:=⟨k•x.a,k•x.b⟩
 natCast n:=⟨n,0⟩
 intCast k:=⟨k,0⟩
 mul x y:=⟨x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a-x.b*y.b⟩
 add_assoc _ _ _:=Fp2.ext (add_assoc _ _ _) (add_assoc _ _ _)
 zero_add _:=Fp2.ext (zero_add _) (zero_add _)
 add_zero _:=Fp2.ext (add_zero _) (add_zero _)
 nsmul_zero _:=Fp2.ext (zero_nsmul _) (zero_nsmul _)
 nsmul_succ _ _:=Fp2.ext (succ_nsmul _ _) (succ_nsmul _ _)
 zsmul_zero' _:=Fp2.ext (zero_zsmul _) (zero_zsmul _)
 zsmul_succ' n _:=Fp2.ext (Vs n _) (Vs n _)
 zsmul_neg' n _:=Fp2.ext (Vz n _) (Vz n _)
 neg_add_cancel _:=Fp2.ext (neg_add_cancel _) (neg_add_cancel _)
 add_comm _ _:=Fp2.ext (add_comm _ _) (add_comm _ _)
 sub_eq_add_neg _ _:=Fp2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
 natCast_zero:=Fp2.ext GM rfl
 natCast_succ n:=Fp2.ext (GN n) (add_zero 0).symm
 intCast_ofNat n:=Fp2.ext (JO n) rfl
 intCast_negSucc n:=Fp2.ext (Int.cast_negSucc n) neg_zero.symm
 left_distrib x y z:=Fp2.ext (by change x.a*(y.a+z.a)-x.b*(y.b+z.b) =
     (x.a*y.a-x.b*y.b)+(x.a*z.a-x.b*z.b);ring)
  (by change x.a*(y.b+z.b)+x.b*(y.a+z.a)-x.b*(y.b+z.b) =
     (x.a*y.b+x.b*y.a-x.b*y.b)+(x.a*z.b+x.b*z.a-x.b*z.b);ring)
 right_distrib x y z:=Fp2.ext (by change (x.a+y.a)*z.a-(x.b+y.b)*z.b =
     (x.a*z.a-x.b*z.b)+(y.a*z.a-y.b*z.b);ring)
  (by change (x.a+y.a)*z.b+(x.b+y.b)*z.a-(x.b+y.b)*z.b =
     (x.a*z.b+x.b*z.a-x.b*z.b)+(y.a*z.b+y.b*z.a-y.b*z.b);ring)
 zero_mul x:=Fp2.ext (by change 0*x.a-0*x.b=0;ring) (by change 0*x.b+0*x.a-0*x.b=0;ring)
 mul_zero x:=Fp2.ext (by change x.a*0-x.b*0=0;ring) (by change x.a*0+x.b*0-x.b*0=0;ring)
 mul_assoc x y z:=Fp2.ext (by change (x.a*y.a-x.b*y.b)*z.a-(x.a*y.b+x.b*y.a-x.b*y.b)*z.b =
     x.a*(y.a*z.a-y.b*z.b)-x.b*(y.a*z.b+y.b*z.a-y.b*z.b);ring)
  (by change (x.a*y.a-x.b*y.b)*z.b+(x.a*y.b+x.b*y.a-x.b*y.b)*z.a - (x.a*y.b+x.b*y.a-x.b*y.b)*z.b =
     x.a*(y.a*z.b+y.b*z.a-y.b*z.b)+x.b*(y.a*z.a-y.b*z.b) -
     x.b*(y.a*z.b+y.b*z.a-y.b*z.b);ring)
 one_mul x:=Fp2.ext (by change 1*x.a-0*x.b=x.a;ring) (by change 1*x.b+0*x.a-0*x.b=x.b;ring)
 mul_one x:=Fp2.ext (by change x.a*1-x.b*0=x.a;ring) (by change x.a*0+x.b*1-x.b*0=x.b;ring)
 mul_comm x y:=Fp2.ext (by change x.a*y.a-x.b*y.b=y.a*x.a-y.b*x.b;ring)
  (by change x.a*y.b+x.b*y.a-x.b*y.b=y.a*x.b+y.b*x.a-y.b*x.b;ring)
private instance nM:DecidableEq Fp2:=λx y =>
 if ha:x.a=y.a then
  if hb:x.b=y.b then isTrue (Fp2.ext ha hb)
  else isFalse (λh=>hb (aT Fp2.b h))
 else isFalse (λh=>ha (aT Fp2.a h))
private lemma DE:¬eB (-3:aI):=by
 rintro⟨r,hr⟩;have TH:(2:aI)*471=1:=by have h:=NF (2*471) 1 (by norm_num);push_cast at h;exact h
 let w:aI:=471*(-1+r);have Lk:w^2+w+1=0:=by
  dsimp only[w];have Am:r*r = -3:=hr.symm
  calc (471*(-1+r))^2+471*(-1+r)+1
      = 471*471*(1-2*r+r*r)+471*(2*471)*(-1+r) +
        (2*471)*(2*471):=by rw[TH];ring
    _=471*471*(r*r+3):=by ring
    _=0:=by rw[Am];ring
 have Te:w^3=1:=by linear_combination (w-1)*Lk
 have LV:w≠0:=λh=>by rw[h,zero_pow (by norm_num)] at Te;exact(Q0g:(1:aI)≠0) Te.symm
 have Nd:w≠1:=λh =>
  PH 3 (by norm_num) (by rw[h] at Lk;simpa using (show (3:aI)=0 by linear_combination Lk))
 have Rz:w^940=1:=Ks LV
 have:w=1:=by
  calc w=(w^3)^313*w:=by rw[Te,one_pow,one_mul]
    _=w^(3*313+1):=by rw[←pow_mul,←pow_succ]
    _=w^940:=by norm_num
    _=1:=Rz
 exact Nd this
private lemma HN {x:Fp2}(hx:x≠0):P9 x≠0:=by
 intro hn;have h4:(2*x.a-x.b)^2=(-3:aI)*x.b^2:=by unfold P9 at hn;linear_combination 4*hn
 have SJ:¬eB (-3:aI):=DE;by_cases hb:x.b=0
 · rw[hb] at h4
   have SZ:2*x.a=0:=sq_eq_zero_iff.mp (by simpa using h4)
   have ha:x.a=0:=(mul_eq_zero.mp SZ).resolve_left (PH 2 (by norm_num));exact hx (Fp2.ext ha hb)
 · refine SJ ⟨(2*x.a-x.b)*x.b⁻¹,?_⟩
   have tP:x.b*x.b⁻¹=1:=mul_inv_cancel₀ hb
   calc (-3:aI)=(-3*x.b^2)*(x.b⁻¹*x.b⁻¹):=by
         rw[sq,show (-3*(x.b*x.b))*(x.b⁻¹*x.b⁻¹) = -3*((x.b*x.b⁻¹)*(x.b*x.b⁻¹))
           by ring,tP];ring
     _=(2*x.a-x.b)*x.b⁻¹*((2*x.a-x.b)*x.b⁻¹):=by rw[←h4];ring
private instance nL:Field Fp2 :={Sn with
  exists_pair_ne:=⟨0,1,λh=>Q0h (aT Fp2.a h)⟩
  inv:=λx=>⟨(P9 x)⁻¹*(x.a-x.b),(P9 x)⁻¹*(-x.b)⟩
  mul_inv_cancel:=λx hx=>by
   have hn:=HN hx;refine Fp2.ext ?_ ?_
   · change x.a*((P9 x)⁻¹*(x.a-x.b))-x.b*((P9 x)⁻¹*(-x.b))=1
     calc x.a*((P9 x)⁻¹*(x.a-x.b))-x.b*((P9 x)⁻¹*(-x.b))
         = (P9 x)⁻¹*P9 x:=by unfold P9;ring
       _=1:=inv_mul_cancel₀ hn
   · change x.a*((P9 x)⁻¹*(-x.b))+x.b*((P9 x)⁻¹*(x.a-x.b)) - x.b*((P9 x)⁻¹*(-x.b))=0
     ring
  inv_zero:=Fp2.ext (by change (P9 ⟨0,0⟩)⁻¹*((0:aI)-0)=0;simp)
   (by change (P9 ⟨0,0⟩)⁻¹*(-(0:aI))=0;simp)
  nnqsmul:=_
  nnqsmul_def:=λ_ _=>rfl
  qsmul:=_
  qsmul_def:=λ_ _=>rfl}
private def Ff (p:ℕ×ℕ):Fp2:=⟨p.1,p.2⟩
private lemma Lg (x y:ℕ×ℕ)(hx:x.2≤941)(hy:y.2≤941) : Ff x*Ff y=Ff (Pc x y):=by
 have L6:x.2*y.2≤941*941:=Nat.mul_le_mul hx hy;have RS:(941:aI)=0:=KO 941;refine Fp2.ext ?_ ?_
 · change (x.1:aI)*y.1-(x.2:aI)*y.2 =(((x.1*y.1+941*941-x.2*y.2)%941:ℕ):aI)
   rw[YJ,XQ (eE L6 (Ge _ _))];push_cast;linear_combination -941*RS
 · change (x.1:aI)*y.2+(x.2:aI)*y.1-(x.2:aI)*y.2 =(((x.1*y.2+x.2*y.1+941*941-x.2*y.2)%941:ℕ):aI)
   rw[YJ,XQ (eE L6 (Ge _ _))];push_cast;linear_combination -941*RS
private lemma Mz (z:Fp2)(m n:ℕ)(a b c:ℕ×ℕ) (ha:z^m=Ff a) (hb:z^n=Ff b)
  (SZ:a.2≤941) (RN:b.2≤941) (hc:Pc a b=c) :
  z^(m+n)=Ff c:=by
 rw[pow_add,ha,hb,Lg a b SZ RN,hc]
private def P4:Fp2:=⟨1,3⟩
private lemma Pe {m n:ℕ}(k:ℕ){a b:ℕ×ℕ}(c:ℕ×ℕ) (h1:P4^m=Ff a) (h2:P4^n=Ff b)
  (hs:m+n=k∧a.2≤941∧b.2≤941∧Pc a b=c):P4^k=Ff c :=
 hs.1▸Mz P4 m n a b c h1 h2 hs.2.1 hs.2.2.1 hs.2.2.2
private lemma Fc : P4^940=Ff (537,807) ∧P4^147580=Ff (1,1) ∧P4^737900=Ff (0,940) ∧P9 P4=7 ∧
  ∀x:Fp2,x≠0->∃k<885480,P4^k=x:=by
 have p1:P4^1=Ff (1,3):=pow_one _;have p2:=Pe 2 (933,938) p1 p1 (by norm_num[Pc])
 have p4:=Pe 4 (55,39) p2 p2 (by norm_num[Pc]);have p8:=Pe 8 (563,887) p4 p4 (by norm_num[Pc])
 have uB:=Pe 16 (700,268) p8 p8 (by norm_num[Pc]);have gA:=Pe 32 (372,374) uB uB (by norm_num[Pc])
 have v3:=Pe 64 (390,53) gA gA (by norm_num[Pc]);have TP:=Pe 128 (613,891) v3 v3 (by norm_num[Pc])
 have TO:=Pe 256 (633,188) TP TP (by norm_num[Pc]);have TN:=Pe 512 (237,349) TO TO (by norm_num[Pc])
 have CN:=Pe 1024 (238,339) TN TN (by norm_num[Pc])
 have CM:=Pe 2048 (65,334) CN CN (by norm_num[Pc])
 have Tc:=Pe 4096 (884,557) CM CM (by norm_num[Pc])
 have CL:=Pe 8192 (707,771) Tc Tc (by norm_num[Pc])
 have Mp:=Pe 16384 (449,787) CL CL (by norm_num[Pc])
 have Rf:=Pe 32768 (36,785) Mp Mp (by norm_num[Pc])
 have Sw:=Pe 65536 (485,190) Rf Rf (by norm_num[Pc])
 have Nt:=Pe 131072 (574,463) Sw Sw (by norm_num[Pc])
 have MU:=Pe 262144 (305,38) Nt Nt (by norm_num[Pc])
 have EQ:=Pe 524288 (304,93) MU MU (by norm_num[Pc])
 have p12:=Pe 12 (136,391) p4 p8 (by norm_num[Pc])
 have p44:=Pe 44 (340,209) p12 gA (by norm_num[Pc])
 have mX:=Pe 172 (558,178) p44 TP (by norm_num[Pc])
 have mS:=Pe 428 (751,619) mX TO (by norm_num[Pc]);have mO:=Pe 940 (537,807) mS TN (by norm_num[Pc])
 have p28:=Pe 28 (763,222) p12 uB (by norm_num[Pc])
 have p60:=Pe 60 (375,736) p28 gA (by norm_num[Pc])
 have mZ:=Pe 124 (909,663) p60 v3 (by norm_num[Pc])
 have vA:=Pe 16508 (221,87) mZ Mp (by norm_num[Pc]);have EW:=Pe 147580 (1,1) vA Nt (by norm_num[Pc])
 have r6:=Pe 108 (134,940) p44 v3 (by norm_num[Pc])
 have mP:=Pe 620 (113,769) r6 TN (by norm_num[Pc])
 have v8:=Pe 17004 (724,271) mP Mp (by norm_num[Pc])
 have v2:=Pe 82540 (412,134) v8 Sw (by norm_num[Pc])
 have ET:=Pe 213612 (361,492) v2 Nt (by norm_num[Pc])
 have EP:=Pe 737900 (0,940) ET EQ (by norm_num[Pc])
 have p20:=Pe 20 (759,535) p4 uB (by norm_num[Pc])
 have p52:=Pe 52 (391,496) p20 gA (by norm_num[Pc])
 have r5:=Pe 116 (108,616) p52 v3 (by norm_num[Pc])
 have mU:=Pe 372 (547,832) r5 TO (by norm_num[Pc])
 have v9:=Pe 16756 (154,595) mU Mp (by norm_num[Pc])
 have v4:=Pe 49524 (500,821) v9 Rf (by norm_num[Pc])
 have EU:=Pe 180596 (36,809) v4 Nt (by norm_num[Pc])
 have ER:=Pe 442740 (940,0) EU MU (by norm_num[Pc])
 have p24:=Pe 24 (178,521) p8 uB (by norm_num[Pc])
 have p56:=Pe 56 (279,601) p24 gA (by norm_num[Pc])
 have r4:=Pe 120 (736,894) p56 v3 (by norm_num[Pc])
 have mV:=Pe 248 (902,732) r4 TP (by norm_num[Pc])
 have v6:=Pe 33016 (809,773) mV Rf (by norm_num[Pc])
 have ES:=Pe 295160 (0,1) v6 MU (by norm_num[Pc]);have p72:=Pe 72 (356,349) p8 v3 (by norm_num[Pc])
 have mW:=Pe 200 (428,921) p72 TP (by norm_num[Pc]);have mR:=Pe 456 (853,48) mW TO (by norm_num[Pc])
 have mN:=Pe 968 (32,611) mR TN (by norm_num[Pc]);have u9:=Pe 5064 (373,250) mN Tc (by norm_num[Pc])
 have vB:=Pe 13256 (386,575) u9 CL (by norm_num[Pc])
 have v5:=Pe 46024 (86,311) vB Rf (by norm_num[Pc])
 have EV:=Pe 177096 (412,0) v5 Nt (by norm_num[Pc])
 have mY:=Pe 152 (601,586) p24 TP (by norm_num[Pc])
 have mT:=Pe 408 (198,181) mY TO (by norm_num[Pc])
 have uA:=Pe 2456 (407,505) mT CM (by norm_num[Pc])
 have v7:=Pe 18840 (797,0) uA Mp (by norm_num[Pc]);have mQ:=Pe 520 (776,220) p8 TN (by norm_num[Pc])
 have uC:=Pe 1544 (11,889) mQ CN (by norm_num[Pc])
 have u8:=Pe 5640 (107,415) uC Tc (by norm_num[Pc]);have HK:P9 P4=7:=by unfold P9 P4;norm_num
 refine⟨mO,EW,EP,HK,?_⟩
 let aU:Fp2ˣ:=ZJ P4 (λh =>
  PH 7 (by norm_num) (by rw[h] at HK;exact(show (0:aI)=7 from HK).symm))
 have Hh:Vb Fp2ˣ=885480:=by
  rw[Wd,Z3 {
    toFun:=λx:Fp2=>(x.a,x.b),invFun:=λp=>⟨p.1,p.2⟩,
    left_inv:=λ_=>rfl,right_inv:=λ_=>rfl},
   VI,Vj]
 have DB:orderOf aU∣885480:=Hh▸orderOf_dvd_card
 have SO:∀(n:ℕ) (c:ℕ×ℕ),P4^n=Ff c->c.1%941≠1->¬(orderOf aU∣n):=by
  intro n c m0 NV hd;have h1:aU^n=1:=orderOf_dvd_iff_pow_eq_one.mp hd
  have h2:P4^n=1:=by simpa[aU] using aT YI h1
  rw[m0] at h2;have h3:(c.1:aI)=(1:aI):=aT Fp2.a h2;have h3':=(ZH c.1 1 941).mp h3;exact NV h3'
 have lT:¬(orderOf aU∣442740):=SO 442740 (940,0) ER (by norm_num)
 have lS:¬(orderOf aU∣295160):=SO 295160 (0,1) ES (by norm_num)
 have lR:¬(orderOf aU∣177096):=SO 177096 (412,0) EV (by norm_num)
 have pY:¬(orderOf aU∣18840):=SO 18840 (797,0) v7 (by norm_num)
 have xV:¬(orderOf aU∣5640):=SO 5640 (107,415) u8 (by norm_num);have Nw:orderOf aU=885480:=by
  by_contra NB
  have Mm:orderOf aU<885480:=lt_of_le_of_ne (Zi (by norm_num) DB) NB;rcases DB with ⟨q,hq⟩
  have Ao:1<q:=by nlinarith [orderOf_pos aU]
  obtain⟨pf,FM,Tl⟩:=Zj Ao.ne';have qX:pf∣885480:=eY Tl ⟨orderOf aU,by linarith⟩
  have Ni:orderOf aU∣885480/pf:=by
   rcases Tl with ⟨r,hr⟩
   refine⟨r,?_⟩
   have:885480=pf*(orderOf aU*r):=by rw[hq,hr];ring
   rw[this,Yq _ FM.pos]
  have w6:pf=2∨pf=3∨pf=5∨pf=47∨pf=157:=by
   have:pf∣2^3*(3*(5*(47*157))):=by simpa using qX
   rcases FM.dvd_mul.mp this with h | h
   · exact Or.inl (((JF FM (by norm_num))).mp (FM.dvd_of_dvd_pow h))
   · rcases FM.dvd_mul.mp h with h | h
     · exact Or.inr (Or.inl (((JF FM (by norm_num))).mp h))
     · rcases FM.dvd_mul.mp h with h | h
       · exact Or.inr (Or.inr (Or.inl (((JF FM (by norm_num))).mp h)))
       · rcases FM.dvd_mul.mp h with h | h
         · exact Or.inr (Or.inr (Or.inr (Or.inl (((JF FM (by norm_num))).mp h))))
         · exact Or.inr (Or.inr (Or.inr (Or.inr (((JF FM (by norm_num))).mp h))))
  rcases w6 with rfl | rfl | rfl | rfl | rfl
  · exact lT Ni
  · exact lS Ni
  · exact lR Ni
  · exact pY Ni
  · exact xV Ni
 have N9:KF (λk:Fin 885480=>aU^k.1):=by
  intro i j gS;have hm:i.1%orderOf aU=j.1%orderOf aU:=pow_inj_mod.mp gS
  rw[Nw,WW i.2,WW j.2] at hm;exact Gl hm
 have HA:YV (λk:Fin 885480=>aU^k.1) :=(XB _).mpr ⟨N9,by rw[Zm,Hh]⟩;intro x hx
 obtain⟨k,hkx⟩:=HA.2 (ZJ x hx);refine⟨k.1,k.2,?_⟩;have hv:=aT YI hkx;rw[Xj] at hv;exact hv
private lemma Sl (r:ℕ) : (F7 r).1<941∧(F7 r).2<941 ∧Ff (F7 r)=(Ff (537,807))^r:=by
 induction r with
 | zero=>exact⟨by dsimp[F7];norm_num,by dsimp[F7];norm_num,rfl⟩
 | succ r ih =>
   refine⟨VC _ (by norm_num),VC _ (by norm_num),?_⟩
   rw[F7,←Lg _ _ (eG ih.2.1) (by norm_num),ih.2.2,pow_succ]
private lemma Hd (r:ℕ) : (Fu r:aI)=(758:aI)*Pw ((Ff (537,807))^r):=by
 obtain⟨_,hb,Nu⟩:=Sl r;rw[Fu,YJ,Vp,XQ (eE (eG hb) (Ge _ _)),←Nu];have RS:(941:aI)=0:=KO 941
 dsimp only[Pw,Ff];push_cast;linear_combination 758*RS
private lemma NH:Set.InjOn Fu (QS 472):=by
 intro r hr s hs hrs;have hr_lt:r<472:=QW.mp hr
 have hs_lt:s<472:=QW.mp hs;set u:Fp2:=Ff (537,807);have uQ:u=P4^940:=Fc.1.symm
 have FW:P9 u=1:=by unfold P9;simp only[u,Ff];have RS:(941:aI)=0:=KO 941;linear_combination 538*RS
 have CY:∀k:ℕ,(u^k)⁻¹=Pp (u^k):=by
  have h1:u*Pp u=1:=by
   refine Fp2.ext ?_ ?_
   · change u.a*(u.a-u.b)-u.b*(-u.b)=1
     calc u.a*(u.a-u.b)-u.b*(-u.b)=P9 u:=by unfold P9;ring
       _=1:=FW
   · change u.a*(-u.b)+u.b*(u.a-u.b)-u.b*(-u.b)=0;ring
  have w9:∀x y:Fp2,Pp (x*y)=Pp x*Pp y:=λx y =>
   Fp2.ext (by change (x.a*y.a-x.b*y.b)-(x.a*y.b+x.b*y.a-x.b*y.b) =
    (x.a-x.b)*(y.a-y.b)-(-x.b)*(-y.b);ring)
    (by change -(x.a*y.b+x.b*y.a-x.b*y.b) =(x.a-x.b)*(-y.b)+(-x.b)*(y.a-y.b)-(-x.b)*(-y.b);ring)
  intro k;refine inv_eq_of_mul_eq_one_right ?_
  induction k with
  | zero =>
    rw[pow_zero];refine Fp2.ext ?_ ?_
    · change (1:aI)*(1-0)-0*(-0)=1;ring
    · change (1:aI)*(-0)+0*(1-0)-0*(-0)=0;ring
  | succ k ih =>
    rw[pow_succ,w9,show u^k*u*(Pp (u^k)*Pp u) =(u^k*Pp (u^k))*(u*Pp u) by ring,ih,h1,one_mul]
 have Tf:∀x:Fp2,x+Pp x=⟨Pw x,0⟩:=λx =>
  Fp2.ext (by change x.a+(x.a-x.b)=2*x.a-x.b;ring) (by change x.b+(-x.b)=0;ring)
 have wV:(758:aI)≠0:=PH 758 (by norm_num);have vT:Pw (u^r)=Pw (u^s) :=aW wV (by rw[←Hd r,←Hd s,hrs])
 have Lm:u^r+(u^r)⁻¹=u^s+(u^s)⁻¹:=by rw[CY r,CY s,Tf,Tf,vT]
 have MH:u≠0:=λh=>Q0h (by rw[h] at FW;exact(show (0:aI)=1 from FW))
 have NL:(u^r-u^s)*(u^(r+s)-1)=0:=by
  have HS:u^r≠0:=aZ r MH;have x9:u^s≠0:=aZ s MH
  calc (u^r-u^s)*(u^(r+s)-1)
      = u^r*u^s*((u^r+(u^r)⁻¹)-(u^s+(u^s)⁻¹)):=by
        rw[pow_add]
        have hrr:u^r*(u^r)⁻¹=1:=mul_inv_cancel₀ HS
        have l0:u^s*(u^s)⁻¹=1:=mul_inv_cancel₀ x9
        calc (u^r-u^s)*(u^r*u^s-1)
            = u^r*u^r*u^s-u^s*u^s*u^r-u^r*(u^s*(u^s)⁻¹) +
              u^s*(u^r*(u^r)⁻¹):=by rw[hrr,l0];ring
          _=u^r*u^s*(u^r+(u^r)⁻¹-(u^s+(u^s)⁻¹)):=by ring
    _=0:=by rw[Lm,sub_self,mul_zero]
 have SA:∀k:ℕ,0<k->k<942->u^k≠1:=by
  intro k EJ hklt gR;have wF:P4^(940*k)=1:=by rw[pow_mul,←uQ,gR]
  have Hh:Vb Fp2ˣ=885480:=by
   rw[Wd,Z3 {
     toFun:=λx:Fp2=>(x.a,x.b),invFun:=λp=>⟨p.1,p.2⟩,
     left_inv:=λ_=>rfl,right_inv:=λ_=>rfl},
    VI,Vj]
  let aU:Fp2ˣ:=ZJ P4 (λh =>
   PH 7 (by norm_num) (by have hn:=Fc.2.2.2.1;rw[h] at hn;exact(show (0:aI)=7 from hn).symm))
  have Nw:orderOf aU=885480:=by
   have L6:orderOf aU≤885480:=orderOf_le_card_univ.trans (le_of_eq Hh)
   have S6:0<orderOf aU:=orderOf_pos aU
   have A7:GW (λj:Fin (orderOf aU)=>aU^j.1):=λv=>by
    rcases Fc.2.2.2.2 v.1 v.ne_zero with ⟨m,_,gO⟩
    refine⟨⟨m%orderOf aU,VC m S6⟩,?_⟩
    dsimp only;rw[pow_mod_orderOf]
    exact V9 (by simpa[aU] using gO)
   have sQ:885480≤orderOf aU:=by have hc:=Fintype.card_le_of_surjective _ A7;rwa[Zm,Hh] at hc
   omega
  have DB:885480∣940*k:=by rw[←Nw];exact orderOf_dvd_of_pow_eq_one (V9 (by simpa[aU] using wF))
  omega
 rcases mul_eq_zero.mp NL with h1 | h2
 · by_contra NB
   rcases lt_or_gt_of_ne NB with Mm | R4
   · have:u^(s-r)=1:=by
      refine aW (aZ r MH) ?_
      rw[←pow_add,Xq Mm.le,mul_one];exact(sub_eq_zero.mp h1).symm
     exact SA (s-r) (by omega) (by omega) this
   · have:u^(r-s)=1:=by
      refine aW (aZ s MH) ?_
      rw[←pow_add,Xq R4.le,mul_one];exact sub_eq_zero.mp h1
     exact SA (r-s) (by omega) (by omega) this
 · have lB:u^(r+s)=1:=sub_eq_zero.mp h2
   by_cases h0:r+s=0
   · omega
   · by_cases h942:r+s=942
     · omega
     · exact Q04 lB (SA (r+s) (by omega) (by omega))
private lemma Lh (r:ℕ):Fu r<941:=VC _ (by norm_num)
private lemma FO : PF.natDegree<941 ∧PF.coeff 0≠PF.coeff (Fu 0) ∧(∑t∈QS 941,PF.coeff t)=0 ∧
  (∑t∈QS 941,(PF.coeff t)^2)=940:=by
 have NN:∀t:ℕ,PF.coeff t =∑r∈Jk (λr=>Fu r=t) (QS 472),Pt r:=by
  intro t;simp only[PF,WG,Xi,Zp,mul_ite,mul_one,mul_zero,Yu]
  refine QT rfl λr _=>?_;by_cases h:t=Fu r<;>simp[h,eq_comm]
 have Ee:PF.natDegree<941:=by
  refine Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le ?_)
  rw[Polynomial.degree_le_iff_coeff_zero];intro t ht;have ht':940<t:=WithBot.coe_lt_coe.mp ht
  rw[NN t];refine Vx λr hr=>?_
  have:=Lh r;have:=(QY.mp hr).2;omega
 have Mv:∀r∈QS 472,PF.coeff (Fu r)=Pt r:=by
  intro r hr;rw[NN];have hf:Jk (λs=>Fu s=Fu r) (QS 472)={r}:=by
   ext s;simp only[QY,Kp];exact⟨λ⟨hs,he⟩=>NH hs hr he,λh=>by rw[h];exact⟨hr,rfl⟩⟩
  rw[hf,ZP]
 have NM:∀t∉KE Fu (QS 472),PF.coeff t=0:=by
  intro t ht;rw[NN]
  refine Vx λr hr =>
   Q04 (JE.mpr ⟨r,(QY.mp hr).1,(QY.mp hr).2⟩) ht
 have M7:KE Fu (QS 472)⊆QS 941:=λt ht=>by
  rcases JE.mp ht with ⟨r,_,rfl⟩;exact QW.mpr (Lh r)
 have EE:(0:ℕ)∉KE Fu (QS 472):=by
  intro h0;rcases JE.mp h0 with ⟨r,hr,Ln⟩
  have rU:Pw ((Ff (537,807))^r)=0 :=aW (PH 758 (by norm_num)) (by simpa[Ln] using (Hd r).symm)
  set x:=(Ff (537,807))^r;have nQ:P9 x=1:=by
   have h1:P9 (Ff (537,807))=1:=by unfold P9 Ff;have RS:(941:aI)=0:=KO 941;linear_combination 538*RS
   have Dr:∀y z:Fp2,P9 (y*z)=P9 y*P9 z:=λy z=>by
    unfold P9
    change (y.a*z.a-y.b*z.b)*(y.a*z.a-y.b*z.b) - (y.a*z.a-y.b*z.b)*(y.a*z.b+y.b*z.a-y.b*z.b) +
     (y.a*z.b+y.b*z.a-y.b*z.b)*(y.a*z.b+y.b*z.a-y.b*z.b)=_
    ring
   have xL:∀n:ℕ,P9 (Ff (537,807)^n)=1:=λn=>by
    induction n with
    | zero=>change (1:aI)*1-1*0+0*0=1;ring
    | succ k ih=>rw[pow_succ,Dr,ih,h1,mul_one]
   exact xL r
  have h3b:(3:aI)*x.b^2=4:=by
   have:(2*x.a-x.b)^2+3*x.b^2=4*P9 x:=by unfold P9;ring
   rw[show 2*x.a-x.b=Pw x from rfl,rU,nQ] at this;linear_combination this
  have pV:¬eB (3:aI):=by
   have h1:eB (-1:aI):=⟨97,by
    have RS:(941:aI)=0:=KO 941
    linear_combination -10*RS⟩
   have h3:¬eB (-3:aI):=DE;intro hs;exact h3 (by simpa using h1.mul hs)
  have Mb:x.b≠0:=λhb=>PH 4 (by norm_num) (by simpa[hb] using h3b.symm)
  refine pV ⟨2*x.b⁻¹,?_⟩
  have tP:x.b*x.b⁻¹=1:=mul_inv_cancel₀ Mb
  calc (3:aI)=(3*x.b^2)*(x.b⁻¹*x.b⁻¹):=by
        rw[sq,show 3*(x.b*x.b)*(x.b⁻¹*x.b⁻¹)=3*((x.b*x.b⁻¹)*(x.b*x.b⁻¹))
          by ring,tP];ring
    _=(2*x.b⁻¹)*(2*x.b⁻¹):=by rw[h3b];ring
 have NB:PF.coeff 0≠PF.coeff (Fu 0):=by rw[NM 0 EE,Mv 0 (by norm_num)];simp[Pt]
 have Tg:(∑t∈QS 941,PF.coeff t) =∑r∈QS 472,Pt r:=by
  rw[←Zb M7 (λt _ ht=>NM t ht),YH (λr hr s hs h=>NH hr hs h)];exact QT rfl λr hr=>Mv r hr
 have p6:(∑t∈QS 941,(PF.coeff t)^2) =∑r∈QS 472,(Pt r)^2:=by
  rw[←Zb M7 (λt _ ht=>by rw[NM t ht];norm_num),YH (λr hr s hs h=>NH hr hs h)]
  exact QT rfl λr hr=>by rw[Mv r hr]
 have Nd:(∑r∈QS 472,Pt r)=0:=by
  have Al:∀m:ℕ,m≤157->(∑r∈QS (3*m+1),Pt r) =if m≤156 then 1 else 0:=by
   intro m hm;induction m with
   | zero=>simp[Pt]
   | succ m ih =>
     rw[show 3*(m+1)+1=(3*m+1)+1+1+1 by omega,Kk,Kk,Kk,ih (by omega)];by_cases Mm:m<156
     · rw[if_pos (by omega),if_pos (by omega)]
       have h1:Pt (3*m+1) = -1:=by unfold Pt;rw[if_neg (by omega),if_neg (by omega)]
       have h2:Pt (3*m+2) = -1:=by unfold Pt;rw[if_neg (by omega),if_neg (by omega)]
       have h3:Pt (3*m+3)=2:=by unfold Pt;rw[if_neg (by omega),if_pos (by omega)]
       rw[h1,h2,h3];norm_num
     · have Dg:m=156:=by omega
       subst Dg;norm_num[Pt]
  simpa using Al 157 (by norm_num)
 have Lk:(∑r∈QS 472,(Pt r)^2)=940:=by
  have Al:∀m:ℕ,m≤157->(∑r∈QS (3*m+1),(Pt r)^2) =if m≤156 then 1+6*(m:ℤ) else 940:=by
   intro m hm;induction m with
   | zero=>simp[Pt]
   | succ m ih =>
     rw[show 3*(m+1)+1=(3*m+1)+1+1+1 by omega,Kk,Kk,Kk,ih (by omega)];by_cases Mm:m<156
     · rw[if_pos (by omega),if_pos (by omega)]
       have h1:Pt (3*m+1) = -1:=by unfold Pt;rw[if_neg (by omega),if_neg (by omega)]
       have h2:Pt (3*m+2) = -1:=by unfold Pt;rw[if_neg (by omega),if_neg (by omega)]
       have h3:Pt (3*m+3)=2:=by unfold Pt;rw[if_neg (by omega),if_pos (by omega)]
       rw[h1,h2,h3];push_cast;ring
     · have Dg:m=156:=by omega
       subst Dg;norm_num[Pt]
  simpa using Al 157 (by norm_num)
 exact⟨Ee,NB,Tg.trans Nd,p6.trans Lk⟩
private lemma DT : Jz Pn PF≠0:=by
 intro h0;have Cb:minpoly ℚ Pn=Jv 941 ℚ :=(XJ F3 (by norm_num)).symm
 have kE:Jz Pn (PF.map (e4 ℤ ℚ))=0:=by rw[Yi];exact h0
 have DB:Jv 941 ℚ∣PF.map (e4 ℤ ℚ):=by rw[←Cb];exact minpoly.dvd ℚ Pn kE
 rcases DB with ⟨R,hR⟩
 have wL:R.natDegree=0:=by
  by_cases hR0:R=0
  · simp[hR0]
  · have h1:=FO.1
    have h2:(PF.map (e4 ℤ ℚ)).natDegree≤PF.natDegree :=Polynomial.natDegree_map_le
    have h3:(Jv 941 ℚ*R).natDegree=940+R.natDegree:=by rw[X0 (Jv.monic 941 ℚ).ne_zero hR0,KS,Zd Py]
    rw[hR,h3] at h2;omega
 rw[KH wL] at hR;have Ty:∀i<941,(PF.map (e4 ℤ ℚ)).coeff i=R.coeff 0:=by
  intro i hi;rw[hR,mul_comm,Xi,WA (R:=ℚ) (p:=941),WG];simp[Zp,hi]
 have MI:(PF.coeff 0:ℚ)=(PF.coeff (Fu 0):ℚ):=by
  simpa using (Ty 0 (by norm_num)).trans (Ty (Fu 0) (Lh 0)).symm
 exact FO.2.1 (ZF MI)
private def PE:Q0d := -(Ps/(941:Q0d))*Pn^366 *Jz Pn PF
private lemma D3 : ¬Yz 941 (KK ℚ PE):=by
 have pL:Jz Pn PF≠0:=DT;rcases Mh with ⟨m,L5,AL⟩
 have jA:(m:ℚ)≠0:=by rw[←L5];exact Algebra.norm_ne_zero_iff.mpr pL
 have Sh:Zq ℚ (Q0d)=940:=LG;have SK:KK ℚ (-1:Q0d)=1:=by
  rw[←map_one (e4 ℚ (Q0d)),←map_neg,Gn,Sh];exact Even.neg_one_pow ⟨470,rfl⟩
 have L0:KK ℚ (941:Q0d) =(941:ℚ)^940:=by rw[show (941:Q0d)=e4 ℚ _ 941 by simp,Gn,Sh]
 have SM:(KK ℚ Ps)^2=(941:ℚ)^940:=by rw[←map_pow,Me,L0]
 have z3:KK ℚ Ps=(941:ℚ)^470 ∨KK ℚ Ps = -((941:ℚ)^470):=by
  refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
  rw[SM,sq,←pow_add]
 have z2:KK ℚ Pn=1:=by
  have NP:(KK ℚ Pn)^941=1:=by rw[←map_pow,F3.pow_eq_one,map_one]
  exact(Odd.strictMono_pow (show Odd 941 from⟨470,by norm_num⟩)).injective (NP.trans (one_pow
    941).symm)
 have S9:KK ℚ PE=(m:ℚ)/(941:ℚ)^470 ∨KK ℚ PE = -((m:ℚ)/(941:ℚ)^470):=by
  have Dr:KK ℚ PE =KK ℚ Ps*(KK ℚ (941:Q0d))⁻¹ *(m:ℚ):=by
   have ha:PE=(-1)*(Ps*(941:Q0d)⁻¹) *Pn^366*Jz Pn PF:=by simp[PE,div_eq_mul_inv]
   have zG:KK ℚ (941:Q0d)⁻¹ =(KK ℚ (941:Q0d))⁻¹:=by
    refine eq_inv_of_mul_eq_one_left ?_
    rw[←map_mul,inv_mul_cancel₀ (by norm_num),map_one]
   rw[ha,map_mul,map_mul,map_mul,map_mul,zG,map_pow,SK,z2,one_pow,L5];ring
  have SG:(941:ℚ)^940=(941:ℚ)^470*(941:ℚ)^470:=by rw[←pow_add]
  have j6:(941:ℚ)^470≠0:=aZ 470 (by norm_num);rw[Dr,L0,SG,mul_inv];rcases z3 with hg | hg
  · left;rw[hg,←mul_assoc,mul_inv_cancel₀ j6,one_mul,div_eq_mul_inv,mul_comm]
  · right;rw[hg,neg_mul,←mul_assoc,mul_inv_cancel₀ j6,one_mul,neg_mul,div_eq_mul_inv,mul_comm]
 let T:=KK ℚ PE;have bO:T≠0:=by
  rcases S9 with h | h
  · change T=_ at h;rw[h];exact e0 jA (by positivity)
  · change T=_ at h;rw[h];exact neg_ne_zero.mpr (e0 jA (by positivity))
 refine DM bO ?_
 have zW:T.num*(941:ℤ)^470=m*(T.den:ℤ) ∨T.num*(941:ℤ)^470 = -(m*(T.den:ℤ)):=by
  rcases S9 with h | h
  · left
    have hq:(T.num:ℚ)/(T.den:ℚ)=(m:ℚ)/(941:ℚ)^470:=by rw[Gb];exact h
    have SV:(T.den:ℚ)≠0:=Jp.mpr T.pos.ne';rw[div_eq_div_iff SV (aZ 470 (by norm_num))] at hq
    have gK:(((T.num*(941:ℤ)^470:ℤ):ℚ))=(((m*(T.den:ℤ):ℤ):ℚ)):=by simp only[Kq,YD,ZD,JO];exact hq
    exact ZF gK
  · right
    have hq:(T.num:ℚ)/(T.den:ℚ) = -(m:ℚ)/(941:ℚ)^470:=by rw[Gb];change T=_ at h;rw[h,neg_div]
    have SV:(T.den:ℚ)≠0:=Jp.mpr T.pos.ne';rw[div_eq_div_iff SV (aZ 470 (by norm_num))] at hq
    have gK:(((T.num*(941:ℤ)^470:ℤ):ℚ))=(((-(m*(T.den:ℤ)):ℤ):ℚ)):=by
     simp only[Kq,YD,YE,ZD,JO];rw[hq,neg_mul]
    exact ZF gK
 have Cf:(97:ℤ)∣T.num*(941:ℤ)^470:=by
  rcases zW with h | h
  · rw[h];exact dvd_mul_of_dvd_left AL _
  · rw[h];exact(dvd_neg.mpr (dvd_mul_of_dvd_left AL _))
 have dU:aP (97:ℤ) (941:ℤ):=⟨-97,10,by norm_num⟩;have D6:aP (97:ℤ) ((941:ℤ)^470):=dU.pow_right
 exact D6.dvd_of_dvd_mul_right Cf
private lemma Ht (x y:Fp2):P9 (x*y)=P9 x*P9 y:=by
 change (x.a*y.a-x.b*y.b)*(x.a*y.a-x.b*y.b) - (x.a*y.a-x.b*y.b)*(x.a*y.b+x.b*y.a-x.b*y.b) +
   (x.a*y.b+x.b*y.a-x.b*y.b)*(x.a*y.b+x.b*y.a-x.b*y.b) =
  (x.a*x.a-x.a*x.b+x.b*x.b)*(y.a*y.a-y.a*y.b+y.b*y.b)
 ring
private lemma CI (x:Fp2):P9 x=0↔x=0 :=⟨λh=>Q0q λhx=>HN hx h,
 λh=>by subst h;change (0:aI)*0-0*0+0*0=0;ring⟩
private instance:CharP Fp2 941 :=⟨λn=>⟨λh=>(Jn n 941).mp (aT Fp2.a h),
  λh=>Fp2.ext ((Jn n 941).mpr h) rfl⟩⟩
private def UU (z:ℂ):ℂ :=Jl (2*(QX:ℂ)*J7*z)
private lemma Db:UU 0=1:=by simp[UU]
private lemma Pd (z w:ℂ):UU (z+w)=UU z*UU w:=by simp only[UU,mul_add,Vc]
private lemma nN (z w:ℂ):UU (z-w)=UU z*(UU w)⁻¹:=by
 simp only[UU,mul_sub,Complex.exp_sub,div_eq_mul_inv]
private lemma Hj (n:ℤ):UU (n:ℂ)=1:=by
 unfold UU;rw[show 2*(QX:ℂ)*J7*(n:ℂ)=(n:ℂ)*(2*(QX:ℂ)*J7) by ring]
 exact Complex.exp_int_mul_two_pi_mul_I n
private lemma PK (z:ℂ)(n:ℤ):UU (z+(n:ℂ))=UU z:=by rw[Pd,Hj,mul_one]
private lemma Pa {C:ℤ}(hC:C≠0){a b:ℤ}(h:(a-b)%C=0) : UU ((a:ℂ)/(C:ℂ))=UU ((b:ℂ)/(C:ℂ)):=by
 obtain⟨k,hk⟩:=KC h;have R7:(C:ℂ)≠0:=Int.cast_ne_zero.mpr hC
 have Dg:(a:ℂ)/(C:ℂ)=(b:ℂ)/(C:ℂ)+(k:ℂ):=by
  have ha:(a:ℂ)=(b:ℂ)+(C:ℂ)*(k:ℂ):=by
   have:a=b+C*k:=by linarith
   exact_mod_cast this
  rw[ha,add_div,mul_div_cancel_left₀ _ R7]
 rw[Dg,PK]
private lemma F9 (z:ℂ) : ‖UU z‖=JK (-2*QX*z.im):=by unfold UU;rw[JP];congr 1;simp[JT,Jt]
private def Pg:ℂ:=⟨-(1/2:ℝ),JZ 3/2⟩
private lemma FP:Pg^2+Pg+1=0:=by
 apply Yd
 · simp[Pg,sq];ring_nf;norm_num
 · simp[Pg,sq];ring
private lemma DG:Pg^3=1:=by linear_combination (Pg-1)*FP
private lemma Sx:(1+2*Pg)^2 = -3:=by linear_combination 4*FP
private lemma Sy:1+2*Pg=J7*(JZ 3:ℂ):=by
 apply Yd
 · simp[Pg]
 · simp[Pg];ring
private def UZ (a b:ℂ):ℂ:=a^2-a*b+b^2
private def Pk (a b:ℝ):ℝ:=a^2-a*b+b^2
private def UQ (a b:ℤ):ℤ:=a^2-a*b+b^2
private lemma TM (a b:ℝ):(1/4:ℝ)*(a^2+b^2)≤Pk a b:=by unfold Pk;nlinarith [eP (a-b),eP a,eP b]
private lemma F5 {c:ℝ}(hc:0<c)(p:ℕ)(b:ℝ) : (λx:ℝ=>((x:ℂ)^p)*Jl (-(c:ℂ)*(x:ℂ)^2+(b:ℂ)*(x:ℂ)))
   =O[KP ℝ] (λx:ℝ => |x| ^ (-(2:ℝ))):=by
 rw[Xh];refine⟨1,?_⟩;change _∈KP ℝ;rw[YM];let R:ℝ:=max 1 (max (2 * |b| / c+1) (2*((p:ℝ)+2)/c+1))
 let M:ℝ:=max R (JZ ((2/c)^(p+2)*(((p+2).factorial:ℝ)^2)+1) +
  ((2*((p+2:ℕ):ℝ))/c)*(((p+2).factorial:ℝ))+1)
 refine⟨UA 0 M,ProperSpace.isCompact_closedBall 0 M,λx hx=>?_⟩
 have hM:M < |x| := by simp only[Set.mem_compl_iff,GO,Real.dist_eq,sub_zero,Q0p] at hx;exact hx
 have LU:1 < |x| := eH ((le_max_left _ _).trans (le_max_left R _)) hM
 have Mr:0 < |x| := zero_lt_one.trans LU;have hbx:b*x≤(c/2)*x^2:=by
  have h1:b*x ≤ |b| * |x| := (le_abs_self _).trans (by rw[abs_mul])
  have h2:2 * |b| / c < |x| := eH ((by linarith [le_max_left (2 * |b| / c+1) (2*((p:ℝ)+2)/c+1)] :
    2 * |b| / c≤max (2 * |b| / c+1) (2*((p:ℝ)+2)/c+1)).trans
    ((le_max_right 1 _).trans (le_max_left R _))) hM
  have h3 : |b| < (c/2) * |x| := by have:=(div_lt_iff₀ hc).mp h2;linarith
  have h4 : |b| * |x| ≤ (c/2)*x^2:=by nlinarith [sq_abs x]
  exact h1.trans h4
 have Av : |x| ^ (p+2)≤JK ((c/2)*x^2):=by
  set k:ℕ:=p+2;have Ms:(0:ℝ)<(k:ℝ):=by positivity
  have hxk:2*(k:ℝ)/c ≤ |x| := by
   have:2*((p:ℝ)+2)/c≤R :=(by linarith [le_max_right (2 * |b| / c+1) (2*((p:ℝ)+2)/c+1)] :
     2*((p:ℝ)+2)/c≤_).trans (le_max_right 1 _)
   exact(show 2*(k:ℝ)/c≤R by push_cast [k];exact this).trans ((le_max_left R _).trans hM.le)
  have fM : |x| ≤ JK ((c/(2*(k:ℝ)))*x^2):=by
   have h1 : |x| ≤ (c/(2*(k:ℝ)))*x^2:=by
    rw[←sq_abs,sq];have hck:1≤(c/(2*(k:ℝ))) * |x| := by
     have:=(div_le_iff₀ hc).mp hxk
     rw[div_mul_eq_mul_div,one_le_div (by positivity)];linarith
    nlinarith
   exact h1.trans ((by linarith:_≤(c/(2*(k:ℝ)))*x^2+1).trans (Real.add_one_le_exp _))
  calc |x| ^ k≤(JK ((c/(2*(k:ℝ)))*x^2))^k :=
        pow_le_pow_left₀ Mr.le fM k
    _=JK ((c/2)*x^2):=by
        rw[←Real.exp_nat_mul];congr 1;field_simp
 change ‖_‖≤_;rw[norm_mul,norm_pow,JQ,K0,JP,one_mul,VW (Z4 Mr.le _)]
 have Ln:(-(c:ℂ)*(x:ℂ)^2+(b:ℂ)*(x:ℂ)).re = -c*x^2+b*x:=by simp[sq]
 rw[Ln];have zT:JK (-c*x^2+b*x)≤JK (-((c/2)*x^2)) :=XP.mpr (by linarith)
 have Hn:JK (-((c/2)*x^2))≤(|x| ^ (p+2))⁻¹:=by rw[Real.exp_neg];exact inv_anti₀ (Q0m Mr _) Av
 calc |x| ^ p*JK (-c*x^2+b*x)
     ≤ |x| ^ p*(|x| ^ (p+2))⁻¹ :=
       eR (zT.trans Hn) (Q0n Mr.le p)
   _ = |x| ^ (-(2:ℝ)):=by
       rw[pow_add,mul_inv,←mul_assoc,mul_inv_cancel₀ (aZ p Mr.ne'),one_mul,
         show (-(2:ℝ)) = -((2:ℕ):ℝ) by norm_num,GB Mr.le,UK]
private lemma Df {β:ℂ}(Qa:0<β.re)(v w:ℝ) : Vv (λx:ℝ=>Jl (-(QX:ℂ)*β*(x:ℂ)^2 -
    2*(QX:ℂ)*J7*(v:ℂ)*(x:ℂ))) w =
   (1/β^(1/2:ℂ)) *Jl (-(QX:ℂ)*((w+v:ℝ):ℂ)^2/β):=by
 have gW:=congrFun (fourier_gaussian_pi' Qa (-J7*(v:ℂ))) w;simp only[W4] at gW ⊢
 refine(Y7 (Kr λx=>?_)).trans (gW.trans ?_)
 · congr 2;ring
 · congr 2
   have hI2:J7^2 = -1:=Yl
   have h1:(w:ℂ)+J7*(-J7*(v:ℂ))=((w+v:ℝ):ℂ):=by push_cast;linear_combination -(v:ℂ)*hI2
   rw[h1];ring
private lemma Du {β:ℂ}(Qa:0<β.re)(v w:ℝ) : Vv (λx:ℝ=>(x:ℂ)*Jl (-(QX:ℂ)*β*(x:ℂ)^2 -
    2*(QX:ℂ)*J7*(v:ℂ)*(x:ℂ))) w =
   (-J7*((w+v:ℝ):ℂ)/(β*β^(1/2:ℂ))) *Jl (-(QX:ℂ)*((w+v:ℝ):ℂ)^2/β):=by
 have gL:(QX:ℂ)≠0:=V4.mpr XO;have Qb:β≠0:=λh=>by simp[h] at Qa
 have hc:0<QX*β.re:=eM Kj Qa;let u:ℝ->ℂ:=λx=>Jl (-2*(QX:ℂ)*J7*((w+v:ℝ):ℂ)*x)
 let u':ℝ->ℂ:=λx=>(-2*(QX:ℂ)*J7*((w+v:ℝ):ℂ))*u x
 let V:ℝ->ℂ:=λx=>(-(1/(2*(QX:ℂ)*β))) *Jl (-(QX:ℂ)*β*(x:ℂ)^2)
 let V':ℝ->ℂ:=λx=>(x:ℂ)*Jl (-(QX:ℂ)*β*(x:ℂ)^2)
 have hu:∀x:ℝ,HasDerivAt u (u' x) x:=λx=>by
  have h1:HasDerivAt (λt:ℝ => -2*(QX:ℂ)*J7*((w+v:ℝ):ℂ)*(t:ℂ)) (-2*(QX:ℂ)*J7*((w+v:ℝ):ℂ)) x:=by
   simpa using (Uz.hasDerivAt (x:=x)).const_mul (-2*(QX:ℂ)*J7*((w+v:ℝ):ℂ))
  simpa[u,u',mul_comm] using h1.cexp
 have hV:∀x:ℝ,HasDerivAt V (V' x) x:=λx=>by
  have h1:HasDerivAt (λt:ℝ=>(t:ℂ)^2) (2*(x:ℂ)) x:=by
   have h0:=(hasDerivAt_pow 2 (x:ℂ)).comp x Uz.hasDerivAt;exact h0.congr_deriv (by simp)
  have h2:HasDerivAt (λt:ℝ => -(QX:ℂ)*β*(t:ℂ)^2) (-(QX:ℂ)*β*(2*(x:ℂ))) x:=h1.const_mul _
  have h3:=(h2.cexp).const_mul (-(1/(2*(QX:ℂ)*β)));refine h3.congr_deriv ?_
  dsimp[V'];field_simp
 have FW:∀x:ℝ,‖u x‖=1:=λx=>by
  dsimp[u];rw[JP]
  have:(-2*(QX:ℂ)*J7*((w+v:ℝ):ℂ)*(x:ℂ)).re=0:=by simp[JT,Jt]
  rw[this,VE]
 have SR:Vq (λx:ℝ=>JK (-(QX*β.re)*x^2)) :=integrable_exp_neg_mul_sq hc
 have AO:Vq (λx:ℝ=>u x*V' x):=by
  have t7:Vq (λx:ℝ=>(1+x^2)*JK (-(QX*β.re)*x^2)):=by
   have h2:Vq (λx:ℝ=>x^2*JK (-(QX*β.re)*x^2)):=by
    have hr:=integrable_rpow_mul_exp_neg_mul_sq hc (s:=(2:ℝ)) (by norm_num)
    exact hr.congr (Kr λx=>by simp)
   exact(SR.add h2).congr (Kr λx=>by dsimp only[X9];ring)
  refine XK t7 ?_ ?_
  · exact Continuous.aestronglyMeasurable (by dsimp[u,V'];fun_prop)
  · refine Kr λx=>?_
    rw[norm_mul,FW,one_mul];dsimp[V'];rw[norm_mul,JQ,K0,JP]
    have Ln:(-(QX:ℂ)*β*(x:ℂ)^2).re = -(QX*β.re)*x^2:=by simp[sq,JT,Jt]
    rw[Ln];refine eS ?_ (JS _)
    nlinarith [eP (|x| - 1),sq_abs x]
 have AP:Vq (λx:ℝ=>u' x*V x):=by
  refine XK (SR.const_mul (‖-2*(QX:ℂ)*J7*((w+v:ℝ):ℂ)‖ *‖-(1/(2*(QX:ℂ)*β))‖))
   (Continuous.aestronglyMeasurable (by dsimp[u',u,V];fun_prop))
   (Kr λx=>?_)
  dsimp[u',V]
  rw[norm_mul,norm_mul (-2*(QX:ℂ)*J7*((w+v:ℝ):ℂ)),FW,mul_one,norm_mul (-(1/(2*(QX:ℂ)*β))),JP]
  have Ln:(-(QX:ℂ)*β*(x:ℂ)^2).re = -(QX*β.re)*x^2:=by simp[sq,JT,Jt]
  rw[Ln,←mul_assoc]
 have zH:Vq (λx:ℝ=>u x*V x):=by
  refine XK (SR.const_mul ‖-(1/(2*(QX:ℂ)*β))‖)
   (Continuous.aestronglyMeasurable (by dsimp[u,V];fun_prop))
   (Kr λx=>?_)
  dsimp[V];rw[norm_mul,FW,one_mul,norm_mul,JP]
  have Ln:(-(QX:ℂ)*β*(x:ℂ)^2).re = -(QX*β.re)*x^2:=by simp[sq,JT,Jt]
  rw[Ln]
 have sK:=MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (λx _=>hu x) (λx _=>hV x)
  AO AP zH
 have Nj:Vv (λx:ℝ=>(x:ℂ)*Jl (-(QX:ℂ)*β*(x:ℂ)^2 - 2*(QX:ℂ)*J7*(v:ℂ)*(x:ℂ))) w =∫ x:ℝ,u x*V' x:=by
  rw[W4];refine Y7 (Kr λx=>?_);dsimp only[u,V']
  rw[Circle.smul_def,U3,smul_eq_mul,←mul_assoc,mul_comm _ (x:ℂ),mul_assoc,←Vc,
   mul_left_comm (Jl _),←Vc]
  congr 2;push_cast;ring
 have Ai : -(∫ x:ℝ,u' x*V x) =(-J7*((w+v:ℝ):ℂ)/β) *Vv (λx:ℝ=>Jl (-(QX:ℂ)*β*(x:ℂ)^2 -
      2*(QX:ℂ)*J7*(v:ℂ)*(x:ℂ))) w:=by
  rw[W4,←MeasureTheory.integral_const_mul,←MeasureTheory.integral_neg];refine Y7 (Kr λx=>?_)
  dsimp[u',u,V]
  have Lt:Jl (-2*(QX:ℂ)*J7*((w+v:ℝ):ℂ)*(x:ℂ)) *Jl (-(QX:ℂ)*β*(x:ℂ)^2) =
    Jl (-(2*(QX:ℂ)*((x:ℂ)*(w:ℂ))*J7)) *Jl (-(QX:ℂ)*β*(x:ℂ)^2 - 2*(QX:ℂ)*J7*(v:ℂ)*(x:ℂ)):=by
   rw[←Vc,←Vc];congr 1;push_cast;ring
  have Ty : -((-2*(QX:ℂ)*J7*((w+v:ℝ):ℂ)) * -(1/(2*(QX:ℂ)*β))) = -J7*((w+v:ℝ):ℂ)/β:=by field_simp
  calc _ = -((-2*(QX:ℂ)*J7*((w+v:ℝ):ℂ)) *
        -(1/(2*(QX:ℂ)*β))) *
        (Jl (-2*(QX:ℂ)*J7*((w+v:ℝ):ℂ)*(x:ℂ)) *
          Jl (-(QX:ℂ)*β*(x:ℂ)^2)):=by ring
    _=_:=by rw[Circle.smul_def,U3,smul_eq_mul,Ty,Lt];congr 2;congr 1;push_cast;ring
 rw[Nj,sK,Ai,Df Qa v w];ring
private lemma HM {β:ℂ}(Qa:0<β.re)(Qz v:ℝ) : (∑' n:ℤ,Jl (-(QX:ℂ)*β*((n:ℂ)+(Qz:ℂ))^2 -
    2*(QX:ℂ)*J7*(v:ℂ)*((n:ℂ)+(Qz:ℂ)))) =
   (1/β^(1/2:ℂ)) *∑' m:ℤ,Jl (-(QX:ℂ)*(((m:ℝ)+v:ℝ):ℂ)^2/β) *UU ((m:ℂ)*(Qz:ℂ)):=by
 let f:ℝ->ℂ:=λx=>Jl (-(QX:ℂ)*β*(x:ℂ)^2 - 2*(QX:ℂ)*J7*(v:ℂ)*(x:ℂ))
 have NV:0<QX*β.re:=eM Kj Qa;have hβ_nsq:0<Jg β:=Vw.mpr (λh=>by simp[h] at Qa)
 have Lr:(1/β).re=β.re/Jg β:=by simp
 have jN:0<QX*(1/β).re:=eM Kj (by rw[Lr];positivity);have yJ:f =O[KP ℝ] (λx:ℝ => |x| ^ (-(2:ℝ))):=by
  refine(ZR (KP ℝ) (g:=λx:ℝ =>
   ((x:ℂ)^0)*Jl (-((QX*β.re:ℝ):ℂ)*(x:ℂ)^2 +((0:ℝ):ℂ)*(x:ℂ))) λx=>?_).trans (F5 NV 0 0)
  simp only[f,pow_zero,one_mul,W3,zero_mul,add_zero,JP];apply le_of_eq;congr 1;simp[sq,JT,Jt]
 have Ev:Vv f =O[KP ℝ] (λx:ℝ => |x| ^ (-(2:ℝ))):=by
  have ST:Vv f=λw:ℝ =>
    (1/β^(1/2:ℂ))*Jl (-(QX:ℂ)*((w+v:ℝ):ℂ)^2/β) :=
   Q03 (Df Qa v)
  rw[ST];refine Asymptotics.IsBigO.const_mul_left ?_ _
  refine(ZR _ λw=>?_).trans ((F5 jN 0 (-2*QX*(1/β).re*v)).const_mul_left (JK (-QX*(1/β).re*v^2)))
  simp only[pow_zero,one_mul,JP,norm_mul];rw[JQ,VW (JS _),←WE];apply le_of_eq;congr 1
  have:(-(QX:ℂ)*((w+v:ℝ):ℂ)^2/β).re = -(QX*(1/β).re)*(w+v)^2:=by
   rw[show -(QX:ℂ)*((w+v:ℝ):ℂ)^2/β = -(QX:ℂ)*((w+v:ℝ):ℂ)^2*(1/β) by ring];simp[sq,JT,Jt];ring
  rw[this];simp[sq];ring
 have Aq:=XZ (by dsimp[f];fun_prop) one_lt_two yJ Ev Qz
 have xK:=Aq.trans (tsum_congr λm:ℤ=>by
  rw[Df Qa v (m:ℝ),fourier_coe_apply])
 rw[←Q08];refine(tsum_congr λn=>?_).trans (xK.trans (tsum_congr λm=>?_))
 · dsimp[f];push_cast;simp[add_comm]
 · simp only[UU,mul_assoc];congr 2;congr 1;push_cast;ring
private lemma DP {β:ℂ}(Qa:0<β.re)(Qz v:ℝ) : (∑' n:ℤ,((n:ℂ)+(Qz:ℂ)) *Jl (-(QX:ℂ)*β*((n:ℂ)+(Qz:ℂ))^2 -
     2*(QX:ℂ)*J7*(v:ℂ)*((n:ℂ)+(Qz:ℂ)))) =
   (-J7/(β*β^(1/2:ℂ))) *∑' m:ℤ,(((m:ℝ)+v:ℝ):ℂ) *Jl (-(QX:ℂ)*(((m:ℝ)+v:ℝ):ℂ)^2/β) *
     UU ((m:ℂ)*(Qz:ℂ)):=by
 let f:ℝ->ℂ:=λx=>(x:ℂ)*Jl (-(QX:ℂ)*β*(x:ℂ)^2 - 2*(QX:ℂ)*J7*(v:ℂ)*(x:ℂ))
 have NV:0<QX*β.re:=eM Kj Qa;have hβ_nsq:0<Jg β:=Vw.mpr (λh=>by simp[h] at Qa)
 have Lr:(1/β).re=β.re/Jg β:=by simp
 have jN:0<QX*(1/β).re:=eM Kj (by rw[Lr];positivity);have yJ:f =O[KP ℝ] (λx:ℝ => |x| ^ (-(2:ℝ))):=by
  refine(ZR _ λx=>?_).trans (F5 NV 1 0)
  simp only[f,pow_one,norm_mul,JP,W3,zero_mul,add_zero];apply le_of_eq;congr 2;simp[sq,JT,Jt]
 have Ev:Vv f =O[KP ℝ] (λw:ℝ => |w| ^ (-(2:ℝ))):=by
  have Qb:β≠0:=λh=>by simp[h] at Qa
  have h1β:0<(1/β).re:=by rw[one_div,WZ];exact eN Qa (Vw.mpr Qb)
  have NV:0<QX*(1/β).re:=eM Kj h1β;set b1:ℝ := -2*QX*(1/β).re*v
  set C0:ℝ:=‖(-J7)/(β*β^(1/2:ℂ))‖ *JK (-QX*(1/β).re*v^2)
  have hO1:=((F5 NV 1 b1).norm_left).add (((F5 NV 0 b1).norm_left).const_mul_left |v|)
  refine(Asymptotics.IsBigO.of_bound C0 (Kr λw=>?_)).trans hO1
  rw[Du Qa v w]
  have hfl:(-J7*((w+v:ℝ):ℂ)/(β*β^(1/2:ℂ))) *Jl (-(QX:ℂ)*((w+v:ℝ):ℂ)^2/β) =
    ((-J7)/(β*β^(1/2:ℂ)))*(((w+v:ℝ):ℂ) *Jl (-(QX:ℂ)*((w+v:ℝ):ℂ)^2/β)):=by ring
  rw[hfl,norm_mul,norm_mul,JQ,K0,JP]
  have Ln:(-(QX:ℂ)*((w+v:ℝ):ℂ)^2/β).re =(-QX*(1/β).re*v^2)+(-(QX*(1/β).re)*w^2+b1*w):=by
   rw[show -(QX:ℂ)*((w+v:ℝ):ℂ)^2/β = -(QX:ℂ)*((w+v:ℝ):ℂ)^2*(1/β) by ring]
   dsimp[b1];simp[sq,JT,Jt];ring
  have hew : ‖Jl (-((QX*(1/β).re:ℝ):ℂ)*(w:ℂ)^2 +(b1:ℂ)*(w:ℂ))‖=JK (-(QX*(1/β).re)*w^2+b1*w):=by
   rw[JP];congr 1;simp[sq]
  rw[Ln,WE,VW (by positivity)];simp only[pow_one,pow_zero,one_mul,norm_mul,JQ,K0,hew]
  have vR : |w+v| ≤ |w| + |v| := abs_add_le w v;have R7:0≤C0:=by dsimp[C0];positivity
  have dG:0≤JK (-(QX*(1/β).re)*w^2+b1*w):=JS _
  have bJ:0 ≤ |w| * JK (-(QX*(1/β).re)*w^2+b1*w) +
    |v| * JK (-(QX*(1/β).re)*w^2+b1*w):=by positivity
  calc ‖(-J7)/(β*β^(1/2:ℂ))‖ *
        (|w+v| * (JK (-QX*(1/β).re*v^2) *
          JK (-(QX*(1/β).re)*w^2+b1*w)))
      = C0*(|w+v| * JK (-(QX*(1/β).re)*w^2+b1*w)):=by dsimp[C0];ring
    _≤C0*((|w| + |v|)*JK (-(QX*(1/β).re)*w^2+b1*w)) :=
        eR (eS vR dG) R7
    _=C0*(|w| * JK (-(QX*(1/β).re)*w^2+b1*w) +
        |v| * JK (-(QX*(1/β).re)*w^2+b1*w)):=by ring
 have Aq:=XZ (by dsimp[f];fun_prop) one_lt_two yJ Ev Qz
 have xK:=Aq.trans (tsum_congr λm:ℤ=>by
  rw[Du Qa v (m:ℝ),fourier_coe_apply,show 2*(QX:ℂ)*J7*(m:ℂ)*(Qz:ℂ)/((1:ℝ):ℂ) =
    2*(QX:ℂ)*J7*((m:ℂ)*(Qz:ℂ)) by push_cast;ring,←UU])
 rw[←Q08];refine(tsum_congr λn=>?_).trans (xK.trans (tsum_congr λm=>by ring))
 dsimp[f];push_cast;simp[add_comm]
private lemma NU {β:ℂ}(Qa:0<β.re) : β^(1/2:ℂ)*β^(1/2:ℂ)=β:=by
 have Qb:β≠0:=λh=>by simp[h] at Qa
 rw[←Complex.cpow_add _ _ Qb];norm_num
private lemma Mj {β:ℂ}(Qa:0<β.re){r:ℝ}(hr:0<r) : ((r:ℂ)*β)^(1/2:ℂ)=(JZ r:ℂ)*β^(1/2:ℂ):=by
 have h1 : -QX<WL (r:ℂ)+WL β:=by
  rw[WS hr.le,zero_add]
  exact(neg_lt_neg (by linarith [Kj]:QX/2<QX)).trans (Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl
    Qa))
 have h2:WL (r:ℂ)+WL β≤QX:=by
  rw[WS hr.le,zero_add]
  exact(Complex.arg_lt_pi_div_two_iff.mpr (.inl Qa)).le.trans (by linarith [Kj]:QX/2≤QX)
 rw[YU (aY (V4.mpr hr.ne') (λh=>by simp[h] at Qa)),
  Complex.log_mul (V4.mpr hr.ne') (λh=>by simp[h] at Qa) ⟨h1,h2⟩,
  add_mul,Vc,←YU (V4.mpr hr.ne'),
  ←YU (λh=>by simp[h] at Qa),
  Real.sqrt_eq_rpow,Complex.ofReal_cpow hr.le];push_cast;rfl
private lemma Px {κ:ℝ}(hκ:0<κ)(Qz QA:ℝ) : aR (λp:ℤ×ℤ =>
   ((1:ℝ) + |((p.1:ℝ)+Qz)| + |((p.2:ℝ)+QA)|) *JK (-κ*Pk ((p.1:ℝ)+Qz) ((p.2:ℝ)+QA))):=by
 let g:ℝ->ℤ->ℝ:=λt n=>(1 + |(n:ℝ)+t|)*JK (-(κ/4)*((n:ℝ)+t)^2)
 have hg:∀t:ℝ,aR (g t):=λt=>by
  have hO:(λx:ℝ=>(1 + |x+t|)*JK (-(κ/4)*(x+t)^2)) =O[KP ℝ] (λx:ℝ => |x| ^ (-(2:ℝ))):=by
   have hc:0<κ/4:=by positivity
   have h0:=(F5 hc 0 (-(κ/2)*t)).const_mul_left ((1 + |t|)*JK (-(κ/4)*t^2))
   have h1:=(F5 hc 1 (-(κ/2)*t)).const_mul_left (JK (-(κ/4)*t^2));rw[Xh] at h0 h1 ⊢
   rcases h0 with ⟨C0,R7⟩;rcases h1 with ⟨C1,u5⟩
   refine⟨|C0| + |C1| + 1,(R7.and u5).mono λx ⟨RF,LU⟩=>?_⟩
   simp only[pow_zero,one_mul,pow_one,norm_mul,JQ,K0,JP] at RF LU ⊢
   have hr:(-((κ/4:ℝ):ℂ)*(x:ℂ)^2+((-(κ/2)*t:ℝ):ℂ)*(x:ℂ)).re = -(κ/4)*x^2-(κ/2)*t*x:=by simp[sq];ring
   have lX : ‖(1:ℂ)+((|t| : ℝ):ℂ)‖=1 + |t| := by rw[←Wf,←Y9,JQ,VW (by positivity)]
   rw[hr,lX,abs_of_nonneg (Z4 (abs_nonneg x) _)] at RF
   rw[hr,abs_of_nonneg (Z4 (abs_nonneg x) _)] at LU;simp only[abs_of_nonneg (JS _)] at RF LU
   have Ml:JK (-(κ/4)*(x+t)^2) =JK (-(κ/4)*t^2)*JK (-(κ/4)*x^2-(κ/2)*t*x):=by rw[←WE];congr 1;ring
   have vR:1 + |x+t| ≤ (1 + |t|) + |x| := by linarith [abs_add_le x t]
   rw[abs_of_nonneg (by positivity:0≤1 + |x+t|),abs_of_nonneg (JS _),
    abs_of_nonneg (Z4 (abs_nonneg x) _)]
   have y9:(1 + |x+t|)*JK (-(κ/4)*(x+t)^2) ≤(1 + |t|)*JK (-(κ/4)*t^2)*JK (-(κ/4)*x^2-(κ/2)*t*x) +
     JK (-(κ/4)*t^2)*(|x| * JK (-(κ/4)*x^2-(κ/2)*t*x)):=by
    rw[Ml];have dD:0≤JK (-(κ/4)*t^2) *JK (-(κ/4)*x^2-(κ/2)*t*x):=by positivity
    calc (1 + |x+t|)*(JK (-(κ/4)*t^2) *
            JK (-(κ/4)*x^2-(κ/2)*t*x))
        ≤ ((1 + |t|) + |x|)*(JK (-(κ/4)*t^2) *
            JK (-(κ/4)*x^2-(κ/2)*t*x)) :=
          eS vR dD
      _=_:=by ring
   have hc0le:C0 ≤ |C0| := le_abs_self C0;have hc1le:C1 ≤ |C1| := le_abs_self C1
   have hrp:0 ≤ |x| ^ (-(2:ℝ)):=Z4 (abs_nonneg x) _;nlinarith
  exact summable_of_isBigO (Gh one_lt_two) (hO.comp_tendsto GU)
 have Dc:aR (λp:ℤ×ℤ=>g Qz p.1*g QA p.2) :=Summable.mul_of_nonneg (hg Qz) (hg QA)
   (λ_=>by dsimp[g];positivity) (λ_=>by dsimp[g];positivity)
 refine Summable.of_nonneg_of_le (λ_=>by positivity) (λ⟨a,b⟩=>?_) Dc
 dsimp[g];have h1:1 + |(a:ℝ)+Qz| + |(b:ℝ)+QA| ≤ (1 + |(a:ℝ)+Qz|)*(1 + |(b:ℝ)+QA|):=by
  nlinarith [abs_nonneg ((a:ℝ)+Qz),abs_nonneg ((b:ℝ)+QA)]
 have h2:JK (-κ*Pk ((a:ℝ)+Qz) ((b:ℝ)+QA)) ≤JK (-(κ/4)*((a:ℝ)+Qz)^2)*JK (-(κ/4)*((b:ℝ)+QA)^2):=by
  rw[←WE];apply XP.mpr
  have:=TM ((a:ℝ)+Qz) ((b:ℝ)+QA);nlinarith
 calc _≤((1 + |(a:ℝ)+Qz|)*(1 + |(b:ℝ)+QA|)) *
       (JK (-(κ/4)*((a:ℝ)+Qz)^2)*JK (-(κ/4)*((b:ℝ)+QA)^2)) :=
       mul_le_mul h1 h2 (JS _) (by positivity)
   _=_:=by ring
private lemma Nq (τ:UpperHalfPlane)(Qz QA:ℝ) : (∑' p:ℤ×ℤ,(((p.1:ℂ)+(Qz:ℂ))+((p.2:ℂ)+(QA:ℂ))*Pg) *
    UU (UZ ((p.1:ℂ)+(Qz:ℂ)) ((p.2:ℂ)+(QA:ℂ))*(τ:ℂ))) =
   (-1/(3*(τ:ℂ)^2)) *∑' q:ℤ×ℤ,((q.1:ℂ)+(q.2:ℂ)*Pg) *UU ((UZ (q.1:ℂ) (q.2:ℂ)/3)*(-1/(τ:ℂ))) *
     UU ((QA:ℂ)*(q.1:ℂ)-(Qz:ℂ)*(q.2:ℂ)):=by
 let β:ℂ := -2*J7*(τ:ℂ);have hβ_re:β.re=2*τ.im:=by simp[β,JT,Jt]
 have Qa:0<β.re:=by rw[hβ_re];linarith [τ.im_pos]
 have Qb:β≠0:=λh=>by simp[h] at Qa
 let γ:ℂ:=(3/4:ℂ)*β;have Qc:0<γ.re:=by
  have:γ.re=(3/4:ℝ)*β.re:=by simp[γ,JT]
  rw[this];positivity
 have hγ_half:γ^(1/2:ℂ)=(JZ (3/4):ℂ)*β^(1/2:ℂ):=by simpa[γ] using Mj Qa (r:=(3/4:ℝ)) (by norm_num)
 have qH:JZ (3/4:ℝ)=JZ 3/2:=by
  rw[Real.sqrt_div (by norm_num),show JZ (4:ℝ)=2 by
   rw[show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
 have hτ0:(τ:ℂ)≠0:=UpperHalfPlane.ne_zero τ
 have p3:aR (λp:ℤ×ℤ =>
   (((p.1:ℂ)+(Qz:ℂ))+((p.2:ℂ)+(QA:ℂ))*Pg) *UU (UZ ((p.1:ℂ)+(Qz:ℂ)) ((p.2:ℂ)+(QA:ℂ))*(τ:ℂ))):=by
  have AD : ‖Pg‖≤2:=by
   have : ‖Pg‖^2=1:=by rw[Y3];simp[Jg,Pg];ring_nf;norm_num
   nlinarith [eQ Pg]
  refine Summable.of_norm_bounded ((Px (eM (by positivity) τ.im_pos :
   0<2*QX*τ.im) Qz QA).mul_left 2) λ⟨a,b⟩=>?_
  rw[norm_mul,F9]
  have Ce:(UZ ((a:ℂ)+(Qz:ℂ)) ((b:ℂ)+(QA:ℂ))*(τ:ℂ)).im =Pk ((a:ℝ)+Qz) ((b:ℝ)+QA)*τ.im:=by
   have hq:UZ ((a:ℂ)+(Qz:ℂ)) ((b:ℂ)+(QA:ℂ)) =((Pk ((a:ℝ)+Qz) ((b:ℝ)+QA):ℝ):ℂ):=by simp[UZ,Pk]
   rw[hq,Jt,Za,Kz,zero_mul,add_zero];rfl
  rw[Ce,show -2*QX*(Pk ((a:ℝ)+Qz) ((b:ℝ)+QA)*τ.im) =
   -(2*QX*τ.im)*Pk ((a:ℝ)+Qz) ((b:ℝ)+QA) by ring,←mul_assoc]
  refine eS ?_ (JS _)
  have h1 : ‖((a:ℂ)+(Qz:ℂ))+((b:ℂ)+(QA:ℂ))*Pg‖ ≤‖(a:ℂ)+(Qz:ℂ)‖+‖(b:ℂ)+(QA:ℂ)‖*‖Pg‖ :=
   (norm_add_le _ _).trans (by rw[norm_mul])
  have ha : ‖(a:ℂ)+(Qz:ℂ)‖ = |(a:ℝ)+Qz| := by rw[←JL,←Y9,JQ,K0]
  have hb : ‖(b:ℂ)+(QA:ℂ)‖ = |(b:ℝ)+QA| := by rw[←JL,←Y9,JQ,K0]
  rw[ha,hb] at h1;nlinarith [abs_nonneg ((a:ℝ)+Qz),abs_nonneg ((b:ℝ)+QA)]
 have A9:=p3.comp_injective (Vn ℤ ℤ).injective;rw[←(Vn ℤ ℤ).tsum_eq]
 refine(Summable.tsum_prod' A9 (λb=>A9.prod_factor b)).trans ?_
 have qM:∀b:ℤ,(∑' a:ℤ,((a:ℂ)+(Qz:ℂ)+((b:ℂ)+(QA:ℂ))*Pg)*UU (UZ ((a:ℂ)+(Qz:ℂ))
   ((b:ℂ)+(QA:ℂ))*(τ:ℂ)))=Jl (-(QX:ℂ)*γ*(((b:ℝ)+QA:ℝ):ℂ)^2)*((-J7/(β*β^(1/2:ℂ)))*∑'
   m:ℤ,(((m:ℝ)+0:ℝ):ℂ)*Jl (-(QX:ℂ)*(((m:ℝ)+0:ℝ):ℂ)^2/β)*UU ((m:ℂ)*((Qz-((b:ℝ)+QA)/2:ℝ):ℂ))+(J7*(JZ
   3:ℂ)/2*(((b:ℝ)+QA:ℝ):ℂ))*((1/β^(1/2:ℂ))*∑' m:ℤ,Jl (-(QX:ℂ)*(((m:ℝ)+0:ℝ):ℂ)^2/β)*UU
   ((m:ℂ)*((Qz-((b:ℝ)+QA)/2:ℝ):ℂ)))):=λb=>by
  let yb:ℝ:=(b:ℝ)+QA;let ub:ℝ:=Qz-yb/2
  have D4:∀a:ℤ,(((a:ℂ)+(Qz:ℂ))+((b:ℂ)+(QA:ℂ))*Pg) *UU (UZ ((a:ℂ)+(Qz:ℂ)) ((b:ℂ)+(QA:ℂ))*(τ:ℂ)) =
    Jl (-(QX:ℂ)*γ*(yb:ℂ)^2) *((((a:ℂ)+(ub:ℂ)) *Jl (-(QX:ℂ)*β*((a:ℂ)+(ub:ℂ))^2 -
        2*(QX:ℂ)*J7*((0:ℝ):ℂ)*((a:ℂ)+(ub:ℂ)))) +
      (J7*(JZ 3:ℂ)/2*(yb:ℂ)) *Jl (-(QX:ℂ)*β*((a:ℂ)+(ub:ℂ))^2 -
        2*(QX:ℂ)*J7*((0:ℝ):ℂ)*((a:ℂ)+(ub:ℂ)))):=λa=>by
   have HZ:((a:ℂ)+(Qz:ℂ))+((b:ℂ)+(QA:ℂ))*Pg =((a:ℂ)+(ub:ℂ))+J7*(JZ 3:ℂ)/2*(yb:ℂ):=by
    have gN:Pg = -(1/2:ℂ)+J7*(JZ 3:ℂ)/2:=by apply Yd<;>simp[Pg]
    rw[gN];dsimp[ub,yb];push_cast;ring
   have Lt:UU (UZ ((a:ℂ)+(Qz:ℂ)) ((b:ℂ)+(QA:ℂ))*(τ:ℂ)) =Jl (-(QX:ℂ)*γ*(yb:ℂ)^2) *
      Jl (-(QX:ℂ)*β*((a:ℂ)+(ub:ℂ))^2 - 2*(QX:ℂ)*J7*((0:ℝ):ℂ)*((a:ℂ)+(ub:ℂ))):=by
    unfold UU UZ;rw[←Vc];congr 1;dsimp[γ,β,ub,yb];push_cast;have hI2:J7^2 = -1:=Yl
    rw[show -2*J7*(τ:ℂ) = -2*J7*(τ:ℂ) from rfl];ring
   rw[HZ,Lt];ring
  have kZ:aR (λa:ℤ=>((a:ℂ)+(ub:ℂ)) *Jl (-(QX:ℂ)*β*((a:ℂ)+(ub:ℂ))^2 -
     2*(QX:ℂ)*J7*((0:ℝ):ℂ)*((a:ℂ)+(ub:ℂ)))):=by
   have hO:(λx:ℝ=>((x:ℂ)+(ub:ℂ)) *Jl (-(QX:ℂ)*β*((x:ℂ)+(ub:ℂ))^2)) =O[KP ℝ]
     (λx:ℝ => |x| ^ (-(2:ℝ))):=by
    have hc:0<QX*β.re:=eM Kj Qa
    have:=(F5 hc 1 0).comp_tendsto (show XY (λx:ℝ=>x+ub) (KP ℝ) (KP ℝ) by
      intro S hS;rcases YM.mp hS with ⟨K,hKc,hKS⟩
      exact YM.mpr ⟨(λx=>x-ub) '' K,hKc.image (by fun_prop),λx hx=>hKS λhm =>
        hx ⟨x+ub,hm,by ring⟩⟩)
    exact(ZR _ λx=>by
     simp only[Kt,pow_one,norm_mul,JP,W3,zero_mul,add_zero,Y9]
     apply le_of_eq;congr 2;simp[sq,JT,Jt]).trans
     (this.trans (by
      rw[Xh];refine⟨4,?_⟩;change _∈KP ℝ;rw[YM]
      refine⟨UA 0 (2 * |ub| + 1),ProperSpace.isCompact_closedBall _ _,λx hx=>?_⟩
      simp only[Set.mem_compl_iff,GO,Real.dist_eq,sub_zero,Q0p] at hx
      have hxu : |x| / 2 ≤ |x+ub| := by
       have:=abs_sub_abs_le_abs_sub x (-ub)
       rw[sub_neg_eq_add,abs_neg] at this;linarith [abs_nonneg x,abs_nonneg ub]
      have hxp:0 < |x| := by linarith [abs_nonneg ub]
      change ‖|x+ub| ^ (-(2:ℝ))‖≤4*‖|x| ^ (-(2:ℝ))‖
      rw[VW (Z4 (abs_nonneg _) _),VW (Z4 (abs_nonneg _) _)]
      simp only[show (-(2:ℝ)) = -((2:ℕ):ℝ) by norm_num,GB (abs_nonneg _),UK]
      have:(|x| / 2)^2 ≤ |x+ub| ^ 2:=by nlinarith
      have Hn:=inv_anti₀ (by positivity) this
      calc (|x+ub| ^ 2)⁻¹≤((|x| / 2)^2)⁻¹:=Hn
        _=4*(|x| ^ 2)⁻¹:=by have : |x| ≠ 0:=hxp.ne';field_simp;ring))
   have NJ:aR (λa:ℤ => |(a:ℝ)| ^ (-(2:ℝ))):=by
    have hs:=Gh one_lt_two;exact hs.congr λa=>by rw[GB (abs_nonneg _),inv_eq_one_div]
   rcases (hO.comp_tendsto GU).bound with ⟨C1,u5⟩
   refine Summable.of_norm_bounded_eventually (NJ.mul_left C1) ?_
   exact u5.mono λa ha=>by
    simpa[K0,abs_of_nonneg (Z4 (abs_nonneg _) _)] using ha
  have x8:aR (λa:ℤ =>
    Jl (-(QX:ℂ)*β*((a:ℂ)+(ub:ℂ))^2 - 2*(QX:ℂ)*J7*((0:ℝ):ℂ)*((a:ℂ)+(ub:ℂ)))):=by
   have mK:=((Px (eM Kj Qa) ub 0).comp_injective (Vn ℤ ℤ).injective).prod_factor 0
   refine Summable.of_norm_bounded mK λa=>?_
   rw[JP]
   have Ln:(-(QX:ℂ)*β*((a:ℂ)+(ub:ℂ))^2 - 2*(QX:ℂ)*J7*((0:ℝ):ℂ)*((a:ℂ)+(ub:ℂ))).re =
     -(QX*β.re)*Pk ((a:ℝ)+ub) ((0:ℤ)+0):=by
    simp[Pk,sq,JT,Jt]
   rw[Ln];exact le_mul_of_one_le_left (JS _) (by simp)
  exact(tsum_congr λa:ℤ=>D4 a).trans (by
   rw[Q08,Summable.tsum_add kZ (x8.mul_left _),Q08,DP Qa ub 0,HM Qa ub 0])
 refine(tsum_congr qM).trans ?_
 have hinvβ_pos:0<(1/β).re:=by have xR:0<Jg β:=Vw.mpr Qb;rw[one_div,WZ];positivity
 let termBD:ℤ->ℤ->ℂ:=λb d =>
  let yb:ℝ:=(b:ℝ)+QA
  (Jl (-(QX:ℂ)*(d:ℂ)^2/β)*UU ((d:ℂ)*(Qz:ℂ))) *(((-J7/(β*β^(1/2:ℂ)))*(d:ℂ) +
    (J7*(JZ 3:ℂ)/2/β^(1/2:ℂ))*(yb:ℂ)) *
    Jl (-(QX:ℂ)*γ*(yb:ℂ)^2 - 2*(QX:ℂ)*J7*(((d:ℝ)/2:ℝ):ℂ)*(yb:ℂ)))
 have Hq:aR (Uu termBD):=by
  let gb:ℤ->ℝ:=λb =>
   (1 + |(b:ℝ)+QA|)*JK (-(QX*γ.re)*((b:ℝ)+QA)^2)
  let gd:ℤ->ℝ:=λd =>
   (1 + |(d:ℝ)|)*JK (-(QX*(1/β).re)*(d:ℝ)^2)
  have LM:aR gb :=Summable.of_nonneg_of_le (λ_=>by dsimp[gb];positivity) (λb=>by
     dsimp[gb];simp only[Pk];apply le_of_eq;congr 1
     · simp[add_comm]
     · congr 1;ring)
    (((Px (eM Kj Qc) QA 0).comp_injective (Vn ℤ ℤ).injective).prod_factor 0)
  have hgd:aR gd :=Summable.of_nonneg_of_le (λ_=>by dsimp[gd];positivity) (λd=>by
     dsimp[gd];simp only[Pk];apply le_of_eq;congr 1
     · simp
     · congr 2;ring)
    ((Px (eM Kj hinvβ_pos) 0 0).prod_factor 0)
  let Cbd:ℝ:=‖-J7/(β*β^(1/2:ℂ))‖ +‖J7*(JZ 3:ℂ)/2/β^(1/2:ℂ)‖
  refine Summable.of_norm_bounded ((Summable.mul_of_nonneg LM hgd (λ_=>by dsimp[gb];positivity)
    (λ_=>by dsimp[gd];positivity)).mul_left Cbd) λ⟨b,d⟩=>?_
  dsimp[Uu,termBD,gb,gd]
  rw[norm_mul,norm_mul,norm_mul,F9,show ((d:ℂ)*(Qz:ℂ)).im=0 by simp[Jt],mul_zero,VE,mul_one,JP,JP]
  have TW:(-(QX:ℂ)*(d:ℂ)^2/β).re = -(QX*(1/β).re)*(d:ℝ)^2:=by
   rw[show -(QX:ℂ)*(d:ℂ)^2/β = -(QX:ℂ)*(d:ℂ)^2*(1/β) by ring];simp[sq,JT,Jt];ring
  have Am:(-(QX:ℂ)*γ*(((b:ℝ)+QA:ℝ):ℂ)^2 - 2*(QX:ℂ)*J7*(((d:ℝ)/2:ℝ):ℂ) *
     (((b:ℝ)+QA:ℝ):ℂ)).re = -(QX*γ.re)*((b:ℝ)+QA)^2:=by
   simp[sq,JT,Jt]
  rw[TW,Am]
  have HZ : ‖-J7/(β*β^(1/2:ℂ))*(d:ℂ) +J7*(JZ 3:ℂ)/2/β^(1/2:ℂ)*(((b:ℝ)+QA:ℝ):ℂ)‖ ≤
    Cbd*((1 + |(b:ℝ)+QA|)*(1 + |(d:ℝ)|)):=by
   have ht:=(norm_add_le (-J7/(β*β^(1/2:ℂ))*(d:ℂ)) (J7*(JZ 3:ℂ)/2/β^(1/2:ℂ)*(((b:ℝ)+QA:ℝ):ℂ))).trans
    (by rw[norm_mul,norm_mul,show ‖(d:ℂ)‖ = |(d:ℝ)| by
       rw[←JL,JQ,K0],
      JQ,K0])
   have u5 : ‖-J7/(β*β^(1/2:ℂ))‖≤Cbd:=le_add_of_nonneg_right (eQ _)
   have hC2 : ‖J7*(JZ 3:ℂ)/2/β^(1/2:ℂ)‖≤Cbd:=le_add_of_nonneg_left (eQ _)
   have h1:=eS u5 (abs_nonneg (d:ℝ));have h2:=eS hC2 (abs_nonneg ((b:ℝ)+QA))
   have R7:0≤Cbd:=(eQ _).trans u5;nlinarith [abs_nonneg ((b:ℝ)+QA),abs_nonneg (d:ℝ)]
  calc _=‖-J7/(β*β^(1/2:ℂ))*(d:ℂ) +
        J7*(JZ 3:ℂ)/2/β^(1/2:ℂ)*(((b:ℝ)+QA:ℝ):ℂ)‖ *
        (JK (-(QX*γ.re)*((b:ℝ)+QA)^2) *
          JK (-(QX*(1/β).re)*(d:ℝ)^2)):=by ring
    _≤Cbd*((1 + |(b:ℝ)+QA|)*(1 + |(d:ℝ)|)) *
        (JK (-(QX*γ.re)*((b:ℝ)+QA)^2) *
          JK (-(QX*(1/β).re)*(d:ℝ)^2)) :=
        eS HZ (by positivity)
    _=_:=by ring
 have AJ:∀b:ℤ,Jl (-(QX:ℂ)*γ*(((b:ℝ)+QA:ℝ):ℂ)^2) *(-J7/(β*β^(1/2:ℂ)) *(∑' m:ℤ,(((m:ℝ)+0:ℝ):ℂ) *
      Jl (-(QX:ℂ)*(((m:ℝ)+0:ℝ):ℂ)^2/β) *
      UU ((m:ℂ)*((Qz-((b:ℝ)+QA)/2:ℝ):ℂ))) +
    J7*(JZ 3:ℂ)/2*(((b:ℝ)+QA:ℝ):ℂ) *(1/β^(1/2:ℂ) *∑' m:ℤ,Jl (-(QX:ℂ)*(((m:ℝ)+0:ℝ):ℂ)^2/β) *
       UU ((m:ℂ)*((Qz-((b:ℝ)+QA)/2:ℝ):ℂ)))) =
   ∑' d:ℤ,termBD b d:=λb=>by
  have SW:aR (λm:ℤ=>(((m:ℝ)+0:ℝ):ℂ) *Jl (-(QX:ℂ)*(((m:ℝ)+0:ℝ):ℂ)^2/β) *
    UU ((m:ℂ)*((Qz-((b:ℝ)+QA)/2:ℝ):ℂ))):=by
   refine Summable.of_norm_bounded ((Px (eM Kj hinvβ_pos) 0 0).prod_factor 0) λm=>?_
   simp only[add_zero,JL,norm_mul,JP,F9];have Ce:((m:ℂ)*((Qz-((b:ℝ)+QA)/2:ℝ):ℂ)).im=0:=by simp[Jt]
   rw[Ce,mul_zero,VE,mul_one,show ‖(m:ℂ)‖ = |(m:ℝ)| by rw[←JL,JQ,K0]]
   have Ln:(-(QX:ℂ)*(m:ℂ)^2/β).re = -(QX*(1/β).re)*Pk (m:ℝ) 0:=by
    rw[show -(QX:ℂ)*(m:ℂ)^2/β = -(QX:ℂ)*(m:ℂ)^2*(1/β) by ring];simp[Pk,sq,JT,Jt];ring
   rw[Ln,show Pk (m:ℝ) 0=Pk ((0:ℤ):ℝ) (m:ℝ) by unfold Pk;simp];exact eS (by simp) (JS _)
  have EK:aR (λm:ℤ =>
    Jl (-(QX:ℂ)*(((m:ℝ)+0:ℝ):ℂ)^2/β) *
    UU ((m:ℂ)*((Qz-((b:ℝ)+QA)/2:ℝ):ℂ))):=by
   refine Summable.of_norm_bounded ((Px (eM Kj hinvβ_pos) 0 0).prod_factor 0) λm=>?_
   simp only[add_zero,JL,norm_mul,JP,F9];have Ce:((m:ℂ)*((Qz-((b:ℝ)+QA)/2:ℝ):ℂ)).im=0:=by simp[Jt]
   rw[Ce,mul_zero,VE,mul_one];have Ln:(-(QX:ℂ)*(m:ℂ)^2/β).re = -(QX*(1/β).re)*Pk (m:ℝ) 0:=by
    rw[show -(QX:ℂ)*(m:ℂ)^2/β = -(QX:ℂ)*(m:ℂ)^2*(1/β) by ring];simp[Pk,sq,JT,Jt];ring
   rw[Ln,show Pk (m:ℝ) 0=Pk ((0:ℤ):ℝ) (m:ℝ) by unfold Pk;simp]
   exact le_mul_of_one_le_left (JS _) (by simp)
  rw[←Q08,←Q08,←Q08,←Summable.tsum_add (SW.mul_left _) ((EK.mul_left _).mul_left _),←Q08]
  refine tsum_congr λd=>?_
  dsimp[termBD]
  have pP:UU ((d:ℂ)*((Qz-((b:ℝ)+QA)/2:ℝ):ℂ)) *Jl (-(QX:ℂ)*γ*(((b:ℝ)+QA:ℝ):ℂ)^2) =UU ((d:ℂ)*(Qz:ℂ)) *
     Jl (-(QX:ℂ)*γ*(((b:ℝ)+QA:ℝ):ℂ)^2 - 2*(QX:ℂ)*J7*(((d:ℝ)/2:ℝ):ℂ) *(((b:ℝ)+QA:ℝ):ℂ)):=by
   unfold UU;rw[←Vc,←Vc];congr 1;push_cast;ring
  have t4:(((d:ℝ)+0:ℝ):ℂ)=(d:ℂ):=by simp
  rw[t4];linear_combination (Jl (-(QX:ℂ)*(d:ℂ)^2/β) *(-J7/(β*β^(1/2:ℂ))*(d:ℂ) +
     J7*(JZ 3:ℂ)/2/β^(1/2:ℂ)*(((b:ℝ)+QA:ℝ):ℂ)))*pP
 refine(tsum_congr AJ).trans ?_
 refine(Summable.tsum_comm' Hq (λb=>Hq.prod_factor b) (λd=>(Hq.comp_injective (Vn ℤ
   ℤ).injective).prod_factor d)).symm.trans ?_
 have zV:∀d:ℤ,(∑' b:ℤ,termBD b d) =(-1/(3*(τ:ℂ)^2)) *∑' k:ℤ,((k:ℂ)+(-(d:ℤ):ℂ)*Pg) *
     UU ((UZ (k:ℂ) (-(d:ℤ):ℂ)/3)*(-1/(τ:ℂ))) *
     UU ((QA:ℂ)*(k:ℂ)-(Qz:ℂ)*(-(d:ℤ):ℂ)):=λd=>by
  let v:ℝ:=(d:ℝ)/2
  have l9:aR (λb:ℤ =>
    Jl (-(QX:ℂ)*γ*((b:ℂ)+(QA:ℂ))^2 - 2*(QX:ℂ)*J7*(v:ℂ)*((b:ℂ)+(QA:ℂ)))):=by
   refine Summable.of_norm_bounded
    (((Px (eM Kj Qc) QA 0).comp_injective (Vn ℤ ℤ).injective).prod_factor 0) λb=>?_
   rw[JP]
   have hr:(-(QX:ℂ)*γ*((b:ℂ)+(QA:ℂ))^2 - 2*(QX:ℂ)*J7*(v:ℂ)*((b:ℂ)+(QA:ℂ))).re =
     -(QX*γ.re)*Pk ((b:ℝ)+QA) 0:=by
    simp[Pk,sq,JT,Jt]
   rw[hr,show Pk ((b:ℝ)+QA) 0=Pk ((b:ℝ)+QA) ((0:ℤ)+0) by simp]
   exact le_mul_of_one_le_left (JS _) (by change 1≤1 + |(b:ℝ)+QA| + |((0:ℤ):ℝ)+0|;simp)
  have l8:aR (λb:ℤ=>((b:ℂ)+(QA:ℂ)) *Jl (-(QX:ℂ)*γ*((b:ℂ)+(QA:ℂ))^2 -
     2*(QX:ℂ)*J7*(v:ℂ)*((b:ℂ)+(QA:ℂ)))):=by
   refine Summable.of_norm_bounded
    (((Px (eM Kj Qc) QA 0).comp_injective (Vn ℤ ℤ).injective).prod_factor 0) λb=>?_
   rw[norm_mul,JP,show ‖(b:ℂ)+(QA:ℂ)‖ = |(b:ℝ)+QA| by
    rw[←JL,←Y9,JQ,K0]]
   have hr:(-(QX:ℂ)*γ*((b:ℂ)+(QA:ℂ))^2 - 2*(QX:ℂ)*J7*(v:ℂ)*((b:ℂ)+(QA:ℂ))).re =
     -(QX*γ.re)*Pk ((b:ℝ)+QA) 0:=by
    simp[Pk,sq,JT,Jt]
   rw[hr,show Pk ((b:ℝ)+QA) 0=Pk ((b:ℝ)+QA) ((0:ℤ)+0) by simp]
   exact eS (by change |(b:ℝ)+QA| ≤ 1 + |(b:ℝ)+QA| + |((0:ℤ):ℝ)+0|;simp) (JS _)
  have Ml:(∑' b:ℤ,termBD b d) =(Jl (-(QX:ℂ)*(d:ℂ)^2/β)*UU ((d:ℂ)*(Qz:ℂ))) *
     (((-J7/(β*β^(1/2:ℂ)))*(d:ℂ)) *(∑' b:ℤ,Jl (-(QX:ℂ)*γ*((b:ℂ)+(QA:ℂ))^2 -
       2*(QX:ℂ)*J7*(v:ℂ)*((b:ℂ)+(QA:ℂ)))) +
     (J7*(JZ 3:ℂ)/2/β^(1/2:ℂ)) *(∑' b:ℤ,((b:ℂ)+(QA:ℂ)) *Jl (-(QX:ℂ)*γ*((b:ℂ)+(QA:ℂ))^2 -
        2*(QX:ℂ)*J7*(v:ℂ)*((b:ℂ)+(QA:ℂ))))):=by
   rw[←Q08,←Q08,←Summable.tsum_add (l9.mul_left _) (l8.mul_left _),←Q08];refine tsum_congr λb=>?_
   dsimp[termBD,v];push_cast;ring
  rw[Ml,HM Qc QA v,DP Qc QA v];have hinvγ_pos:0<(1/γ).re:=by
   have hγ0:γ≠0:=λh=>by simp[h] at Qc
   have:=Vw.mpr hγ0;rw[one_div,WZ];positivity
  have l5:aR (λk:ℤ =>
    Jl (-(QX:ℂ)*(((k:ℝ)+v:ℝ):ℂ)^2/γ) *UU ((k:ℂ)*(QA:ℂ))):=by
   refine Summable.of_norm_bounded
    (((Px (eM Kj hinvγ_pos) v 0).comp_injective (Vn ℤ ℤ).injective).prod_factor 0) λk=>?_
   rw[norm_mul,JP,F9,show ((k:ℂ)*(QA:ℂ)).im=0 by simp[Jt],mul_zero,VE,mul_one]
   have hr:(-(QX:ℂ)*(((k:ℝ)+v:ℝ):ℂ)^2/γ).re = -(QX*(1/γ).re)*Pk ((k:ℝ)+v) 0:=by
    rw[show -(QX:ℂ)*(((k:ℝ)+v:ℝ):ℂ)^2/γ = -(QX:ℂ)*(((k:ℝ)+v:ℝ):ℂ)^2*(1/γ) by ring]
    simp[Pk,sq,JT,Jt];ring
   rw[hr,show Pk ((k:ℝ)+v) 0=Pk ((k:ℝ)+v) ((0:ℤ)+0) by simp]
   exact le_mul_of_one_le_left (JS _) (by change 1≤1 + |(k:ℝ)+v| + |((0:ℤ):ℝ)+0|;simp)
  have l4:aR (λk:ℤ=>(((k:ℝ)+v:ℝ):ℂ) *Jl (-(QX:ℂ)*(((k:ℝ)+v:ℝ):ℂ)^2/γ) *UU ((k:ℂ)*(QA:ℂ))):=by
   refine Summable.of_norm_bounded
    (((Px (eM Kj hinvγ_pos) v 0).comp_injective (Vn ℤ ℤ).injective).prod_factor 0) λk=>?_
   rw[norm_mul,norm_mul,JP,F9,show ((k:ℂ)*(QA:ℂ)).im=0 by simp[Jt],mul_zero,VE,mul_one,JQ,K0]
   have hr:(-(QX:ℂ)*(((k:ℝ)+v:ℝ):ℂ)^2/γ).re = -(QX*(1/γ).re)*Pk ((k:ℝ)+v) 0:=by
    rw[show -(QX:ℂ)*(((k:ℝ)+v:ℝ):ℂ)^2/γ = -(QX:ℂ)*(((k:ℝ)+v:ℝ):ℂ)^2*(1/γ) by ring]
    simp[Pk,sq,JT,Jt];ring
   rw[hr,show Pk ((k:ℝ)+v) 0=Pk ((k:ℝ)+v) ((0:ℤ)+0) by simp]
   exact eS (by change |(k:ℝ)+v| ≤ 1 + |(k:ℝ)+v| + |((0:ℤ):ℝ)+0|;simp) (JS _)
  rw[←mul_assoc,←mul_assoc,←Q08,←Q08,←Summable.tsum_add (l5.mul_left _) (l4.mul_left _),←Q08,←Q08]
  refine tsum_congr λk=>?_
  have tN:β^(1/2:ℂ)*β^(1/2:ℂ)=β:=NU Qa;have hbh0:β^(1/2:ℂ)≠0:=λh=>Qb (by rw[←tN,h,zero_mul])
  have lA:(JZ 3:ℂ)≠0 :=V4.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have x6:(JZ 3:ℂ)^2=3:=by rw[←We,WD (by norm_num)];norm_num
  have hβ_sq:β^2 = -4*(τ:ℂ)^2:=by dsimp[β];rw[mul_pow,mul_pow,Yl];ring
  have NN:(-J7/(β*β^(1/2:ℂ))*(d:ℂ)*(1/γ^(1/2:ℂ))) +(J7*(JZ 3:ℂ)/2/β^(1/2:ℂ) *
     (-J7/(γ*γ^(1/2:ℂ)))*(((k:ℝ)+v:ℝ):ℂ)) =
    (-1/(3*(τ:ℂ)^2))*((k:ℂ)+(-(d:ℤ):ℂ)*Pg):=by
   rw[hγ_half,qH];dsimp[γ,v];have gN:Pg = -(1/2:ℂ)+J7*(JZ 3:ℂ)/2:=by apply Yd<;>simp[Pg]
   rw[gN];push_cast
   have NV : -J7/(β*β^(1/2:ℂ))*(d:ℂ) *(1/((JZ 3:ℂ)/2*β^(1/2:ℂ))) =(-2*J7*(JZ 3:ℂ)/(3*β^2))*(d:ℂ):=by
    field_simp;rw[sq (β^(1/2:ℂ)),tN,sq (JZ 3:ℂ),show (JZ 3:ℂ)*(JZ 3:ℂ)=3 by rw[←sq,x6]]
   have jN:J7*(JZ 3:ℂ)/2/β^(1/2:ℂ) *(-J7/(3/4*β*((JZ 3:ℂ)/2*β^(1/2:ℂ)))) =4/(3*β^2):=by
    field_simp;rw[sq (β^(1/2:ℂ)),tN,Yl];ring
   rw[NV,jN,hβ_sq];field_simp;ring
  have zU:Jl (-(QX:ℂ)*(d:ℂ)^2/β) *Jl (-(QX:ℂ)*(((k:ℝ)+v:ℝ):ℂ)^2/γ) =
    UU ((UZ (k:ℂ) (-(d:ℤ):ℂ)/3)*(-1/(τ:ℂ))):=by
   unfold UU UZ;rw[←Vc];congr 1;dsimp[γ,β,v];push_cast;field_simp;rw[Yl];ring
  have xM:UU ((d:ℂ)*(Qz:ℂ))*UU ((k:ℂ)*(QA:ℂ)) =UU ((QA:ℂ)*(k:ℂ)-(Qz:ℂ)*(-(d:ℤ):ℂ)):=by
   rw[←Pd];congr 1;ring
  calc _=(Jl (-(QX:ℂ)*(d:ℂ)^2/β) *
        Jl (-(QX:ℂ)*(((k:ℝ)+v:ℝ):ℂ)^2/γ)) *
        (UU ((d:ℂ)*(Qz:ℂ))*UU ((k:ℂ)*(QA:ℂ))) *
        ((-J7/(β*β^(1/2:ℂ))*(d:ℂ)*(1/γ^(1/2:ℂ))) +
          (J7*(JZ 3:ℂ)/2/β^(1/2:ℂ) *
            (-J7/(γ*γ^(1/2:ℂ)))*(((k:ℝ)+v:ℝ):ℂ))):=by ring
    _=_:=by rw[zU,xM,NN];ring
 simp_rw[zV,Q08];congr 1;have hinvτ_im:0<(-1/(τ:ℂ)).im:=by
  have xR:0<Jg (τ:ℂ):=Vw.mpr hτ0
  have:(-1/(τ:ℂ)).im=τ.im/Jg (τ:ℂ):=by simp[G1];ring
  rw[this];exact eN τ.im_pos xR
 have uZ:aR (λq:ℤ×ℤ=>((q.1:ℂ)+(q.2:ℂ)*Pg) *UU ((UZ (q.1:ℂ) (q.2:ℂ)/3)*(-1/(τ:ℂ))) *
   UU ((QA:ℂ)*(q.1:ℂ)-(Qz:ℂ)*(q.2:ℂ))):=by
  have AD : ‖Pg‖≤2:=by
   have : ‖Pg‖^2=1:=by rw[Y3];simp[Jg,Pg];ring_nf;norm_num
   nlinarith [eQ Pg]
  refine Summable.of_norm_bounded ((Px
   (show 0<2*QX*((-1/(τ:ℂ)).im/3) by positivity) 0 0).mul_left 2)
   λ⟨c,d⟩=>?_
  rw[norm_mul,norm_mul,F9,F9,show ((QA:ℂ)*(c:ℂ)-(Qz:ℂ)*(d:ℂ)).im=0 by simp[Jt],mul_zero,VE,mul_one]
  have Ce:((UZ (c:ℂ) (d:ℂ)/3)*(-1/(τ:ℂ))).im =Pk ((c:ℝ)+0) ((d:ℝ)+0)*((-1/(τ:ℂ)).im/3):=by
   have hq:UZ (c:ℂ) (d:ℂ)/3=((Pk (c:ℝ) (d:ℝ)/3:ℝ):ℂ):=by simp[UZ,Pk]
   rw[hq,Jt,Za,Kz,zero_mul,add_zero,add_zero,add_zero];ring
  rw[Ce,show -2*QX*(Pk ((c:ℝ)+0) ((d:ℝ)+0)*((-1/(τ:ℂ)).im/3)) =
   -(2*QX*((-1/(τ:ℂ)).im/3))*Pk ((c:ℝ)+0) ((d:ℝ)+0) by ring,
   ←mul_assoc]
  refine eS ?_ (JS _)
  have h1:=(norm_add_le (c:ℂ) ((d:ℂ)*Pg)).trans (by rw[norm_mul])
  rw[show ‖(c:ℂ)‖ = |(c:ℝ)+0| by
     rw[add_zero,←JL,JQ,K0],
    show ‖(d:ℂ)‖ = |(d:ℝ)+0| by
     rw[add_zero,←JL,JQ,K0]] at h1
  nlinarith [abs_nonneg ((c:ℝ)+0),abs_nonneg ((d:ℝ)+0)]
 have vZ:=uZ.comp_injective (Vn ℤ ℤ).injective;rw[←(Vn ℤ ℤ).tsum_eq,←(Equiv.neg ℤ).tsum_eq]
 exact(tsum_congr λd=>tsum_congr λk=>by simp).trans vZ.tsum_prod.symm
private def Pb (ψ:ℤ->ℤ->ℂ)(z:UpperHalfPlane):ℂ :=∑' p:ℤ×ℤ,ψ p.1 p.2*((p.1:ℂ)+(p.2:ℂ)*Pg) *
  UU (UZ (p.1:ℂ) (p.2:ℂ)*(z:ℂ))
private def P5 (ψ:ℤ->ℤ->ℂ)(A:ℤ)(C:ℕ)(c d:ℤ):ℂ :=∑r∈QS C,∑s∈QS C,ψ (r:ℤ) (s:ℤ) *
   UU (((A*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ)/(C:ℂ))
private lemma PY {ψ:ℤ->ℤ->ℂ}{B:ℝ}(hB:0≤B) (hψ:∀a b,‖ψ a b‖≤B) (z:UpperHalfPlane) :
  aR (λp:ℤ×ℤ=>ψ p.1 p.2*((p.1:ℂ)+(p.2:ℂ)*Pg) *UU (UZ (p.1:ℂ) (p.2:ℂ)*(z:ℂ))):=by
 have gN : ‖Pg‖≤2:=by
  have : ‖Pg‖^2=1:=by rw[Y3];simp[Jg,Pg];ring_nf;norm_num
  nlinarith [eQ Pg]
 refine Summable.of_norm_bounded ((Px (show 0<2*QX*z.im by linarith [eM Kj z.im_pos])
   0 0).mul_left (2*B)) λ⟨a,b⟩=>?_
 rw[norm_mul,norm_mul,F9];have Ce:(UZ (a:ℂ) (b:ℂ)*(z:ℂ)).im=Pk ((a:ℝ)+0) ((b:ℝ)+0)*z.im:=by
  have hq:UZ (a:ℂ) (b:ℂ)=((Pk (a:ℝ) (b:ℝ):ℝ):ℂ):=by simp[UZ,Pk]
  rw[hq,Jt,Za,Kz,zero_mul,add_zero,add_zero,add_zero];rfl
 rw[Ce,show -2*QX*(Pk ((a:ℝ)+0) ((b:ℝ)+0)*z.im) =
  -(2*QX*z.im)*Pk ((a:ℝ)+0) ((b:ℝ)+0) by ring,←mul_assoc]
 refine eS ?_ (JS _)
 have h1:=(norm_add_le (a:ℂ) ((b:ℂ)*Pg)).trans (by rw[norm_mul])
 rw[show ‖(a:ℂ)‖ = |(a:ℝ)+0| by
    rw[add_zero,←JL,JQ,K0],
   show ‖(b:ℂ)‖ = |(b:ℝ)+0| by
    rw[add_zero,←JL,JQ,K0]] at h1
 have h2 : ‖(a:ℂ)+(b:ℂ)*Pg‖≤2*(1 + |(a:ℝ)+0| + |(b:ℝ)+0|):=by
  nlinarith [abs_nonneg ((a:ℝ)+0),abs_nonneg ((b:ℝ)+0)]
 calc ‖ψ a b‖*‖(a:ℂ)+(b:ℂ)*Pg‖
     ≤ B*(2*(1 + |(a:ℝ)+0| + |(b:ℝ)+0|)) :=
       mul_le_mul (hψ a b) h2 (eQ _) hB
   _=2*B*(1 + |(a:ℝ)+0| + |(b:ℝ)+0|):=by ring
private lemma HX {ψ:ℤ->ℤ->ℂ}{C:ℕ}(hC:0<C) (RZ:∀a b,ψ (a+(C:ℤ)) b=ψ a b)
  (RY:∀a b,ψ a (b+(C:ℤ))=ψ a b)
  (γ:Ji (e6) ℤ) (Qd:γ.1 1 0=(C:ℤ))
  (z:UpperHalfPlane) :
  ((Pb ψ)∣[(2:ℤ)] γ) z =(-1/(3*(C:ℂ))) *∑' q:ℤ×ℤ,P5 ψ (γ.1 0 0) C q.1 q.2 *((q.1:ℂ)+(q.2:ℂ)*Pg) *
     UU (UZ (q.1:ℂ) (q.2:ℂ)*((z:ℂ)+(γ.1 1 1:ℂ)/(C:ℂ))/3):=by
 set A:ℤ:=γ.1 0 0;set B:ℤ:=γ.1 0 1;set D:ℤ:=γ.1 1 1
 have DC:A*D-B*(C:ℤ)=1:=by have hd:=γ.2;rw[KY] at hd;simpa[A,B,D,Qd] using hd
 have Nh:∀a b k l:ℤ,ψ (k*(C:ℤ)+a) (l*(C:ℤ)+b)=ψ a b:=by
  have RG:∀a b k:ℤ,ψ (k*(C:ℤ)+a) b=ψ a b:=λa b k=>by
   induction k using Vk with
   | zero=>simp
   | succ k ih=>rw[show ((k:ℤ)+1)*(C:ℤ)+a=(k:ℤ)*(C:ℤ)+a+(C:ℤ) by ring,RZ,ih]
   | pred k ih =>
     have:=RZ ((-(k:ℤ)-1)*(C:ℤ)+a) b
     rw[show (-(k:ℤ)-1)*(C:ℤ)+a+(C:ℤ) = -(k:ℤ)*(C:ℤ)+a by ring] at this;rw[←this,ih]
  have Nv:∀a b l:ℤ,ψ a (l*(C:ℤ)+b)=ψ a b:=λa b l=>by
   induction l using Vk with
   | zero=>simp
   | succ l ih=>rw[show ((l:ℤ)+1)*(C:ℤ)+b=(l:ℤ)*(C:ℤ)+b+(C:ℤ) by ring,RY,ih]
   | pred l ih =>
     have:=RY a ((-(l:ℤ)-1)*(C:ℤ)+b)
     rw[show (-(l:ℤ)-1)*(C:ℤ)+b+(C:ℤ) = -(l:ℤ)*(C:ℤ)+b by ring] at this;rw[←this,ih]
  exact λa b k l=>(RG a _ k).trans (Nv a b l)
 let Sbox:=QS C ×ˢ QS C;let Q3:ℝ:=∑p∈Sbox,‖ψ (p.1:ℤ) (p.2:ℤ)‖;have hMψ_nn:0≤Q3:=UC λ_ _=>eQ _
 have hψ_bdd:∀a b:ℤ,‖ψ a b‖≤Q3:=λa b=>by
  have LN:(0:ℤ)<(C:ℤ):=VH.mpr hC;let ra:ℕ:=(a%(C:ℤ)).toNat
  let rb:ℕ:=(b%(C:ℤ)).toNat;have Ek:a=(a/(C:ℤ))*(C:ℤ)+(ra:ℤ):=by
   have h1:=Jh (Jc a LN.ne');have h2:=Js a (C:ℤ);dsimp[ra];linarith
  have TB:b=(b/(C:ℤ))*(C:ℤ)+(rb:ℤ):=by
   have h1:=Jh (Jc b LN.ne');have h2:=Js b (C:ℤ);dsimp[rb];linarith
  have Rr:(ra,rb)∈Sbox:=Jm.mpr ⟨QW.mpr (by
    have:=Ju a LN
    have:=Jh (Jc a LN.ne');omega),
   QW.mpr (by
    have:=Ju b LN
    have:=Jh (Jc b LN.ne');omega)⟩
  conv_lhs=>rw[Ek,TB,Nh]
  exact U8 (f:=λp:ℕ×ℕ=>‖ψ p.1 p.2‖) (λ_ _=>eQ _) Rr
 rw[JB];let w:ℂ:=(z:ℂ)+(D:ℂ)/(C:ℂ)
 have R7:(C:ℂ)≠0:=Jp.mpr hC.ne';have RV:w.im=z.im:=by
  dsimp[w]
  have:((D:ℂ)/(C:ℂ)).im=0:=by rw[←JL,←VV,←YX,Kz]
  simp[this]
 have LV:w≠0:=λh=>z.im_pos.ne' (by rw[←RV,h,UJ])
 have yR:JR γ z=(C:ℂ)*w:=by
  have R7:(C:ℂ)≠0:=Jp.mpr hC.ne';change (((γ.1 1 0:ℤ):ℂ))*(z:ℂ)+((γ.1 1 1:ℤ):ℂ)=(C:ℂ)*w
  rw[Qd,JO];dsimp[w,D];field_simp
 have sN:((γ•z:UpperHalfPlane):ℂ)=(A:ℂ)/(C:ℂ)-1/((C:ℂ)^2*w):=by
  rw[K7];change ((A:ℂ)*(z:ℂ)+(B:ℂ))/(((γ.1 1 0:ℤ):ℂ)*(z:ℂ)+(D:ℂ))=_;rw[Qd,JO]
  have wO:(C:ℂ)*(z:ℂ)+(D:ℂ)≠0:=by
   have:(C:ℂ)*(z:ℂ)+(D:ℂ)=(C:ℂ)*w:=by dsimp[w];field_simp
   rw[this];exact aY R7 LV
  have dK:(A:ℂ)*(D:ℂ)-(B:ℂ)*(C:ℂ)=1:=by exact_mod_cast DC
  dsimp[w];have h1:(C:ℂ)^2*((z:ℂ)+(D:ℂ)/(C:ℂ)) =(C:ℂ)*((C:ℂ)*(z:ℂ)+(D:ℂ)):=by field_simp
  rw[h1,div_sub_div _ _ R7 (aY R7 wO),div_eq_div_iff wO (aY R7 (aY R7 wO))]
  linear_combination -(C:ℂ)*((C:ℂ)*(z:ℂ)+(D:ℂ))*dK
 let τ:UpperHalfPlane:=⟨-1/w,by
  have xR:0<Jg w:=Vw.mpr LV
  have:(-1/w).im=w.im/Jg w:=by simp[G1];ring
  rw[this,RV];exact eN z.im_pos xR⟩
 have hτ_coe:(τ:ℂ) = -1/w:=rfl;have hτ_inv : -1/(τ:ℂ)=w:=by rw[hτ_coe];field_simp
 have kC:Pb ψ (γ•z) =∑r∈QS C,∑s∈QS C,ψ (r:ℤ) (s:ℤ) *UU (((A*UQ (r:ℤ) (s:ℤ):ℤ):ℂ)/(C:ℂ)) *
     ((C:ℂ)*∑' p:ℤ×ℤ,(((p.1:ℂ)+(((r:ℝ)/(C:ℝ):ℝ):ℂ)) +((p.2:ℂ)+(((s:ℝ)/(C:ℝ):ℝ):ℂ))*Pg) *
      UU (UZ ((p.1:ℂ)+(((r:ℝ)/(C:ℝ):ℝ):ℂ)) ((p.2:ℂ)+(((s:ℝ)/(C:ℝ):ℝ):ℂ))*(τ:ℂ))):=by
  let eC:Fin C×ℤ≃ℤ :={
    toFun:=λ⟨r,k⟩=>k*(C:ℤ)+(r.1:ℤ)
    invFun:=λa=>(⟨(a%(C:ℤ)).toNat,by
     have LN:(0:ℤ)<(C:ℤ):=VH.mpr hC
     have:=Ju a LN
     have:=Jh (Jc a LN.ne');omega⟩,a/(C:ℤ))
    left_inv:=λ⟨r,k⟩=>by
     have LN:(0:ℤ)<(C:ℤ):=VH.mpr hC
     have DO:(k*(C:ℤ)+(r.1:ℤ))%(C:ℤ)=(r.1:ℤ):=by rw[Gk,Va (KM _) (by exact_mod_cast r.2)]
     have SU:(k*(C:ℤ)+(r.1:ℤ))/(C:ℤ)=k:=by
      rw[mul_comm k,Ut _ _ LN.ne',Uj (KM _) (by exact_mod_cast r.2),add_zero]
     ext
     · dsimp;rw[DO];exact Zf r.1
     · dsimp;exact SU
    right_inv:=λa=>by
     dsimp
     have LN:(0:ℤ)<(C:ℤ):=VH.mpr hC
     rw[Jh (Jc a LN.ne'),mul_comm _ (C:ℤ),Js]}
  let e2:(Fin C×Fin C)×(ℤ×ℤ)≃ℤ×ℤ :={
    toFun:=λ⟨⟨r,s⟩,⟨k,l⟩⟩=>(eC (r,k),eC (s,l))
    invFun:=λ⟨a,b⟩=>(((eC.symm a).1,(eC.symm b).1),((eC.symm a).2,(eC.symm b).2))
    left_inv:=λ⟨⟨r,s⟩,⟨k,l⟩⟩=>by simp
    right_inv:=λ⟨a,b⟩=>by simp}
  unfold Pb;have Rl:=(PY hMψ_nn hψ_bdd (γ•z)).comp_injective e2.injective;rw[←e2.tsum_eq]
  have rV:(∑' c:(Fin C×Fin C)×ℤ×ℤ,ψ (e2 c).1 (e2 c).2*(((e2 c).1:ℂ)+((e2 c).2:ℂ)*Pg) *
     UU (UZ ((e2 c).1:ℂ) ((e2 c).2:ℂ)*((γ•z:UpperHalfPlane):ℂ))) =
    ∑' p1:Fin C×Fin C,∑' p2:ℤ×ℤ,ψ (e2 (p1,p2)).1 (e2 (p1,p2)).2 *
      (((e2 (p1,p2)).1:ℂ)+((e2 (p1,p2)).2:ℂ)*Pg) *
      UU (UZ ((e2 (p1,p2)).1:ℂ) ((e2 (p1,p2)).2:ℂ) *((γ•z:UpperHalfPlane):ℂ)):=Rl.tsum_prod
  rw[rV,tsum_fintype,YA]
  have AW:∀H:ℕ->ℕ->ℂ,(∑x:Fin C,∑y:Fin C,H x.1 y.1) =∑r∈QS C,∑s∈QS C,H r s:=λH =>
   (QT rfl λx _=>Vy (H x.1) C).trans (Vy (λr=>∑s∈QS C,H r s) C)
  have dB:=AW (λr s:ℕ=>(∑' p2:ℤ×ℤ,(ψ (p2.1*(C:ℤ)+(r:ℤ)) (p2.2*(C:ℤ)+(s:ℤ)) *
     (((p2.1*(C:ℤ)+(r:ℤ):ℤ):ℂ)+((p2.2*(C:ℤ)+(s:ℤ):ℤ)*Pg)) *
     UU (UZ ((p2.1*(C:ℤ)+(r:ℤ):ℤ):ℂ) ((p2.2*(C:ℤ)+(s:ℤ):ℤ):ℂ)*((γ•z:UpperHalfPlane):ℂ)))))
  refine dB.trans ?_
  refine QT rfl λr _=>QT rfl λs _=>?_
  rw[←Q08,←Q08];refine tsum_congr λ⟨k,l⟩=>?_
  dsimp only[τ];rw[Nh (r:ℤ) (s:ℤ) k l]
  have HZ:((k*(C:ℤ)+(r:ℤ):ℤ):ℂ) +((l*(C:ℤ)+(s:ℤ):ℤ):ℂ)*Pg =(C:ℂ)*(((k:ℂ)+(((r:ℝ)/(C:ℝ):ℝ):ℂ)) +
     ((l:ℂ)+(((s:ℝ)/(C:ℝ):ℝ):ℂ))*Pg):=by
   push_cast;field_simp
  have Lt:UU (UZ ((k*(C:ℤ)+(r:ℤ):ℤ):ℂ) ((l*(C:ℤ)+(s:ℤ):ℤ):ℂ)*((γ•z:UpperHalfPlane):ℂ)) =
    UU (((A*UQ (r:ℤ) (s:ℤ):ℤ):ℂ)/(C:ℂ)) *UU (UZ ((k:ℂ)+(((r:ℝ)/(C:ℝ):ℝ):ℂ))
      ((l:ℂ)+(((s:ℝ)/(C:ℝ):ℝ):ℂ))*(τ:ℂ)):=by
   rw[sN]
   have An:UZ ((k*(C:ℤ)+(r:ℤ):ℤ):ℂ) ((l*(C:ℤ)+(s:ℤ):ℤ):ℂ)*((A:ℂ)/(C:ℂ)) =
     ((A*UQ (r:ℤ) (s:ℤ):ℤ):ℂ)/(C:ℂ) +((A*((C:ℤ)*(k^2-k*l+l^2) +
       k*(2*(r:ℤ)-(s:ℤ))+l*(2*(s:ℤ)-(r:ℤ))):ℤ):ℂ):=by
    unfold UZ UQ;push_cast;field_simp;ring
   have xI : -(UZ ((k*(C:ℤ)+(r:ℤ):ℤ):ℂ) ((l*(C:ℤ)+(s:ℤ):ℤ):ℂ)*(1/((C:ℂ)^2*w))) =
     UZ ((k:ℂ)+(((r:ℝ)/(C:ℝ):ℝ):ℂ)) ((l:ℂ)+(((s:ℝ)/(C:ℝ):ℝ):ℂ))*(τ:ℂ):=by
    rw[hτ_coe];unfold UZ;push_cast;field_simp
   rw[mul_sub,sub_eq_add_neg,Pd,An,PK,xI]
  rw[HZ,Lt];ring
 rw[kC,yR];simp_rw[Nq,hτ_inv]
 have vW:∀r s:ℕ,aR (λq:ℤ×ℤ =>
   ((q.1:ℂ)+(q.2:ℂ)*Pg) *UU (UZ (q.1:ℂ) (q.2:ℂ)/3*w) *UU ((((s:ℝ)/(C:ℝ):ℝ):ℂ)*(q.1:ℂ) -
     (((r:ℝ)/(C:ℝ):ℝ):ℂ)*(q.2:ℂ))):=λr s=>by
  have gN : ‖Pg‖≤2:=by
   have : ‖Pg‖^2=1:=by rw[Y3];simp[Jg,Pg];ring_nf;norm_num
   nlinarith [eQ Pg]
  refine Summable.of_norm_bounded ((Px (show 0<2*QX*(z.im/3) by
    linarith [eM Kj z.im_pos]) 0 0).mul_left 2) λ⟨c,d⟩=>?_
  rw[norm_mul,norm_mul,F9,F9,show ((((s:ℝ)/(C:ℝ):ℝ):ℂ)*(c:ℂ) -
    (((r:ℝ)/(C:ℝ):ℝ):ℂ)*(d:ℂ)).im=0 by simp[Jt],
   mul_zero,VE,mul_one]
  have Ce:(UZ (c:ℂ) (d:ℂ)/3*w).im =Pk ((c:ℝ)+0) ((d:ℝ)+0)*(z.im/3):=by
   have hq:UZ (c:ℂ) (d:ℂ)/3=((Pk (c:ℝ) (d:ℝ)/3:ℝ):ℂ):=by simp[UZ,Pk]
   rw[hq,Jt,Za,Kz,RV];ring
  rw[Ce,show -2*QX*(Pk ((c:ℝ)+0) ((d:ℝ)+0)*(z.im/3)) =
   -(2*QX*(z.im/3))*Pk ((c:ℝ)+0) ((d:ℝ)+0) by ring,←mul_assoc]
  refine eS ?_ (JS _)
  have h1:=(norm_add_le (c:ℂ) ((d:ℂ)*Pg)).trans (by rw[norm_mul])
  rw[show ‖(c:ℂ)‖ = |(c:ℝ)+0| by
     rw[add_zero,←JL,JQ,K0],
    show ‖(d:ℂ)‖ = |(d:ℝ)+0| by
     rw[add_zero,←JL,JQ,K0]] at h1
  nlinarith [abs_nonneg ((c:ℝ)+0),abs_nonneg ((d:ℝ)+0)]
 have zS:((C:ℂ)*(-1/(3*(τ:ℂ)^2)))*((C:ℂ)*w)^(-(2:ℤ)) = -1/(3*(C:ℂ)):=by
  rw[hτ_coe,zpow_neg,zpow_ofNat];field_simp
 rw[Jx]
 have Ap:(∑r∈QS C,(∑s∈QS C,ψ (r:ℤ) (s:ℤ) *UU (((A*UQ (r:ℤ) (s:ℤ):ℤ):ℂ)/(C:ℂ)) *
    ((C:ℂ)*(-1/(3*(τ:ℂ)^2)*∑' q:ℤ×ℤ,((q.1:ℂ)+(q.2:ℂ)*Pg)*UU (UZ (q.1:ℂ) (q.2:ℂ)/3*w) *
      UU ((((s:ℝ)/(C:ℝ):ℝ):ℂ)*(q.1:ℂ) - (((r:ℝ)/(C:ℝ):ℝ):ℂ)*(q.2:ℂ))))) *
    ((C:ℂ)*w)^(-(2:ℤ))) =
   (-1/(3*(C:ℂ)))*∑r∈QS C,∑s∈QS C,∑' q:ℤ×ℤ,ψ (r:ℤ) (s:ℤ) *
     UU (((A*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*q.1-(r:ℤ)*q.2:ℤ):ℂ) /(C:ℂ)) *
     ((q.1:ℂ)+(q.2:ℂ)*Pg)*UU (UZ (q.1:ℂ) (q.2:ℂ)*w/3):=by
  rw[J6];refine QT rfl λr _=>?_
  rw[Jx,J6];refine QT rfl λs _=>?_
  calc _=(((C:ℂ)*(-1/(3*(τ:ℂ)^2)))*((C:ℂ)*w)^(-(2:ℤ))) *
        ((ψ (r:ℤ) (s:ℤ)*UU (((A*UQ (r:ℤ) (s:ℤ):ℤ):ℂ)/(C:ℂ))) *
          ∑' q:ℤ×ℤ,((q.1:ℂ)+(q.2:ℂ)*Pg) *
            UU (UZ (q.1:ℂ) (q.2:ℂ)/3*w) *
            UU ((((s:ℝ)/(C:ℝ):ℝ):ℂ)*(q.1:ℂ) -
              (((r:ℝ)/(C:ℝ):ℝ):ℂ)*(q.2:ℂ))):=by ring
    _=_:=by
        rw[zS];congr 1;rw[←Q08]
        refine tsum_congr λ⟨c,d⟩=>?_
        have pP:UU (((A*UQ (r:ℤ) (s:ℤ):ℤ):ℂ)/(C:ℂ)) *
            UU ((((s:ℝ)/(C:ℝ):ℝ):ℂ)*(c:ℂ) -
              (((r:ℝ)/(C:ℝ):ℝ):ℂ)*(d:ℂ)) =
            UU (((A*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ) /
              (C:ℂ)):=by
          rw[←Pd];congr 1;push_cast;field_simp;ring
        rw[show UZ (c:ℂ) (d:ℂ)/3*w=UZ (c:ℂ) (d:ℂ)*w/3 by ring]
        linear_combination ψ (r:ℤ) (s:ℤ)*((c:ℂ)+(d:ℂ)*Pg) *
          UU (UZ (c:ℂ) (d:ℂ)*w/3)*pP
 rw[Ap];congr 1
 have Aa:∀r s:ℕ,aR (λq:ℤ×ℤ=>ψ (r:ℤ) (s:ℤ) *UU (((A*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*q.1-(r:ℤ)*q.2:ℤ):ℂ)/(C:ℂ)) *
   ((q.1:ℂ)+(q.2:ℂ)*Pg)*UU (UZ (q.1:ℂ) (q.2:ℂ)*w/3)):=λr s=>by
  refine((vW r s).mul_left (ψ (r:ℤ) (s:ℤ)*UU (((A*UQ (r:ℤ) (s:ℤ):ℤ):ℂ)/(C:ℂ)))).congr λ⟨c,d⟩=>?_
  have pP:UU (((A*UQ (r:ℤ) (s:ℤ):ℤ):ℂ)/(C:ℂ)) *UU ((((s:ℝ)/(C:ℝ):ℝ):ℂ)*(c:ℂ) -
     (((r:ℝ)/(C:ℝ):ℝ):ℂ)*(d:ℂ)) =
    UU (((A*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ)/(C:ℂ)):=by
   rw[←Pd];congr 1;push_cast;field_simp;ring
  rw[show UZ (c:ℂ) (d:ℂ)/3*w=UZ (c:ℂ) (d:ℂ)*w/3 by ring]
  linear_combination ψ (r:ℤ) (s:ℤ)*((c:ℂ)+(d:ℂ)*Pg) *UU (UZ (c:ℂ) (d:ℂ)*w/3)*pP
 symm
 refine(tsum_congr λ⟨c,d⟩=>?_).trans
  ((Summable.tsum_finsetSum (λr _=>summable_sum λs _=>Aa r s)).trans
   (QT rfl λr _=>Summable.tsum_finsetSum (λs _=>Aa r s)))
 simp only[P5,Jx,w,D]
private def Fl (A:ℤ)(M:ℕ):ℂ :=∑x∈QS M,∑y∈QS M,UU (((A*UQ (x:ℤ) (y:ℤ):ℤ):ℂ)/(M:ℂ))
private def PG (n:ℤ):ℂ :=if n%3=1 then 1 else if n%3=2 then -1 else 0
private lemma DR (a b:ℤ):PG (a*b)=PG a*PG b:=by
 unfold PG;rw[XR];have CH:=Jc a (by norm_num:(3:ℤ)≠0)
 have TD:=Ju a (by norm_num:(0:ℤ)<3);have Mb:=Jc b (by norm_num:(3:ℤ)≠0)
 have CG:=Ju b (by norm_num:(0:ℤ)<3);have hac:a%3=0∨a%3=1∨a%3=2:=by omega
 have tO:b%3=0∨b%3=1∨b%3=2:=by omega
 rcases hac with ha | ha | ha<;>rcases tO with hb | hb | hb<;>rw[ha,hb]<;>norm_num
private lemma MK {m n:ℕ}(hm:0<m)(hn:0<n)(D6:KB m n)(A:ℤ) :
  Fl A (m*n)=Fl (A*(n:ℤ)) m*Fl (A*(m:ℤ)) n:=by
 unfold Fl;rw[Ux,←Zn]
 have k7:∀(a:Fin m) (b:Fin n),(((b.1*m+a.1*n:ℕ):ℤ)%(m*n:ℤ)).toNat<m*n:=λa b=>by
  have f9:(0:ℤ)<(m*n:ℤ):=by exact_mod_cast eM hm hn
  have h1:=Ju ((b.1*m+a.1*n:ℕ):ℤ) f9;have h2:=Jh (Jc ((b.1*m+a.1*n:ℕ):ℤ) f9.ne');omega
 let f1:ℕ×ℕ->ℕ:=λp=>(p.1*n+p.2*m)%(m*n)
 have Tt:∀z∈QS (m*n),∃! p:ℕ×ℕ,p∈QS m ×ˢ QS n∧f1 p=z:=by
  have N9:Set.InjOn f1 ((QS m ×ˢ QS n:Finset (ℕ×ℕ)):Set (ℕ×ℕ)):=by
   rintro⟨a1,b1⟩ h1 ⟨a2,b2⟩ h2 Dg;rw[Finset.mem_coe] at h1 h2;have TD:=QW.mp (Jm.mp h1).1
   have CG:=QW.mp (Jm.mp h1).2;have SZ:=QW.mp (Jm.mp h2).1;have RN:=QW.mp (Jm.mp h2).2
   have DB:((m*n:ℕ):ℤ) ∣ (((a1:ℤ)-(a2:ℤ))*(n:ℤ)+((b1:ℤ)-(b2:ℤ))*(m:ℤ)):=by
    have DO:((a1*n+b1*m:ℕ):ℤ)%((m*n:ℕ):ℤ) =((a2*n+b2*m:ℕ):ℤ)%((m*n:ℕ):ℤ):=by exact_mod_cast Dg
    have hme:((a1*n+b1*m:ℕ):ℤ)%((m*n:ℕ):ℤ) =((a2*n+b2*m:ℕ):ℤ)%((m*n:ℕ):ℤ):=by
     exact_mod_cast (Dg:(a1*n+b1*m)%(m*n)=(a2*n+b2*m)%(m*n))
    obtain⟨k,hk⟩:=KC (by rw[X2,hme,sub_self,YO] :
      (((a1*n+b1*m:ℕ):ℤ)-((a2*n+b2*m:ℕ):ℤ))%((m*n:ℕ):ℤ)=0)
    exact⟨k,by push_cast at hk ⊢;linarith⟩
   have yO:(m:ℤ)∣((a1:ℤ)-(a2:ℤ)):=by
    have ht:(m:ℤ)∣((a1:ℤ)-(a2:ℤ))*(n:ℤ)+((b1:ℤ)-(b2:ℤ))*(m:ℤ) :=eY ⟨(n:ℤ),by push_cast;ring⟩ DB
    have NW:(m:ℤ)∣((a1:ℤ)-(a2:ℤ))*(n:ℤ) :=(dvd_add_left (dvd_mul_left (m:ℤ) ((b1:ℤ)-(b2:ℤ)))).mp ht
    exact D6.isCoprime.dvd_of_dvd_mul_right NW
   have Lv:(n:ℤ)∣((b1:ℤ)-(b2:ℤ)):=by
    have ht:(n:ℤ)∣((b1:ℤ)-(b2:ℤ))*(m:ℤ)+((a1:ℤ)-(a2:ℤ))*(n:ℤ):=by
     rw[add_comm];exact eY ⟨(m:ℤ),by push_cast;ring⟩ DB
    have NW:(n:ℤ)∣((b1:ℤ)-(b2:ℤ))*(m:ℤ) :=(dvd_add_left (dvd_mul_left (n:ℤ) ((a1:ℤ)-(a2:ℤ)))).mp ht
    exact D6.symm.isCoprime.dvd_of_dvd_mul_right NW
   have bI:a1=a2:=by
    rcases yO with ⟨k,hk⟩
    have h1:(a1:ℤ)<(m:ℤ):=Yr.mpr TD;have h2:(a2:ℤ)<(m:ℤ):=Yr.mpr SZ
    have EJ:k=0:=by nlinarith [KM (α:=ℤ) a1,KM (α:=ℤ) a2]
    rw[EJ,mul_zero] at hk;exact_mod_cast sub_eq_zero.mp hk
   have hbe:b1=b2:=by
    rcases Lv with ⟨k,hk⟩
    have h1:(b1:ℤ)<(n:ℤ):=Yr.mpr CG;have h2:(b2:ℤ)<(n:ℤ):=Yr.mpr RN
    have EJ:k=0:=by nlinarith [KM (α:=ℤ) b1,KM (α:=ℤ) b2]
    rw[EJ,mul_zero] at hk;exact_mod_cast sub_eq_zero.mp hk
   exact Zy bI hbe
  have SQ:KE f1 (QS m ×ˢ QS n)=QS (m*n) :=Zs (λz hz=>by
     rcases JE.mp hz with ⟨p,_,rfl⟩
     exact QW.mpr (VC _ (eM hm hn)))
    (by rw[Finset.card_image_of_injOn N9,W8,ZL,ZL,ZL])
  intro z hz;rw[←SQ,JE] at hz;rcases hz with ⟨p,hp,rfl⟩
  exact⟨p,⟨hp,rfl⟩,λq ⟨hq,hqp⟩=>N9 hq hp hqp⟩
 have Tg:∀g:ℤ->ℂ,(∀a:ℤ,g (a+(m*n:ℤ))=g a)->(∑z∈QS (m*n),g (z:ℤ)) =
    ∑p∈QS m ×ˢ QS n,g ((p.1:ℤ)*(n:ℤ)+(p.2:ℤ)*(m:ℤ)):=by
  intro g hg;symm
  refine Kd (λp _=>f1 p) (λp _=>QW.mpr (VC _ (eM hm hn))) (λp1 h1 p2 h2 Dg=>(Tt (f1 p1)
    (QW.mpr (VC _ (eM hm hn)))).unique ⟨h1,rfl⟩ ⟨h2,Dg.symm⟩)
   (λz hz => let ⟨p,⟨hp,hpz⟩,_⟩:=Tt z hz;⟨p,hp,hpz⟩)
   (λ⟨a,b⟩ _=>?_)
  have Nh:∀(x:ℤ) (k:ℕ),g (x+(k:ℤ)*(m*n:ℤ))=g x:=λx k=>by
   induction k with
   | zero=>simp
   | succ k ih =>
     rw[show x+((k+1:ℕ):ℤ)*(m*n:ℤ) =(x+(k:ℤ)*(m*n:ℤ))+(m*n:ℤ) by push_cast;ring,hg,ih]
  have SU:((a:ℤ)*(n:ℤ)+(b:ℤ)*(m:ℤ)) =((f1 (a,b):ℕ):ℤ)+(((a*n+b*m)/(m*n):ℕ):ℤ)*(m*n:ℤ):=by
   have:=(VU (a*n+b*m) (m*n)).symm
   dsimp[f1];exact_mod_cast (show a*n+b*m =(a*n+b*m)%(m*n)+(a*n+b*m)/(m*n)*(m*n) by linarith)
  rw[SU,Nh]
 have Ca:(m*n:ℤ)≠0:=by exact_mod_cast (eM hm hn).ne'
 rw[Yc]
 rw[Tg (λx=>∑y∈QS (m*n),UU (((A*UQ x (y:ℤ):ℤ):ℂ)/((m*n:ℕ):ℂ))) λx=>QT rfl λy _=>by
  rw[show ((m*n:ℕ):ℂ)=((m:ℤ)*(n:ℤ):ℤ) by push_cast;rfl];refine Pa Ca ?_
  have:A*UQ (x+(m*n:ℤ)) (y:ℤ)-A*UQ x (y:ℤ) =(m*n:ℤ)*(A*(2*x+(m*n:ℤ)-(y:ℤ))):=by unfold UQ;ring
  rw[this,Yk]]
 refine(QT rfl λp _=>Tg (λy=>UU (((A*UQ ((p.1:ℤ)*(n:ℤ)+(p.2:ℤ)*(m:ℤ)) y:ℤ):ℂ)/((m*n:ℕ):ℂ))) λy=>by
  rw[show ((m*n:ℕ):ℂ)=((m:ℤ)*(n:ℤ):ℤ) by push_cast;rfl];refine Pa Ca ?_
  have:A*UQ ((p.1:ℤ)*(n:ℤ)+(p.2:ℤ)*(m:ℤ)) (y+(m*n:ℤ)) - A*UQ ((p.1:ℤ)*(n:ℤ)+(p.2:ℤ)*(m:ℤ)) y =
    (m*n:ℤ)*(A*(2*y+(m*n:ℤ)-((p.1:ℤ)*(n:ℤ)+(p.2:ℤ)*(m:ℤ)))):=by
   unfold UQ;ring
  rw[this,Yk]).trans (by
 simp_rw[Yc];rw[JX (s:=QS m)]
 calc (∑x2∈QS n,∑x1∈QS m,∑y1∈QS m,∑y2∈QS n,
       UU (((A*UQ ((x1:ℤ)*n+(x2:ℤ)*m) ((y1:ℤ)*n+(y2:ℤ)*m):ℤ):ℂ) /
         ((m*n:ℕ):ℂ)))
     = ∑x1∈QS m,∑x2∈QS n,∑y1∈QS m,∑y2∈QS n,
       (UU (((A*(n:ℤ)*UQ (x1:ℤ) (y1:ℤ):ℤ):ℂ)/(m:ℂ)) *
         UU (((A*(m:ℤ)*UQ (x2:ℤ) (y2:ℤ):ℤ):ℂ)/(n:ℂ))):=by
       rw[JX]
       refine QT rfl λx1 _=>QT rfl λx2 _ =>
         QT rfl λy1 _=>QT rfl λy2 _=>?_
       rw[←Pd]
       have AM:(m:ℂ)≠0:=Jp.mpr hm.ne'
       have CE:(n:ℂ)≠0:=Jp.mpr hn.ne'
       have Ml:(((A*UQ ((x1:ℤ)*n+(x2:ℤ)*m)
           ((y1:ℤ)*n+(y2:ℤ)*m):ℤ):ℂ)/((m*n:ℕ):ℂ)) =
           (((A*(n:ℤ)*UQ (x1:ℤ) (y1:ℤ):ℤ):ℂ)/(m:ℂ) +
             ((A*(m:ℤ)*UQ (x2:ℤ) (y2:ℤ):ℤ):ℂ)/(n:ℂ)) +
           ((A*(2*(x1:ℤ)*x2-(x1:ℤ)*y2-(x2:ℤ)*y1+2*(y1:ℤ)*y2):ℤ):ℂ):=by
         unfold UQ;push_cast;field_simp;ring
       rw[Ml,PK]
   _=∑x1∈QS m,∑y1∈QS m,∑x2∈QS n,∑y2∈QS n,
       (UU (((A*(n:ℤ)*UQ (x1:ℤ) (y1:ℤ):ℤ):ℂ)/(m:ℂ)) *
         UU (((A*(m:ℤ)*UQ (x2:ℤ) (y2:ℤ):ℤ):ℂ)/(n:ℂ))) :=
       QT rfl λx1 _=>JX
   _=_:=by
       refine QT rfl λx1 _=>?_
       simp_rw[←J6,←Jx])
private lemma My:∀(M:ℕ),0<M->KB M 3->∀(A:ℤ),aP A (M:ℤ)->Fl A M=PG (M:ℤ)*(M:ℂ):=by
 intro M;induction M using ZB with
 | h M ih =>
   intro hM Tx A M9;by_cases hM1:M=1
   · subst hM1;simp[Fl,UQ,Db,PG]
   obtain⟨q,hq,hqM⟩:=Zj hM1;let e:ℕ:=M.factorization q;have Rv:0<e:=Xa hq hM.ne' hqM;let K:ℕ:=M/q^e
   have T4:M=q^e*K:=(Y6 (Gd M q)).symm;have R5:KB (q^e) K:=(YR hq hM.ne').pow_left e
   by_cases hK1:K=1
   ·
    rw[hK1,mul_one] at T4;obtain⟨e',heqM,zY⟩:∃e':ℕ,M=q^e'∧0<e':=⟨e,T4,Rv⟩
    clear T4 hK1 R5 K Rv e
    rename' e'=>e,zY=>Rv
    subst heqM;have qQ:q≠3:=λh3=>(by norm_num:¬KB 3 3) (h3▸(Nat.coprime_pow_left_iff Rv q 3).mp Tx)
    have qU:(0:ℤ)<(q:ℤ):=VH.mpr hq.pos;by_cases jG:2≤e
    ·
     let m:ℕ:=q^(e-1);have gI:q^e=m*q:=by dsimp[m];rw[←pow_succ,show e-1+1=e by omega]
     have Dx:0<m:=Q0m hq.pos _
     have Rm:∀f:ℕ->ℂ,(∑x∈QS (q^e),f x) =∑x0∈QS m,∑x1∈QS q,f (x0+m*x1):=λf=>by
      rw[gI,←Zn];symm
      refine Kd (λp _=>p.1+m*p.2) (λ⟨a,b⟩ hp=>QW.mpr (by
        have:=QW.mp (Jm.mp hp).1
        have:=QW.mp (Jm.mp hp).2
        nlinarith))
       (λ⟨a1,b1⟩ h1 ⟨a2,b2⟩ h2 Dg=>by
        have:=QW.mp (Jm.mp h1).1
        have:=QW.mp (Jm.mp h2).1
        dsimp at Dg
        have hb:b1=b2:=by nlinarith
        exact Zy (by subst hb;omega) hb)
       (λz hz=>⟨(z%m,z/m),Jm.mpr ⟨QW.mpr (VC z Dx),QW.mpr (Wb (QW.mp hz))⟩,
        by dsimp;linarith [VU z m]⟩)
       (λ_ _=>rfl)
     have Tp:∀c:ℤ,(∑t∈QS q,UU (((c*(t:ℤ):ℤ):ℂ)/(q:ℂ))) =if (q:ℤ)∣c then(q:ℂ) else 0:=λc=>by
      split_ifs with hd
      · rcases hd with ⟨k,rfl⟩
        have he:∀t∈QS q,UU (((q*k*(t:ℤ):ℤ):ℂ)/(q:ℂ))=1:=λt _=>by
         have qT:(q:ℂ)≠0:=Jp.mpr hq.ne_zero
         rw[show ((q*k*(t:ℤ):ℤ):ℂ)/(q:ℂ)=((k*(t:ℤ):ℤ):ℂ) by
          push_cast;field_simp]
         exact Hj _
        rw[QT rfl he,JC,ZL,nsmul_one]
      · set ζ:ℂ:=UU ((c:ℂ)/(q:ℂ))
        have hζ1:ζ≠1:=λh1=>hd (by
         dsimp[ζ,UU] at h1;rw[Xs] at h1;rcases h1 with ⟨k,hk⟩
         have gL:(QX:ℂ)≠0:=V4.mpr XO;have hI:J7≠0:=Wq
         have hcq:(c:ℂ)=(q:ℂ)*(k:ℂ):=by
          have qT:(q:ℂ)≠0:=Jp.mpr hq.ne_zero;apply aW (aY (aY (by norm_num:(2:ℂ)≠0) gL) hI)
          calc 2*(QX:ℂ)*J7*(c:ℂ)
              = (2*(QX:ℂ)*J7*((c:ℂ)/(q:ℂ)))*(q:ℂ):=by field_simp
            _=2*(QX:ℂ)*J7*((q:ℂ)*(k:ℂ)):=by rw[hk];ring
         exact⟨k,by exact_mod_cast hcq⟩)
        have hζq:ζ^q=1:=by
         dsimp[ζ,UU];rw[←KQ]
         rw[show (q:ℂ)*(2*(QX:ℂ)*J7*((c:ℂ)/(q:ℂ))) =2*(QX:ℂ)*J7*(c:ℂ) by
          have:(q:ℂ)≠0:=Jp.mpr hq.ne_zero;field_simp]
         exact Hj c
        have Nu:∀t∈QS q,UU (((c*(t:ℤ):ℤ):ℂ)/(q:ℂ))=ζ^t :=λt _=>by
          dsimp[ζ,UU];rw[←KQ];congr 1;push_cast;ring
        rw[QT rfl Nu,geom_sum_eq hζ1,hζq,sub_self,zero_div]
     have Hr:Fl A (q^e)=(q:ℂ)^2*Fl A (q^(e-2)):=by
      unfold Fl;rw[Rm];simp_rw[Rm]
      have SP:∀x0 y0:ℕ,(∑x1∈QS q,∑y1∈QS q,UU (((A*UQ ((x0+m*x1:ℕ):ℤ) ((y0+m*y1:ℕ):ℤ):ℤ):ℂ) /
          ((q^e:ℕ):ℂ))) =
        if q∣x0∧q∣y0 then
         (q:ℂ)^2*UU (((A*UQ (x0:ℤ) (y0:ℤ):ℤ):ℂ)/((q^e:ℕ):ℂ))
        else 0:=λx0 y0=>by
       have gG:(q:ℤ)∣(m:ℤ):=⟨((q^(e-2):ℕ):ℤ),by
        exact_mod_cast (by dsimp[m];rw[show e-1=(e-2)+1 by omega,pow_succ']:m=q*q^(e-2))⟩
       rcases gG with ⟨m2,Cc⟩
       have NL:∀x1 y1:ℕ,UU (((A*UQ ((x0+m*x1:ℕ):ℤ) ((y0+m*y1:ℕ):ℤ):ℤ):ℂ) /((q^e:ℕ):ℂ)) =
         UU (((A*UQ (x0:ℤ) (y0:ℤ):ℤ):ℂ)/((q^e:ℕ):ℂ)) *
          UU (((A*(2*(x0:ℤ)-(y0:ℤ))*(x1:ℤ):ℤ):ℂ)/(q:ℂ)) *
          UU (((A*(2*(y0:ℤ)-(x0:ℤ))*(y1:ℤ):ℤ):ℂ)/(q:ℂ)) :=
        λx1 y1=>by
         rw[←Pd,←Pd,gI];have fH:(m:ℂ)≠0:=Jp.mpr Dx.ne';have qT:(q:ℂ)≠0:=Jp.mpr hq.ne_zero
         have Dg:(((A*UQ ((x0+m*x1:ℕ):ℤ) ((y0+m*y1:ℕ):ℤ):ℤ):ℂ)/((m*q:ℕ):ℂ)) =
           (((A*UQ (x0:ℤ) (y0:ℤ):ℤ):ℂ)/((m*q:ℕ):ℂ) +((A*(2*(x0:ℤ)-(y0:ℤ))*(x1:ℤ):ℤ):ℂ)/(q:ℂ) +
            ((A*(2*(y0:ℤ)-(x0:ℤ))*(y1:ℤ):ℤ):ℂ)/(q:ℂ)) +
           ((A*m2*((x1:ℤ)^2-(x1:ℤ)*(y1:ℤ)+(y1:ℤ)^2):ℤ):ℂ):=by
          unfold UQ;push_cast;have s6:(m:ℂ)=(q:ℂ)*(m2:ℂ):=by exact_mod_cast Cc
          field_simp;linear_combination A*(m:ℂ)*((x1:ℂ)^2-(x1:ℂ)*(y1:ℂ)+(y1:ℂ)^2)*s6
         rw[Dg,PK]
       simp_rw[NL,←J6];rw[Tp (A*(2*(y0:ℤ)-(x0:ℤ))),←Jx,←J6,Tp (A*(2*(x0:ℤ)-(y0:ℤ)))]
       have Ef:aP (q:ℤ) A:=by
        have:aP A (q:ℤ):=KV M9 ⟨(m:ℤ),by rw[gI];push_cast;ring⟩
        exact this.symm
       have Se:((q:ℤ)∣A*(2*(x0:ℤ)-(y0:ℤ)) ∧(q:ℤ)∣A*(2*(y0:ℤ)-(x0:ℤ)))↔(q∣x0∧q∣y0):=by
        constructor
        · rintro⟨h1,h2⟩
          have d1:=Ef.dvd_of_dvd_mul_left h1;have d2:=Ef.dvd_of_dvd_mul_left h2
          have cY:(q:ℤ)∣3*(x0:ℤ):=by
           simpa[show 2*(2*(x0:ℤ)-y0)+(2*(y0:ℤ)-x0)=3*x0 by ring]
            using dvd_add (dvd_mul_of_dvd_right d1 2) d2
          have cX:(q:ℤ)∣3*(y0:ℤ):=by
           simpa[show 2*(2*(y0:ℤ)-x0)+(2*(x0:ℤ)-y0)=3*y0 by ring]
            using dvd_add (dvd_mul_of_dvd_right d2 2) d1
          have dQ:aP (q:ℤ) 3:=ZE.mpr (hq.coprime_iff_not_dvd.mpr λhd =>
            qQ ((JF hq (by norm_num)).mp hd))
          exact⟨Ve.mp (dQ.dvd_of_dvd_mul_left cY),Ve.mp (dQ.dvd_of_dvd_mul_left cX)⟩
        · rintro⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
          exact⟨⟨A*(2*(a:ℤ)-b),by push_cast;ring⟩,⟨A*(2*(b:ℤ)-a),by push_cast;ring⟩⟩
       by_cases NA:q∣x0∧q∣y0
       · rcases Se.mpr NA with ⟨d1,d2⟩
         rw[if_pos NA,if_pos d1,if_pos d2];ring
       · rw[if_neg NA]
         by_cases d2:(q:ℤ)∣A*(2*(y0:ℤ)-(x0:ℤ))
         · have nd1:¬((q:ℤ)∣A*(2*(x0:ℤ)-(y0:ℤ))) :=λd1=>NA (Se.mp ⟨d1,d2⟩)
           rw[if_pos d2,if_neg nd1];ring
         · rw[if_neg d2,mul_zero]
      have A6:(∑x0∈QS m,∑x1∈QS q,∑y0∈QS m,∑y1∈QS q,
         UU (((A*UQ ((x0+m*x1:ℕ):ℤ) ((y0+m*y1:ℕ):ℤ):ℤ):ℂ) /((q^e:ℕ):ℂ))) =
        ∑x0∈QS m,∑y0∈QS m,if q∣x0∧q∣y0 then
          (q:ℂ)^2*UU (((A*UQ (x0:ℤ) (y0:ℤ):ℤ):ℂ)/((q^e:ℕ):ℂ))
         else 0 :=
       QT rfl λx0 _=>JX.trans (QT rfl λy0 _=>SP x0 y0)
      rw[A6];let m':ℕ:=q^(e-2)
      have L5:m=q*m':=by dsimp[m,m'];rw[show e-1=(e-2)+1 by omega,pow_succ']
      have lI:q^e=q^2*m':=by rw[gI,L5];ring
      have jF:∀g:ℕ->ℂ,(∑x0∈QS m,if q∣x0 then g x0 else 0) =∑u∈QS m',g (q*u):=λg=>by
       rw[←Yu];symm
       refine Kd (λu _=>q*u) (λu hu=>QY.mpr ⟨QW.mpr (by
         rw[L5];exact Nat.mul_lt_mul_of_pos_left (QW.mp hu) hq.pos),
         dvd_mul_right q u⟩)
        (λ_ _ _ _ h=>Xl hq.pos h)
        (λx hx=>by
         rcases (QY.mp hx).2 with ⟨u,rfl⟩
         have Mm:=QW.mp (QY.mp hx).1;rw[L5] at Mm
         exact⟨u,QW.mpr (Nat.lt_of_mul_lt_mul_left Mm),rfl⟩)
        (λ_ _=>rfl)
      have h2:(∑x0∈QS m,∑y0∈QS m,if q∣x0∧q∣y0 then
         (q:ℂ)^2*UU (((A*UQ (x0:ℤ) (y0:ℤ):ℤ):ℂ)/((q^e:ℕ):ℂ))
        else 0) =
        ∑u∈QS m',∑v∈QS m',(q:ℂ)^2*UU (((A*UQ ((q*u:ℕ):ℤ) ((q*v:ℕ):ℤ):ℤ):ℂ) /((q^e:ℕ):ℂ)):=by
       trans (∑x0∈QS m,if q∣x0 then
        ∑v∈QS m',(q:ℂ)^2 *UU (((A*UQ (x0:ℤ) ((q*v:ℕ):ℤ):ℤ):ℂ)/((q^e:ℕ):ℂ))
        else 0)
       · refine QT rfl λx0 _=>?_
         by_cases RF:q∣x0
         · simp only[RF,true_and,if_true];exact jF _
         · simp[RF]
       · exact jF _
      rw[h2,J6];refine QT rfl λu _=>?_
      rw[J6];refine QT rfl λv _=>?_
      congr 2;rw[lI];dsimp[m'];unfold UQ;push_cast
      have qT:(q:ℂ)≠0:=Jp.mpr hq.ne_zero;field_simp
     have Mm:q^(e-2)<q^e:=Nat.pow_lt_pow_right hq.one_lt (by omega)
     have yZ:aP A ((q^(e-2):ℕ):ℤ) :=KV M9 ⟨(q:ℤ)^2,by
       rw[show e=(e-2)+2 by omega,pow_add];push_cast;ring⟩
     have w0:KB (q^(e-2)) 3 :=Tx.coprime_dvd_left ⟨q^2,by rw[←pow_add,show e-2+2=e by omega]⟩
     rw[Hr,ih (q^(e-2)) Mm (Q0m hq.pos _) w0 A yZ];have zX:PG ((q:ℤ)^2)=1:=by
      rw[sq,DR]
      have:(q:ℤ)%3=1∨(q:ℤ)%3=2:=by
       have:¬(3∣q):=λhd=>qQ ((JF (by norm_num) hq).mp hd).symm
       omega
      unfold PG;rcases this with h | h<;>rw[h]<;>norm_num
     have qV:q^e=q^2*q^(e-2):=by rw[←pow_add,show 2+(e-2)=e by omega]
     conv_rhs=>rw[qV]
     push_cast;rw[DR,zX,one_mul];ring
    ·
     have RL:e=1:=by omega
     subst RL;rw[pow_one] at M9 ⊢
     have:Fact (KN q):=⟨hq⟩
     let QQ:ZMod q->ℂ:=λz=>UU (((A*(z.val:ℤ):ℤ):ℂ)/(q:ℂ))
     have hψq_0:QQ 0=1:=by simp[QQ,Db]
     have hψq_add:∀x y:ZMod q,QQ (x+y)=QQ x*QQ y:=λx y=>by
      dsimp[QQ];rw[←Pd]
      rw[show ((A*(x.val:ℤ):ℤ):ℂ)/(q:ℂ)+((A*(y.val:ℤ):ℤ):ℂ)/(q:ℂ) =
        ((A*((x.val:ℤ)+(y.val:ℤ)):ℤ):ℂ)/(q:ℂ) by push_cast;ring]
      refine Pa (Jp.mpr hq.ne_zero) ?_
      have DO:(((x+y).val:ℤ)-((x.val:ℤ)+(y.val:ℤ)))%(q:ℤ)=0:=by
       rw[ZMod.val_add];push_cast;rw[X2,YP,sub_self,YO]
      obtain⟨k,hk⟩:=KC DO
      rw[show A*((x+y).val:ℤ)-A*((x.val:ℤ)+(y.val:ℤ)) =(q:ℤ)*(A*k) by linear_combination A*hk,Yk]
     have hψq_sum:∑z:ZMod q,QQ z=0:=by
      have aB:QQ 1≠1:=λh1=>by
       dsimp[QQ,UU] at h1;rw[Xs] at h1;rcases h1 with ⟨k,hk⟩
       have hAq:(q:ℤ)∣A:=⟨k,ZF (by
        have gL:(QX:ℂ)≠0:=V4.mpr XO;have qT:(q:ℂ)≠0:=Jp.mpr hq.ne_zero
        apply aW (aY (aY (by norm_num:(2:ℂ)≠0) gL) Wq)
        have h1v:(((1:ZMod q).val:ℕ):ℤ)=1:=by have:Fact (1<q):=⟨hq.one_lt⟩;simp[ZMod.val_one]
        rw[h1v,mul_one] at hk
        calc 2*(QX:ℂ)*J7*((A:ℤ):ℂ)
            = (2*(QX:ℂ)*J7*((A:ℂ)/(q:ℂ)))*(q:ℂ):=by field_simp
          _=2*(QX:ℂ)*J7*(((q:ℤ)*k:ℤ):ℂ):=by
              rw[hk];push_cast;ring)⟩
       exact(KX.mp hq).not_isUnit (M9.symm.isUnit_of_dvd' dvd_rfl hAq)
      have pC:QQ 1*∑z:ZMod q,QQ z=∑z:ZMod q,QQ z:=by
       rw[J6];simp_rw[←hψq_add];exact K8 (1 + ·) (Equiv.addLeft 1).bijective _ _ λ_=>rfl
      exact(mul_eq_zero.mp (show (QQ 1-1)*∑z:ZMod q,QQ z=0 by
       linear_combination pC)).resolve_left (sub_ne_zero.mpr aB)
     have Sf:Fl A q=∑x:ZMod q,∑y:ZMod q,QQ (x^2-x*y+y^2):=by
      unfold Fl
      have zQ:∀g:ℕ->ℂ,(∑i∈QS q,g i)=∑x:ZMod q,g x.val :=λg=>by
        rw[←Vy]
        let eFq:Fin q≃ZMod q :=⟨λi=>(i.val:ZMod q),λx=>⟨x.val,x.val_lt⟩,λi=>Gl (Jr i.2),λx=>Je x⟩
        exact Z9 eFq (λi:Fin q=>g i.val) (λx:ZMod q=>g x.val) (λi=>by dsimp[eFq];rw[Jr i.2])
      rw[zQ];refine QT rfl λx _=>?_
      rw[zQ];refine QT rfl λy _=>?_
      dsimp[QQ,UQ];refine Pa (Jp.mpr hq.ne_zero) ?_
      have DO:((((x.val:ℤ)^2-(x.val:ℤ)*(y.val:ℤ)+(y.val:ℤ)^2) -
        (((x^2-x*y+y^2).val:ℕ):ℤ)):ℤ)%(q:ℤ)=0:=by
       refine JN ((J1 _ q).mp ?_)
       push_cast;simp
      obtain⟨k,hk⟩:=KC DO
      rw[show A*((x.val:ℤ)^2-x.val*y.val+y.val^2) -
       A*((x^2-x*y+y^2).val:ℤ)=(q:ℤ)*(A*k) by linear_combination A*hk,
       Yk]
     rw[Sf];have xJ:q%3=1∨q%3=2:=by
      have:¬(3∣q):=λhd =>
       qQ ((JF (by norm_num) hq).mp hd).symm
      omega
     rcases xJ with Ao | hq2
     ·
      obtain⟨g,hg⟩:=IsCyclic.exists_generator (α:=(ZMod q)ˣ)
      let w:ZMod q:=((g^((q-1)/3):(ZMod q)ˣ):ZMod q);have Te:w^3=1:=by
       change (((g^((q-1)/3))^3:(ZMod q)ˣ):ZMod q)=1
       rw[←pow_mul,show (q-1)/3*3=q-1 by omega,←VP q,pow_card_eq_one,Gp]
      have Nd:w≠1:=λh=>by
       have Nw:orderOf g=q-1:=by rw[orderOf_eq_card_of_forall_mem_zpowers hg,Vd,VP]
       have hd:=orderOf_dvd_of_pow_eq_one (V9 h);rw[Nw] at hd;have hq4:4≤q:=by have:=hq.two_le;omega
       have L6:=Zi (by omega:0<(q-1)/3) hd;omega
      have Lk:w^2+w+1=0:=(mul_eq_zero.mp (show (w-1)*(w^2+w+1)=0 by
       linear_combination Te)).resolve_left (sub_ne_zero.mpr Nd)
      have jI:w^2-w≠0:=sub_ne_zero.mpr λh=>Nd
       (aW (λh0:w=0=>Q0g (by rw[h0,zero_pow (by norm_num)] at Te;exact Te.symm))
        (by rw[sq] at h;simpa using h))
      have sL:(∑x:ZMod q,∑y:ZMod q,QQ (x^2-x*y+y^2)) =∑u:ZMod q,∑v:ZMod q,QQ (u*v):=by
       simp_rw[←Xr]
       refine K8 (λp:ZMod q×ZMod q =>
        (p.1+w*p.2,p.1+w^2*p.2))
        ⟨λ⟨x1,y1⟩ ⟨x2,y2⟩ h=>by
         have e1:x1+w*y1=x2+w*y2:=aT W5 h;have e2:x1+w^2*y1=x2+w^2*y2:=aT WF h
         have hy:y1=y2:=aW jI (by linear_combination e2-e1)
         exact Zy (by subst hy;linear_combination e1) hy,
        λ⟨u,v⟩=>⟨(u-w*((w^2-w)⁻¹*(v-u)),(w^2-w)⁻¹*(v-u)),by
         ext
         · dsimp;ring
         · dsimp;have hi:=mul_inv_cancel₀ jI
           linear_combination (v-u)*hi⟩⟩ _ _ λ⟨x,y⟩=>by
        dsimp;congr 1;linear_combination -x*y*Lk-y^2*Te
      rw[sL,←Jo _ _ (J5 (0:ZMod q))];simp only[zero_mul,hψq_0,JC,JW,Vj,nsmul_one]
      have Ti:(∑u∈J2.erase (0:ZMod q),∑v:ZMod q,QQ (u*v))=0 :=Vx λu hu =>
        (K8 (u * ·) (V5 u (Ja hu)).bijective _ _ λ_=>rfl).trans hψq_sum
      have Lu:PG (q:ℤ)=1:=by unfold PG;rw[show (q:ℤ)%3=1 by omega];norm_num
      rw[Ti,add_zero,Lu,one_mul]
     ·
      have Sb:∀t:ZMod q,t^2+t+1≠0:=λt ht=>by
       have rW:t^3=1:=by linear_combination (t-1)*ht
       have kW:t≠0:=λh=>Q0g (by rw[h,zero_pow (by norm_num)] at rW;exact rW.symm)
       have gF:t=1:=by
        have Ao:t^(q-1)=1:=Ks kW
        have:t^(3*((q-2)/3)+1)=1:=by rwa[show 3*((q-2)/3)+1=q-1 by omega]
        rwa[pow_add,pow_mul,rW,one_pow,one_mul,pow_one] at this
       rw[gF] at ht;have lV:¬(q∣3):=λhd=>qQ ((JF hq (by norm_num)).mp hd)
       exact((Jn 3 q).not.mpr lV) (by norm_num at ht ⊢;exact ht)
      have NK:∀x y:ZMod q,(x,y)≠(0,0)->x^2-x*y+y^2≠0 :=λx y NA hn=>by
        by_cases hy:y=0
        · subst hy;simp at hn;exact NA (Zy hn rfl)
        · exact Sb (-x*y⁻¹) (aX (aZ 2 hy) (by
           have hi:=mul_inv_cancel₀ hy
           calc ((-x*y⁻¹)^2+(-x*y⁻¹)+1)*y^2
               = (-x*(y*y⁻¹))^2+(-x*(y*y⁻¹))*y+y^2:=by ring
             _=(-x*1)^2+(-x*1)*y+y^2:=by rw[hi]
             _=x^2-x*y+y^2:=by ring
             _=0*y^2:=by rw[hn,zero_mul]))
      let fq:aN (ZMod q):=Ku^2+Ku+1;have Ls:fq.natDegree=2:=by dsimp[fq];compute_degree!
      have Ts:Irreducible fq:=by
       have f6:fq.Monic:=by rw[Polynomial.Monic,WV,Ls];dsimp[fq];simp[Gi,GC]
       refine⟨λhu=>by have:=Polynomial.natDegree_eq_zero_of_isUnit hu;omega,?_⟩
       intro p1 p2 hp
       by_contra xQ;rw[not_or] at xQ
       have SH:p1≠0:=λh=>by subst h;simp at hp;exact f6.ne_zero hp
       have C5:p2≠0:=λh=>by subst h;simp at hp;exact f6.ne_zero hp
       have SW:0<p1.natDegree:=JJ λh0=>xQ.1 (Gc.mpr ⟨p1.coeff 0,IsUnit.mk0 _ (λhc=>SH
         (by rw[KH h0,hc,map_zero])),
         (KH h0).symm⟩)
       have EK:0<p2.natDegree:=JJ λh0=>xQ.2 (Gc.mpr ⟨p2.coeff 0,IsUnit.mk0 _ (λhc=>C5
         (by rw[KH h0,hc,map_zero])),
         (KH h0).symm⟩)
       have Nf:=X0 SH C5;rw[←hp,Ls] at Nf;have tA:p1.natDegree=1:=by omega
       have m8:p1.coeff 1≠0:=by rw[←tA];exact Polynomial.leadingCoeff_ne_zero.mpr SH
       have RL:p1=Kv (p1.coeff 1)*Ku+Kv (p1.coeff 0):=by
        ext k;rcases k with _ | _ | k
        · simp
        · simp
        · simp[Polynomial.coeff_eq_zero_of_natDegree_lt (show p1.natDegree<k+2 by omega)]
       have hr:=aT (Uc (-p1.coeff 0*(p1.coeff 1)⁻¹)) hp;set r0:ZMod q := -p1.coeff 0*(p1.coeff 1)⁻¹
       have HS:Uc r0 p1=0:=by
        conv_lhs=>rw[RL]
        simp only[Gv,Gs,Polynomial.eval_C,GK];dsimp only[r0]
        rw[show p1.coeff 1*(-p1.coeff 0*(p1.coeff 1)⁻¹) =
         -p1.coeff 0*(p1.coeff 1*(p1.coeff 1)⁻¹) by ring,
         mul_inv_cancel₀ m8,mul_one,neg_add_cancel]
       rw[Gs,HS,zero_mul] at hr
       exact Sb r0 (by
        dsimp only[fq] at hr
        simpa only[Gv,Polynomial.eval_pow,GK,Polynomial.eval_one] using hr)
      have:Fact (Irreducible fq):=⟨Ts⟩
      let Cy:=AdjoinRoot fq;let wq:Cy:=Uo fq;have EY:wq^2+wq+1=0:=by simpa[fq,wq] using G3 fq
      let Hm:ZMod q×ZMod q->Cy:=λp=>Vi fq p.1+Vi fq p.2*wq
      have PS:YV Hm:=by
       let pb:=Gg Ts.ne_zero;have hdim:pb.dim=2:=by rw[AdjoinRoot.powerBasis_dim,Ls]
       refine⟨λ⟨a1,b1⟩ ⟨a2,b2⟩ h=>?_,λz=>?_⟩
       · dsimp[Hm] at h
         have j0:∀a b:ZMod q,Vi fq a+Vi fq b*wq =
           a•pb.basis ⟨0,by omega⟩+b•pb.basis ⟨1,by omega⟩:=λa b=>by
          simp[pb,Xe,WT,wq,UE]
         rw[j0,j0] at h;have h0:=aT (λv=>pb.basis.repr v ⟨0,by omega⟩) h
         have h1:=aT (λv=>pb.basis.repr v ⟨1,by omega⟩) h
         simp only[map_add,map_smul,Module.Basis.repr_self,smul_eq_mul,
          Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_apply,UD] at h0 h1
         norm_num at h0 h1
         exact Zy h0 h1
       · let r:=pb.basis.repr z
         refine⟨(r ⟨0,by omega⟩,r ⟨1,by omega⟩),?_⟩
         have hs:=pb.basis.sum_repr z
         have uM:(J2:Finset (Fin pb.dim)) ={⟨0,by omega⟩,⟨1,by omega⟩}:=by
          ext ⟨i,hi⟩;simp only[J5,K6,Kp,UD,true_iff];omega
         rw[uM,XC (by simp[UD])] at hs;simpa[Hm,r,pb,Xe,WT,wq,UE] using hs
      let _:Fintype Cy:=Fintype.ofBijective Hm PS
      have kB:Vb Cy=q^2:=by rw[←Fintype.card_of_bijective PS,VI,Vj,sq]
      have Lo:∀p1 p2:ZMod q×ZMod q,Hm p1*Hm p2 =
        Hm (p1.1*p2.1-p1.2*p2.2,p1.1*p2.2+p1.2*p2.1-p1.2*p2.2) :=
       λ⟨a,b⟩ ⟨c,d⟩=>by
        dsimp[Hm];simp only[map_sub,map_add,map_mul];linear_combination (Vi fq b*Vi fq d)*EY
      let Fv:ZMod q×ZMod q->ZMod q:=λp=>p.1^2-p.1*p.2+p.2^2
      have C8:∀p1 p2,Fv (Hm.invFun (Hm p1*Hm p2))=Fv p1*Fv p2 :=λp1 p2=>by
        rw[Lo,VT PS.1];dsimp[Fv];ring
      have SN:∀p:ZMod q×ZMod q,(Hm p)^(q+1)=Vi fq (Fv p):=λ⟨a,b⟩=>by
       have rG:wq^3=1:=by linear_combination (wq-1)*EY
       have uG:wq^q = -1-wq:=by
        have:wq^(3*((q-2)/3)+2)=wq^2:=by rw[pow_add,pow_mul,rG,one_pow,one_mul]
        rw[show 3*((q-2)/3)+2=q by omega] at this;rw[this];linear_combination EY
       have:CharP Cy q:=charP_of_injective_algebraMap (Vi fq).injective q
       rw[pow_succ,show Hm (a,b)=Vi fq a+Vi fq b*wq from rfl,
        add_pow_char,mul_pow,←map_pow,←map_pow,GA,GA,uG]
       dsimp[Fv];simp only[map_add,map_sub,map_mul,map_pow];linear_combination -(Vi fq b)^2*EY
      have zR:∀c:ZMod q,c≠0->(Jk (λp:ZMod q×ZMod q=>Fv p=c) (J2.erase (0,0))).card=q+1:=by
       have Rj:∀c:ZMod q,c≠0->∃p:ZMod q×ZMod q,p≠(0,0)∧Fv p=c:=λc hc=>by
        let Sz:Cyˣ →* (ZMod q)ˣ :={
          toFun:=λu =>
           let p:=Z8 Hm u.1
           have gM:p≠(0,0):=λh=>u.ne_zero (by
            have:=Kg PS.2 u.1
            dsimp[p] at h;rw[h] at this;simpa[Hm] using this.symm)
           ZJ (Fv p) (NK p.1 p.2 gM)
          map_one':=V9 (by
           have h1:Z8 Hm 1=(1,0) :=PS.1 (by rw[Kg PS.2];simp[Hm])
           simp[h1,Fv])
          map_mul':=λu v=>V9 (by
           dsimp
           have hu:=Kg PS.2 u.1;have hv:=Kg PS.2 v.1
           conv_lhs=>rw[←hu,←hv,Lo,VT PS.1]
           dsimp[Fv];ring)}
        have M7:KE Sz J2=J2:=by
         refine Zs (Wk _) ?_
         have AX:=VG Sz J2;have zD:∀w∈KE Sz J2,(Jk (λu:Cyˣ=>Sz u=w) J2).card≤q+1:=by
          intro w hw;let P:aN Cy:=Ku^(q+1)-Kv (Vi fq w.1)
          have kL:P≠0:=λh0=>by
           have:=aT (Polynomial.coeff · (q+1)) h0
           simp[P] at this
          have Dd:KE (YI:Cyˣ->Cy) (Jk (λu:Cyˣ=>Sz u=w) J2)⊆P.roots.toFinset:=by
           intro z hz;rcases JE.mp hz with ⟨u,hu,rfl⟩
           have xQ:(Sz u).1=w.1:=aT YI (QY.mp hu).2
           rw[Multiset.mem_toFinset,Polynomial.mem_roots kL,Polynomial.IsRoot.def]
           have hp:=Kg PS.2 u.1;have hf:=SN (Z8 Hm u.1)
           have lO:Fv (Z8 Hm u.1)=w.1:=xQ;rw[hp,lO] at hf;simp[P,hf]
          calc _=(KE (YI:Cyˣ->Cy) _).card :=
                (Zu _ Units.val_injective).symm
            _≤P.roots.toFinset.card:=ZW Dd
            _≤P.roots.card:=Multiset.toFinset_card_le _
            _≤P.natDegree:=Polynomial.card_roots' P
            _≤q+1:=by
                dsimp[P];exact(Polynomial.natDegree_sub_le _ _).trans
                  (max_le (by simp) (by simp))
         have L6:=(le_of_eq AX).trans (Yt zD);rw[JC,smul_eq_mul,JW,Wd,kB] at L6
         have NL:q^2-1=(q-1)*(q+1):=by
          zify [hq.one_lt.le,(show 1≤q^2 by nlinarith [hq.one_lt])];ring
         rw[NL] at L6;have dO:(J2:Finset (ZMod q)ˣ).card=q-1:=by rw[JW,VP]
         rw[dO];exact Nat.le_of_mul_le_mul_right L6 (by omega)
        have hm:ZJ c hc∈KE Sz J2:=by rw[M7];exact J5 _
        rcases JE.mp hm with ⟨u,_,hu⟩
        refine⟨Z8 Hm u.1,λh0=>u.ne_zero (by
         have:=Kg PS.2 u.1
         rw[h0] at this;simpa[Hm] using this.symm),aT YI hu⟩
       have MI:∀c:ZMod q,c≠0->(Jk (λp:ZMod q×ZMod q=>Fv p=c) (J2.erase (0,0))).card =
         (Jk (λp:ZMod q×ZMod q=>Fv p=1) (J2.erase (0,0))).card:=λc hc=>by
        obtain⟨p0,gM,pW⟩:=Rj c hc;have AM:Hm p0≠0:=λh=>gM (PS.1 (by simpa[Hm] using h))
        symm
        refine XD (λp _=>Z8 Hm (Hm p0*Hm p)) (λp hp=>by
          have hp':=QY.mp hp;have z6:Hm p≠0:=λh=>(Ja hp'.1) (PS.1 (by simpa[Hm] using h))
          refine QY.mpr ⟨Jf.mpr ⟨λh0 =>
           aY AM z6 (by
            have:=Kg PS.2 (Hm p0*Hm p)
            rw[h0] at this;simpa[Hm] using this.symm),J5 _⟩,?_⟩
          rw[Lo,VT PS.1]
          have:Fv (p0.1*p.1-p0.2*p.2,p0.1*p.2+p0.2*p.1-p0.2*p.2) =Fv p0*Fv p:=by dsimp[Fv];ring
          rw[this,pW,hp'.2,mul_one])
         (λp1 _ p2 _ Dg=>PS.1 (aW AM (by
          have h1:=Kg PS.2 (Hm p0*Hm p1);have h2:=Kg PS.2 (Hm p0*Hm p2)
          rw[←h1,←h2,Dg])))
         (λr hr=>by
          let p:=Z8 Hm ((Hm p0)⁻¹*Hm r);have xD:=QY.mp hr
          have hmr:Hm r≠0:=λh=>(Ja xD.1) (PS.1 (by simpa[Hm] using h))
          have Dc:Hm p0*Hm p=Hm r:=by dsimp[p];rw[Kg PS.2,←mul_assoc,mul_inv_cancel₀ AM,one_mul]
          refine⟨p,QY.mpr ⟨Jf.mpr ⟨λh0=>hmr (by
           rw[←Dc,h0];simp[Hm]),J5 _⟩,?_⟩,?_⟩
          · apply aW hc
            have:Fv p0*Fv p=Fv r:=by have hn:=C8 p0 p;rw[Dc,VT PS.1] at hn;exact hn.symm
            rw[show c*Fv p=Fv p0*Fv p by rw[pW],this,xD.2,mul_one]
          · exact(aT (Z8 Hm) Dc).trans (VT PS.1 r))
       have MQ:=VG Fv (J2.erase ((0,0):ZMod q×ZMod q))
       have zJ:KE Fv (J2.erase ((0,0):ZMod q×ZMod q)) =J2.erase 0:=by
        ext c;simp only[JE,Jf,J5,and_true];exact⟨λ⟨p,hp,hpc⟩=>hpc▸NK p.1 p.2 hp,Rj c⟩
       rw[zJ,QT rfl (λc hc=>MI c (Ja hc)),JC,smul_eq_mul,Ka (J5 _),Ka (J5 _),JW,VI,JW,Vj] at MQ
       have aC:(Jk (λp:ZMod q×ZMod q=>Fv p=1) (J2.erase (0,0))).card=q+1:=by
        have NL:q*q-1=(q-1)*(q+1):=by zify [hq.one_lt.le,(show 1≤q*q by nlinarith [hq.one_lt])];ring
        rw[NL] at MQ;exact Xl (Nat.sub_pos_of_lt hq.one_lt) MQ.symm
       exact λc hc=>(MI c hc).trans aC
      rw[←Xr,←Jo _ _ (J5 ((0,0):ZMod q×ZMod q))]
      simp only[zero_pow (by norm_num:2≠0),mul_zero,sub_zero,add_zero,hψq_0]
      have sS:=(KW (s:=J2.erase ((0,0):ZMod q×ZMod q)) (t:=J2.erase (0:ZMod q))
       (g:=Fv) (λp hp=>Jf.mpr ⟨NK p.1 p.2 (Ja hp),J5 _⟩)
       (λp:ZMod q×ZMod q=>QQ (Fv p))).symm
      change 1+∑p∈J2.erase (0,0),QQ (Fv p)=_
      rw[sS,QT rfl (λc hc=>by
       rw[QT rfl (λp hp=>aT QQ (QY.mp hp).2),JC,zR c (Ja hc),nsmul_eq_mul]),
       ←J6]
      have qF:∑c∈J2.erase (0:ZMod q),QQ c = -1:=by
       have:=Jo J2 QQ (J5 0)
       rw[hψq_0,hψq_sum] at this;linear_combination this
      have Lu:PG (q:ℤ) = -1:=by unfold PG;rw[show (q:ℤ)%3=2 by omega];norm_num
      rw[qF,Lu];push_cast;ring
   ·
    have Mw:0<K:=JJ λh0=>by
     rw[h0,mul_zero] at T4;omega
    have bW:K<M:=by rw[T4];exact lt_mul_of_one_lt_left Mw (one_lt_pow' hq.one_lt Rv.ne')
    have xF:q^e<M:=by rw[T4];exact lt_mul_of_one_lt_right (Q0m hq.pos e) (by omega)
    rw[T4,MK (Q0m hq.pos e) Mw R5 A,ih (q^e) xF (Q0m hq.pos e) (Tx.coprime_dvd_left ⟨K,T4⟩) _
      (IsCoprime.mul_left (KV M9 ⟨(K:ℤ),by rw[T4];push_cast;rfl⟩) (Nat.Coprime.isCoprime R5.symm)),
     ih K bW Mw (Tx.coprime_dvd_left ⟨q^e,by rw[T4,mul_comm]⟩) _ ((KV M9
       ⟨((q^e:ℕ):ℤ),by rw[T4];push_cast;ring⟩).mul_left
       (Nat.Coprime.isCoprime R5))]
    push_cast;rw[DR];ring
private lemma LC (k:ℕ)(hk:1≤k)(A:ℤ)(D6:aP A 3) : Fl A (3^k)=(1+2*Pg)*((3^k:ℕ):ℂ)*PG A:=by
 induction k with
 | zero=>omega
 | succ n ih =>
   rcases Q00 n 0 with rfl | hn
   ·
    have wP:A%3=1∨A%3=2:=by
     have hnd:¬((3:ℤ)∣A):=λhd =>
      (KX.mp (by norm_num:KN 3)).not_isUnit (D6.isUnit_of_dvd' hd dvd_rfl)
     omega
    have RL:UU ((1:ℂ)/3)=Pg:=by
     unfold UU Pg;rw[show 2*(QX:ℂ)*J7*(1/3) =(((2*QX/3:ℝ):ℂ)*J7) by push_cast;ring,Xd];apply Yd
     · change (WK _+WJ _*J7).re = -(1/2)
       rw[G2,JT,XG,YC,Ym,Yn,show (2*QX/3:ℝ)=QX-QX/3 by ring,G7,XT];norm_num
     · change (WK _+WJ _*J7).im=JZ 3/2
       rw[YY,Jt,XH,YB,Ym,Yn,show (2*QX/3:ℝ)=QX-QX/3 by ring,G6,XS];ring
    have jG:UU ((2:ℂ)/3) = -1-Pg:=by
     rw[show (2:ℂ)/3=1/3+1/3 by ring,Pd,RL,←sq];linear_combination FP
    have lF:∀m:ℤ,UU ((m:ℂ)/3) =if m%3=0 then 1 else if m%3=1 then Pg else -1-Pg:=λm=>by
     rw[show (3:ℂ)=((3:ℤ):ℂ) by norm_num,Pa (by norm_num:(3:ℤ)≠0) (b:=m%3)
       (by rw[X2,YP,sub_self,YO])]
     have h0:=Jc m (by norm_num:(3:ℤ)≠0);have h1:=Ju m (by norm_num:(0:ℤ)<3)
     have hc:m%3=0∨m%3=1∨m%3=2:=by omega
     rcases hc with h | h | h<;>rw[h]
     · simp[Db]
     · simpa using RL
     · simpa using jG
    unfold Fl;rw[pow_one]
    have pH:∀k:ℤ,UU (((A*k:ℤ):ℂ)/((3:ℕ):ℂ)) =if ((A%3)*(k%3))%3=0 then 1
      else if ((A%3)*(k%3))%3=1 then Pg else -1-Pg:=λk=>by
     rw[ZV,lF,XR]
    simp only[Kk,YF,zero_add,UQ,pH];unfold PG;rcases wP with h | h<;>rw[h]<;>norm_num<;>ring
   ·
    let m:ℕ:=3^n;have Dx:0<m:=Q0m (by norm_num) n
    have h3m:(3:ℤ)∣(m:ℤ):=⟨((3^(n-1):ℕ):ℤ),by
     dsimp[m];rw[show n=(n-1)+1 by omega,pow_succ'];push_cast;rfl⟩
    rcases h3m with ⟨m1,RK⟩
    have Ml:∀f:ℕ->ℂ,(∑x∈QS (3^(n+1)),f x) =∑x0∈QS m,∑x1∈QS 3,f (x0+m*x1):=λf=>by
     rw[show 3^(n+1)=m*3 from pow_succ 3 n,←Zn];symm
     refine Kd (λp _=>p.1+m*p.2) (λ⟨a,b⟩ hp=>QW.mpr (by
       have:=QW.mp (Jm.mp hp).1
       have:=QW.mp (Jm.mp hp).2;nlinarith))
      (λ⟨a1,b1⟩ h1 ⟨a2,b2⟩ h2 Dg=>by
       have:=QW.mp (Jm.mp h1).1
       have:=QW.mp (Jm.mp h2).1
       dsimp at Dg;have hb:b1=b2:=by nlinarith
       exact Zy (by subst hb;omega) hb)
      (λz hz=>⟨(z%m,z/m),Jm.mpr ⟨QW.mpr (VC z Dx),QW.mpr (Wb (QW.mp hz))⟩,
       by dsimp;linarith [VU z m]⟩)
      (λ_ _=>rfl)
    have fZ:∀c:ℤ,(∑t∈QS 3,UU (((c*(t:ℤ):ℤ):ℂ)/3)) =if (3:ℤ)∣c then 3 else 0:=λc=>by
     have RL:UU ((1:ℂ)/3)=Pg:=by
      unfold UU Pg;rw[show 2*(QX:ℂ)*J7*(1/3) =(((2*QX/3:ℝ):ℂ)*J7) by push_cast;ring,Xd];apply Yd
      · change (WK _+WJ _*J7).re = -(1/2)
        rw[G2,JT,XG,YC,Ym,Yn,show (2*QX/3:ℝ)=QX-QX/3 by ring,G7,XT];norm_num
      · change (WK _+WJ _*J7).im=JZ 3/2
        rw[YY,Jt,XH,YB,Ym,Yn,show (2*QX/3:ℝ)=QX-QX/3 by ring,G6,XS];ring
     have pI:∀k:ℤ,UU ((k:ℂ)/3) =if k%3=0 then 1 else if k%3=1 then Pg else -1-Pg:=λk=>by
      rw[show (3:ℂ)=((3:ℤ):ℂ) by norm_num,Pa (by norm_num:(3:ℤ)≠0) (b:=k%3)
        (by rw[X2,YP,sub_self,YO])]
      have:k%3=0∨k%3=1∨k%3=2:=by omega
      rcases this with h | h | h<;>rw[h]
      · simp[Db]
      · simpa using RL
      · rw[ZD,ZD,show (2:ℂ)/3=1/3+1/3 by ring,Pd,RL,←sq];norm_num
        linear_combination FP
     have xB:∀k:ℕ,UU (((c*(k:ℤ):ℤ):ℂ)/3) =if ((c%3)*((k:ℤ)%3))%3=0 then 1
       else if ((c%3)*((k:ℤ)%3))%3=1 then Pg else -1-Pg:=λk=>by
      rw[pI,XR]
     simp only[Kk,YF,zero_add,xB];have TV:c%3=0∨c%3=1∨c%3=2:=by omega
     rcases TV with h | h | h
     · rw[if_pos (KC h)];simp only[h];norm_num
     · rw[if_neg (show ¬((3:ℤ)∣c) from λhd=>by have:=JN hd;omega)]
       simp only[h];norm_num
     · rw[if_neg (show ¬((3:ℤ)∣c) from λhd=>by have:=JN hd;omega)]
       simp only[h];norm_num;ring
    have Hr:Fl A (3^(n+1))=3*Fl A m:=by
     unfold Fl;rw[Ml];simp_rw[Ml]
     have NL:∀x0 y0 x1 y1:ℕ,UU (((A*UQ ((x0+m*x1:ℕ):ℤ) ((y0+m*y1:ℕ):ℤ):ℤ):ℂ) /((3^(n+1):ℕ):ℂ)) =
       UU (((A*UQ (x0:ℤ) (y0:ℤ):ℤ):ℂ)/((3^(n+1):ℕ):ℂ)) *UU (((A*(2*(x0:ℤ)-y0)*(x1:ℤ):ℤ):ℂ)/3) *
        UU (((A*(2*(y0:ℤ)-x0)*(y1:ℤ):ℤ):ℂ)/3):=λx0 y0 x1 y1=>by
      rw[←Pd,←Pd,show 3^(n+1)=m*3 from pow_succ 3 n];have fH:(m:ℂ)≠0:=Jp.mpr Dx.ne'
      have s7:(m:ℂ)=3*(m1:ℂ):=by exact_mod_cast RK
      have Dg:(((A*UQ ((x0+m*x1:ℕ):ℤ) ((y0+m*y1:ℕ):ℤ):ℤ):ℂ) /((m*3:ℕ):ℂ)) =
        (((A*UQ (x0:ℤ) (y0:ℤ):ℤ):ℂ)/((m*3:ℕ):ℂ) +((A*(2*(x0:ℤ)-y0)*(x1:ℤ):ℤ):ℂ)/3 +
         ((A*(2*(y0:ℤ)-x0)*(y1:ℤ):ℤ):ℂ)/3) +
        ((A*m1*((x1:ℤ)^2-x1*y1+y1^2):ℤ):ℂ):=by
       unfold UQ;push_cast;field_simp;linear_combination A*(m:ℂ)*((x1:ℂ)^2-x1*y1+y1^2)*s7
      rw[Dg,PK]
     trans (∑x0∈QS m,∑y0∈QS m,if ((x0:ℤ)+(y0:ℤ))%3=0 then
       9*UU (((A*UQ (x0:ℤ) (y0:ℤ):ℤ):ℂ)/((m*3:ℕ):ℂ))
      else 0)
     · refine QT rfl λx0 _=>JX.trans (QT rfl λy0 _=>?_)
       simp_rw[NL,←J6,fZ,←Jx,←J6,fZ]
       have h1:(3:ℤ)∣A*(2*(x0:ℤ)-y0)↔((x0:ℤ)+y0)%3=0 :=
        ⟨λhd=>by have:=D6.symm.dvd_of_dvd_mul_left hd;omega,
        λAM=>⟨A*((x0:ℤ)-((x0:ℤ)+y0)/3),by
         have hd:=Js ((x0:ℤ)+y0) 3;rw[AM,add_zero] at hd
         linear_combination A*hd⟩⟩
       have h2:(3:ℤ)∣A*(2*(y0:ℤ)-x0)↔((x0:ℤ)+y0)%3=0 :=
        ⟨λhd=>by have:=D6.symm.dvd_of_dvd_mul_left hd;omega,
        λAM=>⟨A*((y0:ℤ)-((x0:ℤ)+y0)/3),by
         have hd:=Js ((x0:ℤ)+y0) 3;rw[AM,add_zero] at hd
         linear_combination A*hd⟩⟩
       rw[show 3^(n+1)=m*3 from pow_succ 3 n];by_cases h0:((x0:ℤ)+y0)%3=0
       · rw[if_pos h0,if_pos (h1.mpr h0),if_pos (h2.mpr h0)];ring
       · rw[if_neg h0,if_neg (mt h2.mp h0),mul_zero]
     ·
      let mapUV:ℕ×ℕ->ℕ×ℕ:=λp =>
       ((((p.1:ℤ)-2*(p.2:ℤ))%(m:ℤ)).toNat,
       ((2*(p.1:ℤ)-(p.2:ℤ))%(m:ℤ)).toNat)
      let Tset:=Jk (λp:ℕ×ℕ=>((p.1:ℤ)+(p.2:ℤ))%3=0) (QS m ×ˢ QS m);have LL:(0:ℤ)<(m:ℤ):=VH.mpr Dx
      have Sd:(m:ℤ)=3*m1:=RK
      have fD:∀p∈QS m ×ˢ QS m,mapUV p∈Tset:=λ⟨u,v⟩ _=>by
       have RF:=Jh (Jc ((u:ℤ)-2*v) LL.ne');have LU:=Ju ((u:ℤ)-2*v) LL
       have MV:=Jh (Jc (2*(u:ℤ)-v) LL.ne');have CS:=Ju (2*(u:ℤ)-v) LL
       refine QY.mpr ⟨Jm.mpr ⟨QW.mpr (by dsimp[mapUV];omega),QW.mpr (by dsimp[mapUV];omega)⟩,?_⟩
       dsimp[mapUV];set r1:ℤ:=((u:ℤ)-2*v)%(m:ℤ);set r2:ℤ:=(2*(u:ℤ)-v)%(m:ℤ)
       have h1n:(r1.toNat:ℤ)=r1:=Jh (Jc _ LL.ne');have h2n:(r2.toNat:ℤ)=r2:=Jh (Jc _ LL.ne')
       have h3d:(3:ℤ)∣r1+r2 :=⟨(u:ℤ)-v-m1*(((u:ℤ)-2*v)/(m:ℤ)+(2*(u:ℤ)-v)/(m:ℤ)),by
         have d1:=Js ((u:ℤ)-2*v) (m:ℤ);have d2:=Js (2*(u:ℤ)-v) (m:ℤ);dsimp only[r1,r2]
         linear_combination d1+d2-(((u:ℤ)-2*v)/(m:ℤ) +(2*(u:ℤ)-v)/(m:ℤ))*Sd⟩
       change ((r1.toNat:ℤ)+(r2.toNat:ℤ))%3=0;rw[h1n,h2n];exact JN h3d
      have dA:∀q∈Tset,(Jk (λp=>mapUV p=q) (QS m ×ˢ QS m)).card=3 :=λ⟨x,y⟩ hq=>by
        have hqx:=QW.mp (Jm.mp (QY.mp hq).1).1;have hqy:=QW.mp (Jm.mp (QY.mp hq).1).2
        have qQ:((x:ℤ)+(y:ℤ))%3=0:=(QY.mp hq).2;let u0:ℤ:=(2*(y:ℤ)-(x:ℤ))/3
        let v0:ℤ:=((y:ℤ)-2*(x:ℤ))/3;have MH:3*u0=2*(y:ℤ)-x:=by dsimp[u0];omega
        have Rg:3*v0=(y:ℤ)-2*x:=by dsimp[v0];omega
        let mkSol:Fin 3->ℕ×ℕ:=λj =>
         (((u0+(j.1:ℤ)*m1)%(m:ℤ)).toNat,
         ((v0+(j.1:ℤ)*2*m1)%(m:ℤ)).toNat)
        have zA:0<m1:=by omega
        have ST:Jk (λp=>mapUV p=(x,y)) (QS m ×ˢ QS m)=KE mkSol J2:=by
         ext ⟨u,v⟩;simp only[QY,Jm,QW,JE,J5,true_and];constructor
         · rintro⟨⟨hu,hv⟩,LK⟩
           have e1:(((u:ℤ)-2*v)%(m:ℤ)).toNat=x:=aT W5 LK
           have e2:((2*(u:ℤ)-v)%(m:ℤ)).toNat=y:=aT WF LK;have c1:((u:ℤ)-2*v-x)%(m:ℤ)=0:=by
            have:=Jh (Jc ((u:ℤ)-2*v) LL.ne')
            have:((u:ℤ)-2*v)%(m:ℤ)=(x:ℤ):=by omega
            have NA:(x:ℤ)<(m:ℤ)∧(y:ℤ)<(m:ℤ) :=⟨Yr.mpr hqx,Yr.mpr hqy⟩
            rw[X2,this,Va (KM _) NA.1,sub_self,YO]
           have c2:(2*(u:ℤ)-v-y)%(m:ℤ)=0:=by
            have:=Jh (Jc (2*(u:ℤ)-v) LL.ne')
            have:(2*(u:ℤ)-v)%(m:ℤ)=(y:ℤ):=by omega
            have NA:(x:ℤ)<(m:ℤ)∧(y:ℤ)<(m:ℤ) :=⟨Yr.mpr hqx,Yr.mpr hqy⟩
            rw[X2,this,Va (KM _) NA.2,sub_self,YO]
           obtain⟨k1,gR⟩:=KC c1;obtain⟨k2,fP⟩:=KC c2
           have hdu:(u:ℤ)-u0=m1*(2*k2-k1):=by
            apply aW (by norm_num:(3:ℤ)≠0)
            linear_combination 2*fP-gR+(2*k2-k1)*Sd-MH
           let jn:ℕ:=((2*k2-k1)%3).toNat;have hjn:jn<3:=by
            have h1:=Jh (Jc (2*k2-k1) (by norm_num:(3:ℤ)≠0))
            have h2:=Ju (2*k2-k1) (by norm_num:(0:ℤ)<3);dsimp[jn];omega
           refine⟨⟨jn,hjn⟩,Zy ?_ ?_⟩
           · dsimp[mkSol]
             have sC:(jn:ℤ)=(2*k2-k1)%3 :=Jh (Jc _ (by norm_num))
             have DO:(u0+(jn:ℤ)*m1)%(m:ℤ)=(u:ℤ):=by
              have:(u0+(jn:ℤ)*m1)-(u:ℤ) = -((2*k2-k1)/3)*(m:ℤ):=by
               have jJ:=Js (2*k2-k1) 3;rw[sC];linear_combination -hdu+m1*jJ +((2*k2-k1)/3)*Sd
              rw[show u0+(jn:ℤ)*m1=(u:ℤ)+(-((2*k2-k1)/3))*(m:ℤ) by linarith,ZO,
               Va (by omega) (by omega)]
             rw[DO];exact Zf u
           · dsimp[mkSol]
             have sC:(jn:ℤ)=(2*k2-k1)%3 :=Jh (Jc _ (by norm_num));have hdv:(v:ℤ)-v0=m1*(k2-2*k1):=by
              apply aW (by norm_num:(3:ℤ)≠0)
              linear_combination fP-2*gR+(k2-2*k1)*Sd-Rg
             have DO:(v0+(jn:ℤ)*2*m1)%(m:ℤ)=(v:ℤ):=by
              obtain⟨q3,lJ⟩:(3:ℤ)∣(2*(jn:ℤ)+(2*k1-k2)) :=⟨k2-2*((2*k2-k1)/3),by
                have:=Js (2*k2-k1) 3
                linear_combination 2*this+2*sC⟩
              have he:v0+(jn:ℤ)*2*m1=(v:ℤ)+q3*(m:ℤ):=by
               have rL:3*(v0-(v:ℤ))=(2*k1-k2)*(m:ℤ):=by linear_combination Rg+2*gR-fP
               apply aW (by norm_num:(3:ℤ)≠0)
               linear_combination rL+(m:ℤ)*lJ-2*(jn:ℤ)*Sd
              rw[he,ZO,Va (by omega) (by omega)]
             rw[DO];exact Zf v
         · rintro⟨j,hj⟩
           have hju:u=(mkSol j).1:=(aT W5 hj).symm;have hjv:v=(mkSol j).2:=(aT WF hj).symm
           subst hju hjv;have CH:=Jh (Jc (u0+(j.1:ℤ)*m1) LL.ne')
           have TD:=Ju (u0+(j.1:ℤ)*m1) LL;have Mb:=Jh (Jc (v0+(j.1:ℤ)*2*m1) LL.ne')
           have CG:=Ju (v0+(j.1:ℤ)*2*m1) LL
           refine⟨⟨by dsimp[mkSol];omega,by dsimp[mkSol];omega⟩,Zy ?_ ?_⟩
           · dsimp[mapUV,mkSol]
             have d1:=Js (u0+(j.1:ℤ)*m1) (m:ℤ);have d2:=Js (v0+(j.1:ℤ)*2*m1) (m:ℤ)
             have he:(((u0+(j.1:ℤ)*m1)%m).toNat:ℤ) - 2*(((v0+(j.1:ℤ)*2*m1)%m).toNat:ℤ) =
               (x:ℤ)+(-(j.1:ℤ)-(u0+(j.1:ℤ)*m1)/m +2*((v0+(j.1:ℤ)*2*m1)/m))*(m:ℤ):=by
              rw[CH,Mb];apply aW (by norm_num:(3:ℤ)≠0)
              linear_combination 3*d1-6*d2+MH-2*Rg+3*(j.1:ℤ)*Sd
             rw[he,ZO,Va (by omega) (by omega),Zf]
           · dsimp[mapUV,mkSol]
             have d1:=Js (u0+(j.1:ℤ)*m1) (m:ℤ);have d2:=Js (v0+(j.1:ℤ)*2*m1) (m:ℤ)
             have he:2*(((u0+(j.1:ℤ)*m1)%m).toNat:ℤ) - (((v0+(j.1:ℤ)*2*m1)%m).toNat:ℤ) =
               (y:ℤ)+(-2*((u0+(j.1:ℤ)*m1)/m) +(v0+(j.1:ℤ)*2*m1)/m)*(m:ℤ):=by
              rw[CH,Mb];apply aW (by norm_num:(3:ℤ)≠0);linear_combination 6*d1-3*d2+2*MH-Rg
             rw[he,ZO,Va (by omega) (by omega),Zf]
        rw[ST,Zu _ λj1 j2 hj=>by
         have h1:=aT W5 hj;dsimp[mkSol] at h1;have a1:=Jh (Jc (u0+(j1.1:ℤ)*m1) LL.ne')
         have a2:=Jh (Jc (u0+(j2.1:ℤ)*m1) LL.ne');have d1:=Js (u0+(j1.1:ℤ)*m1) (m:ℤ)
         have d2:=Js (u0+(j2.1:ℤ)*m1) (m:ℤ)
         have hd:((j1.1:ℤ)-(j2.1:ℤ)) =3*((u0+(j1.1:ℤ)*m1)/m-(u0+(j2.1:ℤ)*m1)/m):=by
          apply aW zA.ne'
          have s2:(u0+(j1.1:ℤ)*m1)%(m:ℤ) =(u0+(j2.1:ℤ)*m1)%(m:ℤ):=by
           have h1:=aT (λp=>(p.1:ℤ)) hj;dsimp[mkSol] at h1
           rwa[Jh (Jc _ LL.ne'),Jh (Jc _ LL.ne')] at h1
          rw[s2] at d1;linear_combination d2-d1+((u0+(j1.1:ℤ)*m1)/(m:ℤ) - (u0+(j2.1:ℤ)*m1)/(m:ℤ))*Sd
         exact Gl (by have:=j1.2;have:=j2.2;omega),
         JW,Zm]
      have xH:∀p∈QS m ×ˢ QS m,UU (((A*UQ ((mapUV p).1:ℤ) ((mapUV p).2:ℤ):ℤ):ℂ)/((m*3:ℕ):ℂ)) =
        UU (((A*UQ (p.1:ℤ) (p.2:ℤ):ℤ):ℂ)/(m:ℂ)):=λ⟨u,v⟩ _=>by
       dsimp[mapUV];have RF:=Jh (Jc ((u:ℤ)-2*v) LL.ne')
       have MV:=Jh (Jc (2*(u:ℤ)-v) LL.ne');have d1:=Js ((u:ℤ)-2*v) (m:ℤ)
       have d2:=Js (2*(u:ℤ)-v) (m:ℤ);set k1:=((u:ℤ)-2*v)/(m:ℤ);set k2:=(2*(u:ℤ)-v)/(m:ℤ)
       set rx:=(((u:ℤ)-2*v)%(m:ℤ)).toNat;set ry:=((2*(u:ℤ)-v)%(m:ℤ)).toNat
       have hrx:(rx:ℤ)=((u:ℤ)-2*v)-(m:ℤ)*k1:=by linarith
       have hry:(ry:ℤ)=(2*(u:ℤ)-v)-(m:ℤ)*k2:=by linarith
       have qQ:UQ (rx:ℤ) (ry:ℤ)=3*UQ (u:ℤ) (v:ℤ) +(3*(m:ℤ))*((v:ℤ)*k1-(u:ℤ)*k2 +
          m1*(k1^2-k1*k2+k2^2)):=by
        rw[hrx,hry];unfold UQ;linear_combination (m:ℤ)*(k1^2-k1*k2+k2^2)*Sd
       have h1:UU (((A*UQ (rx:ℤ) (ry:ℤ):ℤ):ℂ)/((m*3:ℕ):ℂ)) =
         UU (((A*(3*UQ (u:ℤ) (v:ℤ)):ℤ):ℂ)/((m*3:ℕ):ℂ)):=by
        rw[show ((m*3:ℕ):ℂ)=(((m*3:ℕ):ℤ):ℂ) by push_cast;rfl]
        refine Pa (by exact_mod_cast (show m*3≠0 by omega)) ?_
        push_cast;rw[qQ]
        have:A*(3*UQ (u:ℤ) (v:ℤ)+3*(m:ℤ) *((v:ℤ)*k1-u*k2+m1*(k1^2-k1*k2+k2^2))) -
          A*(3*UQ (u:ℤ) (v:ℤ)) =
          ((m:ℤ)*3)*(A*((v:ℤ)*k1-u*k2 +m1*(k1^2-k1*k2+k2^2))):=by ring
        rw[this,Yk]
       rw[h1];congr 1;push_cast;have fH:(m:ℂ)≠0:=Jp.mpr Dx.ne';field_simp
      rw[←Zn,←Yu]
      have sS:=(KW fD (λp:ℕ×ℕ =>
       3*UU (((A*UQ ((mapUV p).1:ℤ) ((mapUV p).2:ℤ):ℤ):ℂ) /((m*3:ℕ):ℂ)))).symm
      have Nj:(∑q∈Tset,9*UU (((A*UQ (q.1:ℤ) (q.2:ℤ):ℤ):ℂ) /((m*3:ℕ):ℂ))) =∑p∈QS m ×ˢ QS m,
         3*UU (((A*UQ ((mapUV p).1:ℤ) ((mapUV p).2:ℤ):ℤ):ℂ) /((m*3:ℕ):ℂ)):=by
       rw[sS];refine QT rfl λq hq=>?_
       rw[QT rfl (λp hp=>by rw[(QY.mp hp).2]),JC,dA q hq,nsmul_eq_mul];ring
      change (∑q∈Tset,_)=_;rw[Nj,QT rfl (λp hp=>by rw[xH p hp]),←J6,Yc]
    rw[Hr,ih (by omega),pow_succ];push_cast;ring
private lemma LD (M:ℕ)(hM:0<M)(h3:3∣M)(A:ℤ) (D6:aP A (M:ℤ)) : Fl A M=(1+2*Pg)*(M:ℂ)*PG A:=by
 let k:ℕ:=M.factorization 3;have hk:1≤k:=Xa (by norm_num) hM.ne' h3
 let K:ℕ:=M/3^k;have T4:M=3^k*K:=(Y6 (Gd M 3)).symm
 have Eg:KB (3^k) K:=(YR (by norm_num) hM.ne').pow_left k
 have Mw:0<K:=JJ λh0=>by rw[h0,mul_zero] at T4;omega
 have cH:KB K 3:=(YR (by norm_num) hM.ne').symm;have yY:aP A 3:=KV D6 (Ve.mpr h3)
 have yX:aP A (K:ℤ) :=KV D6 ⟨((3^k:ℕ):ℤ),by rw[T4];push_cast;ring⟩;have Ct:PG (K:ℤ)*PG (K:ℤ)=1:=by
  have:(K:ℤ)%3=1∨(K:ℤ)%3=2:=by
   have:¬(3∣K):=λhd=>(by norm_num:¬KB 3 3) (cH.coprime_dvd_left hd)
   omega
  unfold PG;rcases this with h | h<;>rw[h]<;>norm_num
 rw[T4,MK (Q0m (by norm_num) k) Mw Eg A,LC k hk (A*(K:ℤ)) (yY.mul_left (ZE.mpr cH)),
  My K Mw cH (A*((3^k:ℕ):ℤ)) (yX.mul_left (ZE.mpr Eg)),
  DR]
 push_cast
 calc (1+2*Pg)*(3:ℂ)^k*(PG A*PG (K:ℤ))*(PG (K:ℤ)*(K:ℂ))
     = (1+2*Pg)*((3:ℂ)^k*(K:ℂ))*PG A *
       (PG (K:ℤ)*PG (K:ℤ)):=by ring
   _=(1+2*Pg)*((3:ℂ)^k*(K:ℂ))*PG A:=by rw[Ct,mul_one]
private lemma F6 {h:ℝ}(hh:0<h)(c:ℕ->ℂ)(R6:c 0=0) {C:ℝ} (hC:0≤C) (Cq:∀n:ℕ,‖c n‖≤C*((n:ℝ)^2)) :
  (∀z:UpperHalfPlane,aR (λn:ℕ=>c n*Jb h (z:ℂ)^n)) ∧
  MDiff (λz:UpperHalfPlane=>∑' n:ℕ,c n*Jb h (z:ℂ)^n) ∧
  Ki (λz:UpperHalfPlane=>∑' n:ℕ,c n*Jb h (z:ℂ)^n) ∧
  (∀z:UpperHalfPlane,aS (λn:ℕ=>c n•Jb h (z:ℂ)^n) (∑' n:ℕ,c n*Jb h (z:ℂ)^n)):=by
 have Tm:∀z:UpperHalfPlane,‖Jb h (z:ℂ)‖=JK (-2*QX*z.im/h):=λz=>by
  unfold Jb;rw[JP];congr 1
  have:(2*(QX:ℂ)*J7*(z:ℂ)/(h:ℂ)).re = -2*QX*z.im/h:=by rw[div_eq_mul_inv,←YW];simp[JT,Jt];ring
  exact this
 have NJ:∀r:ℝ,0≤r->r<1->aR (λn:ℕ=>C*(n:ℝ)^2*r^n) :=λr HS TW=>by
   simpa[mul_assoc] using (summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa[VW HS])).mul_left C
 have Nf:∀z:UpperHalfPlane,aR (λn:ℕ=>c n*Jb h (z:ℂ)^n):=λz=>by
  have HS:0≤JK (-2*QX*z.im/h):=JS _
  have TW:JK (-2*QX*z.im/h)<1:=Wi.mpr (div_neg_of_neg_of_pos (by nlinarith [eM Kj z.im_pos]) hh)
  refine Summable.of_norm_bounded (NJ _ HS TW) λn=>?_
  rw[norm_mul,norm_pow,Tm];exact eS (Cq n) (Q0n HS n)
 refine⟨Nf,?_,?_,λz=>by simpa only[smul_eq_mul] using (Nf z).hasSum⟩
 ·
  rw[UpperHalfPlane.mdifferentiable_iff];let U:Set ℂ:={w:ℂ | 0<w.im}
  let g:ℕ->ℂ->ℂ:=λn w =>
   c n*(Jl (2*(QX:ℂ)*J7*w/(h:ℂ)))^n
  have k4:DifferentiableOn ℂ (λw:ℂ=>∑' n:ℕ,g n w) U:=by
   intro Qx hw₀;let δ:ℝ:=Qx.im/2;have hδ:0<δ:=half_pos hw₀;let V:Set ℂ:={w:ℂ | δ<w.im}
   have TF:IsOpen V:=isOpen_lt eU Complex.continuous_im
   have hw₀_V:Qx∈V:=by change Qx.im/2<Qx.im;linarith [show 0<Qx.im from hw₀]
   let r:ℝ:=JK (-2*QX*δ/h);have TW:r<1:=Wi.mpr (div_neg_of_neg_of_pos (by nlinarith [eM Kj hδ]) hh)
   have uP:TendstoUniformlyOn (λN w=>∑n∈QS N,g n w) (λw=>∑' n:ℕ,g n w) GI V :=
    tendstoUniformlyOn_tsum_nat (NJ r (JS _) TW) λn w hw=>by
     dsimp[g];rw[norm_mul,norm_pow,JP]
     have Ln:(2*(QX:ℂ)*J7*w/(h:ℂ)).re = -2*QX*w.im/h:=by rw[div_eq_mul_inv,←YW];simp[JT,Jt];ring
     rw[Ln]
     have fN:JK (-2*QX*w.im/h)≤r:=XP.mpr (eT (by
       have:δ<w.im:=hw;nlinarith [Kj]) hh.le)
     exact mul_le_mul (Cq n) (pow_le_pow_left₀ (JS _) fN n) (Q0n (JS _) n) (by positivity)
   have k3:DifferentiableOn ℂ (λw=>∑' n:ℕ,g n w) V :=uP.tendstoLocallyUniformlyOn.differentiableOn
     (Kr λN=>DifferentiableOn.fun_sum λn _=>by
      dsimp[g];fun_prop) TF
   exact(k3.differentiableAt (TF.mem_nhds hw₀_V)).differentiableWithinAt
  refine k4.congr λw hw=>?_
  simp[Kt,Jj hw,g,Jb]
 ·
  rw[Ki];let Qu:ℝ:=JK (-2*QX)
  have hr₀_lt:Qu<1:=Wi.mpr (by linarith [Kj]);have wM:aR (λm:ℕ=>C*((m+1:ℕ):ℝ)^2*Qu^m):=by
   have hs:=(summable_nat_add_iff 1).mpr (NJ Qu (JS _) hr₀_lt);have hr₀_pos:0<Qu:=Real.exp_pos _
   exact(hs.mul_right Qu⁻¹).congr λm=>by rw[pow_succ Qu m,mul_assoc (C*_),mul_assoc
                                          (Qu^m),mul_inv_cancel₀ hr₀_pos.ne',mul_one]
  let K:ℝ:=∑' m:ℕ,C*((m+1:ℕ):ℝ)^2*Qu^m
  have uU:XY (λz:UpperHalfPlane=>K*JK (-2*QX*z.im/h)) Ws (nhds 0):=by
   rw[show (0:ℝ)=K*0 by ring];refine Filter.Tendsto.const_mul K (Real.tendsto_exp_atBot.comp ?_)
   have h1:XY (λy:ℝ=>(-2*QX/h)*y) GI Filter.atBot :=Filter.Tendsto.const_mul_atTop_of_neg
     (div_neg_of_neg_of_pos (by linarith [Kj]) hh) Filter.tendsto_id
   have h2:XY (λy:ℝ => -2*QX*y/h) GI Filter.atBot :=h1.congr λy=>by ring
   exact h2.comp Filter.tendsto_comap
  exact squeeze_zero_norm' (by
   rw[Ws,Filter.eventually_comap];refine Gz.mpr ⟨h,λy hy z CP=>?_⟩
   subst CP;have vQ:(∑' n:ℕ,c n*Jb h (z:ℂ)^n) =∑' m:ℕ,c (m+1)*Jb h (z:ℂ)^(m+1):=by
    have h1:=((hasSum_nat_add_iff' 1).mpr (Nf z).hasSum).tsum_eq
    simp only[Finset.sum_range_one,R6,zero_mul,sub_zero] at h1;exact h1.symm
   rw[vQ];set r:=JK (-2*QX*z.im/h)
   have Rp:r≤Qu:=XP.mpr (by
    have:=(div_le_iff₀ hh).mpr (by nlinarith [Kj] : -2*QX*z.im ≤ -2*QX*h)
    linarith)
   have Rk:aR (λm:ℕ=>c (m+1)*Jb h (z:ℂ)^(m+1)) :=(summable_nat_add_iff 1).mpr (Nf z)
   calc ‖∑' m:ℕ,c (m+1)*Jb h (z:ℂ)^(m+1)‖
       ≤ ∑' m:ℕ,‖c (m+1)*Jb h (z:ℂ)^(m+1)‖ :=
         norm_tsum_le_tsum_norm Rk.norm
     _≤∑' m:ℕ,(C*((m+1:ℕ):ℝ)^2*Qu^m)*r :=
         Summable.tsum_le_tsum (λm=>by
           rw[norm_mul,norm_pow,Tm,pow_succ]
           calc ‖c (m+1)‖*(r^m*r)=(‖c (m+1)‖*r^m)*r:=by ring
             _≤(C*((m+1:ℕ):ℝ)^2*Qu^m)*r :=
                 eS
                   (mul_le_mul (Cq (m+1)) (pow_le_pow_left₀ (JS _) Rp m)
                     (Q0n (JS _) m) (by positivity))
                   (JS _))
           Rk.norm (wM.mul_right r)
     _=K*r:=Q09) uU
private lemma PX {ψ:ℤ->ℤ->ℂ}{P:ℕ}(hP:0<P) (RZ:∀a b,ψ (a+(P:ℤ)) b=ψ a b)
  (RY:∀a b,ψ a (b+(P:ℤ))=ψ a b)
  (γ:Ji (e6) ℤ) :
  Ki ((Pb ψ)∣[(2:ℤ)] γ):=by
 have AS:∀(α:ℤ->ℤ->ℂ) (B:ℝ) (h:ℝ),0≤B->0<h->(∀c d,‖α c d‖≤B)->Ki (λz:UpperHalfPlane =>
    ∑' q:ℤ×ℤ,α q.1 q.2*((q.1:ℂ)+(q.2:ℂ)*Pg) *UU (UZ (q.1:ℂ) (q.2:ℂ)*(z:ℂ)/(h:ℂ))):=by
  intro α B h hB hh hα
  let LJ:ℕ->Finset (ℤ×ℤ):=λn =>
   Jk (λp:ℤ×ℤ=>UQ p.1 p.2=(n:ℤ)) (Jd (-2*(n:ℤ)) (2*(n:ℤ)) ×ˢ Jd (-2*(n:ℤ)) (2*(n:ℤ)))
  have HL:∀(n:ℕ) (p:ℤ×ℤ),p∈LJ n↔UQ p.1 p.2=(n:ℤ):=λn ⟨a,b⟩=>by
   simp only[LJ,QY,Jm,Jy,and_iff_right_iff_imp];intro hq
   have h4:(2*a-b)^2+3*b^2=4*(n:ℤ):=by unfold UQ at hq;linarith
   refine⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [eP (2*a-b),eP b,eP (a-1),eP (a+1),eP (b-1),eP (b+1)]
  let coeff:ℕ->ℂ:=λn =>
   if n=0 then 0 else ∑p∈LJ n,α p.1 p.2*((p.1:ℂ)+(p.2:ℂ)*Pg)
  have gN : ‖Pg‖≤2:=by
   have : ‖Pg‖^2=1:=by rw[Y3];simp[Jg,Pg];ring_nf;norm_num
   nlinarith [eQ Pg]
  have Cq:∀n:ℕ,‖coeff n‖≤(250*(B+1))*(n:ℝ)^2:=λn=>by
   rcases Q00 n 0 with rfl | hn
   · simp[coeff]
   have f4:(1:ℝ)≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
   dsimp[coeff];rw[if_neg hn];have Hh:(LJ n).card≤(4*n+1)^2:=by
    calc (LJ n).card≤(Jd (-2*(n:ℤ)) (2*(n:ℤ)) ×ˢ
          Jd (-2*(n:ℤ)) (2*(n:ℤ))).card:=Finset.card_filter_le _ _
      _=(4*n+1)^2:=by rw[W8,Ul,sq];congr 1<;>omega
   have D4:∀p∈LJ n,‖α p.1 p.2*((p.1:ℂ)+(p.2:ℂ)*Pg)‖ ≤6*B*(n:ℝ):=λ⟨a,b⟩ hp=>by
    have Rr:=(QY.mp hp).1;rcases Jm.mp Rr with ⟨ha,hb⟩
    rw[Jy] at ha hb
    have tW : |(a:ℝ)| ≤ 2*(n:ℝ):=abs_le.mpr ⟨by exact_mod_cast ha.1,by exact_mod_cast ha.2⟩
    have tV : |(b:ℝ)| ≤ 2*(n:ℝ):=abs_le.mpr ⟨by exact_mod_cast hb.1,by exact_mod_cast hb.2⟩
    rw[norm_mul];have hl : ‖(a:ℂ)+(b:ℂ)*Pg‖≤6*(n:ℝ):=by
     have:=(norm_add_le (a:ℂ) ((b:ℂ)*Pg)).trans (by rw[norm_mul])
     rw[show ‖(a:ℂ)‖ = |(a:ℝ)| by rw[←JL,JQ,K0],show ‖(b:ℂ)‖ = |(b:ℝ)| by rw[←JL,JQ,K0]] at this
     nlinarith [abs_nonneg (b:ℝ)]
    calc _≤B*(6*(n:ℝ)):=mul_le_mul (hα a b) hl (eQ _) hB
      _=6*B*(n:ℝ):=by ring
   have Cs:((LJ n).card:ℝ)≤25*(n:ℝ):=by
    let s:ℕ:=Nat.sqrt (4*n);have Dd:LJ n⊆Jd (-(s:ℤ)) (s:ℤ) ×ˢ Jd (-(s:ℤ)) (s:ℤ):=by
     rintro⟨a,b⟩ hp;have hq:=(HL n (a,b)).mp hp
     have h4:(2*a-b)^2+3*b^2=4*(n:ℤ):=by unfold UQ at hq;linarith
     have SZ:a.natAbs≤s:=Nat.le_sqrt.mpr (by
      have:a^2≤4*(n:ℤ):=by nlinarith [eP (a-b),eP b]
      rw[←sq];exact_mod_cast (by rwa[GV]:(a.natAbs:ℤ)^2≤4*(n:ℤ)))
     have RN:b.natAbs≤s:=Nat.le_sqrt.mpr (by
      have:b^2≤4*(n:ℤ):=by nlinarith [eP (2*a-b)]
      rw[←sq];exact_mod_cast (by rwa[GV]:(b.natAbs:ℤ)^2≤4*(n:ℤ)))
     refine Jm.mpr ⟨Jy.mpr (by
      cases Wv a<;>omega),
      Jy.mpr (by cases Wv b<;>omega)⟩
    have NV:(LJ n).card≤(2*s+1)^2:=by
     calc (LJ n).card≤_:=ZW Dd
       _=(2*s+1)^2:=by rw[W8,Ul,sq];congr 1<;>omega
    have x8:(s:ℝ)^2≤4*(n:ℝ):=by rw[sq];exact_mod_cast Nat.sqrt_le (4*n)
    have kZ:(s:ℝ)≤2*(n:ℝ):=by nlinarith [eP ((s:ℝ)-1)]
    have hc1r:((LJ n).card:ℝ)≤(2*(s:ℝ)+1)^2:=by exact_mod_cast NV
    nlinarith [eP ((s:ℝ)-1)]
   calc ‖∑p∈LJ n,α p.1 p.2*((p.1:ℂ)+(p.2:ℂ)*Pg)‖
       ≤ ∑p∈LJ n,‖α p.1 p.2*((p.1:ℂ)+(p.2:ℂ)*Pg)‖:=norm_sum_le _ _
     _≤∑_p∈LJ n,(6*B*(n:ℝ)):=Yt D4
     _=((LJ n).card:ℝ)*(6*B*(n:ℝ)):=by rw[JC,nsmul_eq_mul]
     _≤(25*(n:ℝ))*(6*B*(n:ℝ)) :=
         eS Cs (by positivity)
     _≤(250*(B+1))*(n:ℝ)^2:=by nlinarith
  obtain⟨_,_,RU,_⟩:=F6 hh coeff rfl (by positivity) Cq;refine RU.congr λz=>?_
  let zh:UpperHalfPlane:=⟨(z:ℂ)/(h:ℂ),by
   rw[div_eq_mul_inv,←YW]
   simp[Jt];exact eN z.im_pos hh⟩
  have uY:aR (λq:ℤ×ℤ=>α q.1 q.2*((q.1:ℂ)+(q.2:ℂ)*Pg) *UU (UZ (q.1:ℂ) (q.2:ℂ)*(z:ℂ)/(h:ℂ))):=by
   simpa[zh,mul_div_assoc] using PY hB hα zh
  symm
  refine(uY.hasSum.tsum_fiberwise (λq:ℤ×ℤ=>(UQ q.1 q.2).toNat)) |> λhf =>
   hf.tsum_eq.symm.trans (tsum_congr λn=>?_)
  have pM:∀c d:ℤ,0≤UQ c d:=λc d=>by
   have:4*UQ c d=(2*c-d)^2+3*d^2:=by unfold UQ;ring
   nlinarith [eP (2*c-d),eP d]
  have qG:∀q:{q:ℤ×ℤ // (UQ q.1 q.2).toNat=n},q.1∈LJ n:=λ⟨⟨c,d⟩,h⟩ =>
   (HL n (c,d)).mpr (by
    have h1:=Jh (pM c d);have h2:(UQ c d).toNat=n:=h
    exact_mod_cast (by omega:UQ c d=(n:ℤ)))
  let eBox:{q:ℤ×ℤ // (UQ q.1 q.2).toNat=n}≃{q:ℤ×ℤ // q∈LJ n} :=⟨λ⟨q,h⟩=>⟨q,qG ⟨q,h⟩⟩,
   λ⟨q,h⟩=>⟨q,by have:=(HL n q).mp h;omega⟩,
   λ_=>rfl,λ_=>rfl⟩
  have heb:(∑' b:((λq:ℤ×ℤ=>(UQ q.1 q.2).toNat) ⁻¹' {n}),α b.1.1 b.1.2*((b.1.1:ℂ)+(b.1.2:ℂ)*Pg) *
     UU (UZ (b.1.1:ℂ) (b.1.2:ℂ)*(z:ℂ)/(h:ℂ))) =
    ∑' x:{q:ℤ×ℤ // q∈LJ n},α x.1.1 x.1.2*((x.1.1:ℂ)+(x.1.2:ℂ)*Pg) *
      UU (UZ (x.1.1:ℂ) (x.1.2:ℂ)*(z:ℂ)/(h:ℂ)) :=
    (Equiv.tsum_eq eBox.symm (λb:{q:ℤ×ℤ // (UQ q.1 q.2).toNat=n} =>
     α b.1.1 b.1.2*((b.1.1:ℂ)+(b.1.2:ℂ)*Pg) *UU (UZ (b.1.1:ℂ) (b.1.2:ℂ)*(z:ℂ)/(h:ℂ)))).symm
  rw[heb,tsum_fintype,Finset.univ_eq_attach];rcases Q00 n 0 with rfl | hn
  · simp only[coeff,if_true,zero_mul]
    refine Vx λ⟨⟨c,d⟩,Su⟩ _=>?_
    have h0:=(HL 0 (c,d)).mp Su;have h4:(2*c-d)^2+3*d^2=0:=by change c^2-c*d+d^2=0 at h0;linarith
    have jK:d=0:=by nlinarith [eP (2*c-d),eP d]
    have R6:c=0:=by nlinarith [eP (2*c-d)]
    simp[R6,jK]
  · simp only[coeff,if_neg hn,Jx]
    rw[←Finset.sum_attach (LJ n)];refine QT rfl λ⟨⟨c,d⟩,Su⟩ _=>?_
    congr 1
    have hqn:UZ (c:ℂ) (d:ℂ)=(n:ℂ):=by
     have:=(HL n (c,d)).mp Su
     unfold UZ;exact_mod_cast (show c^2-c*d+d^2=(n:ℤ) by simpa[UQ] using (HL n (c,d)).mp Su)
    rw[hqn];unfold UU Jb;rw[←KQ];congr 1;ring
 let Q3:ℝ:=∑p∈QS P ×ˢ QS P,‖ψ (p.1:ℤ) (p.2:ℤ)‖
 have Q7:∀a b:ℤ,‖ψ a b‖≤Q3:=λa b=>by
  have u3:(0:ℤ)<(P:ℤ):=VH.mpr hP
  have RG:∀x y k:ℤ,ψ (x+k*(P:ℤ)) y=ψ x y:=λx y k=>by
   induction k using Vk with
   | zero=>simp
   | succ k ih=>rw[show x+((k:ℤ)+1)*P=x+k*P+P by ring,RZ,ih]
   | pred k ih =>
     have:=RZ (x+(-(k:ℤ)-1)*P) y
     rw[show x+(-(k:ℤ)-1)*P+P=x + -(k:ℤ)*P by ring] at this;rw[←this,ih]
  have Nv:∀x y l:ℤ,ψ x (y+l*(P:ℤ))=ψ x y:=λx y l=>by
   induction l using Vk with
   | zero=>simp
   | succ l ih=>rw[show y+((l:ℤ)+1)*P=y+l*P+P by ring,RY,ih]
   | pred l ih =>
     have:=RY x (y+(-(l:ℤ)-1)*P)
     rw[show y+(-(l:ℤ)-1)*P+P=y + -(l:ℤ)*P by ring] at this;rw[←this,ih]
  let ra:=(a%(P:ℤ)).toNat;let rb:=(b%(P:ℤ)).toNat;have ha:a=(ra:ℤ)+(a/(P:ℤ))*(P:ℤ):=by
   dsimp[ra];rw[Jh (Jc a u3.ne')];linarith [Js a (P:ℤ)]
  have hb:b=(rb:ℤ)+(b/(P:ℤ))*(P:ℤ):=by dsimp[rb];rw[Jh (Jc b u3.ne')];linarith [Js b (P:ℤ)]
  conv_lhs=>rw[ha,hb,RG,Nv]
  exact U8 (f:=λp:ℕ×ℕ=>‖ψ (p.1:ℤ) (p.2:ℤ)‖) (λ_ _=>eQ _) ((Jm (s:=QS P) (t:=QS P) (p:=(ra,rb))).mpr
   ⟨QW.mpr ((Zg (Jc a u3.ne')).mpr (Ju a u3)),
   QW.mpr ((Zg (Jc b u3.ne')).mpr (Ju b u3))⟩)
 have hMψ_nn:0≤Q3:=UC λ_ _=>eQ _
 suffices fW:∀ δ:Ji (e6) ℤ,0≤δ.1 1 0->Ki ((Pb ψ)∣[(2:ℤ)] δ) by
  rcases le_or_gt 0 (γ.1 1 0) with h | h
  · exact fW γ h
  · have xW:(Pb ψ)∣[(2:ℤ)] (-γ)=(Pb ψ)∣[(2:ℤ)] γ:=by
     ext z;simp only[JB];have qJ:(-γ)•z=γ•z:=by
      apply UpperHalfPlane.ext
      have h1:(((-γ)•z:UpperHalfPlane):ℂ) =((((-γ).1 0 0:ℤ):ℂ)*(z:ℂ)+(((-γ).1 0 1:ℤ):ℂ)) /
         ((((-γ).1 1 0:ℤ):ℂ)*(z:ℂ)+(((-γ).1 1 1:ℤ):ℂ)):=by
       rw[K7];rfl
      have h2:((γ•z:UpperHalfPlane):ℂ) =(((γ.1 0 0:ℤ):ℂ)*(z:ℂ)+((γ.1 0 1:ℤ):ℂ)) /
         (((γ.1 1 0:ℤ):ℂ)*(z:ℂ)+((γ.1 1 1:ℤ):ℂ)):=by
       rw[K7];rfl
      rw[h1,h2];simp only[GQ,Matrix.neg_apply,YE]
      rw[show (-(γ.1 0 0:ℂ)*(z:ℂ) + -(γ.1 0 1:ℂ)) = -((γ.1 0 0:ℂ)*(z:ℂ)+(γ.1 0 1:ℂ)) by ring,
       show (-(γ.1 1 0:ℂ)*(z:ℂ) + -(γ.1 1 1:ℂ)) =
        -((γ.1 1 0:ℂ)*(z:ℂ)+(γ.1 1 1:ℂ)) by ring,neg_div_neg_eq]
     have he:JR (X1 ((Xc (Kn ℝ)) (-γ))) (z:ℂ) = -JR (X1 ((Xc (Kn ℝ)) γ)) (z:ℂ):=by
      unfold JR;simp;ring
     rw[qJ,he,zpow_neg,zpow_neg,show (2:ℤ)=((2:ℕ):ℤ) from rfl,zpow_natCast,zpow_natCast,neg_sq]
    rw[←xW];exact fW (-γ) (by simp;omega)
 intro δ hδ;rcases eq_or_lt_of_le hδ with h0 | S6
 ·
  have DC:δ.1 0 0*δ.1 1 1=1:=by have:=δ.2;rw[KY,←h0] at this;linarith
  have EK:(δ.1 1 1:ℂ)^(-(2:ℤ))=1:=by
   rcases Wp DC with ⟨_,hd⟩ | ⟨_,hd⟩ <;>
    simp[hd]
  have EH:(δ.1 0 0=1∧δ.1 1 1=1)∨(δ.1 0 0 = -1∧δ.1 1 1 = -1) :=Wp DC;let s:ℤ:=δ.1 0 0*δ.1 0 1
  refine(AS (λa b=>ψ a b*UU ((UQ a b*s:ℤ):ℂ)) Q3 1 hMψ_nn one_pos
   (λa b=>by rw[norm_mul,Hj,norm_one,mul_one];exact Q7 a b)).congr λz=>?_
  rw[JB];have Lv:(JR δ z)^(-(2:ℤ))=1:=by
   have:JR δ z=(δ.1 1 1:ℂ):=by change ((δ.1 1 0:ℂ)*(z:ℂ)+(δ.1 1 1:ℂ))=_;rw[←h0];simp
   rw[this,EK]
  have M5:((δ•z:UpperHalfPlane):ℂ)=(z:ℂ)+(s:ℂ):=by
   rw[K7];change ((δ.1 0 0:ℂ)*(z:ℂ)+(δ.1 0 1:ℂ))/((δ.1 1 0:ℂ)*(z:ℂ)+(δ.1 1 1:ℂ))=_;rw[←h0];dsimp[s]
   rcases EH with ⟨ha,hd⟩ | ⟨ha,hd⟩
   · simp[ha,hd]
   · simp[ha,hd];ring
  rw[Lv,mul_one];unfold Pb;refine tsum_congr λ⟨a,b⟩=>?_
  simp only[div_one,Wf,M5,mul_add];have hqi:UZ (a:ℂ) (b:ℂ)*(s:ℂ)=((UQ a b*s:ℤ):ℂ):=by simp[UZ,UQ]
  rw[Pd,hqi];ring
 ·
  let Q0:ℕ:=(δ.1 1 0).toNat;have hC₀_pos:0<Q0:=by dsimp[Q0];omega
  have hC₀_eq:δ.1 1 0=(Q0:ℤ):=(Jh S6.le).symm;let C:ℕ:=P*Q0;have LB:0<C:=eM hP hC₀_pos
  have Ax:∀a b,ψ (a+(C:ℤ)) b=ψ a b:=λa b=>by
   have:∀k:ℕ,∀x,ψ (x+(k:ℤ)*(P:ℤ)) b=ψ x b:=λk=>by
    induction k with
    | zero=>simp
    | succ k ih=>intro x;rw[show x+((k+1:ℕ):ℤ)*P=x+k*P+P by push_cast;ring,RZ,ih]
   simpa[C,mul_comm] using this Q0 a
  have Aw:∀a b,ψ a (b+(C:ℤ))=ψ a b:=λa b=>by
   have:∀k:ℕ,∀y,ψ a (y+(k:ℤ)*(P:ℤ))=ψ a y:=λk=>by
    induction k with
    | zero=>simp
    | succ k ih=>intro y;rw[show y+((k+1:ℕ):ℤ)*P=y+k*P+P by push_cast;ring,RY,ih]
   simpa[C,mul_comm] using this Q0 b
  let kT:ℝ:=((C ^ 2:ℕ):ℝ)*Q3
  let αH:ℤ->ℤ->ℂ:=λc d =>
   (-(1:ℂ)/(3*(Q0:ℂ)*(P:ℂ)^3)) *(∑r∈QS C,∑s∈QS C,ψ (r:ℤ) (s:ℤ) *
      UU (((P*δ.1 0 0*UQ r s+s*c-r*d:ℤ):ℂ)/(C:ℂ))) *
    UU (UZ (c:ℂ) (d:ℂ)*(δ.1 1 1:ℂ)/((3*P^2*Q0:ℕ):ℂ))
  have n5:0≤kT/(3*(Q0:ℝ)*(P:ℝ)^3):=by positivity
  refine(AS αH (kT/(3*(Q0:ℝ)*(P:ℝ)^3)) (3*(P:ℝ)^2) n5 (by positivity) (λc d=>by
    dsimp[αH]
    rw[norm_mul,norm_mul,F9,show (UZ (c:ℂ) (d:ℂ)*(δ.1 1 1:ℂ)/((3*P^2*Q0:ℕ):ℂ)).im=0 by
      have:UZ (c:ℂ) (d:ℂ)*(δ.1 1 1:ℂ)/((3*P^2*Q0:ℕ):ℂ) =
        (((Pk c d*(δ.1 1 1:ℝ)/(3*(P:ℝ)^2*Q0):ℝ)):ℂ):=by
       simp[UZ,Pk]
      rw[this,Kz],
     mul_zero,VE,mul_one]
    have h1 : ‖-(1:ℂ)/(3*(Q0:ℂ)*(P:ℂ)^3)‖ =1/(3*(Q0:ℝ)*(P:ℝ)^3):=by
     have kL:(P:ℝ)≠0:=Jp.mpr hP.ne';have hC0r:(Q0:ℝ)≠0:=Jp.mpr hC₀_pos.ne'
     rw[norm_div,norm_neg,norm_one,norm_mul,norm_mul,norm_pow,GZ,GZ,show ‖(3:ℂ)‖=(3:ℝ) by norm_num]
    have h2 : ‖∑r∈QS C,∑s∈QS C,ψ (r:ℤ) (s:ℤ) *UU (((P*δ.1 0 0*UQ r s+s*c-r*d:ℤ):ℂ)/(C:ℂ))‖≤kT:=by
     refine(norm_sum_le _ _).trans ((Yt λr _ =>
      (norm_sum_le _ _).trans (Yt λs _ => show _≤Q3 by
       rw[norm_mul,F9,show (((P*δ.1 0 0*UQ r s+s*c-r*d:ℤ):ℂ) /(C:ℂ)).im=0 by
         rw[←JL,←VV,←YX,Kz],mul_zero,VE,mul_one]
       exact Q7 r s)).trans ?_)
     simp only[JC,ZL,nsmul_eq_mul,kT,sq];push_cast;linarith
    rw[h1,div_eq_mul_inv,one_mul,mul_comm];exact eS h2 (by positivity))).congr
   λz=>?_
  rw[JB];let w:ℂ:=(z:ℂ)+(δ.1 1 1:ℂ)/(Q0:ℂ)
  have Q6:(Q0:ℂ)≠0:=Jp.mpr hC₀_pos.ne';have kK:(P:ℂ)≠0:=Jp.mpr hP.ne'
  have n3:(C:ℂ)≠0:=Jp.mpr LB.ne';have RV:w.im=z.im:=by
   dsimp[w];have:((δ.1 1 1:ℂ)/(Q0:ℂ)).im=0:=by rw[←JL,←VV,←YX,Kz]
   simp[this]
  have LV:w≠0:=λh=>z.im_pos.ne' (by rw[←RV,h,UJ])
  have Lv:JR δ z=(Q0:ℂ)*w:=by simp[JR,hC₀_eq,w];field_simp
  have DC:(δ.1 0 0:ℂ)*(δ.1 1 1:ℂ)-(δ.1 0 1:ℂ)*(Q0:ℂ)=1:=by
   have hd:=δ.2;rw[KY,hC₀_eq] at hd;exact_mod_cast hd
  have sN:((δ•z:UpperHalfPlane):ℂ) =((P:ℂ)*δ.1 0 0)/(C:ℂ)-(P:ℂ)^2/((C:ℂ)^2*w):=by
   rw[K7];change ((δ.1 0 0:ℂ)*(z:ℂ)+(δ.1 0 1:ℂ))/((δ.1 1 0:ℂ)*(z:ℂ)+(δ.1 1 1:ℂ))=_
   rw[hC₀_eq,JO];dsimp[C,w];have cK:(Q0:ℂ)*(z:ℂ)+(δ.1 1 1:ℂ)≠0:=by
    have:(Q0:ℂ)*(z:ℂ)+(δ.1 1 1:ℂ)=(Q0:ℂ)*w:=by dsimp[w];field_simp
    rw[this];exact aY Q6 LV
   have h1:((P*Q0:ℕ):ℂ)=(P:ℂ)*(Q0:ℂ):=by push_cast;rfl
   have h2:((P:ℂ)*(Q0:ℂ))^2*((z:ℂ)+(δ.1 1 1:ℂ)/(Q0:ℂ)) =
     (P:ℂ)^2*(Q0:ℂ)*((Q0:ℂ)*(z:ℂ)+(δ.1 1 1:ℂ)):=by field_simp
   rw[h1,h2,div_sub_div _ _ (aY kK Q6) (aY (aY (aZ 2 kK) Q6) cK),div_eq_div_iff cK (aY (aY kK Q6)
     (aY (aY (aZ 2 kK) Q6) cK))]
   linear_combination -(P:ℂ)^3*(Q0:ℂ)*((Q0:ℂ)*(z:ℂ)+(δ.1 1 1:ℂ))*DC
  let τ:UpperHalfPlane:=⟨-(P:ℂ)^2/w,by
   have xR:0<Jg w:=Vw.mpr LV
   have:(-(P:ℂ)^2/w).im=(P:ℝ)^2*(w.im/Jg w):=by
    rw[show -(P:ℂ)^2/w=(((P:ℝ)^2:ℝ):ℂ)*(-1/w) by push_cast;ring,Jt,Za,Kz,zero_mul,add_zero]
    simp[G1];ring
   rw[this,RV];positivity⟩
  have hτ_inv : -1/(τ:ℂ)=w/(P:ℂ)^2:=by change -1/(-(P:ℂ)^2/w)=_;field_simp
  have qY:∀a b k l:ℤ,ψ (k*(C:ℤ)+a) (l*(C:ℤ)+b)=ψ a b:=by
   have RG:∀x y k:ℤ,ψ (k*(C:ℤ)+x) y=ψ x y:=λx y k=>by
    induction k using Vk with
    | zero=>simp
    | succ k ih=>rw[show ((k:ℤ)+1)*C+x=k*C+x+C by ring,Ax,ih]
    | pred k ih =>
      have:=Ax ((-(k:ℤ)-1)*C+x) y
      rw[show (-(k:ℤ)-1)*C+x+C = -(k:ℤ)*C+x by ring] at this;rw[←this,ih]
   have Nv:∀x y l:ℤ,ψ x (l*(C:ℤ)+y)=ψ x y:=λx y l=>by
    induction l using Vk with
    | zero=>simp
    | succ l ih=>rw[show ((l:ℤ)+1)*C+y=l*C+y+C by ring,Aw,ih]
    | pred l ih =>
      have:=Aw x ((-(l:ℤ)-1)*C+y)
      rw[show (-(l:ℤ)-1)*C+y+C = -(l:ℤ)*C+y by ring] at this;rw[←this,ih]
   exact λa b k l=>(RG a _ k).trans (Nv a b l)
  let eC:Fin C×ℤ≃ℤ :={
    toFun:=λ⟨r,k⟩=>k*(C:ℤ)+(r.1:ℤ)
    invFun:=λa=>(⟨(a%(C:ℤ)).toNat,by
     have LN:(0:ℤ)<C:=VH.mpr LB
     have:=Ju a LN
     have:=Jh (Jc a LN.ne');omega⟩,a/(C:ℤ))
    left_inv:=λ⟨r,k⟩=>by
     have LN:(0:ℤ)<C:=VH.mpr LB;ext
     · dsimp;rw[Gk,Va (KM _) (by exact_mod_cast r.2),Zf]
     · dsimp;rw[mul_comm k,Ut _ _ LN.ne',Uj (KM _) (by exact_mod_cast r.2),add_zero]
    right_inv:=λa=>by
     dsimp;rw[Jh (Jc a (VH.mpr LB).ne'),mul_comm,Js]}
  let e2:(Fin C×Fin C)×(ℤ×ℤ)≃ℤ×ℤ :=⟨λ⟨⟨r,s⟩,⟨k,l⟩⟩=>(eC (r,k),eC (s,l)),
   λ⟨a,b⟩=>(((eC.symm a).1,(eC.symm b).1),((eC.symm a).2,(eC.symm b).2)),
   λ⟨⟨_,_⟩,⟨_,_⟩⟩=>by simp,λ⟨_,_⟩=>by simp⟩
  have Dq:Pb ψ (δ•z) =∑r∈QS C,∑s∈QS C,ψ r s*UU (((P*δ.1 0 0*UQ r s:ℤ):ℂ)/(C:ℂ)) *
      ((C:ℂ)*(-1/(3*(τ:ℂ)^2))*∑' q:ℤ×ℤ,((q.1:ℂ)+(q.2:ℂ)*Pg) *UU (UZ (q.1:ℂ) (q.2:ℂ)/3*(w/(P:ℂ)^2)) *
        UU ((((s:ℝ)/(C:ℝ):ℝ):ℂ)*(q.1:ℂ) - (((r:ℝ)/(C:ℝ):ℝ):ℂ)*(q.2:ℂ))):=by
   unfold Pb;have x9:=(PY hMψ_nn Q7 (δ•z)).comp_injective e2.injective;rw[←e2.tsum_eq]
   have rV:(∑' c:(Fin C×Fin C)×ℤ×ℤ,ψ (e2 c).1 (e2 c).2*(((e2 c).1:ℂ)+((e2 c).2:ℂ)*Pg) *
      UU (UZ ((e2 c).1:ℂ) ((e2 c).2:ℂ)*((δ•z:UpperHalfPlane):ℂ))) =
     ∑' p1:Fin C×Fin C,∑' p2:ℤ×ℤ,ψ (e2 (p1,p2)).1 (e2 (p1,p2)).2 *
       (((e2 (p1,p2)).1:ℂ)+((e2 (p1,p2)).2:ℂ)*Pg) *
       UU (UZ ((e2 (p1,p2)).1:ℂ) ((e2 (p1,p2)).2:ℂ) *((δ•z:UpperHalfPlane):ℂ)):=x9.tsum_prod
   rw[rV,tsum_fintype,YA]
   have AW:∀H:ℕ->ℕ->ℂ,(∑x:Fin C,∑y:Fin C,H x.1 y.1) =∑r∈QS C,∑s∈QS C,H r s:=λH =>
    (QT rfl λx _=>Vy (H x.1) C).trans (Vy (λr=>∑s∈QS C,H r s) C)
   have dB:=AW (λr s:ℕ=>(∑' p2:ℤ×ℤ,(ψ (p2.1*(C:ℤ)+(r:ℤ)) (p2.2*(C:ℤ)+(s:ℤ)) *
      (((p2.1*(C:ℤ)+(r:ℤ):ℤ):ℂ)+((p2.2*(C:ℤ)+(s:ℤ):ℤ)*Pg)) *
      UU (UZ ((p2.1*(C:ℤ)+(r:ℤ):ℤ):ℂ) ((p2.2*(C:ℤ)+(s:ℤ):ℤ):ℂ)*((δ•z:UpperHalfPlane):ℂ)))))
   refine dB.trans ?_
   refine QT rfl λr _=>QT rfl λs _=>?_
   have j5:=Nq τ ((r:ℝ)/(C:ℝ)) ((s:ℝ)/(C:ℝ));rw[hτ_inv] at j5;rw[mul_assoc (C:ℂ),←j5,←Q08,←Q08]
   refine tsum_congr λ⟨k,l⟩=>?_
   rw[qY r s k l]
   have hl:((k*(C:ℤ)+r:ℤ):ℂ)+((l*(C:ℤ)+s:ℤ):ℂ)*Pg =(C:ℂ)*(((k:ℂ)+(((r:ℝ)/(C:ℝ):ℝ):ℂ)) +
      ((l:ℂ)+(((s:ℝ)/(C:ℝ):ℝ):ℂ))*Pg):=by
    push_cast;field_simp
   have he:UU (UZ ((k*(C:ℤ)+r:ℤ):ℂ) ((l*(C:ℤ)+s:ℤ):ℂ) *((δ•z:UpperHalfPlane):ℂ)) =
     UU (((P*δ.1 0 0*UQ r s:ℤ):ℂ)/(C:ℂ)) *UU (UZ ((k:ℂ)+(((r:ℝ)/(C:ℝ):ℝ):ℂ))
       ((l:ℂ)+(((s:ℝ)/(C:ℝ):ℝ):ℂ))*(τ:ℂ)):=by
    rw[sN,mul_sub,sub_eq_add_neg,Pd];congr 1
    · have:UZ ((k*(C:ℤ)+r:ℤ):ℂ) ((l*(C:ℤ)+s:ℤ):ℂ) *((P:ℂ)*δ.1 0 0/(C:ℂ)) =
        ((P*δ.1 0 0*UQ r s:ℤ):ℂ)/(C:ℂ) +
        ((P*δ.1 0 0*((C:ℤ)*(k^2-k*l+l^2) +k*(2*r-s)+l*(2*s-r)):ℤ):ℂ):=by
       unfold UZ UQ;push_cast;field_simp;ring
      rw[this,PK]
    · congr 1;change _=_*(-(P:ℂ)^2/w);unfold UZ;push_cast;field_simp
   rw[hl,he];ring
  have NL:(C:ℂ)*(-1/(3*(τ:ℂ)^2))*((Q0:ℂ)*w)^(-(2:ℤ)) = -(1:ℂ)/(3*(Q0:ℂ)*(P:ℂ)^3):=by
   change (C:ℂ)*(-1/(3*(-(P:ℂ)^2/w)^2))*_=_;rw[zpow_neg,zpow_ofNat];dsimp[C];push_cast;field_simp
  have MY:∀r s:ℕ,aR (λq:ℤ×ℤ =>
    (-(1:ℂ)/(3*(Q0:ℂ)*(P:ℂ)^3)) *(ψ r s*UU (((P*δ.1 0 0*UQ r s+s*q.1-r*q.2:ℤ):ℂ)/(C:ℂ))) *
     UU (UZ (q.1:ℂ) (q.2:ℂ)*(δ.1 1 1:ℂ)/((3*P^2*Q0:ℕ):ℂ)) *
     ((q.1:ℂ)+(q.2:ℂ)*Pg) *
     UU (UZ (q.1:ℂ) (q.2:ℂ)*(z:ℂ)/((3*(P:ℝ)^2:ℝ):ℂ))):=by
   intro r s;have h3P:(0:ℝ)<3*(P:ℝ)^2:=by have:(0:ℝ)<(P:ℝ):=VH.mpr hP;positivity
   let z':UpperHalfPlane:=⟨(z:ℂ)/((3*(P:ℝ)^2:ℝ):ℂ),by
    rw[div_eq_mul_inv,←YW,Jt,Za,Kz,mul_zero,zero_add]
    exact eM z.im_pos (inv_pos.mpr h3P)⟩
   refine(PY (B:=‖-(1:ℂ)/(3*(Q0:ℂ)*(P:ℂ)^3)‖*Q3)
    (by positivity) (ψ:=λc d=>(-(1:ℂ)/(3*(Q0:ℂ)*(P:ℂ)^3)) *
     (ψ r s*UU (((P*δ.1 0 0*UQ r s+s*c-r*d:ℤ):ℂ)/(C:ℂ))) *
     UU (UZ (c:ℂ) (d:ℂ)*(δ.1 1 1:ℂ)/((3*P^2*Q0:ℕ):ℂ)))
    (λc d=>by
     rw[norm_mul,norm_mul,norm_mul,F9,F9,show (((P*δ.1 0 0*UQ r s+s*c-r*d:ℤ):ℂ)/(C:ℂ)).im=0 by
       rw[←JL,←VV,←YX,Kz],
      show (UZ (c:ℂ) (d:ℂ)*(δ.1 1 1:ℂ)/((3*P^2*Q0:ℕ):ℂ)).im=0 by
       have:UZ (c:ℂ) (d:ℂ)*(δ.1 1 1:ℂ)/((3*P^2*Q0:ℕ):ℂ) =
         (((Pk c d*(δ.1 1 1:ℝ)/(3*(P:ℝ)^2*Q0):ℝ)):ℂ):=by
        simp[UZ,Pk]
       rw[this,Kz],
      mul_zero,VE,mul_one,mul_one]
     exact eR (Q7 r s) (eQ _)) z').congr
    λ⟨c,d⟩=>by dsimp only;change _*UU (UZ (c:ℂ) (d:ℂ)*((z:ℂ)/((3*(P:ℝ)^2:ℝ):ℂ)))=_
               rw[←mul_div_assoc]
  symm;rw[Dq,Lv,Jx]
  trans (∑r∈QS C,∑s∈QS C,∑' q:ℤ×ℤ,(-(1:ℂ)/(3*(Q0:ℂ)*(P:ℂ)^3)) *
     (ψ r s*UU (((P*δ.1 0 0*UQ r s+s*q.1-r*q.2:ℤ):ℂ)/(C:ℂ))) *
     UU (UZ (q.1:ℂ) (q.2:ℂ)*(δ.1 1 1:ℂ)/((3*P^2*Q0:ℕ):ℂ)) *
     ((q.1:ℂ)+(q.2:ℂ)*Pg) *
     UU (UZ (q.1:ℂ) (q.2:ℂ)*(z:ℂ)/((3*(P:ℝ)^2:ℝ):ℂ)))
  · refine QT rfl λr _=>?_
    rw[Jx];refine QT rfl λs _=>?_
    have Ap:ψ r s*UU (((P*δ.1 0 0*UQ r s:ℤ):ℂ)/(C:ℂ)) *((C:ℂ)*(-1/(3*(τ:ℂ)^2))*∑' q:ℤ×ℤ,
       ((q.1:ℂ)+(q.2:ℂ)*Pg) *UU (UZ (q.1:ℂ) (q.2:ℂ)/3*(w/(P:ℂ)^2)) *
        UU ((((s:ℝ)/(C:ℝ):ℝ):ℂ)*(q.1:ℂ) - (((r:ℝ)/(C:ℝ):ℝ):ℂ)*(q.2:ℂ))) *
      ((Q0:ℂ)*w)^(-(2:ℤ)) =
      ((-(1:ℂ)/(3*(Q0:ℂ)*(P:ℂ)^3)) *(ψ r s*UU (((P*δ.1 0 0*UQ r s:ℤ):ℂ)/(C:ℂ)))) *
       ∑' q:ℤ×ℤ,((q.1:ℂ)+(q.2:ℂ)*Pg) *UU (UZ (q.1:ℂ) (q.2:ℂ)/3*(w/(P:ℂ)^2)) *
        UU ((((s:ℝ)/(C:ℝ):ℝ):ℂ)*(q.1:ℂ) - (((r:ℝ)/(C:ℝ):ℝ):ℂ)*(q.2:ℂ)):=by
     rw[←NL];ring
    rw[Ap,←Q08];refine tsum_congr λ⟨c,d⟩=>?_
    have RL:UU (((P*δ.1 0 0*UQ r s:ℤ):ℂ)/(C:ℂ)) *UU ((((s:ℝ)/(C:ℝ):ℝ):ℂ)*(c:ℂ) -
       (((r:ℝ)/(C:ℝ):ℝ):ℂ)*(d:ℂ)) =
      UU (((P*δ.1 0 0*UQ r s+s*c-r*d:ℤ):ℂ)/(C:ℂ)):=by
     rw[←Pd];congr 1;push_cast;field_simp;ring
    have jG:UU (UZ (c:ℂ) (d:ℂ)/3*(w/(P:ℂ)^2)) =UU (UZ (c:ℂ) (d:ℂ)*(δ.1 1 1:ℂ)/((3*P^2*Q0:ℕ):ℂ)) *
       UU (UZ (c:ℂ) (d:ℂ)*(z:ℂ)/((3*(P:ℝ)^2:ℝ):ℂ)):=by
     rw[←Pd];congr 1;dsimp[w];push_cast;field_simp;ring
    rw[jG]
    linear_combination (-(1:ℂ)/(3*(Q0:ℂ)*(P:ℂ)^3)) *((c:ℂ)+(d:ℂ)*Pg) *
     UU (UZ (c:ℂ) (d:ℂ)*(δ.1 1 1:ℂ)/((3*P^2*Q0:ℕ):ℂ)) *
     UU (UZ (c:ℂ) (d:ℂ)*(z:ℂ)/((3*(P:ℝ)^2:ℝ):ℂ))*ψ r s*RL
  · symm
    refine(tsum_congr λ⟨c,d⟩=>?_).trans
     ((Summable.tsum_finsetSum (λr _=>summable_sum λs _=>MY r s)).trans
      (QT rfl λr _=>Summable.tsum_finsetSum (λs _=>MY r s)))
    dsimp only[αH,P5];simp only[Jx,J6]
private def PP:aL ℚ:=⟨0,0,1,0,235⟩
private lemma Cx:PP.c₄=0:=by simp[PP,Wx,ZY,ZX]
private lemma curveE_Δ:PP.Δ = -(27*941^2:ℚ):=by simp[PP,WeierstrassCurve.Δ,ZY,ZX,Wz,Wy];norm_num
private lemma Mi:PP.IsElliptic:=by
 rw[WeierstrassCurve.isElliptic_iff,curveE_Δ];exact isUnit_iff_ne_zero.mpr (by norm_num)
private def Dh:aN ℚ :=Ku^6-Kv 941
private def FL:aN ℤ :=Ku^6-Kv 941
private lemma Fx:FL.Monic:=by simpa[FL] using Wt (941:ℤ) (by norm_num)
private lemma DU:FL.natDegree=6:=by
 simpa[FL] using Polynomial.natDegree_X_pow_sub_C (n:=6) (r:=(941:ℤ))
private lemma N7:Irreducible FL:=by
 let P:Ideal ℤ:=KR {(941:ℤ)};have hP:P.IsPrime :=X4 (by norm_num) |>.mpr (KX.mp Py)
 refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ (λn hn=>?_) ?_ ?_ Fx.isPrimitive
 · rw[Fx.leadingCoeff,JY];norm_num
 · rw[Wj Fx.ne_zero,DU] at hn
   replace hn:n<6:=WithBot.coe_lt_coe.mp hn
   rw[FL,Xw,Zp,if_neg hn.ne,zero_sub,neg_mem_iff,Polynomial.coeff_C];split_ifs
   · exact ZN (Zc _)
   · exact P.zero_mem
 · rw[Wj Fx.ne_zero,DU];norm_num
 · rw[FL,Xw,Zp,if_neg (by norm_num),zero_sub,
    Polynomial.coeff_C_zero,neg_mem_iff,Ideal.span_singleton_pow,JY]
   norm_num
private lemma DL:Irreducible Dh:=by
 have s5:FL.map (e4 ℤ ℚ)=Dh:=by simp[FL,Dh,show (941:aN ℚ)=Kv 941 from map_ofNat Kv 941]
 rw[←s5];exact(Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast Fx.isPrimitive).mp N7
private lemma FV : OMA.S_mo_207238.HasPotentiallyGoodReductionAt PP 941:=by
 have:Fact (Irreducible Dh):=⟨DL⟩
 let L:Type:=AdjoinRoot Dh;have hmonQ:Dh.Monic:=by simpa[Dh] using Wt (941:ℚ) (by norm_num)
 let pbL:PowerBasis ℚ L:=Gg DL.ne_zero
 have:Module.Finite ℚ L:=pbL.finite
 have:NumberField L:={}
 let π:L:=Uo Dh;have Qg:π^6=(941:L):=by
  have h0:XU (e4 ℚ L) π Dh=0:=G3 Dh;change XU (e4 ℚ L) π (Ku^6-Kv 941)=0 at h0
  rw[Polynomial.eval₂_sub,Polynomial.eval₂_X_pow,Polynomial.eval₂_C,map_ofNat] at h0
  exact sub_eq_zero.mp h0
 have hπ_ne:π≠0:=λh=>by
  rw[h,zero_pow (by norm_num)] at Qg;exact(by norm_num:(941:L)≠0) Qg.symm
 have hπ_int:e8 ℤ π:=by
  refine⟨FL,Fx,?_⟩
  simp[FL,Qg]
 let πO:J3 L:=⟨π,hπ_int⟩;have hπO6:πO^6=(941:J3 L) :=KJ (by change π^6=(941:L);exact Qg)
 have RO:¬IsUnit (941:J3 L):=by
  rintro⟨u,hu⟩;let uO:J3 L:=↑u
  let uinvO:J3 L:=↑(u⁻¹);have h1:(941:L)*(uinvO:L)=1:=by
   have hm:(uO:L)*(uinvO:L)=1:=aT Zx (VY u);have q9:(uO:L)=(941:L):=aT Zx hu;rwa[q9] at hm
  have n9:(941:L)≠0:=by
   rw[←map_ofNat (e4 ℚ L) 941]
   exact λh=>(by norm_num:(941:ℚ)≠0) ((e4 ℚ L).injective (h.trans (map_zero _).symm))
  have Hn:(uinvO:L)=e4 ℚ L ((941:ℚ)⁻¹):=by
   apply aW n9
   rw[h1,←map_ofNat (e4 ℚ L) 941,←map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  have AQ:e8 ℤ ((941:ℚ)⁻¹):=by
   rcases uinvO.2 with ⟨P,hPm,kL⟩
   refine⟨P,hPm,(e4 ℚ L).injective ?_⟩
   have cG:XU (e4 ℤ L) (e4 ℚ L (941:ℚ)⁻¹) P=0 :=Hn▸kL
   rw[map_zero,←cG,Polynomial.hom_eval₂,show (e4 ℚ L).comp (e4 ℤ ℚ)=e4 ℤ L from UG _ _]
  obtain⟨z,hz⟩:=IsIntegrallyClosed.isIntegral_iff.mp AQ
  have hq:(z:ℚ)*941=1:=by change (z:ℚ)=(941:ℚ)⁻¹ at hz;rw[hz,inv_mul_cancel₀ (by norm_num)]
  have hiz:z*941=1:=ZF (show ((z*941:ℤ):ℚ)=((1:ℤ):ℚ) by push_cast;exact hq);omega
 have hπO_not_unit:¬IsUnit πO:=λhu=>RO (hπO6▸hu.pow 6)
 obtain⟨𝔪,h𝔪_max,hπ_mem⟩:=Ideal.exists_le_maximal (KR {πO})
  (Ideal.span_singleton_ne_top hπO_not_unit)
 have hπO_in:πO ∈ 𝔪 := hπ_mem (ZN (Zc πO))
 have Md:(941:J3 L) ∈ 𝔪 :=hπO6 ▸ 𝔪.pow_mem_of_mem hπO_in 6 (by norm_num)
 have h𝔪_ne_bot : 𝔪 ≠ ⊥:=λhb=>by
  rw[hb,Gw] at Md;exact(by norm_num:(941:L)≠0) (aT Zx Md)
 have : 𝔪.IsMaximal:=h𝔪_max;have : 𝔪.IsPrime:=h𝔪_max.isPrime;let R:Type:=Localization.AtPrime 𝔪
 have:IsDiscreteValuationRing R :=IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
   (J3 L) h𝔪_ne_bot R
 let nO:R →+* L:=IsLocalization.lift (M := 𝔪.primeCompl) (g:=e4 (J3 L) L) λy =>
   isUnit_iff_ne_zero.mpr λh0=>y.2 (by
    have MV:(y:J3 L)=0:=KJ h0
    rw[MV];exact 𝔪.zero_mem)
 let _:Algebra R L:=nO.toAlgebra
 have:IsScalarTower (J3 L) R L :=
  IsScalarTower.of_algebraMap_eq λx=>(IsLocalization.lift_eq _ x).symm
 have:IsFractionRing R L :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization 𝔪.primeCompl R L
 have Rs:∀x:J3 L,x ∈ 𝔪 ↔ e4 (J3 L) R x∈KD R :=
  λx=>(IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔪 x).symm
 have Ez:(941:R)∈KD R:=by have h:=(Rs 941).mp Md;rwa[map_ofNat] at h
 have TI:IsUnit (2:R):=by
  rw[←Yf];intro h2m;have a8:(2:J3 L) ∈ 𝔪 := (Rs 2).mpr (by rwa[map_ofNat])
  have ED:(1:J3 L) ∈ 𝔪 := by
   have:(1:J3 L)=471*2-941 :=KJ (by change (1:L)=471*2-941;norm_num)
   rw[this];exact 𝔪.sub_mem (𝔪.mul_mem_left 471 a8) Md
  exact h𝔪_max.ne_top (𝔪.eq_top_of_isUnit_mem ED isUnit_one)
 have T5:(3:R)∉KD R:=by
  intro h3m;have a5:(3:J3 L) ∈ 𝔪 := (Rs 3).mpr (by rwa[map_ofNat])
  have ED:(1:J3 L) ∈ 𝔪 := by
   have:(1:J3 L)=314*3-941 :=KJ (by change (1:L)=314*3-941;norm_num)
   rw[this];exact 𝔪.sub_mem (𝔪.mul_mem_left 314 a5) Md
  exact h𝔪_max.ne_top (𝔪.eq_top_of_isUnit_mem ED isUnit_one)
 refine⟨L,inferInstance,inferInstance,R,inferInstance,inferInstance,inferInstance,
  inferInstance,inferInstance,Ez,?_⟩
 let EL:aL L:=PP.baseChange L;let C:VZ L:=⟨ZJ π hπ_ne,0,0,-(1/2:L)⟩
 let W1:aL L:=C•EL;have kP:IsUnit (4:R):=by rw[show (4:R)=2*2 by norm_num];exact TI.mul TI
 rcases kP with ⟨u4,vP⟩
 have q5:e4 R L (↑u4⁻¹ : R)=(1/4:L):=by
  have Dr:e4 R L ((4:R)*(↑u4⁻¹ : R))=1:=by rw[←vP,VY,map_one]
  rw[map_mul,map_ofNat] at Dr;exact eq_one_div_of_mul_eq_one_right Dr
 have wI:W1=(WeierstrassCurve.mk 0 0 0 0 (↑u4⁻¹ : R)).baseChange L:=by
  have hπ3:π^3≠0:=aZ 3 hπ_ne;ext
  · simp[W1,C,EL,PP,JH]
  · simp[W1,C,EL,PP,JH]
  · simp[W1,C,EL,PP,JH];norm_num
  · simp[W1,C,EL,PP,JH]
  · simp only[W1,C,EL,PP,JH,Kb,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
     WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,WeierstrassCurve.map_a₆,
     VA,Gq,inv_pow,Qg,q5,map_zero,map_one,
     map_ofNat]
    norm_num
 have kH:V8 R W1:=⟨_,wI⟩;have hW1_Δ:W1.Δ=(-27:L):=by
  have hπ12:π^12=(941:L)^2:=by
   calc π^12=(π^6)^2:=by ring
     _=(941:L)^2:=by rw[Qg]
  rw[show W1=C•EL from rfl,ZM,show EL.Δ=e4 ℚ L PP.Δ by simp[EL,Kb,Wn],curveE_Δ]
  simp only[C,VA,Gq,inv_pow,hπ12,map_neg,map_mul,map_pow,map_ofNat];norm_num
 have AG:(-27:R)∉KD R:=by
  rw[neg_mem_iff,show (27:R)=3^3 by norm_num]
  exact λh=>T5 ((KD.isMaximal R).isPrime.mem_of_pow_mem 3 h)
 have q0:(J9 R).valuation L W1.Δ=1:=by
  have y6:W1.Δ=e4 R L (-27:R):=by rw[hW1_Δ,map_neg,map_ofNat]
  rw[y6];have L6:=(J9 R).valuation_le_one (K:=L) (-27)
  have xS:¬(J9 R).valuation L (e4 R L (-27:R))<1:=by rwa[Zk]
  exact eJ L6 (not_lt.mp xS)
 have Cb:Yw R (EL.minimal R):=inferInstance;rcases EL.exists_isMinimal R with ⟨Cm,_⟩
 let Crel:VZ L:=C*(EL.exists_isMinimal R).choose⁻¹
 have jR:Crel•EL.minimal R=W1:=by simp[Crel,W1,WeierstrassCurve.minimal,mul_smul]
 have Tn:=Cb.val_Δ_maximal.2 (show V8 R (Crel•EL.minimal R) by rwa[jR]);simp only[one_smul,jR] at Tn
 have nJ:(1:WithZero (Multiplicative ℤ)) ≤(J9 R).valuation L (EL.minimal R).Δ:=by
  have rL:(JM R W1).1=1:=by exact(@JU R _ _ _ L _ _ _ W1 kH).trans q0
  have CB:(JM R (EL.minimal R)).1 =(J9 R).valuation L (EL.minimal R).Δ :=JU R (EL.minimal R)
  by_contra Mm;replace Mm:=lt_of_not_ge Mm
  have fJ:JM R (EL.minimal R) <JM R W1 := show (JM R (EL.minimal R)).1<(JM R W1).1 by rwa[CB,rL]
  exact(not_le_of_gt fJ) (Tn fJ.le)
 have MZ:(J9 R).valuation L (EL.minimal R).Δ≤1 :=(JU R (EL.minimal R)) ▸(JM R (EL.minimal R)).2
 exact{val_Δ_maximal:=Cb.val_Δ_maximal,goodReduction:=eJ MZ nJ}
private def FQ:aL ℤ:=⟨0,0,1,0,235⟩
private lemma Sp:FQ.baseChange ℚ=PP:=by ext<;>simp[FQ,PP]
private lemma curveEZ_Δ:FQ.Δ = -(27*941^2:ℤ):=by simp[FQ,WeierstrassCurve.Δ,ZY,ZX,Wz,Wy]
private lemma g8:FQ.c₄=0:=by simp[FQ,Wx,ZY,ZX]
private def Dk (Y:ℕ):ℤ :=if h:Y=0 then 0 else
  have:NeZero Y:=⟨h⟩
  (Y:ℤ)-((Jk (λp:ZMod Y×ZMod Y =>
   p.2^2+p.2=p.1^3+(235:ZMod Y)) J2).card:ℤ)
private lemma D5 (v:K4 (J3 ℚ)) : ∃! Y:ℕ,KN Y ∧VL J0.toRingHom v.asIdeal=KR {(Y:ℤ)}:=by
 let I:Ideal ℤ:=VL J0.toRingHom v.asIdeal;have Mc:I.IsPrime :=Ideal.map_isPrime_of_equiv J0
 have Mx:I≠⊥:=by
  intro hb;apply v.ne_bot
  rw[Submodule.eq_bot_iff];intro x hx;have h0:J0 x=0:=by have hm:J0 x∈I:=Vh _ hx;rwa[hb,Gw] at hm
  exact J0.injective (h0.trans (map_zero _).symm)
 obtain⟨g,hg⟩:=IsPrincipalIdealRing.principal I;have hg0:g≠0:=λh=>Mx (by simp[hg,h])
 have AT:Prime g:=by rw[hg,X4 hg0] at Mc;exact Mc
 refine⟨g.natAbs,⟨Int.prime_iff_natAbs_prime.mp AT,?_⟩,?_⟩
 · change I=_;rw[hg,ZQ]
   rcases Wv g with h | h
   · exact⟨1,by simp[←h]⟩
   · exact⟨-1,by change g*(-1:ℤ)=↑g.natAbs;linarith⟩
 · rintro Y ⟨Qp,hℓ_eq⟩
   have wC:Associated (Y:ℤ) (g.natAbs:ℤ):=by
    rw[←ZQ,←hℓ_eq,show VL J0.toRingHom v.asIdeal=KR {g} from hg,ZQ];rcases Wv g with h | h
    · exact⟨1,by simp[←h]⟩
    · exact⟨-1,by change g*(-1:ℤ)=↑g.natAbs;linarith⟩
   rcases wC with ⟨u,hu⟩
   rcases Int.units_eq_one_or u with rfl | rfl
   · exact VS.inj (by simpa using hu)
   · exfalso
     have h1:(Y:ℤ)*(-1)=(g.natAbs:ℤ):=by simpa using hu
     have h2:(0:ℤ)<(Y:ℤ):=VH.mpr Qp.pos;have h3:(0:ℤ)≤(g.natAbs:ℤ):=KM _;linarith
private lemma Hc (v:K4 (J3 ℚ)) (q:ℚ) : JD (q:v.adicCompletion ℚ)=v.valuation ℚ q:=by
 rw[show (q:v.adicCompletion ℚ)=e4 ℚ (v.adicCompletion ℚ) q from
  (map_ratCast (e4 ℚ (v.adicCompletion ℚ)) q).symm,
  Zh]
 exact v.valuedAdicCompletion_eq_valuation' q
private lemma FA (v:K4 (J3 ℚ)) (n:ℤ) : JD (n:v.adicCompletion ℚ)≤1:=by
 rw[show (n:v.adicCompletion ℚ)=((n:ℚ):v.adicCompletion ℚ) by simp,Hc v,show (n:ℚ)=e4 (J3 ℚ) ℚ
   (n:J3 ℚ) by simp,v.valuation_of_algebraMap]
 exact v.intValuation_le_one _
private def D9 (v:K4 (J3 ℚ)) (Y:ℕ) (Qp:KN Y) (hv:VL J0.toRingHom v.asIdeal=KR {(Y:ℤ)}) :
  Kl (v.adicCompletionIntegers ℚ) ≃+* ZMod Y:=by
 have:Fact (KN Y):=⟨Qp⟩
 let R:=v.adicCompletionIntegers ℚ;let K:=v.adicCompletion ℚ
 let φ:ℤ →+* Kl R :=(KG R).comp (Kn R);have y4:∀n:ℤ,(n:J3 ℚ)∈v.asIdeal↔(Y:ℤ)∣n:=by
  intro n
  have h1:(n:J3 ℚ)∈v.asIdeal ↔J0 (n:J3 ℚ) ∈ VL J0.toRingHom v.asIdeal :=
   ⟨λh=>Vh J0.toRingHom h,λh=>by
    rcases (Kw _ J0.surjective).mp h with ⟨y,hy,nP⟩
    rwa[←J0.injective nP]⟩
  rw[h1,hv,show J0 (n:J3 ℚ)=n from map_intCast _ n,JY]
 have CU:∀q:ℚ,JD (q:K)=v.valuation ℚ q:=Hc v
 have gC:∀n:ℤ,JD ((n:ℚ):K)≤1:=λn=>by
  rw[CU,show (n:ℚ)=e4 (J3 ℚ) ℚ n by simp,v.valuation_of_algebraMap];exact v.intValuation_le_one _
 have NZ:∀n:ℤ,JD ((n:ℚ):K)<1↔(Y:ℤ)∣n:=by
  intro n;have vH:JD ((n:ℚ):K)=v.valuation ℚ (n:ℚ):=CU (n:ℚ)
  rw[vH,show (n:ℚ)=e4 (J3 ℚ) ℚ (n:J3 ℚ) by simp,v.valuation_of_algebraMap,
   v.intValuation_lt_one_iff_dvd,Ideal.dvd_span_singleton,y4]
 have s9:RingHom.ker φ=KR {(Y:ℤ)}:=by
  ext n;simp only[RingHom.mem_ker,φ,RingHom.comp_apply,Y8,W6,JY]
  have AI:((n:R)∈KD R)↔JD ((n:R):K)<1:=by
   rw[Wo,mem_nonunits_iff,Km];exact⟨λh=>lt_of_le_of_ne (n:R).2 h,λh=>h.ne⟩
  rw[AI];have hcn:((n:R):K)=((n:ℚ):K):=by simp
  rw[hcn];exact NZ n
 have A7:GW φ:=by
  intro κ;obtain⟨x,rfl⟩:=IsLocalRing.residue_surjective κ;have yQ:DenseRange (e4 ℚ K) :=WI ℚ v
  have pT:IsOpen {y:K | JD (y-(x:K))<1} :=
   isOpen_iff_mem_nhds.mpr λz hz=>Valued.mem_nhds.mpr ⟨1,λw hw=>by
    change JD (z-(x:K))<1 at hz;change JD (w-(x:K))<1;rw[show w-(x:K)=(w-z)+(z-(x:K)) by ring]
    have uI:JD (w-z)<1:=by simpa using (Valuation.restrict_lt_iff_lt_embedding (v:=JD)).mp hw
    exact(Z7 _ _ _).trans_lt (max_lt uI hz)⟩
  obtain⟨q,hq⟩:=DenseRange.exists_mem_open yQ pT ⟨(x:K),by simp⟩;change JD (e4 ℚ K q-(x:K))<1 at hq
  have gK:JD ((q:K)-(x:K))<1:=by simpa[Zh] using hq
  have j4:JD (q:K)≤1:=by
   have Dd:(q:K)=((q:K)-(x:K))+(x:K):=by ring
   rw[Dd];exact(Z7 _ _ _).trans (max_le gK.le x.2)
  have Cj:¬((Y:ℤ)∣(q.den:ℤ)):=by
   intro hd
   have C6:¬((Y:ℤ)∣q.num):=λhn=>by
    have D6:aP q.num (q.den:ℤ):=ZE.mpr q.reduced
    exact(KX.mp Qp).not_isUnit (D6.isUnit_of_dvd' hn hd)
   have vJ:JD ((q.num:ℚ):K)=1 :=eJ (by simpa using FA v (q.num)) (not_lt.mp ((NZ q.num).not.mpr C6))
   have vK:JD (((q.den:ℤ):ℚ):K)<1:=(NZ q.den).mpr hd
   have Dr:((q.num:ℚ):K)=(q:K)*(((q.den:ℤ):ℚ):K):=by
    have lH:(q.num:ℚ)=q*((q.den:ℤ):ℚ):=by simp only[JO];exact(UL q).symm
    have TV:∀r:ℚ,e4 ℚ K r=(r:K):=map_ratCast (e4 ℚ K)
    have h1:=aT (e4 ℚ K) lH;rwa[map_mul,TV,TV,TV] at h1
   have Mm:JD ((q.num:ℚ):K)<1:=by rw[Dr,map_mul];exact(mul_le_of_le_one_left' j4).trans_lt vK
   exact Mm.ne vJ
  have yW:aP (q.den:ℤ) (Y:ℤ) :=((KX.mp Qp).coprime_iff_not_dvd.mpr Cj).symm;rcases yW with ⟨a,b,SY⟩
  refine⟨q.num*a,?_⟩
  change KG R ((q.num*a:ℤ):R)=KG R x;rw[←sub_eq_zero,←map_sub,W6,Wo,mem_nonunits_iff,Km]
  apply ne_of_lt
  change JD (((((q.num*a:ℤ):R)-x:R):K))<1
  have dJ:(((((q.num*a:ℤ):R)-x:R):K)) =((q.num:ℚ):K)*((a:ℚ):K)-(q:K)+((q:K)-(x:K)):=by
   push_cast;ring
  have h1:((q.num:ℚ):K)*((a:ℚ):K)-(q:K) = -(q:K)*((b:ℚ):K)*((Y:ℚ):K):=by
   have lG:(q.num:ℚ)*(a:ℚ)-q = -q*(b:ℚ)*(Y:ℚ):=by
    have gJ:(q.num:ℚ)=q*(q.den:ℚ):=(UL q).symm
    have tX:(a:ℚ)*(q.den:ℚ)+(b:ℚ)*(Y:ℚ)=1:=by exact_mod_cast SY
    rw[gJ];linear_combination q*tX
   have TV:∀r:ℚ,e4 ℚ K r=(r:K):=map_ratCast (e4 ℚ K)
   have h1:=aT (e4 ℚ K) lG;rwa[map_sub,map_mul,map_mul,map_mul,map_neg,TV,TV,TV,TV,TV] at h1
  rw[dJ,h1];refine(Z7 _ _ _).trans_lt (max_lt ?_ gK)
  rw[map_mul,map_mul,W9];have hvb:JD ((b:ℚ):K)≤1:=by simpa using FA v b
  have hvℓ:JD ((Y:ℚ):K)<1:=by simpa using (NZ (Y:ℤ)).mpr dvd_rfl
  exact(mul_le_of_le_one_left' (mul_le_one' j4 hvb)).trans_lt hvℓ
 have RL:ℤ ⧸ RingHom.ker φ ≃+* Kl R :=RingHom.quotientKerEquivOfSurjective A7
 have jG:ℤ ⧸ KR {(Y:ℤ)} ≃+* ZMod Y:=Int.quotientSpanNatEquivZMod Y
 exact RL.symm.trans ((Ideal.quotEquivOfEq s9).trans jG)
private lemma Ho (v:K4 (J3 ℚ)) (Y:ℕ) (Qp:KN Y) (hv:VL J0.toRingHom v.asIdeal=KR {(Y:ℤ)}) :
  (PP.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
   if Y=3∨Y=941 then 1
   else 1-Kv (Dk Y)*Ku +Kv (Y:ℤ)*Ku^2:=by
 let R:=v.adicCompletionIntegers ℚ;let K:=v.adicCompletion ℚ
 let W:aL K:=PP.baseChange K;let Q5:Kl R ≃+* ZMod Y:=D9 v Y Qp hv
 have hcard_κ:WQ (Kl R)=Y:=by rw[Xf Q5.toEquiv,Wu]
 have jO:W=(FQ.map (Kn R)).baseChange K:=by
  ext<;>simp only[W,PP,FQ,Kb,WeierstrassCurve.map,Y8,map_zero,map_one]
  rw[map_intCast];norm_num
 have Eo:V8 R W:=⟨FQ.map (Kn R),jO⟩;have M4:∀x:K,(J9 R).valuation K x=JD x:=by
  intro x;by_cases hx:x=0
  · simp[hx]
  · obtain⟨QF,Qh⟩:=Ui R
    have fC:(J9 R).asIdeal=KR {QF}:=by change KD R=KR {QF};exact(Uh QF).mp Qh
    have CX:∀u:Rˣ,(J9 R).valuation K (e4 R K u)=1 ∧JD (e4 R K u)=1:=λu=>by
     constructor
     · exact eJ ((J9 R).valuation_le_one (K:=K) _) (not_lt.mp (by rw[Zk];exact Yf.mpr u.isUnit))
     · exact(Km).mp u.isUnit
    have hπ_val1:(J9 R).valuation K (e4 R K QF) =KI (-1:ℤ) :=by
      rw[(J9 R).valuation_of_algebraMap];exact(J9 R).intValuation_singleton Qh.ne_zero fC
    have hπ_mem:QF∈KD R:=by rw[show KD R=KR {QF} from fC];exact ZN (Zc QF)
    have hπ_lt:JD (e4 R K QF)<1:=lt_of_le_of_ne QF.2 λh1=>(Yf.mpr (Km.mpr h1)) hπ_mem
    have hπ_ne0:JD (e4 R K QF)≠0 :=(Yo _).mpr (by
      exact(ZU (R:=R) (K:=K)).not.mpr Qh.ne_zero)
    have hℓ_in_v:(Y:J3 ℚ)∈v.asIdeal:=by
     have hm:J0 (Y:J3 ℚ) ∈ VL J0.toRingHom v.asIdeal:=by rw[hv,map_natCast];exact ZN (Zc _)
     rcases (Kw _ J0.surjective).mp hm with ⟨y,hy,hyℓ⟩
     rwa[←J0.injective hyℓ]
    have hℓ_val:JD (e4 R K (Y:R))=KI (-1:ℤ):=by
     have Ld:e4 R K (Y:R)=((Y:ℚ):K):=by simp
     have vH:JD ((Y:ℚ):K)=v.valuation ℚ (Y:ℚ):=Hc v (Y:ℚ)
     rw[Ld,vH,show (Y:ℚ)=e4 (J3 ℚ) ℚ (Y:J3 ℚ) by simp,v.valuation_of_algebraMap]
     have RW:v.asIdeal=KR {(Y:J3 ℚ)}:=by
      refine GG λy=>⟨λhy=>?_,λhy=>?_⟩
      · rcases JY.mp (hv▸Vh J0.toRingHom hy) with ⟨c,hc⟩
        refine JY.mpr ⟨J0.symm c,?_⟩
        apply J0.injective
        rw[map_mul,map_natCast,RingEquiv.apply_symm_apply,←hc];rfl
      · rcases JY.mp hy with ⟨c,rfl⟩
        have hm:J0 ((Y:J3 ℚ)*c) ∈ VL J0.toRingHom v.asIdeal:=by rw[hv];exact JY.mpr ⟨J0 c,by simp⟩
        rcases (Kw _ J0.surjective).mp hm with ⟨z,hz,r7⟩
        rwa[←J0.injective r7]
     exact v.intValuation_singleton (Jp.mpr Qp.ne_zero) RW
    obtain⟨k,u,hℓu⟩:=Y0 (show (Y:R)≠0 by
      intro h0;have:((Y:ℚ):K)=0:=by simpa using aT (e4 R K) h0
      exact(Jp.mpr Qp.ne_zero) ((e4 ℚ K).injective (by simpa using this))) Qh
    have hπ_val2:JD (e4 R K QF)=KI (-1:ℤ):=by
     have CB:=aT (λr:R=>JD (e4 R K r)) hℓu;simp only[hℓ_val,map_mul,map_pow,(CX u).2,one_mul] at CB
     rcases VQ.mp hπ_ne0 with ⟨a,ha⟩
     rw[←ha] at CB hπ_lt;have ha_lt:Ko a<0:=by rw[←Yh] at hπ_lt;exact ZT.mp hπ_lt
     have sB:(k:ℤ)*Ko a = -1:=by
      have bI:(a:WithZero (Multiplicative ℤ))=KI (Ko a):=rfl;rw[bI,←Vu,nsmul_eq_mul] at CB
      exact Xm CB.symm
     have Ek:Ko a = -1:=by
      rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' sB with ⟨_,h⟩ | ⟨hk,_⟩
      · exact h
      · omega
     rw[←ha];exact aT KI Ek
    have l7:=IsLocalization.mk'_sec (M:=nonZeroDivisors R) K x;set a:R:=(G9 (nonZeroDivisors R) x).1
    set b:nonZeroDivisors R:=(G9 (nonZeroDivisors R) x).2
    have Mb:(b:R)≠0:=nonZeroDivisors.ne_zero b.2
    have nR:x*e4 R K (b:R)=e4 R K a:=by rw[←l7];exact IsLocalization.mk'_spec K a b
    have CH:a≠0:=λh=>hx (by
     rw[h,map_zero] at nR
     exact(mul_eq_zero.mp nR).resolve_right (by
      exact(ZU (R:=R) (K:=K)).not.mpr Mb))
    have jP:∀r:R,r≠0->(J9 R).valuation K (e4 R K r) =JD (e4 R K r):=λr hr=>by
     obtain⟨m,ur,hru⟩:=Y0 hr Qh
     rw[hru,map_mul (e4 R K),map_pow (e4 R K),map_mul,map_pow,
      map_mul,map_pow,(CX ur).1,(CX ur).2,hπ_val1,hπ_val2]
    have j9:=aT ((J9 R).valuation K) nR;have j8:=aT JD nR
    rw[map_mul,jP a CH,jP b Mb] at j9;rw[map_mul] at j8
    have vI:JD (e4 R K (b:R))≠0 :=(Yo _).mpr ((ZU (R:=R) (K:=K)).not.mpr Mb)
    exact aX vI (j9.trans j8.symm)
 have Dp:∀q:ℕ,KN q->(J9 R).valuation K (q:K) =if q=Y then KI (-1:ℤ) else 1:=by
  intro q hq;have vH:JD ((q:ℚ):K)=v.valuation ℚ (q:ℚ):=Hc v (q:ℚ)
  rw[M4,show (q:K)=((q:ℚ):K) by simp,vH,show (q:ℚ)=e4 (J3 ℚ) ℚ
    (q:J3 ℚ) by simp,v.valuation_of_algebraMap]
  have RW:v.asIdeal=KR {(Y:J3 ℚ)}:=by
   refine GG λy=>⟨λhy=>?_,λhy=>?_⟩
   · rcases JY.mp (hv▸Vh J0.toRingHom hy) with ⟨c,hc⟩
     exact JY.mpr ⟨J0.symm c,J0.injective (by

       rw[map_mul,map_natCast,RingEquiv.apply_symm_apply,←hc];rfl)⟩
   · rcases JY.mp hy with ⟨c,rfl⟩
     have hm:J0 ((Y:J3 ℚ)*c)∈VL J0.toRingHom v.asIdeal:=by rw[hv];exact JY.mpr ⟨J0 c,by simp⟩
     rcases (Kw _ J0.surjective).mp hm with ⟨z,hz,r7⟩
     rwa[←J0.injective r7]
  split_ifs with hqℓ
  · subst hqℓ
    exact v.intValuation_singleton (Jp.mpr hq.ne_zero) RW
  · refine v.intValuation_eq_one_iff.mpr λRr=>?_
    rw[RW,JY] at Rr;have DB:(Y:ℤ)∣(q:ℤ):=by
     rcases Rr with ⟨c,hc⟩
     exact⟨J0 c,by simpa using aT J0 hc⟩
    have dH:Y∣q:=Ve.mp DB;exact hqℓ ((JF Qp hq).mp dH).symm
 have hW_Δ:W.Δ = -(3:K)^3*(941:K)^2:=by
  have:W.Δ=e4 ℚ K PP.Δ:=by simp[W,Kb,Wn]
  rw[this,curveE_Δ,map_neg,map_mul,map_pow,map_ofNat,map_ofNat];ring
 have bM:W.c₄=0:=by
  have:W.c₄=e4 ℚ K PP.c₄:=by simp[W,Kb,WeierstrassCurve.map_c₄]
  rw[this,Cx,map_zero]
 split_ifs with RM
 ·
  have hval_Δ_W:(J9 R).valuation K W.Δ =if Y=3 then KI (-3:ℤ) else KI (-2:ℤ):=by
   rw[show W.Δ = -(((3:ℕ):K)^3*((941:ℕ):K)^2) by rw[hW_Δ];push_cast;ring,W9,map_mul,map_pow,map_pow,
    Dp 3 (by norm_num),Dp 941 Py]
   rcases RM with rfl | rfl
   · simp only[if_true,show (941:ℕ)≠3 by norm_num,if_false,one_pow,mul_one,←Vu];rfl
   · simp only[show (3:ℕ)≠941 by norm_num,if_false,if_true,one_pow,one_mul,←Vu];rfl
  have LW:(J9 R).valuation K (W.minimal R).Δ<1:=by
   let Cm:=(W.exists_isMinimal R).choose;have z7:W.minimal R=Cm•W:=rfl
   have AH:V8 R (W.minimal R):=inferInstance
   have MZ:(J9 R).valuation K (W.minimal R).Δ≤1 :=(JU R (W.minimal R)) ▸(JM R (W.minimal R)).2
   have hΔ_rel:(W.minimal R).Δ=(Cm.u:K)⁻¹^12*W.Δ:=by rw[z7,ZM,VA]
   have vG:(J9 R).valuation K (Cm.u:K)≠0 :=(Yo _).mpr Cm.u.ne_zero;rcases VQ.mp vG with ⟨au,hau⟩
   have Ej:(J9 R).valuation K (W.minimal R).Δ =KI (-12*Ko au + if Y=3 then -3 else -2):=by
    have tQ:(J9 R).valuation K (Cm.u:K) =KI (Ko au):=hau.symm
    rw[hΔ_rel,map_mul,map_pow,map_inv₀,tQ,←Ur,←Vu,hval_Δ_W];rcases RM with rfl | rfl
    · rw[if_pos rfl,if_pos rfl,←Wr];congr 1;ring
    · rw[if_neg (by norm_num),if_neg (by norm_num),←Wr];congr 1;ring
   rw[Ej,←Yh] at MZ ⊢;have fL : -12*Ko au+(if Y=3 then(-3:ℤ) else -2)≤0 :=GJ.mp MZ;apply ZT.mpr
   split_ifs at fL ⊢ <;> omega
  have z8:(W.minimal R).c₄=0:=by
   change ((W.exists_isMinimal R).choose•W).c₄=0;rw[WeierstrassCurve.variableChange_c₄,bM,mul_zero]
  have fB:Yw R (W.minimal R):=inferInstance
  have kF:(W.minimal R).HasAdditiveReduction R :=
   {val_Δ_maximal:=fB.val_Δ_maximal,badReduction:=LW,additiveReduction:=by rw[z8,map_zero];exact eV}
  have hng:¬(W.minimal R).HasGoodReduction R:=kF.not_hasGoodReduction
  have CD:¬(W.minimal R).HasMultiplicativeReduction R :=kF.not_hasMultiplicativeReduction
  have lP:¬(W.minimal R).HasSplitMultiplicativeReduction R :=λM5=>CD M5.toHasMultiplicativeReduction
  unfold Xt
  rw[if_neg (show ¬(W.minimal R).HasGoodReduction R from hng),
   if_neg (show ¬(W.minimal R).HasSplitMultiplicativeReduction R from lP),
   if_neg (show ¬(W.minimal R).HasMultiplicativeReduction R from CD)]
 ·
  have Qq:Y≠3:=λh=>RM (Or.inl h)
  have Qr:Y≠941:=λh=>RM (Or.inr h)
  have hval_Δ_W:(J9 R).valuation K W.Δ=1:=by
   rw[show W.Δ = -(((3:ℕ):K)^3*((941:ℕ):K)^2) by rw[hW_Δ];push_cast;ring,W9,map_mul,map_pow,map_pow,
    Dp 3 (by norm_num),Dp 941 Py,
    if_neg Qq.symm,if_neg Qr.symm,one_pow,one_pow,mul_one]
  let Cm:=(W.exists_isMinimal R).choose;have Cb:Yw R (W.minimal R):=inferInstance
  have y9:(JM R W).1 ≤(JM R (W.minimal R)).1:=by
   have TE:Cm⁻¹•W.minimal R=W:=inv_smul_smul Cm W;have kG:V8 R (Cm⁻¹•W.minimal R):=TE.symm▸Eo
   by_contra Mm;replace Mm:=lt_of_not_ge Mm
   have h2:=Cb.val_Δ_maximal.2 kG;simp only[one_smul,TE] at h2;exact(not_le_of_gt Mm) (h2 Mm.le)
  have LX:(J9 R).valuation K (W.minimal R).Δ=1:=by
   have hvW:(JM R W).1=1:=by exact(@JU R _ _ _ K _ _ _ W Eo).trans hval_Δ_W
   rw[hvW,JU] at y9;exact eJ ((JU R (W.minimal R)) ▸(JM R (W.minimal R)).2) y9
  have jD:(W.minimal R).HasGoodReduction R:={goodReduction:=LX};have Ll:JD (Cm.u:K)=1:=by
   have hΔ_rel:(W.minimal R).Δ=(Cm.u:K)⁻¹^12*W.Δ:=by change (Cm•W).Δ=_;rw[ZM,VA]
   have hm:=aT ((J9 R).valuation K) hΔ_rel;rw[LX,map_mul,hval_Δ_W,mul_one,map_pow,map_inv₀,M4] at hm
   have NB:JD (Cm.u:K)≠0:=(Yo _).mpr Cm.u.ne_zero;rcases VQ.mp NB with ⟨a,ha⟩
   have bI:(a:WithZero (Multiplicative ℤ))=KI (Ko a):=rfl;rw[←ha,bI,←Ur,←Vu,nsmul_eq_mul,←Yh] at hm
   have hz:(12:ℤ)*(-Ko a)=0:=Xm hm.symm;have CH:a=1:=Ko.injective (show Ko a=0 by omega)
   rw[←ha,CH];rfl
  have L4:∀x:K,(∃r:R,e4 R K r=x)↔JD x≤1:=λx =>
   ⟨λ⟨r,hr⟩=>hr▸r.2,λhx=>⟨⟨x,hx⟩,rfl⟩⟩
  have AH:V8 R (W.minimal R):=inferInstance
  have wH:JD (W.minimal R).a₁≤1 :=(L4 _).mp ⟨_,X8 R (W.minimal R)⟩
  have LA:JD (W.minimal R).a₂≤1 :=(L4 _).mp ⟨_,X7 R (W.minimal R)⟩
  have Em:JD (W.minimal R).a₃≤1 :=(L4 _).mp ⟨_,X6 R (W.minimal R)⟩;have Ag:JD Cm.s≤1:=by
   have TD:(W.minimal R).a₁=(Cm.u:K)⁻¹*(2*Cm.s):=by change (Cm•W).a₁=_;simp[W,PP,Kb,JH]
   by_cases hℓ2:Y=2
   ·
    have tZ:JD (W.minimal R).a₄≤1 :=(L4 _).mp ⟨_,X5 R (W.minimal R)⟩
    have NO:JD (W.minimal R).a₆≤1 :=(L4 _).mp ⟨_,Zw R (W.minimal R)⟩
    have SZ:(W.minimal R).a₂=(Cm.u:K)⁻¹^2*(3*Cm.r-Cm.s^2):=by change (Cm•W).a₂=_;simp[W,PP,Kb,JH]
    have EM:(W.minimal R).a₃=(Cm.u:K)⁻¹^3*(1+2*Cm.t):=by change (Cm•W).a₃=_;simp[W,PP,Kb,JH]
    have mH:(W.minimal R).a₆=(Cm.u:K)⁻¹^6*(235+Cm.r^3-Cm.t^2-Cm.t):=by
     change (Cm•W).a₆=_;simp[W,PP,Kb,JH];norm_num;ring
    have wY:JD (3*Cm.r-Cm.s^2)≤1:=by
     rw[SZ,map_mul,map_pow,map_inv₀,Ll,inv_one,one_pow,one_mul] at LA;exact LA
    have mJ:JD (2*Cm.t)≤1:=by
     rw[EM,map_mul,map_pow,map_inv₀,Ll,inv_one,one_pow,one_mul] at Em
     have:2*Cm.t=(1+2*Cm.t)-1:=by ring
     rw[this];exact(Ye _ _ _).trans (max_le Em (by simp))
    have S3:JD Cm.t≤1:=by
     by_contra R4;replace R4:1<JD Cm.t:=lt_of_not_ge R4
     have CB:JD (2:K)=KI (-1:ℤ):=by
      simpa using (M4 ((2:ℕ):K)).symm.trans ((Dp 2 (by norm_num)).trans (if_pos hℓ2.symm))
     have rI:JD Cm.t=KI (1:ℤ):=by
      rw[map_mul,CB] at mJ;rcases VQ.mp (ne_zero_of_lt R4) with ⟨at_,hat⟩
      have bG:JD Cm.t=KI (Ko at_):=hat.symm;rw[bG,←Yh] at mJ R4;rw[←Wr] at mJ;have h1:=GJ.mp mJ
      have h2:=ZT.mp R4;rw[bG];exact aT KI (by omega)
     have uK:JD (Cm.t^2+Cm.t)=KI (2:ℤ):=by
      rw[Valuation.map_add_eq_of_lt_left,map_pow,rI,←Vu];rfl
      rw[map_pow,rI,←Vu];exact ZT.mpr (by norm_num)
     have SE:JD (Cm.r^3-(Cm.t^2+Cm.t))≤1:=by
      rw[mH,map_mul,map_pow,map_inv₀,Ll,inv_one,one_pow,one_mul] at NO
      have:Cm.r^3-(Cm.t^2+Cm.t)=(235+Cm.r^3-Cm.t^2-Cm.t)-235:=by ring
      rw[this];exact(Ye _ _ _).trans (max_le NO (by simpa using FA v (235)))
     have CT:JD (Cm.r^3)=KI (2:ℤ):=by
      have s8:JD (Cm.r^3-(Cm.t^2+Cm.t))<JD (Cm.t^2+Cm.t) :=
       eH SE (by rw[uK,←Yh];exact ZT.mpr (by norm_num))
      have:Cm.r^3=(Cm.r^3-(Cm.t^2+Cm.t))+(Cm.t^2+Cm.t):=by ring
      rw[this,Wa _ s8,uK]
     rw[map_pow] at CT
     have SD:JD Cm.r≠0:=λh0=>by
      rw[h0,zero_pow (by norm_num)] at CT;exact WithZero.coe_ne_zero CT.symm
     rcases VQ.mp SD with ⟨ar,har⟩
     have tR:JD Cm.r=KI (Ko ar):=har.symm;rw[tR,←Vu] at CT
     have h3a:(3:ℤ)*Ko ar=2:=by simpa[nsmul_eq_mul] using Xm CT
     omega
    have Rp:JD Cm.r≤1:=by
     by_contra R4;replace R4:1<JD Cm.r:=lt_of_not_ge R4
     have SE:JD (Cm.r^3)≤1:=by
      rw[mH,map_mul,map_pow,map_inv₀,Ll,inv_one,one_pow,one_mul] at NO
      have:Cm.r^3=(235+Cm.r^3-Cm.t^2-Cm.t)-235+Cm.t^2+Cm.t:=by ring
      rw[this];refine(Z7 _ _ _).trans (max_le ?_ S3)
      refine(Z7 _ _ _).trans (max_le ?_ (by
       rw[map_pow];exact pow_le_one₀ bot_le S3))
      exact(Ye _ _ _).trans (max_le NO (by simpa using FA v (235)))
     have:(1:WithZero (Multiplicative ℤ))<JD (Cm.r^3):=by
      rw[map_pow];exact one_lt_pow' R4 (by norm_num)
     exact(not_le_of_gt this) SE
    have x7:JD (Cm.s^2)≤1:=by
     have:Cm.s^2=3*Cm.r-(3*Cm.r-Cm.s^2):=by ring
     rw[this];refine(Ye _ _ _).trans (max_le ?_ wY)
     rw[map_mul];exact mul_le_one' (by simpa using FA v (3)) Rp
    by_contra R4;replace R4:1<JD Cm.s:=lt_of_not_ge R4
    exact(not_le_of_gt (show 1<JD (Cm.s^2) by
     rw[map_pow];exact one_lt_pow' R4 (by norm_num))) x7
   · have CB:JD (2:K)=1:=by
      simpa using (M4 ((2:ℕ):K)).symm.trans ((Dp 2 (by norm_num)).trans (if_neg (Ne.symm hℓ2)))
     rwa[TD,map_mul,map_inv₀,Ll,inv_one,one_mul,map_mul,CB,one_mul] at wH
  have Rp:JD Cm.r≤1:=by
   have SZ:(W.minimal R).a₂=(Cm.u:K)⁻¹^2*(3*Cm.r-Cm.s^2):=by change (Cm•W).a₂=_;simp[W,PP,Kb,JH]
   rw[SZ,map_mul,map_pow,map_inv₀,Ll,inv_one,one_pow,one_mul] at LA;have hv3:JD (3:K)=1:=by
    simpa using (M4 ((3:ℕ):K)).symm.trans ((Dp 3 (by norm_num)).trans (if_neg Qq.symm))
   have h3r:JD (3*Cm.r)≤1:=by
    have:3*Cm.r=(3*Cm.r-Cm.s^2)+Cm.s^2:=by ring
    rw[this]
    exact(Z7 _ _ _).trans (max_le LA (by
     rw[map_pow];exact pow_le_one₀ bot_le Ag))
   rwa[map_mul,hv3,one_mul] at h3r
  have S3:JD Cm.t≤1:=by
   have NO:JD (W.minimal R).a₆≤1 :=(L4 _).mp ⟨_,Zw R (W.minimal R)⟩
   have mH:(W.minimal R).a₆=(Cm.u:K)⁻¹^6*(235+Cm.r^3-Cm.t^2-Cm.t):=by
    change (Cm•W).a₆=_;simp[W,PP,Kb,JH];norm_num;ring
   rw[mH,map_mul,map_pow,map_inv₀,Ll,inv_one,one_pow,one_mul] at NO;have htt:JD (Cm.t^2+Cm.t)≤1:=by
    have:Cm.t^2+Cm.t=235+Cm.r^3-(235+Cm.r^3-Cm.t^2-Cm.t):=by ring
    rw[this];refine(Ye _ _ _).trans (max_le ?_ NO)
    refine(Z7 _ _ _).trans (max_le (by simpa using FA v (235))
     (by rw[map_pow];exact pow_le_one₀ bot_le Rp))
   by_contra R4;replace R4:1<JD Cm.t:=lt_of_not_ge R4
   have Mm:JD Cm.t<JD (Cm.t^2):=by
    rw[sq,map_mul];exact lt_mul_of_one_lt_left (zero_lt_one.trans R4) R4
   rw[add_comm,Wa _ Mm] at htt;exact(not_le_of_gt (R4.trans Mm)) htt
  let uR:R:=⟨(Cm.u:K),Ll.le⟩;have EZ:JD ((Cm.u:K)⁻¹)≤1:=by rw[map_inv₀,Ll,inv_one]
  let R8:R:=⟨(Cm.u:K)⁻¹,EZ⟩;have MW:uR*R8=1:=KJ (mul_inv_cancel₀ Cm.u.ne_zero)
  let uF:(ZMod Y)ˣ :=⟨Q5 (KG R uR),Q5 (KG R R8),by rw[←map_mul,←map_mul,MW,map_one,map_one],
    by rw[←map_mul,←map_mul,mul_comm R8,MW,map_one,map_one]⟩
  let rF:ZMod Y:=Q5 (KG R ⟨Cm.r,Rp⟩);let sF:ZMod Y:=Q5 (KG R ⟨Cm.s,Ag⟩)
  let tF:ZMod Y:=Q5 (KG R ⟨Cm.t,S3⟩);let CF:VZ (ZMod Y):=⟨uF,rF,sF,tF⟩
  let redZ:aL (ZMod Y):=((W.minimal R).reduction R).map Q5.toRingHom
  have Tj:redZ=CF•(FQ.map (Kn (ZMod Y))):=by
   let CR:VZ R :=⟨⟨uR,R8,MW,mul_comm R8 uR▸MW⟩,⟨Cm.r,Rp⟩,⟨Cm.s,Ag⟩,⟨Cm.t,S3⟩⟩
   have zI:XI R (W.minimal R) =CR•(FQ.map (Kn R)):=by
    have N9:KF (e4 R K):=IsFractionRing.injective R K
    have M6:(CR•(FQ.map (Kn R))).baseChange K=W.minimal R:=by
     have w4:CR.map (e4 R K)=Cm:=by ext<;>rfl
     change (CR•(FQ.map (Kn R))).map (e4 R K)=Cm•W;rw[←ZI,w4,jO];rfl
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · exact N9 ((X8 R (W.minimal R)).trans (aT WeierstrassCurve.a₁ M6.symm))
    · exact N9 ((X7 R (W.minimal R)).trans (aT WeierstrassCurve.a₂ M6.symm))
    · exact N9 ((X6 R (W.minimal R)).trans (aT WeierstrassCurve.a₃ M6.symm))
    · exact N9 ((X5 R (W.minimal R)).trans (aT WeierstrassCurve.a₄ M6.symm))
    · exact N9 ((Zw R (W.minimal R)).trans (aT WeierstrassCurve.a₆ M6.symm))
   change ((XI R (W.minimal R)).map (KG R)).map Q5.toRingHom=_;rw[zI,←ZI,←ZI,Wh,Wh]
   have pF:(Q5.toRingHom.comp (KG R)).comp (Kn R) =Kn (ZMod Y):=UG _ _
   have hcf:(CR.map (KG R)).map Q5.toRingHom=CF:=by ext<;>rfl
   rw[pF,hcf]
  have:Fact (KN Y):=⟨Qp⟩
  have:((W.minimal R).reduction R).IsElliptic :=
   (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp jD
  have Cr:WQ ((W.minimal R).reduction R).toAffine.Point =1+(Jk (λp:ZMod Y×ZMod Y =>
     p.2^2+p.2=p.1^3+(235:ZMod Y)) J2).card:=by
   let W0:aL (ZMod Y):=FQ.map (Kn (ZMod Y))
   have t3:((W.minimal R).reduction R).toAffine.Point ≃ WithZero {xy:Kl R×Kl R //
      ((W.minimal R).reduction R).toAffine.Equation xy.1 xy.2} :=
    ((W.minimal R).reduction R).toAffine.pointEquiv
   have sZ:{xy:Kl R×Kl R //((W.minimal R).reduction R).toAffine.Equation xy.1 xy.2} ≃
     {xy:ZMod Y×ZMod Y // redZ.toAffine.Equation xy.1 xy.2} :=
    {
     toFun:=λ⟨⟨x,y⟩,h⟩=>⟨(Q5 x,Q5 y),by
      rw[Vo] at h ⊢
      simpa[redZ] using aT Q5 h⟩
     invFun:=λ⟨⟨x,y⟩,h⟩=>⟨(Q5.symm x,Q5.symm y),by
      rw[Vo] at h ⊢
      have:=aT Q5.symm h
      simpa[redZ] using this⟩
     left_inv:=λ⟨⟨x,y⟩,_⟩=>by simp
     right_inv:=λ⟨⟨x,y⟩,_⟩=>by simp}
   have Ew:∀x y:ZMod Y,(CF•W0).toAffine.Equation x y ↔W0.toAffine.Equation ((uF:ZMod Y)^2*x+rF)
      ((uF:ZMod Y)^3*y+(uF:ZMod Y)^2*sF*x+tF):=by
    intro x y;rw[Vo,Vo];simp only[JH,CF,VA];have rQ:((uF:ZMod Y)^6)≠0:=aZ 6 uF.ne_zero
    have N5:(uF:ZMod Y)*(↑uF⁻¹ : ZMod Y)=1:=VY uF;constructor<;>intro h
    · have hm:=aT ((uF:ZMod Y)^6 * ·) h
      have Ss:(uF:ZMod Y)^2*(uF:ZMod Y)⁻¹^2=1:=by rw[←mul_pow,mul_inv_cancel₀ uF.ne_zero,one_pow]
      have CZ:(uF:ZMod Y)^3*(uF:ZMod Y)⁻¹^3=1:=by rw[←mul_pow,mul_inv_cancel₀ uF.ne_zero,one_pow]
      have vP:(uF:ZMod Y)^4*(uF:ZMod Y)⁻¹^4=1:=by rw[←mul_pow,mul_inv_cancel₀ uF.ne_zero,one_pow]
      have vO:(uF:ZMod Y)^6*(uF:ZMod Y)⁻¹^6=1:=by rw[←mul_pow,mul_inv_cancel₀ uF.ne_zero,one_pow]
      have SB:(uF:ZMod Y)*(uF:ZMod Y)⁻¹=1:=mul_inv_cancel₀ uF.ne_zero
      linear_combination hm - (uF:ZMod Y)^5*(W0.a₁+2*sF)*x*y*SB -
       (uF:ZMod Y)^3*(W0.a₃+rF*W0.a₁+2*tF)*y*CZ +
       (uF:ZMod Y)^4*(W0.a₂-sF*W0.a₁+3*rF-sF^2)*x^2*Ss +
       (uF:ZMod Y)^2*(W0.a₄-sF*W0.a₃+2*rF*W0.a₂ - (tF+rF*sF)*W0.a₁+3*rF^2-2*sF*tF)*x*vP +
       (W0.a₆+rF*W0.a₄+rF^2*W0.a₂+rF^3 - tF*W0.a₃-tF^2-rF*tF*W0.a₁)*vO
    · apply aW rQ
      have SB:(uF:ZMod Y)*(uF:ZMod Y)⁻¹=1:=mul_inv_cancel₀ uF.ne_zero
      have Ss:(uF:ZMod Y)^2*(uF:ZMod Y)⁻¹^2=1:=by rw[←mul_pow,SB,one_pow]
      have CZ:(uF:ZMod Y)^3*(uF:ZMod Y)⁻¹^3=1:=by rw[←mul_pow,SB,one_pow]
      have vP:(uF:ZMod Y)^4*(uF:ZMod Y)⁻¹^4=1:=by rw[←mul_pow,SB,one_pow]
      have vO:(uF:ZMod Y)^6*(uF:ZMod Y)⁻¹^6=1:=by rw[←mul_pow,SB,one_pow]
      linear_combination h +(uF:ZMod Y)^5*(W0.a₁+2*sF)*x*y*SB +
       (uF:ZMod Y)^3*(W0.a₃+rF*W0.a₁+2*tF)*y*CZ -
       (uF:ZMod Y)^4*(W0.a₂-sF*W0.a₁+3*rF-sF^2)*x^2*Ss -
       (uF:ZMod Y)^2*(W0.a₄-sF*W0.a₃+2*rF*W0.a₂ - (tF+rF*sF)*W0.a₁+3*rF^2-2*sF*tF)*x*vP -
       (W0.a₆+rF*W0.a₄+rF^2*W0.a₂+rF^3 - tF*W0.a₃-tF^2-rF*tF*W0.a₁)*vO
   let HA:ZMod Y×ZMod Y≃ZMod Y×ZMod Y :={
     toFun:=λp=>((uF:ZMod Y)^2*p.1+rF,(uF:ZMod Y)^3*p.2+(uF:ZMod Y)^2*sF*p.1+tF)
     invFun:=λq=>((↑uF⁻¹ : ZMod Y)^2*(q.1-rF),(↑uF⁻¹ : ZMod Y)^3*(q.2-sF*(q.1-rF)-tF))
     left_inv:=λ⟨x,y⟩=>by
      have N5:(uF:ZMod Y)*(↑uF⁻¹ : ZMod Y)=1:=VY uF;ext
      · dsimp;linear_combination ((↑uF⁻¹ : ZMod Y)*uF+1)*x*N5
      · dsimp
        simp only[VA];field_simp[uF.ne_zero];ring
     right_inv:=λ⟨x,y⟩=>by
      have N5:(uF:ZMod Y)*(↑uF⁻¹ : ZMod Y)=1:=VY uF;ext
      · dsimp;linear_combination ((uF:ZMod Y)*↑uF⁻¹+1)*(x-rF)*N5
      · dsimp;linear_combination ((uF:ZMod Y)^2*(↑uF⁻¹)^2+uF*↑uF⁻¹+1) *(y-sF*(x-rF)-tF)*N5 +
         ((uF:ZMod Y)*↑uF⁻¹+1)*sF*(x-rF)*N5}
   have Ep:∀p:ZMod Y×ZMod Y,W0.toAffine.Equation p.1 p.2 ↔p.2^2+p.2=p.1^3+(235:ZMod Y):=λ⟨x,y⟩=>by
    rw[Vo];simp[W0,FQ]
   have sY:{xy:ZMod Y×ZMod Y // redZ.toAffine.Equation xy.1 xy.2} ≃
     {p:ZMod Y×ZMod Y // p∈Jk (λp:ZMod Y×ZMod Y =>
      p.2^2+p.2=p.1^3+(235:ZMod Y)) J2} :=
    {
     toFun:=λ⟨p,hp⟩=>⟨HA p,QY.mpr ⟨J5 _,by
      have h1:=(Ep ((uF:ZMod Y)^2*p.1+rF,(uF:ZMod Y)^3*p.2+(uF:ZMod Y)^2*sF*p.1+tF)).mp
       ((Ew p.1 p.2).mp (by rwa[←Tj]))
      exact h1⟩⟩
     invFun:=λ⟨q,hq⟩=>⟨HA.symm q,by
      rw[Tj,Ew];have h1:W0.toAffine.Equation (HA (HA.symm q)).1 (HA (HA.symm q)).2:=by
       rw[HA.apply_symm_apply];exact(Ep q).mpr (QY.mp hq).2
      exact h1⟩
     left_inv:=λ⟨p,_⟩=>KJ (HA.left_inv p)
     right_inv:=λ⟨q,_⟩=>KJ (HA.right_inv q)}
   have:Fact (KN Y):=⟨Qp⟩
   rw[Xf (t3.trans (Equiv.optionCongr (sZ.trans sY))),Vd,U6,Fintype.card_coe,add_comm]
  have yE:(W.minimal R).HasGoodReduction R:=jD;unfold Xt;rw[if_pos yE,hcard_κ,Cr]
  simp only[Dk,dif_neg Qp.ne_zero];congr 3;push_cast;ring
private lemma PL : PP.LFunction.IsMultiplicative:=by
 refine ArithmeticFunction.isMultiplicative_eulerProduct _ λv=>?_
 obtain⟨Y,⟨Qp,hv⟩,_⟩:=D5 v
 have Hh:WQ (Kl (v.adicCompletionIntegers ℚ))=Y:=by rw[Xf (D9 v Y Qp hv).toEquiv,Wu]
 rw[WeierstrassCurve.localEulerFactor,Hh]
 refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow Y Qp.isPrimePow _ ?_
 simp[VN]
private lemma D7 (Y k:ℕ)(Qp:KN Y) : PP.LFunction (Y^k) =(VX (((if Y=3∨Y=941 then(1:aN ℤ)
     else 1-Kv (Dk Y)*Ku +Kv (Y:ℤ)*Ku^2):aN ℤ) :
     PowerSeries ℤ) 1).coeff k:=by
 classical
 let I:Ideal (J3 ℚ) :=Ideal.comap J0.toRingHom (KR {(Y:ℤ)});have Mc:I.IsPrime:=by
  have hp:(KR {(Y:ℤ)}).IsPrime :=(X4 (Jp.mpr Qp.ne_zero)).mpr (KX.mp Qp)
  exact Ideal.IsPrime.comap (hK:=hp) J0.toRingHom
 have Mx:I≠⊥:=λhb=>by
  have hm:(Y:J3 ℚ)∈I:=by change J0 (Y:J3 ℚ)∈KR {(Y:ℤ)};rw[map_natCast];exact ZN (Zc _)
  rw[hb,Gw] at hm
  exact(Jp.mpr Qp.ne_zero) (aT J0 hm |> λh=>by
   rwa[map_natCast,map_zero] at h)
 let Qw:K4 (J3 ℚ) :=⟨I,Mc,Mx⟩;have Q8:VL J0.toRingHom Qw.asIdeal=KR {(Y:ℤ)}:=by
  change VL J0.toRingHom (Ideal.comap J0.toRingHom (KR {(Y:ℤ)}))=_
  exact Ideal.map_comap_of_surjective _ J0.surjective _
 let qf:K4 (J3 ℚ)->ℕ :=λv=>WQ (Kl (v.adicCompletionIntegers ℚ))
 let pf:K4 (J3 ℚ)->PowerSeries ℤ :=λv=>(PP.baseChange (v.adicCompletion ℚ)).localPowerSeries
   (v.adicCompletionIntegers ℚ)
 have gH:∀v,KN (qf v) ∧VL J0.toRingHom v.asIdeal=KR {((qf v:ℕ):ℤ)}:=by
  intro v;obtain⟨q,⟨hq,hvq⟩,_⟩:=D5 v
  have hc:qf v=q:=by change WQ _=q;rw[Xf (D9 v q hq hvq).toEquiv,Wu]
  rw[hc];exact⟨hq,hvq⟩
 have:Northcott qf:=by
  rw[northcott_iff_tendsto,Filter.tendsto_atTop];intro B;rw[Filter.eventually_cofinite]
  let S:Set (K4 (J3 ℚ)) :={v | qf v<B}
  have N9:Set.InjOn qf S:=λv₁ _ v₂ _ jU=>by
   apply Yb
   have Dg:VL J0.toRingHom v₁.asIdeal=VL J0.toRingHom v₂.asIdeal:=by rw[(gH v₁).2,(gH v₂).2,jU]
   exact GG λy=>⟨λhy=>by rcases (Kw _ J0.surjective).mp (Dg▸Vh J0.toRingHom hy) with ⟨z,hz,CP⟩
                         rwa[←J0.injective CP],
    λhy=>by rcases (Kw _ J0.surjective).mp (Dg.symm▸Vh J0.toRingHom hy) with ⟨z,hz,CP⟩
            rwa[←J0.injective CP]⟩
  have hSf:S.Finite:=Set.Finite.of_finite_image (s:=S) (f:=qf)
   ((Set.finite_lt_nat B).subset (by rintro _ ⟨v,hv,rfl⟩;exact hv)) N9
  exact hSf.subset λ_ hv=>not_le.mp hv
 have E4:=ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries qf pf (λv=>by simp[pf,VN]) (Y^k)
 rw[Gz] at E4;rcases E4 with ⟨Qv,hs₀⟩
 let s:=insert Qw Qv;have Dc:=hs₀ s (Finset.subset_insert Qw Qv)
 change (∏v∈s,KA (qf v) (pf v)) (Y^k) =PP.LFunction (Y^k) at Dc;rw[←Dc]
 have xP:∀(t:Finset (K4 (J3 ℚ))),Qw∉t->∀m:ℕ,(∏v∈t,KA (qf v) (pf v)) (Y^m) =if m=0 then 1 else 0:=by
  intro t ht;induction t using Finset.cons_induction with
  | empty =>
    intro m;rw[Finset.prod_empty];rcases m with _ | m
    · simp
    · rw[if_neg (ZZ m),ArithmeticFunction.one_apply_ne]
      exact(one_lt_pow' Qp.one_lt (ZZ m)).ne'
  | cons v t rI ih =>
    have hvv₀:v≠Qw:=λh=>ht (h▸Finset.mem_cons_self v t)
    have hvt₀:Qw∉t:=λh=>ht (Finset.mem_cons_of_mem h)
    have xE:qf v≠Y:=λh=>hvv₀ (by
     apply Yb
     have Dg:VL J0.toRingHom v.asIdeal=VL J0.toRingHom Qw.asIdeal:=by rw[(gH v).2,Q8,h]
     exact GG λy=>⟨λhy=>by rcases (Kw _ J0.surjective).mp (Dg▸Vh J0.toRingHom hy) with ⟨z,hz,CP⟩
                           rwa[←J0.injective CP],
      λhy=>by rcases (Kw _ J0.surjective).mp (Dg.symm▸Vh J0.toRingHom hy) with ⟨z,hz,CP⟩
              rwa[←J0.injective CP]⟩)
    have qK:∀r:ℕ,KA (qf v) (pf v) (Y^r) =if r=0 then 1 else 0:=λr=>by
     rcases r with _ | r
     · simp[pf,VN]
     · rw[if_neg (ZZ r),ArithmeticFunction.ofPowerSeries_apply (gH v).1.one_lt,
        Function.extend_apply',Pi.zero_apply]
       rintro⟨j,hj⟩;rcases j with _ | j
       · exact(one_lt_pow' Qp.one_lt (ZZ r)).ne (by simpa using hj)
       · have DB:qf v∣Y^(r+1):=⟨(qf v)^j,by rw[←hj,pow_succ']⟩
         exact xE (((JF (gH v).1 Qp)).mp ((gH v).1.dvd_of_dvd_pow DB))
    intro m;rw[Finset.prod_cons,XM]
    have D4:∀x∈(Y^m).divisorsAntidiagonal,KA (qf v) (pf v) x.1 *(∏w∈t,KA (qf w) (pf w)) x.2 =
      if x=(1,Y^m) then(if m=0 then 1 else 0) else 0:=by
     intro ⟨a,b⟩ SY;have HY:a*b=Y^m:=ZK.mp SY |>.1;obtain⟨i,_,rfl⟩:=(Ze Qp).mp ⟨b,HY.symm⟩
     obtain⟨j,_,rfl⟩:=(Ze Qp).mp ⟨Y^i,by rw[mul_comm];exact HY.symm⟩
     have gS:i+j=m:=U4 Qp.one_lt (by rwa[←pow_add] at HY);rw[qK i,ih hvt₀ j];rcases i with _ | i
     · simp[show j=m by omega]
     · have NB:(Y^(i+1),Y^j)≠(1,Y^m):=λh =>
        (one_lt_pow' Qp.one_lt (ZZ i)).ne' (aT W5 h)
       simp[NB]
    rw[QT rfl D4,Uy];simp[ZK,Qp.ne_zero]
 have Af:s=insert Qw (Qv.erase Qw):=by ext w;simp only[s,K6,Jf];tauto
 rw[Af,Finset.prod_insert (Um Qw Qv),XM];have hqv₀:qf Qw=Y:=by
  change WQ _=Y;rw[Xf (D9 Qw Y Qp Q8).toEquiv,Wu]
 have D4:∀x∈(Y^k).divisorsAntidiagonal,KA (qf Qw) (pf Qw) x.1 *
    (∏w∈Qv.erase Qw,KA (qf w) (pf w)) x.2 =
   if x=(Y^k,1) then(pf Qw).coeff k else 0:=by
  intro ⟨a,b⟩ SY;have HY:a*b=Y^k:=(ZK.mp SY).1;obtain⟨i,_,rfl⟩:=(Ze Qp).mp ⟨b,HY.symm⟩
  obtain⟨j,_,rfl⟩:=(Ze Qp).mp ⟨Y^i,by rw[mul_comm];exact HY.symm⟩
  have gS:i+j=k:=U4 Qp.one_lt (by rwa[←pow_add] at HY);rw[xP (Qv.erase Qw) (Um Qw Qv) j]
  rcases j with _ | j
  · have hik:i=k:=by omega
    subst hik;simp[hqv₀,ArithmeticFunction.ofPowerSeries_apply_pow Qp.one_lt]
  · have NB:(Y^i,Y^(j+1))≠(Y^k,1):=λh =>
     (one_lt_pow' Qp.one_lt (ZZ j)).ne' (aT WF h)
    simp[NB]
 rw[QT rfl D4,Uy,if_pos (ZK.mpr ⟨mul_one _,(Q0m Qp.pos k).ne'⟩)];simp only[pf,VN,Ho Qw Y Qp Q8]
private structure UN where
 a:ℤ
 b:ℤ
private lemma UN.ext {x y:UN}(ha:x.a=y.a)(hb:x.b=y.b):x=y:=by cases x;cases y;cases ha;cases hb;rfl
private instance:CommRing UN where
 zero:=⟨0,0⟩
 one:=⟨1,0⟩
 add x y:=⟨x.a+y.a,x.b+y.b⟩
 neg x:=⟨-x.a,-x.b⟩
 sub x y:=⟨x.a-y.a,x.b-y.b⟩
 mul x y:=⟨x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a-x.b*y.b⟩
 nsmul n x:=⟨n*x.a,n*x.b⟩
 zsmul n x:=⟨n*x.a,n*x.b⟩
 natCast n:=⟨n,0⟩
 intCast n:=⟨n,0⟩
 nsmul_zero x:=by apply UN.ext<;>change ((0:ℕ):ℤ)*_=0<;>simp
 nsmul_succ n x:=by apply UN.ext<;>change ((n+1:ℕ):ℤ)*_=(n:ℤ)*_+_<;>(push_cast;ring)
 zsmul_zero' x:=by apply UN.ext<;>change (0:ℤ)*_=0<;>simp
 zsmul_succ' n x:=by apply UN.ext<;>(change ((n.succ:ℕ):ℤ)*_=((n:ℕ):ℤ)*_+_;push_cast;ring)
 zsmul_neg' n x:=by apply UN.ext<;>change (Int.negSucc n)*_ =
                     -(((n.succ:ℕ):ℤ)*_)<;>(rw[Int.negSucc_eq];push_cast;ring)
 add_assoc _ _ _:=UN.ext (add_assoc _ _ _) (add_assoc _ _ _)
 zero_add _:=UN.ext (zero_add _) (zero_add _)
 add_zero _:=UN.ext (add_zero _) (add_zero _)
 add_comm _ _:=UN.ext (add_comm _ _) (add_comm _ _)
 neg_add_cancel _:=UN.ext (neg_add_cancel _) (neg_add_cancel _)
 sub_eq_add_neg _ _:=UN.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
 mul_assoc x y z:=UN.ext (by change (x.a*y.a-x.b*y.b)*z.a-(x.a*y.b+x.b*y.a-x.b*y.b)*z.b =
     x.a*(y.a*z.a-y.b*z.b)-x.b*(y.a*z.b+y.b*z.a-y.b*z.b);ring)
  (by change (x.a*y.a-x.b*y.b)*z.b+(x.a*y.b+x.b*y.a-x.b*y.b)*z.a - (x.a*y.b+x.b*y.a-x.b*y.b)*z.b =
     x.a*(y.a*z.b+y.b*z.a-y.b*z.b)+x.b*(y.a*z.a-y.b*z.b) -
     x.b*(y.a*z.b+y.b*z.a-y.b*z.b);ring)
 one_mul x:=UN.ext (by change 1*x.a-0*x.b=x.a;ring) (by change 1*x.b+0*x.a-0*x.b=x.b;ring)
 mul_one x:=UN.ext (by change x.a*1-x.b*0=x.a;ring) (by change x.a*0+x.b*1-x.b*0=x.b;ring)
 mul_comm x y:=UN.ext (by change x.a*y.a-x.b*y.b=y.a*x.a-y.b*x.b;ring)
  (by change x.a*y.b+x.b*y.a-x.b*y.b=y.a*x.b+y.b*x.a-y.b*x.b;ring)
 left_distrib x y z:=UN.ext (by change x.a*(y.a+z.a)-x.b*(y.b+z.b) =
     (x.a*y.a-x.b*y.b)+(x.a*z.a-x.b*z.b);ring)
  (by change x.a*(y.b+z.b)+x.b*(y.a+z.a)-x.b*(y.b+z.b) =
     (x.a*y.b+x.b*y.a-x.b*y.b)+(x.a*z.b+x.b*z.a-x.b*z.b);ring)
 right_distrib x y z:=UN.ext (by change (x.a+y.a)*z.a-(x.b+y.b)*z.b =
     (x.a*z.a-x.b*z.b)+(y.a*z.a-y.b*z.b);ring)
  (by change (x.a+y.a)*z.b+(x.b+y.b)*z.a-(x.b+y.b)*z.b =
     (x.a*z.b+x.b*z.a-x.b*z.b)+(y.a*z.b+y.b*z.a-y.b*z.b);ring)
 zero_mul x:=UN.ext (by change 0*x.a-0*x.b=0;ring) (by change 0*x.b+0*x.a-0*x.b=0;ring)
 mul_zero x:=UN.ext (by change x.a*0-x.b*0=0;ring) (by change x.a*0+x.b*0-x.b*0=0;ring)
 natCast_zero:=rfl
 natCast_succ n:=UN.ext (GN n) rfl
 intCast_ofNat _:=rfl
 intCast_negSucc n:=UN.ext rfl (by change (0:ℤ) = -0;ring)
private instance:DecidableEq UN:=λx y =>
 if ha:x.a=y.a then
  if hb:x.b=y.b then isTrue (UN.ext ha hb)
  else isFalse λh=>hb (aT UN.b h)
 else isFalse λh=>ha (aT UN.a h)
private def UV:UN →+* UN where
 toFun x:=⟨x.a-x.b,-x.b⟩
 map_one':=UN.ext rfl rfl
 map_zero':=UN.ext rfl rfl
 map_add' x y:=UN.ext (by change (x.a+y.a)-(x.b+y.b)=(x.a-x.b)+(y.a-y.b);ring)
  (by change -(x.b+y.b) = -x.b + -y.b;ring)
 map_mul' x y:=UN.ext (by change (x.a*y.a-x.b*y.b)-(x.a*y.b+x.b*y.a-x.b*y.b) =
     (x.a-x.b)*(y.a-y.b)-(-x.b)*(-y.b);ring)
  (by change -(x.a*y.b+x.b*y.a-x.b*y.b) =(x.a-x.b)*(-y.b)+(-x.b)*(y.a-y.b)-(-x.b)*(-y.b);ring)
private lemma Hb (x:UN):UV (UV x)=x :=UN.ext (by change (x.a-x.b)-(-x.b)=x.a;ring) (neg_neg x.b)
private def US (x:UN):ℤ:=x.a^2-x.a*x.b+x.b^2
private lemma P7:US 0=0:=rfl
private lemma kS:US 1=1:=rfl
private lemma P3 (x:UN):0≤US x:=by
 have:4*US x=(2*x.a-x.b)^2+3*x.b^2:=by unfold US;ring
 nlinarith [eP (2*x.a-x.b),eP x.b]
private lemma PW {x:UN}:US x=0↔x=0:=by
 constructor
 · intro h
   have h4:(2*x.a-x.b)^2+3*x.b^2=0:=by
    have:4*US x=(2*x.a-x.b)^2+3*x.b^2:=by unfold US;ring
    linarith
   have hb:x.b=0:=by nlinarith [eP (2*x.a-x.b),eP x.b]
   have ha:x.a=0:=by nlinarith [eP (2*x.a-x.b)]
   exact UN.ext ha hb
 · rintro rfl;rfl
private lemma P0 (x y:UN):US (x*y)=US x*US y:=by
 change (x.a*y.a-x.b*y.b)^2 - (x.a*y.a-x.b*y.b)*(x.a*y.b+x.b*y.a-x.b*y.b) +
  (x.a*y.b+x.b*y.a-x.b*y.b)^2 =
  (x.a^2-x.a*x.b+x.b^2)*(y.a^2-y.a*y.b+y.b^2)
 ring
private lemma Pu (x:UN):x*UV x=(US x:UN) :=
 UN.ext (by change x.a*(x.a-x.b)-x.b*(-x.b)=x.a^2-x.a*x.b+x.b^2;ring)
  (by change x.a*(-x.b)+x.b*(x.a-x.b)-x.b*(-x.b)=0;ring)
private lemma PR (x:UN):US (UV x)=US x:=by unfold US;dsimp[UV];ring
private instance:Nontrivial UN:=⟨⟨0,1,λh=>Q0h (aT UN.a h)⟩⟩
private instance:IsDomain UN :=have:NoZeroDivisors UN:=⟨λ{x y} NA=>by
  have:=aT US NA
  rw[P0,show US 0=0 from rfl] at this
  exact(mul_eq_zero.mp this).imp PW.mp PW.mp⟩
 NoZeroDivisors.to_isDomain UN
private lemma T8 (x y:UN)(hy:y≠0) : ∃q r:UN,x=q*y+r∧US r<US y:=by
 set m:ℤ:=US y;have hm:0<m:=lt_of_le_of_ne (P3 y) (λh=>hy (PW.mp h.symm))
 let w:UN:=x*UV y;let qa:ℤ:=(2*w.a+m)/(2*m);let qb:ℤ:=(2*w.b+m)/(2*m);let q:UN:=⟨qa,qb⟩
 let r:UN:=x-q*y;refine⟨q,r,by ring,?_⟩;let da:ℤ:=w.a-qa*m;let db:ℤ:=w.b-qb*m
 have mC:2 * |da| ≤ m:=by
  have h1:=Jc (2*w.a+m) (show (2*m:ℤ)≠0 by omega);have h2:=Ju (2*w.a+m) (show (0:ℤ)<2*m by omega)
  have h3:=Js (2*w.a+m) (2*m);have hqa:2*m*((2*w.a+m)/(2*m))=2*(qa*m):=by dsimp[qa];ring
  rcases Q02 0 da with hd | hd
  · rw[abs_of_nonneg hd];omega
  · rw[abs_of_nonpos hd];omega
 have mB:2 * |db| ≤ m:=by
  have h1:=Jc (2*w.b+m) (show (2*m:ℤ)≠0 by omega);have h2:=Ju (2*w.b+m) (show (0:ℤ)<2*m by omega)
  have h3:=Js (2*w.b+m) (2*m);have hqb:2*m*((2*w.b+m)/(2*m))=2*(qb*m):=by dsimp[qb];ring
  rcases Q02 0 db with hd | hd
  · rw[abs_of_nonneg hd];omega
  · rw[abs_of_nonpos hd];omega
 have TV:r*UV y=⟨da,db⟩:=by
  have Ej:r*UV y=w-q*(m:UN):=by simp only[r,sub_mul,w,mul_assoc,Pu,m]
  rw[Ej]
  exact UN.ext (by change w.a-(qa*m-qb*0)=da;simp[da]) (by change w.b-(qa*0+qb*m-qb*0)=db;simp[db])
 have m6:4*US ⟨da,db⟩≤3*m^2:=by
  have hda2:4*da^2≤m^2:=by
   have:(2 * |da|)^2≤m^2:=by nlinarith [abs_nonneg da]
   rwa[mul_pow,sq_abs] at this
  have hdb2:4*db^2≤m^2:=by
   have:(2 * |db|)^2≤m^2:=by nlinarith [abs_nonneg db]
   rwa[mul_pow,sq_abs] at this
  have SY : -4*(da*db)≤m^2:=by
   have : |da*db| * 4≤m^2:=by rw[abs_mul];nlinarith [abs_nonneg da,abs_nonneg db]
   linarith [neg_abs_le (da*db)]
  change 4*(da^2-da*db+db^2)≤3*m^2;linarith
 have nX:US r*m=US ⟨da,db⟩:=by rw[←TV,P0,PR]
 nlinarith
open Classical in
private lemma NS (x y:UN) : ∃d s t:UN,d=s*x+t*y∧d∣x∧d∣y:=by
 by_cases NA:x=0∧y=0
 · exact⟨0,0,0,by simp,by simp[NA.1],by simp[NA.2]⟩
 · let P:ℕ->Prop:=λn=>0<n∧∃s t:UN,(US (s*x+t*y)).natAbs=n
   have hP:∃n,P n:=by
    rcases not_and_or.mp NA with hx | hy
    · refine⟨(US x).natAbs,Wc.mpr (λh=>hx (PW.mp h)),1,0,by simp⟩
    · refine⟨(US y).natAbs,Wc.mpr (λh=>hy (PW.mp h)),0,1,by simp⟩
   let n₀:=Nat.find hP;obtain⟨hn₀,s,t,nV⟩:=Nat.find_spec hP
   set d:=s*x+t*y;have jK:d≠0:=λh=>by rw[h,show US 0=0 from rfl] at nV;simp at nV;omega
   have mD:US d=(n₀:ℤ):=by have:=JA (P3 d);omega
   have L9:∀u v:UN,d∣u*x+v*y:=λu v=>by
    obtain⟨q,r,nY,hrlt⟩:=T8 (u*x+v*y) d jK;have qP:r=(u-q*s)*x+(v-q*t)*y:=by
     have:r=(u*x+v*y)-q*d:=by linear_combination -nY
     rw[this];simp only[d];ring
    by_cases HS:r=0
    · exact⟨q,by rw[nY,HS,add_zero,mul_comm]⟩
    · exfalso
      have xC:0<(US r).natAbs :=Wc.mpr λh=>HS (PW.mp h)
      have qO:(US r).natAbs<n₀:=by have:=JA (P3 r);omega
      exact Nat.find_min hP qO ⟨xC,u-q*s,v-q*t,qP▸rfl⟩
   exact⟨d,s,t,rfl,by simpa using L9 1 0,by simpa using L9 0 1⟩
private def UO:e7->UN
 | 0=>⟨1,0⟩
 | 1=>⟨0,1⟩
 | 2=>⟨-1,-1⟩
 | 3=>⟨-1,0⟩
 | 4=>⟨0,-1⟩
 | 5=>⟨1,1⟩
private lemma UT (u:UN) : US u=1↔∃i:e7,u=UO i:=by
 constructor
 · intro h
   have h4:(2*u.a-u.b)^2+3*u.b^2=4:=by
    have:4*US u=(2*u.a-u.b)^2+3*u.b^2:=by unfold US;ring
    linarith
   have RN:u.b^2≤1:=by nlinarith [eP (2*u.a-u.b)]
   have hb : -1≤u.b∧u.b≤1:=by constructor<;>nlinarith
   have tO:u.b = -1∨u.b=0∨u.b=1:=by omega
   rcases tO with Mb | Mb | Mb
   · rw[Mb] at h4
     have:(2*u.a+1)^2=1:=by linarith
     rcases sq_eq_one_iff.mp this with ha | ha
     · exact⟨4,UN.ext (by change u.a=0;omega) Mb⟩
     · exact⟨2,UN.ext (by change u.a = -1;omega) Mb⟩
   · rw[Mb] at h4
     have:u.a^2=1:=by linarith
     rcases sq_eq_one_iff.mp this with ha | ha
     · exact⟨0,UN.ext ha Mb⟩
     · exact⟨3,UN.ext ha Mb⟩
   · rw[Mb] at h4
     have:(2*u.a-1)^2=1:=by linarith
     rcases sq_eq_one_iff.mp this with ha | ha
     · exact⟨5,UN.ext (by change u.a=1;omega) Mb⟩
     · exact⟨1,UN.ext (by change u.a=0;omega) Mb⟩
 · rintro⟨i,rfl⟩;fin_cases i<;>rfl
private lemma Pq (u:UN):IsUnit u↔US u=1:=by
 constructor
 · rintro⟨v,rfl⟩
   have hm:=P0 v.1 v.inv;rw[v.val_inv,show US 1=1 from rfl] at hm
   exact Int.eq_one_of_mul_eq_one_right (P3 v.1) hm.symm
 · intro h
   refine XW (UV u) ?_
   rw[Pu,h];rfl
private lemma Fq {π:UN}(h1:1<US π) (sI:∀d:UN,d∣π->US d=1∨US d=US π) : Prime π:=by
 refine⟨λh0=>by rw[h0] at h1;norm_num[show US 0=0 from rfl] at h1,λhu=>by rw[(Pq π).mp hu] at h1
                                                                          omega,
  λx y NA=>?_⟩
 obtain⟨d,s,t,Ea,hdx,hdπ⟩:=NS x π;rcases sI d hdπ with SW | t8
 · right
   rcases (Pq d).mpr SW with ⟨u,rfl⟩
   rcases NA with ⟨k,hk⟩
   refine⟨↑u⁻¹*(s*k+t*y),?_⟩
   calc y=↑u⁻¹*((u:UN)*y):=by rw[←mul_assoc,Y4,one_mul]
     _=↑u⁻¹*(s*(x*y)+t*π*y):=by rw[Ea];ring
     _=π*(↑u⁻¹*(s*k+t*y)):=by rw[hk];ring
 · left
   rcases hdπ with ⟨c,rfl⟩
   rw[P0] at t8
   have yS:0<US d:=lt_of_le_of_ne (P3 d) λh0=>by
    rw[P0,←h0,zero_mul] at h1;norm_num at h1
   have NV:US c=1:=aW yS.ne' (by linarith);rcases (Pq c).mpr NV with ⟨u,rfl⟩
   rcases hdx with ⟨k,rfl⟩
   exact⟨↑u⁻¹*k,by rw[mul_assoc d (u:UN),←mul_assoc (u:UN),VY,one_mul]⟩
private def FG (z:UN):Prop:=z.b<z.a∧0≤z.b
private instance (z:UN):Decidable (FG z) :=inferInstanceAs (Decidable (z.b<z.a∧0≤z.b))
private lemma Fm {z:UN}(hz:z≠0) : ∃! i:e7,FG (UO i*z):=by
 have yK:∃i:e7,FG (UO i*z):=by
  by_cases h0:z.b<z.a∧0≤z.b
  · exact⟨0,by rw[show UO 0=1 from rfl,one_mul];exact h0⟩
  by_cases h1:z.a-z.b < -z.b∧0≤z.a-z.b
  · exact⟨1,by change (0*z.b+1*z.a-1*z.b)<(0*z.a-1*z.b) ∧0≤(0*z.b+1*z.a-1*z.b);omega⟩
  by_cases h2 : -z.a<z.b-z.a∧0 ≤ -z.a
  · exact⟨2,by change ((-1)*z.b+(-1)*z.a-(-1)*z.b)<((-1)*z.a-(-1)*z.b) ∧
     0≤((-1)*z.b+(-1)*z.a-(-1)*z.b);omega⟩
  by_cases h3 : -z.b < -z.a∧0 ≤ -z.b
  · exact⟨3,by change ((-1)*z.b+0*z.a-0*z.b)<((-1)*z.a-0*z.b) ∧0≤((-1)*z.b+0*z.a-0*z.b);omega⟩
  by_cases h4:z.b-z.a<z.b∧0≤z.b-z.a
  · exact⟨4,by change (0*z.b+(-1)*z.a-(-1)*z.b)<(0*z.a-(-1)*z.b) ∧0≤(0*z.b+(-1)*z.a-(-1)*z.b);omega⟩
  refine⟨5,?_⟩
  change (1*z.b+1*z.a-1*z.b)<(1*z.a-1*z.b) ∧0≤(1*z.b+1*z.a-1*z.b);have NB:z.a≠0∨z.b≠0:=by
   by_contra h;exact hz (UN.ext (by change z.a=0;omega) (by change z.b=0;omega))
  omega
 rcases yK with ⟨i,hi⟩
 refine⟨i,hi,λj hj=>?_⟩
 have hiu:US (UO i)=1:=(UT _).mpr ⟨i,rfl⟩;rcases (Pq _).mpr hiu with ⟨ui,EG⟩
 have TU:UO j*z=(UO j*↑ui⁻¹)*(UO i*z):=by rw[mul_assoc,←mul_assoc (↑ui⁻¹ : UN),←EG,Y4,one_mul]
 have vM:US (UO j*↑ui⁻¹)=1:=by rw[P0,(UT _).mpr ⟨j,rfl⟩,(Pq _).mp (ui⁻¹).isUnit,one_mul]
 rcases (UT _).mp vM with ⟨k,hk⟩
 change FG (UO j*z) at hj;rw[TU,hk] at hj;set w:=UO i*z;have EJ:k=0:=by
  rcases hi with ⟨h1,h2⟩
  fin_cases k
  · rfl
  · exfalso;change (0*w.b+1*w.a-1*w.b)<(0*w.a-1*w.b)∧_ at hj;omega
  · exfalso;rcases hj with ⟨sG,sE⟩;change (-1)*w.b+(-1)*w.a-(-1)*w.b<(-1)*w.a-(-1)*w.b at sG;change
     0≤(-1)*w.b+(-1)*w.a-(-1)*w.b at sE;omega
  · exfalso;change ((-1)*w.b+0*w.a-0*w.b)<((-1)*w.a-0*w.b)∧_ at hj;omega
  · exfalso;rcases hj with ⟨sG,sE⟩;change 0*w.b+(-1)*w.a-(-1)*w.b<0*w.a-(-1)*w.b at sG;change
     0≤0*w.b+(-1)*w.a-(-1)*w.b at sE;omega
  · exfalso;change (1*w.b+1*w.a-1*w.b)<(1*w.a-1*w.b)∧_ at hj;omega
 have Dg:UO j=UO i:=by
  calc UO j=(UO j*↑ui⁻¹)*(ui:UN):=by
        rw[mul_assoc,Y4,mul_one]
    _=UO i:=by rw[hk,EJ,show UO 0=1 from rfl,one_mul,EG]
 fin_cases j<;>fin_cases i<;>first | rfl | (exfalso;cases Dg)
private def Pm (z:UN):UN :=if hz:z=0 then 0 else UO (Fm hz).choose*z
private lemma PM {z:UN}(hz:z≠0) : FG (Pm z)∧∃i:e7,Pm z=UO i*z:=by
 simp only[Pm,dif_neg hz];exact⟨(Fm hz).choose_spec.1,_,rfl⟩
private lemma Pf {z:UN}(hc:FG z):Pm z=z:=by
 have hz:z≠0:=λh=>by subst h;exact lt_irrefl (0:ℤ) hc.1
 rcases PM hz with ⟨SX,i,hi⟩
 have h0:(0:e7)=i :=(Fm hz).unique (by show FG (UO 0*z);rwa[show UO 0=1 from rfl,one_mul]) (hi▸SX)
 rw[hi,←h0,show UO 0=1 from rfl,one_mul]
private lemma Pl {x y:UN}(hx:x≠0)(hy:y≠0) : Pm x=Pm y↔∃i:e7,x=UO i*y:=by
 constructor
 · intro h
   rcases PM hx with ⟨_,i,hi⟩
   rcases PM hy with ⟨_,j,hj⟩
   rcases (Pq (UO i)).mpr ((UT _).mpr ⟨i,rfl⟩) with ⟨ui,EG⟩
   have NA:x=(↑ui⁻¹*UO j)*y:=by
    calc x=↑ui⁻¹*(UO i*x):=by rw[←mul_assoc,←EG,Y4,one_mul]
      _=(↑ui⁻¹*UO j)*y:=by rw[←hi,h,hj,mul_assoc]
   have hn:US (↑ui⁻¹*UO j)=1:=by rw[P0,(Pq _).mp (ui⁻¹).isUnit,(UT _).mpr ⟨j,rfl⟩,one_mul]
   rcases (UT _).mp hn with ⟨k,hk⟩
   exact⟨k,NA.trans (by rw[hk])⟩
 · rintro⟨i,rfl⟩
   rcases PM hx with ⟨tD,j,hj⟩
   have hn:US (UO j*UO i)=1:=by rw[P0,(UT _).mpr ⟨j,rfl⟩,(UT _).mpr ⟨i,rfl⟩,one_mul]
   rcases (UT _).mp hn with ⟨k,hk⟩
   rw[←mul_assoc,hk] at hj;rcases PM hy with ⟨hcy,m,hm⟩
   have hkm:k=m:=(Fm hy).unique (hj▸tD) (hm▸hcy);rw[hj,hm,hkm]
private def P6:UN →+* ℂ where
 toFun x:=(x.a:ℂ)+(x.b:ℂ)*Pg
 map_zero':=by change ((0:ℤ):ℂ)+((0:ℤ):ℂ)*Pg=0;simp
 map_one':=by change ((1:ℤ):ℂ)+((0:ℤ):ℂ)*Pg=1;simp
 map_add' x y:=by change ((x.a+y.a:ℤ):ℂ)+((x.b+y.b:ℤ):ℂ)*Pg=_;push_cast;ring
 map_mul' x y:=by
  change ((x.a*y.a-x.b*y.b:ℤ):ℂ) +((x.a*y.b+x.b*y.a-x.b*y.b:ℤ):ℂ)*Pg=_;push_cast
  linear_combination -(x.b:ℂ)*(y.b:ℂ)*FP
private lemma jY (x:UN):P6 (UV x)=starRingEnd ℂ (P6 x):=by
 change ((x.a-x.b:ℤ):ℂ)+((-x.b:ℤ):ℂ)*Pg =starRingEnd ℂ ((x.a:ℂ)+(x.b:ℂ)*Pg);apply Yd
 · simp[Pg];ring
 · simp[Pg]
private def PI (z:UN):ℤ :=if (z.a+z.b)%3=1 then 1 else if (z.a+z.b)%3=2 then -1 else 0
private lemma Cw (x y:UN):PI (x*y)=PI x*PI y:=by
 have DO:((x*y).a+(x*y).b)%3=((x.a+x.b)*(y.a+y.b))%3:=by
  change (x.a*y.a-x.b*y.b+(x.a*y.b+x.b*y.a-x.b*y.b))%3=_
  have:x.a*y.a-x.b*y.b+(x.a*y.b+x.b*y.a-x.b*y.b) =(x.a+x.b)*(y.a+y.b)-3*(x.b*y.b):=by ring
  rw[this];omega
 unfold PI;rw[DO,XR];have RF:=Jc (x.a+x.b) (by norm_num:(3:ℤ)≠0)
 have LU:=Ju (x.a+x.b) (by norm_num:(0:ℤ)<3);have MV:=Jc (y.a+y.b) (by norm_num:(3:ℤ)≠0)
 have CS:=Ju (y.a+y.b) (by norm_num:(0:ℤ)<3);set rx:=(x.a+x.b)%3;set ry:=(y.a+y.b)%3
 have hxc:rx=0∨rx=1∨rx=2:=by omega
 have hyc:ry=0∨ry=1∨ry=2:=by omega
 rcases hxc with hx | hx | hx<;>rcases hyc with hy | hy | hy<;>rw[hx,hy]<;>norm_num
private def UP:UN →+* Fp2 where
 toFun z:=⟨z.a,z.b⟩
 map_zero':=Fp2.ext (Zl) (Zl)
 map_one':=Fp2.ext (Vr) (Zl)
 map_add' x y:=Fp2.ext (by change ((x.a+y.a:ℤ):aI)=_;push_cast;rfl)
  (by change ((x.b+y.b:ℤ):aI)=_;push_cast;rfl)
 map_mul' x y:=Fp2.ext (by change ((x.a*y.a-x.b*y.b:ℤ):aI)=_;push_cast;rfl)
  (by change ((x.a*y.b+x.b*y.a-x.b*y.b:ℤ):aI)=_;push_cast;rfl)
private lemma RA:(⟨0,1⟩:Fp2)^941=⟨-1,-1⟩:=by
 have Lk:(⟨0,1⟩:Fp2)^2=⟨-1,-1⟩ :=Fp2.ext (by change (0:aI)*0-1*1 = -1;ring)
   (by change (0:aI)*1+1*0-1*1 = -1;ring)
 have Te:(⟨0,1⟩:Fp2)^3=1:=by
  rw[pow_succ,Lk]
  exact Fp2.ext (by change (-1:aI)*0-(-1)*1=1;ring) (by change (-1:aI)*1+(-1)*0-(-1)*1=0;ring)
 calc (⟨0,1⟩:Fp2)^941=((⟨0,1⟩:Fp2)^3)^313*(⟨0,1⟩:Fp2)^2:=by rw[←pow_mul,←pow_add]
   _=⟨-1,-1⟩:=by rw[Te,one_pow,one_mul,Lk]
private lemma Pv (z:UN) : UP (UV z)=(UP z)^941:=by
 have k6:UP z=(z.a:Fp2)+(z.b:Fp2)*⟨0,1⟩ :=Fp2.ext (by change (z.a:aI)=z.a+(z.b*0-0*1);ring)
   (by change (z.b:aI)=0+(z.b*1+0*0-0*1);ring)
 have L8:∀n:ℤ,(n:Fp2)^941=(n:Fp2):=λn=>by
  have Nu:∀k:ℕ,(n:Fp2)^k=⟨(n:aI)^k,0⟩:=λk=>by
   induction k with
   | zero=>rfl
   | succ k ih =>
     rw[pow_succ,ih]
     exact Fp2.ext (by change (n:aI)^k*n-0*0=_;ring) (by change (n:aI)^k*0+0*n-0*0=0;ring)
  rw[Nu 941];exact Fp2.ext (GA _) rfl
 rw[k6,add_pow_char,mul_pow,L8 z.a,L8 z.b,RA]
 exact Fp2.ext (by change ((z.a-z.b:ℤ):aI)=z.a+(z.b*(-1)-0*(-1));push_cast;ring)
  (by change ((-z.b:ℤ):aI)=0+(z.b*(-1)+0*(-1)-0*(-1));push_cast;ring)
private lemma PA (x:Fp2)(hx:x≠0) : ∃! i:e7,x^737900=UP (UO i):=by
 have Hh:Vb Fp2=941^2:=by
  let eFp2:Fp2≃aI×aI:=⟨λz=>(z.a,z.b),λp=>⟨p.1,p.2⟩,λ_=>rfl,λ_=>rfl⟩;rw[Z3 eFp2,VI,Vj,sq]
 have cT:x^885480=1:=by
  have Hn:∀z:Fp2,z≠0->IsUnit z:=λz hz=>by
   obtain⟨w,hw⟩:=(Finite.injective_iff_surjective.mp (mul_right_injective₀ hz)) 1
   exact⟨⟨z,w,hw,mul_comm w z▸hw⟩,rfl⟩
  classical
  let aH:Option Fp2ˣ≃Fp2 :={
    toFun:=λo=>Option.casesOn o 0 YI
    invFun:=λz => if hz:z=0 then none else some (Hn z hz).unit
    left_inv:=λo=>by cases o with
     | none=>simp
     | some u=>simp[u.ne_zero]
    right_inv:=λz=>by by_cases hz:z=0<;>simp[hz]}
  have:Finite Fp2ˣ:=Finite.of_injective some (Option.some_injective Fp2ˣ)
  let ftU:Fintype Fp2ˣ:=UB Fp2ˣ;have w7 : @Vb Fp2ˣ ftU=885480:=by
   have hc : @Vb (Option Fp2ˣ) (@instFintypeOption _ ftU)=941^2 :=
    (@Z3 _ _ (@instFintypeOption _ ftU) _ aH).trans Hh
   rw[@U6 _ ftU] at hc;omega
  let ux:Fp2ˣ:=(Hn x hx).unit;have hpu:ux^885480=1:=by rw[←w7];exact @pow_card_eq_one _ _ ftU ux
  exact aT YI hpu
 set y:Fp2:=x^737900;have hy6:y^6=1:=by
  calc y^6=(x^885480)^5:=by dsimp[y];rw[←pow_mul,←pow_mul]
    _=1:=by rw[cT,one_pow]
 have NL:(y-UP (UO 0))*(y-UP (UO 1)) *(y-UP (UO 2))*(y-UP (UO 3)) *(y-UP (UO 4))*(y-UP (UO 5))=0:=by
  let w:Fp2:=⟨0,1⟩
  have Lk:w^2+w+1=0 :=Fp2.ext (by change (0:aI)*0-1*1+0+1=0;ring)
    (by change (0:aI)*1+1*0-1*1+1+0=0;ring)
  have MH:UP (UO 0)=1:=rfl;have N5:UP (UO 1)=w:=rfl
  have Ss:UP (UO 2) = -1-w :=Fp2.ext (by change ((-1:ℤ):aI) = -1-0;simp)
    (by change ((-1:ℤ):aI) = -0-1;simp)
  have CZ:UP (UO 3) = -1 :=Fp2.ext (by change ((-1:ℤ):aI) = -1;simp)
    (by change ((0:ℤ):aI) = -0;simp)
  have vP:UP (UO 4) = -w :=Fp2.ext (by change ((0:ℤ):aI) = -0;simp)
    (by change ((-1:ℤ):aI) = -1;simp)
  have hu5:UP (UO 5)=1+w :=Fp2.ext (by change ((1:ℤ):aI)=1+0;simp) (by change ((1:ℤ):aI)=0+1;simp)
  rw[MH,N5,Ss,CZ,vP,hu5];have hf1:(y-1)*(y-w)*(y-(-1-w))=y^3-1:=by linear_combination (1-y)*Lk
  have dB:(y - -1)*(y - -w)*(y-(1+w))=y^3+1:=by linear_combination -(1+y)*Lk
  calc (y-1)*(y-w)*(y-(-1-w))*(y - -1)*(y - -w)*(y-(1+w))
      = ((y-1)*(y-w)*(y-(-1-w)))*((y - -1)*(y - -w)*(y-(1+w))):=by ring
    _=y^6-1:=by rw[hf1,dB];ring
    _=0:=sub_eq_zero.mpr hy6
 have Ci:∀i j:e7,UP (UO i)=UP (UO j)->i=j:=by
  have RP:(1:aI)≠0:=Q0g;have EC:(2:aI)≠0:=(Jn 2 941).not.mpr (by norm_num)
  intro i j gS;have ha:=aT Fp2.a gS
  have hb:=aT Fp2.b gS;fin_cases i<;>fin_cases j<;>simp only[UP,UO,VB,VF,ZA,Vr,Zl,YE] at ha hb
  all_goals first | rfl | exact Q04 ha RP | exact Q04 ha.symm RP |
   exact Q04 hb RP | exact Q04 hb.symm RP |
   exact Q04 (show (1:aI)=0 by linear_combination ha) RP |
   exact Q04 (show (1:aI)=0 by linear_combination -ha) RP |
   exact Q04 (show (1:aI)=0 by linear_combination hb) RP |
   exact Q04 (show (1:aI)=0 by linear_combination -hb) RP |
   exact Q04 (show (2:aI)=0 by linear_combination ha) EC |
   exact Q04 (show (2:aI)=0 by linear_combination -ha) EC |
   exact Q04 (show (2:aI)=0 by linear_combination hb) EC |
   exact Q04 (show (2:aI)=0 by linear_combination -hb) EC
 have yK:∃i:e7,y=UP (UO i):=by
  rcases mul_eq_zero.mp NL with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact⟨0,sub_eq_zero.mp h⟩
          · exact⟨1,sub_eq_zero.mp h⟩
        · exact⟨2,sub_eq_zero.mp h⟩
      · exact⟨3,sub_eq_zero.mp h⟩
    · exact⟨4,sub_eq_zero.mp h⟩
  · exact⟨5,sub_eq_zero.mp h⟩
 rcases yK with ⟨i,hi⟩
 exact⟨i,hi,λj hj=>Ci j i (hj.symm.trans hi)⟩
private def UY (x:Fp2):UN :=if hx:x=0 then 0 else UO (PA x hx).choose
private lemma FU {x:Fp2}(hx:x≠0) : UP (UY x)=x^737900∧∃i:e7,UY x=UO i:=by
 simp only[UY,dif_neg hx];exact⟨(PA x hx).choose_spec.1.symm,_,rfl⟩
private lemma FE (x y:Fp2):UY (x*y)=UY x*UY y:=by
 by_cases hx:x=0
 · simp[UY,hx]
 by_cases hy:y=0
 · simp[UY,hy]
 have NA:x*y≠0:=aY hx hy;obtain⟨h1,i,hi⟩:=FU hx;obtain⟨h2,j,hj⟩:=FU hy
 have hn:US (UO i*UO j)=1:=by rw[P0,(UT _).mpr ⟨i,rfl⟩,(UT _).mpr ⟨j,rfl⟩,one_mul]
 obtain⟨k,hk⟩:=(UT _).mp hn;have fO:(x*y)^737900=UP (UO k):=by rw[←hk,map_mul,←hi,←hj,h1,h2,mul_pow]
 have yA:(PA (x*y) NA).choose=k :=(PA (x*y) NA).unique (PA (x*y) NA).choose_spec.1 fO
 conv_lhs=>simp only[UY,dif_neg NA]
 rw[yA,←hk,←hi,←hj]
private lemma Fb (n:ℤ)(hn:(n:aI)≠0) : UY (n:Fp2)=1:=by
 have hx:(n:Fp2)≠0:=λh=>hn (aT Fp2.a h)
 have Rz:(n:Fp2)^940=1:=by
  have Nu:∀k:ℕ,(n:Fp2)^k=⟨(n:aI)^k,0⟩:=λk=>by
   induction k with
   | zero=>rfl
   | succ k ih =>
     rw[pow_succ,ih]
     exact Fp2.ext (by change (n:aI)^k*n-0*0=_;ring) (by change (n:aI)^k*0+0*n-0*0=0;ring)
  rw[Nu 940];exact Fp2.ext (Ks hn) rfl
 have wW:(n:Fp2)^737900=UP (UO 0):=by
  calc (n:Fp2)^737900=((n:Fp2)^940)^785:=by rw[←pow_mul]
    _=1:=by rw[Rz,one_pow]
    _=UP (UO 0):=rfl
 simp only[UY,dif_neg hx];rw[←(PA _ hx).unique wW (PA _ hx).choose_spec.1];rfl
private lemma RR (z:UN) : UY (UP (UV z))=UV (UY (UP z)):=by
 by_cases hz:UP z=0
 · have Cz:UP (UV z)=0:=by rw[Pv,hz,zero_pow (by norm_num)]
   simp only[UY,dif_pos hz,dif_pos Cz];rfl
 · have Cz:UP (UV z)≠0:=by
    rw[Pv];exact aZ 941 hz
   obtain⟨h1,i,hi⟩:=FU hz
   have hci:∃k:e7,UV (UO i)=UO k :=(UT _).mp (by rw[PR];exact(UT _).mpr ⟨i,rfl⟩)
   rcases hci with ⟨k,hk⟩
   have Nu:(UP (UV z))^737900=UP (UO k):=by rw[←hk,Pv,Pv,←pow_mul,mul_comm,pow_mul,←h1,hi]
   have yA:(PA (UP (UV z)) Cz).choose=k :=(PA _ Cz).unique (PA _ Cz).choose_spec.1 Nu
   rw[hi,hk,←yA];simp only[UY,dif_neg Cz]
private def PD (z:UN):UN :=(PI z:UN)*UY (UP z)
private def HD (z:UN):ℂ:=P6 (PD z)
private lemma Ns (x y:UN):PD (x*y)=PD x*PD y:=by simp only[PD,Cw,map_mul,FE,Kq];ring
private lemma T9 (x y:UN):HD (x*y)=HD x*HD y:=by simp only[HD,Ns,map_mul]
private lemma MA (i:e7):PD (UO i)*UO i=1:=by
 have vE:UY (UP (UO 1))=UO 2:=by
  have hx:UP (UO 1)≠0:=λh=>Q0g (aT Fp2.b h)
  have Te:(UP (UO 1))^3=1:=by
   have Lk:(UP (UO 1))^2=⟨-1,-1⟩ :=Fp2.ext (by change (0:aI)*0-1*1 = -1;ring)
     (by change (0:aI)*1+1*0-1*1 = -1;ring)
   rw[pow_succ,Lk]
   exact Fp2.ext (by change (-1:aI)*0-(-1)*1=1;ring) (by change (-1:aI)*1+(-1)*0-(-1)*1=0;ring)
  have hp:(UP (UO 1))^737900=UP (UO 2):=by
   calc (UP (UO 1))^737900 =
         ((UP (UO 1))^3)^245966*(UP (UO 1))^2:=by rw[←pow_mul,←pow_add]
     _=UP (UO 2):=by
       rw[Te,one_pow,one_mul]
       exact Fp2.ext (by change (0:aI)*0-1*1=((-1:ℤ):aI);simp)
         (by change (0:aI)*1+1*0-1*1=((-1:ℤ):aI);simp)
  simp only[UY,dif_neg hx];rw[←(PA _ hx).unique hp (PA _ hx).choose_spec.1]
 have zB:UY (UP (UO 3))=1 :=Fb (-1) (by simp);have N5:PD (UO 1)*UO 1=1:=by
  have he:PI (UO 1)=1:=by norm_num[PI,UO]
  rw[PD,he,vE];exact UN.ext (by norm_num[UO];rfl) (by norm_num[UO];rfl)
 have CZ:PD (UO 3)*UO 3=1:=by
  have he:PI (UO 3) = -1:=by norm_num[PI,UO]
  rw[PD,he,zB];exact UN.ext (by change (-1:ℤ)*(-1)-0=1;norm_num) (by rfl)
 have MS:∀x y:UN,PD x*x=1->PD y*y=1->PD (x*y)*(x*y)=1:=λx y hx hy=>by
  rw[Ns,show PD x*PD y*(x*y) =(PD x*x)*(PD y*y) by ring,hx,hy,one_mul]
 fin_cases i
 · simpa[show UO 0=UO 3*UO 3 from rfl] using MS _ _ CZ CZ
 · exact N5
 · simpa[show UO 2=UO 1*UO 1 from rfl] using MS _ _ N5 N5
 · exact CZ
 · simpa[show UO 4=UO 3*UO 1 from rfl] using MS _ _ CZ N5
 · simpa[show UO 5=UO 3*(UO 1*UO 1) from rfl] using MS _ _ CZ (MS _ _ N5 N5)
private def Dv (z:UN):UN:=PD z*z
private lemma Hl (x y:UN):Dv (x*y)=Dv x*Dv y:=by simp only[Dv,Ns];ring
private lemma HQ (i:e7):Dv (UO i)=1:=MA i
private lemma RC {z:UN}(hz:z≠0):Dv (Pm z)=Dv z:=by
 rcases PM hz with ⟨_,i,hi⟩
 rw[hi,Hl,HQ,one_mul]
private def Ph (n:ℕ):Finset UN :=KE (λp:ℤ×ℤ=>(⟨p.1,p.2⟩:UN)) (Jk (λp:ℤ×ℤ=>p.1^2-p.1*p.2+p.2^2=(n:ℤ))
   (Jd (-2*(n:ℤ)) (2*(n:ℤ)) ×ˢ Jd (-2*(n:ℤ)) (2*(n:ℤ))))
private lemma UX {n:ℕ}{z:UN} : z∈Ph n↔US z=(n:ℤ):=by
 simp only[Ph,JE,QY,Jm,Jy];constructor
 · rintro⟨⟨a,b⟩,⟨_,h⟩,rfl⟩;exact h
 · intro h
   refine⟨(z.a,z.b),⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,h⟩,rfl⟩
   all_goals
    have h4:(2*z.a-z.b)^2+3*z.b^2=4*(n:ℤ):=by unfold US at h;linarith
    nlinarith [eP (2*z.a-z.b),eP z.b,eP (z.b-1),eP (z.b+1),eP (z.a-1),eP (z.a+1)]
private def Pr (n:ℕ):Finset UN :=Jk FG (Ph n)
private def Hu (n:ℕ):UN :=if n=0 then 0 else ∑z∈Pr n,Dv z
private def F0 (n:ℕ):ℂ :=if n=0 then 0 else(1/6:ℂ)*∑z∈Ph n,HD z*P6 z
private lemma DA (n:ℕ):F0 n=P6 (Hu n):=by
 rcases Q00 n 0 with rfl | hn
 · simp[F0,Hu]
 simp only[F0,Hu,if_neg hn,map_sum];have HA:(∑z∈Ph n,HD z*P6 z) =6*∑w∈Pr n,P6 (Dv w):=by
  have TS:(∑p∈(J2:Finset (e7)) ×ˢ Pr n,P6 (Dv (UO p.1*p.2)))=∑z∈Ph n,P6 (Dv z):=by
   refine Kd (λp _=>UO p.1*p.2) (λ⟨i,w⟩ hw=>?_)
    (λ⟨i1,w1⟩ Nd ⟨i2,w2⟩ Lk Dg=>?_) (λz hz=>?_) (λ_ _=>rfl)
   · have uH:=UX.mp (QY.mp (Jm.mp hw).2).1
     rw[UX,P0,(UT _).mpr ⟨i,rfl⟩,one_mul,uH]
   · have NV:=(QY.mp (Jm.mp Nd).2).2
     have jN:=(QY.mp (Jm.mp Lk).2).2;have vF:w1≠0:=λh=>by rw[h] at NV;exact(lt_irrefl (0:ℤ)) NV.1
     have rH:w2≠0:=λh=>by rw[h] at jN;exact(lt_irrefl (0:ℤ)) jN.1
     have uS:UO i1*w1≠0:=aY (λh=>by have:=(UT _).mpr ⟨i1,rfl⟩;simp[h,P7] at this) vF
     have rR:UO i2*w2≠0:=Dg▸uS;have Td:w1=w2:=by
      have h1:Pm (UO i1*w1)=w1 :=((Pl uS vF).mpr ⟨i1,rfl⟩).trans (Pf NV)
      have h2:Pm (UO i2*w2)=w2 :=((Pl rR rH).mpr ⟨i2,rfl⟩).trans (Pf jN);rw[←h1,←h2,Dg]
     subst Td;have CW:UO i1=UO i2:=aX vF Dg;refine Zy ?_ rfl
     fin_cases i1<;>fin_cases i2<;>first | rfl | (exfalso;cases CW)
   · have TQ:=UX.mp hz
     have CA:z≠0:=λh=>by simp[h,P7,eq_comm,hn] at TQ
     rcases PM CA with ⟨hcz,i,hi⟩
     have y5:Pm z∈Pr n:=QY.mpr ⟨UX.mpr (by
       rw[hi,P0,(UT _).mpr ⟨i,rfl⟩,one_mul,TQ]),hcz⟩
     rcases (Pq (UO i)).mpr ((UT _).mpr ⟨i,rfl⟩) with
      ⟨ui,EG⟩
     rcases (UT (↑ui⁻¹ : UN)).mp ((Pq _).mp (ui⁻¹).isUnit) with ⟨j,hj⟩
     refine⟨(j,Pm z),Jm.mpr ⟨J5 _,y5⟩,?_⟩
     rw[hi,←mul_assoc,←hj,←EG,Y4,one_mul]
  have Nj:(∑p∈(J2:Finset (e7)) ×ˢ Pr n,P6 (Dv (UO p.1*p.2)))=6*∑w∈Pr n,P6 (Dv w):=by
   simp_rw[Hl,HQ,one_mul,Yc,JC,JW,Zm];norm_num
  rw[←Nj,TS];exact QT rfl λz _=>by simp[Dv,HD]
 rw[HA];ring
private lemma Fw {Y:ℕ}(Qp:KN Y){z:UN} (DB:(Y:ℤ)∣US z) :
  ∃ π:UN,Prime π∧π∣z∧(US π=(Y:ℤ)∨US π=(Y:ℤ)^2):=by
 by_cases Dq:∃ π:UN,US π=(Y:ℤ)
 · rcases Dq with ⟨π,hπ⟩
   have hπ_prime:Prime π:=Fq (by
    rw[hπ];exact_mod_cast Qp.one_lt) λd ⟨c,hc⟩=>by
    have hm:=aT US hc;rw[hπ,P0] at hm
    have Rw:(US d).natAbs∣Y:=⟨(US c).natAbs,by
     have Tw:=JA (P3 d);have SX:=JA (P3 c)
     exact VS.inj (by simp only[V3,Vp,Tw,SX,hm])⟩
    rcases Qp.eq_one_or_self_of_dvd _ Rw with h1 | pD
    · left;have:=JA (P3 d);omega
    · right;have:=JA (P3 d);omega
   have hπc_prime:Prime (UV π):=Fq (by
    rw[PR,hπ];exact_mod_cast Qp.one_lt) λd ⟨c,hc⟩=>by
    have hm:=aT US hc;rw[PR,hπ,P0] at hm
    have Rw:(US d).natAbs∣Y:=⟨(US c).natAbs,by
     have Tw:=JA (P3 d);have SX:=JA (P3 c)
     exact VS.inj (by simp only[V3,Vp,Tw,SX,hm])⟩
    rcases Qp.eq_one_or_self_of_dvd _ Rw with h1 | pD
    · left;have:=JA (P3 d);omega
    · right;rw[PR];have:=JA (P3 d);omega
   have M8:π∣z*UV z:=by
    rcases DB with ⟨k,hk⟩
    refine⟨UV π*(k:UN),?_⟩
    rw[Pu,hk,←mul_assoc,Pu,hπ];push_cast;rfl
   rcases hπ_prime.dvd_or_dvd M8 with h1 | h2
   · exact⟨π,hπ_prime,h1,Or.inl hπ⟩
   · refine⟨UV π,hπc_prime,?_,Or.inl (by rw[PR,hπ])⟩
     rcases h2 with ⟨c,hc⟩
     exact⟨UV c,by rw[←Hb z,hc,map_mul]⟩
 · have hℓ_norm:US (Y:UN)=(Y:ℤ)^2:=by
    change (Y:ℤ)^2-(Y:ℤ)*0+0^2=(Y:ℤ)^2;ring
   have hℓ_prime:Prime (Y:UN):=Fq (by
    rw[hℓ_norm];nlinarith [show (2:ℤ)≤Y by exact_mod_cast Qp.two_le]) λd ⟨c,hc⟩=>by
    have hm:=aT US hc;rw[hℓ_norm,P0] at hm
    have Rw:(US d).natAbs∣Y^2:=⟨(US c).natAbs,by
     have Tw:=JA (P3 d);have SX:=JA (P3 c)
     exact VS.inj (by
      simp only[V3,WO,Vp,Tw,SX,hm])⟩
    obtain⟨j,hj,sD⟩:=(Ze Qp).mp Rw
    have yM:US d=((Y^j:ℕ):ℤ):=by have:=JA (P3 d);rw[sD] at this;exact this.symm
    interval_cases j
    · left;simpa using yM
    · exfalso;exact Dq ⟨d,by simpa using yM⟩
    · right;simpa[hℓ_norm] using yM
   have M8:(Y:UN)∣z*UV z:=by
    rcases DB with ⟨k,hk⟩
    exact⟨(k:UN),by rw[Pu,hk];push_cast;rfl⟩
   rcases hℓ_prime.dvd_or_dvd M8 with h1 | h2
   · exact⟨(Y:UN),hℓ_prime,h1,Or.inr hℓ_norm⟩
   · refine⟨(Y:UN),hℓ_prime,?_,Or.inr hℓ_norm⟩
     rcases h2 with ⟨c,hc⟩
     exact⟨UV c,by
      rw[←Hb z,hc,map_mul]
      congr 1⟩
private lemma Hk:∀(m n:ℕ),0<m->0<n->KB m n->∀z:UN,US z=(m*n:ℤ)->∃! p:UN×UN,p.1∈Pr m∧p.2∈Pr n ∧
    Pm (p.1*p.2)=Pm z:=by
 intro m;induction m using ZB with
 | h m ih =>
   intro n hm hn D6 z hz
   have CA:z≠0:=λh=>by
    rw[h,P7] at hz
    exact(aY hm.ne' hn.ne') (VS.inj (by
     simp only[V3,Vp];exact hz.symm))
   have yK:∃x y:UN,US x=(m:ℤ)∧US y=(n:ℤ)∧x*y=z:=by
    by_cases RK:m=1
    · subst RK;exact⟨1,z,rfl,by simpa using hz,one_mul z⟩
    · obtain⟨Y,Qp,Qs⟩:=Zj RK
      obtain⟨π,hπ_prime,⟨w,rfl⟩,Qj⟩:=Fw Qp (eY (Ve.mpr Qs) ⟨(n:ℤ),hz⟩);rw[P0] at hz
      have hℓ_not_n:¬(Y∣n):=λQt =>
       Qp.not_dvd_one (D6.gcd_eq_one▸Nat.dvd_gcd Qs Qt)
      rcases Qj with hπ1 | Qf
      · rcases Qs with ⟨m',rfl⟩
        have fI:0<m':=by nlinarith [Qp.pos]
        have Lj:US w=(m'*n:ℤ):=by
         rw[hπ1] at hz;push_cast at hz ⊢;exact aW (Jp.mpr Qp.ne_zero) (by linarith)
        obtain⟨p,⟨RG,Nv,xN⟩,_⟩ :=
         ih m' (by nlinarith [Qp.one_lt]) n fI hn (D6.coprime_dvd_left ⟨Y,mul_comm _ _⟩) w Lj
        have AB:=UX.mp (QY.mp RG).1;have AA:=UX.mp (QY.mp Nv).1
        have SH:p.1≠0:=λh=>by simp[h,P7,eq_comm,fI.ne'] at AB
        have C5:p.2≠0:=λh=>by simp[h,P7,eq_comm,hn.ne'] at AA
        have LV:w≠0:=λh=>by simp[h] at CA
        rcases (Pl (aY SH C5) LV).mp xN with ⟨i,hi⟩
        rcases (Pq (UO i)).mpr ((UT _).mpr ⟨i,rfl⟩) with
         ⟨ui,EG⟩
        refine⟨π*(↑ui⁻¹*p.1),p.2,?_,AA,?_⟩
        · rw[P0,P0,hπ1,(Pq _).mp (ui⁻¹).isUnit,one_mul,AB];push_cast;ring
        · calc π*(↑ui⁻¹*p.1)*p.2=π*(↑ui⁻¹*(p.1*p.2)):=by ring
           _=π*w:=by rw[hi,←EG,←mul_assoc (↑ui⁻¹ : UN),Y4,one_mul]
      · have hℓ2_mn:(Y:ℤ)^2∣(m:ℤ)*(n:ℤ):=⟨US w,by rw[←Qf];exact hz.symm⟩
        have hℓ2_m:Y^2∣m :=(D6.pow_left 2 |> λ_=>(Nat.Coprime.pow_left 2
          (Qp.coprime_iff_not_dvd.mpr hℓ_not_n)).dvd_of_dvd_mul_right
          (Ve.mp (by simpa using hℓ2_mn)))
        rcases hℓ2_m with ⟨m',rfl⟩
        have fI:0<m':=by nlinarith [Q0m Qp.pos 2]
        have Lj:US w=(m'*n:ℤ):=by
         rw[Qf] at hz;push_cast at hz ⊢;exact aW (aZ 2 (Jp.mpr Qp.ne_zero)) (by linarith)
        obtain⟨p,⟨RG,Nv,xN⟩,_⟩ :=ih m' (by nlinarith [show 1<Y^2 by nlinarith [Qp.two_le]]) n fI hn
          (D6.coprime_dvd_left ⟨Y^2,mul_comm _ _⟩) w Lj
        have AB:=UX.mp (QY.mp RG).1;have AA:=UX.mp (QY.mp Nv).1
        have SH:p.1≠0:=λh=>by simp[h,P7,eq_comm,fI.ne'] at AB
        have C5:p.2≠0:=λh=>by simp[h,P7,eq_comm,hn.ne'] at AA
        have LV:w≠0:=λh=>by simp[h] at CA
        rcases (Pl (aY SH C5) LV).mp xN with ⟨i,hi⟩
        rcases (Pq (UO i)).mpr ((UT _).mpr ⟨i,rfl⟩) with
         ⟨ui,EG⟩
        refine⟨π*(↑ui⁻¹*p.1),p.2,?_,AA,?_⟩
        · rw[P0,P0,Qf,(Pq _).mp (ui⁻¹).isUnit,one_mul,AB];push_cast;ring
        · calc π*(↑ui⁻¹*p.1)*p.2=π*(↑ui⁻¹*(p.1*p.2)):=by ring
           _=π*w:=by rw[hi,←EG,←mul_assoc (↑ui⁻¹ : UN),Y4,one_mul]
   have uN:∀x1 y1 x2 y2:UN,US x1=(m:ℤ)->US y1=(n:ℤ)->US x2=(m:ℤ)->US y2=(n:ℤ)->
     (∃i:e7,x1*y1=UO i*(x2*y2))->
     Pm x1=Pm x2∧Pm y1=Pm y2:=by
    intro x1 y1 x2 y2 LU CS nS gB ⟨i,hi⟩;have yN:x1∣x2:=by
     obtain⟨d,s,t,Ea,t6,t5⟩:=NS x1 x2;rcases t6 with ⟨q1,rfl⟩
     rcases t5 with ⟨q2,rfl⟩
     have pN:US q1=1:=by
      by_contra SO
      have nZ:0<(US q1).natAbs:=Wc.mpr λh=>by
       rw[P0,h,mul_zero] at LU;exact hm.ne' (by exact_mod_cast LU.symm)
      have qR:(US q1).natAbs≠1:=λh=>SO (by
       have:=JA (P3 q1);omega)
      obtain⟨Y,Qp,hℓq⟩:=Zj qR;have hℓ_z:(Y:ℤ)∣US q1:=by
       have:=JA (P3 q1)
       rw[←this];exact Ve.mpr hℓq
      obtain⟨π,Qk,hπq1,Qj⟩:=Fw Qp hℓ_z
      have jK:d≠0:=λh=>by
       simp[h,P7] at LU;exact hm.ne' (by exact_mod_cast LU.symm)
      have qS:q1∣UO i*(q2*y2):=⟨y1,by
       apply aW jK
       symm
       calc d*(q1*y1)=(d*q1)*y1:=by ring
         _=UO i*((d*q2)*y2):=hi
         _=d*(UO i*(q2*y2)):=by ring⟩
      have hπ_prod:π∣UO i*(q2*y2):=eY hπq1 qS
      have hπ_q2y2:π∣q2*y2:=(Qk.dvd_or_dvd hπ_prod).resolve_left λhπu =>
       Qk.not_isUnit (isUnit_of_dvd_unit hπu ((Pq _).mpr ((UT _).mpr ⟨i,rfl⟩)))
      have hπ_not_y2:¬(π∣y2):=λ⟨c,hc⟩=>by
       have CD:=aT US hc;rw[gB,P0] at CD
       have Qt:Y∣n:=Ve.mp (by
        rcases Qj with h1 | h2
        · exact⟨US c,by rw[←h1];exact CD⟩
        · exact⟨(Y:ℤ)*US c,by rw[sq] at h2;rw[CD,h2];ring⟩)
       have Qs:Y∣m:=Ve.mp (eY hℓ_z ⟨US d,by
        rw[P0] at LU;linarith⟩)
       exact Qp.not_dvd_one (D6.gcd_eq_one▸Nat.dvd_gcd Qs Qt)
      have hπ_q2:π∣q2:=(Qk.dvd_or_dvd hπ_q2y2).resolve_right hπ_not_y2;rcases hπq1 with ⟨a1,rfl⟩
      rcases hπ_q2 with ⟨a2,rfl⟩
      have h1:d*1=d*(π*(s*a1+t*a2)):=by rw[mul_one];linear_combination Ea
      exact Qk.not_isUnit (XW _ (aW jK h1).symm)
     rcases (Pq q1).mpr pN with ⟨u1,rfl⟩
     exact⟨↑u1⁻¹*q2,by rw[mul_assoc d (u1:UN),←mul_assoc (u1:UN),VY,one_mul]⟩
    rcases yN with ⟨ux,rN⟩
    have uL:US ux=1:=by
     have:=aT US rN
     rw[nS,P0,LU] at this;exact aW (show (m:ℤ)≠0 by exact_mod_cast hm.ne') (by linarith)
    rcases (UT ux).mp uL with ⟨jx,hjx⟩
    have uE:x1≠0:=λh=>by simp[h,P7,eq_comm,hm.ne'] at LU
    have rD:x2≠0:=λh=>by simp[h,P7,eq_comm,hm.ne'] at nS
    have rA:y1≠0:=λh=>by simp[h,P7,eq_comm,hn.ne'] at CS
    have r9:y2≠0:=λh=>by simp[h,P7,eq_comm,hn.ne'] at gB
    have tD:Pm x1=Pm x2 :=((Pl rD uE).mpr ⟨jx,by rw[rN,hjx,mul_comm]⟩).symm
    have vD:y1=(UO i*ux)*y2:=aW uE (by
     calc x1*y1=UO i*((x1*ux)*y2):=by rw[hi,rN]
       _=x1*((UO i*ux)*y2):=by ring)
    have rM:US (UO i*ux)=1:=by rw[P0,(UT _).mpr ⟨i,rfl⟩,uL,one_mul]
    rcases (UT _).mp rM with ⟨jy,hjy⟩
    exact⟨tD,(Pl rA r9).mpr ⟨jy,vD.trans (by rw[hjy])⟩⟩
   rcases yK with ⟨x,y,nQ,nP,NA⟩
   have RF:x≠0:=λh=>by simp[h,P7,eq_comm,hm.ne'] at nQ
   have MV:y≠0:=λh=>by simp[h,P7,eq_comm,hn.ne'] at nP
   have Lx:Pm x∈Pr m:=by
    rcases PM RF with ⟨hc,i,hi⟩
    exact QY.mpr ⟨UX.mpr (by
     rw[hi,P0,(UT _).mpr ⟨i,rfl⟩,one_mul,nQ]),hc⟩
   have Lw:Pm y∈Pr n:=by
    rcases PM MV with ⟨hc,i,hi⟩
    exact QY.mpr ⟨UX.mpr (by
     rw[hi,P0,(UT _).mpr ⟨i,rfl⟩,one_mul,nP]),hc⟩
   have S5:Pm (Pm x*Pm y)=Pm z:=by
    rcases PM RF with ⟨_,i,hi⟩
    rcases PM MV with ⟨_,j,hj⟩
    have h1:US (UO i*UO j)=1:=by rw[P0,(UT _).mpr ⟨i,rfl⟩,(UT _).mpr ⟨j,rfl⟩,one_mul]
    rcases (UT _).mp h1 with ⟨k,hk⟩
    have Dr:Pm x*Pm y=UO k*z:=by rw[hi,hj,←NA,←hk];ring
    exact(Pl (by rw[Dr];exact aY (λh=>by
     have:=(UT _).mpr ⟨k,rfl⟩;simp[h,P7] at this) CA) CA).mpr ⟨k,Dr⟩
   refine⟨(Pm x,Pm y),⟨Lx,Lw,S5⟩,?_⟩
   rintro⟨a,b⟩ ⟨ha,hb,SY⟩;have Le:=UX.mp (QY.mp ha).1
   have TA:=UX.mp (QY.mp hb).1;have CH:a≠0:=λh=>by simp[h,P7,eq_comm,hm.ne'] at Le
   have Mb:b≠0:=λh=>by simp[h,P7,eq_comm,hn.ne'] at TA
   have dN:=UX.mp (QY.mp Lx).1;have dM:=UX.mp (QY.mp Lw).1
   have tC:Pm x≠0:=λh=>by simp[h,P7,eq_comm,hm.ne'] at dN
   have tB:Pm y≠0:=λh=>by simp[h,P7,eq_comm,hn.ne'] at dM
   have TU:=(Pl (aY CH Mb) (aY tC tB)).mp (SY.trans S5.symm)
   obtain⟨h1,h2⟩:=uN a b (Pm x) (Pm y) Le TA dN dM TU;rw[Pf (QY.mp ha).2,Pf (QY.mp Lx).2] at h1
   rw[Pf (QY.mp hb).2,Pf (QY.mp Lw).2] at h2;exact Zy h1 h2
private lemma Hi:F0 1=1:=by
 rw[DA];have x4:Pr 1={1}:=by
  ext z;simp only[Pr,QY,UX,WP,Kp];constructor
  · rintro⟨h1,hc⟩
    rcases (UT z).mp h1 with ⟨i,rfl⟩
    fin_cases i<;>simp[FG,UO] at hc ⊢
    rfl
  · rintro rfl;exact⟨rfl,by change 0<(1:ℤ)∧(0:ℤ)≤0;omega⟩
 simp only[Hu,Q0g,if_false,x4,ZP,show (1:UN)=UO 0 from rfl,HQ];exact map_one P6
private lemma NR {m n:ℕ}(hm:0<m)(hn:0<n)(D6:KB m n) : F0 (m*n)=F0 m*F0 n:=by
 simp only[DA,←map_mul];congr 1
 simp only[Hu,if_neg hm.ne',if_neg hn.ne',if_neg (aY hm.ne' hn.ne'),Ux,←Zn];symm
 refine Kd (λp _=>Pm (p.1*p.2)) (λ⟨a,b⟩ hp=>?_) (λp1 RG p2 Nv Dg=>?_) (λz hz=>?_) (λ⟨a,b⟩ hp=>?_)
 · have Le:=UX.mp (QY.mp (Jm.mp hp).1).1
   have TA:=UX.mp (QY.mp (Jm.mp hp).2).1
   have wE:a*b≠0:=aY (λh=>by simp[h,P7,eq_comm,hm.ne'] at Le)
    (λh=>by simp[h,P7,eq_comm,hn.ne'] at TA)
   rcases PM wE with ⟨hc,i,hi⟩
   exact QY.mpr ⟨UX.mpr (by
    rw[hi,P0,(UT _).mpr ⟨i,rfl⟩,one_mul,P0,Le,TA];push_cast;rfl),hc⟩
 · rcases Jm.mp RG with ⟨TD,CG⟩
   rcases Jm.mp Nv with ⟨SZ,RN⟩
   have Le:=UX.mp (QY.mp TD).1;have TA:=UX.mp (QY.mp CG).1
   have hz:US (p1.1*p1.2)=(m*n:ℤ):=by rw[P0,Le,TA]
   exact(Hk m n hm hn D6 (p1.1*p1.2) hz).unique ⟨TD,CG,rfl⟩ ⟨SZ,RN,Dg.symm⟩
 · have TQ:=UX.mp (QY.mp hz).1
   have Cz:=(QY.mp hz).2;obtain⟨p,⟨RG,Nv,hpe⟩,_⟩ :=Hk m n hm hn D6 z (by simpa using TQ)
   exact⟨p,Jm.mpr ⟨RG,Nv⟩,hpe.trans (Pf Cz)⟩
 · rcases Jm.mp hp with ⟨ha,hb⟩
   have Le:=UX.mp (QY.mp ha).1;have TA:=UX.mp (QY.mp hb).1
   have wE:a*b≠0:=aY (λh=>by simp[h,P7,eq_comm,hm.ne'] at Le)
    (λh=>by simp[h,P7,eq_comm,hn.ne'] at TA)
   rw[RC wE,Hl]
private lemma Np {Y:ℕ}(Qp:KN Y)(h1:Y%3=1) : ∃ π:UN,US π=(Y:ℤ)∧π.a%3=1∧π.b%3=0:=by
 have:Fact (KN Y):=⟨Qp⟩
 have hℓ_gt3:3<Y:=by have:=Qp.two_le;omega
 obtain⟨g,hg⟩:=IsCyclic.exists_generator (α:=(ZMod Y)ˣ)
 let w:ZMod Y:=((g^((Y-1)/3):(ZMod Y)ˣ):ZMod Y);have Te:w^3=1:=by
  change (((g^((Y-1)/3))^3:(ZMod Y)ˣ):ZMod Y)=1
  rw[←pow_mul,show (Y-1)/3*3=Y-1 by omega,←VP Y,pow_card_eq_one,Gp]
 have Nd:w≠1:=λh=>by
  have hgu:g^((Y-1)/3)=1:=V9 h
  have Nw:orderOf g=Y-1:=by rw[orderOf_eq_card_of_forall_mem_zpowers hg,Vd,VP]
  have L6:=Zi (by omega) (Nw▸orderOf_dvd_of_pow_eq_one hgu);omega
 have Lk:w^2+w+1=0 :=(mul_eq_zero.mp (show (w-1)*(w^2+w+1)=0 by
   linear_combination Te)).resolve_left (sub_ne_zero.mpr Nd)
 have Cg:(Y:ℤ)∣US ⟨(w.val:ℤ),-1⟩:=by
  have h0:(((US ⟨(w.val:ℤ),-1⟩:ℤ):ZMod Y))=0:=by
   change (((w.val:ℤ)^2-(w.val:ℤ)*(-1)+(-1)^2:ℤ):ZMod Y)=0;push_cast;rw[Je];linear_combination Lk
  exact(J1 _ Y).mp h0
 obtain⟨QG,s,t,Ea,SW,EK⟩:=NS ⟨(w.val:ℤ),-1⟩ (Y:UN);have AE:US QG=(Y:ℤ):=by
  have hℓ_dvd_nd:(Y:ℤ)∣US QG:=by
   refine(J1 _ Y).mp ?_
   obtain⟨k,hk⟩:=Cg
   have hcℓ:UV (Y:UN)=(Y:UN) :=UN.ext (by change (Y:ℤ)-0=Y;ring) (by change -(0:ℤ)=0;ring)
   have hmc:(QG*UV QG) =(US s*US ⟨(w.val:ℤ),-1⟩:UN) +(Y:UN)*(s*⟨(w.val:ℤ),-1⟩*UV t +
      t*(UV s*UV ⟨(w.val:ℤ),-1⟩) +
      (Y:UN)*(t*UV t)):=by
    rw[Ea,map_add,map_mul,map_mul,hcℓ]
    calc _=(s*UV s)*(⟨(w.val:ℤ),-1⟩*UV ⟨(w.val:ℤ),-1⟩) +
        (Y:UN)*(s*⟨(w.val:ℤ),-1⟩*UV t +
          t*(UV s*UV ⟨(w.val:ℤ),-1⟩) +
          (Y:UN)*(t*UV t)):=by ring
      _=_:=by rw[Pu,Pu]
   rw[Pu] at hmc;have ha:=aT UN.a hmc
   set u:=s*⟨(w.val:ℤ),-1⟩*UV t +t*(UV s*UV ⟨(w.val:ℤ),-1⟩)+(Y:UN)*(t*UV t)
   have bL:US QG=US s*US ⟨(w.val:ℤ),-1⟩+(Y:ℤ)*u.a:=by
    have hlu:((Y:UN)*u).a=(Y:ℤ)*u.a:=by change (Y:ℤ)*u.a-0*u.b=_;ring
    rw[←Kq] at ha;change US QG=US s*US ⟨(w.val:ℤ),-1⟩+((Y:UN)*u).a at ha;linarith
   rw[bL,hk];simp
  have hℓ2n:US (Y:UN)=(Y:ℤ)^2:=by change (Y:ℤ)^2-(Y:ℤ)*0+0^2=_;ring
  rcases EK with ⟨q,hq⟩
  have gG:=aT US hq;rw[hℓ2n,P0] at gG;have xX:US QG<(Y:ℤ)^2:=by
   by_contra sQ
   have qU:0<US q:=lt_of_le_of_ne (P3 q) λh0=>by
    rw[←h0,mul_zero] at gG;nlinarith [show (2:ℤ)≤Y by exact_mod_cast Qp.two_le]
   have Ao:US q=1:=by nlinarith [show (0:ℤ)<(Y:ℤ)^2 by positivity]
   rcases (Pq q).mpr Ao with ⟨uq,rfl⟩
   rcases SW with ⟨r,hr⟩
   have hℓ_dvd1:(Y:UN)∣⟨(w.val:ℤ),-1⟩ :=⟨↑uq⁻¹*r,by rw[hr,hq,mul_assoc QG (uq:UN),
     ←mul_assoc (uq:UN),VY,one_mul]⟩
   rcases hℓ_dvd1 with ⟨r2,Am⟩
   have hbr:(-1:ℤ)=(Y:ℤ)*r2.b:=by
    have:=aT UN.b Am
    change -1=(Y:ℤ)*r2.b+0*r2.a-0*r2.b at this;linarith
   have u6:((1:ℕ):ℤ)=(Y:ℤ)*(-r2.b):=by push_cast;linarith
   exact Qp.not_dvd_one (Ve.mp ⟨-r2.b,u6⟩)
  rcases hℓ_dvd_nd with ⟨k,hk⟩
  have Ms:0<k:=by
   have Ch:0<US QG:=lt_of_le_of_ne (P3 QG) λh0=>by
    rw[←h0,zero_mul] at gG;nlinarith [show (2:ℤ)≤Y by exact_mod_cast Qp.two_le]
   nlinarith
  have yB:k.natAbs∣Y:=⟨(US q).natAbs,VS.inj (by
   have h1:=JA Ms.le;have h2:=JA (P3 q)
   have h3:(Y:ℤ)=k*US q:=aW (show (Y:ℤ)≠0 by exact_mod_cast Qp.ne_zero) (by rw[hk] at gG;linarith)
   simp only[V3,Vp,h1,h2,←h3])⟩
  rcases Qp.eq_one_or_self_of_dvd _ yB with gR | hkℓ
  · have:k=1:=by have:=JA Ms.le;omega
    rw[hk,this,mul_one]
  · exfalso
    have:k=(Y:ℤ):=by have:=JA Ms.le;omega
    rw[hk,this] at xX;nlinarith
 have f8:(QG.a^2-QG.a*QG.b+QG.b^2)%3=1:=by change US QG%3=1;rw[AE];omega
 have dC:∃i:e7,(UO i*QG).a%3=1∧(UO i*QG).b%3=0:=by
  have CH:=Jc QG.a (by norm_num:(3:ℤ)≠0);have TD:=Ju QG.a (by norm_num:(0:ℤ)<3)
  have Mb:=Jc QG.b (by norm_num:(3:ℤ)≠0);have CG:=Ju QG.b (by norm_num:(0:ℤ)<3)
  have hr:(QG.a%3=1∧QG.b%3=0)∨(QG.a%3=2∧QG.b%3=0) ∨(QG.a%3=0∧QG.b%3=1)∨(QG.a%3=0∧QG.b%3=2) ∨
    (QG.a%3=1∧QG.b%3=1)∨(QG.a%3=2∧QG.b%3=2):=by
   set ra:ℤ:=QG.a%3;set rb:ℤ:=QG.b%3;set qa:ℤ:=QG.a/3;set qb:ℤ:=QG.b/3
   have mC:QG.a=3*qa+ra:=(Js QG.a 3).symm;have mB:QG.b=3*qb+rb:=(Js QG.b 3).symm
   have nX:(ra*ra-ra*rb+rb*rb)%3=1:=by
    have he:QG.a^2-QG.a*QG.b+QG.b^2=(ra*ra-ra*rb+rb*rb) +3*(3*qa^2+2*qa*ra-3*qa*qb-qa*rb-qb*ra +
       3*qb^2+2*qb*rb):=by rw[mC,mB];ring
    rw[he] at f8;omega
   interval_cases ra<;>interval_cases rb<;>omega
  rcases hr with h | h | h | h | h | h
  · exact⟨0,by change (1*QG.a-0*QG.b)%3=1∧(1*QG.b+0*QG.a-0*QG.b)%3=0;omega⟩
  · exact⟨3,by change ((-1)*QG.a-0*QG.b)%3=1∧((-1)*QG.b+0*QG.a-0*QG.b)%3=0;omega⟩
  · exact⟨2,by change ((-1)*QG.a-(-1)*QG.b)%3=1∧((-1)*QG.b+(-1)*QG.a-(-1)*QG.b)%3=0;omega⟩
  · exact⟨5,by change (1*QG.a-1*QG.b)%3=1∧(1*QG.b+1*QG.a-1*QG.b)%3=0;omega⟩
  · exact⟨4,by change (0*QG.a-(-1)*QG.b)%3=1∧(0*QG.b+(-1)*QG.a-(-1)*QG.b)%3=0;omega⟩
  · exact⟨1,by change (0*QG.a-1*QG.b)%3=1∧(0*QG.b+1*QG.a-1*QG.b)%3=0;omega⟩
 rcases dC with ⟨i,hia,hib⟩
 exact⟨UO i*QG,by
  rw[P0,(UT _).mpr ⟨i,rfl⟩,one_mul,AE],hia,hib⟩
private lemma Ny {Y:ℕ}[Fact (KN Y)](Qp:KN Y) (NP:Y≠941) (π:UN) (Qj:US π=(Y:ℤ))
  (Pj:ZMod Y->UN) (jM:Pj 0=0)
  (He:Pj (-1)=1) (Ma:∀x:ZMod Y,Pj x^2=UV (Pj x))
  (PT:∀x y:ZMod Y,Pj (x*y)=Pj x*Pj y)
  (Fp:∀x:ZMod Y,x≠0->Pj x*UV (Pj x)=1)
  (Di:∑x:ZMod Y,UV (Pj x)=0)
  (Sk:(∑x:ZMod Y,Pj x*Pj (1-x)) = -π) :
  UP (Pj 941)=(UP π)^295160:=by
 let J:UN:=∑x:ZMod Y,Pj x*Pj (1-x);change J = -π at Sk;let A:=AddMonoidAlgebra Fp2 (ZMod Y)
 let eA:ZMod Y->A:=λt=>AddMonoidAlgebra.single t (1:Fp2)
 let cA:Fp2 →+* A:=AddMonoidAlgebra.singleZeroRingHom;have E6:eA 0=1:=AddMonoidAlgebra.one_def.symm
 have Tv:∀s t:ZMod Y,eA s*eA t=eA (s+t):=λs t=>by
  change AddMonoidAlgebra.single s (1:Fp2)*AddMonoidAlgebra.single t 1=_
  rw[AddMonoidAlgebra.single_mul_single,one_mul]
 let N_elt:A:=∑t:ZMod Y,eA t
 have dE:∀s:ZMod Y,eA s*N_elt=N_elt:=λs=>by
  dsimp[N_elt];rw[J6];exact K8 (s + ·) (Equiv.addLeft s).bijective _ _ λt=>Tv s t
 let I_N:Ideal A:=KR {N_elt};let Q:=A ⧸ I_N;let mkQ:A →+* Q:=Ideal.Quotient.mk I_N
 have vY:∑t:ZMod Y,mkQ (eA t)=0:=by rw[←map_sum];exact Ideal.Quotient.eq_zero_iff_mem.mpr (ZN rfl)
 have Tz:KF (mkQ.comp cA):=by
  intro x y NA;have Rr:cA (x-y)∈I_N:=by
   rw[←Ideal.Quotient.eq_zero_iff_mem];change (mkQ.comp cA) (x-y)=0;rw[map_sub,sub_eq_zero];exact NA
  rw[JY] at Rr;rcases Rr with ⟨f,hf⟩
  have C9:∀(t:ZMod Y) (g:A),(eA (-t)*g).coeff 0=g.coeff t:=λt g=>by
   dsimp only[eA]
   rw[show (0:ZMod Y) = -t+t from(neg_add_cancel t).symm,
    AddMonoidAlgebra.coeff_single_mul_add,one_mul]
  have w3:∀t:ZMod Y,(N_elt*f).coeff t=(N_elt*f).coeff 0:=λt=>by
   rw[←C9 t (N_elt*f),←mul_assoc,dE]
  have h0:=aT (λg:A=>g.coeff 0) hf;have NW:=aT (λg:A=>g.coeff 1) hf
  have R6:(cA (x-y)).coeff 0=x-y:=Finsupp.single_eq_same
  have NV:(cA (x-y)).coeff 1=0:=Finsupp.single_eq_of_ne Q0g;rw[R6] at h0;rw[NV,w3 1,←h0] at NW
  exact sub_eq_zero.mp NW.symm
 have:CharP Q 941 :=⟨λn=>by
   rw[←map_natCast (mkQ.comp cA),←map_zero (mkQ.comp cA),Tz.eq_iff,CharP.cast_eq_zero_iff Fp2 941]⟩
 let QP:ZMod Y->Q:=λt=>mkQ (eA t)
 have hψQ_add:∀s t:ZMod Y,QP (s+t)=QP s*QP t:=λs t=>by
  simp[QP,←map_mul,Tv]
 have hψQ_0:QP 0=1:=by simp[QP,E6]
 have hψQ_orth:∀s:ZMod Y,∑t:ZMod Y,QP (s*t) = if s=0 then(Y:Q) else 0:=by
  intro s;split_ifs with hs
  · simp[hs,hψQ_0]
  · exact(K8 (s * ·) (V5 s hs).bijective _ _ λ_=>rfl).trans vY
 let ι:Fp2 →+* Q:=mkQ.comp cA;let gQ:Q:=∑t:ZMod Y,ι (UP (Pj t))*QP t
 let gbQ:Q:=∑t:ZMod Y,ι (UP (UV (Pj t)))*QP t;have jE:gQ*gbQ=ι (Y:Fp2):=by
  have nV:∀x y:ZMod Y,(ι (UP (Pj x))*QP x)*(ι (UP (UV (Pj y)))*QP y) =
    ι (UP (Pj x*UV (Pj y)))*QP (x+y):=λx y=>by
   rw[mul_mul_mul_comm,←hψQ_add,←map_mul ι,←map_mul UP]
  dsimp[gQ,gbQ];rw[Jx];simp_rw[J6,nV];rw[←Jo _ _ (J5 (0:ZMod Y))]
  simp only[jM,zero_mul,map_zero,GX,zero_add]
  have Dd:(∑x∈J2.erase (0:ZMod Y),∑y:ZMod Y,ι (UP (Pj x*UV (Pj y)))*QP (x+y)) =
    ∑u:ZMod Y,ι (UP (UV (Pj u))) *∑x∈J2.erase (0:ZMod Y),QP ((1+u)*x):=by
   have he:∀x∈J2.erase (0:ZMod Y),(∑y:ZMod Y,ι (UP (Pj x*UV (Pj y)))*QP (x+y)) =
     ∑u:ZMod Y,ι (UP (UV (Pj u)))*QP ((1+u)*x):=λx hx=>by
    have RF:x≠0:=Ja hx;refine(K8 (· * x) (WB x RF).bijective _ _ λu=>?_).symm
    rw[PT,map_mul UV,show Pj x*(UV (Pj u)*UV (Pj x)) =(Pj x*UV (Pj x))*UV (Pj u) by ring,
     Fp x RF,one_mul,
     show x+u*x=(1+u)*x by ring]
   rw[QT rfl he,JX];exact QT rfl λu _=>(J6 _ _ _).symm
  rw[Dd]
  have D4:∀u:ZMod Y,ι (UP (UV (Pj u))) *(∑x∈J2.erase (0:ZMod Y),QP ((1+u)*x)) =
    if u = -1 then((Y:Q)-1) else -ι (UP (UV (Pj u))):=λu=>by
   have ha:=Jo J2 (λx:ZMod Y=>QP ((1+u)*x)) (J5 (0:ZMod Y));rw[mul_zero,hψQ_0,hψQ_orth (1+u)] at ha
   by_cases hu:u = -1
   · subst hu;rw[if_pos (by ring)] at ha
     rw[if_pos rfl,He,map_one,map_one,map_one,one_mul];exact eq_sub_of_add_eq' ha
   · have h1u:1+u≠0:=λh=>hu (by linear_combination h)
     rw[if_neg h1u] at ha
     have kZ:(∑x∈J2.erase (0:ZMod Y),QP ((1+u)*x)) = -1:=by linear_combination ha
     rw[if_neg hu,kZ];ring
  rw[QT rfl (λu _=>D4 u),←Jo _ _ (J5 (-1:ZMod Y)),if_pos rfl]
  have hr:(∑x∈J2.erase (-1:ZMod Y),(if x = -1 then(Y:Q)-1 else -ι (UP (UV (Pj x)))))=1:=by
   rw[QT rfl (λx hx=>if_neg (Ja hx)),Ys]
   have hs:∑x:ZMod Y,ι (UP (UV (Pj x)))=0:=by rw[←map_sum,←map_sum,Di,map_zero,map_zero]
   rw[←Jo _ _ (J5 (-1:ZMod Y)),He,
    map_one,map_one,map_one] at hs
   linear_combination -hs
  rw[hr,map_natCast];ring
 have fX:gQ^2=ι (UP J)*gbQ:=by
  rw[sq];dsimp[gQ,gbQ];rw[Jx]
  have rZ:∀x y:ZMod Y,(ι (UP (Pj x))*QP x)*(ι (UP (Pj y))*QP y) =
    ι (UP (Pj (x*y)))*QP (x+y):=λx y=>by
   rw[mul_mul_mul_comm,←hψQ_add,←map_mul ι,←map_mul UP,←PT]
  simp_rw[J6,rZ]
  have sP:(∑x:ZMod Y,∑y:ZMod Y,ι (UP (Pj (x*y)))*QP (x+y)) =
    ∑s:ZMod Y,(∑x:ZMod Y,ι (UP (Pj (x*(s-x)))))*QP s:=by
   have he:∀x:ZMod Y,(∑y:ZMod Y,ι (UP (Pj (x*y)))*QP (x+y)) =
     ∑s:ZMod Y,ι (UP (Pj (x*(s-x))))*QP s:=λx =>
    (K8 (· - x) (Equiv.subRight x).bijective _ _ λs=>by
     rw[show x+(s-x)=s by ring]).symm
   rw[QT rfl (λx _=>he x),JX];exact QT rfl λs _=>(Jx _ _ _).symm
  rw[sP];refine QT rfl λs _=>?_
  rw[←mul_assoc,←map_mul,←map_mul];congr 1;by_cases hs:s=0
  · subst hs;simp only[zero_sub,jM,map_zero,mul_zero]
    rw[←map_sum,←map_sum];have h0:∑x:ZMod Y,Pj (x * -x)=0:=by
     have:∀x:ZMod Y,Pj (x * -x)=UV (Pj x):=λx=>by
      rw[show x * -x = -1*(x*x) by ring,PT,He,one_mul,PT,←sq,Ma]
     simp_rw[this];exact Di
    rw[h0,map_zero,map_zero]
  · rw[←map_sum,←map_sum];congr 2
    rw[←(K8 (· * s) (WB s hs).bijective _ _ λu=>rfl)];dsimp[J];rw[Jx];refine QT rfl λu _=>?_
    rw[show u*s*(s-u*s)=(s*s)*(u*(1-u)) by ring,PT,PT,PT,←sq,Ma];ring
 have zO:gQ^3=ι (-(Y:Fp2)*UP π):=by
  calc gQ^3=gQ^2*gQ:=by ring
    _=ι (UP J)*(gQ*gbQ):=by rw[fX];ring
    _=ι (-(Y:Fp2)*UP π):=by
      rw[jE,Sk,←map_mul,map_neg];congr 1;ring
 have zN:gQ^941=ι (UP (Pj 941))*gbQ:=by
  dsimp[gQ,gbQ];rw[sum_pow_char]
  have D4:∀t:ZMod Y,(ι (UP (Pj t))*QP t)^941 =ι (UP (UV (Pj t)))*QP (941*t):=λt=>by
   rw[mul_pow,←map_pow,←Pv];refine aT (ι (UP (UV (Pj t))) * ·) ?_
   have hp:∀k:ℕ,(QP t)^k=QP ((k:ZMod Y)*t):=λk=>by
    induction k with
    | zero=>simp[hψQ_0]
    | succ k ih=>rw[pow_succ,ih,←hψQ_add];congr 1;push_cast;ring
   simpa using hp 941
  rw[QT rfl (λt _=>D4 t),J6]
  have TG:(941:ZMod Y)≠0:=(Jn 941 Y).not.mpr λhd =>
   NP ((JF Qp Py).mp hd)
  refine K8 (941 * ·) (V5 (941:ZMod Y) TG).bijective _ _ λt=>?_
  rw[←mul_assoc,←map_mul ι,←map_mul UP,PT,map_mul UV,←mul_assoc,Fp 941 TG,one_mul]
 have N2:UP (Pj 941)=(UP π)^295160:=by
  have wT:gQ^942=ι ((Y:Fp2)*UP (Pj 941)):=by
   calc gQ^942=gQ^941*gQ:=pow_succ gQ 941
     _=ι (UP (Pj 941))*(gQ*gbQ):=by rw[zN,mul_assoc,mul_comm gbQ gQ]
     _=ι ((Y:Fp2)*UP (Pj 941)):=by rw[jE,←map_mul,mul_comm]
  have hℓ_fp2:(Y:Fp2)=(UP π)^942:=by
   have:(Y:UN)=π*UV π:=by rw[Pu,Qj];rfl
   calc (Y:Fp2)=UP (Y:UN):=by simp
     _=UP π*(UP π)^941:=by rw[this,map_mul,Pv]
     _=(UP π)^942:=(pow_succ' (UP π) 941).symm
  have wS:gQ^942=ι ((Y:Fp2)*(UP π)^295160):=by
   calc gQ^942=(gQ^3)^314:=by rw[←pow_mul]
     _=ι ((-(Y:Fp2)*UP π)^314):=by rw[zO,map_pow]
     _=ι ((Y:Fp2)*(UP π)^295160):=by
       apply aT ι
       have E4:(-(Y:Fp2)*UP π)^314=(Y:Fp2)^314*(UP π)^314:=by
         rw[neg_mul,Even.neg_pow ⟨157,by norm_num⟩,mul_pow]
       rw[E4]
       calc (Y:Fp2)^314*(UP π)^314
           = (UP π)^(942*314+314):=by rw[hℓ_fp2,←pow_mul,←pow_add]
         _=(UP π)^(942+295160):=by norm_num
         _=(Y:Fp2)*(UP π)^295160:=by rw[pow_add,hℓ_fp2]
  have Dg:=Tz (wT.symm.trans wS)
  have hℓ_ne0:(Y:Fp2)≠0:=λh0 =>
   ((Jn Y 941).not.mpr λhd =>
    NP ((JF Py Qp).mp hd).symm)
    (aT Fp2.a h0)
  exact aW hℓ_ne0 Dg
 exact N2
private lemma MT {Y:ℕ}(Qp:KN Y)(h1:Y%3=1)(NP:Y≠941)
  {π:UN} (Qj:US π=(Y:ℤ)) (hπa:π.a%3=1) (hπb:π.b%3=0) :
  ((Dk Y:ℤ):ℂ)=P6 (Dv π+Dv (UV π)):=by
 have:Fact (KN Y):=⟨Qp⟩
 have hℓ_gt3:3<Y:=by have:=Qp.two_le;omega
 have hℓ_odd:Y%2=1:=Qp.eq_two_or_odd.resolve_left (by omega);let m:ℕ:=(Y-1)/3
 have m7:3*m=Y-1:=by omega
 have z9:Even m:=⟨(Y-1)/6,by omega⟩;have Dx:0<m:=by omega
 have hπb_ne:(π.b:ZMod Y)≠0:=λMb=>by
  obtain⟨kb,hkb⟩:=(J1 π.b Y).mp Mb;have sA:(π.a:ZMod Y)^2=0:=by
   have:(((US π:ℤ):ZMod Y))=0:=by rw[Qj];simp
   change (((π.a^2-π.a*π.b+π.b^2:ℤ):ZMod Y))=0 at this
   push_cast at this;rw[Mb] at this;simpa using this
  obtain⟨ka,sB⟩:=(J1 π.a Y).mp (eq_zero_of_pow_eq_zero sA)
  have SU:(Y:ℤ)^2∣(Y:ℤ):=⟨ka^2-ka*kb+kb^2,by
   calc (Y:ℤ)=π.a^2-π.a*π.b+π.b^2:=Qj.symm
     _=(Y:ℤ)^2*(ka^2-ka*kb+kb^2):=by rw[sB,hkb];ring⟩
  rcases SU with ⟨c,hc⟩
  have NV:(Y:ℤ)*c=1 :=aW (show (Y:ℤ)≠0 by exact_mod_cast Qp.ne_zero) (by linarith)
  exact Qp.not_dvd_one (Ve.mp ⟨c,NV.symm⟩)
 let Qy:ZMod Y := -(π.a:ZMod Y)*(π.b:ZMod Y)⁻¹;have hwℓ_sq:Qy^2+Qy+1=0:=by
  have hbi:(π.b:ZMod Y)*(π.b:ZMod Y)⁻¹=1:=mul_inv_cancel₀ hπb_ne
  have CE:(π.a:ZMod Y)^2-(π.a:ZMod Y)*(π.b:ZMod Y)+(π.b:ZMod Y)^2=0:=by
   have:(((US π:ℤ):ZMod Y))=0:=by rw[Qj];simp
   change (((π.a^2-π.a*π.b+π.b^2:ℤ):ZMod Y))=0 at this;push_cast at this;exact this
  apply aX (aZ 2 hπb_ne)
  calc (Qy^2+Qy+1)*(π.b:ZMod Y)^2
      = (Qy*π.b)^2+(Qy*π.b)*π.b+(π.b:ZMod Y)^2:=by ring
    _=(-(π.a:ZMod Y))^2+(-(π.a:ZMod Y))*π.b+(π.b:ZMod Y)^2:=by
        have:Qy*(π.b:ZMod Y) = -(π.a:ZMod Y):=by
          dsimp[Qy];rw[mul_assoc,inv_mul_cancel₀ hπb_ne,mul_one]
        rw[this]
    _=0*(π.b:ZMod Y)^2:=by linear_combination CE
 have Q9:Qy^3=1:=by linear_combination (Qy-1)*hwℓ_sq
 have hwℓ_ne1:Qy≠1:=λh=>by
  rw[h] at hwℓ_sq
  exact((Jn 3 Y).not.mpr (λhd=>by
   have:=Zi (by omega) hd;omega))
   (by change ((3:ℕ):ZMod Y)=0;linear_combination hwℓ_sq)
 let Nc:UN →+* ZMod Y :={
   toFun:=λz=>(z.a:ZMod Y)+(z.b:ZMod Y)*Qy
   map_zero':=by change ((0:ℤ):ZMod Y)+((0:ℤ):ZMod Y)*Qy=0;simp
   map_one':=by change ((1:ℤ):ZMod Y)+((0:ℤ):ZMod Y)*Qy=1;simp
   map_add':=λx y=>by
    change ((x.a+y.a:ℤ):ZMod Y)+((x.b+y.b:ℤ):ZMod Y)*Qy=_;push_cast;ring
   map_mul':=λx y=>by
    change ((x.a*y.a-x.b*y.b:ℤ):ZMod Y) +((x.a*y.b+x.b*y.a-x.b*y.b:ℤ):ZMod Y)*Qy=_
    push_cast;linear_combination -(x.b:ZMod Y)*(y.b:ZMod Y)*hwℓ_sq}
 have Sc:∀z:UN,Nc z=0->π∣z:=λz hz=>by
  have TU:(z.a:ZMod Y)*(π.b:ZMod Y)-(z.b:ZMod Y)*(π.a:ZMod Y)=0:=by
   have hm:=aT (· * (π.b:ZMod Y)) hz;dsimp[Nc,Qy] at hm
   linear_combination hm+(z.b:ZMod Y)*(π.a:ZMod Y)*mul_inv_cancel₀ hπb_ne
  have mB:(Y:ℤ)∣(z*UV π).b:=by
   refine(J1 _ Y).mp ?_
   change (((z.a*(-π.b)+z.b*(π.a-π.b)-z.b*(-π.b):ℤ):ZMod Y))=0;push_cast;linear_combination -TU
  have mC:(Y:ℤ)∣(z*UV π).a:=by
   refine(J1 _ Y).mp ?_
   change (((z.a*(π.a-π.b)-z.b*(-π.b):ℤ):ZMod Y))=0;push_cast;apply aX hπb_ne
   have CE:(π.a:ZMod Y)^2-(π.a:ZMod Y)*(π.b:ZMod Y)+(π.b:ZMod Y)^2=0:=by
    have:(((US π:ℤ):ZMod Y))=0:=by rw[Qj];simp
    change (((π.a^2-π.a*π.b+π.b^2:ℤ):ZMod Y))=0 at this;push_cast at this;exact this
   linear_combination ((π.a:ZMod Y)-(π.b:ZMod Y))*TU+(z.b:ZMod Y)*CE
  rcases mC with ⟨qa,hqa⟩
  rcases mB with ⟨qb,hqb⟩
  refine⟨⟨qa,qb⟩,?_⟩
  have Qi:UV π≠0:=λh=>by
   have:=PR π;rw[h,P7,Qj] at this
   exact Qp.ne_zero (VS.inj this.symm)
  apply aX Qi
  have h1:z*UV π=(Y:UN)*⟨qa,qb⟩ :=UN.ext (by rw[hqa];change _=(Y:ℤ)*qa-0*qb;ring)
    (by rw[hqb];change _=(Y:ℤ)*qb+0*qa-0*qb;ring)
  have h2:(Y:UN)=π*UV π:=by rw[Pu,Qj];rfl
  rw[h1,h2];ring
 let QR:UN:=⟨0,1⟩;have hωZ_sq:QR^2=⟨-1,-1⟩:=rfl;have Qo:QR^3=1:=rfl
 let Pj:ZMod Y->UN:=λx =>
  if x=0 then 0
  else if x^m=1 then 1
  else if x^m=Qy then QR
  else QR^2
 have TR:∀x:ZMod Y,x≠0->x^m=1∨x^m=Qy∨x^m=Qy^2:=λx hx=>by
  have h3:(x^m)^3=1:=by rw[←pow_mul,mul_comm,m7];exact Ks hx
  have hf:(x^m-1)*(x^m-Qy)*(x^m-Qy^2)=0:=by linear_combination h3+(x^m-(x^m)^2)*hwℓ_sq+(x^m-1)*Q9
  rcases mul_eq_zero.mp hf with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))
 have hwℓ2_ne:Qy^2≠1∧Qy^2≠Qy :=⟨λh=>hwℓ_ne1 (by have:=Q9;rw[pow_succ,h,one_mul] at this;exact this),
  λh=>hwℓ_ne1 (aW (λh0:Qy=0=>by
   rw[h0,zero_pow (by norm_num:3≠0)] at Q9;exact Q0g Q9.symm)
   (by rw[sq] at h;simpa using h))⟩
 have DH:∀x:ZMod Y,Nc (Pj x) = if x=0 then 0 else x^m:=λx=>by
  by_cases hx:x=0
  · simp[Pj,hx]
  rcases TR x hx with h | h | h
  · simp[Pj,hx,h]
  · simp[Pj,hx,h,hwℓ_ne1,Nc,QR]
  · simp[Pj,hx,h,hwℓ2_ne.1,hwℓ2_ne.2,map_pow,Nc,QR]
 have MR:∀u v:UN,(u=1∨u=QR∨u=QR^2)->(v=1∨v=QR∨v=QR^2)->Nc u=Nc v->u=v:=by
  have RK:Nc 1=1:=map_one _;have f5:Nc QR=Qy:=by simp[Nc,QR]
  have z5:Nc (QR^2)=Qy^2:=by rw[map_pow,f5]
  intro u v hu hv LK;rcases hu with rfl | rfl | rfl<;>rcases hv with rfl | rfl | rfl
  all_goals first | rfl | exfalso
  · rw[RK,f5] at LK;exact hwℓ_ne1 LK.symm
  · rw[RK,z5] at LK;exact hwℓ2_ne.1 LK.symm
  · rw[f5,RK] at LK;exact hwℓ_ne1 LK
  · rw[f5,z5] at LK;exact hwℓ2_ne.2 LK.symm
  · rw[z5,RK] at LK;exact hwℓ2_ne.1 LK
  · rw[z5,f5] at LK;exact hwℓ2_ne.2 LK
 have Da:∀x:ZMod Y,x≠0->Pj x=1∨Pj x=QR∨Pj x=QR^2:=λx hx=>by
  dsimp[Pj];rw[if_neg hx];split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
 have PT:∀x y:ZMod Y,Pj (x*y)=Pj x*Pj y:=λx y=>by
  by_cases hx:x=0
  · simp[Pj,hx]
  by_cases hy:y=0
  · simp[Pj,hy]
  have NA:x*y≠0:=aY hx hy;have TZ:Pj x*Pj y=1∨Pj x*Pj y=QR∨Pj x*Pj y=QR^2:=by
   rcases Da x hx with h1 | h1 | h1<;>rcases Da y hy with h2 | h2 | h2 <;>
    rw[h1,h2]
   · exact Or.inl (mul_one 1)
   · exact Or.inr (Or.inl (one_mul QR))
   · exact Or.inr (Or.inr (one_mul _))
   · exact Or.inr (Or.inl (mul_one QR))
   · exact Or.inr (Or.inr (sq QR).symm)
   · exact Or.inl Qo
   · exact Or.inr (Or.inr (mul_one _))
   · exact Or.inl Qo
   · exact Or.inr (Or.inl (by calc QR^2*QR^2=QR^3*QR:=by ring
      _=QR:=by rw[Qo,one_mul]))
  refine MR _ _ (Da _ NA) TZ ?_
  rw[map_mul,DH,DH,DH,if_neg hx,if_neg hy,if_neg NA,mul_pow]
 have Nl:Pj 1=1:=by simp[Pj]
 have He:Pj (-1)=1:=by
  have:(-1:ZMod Y)^m=1:=z9.neg_one_pow
  simp[Pj,this]
 have Fp:∀x:ZMod Y,x≠0->Pj x*UV (Pj x)=1:=λx hx=>by
  rcases Da x hx with h | h | h<;>rw[h]<;>rfl
 have Ma:∀x:ZMod Y,(Pj x)^2=UV (Pj x):=λx=>by
  by_cases hx:x=0
  · simp[Pj,hx]
  · rcases Da x hx with h | h | h<;>rw[h]<;>rfl
 have Ly:∃c:ZMod Y,c≠0∧Pj c≠1:=by
  obtain⟨g,hg⟩:=IsCyclic.exists_generator (α:=(ZMod Y)ˣ);refine⟨(g:ZMod Y),g.ne_zero,λh1=>?_⟩
  have m9:g^m=1:=V9 (by
   have:=DH (g:ZMod Y)
   rw[if_neg g.ne_zero,h1,map_one] at this;exact this.symm)
  have Nw:orderOf g=Y-1:=by rw[orderOf_eq_card_of_forall_mem_zpowers hg,Vd,VP]
  have:=Zi (by omega) (Nw▸orderOf_dvd_of_pow_eq_one m9);omega
 have Nk:∑x:ZMod Y,Pj x=0:=by
  obtain⟨c,R6,NV⟩:=Ly;have Dr:Pj c*∑x:ZMod Y,Pj x=∑x:ZMod Y,Pj x:=by
   rw[J6];simp_rw[←PT];exact K8 (c * ·) (V5 c R6).bijective _ _ λ_=>rfl
  exact(mul_eq_zero.mp (show (Pj c-1)*∑x:ZMod Y,Pj x=0 by
   linear_combination Dr)).resolve_left (sub_ne_zero.mpr NV)
 have Di:∑x:ZMod Y,UV (Pj x)=0:=by rw[←map_sum,Nk,map_zero]
 let J:UN:=∑x:ZMod Y,Pj x*Pj (1-x);have wN:π∣J:=by
  refine Sc J ?_
  simp only[J,map_sum,map_mul,DH]
  have MI:(∑x:ZMod Y,(if x=0 then 0 else x^m) *
    (if 1-x=0 then 0 else(1-x)^m))=∑x:ZMod Y,x^m*(1-x)^m :=
   QT rfl λx _=>by
    by_cases h0:x=0
    · simp[h0,zero_pow Dx.ne']
    by_cases h1x:1-x=0
    · simp[h1x,zero_pow Dx.ne']
    simp[h0,h1x]
  rw[MI]
  have Lt:∀x:ZMod Y,x^m*(1-x)^m =∑j∈QS (m+1),((-1:ZMod Y)^j*(m.choose j:ZMod Y))*x^(m+j) :=λx=>by
    rw[show (1-x:ZMod Y) = -x+1 by ring,add_pow,J6];refine QT rfl λj _=>?_
    rw[one_pow,mul_one,neg_pow,pow_add];ring
  simp_rw[Lt];rw[JX];refine Vx λj hj=>?_
  rw[←J6];have Ar:∑x:ZMod Y,x^(m+j)=0:=by
   have hjlt:j≤m:=XV.mp (QW.mp hj);obtain⟨g,hg⟩:=IsCyclic.exists_generator (α:=(ZMod Y)ˣ)
   have fY:(g:ZMod Y)^(m+j)≠1:=λNW=>by
    have Nw:orderOf g=Y-1:=by rw[orderOf_eq_card_of_forall_mem_zpowers hg,Vd,VP]
    have:=Zi (by omega) (Nw▸orderOf_dvd_of_pow_eq_one (V9 NW));omega
   have kY:(g:ZMod Y)^(m+j)*∑x:ZMod Y,x^(m+j) =∑x:ZMod Y,x^(m+j):=by
    rw[J6];simp_rw[←mul_pow];exact K8 ((g:ZMod Y) * ·) (V5 _ g.ne_zero).bijective _ _ λ_=>rfl
   exact(mul_eq_zero.mp (show ((g:ZMod Y)^(m+j)-1)*∑x:ZMod Y,x^(m+j)=0 by
    linear_combination kY)).resolve_left (sub_ne_zero.mpr fY)
  rw[Ar,mul_zero]
 have kN:US J=(Y:ℤ):=by
  have Dr:J*UV J=(Y:UN):=by
   dsimp[J];rw[map_sum,Jx];simp_rw[J6,map_mul];have h0:∀a:UN,Pj 0*a=0:=λ_=>by simp[Pj]
   have qD:(∑x:ZMod Y,∑y:ZMod Y,Pj x*Pj (1-x)*(UV (Pj y)*UV (Pj (1-y)))) =
     ∑u:ZMod Y,Pj u*∑y∈J2.erase (0:ZMod Y),Pj (1-u*y)*UV (Pj (1-y)):=by
    rw[←Jo _ _ (J5 (0:ZMod Y))];simp only[Pj,if_true,zero_mul,GX,zero_add]
    have RL:∀x∈J2.erase (0:ZMod Y),
      (∑y:ZMod Y,(if x=0 then 0 else if x^m=1 then 1 else if x^m=Qy then QR
       else QR^2)*(if 1-x=0 then 0 else if (1-x)^m=1 then 1
       else if (1-x)^m=Qy then QR else QR^2) *
       (UV (if y=0 then 0 else if y^m=1 then 1 else if y^m=Qy then QR
        else QR^2)*UV (if 1-y=0 then 0 else if (1-y)^m=1 then 1
        else if (1-y)^m=Qy then QR else QR^2))) =
      ∑y∈J2.erase (0:ZMod Y),Pj x*Pj (1-x)*(UV (Pj y)*UV (Pj (1-y))):=λx _=>by
     change (∑y:ZMod Y,Pj x*Pj (1-x) *(UV (Pj y)*UV (Pj (1-y))))=_;rw[←Jo _ _ (J5 (0:ZMod Y))]
     have hz:Pj 0=0:=by simp[Pj]
     rw[hz,map_zero,zero_mul,mul_zero,zero_add]
    rw[QT rfl RL,JX]
    have A6:(∑y∈J2.erase (0:ZMod Y),∑x∈J2.erase (0:ZMod Y),
       Pj x*Pj (1-x)*(UV (Pj y)*UV (Pj (1-y)))) =
      ∑y∈J2.erase (0:ZMod Y),∑u:ZMod Y,Pj u*(Pj (1-u*y)*UV (Pj (1-y))):=by
     refine QT rfl λy hy=>?_
     have MV:y≠0:=Ja hy;rw[←Jo _ _ (J5 (0:ZMod Y)),show Pj 0=0 by simp[Pj],zero_mul,zero_add]
     refine Kd (λx _=>x*y⁻¹) (λx hx=>Jf.mpr ⟨aY (Ja hx) (Q0i MV),J5 _⟩) (λ_ _ _ _ h=>aX (Q0i MV) h)
      (λu hu=>⟨u*y,Jf.mpr ⟨aY (Ja hu) MV,J5 _⟩,by rw[mul_assoc,mul_inv_cancel₀ MV,mul_one]⟩)
      (λx _=>?_)
     rw[inv_mul_cancel_right₀ MV]
     have:Pj (x*y⁻¹)=Pj x*UV (Pj y):=by
      apply aX (show Pj y≠0 by
       intro h;have:=Fp y MV;rw[h,zero_mul] at this;exact Q0h this)
      rw[←PT,inv_mul_cancel_right₀ MV,mul_assoc,mul_comm (UV (Pj y)),Fp y MV,mul_one]
     rw[this];ring
    rw[A6,JX];exact QT rfl λu _=>(J6 _ _ _).symm
   change (∑x:ZMod Y,∑y:ZMod Y,Pj x*Pj (1-x)*(UV (Pj y)*UV (Pj (1-y))))=(Y:UN);rw[qD]
   have D4:∀u:ZMod Y,Pj u*(∑y∈J2.erase (0:ZMod Y),Pj (1-u*y)*UV (Pj (1-y))) =
     if u=0 then 0 else if u=1 then((Y:ℤ)-2:UN)
     else -(Pj u+(Pj u)^2):=λu=>by
    by_cases MH:u=0
    · simp[MH,show Pj 0=0 by simp[Pj]]
    by_cases N5:u=1
    · subst N5;simp only[if_neg Q0g,if_true,Nl,one_mul]
      have jT:(1:ZMod Y)∈J2.erase (0:ZMod Y) :=Jf.mpr ⟨Q0g,J5 _⟩
      rw[←Jo _ _ jT,sub_self,show Pj 0=0 by simp[Pj],zero_mul,zero_add,QT rfl λy hy =>
        Fp (1-y) (sub_ne_zero.mpr (Ja hy).symm),
       JC]
      have hc:((J2.erase (0:ZMod Y)).erase 1).card=Y-2:=by rw[Ka jT,Ka (J5 _),JW,Vj];omega
      rw[hc,nsmul_one];change (((Y-2:ℕ):ℤ):UN)=_;rw[XQ (by omega)];push_cast;rfl
    · simp only[if_neg MH,if_neg N5]
      have nI:(1:ZMod Y)∈J2.erase (0:ZMod Y) :=Jf.mpr ⟨Q0g,J5 _⟩
      rw[←Jo _ _ nI,sub_self,show Pj 0=0 by simp[Pj],
       map_zero,mul_zero,zero_add]
      have HA:(∑y∈(J2.erase (0:ZMod Y)).erase 1,Pj (1-u*y)*UV (Pj (1-y))) = -1-Pj u:=by
       have hs:(∑y∈(J2.erase (0:ZMod Y)).erase 1,Pj (1-u*y)*UV (Pj (1-y))) =
         ∑w∈(J2.erase u).erase 1,Pj w:=by
        refine Kd (λy _=>(1-u*y)*(1-y)⁻¹) (λy hy=>?_) (λy1 CS y2 gB Dg=>?_) (λw hw=>?_) (λy hy=>?_)
        · have CS:y≠1:=Ja hy
          have MV:y≠0:=Ja (VJ hy);have kQ:1-y≠0:=sub_ne_zero.mpr CS.symm
          refine Jf.mpr ⟨λh=>MV (aW (sub_ne_zero.mpr N5)
           (by linear_combination -((mul_inv_eq_one₀ kQ).mp h))),
           Jf.mpr ⟨λh=>N5 (by
            have he:1-u*y=u*(1-y):=by
             calc 1-u*y=((1-u*y)*(1-y)⁻¹)*(1-y) :=
                   (inv_mul_cancel_right₀ kQ _).symm
               _=u*(1-y):=by rw[h]
            exact(sub_eq_zero.mp (show (1:ZMod Y)-u=0 by
             linear_combination he)).symm),
            J5 _⟩⟩
        · have jV:1-y1≠0:=sub_ne_zero.mpr (Ja CS).symm
          have jU:1-y2≠0:=sub_ne_zero.mpr (Ja gB).symm;have h:(1-u*y1)*(1-y2)=(1-u*y2)*(1-y1):=by
           have h0:((1-u*y1)*(1-y1)⁻¹)*(1-y1)*(1-y2) =((1-u*y2)*(1-y2)⁻¹)*(1-y1)*(1-y2) :=
            aT (λz=>z*(1-y1)*(1-y2)) Dg
           rwa[inv_mul_cancel_right₀ jV,mul_right_comm _ (1-y1),inv_mul_cancel_right₀ jU] at h0
          exact aW (sub_ne_zero.mpr (Ne.symm N5)) (by linear_combination h)
        · have Nd:w≠1:=Ja hw
          have Li:w-u≠0:=sub_ne_zero.mpr (Ja (VJ hw));let y:=(w-1)*(w-u)⁻¹
          have kQ:1-y=(1-u)*(w-u)⁻¹:=aX Li (by
           dsimp[y];rw[sub_mul,one_mul,inv_mul_cancel_right₀ Li,inv_mul_cancel_right₀ Li];ring)
          have aA:1-u*y=w*(1-u)*(w-u)⁻¹:=aX Li (by
           dsimp[y];rw[sub_mul,one_mul,mul_assoc u,inv_mul_cancel_right₀ Li,
            inv_mul_cancel_right₀ Li];ring)
          have nH:1-u≠0:=sub_ne_zero.mpr (Ne.symm N5)
          refine⟨y,Jf.mpr ⟨λCS=>(aY nH (Q0i Li)) (by rw[CS,sub_self] at kQ;exact kQ.symm),Jf.mpr
           ⟨λMV=>Nd (sub_eq_zero.mp ((mul_eq_zero.mp MV).resolve_right (Q0i Li))),J5 _⟩⟩,?_⟩
          rw[aA,kQ,mul_inv,inv_inv]
          calc w*(1-u)*(w-u)⁻¹*((1-u)⁻¹*(w-u))
              = w*((1-u)*(1-u)⁻¹)*((w-u)⁻¹*(w-u)):=by ring
            _=w:=by rw[mul_inv_cancel₀ nH,inv_mul_cancel₀ Li,mul_one,mul_one]
        · have kQ:1-y≠0:=sub_ne_zero.mpr (Ja hy).symm
          rw[PT];congr 1;have ht:=PT (1-y) (1-y)⁻¹;rw[mul_inv_cancel₀ kQ,Nl] at ht
          calc UV (Pj (1-y))
              = UV (Pj (1-y))*(Pj (1-y)*Pj (1-y)⁻¹):=by rw[←ht,mul_one]
            _=(Pj (1-y)*UV (Pj (1-y)))*Pj (1-y)⁻¹:=by ring
            _=Pj (1-y)⁻¹:=by rw[Fp _ kQ,one_mul]
       rw[hs];have ED:(1:ZMod Y)∈J2.erase u :=Jf.mpr ⟨Ne.symm N5,J5 _⟩
       have TD:=Jo (J2.erase u) Pj ED;have SZ:=Jo J2 Pj (J5 u)
       rw[Nk,←TD,Nl] at SZ;linear_combination SZ
      rw[HA];ring
   rw[QT rfl (λu _=>D4 u)];have MQ:(∑u:ZMod Y,(Pj u+UV (Pj u)))=0:=by rw[Vl,Nk,Di,add_zero]
   rw[←Jo _ _ (J5 (0:ZMod Y)),←Jo _ _ (Jf.mpr ⟨(Q0g:(1:ZMod Y)≠0),J5 _⟩)] at MQ ⊢
   simp only[if_true,if_neg (Q0g:(1:ZMod Y)≠0),zero_add] at MQ ⊢
   have h0c:Pj 0+UV (Pj 0)=0:=by simp[Pj]
   have aC:Pj 1+UV (Pj 1)=2:=by rw[Nl];rfl
   rw[h0c,zero_add,aC] at MQ
   have Ti:(∑x∈(J2.erase (0:ZMod Y)).erase 1,(if x=0 then 0 else if x=1 then((Y:ℤ)-2:UN)
      else -(Pj x+Pj x^2))) =
     -(∑x∈(J2.erase (0:ZMod Y)).erase 1,(Pj x+UV (Pj x))):=by
    rw[←Ys];refine QT rfl λx hx=>?_
    rw[if_neg (Ja (VJ hx)),if_neg (Ja hx),Ma]
   rw[Ti];linear_combination -MQ
  have:=aT UN.a (Dr.symm.trans (Pu J))
  exact this.symm
 have kO:(3:UN)∣J+1:=by
  have h1w:∀x:ZMod Y,x≠0->(1-QR)∣Pj x-1:=λx hx=>by
   rcases Da x hx with h | h | h<;>rw[h]
   · exact⟨0,by simp⟩
   · exact⟨-1,by ring⟩
   · exact⟨-(1+QR),by ring⟩
  have nD:(3:UN)∣(1-QR)^2:=⟨⟨0,-1⟩,UN.ext (by rfl) (by rfl)⟩
  have A8:(3:UN) ∣ ∑x∈(J2.erase (0:ZMod Y)).erase 1,(Pj x-1)*(Pj (1-x)-1):=by
   refine Finset.dvd_sum λx hx=>?_
   rcases h1w x (Ja (VJ hx)) with ⟨a,ha⟩
   rcases h1w (1-x) (sub_ne_zero.mpr (Ja hx).symm) with ⟨b,hb⟩
   rw[ha,hb,show (1-QR)*a*((1-QR)*b)=(1-QR)^2*(a*b) by ring];exact dvd_mul_of_dvd_left nD _
  have E3:(∑x∈(J2.erase (0:ZMod Y)).erase 1,(Pj x-1)*(Pj (1-x)-1))=J+(Y:UN):=by
   let S:=(J2.erase (0:ZMod Y)).erase 1;have jT:(1:ZMod Y)∈J2.erase (0:ZMod Y) :=Jf.mpr ⟨Q0g,J5 _⟩
   have hSc:S.card=Y-2:=by rw[Ka jT,Ka (J5 _),JW,Vj];omega
   have kZ:∑x∈S,Pj x*Pj (1-x)=J:=by
    dsimp[J]
    rw[←Jo _ _ (J5 (0:ZMod Y)),←Jo _ _ jT,show Pj 0=0 by simp[Pj],sub_self,show Pj 0=0 by simp[Pj]]
    simp[S]
   have x8:∑x∈S,Pj x = -1:=by
    have h:=Nk;rw[←Jo _ _ (J5 (0:ZMod Y)),←Jo _ _ jT,show Pj 0=0 by simp[Pj],Nl,zero_add] at h
    change 1+∑x∈S,Pj x=0 at h;linear_combination h
   have hs3:∑x∈S,Pj (1-x) = -1:=by
    rw[←x8]
    refine Kd (λx _=>1-x) (λx hx=>Jf.mpr ⟨λh=>(Ja (VJ hx)) (by linear_combination -h),
      Jf.mpr ⟨sub_ne_zero.mpr (Ja hx).symm,J5 _⟩⟩)
     (λ_ _ _ _ h=>by linear_combination -h)
     (λy hy=>⟨1-y,Jf.mpr ⟨λh=>(Ja (VJ hy)) (by linear_combination -h),
       Jf.mpr ⟨sub_ne_zero.mpr (Ja hy).symm,J5 _⟩⟩,by ring⟩)
     (λ_ _=>rfl)
   have hs4:∑_x∈S,(1:UN)=((Y:ℤ)-2:UN):=by rw[JC,hSc,nsmul_one,XQ (by omega)];push_cast;rfl
   have HZ:(∑x∈S,(Pj x-1)*(Pj (1-x)-1)) =(∑x∈S,Pj x*Pj (1-x))-(∑x∈S,Pj x)-(∑x∈S,Pj (1-x)) +
     (∑_x∈S,(1:UN)):=by
    simp_rw[←GH,←Vl];exact QT rfl λx _=>by ring
   change (∑x∈S,(Pj x-1)*(Pj (1-x)-1))=J+(Y:UN);rw[HZ,kZ,x8,hs3,hs4];push_cast;ring
  rw[E3] at A8
  have hℓ1:(3:UN)∣((Y:UN)-1) :=⟨(((Y-1)/3:ℕ):UN),
    UN.ext (by change (Y:ℤ)-1=3*(((Y-1)/3:ℕ):ℤ)-0*0;omega)
     (by change (0:ℤ)-0=3*0+0*(((Y-1)/3:ℕ):ℤ)-0*0;omega)⟩
  have jJ:=dvd_sub A8 hℓ1;rwa[show J+(Y:UN)-((Y:UN)-1)=J+1 by ring] at jJ
 have Sk:J = -π:=by
  rcases wN with ⟨u,hu⟩
  have vM:US u=1:=by
   have:=aT US hu;rw[kN,P0,Qj] at this
   exact aW (show (Y:ℤ)≠0 by exact_mod_cast Qp.ne_zero) (by linarith)
  rcases (UT u).mp vM with ⟨i,rfl⟩
  rcases kO with ⟨q,hq⟩
  have EM:((π*UO i).a+1)%3=0:=by
   have:=aT UN.a hq;rw[hu] at this
   change (π*UO i).a+1=3*q.a-0*q.b at this;omega
  have gZ:(π*UO i).b%3=0:=by
   have:=aT UN.b hq;rw[hu] at this
   change (π*UO i).b+0=3*q.b+0*q.a-0*q.b at this;omega
  have hi3:i=3:=by
   fin_cases i
   · exfalso;change (π.a*1-π.b*0+1)%3=0 at EM;omega
   · exfalso;change (π.a*1+π.b*0-π.b*1)%3=0 at gZ;omega
   · exfalso;change (π.a*(-1)+π.b*(-1)-π.b*(-1))%3=0 at gZ;omega
   · rfl
   · exfalso;change (π.a*(-1)+π.b*0-π.b*(-1))%3=0 at gZ;omega
   · exfalso;change (π.a*1+π.b*1-π.b*1)%3=0 at gZ;omega
  rw[hu,hi3,show UO 3 = -1 from rfl,mul_neg,mul_one]
 have N2:UP (Pj 941)=(UP π)^295160 :=Ny Qp NP π Qj Pj (by simp[Pj]) He Ma PT Fp Di Sk
 have hℓ_ne2:Y≠2:=by omega
 have N4:(941:ZMod Y)≠0:=(Jn 941 Y).not.mpr λhd =>
  NP ((JF Qp Py).mp hd)
 have hℓ_ne_941:(Y:aI)≠0:=(Jn Y 941).not.mpr λhd =>
  NP ((JF Py Qp).mp hd).symm
 have nY:legendreSym Y 941=legendreSym 941 Y:=by
  have:=legendreSym.quadratic_reciprocity' hℓ_ne2 (by norm_num:(941:ℕ)≠2)
  have pO:(-1:ℤ)^(Y/2*(941/2))=1 :=Even.neg_one_pow ⟨(Y/2)*235,by omega⟩
  simp only[pO,one_mul] at this;exact this.symm
 have TX:((legendreSym Y 941:ℤ):Fp2)=(UP π)^442740:=by
  rw[nY];have sU:((legendreSym 941 Y:ℤ):aI)=(Y:aI)^470 :=legendreSym.eq_pow 941 Y
  have Au:∀k:ℕ,(Y:Fp2)^k=⟨(Y:aI)^k,0⟩:=λk=>by
   induction k with
   | zero=>rfl
   | succ k ih =>
     rw[pow_succ,ih]
     exact Fp2.ext (by change (Y:aI)^k*Y-0*0=_;ring) (by change (Y:aI)^k*0+0*Y-0*0=0;ring)
  have NW:((legendreSym 941 Y:ℤ):Fp2)=(Y:Fp2)^470:=by rw[Au 470];exact Fp2.ext sU rfl
  have hℓ_fp2:(Y:Fp2)=(UP π)^942:=by
   have:(Y:UN)=π*UV π:=by rw[Pu,Qj];rfl
   calc (Y:Fp2)=UP (Y:UN):=by simp
     _=UP π*(UP π)^941:=by rw[this,map_mul,Pv]
     _=(UP π)^942:=(pow_succ' (UP π) 941).symm
  rw[NW,hℓ_fp2,←pow_mul]
 have Tk:PD π=(legendreSym Y 941:UN)*Pj 941:=by
  have Lu:PI π=1:=by unfold PI;rw[show (π.a+π.b)%3=1 by omega];rfl
  rw[PD,Lu,Vr,one_mul]
  have zC:legendreSym Y 941=1∨legendreSym Y 941 = -1 :=
   legendreSym.eq_one_or_neg_one Y (by simpa using N4)
  have vM:US ((legendreSym Y 941:UN)*Pj 941)=1:=by
   rw[P0];have NW:US (legendreSym Y 941:UN)=1:=by rcases zC with h | h<;>rw[h]<;>rfl
   have nG:US (Pj 941)=1:=by rcases Da 941 N4 with h | h | h<;>rw[h]<;>rfl
   rw[NW,nG,one_mul]
  rcases (UT _).mp vM with ⟨i,hi⟩
  have hπ_fp2_ne:UP π≠0:=λh0=>by
   have:(Y:Fp2)=(UP π)^942:=by
    have ht:(Y:UN)=π*UV π:=by rw[Pu,Qj];rfl
    calc (Y:Fp2)=UP (Y:UN):=by simp
      _=UP π*(UP π)^941:=by rw[ht,map_mul,Pv]
      _=(UP π)^942:=(pow_succ' (UP π) 941).symm
   rw[h0,zero_pow (by norm_num)] at this;exact hℓ_ne_941 (aT Fp2.a this)
  have wW:(UP π)^737900=UP (UO i):=by
   rw[←hi,map_mul,show UP (legendreSym Y 941:UN) =
    ((legendreSym Y 941:ℤ):Fp2) by simp,TX,N2,←pow_add]
  simp only[UY,dif_neg hπ_fp2_ne];rw[←(PA _ hπ_fp2_ne).unique wW (PA _ hπ_fp2_ne).choose_spec.1,←hi]
 have C4:PD (UV π)=(legendreSym Y 941:UN)*UV (Pj 941):=by
  have Lu:PI (UV π)=1:=by
   unfold PI;have RK:((UV π).a+(UV π).b)%3=1:=by change (π.a-π.b + -π.b)%3=1;omega
   simp[RK]
  rw[PD,Lu,Vr,one_mul,RR]
  have:UY (UP π)=(legendreSym Y 941:UN)*Pj 941:=by
   have RL:PI π=1:=by unfold PI;rw[show (π.a+π.b)%3=1 by omega];rfl
   simpa[PD,RL] using Tk
  rw[this,map_mul,show UV (legendreSym Y 941:UN)=(legendreSym Y 941:UN) from map_intCast UV _]
 let NG:ZMod Y->ℤ:=λz=>legendreSym Y z.val
 have Ro:∀z:ZMod Y,NG z =if z=0 then 0 else if eB z then 1 else -1:=λz=>by
  dsimp[NG];by_cases hz:z=0
  · rw[if_pos hz,legendreSym.eq_zero_iff];simp[hz]
  · rw[if_neg hz]
    split_ifs with MY
    · exact(legendreSym.eq_one_iff Y (by simpa using hz)).mpr (by simpa using MY)
    · exact(legendreSym.eq_neg_one_iff Y).mpr (by simpa using MY)
 have Ak:∀x y:ZMod Y,NG (x*y)=NG x*NG y:=λx y=>by
  dsimp[NG];rw[WC,Int.natCast_emod,←U2 Y,Int.natCast_mul,legendreSym.mul]
 have Nm:(2:ZMod Y)≠0:=(Jn 2 Y).not.mpr λhd=>by
  have:=Zi (by norm_num) hd;omega
 have MJ:(4:ZMod Y)≠0:=by rw[show (4:ZMod Y)=2*2 by ring];exact aY Nm Nm
 have kD:Dk Y = -∑x:ZMod Y,NG (4*x^3+941):=by
  unfold Dk;rw[dif_neg Qp.ne_zero]
  have yV:∀x:ZMod Y,((Jk (λy:ZMod Y=>y^2+y=x^3+235) J2).card:ℤ) =1+NG (4*x^3+941):=λx=>by
   set c:ZMod Y:=4*x^3+941
   have Se:∀y:ZMod Y,y^2+y=x^3+235↔(2*y+1)^2=c:=λy =>
    ⟨λh=>by dsimp[c];linear_combination 4*h,
    λh=>aW MJ (by dsimp[c] at h;linear_combination h)⟩
   have Ei:(Jk (λy:ZMod Y=>y^2+y=x^3+235) J2).card =(Jk (λw:ZMod Y=>w^2=c) J2).card:=by
    refine XD (λy _=>2*y+1) (λy hy=>QY.mpr ⟨J5 _,(Se y).mp (QY.mp hy).2⟩)
     (λ_ _ _ _ h=>aW Nm (by linear_combination h))
     (λw hw=>⟨2⁻¹*(w-1),QY.mpr ⟨J5 _,(Se _).mpr (by
       rw[←mul_assoc,mul_inv_cancel₀ Nm,one_mul,sub_add_cancel]
       exact(QY.mp hw).2)⟩,
      by rw[←mul_assoc,mul_inv_cancel₀ Nm,one_mul,sub_add_cancel]⟩)
   rw[Ei,Ro c];by_cases R6:c=0
   · have hf:Jk (λw:ZMod Y=>w^2=c) J2={0}:=by
      ext w;simp[R6]
     rw[if_pos R6,hf,XL];norm_num
   · rw[if_neg R6]
     by_cases MY:eB c
     · rcases MY with ⟨r,hr⟩
       have HS:r≠0:=λh=>R6 (by simp[hr,h])
       have hf:Jk (λw:ZMod Y=>w^2=c) J2={r,-r}:=by ext w;simp[hr,←sq,sq_eq_sq_iff_eq_or_eq_neg]
       have SD:r ≠ -r:=λh=>HS (aW Nm (by linear_combination h))
       rw[if_pos ⟨r,hr⟩,hf,Zt SD];norm_num
     · have hf:Jk (λw:ZMod Y=>w^2=c) J2 = ∅ := by
        ext w;simp only[QY,J5,true_and,YS,iff_false];exact λh=>MY ⟨w,by rw[←h,sq]⟩
       rw[if_neg MY,hf,Ww];norm_num
  have SF:(Jk (λp:ZMod Y×ZMod Y =>
    p.2^2+p.2=p.1^3+(235:ZMod Y)) J2).card =
    ∑x:ZMod Y,(Jk (λy:ZMod Y=>y^2+y=x^3+235) J2).card:=by
   rw[←Finset.univ_product_univ,Gy,Yu,Yc];exact QT rfl λx _=>by rw[←Yu,Gy]
  dsimp only;rw[SF,Nat.cast_sum]
  simp_rw[yV,Vl,JC,JW,Vj];ring
 have Ck:∀u:ZMod Y,(((Jk (λx:ZMod Y=>x^3=u) J2).card:ℤ):UN) =1+Pj u+UV (Pj u):=λu=>by
  by_cases MH:u=0
  · have hf:Jk (λx:ZMod Y=>x^3=u) J2={0}:=by
     ext x;simp[MH]
    rw[hf,XL,MH,show Pj 0=0 by simp[Pj],map_zero];simp
  · by_cases dO:∃r:ZMod Y,r^3=u
    · rcases dO with ⟨r,rfl⟩
      have HS:r≠0:=λh=>MH (by simp[h])
      have hf:Jk (λx:ZMod Y=>x^3=r^3) J2 ={r,r*Qy,r*Qy^2}:=by
       ext x;simp only[QY,J5,true_and,K6,Kp];constructor
       · intro h
         have NL:(x-r)*(x-r*Qy)*(x-r*Qy^2)=0:=by
          linear_combination h+(r^2*x-r*x^2)*hwℓ_sq +(r^2*x-r^3)*Q9
         rcases mul_eq_zero.mp NL with NW | NW
         · rcases mul_eq_zero.mp NW with NW | NW
           · exact Or.inl (sub_eq_zero.mp NW)
           · exact Or.inr (Or.inl (sub_eq_zero.mp NW))
         · exact Or.inr (Or.inr (sub_eq_zero.mp NW))
       · rintro(rfl | rfl | rfl)
         · rfl
         · rw[mul_pow,Q9,mul_one]
         · rw[mul_pow,show (Qy^2)^3=(Qy^3)^2 by ring,Q9,one_pow,mul_one]
      have mF:({r,r*Qy,r*Qy^2}:Finset (ZMod Y)).card=3:=by
       rw[Finset.card_insert_of_notMem,Zt]
       · exact λh=>hwℓ2_ne.2 (aW HS h).symm
       · simp only[K6,Kp,not_or]
         exact⟨λh=>hwℓ_ne1 (aW HS (by simpa using h.symm)),
          λh=>hwℓ2_ne.1 (aW HS (by simpa using h.symm))⟩
      have tE:Pj (r^3)=1:=by
       rw[pow_succ,pow_succ,pow_one,PT,PT];rcases Da r HS with h | h | h<;>rw[h]
       · simp
       · exact Qo
       · calc QR^2*QR^2*QR^2=(QR^3)^2:=by ring
          _=1:=by rw[Qo,one_pow]
      rw[hf,mF,tE];rfl
    · have hf:Jk (λx:ZMod Y=>x^3=u) J2 = ∅ := by
       ext x;simp only[QY,J5,true_and,YS,iff_false];exact λh=>dO ⟨x,h⟩
      have lW:Pj u≠1:=λNW=>dO (by
       obtain⟨g,hg⟩:=IsCyclic.exists_generator (α:=(ZMod Y)ˣ);obtain⟨k,hk⟩:=hg (ZJ u MH)
       have m9:(g:ZMod Y)^m≠1:=λRK=>by
        have Nw:orderOf g=Y-1:=by rw[orderOf_eq_card_of_forall_mem_zpowers hg,Vd,VP]
        have:=Zi (by omega) (Nw▸orderOf_dvd_of_pow_eq_one (V9 RK));omega
       have Nw:orderOf g=Y-1:=by rw[orderOf_eq_card_of_forall_mem_zpowers hg,Vd,VP]
       let kn:ℕ:=(k%((Y-1:ℕ):ℤ)).toNat;have hkn:g^kn=ZJ u MH:=by
        rw[←zpow_natCast,Jh (Jc k (by omega)),←hk];have SU:=Js k ((Y-1:ℕ):ℤ)
        have:g^k=g^(((Y-1:ℕ):ℤ)*(k/((Y-1:ℕ):ℤ)) +k%((Y-1:ℕ):ℤ)):=by rw[SU]
        dsimp only;rw[this,zpow_add,zpow_mul g ((Y-1:ℕ):ℤ),zpow_natCast g (Y-1),←Nw,
         pow_orderOf_eq_one,one_zpow,one_mul]
       have hum:u^m=1:=by have:=DH u;rw[if_neg MH,NW,map_one] at this;exact this.symm
       have DB:Y-1∣kn*m:=by
        rw[←Nw];refine orderOf_dvd_of_pow_eq_one (V9 ?_)
        rw[Xj,pow_mul,show (g:ZMod Y)^kn=u from aT YI hkn,hum,Gp]
       have a4:3∣kn:=by
        rcases DB with ⟨q,hq⟩
        exact⟨q,aX Dx.ne' (by rw[←m7] at hq;linarith)⟩
       rcases a4 with ⟨j,hkj⟩
       exact⟨((g^j:(ZMod Y)ˣ):ZMod Y),by
        rw[←Xj,←pow_mul,mul_comm j 3,←hkj,hkn];rfl⟩)
      rw[hf,Ww];rcases Da u MH with h | h | h
      · exact Q04 h lW
      · rw[h];rfl
      · rw[h];rfl
 have zF:(∑v:ZMod Y,(NG (1-v):UN)*Pj v)=Pj 4*J:=by
  have Dd:(∑v:ZMod Y,(NG (1-v):UN)*Pj v) =Pj 4*∑u:ZMod Y,(NG (1-4*u):UN)*Pj u:=by
   rw[J6];refine(K8 (4 * ·) (V5 4 MJ).bijective _ _ λu=>?_).symm;rw[PT];ring
  rw[Dd];congr 1;dsimp[J]
  have Cl:∀u:ZMod Y,(1+NG (1-4*u):ℤ) =((Jk (λt:ZMod Y=>t*(1-t)=u) J2).card:ℤ):=λu=>by
   have Se:∀t:ZMod Y,t*(1-t)=u↔(1-2*t)^2=1-4*u:=λt =>
    ⟨λh=>by linear_combination -4*h,
    λh=>aW MJ (by linear_combination -h)⟩
   have Cq:(Jk (λt:ZMod Y=>t*(1-t)=u) J2).card =(Jk (λw:ZMod Y=>w^2=1-4*u) J2).card :=
    XD (λt _=>1-2*t) (λt ht=>QY.mpr ⟨J5 _,(Se t).mp (QY.mp ht).2⟩)
     (λ_ _ _ _ h=>aW Nm (by linear_combination -h))
     (λw hw=>⟨2⁻¹*(1-w),QY.mpr ⟨J5 _,(Se _).mpr (by
       rw[←mul_assoc,mul_inv_cancel₀ Nm,one_mul,sub_sub_cancel]
       exact(QY.mp hw).2)⟩,
      by rw[←mul_assoc,mul_inv_cancel₀ Nm,one_mul,sub_sub_cancel]⟩)
   rw[Cq,Ro (1-4*u)];set c:=1-4*u;by_cases R6:c=0
   · rw[if_pos R6,show Jk (λw:ZMod Y=>w^2=c) J2={0} by
      ext w;simp[R6],XL];norm_num
   · rw[if_neg R6]
     by_cases MY:eB c
     · rcases MY with ⟨r,hr⟩
       have HS:r≠0:=λh=>R6 (by simp[hr,h])
       have SD:r ≠ -r:=λh=>HS (aW Nm (by linear_combination h))
       rw[if_pos ⟨r,hr⟩,show Jk (λw:ZMod Y=>w^2=c) J2 =
        {r,-r} by ext w;simp[hr,←sq,sq_eq_sq_iff_eq_or_eq_neg],
        Zt SD];norm_num
     · rw[if_neg MY,show Jk (λw:ZMod Y=>w^2=c) J2 = ∅ by
        ext w;simp only[QY,J5,true_and,YS,iff_false];exact λh=>MY ⟨w,by rw[←h,sq]⟩,Ww];norm_num
  calc (∑u:ZMod Y,(NG (1-4*u):UN)*Pj u)
      = ∑u:ZMod Y,(((1+NG (1-4*u):ℤ):UN)*Pj u):=by
        have:(∑u:ZMod Y,(((1+NG (1-4*u):ℤ):UN)*Pj u)) =
            (∑u:ZMod Y,Pj u)+∑u:ZMod Y,(NG (1-4*u):UN)*Pj u:=by
          rw[←Vl]
          exact QT rfl λu _=>by push_cast;ring
        rw[this,Nk,zero_add]
    _=∑t:ZMod Y,Pj (t*(1-t)):=by
        simp_rw[Cl,JO,←nsmul_eq_mul,←JC]
        have Mu:=KW (s:=(J2:Finset (ZMod Y)))
          (t:=J2) (g:=λt:ZMod Y=>t*(1-t))
          (λ_ _=>J5 _) (λt=>Pj (t*(1-t)))
        exact(QT rfl λu _=>QT rfl λt ht =>
          by rw[(QY.mp ht).2]).trans Mu
    _=∑t:ZMod Y,Pj t*Pj (1-t):=QT rfl λt _=>PT _ _
 have bH:(Dk Y:UN)=Dv π+Dv (UV π):=by
  rw[kD,YE,WR]
  have Lm:(∑x:ZMod Y,(NG (4*x^3+941):UN)) =∑u:ZMod Y,(NG (4*u+941):UN)*(1+Pj u+UV (Pj u)):=by
   have hf:=(KW (s:=J2) (t:=J2) (g:=λx:ZMod Y=>x^3)
    (λ_ _=>J5 _) (λx:ZMod Y=>(NG (4*x^3+941):UN))).symm
   rw[hf];refine QT rfl λu _=>?_
   rw[QT rfl (λx hx=>by rw[(QY.mp hx).2]),JC,nsmul_eq_mul,←JO,Ck u,mul_comm]
  have Aj:∑u:ZMod Y,(NG (4*u+941):UN)=0:=by
   have:∑z:ZMod Y,NG z=0:=by
    have pA:(Jk (λz:ZMod Y=>eB z) (J2.erase (0:ZMod Y))).card=(Y-1)/2:=by
     have SQ:Jk (λz:ZMod Y=>eB z) (J2.erase (0:ZMod Y)) =KE (λx:ZMod Y=>x*x) (J2.erase 0):=by
      ext z;rw[QY,JE];constructor
      · rintro⟨hz,r,hr⟩
        exact⟨r,Jf.mpr ⟨λh0=>(Jf.mp hz).1 (by simp[hr,h0]),J5 _⟩,hr.symm⟩
      · rintro⟨r,hr,hrz⟩
        have HS:=(Jf.mp hr).1;exact⟨Jf.mpr ⟨hrz▸aY HS HS,J5 _⟩,⟨r,hrz.symm⟩⟩
     rw[SQ];have AX:=VG (λx:ZMod Y=>x*x) (J2.erase (0:ZMod Y))
     have Mu:∀y∈KE (λx:ZMod Y=>x*x) (J2.erase 0),(Jk (λx:ZMod Y=>x*x=y) (J2.erase 0)).card=2:=by
      intro y hy;rcases JE.mp hy with ⟨r,hr,rfl⟩
      have HS:r≠0:=Ja hr;have hf:Jk (λx:ZMod Y=>x*x=r*r) (J2.erase 0) ={r,-r}:=by
       ext x;simp only[QY,Jf,J5,and_true,mul_self_eq_mul_self_iff,K6,Kp]
       exact⟨λh=>h.2,λh=>by
        rcases h with rfl | rfl
        · exact⟨HS,Or.inl rfl⟩
        · exact⟨neg_ne_zero.mpr HS,Or.inr rfl⟩⟩
      rw[hf];exact Zt λh=>HS (aW Nm (by linear_combination h))
     rw[QT rfl Mu,JC,smul_eq_mul,Ka (J5 _),JW,Vj] at AX;omega
    have pU:(Jk (λz:ZMod Y=>¬eB z) (J2.erase (0:ZMod Y))).card=(Y-1)/2:=by
     have:=XX (s:=J2.erase (0:ZMod Y)) (λz=>eB z)
     rw[pA,Ka (J5 _),JW,Vj] at this;omega
    simp_rw[Ro]
    rw[←Jo _ _ (J5 (0:ZMod Y)),if_pos rfl,zero_add,QT rfl (λz hz=>if_neg (Ja hz)),
     ←W7 (J2.erase (0:ZMod Y)) (λz=>eB z)]
    rw[QT rfl (λz hz=>if_pos (QY.mp hz).2),QT rfl (λz hz=>if_neg (QY.mp hz).2),JC,JC,pA,pU];simp
   rw[←WR];congr 1
   refine(K8 (λu=>4*u+941) ⟨λa b h=>aW MJ (by linear_combination h),
    λz=>⟨4⁻¹*(z-941),by dsimp;rw[←mul_assoc,mul_inv_cancel₀ MJ,one_mul,
     sub_add_cancel]⟩⟩ _ _ λ_=>rfl).trans this
  have A3:(∑u:ZMod Y,(NG (4*u+941):UN)*Pj u) = -(legendreSym Y 941:UN)*Pj 941*π:=by
   have tG:(∑u:ZMod Y,(NG (4*u+941):UN)*Pj u) =(NG 941:UN)*Pj (-941*4⁻¹) *
      ∑v:ZMod Y,(NG (1-v):UN)*Pj v:=by
    rw[J6]
    refine(K8 (λv => -941*4⁻¹*v) (V5 (-941*4⁻¹) (aY (neg_ne_zero.mpr N4)
      (Q0i MJ))).bijective _ _ λv=>?_).symm
    have he:4*(-941*4⁻¹*v)+941=941*(1-v):=by
     have:(4:ZMod Y)*4⁻¹=1:=mul_inv_cancel₀ MJ
     linear_combination -941*v*this
    rw[he,Ak,PT (-941*4⁻¹) v,Kq];ring
   have qN:NG 941=legendreSym Y 941:=by
    change legendreSym Y ((((941:ℕ):ZMod Y).val:ℕ):ℤ)=_;rw[WU,Int.natCast_emod];exact(U2 Y 941).symm
   have Cp:Pj (-941*4⁻¹)*Pj 4=Pj 941:=by
    rw[←PT,mul_assoc (-941:ZMod Y),inv_mul_cancel₀ MJ,mul_one,
     show (-941:ZMod Y) = -1*941 by ring,PT,He,one_mul]
   rw[tG,zF,Sk,qN,show (legendreSym Y 941:UN)*Pj (-941*4⁻¹)*(Pj 4 * -π) =
     -(legendreSym Y 941:UN)*(Pj (-941*4⁻¹)*Pj 4)*π by ring,Cp]
  have vU:(∑u:ZMod Y,(NG (4*u+941):UN)*UV (Pj u)) = -(legendreSym Y 941:UN)*UV (Pj 941)*UV π:=by
   have hc:=aT UV A3;simp only[map_sum,map_mul,map_neg,map_intCast] at hc;exact hc
  rw[Lm]
  have Dq:(∑u:ZMod Y,(NG (4*u+941):UN) *(1+Pj u+UV (Pj u))) =(∑u:ZMod Y,(NG (4*u+941):UN)) +
    (∑u:ZMod Y,(NG (4*u+941):UN)*Pj u) +
    (∑u:ZMod Y,(NG (4*u+941):UN)*UV (Pj u)):=by
   simp_rw[←Vl];exact QT rfl λ_ _=>by ring
  rw[Dq,Aj,zero_add,A3,vU,Dv,Dv,Tk,C4];ring
 simpa using aT P6 bH
private lemma FC (a q:ℤ)(α β:ℂ) (Nf:α+β=(a:ℂ)) (Dc:α*β=(q:ℂ)) (k:ℕ) : (((VX
   ((1-Kv a*Ku+Kv q*Ku^2:aN ℤ) : PowerSeries ℤ) 1).coeff k:ℤ):ℂ) =
   ∑i∈QS (k+1),α^i*β^(k-i):=by
 set F:PowerSeries ℤ:=VX ((1-Kv a*Ku+Kv q*Ku^2:aN ℤ) : PowerSeries ℤ) 1
 have Dr:((1-Kv a*Ku +Kv q*Ku^2:aN ℤ):PowerSeries ℤ)*F=1 :=YQ _ 1 (by simp)
 set P:PowerSeries ℤ:=((1-Kv a*Ku +Kv q*Ku^2:aN ℤ):PowerSeries ℤ)
 have kK:∀j:ℕ,P.coeff j =(if j=0 then 1 else 0)-a*(if j=1 then 1 else 0) +
   q*(if j=2 then 1 else 0):=λj=>by
  simp only[P,Polynomial.coeff_coe,Polynomial.coeff_add,Xw,Gi,Xi,GC,Zp];split_ifs<;>omega
 have kL:P.coeff 0=1:=by simp[kK]
 have cF:P.coeff 1 = -a:=by simp[kK]
 have hP2:P.coeff 2=q:=by simp[kK]
 have cE:∀j:ℕ,3≤j->P.coeff j=0:=λj hj=>by
  rw[kK];split_ifs<;>omega
 have h0:F.coeff 0=1:=by have hc:=aT (W2 0) Dr;simpa[Xk,kL] using hc
 have h1:F.coeff 1=a:=by
  have hc:=aT (W2 1) Dr;rw[Xk,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero] at hc
  simp only[ZP,kL,cF,h0,Zz,if_neg Q0g] at hc;linarith
 have Al:∀m:ℕ,F.coeff (m+2)=a*F.coeff (m+1)-q*F.coeff m:=λm=>by
  have hc:=aT (W2 (m+2)) Dr
  rw[Xk,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ] at hc
  rcases m with _ | m'
  · rw[Finset.Nat.antidiagonal_zero] at hc
    simp only[ZP,kL,cF,hP2,Zz,if_neg (by omega:(2:ℕ)≠0)] at hc;linarith
  · rw[Finset.Nat.sum_antidiagonal_succ] at hc
    have A5:(∑p∈Finset.antidiagonal m',P.coeff (p.1+1+1+1)*F.coeff p.2)=0 :=
     Vx λp _=>by rw[cE _ (by omega),zero_mul]
    simp only[A5,add_zero,kL,cF,hP2,Zz,if_neg (by omega:m'+3≠0)] at hc;linarith
 let S:ℕ->ℂ:=λn=>∑i∈QS (n+1),α^i*β^(n-i)
 change ((F.coeff k:ℤ):ℂ)=S k;induction k using ZB with
 | h k ih =>
   rcases k with _ | _ | m
   · simp[S,h0]
   · simp[S,h1,Kk,←Nf,add_comm]
   · rw[Al m,Z2,Kq,Kq,ih (m+1) (by omega),ih m (by omega),←Nf,←Dc]
     have hS1:α*S (m+1)=∑i∈QS (m+2),α^(i+1)*β^(m+1-i):=by
      dsimp[S];rw[J6];exact QT rfl λi _=>by rw[←mul_assoc,←pow_succ']
     have hS2:S (m+2)=β^(m+2)+α*S (m+1):=by
      rw[hS1];dsimp[S];rw[Xy,pow_zero,one_mul,Ud,add_comm];congr 1;exact QT rfl λi _=>by rw[Xo]
     have hS3:β*S (m+1)-α*β*S m=β^(m+2):=by
      have ha:S (m+1)=β^(m+1)+α*S m:=by
       dsimp[S];rw[Xy,pow_zero,one_mul,Ud,J6,add_comm]
       congr 1;exact QT rfl λi _=>by
        rw[Xo,←mul_assoc,←pow_succ']
      rw[ha,pow_succ β (m+1)];ring
     linear_combination hS3-hS2
private lemma HP (Y k:ℕ)(Qp:KN Y) : F0 (Y^k)=(PP.LFunction (Y^k):ℂ):=by
 rcases Q00 k 0 with rfl | EJ
 · rw[pow_zero,Hi,PL.map_one,Vr]
 rw[D7 Y k Qp,DA];by_cases RM:Y=3∨Y=941
 · rw[if_pos RM]
   have Ai:(VX (1:PowerSeries ℤ) 1).coeff k=0:=by
    have h1:VX (1:PowerSeries ℤ) 1=1:=by simpa using YQ (1:PowerSeries ℤ) 1 rfl
    rw[h1,Zz,if_neg EJ]
   rw[GD,Ai,Zl];simp only[Hu,if_neg (Q0m Qp.pos k).ne'];have hz:∑z∈Pr (Y^k),Dv z=0:=by
    refine Vx λz hz=>?_
    have TQ:=UX.mp (QY.mp hz).1;rcases RM with rfl | rfl
    · have DO:(z.a+z.b)%3=0:=by
       have h3:(3:ℤ)∣z.a^2-z.a*z.b+z.b^2:=by
        change (3:ℤ)∣US z;rw[TQ]
        exact⟨(3:ℤ)^(k-1),by
         conv_lhs=>rw[show k=(k-1)+1 by omega,pow_succ'];simp⟩
       have:(z.a+z.b)^2=(z.a^2-z.a*z.b+z.b^2)+3*(z.a*z.b):=by ring
       have cZ:(3:ℤ)∣(z.a+z.b)^2:=by rw[this];exact dvd_add h3 (dvd_mul_right 3 _)
       exact JN ((KX.mp (by norm_num)).dvd_of_dvd_pow cZ)
      have dG:PI z=0:=by unfold PI;rw[DO];norm_num
      simp[Dv,PD,dG]
    · have Ey:(941:ℤ)∣US z:=by
       rw[TQ];exact⟨(941:ℤ)^(k-1),by
        conv_lhs=>rw[show k=(k-1)+1 by omega,pow_succ'];simp⟩
      have sR:UP z=0:=by
       by_contra NB
       have CC:(z.a:aI)*z.a-z.a*z.b+z.b*z.b=0:=by
        have:=(J1 (US z) 941).mpr Ey
        change (((z.a^2-z.a*z.b+z.b^2:ℤ):aI))=0 at this;push_cast at this;simpa[sq] using this
       have Dc:UP z*UP (UV z)=0:=by rw[←map_mul,Pu];exact Fp2.ext ((J1 _ 941).mpr Ey) rfl
       rcases mul_eq_zero.mp Dc with h1 | h2
       · exact NB h1
       · rw[Pv] at h2;exact NB (eq_zero_of_pow_eq_zero h2)
      simp[Dv,PD,UY,sR]
   rw[hz,map_zero]
 · rw[if_neg RM]
   have Qq:Y≠3:=λh=>RM (Or.inl h)
   have Qr:Y≠941:=λh=>RM (Or.inr h)
   have f7:Y%3=1∨Y%3=2:=by
    have:¬(3∣Y):=λhd =>
     Qq ((JF (by norm_num) Qp).mp hd).symm
    omega
   rcases f7 with h1 | h2
   ·
    obtain⟨π,Qj,hπa,hπb⟩:=Np Qp h1;have hap:=MT Qp h1 Qr Qj hπa hπb
    let α:ℂ:=P6 (Dv π);let β:ℂ:=P6 (Dv (UV π))
    have Dc:α*β=(Y:ℂ):=by
     dsimp[α,β];rw[←map_mul,←Hl,Pu,Qj,Dv,PD];have he:PI (Y:UN)=1:=by
      unfold PI;rw[show ((Y:UN).a+(Y:UN).b)%3=1 by
       change ((Y:ℤ)+0)%3=1;omega];rfl
     have hc:UY (UP (Y:UN))=1 :=Fb (Y:ℤ) (by
       simpa using (Jn Y 941).not.mpr λhd =>
        Qr ((JF Py Qp).mp hd).symm)
     have hφ:PD (Y:UN)=1:=by unfold PD;rw[he,hc];exact one_mul 1
     change P6 (PD (Y:UN)*(Y:UN))=_;rw[hφ,one_mul,map_natCast]
    rw[FC (Dk Y) (Y:ℤ) α β (by rw[hap,map_add]) Dc k]
    have hπ_prime:Prime π:=Fq (by rw[Qj];exact_mod_cast Qp.one_lt) λd ⟨c,hc⟩=>by
      have hm:=aT US hc;rw[Qj,P0] at hm
      have t9:(US d).natAbs∣Y:=⟨(US c).natAbs,VS.inj (by
       have Tw:=JA (P3 d);have SX:=JA (P3 c)
       simp only[V3,Vp,Tw,SX,hm])⟩
      rcases Qp.eq_one_or_self_of_dvd _ t9 with h | h
      · left;have:=JA (P3 d);omega
      · right;have:=JA (P3 d);omega
    have hπ_not_conj:¬(π∣UV π):=λ⟨u,hu⟩=>by
     have vM:US u=1:=by
      have:=aT US hu;rw[PR,P0,Qj] at this
      exact aW (show (Y:ℤ)≠0 by exact_mod_cast Qp.ne_zero) (by linarith)
     rcases (UT u).mp vM with ⟨i,rfl⟩
     have EM:=aT (λz:UN=>z.a%3) hu;have gZ:=aT (λz:UN=>z.b%3) hu
     have hi0:i=0:=by
      fin_cases i
      · rfl
      · exfalso;change (π.a-π.b)%3=(π.a*0-π.b*1)%3 at EM;omega
      · exfalso;change (π.a-π.b)%3=(π.a*(-1)-π.b*(-1))%3 at EM;omega
      · exfalso;change (π.a-π.b)%3=(π.a*(-1)-π.b*0)%3 at EM;omega
      · exfalso;change (π.a-π.b)%3=(π.a*0-π.b*(-1))%3 at EM;omega
      · exfalso;change (-π.b)%3=(π.a*1+π.b*1-π.b*1)%3 at gZ;omega
     rw[hi0,show UO 0=1 from rfl,mul_one] at hu
     have Mb:π.b=0:=by have:=aT UN.b hu;change -π.b=π.b at this;omega
     have MY:π.a^2=(Y:ℤ):=by rw[←Qj];unfold US;rw[Mb];ring
     have xY:Y=π.a.natAbs*π.a.natAbs:=VS.inj (by
      rw[V3,V3,Vp,←sq,GV,MY])
     rcases Qp.eq_one_or_self_of_dvd π.a.natAbs ⟨π.a.natAbs,xY⟩ with TD | haℓ <;>
      nlinarith [Qp.two_le]
    have w5:∀(m:ℕ) (z:UN),US z=((Y^m:ℕ):ℤ)->∃i∈QS (m+1),Pm z=Pm (π^i*(UV π)^(m-i)):=by
     intro m;induction m with
     | zero =>
       intro z hz;refine⟨0,QW.mpr (by norm_num),?_⟩;simp only[pow_zero,one_mul]
       rcases (UT z).mp (by simpa using hz) with ⟨j,rfl⟩
       exact(Pl (λh=>by
        have:=(UT _).mpr ⟨j,rfl⟩;simp[h,P7] at this) Q0g).mpr
        ⟨j,by rw[mul_one]⟩
     | succ m ihm =>
       intro z hz
       have M8:π∣z*UV z:=⟨UV π*((Y^m:ℕ):UN),by
        rw[Pu,hz,←mul_assoc,Pu,Qj,pow_succ'];push_cast;rfl⟩
       have CA:z≠0:=λh=>by
        rw[h,P7] at hz;exact(aZ (m+1) Qp.ne_zero) (VS.inj hz.symm)
       have Qe:π≠0:=hπ_prime.ne_zero
       have Qi:UV π≠0:=λh=>by
        have:=PR π;rw[h,P7,Qj] at this
        exact Qp.ne_zero (VS.inj this.symm)
       rcases hπ_prime.dvd_or_dvd M8 with ⟨w,rfl⟩ | ⟨w,hw⟩
       · have uH:US w=((Y^m:ℕ):ℤ):=aW (show (Y:ℤ)≠0 by exact_mod_cast Qp.ne_zero)
          (by rw[P0,Qj,pow_succ'] at hz;push_cast at hz ⊢;linarith)
         obtain⟨i,hi,sH⟩:=ihm w uH;have LV:w≠0:=λh=>by simp[h] at CA
         rcases (Pl LV (aY (aZ _ Qe) (aZ _ Qi))).mp sH with ⟨j,hj⟩
         refine⟨i+1,QW.mpr (by have:=QW.mp hi;omega),?_⟩
         rw[Xo];exact(Pl CA (aY (aZ _ Qe) (aZ _ Qi))).mpr ⟨j,by rw[hj,pow_succ'];ring⟩
       · have uD:z=UV π*UV w:=by
          rw[←Hb z,hw,map_mul]
         rw[uD] at hz CA ⊢
         have uH:US (UV w)=((Y^m:ℕ):ℤ):=aW (show (Y:ℤ)≠0 by exact_mod_cast Qp.ne_zero)
          (by rw[P0,PR,Qj,pow_succ'] at hz;push_cast at hz ⊢;linarith)
         obtain⟨i,hi,sH⟩:=ihm (UV w) uH;have LV:UV w≠0:=λh=>by simp[h] at CA
         rcases (Pl LV (aY (aZ _ Qe) (aZ _ Qi))).mp sH with ⟨j,hj⟩
         have zK:i≤m:=XV.mp (QW.mp hi);refine⟨i,QW.mpr (by omega),?_⟩
         exact(Pl CA (aY (aZ _ Qe) (aZ _ Qi))).mpr ⟨j,by
           rw[hj,show m+1-i=(m-i)+1 by omega,pow_succ];ring⟩
    have Qe:π≠0:=hπ_prime.ne_zero
    have Qi:UV π≠0:=λh=>by
     have:=PR π;rw[h,P7,Qj] at this
     exact Qp.ne_zero (VS.inj this.symm)
    simp only[Hu,if_neg (Q0m Qp.pos k).ne',map_sum];symm
    refine Kd (λi _=>Pm (π^i*(UV π)^(k-i)))
     (λi hi=>?_) (λi1 gU i2 gT Dg=>?_) (λz hz=>?_) (λi hi=>?_)
    · have zK:i≤k:=XV.mp (QW.mp hi)
      rcases PM (aY (aZ i Qe) (aZ (k-i) Qi)) with ⟨hc,j,hj⟩
      refine QY.mpr ⟨UX.mpr ?_,hc⟩
      rw[hj,P0,(UT _).mpr ⟨j,rfl⟩,one_mul,P0]
      have m0:∀r:ℕ,∀x:UN,US (x^r)=(US x)^r:=λr x=>by
       induction r with
       | zero=>simp[pow_zero];rfl
       | succ r ihr=>rw[pow_succ,P0,ihr,pow_succ]
      rw[m0,m0,PR,Qj,←pow_add,Xq zK];push_cast;rfl
    · by_contra NB
      have RP:=aY (aZ i1 Qe) (aZ (k-i1) Qi);have EC:=aY (aZ i2 Qe) (aZ (k-i2) Qi)
      rcases (Pl RP EC).mp Dg with ⟨j,hj⟩
      rcases lt_or_gt_of_ne NB with Mm | R4
      · have hd:π∣(UV π)^(k-i1):=⟨π^(i2-i1-1) *(UO j*(UV π)^(k-i2)),aW (aZ i1 Qe) (by
          calc π^i1*(UV π)^(k-i1)
              = UO j*(π^(i1+1+(i2-i1-1))*(UV π)^(k-i2)):=by
                rw[show i1+1+(i2-i1-1)=i2 by omega];exact hj
            _=π^i1*(π*(π^(i2-i1-1) *
                (UO j*(UV π)^(k-i2)))):=by rw[pow_add,pow_add,pow_one];ring)⟩
        exact hπ_not_conj (hπ_prime.dvd_of_dvd_pow hd)
      · have hd:π∣UO j*(UV π)^(k-i2):=⟨π^(i1-i2-1) *(UV π)^(k-i1),aW (aZ i2 Qe) (by
          calc π^i2*(UO j*(UV π)^(k-i2))
              = π^(i2+1+(i1-i2-1))*(UV π)^(k-i1):=by
                rw[show i2+1+(i1-i2-1)=i1 by omega];linear_combination -hj
            _=π^i2*(π*(π^(i1-i2-1)*(UV π)^(k-i1))):=by
                rw[pow_add,pow_add,pow_one];ring)⟩
        have EK:=(hπ_prime.dvd_or_dvd hd).resolve_left λhu =>
         hπ_prime.not_isUnit (isUnit_of_dvd_unit hu ((Pq _).mpr ((UT _).mpr ⟨j,rfl⟩)))
        exact hπ_not_conj (hπ_prime.dvd_of_dvd_pow EK)
    · obtain⟨i,hi,hie⟩:=w5 k z (UX.mp (QY.mp hz).1)
      exact⟨i,hi,hie.symm.trans (Pf (QY.mp hz).2)⟩
    · rw[RC (aY (aZ i Qe) (aZ (k-i) Qi)),Hl,map_mul]
      have zL:∀r:ℕ,∀x:UN,P6 (Dv (x^r))=(P6 (Dv x))^r :=λr x=>by
        induction r with
        | zero=>rw[pow_zero,pow_zero,show (1:UN)=UO 0 from rfl,HQ,map_one]
        | succ r ihr=>rw[pow_succ,Hl,map_mul,ihr,pow_succ]
      rw[zL,zL]
   ·
    have tS:Dk Y=0:=by
     have:Fact (KN Y):=⟨Qp⟩
     unfold Dk;rw[dif_neg Qp.ne_zero];apply sub_eq_zero.mpr;symm;norm_cast
     have La:YV (λx:ZMod Y=>x^3):=by
      refine(Fintype.bijective_iff_surjective_and_card _).mpr ⟨λy=>?_,rfl⟩
      by_cases hy:y=0
      · exact⟨0,by simp[hy]⟩
      · refine⟨y^((2*Y-1)/3),?_⟩
        have h2l:(2*Y-1)/3*3=(Y-1)*2+1:=by have:=Qp.two_le;omega
        dsimp only;rw[←pow_mul,h2l,pow_add,pow_mul,Ks hy,one_pow,pow_one,one_mul]
     refine(XD (λp _=>p.2) (λ_ _=>J5 _) (λp1 h1 p2 h2 hy=>by
       rcases p1 with ⟨x1,y1⟩;rcases p2 with ⟨x2,y2⟩
       dsimp at hy;subst hy
       have e1:=(QY.mp h1).2;have e2:=(QY.mp h2).2
       exact Zy (La.1 (by dsimp at e1 e2;linear_combination -e1+e2)) rfl)
      (λy _=>by
       obtain⟨x,hx⟩:=La.2 (y^2+y-(235:ZMod Y))
       exact⟨(x,y),QY.mpr ⟨J5 _,by dsimp;linear_combination -hx⟩,rfl⟩)).trans
      (by rw[JW,Vj])
    rw[tS];let α:ℂ:=J7*JZ (Y:ℝ)
    let β:ℂ := -(J7*JZ (Y:ℝ));have Dc:α*β=(Y:ℂ):=by
     dsimp[α,β]
     calc (J7*↑(JZ Y)) * -(J7*↑(JZ Y))
         = -(J7^2)*((JZ Y:ℂ)^2):=by ring
       _=(Y:ℂ):=by
         rw[Yl,neg_neg,one_mul,←We,
           WD (KM Y),VV]
    rw[FC 0 (Y:ℤ) α β (by simp[α,β]) Dc k]
    have SC:(∑i∈QS (k+1),α^i*β^(k-i)) =if k%2=0 then(-(Y:ℂ))^(k/2) else 0:=by
     have D4:∀i∈QS (k+1),α^i*β^(k-i) =(-1:ℂ)^(k-i)*α^k:=λi hi=>by
      have zK:i≤k:=XV.mp (QW.mp hi);have hb:β=(-1:ℂ)*α:=by simp[α,β]
      calc α^i*β^(k-i)=(-1:ℂ)^(k-i)*(α^i*α^(k-i)):=by
            rw[hb,mul_pow];ring
        _=(-1:ℂ)^(k-i)*α^k:=by rw[←pow_add,Xq zK]
     rw[QT rfl D4,←Jx]
     have tT:∀n:ℕ,(∑i∈QS (n+1),(-1:ℂ)^(n-i)) =if n%2=0 then 1 else 0:=λn=>by
      induction n with
      | zero=>simp
      | succ n ihn =>
        rw[Xy,Ud,QT rfl (λi _=>by rw[Xo]),ihn];by_cases he:n%2=0
        · have lM:(n+1)%2=1:=by omega
          have pX:(-1:ℂ)^(n+1) = -1:=Odd.neg_one_pow ⟨n/2,by omega⟩
          rw[if_pos he,if_neg (by omega),pX];ring
        · have E4:(n+1)%2=0:=by omega
          have pX:(-1:ℂ)^(n+1)=1:=Even.neg_one_pow ⟨(n+1)/2,by omega⟩
          rw[if_neg he,if_pos E4,pX,zero_add]
     rw[tT k];split_ifs with he
     · have fP:k=2*(k/2):=by omega
       rw[one_mul];conv_lhs=>rw[fP]
       rw[pow_mul];congr 1;dsimp[α];rw[mul_pow,Yl,←We,WD (KM Y),VV,neg_one_mul]
     · rw[zero_mul]
    rw[SC]
    have L3:∀z:UN,US z≠(Y:ℤ):=λz hz=>by
     have h4:((2*z.a-z.b)^2+3*z.b^2)%3=2:=by
      have:(2*z.a-z.b)^2+3*z.b^2=4*US z:=by unfold US;ring
      rw[this,hz];omega
     set r:=(2*z.a-z.b)%3;have HS:=Jc (2*z.a-z.b) (by norm_num:(3:ℤ)≠0)
     have TW:=Ju (2*z.a-z.b) (by norm_num:(0:ℤ)<3);have nX:(r*r)%3=2:=by
      set q3:ℤ:=(2*z.a-z.b)/3;have jJ:2*z.a-z.b=3*q3+r:=(Js (2*z.a-z.b) 3).symm
      have:(2*z.a-z.b)^2+3*z.b^2=r*r +3*(3*q3^2+2*q3*r+z.b^2):=by rw[jJ];ring
      rw[this] at h4;omega
     have:r=0∨r=1∨r=2:=by omega
     rcases this with h | h | h<;>rw[h] at nX<;>norm_num at nX
    have AR:∀(m:ℕ) (z:UN),US z=((Y^m:ℕ):ℤ)->m%2=0∧Pm z=(((Y^(m/2):ℕ):UN)):=by
     intro m;induction m using ZB with
     | h m ihm =>
       intro z hz;rcases m with _ | m
       · refine⟨rfl,?_⟩
         rcases (UT z).mp (by simpa using hz) with ⟨j,rfl⟩
         simpa using ((Pl (λh=>by
          have:=(UT _).mpr ⟨j,rfl⟩;simp[h,P7] at this) Q0g).mpr
          ⟨j,by rw[mul_one]⟩).trans (Pf
          (show FG 1 from⟨by change (0:ℤ)<1;omega,by change (0:ℤ)≤0;omega⟩))
       · obtain⟨π,_,⟨w,rfl⟩,Qj⟩:=Fw Qp ⟨((Y^m:ℕ):ℤ),by rw[hz,pow_succ'];push_cast;rfl⟩
         have Qf:US π=(Y:ℤ)^2:=Qj.resolve_left (L3 π);have hℓ_dvd:(Y:UN)∣π*w:=by
          have hℓ_norm:US (Y:UN)=(Y:ℤ)^2:=by change (Y:ℤ)^2-(Y:ℤ)*0+0^2=_;ring
          have hℓp:Prime (Y:UN):=Fq
           (by rw[hℓ_norm];nlinarith [show (2:ℤ)≤Y by exact_mod_cast Qp.two_le])
           λd ⟨c,hc⟩=>by
            have hm:=aT US hc;rw[hℓ_norm,P0] at hm
            have t9:(US d).natAbs∣Y^2:=⟨(US c).natAbs,VS.inj (by
             have Tw:=JA (P3 d);have SX:=JA (P3 c)
             simp only[V3,Vp,WO,Tw,SX,hm])⟩
            obtain⟨j,hj,hje⟩:=(Ze Qp).mp t9;have yM:US d=((Y^j:ℕ):ℤ):=by
             have Tw:=JA (P3 d);rw[hje] at Tw;exact Tw.symm
            interval_cases j
            · left;simpa using yM
            · exact Q04 (by simpa using yM) (L3 d)
            · right;simpa[hℓ_norm] using yM
          have Cz:(Y:UN)∣(π*w)*UV (π*w) :=⟨((Y^m:ℕ):UN),by rw[Pu,hz,pow_succ'];push_cast;rfl⟩
          rcases hℓp.dvd_or_dvd Cz with h1 | ⟨c,hc⟩
          · exact h1
          · exact⟨UV c,by rw[←Hb (π*w),hc,map_mul];rfl⟩
         rcases hℓ_dvd with ⟨v,hv⟩
         have Qt:US (Y:UN)=(Y:ℤ)^2:=by change (Y:ℤ)^2-(Y:ℤ)*0+0^2=_;ring
         rw[hv,P0,Qt] at hz;rcases m with _ | m'
         · exfalso
           have:(Y:ℤ)*US v=1:=aW
            (show (Y:ℤ)≠0 by exact_mod_cast Qp.ne_zero) (by push_cast at hz;linarith)
           exact Qp.not_dvd_one (Ve.mp ⟨US v,this.symm⟩)
         · have hvn:US v=((Y^m':ℕ):ℤ):=aW (aZ 2 (show (Y:ℤ)≠0 by exact_mod_cast Qp.ne_zero))
            (by push_cast at hz ⊢;rw[pow_succ' (Y:ℤ),pow_succ' (Y:ℤ)] at hz;linear_combination hz)
           obtain⟨hme,vH⟩:=ihm m' (by omega) v hvn;refine⟨by omega,?_⟩
           rw[hv,show (m'+2)/2=m'/2+1 by omega,pow_succ',Vp]
           have Rg:v≠0:=λh=>by simp[h,P7,eq_comm,Qp.ne_zero] at hvn
           have hℓ0:(Y:UN)≠0:=λh=>Qp.ne_zero (VS.inj (aT UN.a h))
           have gM:((Y^(m'/2):ℕ):UN)≠0:=λh =>
            (Q0m Qp.pos _).ne' (VS.inj (aT UN.a h))
           rcases (Pl Rg gM).mp (vH.trans (Pf
            ⟨show (0:ℤ)<((Y^(m'/2):ℕ):ℤ) by exact_mod_cast Q0m Qp.pos _,
            le_rfl⟩).symm) with ⟨j,hj⟩
           exact((Pl (aY hℓ0 Rg) (aY hℓ0 gM)).mpr ⟨j,by rw[hj];ring⟩).trans (Pf (by
             have Lq:(Y:UN)*((Y^(m'/2):ℕ):UN) =⟨(Y:ℤ)*((Y^(m'/2):ℕ):ℤ),0⟩ :=UN.ext
               (by change (Y:ℤ)*((Y^(m'/2):ℕ):ℤ)-0*0=_;ring)
               (by change (Y:ℤ)*0+0*((Y^(m'/2):ℕ):ℤ)-0*0=_;ring)
             rw[Lq];refine⟨?_,le_rfl⟩;change (0:ℤ)<(Y:ℤ)*((Y^(m'/2):ℕ):ℤ)
             exact_mod_cast eM Qp.pos (Q0m Qp.pos _)))
    simp only[Hu,if_neg (Q0m Qp.pos k).ne'];split_ifs with he
    · have x4:Pr (Y^k)={((Y^(k/2):ℕ):UN)}:=by
       ext z;simp only[Pr,QY,UX,Kp];constructor
       · rintro⟨TQ,Cz⟩
         exact(Pf Cz).symm.trans (AR k z TQ).2
       · rintro rfl
         refine⟨?_,show (0:ℤ)<((Y^(k/2):ℕ):ℤ) by
          exact_mod_cast Q0m Qp.pos _,le_rfl⟩
         change ((Y^(k/2):ℕ):ℤ)^2-_*0+0^2=((Y^k:ℕ):ℤ)
         rw[mul_zero,sub_zero,sq (0:ℤ),mul_zero,add_zero,←WO,←pow_mul,mul_comm,
          show 2*(k/2)=k by omega]
      rw[x4,ZP,WO];have hgℓ:Dv (Y:UN) = -(Y:UN):=by
       have E8:PI (Y:UN) = -1:=by
        unfold PI;have hm:((Y:UN).a+(Y:UN).b)%3=2:=by change ((Y:ℤ)+0)%3=2;omega
        rw[hm];norm_num
       have hc:UY (UP (Y:UN))=1 :=Fb (Y:ℤ) (by
         simpa using (Jn Y 941).not.mpr λhd =>
          Qr ((JF Py Qp).mp hd).symm)
       have hφ:PD (Y:UN) = -1:=by unfold PD;rw[E8,hc];simp
       change PD (Y:UN)*(Y:UN)=_;rw[hφ,neg_one_mul]
      have zL:∀r:ℕ,P6 (Dv ((Y:UN)^r))=(-(Y:ℂ))^r:=λr=>by
       induction r with
       | zero=>rw[pow_zero,pow_zero,show (1:UN)=UO 0 from rfl,HQ,map_one]
       | succ r ihr=>rw[pow_succ,Hl,map_mul,ihr,hgℓ,map_neg,map_natCast,pow_succ]
      exact zL (k/2)
    · have yL:Pr (Y^k) = ∅ := by
       ext z;simp only[Pr,QY,UX,YS,iff_false];exact λ⟨TQ,_⟩=>he (AR k z TQ).1
      rw[yL,Finset.sum_empty,map_zero]
private lemma DW (n:ℕ)(hn:1≤n) : F0 n=(PP.LFunction n:ℂ):=by
 induction n using ZB with
 | h n ih =>
   by_cases f4:n=1
   · subst f4
     rw[Hi,PL.map_one,Vr]
   · obtain⟨Y,Qp,Qt⟩:=Zj f4
     let k:ℕ:=n.factorization Y;have Ms:0<k:=Xa Qp (by omega) Qt
     have DB:Y^k∣n:=Gd n Y;let m:ℕ:=n/Y^k
     have CD:n=Y^k*m:=(Y6 DB).symm;have D6:KB (Y^k) m :=(YR Qp (by omega)).pow_left k
     have Dx:0<m:=JJ λh0=>by
      rw[h0,mul_zero] at CD;omega
     by_cases RK:m=1
     · rw[CD,RK,mul_one];exact HP Y k Qp
     · have fF:m<n:=by
        have:1<Y^k:=one_lt_pow' Qp.one_lt Ms.ne'
        nlinarith
       rw[CD,NR (Q0m Qp.pos k) Dx D6,PL.map_mul_of_coprime D6,Kq,HP Y k Qp,ih m fF Dx]
private lemma NE:UY 0=0:=by simp[UY]
private lemma HC (x y:Fp2):(x*y).a=x.a*y.a-x.b*y.b:=rfl
private lemma HB (x y:Fp2):(x*y).b=x.a*y.b+x.b*y.a-x.b*y.b:=rfl
private lemma LF:(1:Fp2).a=1:=rfl
private lemma RB:(1:Fp2).b=0:=rfl
private lemma g6:(0:Fp2).a=0:=rfl
private lemma aF:(0:Fp2).b=0:=rfl
private lemma g5 (k:ℤ):(k:Fp2).a=(k:aI):=rfl
private lemma g4 (k:ℤ):(k:Fp2).b=0:=rfl
private lemma FJ (a b:ℤ)(h:(941:ℤ)∣a-b):(a:aI)=(b:aI) :=sub_eq_zero.mp (by rw[←Z2,J1];exact h)
private lemma PU (a:ℤ)(h:¬(941:ℤ)∣a):(a:aI)≠0:=by rwa[Ne,J1]
private lemma TK (a b:ℤ)(SY:¬(941:ℤ)∣a-b) : (a:aI)≠(b:aI):=λh =>
 SY ((J1 _ 941).mp (by rw[Z2,h,sub_self]))
private lemma HR (j:e7) : UY (UP (UO j)) =UO (![0,2,1,0,2,1] j):=by
 have RP:(1:aI)≠0:=Q0g;have y8:(-1:aI)≠0:=neg_ne_zero.mpr Q0g
 have CC:UP (UO j)≠0:=λh0=>by
  have ha:((UO j).a:aI)=0:=aT Fp2.a h0;have hb:((UO j).b:aI)=0:=aT Fp2.b h0
  fin_cases j<;>simp only[UO,Vr,Zl,YE] at ha hb
  · exact RP ha
  · exact RP hb
  · exact y8 ha
  · exact y8 ha
  · exact y8 hb
  · exact RP ha
 rcases FU CC with ⟨Ml,k,hk⟩
 rw[hk] at Ml ⊢;have rQ:(UP (UO j))^6=1:=by
  rw[show 6=2*3 by norm_num,pow_mul,pow_succ,pow_two,pow_two]
  fin_cases j<;>(apply Fp2.ext <;> (simp only[UP,VB,VF,ZA,UO,HC,HB,LF,RB];norm_num))
 rw[show 737900=6*122983+2 by norm_num,pow_add,pow_mul,rQ,one_pow,one_mul,pow_two] at Ml
 have MY:UP (UO k) =⟨((UO j).a^2-(UO j).b^2:ℤ),(2*(UO j).a*(UO j).b-(UO j).b^2:ℤ)⟩:=by
  rw[Ml];apply Fp2.ext
  · simp only[UP,VB,VF,ZA,HC];push_cast;ring
  · simp only[UP,VB,VF,ZA,HB];push_cast;ring
 have Ay:¬(((941:ℤ)∣(UO k).a-((UO j).a^2-(UO j).b^2)) ∧
   ((941:ℤ)∣(UO k).b-(2*(UO j).a*(UO j).b-(UO j).b^2)))->
   False:=λhn=>hn
  ⟨(J1 _ 941).mp (by
    rw[Z2,sub_eq_zero];exact aT Fp2.a MY),
  (J1 _ 941).mp (by
    rw[Z2,sub_eq_zero];exact aT Fp2.b MY)⟩
 fin_cases j<;>fin_cases k<;>first | rfl | (exfalso;exact Ay (by dsimp only[UO];norm_num))
private lemma D2 {h:ℝ}{f:UpperHalfPlane->ℂ}{c:ℕ->ℂ}(hh:0<h) (Le:AnalyticAt ℂ (Zv h f) 0)
  (hf:∀ τ:UpperHalfPlane,aS (λm=>c m•Jb h (τ:ℂ)^m) (f τ)) (m:ℕ) :
  (QU h f).coeff m=c m:=by
 have h1:=(UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction hh Le hf).hasFPowerSeriesAt
 have h2:HasFPowerSeriesAt (Zv h f) (FormalMultilinearSeries.ofScalars ℂ λn=>(QU h f).coeff n) 0:=by
  simpa[XN,div_eq_mul_inv,mul_comm] using Le.hasFPowerSeriesAt
 have he:=congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)
 simpa using he.symm
private lemma Dj {N:ℕ}(γ:Ji (e6) ℤ) (ha:(N:ℤ)∣1-γ.1 0 0) (hd:(N:ℤ)∣1-γ.1 1 1) (hc:(N:ℤ)∣γ.1 1 0) :
  γ∈VM N:=by
 rw[Y2]
 have hz:∀x:ℤ,(N:ℤ)∣1-x->(x:ZMod N)=1:=λx hx =>
  (sub_eq_zero.mp (by rw[←Vr,←Z2,J1];exact hx)).symm
 exact⟨hz _ ha,hz _ hd,(J1 _ N).mpr hc⟩
private lemma DJ (c:ℂ):QZ (λ_=>c) :=KT.mpr ⟨‖c‖,0,λ_ _=>le_rfl⟩
private lemma Fj (c:ℂ){F:UpperHalfPlane->ℂ} (h:QZ F) : QZ (λz=>c*F z):=by
 rcases KT.mp h with ⟨M,A,bU⟩
 exact KT.mpr ⟨‖c‖*max M 0,A,λz hz=>by
  rw[norm_mul];exact eR (eE (bU z hz) (le_max_left _ _)) (eQ c)⟩
private instance Cv (N:ℕ)[NeZero N]:(Z1 N).IsArithmetic:=by unfold Z1;infer_instance
private instance Cu (N:ℕ)[NeZero N]:(Z0 N).IsArithmetic:=by unfold Z0;infer_instance
private def PB (a b:ℤ):ℂ:=HD ⟨a,b⟩
private lemma NY (a b:ℤ) : PB a b=(PI ⟨a,b⟩:ℂ)*P6 (UY ⟨(a:aI),(b:aI)⟩):=by
 simp only[PB,HD,PD,map_mul,map_intCast];rfl
private lemma HU (a b u v:ℤ)(h3:(u+v)%3=0) (RG:(941:ℤ)∣u) (Nv:(941:ℤ)∣v) : PB (a+u) (b+v)=PB a b:=by
 rw[NY,NY];have he:PI ⟨a+u,b+v⟩=PI ⟨a,b⟩:=by simp only[PI];rw[show (a+u+(b+v))%3=(a+b)%3 by omega]
 have hu:(u:aI)=0:=(J1 u 941).mpr RG;have hv:(v:aI)=0:=(J1 v 941).mpr Nv
 rw[he];push_cast;rw[hu,hv,add_zero,add_zero]
private lemma FT (k:ℤ)(hk:(2823:ℤ)∣k)(a b:ℤ) : PB (a+k) b=PB a b:=by
 simpa using HU a b k 0 (by omega) (eY (by norm_num) hk) (eZ _)
private lemma FS (k:ℤ)(hk:(2823:ℤ)∣k)(a b:ℤ) : PB a (b+k)=PB a b:=by
 simpa using HU a b 0 k (by omega) (eZ _) (eY (by norm_num) hk)
private lemma NX (d a b:ℤ)(hd:(d:aI)≠0) : PB (d*a) (d*b)=PG d*PB a b:=by
 have hm:(⟨d*a,d*b⟩:UN)=(d:UN)*⟨a,b⟩ :=UN.ext (by change d*a=d*a-0*b;ring)
   (by change d*b=d*b+0*a-0*b;ring)
 rw[PB,hm,T9];congr 1;simp only[HD,PD,map_mul,map_intCast];have Su:UY (UP (d:UN))=1:=by
  have he:UP (d:UN)=(d:Fp2):=Fp2.ext rfl (Zl);rw[he];exact Fb d hd
 change ((PI (d:UN):ℤ):ℂ)*P6 (UY (UP (d:UN)))=_;rw[Su,map_one,mul_one];change ((PI ⟨d,0⟩:ℤ):ℂ)=PG d
 simp only[PI,PG,add_zero];split_ifs<;>norm_num
private lemma u7 (a b:ℤ):PB (-a) (-b) = -PB a b:=by
 have:=NX (-1) a b (by
  rw[YE,Vr,neg_ne_zero];exact Q0g)
 have he:PG (-1) = -1:=by simp[PG]
 simpa[he] using this
private lemma HJ : ‖Pg‖=1:=by
 have h : ‖Pg‖^2=1:=by rw[Y3,Complex.normSq_mk];dsimp[Pg];nlinarith [WD (show (0:ℝ)≤3 by norm_num)]
 nlinarith [eQ Pg]
private lemma LI (i:e7) : ‖P6 (UO i)‖=1:=by
 fin_cases i
 · change ‖((1:ℤ):ℂ)+((0:ℤ):ℂ)*Pg‖=1;simp
 · change ‖((0:ℤ):ℂ)+((1:ℤ):ℂ)*Pg‖=1;simpa using HJ
 · change ‖((-1:ℤ):ℂ)+((-1:ℤ):ℂ)*Pg‖=1
   rw[show ((-1:ℤ):ℂ)+((-1:ℤ):ℂ)*Pg=Pg^2 by linear_combination -FP,norm_pow,HJ,one_pow]
 · change ‖((-1:ℤ):ℂ)+((0:ℤ):ℂ)*Pg‖=1;simp
 · change ‖((0:ℤ):ℂ)+((-1:ℤ):ℂ)*Pg‖=1;simpa using HJ
 · change ‖((1:ℤ):ℂ)+((1:ℤ):ℂ)*Pg‖=1
   rw[show ((1:ℤ):ℂ)+((1:ℤ):ℂ)*Pg = -(Pg^2) by linear_combination FP,norm_neg,norm_pow,HJ,one_pow]
private lemma MB (x:Fp2) : ‖P6 (UY x)‖≤1:=by
 by_cases hx:x=0
 · subst hx;simp[NE]
 · rcases (FU hx).2 with ⟨i,hi⟩;rw[hi,LI]
private lemma HV (a b:ℤ) : ‖PB a b‖≤1:=by
 rw[NY,norm_mul];have h1 : ‖(PI ⟨a,b⟩:ℂ)‖≤1:=by simp only[PI];split_ifs<;>norm_num
 exact mul_le_one₀ h1 (eQ _) (MB _)
private lemma FH {C:ℕ}(hC:0<C)(f:ℤ->ℂ) (Nh:∀x:ℤ,f (x+(C:ℤ))=f x) (k:ℤ) :
  (∑r∈QS C,f (r:ℤ))=∑r∈QS C,f ((r:ℤ)+k):=by
 have DO:∀x:ℤ,f (x%(C:ℤ))=f x:=λx=>by
  have Hr:∀q:ℤ,∀y:ℤ,f (y+q*(C:ℤ))=f y:=λq=>by
   refine Vk q (by simp) (λn hn y=>?_) (λn hn y=>?_)
   · rw[show y+((n:ℤ)+1)*(C:ℤ)=y+(n:ℤ)*(C:ℤ)+(C:ℤ) by ring,Nh,hn]
   · have:=Nh (y+(-(n:ℤ)-1)*(C:ℤ))
     rw[show y+(-(n:ℤ)-1)*(C:ℤ)+(C:ℤ)=y + -(n:ℤ)*(C:ℤ) by ring] at this;rw[←this,hn]
  have h1:=Hr (x/(C:ℤ)) (x%(C:ℤ))
  rw[show x%(C:ℤ)+x/(C:ℤ)*(C:ℤ)=x%(C:ℤ)+(C:ℤ)*(x/(C:ℤ)) by ring,YL] at h1;exact h1.symm
 have R7:(C:ℤ)≠0:=by positivity
 refine UM (λr _=>(((r:ℤ)-k)%(C:ℤ)).toNat) (λr _=>(((r:ℤ)+k)%(C:ℤ)).toNat) (λr _=>QW.mpr
   ((Zg (Jc _ R7)).mpr (Ju _ (by positivity))))
  (λr _=>QW.mpr ((Zg (Jc _ R7)).mpr (Ju _ (by positivity))))
  (λr hr=>?_) (λr hr=>?_) (λr _=>?_)
 · have xD:r<C:=QW.mp hr
   have h1:(((((r:ℤ)-k)%(C:ℤ)).toNat:ℤ)+k)%(C:ℤ)=(r:ℤ):=by
    rw[Gf,max_eq_left (Jc _ R7)]
    conv_lhs=>rw[X3,YP,←X3]
    rw[sub_add_cancel,Va (by positivity) (by exact_mod_cast xD)]
   omega
 · have xD:r<C:=QW.mp hr
   have h1:(((((r:ℤ)+k)%(C:ℤ)).toNat:ℤ)-k)%(C:ℤ)=(r:ℤ):=by
    rw[Gf,max_eq_left (Jc _ R7)]
    conv_lhs=>rw[sub_eq_add_neg,X3,YP,←X3]
    rw[show (r:ℤ)+k + -k=(r:ℤ) by ring,Va (by positivity) (by exact_mod_cast xD)]
   omega
 · have h1:((((r:ℤ)-k)%(C:ℤ)).toNat:ℤ)=((r:ℤ)-k)%(C:ℤ):=by
    rw[Gf,max_eq_left (Jc _ R7)]
   rw[h1,←DO (((r:ℤ)-k)%(C:ℤ)+k),X3,YP,←X3,sub_add_cancel,DO]
private lemma Hp {C:ℕ}(hC:0<C)(TJ:2823∣C) (A c d u v:ℤ) : P5 PB A C c d =∑r∈QS C,∑s∈QS C,
    PB ((r:ℤ)+u) ((s:ℤ)+v) *UU (((A*UQ ((r:ℤ)+u) ((s:ℤ)+v) +((s:ℤ)+v)*c-((r:ℤ)+u)*d:ℤ):ℂ)/(C:ℂ)):=by
 have hCd:(2823:ℤ)∣(C:ℤ):=by exact_mod_cast TJ
 have R7:(C:ℤ)≠0:=by positivity
 unfold P5
 refine(FH hC (λx=>∑s∈QS C,PB x (s:ℤ) *UU (((A*UQ x (s:ℤ)+(s:ℤ)*c-x*d:ℤ):ℂ)/(C:ℂ))) (λx=>by
  refine QT rfl λs _=>?_
  rw[FT (C:ℤ) hCd];congr 1;refine Pa R7 (JN ⟨A*(2*x+(C:ℤ)-s)-d,?_⟩)
  unfold UQ;ring) u).trans (QT rfl λr _=>?_)
 exact FH hC (λy=>PB ((r:ℤ)+u) y *UU (((A*UQ ((r:ℤ)+u) y+y*c-((r:ℤ)+u)*d:ℤ):ℂ)/(C:ℂ))) (λy=>by
  rw[FS (C:ℤ) hCd];congr 1;refine Pa R7 (JN ⟨A*(2*y+(C:ℤ)-((r:ℤ)+u))+c,?_⟩)
  unfold UQ;ring) v
private lemma FY {C:ℕ}(hC:0<C)(nA:8469∣C) (A c d:ℤ) (Su:(c+d)%3≠0) : P5 PB A C c d=0:=by
 rcases nA with ⟨k,rfl⟩
 have hk:0<k:=JJ (by rintro rfl;simp at hC);let t:ℤ:=2823*(k:ℤ)
 have n4:((8469*k:ℕ):ℤ)=3*t:=by dsimp[t];ring
 have h1:=Hp hC ⟨3*k,by ring⟩ A c d t (-t)
 have h2:P5 PB A (8469*k) c d =UU (((-(c+d):ℤ):ℂ)/(3:ℂ))*P5 PB A (8469*k) c d:=by
  conv_lhs=>rw[h1]
  conv_rhs=>rw[P5,J6]
  refine QT rfl λr _=>?_
  rw[J6];refine QT rfl λs _=>?_
  have hp:PB ((r:ℤ)+t) ((s:ℤ) + -t)=PB (r:ℤ) (s:ℤ) :=
   HU _ _ t (-t) (by omega) ⟨3*(k:ℤ),by dsimp[t];ring⟩ ⟨-3*(k:ℤ),by dsimp[t];ring⟩
  have he:UU (((A*UQ ((r:ℤ)+t) ((s:ℤ) + -t) +((s:ℤ) + -t)*c-((r:ℤ)+t)*d:ℤ):ℂ)/((8469*k:ℕ):ℂ)) =
    UU (((-(c+d):ℤ):ℂ)/(3:ℂ)) *UU (((A*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ) /((8469*k:ℕ):ℂ)):=by
   rw[←Pd];have kW:(t:ℂ)≠0:=by
    have:(0:ℤ)<t:=by dsimp[t];positivity
    exact_mod_cast this.ne'
   have Lz:(((A*UQ ((r:ℤ)+t) ((s:ℤ) + -t) +((s:ℤ) + -t)*c-((r:ℤ)+t)*d:ℤ):ℂ)/((8469*k:ℕ):ℂ)) =
     (((-(c+d):ℤ):ℂ)/(3:ℂ) +((A*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ) /((8469*k:ℕ):ℂ)) +
     ((A*((r:ℤ)-(s:ℤ)+t):ℤ):ℂ):=by
    have n3:((8469*k:ℕ):ℂ)=3*(t:ℂ):=by exact_mod_cast n4
    have h3t:(3:ℂ)*(t:ℂ)≠0:=aY (by norm_num) kW
    have Dd:∀x y z q:ℂ,x=y*t+z+q*(3*t)->x/(3*t)=(y/3+z/(3*t))+q:=λx y z q h=>by
     rw[div_eq_iff h3t,h];field_simp[kW]
    rw[n3];exact Dd _ _ _ _ (by unfold UQ;push_cast;ring)
   rw[Lz,PK]
  rw[hp,he];ring
 have NB:UU (((-(c+d):ℤ):ℂ)/(3:ℂ))≠1:=by
  intro Dg;have hm:(-(c+d))%3=1∨(-(c+d))%3=2:=by omega
  have Nh:UU (((-(c+d):ℤ):ℂ)/(3:ℂ))=UU ((((-(c+d))%3:ℤ):ℂ)/(3:ℂ)) :=
   Pa (by norm_num) (show (-(c+d)-(-(c+d))%3)%3=0 by omega)
  rw[Nh] at Dg;have kR:(UU ((1:ℂ)/3)).im=Real.sin (2*QX/3):=by
   unfold UU;rw[show 2*(QX:ℂ)*J7*((1:ℂ)/3) =(((2*QX/3:ℝ):ℂ)*J7) by push_cast;ring,Xd]
   simp only[YY,Jt,Ym,Yn,mul_one,mul_zero,add_zero,←Complex.ofReal_cos,←Complex.ofReal_sin,Kz,
    Za,zero_add]
  have hsin:0<Real.sin (2*QX/3) :=Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Kj])
  rcases hm with h | h<;>rw[h] at Dg
  · have:=aT G0 (by simpa using Dg:UU ((1:ℂ)/3)=1);rw[kR,WY] at this;linarith
  · have nF:UU ((2:ℂ)/3)*UU ((1:ℂ)/3)=1:=by
     rw[←Pd,show (2:ℂ)/3+1/3=((1:ℤ):ℂ) by push_cast;ring,Hj]
    have h2:UU ((2:ℂ)/3)=1:=by simpa using Dg
    rw[h2,one_mul] at nF
    have:=aT G0 nF;rw[kR,WY] at this;linarith
 have:(UU (((-(c+d):ℤ):ℂ)/(3:ℂ))-1)*P5 PB A (8469*k) c d=0:=by linear_combination -h2
 exact(mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr NB)
private lemma FR {n:ℕ}(hn:0<n)(m:ℤ) : (∑k∈QS n,UU (((m*(k:ℤ):ℤ):ℂ)/(n:ℂ))) =
   if (n:ℤ)∣m then(n:ℂ) else 0:=by
 split_ifs with hd
 · rcases hd with ⟨q,rfl⟩
   have:∀k∈QS n,UU (((((n:ℤ)*q)*(k:ℤ):ℤ):ℂ)/(n:ℂ))=1:=λk _=>by
    have CE:(n:ℂ)≠0:=Jp.mpr hn.ne'
    rw[show ((((n:ℤ)*q)*(k:ℤ):ℤ):ℂ)/(n:ℂ)=((q*(k:ℤ):ℤ):ℂ) by
     push_cast;field_simp,Hj]
   rw[QT rfl this,JC,ZL,nsmul_eq_mul,mul_one]
 · let ζ:ℂ:=UU ((m:ℂ)/(n:ℂ))
   have Nu:∀k:ℕ,UU (((m*(k:ℤ):ℤ):ℂ)/(n:ℂ))=ζ^k:=by
    intro k;induction k with
    | zero=>simp[Db]
    | succ k ih =>
      rw[pow_succ,←ih,←Pd];congr 1;push_cast;ring
   have NB:ζ≠1:=by
    intro h1;dsimp only[ζ] at h1;rw[UU,Xs] at h1;rcases h1 with ⟨q,hq⟩
    have gL:(2:ℂ)*(QX:ℂ)*J7≠0 :=aY (aY two_ne_zero (by exact_mod_cast XO)) Wq
    have f9:(m:ℂ)/(n:ℂ)=(q:ℂ) :=aW gL (by linear_combination hq);have CE:(n:ℂ)≠0:=Jp.mpr hn.ne'
    have:(m:ℂ)=(((n:ℤ)*q:ℤ):ℂ):=by push_cast;rw[(div_eq_iff CE).mp f9];ring
    exact hd ⟨q,by exact_mod_cast this⟩
   simp_rw[Nu];rw[geom_sum_eq NB,←Nu n];have CE:(n:ℂ)≠0:=Jp.mpr hn.ne'
   rw[show (((m*(n:ℤ):ℤ):ℂ)/(n:ℂ))=(m:ℂ) by push_cast;field_simp,Hj,sub_self,zero_div]
private lemma Fi {M K:ℕ}(f:ℕ->ℂ) : (∑r∈QS (M*K),f r) =∑x0∈QS M,∑x1∈QS K,f (x0+M*x1):=by
 rcases Q00 M 0 with rfl | hM
 · simp
 have hMp:0<M:=JJ hM;rw[←Zn]
 refine UM (λr _=>(r%M,r/M)) (λp _=>p.1+M*p.2) (λr hr=>Jm.mpr ⟨QW.mpr (VC _ hMp),
   QW.mpr (Wb (QW.mp hr))⟩)
  (λp hp=>by
   rcases Jm.mp hp with ⟨h1,h2⟩
   have NW:=QW.mp h1;have nG:=QW.mp h2
   exact QW.mpr (by nlinarith))
  (λr _=>Nat.mod_add_div r M)
  (λp hp=>by
   rcases Jm.mp hp with ⟨h1,_⟩
   have NW:=QW.mp h1;ext
   · simp[Nat.add_mul_mod_self_left,WW NW]
   · simp[Nat.add_mul_div_left _ _ hMp,Nat.div_eq_of_lt NW])
  (λr _=>by rw[Nat.mod_add_div])
private lemma HH {c1:ℕ}(NV:0<c1)(A B D a' b':ℤ) (DC:A*D-B*((7969329*c1:ℕ):ℤ)=1) :
  P5 PB A (7969329*c1) (a'-2*b') (2*a'-b') =((7969329*c1:ℕ):ℂ)*(1+2*Pg)*PB a' b' *
    UU (((-D*UQ a' b':ℤ):ℂ)/((7969329*c1:ℕ):ℂ)):=by
 let C:ℕ:=7969329*c1;let M:ℕ:=2823*c1;have hC:0<C:=by dsimp[C];positivity
 have cO:C=M*2823:=by dsimp[C,M];ring
 have R7:(C:ℤ)≠0:=by positivity
 have h1:=Hp hC ⟨2823*c1,by dsimp[C];ring⟩ A (a'-2*b') (2*a'-b') (D*a') (D*b')
 have yT:∀x y:ℤ,UU (((A*UQ (x+D*a') (y+D*b')+(y+D*b')*(a'-2*b') - (x+D*a')*(2*a'-b'):ℤ):ℂ)/(C:ℂ)) =
   UU (((-D*UQ a' b':ℤ):ℂ)/(C:ℂ)) *UU (((A*UQ x y:ℤ):ℂ)/(C:ℂ)):=λx y=>by
  rw[←Pd]
  have DO:(A*UQ (x+D*a') (y+D*b')+(y+D*b')*(a'-2*b') -
    (x+D*a')*(2*a'-b')-(-D*UQ a' b'+A*UQ x y))%(C:ℤ)=0 :=
   JN ⟨B*((2*a'-b')*x+(2*b'-a')*y+D*UQ a' b'),by
    unfold UQ;linear_combination ((2*a'-b')*x+(2*b'-a')*y+D*(a'^2-a'*b'+b'^2))*DC⟩
  rw[show (((-D*UQ a' b':ℤ):ℂ)/(C:ℂ)+((A*UQ x y:ℤ):ℂ)/(C:ℂ)) =
   (((-D*UQ a' b'+A*UQ x y:ℤ):ℂ)/(C:ℂ)) by push_cast;ring]
  exact Pa R7 DO
 have M9:aP A (C:ℤ):=⟨D,-B,by linear_combination DC⟩;have Lb:aP A 2823:=by
  rcases M9 with ⟨u0,v0,LK⟩
  exact⟨u0,v0*(2823*(c1:ℤ)),by dsimp[C] at LK;linear_combination LK⟩
 have Dq:∀(f:ℤ->ℤ->ℂ),(∀x0 y0:ℤ,(∀x1 y1:ℤ,f (x0+(M:ℤ)*x1) (y0+(M:ℤ)*y1)=f x0 y0))->
   (∀x0 y0:ℤ,(2823:ℤ)∣A*(2*x0-y0)->(2823:ℤ)∣A*(2*y0-x0)->f x0 y0=f 0 0)->
   (∑r∈QS C,∑s∈QS C,f (r:ℤ) (s:ℤ)*UU (((A*UQ (r:ℤ) (s:ℤ):ℤ):ℂ)/(C:ℂ))) =
   f 0 0*Fl A C:=by
  intro f d4 hf0
  have SP:∀x0 y0:ℕ,(∑x1∈QS 2823,∑y1∈QS 2823,UU (((A*UQ ((x0:ℤ)+(M:ℤ)*(x1:ℤ))
      ((y0:ℤ)+(M:ℤ)*(y1:ℤ)):ℤ):ℂ)/(C:ℂ))) =
    UU (((A*UQ (x0:ℤ) (y0:ℤ):ℤ):ℂ)/(C:ℂ)) *(if (2823:ℤ)∣A*(2*(x0:ℤ)-(y0:ℤ)) then(2823:ℂ) else 0) *
     (if (2823:ℤ)∣A*(2*(y0:ℤ)-(x0:ℤ)) then(2823:ℂ) else 0):=by
   intro x0 y0
   have yK:∀x1 y1:ℕ,UU (((A*UQ ((x0:ℤ)+(M:ℤ)*(x1:ℤ)) ((y0:ℤ)+(M:ℤ)*(y1:ℤ)):ℤ):ℂ)/(C:ℂ)) =
     UU (((A*UQ (x0:ℤ) (y0:ℤ):ℤ):ℂ)/(C:ℂ)) *UU (((A*(2*(x0:ℤ)-(y0:ℤ))*(x1:ℤ):ℤ):ℂ)/(2823:ℂ)) *
      UU (((A*(2*(y0:ℤ)-(x0:ℤ))*(y1:ℤ):ℤ):ℂ)/(2823:ℂ)):=by
    intro x1 y1;rw[←Pd,←Pd]
    have Lz:(((A*UQ ((x0:ℤ)+(M:ℤ)*(x1:ℤ)) ((y0:ℤ)+(M:ℤ)*(y1:ℤ)):ℤ):ℂ)/(C:ℂ)) =
      (((A*UQ (x0:ℤ) (y0:ℤ):ℤ):ℂ)/(C:ℂ) +((A*(2*(x0:ℤ)-(y0:ℤ))*(x1:ℤ):ℤ):ℂ)/(2823:ℂ) +
       ((A*(2*(y0:ℤ)-(x0:ℤ))*(y1:ℤ):ℤ):ℂ)/(2823:ℂ)) +
      ((A*(c1:ℤ)*UQ (x1:ℤ) (y1:ℤ):ℤ):ℂ):=by
     have hMc:(M:ℂ)≠0:=Jp.mpr (by dsimp[M];positivity)
     have n3:(C:ℂ)=(M:ℂ)*2823:=by exact_mod_cast cO
     have hM2:(M:ℂ)=2823*(c1:ℂ):=by dsimp[M];push_cast;ring
     have cM:(M:ℂ)*2823≠0:=aY hMc (by norm_num)
     have Dd:∀x y u v q:ℂ,x=y+u*M+v*M+q*(M*2823)->
       x/(M*2823)=(y/(M*2823)+u/2823+v/2823)+q:=λx y u v q h=>by
      rw[div_eq_iff cM,h];field_simp[hMc]
     rw[n3];exact Dd _ _ _ _ _ (by unfold UQ;push_cast;rw[hM2];ring)
    rw[Lz,PK]
   simp_rw[yK,←J6];have hgy:=FR (by norm_num:0<2823) (A*(2*(y0:ℤ)-(x0:ℤ)))
   have hgx:=FR (by norm_num:0<2823) (A*(2*(x0:ℤ)-(y0:ℤ)))
   rw[show ((2823:ℕ):ℂ)=2823 by norm_num] at hgy hgx;simp_rw[hgy,←Jx,←J6,hgx];ring
  have Nj:∀g:ℤ->ℤ->ℂ,(∀x0 y0 x1 y1:ℤ,g (x0+(M:ℤ)*x1) (y0+(M:ℤ)*y1)=g x0 y0)->(∑r∈QS C,∑s∈QS C,
     g (r:ℤ) (s:ℤ)*UU (((A*UQ (r:ℤ) (s:ℤ):ℤ):ℂ)/(C:ℂ))) =
    ∑x0∈QS M,∑y0∈QS M,g (x0:ℤ) (y0:ℤ) *(UU (((A*UQ (x0:ℤ) (y0:ℤ):ℤ):ℂ)/(C:ℂ)) *
       (if (2823:ℤ)∣A*(2*(x0:ℤ)-(y0:ℤ)) then(2823:ℂ) else 0) *
       (if (2823:ℤ)∣A*(2*(y0:ℤ)-(x0:ℤ)) then(2823:ℂ) else 0)):=by
   intro g hg;simp_rw[cO,Fi];refine QT rfl λx0 _=>?_
   rw[JX];refine QT rfl λy0 _=>?_
   have Hr:∀x1 y1:ℕ,g ((x0+M*x1:ℕ):ℤ) ((y0+M*y1:ℕ):ℤ) *
      UU (((A*UQ ((x0+M*x1:ℕ):ℤ) ((y0+M*y1:ℕ):ℤ):ℤ):ℂ)/(C:ℂ)) =
     g (x0:ℤ) (y0:ℤ) *UU (((A*UQ ((x0:ℤ)+(M:ℤ)*(x1:ℤ)) ((y0:ℤ)+(M:ℤ)*(y1:ℤ)):ℤ):ℂ)/(C:ℂ)) :=
    λx1 y1=>by push_cast;rw[hg (x0:ℤ) (y0:ℤ) (x1:ℤ) (y1:ℤ)]
   have h2:∀n:ℕ,(∑x1∈QS n,∑y1∈QS n,g ((x0+M*x1:ℕ):ℤ) ((y0+M*y1:ℕ):ℤ) *
       UU (((A*UQ ((x0+M*x1:ℕ):ℤ) ((y0+M*y1:ℕ):ℤ):ℤ):ℂ)/(C:ℂ))) =
     g (x0:ℤ) (y0:ℤ)*∑x1∈QS n,∑y1∈QS n,
      UU (((A*UQ ((x0:ℤ)+(M:ℤ)*(x1:ℤ)) ((y0:ℤ)+(M:ℤ)*(y1:ℤ)):ℤ):ℂ)/(C:ℂ)) :=
    λn=>by
     rw[J6];refine QT rfl λx1 _=>?_
     rw[J6];exact QT rfl λy1 _=>Hr x1 y1
   rw[←cO,h2 2823,SP x0 y0]
  rw[Nj f d4];have mA:=Nj (λ_ _=>(1:ℂ)) (λ_ _ _ _=>rfl)
  simp only[one_mul] at mA;unfold Fl;rw[mA,J6];refine QT rfl λx0 _=>?_
  rw[J6];refine QT rfl λy0 _=>?_
  by_cases u6:(2823:ℤ)∣A*(2*(x0:ℤ)-(y0:ℤ))
  · by_cases mK:(2823:ℤ)∣A*(2*(y0:ℤ)-(x0:ℤ))
    · rw[hf0 _ _ u6 mK]
    · simp[mK]
  · simp[u6]
 have NW:P5 PB A C (a'-2*b') (2*a'-b') =UU (((-D*UQ a' b':ℤ):ℂ)/(C:ℂ)) *∑r∈QS C,∑s∈QS C,
     PB ((r:ℤ)+D*a') ((s:ℤ)+D*b') *UU (((A*UQ (r:ℤ) (s:ℤ):ℤ):ℂ)/(C:ℂ)):=by
  rw[h1,J6];refine QT rfl λr _=>?_
  rw[J6];refine QT rfl λs _=>by rw[yT];ring
 rw[NW]
 rw[Dq (λx y=>PB (x+D*a') (y+D*b')) (λx0 y0 x1 y1=>by
   rw[show x0+(M:ℤ)*x1+D*a'=(x0+D*a')+(M:ℤ)*x1 by ring,
    show y0+(M:ℤ)*y1+D*b'=(y0+D*b')+(M:ℤ)*y1 by ring,
    FT _ ⟨(c1:ℤ)*x1,by dsimp[M];ring⟩,
    FS _ ⟨(c1:ℤ)*y1,by dsimp[M];ring⟩])
  (λx0 y0 SW EK=>by
   have hu:(2823:ℤ)∣2*x0-y0:=Lb.symm.dvd_of_dvd_mul_left SW
   have hv:(2823:ℤ)∣2*y0-x0:=Lb.symm.dvd_of_dvd_mul_left EK
   have h3:(x0+y0)%3=0:=by rcases hu with ⟨q1,Ao⟩;rcases hv with ⟨q2,hq2⟩;omega
   have cY:(941:ℤ)∣3*x0:=by
    have:(941:ℤ)∣2*(2*x0-y0)+(2*y0-x0) :=dvd_add (dvd_mul_of_dvd_right (eY (by norm_num) hu) 2)
      (eY (by norm_num) hv)
    simpa[show 2*(2*x0-y0)+(2*y0-x0)=3*x0 by ring] using this
   have cX:(941:ℤ)∣3*y0:=by
    have:(941:ℤ)∣(2*x0-y0)+2*(2*y0-x0) :=dvd_add (eY (by norm_num) hu)
      (dvd_mul_of_dvd_right (eY (by norm_num) hv) 2)
    simpa[show (2*x0-y0)+2*(2*y0-x0)=3*y0 by ring] using this
   have mE:aP (941:ℤ) 3:=⟨-1,314,by norm_num⟩;rw[zero_add,zero_add,add_comm x0,add_comm y0]
   exact HU (D*a') (D*b') x0 y0 h3 (mE.dvd_of_dvd_mul_left cY) (mE.dvd_of_dvd_mul_left cX))]
 simp only[zero_add];have n1:(D:aI)≠0:=by
  intro h0;rcases (J1 D 941).mp h0 with ⟨q,hq⟩
  have u6:(941:ℤ)∣(1:ℤ):=⟨A*q-B*(8469*(c1:ℤ)),by
   have cN:(C:ℤ)=941*(8469*(c1:ℤ)):=by dsimp[C];ring
   rw[hq,cN] at DC;linear_combination -DC⟩
  have L6:(941:ℤ)≤1:=Int.le_of_dvd eV u6;omega
 rw[NX D a' b' n1,LD C hC ⟨2656443*c1,by dsimp[C];ring⟩ A M9];dsimp only[C];have Lu:PG D*PG A=1:=by
  rw[←DR]
  have:(D*A)%3=1:=by
   have cN:(C:ℤ)=3*(2656443*(c1:ℤ)):=by dsimp[C];ring
   have:D*A=1+3*(B*(2656443*(c1:ℤ))):=by linear_combination DC+B*cN
   omega
  simp[PG,this]
 linear_combination ((7969329*c1:ℕ):ℂ)*(1+2*Pg)*PB a' b' *
  UU (((-D*UQ a' b':ℤ):ℂ)/((7969329*c1:ℕ):ℂ))*Lu
private def DD (z:UpperHalfPlane):ℂ :=(1/6:ℂ)*Pb PB z
private lemma Mf (γ:Ji (e6) ℤ) (Qc:(7969329:ℤ)∣γ.1 1 0) : DD∣[(2:ℤ)] γ=DD:=by
 have S6:∀ δ:Ji (e6) ℤ,(7969329:ℤ)∣δ.1 1 0->0≤δ.1 1 0->DD∣[(2:ℤ)] δ=DD:=by
  intro δ hδ AF;rcases eq_or_lt_of_le AF with h0 | hpos'
  · ext z
    have DC:δ.1 0 0*δ.1 1 1=1:=by
     have:=KY δ.1
     rw[δ.2,←h0,mul_zero,sub_zero] at this;exact this.symm
    have EH:(δ.1 0 0=1∧δ.1 1 1=1)∨(δ.1 0 0 = -1∧δ.1 1 1 = -1):=by
     rcases Int.isUnit_iff.mp (XW _ DC) with h | h
     · left;exact⟨h,by nlinarith⟩
     · right;exact⟨h,by nlinarith⟩
    let s:ℤ:=δ.1 0 0*δ.1 0 1;have pB:((δ•z:UpperHalfPlane):ℂ)=(z:ℂ)+(s:ℂ):=by
     rw[K7];simp only[←h0];dsimp only[s];rcases EH with ⟨ha,hd⟩ | ⟨ha,hd⟩
     · simp[ha,hd]
     · simp[ha,hd];ring
    have TT:(DD∣[(2:ℤ)] δ) z=DD (δ•z)*((δ.1 1 1:ℂ)^(-(2:ℤ))):=by rw[JB];congr 2;simp[JR,←h0]
    have SW:(δ.1 1 1:ℂ)^(-(2:ℤ))=1:=by rcases EH with ⟨_,hd⟩ | ⟨_,hd⟩<;>simp[hd]
    rw[TT,SW,mul_one];unfold DD;congr 1;unfold Pb;rw[pB]
    have D4:∀a b:ℤ,UU (UZ (a:ℂ) (b:ℂ)*((z:ℂ)+(s:ℂ))) =UU (UZ (a:ℂ) (b:ℂ)*(z:ℂ)):=λa b=>by
     rw[mul_add,show UZ (a:ℂ) (b:ℂ)*(s:ℂ)=((UQ a b*s:ℤ):ℂ) by
      unfold UZ UQ;push_cast;ring,PK]
    simp_rw[D4]
  · rcases hδ with ⟨g9,tI⟩
    have bC:0<g9:=by nlinarith
    lift g9 to ℕ using bC.le
    have NV:0<g9:=by exact_mod_cast bC
    let C:ℕ:=7969329*g9;have n2:δ.1 1 0=(C:ℤ):=by dsimp[C];exact_mod_cast tI
    have DC:δ.1 0 0*δ.1 1 1-δ.1 0 1*(C:ℤ)=1:=by have:=KY δ.1;rw[δ.2,n2] at this;exact this.symm
    ext z
    have C9:=HX (show 0<C by dsimp[C];positivity) (FT (C:ℤ) ⟨2823*(g9:ℤ),by dsimp[C];ring⟩)
     (FS (C:ℤ) ⟨2823*(g9:ℤ),by dsimp[C];ring⟩) δ n2 z
    change ((λw=>(1/6:ℂ)*Pb PB w)∣[(2:ℤ)] δ) z =(1/6:ℂ)*Pb PB z
    have M5:((λw=>(1/6:ℂ)*Pb PB w)∣[(2:ℤ)] δ) z =(1/6:ℂ)*((Pb PB∣[(2:ℤ)] δ) z):=by
     simp[JB,mul_assoc]
    rw[M5,C9];congr 1
    let g:ℤ×ℤ->ℂ:=λq =>
     P5 PB (δ.1 0 0) C q.1 q.2*((q.1:ℂ)+(q.2:ℂ)*Pg) *
      UU (UZ (q.1:ℂ) (q.2:ℂ)*((z:ℂ)+(δ.1 1 1:ℂ)/(C:ℂ))/3)
    let f:ℤ×ℤ->ℂ:=λp =>
     PB p.1 p.2*((p.1:ℂ)+(p.2:ℂ)*Pg) *UU (UZ (p.1:ℂ) (p.2:ℂ)*(z:ℂ))
    let emb:ℤ×ℤ->ℤ×ℤ:=λp=>(p.1-2*p.2,2*p.1-p.2)
    have Ru:KF emb:=by rintro⟨a1,b1⟩ ⟨a2,b2⟩ h;simp only[emb,Prod.mk.injEq] at h;ext<;>omega
    have yF:∀p:ℤ×ℤ,g (emb p)=(-3*(C:ℂ))*f p:=by
     rintro⟨a',b'⟩;dsimp only[g,f,emb];rw[HH NV (δ.1 0 0) (δ.1 0 1) (δ.1 1 1) a' b' DC]
     have hq:UZ ((a'-2*b':ℤ):ℂ) ((2*a'-b':ℤ):ℂ) =3*UZ (a':ℂ) (b':ℂ):=by unfold UZ;push_cast;ring
     have HZ:((a'-2*b':ℤ):ℂ)+((2*a'-b':ℤ):ℂ)*Pg =(1+2*Pg)*((a':ℂ)+(b':ℂ)*Pg):=by
      push_cast;linear_combination -2*(b':ℂ)*FP
     have he:UU (((-δ.1 1 1*UQ a' b':ℤ):ℂ)/(C:ℂ)) *
       UU (3*UZ (a':ℂ) (b':ℂ)*((z:ℂ)+(δ.1 1 1:ℂ)/(C:ℂ))/3) =
       UU (UZ (a':ℂ) (b':ℂ)*(z:ℂ)):=by
      rw[←Pd];congr 1;unfold UZ UQ;push_cast;ring
     have jU:(1+2*Pg)^2 = -3:=by linear_combination 4*FP
     rw[hq,HZ]
     calc ((C:ℂ)*(1+2*Pg)*PB a' b' *
           UU (((-δ.1 1 1*UQ a' b':ℤ):ℂ)/(C:ℂ))) *
           ((1+2*Pg)*((a':ℂ)+(b':ℂ)*Pg)) *
           UU (3*UZ (a':ℂ) (b':ℂ)*((z:ℂ)+(δ.1 1 1:ℂ)/(C:ℂ))/3)
         = (C:ℂ)*(1+2*Pg)^2*PB a' b'*((a':ℂ)+(b':ℂ)*Pg) *
           (UU (((-δ.1 1 1*UQ a' b':ℤ):ℂ)/(C:ℂ)) *
             UU (3*UZ (a':ℂ) (b':ℂ)*((z:ℂ)+(δ.1 1 1:ℂ)/(C:ℂ))/3)):=by
           ring
       _=(-3*(C:ℂ))*(PB a' b'*((a':ℂ)+(b':ℂ)*Pg) *
           UU (UZ (a':ℂ) (b':ℂ)*(z:ℂ))):=by rw[jU,he];ring
    have zM:∀q:ℤ×ℤ,q∉Set.range emb->g q=0:=by
     rintro⟨c,d⟩ lQ;have Su:(c+d)%3≠0:=by
      intro h0;apply lQ;refine⟨((2*d-c)/3,(d-2*c)/3),?_⟩;simp only[emb,Prod.mk.injEq];omega
     dsimp only[g]
     rw[FY (by dsimp[C];positivity) ⟨941*g9,by dsimp[C];ring⟩ _ c d Su,zero_mul,zero_mul]
    have uT:(∑' q:ℤ×ℤ,g q)=∑' p:ℤ×ℤ,g (emb p) :=(Function.Injective.tsum_eq Ru (λq hq=>by
      by_contra hn;exact hq (zM q hn))).symm
    change (-1/(3*(C:ℂ)))*(∑' q:ℤ×ℤ,g q)=∑' p:ℤ×ℤ,f p;rw[uT];simp_rw[yF];rw[Q08]
    have n3:(C:ℂ)≠0:=Jp.mpr (by dsimp[C];positivity);field_simp
 by_cases AF:0≤γ.1 1 0
 · exact S6 γ Qc AF
 · have xW:DD∣[(2:ℤ)] (-γ)=DD :=S6 (-γ) (by simpa using dvd_neg.mpr Qc) (by
     change 0 ≤ -γ.1 1 0;omega)
   have Dg:DD∣[(2:ℤ)] (-γ)=DD∣[(2:ℤ)] γ:=by
    ext z;simp only[JB];have hs:(-γ)•z=γ•z:=by simp
    rw[hs];refine aT (λw:ℂ=>DD (γ•z)*w) ?_
    have j7:∀w:ℂ,w^(-2:ℤ)=(w^(2:ℕ))⁻¹:=λw=>rfl
    rw[j7,j7];simp only[JR,GR,GP,RingHom.mapMatrix_apply,WH,Y8];have RP:(-γ).1 1 0 = -γ.1 1 0:=rfl
    have jV:(-γ).1 1 1 = -γ.1 1 1:=rfl;rw[RP,jV];push_cast;congr 1;ring
   exact Dg.symm.trans xW
private lemma Na (n:ℕ) : (Ph n).card≤10*n+1:=by
 rcases Q00 n 0 with rfl | hn
 · have:Ph 0={0}:=by
    ext z;simp[UX,PW]
   rw[this];exact le_rfl
 have Dd:Ph n ⊆ (Jd (-2*(n:ℤ)) (2*(n:ℤ))).biUnion (λb =>
    (Jk (λa:ℤ=>(2*a-b)^2=4*(n:ℤ)-3*b^2) (Jd (-2*(n:ℤ)) (2*(n:ℤ)))).image (λa=>(⟨a,b⟩:UN))):=by
  intro z hz;rw[UX] at hz;have h4:(2*z.a-z.b)^2+3*z.b^2=4*(n:ℤ):=by unfold US at hz;linarith
  have h4a:(2*z.b-z.a)^2+3*z.a^2=4*(n:ℤ):=by unfold US at hz;linarith
  have f4:(1:ℤ)≤(n:ℤ):=by exact_mod_cast JJ hn
  refine Finset.mem_biUnion.mpr ⟨z.b,Jy.mpr ⟨by nlinarith [eP (2*z.a-z.b)],
   by nlinarith [eP (2*z.a-z.b)]⟩,JE.mpr ⟨z.a,QY.mpr ⟨Jy.mpr ⟨by nlinarith [eP (2*z.b-z.a)],
     by nlinarith [eP (2*z.b-z.a)]⟩,by linarith⟩,rfl⟩⟩
 refine eE (ZW Dd) ?_
 refine eE Finset.card_biUnion_le ?_
 have h2:∀b∈Jd (-2*(n:ℤ)) (2*(n:ℤ)),((Jk (λa:ℤ=>(2*a-b)^2=4*(n:ℤ)-3*b^2)
    (Jd (-2*(n:ℤ)) (2*(n:ℤ)))).image (λa=>(⟨a,b⟩:UN))).card≤2:=by
  intro b _;refine eE U9 ?_
  let S:=Jk (λa:ℤ=>(2*a-b)^2=4*(n:ℤ)-3*b^2) (Jd (-2*(n:ℤ)) (2*(n:ℤ)));by_cases NB:S.Nonempty
  · rcases NB with ⟨a0,CH⟩
    have c5:=(QY.mp CH).2
    have:S⊆{a0,b-a0}:=λa ha=>by
     have bL:=(QY.mp ha).2
     rcases sq_eq_sq_iff_eq_or_eq_neg.mp (bL.trans c5.symm) with h | h <;>
      simp[show a=a0∨a=b-a0 by omega]
    exact eE (ZW this) Finset.card_le_two
  · have he:S = ∅ := Finset.not_nonempty_iff_eq_empty.mp NB
    change S.card≤2;simp[he]
 refine eE (Y1 _ _ 2 h2) ?_
 rw[Ul,smul_eq_mul];have h1:1≤n:=JJ hn
 have h2:(2*(n:ℤ)+1 - -2*(n:ℤ)).toNat=4*n+1:=by
  have AF:0≤2*(n:ℤ)+1 - -2*(n:ℤ):=by omega
  exact VS.inj ((Jh AF).trans (show 2*(n:ℤ)+1 - -2*(n:ℤ)=((4*n+1:ℕ):ℤ) by push_cast;ring))
 rw[h2];omega
private lemma NT {n:ℕ}{w:UN}(hw:w∈Ph n) : ‖P6 w‖≤4*(n:ℝ):=by
 rw[UX] at hw;have h4:(2*w.a-w.b)^2+3*w.b^2=4*(n:ℤ):=by unfold US at hw;linarith
 have h4a:(2*w.b-w.a)^2+3*w.a^2=4*(n:ℤ):=by unfold US at hw;linarith
 have ha : |w.a| ≤ 2*(n:ℤ):=abs_le.mpr ⟨by nlinarith [eP (2*w.b-w.a),eP (w.a+1)],
  by nlinarith [eP (2*w.b-w.a),eP (w.a-1)]⟩
 have hb : |w.b| ≤ 2*(n:ℤ):=abs_le.mpr ⟨by nlinarith [eP (2*w.a-w.b)],by nlinarith [eP (2*w.a-w.b)]⟩
 have bL : ‖(w.a:ℂ)‖≤2*(n:ℝ):=by rw[show ‖(w.a:ℂ)‖ = |(w.a:ℝ)| by simp];exact_mod_cast ha
 have bF : ‖(w.b:ℂ)‖≤2*(n:ℝ):=by rw[show ‖(w.b:ℂ)‖ = |(w.b:ℝ)| by simp];exact_mod_cast hb
 change ‖(w.a:ℂ)+(w.b:ℂ)*Pg‖≤4*(n:ℝ)
 calc ‖(w.a:ℂ)+(w.b:ℂ)*Pg‖≤‖(w.a:ℂ)‖+‖(w.b:ℂ)‖*‖Pg‖:=by
       simpa[norm_mul] using norm_add_le (w.a:ℂ) ((w.b:ℂ)*Pg)
   _≤2*(n:ℝ)+2*(n:ℝ)*1:=by rw[HJ];linarith
   _=4*(n:ℝ):=by ring
private lemma PQ {h:ℝ}(_hh:h≠0)(n:ℕ)(z:ℂ) : Jb h z^n=UU ((n:ℂ)*z/(h:ℂ)):=by
 simp only[Jb,←KQ,UU];congr 1;field_simp
private lemma FI {h:ℝ}(hh:0<h)(β:ℤ->ℤ->ℂ) {B:ℝ} (hB:0≤B) (Qa:∀a b,‖β a b‖≤B) :
  let c:ℕ->ℂ:=λn =>
   if n=0 then 0 else ∑w∈Ph n,β w.a w.b*P6 w
  (c 0=0) ∧
  (∀n:ℕ,‖c n‖≤(44*B)*(n:ℝ)^2) ∧
  (∀z:UpperHalfPlane,(∑' p:ℤ×ℤ,β p.1 p.2*((p.1:ℂ)+(p.2:ℂ)*Pg) *
    UU (UZ (p.1:ℂ) (p.2:ℂ)*(z:ℂ)/(h:ℂ))) =
   ∑' n:ℕ,c n*Jb h (z:ℂ)^n):=by
 intro c;refine⟨rfl,λn=>?_,λz=>?_⟩
 · rcases Q00 n 0 with rfl | hn
   · simp[c]
   have f4:(1:ℝ)≤(n:ℝ):=by exact_mod_cast JJ hn
   dsimp only[c];rw[if_neg hn];refine eE (norm_sum_le _ _) ?_
   have D4:∀w∈Ph n,‖β w.a w.b*P6 w‖≤4*B*(n:ℝ):=λw hw=>by
    rw[norm_mul]
    calc ‖β w.a w.b‖*‖P6 w‖≤B*(4*(n:ℝ)) :=
          mul_le_mul (Qa _ _) (NT hw) (eQ _) hB
      _=4*B*(n:ℝ):=by ring
   refine eE (Y1 _ _ _ D4) ?_
   rw[nsmul_eq_mul];have Hh:((Ph n).card:ℝ)≤11*(n:ℝ):=by
    have:((Ph n).card:ℝ)≤10*(n:ℝ)+1:=by exact_mod_cast Na n
    linarith
   calc ((Ph n).card:ℝ)*(4*B*(n:ℝ))
       ≤ (11*(n:ℝ))*(4*B*(n:ℝ)) :=
         eS Hh (by positivity)
     _=(44*B)*(n:ℝ)^2:=by ring
 · let w':UpperHalfPlane:=⟨(z:ℂ)/(h:ℂ),by
    have:((z:ℂ)/(h:ℂ)).im=z.im/h:=Complex.div_ofReal_im (z:ℂ) h
    rw[this];exact eN z.2 hh⟩
   have Nf:aR (λp:ℤ×ℤ=>β p.1 p.2*((p.1:ℂ)+(p.2:ℂ)*Pg) *UU (UZ (p.1:ℂ) (p.2:ℂ)*(z:ℂ)/(h:ℂ))):=by
    simpa[w',mul_div_assoc] using PY hB Qa w'
   rw[←(HasSum.tsum_fiberwise Nf.hasSum (λp:ℤ×ℤ=>(UQ p.1 p.2).toNat)).tsum_eq]
   refine tsum_congr λn=>?_
   have Mu:∀p:ℤ×ℤ,(UQ p.1 p.2).toNat=n↔(⟨p.1,p.2⟩:UN)∈Ph n:=by
    intro p;rw[UX];have AF:0≤UQ p.1 p.2:=P3 ⟨p.1,p.2⟩
    change (UQ p.1 p.2).toNat=n↔UQ p.1 p.2=(n:ℤ);constructor
    · intro h;rw[←h,Jh AF]
    · intro h;rw[h,Zf]
   rcases Q00 n 0 with rfl | hn
   · simp only[c,↓reduceIte,zero_mul]
     convert tsum_zero with x
     have h0:(⟨x.1.1,x.1.2⟩:UN)=0 :=PW.mp (by simpa using (UX.mp ((Mu x.1).mp x.2)))
     have RG:x.1.1=0:=aT UN.a h0;have Nv:x.1.2=0:=aT UN.b h0;simp[RG,Nv]
   · dsimp only[c];rw[if_neg hn,PQ hh.ne',Jx]
     let S:Finset (ℤ×ℤ):=(Ph n).image (λw=>(w.a,w.b))
     have rS:(∑' x:{p:ℤ×ℤ // (UQ p.1 p.2).toNat=n},β x.1.1 x.1.2*((x.1.1:ℂ)+(x.1.2:ℂ)*Pg) *
        UU (UZ (x.1.1:ℂ) (x.1.2:ℂ)*(z:ℂ)/(h:ℂ))) =
       ∑p∈S,β p.1 p.2*((p.1:ℂ)+(p.2:ℂ)*Pg) *UU (UZ (p.1:ℂ) (p.2:ℂ)*(z:ℂ)/(h:ℂ)):=by
      let St:Finset {p:ℤ×ℤ // (UQ p.1 p.2).toNat=n} :=
       @Finset.subtype (ℤ×ℤ) (λp=>(UQ p.1 p.2).toNat=n) (λ_=>inferInstance) S
      refine(tsum_eq_sum (s:=St) (λx hx =>
       (hx (Wl.mpr (JE.mpr ⟨⟨x.1.1,x.1.2⟩,(Mu x.1).mp x.2,rfl⟩))).elim)).trans ?_
      exact Kd (λx _=>x.1) (λx hx=>Wl.mp hx) (λ_ _ _ _ h=>KJ h)
       (λp hp=>⟨⟨p,by rcases JE.mp hp with ⟨w,hw,he⟩;rw[←he];exact(Mu (w.a,w.b)).mpr hw⟩,
        Wl.mpr hp,rfl⟩) (λ_ _=>rfl)
     refine rS.trans ?_
     have Ce:(∑p∈S,β p.1 p.2*((p.1:ℂ)+(p.2:ℂ)*Pg) *UU (UZ (p.1:ℂ) (p.2:ℂ)*(z:ℂ)/(h:ℂ))) =
       ∑w∈Ph n,β w.a w.b*((w.a:ℂ)+(w.b:ℂ)*Pg) *UU (UZ (w.a:ℂ) (w.b:ℂ)*(z:ℂ)/(h:ℂ)) :=
      Kd (λp _=>⟨p.1,p.2⟩) (λp hp=>by rcases JE.mp hp with ⟨w,hw,he⟩;rwa[←he])
       (λ_ _ _ _ h=>Zy (aT UN.a h) (aT UN.b h))
       (λw hw=>⟨(w.a,w.b),JE.mpr ⟨w,hw,rfl⟩,rfl⟩) (λ_ _=>rfl)
     refine Ce.trans (QT rfl λw hw=>?_)
     have hq:UZ (w.a:ℂ) (w.b:ℂ)=(n:ℂ):=by
      have:=UX.mp hw;change w.a^2-w.a*w.b+w.b^2=(n:ℤ) at this
      unfold UZ;exact_mod_cast this
     have he:P6 w=(w.a:ℂ)+(w.b:ℂ)*Pg:=rfl;rw[hq,he]
private lemma PZ {h:ℝ}(hh:0<h)(F:UpperHalfPlane->ℂ) (c:ℕ->ℂ) (R6:c 0=0) {C:ℝ} (hC:0≤C)
  (Cq:∀n:ℕ,‖c n‖≤C*(n:ℝ)^2)
  (cJ:F=λz:UpperHalfPlane=>∑' n:ℕ,c n*Jb h (z:ℂ)^n)
  (m:ℕ) :
  (QU h F).coeff m=c m:=by
 have AK:∀(G:UpperHalfPlane->ℂ),MDiff G->Ki G->(∀z:UpperHalfPlane,G z=∑' n:ℕ,c n*Jb h (z:ℂ)^n)->
   (∀z:UpperHalfPlane,aS (λn:ℕ=>c n•Jb h (z:ℂ)^n) (G z))->
   (QU h G).coeff m=c m:=by
  intro G gP hzG hG hhG
  have Nh:Jq (G∘QV) h:=λw=>by
   by_cases hw:0<w.im
   · have uI:0<(w+(h:ℂ)).im:=by simp[hw]
     simp only[Kt,Jj hw,Jj uI,hG];refine tsum_congr λn=>?_
     rw[PQ hh.ne',PQ hh.ne'];have hhc:(h:ℂ)≠0:=V4.mpr hh.ne'
     rw[show (n:ℂ)*(w+(h:ℂ))/(h:ℂ)=(n:ℂ)*w/(h:ℂ)+((n:ℤ):ℂ) by
      push_cast;rw[mul_add,add_div,mul_div_cancel_right₀ _ hhc],PK]
   · have uI:(w+(h:ℂ)).im≤0:=by simp;linarith
     simp only[Kt,Jw uI,Jw (le_of_not_gt hw)]
  exact D2 hh (JV hh Nh gP hzG.isBoundedAtImInfty) hhG m
 rcases F6 hh c R6 hC Cq with ⟨_,s4,RU,yD⟩
 rw[cJ];exact AK _ s4 RU (λ_=>rfl) yD
private lemma Dl (z:UpperHalfPlane) : DD z=∑' n:ℕ,F0 n*Jb 1 (z:ℂ)^n:=by
 rcases FI eV PB zero_le_one HV with ⟨_,_,Dg⟩
 unfold DD Pb;have h1:=Dg z;simp only[Wf,div_one] at h1;rw[h1,←Q08];refine tsum_congr λn=>?_
 unfold F0;split_ifs<;>simp[PB,mul_assoc]
private lemma Ha (n:ℕ) : ‖F0 n‖≤44*(n:ℝ)^2:=by
 rcases FI eV PB zero_le_one HV with ⟨_,hb,_⟩
 rcases Q00 n 0 with rfl | hn
 · simp[F0]
 have TA:=hb n;simp only[if_neg hn,mul_one] at TA;unfold F0;rw[if_neg hn,norm_mul]
 have : ‖(1/6:ℂ)‖≤1:=by norm_num
 exact eE (eS this (eQ _)) (by simpa[PB] using TA)
private def fE:aO (Z1 7969329) 2 where
 toFun:=DD
 slash_action_eq':=by
  rintro _ ⟨γ,Qc,rfl⟩;exact Mf γ ((J1 _ 7969329).mp (CongruenceSubgroup.Gamma0_mem.mp Qc))
 holo':=by
  rcases F6 eV F0 (by simp[F0]) (by norm_num:(0:ℝ)≤44) Ha with ⟨_,s4,_,_⟩
  have Dg:(λz:UpperHalfPlane=>∑' n:ℕ,F0 n*Jb 1 (z:ℂ)^n)=DD :=Q03 λz=>(Dl z).symm
  rwa[Dg] at s4
 zero_at_cusps':=by
  intro c hc;rw[Kh] at hc;rw[OnePoint.isZeroAt_iff_forall_SL2Z hc];intro γ _
  have hz:=PX (by norm_num:0<2823) (FT 2823 (eX _)) (FS 2823 (eX _)) γ
  have M5:DD∣[(2:ℤ)] γ=λw=>(1/6:ℂ)*((Pb PB∣[(2:ℤ)] γ) w):=by ext w;simp[DD,JB,mul_assoc]
  rw[Xu] at hz ⊢;intro ε hε;rcases hz (6*ε) (by positivity) with ⟨A,hA⟩
  refine⟨A,λz r8=>?_⟩
  have l3:(DD∣[(2:ℤ)] γ) z=(1/6:ℂ)*(Pb PB∣[(2:ℤ)] γ) z:=congrFun M5 z
  have hAz : ‖(Pb PB∣[(2:ℤ)] γ) z‖≤6*ε:=hA z r8;have hn6 : ‖(1/6:ℂ)‖=(1/6:ℝ):=by norm_num
  rw[l3,norm_mul,hn6];linarith
private lemma F4 (n:ℕ) : (QU 1 (fE:UpperHalfPlane->ℂ)).coeff n=F0 n :=PZ eV DD F0 (by simp[F0])
  (by norm_num) Ha (Q03 Dl) n
private lemma ND : OMA.S_mo_207238.IsAttachedCuspForm PP 7969329 fE :=
 ⟨by norm_num,λn hn=>(F4 n).trans (DW n hn)⟩
private lemma Hv:KF UO:=by intro i j h;fin_cases i<;>fin_cases j<;>simp[UO] at h ⊢
private lemma Mg:Ph 1=J2.image UO:=by
 ext z;simp only[UX,WP,UT,JE,J5,true_and];exact⟨λ⟨i,h⟩=>⟨i,h.symm⟩,λ⟨i,h⟩=>⟨i,h.symm⟩⟩
private lemma Dt {C:ℕ}(hC:0<C)(TJ:2823∣C) {h:ℕ} (_hh:0<h) (_h3:(h:ℝ)=1∨(h:ℝ)=3)
  (rK:(h:ℝ)=1->∀c d:ℤ,(c+d)%3≠0->P5 PB 1 C c d=0)
  (γ:Ji (e6) ℤ)
  (hγ0:γ.1 0 0=1) (Qd:γ.1 1 0=(C:ℤ)) (hγ1:γ.1 1 1=1) :
  (QU (if h=1 then(1:ℝ) else 3) ((fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] γ)).coeff (if h=1 then 1 else 3) =
  (-1/(18*(C:ℂ)))*UU ((1:ℂ)/(C:ℂ)) *∑i:e7,P5 PB 1 C ((UO i).a-2*(UO i).b) (2*(UO i).a-(UO i).b) *
    ((((UO i).a-2*(UO i).b:ℤ):ℂ) +(((2*(UO i).a-(UO i).b:ℤ):ℂ)*Pg)):=by
 have hB:∀c d:ℤ,‖P5 PB 1 C c d‖≤((C:ℝ)^2):=λc d=>by
  unfold P5;refine eE (norm_sum_le _ _) ?_
  have hi:∀r∈QS C,‖∑s∈QS C,PB (r:ℤ) (s:ℤ) *UU (((1*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ)/(C:ℂ))‖ ≤
    (C:ℝ):=λr _=>by
   refine eE (norm_sum_le _ _) ?_
   have hj:∀s∈QS C,‖PB (r:ℤ) (s:ℤ) *UU (((1*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ)/(C:ℂ))‖ ≤
     1:=λs _=>by
    rw[norm_mul];have he : ‖UU (((1*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ) /(C:ℂ))‖=1:=by
     unfold UU
     rw[show 2*(QX:ℂ)*J7 *(((1*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ)/(C:ℂ)) =
      (((2*QX*((1*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℝ) /(C:ℝ):ℝ):ℂ)*J7) by push_cast;ring,
      VD]
    rw[he,mul_one];exact HV _ _
   simpa using Y1 _ _ 1 hj
  simpa[sq] using Y1 _ _ (C:ℝ) hi
 have C9:∀z:UpperHalfPlane,((fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] γ) z =(-1/(18*(C:ℂ))) *
    ∑' q:ℤ×ℤ,(P5 PB 1 C q.1 q.2 *UU (((UQ q.1 q.2:ℤ):ℂ)/(3*(C:ℂ)))) *((q.1:ℂ)+(q.2:ℂ)*Pg) *
     UU (UZ (q.1:ℂ) (q.2:ℂ)*(z:ℂ)/3):=λz=>by
  have hm:=HX hC (FT _ (by exact_mod_cast TJ)) (FS _ (by exact_mod_cast TJ)) γ Qd z
  have M5:((fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] γ) z =(1/6:ℂ)*((Pb PB∣[(2:ℤ)] γ) z):=by
   change (DD∣[(2:ℤ)] γ) z=_;simp[DD,JB,mul_assoc]
  rw[M5,hm,hγ0,hγ1,←mul_assoc,show (1/6:ℂ)*(-1/(3*(C:ℂ))) = -1/(18*(C:ℂ)) by ring];congr 1
  refine tsum_congr λq=>?_
  have he:UU (UZ (q.1:ℂ) (q.2:ℂ)*((z:ℂ)+((1:ℤ):ℂ)/(C:ℂ))/3) =UU (((UQ q.1 q.2:ℤ):ℂ)/(3*(C:ℂ))) *
     UU (UZ (q.1:ℂ) (q.2:ℂ)*(z:ℂ)/3):=by
   rw[←Pd];congr 1;unfold UZ UQ;push_cast;ring
  rw[he];ring
 have hβn:∀c d:ℤ,‖P5 PB 1 C c d*UU (((UQ c d:ℤ):ℂ)/(3*(C:ℂ)))‖ ≤(C:ℝ)^2:=λc d=>by
  rw[norm_mul];have he : ‖UU (((UQ c d:ℤ):ℂ)/(3*(C:ℂ)))‖=1:=by
   unfold UU
   rw[show 2*(QX:ℂ)*J7*(((UQ c d:ℤ):ℂ)/(3*(C:ℂ))) =(((2*QX*((UQ c d:ℤ):ℝ)/(3*(C:ℝ)):ℝ):ℂ)*J7) by
     push_cast;ring,VD]
  rw[he,mul_one];exact hB c d
 let emb:UN->UN:=λu=>⟨u.a-2*u.b,2*u.a-u.b⟩
 have Ru:KF emb:=λu v h=>by
  have h1:=aT UN.a h;have h2:=aT UN.b h;dsimp[emb] at h1 h2;exact UN.ext (by omega) (by omega)
 have xU:Ph 3=J2.image (emb∘UO):=by
  ext w;simp only[UX,ZV,JE,J5,true_and,Kt];constructor
  · intro hw
    have Su:(w.a+w.b)%3=0:=by
     have h3:(w.a+w.b)^2%3=0:=by
      have:(w.a+w.b)^2=3*(w.a*w.b+1):=by unfold US at hw;linarith
      omega
     have hm:(w.a+w.b)%3=0∨(w.a+w.b)%3=1∨(w.a+w.b)%3=2:=by omega
     rw[sq,XR] at h3;rcases hm with h | h | h<;>simp[h] at h3 ⊢
    let u:UN:=⟨(2*w.b-w.a)/3,(w.b-2*w.a)/3⟩
    have Td:emb u=w:=UN.ext (by dsimp[emb,u];omega) (by dsimp[emb,u];omega);have N5:US u=1:=by
     have:US (emb u)=3*US u:=by unfold US;dsimp[emb];ring
     linarith [Td▸this]
    rcases (UT u).mp N5 with ⟨i,hi⟩
    exact⟨i,hi▸Td⟩
  · rintro⟨i,rfl⟩
    have hi:US (UO i)=1:=(UT _).mpr ⟨i,rfl⟩
    change ((UO i).a-2*(UO i).b)^2 - ((UO i).a-2*(UO i).b)*(2*(UO i).a-(UO i).b) +
     (2*(UO i).a-(UO i).b)^2=3
    unfold US at hi;linarith
 by_cases sM:h=1
 · simp only[sM,↓reduceIte]
   have hv:=rK (by simp[sM])
   let β1:ℤ->ℤ->ℂ:=λa' b' =>
    P5 PB 1 C (a'-2*b') (2*a'-b') *UU (((UQ a' b':ℤ):ℂ)/(C:ℂ))*(1+2*Pg)
   have aD : ‖(1+2*Pg:ℂ)‖≤3:=by
    calc ‖(1:ℂ)+2*Pg‖≤‖(1:ℂ)‖+‖(2:ℂ)*Pg‖:=norm_add_le _ _
      _=3:=by rw[norm_mul,HJ];norm_num
   have hβ1:∀a' b',‖β1 a' b'‖≤3*(C:ℝ)^2:=λa' b'=>by
    dsimp[β1];rw[norm_mul,norm_mul];have he : ‖UU (((UQ a' b':ℤ):ℂ)/(C:ℂ))‖=1:=by
     unfold UU
     rw[show 2*(QX:ℂ)*J7*(((UQ a' b':ℤ):ℂ)/(C:ℂ)) =(((2*QX*((UQ a' b':ℤ):ℝ)/(C:ℝ):ℝ):ℂ)*J7) by
       push_cast;ring,VD]
    rw[he,mul_one]
    calc ‖P5 PB 1 C (a'-2*b') (2*a'-b')‖*‖(1+2*Pg:ℂ)‖
        ≤ (C:ℝ)^2*3:=mul_le_mul (hB _ _) aD (eQ _) (by positivity)
      _=3*(C:ℝ)^2:=by ring
   rcases FI eV β1 (by positivity) hβ1 with ⟨R6,Cq,x5⟩
   let K:ℂ := -1/(18*(C:ℂ))
   have hF:∀z:UpperHalfPlane,((fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] γ) z =
     ∑' n:ℕ,(K*(if n=0 then 0 else ∑w∈Ph n,β1 w.a w.b*P6 w)) *Jb 1 (z:ℂ)^n:=λz=>by
    rw[C9 z]
    have rS:(∑' q:ℤ×ℤ,(P5 PB 1 C q.1 q.2 *UU (((UQ q.1 q.2:ℤ):ℂ)/(3*(C:ℂ)))) *((q.1:ℂ)+(q.2:ℂ)*Pg) *
       UU (UZ (q.1:ℂ) (q.2:ℂ)*(z:ℂ)/3)) =
      ∑' p:ℤ×ℤ,β1 p.1 p.2*((p.1:ℂ)+(p.2:ℂ)*Pg) *UU (UZ (p.1:ℂ) (p.2:ℂ)*(z:ℂ)/(1:ℝ)):=by
     have fR:KF (λp:ℤ×ℤ=>(p.1-2*p.2,2*p.1-p.2)):=by
      rintro⟨a1,b1⟩ ⟨a2,b2⟩ h;simp only[Prod.mk.injEq] at h;ext<;>omega
     have vV:Uv (λq:ℤ×ℤ=>(P5 PB 1 C q.1 q.2 *
       UU (((UQ q.1 q.2:ℤ):ℂ)/(3*(C:ℂ))))*((q.1:ℂ)+(q.2:ℂ)*Pg) *
       UU (UZ (q.1:ℂ) (q.2:ℂ)*(z:ℂ)/3)) ⊆
       Set.range (λp:ℤ×ℤ=>(p.1-2*p.2,2*p.1-p.2)):=λq NB=>by
      have Su:(q.1+q.2)%3=0:=by by_contra h0;exact NB (by dsimp only;rw[hv q.1 q.2 h0];ring)
      exact⟨((2*q.2-q.1)/3,(q.2-2*q.1)/3),by dsimp only;exact Zy (by omega) (by omega)⟩
     refine(fR.tsum_eq vV).symm.trans (tsum_congr λ⟨a',b'⟩=>by
     dsimp only[β1]
     have hqz:((UQ (a'-2*b') (2*a'-b'):ℤ):ℂ)/(3*(C:ℂ)) =
       ((UQ a' b':ℤ):ℂ)/(C:ℂ):=by unfold UQ;push_cast;ring
     have xG:UZ ((a'-2*b':ℤ):ℂ) ((2*a'-b':ℤ):ℂ)*(z:ℂ)/3 =UZ (a':ℂ) (b':ℂ)*(z:ℂ)/((1:ℝ):ℂ):=by
      unfold UZ;push_cast;ring
     have HZ:((a'-2*b':ℤ):ℂ)+((2*a'-b':ℤ):ℂ)*Pg =(1+2*Pg)*((a':ℂ)+(b':ℂ)*Pg):=by
      push_cast;linear_combination -2*(b':ℂ)*FP
     rw[hqz,xG,HZ];ring)
    rw[rS,x5 z,←Q08];refine tsum_congr λn=>by ring
   rw[PZ eV _ _ (by simp) (show 0≤‖K‖*(44*(3*(C:ℝ)^2)) by positivity)
    (λn=>by rw[norm_mul,mul_assoc];exact eR (Cq n) (eQ K))
    (Q03 hF) 1]
   simp only[Q0g,↓reduceIte,Mg,YH (λi _ j _ h=>Hv h),K,β1];rw[mul_assoc];refine aT (K * ·) ?_
   rw[J6];refine QT rfl λi _=>?_
   have Ao:UQ (UO i).a (UO i).b=1:=(UT _).mpr ⟨i,rfl⟩
   have HZ:(1+2*Pg)*P6 (UO i) =(((UO i).a-2*(UO i).b:ℤ):ℂ) +((2*(UO i).a-(UO i).b:ℤ):ℂ)*Pg:=by
    change (1+2*Pg)*(((UO i).a:ℂ)+((UO i).b:ℂ)*Pg)=_;push_cast;linear_combination 2*((UO i).b:ℂ)*FP
   rw[Ao,Vr]
   linear_combination P5 PB 1 C ((UO i).a-2*(UO i).b) (2*(UO i).a-(UO i).b)*UU (1/(C:ℂ))*HZ
 · simp only[sM,↓reduceIte]
   rcases FI (by norm_num:(0:ℝ)<3) (λc d=>P5 PB 1 C c d*UU (((UQ c d:ℤ):ℂ)/(3*(C:ℂ))))
    (by positivity) hβn with ⟨_,Cq,x5⟩
   let K:ℂ := -1/(18*(C:ℂ))
   have hF:∀z:UpperHalfPlane,((fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] γ) z =
     ∑' n:ℕ,(K*(if n=0 then 0 else ∑w∈Ph n,(P5 PB 1 C w.a w.b*UU (((UQ w.a w.b:ℤ):ℂ)/(3*(C:ℂ)))) *
       P6 w)) *
      Jb 3 (z:ℂ)^n:=λz=>by
    rw[C9 z];have hs:=x5 z;rw[show ((3:ℝ):ℂ)=3 by norm_num] at hs
    rw[hs,←Q08];exact tsum_congr λn=>by dsimp;ring
   rw[PZ (by norm_num:(0:ℝ)<3) _ _ (by simp) (show 0≤‖K‖*(44*(C:ℝ)^2) by positivity)
    (λn=>by rw[norm_mul,mul_assoc];exact eR (Cq n) (eQ K))
    (Q03 hF) 3]
   simp only[show (3:ℕ)≠0 by norm_num,↓reduceIte,xU,K]
   have SQ:(∑w∈J2.image (emb∘UO),P5 PB 1 C w.a w.b*UU (((UQ w.a w.b:ℤ):ℂ)/(3*(C:ℂ)))*P6 w) =
     ∑i:e7,P5 PB 1 C (emb (UO i)).a (emb (UO i)).b *
      UU (((UQ (emb (UO i)).a (emb (UO i)).b:ℤ):ℂ)/(3*(C:ℂ))) *
      P6 (emb (UO i)) :=
    YH (λi _ j _ h=>Hv (Ru h))
   rw[SQ,mul_assoc];refine aT (K * ·) ?_
   rw[J6];refine QT rfl λi _=>?_
   have qQ:UQ (emb (UO i)).a (emb (UO i)).b=3:=by
    have hi:US (UO i)=1:=(UT _).mpr ⟨i,rfl⟩;unfold UQ;dsimp[emb];unfold US at hi;linarith
   rw[qQ,show (((3:ℤ):ℂ)/(3*(C:ℂ)))=(1:ℂ)/(C:ℂ) by push_cast;ring]
   have hec:P6 (emb (UO i)) =(((UO i).a-2*(UO i).b:ℤ):ℂ)+((2*(UO i).a-(UO i).b:ℤ):ℂ)*Pg:=rfl
   rw[hec];dsimp only[emb];push_cast;ring
private lemma DK {m n:ℕ}(hm:0<m)(hn:0<n) (D6:KB m n) (f:ℤ->ℂ) (Nh:∀x,f (x+((m*n:ℕ):ℤ))=f x) :
  (∑r∈QS (m*n),f (r:ℤ)) =∑a∈QS m,∑b∈QS n,f ((n:ℤ)*(a:ℤ)+(m:ℤ)*(b:ℤ)):=by
 have f9:0<m*n:=Nat.mul_pos hm hn;have Ca:((m*n:ℕ):ℤ)≠0:=by positivity
 have DO:∀x:ℤ,f (x%((m*n:ℕ):ℤ))=f x:=λx=>by
  have Hr:∀q:ℤ,∀y:ℤ,f (y+q*((m*n:ℕ):ℤ))=f y:=λq=>by
   refine Vk q (by simp) (λk hk y=>?_) (λk hk y=>?_)
   · rw[show y+((k:ℤ)+1)*((m*n:ℕ):ℤ) =y+(k:ℤ)*((m*n:ℕ):ℤ)+((m*n:ℕ):ℤ) by ring,Nh,hk]
   · have:=Nh (y+(-(k:ℤ)-1)*((m*n:ℕ):ℤ))
     rw[show y+(-(k:ℤ)-1)*((m*n:ℕ):ℤ)+((m*n:ℕ):ℤ) =y + -(k:ℤ)*((m*n:ℕ):ℤ) by ring] at this
     rw[←this,hk]
  have h1:=Hr (x/((m*n:ℕ):ℤ)) (x%((m*n:ℕ):ℤ));rw[mul_comm _ ((m*n:ℕ):ℤ),YL] at h1;exact h1.symm
 let g:Fin m×Fin n->Fin (m*n):=λp =>
  ⟨(((n:ℤ)*(p.1.1:ℤ)+(m:ℤ)*(p.2.1:ℤ))%((m*n:ℕ):ℤ)).toNat,(Zg (Jc _ Ca)).mpr (Ju _ (by positivity))⟩
 have fV:KF g:=by
  rintro⟨a1,b1⟩ ⟨a2,b2⟩ h;have he:=aT (λx:Fin (m*n)=>(x.1:ℤ)) h;simp only[g,Jh (Jc _ Ca)] at he
  have DB:((m*n:ℕ):ℤ) ∣ ((n:ℤ)*((a1.1:ℤ)-(a2.1:ℤ))+(m:ℤ)*((b1.1:ℤ)-(b2.1:ℤ))):=by
   rcases Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he with h0
   exact KC (by
    simpa[show (n:ℤ)*a1.1+(m:ℤ)*b1.1-((n:ℤ)*a2.1+(m:ℤ)*b2.1) =
     (n:ℤ)*(a1.1-a2.1)+(m:ℤ)*(b1.1-b2.1) by ring] using h0)
  have yO:(m:ℤ)∣(a1.1:ℤ)-(a2.1:ℤ):=by
   have:(m:ℤ)∣(n:ℤ)*((a1.1:ℤ)-(a2.1:ℤ)):=by
    have h1:(m:ℤ)∣(n:ℤ)*(a1.1-a2.1)+(m:ℤ)*(b1.1-b2.1) :=eY ⟨(n:ℤ),by push_cast;ring⟩ DB
    exact(dvd_add_left (dvd_mul_right _ _)).mp h1
   exact D6.isCoprime.dvd_of_dvd_mul_left this
  have Lv:(n:ℤ)∣(b1.1:ℤ)-(b2.1:ℤ):=by
   have:(n:ℤ)∣(m:ℤ)*((b1.1:ℤ)-(b2.1:ℤ)):=by
    have h1:(n:ℤ)∣(n:ℤ)*(a1.1-a2.1)+(m:ℤ)*(b1.1-b2.1) :=eY ⟨(m:ℤ),by push_cast;ring⟩ DB
    exact(dvd_add_right (dvd_mul_right _ _)).mp h1
   exact D6.symm.isCoprime.dvd_of_dvd_mul_left this
  have ha:a1.1=a2.1:=by
   rcases yO with ⟨q,hq⟩
   have : -(m:ℤ)<(a1.1:ℤ)-(a2.1:ℤ)∧(a1.1:ℤ)-(a2.1:ℤ)<(m:ℤ) :=⟨by omega,by omega⟩
   have qU:q=0:=by nlinarith
   rw[qU,mul_zero] at hq;omega
  have hb:b1.1=b2.1:=by
   rcases Lv with ⟨q,hq⟩
   have : -(n:ℤ)<(b1.1:ℤ)-(b2.1:ℤ)∧(b1.1:ℤ)-(b2.1:ℤ)<(n:ℤ) :=⟨by omega,by omega⟩
   have qU:q=0:=by nlinarith
   rw[qU,mul_zero] at hq;omega
  exact Zy (Gl ha) (Gl hb)
 have HA:YV g :=(XB g).mpr ⟨fV,by simp⟩
 have gV:∀(K:ℕ) (F:ℕ->ℂ),(∑r∈QS K,F r)=∑r:Fin K,F r.1 :=λK F=>UI F
 rw[gV (m*n),gV m];simp_rw[gV n];rw[←Xr]
 refine(Equiv.sum_comp (Equiv.ofBijective g HA) (λr:Fin (m*n)=>f (r.1:ℤ))).symm.trans ?_
 refine Uw _ _ λ⟨a,b⟩=>?_
 change f (((((n:ℤ)*a.1+(m:ℤ)*b.1)%((m*n:ℕ):ℤ)).toNat:ℕ):ℤ)=_;rw[Jh (Jc _ Ca),DO]
private lemma Dm (k:ℤ) :
  let e9:=UU ((1:ℂ)/9)
  UU ((k:ℂ)/9) =if k%9=0 then 1 else if k%9=1 then e9 else if k%9=2 then e9^2 else if k%9=3 then Pg
   else if k%9=4 then Pg*e9
   else if k%9=5 then Pg*e9^2
   else if k%9=6 then -1-Pg
   else if k%9=7 then(-1-Pg)*e9
   else(-1-Pg)*e9^2:=by
 intro e9;have kR:UU ((1:ℂ)/3)=Pg:=by
  unfold UU Pg;rw[show 2*(QX:ℂ)*J7*((1:ℂ)/3) =(((2*QX/3:ℝ):ℂ)*J7) by push_cast;ring,Xd];apply Yd
  · simp only[G2,XG,JT,YB,Ym,mul_zero,YC,Yn,mul_one,sub_self,add_zero]
    rw[show (2*QX/3:ℝ)=QX-QX/3 by ring,G7,XT]
  · simp only[YY,XH,Jt,YB,Yn,mul_one,YC,Ym,mul_zero,add_zero,zero_add]
    rw[show (2*QX/3:ℝ)=QX-QX/3 by ring,G6,XS]
 have E8:e9^3=Pg:=by dsimp[e9];rw[pow_succ,pow_two,←Pd,←Pd,show (1:ℂ)/9+1/9+1/9=(1:ℂ)/3 by ring,kR]
 have Nu:∀m:ℕ,UU ((m:ℂ)/9)=e9^m:=λm=>by
  induction m with
  | zero=>simp[Db]
  | succ m ih=>rw[pow_succ,←ih,←Pd];congr 1;push_cast;ring
 have hp:UU ((k:ℂ)/9)=UU (((k%9:ℤ):ℂ)/9) :=Pa (C:=9) (by norm_num) (show (k-k%9)%9=0 by omega)
 rw[hp];have h9:∀(m:ℕ),UU (((m:ℤ):ℂ)/9)=e9^m:=λm=>by simpa using Nu m
 have hm:k%9=0∨k%9=1∨k%9=2∨k%9=3∨k%9=4 ∨k%9=5∨k%9=6∨k%9=7∨k%9=8:=by omega
 rcases hm with h | h | h | h | h | h | h | h | h <;>
  (rw[h];simp only[show (0:ℤ)=((0:ℕ):ℤ) from rfl,show (1:ℤ)=((1:ℕ):ℤ) from rfl,
   show (2:ℤ)=((2:ℕ):ℤ) from rfl,show (3:ℤ)=((3:ℕ):ℤ) from rfl,
   show (4:ℤ)=((4:ℕ):ℤ) from rfl,show (5:ℤ)=((5:ℕ):ℤ) from rfl,
   show (6:ℤ)=((6:ℕ):ℤ) from rfl,show (7:ℤ)=((7:ℕ):ℤ) from rfl,
   show (8:ℤ)=((8:ℕ):ℤ) from rfl,h9];norm_num)
 · rw[E8]
 · rw[show e9^4=e9^3*e9 by ring,E8]
 · rw[show e9^5=e9^3*e9^2 by ring,E8]
 · rw[show e9^6=(e9^3)^2 by ring,E8];linear_combination FP
 · rw[show e9^7=(e9^3)^2*e9 by ring,E8];linear_combination e9*FP
 · rw[show e9^8=(e9^3)^2*e9^2 by ring,E8];linear_combination (e9^2)*FP
private lemma Mq (i:e7) :
  let u:=UO i;let c:=u.a-2*u.b;let d:=2*u.a-u.b
  (-(∑r∈QS 9,∑s∈QS 9,(PI ⟨(r:ℤ),(s:ℤ)⟩:ℂ) *UU (((5*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ)/9)) *
   UU ((2:ℂ)/9))*((c:ℂ)+(d:ℂ)*Pg) *
   P6 (UY (UP u))=27:=by
 have E7:UU ((1:ℂ)/9)^3=Pg:=by
  have h3:=Dm 3;dsimp only at h3;norm_num at h3
  rw[pow_succ,pow_two,←Pd,←Pd,show (1:ℂ)/9+1/9+1/9=1/3 by ring];exact h3
 have p5:∀c d:ℤ,(c+d)%3=0->(∑r∈QS 9,∑s∈QS 9,(PI ⟨(r:ℤ),(s:ℤ)⟩:ℂ) *
     UU (((5*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ)/9)) =
   9*∑r0∈QS 3,∑s0∈QS 3,(if (5*(2*(r0:ℤ)-(s0:ℤ))-d)%3=0 ∧(5*(2*(s0:ℤ)-(r0:ℤ))+c)%3=0
    then(PI ⟨(r0:ℤ),(s0:ℤ)⟩:ℂ) *UU (((5*UQ (r0:ℤ) (s0:ℤ)+(s0:ℤ)*c-(r0:ℤ)*d:ℤ):ℂ)/9)
    else 0):=by
  intro c d _;rw[show (9:ℕ)=3*3 by norm_num,Fi,J6];refine QT rfl λr0 _=>?_
  simp_rw[Fi];rw[JX,J6];refine QT rfl λs0 _=>?_
  have D4:∀r1 s1:ℕ,(PI ⟨((r0+3*r1:ℕ):ℤ),((s0+3*s1:ℕ):ℤ)⟩:ℂ) *
     UU (((5*UQ ((r0+3*r1:ℕ):ℤ) ((s0+3*s1:ℕ):ℤ) +((s0+3*s1:ℕ):ℤ)*c-((r0+3*r1:ℕ):ℤ)*d:ℤ):ℂ)/9) =
    ((PI ⟨(r0:ℤ),(s0:ℤ)⟩:ℂ) *UU (((5*UQ (r0:ℤ) (s0:ℤ)+(s0:ℤ)*c-(r0:ℤ)*d:ℤ):ℂ)/9)) *
     UU ((((5*(2*(r0:ℤ)-(s0:ℤ))-d)*(r1:ℤ):ℤ):ℂ)/3) *
     UU ((((5*(2*(s0:ℤ)-(r0:ℤ))+c)*(s1:ℤ):ℤ):ℂ)/3):=by
   intro r1 s1;have he:PI ⟨((r0+3*r1:ℕ):ℤ),((s0+3*s1:ℕ):ℤ)⟩ =PI ⟨(r0:ℤ),(s0:ℤ)⟩:=by
    simp only[PI];push_cast;rw[show ((r0:ℤ)+3*r1+((s0:ℤ)+3*s1))%3=((r0:ℤ)+s0)%3 by omega]
   rw[he,mul_assoc,mul_assoc,←Pd,←Pd];congr 1
   have Lz:(((5*UQ ((r0+3*r1:ℕ):ℤ) ((s0+3*s1:ℕ):ℤ) +((s0+3*s1:ℕ):ℤ)*c-((r0+3*r1:ℕ):ℤ)*d:ℤ):ℂ)/9) =
     (((5*UQ (r0:ℤ) (s0:ℤ)+(s0:ℤ)*c-(r0:ℤ)*d:ℤ):ℂ)/9 +((((5*(2*(r0:ℤ)-(s0:ℤ))-d)*(r1:ℤ):ℤ):ℂ)/3 +
       (((5*(2*(s0:ℤ)-(r0:ℤ))+c)*(s1:ℤ):ℤ):ℂ)/3)) +
     ((5*UQ (r1:ℤ) (s1:ℤ):ℤ):ℂ):=by
    unfold UQ;push_cast;ring
   rw[Lz,PK]
  have fZ:∀m:ℤ,(∑k∈QS 3,UU (((m*(k:ℤ):ℤ):ℂ)/3)) =if m%3=0 then(3:ℂ) else 0:=λm=>by
   refine(FR (n:=3) (by norm_num) m).trans ?_
   split_ifs with h1 h2 h2
   · norm_num
   · exact(h2 (JN h1)).elim
   · exact(h1 (KC h2)).elim
   · rfl
  have pE:∀r1:ℕ,(∑s1∈QS 3,(PI ⟨((r0+3*r1:ℕ):ℤ),((s0+3*s1:ℕ):ℤ)⟩:ℂ) *
     UU (((5*UQ ((r0+3*r1:ℕ):ℤ) ((s0+3*s1:ℕ):ℤ) +((s0+3*s1:ℕ):ℤ)*c-((r0+3*r1:ℕ):ℤ)*d:ℤ):ℂ)/9)) =
    (PI ⟨(r0:ℤ),(s0:ℤ)⟩:ℂ) *UU (((5*UQ (r0:ℤ) (s0:ℤ)+(s0:ℤ)*c-(r0:ℤ)*d:ℤ):ℂ)/9) *
     UU ((((5*(2*(r0:ℤ)-(s0:ℤ))-d)*(r1:ℤ):ℤ):ℂ)/3) *
     (if (5*(2*(s0:ℤ)-(r0:ℤ))+c)%3=0 then(3:ℂ) else 0):=λr1=>by
   simp_rw[D4 r1,←J6,fZ]
  have NJ:(∑r1∈QS 3,∑s1∈QS 3,(PI ⟨((r0+3*r1:ℕ):ℤ),((s0+3*s1:ℕ):ℤ)⟩:ℂ) *
      UU (((5*UQ ((r0+3*r1:ℕ):ℤ) ((s0+3*s1:ℕ):ℤ) +((s0+3*s1:ℕ):ℤ)*c-((r0+3*r1:ℕ):ℤ)*d:ℤ):ℂ)/9)) =
    (PI ⟨(r0:ℤ),(s0:ℤ)⟩:ℂ) *UU (((5*UQ (r0:ℤ) (s0:ℤ)+(s0:ℤ)*c-(r0:ℤ)*d:ℤ):ℂ)/9) *
     (if (5*(2*(r0:ℤ)-(s0:ℤ))-d)%3=0 then(3:ℂ) else 0) *
     (if (5*(2*(s0:ℤ)-(r0:ℤ))+c)%3=0 then(3:ℂ) else 0):=by
   rw[QT rfl λr1 _=>pE r1,←Jx];refine aT (· * _) ?_
   simp_rw[mul_assoc];rw[←J6,←J6,fZ]
  rw[NJ];by_cases h1:(5*(2*(r0:ℤ)-(s0:ℤ))-d)%3=0
  · by_cases h2:(5*(2*(s0:ℤ)-(r0:ℤ))+c)%3=0
    · simp[h1,h2];ring
    · simp[h1,h2]
  · simp[h1]
 have jG:UU ((2:ℂ)/9)=UU ((1:ℂ)/9)^2:=by simpa using Dm 2
 fin_cases i
 all_goals
  dsimp only
  rw[HR,p5 _ _ (by simp[UO]),jG];have he9:∀a:ℤ,UU ((a:ℂ)/9)=_:=Dm
  simp only[Kk,YF,P6,VB,VF,ZA,UO,UQ,PI,he9];norm_num
  generalize UU (1/9)=E at E7 ⊢
  have m5:Pg^2 = -Pg-1:=by linear_combination FP
  have m4:Pg^4=Pg:=by rw[pow_succ,DG,one_mul]
  have dF:∀n:ℕ,E^(n+3)=Pg*E^n:=λn=>by rw[pow_add,E7,mul_comm]
  ring_nf
  repeat (first | rw[E7] | rw[show E^4=Pg*E from dF 1] | rw[show E^5=Pg*E^2 from dF 2])
  ring_nf;simp only[m4,DG,m5];ring_nf
private lemma RD:P6 (UY P4) = -Pg:=by
 have CC:P4≠0:=λh=>Q0g (aT Fp2.a h:(1:aI)=0)
 rcases FU CC with ⟨Ml,k,hk⟩
 rw[Fc.2.2.1,hk] at Ml;have Rz:((940:ℕ):aI)=(-1:ℤ):=by simpa using FJ 940 (-1) ⟨1,by norm_num⟩
 have hk4:k=4:=by
  have hb:=aT Fp2.b Ml;have ha:=aT Fp2.a Ml;simp only[UP,VB,VF,ZA,Ff,Rz] at ha hb
  have Ay:¬((941:ℤ)∣(UO k).a-0∧(941:ℤ)∣(UO k).b - -1)->False :=
   λhn=>hn ⟨(J1 _ 941).mp (by rw[Z2,sub_eq_zero];exact_mod_cast ha),
    (J1 _ 941).mp (by rw[Z2,sub_eq_zero];exact hb)⟩
  fin_cases k<;>first | rfl | (exfalso;exact Ay (by simp only[UO];norm_num))
 rw[hk,hk4];change ((0:ℤ):ℂ)+((-1:ℤ):ℂ)*Pg = -Pg;simp
private lemma D8:UR=UU ((1:ℂ)/941):=by unfold UR UU;congr 1;ring
private lemma Mn (x:aI) : UU (((x.val:ℤ):ℂ)/941)=UR^x.val:=by
 rw[D8];induction x.val with
 | zero=>simp[Db]
 | succ n ih=>rw[pow_succ,←ih,←Pd];congr 1;push_cast;ring
private lemma Nx (m:ℤ) : UU ((m:ℂ)/941)=UR^((m:aI).val):=by
 rw[←Mn];refine Pa (by norm_num) (JN ?_);refine(J1 _ 941).mp ?_;push_cast;simp
private lemma HG {p:ℕ}[Fact (KN p)](f:ZMod p->ℂ) :
  (∑u:(ZMod p)ˣ,f u.1)=∑t∈(J2:Finset (ZMod p)).erase 0,f t :=
 Kd (λu _=>u.1) (λu _=>Jf.mpr ⟨u.ne_zero,J5 _⟩) (λ_ _ _ _ h=>V9 h)
  (λt ht=>⟨ZJ t (Jf.mp ht).1,J5 _,rfl⟩)
  (λ_ _=>rfl)
private lemma HO {n:ℕ}(f:ℕ->ℂ) : (∑r:Fin n,f r.1)=∑r∈QS n,f r :=Vy f n
private lemma Hz {α β:Type*}[Fintype α][Fintype β][DecidableEq β]
  [Zero β] (LR:α->β) (N9:KF LR) (CC:∀p,LR p≠0)
  (Hh:Vb α+1=Vb β) :
  (J2:Finset β).erase 0=J2.image LR:=by
 refine(Zs (λ_ hx=>?_) ?_).symm
 · rcases JE.mp hx with ⟨p,_,rfl⟩
   exact Jf.mpr ⟨CC p,J5 _⟩
 · have h1:=Finset.card_erase_add_one (J5 (0:β))
   rw[JW] at h1;rw[Zu _ N9,JW];omega
private lemma MP (i:e7) :
  let u:=UO i;let c:=u.a-2*u.b;let d:=2*u.a-u.b
  (∑r∈QS 941,∑s∈QS 941,P6 (UY ⟨(r:aI),(s:aI)⟩) *UU (((9*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ)/941)) *
   UU ((-209:ℂ)/941) =
  P6 (UY (UP u)) *((Ps:ℂ)*UR^366*(Jz UR PF)):=by
 intro u c d
 have h1:(∑r∈QS 941,∑s∈QS 941,P6 (UY ⟨(r:aI),(s:aI)⟩) *
    UU (((9*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ)/941)) *
   UU ((-209:ℂ)/941) =
   ∑z:Fp2,P6 (UY z) *UR^((9*P9 z-Pw (Pp (UP u)*z)+732:aI).val):=by
  rw[Jx]
  have Dc:(∑r∈QS 941,(∑s∈QS 941,P6 (UY ⟨(r:aI),(s:aI)⟩) *
      UU (((9*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d:ℤ):ℂ)/941)) *
     UU ((-209:ℂ)/941)) =
    ∑p:aI×aI,P6 (UY ⟨p.1,p.2⟩) *UR^((9*P9 ⟨p.1,p.2⟩ - Pw (Pp (UP u)*⟨p.1,p.2⟩)+732:aI).val):=by
   rw[YA];have kU:∀g:aI->ℂ,(∑r∈QS 941,g (r:aI))=∑x:aI,g x:=by
    intro g
    refine Kd (λr _=>(r:aI)) (λ_ _=>J5 _) (λr1 TW r2 Am h=>by
      have:=aT ZS h
      rwa[Jr (QW.mp TW),Jr (QW.mp Am)] at this)
     (λx _=>⟨x.val,QW.mpr x.val_lt,Je x⟩)
     (λ_ _=>rfl)
   simp_rw[Jx];refine(QT rfl λr _=>?_).trans (kU _);refine(QT rfl λs _=>?_).trans (kU _)
   rw[mul_assoc,←Pd,show (((9*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c - (r:ℤ)*d:ℤ):ℂ)/941+(-209:ℂ)/941) =
    (((9*UQ (r:ℤ) (s:ℤ)+(s:ℤ)*c-(r:ℤ)*d-209:ℤ):ℂ)/941) by
     push_cast;ring,Nx]
   refine aT (P6 (UY ⟨(r:aI),(s:aI)⟩) * ·) (aT (UR ^ ·) (aT ZS ?_))
   have wX:(-(209:aI))=732:=by simpa using FJ (-209) 732 ⟨-1,by norm_num⟩
   have Dr:Pp (UP u)*(⟨(r:aI),(s:aI)⟩:Fp2) =
     ⟨(u.a-u.b)*r-(-u.b)*s,(u.a-u.b)*s+(-u.b)*r-(-u.b)*s⟩:=rfl
   dsimp only[c,d,UQ,P9,Pw];rw[Dr];push_cast;linear_combination wX
  rw[Dc]
  exact Z9 {
    toFun:=λp:aI×aI=>(⟨p.1,p.2⟩:Fp2),
    invFun:=λz=>(z.a,z.b),left_inv:=λ_=>rfl,right_inv:=λ_=>rfl}
   _ _ (λ_=>rfl)
 rw[h1];have FW:P9 (UP u)=1:=by
  have:US u=1:=(UT u).mpr ⟨i,rfl⟩
  have hc:(US u:aI)=1:=by rw[this];norm_num
  unfold US at hc;unfold P9;change (u.a:aI)*u.a-u.a*u.b+u.b*u.b=1
  push_cast at hc;linear_combination hc
 have q4:Pp (UP u)*UP u=1 :=
  Fp2.ext (by simp only[HC,LF,Pp,UP,VB,VF,ZA];unfold P9 at FW;simp only[UP,VB,VF,ZA] at FW
              linear_combination FW)
   (by simp only[HB,RB,Pp,UP,VB,VF,ZA];ring)
 let k0:Fp2:=(732:Fp2)*UP u;have yC:k0≠0:=by
  dsimp[k0];refine aY ?_ (λh=>by rw[h] at FW;exact Q0h FW)
  intro h;exact PU 732 (by norm_num) (by have:=aT Fp2.a h;exact this)
 have wR:(9:aI)*732=1:=by have:=FJ (9*732) 1 ⟨7,by norm_num⟩;push_cast at this;exact this
 have Dd:(∑z:Fp2,P6 (UY z) *UR^((9*P9 z-Pw (Pp (UP u)*z)+732:aI).val)) =P6 (UY (UP u)) *
    ∑ β:Fp2,P6 (UY β) *UR^((732*(P9 β-Pw β+1):aI).val):=by
  rw[←Z9 (V5 k0 yC) _ _ (λ_=>rfl),J6];refine Uw _ _ fun β=>?_
  dsimp[V5,k0];have bA:UY (732:Fp2)=1:=by simpa using Fb 732 (PU 732 (by norm_num))
  have w4:UY ((732:Fp2)*UP u*β)=UY (UP u)*UY β:=by rw[FE,FE,bA,one_mul]
  change P6 (UY ((732:Fp2)*UP u*β))*_=_;rw[w4,map_mul,mul_assoc]
  refine aT (P6 (UY (UP u)) * ·) (aT (P6 (UY β) * ·) (aT (UR ^ ·) ?_))
  have f3:P9 (732:Fp2)=(732:aI)*732:=by change (732:aI)*732-732*0+0*0=_;ring
  have htr:Pw (Pp (UP u)*((732:Fp2)*UP u*β)) =732*Pw β:=by
   have:Pp (UP u)*((732:Fp2)*UP u*β)=(732:Fp2)*β:=by
    calc Pp (UP u)*((732:Fp2)*UP u*β)
        = (732:Fp2)*(Pp (UP u)*UP u)*β:=by ring
      _=(732:Fp2)*β:=by rw[q4,mul_one]
   rw[this];change 2*((732:aI)*β.a-0*β.b)-(732*β.b+0*β.a-0*β.b) =732*(2*β.a-β.b);ring
  change (9*P9 ((732:Fp2)*UP u*β) - Pw (Pp (UP u)*((732:Fp2)*UP u*β))+732:aI).val=_
  rw[Ht,Ht,f3,FW,mul_one,htr];exact aT ZS (by linear_combination (732:aI)*P9 β*wR)
 rw[Dd];refine aT (P6 (UY (UP u)) * ·) ?_
 rcases Fc with ⟨bK,En,_,haN,MS⟩
 let u1:Fp2:=Ff (537,807)
 have TC:P4≠0:=λh =>
  (Q0g:(1:aI)≠0) (by rw[show (1:aI)=P4.a from rfl,h,g6])
 have wG:∀k:ℕ,0<k->k<885480->P4^k≠1:=by
  intro k EJ hkl h1;have Hh:Vb {x:Fp2 // x≠0}=885480:=by
   have kY:=Z3 (Equiv.sumCompl (λx:Fp2=>x=0))
   have h1:Vb {x:Fp2 // x=0}=1 :=Fintype.card_eq_one_iff.mpr ⟨⟨0,rfl⟩,λ⟨_,hx⟩=>KJ hx⟩
   rw[Fintype.card_sum,h1] at kY;have AX:Vb Fp2=941*941:=by
    let aG:Fp2≃aI×aI :=⟨λx=>(x.a,x.b),λp=>⟨p.1,p.2⟩,λ⟨_,_⟩=>rfl,λ⟨_,_⟩=>rfl⟩;rw[Z3 aG,VI,Vj]
   have pZ:Vb {x:Fp2 // ¬x=0}=Vb {x:Fp2 // x≠0}:=rfl;rw[pZ,AX] at kY;omega
  have p9:(J2:Finset {x:Fp2 // x≠0}) ⊆ (QS k).attach.image (λm =>
     ⟨P4^m.1,aZ m.1 TC⟩):=by
   intro ⟨x,hx⟩ _;rcases MS x hx with ⟨m,_,rfl⟩
   refine JE.mpr ⟨⟨m%k,QW.mpr (VC m EJ)⟩,Finset.mem_attach _ _,KJ ?_⟩
   dsimp only
   have hmk:P4^(m%k)=P4^m:=by
    conv_rhs=>rw[←VU m k]
    rw[pow_add,pow_mul,h1,one_pow,one_mul]
   exact hmk
  have:=eE (ZW p9) U9
  simp[Hh] at this;omega
 have El:P4^885480=1:=by
  have h3:(Ff (1,1))^6=1:=by
   rw[show 6=2*3 by norm_num,pow_mul,pow_succ,pow_two,pow_two]
   exact Fp2.ext (by simp[Ff,HC,HB,LF]) (by simp[Ff,HC,HB,RB])
  rw[show 885480=147580*6 by norm_num,pow_mul,En,h3]
 have xO:(∑ β:Fp2,P6 (UY β) *UR^((732*(P9 β-Pw β+1):aI).val)) =∑r∈QS 942,∑t:aI,(-Pg)^r*UR ^
     ((732*(P9 (P4^r)*(t*t)-Pw (P4^r)*t+1) : aI).val):=by
  let LR:Fin 942×(aI)ˣ->Fp2:=λp=>((p.2.1:aI).val:Fp2)*P4^p.1.1
  have Ld:∀x:aI,((x.val:ℕ):Fp2)=⟨x,0⟩:=λx=>by
   rw[←JO];exact Fp2.ext (by rw[g5,JO,Je]) (g4 _)
  have S7:KF LR:=by
   rintro⟨r1,t1⟩ ⟨r2,t2⟩ h;dsimp only[LR] at h;rw[Ld,Ld] at h;have Rz:=aT (λx:Fp2=>x^940) h
   have uV:∀u:(aI)ˣ,(⟨u.1,0⟩:Fp2)^940=1:=λu=>by
    have hp:∀n:ℕ,(⟨u.1,0⟩:Fp2)^n=⟨u.1^n,0⟩:=λn=>by
     induction n with
     | zero=>rfl
     | succ n ih =>
       rw[pow_succ,ih,pow_succ];exact Fp2.ext (by simp[HC]) (by simp[HB])
    rw[hp,Ks u.ne_zero];rfl
   simp only[mul_pow,uV,one_mul,←pow_mul] at Rz;have hr:r1.1=r2.1:=by
    by_contra NB
    have Tq:∀a b:Fin 942,a.1<b.1->P4^(a.1*940)=P4^(b.1*940)->False:=by
     intro a b SY he
     have hd:P4^(940*(b.1-a.1))=1 :=aW (aZ (940*a.1) TC) (by
       rw[←pow_add,show 940*a.1+940*(b.1-a.1)=940*b.1 by omega,
        mul_one,mul_comm 940 a.1,mul_comm 940 b.1,he])
     exact wG (940*(b.1-a.1)) (by omega) (by omega) hd
    rcases lt_or_gt_of_ne NB with Mm | R4
    · exact Tq r1 r2 Mm Rz
    · exact Tq r2 r1 R4 Rz.symm
   have lE:r1=r2:=Gl hr;subst lE;have ht:=aX (aZ r1.1 TC) h;exact Zy rfl (V9 (aT Fp2.a ht))
  have qW:∀p,LR p≠0:=λp=>by
   dsimp[LR];rw[Ld];exact aY (λh=>p.2.ne_zero (aT Fp2.a h)) (aZ _ TC)
  let S:Finset Fp2:=J2.erase 0
  have hS:S=J2.image LR :=Hz LR S7 qW (by
    have AX:Vb Fp2=941*941:=by
     let aG:Fp2≃aI×aI :=⟨λx=>(x.a,x.b),λp=>⟨p.1,p.2⟩,λ⟨_,_⟩=>rfl,λ⟨_,_⟩=>rfl⟩;rw[Z3 aG,VI,Vj]
    simp only[AX,VI,Zm,ZMod.card_units_eq_totient,Zd Py])
  have Nj:(∑ β:Fp2,P6 (UY β) *UR^((732*(P9 β-Pw β+1):aI).val)) =∑p:Fin 942×(aI)ˣ,P6 (UY (LR p)) *
     UR^((732*(P9 (LR p)-Pw (LR p)+1):aI).val):=by
   rw[←Jo _ _ (J5 (0:Fp2)),NE,map_zero,zero_mul,zero_add];change ∑ β∈S,_=_
   rw[hS,YH (λ_ _ _ _ h=>S7 h)]
  let Gr:ℕ->ℂ:=λr=>∑t:aI,(-Pg)^r *UR^((732*(P9 (P4^r)*(t*t)-Pw (P4^r)*t+1):aI).val)
  have Ah:(∑r:Fin 942,Gr r.1)=∑r∈QS 942,Gr r :=HO Gr
  have gW:(∑r:Fin 942,∑t:(aI)ˣ,P6 (UY (LR (r,t))) *
     UR^((732*(P9 (LR (r,t))-Pw (LR (r,t))+1):aI).val)) =
    ∑r:Fin 942,Gr r.1:=by
   dsimp only[Gr];have qC:(∑r:Fin 942,(-Pg)^r.1*UR^((732:aI).val))=0:=by
    rw[←Jx,HO (λk=>(-Pg)^k),geom_sum_eq (by
     intro h;have:=aT G0 h;simp[Pg] at this)]
    have h6:(-Pg)^6=1:=by rw[show (-Pg)^6=(Pg^3)^2 by ring,DG,one_pow]
    rw[show 942=6*157 by norm_num,pow_mul,h6,one_pow,sub_self,zero_div,zero_mul]
   rw[←add_zero (∑x:Fin 942,∑y:(aI)ˣ,_),←qC,←Vl];refine QT rfl λr _=>?_
   rw[add_comm,←Jo _ _ (J5 (0:aI))];refine aV (· + ·) (by simp) ?_
   rw[←HG (λt:aI=>(-Pg)^r.1 *UR^((732*(P9 (P4^r.1)*(t*t) - Pw (P4^r.1)*t+1):aI).val))]
   refine QT rfl λu _=>?_
   dsimp only[LR];have hc:UY ((u.1.val:ℕ):Fp2)=1:=by simpa using Fb (u.1.val:ℤ) (by simp)
   have dR:∀m:ℕ,P6 (UY (P4^m))=(-Pg)^m:=λm=>by
    induction m with
    | zero =>
      simpa using aT P6 (Fb 1 (by norm_num))
    | succ m ih=>rw[pow_succ,FE,map_mul,ih,RD,pow_succ]
   rw[FE,hc,one_mul,dR r.1];refine aT (_ * ·) (aT (UR ^ ·) (aT ZS ?_))
   rw[Ld,Ht];have EI:P9 ⟨u.1,0⟩=u.1*u.1:=by change u.1*u.1-u.1*0+0*0=_;ring
   have rT:Pw (⟨u.1,0⟩*P4^r.1)=Pw (P4^r.1)*u.1:=by
    change 2*(u.1*(P4^r.1).a-0*(P4^r.1).b) - (u.1*(P4^r.1).b+0*(P4^r.1).a-0*(P4^r.1).b) =
     (2*(P4^r.1).a-(P4^r.1).b)*u.1;ring
   rw[EI,rT];ring
  exact Nj.trans ((YA _).trans (gW.trans Ah))
 rw[xO];have wU:¬ ∃s:aI,(7:aI)=s*s:=by
  rintro⟨s,hs⟩;have x9:s≠0:=by rintro rfl;simp at hs;exact(show (7:aI)≠0 from PU 7 (by norm_num)) hs
  have h1:(7:aI)^470=1:=by rw[hs,←sq,←pow_mul,show 2*470=940 by norm_num];exact Ks x9
  have h2:(7:aI)^470 = -1:=by
   have h7:(7:aI)^10=223:=by
    have h:=FJ (7^10) 223 ⟨300186,by norm_num⟩;simp only[YD,ZD] at h;exact h
   have h50:(7:aI)^50=54:=by
    rw[show 50=10*5 by norm_num,pow_mul,h7]
    have h:=FJ (223^5) 54 ⟨586050029,by norm_num⟩;simp only[YD,ZD] at h;exact h
   have a9:(7:aI)^200=180:=by
    rw[show 200=50*4 by norm_num,pow_mul,h50]
    have h:=FJ (54^4) 180 ⟨9036,by norm_num⟩;simp only[YD,ZD] at h;exact h
   rw[show 470=200*2+50+10*2 by norm_num,pow_add,pow_add,pow_mul,a9,h50,pow_mul,h7]
   have h:=FJ (180^2*54*223^2) (-1) ⟨92461061,by norm_num⟩;simp only[Kq,YD,YE,Vr,ZD] at h;exact h
  have jT:(1:aI) = -1:=h1.symm.trans h2;have EC:(2:aI)=0:=by linear_combination jT
  exact(PU 2 (by norm_num)) EC
 have Lf:∀r:ℕ,(∃s:aI,(7:aI)^r=s*s)↔r%2=0:=by
  intro r;constructor
  · rintro⟨s,hs⟩;by_contra lM
    have hr:r=2*(r/2)+1:=by omega
    rw[hr,pow_add,pow_one,pow_mul] at hs;have h70:(7:aI)≠0:=PU 7 (by norm_num)
    have hi:((7:aI)^(r/2))≠0:=aZ _ h70
    exact wU ⟨s*((7:aI)^(r/2))⁻¹,by
     apply aW (aY hi hi)
     have h1:(7:aI)^(r/2)*(7:aI)^(r/2)*7=s*s:=by
      rw[←hs,show ((7:aI)^2)^(r/2)=(7:aI)^(r/2)*(7:aI)^(r/2) by rw[←mul_pow,pow_two]]
     have h2:(7:aI)^(r/2)*((7:aI)^(r/2))⁻¹=1:=mul_inv_cancel₀ hi
     calc (7:aI)^(r/2)*(7:aI)^(r/2)*7=s*s:=h1
       _=s*s*((7:aI)^(r/2)*((7:aI)^(r/2))⁻¹) *
             ((7:aI)^(r/2)*((7:aI)^(r/2))⁻¹):=by rw[h2];ring
       _=_:=by ring⟩
  · intro E4;refine⟨(7:aI)^(r/2),?_⟩
    rw[←pow_add,show r/2+r/2=r by omega]
 rcases Hs with ⟨hψ_add,hψ_sum,hψ_g⟩
 let QO:aI->Q0d :=λx=>Pn^((732*x.val)%941)
 have hψ_val:∀x:aI,(QO x:ℂ)=UR^((732*x).val):=λx=>by
  change UR^((732*x.val)%941)=UR^((732*x).val);have LY:(732*x).val=(732*x.val)%941:=by
   rw[WC]
   have:(732:aI).val=732:=Jr (by norm_num)
   rw[this]
  rw[LY]
 have h70:(7:aI)≠0:=PU 7 (by norm_num);have nE:(2:aI)≠0:=PU 2 (by norm_num)
 have EA:(4:aI)≠0:=PU 4 (by norm_num)
 have q6:P4*u1=Pp P4 :=Fp2.ext (by
    have:=FJ (1*537-3*807) (1-3) (by norm_num)
    dsimp only[P4,u1,Ff,Pp];rw[HC]
    push_cast at this ⊢;exact this)
   (by
    have:=FJ (1*807+3*537-3*807) (-3) (by norm_num)
    dsimp only[P4,u1,Ff,Pp];rw[HB]
    push_cast at this ⊢;exact this)
 have Co:∀x y:Fp2,Pp (x*y)=Pp x*Pp y:=λx y =>
  Fp2.ext (by simp only[Pp,HC,HB];ring) (by simp only[Pp,HC,HB];ring)
 have Cn:∀r:ℕ,Pp (P4^r)=(Pp P4)^r:=λr=>by
  induction r with
  | zero=>exact Fp2.ext (by simp[Pp,LF,RB]) (by simp[Pp,RB])
  | succ r ih=>rw[pow_succ,Co,ih,pow_succ]
 have C7:∀r:ℕ,P9 (P4^r)=(7:aI)^r:=λr=>by
  induction r with
  | zero=>change (1:aI)*1-1*0+0*0=1;ring
  | succ r ih=>rw[pow_succ,Ht,ih,haN,pow_succ]
 have qA:∀r:ℕ,(∑t:aI,(-Pg)^r*UR ^((732*(P9 (P4^r)*(t*t)-Pw (P4^r)*t+1) : aI).val)) =
   (Ps:ℂ)*UR^366*(Pg^r*UR^(Fu r)):=by
  intro r;let Nr:=P9 (P4^r);let Tr:=Pw (P4^r);have hNr:Nr=(7:aI)^r:=C7 r
  have Er:Nr≠0:=by rw[hNr];exact aZ r (PU 7 (by norm_num))
  let t0:aI:=Tr*(2*Nr)⁻¹;let c0:aI:=1-Tr*Tr*(4*Nr)⁻¹
  have MY:∀t:aI,Nr*(t*t)-Tr*t+1=Nr*((t-t0)*(t-t0))+c0:=by
   intro t;dsimp[t0,c0];have h2N:(2:aI)*Nr≠0:=aY nE Er
   have h4N:(4:aI)*Nr≠0:=aY EA Er;field_simp;ring
  have pJ:(∑t:aI,QO (Nr*((t-t0)*(t-t0)))) =(-1:Q0d)^r*Ps:=by
   have pC:(∑t:aI,QO (Nr*((t-t0)*(t-t0)))) =∑s:aI,QO (Nr*(s*s)) :=
    Z9 (Equiv.subRight t0) _ _ (λ_=>rfl)
   rw[pC,←Jo _ _ (J5 (0:aI))];have Qn:QO 0=1:=by simp[QO]
   rw[mul_zero,mul_zero,Qn,Dy QO Qn hψ_sum Nr Er,←hψ_g,hNr];by_cases E4:r%2=0
   · rw[if_pos ((Lf r).mpr E4),show (-1:Q0d)^r =1 from(Nat.even_iff.mpr E4).neg_one_pow];ring
   · rw[if_neg (λh=>E4 ((Lf r).mp h)),show (-1:Q0d)^r = -1 from
       (Nat.odd_iff.mpr (by omega)).neg_one_pow];ring
  have wB:(732:aI)*c0=366+(Fu r:aI):=by
   rw[Hd];let z:=P4^r
   have vC:Pp z*z=⟨Nr,0⟩ :=Fp2.ext (by change (z.a-z.b)*z.a-(-z.b)*z.b=z.a*z.a-z.a*z.b+z.b*z.b;ring)
     (by change (z.a-z.b)*z.b+(-z.b)*z.a-(-z.b)*z.b=0;ring)
   have kV:⟨Nr,0⟩*u1^r=Pp z*Pp z:=by
    calc (⟨Nr,0⟩:Fp2)*u1^r=Pp z*(P4*u1)^r:=by
          rw[←vC,mul_pow];dsimp[z];ring
      _=Pp z*Pp z:=by rw[q6,Cn]
   have vS:Nr*Pw (u1^r)=Tr*Tr-2*Nr:=by
    have ha:=aT Fp2.a kV;have hb:=aT Fp2.b kV
    change Nr*(u1^r).a-0*(u1^r).b =(z.a-z.b)*(z.a-z.b)-(-z.b)*(-z.b) at ha
    change Nr*(u1^r).b+0*(u1^r).a-0*(u1^r).b =(z.a-z.b)*(-z.b)+(-z.b)*(z.a-z.b)-(-z.b)*(-z.b) at hb
    change Nr*(2*(u1^r).a-(u1^r).b) =(2*z.a-z.b)*(2*z.a-z.b)-2*(z.a*z.a-z.a*z.b+z.b*z.b)
    linear_combination 2*ha-hb
   have wV:(732:aI) = -(4*758):=by
    have:=FJ 732 (-(4*758)) (by norm_num);push_cast at this;exact this
   have a6:(732:aI)+2*758=366:=by
    have:=FJ (732+2*758) 366 (by norm_num);push_cast at this;exact this
   dsimp[c0];apply aW (aY EA Er)
   calc 4*Nr*(732*(1-Tr*Tr*(4*Nr)⁻¹))
       = 4*Nr*732-732*(Tr*Tr):=by
         have:(4:aI)*Nr*(4*Nr)⁻¹=1:=mul_inv_cancel₀ (aY EA Er)
         linear_combination -732*Tr*Tr*this
     _=4*Nr*(732+2*758)+4*758*(Nr*Pw (u1^r)):=by
         linear_combination -(Tr*Tr)*wV-4*758*vS
     _=4*Nr*(366+758*Pw (u1^r)):=by rw[a6];ring
  have Ab:∀t:aI,UR^((732*(Nr*(t*t)-Tr*t+1):aI).val) =(QO (Nr*((t-t0)*(t-t0))):ℂ)*(QO c0:ℂ):=λt=>by
   rw[MY t];refine(hψ_val (Nr*((t-t0)*(t-t0))+c0)).symm.trans ?_
   exact aT (Zx:Q0d->ℂ) (hψ_add (Nr*((t-t0)*(t-t0))) c0)
  rw[←J6,QT rfl λt _=>Ab t,←Jx]
  have hqC:(∑t:aI,(QO (Nr*((t-t0)*(t-t0))):ℂ)) =(-1:ℂ)^r*(Ps:ℂ):=by exact_mod_cast pJ
  have tJ:(QO c0:ℂ)=UR^366*UR^(Fu r):=by
   rw[hψ_val,wB,←pow_add]
   have DO:∀n:ℕ,UR^(n%941)=UR^n:=λn=>by
    conv_rhs=>rw[←VU n 941]
    rw[pow_add,pow_mul,Po.pow_eq_one,one_pow,one_mul]
   have:((366:aI)+(Fu r:aI)).val=(366+Fu r)%941:=by
    rw[show (366:aI)=((366:ℕ):aI) by norm_num,←Uf];exact WU (n:=941) (366+Fu r)
   rw[this,DO]
  have z4:(-Pg)^r*(-1:ℂ)^r=Pg^r:=by rw[←mul_pow,show (-Pg)*(-1:ℂ)=Pg by ring]
  rw[hqC,tJ];linear_combination (Ps:ℂ)*UR^366*UR^Fu r*z4
 rw[QT rfl λr _=>qA r,←J6];refine aT (((Ps:ℂ)*UR^366) * ·) ?_
 have q8:u1^942=1:=by rw[show u1=P4^940 from bK.symm,←pow_mul,El]
 have A2:P9 u1=1:=by
  have h:=FJ (537*537-537*807+807*807) 1 (by norm_num);dsimp only[P9,u1,Ff];push_cast at h ⊢;exact h
 have q7:∀r:ℕ,r≤942->u1^(942-r)=Pp (u1^r):=λr hr=>by
  have w4:Pp (u1^r)*u1^r=1:=by
   have hn:∀m:ℕ,P9 (u1^m)=1:=λm=>by
    induction m with
    | zero=>change (1:aI)*1-1*0+0*0=1;ring
    | succ r ih =>
      have CD:∀x y:Fp2,P9 (x*y)=P9 x*P9 y:=λx y=>by
       dsimp only[P9];rw[HC,HB];ring
      rw[pow_succ,CD,ih,A2,one_mul]
   exact Fp2.ext (by change ((u1^r).a-(u1^r).b)*(u1^r).a-(-(u1^r).b)*(u1^r).b=1
                     dsimp only[P9] at hn;linear_combination hn r)
    (by change ((u1^r).a-(u1^r).b)*(u1^r).b+(-(u1^r).b)*(u1^r).a - (-(u1^r).b)*(u1^r).b=0;ring)
  refine aX (show u1^r≠0 from λh=>by rw[h,mul_zero] at w4;exact Q0h w4) ?_
  rw[w4,←pow_add,Nat.sub_add_cancel hr,q8]
 have TY:∀r:ℕ,r≤942->Fu (942-r)=Fu r:=λr hr=>by
  have hc:(Fu (942-r):aI)=(Fu r:aI):=by
   rw[Hd,Hd,show Ff (537,807)=u1 from rfl,q7 r hr];exact aT (758 * ·) (by dsimp only[Pw,Pp];ring)
  have h1:=Jr (show Fu (942-r)<941 from VC _ (by norm_num))
  have h2:=Jr (show Fu r<941 from VC _ (by norm_num));simpa[h1,h2] using aT ZS hc
 have qZ:∀r:ℕ,r≤942->Pg^r+Pg^(942-r) = if r%3=0 then 2 else -1:=λr hr=>by
  have DO:∀n:ℕ,Pg^n=Pg^(n%3):=λn=>by
   conv_lhs=>rw[←VU n 3]
   rw[pow_add,pow_mul,DG,one_pow,one_mul]
  rw[DO r,DO (942-r)];have hm:r%3=0∨r%3=1∨r%3=2:=by omega
  rcases hm with h | h | h
  · rw[h,show (942-r)%3=0 by omega];norm_num
  · rw[h,show (942-r)%3=2 by omega];simp;linear_combination FP
  · rw[h,show (942-r)%3=1 by omega];simp;linear_combination FP
 have SI:∀r:ℕ,r=0∨r=471->Pg^r = if r%3=0 then 1 else -1:=by
  rintro r (rfl | rfl)
  · simp
  · rw[show 471=3*157 by norm_num,pow_mul,DG,one_pow];simp
 simp only[PF,map_sum,map_mul,YN,Ya]
 have kA:(∑x∈QS 472,(e4 ℤ ℂ) (Pt x)*UR^Fu x) =∑r∈QS 472,(Pt r:ℂ)*UR^Fu r:=rfl;rw[kA]
 rw[show (942:ℕ)=472+470 by norm_num,Finset.sum_range_add]
 have A5:(∑x∈QS 470,Pg^(472+x)*UR^Fu (472+x)) =∑r∈Xz 1 471,Pg^(942-r)*UR^Fu r:=by
  refine Kd (λx _=>470-x) (λx hx=>Yv.mpr ⟨by have:=QW.mp hx;omega,by have:=QW.mp hx;omega⟩)
   (λx1 LU x2 nS h=>by
    have:=QW.mp LU;have:=QW.mp nS;omega)
   (λr hr=>⟨470-r,QW.mpr (by have:=Yv.mp hr;omega),by have:=Yv.mp hr;omega⟩)
   (λx hx=>by
    have hx':=QW.mp hx;have he:472+x=942-(470-x):=by omega
    rw[he,TY (470-x) (by omega)])
 have RX:∀g:ℕ->ℂ,(∑r∈QS 472,g r) =g 0+(∑r∈Xz 1 471,g r)+g 471:=λg=>by
  rw[Kk,show QS 471=insert 0 (Xz 1 471) by
   ext x;simp only[QW,K6,Yv];omega,
   K5 (by simp)]
 rw[A5,RX (λr=>Pg^r*UR^Fu r),RX (λr=>(Pt r:ℂ)*UR^Fu r)]
 have lZ:(∑r∈Xz 1 471,Pg^r*UR^Fu r) +(∑r∈Xz 1 471,Pg^(942-r)*UR^Fu r) =
   ∑r∈Xz 1 471,(Pt r:ℂ)*UR^Fu r:=by
  rw[←Vl];refine QT rfl λr hr=>?_
  have xD:=Yv.mp hr;rw[←add_mul,qZ r (by have:=Yv.mp hr;omega)];unfold Pt
  rw[if_neg (by omega:¬(r=0∨r=471))];split_ifs<;>norm_num
 have h0:Pg^0*UR^Fu 0=(Pt 0:ℂ)*UR^Fu 0:=by unfold Pt;norm_num
 have cW:Pg^471*UR^Fu 471=(Pt 471:ℂ)*UR^Fu 471:=by rw[SI 471 (Or.inr rfl)];unfold Pt;norm_num
 linear_combination h0+lZ+cW
private lemma Dz : Y5 fE 941=(PE:ℂ):=by
 let α:=K9 7969329 941;have hα:α.1 0 0=1∧α.1 1 0=8469∧α.1 1 1=1:=by simp[α,K9]
 unfold Y5
 have h1:=Dt (by norm_num:0<8469) (by norm_num) (h:=1) eV (Or.inl (by norm_num))
  (λ_ c d Su=>FY (by norm_num) (eX _) 1 c d Su)
  α hα.1 hα.2.1 hα.2.2
 simp only[↓reduceIte] at h1;rw[h1]
 have k7:∀i:e7,
   let u:=UO i;let c:=u.a-2*u.b;let d:=2*u.a-u.b
   P5 PB 1 8469 c d*((c:ℂ)+(d:ℂ)*Pg)*UU ((1:ℂ)/8469) =
   27*((Ps:ℂ)*UR^366*Jz UR PF):=by
  intro i u c d
  have Dq:P5 PB 1 8469 c d = -(∑r3∈QS 9,∑s3∈QS 9,(PI ⟨(r3:ℤ),(s3:ℤ)⟩:ℂ) *
       UU (((5*UQ (r3:ℤ) (s3:ℤ)+(s3:ℤ)*c-(r3:ℤ)*d:ℤ):ℂ)/9)) *
    (∑rp∈QS 941,∑sp∈QS 941,P6 (UY ⟨(rp:aI),(sp:aI)⟩) *
       UU (((9*UQ (rp:ℤ) (sp:ℤ)+(sp:ℤ)*c-(rp:ℤ)*d:ℤ):ℂ)/941)):=by
   unfold P5;rw[show (8469:ℕ)=9*941 by norm_num]
   have dZ:KB 9 941:=(Py.coprime_iff_not_dvd.mpr (by norm_num)).symm
   have n7:((9*941:ℕ):ℤ)≠0:=by norm_num
   have n6:(2823:ℤ)∣((9*941:ℕ):ℤ):=by norm_num
   refine(DK (m:=9) (n:=941) (by norm_num) (by norm_num) dZ (λx=>∑s∈QS (9*941),PB x (s:ℤ) *
     UU (((1*UQ x (s:ℤ)+(s:ℤ)*c-x*d:ℤ):ℂ)/((9*941:ℕ):ℂ))) (λx=>by
     refine QT rfl λs _=>?_
     rw[FT _ n6];refine aT (_ * ·) ?_
     refine Pa n7 (JN ⟨2*x+((9*941:ℕ):ℤ)-s-d,?_⟩)
     unfold UQ;ring)).trans ?_
   have kY:∀x:ℤ,(∑s∈QS (9*941),PB x (s:ℤ) *UU (((1*UQ x (s:ℤ)+(s:ℤ)*c-x*d:ℤ):ℂ)/((9*941:ℕ):ℂ))) =
     ∑s3∈QS 9,∑sp∈QS 941,PB x (941*(s3:ℤ)+9*(sp:ℤ)) *
       UU (((1*UQ x (941*(s3:ℤ)+9*(sp:ℤ))+(941*(s3:ℤ)+9*(sp:ℤ))*c-x*d:ℤ):ℂ)/((9*941:ℕ):ℂ)):=λx =>
    DK (m:=9) (n:=941) (by norm_num) (by norm_num) dZ
     (λy=>PB x y*UU (((1*UQ x y+y*c-x*d:ℤ):ℂ)/((9*941:ℕ):ℂ))) (λy=>by
     rw[FS _ n6];refine aT (_ * ·) ?_
     refine Pa n7 (JN ⟨2*y+((9*941:ℕ):ℤ)-x+c,by unfold UQ;ring⟩))
   simp_rw[kY]
   have dI:∀(S1 S2:Finset ℕ) (f1:ℕ->ℕ->ℂ) (f2:ℕ->ℕ->ℂ) (f0:ℕ->ℕ->ℕ->ℕ->ℂ),
     (∀a b c d,f0 a b c d = -(f1 a b)*f2 c d)->
     (∑a∈S1,∑c∈S2,∑b∈S1,∑d∈S2,f0 a b c d) =
     -(∑a∈S1,∑b∈S1,f1 a b)*(∑c∈S2,∑d∈S2,f2 c d):=by
    intro S1 S2 f1 f2 f0 hf;simp_rw[hf,←J6];rw[neg_mul,Jx,←Ys];refine QT rfl λa _=>?_
    rw[JX,Jx,←Ys];exact QT rfl λb _=>by rw[←J6,neg_mul]
   refine dI (QS 9) (QS 941) _ _ _ λr3 s3 rp sp=>?_
   have hp:PB (941*(r3:ℤ)+9*(rp:ℤ)) (941*(s3:ℤ)+9*(sp:ℤ)) = -(PI ⟨(r3:ℤ),(s3:ℤ)⟩:ℂ) *
      P6 (UY ⟨(rp:aI),(sp:aI)⟩):=by
    rw[NY];have he:PI ⟨941*(r3:ℤ)+9*(rp:ℤ),941*(s3:ℤ)+9*(sp:ℤ)⟩ = -PI ⟨(r3:ℤ),(s3:ℤ)⟩:=by
     simp only[PI];have hm:(941*(r3:ℤ)+9*rp+(941*s3+9*sp))%3=(2*((r3:ℤ)+s3))%3:=by omega
     rw[hm];split_ifs<;>omega
    have wA:UY ⟨((941*(r3:ℤ)+9*(rp:ℤ):ℤ):aI),((941*(s3:ℤ)+9*(sp:ℤ):ℤ):aI)⟩ =UY ⟨(rp:aI),(sp:aI)⟩:=by
     have NP:(941:aI)=0:=KO 941
     have Dg:(⟨((941*(r3:ℤ)+9*(rp:ℤ):ℤ):aI),((941*(s3:ℤ)+9*(sp:ℤ):ℤ):aI)⟩:Fp2) =
       (9:Fp2)*⟨(rp:aI),(sp:aI)⟩ :=
      Fp2.ext (by push_cast;rw[NP];change _=(9:aI)*rp-0*sp;ring)
       (by push_cast;rw[NP];change _=(9:aI)*sp+0*rp-0*sp;ring)
     rw[Dg,FE,show UY (9:Fp2)=1 from by
      simpa using Fb 9 (by rw[Ne,J1];norm_num),
      one_mul]
    rw[he,wA];push_cast;ring
   have he:UU (((1*UQ (941*(r3:ℤ)+9*(rp:ℤ)) (941*(s3:ℤ)+9*(sp:ℤ)) +(941*(s3:ℤ)+9*(sp:ℤ))*c -
      (941*(r3:ℤ)+9*(rp:ℤ))*d:ℤ):ℂ)/((9*941:ℕ):ℂ)) =
     UU (((5*UQ (r3:ℤ) (s3:ℤ)+(s3:ℤ)*c-(r3:ℤ)*d:ℤ):ℂ)/9) *
     UU (((9*UQ (rp:ℤ) (sp:ℤ)+(sp:ℤ)*c-(rp:ℤ)*d:ℤ):ℂ)/941):=by
    rw[←Pd]
    have Lz:(((1*UQ (941*(r3:ℤ)+9*(rp:ℤ)) (941*(s3:ℤ)+9*(sp:ℤ)) +(941*(s3:ℤ)+9*(sp:ℤ))*c -
       (941*(r3:ℤ)+9*(rp:ℤ))*d:ℤ):ℂ)/((9*941:ℕ):ℂ)) =
      (((5*UQ (r3:ℤ) (s3:ℤ)+(s3:ℤ)*c-(r3:ℤ)*d:ℤ):ℂ)/9 +
       ((9*UQ (rp:ℤ) (sp:ℤ)+(sp:ℤ)*c-(rp:ℤ)*d:ℤ):ℂ)/941) +
      ((104*UQ (r3:ℤ) (s3:ℤ)+(2*(r3:ℤ)-(s3:ℤ))*(rp:ℤ) +(2*(s3:ℤ)-(r3:ℤ))*(sp:ℤ):ℤ):ℂ):=by
     unfold UQ;push_cast;ring
    rw[Lz,PK]
   exact(aV (· * ·) hp he).trans (by ring)
  have RL:UU ((1:ℂ)/8469)=UU ((2:ℂ)/9)*UU ((-209:ℂ)/941):=by rw[←Pd];exact aT UU (by norm_num)
  have hm9:=Mq i;have z6:=MP i;dsimp only at hm9 z6
  rw[Dq,RL]
  calc (-(∑r3∈QS 9,∑s3∈QS 9,_) *
        (∑rp∈QS 941,∑sp∈QS 941,_)) *
        ((c:ℂ)+(d:ℂ)*Pg)*(UU (2/9)*UU (-209/941))
      = (-(∑r3∈QS 9,∑s3∈QS 9,_)*UU (2/9) *
          ((c:ℂ)+(d:ℂ)*Pg)) *
        ((∑rp∈QS 941,∑sp∈QS 941,_)*UU (-209/941)):=by ring
    _=(-(∑r3∈QS 9,∑s3∈QS 9,_)*UU (2/9) *
          ((c:ℂ)+(d:ℂ)*Pg)*P6 (UY (UP u))) *
        ((Ps:ℂ)*UR^366*Jz UR PF):=by
        rw[z6];ring
    _=27*((Ps:ℂ)*UR^366*Jz UR PF):=by
        rw[hm9]
 rw[mul_assoc,J6]
 have Nf:(∑i:e7,UU ((1:ℂ)/8469) *(P5 PB 1 8469 ((UO i).a-2*(UO i).b) (2*(UO i).a-(UO i).b) *
    ((((UO i).a-2*(UO i).b:ℤ):ℂ) +((2*(UO i).a-(UO i).b:ℤ):ℂ)*Pg))) =
   6*(27*((Ps:ℂ)*UR^366*Jz UR PF)):=by
  have:∀i:e7,UU ((1:ℂ)/8469) *(P5 PB 1 8469 ((UO i).a-2*(UO i).b) (2*(UO i).a-(UO i).b) *
     ((((UO i).a-2*(UO i).b:ℤ):ℂ) +((2*(UO i).a-(UO i).b:ℤ):ℂ)*Pg)) =
    27*((Ps:ℂ)*UR^366*Jz UR PF):=λi=>by
   simpa[mul_comm,mul_left_comm,mul_assoc] using k7 i
  simp only[this,JC,JW,Zm,nsmul_eq_mul];push_cast;rfl
 have wD:((Jz Pn PF:Q0d):ℂ) =Jz UR PF:=by simp only[PF,map_sum,map_mul,YN,Ya];push_cast;rfl
 have hc:(PE:ℂ) = -((Ps:ℂ)/941)*UR^366*Jz UR PF:=by rw[←wD];rfl
 refine(aT ((-1/(18*(8469:ℂ))) * ·) Nf).trans ?_
 rw[hc];ring
private lemma MO (i:e7) :
  let u:=UO i;let c:=u.a-2*u.b;let d:=2*u.a-u.b
  (∑rp∈QS 885481,∑sp∈QS 885481,P6 (UY ⟨(rp:aI),(sp:aI)⟩) *
    UU (((3*UQ (rp:ℤ) (sp:ℤ)+(sp:ℤ)*c-(rp:ℤ)*d:ℤ):ℂ)/885481)) *
   UU ((-295160:ℂ)/885481) =
  (885481:ℂ)*P6 (UY (UP u)):=by
 intro u c d
 suffices MS:∀(N8:ℕ),N8=885481->(∑rp∈QS N8,∑sp∈QS N8,P6 (UY ⟨(rp:aI),(sp:aI)⟩) *
     UU (((3*UQ (rp:ℤ) (sp:ℤ)+(sp:ℤ)*c-(rp:ℤ)*d:ℤ):ℂ)/885481)) *
    UU ((-295160:ℂ)/885481) =
   (885481:ℂ)*P6 (UY (UP u)) from MS 885481 rfl
 intro N8 hN8;have bS:0<N8:=by omega
 have kM:(N8:ℤ)=885481:=by exact_mod_cast hN8
 let k:ℤ:=590321;have pR:((885481:ℤ):aI)=0:=(J1 _ 941).mpr (by norm_num)
 have pC:(∑rp∈QS N8,∑sp∈QS N8,P6 (UY ⟨(rp:aI),(sp:aI)⟩) *
    UU (((3*UQ (rp:ℤ) (sp:ℤ)+(sp:ℤ)*c-(rp:ℤ)*d:ℤ):ℂ)/885481)) =
   ∑rp∈QS N8,∑sp∈QS N8,P6 (UY ⟨(((rp:ℤ)+k*u.a:ℤ):aI),(((sp:ℤ)+k*u.b:ℤ):aI)⟩) *
    UU (((3*UQ (rp:ℤ) (sp:ℤ)+295160:ℤ):ℂ)/885481):=by
  have hfx:∀x y:ℤ,P6 (UY ⟨((x+(N8:ℤ):ℤ):aI),(y:aI)⟩) =P6 (UY ⟨(x:aI),(y:aI)⟩):=λx y =>
   aT (P6∘UY) (Fp2.ext (by rw[kM,Uk,pR,add_zero]) rfl)
  have hfy:∀x y:ℤ,P6 (UY ⟨(x:aI),((y+(N8:ℤ):ℤ):aI)⟩) =P6 (UY ⟨(x:aI),(y:aI)⟩):=λx y =>
   aT (P6∘UY) (Fp2.ext rfl (by rw[kM,Uk,pR,add_zero]))
  refine(FH (C:=N8) bS (λx=>∑s∈QS N8,P6 (UY ⟨(x:aI),(s:aI)⟩) *
    UU (((3*UQ x (s:ℤ)+(s:ℤ)*c-x*d:ℤ):ℂ)/885481))
   (λx=>QT rfl λs _=>aV (· * ·) (hfx x s) (by rw[kM];exact Pa (by norm_num) (JN
     ⟨3*(2*x+885481-s)-d,by unfold UQ;ring⟩))) (k*u.a)).trans ?_
  refine QT rfl λrp _=>?_
  refine(FH (C:=N8) bS (λy=>P6 (UY ⟨(((rp:ℤ)+k*u.a:ℤ):aI),(y:aI)⟩) *
    UU (((3*UQ ((rp:ℤ)+k*u.a) y+y*c-((rp:ℤ)+k*u.a)*d:ℤ):ℂ)/885481))
   (λy=>aV (· * ·) (hfy _ y) (by rw[kM];exact Pa (by norm_num) (JN
     ⟨3*(2*y+885481-((rp:ℤ)+k*u.a))+c,by unfold UQ;ring⟩))) (k*u.b)).trans ?_
  refine QT rfl λsp _=>aT (_ * ·) ?_
  have N5:u.a^2-u.a*u.b+u.b^2=1:=(UT u).mpr ⟨i,rfl⟩
  refine Pa (by norm_num) (JN ⟨2*((rp:ℤ)*(2*u.a-u.b)-(sp:ℤ)*(u.a-2*u.b))+1180641,?_⟩)
  have hq:(3*UQ ((rp:ℤ)+k*u.a) ((sp:ℤ)+k*u.b) +((sp:ℤ)+k*u.b)*c-((rp:ℤ)+k*u.a)*d) -
    (3*UQ (rp:ℤ) (sp:ℤ)+295160) =
    (3*k-1)*((rp:ℤ)*d-(sp:ℤ)*c) +
    (3*k^2-2*k)*(u.a^2-u.a*u.b+u.b^2)-295160:=by
   dsimp only[c,d];unfold UQ;ring
  have a4:3*(k:ℤ)-1=2*885481:=by dsimp only[k];norm_num
  have dW:3*(k:ℤ)^2-2*k-295160=885481*1180641:=by dsimp only[k];norm_num
  rw[hq,a4,N5];dsimp only[c,d];linear_combination dW
 rw[pC,Jx];simp_rw[Jx,mul_assoc]
 have tH:∀r s:ℕ,UU (((3*UQ (r:ℤ) (s:ℤ)+295160:ℤ):ℂ)/885481) *
   UU ((-295160:ℂ)/885481)=UU (((3*UQ (r:ℤ) (s:ℤ):ℤ):ℂ)/885481) :=
  λr s=>(Pd _ _).symm.trans (aT UU (by push_cast;ring))
 simp_rw[tH]
 let G:ℕ->ℕ->ℂ:=λr s =>
  P6 (UY ⟨(((r:ℤ)+k*u.a:ℤ):aI),(((s:ℤ)+k*u.b:ℤ):aI)⟩) *UU (((3*UQ (r:ℤ) (s:ℤ):ℤ):ℂ)/885481)
 change (∑rp∈QS N8,∑sp∈QS N8,G rp sp)=_
 have l2:∀(N P:ℕ),N=P*P->(∑rp∈QS N,∑sp∈QS N,G rp sp) =∑x0∈QS P,∑y0∈QS P,
    ∑x1∈QS P,∑y1∈QS P,G (x0+P*x1) (y0+P*y1):=by
  rintro _ P rfl;rw[Fi];refine QT rfl λx0 _=>?_
  simp_rw[Fi (M:=P) (K:=P)];exact JX
 have zL:∀m:ℤ,(∑j∈QS 941,UU (((m*(j:ℤ):ℤ):ℂ)/941)) =if (941:ℤ)∣m then(941:ℂ) else 0:=λm=>by
  simpa only[ZV] using FR (n:=941) (by norm_num) m
 have jS:(941:aI)=0:=KO 941
 have dX:∀x0∈QS 941,∀y0∈QS 941,(∑x1∈QS 941,∑y1∈QS 941,G (x0+941*x1) (y0+941*y1)) =
   if x0=0∧y0=0 then(885481:ℂ)*P6 (UY (UP u)) else 0:=by
  intro x0 RF y0 MV
  have ht:∀x1 y1:ℕ,G (x0+941*x1) (y0+941*y1) =G x0 y0*UU (((3*(2*(x0:ℤ)-(y0:ℤ))*(x1:ℤ):ℤ):ℂ)/941) *
     UU (((3*(2*(y0:ℤ)-(x0:ℤ))*(y1:ℤ):ℤ):ℂ)/941):=λx1 y1=>by
   dsimp only[G]
   have hf:(⟨((((x0+941*x1:ℕ):ℤ)+k*u.a:ℤ):aI),((((y0+941*y1:ℕ):ℤ)+k*u.b:ℤ):aI)⟩:Fp2) =
     ⟨(((x0:ℤ)+k*u.a:ℤ):aI),(((y0:ℤ)+k*u.b:ℤ):aI)⟩ :=
    Fp2.ext (by push_cast;rw[jS];ring) (by push_cast;rw[jS];ring)
   rw[hf,mul_assoc,mul_assoc,←Pd,←Pd];refine aT (P6 _ * ·) ?_
   symm;rw[←PK _ (3*UQ (x1:ℤ) (y1:ℤ))];exact aT UU (by unfold UQ;push_cast;ring)
  simp_rw[ht,←J6,zL,←Jx,←J6,zL];by_cases aE:x0=0∧y0=0
  · rcases aE with ⟨rE,rB⟩;subst rE;subst rB
    have jK:(941:ℤ)∣3*(2*((0:ℕ):ℤ)-((0:ℕ):ℤ)):=by simp
    rw[if_pos (⟨rfl,rfl⟩:(0:ℕ)=0∧(0:ℕ)=0),if_pos jK];have cI:G 0 0=P6 (UY (UP u)):=by
     dsimp only[G]
     have hku:(⟨((((0:ℕ):ℤ)+k*u.a:ℤ):aI),((((0:ℕ):ℤ)+k*u.b:ℤ):aI)⟩:Fp2) =(k:Fp2)*UP u :=
      Fp2.ext (by change _=(k:aI)*u.a-0*u.b;push_cast;ring)
       (by change _=(k:aI)*u.b+0*u.a-0*u.b;push_cast;ring)
     rw[hku,FE,Fb k (PU k (by dsimp[k];norm_num)),one_mul]
     have dG:UU (((3*UQ ((0:ℕ):ℤ) ((0:ℕ):ℤ):ℤ):ℂ)/885481)=1:=by unfold UQ;norm_num[Db]
     rw[dG,mul_one]
    rw[cI];ring
  · rw[if_neg aE]
    by_cases h1:(941:ℤ)∣3*(2*(x0:ℤ)-(y0:ℤ))
    · have h2:¬(941:ℤ)∣3*(2*(y0:ℤ)-(x0:ℤ)):=λh2=>aE (by
       have hz1:(3:aI)*(2*(x0:aI)-y0)=0:=by have:=(J1 _ 941).mpr h1;push_cast at this;exact this
       have hz2:(3:aI)*(2*(y0:aI)-x0)=0:=by have:=(J1 _ 941).mpr h2;push_cast at this;exact this
       have h9:(9:aI)≠0:=by simpa using PU 9 (by norm_num)
       have hx:(x0:aI)=0:=aW h9 (by rw[mul_zero];linear_combination 2*hz1+hz2)
       have hy:(y0:aI)=0:=aW h9 (by rw[mul_zero];linear_combination hz1+2*hz2)
       exact⟨by simpa[Jr (QW.mp RF)] using aT ZS hx,by simpa[Jr (QW.mp MV)] using aT ZS hy⟩)
      rw[if_neg h2,mul_zero]
    · rw[if_neg h1,mul_zero,zero_mul]
 rw[l2 N8 941 (by omega)]
 have hr:∀x0∈QS 941,(∑y0∈QS 941,∑x1∈QS 941,∑y1∈QS 941,G (x0+941*x1) (y0+941*y1)) =
   if x0=0 then(885481:ℂ)*P6 (UY (UP u)) else 0:=λx0 RF=>by
  rw[QT rfl λy0 MV=>dX x0 RF y0 MV];by_cases hx:x0=0
  · subst hx;rw[if_pos rfl,U7 0 (λy _ hy=>if_neg (λh=>hy h.2))
     (λh=>(h (QW.mpr (by norm_num))).elim),if_pos ⟨rfl,rfl⟩]
  · rw[if_neg hx];exact Vx λy _=>if_neg (λh=>hx h.1)
 rw[QT rfl hr,U7 0 (λx _ hx=>if_neg hx) (λh=>(h (QW.mpr (by norm_num))).elim),if_pos rfl]
private def RE:Ji (e6) ℤ :=⟨KU ![![1,0],![2656443,1]],by simp[Kf]⟩
private lemma So : ((fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] RE)≠(fE:UpperHalfPlane->ℂ):=by
 intro Dg
 have Nj:=Dt (by norm_num:0<2656443) (by norm_num)
  (h:=3) (by norm_num) (Or.inr (by norm_num)) (by norm_num) RE rfl rfl rfl
 simp only[show (3:ℕ)≠1 by norm_num,↓reduceIte] at Nj
 have k7:∀i:e7,
   let u:=UO i;let c:=u.a-2*u.b;let d:=2*u.a-u.b
   P5 PB 1 2656443 c d*((c:ℂ)+(d:ℂ)*Pg)*UU ((1:ℂ)/2656443) =
   -9*Pg^2*(885481:ℂ):=by
  intro i u c d
  have Dq:P5 PB 1 2656443 c d =(∑r3∈QS 3,∑s3∈QS 3,(PI ⟨(r3:ℤ),(s3:ℤ)⟩:ℂ) *
      UU (((UQ (r3:ℤ) (s3:ℤ)+(s3:ℤ)*c-(r3:ℤ)*d:ℤ):ℂ)/3)) *
    (∑rp∈QS 885481,∑sp∈QS 885481,P6 (UY ⟨(rp:aI),(sp:aI)⟩) *
      UU (((3*UQ (rp:ℤ) (sp:ℤ)+(sp:ℤ)*c-(rp:ℤ)*d:ℤ):ℂ) /885481)):=by
   unfold P5;rw[show (2656443:ℕ)=3*885481 by norm_num]
   have bB:KB 3 885481:=(Nat.prime_three.coprime_iff_not_dvd.mpr (by norm_num))
   have nC:((3*885481:ℕ):ℤ)≠0:=by norm_num
   have nB:(2823:ℤ)∣((3*885481:ℕ):ℤ):=by norm_num
   refine(DK (m:=3) (n:=885481) (by norm_num) (by norm_num) bB (λx=>∑s∈QS (3*885481),PB x (s:ℤ) *
     UU (((1*UQ x (s:ℤ)+(s:ℤ)*c-x*d:ℤ):ℂ)/((3*885481:ℕ):ℂ))) (λx=>by
     refine QT rfl λs _=>?_
     rw[FT _ nB];refine aT (_ * ·) ?_
     refine Pa nC (JN ⟨2*x+((3*885481:ℕ):ℤ)-s-d,?_⟩)
     unfold UQ;ring)).trans ?_
   have kY:∀x:ℤ,(∑s∈QS (3*885481),PB x (s:ℤ) *
     UU (((1*UQ x (s:ℤ)+(s:ℤ)*c-x*d:ℤ):ℂ)/((3*885481:ℕ):ℂ))) =
     ∑s3∈QS 3,∑sp∈QS 885481,PB x (885481*(s3:ℤ)+3*(sp:ℤ)) *
       UU (((1*UQ x
         (885481*(s3:ℤ)+3*(sp:ℤ))+(885481*(s3:ℤ)+3*(sp:ℤ))*c-x*d:ℤ):ℂ)/((3*885481:ℕ):ℂ)):=λx =>
    DK (m:=3) (n:=885481) (by norm_num) (by norm_num) bB
     (λy=>PB x y*UU (((1*UQ x y+y*c-x*d:ℤ):ℂ)/((3*885481:ℕ):ℂ))) (λy=>by
     rw[FS _ nB];refine aT (_ * ·) ?_
     refine Pa nC (JN ⟨2*y+((3*885481:ℕ):ℤ)-x+c,by unfold UQ;ring⟩))
   simp_rw[kY];rw[Jx];refine QT rfl λr3 _=>?_
   rw[JX,Jx];refine QT rfl λs3 _=>?_
   rw[JX];conv_rhs=>rw[J6];arg 2;ext rp;rw[J6]
   rw[JX];refine QT rfl λrp _=>QT rfl λsp _=>?_
   have hp:PB (885481*(r3:ℤ)+3*(rp:ℤ)) (885481*(s3:ℤ)+3*(sp:ℤ)) =(PI ⟨(r3:ℤ),(s3:ℤ)⟩:ℂ) *
      P6 (UY ⟨(rp:aI),(sp:aI)⟩):=by
    rw[NY];have he:PI ⟨885481*(r3:ℤ)+3*(rp:ℤ),885481*(s3:ℤ)+3*(sp:ℤ)⟩ =PI ⟨(r3:ℤ),(s3:ℤ)⟩:=by
     simp only[PI];rw[show (885481*(r3:ℤ)+3*rp+(885481*s3+3*sp))%3 =((r3:ℤ)+s3)%3 by omega]
    have mE:UY ⟨((885481*(r3:ℤ)+3*(rp:ℤ):ℤ):aI),((885481*(s3:ℤ)+3*(sp:ℤ):ℤ):aI)⟩ =
      UY ⟨(rp:aI),(sp:aI)⟩:=by
     have h0:(885481:aI)=0:=by simpa using (Jn 885481 941).mpr (by norm_num)
     have h3p:(⟨((885481*(r3:ℤ)+3*(rp:ℤ):ℤ):aI),((885481*(s3:ℤ)+3*(sp:ℤ):ℤ):aI)⟩:Fp2) =
       (3:Fp2)*⟨(rp:aI),(sp:aI)⟩ :=
      Fp2.ext (by push_cast;rw[h0];change _=(3:aI)*rp-0*sp;ring)
       (by push_cast;rw[h0];change _=(3:aI)*sp+0*rp-0*sp;ring)
     rw[h3p,FE,show UY (3:Fp2)=1 from by
      simpa using Fb 3 (by rw[Ne,J1];norm_num),
      one_mul]
    rw[he,mE]
   have he:UU (((1*UQ (885481*(r3:ℤ)+3*(rp:ℤ)) (885481*(s3:ℤ)+3*(sp:ℤ)) +
      (885481*(s3:ℤ)+3*(sp:ℤ))*c -
      (885481*(r3:ℤ)+3*(rp:ℤ))*d:ℤ):ℂ)/((3*885481:ℕ):ℂ)) =
     UU (((UQ (r3:ℤ) (s3:ℤ)+(s3:ℤ)*c-(r3:ℤ)*d:ℤ):ℂ)/3) *
     UU (((3*UQ (rp:ℤ) (sp:ℤ)+(sp:ℤ)*c-(rp:ℤ)*d:ℤ):ℂ)/885481):=by
    rw[←Pd]
    have Lz:(((1*UQ (885481*(r3:ℤ)+3*(rp:ℤ)) (885481*(s3:ℤ)+3*(sp:ℤ)) +(885481*(s3:ℤ)+3*(sp:ℤ))*c -
       (885481*(r3:ℤ)+3*(rp:ℤ))*d:ℤ):ℂ)/((3*885481:ℕ):ℂ)) =
      (((UQ (r3:ℤ) (s3:ℤ)+(s3:ℤ)*c-(r3:ℤ)*d:ℤ):ℂ)/3 +
       ((3*UQ (rp:ℤ) (sp:ℤ)+(sp:ℤ)*c-(rp:ℤ)*d:ℤ):ℂ)/885481) +
      ((295160*UQ (r3:ℤ) (s3:ℤ)+(2*(r3:ℤ)-(s3:ℤ))*(rp:ℤ) +(2*(s3:ℤ)-(r3:ℤ))*(sp:ℤ):ℤ):ℂ):=by
     unfold UQ;push_cast;ring
    rw[Lz,PK]
   exact(aV (· * ·) hp he).trans (by ring)
  have z6:=MO i;dsimp only at z6
  have m7:(∑r3∈QS 3,∑s3∈QS 3,(PI ⟨(r3:ℤ),(s3:ℤ)⟩:ℂ) *
      UU (((UQ (r3:ℤ) (s3:ℤ)+(s3:ℤ)*c-(r3:ℤ)*d:ℤ):ℂ)/3)) *
    UU ((1:ℂ)/3)*((c:ℂ)+(d:ℂ)*Pg) *
    P6 (UY (UP u)) = -9*Pg^2:=by
   have E8:∀m:ℤ,UU ((m:ℂ)/3) =if m%3=0 then 1 else if m%3=1 then Pg else -1-Pg:=λm=>by
    have h0:=Dm (3*m);dsimp only at h0;rw[show ((3*m:ℤ):ℂ)/9=(m:ℂ)/3 by push_cast;ring] at h0
    rw[h0];have hm:m%3=0∨m%3=1∨m%3=2:=by omega
    have h9:(3*m)%9=3*(m%3):=by omega
    rcases hm with h | h | h<;>(simp only[h9,h];norm_num)
   have kR:UU ((1:ℂ)/3)=Pg:=by simpa using E8 1
   have m5:Pg^2 = -Pg-1:=by linear_combination FP
   have m4:Pg^4=Pg:=by rw[pow_succ,DG,one_mul]
   dsimp only[c,d,u];rw[HR]
   fin_cases i<;>(
    simp only[Kk,YF,P6,VB,VF,ZA,UO,UQ,PI,E8,kR,Fin.isValue];norm_num;ring_nf
    have ho5:Pg^5 = -Pg-1:=by rw[show Pg^5=Pg^4*Pg by ring,m4,←pow_two,m5]
    repeat (first | rw[ho5] | rw[m4] | rw[DG] | rw[m5])
    ring_nf)
  have RL:UU ((1:ℂ)/2656443)=UU ((1:ℂ)/3)*UU ((-295160:ℂ)/885481):=by
   rw[←Pd];exact aT UU (by norm_num)
  rw[Dq,RL]
  calc ((∑r3∈QS 3,_)*(∑rp∈QS 885481,_)) *
        ((c:ℂ)+(d:ℂ)*Pg)*(UU (1/3)*UU (-295160/885481))
      = ((∑r3∈QS 3,_)*UU (1/3)*((c:ℂ)+(d:ℂ)*Pg)) *
        ((∑rp∈QS 885481,_)*UU (-295160/885481)):=by ring
    _=((∑r3∈QS 3,_)*UU (1/3)*((c:ℂ)+(d:ℂ)*Pg) *
          P6 (UY (UP u)))*(885481:ℂ):=by rw[z6];ring
    _ = -9*Pg^2*(885481:ℂ):=by rw[m7]
 have LY:(QU 3 ((fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] RE)).coeff 3 =Pg^2:=by
  rw[Nj,mul_assoc,J6]
  have:∀i:e7,UU ((1:ℂ)/2656443) *(P5 PB 1 2656443 ((UO i).a-2*(UO i).b) (2*(UO i).a-(UO i).b) *
     ((((UO i).a-2*(UO i).b:ℤ):ℂ) +((2*(UO i).a-(UO i).b:ℤ):ℂ)*Pg)) =
    -9*Pg^2*(885481:ℂ):=λi=>by
   simpa[mul_comm,mul_left_comm,mul_assoc] using k7 i
  have hs:(∑i:e7,UU ((1:ℂ)/2656443) *(P5 PB 1 2656443 ((UO i).a-2*(UO i).b) (2*(UO i).a-(UO i).b) *
     ((((UO i).a-2*(UO i).b:ℤ):ℂ)+((2*(UO i).a-(UO i).b:ℤ):ℂ)*Pg))) =
    6*(-9*Pg^2*(885481:ℂ)):=by
   rw[QT rfl λi _=>this i,JC,JW,Zm,nsmul_eq_mul];push_cast;rfl
  exact(aT ((-1/(18*(2656443:ℂ))) * ·) hs).trans (by ring)
 let c3:ℕ->ℂ:=λm => if m%3=0 then F0 (m/3) else 0
 have hf3:∀z:UpperHalfPlane,(fE:UpperHalfPlane->ℂ) z =∑' m:ℕ,c3 m*Jb 3 (z:ℂ)^m:=λz=>by
  change DD z=_;rw[Dl z]
  have uX:Uv (λm:ℕ=>c3 m*Jb 3 (z:ℂ)^m) ⊆ Set.range (λn:ℕ=>3*n):=λm hm=>by
   have h0:m%3=0:=by by_contra h;exact hm (by dsimp[c3];rw[if_neg h,zero_mul])
   exact⟨m/3,by dsimp;omega⟩
  refine((Function.Injective.tsum_eq (λ_ _ h=>by omega) uX).symm.trans (tsum_congr λn=>by
    dsimp only[c3];rw[if_pos (WN 3 n),Yq _ (by norm_num:0<3)];refine aT (F0 n * ·) ?_
    rw[PQ Q0g,PQ (by norm_num)]
    exact aT UU (by push_cast;ring))).symm
 have Ai:(QU 3 (fE:UpperHalfPlane->ℂ)).coeff 3=1:=by
  rw[PZ (by norm_num:(0:ℝ)<3) fE c3 (by simp[c3,F0]) (by norm_num:(0:ℝ)≤44) (λm=>by
    dsimp[c3];split_ifs
    · refine eE (Ha (m/3)) (eR ?_ (by norm_num))
      exact pow_le_pow_left₀ (KM _) (by exact_mod_cast Nat.div_le_self m 3) 2
    · norm_num) (Q03 hf3) 3]
  simp[c3,Hi]
 rw[Dg,Ai] at LY
 have:(Pg^2).im=(1:ℂ).im:=aT G0 LY.symm
 rw[show Pg^2 = -1-Pg by linear_combination FP] at this
 have hs:0<JZ 3:=Real.sqrt_pos.mpr (by norm_num)
 simp only[Complex.neg_im,Complex.sub_im,WY,Pg] at this;linarith
private def Pz (k:ℤ):Ji (e6) ℤ :=⟨KU ![![1,0],![k,1]],by simp[Kf]⟩
private lemma DZ (a b:ℤ):Pz a*Pz b=Pz (a+b):=by
 ext i j;change ((Pz a).1*(Pz b).1) i j=(Pz (a+b)).1 i j
 fin_cases i<;>fin_cases j<;>simp[Pz,Ky,add_comm]
private lemma RJ (k n:ℤ):(Pz k)^n=Pz (n*k):=by
 refine Vk n (by simp;ext i j;fin_cases i<;>fin_cases j<;>simp[Pz])
  (λm hm=>by rw[zpow_add_one,hm,DZ];exact aT Pz (by ring))
  (λm hm=>by
   rw[zpow_sub_one,hm]
   have Hn:(Pz k)⁻¹=Pz (-k) :=mul_left_cancel (a:=Pz k) (by
     rw[mul_inv_cancel,DZ,add_neg_cancel]
     ext i j;fin_cases i<;>fin_cases j<;>simp[Pz])
   rw[Hn,DZ];exact aT Pz (by ring))
private lemma DN (γ:Ji (e6) ℤ)(i j:e6) : (↑(JI ℝ γ):Matrix (e6) (e6) ℝ) i j=(γ.1 i j:ℝ):=rfl
private lemma Fh (x:ℝ)(i j:e6) : (↑(J8 x):Matrix (e6) (e6) ℝ) i j =KU ![![(1:ℝ),x],![0,1]] i j:=rfl
private lemma Hw (γ:Ji (e6) ℤ) (B:Matrix (e6) (e6) ℤ) (h:γ.1*B=1):(γ⁻¹).1=B:=by
 calc (γ⁻¹).1=(γ⁻¹).1*1:=(Matrix.mul_one _).symm
   _=(γ⁻¹).1*(γ.1*B):=by rw[h]
   _=((γ⁻¹).1*γ.1)*B:=(Matrix.mul_assoc _ _ _).symm
   _=1*B:=by rw[show (γ⁻¹).1*γ.1=1 from aT Zx (inv_mul_cancel γ)]
   _=B:=Matrix.one_mul B
private lemma MC (γ:Ji (e6) ℤ)(z:UpperHalfPlane) : JR γ z=(γ.1 1 0:ℂ)*(z:ℂ)+(γ.1 1 1:ℂ):=by simp[JR]
private lemma Fo {a b:ℕ}(ha:a<941)(hb:b<941) (h:(a:aI)=(b:aI)):a=b:=by
 have hv:=aT ZS h;rw[Jr ha,Jr hb] at hv;exact hv
private lemma F8 (a:ℤ) : ((a%941).toNat:aI)=(a:aI):=by
 have h1:(((a%941).toNat:ℤ):aI)=((a%941:ℤ):aI) :=aT Int.cast (Jh (Jc a (by norm_num)));rw[JO] at h1
 exact h1.trans (ZMod.intCast_mod a 941)
private lemma FK {M:ℕ} : (1:ℝ)∈(Z1 M).strictPeriods:=by
 rw[Subgroup.mem_strictPeriods_iff]
 refine⟨⟨KU ![![1,1],![0,1]],by simp[Kf]⟩,by change ((0:ℤ):ZMod M)=0;simp,?_⟩
 apply V9;ext i j
 let QK:Ji (e6) ℤ :=⟨KU ![![(1:ℤ),1],![0,1]],by simp[Kf]⟩
 exact(DN QK i j).trans ((show (QK.1 i j:ℝ) =
  KU ![![(1:ℝ),1],![0,1]] i j by fin_cases i<;>fin_cases j<;>simp[QK]).trans
  (Fh 1 i j).symm)
private lemma Ds {M:ℕ} : (1:ℝ)∈(Z0 M).strictPeriods:=by
 rw[Subgroup.mem_strictPeriods_iff]
 refine⟨⟨KU ![![1,1],![0,1]],by simp[Kf]⟩,Dj _ (eZ _) (eZ _) (eZ _),?_⟩
 apply V9;ext i j
 let QK:Ji (e6) ℤ :=⟨KU ![![(1:ℤ),1],![0,1]],by simp[Kf]⟩
 exact(DN QK i j).trans ((show (QK.1 i j:ℝ) =
  KU ![![(1:ℝ),1],![0,1]] i j by fin_cases i<;>fin_cases j<;>simp[QK]).trans
  (Fh 1 i j).symm)
private lemma DX {Γ:eD (Vt (e6) ℝ)} [Γ.IsArithmetic] (g:aO Γ 2) (h1:(1:ℝ)∈Γ.strictPeriods) :
  (QU 1 (g:UpperHalfPlane->ℂ)).coeff 0=0:=by
 have jL:IsCusp OnePoint.infty Γ :=(Kh Γ).mpr (isCusp_SL2Z_iff'.mpr ⟨1,by simp⟩)
 have RU:Ki (g:UpperHalfPlane->ℂ):=by
  have:=(OnePoint.isZeroAt_iff_forall_SL2Z ((Kh Γ).mp jL)).mp (g.zero_at_cusps' jL) 1 (by simp)
  simpa using this
 have Nh:Jq ((g:UpperHalfPlane->ℂ)∘QV) 1 :=SlashInvariantFormClass.periodic_comp_ofComplex g h1
 have Le:AnalyticAt ℂ (Zv 1 (g:UpperHalfPlane->ℂ)) 0 :=JV eV Nh g.holo' RU.isBoundedAtImInfty
 rw[XN,Nat.factorial_zero,WP,inv_one,one_mul,
  iteratedDeriv_zero,UpperHalfPlane.cuspFunction_apply_zero eV Le Nh]
 exact Filter.Tendsto.limUnder_eq RU
private lemma Nn : OMA.S_mo_207238.IsEllipticNewformOfConductor PP 7969329 fE:=by
 refine⟨ND,λM g ⟨hM,hg⟩=>?_⟩
 let _:NeZero M:=⟨hM.ne'⟩;have sQ:(g:UpperHalfPlane->ℂ)=(fE:UpperHalfPlane->ℂ):=by
  ext τ
  have h1:aS (λm:ℕ =>
    (QU 1 (g:UpperHalfPlane->ℂ)).coeff m •Jb 1 (τ:ℂ)^m) (g τ) :=
   Ke eV (SlashInvariantFormClass.periodic_comp_ofComplex g FK) g.holo' (by
     have hc:IsCusp OnePoint.infty (Z1 M) :=(Kh _).mpr (isCusp_SL2Z_iff'.mpr ⟨1,by simp⟩)
     have hz:=(OnePoint.isZeroAt_iff_forall_SL2Z ((Kh _).mp hc)).mp
      (g.zero_at_cusps' hc) 1 (by simp)
     exact(by simpa using hz:Ki g).isBoundedAtImInfty) τ
  have h2:aS (λm:ℕ =>
    (QU 1 (fE:UpperHalfPlane->ℂ)).coeff m •Jb 1 (τ:ℂ)^m) (fE τ) :=
   Ke eV (SlashInvariantFormClass.periodic_comp_ofComplex fE FK) fE.holo' (by
     have hz:=PX (by norm_num:0<2823) (FT 2823 (eX _)) (FS 2823 (eX _)) 1
     have:Ki (fE:UpperHalfPlane->ℂ):=by
      rw[Xu] at hz ⊢;intro ε hε;rcases hz (6*ε) (by positivity) with ⟨A,hA⟩
      refine⟨A,λz r8=>?_⟩
      have h1:(fE:UpperHalfPlane->ℂ) z=(1/6:ℂ)*(Pb PB∣[(2:ℤ)] (1:Ji (e6) ℤ)) z:=by
       change (1/6:ℂ)*Pb PB z=_;rw[G5]
      have h2:=hA z r8;rw[h1,norm_mul,show ‖(1/6:ℂ)‖=(1/6:ℝ) by norm_num];linarith
     exact this.isBoundedAtImInfty) τ
  have hce:∀m:ℕ,(QU 1 (g:UpperHalfPlane->ℂ)).coeff m =(QU 1 (fE:UpperHalfPlane->ℂ)).coeff m:=λm=>by
   rcases Q00 m 0 with rfl | hm
   · rw[DX g FK,F4];simp[F0]
   · rw[hg m (JJ hm),ND.2 m (JJ hm)]
  simp_rw[hce] at h1;exact h1.unique h2
 have d6:∀k:ℤ,((V6 7969329 M:ℕ):ℤ)∣k->(fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] Pz k=(fE:UpperHalfPlane->ℂ):=by
  have Rt:∀(a n:ℤ),(fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] Pz a=(fE:UpperHalfPlane->ℂ)->
    (fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] Pz (n*a)=(fE:UpperHalfPlane->ℂ):=by
   intro a n ha;rw[←RJ]
   refine Vk n (by simp) (λm hm=>by rw[zpow_add_one,K3,hm,ha]) (λm hm=>by
     rw[zpow_sub_one,K3,hm]
     have:=aT (λF:UpperHalfPlane->ℂ=>F∣[(2:ℤ)] (Pz a)⁻¹) ha
     simpa[←K3] using this.symm)
  have hfN:(fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] Pz 7969329=fE :=
   fE.slash_action_eq' _ ⟨Pz 7969329,by change (_:ZMod _)=0;simp only[Pz,VK,V7,KZ]
                                        exact_mod_cast KO _,rfl⟩
  have hfM:(fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] Pz (M:ℤ)=fE:=by
   rw[←sQ]
   exact g.slash_action_eq' _ ⟨Pz (M:ℤ),
    by change (_:ZMod _)=0;simp only[Pz,VK,V7,KZ];exact_mod_cast KO _,rfl⟩
  have gW:(fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] Pz (V6 7969329 M:ℤ)=fE:=by
   have SY:((V6 7969329 M:ℕ):ℤ)=Nat.gcdA 7969329 M*7969329+Nat.gcdB 7969329 M*(M:ℤ):=by
    linear_combination Nat.gcd_eq_gcd_ab 7969329 M
   rw[SY,←DZ,K3,Rt _ _ hfN,Rt _ _ hfM]
  rintro k ⟨q,rfl⟩;rw[mul_comm];exact Rt _ q gW
 have h9:9∣M:=by
  by_contra hn9
  have hd:V6 7969329 M∣2656443:=by
   have h1:V6 7969329 M∣9*885481:=XA _ _;have h2:¬(9∣V6 7969329 M):=λh=>hn9 (eY h (Xp _ _))
   have hc:KB 9 885481:=by norm_num
   have hg9:V6 (V6 7969329 M) 9∣3:=by
    have hd9:V6 (V6 7969329 M) 9∣9:=Xp _ _;rcases hd9 with ⟨q,hq⟩
    have:V6 (V6 7969329 M) 9≠9:=λhe =>
     h2 (he▸XA _ _)
    have:V6 (V6 7969329 M) 9≤9:=Zi (by norm_num) ⟨q,hq⟩
    interval_cases V6 (V6 7969329 M) 9<;>omega
   have h3:V6 7969329 M∣V6 (V6 7969329 M) 9*885481:=by
    refine Nat.dvd_trans (Nat.dvd_mul_left (V6 7969329 M) (V6 (V6 7969329 M) 885481) |> λ_=>?_) (eX
      _)
    exact(Gj).mpr h1
   exact eY (eY h3 (Us hg9 885481)) (by norm_num)
  exact So (d6 2656443 (by exact_mod_cast hd))
 have Nv:885481∣M:=by
  by_contra pX
  have hd:V6 7969329 M∣8469:=by
   have h1:V6 7969329 M∣885481*9:=by simpa[mul_comm] using XA 7969329 M
   have h2:¬(885481∣V6 7969329 M):=λh=>pX (eY h (Xp _ _))
   have zL:V6 (V6 7969329 M) 885481∣941:=by
    have Ch:V6 (V6 7969329 M) 885481∣941^2:=Xp _ _;rcases (Ze Py).mp Ch with ⟨j,hj,he⟩
    have:j≠2:=by rintro rfl;exact h2 (by rw[show 885481=941^2 by norm_num,←he];exact XA _ _)
    interval_cases j
    · simp[he]
    · simp[he]
    · contradiction
   exact eY (eY ((Gj).mpr h1) (Us zL 9)) (by norm_num)
  have hα_eq:K9 7969329 941=Pz 8469:=by ext i j;fin_cases i<;>fin_cases j<;>simp[K9,Pz]
  have TD:(PE:ℂ)=1:=by rw[←Dz];unfold Y5;rw[hα_eq,d6 8469 (by exact_mod_cast hd),F4,Hi]
  have c4:PE=1:=KJ TD;apply D3;rw[c4,map_one];exact⟨0,0,Fin.elim0,Fin.elim0,λi=>Fin.elim0 i,by simp⟩
 exact(by norm_num:KB 9 885481).mul_dvd_of_dvd_of_dvd h9 Nv
private lemma DY (b:ℕ->ℂ) : (∑k∈Jd (1:ℕ) 940,Jg (∑t∈QS 941,b t*UR^(k*t))) =
  941*(∑t∈QS 941,Jg (b t)) - Jg (∑t∈QS 941,b t):=by
 have AV:(∑k∈QS 941,Jg (∑t∈QS 941,b t*UR^(k*t))) =941*∑t∈QS 941,Jg (b t):=by
  have xR:∀z:ℂ,(Jg z:ℂ)=z*starRingEnd ℂ z :=λz=>(YG z).symm
  have k9:starRingEnd ℂ UR=UR⁻¹:=by
   have:UR*starRingEnd ℂ UR=1:=by
    rw[YG,Ga,UR,show 2*(QX:ℂ)*J7/941 =(((2*QX/941:ℝ):ℂ)*J7) by push_cast;ring,VD];norm_num
   exact aW (Po.ne_zero (by norm_num))
    (this.trans (mul_inv_cancel₀ (Po.ne_zero (by norm_num))).symm)
  apply Complex.ofReal_injective
  push_cast;simp_rw[xR,map_sum,map_mul,map_pow,k9,Jx,J6];rw[JX]
  refine(QT rfl λt1 _=>JX).trans ?_
  have pS:∀t1∈QS 941,∀t2∈QS 941,(∑k∈QS 941,(b t1*UR^(k*t1)) *(starRingEnd ℂ (b t2)*(UR⁻¹)^(k*t2))) =
    if t1=t2 then 941*(b t1*starRingEnd ℂ (b t1)) else 0:=by
   intro t1 gF t2 rX;have ht1':=QW.mp gF;have ht2':=QW.mp rX
   have lD:∀k:ℕ,(b t1*UR^(k*t1)) *(starRingEnd ℂ (b t2)*(UR⁻¹)^(k*t2)) =
     (b t1*starRingEnd ℂ (b t2)) *UU ((((t1:ℤ)-(t2:ℤ))*(k:ℤ):ℤ)/(941:ℂ)):=λk=>by
    rw[show (b t1*UR^(k*t1))*(starRingEnd ℂ (b t2)*(UR⁻¹)^(k*t2)) =
     (b t1*starRingEnd ℂ (b t2))*(UR^(k*t1)*(UR⁻¹)^(k*t2)) by ring]
    congr 1;rw[D8]
    have RG:UU ((1:ℂ)/941)^(k*t1)=UU (((k*t1:ℕ):ℂ)/941):=by simp only[UU,←KQ];congr 1;ring
    have Hn:(UU ((1:ℂ)/941))⁻¹=UU ((-1:ℂ)/941) :=aW (show UU (1/941)≠0 from Ub _) (by
      rw[mul_inv_cancel₀ (show UU (1/941)≠0 from Ub _),←Pd,show (1:ℂ)/941 + -1/941=0 by ring,Db])
    have Nv:UU ((-1:ℂ)/941)^(k*t2)=UU (-(((k*t2:ℕ):ℂ)/941)):=by simp only[UU,←KQ];congr 1;ring
    rw[RG,Hn,Nv,←Pd];congr 1;push_cast;ring
   simp_rw[lD,←J6];have nW:=FR (by norm_num:0<941) ((t1:ℤ)-(t2:ℤ))
   have l6:(∑k∈QS 941,UU ((((t1:ℤ)-(t2:ℤ))*(k:ℤ):ℤ)/(941:ℂ))) =
     if (941:ℤ)∣(t1:ℤ)-(t2:ℤ) then(941:ℂ) else 0:=by simpa using nW
   rw[l6];by_cases he:t1=t2
   · subst he;simp[mul_comm (941:ℂ)]
   · rw[if_neg he,if_neg (λ⟨q,hq⟩=>he (by
      have qU:q=0:=by nlinarith
      rw[qU,mul_zero] at hq;omega)),mul_zero]
  have lC:∀t1∈QS 941,(∑t2∈QS 941,∑k∈QS 941,b t1*UR^(k*t1)*(starRingEnd ℂ (b t2)*(UR⁻¹)^(k*t2))) =
    941*(b t1*starRingEnd ℂ (b t1)):=λt1 gF=>by
   rw[QT rfl λt2 rX=>pS t1 gF t2 rX,Finset.sum_ite_eq,if_pos gF]
  rw[QT rfl lC,←J6]
 let fk:ℕ->ℝ:=λk=>Jg (∑t∈QS 941,b t*UR^(k*t))
 change (∑k∈QS 941,fk k)=_ at AV;change (∑k∈Jd (1:ℕ) 940,fk k)=_
 have Dq:(∑k∈QS 941,fk k)=fk 0+∑k∈Jd (1:ℕ) 940,fk k:=by
  have hs:QS 941=insert 0 (Jd (1:ℕ) 940):=by ext k;simp only[QW,K6,Jy];omega
  rw[hs];exact K5 (by simp)
 have hf0:fk 0=Jg (∑t∈QS 941,b t) :=aT Jg (QT rfl λt _=>by rw[zero_mul,pow_zero,mul_one]);linarith
private lemma Hy {h:ℝ}(c:ℂ){F:UpperHalfPlane->ℂ} (hp:Jq (F∘QV) h) : Jq ((c•F)∘QV) h :=
 λw=>aT (c * ·) (hp w)
private lemma FX {h:ℝ}(hh:0<h){F1 F2:UpperHalfPlane->ℂ} (RG:Jq (F1∘QV) h) (RK:MDiff F1) (CG:QZ F1)
  (Nv:Jq (F2∘QV) h) (Cc:MDiff F2)
  (RN:QZ F2) (n:ℕ) :
  (QU h (F1+F2)).coeff n =(QU h F1).coeff n+(QU h F2).coeff n:=by
 have lK:Jq ((F1+F2)∘QV) h:=λw=>by
  exact aV (· + ·) (RG w) (Nv w)
 have Le:AnalyticAt ℂ (Zv h (F1+F2)) 0 :=JV hh lK (RK.add Cc) (CG.add RN)
 refine D2 (c:=λm=>(QU h F1).coeff m+(QU h F2).coeff m) hh Le (fun τ=>?_) n
 exact((Ke hh RG RK CG τ).add (Ke hh Nv Cc RN τ)).congr_fun λm=>by simp[smul_eq_mul,add_mul]
private lemma PC {h:ℝ}(hh:0<h)(c:ℂ){F:UpperHalfPlane->ℂ} (hp:Jq (F∘QV) h) (hm:MDiff F)
  (hb:QZ F) (n:ℕ) :
  (QU h (c•F)).coeff n =c*(QU h F).coeff n:=by
 have Aq:Jq ((c•F)∘QV) h:=λw=>by
  exact aT (c * ·) (hp w)
 have C9:MDiff (c•F):=mdifferentiable_const.mul hm;have tL:QZ (c•F) :=Fj _ hb
 have Le:=JV hh Aq C9 tL;refine D2 (c:=λm=>c*(QU h F).coeff m) hh Le (fun τ=>?_) n
 exact((Ke hh hp hm hb τ).mul_left c).congr_fun λm=>by
  simp[smul_eq_mul,mul_assoc]
private lemma HW {α:Type*}(s:Finset α)(F:α->UpperHalfPlane->ℂ)
  (h:∀a,MDiff (F a)):MDiff (λz:UpperHalfPlane=>∑a∈s,F a z):=by
 classical
 induction s using KL with
 | empty=>exact e3
 | @insert a s ha ih=>simp_rw[K5 ha];exact(h a).add ih
private lemma Sr {α:Type*}(s:Finset α)(F:α->UpperHalfPlane->ℂ) (h:∀a,QZ (F a)) :
  QZ (λz:UpperHalfPlane=>∑a∈s,F a z):=by
 classical
 induction s using KL with
 | empty=>exact DJ 0
 | @insert a s ha ih=>simp_rw[K5 ha];exact(h a).add ih
private lemma Fe {ι:Type*}(s:Finset ι){h:ℝ}(hh:0<h) (F:ι->UpperHalfPlane->ℂ) (hp:∀i∈s,Jq (F i∘QV) h)
  (hm:∀i∈s,MDiff (F i))
  (hb:∀i∈s,QZ (F i)) (n:ℕ) :
  (QU h (λz=>∑i∈s,F i z)).coeff n =∑i∈s,(QU h (F i)).coeff n:=by
 classical
 induction s using KL with
 | empty =>
   have Le:=JV hh (λ_=>rfl) e3 (DJ 0)
   exact(D2 (c:=λ_=>0) hh Le (λ_=>by simp[hasSum_zero]) n).trans rfl
 | @insert a s has ih =>
   have SS:(λz:UpperHalfPlane=>∑i∈insert a s,F i z) =F a+(λz=>∑i∈s,F i z):=by ext z;simp[K5 has]
   have Aq:Jq ((λz=>∑i∈s,F i z)∘QV) h :=λw=>QT rfl λi hi=>hp i (Kx hi) w
   have C9:MDiff (λz:UpperHalfPlane=>∑i∈s,F i z):=by
    have:∀t:Finset ι,(∀i∈t,MDiff (F i))->MDiff (λz=>∑i∈t,F i z):=by
     intro t;induction t using KL with
     | empty=>intro _;exact e3
     | @insert b t tK iht =>
       intro ht;simp_rw[K5 tK];exact(ht b (Vm _ _)).add (iht λi hi=>ht i (Kx hi))
    exact this s λi hi=>hm i (Kx hi)
   have tL:QZ (λz:UpperHalfPlane=>∑i∈s,F i z):=by
    have:∀t:Finset ι,(∀i∈t,QZ (F i))->QZ (λz=>∑i∈t,F i z):=by
     intro t;induction t using KL with
     | empty=>intro _;exact(DJ 0)
     | @insert b t tK iht =>
       intro ht;simp_rw[K5 tK];exact(ht b (Vm _ _)).add (iht λi hi=>ht i (Kx hi))
    exact this s λi hi=>hb i (Kx hi)
   rw[SS,FX hh (hp a (Vm _ _)) (hm a (Vm _ _)) (hb a (Vm _ _)) Aq C9 tL,ih (λi hi=>hp i (Kx hi))
     (λi hi=>hm i (Kx hi))
     (λi hi=>hb i (Kx hi)),K5 has]
private lemma UW {F:UpperHalfPlane->ℂ} (hp:Jq (F∘QV) 1) (hm:MDiff F) (hb:QZ F) (u:ℕ) :
  let G:=F∣[(2:ℤ)] J8 ((u:ℝ)/941)
  Jq (G∘QV) 1∧MDiff G ∧
  QZ G ∧
  (∀n:ℕ,(QU 1 G).coeff n =(QU 1 F).coeff n*UR^(n*u)) ∧
  (QU 9 G).coeff 9 =(QU 1 F).coeff 1*UR^u:=by
 intro G;have hG:∀z:UpperHalfPlane,G z=F ⟨(z:ℂ)+((u:ℝ)/941:ℝ),by simp[z.im_pos]⟩:=by
  intro z;simp only[G,ZC,J8];have Lv:JR (J8 ((u:ℝ)/941)) z=1:=by simp[JR,J8]
  have gX:(J8 ((u:ℝ)/941)).det.val=1:=by change Matrix.det (J8 ((u:ℝ)/941)).1=1;simp[J8]
  have Ch:(0:ℝ)<(J8 ((u:ℝ)/941)).det.val:=by rw[gX];exact eV
  have M5:J8 ((u:ℝ)/941)•z =(⟨(z:ℂ)+((u:ℝ)/941:ℝ),by simp[z.im_pos]⟩:UpperHalfPlane):=by
   ext;rw[Xv Ch,Lv];simp[G4,J8]
  change (F∣[(2:ℤ)] J8 ((u:ℝ)/941)) z=_
  rw[ZC];dsimp only;rw[M5,Lv,gX];simp only[UpperHalfPlane.σ,if_pos Ch,Yg];norm_num
 have m3:Jq (G∘QV) 1:=by
  intro w;by_cases hw:0<w.im
  · have Nd:0<(w+((1:ℝ):ℂ)).im:=by simp[hw]
    have gU:0<(w+((u:ℝ)/941:ℝ)).im:=by simp[hw]
    have gT:0<(w+((u:ℝ)/941:ℝ)+((1:ℝ):ℂ)).im:=by simp[hw]
    have h1:F ⟨w+((u:ℝ)/941:ℝ)+((1:ℝ):ℂ),gT⟩=F ⟨w+((u:ℝ)/941:ℝ),gU⟩:=by
     have h0:F (QV (w+((u:ℝ)/941:ℝ)+((1:ℝ):ℂ))) =F (QV (w+((u:ℝ)/941:ℝ))):=hp (w+((u:ℝ)/941:ℝ))
     rwa[Jj gT,Jj gU] at h0
    change G (QV (w+((1:ℝ):ℂ)))=G (QV w);rw[Jj Nd,Jj hw,hG,hG]
    exact(aT F (by ext;dsimp;ring)).trans h1
  · have Nd:(w+((1:ℝ):ℂ)).im≤0:=by simp;linarith
    change G (QV (w+((1:ℝ):ℂ)))=G (QV w);rw[Jw Nd,Jw (le_of_not_gt hw)]
 have gP:MDiff G:=hm.slash 2 _;have mG:QZ G:=by
  rw[KT] at hb ⊢;rcases hb with ⟨M,A,bU⟩
  exact⟨M,A,λz hz=>by rw[hG];exact bU _ (by simpa using hz)⟩
 have fT:∀ τ:UpperHalfPlane,aS (λn:ℕ =>
   ((QU 1 F).coeff n*UR^(n*u)) •Jb 1 (τ:ℂ)^n) (G τ):=fun τ=>by
  rw[hG];have h0:=Ke eV hp hm hb ⟨(τ:ℂ)+((u:ℝ)/941:ℝ),by simp[τ.im_pos]⟩;refine h0.congr_fun λn=>?_
  simp only[smul_eq_mul,mul_assoc];congr 1;rw[PQ Q0g,PQ Q0g,WM,D8]
  have hz:UU ((1:ℂ)/941)^(n*u)=UU (((n*u:ℕ):ℂ)/941):=by simp only[UU,←KQ];congr 1;ring
  rw[hz,←Pd];congr 1;push_cast;ring
 have NV:∀n:ℕ,(QU 1 G).coeff n =(QU 1 F).coeff n*UR^(n*u):=λn =>
  D2 eV (JV eV m3 gP mG) fT n
 have lL:Jq (G∘QV) 9:=by simpa using m3.nat_mul 9
 have fS:∀ τ:UpperHalfPlane,aS (λm:ℕ =>
   (if m%9=0 then(QU 1 G).coeff (m/9) else 0) •Jb 9 (τ:ℂ)^m) (G τ):=fun τ=>by
  have h0:=Ke eV m3 gP mG τ
  let fm:ℕ->ℂ:=λm =>
   (if m%9=0 then(QU 1 G).coeff (m/9) else 0) •Jb 9 (τ:ℂ)^m
  have N9:KF (λn:ℕ=>9*n):=λa b h=>by dsimp at h;omega
  refine(N9.hasSum_iff (f:=fm) (λm hm=>by
   by_cases h9:m%9=0
   · exact(hm ⟨m/9,Y6 (Ue h9)⟩).elim
   · simp[fm,h9])).mp (h0.congr_fun λn=>?_)
  dsimp only[fm];simp only[Kt,WN,↓reduceIte,Yq _ (by norm_num:0<9),smul_eq_mul]
  congr 1;rw[PQ (by norm_num),PQ Q0g];congr 1
  push_cast;ring
 have wA:(QU 9 G).coeff 9 =(QU 1 F).coeff 1*UR^u:=by
  rw[D2 (by norm_num:(0:ℝ)<9) (JV (by norm_num) lL gP mG) fS 9];simpa using NV 1
 exact⟨m3,gP,mG,NV,wA⟩
private lemma Fr (χ:aK)(Qm:χ≠1) :
  let QM:ℂ:=∑a∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (a:aI))*UR^a
  (∀u∈Jd (1:ℕ) 940,Jg (χ (u:aI))=1) ∧
  (∑u∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (u:aI))=0) ∧
  (∀n:ℕ,(∑u∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (u:aI))*UR^(n*u)) =χ (n:aI)*QM) ∧
  Jg QM=941∧QM≠0:=by
 intro QM
 have HK:∀u∈Jd (1:ℕ) 940,Jg (χ (u:aI))=1:=λu hu=>by
  have q9:=Jy.mp hu;have CC:(u:aI)≠0:=by rw[Ne,Jn];omega
  have hp:(χ (u:aI))^940=1:=by rw[←map_pow,Ks CC,map_one]
  have:=aT Jg hp
  rw[map_pow,map_one] at this;exact(pow_eq_one_iff_of_nonneg (XF _) (by norm_num)).mp this
 have Rl:(∑u∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (u:aI)))=0:=by
  have NB:∃v:(aI)ˣ,χ v.1≠1:=by
   by_contra tU;apply Qm;ext x
   by_cases hx:(x:aI)=0
   · rw[hx,VO χ not_isUnit_zero,VO (1:aK) not_isUnit_zero]
   · exact(not_not.mp λh=>tU ⟨ZJ x hx,h⟩).trans (Xb (isUnit_iff_ne_zero.mpr hx)).symm
  rcases NB with ⟨v,hv⟩
  have HA:(∑u∈Jd (1:ℕ) 940,χ (u:aI))=∑w:(aI)ˣ,χ w.1 :=Kd (s:=Jd (1:ℕ) 940) (t:=J2)
    (λu hu=>ZJ (u:aI) (by
     rw[Ne,Jn];have:=Jy.mp hu;omega))
    (λ_ _=>by simp)
    (λu1 N5 u2 Ss h=>by
     have:=aT (λx:(aI)ˣ=>x.1.val) h
     simp only[Gq] at this;have h1:=Jy.mp N5;have h2:=Jy.mp Ss
     rwa[Jr (by omega),Jr (by omega)] at this)
    (λw _=>⟨w.1.val,Jy.mpr ⟨JJ (λh =>
      w.ne_zero (by rw[←Je w.1,h];simp)),
      VR w.1.val_lt⟩,V9 (Je w.1)⟩)
    (λ_ _=>rfl)
  have Dr:χ v.1*(∑w:(aI)ˣ,χ w.1)=∑w:(aI)ˣ,χ w.1:=by
   rw[J6]
   exact Kd (s:=J2) (t:=J2) (λw _=>v*w) (λ_ _=>by simp) (λ_ _ _ _ h=>mul_left_cancel h) (λb
     _=>⟨v⁻¹*b,by simp,by simp⟩) (λw _=>by rw[YK,map_mul])
  have hs:(∑w:(aI)ˣ,χ w.1)=0 :=
   (mul_eq_zero.mp (show (χ v.1-1)*_=0 by linear_combination Dr)).resolve_left (sub_ne_zero.mpr hv)
  rw[←map_sum,HA,hs,map_zero]
 have Ng:∀n:ℕ,(∑u∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (u:aI))*UR^(n*u)) =χ (n:aI)*QM:=λn=>by
  by_cases hn:(n:aI)=0
  · rw[hn,VO χ (by simp),zero_mul]
    rcases (Jn n 941).mp hn with ⟨q,rfl⟩
    have:∀u∈Jd (1:ℕ) 940,UR^(941*q*u)=1:=λu _=>by
     rw[mul_assoc,pow_mul,Po.pow_eq_one,one_pow]
    calc ∑u∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (u:aI))*UR^(941*q*u)
        = ∑u∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (u:aI)) :=
          QT rfl λu hu=>by rw[this u hu,mul_one]
      _=0:=Rl
  · let vn:=ZJ (n:aI) hn
    rw[J6]
    refine Kd (λu hu=>((n:aI)*(u:aI)).val) (λu hu=>by
      have q9:=Jy.mp hu;have CC:(n:aI)*(u:aI)≠0 :=aY hn (by rw[Ne,Jn];omega)
      exact Jy.mpr ⟨JJ (λh =>
       CC (by rw[←Je ((n:aI)*(u:aI)),h];simp)),
       VR (Yj _)⟩)
     (λu1 N5 u2 Ss h=>by
      have h1:=Jy.mp N5;have h2:=Jy.mp Ss
      have he:(n:aI)*(u1:aI)=(n:aI)*(u2:aI):=by rw[←Je ((n:aI)*(u1:aI)),←Je ((n:aI)*(u2:aI)),h]
      have:=aT ZS (aW hn he)
      rwa[Jr (by omega),Jr (by omega)] at this)
     (λa ha=>by
      have bL:=Jy.mp ha;let u0:=((↑(vn⁻¹):aI)*(a:aI)).val
      have rO:(↑(vn⁻¹):aI)*(a:aI)≠0 :=aY (Units.ne_zero _) (by rw[Ne,Jn];omega)
      refine⟨u0,Jy.mpr ⟨JJ (λh =>
        rO (by dsimp only[u0] at h;rw[←Je ((↑(vn⁻¹):aI)*(a:aI)),h];simp)),
        VR (Yj _)⟩,?_⟩
      dsimp[u0];rw[Je,←mul_assoc];change ((vn.1*(vn⁻¹).1)*(a:aI)).val=a
      rw[VY,one_mul,Jr (by omega)])
     (λu hu=>by
      have xQ:χ (n:aI)*starRingEnd ℂ (χ (n:aI))=1:=by
       rw[YG]
       have:Jg (χ (n:aI).val)=1 :=HK _ (Jy.mpr ⟨JJ (λh =>
         hn (by rw[←Je (n:aI),h];simp)),
         VR (Yj _)⟩)
       rw[Je] at this;exact_mod_cast this
      have Nu:UR^(((n:aI)*(u:aI)).val)=UR^(n*u):=by
       have:((n:aI)*(u:aI)).val=(n*u)%941:=by rw[←Vp];exact WU (n:=941) (n*u)
       rw[this];conv_rhs=>rw[←VU (n*u) 941]
       rw[pow_add,pow_mul,Po.pow_eq_one,one_pow,one_mul]
      rw[Je,map_mul,map_mul,Nu,←mul_assoc,←mul_assoc,xQ,one_mul])
 have SJ:Jg QM=941:=by
  let b:ℕ->ℂ:=λt => if t=0 then 0 else starRingEnd ℂ (χ (t:aI))
  have hp:=DY b;have Ml:QS 941=insert 0 (Jd (1:ℕ) 940):=by ext t;simp only[QW,K6,Jy];omega
  have Nj:(∑k∈Jd (1:ℕ) 940,Jg (∑t∈QS 941,b t*UR^(k*t))) =940*Jg QM:=by
   have:∀k∈Jd (1:ℕ) 940,Jg (∑t∈QS 941,b t*UR^(k*t)) =Jg QM:=λk hk=>by
    rw[Ml,K5 (by simp)];simp only[b,↓reduceIte,zero_mul,zero_add]
    have Dg:(∑x∈Jd (1:ℕ) 940,(if x=0 then 0 else starRingEnd ℂ (χ (x:aI))) *
      UR^(k*x))=χ (k:aI)*QM:=by
     rw[←Ng k];refine QT rfl λx hx=>by
      rw[if_neg (by have:=Jy.mp hx;omega)]
    rw[Dg,map_mul,HK k hk,one_mul]
   rw[QT rfl this,JC,Ug];norm_num
  have TW:(∑t∈QS 941,Jg (b t))=940:=by
   rw[Ml,K5 (by simp)];simp only[b,↓reduceIte,map_zero,zero_add]
   have:∀t∈Jd (1:ℕ) 940,Jg (if t=0 then 0 else starRingEnd ℂ (χ (t:aI)))=1:=λt ht=>by
    rw[if_neg (by have:=Jy.mp ht;omega),Ua,HK t ht]
   rw[QT rfl this,JC,Ug];norm_num
  have Am:(∑t∈QS 941,b t)=0:=by
   rw[Ml,K5 (by simp)];simp only[b,↓reduceIte,zero_add]
   rw[←Rl];exact QT rfl λt ht =>
    if_neg (by have:=Jy.mp ht;omega)
  rw[Nj,TW,Am,map_zero] at hp;linarith
 exact⟨HK,Rl,Ng,SJ,λh0=>by rw[h0,map_zero] at SJ;norm_num at SJ⟩
private lemma DQ (χ:aK) (h1:χ=1->(PE:ℂ)=1+(1/941:ℂ)*UR^732)
  (h2:χ≠1->(∑a∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (a:aI))*UR^a)*(PE:ℂ) =∑v∈(Jd (1:ℕ) 940).erase 732,
    starRingEnd ℂ (χ ((v:aI)*(1-9*(v:aI))))*UR^v) :
  False:=by
 let QD:ℂ:=Jl (2*(QX:ℂ)*J7/940);let QE:ℂ:=Jl (2*(QX:ℂ)*J7/884540)
 have hζ0:aQ QD 940:=YT 940 (by norm_num);have hζ1:aQ QE 884540:=YT 884540 (by norm_num)
 let L:aM ℚ ℂ:=Kc ℚ {QD};let M:aM ℚ ℂ:=Kc ℚ {QE}
 let E:aM L ℂ:=Kc L {UR};have hζ0_pow:QE^941=QD:=by simp only[QE,QD,←KQ];congr 1;ring
 have hζp_pow:QE^940=UR:=by simp only[QE,UR,←KQ];congr 1;ring
 have hζ1_eq:QD*UR⁻¹=QE:=by simp only[QD,UR,QE,←Complex.exp_neg,←Vc];congr 1;ring
 have gV:∀(n:ℕ) (hn:0<n) (ζ:ℂ),aQ ζ n->Zq ℚ (Kc ℚ ({ζ}:Set ℂ))=Xn n:=by
  intro n hn ζ hζ;have sJ:e8 ℚ ζ:=IsIntegral.tower_top (R:=ℤ) (hζ.isIntegral hn)
  let pb:=Kc.powerBasis sJ;have wD:Jz ζ (Jv n ℚ)=0:=by simpa[Xx,Yp,V2] using hζ.isRoot_cyclotomic hn
  have z6:minpoly ℚ ζ=Jv n ℚ :=(minpoly.eq_of_irreducible_of_monic (Jv.irreducible_rat hn)
    wD (Jv.monic n ℚ)).symm
  rw[pb.finrank,Kc.powerBasis_dim,z6,KS]
 have hLM:L≤M:=Vg.mpr (by
  rintro _ rfl;rw[←hζ0_pow]
  exact M.pow_mem (JG ℚ {QE} rfl) 941)
 have n0:∀x:ℂ,x∈E↔x∈M:=λx=>by
  constructor
  · intro hx
    let M':aM L ℂ :={M.toSubfield with
      algebraMap_mem':=λy=>hLM y.2}
    have L6:E≤M':=Vg.mpr (by
     rintro _ rfl;change UR∈M;rw[←hζp_pow]
     exact M.pow_mem (JG ℚ {QE} rfl) 940)
    exact L6 hx
  · intro hx
    let E':aM ℚ ℂ :={E.toSubfield with
      algebraMap_mem':=λq=>SubfieldClass.ratCast_mem E.toSubfield q}
    have L6:M≤E':=Vg.mpr (by
     rintro _ rfl;change QE∈E;rw[←hζ1_eq]
     exact E.mul_mem (E.algebraMap_mem ⟨QD,JG ℚ {QD} rfl⟩) (E.inv_mem (JG L {UR} rfl)))
    exact L6 hx
 have d8:Zq ℚ L=Xn 940:=gV 940 (by norm_num) QD hζ0
 have d7:Zq ℚ M=Xn 884540:=gV 884540 (by norm_num) QE hζ1
 have jC:e8 L UR :=(Po.isIntegral (by norm_num)).tower_top;let pbE:PowerBasis L E:=Kc.powerBasis jC
 have d9:Zq L E=940:=by
  have sW:Zq ℚ E=Zq ℚ M :=LinearEquiv.finrank_eq {
     toFun:=λx=>⟨x.1,(n0 x.1).mp x.2⟩
     invFun:=λx=>⟨x.1,(n0 x.1).mpr x.2⟩
     left_inv:=λ_=>rfl
     right_inv:=λ_=>rfl
     map_add':=λ_ _=>rfl
     map_smul':=λ_ _=>rfl}
  have Dr:=Module.finrank_mul_finrank ℚ L E;have MQ:Xn 884540=Xn 940*940:=by
   rw[show (884540:ℕ)=940*941 by norm_num,Nat.totient_mul (by norm_num),Zd Py]
  have kW:0<Xn 940:=Nat.totient_pos.mpr (by norm_num);rw[sW,d7,d8,MQ] at Dr;exact Xl kW Dr
 have lY:minpoly L pbE.gen=Jv 941 L:=by
  have MS:(pbE.gen:ℂ)=UR:=by simp[pbE,Kc.powerBasis_gen]
  have DB:minpoly L pbE.gen∣Jv 941 L:=by
   refine minpoly.dvd L pbE.gen ?_
   apply KJ
   have h1:=Yy E.val pbE.gen (Jv 941 L);change E.val (Jz pbE.gen (Jv 941 L))=0
   rw[←h1,show E.val pbE.gen=UR from MS,←V2 941 (e4 ℚ L),Yi]
   simpa[Xx,Yp,V2] using Po.isRoot_cyclotomic (by norm_num)
  have Ee:(minpoly L pbE.gen).natDegree=940:=by
   have h1:pbE.dim=(minpoly L UR).natDegree :=Kc.powerBasis_dim jC
   have h2:pbE.gen=⟨UR,JG L {UR} rfl⟩ :=KJ (by simp[pbE,Kc.powerBasis_gen])
   have h3:minpoly L pbE.gen=minpoly L UR:=by
    have:=Uq E.val Yx pbE.gen
    simpa[MS] using this.symm
   rw[h3,←h1,←pbE.finrank,d9]
  rcases DB with ⟨q,hq⟩
  have qU:q≠0:=λh=>by
   simp[h] at hq;exact(Jv.monic 941 L).ne_zero hq
  have gJ:q.natDegree=0:=by
   have:=aT Polynomial.natDegree hq
   rw[X0 (minpoly.monic pbE.isIntegral_gen).ne_zero qU,Ee,KS,Zd Py] at this;omega
  rw[KH gJ] at hq;have m8:=aT WV hq
  rw[Polynomial.leadingCoeff_mul,(Jv.monic 941 L).leadingCoeff,
   (minpoly.monic pbE.isIntegral_gen).leadingCoeff,one_mul,Polynomial.leadingCoeff_C] at m8
  rw[←m8,map_one,mul_one] at hq;exact hq.symm
 have Tu:∀k∈Jd (1:ℕ) 940,∃ τ:E →ₐ[L] ℂ,τ ⟨UR,JG L {UR} rfl⟩=UR^k:=by
  intro k hk;have hk':=Jy.mp hk;have D6:KB k 941 :=(Py.coprime_iff_not_dvd.mpr λh=>by omega).symm
  have DV:Jz (UR^k) (minpoly L pbE.gen)=0:=by
   rw[lY,←V2 941 (e4 ℚ L),Yi]
   simpa[Xx,Yp,V2] using (Po.pow_of_coprime k D6).isRoot_cyclotomic (by norm_num)
  refine⟨pbE.lift (UR^k) DV,?_⟩
  have hg:pbE.gen=⟨UR,JG L {UR} rfl⟩ :=KJ (by simp[pbE,Kc.powerBasis_gen])
  rw[←hg];exact pbE.lift_gen (UR^k) DV
 have Es:∀x:Q0d,(x:ℂ)∈E:=λx=>by
  let E':aM ℚ ℂ :={E.toSubfield with algebraMap_mem':=λq=>SubfieldClass.ratCast_mem E.toSubfield q}
  have L6:Q0d≤E' :=Vg.mpr (by
    rintro _ rfl;exact JG L {UR} rfl)
  exact L6 x.2
 have A4:∀(τ:E →ₐ[L] ℂ) (x:ℂ) (hx:x∈L),τ ⟨x,E.algebraMap_mem ⟨x,hx⟩⟩=x :=
  fun τ x hx=>τ.commutes ⟨x,hx⟩
 let FB:ℕ->E →ₐ[L] ℂ:=λk =>
  if hk:k∈Jd (1:ℕ) 940 then Un (Tu k hk) else E.val
 have Ri:∀k∈Jd (1:ℕ) 940,FB k ⟨UR,JG L {UR} rfl⟩=UR^k:=by
  intro k hk;simp only[FB,dif_pos hk];exact Gm (Tu k hk)
 have Si:(∑k∈Jd (1:ℕ) 940,Jg (FB k ⟨(PE:ℂ),Es PE⟩))=940:=by
  rcases FO with ⟨Ee,_,dP,yT⟩
  have D4:∀k∈Jd (1:ℕ) 940,Jg (FB k ⟨(PE:ℂ),Es PE⟩) =(1/941:ℝ)*Jg
     (∑t∈QS 941,(PF.coeff t:ℂ)*UR^(k*t)):=λk hk=>by
   let zE:E:=⟨UR,JG L {UR} rfl⟩;let gE:E:=⟨(Ps:ℂ),Es Ps⟩
   let qE:E:=⟨((Jz Pn PF : Q0d):ℂ),Es _⟩;have tY:(⟨(PE:ℂ),Es PE⟩:E) = -(gE/941)*zE^366*qE:=by
    apply KJ;dsimp only[gE,zE,qE];unfold PE;push_cast;rfl
   have sO:Jg (FB k gE)=941:=by
    have MY:(FB k gE)^2=941:=by
     rw[←map_pow];have h1:(Ps:ℂ)^2=(941:ℂ) :=aT (Zx:Q0d->ℂ) Me
     have hq:((e4 ℚ E (941:ℚ):E):ℂ)=((941:ℚ):ℂ) :=map_ratCast E.val (941:ℚ)
     have xG:((941:ℚ):ℂ)=(941:ℂ):=by norm_num
     have p7:gE*gE-e4 ℚ E (941:ℚ)=0:=by
      have m9:∀x:E,((x*x:E):ℂ)=(x:ℂ)^2:=λx=>by rw[sq];rfl
      have hgc:∀(x:ℂ) (hx:x∈E),((⟨x,hx⟩:E):ℂ)=x:=λ_ _=>rfl
      apply KJ;rw[Subalgebra.coe_sub,ZeroMemClass.coe_zero,sub_eq_zero]
      rw[m9 gE,hgc,h1,hq,xG]
     have AM:=aT (FB k) p7
     have uW:FB k (e4 ℚ E (941:ℚ))=(941:ℂ) :=(map_ratCast (FB k) (941:ℚ)).trans xG
     rw[map_sub,map_zero,uW] at AM;rw[pow_two];exact sub_eq_zero.mp AM
    have hn:=aT Jg MY;rw[map_pow] at hn
    have NP:Jg (941:ℂ)=941^2:=by rw[show (941:ℂ)=((941:ℝ):ℂ) by norm_num,XE];ring
    rw[NP] at hn;exact(sq_eq_sq₀ (XF _) (by norm_num)).mp hn
   have TQ:Jg (FB k zE)=1:=by
    rw[Ri k hk,map_pow,Ga,UR,show 2*(QX:ℂ)*J7/941 =(((2*QX/941:ℝ):ℂ)*J7) by push_cast;ring,
     VD];norm_num
   have hqE:qE=∑t∈QS 941,(PF.coeff t:E)*zE^t:=by
    apply KJ
    have h1:(qE:ℂ)=Jz UR PF:=by dsimp[qE];simp only[PF,map_sum,map_mul,YN,Ya];push_cast;rfl
    rw[h1,Polynomial.aeval_eq_sum_range' Ee];push_cast;refine QT rfl λt _=>by simp[zsmul_eq_mul,zE]
   have pK:FB k qE =∑t∈QS 941,(PF.coeff t:ℂ)*UR^(k*t):=by
    rw[hqE,map_sum];refine QT rfl λt _=>by
     rw[map_mul,map_intCast,map_pow,Ri k hk,←pow_mul]
   rw[tY];have uW:FB k (941:E)=(941:ℂ):=by simpa using map_natCast (FB k) 941
   have htm:FB k (-(gE/941)*zE^366*qE) = -(FB k gE/941)*(FB k zE)^366*FB k qE:=by
    simp only[map_mul,map_neg,map_div₀,map_pow,uW]
   rw[htm,Wg,Wg,Complex.normSq_neg,Complex.normSq_div,map_pow,sO,TQ,pK,show Jg (941:ℂ)=941^2 by
     rw[show (941:ℂ)=((941:ℝ):ℂ) by norm_num,XE];ring];norm_num
  rw[QT rfl D4,←J6,DY];have kZ:(∑t∈QS 941,Jg (PF.coeff t:ℂ))=940:=by
   have:∀t:ℕ,Jg (PF.coeff t:ℂ)=((PF.coeff t^2:ℤ):ℝ) :=
    λt=>by rw[Complex.normSq_intCast];push_cast;ring
   simp_rw[this,←WR,yT];norm_num
  have x8:(∑t∈QS 941,(PF.coeff t:ℂ))=0:=by rw[←WR,dP,Zl]
  rw[kZ,x8,map_zero];norm_num
 by_cases Qm:χ=1
 · have Dg:=h1 Qm
   let zE:E:=⟨UR,JG L {UR} rfl⟩
   have tY:(⟨(PE:ℂ),Es PE⟩:E)=1+(1/941:E)*zE^732 :=KJ (by push_cast;exact Dg)
   let b:ℕ->ℂ:=λt => if t=0 then 1 else if t=732 then(1/941:ℂ) else 0
   have qB:∀k∈Jd (1:ℕ) 940,FB k ⟨(PE:ℂ),Es PE⟩ =∑t∈QS 941,b t*UR^(k*t):=λk hk=>by
    have uW:FB k (941:E)=(941:ℂ):=by simpa using map_natCast (FB k) 941
    rw[tY];simp only[map_add,map_one,map_mul,map_div₀,map_pow,uW];rw[Ri k hk,←pow_mul]
    have:(∑t∈QS 941,b t*UR^(k*t)) =∑t∈({0,732}:Finset ℕ),b t*UR^(k*t) :=
     (Zb (λt ht=>by simp at ht;rcases ht with rfl | rfl<;>norm_num) (λt _ EI=>by
       have h0:t≠0:=λh=>EI (K6.mpr (Or.inl h))
       have h7:t≠732:=λh=>EI (K6.mpr (Or.inr (Kp.mpr h)))
       simp[b,h0,h7])).symm
    rw[this,XC (by norm_num)];simp[b]
   have hp:=DY b;have Aq:(∑k∈Jd (1:ℕ) 940,Jg (∑t∈QS 941,b t*UR^(k*t)))=940:=by
    rw[←Si];exact QT rfl λk hk=>by rw[qB k hk]
   rw[Aq] at hp;have CG:(∑t∈QS 941,Jg (b t))=1+1/941^2:=by
    rw[←Zb (s₁:=({0,732}:Finset ℕ)) (λt ht=>by simp at ht;rcases ht with rfl | rfl<;>norm_num)
     (λt _ EI=>by
      have h0:t≠0:=λh=>EI (K6.mpr (Or.inl h))
      have h7:t≠732:=λh=>EI (K6.mpr (Or.inr (Kp.mpr h)))
      simp[b,h0,h7]),
     XC (by norm_num)]
    simp[b];norm_num
   have RN:(∑t∈QS 941,b t)=1+(1/941:ℂ):=by
    rw[←Zb (s₁:=({0,732}:Finset ℕ)) (λt ht=>by simp at ht;rcases ht with rfl | rfl<;>norm_num)
     (λt _ EI=>by
      have h0:t≠0:=λh=>EI (K6.mpr (Or.inl h))
      have h7:t≠732:=λh=>EI (K6.mpr (Or.inr (Kp.mpr h)))
      simp[b,h0,h7]),
     XC (by norm_num)]
    simp[b]
   rw[CG,RN,show (1:ℂ)+1/941=((942/941:ℝ):ℂ) by push_cast;norm_num,XE] at hp;norm_num at hp
 · rcases Fr χ Qm with ⟨HK,_,Ng,SJ,_⟩
   have Eh:∀x:aI,starRingEnd ℂ (χ x)∈L:=λx=>by
    by_cases hx:x=0
    · subst hx;rw[VO χ (by simp),map_zero];exact L.zero_mem
    · have hp:(starRingEnd ℂ (χ x))^940=1:=by
       rw[←map_pow,←map_pow,Ks hx,map_one,map_one]
      rcases hζ0.eq_pow_of_pow_eq_one hp with ⟨j,_,hj⟩
      rw[←hj];exact L.pow_mem (JG ℚ {QD} rfl) j
   let zE:E:=⟨UR,JG L {UR} rfl⟩;let cL:aI->E:=λx=>⟨starRingEnd ℂ (χ x),E.algebraMap_mem ⟨_,Eh x⟩⟩
   let τE:E:=∑a∈Jd (1:ℕ) 940,cL (a:aI)*zE^a;let S:Finset ℕ:=(Jd (1:ℕ) 940).erase 732
   let rhsE:E:=∑v∈S,cL ((v:aI)*(1-9*(v:aI)))*zE^v
   have sX:τE*⟨(PE:ℂ),Es PE⟩=rhsE :=KJ (by simpa[τE,rhsE,cL,zE,S] using h2 Qm)
   have Nj:(∑k∈Jd (1:ℕ) 940,Jg (FB k (τE*⟨(PE:ℂ),Es PE⟩)))=941*940:=by
    have:∀k∈Jd (1:ℕ) 940,Jg (FB k (τE*⟨(PE:ℂ),Es PE⟩)) =941*Jg (FB k ⟨(PE:ℂ),Es PE⟩):=λk hk=>by
     rw[map_mul,Wg];congr 1
     have hτk:FB k τE=χ (k:aI)*∑a∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (a:aI))*UR^a:=by
      rw[←Ng k];simp only[τE,map_sum,map_mul,map_pow]
      refine QT rfl λa _=>by
       rw[show FB k (cL (a:aI))=starRingEnd ℂ (χ (a:aI)) from
        A4 (FB k) _ (Eh (a:aI)),Ri k hk,←pow_mul]
     rw[hτk,map_mul,HK k hk,one_mul,SJ]
    rw[QT rfl this,←J6,Si]
   let b:ℕ->ℂ:=λv =>
    if v∈S then starRingEnd ℂ (χ ((v:aI)*(1-9*(v:aI)))) else 0
   have xA:∀k∈Jd (1:ℕ) 940,FB k rhsE=∑v∈QS 941,b v*UR^(k*v):=λk hk=>by
    simp only[rhsE,map_sum,map_mul,map_pow]
    have Dd:S⊆QS 941:=λv hv=>by
     have:=Jy.mp (Jf.mp hv).2;exact QW.mpr (by omega)
    rw[←Zb Dd (λv _ hv=>by simp[b,hv])]
    refine QT rfl λv hv=>by
     rw[show FB k (cL _)=_ from A4 (FB k) _ (Eh _),Ri k hk,←pow_mul];simp[b,hv]
   have TA:∀v∈QS 941,Jg (b v) ≤ if v∈S then 1 else 0:=λv _=>by
    dsimp[b];split_ifs with hv
    · rw[Ua]
      set w:aI:=(v:aI)*(1-9*(v:aI));by_cases hw:w=0
      · rw[VO χ (by simp[hw]),map_zero];norm_num
      · have:=HK w.val (Jy.mpr ⟨JJ (λh =>
         hw (by rw[←Je w,h];simp)),VR w.val_lt⟩)
        rw[Je] at this;linarith
    · simp
   have w8:S.card=939:=by dsimp[S];rw[Ka (by simp),Ug]
   have rY:(∑v∈QS 941,Jg (b v))≤939:=by
    refine eE (Yt TA) ?_
    have Dd:S⊆QS 941:=λv hv=>by
     have:=Jy.mp (Jf.mp hv).2;exact QW.mpr (by omega)
    rw[←Zb Dd (λv _ hv=>by simp[hv])]
    have:∀v∈S,(if v∈S then(1:ℝ) else 0)=1:=λv hv=>if_pos hv
    rw[QT rfl this,JC,w8];norm_num
   have hp:=DY b;have Aq:(∑k∈Jd (1:ℕ) 940,Jg (∑v∈QS 941,b v*UR^(k*v)))=941*940:=by
    rw[←Nj];exact QT rfl λk hk=>by rw[sX,xA k hk]
   rw[Aq] at hp;nlinarith [XF (∑v∈QS 941,b v)]
private def DS (χ:aK) (h:UpperHalfPlane->ℂ) (z:UpperHalfPlane):ℂ :=@ite ℂ (χ=1) (Xg (χ=1))
  (h z-(941:ℂ)⁻¹*∑u∈QS 941,(h∣[(2:ℤ)] J8 ((u:ℝ)/941)) z)
  ((∑a∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (a:aI))*UR^a)⁻¹ *∑u∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (u:aI)) *
    (h∣[(2:ℤ)] J8 ((u:ℝ)/941)) z)
private lemma FF {χ:aK}(Qm:χ=1) (h:UpperHalfPlane->ℂ) (z:UpperHalfPlane) :
  DS χ h z=h z-(941:ℂ)⁻¹*∑u∈QS 941,(h∣[(2:ℤ)] J8 ((u:ℝ)/941)) z :=
 @if_pos (χ=1) (Xg (χ=1)) Qm ℂ _ _
private lemma FN {χ:aK}(Qm:χ≠1) (h:UpperHalfPlane->ℂ) (z:UpperHalfPlane) : DS χ h z =
   (∑a∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (a:aI))*UR^a)⁻¹ *∑u∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (u:aI)) *
     (h∣[(2:ℤ)] J8 ((u:ℝ)/941)) z :=
 @if_neg (χ=1) (Xg (χ=1)) Qm ℂ _ _
private lemma NQ (χ:aK) (g1:UpperHalfPlane->ℂ) (DI:∀ γ:Ji (e6) ℤ,(8469:ℤ)∣γ.1 1 0->
   g1∣[(2:ℤ)] γ=((χ (γ.1 1 1:aI))⁻¹^2)•g1)
  (Ft:Jq (g1∘QV) 1)
  (PJ:MDiff g1)
  (Hg:∀ δ:Ji (e6) ℤ,QZ (g1∣[(2:ℤ)] δ))
  (Sj:DS χ g1=(fE:UpperHalfPlane->ℂ))
  (Mt:(QU 1 g1).coeff 1=1):False:=by
 let T:ℕ->Vt (e6) ℝ:=λu =>
  J8 ((u:ℝ)/941)
 let QM:ℂ:=∑a∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (a:aI))*UR^a
 let Q4:(UpperHalfPlane->ℂ)->(UpperHalfPlane->ℂ):=DS χ;have FD:QZ g1:=by simpa using Hg 1
 change Q4 g1=(fE:UpperHalfPlane->ℂ) at Sj;let α:=K9 7969329 941
 have Fy:∀u∈QS 941,
   let Gu:=(g1∣[(2:ℤ)] T u)∣[(2:ℤ)] α
   Jq (Gu∘QV) 9∧MDiff Gu ∧
   QZ Gu ∧
   (QU 9 Gu).coeff 9 =if u=209 then 0 else
     let v:=((u:aI)*(1+9*(u:aI))⁻¹).val
     (χ (1-9*(v:aI)))⁻¹^2*UR^v:=by
  intro u hu Gu;have q9:=QW.mp hu;by_cases LZ:u=209
  · subst LZ
    let QC:Ji (e6) ℤ :=⟨KU ![![2,209],![9,941]],by simp[Kf]⟩;let H:=g1∣[(2:ℤ)] QC
    have N3:∀z:UpperHalfPlane,Gu z =(941:ℂ)^2*H ⟨(941^2:ℝ)*(z:ℂ),by
       have:((941^2:ℝ)*(z:ℂ)).im=941^2*z.im:=by exact Z5 (941^2:ℝ) (z:ℂ)
       rw[this];positivity⟩:=λz=>by
     let Dmat:Vt (e6) ℝ :=GS (KU ![![(941:ℝ),0],![0,(941:ℝ)⁻¹]]) (by simp[Kf])
     have fU:T 209*JI ℝ α =JI ℝ QC*Dmat:=by
      apply V9;ext i j
      simp only[YK,Ky,Z6,T,DN,Fh]
      fin_cases i<;>fin_cases j <;>
       simp[α,K9,QC,Dmat]<;>norm_num
     have h1:Gu=H∣[(2:ℤ)] Dmat:=by
      change (g1∣[(2:ℤ)] T 209)∣[(2:ℤ)] JI ℝ α =(g1∣[(2:ℤ)] JI ℝ QC)∣[(2:ℤ)] Dmat;rw[←K3,fU,K3]
     rw[h1];simp only[ZC];have Lv:JR Dmat z=(941:ℂ)⁻¹:=by simp[JR,Dmat]
     have gX:Dmat.det.val=1:=by simp[Dmat,Kf]
     have M5:Dmat•z=(⟨(941^2:ℝ)*(z:ℂ),by
       have:((941^2:ℝ)*(z:ℂ)).im=941^2*z.im :=Z5 (941^2:ℝ) (z:ℂ)
       rw[this];positivity⟩:UpperHalfPlane):=by
      have Ch:0<Dmat.det.val:=by rw[gX];norm_num
      ext;rw[Xv Ch,Lv];simp[G4,Dmat];ring
     have Ch:0<Dmat.det.val:=by rw[gX];norm_num
     rw[M5,Lv,gX];simp only[UpperHalfPlane.σ,if_pos Ch,Yg];norm_num;ring
    have Et:Jq (H∘QV) 8469:=by
     let QL:Ji (e6) ℤ :=⟨KU ![![1,8469],![0,1]],by simp[Kf]⟩;have dV:QC*QL*QC⁻¹∈VM 8469:=by
      have Hn:(QC⁻¹).1=KU ![![941,-209],![-9,2]]:=by
       have hm:QC.1*KU ![![941,-209],![-9,2]]=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[Ky,QC]
       exact Hw QC _ hm
      refine Dj _ ?_ ?_ ?_
      · change (8469:ℤ)∣1-(QC.1*QL.1*(QC⁻¹).1) 0 0
        rw[Hn];simp[Ky,QC,QL]
      · change (8469:ℤ)∣1-(QC.1*QL.1*(QC⁻¹).1) 1 1
        rw[Hn];simp[Ky,QC,QL]
      · change (8469:ℤ)∣(QC.1*QL.1*(QC⁻¹).1) 1 0
        rw[Hn];simp[Ky,QC,QL]
     have bX:H∣[(2:ℤ)] QL=H:=by
      have zP:g1∣[(2:ℤ)] (QC*QL*QC⁻¹)=g1:=by
       rcases (Y2 8469 _).mp dV with ⟨_,hd8,hc8⟩
       have h1:=DI _ ((J1 _ 8469).mp hc8);have SW:((QC*QL*QC⁻¹).1 1 1:aI)=1:=by
        rcases (J1 (1-(QC*QL*QC⁻¹).1 1 1) 8469).mp (by push_cast;rw[hd8,sub_self]) with ⟨q,hq⟩
        exact(FJ 1 _ ⟨9*q,by omega⟩).symm
       rw[SW] at h1;simpa using h1
      have:=aT (· ∣[(2:ℤ)] QC) zP
      simpa[H,←K3] using this
     intro w;by_cases hw:0<w.im
     · have Nd:0<(w+((8469:ℝ):ℂ)).im:=by simp[hw]
       change H (QV (w+((8469:ℝ):ℂ)))=H (QV w);rw[Jj hw,Jj Nd];have hz:=congrFun bX ⟨w,hw⟩
       have M5:QL•(⟨w,hw⟩:UpperHalfPlane)=⟨w+((8469:ℝ):ℂ),Nd⟩:=by ext;rw[K7];simp[QL]
       have Lv:JR QL (⟨w,hw⟩:UpperHalfPlane)=1:=by rw[MC];simp[QL]
       rw[JB,M5,Lv] at hz;simpa using hz
     · have Nd:¬ 0<(w+((8469:ℝ):ℂ)).im:=by simpa using hw
       change H (QV (w+((8469:ℝ):ℂ)))=H (QV w);rw[Jw (le_of_not_gt Nd),Jw (le_of_not_gt hw)]
    have bY:MDiff H:=PJ.slash 2 _;have Eu:QZ H:=Hg QC
    have pQ:Jq (Gu∘QV) 9:=by
     intro w;by_cases hw:0<w.im
     · have Nd:0<(w+((9:ℝ):ℂ)).im:=by simp[hw]
       change Gu (QV (w+((9:ℝ):ℂ)))=Gu (QV w);rw[Jj hw,Jj Nd,N3,N3];refine aT ((941:ℂ)^2 * ·) ?_
       have Dr:Jq (H∘QV) ((941:ℕ)*(8469:ℝ)) :=Et.nat_mul 941;have h2:=Dr (((941^2:ℝ):ℂ)*w)
       have gU:0<(((941^2:ℝ):ℂ)*w).im:=by rw[Z5];exact eM (by norm_num) hw
       have gT:0<(((941^2:ℝ):ℂ)*w+((941:ℕ):ℂ)*((8469:ℝ):ℂ)).im:=by
        rw[YY,show ((941:ℕ):ℂ)*((8469:ℝ):ℂ)=((941*8469:ℝ):ℂ) by
         push_cast;ring,Kz,add_zero];exact gU
       have nG:H (QV (((941^2:ℝ):ℂ)*w +((941:ℕ):ℂ)*((8469:ℝ):ℂ))) =H (QV (((941^2:ℝ):ℂ)*w)):=h2
       rw[Jj gU,Jj gT] at nG
       have Dg:(⟨(941^2:ℝ)*(w+((9:ℝ):ℂ)),by
         rw[Z5 (941^2:ℝ)];exact eM (by norm_num) Nd⟩:UpperHalfPlane) =
         ⟨((941^2:ℝ):ℂ)*w+((941:ℕ):ℂ)*((8469:ℝ):ℂ),gT⟩:=by
        ext;push_cast;ring
       exact(aT H Dg).trans nG
     · have Nd:¬ 0<(w+((9:ℝ):ℂ)).im:=by simpa using hw
       change Gu (QV (w+((9:ℝ):ℂ)))=Gu (QV w);rw[Jw (le_of_not_gt Nd),Jw (le_of_not_gt hw)]
    have fG:MDiff Gu:=(PJ.slash 2 _).slash 2 _;have bE:QZ Gu:=by
     rw[KT] at Eu ⊢;rcases Eu with ⟨M0,A0,bU⟩
     refine⟨941^2 * |M0|,max A0 1,λz hz=>?_⟩
     rw[N3,norm_mul,show ‖(941:ℂ)^2‖=(941:ℝ)^2 by norm_num]
     refine eR (eE (bU _ ?_) (le_abs_self M0)) (by positivity)
     change A0≤((941^2:ℝ)*(z:ℂ)).im;rw[Z5];have h1:A0≤z.im:=eE (le_max_left _ _) hz
     have h2:0<z.im:=z.im_pos;exact eE h1 (le_mul_of_one_le_left h2.le (by norm_num))
    have yD:∀ τ:UpperHalfPlane,aS (λm:ℕ =>
      (if m%941=0 then(941:ℂ)^2*(QU 8469 H).coeff (m/941)
      else 0)•Jb 9 (τ:ℂ)^m) (Gu τ):=fun τ=>by
     rw[N3]
     have h0:=(Ke (by norm_num:(0:ℝ)<8469) Et bY Eu
      ⟨(941^2:ℝ)*(τ:ℂ),by rw[Z5];exact eM (by norm_num) τ.im_pos⟩).mul_left ((941:ℂ)^2)
     let fm:ℕ->ℂ:=λm =>
      (if m%941=0 then(941:ℂ)^2*(QU 8469 H).coeff (m/941) else 0) •Jb 9 (τ:ℂ)^m
     have N9:KF (λn:ℕ=>941*n):=λa b h=>by dsimp at h;omega
     refine(N9.hasSum_iff (f:=fm) (λm hm=>by
      by_cases hd:m%941=0
      · exact(hm ⟨m/941,Y6 (Ue hd)⟩).elim
      · simp[fm,hd])).mp (h0.congr_fun λn=>?_)
     dsimp only[fm];simp only[Kt,WN,↓reduceIte,Yq _ (by norm_num:0<941),smul_eq_mul,mul_assoc]
     congr 2;rw[PQ (by norm_num),PQ (by norm_num),WM];congr 1;push_cast;ring
    refine⟨pQ,fG,bE,?_⟩
    rw[if_pos rfl,D2 (by norm_num:(0:ℝ)<9) (JV (by norm_num) pQ fG bE) yD 9];norm_num
  · have g2:(1+9*(u:aI))≠0:=by
     intro h0
     have:(9:aI)*(u:aI)=(9:aI)*(209:aI):=by
      have T6:(1:aI)+9*209=0:=by exact_mod_cast (Jn 1882 941).mpr ⟨2,by norm_num⟩
      linear_combination h0-T6
     have h9:(9:aI)≠0:=PU 9 (by norm_num);exact LZ (Fo q9 (by norm_num) (aW h9 this))
    let v:ℕ:=((u:aI)*(1+9*(u:aI))⁻¹).val;have hvd:(941:ℤ)∣(u:ℤ)-(1+9*(u:ℤ))*(v:ℤ):=by
     refine(J1 _ 941).mp ?_;push_cast
     dsimp only[v];rw[Je,mul_comm (1+9*(u:aI)),mul_assoc,inv_mul_cancel₀ g2,mul_one,sub_self]
    let b:ℤ:=((u:ℤ)-(1+9*(u:ℤ))*(v:ℤ))/941;have hb:941*b=(u:ℤ)-(1+9*(u:ℤ))*(v:ℤ):=by dsimp[b];omega
    let QB:Ji (e6) ℤ :=⟨KU ![![1+9*(u:ℤ),b],![8469,1-9*(v:ℤ)]],by
      simp only[Kf]
      have:941*((1+9*(u:ℤ))*(1-9*(v:ℤ))-b*8469)=941:=by linear_combination -8469*hb
      omega⟩
    have fU:T u*JI ℝ α =JI ℝ QB*T v:=by
     have hbR:(941:ℝ)*b=u-(1+9*u)*v:=by exact_mod_cast hb
     apply V9;ext i j
     simp only[YK,Ky,Z6,T,DN,Fh]
     fin_cases i<;>fin_cases j <;>
      simp[α,K9,QB]<;>linarith
    have N3:Gu=(χ (1-9*(v:aI)))⁻¹^2•(g1∣[(2:ℤ)] T v):=by
     change (g1∣[(2:ℤ)] T u)∣[(2:ℤ)] JI ℝ α=_;rw[←K3,fU,K3];have Qc:=DI QB (eX _)
     have Tw:((QB.1 1 1:ℤ):aI)=1-9*(v:aI):=by change ((1-9*(v:ℤ):ℤ):aI)=_;push_cast;rfl
     rw[Tw] at Qc
     ext z;rw[show ((g1∣[(2:ℤ)] JI ℝ QB)∣[(2:ℤ)] T v) z =
      ((g1∣[(2:ℤ)] QB)∣[(2:ℤ)] T v) z from rfl,Qc]
     have Ch:0<(T v).det.val:=by simp[T,J8]
     simp only[ZC,Vf,smul_eq_mul,UpperHalfPlane.σ,if_pos Ch,Yg,mul_assoc]
    rcases UW Ft PJ FD v with ⟨hp,hm,bF,_,wA⟩
    have hp9:Jq ((g1∣[(2:ℤ)] T v)∘QV) 9:=by simpa only[ZV,mul_one] using hp.nat_mul 9
    let c0:ℂ:=(χ (1-9*(v:aI)))⁻¹^2
    refine⟨λw=>by rw[N3];exact aT (c0 * ·) (hp9 w),by rw[N3];exact mdifferentiable_const.mul hm,
     by rw[N3];exact Fj _ bF,?_⟩
    rw[if_neg LZ,N3,PC (by norm_num:(0:ℝ)<9) c0 hp9 hm bF,wA,Mt,one_mul]
 have E0:(QU 9 ((fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] α)).coeff 9 =(PE:ℂ):=by
  let Fa:=(fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] α;have lK:Jq (Fa∘QV) 1:=by
   have C9:∀z:UpperHalfPlane,Fa z =(1/6:ℂ)*((-1/(3*(8469:ℂ))) *
      ∑' q:ℤ×ℤ,P5 PB 1 8469 q.1 q.2*((q.1:ℂ)+(q.2:ℂ)*Pg) *
       UU (UZ (q.1:ℂ) (q.2:ℂ)*((z:ℂ)+(1:ℂ)/8469)/3)):=λz=>by
    have:=HX (by norm_num:0<8469) (FT _ (by norm_num)) (FS _ (by norm_num)) α rfl z
    have sT:Fa z=(1/6:ℂ)*((Pb PB∣[(2:ℤ)] α) z):=by change (DD∣[(2:ℤ)] α) z=_;simp[DD,JB,mul_assoc]
    rw[sT,this];simp only[α,K9,Nat.reduceDiv,VK,KZ,V7];norm_num
   intro w;by_cases hw:0<w.im
   · have Nd:0<(w+((1:ℝ):ℂ)).im:=by simp[hw]
     change Fa (QV (w+((1:ℝ):ℂ)))=Fa (QV w);rw[Jj hw,Jj Nd,C9,C9];dsimp only
     congr 2;refine tsum_congr λ⟨c,d⟩=>?_
     by_cases Su:(c+d)%3=0
     · congr 1
       have h3:(3:ℤ)∣UQ c d:=by
        rcases KC Su with ⟨t,ht⟩
        exact⟨3*t^2-c*d,by unfold UQ;linear_combination (c+d+3*t)*ht⟩
       rcases h3 with ⟨m,hm⟩
       rw[show UZ (c:ℂ) (d:ℂ)*(w+((1:ℝ):ℂ)+1/8469)/3 =UZ (c:ℂ) (d:ℂ)*(w+1/8469)/3+(m:ℂ) by
         have:UZ (c:ℂ) (d:ℂ)=3*(m:ℂ):=by unfold UZ;unfold UQ at hm;exact_mod_cast hm
         rw[this];push_cast;ring,PK]
     · simp[FY (by norm_num) (eX _) 1 c d Su]
   · have Nd:¬ 0<(w+((1:ℝ):ℂ)).im:=by simpa using hw
     change Fa (QV (w+((1:ℝ):ℂ)))=Fa (QV w);rw[Jw (le_of_not_gt Nd),Jw (le_of_not_gt hw)]
  have hma:MDiff Fa:=fE.holo'.slash 2 _;have hba:QZ Fa:=by
   have hz:=PX (by norm_num:0<2823) (FT 2823 (eX _)) (FS 2823 (eX _)) α
   have sT:Fa=λw=>(1/6:ℂ)*((Pb PB∣[(2:ℤ)] α) w):=by
    ext w;change (DD∣[(2:ℤ)] α) w=_;simp[DD,JB,mul_assoc]
   rw[sT];exact Fj _ hz.isBoundedAtImInfty
  have:=(UW lK hma hba 0).2.2.2.2
  have cI:Fa∣[(2:ℤ)] T 0=Fa:=by
   have:T 0=1:=by apply V9;ext i j;fin_cases i<;>fin_cases j<;>simp[T,J8]
   rw[this,G5]
  rw[cI,pow_zero,mul_one] at this;exact this.trans Dz
 let HE:ℕ->ℕ:=λu=>((u:aI)*(1+9*(u:aI))⁻¹).val
 have CV:∀f:ℕ->ℂ,(∑u∈(QS 941).erase 209,f (HE u)) =∑v∈(QS 941).erase 732,f v:=λf=>by
  have EN:∀u∈(QS 941).erase 209,(1+9*(u:aI))≠0:=by
   intro u hu h0;rcases Jf.mp hu with ⟨NB,hr⟩
   have T6:(1:aI)+9*209=0:=by exact_mod_cast (Jn 1882 941).mpr ⟨2,by norm_num⟩
   have h9:(9:aI)≠0:=PU 9 (by norm_num)
   exact NB (Fo (QW.mp hr) (by norm_num) (aW h9 (by linear_combination h0-T6)))
  refine Kd (λu _=>HE u) (λu hu=>Jf.mpr ⟨λh7=>by
    have hc:(HE u:aI)=(732:aI):=by rw[h7];norm_num
    dsimp[HE] at hc;rw[Je] at hc
    have hm:(u:aI)=732*(1+9*(u:aI)) :=(eq_mul_inv_iff_mul_eq₀ (EN u hu)).mp hc.symm |> (·.symm)
    have cP:(732:aI)*9=1:=by exact_mod_cast (ZH 6588 1 941).mpr (by norm_num)
    have:(732:aI)=0:=by linear_combination -hm-(u:aI)*cP
    exact PU 732 (by norm_num) this,
    QW.mpr (Yj _)⟩)
   (λu1 N5 u2 Ss h=>by
    have hc:(HE u1:aI)=(HE u2:aI):=by rw[h]
    dsimp[HE] at hc;rw[Je,Je] at hc;have h1:=EN u1 N5;have h2:=EN u2 Ss
    have he:(u1:aI)=(u2:aI):=by
     have:(u1:aI)*(1+9*u2)=(u2:aI)*(1+9*u1):=by
      exact(div_eq_div_iff h1 h2).mp (by simpa only[div_eq_mul_inv] using hc)
     linear_combination this
    have:=aT ZS he
    rwa[Jr (QW.mp (Jf.mp N5).2),Jr (QW.mp (Jf.mp Ss).2)] at this)
   (λv hv=>by
    rcases Jf.mp hv with ⟨nT,hvr⟩
    have T7:(1-9*(v:aI))≠0:=λh0=>by
     have h7:(1:aI)-9*732=0:=by exact_mod_cast (J1 (-6587) 941).mpr ⟨-7,by norm_num⟩
     have h9:(9:aI)≠0:=PU 9 (by norm_num)
     exact nT (Fo (QW.mp hvr) (by norm_num) (aW h9 (by linear_combination h7-h0)))
    let u0:=((v:aI)*(1-9*(v:aI))⁻¹).val
    have LZ:u0≠209:=λh2=>by
     have hc:(u0:aI)=209:=by rw[h2];norm_num
     dsimp[u0] at hc;rw[Je] at hc
     have mL:(209:aI)*9 = -1:=by rw[←sub_eq_zero];exact_mod_cast (J1 1882 941).mpr ⟨2,by norm_num⟩
     have SX:(v:aI)=209*(1-9*(v:aI)):=(div_eq_iff T7).mp (by simpa only[div_eq_mul_inv] using hc)
     have:(209:aI)=0:=by linear_combination -SX+(v:aI)*mL
     exact PU 209 (by norm_num) this
    refine⟨u0,Jf.mpr ⟨LZ,QW.mpr (Yj _)⟩,?_⟩
    have SV:(1:aI)+9*u0=(1-9*(v:aI))⁻¹:=by dsimp[u0];rw[Je];field_simp;ring
    have hc:(HE u0:aI)=v:=by
     dsimp[HE];rw[Je,SV,inv_inv];dsimp[u0];rw[Je,mul_assoc,inv_mul_cancel₀ T7,mul_one]
    have:=aT ZS hc
    rwa[Jr (Yj _),Jr (QW.mp hvr)] at this)
   (λ_ _=>rfl)
 refine DQ χ (λQm=>?_) (λQm=>?_)
 · have TT:=aT (λF=>(QU 9 (F∣[(2:ℤ)] α)).coeff 9) Sj
   rw[E0] at TT;have d0:g1∣[(2:ℤ)] α=g1:=by
    have ha:=DI α (by simp[α,K9]);have h1:(α.1 1 1:aI)=1:=rfl
    rw[h1,map_one,inv_one,one_pow,one_smul] at ha;exact ha
   have SS:(Q4 g1)∣[(2:ℤ)] α=g1 +(-(941:ℂ)⁻¹)•(λz=>∑u∈QS 941,((g1∣[(2:ℤ)] T u)∣[(2:ℤ)] α) z):=by
    ext z;dsimp only[X9,Vf,smul_eq_mul];rw[←congrFun d0 z]
    simp only[Q4,JB,FF Qm,sub_mul,Jx,mul_assoc];ring
   have M5:MDiff (λz:UpperHalfPlane=>∑u∈QS 941,((g1∣[(2:ℤ)] T u)∣[(2:ℤ)] α) z):=HW _ (λ(u:ℕ)
     z=>((g1∣[(2:ℤ)] T u)∣[(2:ℤ)] α) z) (λa=>((PJ.slash 2 _).slash 2 _))
   have qL:QZ (λz:UpperHalfPlane=>∑u∈QS 941,((g1∣[(2:ℤ)] T u)∣[(2:ℤ)] α) z):=by
    have:∀s:Finset ℕ,s⊆QS 941->QZ (λz:UpperHalfPlane=>∑u∈s,((g1∣[(2:ℤ)] T u)∣[(2:ℤ)] α) z):=by
     intro s;induction s using KL with
     | empty=>intro _;exact(DJ 0)
     | @insert a s has ih =>
       intro hs;simp_rw[K5 has];exact(Fy a (hs (Vm _ _))).2.2.1.add (ih λx hx=>hs (Kx hx))
    exact this _ (Finset.Subset.refl _)
   have Ml:Jq ((λz=>∑u∈QS 941,((g1∣[(2:ℤ)] T u)∣[(2:ℤ)] α) z)∘QV) 9 :=
    λw=>by dsimp only[Kt];exact QT rfl λu hu=>(Fy u hu).1 w
   have d3:(QU 9 g1).coeff 9=1:=by
    have:=(UW Ft PJ FD 0).2.2.2.2
    have hT0:T 0=1:=by apply V9;ext i j;fin_cases i<;>fin_cases j<;>simp[T,J8]
    simpa[hT0,Mt] using this
   have yG:Jq (g1∘QV) 9:=by intro w;simpa using (Ft.nat_mul 9) w
   let Sa:UpperHalfPlane->ℂ:=λz=>∑u∈QS 941,((g1∣[(2:ℤ)] T u)∣[(2:ℤ)] α) z
   have fK:(QU 9 ((Q4 g1)∣[(2:ℤ)] α)).coeff 9 =1 + -(941:ℂ)⁻¹*(QU 9 Sa).coeff 9 :=
    (λ(F2:UpperHalfPlane->ℂ) (Nv:Jq (F2∘QV) 9) (Cc:MDiff F2) (RN:QZ F2)
      (he:(Q4 g1)∣[(2:ℤ)] α=g1+(-(941:ℂ)⁻¹)•F2) =>
     show (QU 9 ((Q4 g1)∣[(2:ℤ)] α)).coeff 9 =1 + -(941:ℂ)⁻¹*(QU 9 F2).coeff 9 by
      rw[he,FX (by norm_num:(0:ℝ)<9) yG PJ FD (Hy _ Nv) (mdifferentiable_const.mul Cc)
       (Fj _ RN),d3,PC (by norm_num:(0:ℝ)<9) _ Nv Cc RN])
     Sa Ml M5 qL SS
   rw[fK,Fe (QS 941) (by norm_num:(0:ℝ)<9) (λu=>(g1∣[(2:ℤ)] T u)∣[(2:ℤ)] α)
     (λu hu=>(Fy u hu).1) (λu hu=>(Fy u hu).2.1)
     (λu hu=>(Fy u hu).2.2.1),
    QT rfl λu hu=>(Fy u hu).2.2.2,
    ←Jo _ _ (by norm_num:209∈QS 941)] at TT
   simp only[↓reduceIte,zero_add] at TT
   have vX:(∑u∈(QS 941).erase 209,(if u=209 then(0:ℂ) else(χ (1-9*(HE u:aI)))⁻¹^2*UR^HE u)) =
     -UR^732:=by
    have h1:∀u∈(QS 941).erase 209,(if u=209 then(0:ℂ) else(χ (1-9*(HE u:aI)))⁻¹^2*UR^HE u) =
      (if HE u=732 then 0 else UR^HE u):=λu hu=>by
     rw[if_neg (Jf.mp hu).1];have nT:HE u≠732:=by
      intro h7;have hc:(HE u:aI)=732:=by rw[h7];norm_num
      dsimp[HE] at hc;rw[Je] at hc
      have EN:(1+9*(u:aI))≠0:=λh0=>by
       have h9:(9:aI)≠0:=PU 9 (by norm_num)
       have T6:(1:aI)+9*209=0:=by exact_mod_cast (Jn 1882 941).mpr ⟨2,by norm_num⟩
       exact(Jf.mp hu).1 (Fo (QW.mp (Jf.mp hu).2) (by norm_num) (aW h9 (show (9:aI)*u=9*209 by
          linear_combination h0-T6)))
      have SX:(u:aI)=732*(1+9*(u:aI)):=by rw[←hc,mul_assoc,inv_mul_cancel₀ EN,mul_one]
      have cP:(732:aI)*9=1:=by exact_mod_cast (ZH 6588 1 941).mpr (by norm_num)
      have:(732:aI)=0:=by linear_combination -SX-(u:aI)*cP
      exact PU 732 (by norm_num) this
     have T7:(1-9*(HE u:aI))≠0:=λh0=>nT (by
      have h9:(9:aI)≠0:=PU 9 (by norm_num)
      have h7:(1:aI)-9*732=0:=by exact_mod_cast (J1 (-6587) 941).mpr ⟨-7,by norm_num⟩
      exact Fo (Yj _) (by norm_num) (aW h9 (show (9:aI)*HE u=9*732 by
        linear_combination h7-h0)))
     rw[if_neg nT,Qm,Xb (isUnit_iff_ne_zero.mpr T7)];simp
    rw[QT rfl h1,CV (λv => if v=732 then(0:ℂ) else UR^v),QT rfl λv hv=>if_neg (Jf.mp hv).1]
    have:=Po.geom_sum_eq_zero (by norm_num)
    rw[←Jo _ _ (by norm_num:732∈QS 941)] at this;linear_combination this
   rw[vX] at TT;rw[←TT];ring
 · rcases Fr χ Qm with ⟨HK,_,_,_,Ql⟩
   have TT:=aT (λF=>(QU 9 (F∣[(2:ℤ)] α)).coeff 9) Sj;rw[E0] at TT
   have SS:(Q4 g1)∣[(2:ℤ)] α=QM⁻¹•(λz =>
     ∑u∈Jd (1:ℕ) 940,(starRingEnd ℂ (χ (u:aI))•((g1∣[(2:ℤ)] T u)∣[(2:ℤ)] α)) z):=by
    ext z;simp only[Q4,JB,FN Qm,Vf,smul_eq_mul,Jx,mul_assoc];rfl
   have Dd:Jd (1:ℕ) 940⊆QS 941:=λu hu =>
    QW.mpr (by have:=Jy.mp hu;omega)
   have M5:MDiff (λz:UpperHalfPlane=>∑u∈Jd (1:ℕ) 940,(starRingEnd ℂ (χ (u:aI))•((g1∣[(2:ℤ)] T
     u)∣[(2:ℤ)] α)) z):=HW _ (λ(u:ℕ) z=>starRingEnd ℂ (χ (u:aI))*((g1∣[(2:ℤ)] T u)∣[(2:ℤ)] α) z)
     (λa=>(mdifferentiable_const.mul ((PJ.slash 2 _).slash 2 _)))
   have qL:QZ (λz:UpperHalfPlane=>∑u∈Jd (1:ℕ) 940,(starRingEnd ℂ (χ (u:aI))•((g1∣[(2:ℤ)] T
     u)∣[(2:ℤ)] α)) z):=by
    have:∀s:Finset ℕ,s⊆QS 941->QZ (λz:UpperHalfPlane=>∑u∈s,starRingEnd ℂ (χ (u:aI))*((g1∣[(2:ℤ)] T
      u)∣[(2:ℤ)] α) z):=by
     intro s;induction s using KL with
     | empty=>intro _;exact(DJ 0)
     | @insert a s has ih =>
       intro hs;simp_rw[K5 has];exact(Fj _ (Fy a (hs (Vm _ _))).2.2.1).add (ih λx hx=>hs (Kx hx))
    exact this _ Dd
   rw[SS,PC (by norm_num:(0:ℝ)<9) _
    (λw=>by dsimp only[Kt]
            exact QT rfl λu hu=>aT (starRingEnd ℂ (χ (u:aI)) * ·) ((Fy u (Dd hu)).1 w))
    M5 qL,Fe (Jd (1:ℕ) 940) (by norm_num:(0:ℝ)<9) (λu=>starRingEnd ℂ (χ (u:aI))•((g1∣[(2:ℤ)] T
      u)∣[(2:ℤ)] α))
     (λu hu w=>aT (starRingEnd ℂ (χ (u:aI)) * ·) ((Fy u (Dd hu)).1 w))
     (λu hu=>mdifferentiable_const.mul (Fy u (Dd hu)).2.1)
     (λu hu=>Fj _ (Fy u (Dd hu)).2.2.1)] at TT
   have ht:∀u∈Jd (1:ℕ) 940,(QU 9 (starRingEnd ℂ (χ (u:aI))•((g1∣[(2:ℤ)] T u)∣[(2:ℤ)] α))).coeff 9 =
     if u=209 then 0
     else starRingEnd ℂ (χ ((HE u:aI)*(1-9*(HE u:aI))))*UR^HE u:=by
    intro u hu;rcases Fy u (Dd hu) with ⟨hp,hm,bF,wA⟩
    rw[PC (by norm_num:(0:ℝ)<9) _ hp hm bF,wA];split_ifs with T6
    · simp
    · rw[←mul_assoc];refine aT (· * UR^HE u) ?_
      have EN:(1+9*(u:aI))≠0:=λh0=>T6 (by
       have h9:(9:aI)≠0:=PU 9 (by norm_num)
       have h2:(1:aI)+9*209=0:=by exact_mod_cast (Jn 1882 941).mpr ⟨2,by norm_num⟩
       have:=aT ZS (aW h9 (show (9:aI)*u=9*209 by
        linear_combination h0-h2))
       rwa[Jr (QW.mp (Dd hu)),show ((209:aI)).val=209 from Jr (by norm_num)] at this)
      have T7:(1:aI)-9*HE u=(1+9*(u:aI))⁻¹:=by dsimp[HE];rw[Je];field_simp;ring
      have Cd:∀x:aI,x≠0->(χ x)⁻¹=starRingEnd ℂ (χ x):=λx hx=>by
       have h1:χ x*starRingEnd ℂ (χ x)=1:=by
        rw[YG]
        have:=HK x.val (Jy.mpr ⟨JJ (λh =>
         hx (by rw[←Je x,h];simp)),VR x.val_lt⟩)
        rw[Je] at this;exact_mod_cast this
       exact aW (left_ne_zero_of_mul_eq_one h1)
        ((mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h1)).trans h1.symm)
      have hid:(u:aI)*(1-9*(HE u:aI))^2 =(HE u:aI)*(1-9*(HE u:aI)):=by rw[T7];dsimp[HE];rw[Je];ring
      calc starRingEnd ℂ (χ (u:aI))*(χ (1-9*(HE u:aI)))⁻¹^2
          = starRingEnd ℂ (χ (u:aI))*(starRingEnd ℂ (χ (1-9*(HE u:aI))))^2:=by
            rw[Cd _ (by rw[T7];exact Q0i EN)]
        _=starRingEnd ℂ (χ ((u:aI)*(1-9*(HE u:aI))^2)):=by
            rw[←map_pow,←map_mul,←map_pow,←map_mul]
        _=starRingEnd ℂ (χ ((HE u:aI)*(1-9*(HE u:aI)))):=by rw[hid]
   rw[QT rfl ht] at TT
   have AV:(∑u∈Jd (1:ℕ) 940,(if u=209 then(0:ℂ) else starRingEnd ℂ (χ ((HE u:aI)*(1-9*(HE u:aI)))) *
      UR^HE u)) =
     ∑v∈(Jd (1:ℕ) 940).erase 732,starRingEnd ℂ (χ ((v:aI)*(1-9*(v:aI))))*UR^v:=by
    let f:ℕ->ℂ:=λv=>starRingEnd ℂ (χ ((v:aI)*(1-9*(v:aI))))*UR^v
    have h0:f 0=0:=by simp[f,VO χ not_isUnit_zero]
    have hl:(∑u∈Jd (1:ℕ) 940,if u=209 then(0:ℂ) else f (HE u)) =∑u∈(QS 941).erase 209,f (HE u):=by
     rw[←Jo _ _ (by norm_num:209∈Jd (1:ℕ) 940),if_pos rfl,zero_add,
      QT rfl λu hu=>if_neg (Jf.mp hu).1]
     have sV:(QS 941).erase 209=insert 0 ((Jd (1:ℕ) 940).erase 209):=by
      ext u;simp only[Jf,QW,K6,Jy];omega
     rw[sV,K5 (by simp)];have:HE 0=0:=by simp[HE]
     rw[this,h0,zero_add]
    have hr:(∑v∈(QS 941).erase 732,f v) =∑v∈(Jd (1:ℕ) 940).erase 732,f v:=by
     have sV:(QS 941).erase 732=insert 0 ((Jd (1:ℕ) 940).erase 732):=by
      ext v;simp only[Jf,QW,K6,Jy];omega
     rw[sV,K5 (by simp),h0,zero_add]
    rw[hl,CV f,hr]
   rw[AV] at TT;have Dr:=aT (QM * ·) TT
   rw[←mul_assoc,mul_inv_cancel₀ Ql,one_mul] at Dr;exact Dr.symm
private lemma LH {M:ℕ}[NeZero M](g:aO (Z0 M) 2) (χ:aK) (nU:∀n:ℕ,1≤n->KB n 941->
   (QU 1 (fE:UpperHalfPlane->ℂ)).coeff n =χ n*(QU 1 (g:UpperHalfPlane->ℂ)).coeff n)
  (De:Jq ((g:UpperHalfPlane->ℂ)∘QV) 1)
  (Fk:MDiff (g:UpperHalfPlane->ℂ))
  (LM:QZ (g:UpperHalfPlane->ℂ)) :
  DS χ (g:UpperHalfPlane->ℂ)=fE:=by
 let T:ℕ->Vt (e6) ℝ :=λu=>J8 ((u:ℝ)/941)
 let QM:ℂ:=∑a∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (a:aI))*UR^a
 let Q4:(UpperHalfPlane->ℂ)->(UpperHalfPlane->ℂ):=DS χ;have AY:∀n:ℕ,941∣n->F0 n=0:=by
  rintro n ⟨m,rfl⟩;rcases Q00 m 0 with rfl | hm
  · simp[F0]
  have S6:1≤941*m:=Nat.mul_pos (by norm_num) (JJ hm);rw[DW _ S6]
  have hvp:1≤padicValNat 941 (941*m):=by
   rw[padicValNat.mul (by norm_num) hm,padicValNat.self (by norm_num)];omega
  let k:=padicValNat 941 (941*m);have hkd:941^k∣941*m:=pow_padicValNat_dvd;rcases hkd with ⟨r,hr⟩
  have HS:r≠0:=λh=>by simp[h,hm] at hr
  have D6:KB (941^k) r:=by
   refine(Py.coprime_iff_not_dvd.mpr λhd=>?_).pow_left k
   have h1:941^(k+1)∣941*m:=by rcases hd with ⟨s,rfl⟩;exact⟨s,by rw[hr];ring⟩
   have:=(padicValNat_dvd_iff_le (by omega)).mp h1;omega
  have bV:PP.LFunction (941^k)=0:=by
   rw[D7 941 k Py,if_pos (Or.inr rfl)]
   have hu:VX (1:PowerSeries ℤ) 1=1 :=YQ (1:PowerSeries ℤ) 1 |> λh=>by simpa using h
   rw[GD,hu,Zz,if_neg (by omega)]
  rw[hr,PL.map_mul_of_coprime D6,bV,zero_mul,Zl]
 have cC:Q4 g=(fE:UpperHalfPlane->ℂ):=by
  have wJ:Jq (Q4 g∘QV) 1:=by
   intro w;dsimp only[Kt,Q4];by_cases Qm:χ=1<;>[simp only[FF Qm];simp only[FN Qm]]
   · rw[show g (QV (w+1))=g (QV w) from De w]
     refine aT (g (QV w) - ·) (aT ((941:ℂ)⁻¹ * ·) (QT rfl λu _ =>
       (UW De Fk (by simpa using LM) u).1 w))
   · exact aT (QM⁻¹ * ·) (QT rfl λu _ =>
      aT (starRingEnd ℂ (χ (u:aI)) * ·) ((UW De Fk (by simpa using LM) u).1 w))
  have MX:∀s:Finset ℕ,(c:ℕ->ℂ)->
    MDiff (λz:UpperHalfPlane=>∑u∈s,c u*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u) z):=by
   intro s c;induction s using KL with
   | empty=>exact e3
   | @insert a s has ih =>
     simp_rw[K5 has];exact(mdifferentiable_const.mul (Fk.slash 2 _)).add ih
  have Hq:∀s:Finset ℕ,(c:ℕ->ℂ)->QZ
     (λz:UpperHalfPlane=>∑u∈s,c u*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u) z):=by
   intro s c;induction s using KL with
   | empty=>exact(DJ 0)
   | @insert a s has ih =>
     simp_rw[K5 has];exact(Fj _ (UW De Fk (by simpa using LM) a).2.2.1).add ih
  have bP:MDiff (Q4 g):=by
   by_cases Qm:χ=1
   · have:Q4 g=λz=>g z+(-(941:ℂ)⁻¹)*∑u∈QS 941,(1:ℂ)*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u) z:=by
      ext z;dsimp only[Q4,T,X9,Vf,smul_eq_mul];rw[FF Qm,sub_eq_add_neg,neg_mul];simp only[one_mul]
     rw[this];exact Fk.add (mdifferentiable_const.mul (MX _ _))
   · have:Q4 g=λz=>QM⁻¹*∑u∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (u:aI))*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u)
      z:=by
      ext z;dsimp only[Q4,Vf,smul_eq_mul];rw[FN Qm]
     rw[this];exact mdifferentiable_const.mul (MX _ _)
  have bR:QZ (Q4 g):=by
   by_cases Qm:χ=1
   · have:Q4 g=λz=>g z+(-(941:ℂ)⁻¹)*∑u∈QS 941,(1:ℂ)*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u) z:=by
      ext z;dsimp only[Q4,T,X9,Vf,smul_eq_mul];rw[FF Qm,sub_eq_add_neg,neg_mul];simp only[one_mul]
     rw[this];exact(by simpa using LM:QZ g).add (Fj _ (Hq _ _))
   · have:Q4 g=λz=>QM⁻¹*∑u∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (u:aI))*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u)
      z:=by
      ext z;dsimp only[Q4,Vf,smul_eq_mul];rw[FN Qm]
     rw[this];exact Fj _ (Hq _ _)
  have NN:∀n:ℕ,(QU 1 (Q4 g)).coeff n=F0 n:=λn=>by
   have LM:QZ (g:UpperHalfPlane->ℂ):=by simpa using LM
   have hg0:(QU 1 (g:UpperHalfPlane->ℂ)).coeff 0=0 :=DX g Ds;by_cases Qm:χ=1
   · have SS:Q4 g=(g:UpperHalfPlane->ℂ) +
       (-(941:ℂ)⁻¹)•(λz=>∑u∈QS 941,((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u) z):=by
      ext z;dsimp only[Q4,T,X9,Vf,smul_eq_mul];rw[FF Qm,sub_eq_add_neg,neg_mul]
     have Ml:Jq ((λz=>∑u∈QS 941,((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u) z) ∘ QV) 1:=λw=>by
      dsimp only[Kt];exact QT rfl λu _=>(UW De Fk LM u).1 w
     have M5:MDiff (λz:UpperHalfPlane=>∑u∈QS 941,((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u) z):=by
      simpa using MX (QS 941) (λ_=>1)
     have qL:QZ (λz:UpperHalfPlane=>∑u∈QS 941,((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u) z):=by
      simpa using Hq (QS 941) (λ_=>1)
     let Sg:UpperHalfPlane->ℂ:=λz=>∑u∈QS 941,((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u) z
     have AN:(QU 1 (Q4 g)).coeff n =(QU 1 (g:UpperHalfPlane->ℂ)).coeff n +
        -(941:ℂ)⁻¹*(QU 1 Sg).coeff n :=
      (λ(F2:UpperHalfPlane->ℂ) (Nv:Jq (F2∘QV) 1) (Cc:MDiff F2) (RN:QZ F2)
        (he:Q4 g=(g:UpperHalfPlane->ℂ)+(-(941:ℂ)⁻¹)•F2) =>
       show (QU 1 (Q4 g)).coeff n =(QU 1 (g:UpperHalfPlane->ℂ)).coeff n +
          -(941:ℂ)⁻¹*(QU 1 F2).coeff n by
        rw[he,FX eV De Fk LM (Hy _ Nv) (mdifferentiable_const.mul Cc)
         (Fj _ RN),PC eV _ Nv Cc RN]) Sg Ml M5 qL SS
     rw[AN,Fe _ eV _ (λu _=>(UW De Fk LM u).1) (λu _=>(UW De Fk LM u).2.1)
       (λu _=>(UW De Fk LM u).2.2.1)]
     simp_rw[(UW De Fk LM _).2.2.2.1 n,←J6]
     have nW:(∑u∈QS 941,UR^(n*u)) = if 941∣n then 941 else 0:=by
      have hs:=FR (by norm_num:0<941) (n:ℤ);simp only[show ((941:ℕ):ℤ)∣(n:ℤ)↔941∣n from Ve] at hs
      push_cast at hs;rw[←hs];refine QT rfl λu _=>by
       rw[D8];simp only[UU,←KQ];exact aT Jl (by push_cast;ring)
     by_cases hd:941∣n
     · rw[nW,if_pos hd,AY n hd];ring
     · rw[nW,if_neg hd,mul_zero,mul_zero,add_zero]
       rcases Q00 n 0 with rfl | CE
       · exact(hd (eZ _)).elim
       have D6:KB n 941:=(Py.coprime_iff_not_dvd.mpr hd).symm
       have:=nU n (JJ CE) D6
       rw[F4,Qm,Xb ((ZMod.isUnit_iff_coprime n 941).mpr D6),one_mul] at this;exact this.symm
   · rcases Fr χ Qm with ⟨_,_,Ng,_,Ql⟩
     have SS:Q4 g=QM⁻¹•(λz=>∑u∈Jd (1:ℕ) 940,
       (starRingEnd ℂ (χ (u:aI))•((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u)) z):=by
      ext z;dsimp only[Q4,Vf,smul_eq_mul];rw[FN Qm]
     have l1:Jq ((λz=>∑u∈Jd (1:ℕ) 940,
       (starRingEnd ℂ (χ (u:aI))•((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u)) z)∘QV) 1 :=
      λw=>QT rfl λu _ =>
       aT (starRingEnd ℂ (χ (u:aI)) * ·) ((UW De Fk LM u).1 w)
     rw[SS,PC eV QM⁻¹ l1 (MX (Jd (1:ℕ) 940) _) (Hq (Jd (1:ℕ) 940) _),Fe (Jd (1:ℕ) 940) eV
       (λu=>starRingEnd ℂ (χ (u:aI))•((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u))
       (λu _ w=>aT (starRingEnd ℂ (χ (u:aI)) * ·) ((UW De Fk LM u).1 w))
       (λu _=>mdifferentiable_const.mul (Fk.slash 2 _))
       (λu _=>Fj _ (UW De Fk LM u).2.2.1)]
     have ht:∀u∈Jd (1:ℕ) 940,
       (QU 1 (starRingEnd ℂ (χ (u:aI))•((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u))).coeff n =
       (QU 1 (g:UpperHalfPlane->ℂ)).coeff n *(starRingEnd ℂ (χ (u:aI))*UR^(n*u)):=λu _=>by
      rcases UW De Fk LM u with ⟨hp,hm,hb,hc,_⟩
      rw[PC eV _ hp hm hb,hc n];ring
     rw[QT rfl ht,←J6,Ng n];by_cases hd:941∣n
     · rw[AY n hd,show (n:aI)=0 from(Jn n 941).mpr hd,VO χ (by simp)];ring
     · rcases Q00 n 0 with rfl | CE
       · exact(hd (eZ _)).elim
       have:=nU n (JJ CE) (Py.coprime_iff_not_dvd.mpr hd).symm
       rw[F4] at this
       rw[show QM⁻¹*((QU 1 (g:UpperHalfPlane->ℂ)).coeff n *
         (χ (n:aI)*QM))=(QM⁻¹*QM)*(χ (n:aI)*(QU 1 (g:UpperHalfPlane->ℂ)).coeff n) by ring,
        inv_mul_cancel₀ Ql,one_mul,this]
  ext τ;have h1:=Ke eV wJ bP bR τ
  simp_rw[NN] at h1;rcases F6 eV F0 (by simp[F0]) (by norm_num:(0:ℝ)≤44) Ha with ⟨_,_,_,h2⟩
  exact h1.unique (by change aS _ (DD τ);rw[Dl τ,←(h2 τ).tsum_eq];exact h2 τ)
 exact cC
private lemma Nb (χ:aK)(g1:UpperHalfPlane->ℂ) (Ft:Jq (g1∘QV) 1) (PJ:MDiff g1)
  (FD:QZ g1) (Sj:DS χ g1=fE) :
  (QU 1 g1).coeff 1=1:=by
 let T:ℕ->Vt (e6) ℝ :=λu=>J8 ((u:ℝ)/941)
 let QM:ℂ:=∑a∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (a:aI))*UR^a
 let Q4:(UpperHalfPlane->ℂ)->(UpperHalfPlane->ℂ):=DS χ;have Mt:(QU 1 g1).coeff 1=1:=by
  have h1:=aT (λF=>(QU 1 F).coeff 1) Sj;rw[F4,Hi] at h1;by_cases Qm:χ=1
  · have SS:Q4 g1=g1+(-(941:ℂ)⁻¹)•(λz=>∑u∈QS 941,(g1∣[(2:ℤ)] T u) z):=by
     ext z;dsimp only[Q4,T,X9,Vf,smul_eq_mul];rw[FF Qm,sub_eq_add_neg,neg_mul]
    have Ml:Jq ((λz=>∑u∈QS 941,(g1∣[(2:ℤ)] T u) z)∘QV) 1 :=
     λw=>by dsimp only[Kt];exact QT rfl λu _=>(UW Ft PJ FD u).1 w
    have M5:MDiff (λz:UpperHalfPlane=>∑u∈QS 941,(g1∣[(2:ℤ)] T u) z):=HW _ (λ(u:ℕ) z=>(g1∣[(2:ℤ)] T
      u) z) (λa=>(PJ.slash 2 _))
    have qL:QZ (λz:UpperHalfPlane=>∑u∈QS 941,(g1∣[(2:ℤ)] T u) z):=Sr _ (λ(u:ℕ) z=>(g1∣[(2:ℤ)] T u)
      z) (λa=>(UW Ft PJ FD a).2.2.1)
    let Sg:UpperHalfPlane->ℂ:=λz=>∑u∈QS 941,(g1∣[(2:ℤ)] T u) z
    have AN:(QU 1 (Q4 g1)).coeff 1 =(QU 1 g1).coeff 1 + -(941:ℂ)⁻¹*(QU 1 Sg).coeff 1 :=
     (λ(F2:UpperHalfPlane->ℂ) (Nv:Jq (F2∘QV) 1) (Cc:MDiff F2) (RN:QZ F2)
       (he:Q4 g1=g1+(-(941:ℂ)⁻¹)•F2) =>
      show (QU 1 (Q4 g1)).coeff 1 =(QU 1 g1).coeff 1 + -(941:ℂ)⁻¹*(QU 1 F2).coeff 1 by
       rw[he,FX eV Ft PJ FD (Hy _ Nv) (mdifferentiable_const.mul Cc)
        (Fj _ RN),PC eV _ Nv Cc RN]) Sg Ml M5 qL SS
    rw[AN,Fe _ eV _ (λu _=>(UW Ft PJ FD u).1) (λu _=>PJ.slash 2 _)
      (λu _=>(UW Ft PJ FD u).2.2.1)] at h1
    simp_rw[(UW Ft PJ FD _).2.2.2.1 1,one_mul,←J6,Po.geom_sum_eq_zero (by norm_num),mul_zero,
     add_zero] at h1
    exact h1
  · rcases Fr χ Qm with ⟨_,_,Ng,_,Ql⟩
    have SS:DS χ g1=QM⁻¹•(λz=>∑u∈Jd (1:ℕ) 940,(starRingEnd ℂ (χ (u:aI))•(g1∣[(2:ℤ)] T u)) z):=by
     ext z;dsimp only[Q4,Vf,smul_eq_mul];rw[FN Qm]
    have M5:MDiff (λz:UpperHalfPlane=>∑u∈Jd (1:ℕ) 940,(starRingEnd ℂ (χ (u:aI))•(g1∣[(2:ℤ)] T u))
      z):=HW _ (λ(u:ℕ) z=>starRingEnd ℂ (χ (u:aI))*(g1∣[(2:ℤ)] T u) z)
      (λa=>(mdifferentiable_const.mul (PJ.slash 2 _)))
    have qL:QZ (λz:UpperHalfPlane=>∑u∈Jd (1:ℕ) 940,(starRingEnd ℂ (χ (u:aI))•(g1∣[(2:ℤ)] T u))
      z):=Sr _ (λ(u:ℕ) z=>starRingEnd ℂ (χ (u:aI))*(g1∣[(2:ℤ)] T u) z) (λa=>(Fj _ (UW Ft PJ FD
      a).2.2.1))
    rw[SS,PC eV _
     (λw=>by dsimp only[Kt]
             exact QT rfl λu _=>aT (starRingEnd ℂ (χ (u:aI)) * ·) ((UW Ft PJ FD u).1 w))
     M5 qL,Fe (Jd (1:ℕ) 940) eV (λu=>starRingEnd ℂ (χ (u:aI))•(g1∣[(2:ℤ)] T u))
      (λu _ w=>aT (starRingEnd ℂ (χ (u:aI)) * ·) ((UW Ft PJ FD u).1 w))
      (λu _=>mdifferentiable_const.mul (PJ.slash 2 _))
      (λu _=>Fj _ (UW Ft PJ FD u).2.2.1)] at h1
    have ht:∀u∈Jd (1:ℕ) 940,(QU 1 (starRingEnd ℂ (χ (u:aI))•(g1∣[(2:ℤ)] T u))).coeff 1 =
      (QU 1 g1).coeff 1*(starRingEnd ℂ (χ (u:aI))*UR^(1*u)):=λu _=>by
     rcases UW Ft PJ FD u with ⟨hp,hm,hb,hc,_⟩
     rw[PC eV _ hp hm hb,hc 1];ring
    rw[QT rfl ht,←J6,Ng 1,WP,map_one,one_mul] at h1
    have NW:(QU 1 g1).coeff 1*(QM⁻¹*QM)=1:=by linear_combination h1
    rwa[inv_mul_cancel₀ Ql,mul_one] at NW
 exact Mt
private lemma RQ:OMA.S_mo_207238.IsPMinimal fE 941:=by
 classical
 rintro⟨M,g,χ,hM,bT,nU⟩;let _:NeZero M:=⟨hM.ne'⟩
 have hMd:M∣8469:=by rwa[show 7969329/941=8469 by norm_num] at bT
 have AU:∀ γ:Ji (e6) ℤ,γ∈VM 8469->(g:UpperHalfPlane->ℂ)∣[(2:ℤ)] γ=g:=by
  intro γ Qc;refine g.slash_action_eq' _ ⟨γ,?_,rfl⟩;rcases (Y2 8469 γ).mp Qc with ⟨ha,hd,hc⟩
  have hMz:(M:ℤ)∣8469:=by exact_mod_cast hMd
  have SW:∀x:ℤ,(x:ZMod 8469)=1->(M:ℤ)∣1-x:=λx hx =>
   eY hMz ((J1 _ 8469).mp (by rw[Z2,Vr,hx,sub_self]))
  exact Dj γ (SW _ ha) (SW _ hd) (eY hMz ((J1 _ 8469).mp hc))
 have De:Jq ((g:UpperHalfPlane->ℂ)∘QV) 1 :=SlashInvariantFormClass.periodic_comp_ofComplex g Ds
 have Fk:MDiff (g:UpperHalfPlane->ℂ):=g.holo'
 have L7:∀ δ:Ji (e6) ℤ,QZ ((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] δ):=fun δ=>by
  let c:OnePoint ℝ:=JI ℝ δ•OnePoint.infty
  have hc:IsCusp c (Z0 M) :=(Kh _).mpr (isCusp_SL2Z_iff'.mpr ⟨δ,rfl⟩)
  exact((OnePoint.isZeroAt_iff_forall_SL2Z ((Kh _).mp hc)).mp
   (g.zero_at_cusps' hc) δ rfl).isBoundedAtImInfty
 have Ad:∀d:(ZMod 8469)ˣ,∃ σ:Ji (e6) ℤ,σ.1 1 0=7969329∧((σ.1 1 1:ℤ):ZMod 8469)=d.1:=λd=>by
  let D:ℕ:=d.1.val;have dT:KB D 8469:=(ZMod.val_coe_unit_coprime d)
  have dS:KB D 7969329:=by
   have:7969329∣8469^2:=by norm_num
   exact Nat.Coprime.of_dvd_right this (dT.pow_right 2)
  rcases dS.isCoprime with ⟨a,b,SY⟩
  exact⟨⟨KU ![![a,-b],![7969329,(D:ℤ)]],by
    simp only[Kf];linear_combination SY⟩,
   rfl,by simp[D]⟩
 let FZ:(ZMod 8469)ˣ->Ji (e6) ℤ :=λd=>Un (Ad d)
 have S4:∀d,(FZ d).1 1 0=7969329∧((FZ d).1 1 1:ZMod 8469)=d.1 :=λd=>Gm (Ad d)
 let T:ℕ->Vt (e6) ℝ :=λu=>J8 ((u:ℝ)/941)
 let QM:ℂ:=∑a∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (a:aI))*UR^a
 let Q4:(UpperHalfPlane->ℂ)->(UpperHalfPlane->ℂ):=DS χ
 have cC:Q4 g=fE:=LH g χ nU De Fk (by simpa using L7 1)
 have Lc:∀(d:(ZMod 8469)ˣ) (u:ℕ),
   let D:=(FZ d).1 1 1;let v:ℕ:=((u:ℤ)*D*D%941).toNat
   ((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u)∣[(2:ℤ)] FZ d =
    ((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)∣[(2:ℤ)] T v:=by
  intro d u D v;have hC:(FZ d).1 1 0=7969329:=(S4 d).1;let A:=(FZ d).1 0 0;let B:=(FZ d).1 0 1
  have DC:A*D-B*7969329=1:=by have:=KY (FZ d).1;rw[(FZ d).2,hC] at this;exact this.symm
  have RW:(v:ℤ)=(u:ℤ)*D*D%941 :=Jh (Jc _ (by norm_num));let ap:ℤ:=A+8469*(u:ℤ)
  let dp:ℤ:=D-8469*(v:ℤ);have DB:(941:ℤ)∣(u:ℤ)*D-ap*(v:ℤ):=by
   have h1:(941:ℤ)∣(v:ℤ)-(u:ℤ)*D*D :=⟨-((u:ℤ)*D*D/941),by rw[RW];linarith [YL ((u:ℤ)*D*D) 941]⟩
   rcases h1 with ⟨q,hq⟩
   refine⟨-A*q-(u:ℤ)*B*8469*D-9*(u:ℤ)*(v:ℤ),?_⟩
   dsimp[ap];linear_combination -A*hq-(u:ℤ)*D*DC
  let bp:ℤ:=B+((u:ℤ)*D-ap*(v:ℤ))/941;have tM:941*bp=941*B+(u:ℤ)*D-ap*(v:ℤ):=by dsimp[bp];omega
  let QH:Ji (e6) ℤ:=⟨KU ![![ap,bp],![7969329,dp]],by
   simp only[Kf]
   have:941*(ap*dp-bp*7969329)=941:=by dsimp[ap,dp] at tM ⊢;linear_combination 941*DC-7969329*tM
   omega⟩
  have fU:T u*JI ℝ (FZ d) =JI ℝ QH*T v:=by
   have bD:(941:ℝ)*bp=941*B+u*D-ap*v:=by exact_mod_cast tM
   apply V9;ext i j
   simp only[YK,Ky,Z6,T,DN,Fh];fin_cases i<;>fin_cases j
   · simp[QH,ap,A,hC];ring
   · dsimp only[QH,ap,A,B,D] at bD ⊢
     simp only[VK,KZ,V7];push_cast at bD ⊢
     linarith [show (941:ℝ)*((u:ℝ)/941*(FZ d).1 1 1)=(u:ℝ)*(FZ d).1 1 1 by
      ring,show (941:ℝ)*(((FZ d).1 0 0+8469*(u:ℝ))*((v:ℝ)/941)) =
      ((FZ d).1 0 0+8469*(u:ℝ))*(v:ℝ) by ring]
   · simp[QH,hC]
   · simp[QH,dp,D];ring
  have mA:QH*(FZ d)⁻¹∈VM 8469:=by
   have Hn:((FZ d)⁻¹).1=KU ![![D,-B],![-7969329,A]]:=by
    have hm:(FZ d).1*KU ![![D,-B],![-7969329,A]]=1:=by
     ext i j;fin_cases i<;>fin_cases j <;>
      simp[Ky,A,B,D,hC]<;>linarith
    exact Hw (FZ d) _ hm
   refine Dj _ ?_ ?_ ?_
   · change (8469:ℤ)∣1-(QH.1*((FZ d)⁻¹).1) 0 0
     rw[Hn];simp only[QH,Ky,Z6,VK,KZ,V7,ap];exact⟨-(u:ℤ)*D+941*(bp-B),by linear_combination -DC⟩
   · change (8469:ℤ)∣1-(QH.1*((FZ d)⁻¹).1) 1 1
     rw[Hn];simp only[QH,Ky,Z6,VK,KZ,V7,dp];exact⟨(v:ℤ)*A,by linear_combination -DC⟩
   · change (8469:ℤ)∣(QH.1*((FZ d)⁻¹).1) 1 0
     rw[Hn];simp only[QH,Ky,Z6,VK,KZ,V7];exact⟨941*(D-dp),by ring⟩
  have hgs:(g:UpperHalfPlane->ℂ)∣[(2:ℤ)] QH=(g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d:=by
   have:=aT (· ∣[(2:ℤ)] FZ d) (AU _ mA)
   simpa[←K3] using this
  change ((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u)∣[(2:ℤ)] JI ℝ (FZ d)=_
  rw[←K3,fU,K3];exact aT (· ∣[(2:ℤ)] T v) hgs
 let ft8:Fintype (ZMod 8469)ˣ:=UB _;let S8:Finset (ZMod 8469)ˣ:=ft8.elems
 have c9:∀x:(ZMod 8469)ˣ,x∈S8:=ft8.complete
 let W:ℂ:=(S8.card:ℂ)⁻¹;let QN:ZMod 8469->ℂ:=λx=>χ (x.val:aI)
 have hχ8_int:∀m:ℤ,QN (m:ZMod 8469)=χ (m:aI):=λm=>by
  dsimp[QN];congr 1;have AF:=Jc m (by norm_num:(8469:ℤ)≠0)
  have Mm:(m%8469).toNat<8469 :=(Zg AF).mpr (Ju m (by norm_num))
  have gO:((m:ZMod 8469).val:ℤ)=m%8469:=by
   have RK:(m:ZMod 8469)=((m%8469).toNat:ZMod 8469):=by
    rw[←ZMod.intCast_mod m 8469,←JO];exact aT Int.cast (Jh AF).symm
   rw[RK,Jr Mm,Jh AF]
  rw[show ((m:ZMod 8469).val:aI)=(((m:ZMod 8469).val:ℤ):aI) by simp,gO,←sub_eq_zero,←Z2,J1]
  exact⟨-9*(m/8469),by have:=YL m 8469;omega⟩
 have hχ8_mul:∀x y:ZMod 8469,QN (x*y)=QN x*QN y:=λx y=>by
  have h1:=hχ8_int ((x.val:ℤ)*(y.val:ℤ))
  have h2:(((x.val:ℤ)*(y.val:ℤ):ℤ):ZMod 8469)=x*y:=by rw[Kq,JO,JO,Je,Je]
  rw[h2,Kq,map_mul,←hχ8_int,←hχ8_int] at h1;simpa only[JO,Je] using h1
 let g1:UpperHalfPlane->ℂ:=λz =>
  W*∑d∈S8,(QN d.1)^2*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d) z
 have DI:∀ γ:Ji (e6) ℤ,(8469:ℤ)∣γ.1 1 0->g1∣[(2:ℤ)] γ=((χ (γ.1 1 1:aI))⁻¹^2)•g1:=by
  intro γ Qc;have k8:IsUnit ((γ.1 1 1:ℤ):ZMod 8469):=by
   have DC:=KY γ.1;rw[γ.2] at DC;rcases Qc with ⟨q,hq⟩
   refine XW (γ.1 0 0:ZMod 8469) ?_
   rw[←Kq,show γ.1 1 1*γ.1 0 0=1+8469*(γ.1 0 1*q) by
    rw[hq] at DC;linear_combination -DC]
   have h80:((8469:ℤ):ZMod 8469)=0 :=(J1 8469 8469).mpr (eX _);rw[Uk,Vr,Kq,h80,zero_mul,add_zero]
  rcases k8 with ⟨u',q9⟩
  have Hr:∀d:(ZMod 8469)ˣ,((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)∣[(2:ℤ)] γ =
    (g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ (d*u'):=λd=>by
   let QI:=FZ d;let QJ:=FZ (d*u');have h1C:=(S4 d).1;have h1D:=(S4 d).2
   have h2C:=(S4 (d*u')).1;have h2D:=(S4 (d*u')).2;have Ec:QJ.1 0 0*QJ.1 1 1-QJ.1 0 1*7969329=1:=by
    have:=KY QJ.1;rw[QJ.2,h2C] at this;exact this.symm
   have jB:(QJ⁻¹).1=KU ![![QJ.1 1 1,-QJ.1 0 1],![-7969329,QJ.1 0 0]]:=by
    have hm:QJ.1*KU ![![QJ.1 1 1,-QJ.1 0 1],![-7969329,QJ.1 0 0]]=1:=by
     ext i j;fin_cases i<;>fin_cases j<;>simp[Ky,QJ,h2C]<;>dsimp[QJ] at Ec<;>linarith
    exact Hw QJ _ hm
   have Rr:QI*γ*QJ⁻¹∈VM 8469:=by
    let M3:=QI*γ*QJ⁻¹;have hDd:(8469:ℤ)∣QI.1 1 1*γ.1 1 1-QJ.1 1 1:=by
     refine(J1 _ 8469).mp ?_;rw[Z2,Kq]
     dsimp only[QI,QJ];rw[h1D,←q9,h2D,YK,sub_self]
    rcases Qc with ⟨qc,xG⟩;rcases hDd with ⟨qd,gJ⟩
    have mF:(8469:ℤ)∣M3.1 1 0:=by
     change (8469:ℤ)∣(QI.1*γ.1*(QJ⁻¹).1) 1 0;rw[jB];simp only[Ky,Z6,VK,KZ,V7,QI,h1C,xG]
     exact⟨(941*γ.1 0 0+QI.1 1 1*qc)*QJ.1 1 1 - 941*(7969329*γ.1 0 1+QI.1 1 1*γ.1 1 1),by ring⟩
    have jJ:(8469:ℤ)∣1-M3.1 1 1:=by
     change (8469:ℤ)∣1-(QI.1*γ.1*(QJ⁻¹).1) 1 1;rw[jB];simp only[Ky,Z6,VK,KZ,V7,QI,h1C,xG]
     exact⟨(941*γ.1 0 0+QI.1 1 1*qc)*QJ.1 0 1 - (941*γ.1 0 1+qd)*QJ.1 0 0-941*QJ.1 0 1,
      by dsimp[QI,QJ] at Ec gJ ⊢;linear_combination -Ec-(FZ (d*u')).1 0 0*gJ⟩
    have EM:(8469:ℤ)∣1-M3.1 0 0:=by
     have yO:=KY M3.1;rw[M3.2] at yO;rcases mF with ⟨r1,TW⟩;rcases jJ with ⟨r2,Am⟩
     have jV:(8469:ℤ)∣(1-M3.1 0 0)*M3.1 1 1 :=
      ⟨-r2-M3.1 0 1*r1,by rw[TW] at yO;linear_combination yO-Am⟩
     exact(show aP (8469:ℤ) (M3.1 1 1) from⟨r2,1,by linarith⟩).dvd_of_dvd_mul_right jV
    exact Dj _ EM jJ mF
   rw[←K3]
   have:=aT (· ∣[(2:ℤ)] QJ) (AU _ Rr)
   simpa[←K3] using this
  have hχu_nz:QN u'.1≠0:=by
   have:QN u'.1*QN (u'⁻¹).1=1:=by rw[←hχ8_mul,VY];dsimp[QN];simp
   exact left_ne_zero_of_mul_eq_one this
  ext z
  have HZ:(g1∣[(2:ℤ)] γ) z =
    W*∑d∈S8,(QN d.1)^2*(((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)∣[(2:ℤ)] γ) z:=by
   simp[g1,JB,Jx,J6,mul_assoc]
  rw[HZ];simp_rw[Hr];change _=(χ (γ.1 1 1:aI))⁻¹^2*(W*∑d2∈S8,_);rw[←hχ8_int,←q9,←mul_left_comm W,J6]
  have hse:(∑x∈S8,QN x.1^2*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ (x*u')) z) =
    ∑d2∈S8,(QN u'.1)⁻¹^2*(QN d2.1^2*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d2) z) :=
   Kd (s:=S8) (t:=S8) (λx _=>x*u') (λ_ _=>c9 _) (λa _ b _ h=>mul_right_cancel h)
    (λb _=>⟨b*u'⁻¹,c9 _,by simp⟩)
    (λd _=>by
     rw[YK,hχ8_mul,mul_pow]
     have:(QN u'.1)⁻¹^2*(QN d.1^2*QN u'.1^2)=QN d.1^2:=by field_simp
     rw[←mul_assoc,this])
  rw[←J6,hse,←J6]
 have Ft:Jq (g1∘QV) 1:=by
  let QK:Ji (e6) ℤ :=⟨KU ![![1,1],![0,1]],by simp[Kf]⟩
  have d5:g1∣[(2:ℤ)] QK=g1:=by simpa[QK] using DI QK (by simp[QK])
  intro w;by_cases hw:0<w.im
  · have Nd:0<(w+((1:ℝ):ℂ)).im:=by simp[hw]
    change g1 (QV (w+((1:ℝ):ℂ)))=g1 (QV w);rw[Jj hw,Jj Nd];have hz:=congrFun d5 ⟨w,hw⟩
    have M5:QK•(⟨w,hw⟩:UpperHalfPlane)=⟨w+((1:ℝ):ℂ),Nd⟩:=by ext;rw[K7];simp[QK]
    have Lv:JR QK (⟨w,hw⟩:UpperHalfPlane)=1:=by rw[MC];simp[QK]
    rw[JB,M5,Lv] at hz;simpa using hz
  · have Nd:¬ 0<(w+((1:ℝ):ℂ)).im:=by simpa using hw
    change g1 (QV (w+((1:ℝ):ℂ)))=g1 (QV w);rw[Jw (le_of_not_gt Nd),Jw (le_of_not_gt hw)]
 have PJ:MDiff g1:=by
  have:∀s:Finset (ZMod 8469)ˣ,
    MDiff (λz:UpperHalfPlane=>∑d∈s,(QN d.1)^2*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d) z):=by
   intro s;induction s using KL with
   | empty=>exact e3
   | @insert a s has ih =>
     simp_rw[K5 has];exact(mdifferentiable_const.mul (Fk.slash 2 _)).add ih
  exact mdifferentiable_const.mul (this S8)
 have Hg:∀ δ:Ji (e6) ℤ,QZ (g1∣[(2:ℤ)] δ):=fun δ=>by
  have SS:g1∣[(2:ℤ)] δ=λz =>
    W*∑d∈S8,(QN d.1)^2*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] (FZ d*δ)) z:=by
   ext z
   have h1:(g1∣[(2:ℤ)] δ) z =W*∑d∈S8,QN d.1^2*(((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)∣[(2:ℤ)] δ) z:=by
    simp only[g1,JB,Jx,J6,mul_assoc]
   rw[h1];refine aT (W * ·) (QT rfl λd _=>?_)
   have M5:((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)∣[(2:ℤ)] δ =
     (g:UpperHalfPlane->ℂ)∣[(2:ℤ)] (FZ d*δ):=(K3 _ _ _ _).symm
   exact aT (QN d.1^2 * ·) (congrFun M5 z)
  rw[SS]
  have:∀s:Finset (ZMod 8469)ˣ,QZ
    (λz:UpperHalfPlane=>∑d∈s,(QN d.1)^2*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] (FZ d*δ)) z):=by
   intro s;induction s using KL with
   | empty=>exact(DJ 0)
   | @insert a s has ih =>
     simp_rw[K5 has];exact(Fj _ (L7 _)).add ih
  exact Fj _ (this S8)
 have FD:QZ g1:=by simpa using Hg 1
 have Sj:Q4 g1=(fE:UpperHalfPlane->ℂ):=by
  have hRd:∀d:(ZMod 8469)ˣ,(QN d.1)^2•Q4 ((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)=fE:=by
   intro d;let D:=(FZ d).1 1 1;have jQ:QN d.1=χ (D:aI):=by rw[←(S4 d).2,hχ8_int]
   have NC:(D:aI)≠0:=by
    intro h0
    have:IsUnit (d.1:ZMod 8469):=d.isUnit
    rcases (J1 D 941).mp h0 with ⟨q,hq⟩
    have DC:=KY (FZ d).1;dsimp only[D] at hq;rw[(FZ d).2,(S4 d).1,hq] at DC
    have:(941:ℤ)∣1:=⟨(FZ d).1 0 0*q-(FZ d).1 0 1*8469,by linear_combination DC⟩
    omega
   have yI:(fE:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d=fE :=fE.slash_action_eq' _ ⟨FZ d,by
     change ((FZ d).1 1 0:ZMod 7969329)=0;rw[(S4 d).1]
     exact(J1 7969329 7969329).mpr (eX _),rfl⟩
   have kJ:(Q4 g)∣[(2:ℤ)] FZ d=fE:=by rw[cC,yI]
   ext z;rw[←kJ];dsimp only[Vf,smul_eq_mul,Q4];by_cases Qm:χ=1
   · have HZ:((DS χ g)∣[(2:ℤ)] FZ d) z =((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d) z -
        (941:ℂ)⁻¹*∑u∈QS 941,(((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u)∣[(2:ℤ)] FZ d) z:=by
      simp only[JB,FF Qm,T,sub_mul,Jx,mul_assoc]
     rw[HZ,FF Qm,jQ,Qm,Xb (isUnit_iff_ne_zero.mpr NC),one_pow,one_mul]
     refine aT (_-(941:ℂ)⁻¹ * ·) ?_
     simp_rw[Lc d];symm
     refine Kd (λu _=>((u:ℤ)*D*D%941).toNat) (λu _=>QW.mpr ((Zg (Jc _ (by norm_num))).mpr
       (Ju _ (by norm_num))))
      (λu1 N5 u2 Ss h=>by
       have he:((u1:aI)*(D:aI)*(D:aI)) =(u2:aI)*D*D:=by
        have h1:(((u1:ℤ)*D*D%941).toNat:aI)=(u1:aI)*D*D:=by rw[F8];simp only[Kq,JO]
        have h2:(((u2:ℤ)*D*D%941).toNat:aI)=(u2:aI)*D*D:=by rw[F8];simp only[Kq,JO]
        rw[←h1,←h2,h]
       exact Fo (QW.mp N5) (QW.mp Ss) (aX NC (aX NC he)))
      (λv hv=>by
       let z0:aI:=(v:aI)*(D:aI)⁻¹*(D:aI)⁻¹
       refine⟨z0.val,QW.mpr z0.val_lt,Fo ((Zg (Jc _ (by norm_num))).mpr (Ju _ (by norm_num)))
        (QW.mp hv) ?_⟩
       rw[F8];simp only[Kq,JO,Je];dsimp only[z0];field_simp)
      (λ_ _=>rfl)
   · have HZ:((DS χ g)∣[(2:ℤ)] FZ d) z =QM⁻¹*∑u∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (u:aI)) *
         (((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] T u)∣[(2:ℤ)] FZ d) z:=by
      simp only[JB,FN Qm,T,QM,Jx,mul_assoc]
     rw[HZ,FN Qm,jQ];change (χ (D:aI))^2*(QM⁻¹*_)=QM⁻¹*_
     rw[mul_left_comm _ QM⁻¹,J6];refine aT (QM⁻¹ * ·) ?_
     simp_rw[Lc d];symm
     refine Kd (λu _=>((u:ℤ)*D*D%941).toNat) (λu hu=>by
       have q9:=Jy.mp hu
       have Mm:((u:ℤ)*D*D%941).toNat<941 :=(Zg (Jc _ (by norm_num))).mpr (Ju _ (by norm_num))
       have CC:((u:ℤ)*D*D%941).toNat≠0:=λh0=>by
        have:(u:aI)*D*D=0:=by
         have hc:(((u:ℤ)*D*D%941).toNat:aI)=(u:aI)*D*D:=by rw[F8];simp only[Kq,JO]
         rw[←hc,h0];simp
        have MH:(u:aI)≠0:=by rw[Ne,Jn];omega
        exact aY (aY MH NC) NC this
       exact Jy.mpr ⟨JJ CC,by omega⟩)
      (λu1 N5 u2 Ss h=>by
       have h1:=Jy.mp N5;have h2:=Jy.mp Ss;have he:(u1:aI)*D*D=(u2:aI)*D*D:=by
        have hc:∀u:ℕ,(((u:ℤ)*D*D%941).toNat:aI)=(u:aI)*D*D:=λu=>by
         rw[F8];simp only[Kq,JO]
        rw[←hc u1,←hc u2,h]
       have:=aT ZS (aX NC (aX NC he))
       rwa[Jr (by omega),Jr (by omega)] at this)
      (λv hv=>by
       have hv':=Jy.mp hv;let w:aI:=(v:aI)*(D:aI)⁻¹*(D:aI)⁻¹
       have hw:w≠0:=aY (aY (by rw[Ne,Jn];omega) (Q0i NC)) (Q0i NC)
       refine⟨w.val,Jy.mpr ⟨JJ (λh =>
         hw (by rw[←Je w,h];simp)),VR w.val_lt⟩,?_⟩
       have hc:(((w.val:ℤ)*D*D%941).toNat:aI)=(v:aI):=by
        rw[F8];simp only[Kq,JO,Je];dsimp[w];field_simp
       exact Fo ((Zg (Jc _ (by norm_num))).mpr (Ju _ (by norm_num))) (by omega) hc)
      (λu _=>by
       have hD1:χ (D:aI)*starRingEnd ℂ (χ (D:aI))=1:=by
        rcases Fr χ Qm with ⟨hn,_⟩
        rw[YG]
        have:=hn (D:aI).val (Jy.mpr ⟨JJ (λh =>
         NC (by rw[←Je (D:aI),h];simp)),
         VR (Yj _)⟩)
        rw[Je] at this;exact_mod_cast this
       have hcv:((((u:ℤ)*D*D%941).toNat:ℕ):aI)=(u:aI)*D*D:=by rw[F8];simp only[Kq,JO]
       rw[hcv,map_mul,map_mul,map_mul,map_mul];dsimp only[D] at hD1 ⊢
       set Fz:ℂ:=(((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)∣[(2:ℤ)]
        T ((u:ℤ)*(FZ d).1 1 1*(FZ d).1 1 1%941).toNat) z
       set cD:ℂ:=χ ((FZ d).1 1 1:aI);set cDs:ℂ:=starRingEnd ℂ cD;set cUs:ℂ:=starRingEnd ℂ (χ (u:aI))
       calc cUs*Fz=cUs*(1:ℂ)^2*Fz:=by ring
         _=cUs*(cD*cDs)^2*Fz:=by rw[←hD1]
         _=cD^2*(cUs*cDs*cDs*Fz):=by ring)
  have wK:∀z:UpperHalfPlane,Q4 g1 z =
    W*∑d∈S8,(QN d.1)^2*Q4 ((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d) z:=by
   intro z;dsimp only[Q4]
   have mI:∀u:ℕ,(g1∣[(2:ℤ)] T u) z =W*∑d∈S8,(QN d.1)^2 *
      (((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)∣[(2:ℤ)] T u) z:=λu=>by
    have Ch:0<(T u).det.val:=by simp[T,J8]
    change ((λw=>W*∑d∈S8,(QN d.1)^2*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d) w)∣[(2:ℤ)] T u) z=_
    simp only[ZC,UpperHalfPlane.σ,if_pos Ch,Yg,Jx,J6,mul_assoc]
   by_cases Qm:χ=1
   · rw[FF Qm];dsimp only[T] at mI;simp_rw[FF Qm,mI,←J6];dsimp only[g1]
     rw[show W*∑d∈S8,QN d.1^2*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d) z -
       (941:ℂ)⁻¹*(W*∑u∈QS 941,∑d∈S8,QN d.1^2*(((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)∣[(2:ℤ)] T u) z) =
       W*((∑d∈S8,QN d.1^2*((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d) z) -
        (941:ℂ)⁻¹*∑u∈QS 941,∑d∈S8,QN d.1^2*(((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)∣[(2:ℤ)] T u) z)
          by ring]
     rw[JX];simp only[mul_sub,GH]
     have kX:(941:ℂ)⁻¹*∑d∈S8,∑u∈QS 941,
        QN d.1^2*(((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)∣[(2:ℤ)] T u) z =
       ∑d∈S8,QN d.1^2*((941:ℂ)⁻¹*∑u∈QS 941,(((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)∣[(2:ℤ)] T u) z):=by
      rw[J6];refine QT rfl λd _=>?_
      simp_rw[←J6];ring
     dsimp only[T] at kX;rw[kX]
   · dsimp only[T] at mI;simp_rw[FN Qm,mI]
     change QM⁻¹*∑u∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (u:aI)) *(W*∑d∈S8,QN d.1^2 *
        (((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)∣[(2:ℤ)] T u) z) =
      W*∑d∈S8,QN d.1^2 *(QM⁻¹*∑u∈Jd (1:ℕ) 940,starRingEnd ℂ (χ (u:aI)) *
        (((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d)∣[(2:ℤ)] T u) z)
     simp_rw[J6];rw[JX];exact QT rfl λd _=>QT rfl λu _=>by ring
  ext z;rw[wK z]
  have:∀d:(ZMod 8469)ˣ,(QN d.1)^2*Q4 ((g:UpperHalfPlane->ℂ)∣[(2:ℤ)] FZ d) z=fE z :=
   λd=>congrFun (hRd d) z
  have lU:S8.card≠0:=Finset.card_ne_zero.mpr ⟨1,c9 1⟩
  simp_rw[this];rw[JC,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ (Jp.mpr lU),one_mul]
 have Mt:=Nb χ g1 Ft PJ FD Sj;exact NQ χ g1 DI Ft PJ Hg Sj Mt
end
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207238.main) := by
 intro AK;exact D3 (AK PP 7969329 fE 941 PE Mi Nn Py (by norm_num) ⟨9,by norm_num⟩ FV RQ Dz.symm)
