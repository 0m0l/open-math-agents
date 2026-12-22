import OMAStatements.S_erdos_796
import Mathlib
open Finset renaming Icc->K,card->Ť,card_le_card_of_injOn->ą,mem_coe->Ķ,sum_le_sum->Ë,sum_mul->iM,disjoint_left->Ê,card_biUnion->ã,card_image_of_injective->í,sum_congr->Ã,sum_biUnion->kB,sum_const->đ,card_image_of_injOn->ě,offDiag_card->œ,sum_add_distrib->à,card_bij->jh,card_product->ļ,max'_mem->ji,max'_le_iff->Ś,not_nonempty_iff_eq_empty->Ĉ,range->P,sum_range_succ->ż,le_max'->Ŕ,sum_le_sum_of_subset_of_nonneg->æ,mul_sum->ā,sum_empty->k0,Ico->ø,card_empty->jA,card_biUnion_le->ŗ,card_range->kO,induction_on->kp,sum_insert->è,biUnion_insert->ka,card_filter_add_card_filter_not->ŕ,Ioc->y,card_union_of_disjoint->ó,sum_filter->Ĺ,sum_nonneg->ũ,sum_range_succ'->j1,sum_nbij->lq,single_le_sum->ki,sum_union->k2,sum_div->ju,sum_sub_distrib->ĺ,mem_filter->c,mem_range->ē,mem_Icc->R,mem_Ioc->Ų,mem_insert->ė,sum_fiberwise_of_maps_to->Ů,card_eq_sum_ones->ų,mem_product->iA,sum_eq_zero->kD,sum_bij->iO,abs_sum_le_sum_abs->Š,card_filter_le->Ř,filter_subset->jK,card_insert_of_notMem->ô,card_insert_le->ko,card_image_le->lM,card_le_two->l1
open Real renaming log->Q,log_pos->v,exp->E,exp_one_gt_d9->kA,exp_add->č,log_le_iff_le_exp->iL,sqrt->J,log_sqrt->ir,log_le_sub_one_of_pos->Õ,mul_self_sqrt->õ,sq_sqrt->Ğ,one_le_rpow->jM,sqrt_eq_rpow->s,rpow_add->f,rpow_one->ı,rpow_le_rpow->ć,rpow_natCast->ÿ,rpow_mul->Ā,rpow_pos_of_pos->ĭ,exp_pos->Ô,le_log_iff_exp_le->Ŗ,log_le_log->d,sqrt_nonneg->ê,log_nonneg->î,log_div->Ď,rpow_le_rpow_of_exponent_le->Ú,div_rpow->jG,le_sqrt_of_sq_le->Ĥ,log_pow->ë,sqrt_lt'->lF,le_sqrt->jn,sqrt_le_sqrt->Ħ,sqrt_mul->lG,sqrt_div->lH,rpow_neg->ģ,rpow_neg_one->kP,log_mul->jo,rpow_nonneg -> r,continuousAt_log->iW,mul_rpow->lI,rpow_sub_one->kQ,dist_eq->j2,exp_one_lt_d9->iB,log_one->lP,tendsto_sqrt_atTop->jQ,norm_of_nonneg->Æ,norm_eq_abs->å,measurable_log->kr,log_le_rpow_div->jb,log_two_lt_d9->iE,rpow_zero->ib,pi->L,pi_ne_zero->Ż,rpow_def_of_pos->ū,exp_zero->Ň,exp_neg->ij,exp_log->j3,log_nonpos->ls,one_rpow->jH,log_exp->Ź,log_lt_log->ly,arctan->C,arctan_neg->ţ,arctan_inv_of_pos->ź,add_one_le_exp->ip,exp_nat_mul->i6,exp_monotone->jE,log_lt_sub_one_of_pos->jx,hasDerivAt_exp->iq,hasDerivAt_arctan->j8
open Nat renaming primeCounting->e,Prime -> o,primeCounting'->iz,count_eq_card_filter_range->ŀ,le_of_lt_succ->kN,lt_succ_of_le->Ė,floor_natCast->Į,prime_dvd_prime_iff_eq->É,eq_of_mul_eq_mul_left->Ð,le_of_dvd->ý,mul_div_le->ŉ,mul_lt_mul''->kZ,mul_le_mul_left->û,mul_div_cancel_left->Í,mul_pos->jz,mul_div_cancel'->Ì,mul_le_mul_right->Ć,div_pos->į,div_le_self->Ĳ,mul_sub_one->ix,add_le_add_left->ik,cast_sum->ig,sub_le->Ł,cast_nonneg->Ï,pos_of_ne_zero->ö,cast_mul->ĸ,prime_of_mem_primeFactors->Ó,dvd_of_mem_primeFactors->Ċ,strong_induction_on->jN,div_lt_self->ll,pow_le_pow_right->hG,mul_le_mul->ä,le_self_pow->Ţ,cast_zero->jF,cast_one->Ŷ,le_induction->k1,log->M,log_mono_right->Ĵ,lt_pow_succ_log_self->Ù,pow_log_le_self->Ü,card_Ico->jm,div_mul_cancel->ù,cast_ofNat->ke,le_div_iff_mul_le->z,cast_pow->lN,le_mul_of_pos_left->jZ,mem_primeFactors->kg,mul_ne_zero->Ģ,eq_of_mul_eq_mul_right->ś,sqrt->V,sqrt_le->Ę,div_mul_le_self->il,lt_succ_sqrt->ű,eq_sub_of_add_eq->ť,mul_div_cancel->jt,card_Icc->Ŧ,add_sub_cancel->ł,sub_one_lt_floor->Ŋ,floor_le->ĳ,le_floor->ŧ,floor_mono->kh,pow_lt_pow_right->Ũ,sSup_mem->lO,floor->i4,le_sqrt->lV,lt_floor_add_one->ŋ,lt_div_mul_add->kC,div_lt_iff_lt_mul->iV,div_le_div_left->kq,le_succ->lW,cast_add->jq,monotone_primeCounting->Ē,cast_sub->iN,mod_lt->l4,div_add_mod->ln,sqrt_le_self->jO,sqrt_le_sqrt->jP,lt_of_not_le->k3,Coprime->lb,measurable_floor->ja,eq_zero_or_pos->jv
open Chebyshev renaming pi_le_log4_mul_div->lk,psi->U,psi_le->k6,psi_nonneg->jf,theta->t,theta_le_psi->j7,psi_sub_theta_le->lC,primeCounting_sub_theta_div_log_isBigO->š,psi_sub_theta_le_mul_sqrt->iw,theta_le_log4_mul_x->lj
open Or renaming inl->jY,inr->i3
open False renaming elim->ř
open Prod renaming ext->ġ,snd->mj
open Set renaming PairwiseDisjoint->ï,InjOn->mc,uIcc->Z,uIoc->ml,uIoc_of_le->Ŝ,mem_Ioc->ld,Icc->ğ,uIcc_of_le->ì,Iic_union_Ioi->jC,Iic_disjoint_Ioi->kk,EqOn->k7,indicator_of_mem->jd,indicator_of_notMem->iI,countable_empty->kt,uIoc_subset_uIcc->km,mem_singleton_iff->ľ,mem_ofPred_eq->kV,mem_image->lL,mem_prod->lQ,mem_Icc->lY,left_mem_uIcc->iS,right_mem_uIcc->iH,Ioi->u,sdiff_subset->jW,univ->l0,Ici->kX
open Function renaming Injective->l3,comp_apply->jk,comp->i8,update->mi,update_of_ne->iX
open Summable renaming of_nonneg_of_le->iu,tsum_le_tsum->lT,of_norm_bounded->lJ,tsum_sub->ma,sub->mn
open Metric renaming tendsto_atTop->ia,ball->m,mem_ball->ú,ball_mem_nhds->ħ,mem_ball_self->Ŭ,closedBall->S,mem_closedBall->Ø,ball_subset_closedBall->Û,sphere->iv,mem_sphere->ž,sphere_subset_closedBall->ü,isOpen_ball->iF,isBounded_ball->kd,mem_closedBall_self->Ý,closedBall_subset_closedBall->þ
open ArithmeticFunction renaming LSeries_vonMangoldt_eq_deriv_riemannZeta_div->ķ,vonMangoldt_nonneg->Ä,LSeriesSummable_vonMangoldt->Þ,LSeries_zeta_eq_riemannZeta->ĉ,LSeries_zeta_eq->kI,zeta_apply->ŏ,moebius->ie,moebius_apply_of_squarefree->jI,LSeries_zeta_mul_Lseries_moebius->jr
open ZMod renaming isUnit_iff_coprime->jR
open MulChar renaming one_apply->jB,map_nonunit->ů,mul_apply->l9
open LSeries renaming term_zero->kR,term_of_ne_zero->ő,term->p
open Complex renaming norm_real->È,norm_natCast_cpow_of_pos->x,cpow_def_of_ne_zero->Ö,ofReal_log->Ġ,cpow_sub->jS,cpow_one->i5,norm_cpow_eq_rpow_re_of_pos->â,abs_re_le_norm->k,sub_re->Ļ,continuous_re->ĥ,cpow_neg->k5,re->j,ofReal_one->iD,one_cpow->jT,normSq->h,normSq_eq_norm_sq->Ĝ,normSq_apply->Ū,mul_re->Ĕ,cpow_add->jU,reCLM_apply->Ľ,ofReal_natCast->Ĭ,ofReal_cpow->Ă,ofReal_inv->kE,re_ofReal_mul->Ž,zero_re->jj,ofReal_div->ŷ,ofReal_re->é,log->kj,ofReal_sub->l5,ofReal_exp->l6,norm_exp_ofReal_mul_I->jc,exp_add->iy,ofReal_zero->ks,exp_zero->k8,real_smul->mb,ofReal_mul->ń,re_sum->mm,ofReal_sum->kG,add_re->Ō,exp_sub->mf,borelCaratheodory_zero->k9,differentiableOn_dslope->ō,exp_two_pi_mul_I->lK,norm_conj->kS,circleIntegral_eq_zero_of_differentiable_on_off_countable->iJ,circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable->ſ,exp_ne_zero->ku,exp_conj->md,conj_ofReal->kv,conj_I->lA,exp_neg->lu,conj_conj->jD,conjCLE_apply->lU,add_conj->me,I_ne_zero->kU,norm_ofNat->jw,norm_I->iQ,normSq_ofReal->kb,normSq_sub->kH,normSq_conj->l2,conj_re->lv,inv_re->lB,div_ofReal_re->kc,norm_le_of_forall_mem_frontier_norm_le->ŭ,norm_exp->ð,neg_re->iG,one_re->iR,ext->ŵ,im->n,mul_im->Ŵ,one_im->ŝ,norm_natCast->lX,abs_im_le_norm->á,sub_im->Ő,norm_le_abs_re_add_abs_im->iK,ofReal_im->be,ofRealCLM_apply->jV,I_re->j5,I_im->j6,I_sq->kn,cpow_natCast->lZ,mem_reProdIm->Ě,integral_boundary_rect_eq_zero_of_differentiableOn->ĕ,add_im->iT,exp->q,hasDerivAt_exp->lS,sq_norm->mh,differentiableOn_update_limUnder_of_isLittleO->jl
open Measurable renaming comp->lr,ite->lD
open intervalIntegral renaming integral_congr_ae->iC,integral_const_mul->Ç,integral_eq_sub_of_hasDerivAt->Å,integral_add_adjacent_intervals->Ñ,integral_congr->Ò,integral_of_le->iU,integral_ofReal->iP,integral_mono_on->Ą,integral_neg->lh,integral_add->ç,integral_sub->ę,integral_const->ċ,norm_integral_le_integral_norm->İ,hasDerivAt_integral_of_dominated_loc_of_deriv_le->ĵ,norm_integral_le_of_norm_le_const->Ş,norm_integral_le_of_norm_le->ß
open ContinuousOn renaming cexp->l8,mul->k4,circleIntegrable->je
open DifferentiableOn renaming analyticOnNhd->Ń
open DirichletCharacter renaming LFunction->ď,LFunction_modOne_eq->ic,differentiableAt_LFunction->jL,LFunction_ne_zero_of_one_le_re->jy
open FourierTransform renaming fourier->ņ
open MeasureTheory renaming integral_neg_eq_self->kF,integral_Ici_eq_integral_Ioi->j4,setIntegral_union->cl,tendsto_integral_of_dominated_convergence->jg,integral_finsetSum->kW,setIntegral_indicator->ky,integral_const_mul->ī,setIntegral_congr_set->kz,integral_sub->jJ,ae_iff->l7,ae_restrict_iff'->i7,IntegrableOn->ò,ae_restrict_of_forall_mem->ĝ,AEStronglyMeasurable->Ĩ,Integrable->ş,setIntegral_congr_fun->Ŀ,setIntegral_univ->la,integral_congr_ae->kY,integral_indicator->kK,integrableOn_const->kL,integral_mono_of_nonneg->jX,norm_integral_le_integral_norm->Ņ,setIntegral_mono_on->Ű,integral_neg->j9,setIntegral_nonneg->kM,ae_restrict_mem->Œ
open Neg renaming neg->mo
open circleIntegral renaming integral_sub->lz,integral_congr->lf
open ContinuousLinearEquiv renaming coe_coe->lg
open Pi renaming mul_apply->kT
open Filter renaming eventually_gt_atTop->ň,eventually_atTop->js,Tendsto->X,atTop->H,eventually_ge_atTop->Â,tendsto_add_atTop_nat->iZ,tendsto_id->kJ
open List renaming map_cons->i9,prod_cons->kl,mem_cons_self->Ÿ,mem_cons_of_mem->Ŏ,sum_cons->kx,sum_nonneg->lx
open HasDerivAt renaming comp->mg
open Asymptotics renaming isBigO_iff->lR,isLittleO_iff->lE
open Continuous renaming continuousOn->ñ,aestronglyMeasurable->Č,measurable->iY
noncomputable abbrev l:=Finset
noncomputable abbrev i {α : Type*} [Mul α] [Zero α] [Preorder α] {a b c : α} [PosMulMono α] (h : b <= c) (ha : 0 <= a) : a * b <= a * c := mul_le_mul_of_nonneg_left h ha
noncomputable abbrev Á {G₀ : Type*} [GroupWithZero G₀] [PartialOrder G₀] [MulPosReflectLT G₀] {a b c : G₀} (h : a <= b) (hc : 0 <= c) : a / c <= b / c := div_le_div_of_nonneg_right h hc
noncomputable abbrev À {α : Type*} [Mul α] [Zero α] [Preorder α] {a b c : α} [MulPosMono α] (h : b <= c) (ha : 0 <= a) : b * a <= c * a := mul_le_mul_of_nonneg_right h ha
noncomputable abbrev O:=riemannZeta
noncomputable abbrev Y:=DirichletCharacter
noncomputable abbrev Đ:=LSeriesSummable
noncomputable abbrev ă:=AnalyticOnNhd
noncomputable abbrev Î:=DifferentiableOn
noncomputable abbrev N:=circleMap
noncomputable abbrev ĩ:=circleMap_mem_sphere
noncomputable abbrev Ī:=continuous_circleMap
noncomputable abbrev b:=starRingEnd
noncomputable abbrev a:=riemannZeta_ne_zero_of_one_le_re
abbrev D:=ℝ
abbrev A:=ℂ
section
namespace OMA.aD
open Filter OMA.S_erdos_796
open scoped Topology
def H1:Prop:=
 let compatible:(ℕ->l ℕ)->Prop:=fun U=>
   (∀j,U j⊆K 1 j)/\
     ∀i j m,((U i×ˢ U j).filter fun p=>p.1*p.2=m).card<=2
 let a3:ℕ->ℕ->ℕ:=fun n j=>
   ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j).card
 let G:ℕ->ℕ:=fun n=>
   sSup {s:ℕ | ∃U:ℕ->l ℕ,compatible U/\
     s=∑j∈K 1 n,a3 n j*(U j).card}
 X (fun n:ℕ=>((g 3 n:D)-(G n:D))/((n:D)/Q (n:D)))
   H (𝓝 0)
def H2:Prop:=
 let compatible:(ℕ->l ℕ)->Prop:=fun U=>
   (∀j,U j⊆K 1 j)/\
     ∀i j m,((U i×ˢ U j).filter fun p=>p.1*p.2=m).card<=2
 let a3:ℕ->ℕ->ℕ:=fun n j=>
   ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j).card
 let G:ℕ->ℕ:=fun n=>
   sSup {s:ℕ | ∃U:ℕ->l ℕ,compatible U/\
     s=∑j∈K 1 n,a3 n j*(U j).card}
 let B:ℕ->ℕ:=fun n=>
   ∑j∈K 1 n,a3 n j*(1+e j)
 X (fun n:ℕ=>(e n:D)/((n:D)/Q (n:D))) H (𝓝 1)->
   ∃Γ:D,X (fun n:ℕ=>((G n:D)-(B n:D))/((n:D)/Q (n:D)))
     H (𝓝 Γ)
def H3:Prop:=
 let a3:ℕ->ℕ->ℕ:=fun n j=>
   ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j).card
 let B:ℕ->ℕ:=fun n=>
   ∑j∈K 1 n,a3 n j*(1+e j)
 X (fun n:ℕ=>(e n:D)/((n:D)/Q (n:D))) H (𝓝 1)->
   ∃M:D,X (fun n:ℕ=>
       ((B n:D)-Q (Q (n:D))/Q (n:D)*(n:D))/
         ((n:D)/Q (n:D)))
     H (𝓝 (1+M))
def H4:Prop:=
 X (fun n:ℕ=>(e n:D)/((n:D)/Q (n:D))) H (𝓝 1)
theorem main:H1->H2->H3->H4->type_of%@OMA.S_erdos_796.main:=by
 intro h1 h2 h3 h4
 obtain⟨Γ,b3⟩:=h2 h4
 obtain⟨M,hM⟩:=h3 h4
 let c:D:=1+M+Γ
 let ε:ℕ->D:=fun n=>
   ((g 3 n:D)-Q (Q (n:D))/Q (n:D)*(n:D))/
     ((n:D)/Q (n:D))-c
 refine⟨c,ε, ?_, ?_⟩
 · have hsum:
       X (fun n:ℕ=>
           (((g 3 n:D)-
               ((sSup {s:ℕ | ∃U:ℕ->l ℕ,
                  ((∀j,U j⊆K 1 j)/\
                   ∀i j m,((U i×ˢ U j).filter fun p=>p.1*p.2=m).card<=2)/\
                  s=∑j∈K 1 n,
                   ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j).card*
                    (U j).card}:ℕ):D))/((n:D)/Q (n:D)))+
           ((((sSup {s:ℕ | ∃U:ℕ->l ℕ,
                  ((∀j,U j⊆K 1 j)/\
                   ∀i j m,((U i×ˢ U j).filter fun p=>p.1*p.2=m).card<=2)/\
                  s=∑j∈K 1 n,
                   ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j).card*
                    (U j).card}:ℕ):D)-
               ((∑j∈K 1 n,
                  ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j).card*
                   (1+e j):ℕ):D))/((n:D)/Q (n:D)))+
           ((((∑j∈K 1 n,
                  ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j).card*
                   (1+e j):ℕ):D)-
               Q (Q (n:D))/Q (n:D)*(n:D))/
             ((n:D)/Q (n:D))))
         H (𝓝 (0+Γ+(1+M))):=
     (h1.add b3).add hM
   have b2:X (fun n:ℕ=>
       ((g 3 n:D)-Q (Q (n:D))/Q (n:D)*(n:D))/
         ((n:D)/Q (n:D))) H (𝓝 c):=by
     have heq:0+Γ+(1+M)=c:=by dsimp [c];ring
     rw[heq]at hsum
     refine hsum.congr fun n=> ?_
     ring
   simpa[ε,sub_self]using b2.sub (tendsto_const_nhds (x:=c))
 · filter_upwards[Â 2]with n hn
   have aR:(0:D)<(n:D):=by positivity
   have ab:(0:D)<Q (n:D):=
     v (by exact_mod_cast(show 1<n by omega))
   have b1:((n:D)/Q (n:D))≠0:=
     div_ne_zero aR.ne' ab.ne'
   dsimp [ε]
   field_simp[b1]
   ring
end OMA.aD
end
section
namespace OMA.cp
open Filter Finset OMA.S_erdos_796
open scoped Topology Classical
private def compatible (U:ℕ->l ℕ):Prop:=
 (∀j,U j⊆K 1 j)/\
   ∀i j m,((U i×ˢ U j).filter fun p=>p.1*p.2=m).card<=2
private def a3 (n j:ℕ):ℕ:=
 ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j).card
private noncomputable def G (n:ℕ):ℕ:=
 sSup {s:ℕ | ∃U:ℕ->l ℕ,compatible U/\
   s=∑j∈K 1 n,a3 n j*(U j).card}
private def admissible (n:ℕ) (A:l ℕ):Prop:=
 A⊆K 1 n/\∀m:ℕ,(factorPairs A m).card<3
private def aF (n:ℕ):l ℕ:=
 (K 1 n).filter o
private lemma aH (n:ℕ):
   e n=(aF n).card:=by
 rw[e,iz,ŀ,aF]
 apply congrArg Ť
 ext p
 simp only[mem_filter,mem_range,mem_Icc]
 exact⟨fun⟨h1,hp⟩=>⟨⟨hp.one_lt.le,kN h1⟩,hp⟩,
        fun⟨⟨_,h2⟩,hp⟩=>⟨Ė h2,hp⟩⟩
private lemma bl (m:ℕ) (hm:2<= m):
   (e m:D)<=10*((m:D)/Q (m:D)):=by
 have ab:(0:D)<(m:D):=by positivity
 have b2:(1:D)<(m:D):=by exact_mod_cast(show 1< m by omega)
 have b1:0<Q (m:D):=v b2
 have h1:=lk b2
 rw[Į]at h1
 have bd:Q 4<=2:=by
   have:(4:D)<=E 2:=by
     have h:=kA
     have bR:E 2=E 1*E 1:=by rw[←č];norm_num
     nlinarith
   exact(iL (by norm_num)).mpr this
 have aR:Q (J (m:D))=Q (m:D)/2:=
   ir ab.le
 have b6:Q 4*(m:D)/Q (J (m:D))<=4*((m:D)/Q (m:D)):=by
   rw[aR]
   have heq:Q 4*(m:D)/(Q (m:D)/2)=2*Q 4*((m:D)/Q (m:D)):=by
     field_simp[b1.ne']
   rw[heq]
   have:0<=(m:D)/Q (m:D):=by positivity
   nlinarith
 have b7:J (m:D)<=6*((m:D)/Q (m:D)):=by
   rw[←mul_div_assoc,le_div_iff₀ b1]
   have b3:0<J (m:D):=Real.sqrt_pos.mpr ab
   have b5:Q (J (m:D))<=J (m:D):=by
     have:=Õ b3
     linarith
   have hmul:J (m:D)*J (m:D)=(m:D):=õ ab.le
   calc J (m:D)*Q (m:D)
       =2*(J (m:D)*Q (J (m:D))):=by rw[aR];ring
     _<=2*(J (m:D)*J (m:D)):=by gcongr
     _=2*(m:D):=by rw[hmul]
     _<=6*(m:D):=by linarith
 have b4:((e m:ℕ):D)<=Q 4*(m:D)/Q (J (m:D))+J (m:D):=h1
 linarith
private lemma aT {n aR ab u₁ u₂:ℕ}
   (b1:aR.Prime) (b7:ab.Prime) (b4:n<aR*aR) (b5:n<ab*ab)
   (eR:1<=u₁) (_hu₁:u₁<=n/aR) (f0:u₂<=n/ab) (heq:aR*u₁=ab*u₂):
   aR=ab/\u₁=u₂:=by
 have b2:aR∣ab*u₂:=⟨u₁,heq.symm⟩
 rcases b1.dvd_mul.mp b2 with h | h
 · have bd:aR=ab:=(É b1 b7).mp h
   subst bd
   exact⟨rfl,Ð b1.pos heq⟩
 · exfalso
   have b3:0<u₂:=by
     by_contra h0;push Not at h0
     have b6:u₂=0:=by omega
     rw[b6,mul_zero]at heq
     rcases mul_eq_zero.mp heq with h1 | h1
     · exact b1.ne_zero h1
     · omega
   have hle:aR<=u₂:=ý b3 h
   have c0:ab*u₂<=n:=by
     have:=ŉ n ab
     nlinarith
   have bR:aR*ab<=n:=by nlinarith
   have:n*n<(aR*ab)*(aR*ab):=by
     have:(aR*ab)*(aR*ab)=(aR*aR)*(ab*ab):=by ring
     rw[this]
     exact kZ b4 b5
   nlinarith
private lemma dI (n:ℕ) (U:ℕ->l ℕ) (hU:compatible U):
   let Qn:l ℕ:=(K 1 n).filter fun q=>q.Prime/\n<q*q
   let A:l ℕ:=Qn.biUnion fun q=>(U (n/q)).image (fun u=>q*u)
   ∀m:ℕ,(factorPairs A m).card<3:=by
 intro Qn A m
 by_contra fP;push Not at fP
 have fR:(factorPairs A m).Nonempty:=Finset.card_pos.mp (by omega)
 obtain⟨⟨fX,fY⟩,fD⟩:=fR
 have fk:=mem_filter.mp fD
 rcases mem_biUnion.mp (mem_product.mp fk.1).1 with⟨aR,fK,fI⟩
 rcases mem_image.mp fI with⟨u₁,fM,rfl⟩
 rcases mem_biUnion.mp (mem_product.mp fk.1).2 with⟨ab,fL,fJ⟩
 rcases mem_image.mp fJ with⟨u₂,fN,rfl⟩
 have b2:=mem_filter.mp fK;have b1:=mem_filter.mp fL
 have fb:=mem_Icc.mp (hU.1 (n/aR) fM);have fc:=mem_Icc.mp (hU.1 (n/ab) fN)
 have f1:∀{p q u:ℕ},p.Prime->n<p*p->q.Prime->n<q*q->1<=u->u<=n/q->¬(p∣u):=by
   intro p q u hp fS hq fT g4 fU fO
   have g2:p<=u:=ý (by omega) fO
   have g3:q*u<=n:=(û q fU).trans (ŉ n q)
   have hpq:p*q<=n:=by nlinarith
   have:n*n<(p*q)*(p*q):=by
     have:(p*q)*(p*q)=(p*p)*(q*q):=by ring
     rw[this];exact kZ fS fT
   nlinarith
 have fp:∀x∈factorPairs A m,
     ∃(p₁ p₂ b3 b5:ℕ),p₁∈Qn/\p₂∈Qn/\b3∈U (n/p₁)/\b5∈U (n/p₂)/\
       x=(p₁*b3,p₂*b5)/\((p₁=aR/\p₂=ab)\/(p₁=ab/\p₂=aR)):=by
   rintro⟨a,b⟩ hx
   have fv:=mem_filter.mp hx
   rcases mem_biUnion.mp (mem_product.mp fv.1).1 with⟨p₁,hp₁,ha⟩
   rcases mem_image.mp ha with⟨b3,f2,rfl⟩
   rcases mem_biUnion.mp (mem_product.mp fv.1).2 with⟨p₂,hp₂,hb⟩
   rcases mem_image.mp hb with⟨b5,f3,rfl⟩
   have b6:=mem_filter.mp hp₁;have b4:=mem_filter.mp hp₂
   have fe:(p₁*b3)*(p₂*b5)=(aR*u₁)*(ab*u₂):=fv.2.2.trans fk.2.2.symm
   have fB:p₁∣(aR*u₁)*(ab*u₂):=⟨b3*(p₂*b5),by linarith⟩
   have fC:p₁=aR\/p₁=ab:=by
     rcases b6.2.1.dvd_mul.mp fB with h | h
     · rcases b6.2.1.dvd_mul.mp h with h' | h'
       · exact jY ((É b6.2.1 b2.2.1).mp h')
       · exact ř (f1 b6.2.1 b6.2.2 b2.2.1 b2.2.2 fb.1 fb.2 h')
     · rcases b6.2.1.dvd_mul.mp h with h' | h'
       · exact i3 ((É b6.2.1 b1.2.1).mp h')
       · exact ř (f1 b6.2.1 b6.2.2 b1.2.1 b1.2.2 fc.1 fc.2 h')
   refine⟨p₁,p₂,b3,b5,hp₁,hp₂,f2,f3,rfl, ?_⟩
   rcases fC with rfl | rfl
   · left;refine⟨rfl, ?_⟩
     have fF:b3*(p₂*b5)=u₁*(ab*u₂):=
       Ð b6.2.1.pos (by linarith)
     have fq:p₂∣u₁*(ab*u₂):=⟨b3*b5,by linarith⟩
     rcases b4.2.1.dvd_mul.mp fq with h | h
     · exact ř (f1 b4.2.1 b4.2.2 b2.2.1 b2.2.2 fb.1 fb.2 h)
     · rcases b4.2.1.dvd_mul.mp h with h' | h'
       · exact(É b4.2.1 b1.2.1).mp h'
       · exact ř (f1 b4.2.1 b4.2.2 b1.2.1 b1.2.2 fc.1 fc.2 h')
   · right;refine⟨rfl, ?_⟩
     have fF:b3*(p₂*b5)=(aR*u₁)*u₂:=
       Ð b6.2.1.pos (by linarith)
     have fq:p₂∣(aR*u₁)*u₂:=⟨b3*b5,by linarith⟩
     rcases b4.2.1.dvd_mul.mp fq with h | h
     · rcases b4.2.1.dvd_mul.mp h with h' | h'
       · exact(É b4.2.1 b2.2.1).mp h'
       · exact ř (f1 b4.2.1 b4.2.2 b2.2.1 b2.2.2 fb.1 fb.2 h')
     · exact ř (f1 b4.2.1 b4.2.2 b1.2.1 b1.2.2 fc.1 fc.2 h)
 let f:ℕ×ℕ->ℕ×ℕ:=fun x=>
   if aR∣x.1 then(x.1/aR,x.2/ab)else(x.2/aR,x.1/ab)
 have fW:(factorPairs A m).card<=
     ((U (n/aR)×ˢ U (n/ab)).filter fun p=>p.1*p.2=u₁*u₂).card:=by
   refine ą f ?_ ?_
   · intro x hx
     simp only[Ķ]at hx
     obtain⟨p₁,p₂,b3,b5,_,_,f2,f3,fh,fE⟩:=fp x hx
     have fe:(p₁*b3)*(p₂*b5)=(aR*u₁)*(ab*u₂):=by
       have:=(mem_filter.mp hx).2.2;rw[fh]at this;exact this.trans fk.2.2.symm
     rw[fh];dsimp only[f]
     rcases fE with⟨ft,fu⟩ |⟨ft,fu⟩
     · rw[ft]at f2 fe⊢;rw[fu]at f3 fe⊢
       rw[if_pos (dvd_mul_right aR b3),Í _ b2.2.1.pos,
           Í _ b1.2.1.pos]
       exact mem_filter.mpr ⟨mem_product.mpr ⟨f2,f3⟩,
         Ð (jz b2.2.1.pos b1.2.1.pos) (by linarith)⟩
     · rw[ft]at f2 fe⊢;rw[fu]at f3 fe⊢
       by_cases ff:aR=ab
       · rw[ff]at f3 fe b2⊢
         rw[if_pos (dvd_mul_right ab b3),Í _ b1.2.1.pos,
             Í _ b1.2.1.pos]
         exact mem_filter.mpr ⟨mem_product.mpr ⟨f2,f3⟩,
           Ð (jz b1.2.1.pos b1.2.1.pos) (by linarith)⟩
       · have fQ:¬(aR∣ab*b3):=by
           intro hd;rcases b2.2.1.dvd_mul.mp hd with h | h
           · exact ff ((É b2.2.1 b1.2.1).mp h)
           · have fy:=mem_Icc.mp (hU.1 (n/ab) f2)
             exact f1 b2.2.1 b2.2.2 b1.2.1 b1.2.2 fy.1 fy.2 h
         rw[if_neg fQ,Í _ b2.2.1.pos,
             Í _ b1.2.1.pos]
         exact mem_filter.mpr ⟨mem_product.mpr ⟨f3,f2⟩,
           Ð (jz b2.2.1.pos b1.2.1.pos) (by linarith)⟩
   · intro x hx y hy f8
     simp only[Ķ]at hx hy
     obtain⟨b7,bd,f4,eR,_,_,fw,_,fh,fl⟩:=fp x hx
     obtain⟨bR,c0,f5,f0,_,_,fx,_,fA,fm⟩:=fp y hy
     have g0:b7*f4<bd*eR:=by have:=(mem_filter.mp hx).2.1;rw[fh]at this;exact this
     have g1:bR*f5<c0*f0:=by have:=(mem_filter.mp hy).2.1;rw[fA]at this;exact this
     rw[fh,fA]at f8⊢;dsimp only[f]at f8
     have fo:∀{a b v:ℕ},(a=aR/\b=ab\/a=ab/\b=aR)->v∈U (n/a)->aR∣a*v->ab∣b:=by
       intro a b v hc hv hd
       rcases hc with⟨ha,hb⟩ |⟨ha,hb⟩
       · rw[hb]
       · rw[ha]at hv hd;rw[hb]
         by_cases ff:aR=ab
         · rw[ff]
         · exfalso;rcases b2.2.1.dvd_mul.mp hd with h | h
           · exact ff ((É b2.2.1 b1.2.1).mp h)
           · have:=mem_Icc.mp (hU.1 (n/ab) hv)
             exact f1 b2.2.1 b2.2.2 b1.2.1 b1.2.2 this.1 this.2 h
     split_ifs at f8 with h1 h2 h2
     · rcases Prod.mk.inj f8 with⟨ha,hb⟩
       have f6:=Ì h1;have f9:=Ì h2
       have f7:=Ì ((fo fl fw h1).mul_right eR)
       have fa:=Ì ((fo fm fx h2).mul_right f0)
       exact ġ (by rw[←f6,←f9,ha]) (by rw[←f7,←fa,hb])
     · rcases Prod.mk.inj f8 with⟨ha,hb⟩
       have fj:bR=ab/\c0=aR:=fm.resolve_left (fun h=>h2 (h.1▸dvd_mul_right _ _))
       have f6:=Ì h1
       have fa:aR*(c0*f0/aR)=c0*f0:=by rw[fj.2,Í _ b2.2.1.pos]
       have f7:=Ì ((fo fl fw h1).mul_right eR)
       have f9:ab*(bR*f5/ab)=bR*f5:=by rw[fj.1,Í _ b1.2.1.pos]
       have fG:b7*f4=c0*f0:=by rw[←f6,←fa,ha]
       have fH:bd*eR=bR*f5:=by rw[←f7,←f9,hb]
       omega
     · rcases Prod.mk.inj f8 with⟨ha,hb⟩
       have fi:b7=ab/\bd=aR:=fl.resolve_left (fun h=>h1 (h.1▸dvd_mul_right _ _))
       have f9:=Ì h2
       have f7:aR*(bd*eR/aR)=bd*eR:=by rw[fi.2,Í _ b2.2.1.pos]
       have fa:=Ì ((fo fm fx h2).mul_right f0)
       have f6:ab*(b7*f4/ab)=b7*f4:=by rw[fi.1,Í _ b1.2.1.pos]
       have fG:bd*eR=bR*f5:=by rw[←f7,←f9,ha]
       have fH:b7*f4=c0*f0:=by rw[←f6,←fa,hb]
       omega
     · rcases Prod.mk.inj f8 with⟨ha,hb⟩
       have fi:b7=ab/\bd=aR:=fl.resolve_left (fun h=>h1 (h.1▸dvd_mul_right _ _))
       have fj:bR=ab/\c0=aR:=fm.resolve_left (fun h=>h2 (h.1▸dvd_mul_right _ _))
       have f7:aR*(bd*eR/aR)=bd*eR:=by rw[fi.2,Í _ b2.2.1.pos]
       have fa:aR*(c0*f0/aR)=c0*f0:=by rw[fj.2,Í _ b2.2.1.pos]
       have f6:ab*(b7*f4/ab)=b7*f4:=by rw[fi.1,Í _ b1.2.1.pos]
       have f9:ab*(bR*f5/ab)=bR*f5:=by rw[fj.1,Í _ b1.2.1.pos]
       exact ġ (by rw[←f6,←f9,hb]) (by rw[←f7,←fa,ha])
 have fZ:=hU.2 (n/aR) (n/ab) (u₁*u₂)
 omega
private lemma ea (n:ℕ):G n<=g 3 n:=by
 have fk:BddAbove {s:ℕ | ∃U:ℕ->l ℕ,compatible U/\
     s=∑j∈K 1 n,a3 n j*(U j).card}:=by
   refine⟨n*n, ?_⟩
   rintro s ⟨U,hU,rfl⟩
   calc∑j∈K 1 n,a3 n j*(U j).card
       <=∑j∈K 1 n,a3 n j*n:=by
         refine Ë fun j hj=>û _ ?_
         have h1:(U j).card<=j:=(card_le_card (hU.1 j)).trans (by simp)
         exact h1.trans (mem_Icc.mp hj).2
     _=(∑j∈K 1 n,a3 n j)*n:=(iM _ _ _).symm
     _<=n*n:=by
         apply Ć
         have aR:ï (K 1 n:Set ℕ)
             (fun j=>(K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j):=by
           intro fb _ fc _ ab;change Disjoint _ _;rw[Ê]
           intro q h1 h2;exact ab ((mem_filter.mp h1).2.2.2.symm.trans (mem_filter.mp h2).2.2.2)
         simp only[a3]
         rw[←ã aR]
         refine(card_le_card ?_).trans (by simp:(K 1 n).card<=n)
         intro q hq;rcases mem_biUnion.mp hq with⟨_,_,b1⟩;exact(mem_filter.mp b1).1
 have eR:BddAbove {a:ℕ | ∃A:l ℕ,A⊆K 1 n/\A.card=a/\
     ∀m:ℕ,(factorPairs A m).card<3}:=by
   refine⟨n, ?_⟩
   rintro a ⟨A,hA,rfl,_⟩
   exact(card_le_card hA).trans (by simp)
 have f1:({s:ℕ | ∃U:ℕ->l ℕ,compatible U/\
     s=∑j∈K 1 n,a3 n j*(U j).card}).Nonempty:=by
   refine⟨0,fun _=> ∅,⟨fun _=>empty_subset _,fun _ _ _=>by simp⟩,by simp⟩
 apply csSup_le f1
 rintro s ⟨U,hU,rfl⟩
 let Qn:l ℕ:=(K 1 n).filter fun q=>q.Prime/\n<q*q
 let A:l ℕ:=Qn.biUnion fun q=>(U (n/q)).image (fun u=>q*u)
 have bd:A⊆K 1 n:=by
   intro a ha
   rcases mem_biUnion.mp ha with⟨q,hq,fh⟩
   rcases mem_image.mp fh with⟨u,hu,rfl⟩
   have b1:=mem_filter.mp hq
   have fj:=mem_Icc.mp (hU.1 (n/q) hu)
   refine mem_Icc.mpr ⟨?_, ?_⟩
   · have:1<=q:=b1.2.1.one_lt.le
     nlinarith
   · calc q*u<=q*(n/q):=û q fj.2
       _<=n:=ŉ n q
 have b7:A.card=∑j∈K 1 n,a3 n j*(U j).card:=by
   have aR:ï (Qn:Set ℕ) (fun q=>(U (n/q)).image (fun u=>q*u)):=by
     intro fe f5 ff f6 ab
     change Disjoint _ _
     rw[Ê]
     intro a f2 f3
     rcases mem_image.mp f2 with⟨u₁,f8,rfl⟩
     rcases mem_image.mp f3 with⟨u₂,f9,heq⟩
     have b3:=mem_filter.mp f5
     have b4:=mem_filter.mp f6
     have b5:=mem_Icc.mp (hU.1 (n/fe) f8)
     have f0:=mem_Icc.mp (hU.1 (n/ff) f9)
     exact ab (aT b3.2.1 b4.2.1 b3.2.2 b4.2.2 b5.1 b5.2 f0.2 heq.symm).1
   rw[ã aR]
   have f7:∀q∈Qn,((U (n/q)).image (fun u=>q*u)).card=(U (n/q)).card:=fun q hq=>by
     have f4:0<q:=(mem_filter.mp hq).2.1.pos
     exact í _ (fun u₁ u₂ h=>Ð f4 h)
   rw[Ã rfl f7]
   have bR:Qn=(K 1 n).biUnion (fun j=>(K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j):=by
     ext q;simp only[Qn,mem_biUnion,mem_filter,mem_Icc]
     constructor
     · rintro⟨⟨fi,b6⟩,hp,b2⟩
       exact⟨n/q,⟨į b6 hp.pos,Ĳ n q⟩,⟨fi,b6⟩,hp,b2,rfl⟩
     · rintro⟨_,_,h1,hp,b2,_⟩;exact⟨h1,hp,b2⟩
   have fa:ï (K 1 n:Set ℕ)
       (fun j=>(K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j):=by
     intro fb _ fc _ ab;change Disjoint _ _;rw[Ê]
     intro q h1 h2;exact ab ((mem_filter.mp h1).2.2.2.symm.trans (mem_filter.mp h2).2.2.2)
   rw[bR,kB fa]
   refine Ã rfl fun j _=> ?_
   have c0:∑q∈(K 1 n).filter (fun q=>q.Prime/\n<q*q/\n/q=j),(U (n/q)).card=
       ∑_q∈(K 1 n).filter (fun q=>q.Prime/\n<q*q/\n/q=j),(U j).card:=
     Ã rfl fun q hq=>by rw[(mem_filter.mp hq).2.2.2]
   rw[c0,đ,smul_eq_mul,a3]
 exact le_csSup eR ⟨A,bd,b7,dI n U hU⟩
private lemma bm {α β:Type*} [DecidableEq α] [DecidableEq β]
   {A:l α} {B:l β} {E:l (α×β)} (hE:E⊆A×ˢ B)
   (f9:∀u₁ u₂ b2 b3,u₁≠u₂->b2≠b3->
     (u₁,b2)∈E->(u₁,b3)∈E->(u₂,b2)∈E->(u₂,b3)∈E->False):
   ∑u∈A,(E.filter fun p=>p.1=u).card*((E.filter fun p=>p.1=u).card-1)<=
     B.card*(B.card-1):=by
 let N (u:α):l β:=(E.filter fun p=>p.1=u).image mj
 have f5:∀u,(N u).card=(E.filter fun p=>p.1=u).card:=fun u=>
   ě fun p₁ hp₁ p₂ hp₂ h=>
     ġ ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm) h
 have bd:∀u,N u⊆B:=fun u v hv=>by
   rcases mem_image.mp hv with⟨p,hp,rfl⟩
   exact(mem_product.mp (hE (mem_filter.mp hp).1)).2
 let P (u:α):l (β×β):=(N u).offDiag
 have f6:∀u,(P u).card=(N u).card*((N u).card-1):=fun u=>by
   rw[œ,ix]
 have f7:ï (A:Set α) P:=by
   intro u₁ _ u₂ _ fa
   change Disjoint (P u₁) (P u₂)
   rw[Ê]
   intro q ab b1
   simp only[P,mem_offDiag,N,mem_image,mem_filter]at ab b1
   rcases ab.1 with⟨⟨a₁,fb⟩,⟨b4,bR⟩,f1⟩
   rcases ab.2.1 with⟨⟨a₂,b₂⟩,⟨b5,c0⟩,f2⟩
   rcases b1.1 with⟨⟨a₃,fc⟩,⟨b6,eR⟩,f3⟩
   rcases b1.2.1 with⟨⟨a₄,b₄⟩,⟨b7,f0⟩,f4⟩
   dsimp at bR c0 eR f0 f1 f2 f3 f4
   rw[bR,f1]at b4;rw[c0,f2]at b5;rw[eR,f3]at b6;rw[f0,f4]at b7
   exact f9 u₁ u₂ q.1 q.2 fa ab.2.2 b4 b5 b6 b7
 have f8:A.biUnion P⊆B.offDiag:=by
   intro q hq
   rcases mem_biUnion.mp hq with⟨u,_,aR⟩
   simp only[P,mem_offDiag]at aR⊢
   exact⟨bd u aR.1,bd u aR.2.1,aR.2.2⟩
 calc∑u∈A,(E.filter fun p=>p.1=u).card*((E.filter fun p=>p.1=u).card-1)
     =∑u∈A,(P u).card:=Ã rfl fun u _=>by rw[f6,f5]
   _=(A.biUnion P).card:=(ã f7).symm
   _<=B.offDiag.card:=card_le_card f8
   _=B.card*(B.card-1):=by rw[œ,ix]
private lemma bk {α β:Type*} [DecidableEq α] [DecidableEq β]
   {A:l α} {B:l β} {E:l (α×β)} (hE:E⊆A×ˢ B)
   (bd:∀u₁ u₂ ab b1,u₁≠u₂->ab≠b1->
     (u₁,ab)∈E->(u₁,b1)∈E->(u₂,ab)∈E->(u₂,b1)∈E->False):
   (E.card:D)<=(A.card:D)+(B.card:D)*J (A.card:D):=by
 have b2:∑u∈A,(E.filter fun p=>p.1=u).card=E.card:=by
   rw[←ã]
   · apply congrArg Ť;ext p;simp only[mem_biUnion,mem_filter]
     exact⟨fun⟨_,_,hp,_⟩=>hp,fun hp=>⟨p.1,(mem_product.mp (hE hp)).1,hp,rfl⟩⟩
   · intro u₁ _ u₂ _ f0;change Disjoint _ _;rw[Ê]
     intro p hp₁ hp₂;exact f0 ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2)
 have b6:=bm hE bd
 have b3:∑u∈A,((E.filter fun p=>p.1=u).card)^2<=
     E.card+B.card*(B.card-1):=by
   have b4:∑u∈A,((E.filter fun p=>p.1=u).card)^2=
       ∑u∈A,((E.filter fun p=>p.1=u).card+
         (E.filter fun p=>p.1=u).card*((E.filter fun p=>p.1=u).card-1)):=by
     refine Ã rfl fun u _=> ?_
     cases(E.filter fun p=>p.1=u).card with
     | zero=>simp
     | succ k=>simp;ring
   rw[b4,à,b2]
   exact ik b6 _
 have f5:((E.card:D))^2<=(A.card:D)*((E.card:D)+(B.card:D)^2):=by
   have h1:(E.card:D)^2<=
       (A.card:D)*∑u∈A,((E.filter fun p=>p.1=u).card:D)^2:=by
     rw[←b2,ig]
     exact sq_sum_le_card_mul_sum_sq
   have h2:∑u∈A,((E.filter fun p=>p.1=u).card:D)^2<=
       (E.card:D)+(B.card:D)^2:=by
     have hcast:(∑u∈A,((E.filter fun p=>p.1=u).card)^2:D)<=
         (E.card:D)+(B.card:D)*((B.card-1:ℕ):D):=by exact_mod_cast b3
     have hb:((B.card-1:ℕ):D)<=(B.card:D):=by exact_mod_cast Ł B.card 1
     have f4:(B.card:D)*((B.card-1:ℕ):D)<=(B.card:D)^2:=by
       rw[sq];exact i hb (Ï _)
     linarith
   exact h1.trans (i h2 (Ï _))
 set eR:D:=(E.card:D)
 set aR:D:=(A.card:D)
 set bR:D:=(B.card:D)
 have b7:0<=aR:=Ï _
 have f3:0<=bR:=Ï _
 by_contra c0;push Not at c0
 have b5:bR*J aR<eR-aR:=by linarith
 have f2:bR^2*aR<(eR-aR)^2:=by
   have h1:(bR*J aR)^2<(eR-aR)^2:=
     pow_lt_pow_left₀ b5 (by positivity) (by norm_num)
   rwa[mul_pow,Ğ b7]at h1
 have f1:0<=bR*J aR:=by positivity
 nlinarith
private lemma e8 {aR ab b1:l ℕ} {H:l (ℕ×ℕ×ℕ)}
   (hH:H⊆aR×ˢ (ab×ˢ b1))
   (f8:aR.card<=ab.card) (eR:ab.card<=b1.card)
   (fA:∀x₀ x₁ b2 b3 b4 b5,x₀≠x₁->b2≠b3->b4≠b5->
     (x₀,b2,b4)∈H->(x₀,b2,b5)∈H->(x₀,b3,b4)∈H->(x₀,b3,b5)∈H->
     (x₁,b2,b4)∈H->(x₁,b2,b5)∈H->(x₁,b3,b4)∈H->(x₁,b3,b5)∈H->False):
   (H.card:D)<=3*(aR.card:D)^(3/4:D)*(ab.card:D)*(b1.card:D):=by
 by_cases hV1:aR.card=0
 · have fx:H= ∅ :=by
     ext t;simp only[notMem_empty,iff_false]
     intro ht;have:=(mem_product.mp (hH ht)).1
     rw[Finset.card_eq_zero.mp hV1]at this;exact notMem_empty _ this
   simp[fx,hV1]
 have f6:1<=aR.card:=ö hV1
 have f7:1<=ab.card:=f6.trans f8
 have fJ:1<=b1.card:=f7.trans eR
 let deg (vw:ℕ×ℕ):ℕ:=(H.filter fun t=>t.2=vw).card
 have f5:∑vw∈ab×ˢ b1,deg vw=H.card:=by
   rw[←ã]
   · apply congrArg Ť;ext t;simp only[mem_biUnion,mem_filter]
     exact⟨fun⟨_,_,ht,_⟩=>ht,fun ht=>⟨t.2,(mem_product.mp (hH ht)).2,ht,rfl⟩⟩
   · intro fo _ fp _ b6;change Disjoint _ _;rw[Ê]
     intro t h1 h2;exact b6 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
 let link (u₁ u₂:ℕ):l (ℕ×ℕ):=
   (ab×ˢ b1).filter fun vw=>(u₁,vw)∈H/\(u₂,vw)∈H
 have fj:∑vw∈ab×ˢ b1,deg vw*(deg vw-1)=
     ∑uu∈aR.offDiag,(link uu.1 uu.2).card:=by
   let T:=(aR.offDiag×ˢ (ab×ˢ b1)).filter fun p=>(p.1.1,p.2)∈H/\(p.1.2,p.2)∈H
   have hL:∑vw∈ab×ˢ b1,deg vw*(deg vw-1)=T.card:=by
     have f0:∀vw∈ab×ˢ b1,deg vw*(deg vw-1)=(T.filter fun p=>p.2=vw).card:=by
       intro vw c0
       let f9:=(H.filter fun t=>t.2=vw).image Prod.fst
       have fk:f9.card=deg vw:=
         ě fun fS fl fT fm h=>
           ġ h ((mem_filter.mp fl).2.trans (mem_filter.mp fm).2.symm)
       rw[←fk,ix,←œ]
       refine jh (fun uu _=>(uu,vw)) ?_ ?_ ?_
       · intro uu b7
         simp only[mem_offDiag,f9,mem_image,mem_filter]at b7
         rcases b7.1 with⟨⟨u₁,fo⟩,⟨bd,fa⟩,fe⟩
         rcases b7.2.1 with⟨⟨u₂,fp⟩,⟨bR,fb⟩,ff⟩
         dsimp at fa fb fe ff
         rw[fa,fe]at bd;rw[fb,ff]at bR
         have fq:uu.1∈aR:=(mem_product.mp (hH bd)).1
         have ft:uu.2∈aR:=(mem_product.mp (hH bR)).1
         exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_offDiag.mpr ⟨fq,ft,b7.2.2⟩,c0⟩,bd,bR⟩,rfl⟩
       · intro fN _ fO _ h;exact(Prod.mk.inj h).1
       · rintro⟨uu,fh⟩ hp
         simp only[T,mem_filter,mem_product,mem_offDiag]at hp
         rcases hp with⟨⟨⟨⟨_,_,b6⟩,_⟩,bd,bR⟩,fu⟩
         subst fu
         refine⟨uu,mem_offDiag.mpr ⟨mem_image.mpr ⟨(uu.1,fh),mem_filter.mpr ⟨bd,rfl⟩,rfl⟩,
           mem_image.mpr ⟨(uu.2,fh),mem_filter.mpr ⟨bR,rfl⟩,rfl⟩,b6⟩,rfl⟩
     rw[Ã rfl f0,←ã]
     · apply congrArg Ť;ext p;simp only[mem_biUnion,mem_filter]
       exact⟨fun⟨_,_,hp,_⟩=>hp,fun hp=>⟨p.2,(mem_product.mp (mem_filter.mp hp).1).2,hp,rfl⟩⟩
     · intro a _ b _ b6;change Disjoint _ _;rw[Ê]
       intro p h1 h2;exact b6 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
   have hR:∑uu∈aR.offDiag,(link uu.1 uu.2).card=T.card:=by
     have f0:∀uu∈aR.offDiag,(link uu.1 uu.2).card=(T.filter fun p=>p.1=uu).card:=by
       intro uu b7
       refine jh (fun vw _=>(uu,vw)) ?_ ?_ ?_
       · intro vw c0
         simp only[link,mem_filter]at c0
         exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨b7,c0.1⟩,c0.2⟩,rfl⟩
       · intro fU _ fW _ h;exact(Prod.mk.inj h).2
       · rintro⟨fZ,vw⟩ hp
         simp only[T,mem_filter,mem_product]at hp
         rcases hp with⟨⟨⟨_,c0⟩,bd,bR⟩,rfl⟩
         exact⟨vw,mem_filter.mpr ⟨mem_product.mpr c0,bd,bR⟩,rfl⟩
     rw[Ã rfl f0,←ã]
     · apply congrArg Ť;ext p;simp only[mem_biUnion,mem_filter]
       exact⟨fun⟨_,_,hp,_⟩=>hp,fun hp=>⟨p.1,(mem_product.mp (mem_filter.mp hp).1).1,hp,rfl⟩⟩
     · intro a _ b _ b6;change Disjoint _ _;rw[Ê]
       intro p h1 h2;exact b6 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
   rw[hL,hR]
 have fi:∀uu∈aR.offDiag,(link uu.1 uu.2).card<=2*(b1.card:D)*J (ab.card:D):=by
   intro uu b7
   have b6:uu.1≠uu.2:=(mem_offDiag.mp b7).2.2
   have fy:∀b2 b3 b4 b5,b2≠b3->b4≠b5->
       (b2,b4)∈link uu.1 uu.2->(b2,b5)∈link uu.1 uu.2->
       (b3,b4)∈link uu.1 uu.2->(b3,b5)∈link uu.1 uu.2->False:=by
     intro b2 b3 b4 b5 hy hz f1 f2 f3 f4
     simp only[link,mem_filter]at f1 f2 f3 f4
     exact fA uu.1 uu.2 b2 b3 b4 b5 b6 hy hz f1.2.1 f2.2.1 f3.2.1 f4.2.1 f1.2.2 f2.2.2 f3.2.2 f4.2.2
   have fQ:=bk (jK _ _) fy
   have fI:(ab.card:D)<=(b1.card:D)*J (ab.card:D):=by
     have h1:(1:D)<=J (ab.card:D):=Real.one_le_sqrt.mpr (by exact_mod_cast f7)
     have h2:(ab.card:D)<=(b1.card:D):=by exact_mod_cast eR
     nlinarith
   linarith
 have fw:(∑vw∈ab×ˢ b1,((deg vw*(deg vw-1):ℕ):D))<=
     2*(aR.card:D)^2*(b1.card:D)*J (ab.card:D):=by
   have heq:(∑vw∈ab×ˢ b1,((deg vw*(deg vw-1):ℕ):D))=
       ∑uu∈aR.offDiag,((link uu.1 uu.2).card:D):=by exact_mod_cast fj
   rw[heq]
   calc∑uu∈aR.offDiag,((link uu.1 uu.2).card:D)
       <=∑_uu∈aR.offDiag,(2*(b1.card:D)*J (ab.card:D)):=Ë fi
     _=(aR.offDiag.card:D)*(2*(b1.card:D)*J (ab.card:D)):=by
         rw[đ,nsmul_eq_mul]
     _<=((aR.card:D)^2)*(2*(b1.card:D)*J (ab.card:D)):=by
         gcongr
         have h1:aR.offDiag.card<=aR.card*aR.card:=by rw[œ];exact Ł _ _
         have:(aR.offDiag.card:D)<=(aR.card:D)*(aR.card:D):=by exact_mod_cast h1
         linarith[sq (aR.card:D)]
     _=2*(aR.card:D)^2*(b1.card:D)*J (ab.card:D):=by ring
 have fX:(H.card:D)^2<=
     (ab.card:D)*(b1.card:D)*((H.card:D)+2*(aR.card:D)^2*(b1.card:D)*J (ab.card:D)):=by
   have h1:(H.card:D)^2<=((ab×ˢ b1).card:D)*∑vw∈ab×ˢ b1,(deg vw:D)^2:=by
     rw[←f5,ig]
     exact sq_sum_le_card_mul_sum_sq
   rw[ļ,ĸ]at h1
   have h2:∑vw∈ab×ˢ b1,(deg vw:D)^2=
       (H.card:D)+∑vw∈ab×ˢ b1,((deg vw*(deg vw-1):ℕ):D):=by
     rw[←f5,ig,←à]
     refine Ã rfl fun vw _=> ?_
     cases deg vw with
     | zero=>simp
     | succ k=>push_cast;ring
   rw[h2]at h1
   exact h1.trans (i (add_le_add le_rfl fw) (by positivity))
 set x:D:=(aR.card:D)
 set y:D:=(ab.card:D)
 set z:D:=(b1.card:D)
 have fC:1<=x:=by dsimp [x];exact_mod_cast f6
 have fE:x<=y:=by dsimp [x,y];exact_mod_cast f8
 have fY:y<=z:=by dsimp [y,z];exact_mod_cast eR
 have fR:1<=x^(3/4:D):=jM fC (by norm_num)
 by_contra fc;push Not at fc
 have fM:y*z<=(H.card:D):=by nlinarith[show 0<=y*z by positivity]
 have fH:y*z*(H.card:D)<=(H.card:D)^2/3:=by
   have:3*(y*z)<=(H.card:D):=by nlinarith[show 0<=y*z by positivity]
   nlinarith[show(0:D)<=(H.card:D) by positivity]
 have hpow:x^2*(y*J y)<=(x^(3/4:D)*y)^2:=by
   have h1:x^2*(y*J y)=x^(1/2:D)*x^(3/2:D)*y^(3/2:D):=by
     have fB:0<x:=by linarith
     have fF:0<y:=by linarith
     rw[s]
     have fD:x^(1/2:D)*x^(3/2:D)=x^(2:D):=by rw[←f fB];norm_num
     have fv:y*y^(1/2:D)=y^(3/2:D):=by
       conv_lhs=>arg 1;rw[←ı y]
       rw[←f fF];norm_num
     rw[fD,Real.rpow_two,fv]
   have h2:x^(1/2:D)<=y^(1/2:D):=ć (by linarith) fE (by norm_num)
   have h3:(x^(3/4:D)*y)^2=x^(3/2:D)*y^2:=by
     rw[mul_pow,←ÿ (x^(3/4:D)) 2,←Ā (by linarith)]
     norm_num
   have h4:y^(1/2:D)*y^(3/2:D)=y^2:=by
     rw[←f (by linarith:0<y)];norm_num
   rw[h1,h3]
   calc x^(1/2:D)*x^(3/2:D)*y^(3/2:D)
       <=y^(1/2:D)*x^(3/2:D)*y^(3/2:D):=by gcongr
     _=x^(3/2:D)*(y^(1/2:D)*y^(3/2:D)):=by ring
     _=x^(3/2:D)*y^2:=by rw[h4]
 have fG:2*(y*z)*(x^2*z*J y)<=2*(x^(3/4:D)*y*z)^2:=by
   have:2*(y*z)*(x^2*z*J y)=2*z^2*(x^2*(y*J y)):=by ring
   have h2:2*(x^(3/4:D)*y*z)^2=2*z^2*(x^(3/4:D)*y)^2:=by ring
   rw[this,h2]
   exact i hpow (by positivity)
 have fP:(H.card:D)^2<=y*z*(H.card:D)+2*(y*z)*(x^2*z*J y):=by
   linarith
 have fK:(H.card:D)^2<=3*(x^(3/4:D)*y*z)^2:=by linarith
 have fL:9*(x^(3/4:D)*y*z)^2<(H.card:D)^2:=by
   have h:=pow_lt_pow_left₀ fc (by positivity) (by norm_num:2≠0)
   linarith[show(3*x^(3/4:D)*y*z)^2=9*(x^(3/4:D)*y*z)^2 by ring]
 nlinarith[show(0:D)<(x^(3/4:D)*y*z)^2 by positivity]
private lemma cK {b7 bd b6:l ℕ} {H:l (ℕ×ℕ×ℕ)}
   (hH:H⊆b7×ˢ (bd×ˢ b6))
   (f5:∀x₀ x₁ b1 b2 b3 b4,x₀≠x₁->b1≠b2->b3≠b4->
     (x₀,b1,b3)∈H->(x₀,b1,b4)∈H->(x₀,b2,b3)∈H->(x₀,b2,b4)∈H->
     (x₁,b1,b3)∈H->(x₁,b1,b4)∈H->(x₁,b2,b3)∈H->(x₁,b2,b4)∈H->False)
   {N₁ N₂ b5:D} (f2:(b7.card:D)<=N₁) (f3:(bd.card:D)<=N₂) (f4:(b6.card:D)<=b5)
   (c0:0<N₁) (eR:0<N₂) (f0:0<b5):
   (H.card:D)<=3*(N₁*N₂*b5)/(min N₁ (min N₂ b5))^(1/4:D):=by
 have fh:∀(a b c:D),0<a->0<b->0<c->
     min N₁ (min N₂ b5)<=a->a*b*c=N₁*N₂*b5->
     3*a^(3/4:D)*b*c<=3*(N₁*N₂*b5)/(min N₁ (min N₂ b5))^(1/4:D):=by
   intro a b c ha hb hc f7 f6
   have fc:0< min N₁ (min N₂ b5):=lt_min c0 (lt_min eR f0)
   have h1:a^(3/4:D)=a/a^(1/4:D):=by
     rw[eq_div_iff (ĭ ha _).ne',←f ha];norm_num
   rw[h1]
   have h2:3*(a/a^(1/4:D))*b*c=3*(a*b*c)/a^(1/4:D):=by ring
   rw[h2,f6]
   exact div_le_div_of_nonneg_left (by positivity) (ĭ fc _)
     (ć fc.le f7 (by norm_num))
 have f1:∀{A B C:l ℕ} {K:l (ℕ×ℕ×ℕ)} {M₁ M₂ M₃:D},
     K⊆A×ˢ (B×ˢ C)->A.card<=B.card->B.card<=C.card->
     (∀x₀ x₁ b1 b2 b3 b4,x₀≠x₁->b1≠b2->b3≠b4->
       (x₀,b1,b3)∈K->(x₀,b1,b4)∈K->(x₀,b2,b3)∈K->(x₀,b2,b4)∈K->
       (x₁,b1,b3)∈K->(x₁,b1,b4)∈K->(x₁,b2,b3)∈K->(x₁,b2,b4)∈K->False)->
     (A.card:D)<=M₁->(B.card:D)<=M₂->(C.card:D)<=M₃->
     0<M₁->0<M₂->0<M₃->min N₁ (min N₂ b5)<=M₁->M₁*M₂*M₃=N₁*N₂*b5->
     (K.card:D)<=3*(N₁*N₂*b5)/(min N₁ (min N₂ b5))^(1/4:D):=by
   intro A B C K M₁ M₂ M₃ hK fj fk fi hA hB hC fl fm fo f7 f6
   calc(K.card:D)<=3*(A.card:D)^(3/4:D)*(B.card:D)*(C.card:D):=
         e8 hK fj fk fi
     _<=3*M₁^(3/4:D)*M₂*M₃:=by
         gcongr
     _<=3*(N₁*N₂*b5)/(min N₁ (min N₂ b5))^(1/4:D):=fh M₁ M₂ M₃ fl fm fo f7 f6
 rcases le_total b7.card bd.card with fe | ff
 · rcases le_total bd.card b6.card with f9 | fb
   · exact f1 hH fe f9 f5 f2 f3 f4 c0 eR f0 (min_le_left _ _) rfl
   · rcases le_total b7.card b6.card with f8 | fa
     ·
       let K:=H.image fun t=>(t.1,t.2.2,t.2.1)
       have bR:K.card=H.card:=í _ fun⟨a₁,b₁,c₁⟩ ⟨a₂,b₂,c₂⟩ h=>by
         simp only[Prod.mk.injEq]at h;exact ġ h.1 (ġ h.2.2 h.2.1)
       rw[←bR]
       refine f1 (A:=b7) (B:=b6) (C:=bd) (M₁:=N₁) (M₂:=b5) (M₃:=N₂) ?_ f8 fb ?_ f2 f4 f3 c0 f0 eR (min_le_left _ _) (by ring)
       · intro t ht;rcases mem_image.mp ht with⟨s,hs,rfl⟩
         have aR:=hH hs;simp only[mem_product]at aR⊢;exact⟨aR.1,aR.2.2,aR.2.1⟩
       · intro x₀ x₁ b3 b4 b1 b2 hx hz hy h1 h2 h3 h4 h5 h6 h7 h8
         have ab:∀{a b c},(a,c,b)∈K->(a,b,c)∈H:=fun h=>by
           rcases mem_image.mp h with⟨⟨a',b',c'⟩,hs,heq⟩
           simp only[Prod.mk.injEq]at heq;rcases heq with⟨rfl,rfl,rfl⟩;exact hs
         exact f5 x₀ x₁ b1 b2 b3 b4 hx hy hz (ab h1) (ab h3) (ab h2) (ab h4) (ab h5) (ab h7) (ab h6) (ab h8)
     ·
       let K:=H.image fun t=>(t.2.2,t.1,t.2.1)
       have bR:K.card=H.card:=í _ fun⟨a₁,b₁,c₁⟩ ⟨a₂,b₂,c₂⟩ h=>by
         simp only[Prod.mk.injEq]at h;exact ġ h.2.1 (ġ h.2.2 h.1)
       rw[←bR]
       refine f1 (A:=b6) (B:=b7) (C:=bd) (M₁:=b5) (M₂:=N₁) (M₃:=N₂) ?_ fa fe ?_ f4 f2 f3 f0 c0 eR ((min_le_right _ _).trans (min_le_right _ _)) (by ring)
       · intro t ht;rcases mem_image.mp ht with⟨s,hs,rfl⟩
         have aR:=hH hs;simp only[mem_product]at aR⊢;exact⟨aR.2.2,aR.1,aR.2.1⟩
       · intro b3 b4 x₀ x₁ b1 b2 hz hx hy h1 h2 h3 h4 h5 h6 h7 h8
         have ab:∀{a b c},(c,a,b)∈K->(a,b,c)∈H:=fun h=>by
           rcases mem_image.mp h with⟨⟨a',b',c'⟩,hs,heq⟩
           simp only[Prod.mk.injEq]at heq;rcases heq with⟨rfl,rfl,rfl⟩;exact hs
         exact f5 x₀ x₁ b1 b2 b3 b4 hx hy hz (ab h1) (ab h5) (ab h2) (ab h6) (ab h3) (ab h7) (ab h4) (ab h8)
 · rcases le_total b7.card b6.card with f8 | fa
   ·
     let K:=H.image fun t=>(t.2.1,t.1,t.2.2)
     have bR:K.card=H.card:=í _ fun⟨a₁,b₁,c₁⟩ ⟨a₂,b₂,c₂⟩ h=>by
       simp only[Prod.mk.injEq]at h;exact ġ h.2.1 (ġ h.1 h.2.2)
     rw[←bR]
     refine f1 (A:=bd) (B:=b7) (C:=b6) (M₁:=N₂) (M₂:=N₁) (M₃:=b5) ?_ ff f8 ?_ f3 f2 f4 eR c0 f0 ((min_le_right _ _).trans (min_le_left _ _)) (by ring)
     · intro t ht;rcases mem_image.mp ht with⟨s,hs,rfl⟩
       have aR:=hH hs;simp only[mem_product]at aR⊢;exact⟨aR.2.1,aR.1,aR.2.2⟩
     · intro b1 b2 x₀ x₁ b3 b4 hy hx hz h1 h2 h3 h4 h5 h6 h7 h8
       have ab:∀{a b c},(b,a,c)∈K->(a,b,c)∈H:=fun h=>by
         rcases mem_image.mp h with⟨⟨a',b',c'⟩,hs,heq⟩
         simp only[Prod.mk.injEq]at heq;rcases heq with⟨rfl,rfl,rfl⟩;exact hs
       exact f5 x₀ x₁ b1 b2 b3 b4 hx hy hz (ab h1) (ab h2) (ab h5) (ab h6) (ab h3) (ab h4) (ab h7) (ab h8)
   · rcases le_total bd.card b6.card with f9 | fb
     ·
       let K:=H.image fun t=>(t.2.1,t.2.2,t.1)
       have bR:K.card=H.card:=í _ fun⟨a₁,b₁,c₁⟩ ⟨a₂,b₂,c₂⟩ h=>by
         simp only[Prod.mk.injEq]at h;exact ġ h.2.2 (ġ h.1 h.2.1)
       rw[←bR]
       refine f1 (A:=bd) (B:=b6) (C:=b7) (M₁:=N₂) (M₂:=b5) (M₃:=N₁) ?_ f9 fa ?_ f3 f4 f2 eR f0 c0 ((min_le_right _ _).trans (min_le_left _ _)) (by ring)
       · intro t ht;rcases mem_image.mp ht with⟨s,hs,rfl⟩
         have aR:=hH hs;simp only[mem_product]at aR⊢;exact⟨aR.2.1,aR.2.2,aR.1⟩
       · intro b1 b2 b3 b4 x₀ x₁ hy hz hx h1 h2 h3 h4 h5 h6 h7 h8
         have ab:∀{a b c},(b,c,a)∈K->(a,b,c)∈H:=fun h=>by
           rcases mem_image.mp h with⟨⟨a',b',c'⟩,hs,heq⟩
           simp only[Prod.mk.injEq]at heq;rcases heq with⟨rfl,rfl,rfl⟩;exact hs
         exact f5 x₀ x₁ b1 b2 b3 b4 hx hy hz (ab h1) (ab h3) (ab h5) (ab h7) (ab h2) (ab h4) (ab h6) (ab h8)
     ·
       let K:=H.image fun t=>(t.2.2,t.2.1,t.1)
       have bR:K.card=H.card:=í _ fun⟨a₁,b₁,c₁⟩ ⟨a₂,b₂,c₂⟩ h=>by
         simp only[Prod.mk.injEq]at h;exact ġ h.2.2 (ġ h.2.1 h.1)
       rw[←bR]
       refine f1 (A:=b6) (B:=bd) (C:=b7) (M₁:=b5) (M₂:=N₂) (M₃:=N₁) ?_ fb ff ?_ f4 f3 f2 f0 eR c0 ((min_le_right _ _).trans (min_le_right _ _)) (by ring)
       · intro t ht;rcases mem_image.mp ht with⟨s,hs,rfl⟩
         have aR:=hH hs;simp only[mem_product]at aR⊢;exact⟨aR.2.2,aR.2.1,aR.1⟩
       · intro b3 b4 b1 b2 x₀ x₁ hz hy hx h1 h2 h3 h4 h5 h6 h7 h8
         have ab:∀{a b c},(c,b,a)∈K->(a,b,c)∈H:=fun h=>by
           rcases mem_image.mp h with⟨⟨a',b',c'⟩,hs,heq⟩
           simp only[Prod.mk.injEq]at heq;rcases heq with⟨rfl,rfl,rfl⟩;exact hs
         exact f5 x₀ x₁ b1 b2 b3 b4 hx hy hz (ab h1) (ab h5) (ab h3) (ab h7) (ab h2) (ab h6) (ab h4) (ab h8)
private lemma bH {n:ℕ} {A:l ℕ} (hA:admissible n A)
   {H:l (ℕ×ℕ×ℕ)}
   (f1:∀t∈H,t.1*t.2.1*t.2.2∈A)
   (hinj:mc (fun t:ℕ×ℕ×ℕ=>t.1*t.2.1*t.2.2) (H:Set (ℕ×ℕ×ℕ))):
   ∀x₀ x₁ ab aR b1 b2,x₀≠x₁->ab≠aR->b1≠b2->
     (x₀,ab,b1)∈H->(x₀,ab,b2)∈H->(x₀,aR,b1)∈H->(x₀,aR,b2)∈H->
     (x₁,ab,b1)∈H->(x₁,ab,b2)∈H->(x₁,aR,b1)∈H->(x₁,aR,b2)∈H->False:=by
 intro x₀ x₁ ab aR b1 b2 hx hy hz f4 f5 f6 f7 f8 f9 fa fb
 let e:Fin 8->ℕ×ℕ×ℕ:=
   ![(x₀,ab,b1),(x₀,ab,b2),(x₀,aR,b1),(x₀,aR,b2),
     (x₁,ab,b1),(x₁,ab,b2),(x₁,aR,b1),(x₁,aR,b2)]
 let v:Fin 8->ℕ:=fun i=>(e i).1*(e i).2.1*(e i).2.2
 have c0:∀i:Fin 8,e i∈H:=fun i=>by fin_cases i<;>assumption
 have bR:∀i:Fin 8,v i∈A:=fun i=>f1 _ (c0 i)
 have b5:l3 v:=fun i j hij=>by
   have heq:=hinj (c0 i) (c0 j) hij
   fin_cases i<;>fin_cases j<;>simp[e]at heq⊢<;>tauto
 let m:ℕ:=x₀*x₁*ab*aR*b1*b2
 let b3 (a b:ℕ):ℕ×ℕ:=if a<b then(a,b)else(b,a)
 let P4:l (ℕ×ℕ):={b3 (v 0) (v 7),b3 (v 1) (v 6),b3 (v 2) (v 5),b3 (v 3) (v 4)}
 have b6:∀i j:Fin 8,i≠j->v i*v j=m->b3 (v i) (v j)∈factorPairs A m:=by
   intro i j hij f0
   have fe:v i≠v j:=fun h=>hij (b5 h)
   dsimp [b3]
   split_ifs with f2
   · exact mem_filter.mpr ⟨mem_product.mpr ⟨bR i,bR j⟩,f2,f0⟩
   · exact mem_filter.mpr ⟨mem_product.mpr ⟨bR j,bR i⟩,by omega,by linarith⟩
 have eR:P4⊆factorPairs A m:=by
   intro p hp
   simp only[P4,mem_insert,mem_singleton]at hp
   rcases hp with rfl | rfl | rfl | rfl
   · exact b6 0 7 (by decide) (by dsimp [v,e,m];ring)
   · exact b6 1 6 (by decide) (by dsimp [v,e,m];ring)
   · exact b6 2 5 (by decide) (by dsimp [v,e,m];ring)
   · exact b6 3 4 (by decide) (by dsimp [v,e,m];ring)
 have b4:∀{i₁ b7 i₂ bd:Fin 8},i₁≠i₂->i₁≠bd->b7≠i₂->b7≠bd->
     b3 (v i₁) (v b7)≠b3 (v i₂) (v bd):=by
   intro i₁ b7 i₂ bd h1 h2 h3 h4 heq
   dsimp [b3]at heq
   split_ifs at heq with ha hb hb
   · exact h1 (b5 (Prod.mk.inj heq).1)
   · exact h2 (b5 (Prod.mk.inj heq).1)
   · exact h3 (b5 (Prod.mk.inj heq).1)
   · exact h4 (b5 (Prod.mk.inj heq).1)
 have f3:P4.card=4:=by
   dsimp [P4]
   rw[ô,ô,ô,card_singleton]
   · simp only[mem_singleton]
     exact b4 (by decide) (by decide) (by decide) (by decide)
   · simp only[mem_insert,mem_singleton,not_or]
     exact⟨b4 (by decide) (by decide) (by decide) (by decide),
            b4 (by decide) (by decide) (by decide) (by decide)⟩
   · simp only[mem_insert,mem_singleton,not_or]
     exact⟨b4 (by decide) (by decide) (by decide) (by decide),
            b4 (by decide) (by decide) (by decide) (by decide),
            b4 (by decide) (by decide) (by decide) (by decide)⟩
 have fc:=hA.2 m
 have hle:=card_le_card eR
 omega
private def isSmooth (B a:ℕ):Prop:=
 ∀p∈a.primeFactors,p<=B
private noncomputable def a0 (a:ℕ):ℕ:=
 if h:a.primeFactors.Nonempty then a.primeFactors.max' h else 1
private lemma ay {a:ℕ} (h:1<a0 a):2<=a:=by
 by_contra ab;push Not at ab
 have aR:a.primeFactors= ∅ :=by
   have:a=0\/a=1:=by omega
   rcases this with rfl | rfl<;>simp
 have:a0 a=1:=by simp[a0,aR]
 omega
private lemma aB {a:ℕ} (ha:2<=a):(a0 a).Prime:=by
 have ab:a.primeFactors.Nonempty:=Nat.nonempty_primeFactors.mpr (by omega)
 simp only[a0,dif_pos ab]
 exact Ó (ji _ ab)
private lemma au {a:ℕ} (ha:2<=a):a0 a∣a:=by
 have ab:a.primeFactors.Nonempty:=Nat.nonempty_primeFactors.mpr (by omega)
 simp only[a0,dif_pos ab]
 exact Ċ (ji _ ab)
private lemma bF {a B:ℕ} (hB:1<=B):
   a0 a<=B↔isSmooth B a:=by
 by_cases ab:a.primeFactors.Nonempty
 · simp only[a0,dif_pos ab,isSmooth,Ś]
 · simp only[a0,dif_neg ab,isSmooth]
   rw[Ĉ]at ab
   simp[ab,hB]
private lemma cy {B a b:ℕ} (hb:b≠0) (ab:a∣b) (aR:isSmooth B b):
   isSmooth B a:=fun p hp=>
 aR p (Nat.mem_primeFactors.mpr ⟨Ó hp,
   (Ċ hp).trans ab,hb⟩)
private lemma bj {B D:ℕ} (hB:1<=B) (hD:1<=D):
   ∀a:ℕ,isSmooth B a->B*D<a->∃d,d∣a/\D<d/\d<=B*D:=by
 intro a
 induction a using jN with
 | h a ih=>
   intro aR bd
   have ab:2<=a:=by nlinarith
   set p:=a0 a
   have hp:p.Prime:=aB ab
   have b3:p∣a:=au ab
   have bR:p<=B:=(bF hB).mpr aR
   set a':=a/p
   have b7:p*a'=a:=Ì b3
   have b2:a'<a:=ll (by omega) hp.one_lt
   have b1:D<a':=by nlinarith
   by_cases hle:a'<=B*D
   · exact⟨a',⟨p,by linarith⟩,b1,hle⟩
   · have b6:isSmooth B a':=cy (by omega) ⟨p,by linarith⟩ aR
     obtain⟨d,hd,b4,b5⟩:=ih a' b2 b6 (by omega)
     exact⟨d,hd.trans ⟨p,by linarith⟩,b4,b5⟩
private lemma dh {Y a:ℕ} (hY:1<=Y) (ab:isSmooth Y a) (f0:Y^6<a):
   ∃x y z,Y<x/\Y<y/\Y<z/\x*y*z=a:=by
 have h1:Y*Y<a:=by
   have:Y*Y<=Y^6:=by
     have:Y^2<=Y^6:=hG hY (by omega)
     linarith[sq Y]
   omega
 obtain⟨d₁,b4,b7,aR⟩:=bj hY hY a ab h1
 set b:=a/d₁
 have bR:d₁*b=a:=Ì b4
 have eR:Y^4<b:=by
   by_contra hle;push Not at hle
   have:d₁*b<=(Y*Y)*Y^4:=ä aR hle
   have:(Y*Y)*Y^4=Y^6:=by ring
   omega
 have b2:Y*Y<b:=by
   have:Y*Y<=Y^4:=by
     have:Y^2<=Y^4:=hG hY (by omega)
     linarith[sq Y]
   omega
 have b6:isSmooth Y b:=cy (by omega) ⟨d₁,by linarith⟩ ab
 obtain⟨d₂,b5,bd,b1⟩:=bj hY hY b b6 b2
 set c:=b/d₂
 have c0:d₂*c=b:=Ì b5
 have b3:Y<c:=by
   by_contra hle;push Not at hle
   have:d₂*c<=(Y*Y)*Y:=ä b1 hle
   have:(Y*Y)*Y<=Y^4:=by
     have:Y^3<=Y^4:=hG hY (by omega)
     linarith[pow_succ Y 2,sq Y]
   omega
 exact⟨d₁,d₂,c,b7,bd,b3,by nlinarith⟩
private lemma cF (M:ℕ):
   ∑c∈P (M+1),2^c+1=2^(M+1):=by
 induction M with
 | zero=>simp
 | succ k ih=>rw[ż,pow_succ];omega
private lemma dT {C:ℕ} {X:D} (hX:16<=X) (f8:((2^C:ℕ):D)<=X):
   ∑c∈P (C+1),((2^c:ℕ):D)/Q ((2^(c+1):ℕ):D)<=
     6*X/Q X:=by
 have b6:0<Q 2:=v (by norm_num)
 have b7:0<Q X:=v (by linarith)
 have b4:∑c∈P (C+1),((2^c:ℕ):D)/Q ((2^(c+1):ℕ):D)=
     ((∑c∈(P (C+1)).filter (fun c=>((2^(c+1):ℕ):D)<=J X),
         ((2^c:ℕ):D)/Q ((2^(c+1):ℕ):D))+
      (∑c∈(P (C+1)).filter (fun c=>¬(((2^(c+1):ℕ):D)<=J X)),
         ((2^c:ℕ):D)/Q ((2^(c+1):ℕ):D))):=
   (Finset.sum_filter_add_sum_filter_not _ _ _).symm
 have f3:∑c∈(P (C+1)).filter (fun c=>((2^(c+1):ℕ):D)<=J X),
     ((2^c:ℕ):D)/Q ((2^(c+1):ℕ):D)<=2*X/Q X:=by
   let ab:=(P (C+1)).filter (fun c=>((2^(c+1):ℕ):D)<=J X)
   by_cases aR:ab.Nonempty
   · let M:=ab.max' aR
     have b5:M∈ab:=ji ab aR
     have f4:((2^(M+1):ℕ):D)<=J X:=(mem_filter.mp b5).2
     have bR:ab⊆P (M+1):=fun c hc=>
       mem_range.mpr (Ė (Ŕ ab c hc))
     have f0:(1/2:D)<=Q 2:=by
       have:E (1/2:D)<=2:=by
         have h1:E 1<=3:=Real.exp_one_lt_d9.le.trans (by norm_num)
         have h2:(E (1/2:D))^2=E 1:=by
           rw[sq,←č];norm_num
         nlinarith[Ô (1/2:D)]
       exact(Ŗ (by norm_num)).mpr this
     have b2:∀c∈ab,((2^c:ℕ):D)/Q ((2^(c+1):ℕ):D)<=2*((2^c:ℕ):D):=by
       intro c _
       have b3:Q 2<=Q ((2^(c+1):ℕ):D):=by
         apply d (by norm_num)
         have:2<=2^(c+1):=Ţ (by omega) 2
         exact_mod_cast this
       rw[div_le_iff₀ (b6.trans_le b3)]
       have:(0:D)<=((2^c:ℕ):D):=by positivity
       nlinarith
     have b1:∑c∈P (M+1),((2^c:ℕ):D)<=((2^(M+1):ℕ):D):=by
       have bd:∑c∈P (M+1),2^c+1=2^(M+1):=by
         induction M with
         | zero=>simp
         | succ k ih=>rw[ż,pow_succ];omega
       have:(∑c∈P (M+1),2^c:ℕ)<=2^(M+1):=by omega
       exact_mod_cast this
     have f1:J X<=X/Q X:=by
       rw[le_div_iff₀ b7]
       have f9:J X*J X=X:=õ (by linarith)
       have fa:2<=X^(1/4:D):=by
         have:(2:D)^(4:D)<=X:=by norm_num;linarith
         calc(2:D)=((2:D)^(4:D))^(1/4:D):=by rw[←Ā (by norm_num)];norm_num
           _<=X^(1/4:D):=ć (by positivity) this (by norm_num)
       have f6:(X^(1/4:D))^2=J X:=by
         rw[s,←ÿ (X^(1/4:D)) 2,←Ā (by linarith)]
         norm_num
       have f5:Q X=4*Q (X^(1/4:D)):=by
         rw[Real.log_rpow (by linarith)];ring
       have f2:Q (X^(1/4:D))<=X^(1/4:D)-1:=
         Õ (by linarith)
       have eR:Q X<=J X:=by nlinarith[sq_nonneg (X^(1/4:D)-2)]
       nlinarith[ê X]
     calc∑c∈ab,((2^c:ℕ):D)/Q ((2^(c+1):ℕ):D)
         <=∑c∈ab,2*((2^c:ℕ):D):=Ë b2
       _<=∑c∈P (M+1),2*((2^c:ℕ):D):=
           æ bR (fun _ _ _=>by positivity)
       _=2*∑c∈P (M+1),((2^c:ℕ):D):=(ā _ _ _).symm
       _<=2*((2^(M+1):ℕ):D):=i b1 (by norm_num)
       _<=2*J X:=by linarith
       _<=2*(X/Q X):=by linarith
       _=2*X/Q X:=by ring
   · rw[Ĉ]at aR
     simp only[ab]at aR
     rw[aR,k0]
     positivity
 have f7:∑c∈(P (C+1)).filter (fun c=>¬(((2^(c+1):ℕ):D)<=J X)),
     ((2^c:ℕ):D)/Q ((2^(c+1):ℕ):D)<=4*X/Q X:=by
   have b2:∀c∈(P (C+1)).filter (fun c=>¬(((2^(c+1):ℕ):D)≤J X)),
       ((2^c:ℕ):D)/Q ((2^(c+1):ℕ):D)<=(2/Q X)*((2^c:ℕ):D):=by
     intro c hc
     have c0:J X<((2^(c+1):ℕ):D):=lt_of_not_ge (mem_filter.mp hc).2
     have b3:Q X/2<=Q ((2^(c+1):ℕ):D):=by
       rw[←ir (by linarith)]
       exact d (Real.sqrt_pos.mpr (by linarith)) c0.le
     calc((2^c:ℕ):D)/Q ((2^(c+1):ℕ):D)
         <=((2^c:ℕ):D)/(Q X/2):=
           div_le_div_of_nonneg_left (by positivity) (by positivity) b3
       _=(2/Q X)*((2^c:ℕ):D):=by ring
   have b1:∑c∈P (C+1),((2^c:ℕ):D)<=2*X:=by
     have bd:=cF C
     have:(∑c∈P (C+1),2^c:ℕ)<=2*2^C:=by rw[←pow_succ'];omega
     have hR:∑c∈P (C+1),((2^c:ℕ):D)<=2*((2^C:ℕ):D):=by exact_mod_cast this
     linarith
   calc∑c∈(P (C+1)).filter (fun c=>¬(((2^(c+1):ℕ):D)<=J X)),
         ((2^c:ℕ):D)/Q ((2^(c+1):ℕ):D)
       <=∑c∈(P (C+1)).filter (fun c=>¬(((2^(c+1):ℕ):D)<=J X)),
         (2/Q X)*((2^c:ℕ):D):=Ë b2
     _<=∑c∈P (C+1),(2/Q X)*((2^c:ℕ):D):=
         æ (jK _ _) (fun _ _ _=>by positivity)
     _=(2/Q X)*∑c∈P (C+1),((2^c:ℕ):D):=(ā _ _ _).symm
     _<=(2/Q X)*(2*X):=i b1 (by positivity)
     _=4*X/Q X:=by ring
 rw[b4]
 linarith[show 2*X/Q X+4*X/Q X=6*X/Q X by ring]
private lemma el (B:ℕ):
   ∑b∈P B,(1:D)/((b:D)+1)<=Q ((B:D)+1)+1:=by
 induction B with
 | zero=>simp
 | succ k ih=>
   cases k with
   | zero=>
     simp only[Finset.range_one,Finset.sum_singleton,jF,zero_add,div_one,Ŷ]
     have:0<=Q (2:D):=î (by norm_num)
     norm_num;linarith
   | succ m=>
     have h1:∀N:ℕ,1<=N->∑b∈P N,(1:D)/((b:D)+1)<=Q (N:D)+1:=by
       intro N hN
       induction N,hN using k1 with
       | base=>simp
       | succ r hr ih'=>
         rw[ż]
         have ab:(0:D)<(r:D):=by exact_mod_cast(show 0<r by omega)
         have aR:(0:D)<(r:D)+1:=by positivity
         have b1:(1:D)/((r:D)+1)<=Q ((r:D)+1)-Q (r:D):=by
           rw[←Ď aR.ne' ab.ne']
           have h:=Real.one_sub_inv_le_log_of_pos (div_pos aR ab)
           have heq:1-(((r:D)+1)/(r:D))⁻¹=1/((r:D)+1):=by
             field_simp[ab.ne',aR.ne'];ring
           linarith
         have hcast:((r+1:ℕ):D)=(r:D)+1:=by push_cast;ring
         rw[hcast]
         linarith
     have h2:=h1 (m+2) (by omega)
     have h3:Q ((m+2:ℕ):D)<=Q (((m+1+1:ℕ):D)+1):=
       d (by positivity) (by push_cast;linarith)
     exact h2.trans (by linarith)
private lemma eA {n Y:ℕ} (hn:4<=n) (hY:4<=Y)
   {A:l ℕ} (hA:admissible n A):
   ((A.filter fun a=>∃x y z,Y<x/\Y<y/\Y<z/\x*y*z=a).card:D)<=
     48*(((M 2 n+1:ℕ):D)^3)*(n:D)/(Y:D)^(1/4:D):=by
 let S:=A.filter fun a=>∃x y z,Y<x/\Y<y/\Y<z/\x*y*z=a
 let ab:ℕ->ℕ×ℕ×ℕ:=fun a=>
   if h:∃x y z,Y<x/\Y<y/\Y<z/\x*y*z=a then
     (h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.choose)
   else(0,0,0)
 have b2:∀a∈S,Y<(ab a).1/\Y<(ab a).2.1/\Y<(ab a).2.2/\
     (ab a).1*(ab a).2.1*(ab a).2.2=a:=fun a ha=>by
   have h:=(mem_filter.mp ha).2
   simp only[ab,dif_pos h]
   exact h.choose_spec.choose_spec.choose_spec
 let K:=M 2 n+1
 let box (b1:ℕ×ℕ×ℕ):l ℕ:=
   S.filter fun a=>
     M 2 (ab a).1=b1.1/\M 2 (ab a).2.1=b1.2.1/\M 2 (ab a).2.2=b1.2.2
 have fq:S⊆(P K×ˢ (P K×ˢ P K)).biUnion box:=by
   intro a ha
   have fB:=(mem_filter.mp ha).1
   have b7:a<=n:=(mem_Icc.mp (hA.1 fB)).2
   obtain⟨f7,f8,f9,b6⟩:=b2 a ha
   have fx:(ab a).1<=n:=by
     have f1:1<=(ab a).2.1:=by omega
     have f2:1<=(ab a).2.2:=by omega
     calc(ab a).1=(ab a).1*1*1:=by ring
       _<=(ab a).1*(ab a).2.1*(ab a).2.2:=ä (û _ f1) f2
       _=a:=b6
       _<=n:=b7
   have fy:(ab a).2.1<=n:=by
     have f0:1<=(ab a).1:=by omega
     have f2:1<=(ab a).2.2:=by omega
     calc(ab a).2.1=1*(ab a).2.1*1:=by ring
       _<=(ab a).1*(ab a).2.1*(ab a).2.2:=ä (Ć _ f0) f2
       _=a:=b6
       _<=n:=b7
   have fA:(ab a).2.2<=n:=by
     have f0:1<=(ab a).1:=by omega
     have f1:1<=(ab a).2.1:=by omega
     calc(ab a).2.2=1*1*(ab a).2.2:=by ring
       _<=(ab a).1*(ab a).2.1*(ab a).2.2:=Ć _ (ä f0 f1)
       _=a:=b6
       _<=n:=b7
   refine mem_biUnion.mpr ⟨(M 2 (ab a).1,M 2 (ab a).2.1,M 2 (ab a).2.2), ?_, ?_⟩
   · exact mem_product.mpr ⟨mem_range.mpr (Ė (Ĵ (b:=2) fx)),
       mem_product.mpr ⟨mem_range.mpr (Ė (Ĵ (b:=2) fy)),
         mem_range.mpr (Ė (Ĵ (b:=2) fA))⟩⟩
   · exact mem_filter.mpr ⟨ha,rfl,rfl,rfl⟩
 have fa:∀b1∈P K×ˢ (P K×ˢ P K),
     ((box b1).card:D)<=48*(n:D)/(Y:D)^(1/4:D):=by
   intro⟨i,j,k⟩ _
   by_cases eR:(box (i,j,k)).Nonempty
   · obtain⟨aR,f5⟩:=eR
     have f3:=(mem_filter.mp f5).1
     have ft:aR<=n:=(mem_Icc.mp (hA.1 (mem_filter.mp f3).1)).2
     obtain⟨f7,f8,f9,fc⟩:=b2 aR f3
     obtain⟨hi,hj,hk⟩:=(mem_filter.mp f5).2
     dsimp only at hi hj hk
     have fi:Y<2^(i+1):=by rw[←hi];exact f7.trans (Ù (by decide) _)
     have fk:Y<2^(j+1):=by rw[←hj];exact f8.trans (Ù (by decide) _)
     have fm:Y<2^(k+1):=by rw[←hk];exact f9.trans (Ù (by decide) _)
     have fj:2^i<=(ab aR).1:=by rw[←hi];exact Ü 2 (by omega)
     have fl:2^j<=(ab aR).2.1:=by rw[←hj];exact Ü 2 (by omega)
     have fo:2^k<=(ab aR).2.2:=by rw[←hk];exact Ü 2 (by omega)
     have fh:2^i*2^j*2^k<=n:=by
       calc 2^i*2^j*2^k<=(ab aR).1*(ab aR).2.1*(ab aR).2.2:=
             ä (ä fj fl) fo
         _=aR:=fc
         _<=n:=ft
     let H:=(box (i,j,k)).image ab
     have fe:H.card=(box (i,j,k)).card:=
       ě fun a₁ b4 a₂ b5 heq=>by
         have h1:=(b2 a₁ (mem_filter.mp b4).1).2.2.2
         have h2:=(b2 a₂ (mem_filter.mp b5).1).2.2.2
         rw[←h1,←h2,heq]
     have fp:H⊆ø (2^i) (2^(i+1))×ˢ
         (ø (2^j) (2^(j+1))×ˢ ø (2^k) (2^(k+1))):=by
       intro t ht
       rcases mem_image.mp ht with⟨a,ha,rfl⟩
       have fC:=(mem_filter.mp ha).1
       obtain⟨hx,hy,hz,_⟩:=b2 a fC
       obtain⟨bd,bR,c0⟩:=(mem_filter.mp ha).2
       dsimp only at bd bR c0
       refine mem_product.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩,mem_product.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩,mem_Ico.mpr ⟨?_, ?_⟩⟩⟩
       · rw[←bd];exact Ü 2 (by omega)
       · rw[←bd];exact Ù (by decide) _
       · rw[←bR];exact Ü 2 (by omega)
       · rw[←bR];exact Ù (by decide) _
       · rw[←c0];exact Ü 2 (by omega)
       · rw[←c0];exact Ù (by decide) _
     have fu:=bH hA (H:=H)
       (fun t ht=>by
         rcases mem_image.mp ht with⟨a,ha,rfl⟩
         rw[(b2 a (mem_filter.mp ha).1).2.2.2]
         exact(mem_filter.mp (mem_filter.mp ha).1).1)
       (fun fI fv fJ fw heq=>by
         rcases mem_image.mp fv with⟨a₁,b4,rfl⟩
         rcases mem_image.mp fw with⟨a₂,b5,rfl⟩
         have h1:=(b2 a₁ (mem_filter.mp b4).1).2.2.2
         have h2:=(b2 a₂ (mem_filter.mp b5).1).2.2.2
         dsimp only at heq;rw[h1,h2]at heq;subst heq;rfl)
     have b3:∀m:ℕ,((ø (2^m) (2^(m+1))).card:D)<=((2^m:ℕ):D):=fun m=>by
       rw[jm,show 2^(m+1)-2^m=2^m by rw[pow_succ];omega]
     have f6:=cK fp fu (b3 i) (b3 j) (b3 k)
       (by positivity) (by positivity) (by positivity)
     rw[fe]at f6
     have ff:(Y:D)/2<= min ((2^i:ℕ):D) (min ((2^j:ℕ):D) ((2^k:ℕ):D)):=by
       have fD:(Y:D)/2<=((2^i:ℕ):D):=by
         have:(Y:D)<2*((2^i:ℕ):D):=by exact_mod_cast(show Y<2*2^i by rw[←pow_succ'];exact fi)
         linarith
       have fE:(Y:D)/2<=((2^j:ℕ):D):=by
         have:(Y:D)<2*((2^j:ℕ):D):=by exact_mod_cast(show Y<2*2^j by rw[←pow_succ'];exact fk)
         linarith
       have fF:(Y:D)/2<=((2^k:ℕ):D):=by
         have:(Y:D)<2*((2^k:ℕ):D):=by exact_mod_cast(show Y<2*2^k by rw[←pow_succ'];exact fm)
         linarith
       exact le_min fD (le_min fE fF)
     have fG:((2^i:ℕ):D)*((2^j:ℕ):D)*((2^k:ℕ):D)<=(n:D):=by exact_mod_cast fh
     have fH:(2:D)^(1/4:D)<=2:=by
       calc(2:D)^(1/4:D)<=(2:D)^(1:D):=Ú (by norm_num) (by norm_num)
         _=2:=ı 2
     have f4:(0:D)<(Y:D):=by positivity
     calc((box (i,j,k)).card:D)
         <=3*(((2^i:ℕ):D)*((2^j:ℕ):D)*((2^k:ℕ):D))/
             (min ((2^i:ℕ):D) (min ((2^j:ℕ):D) ((2^k:ℕ):D)))^(1/4:D):=f6
       _<=3*(n:D)/((Y:D)/2)^(1/4:D):=by
           apply div_le_div₀ (by positivity) (by linarith) (by positivity)
           exact ć (by positivity) ff (by norm_num)
       _=3*(2:D)^(1/4:D)*(n:D)/(Y:D)^(1/4:D):=by
           rw[jG f4.le (by norm_num:(0:D)<=2)]
           field_simp[(ĭ f4 _).ne',(ĭ (by norm_num:(0:D)<2) _).ne']
       _<=48*(n:D)/(Y:D)^(1/4:D):=by
           apply Á _ (by positivity)
           nlinarith[show(0:D)<=(n:D) by positivity]
   · rw[Ĉ]at eR
     rw[eR,jA,jF]
     positivity
 have fb:S.card<=∑b1∈P K×ˢ (P K×ˢ P K),(box b1).card:=
   (card_le_card fq).trans ŗ
 calc(S.card:D)<=∑b1∈P K×ˢ (P K×ˢ P K),((box b1).card:D):=by
       exact_mod_cast fb
   _<=∑_ijk∈P K×ˢ (P K×ˢ P K),(48*(n:D)/(Y:D)^(1/4:D)):=
       Ë fa
   _=((P K×ˢ (P K×ˢ P K)).card:D)*(48*(n:D)/(Y:D)^(1/4:D)):=by
       rw[đ,nsmul_eq_mul]
   _=48*((K:D)^3)*(n:D)/(Y:D)^(1/4:D):=by
       simp only[ļ,kO,ĸ];ring
private lemma cB {u v:D} (hu:E 1<=u) (aR:u<=v):
   u/Q u<=v/Q v:=by
 have ab:0<u:=(Ô 1).trans_le hu
 have b1:0<v:=ab.trans_le aR
 have b4:1<=Q u:=(Ŗ ab).mpr hu
 have b5:1<=Q v:=b4.trans (d ab aR)
 rw[div_le_div_iff₀ (by linarith) (by linarith)]
 have b3:Q v-Q u=Q (v/u):=(Ď b1.ne' ab.ne').symm
 have b2:Q (v/u)<=v/u-1:=Õ (div_pos b1 ab)
 have hmul:u*(v/u-1)=v-u:=by field_simp[ab.ne']
 have h1:u*(Q v-Q u)<=v-u:=by
   rw[b3]
   calc u*Q (v/u)<=u*(v/u-1):=i b2 ab.le
     _=v-u:=hmul
 nlinarith
private lemma dR {n W Z Y R:ℕ}
   (hW:4<=W) (fF:W<=Z) (fw:Z<=Y)
   (fB:(W:D)/2<=10*((Z:D)/Q (Z:D)))
   {A:l ℕ} (hA:admissible n A)
   {a b c:ℕ} (f5:W<=2^(a+1)) (f6:Z<2^(b+1)):
   let b5:=A.filter fun x=>
     let q:=a0 x;let r:=a0 (x/q);let s:=(x/q)/r
     Y<q/\Z<r/\r<q/\W<= s/\s<R
   let ab (x:ℕ):ℕ×ℕ×ℕ:=((x/a0 x)/a0 (x/a0 x),a0 (x/a0 x),a0 x)
   let box:=b5.filter fun x=>
     M 2 (ab x).1=a/\M 2 (ab x).2.1=b/\M 2 (ab x).2.2=c
   (box.card:D)<=
     3*(((2^a:ℕ):D)*(10*((2^(b+1):ℕ):D)/Q ((2^(b+1):ℕ):D))*
       (10*((2^(c+1):ℕ):D)/Q ((2^(c+1):ℕ):D)))/
     ((W:D)/2)^(1/4:D):=by
 intro b5 ab box
 have b1:∀x∈b5,(ab x).1*(ab x).2.1*(ab x).2.2=x:=by
   intro x hx
   obtain⟨_,fx,fy,_,_,_⟩:=mem_filter.mp hx
   have bR:2<=x:=ay (by omega)
   have bd:2<=x/a0 x:=ay (by omega)
   dsimp only[ab]
   rw[ù (au bd),ù (au bR)]
 by_cases b6:box.Nonempty
 · obtain⟨x₁,b2⟩:=b6
   have ff:=(mem_filter.mp b2).1
   obtain⟨_,fC,_,_,_,_⟩:=mem_filter.mp ff
   obtain⟨_,_,fj⟩:=(mem_filter.mp b2).2
   have f7:Y<2^(c+1):=by
     have:=Ù (by decide:1<2) (ab x₁).2.2
     rw[fj]at this;dsimp only[ab]at this;omega
   let H:=box.image ab
   have f3:H.card=box.card:=
     ě fun x hx y hy heq=>by
       have h1:=b1 x (mem_filter.mp hx).1
       have h2:=b1 y (mem_filter.mp hy).1
       rw[←h1,←h2,heq]
   let b7:=ø (2^a) (2^(a+1))
   let b3:=(ø (2^b) (2^(b+1))).filter o
   let b4:=(ø (2^c) (2^(c+1))).filter o
   have f8:H⊆b7×ˢ (b3×ˢ b4):=by
     intro t ht
     rcases mem_image.mp ht with⟨x,hx,rfl⟩
     have fA:=(mem_filter.mp hx).1
     obtain⟨fH,fx,fy,_,fG,_⟩:=mem_filter.mp fA
     obtain⟨f0,f1,f2⟩:=(mem_filter.mp hx).2
     have bR:2<=x:=ay (by omega)
     have fk:(ab x).2.2.Prime:=aB bR
     have bd:2<=x/a0 x:=ay (by omega)
     have fl:(ab x).2.1.Prime:=aB bd
     refine mem_product.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩,mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩,fl⟩,
       mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩,fk⟩⟩⟩
     · rw[←f0];exact Ü 2 (by dsimp only[ab];omega)
     · rw[←f0];exact Ù (by decide) _
     · rw[←f1];exact Ü 2 (by dsimp only[ab];omega)
     · rw[←f1];exact Ù (by decide) _
     · rw[←f2];exact Ü 2 (by dsimp only[ab];omega)
     · rw[←f2];exact Ù (by decide) _
   have fh:=bH hA (H:=H)
     (fun t ht=>by
       rcases mem_image.mp ht with⟨x,hx,rfl⟩
       rw[b1 x (mem_filter.mp hx).1]
       exact(mem_filter.mp (mem_filter.mp hx).1).1)
     (fun fD fm fE fo heq=>by
       rcases mem_image.mp fm with⟨x₁,b2,rfl⟩
       rcases mem_image.mp fo with⟨fq,fp,rfl⟩
       dsimp only at heq
       rw[b1 x₁ (mem_filter.mp b2).1,b1 fq (mem_filter.mp fp).1]at heq
       subst heq;rfl)
   have ft:(b7.card:D)<=((2^a:ℕ):D):=by
     simp only[b7,jm,show 2^(a+1)-2^a=2^a by rw[pow_succ];omega,le_refl]
   have fu:(b3.card:D)<=10*((2^(b+1):ℕ):D)/Q ((2^(b+1):ℕ):D):=by
     have hle:b3.card<=e (2^(b+1)):=by
       rw[aH]
       refine card_le_card fun p hp=> ?_
       have aR:=mem_filter.mp hp
       exact mem_filter.mpr ⟨mem_Icc.mpr ⟨aR.2.one_lt.le,(mem_Ico.mp aR.1).2.le⟩,aR.2⟩
     have fi:=bl (2^(b+1)) (Ţ (by omega) 2)
     have:(b3.card:D)<=(e (2^(b+1)):D):=by exact_mod_cast hle
     linarith[show 10*(((2^(b+1):ℕ):D)/Q ((2^(b+1):ℕ):D))=
       10*((2^(b+1):ℕ):D)/Q ((2^(b+1):ℕ):D) by ring]
   have fv:(b4.card:D)<=10*((2^(c+1):ℕ):D)/Q ((2^(c+1):ℕ):D):=by
     have hle:b4.card<=e (2^(c+1)):=by
       rw[aH]
       refine card_le_card fun p hp=> ?_
       have aR:=mem_filter.mp hp
       exact mem_filter.mpr ⟨mem_Icc.mpr ⟨aR.2.one_lt.le,(mem_Ico.mp aR.1).2.le⟩,aR.2⟩
     have fi:=bl (2^(c+1)) (Ţ (by omega) 2)
     have:(b4.card:D)<=(e (2^(c+1)):D):=by exact_mod_cast hle
     linarith[show 10*(((2^(c+1):ℕ):D)/Q ((2^(c+1):ℕ):D))=
       10*((2^(c+1):ℕ):D)/Q ((2^(c+1):ℕ):D) by ring]
   have fc:0<Q ((2^(b+1):ℕ):D):=
     v (by exact_mod_cast(show 1<2^(b+1) by
       have:2<=2^(b+1):=Ţ (by omega) 2;omega))
   have fe:0<Q ((2^(c+1):ℕ):D):=
     v (by exact_mod_cast(show 1<2^(c+1) by
       have:2<=2^(c+1):=Ţ (by omega) 2;omega))
   have eR:=cK f8 fh ft fu fv (by positivity) (by positivity) (by positivity)
   rw[f3]at eR
   have c0:E 1<=(Z:D):=
     Real.exp_one_lt_d9.le.trans (by linarith[show(3:D)<=(Z:D) by exact_mod_cast(show 3<=Z by omega)])
   have f9:(W:D)/2<=((2^a:ℕ):D):=by
     have:(W:D)<=2*((2^a:ℕ):D):=by exact_mod_cast(show W<=2*2^a by rw[←pow_succ'];exact f5)
     linarith
   have fa:(W:D)/2<=10*((2^(b+1):ℕ):D)/Q ((2^(b+1):ℕ):D):=by
     have h1:=cB c0 (by exact_mod_cast f6.le:(Z:D)<=((2^(b+1):ℕ):D))
     linarith[show 10*(((2^(b+1):ℕ):D)/Q ((2^(b+1):ℕ):D))=
       10*((2^(b+1):ℕ):D)/Q ((2^(b+1):ℕ):D) by ring]
   have fb:(W:D)/2<=10*((2^(c+1):ℕ):D)/Q ((2^(c+1):ℕ):D):=by
     have h1:=cB c0 (by exact_mod_cast(fw.trans f7.le):(Z:D)<=((2^(c+1):ℕ):D))
     linarith[show 10*(((2^(c+1):ℕ):D)/Q ((2^(c+1):ℕ):D))=
       10*((2^(c+1):ℕ):D)/Q ((2^(c+1):ℕ):D) by ring]
   have f4:(W:D)/2<= min ((2^a:ℕ):D)
       (min (10*((2^(b+1):ℕ):D)/Q ((2^(b+1):ℕ):D))
         (10*((2^(c+1):ℕ):D)/Q ((2^(c+1):ℕ):D))):=
     le_min f9 (le_min fa fb)
   exact eR.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
     (ć (by positivity) f4 (by norm_num)))
 · rw[Ĉ]at b6
   rw[b6,jA,jF]
   have fc:0<Q ((2^(b+1):ℕ):D):=
     v (by exact_mod_cast(show 1<2^(b+1) by
       have:2<=2^(b+1):=Ţ (by omega) 2;omega))
   have fe:0<Q ((2^(c+1):ℕ):D):=
     v (by exact_mod_cast(show 1<2^(c+1) by
       have:2<=2^(c+1):=Ţ (by omega) 2;omega))
   positivity
private lemma et {n W Z Y R:ℕ}
   (hn:256<=n) (hW:4<=W) (g0:4*W<=Z) (fR:Z<=Y) (hR:2*R*R<=n)
   (fq:(W:D)/2<=10*((Z:D)/Q (Z:D)))
   {A:l ℕ} (hA:admissible n A):
   ((A.filter fun a=>
       let q:=a0 a
       let r:=a0 (a/q)
       let s:=(a/q)/r
       Y<q/\Z<r/\r<q/\W<= s/\s<R).card:D)<=
     120000*((n:D)/Q (n:D))/((W:D)/2)^(1/4:D)*
       ((M 2 R+1:ℕ):D)*(Q ((M 2 n+2:ℕ):D)+1):=by
 let b1:=A.filter fun a=>
   let q:=a0 a
   let r:=a0 (a/q)
   let s:=(a/q)/r
   Y<q/\Z<r/\r<q/\W<= s/\s<R
 let aR (a:ℕ):ℕ×ℕ×ℕ:=((a/a0 a)/a0 (a/a0 a),a0 (a/a0 a),a0 a)
 have b6:∀a∈b1,(aR a).1*(aR a).2.1*(aR a).2.2=a:=by
   intro a ha
   obtain⟨_,fW,fX,_,_,_⟩:=mem_filter.mp ha
   have fS:2<=a:=ay (by omega)
   have fL:a0 a∣a:=au fS
   have fO:2<=a/a0 a:=ay (by omega)
   have fN:a0 (a/a0 a)∣a/a0 a:=au fO
   dsimp [aR]
   calc(a/a0 a)/a0 (a/a0 a)*a0 (a/a0 a)*a0 a
       =(a/a0 a)*a0 a:=by rw[ù fN]
     _=a:=ù fL
 let Ka:=M 2 R+1
 let Kb:=M 2 n+1
 let box (a b c:ℕ):l ℕ:=
   b1.filter fun x=>
     M 2 (aR x).1=a/\M 2 (aR x).2.1=b/\M 2 (aR x).2.2=c
 have ft:∀a∈P Ka,∀b∈P Kb,
     ((b1.filter fun x=>M 2 (aR x).1=a/\M 2 (aR x).2.1=b).card:D)<=
       120000*((n:D)/Q (n:D))/((W:D)/2)^(1/4:D)*
         (1/((b:D)+1)):=by
   intro a ha b hb
   let b2:=b1.filter fun x=>M 2 (aR x).1=a/\M 2 (aR x).2.1=b
   by_cases bR:b2.Nonempty
   · obtain⟨x₀,f9⟩:=bR
     have f8:=(mem_filter.mp f9).1
     obtain⟨fF,fC,fD,f6,fE,f7⟩:=mem_filter.mp f8
     obtain⟨eR,f0⟩:=(mem_filter.mp f9).2
     dsimp only[aR]at fC fD f6 fE f7 eR f0⊢
     have bd:=b6 x₀ f8
     have c0:x₀<=n:=(mem_Icc.mp (hA.1 fF)).2
     have b4:2^a<=(aR x₀).1:=by dsimp only[aR];rw[←eR];exact Ü 2 (by omega)
     have fv:W<=2^(a+1):=by
       have:=Ù (by decide:1<2) ((x₀/a0 x₀)/a0 (x₀/a0 x₀))
       rw[eR]at this;omega
     have b5:2^b<=(aR x₀).2.1:=by dsimp only[aR];rw[←f0];exact Ü 2 (by omega)
     have fx:Z<2^(b+1):=by
       have:=Ù (by decide:1<2) (a0 (x₀/a0 x₀))
       rw[f0]at this;omega
     have f5:2^a<R:=b4.trans_lt f7
     set X:D:=(n:D)/(((2^a:ℕ):D)*((2^b:ℕ):D))
     have b7:0<2^a*2^b:=by positivity
     have fi:2^a*2^b<=n:=by
       have h1:2^a*2^b<=(aR x₀).1*(aR x₀).2.1:=ä b4 b5
       have h2:1<=(aR x₀).2.2:=by dsimp only[aR];omega
       calc 2^a*2^b=(2^a*2^b)*1:=by ring
         _<=((aR x₀).1*(aR x₀).2.1)*(aR x₀).2.2:=ä h1 h2
         _=x₀:=bd
         _<=n:=c0
     have fH:(n:D)/((2^a:ℕ):D)<=X^2:=by
       have h1:2^a*(2^b*2^b)<=n:=by
         have fj:2^b<=(aR x₀).2.2:=b5.trans f6.le
         calc 2^a*(2^b*2^b)=2^a*2^b*2^b:=by ring
           _<=(aR x₀).1*(aR x₀).2.1*(aR x₀).2.2:=
             ä (ä b4 b5) fj
           _=x₀:=bd
           _<=n:=c0
       have f1:((2^a:ℕ):D)*((2^b:ℕ):D)^2<=(n:D):=by
         have fa:((2^a*(2^b*2^b):ℕ):D)<=(n:D):=by exact_mod_cast h1
         rw[ĸ,ĸ,←sq]at fa
         exact fa
       dsimp [X]
       rw[div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
       have:(n:D)*(((2^a:ℕ):D)*((2^b:ℕ):D))^2=
           (n:D)*((2^a:ℕ):D)*(((2^a:ℕ):D)*((2^b:ℕ):D)^2):=by ring
       rw[this]
       nlinarith[show(0:D)<=(n:D)*((2^a:ℕ):D) by positivity]
     have fp:16<=X:=by
       dsimp [X]
       rw[le_div_iff₀ (by positivity)]
       have h1:16*(2^a*2^b)<=n:=by
         have fP:16<=(aR x₀).2.2:=by dsimp only[aR];omega
         calc 16*(2^a*2^b)=2^a*2^b*16:=by ring
           _<=(aR x₀).1*(aR x₀).2.1*(aR x₀).2.2:=
             ä (ä b4 b5) fP
           _=x₀:=bd
           _<=n:=c0
       have f1:((16*(2^a*2^b):ℕ):D)<=(n:D):=by exact_mod_cast h1
       rw[ĸ,ĸ,ke]at f1
       exact f1
     have fo:Q (n:D)/4<=Q X:=by
       have h1:(n:D)<=X^4:=by
         have fG:((2^a:ℕ):D)^2<=(n:D):=by
           have fw:2^a*2^a<=n:=
             (ä f5.le f5.le).trans ((by nlinarith:R*R<=2*R*R).trans hR)
           rw[sq];exact_mod_cast fw
         have fY:((2^a:ℕ):D)<=J (n:D):=Ĥ fG
         have fB:J (n:D)<=X^2:=by
           have:J (n:D)<=(n:D)/((2^a:ℕ):D):=by
             rw[le_div_iff₀ (by positivity)]
             calc J (n:D)*((2^a:ℕ):D)<=J (n:D)*J (n:D):=by gcongr
               _=(n:D):=õ (by positivity)
           exact this.trans fH
         calc(n:D)=(J (n:D))^2:=(Ğ (by positivity)).symm
           _<=(X^2)^2:=pow_le_pow_left₀ (ê _) fB 2
           _=X^4:=by ring
       have h2:Q (n:D)<=Q (X^4):=d (by positivity) h1
       rw[ë]at h2
       norm_num at h2
       linarith
     let C:=M 2 (n/(2^a*2^b))
     have fu:((2^C:ℕ):D)<=X:=by
       have h1:2^C<=n/(2^a*2^b):=Ü 2 (by
         have:1<=n/(2^a*2^b):=į fi b7
         omega)
       have h2:2^C*(2^a*2^b)<=n:=(z b7).mp h1
       dsimp [X]
       rw[le_div_iff₀ (by positivity)]
       have fb:((2^C*(2^a*2^b):ℕ):D)<=(n:D):=by exact_mod_cast h2
       rw[ĸ,ĸ]at fb
       exact fb
     have fk:b2⊆(P (C+1)).biUnion (fun c=>box a b c):=by
       intro x hx
       have f3:=(mem_filter.mp hx).1
       obtain⟨f2,fW,fX,g2,g3,fc⟩:=mem_filter.mp f3
       obtain⟨fe,ff⟩:=(mem_filter.mp hx).2
       have hmul:=b6 x f3
       have fh:x<=n:=(mem_Icc.mp (hA.1 f2)).2
       have fK:(aR x).2.2<=n/(2^a*2^b):=by
         rw[z b7]
         have h1:2^a<=(aR x).1:=by rw[←fe];exact Ü 2 (by dsimp only[aR];omega)
         have h2:2^b<=(aR x).2.1:=by rw[←ff];exact Ü 2 (by dsimp only[aR];omega)
         calc(aR x).2.2*(2^a*2^b)=2^a*2^b*(aR x).2.2:=by ring
           _<=(aR x).1*(aR x).2.1*(aR x).2.2:=Ć _ (ä h1 h2)
           _=x:=hmul
           _<=n:=fh
       refine mem_biUnion.mpr ⟨M 2 (aR x).2.2,
         mem_range.mpr (Ė (Ĵ (b:=2) fK)),
         mem_filter.mpr ⟨f3,fe,ff,rfl⟩⟩
     have fA:∀c∈P (C+1),
         ((box a b c).card:D)<=
           3*(((2^a:ℕ):D)*(10*((2^(b+1):ℕ):D)/Q ((2^(b+1):ℕ):D))*
             (10*((2^(c+1):ℕ):D)/Q ((2^(c+1):ℕ):D)))/
           ((W:D)/2)^(1/4:D):=fun c _=>
       dR hW (by omega) fR fq hA fv fx
     have fl:(b2.card:D)<=∑c∈P (C+1),((box a b c).card:D):=by
       exact_mod_cast(card_le_card fk).trans ŗ
     have f4:Q ((2^(b+1):ℕ):D)=((b:D)+1)*Q 2:=by
       rw[lN,ke,ë];push_cast;ring
     have fm:(1/2:D)<=Q 2:=by
       have:E (1/2:D)<=2:=by
         have h1:E 1<=3:=Real.exp_one_lt_d9.le.trans (by norm_num)
         have h2:(E (1/2:D))^2=E 1:=by rw[sq,←č];norm_num
         nlinarith[Ô (1/2:D)]
       exact(Ŗ (by norm_num)).mpr this
     have fJ:=dT fp fu
     calc(b2.card:D)
         <=∑c∈P (C+1),
             3*(((2^a:ℕ):D)*(10*((2^(b+1):ℕ):D)/Q ((2^(b+1):ℕ):D))*
               (10*((2^(c+1):ℕ):D)/Q ((2^(c+1):ℕ):D)))/
             ((W:D)/2)^(1/4:D):=fl.trans (Ë fA)
       _=(1200*((2^a:ℕ):D)*((2^b:ℕ):D)/
             (Q ((2^(b+1):ℕ):D)*((W:D)/2)^(1/4:D)))*
           ∑c∈P (C+1),((2^c:ℕ):D)/Q ((2^(c+1):ℕ):D):=by
           rw[ā]
           refine Ã rfl fun c _=> ?_
           have fT:((2^(b+1):ℕ):D)=2*((2^b:ℕ):D):=by rw[pow_succ'];push_cast;ring
           have fU:((2^(c+1):ℕ):D)=2*((2^c:ℕ):D):=by rw[pow_succ'];push_cast;ring
           rw[fT,fU];ring
       _<=(1200*((2^a:ℕ):D)*((2^b:ℕ):D)/
             (Q ((2^(b+1):ℕ):D)*((W:D)/2)^(1/4:D)))*(6*X/Q X):=by
           have fZ:0<Q ((2^(b+1):ℕ):D):=by rw[f4];positivity
           exact i fJ (by positivity)
       _=7200*(n:D)/(Q X*Q ((2^(b+1):ℕ):D)*((W:D)/2)^(1/4:D)):=by
           dsimp [X];field_simp[show((2^a:ℕ):D)≠0 by positivity,show((2^b:ℕ):D)≠0 by positivity];ring
       _<=7200*(n:D)/((Q (n:D)/4)*(((b:D)+1)*(1/2))*((W:D)/2)^(1/4:D)):=by
           have b3:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
           apply div_le_div_of_nonneg_left (by positivity) (by positivity)
           rw[f4]
           have:(Q (n:D)/4)*(((b:D)+1)*(1/2))<=Q X*(((b:D)+1)*Q 2):=
             mul_le_mul fo (i fm (by positivity)) (by positivity) (by linarith)
           exact À this (by positivity)
       _=57600*((n:D)/Q (n:D))/((W:D)/2)^(1/4:D)*(1/((b:D)+1)):=by
           have b3:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
           field_simp[b3.ne',show(0:D)<(b:D)+1 by positivity,
             show(0:D)<((W:D)/2)^(1/4:D) by positivity]
           ring
       _<=120000*((n:D)/Q (n:D))/((W:D)/2)^(1/4:D)*(1/((b:D)+1)):=by
           have b3:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
           have g1:0<=((n:D)/Q (n:D))/((W:D)/2)^(1/4:D)*(1/((b:D)+1)):=by positivity
           have h1:57600*((n:D)/Q (n:D))/((W:D)/2)^(1/4:D)*(1/((b:D)+1))=
               57600*(((n:D)/Q (n:D))/((W:D)/2)^(1/4:D)*(1/((b:D)+1))):=by ring
           have h2:120000*((n:D)/Q (n:D))/((W:D)/2)^(1/4:D)*(1/((b:D)+1))=
               120000*(((n:D)/Q (n:D))/((W:D)/2)^(1/4:D)*(1/((b:D)+1))):=by ring
           linarith
   · rw[Ĉ]at bR
     change(b2.card:D)<=_
     rw[bR,jA,jF]
     have b3:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
     positivity
 have fy:b1⊆(P Ka×ˢ P Kb).biUnion
     (fun ab=>b1.filter fun x=>M 2 (aR x).1=ab.1/\M 2 (aR x).2.1=ab.2):=by
   intro x hx
   obtain⟨f2,_,_,_,_,fc⟩:=mem_filter.mp hx
   have hmul:=b6 x hx
   have fh:x<=n:=(mem_Icc.mp (hA.1 f2)).2
   have fM:(aR x).2.1<=n:=by
     have h1:1<=(aR x).1:=by dsimp only[aR];have:=(mem_filter.mp hx).2.2.2.2.1;omega
     have h2:1<=(aR x).2.2:=by dsimp only[aR];have:=(mem_filter.mp hx).2.1;omega
     have h3:(aR x).2.1<=(aR x).1*(aR x).2.1:=jZ _ h1
     have h4:(aR x).1*(aR x).2.1<=(aR x).1*(aR x).2.1*(aR x).2.2:=Nat.le_mul_of_pos_right _ h2
     omega
   refine mem_biUnion.mpr ⟨(M 2 (aR x).1,M 2 (aR x).2.1),
     mem_product.mpr ⟨mem_range.mpr (Ė (Ĵ (b:=2) fc.le)),
       mem_range.mpr (Ė (Ĵ (b:=2) fM))⟩,
     mem_filter.mpr ⟨hx,rfl,rfl⟩⟩
 have fI:(b1.card:D)<=∑ab∈P Ka×ˢ P Kb,
     ((b1.filter fun x=>M 2 (aR x).1=ab.1/\M 2 (aR x).2.1=ab.2).card:D):=by
   exact_mod_cast(card_le_card fy).trans ŗ
 calc(b1.card:D)
     <=∑ab∈P Ka×ˢ P Kb,
         120000*((n:D)/Q (n:D))/((W:D)/2)^(1/4:D)*(1/((ab.2:D)+1)):=
       fI.trans (Ë fun ab hab=>ft ab.1 (mem_product.mp hab).1 ab.2 (mem_product.mp hab).2)
   _=120000*((n:D)/Q (n:D))/((W:D)/2)^(1/4:D)*
         ((Ka:D)*∑b∈P Kb,(1:D)/((b:D)+1)):=by
       rw[Finset.sum_product]
       simp only[←ā,đ,kO,nsmul_eq_mul]
   _<=120000*((n:D)/Q (n:D))/((W:D)/2)^(1/4:D)*
         ((Ka:D)*(Q ((Kb:D)+1)+1)):=by
       have b3:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
       gcongr
       exact el Kb
   _=120000*((n:D)/Q (n:D))/((W:D)/2)^(1/4:D)*
         ((M 2 R+1:ℕ):D)*(Q ((M 2 n+2:ℕ):D)+1):=by
       have fQ:(Kb:D)+1=((M 2 n+2:ℕ):D):=by dsimp [Kb];push_cast;ring
       rw[fQ];ring
private lemma ew {n W Z Y:ℕ}
   (hn:16<=n) (hW:1<=W) (gM:W<=Z) (gN:Z<=Y)
   {A:l ℕ} (hA:admissible n A)
   {s t:ℕ} (f8:1<= s) (gv:1<=t) (f9:s<W) (gw:t<W) (gu:s≠t):
   let fp:=A.filter fun a=>
     let q:=a0 a;let r:=a0 (a/q);let u:=(a/q)/r
     Y<q/\Z<r/\r<q/\1<=u/\u<W
   let I (u:ℕ):l ℕ:=(fp.filter fun a=>(a/a0 a)/a0 (a/a0 a)=u).image (fun a=>a/u)
   (((I s∩I t).card:D)<=400*((n:D)/(Q (n:D)*J (Z:D)))+40*J (n:D)):=by
 intro fp I
 have b7:∀{u m:ℕ},1<=u->u<W->m∈I u->
     let q:=a0 m;let r:=m/q
     q.Prime/\r.Prime/\Y<q/\Z<r/\r<q/\q*r=m/\u*m∈A/\m<=n:=by
   intro u m gQ gR hm
   rcases mem_image.mp hm with⟨a,ha,rfl⟩
   have fR:=(mem_filter.mp ha).1
   have ff:(a/a0 a)/a0 (a/a0 a)=u:=(mem_filter.mp ha).2
   obtain⟨fv,gr,gs,b6,_,_⟩:=mem_filter.mp fR
   have fu:2<=a:=ay (by omega)
   have bd:(a0 a).Prime:=aB fu
   have g3:a0 a∣a:=au fu
   have fq:2<=a/a0 a:=ay (by omega)
   have f3:(a0 (a/a0 a)).Prime:=aB fq
   have g4:a0 (a/a0 a)∣a/a0 a:=au fq
   have fb:u*(a0 a*a0 (a/a0 a))=a:=by
     rw[←ff]
     calc(a/a0 a)/a0 (a/a0 a)*(a0 a*a0 (a/a0 a))
         =((a/a0 a)/a0 (a/a0 a)*a0 (a/a0 a))*a0 a:=by ring
       _=(a/a0 a)*a0 a:=by rw[ù g4]
       _=a:=ù g3
   have fc:a/u=a0 a*a0 (a/a0 a):=by
     calc a/u=(u*(a0 a*a0 (a/a0 a)))/u:=by rw[fb]
       _=a0 a*a0 (a/a0 a):=Í _ (show 0<u by omega)
   have f2:a0 (a/u)=a0 a:=by
     have fk:(a0 a*a0 (a/a0 a)).primeFactors={a0 a,a0 (a/a0 a)}:=by
       ext p;simp only[kg,mem_insert,mem_singleton]
       constructor
       · rintro⟨hp,f5,_⟩
         rcases hp.dvd_mul.mp f5 with h | h
         · exact jY ((É hp bd).mp h)
         · exact i3 ((É hp f3).mp h)
       · rintro(rfl | rfl)
         · exact⟨bd,dvd_mul_right _ _,Ģ bd.ne_zero f3.ne_zero⟩
         · exact⟨f3,dvd_mul_left _ _,Ģ bd.ne_zero f3.ne_zero⟩
     have gq:(a0 a*a0 (a/a0 a)).primeFactors.Nonempty:=⟨a0 a,by rw[fk];simp⟩
     conv_lhs=>rw[fc,a0,dif_pos gq]
     apply le_antisymm
     · rw[Ś];intro p hp;rw[fk]at hp;simp only[mem_insert,mem_singleton]at hp
       rcases hp with rfl | rfl<;>omega
     · exact Ŕ _ _ (by rw[fk];simp)
   have fa:(a/u)/a0 (a/u)=a0 (a/a0 a):=by
     rw[f2,fc,Í _ bd.pos]
   refine⟨f2▸bd,fa▸f3,f2▸gr,fa▸gs,
     by rw[fa,f2];exact b6,by rw[fa,f2,fc],
     by rw[fc,fb];exact fv,(Ĳ a u).trans (mem_Icc.mp (hA.1 fv)).2⟩
 let E:l (ℕ×ℕ):=(I s∩I t).image fun m=>(m/a0 m,a0 m)
 have fD:E.card=(I s∩I t).card:=
   ě fun m₁ fZ m₂ g0 heq=>by
     have h1:=(b7 f8 f9 (mem_inter.mp fZ).1).2.2.2.2.2.1
     have h2:=(b7 f8 f9 (mem_inter.mp g0).1).2.2.2.2.2.1
     rcases Prod.mk.inj heq with⟨hr,hq⟩
     rw[←h1,←h2,hr,hq]
 have fP:∀eR f0 bR c0,eR≠f0->bR≠c0->
     (eR,bR)∈E->(eR,c0)∈E->(f0,bR)∈E->(f0,c0)∈E->False:=by
   intro eR f0 bR c0 hr hq gh gj gk gl
   have fe:∀{r q},(r,q)∈E->q.Prime/\r.Prime/\Z<r/\r<q/\s*(q*r)∈A/\t*(q*r)∈A:=by
     intro r q h
     rcases mem_image.mp h with⟨m,hm,heq⟩
     have ab:=b7 f8 f9 (mem_inter.mp hm).1
     have fw:=b7 gv gw (mem_inter.mp hm).2
     rcases Prod.mk.inj heq with⟨rfl,rfl⟩
     exact⟨ab.1,ab.2.1,ab.2.2.2.1,ab.2.2.2.2.1,ab.2.2.2.2.2.1.symm▸ab.2.2.2.2.2.2.1,
       fw.2.2.2.2.2.1.symm▸fw.2.2.2.2.2.2.1⟩
   have aR:=fe gh;have b5:=fe gj;have b3:=fe gk;have f1:=fe gl
   let H:l (ℕ×ℕ×ℕ):=({s,t}:l ℕ)×ˢ (({bR,c0}:l ℕ)×ˢ ({eR,f0}:l ℕ))
   have fK:∀x∈H,x.1*x.2.1*x.2.2∈A:=by
     rintro⟨u,q,r⟩ hx
     simp only[H,mem_product,mem_insert,mem_singleton]at hx
     rcases hx with⟨rfl | rfl,rfl | rfl,rfl | rfl⟩
     · simpa[mul_assoc]using aR.2.2.2.2.1
     · simpa[mul_assoc]using b3.2.2.2.2.1
     · simpa[mul_assoc]using b5.2.2.2.2.1
     · simpa[mul_assoc]using f1.2.2.2.2.1
     · simpa[mul_assoc]using aR.2.2.2.2.2
     · simpa[mul_assoc]using b3.2.2.2.2.2
     · simpa[mul_assoc]using b5.2.2.2.2.2
     · simpa[mul_assoc]using f1.2.2.2.2.2
   have fJ:mc (fun x:ℕ×ℕ×ℕ=>x.1*x.2.1*x.2.2) (H:Set (ℕ×ℕ×ℕ)):=by
     rintro⟨u₁,a₁,b2⟩ b4 ⟨u₂,a₂,b₂⟩ b1 heq
     simp only[Ķ,H,mem_product,mem_insert,mem_singleton]at b4 b1
     have f4:a₁.Prime:=by rcases b4.2.1 with rfl | rfl;exact aR.1;exact b5.1
     have g8:a₂.Prime:=by rcases b1.2.1 with rfl | rfl;exact aR.1;exact b5.1
     have fh:b2.Prime:=by rcases b4.2.2 with rfl | rfl;exact aR.2.1;exact b3.2.1
     have ft:b₂.Prime:=by rcases b1.2.2 with rfl | rfl;exact aR.2.1;exact b3.2.1
     have gJ:u₁<Z:=by rcases b4.1 with rfl | rfl<;>omega
     have gK:u₂<Z:=by rcases b1.1 with rfl | rfl<;>omega
     have gG:Z<b2:=by rcases b4.2.2 with rfl | rfl;exact aR.2.2.1;exact b3.2.2.1
     have gH:Z<b₂:=by rcases b1.2.2 with rfl | rfl;exact aR.2.2.1;exact b3.2.2.1
     have gE:b2<a₁/\b₂<a₁:=by
       rcases b4.2.1 with rfl | rfl<;>rcases b4.2.2 with rfl | rfl<;>rcases b1.2.2 with rfl | rfl<;>
         exact⟨by first| exact aR.2.2.2.1 | exact b5.2.2.2.1 | exact b3.2.2.2.1 | exact f1.2.2.2.1,
                by first| exact aR.2.2.2.1 | exact b5.2.2.2.1 | exact b3.2.2.2.1 | exact f1.2.2.2.1⟩
     have gF:b2<a₂/\b₂<a₂:=by
       rcases b1.2.1 with rfl | rfl<;>rcases b4.2.2 with rfl | rfl<;>rcases b1.2.2 with rfl | rfl<;>
         exact⟨by first| exact aR.2.2.2.1 | exact b5.2.2.2.1 | exact b3.2.2.2.1 | exact f1.2.2.2.1,
                by first| exact aR.2.2.2.1 | exact b5.2.2.2.1 | exact b3.2.2.2.1 | exact f1.2.2.2.1⟩
     have fb:a₁=a₂:=by
       have f5:a₁∣u₂*a₂*b₂:=⟨u₁*b2,by linarith⟩
       rcases f4.dvd_mul.mp f5 with h | h
       · rcases f4.dvd_mul.mp h with h' | h'
         · exfalso;have fi:0<u₂:=by rcases b1.1 with rfl | rfl<;>omega
           have:=ý fi h';omega
         · exact(É f4 g8).mp h'
       · exfalso;have:=(É f4 ft).mp h;omega
     subst fb
     have gx:u₁*b2=u₂*b₂:=by
       have:a₁*(u₁*b2)=a₁*(u₂*b₂):=by linarith
       exact Ð f4.pos this
     have fS:b2=b₂:=by
       have f5:b2∣u₂*b₂:=⟨u₁,by linarith⟩
       rcases fh.dvd_mul.mp f5 with h | h
       · exfalso;have fi:0<u₂:=by rcases b1.1 with rfl | rfl<;>omega
         have:=ý fi h;omega
       · exact(É fh ft).mp h
     subst fS
     have ff:u₁=u₂:=ś fh.pos gx
     subst ff;rfl
   exact bH hA fK fJ s t bR c0 eR f0 gu hq hr
     (by simp[H]) (by simp[H]) (by simp[H]) (by simp[H])
     (by simp[H]) (by simp[H]) (by simp[H]) (by simp[H])
 let B0:=M 2 Z
 let B1:=M 2 (V n)
 let Eb (b:ℕ):=E.filter fun rq=>M 2 rq.1=b
 have fH:E⊆(K B0 B1).biUnion Eb:=by
   intro rq b6
   rcases mem_image.mp b6 with⟨m,hm,rfl⟩
   have ab:=b7 f8 f9 (mem_inter.mp hm).1
   have fN:Z< m/a0 m:=ab.2.2.2.1
   have gD:m/a0 m<a0 m:=ab.2.2.2.2.1
   have hmul:a0 m*(m/a0 m)=m:=ab.2.2.2.2.2.1
   have gp:m<=n:=ab.2.2.2.2.2.2.2
   have fB:m/a0 m<=V n:=Nat.le_sqrt.mpr (by nlinarith)
   refine mem_biUnion.mpr ⟨M 2 (m/a0 m),
     mem_Icc.mpr ⟨Ĵ fN.le,Ĵ fB⟩,
     mem_filter.mpr ⟨b6,rfl⟩⟩
 have fA:∀b∈K B0 B1,
     ((Eb b).card:D)<=
       ((2^b:ℕ):D)+
       40*(n:D)/(Q (n:D)*J ((2^b:ℕ):D)):=by
   intro b hb
   let Vr:=(ø (2^b) (2^(b+1))).filter o
   let Vq:=(K 1 (n/2^b)).filter o
   have fE:Eb b⊆Vr×ˢ Vq:=by
     intro rq b6
     have h1:=(mem_filter.mp b6).1
     have h2:=(mem_filter.mp b6).2
     rcases mem_image.mp h1 with⟨m,hm,rfl⟩
     have ab:=b7 f8 f9 (mem_inter.mp hm).1
     have gO:1<= m/a0 m:=by have:=ab.2.1.one_lt;omega
     have fG:2^b<= m/a0 m:=by rw[←h2];exact Ü 2 (by omega)
     have g2:a0 m<=n/2^b:=(z (by positivity)).mpr (by
       have hmul:=ab.2.2.2.2.2.1;have gp:=ab.2.2.2.2.2.2.2;nlinarith)
     exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨fG,by rw[←h2];exact Ù (by decide) _⟩,ab.2.1⟩,
       mem_filter.mpr ⟨mem_Icc.mpr ⟨ab.1.one_lt.le,g2⟩,ab.1⟩⟩
   have fI:∀u₁ u₂ f6 f7,u₁≠u₂->f6≠f7->
       (u₁,f6)∈Eb b->(u₁,f7)∈Eb b->(u₂,f6)∈Eb b->(u₂,f7)∈Eb b->False:=
     fun u₁ u₂ f6 f7 hu hv h1 h2 h3 h4=>
       fP u₁ u₂ f6 f7 hu hv (mem_filter.mp h1).1 (mem_filter.mp h2).1 (mem_filter.mp h3).1 (mem_filter.mp h4).1
   have gb:=bk fE fI
   have fl:(Vr.card:D)<=((2^b:ℕ):D):=by
     have hle:Vr.card<=2^b:=by
       calc Vr.card<=(ø (2^b) (2^(b+1))).card:=Ř _ _
         _=2^b:=by rw[jm,pow_succ];omega
     exact_mod_cast hle
   have gy:2^b<=V n:=by
     have gn:b<=M 2 (V n):=(mem_Icc.mp hb).2
     have gC:1<=V n:=Nat.le_sqrt.mpr (by omega)
     calc 2^b<=2^(M 2 (V n)):=hG (by omega) gn
       _<=V n:=Ü 2 (by omega)
   have fm:V n<=n/2^b:=(z (by positivity)).mpr (by
     have:=Ę n;nlinarith)
   have gB:4<=n/2^b:=(Nat.le_sqrt.mpr (by omega:4*4<=n)).trans fm
   have fM:(Vq.card:D)<=40*(n:D)/(((2^b:ℕ):D)*Q (n:D)):=by
     have fL:Vq.card=e (n/2^b):=(aH _).symm
     rw[fL]
     have fX:=bl (n/2^b) (by omega)
     have gz:((n/2^b:ℕ):D)<=(n:D)/((2^b:ℕ):D):=by
       rw[le_div_iff₀ (by positivity)]
       exact_mod_cast il n (2^b)
     have gA:Q (n:D)/4<=Q ((n/2^b:ℕ):D):=by
       have fQ:J (n:D)/2<=(V n:D):=by
         have h1:J (n:D)<(V n:D)+1:=by
           rw[lF (by positivity)]
           exact_mod_cast(show n<(V n+1)^2 by rw[sq];exact ű n)
         have h2:(4:D)<=J (n:D):=
           (jn (by norm_num) (by positivity)).mpr (by exact_mod_cast hn)
         linarith
       have h1:Q (n:D)/2-Q 2<=Q (V n:D):=by
         calc Q (n:D)/2-Q 2
             =Q (J (n:D)/2):=by
               rw[Ď (by positivity) (by norm_num),ir (by positivity)]
           _<=Q (V n:D):=d (by positivity) fQ
       have h2:4*Q 2<=Q (n:D):=by
         have:(2:D)^4<=(n:D):=by norm_num;exact_mod_cast hn
         calc 4*Q 2=Q ((2:D)^4):=by rw[ë];ring
           _<=Q (n:D):=d (by norm_num) this
       have h3:Q (V n:D)<=Q ((n/2^b:ℕ):D):=
         d (by exact_mod_cast(show 0<V n by have:=Nat.le_sqrt.mpr (by omega:4*4<=n);omega))
           (by exact_mod_cast fm)
       linarith
     have fj:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
     calc(e (n/2^b):D)
         <=10*(((n/2^b:ℕ):D)/Q ((n/2^b:ℕ):D)):=fX
       _<=10*(((n:D)/((2^b:ℕ):D))/(Q (n:D)/4)):=by
           gcongr
       _=40*(n:D)/(((2^b:ℕ):D)*Q (n:D)):=by ring
   have fj:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
   have gI:J ((2^b:ℕ):D)*J ((2^b:ℕ):D)=((2^b:ℕ):D):=
     õ (by positivity)
   have g1:(Vq.card:D)*J (Vr.card:D)<=
       40*(n:D)/(Q (n:D)*J ((2^b:ℕ):D)):=by
     calc(Vq.card:D)*J (Vr.card:D)
         <=(40*(n:D)/(((2^b:ℕ):D)*Q (n:D)))*J ((2^b:ℕ):D):=
           mul_le_mul fM (Ħ fl) (ê _) (by positivity)
       _=40*(n:D)/(Q (n:D)*J ((2^b:ℕ):D)):=by
           have g6:J ((2^b:ℕ):D)≠0:=(Real.sqrt_pos.mpr (by positivity)).ne'
           field_simp[fj.ne',g6,show((2^b:ℕ):D)≠0 by positivity]
           nlinarith
   have h1:((Eb b).card:D)<=((2^b:ℕ):D)+40*(n:D)/(Q (n:D)*J ((2^b:ℕ):D)):=
     gb.trans (add_le_add fl g1)
   exact h1
 have fW:((I s∩I t).card:D)<=∑b∈K B0 B1,((Eb b).card:D):=by
   rw[←fD]
   exact_mod_cast(card_le_card fH).trans ŗ
 have fF:∑b∈K B0 B1,((2^b:ℕ):D)<=2*J (n:D):=by
   have gg:K B0 B1⊆P (B1+1):=fun b hb=>mem_range.mpr (Ė (mem_Icc.mp hb).2)
   have gf:∑b∈P (B1+1),2^b<=2*2^B1:=by
     have:=cF B1
     rw[pow_succ']at this;omega
   have g7:2^B1<=V n:=Ü 2 (by have:=Nat.le_sqrt.mpr (by omega:4*4<=n);omega)
   calc∑b∈K B0 B1,((2^b:ℕ):D)
       <=∑b∈P (B1+1),((2^b:ℕ):D):=
         æ gg (fun _ _ _=>by positivity)
     _<=2*((2^B1:ℕ):D):=by exact_mod_cast gf
     _<=2*(V n:D):=by exact_mod_cast û 2 g7
     _<=2*J (n:D):=by
         gcongr;exact Ĥ (by rw[sq];exact_mod_cast Ę n)
 have fx:∑b∈K B0 B1,(1:D)/J ((2^b:ℕ):D)<=
     6/J (Z:D):=by
   have hr:(1:D)/J 2<=3/4:=by
     rw[div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
     have gP:(4:D)^2<=(3*J 2)^2:=by
       rw[mul_pow,Ğ (by norm_num)];norm_num
     nlinarith[ê 2]
   have fY:∀m:ℕ,∑k∈P m,((3/4:D)^k)<=4:=by
     intro m
     have h1:=geom_sum_eq (by norm_num:(3/4:D)≠1) m
     have ga:(3/4:D)-1=-(1/4:D):=by norm_num
     rw[ga]at h1
     have:(0:D)<=(3/4:D)^m:=by positivity
     linarith
   have fy:∀k:ℕ,J ((2^k:ℕ):D)=(J 2)^k:=fun k=>by
     induction k with
     | zero=>simp
     | succ k ih=>rw[pow_succ,ĸ,lG (by positivity),ih,pow_succ];norm_num
   have fO:∑b∈K B0 B1,(1:D)/J ((2^b:ℕ):D)<=
       (1/J ((2^B0:ℕ):D))*∑k∈P (B1+1),((3/4:D)^k):=by
     rw[ā]
     calc∑b∈K B0 B1,(1:D)/J ((2^b:ℕ):D)
         <=∑b∈K B0 B1,(1/J ((2^B0:ℕ):D))*((3/4:D)^(b-B0)):=by
           refine Ë fun b hb=> ?_
           have gm:B0<=b:=(mem_Icc.mp hb).1
           have heq:2^b=2^B0*2^(b-B0):=by rw[←pow_add,Nat.add_sub_cancel' gm]
           have gd:(1:D)/J ((2^b:ℕ):D)=
               (1/J ((2^B0:ℕ):D))*(1/J 2)^(b-B0):=by
             rw[heq,ĸ,lG (by positivity),fy (b-B0),←one_div_mul_one_div,←one_div_pow]
           rw[gd]
           exact i (pow_le_pow_left₀ (show(0:D)<=1/J 2 by positivity) hr _)
             (one_div_nonneg.mpr (ê _))
       _<=∑k∈P (B1+1),(1/J ((2^B0:ℕ):D))*((3/4:D)^k):=by
           have g9:∑b∈K B0 B1,(1/J ((2^B0:ℕ):D))*((3/4:D)^(b-B0))=
               ∑k∈(K B0 B1).image (fun b=>b-B0),
                 (1/J ((2^B0:ℕ):D))*((3/4:D)^k):=by
             rw[Finset.sum_image]
             intro b2 fT b₂ fU h
             simp only[Ķ,mem_Icc]at fT fU
             dsimp only at h;omega
           rw[g9]
           refine æ ?_ (fun _ _ _=>by positivity)
           intro k hk;rcases mem_image.mp hk with⟨b,hb,rfl⟩
           exact mem_range.mpr (by have:=(mem_Icc.mp hb).2;omega)
   have fC:(Z:D)/2<=((2^B0:ℕ):D):=by
     have h1:Z<2^(B0+1):=Ù (by decide) Z
     have h2:(Z:D)<2*((2^B0:ℕ):D):=by exact_mod_cast(show Z<2*2^B0 by rw[←pow_succ'];exact h1)
     linarith
   have g5:(1:D)/J ((2^B0:ℕ):D)<=J 2/J (Z:D):=by
     have fo:(0:D)<(Z:D):=by exact_mod_cast(show 0<Z by omega)
     have h1:J ((Z:D)/2)<=J ((2^B0:ℕ):D):=Ħ fC
     rw[lH fo.le]at h1
     calc(1:D)/J ((2^B0:ℕ):D)
         <=1/(J (Z:D)/J 2):=
           one_div_le_one_div_of_le (div_pos (Real.sqrt_pos.mpr fo) (Real.sqrt_pos.mpr (by norm_num))) h1
       _=J 2/J (Z:D):=by rw[one_div_div]
   have gL:J 2<=3/2:=by
     have:(J 2)^2<=(3/2:D)^2:=by rw[Ğ (by norm_num)];norm_num
     nlinarith[ê 2]
   calc∑b∈K B0 B1,(1:D)/J ((2^b:ℕ):D)
       <=(1/J ((2^B0:ℕ):D))*4:=fO.trans (i (fY _) (by positivity))
     _<=(J 2/J (Z:D))*4:=À g5 (by norm_num)
     _<=((3/2)/J (Z:D))*4:=by
         have:0<=J (Z:D):=ê _
         gcongr
     _=6/J (Z:D):=by ring
 have fj:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
 calc((I s∩I t).card:D)
     <=∑b∈K B0 B1,(((2^b:ℕ):D)+40*(n:D)/(Q (n:D)*J ((2^b:ℕ):D))):=
       fW.trans (Ë fA)
   _=(∑b∈K B0 B1,((2^b:ℕ):D))+
       (40*(n:D)/Q (n:D))*∑b∈K B0 B1,(1:D)/J ((2^b:ℕ):D):=by
       rw[à,ā]
       congr 1;refine Ã rfl fun b _=> ?_;ring
   _<=2*J (n:D)+(40*(n:D)/Q (n:D))*(6/J (Z:D)):=
       add_le_add fF (i fx (by positivity))
   _=240*((n:D)/(Q (n:D)*J (Z:D)))+2*J (n:D):=by ring
   _<=400*((n:D)/(Q (n:D)*J (Z:D)))+40*J (n:D):=by
       have:0<=(n:D)/(Q (n:D)*J (Z:D)):=by positivity
       have:0<=J (n:D):=ê _
       linarith
private lemma ek {α β:Type*} [DecidableEq α] [DecidableEq β]
   (S:l α) (I:α->l β):
   ∑s∈S,(I s).card<=
     (S.biUnion I).card+∑s∈S,∑t∈S.filter (fun t=>t≠s),(I s∩I t).card:=by
 induction S using kp with
 | empty=>simp
 | @insert a S ha ih=>
   rw[è ha,ka]
   have hU:=Finset.card_union_add_card_inter (I a) (S.biUnion I)
   have b4:(I a∩S.biUnion I).card<=∑t∈S,(I a∩I t).card:=by
     have aR:I a∩S.biUnion I⊆S.biUnion (fun t=>I a∩I t):=by
       intro x hx;simp only[mem_inter,mem_biUnion]at hx⊢
       rcases hx.2 with⟨t,ht,b2⟩;exact⟨t,ht,hx.1,b2⟩
     exact(card_le_card aR).trans ŗ
   have b3:∑s∈insert a S,∑t∈(insert a S).filter (fun t=>t≠s),(I s∩I t).card≥
       (∑t∈S,(I a∩I t).card)+∑s∈S,∑t∈S.filter (fun t=>t≠s),(I s∩I t).card:=by
     rw[è ha]
     have ab:(insert a S).filter (fun t=>t≠a)=S:=by
       ext t;simp only[mem_filter,mem_insert];constructor
       · rintro⟨rfl | ht,b1⟩;exact ř (b1 rfl);exact ht
       · intro ht;exact⟨i3 ht,fun h=>ha (h▸ht)⟩
     rw[ab]
     apply ik
     refine Ë fun s hs=> ?_
     refine Finset.sum_le_sum_of_subset ?_
     intro t ht;simp only[mem_filter,mem_insert]at ht⊢;exact⟨i3 ht.1,ht.2⟩
   omega
private lemma eJ {n W Z Y:ℕ}
   (hn:16<=n) (hW:1<=W) (fH:W<=Z) (fI:Z<=Y)
   {A:l ℕ} (hA:admissible n A):
   let ab:=A.filter fun a=>
     let q:=a0 a;let r:=a0 (a/q);let u:=(a/q)/r
     Y<q/\Z<r/\r<q/\1<=u/\u<W
   (ab.card:D)<=
     ((∑j∈K 1 n,a3 n j*(e j-e (min j Z)):ℕ):D)+
     1600*(n:D)/(Q (n:D))^2+
     ((W:D)^2)*(400*((n:D)/(Q (n:D)*J (Z:D)))+40*J (n:D)):=by
 intro ab
 let I (u:ℕ):l ℕ:=(ab.filter fun a=>(a/a0 a)/a0 (a/a0 a)=u).image (fun a=>a/u)
 have fj:ab.card=∑u∈ø 1 W,(I u).card:=by
   have f7:ï (ø 1 W:Set ℕ)
       (fun u=>ab.filter fun a=>(a/a0 a)/a0 (a/a0 a)=u):=by
     intro u₁ _ u₂ _ b4;change Disjoint _ _;rw[Ê]
     intro a h1 h2;exact b4 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
   have fB:ab=(ø 1 W).biUnion (fun u=>ab.filter fun a=>(a/a0 a)/a0 (a/a0 a)=u):=by
     ext a;simp only[mem_biUnion,mem_Ico,mem_filter]
     exact⟨fun ha=>⟨(a/a0 a)/a0 (a/a0 a),⟨(mem_filter.mp ha).2.2.2.2.1,(mem_filter.mp ha).2.2.2.2.2⟩,ha,rfl⟩,
            fun⟨_,_,ha,_⟩=>ha⟩
   conv_lhs=>rw[fB]
   rw[ã f7]
   refine Ã rfl fun u hu=> ?_
   have fL:1<=u:=(mem_Ico.mp hu).1
   symm
   refine ě fun a₁ fq a₂ ft heq=> ?_
   have hdiv:∀a∈ab.filter (fun a=>(a/a0 a)/a0 (a/a0 a)=u),u*(a/u)=a:=by
     intro a ha
     have f0:=(mem_filter.mp ha).1
     have f4:(a/a0 a)/a0 (a/a0 a)=u:=(mem_filter.mp ha).2
     obtain⟨fb,fK,c0,_,_,_⟩:=mem_filter.mp f0
     have bR:2<=a:=ay (by omega)
     have bd:2<=a/a0 a:=ay (by omega)
     have fA:u∣a:=by
       refine⟨a0 a*a0 (a/a0 a), ?_⟩
       rw[←f4]
       calc a=(a/a0 a)*a0 a:=(ù (au bR)).symm
         _=((a/a0 a)/a0 (a/a0 a)*a0 (a/a0 a))*a0 a:=by rw[ù (au bd)]
         _=(a/a0 a)/a0 (a/a0 a)*(a0 a*a0 (a/a0 a)):=by ring
     exact Ì fA
   rw[←hdiv a₁ fq,←hdiv a₂ ft,heq]
 have fu:=ek (ø 1 W) I
 let U:=(ø 1 W).biUnion I
 have fM:(U.card:D)<=
     ((∑j∈K 1 n,a3 n j*(e j-e (min j Z)):ℕ):D)+
     1600*(n:D)/(Q (n:D))^2:=by
   let b7:=U.filter fun m=>n<(a0 m)*(a0 m)
   let b2:=U.filter fun m=>¬(n<(a0 m)*(a0 m))
   have fl:U.card=b7.card+b2.card:=
     (ŕ _).symm
   have aR:∀m∈U,(a0 m).Prime/\(m/a0 m).Prime/\Z< m/a0 m/\m/a0 m<a0 m/\
       a0 m*(m/a0 m)=m/\m<=n:=by
     intro m hm
     rcases mem_biUnion.mp hm with⟨u,hu,fJ⟩
     rcases mem_image.mp fJ with⟨a,ha,rfl⟩
     have fL:1<=u:=(mem_Ico.mp hu).1
     have f0:=(mem_filter.mp ha).1
     have f4:(a/a0 a)/a0 (a/a0 a)=u:=(mem_filter.mp ha).2
     obtain⟨fb,fK,c0,eR,_,_⟩:=mem_filter.mp f0
     have bR:2<=a:=ay (by omega)
     have b1:(a0 a).Prime:=aB bR
     have bd:2<=a/a0 a:=ay (by omega)
     have b3:(a0 (a/a0 a)).Prime:=aB bd
     have fp:u*(a0 a*a0 (a/a0 a))=a:=by
       rw[←f4]
       calc(a/a0 a)/a0 (a/a0 a)*(a0 a*a0 (a/a0 a))
           =((a/a0 a)/a0 (a/a0 a)*a0 (a/a0 a))*a0 a:=by ring
         _=(a/a0 a)*a0 a:=by rw[ù (au bd)]
         _=a:=ù (au bR)
     have f1:a/u=a0 a*a0 (a/a0 a):=by
       calc a/u=(u*(a0 a*a0 (a/a0 a)))/u:=by rw[fp]
         _=a0 a*a0 (a/a0 a):=Í _ (show 0<u by omega)
     have b6:a0 (a/u)=a0 a:=by
       have f6:(a0 a*a0 (a/a0 a)).primeFactors={a0 a,a0 (a/a0 a)}:=by
         ext p;simp only[kg,mem_insert,mem_singleton]
         constructor
         · rintro⟨hp,fC,_⟩
           rcases hp.dvd_mul.mp fC with h | h
           · exact jY ((É hp b1).mp h)
           · exact i3 ((É hp b3).mp h)
         · rintro(rfl | rfl)
           · exact⟨b1,dvd_mul_right _ _,Ģ b1.ne_zero b3.ne_zero⟩
           · exact⟨b3,dvd_mul_left _ _,Ģ b1.ne_zero b3.ne_zero⟩
       have b4:(a0 a*a0 (a/a0 a)).primeFactors.Nonempty:=⟨a0 a,by rw[f6];simp⟩
       conv_lhs=>rw[f1,a0,dif_pos b4]
       apply le_antisymm
       · rw[Ś];intro p hp;rw[f6]at hp;simp only[mem_insert,mem_singleton]at hp
         rcases hp with rfl | rfl<;>omega
       · exact Ŕ _ _ (by rw[f6];simp)
     have b5:(a/u)/a0 (a/u)=a0 (a/a0 a):=by
       rw[b6,f1,Í _ b1.pos]
     exact⟨b6▸b1,b5▸b3,b5▸c0,by rw[b5,b6];exact eR,
       by rw[b5,b6,f1],(Ĳ a u).trans (mem_Icc.mp (hA.1 fb)).2⟩
   have fh:b7.card<=∑j∈K 1 n,a3 n j*(e j-e (min j Z)):=by
     have fm:∀j:ℕ,((y Z j).filter o).card=
         e j-e (min j Z):=by
       intro j
       apply ť
       rw[aH,aH]
       have fw:Disjoint ((y Z j).filter o) (aF (min j Z)):=by
         rw[Ê];intro p h1 h2
         simp only[aF,mem_filter,mem_Ioc,mem_Icc]at h1 h2;omega
       rw[←ó fw]
       apply congrArg Ť;ext p
       simp only[aF,mem_union,mem_filter,mem_Ioc,mem_Icc]
       constructor
       · rintro(⟨⟨_,h2⟩,hp⟩ |⟨⟨h1,h2⟩,hp⟩)
         · exact⟨⟨hp.one_lt.le,h2⟩,hp⟩
         · exact⟨⟨h1,h2.trans (min_le_left _ _)⟩,hp⟩
       · rintro⟨⟨h1,h2⟩,hp⟩
         by_cases hle:p<=Z
         · exact i3 ⟨⟨h1,le_min h2 hle⟩,hp⟩
         · exact jY ⟨⟨by omega,h2⟩,hp⟩
     let T:l (ℕ×ℕ):=(K 1 n).biUnion fun j=>
       ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j)×ˢ ((y Z j).filter o)
     have fk:T.card=∑j∈K 1 n,a3 n j*(e j-e (min j Z)):=by
       have f7:ï (K 1 n:Set ℕ) (fun j=>
           ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j)×ˢ ((y Z j).filter o)):=by
         intro fU _ fW _ b4;change Disjoint _ _;rw[Ê]
         intro p h1 h2
         have fE:=(mem_filter.mp (mem_product.mp h1).1).2.2.2
         have fF:=(mem_filter.mp (mem_product.mp h2).1).2.2.2
         exact b4 (fE.symm.trans fF)
       rw[ã f7]
       refine Ã rfl fun j _=> ?_
       rw[ļ,fm,a3]
     rw[←fk]
     refine ą (fun m=>(a0 m,m/a0 m)) ?_ ?_
     · intro m hm
       have f5:=(mem_filter.mp hm).1
       have f8:=(mem_filter.mp hm).2
       obtain⟨hq,hr,c0,eR,hmul,fZ⟩:=aR m f5
       have fc:a0 m<=n:=by have:1<= m/a0 m:=hr.one_lt.le;nlinarith
       have fi:1<=n/a0 m:=į fc hq.pos
       have fx:m/a0 m<=n/a0 m:=(z hq.pos).mpr (by linarith)
       exact mem_biUnion.mpr ⟨n/a0 m,mem_Icc.mpr ⟨fi,Ĳ n _⟩,
         mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.one_lt.le,fc⟩,hq,f8,rfl⟩,
           mem_filter.mpr ⟨mem_Ioc.mpr ⟨c0,fx⟩,hr⟩⟩⟩
     · intro m₁ f2 m₂ f3 heq
       have h1:=(aR m₁ (mem_filter.mp f2).1).2.2.2.2.1
       have h2:=(aR m₂ (mem_filter.mp f3).1).2.2.2.2.1
       dsimp only at heq
       rcases Prod.mk.inj heq with⟨hq,hr⟩
       rw[←h1,←h2,hr,hq]
   have fO:(b2.card:D)<=1600*(n:D)/(Q (n:D))^2:=by
     have fa:b2.card<=(aF (V n)×ˢ aF (V n)).card:=by
       refine ą (fun m=>(a0 m,m/a0 m)) ?_ ?_
       · intro m hm
         have f5:=(mem_filter.mp hm).1
         have f8:a0 m*a0 m<=n:=by have:=(mem_filter.mp hm).2;omega
         obtain⟨hq,hr,_,eR,_,_⟩:=aR m f5
         have f9:a0 m<=V n:=Nat.le_sqrt.mpr f8
         exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.one_lt.le,f9⟩,hq⟩,
           mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.one_lt.le,eR.le.trans f9⟩,hr⟩⟩
       · intro m₁ f2 m₂ f3 heq
         have h1:=(aR m₁ (mem_filter.mp f2).1).2.2.2.2.1
         have h2:=(aR m₂ (mem_filter.mp f3).1).2.2.2.2.1
         dsimp only at heq
         rcases Prod.mk.inj heq with⟨hq,hr⟩;rw[←h1,←h2,hr,hq]
     rw[ļ,←aH]at fa
     set N:=V n
     have fX:4<=N:=Nat.le_sqrt.mpr (by omega)
     have fv:=bl N (by omega)
     have fT:(N:D)<=J (n:D):=Ĥ (by rw[sq];exact_mod_cast Ę n)
     have fS:Q (n:D)/4<=Q (N:D):=by
       have fo:J (n:D)/2<=(N:D):=by
         have h1:J (n:D)<(N:D)+1:=by
           rw[lF (by positivity)]
           exact_mod_cast(show n<(N+1)^2 by rw[sq];exact ű n)
         have h2:(4:D)<=J (n:D):=
           (jn (by norm_num) (by positivity)).mpr (by exact_mod_cast hn)
         linarith
       have h1:Q (n:D)/2-Q 2<=Q (N:D):=by
         calc Q (n:D)/2-Q 2=Q (J (n:D)/2):=by
               rw[Ď (by positivity) (by norm_num),ir (by positivity)]
           _<=Q (N:D):=d (by positivity) fo
       have h2:4*Q 2<=Q (n:D):=by
         have:(2:D)^4<=(n:D):=by norm_num;exact_mod_cast hn
         calc 4*Q 2=Q ((2:D)^4):=by rw[ë];ring
           _<=Q (n:D):=d (by norm_num) this
       linarith
     have fY:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
     have fD:(e N:D)<=40*J (n:D)/Q (n:D):=by
       calc(e N:D)<=10*((N:D)/Q (N:D)):=fv
         _<=10*(J (n:D)/(Q (n:D)/4)):=by
             gcongr
         _=40*J (n:D)/Q (n:D):=by ring
     have fy:(b2.card:D)<=(e N:D)*(e N:D):=by exact_mod_cast fa
     calc(b2.card:D)<=(e N:D)^2:=by rw[sq];exact fy
       _<=(40*J (n:D)/Q (n:D))^2:=pow_le_pow_left₀ (by positivity) fD 2
       _=1600*(J (n:D))^2/(Q (n:D))^2:=by ring
       _=1600*(n:D)/(Q (n:D))^2:=by rw[Ğ (by positivity)]
   have fN:(U.card:D)=(b7.card:D)+(b2.card:D):=by exact_mod_cast fl
   have fQ:(b7.card:D)<=((∑j∈K 1 n,a3 n j*(e j-e (min j Z)):ℕ):D):=by
     exact_mod_cast fh
   linarith
 have fP:((∑s∈ø 1 W,∑t∈(ø 1 W).filter (fun t=>t≠s),(I s∩I t).card:ℕ):D)<=
     ((W:D)^2)*(400*((n:D)/(Q (n:D)*J (Z:D)))+40*J (n:D)):=by
   push_cast
   set M:=400*((n:D)/(Q (n:D)*J (Z:D)))+40*J (n:D)
   have fG:0<=M:=by
     have:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
     positivity
   calc∑s∈ø 1 W,∑t∈(ø 1 W).filter (fun t=>t≠s),((I s∩I t).card:D)
       <=∑s∈ø 1 W,∑_t∈(ø 1 W).filter (fun t=>t≠s),M:=by
         refine Ë fun s hs=>Ë fun t ht=> ?_
         have fe:=mem_Ico.mp hs
         have ff:=mem_Ico.mp (mem_filter.mp ht).1
         exact ew hn hW fH fI hA fe.1 ff.1 fe.2 ff.2 (mem_filter.mp ht).2.symm
     _<=∑_s∈ø 1 W,((W:D)*M):=by
         refine Ë fun s _=> ?_
         rw[đ,nsmul_eq_mul]
         refine À ?_ fG
         have hle:((ø 1 W).filter (fun t=>t≠s)).card<=W:=
           (Ř _ _).trans (by rw[jm];omega)
         exact_mod_cast hle
     _<=(W:D)*((W:D)*M):=by
         rw[đ,nsmul_eq_mul]
         refine À ?_ (by positivity)
         have hle:(ø 1 W).card<=W:=by rw[jm];omega
         exact_mod_cast hle
     _=(W:D)^2*M:=by ring
 have fR:(ab.card:D)<=(U.card:D)+
     ((∑s∈ø 1 W,∑t∈(ø 1 W).filter (fun t=>t≠s),(I s∩I t).card:ℕ):D):=by
   rw[fj];exact_mod_cast fu
 linarith
private lemma e9 {Z:ℕ} (Sj:ℕ->l ℕ)
   (c0:∀j,Sj j⊆K 1 j)
   (b3:∀j t,t∈Sj j->isSmooth Z t)
   (fe:∀i j m,((Sj i×ˢ Sj j).filter fun p=>p.1*p.2=m).card<=2):
   compatible (fun j=>Sj j∪(y Z j).filter o):=by
 let U (j:ℕ):l ℕ:=Sj j∪(y Z j).filter o
 constructor
 · intro j u hu
   rcases mem_union.mp hu with h | h
   · exact c0 j h
   · have h':=mem_filter.mp h
     exact mem_Icc.mpr ⟨h'.2.one_lt.le,(mem_Ioc.mp h'.1).2⟩
 · intro i j m
   let P:=(U i×ˢ U j).filter fun p=>p.1*p.2=m
   let P0:=P.filter fun p=>p.1∈Sj i/\p.2∈Sj j
   let P2:=P.filter fun p=>p.1∉Sj i/\p.2∉Sj j
   have fh:∀p∈P0,isSmooth Z m:=by
     intro p hp
     have hm:=(mem_filter.mp (mem_filter.mp hp).1).2
     have h1:=b3 i p.1 (mem_filter.mp hp).2.1
     have h2:=b3 j p.2 (mem_filter.mp hp).2.2
     intro r hr;rw[←hm]at hr
     have f7:p.1*p.2≠0:=(Nat.mem_primeFactors.mp hr).2.2
     rcases(Ó hr).dvd_mul.mp (Ċ hr)with h | h
     · exact h1 r (Nat.mem_primeFactors.mpr ⟨Ó hr,h,left_ne_zero_of_mul f7⟩)
     · exact h2 r (Nat.mem_primeFactors.mpr ⟨Ó hr,h,right_ne_zero_of_mul f7⟩)
   have b2:∀{k u:ℕ},u∈U k->u∉Sj k->u.Prime/\Z<u:=by
     intro k u hu bd
     rcases mem_union.mp hu with h | h
     · exact ř (bd h)
     · have h':=mem_filter.mp h;exact⟨h'.2,(mem_Ioc.mp h'.1).1⟩
   have eR:∀{k u:ℕ},u∈U k->1<=u:=fun hu=>by
     rcases mem_union.mp hu with h | h
     · exact(mem_Icc.mp (c0 _ h)).1
     · exact(mem_filter.mp h).2.one_lt.le
   by_cases h0:P0.Nonempty
   · obtain⟨p₀,fk⟩:=h0
     have f8:isSmooth Z m:=fh p₀ fk
     have fq:P=P0:=by
       ext p;simp only[P0,mem_filter]
       refine⟨fun hp=>⟨hp, ?_, ?_⟩,fun h=>h.1⟩
       · by_contra bd
         obtain⟨bR,fu⟩:=b2 (mem_product.mp (mem_filter.mp hp).1).1 bd
         have fy:=eR (mem_product.mp (mem_filter.mp hp).1).2
         have f3:m≠0:=by
           rw[←(mem_filter.mp hp).2];exact Ģ bR.ne_zero (by omega)
         have:=f8 p.1 (Nat.mem_primeFactors.mpr ⟨bR,⟨p.2,(mem_filter.mp hp).2.symm⟩,f3⟩);omega
       · by_contra bd
         obtain⟨bR,fu⟩:=b2 (mem_product.mp (mem_filter.mp hp).1).2 bd
         have fx:=eR (mem_product.mp (mem_filter.mp hp).1).1
         have f3:m≠0:=by
           rw[←(mem_filter.mp hp).2];exact Ģ (by omega) bR.ne_zero
         have:=f8 p.2 (Nat.mem_primeFactors.mpr ⟨bR,⟨p.1,by linarith[(mem_filter.mp hp).2]⟩,f3⟩);omega
     change P.card<=2
     rw[fq]
     have ff:P0⊆(Sj i×ˢ Sj j).filter (fun p=>p.1*p.2=m):=fun p hp=>
       mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hp).2,(mem_filter.mp (mem_filter.mp hp).1).2⟩
     exact(card_le_card ff).trans (fe i j m)
   · by_cases h2:P2.Nonempty
     · obtain⟨⟨p₁,p₂⟩,hp₂⟩:=h2
       obtain⟨aR,fA⟩:=b2 (mem_product.mp (mem_filter.mp (mem_filter.mp hp₂).1).1).1 (mem_filter.mp hp₂).2.1
       obtain⟨b1,fB⟩:=b2 (mem_product.mp (mem_filter.mp (mem_filter.mp hp₂).1).1).2 (mem_filter.mp hp₂).2.2
       have fi:p₁*p₂=m:=(mem_filter.mp (mem_filter.mp hp₂).1).2
       have f1:P⊆{(p₁,p₂),(p₂,p₁)}:=by
         intro⟨u,v⟩ hp
         have ab:u*v=p₁*p₂:=(mem_filter.mp hp).2.trans fi.symm
         have fC:1<u:=by
           by_contra hle;push Not at hle
           have fv:u=1:=by have:=eR (mem_product.mp (mem_filter.mp hp).1).1;omega
           rw[fv,one_mul]at ab
           rcases mem_union.mp (mem_product.mp (mem_filter.mp hp).1).2 with hs | f5
           · have f6:=b3 j v hs
             have:=f6 p₁ (Nat.mem_primeFactors.mpr ⟨aR,⟨p₂,ab⟩,by rw[ab];exact Ģ aR.ne_zero b1.ne_zero⟩);omega
           · have fa:=(mem_filter.mp f5).2;rw[ab]at fa
             rcases fa.eq_one_or_self_of_dvd p₁ (dvd_mul_right p₁ p₂)with h | h
             · exact aR.ne_one h
             · exact b1.ne_one (Ð aR.pos (by linarith:p₁*p₂=p₁*1))
         have fE:1<v:=by
           by_contra hle;push Not at hle
           have fw:v=1:=by have:=eR (mem_product.mp (mem_filter.mp hp).1).2;omega
           rw[fw,mul_one]at ab
           rcases mem_union.mp (mem_product.mp (mem_filter.mp hp).1).1 with hs | f5
           · have f6:=b3 i u hs
             have:=f6 p₁ (Nat.mem_primeFactors.mpr ⟨aR,⟨p₂,ab⟩,by rw[ab];exact Ģ aR.ne_zero b1.ne_zero⟩);omega
           · have f9:=(mem_filter.mp f5).2;rw[ab]at f9
             rcases f9.eq_one_or_self_of_dvd p₁ (dvd_mul_right p₁ p₂)with h | h
             · exact aR.ne_one h
             · exact b1.ne_one (Ð aR.pos (by linarith:p₁*p₂=p₁*1))
         rcases aR.dvd_mul.mp ⟨p₂,ab⟩with⟨k,rfl⟩ |⟨k,rfl⟩
         · have f2:k*v=p₂:=Ð aR.pos (by linarith)
           rcases b1.eq_one_or_self_of_dvd k ⟨v,f2.symm⟩with rfl | rfl
           · simp only[mul_one,one_mul]at f2⊢;simp[f2]
           · have:v=1:=by nlinarith[b1.pos]
             omega
         · have fb:u*k=p₂:=Ð aR.pos (by linarith)
           rcases b1.eq_one_or_self_of_dvd k ⟨u,by linarith⟩with rfl | rfl
           · simp only[mul_one]at fb⊢;simp[fb]
           · have:u=1:=by nlinarith[b1.pos]
             omega
       exact(card_le_card f1).trans (ko _ _|>.trans (by simp))
     · have f1:P⊆{(a0 m,m/a0 m),(m/a0 m,a0 m)}:=by
         intro⟨u,v⟩ hp
         have ab:u*v=m:=(mem_filter.mp hp).2
         have fj:¬(u∈Sj i/\v∈Sj j):=fun h=>h0 ⟨(u,v),mem_filter.mpr ⟨hp,h⟩⟩
         have fG:¬(u∉Sj i/\v∉Sj j):=fun h=>h2 ⟨(u,v),mem_filter.mpr ⟨hp,h⟩⟩
         by_cases f0:u∈Sj i
         · have ft:v∉Sj j:=fun h=>fj ⟨f0,h⟩
           obtain⟨b6,fo⟩:=b2 (mem_product.mp (mem_filter.mp hp).1).2 ft
           have fm:=b3 i u f0
           have fD:1<=u:=(mem_Icc.mp (c0 i f0)).1
           have b7:a0 m=v:=by
             have b4:m≠0:=by rw[←ab];exact Ģ (by omega) b6.ne_zero
             have f4:m.primeFactors.Nonempty:=⟨v,Nat.mem_primeFactors.mpr ⟨b6,⟨u,by linarith⟩,b4⟩⟩
             simp only[a0,dif_pos f4]
             apply le_antisymm
             · rw[Ś];intro r hr;rw[←ab]at hr
               rcases(Ó hr).dvd_mul.mp (Ċ hr)with h | h
               · exact(fm r (Nat.mem_primeFactors.mpr ⟨Ó hr,h,by omega⟩)).trans fo.le
               · exact le_of_eq ((É (Ó hr) b6).mp h)
             · exact Ŕ _ _ (Nat.mem_primeFactors.mpr ⟨b6,⟨u,by linarith⟩,b4⟩)
           have hdiv:m/a0 m=u:=by rw[b7,←ab,jt _ b6.pos]
           simp only[mem_insert,mem_singleton]
           exact i3 (ġ hdiv.symm b7.symm)
         · have fc:v∈Sj j:=by tauto
           obtain⟨b5,fl⟩:=b2 (mem_product.mp (mem_filter.mp hp).1).1 f0
           have fp:=b3 j v fc
           have fF:1<=v:=(mem_Icc.mp (c0 j fc)).1
           have b7:a0 m=u:=by
             have b4:m≠0:=by rw[←ab];exact Ģ b5.ne_zero (by omega)
             have f4:m.primeFactors.Nonempty:=⟨u,Nat.mem_primeFactors.mpr ⟨b5,⟨v,by linarith⟩,b4⟩⟩
             simp only[a0,dif_pos f4]
             apply le_antisymm
             · rw[Ś];intro r hr;rw[←ab]at hr
               rcases(Ó hr).dvd_mul.mp (Ċ hr)with h | h
               · exact le_of_eq ((É (Ó hr) b5).mp h)
               · exact(fp r (Nat.mem_primeFactors.mpr ⟨Ó hr,h,by omega⟩)).trans fl.le
             · exact Ŕ _ _ (Nat.mem_primeFactors.mpr ⟨b5,⟨v,by linarith⟩,b4⟩)
           have hdiv:m/a0 m=v:=by rw[b7,←ab,Í _ b5.pos]
           simp only[mem_insert,mem_singleton]
           exact jY (ġ b7.symm hdiv.symm)
       exact(card_le_card f1).trans (ko _ _|>.trans (by simp))
private lemma dS {n Z R:ℕ}
   (_hZ:1<=Z) (_hR:1<=R) (hO:R*R<n)
   {A:l ℕ} (hA:admissible n A):
   let bd:=A.filter fun a=>n<(a0 a)*(a0 a)/\a/a0 a<R/\isSmooth Z (a/a0 a)
   bd.card+∑j∈K 1 n,a3 n j*(e j-e (min j Z))<=
     G n+R^4:=by
 intro bd
 let Qn:l ℕ:=(K 1 n).filter fun q=>q.Prime/\n<q*q
 let T (q:ℕ):l ℕ:=(K 1 (min (n/q) R)).filter fun t=>q*t∈bd
 have fY:bd.card=∑q∈Qn,(T q).card:=by
   have c0:ï (Qn:Set ℕ) (fun q=>(T q).image (fun t=>q*t)):=by
     intro b3 fk b4 fl aR;change Disjoint _ _;rw[Ê]
     intro a h1 h2
     rcases mem_image.mp h1 with⟨gT,gp,rfl⟩
     rcases mem_image.mp h2 with⟨gU,gq,heq⟩
     have f6:=mem_filter.mp fk;have f7:=mem_filter.mp fl
     have fD:=mem_Icc.mp (mem_filter.mp gp).1
     have gl:=mem_Icc.mp (mem_filter.mp gq).1
     exact aR (aT f6.2.1 f7.2.1 f6.2.2 f7.2.2 fD.1
       (fD.2.trans (min_le_left _ _)) (gl.2.trans (min_le_left _ _)) heq.symm).1
   have gB:bd=Qn.biUnion (fun q=>(T q).image (fun t=>q*t)):=by
     ext a;simp only[mem_biUnion,mem_image,mem_filter,T,Qn,mem_Icc]
     constructor
     · intro ha
       obtain⟨fR,eR,hh,hT⟩:=mem_filter.mp ha
       have fQ:1<=a:=(mem_Icc.mp (hA.1 fR)).1
       have gX:a<=n:=(mem_Icc.mp (hA.1 fR)).2
       have fa:2<=a:=by
         by_contra fv;push Not at fv;have:a=1:=by omega
         rw[this]at eR;simp[a0]at eR;nlinarith
       have hq:(a0 a).Prime:=aB fa
       have fj:a0 a∣a:=au fa
       have fc:a0 a<=n:=(ý (by omega) fj).trans gX
       have h9:1<=a/a0 a:=į (ý (by omega) fj) hq.pos
       have fE:a0 a*(a/a0 a)=a:=Ì fj
       have gL:a/a0 a<=n/a0 a:=(z hq.pos).mpr (by linarith)
       exact⟨a0 a,⟨⟨hq.one_lt.le,fc⟩,hq,eR⟩,a/a0 a,⟨⟨h9,le_min gL hh.le⟩,fE.symm▸ha⟩,fE⟩
     · rintro⟨_,_,_,⟨_,h⟩,rfl⟩;exact h
   conv_lhs=>rw[gB]
   rw[ã c0]
   refine Ã rfl fun q hq=> ?_
   exact í _ (fun gT gU h=>Ð (mem_filter.mp hq).2.1.pos h)
 have fB:∀q∈Qn,∀Q∈Qn,q≠Q->∀m,((T q×ˢ T Q).filter fun p=>p.1*p.2=m).card<=2:=by
   intro q hq Q hQ aR m
   have b2:=mem_filter.mp hq;have b7:=mem_filter.mp hQ
   let fx (a b:ℕ):ℕ×ℕ:=if a<b then(a,b)else(b,a)
   have hle:((T q×ˢ T Q).filter fun p=>p.1*p.2=m).card<=(factorPairs A (q*Q*m)).card:=by
     refine ą (fun p=>fx (q*p.1) (Q*p.2)) ?_ ?_
     · rintro⟨u,v⟩ hp
       have bR:=mem_filter.mp hp
       have hu:=(mem_product.mp bR.1).1;have hv:=(mem_product.mp bR.1).2
       have hl:=(mem_Icc.mp (mem_filter.mp hu).1).1
       have hn:=(mem_Icc.mp (mem_filter.mp hu).1).2.trans (min_le_left _ _)
       have i1:=(mem_Icc.mp (mem_filter.mp hv).1).1
       have ho:=(mem_Icc.mp (mem_filter.mp hv).1).2.trans (min_le_left _ _)
       have fK:q*u∈A:=(mem_filter.mp (mem_filter.mp hu).2).1
       have fJ:Q*v∈A:=(mem_filter.mp (mem_filter.mp hv).2).1
       have hF:q*u≠Q*v:=fun h=>
         aR (aT b2.2.1 b7.2.1 b2.2.2 b7.2.2 hl hn ho h).1
       have f0:(q*u)*(Q*v)=q*Q*m:=by rw[←bR.2];ring
       dsimp [fx]
       split_ifs with fv
       · exact mem_filter.mpr ⟨mem_product.mpr ⟨fK,fJ⟩,fv,f0⟩
       · exact mem_filter.mpr ⟨mem_product.mpr ⟨fJ,fK⟩,by omega,by linarith⟩
     · rintro⟨u₁,hU⟩ hp₁ ⟨u₂,hV⟩ hp₂ heq
       simp only[Ķ]at hp₁ hp₂
       have fF:=(mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hp₁).1).1).1)
       have gr:=(mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hp₁).1).2).1)
       have fG:=(mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hp₂).1).1).1)
       have gs:=(mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hp₂).1).2).1)
       dsimp [fx]at heq
       split_ifs at heq with h1 h2 h2
       · rcases Prod.mk.inj heq with⟨ha,hb⟩
         exact ġ (Ð b2.2.1.pos ha) (Ð b7.2.1.pos hb)
       · rcases Prod.mk.inj heq with⟨ha,_⟩
         exact ř (aR (aT b2.2.1 b7.2.1 b2.2.2 b7.2.2 fF.1
           (fF.2.trans (min_le_left _ _)) (gs.2.trans (min_le_left _ _)) ha).1)
       · rcases Prod.mk.inj heq with⟨ha,_⟩
         exact ř (aR (aT b2.2.1 b7.2.1 b2.2.2 b7.2.2 fG.1
           (fG.2.trans (min_le_left _ _)) (gr.2.trans (min_le_left _ _)) ha.symm).1)
       · rcases Prod.mk.inj heq with⟨hb,ha⟩
         exact ġ (Ð b2.2.1.pos ha) (Ð b7.2.1.pos hb)
   have hR:=hA.2 (q*Q*m)
   omega
 let f2:=((K 1 R×ˢ K 1 R)×ˢ (K 1 R×ˢ K 1 R)).filter fun x=>
   x.1.1<=x.1.2/\x.2.1<=x.2.2/\x.1≠x.2/\x.1.1*x.1.2=x.2.1*x.2.2
 have fU:∀x∈f2,∀b3∈Qn,∀b4∈Qn,
     x.1.1∈T b3->x.1.2∈T b3->x.2.1∈T b3->x.2.2∈T b3->
     x.1.1∈T b4->x.1.2∈T b4->x.2.1∈T b4->x.2.2∈T b4->b3=b4:=by
   rintro⟨⟨a,b⟩,⟨c,d⟩⟩ hx b3 fk b4 fl fQ gY h0 h5 fa gZ h4 fu
   by_contra aR
   obtain⟨_,hab,fb,fp,f0⟩:=mem_filter.mp hx
   dsimp only at hab fb fp f0
   let P:=({(a,b),(b,a),(c,d),(d,c)}:l (ℕ×ℕ))
   have g9:P⊆(T b3×ˢ T b4).filter (fun p=>p.1*p.2=a*b):=by
     intro p hp;simp only[P,mem_insert,mem_singleton]at hp
     rcases hp with rfl | rfl | rfl | rfl
     · exact mem_filter.mpr ⟨mem_product.mpr ⟨fQ,gZ⟩,rfl⟩
     · exact mem_filter.mpr ⟨mem_product.mpr ⟨gY,fa⟩,by ring⟩
     · exact mem_filter.mpr ⟨mem_product.mpr ⟨h0,fu⟩,f0.symm⟩
     · exact mem_filter.mpr ⟨mem_product.mpr ⟨h5,h4⟩,by linarith⟩
   have hC:3<=P.card:=by
     by_cases fA:a=b
     ·
       subst fA
       have fi:c<d:=by
         by_contra h;push Not at h;have:c=d:=by omega
         subst this;have:a=c:=by nlinarith
         exact fp (by simp[this])
       have h1:(a,a)≠(c,d):=fun h=>fi.ne ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
       have h2:(a,a)≠(d,c):=fun h=>fi.ne ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1)
       have h3:(c,d)≠(d,c):=fun h=>fi.ne (Prod.mk.inj h).1
       have fm:({(a,a),(c,d),(d,c)}:l (ℕ×ℕ))⊆P:=by
         intro p hp;simp only[P,mem_insert,mem_singleton]at hp⊢;tauto
       have ft:({(a,a),(c,d),(d,c)}:l (ℕ×ℕ)).card=3:=by
         rw[ô,ô,card_singleton]<;>simp[h1,h2,h3]
       exact ft▸card_le_card fm
     ·
       have h1:(a,b)≠(b,a):=fun h=>fA (Prod.mk.inj h).1
       have h2:(a,b)≠(c,d):=fp
       have h3:(b,a)≠(c,d):=fun h=>by
         rcases Prod.mk.inj h with⟨rfl,rfl⟩;omega
       have fm:({(a,b),(b,a),(c,d)}:l (ℕ×ℕ))⊆P:=by
         intro p hp;simp only[P,mem_insert,mem_singleton]at hp⊢;tauto
       have ft:({(a,b),(b,a),(c,d)}:l (ℕ×ℕ)).card=3:=by
         rw[ô,ô,card_singleton]<;>simp[h1,h2,h3]
       exact ft▸card_le_card fm
   have b5:=fB b3 fk b4 fl aR (a*b)
   have hle:=card_le_card g9
   omega
 let del (q:ℕ):l ℕ:=
   (T q).filter fun a=>∃x∈f2,x.1.1=a/\x.1.1∈T q/\x.1.2∈T q/\x.2.1∈T q/\x.2.2∈T q
 let S (q:ℕ):l ℕ:=(T q).filter fun a=>a∉del q
 have hz:∑q∈Qn,(del q).card<=R^4:=by
   let pairs:=Qn.biUnion fun q=>(del q).image (fun a=>(q,a))
   have fW:pairs.card=∑q∈Qn,(del q).card:=by
     have c0:ï (Qn:Set ℕ) (fun q=>(del q).image (fun a=>(q,a))):=by
       intro b3 _ b4 _ aR;change Disjoint _ _;rw[Ê]
       intro p h1 h2;rcases mem_image.mp h1 with⟨_,_,rfl⟩;rcases mem_image.mp h2 with⟨_,_,heq⟩
       exact aR (Prod.mk.inj heq).1.symm
     rw[ã c0]
     refine Ã rfl fun q _=>í _ (fun _ _ h=>(Prod.mk.inj h).2)
   rw[←fW]
   have g1:f2.card<=R^4:=by
     have hle:=Ř ((K 1 R×ˢ K 1 R)×ˢ (K 1 R×ˢ K 1 R))
       (fun x=>x.1.1<=x.1.2/\x.2.1<=x.2.2/\x.1≠x.2/\x.1.1*x.1.2=x.2.1*x.2.2)
     simp only[ļ,Ŧ,ł]at hle
     rw[show R*R*(R*R)=R^4 by ring]at hle
     exact hle
   refine(ą (fun qa=>
     if h:∃x∈f2,x.1.1=qa.2/\x.1.1∈T qa.1/\x.1.2∈T qa.1/\x.2.1∈T qa.1/\x.2.2∈T qa.1 then
       h.choose else((0,0),(0,0))) ?_ ?_).trans g1
   · rintro⟨q,a⟩ h7
     rcases mem_biUnion.mp h7 with⟨q',_,b2⟩
     rcases mem_image.mp b2 with⟨a',gW,heq⟩
     rcases Prod.mk.inj heq with⟨rfl,rfl⟩
     have hex:=(mem_filter.mp gW).2
     simp only[dif_pos hex]
     exact hex.choose_spec.1
   · rintro⟨b3,a₁⟩ h₁ ⟨b4,a₂⟩ h₂ heq
     simp only[Ķ]at h₁ h₂
     rcases mem_biUnion.mp h₁ with⟨fH,f6,gv⟩
     rcases mem_image.mp gv with⟨hH,gb,gf⟩
     rcases Prod.mk.inj gf with⟨gH,gy⟩
     subst gH;subst gy
     rcases mem_biUnion.mp h₂ with⟨fI,f7,gw⟩
     rcases mem_image.mp gw with⟨hJ,gd,gg⟩
     rcases Prod.mk.inj gg with⟨gI,gz⟩
     subst gI;subst gz
     have ff:=(mem_filter.mp gb).2
     have fC:=(mem_filter.mp gd).2
     simp only[dif_pos ff,dif_pos fC]at heq
     set x:=ff.choose
     obtain⟨gu,gQ,gM,gN,gO,gP⟩:=ff.choose_spec
     obtain⟨_,fL,fM,fN,fO,fP⟩:=fC.choose_spec
     rw[←heq]at fL fM fN fO fP
     have f9:fH=fI:=fU x gu fH f6 fI f7 gM gN gO gP fM fN fO fP
     exact ġ f9 (gQ.symm.trans fL)
 have g3:∀q∈Qn,∀m,((S q×ˢ S q).filter fun p=>p.1*p.2=m).card<=2:=by
   intro q hq m
   by_contra fS;push Not at fS
   have gG:((S q×ˢ S q).filter fun p=>p.1*p.2=m).Nonempty:=Finset.card_pos.mp (by omega)
   obtain⟨⟨a,b⟩,hab⟩:=gG
   let P:=(S q×ˢ S q).filter fun p=>p.1*p.2=m
   have gJ:(P.filter fun p=>p≠(a,b)/\p≠(b,a)).Nonempty:=by
     have hle:P.card<=(P.filter fun p=>p≠(a,b)/\p≠(b,a)).card+({(a,b),(b,a)}:l (ℕ×ℕ)).card:=by
       have gK:P⊆(P.filter fun p=>p≠(a,b)/\p≠(b,a))∪{(a,b),(b,a)}:=by
         intro p hp;simp only[mem_union,mem_filter,mem_insert,mem_singleton];tauto
       exact(card_le_card gK).trans (card_union_le _ _)
     have h2:({(a,b),(b,a)}:l (ℕ×ℕ)).card<=2:=ko _ _|>.trans (by simp)
     change 3<=P.card at fS
     exact Finset.card_pos.mp (by omega)
   obtain⟨⟨c,d⟩,fb⟩:=gJ
   have fo:=(mem_filter.mp fb).1
   have f4:=(mem_filter.mp fb).2
   have hX:=(mem_product.mp (mem_filter.mp hab).1).1
   have hY:=(mem_product.mp (mem_filter.mp hab).1).2
   have hZ:=(mem_product.mp (mem_filter.mp fo).1).1
   have i0:=(mem_product.mp (mem_filter.mp fo).1).2
   have f0:a*b=c*d:=(mem_filter.mp hab).2.trans (mem_filter.mp fo).2.symm
   let a':=min a b;let b':=max a b
   let c':=min c d;let d':=max c d
   have g2:((a',b'),(c',d'))∈f2:=by
     have f8:∀u∈S q,u∈K 1 R:=fun u hu=>by
       have f3:=mem_Icc.mp (mem_filter.mp (mem_filter.mp hu).1).1
       exact mem_Icc.mpr ⟨f3.1,f3.2.trans (min_le_right _ _)⟩
     have gx:a'∈K 1 R:=by dsimp [a'];rcases min_choice a b with h | h<;>rw[h]<;>exact f8 _ (by assumption)
     have gA:b'∈K 1 R:=by dsimp [b'];rcases max_choice a b with h | h<;>rw[h]<;>exact f8 _ (by assumption)
     have gC:c'∈K 1 R:=by dsimp [c'];rcases min_choice c d with h | h<;>rw[h]<;>exact f8 _ (by assumption)
     have gD:d'∈K 1 R:=by dsimp [d'];rcases max_choice c d with h | h<;>rw[h]<;>exact f8 _ (by assumption)
     have gF:(a',b')≠(c',d'):=by
       intro heq;rcases Prod.mk.inj heq with⟨h1,h2⟩
       dsimp [a',b',c',d']at h1 h2
       rcases le_total a b with b6 | b6<;>rcases le_total c d with b5 | b5
       · rw[min_eq_left b6,min_eq_left b5]at h1;rw[max_eq_right b6,max_eq_right b5]at h2
         exact f4.1 (ġ h1.symm h2.symm)
       · rw[min_eq_left b6,min_eq_right b5]at h1;rw[max_eq_right b6,max_eq_left b5]at h2
         exact f4.2 (ġ h2.symm h1.symm)
       · rw[min_eq_right b6,min_eq_left b5]at h1;rw[max_eq_left b6,max_eq_right b5]at h2
         exact f4.2 (ġ h1.symm h2.symm)
       · rw[min_eq_right b6,min_eq_right b5]at h1;rw[max_eq_left b6,max_eq_left b5]at h2
         exact f4.1 (ġ h2.symm h1.symm)
     refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨gx,gA⟩,mem_product.mpr ⟨gC,gD⟩⟩,
       min_le_max,min_le_max,gF, ?_⟩
     dsimp [a',b',c',d']
     rw[min_mul_max,min_mul_max];exact f0
   have fh:a'∈S q:=by dsimp [a'];rcases min_choice a b with h | h<;>rw[h]<;>assumption
   have g6:a'∈del q:=by
     refine mem_filter.mpr ⟨(mem_filter.mp fh).1,((a',b'),(c',d')),g2,rfl,
       (mem_filter.mp fh).1, ?_, ?_, ?_⟩
     · dsimp [b'];rcases max_choice a b with h | h<;>rw[h]<;>exact(mem_filter.mp (by assumption)).1
     · dsimp [c'];rcases min_choice c d with h | h<;>rw[h]<;>exact(mem_filter.mp (by assumption)).1
     · dsimp [d'];rcases max_choice c d with h | h<;>rw[h]<;>exact(mem_filter.mp (by assumption)).1
   exact(mem_filter.mp fh).2 g6
 let b1 (j:ℕ):l ℕ:=(K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j
 let ab (j:ℕ):ℕ:=
   if h:(b1 j).Nonempty then
     ((b1 j).exists_max_image (fun q=>(S q).card) h).choose
   else 0
 let Sj (j:ℕ):l ℕ:=if(b1 j).Nonempty then S (ab j)else ∅
 let U (j:ℕ):l ℕ:=Sj j∪((y Z j).filter o)
 have fy:∀j t,t∈Sj j->isSmooth Z t:=by
   intro j t ht
   dsimp [Sj]at ht
   split_ifs at ht with aR
   · have fw:=(mem_filter.mp ht).1
     have gk:=(mem_filter.mp fw).2
     have f5:ab j∈b1 j:=by
       dsimp [ab];rw[dif_pos aR]
       exact((b1 j).exists_max_image (fun q=>(S q).card) aR).choose_spec.1
     have f1:(ab j).Prime:=(mem_filter.mp f5).2.1
     have hK:n<(ab j)*(ab j):=(mem_filter.mp f5).2.2.1
     have gn:t<=n/ab j:=(mem_Icc.mp (mem_filter.mp fw).1).2.trans (min_le_left _ _)
     have hS:1<=t:=(mem_Icc.mp (mem_filter.mp fw).1).1
     have g7:a0 (ab j*t)=ab j:=by
       have gh:t<ab j:=by
         have:ab j*t<=n:=(û _ gn).trans (ŉ n _)
         nlinarith
       have gj:(ab j*t).primeFactors.Nonempty:=
         ⟨ab j,Nat.mem_primeFactors.mpr ⟨f1,dvd_mul_right _ _,Ģ f1.ne_zero (by omega)⟩⟩
       simp only[a0,dif_pos gj]
       apply le_antisymm
       · rw[Ś];intro p hp
         rcases(Ó hp).dvd_mul.mp (Ċ hp)with h | h
         · exact le_of_eq ((É (Ó hp) f1).mp h)
         · exact(ý (by omega) h).trans gh.le
       · exact Ŕ _ _ (Nat.mem_primeFactors.mpr ⟨f1,dvd_mul_right _ _,Ģ f1.ne_zero (by omega)⟩)
     have fe:=(mem_filter.mp gk).2.2.2
     rw[g7,Í _ f1.pos]at fe
     exact fe
   · exact ř (notMem_empty _ ht)
 have g4:∀j,Sj j⊆K 1 j:=by
   intro j u hu
   dsimp [Sj]at hu;split_ifs at hu with aR
   · have f5:ab j∈b1 j:=by
       dsimp [ab];rw[dif_pos aR]
       exact((b1 j).exists_max_image (fun q=>(S q).card) aR).choose_spec.1
     have hdiv:n/ab j=j:=(mem_filter.mp f5).2.2.2
     have f3:=mem_Icc.mp (mem_filter.mp (mem_filter.mp hu).1).1
     exact mem_Icc.mpr ⟨f3.1,hdiv▸(f3.2.trans (min_le_left _ _))⟩
   · exact ř (notMem_empty _ hu)
 have fX:∀i j m,((Sj i×ˢ Sj j).filter fun p=>p.1*p.2=m).card<=2:=by
   intro i j m
   dsimp [Sj];split_ifs with hi hj hj
   · have h8:ab i∈Qn:=by
       have h:=((b1 i).exists_max_image (fun q=>(S q).card) hi).choose_spec.1
       dsimp [ab];rw[dif_pos hi]
       have h':=mem_filter.mp h;exact mem_filter.mpr ⟨h'.1,h'.2.1,h'.2.2.1⟩
     have fT:ab j∈Qn:=by
       have h:=((b1 j).exists_max_image (fun q=>(S q).card) hj).choose_spec.1
       dsimp [ab];rw[dif_pos hj]
       have h':=mem_filter.mp h;exact mem_filter.mpr ⟨h'.1,h'.2.1,h'.2.2.1⟩
     by_cases f9:ab i=ab j
     · rw[f9];exact g3 (ab j) fT m
     · refine(card_le_card ?_).trans (fB (ab i) h8 (ab j) fT f9 m)
       intro p hp;have bR:=mem_filter.mp hp
       exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (mem_product.mp bR.1).1).1,
         (mem_filter.mp (mem_product.mp bR.1).2).1⟩,bR.2⟩
   · simp
   · simp
   · simp
 have g0:compatible U:=e9 Sj g4 fy fX
 have g5:∀j:ℕ,(U j).card=(Sj j).card+(e j-e (min j Z)):=by
   intro j
   have gm:Disjoint (Sj j) ((y Z j).filter o):=by
     rw[Ê];intro p h1 h2
     have fe:=fy j p h1
     have fq:=mem_filter.mp h2
     have:=fe p (Nat.mem_primeFactors.mpr ⟨fq.2,dvd_refl p,fq.2.ne_zero⟩)
     have:=(mem_Ioc.mp fq.1).1;omega
   rw[ó gm]
   congr 1
   apply ť
   rw[aH,aH]
   have fu:Disjoint ((y Z j).filter o) (aF (min j Z)):=by
     rw[Ê];intro p h1 h2
     simp only[aF,mem_filter,mem_Ioc,mem_Icc]at h1 h2;omega
   rw[←ó fu]
   apply congrArg Ť;ext p
   simp only[aF,mem_union,mem_filter,mem_Ioc,mem_Icc]
   constructor
   · rintro(⟨⟨_,h2⟩,hp⟩ |⟨⟨h1,h2⟩,hp⟩)
     · exact⟨⟨hp.one_lt.le,h2⟩,hp⟩
     · exact⟨⟨h1,h2.trans (min_le_left _ _)⟩,hp⟩
   · rintro⟨⟨h1,h2⟩,hp⟩
     by_cases hle:p<=Z
     · exact i3 ⟨⟨h1,le_min h2 hle⟩,hp⟩
     · exact jY ⟨⟨by omega,h2⟩,hp⟩
 have hE:bd.card<=(∑j∈K 1 n,a3 n j*(Sj j).card)+R^4:=by
   have fZ:∀q∈Qn,(T q).card<=(S q).card+(del q).card:=fun q _=>by
     have:=ŕ (s:=T q) (p:=fun a=>a∈del q)
     have h1:((T q).filter fun a=>a∈del q).card<=(del q).card:=
       card_le_card fun a ha=>(mem_filter.mp ha).2
     dsimp [S];omega
   have hM:bd.card<=(∑q∈Qn,(S q).card)+∑q∈Qn,(del q).card:=by
     rw[fY,←à]
     exact Ë fZ
   have ga:Qn=(K 1 n).biUnion b1:=by
     ext q;simp only[Qn,b1,mem_biUnion,mem_filter,mem_Icc]
     constructor
     · rintro⟨⟨h6,fc⟩,hp,eR⟩
       exact⟨n/q,⟨į fc hp.pos,Ĳ n q⟩,⟨h6,fc⟩,hp,eR,rfl⟩
     · rintro⟨_,_,h1,hp,eR,_⟩;exact⟨h1,hp,eR⟩
   have c0:ï (K 1 n:Set ℕ) b1:=by
     intro gR _ gS _ aR;change Disjoint _ _;rw[Ê]
     intro q h1 h2;exact aR ((mem_filter.mp h1).2.2.2.symm.trans (mem_filter.mp h2).2.2.2)
   have hN:∑q∈Qn,(S q).card<=∑j∈K 1 n,a3 n j*(Sj j).card:=by
     rw[ga,kB c0]
     refine Ë fun j _=> ?_
     by_cases aR:(b1 j).Nonempty
     · have gE:∀q∈b1 j,(S q).card<=(Sj j).card:=fun q hq=>by
         dsimp [Sj];rw[if_pos aR];dsimp [ab];rw[dif_pos aR]
         exact((b1 j).exists_max_image (fun q=>(S q).card) aR).choose_spec.2 q hq
       calc∑q∈b1 j,(S q).card<=∑_q∈b1 j,(Sj j).card:=Ë gE
         _=(b1 j).card*(Sj j).card:=by rw[đ,smul_eq_mul]
         _=a3 n j*(Sj j).card:=rfl
     · rw[Ĉ]at aR;simp[aR]
   omega
 have g8:BddAbove {s:ℕ | ∃U:ℕ->l ℕ,compatible U/\
     s=∑j∈K 1 n,a3 n j*(U j).card}:=by
   refine⟨n*n, ?_⟩
   rintro s ⟨U',gV,rfl⟩
   calc∑j∈K 1 n,a3 n j*(U' j).card
       <=∑j∈K 1 n,a3 n j*n:=Ë fun j hj=>
         û _ (((card_le_card (gV.1 j)).trans (by simp)).trans (mem_Icc.mp hj).2)
     _=(∑j∈K 1 n,a3 n j)*n:=(iM _ _ _).symm
     _<=n*n:=by
         apply Ć
         have c0:ï (K 1 n:Set ℕ) b1:=by
           intro gR _ gS _ aR;change Disjoint _ _;rw[Ê]
           intro q h1 h2;exact aR ((mem_filter.mp h1).2.2.2.symm.trans (mem_filter.mp h2).2.2.2)
         change(∑j∈K 1 n,(b1 j).card)<=n
         rw[←ã c0]
         refine(card_le_card ?_).trans (by simp:(K 1 n).card<=n)
         intro q hq;rcases mem_biUnion.mp hq with⟨_,_,b2⟩;exact(mem_filter.mp b2).1
 have hB:∑j∈K 1 n,a3 n j*(U j).card<=G n:=
   le_csSup g8 ⟨U,g0,rfl⟩
 have hr:∑j∈K 1 n,a3 n j*(U j).card=
     (∑j∈K 1 n,a3 n j*(Sj j).card)+
     ∑j∈K 1 n,a3 n j*(e j-e (min j Z)):=by
   rw[←à]
   refine Ã rfl fun j _=> ?_
   rw[g5 j,mul_add]
 omega
private noncomputable def Yf (n:ℕ):ℕ:=⌊(Q (n:D))^(24:ℕ)⌋₊
private noncomputable def Zf (n:ℕ):ℕ:=⌊Q (n:D)⌋₊
private noncomputable def Wf (n:ℕ):ℕ:=⌊(Q (n:D))^(1/8:D)⌋₊
private noncomputable def Rf (n:ℕ):ℕ:=(Yf n)^4
private noncomputable def err (n:ℕ):D:=
 (48*(((M 2 n+1:ℕ):D)^3)*(n:D)/(Yf n:D)^(1/4:D)+
  ((Yf n:D)^6)+
  2*((Rf n:D)*J (n:D))+
  120000*((n:D)/Q (n:D))/((Wf n:D)/2)^(1/4:D)*
    ((M 2 (Rf n)+1:ℕ):D)*(Q ((M 2 n+2:ℕ):D)+1)+
  1600*(n:D)/(Q (n:D))^2+
  ((Wf n:D)^2)*(400*((n:D)/(Q (n:D)*J (Zf n:D)))+40*J (n:D))+
  ((Rf n:D)^4))/
 ((n:D)/Q (n:D))
private lemma cd (k:ℕ):
   X (fun n:ℕ=>(Q (n:D))^k/(n:D)) H (𝓝 0):=by
 have h1:=((isLittleO_log_rpow_atTop (by positivity:(0:D)<1/((k:D)+1))).tendsto_div_nhds_zero.comp
   tendsto_natCast_atTop_atTop).pow k
 have h2:X (fun n:ℕ=>((n:D)^(-(1/((k:D)+1))))) H (𝓝 0):=
   (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
 have h3:=h1.mul h2
 simp only[mul_zero]at h3
 refine h3.congr' ?_
 filter_upwards[Â 2]with n hn
 have ab:(0:D)<(n:D):=by positivity
 dsimp only[jk]
 rw[div_pow,←ÿ ((n:D)^(1/((k:D)+1))) k,←Ā ab.le,
     div_eq_mul_inv,mul_assoc,←ģ ab.le,←f ab]
 have aR:-(1/((k:D)+1)*(k:D))+-(1/((k:D)+1))=-1:=by
   field_simp[show(k:D)+1≠0 by positivity];ring
 rw[aR,kP,←div_eq_mul_inv]
private lemma dv (k:ℕ):
   X (fun n:ℕ=>(Q (n:D))^k/J (n:D)) H (𝓝 0):=by
 have h1:=((isLittleO_log_rpow_atTop (by positivity:(0:D)<1/(2*((k:D)+1)))).tendsto_div_nhds_zero.comp
   tendsto_natCast_atTop_atTop).pow k
 have h2:X (fun n:ℕ=>(n:D)^(-(1/(2*((k:D)+1))))) H (𝓝 0):=
   (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
 have h3:=h1.mul h2
 simp only[mul_zero]at h3
 refine h3.congr' ?_
 filter_upwards[Â 2]with n hn
 have ab:(0:D)<(n:D):=by positivity
 dsimp only[jk]
 rw[div_pow,←ÿ ((n:D)^(1/(2*((k:D)+1)))) k,←Ā ab.le,
     div_eq_mul_inv,mul_assoc,←ģ ab.le,←f ab,s]
 have aR:-(1/(2*((k:D)+1))*(k:D))+-(1/(2*((k:D)+1)))=-(1/2):=by
   field_simp[show(k:D)+1≠0 by positivity];ring
 rw[aR,ģ ab.le,←div_eq_mul_inv]
private lemma eu {n:ℕ} (hn:16<=n) (hL:(2:D)^16<=Q (n:D)):
   let L:=Q (n:D)
   (((Wf n:D)^2)*(400*((n:D)/(L*J (Zf n:D)))+40*J (n:D)))/
     ((n:D)/L)<=400*2/L^(1/4:D)+40*(L^2/J (n:D)):=by
 intro L
 have f1:(65536:D)<=L:=by norm_num at hL;exact hL
 have ab:0<L:=by linarith
 have aR:(0:D)<(n:D):=by exact_mod_cast(show 0<n by omega)
 have b3:L/2<=(Zf n:D):=by
   have:L-1<(Zf n:D):=Ŋ L
   linarith
 have b2:(Wf n:D)<=L^(1/8:D):=ĳ (by positivity)
 have bR:J (n:D)*J (n:D)=(n:D):=õ aR.le
 have b6:J (n:D)≠0:=(Real.sqrt_pos.mpr aR).ne'
 have b7:J (L/2)<=J (Zf n:D):=Ħ b3
 have b5:L^(1/2:D)/2<=J (Zf n:D):=by
   rw[lH ab.le,s]at b7
   have bd:J 2<=2:=by nlinarith[Ğ (by norm_num:(0:D)<=2),ê 2]
   have:L^(1/2:D)/2<=L^(1/2:D)/J 2:=
     div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by norm_num)) bd
   linarith
 have f3:(Wf n:D)^2<=L^(1/4:D):=by
   calc(Wf n:D)^2<=(L^(1/8:D))^2:=pow_le_pow_left₀ (by positivity) b2 2
     _=L^(1/4:D):=by rw[←ÿ _ 2,←Ā ab.le];norm_num
 have f0:(Wf n:D)^2<=L:=by
   have:L^(1/4:D)<=L^(1:D):=Ú (by linarith) (by norm_num)
   rw[ı]at this;linarith
 have b1:(((Wf n:D)^2)*(400*((n:D)/(L*J (Zf n:D)))+40*J (n:D)))/
     ((n:D)/L)=
     400*(Wf n:D)^2/J (Zf n:D)+40*((Wf n:D)^2*L/J (n:D)):=by
   set zR:=J (Zf n:D)
   set w2:=(Wf n:D)^2
   have b4:zR≠0:=(Real.sqrt_pos.mpr (by linarith)).ne'
   have c0:(w2*(400*((n:D)/(L*zR))))/((n:D)/L)=400*w2/zR:=by
     field_simp[aR.ne',ab.ne',b4]
   have eR:(w2*(40*J (n:D)))/((n:D)/L)=40*(w2*L/J (n:D)):=by
     field_simp[aR.ne',ab.ne',b6];nlinarith[bR]
   rw[mul_add,add_div,c0,eR]
 rw[b1]
 have ha:400*(Wf n:D)^2/J (Zf n:D)<=400*2/L^(1/4:D):=by
   calc 400*(Wf n:D)^2/J (Zf n:D)
       <=400*L^(1/4:D)/(L^(1/2:D)/2):=by
         apply div_le_div₀ (by positivity) (by gcongr) (by positivity) b5
     _=400*2/L^(1/4:D):=by
         have f2:L^(1/4:D)*L^(1/4:D)=L^(1/2:D):=by
           rw[←f ab];norm_num
         field_simp[(ĭ ab (1/4:D)).ne',(ĭ ab (1/2:D)).ne']
         nlinarith
 have hb:40*((Wf n:D)^2*L/J (n:D))<=40*(L^2/J (n:D)):=by
   gcongr;nlinarith
 linarith
private lemma ed:X err H (𝓝 0):=by
 have b1:X (fun n:ℕ=>Q (n:D)) H H:=
   Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have b7:∀{p:D},0<p->X (fun n:ℕ=>(Q (n:D))^p) H H:=fun hp=>
   (tendsto_rpow_atTop hp).comp b1
 have b6:=cd
 have b5:=dv
 have bd:∀ᶠ n:ℕ in H,(2:D)^16<=Q (n:D):=
   b1.eventually (Â _)
 have fh:(1/2:D)<=Q 2:=by
   have:E (1/2:D)<=2:=by
     have h1:E 1<=3:=Real.exp_one_lt_d9.le.trans (by norm_num)
     have h2:(E (1/2:D))^2=E 1:=by rw[sq,←č];norm_num
     nlinarith[Ô (1/2:D)]
   exact(Ŗ (by norm_num)).mpr this
 have b3:∀n:ℕ,2<=n->((M 2 n:ℕ):D)<=2*Q (n:D):=fun n hn=>by
   have h1:((2^M 2 n:ℕ):D)<=(n:D):=by exact_mod_cast Ü 2 (by omega)
   have h2:=d (by positivity) h1
   rw[lN,ke,ë]at h2
   nlinarith
 have ff:X (fun n:ℕ=>
     (3000*(Q (n:D))^4/(Q (n:D))^6)+
     ((Q (n:D))^145/(n:D))+
     (2*((Q (n:D))^97/J (n:D)))+
     (120000*4*400*(Q (Q (n:D))+4)^2/(Q (n:D))^(1/32:D))+
     (1600/Q (n:D))+
     (400*2/(Q (n:D))^(1/4:D))+
     (40*((Q (n:D))^2/J (n:D)))+
     ((Q (n:D))^385/(n:D))) H (𝓝 0):=by
   have t1:X (fun n:ℕ=>3000*(Q (n:D))^4/(Q (n:D))^6) H (𝓝 0):=by
     have h:X (fun n:ℕ=>3000/(Q (n:D))^2) H (𝓝 0):=
       tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega:2≠0)).comp b1)
     refine h.congr' ?_;filter_upwards[Â 2]with n hn
     have b2:Q (n:D)≠0:=(v (by exact_mod_cast(show 1<n by omega))).ne'
     field_simp[b2]
   have t2:X (fun n:ℕ=>(Q (n:D))^145/(n:D)) H (𝓝 0):=b6 145
   have t3:X (fun n:ℕ=>2*((Q (n:D))^97/J (n:D))) H (𝓝 0):=by
     simpa using(b5 97).const_mul 2
   have t4:X (fun n:ℕ=>
       120000*4*400*(Q (Q (n:D))+4)^2/(Q (n:D))^(1/32:D)) H (𝓝 0):=by
     have fa:=((isLittleO_log_rpow_atTop (by norm_num:(0:D)<1/64)).tendsto_div_nhds_zero.comp b1)
     have f8:X (fun n:ℕ=>4/(Q (n:D))^(1/64:D)) H (𝓝 0):=
       tendsto_const_nhds.div_atTop (b7 (by norm_num))
     have b4:=((fa.add f8).pow 2).const_mul (120000*4*400)
     simp only[add_zero,zero_pow (by norm_num:2≠0),mul_zero]at b4
     refine b4.congr' ?_;filter_upwards[Â 2]with n hn
     have b2:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
     have fe:((Q (n:D))^(1/64:D))^2=(Q (n:D))^(1/32:D):=by
       rw[←ÿ _ 2,←Ā b2.le];norm_num
     dsimp only[jk]
     rw[←add_div,div_pow,fe];ring
   have t5:X (fun n:ℕ=>1600/Q (n:D)) H (𝓝 0):=
     tendsto_const_nhds.div_atTop b1
   have t6:X (fun n:ℕ=>400*2/(Q (n:D))^(1/4:D)) H (𝓝 0):=
     tendsto_const_nhds.div_atTop (b7 (by norm_num))
   have t7:X (fun n:ℕ=>40*((Q (n:D))^2/J (n:D))) H (𝓝 0):=by
     simpa using(b5 2).const_mul 40
   have t8:X (fun n:ℕ=>(Q (n:D))^385/(n:D)) H (𝓝 0):=b6 385
   simpa using((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8
 refine squeeze_zero' ?_ ?_ ff
 · filter_upwards[Â 4]with n hn
   have b2:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
   have fj:0<=Q ((M 2 n+2:ℕ):D):=
     î (by exact_mod_cast(show 1<=M 2 n+2 by omega))
   dsimp [err];positivity
 · filter_upwards[bd,Â 16]with n hL hn
   set L:=Q (n:D)
   have fp:(65536:D)<=L:=by norm_num at hL;exact hL
   have aR:0<L:=by linarith
   have ab:(0:D)<(n:D):=by positivity
   have f7:0<(n:D)/L:=div_pos ab aR
   have c0:L^24/2<=(Yf n:D):=by
     have h1:L^24-1<(Yf n:D):=Ŋ _
     have h2:(2:D)<=L^24:=by
       calc(2:D)<=L:=by linarith
         _=L^1:=(pow_one L).symm
         _<=L^24:=pow_le_pow_right₀ (by linarith) (by omega)
     linarith
   have eR:(Yf n:D)<=L^24:=ĳ (by positivity)
   have fm:L/2<=(Zf n:D):=by
     have h1:L-1<(Zf n:D):=Ŋ _
     linarith
   have fk:L^(1/8:D)/2<=(Wf n:D):=by
     have h1:L^(1/8:D)-1<(Wf n:D):=Ŋ _
     have h2:(4:D)<=L^(1/8:D):=by
       have:(4:D)^(8:D)<=L:=by norm_num;linarith
       calc(4:D)=((4:D)^(8:D))^(1/8:D):=by rw[←Ā (by norm_num)];norm_num
         _<=L^(1/8:D):=ć (by positivity) this (by norm_num)
     linarith
   have fl:(Wf n:D)<=L^(1/8:D):=ĳ (by positivity)
   have bR:(Rf n:D)<=L^96:=by
     dsimp [Rf];push_cast
     calc(Yf n:D)^4<=(L^24)^4:=pow_le_pow_left₀ (by positivity) eR 4
       _=L^96:=by ring
   have fb:((M 2 n+1:ℕ):D)<=3*L:=by
     have:=b3 n (by omega);push_cast;linarith
   have fu:(48*(((M 2 n+1:ℕ):D)^3)*(n:D)/(Yf n:D)^(1/4:D))/((n:D)/L)<=
       3000*L^4/L^6:=by
     have f6:L^6/2<=(Yf n:D)^(1/4:D):=by
       have h1:(L^24/2)^(1/4:D)<=(Yf n:D)^(1/4:D):=
         ć (by positivity) c0 (by norm_num)
       have h2:(L^24/2)^(1/4:D)=L^6/(2:D)^(1/4:D):=by
         rw[jG (by positivity) (by norm_num),←ÿ L 24,←Ā aR.le]
         norm_num
       have f3:(2:D)^(1/4:D)<=2:=
         (Ú (by norm_num) (by norm_num:(1/4:D)<=1)).trans (by rw[ı])
       have h3:L^6/2<=L^6/(2:D)^(1/4:D):=
         div_le_div_of_nonneg_left (by positivity) (by positivity) f3
       linarith
     have heq:(48*(((M 2 n+1:ℕ):D)^3)*(n:D)/(Yf n:D)^(1/4:D))/((n:D)/L)=
         48*(((M 2 n+1:ℕ):D)^3)*L/(Yf n:D)^(1/4:D):=by
       field_simp[ab.ne',aR.ne']
     rw[heq]
     calc 48*(((M 2 n+1:ℕ):D)^3)*L/(Yf n:D)^(1/4:D)
         <=48*((3*L)^3)*L/(L^6/2):=by
           apply div_le_div₀ (by positivity) _ (by positivity) f6
           have:((M 2 n+1:ℕ):D)^3<=(3*L)^3:=pow_le_pow_left₀ (by positivity) fb 3
           nlinarith
       _=2592*L^4/L^6:=by ring
       _<=3000*L^4/L^6:=by gcongr;norm_num
   have fv:((Yf n:D)^6)/((n:D)/L)<=L^145/(n:D):=by
     rw[div_div_eq_mul_div]
     apply Á _ ab.le
     calc(Yf n:D)^6*L<=(L^24)^6*L:=by gcongr
       _=L^145:=by ring
   have fw:(2*((Rf n:D)*J (n:D)))/((n:D)/L)<=2*(L^97/J (n:D)):=by
     have b4:J (n:D)*J (n:D)=(n:D):=õ ab.le
     have f2:J (n:D)≠0:=(Real.sqrt_pos.mpr ab).ne'
     have heq:(2*((Rf n:D)*J (n:D)))/((n:D)/L)=2*((Rf n:D)*L/J (n:D)):=by
       field_simp[ab.ne',aR.ne',f2];nlinarith
     rw[heq]
     gcongr
     calc(Rf n:D)*L<=L^96*L:=by gcongr
       _=L^97:=by ring
   have fx:(120000*((n:D)/L)/((Wf n:D)/2)^(1/4:D)*
         ((M 2 (Rf n)+1:ℕ):D)*(Q ((M 2 n+2:ℕ):D)+1))/((n:D)/L)<=
       120000*4*400*(Q L+4)^2/L^(1/32:D):=by
     have heq:(120000*((n:D)/L)/((Wf n:D)/2)^(1/4:D)*
           ((M 2 (Rf n)+1:ℕ):D)*(Q ((M 2 n+2:ℕ):D)+1))/((n:D)/L)=
         120000*((M 2 (Rf n)+1:ℕ):D)*(Q ((M 2 n+2:ℕ):D)+1)/
           ((Wf n:D)/2)^(1/4:D):=by
       field_simp[f7.ne']
     rw[heq]
     have f5:L^(1/32:D)/4<=((Wf n:D)/2)^(1/4:D):=by
       have h1:(L^(1/8:D)/4)^(1/4:D)<=((Wf n:D)/2)^(1/4:D):=
         ć (by positivity) (by linarith) (by norm_num)
       have h2:(L^(1/8:D)/4)^(1/4:D)=L^(1/32:D)/(4:D)^(1/4:D):=by
         rw[jG (by positivity) (by norm_num),←Ā aR.le];norm_num
       have f4:(4:D)^(1/4:D)<=4:=
         (Ú (by norm_num) (by norm_num:(1/4:D)<=1)).trans (by rw[ı])
       have h3:L^(1/32:D)/4<=L^(1/32:D)/(4:D)^(1/4:D):=
         div_le_div_of_nonneg_left (by positivity) (by positivity) f4
       linarith
     have f0:((M 2 (Rf n)+1:ℕ):D)<=400*(Q L+4):=by
       have f9:2<=Rf n:=by
         have:(2:D)<=(Rf n:D):=by
           dsimp [Rf];push_cast
           have fi:(4:D)<=L^24:=by
             calc(4:D)<=L:=by linarith
               _=L^1:=(pow_one L).symm
               _<=L^24:=pow_le_pow_right₀ (by linarith) (by omega)
           have:(2:D)<=(Yf n:D):=by linarith
           calc(2:D)<=(Yf n:D):=this
             _=(Yf n:D)^1:=(pow_one _).symm
             _<=(Yf n:D)^4:=pow_le_pow_right₀ (by linarith) (by omega)
         exact_mod_cast this
       have h1:=b3 (Rf n) f9
       have h2:Q (Rf n:D)<=96*Q L:=by
         calc Q (Rf n:D)<=Q (L^96):=d (by positivity) bR
           _=96*Q L:=by rw[ë];norm_num
       have ft:0<=Q L:=î (by linarith)
       push_cast;linarith
     have f1:Q ((M 2 n+2:ℕ):D)+1<=Q L+4:=by
       have hle:((M 2 n+2:ℕ):D)<=4*L:=by
         have:=b3 n (by omega);push_cast;linarith
       have h1:Q ((M 2 n+2:ℕ):D)<=Q (4*L):=
         d (by positivity) hle
       rw[jo (by norm_num) aR.ne']at h1
       have fo:Q 4<=3:=by linarith[Õ (by norm_num:(0:D)<4)]
       linarith
     have fq:0<=Q L+4:=by have:=î (by linarith:(1:D)<=L);linarith
     calc 120000*((M 2 (Rf n)+1:ℕ):D)*(Q ((M 2 n+2:ℕ):D)+1)/
           ((Wf n:D)/2)^(1/4:D)
         <=120000*(400*(Q L+4))*(Q L+4)/(L^(1/32:D)/4):=by
           apply div_le_div₀ (by positivity) _ (by positivity) f5
           have fc:0<=Q ((M 2 n+2:ℕ):D)+1:=by
             have:0<=Q ((M 2 n+2:ℕ):D):=î (by exact_mod_cast(show 1<=M 2 n+2 by omega))
             linarith
           have:=mul_le_mul f0 f1 fc (by positivity)
           nlinarith
       _=120000*4*400*(Q L+4)^2/L^(1/32:D):=by ring
   have fy:(1600*(n:D)/L^2)/((n:D)/L)<=1600/L:=by
     have:(1600*(n:D)/L^2)/((n:D)/L)=1600/L:=by field_simp[ab.ne',aR.ne']
     linarith
   have fA:=eu hn hL
   have fB:((Rf n:D)^4)/((n:D)/L)<=L^385/(n:D):=by
     rw[div_div_eq_mul_div]
     apply Á _ ab.le
     calc(Rf n:D)^4*L<=(L^96)^4*L:=by gcongr
       _=L^385:=by ring
   dsimp [err]
   simp only[add_div]
   linarith
private lemma eD {n R:ℕ} {A:l ℕ} (hA:admissible n A):
   let A3:=A.filter fun a=>a0 a*a0 a<=n/\a/a0 a<R
   let A4:=A.filter fun a=>2<=a/\a0 (a/a0 a)=a0 a/\(a/a0 a)/a0 a<R
   (A3.card:D)<=(R:D)*J (n:D)/\
   (A4.card:D)<=(R:D)*J (n:D):=by
 intro A3 A4
 constructor
 · have hle:A3.card<=(K 1 (V n)×ˢ K 1 R).card:=by
     refine ą (fun a=>(a0 a,a/a0 a)) ?_ ?_
     · intro a ha
       have b6:=(mem_filter.mp ha).1
       have f0:1<=a:=(mem_Icc.mp (hA.1 b6)).1
       have bR:=(mem_filter.mp ha).2.1
       have f6:=(mem_filter.mp ha).2.2
       have f1:1<=a0 a:=by
         by_cases bd:a.primeFactors.Nonempty
         · simp only[a0,dif_pos bd];exact(Ó (ji _ bd)).one_lt.le
         · simp only[a0,dif_neg bd,le_refl]
       have f5:1<=a/a0 a:=by
         by_cases ab:2<=a
         · exact į (ý (by omega) (au ab)) (aB ab).pos
         · have:a=1:=by omega
           subst this;have b7:a0 1=1:=by simp[a0]
           rw[b7]
       exact mem_product.mpr ⟨mem_Icc.mpr ⟨f1,Nat.le_sqrt.mpr bR⟩,mem_Icc.mpr ⟨f5,f6.le⟩⟩
     · intro a₁ b3 a₂ b4 heq
       rcases Prod.mk.inj heq with⟨hq,ht⟩
       have hmul:∀a∈A3,a0 a*(a/a0 a)=a:=fun a ha=>by
         have f0:1<=a:=(mem_Icc.mp (hA.1 (mem_filter.mp ha).1)).1
         by_cases ab:2<=a
         · exact Ì (au ab)
         · have:a=1:=by omega
           subst this;have b7:a0 1=1:=by simp[a0]
           rw[b7]
       rw[←hmul a₁ b3,←hmul a₂ b4,ht,hq]
   rw[ļ,Ŧ,Ŧ,ł,ł]at hle
   have eR:(A3.card:D)<=(V n:D)*(R:D):=by exact_mod_cast hle
   have f4:(V n:D)<=J (n:D):=
     Ĥ (by rw[sq];exact_mod_cast Ę n)
   nlinarith[show(0:D)<=(R:D) by positivity]
 · have hle:A4.card<=(K 1 (V n)×ˢ K 1 R).card:=by
     refine ą (fun a=>(a0 a,(a/a0 a)/a0 a)) ?_ ?_
     · intro a ha
       obtain⟨b6,ab,b1,f3⟩:=mem_filter.mp ha
       have aR:(a0 a).Prime:=aB ab
       have c0:a0 a∣a:=au ab
       have b5:2<=a/a0 a:=ay (b1.symm▸aR.one_lt)
       have b2:a0 a∣a/a0 a:=by convert au b5 using 1;exact b1.symm
       have hmul:a0 a*a0 a*((a/a0 a)/a0 a)=a:=by
         calc a0 a*a0 a*((a/a0 a)/a0 a)=a0 a*(a0 a*((a/a0 a)/a0 a)):=by ring
           _=a0 a*(a/a0 a):=by rw[Ì b2]
           _=a:=Ì c0
       have f2:1<=(a/a0 a)/a0 a:=į (ý (by omega) b2) aR.pos
       have bR:a0 a*a0 a<=n:=by
         have f7:a<=n:=(mem_Icc.mp (hA.1 b6)).2;nlinarith
       exact mem_product.mpr ⟨mem_Icc.mpr ⟨aR.one_lt.le,Nat.le_sqrt.mpr bR⟩,mem_Icc.mpr ⟨f2,f3.le⟩⟩
     · intro a₁ b3 a₂ b4 heq
       rcases Prod.mk.inj heq with⟨hq,hs⟩
       have hmul:∀a∈A4,a0 a*a0 a*((a/a0 a)/a0 a)=a:=fun a ha=>by
         obtain⟨_,ab,b1,_⟩:=mem_filter.mp ha
         have aR:(a0 a).Prime:=aB ab
         have b5:2<=a/a0 a:=ay (b1.symm▸aR.one_lt)
         have b2:a0 a∣a/a0 a:=by convert au b5 using 1;exact b1.symm
         calc a0 a*a0 a*((a/a0 a)/a0 a)=a0 a*(a0 a*((a/a0 a)/a0 a)):=by ring
           _=a0 a*(a/a0 a):=by rw[Ì b2]
           _=a:=Ì (au ab)
       rw[←hmul a₁ b3,←hmul a₂ b4,hs,hq]
   rw[ļ,Ŧ,Ŧ,ł,ł]at hle
   have eR:(A4.card:D)<=(V n:D)*(R:D):=by exact_mod_cast hle
   have f4:(V n:D)<=J (n:D):=
     Ĥ (by rw[sq];exact_mod_cast Ę n)
   nlinarith[show(0:D)<=(R:D) by positivity]
theorem main:OMA.aD.H1:=by
 have fA:X (fun n:ℕ=>Q (n:D)) H H:=
   Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have fv:=cd
 have fx:X err H (𝓝 0):=ed
 have fJ:∀ᶠ n:ℕ in H,
     ((g 3 n:D)-(G n:D))/((n:D)/Q (n:D))<=err n:=by
   have fM:∀ᶠ n:ℕ in H,(2:D)^16<=Q (n:D):=
     fA.eventually (Â _)
   have fD:∀ᶠ n:ℕ in H,2*((Q (n:D))^96)^2<(n:D):=by
     have h0:=(fv 192).const_mul 2
     rw[mul_zero]at h0
     have g0:=(tendsto_order.mp h0).2 1 (by norm_num)
     filter_upwards[g0,Â 2]with n hn gr
     have fa:(0:D)<(n:D):=by positivity
     have h1:2*((Q (n:D))^192/(n:D))<1:=hn
     rw[←mul_div_assoc,div_lt_one fa]at h1
     linarith[show((Q (n:D))^96)^2=(Q (n:D))^192 by ring]
   filter_upwards[fM,fD,Â 256]with n hL gn hn
   set L:=Q (n:D)
   set Y:=Yf n;set Z:=Zf n;set W:=Wf n;set R:=Rf n
   have gk:(65536:D)<=L:=by norm_num at hL;exact hL
   have eR:0<L:=by linarith
   have fa:(0:D)<(n:D):=by positivity
   have fj:0<(n:D)/L:=div_pos fa eR
   have fX:4<=W:=by
     have h1:(4:D)<=L^(1/8:D):=by
       have:(4:D)^(8:D)<=L:=by norm_num;linarith
       calc(4:D)=((4:D)^(8:D))^(1/8:D):=by rw[←Ā (by norm_num)];norm_num
         _<=L^(1/8:D):=ć (by positivity) this (by norm_num)
     exact ŧ h1
   have fY:4*W<=Z:=by
     have fh:(W:D)<=L^(1/8:D):=ĳ (by positivity)
     have gm:4*L^(1/8:D)<=L/2:=by
       have h1:L^(1/8:D)<=L^(1/2:D):=
         Ú (by linarith) (by norm_num)
       have h2:8<=L^(1/2:D):=by
         have:(8:D)^(2:D)<=L:=by norm_num;linarith
         calc(8:D)=((8:D)^(2:D))^(1/2:D):=by rw[←Ā (by norm_num)];norm_num
           _<=L^(1/2:D):=ć (by positivity) this (by norm_num)
       have h3:L^(1/2:D)*L^(1/2:D)=L:=by rw[←f eR];norm_num
       nlinarith
     have fi:L-1<(Z:D):=Ŋ _
     have:((4*W:ℕ):D)<=(Z:D):=by push_cast;linarith
     exact_mod_cast this
   have f0:Z<=Y:=kh (by
     calc L=L^1:=(pow_one L).symm
       _<=L^24:=pow_le_pow_right₀ (by linarith) (by omega))
   have fZ:4<=Y:=by omega
   have fW:1<=R:=by dsimp [R,Rf];exact Nat.one_le_pow 4 Y (by omega)
   have gj:(R:D)<=L^96:=by
     dsimp [R,Rf];push_cast
     calc(Y:D)^4<=(L^24)^4:=pow_le_pow_left₀ (by positivity) (ĳ (by positivity)) 4
       _=L^96:=by ring
   have fR:2*R*R<=n:=by
     have:(2*R*R:D)<(n:D):=by nlinarith[show(0:D)<=(R:D) by positivity]
     exact_mod_cast this.le
   have fS:R*R<n:=by
     have:(R*R:D)<(n:D):=by nlinarith[show(0:D)<=(R:D) by positivity]
     exact_mod_cast this
   have fB:(W:D)/2<=10*((Z:D)/Q (Z:D)):=by
     have fi:L/2<=(Z:D):=by
       have h1:L-1<(Z:D):=Ŋ L
       linarith
     have f3:(0:D)<(Z:D):=by linarith
     have fy:0<Q (Z:D):=v (by linarith)
     have ga:Q (Z:D)<=2*J (Z:D):=by
       have h1:Q (J (Z:D))<=J (Z:D)-1:=
         Õ (Real.sqrt_pos.mpr f3)
       have h2:Q (Z:D)=2*Q (J (Z:D)):=by
         rw[ir f3.le];ring
       linarith
     have gb:J (Z:D)/2<=(Z:D)/Q (Z:D):=by
       rw[div_le_div_iff₀ (by norm_num) fy]
       have gs:J (Z:D)*J (Z:D)=(Z:D):=õ f3.le
       nlinarith[ê (Z:D)]
     have g8:(W:D)<=J (Z:D):=by
       have fh:(W:D)<=L^(1/8:D):=ĳ (by positivity)
       have h1:L^(1/8:D)<=J (L/2):=by
         rw[jn (by positivity) (by positivity)]
         have h2:(L^(1/8:D))^2=L^(1/4:D):=by
           rw[←ÿ _ 2,←Ā eR.le];norm_num
         rw[h2]
         have h3:L^(1/4:D)<=L^(1/2:D):=
           Ú (by linarith) (by norm_num)
         have h4:2<=L^(1/2:D):=by
           have:(2:D)^(2:D)<=L:=by norm_num;linarith
           calc(2:D)=((2:D)^(2:D))^(1/2:D):=by rw[←Ā (by norm_num)];norm_num
             _<=L^(1/2:D):=ć (by positivity) this (by norm_num)
         have h5:L^(1/2:D)*L^(1/2:D)=L:=by rw[←f eR];norm_num
         nlinarith
       exact fh.trans (h1.trans (Ħ fi))
     linarith
   rw[div_le_iff₀ fj]
   have fO:({a:ℕ | ∃A:l ℕ,A⊆K 1 n/\A.card=a/\
       ∀m:ℕ,(factorPairs A m).card<3}).Nonempty:=
     ⟨0, ∅,empty_subset _,rfl,fun m=>by simp[factorPairs]⟩
   have fN:∀a∈{a:ℕ | ∃A:l ℕ,A⊆K 1 n/\A.card=a/\
       ∀m:ℕ,(factorPairs A m).card<3},
       (a:D)<=(G n:D)+err n*((n:D)/L):=by
     rintro _ ⟨A,fL,rfl,fK⟩
     have hA:admissible n A:=⟨fL,fK⟩
     let A1:=A.filter fun a=>∃x y z,Y<x/\Y<y/\Y<z/\x*y*z=a
     let A2:=A.filter fun a=>a<=Y^6
     let A3:=A.filter fun a=>(a0 a)*(a0 a)<=n/\a/a0 a<R
     let A4:=A.filter fun a=>2<=a/\a0 (a/a0 a)=a0 a/\(a/a0 a)/a0 a<R
     let A5:=A.filter fun a=>
       let q:=a0 a;let r:=a0 (a/q);let s:=(a/q)/r
       Y<q/\Z<r/\r<q/\W<= s/\s<R
     let bd:=A.filter fun a=>
       let q:=a0 a;let r:=a0 (a/q);let u:=(a/q)/r
       Y<q/\Z<r/\r<q/\1<=u/\u<W
     let aR:=A.filter fun a=>n<(a0 a)*(a0 a)/\a/a0 a<R/\isSmooth Z (a/a0 a)
     have fE:A⊆A1∪A2∪A3∪A4∪A5∪bd∪aR:=by
       intro a ha
       simp only[mem_union,A1,A2,A3,A4,A5,bd,aR,mem_filter]
       have gp:1<=a:=(mem_Icc.mp (hA.1 ha)).1
       by_cases h1:∃x y z,Y<x/\Y<y/\Y<z/\x*y*z=a
       · left;left;left;left;left;left;exact⟨ha,h1⟩
       by_cases fl:isSmooth Y a
       ·
         have hle:a<=Y^6:=by
           by_contra bR;push Not at bR
           exact h1 (dh (by omega) fl bR)
         left;left;left;left;left;right;exact⟨ha,hle⟩
       have ab:Y<a0 a:=by
         by_contra hle;push Not at hle
         exact fl ((bF (by omega)).mp hle)
       have f9:2<=a:=by
         by_contra g1;push Not at g1;have:a=1:=by omega
         rw[this]at ab;simp[a0]at ab;omega
       set q:=a0 a
       set t:=a/q
       have fP:q.Prime:=aB f9
       have ff:q∣a:=au f9
       have fm:q*t=a:=Ì ff
       have gu:1<=t:=į (ý (by omega) ff) fP.pos
       by_cases f6:isSmooth Z t
       ·
         have f2:R=Y^4:=rfl
         have fu:t<R:=by
           by_contra c0;push Not at c0
           rw[f2]at c0
           have bR:Z*Y<t:=by
             have gg:Z*Y<=Y*Y:=Ć Y f0
             have gf:Y*Y<Y^4:=by
               have:Y^2<Y^4:=Ũ (by omega) (by omega)
               linarith[sq Y]
             omega
           obtain⟨d,hd,f8,f7⟩:=bj (by omega:1<=Z) (by omega:1<=Y) t f6 bR
           have fI:Y<t/d:=by
             by_contra hle;push Not at hle
             have hmul:d*(t/d)=t:=Ì hd
             have:d*(t/d)<=(Z*Y)*Y:=ä f7 hle
             have:(Z*Y)*Y<=Y^3:=by
               have:Z*Y*Y<=Y*Y*Y:=Ć Y (Ć Y f0)
               linarith[pow_succ Y 2,sq Y]
             have:Y^3<Y^4:=Ũ (by omega) (by omega)
             omega
           exact h1 ⟨q,d,t/d,ab,f8,fI,by
             calc q*d*(t/d)=q*(d*(t/d)):=by ring
               _=q*t:=by rw[Ì hd]
               _=a:=fm⟩
         by_cases g2:n<q*q
         · right;exact⟨ha,g2,fu,f6⟩
         · left;left;left;left;right;exact⟨ha,by omega,fu⟩
       ·
         have fo:Z<a0 t:=by
           by_contra hle;push Not at hle
           exact f6 ((bF (by omega)).mp hle)
         have ft:2<=t:=ay (by omega)
         set r:=a0 t
         set s:=t/r
         have f4:r.Prime:=aB ft
         have f5:r∣t:=au ft
         have g4:r*s=t:=Ì f5
         have g5:1<= s:=į (ý (by omega) f5) f4.pos
         have gd:r<=q:=by
           have fe:r∈a.primeFactors:=
             Nat.mem_primeFactors.mpr ⟨f4,f5.trans ⟨q,by linarith⟩,by omega⟩
           have f1:a.primeFactors.Nonempty:=⟨r,fe⟩
           dsimp [q,a0];rw[dif_pos f1];exact Ŕ _ _ fe
         have f2:R=Y^4:=rfl
         have fq:s<R:=by
           by_contra c0;push Not at c0
           rw[f2]at c0
           by_cases fb:Y<r
           · have g7:Y<s:=by
               have:Y<Y^4:=by
                 calc Y=Y^1:=(pow_one Y).symm
                  _<Y^4:=Ũ (by omega) (by omega)
               omega
             exact h1 ⟨q,r,s,ab,fb,g7,by nlinarith⟩
           · push Not at fb
             have fQ:isSmooth Y s:=by
               intro p hp
               have fk:p∈t.primeFactors:=
                 Nat.mem_primeFactors.mpr ⟨Ó hp,
                  (Ċ hp).trans ⟨r,by linarith⟩,by omega⟩
               have fC:p<=r:=by
                 have f1:t.primeFactors.Nonempty:=⟨p,fk⟩
                 dsimp [r,a0];rw[dif_pos f1];exact Ŕ _ _ fk
               exact fC.trans fb
             have bR:Y*Y<s:=by
               have:Y^2<Y^4:=Ũ (by omega) (by omega)
               have:Y*Y=Y^2:=(sq Y).symm
               omega
             obtain⟨d,hd,f8,f7⟩:=bj (by omega) (by omega) s fQ bR
             have fH:Y<r*(s/d):=by
               have fT:Y<s/d:=by
                 by_contra hle;push Not at hle
                 have hmul:d*(s/d)=s:=Ì hd
                 have:d*(s/d)<=(Y*Y)*Y:=ä f7 hle
                 have:(Y*Y)*Y=Y^3:=by ring
                 have:Y^3<Y^4:=Ũ (by omega) (by omega)
                 omega
               have g3:1<=r:=f4.one_lt.le
               exact fT.trans_le (jZ _ g3)
             exact h1 ⟨q,d,r*(s/d),ab,f8,fH,by
               calc q*d*(r*(s/d))=q*(r*(d*(s/d))):=by ring
                 _=q*(r*s):=by rw[Ì hd]
                 _=q*t:=by rw[g4]
                 _=a:=fm⟩
         by_cases fp:r=q
         · left;left;left;right;exact⟨ha,f9,fp,fp▸fq⟩
         · have fc:r<q:=by omega
           by_cases g6:W<= s
           · left;left;right;exact⟨ha,ab,fo,fc,g6,fq⟩
           · left;right;exact⟨ha,ab,fo,fc,g5,by omega⟩
     have fw:A.card<=A1.card+A2.card+A3.card+A4.card+A5.card+bd.card+aR.card:=by
       have h0:=card_le_card fE
       have h1:=card_union_le (A1∪A2∪A3∪A4∪A5∪bd) aR
       have h2:=card_union_le (A1∪A2∪A3∪A4∪A5) bd
       have h3:=card_union_le (A1∪A2∪A3∪A4) A5
       have h4:=card_union_le (A1∪A2∪A3) A4
       have h5:=card_union_le (A1∪A2) A3
       have h6:=card_union_le A1 A2
       omega
     have b1:=eA (by omega) fZ hA
     have b2:(A2.card:D)<=(Y:D)^6:=by
       have fU:A2⊆K 1 (Y^6):=fun a ha=>
         mem_Icc.mpr ⟨(mem_Icc.mp (hA.1 (mem_filter.mp ha).1)).1,(mem_filter.mp ha).2⟩
       have hle:A2.card<=Y^6:=(card_le_card fU).trans (by simp)
       exact_mod_cast hle
     obtain⟨b3,b4⟩:=eD (R:=R) hA
     have b5:=et hn fX fY f0 fR fB hA
     have b6:=eJ (W:=W) (Z:=Z) (Y:=Y) (by omega) (by omega) (by omega) f0 hA
     have b7:=dS (Z:=Z) (R:=R) (by omega) fW fS hA
     have gl:(aR.card:D)+((∑j∈K 1 n,a3 n j*(e j-e (min j Z)):ℕ):D)<=
         (G n:D)+(R:D)^4:=by exact_mod_cast b7
     have gh:(A.card:D)<=(A1.card:D)+(A2.card:D)+(A3.card:D)+(A4.card:D)+
         (A5.card:D)+(bd.card:D)+(aR.card:D):=by exact_mod_cast fw
     have g9:err n*((n:D)/L)=
         48*(((M 2 n+1:ℕ):D)^3)*(n:D)/(Y:D)^(1/4:D)+
         ((Y:D)^6)+
         2*((R:D)*J (n:D))+
         120000*((n:D)/L)/((W:D)/2)^(1/4:D)*
           ((M 2 R+1:ℕ):D)*(Q ((M 2 n+2:ℕ):D)+1)+
         1600*(n:D)/L^2+
         ((W:D)^2)*(400*((n:D)/(L*J (Z:D)))+40*J (n:D))+
         ((R:D)^4):=by
       dsimp [err,Y,Z,W,R,L];exact div_mul_cancel₀ _ fj.ne'
     linarith
   have fF:BddAbove {a:ℕ | ∃A:l ℕ,A⊆K 1 n/\A.card=a/\
       ∀m:ℕ,(factorPairs A m).card<3}:=⟨n,fun _ ⟨A,hA,ha,_⟩=>ha▸(card_le_card hA).trans (by simp)⟩
   have fG:g 3 n∈{a:ℕ | ∃A:l ℕ,A⊆K 1 n/\A.card=a/\
       ∀m:ℕ,(factorPairs A m).card<3}:=lO fO fF
   linarith[fN (g 3 n) fG]
 refine squeeze_zero' ?_ fJ fx
 filter_upwards[Â 2]with n hn
 have gq:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
 have hle:(G n:D)<=(g 3 n:D):=by exact_mod_cast ea n
 exact div_nonneg (sub_nonneg.mpr hle) (by positivity)
end OMA.cp
theorem eU:OMA.aD.H1:=
 OMA.cp.main
end
section
namespace cH
open Filter Finset
open scoped Topology Classical
abbrev compatible (U:ℕ->l ℕ):Prop:=
 (∀j,U j⊆K 1 j)/\
   ∀i j m,((U i×ˢ U j).filter fun p=>p.1*p.2=m).card<=2
def a3 (n j:ℕ):ℕ:=
 ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j).card
noncomputable def G (n:ℕ):ℕ:=
 sSup {s:ℕ | ∃U:ℕ->l ℕ,compatible U/\
   s=∑j∈K 1 n,a3 n j*(U j).card}
def B (n:ℕ):ℕ:=
 ∑j∈K 1 n,a3 n j*(1+e j)
noncomputable def w (j:ℕ):D:=
 if j=0 then 0 else 1/((j:D)*((j:D)+1))
noncomputable def a4 (U:ℕ->l ℕ) (j:ℕ):D:=
 ((U j).card:D)-(1+(e j:D))
lemma cz {U:l ℕ}
   (hU:∀m,((U×ˢ U).filter fun p=>p.1*p.2=m).card<=2)
   {u₁ u₂ ab aR:ℕ} (hu:u₁≠u₂) (hv:ab≠aR)
   (b1:0<u₁/\0<u₂/\0<ab/\0<aR)
   (b5:u₁*ab∈U) (b6:u₁*aR∈U) (b7:u₂*ab∈U) (bd:u₂*aR∈U):False:=by
 let a:=u₁*ab
 let b:=u₂*aR
 let c:=u₁*aR
 let d:=u₂*ab
 let m:=u₁*u₂*ab*aR
 have hab:a*b=m:=by dsimp [a,b,m];ring
 have c0:c*d=m:=by dsimp [c,d,m];ring
 have f2:b*a=m:=by rw[mul_comm];exact hab
 have f4:d*c=m:=by rw[mul_comm];exact c0
 have bR:a≠c:=fun h=>hv (Ð b1.1 h)
 have f1:a≠d:=fun h=>hu (ś b1.2.2.1 h)
 have f3:b≠c:=fun h=>hu (ś b1.2.2.2 h).symm
 have fa:b≠d:=fun h=>hv (Ð b1.2.1 h).symm
 let S:=(U×ˢ U).filter fun p=>p.1*p.2=m
 have f6:(a,b)∈S:=mem_filter.mpr ⟨mem_product.mpr ⟨b5,bd⟩,hab⟩
 have f7:(b,a)∈S:=mem_filter.mpr ⟨mem_product.mpr ⟨bd,b5⟩,f2⟩
 have f8:(c,d)∈S:=mem_filter.mpr ⟨mem_product.mpr ⟨b6,b7⟩,c0⟩
 have f9:(d,c)∈S:=mem_filter.mpr ⟨mem_product.mpr ⟨b7,b6⟩,f4⟩
 have b4:=hU m
 by_cases h1:a=b
 · have h2:c≠d:=by
     intro b3
     have f5:u₁*u₁*(ab*aR)=u₂*u₂*(ab*aR):=by
       dsimp [a,b,c,d]at h1 b3
       calc u₁*u₁*(ab*aR)=(u₁*ab)*(u₁*aR):=by ring
         _=(u₂*aR)*(u₂*ab):=by rw[h1,b3]
         _=u₂*u₂*(ab*aR):=by ring
     have fb:u₁*u₁=u₂*u₂:=
       ś (jz b1.2.2.1 b1.2.2.2) f5
     have:u₁=u₂:=by nlinarith
     exact hu this
   have b2:({(a,b),(c,d),(d,c)}:l (ℕ×ℕ))⊆S:=by
     intro x hx
     simp only[mem_insert,mem_singleton]at hx
     rcases hx with rfl | rfl | rfl<;>assumption
   have h3:({(a,b),(c,d),(d,c)}:l (ℕ×ℕ)).card=3:=by
     rw[ô,ô,card_singleton]
     · simp[h2]
     · simp[bR,f1]
   have f0:3<=S.card:=h3▸card_le_card b2
   have eR:S.card<=2:=b4
   omega
 · have b2:({(a,b),(b,a),(c,d)}:l (ℕ×ℕ))⊆S:=by
     intro x hx
     simp only[mem_insert,mem_singleton]at hx
     rcases hx with rfl | rfl | rfl<;>assumption
   have h3:({(a,b),(b,a),(c,d)}:l (ℕ×ℕ)).card=3:=by
     rw[ô,ô,card_singleton]
     · simp[f3]
     · simp[h1,bR]
   have f0:3<=S.card:=h3▸card_le_card b2
   have eR:S.card<=2:=b4
   omega
lemma bm {A B:l ℕ} {E:l (ℕ×ℕ)} (hE:E⊆A×ˢ B)
   (fa:∀u₁ u₂ b2 b3,u₁≠u₂->b2≠b3->
     (u₁,b2)∈E->(u₁,b3)∈E->(u₂,b2)∈E->(u₂,b3)∈E->False):
   ∑u∈A,(E.filter fun p=>p.1=u).card*((E.filter fun p=>p.1=u).card-1)<=
     B.card*(B.card-1):=by
 let N (u:ℕ):l ℕ:=(E.filter fun p=>p.1=u).image mj
 have f5:∀u,(N u).card=(E.filter fun p=>p.1=u).card:=fun u=>by
   apply ě
   intro p hp q hq hpq
   simp only[Ķ,mem_filter]at hp hq
   exact ġ (hp.2.trans hq.2.symm) hpq
 have bd:∀u,N u⊆B:=fun u v hv=>by
   rcases mem_image.mp hv with⟨p,hp,rfl⟩
   exact(mem_product.mp (hE (mem_filter.mp hp).1)).2
 let P (u:ℕ):l (ℕ×ℕ):=(N u×ˢ N u).filter fun q=>q.1≠q.2
 have f6:∀u,(P u).card=(N u).card*((N u).card-1):=fun u=>by
   have f9:P u=(N u).offDiag:=by
     ext ⟨a,b⟩
     simp[P,mem_offDiag,and_assoc]
   rw[f9,œ,ix]
 have f7:ï (A:Set ℕ) P:=by
   intro u₁ _ u₂ _ fb
   change Disjoint (P u₁) (P u₂)
   rw[Ê]
   intro q ab b1
   simp only[P,mem_filter,mem_product,N,mem_image]at ab b1
   rcases ab.1.1 with⟨⟨a₁,fc⟩,⟨b4,bR⟩,f1⟩
   rcases ab.1.2 with⟨⟨a₂,b₂⟩,⟨b5,c0⟩,f2⟩
   rcases b1.1.1 with⟨⟨a₃,fe⟩,⟨b6,eR⟩,f3⟩
   rcases b1.1.2 with⟨⟨a₄,b₄⟩,⟨b7,f0⟩,f4⟩
   dsimp at bR c0 eR f0 f1 f2 f3 f4
   rw[bR,f1]at b4;rw[c0,f2]at b5;rw[eR,f3]at b6;rw[f0,f4]at b7
   exact fa u₁ u₂ q.1 q.2 fb ab.2 b4 b5 b6 b7
 have f8:A.biUnion P⊆B.offDiag:=by
   intro q hq
   rcases mem_biUnion.mp hq with⟨u,_,aR⟩
   simp only[P,mem_filter,mem_product]at aR
   exact mem_offDiag.mpr ⟨bd u aR.1.1,bd u aR.1.2,aR.2⟩
 calc∑u∈A,(E.filter fun p=>p.1=u).card*((E.filter fun p=>p.1=u).card-1)
     =∑u∈A,(P u).card:=Ã rfl fun u _=>by rw[f6,f5]
   _=(A.biUnion P).card:=(ã f7).symm
   _<=B.offDiag.card:=card_le_card f8
   _=B.card*(B.card-1):=by rw[œ,ix]
lemma bk {A B:l ℕ} {E:l (ℕ×ℕ)} (hE:E⊆A×ˢ B)
   (f2:∀u₁ u₂ b1 b2,u₁≠u₂->b1≠b2->
     (u₁,b1)∈E->(u₁,b2)∈E->(u₂,b1)∈E->(u₂,b2)∈E->False):
   (E.card:D)<=(A.card:D)+(B.card:D)*J (A.card:D):=by
 have b4:∑u∈A,(E.filter fun p=>p.1=u).card=E.card:=by
   rw[←ã]
   · congr 1;ext p;simp only[mem_biUnion,mem_filter]
     exact⟨fun⟨_,_,hp,_⟩=>hp,fun hp=>⟨p.1,(mem_product.mp (hE hp)).1,hp,rfl⟩⟩
   · intro u₁ _ u₂ _ f4
     change Disjoint _ _
     rw[Ê]
     intro p hp₁ hp₂
     exact f4 ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2)
 have c0:=bm hE f2
 have b7:∑u∈A,((E.filter fun p=>p.1=u).card)^2<=
     E.card+B.card*(B.card-1):=by
   have bd:∑u∈A,((E.filter fun p=>p.1=u).card)^2=
       ∑u∈A,((E.filter fun p=>p.1=u).card+
         (E.filter fun p=>p.1=u).card*((E.filter fun p=>p.1=u).card-1)):=by
     refine Ã rfl fun u _=> ?_
     cases(E.filter fun p=>p.1=u).card with
     | zero=>simp
     | succ k=>simp;ring
   rw[bd,à,b4]
   exact ik c0 _
 have f3:((E.card:D))^2<=(A.card:D)*((E.card:D)+(B.card:D)^2):=by
   have h1:(E.card:D)^2<=
       (A.card:D)*∑u∈A,((E.filter fun p=>p.1=u).card:D)^2:=by
     rw[←b4,ig]
     exact sq_sum_le_card_mul_sum_sq
   have h2:∑u∈A,((E.filter fun p=>p.1=u).card:D)^2<=
       (E.card:D)+(B.card:D)^2:=by
     have hcast:(∑u∈A,((E.filter fun p=>p.1=u).card)^2:D)<=
         (E.card:D)+(B.card:D)*((B.card-1:ℕ):D):=by
       exact_mod_cast b7
     have hb:((B.card-1:ℕ):D)<=(B.card:D):=by exact_mod_cast Ł B.card 1
     have f8:(B.card:D)*((B.card-1:ℕ):D)<=(B.card:D)^2:=by
       rw[sq];exact i hb (Ï _)
     linarith
   exact h1.trans (i h2 (Ï _))
 set eR:D:=(E.card:D)
 set aR:D:=(A.card:D)
 set bR:D:=(B.card:D)
 have b3:0<=aR:=Ï _
 have f1:0<=bR:=Ï _
 by_contra ab
 push Not at ab
 have f0:J aR*J aR=aR:=õ b3
 have b6:bR*J aR<eR-aR:=by linarith
 have b5:0<eR:=lt_of_le_of_lt (by positivity) ab
 have f5:(aR+bR*J aR)*(bR*J aR)<=eR*(eR-aR):=
   mul_le_mul ab.le b6.le (by positivity) b5.le
 by_cases ha:aR=0
 · simp[ha]at f3 ab
   linarith
 · have f7:0<aR:=lt_of_le_of_ne b3 (Ne.symm ha)
   have f6:(aR+bR*J aR)*(bR*J aR)<eR*(eR-aR):=by
     have h1:(aR+bR*J aR)*(bR*J aR)<=eR*(bR*J aR):=
       À ab.le (by positivity)
     have h2:eR*(bR*J aR)<eR*(eR-aR):=
       mul_lt_mul_of_pos_left b6 b5
     linarith
   nlinarith[mul_nonneg b3 f1,ê aR,f0]
lemma dO {N a:ℕ} (hN:1<=N) (fe:1<=a) (b6:a<=N)
   (f4:∀p,p.Prime->p∣a->p<=i4 ((N:D)^(2/3:D))):
   ∃u v:ℕ,1<=u/\1<=v/\u<=i4 ((N:D)^(2/3:D))/\
     v<=V N/\u*v=a:=by
 set M1:ℕ:=i4 ((N:D)^(1/3:D))
 set M2:ℕ:=i4 ((N:D)^(2/3:D))
 have fc:(0:D)<=(N:D):=Ï N
 have f3:1<=M2:=by
   have h1:((1:ℕ):D)<=(N:D)^(2/3:D):=by
     simpa using jM (by exact_mod_cast hN:(1:D)<=N) (by norm_num:(0:D)<=2/3)
   exact ŧ h1
 have b2:∀x y:ℕ,1<=x->1<=y->x<=M2->y<=M2->x*y=a->
     ∃u v:ℕ,1<=u/\1<=v/\u<=M2/\v<=V N/\u*v=a:=by
   intro x y hx hy fi fj b1
   by_cases hle:y<=x
   · refine⟨x,y,hx,hy,fi, ?_,b1⟩
     rw[lV]
     calc y*y<=x*y:=Ć y hle
       _=a:=b1
       _<=N:=b6
   · refine⟨y,x,hy,hx,fj, ?_,by rw[mul_comm];exact b1⟩
     rw[lV]
     calc x*x<=y*x:=Ć x (by omega)
       _=a:=by rw[mul_comm];exact b1
       _<=N:=b6
 by_cases f9:a<=M2
 · exact b2 a 1 fe le_rfl f9 f3 (mul_one a)
 · have f2:M1*M1<=M2:=by
     have h1:(M1:D)<=(N:D)^(1/3:D):=ĳ (by positivity)
     have h2:((M1*M1:ℕ):D)<=(N:D)^(2/3:D):=by
       push_cast
       calc(M1:D)*(M1:D)<=(N:D)^(1/3:D)*(N:D)^(1/3:D):=
             mul_le_mul h1 h1 (Ï _) (by positivity)
         _=(N:D)^(2/3:D):=by
             rw[←f (by exact_mod_cast(show 0<N by omega))];norm_num
     exact ŧ h2
   have c0:∀d:ℕ,M1<d->d∣a->a/d<=M2:=by
     intro d hd ab
     have f8:(N:D)^(1/3:D)<(d:D):=(ŋ _).trans_le (by exact_mod_cast hd)
     have fm:(0:D)<(d:D):=lt_trans (by positivity) f8
     have hq:((a/d:ℕ):D)<=(N:D)^(2/3:D):=by
       have hmul:((a/d:ℕ):D)*(d:D)<=(N:D):=by
         have:(a/d)*d=a:=ù ab
         exact_mod_cast this.le.trans b6
       have fo:(N:D)=(N:D)^(2/3:D)*(N:D)^(1/3:D):=by
         rw[←f (by exact_mod_cast(show 0<N by omega))];norm_num
       nlinarith[r fc (2/3:D)]
     exact ŧ hq
   by_cases b4:∃p,p.Prime/\M1<p/\p∣a
   · rcases b4 with⟨p,hp,b5,aR⟩
     have b3:1<=a/p:=į (ý (by omega) aR) hp.pos
     exact b2 p (a/p) hp.one_lt.le b3 (f4 p hp aR) (c0 p b5 aR)
       (Ì aR)
   · push Not at b4
     have fk:M1<=M2:=kh
       (Ú (by exact_mod_cast hN) (by norm_num))
     have hex:∃d,d∣a/\M1<d/\d<=M1*M1:=by
       suffices∀m,m∣a->M1< m->∃d,d∣m/\M1<d/\d<=M1*M1 by
         obtain⟨d,ff,h1,h2⟩:=this a dvd_rfl (by omega)
         exact⟨d,ff,h1,h2⟩
       intro m
       induction m using jN with
       | h m ih=>
         intro f1 fb
         by_cases hle:m<=M1*M1
         · exact⟨m,dvd_rfl,fb,hle⟩
         · have f7:1< m:=by
             have fl:1<=M1:=by
               have h1:((1:ℕ):D)<=(N:D)^(1/3:D):=by
                 simpa using jM (by exact_mod_cast hN:(1:D)<=N) (by norm_num:(0:D)<=1/3)
               exact ŧ h1
             omega
           obtain⟨p,hp,bR⟩:=Nat.exists_prime_and_dvd f7.ne'
           have b5:p<=M1:=le_of_not_gt fun fh=>b4 p hp fh (bR.trans f1)
           set m':=m/p
           have f6:m'< m:=ll (by omega) hp.one_lt
           have eR:m'∣m:=Nat.div_dvd_of_dvd bR
           have f5:M1< m':=by
             by_contra f0
             push Not at f0
             have:m=m'*p:=(ù bR).symm
             have:m<=M1*M1:=by rw[this];exact ä f0 b5
             exact hle this
           obtain⟨d,fa,b7,bd⟩:=ih m' f6 (eR.trans f1) f5
           exact⟨d,fa.trans eR,b7,bd⟩
     obtain⟨d,ab,b7,bd⟩:=hex
     have b3:1<=a/d:=į (ý (by omega) ab) (by omega)
     exact b2 d (a/d) (by omega) b3 (bd.trans f2) (c0 d b7 ab)
       (Ì ab)
lemma bK {N:ℕ} (hN:1<=N) {U:l ℕ} (eR:U⊆K 1 N)
   (f3:∀m,((U×ˢ U).filter fun p=>p.1*p.2=m).card<=2):
   (U.card:D)-(1+(e N:D))<=3*(N:D)^(5/6:D):=by
 set M1:ℕ:=i4 ((N:D)^(1/3:D))
 set M2:ℕ:=i4 ((N:D)^(2/3:D))
 set M3:ℕ:=V N
 have f6:(0:D)<=(N:D):=Ï N
 have fB:(1:D)<=(N:D):=by exact_mod_cast hN
 let b4:=U.filter fun a=>∃p,p.Prime/\M2<p/\p∣a
 let b7:=U.filter fun a=>¬∃p,p.Prime/\M2<p/\p∣a
 have fh:U.card=b4.card+b7.card:=(ŕ _).symm
 let b3:=(K 1 N).filter fun p=>p.Prime/\M2<p
 let B1:=K 1 M1
 let ab:=(b3×ˢ B1).filter fun q=>q.1*q.2∈b4
 have fe:b4.card<=ab.card:=by
   have fu:∀a∈b4,∃q∈ab,q.1*q.2=a:=by
     intro a ha
     obtain⟨c0,p,hp,f5,b6⟩:=mem_filter.mp ha
     have fQ:1<=a:=(mem_Icc.mp (eR c0)).1
     have f4:a<=N:=(mem_Icc.mp (eR c0)).2
     have fo:p<=N:=(ý (by omega) b6).trans f4
     set b:=a/p
     have fk:1<=b:=į (ý (by omega) b6) hp.pos
     have fS:(N:D)^(2/3:D)<(p:D):=
       (ŋ _).trans_le (by exact_mod_cast f5)
     have fm:b<=M1:=by
       have hmul:(b:D)*(p:D)<=(N:D):=by
         have:b*p=a:=ù b6
         exact_mod_cast this.le.trans f4
       have fR:(N:D)=(N:D)^(1/3:D)*(N:D)^(2/3:D):=by
         rw[←f (by positivity:(0:D)<N)];norm_num
       have fC:(b:D)<=(N:D)^(1/3:D):=by
         nlinarith[r f6 (1/3:D),ĭ (by positivity:(0:D)<N) (2/3:D)]
       exact ŧ fC
     refine⟨(p,b),mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le,fo⟩,hp,f5⟩,
       mem_Icc.mpr ⟨fk,fm⟩⟩,by rw[Ì b6];exact ha⟩,Ì b6⟩
   have f0:b4⊆ab.image (fun q=>q.1*q.2):=fun a ha=>by
     obtain⟨q,hq,fH⟩:=fu a ha
     exact mem_image.mpr ⟨q,hq,fH⟩
   exact(card_le_card f0).trans lM
 have fb:∀u₁ u₂ aR b1,u₁≠u₂->aR≠b1->
     (u₁,aR)∈ab->(u₁,b1)∈ab->(u₂,aR)∈ab->(u₂,b1)∈ab->False:=by
   intro u₁ u₂ aR b1 hu hv b5 bd bR f1
   have hm:=fun{x y} (h:(x,y)∈ab)=>(mem_filter.mp h)
   have fF:0<u₁:=(mem_Icc.mp (mem_filter.mp (mem_product.mp (hm b5).1).1).1).1
   have fG:0<u₂:=(mem_Icc.mp (mem_filter.mp (mem_product.mp (hm bR).1).1).1).1
   have f2:0<aR:=(mem_Icc.mp (mem_product.mp (hm b5).1).2).1
   have fJ:0<b1:=(mem_Icc.mp (mem_product.mp (hm bd).1).2).1
   exact cz f3 hu hv ⟨fF,fG,f2,fJ⟩
     (mem_filter.mp (hm b5).2).1 (mem_filter.mp (hm bd).2).1
     (mem_filter.mp (hm bR).2).1 (mem_filter.mp (hm f1).2).1
 have fa:=bm (jK _ _) fb
 have fK:(ab.card:D)<=(e N:D)+(N:D)^(2/3:D)/2:=by
   have fi:∑p∈b3,(ab.filter fun q=>q.1=p).card=ab.card:=by
     rw[←ã]
     · congr 1;ext q;simp only[mem_biUnion,mem_filter]
       exact⟨fun⟨_,_,hq,_⟩=>hq,fun hq=>⟨q.1,(mem_product.mp (mem_filter.mp hq).1).1,hq,rfl⟩⟩
     · intro u₁ _ u₂ _ fE
       change Disjoint _ _
       rw[Ê]
       intro q fp fq
       exact fE ((mem_filter.mp fp).2.symm.trans (mem_filter.mp fq).2)
   have h2:2*ab.card<=2*b3.card+B1.card*(B1.card-1):=by
     have ft:∀p∈b3,2*(ab.filter fun q=>q.1=p).card<=
         2+(ab.filter fun q=>q.1=p).card*((ab.filter fun q=>q.1=p).card-1):=by
       intro p _
       set d:=(ab.filter fun q=>q.1=p).card
       cases d with
       | zero=>simp
       | succ k=>cases k with
         | zero=>simp
         | succ m=>
           change 2*(m+2)<=2+(m+2)*(m+1)
           nlinarith
     have hsum:=Ë ft
     rw[←ā,fi,à,đ,smul_eq_mul,mul_comm b3.card 2]at hsum
     exact hsum.trans (ik fa _)
   have fl:b3.card<=e N:=by
     rw[e,iz,ŀ]
     refine card_le_card fun p hp=> ?_
     have f7:=mem_filter.mp hp
     exact mem_filter.mpr ⟨mem_range.mpr (Ė (mem_Icc.mp f7.1).2),f7.2.1⟩
   have fy:B1.card=M1:=by simp[B1]
   have fP:((B1.card*(B1.card-1):ℕ):D)<=(N:D)^(2/3:D):=by
     rw[fy]
     have hle:M1*(M1-1)<=M1*M1:=û M1 (Ł M1 1)
     have h1:(M1:D)<=(N:D)^(1/3:D):=ĳ (by positivity)
     calc((M1*(M1-1):ℕ):D)<=((M1*M1:ℕ):D):=by exact_mod_cast hle
       _=(M1:D)*(M1:D):=by push_cast;rfl
       _<=(N:D)^(1/3:D)*(N:D)^(1/3:D):=
           mul_le_mul h1 h1 (Ï _) (by positivity)
       _=(N:D)^(2/3:D):=by
           rw[←f (by positivity:(0:D)<N)];norm_num
   have fX:2*(ab.card:D)<=2*(b3.card:D)+((B1.card*(B1.card-1):ℕ):D):=by
     exact_mod_cast h2
   have fY:(b3.card:D)<=(e N:D):=by exact_mod_cast fl
   linarith
 let A2:=K 1 M2
 let B3:=K 1 M3
 let b2:=(A2×ˢ B3).filter fun q=>q.1*q.2∈b7
 have ff:b7.card<=b2.card:=by
   have f0:b7⊆b2.image (fun q=>q.1*q.2):=fun a ha=>by
     obtain⟨c0,f8⟩:=mem_filter.mp ha
     push Not at f8
     obtain⟨u,v,fI,f2,fv,fw,f9⟩:=
       dO hN (mem_Icc.mp (eR c0)).1 (mem_Icc.mp (eR c0)).2
         (fun p hp b6=>le_of_not_gt fun fD=>f8 p hp fD b6)
     exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨fI,fv⟩,
       mem_Icc.mpr ⟨f2,fw⟩⟩,by rw[f9];exact ha⟩,f9⟩
   exact(card_le_card f0).trans lM
 have fc:∀u₁ u₂ aR b1,u₁≠u₂->aR≠b1->
     (u₁,aR)∈b2->(u₁,b1)∈b2->(u₂,aR)∈b2->(u₂,b1)∈b2->False:=by
   intro u₁ u₂ aR b1 hu hv b5 bd bR f1
   have hm:=fun{x y} (h:(x,y)∈b2)=>(mem_filter.mp h)
   exact cz f3 hu hv
     ⟨(mem_Icc.mp (mem_product.mp (hm b5).1).1).1,
      (mem_Icc.mp (mem_product.mp (hm bR).1).1).1,
      (mem_Icc.mp (mem_product.mp (hm b5).1).2).1,
      (mem_Icc.mp (mem_product.mp (hm bd).1).2).1⟩
     (mem_filter.mp (hm b5).2).1 (mem_filter.mp (hm bd).2).1
     (mem_filter.mp (hm bR).2).1 (mem_filter.mp (hm f1).2).1
 have fL:(b2.card:D)<=(N:D)^(2/3:D)+(N:D)^(5/6:D):=by
   have fW:=bk (jK _ _) fc
   have fx:(A2.card:D)<=(N:D)^(2/3:D):=by
     simp only[A2,Ŧ,ł]
     exact ĳ (by positivity)
   have fA:(B3.card:D)<=(N:D)^(1/2:D):=by
     simp only[B3,Ŧ,ł]
     rw[←s]
     exact Ĥ (by rw[sq];exact_mod_cast Ę N)
   have fj:J (A2.card:D)<=(N:D)^(1/3:D):=by
     calc J (A2.card:D)<=J ((N:D)^(2/3:D)):=Ħ fx
       _=((N:D)^(2/3:D))^(1/2:D):=s _
       _=(N:D)^(1/3:D):=by rw[←Ā f6];norm_num
   have fT:(B3.card:D)*J (A2.card:D)<=(N:D)^(5/6:D):=by
     calc(B3.card:D)*J (A2.card:D)
         <=(N:D)^(1/2:D)*(N:D)^(1/3:D):=
           mul_le_mul fA fj (ê _) (by positivity)
       _=(N:D)^(5/6:D):=by
           rw[←f (by positivity:(0:D)<N)];norm_num
   linarith
 have fM:(N:D)^(2/3:D)<=(N:D)^(5/6:D):=
   Ú fB (by norm_num)
 have fN:(b4.card:D)<=(ab.card:D):=by exact_mod_cast fe
 have fO:(b7.card:D)<=(b2.card:D):=by exact_mod_cast ff
 have fU:(U.card:D)=(b4.card:D)+(b7.card:D):=by exact_mod_cast fh
 linarith
lemma ax (m:ℕ):
   e m=((K 1 m).filter o).card:=by
 rw[e,iz,ŀ]
 congr 1;ext p;simp only[mem_filter,mem_range,mem_Icc]
 exact⟨fun⟨h1,hp⟩=>⟨⟨hp.one_lt.le,by omega⟩,hp⟩,fun⟨⟨_,h2⟩,hp⟩=>⟨by omega,hp⟩⟩
lemma dK {n j:ℕ} (hj:n<=j*j):a3 n j=0:=by
 rw[a3,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
 intro q hq ⟨_,b3,hdiv⟩
 have b2:=(mem_Icc.mp hq).2
 have aR:=(mem_Icc.mp hq).1
 by_cases ab:j=0
 · subst ab;simp at hj;omega
 · have b1:q*j<=n:=by rw[←hdiv];exact ŉ n q
   have:j<q:=by nlinarith
   have:j*j<q*j:=Nat.mul_lt_mul_of_pos_right this (by omega)
   omega
lemma eI {n j:ℕ} (hj:1<=j) (hn:(j+1)^2<n):
   a3 n j=e (n/j)-e (n/(j+1)):=by
 apply ť
 rw[ax,ax,a3]
 have b2:Disjoint ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j)
     ((K 1 (n/(j+1))).filter o):=by
   rw[Ê]
   intro q b1 b4
   simp only[mem_filter,mem_Icc]at b1 b4
   have:n<q*(j+1):=by
     have:=kC b1.2.1.pos (a:=n)
     rw[b1.2.2.2]at this
     linarith
   have:n/(j+1)<q:=(iV (by omega)).mpr (by linarith)
   omega
 rw[←ó b2]
 apply congrArg Ť
 ext q
 simp only[mem_union,mem_filter,mem_Icc]
 constructor
 · rintro(⟨⟨ab,_⟩,hp,_,hdiv⟩ |⟨⟨ab,b5⟩,hp⟩)
   · have aR:q<=n/j:=(z hj).mpr (by rw[←hdiv];exact ŉ n q)
     exact⟨⟨ab,aR⟩,hp⟩
   · exact⟨⟨ab,b5.trans (kq (lW j) hj)⟩,hp⟩
 · rintro⟨⟨ab,aR⟩,hp⟩
   by_cases hle:q<=n/(j+1)
   · exact i3 ⟨⟨ab,hle⟩,hp⟩
   · left
     have b3:n/(j+1)<q:=by omega
     have b7:q<=n:=aR.trans (Ĳ n j)
     have c0:j*q<=n:=(z hj).mp aR|>fun h=>by linarith
     have bR:n<(j+1)*q:=by
       have:=(iV (by omega:0<j+1)).mp b3
       linarith
     have hdiv:n/q=j:=by
       apply le_antisymm
       · exact kN ((iV hp.pos).mpr (by linarith))
       · exact(z hp.pos).mpr (by linarith)
     have bd:n<q*q:=by
       have h1:j+1<=q:=by
         by_contra b6;push Not at b6
         have:(j+1)*q<=(j+1)^2:=by nlinarith
         omega
       nlinarith
     exact⟨⟨ab,b7⟩,hp,bd,hdiv⟩
lemma eF {n J:ℕ} (hJ:1<=J) (hn:(J+1)^2<n):
   ∑j∈y J n,a3 n j=
     e (n/(J+1))-e (V n):=by
 apply ť
 rw[ax,ax]
 have b4:V n<=n/(J+1):=by
   rw[z (by omega:0<J+1)]
   have h1:V n*V n<=n:=Ę n
   have h2:J+1<=V n:=Nat.le_sqrt.mpr (by nlinarith)
   nlinarith
 simp only[a3]
 have bd:ï (y J n:Set ℕ)
     (fun j=>(K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j):=by
   intro bR _ c0 _ b7
   change Disjoint _ _
   rw[Ê]
   intro q h1 h2
   exact b7 ((mem_filter.mp h1).2.2.2.symm.trans (mem_filter.mp h2).2.2.2)
 rw[←ã bd]
 have b5:Disjoint ((y J n).biUnion fun j=>
     (K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j)
     ((K 1 (V n)).filter o):=by
   rw[Ê]
   intro q b1 b2
   simp only[mem_biUnion,mem_Ioc,mem_filter,mem_Icc]at b1 b2
   rcases b1 with⟨_,_,_,_,b3,_⟩
   have:q*q<=n:=Nat.le_sqrt.mp b2.1.2
   omega
 rw[←ó b5]
 apply congrArg Ť
 ext q
 simp only[mem_union,mem_biUnion,mem_Ioc,mem_filter,mem_Icc]
 constructor
 · rintro(⟨j,⟨eR,_⟩,⟨ab,_⟩,hp,_,hdiv⟩ |⟨⟨ab,b6⟩,hp⟩)
   · have aR:q<=n/(J+1):=
       (z (by omega)).mpr (by
         have:q*j<=n:=by rw[←hdiv];exact ŉ n q
         have:J+1<=j:=by omega
         nlinarith)
     exact⟨⟨ab,aR⟩,hp⟩
   · exact⟨⟨ab,b6.trans b4⟩,hp⟩
 · rintro⟨⟨ab,aR⟩,hp⟩
   by_cases hle:q<=V n
   · exact i3 ⟨⟨ab,hle⟩,hp⟩
   · left
     have b3:n<q*q:=by
       by_contra h;push Not at h
       exact hle (Nat.le_sqrt.mpr h)
     refine⟨n/q,⟨?_,Ĳ n q⟩,⟨ab,aR.trans (Ĳ n (J+1))⟩,
       hp,b3,rfl⟩
     have:(J+1)*q<=n:=by
       have:=(z (by omega:0<J+1)).mp aR
       linarith
     have:J+1<=n/q:=(z hp.pos).mpr (by linarith)
     omega
lemma bL
   (f2:X (fun n:ℕ=>(e n:D)/((n:D)/Q (n:D))) H (𝓝 1))
   {k:ℕ} (hk:1<=k):
   X (fun n:ℕ=>(e (n/k):D)/((n:D)/Q (n:D)))
     H (𝓝 (1/(k:D))):=by
 have aR:(0:D)<(k:D):=by exact_mod_cast hk
 have bd:X (fun n:ℕ=>n/k) H H:=
   tendsto_atTop_atTop.mpr fun b=>⟨b*k,fun n hn=>(z hk).mpr hn⟩
 have h1:=f2.comp bd
 have f0:X (fun n:ℕ=>
     (((n/k:ℕ):D)/Q ((n/k:ℕ):D))/((n:D)/Q (n:D)))
     H (𝓝 (1/(k:D))):=by
   have hA:X (fun n:ℕ=>((n/k:ℕ):D)/(n:D)) H (𝓝 (1/(k:D))):=by
     refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
       (g:=fun n:ℕ=>((n:D)/(k:D)-1)/(n:D))
       (h:=fun _=>1/(k:D)) ?_ tendsto_const_nhds ?_ ?_
     · have b7:X (fun n:ℕ=>(1:D)/(k:D)-1/(n:D)) H (𝓝 (1/(k:D)-0)):=
         tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat)
       rw[sub_zero]at b7
       refine b7.congr' ?_
       filter_upwards[Â 1]with n hn
       have f5:(n:D)≠0:=by positivity
       field_simp[f5,aR.ne']
     · filter_upwards[Â 1]with n hn
       have ab:(0:D)<(n:D):=by positivity
       refine Á ?_ ab.le
       have f4:n<(n/k)*k+k:=by
         have:=kC hk (a:=n);linarith
       have f6:(n:D)<((n/k:ℕ):D)*(k:D)+(k:D):=by exact_mod_cast f4
       rw[sub_le_iff_le_add,div_le_iff₀ aR];linarith
     · filter_upwards[Â 1]with n hn
       have ab:(0:D)<(n:D):=by positivity
       rw[div_le_div_iff₀ ab aR,one_mul]
       exact_mod_cast il n k
   have hB:X (fun n:ℕ=>Q (n:D)/Q ((n/k:ℕ):D)) H (𝓝 1):=by
     have c0:X (fun n:ℕ=>Q ((n/k:ℕ):D)/Q (n:D)) H (𝓝 1):=by
       have bR:X (fun n:ℕ=>Q (((n/k:ℕ):D)/(n:D))/Q (n:D))
           H (𝓝 0):=by
         have f1:X (fun n:ℕ=>Q (((n/k:ℕ):D)/(n:D)))
             H (𝓝 (Q (1/(k:D)))):=
           (iW (by positivity)).tendsto.comp hA
         have eR:X (fun n:ℕ=>Q (n:D)) H H:=
           Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
         simpa using f1.div_atTop eR
       have b6:=tendsto_const_nhds (x:=(1:D)).add bR
       rw[add_zero]at b6
       refine b6.congr' ?_
       filter_upwards[Â (2*k)]with n hn
       have ab:(0:D)<(n:D):=by exact_mod_cast(show 0<n by omega)
       have b2:(0:D)<((n/k:ℕ):D):=by
         exact_mod_cast į (by omega) hk
       have b3:Q (n:D)≠0:=
         (v (by exact_mod_cast(show 1<n by omega))).ne'
       rw[Ď b2.ne' ab.ne']
       field_simp[b3]
       ring
     have:=c0.inv₀ one_ne_zero
     simpa using this
   have hmul:=hA.mul hB
   rw[mul_one]at hmul
   refine hmul.congr' ?_
   filter_upwards[Â (2*k)]with n hn
   have ab:(0:D)<(n:D):=by exact_mod_cast(show 0<n by omega)
   have b3:Q (n:D)≠0:=
     (v (by exact_mod_cast(show 1<n by omega))).ne'
   have b1:1<n/k:=by
     have:2<=n/k:=(z hk).mpr (by omega)
     omega
   have b4:Q ((n/k:ℕ):D)≠0:=
     (v (by exact_mod_cast b1)).ne'
   field_simp[ab.ne',b3,b4]
 have b5:=h1.mul f0
 rw[one_mul]at b5
 refine b5.congr' ?_
 filter_upwards[Â (2*k)]with n hn
 have b1:1<n/k:=by
   have:2<=n/k:=(z hk).mpr (by omega)
   omega
 have b2:(0:D)<((n/k:ℕ):D):=by positivity
 have b4:Q ((n/k:ℕ):D)≠0:=
   (v (by exact_mod_cast b1)).ne'
 have f3:(((n/k:ℕ):D)/Q ((n/k:ℕ):D))≠0:=
   div_ne_zero b2.ne' b4
 dsimp [i8]
 field_simp[f3]
lemma cJ
   (ab:X (fun n:ℕ=>(e n:D)/((n:D)/Q (n:D))) H (𝓝 1))
   {j:ℕ} (hj:1<=j):
   X (fun n:ℕ=>(a3 n j:D)/((n:D)/Q (n:D))) H (𝓝 (w j)):=by
 have h1:=bL ab hj
 have h2:=bL ab (show 1<=j+1 by omega)
 have aR:=h1.sub h2
 have hw:1/(j:D)-1/((j+1:ℕ):D)=w j:=by
   have b1:(j:D)≠0:=by positivity
   have b2:(j:D)+1≠0:=by positivity
   simp only[w,show j≠0 by omega,↓reduceIte,jq,Ŷ]
   field_simp[b1,b2]
   ring
 rw[hw]at aR
 refine aR.congr' ?_
 filter_upwards[Â ((j+1)^2+1)]with n hn
 rw[eI hj (by omega)]
 have hle:e (n/(j+1))<=e (n/j):=
   Ē (kq (lW j) hj)
 rw[iN hle,sub_div]
lemma dP
   (_hPNT:X (fun n:ℕ=>(e n:D)/((n:D)/Q (n:D))) H (𝓝 1)):
   X (fun n:ℕ=>(e (V n):D)/((n:D)/Q (n:D)))
     H (𝓝 0):=by
 have aR:X (fun n:ℕ=>Q (n:D)/J (n:D)) H (𝓝 0):=by
   have h:=Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
   have b1:=(isLittleO_log_rpow_atTop (by norm_num:(0:D)<1/2)).tendsto_div_nhds_zero
   have hcomp:=b1.comp tendsto_natCast_atTop_atTop
   refine hcomp.congr' ?_
   filter_upwards[Â 1]with n _
   simp[s]
 refine squeeze_zero' ?_ ?_ aR
 · filter_upwards[Â 2]with n hn
   have b4:0<=Q (n:D):=î (by exact_mod_cast(show 1<=n by omega))
   positivity
 · filter_upwards[Â 2]with n hn
   have ab:(0:D)<(n:D):=by positivity
   have b3:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
   have b5:(e (V n):D)<=J (n:D):=by
     calc(e (V n):D)<=(V n:D):=by
           exact_mod_cast(by
             rw[ax]
             exact(Ř _ _).trans (by simp))
       _<=J (n:D):=Ĥ (by rw[sq];exact_mod_cast Ę n)
   rw[div_div_eq_mul_div,div_le_div_iff₀ ab (Real.sqrt_pos.mpr ab)]
   have b2:J (n:D)*J (n:D)=(n:D):=õ ab.le
   calc(e (V n):D)*Q (n:D)*J (n:D)
       <=J (n:D)*Q (n:D)*J (n:D):=by
         gcongr
     _=Q (n:D)*(J (n:D)*J (n:D)):=by ring
     _=Q (n:D)*(n:D):=by rw[b2]
lemma es
   (ab:X (fun n:ℕ=>(e n:D)/((n:D)/Q (n:D))) H (𝓝 1))
   {J:ℕ} (hJ:1<=J):
   X (fun n:ℕ=>((∑j∈y J n,a3 n j:ℕ):D)/((n:D)/Q (n:D)))
     H (𝓝 (1/((J:D)+1))):=by
 have h1:=bL ab (show 1<=J+1 by omega)
 have h2:=dP ab
 have aR:=h1.sub h2
 rw[sub_zero,jq,Ŷ]at aR
 refine aR.congr' ?_
 filter_upwards[Â ((J+1)^2+1)]with n hn
 rw[eF hJ (by omega)]
 have hle:e (V n)<=e (n/(J+1)):=by
   apply Ē
   rw[z (by omega:0<J+1)]
   have h1:V n*V n<=n:=Ę n
   have h2:J+1<=V n:=Nat.le_sqrt.mpr (by nlinarith)
   nlinarith
 rw[iN hle,sub_div]
lemma eo
   (b4:X (fun n:ℕ=>(e n:D)/((n:D)/Q (n:D))) H (𝓝 1)):
   ∃C:D,0<C/\∀m:ℕ,2<= m->(e m:D)<=C*((m:D)/Q (m:D)):=by
 have b1:=(tendsto_order.mp b4).2 2 (by norm_num)
 rw[js]at b1
 obtain⟨M,hM⟩:=b1
 let S:=(K 2 M).image fun m=>(e m:D)/((m:D)/Q (m:D))
 let C:=max 2 (if h:S.Nonempty then S.max' h else 2)
 refine⟨C,by positivity,fun m hm=> ?_⟩
 have b3:(0:D)<(m:D):=by positivity
 have b2:0<Q (m:D):=v (by exact_mod_cast(show 1< m by omega))
 have b5:0<(m:D)/Q (m:D):=div_pos b3 b2
 rw[←div_le_iff₀ b5]
 by_cases hle:M<= m
 · exact(hM m hle).le.trans (le_max_left _ _)
 · have ab:m∈K 2 M:=mem_Icc.mpr ⟨hm,by omega⟩
   have aR:S.Nonempty:=⟨_,mem_image_of_mem _ ab⟩
   have b6:(e m:D)/((m:D)/Q (m:D))<=S.max' aR:=
     Ŕ S _ (mem_image_of_mem _ ab)
   exact b6.trans (by simp[C,aR])
lemma dX
   (ft:X (fun n:ℕ=>(e n:D)/((n:D)/Q (n:D))) H (𝓝 1)):
   ∃aR:D,0<aR/\∀(J:ℕ),1<=J->∀(n:ℕ),4<=n->
     ∀(U:ℕ->l ℕ),compatible U->
       (∑j∈y J n,(a3 n j:D)*max 0 (a4 U j))/((n:D)/Q (n:D))<=
         aR*(J:D)^(-(1/6:D)):=by
 obtain⟨C,fb,hC⟩:=eo ft
 let r:D:=(2:D)^(-(1/6:D))
 have fC:0<=r:=by positivity
 have c0:r<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
 let aR:D:=12*C*(2:D)^(5/6:D)/(1-r)
 refine⟨aR,div_pos (by positivity) (sub_pos.mpr c0),fun J hJ n hn U hU=> ?_⟩
 have b4:(0:D)<(n:D):=by positivity
 have f2:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
 have fu:0<(n:D)/Q (n:D):=div_pos b4 f2
 rw[div_le_iff₀ fu]
 have f4:∑j∈y J n,(a3 n j:D)*max 0 (a4 U j)=
     ∑j∈(y J n).filter (fun j=>j*j<n),(a3 n j:D)*max 0 (a4 U j):=by
   rw[Ĺ]
   refine Ã rfl fun j _=> ?_
   split_ifs with h
   · rfl
   · rw[dK (by omega)];simp
 rw[f4]
 let ab (m:ℕ):=ø (J*2^m) (J*2^(m+1))
 have f9:(y J n).filter (fun j=>j*j<n)⊆
     (P (n+1)).biUnion (fun m=>(ab m).filter (fun j=>j*j<n)):=by
   intro j hj
   have b2:=mem_Ioc.mp (mem_filter.mp hj).1
   have bd:=(mem_filter.mp hj).2
   let m:=M 2 (j/J)
   have fE:1<=j/J:=į (by omega) hJ
   have fj:m<n+1:=by
     have:m<=j/J:=Nat.log_le_self 2 (j/J)
     have:j/J<=n:=(Ĳ j J).trans b2.2
     omega
   refine mem_biUnion.mpr ⟨m,mem_range.mpr fj,mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩,bd⟩⟩
   · have hpow:2^m<=j/J:=Ü 2 (by omega)
     calc J*2^m<=J*(j/J):=û J hpow
       _<=j:=ŉ j J
   · have fA:j/J<2^(m+1):=Ù (by decide) (j/J)
     have:=Nat.lt_mul_div_succ j (show 0<J by omega)
     have:J*(j/J+1)<=J*2^(m+1):=û J fA
     omega
 have f8:∑j∈(y J n).filter (fun j=>j*j<n),(a3 n j:D)*max 0 (a4 U j)<=
     ∑m∈P (n+1),
       ∑j∈(ab m).filter (fun j=>j*j<n),(a3 n j:D)*max 0 (a4 U j):=by
   have h1:=æ (f:=fun j=>(a3 n j:D)*max 0 (a4 U j)) f9 (fun _ _ _=>by positivity)
   have h2:∀s:l ℕ,
       ∑j∈s.biUnion (fun m=>(ab m).filter (fun j=>j*j<n)),(a3 n j:D)*max 0 (a4 U j)<=
         ∑m∈s,∑j∈(ab m).filter (fun j=>j*j<n),(a3 n j:D)*max 0 (a4 U j):=by
     intro s
     induction s using kp with
     | empty=>simp
     | @insert a s ha ih=>
       rw[ka,è ha]
       have hu:=Finset.sum_union_inter (s₁:=(ab a).filter (fun j=>j*j<n))
         (s₂:=s.biUnion (fun m=>(ab m).filter (fun j=>j*j<n)))
         (f:=fun j=>(a3 n j:D)*max 0 (a4 U j))
       have fL:0<=∑j∈((ab a).filter (fun j=>j*j<n))∩
           (s.biUnion (fun m=>(ab m).filter (fun j=>j*j<n))),
           (a3 n j:D)*max 0 (a4 U j):=
         ũ fun _ _=>by positivity
       linarith
   exact h1.trans (h2 (P (n+1)))
 have eR:∀m∈P (n+1),
     ∑j∈(ab m).filter (fun j=>j*j<n),(a3 n j:D)*max 0 (a4 U j)<=
       12*C*(2:D)^(5/6:D)*((J:D)^(-(1/6:D))*r^m)*
         ((n:D)/Q (n:D)):=by
   intro m _
   set K:=J*2^m
   have b1:1<=K:=jz hJ (Nat.one_le_two_pow)
   by_cases bR:((ab m).filter (fun j=>j*j<n)).Nonempty
   · obtain⟨j0,b7⟩:=bR
     have fe:K*K<n:=by
       have fy:K<=j0:=(mem_Ico.mp (mem_filter.mp b7).1).1
       have bd:j0*j0<n:=(mem_filter.mp b7).2
       nlinarith
     have f5:∀j∈(ab m).filter (fun j=>j*j<n),
         max 0 (a4 U j)<=3*((2*K:ℕ):D)^(5/6:D):=by
       intro j hj
       have b2:1<=j:=b1.trans (mem_Ico.mp (mem_filter.mp hj).1).1
       have fi:j<2*K:=by
         have:=(mem_Ico.mp (mem_filter.mp hj).1).2
         have:J*2^(m+1)=2*K:=by dsimp [K];ring
         omega
       refine max_le (by positivity) ?_
       have fw:=bK b2 (hU.1 j) (hU.2 j j)
       have fF:(j:D)^(5/6:D)<=((2*K:ℕ):D)^(5/6:D):=
         ć (Ï j) (by exact_mod_cast fi.le) (by norm_num)
       exact fw.trans (by linarith)
     have h1:∑j∈(ab m).filter (fun j=>j*j<n),(a3 n j:D)*max 0 (a4 U j)<=
         (∑j∈(ab m).filter (fun j=>j*j<n),(a3 n j:D))*
           (3*((2*K:ℕ):D)^(5/6:D)):=by
       rw[iM]
       exact Ë fun j hj=>i (f5 j hj) (Ï _)
     have fp:∑j∈(ab m).filter (fun j=>j*j<n),a3 n j<=e (n/K):=by
       rw[ax]
       simp only[a3]
       rw[←ã]
       · refine card_le_card fun q hq=> ?_
         rcases mem_biUnion.mp hq with⟨j,hj,fB⟩
         have fy:K<=j:=(mem_Ico.mp (mem_filter.mp hj).1).1
         have b3:=mem_filter.mp fB
         have fl:q<=n/K:=by
           rw[z b1]
           have:q*j<=n:=by rw[←b3.2.2.2];exact ŉ n q
           nlinarith
         exact mem_filter.mpr ⟨mem_Icc.mpr ⟨b3.2.1.one_lt.le,fl⟩,b3.2.1⟩
       · intro fJ _ fK _ fv
         change Disjoint _ _
         rw[Ê]
         intro q fm fo
         exact fv ((mem_filter.mp fm).2.2.2.symm.trans (mem_filter.mp fo).2.2.2)
     have f1:2<=n/K:=by
       rw[z b1]
       by_cases b6:K=1
       · omega
       · nlinarith
     have fa:=hC (n/K) f1
     have fk:n<=(n/K)^4:=by
       by_cases b6:K=1
       · rw[b6];simp;exact le_self_pow₀ (by omega) (by decide)
       · have fG:K<=n/K:=(z b1).mpr fe.le
         have fH:n%K<K:=l4 n b1
         have hmul:K*(n/K)+n%K=n:=ln n K
         have fI:n<2*((n/K)*(n/K)):=by nlinarith
         have h4:(n/K)^4=((n/K)*(n/K))*((n/K)*(n/K)):=by ring
         nlinarith
     have f6:Q (n:D)/4<=Q ((n/K:ℕ):D):=by
       have h1:Q (n:D)<=Q (((n/K:ℕ):D)^4):=
         d b4 (by exact_mod_cast fk)
       rw[ë]at h1
       linarith
     have f0:(e (n/K):D)<=4*C*((n:D)/(K:D))/Q (n:D):=by
       have ff:((n/K:ℕ):D)<=(n:D)/(K:D):=by
         rw[le_div_iff₀ (by positivity:(0:D)<K)]
         exact_mod_cast il n K
       have fD:0<Q ((n/K:ℕ):D):=by linarith
       calc(e (n/K):D)
           <=C*(((n/K:ℕ):D)/Q ((n/K:ℕ):D)):=fa
         _<=C*(((n:D)/(K:D))/(Q (n:D)/4)):=by
             refine i ?_ fb.le
             exact div_le_div₀ (by positivity) ff (by positivity) f6
         _=4*C*((n:D)/(K:D))/Q (n:D):=by ring
     have f7:(∑j∈(ab m).filter (fun j=>j*j<n),(a3 n j:D))<=
         4*C*((n:D)/(K:D))/Q (n:D):=by
       have:(∑j∈(ab m).filter (fun j=>j*j<n),(a3 n j:D))=
           ((∑j∈(ab m).filter (fun j=>j*j<n),a3 n j:ℕ):D):=by push_cast;rfl
       rw[this]
       exact(Nat.cast_le.mpr fp).trans f0
     have f3:((2*K:ℕ):D)^(5/6:D)/(K:D)=
         (2:D)^(5/6:D)*((J:D)^(-(1/6:D))*r^m):=by
       have b5:(0:D)<(K:D):=by positivity
       have fx:(0:D)<(J:D):=by positivity
       have fq:(0:D)<((2:D)^m):=by positivity
       push_cast
       rw[lI (by norm_num) b5.le,mul_div_assoc]
       congr 1
       have h1:(K:D)^(5/6:D)/(K:D)=(K:D)^(-(1/6:D)):=by
         rw[←kQ b5.ne'];norm_num
       rw[h1]
       have fc:(K:D)=(J:D)*(2:D)^m:=by dsimp [K];push_cast;rfl
       rw[fc,lI fx.le fq.le]
       congr 1
       dsimp [r]
       rw[←ÿ (2:D) m,←Ā (by norm_num),
           ←ÿ ((2:D)^(-(1/6:D))) m,←Ā (by norm_num),mul_comm]
     calc∑j∈(ab m).filter (fun j=>j*j<n),(a3 n j:D)*max 0 (a4 U j)
         <=(4*C*((n:D)/(K:D))/Q (n:D))*(3*((2*K:ℕ):D)^(5/6:D)):=
           h1.trans (À f7 (by positivity))
       _=12*C*(((2*K:ℕ):D)^(5/6:D)/(K:D))*((n:D)/Q (n:D)):=by ring
       _=12*C*(2:D)^(5/6:D)*((J:D)^(-(1/6:D))*r^m)*
             ((n:D)/Q (n:D)):=by rw[f3];ring
   · rw[Finset.not_nonempty_iff_eq_empty.mp bR,k0]
     positivity
 have fh:∑m∈P (n+1),r^m<=1/(1-r):=by
   rw[geom_sum_eq c0.ne]
   have h1:1-r^(n+1)<=1:=by linarith[pow_nonneg fC (n+1)]
   have h2:(r^(n+1)-1)/(r-1)=(1-r^(n+1))/(1-r):=by
     have:r-1≠0:=by linarith
     have:1-r≠0:=by linarith
     field_simp;ring
   rw[h2]
   exact Á h1 (by linarith)
 calc∑j∈(y J n).filter (fun j=>j*j<n),(a3 n j:D)*max 0 (a4 U j)
     <=∑m∈P (n+1),
         12*C*(2:D)^(5/6:D)*((J:D)^(-(1/6:D))*r^m)*
           ((n:D)/Q (n:D)):=f8.trans (Ë eR)
   _=12*C*(2:D)^(5/6:D)*(J:D)^(-(1/6:D))*((n:D)/Q (n:D))*
         ∑m∈P (n+1),r^m:=by
       rw[ā];refine Ã rfl fun m _=>by ring
   _<=12*C*(2:D)^(5/6:D)*(J:D)^(-(1/6:D))*((n:D)/Q (n:D))*
         (1/(1-r)):=i fh (by positivity)
   _=aR*(J:D)^(-(1/6:D))*((n:D)/Q (n:D)):=by dsimp [aR];ring
def aq (U:ℕ->l ℕ) (J:ℕ) (j:ℕ):l ℕ:=
 if j<=J then U j else U J∪(y J j).filter o
lemma bD {U:ℕ->l ℕ} (hU:compatible U) (J:ℕ):
   compatible (aq U J):=by
 constructor
 · intro j
   dsimp [aq]
   split_ifs with h
   · exact hU.1 j
   · intro x hx
     rcases mem_union.mp hx with b6 | f6
     · have f7:=mem_Icc.mp (hU.1 J b6)
       exact mem_Icc.mpr ⟨f7.1,f7.2.trans (by omega)⟩
     · have f7:=mem_Ioc.mp (mem_filter.mp f6).1
       exact mem_Icc.mpr ⟨by omega,f7.2⟩
 · intro i j m
   let b7 (k:ℕ):l ℕ:=U (min k J)
   have bd:∀k x,x∈aq U J k->
       (x∈b7 k/\x<=J)\/(x.Prime/\J<x):=by
     intro k x hx
     dsimp [aq]at hx
     split_ifs at hx with hk
     · left
       have f8:min k J=k:=min_eq_left hk
       exact⟨by simpa[b7,f8]using hx,(mem_Icc.mp (hU.1 k hx)).2.trans hk⟩
     · rcases mem_union.mp hx with b6 | f6
       · left
         have f8:min k J=J:=min_eq_right (by omega)
         exact⟨by simpa[b7,f8]using b6,(mem_Icc.mp (hU.1 J b6)).2⟩
       · right
         exact⟨(mem_filter.mp f6).2,(mem_Ioc.mp (mem_filter.mp f6).1).1⟩
   let S:=(aq U J i×ˢ aq U J j).filter fun p=>p.1*p.2=m
   by_cases f5:∃p,p.Prime/\J<p/\p∣m
   · obtain⟨p,hp,fw,fe⟩:=f5
     by_cases ft:∃q,q.Prime/\J<q/\q∣(m/p)
     · obtain⟨q,hq,fx,fi⟩:=ft
       have f0:S⊆{(p,q),(q,p)}:=by
         intro⟨a,b⟩ hab
         have ab:=mem_filter.mp hab
         have ha:=bd i a (mem_product.mp ab.1).1
         have hb:=bd j b (mem_product.mp ab.1).2
         have fq:p∣a*b:=ab.2.symm▸fe
         have fk:p∣a\/p∣b:=hp.dvd_mul.mp fq
         have fv:∀x,x<=J->¬p∣x->True:=fun _ _ _=>trivial
         have bR:∀x,1<=x->x<=J->¬p∣x:=fun x b6 fj fb=>by
           have:=ý (by omega) fb;omega
         have fc:∀x,1<=x->x<=J->¬q∣x:=fun x b6 fj fu=>by
           have:=ý (by omega) fu;omega
         have f3:1<=a:=by
           rcases ha with⟨aR,_⟩ |⟨aR,_⟩
           · exact(mem_Icc.mp (hU.1 _ aR)).1
           · exact aR.one_lt.le
         have f4:1<=b:=by
           rcases hb with⟨b3,_⟩ |⟨b3,_⟩
           · exact(mem_Icc.mp (hU.1 _ b3)).1
           · exact b3.one_lt.le
         rcases fk with f1 | f2
         · have c0:a=p:=by
             rcases ha with⟨_,b1⟩ |⟨b2,_⟩
             · exact absurd f1 (bR a f3 b1)
             · exact((É hp b2).mp f1).symm
           have fa:b=m/p:=by
             rw[←ab.2,c0,Í b hp.pos]
           have fh:q∣b:=fa▸fi
           have fm:b=q:=by
             rcases hb with⟨_,b4⟩ |⟨b5,_⟩
             · exact absurd fh (fc b f4 b4)
             · exact((É hq b5).mp fh).symm
           simp[c0,fm]
         · have eR:b=p:=by
             rcases hb with⟨_,b4⟩ |⟨b5,_⟩
             · exact absurd f2 (bR b f4 b4)
             · exact((É hp b5).mp f2).symm
           have f9:a=m/p:=by
             rw[←ab.2,eR,jt a hp.pos]
           have ff:q∣a:=f9▸fi
           have fl:a=q:=by
             rcases ha with⟨_,b1⟩ |⟨b2,_⟩
             · exact absurd ff (fc a f3 b1)
             · exact((É hq b2).mp ff).symm
           simp[fl,eR]
       exact(card_le_card f0).trans (l1)
     ·
       have f0:S⊆{(p,m/p),(m/p,p)}:=by
         intro⟨a,b⟩ hab
         have ab:=mem_filter.mp hab
         have ha:=bd i a (mem_product.mp ab.1).1
         have hb:=bd j b (mem_product.mp ab.1).2
         have f3:1<=a:=by
           rcases ha with⟨aR,_⟩ |⟨aR,_⟩
           · exact(mem_Icc.mp (hU.1 _ aR)).1
           · exact aR.one_lt.le
         have f4:1<=b:=by
           rcases hb with⟨b3,_⟩ |⟨b3,_⟩
           · exact(mem_Icc.mp (hU.1 _ b3)).1
           · exact b3.one_lt.le
         have bR:∀x,1<=x->x<=J->¬p∣x:=fun x b6 fj fb=>by
           have:=ý (by omega) fb;omega
         rcases hp.dvd_mul.mp (ab.2.symm▸fe)with f1 | f2
         · have c0:a=p:=by
             rcases ha with⟨_,b1⟩ |⟨b2,_⟩
             · exact absurd f1 (bR a f3 b1)
             · exact((É hp b2).mp f1).symm
           have fa:b=m/p:=by rw[←ab.2,c0,Í b hp.pos]
           simp[c0,fa]
         · have eR:b=p:=by
             rcases hb with⟨_,b4⟩ |⟨b5,_⟩
             · exact absurd f2 (bR b f4 b4)
             · exact((É hp b5).mp f2).symm
           have f9:a=m/p:=by rw[←ab.2,eR,jt a hp.pos]
           simp[f9,eR]
       exact(card_le_card f0).trans l1
   ·
     push Not at f5
     have f0:S⊆(b7 i×ˢ b7 j).filter fun p=>p.1*p.2=m:=by
       intro⟨a,b⟩ hab
       have ab:=mem_filter.mp hab
       have ha:=bd i a (mem_product.mp ab.1).1
       have hb:=bd j b (mem_product.mp ab.1).2
       have fo:a∈b7 i:=by
         rcases ha with⟨h1,_⟩ |⟨b2,b1⟩
         · exact h1
         · exact absurd (ab.2▸dvd_mul_right a b) (f5 a b2 b1)
       have fp:b∈b7 j:=by
         rcases hb with⟨h1,_⟩ |⟨b5,b4⟩
         · exact h1
         · exact absurd (ab.2▸dvd_mul_left b a) (f5 b b5 b4)
       exact mem_filter.mpr ⟨mem_product.mpr ⟨fo,fp⟩,ab.2⟩
     exact(card_le_card f0).trans (hU.2 (min i J) (min j J) m)
lemma bO {U:ℕ->l ℕ} (hU:compatible U) {J j:ℕ} (hj:J<j):
   a4 (aq U J) j=a4 U J:=by
 dsimp [a4,aq]
 rw[if_neg (by omega)]
 have aR:Disjoint (U J) ((y J j).filter o):=by
   rw[Ê]
   intro x b2 b3
   have h1:=(mem_Icc.mp (hU.1 J b2)).2
   have h2:=(mem_Ioc.mp (mem_filter.mp b3).1).1
   omega
 rw[ó aR]
 have b1:((y J j).filter o).card=
     e j-e J:=by
   apply ť
   rw[ax,ax]
   have ab:Disjoint ((y J j).filter o) ((K 1 J).filter o):=by
     rw[Ê]
     intro p hp₁ hp₂
     simp only[mem_filter,mem_Ioc,mem_Icc]at hp₁ hp₂
     omega
   rw[←ó ab]
   apply congrArg Ť
   ext p
   simp only[mem_union,mem_filter,mem_Ioc,mem_Icc]
   constructor
   · rintro(⟨⟨_,h2⟩,hp⟩ |⟨⟨h1,h2⟩,hp⟩)
     · exact⟨⟨hp.one_lt.le,h2⟩,hp⟩
     · exact⟨⟨h1,h2.trans hj.le⟩,hp⟩
   · rintro⟨⟨h1,h2⟩,hp⟩
     by_cases hle:p<=J
     · exact i3 ⟨⟨h1,hle⟩,hp⟩
     · exact jY ⟨⟨by omega,h2⟩,hp⟩
 rw[b1]
 have hle:e J<=e j:=Ē hj.le
 have:((e j-e J:ℕ):D)=
     (e j:D)-(e J:D):=iN hle
 push_cast
 linarith
lemma eL (J:ℕ) (hJ:1<=J):
   HasSum (fun k:ℕ=>w (J+1+k)) (1/((J:D)+1)):=by
 have aR:∀m:ℕ,∑k∈P m,w (J+1+k)=
     1/((J:D)+1)-1/((J:D)+1+(m:D)):=by
   intro m
   induction m with
   | zero=>simp
   | succ m ih=>
     rw[ż,ih]
     have b1:J+1+m≠0:=by omega
     simp only[w,b1,↓reduceIte,jq,Ŷ]
     have h1:(J:D)+1+(m:D)≠0:=by positivity
     have h2:(J:D)+1+(m:D)+1≠0:=by positivity
     field_simp[h1,h2]
     ring
 rw[hasSum_iff_tendsto_nat_of_nonneg (fun k=>by
   dsimp [w];split_ifs<;>positivity)]
 have ab:X (fun m:ℕ=>1/((J:D)+1)-1/((J:D)+1+(m:D)))
     H (𝓝 (1/((J:D)+1)-0)):=by
   refine tendsto_const_nhds.sub ?_
   exact tendsto_const_nhds.div_atTop
     (tendsto_atTop_add_const_left H ((J:D)+1) tendsto_natCast_atTop_atTop)
 rw[sub_zero]at ab
 exact ab.congr (fun m=>(aR m).symm)
lemma dQ:
   Summable (fun j:ℕ=>w j*(3*(j:D)^(5/6:D))):=by
 have aR:Summable (fun j:ℕ=>(3:D)*((j:D)^(7/6:D))⁻¹):=
   (Real.summable_nat_rpow_inv.mpr (by norm_num:(1:D)<7/6)).mul_left 3
 refine iu (fun j=>by dsimp [w];split_ifs<;>positivity) (fun j=> ?_) aR
 by_cases hj:j=0
 · simp[w,hj]
 · simp only[w,hj,↓reduceIte]
   have ab:(0:D)<(j:D):=by positivity
   have h1:1/((j:D)*((j:D)+1))<=1/((j:D)^2):=by
     refine one_div_le_one_div_of_le (by positivity) ?_
     nlinarith
   calc 1/((j:D)*((j:D)+1))*(3*(j:D)^(5/6:D))
       <=1/((j:D)^2)*(3*(j:D)^(5/6:D)):=
         À h1 (by positivity)
     _=3*((j:D)^(7/6:D))⁻¹:=by
         rw[one_div,←ÿ (j:D) 2,←ģ ab.le,
             ←ģ ab.le]
         have:(j:D)^(-(2:D))*(j:D)^(5/6:D)=(j:D)^(-(7/6:D)):=by
           rw[←f ab];norm_num
         linarith
lemma ec {U:ℕ->l ℕ} (hU:compatible U) (J:ℕ) (hJ:1<=J):
   Summable (fun j:ℕ=>w j*a4 (aq U J) j)/\
     ∑' j,w j*a4 (aq U J) j=
       (∑j∈K 1 J,w j*a4 U j)+a4 U J/((J:D)+1):=by
 have ab:HasSum (fun k=>w (J+1+k)*a4 (aq U J) (J+1+k))
     (a4 U J/((J:D)+1)):=by
   have h1:=(eL J hJ).mul_right (a4 U J)
   have heq:1/((J:D)+1)*a4 U J=a4 U J/((J:D)+1):=by ring
   rw[heq]at h1
   refine h1.congr_fun fun k=> ?_
   rw[bO hU (by omega)]
 have hsum:Summable (fun j=>w j*a4 (aq U J) j):=by
   rw[←summable_nat_add_iff (J+1)]
   simpa[add_comm]using ab.summable
 refine⟨hsum, ?_⟩
 rw[←hsum.sum_add_tsum_nat_add (J+1)]
 have aR:∑j∈P (J+1),w j*a4 (aq U J) j=
     ∑j∈K 1 J,w j*a4 U j:=by
   rw[j1,show w 0*a4 (aq U J) 0=0 by simp[w],add_zero]
   refine lq (fun k=>k+1) ?_ ?_ ?_ ?_
   · intro k hk;rw[mem_range]at hk;exact mem_Icc.mpr ⟨by omega,by omega⟩
   · intro a _ b _ h;dsimp at h;omega
   · intro j hj
     simp only[Ķ,mem_Icc]at hj
     exact⟨j-1,by simp only[Ķ,mem_range];omega,by dsimp;omega⟩
   · intro k hk;rw[mem_range]at hk;simp[a4,aq,show k+1<=J by omega]
 rw[aR]
 congr 1
 simpa[add_comm]using ab.tsum_eq
def aN:ℕ->l ℕ:=
 aq (fun k=>if k=0 then ∅ else{1}) 1
lemma ct:compatible aN:=by
 apply bD
 constructor
 · intro j;dsimp;split_ifs with h
   · exact empty_subset _
   · intro x hx;rw[mem_singleton.mp hx];exact mem_Icc.mpr ⟨le_rfl,by omega⟩
 · intro i j m
   have ab:(((if i=0 then ∅ else({1}:l ℕ))×ˢ
       (if j=0 then ∅ else({1}:l ℕ))).filter fun p=>p.1*p.2=m)⊆{(1,1)}:=by
     intro p hp
     have aR:=mem_product.mp (mem_filter.mp hp).1
     split_ifs at aR<;>simp_all
   exact(card_le_card ab).trans (by simp)
lemma cI {j:ℕ} (hj:1<=j):a4 aN j=0:=by
 have ab:e 1=0:=by decide
 by_cases b1:j=1
 · subst b1
   simp[a4,aN,aq,ab]
 · rw[aN,bO _ (by omega)]
   · simp[a4,ab]
   · constructor
     · intro k;dsimp;split_ifs with h
       · exact empty_subset _
       · intro x hx;rw[mem_singleton.mp hx];exact mem_Icc.mpr ⟨le_rfl,by omega⟩
     · intro a b m
       have aR:(((if a=0 then ∅ else({1}:l ℕ))×ˢ
           (if b=0 then ∅ else({1}:l ℕ))).filter fun p=>p.1*p.2=m)⊆{(1,1)}:=by
         intro p hp
         have b2:=mem_product.mp (mem_filter.mp hp).1
         split_ifs at b2<;>simp_all
       exact(card_le_card aR).trans (by simp)
lemma eH (n:ℕ):
   ∃U:ℕ->l ℕ,compatible U/\
     G n=∑j∈K 1 n,a3 n j*(U j).card:=by
 let S:={s:ℕ | ∃U:ℕ->l ℕ,compatible U/\
   s=∑j∈K 1 n,a3 n j*(U j).card}
 have aR:S.Nonempty:=⟨_,aN,ct,rfl⟩
 have ab:BddAbove S:=by
   refine⟨∑j∈K 1 n,a3 n j*j, ?_⟩
   rintro s ⟨U,hU,rfl⟩
   refine Ë fun j _=>û _ ?_
   exact(card_le_card (hU.1 j)).trans (by simp)
 exact lO aR ab
lemma e4 {n:ℕ} {U:ℕ->l ℕ} (hU:compatible U):
   ∑j∈K 1 n,a3 n j*(U j).card<=G n:=by
 let S:={s:ℕ | ∃U:ℕ->l ℕ,compatible U/\
   s=∑j∈K 1 n,a3 n j*(U j).card}
 have ab:BddAbove S:=by
   refine⟨∑j∈K 1 n,a3 n j*j, ?_⟩
   rintro s ⟨V,hV,rfl⟩
   refine Ë fun j _=>û _ ?_
   exact(card_le_card (hV.1 j)).trans (by simp)
 exact le_csSup ab ⟨U,hU,rfl⟩
theorem eT
   (b4:X (fun n:ℕ=>(e n:D)/((n:D)/Q (n:D))) H (𝓝 1)):
   ∃Γ:D,X (fun n:ℕ=>((G n:D)-(B n:D))/((n:D)/Q (n:D)))
     H (𝓝 Γ):=by
 let V:Set D:={x:D | ∃U:ℕ->l ℕ,compatible U/\
   Summable (fun j=>w j*a4 U j)/\x=∑' j,w j*a4 U j}
 have fA:V.Nonempty:=by
   refine⟨0,aN,ct, ?_, ?_⟩
   · have h0:(fun j=>w j*a4 aN j)=fun _=>0:=by
       funext j;by_cases hj:j=0
       · simp[w,hj]
       · rw[cI (by omega),mul_zero]
     rw[h0];exact summable_zero
   · have h0:(fun j=>w j*a4 aN j)=fun _=>0:=by
       funext j;by_cases hj:j=0
       · simp[w,hj]
       · rw[cI (by omega),mul_zero]
     rw[h0,tsum_zero]
 have fq:BddAbove V:=by
   refine⟨∑' j,w j*(3*(j:D)^(5/6:D)), ?_⟩
   rintro x ⟨U,hU,hsum,rfl⟩
   refine lT (fun j=> ?_) hsum dQ
   by_cases hj:j=0
   · simp[w,hj]
   · refine i (bK (by omega) (hU.1 j) (hU.2 j j)) ?_
     simp only[w,hj,↓reduceIte];positivity
 let Γ:D:=sSup V
 refine⟨Γ, ?_⟩
 rw[ia]
 intro ε hε
 obtain⟨b6,fX,fE⟩:=dX b4
 have eR:X (fun J:ℕ=>(1+(e J:D))/((J:D)+1)) H (𝓝 0):=by
   have h1:X (fun J:ℕ=>(1:D)/((J:D)+1)) H (𝓝 0):=
     tendsto_const_nhds.div_atTop
       (tendsto_atTop_add_const_right H (1:D) tendsto_natCast_atTop_atTop)
   have h2:X (fun J:ℕ=>(e J:D)/((J:D)+1)) H (𝓝 0):=by
     have fe:X (fun J:ℕ=>(1:D)/Q (J:D)) H (𝓝 0):=
       tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
     have f1:=b4.mul fe
     rw[mul_zero]at f1
     refine squeeze_zero' (Eventually.of_forall fun _=>by positivity) ?_ f1
     filter_upwards[Â 2]with J hJ
     have b5:(0:D)<(J:D):=by positivity
     have fC:0<Q (J:D):=v (by exact_mod_cast(show 1<J by omega))
     have heq:(e J:D)/((J:D)/Q (J:D))*(1/Q (J:D))=
         (e J:D)/(J:D):=by field_simp[b5.ne',fC.ne']
     rw[heq]
     exact div_le_div_of_nonneg_left (Ï _) b5 (by linarith)
   have f2:=h1.add h2
   rw[add_zero]at f2
   exact f2.congr fun J=>(add_div _ _ _).symm
 have fi:X (fun J:ℕ=>b6*(J:D)^(-(1/6:D))) H (𝓝 0):=by
   have h:=(tendsto_rpow_neg_atTop (by norm_num:(0:D)<1/6)).comp tendsto_natCast_atTop_atTop
   simpa using h.const_mul b6
 have fm:∀ᶠ J:ℕ in H,
     1<=J/\(1+(e J:D))/((J:D)+1)<ε/4/\
       b6*(J:D)^(-(1/6:D))<ε/4:=
   (Â 1).and (((tendsto_order.mp eR).2 (ε/4) (by linarith)).and
     ((tendsto_order.mp fi).2 (ε/4) (by linarith)))
 obtain⟨ab,bR,fU,fQ⟩:=fm.exists
 let b3:D:=∑j∈K 1 ab,(2*(j:D)+1)
 have fp:0<b3:=by
   have h1:(1:ℕ)∈K 1 ab:=mem_Icc.mpr ⟨le_rfl,bR⟩
   calc(0:D)<2*((1:ℕ):D)+1:=by norm_num
     _<=∑j∈K 1 ab,(2*(j:D)+1):=
         ki (f:=fun j:ℕ=>2*(j:D)+1) (fun j _=>by positivity) h1
 have fh:∀ᶠ n:ℕ in H,
     ab<=n/\4<=n/\
       ∀j∈K 1 ab,
         |(a3 n j:D)/((n:D)/Q (n:D))-w j| <ε/(4*b3):=by
   refine(Â ab).and ((Â 4).and ?_)
   rw[eventually_all_finset]
   intro j hj
   have fF:=cJ b4 (mem_Icc.mp hj).1
   rw[js]
   simpa[j2]using Metric.tendsto_atTop.mp fF (ε/(4*b3)) (by positivity)
 have fB:∃U:ℕ->l ℕ,compatible U/\
     Summable (fun j=>w j*a4 U j)/\Γ-ε/4<∑' j,w j*a4 U j:=by
   have fL:Γ-ε/4<sSup V:=by linarith
   obtain⟨x,fO,fG⟩:=exists_lt_of_lt_csSup fA fL
   obtain⟨U,hU,hsum,rfl⟩:=fO
   exact⟨U,hU,hsum,fG⟩
 obtain⟨b1,b7,f6,fT⟩:=fB
 have fa:X (fun J:ℕ=>∑j∈K 1 J,w j*a4 b1 j)
     H (𝓝 (∑' j,w j*a4 b1 j)):=by
   have h1:=f6.hasSum.tendsto_sum_nat
   have fx:X (fun J:ℕ=>∑j∈P (J+1),w j*a4 b1 j)
       H (𝓝 (∑' j,w j*a4 b1 j)):=
     h1.comp (iZ 1)
   refine fx.congr fun J=> ?_
   rw[j1,show w 0*a4 b1 0=0 by simp[w],add_zero]
   refine lq (fun k=>k+1) ?_ ?_ ?_ ?_
   · intro k hk;rw[mem_range]at hk;exact mem_Icc.mpr ⟨by omega,by omega⟩
   · intro a _ b _ h;dsimp at h;omega
   · intro j hj
     simp only[Ķ,mem_Icc]at hj
     exact⟨j-1,by simp only[Ķ,mem_range];omega,by dsimp;omega⟩
   · intro _ _;rfl
 have f5:X (fun J:ℕ=>|a4 b1 J| /((J:D)+1)) H (𝓝 0):=by
   have fN:X (fun J:ℕ=>(3*(J:D)^(5/6:D)+(1+(e J:D)))/((J:D)+1))
       H (𝓝 0):=by
     have fH:X (fun J:ℕ=>3*(J:D)^(5/6:D)/((J:D)+1)) H (𝓝 0):=by
       refine squeeze_zero' (Eventually.of_forall fun _=>by positivity) ?_
         (by simpa using((tendsto_rpow_neg_atTop (by norm_num:(0:D)<1/6)).comp tendsto_natCast_atTop_atTop).const_mul 3)
       filter_upwards[Â 1]with J hJ
       have b5:(0:D)<(J:D):=by positivity
       calc 3*(J:D)^(5/6:D)/((J:D)+1)
           <=3*(J:D)^(5/6:D)/(J:D):=
             div_le_div_of_nonneg_left (by positivity) b5 (by linarith)
         _=3*(J:D)^(-(1/6:D)):=by
             rw[mul_div_assoc];congr 1
             rw[←kQ b5.ne'];norm_num
         _=3*(J:D)^(-6⁻¹:D):=by norm_num
     simpa[add_div]using fH.add eR
   refine squeeze_zero' (Eventually.of_forall fun _=>by positivity) ?_ fN
   filter_upwards[Â 1]with J hJ
   refine Á ?_ (by positivity)
   rw[abs_le]
   have g6:a4 b1 J<=3*(J:D)^(5/6:D):=bK hJ (b7.1 J) (b7.2 J J)
   have g7:-(1+(e J:D))<=a4 b1 J:=by
     dsimp [a4];linarith[Ï (α:=D) (b1 J).card]
   constructor<;>linarith[r (Ï J) (5/6:D),
     Ï (α:=D) (e J)]
 have fo:∀ᶠ J:ℕ in H,
     1<=J/\Γ-ε/2<∑j∈K 1 J,w j*a4 b1 j/\
       |a4 b1 J| /((J:D)+1)<ε/4:=
   (Â 1).and (((tendsto_order.mp fa).1 (Γ-ε/2) (by linarith)).and
     ((tendsto_order.mp f5).2 (ε/4) (by linarith)))
 obtain⟨aR,f8,fS,f7⟩:=fo.exists
 let b2:=aq b1 aR
 have f9:X (fun n:ℕ=>
     (∑j∈K 1 n,(a3 n j:D)*a4 b2 j)/((n:D)/Q (n:D)))
     H (𝓝 ((∑j∈K 1 aR,w j*a4 b1 j)+a4 b1 aR/((aR:D)+1))):=by
   have fD:X (fun n:ℕ=>
       ∑j∈K 1 aR,((a3 n j:D)/((n:D)/Q (n:D)))*a4 b1 j)
       H (𝓝 (∑j∈K 1 aR,w j*a4 b1 j)):=
     tendsto_finsetSum _ fun j hj=>(cJ b4 (mem_Icc.mp hj).1).mul_const _
   have fb:X (fun n:ℕ=>
       (((∑j∈y aR n,a3 n j:ℕ):D)/((n:D)/Q (n:D)))*a4 b1 aR)
       H (𝓝 (1/((aR:D)+1)*a4 b1 aR)):=
     (es b4 f8).mul_const _
   have f4:=fD.add fb
   have heq:1/((aR:D)+1)*a4 b1 aR=a4 b1 aR/((aR:D)+1):=by ring
   rw[heq]at f4
   refine f4.congr' ?_
   filter_upwards[Â aR]with n hn
   have bd:K 1 n=K 1 aR∪y aR n:=by
     ext j;simp only[mem_Icc,mem_union,mem_Ioc];omega
   have c0:Disjoint (K 1 aR) (y aR n):=by
     rw[Ê];intro j h1 h2;simp only[mem_Icc,mem_Ioc]at h1 h2;omega
   rw[bd,k2 c0,add_div,ju]
   congr 1
   · refine Ã rfl fun j hj=> ?_
     have ft:=(mem_Icc.mp hj).2
     rw[mul_div_right_comm]
     simp[b2,a4,aq,ft]
   · have h2:∑j∈y aR n,(a3 n j:D)*a4 b2 j=
         ((∑j∈y aR n,a3 n j:ℕ):D)*a4 b1 aR:=by
       rw[ig,iM]
       refine Ã rfl fun j hj=> ?_
       rw[bO b7 (mem_Ioc.mp hj).1]
     rw[h2,mul_div_right_comm]
 have fv:∀ᶠ n:ℕ in H,
     Γ-ε<(∑j∈K 1 n,(a3 n j:D)*a4 b2 j)/((n:D)/Q (n:D)):=by
   have fK:Γ-ε<(∑j∈K 1 aR,w j*a4 b1 j)+a4 b1 aR/((aR:D)+1):=by
     have g5:-(ε/4)<a4 b1 aR/((aR:D)+1):=by
       have h1:|a4 b1 aR/((aR:D)+1)| <ε/4:=by
         rw[abs_div,abs_of_pos (by positivity:(0:D)<(aR:D)+1)]
         exact f7
       exact(abs_lt.mp h1).1
     linarith
   exact(tendsto_order.mp f9).1 (Γ-ε) fK
 obtain⟨N,hN⟩:=eventually_atTop.mp (fh.and fv)
 refine⟨N,fun n hn=> ?_⟩
 obtain⟨⟨g1,fM,fk⟩,g3⟩:=hN n hn
 have fw:(0:D)<(n:D):=by positivity
 have ff:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
 have f3:0<(n:D)/Q (n:D):=div_pos fw ff
 rw[j2,abs_lt]
 constructor
 ·
   have fI:(∑j∈K 1 n,(a3 n j:D)*a4 b2 j)<=(G n:D)-(B n:D):=by
     have g4:((∑j∈K 1 n,a3 n j*(b2 j).card:ℕ):D)<=(G n:D):=
       Nat.cast_le.mpr (e4 (bD b7 aR))
     have f0:∑j∈K 1 n,(a3 n j:D)*a4 b2 j=
         ((∑j∈K 1 n,a3 n j*(b2 j).card:ℕ):D)-(B n:D):=by
       simp only[a4,B,ig,ĸ,jq,Ŷ]
       rw[←ĺ]
       refine Ã rfl fun j _=>by ring
     linarith
   have fZ:=Á fI f3.le
   linarith
 ·
   obtain⟨U,hU,fJ⟩:=eH n
   have f0:((G n:D)-(B n:D))/((n:D)/Q (n:D))=
       (∑j∈K 1 n,(a3 n j:D)*a4 U j)/((n:D)/Q (n:D)):=by
     congr 1
     rw[fJ]
     simp only[a4,B,ig,ĸ,jq,Ŷ]
     rw[←ĺ]
     refine Ã rfl fun j _=>by ring
   rw[f0]
   have bd:K 1 n=K 1 ab∪y ab n:=by
     ext j;simp only[mem_Icc,mem_union,mem_Ioc];omega
   have c0:Disjoint (K 1 ab) (y ab n):=by
     rw[Ê];intro j h1 h2;simp only[mem_Icc,mem_Ioc]at h1 h2;omega
   rw[bd,k2 c0,add_div]
   have fR:
       (∑j∈K 1 ab,(a3 n j:D)*a4 U j)/((n:D)/Q (n:D))-
         ∑j∈K 1 ab,w j*a4 U j<=ε/4:=by
     rw[ju,←ĺ]
     calc∑j∈K 1 ab,((a3 n j:D)*a4 U j/((n:D)/Q (n:D))-w j*a4 U j)
         <=∑j∈K 1 ab,|(a3 n j:D)/((n:D)/Q (n:D))-w j| *|a4 U j| :=by
           refine Ë fun j _=> ?_
           have:(a3 n j:D)*a4 U j/((n:D)/Q (n:D))-w j*a4 U j=
               ((a3 n j:D)/((n:D)/Q (n:D))-w j)*a4 U j:=by ring
           rw[this,←abs_mul]
           exact le_abs_self _
       _<=∑j∈K 1 ab,(ε/(4*b3))*(2*(j:D)+1):=by
           refine Ë fun j hj=> ?_
           have fc:|a4 U j| <=2*(j:D)+1:=by
             have g2:((U j).card:D)<=(j:D):=by
               exact_mod_cast(card_le_card (hU.1 j)).trans (by simp)
             have g0:(e j:D)<=(j:D):=by
               exact_mod_cast(by rw[ax];exact(Ř _ _).trans (by simp))
             rw[abs_le];dsimp [a4]
             constructor<;>linarith[Ï (α:=D) (U j).card,Ï (α:=D) (e j)]
           exact mul_le_mul (fk j hj).le fc (abs_nonneg _) (by positivity)
       _=(ε/(4*b3))*b3:=by rw[←ā]
       _=ε/4:=by field_simp[fp.ne']
   have fP:∑j∈K 1 ab,w j*a4 U j<=
       Γ+(1+(e ab:D))/((ab:D)+1):=by
     obtain⟨fy,fl⟩:=ec hU ab bR
     have fu:∑' j,w j*a4 (aq U ab) j<=Γ:=
       le_csSup fq ⟨aq U ab,bD hU ab,fy,rfl⟩
     rw[fl]at fu
     have fj:-(1+(e ab:D))<=a4 U ab:=by
       dsimp [a4];linarith[Ï (α:=D) (U ab).card]
     have fY:-((1+(e ab:D))/((ab:D)+1))<=a4 U ab/((ab:D)+1):=by
       rw[←neg_div]
       exact Á fj (by positivity)
     linarith
   have fW:(∑j∈y ab n,(a3 n j:D)*a4 U j)/((n:D)/Q (n:D))<=
       b6*(ab:D)^(-(1/6:D)):=by
     have h1:∑j∈y ab n,(a3 n j:D)*a4 U j<=
         ∑j∈y ab n,(a3 n j:D)*max 0 (a4 U j):=
       Ë fun j _=>i (le_max_right _ _) (Ï _)
     exact(Á h1 f3.le).trans (fE ab bR n fM U hU)
   linarith
end cH
theorem eV:OMA.aD.H2:=
 cH.eT
end
section
namespace OMA.aU
open Filter
open scoped Topology
def H1:Prop:=
 let a3:ℕ->ℕ->ℕ:=fun n j=>
   ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j).card
 let B:ℕ->ℕ:=fun n=>
   ∑j∈K 1 n,a3 n j*(1+e j)
 (∃C:D,∀n:ℕ,3<=n->
     |(e n:D)-(n:D)/Q (n:D)| <=
       C*((n:D)/(Q (n:D))^2))->
   ∃M:D,X (fun n:ℕ=>
       ((B n:D)-Q (Q (n:D))/Q (n:D)*(n:D))/
         ((n:D)/Q (n:D)))
     H (𝓝 (1+M))
def H2:Prop:=
 ∃C:D,∀n:ℕ,3<=n->
   |(e n:D)-(n:D)/Q (n:D)| <=
     C*((n:D)/(Q (n:D))^2)
theorem main:H1->H2->OMA.aD.H3:=
 fun h1 h2 _=>h1 h2
end OMA.aU
namespace OMA.cx
open Filter Finset
open scoped Topology
private def Nj (n j:ℕ):ℕ:=
 ((K 1 n).filter fun q=>q.Prime/\n<q*q/\n/q=j).card
private def bn (n:ℕ):ℕ:=
 ∑j∈K 1 n,Nj n j*(1+e j)
private def a1 (k:ℕ):D:=(e k:D)
private noncomputable def av (N:ℕ):D:=
 ∑p∈(K 1 N).filter o,(1:D)/(p:D)
private lemma aY (k:ℕ):0<=a1 k:=Ï _
private lemma ax (n:ℕ):
   e n=((K 1 n).filter o).card:=by
 rw[e,iz,ŀ]
 congr 1
 ext p
 simp only[c,ē,R]
 constructor
 · rintro⟨hp,ab⟩
   exact⟨⟨ab.one_lt.le,Nat.lt_succ_iff.mp hp⟩,ab⟩
 · rintro⟨⟨_,hp⟩,ab⟩
   exact⟨Ė hp,ab⟩
private lemma bt {a b:ℕ} (hab:a<=b):
   e b-e a=((y a b).filter o).card:=by
 rw[ax b,ax a]
 have aR:Disjoint ((K 1 a).filter o) ((y a b).filter o):=by
   rw[Ê]
   intro x b1 b2
   simp only[c,R,Ų]at b1 b2
   omega
 have ab:
     (K 1 b).filter o=
       (K 1 a).filter o∪(y a b).filter o:=by
   ext p
   simp only[Finset.mem_union,c,R,Ų]
   constructor
   · rintro⟨⟨h1,hb⟩,hp⟩
     by_cases ha:p<=a
     · exact jY ⟨⟨h1,ha⟩,hp⟩
     · exact i3 ⟨⟨by omega,hb⟩,hp⟩
   · rintro(⟨⟨h1,ha⟩,hp⟩ |⟨⟨ha,hb⟩,hp⟩)
     · exact⟨⟨h1,ha.trans hab⟩,hp⟩
     · exact⟨⟨hp.one_lt.le,hb⟩,hp⟩
 rw[ab,ó aR]
 omega
private lemma eM (k:ℕ) (hk:1<=k):
   a1 k-a1 (k-1)=if k.Prime then(1:D)else 0:=by
 unfold a1
 have hle:e (k-1)<=e k:=
   Ē (Ł k 1)
 have aR:(e k:D)-(e (k-1):D)=
     ((e k-e (k-1):ℕ):D):=by
   rw[iN hle]
 rw[aR,bt (Ł k 1)]
 have ab:y (k-1) k={k}:=by
   ext x
   simp only[Ų,Finset.mem_singleton]
   omega
 rw[ab,Finset.filter_singleton]
 split_ifs<;>simp
private lemma cD (f:ℕ->D) (N:ℕ) (hN:3<=N):
   ∑k∈K 3 N,(a1 k-a1 (k-1))*f k=
     a1 N*f N-a1 2*f 3+
       ∑k∈K 3 (N-1),a1 k*(f k-f (k+1)):=by
 induction N with
 | zero=>omega
 | succ m ih=>
   rcases eq_or_lt_of_le hN with h3 | b5
   · have hm:m=2:=by omega
     subst hm
     simp
     ring
   · have b4:3<= m:=by omega
     have b3:m+1-1=m:=by omega
     have ab:K 3 (m+1)=insert (m+1) (K 3 m):=by
       ext x;simp only[R,ė];omega
     have b1:m+1∉K 3 m:=by simp
     have aR:K 3 m=insert m (K 3 (m-1)):=by
       ext x;simp only[R,ė];omega
     have b2:m∉K 3 (m-1):=by simp;omega
     rw[ab,è b1,ih b4,b3,aR,è b2]
     ring
private lemma cb (f:ℕ->D) (N:ℕ) (hN:3<=N):
   ∑p∈(K 1 N).filter o,f p=
     f 2+∑k∈K 3 N,(a1 k-a1 (k-1))*f k:=by
 have h1:∑k∈K 3 N,(a1 k-a1 (k-1))*f k=
     ∑p∈(K 3 N).filter o,f p:=by
   rw[Ĺ]
   refine Ã rfl fun k hk=> ?_
   have b2:1<=k:=by simp only[R]at hk;omega
   rw[eM k b2]
   split_ifs<;>ring
 rw[h1]
 have aR:(K 1 N).filter o=insert 2 ((K 3 N).filter o):=by
   ext p
   simp only[c,R,ė]
   constructor
   · rintro⟨⟨h1,ab⟩,hp⟩
     rcases eq_or_lt_of_le hp.two_le with rfl | b1
     · exact jY rfl
     · exact i3 ⟨⟨b1,ab⟩,hp⟩
   · rintro(rfl |⟨⟨h3,ab⟩,hp⟩)
     · exact⟨⟨by omega,by omega⟩,Nat.prime_two⟩
     · exact⟨⟨by omega,ab⟩,hp⟩
 have hnot:(2:ℕ)∉(K 3 N).filter o:=by simp
 rw[aR,è hnot]
private lemma eG (n:ℕ) (hn:4<=n):
   (bn n:D)=(a1 n-a1 (V n))+
     ∑p∈(K 1 (V (n-1))).filter o,
       (a1 (n/p)-a1 (V n)):=by
 set s:=V n with b4
 set m:=V (n-1)with fc
 set Q:=(K 1 n).filter (fun q=>q.Prime/\n<q*q)with b2
 set P:=(K 1 m).filter o with b6
 have f4:bn n=∑q∈Q,(1+e (n/q)):=by
   unfold bn Nj
   have f3:∀q∈Q,n/q∈K 1 n:=by
     intro q hq
     simp only[b2,c,R]at hq
     simp only[R]
     exact⟨į hq.1.2 (by omega),Ĳ n q⟩
   rw[←Ů f3]
   refine Ã rfl fun j _=> ?_
   have f0:Q.filter (fun q=>n/q=j)=
       (K 1 n).filter (fun q=>q.Prime/\n<q*q/\n/q=j):=by
     ext q
     simp only[b2,c]
     tauto
   have eR:∑q∈Q.filter (fun q=>n/q=j),(1+e (n/q))=
       ∑_q∈Q.filter (fun q=>n/q=j),(1+e j):=
     Ã rfl fun q hq=>by rw[(Finset.mem_filter.mp hq).2]
   rw[eR,đ,smul_eq_mul,f0]
 have bd:Q=(y s n).filter o:=by
   ext q
   simp only[b2,c,R,Ų]
   constructor
   · rintro⟨⟨_,b1⟩,ab,bR⟩
     have aR:s<q:=by
       by_contra hle
       have f2:q<= s:=Nat.le_of_not_lt hle
       have h1:q*q<= s*s:=Nat.mul_self_le_mul_self f2
       have h2:s*s<=n:=by rw[b4];exact Ę n
       omega
     exact⟨⟨aR,b1⟩,ab⟩
   · rintro⟨⟨aR,b1⟩,ab⟩
     have bR:n<q*q:=by
       have f5:n<(s+1)*(s+1):=by rw[b4];exact ű n
       have hle:s+1<=q:=aR
       nlinarith
     exact⟨⟨ab.one_lt.le,b1⟩,ab,bR⟩
 have c0:(Q.card:D)=a1 n-a1 s:=by
   rw[bd,←bt (jO n)]
   unfold a1
   rw[iN (Ē (jO n))]
 have f1:∑q∈Q,e (n/q)=
     ∑p∈P,(e (n/p)-e s):=by
   set S:=(P×ˢ Q).filter (fun pq=>pq.1*pq.2<=n)
   have fi:S.card=∑q∈Q,e (n/q):=by
     have h1:S.card=∑q∈Q,(P.filter (fun p=>p*q<=n)).card:=by
       have b7:∀pq∈S,pq.2∈Q:=by
         intro pq hpq
         exact(Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).2
       rw[ų,←Ů b7]
       refine Ã rfl fun q hq=> ?_
       rw[←ų]
       refine jh (fun pq _=>pq.1) ?_ ?_ ?_
       · intro pq hpq
         simp only[S,c,iA]at hpq
         exact Finset.mem_filter.mpr ⟨hpq.1.1.1,hpq.2▸hpq.1.2⟩
       · intro a ha b hb hab
         simp only[c]at ha hb
         exact ġ hab (ha.2.trans hb.2.symm)
       · intro p hp
         simp only[c]at hp
         refine⟨(p,q), ?_,rfl⟩
         simp only[S,c,iA]
         exact⟨⟨⟨hp.1,hq⟩,hp.2⟩,trivial⟩
     rw[h1]
     refine Ã rfl fun q hq=> ?_
     rw[ax]
     congr 1
     ext p
     simp only[b6,b2,c,R]at hq⊢
     constructor
     · rintro⟨⟨⟨h1,_⟩,hp⟩,hpq⟩
       exact⟨⟨h1,(z (by omega)).mpr hpq⟩,hp⟩
     · rintro⟨⟨h1,f6⟩,hp⟩
       have hpq:p*q<=n:=(z (by omega)).mp f6
       have f5:p<q:=by nlinarith
       have fe:p*p<n:=by nlinarith
       have f8:p*p<=n-1:=by omega
       have f7:p<= m:=Nat.le_sqrt.mpr f8
       exact⟨⟨⟨h1,f7⟩,hp⟩,hpq⟩
   have fh:S.card=∑p∈P,(e (n/p)-e s):=by
     have h1:S.card=∑p∈P,(Q.filter (fun q=>p*q<=n)).card:=by
       have b7:∀pq∈S,pq.1∈P:=by
         intro pq hpq
         exact(Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
       rw[ų,←Ů b7]
       refine Ã rfl fun p hp=> ?_
       rw[←ų]
       refine jh (fun pq _=>pq.2) ?_ ?_ ?_
       · intro pq hpq
         simp only[S,c,iA]at hpq
         exact Finset.mem_filter.mpr ⟨hpq.1.1.2,hpq.2▸hpq.1.2⟩
       · intro a ha b hb hab
         simp only[c]at ha hb
         exact ġ (ha.2.trans hb.2.symm) hab
       · intro q hq
         simp only[c]at hq
         refine⟨(p,q), ?_,rfl⟩
         simp only[S,c,iA]
         exact⟨⟨⟨hp,hq.1⟩,hq.2⟩,trivial⟩
     rw[h1]
     refine Ã rfl fun p hp=> ?_
     have b3:1<=p/\p<= m/\p.Prime:=by
       simp only[b6,c,R]at hp
       exact⟨hp.1.1,hp.1.2,hp.2⟩
     have b5:s<=n/p:=by
       rw[z (by omega)]
       have f9:p<= s:=b3.2.1.trans (jP (Ł n 1))
       have fb:s*s<=n:=by rw[b4];exact Ę n
       nlinarith
     rw[bt b5]
     congr 1
     ext q
     simp only[bd,c,Ų]
     constructor
     · rintro⟨⟨⟨aR,_⟩,ab⟩,hpq⟩
       exact⟨⟨aR,(z (by omega)).mpr (by linarith[mul_comm p q])⟩,ab⟩
     · rintro⟨⟨aR,fa⟩,ab⟩
       have ff:q*p<=n:=(z (by omega)).mp fa
       have b1:q<=n:=by nlinarith[b3.1]
       exact⟨⟨⟨aR,b1⟩,ab⟩,by linarith[mul_comm p q]⟩
   omega
 rw[f4,à,đ,smul_eq_mul,mul_one,f1]
 push_cast
 rw[c0]
 congr 1
 refine Ã rfl fun p hp=> ?_
 have b3:1<=p/\p<= m/\p.Prime:=by
   simp only[b6,c,R]at hp
   exact⟨hp.1.1,hp.1.2,hp.2⟩
 have b5:s<=n/p:=by
   rw[z (by omega)]
   have f9:p<= s:=b3.2.1.trans (jP (Ł n 1))
   have fb:s*s<=n:=by rw[b4];exact Ę n
   nlinarith
 unfold a1
 rw[iN (Ē b5)]
private lemma bh:(1:D)<Q 3:=by
 rw[Real.lt_log_iff_exp_lt (by norm_num)]
 linarith[iB]
private lemma ah {k:ℕ} (hk:3<=k):(1:D)<Q (k:D):=by
 have ab:(3:D)<=(k:D):=by exact_mod_cast hk
 exact bh.trans_le (d (by norm_num) ab)
private lemma cE:(0:D)<Q 2:=
 v (by norm_num)
private lemma bf {k:ℕ} (hk:1<=k):
   Q ((k:D)+1)-Q (k:D)<=1/(k:D):=by
 have ab:(0:D)<k:=by exact_mod_cast hk
 rw[←Ď (by positivity) ab.ne']
 have h1:=Õ (show 0<((k:D)+1)/k by positivity)
 have h2:((k:D)+1)/k-1=1/k:=by field_simp;ring
 linarith
private lemma aP {k:ℕ} (hk:1<=k):
   1/((k:D)+1)<=Q ((k:D)+1)-Q (k:D):=by
 have ab:(0:D)<k:=by exact_mod_cast hk
 have aR:(0:D)<(k:D)+1:=by positivity
 have h1:=Õ (show 0<(k:D)/((k:D)+1) by positivity)
 rw[Ď ab.ne' aR.ne']at h1
 have h2:(k:D)/((k:D)+1)-1=-(1/((k:D)+1)):=by field_simp;ring
 linarith
private lemma cA {u:D} (hu:0<u):Q (1+u)<=u:=by
 linarith[Õ (show 0<1+u by linarith)]
private lemma bA {u:D} (hu:0<u):
   u/(1+u)<=Q (1+u):=by
 have h1:=Õ (show 0<1/(1+u) by positivity)
 rw[Ď one_ne_zero (by positivity),lP,zero_sub]at h1
 have h2:1/(1+u)-1=-(u/(1+u)):=by field_simp;ring
 linarith
private lemma d3 {k:ℕ} (hk:3<=k):
   |1/(((k:D)+1)*Q (k:D))-
       (Q (Q ((k:D)+1))-Q (Q (k:D)))| <=
     1/((k:D)*((k:D)+1)):=by
 have f1:(0:D)<k:=by exact_mod_cast(show 0<k by omega)
 have f2:(0:D)<(k:D)+1:=by positivity
 have c0:(1:D)<Q (k:D):=ah hk
 have aR:(0:D)<Q (k:D):=by linarith
 have ab:1/((k:D)+1)<=Q ((k:D)+1)-Q (k:D):=
   aP (by omega)
 have b2:Q ((k:D)+1)-Q (k:D)<=1/(k:D):=
   bf (by omega)
 set δ:=Q ((k:D)+1)-Q (k:D)with f0
 have bd:0<δ:=lt_of_lt_of_le (by positivity) ab
 have eR:Q (Q ((k:D)+1))-Q (Q (k:D))=
     Q (1+δ/Q (k:D)):=by
   have b7:0<Q ((k:D)+1):=by linarith
   rw[←Ď b7.ne' aR.ne']
   congr 1
   field_simp[f0]
   ring
 rw[eR]
 have b1:0<δ/Q (k:D):=by positivity
 have f4:Q (1+δ/Q (k:D))<=1/((k:D)*Q (k:D)):=by
   calc Q (1+δ/Q (k:D))
       <=δ/Q (k:D):=cA b1
     _<=(1/(k:D))/Q (k:D):=Á b2 aR.le
     _=1/((k:D)*Q (k:D)):=by rw[div_div]
 have f3:1/(((k:D)+1)*(Q (k:D)+1/(k:D)))<=
     Q (1+δ/Q (k:D)):=by
   have b4:(δ/Q (k:D))/(1+δ/Q (k:D))=
       δ/(Q (k:D)+δ):=by
     field_simp
   calc 1/(((k:D)+1)*(Q (k:D)+1/(k:D)))
       =(1/((k:D)+1))/(Q (k:D)+1/(k:D)):=by rw[div_div]
     _<=δ/(Q (k:D)+1/(k:D)):=
         Á ab (by positivity)
     _<=δ/(Q (k:D)+δ):=
         div_le_div_of_nonneg_left bd.le (by positivity) (by linarith)
     _=(δ/Q (k:D))/(1+δ/Q (k:D)):=b4.symm
     _<=Q (1+δ/Q (k:D)):=bA b1
 rw[abs_le]
 constructor
 · have b3:1/((k:D)*Q (k:D))-1/(((k:D)+1)*Q (k:D))=
       1/((k:D)*((k:D)+1)*Q (k:D)):=by
     field_simp;ring
   have b6:1/((k:D)*((k:D)+1)*Q (k:D))<=
       1/((k:D)*((k:D)+1)):=by
     apply div_le_div_of_nonneg_left zero_le_one (by positivity)
     exact le_mul_of_one_le_right (by positivity) c0.le
   linarith
 · have b3:1/(((k:D)+1)*Q (k:D))-
       1/(((k:D)+1)*(Q (k:D)+1/(k:D)))=
       1/((k:D)*((k:D)+1)*Q (k:D)*(Q (k:D)+1/(k:D))):=by
     field_simp;ring
   have b6:1/((k:D)*((k:D)+1)*Q (k:D)*
       (Q (k:D)+1/(k:D)))<=1/((k:D)*((k:D)+1)):=by
     apply div_le_div_of_nonneg_left zero_le_one (by positivity)
     have b5:1<=Q (k:D)*(Q (k:D)+1/(k:D)):=by
       nlinarith[show(0:D)<1/k by positivity]
     have bR:0<=(k:D)*((k:D)+1):=by positivity
     calc(k:D)*((k:D)+1)
         =(k:D)*((k:D)+1)*1:=by ring
       _<=(k:D)*((k:D)+1)*(Q (k:D)*(Q (k:D)+1/(k:D))):=
           i b5 bR
       _=(k:D)*((k:D)+1)*Q (k:D)*(Q (k:D)+1/(k:D)):=by ring
   linarith
private lemma dm {k:ℕ} (hk:3<=k):
   1/((k:D)*(Q (k:D))^2)<=
     1/Q ((k-1:ℕ):D)-1/Q (k:D):=by
 have b2:1<=k-1:=by omega
 have hcast:((k-1:ℕ):D)+1=(k:D):=by
   have:(k-1)+1=k:=by omega
   exact_mod_cast this
 have ab:=aP b2
 rw[hcast]at ab
 have b4:0<Q ((k-1:ℕ):D):=by
   apply v
   have:(2:ℕ)<=k-1:=by omega
   have:(2:D)<=((k-1:ℕ):D):=by exact_mod_cast this
   linarith
 have b3:0<Q (k:D):=by linarith[ah hk]
 have b1:Q ((k-1:ℕ):D)<=Q (k:D):=by
   apply d (by positivity)
   linarith
 have aR:1/Q ((k-1:ℕ):D)-1/Q (k:D)=
     (Q (k:D)-Q ((k-1:ℕ):D))/
       (Q ((k-1:ℕ):D)*Q (k:D)):=by
   field_simp
 rw[aR]
 calc 1/((k:D)*(Q (k:D))^2)
     =(1/(k:D))/(Q (k:D)*Q (k:D)):=by ring
   _<=(Q (k:D)-Q ((k-1:ℕ):D))/
       (Q (k:D)*Q (k:D)):=
       Á ab (by positivity)
   _<=(Q (k:D)-Q ((k-1:ℕ):D))/
       (Q ((k-1:ℕ):D)*Q (k:D)):=
       div_le_div_of_nonneg_left (by linarith) (by positivity)
         (À b1 b3.le)
private lemma aX (g:ℕ->D) (a b:ℕ) (hab:a<=b):
   ∑k∈K a b,(g (k+1)-g k)=g (b+1)-g a:=by
 induction b with
 | zero=>
   have ha:a=0:=by omega
   subst ha
   simp
 | succ m ih=>
   rcases eq_or_lt_of_le hab with rfl | b1
   · simp
   · have aR:a<= m:=by omega
     have ab:K a (m+1)=insert (m+1) (K a m):=by
       ext x;simp only[R,ė];omega
     have hnot:m+1∉K a m:=by simp
     rw[ab,è hnot,ih aR]
     ring
private lemma ck (N:ℕ):
   ∑k∈P N,(if 3<=k then(1:D)/((k:D)*((k:D)+1))else 0)<=1/3:=by
 by_cases hN:N<=3
 · have hzero:∀k∈P N,
       (if 3<=k then(1:D)/((k:D)*((k:D)+1))else 0)=0:=by
     intro k hk
     simp only[ē]at hk
     simp[show¬(3<=k) by omega]
   rw[kD hzero]
   norm_num
 · have b2:3<N:=k3 hN
   have ab:∑k∈P N,(if 3<=k then(1:D)/((k:D)*((k:D)+1))else 0)=
       ∑k∈K 3 (N-1),((1:D)/(k:D)-1/((k:D)+1)):=by
     rw[←Ĺ]
     have aR:(P N).filter (fun k=>3<=k)=K 3 (N-1):=by
       ext k;simp only[c,ē,R];omega
     rw[aR]
     refine Ã rfl fun k hk=> ?_
     simp only[R]at hk
     have b5:(0:D)<k:=by exact_mod_cast(show 0<k by omega)
     field_simp;ring
   rw[ab]
   have b1:=aX (fun k:ℕ=>-(1:D)/(k:D)) 3 (N-1) (by omega)
   have heq:∑k∈K 3 (N-1),((1:D)/(k:D)-1/((k:D)+1))=
       ∑k∈K 3 (N-1),(-(1:D)/((k+1:ℕ):D)-(-(1:D)/(k:D))):=by
     refine Ã rfl fun k _=> ?_
     push_cast;ring
   rw[heq,b1]
   have b4:(0:D)<=1/(((N-1+1:ℕ):D)):=by positivity
   have h3:-(1:D)/((3:ℕ):D)=-(1/3):=by norm_num
   rw[h3]
   have b3:-(1:D)/((N-1+1:ℕ):D)=-(1/((N-1+1:ℕ):D)):=by ring
   linarith
private lemma dJ (N:ℕ):
   ∑k∈P N,(if 3<=k then(1:D)/((k:D)*(Q (k:D))^2)else 0)<=
     1/Q 2:=by
 by_cases hN:N<=3
 · have hzero:∀k∈P N,
       (if 3<=k then(1:D)/((k:D)*(Q (k:D))^2)else 0)=0:=by
     intro k hk
     simp only[ē]at hk
     simp[show¬(3<=k) by omega]
   rw[kD hzero]
   exact div_nonneg zero_le_one cE.le
 · have b2:3<N:=k3 hN
   rw[←Ĺ]
   have ab:(P N).filter (fun k=>3<=k)=K 3 (N-1):=by
     ext k;simp only[c,ē,R];omega
   rw[ab]
   calc∑k∈K 3 (N-1),(1:D)/((k:D)*(Q (k:D))^2)
       <=∑k∈K 3 (N-1),
           (1/Q ((k-1:ℕ):D)-1/Q (k:D)):=by
         refine Ë fun k hk=>dm (Finset.mem_Icc.mp hk).1
     _=∑k∈K 2 (N-2),
           (-(1/Q (((k+1:ℕ):D)))-(-(1/Q (k:D)))):=by
         refine iO (fun k _=>k-1) ?_ ?_ ?_ ?_
         · intro k hk;simp only[R]at hk⊢;omega
         · intro a ha b hb hab;simp only[R]at ha hb;omega
         · intro k hk;simp only[R]at hk
           exact⟨k+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
         · intro k hk
           simp only[R]at hk
           have aR:k-1+1=k:=by omega
           rw[aR];ring
     _=-(1/Q (((N-2+1:ℕ):D)))-(-(1/Q ((2:ℕ):D))):=
         aX (fun k:ℕ=>-(1/Q (k:D))) 2 (N-2) (by omega)
     _<=1/Q 2:=by
         have b1:0<Q (((N-2+1:ℕ):D)):=by
           apply v
           have:(2:ℕ)<=N-2+1:=by omega
           have:(2:D)<=((N-2+1:ℕ):D):=by exact_mod_cast this
           linarith
         have h1:0<=1/Q (((N-2+1:ℕ):D)):=by positivity
         have h2:((2:ℕ):D)=(2:D):=by norm_num
         rw[h2]
         linarith
private lemma en {x:D} (hx:0<x):Q x<=2*J x:=by
 have hs:0<J x:=Real.sqrt_pos.mpr hx
 have h1:=Õ hs
 have h2:Q x=2*Q (J x):=by
   conv_lhs=>rw[←Ğ hx.le]
   rw[ë]
   ring
 linarith
private lemma cf:
   X (fun x:D=>Q x/x) H (𝓝 0):=by
 refine squeeze_zero_norm' ?_ (show X (fun x:D=>2/J x) H (𝓝 0) from by
   simpa using tendsto_const_nhds.div_atTop jQ)
 filter_upwards[Â (1:D)]with x hx
 have ab:0<x:=by linarith
 have aR:0<=Q x:=î hx
 rw[Æ (div_nonneg aR ab.le)]
 calc Q x/x
     <=(2*J x)/x:=Á (en ab) ab.le
   _=2/J x:=by
       have hs:J x≠0:=(Real.sqrt_pos.mpr ab).ne'
       field_simp
       rw[Ğ ab.le]
private lemma ch:
   X (fun x:D=>Q x/J x) H (𝓝 0):=by
 have h:=cf.comp jQ
 have h2:X (fun x:D=>2*(Q (J x)/J x)) H (𝓝 0):=by
   simpa using h.const_mul 2
 refine h2.congr' ?_
 filter_upwards[ň (0:D)]with x hx
 have ab:Q x=2*Q (J x):=by
   conv_lhs=>rw[←Ğ hx.le]
   rw[ë];ring
 rw[ab];ring
private lemma aI:
   X (fun n:ℕ=>Q (n:D)) H H:=
 Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
private lemma c3:
   X (fun n:ℕ=>Q (Q (n:D))/Q (n:D)) H (𝓝 0):=
 cf.comp aI
private lemma dB:
   X (fun n:ℕ=>V (n-1)) H H:=by
 rw[tendsto_atTop_atTop]
 intro b
 refine⟨b*b+1,fun n hn=> ?_⟩
 exact Nat.le_sqrt.mpr (by omega)
private lemma bZ:
   X (fun n:ℕ=>Q ((V (n-1):ℕ):D)/Q (n:D))
     H (𝓝 (1/2:D)):=by
 have b7:X (fun _:ℕ=>(1/2:D)) H (𝓝 (1/2)):=tendsto_const_nhds
 have b6:X (fun n:ℕ=>1/2-Q 2/Q (n:D)) H (𝓝 (1/2)):=by
   have h0:X (fun n:ℕ=>Q 2/Q (n:D)) H (𝓝 0):=
     tendsto_const_nhds.div_atTop aI
   simpa using tendsto_const_nhds.sub h0
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b6 b7 ?_ ?_
 · filter_upwards[Â 10]with n hn
   set m:=V (n-1)with b1
   have aR:1<= m:=Nat.le_sqrt.mpr (by omega)
   have c0:n<=(m+1)*(m+1):=by
     have bR:n-1<(m+1)*(m+1):=by rw[b1];exact ű (n-1)
     omega
   have bd:m+1<=2*m:=by omega
   have b5:(n:D)<=(2*(m:D))^2:=by
     have:n<=(2*m)^2:=by nlinarith
     exact_mod_cast this
   have ab:0<Q (n:D):=by linarith[ah (show 3<=n by omega)]
   have b2:(0:D)< m:=by exact_mod_cast aR
   have b3:Q (n:D)<=2*(Q 2+Q (m:D)):=by
     calc Q (n:D)
         <=Q ((2*(m:D))^2):=d (by positivity) b5
       _=2*Q (2*(m:D)):=by rw[ë];ring
       _=2*(Q 2+Q (m:D)):=by
           rw[jo (by norm_num) b2.ne']
   rw[le_div_iff₀ ab]
   have:(1/2-Q 2/Q (n:D))*Q (n:D)=
       Q (n:D)/2-Q 2:=by field_simp
   linarith
 · filter_upwards[Â 10]with n hn
   set m:=V (n-1)with b1
   have aR:1<= m:=Nat.le_sqrt.mpr (by omega)
   have b4:(m:D)^2<=(n:D):=by
     have h1:m*m<=n:=(Ę (n-1)).trans (Ł n 1)
     have h2:m^2<=n:=by rw[sq];exact h1
     exact_mod_cast h2
   have ab:0<Q (n:D):=by linarith[ah (show 3<=n by omega)]
   have b2:(0:D)< m:=by exact_mod_cast aR
   have b3:2*Q (m:D)<=Q (n:D):=by
     calc 2*Q (m:D)
         =Q ((m:D)^2):=by rw[ë];ring
       _<=Q (n:D):=d (by positivity) b4
   rw[div_le_iff₀ ab]
   linarith
private lemma ee {C:D} (f4:0<=C)
   (b3:∀n:ℕ,3<=n->
     |a1 n-(n:D)/Q (n:D)| <=C*((n:D)/(Q (n:D))^2)):
   ∃M:D,X (fun N:ℕ=>av N-Q (Q (N:D))) H (𝓝 M):=by
 let E:ℕ->D:=fun k=>a1 k-(k:D)/Q (k:D)
 let δ:ℕ->D:=fun k=>
   1/(((k:D)+1)*Q (k:D))-
     (Q (Q ((k:D)+1))-Q (Q (k:D)))
 let g:ℕ->D:=fun k=>if 3<=k then δ k+E k/((k:D)*((k:D)+1))else 0
 let ab:ℕ->D:=fun k=>if 3<=k then(1:D)/((k:D)*((k:D)+1))else 0
 let aR:ℕ->D:=fun k=>if 3<=k then(1:D)/((k:D)*(Q (k:D))^2)else 0
 have f1:Summable ab:=
   summable_of_sum_range_le (fun k=>by dsimp [ab];split_ifs<;>positivity) ck
 have f2:Summable aR:=
   summable_of_sum_range_le (fun k=>by dsimp [aR];split_ifs<;>positivity) dJ
 have f3:Summable (fun k=>ab k+C*aR k):=f1.add (f2.mul_left C)
 have bd:Summable g:=by
   refine lJ f3 fun k=> ?_
   dsimp only[g,ab,aR]
   split_ifs with hk
   · have f7:(0:D)<k:=by exact_mod_cast(show 0<k by omega)
     have fb:(0:D)<(k:D)+1:=by positivity
     have f8:=d3 hk
     have hE:=b3 k hk
     have f5:|E k/((k:D)*((k:D)+1))| <=C*(1/((k:D)*(Q (k:D))^2)):=by
       rw[abs_div,abs_of_pos (by positivity:(0:D)<(k:D)*((k:D)+1))]
       calc|E k| /((k:D)*((k:D)+1))
           <=(C*((k:D)/(Q (k:D))^2))/((k:D)*((k:D)+1)):=
             Á hE (by positivity)
         _=C*(1/(((k:D)+1)*(Q (k:D))^2)):=by field_simp
         _<=C*(1/((k:D)*(Q (k:D))^2)):=by
             refine i ?_ f4
             apply div_le_div_of_nonneg_left zero_le_one
             · have:=ah hk;positivity
             · have:=ah hk;nlinarith
     rw[å]
     exact(abs_add_le _ _).trans (add_le_add f8 f5)
   · simp
 let c0:D:=1/2-a1 2/3-Q (Q 3)
 refine⟨c0+∑' k,g k, ?_⟩
 have b5:X (fun N:ℕ=>a1 N/(N:D)) H (𝓝 0):=by
   refine squeeze_zero_norm' ?_ (show X (fun N:ℕ=>(1+C)/Q (N:D)) H (𝓝 0) from
     tendsto_const_nhds.div_atTop aI)
   filter_upwards[Â 3]with N hN
   have b2:(0:D)<N:=by exact_mod_cast(show 0<N by omega)
   have f9:(1:D)<Q (N:D):=ah hN
   rw[Æ (div_nonneg (aY N) b2.le)]
   have fe:=(abs_le.mp (b3 N hN)).2
   have hbound:a1 N<=(1+C)*((N:D)/Q (N:D)):=by
     have fc:(N:D)/(Q (N:D))^2<=(N:D)/Q (N:D):=by
       apply div_le_div_of_nonneg_left b2.le (by linarith)
       nlinarith
     nlinarith
   calc a1 N/(N:D)
       <=((1+C)*((N:D)/Q (N:D)))/(N:D):=
         Á hbound b2.le
     _=(1+C)/Q (N:D):=by field_simp
 have b4:X (fun N:ℕ=>∑k∈P N,g k) H (𝓝 (∑' k,g k)):=
   bd.hasSum.tendsto_sum_nat
 have eR:X (fun N:ℕ=>
     c0+a1 N/(N:D)+∑k∈P N,g k)
     H (𝓝 (c0+∑' k,g k)):=by
   have hc:X (fun _:ℕ=>c0) H (𝓝 c0):=tendsto_const_nhds
   have h1:=(hc.add b5).add b4
   simpa only[add_zero]using h1
 refine eR.congr' ?_
 filter_upwards[Â 4]with N hN
 unfold av
 rw[cb (fun k:ℕ=>(1:D)/(k:D)) N (by omega)]
 rw[cD (fun k:ℕ=>(1:D)/(k:D)) N (by omega)]
 have bR:∑k∈P N,g k=
     ∑k∈K 3 (N-1),(δ k+E k/((k:D)*((k:D)+1))):=by
   dsimp only[g]
   rw[←Ĺ]
   have f0:(P N).filter (fun k=>3<=k)=K 3 (N-1):=by
     ext k;simp only[c,ē,R];omega
   rw[f0]
 rw[bR]
 have b6:∑k∈K 3 (N-1),a1 k*((1:D)/(k:D)-1/((k+1:ℕ):D))=
     (Q (Q (N:D))-Q (Q 3))+
       ∑k∈K 3 (N-1),(δ k+E k/((k:D)*((k:D)+1))):=by
   have b1:=aX (fun k:ℕ=>Q (Q (k:D))) 3 (N-1) (by omega)
   have f6:((N-1+1:ℕ):D)=(N:D):=by
     have:N-1+1=N:=by omega
     exact_mod_cast this
   rw[f6]at b1
   have b7:((3:ℕ):D)=(3:D):=by norm_num
   rw[b7]at b1
   rw[←b1,←à]
   refine Ã rfl fun k hk=> ?_
   simp only[R]at hk
   have f7:(0:D)<k:=by exact_mod_cast(show 0<k by omega)
   have fa:(0:D)<Q (k:D):=by linarith[ah hk.1]
   dsimp only[δ,E]
   push_cast
   field_simp
   ring
 rw[b6]
 dsimp only[c0]
 norm_num
 ring
private lemma aE {n k:ℕ} (_hn:100<=n) (hk:k<=V (n-1)) (aR:1<=k):
   Q (n:D)/2<=Q (n:D)-Q (k:D):=by
 have ab:(k:D)^2<=(n:D):=by
   have h1:k*k<=V (n-1)*V (n-1):=ä hk hk
   have h2:V (n-1)*V (n-1)<=n:=
     (Ę (n-1)).trans (Ł n 1)
   have h3:k^2<=n:=by rw[sq];exact h1.trans h2
   exact_mod_cast h3
 have b2:(0:D)<k:=by exact_mod_cast aR
 have b1:2*Q (k:D)<=Q (n:D):=by
   calc 2*Q (k:D)=Q ((k:D)^2):=by rw[ë];ring
     _<=Q (n:D):=d (by positivity) ab
 linarith
private lemma cw {n:ℕ} (hn:100<=n):
   ∑k∈K 4 (V (n-1)),(1:D)/((k:D)*Q (k:D))<=
     Q (Q (n:D)):=by
 set m:=V (n-1)
 have eR:4<= m:=Nat.le_sqrt.mpr (by omega)
 have b2:∀k∈K 4 m,
     (1:D)/((k:D)*Q (k:D))<=
       Q (Q (k:D))-Q (Q ((k-1:ℕ):D)):=by
   intro k hk
   simp only[R]at hk
   have b4:1<=k-1:=by omega
   have hcast:((k-1:ℕ):D)+1=(k:D):=by
     have:(k-1)+1=k:=by omega
     exact_mod_cast this
   have hd:=aP b4
   rw[hcast]at hd
   have c0:(1:D)<Q (k:D):=ah (by omega)
   have b7:(1:D)<Q ((k-1:ℕ):D):=ah (by omega)
   have ab:0<Q ((k-1:ℕ):D):=by linarith
   set δ:=Q (k:D)-Q ((k-1:ℕ):D)
   have bR:(0:D)<k:=by exact_mod_cast(show 0<k by omega)
   have b3:0<δ:=lt_of_lt_of_le (by positivity) hd
   have aR:Q (Q (k:D))-Q (Q ((k-1:ℕ):D))=
       Q (1+δ/Q ((k-1:ℕ):D)):=by
     rw[←Ď (by linarith) ab.ne']
     congr 1;field_simp[δ];ring
   rw[aR]
   have b1:(δ/Q ((k-1:ℕ):D))/(1+δ/Q ((k-1:ℕ):D))=
       δ/Q (k:D):=by
     have:Q ((k-1:ℕ):D)+δ=Q (k:D):=by dsimp [δ];ring
     field_simp;linarith
   calc(1:D)/((k:D)*Q (k:D))
       =(1/(k:D))/Q (k:D):=by rw[div_div]
     _<=δ/Q (k:D):=Á hd (by linarith)
     _=(δ/Q ((k-1:ℕ):D))/(1+δ/Q ((k-1:ℕ):D)):=b1.symm
     _<=Q (1+δ/Q ((k-1:ℕ):D)):=
         bA (div_pos b3 ab)
 calc∑k∈K 4 m,(1:D)/((k:D)*Q (k:D))
     <=∑k∈K 4 m,
         (Q (Q (k:D))-Q (Q ((k-1:ℕ):D))):=
       Ë b2
   _=∑k∈K 3 (m-1),
         (Q (Q (((k+1:ℕ):D)))-Q (Q (k:D))):=by
       refine iO (fun k _=>k-1) ?_ ?_ ?_ ?_
       · intro k hk;simp only[R]at hk⊢;omega
       · intro a ha b hb hab;simp only[R]at ha hb;omega
       · intro k hk;simp only[R]at hk
         exact⟨k+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
       · intro k hk;simp only[R]at hk
         have:k-1+1=k:=by omega
         rw[this]
   _=Q (Q (((m-1+1:ℕ):D)))-Q (Q ((3:ℕ):D)):=
       aX (fun k:ℕ=>Q (Q (k:D))) 3 (m-1) (by omega)
   _<=Q (Q (n:D)):=by
       have b5:m-1+1=m:=by omega
       rw[b5]
       have bd:0<=Q (Q ((3:ℕ):D)):=by
         apply î
         have:=bh;norm_num;linarith
       have b6:(m:D)<=(n:D):=by
         have:m<=n:=(jO (n-1)).trans (Ł n 1)
         exact_mod_cast this
       have aR:Q (Q (m:D))<=Q (Q (n:D)):=by
         apply d (by linarith[ah (show 3<= m by omega)])
         exact d (by positivity) b6
       linarith
private noncomputable def a2 (n k:ℕ):D:=
 Q (k:D)/((k:D)*(Q (n:D)-Q (k:D)))
private noncomputable def a6 (k:ℕ):D:=(k:D)/Q (k:D)
private noncomputable def ak (n k:ℕ):D:=
 -Q (Q (n:D)-Q (k:D))
private lemma eg {C:D} (eR:0<=C)
   (bd:∀n:ℕ,3<=n->
     |a1 n-(n:D)/Q (n:D)| <=C*((n:D)/(Q (n:D))^2))
   {n:ℕ} (hn:100<=n):
   let m:=V (n-1)
   |a2 n 2-a1 2*a2 n 3+a6 3*a2 n 3+(a1 m-a6 m)*a2 n m| <=
     (6+4*C)/Q (n:D):=by
 intro m
 have fi:9<= m:=Nat.le_sqrt.mpr (by omega)
 have b2:(0:D)<Q (n:D):=by linarith[ah (show 3<=n by omega)]
 have f3:Q (n:D)/2<=Q (n:D)-Q (m:D):=
   aE hn le_rfl (by omega)
 have b6:Q (n:D)/2<=Q (n:D)-Q 3:=by
   have:=aE hn (show 3<= m by omega) (by omega)
   norm_num at this;exact this
 have f2:Q (n:D)/2<=Q (n:D)-Q 2:=by
   have:=aE hn (show 2<= m by omega) (by omega)
   norm_num at this;exact this
 have ff:|a2 n 2| <=1/Q (n:D):=by
   have fe:0<Q (n:D)-Q 2:=by linarith
   have aR:0<=a2 n 2:=by
     unfold a2;norm_num;exact div_nonneg cE.le (by linarith)
   rw[abs_of_nonneg aR]
   unfold a2
   have c0:((2:ℕ):D)=(2:D):=by norm_num
   rw[c0]
   have b4:Q 2<=1:=by
     have:=Õ (show(0:D)<2 by norm_num);linarith
   calc Q 2/(2*(Q (n:D)-Q 2))
       <=1/(2*(Q (n:D)/2)):=
         div_le_div₀ zero_le_one b4 (by positivity) (by linarith)
     _=1/Q (n:D):=by ring
 have fh:|a1 2*a2 n 3| <=2/Q (n:D):=by
   have bR:a1 2=1:=by
     unfold a1
     have:e 2=1:=by decide
     rw[this];norm_num
   rw[bR,one_mul]
   have b3:0<Q (n:D)-Q 3:=by linarith
   have ab:((3:ℕ):D)=(3:D):=by norm_num
   have aR:0<=a2 n 3:=by
     unfold a2;rw[ab];exact div_nonneg (by linarith[bh]) (by positivity)
   rw[abs_of_nonneg aR]
   unfold a2;rw[ab]
   have b5:Q 3<=2:=by
     have:=Õ (show(0:D)<3 by norm_num);linarith
   calc Q 3/(3*(Q (n:D)-Q 3))
       <=2/(3*(Q (n:D)/2)):=
         div_le_div₀ (by norm_num) b5 (by positivity) (by linarith)
     _<=2/Q (n:D):=by
         apply div_le_div_of_nonneg_left (by norm_num) b2;linarith
 have fc:|a6 3*a2 n 3| <=2/Q (n:D):=by
   have ab:((3:ℕ):D)=(3:D):=by norm_num
   have f9:Q 3≠0:=(by linarith[bh]:(0:D)<_).ne'
   have heq:a6 3*a2 n 3=1/(Q (n:D)-Q 3):=by
     unfold a6 a2;rw[ab];field_simp
   have b3:0<Q (n:D)-Q 3:=by linarith
   rw[heq,abs_of_pos (div_pos one_pos b3)]
   calc 1/(Q (n:D)-Q 3)
       <=1/(Q (n:D)/2):=
         div_le_div_of_nonneg_left zero_le_one (by positivity) b6
     _=2/Q (n:D):=by ring
 have fb:|(a1 m-a6 m)*a2 n m| <=2*C/Q (n:D):=by
   have b7:=bd m (by omega)
   have f1:(0:D)< m:=by exact_mod_cast(show 0< m by omega)
   have fa:(1:D)<Q (m:D):=ah (by omega)
   have f0:0<Q (n:D)-Q (m:D):=by linarith
   have b1:0<=a2 n m:=by
     unfold a2;exact div_nonneg (by linarith) (mul_nonneg f1.le f0.le)
   rw[abs_mul,abs_of_nonneg b1]
   calc|a1 m-a6 m| *a2 n m
       <=(C*((m:D)/(Q (m:D))^2))*
           (Q (m:D)/((m:D)*(Q (n:D)-Q (m:D)))):=
         À b7 b1
     _=C/(Q (m:D)*(Q (n:D)-Q (m:D))):=by
         have f4:Q (m:D)≠0:=by linarith
         field_simp
     _<=C/(1*(Q (n:D)/2)):=by
         apply div_le_div_of_nonneg_left eR (by positivity)
         nlinarith
     _=2*C/Q (n:D):=by ring
 have f6:=abs_add_le (a2 n 2-a1 2*a2 n 3+a6 3*a2 n 3)
   ((a1 m-a6 m)*a2 n m)
 have f7:=abs_add_le (a2 n 2-a1 2*a2 n 3) (a6 3*a2 n 3)
 have f8:=abs_sub (a2 n 2) (a1 2*a2 n 3)
 have f5:1/Q (n:D)+2/Q (n:D)+2/Q (n:D)+
     2*C/Q (n:D)<=(6+4*C)/Q (n:D):=by
   rw[show 1/Q (n:D)+2/Q (n:D)+2/Q (n:D)+
     2*C/Q (n:D)=(5+2*C)/Q (n:D) by ring]
   exact Á (by linarith) b2.le
 linarith
private lemma eh {n:ℕ} (hn:100<=n):
   let m:=V (n-1)
   |∑k∈K 4 m,((a6 k-a6 (k-1))-1/Q (k:D))*a2 n k| <=
     4*(Q (Q (n:D))/Q (n:D)):=by
 intro m
 have f7:(0:D)<Q (n:D):=by linarith[ah (show 3<=n by omega)]
 calc|∑k∈K 4 m,((a6 k-a6 (k-1))-1/Q (k:D))*a2 n k|
     <=∑k∈K 4 m,|((a6 k-a6 (k-1))-1/Q (k:D))*a2 n k| :=
       Š _ _
   _<=∑k∈K 4 m,(4/Q (n:D))*((1:D)/((k:D)*Q (k:D))):=by
       refine Ë fun k hk=> ?_
       simp only[R]at hk
       have b2:(0:D)<k:=by exact_mod_cast(show 0<k by omega)
       have ab:1<=k-1:=by omega
       have b1:(0:D)<((k-1:ℕ):D):=by exact_mod_cast ab
       have hcast:((k-1:ℕ):D)+1=(k:D):=by
         have:(k-1)+1=k:=by omega
         exact_mod_cast this
       have f8:(1:D)<Q (k:D):=ah (by omega)
       have f6:(1:D)<Q ((k-1:ℕ):D):=ah (by omega)
       have c0:=aE hn hk.2 (by omega)
       have f3:0<Q (n:D)-Q (k:D):=by linarith
       have b6:(a6 k-a6 (k-1))-1/Q (k:D)=
           -(((k-1:ℕ):D)*(Q (k:D)-Q ((k-1:ℕ):D))/
             (Q ((k-1:ℕ):D)*Q (k:D))):=by
         unfold a6
         have aR:Q (k:D)≠0:=by linarith
         have b7:Q ((k-1:ℕ):D)≠0:=by linarith
         have eR:(k:D)=((k-1:ℕ):D)+1:=hcast.symm
         field_simp[aR,b7]
         rw[eR];ring
       have b4:Q (k:D)-Q ((k-1:ℕ):D)<=1/((k-1:ℕ):D):=by
         rw[←hcast];exact bf ab
       have b3:0<=Q (k:D)-Q ((k-1:ℕ):D):=by
         have:=aP ab
         rw[hcast]at this;linarith[show(0:D)<1/k by positivity]
       have bd:((k-1:ℕ):D)*(Q (k:D)-Q ((k-1:ℕ):D))<=1:=by
         calc((k-1:ℕ):D)*(Q (k:D)-Q ((k-1:ℕ):D))
             <=((k-1:ℕ):D)*(1/((k-1:ℕ):D)):=
               i b4 b1.le
           _=1:=by field_simp
       have f5:Q (k:D)<=2*Q ((k-1:ℕ):D):=by
         have f4:(k:D)<=((k-1:ℕ):D)^2:=by
           obtain⟨j,rfl⟩:∃j,k=j+4:=⟨k-4,by omega⟩
           have:j+4<=(j+3)^2:=by nlinarith
           have f2:j+4-1=j+3:=by omega
           rw[f2];exact_mod_cast this
         calc Q (k:D)
             <=Q (((k-1:ℕ):D)^2):=d b2 f4
           _=2*Q ((k-1:ℕ):D):=by rw[ë];ring
       have f1:0<=a2 n k:=by
         unfold a2;exact div_nonneg (by linarith) (mul_nonneg b2.le f3.le)
       have bR:0<=((k-1:ℕ):D)*(Q (k:D)-Q ((k-1:ℕ):D))/
           (Q ((k-1:ℕ):D)*Q (k:D)):=
         div_nonneg (mul_nonneg b1.le b3) (mul_nonneg (by linarith) (by linarith))
       rw[abs_mul,b6,abs_neg,abs_of_nonneg bR,abs_of_nonneg f1]
       unfold a2
       have f0:((k-1:ℕ):D)*(Q (k:D)-Q ((k-1:ℕ):D))/
           (Q ((k-1:ℕ):D)*Q (k:D))*
           (Q (k:D)/((k:D)*(Q (n:D)-Q (k:D))))=
           (((k-1:ℕ):D)*(Q (k:D)-Q ((k-1:ℕ):D)))/
             ((k:D)*Q ((k-1:ℕ):D)*(Q (n:D)-Q (k:D))):=by
         have aR:Q (k:D)≠0:=by linarith
         field_simp
       rw[f0]
       calc(((k-1:ℕ):D)*(Q (k:D)-Q ((k-1:ℕ):D)))/
             ((k:D)*Q ((k-1:ℕ):D)*(Q (n:D)-Q (k:D)))
           <=1/((k:D)*(Q (k:D)/2)*(Q (n:D)/2)):=by
             have b5:0<(k:D)*(Q (k:D)/2)*(Q (n:D)/2):=by
               have:0<Q (k:D)/2:=by linarith
               positivity
             apply div_le_div₀ zero_le_one bd b5
             have h1:(k:D)*(Q (k:D)/2)<=(k:D)*Q ((k-1:ℕ):D):=by
               nlinarith
             exact mul_le_mul h1 c0 (by positivity) (by nlinarith)
         _=(4/Q (n:D))*(1/((k:D)*Q (k:D))):=by ring
   _=(4/Q (n:D))*∑k∈K 4 m,(1:D)/((k:D)*Q (k:D)):=by
       rw[←ā]
   _<=(4/Q (n:D))*Q (Q (n:D)):=
       i (cw hn) (by positivity)
   _=4*(Q (Q (n:D))/Q (n:D)):=by ring
private lemma ei {n:ℕ} (hn:100<=n):
   let m:=V (n-1)
   |∑k∈K 4 m,
     (1/((k:D)*(Q (n:D)-Q (k:D)))-(ak n k-ak n (k-1)))| <=
     4/Q (n:D):=by
 intro m
 have f1:(1:D)<Q (n:D):=ah (by omega)
 have f0:(0:D)<Q (n:D):=by linarith
 calc|∑k∈K 4 m,
       (1/((k:D)*(Q (n:D)-Q (k:D)))-(ak n k-ak n (k-1)))|
     <=∑k∈K 4 m,
       |1/((k:D)*(Q (n:D)-Q (k:D)))-(ak n k-ak n (k-1))| :=
       Š _ _
   _<=∑k∈K 4 m,
       (4/Q (n:D))*(1/(((k-1:ℕ):D)*(k:D))):=by
       refine Ë fun k hk=> ?_
       simp only[R]at hk
       have ab:1<=k-1:=by omega
       have hcast:((k-1:ℕ):D)+1=(k:D):=by
         have:(k-1)+1=k:=by omega
         exact_mod_cast this
       have b3:(0:D)<k:=by exact_mod_cast(show 0<k by omega)
       have eR:(0:D)<((k-1:ℕ):D):=by exact_mod_cast ab
       have b5:=aE hn hk.2 (by omega)
       have b2:1/(k:D)<=Q (k:D)-Q ((k-1:ℕ):D):=by
         have:=aP ab;rwa[hcast]at this
       have b1:Q (k:D)-Q ((k-1:ℕ):D)<=1/((k-1:ℕ):D):=by
         rw[←hcast];exact bf ab
       set δ:=Q (k:D)-Q ((k-1:ℕ):D)
       set L:=Q (n:D)-Q (k:D)
       have f2:0<δ:=lt_of_lt_of_le (by positivity) b2
       have aR:0<L:=by linarith
       have b4:ak n k-ak n (k-1)=Q (1+δ/L):=by
         unfold ak
         rw[show-Q L- -Q (Q (n:D)-Q ((k-1:ℕ):D))=
           Q (Q (n:D)-Q ((k-1:ℕ):D))-Q L by ring]
         rw[←Ď (by linarith) aR.ne']
         congr 1;field_simp[δ,L];ring
       rw[b4,abs_le]
       constructor
       · have f5:Q (1+δ/L)<=1/(((k-1:ℕ):D)*L):=by
           calc Q (1+δ/L)
               <=δ/L:=cA (by positivity)
             _<=(1/((k-1:ℕ):D))/L:=Á b1 aR.le
             _=1/(((k-1:ℕ):D)*L):=by rw[div_div]
         have b7:1/(((k-1:ℕ):D)*L)-1/((k:D)*L)=
             1/(((k-1:ℕ):D)*(k:D)*L):=by
           have c0:(k:D)=((k-1:ℕ):D)+1:=hcast.symm
           field_simp[eR.ne',b3.ne',aR.ne'];rw[c0];ring
         have hbound:1/(((k-1:ℕ):D)*(k:D)*L)<=
             (4/Q (n:D))*(1/(((k-1:ℕ):D)*(k:D))):=by
           rw[show(4/Q (n:D))*(1/(((k-1:ℕ):D)*(k:D)))=
             1/(((k-1:ℕ):D)*(k:D)*(Q (n:D)/4)) by ring]
           apply div_le_div_of_nonneg_left zero_le_one (by positivity)
           have:Q (n:D)/4<=L:=by linarith
           exact i this (by positivity)
         linarith
       · have f3:1/((k:D)*(L+δ))<=Q (1+δ/L):=by
           have bR:(δ/L)/(1+δ/L)=δ/(L+δ):=by field_simp
           calc 1/((k:D)*(L+δ))
               =(1/(k:D))/(L+δ):=by rw[div_div]
             _<=δ/(L+δ):=Á b2 (by positivity)
             _=(δ/L)/(1+δ/L):=bR.symm
             _<=Q (1+δ/L):=bA (by positivity)
         have b7:1/((k:D)*L)-1/((k:D)*(L+δ))=
             δ/((k:D)*L*(L+δ)):=by
           field_simp;ring
         have hbound:δ/((k:D)*L*(L+δ))<=
             (4/Q (n:D))*(1/(((k-1:ℕ):D)*(k:D))):=by
           calc δ/((k:D)*L*(L+δ))
               <=(1/((k-1:ℕ):D))/((k:D)*(Q (n:D)/2)*(Q (n:D)/2)):=by
                 apply div_le_div₀ (by positivity) b1 (by positivity)
                 have h1:(k:D)*(Q (n:D)/2)<=(k:D)*L:=
                  i b5 b3.le
                 exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
             _=(4/(Q (n:D))^2)*(1/(((k-1:ℕ):D)*(k:D))):=by ring
             _<=(4/Q (n:D))*(1/(((k-1:ℕ):D)*(k:D))):=by
                 apply À _ (by positivity)
                 apply div_le_div_of_nonneg_left (by norm_num) f0
                 nlinarith
         linarith
   _=(4/Q (n:D))*∑k∈K 4 m,(1:D)/(((k-1:ℕ):D)*(k:D)):=by
       rw[←ā]
   _<=(4/Q (n:D))*1:=by
       refine i ?_ (by positivity)
       have f4:4<= m:=Nat.le_sqrt.mpr (by omega)
       have b6:∑k∈K 4 m,(1:D)/(((k-1:ℕ):D)*(k:D))=
           ∑k∈P m,(if 3<=k then(1:D)/((k:D)*((k:D)+1))else 0):=by
         rw[←Ĺ]
         have bd:(P m).filter (fun k=>3<=k)=K 3 (m-1):=by
           ext k;simp only[c,ē,R];omega
         rw[bd]
         refine iO (fun k _=>k-1) ?_ ?_ ?_ ?_
         · intro k hk;simp only[R]at hk⊢;omega
         · intro x hx y hy f6;simp only[R]at hx hy;omega
         · intro k hk;simp only[R]at hk
           exact⟨k+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
         · intro k hk;simp only[R]at hk
           have hcast:((k-1:ℕ):D)+1=(k:D):=by
             have:(k-1)+1=k:=by omega
             exact_mod_cast this
           rw[hcast]
       rw[b6]
       exact(ck m).trans (by norm_num)
   _=4/Q (n:D):=by ring
private lemma ej {C:D} (f8:0<=C)
   (f4:∀n:ℕ,3<=n->
     |a1 n-(n:D)/Q (n:D)| <=C*((n:D)/(Q (n:D))^2))
   {n:ℕ} (hn:100<=n):
   let m:=V (n-1)
   |∑k∈K 3 (m-1),(a1 k-a6 k)*(a2 n k-a2 n (k+1))| <=
     (12*C)*(Q (Q (n:D))/Q (n:D)):=by
 intro m
 have fc:9<= m:=Nat.le_sqrt.mpr (by omega)
 have b6:(0:D)<Q (n:D):=by linarith[ah (show 3<=n by omega)]
 have f3:∀k∈K 3 (m-1),
     |(a1 k-a6 k)*(a2 n k-a2 n (k+1))| <=
       (12*C/Q (n:D))*(1/(((k+1:ℕ):D)*Q (((k+1:ℕ):D)))):=by
   intro k hk
   simp only[R]at hk
   have f9:(0:D)<k:=by exact_mod_cast(show 0<k by omega)
   have fa:(0:D)<(k:D)+1:=by positivity
   have fb:(1:D)<Q (k:D):=ah hk.1
   have f7:(1:D)<Q (((k+1:ℕ):D)):=ah (by omega)
   have b5:=aE (k:=k) hn (by omega) (by omega)
   have f0:=aE (k:=k+1) hn (by omega) (by omega)
   have eR:|a2 n k-a2 n (k+1)| <=
       6*Q (k:D)/((k:D)*((k:D)+1)*Q (n:D)):=by
     set gk:=Q (k:D)/(Q (n:D)-Q (k:D))
     set ab:=Q (((k+1:ℕ):D))/(Q (n:D)-Q (((k+1:ℕ):D)))
     have b4:Q (n:D)-Q (k:D)≠0:=by linarith
     have aR:Q (n:D)-Q (((k+1:ℕ):D))≠0:=by linarith
     have c0:a2 n k-a2 n (k+1)=
         gk/((k:D)*((k:D)+1))-(ab-gk)/((k:D)+1):=by
       unfold a2
       have b1:((k+1:ℕ):D)=(k:D)+1:=by push_cast;rfl
       dsimp only[gk,ab]
       rw[b1]at aR⊢
       field_simp[b4,aR]
       ring
     have b3:0<=gk/\gk<=2*Q (k:D)/Q (n:D):=by
       constructor
       · dsimp only[gk];exact div_nonneg (by linarith) (by linarith)
       · dsimp only[gk]
         calc Q (k:D)/(Q (n:D)-Q (k:D))
             <=Q (k:D)/(Q (n:D)/2):=
               div_le_div_of_nonneg_left (by linarith) (by positivity) b5
           _=2*Q (k:D)/Q (n:D):=by ring
     have f2:ab-gk=
         Q (n:D)*(Q (((k+1:ℕ):D))-Q (k:D))/
           ((Q (n:D)-Q (((k+1:ℕ):D)))*
             (Q (n:D)-Q (k:D))):=by
       dsimp only[gk,ab]
       field_simp[b4,aR]
       ring
     have bR:Q (((k+1:ℕ):D))-Q (k:D)<=1/(k:D):=by
       push_cast;exact bf (by omega)
     have f1:0<=Q (((k+1:ℕ):D))-Q (k:D):=by
       push_cast
       linarith[aP (show 1<=k by omega),
         show(0:D)<1/((k:D)+1) by positivity]
     have b2:0<=ab-gk/\ab-gk<=4/((k:D)*Q (n:D)):=by
       rw[f2]
       constructor
       · exact div_nonneg (mul_nonneg b6.le f1) (mul_nonneg (by linarith) (by linarith))
       · calc Q (n:D)*(Q (((k+1:ℕ):D))-Q (k:D))/
               ((Q (n:D)-Q (((k+1:ℕ):D)))*
                 (Q (n:D)-Q (k:D)))
             <=Q (n:D)*(1/(k:D))/
                 ((Q (n:D)/2)*(Q (n:D)/2)):=by
               apply div_le_div₀ (by positivity)
                 (i bR b6.le) (by positivity)
                 (mul_le_mul f0 b5 (by positivity) (by linarith))
           _=4/((k:D)*Q (n:D)):=by field_simp;ring
     rw[c0]
     calc|gk/((k:D)*((k:D)+1))-(ab-gk)/((k:D)+1)|
         <=|gk/((k:D)*((k:D)+1))| +|(ab-gk)/((k:D)+1)| :=abs_sub _ _
       _=gk/((k:D)*((k:D)+1))+(ab-gk)/((k:D)+1):=by
           rw[abs_of_nonneg (div_nonneg b3.1 (by positivity)),
             abs_of_nonneg (div_nonneg b2.1 (by positivity))]
       _<=(2*Q (k:D)/Q (n:D))/((k:D)*((k:D)+1))+
             (4/((k:D)*Q (n:D)))/((k:D)+1):=
           add_le_add (Á b3.2 (by positivity))
             (Á b2.2 (by positivity))
       _=(2*Q (k:D)+4)/((k:D)*((k:D)+1)*Q (n:D)):=by
           field_simp
       _<=(6*Q (k:D))/((k:D)*((k:D)+1)*Q (n:D)):=
           Á (by linarith) (by positivity)
   have b7:Q (((k+1:ℕ):D))<=2*Q (k:D):=by
     have f5:(((k+1:ℕ):D))<=(k:D)^2:=by
       have:k+1<=k^2:=by nlinarith[hk.1]
       exact_mod_cast this
     calc Q (((k+1:ℕ):D))
         <=Q ((k:D)^2):=d (by positivity) f5
       _=2*Q (k:D):=by rw[ë];ring
   rw[abs_mul]
   calc|a1 k-a6 k| *|a2 n k-a2 n (k+1)|
       <=(C*((k:D)/(Q (k:D))^2))*
           (6*Q (k:D)/((k:D)*((k:D)+1)*Q (n:D))):=
         mul_le_mul (f4 k hk.1) eR (abs_nonneg _) (by positivity)
     _=(6*C/Q (n:D))*(1/(((k:D)+1)*Q (k:D))):=by
         have f6:Q (k:D)≠0:=by linarith
         field_simp
     _<=(12*C/Q (n:D))*
           (1/(((k+1:ℕ):D)*Q (((k+1:ℕ):D)))):=by
         rw[show(12*C/Q (n:D))*(1/(((k+1:ℕ):D)*Q (((k+1:ℕ):D))))=
           (6*C/Q (n:D))*(1/(((k+1:ℕ):D)*(Q (((k+1:ℕ):D))/2))) by ring]
         refine i ?_ (by positivity)
         have bd:0<((k+1:ℕ):D)*(Q (((k+1:ℕ):D))/2):=by
           have:0<Q (((k+1:ℕ):D))/2:=by linarith
           positivity
         apply div_le_div_of_nonneg_left zero_le_one bd
         have b1:((k+1:ℕ):D)=(k:D)+1:=by push_cast;rfl
         rw[b1]at b7⊢
         nlinarith
 calc|∑k∈K 3 (m-1),(a1 k-a6 k)*(a2 n k-a2 n (k+1))|
     <=∑k∈K 3 (m-1),|(a1 k-a6 k)*(a2 n k-a2 n (k+1))| :=
       Š _ _
   _<=∑k∈K 3 (m-1),
         (12*C/Q (n:D))*(1/(((k+1:ℕ):D)*Q (((k+1:ℕ):D)))):=
       Ë f3
   _=(12*C/Q (n:D))*
         ∑k∈K 3 (m-1),(1:D)/(((k+1:ℕ):D)*Q (((k+1:ℕ):D))):=by
       rw[←ā]
   _=(12*C/Q (n:D))*
         ∑j∈K 4 m,(1:D)/((j:D)*Q (j:D)):=by
       congr 1
       refine iO (fun k _=>k+1) ?_ ?_ ?_ ?_
       · intro k hk;simp only[R]at hk⊢;omega
       · intro x hx y hy fe;omega
       · intro j hj;simp only[R]at hj
         exact⟨j-1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
       · intro k _;rfl
   _<=(12*C/Q (n:D))*Q (Q (n:D)):=
       i (cw hn) (by positivity)
   _=(12*C)*(Q (Q (n:D))/Q (n:D)):=by ring
private lemma d0 {C:D} (b1:0<=C)
   (ab:∀n:ℕ,3<=n->
     |a1 n-(n:D)/Q (n:D)| <=C*((n:D)/(Q (n:D))^2)):
   X (fun n:ℕ=>
       ∑p∈(K 1 (V (n-1))).filter o,a2 n p)
     H (𝓝 (Q 2)):=by
 have b2:X (fun n:ℕ=>
     Q ((Q (n:D)-Q 3)/
       (Q (n:D)-Q ((V (n-1):ℕ):D)))) H (𝓝 (Q 2)):=by
   have f2:X (fun n:ℕ=>1-Q 3/Q (n:D)) H (𝓝 1):=by
     simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop aI)
   have c0:X (fun n:ℕ=>
       1-Q ((V (n-1):ℕ):D)/Q (n:D)) H (𝓝 (1/2)):=by
     have:=(tendsto_const_nhds (x:=(1:D))).sub bZ
     convert this using 1;norm_num
   have bR:X (fun n:ℕ=>
       (Q (n:D)-Q 3)/
         (Q (n:D)-Q ((V (n-1):ℕ):D))) H (𝓝 2):=by
     have hdiv:X (fun n:ℕ=>
         (1-Q 3/Q (n:D))/
           (1-Q ((V (n-1):ℕ):D)/Q (n:D)))
         H (𝓝 (1/(1/2:D))):=
       f2.div c0 (by norm_num)
     have bd:X (fun n:ℕ=>
         (1-Q 3/Q (n:D))/
           (1-Q ((V (n-1):ℕ):D)/Q (n:D))) H (𝓝 2):=by
       convert hdiv using 1;norm_num
     refine bd.congr' ?_
     filter_upwards[Â 100]with n hn
     have f1:(Q (n:D))≠0:=
       (by linarith[ah (show 3<=n by omega)]:(0:D)<_).ne'
     field_simp
   exact(iW (by norm_num)).tendsto.comp bR
 suffices hdiff:X (fun n:ℕ=>
     (∑p∈(K 1 (V (n-1))).filter o,a2 n p)-
       Q ((Q (n:D)-Q 3)/
         (Q (n:D)-Q ((V (n-1):ℕ):D)))) H (𝓝 0) by
   have:=hdiff.add b2
   simpa[sub_add_cancel]using this
 have hzero:X (fun n:ℕ=>
     (10+4*C)/Q (n:D)+
       (4+12*C)*(Q (Q (n:D))/Q (n:D))) H (𝓝 0):=by
   have h1:X (fun n:ℕ=>(10+4*C)/Q (n:D)) H (𝓝 0):=
     tendsto_const_nhds.div_atTop aI
   have h2:X (fun n:ℕ=>
       (4+12*C)*(Q (Q (n:D))/Q (n:D))) H (𝓝 0):=by
     simpa using c3.const_mul (4+12*C)
   simpa using h1.add h2
 refine squeeze_zero_norm' ?_ hzero
 filter_upwards[Â 100]with n hn
 set m:=V (n-1)
 have fp:9<= m:=Nat.le_sqrt.mpr (by omega)
 have f1:(0:D)<Q (n:D):=by linarith[ah (show 3<=n by omega)]
 have fb:Q (n:D)/2<=Q (n:D)-Q (m:D):=
   aE hn le_rfl (by omega)
 have fa:Q (n:D)/2<=Q (n:D)-Q 3:=by
   have:=aE hn (show 3<= m by omega) (by omega)
   norm_num at this;exact this
 rw[cb (a2 n) m (by omega)]
 rw[cD (a2 n) m (by omega)]
 have b3:∑k∈K 3 (m-1),a1 k*(a2 n k-a2 n (k+1))=
     (∑k∈K 3 (m-1),a6 k*(a2 n k-a2 n (k+1)))+
       (∑k∈K 3 (m-1),(a1 k-a6 k)*(a2 n k-a2 n (k+1))):=by
   rw[←à]
   refine Ã rfl fun k _=>by ring
 rw[b3]
 have b4:∑k∈K 3 (m-1),a6 k*(a2 n k-a2 n (k+1))=
     a6 3*a2 n 3-a6 m*a2 n m+
       ∑k∈K 4 m,(a6 k-a6 (k-1))*a2 n k:=by
   have eR:∀N:ℕ,4<=N->
       ∑k∈K 3 (N-1),a6 k*(a2 n k-a2 n (k+1))=
         a6 3*a2 n 3-a6 N*a2 n N+
           ∑k∈K 4 N,(a6 k-a6 (k-1))*a2 n k:=by
     intro N hN
     induction N with
     | zero=>omega
     | succ r ih=>
       rcases eq_or_lt_of_le hN with h4 | fo
       · have hr:r=3:=by omega
         subst hr;simp;ring
       · have f6:4<=r:=by omega
         have aR:r+1-1=r:=by omega
         have f7:K 3 r=insert r (K 3 (r-1)):=by
           ext x;simp only[R,ė];omega
         have f4:r∉K 3 (r-1):=by simp;omega
         have f8:K 4 (r+1)=insert (r+1) (K 4 r):=by
           ext x;simp only[R,ė];omega
         have f5:r+1∉K 4 r:=by simp
         rw[aR,f7,è f4,ih f6,f8,è f5,aR]
         ring
   exact eR m (by omega)
 rw[b4]
 have b7:Q ((Q (n:D)-Q 3)/
       (Q (n:D)-Q (m:D)))=
     ∑k∈K 4 m,(ak n k-ak n (k-1)):=by
   have h1:=aX (ak n) 3 (m-1) (by omega)
   have b6:∑k∈K 4 m,(ak n k-ak n (k-1))=
       ∑k∈K 3 (m-1),(ak n (k+1)-ak n k):=by
     refine iO (fun k _=>k-1) ?_ ?_ ?_ ?_
     · intro k hk;simp only[R]at hk⊢;omega
     · intro x hx y hy fq;simp only[R]at hx hy;omega
     · intro k hk;simp only[R]at hk
       exact⟨k+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
     · intro k hk;simp only[R]at hk
       have:k-1+1=k:=by omega
       rw[this]
   rw[b6,h1]
   have f3:m-1+1=m:=by omega
   rw[f3]
   unfold ak
   rw[Ď (by linarith) (by linarith)]
   norm_num;ring
 rw[b7]
 have f9:
     (∑k∈K 4 m,(a6 k-a6 (k-1))*a2 n k)-
       ∑k∈K 4 m,(ak n k-ak n (k-1))=
     (∑k∈K 4 m,((a6 k-a6 (k-1))-1/Q (k:D))*a2 n k)+
       ∑k∈K 4 m,
         (1/((k:D)*(Q (n:D)-Q (k:D)))-(ak n k-ak n (k-1))):=by
   rw[←ĺ,←à]
   refine Ã rfl fun k hk=> ?_
   simp only[R]at hk
   have f0:Q (k:D)≠0:=
     (by linarith[ah (show 3<=k by omega)]:(0:D)<_).ne'
   unfold a2
   field_simp[f0]
   ring
 have b5:
     a2 n 2+(a1 m*a2 n m-a1 2*a2 n 3+
       (a6 3*a2 n 3-a6 m*a2 n m+
         ∑k∈K 4 m,(a6 k-a6 (k-1))*a2 n k+
         ∑k∈K 3 (m-1),(a1 k-a6 k)*(a2 n k-a2 n (k+1))))-
       ∑k∈K 4 m,(ak n k-ak n (k-1))=
     (a2 n 2-a1 2*a2 n 3+a6 3*a2 n 3+(a1 m-a6 m)*a2 n m)+
       (∑k∈K 4 m,((a6 k-a6 (k-1))-1/Q (k:D))*a2 n k)+
       (∑k∈K 4 m,
         (1/((k:D)*(Q (n:D)-Q (k:D)))-(ak n k-ak n (k-1))))+
       (∑k∈K 3 (m-1),(a1 k-a6 k)*(a2 n k-a2 n (k+1))):=by
   linarith
 rw[å,b5]
 have fj:=eg b1 ab hn
 have fk:=eh hn
 have fl:=ei hn
 have fm:=ej b1 ab hn
 have ff:=abs_add_le
   ((a2 n 2-a1 2*a2 n 3+a6 3*a2 n 3+(a1 m-a6 m)*a2 n m)+
     (∑k∈K 4 m,((a6 k-a6 (k-1))-1/Q (k:D))*a2 n k)+
     (∑k∈K 4 m,
       (1/((k:D)*(Q (n:D)-Q (k:D)))-(ak n k-ak n (k-1)))))
   (∑k∈K 3 (m-1),(a1 k-a6 k)*(a2 n k-a2 n (k+1)))
 have fh:=abs_add_le
   ((a2 n 2-a1 2*a2 n 3+a6 3*a2 n 3+(a1 m-a6 m)*a2 n m)+
     (∑k∈K 4 m,((a6 k-a6 (k-1))-1/Q (k:D))*a2 n k))
   (∑k∈K 4 m,
     (1/((k:D)*(Q (n:D)-Q (k:D)))-(ak n k-ak n (k-1))))
 have fi:=abs_add_le
   (a2 n 2-a1 2*a2 n 3+a6 3*a2 n 3+(a1 m-a6 m)*a2 n m)
   (∑k∈K 4 m,((a6 k-a6 (k-1))-1/Q (k:D))*a2 n k)
 have fc:(6+4*C)/Q (n:D)+4/Q (n:D)=
     (10+4*C)/Q (n:D):=by ring
 have fe:4*(Q (Q (n:D))/Q (n:D))+
     (12*C)*(Q (Q (n:D))/Q (n:D))=
     (4+12*C)*(Q (Q (n:D))/Q (n:D)):=by ring
 linarith
private lemma dG {k:ℕ} {x:D} (hk:3<=k)
   (b1:(k:D)<=x) (bR:x<=(k:D)+1):
   |(k:D)/Q (k:D)-x/Q x| <=3:=by
 have ab:(0:D)<k:=by exact_mod_cast(show 0<k by omega)
 have b2:0<x:=by linarith
 have b5:(1:D)<Q (k:D):=ah hk
 have bd:(1:D)<Q x:=b5.trans_le (d ab b1)
 have h1:|(k:D)/Q (k:D)-x/Q (k:D)| <=1:=by
   rw[show(k:D)/Q (k:D)-x/Q (k:D)=-(x-k)/Q (k:D) by ring]
   rw[abs_div,abs_neg,abs_of_nonneg (by linarith),abs_of_pos (by linarith)]
   exact(div_le_one (by linarith)).mpr (by linarith)
 have h2:|x/Q (k:D)-x/Q x| <=2:=by
   have heq:x/Q (k:D)-x/Q x=
       x*(Q x-Q (k:D))/(Q (k:D)*Q x):=by
     field_simp[show Q (k:D)≠0 by linarith,show Q x≠0 by linarith]
   rw[heq]
   have aR:0<=Q x-Q (k:D):=
     sub_nonneg.mpr (d ab b1)
   have b3:Q x-Q (k:D)<=1/(k:D):=by
     rw[←Ď b2.ne' ab.ne']
     have:=Õ (show 0<x/(k:D) by positivity)
     have hdiv:x/(k:D)-1<=1/(k:D):=by
       rw[show x/(k:D)-1=(x-k)/(k:D) by field_simp]
       exact Á (by linarith) ab.le
     linarith
   rw[abs_of_nonneg (div_nonneg (mul_nonneg b2.le aR) (by positivity))]
   have b6:x*(Q x-Q (k:D))<=2:=by
     have b7:x<=2*(k:D):=by
       have c0:(1:D)<=(k:D):=by exact_mod_cast(show 1<=k by omega)
       linarith
     calc x*(Q x-Q (k:D))
         <=(2*(k:D))*(1/(k:D)):=
           mul_le_mul b7 b3 aR (by positivity)
       _=2:=by field_simp
   have b4:(1:D)<=Q (k:D)*Q x:=by nlinarith
   calc x*(Q x-Q (k:D))/(Q (k:D)*Q x)
       <=2/1:=div_le_div₀ (by norm_num) b6 zero_lt_one b4
     _=2:=by ring
 calc|(k:D)/Q (k:D)-x/Q x|
     =|((k:D)/Q (k:D)-x/Q (k:D))+
         (x/Q (k:D)-x/Q x)| :=by ring_nf
   _<=|(k:D)/Q (k:D)-x/Q (k:D)| +
       |x/Q (k:D)-x/Q x| :=abs_add_le _ _
   _<=3:=by linarith
private lemma bX {n k:ℕ} (hk:3<=k) (h:n<=(k+1)*(k+1)):
   n<=k^4:=by
 have h1:k+1<=k*k:=by nlinarith
 have h2:(k+1)*(k+1)<=(k*k)*(k*k):=ä h1 h1
 have h4:k^4=(k*k)*(k*k):=by ring
 omega
private lemma eN {C:D} (_hC0:0<=C)
   (aR:∀n:ℕ,3<=n->
     |a1 n-(n:D)/Q (n:D)| <=C*((n:D)/(Q (n:D))^2)):
   X (fun n:ℕ=>a1 n/((n:D)/Q (n:D))) H (𝓝 1):=by
 suffices h:X (fun n:ℕ=>a1 n/((n:D)/Q (n:D))-1) H (𝓝 0) by
   simpa using h.add (tendsto_const_nhds (x:=(1:D)))
 refine squeeze_zero_norm' ?_ (show X (fun n:ℕ=>C/Q (n:D)) H (𝓝 0) from
   tendsto_const_nhds.div_atTop aI)
 filter_upwards[Â 3]with n hn
 have b2:(0:D)<n:=by exact_mod_cast(show 0<n by omega)
 have b1:(0:D)<Q (n:D):=by linarith[ah hn]
 have ab:(0:D)<(n:D)/Q (n:D):=by positivity
 rw[å,show a1 n/((n:D)/Q (n:D))-1=
   (a1 n-(n:D)/Q (n:D))/((n:D)/Q (n:D)) by field_simp]
 rw[abs_div,abs_of_pos ab]
 calc|a1 n-(n:D)/Q (n:D)| /((n:D)/Q (n:D))
     <=(C*((n:D)/(Q (n:D))^2))/((n:D)/Q (n:D)):=
       Á (aR n hn) ab.le
   _=C/Q (n:D):=by field_simp
private lemma eO:
   X (fun n:ℕ=>a1 (V n)/((n:D)/Q (n:D))) H (𝓝 0):=by
 have b1:X (fun n:ℕ=>Q (n:D)/J (n:D)) H (𝓝 0):=
   ch.comp tendsto_natCast_atTop_atTop
 refine squeeze_zero_norm' ?_ b1
 filter_upwards[Â 4]with n hn
 have aR:(0:D)<n:=by exact_mod_cast(show 0<n by omega)
 have b4:(0:D)<Q (n:D):=by linarith[ah (show 3<=n by omega)]
 have b2:a1 (V n)<=(V n:D):=by
   unfold a1
   rw[ax]
   have ab:=Ř (K 1 (V n)) o
   simp only[Ŧ]at ab
   have:V n+1-1=V n:=by omega
   rw[this]at ab
   exact_mod_cast ab
 have b3:(V n:D)<=J (n:D):=by
   rw[jn (Ï _) aR.le]
   have h1:V n*V n<=n:=Ę n
   have h2:V n^2<=n:=by rw[sq];exact h1
   exact_mod_cast h2
 rw[Æ (div_nonneg (aY _) (by positivity))]
 calc a1 (V n)/((n:D)/Q (n:D))
     <=J (n:D)/((n:D)/Q (n:D)):=
       Á (b2.trans b3) (by positivity)
   _=Q (n:D)/J (n:D):=by
       have hs:J (n:D)≠0:=(Real.sqrt_pos.mpr aR).ne'
       field_simp;rw[Ğ aR.le]
private lemma eP {C:D} (eR:0<=C)
   (b5:∀n:ℕ,3<=n->
     |a1 n-(n:D)/Q (n:D)| <=C*((n:D)/(Q (n:D))^2)):
   X (fun n:ℕ=>
     (((K 1 (V (n-1))).filter o).card:D)*a1 (V n)/
       ((n:D)/Q (n:D))) H (𝓝 0):=by
 refine squeeze_zero_norm' ?_ (show X (fun n:ℕ=>(16*(1+C)^2)/Q (n:D)) H (𝓝 0) from
   tendsto_const_nhds.div_atTop aI)
 filter_upwards[Â 100]with n hn
 set s:=V n with aR
 have f0:9<= s:=Nat.le_sqrt.mpr (by omega)
 have b2:(0:D)<n:=by exact_mod_cast(show 0<n by omega)
 have b6:(0:D)<Q (n:D):=by linarith[ah (show 3<=n by omega)]
 have b3:(((K 1 (V (n-1))).filter o).card:D)<=a1 s:=by
   unfold a1
   rw[←ax]
   exact_mod_cast Ē (jP (Ł n 1))
 have b4:Q (n:D)/4<=Q (s:D):=by
   have bd:(n:D)<=(s:D)^4:=by
     have b7:n<(s+1)*(s+1):=by rw[aR];exact ű n
     exact_mod_cast bX (by omega) b7.le
   have ab:(0:D)<s:=by exact_mod_cast(show 0<s by omega)
   have:Q (n:D)<=4*Q (s:D):=by
     calc Q (n:D)<=Q ((s:D)^4):=d b2 bd
       _=4*Q (s:D):=by rw[ë];ring
   linarith
 have b1:a1 s<=4*(1+C)*(s:D)/Q (n:D):=by
   have ab:(0:D)<s:=by exact_mod_cast(show 0<s by omega)
   have c0:(1:D)<Q (s:D):=ah (by omega)
   have f2:=(abs_le.mp (b5 s (by omega))).2
   have f1:(s:D)/(Q (s:D))^2<=(s:D)/Q (s:D):=by
     apply div_le_div_of_nonneg_left ab.le (by linarith);nlinarith
   have h1:a1 s<=(1+C)*((s:D)/Q (s:D)):=by nlinarith
   calc a1 s<=(1+C)*((s:D)/Q (s:D)):=h1
     _<=(1+C)*((s:D)/(Q (n:D)/4)):=
         i (div_le_div_of_nonneg_left ab.le (by positivity) b4) (by positivity)
     _=4*(1+C)*(s:D)/Q (n:D):=by ring
 have bR:(s:D)*(s:D)<=(n:D):=by
   have:s*s<=n:=by rw[aR];exact Ę n
   exact_mod_cast this
 rw[Æ (div_nonneg (mul_nonneg (Ï _) (aY _)) (by positivity))]
 calc(((K 1 (V (n-1))).filter o).card:D)*a1 s/
         ((n:D)/Q (n:D))
     <=(a1 s*a1 s)/((n:D)/Q (n:D)):=
       Á (À b3 (aY _)) (by positivity)
   _<=((4*(1+C)*(s:D)/Q (n:D))*(4*(1+C)*(s:D)/Q (n:D)))/
         ((n:D)/Q (n:D)):=
       Á (mul_le_mul b1 b1 (aY _) (by positivity)) (by positivity)
   _=(16*(1+C)^2)*((s:D)*(s:D)/(n:D))/Q (n:D):=by field_simp;ring
   _<=(16*(1+C)^2)*1/Q (n:D):=by
       apply Á _ b6.le
       exact i ((div_le_one b2).mpr bR) (by positivity)
   _=16*(1+C)^2/Q (n:D):=by ring
private lemma ez {C:D} (eR:0<=C)
   (bR:∀n:ℕ,3<=n->
     |a1 n-(n:D)/Q (n:D)| <=C*((n:D)/(Q (n:D))^2))
   {n p:ℕ} (hn:100<=n) (hp:p∈(K 1 (V (n-1))).filter o):
   |a1 (n/p)-(n:D)/((p:D)*Q ((n:D)/(p:D)))| <=
     16*C*(n:D)/((p:D)*(Q (n:D))^2)+3:=by
 set m:=V (n-1)with b1
 have f5:9<= m:=Nat.le_sqrt.mpr (by omega)
 have f1:(0:D)<n:=by exact_mod_cast(show 0<n by omega)
 have f2:(0:D)<Q (n:D):=by linarith[ah (show 3<=n by omega)]
 simp only[c,R]at hp
 have ab:0<p:=hp.2.pos
 have b4:(0:D)<p:=by exact_mod_cast ab
 set k:=n/p
 have f4:m<=k:=by
   rw[z ab]
   have f7:p<= m:=hp.1.2
   have f6:m*m<=n:=by rw[b1];exact(Ę (n-1)).trans (Ł n 1)
   nlinarith
 have aR:3<=k:=by omega
 have f3:(0:D)<k:=by exact_mod_cast(show 0<k by omega)
 have b2:(k:D)<=(n:D)/(p:D):=by
   rw[le_div_iff₀ b4]
   exact_mod_cast il n p
 have bd:(n:D)/(p:D)<=(k:D)+1:=by
   rw[div_le_iff₀ b4]
   have b3:n<(n/p+1)*p:=by
     have:=ln n p
     have:=l4 n ab
     nlinarith
   exact_mod_cast b3.le
 have b5:Q (n:D)/4<=Q (k:D):=by
   have f0:(n:D)<=(k:D)^4:=by
     have b3:n-1<(m+1)*(m+1):=by rw[b1];exact ű (n-1)
     have b7:n<=(m+1)*(m+1):=by omega
     have b6:n<=(k+1)*(k+1):=b7.trans (ä (by omega) (by omega))
     exact_mod_cast bX aR b6
   have:Q (n:D)<=4*Q (k:D):=by
     calc Q (n:D)<=Q ((k:D)^4):=d f1 f0
       _=4*Q (k:D):=by rw[ë];ring
   linarith
 have h1:|a1 k-(k:D)/Q (k:D)| <=
     16*C*(n:D)/((p:D)*(Q (n:D))^2):=by
   calc|a1 k-(k:D)/Q (k:D)|
       <=C*((k:D)/(Q (k:D))^2):=bR k aR
     _<=C*(((n:D)/(p:D))/(Q (n:D)/4)^2):=by
         refine i ?_ eR
         apply div_le_div₀ (by positivity) b2 (by positivity)
         exact pow_le_pow_left₀ (by positivity) b5 2
     _=16*C*(n:D)/((p:D)*(Q (n:D))^2):=by ring
 have h2:|(k:D)/Q (k:D)-((n:D)/(p:D))/Q ((n:D)/(p:D))| <=3:=
   dG aR b2 bd
 have c0:(n:D)/((p:D)*Q ((n:D)/(p:D)))=
     ((n:D)/(p:D))/Q ((n:D)/(p:D)):=by ring
 rw[c0]
 calc|a1 k-((n:D)/(p:D))/Q ((n:D)/(p:D))|
     =|(a1 k-(k:D)/Q (k:D))+
         ((k:D)/Q (k:D)-((n:D)/(p:D))/Q ((n:D)/(p:D)))| :=by ring_nf
   _<=|a1 k-(k:D)/Q (k:D)| +
       |(k:D)/Q (k:D)-((n:D)/(p:D))/Q ((n:D)/(p:D))| :=abs_add_le _ _
   _<=16*C*(n:D)/((p:D)*(Q (n:D))^2)+3:=add_le_add h1 h2
private lemma er (C x L:D) (m:ℕ):
   ∑p∈(K 1 m).filter o,(16*C*x/((p:D)*L^2)+3)=
     (16*C*x/L^2)*av m+3*(((K 1 m).filter o).card:D):=by
 rw[à,đ,nsmul_eq_mul,mul_comm _ (3:D)]
 congr 1
 unfold av
 rw[ā]
 refine Ã rfl fun p _=> ?_
 rw[div_mul_div_comm,mul_one,mul_comm (L^2)]
private lemma eB (C x L S:D) (hx:0<x) (hL:L≠0):
   ((16*C*x/L^2)*S+3*J x)/(x/L)=
     16*C*(S/L)+3*(L/J x):=by
 have hs:J x≠0:=(Real.sqrt_pos.mpr hx).ne'
 rw[add_div]
 congr 1
 · field_simp[hx.ne',hL]
 · calc 3*J x/(x/L)
       =3*J x*L/x:=by rw[div_div_eq_mul_div]
     _=3*J x*L/(J x*J x):=by rw[õ hx.le]
     _=3*(L/J x):=by field_simp[hs]
private lemma eQ {C:D} (c0:0<=C)
   (bd:∀n:ℕ,3<=n->
     |a1 n-(n:D)/Q (n:D)| <=C*((n:D)/(Q (n:D))^2))
   (b2:X (fun n:ℕ=>av (V (n-1))/Q (n:D)) H (𝓝 0)):
   X (fun n:ℕ=>
     (∑p∈(K 1 (V (n-1))).filter o,
       (a1 (n/p)-(n:D)/((p:D)*Q ((n:D)/(p:D)))))/
       ((n:D)/Q (n:D))) H (𝓝 0):=by
 have b1:X (fun n:ℕ=>Q (n:D)/J (n:D)) H (𝓝 0):=
   ch.comp tendsto_natCast_atTop_atTop
 have b3:X (fun n:ℕ=>
     16*C*(av (V (n-1))/Q (n:D))+
       3*(Q (n:D)/J (n:D))) H (𝓝 0):=by
   have h1:X (fun n:ℕ=>16*C*(av (V (n-1))/Q (n:D))) H (𝓝 0):=by
     simpa using b2.const_mul (16*C)
   have h2:X (fun n:ℕ=>3*(Q (n:D)/J (n:D))) H (𝓝 0):=by
     simpa using b1.const_mul 3
   simpa using h1.add h2
 refine squeeze_zero_norm' ?_ b3
 filter_upwards[Â 100]with n hn
 have aR:(0:D)<n:=by exact_mod_cast(show 0<n by omega)
 have bR:(0:D)<Q (n:D):=by linarith[ah (show 3<=n by omega)]
 have ab:(0:D)<(n:D)/Q (n:D):=by positivity
 rw[å,abs_div,abs_of_pos ab]
 have b4:
     |∑p∈(K 1 (V (n-1))).filter o,
         (a1 (n/p)-(n:D)/((p:D)*Q ((n:D)/(p:D))))| <=
       (16*C*(n:D)/(Q (n:D))^2)*av (V (n-1))+
         3*(((K 1 (V (n-1))).filter o).card:D):=by
   rw[←er C (n:D) (Q (n:D)) (V (n-1))]
   exact(Š _ _).trans
     (Ë fun p hp=>ez c0 bd hn hp)
 have b5:(((K 1 (V (n-1))).filter o).card:D)<=J (n:D):=by
   have h1:((K 1 (V (n-1))).filter o).card<=V (n-1):=by
     have eR:=Ř (K 1 (V (n-1))) o
     simp only[Ŧ]at eR;omega
   have h2:(V (n-1):D)<=J (n:D):=by
     rw[jn (Ï _) aR.le]
     have b6:V (n-1)*V (n-1)<=n:=
       (Ę (n-1)).trans (Ł n 1)
     have b7:V (n-1)^2<=n:=by rw[sq];exact b6
     exact_mod_cast b7
   exact(by exact_mod_cast h1:(((K 1 (V (n-1))).filter o).card:D)<=_).trans h2
 calc|∑p∈(K 1 (V (n-1))).filter o,
         (a1 (n/p)-(n:D)/((p:D)*Q ((n:D)/(p:D))))| /
         ((n:D)/Q (n:D))
     <=((16*C*(n:D)/(Q (n:D))^2)*av (V (n-1))+
         3*(((K 1 (V (n-1))).filter o).card:D))/
         ((n:D)/Q (n:D)):=
       Á b4 ab.le
   _<=((16*C*(n:D)/(Q (n:D))^2)*av (V (n-1))+3*J (n:D))/
         ((n:D)/Q (n:D)):=
       Á (add_le_add le_rfl (i b5 (by norm_num))) ab.le
   _=16*C*(av (V (n-1))/Q (n:D))+3*(Q (n:D)/J (n:D)):=
       eB C (n:D) (Q (n:D)) (av (V (n-1))) aR bR.ne'
private lemma eS:OMA.aU.H1:=by
 rintro⟨C0,f0⟩
 set C:=max C0 1 with fa
 have aR:0<=C:=le_trans zero_le_one (le_max_right C0 1)
 have ab:∀n:ℕ,3<=n->
     |a1 n-(n:D)/Q (n:D)| <=C*((n:D)/(Q (n:D))^2):=by
   intro n hn
   refine(f0 n hn).trans ?_
   exact À (le_max_left C0 1) (by positivity)
 obtain⟨M,hM⟩:=ee aR ab
 refine⟨M, ?_⟩
 have f3:=eN aR ab
 have f4:=eO
 have f5:=eP aR ab
 have b3:X (fun n:ℕ=>av (V (n-1))-Q (Q (n:D)))
     H (𝓝 (M-Q 2)):=by
   have c0:X (fun n:ℕ=>
       av (V (n-1))-Q (Q ((V (n-1):ℕ):D)))
       H (𝓝 M):=hM.comp dB
   have b2:X (fun n:ℕ=>
       Q (Q ((V (n-1):ℕ):D)/Q (n:D)))
       H (𝓝 (Q (1/2:D))):=
     (iW (by norm_num)).tendsto.comp bZ
   have b5:Q (1/2:D)=-Q 2:=by rw[one_div,Real.log_inv]
   rw[b5]at b2
   have hsum:X (fun n:ℕ=>
       (av (V (n-1))-Q (Q ((V (n-1):ℕ):D)))+
         Q (Q ((V (n-1):ℕ):D)/Q (n:D)))
       H (𝓝 (M-Q 2)):=by
     simpa[sub_eq_add_neg]using c0.add b2
   refine hsum.congr' ?_
   filter_upwards[Â 100]with n hn
   have f2:0<Q ((V (n-1):ℕ):D):=by
     linarith[ah (show 3<=V (n-1) from Nat.le_sqrt.mpr (by omega))]
   have b1:0<Q (n:D):=by linarith[ah (show 3<=n by omega)]
   rw[Ď f2.ne' b1.ne']
   ring
 have b4:X (fun n:ℕ=>av (V (n-1))/Q (n:D)) H (𝓝 0):=by
   have h1:X (fun n:ℕ=>
       (av (V (n-1))-Q (Q (n:D)))/Q (n:D)) H (𝓝 0):=
     b3.div_atTop aI
   have h2:=h1.add c3
   simp only[add_zero]at h2
   refine h2.congr' ?_
   filter_upwards[Â 10]with n hn
   have b1:Q (n:D)≠0:=
     (by linarith[ah (show 3<=n by omega)]:(0:D)<_).ne'
   field_simp;ring
 have f6:=eQ aR ab b4
 have f7:=d0 aR ab
 have f1:X (fun n:ℕ=>
     a1 n/((n:D)/Q (n:D))-
     a1 (V n)/((n:D)/Q (n:D))-
     (((K 1 (V (n-1))).filter o).card:D)*a1 (V n)/
       ((n:D)/Q (n:D))+
     (∑p∈(K 1 (V (n-1))).filter o,
       (a1 (n/p)-(n:D)/((p:D)*Q ((n:D)/(p:D)))))/
       ((n:D)/Q (n:D))+
     (av (V (n-1))-Q (Q (n:D)))+
     ∑p∈(K 1 (V (n-1))).filter o,a2 n p)
     H (𝓝 (1+M)):=by
   have h:=((((f3.sub f4).sub f5).add f6).add b3).add f7
   convert h using 1
   ring
 refine f1.congr' ?_
 filter_upwards[Â 100]with n hn
 change _=((bn n:D)-Q (Q (n:D))/Q (n:D)*(n:D))/
     ((n:D)/Q (n:D))
 rw[eG n (by omega)]
 set m:=V (n-1)
 set P:=(K 1 m).filter o
 have f8:(0:D)<n:=by exact_mod_cast(show 0<n by omega)
 have b1:(0:D)<Q (n:D):=by linarith[ah (show 3<=n by omega)]
 have b6:
     (∑p∈P,(n:D)/((p:D)*Q ((n:D)/(p:D))))/((n:D)/Q (n:D))=
       av m+∑p∈P,a2 n p:=by
   unfold av a2
   rw[ju,←à]
   refine Ã rfl fun p hp=> ?_
   simp only[c,R]at hp
   have f9:(0:D)<p:=by exact_mod_cast hp.2.pos
   have fb:=aE hn hp.1.2 hp.1.1
   have bR:0<Q (n:D)-Q (p:D):=by linarith
   rw[Ď f8.ne' f9.ne']
   field_simp[bR.ne']
   ring
 have b7:
     ∑p∈P,(a1 (n/p)-a1 (V n))=
       (∑p∈P,(a1 (n/p)-(n:D)/((p:D)*Q ((n:D)/(p:D)))))+
       (∑p∈P,(n:D)/((p:D)*Q ((n:D)/(p:D))))-
       (P.card:D)*a1 (V n):=by
   rw[ĺ,đ,nsmul_eq_mul]
   rw[←à]
   congr 1
   refine Ã rfl fun p _=>by ring
 rw[b7]
 have eR:(Q (Q (n:D))/Q (n:D)*(n:D))/
     ((n:D)/Q (n:D))=Q (Q (n:D)):=by
   field_simp
 have bd:
     (a1 n-a1 (V n)+
       ((∑p∈P,(a1 (n/p)-(n:D)/((p:D)*Q ((n:D)/(p:D)))))+
         (∑p∈P,(n:D)/((p:D)*Q ((n:D)/(p:D))))-
         (P.card:D)*a1 (V n))-
       Q (Q (n:D))/Q (n:D)*(n:D))/((n:D)/Q (n:D))=
     a1 n/((n:D)/Q (n:D))-
     a1 (V n)/((n:D)/Q (n:D))-
     (P.card:D)*a1 (V n)/((n:D)/Q (n:D))+
     (∑p∈P,(a1 (n/p)-(n:D)/((p:D)*Q ((n:D)/(p:D)))))/
       ((n:D)/Q (n:D))+
     (∑p∈P,(n:D)/((p:D)*Q ((n:D)/(p:D))))/((n:D)/Q (n:D))-
     (Q (Q (n:D))/Q (n:D)*(n:D))/((n:D)/Q (n:D)):=by
   ring
 rw[bd,b6,eR]
 ring
end OMA.cx
theorem OMA.dZ:OMA.aU.H1:=
 OMA.cx.eS
noncomputable section
open Complex DirichletCharacter Filter Topology
open scoped ArithmeticFunction.vonMangoldt
namespace a8.a9
theorem cN {s:A} (hs:1<s.re):
   LSeries (fun n=>(Λ n:A)) s=-deriv O s/O s:=by
 simpa using ķ hs
theorem cL {N:ℕ} [NeZero N]
   (χ:Y A N) {s:A} (hs:1<s.re):
   LSeries (fun n=>χ n*(Λ n:A)) s=
     -deriv (ď χ) s/ď χ s:=by
 rw[LFunction_eq_LSeries χ hs,deriv_LFunction_eq_deriv_LSeries χ hs]
 exact LSeries_twist_vonMangoldt_eq χ hs
def ai (x:D):D:=
 ∑n∈P (⌊x⌋₊+1),Λ n
theorem bE (x:D):0<=ai x:=
 ũ fun _ _=>Ä
end a8.a9
end
noncomputable section
open Complex DirichletCharacter Finset a8.a9
open scoped ArithmeticFunction.vonMangoldt
namespace a8.a9.cr
theorem dE {q a:ℕ} (ab:lb a q):
   IsUnit (a:ZMod q):=
 (jR a q).mpr ab
theorem dx {q:ℕ} (n:ℕ):
   (1:Y A q) (n:ZMod q)=if lb n q then 1 else 0:=by
 by_cases ab:lb n q
 · simp[ab,jB (dE ab)]
 · have aR:¬IsUnit (n:ZMod q):=fun hu=>ab ((jR n q).mp hu)
   simp[ab,ů _ aR]
end a8.a9.cr
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace a8.a9.ar
theorem bz {a:ℕ->D} (aR:a 0=0) (ha:∀n,0<=a n) (s:A):
   Đ (fun n=>(a n:A)) s↔Summable (fun n:ℕ=>a n*(n:D)^(-s.re)):=by
 rw[Đ,LSeriesSummable,←summable_norm_iff]
 refine summable_congr fun n=> ?_
 by_cases hn:n=0
 · subst hn
   simp[kR,aR]
 · have ab:(0:D)<(n:D):=Nat.cast_pos.mpr (ö hn)
   rw[ő hn,norm_div,È,Æ (ha n),
     x (ö hn),ģ ab.le,
     div_eq_mul_inv]
def a7 (a:ℕ->A) (x:D):A:=
 ∑n∈K 1 ⌊x⌋₊,a n
theorem bC (a:ℕ->A) (k:ℕ) {t:D} (ab:(k:D)<=t)
   (b1:t<((k+1:ℕ):D)):
   a7 a t=a7 a (k:D):=by
 unfold a7
 have aR:⌊t⌋₊=k:=(Nat.floor_eq_iff (le_trans (Ï k) ab)).mpr
   ⟨ab,by exact_mod_cast b1⟩
 rw[aR,Į]
theorem cm (a:ℕ->A):Measurable (a7 a):=by
 have h:a7 a=(fun k:ℕ=>∑n∈K 1 k,a n)∘i4:=rfl
 rw[h]
 exact lr (measurable_of_countable _) ja
lemma dc (a:ℕ->A) (k:ℕ) {φ ab:D->A}
   (hd:∀t∈Z (k:D) ((k+1:ℕ):D),HasDerivAt φ (ab t) t)
   (hc:ContinuousOn ab (Z (k:D) ((k+1:ℕ):D))):
   ∫t in(k:D)..((k+1:ℕ):D),a7 a t*ab t=
     a7 a (k:D)*(φ ((k+1:ℕ):D)-φ (k:D)):=by
 have hle:(k:D)<=((k+1:ℕ):D):=by push_cast;linarith
 have b1:∀ᵐ t∂volume,t∈ml (k:D) ((k+1:ℕ):D)->
     a7 a t*ab t=a7 a (k:D)*ab t:=by
   have aR:∀ᵐ t∂volume,t≠((k+1:ℕ):D):=by
     rw[l7];simp
   filter_upwards[aR]with t aR ht
   rw[Ŝ hle,ld]at ht
   rw[bC a k ht.1.le (lt_of_le_of_ne ht.2 aR)]
 rw[iC b1,Ç,
   Å hd (hc.intervalIntegrable)]
lemma cU (a:ℕ->A) (k:ℕ) {ab:D->A}
   (hc:ContinuousOn ab (Z (k:D) ((k+1:ℕ):D))):
   IntervalIntegrable (fun t=>a7 a t*ab t) volume (k:D) ((k+1:ℕ):D):=by
 have hle:(k:D)<=((k+1:ℕ):D):=by push_cast;linarith
 have hconst:IntervalIntegrable (fun t=>a7 a (k:D)*ab t) volume (k:D)
     ((k+1:ℕ):D):=
   (hc.intervalIntegrable).const_mul _
 refine hconst.congr_ae ?_
 have aR:∀ᵐ t∂volume,t≠((k+1:ℕ):D):=by rw[l7];simp
 refine(i7 measurableSet_uIoc).mpr ?_
 filter_upwards[aR]with t aR ht
 rw[Ŝ hle,ld]at ht
 exact(congrArg (· *ab t) (bC a k ht.1.le (lt_of_le_of_ne ht.2 aR))).symm
theorem dC (a:ℕ->A) {x:D} (hx:1<=x) {φ ab:D->A}
   (hd:∀t∈ğ (1:D) x,HasDerivAt φ (ab t) t)
   (hc:ContinuousOn ab (ğ (1:D) x)):
   ∑n∈K 1 ⌊x⌋₊,a n*φ (n:D)=
     a7 a x*φ x-∫t in(1:D)..x,a7 a t*ab t:=by
 have bd:1<=⌊x⌋₊:=ŧ (by exact_mod_cast hx)
 have b1:(⌊x⌋₊:D)<=x:=ĳ (zero_le_one.trans hx)
 have f2:∀N:ℕ,1<=N->(N:D)<=x->
     IntervalIntegrable (fun t=>a7 a t*ab t) volume (1:D) (N:D)/\
     ∑n∈K 1 N,a n*φ (n:D)=
       a7 a (N:D)*φ (N:D)-∫t in(1:D)..(N:D),a7 a t*ab t:=by
   intro N hN
   induction N,hN using k1 with
   | base=>
     intro _
     simp[a7]
   | succ m hm ih=>
     intro bR
     have f7:(m:D)<=x:=le_trans (by push_cast;linarith) bR
     obtain⟨b6,f6⟩:=ih f7
     have b2:Z (m:D) ((m+1:ℕ):D)⊆ğ (1:D) x:=by
       rw[ì (by push_cast;linarith)]
       intro t ht
       have f8:(1:D)<=(m:D):=Nat.one_le_cast.mpr hm
       exact⟨le_trans f8 ht.1,le_trans ht.2 bR⟩
     have b4:=cU a m (hc.mono b2)
     have f0:=dc a m (fun t ht=>hd t (b2 ht))
       (hc.mono b2)
     refine⟨b6.trans b4, ?_⟩
     rw[←Ñ b6 b4,f0]
     have b7:K 1 (m+1)=insert (m+1) (K 1 m):=by
       ext k;simp only[R,ė];omega
     have hnot:m+1∉K 1 m:=by simp
     have c0:a7 a ((m+1:ℕ):D)=a7 a (m:D)+a (m+1):=by
       unfold a7
       rw[Į,Į,b7,è hnot]
       ring
     rw[b7,è hnot,f6,c0]
     ring
 obtain⟨f4,f5⟩:=f2 ⌊x⌋₊ bd b1
 have aR:Z (⌊x⌋₊:D) x⊆ğ (1:D) x:=by
   rw[ì b1]
   intro t ht
   exact⟨le_trans (Nat.one_le_cast.mpr bd) ht.1,ht.2⟩
 have b5:∀ᵐ t∂volume,t∈ml (⌊x⌋₊:D) x->
     a7 a t*ab t=a7 a (⌊x⌋₊:D)*ab t:=by
   have b3:∀ᵐ t∂volume,t≠x:=by rw[l7];simp
   filter_upwards[b3]with t b3 ht
   rw[Ŝ b1,ld]at ht
   have fa:t<((⌊x⌋₊+1:ℕ):D):=lt_trans (lt_of_le_of_ne ht.2 b3) (by
     push_cast;exact ŋ x)
   rw[bC a ⌊x⌋₊ ht.1.le fa]
 have eR:IntervalIntegrable (fun t=>a7 a t*ab t) volume (⌊x⌋₊:D) x:=by
   refine((hc.mono aR).intervalIntegrable.const_mul (a7 a (⌊x⌋₊:D))).congr_ae ?_
   refine(i7 measurableSet_uIoc).mpr ?_
   filter_upwards[b5]with t ht f9 using(ht f9).symm
 have f1:∫t in(⌊x⌋₊:D)..x,a7 a t*ab t=
     a7 a (⌊x⌋₊:D)*(φ x-φ (⌊x⌋₊:D)):=by
   rw[iC b5,Ç,
     Å (fun t ht=>hd t (aR ht))
       (hc.mono aR).intervalIntegrable]
 have f3:a7 a x=a7 a (⌊x⌋₊:D):=by
   unfold a7;rw[Į]
 rw[←Ñ f4 eR,f1,f5,
   f3]
 ring
theorem c6 (a:ℕ->A) {x:D} (hx:1<=x) (s:A):
   ∑n∈K 1 ⌊x⌋₊,a n*(n:A)^(-s)=
     a7 a x*(x:A)^(-s)+s*∫t in(1:D)..x,a7 a t*(t:A)^(-s-1):=by
 have hd:∀t∈ğ (1:D) x,
     HasDerivAt (fun u:D=>(u:A)^(-s)) ((-s)*(t:A)^(-s-1)) t:=by
   intro t ht
   have ab:(0:D)<t:=zero_lt_one.trans_le ht.1
   have aR:(t:A)≠0:=by exact_mod_cast ab.ne'
   have b2:(fun u:D=>(u:A)^(-s))=ᶠ[𝓝 t]
       fun u:D=>cexp ((Q u:A)*(-s)):=by
     filter_upwards[isOpen_Ioi.mem_nhds ab]with u hu
     have b4:(u:A)≠0:=by exact_mod_cast hu.ne'
     rw[Ö b4,Ġ hu.le]
   have h1:HasDerivAt (fun u:D=>cexp ((Q u:A)*(-s)))
       (cexp ((Q t:A)*(-s))*(((t⁻¹:D):A)*(-s))) t:=by
     exact(((Real.hasDerivAt_log ab.ne').ofReal_comp).mul_const (-s)).cexp
   refine(h1.congr_of_eventuallyEq b2).congr_deriv ?_
   have b3:cexp ((Q t:A)*(-s))=(t:A)^(-s):=by
     rw[Ö aR,Ġ ab.le]
   rw[b3,jS _ _ aR,i5]
   push_cast;field_simp
 have hc:ContinuousOn (fun t:D=>(-s)*(t:A)^(-s-1)) (ğ (1:D) x):=by
   refine continuousOn_const.mul ?_
   have b1:ContinuousOn (fun t:D=>cexp ((Q t:A)*(-s-1))) (ğ (1:D) x):=by
     refine l8 (k4 ?_ continuousOn_const)
     refine Complex.continuous_ofReal.comp_continuousOn ?_
     exact Real.continuousOn_log.mono fun t ht=>(zero_lt_one.trans_le ht.1).ne'
   refine b1.congr fun t ht=> ?_
   have ab:(0:D)<t:=zero_lt_one.trans_le ht.1
   have aR:(t:A)≠0:=by exact_mod_cast ab.ne'
   dsimp only
   rw[Ö aR,←Ġ ab.le]
 have hab:=dC a hx hd hc
 have hcast:∀n∈K 1 ⌊x⌋₊,a n*((n:D):A)^(-s)=a n*(n:A)^(-s):=by
   intro n _;push_cast;rfl
 rw[Ã rfl hcast]at hab
 rw[hab]
 have hint:∫t in(1:D)..x,a7 a t*((-s)*(t:A)^(-s-1))=
     (-s)*∫t in(1:D)..x,a7 a t*(t:A)^(-s-1):=by
   rw[←Ç]
   refine Ò fun t _=>by ring
 rw[hint]
 ring
theorem ba {E:D->A} (hE:Measurable E) {C θ:D}
   (b1:∀t:D,1<=t->‖E t‖ <=C*t^θ) {s:A} (hs:θ<s.re):
   ò (fun t:D=>E t*(t:A)^(-s-1)) (Ioi (1:D)):=by
 have aR:θ-s.re-1< -1:=by linarith
 refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt aR zero_lt_one).const_mul C) ?_ ?_
 · have hpow:Measurable (fun t:D=>(t:A)^(-s-1)):=
     Complex.measurable_ofReal.pow_const (-s-1)
   exact(hE.mul hpow).aestronglyMeasurable
 · refine ĝ measurableSet_Ioi fun t ht=> ?_
   have ab:(0:D)<t:=zero_lt_one.trans ht
   rw[norm_mul,â ab]
   have b2:(-s-1).re=-s.re-1:=by simp
   rw[b2]
   calc‖E t‖ *t^(-s.re-1)
       <=(C*t^θ)*t^(-s.re-1):=
         À (b1 t ht.le) (r ab.le _)
     _=C*(t^θ*t^(-s.re-1)):=by ring
     _=C*t^(θ-s.re-1):=by
         rw[←f ab];congr 2;ring
theorem bU {E:D->A} (hE:Measurable E) {C θ:D} (hC:0<=C)
   (b1:∀t:D,1<=t->‖E t‖ <=C*t^θ) {s:A} (hs:θ<s.re):
   HasDerivAt (fun z:A=>∫t in Ioi (1:D),E t*(t:A)^(-z-1))
     (∫t in Ioi (1:D),E t*(-(Q t:A)*(t:A)^(-s-1))) s:=by
 set δ:D:=(s.re-θ)/2 with f2
 have eR:0<δ:=by linarith
 set e:D:=δ/2 with f3
 have f0:0<e:=by linarith
 have f1:∀z∈m s δ,θ+δ<=z.re:=by
   intro z hz
   rw[ú,dist_eq_norm]at hz
   have h1:=(abs_le.mp ((k (z-s)).trans hz.le)).1
   rw[Ļ]at h1
   linarith
 have b5:∀z:A,Ĩ (fun t:D=>E t*(t:A)^(-z-1))
     (volume.restrict (Ioi 1)):=fun z=>
   (hE.mul (Complex.measurable_ofReal.pow_const (-z-1))).aestronglyMeasurable
 have b4:Ĩ
     (fun t:D=>E t*(-(Q t:A)*(t:A)^(-s-1)))
     (volume.restrict (Ioi 1)):=
   (hE.mul (((Complex.measurable_ofReal.comp kr).neg).mul
     (Complex.measurable_ofReal.pow_const (-s-1)))).aestronglyMeasurable
 have hint:=ba hE b1 hs
 have b3:ş (fun t:D=>C*e⁻¹*t^(-1-δ/2))
     (volume.restrict (Ioi 1)):=
   (integrableOn_Ioi_rpow_of_lt (by linarith:-1-δ/2< -1) zero_lt_one).const_mul _
 refine(hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (F:=fun z t=>E t*(t:A)^(-z-1))
   (F':=fun z t=>E t*(-(Q t:A)*(t:A)^(-z-1)))
   (ħ s eR)
   (Eventually.of_forall b5) hint b4 ?_ b3 ?_).2
 · refine(i7 measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z hz=> ?_)
   have aR:(1:D)<t:=ht
   have ab:(0:D)<t:=zero_lt_one.trans aR
   have f4:θ+δ<=z.re:=f1 z hz
   have c0:Q t<=e⁻¹*t^e:=by
     have:=jb ab.le f0
     linarith[show t^e/e=e⁻¹*t^e by ring]
   rw[norm_mul,norm_mul,norm_neg,È,
     Æ (î aR.le),
     â ab]
   have bd:(-z-1).re=-z.re-1:=by simp
   rw[bd]
   have b6:t^(-z.re-1)<=t^(-(θ+δ)-1):=
     Ú aR.le (by linarith)
   have b7:t^θ*(t^e*t^(-(θ+δ)-1))=t^(-1-δ/2):=by
     rw[←f ab,←f ab]
     congr 1;linarith
   calc‖E t‖ *(Q t*t^(-z.re-1))
       <=(C*t^θ)*((e⁻¹*t^e)*t^(-(θ+δ)-1)):=by
         refine mul_le_mul (b1 t aR.le) ?_ (mul_nonneg (î aR.le) (r ab.le _))
           (mul_nonneg hC (r ab.le _))
         exact mul_le_mul c0 b6 (r ab.le _) (by positivity)
     _=C*e⁻¹*(t^θ*(t^e*t^(-(θ+δ)-1))):=by ring
     _=C*e⁻¹*t^(-1-δ/2):=by rw[b7]
 · refine(i7 measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z _=> ?_)
   have ab:(0:D)<t:=zero_lt_one.trans ht
   have b2:(t:A)≠0:=by exact_mod_cast ab.ne'
   have bR:(fun w:A=>E t*(t:A)^(-w-1))=
       fun w:A=>E t*cexp ((Q t:A)*(-w-1)):=by
     funext w
     rw[Ö b2,Ġ ab.le]
   rw[bR]
   have h1:HasDerivAt (fun w:A=>(Q t:A)*(-w-1)) (-(Q t:A)) z:=by
     have h0:HasDerivAt (fun w:A=>-w-1) (-1:A) z:=by
       simpa using(hasDerivAt_id' z).neg.sub_const (1:A)
     simpa using h0.const_mul (Q t:A)
   refine(h1.cexp.const_mul (E t)).congr_deriv ?_
   rw[Ö b2,Ġ ab.le]
   ring
theorem bS {E:D->A} (hE:Measurable E) {C θ:D} (hC:0<=C)
   (aR:∀t:D,1<=t->‖E t‖ <=C*t^θ):
   ă A (fun s:A=>1+s*∫t in Ioi (1:D),E t*(t:A)^(-s-1))
     {s:A | θ<s.re}:=by
 have ab:IsOpen {s:A | θ<s.re}:=isOpen_lt continuous_const ĥ
 refine Ń (fun s hs=> ?_) ab
 have hd:=bU hE hC aR hs
 exact(differentiableAt_const (1:A)).add
   (differentiableAt_id.mul hd.differentiableAt)|>.differentiableWithinAt
theorem d9 {a:ℕ->A} {C θ:D}
   (b1:∀t:D,1<=t->‖a7 a t‖ <=C*t^θ) {s:A} (hs:θ<s.re)
   (hsum:Đ a s):
   LSeries a s=s*∫t in Ioi (1:D),a7 a t*(t:A)^(-s-1):=by
 have b4:X (fun N:ℕ=>∑n∈K 1 N,a n*(n:A)^(-s)) H
     (𝓝 (LSeries a s)):=by
   have h1:=hsum.hasSum.tendsto_sum_nat
   have h2:X (fun N:ℕ=>∑n∈P (N+1),p a s n) H
       (𝓝 (LSeries a s)):=
     h1.comp (iZ 1)
   refine h2.congr fun N=> ?_
   have b6:P (N+1)=insert 0 (K 1 N):=by
     ext n;simp only[ē,ė,R];omega
   rw[b6,è (by simp:(0:ℕ)∉K 1 N),kR,zero_add]
   refine Ã rfl fun n hn=> ?_
   have bd:n≠0:=Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
   rw[ő bd,k5,div_eq_mul_inv]
 have b2:X (fun N:ℕ=>a7 a (N:D)*(N:A)^(-s)) H (𝓝 0):=by
   have hpow:X (fun N:ℕ=>C*((N:D)^(-(s.re-θ)))) H (𝓝 0):=by
     have h:=((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
       tendsto_natCast_atTop_atTop).const_mul C
     simpa using h
   refine squeeze_zero_norm' ?_ hpow
   filter_upwards[Â 1]with N hN
   have aR:(1:D)<=(N:D):=Nat.one_le_cast.mpr hN
   have ab:(0:D)<(N:D):=zero_lt_one.trans_le aR
   rw[norm_mul,x hN,iG]
   calc‖a7 a (N:D)‖ *(N:D)^(-s.re)
       <=(C*(N:D)^θ)*(N:D)^(-s.re):=
         À (b1 (N:D) aR) (r ab.le _)
     _=C*((N:D)^θ*(N:D)^(-s.re)):=by ring
     _=C*(N:D)^(-(s.re-θ)):=by
         rw[←f ab];congr 2;ring
 have hint:=ba (cm a) b1 hs
 have b3:X (fun N:ℕ=>∫t in(1:D)..(N:D),a7 a t*(t:A)^(-s-1))
     H (𝓝 (∫t in Ioi (1:D),a7 a t*(t:A)^(-s-1))):=
   (intervalIntegral_tendsto_integral_Ioi 1 hint kJ).comp tendsto_natCast_atTop_atTop
 have b5:X (fun N:ℕ=>
     a7 a (N:D)*(N:A)^(-s)+
       s*∫t in(1:D)..(N:D),a7 a t*(t:A)^(-s-1))
     H (𝓝 (0+s*∫t in Ioi (1:D),a7 a t*(t:A)^(-s-1))):=
   b2.add (b3.const_mul s)
 have b7:(fun N:ℕ=>∑n∈K 1 N,a n*(n:A)^(-s))=ᶠ[H]
     (fun N:ℕ=>a7 a (N:D)*(N:A)^(-s)+
       s*∫t in(1:D)..(N:D),a7 a t*(t:A)^(-s-1)):=by
   filter_upwards[Â 1]with N hN
   have h:=c6 a (Nat.one_le_cast.mpr hN) s
   simpa[Į]using h
 simpa using tendsto_nhds_unique (b4.congr' b7) b5
theorem d1 {a:ℕ->A} {C:D}
   (b1:∀t:D,1<=t->‖a7 a t‖ <=C*t) {s:A} (hs:1<s.re)
   (hsum:Đ a s):
   LSeries a s-1/(s-1)=
     1+s*∫t in Ioi (1:D),(a7 a t-(t:A))*(t:A)^(-s-1):=by
 have bR:s-1≠0:=fun h=>by
   have:=congrArg j h;simp at this;linarith
 have aR:(-s).re< -1:=by simp;linarith
 have b3:ò (fun t:D=>(t:A)*(t:A)^(-s-1)) (Ioi (1:D)):=by
   refine(integrableOn_Ioi_cpow_of_lt aR zero_lt_one).congr_fun (fun t ht=> ?_)
     measurableSet_Ioi
   have ab:(t:A)≠0:=by exact_mod_cast(zero_lt_one.trans ht).ne'
   dsimp only
   rw[jS _ _ ab,i5];field_simp
 have b4:∫t in Ioi (1:D),(t:A)*(t:A)^(-s-1)=1/(s-1):=by
   have b6:k7 (fun t:D=>(t:A)*(t:A)^(-s-1))
       (fun t:D=>(t:A)^(-s)) (Ioi (1:D)):=fun t ht=>by
     have ab:(t:A)≠0:=by exact_mod_cast(zero_lt_one.trans ht).ne'
     dsimp only
     rw[jS _ _ ab,i5];field_simp
   rw[Ŀ measurableSet_Ioi b6,
     integral_Ioi_cpow_of_lt aR zero_lt_one,iD,jT]
   have b7:-s+1=-(s-1):=by ring
   rw[b7];field_simp
 have b2:ò (fun t:D=>a7 a t*(t:A)^(-s-1)) (Ioi (1:D)):=
   ba (cm a)
     (fun t ht=>by simpa[ı]using b1 t ht) hs
 have hL:=d9
   (fun t ht=>by simpa[ı]using b1 t ht) hs hsum
 have b5:∫t in Ioi (1:D),(a7 a t-(t:A))*(t:A)^(-s-1)=
     (∫t in Ioi (1:D),a7 a t*(t:A)^(-s-1))-1/(s-1):=by
   have bd:(fun t:D=>(a7 a t-(t:A))*(t:A)^(-s-1))=
       fun t:D=>a7 a t*(t:A)^(-s-1)-(t:A)*(t:A)^(-s-1):=by
     funext t;ring
   rw[bd,jJ b2 b3,b4]
 rw[hL,b5]
 field_simp
 ring
theorem bw (x:D):
   ai x=U x:=by
 unfold ai U
 have ab:P (⌊x⌋₊+1)=insert 0 (y 0 ⌊x⌋₊):=by
   ext n;simp only[ē,ė,Ų];omega
 rw[ab,è (by simp:(0:ℕ)∉y 0 ⌊x⌋₊)]
 simp
theorem aQ {t:D} (ht:1<=t):
   ai t<=6*t:=by
 rw[bw]
 have h:=k6 ht
 have ab:0<t:=zero_lt_one.trans_le ht
 have b2:Q 4<=1.4:=by
   have h4:Q 4=2*Q 2:=by
     rw[show(4:D)=2^2 by norm_num,ë];norm_num
   linarith[iE]
 have aR:Q t<=2*J t:=by
   have h1:=jb ab.le (by norm_num:(0:D)<1/2)
   rw[←s]at h1
   linarith
 have b1:J t*J t=t:=õ ab.le
 have h2:2*J t*Q t<=4*t:=by
   calc 2*J t*Q t
       <=2*J t*(2*J t):=
         i aR (by positivity)
     _=4*(J t*J t):=by ring
     _=4*t:=by rw[b1]
 nlinarith
end a8.a9.ar
end
noncomputable section
open Complex DirichletCharacter Finset a8.a9
open scoped ArithmeticFunction.vonMangoldt
namespace a8.a9.ag
def aj (s:A):A:=
 -deriv O s/O s
def al {q:ℕ} [NeZero q] (χ:Y A q) (s:A):A:=
 -deriv (ď χ) s/ď χ s
theorem de {z:A} (hz:‖z‖ <=1):
   0<=3+4*z.re+(z^2).re:=by
 have aR:z.re^2+z.im^2<=1:=by
   have h1:h z=‖z‖ ^2:=Ĝ z
   have h2:‖z‖ ^2<=1:=by nlinarith[norm_nonneg z]
   rw[Ū]at h1
   linarith
 have ab:(z^2).re=z.re^2-z.im^2:=by
   rw[sq,Ĕ]
   ring
 rw[ab]
 nlinarith[sq_nonneg (1+z.re)]
theorem bB {s:A} (hs:1<s.re):
   aj s=LSeries (fun n=>(Λ n:A)) s:=
 (a8.a9.cN hs).symm
theorem aS {q:ℕ} [NeZero q] (χ:Y A q)
   {s:A} (hs:1<s.re):
   al χ s=LSeries (fun n=>χ n*(Λ n:A)) s:=
 (a8.a9.cL χ hs).symm
lemma bc (f:ℕ->A) (σ t:D) (n:ℕ):
   p f ((σ:A)+I*(t:A)) n=
     p (fun m=>f m*(m:A)^(-(I*(t:A)))) (σ:A) n:=by
 rcases eq_or_ne n 0 with rfl | hn
 · simp[p]
 · simp only[p,hn,↓reduceIte]
   have ab:(n:A)≠0:=Nat.cast_ne_zero.mpr hn
   rw[jU _ _ ab,k5]
   ring
theorem cQ {q:ℕ} [NeZero q] (χ:Y A q)
   {σ:D} (hσ:1<σ) (t:D):
   3*al (1:Y A q) (σ:A)+
     4*al χ ((σ:A)+I*(t:A))+
     al (χ^2) ((σ:A)+2*I*(t:A))=
   LSeries (fun n=>(Λ n:A)*
     (3*(1:Y A q) n+
       4*χ n*(n:A)^(-(I*(t:A)))+
       (χ^2) n*(n:A)^(-(2*I*(t:A))))) (σ:A):=by
 have b3:1<(σ:A).re:=by simpa using hσ
 have b4:1<((σ:A)+I*(t:A)).re:=by simp[hσ]
 have b5:1<((σ:A)+2*I*(t:A)).re:=by simp[hσ]
 rw[aS (1:Y A q) b3,
     aS χ b4,
     aS (χ^2) b5]
 have b2:Đ (fun n=>(1:Y A q) n*(Λ n:A)) (σ:A):=
   (1:Y A q).LSeriesSummable_twist_vonMangoldt b3
 have b7:Đ (fun n=>χ n*(Λ n:A)) ((σ:A)+I*(t:A)):=
   χ.LSeriesSummable_twist_vonMangoldt b4
 have bd:Đ (fun n=>(χ^2) n*(Λ n:A)) ((σ:A)+2*I*(t:A)):=
   (χ^2).LSeriesSummable_twist_vonMangoldt b5
 have aR:∀n,p (fun m=>χ m*(Λ m:A)) ((σ:A)+I*(t:A)) n=
     p (fun m=>χ m*(Λ m:A)*(m:A)^(-(I*(t:A)))) (σ:A) n:=
   fun n=>bc _ σ t n
 have b1:∀n,p (fun m=>(χ^2) m*(Λ m:A)) ((σ:A)+2*I*(t:A)) n=
     p (fun m=>(χ^2) m*(Λ m:A)*(m:A)^(-(2*I*(t:A)))) (σ:A) n:=by
   intro n
   have h2:(σ:A)+2*I*(t:A)=(σ:A)+I*((2*t:D):A):=by push_cast;ring
   have bR:-(2*I*(t:A))=-(I*((2*t:D):A)):=by push_cast;ring
   rw[h2,bR]
   exact bc _ σ (2*t) n
 have ab:Summable (fun n=>
     p (fun m=>χ m*(Λ m:A)*(m:A)^(-(I*(t:A)))) (σ:A) n):=
   b7.congr aR
 have b6:Summable (fun n=>
     p (fun m=>(χ^2) m*(Λ m:A)*(m:A)^(-(2*I*(t:A)))) (σ:A) n):=
   bd.congr b1
 unfold LSeries
 rw[tsum_congr aR,tsum_congr b1,←tsum_mul_left,←tsum_mul_left,
     ←(b2.mul_left 3).tsum_add (ab.mul_left 4),
     ←((b2.mul_left 3).add (ab.mul_left 4)).tsum_add b6]
 refine tsum_congr fun n=> ?_
 rcases eq_or_ne n 0 with rfl | hn
 · simp[p]
 · simp only[p,hn,↓reduceIte]
   ring
lemma c2 {f:ℕ->A} (hf:Summable f)
   (ab:∀n,0<=(f n).re):0<=(∑' n,f n).re:=by
 have aR:Summable (fun n=>(f n).re):=Complex.reCLM.summable hf
 have heq:(∑' n,f n).re=∑' n,(f n).re:=by
   simpa[Ľ]using Complex.reCLM.map_tsum hf
 rw[heq]
 exact tsum_nonneg ab
lemma dA {n:ℕ} (hn:0<n) (t:D):
   ‖(n:A)^(-(I*(t:A)))‖ =1:=by
 have aR:(0:D)<(n:D):=by exact_mod_cast hn
 rw[x hn]
 have ab:(-(I*(t:A))).re=0:=by simp
 rw[ab,ib]
theorem cR {q:ℕ} [NeZero q] (χ:Y A q)
   {σ:D} (hσ:1<σ) (t:D):
   0<=3*(al (1:Y A q) (σ:A)).re+
       4*(al χ ((σ:A)+I*(t:A))).re+
       (al (χ^2) ((σ:A)+2*I*(t:A))).re:=by
 have aR:
     3*(al (1:Y A q) (σ:A)).re+
         4*(al χ ((σ:A)+I*(t:A))).re+
         (al (χ^2) ((σ:A)+2*I*(t:A))).re=
       (3*al (1:Y A q) (σ:A)+
         4*al χ ((σ:A)+I*(t:A))+
         al (χ^2) ((σ:A)+2*I*(t:A))).re:=by
   simp
 rw[aR,cQ χ hσ t]
 have f1:1<(σ:A).re:=by simpa using hσ
 have f2:1<((σ:A)+I*(t:A)).re:=by simp[hσ]
 have f3:1<((σ:A)+2*I*(t:A)).re:=by simp[hσ]
 have b7:Đ (fun n=>(1:Y A q) n*(Λ n:A)) (σ:A):=
   (1:Y A q).LSeriesSummable_twist_vonMangoldt f1
 have bd:Summable (fun n=>
     p (fun m=>χ m*(Λ m:A)*(m:A)^(-(I*(t:A)))) (σ:A) n):=
   (χ.LSeriesSummable_twist_vonMangoldt f2).congr (fun n=>bc _ σ t n)
 have bR:Summable (fun n=>
     p (fun m=>(χ^2) m*(Λ m:A)*(m:A)^(-(2*I*(t:A)))) (σ:A) n):=by
   refine((χ^2).LSeriesSummable_twist_vonMangoldt f3).congr fun n=> ?_
   have h2:(σ:A)+2*I*(t:A)=(σ:A)+I*((2*t:D):A):=by push_cast;ring
   have f0:-(2*I*(t:A))=-(I*((2*t:D):A)):=by push_cast;ring
   rw[h2,f0]
   exact bc _ σ (2*t) n
 have c0:Summable (p (fun n=>(Λ n:A)*
     (3*(1:Y A q) n+
       4*χ n*(n:A)^(-(I*(t:A)))+
       (χ^2) n*(n:A)^(-(2*I*(t:A))))) (σ:A)):=by
   refine(((b7.mul_left 3).add (bd.mul_left 4)).add bR).congr fun n=> ?_
   rcases eq_or_ne n 0 with rfl | hn
   · simp[p]
   · simp only[p,hn,↓reduceIte]
     ring
 refine c2 c0 fun n=> ?_
 rcases jv n with rfl | hn
 · simp[p]
 · simp only[p,hn.ne',↓reduceIte]
   have ab:(0:D)<(n:D):=by exact_mod_cast hn
   have b4:((n:A)^(σ:A))=(((n:D)^σ:D):A):=by
     rw[←Ĭ,Ă ab.le]
   rw[b4,div_eq_mul_inv,←kE]
   have b3:
       ((Λ n:A)*
         (3*(1:Y A q) n+
           4*χ n*(n:A)^(-(I*(t:A)))+
           (χ^2) n*(n:A)^(-(2*I*(t:A))))*
         ((((n:D)^σ)⁻¹:D):A)).re=
       (Λ n*((n:D)^σ)⁻¹)*
         (3*(1:Y A q) n+
           4*χ n*(n:A)^(-(I*(t:A)))+
           (χ^2) n*(n:A)^(-(2*I*(t:A)))).re:=by
     have b1:
         (Λ n:A)*
           (3*(1:Y A q) n+
             4*χ n*(n:A)^(-(I*(t:A)))+
             (χ^2) n*(n:A)^(-(2*I*(t:A))))*
           ((((n:D)^σ)⁻¹:D):A)=
         (((Λ n*((n:D)^σ)⁻¹:D):A))*
           (3*(1:Y A q) n+
             4*χ n*(n:A)^(-(I*(t:A)))+
             (χ^2) n*(n:A)^(-(2*I*(t:A)))):=by
       push_cast;ring
     rw[b1,Ž]
   rw[b3]
   refine mul_nonneg (mul_nonneg Ä
     (inv_nonneg.mpr (r ab.le σ))) ?_
   by_cases hu:IsUnit (n:ZMod q)
   · set z:A:=χ (n:ZMod q)*(n:A)^(-(I*(t:A)))
     have eR:(χ^2) (n:ZMod q)*(n:A)^(-(2*I*(t:A)))=z^2:=by
       have b5:(n:A)^(-(2*I*(t:A)))=((n:A)^(-(I*(t:A))))^2:=by
         rw[sq,←jU _ _ (Nat.cast_ne_zero.mpr hn.ne')]
         congr 1;ring
       rw[sq,l9,b5]
       dsimp only[z]
       ring
     have h1:(1:Y A q) (n:ZMod q)=1:=jB hu
     have b2:‖z‖ <=1:=by
       rw[norm_mul,dA hn t,mul_one]
       exact χ.norm_le_one _
     have b6:
         (3*(1:Y A q) n+
           4*χ n*(n:A)^(-(I*(t:A)))+
           (χ^2) n*(n:A)^(-(2*I*(t:A)))).re=
         3+4*z.re+(z^2).re:=by
       rw[h1,eR]
       have h4:4*χ (n:ZMod q)*(n:A)^(-(I*(t:A)))=4*z:=by
         dsimp only[z];ring
       rw[h4]
       simp
     rw[b6]
     exact de b2
   · rw[ů _ hu,ů _ hu,ů _ hu]
     simp
theorem cO {q:ℕ} [NeZero q] {σ:D} (hσ:1<σ):
   (al (1:Y A q) (σ:A)).re<=(aj (σ:A)).re:=by
 have hs:1<(σ:A).re:=by simpa using hσ
 rw[aS (1:Y A q) hs,bB hs]
 have ab:Đ (fun n=>(1:Y A q) n*(Λ n:A)) (σ:A):=
   (1:Y A q).LSeriesSummable_twist_vonMangoldt hs
 have aR:Đ (fun n=>(Λ n:A)) (σ:A):=
   Þ hs
 have b3:0<=(LSeries (fun n=>(Λ n:A)) (σ:A)-
     LSeries (fun n=>(1:Y A q) n*(Λ n:A)) (σ:A)).re:=by
   unfold LSeries
   rw[←ma aR ab]
   refine c2 (mn aR ab) fun n=> ?_
   rcases jv n with rfl | hn
   · simp[p]
   · simp only[p,hn.ne',↓reduceIte]
     have b1:(0:D)<(n:D):=by exact_mod_cast hn
     have b2:((n:A)^(σ:A))=(((n:D)^σ:D):A):=by
       rw[←Ĭ,Ă b1.le]
     rw[b2]
     by_cases hu:IsUnit (n:ZMod q)
     · rw[jB hu,one_mul,sub_self,jj]
     · rw[ů _ hu,zero_mul,zero_div,sub_zero,←ŷ,
         é]
       exact div_nonneg Ä (r b1.le σ)
 simpa[Ļ]using b3
theorem cM {q:ℕ} [NeZero q] (χ:Y A q)
   {σ:D} (hσ:1<σ) (t:D):
   0<=3*(aj (σ:A)).re+
       4*(al χ ((σ:A)+I*(t:A))).re+
       (al (χ^2) ((σ:A)+2*I*(t:A))).re:=by
 have h1:=cR χ hσ t
 have h2:=cO (q:=q) hσ
 linarith
theorem df {σ:D} (hσ:1<σ) (t:D):
   0<=3*(aj (σ:A)).re+
       4*(aj ((σ:A)+I*(t:A))).re+
       (aj ((σ:A)+2*I*(t:A))).re:=by
 have h:=cM (1:Y A 1) hσ t
 have hL:∀s:A,al (1:Y A 1) s=aj s:=fun s=>by
   unfold al aj
   rw[ic]
 rw[one_pow,hL,hL]at h
 exact h
end a8.a9.ag
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace a8.a9.aw
theorem integral_inv_sq_add_sq {c:D} (hc:0<c):
   ∫t:D,(c^2+t^2)⁻¹=L/c:=by
 have h1:(fun t:D=>(c^2+t^2)⁻¹)=
     fun t:D=>(c^2)⁻¹*(1+(c⁻¹*t)^2)⁻¹:=by
   funext t
   have ab:c^2≠0:=pow_ne_zero 2 hc.ne'
   field_simp[hc.ne',ab]
 rw[h1,ī,
   MeasureTheory.Measure.integral_comp_mul_left (fun x:D=>(1+x^2)⁻¹) c⁻¹,
   integral_univ_inv_one_add_sq]
 simp only[inv_inv,smul_eq_mul,abs_of_pos hc]
 field_simp[hc.ne']
theorem bb {c:D} (hc:0<c):
   ş (fun t:D=>(c^2+t^2)⁻¹):=by
 have h1:ş (fun x:D=>(1+x^2)⁻¹):=integrable_inv_one_add_sq
 have h2:ş (fun t:D=>(1+(c⁻¹*t)^2)⁻¹):=
   h1.comp_mul_left' (inv_ne_zero hc.ne')
 refine(h2.const_mul (c^2)⁻¹).congr (Eventually.of_forall fun t=> ?_)
 have ab:c^2≠0:=pow_ne_zero 2 hc.ne'
 field_simp[hc.ne',ab]
def aA (y c t:D):A:=
 (y:A)^((c:A)+I*(t:A))/
   (((c:A)+I*(t:A))*((c:A)+1+I*(t:A)))
def bg (y c:D):A:=
 ((2*L:D):A)⁻¹*∫t:D,aA y c t
lemma bG (c t:D):
   ‖(c:A)+I*(t:A)‖ ^2=c^2+t^2:=by
 rw[←Ĝ,Ū]
 simp[sq]
lemma aZ {y c:D} (hy:0<y) (hc:0<c) (t:D):
   ‖aA y c t‖ <=y^c*(c^2+t^2)⁻¹:=by
 unfold aA
 rw[norm_div,norm_mul,â hy]
 have b1:((c:A)+I*(t:A)).re=c:=by simp
 rw[b1]
 have hle:‖(c:A)+I*(t:A)‖ <=‖(c:A)+1+I*(t:A)‖ :=by
   have b2:‖(c:A)+I*(t:A)‖ ^2<=‖(c:A)+1+I*(t:A)‖ ^2:=by
     have h1:‖(c:A)+I*(t:A)‖ ^2=c^2+t^2:=bG c t
     have h2:‖(c:A)+1+I*(t:A)‖ ^2=(c+1)^2+t^2:=by
       have:(c:A)+1+I*(t:A)=((c+1:D):A)+I*(t:A):=by push_cast;ring
       rw[this,bG]
     nlinarith
   nlinarith[norm_nonneg ((c:A)+I*(t:A)),norm_nonneg ((c:A)+1+I*(t:A))]
 have ab:0<c^2+t^2:=by positivity
 have aR:c^2+t^2<=‖(c:A)+I*(t:A)‖ *‖(c:A)+1+I*(t:A)‖ :=by
   calc c^2+t^2=‖(c:A)+I*(t:A)‖ *‖(c:A)+I*(t:A)‖ :=by
         rw[←sq,bG]
     _<=‖(c:A)+I*(t:A)‖ *‖(c:A)+1+I*(t:A)‖ :=
         i hle (norm_nonneg _)
 rw[←div_eq_mul_inv]
 exact div_le_div_of_nonneg_left (r hy.le c) ab aR
theorem dj {y c:D} (hy:0<y) (hc:0<c):
   Continuous (aA y c):=by
 unfold aA
 have aR:(y:A)≠0:=by exact_mod_cast hy.ne'
 have hpow:Continuous (fun t:D=>(y:A)^((c:A)+I*(t:A))):=by
   have ab:(fun t:D=>(y:A)^((c:A)+I*(t:A)))=
       fun t:D=>cexp (kj (y:A)*((c:A)+I*(t:A))):=
     funext fun t=>Ö aR _
   rw[ab];fun_prop
 refine hpow.div (by fun_prop) fun t=>mul_ne_zero ?_ ?_
 · intro h
   have:=congrArg j h
   simp at this;linarith
 · intro h
   have:=congrArg j h
   simp at this;linarith
theorem dk {y c:D} (hy:0<y) (hc:0<c):
   ş (aA y c):=
 ((bb hc).const_mul (y^c)).mono'
   (dj hy hc).aestronglyMeasurable
   (Eventually.of_forall (aZ hy hc))
set_option maxHeartbeats 2000000 in
theorem dw {y c:D} (hy:0<y) (hc:0<c):
   bg y c=((max (1-1/y) 0:D):A):=by
 let h:D->A:=fun u=>
   ((E (-c*max u 0)-E (-(c+1)*max u 0):D):A)
 have b4:Continuous h:=by
   dsimp only[h];fun_prop
 have aR:∀u≤(0:D),h u=0:=by
   intro u hu
   simp[h,max_eq_right hu]
 have b6:∀u:D,0<u->
     h u=cexp (-(c:A)*(u:A))-cexp (-((c+1:D):A)*(u:A)):=by
   intro u hu
   simp only[h,max_eq_left hu.le,l5,l6]
   push_cast
   rfl
 have b5:ş h:=by
   rw[←integrableOn_univ,←jC (a:=(0:D)),integrableOn_union]
   constructor
   · refine(integrableOn_zero (μ:=volume) (s:=Iic (0:D))).congr_fun
       (fun u hu=>(aR u hu).symm) measurableSet_Iic
   · have fh:ò (fun u:D=>cexp (-(c:A)*(u:A))) (Ioi 0):=
       integrableOn_exp_mul_complex_Ioi (by simp[hc]) 0
     have fi:ò (fun u:D=>cexp (-((c+1:D):A)*(u:A))) (Ioi 0):=
       integrableOn_exp_mul_complex_Ioi (by simp;linarith) 0
     exact(fh.sub fi).congr_fun (fun u hu=>(b6 u hu).symm) measurableSet_Ioi
 have bR:∀ξ:D,ņ h ξ=
     1/(((c:A)+I*((2*L*ξ:D):A))*
          ((c:A)+1+I*((2*L*ξ:D):A))):=by
   intro ξ
   rw[Real.fourier_eq']
   have f5:∫u:D,cexp (((-2*L*inner D u ξ:D):A)*I)•h u=
       (∫u in Iic (0:D),cexp (((-2*L*inner D u ξ:D):A)*I)•h u)+
       (∫u in Ioi (0:D),cexp (((-2*L*inner D u ξ:D):A)*I)•h u):=by
     have b3:ş (fun u:D=>
         cexp (((-2*L*inner D u ξ:D):A)*I)•h u):=by
       refine b5.norm.mono' ?_ (Eventually.of_forall fun u=> ?_)
       · exact((by fun_prop:Continuous fun u:D=>
           cexp (((-2*L*inner D u ξ:D):A)*I)).smul b4).aestronglyMeasurable
       · rw[smul_eq_mul,norm_mul,jc,one_mul]
     rw[←cl (kk le_rfl) measurableSet_Ioi
       b3.integrableOn b3.integrableOn,jC,la]
   rw[f5]
   have f7:∫u in Iic (0:D),cexp (((-2*L*inner D u ξ:D):A)*I)•h u=0:=by
     refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=> ?_
     rw[aR u hu,smul_zero]
   rw[f7,zero_add]
   set a₁:A:=-((c:A)+I*((2*L*ξ:D):A))
   set a₂:A:=-((c:A)+1+I*((2*L*ξ:D):A))
   have b7:a₁.re<0:=by simp[a₁,hc]
   have bd:a₂.re<0:=by simp[a₂];linarith
   have f2:k7
       (fun u:D=>cexp (((-2*L*inner D u ξ:D):A)*I)•h u)
       (fun u:D=>cexp (a₁*(u:A))-cexp (a₂*(u:A))) (Ioi 0):=by
     intro u hu
     dsimp only
     rw[smul_eq_mul,b6 u hu,mul_sub,←iy,←iy]
     have b1:inner D u ξ=u*ξ:=by simp[mul_comm]
     rw[b1]
     congr 1
     · congr 1;dsimp only[a₁];push_cast;ring
     · congr 1;dsimp only[a₂];push_cast;ring
   rw[Ŀ measurableSet_Ioi f2,
     jJ (integrableOn_exp_mul_complex_Ioi b7 0) (integrableOn_exp_mul_complex_Ioi bd 0),
     integral_exp_mul_complex_Ioi b7 0,integral_exp_mul_complex_Ioi bd 0]
   simp only[ks,mul_zero,k8]
   have f3:(c:A)+I*((2*L*ξ:D):A)≠0:=by
     intro h0;have:=congrArg j h0;simp at this;linarith
   have f4:(c:A)+1+I*((2*L*ξ:D):A)≠0:=by
     intro h0;have:=congrArg j h0;simp at this;linarith
   dsimp only[a₁,a₂]
   field_simp[f3,f4]
   ring
 have eR:ş (ņ h):=by
   have fc:ņ h=fun ξ:D=>
       1/(((c:A)+I*((2*L*ξ:D):A))*
            ((c:A)+1+I*((2*L*ξ:D):A))):=funext bR
   rw[fc]
   have fb:ş (fun ξ:D=>(c^2+(2*L*ξ)^2)⁻¹):=
     (bb hc).comp_mul_left' (mul_ne_zero two_ne_zero Ż)
   refine fb.mono' ?_ (Eventually.of_forall fun ξ=> ?_)
   · have f6:Continuous (fun ξ:D=>
         1/(((c:A)+I*((2*L*ξ:D):A))*
              ((c:A)+1+I*((2*L*ξ:D):A)))):=by
       refine continuous_const.div (by fun_prop) fun ξ=>mul_ne_zero ?_ ?_
       · intro h0;have:=congrArg j h0;simp at this;linarith
       · intro h0;have:=congrArg j h0;simp at this;linarith
     exact f6.aestronglyMeasurable
   · have h0:=aZ one_pos hc (2*L*ξ)
     simpa[aA,jT]using h0
 have hinv:=b5.fourierInv_fourier_eq eR (b4.continuousAt (x:=Q y))
 rw[Real.fourierInv_eq']at hinv
 have ff:∫ξ:D,cexp (((2*L*inner D ξ (Q y):D):A)*I)•
     ņ h ξ=
     ((2*L:D):A)⁻¹*
       ∫t:D,cexp (I*(t:A)*(Q y:A))/
         (((c:A)+I*(t:A))*((c:A)+1+I*(t:A))):=by
   have fe:(fun ξ:D=>
       cexp (((2*L*inner D ξ (Q y):D):A)*I)•
         ņ h ξ)=
       fun ξ:D=>(fun t:D=>cexp (I*(t:A)*(Q y:A))/
         (((c:A)+I*(t:A))*((c:A)+1+I*(t:A)))) (2*L*ξ):=by
     funext ξ
     rw[bR ξ,smul_eq_mul,mul_one_div]
     have b1:inner D ξ (Q y)=Q y*ξ:=rfl
     rw[b1]
     congr 2
     push_cast;ring
   rw[fe]
   have hcomp:=MeasureTheory.Measure.integral_comp_mul_left
     (fun t:D=>cexp (I*(t:A)*(Q y:A))/
       (((c:A)+I*(t:A))*((c:A)+1+I*(t:A)))) (2*L)
   rw[hcomp]
   have f8:0<2*L:=by positivity
   rw[abs_of_pos (inv_pos.mpr f8),mb,kE]
 rw[ff]at hinv
 have c0:(y:A)≠0:=by exact_mod_cast hy.ne'
 have hmul:=congrArg ((y:A)^(c:A)* ·) hinv
 have f9:(y:A)^(c:A)*(((2*L:D):A)⁻¹*
     ∫t:D,cexp (I*(t:A)*(Q y:A))/
       (((c:A)+I*(t:A))*((c:A)+1+I*(t:A))))=
     bg y c:=by
   unfold bg
   rw[mul_left_comm,←ī]
   congr 1
   refine kY (Eventually.of_forall fun t=> ?_)
   dsimp only
   unfold aA
   rw[mul_div_assoc',Ö c0,Ö c0,
     ←Ġ hy.le,←iy]
   congr 2;ring
 have fa:(y:A)^(c:A)*h (Q y)=((max (1-1/y) 0:D):A):=by
   rw[←Ă hy.le]
   by_cases ab:1<=y
   · have f0:0<=Q y:=î ab
     have b2:max (1-1/y) 0=1-1/y:=by
       rw[max_eq_left]
       have:1/y<=1:=(div_le_one hy).mpr ab
       linarith
     rw[b2]
     dsimp only[h]
     rw[max_eq_left f0,←ń]
     congr 1
     have h1:y^c*E (-c*Q y)=1:=by
       rw[ū hy,←č]
       have:Q y*c+-c*Q y=0:=by ring
       rw[this,Ň]
     have h2:y^c*E (-(c+1)*Q y)=1/y:=by
       rw[ū hy,←č]
       have:Q y*c+-(c+1)*Q y=-Q y:=by ring
       rw[this,ij,j3 hy,one_div]
     rw[mul_sub,h1,h2]
   · push Not at ab
     have f1:Q y<=0:=ls hy.le ab.le
     have b2:max (1-1/y) 0=0:=by
       rw[max_eq_right]
       have:1<=1/y:=(one_le_div hy).mpr ab.le
       linarith
     rw[b2,aR (Q y) f1,mul_zero,ks]
 rw[f9,fa]at hmul
 exact hmul
lemma dD {f:D->A} (hf:ş f) {T:D} (hT:0<T):
   (∫t in(-T)..T,f t)-(∫t:D,f t)=
     -((∫t in Iic (-T),f t)+(∫t in Ioi T,f t)):=by
 have h1:(∫t in Iic (-T),f t)+(∫t in Ioc (-T) T,f t)=∫t in Iic T,f t:=by
   rw[←cl (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
     hf.integrableOn hf.integrableOn,Set.Iic_union_Ioc_eq_Iic (by linarith)]
 have h2:(∫t in Iic T,f t)+(∫t in Ioi T,f t)=∫t:D,f t:=by
   rw[←cl (kk le_rfl) measurableSet_Ioi
     hf.integrableOn hf.integrableOn,jC,la]
 rw[iU (by linarith:-T<=T)]
 linear_combination h1+h2
lemma cj {T:D} (hT:0<T):
   ∫t in Ioi T,(t^2)⁻¹=1/T:=by
 have ab:k7 (fun t:D=>(t^2)⁻¹) (fun t:D=>t^(-2:D)) (Ioi T):=by
   intro t ht
   dsimp only
   have aR:0<t:=hT.trans ht
   rw[ģ aR.le,show(2:D)=((2:ℕ):D) by norm_num,ÿ]
 rw[Ŀ measurableSet_Ioi ab,
   integral_Ioi_rpow_of_lt (by norm_num:(-2:D)< -1) hT]
 have hpow:T^(-2+1:D)=T⁻¹:=by
   rw[show(-2+1:D)=-1 by norm_num,kP]
 rw[hpow]
 field_simp[hT.ne']
 ring
lemma dz (g:D->D) (T:D):
   ∫t in Iic (-T),g (-t)=∫t in Ioi T,g t:=by
 rw[←kK measurableSet_Iic,←kF _ volume,
   ←j4,←kK measurableSet_Ici]
 refine kY (Eventually.of_forall fun t=> ?_)
 by_cases ht:T<=t
 · have h1:-t∈Iic (-T):=by simp[ht]
   have h2:t∈Ici T:=ht
   simp[jd h1,jd h2]
 · have h1:-t∉Iic (-T):=by simp[ht]
   have h2:t∉Ici T:=ht
   simp[iI h1,iI h2]
lemma bE (x:D):0<=a8.a9.ai x:=
 ũ fun _ _=>Ä
theorem aQ {x:D} (hx:1<=x):
   a8.a9.ai x<=6*x:=by
 have ab:0<x:=by linarith
 have b1:a8.a9.ai x=U x:=by
   unfold a8.a9.ai U
   rw[Nat.range_succ_eq_Icc_zero,←Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
   simp
 rw[b1]
 have h1:=k6 hx
 have b2:Q 4<=2:=by
   have h4:(4:D)=2^2:=by norm_num
   rw[h4,ë];push_cast
   linarith[iE]
 have aR:0<J x:=Real.sqrt_pos.mpr ab
 have b3:Q x<=2*J x:=by
   have h2:Q x=2*Q (J x):=by
     rw[ir ab.le];ring
   have h3:Q (J x)<=J x-1:=
     Õ aR
   linarith
 have b4:J x*J x=x:=õ ab.le
 nlinarith
set_option maxHeartbeats 2000000 in
theorem di {c:D} (hc:1<c):
   ∑' n:ℕ,Λ n*(n:D)^(-c)<=6*c/(c-1):=by
 have f6:0<c:=by linarith
 have f3:Summable (fun n:ℕ=>Λ n*(n:D)^(-c)):=by
   have h:=(ar.bz
     (a:=fun n=>Λ n) (by simp) (fun _=>Ä) (c:A)).mp
     (Þ (by simpa using hc))
   simpa using h
 refine f3.tsum_le_of_sum_range_le fun N=> ?_
 by_cases hN:N<=1
 · interval_cases N<;>simp[div_nonneg (by positivity:0<=6*c) (by linarith:0<=c-1)]
 · push Not at hN
   set M:ℕ:=N-1
   have f5:1<=M:=by omega
   have ab:(1:D)<=(M:D):=by exact_mod_cast f5
   have eR:∑n∈P N,Λ n*(n:D)^(-c)=
       ∑n∈K 1 M,Λ n*(n:D)^(-c):=by
     have b1:P N=insert 0 (K 1 M):=by
       ext k;simp only[ē,ė,R];omega
     rw[b1,è (by simp)]
     simp
   rw[eR]
   have hab:=ar.c6 (fun n=>(Λ n:A)) ab (c:A)
   have b3:=congrArg j hab
   have f4:(∑n∈K 1 ⌊(M:D)⌋₊,(Λ n:A)*(n:A)^(-(c:A))).re=
       ∑n∈K 1 M,Λ n*(n:D)^(-c):=by
     rw[Į,mm]
     refine Ã rfl fun n hn=> ?_
     have f7:(0:D)<(n:D):=Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
     have hpow:(n:A)^(-(c:A))=(((n:D)^(-c):D):A):=by
       rw[←Ĭ,Ă f7.le];simp
     rw[hpow,←ń,é]
   have b2:∀t:D,ar.a7 (fun n=>(Λ n:A)) t=
       (a8.a9.ai t:A):=fun t=>by
     unfold ar.a7 a8.a9.ai
     rw[kG]
     have b1:P (⌊t⌋₊+1)=insert 0 (K 1 ⌊t⌋₊):=by
       ext k;simp only[ē,ė,R];omega
     rw[b1,è (by simp)];simp
   have f0:((M:D):A)^(-(c:A))=(((M:D)^(-c):D):A):=by
     rw[Ă (by linarith)];simp
   have bd:(∫t in(1:D)..(M:D),
       ar.a7 (fun n=>(Λ n:A)) t*(t:A)^(-(c:A)-1)).re=
       ∫t in(1:D)..(M:D),a8.a9.ai t*t^(-c-1):=by
     have c0:k7
         (fun t:D=>ar.a7 (fun n=>(Λ n:A)) t*(t:A)^(-(c:A)-1))
         (fun t:D=>((a8.a9.ai t*t^(-c-1):D):A)) (Z 1 M):=by
       intro t ht
       dsimp only
       rw[ì ab]at ht
       have aR:0<t:=by linarith[ht.1]
       rw[b2 t,ń]
       congr 1
       rw[Ă aR.le];simp
     rw[Ò c0,iP,é]
   rw[f4,b2 M,f0,Ō,←ń,é,
     Ž,bd]at b3
   rw[b3]
   have fa:a8.a9.ai M*(M:D)^(-c)<=6*(M:D)^(1-c):=by
     have h1:a8.a9.ai M<=6*(M:D):=aQ ab
     have hpow:(M:D)*(M:D)^(-c)=(M:D)^(1-c):=by
       calc(M:D)*(M:D)^(-c)=(M:D)^(1:D)*(M:D)^(-c):=by rw[ı]
         _=(M:D)^(1+-c):=(f (by linarith) _ _).symm
         _=(M:D)^(1-c):=by rw[sub_eq_add_neg]
     calc a8.a9.ai M*(M:D)^(-c)
         <=(6*(M:D))*(M:D)^(-c):=
           À h1 (r (by linarith) _)
       _=6*((M:D)*(M:D)^(-c)):=by ring
       _=6*(M:D)^(1-c):=by rw[hpow]
   have b7:∫t in(1:D)..(M:D),a8.a9.ai t*t^(-c-1)<=
       ∫t in(1:D)..(M:D),6*t^(-c):=by
     have f1:IntervalIntegrable (fun t:D=>a8.a9.ai t*t^(-c-1))
         volume (1:D) M:=by
       refine(intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr ?_
       refine Integrable.mono'
         (kL (C:=6*(M:D)) (hs:=measure_Ioc_lt_top.ne)) ?_ ?_
       · have hm:Measurable a8.a9.ai:=by
           have h:a8.a9.ai=
               (fun k:ℕ=>∑n∈P (k+1),Λ n)∘i4:=rfl
           rw[h];exact lr (measurable_of_countable _) ja
         exact(hm.mul (measurable_id.pow_const _)).aestronglyMeasurable
       · refine ĝ measurableSet_Ioc fun t ht=> ?_
         have b4:1<=t:=ht.1.le
         have aR:0<t:=by linarith
         have bR:t^(-c-1)<=1:=by
           calc t^(-c-1)<=t^(0:D):=Ú b4 (by linarith)
             _=1:=ib t
         rw[Æ (mul_nonneg (bE t)
           (r aR.le _))]
         calc a8.a9.ai t*t^(-c-1)
             <=a8.a9.ai t*1:=
               i bR (bE t)
           _=a8.a9.ai t:=mul_one _
           _<=6*t:=aQ b4
           _<=6*(M:D):=by linarith[ht.2]
     have f2:IntervalIntegrable (fun t:D=>6*t^(-c)) volume (1:D) M:=by
       have b6:ContinuousOn (fun t:D=>6*t^(-c)) (Z 1 M):=by
         rw[ì ab]
         exact continuousOn_const.mul
           (continuousOn_id.rpow_const fun t ht=>jY (by simp;linarith[ht.1]))
       exact b6.intervalIntegrable
     refine Ą ab f1 f2 fun t ht=> ?_
     have aR:0<t:=by linarith[ht.1]
     have hpow:t*t^(-c-1)=t^(-c):=by
       calc t*t^(-c-1)=t^(1:D)*t^(-c-1):=by rw[ı]
         _=t^(1+(-c-1)):=(f aR _ _).symm
         _=t^(-c):=by congr 1;ring
     calc a8.a9.ai t*t^(-c-1)
         <=(6*t)*t^(-c-1):=
           À (aQ ht.1) (r aR.le _)
       _=6*(t*t^(-c-1)):=by ring
       _=6*t^(-c):=by rw[hpow]
   have b5:∫t in(1:D)..(M:D),6*t^(-c)=
       6*(1-(M:D)^(1-c))/(c-1):=by
     rw[Ç,
       integral_rpow (i3 ⟨by linarith,fun h=>by
         rw[ì ab]at h;linarith[h.1]⟩)]
     rw[jH]
     have heq:-c+1=1-c:=by ring
     rw[heq]
     field_simp[show c-1≠0 by linarith,show 1-c≠0 by linarith]
     ring
   have f8:a8.a9.ai M*(M:D)^(-c)+
       c*∫t in(1:D)..(M:D),a8.a9.ai t*t^(-c-1)<=
       6*(M:D)^(1-c)+c*(6*(1-(M:D)^(1-c))/(c-1)):=by
     linarith[i (b7.trans_eq b5) f6.le]
   have f9:6*(M:D)^(1-c)+c*(6*(1-(M:D)^(1-c))/(c-1))=
       6*c/(c-1)-6*(M:D)^(1-c)/(c-1):=by
     field_simp[show c-1≠0 by linarith]
     ring
   have fb:0<=6*(M:D)^(1-c)/(c-1):=
     div_nonneg (mul_nonneg (by norm_num) (r (by linarith) _)) (by linarith)
   linarith
def aM {q:ℕ} [NeZero q] (χ:Y A q) (x:D):A:=
 ∑n∈P (⌊x⌋₊+1),(Λ n:A)*χ n*((max (x-(n:D)) 0:D):A)
def aC {q:ℕ} [NeZero q] (χ:Y A q) (x c T:D):A:=
 ((2*L:D):A)⁻¹*
   ∫t in(-T)..T,
     ag.al χ ((c:A)+I*(t:A))*
       (x:A)^((c:A)+1+I*(t:A))/
       (((c:A)+I*(t:A))*((c:A)+1+I*(t:A)))
lemma ep {q:ℕ} [NeZero q] (χ:Y A q) {x:D} (hx:0<x):
   HasSum (fun n:ℕ=>
     if n=0 then(0:A)
     else(Λ n:A)*χ n*((x:A)*((max (1-(n:D)/x) 0:D):A)))
     (aM χ x):=by
 have b1:∑n∈P (⌊x⌋₊+1),
     (if n=0 then(0:A)
      else(Λ n:A)*χ n*((x:A)*((max (1-(n:D)/x) 0:D):A)))=aM χ x:=by
   unfold aM
   refine Ã rfl fun n _=> ?_
   rcases eq_or_ne n 0 with rfl | ab
   · simp
   · rw[if_neg ab,←ń]
     congr 2
     rw[mul_max_of_nonneg _ _ hx.le,mul_sub,mul_one,mul_div_cancel₀ _ hx.ne',mul_zero]
 rw[←b1]
 refine hasSum_sum_of_ne_finset_zero fun n hn=> ?_
 have b3:⌊x⌋₊+1<=n:=by simpa using hn
 have ab:n≠0:=by omega
 rw[if_neg ab]
 have b2:x<(n:D):=by
   have h1:=ŋ x
   have h2:((⌊x⌋₊+1:ℕ):D)<=n:=by exact_mod_cast b3
   push_cast at h2;linarith
 have aR:max (1-(n:D)/x) 0=0:=
   max_eq_right (by rw[sub_nonpos,one_le_div hx];exact b2.le)
 rw[aR];simp
lemma ds {q:ℕ} [NeZero q] (χ:Y A q)
   {c:D} (hc:1<c) (t:D):
   ‖ag.al χ ((c:A)+I*(t:A))‖ <=
     ∑' n:ℕ,Λ n*(n:D)^(-c):=by
 have hs:1<((c:A)+I*(t:A)).re:=by simp[hc]
 rw[ag.aS χ hs]
 have ab:Đ (fun n=>χ n*(Λ n:A)) ((c:A)+I*(t:A)):=
   χ.LSeriesSummable_twist_vonMangoldt hs
 have aR:Summable (fun n:ℕ=>Λ n*(n:D)^(-c)):=by
   have h:=(ar.bz
     (a:=fun n=>Λ n) (by simp) (fun _=>Ä) (c:A)).mp
     (Þ (by simpa using hc))
   simpa using h
 unfold LSeries
 refine(norm_tsum_le_tsum_norm ab.norm).trans (ab.norm.tsum_le_tsum (fun n=> ?_) aR)
 rcases jv n with rfl | hn
 · simp[p]
 · simp only[p,hn.ne',↓reduceIte,norm_div,norm_mul,È,
     Æ Ä,
     x hn]
   have b2:((c:A)+I*(t:A)).re=c:=by simp
   have b1:(0:D)<(n:D):=by exact_mod_cast hn
   rw[b2,ģ b1.le,div_eq_mul_inv]
   calc‖χ (n:ZMod q)‖ *Λ n*((n:D)^c)⁻¹
       <=1*Λ n*((n:D)^c)⁻¹:=by
         gcongr;exact χ.norm_le_one _
     _=Λ n*((n:D)^c)⁻¹:=by ring
set_option maxHeartbeats 2000000 in
theorem dq {q:ℕ} [NeZero q] (χ:Y A q)
   {x c:D} (hx:0<x) (hc:1<c):
   aM χ x=
     ((2*L:D):A)⁻¹*
       ∫t:D,
         ag.al χ ((c:A)+I*(t:A))*
           (x:A)^((c:A)+1+I*(t:A))/
           (((c:A)+I*(t:A))*((c:A)+1+I*(t:A))):=by
 have aR:0<c:=by linarith
 have b2:(x:A)≠0:=by exact_mod_cast hx.ne'
 let F:ℕ->D->A:=fun n t=>
   if n=0 then 0
   else(Λ n:A)*χ n*(x:A)*aA (x/(n:D)) c t
 have b6:∀n:ℕ,ş (F n):=fun n=>by
   by_cases hn:n=0
   · subst hn;simp[F]
   · simp only[F,hn,↓reduceIte]
     have ab:(0:D)<(n:D):=Nat.cast_pos.mpr (ö hn)
     exact(dk (div_pos hx ab) aR).const_mul _
 have eR:Summable (fun n:ℕ=>Λ n*(n:D)^(-c)):=by
   have h:=(ar.bz
     (a:=fun n=>Λ n) (by simp) (fun _=>Ä) (c:A)).mp
     (Þ (by simpa using hc))
   simpa using h
 have b3:Summable (fun n:ℕ=>∫t:D,‖F n t‖):=by
   refine iu (fun n=>integral_nonneg fun _=>norm_nonneg _) (fun n=> ?_)
     (eR.mul_left (x^(c+1)*(L/c)))
   by_cases hn:n=0
   · subst hn;simp[F]
   · simp only[F,hn,↓reduceIte]
     have ab:(0:D)<(n:D):=Nat.cast_pos.mpr (ö hn)
     calc∫t:D,‖(Λ n:A)*χ n*(x:A)*aA (x/(n:D)) c t‖
         <=∫t:D,(Λ n*x*(x/(n:D))^c)*(c^2+t^2)⁻¹:=by
           refine jX (Eventually.of_forall fun _=>norm_nonneg _)
             ((bb aR).const_mul _) (Eventually.of_forall fun t=> ?_)
           dsimp only
           rw[norm_mul,norm_mul,norm_mul,È,È,
             Æ Ä,Æ hx.le]
           calc Λ n*‖χ n‖ *x*‖aA (x/(n:D)) c t‖
               <=Λ n*1*x*((x/(n:D))^c*(c^2+t^2)⁻¹):=by
                 gcongr
                 ·exact χ.norm_le_one _
                 ·exact aZ (div_pos hx ab) aR t
             _=Λ n*x*(x/(n:D))^c*(c^2+t^2)⁻¹:=by ring
       _=(Λ n*x*(x/(n:D))^c)*(L/c):=by
           rw[ī,integral_inv_sq_add_sq aR]
       _=x^(c+1)*(L/c)*(Λ n*(n:D)^(-c)):=by
           rw[jG hx.le ab.le,f hx,ı,
             ģ ab.le,div_eq_mul_inv]
           ring
 have b1:=hasSum_integral_of_summable_integral_norm b6 b3
 have b5:∀t:D,∑' n:ℕ,F n t=
     ag.al χ ((c:A)+I*(t:A))*
       (x:A)^((c:A)+1+I*(t:A))/
       (((c:A)+I*(t:A))*((c:A)+1+I*(t:A))):=by
   intro t
   have hs:1<((c:A)+I*(t:A)).re:=by simp[hc]
   rw[ag.aS χ hs]
   set W:A:=(x:A)^((c:A)+1+I*(t:A))/
     (((c:A)+I*(t:A))*((c:A)+1+I*(t:A)))
   have c0:Đ (fun n=>χ n*(Λ n:A)) ((c:A)+I*(t:A)):=
     χ.LSeriesSummable_twist_vonMangoldt hs
   have h1:=(c0.hasSum.mul_right W).tsum_eq
   rw[mul_div_assoc]
   change∑' n:ℕ,F n t=(∑' n:ℕ,p (fun m=>χ m*(Λ m:A)) ((c:A)+I*(t:A)) n)*W
   rw[←h1]
   refine tsum_congr fun n=> ?_
   rcases eq_or_ne n 0 with rfl | hn
   · simp[F,p]
   · simp only[F,p,hn,↓reduceIte]
     have ab:(0:D)<(n:D):=Nat.cast_pos.mpr (ö hn)
     unfold aA
     have b7:((x/(n:D):D):A)^((c:A)+I*(t:A))=
         (x:A)^((c:A)+I*(t:A))/(n:A)^((c:A)+I*(t:A)):=by
       have f1:((x/(n:D):D):A)≠0:=by exact_mod_cast(div_pos hx ab).ne'
       have f2:(n:A)≠0:=by exact_mod_cast ab.ne'
       rw[Ö f1,Ö b2,
         Ö f2,←mf,←Ġ (div_pos hx ab).le,
         Ď hx.ne' ab.ne',←Ġ hx.le,←Ĭ,
         ←Ġ ab.le]
       congr 1;push_cast;ring
     have bd:(x:A)*(x:A)^((c:A)+I*(t:A))=
         (x:A)^((c:A)+1+I*(t:A)):=by
       have f0:(c:A)+1+I*(t:A)=1+((c:A)+I*(t:A)):=by ring
       rw[f0,jU 1 ((c:A)+I*(t:A)) b2,i5]
     rw[b7]
     dsimp only[W]
     calc(Λ n:A)*χ (n:ZMod q)*(x:A)*
             ((x:A)^((c:A)+I*(t:A))/(n:A)^((c:A)+I*(t:A))/
               (((c:A)+I*(t:A))*((c:A)+1+I*(t:A))))
         =χ (n:ZMod q)*(Λ n:A)/(n:A)^((c:A)+I*(t:A))*
             (((x:A)*(x:A)^((c:A)+I*(t:A)))/
               (((c:A)+I*(t:A))*((c:A)+1+I*(t:A)))):=by ring
       _=_:=by rw[bd]
 simp_rw[b5]at b1
 have hmul:=b1.mul_left (((2*L:D):A)⁻¹)
 have b4:∀n:ℕ,((2*L:D):A)⁻¹*∫t:D,F n t=
     if n=0 then(0:A)
     else(Λ n:A)*χ n*((x:A)*((max (1-(n:D)/x) 0:D):A)):=by
   intro n
   rcases eq_or_ne n 0 with rfl | hn
   · simp[F]
   · simp only[F,hn,↓reduceIte]
     have ab:(0:D)<(n:D):=Nat.cast_pos.mpr (ö hn)
     rw[ī,mul_left_comm]
     change(Λ n:A)*χ n*(x:A)*bg (x/(n:D)) c=_
     rw[dw (div_pos hx ab) aR]
     have hdiv:1/(x/(n:D))=(n:D)/x:=by field_simp[hx.ne',ab.ne']
     rw[hdiv]
     ring
 have bR:=hmul.congr_fun fun n=>(b4 n).symm
 exact(ep χ hx).unique bR
set_option maxHeartbeats 2000000 in
theorem cT {q:ℕ} [NeZero q] (χ:Y A q)
   {x c T:D} (hx:0<x) (hc:1<c) (hT:0<T):
   ‖aM χ x-aC χ x c T‖ <=
     (6*c/L)*x^(c+1)/((c-1)*T):=by
 have b7:0<c:=by linarith
 set f:D->A:=fun t=>
   ag.al χ ((c:A)+I*(t:A))*
     (x:A)^((c:A)+1+I*(t:A))/
     (((c:A)+I*(t:A))*((c:A)+1+I*(t:A)))
 set S:D:=∑' n:ℕ,Λ n*(n:D)^(-c)
 have f0:0<=S:=tsum_nonneg fun n=>
   mul_nonneg Ä (r (Ï n) _)
 have fb:S<=6*c/(c-1):=di hc
 have c0:Ĩ f volume:=by
   have f1:Continuous f:=by
     dsimp only[f]
     have hL:Continuous (fun t:D=>ag.al χ ((c:A)+I*(t:A))):=by
       unfold ag.al
       have f3:IsOpen {s:A | 1<s.re}:=isOpen_lt continuous_const ĥ
       have b4:Î A (ď χ) {s:A | 1<s.re}:=by
         intro s hs
         have ab:s≠1:=fun h=>by subst h;simp at hs
         exact(jL χ s (.inl ab)).differentiableWithinAt
       have eR:ContinuousOn (ď χ) {s:A | 1<s.re}:=
         b4.continuousOn
       have bR:ContinuousOn (deriv (ď χ)) {s:A | 1<s.re}:=
         (b4.deriv f3).continuousOn
       have b5:Continuous (fun t:D=>(c:A)+I*(t:A)):=by fun_prop
       have b6:∀t:D,((c:A)+I*(t:A))∈{s:A | 1<s.re}:=fun t=>by simp[hc]
       refine(bR.comp_continuous b5 b6).neg.div (eR.comp_continuous b5 b6) fun t=> ?_
       have ab:(c:A)+I*(t:A)≠1:=fun h=>by
         have:=congrArg j h;simp at this;linarith
       exact jy χ (.inr ab) (by simp[hc.le])
     have f8:(x:A)≠0:=by exact_mod_cast hx.ne'
     have hpow:Continuous (fun t:D=>(x:A)^((c:A)+1+I*(t:A))):=by
       have f6:(fun t:D=>(x:A)^((c:A)+1+I*(t:A)))=
           fun t:D=>cexp (kj (x:A)*((c:A)+1+I*(t:A))):=
         funext fun t=>Ö f8 _
       rw[f6];fun_prop
     refine(hL.mul hpow).div (by fun_prop) fun t=>mul_ne_zero ?_ ?_
     · intro h0;have:=congrArg j h0;simp at this;linarith
     · intro h0;have:=congrArg j h0;simp at this;linarith
   exact f1.aestronglyMeasurable
 have b1:∀t:D,‖f t‖ <=(S*x^(c+1))*(c^2+t^2)⁻¹:=by
   intro t
   dsimp only[f]
   have f7:((c:A)+1+I*(t:A)).re=c+1:=by simp
   have h0:=aZ one_pos b7 t
   have f4:‖(1:A)/(((c:A)+I*(t:A))*((c:A)+1+I*(t:A)))‖ <=
       (c^2+t^2)⁻¹:=by
     simpa[aA,jT]using h0
   rw[mul_div_assoc,norm_mul,norm_div,â hx,f7]
   have f2:x^(c+1)/‖((c:A)+I*(t:A))*((c:A)+1+I*(t:A))‖ <=
       x^(c+1)*(c^2+t^2)⁻¹:=by
     rw[div_eq_mul_inv]
     refine i ?_ (r hx.le _)
     simpa[norm_div,norm_one,one_div]using f4
   calc‖ag.al χ ((c:A)+I*(t:A))‖ *
           (x^(c+1)/‖((c:A)+I*(t:A))*((c:A)+1+I*(t:A))‖)
       <=S*(x^(c+1)*(c^2+t^2)⁻¹):=
         mul_le_mul (ds χ hc t) f2 (by positivity) f0
     _=S*x^(c+1)*(c^2+t^2)⁻¹:=by ring
 have hf_int:ş f:=
   ((bb b7).const_mul (S*x^(c+1))).mono' c0
     (Eventually.of_forall b1)
 have b2:∀t:D,t≠0->‖f t‖ <=S*x^(c+1)/t^2:=by
   intro t ht
   have h1:=b1 t
   have h2:(c^2+t^2)⁻¹<=(t^2)⁻¹:=
     inv_anti₀ (sq_pos_of_ne_zero ht) (by linarith[sq_nonneg c])
   calc‖f t‖ <=S*x^(c+1)*(c^2+t^2)⁻¹:=h1
     _<=S*x^(c+1)*(t^2)⁻¹:=i h2 (by positivity)
     _=S*x^(c+1)/t^2:=by rw[div_eq_mul_inv]
 rw[dq χ hx hc]
 unfold aC
 change‖((2*L:D):A)⁻¹*(∫t:D,f t)-
     ((2*L:D):A)⁻¹*(∫t in(-T)..T,f t)‖ <=_
 rw[←mul_sub,←neg_sub (∫t in(-T)..T,f t),dD hf_int hT,neg_neg,
   norm_mul,norm_inv,È,Æ (by positivity)]
 have b3:ò (fun t:D=>S*x^(c+1)/t^2) (Ioi T):=by
   have h1:ò (fun t:D=>(S*x^(c+1))*t^(-2:D)) (Ioi T):=
     (integrableOn_Ioi_rpow_of_lt (by norm_num:(-2:D)< -1) hT).const_mul (S*x^(c+1))
   refine h1.congr_fun (fun t ht=> ?_) measurableSet_Ioi
   dsimp only
   have aR:0<t:=hT.trans ht
   rw[ģ aR.le,show(2:D)=((2:ℕ):D) by norm_num,ÿ,div_eq_mul_inv]
 have fa:‖∫t in Ioi T,f t‖ <=S*x^(c+1)/T:=by
   calc‖∫t in Ioi T,f t‖ <=∫t in Ioi T,‖f t‖ :=Ņ _
     _<=∫t in Ioi T,S*x^(c+1)/t^2:=
         Ű hf_int.integrableOn.norm b3 measurableSet_Ioi fun t ht=>
           b2 t (hT.trans ht).ne'
     _=S*x^(c+1)/T:=by
         simp_rw[div_eq_mul_inv];rw[ī,cj hT];ring
 have bd:ò (fun t:D=>S*x^(c+1)/(-t)^2) (Iic (-T)):=by
   have h1:ò (fun t:D=>S*x^(c+1)/t^2) (Ici T):=
     b3.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
   have h2:ò (fun t:D=>S*x^(c+1)/(-t)^2) (mo ⁻¹' Ici T):=h1.comp_neg
   have f5:mo ⁻¹' Ici T=Iic (-T):=by
     ext t;simp only[Set.mem_preimage,Set.mem_Ici,Set.mem_Iic];constructor<;>intro h<;>linarith
   rwa[f5]at h2
 have f9:‖∫t in Iic (-T),f t‖ <=S*x^(c+1)/T:=by
   calc‖∫t in Iic (-T),f t‖ <=∫t in Iic (-T),‖f t‖ :=Ņ _
     _<=∫t in Iic (-T),S*x^(c+1)/(-t)^2:=
         Ű hf_int.integrableOn.norm bd measurableSet_Iic fun t ht=>by
           have aR:t≠0:=by linarith[Set.mem_Iic.mp ht]
           simpa[neg_sq]using b2 t aR
     _=∫t in Ioi T,S*x^(c+1)/t^2:=
         dz (fun u=>S*x^(c+1)/u^2) T
     _=S*x^(c+1)/T:=by
         simp_rw[div_eq_mul_inv];rw[ī,cj hT];ring
 calc(2*L)⁻¹*‖(∫t in Iic (-T),f t)+(∫t in Ioi T,f t)‖
     <=(2*L)⁻¹*(2*(S*x^(c+1)/T)):=
       i ((norm_add_le _ _).trans (by linarith)) (by positivity)
   _=S*x^(c+1)/(L*T):=by field_simp[Ż,hT.ne']
   _<=(6*c/(c-1))*x^(c+1)/(L*T):=by gcongr
   _=(6*c/L)*x^(c+1)/((c-1)*T):=by
       field_simp[Ż,hT.ne',show c-1≠0 by linarith]
end a8.a9.aw
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace a8.a9.ao
theorem dg {f:A->A} {ab z:A} {M R r:D}
   (hR:0<R) (f4:r<R)
   (hf:Î A f (m ab R))
   (b4:∀w∈m ab R,(f w).re<=M)
   (hz:‖z-ab‖ <=r):
   ‖f z-f ab‖ <=(2*r/(R-r))*(M-(f ab).re):=by
 have b7:z-ab∈m (0:A) R:=by
   rw[ú,dist_zero_right]
   exact lt_of_le_of_lt hz f4
 have b5:ab∈m ab R:=Ŭ hR
 have f7:0<=M-(f ab).re:=sub_nonneg.mpr (b4 ab b5)
 set g:A->A:=fun w=>f (ab+w)-f ab
 have b6:Î A g (m (0:A) R):=by
   refine(hf.comp (differentiableOn_const ab|>.fun_add differentiableOn_id) ?_).sub
     (differentiableOn_const (f ab))
   intro w hw
   simpa[ú,dist_eq_norm]using hw
 have f2:g 0=0:=by simp[g]
 have hε:∀ε:D,0<ε->
     ‖f z-f ab‖ <=(2*r/(R-r))*(M-(f ab).re+ε):=by
   intro ε b1
   have f1:0<M-(f ab).re+ε:=by linarith
   have c0:Set.MapsTo g (m (0:A) R) {w:A | w.re<=M-(f ab).re+ε}:=by
     intro w hw
     have f5:ab+w∈m ab R:=by
       rw[ú,dist_zero_right]at hw
       rw[ú,dist_eq_norm,add_sub_cancel_left]
       exact hw
     show(f (ab+w)-f ab).re<=M-(f ab).re+ε
     rw[Ļ]
     linarith[b4 (ab+w) f5]
   have b2:=k9 f1 b6 c0 hR b7 f2
   have f3:g (z-ab)=f z-f ab:=by simp[g]
   rw[f3]at b2
   have eR:2*(M-(f ab).re+ε)*‖z-ab‖ /(R-‖z-ab‖)<=
       (2*r/(R-r))*(M-(f ab).re+ε):=by
     have bd:0<R-‖z-ab‖ :=by linarith
     have bR:0<R-r:=by linarith
     have h1:‖z-ab‖ /(R-‖z-ab‖)<=r/(R-r):=by
       rw[div_le_div_iff₀ bd bR]
       nlinarith[norm_nonneg (z-ab)]
     have h2:=i h1 (by linarith:0<=2*(M-(f ab).re+ε))
     linarith[show 2*(M-(f ab).re+ε)*(‖z-ab‖ /(R-‖z-ab‖))=
         2*(M-(f ab).re+ε)*‖z-ab‖ /(R-‖z-ab‖) by ring,
       show 2*(M-(f ab).re+ε)*(r/(R-r))=
         (2*r/(R-r))*(M-(f ab).re+ε) by ring]
   exact b2.trans eR
 by_contra b3
 push Not at b3
 set aR:D:=‖f z-f ab‖ -(2*r/(R-r))*(M-(f ab).re)
 have f9:0<aR:=sub_pos.mpr b3
 have f8:0<=r:=le_trans (norm_nonneg (z-ab)) hz
 have f6:0<=2*r/(R-r):=div_nonneg (by linarith) (by linarith)
 set ε:D:=aR/(2*(2*r/(R-r)+1))
 have b1:0<ε:=by positivity
 have fa:=hε ε b1
 have hmul:(2*r/(R-r))*ε<=aR/2:=by
   dsimp only[ε]
   have f0:0<2*(2*r/(R-r)+1):=by positivity
   rw[mul_div_assoc',div_le_div_iff₀ f0 two_pos]
   nlinarith
 linarith[show(2*r/(R-r))*(M-(f ab).re+ε)=
     (2*r/(R-r))*(M-(f ab).re)+(2*r/(R-r))*ε by ring]
theorem cX {f:A->A} {ab:A} {M R:D}
   (hR:0<R)
   (hf:Î A f (m ab R))
   (b6:∀w∈m ab R,(f w).re<=M):
   ‖deriv f ab‖ <=(2/R)*(M-(f ab).re):=by
 have hd:HasDerivAt f (deriv f ab) ab:=
   (hf.differentiableAt (ħ ab hR)).hasDerivAt
 have b3:X (fun t:D=>‖(f (ab+(t:A))-f ab)/(t:A)‖)
     (𝓝[>] (0:D)) (𝓝 ‖deriv f ab‖):=by
   have h1:X (fun w:A=>(f (ab+w)-f ab)/w) (𝓝[≠] (0:A)) (𝓝 (deriv f ab)):=by
     have hs:=hd.tendsto_slope_zero
     refine hs.congr' (Eventually.of_forall fun w=> ?_)
     simp[div_eq_inv_mul]
   have h2:X (fun t:D=>(t:A)) (𝓝[>] (0:D)) (𝓝[≠] (0:A)):=by
     refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
       (by simpa using(Complex.continuous_ofReal.tendsto (0:D)).mono_left nhdsWithin_le_nhds) ?_
     filter_upwards[self_mem_nhdsWithin]with t ht
     exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
   exact(h1.comp h2).norm
 have b1:X (fun t:D=>(2/(R-t))*(M-(f ab).re))
     (𝓝[>] (0:D)) (𝓝 ((2/R)*(M-(f ab).re))):=by
   have b2:ContinuousAt (fun t:D=>(2/(R-t))*(M-(f ab).re)) 0:=by
     have b4:ContinuousAt (fun t:D=>R-t) 0:=continuousAt_const.sub continuousAt_id
     have b5:R-(0:D)≠0:=by simpa using hR.ne'
     exact((continuousAt_const.div b4 b5).mul continuousAt_const)
   simpa using b2.tendsto.mono_left nhdsWithin_le_nhds
 refine le_of_tendsto_of_tendsto b3 b1 ?_
 filter_upwards[Ioo_mem_nhdsGT hR]with t ht
 have aR:0<t:=ht.1
 have b7:t<R:=ht.2
 have bd:=dg hR b7 hf b6
   (z:=ab+(t:A)) (r:=t) (by simp[Æ aR.le])
 rw[norm_div,È,Æ aR.le,div_le_iff₀ aR]
 have hmul:(2/(R-t))*(M-(f ab).re)*t=(2*t/(R-t))*(M-(f ab).re):=by
   ring
 linarith
lemma bQ {f:A->A} {c w:A} {R:D}
   (hR:0<R) (hw:w∈m c R)
   (hf:Î A f (S c R)):
   ∮z in C(c,R),(z-w)⁻¹^2*f z=(2*L*I)*deriv f w:=by
 have b4:S c R∈𝓝 w:=
   Filter.mem_of_superset (ħ w (sub_pos.mpr (Metric.mem_ball.mp hw)))
     (fun x hx=>by
       rw[Ø]
       exact le_of_lt (lt_of_le_of_lt (dist_triangle x w c) (by
         rw[ú]at hx
         linarith)))
 have aR:Î A (dslope f w) (S c R):=
   (ō b4).mpr hf
 have b7:DiffContOnCl A (dslope f w) (m c R):=by
   refine⟨aR.mono Û, ?_⟩
   rw[closure_ball c hR.ne']
   exact aR.continuousOn
 have b1:=b7.circleIntegral_sub_inv_smul hw
 rw[dslope_same]at b1
 have hzero:∮z in C(c,R),(z-w)⁻¹^2*f w=0:=by
   unfold circleIntegral
   have ab:∀θ:D,N c R θ-w≠0:=by
     intro θ h0
     have heq:N c R θ=w:=sub_eq_zero.mp h0
     have bR:dist w c=R:=by
       rw[←heq]
       exact Metric.mem_sphere.mp (ĩ c hR.le θ)
     exact(Metric.mem_ball.mp hw).ne bR
   have b6:∀θ∈Z (0:D) (2*L),
       HasDerivAt (fun t:D=>-(N c R t-w)⁻¹*f w)
         (deriv (N c R) θ•((N c R θ-w)⁻¹^2*f w)) θ:=by
     intro θ _
     have h1:HasDerivAt (fun t:D=>N c R t-w) (deriv (N c R) θ) θ:=by
       rw[deriv_circleMap]
       exact(hasDerivAt_circleMap c R θ).sub_const w
     have h2:=(h1.inv (ab θ)).neg.mul_const (f w)
     refine h2.congr_deriv ?_
     rw[smul_eq_mul]
     field_simp[ab θ]
   have bd:ContinuousOn (fun θ:D=>
       deriv (N c R) θ•((N c R θ-w)⁻¹^2*f w))
       (Z (0:D) (2*L)):=by
     have f1:(fun θ:D=>deriv (N c R) θ)=fun θ=>N 0 R θ*I:=by
       funext θ;exact deriv_circleMap c R θ
     have h1:ContinuousOn (fun θ:D=>deriv (N c R) θ) (Z 0 (2*L)):=by
       rw[f1];exact((Ī 0 R).mul continuous_const).continuousOn
     have h2:ContinuousOn (fun θ:D=>(N c R θ-w)⁻¹^2*f w)
         (Z 0 (2*L)):=
       ((ContinuousOn.inv₀ ((Ī c R).continuousOn.sub continuousOn_const)
         (fun θ _=>ab θ)).pow 2).mul continuousOn_const
     exact h1.smul h2
   rw[Å b6 bd.intervalIntegrable]
   have f0:N c R (2*L)=N c R 0:=by
     simp[circleMap,lK]
   rw[f0,sub_self]
 have b5:k7 (fun z:A=>(z-w)⁻¹•dslope f w z)
     (fun z:A=>(z-w)⁻¹^2*f z-(z-w)⁻¹^2*f w) (iv c R):=by
   intro z hz
   rw[ž]at hz
   have b3:z≠w:=by
     intro h;subst h;exact(Metric.mem_ball.mp hw).ne hz
   dsimp only
   rw[dslope_of_ne f b3,slope_def_field,smul_eq_mul]
   field_simp[sub_ne_zero.mpr b3]
 have c0:CircleIntegrable (fun z:A=>(z-w)⁻¹^2*f z) c R:=by
   refine je hR.le ?_
   refine((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz=> ?_).pow 2).mul
     (hf.continuousOn.mono ü)
   rw[ž]at hz
   intro h;have heq:z=w:=sub_eq_zero.mp h;subst heq;exact(Metric.mem_ball.mp hw).ne hz
 have eR:CircleIntegrable (fun z:A=>(z-w)⁻¹^2*f w) c R:=by
   refine je hR.le ?_
   refine((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz=> ?_).pow 2).mul
     continuousOn_const
   rw[ž]at hz
   intro h;have heq:z=w:=sub_eq_zero.mp h;subst heq;exact(Metric.mem_ball.mp hw).ne hz
 have b2:=lz c0 eR
 rw[hzero,sub_zero]at b2
 rw[←b2,←lf hR.le b5]
 simpa[smul_eq_mul]using b1
set_option maxHeartbeats 2000000 in
theorem dr {f:A->A} {ab z:A} {M R r:D}
   (hR:0<R) (f5:r<R)
   (hf:Î A f (S ab R))
   (fH:∀ζ∈S ab R,(f ζ).re<=M)
   (hz:‖z-ab‖ <=r):
   ‖deriv f z‖ <=(2*R/(R-r)^2)*(M-(f ab).re):=by
 have bR:z∈m ab R:=by
   rw[ú,dist_eq_norm]
   exact lt_of_le_of_lt hz f5
 set w:A:=z-ab with ft
 have fJ:‖w‖ <=r:=hz
 have fL:‖w‖ <R:=lt_of_le_of_lt hz f5
 have b7:=bQ hR bR hf
 have bd:∀ζ∈S ab R,
     (R:A)^2-b A w*(ζ-ab)≠0:=by
   intro ζ aR
   rw[Ø,dist_eq_norm]at aR
   intro h0
   have heq:(R:A)^2=b A w*(ζ-ab):=sub_eq_zero.mp h0
   have hn:=congrArg norm heq
   rw[norm_pow,È,Æ hR.le,norm_mul,kS]at hn
   have fN:‖w‖ *‖ζ-ab‖ <R^2:=by nlinarith[norm_nonneg w,norm_nonneg (ζ-ab)]
   linarith
 have c0:
     ∮ζ in C(ab,R),f ζ*(R:A)^2*((R:A)^2-b A w*(ζ-ab))⁻¹^2=0:=by
   refine iJ hR.le
     kt ?_ ?_
   · refine(hf.continuousOn.mul continuousOn_const).mul ?_
     refine(ContinuousOn.inv₀ (continuousOn_const.sub
       (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
       (fun ζ aR=>bd ζ aR)).pow 2
   · intro ζ aR
     have eR:ζ∈m ab R:=aR.1
     have fu:ζ∈S ab R:=Û eR
     have fy:DifferentiableAt A f ζ:=
       (hf.mono Û).differentiableAt (Metric.isOpen_ball.mem_nhds eR)
     have fe:DifferentiableAt A
         (fun u:A=>(R:A)^2-b A w*(u-ab)) ζ:=
       (differentiableAt_const _).sub
         ((differentiableAt_const _).mul ((differentiableAt_id).sub (differentiableAt_const _)))
     exact(fy.mul (differentiableAt_const _)).mul ((fe.inv (bd ζ fu)).pow 2)
 have b6:∮ζ in C(ab,R),(ζ-z)⁻¹^2*((2*M:D):A)=0:=by
   have hconst:=bQ (f:=fun _=>((2*M:D):A))
     hR bR (differentiableOn_const _)
   simpa[deriv_const]using hconst
 have f4:=ſ
   hR kt hf.continuousOn
   (fun ζ aR=>(hf.mono Û).differentiableAt
     (Metric.isOpen_ball.mem_nhds aR.1))
 unfold circleIntegral at b7 c0 b6 f4
 have f7:∀θ:D,
     b A (deriv (N ab R) θ*
       (f (N ab R θ)*(R:A)^2*
         ((R:A)^2-b A w*(N ab R θ-ab))⁻¹^2))=
     -(deriv (N ab R) θ*
       ((N ab R θ-z)⁻¹^2*b A (f (N ab R θ)))):=by
   intro θ
   set e:A:=cexp ((θ:A)*I)with b2
   have f3:e≠0:=ku _
   have ff:b A e=e⁻¹:=by
     rw[b2,←md,map_mul,kv,lA,mul_neg,
       lu]
   have fF:N ab R θ-ab=(R:A)*e:=by simp[circleMap,b2]
   have fv:N ab R θ-z=(R:A)*e-w:=by
     rw[ft];simp[circleMap,b2];ring
   have fC:deriv (N ab R) θ=(R:A)*e*I:=by
     rw[deriv_circleMap,circleMap,zero_add,b2]
   have fB:(R:A)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
   have fk:(R:A)*e-w≠0:=by
     intro h0
     have h1:(R:A)*e=w:=sub_eq_zero.mp h0
     have hn:=congrArg norm h1
     rw[norm_mul,È,Æ hR.le,b2,
       jc,mul_one]at hn
     linarith
   rw[fF,fv,fC,map_mul,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,
     map_inv₀,map_sub,map_pow,map_mul,map_mul,kv,lA,
     ff,jD]
   have fD:(R:A)^2-w*((R:A)*e⁻¹)=(R:A)*e⁻¹*((R:A)*e-w):=by
     field_simp[f3]
   rw[fD]
   field_simp[fB,f3,fk]
 have f8:
     ∫θ in(0:D)..(2*L),
       deriv (N ab R) θ*
         ((N ab R θ-z)⁻¹^2*b A (f (N ab R θ)))=0:=by
   have f9:IntervalIntegrable (fun θ:D=>
       deriv (N ab R) θ*
         (f (N ab R θ)*(R:A)^2*
           ((R:A)^2-b A w*(N ab R θ-ab))⁻¹^2))
       volume 0 (2*L):=by
     have h1:ContinuousOn (fun θ:D=>deriv (N ab R) θ) (Z 0 (2*L)):=by
       have b3:(fun θ:D=>deriv (N ab R) θ)=fun θ=>N 0 R θ*I:=by
         funext θ;exact deriv_circleMap ab R θ
       rw[b3];exact((Ī 0 R).mul continuous_const).continuousOn
     have h2:ContinuousOn (fun θ:D=>f (N ab R θ)*(R:A)^2)
         (Z 0 (2*L)):=
       (hf.continuousOn.comp (Ī ab R).continuousOn
         (fun θ _=>ü (ĩ ab hR.le θ))).mul
         continuousOn_const
     have h3:ContinuousOn (fun θ:D=>
         ((R:A)^2-b A w*(N ab R θ-ab))⁻¹^2)
         (Z 0 (2*L)):=by
       refine(ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_const.mul
         ((Ī ab R).continuousOn.sub continuousOn_const))) fun θ _=> ?_).pow 2
       exact bd _ (ü (ĩ ab hR.le θ))
     exact(h1.mul (h2.mul h3)).intervalIntegrable
   have h1:b A (∫θ in(0:D)..(2*L),
       deriv (N ab R) θ*
         (f (N ab R θ)*(R:A)^2*
           ((R:A)^2-b A w*(N ab R θ-ab))⁻¹^2))=0:=by
     simpa[smul_eq_mul]using congrArg (b A) c0
   rw[←lU,←lg,
     ←Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm f9]at h1
   have h2:∫θ in(0:D)..(2*L),
       -(deriv (N ab R) θ*
         ((N ab R θ-z)⁻¹^2*b A (f (N ab R θ))))=0:=by
     refine Eq.trans ?_ h1
     refine Ò fun θ _=>(f7 θ).symm
   rw[lh]at h2
   exact neg_eq_zero.mp h2
 have b1:ContinuousOn (fun θ:D=>f (N ab R θ)) (Z 0 (2*L)):=
   hf.continuousOn.comp (Ī ab R).continuousOn
     (fun θ _=>ü (ĩ ab hR.le θ))
 have b4:ContinuousOn (fun θ:D=>
     deriv (N ab R) θ*(N ab R θ-z)⁻¹^2) (Z 0 (2*L)):=by
   refine k4 ?_ ?_
   · show ContinuousOn (fun θ:D=>deriv (N ab R) θ) (Z 0 (2*L))
     have b3:(fun θ:D=>deriv (N ab R) θ)=fun θ=>N 0 R θ*I:=by
       funext θ;exact deriv_circleMap ab R θ
     rw[b3]
     exact((Ī 0 R).mul continuous_const).continuousOn
   · refine(ContinuousOn.inv₀ ((Ī ab R).continuousOn.sub continuousOn_const)
       fun θ _=> ?_).pow 2
     intro h0
     have h1:N ab R θ=z:=sub_eq_zero.mp h0
     have h2:dist z ab=R:=by
       rw[←h1]
       exact Metric.mem_sphere.mp (ĩ ab hR.le θ)
     rw[ú]at bR
     linarith
 have f2:IntervalIntegrable (fun θ:D=>
     deriv (N ab R) θ*((N ab R θ-z)⁻¹^2*f (N ab R θ)))
     volume 0 (2*L):=by
   have h:=(b4.mul b1).intervalIntegrable (μ:=volume)
   refine h.congr fun θ _=> ?_
   dsimp [kT];ring
 have f1:IntervalIntegrable (fun θ:D=>
     deriv (N ab R) θ*((N ab R θ-z)⁻¹^2*b A (f (N ab R θ))))
     volume 0 (2*L):=by
   have h:=(b4.mul (Complex.continuous_conj.comp_continuousOn b1)).intervalIntegrable (μ:=volume)
   refine h.congr fun θ _=> ?_
   dsimp [kT,i8];ring
 have fm:IntervalIntegrable (fun θ:D=>
     deriv (N ab R) θ*((N ab R θ-z)⁻¹^2*((2*M:D):A)))
     volume 0 (2*L):=by
   have h:=(b4.mul (continuousOn_const (c:=((2*M:D):A)))).intervalIntegrable (μ:=volume)
   refine h.congr fun θ _=> ?_
   dsimp [kT];ring
 have fw:(2*L*I)*deriv f z=
     ∫θ in(0:D)..(2*L),
       deriv (N ab R) θ*(N ab R θ-z)⁻¹^2*
         (((2*((f (N ab R θ)).re-M):D):A)):=by
   have h1:(2*L*I)*deriv f z=
       (∫θ in(0:D)..(2*L),
         deriv (N ab R) θ*((N ab R θ-z)⁻¹^2*f (N ab R θ)))+
       (∫θ in(0:D)..(2*L),
         deriv (N ab R) θ*((N ab R θ-z)⁻¹^2*b A (f (N ab R θ))))-
       (∫θ in(0:D)..(2*L),
         deriv (N ab R) θ*((N ab R θ-z)⁻¹^2*((2*M:D):A))):=by
     simp only[smul_eq_mul]at b7 b6
     rw[b7,f8,b6]
     ring
   rw[h1,←ç f2 f1,
     ←ę (f2.add f1) fm]
   refine Ò fun θ _=> ?_
   have fj:f (N ab R θ)+b A (f (N ab R θ))=
       (((2*(f (N ab R θ)).re:D):A)):=by
     simpa using me (f (N ab R θ))
   calc deriv (N ab R) θ*((N ab R θ-z)⁻¹^2*f (N ab R θ))+
           deriv (N ab R) θ*((N ab R θ-z)⁻¹^2*b A (f (N ab R θ)))-
           deriv (N ab R) θ*((N ab R θ-z)⁻¹^2*((2*M:D):A))
       =deriv (N ab R) θ*(N ab R θ-z)⁻¹^2*
           (f (N ab R θ)+b A (f (N ab R θ))-((2*M:D):A)):=by
         ring
     _=deriv (N ab R) θ*(N ab R θ-z)⁻¹^2*
           (((2*((f (N ab R θ)).re-M):D):A)):=by
         rw[fj];push_cast;ring
 have fb:
     ∫θ in(0:D)..(2*L),(M-(f (N ab R θ)).re)=
       2*L*(M-(f ab).re):=by
   have fq:∀θ:D,
       deriv (N ab R) θ•((N ab R θ-ab)⁻¹•f (N ab R θ))=
         I*f (N ab R θ):=by
     intro θ
     rw[deriv_circleMap,smul_eq_mul,smul_eq_mul]
     have h1:N ab R θ-ab=N 0 R θ:=by simp[circleMap]
     have fG:N 0 R θ≠0:=by
       simp[circleMap,hR.ne',ku]
     rw[h1]
     field_simp[fG]
   have fo:I*∫θ in(0:D)..(2*L),f (N ab R θ)=
       (2*L*I)*f ab:=by
     rw[←Ç]
     have b3:∫θ in(0:D)..(2*L),I*f (N ab R θ)=
         ∫θ in(0:D)..(2*L),
           deriv (N ab R) θ•((N ab R θ-ab)⁻¹•f (N ab R θ)):=
       Ò fun θ _=>(fq θ).symm
     rw[b3]
     simpa[smul_eq_mul]using f4
   have fp:∫θ in(0:D)..(2*L),f (N ab R θ)=
       ((2*L:D):A)*f ab:=by
     have hI:(I:A)≠0:=kU
     apply mul_left_cancel₀ hI
     rw[fo];push_cast;ring
   have fi:∫θ in(0:D)..(2*L),(f (N ab R θ)).re=
       2*L*(f ab).re:=by
     have h1:=congrArg j fp
     rw[←Ľ,←Complex.reCLM.intervalIntegral_comp_comm b1.intervalIntegrable]at h1
     simpa[Ľ]using h1
   have fh:IntervalIntegrable (fun θ:D=>(f (N ab R θ)).re)
       volume 0 (2*L):=
     (Complex.continuous_re.comp_continuousOn b1).intervalIntegrable
   rw[ę intervalIntegrable_const fh,
     ċ,sub_zero,smul_eq_mul,fi]
   ring
 have fa:‖(2*L*I)*deriv f z‖ =(2*L)*‖deriv f z‖ :=by
   rw[norm_mul,norm_mul,norm_mul,jw,È,
     Æ Real.pi_pos.le,iQ,mul_one]
 have b5:(0:D)<2*L:=by positivity
 have f0:0<R-r:=by linarith
 have f6:
     (2*L)*‖deriv f z‖ <=
       ∫θ in(0:D)..(2*L),
         (2*R/(R-r)^2)*(M-(f (N ab R θ)).re):=by
   rw[←fa,fw]
   refine(İ b5.le).trans ?_
   refine Ą b5.le ?_ ?_ fun θ _=> ?_
   · exact((b4.mul (Complex.continuous_ofReal.comp_continuousOn
       (continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn b1).sub
         continuousOn_const)))).norm).intervalIntegrable
   · exact(continuousOn_const.mul (continuousOn_const.sub
       (Complex.continuous_re.comp_continuousOn b1))).intervalIntegrable
   · have fE:N ab R θ∈S ab R:=
       ü (ĩ ab hR.le θ)
     have fA:0<=M-(f (N ab R θ)).re:=sub_nonneg.mpr (fH _ fE)
     have fx:R-r<=‖N ab R θ-z‖ :=by
       have fM:‖N ab R θ-ab‖ <=‖N ab R θ-z‖ +‖z-ab‖ :=by
         simpa[sub_add_sub_cancel]using norm_add_le (N ab R θ-z) (z-ab)
       have fK:‖N ab R θ-ab‖ =R:=by
         simpa[dist_eq_norm]using Metric.mem_sphere.mp (ĩ ab hR.le θ)
       linarith
     have fc:‖deriv (N ab R) θ‖ =R:=by
       rw[deriv_circleMap,norm_mul,iQ,mul_one]
       simpa[dist_eq_norm]using Metric.mem_sphere.mp (ĩ (0:A) hR.le θ)
     rw[norm_mul,norm_mul,norm_pow,norm_inv,fc,È,å,
       abs_mul,abs_of_pos two_pos,abs_sub_comm,abs_of_nonneg fA]
     have fI:(‖N ab R θ-z‖)⁻¹^2<=((R-r)^2)⁻¹:=by
       rw[←inv_pow]
       simpa[inv_pow]using inv_anti₀ (sq_pos_of_pos f0) (pow_le_pow_left₀ f0.le fx 2)
     calc R*(‖N ab R θ-z‖)⁻¹^2*(2*(M-(f (N ab R θ)).re))
         <=R*((R-r)^2)⁻¹*(2*(M-(f (N ab R θ)).re)):=by
           gcongr
       _=2*R/(R-r)^2*(M-(f (N ab R θ)).re):=by ring
 rw[Ç,fb]at f6
 have fl:(2*L)*‖deriv f z‖ <=
     (2*L)*((2*R/(R-r)^2)*(M-(f ab).re)):=by
   linarith
 exact le_of_mul_le_mul_left fl b5
def af (s₀:A) (R:D) (ρ z:A):A:=
 (R:A)*(z-ρ)/((R:A)^2-b A (ρ-s₀)*(z-s₀))
lemma bu {s₀ ρ z:A} {R:D}
   (hR:0<R) (aR:‖ρ-s₀‖ <R) (hz:‖z-s₀‖ <=R):
   (R:A)^2-b A (ρ-s₀)*(z-s₀)≠0:=by
 intro h0
 have heq:(R:A)^2=b A (ρ-s₀)*(z-s₀):=sub_eq_zero.mp h0
 have hn:=congrArg norm heq
 rw[norm_pow,È,Æ hR.le,norm_mul,kS]at hn
 have ab:‖ρ-s₀‖ *‖z-s₀‖ <R^2:=by nlinarith[norm_nonneg (ρ-s₀),norm_nonneg (z-s₀)]
 linarith
theorem cS {s₀ ρ z:A} {R:D}
   (hR:0<R) (b5:‖ρ-s₀‖ <R) (hz:z∈iv s₀ R):
   ‖af s₀ R ρ z‖ =1:=by
 rw[ž,dist_eq_norm]at hz
 have b1:=bu hR b5 hz.le
 unfold af
 rw[norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr b1)]
 have b6:‖(R:A)*(z-ρ)‖ ^2=‖(R:A)^2-b A (ρ-s₀)*(z-s₀)‖ ^2:=by
   rw[←Ĝ,←Ĝ]
   set a:A:=ρ-s₀
   set w:A:=z-s₀
   have b4:z-ρ=w-a:=by simp[a,w]
   have aR:h w=R^2:=by
     rw[Ĝ,hz]
   rw[b4,map_mul,kb]
   have h1:h (w-a)=h w-2*(w*b A a).re+h a:=by
     rw[kH,Ū,Ū]
     simp[Ĕ];ring
   have h2:h ((R:A)^2-b A a*w)=
       R^4-2*R^2*(w*b A a).re+h a*h w:=by
     rw[kH,map_pow,kb,map_mul,l2]
     have b3:((R:A)^2*b A (b A a*w)).re=
         R^2*(w*b A a).re:=by
       rw[map_mul,jD]
       have b2:((R:A)^2)=((R^2:D):A):=by push_cast;rfl
       rw[b2,Ž]
       have ab:(a*b A w).re=(w*b A a).re:=by
         have:=lv (a*b A w)
         rw[map_mul,jD,mul_comm]at this
         exact this.symm
       rw[ab]
     rw[b3];ring
   rw[h1,h2,aR];ring
 nlinarith[norm_nonneg ((R:A)*(z-ρ)),
   norm_nonneg ((R:A)^2-b A (ρ-s₀)*(z-s₀))]
theorem bx {s₀ ρ:A} {R:D} (hR:0<R):
   af s₀ R ρ s₀=-(ρ-s₀)/(R:A):=by
 unfold af
 have ab:(R:A)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
 simp only[sub_self,mul_zero,sub_zero]
 field_simp[ab]
 ring
theorem c4 {s₀ ρ:A} {R:D} (hR:0<R):
   ‖af s₀ R ρ s₀‖ =‖ρ-s₀‖ /R:=by
 rw[bx hR,norm_div,norm_neg,È,
   Æ hR.le]
theorem br {s₀ ρ:A} {R:D} (hR:0<R):
   HasDerivAt (af s₀ R ρ)
     (1/(R:A)-(ρ-s₀)*b A (ρ-s₀)/(R:A)^3) s₀:=by
 have ab:(R:A)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
 have b2:HasDerivAt (fun z:A=>(R:A)*(z-ρ)) (R:A) s₀:=by
   simpa using((hasDerivAt_id s₀).sub_const ρ).const_mul (R:A)
 have b1:HasDerivAt (fun z:A=>(R:A)^2-b A (ρ-s₀)*(z-s₀))
     (-(b A (ρ-s₀))) s₀:=by
   have h1:=((hasDerivAt_id s₀).sub_const s₀).const_mul (b A (ρ-s₀))
   simpa using(hasDerivAt_const s₀ ((R:A)^2)).fun_sub h1
 have aR:(R:A)^2-b A (ρ-s₀)*(s₀-s₀)≠0:=by
   simp[pow_ne_zero 2 ab]
 refine(b2.div b1 aR).congr_deriv ?_
 simp only[sub_self,mul_zero,sub_zero]
 field_simp[ab]
 ring
theorem d6 {s₀ ρ:A} {R:D} (hR:0<R) (ab:ρ≠s₀):
   deriv (af s₀ R ρ) s₀/af s₀ R ρ s₀=
     1/(s₀-ρ)-b A (s₀-ρ)/(R:A)^2:=by
 rw[(br hR).deriv,bx hR]
 have b1:(R:A)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
 have b3:s₀-ρ≠0:=sub_ne_zero.mpr ab.symm
 have aR:ρ-s₀≠0:=sub_ne_zero.mpr ab
 have b2:b A (ρ-s₀)=-b A (s₀-ρ):=by
   rw[←map_neg];congr 1;ring
 rw[b2]
 field_simp[b1,b3,aR]
 ring
theorem b9 {s₀ ρ:A} {R:D} (hR:0<R) (aR:ρ≠s₀):
   (deriv (af s₀ R ρ) s₀/af s₀ R ρ s₀).re=
     (s₀-ρ).re*(1/‖s₀-ρ‖ ^2-1/R^2):=by
 rw[d6 hR aR,Ļ,one_div,lB,
   Ĝ]
 have ab:((R:A)^2)=((R^2:D):A):=by push_cast;rfl
 rw[ab,kc,lv]
 ring
lemma bP {s₀ ρ:A} {R:D}
   (hR:0<R) (aR:ρ≠s₀) (b3:‖ρ-s₀‖ <R) (b2:ρ.re<= s₀.re):
   0<=(deriv (af s₀ R ρ) s₀/af s₀ R ρ s₀).re:=by
 rw[b9 hR aR]
 have ab:0<‖s₀-ρ‖ :=norm_pos_iff.mpr (sub_ne_zero.mpr aR.symm)
 have b1:‖s₀-ρ‖ <R:=by rwa[norm_sub_rev]
 have h1:1/R^2<=1/‖s₀-ρ‖ ^2:=by
   rw[one_div,one_div]
   exact inv_anti₀ (sq_pos_of_pos ab) (pow_le_pow_left₀ ab.le b1.le 2)
 exact mul_nonneg (by simp[b2]) (sub_nonneg.mpr h1)
set_option maxHeartbeats 2000000 in
theorem da {g:A->A} {s₀:A} {R r ab:D}
   (hr:0<r) (b1:r<R)
   (hg:ă A g (S s₀ R))
   (fc:g s₀≠0)
   (fA:∀z∈iv s₀ R,‖g z‖ <=ab):
   ∃(L:List A) (h:A->A),
     (∀ρ∈L,ρ∈S s₀ r/\ρ≠s₀/\g ρ=0)/\
     (∀ρ∈S s₀ r,g ρ=0->ρ∈L)/\
     ă A h (S s₀ R)/\
     (∀z∈S s₀ r,h z≠0)/\
     (∀z∈S s₀ R,
       g z=h z*(L.map (fun ρ=>af s₀ R ρ z)).prod)/\
     (∀z∈S s₀ R,‖h z‖ <=ab):=by
 have hR:0<R:=lt_trans hr b1
 set q:D:=R/r with fx
 have fJ:1<q:=(one_lt_div hr).mpr b1
 have fm:0<‖g s₀‖ :=norm_pos_iff.mpr fc
 obtain⟨N,hN⟩:∃N:ℕ,ab<‖g s₀‖ *q^N:=by
   have fH:=(tendsto_pow_atTop_atTop_of_one_lt fJ).eventually
     (ň (ab/‖g s₀‖))
   obtain⟨N,hN⟩:=fH.exists
   exact⟨N,by have:=(div_lt_iff₀ fm).mp hN;linarith⟩
 have f4:frontier (m s₀ R)⊆iv s₀ R:=by
   intro z hz
   rw[ž]
   have fa:z∈S s₀ R:=by
     rw[←closure_ball s₀ hR.ne']
     exact hz.1
   have hnot:z∉m s₀ R:=by
     rw[←interior_eq_iff_isOpen.mpr iF]
     exact hz.2
   rw[Ø]at fa
   rw[ú,not_lt]at hnot
   exact le_antisymm fa hnot
 have fB:∀(n:ℕ) (f:A->A),
     ă A f (S s₀ R)->
     f s₀≠0->
     (∀z∈iv s₀ R,‖f z‖ <=ab)->
     ab<‖f s₀‖ *q^n->
     ∃(L:List A) (h:A->A),
       (∀ρ∈L,ρ∈S s₀ r/\ρ≠s₀)/\
       ă A h (S s₀ R)/\
       (∀z∈S s₀ r,h z≠0)/\
       (∀z∈S s₀ R,
         f z=h z*(L.map (fun ρ=>af s₀ R ρ z)).prod)/\
       (∀z∈S s₀ R,‖h z‖ <=ab):=by
   intro n
   induction n with
   | zero=>
     intro f hf _ b7 f0
     simp only[pow_zero,mul_one]at f0
     have eR:DiffContOnCl A f (m s₀ R):=by
       refine⟨(hf.mono Û).differentiableOn, ?_⟩
       rw[closure_ball s₀ hR.ne']
       exact hf.continuousOn
     have f8:=ŭ kd eR
       (fun z hz=>b7 z (f4 hz))
       (by rw[closure_ball s₀ hR.ne'];exact Ý hR.le)
     linarith
   | succ k ih=>
     intro f hf fb b7 f0
     by_cases f1:∀z∈S s₀ r,f z≠0
     ·
       have eR:DiffContOnCl A f (m s₀ R):=by
         refine⟨(hf.mono Û).differentiableOn, ?_⟩
         rw[closure_ball s₀ hR.ne']
         exact hf.continuousOn
       have f8:∀z∈S s₀ R,‖f z‖ <=ab:=fun z hz=>
         ŭ kd eR
           (fun w hw=>b7 w (f4 hw))
           (by rwa[closure_ball s₀ hR.ne'])
       exact⟨[],f,by simp,hf,f1,fun z _=>by simp,f8⟩
     ·
       push Not at f1
       obtain⟨ρ,aR,b3⟩:=f1
       have b4:ρ≠s₀:=fun h=>fb (h▸b3)
       have f2:‖ρ-s₀‖ <=r:=by simpa[Ø,dist_eq_norm]using aR
       have f6:‖ρ-s₀‖ <R:=lt_of_le_of_lt f2 b1
       set f₁:A->A:=fun z=>
         (((R:A)^2-b A (ρ-s₀)*(z-s₀))/(R:A))*dslope f ρ z
       have fk:ă A f₁ (S s₀ R):=by
         have fl:∃U:Set A,IsOpen U/\S s₀ R⊆U/\
             Î A f U:=by
           refine⟨{z | AnalyticAt A f z},isOpen_analyticAt A f,fun z hz=>hf z hz,
             fun z hz=>hz.differentiableAt.differentiableWithinAt⟩
         obtain⟨U,f3,f5,fI⟩:=fl
         have fF:U∈𝓝 ρ:=
           f3.mem_nhds (f5 (þ b1.le aR))
         have fD:Î A (dslope f ρ) U:=
           (ō fF).mpr fI
         have fq:ă A (dslope f ρ) (S s₀ R):=
           (fD.analyticOnNhd f3).mono f5
         have fp:ă A
             (fun z:A=>((R:A)^2-b A (ρ-s₀)*(z-s₀))/(R:A))
             (S s₀ R):=by
           refine(((analyticOnNhd_const.sub
             (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
             analyticOnNhd_const) fun z _=>Complex.ofReal_ne_zero.mpr hR.ne')
         exact fp.mul fq
       have b6:∀z∈S s₀ R,f z=f₁ z*af s₀ R ρ z:=by
         intro z hz
         have fC:(R:A)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
         have bR:=bu hR f6
           (by simpa[Ø,dist_eq_norm]using hz)
         have ft:(z-ρ)*dslope f ρ z=f z:=by
           have:=sub_smul_dslope f ρ z
           rw[b3,sub_zero,smul_eq_mul]at this
           exact this
         dsimp only[f₁,af]
         calc f z=(z-ρ)*dslope f ρ z:=ft.symm
           _=(((R:A)^2-b A (ρ-s₀)*(z-s₀))/(R:A)*dslope f ρ z)*
               ((R:A)*(z-ρ)/((R:A)^2-b A (ρ-s₀)*(z-s₀))):=by
               field_simp[fC,bR]
       have fu:f₁ s₀≠0:=by
         intro h0
         have:=b6 s₀ (Ý hR.le)
         rw[h0,zero_mul]at this
         exact fb this
       have fv:∀z∈iv s₀ R,‖f₁ z‖ <=ab:=by
         intro z hz
         have h1:=congrArg norm (b6 z (ü hz))
         rw[norm_mul,cS hR f6 hz,mul_one]at h1
         rw[←h1]
         exact b7 z hz
       have fo:‖f s₀‖ *q<=‖f₁ s₀‖ :=by
         have h1:=congrArg norm (b6 s₀ (Ý hR.le))
         rw[norm_mul,c4 hR]at h1
         have fL:0<‖ρ-s₀‖ :=norm_pos_iff.mpr (sub_ne_zero.mpr b4)
         have hle:‖ρ-s₀‖ /R<=r/R:=Á f2 hR.le
         have h2:‖f s₀‖ <=‖f₁ s₀‖ *(r/R):=by
           rw[h1]
           exact i hle (norm_nonneg _)
         rw[fx,mul_div_assoc',div_le_iff₀ hr]
         have h3:=À h2 hR.le
         have h4:‖f₁ s₀‖ *(r/R)*R=‖f₁ s₀‖ *r:=by field_simp[hR.ne']
         linarith
       have fw:ab<‖f₁ s₀‖ *q^k:=by
         have fh:0<=q^k:=pow_nonneg (by positivity) k
         calc ab<‖f s₀‖ *q^(k+1):=f0
           _=(‖f s₀‖ *q)*q^k:=by rw[pow_succ'];ring
           _<=‖f₁ s₀‖ *q^k:=À fo fh
       obtain⟨L₁,h,fy,bd,b5,b2,c0⟩:=ih f₁ fk fu fv fw
       refine⟨ρ::L₁,h, ?_,bd,b5, ?_,c0⟩
       · intro w hw
         rcases List.mem_cons.mp hw with rfl | fK
         · exact⟨aR,b4⟩
         · exact fy w fK
       · intro z hz
         rw[b6 z hz,b2 z hz,i9,kl]
         ring
 obtain⟨L,h,hL,bd,b5,b2,c0⟩:=fB N g hg fc fA hN
 refine⟨L,h, ?_, ?_,bd,b5,b2,c0⟩
 · intro ρ ff
   obtain⟨aR,b4⟩:=hL ρ ff
   refine⟨aR,b4, ?_⟩
   rw[b2 ρ (þ b1.le aR)]
   have fj:af s₀ R ρ ρ=0:=by simp[af]
   have fi:(L.map (fun w=>af s₀ R w ρ)).prod=0:=
     List.prod_eq_zero (List.mem_map.mpr ⟨ρ,ff,fj⟩)
   rw[fi,mul_zero]
 · intro ρ aR b3
   have f7:=b2 ρ (þ b1.le aR)
   rw[b3]at f7
   have h0:(L.map (fun w=>af s₀ R w ρ)).prod=0:=
     (mul_eq_zero.mp f7.symm).resolve_left (b5 ρ aR)
   obtain⟨w,fe,f9⟩:=List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
   have bR:=bu hR
     (lt_of_le_of_lt (by simpa[Ø,dist_eq_norm]using(hL w fe).1) b1)
     (by simpa[Ø,dist_eq_norm]using
       (þ b1.le aR))
   unfold af at f9
   have fE:(R:A)*(ρ-w)=0:=(div_eq_zero_iff.mp f9).resolve_right bR
   have fG:ρ=w:=sub_eq_zero.mp ((mul_eq_zero.mp fE).resolve_left
     (Complex.ofReal_ne_zero.mpr hR.ne'))
   exact fG▸fe
set_option maxHeartbeats 2000000 in
theorem d2 {H:A->A} {s₀ z:A} {r:D}
   (hH:Î A H (m s₀ r)) (hz:z∈m s₀ r):
   HasDerivAt (fun w:A=>∫u in(0:D)..1,(w-s₀)*H (s₀+(u:A)*(w-s₀))) (H z) z:=by
 have eR:ă A H (m s₀ r):=hH.analyticOnNhd iF
 have b2:ContinuousOn H (m s₀ r):=eR.continuousOn
 have f6:ă A (deriv H) (m s₀ r):=fun w hw=>(eR w hw).deriv
 have b3:ContinuousOn (deriv H) (m s₀ r):=f6.continuousOn
 set δ:D:=(r-‖z-s₀‖)/2 with fh
 have aR:0<δ:=by
   rw[ú,dist_eq_norm]at hz
   linarith
 have ab:∀w∈S z δ,∀u∈ğ (0:D) 1,
     s₀+(u:A)*(w-s₀)∈m s₀ r:=by
   intro w hw u hu
   rw[Ø,dist_eq_norm]at hw
   rw[ú,dist_eq_norm,add_sub_cancel_left,norm_mul,È,
     Æ hu.1]
   have f2:‖w-s₀‖ <=‖z-s₀‖ +δ:=by
     have b7:=norm_add_le (w-z) (z-s₀)
     rw[sub_add_sub_cancel]at b7
     linarith
   have ff:‖z-s₀‖ +δ<r:=by
     rw[ú,dist_eq_norm]at hz;linarith
   calc u*‖w-s₀‖ <=1*‖w-s₀‖ :=À hu.2 (norm_nonneg _)
     _=‖w-s₀‖ :=one_mul _
     _<=‖z-s₀‖ +δ:=f2
     _<r:=ff
 set Φ:A×D->A:=fun p=>s₀+(p.2:A)*(p.1-s₀)
 have f4:Continuous Φ:=by fun_prop
 set K:Set A:=Φ '' (S z δ×ˢ ğ (0:D) 1)
 have bR:IsCompact K:=((isCompact_closedBall z δ).prod isCompact_Icc).image f4
 have c0:K⊆m s₀ r:=by
   rintro _ ⟨⟨w,u⟩,⟨hw,hu⟩,rfl⟩
   exact ab w hw u hu
 obtain⟨M₁,f7⟩:=bR.exists_bound_of_continuousOn (b2.mono c0)
 obtain⟨M₂,f8⟩:=bR.exists_bound_of_continuousOn (b3.mono c0)
 set B:D:=|M₁| +(‖z-s₀‖ +δ)*|M₂|
 have f9:HasDerivAt
     (fun w:A=>∫u in(0:D)..1,(w-s₀)*H (s₀+(u:A)*(w-s₀)))
     (∫u in(0:D)..1,
       (H (s₀+(u:A)*(z-s₀))+(z-s₀)*((u:A)*deriv H (s₀+(u:A)*(z-s₀))))) z:=by
   refine(ĵ
     (F:=fun w u=>(w-s₀)*H (s₀+(u:A)*(w-s₀)))
     (F':=fun w u=>H (s₀+(u:A)*(w-s₀))+
       (w-s₀)*((u:A)*deriv H (s₀+(u:A)*(w-s₀))))
     (bound:=fun _:D=>B)
     (ħ z aR) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c:=B)) ?_).2
   · filter_upwards[ħ z aR]with w hw
     have fc:ContinuousOn (fun u:D=>(w-s₀)*H (s₀+(u:A)*(w-s₀))) (Z 0 1):=by
       rw[ì zero_le_one]
       refine continuousOn_const.mul (b2.comp ?_ fun u hu=>
         ab w (Û hw) u hu)
       exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
     exact(fc.mono km).aestronglyMeasurable measurableSet_uIoc
   · have fe:ContinuousOn (fun u:D=>(z-s₀)*H (s₀+(u:A)*(z-s₀))) (Z 0 1):=by
       rw[ì zero_le_one]
       refine continuousOn_const.mul (b2.comp ?_ fun u hu=>
         ab z (Ý aR.le) u hu)
       exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
     exact fe.intervalIntegrable
   · have fa:ContinuousOn (fun u:D=>
         H (s₀+(u:A)*(z-s₀))+
           (z-s₀)*((u:A)*deriv H (s₀+(u:A)*(z-s₀)))) (Z 0 1):=by
       rw[ì zero_le_one]
       have hcomp:ContinuousOn (fun u:D=>s₀+(u:A)*(z-s₀)) (ğ 0 1):=
         continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
       exact(b2.comp hcomp fun u hu=>ab z (Ý aR.le) u hu).add
         (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
           (b3.comp hcomp fun u hu=>ab z (Ý aR.le) u hu)))
     exact(fa.mono km).aestronglyMeasurable measurableSet_uIoc
   · refine Eventually.of_forall fun u hu w hw=> ?_
     rw[Ŝ zero_le_one]at hu
     have b1:u∈ğ (0:D) 1:=⟨hu.1.le,hu.2⟩
     have f1:w∈S z δ:=Û hw
     have f0:s₀+(u:A)*(w-s₀)∈K:=
       ⟨(w,u),⟨f1,b1⟩,rfl⟩
     have h1:‖H (s₀+(u:A)*(w-s₀))‖ <=|M₁| :=
       (f7 _ f0).trans (le_abs_self M₁)
     have h2:‖deriv H (s₀+(u:A)*(w-s₀))‖ <=|M₂| :=
       (f8 _ f0).trans (le_abs_self M₂)
     have f2:‖w-s₀‖ <=‖z-s₀‖ +δ:=by
       have b7:=norm_add_le (w-z) (z-s₀)
       rw[sub_add_sub_cancel]at b7
       rw[Ø,dist_eq_norm]at f1
       linarith
     have fi:u*‖deriv H (s₀+(u:A)*(w-s₀))‖ <=1*|M₂| :=
       mul_le_mul b1.2 h2 (norm_nonneg _) zero_le_one
     calc‖H (s₀+(u:A)*(w-s₀))+
             (w-s₀)*((u:A)*deriv H (s₀+(u:A)*(w-s₀)))‖
         <=‖H (s₀+(u:A)*(w-s₀))‖ +
           ‖w-s₀‖ *(u*‖deriv H (s₀+(u:A)*(w-s₀))‖):=by
           refine(norm_add_le _ _).trans ?_
           rw[norm_mul,norm_mul,È,Æ b1.1]
       _<=|M₁| +(‖z-s₀‖ +δ)*(1*|M₂|):=by
           gcongr
           exact mul_nonneg b1.1 (norm_nonneg _)
       _=B:=by dsimp only[B];ring
   · refine Eventually.of_forall fun u hu w hw=> ?_
     rw[Ŝ zero_le_one]at hu
     have b1:u∈ğ (0:D) 1:=⟨hu.1.le,hu.2⟩
     have b6:=ab w (Û hw) u b1
     have b4:HasDerivAt H (deriv H (s₀+(u:A)*(w-s₀))) (s₀+(u:A)*(w-s₀)):=
       (hH.differentiableAt (Metric.isOpen_ball.mem_nhds b6)).hasDerivAt
     have b5:HasDerivAt (fun x:A=>s₀+(u:A)*(x-s₀)) (u:A) w:=by
       simpa using(hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u:A))
     have hcomp:=b4.comp w b5
     have hmul:=((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
     refine hmul.congr_deriv ?_
     dsimp [i8]
     ring
 have fb:∫u in(0:D)..1,
     (H (s₀+(u:A)*(z-s₀))+(z-s₀)*((u:A)*deriv H (s₀+(u:A)*(z-s₀))))=
     H z:=by
   have f3:∀u∈Z (0:D) 1,
       HasDerivAt (fun t:D=>(t:A)*H (s₀+(t:A)*(z-s₀)))
         (H (s₀+(u:A)*(z-s₀))+(z-s₀)*((u:A)*deriv H (s₀+(u:A)*(z-s₀)))) u:=by
     intro u hu
     rw[ì zero_le_one]at hu
     have b6:=ab z (Ý aR.le) u hu
     have b4:HasDerivAt H (deriv H (s₀+(u:A)*(z-s₀))) (s₀+(u:A)*(z-s₀)):=
       (hH.differentiableAt (Metric.isOpen_ball.mem_nhds b6)).hasDerivAt
     have b5:HasDerivAt (fun t:D=>s₀+(t:A)*(z-s₀)) (z-s₀) u:=by
       have bd:HasDerivAt (fun t:D=>(t:A)) 1 u:=(hasDerivAt_id u).ofReal_comp
       simpa using(hasDerivAt_const u s₀).fun_add (bd.mul_const (z-s₀))
     have hcomp:HasDerivAt (fun t:D=>H (s₀+(t:A)*(z-s₀)))
         (deriv H (s₀+(u:A)*(z-s₀))*(z-s₀)) u:=
       mg u b4 b5
     have bd:HasDerivAt (fun t:D=>(t:A)) 1 u:=(hasDerivAt_id u).ofReal_comp
     refine(bd.fun_mul hcomp).congr_deriv ?_
     ring
   have f5:ContinuousOn (fun u:D=>
       H (s₀+(u:A)*(z-s₀))+(z-s₀)*((u:A)*deriv H (s₀+(u:A)*(z-s₀))))
       (Z 0 1):=by
     rw[ì zero_le_one]
     have hcomp:ContinuousOn (fun u:D=>s₀+(u:A)*(z-s₀)) (ğ 0 1):=
       continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
     exact(b2.comp hcomp fun u hu=>ab z (Ý aR.le) u hu).add
       (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
         (b3.comp hcomp fun u hu=>ab z (Ý aR.le) u hu)))
   have h:=Å f3 f5.intervalIntegrable
   simpa using h
 rwa[fb]at f9
theorem c1 {h:A->A} {s₀:A} {r:D} (hr:0<r)
   (hh:Î A h (m s₀ r))
   (aR:∀z∈m s₀ r,h z≠0):
   ∃L:A->A,L s₀=0/\
     (∀z∈m s₀ r,HasDerivAt L (deriv h z/h z) z)/\
     (∀z∈m s₀ r,cexp (L z)=h z/h s₀):=by
 set H:A->A:=fun z=>deriv h z/h z
 have b4:Î A H (m s₀ r):=
   (hh.deriv iF).div hh aR
 set L:A->A:=fun w=>∫u in(0:D)..1,(w-s₀)*H (s₀+(u:A)*(w-s₀))
 have b3:L s₀=0:=by simp[L]
 have b1:∀z∈m s₀ r,HasDerivAt L (H z) z:=
   fun z hz=>d2 b4 hz
 refine⟨L,b3,b1,fun z hz=> ?_⟩
 set q:A->A:=fun w=>h w*cexp (-L w)
 have b2:∀w∈m s₀ r,HasDerivAt q 0 w:=by
   intro w hw
   have bR:HasDerivAt h (deriv h w) w:=
     (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
   have b7:HasDerivAt L (deriv h w/h w) w:=b1 w hw
   have c0:HasDerivAt (fun x=>cexp (-L x)) (cexp (-L w)*-(deriv h w/h w)) w:=
     b7.neg.cexp
   refine(bR.mul c0).congr_deriv ?_
   have eR:=aR w hw
   field_simp[eR]
   ring
 have ab:q z=q s₀:=by
   have bd:Convex D (m s₀ r):=convex_ball s₀ r
   refine bd.is_const_of_fderivWithin_eq_zero
     (fun w hw=>((b2 w hw).hasFDerivAt.restrictScalars D).differentiableAt.differentiableWithinAt) ?_
     hz (Ŭ hr)
   intro w hw
   rw[fderivWithin_of_isOpen iF hw,
     ((b2 w hw).hasFDerivAt.restrictScalars D).fderiv]
   simp
 have b6:q s₀=h s₀:=by simp[q,b3]
 have b5:h s₀≠0:=aR s₀ (Ŭ hr)
 rw[b6]at ab
 dsimp only[q]at ab
 have hmul:h z=h s₀*cexp (L z):=by
   calc h z=(h z*cexp (-L z))*cexp (L z):=by
         rw[mul_assoc,←iy,neg_add_cancel,k8,mul_one]
     _=h s₀*cexp (L z):=by rw[ab]
 rw[hmul,mul_div_cancel_left₀ _ b5]
lemma db {s₀:A} {L:List A} {F:A->A->A} {F':A->A}
   (hd:∀ρ∈L,HasDerivAt (F ρ) (F' ρ) s₀)
   (aR:∀ρ∈L,F ρ s₀≠0):
   HasDerivAt (fun z=>(L.map (fun ρ=>F ρ z)).prod)
     ((L.map (fun ρ=>F ρ s₀)).prod*(L.map (fun ρ=>F' ρ/F ρ s₀)).sum) s₀:=by
 induction L with
 | nil=>simp[hasDerivAt_const]
 | cons a t ih=>
   have b3:HasDerivAt (F a) (F' a) s₀:=hd a (Ÿ ..)
   have b1:F a s₀≠0:=aR a (Ÿ ..)
   have b2:=ih (fun ρ ab=>hd ρ (Ŏ a ab))
     (fun ρ ab=>aR ρ (Ŏ a ab))
   have b4:(fun z=>((a::t).map (fun ρ=>F ρ z)).prod)=
       fun z=>F a z*(t.map (fun ρ=>F ρ z)).prod:=by
     funext z;simp
   rw[b4]
   refine(b3.fun_mul b2).congr_deriv ?_
   simp only[i9,kl,kx]
   field_simp[b1]
set_option maxHeartbeats 2000000 in
theorem c8 {g:A->A} {s₀:A} {R r M:D}
   (hr:0<r) (aR:r<R) (hM:1<=M)
   (hg:ă A g (S s₀ R))
   (fp:g s₀≠0)
   (fo:∀z∈S s₀ R,‖g z‖ <=M*‖g s₀‖):
   ∃L:List A,
     (∀ρ∈L,ρ∈S s₀ r/\ρ≠s₀/\g ρ=0)/\
     (∀ρ∈S s₀ r,g ρ=0->ρ∈L)/\
     (-deriv g s₀/g s₀).re<=
       (2/r)*Q M-
         (L.map (fun ρ=>(s₀-ρ).re*(1/‖s₀-ρ‖ ^2-1/R^2))).sum:=by
 have hR:0<R:=lt_trans hr aR
 obtain⟨L,h,hL,f6,b7,b2,b1,fi⟩:=
   da hr aR hg fp
     (fun z hz=>fo z (ü hz))
 have bd:‖(L.map (fun ρ=>af s₀ R ρ s₀)).prod‖ <=1:=by
   have ff:∀(l:List A),(∀ρ∈l,‖ρ-s₀‖ <=R)->
       ‖(l.map (fun ρ=>af s₀ R ρ s₀)).prod‖ <=1:=by
     intro l
     induction l with
     | nil=>intro _;simp
     | cons a t ih=>
       intro hl
       simp only[i9,kl,norm_mul]
       have ha:‖af s₀ R a s₀‖ <=1:=by
         rw[c4 hR]
         exact(div_le_one hR).mpr (hl a (Ÿ ..))
       have ht:=ih (fun ρ ab=>hl ρ (Ŏ a ab))
       nlinarith[norm_nonneg (af s₀ R a s₀),
         norm_nonneg (t.map (fun ρ=>af s₀ R ρ s₀)).prod]
   refine ff L fun ρ ab=> ?_
   have h1:‖ρ-s₀‖ <=r:=by simpa[Ø,dist_eq_norm]using(hL ρ ab).1
   exact h1.trans aR.le
 have f7:‖g s₀‖ <=‖h s₀‖ :=by
   have h1:=congrArg norm (b1 s₀ (Ý hR.le))
   rw[norm_mul]at h1
   rw[h1]
   exact mul_le_of_le_one_right (norm_nonneg _) bd
 have b5:h s₀≠0:=b2 s₀ (Ý hr.le)
 have b3:0<‖h s₀‖ :=norm_pos_iff.mpr b5
 have f1:Î A h (m s₀ r):=
   (b7.mono (Metric.ball_subset_closedBall.trans (þ aR.le))).differentiableOn
 obtain⟨Log,f9,b4,eR⟩:=
   c1 hr f1 (fun z hz=>b2 z (Û hz))
 have bR:Î A Log (m s₀ r):=
   fun z hz=>(b4 z hz).differentiableAt.differentiableWithinAt
 have f0:∀z∈m s₀ r,(Log z).re<=Q M:=by
   intro z hz
   have h1:E (Log z).re=‖h z/h s₀‖ :=by
     rw[←ð,eR z hz]
   have h2:‖h z/h s₀‖ <=M:=by
     rw[norm_div,div_le_iff₀ b3]
     have fq:‖h z‖ <=M*‖g s₀‖ :=
       fi z (þ aR.le (Û hz))
     have fm:0<=M:=by linarith
     exact fq.trans (i f7 fm)
   have h3:(Log z).re=Q ‖h z/h s₀‖ :=by
     rw[←h1,Ź]
   rw[h3]
   have fk:0<‖h z/h s₀‖ :=by
     rw[norm_div]
     exact div_pos (norm_pos_iff.mpr (b2 z (Û hz))) b3
   exact d fk h2
 have ft:‖deriv h s₀/h s₀‖ <=(2/r)*Q M:=by
   have h1:=cX hr bR f0
   rw[(b4 s₀ (Ŭ hr)).deriv,f9,jj,sub_zero]at h1
   exact h1
 have b6:∀ρ∈L,af s₀ R ρ s₀≠0:=by
   intro ρ ab
   rw[bx hR]
   exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hL ρ ab).2.1))
     (Complex.ofReal_ne_zero.mpr hR.ne')
 have fe:=db (s₀:=s₀) (L:=L)
   (F:=fun ρ z=>af s₀ R ρ z)
   (F':=fun ρ=>deriv (af s₀ R ρ) s₀)
   (fun ρ _=>(br hR).congr_deriv
     (br hR).deriv.symm)
   b6
 have fb:HasDerivAt h (deriv h s₀) s₀:=
   (b7 s₀ (Ý hR.le)).differentiableAt.hasDerivAt
 have f8:=fb.fun_mul fe
 have c0:g=ᶠ[𝓝 s₀] fun z=>h z*(L.map (fun ρ=>af s₀ R ρ z)).prod:=by
   filter_upwards[Metric.closedBall_mem_nhds s₀ hR]with z hz
   exact b1 z hz
 have fh:deriv g s₀=
     deriv h s₀*(L.map (fun ρ=>af s₀ R ρ s₀)).prod+
     h s₀*((L.map (fun ρ=>af s₀ R ρ s₀)).prod*
       (L.map (fun ρ=>deriv (af s₀ R ρ) s₀/af s₀ R ρ s₀)).sum):=by
   rw[c0.deriv_eq,f8.deriv]
 have fa:(L.map (fun ρ=>af s₀ R ρ s₀)).prod≠0:=
   List.prod_ne_zero (by
     intro fj
     obtain⟨ρ,fl,h0⟩:=List.mem_map.mp fj
     exact b6 ρ fl h0)
 have fc:deriv g s₀/g s₀=
     deriv h s₀/h s₀+
       (L.map (fun ρ=>deriv (af s₀ R ρ) s₀/af s₀ R ρ s₀)).sum:=by
   rw[fh,b1 s₀ (Ý hR.le)]
   field_simp[b5,fa]
 have f5:
     ((L.map (fun ρ=>deriv (af s₀ R ρ) s₀/af s₀ R ρ s₀)).sum).re=
     (L.map (fun ρ=>(s₀-ρ).re*(1/‖s₀-ρ‖ ^2-1/R^2))).sum:=by
   have f2:∀(l:List A),(∀ρ∈l,ρ≠s₀)->
       ((l.map (fun ρ=>deriv (af s₀ R ρ) s₀/af s₀ R ρ s₀)).sum).re=
       (l.map (fun ρ=>(s₀-ρ).re*(1/‖s₀-ρ‖ ^2-1/R^2))).sum:=by
     intro l
     induction l with
     | nil=>intro _;simp
     | cons a t ih=>
       intro hl
       simp only[i9,kx,Ō]
       rw[b9 hR (hl a (Ÿ ..)),
         ih (fun ρ ab=>hl ρ (Ŏ a ab))]
   exact f2 L (fun ρ ab=>(hL ρ ab).2.1)
 have f4:(-(deriv h s₀/h s₀)).re<=(2/r)*Q M:=by
   rw[iG]
   have h1:=(abs_le.mp (k (deriv h s₀/h s₀))).1
   linarith
 refine⟨L,hL,f6, ?_⟩
 have f3:-deriv g s₀/g s₀=-(deriv g s₀/g s₀):=by ring
 rw[f3,fc,neg_add,Ō,iG,iG,f5]
 rw[iG]at f4
 linarith
theorem dH {g:A->A} {s₀:A} {R r M:D}
   (hr:0<r) (ab:r<R) (hM:1<=M)
   (hg:ă A g (S s₀ R))
   (b7:g s₀≠0)
   (b6:∀z∈S s₀ R,‖g z‖ <=M*‖g s₀‖)
   (b3:∀ρ∈S s₀ r,g ρ=0->ρ.re<= s₀.re):
   (-deriv g s₀/g s₀).re<=(2/r)*Q M:=by
 have hR:0<R:=lt_trans hr ab
 obtain⟨L,hL,_,hle⟩:=c8 hr ab hM hg b7 b6
 have bd:
     0<=(L.map (fun ρ=>(s₀-ρ).re*(1/‖s₀-ρ‖ ^2-1/R^2))).sum:=by
   refine lx ?_
   intro x hx
   obtain⟨ρ,b4,rfl⟩:=List.mem_map.mp hx
   obtain⟨aR,b1,b2⟩:=hL ρ b4
   have b5:‖ρ-s₀‖ <R:=lt_of_le_of_lt
     (by simpa[Ø,dist_eq_norm]using aR) ab
   rw[←b9 hR b1]
   exact bP hR b1 b5 (b3 ρ aR b2)
 linarith
theorem d7 {g:A->A} {s₀ ab:A} {R r M:D}
   (hr:0<r) (aR:r<R) (hM:1<=M)
   (hg:ă A g (S s₀ R))
   (f5:g s₀≠0)
   (f4:∀z∈S s₀ R,‖g z‖ <=M*‖g s₀‖)
   (bR:∀ρ∈S s₀ r,g ρ=0->ρ.re<= s₀.re)
   (b4:ab∈S s₀ r) (b3:g ab=0):
   (-deriv g s₀/g s₀).re<=
     (2/r)*Q M+(s₀-ab).re/R^2-(1/(s₀-ab)).re:=by
 have hR:0<R:=lt_trans hr aR
 obtain⟨L,hL,bd,hle⟩:=c8 hr aR hM hg f5 f4
 have b7:ab∈L:=bd ab b4 b3
 set φ:A->D:=fun ρ=>(s₀-ρ).re*(1/‖s₀-ρ‖ ^2-1/R^2)
 have b5:∀ρ∈L,0<=φ ρ:=by
   intro ρ f1
   obtain⟨b1,b2,b6⟩:=hL ρ f1
   have f2:‖ρ-s₀‖ <R:=lt_of_le_of_lt
     (by simpa[Ø,dist_eq_norm]using b1) aR
   dsimp only[φ]
   rw[←b9 hR b2]
   exact bP hR b2 f2 (bR ρ b1 b6)
 have f7:φ ab<=(L.map φ).sum:=by
   have c0:∀(l:List A),(∀ρ∈l,0<=φ ρ)->ab∈l->φ ab<=(l.map φ).sum:=by
     intro l
     induction l with
     | nil=>intro _ h;simp at h
     | cons a t ih=>
       intro hl eR
       simp only[i9,kx]
       rcases List.mem_cons.mp eR with rfl | ht
       · have fa:0<=(t.map φ).sum:=lx fun x hx=>by
           obtain⟨ρ,f3,rfl⟩:=List.mem_map.mp hx
           exact hl ρ (Ŏ _ f3)
         linarith
       · have f9:0<=φ a:=hl a (Ÿ ..)
         have fb:=ih (fun ρ f6=>hl ρ (Ŏ a f6)) ht
         linarith
   exact c0 L b5 b7
 have f8:φ ab=(1/(s₀-ab)).re-(s₀-ab).re/R^2:=by
   dsimp only[φ]
   have f0:(1/(s₀-ab)).re=(s₀-ab).re/‖s₀-ab‖ ^2:=by
     rw[one_div,lB,Ĝ]
   rw[f0]
   ring
 linarith
def a5 (t:D):D:=t-(⌊t⌋₊:D)
lemma aL {t:D} (ht:0<=t):0<=a5 t:=
 sub_nonneg.mpr (ĳ ht)
lemma aK (t:D):a5 t<1:=by
 unfold a5
 linarith[ŋ t]
lemma aV {t:D} (ht:0<=t):‖((a5 t:D):A)‖ <=1:=by
 rw[È,Æ (aL ht)]
 exact(aK t).le
lemma aG:Measurable a5:=
 measurable_id.sub (measurable_from_top.comp ja)
lemma cv (t:D):
   ar.a7 (fun _:ℕ=>(1:A)) t=(⌊t⌋₊:A):=by
 unfold ar.a7
 simp
lemma d4:
   IsPreconnected ({s:A | 0<s.re}\{(1:A)}):=by
 set U:Set A:={s:A | 0<s.re}\{(1:A)}
 have b1:(2:A)∈U:=by
   refine⟨by norm_num, ?_⟩
   intro h;have:=congrArg j h;norm_num at this
 have aR:∀a b:A,a∈U->b∈U->
     (∀t∈ğ (0:D) 1,(1-(t:A))*a+(t:A)*b∈U)->
     JoinedIn U a b:=by
   intro a b ha hb bR
   refine⟨{
     toFun:=fun t=>(1-((t:D):A))*a+((t:D):A)*b
     continuous_toFun:=by fun_prop
     source':=by simp
     target':=by simp
   },fun t=>bR t t.2⟩
 have b7:∀z∈U,JoinedIn U z (2:A):=by
   intro z hz
   have b4:0<z.re:=hz.1
   have bd:z≠1:=hz.2
   by_cases b2:z.im=0
   · by_cases eR:1<z.re
     · refine aR z 2 hz b1 fun t ht=> ?_
       have ab:((1-(t:A))*z+(t:A)*2).re=(1-t)*z.re+2*t:=by
         simp[Ĕ];ring
       refine⟨show 0<((1-(t:A))*z+(t:A)*2).re by rw[ab];nlinarith[ht.1,ht.2], ?_⟩
       intro h1
       have c0:((1-(t:A))*z+(t:A)*2).re=1:=by
         rw[ľ]at h1;rw[h1,iR]
       rw[ab]at c0
       have f3:0<=(1-t)*(z.re-1):=mul_nonneg (by linarith[ht.2]) (by linarith)
       rcases eq_or_lt_of_le ht.1 with rfl | f1
       · linarith
       · nlinarith
     ·
       have f2:z.re<1:=lt_of_le_of_ne (le_of_not_gt eR) fun heq=>
         bd (ŵ heq (by simpa using b2))
       have b6:z+I∈U:=by
         refine⟨by simpa using b4, ?_⟩
         intro h1;have:=congrArg n h1;simp[b2]at this
       have b5:(2:A)+I∈U:=by
         refine⟨by norm_num, ?_⟩
         intro h1;have:=congrArg n h1;simp at this
       have h1:JoinedIn U z (z+I):=aR z (z+I) hz b6 fun t ht=>by
         have ab:((1-(t:A))*z+(t:A)*(z+I)).re=z.re:=by
           simp[Ĕ];ring
         refine⟨show 0<((1-(t:A))*z+(t:A)*(z+I)).re by rw[ab];exact b4, ?_⟩
         intro h1;rw[ľ]at h1
         have:=congrArg j h1;rw[ab,iR]at this;linarith
       have h2:JoinedIn U (z+I) (2+I):=aR (z+I) (2+I) b6 b5 fun t ht=>by
         have ab:((1-(t:A))*(z+I)+(t:A)*(2+I)).re=(1-t)*z.re+2*t:=by
           simp[Ĕ];ring
         have b3:((1-(t:A))*(z+I)+(t:A)*(2+I)).im=1:=by
           simp[Ŵ,b2]
         refine⟨show 0<((1-(t:A))*(z+I)+(t:A)*(2+I)).re by
           rw[ab];nlinarith[ht.1,ht.2], ?_⟩
         intro h1;rw[ľ]at h1
         have:=congrArg n h1;rw[b3,ŝ]at this;norm_num at this
       have h3:JoinedIn U (2+I) 2:=aR (2+I) 2 b5 b1 fun t ht=>by
         have ab:((1-(t:A))*(2+I)+(t:A)*2).re=2:=by
           simp[Ĕ];ring
         refine⟨show 0<((1-(t:A))*(2+I)+(t:A)*2).re by rw[ab];norm_num, ?_⟩
         intro h1;rw[ľ]at h1
         have:=congrArg j h1;rw[ab,iR]at this;norm_num at this
       exact(h1.trans h2).trans h3
   ·
     set w:A:=(2:A)+I*(z.im:A)
     have hw:w∈U:=by
       refine⟨by simp[w], ?_⟩
       intro h1;have:=congrArg j h1;simp[w]at this
     have h1:JoinedIn U z w:=aR z w hz hw fun t ht=>by
       have ab:((1-(t:A))*z+(t:A)*w).re=(1-t)*z.re+2*t:=by
         simp[w,Ĕ];ring
       have b3:((1-(t:A))*z+(t:A)*w).im=z.im:=by
         simp[w,Ŵ];ring
       refine⟨show 0<((1-(t:A))*z+(t:A)*w).re by
         rw[ab];rcases eq_or_lt_of_le ht.1 with rfl | f1<;>nlinarith[ht.1,ht.2], ?_⟩
       intro h1;rw[ľ]at h1
       have:=congrArg n h1;rw[b3,ŝ]at this;exact b2 this
     have h2:JoinedIn U w 2:=aR w 2 hw b1 fun t ht=>by
       have ab:((1-(t:A))*w+(t:A)*2).re=2:=by
         simp[w,Ĕ];ring
       refine⟨show 0<((1-(t:A))*w+(t:A)*2).re by rw[ab];norm_num, ?_⟩
       intro h1;rw[ľ]at h1
       have:=congrArg j h1;rw[ab,iR]at this;norm_num at this
     exact h1.trans h2
 have f0:IsPathConnected U:=⟨2,b1,fun z hz=>(b7 z hz).symm⟩
 exact f0.isConnected.isPreconnected
theorem b8 {s:A} (hs:0<s.re) (f3:s≠1):
   O s-1/(s-1)=
     1-s*∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-s-1):=by
 set U:Set A:={z:A | 0<z.re}\{(1:A)}
 have b6:IsOpen U:=
   (isOpen_lt continuous_const ĥ).sdiff isClosed_singleton
 have b4:ă A (fun z:A=>O z-1/(z-1)) U:=by
   refine Ń (fun z hz=> ?_) b6
   have aR:z≠1:=hz.2
   exact((differentiableAt_riemannZeta aR).sub
     ((differentiableAt_const (1:A)).div ((differentiableAt_id).sub (differentiableAt_const 1))
       (sub_ne_zero.mpr aR))).differentiableWithinAt
 have b2:Measurable (fun t:D=>-((a5 t:D):A)):=
   (Complex.measurable_ofReal.comp aG).neg
 have bd:∀t:D,1<=t->‖-((a5 t:D):A)‖ <=1*t^(0:D):=by
   intro t ht
   rw[norm_neg,ib,mul_one]
   exact aV (zero_le_one.trans ht)
 have b5:ă A
     (fun z:A=>1-z*∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-z-1)) U:=by
   have h1:=ar.bS b2 zero_le_one bd
   have f0:(fun z:A=>1+z*∫t in Ioi (1:D),(-((a5 t:D):A))*(t:A)^(-z-1))=
       fun z:A=>1-z*∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-z-1):=by
     funext z
     have c0:(fun t:D=>(-((a5 t:D):A))*(t:A)^(-z-1))=
         fun t:D=>-(((a5 t:D):A)*(t:A)^(-z-1)):=by funext t;ring
     rw[c0,j9]
     ring
   rw[f0]at h1
   exact h1.mono (fun z hz=>hz.1)
 have b3:∀z:A,1<z.re->
     O z-1/(z-1)=
       1-z*∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-z-1):=by
   intro z hz
   have bR:LSeries (fun _:ℕ=>(1:A)) z=O z:=by
     have h1:=ĉ hz
     rw[kI]at h1
     exact h1
   have hsum:Đ (fun _:ℕ=>(1:A)) z:=by
     have h1:=ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
     refine h1.congr fun n=> ?_
     rcases eq_or_ne n 0 with rfl | hn
     · simp[p]
     · simp[p,hn,ŏ]
   have b1:∀t:D,1<=t->‖ar.a7 (fun _:ℕ=>(1:A)) t‖ <=1*t:=by
     intro t ht
     rw[cv,one_mul,lX]
     exact ĳ (zero_le_one.trans ht)
   have ab:=ar.d1 b1 hz hsum
   rw[bR]at ab
   rw[ab]
   have f2:(fun t:D=>(ar.a7 (fun _:ℕ=>(1:A)) t-(t:A))*
         (t:A)^(-z-1))=
       fun t:D=>-(((a5 t:D):A)*(t:A)^(-z-1)):=by
     funext t
     rw[cv]
     unfold a5
     push_cast
     ring
   rw[f2,j9]
   ring
 have f1:(fun z:A=>O z-1/(z-1))=ᶠ[𝓝 (2:A)]
     (fun z:A=>1-z*∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-z-1)):=by
   have b7:IsOpen {z:A | 1<z.re}:=isOpen_lt continuous_const ĥ
   filter_upwards[b7.mem_nhds (by norm_num:(1:D)<(2:A).re)]with z hz
   exact b3 z hz
 have eR:(2:A)∈U:=⟨by norm_num,fun h=>by
   have:=congrArg j h;norm_num at this⟩
 exact b4.eqOn_of_preconnected_of_eventuallyEq b5 d4
   eR f1 ⟨hs,f3⟩
lemma dn {a:D} (ha:1<=a) {s:A} (hs:0<s.re):
   ‖∫t in Ioi a,((a5 t:D):A)*(t:A)^(-s-1)‖ <=a^(-s.re)/s.re:=by
 have ab:0<a:=zero_lt_one.trans_le ha
 have b1:-s.re-1< -1:=by linarith
 have b3:ò (fun t:D=>t^(-s.re-1)) (Ioi a):=
   integrableOn_Ioi_rpow_of_lt b1 ab
 have b4:∫t in Ioi a,t^(-s.re-1)=a^(-s.re)/s.re:=by
   rw[integral_Ioi_rpow_of_lt b1 ab]
   have h1:-s.re-1+1=-s.re:=by ring
   rw[h1];field_simp[hs.ne']
 calc‖∫t in Ioi a,((a5 t:D):A)*(t:A)^(-s-1)‖
     <=∫t in Ioi a,‖((a5 t:D):A)*(t:A)^(-s-1)‖ :=
       Ņ _
   _<=∫t in Ioi a,t^(-s.re-1):=by
       refine Ű ?_ b3 measurableSet_Ioi fun t ht=> ?_
       · have b2:ò (fun t:D=>((a5 t:D):A)*(t:A)^(-s-1)) (Ioi (1:D)):=
           ar.ba
             (Complex.measurable_ofReal.comp aG)
             (fun u hu=>by simpa[ib]using aV (zero_le_one.trans hu)) hs
         exact(b2.mono_set (Ioi_subset_Ioi ha)).norm
       · have aR:0<t:=ab.trans ht
         rw[norm_mul,â aR]
         have b5:(-s-1).re=-s.re-1:=by simp
         rw[b5]
         exact mul_le_of_le_one_left (r aR.le _) (aV aR.le)
   _=a^(-s.re)/s.re:=b4
theorem bY {s:A} (hs:0<s.re) (b2:s≠1):
   ‖O s‖ <=1/‖s-1‖ +1+‖s‖ /s.re:=by
 have b1:=b8 hs b2
 have aR:O s=
     1/(s-1)+1-s*∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-s-1):=by
   linear_combination b1
 have ab:=dn le_rfl hs
 rw[jH]at ab
 rw[aR]
 calc‖1/(s-1)+1-s*∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-s-1)‖
     <=‖1/(s-1)+1‖ +‖s*∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-s-1)‖ :=
       norm_sub_le _ _
   _<=(‖1/(s-1)‖ +‖(1:A)‖)+‖s‖ *‖∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-s-1)‖ :=by
       rw[norm_mul];gcongr;exact norm_add_le _ _
   _<=(1/‖s-1‖ +1)+‖s‖ *(1/s.re):=by
       rw[norm_div,norm_one];gcongr
   _=1/‖s-1‖ +1+‖s‖ /s.re:=by ring
theorem c5 {s:A} (bd:1/2<= s.re) (b7:s.re<=2)
   (b1:1<=|s.im|):
   ‖O s‖ <=3*(|s.im| +2):=by
 have ab:0<s.re:=by linarith
 have b2:s≠1:=by
   intro h;rw[h,ŝ,abs_zero]at b1;linarith
 have b6:=bY ab b2
 have aR:1<=‖s-1‖ :=by
   have h1:=á (s-1)
   simp only[Ő,ŝ,sub_zero]at h1
   linarith
 have b4:1/‖s-1‖ <=1:=(div_le_one (by linarith)).mpr aR
 have b5:‖s‖ <=|s.im| +2:=by
   have h1:=iK s
   rw[abs_of_pos ab]at h1
   linarith
 have b3:‖s‖ /s.re<=2*(|s.im| +2):=by
   rw[div_le_iff₀ ab]
   nlinarith[abs_nonneg s.im]
 linarith
theorem ca {σ:D} (hσ:1<σ):
   (O (σ:A)).im=0/\
   1/(σ-1)<=(O (σ:A)).re/\
   (O (σ:A)).re<=σ/(σ-1):=by
 have f1:0<(σ:A).re:=by simp;linarith
 have f2:(σ:A)≠1:=by
   intro h;have:=congrArg j h;simp at this;linarith
 have eR:=b8 f1 f2
 have b4:∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-(σ:A)-1)=
     (((∫t in Ioi (1:D),a5 t*t^(-σ-1):D):A)):=by
   have f0:k7 (fun t:D=>((a5 t:D):A)*(t:A)^(-(σ:A)-1))
       (fun t:D=>(((a5 t*t^(-σ-1):D):A))) (Ioi (1:D)):=by
     intro t ht
     have ab:0<t:=zero_lt_one.trans ht
     dsimp only
     have bR:-(σ:A)-1=(((-σ-1:D):A)):=by push_cast;ring
     rw[bR,←Ă ab.le,ń]
   rw[Ŀ measurableSet_Ioi f0]
   exact Complex.ofRealCLM.integral_comp_comm (by
     have aR:-σ-1< -1:=by linarith
     refine(integrableOn_Ioi_rpow_of_lt aR zero_lt_one).mono'
       ((aG.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
     refine ĝ measurableSet_Ioi fun t ht=> ?_
     have ab:0<t:=zero_lt_one.trans ht
     change‖a5 t*t^(-σ-1)‖ <=t^(-σ-1)
     rw[Æ (mul_nonneg (aL ab.le) (r ab.le _))]
     exact mul_le_of_le_one_left (r ab.le _) (aK t).le)
 have b3:O (σ:A)=
     (((1/(σ-1)+1-σ*∫t in Ioi (1:D),a5 t*t^(-σ-1):D):A)):=by
   have h1:O (σ:A)=
       1/((σ:A)-1)+1-(σ:A)*∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-(σ:A)-1):=by
     linear_combination eR
   rw[h1,b4]
   push_cast;rfl
 have b6:0<=∫t in Ioi (1:D),a5 t*t^(-σ-1):=by
   refine kM measurableSet_Ioi fun t ht=> ?_
   have ab:0<t:=zero_lt_one.trans ht
   exact mul_nonneg (aL ab.le) (r ab.le _)
 have b5:∫t in Ioi (1:D),a5 t*t^(-σ-1)<=1/σ:=by
   have aR:-σ-1< -1:=by linarith
   have b2:ò (fun t:D=>t^(-σ-1)) (Ioi (1:D)):=
     integrableOn_Ioi_rpow_of_lt aR zero_lt_one
   have bd:ò (fun t:D=>a5 t*t^(-σ-1)) (Ioi (1:D)):=by
     refine b2.mono' ((aG.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
     refine ĝ measurableSet_Ioi fun t ht=> ?_
     have ab:0<t:=zero_lt_one.trans ht
     change‖a5 t*t^(-σ-1)‖ <=t^(-σ-1)
     rw[Æ (mul_nonneg (aL ab.le) (r ab.le _))]
     exact mul_le_of_le_one_left (r ab.le _) (aK t).le
   have c0:∫t in Ioi (1:D),t^(-σ-1)=1/σ:=by
     rw[integral_Ioi_rpow_of_lt aR zero_lt_one,jH]
     have h1:-σ-1+1=-σ:=by ring
     rw[h1];field_simp[(by linarith:σ≠0)]
   rw[←c0]
   refine Ű bd b2 measurableSet_Ioi fun t ht=> ?_
   have ab:0<t:=zero_lt_one.trans ht
   exact mul_le_of_le_one_left (r ab.le _) (aK t).le
 rw[b3,be,é]
 have b1:0<σ:=by linarith
 have b7:σ-1≠0:=by linarith
 have f4:1/(σ-1)+1=σ/(σ-1):=by field_simp[b7];ring
 have f3:σ*∫t in Ioi (1:D),a5 t*t^(-σ-1)<=1:=by
   have h1:=i b5 b1.le
   rw[mul_one_div_cancel b1.ne']at h1
   exact h1
 refine⟨rfl, ?_, ?_⟩
 · linarith
 · linarith[mul_nonneg b1.le b6]
lemma bT {f:ℕ->A} (hf:∀n,‖f n‖ <=1)
   {σ:D} (hσ:1<σ) (t:D):
   ‖LSeries f ((σ:A)+I*(t:A))‖ <=(O (σ:A)).re:=by
 have hs:1<((σ:A)+I*(t:A)).re:=by simp[hσ]
 have ab:1<(σ:A).re:=by simp[hσ]
 have b1:Summable (fun n:ℕ=>if n=0 then(0:D)else(n:D)^(-σ)):=by
   have h1:=(ArithmeticFunction.LSeriesSummable_zeta_iff.mpr ab).norm
   refine h1.congr fun n=> ?_
   rcases eq_or_ne n 0 with rfl | hn
   · simp[p]
   · rw[ő hn,ŏ,if_neg hn,Ŷ,
       norm_div,norm_one,x (ö hn),
       é,if_neg hn,one_div,ģ (Ï n)]
 have aR:Summable (fun n:ℕ=>‖p f ((σ:A)+I*(t:A)) n‖):=by
   refine iu (fun _=>norm_nonneg _) (fun n=> ?_) b1
   rcases eq_or_ne n 0 with rfl | hn
   · simp[p]
   · rw[ő hn,norm_div,
       x (ö hn),
       show((σ:A)+I*(t:A)).re=σ by simp,if_neg hn,
       ģ (Ï n),div_eq_mul_inv]
     exact mul_le_of_le_one_left (inv_nonneg.mpr (r (Ï n) σ)) (hf n)
 have b3:(O (σ:A)).re=∑' n:ℕ,if n=0 then(0:D)else(n:D)^(-σ):=by
   rw[show O ((σ:A))=riemannZeta ((σ:A)) from rfl,←ĉ ab]
   unfold LSeries
   have b5:=ArithmeticFunction.LSeriesSummable_zeta_iff.mpr ab
   rw[←Ľ,Complex.reCLM.map_tsum b5]
   refine tsum_congr fun n=> ?_
   rcases eq_or_ne n 0 with rfl | hn
   · simp[p]
   · have b2:(0:D)<(n:D):=Nat.cast_pos.mpr (ö hn)
     simp only[p,hn,↓reduceIte,ŏ,Ŷ,
       Ľ]
     have b4:((n:A)^(σ:A))=(((n:D)^σ:D):A):=by
       rw[←Ĭ,Ă b2.le]
     rw[b4,←iD,←ŷ,é,one_div,
       ģ b2.le]
 rw[b3]
 unfold LSeries
 refine(norm_tsum_le_tsum_norm aR).trans ?_
 refine aR.tsum_le_tsum (fun n=> ?_) b1
 rcases eq_or_ne n 0 with rfl | hn
 · simp[p]
 · rw[ő hn,norm_div,
     x (ö hn),
     show((σ:A)+I*(t:A)).re=σ by simp,if_neg hn,
     ģ (Ï n),div_eq_mul_inv]
   exact mul_le_of_le_one_left (inv_nonneg.mpr (r (Ï n) σ)) (hf n)
lemma dW (n:ℕ):‖(ie n:A)‖ <=1:=by
 by_cases h:Squarefree n
 · rw[jI h]
   push_cast
   rw[norm_pow,norm_neg,norm_one,one_pow]
 · simp[ie,h]
theorem bo {σ:D} (hσ:1<σ) (t:D):
   ‖O ((σ:A)+I*(t:A))‖ <=(O (σ:A)).re/\
   ‖1/O ((σ:A)+I*(t:A))‖ <=(O (σ:A)).re/\
   (O (σ:A)).re<=σ/(σ-1):=by
 have hs:1<((σ:A)+I*(t:A)).re:=by simp[hσ]
 have h1:‖O ((σ:A)+I*(t:A))‖ <=(O (σ:A)).re:=by
   rw[show O ((σ:A)+I*(t:A))=riemannZeta ((σ:A)+I*(t:A)) from rfl,←ĉ hs]
   refine bT (fun n=> ?_) hσ t
   rcases eq_or_ne n 0 with rfl | hn
   · simp
   · simp[ŏ,hn]
 have h2:‖1/O ((σ:A)+I*(t:A))‖ <=(O (σ:A)).re:=by
   have hmul:=jr hs
   rw[ĉ hs]at hmul
   have hinv:1/O ((σ:A)+I*(t:A))=
       LSeries (fun n=>(ie n:A)) ((σ:A)+I*(t:A)):=by
     have ab:O ((σ:A)+I*(t:A))≠0:=
       a hs.le
     rw[div_eq_iff ab,mul_comm,hmul]
   rw[hinv]
   exact bT dW hσ t
 exact⟨h1,h2,(ca hσ).2.2⟩
set_option maxHeartbeats 2000000 in
theorem c9 {σ:D} (hσ:1<σ):
   (ag.aj (σ:A)).re<=1/(σ-1)+1:=by
 have bd:0<(σ:A).re:=by simp;linarith
 have bR:(σ:A)≠1:=by
   intro h;have:=congrArg j h;simp at this;linarith
 have f2:Measurable (fun t:D=>((a5 t:D):A)):=
   Complex.measurable_ofReal.comp aG
 have f8:∀t:D,1<=t->‖((a5 t:D):A)‖ <=1*t^(0:D):=by
   intro t ht;simpa[ib]using aV (zero_le_one.trans ht)
 have fe:=ar.bU f2 zero_le_one f8 bd
 have fi:O=ᶠ[𝓝 (σ:A)] fun z:A=>
     1/(z-1)+1-z*∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-z-1):=by
   have fa:IsOpen ({z:A | 0<z.re}\{(1:A)}):=
     (isOpen_lt continuous_const ĥ).sdiff isClosed_singleton
   filter_upwards[fa.mem_nhds ⟨bd,bR⟩]with z hz
   linear_combination b8 hz.1 hz.2
 have f3:HasDerivAt (fun z:A=>1/(z-1)) (-1/((σ:A)-1)^2) (σ:A):=by
   have h1:=((hasDerivAt_id' (σ:A)).sub_const 1).inv (sub_ne_zero.mpr bR)
   refine(h1.congr_of_eventuallyEq (Eventually.of_forall fun z=>by simp[one_div])).congr_deriv ?_
   ring
 have f4:deriv O (σ:A)=
     -1/((σ:A)-1)^2-
       (∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-(σ:A)-1))-
       (σ:A)*(∫t in Ioi (1:D),((a5 t:D):A)*
         (-(Q t:A)*(t:A)^(-(σ:A)-1))):=by
   rw[fi.deriv_eq]
   have h1:=(f3.add_const (1:A)).fun_sub ((hasDerivAt_id' (σ:A)).fun_mul fe)
   rw[h1.deriv]
   ring
 have eR:ò (fun t:D=>a5 t*t^(-σ-1)) (Ioi (1:D)):=by
   have aR:-σ-1< -1:=by linarith
   refine(integrableOn_Ioi_rpow_of_lt aR zero_lt_one).mono'
     ((aG.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
   refine ĝ measurableSet_Ioi fun t ht=> ?_
   have ab:0<t:=zero_lt_one.trans ht
   rw[Æ (mul_nonneg (aL ab.le) (r ab.le _))]
   exact mul_le_of_le_one_left (r ab.le _) (aK t).le
 have f6:(∫t in Ioi (1:D),((a5 t:D):A)*(t:A)^(-(σ:A)-1)).re=
     ∫t in Ioi (1:D),a5 t*t^(-σ-1):=by
   have b4:k7 (fun t:D=>((a5 t:D):A)*(t:A)^(-(σ:A)-1))
       (fun t:D=>(((a5 t*t^(-σ-1):D):A))) (Ioi (1:D)):=by
     intro t ht
     have ab:0<t:=zero_lt_one.trans ht
     dsimp only
     have b3:-(σ:A)-1=(((-σ-1:D):A)):=by push_cast;ring
     rw[b3,←Ă ab.le,ń]
   rw[Ŀ measurableSet_Ioi b4]
   have b2:=Complex.ofRealCLM.integral_comp_comm eR
   simpa[jV]using congrArg j b2
 have f0:ò (fun t:D=>-(a5 t*Q t*t^(-σ-1))) (Ioi (1:D)):=by
   set e:D:=(σ-1)/2
   have fj:0<e:=by dsimp only[e];linarith
   have aR:e-σ-1< -1:=by dsimp only[e];linarith
   refine((integrableOn_Ioi_rpow_of_lt aR zero_lt_one).const_mul e⁻¹).mono'
     (((aG.mul kr).mul (measurable_id.pow_const _)).neg.aestronglyMeasurable) ?_
   refine ĝ measurableSet_Ioi fun t ht=> ?_
   have b1:1<t:=ht
   have ab:0<t:=zero_lt_one.trans b1
   rw[norm_neg,Æ (mul_nonneg (mul_nonneg (aL ab.le)
     (î b1.le)) (r ab.le _))]
   have ff:Q t<=e⁻¹*t^e:=by
     have:=jb ab.le fj
     linarith[show t^e/e=e⁻¹*t^e by ring]
   have f9:t^e*t^(-σ-1)=t^(e-σ-1):=by
     rw[←f ab];congr 1;ring
   have h1:a5 t*Q t<=1*(e⁻¹*t^e):=
     mul_le_mul (aK t).le ff (î b1.le) zero_le_one
   calc a5 t*Q t*t^(-σ-1)
       <=(1*(e⁻¹*t^e))*t^(-σ-1):=
         À h1 (r ab.le _)
     _=e⁻¹*(t^e*t^(-σ-1)):=by ring
     _=e⁻¹*t^(e-σ-1):=by rw[f9]
 have f7:(∫t in Ioi (1:D),((a5 t:D):A)*
       (-(Q t:A)*(t:A)^(-(σ:A)-1))).re=
     -(∫t in Ioi (1:D),a5 t*Q t*t^(-σ-1)):=by
   have b4:k7 (fun t:D=>((a5 t:D):A)*
         (-(Q t:A)*(t:A)^(-(σ:A)-1)))
       (fun t:D=>(((-(a5 t*Q t*t^(-σ-1)):D):A))) (Ioi (1:D)):=by
     intro t ht
     have ab:0<t:=zero_lt_one.trans ht
     dsimp only
     have b3:-(σ:A)-1=(((-σ-1:D):A)):=by push_cast;ring
     rw[b3,←Ă ab.le]
     push_cast;ring
   rw[Ŀ measurableSet_Ioi b4]
   have b2:=Complex.ofRealCLM.integral_comp_comm f0
   simpa[jV,j9]using congrArg j b2
 have c0:(-deriv O (σ:A)).re<=1/(σ-1)^2+1/σ:=by
   have h1:(-deriv O (σ:A)).re=
       1/(σ-1)^2+
         (∫t in Ioi (1:D),a5 t*t^(-σ-1))-
         σ*(∫t in Ioi (1:D),a5 t*Q t*t^(-σ-1)):=by
     rw[f4]
     have hp:(1/((σ:A)-1)^2).re=1/(σ-1)^2:=by
       have hcast:((σ:A)-1)^2=((((σ-1)^2:D):A)):=by push_cast;ring
       rw[hcast,←iD,←ŷ,é]
     simp only[neg_sub,Ļ,Ž,f6,f7]
     have fk:(-1/((σ:A)-1)^2).re=-(1/(σ-1)^2):=by
       rw[neg_div,iG,hp]
     rw[fk]
     ring
   rw[h1]
   have fl:∫t in Ioi (1:D),a5 t*t^(-σ-1)<=1/σ:=by
     have aR:-σ-1< -1:=by linarith
     have b5:ò (fun t:D=>t^(-σ-1)) (Ioi (1:D)):=
       integrableOn_Ioi_rpow_of_lt aR zero_lt_one
     have f5:ò (fun t:D=>a5 t*t^(-σ-1)) (Ioi (1:D)):=by
       refine b5.mono' ((aG.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
       refine ĝ measurableSet_Ioi fun t ht=> ?_
       have ab:0<t:=zero_lt_one.trans ht
       change‖a5 t*t^(-σ-1)‖ <=t^(-σ-1)
       rw[Æ (mul_nonneg (aL ab.le) (r ab.le _))]
       exact mul_le_of_le_one_left (r ab.le _) (aK t).le
     have fh:∫t in Ioi (1:D),t^(-σ-1)=1/σ:=by
       rw[integral_Ioi_rpow_of_lt aR zero_lt_one,jH]
       have h2:-σ-1+1=-σ:=by ring
       rw[h2];field_simp[(by linarith:σ≠0)]
     rw[←fh]
     refine Ű f5 b5 measurableSet_Ioi fun t ht=> ?_
     have ab:0<t:=zero_lt_one.trans ht
     exact mul_le_of_le_one_left (r ab.le _) (aK t).le
   have fm:0<=∫t in Ioi (1:D),a5 t*Q t*t^(-σ-1):=by
     refine kM measurableSet_Ioi fun t ht=> ?_
     have b1:1<t:=ht
     have ab:0<t:=zero_lt_one.trans b1
     exact mul_nonneg (mul_nonneg (aL ab.le) (î b1.le))
       (r ab.le _)
   nlinarith
 obtain⟨fc,b7,_⟩:=ca hσ
 have fo:0<(O (σ:A)).re:=lt_of_lt_of_le (by positivity) b7
 have fb:O (σ:A)=(((O (σ:A)).re:D):A):=
   ŵ (by simp) (by simp[fc])
 unfold ag.aj
 rw[fb,kc]
 have f1:0<σ-1:=by linarith
 have b6:0<σ:=by linarith
 calc(-deriv O (σ:A)).re/(O (σ:A)).re
     <=(1/(σ-1)^2+1/σ)/(1/(σ-1)):=by
       refine div_le_div₀ (by positivity) c0 (by positivity) b7
   _=1/(σ-1)+(σ-1)/σ:=by
       field_simp[f1.ne',b6.ne']
   _<=1/(σ-1)+1:=by
       have fp:(σ-1)/σ<=1:=(div_le_one b6).mpr (by linarith)
       linarith
theorem cY {σ:D} (hσ:1<σ) (t:D):
   ‖ag.aj ((σ:A)+I*(t:A))‖ <=
     (ag.aj (σ:A)).re/\
   (ag.aj (σ:A)).re<=1/(σ-1)+1:=by
 have hs:1<((σ:A)+I*(t:A)).re:=by simp[hσ]
 have b1:1<(σ:A).re:=by simp[hσ]
 refine⟨?_,c9 hσ⟩
 rw[ag.bB hs,
   ag.bB b1]
 have ab:=Þ b1
 have aR:=Þ hs
 unfold LSeries
 rw[←Ľ,Complex.reCLM.map_tsum ab]
 refine(norm_tsum_le_tsum_norm aR.norm).trans ?_
 refine aR.norm.tsum_le_tsum (fun n=> ?_) (Complex.reCLM.summable ab)
 rcases eq_or_ne n 0 with rfl | hn
 · simp[p]
 · have b3:(0:D)<(n:D):=Nat.cast_pos.mpr (ö hn)
   simp only[p,hn,↓reduceIte,Ľ,norm_div,È,
     Æ Ä,
     x (ö hn),
     Ō,é,Ĕ,j5,zero_mul,
     j6,be,mul_zero,sub_zero,add_zero]
   have b2:((n:A)^(σ:A))=(((n:D)^σ:D):A):=by
     rw[←Ĭ,Ă b3.le]
   rw[b2,←ŷ,é]
lemma dF:87+40*Q (48000:D)<1000:=by
 have hpow:(48000:D)<=(2:D)^(16:ℕ):=by norm_num
 have aR:Q (48000:D)<=16*Q 2:=by
   have h1:=d (by norm_num:(0:D)<48000) hpow
   rw[ë]at h1
   simpa using h1
 have ab:Q 2<1:=by linarith[iE]
 linarith
set_option maxHeartbeats 2000000 in
theorem dd {s:A} (fE:4<=|s.im|)
   (fX:1-1/(14000*Q (|s.im| +2))<= s.re):
   O s≠0:=by
 intro hz
 have fU:s.re<1:=by
   by_contra f9
   push Not at f9
   exact a f9 hz
 set γ:D:=s.im
 set β:D:=s.re
 set L:D:=Q (|γ| +2)
 have f8:1<L:=by
   have h6:E 1< |γ| +2:=by linarith[iB]
   exact(Ź 1).symm.trans_lt (ly (Ô 1) h6)
 have b3:0<L:=zero_lt_one.trans f8
 set δ:D:=1/(2000*L)
 have aR:0<δ:=by positivity
 have fM:δ<=1/8:=by
   dsimp only[δ]
   rw[div_le_div_iff₀ (by positivity) (by norm_num)]
   linarith
 have fL:7/8<β:=by
   have h1:1/(14000*L)<1/8:=by
     rw[div_lt_div_iff₀ (by positivity) (by norm_num)]
     linarith
   linarith
 set σ:D:=1+δ
 have b4:1<σ:=by linarith
 have fN:σ<=5/4:=by linarith
 set s₁:A:=(σ:A)+I*(γ:A)
 have b6:s₁.re=σ:=by simp[s₁]
 have f4:s₁.im=γ:=by simp[s₁]
 have ft:ă A O (S s₁ (1/2)):=by
   refine(Ń (fun z hz=>
     (differentiableAt_riemannZeta hz).differentiableWithinAt)
     (isOpen_compl_singleton (x:=(1:A)))).mono ?_
   intro z hz
   rw[Ø,dist_eq_norm]at hz
   intro h1
   rw[h1]at hz
   have ab:=á (1-s₁)
   rw[Ő,ŝ,f4]at ab
   have fS:4<=|0-γ| :=by simpa[abs_neg]using fE
   linarith
 have f5:O s₁≠0:=a (by rw[b6];linarith)
 set M₁:D:=12*(|γ| +2)/δ
 have fh:1<=M₁:=by
   dsimp only[M₁]
   rw[le_div_iff₀ aR]
   linarith[abs_nonneg γ]
 have fu:∀z∈S s₁ (1/2),‖O z‖ <=M₁*‖O s₁‖ :=by
   intro z hz
   rw[Ø,dist_eq_norm]at hz
   have b5:=(abs_le.mp ((k (z-s₁)).trans hz))
   have ab:=(abs_le.mp ((á (z-s₁)).trans hz))
   rw[Ļ,b6]at b5
   rw[Ő,f4]at ab
   have c0:1/2<=z.re:=by linarith
   have bR:z.re<=2:=by linarith
   have bd:1<=|z.im| :=by
     have:|γ| -1/2<=|z.im| :=by
       have f0:|γ| <=|z.im| +|z.im-γ| :=by
         have:=abs_sub_le γ z.im 0
         linarith[abs_sub_comm γ z.im,show|γ-0| =|γ| by simp,show|z.im-0| =|z.im| by simp]
       linarith[(abs_le.mpr ab)]
     linarith
   have fx:|z.im| <=|γ| +1/2:=by
     have f0:|z.im| <=|γ| +|z.im-γ| :=by
       simpa[add_sub_cancel]using abs_add_le γ (z.im-γ)
     linarith[(abs_le.mpr ab)]
   have eR:‖O z‖ <=6*(|γ| +2):=by
     have h:=c5 c0 bR bd
     linarith
   have fj:‖1/O s₁‖ <=2/δ:=by
     have h:=bo b4 γ
     have b1:σ-1=δ:=by dsimp only[σ];ring
     rw[b1]at h
     have hle:σ/δ<=2/δ:=Á (by linarith) aR.le
     exact(h.2.1.trans h.2.2).trans hle
   have h1:‖O z‖ /‖O s₁‖ <=M₁:=by
     rw[←norm_div,show O z/O s₁=O z*(1/O s₁) by ring,
       norm_mul]
     calc‖O z‖ *‖1/O s₁‖
         <=(6*(|γ| +2))*(2/δ):=
           mul_le_mul eR fj (norm_nonneg _) (by positivity)
       _=M₁:=by dsimp only[M₁];ring
   exact(div_le_iff₀ (norm_pos_iff.mpr f5)).mp h1
 have fe:∀ρ∈S s₁ (1/4),O ρ=0->ρ.re<= s₁.re:=by
   intro ρ _ f1
   by_contra b2;push Not at b2
   exact a (by rw[b6]at b2;linarith) f1
 have fA:s∈S s₁ (1/4):=by
   rw[Ø,dist_eq_norm]
   have fB:s-s₁=(((β-σ:D):A)):=ŵ (by simp[s₁,β]) (by simp[s₁,γ])
   rw[fB,È,å,abs_of_neg (by linarith)]
   linarith
 have f3:=d7 (r:=1/4) (R:=1/2)
   (by norm_num) (by norm_num) fh ft f5 fu fe fA hz
 have f2:s₁-s=(((σ-β:D):A)):=ŵ (by simp[s₁,β]) (by simp[s₁,γ])
 have fy:(1/(s₁-s)).re=1/(σ-β):=by
   rw[f2,←iD,←ŷ,é]
 have fK:(s₁-s).re/(1/2:D)^2<=1:=by
   rw[f2,é,show(1/2:D)^2=1/4 by norm_num]
   have hle:σ-β<=1/4:=by dsimp only[σ];linarith
   linarith
 have fI:(ag.aj s₁).re<=
     8*Q M₁+1-1/(σ-β):=by
   unfold ag.aj
   rw[fy]at f3
   have h8:(2:D)/(1/4)=8:=by norm_num
   rw[h8]at f3
   linarith
 set s₂:A:=(σ:A)+I*((2*γ:D):A)
 have b7:s₂.re=σ:=by simp[s₂]
 have f6:s₂.im=2*γ:=by simp[s₂]
 have fv:ă A O (S s₂ (1/2)):=by
   refine(Ń (fun z hz=>
     (differentiableAt_riemannZeta hz).differentiableWithinAt)
     (isOpen_compl_singleton (x:=(1:A)))).mono ?_
   intro z hz
   rw[Ø,dist_eq_norm]at hz
   intro h1
   rw[h1]at hz
   have ab:=á (1-s₂)
   rw[Ő,ŝ,f6]at ab
   have fT:8<=|0-2*γ| :=by
     rw[zero_sub,abs_neg,abs_mul,abs_of_pos two_pos];linarith
   linarith
 have f7:O s₂≠0:=a (by rw[b7];linarith)
 set M₂:D:=24*(|γ| +2)/δ
 have fi:1<=M₂:=by
   dsimp only[M₂]
   rw[le_div_iff₀ aR]
   linarith[abs_nonneg γ]
 have fw:∀z∈S s₂ (1/2),‖O z‖ <=M₂*‖O s₂‖ :=by
   intro z hz
   rw[Ø,dist_eq_norm]at hz
   have b5:=(abs_le.mp ((k (z-s₂)).trans hz))
   have ab:=(abs_le.mp ((á (z-s₂)).trans hz))
   rw[Ļ,b7]at b5
   rw[Ő,f6]at ab
   have c0:1/2<=z.re:=by linarith
   have bR:z.re<=2:=by linarith
   have fR:|2*γ| =2*|γ| :=by rw[abs_mul,abs_of_pos two_pos]
   have bd:1<=|z.im| :=by
     have f0:|2*γ| <=|z.im| +|z.im-2*γ| :=by
       have:=abs_sub_le (2*γ) z.im 0
       linarith[abs_sub_comm (2*γ) z.im,show|2*γ-0| =|2*γ| by simp,
         show|z.im-0| =|z.im| by simp]
     linarith[(abs_le.mpr ab)]
   have fx:|z.im| <=2*|γ| +1/2:=by
     have f0:|z.im| <=|2*γ| +|z.im-2*γ| :=by
       simpa[add_sub_cancel]using abs_add_le (2*γ) (z.im-2*γ)
     linarith[(abs_le.mpr ab)]
   have eR:‖O z‖ <=12*(|γ| +2):=by
     have h:=c5 c0 bR bd
     linarith
   have fk:‖1/O s₂‖ <=2/δ:=by
     have h:=bo b4 (2*γ)
     have b1:σ-1=δ:=by dsimp only[σ];ring
     rw[b1]at h
     have hle:σ/δ<=2/δ:=Á (by linarith) aR.le
     exact(h.2.1.trans h.2.2).trans hle
   have h1:‖O z‖ /‖O s₂‖ <=M₂:=by
     rw[←norm_div,show O z/O s₂=O z*(1/O s₂) by ring,
       norm_mul]
     calc‖O z‖ *‖1/O s₂‖
         <=(12*(|γ| +2))*(2/δ):=
           mul_le_mul eR fk (norm_nonneg _) (by positivity)
       _=M₂:=by dsimp only[M₂];ring
   exact(div_le_iff₀ (norm_pos_iff.mpr f7)).mp h1
 have ff:∀ρ∈S s₂ (1/4),O ρ=0->ρ.re<= s₂.re:=by
   intro ρ _ f1
   by_contra b2;push Not at b2
   exact a (by rw[b7]at b2;linarith) f1
 have fJ:(ag.aj s₂).re<=8*Q M₂:=by
   have h:=dH (r:=1/4) (R:=1/2)
     (by norm_num) (by norm_num) fi fv f7 fw ff
   unfold ag.aj
   have h8:(2:D)/(1/4)=8:=by norm_num
   rw[h8]at h
   exact h
 have fH:(ag.aj (σ:A)).re<=1/δ+1:=by
   have h:=c9 b4
   have b1:σ-1=δ:=by dsimp only[σ];ring
   rwa[b1]at h
 have fD:=ag.df b4 γ
 have fC:(σ:A)+2*I*(γ:A)=s₂:=by dsimp only[s₂];push_cast;ring
 rw[fC]at fD
 have fa:M₁<=M₂:=by
   dsimp only[M₁,M₂]
   exact Á (by linarith[abs_nonneg γ]) aR.le
 have fp:Q M₁<=Q M₂:=d (by linarith) fa
 have fq:Q M₂<=Q (48000:D)+2*L:=by
   have fP:L<=|γ| +2:=(Õ (by linarith[abs_nonneg γ])).trans (by linarith)
   have fo:M₂<=48000*(|γ| +2)^2:=by
     have fm:M₂=48000*(|γ| +2)*L:=by
       dsimp only[M₂,δ];field_simp[b3.ne'];ring
     rw[fm]
     nlinarith[abs_nonneg γ]
   calc Q M₂<=Q (48000*(|γ| +2)^2):=d (by linarith) fo
     _=Q (48000:D)+Q ((|γ| +2)^2):=
         jo (by norm_num) (by positivity)
     _=Q (48000:D)+2*L:=by rw[ë];push_cast;rfl
 have fF:7+32*Q M₁+8*Q M₂<1/(2*δ):=by
   have fO:1000*L=1/(2*δ):=by
     dsimp only[δ];field_simp[b3.ne'];ring
   have fQ:7+32*Q M₁+8*Q M₂<=(87+40*Q (48000:D))*L:=by
     nlinarith[fp,fq,f8,î (by norm_num:(1:D)<=48000)]
   have h2:(87+40*Q (48000:D))*L<1000*L:=
     mul_lt_mul_of_pos_right dF b3
   linarith
 have fb:4/(σ-β)<7/(2*δ):=by
   have h1:4/(σ-β)<3/δ+1/(2*δ):=by
     have h4:4*(1/(σ-β))=4/(σ-β):=by ring
     have h3:3*(1/δ)=3/δ:=by ring
     linarith
   have h2:3/δ+1/(2*δ)=7/(2*δ):=by field_simp[aR.ne'];ring
   linarith
 have fl:0<σ-β:=by linarith
 have fc:8*δ<7*(σ-β):=by
   have h:=(div_lt_div_iff₀ fl (by positivity:(0:D)<2*δ)).mp fb
   linarith
 have fG:β<1-δ/7:=by dsimp only[σ]at fc;linarith
 have fW:δ/7=1/(14000*L):=by
   dsimp only[δ];field_simp[b3.ne'];ring
 linarith
theorem d5:
   ∃b5:D,0<b5/\
     ∀s:A,|s.im| <=4->1-b5<= s.re->s≠1-> O s≠0:=by
 set K:Set A:={z:A | 1/2<=z.re/\z.re<=1/\|z.im| <=4}
 have b7:IsCompact K:=by
   have bR:K=Complex.equivRealProdCLM.symm '' (ğ (1/2:D) 1×ˢ ğ (-4:D) 4):=by
     ext z
     simp only[K,kV,lL,lQ,lY,abs_le]
     constructor
     · rintro⟨h1,h2,h3,h4⟩
       exact⟨(z.re,z.im),⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,by
         apply ŵ<;>simp⟩
     · rintro⟨⟨x,y⟩,⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,rfl⟩
       exact⟨by simpa using h1,by simpa using h2,by simpa using h3,by simpa using h4⟩
   rw[bR]
   exact(isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
 have aR:(K∩riemannZetaZeros).Finite:=b7.inter_riemannZetaZeros_finite
 set F:l A:=aR.toFinset
 have b6:∀z∈F,0<1-z.re:=by
   intro z hz
   have bd:z∈K∩riemannZetaZeros:=aR.mem_toFinset.mp hz
   have eR:O z=0:=mem_riemannZetaZeros.mp bd.2
   have f2:z.re<1:=by
     by_contra ab;push Not at ab
     exact a ab eR
   linarith
 by_cases hF:F.Nonempty
 · set m:D:=F.inf' hF (fun z=>1-z.re)
   have f0:0< m:=(Finset.lt_inf'_iff hF).mpr b6
   refine⟨min (1/4) (m/2),by positivity,fun s b2 c0 _ hz=> ?_⟩
   have b1:s.re<1:=by
     by_contra ab;push Not at ab
     exact a ab hz
   have b4:s∈K:=⟨by linarith[min_le_left (1/4:D) (m/2)],b1.le,b2⟩
   have b3:s∈F:=aR.mem_toFinset.mpr ⟨b4,mem_riemannZetaZeros.mpr hz⟩
   have f1:m<=1-s.re:=Finset.inf'_le (fun z=>1-z.re) b3
   linarith[min_le_right (1/4:D) (m/2)]
 · refine⟨1/4,by norm_num,fun s b2 c0 _ hz=> ?_⟩
   have b1:s.re<1:=by
     by_contra ab;push Not at ab
     exact a ab hz
   have b4:s∈K:=⟨by linarith,b1.le,b2⟩
   have b3:s∈F:=aR.mem_toFinset.mpr ⟨b4,mem_riemannZetaZeros.mpr hz⟩
   exact hF ⟨s,b3⟩
theorem b0:
   ∃c:D,0<c/\
     ∀s:A,1-c/Q (|s.im| +2)<= s.re->s≠1-> O s≠0:=by
 obtain⟨ab,b4,b6⟩:=d5
 set c:D:=min (1/14000) (ab*Q 2)
 have b5:0<Q 2:=v (by norm_num)
 have b3:0<c:=by positivity
 refine⟨c,b3,fun s c0 bR=> ?_⟩
 have b2:Q 2<=Q (|s.im| +2):=
   d (by norm_num) (by linarith[abs_nonneg s.im])
 have b1:0<Q (|s.im| +2):=lt_of_lt_of_le b5 b2
 by_cases aR:4<=|s.im|
 · refine dd aR ?_
   have b7:c<=1/14000:=min_le_left _ _
   have hdiv:c/Q (|s.im| +2)<=1/(14000*Q (|s.im| +2)):=by
     have h1:=Á b7 b1.le
     linarith[show(1/14000:D)/Q (|s.im| +2)=
         1/(14000*Q (|s.im| +2)) by ring]
   linarith
 · push Not at aR
   refine b6 s aR.le ?_ bR
   have bd:c<=ab*Q 2:=min_le_right _ _
   have hdiv:c/Q (|s.im| +2)<=ab:=by
     rw[div_le_iff₀ b1]
     exact bd.trans (i b2 b4.le)
   linarith
end a8.a9.ao
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace a8.a9.aW
def an (z:A):A:=
 1+(z-1)*
   (1-z*∫t in Ioi (1:D),
     ((ao.a5 t:D):A)*(t:A)^(-z-1))
def aJ (z:A):A:=
 -deriv an z/an z
theorem cG:an 1=1:=by
 simp[an]
theorem aO {z:A} (hz:0<z.re) (ab:z≠1):
   an z=(z-1)*O z:=by
 unfold an
 rw[←ao.b8 hz ab]
 have aR:z-1≠0:=sub_ne_zero.mpr ab
 field_simp[aR]
 ring
theorem c7:Î A an {z:A | 0<z.re}:=by
 have aR:Measurable (fun t:D=>-((ao.a5 t:D):A)):=
   (Complex.measurable_ofReal.comp ao.aG).neg
 have b2:∀t:D,1<=t->
     ‖-((ao.a5 t:D):A)‖ <=1*t^(0:D):=by
   intro t ht
   rw[norm_neg,ib,mul_one]
   exact ao.aV (zero_le_one.trans ht)
 have ab:=ar.bS aR zero_le_one b2
 have b4:(fun z:A=>1+z*∫t in Ioi (1:D),
       (-((ao.a5 t:D):A))*(t:A)^(-z-1))=
     fun z:A=>1-z*∫t in Ioi (1:D),
       ((ao.a5 t:D):A)*(t:A)^(-z-1):=by
   funext z
   have b3:(fun t:D=>(-((ao.a5 t:D):A))*(t:A)^(-z-1))=
       fun t:D=>-(((ao.a5 t:D):A)*(t:A)^(-z-1)):=by
     funext t;ring
   rw[b3,j9];ring
 rw[b4]at ab
 have b1:Î A
     (fun z:A=>1-z*∫t in Ioi (1:D),
       ((ao.a5 t:D):A)*(t:A)^(-z-1)) {z:A | 0<z.re}:=
   ab.differentiableOn
 unfold an
 exact(differentiableOn_const 1).add ((differentiableOn_id.sub (differentiableOn_const 1)).mul b1)
theorem bs {z:A} (hz:0<z.re) (ab:z≠1)
   (b5:O z≠0):
   aJ z=(-deriv O z/O z)-1/(z-1):=by
 have b2:IsOpen ({w:A | 0<w.re}\{(1:A)}):=
   (isOpen_lt continuous_const ĥ).sdiff isClosed_singleton
 have b4:an=ᶠ[𝓝 z] fun w:A=>(w-1)*O w:=by
   filter_upwards[b2.mem_nhds ⟨hz,ab⟩]with w hw
   exact aO hw.1 hw.2
 have b3:HasDerivAt (fun w:A=>(w-1)*O w)
     (1*O z+(z-1)*deriv O z) z:=
   ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta ab).hasDerivAt
 have aR:deriv an z=O z+(z-1)*deriv O z:=by
   rw[b4.deriv_eq,b3.deriv,one_mul]
 unfold aJ
 rw[aR,aO hz ab]
 have b1:z-1≠0:=sub_ne_zero.mpr ab
 field_simp[b1,b5]
 ring
theorem bW:
   IsOpen {z:A | 0<z.re/\an z≠0}:=by
 have hU:IsOpen {z:A | 0<z.re}:=isOpen_lt continuous_const ĥ
 have ab:ContinuousOn an {z:A | 0<z.re}:=c7.continuousOn
 have aR:{z:A | 0<z.re/\an z≠0}=
     {z:A | 0<z.re}∩an ⁻¹' ({(0:A)}ᶜ):=by
   ext z;simp
 rw[aR]
 exact ab.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
theorem bq:
   Î A aJ {z:A | 0<z.re/\an z≠0}:=by
 have hU:=bW
 have aR:{z:A | 0<z.re/\an z≠0}⊆{z:A | 0<z.re}:=fun _ hz=>hz.1
 have ab:Î A an {z:A | 0<z.re/\an z≠0}:=
   c7.mono aR
 unfold aJ
 exact(ab.deriv hU).neg.div ab fun _ hz=>hz.2
set_option maxHeartbeats 2000000 in
theorem d8:
   ∃c₁:D,0<c₁/\∃b1:D,0<b1/\
     ∀s:A,1-c₁/Q (|s.im| +2)<= s.re->s.re<=2->1<=|s.im| ->
       ‖-deriv O s/O s‖ <=b1*(Q (|s.im| +2))^2:=by
 obtain⟨b3,fo,fM⟩:=ao.b0
 set c:D:=min b3 (1/4)with gl
 have b7:0<c:=lt_min fo (by norm_num)
 have fk:c<=b3:=min_le_left _ _
 have fX:c<=1/4:=min_le_right _ _
 set c₁:D:=c/16 with fY
 have bR:0<c₁:=by positivity
 set b5:D:=1/c₁+1
 set b6:D:=(16/c)*(Q (112/c)+2)
 have f6:(1:D)<112/c:=by
   rw[one_lt_div b7];linarith
 have ff:0<b6:=by
   have g3:0<Q (112/c):=v f6
   positivity
 set b1:D:=max b5 b6
 have fm:0<b1:=lt_of_lt_of_le ff (le_max_right _ _)
 refine⟨c₁,bR,b1,fm,fun s gn gm gs=> ?_⟩
 set t:D:=s.im
 set L:D:=Q (|t| +2)with gj
 have gg:(3:D)<=|t| +2:=by linarith
 have fF:0< |t| +2:=by linarith
 have fH:1<L:=by
   have h3:E 1< |t| +2:=by linarith[iB]
   exact(Ź 1).symm.trans_lt (ly (Ô 1) h3)
 have b2:0<L:=zero_lt_one.trans fH
 by_cases fL:1+c₁/L<= s.re
 ·
   have fu:1<s.re:=by
     have:0<c₁/L:=div_pos bR b2
     linarith
   have fP:s=(s.re:A)+I*(t:A):=by
     apply ŵ<;>simp[t]
   have fb:=ao.cY fu t
   have fy:‖-deriv O s/O s‖ <=1/(s.re-1)+1:=by
     have h1:=fb.1.trans fb.2
     unfold ag.aj at h1
     rwa[←fP]at h1
   have fC:1/(s.re-1)<=L/c₁:=by
     rw[div_le_div_iff₀ (by linarith) bR,one_mul]
     have h1:c₁/L<= s.re-1:=by linarith
     have h2:=À h1 b2.le
     rw[div_mul_cancel₀ _ b2.ne']at h2
     linarith
   have fw:L<=L^2:=by nlinarith
   have g0:1<=L^2:=by nlinarith
   have fh:b5<=b1:=le_max_left _ _
   calc‖-deriv O s/O s‖
       <=1/(s.re-1)+1:=fy
     _<=(1/c₁)*L+1:=by linarith[show L/c₁=(1/c₁)*L by ring]
     _<=(1/c₁)*L^2+1*L^2:=by
         have h1:(1/c₁)*L<=(1/c₁)*L^2:=
           i fw (by positivity)
         linarith
     _=b5*L^2:=by dsimp only[b5];ring
     _<=b1*L^2:=À fh (sq_nonneg L)
 ·
   push Not at fL
   set η:D:=c/(8*L)with gh
   have fG:0<η:=by positivity
   have gp:η<=1/32:=by
     dsimp only[η]
     rw[div_le_div_iff₀ (by positivity) (by norm_num)]
     nlinarith
   set ab:D:=5*η
   set R:D:=4*η
   set r:D:=2*η
   have f4:0<ab:=by positivity
   have fI:0<R:=by positivity
   have fc:r<R:=by dsimp only[r,R];linarith
   set s₀:A:=((1+η:D):A)+I*(t:A)with fZ
   have f7:s₀.re=1+η:=by simp[s₀]
   have eR:s₀.im=t:=by simp[s₀]
   have bd:∀z∈m s₀ ab,z≠1:=by
     intro z hz h1
     subst h1
     rw[ú,dist_eq_norm]at hz
     have aR:=(á ((1:A)-s₀)).trans_lt hz
     rw[Ő,ŝ,eR,zero_sub,abs_neg]at aR
     have gq:ab<1:=by dsimp only[ab];linarith
     linarith
   have c0:∀z∈m s₀ ab,O z≠0:=by
     intro z hz
     have f3:z≠1:=bd z hz
     rw[ú,dist_eq_norm]at hz
     have b4:=abs_le.mp ((k (z-s₀)).trans hz.le)
     have aR:=abs_le.mp ((á (z-s₀)).trans hz.le)
     rw[Ļ,f7]at b4
     rw[Ő,eR]at aR
     have g5:|z.im| <=|t| +1/2:=by
       have fa:|z.im| <=|t| +|z.im-t| :=by
         simpa[add_sub_cancel]using abs_add_le t (z.im-t)
       have fW:ab<=1/2:=by dsimp only[ab];linarith
       linarith[abs_le.mpr aR]
     have fD:Q (|z.im| +2)<=2*L:=by
       have fU:|z.im| +2<=(|t| +2)^2:=by nlinarith
       have h1:=d (by linarith[abs_nonneg z.im]) fU
       rw[ë]at h1
       simpa[L]using h1
     have f5:0<Q (|z.im| +2):=
       v (by linarith[abs_nonneg z.im])
     have ga:c/(2*L)<=b3/Q (|z.im| +2):=by
       calc c/(2*L)<=c/Q (|z.im| +2):=
             div_le_div_of_nonneg_left b7.le f5 fD
         _<=b3/Q (|z.im| +2):=
             Á fk f5.le
     have gr:4*η=c/(2*L):=by dsimp only[η];ring
     have fB:1-b3/Q (|z.im| +2)<=z.re:=by
       dsimp only[ab]at b4
       linarith
     exact fM z fB f3
   have fj:Î A O (m s₀ ab):=fun z hz=>
     (differentiableAt_riemannZeta (bd z hz)).differentiableWithinAt
   obtain⟨Log,fN,f9,fx⟩:=
     ao.c1 f4 fj c0
   have f0:S s₀ R⊆m s₀ ab:=
     Metric.closedBall_subset_ball (by dsimp only[R,ab];linarith)
   have fe:Î A Log (S s₀ R):=fun z hz=>
     (f9 z (f0 hz)).differentiableAt.differentiableWithinAt
   set M:D:=(Q (112/c)+2)*L with gk
   have fi:∀z∈S s₀ R,(Log z).re<=M:=by
     intro z hz
     have f1:z∈m s₀ ab:=f0 hz
     have f3:z≠1:=bd z f1
     have fT:O z≠0:=c0 z f1
     have fA:O s₀≠0:=c0 s₀ (Ŭ f4)
     rw[Ø,dist_eq_norm]at hz
     have b4:=abs_le.mp ((k (z-s₀)).trans hz)
     have aR:=abs_le.mp ((á (z-s₀)).trans hz)
     rw[Ļ,f7]at b4
     rw[Ő,eR]at aR
     have g9:R<=1/8:=by dsimp only[R];linarith
     have g8:1/2<=z.re:=by linarith
     have g7:z.re<=2:=by linarith
     have g6:1/2<=|z.im| :=by
       have fa:|t| <=|z.im| +|z.im-t| :=by
         have:=abs_sub_le t z.im 0
         linarith[abs_sub_comm t z.im,show|t-0| =|t| by simp,show|z.im-0| =|z.im| by simp]
       linarith[abs_le.mpr aR]
     have g4:|z.im| <=|t| +1/8:=by
       have fa:|z.im| <=|t| +|z.im-t| :=by
         simpa[add_sub_cancel]using abs_add_le t (z.im-t)
       linarith[abs_le.mpr aR]
     have fQ:‖O z‖ <=7*(|t| +2):=by
       have h1:=ao.bY (by linarith:0<z.re) f3
       have gf:1/2<=‖z-1‖ :=by
         have:=á (z-1)
         simp only[Ő,ŝ,sub_zero]at this
         linarith
       have fC:1/‖z-1‖ <=2:=by
         rw[div_le_iff₀ (by linarith:0<‖z-1‖)];linarith
       have gd:‖z‖ <=2*(|t| +2):=by
         have:=iK z
         rw[abs_of_pos (by linarith:0<z.re)]at this
         linarith
       have gb:‖z‖ /z.re<=4*(|t| +2):=by
         rw[div_le_iff₀ (by linarith:0<z.re)]
         nlinarith
       linarith
     have fp:‖1/O s₀‖ <=16*L/c:=by
       have h:=ao.bo (by linarith:1<1+η) t
       have h1:=h.2.1.trans h.2.2
       have fS:(1+η)-1=η:=by ring
       rw[fS]at h1
       have fv:((1+η:D):A)+I*(t:A)=s₀:=rfl
       rw[fv]at h1
       have h2:(1+η)/η<=2/η:=Á (by linarith) fG.le
       have h3:2/η=16*L/c:=by dsimp only[η];field_simp[b7.ne',b2.ne'];ring
       linarith
     have ft:‖O z/O s₀‖ <=(112/c)*(|t| +2)^2:=by
       have g1:L<=|t| +2:=
         (Õ fF).trans (by linarith)
       rw[show O z/O s₀=O z*(1/O s₀) by ring,
         norm_mul]
       calc‖O z‖ *‖1/O s₀‖
           <=(7*(|t| +2))*(16*L/c):=
             mul_le_mul fQ fp (norm_nonneg _) (by positivity)
         _=(112/c)*((|t| +2)*L):=by ring
         _<=(112/c)*((|t| +2)*(|t| +2)):=by
             gcongr
         _=(112/c)*(|t| +2)^2:=by ring
     have fK:(Log z).re=Q ‖O z/O s₀‖ :=by
       have fR:E (Log z).re=‖O z/O s₀‖ :=by
         rw[←ð,fx z f1]
       rw[←fR,Ź]
     have fl:0<‖O z/O s₀‖ :=
       norm_pos_iff.mpr (div_ne_zero fT fA)
     rw[fK]
     calc Q ‖O z/O s₀‖
         <=Q ((112/c)*(|t| +2)^2):=d fl ft
       _=Q (112/c)+Q ((|t| +2)^2):=
           jo (by positivity) (by positivity)
       _=Q (112/c)+2*L:=by rw[ë];push_cast;rfl
       _<=(Q (112/c)+2)*L:=by
           nlinarith[v f6]
   have f8:‖s-s₀‖ <=r:=by
     have fO:s-s₀=(((s.re-(1+η):D):A)):=
       ŵ (by simp[s₀]) (by simp[s₀,t])
     rw[fO,È,å,abs_le]
     have g2:c₁/L=η/2:=by dsimp only[c₁,η];ring
     dsimp only[r]
     constructor<;>linarith
   have f2:=ao.dr fI fc fe fi f8
   have fE:s∈m s₀ ab:=
     f0 (Metric.mem_closedBall.mpr (by rw[dist_eq_norm];exact f8.trans fc.le))
   rw[(f9 s fE).deriv,fN,jj,sub_zero]at f2
   have fJ:2*R/(R-r)^2=16*L/c:=by
     dsimp only[R,r,η]
     field_simp[b7.ne',b2.ne']
     ring
   rw[fJ]at f2
   have fq:‖-deriv O s/O s‖ =‖deriv O s/O s‖ :=by
     rw[neg_div,norm_neg]
   rw[fq]
   calc‖deriv O s/O s‖
       <=(16*L/c)*M:=f2
     _=b6*L^2:=by dsimp only[b6,M];ring
     _<=b1*L^2:=À (le_max_right _ _) (sq_nonneg L)
theorem cP:
   ∃c₂:D,0<c₂/\∃ab:D,0<ab/\
     (∀s:A,1-c₂<= s.re->s.re<=2->|s.im| <=1->
       an s≠0/\‖aJ s‖ <=ab)/\
     (∀s:A,1-c₂<= s.re->s.re<=2->|s.im| <=1->s≠1->
       ‖(-deriv O s/O s)-1/(s-1)‖ <=ab):=by
 obtain⟨aR,b7,f8⟩:=ao.b0
 have f3:0<Q 3:=v (by norm_num)
 set c₂:D:=min (1/4) (aR/(2*Q 3))with fc
 have f2:0<c₂:=lt_min (by norm_num) (by positivity)
 have fb:c₂<=1/4:=min_le_left _ _
 have f0:c₂<=aR/(2*Q 3):=min_le_right _ _
 set K:Set A:={z:A | 1-c₂<=z.re/\z.re<=2/\|z.im| <=1}
 have f5:IsCompact K:=by
   have fa:K=Complex.equivRealProdCLM.symm '' (ğ (1-c₂) 2×ˢ ğ (-1:D) 1):=by
     ext z
     simp only[K,kV,lL,lQ,lY,abs_le]
     constructor
     · rintro⟨h1,h2,h3,h4⟩
       exact⟨(z.re,z.im),⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,ŵ (by simp) (by simp)⟩
     · rintro⟨⟨x,y⟩,⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,rfl⟩
       exact⟨by simpa using h1,by simpa using h2,by simpa using h3,by simpa using h4⟩
   rw[fa]
   exact(isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
 have b2:K⊆{z:A | 0<z.re/\an z≠0}:=by
   intro z hz
   have bR:0<z.re:=by linarith[hz.1]
   refine⟨bR, ?_⟩
   by_cases b3:z=1
   · subst b3;rw[cG];exact one_ne_zero
   · rw[aO bR b3]
     refine mul_ne_zero (sub_ne_zero.mpr b3) ?_
     have f7:Q (|z.im| +2)<=Q 3:=
       d (by linarith[abs_nonneg z.im]) (by linarith[hz.2.2])
     have f4:0<Q (|z.im| +2):=
       v (by linarith[abs_nonneg z.im])
     have hdiv:c₂<=aR/Q (|z.im| +2):=by
       calc c₂<=aR/(2*Q 3):=f0
         _<=aR/Q 3:=div_le_div_of_nonneg_left b7.le f3 (by linarith)
         _<=aR/Q (|z.im| +2):=div_le_div_of_nonneg_left b7.le f4 f7
     exact f8 z (by linarith[hz.1]) b3
 have f6:ContinuousOn aJ K:=
   (bq.mono b2).continuousOn
 obtain⟨M,hM⟩:=f5.exists_bound_of_continuousOn f6
 set ab:D:=max M 1
 have f1:0<ab:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 refine⟨c₂,f2,ab,f1, ?_, ?_⟩
 · intro s b6 b4 b5
   have b1:s∈K:=⟨b6,b4,b5⟩
   exact⟨(b2 b1).2,(hM s b1).trans (le_max_left _ _)⟩
 · intro s b6 b4 b5 eR
   have b1:s∈K:=⟨b6,b4,b5⟩
   have bd:0<s.re:=(b2 b1).1
   have f9:O s≠0:=by
     have c0:=(b2 b1).2
     rw[aO bd eR]at c0
     exact(mul_ne_zero_iff.mp c0).2
   rw[←bs bd eR f9]
   exact(hM s b1).trans (le_max_left _ _)
def aa (x:D):D:=
 ∑n∈P (⌊x⌋₊+1),Λ n*max (x-(n:D)) 0
theorem eE (x:D):0<=aa x:=
 ũ fun _ _=>mul_nonneg Ä (le_max_right _ _)
theorem dM (x:D):
   (aa x:A)=aw.aM (1:Y A 1) x:=by
 unfold aa aw.aM
 rw[kG]
 refine Ã rfl fun n _=> ?_
 rw[cr.dx (q:=1) n]
 simp
lemma cV (s:A):
   ag.al (1:Y A 1) s=
     ag.aj s:=by
 unfold ag.al ag.aj
 have hL:ď (1:Y A 1)=O:=
   ic
 rw[hL]
set_option maxHeartbeats 2000000 in
theorem cW {σ c T:D} (hσ:σ<1) (hc:1<c) (hT:0<T):
   ((∫u in σ..c,((u:A)+((-T:D):A)*I-1)⁻¹)-
     (∫u in σ..c,((u:A)+(T:A)*I-1)⁻¹))+
     I•(∫t in(-T)..T,((c:A)+(t:A)*I-1)⁻¹)-
     I•(∫t in(-T)..T,((σ:A)+(t:A)*I-1)⁻¹)=
     2*L*I:=by
 set a:D:=c-1
 set b:D:=1-σ
 have ha:0<a:=by dsimp only[a];linarith
 have hb:0<b:=by dsimp only[b];linarith
 have f2:I•(∫t in(-T)..T,((c:A)+(t:A)*I-1)⁻¹)=
     2*I*(C (T/a):A):=by
   rw[smul_eq_mul,←Ç]
   set f0:D->A:=fun t=>
     ((Q (a^2+t^2)/2:D):A)+I*(C (t/a):A)
   have aR:∀t∈Z (-T) T,
       HasDerivAt f0 (I*((c:A)+(t:A)*I-1)⁻¹) t:=by
     intro t _
     have ab:0<a^2+t^2:=by positivity
     have h1:HasDerivAt (fun u:D=>Q (a^2+u^2)/2) (t/(a^2+t^2)) t:=by
       have b7:HasDerivAt (fun u:D=>a^2+u^2) (2*t) t:=by
         simpa using(hasDerivAt_const t (a^2)).fun_add (hasDerivAt_pow 2 t)
       refine((b7.log ab.ne').div_const 2).congr_deriv ?_
       ring
     have h2:HasDerivAt (fun u:D=>C (u/a)) (a/(a^2+t^2)) t:=by
       have b1:HasDerivAt (fun u:D=>u/a) (1/a) t:=by
         simpa using(hasDerivAt_id t).div_const a
       refine(b1.arctan).congr_deriv ?_
       field_simp[ha.ne',ab.ne']
     have h3:=h1.ofReal_comp.add (h2.ofReal_comp.const_mul I)
     refine h3.congr_deriv ?_
     have fa:(c:A)+(t:A)*I-1=(a:A)+(t:A)*I:=by
       dsimp only[a];push_cast;ring
     rw[fa]
     have b2:(a:A)+(t:A)*I≠0:=by
       intro h0;have:=congrArg j h0;simp at this;linarith
     have b6:(a:A)^2+(t:A)^2≠0:=by exact_mod_cast ab.ne'
     push_cast
     rw[←div_eq_mul_inv,eq_div_iff b2,←mul_div_assoc,←add_div,div_mul_eq_mul_div,
       div_eq_iff b6]
     linear_combination ((t:A)*(a:A))*kn
   have b5:ContinuousOn (fun t:D=>I*((c:A)+(t:A)*I-1)⁻¹) (Z (-T) T):=by
     refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0=> ?_)
     have:=congrArg j h0;simp at this;linarith
   rw[Å aR b5.intervalIntegrable]
   dsimp only[f0]
   have b4:(-T)^2=T^2:=by ring
   have b3:-T/a=-(T/a):=neg_div a T
   rw[b4,b3,ţ]
   push_cast;ring
 have f3:I•(∫t in(-T)..T,((σ:A)+(t:A)*I-1)⁻¹)=
     -(2*I*(C (T/b):A)):=by
   rw[smul_eq_mul,←Ç]
   set eR:D->A:=fun t=>
     ((Q (b^2+t^2)/2:D):A)-I*(C (t/b):A)
   have aR:∀t∈Z (-T) T,
       HasDerivAt eR (I*((σ:A)+(t:A)*I-1)⁻¹) t:=by
     intro t _
     have ab:0<b^2+t^2:=by positivity
     have h1:HasDerivAt (fun u:D=>Q (b^2+u^2)/2) (t/(b^2+t^2)) t:=by
       have b7:HasDerivAt (fun u:D=>b^2+u^2) (2*t) t:=by
         simpa using(hasDerivAt_const t (b^2)).fun_add (hasDerivAt_pow 2 t)
       refine((b7.log ab.ne').div_const 2).congr_deriv ?_
       ring
     have h2:HasDerivAt (fun u:D=>C (u/b)) (b/(b^2+t^2)) t:=by
       have b1:HasDerivAt (fun u:D=>u/b) (1/b) t:=by
         simpa using(hasDerivAt_id t).div_const b
       refine(b1.arctan).congr_deriv ?_
       field_simp[hb.ne',ab.ne']
     have h3:=h1.ofReal_comp.sub (h2.ofReal_comp.const_mul I)
     refine h3.congr_deriv ?_
     have f8:(σ:A)+(t:A)*I-1=-(b:A)+(t:A)*I:=by
       dsimp only[b];push_cast;ring
     rw[f8]
     have b2:-(b:A)+(t:A)*I≠0:=by
       intro h0;have:=congrArg j h0;simp at this;linarith
     have b6:(b:A)^2+(t:A)^2≠0:=by exact_mod_cast ab.ne'
     push_cast
     rw[←div_eq_mul_inv,eq_div_iff b2,←mul_div_assoc,←sub_div,div_mul_eq_mul_div,
       div_eq_iff b6]
     linear_combination (-(t:A)*(b:A))*kn
   have b5:ContinuousOn (fun t:D=>I*((σ:A)+(t:A)*I-1)⁻¹) (Z (-T) T):=by
     refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0=> ?_)
     have:=congrArg j h0;simp at this;linarith
   rw[Å aR b5.intervalIntegrable]
   dsimp only[eR]
   have b4:(-T)^2=T^2:=by ring
   have b3:-T/b=-(T/b):=neg_div b T
   rw[b4,b3,ţ]
   push_cast;ring
 have f1:(∫u in σ..c,((u:A)+((-T:D):A)*I-1)⁻¹)-
     (∫u in σ..c,((u:A)+(T:A)*I-1)⁻¹)=
     2*I*((C (a/T):A)+(C (b/T):A)):=by
   have bd:ContinuousOn (fun u:D=>((u:A)+((-T:D):A)*I-1)⁻¹) (Z σ c):=
     ContinuousOn.inv₀ (by fun_prop) fun u _ h0=>by
       have:=congrArg n h0;simp at this;linarith
   have bR:ContinuousOn (fun u:D=>((u:A)+(T:A)*I-1)⁻¹) (Z σ c):=
     ContinuousOn.inv₀ (by fun_prop) fun u _ h0=>by
       have:=congrArg n h0;simp at this;linarith
   rw[←ę bd.intervalIntegrable bR.intervalIntegrable]
   set c0:D->A:=fun u=>2*I*(C ((u-1)/T):A)
   have aR:∀u∈Z σ c,
       HasDerivAt c0 (((u:A)+((-T:D):A)*I-1)⁻¹-((u:A)+(T:A)*I-1)⁻¹) u:=by
     intro u _
     have ab:0<(u-1)^2+T^2:=by positivity
     have h1:HasDerivAt (fun x:D=>C ((x-1)/T))
         (T/((u-1)^2+T^2)) u:=by
       have b1:HasDerivAt (fun x:D=>(x-1)/T) (1/T) u:=by
         simpa using((hasDerivAt_id u).sub_const 1).div_const T
       refine(b1.arctan).congr_deriv ?_
       field_simp[hT.ne',ab.ne']
       ring
     refine(h1.ofReal_comp.const_mul (2*I)).congr_deriv ?_
     have b2:(u:A)+((-T:D):A)*I-1≠0:=fun h0=>by
       have:=congrArg n h0;simp at this;linarith
     have f5:(u:A)+(T:A)*I-1≠0:=fun h0=>by
       have:=congrArg n h0;simp at this;linarith
     have f4:((u:A)+((-T:D):A)*I-1)*((u:A)+(T:A)*I-1)=
         ((u:A)-1)^2+(T:A)^2:=by
       push_cast
       linear_combination-((T:A)^2)*kn
     rw[inv_sub_inv b2 f5,f4]
     push_cast
     rw[←mul_div_assoc]
     congr 1
     ring
   rw[Å aR
     (bd.sub bR).intervalIntegrable]
   dsimp only[c0]
   have f7:(σ-1)/T=-(b/T):=by dsimp only[b];ring
   have f9:(c-1)/T=a/T:=rfl
   rw[f9,f7,ţ]
   push_cast;ring
 rw[f1,f2,f3]
 have fb:C (T/a)+C (a/T)=L/2:=by
   have h:=ź (div_pos hT ha)
   rw[inv_div]at h
   linarith
 have fc:C (T/b)+C (b/T)=L/2:=by
   have h:=ź (div_pos hT hb)
   rw[inv_div]at h
   linarith
 have f6:((C (T/a):A)+(C (a/T):A))+
     ((C (T/b):A)+(C (b/T):A))=(L:A):=by
   norm_cast
   linarith
 calc 2*I*((C (a/T):A)+(C (b/T):A))+
         2*I*(C (T/a):A)- -(2*I*(C (T/b):A))
     =2*I*(((C (T/a):A)+(C (a/T):A))+
         ((C (T/b):A)+(C (b/T):A))):=by ring
   _=2*I*(L:A):=by rw[f6]
   _=2*L*I:=by ring
set_option maxHeartbeats 2000000 in
theorem dt {x σ c T:D} (hx:0<x)
   (fy:0<σ) (fA:σ<1) (fC:1<c) (hT:0<T)
   (fF:∀z:A,σ<=z.re->z.re<=c->|z.im| <=T->z≠1-> O z≠0):
   let F:A->A:=fun s=>
     ag.aj s*(x:A)^(s+1)/(s*(s+1))
   aw.aC (1:Y A 1) x c T-
       ((x:A)^2/2)=
     ((2*L:D):A)⁻¹*(∫t in(-T)..T,F ((σ:A)+(t:A)*I))+
     ((2*L*I:A))⁻¹*(∫u in σ..c,F ((u:A)+(T:A)*I))-
     ((2*L*I:A))⁻¹*(∫u in σ..c,F ((u:A)+((-T:D):A)*I)):=by
 intro F
 have fE:(x:A)≠0:=by exact_mod_cast hx.ne'
 set W:A->A:=fun s=>(x:A)^(s+1)/(s*(s+1))
 have fq:W 1=(x:A)^2/2:=by
   dsimp only[W]
   rw[show(1:A)+1=((2:ℕ):A) by norm_num,lZ]
   ring
 have f3:Î A W {s:A | 0<s.re}:=by
   intro s hs
   have f4:0<s.re:=hs
   have hpow:DifferentiableAt A (fun z:A=>(x:A)^(z+1)) s:=by
     have fB:(fun z:A=>(x:A)^(z+1))=
         fun z:A=>cexp (kj (x:A)*(z+1)):=
       funext fun z=>Ö fE _
     rw[fB];fun_prop
   have fD:s≠0:=fun h=>by rw[h,jj]at f4;exact lt_irrefl 0 f4
   have aR:s+1≠0:=fun h=>by
     have:=congrArg j h;simp at this;linarith
   exact(hpow.div (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1)))
     (mul_ne_zero fD aR)).differentiableWithinAt
 set ab:A->A:=fun s=>aJ s*W s+dslope W 1 s
 set U:Set A:={s:A | 0<s.re/\an s≠0}
 have b1:Z σ c×ℂ Z (-T) T⊆U:=by
   intro z hz
   rw[Ě,ì (by linarith:σ<=c),
     ì (by linarith:-T<=T)]at hz
   have f5:0<z.re:=lt_of_lt_of_le fy hz.1.1
   refine⟨f5, ?_⟩
   by_cases b5:z=1
   · subst b5;rw[cG];exact one_ne_zero
   · rw[aO f5 b5]
     exact mul_ne_zero (sub_ne_zero.mpr b5)
       (fF z hz.1.1 hz.1.2 (abs_le.mpr hz.2) b5)
 have b7:Î A ab (Z σ c×ℂ Z (-T) T):=by
   have fi:Î A (dslope W 1) {s:A | 0<s.re}:=
     (ō
       ((isOpen_lt continuous_const ĥ).mem_nhds (by norm_num:(0:D)<(1:A).re))).mpr f3
   have h1:Î A ab U:=
     (bq.mul (f3.mono fun _ h=>h.1)).add
       (fi.mono fun _ h=>h.1)
   exact h1.mono b1
 set b2:A:=(σ:A)+((-T:D):A)*I
 set w₀:A:=(c:A)+(T:A)*I
 have f1:b2.re=σ:=by simp[b2]
 have f0:b2.im=-T:=by simp[b2]
 have eR:w₀.re=c:=by simp[w₀]
 have c0:w₀.im=T:=by simp[w₀]
 have b6:=ĕ ab b2 w₀
   (by simpa[f1,f0,eR,c0]using b7)
 simp only[f1,f0,eR,c0]at b6
 have b4:∀s∈U,s≠1->F s=ab s+((x:A)^2/2)*(s-1)⁻¹:=by
   intro s hs aR
   have fx:O s≠0:=by
     have f6:=hs.2
     rw[aO hs.1 aR]at f6
     exact(mul_ne_zero_iff.mp f6).2
   have fo:=bs hs.1 aR fx
   dsimp only[F,ab,ag.aj]
   rw[fo,dslope_of_ne W aR,slope_def_field,fq]
   have fp:s-1≠0:=sub_ne_zero.mpr aR
   dsimp only[W]
   field_simp[fp]
   ring
 have b3:ContinuousOn ab (Z σ c×ℂ Z (-T) T):=b7.continuousOn
 have fb:IntervalIntegrable (fun u:D=>ab ((u:A)+((-T:D):A)*I)) volume σ c:=by
   refine(b3.comp (by fun_prop) fun u hu=> ?_).intervalIntegrable
   rw[Ě];simp[hu,iS]
 have fe:IntervalIntegrable (fun u:D=>ab ((u:A)+(T:A)*I)) volume σ c:=by
   refine(b3.comp (by fun_prop) fun u hu=> ?_).intervalIntegrable
   rw[Ě];simp[hu,iH]
 have f8:IntervalIntegrable (fun t:D=>ab ((c:A)+(t:A)*I)) volume (-T) T:=by
   refine(b3.comp (by fun_prop) fun t ht=> ?_).intervalIntegrable
   rw[Ě];simp[ht,iH]
 have f9:IntervalIntegrable (fun t:D=>ab ((σ:A)+(t:A)*I)) volume (-T) T:=by
   refine(b3.comp (by fun_prop) fun t ht=> ?_).intervalIntegrable
   rw[Ě];simp[ht,iS]
 have fh:IntervalIntegrable (fun u:D=>((x:A)^2/2)*((u:A)+((-T:D):A)*I-1)⁻¹)
     volume σ c:=
   (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ h0=>by
     have:=congrArg n h0;simp at this;linarith)).intervalIntegrable
 have fk:IntervalIntegrable (fun u:D=>((x:A)^2/2)*((u:A)+(T:A)*I-1)⁻¹)
     volume σ c:=
   (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ h0=>by
     have:=congrArg n h0;simp at this;linarith)).intervalIntegrable
 have fa:IntervalIntegrable (fun t:D=>((x:A)^2/2)*((c:A)+(t:A)*I-1)⁻¹)
     volume (-T) T:=
   (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0=>by
     have:=congrArg j h0;simp at this;linarith)).intervalIntegrable
 have fc:IntervalIntegrable (fun t:D=>((x:A)^2/2)*((σ:A)+(t:A)*I-1)⁻¹)
     volume (-T) T:=
   (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0=>by
     have:=congrArg j h0;simp at this;linarith)).intervalIntegrable
 have ft:∫u in σ..c,F ((u:A)+((-T:D):A)*I)=
     (∫u in σ..c,ab ((u:A)+((-T:D):A)*I))+
     ((x:A)^2/2)*∫u in σ..c,((u:A)+((-T:D):A)*I-1)⁻¹:=by
   rw[←Ç,←ç fb fh]
   refine Ò fun u hu=>b4 _ (b1 ?_) fun h1=> ?_
   · rw[Ě];simp[hu,iS]
   · have:=congrArg n h1;simp at this;linarith
 have fu:∫u in σ..c,F ((u:A)+(T:A)*I)=
     (∫u in σ..c,ab ((u:A)+(T:A)*I))+
     ((x:A)^2/2)*∫u in σ..c,((u:A)+(T:A)*I-1)⁻¹:=by
   rw[←Ç,←ç fe fk]
   refine Ò fun u hu=>b4 _ (b1 ?_) fun h1=> ?_
   · rw[Ě];simp[hu,iH]
   · have:=congrArg n h1;simp at this;linarith
 have fj:∫t in(-T)..T,F ((c:A)+(t:A)*I)=
     (∫t in(-T)..T,ab ((c:A)+(t:A)*I))+
     ((x:A)^2/2)*∫t in(-T)..T,((c:A)+(t:A)*I-1)⁻¹:=by
   rw[←Ç,←ç f8 fa]
   refine Ò fun t ht=>b4 _ (b1 ?_) fun h1=> ?_
   · rw[Ě];simp[ht,iH]
   · have:=congrArg j h1;simp at this;linarith
 have fl:∫t in(-T)..T,F ((σ:A)+(t:A)*I)=
     (∫t in(-T)..T,ab ((σ:A)+(t:A)*I))+
     ((x:A)^2/2)*∫t in(-T)..T,((σ:A)+(t:A)*I-1)⁻¹:=by
   rw[←Ç,←ç f9 fc]
   refine Ò fun t ht=>b4 _ (b1 ?_) fun h1=> ?_
   · rw[Ě];simp[ht,iS]
   · have:=congrArg j h1;simp at this;linarith
 have f7:=cW fA fC hT
 have fm:
     ((∫u in σ..c,F ((u:A)+((-T:D):A)*I))-
       (∫u in σ..c,F ((u:A)+(T:A)*I)))+
     I*(∫t in(-T)..T,F ((c:A)+(t:A)*I))-
     I*(∫t in(-T)..T,F ((σ:A)+(t:A)*I))=
     (2*L*I)*((x:A)^2/2):=by
   rw[ft,fu,fj,fl]
   simp only[smul_eq_mul]at b6 f7
   linear_combination b6+((x:A)^2/2)*f7
 have ff:
     aw.aC (1:Y A 1) x c T=
       ((2*L:D):A)⁻¹*∫t in(-T)..T,F ((c:A)+(t:A)*I):=by
   unfold aw.aC
   congr 1
   refine Ò fun t _=> ?_
   dsimp only[F]
   rw[cV,mul_comm I (t:A)]
   have fw:(c:A)+1+(t:A)*I=(c:A)+(t:A)*I+1:=by ring
   rw[fw]
 rw[ff]
 have f2:((2*L:D):A)≠0:=by exact_mod_cast(by positivity:(0:D)<2*L).ne'
 have fv:(I:A)≠0:=kU
 have bR:(2*L*I:A)≠0:=by
   have:(2*L*I:A)=((2*L:D):A)*I:=by push_cast;ring
   rw[this]
   exact mul_ne_zero f2 fv
 apply mul_left_cancel₀ bR
 have bd:(2*L*I:A)*((2*L:D):A)⁻¹=I:=by
   have:(2*L*I:A)=((2*L:D):A)*I:=by push_cast;ring
   rw[this,mul_comm _ I,mul_assoc,mul_inv_cancel₀ f2,mul_one]
 calc(2*L*I:A)*
         (((2*L:D):A)⁻¹*(∫t in(-T)..T,F ((c:A)+(t:A)*I))-(x:A)^2/2)
     =I*(∫t in(-T)..T,F ((c:A)+(t:A)*I))-(2*L*I:A)*((x:A)^2/2):=by
       rw[mul_sub,←mul_assoc,bd]
   _=I*(∫t in(-T)..T,F ((σ:A)+(t:A)*I))+
       (∫u in σ..c,F ((u:A)+(T:A)*I))-
       (∫u in σ..c,F ((u:A)+((-T:D):A)*I)):=by
       linear_combination fm
   _=(2*L*I:A)*
         (((2*L:D):A)⁻¹*(∫t in(-T)..T,F ((σ:A)+(t:A)*I))+
         (2*L*I:A)⁻¹*(∫u in σ..c,F ((u:A)+(T:A)*I))-
         (2*L*I:A)⁻¹*(∫u in σ..c,F ((u:A)+((-T:D):A)*I))):=by
       rw[mul_sub,mul_add,←mul_assoc,bd,←mul_assoc,←mul_assoc,
         mul_inv_cancel₀ bR,one_mul,one_mul]
lemma e6 (u:D):u*E (-u)<=1:=by
 have h1:u<=E u:=by linarith[ip u]
 rw[ij,←div_eq_mul_inv]
 exact(div_le_one (Ô u)).mpr h1
lemma du {u:D} (hu:0<=u):u^2*E (-2*u)<=1:=by
 have h1:=e6 u
 have h2:u^2*E (-2*u)=(u*E (-u))^2:=by
   rw[mul_pow,←i6];congr 2;push_cast;ring
 rw[h2]
 nlinarith[mul_nonneg hu (Ô (-u)).le]
set_option maxHeartbeats 2000000 in
theorem e5:
   ∃c:D,0<c/\∃C:D,0<C/\
     ∀x:D,2<=x->
       |aa x-x^2/2| <=C*x^2*E (-c*J (Q x)):=by
 obtain⟨c₁,hQ,b1,gz,fB⟩:=d8
 obtain⟨c₂,gC,b5,gA,hB,gb⟩:=cP
 obtain⟨fb,hO,gx⟩:=ao.b0
 have fZ:0<Q 2:=v (by norm_num)
 set aR:D:=min (min fb c₁) (min (c₂*Q 2) (1/4))with gU
 have eR:0<aR:=by positivity
 have fH:aR<=fb:=(min_le_left _ _).trans (min_le_left _ _)
 have ft:aR<=c₁:=(min_le_left _ _).trans (min_le_right _ _)
 have fI:aR<=c₂*Q 2:=(min_le_right _ _).trans (min_le_left _ _)
 have fJ:aR<=1/4:=(min_le_right _ _).trans (min_le_right _ _)
 set α:D:=J (aR/2)with hr
 have fh:0<α:=Real.sqrt_pos.mpr (by positivity)
 have gy:α^2=aR/2:=Ğ (by positivity)
 set b2:D:=α/2 with gX
 have fT:0<b2:=by positivity
 set x₀:D:=max 2 (E (1/α^2))with h7
 have g4:2<=x₀:=le_max_left _ _
 set b3:D:=b1+2*(b5+1/aR)
 have gT:0<b3:=by positivity
 set f5:D:=
   (48/L+(b3/L+2*b1/L)*(4*α^2))*(16/α^2)
 have fK:0<f5:=by positivity
 have gr:∀x:D,x₀<=x->
     |aa x-x^2/2| <=f5*x^2*E (-b2*J (Q x)):=by
   intro x hx
   have fG:2<=x:=g4.trans hx
   have b6:0<x:=by linarith
   set Lx:D:=Q x with fy
   have fM:Q 2<=Lx:=d (by norm_num) fG
   have c0:0<Lx:=fZ.trans_le fM
   have fS:1/α^2<=Lx:=by
     have gH:E (1/α^2)<=x:=(le_max_right _ _).trans hx
     exact(Ź (1/α^2)).symm.trans_le (d (Ô _) gH)
   have fL:1<=α*J Lx:=by
     have fo:1^2<=(α*J Lx)^2:=by
       rw[mul_pow,Ğ c0.le,one_pow]
       have h:=i fS (sq_nonneg α)
       rwa[mul_one_div_cancel (sq_pos_of_pos fh).ne']at h
     nlinarith[mul_nonneg fh.le (ê Lx)]
   set T:D:=E (α*J Lx)with gp
   have b7:0<T:=Ô _
   have hl:E 1<=T:=Real.exp_le_exp.mpr fL
   have hA:2<=T:=by linarith[kA]
   have gE:Q T=α*J Lx:=Ź _
   set LT:D:=Q (T+2)with hh
   have fx:1<=LT:=by
     have h:E 1<=T+2:=by linarith
     exact(Ź 1).symm.trans_le (d (Ô 1) h)
   have bR:0<LT:=zero_lt_one.trans_le fx
   have fA:LT<=2*(α*J Lx):=by
     have gD:T+2<=2*T:=by linarith
     have h1:LT<=Q (2*T):=d (by linarith) gD
     rw[jo (by norm_num) b7.ne',gE]at h1
     have h4:Q 2<=1:=by linarith[iE]
     linarith
   set c:D:=1+1/(2*Lx)with hE
   have fC:1<c:=by dsimp only[c];linarith[div_pos one_pos (by linarith:0<2*Lx)]
   have hF:c<=2:=by
     have gG:1<=2*Lx:=by linarith[Real.log_two_gt_d9]
     have:1/(2*Lx)<=1:=(div_le_one (by linarith)).mpr gG
     dsimp only[c];linarith
   have g8:x^(c+1)<=2*x^2:=by
     have h1:x^(c+1)=x^2*x^(1/(2*Lx)):=by
       rw[show c+1=(2:D)+1/(2*Lx) by dsimp only[c];ring,
         f b6,show x^(2:D)=x^(2:ℕ) by norm_cast]
     have h2:x^(1/(2*Lx))=E (1/2):=by
       rw[ū b6,←fy]
       congr 1;field_simp[c0.ne']
     have h3:E (1/2)<=2:=by
       have fo:(E (1/2))^2<=2^2:=by
         rw[←i6];norm_num
         linarith[iB]
       nlinarith[Ô (1/2)]
     rw[h1,h2]
     nlinarith[sq_nonneg x]
   set ab:D:=1-aR/LT with hv
   have gn:ab<1:=by dsimp only[ab];linarith[div_pos eR bR]
   have gW:1/2<=ab:=by
     have h1:aR/LT<=1/4:=by
       calc aR/LT<=aR/1:=div_le_div_of_nonneg_left eR.le zero_lt_one fx
         _=aR:=div_one _
         _<=1/4:=fJ
     dsimp only[ab];linarith
   have f6:0<ab:=by linarith
   have fQ:1-c₂<=ab:=by
     have fO:Q 2<=LT:=d (by norm_num) (by linarith)
     have h1:aR/LT<=c₂:=by
       rw[div_le_iff₀ bR]
       exact fI.trans (i fO gC.le)
     dsimp only[ab];linarith
   have ff:∀z:A,ab<=z.re->z.re<=c->|z.im| <=T->z≠1-> O z≠0:=by
     intro z i1 _ i0 fq
     have f9:Q (|z.im| +2)<=LT:=
       d (by linarith[abs_nonneg z.im]) (by linarith)
     have f1:0<Q (|z.im| +2):=v (by linarith[abs_nonneg z.im])
     have h1:aR/LT<=fb/Q (|z.im| +2):=by
       calc aR/LT<=aR/Q (|z.im| +2):=
             div_le_div_of_nonneg_left eR.le f1 f9
         _<=fb/Q (|z.im| +2):=
             Á fH f1.le
     exact gx z (by linarith) fq
   set F:A->A:=fun s=>
     ag.aj s*(x:A)^(s+1)/(s*(s+1))
   have gZ:
       ‖(aa x:A)-aw.aC (1:Y A 1) x c T‖ <=
         (48/L)*x^2*Lx/T:=by
     rw[dM]
     have h0:=aw.cT
       (1:Y A 1) b6 fC b7
     have gq:c-1=1/(2*Lx):=by dsimp only[c];ring
     rw[gq]at h0
     calc‖aw.aM (1:Y A 1) x-
             aw.aC (1:Y A 1) x c T‖
         <=(6*c/L)*x^(c+1)/(1/(2*Lx)*T):=h0
       _<=(6*2/L)*(2*x^2)/(1/(2*Lx)*T):=by
           gcongr
       _=(48/L)*x^2*Lx/T:=by
           field_simp[Ż,c0.ne',b7.ne'];ring
   have gu:=dt b6 f6 gn fC b7 ff
   have fw:∀f8:D,|f8| =1->
       ‖∫u in ab..c,F ((u:A)+((f8*T:D):A)*I)‖ <=
         2*b1*LT^2*x^(c+1)/T^2:=by
     intro f8 gM
     have hle:ab<=c:=by linarith
     refine(Ş
       (C:=b1*LT^2*x^(c+1)/T^2) fun u hu=> ?_).trans ?_
     · rw[Ŝ hle]at hu
       set z:A:=(u:A)+((f8*T:D):A)*I
       have b4:z.re=u:=by simp[z]
       have bd:z.im=f8*T:=by simp[z]
       have f3:|z.im| =T:=by
         rw[bd,abs_mul,gM,one_mul,abs_of_pos b7]
       have fe:1-c₁/Q (|z.im| +2)<=z.re:=by
         rw[b4,f3]
         have:aR/LT<=c₁/LT:=Á ft bR.le
         dsimp only[ab]at hu;linarith[hu.1]
       have g9:z.re<=2:=by rw[b4];linarith[hu.2]
       have f7:=fB z fe g9 (by rw[f3];linarith)
       rw[f3]at f7
       have g2:‖(x:A)^(z+1)‖ <=x^(c+1):=by
         rw[â b6]
         have fl:(z+1).re=u+1:=by simp[b4]
         rw[fl]
         exact Ú (by linarith) (by linarith[hu.2])
       have gg:T^2<=‖z*(z+1)‖ :=by
         rw[norm_mul]
         have h1:T<=‖z‖ :=by rw[←f3];exact á z
         have h2:T<=‖z+1‖ :=by
           have:=á (z+1)
           simpa[f3]using this
         nlinarith
       dsimp only[F,ag.aj]
       rw[norm_div,norm_mul]
       calc‖-deriv O z/O z‖ *‖(x:A)^(z+1)‖ /‖z*(z+1)‖
           <=(b1*LT^2)*x^(c+1)/T^2:=by
             refine div_le_div₀ (by positivity)
               (mul_le_mul f7 g2 (norm_nonneg _) (by positivity))
               (sq_pos_of_pos b7) gg
         _=b1*LT^2*x^(c+1)/T^2:=by ring
     · rw[abs_of_nonneg (sub_nonneg.mpr hle)]
       have hlen:c-ab<=2:=by linarith
       calc b1*LT^2*x^(c+1)/T^2*(c-ab)
           <=b1*LT^2*x^(c+1)/T^2*2:=
             i hlen (by positivity)
         _=2*b1*LT^2*x^(c+1)/T^2:=by ring
   have gl:‖∫u in ab..c,F ((u:A)+(T:A)*I)‖ <=
       2*b1*LT^2*x^(c+1)/T^2:=by
     simpa using fw 1 (by norm_num)
   have gd:‖∫u in ab..c,F ((u:A)+((-T:D):A)*I)‖ <=
       2*b1*LT^2*x^(c+1)/T^2:=by
     simpa using fw (-1) (by norm_num)
   have fW:ContinuousOn (fun t:D=>F ((ab:A)+(t:A)*I)) (ğ (-T) T):=by
     have hR:=bW
     have gJ:Continuous (fun t:D=>(ab:A)+(t:A)*I):=by fun_prop
     have gK:∀t∈ğ (-T) T,(ab:A)+(t:A)*I∈{z:A | 0<z.re/\an z≠0}:=by
       intro t ht
       refine⟨by simp[f6], ?_⟩
       have f2:(ab:A)+(t:A)*I≠1:=fun h1=>by
         have:=congrArg j h1;simp at this;linarith
       rw[aO (by simp[f6]) f2]
       exact mul_ne_zero (sub_ne_zero.mpr f2)
         (ff _ (by simp) (by simp;linarith) (by simp[abs_le,ht.1,ht.2]) f2)
     have g7:ContinuousOn (fun t:D=>ag.aj ((ab:A)+(t:A)*I))
         (ğ (-T) T):=by
       have g3:ContinuousOn (fun t:D=>aJ ((ab:A)+(t:A)*I)+
           1/((ab:A)+(t:A)*I-1)) (ğ (-T) T):=by
         refine(bq.continuousOn.comp gJ.continuousOn gK).add ?_
         refine continuousOn_const.div (by fun_prop) fun t _ h0=> ?_
         have:=congrArg j h0;simp at this;linarith
       refine g3.congr fun t ht=> ?_
       have f2:(ab:A)+(t:A)*I≠1:=fun h1=>by
         have:=congrArg j h1;simp at this;linarith
       have gO:O ((ab:A)+(t:A)*I)≠0:=
         ff _ (by simp) (by simp;linarith) (by simp[abs_le,ht.1,ht.2]) f2
       dsimp only[ag.aj]
       rw[bs (by simp[f6]) f2 gO]
       ring
     have g1:Continuous (fun t:D=>(x:A)^(((ab:A)+(t:A)*I)+1)):=by
       have gP:(x:A)≠0:=by exact_mod_cast b6.ne'
       have gN:(fun t:D=>(x:A)^(((ab:A)+(t:A)*I)+1))=
           fun t:D=>cexp (kj (x:A)*(((ab:A)+(t:A)*I)+1)):=
         funext fun t=>Ö gP _
       rw[gN];fun_prop
     refine(g7.mul g1.continuousOn).div (by fun_prop) fun t _=>mul_ne_zero ?_ ?_
     · intro h0;have:=congrArg j h0;simp at this;linarith
     · intro h0;have:=congrArg j h0;simp at this;linarith
   have f0:∀a b:D,-T<=a->a<=b->b<=T->
       IntervalIntegrable (fun t:D=>F ((ab:A)+(t:A)*I)) volume a b:=by
     intro a b ha hab hb
     refine(fW.mono ?_).intervalIntegrable
     rw[ì hab]
     exact fun t ht=>⟨ha.trans ht.1,ht.2.trans hb⟩
   have fP:
       ∫t in(-T)..T,F ((ab:A)+(t:A)*I)=
         (∫t in(-T)..(-1:D),F ((ab:A)+(t:A)*I))+
         (∫t in(-1:D)..1,F ((ab:A)+(t:A)*I))+
         (∫t in(1:D)..T,F ((ab:A)+(t:A)*I)):=by
     have h1:=Ñ
       (f0 (-T) (-1) le_rfl (by linarith) (by linarith))
       (f0 (-1) 1 (by linarith) (by norm_num) (by linarith))
     have h2:=Ñ
       (f0 (-T) 1 le_rfl (by linarith) (by linarith))
       (f0 1 T (by linarith) (by linarith) le_rfl)
     rw[h1,h2]
   have fu:∀t:D,1<=|t| ->|t| <=T->
       ‖F ((ab:A)+(t:A)*I)‖ <=b1*LT^2*x^(ab+1)/t^2:=by
     intro t fF i2
     set z:A:=(ab:A)+(t:A)*I
     have b4:z.re=ab:=by simp[z]
     have bd:z.im=t:=by simp[z]
     have f9:Q (|t| +2)<=LT:=d (by linarith[abs_nonneg t]) (by linarith)
     have f1:0<Q (|t| +2):=v (by linarith[abs_nonneg t])
     have fe:1-c₁/Q (|z.im| +2)<=z.re:=by
       rw[b4,bd]
       have h1:aR/LT<=c₁/Q (|t| +2):=by
         calc aR/LT<=aR/Q (|t| +2):=
               div_le_div_of_nonneg_left eR.le f1 f9
           _<=c₁/Q (|t| +2):=
               Á ft f1.le
       dsimp only[ab];linarith
     have f7:=fB z fe (by rw[b4];linarith) (by rw[bd];exact fF)
     have gL:‖-deriv O z/O z‖ <=b1*LT^2:=by
       rw[bd]at f7
       exact f7.trans (i (pow_le_pow_left₀ f1.le f9 2) gz.le)
     have hpow:‖(x:A)^(z+1)‖ =x^(ab+1):=by
       rw[â b6]
       simp[b4]
     have fk:t^2<=‖z*(z+1)‖ :=by
       rw[norm_mul]
       have h1:|t| <=‖z‖ :=by rw[←bd];exact á z
       have h2:|t| <=‖z+1‖ :=by
         have:=á (z+1);simpa[bd]using this
       have fo:t^2=|t| *|t| :=by rw[←sq_abs,sq]
       rw[fo]
       exact mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg z)
     have gk:0<t^2:=by
       have:t≠0:=fun h=>by rw[h,abs_zero]at fF;linarith
       positivity
     dsimp only[F,ag.aj]
     rw[norm_div,norm_mul,hpow]
     exact div_le_div₀ (by positivity) (À gL (r b6.le _))
       gk fk
   have fU:∫t in(1:D)..T,(t^2)⁻¹<=1:=by
     have hd:∀t∈Z (1:D) T,HasDerivAt (fun u:D=>-(u⁻¹)) (t^2)⁻¹ t:=by
       intro t ht
       rw[ì (by linarith)]at ht
       have fp:t≠0:=by linarith[ht.1]
       exact((hasDerivAt_inv fp).neg).congr_deriv (by ring)
     have fi:ContinuousOn (fun t:D=>(t^2)⁻¹) (Z (1:D) T):=by
       rw[ì (by linarith)]
       exact(continuousOn_pow 2).inv₀ fun t ht=>pow_ne_zero 2 (by linarith[ht.1])
     rw[Å hd fi.intervalIntegrable]
     have:0<=T⁻¹:=inv_nonneg.mpr b7.le
     linarith
   have fN:∫t in(-T)..(-1:D),(t^2)⁻¹<=1:=by
     have hd:∀t∈Z (-T) (-1:D),HasDerivAt (fun u:D=>-(u⁻¹)) (t^2)⁻¹ t:=by
       intro t ht
       rw[ì (by linarith)]at ht
       have fp:t≠0:=by linarith[ht.2]
       exact((hasDerivAt_inv fp).neg).congr_deriv (by ring)
     have fi:ContinuousOn (fun t:D=>(t^2)⁻¹) (Z (-T) (-1:D)):=by
       rw[ì (by linarith)]
       exact(continuousOn_pow 2).inv₀ fun t ht=>pow_ne_zero 2 (by linarith[ht.2])
     rw[Å hd fi.intervalIntegrable]
     have:0<=T⁻¹:=inv_nonneg.mpr b7.le
     simp only[inv_neg,neg_neg,inv_one]
     linarith
   have gS:‖∫t in(1:D)..T,F ((ab:A)+(t:A)*I)‖ <=
       b1*LT^2*x^(ab+1):=by
     have fc:IntervalIntegrable (fun t:D=>b1*LT^2*x^(ab+1)*(t^2)⁻¹)
         volume (1:D) T:=by
       refine(continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun t ht=> ?_)).intervalIntegrable
       rw[ì (by linarith)]at ht
       exact pow_ne_zero 2 (by linarith[ht.1])
     calc‖∫t in(1:D)..T,F ((ab:A)+(t:A)*I)‖
         <=∫t in(1:D)..T,‖F ((ab:A)+(t:A)*I)‖ :=
           İ (by linarith)
       _<=∫t in(1:D)..T,b1*LT^2*x^(ab+1)*(t^2)⁻¹:=by
           refine Ą (by linarith)
             (f0 1 T (by linarith) (by linarith) le_rfl).norm fc fun t ht=> ?_
           rw[←div_eq_mul_inv]
           exact fu t (by rw[abs_of_pos (by linarith[ht.1])];exact ht.1)
             (by rw[abs_of_pos (by linarith[ht.1])];exact ht.2)
       _=b1*LT^2*x^(ab+1)*∫t in(1:D)..T,(t^2)⁻¹:=
           Ç _ _
       _<=b1*LT^2*x^(ab+1)*1:=
           i fU (by positivity)
       _=b1*LT^2*x^(ab+1):=mul_one _
   have gR:‖∫t in(-T)..(-1:D),F ((ab:A)+(t:A)*I)‖ <=
       b1*LT^2*x^(ab+1):=by
     have fc:IntervalIntegrable (fun t:D=>b1*LT^2*x^(ab+1)*(t^2)⁻¹)
         volume (-T) (-1:D):=by
       refine(continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun t ht=> ?_)).intervalIntegrable
       rw[ì (by linarith)]at ht
       exact pow_ne_zero 2 (by linarith[ht.2])
     calc‖∫t in(-T)..(-1:D),F ((ab:A)+(t:A)*I)‖
         <=∫t in(-T)..(-1:D),‖F ((ab:A)+(t:A)*I)‖ :=
           İ (by linarith)
       _<=∫t in(-T)..(-1:D),b1*LT^2*x^(ab+1)*(t^2)⁻¹:=by
           refine Ą (by linarith)
             (f0 (-T) (-1) le_rfl (by linarith) (by linarith)).norm fc fun t ht=> ?_
           rw[←div_eq_mul_inv]
           exact fu t (by rw[abs_of_neg (by linarith[ht.2])];linarith[ht.2])
             (by rw[abs_of_neg (by linarith[ht.2])];linarith[ht.1])
       _=b1*LT^2*x^(ab+1)*∫t in(-T)..(-1:D),(t^2)⁻¹:=
           Ç _ _
       _<=b1*LT^2*x^(ab+1)*1:=
           i fN (by positivity)
       _=b1*LT^2*x^(ab+1):=mul_one _
   have gQ:‖∫t in(-1:D)..1,F ((ab:A)+(t:A)*I)‖ <=
       4*(b5+1/aR)*LT^2*x^(ab+1):=by
     refine(Ş
       (C:=2*(b5+1/aR)*LT^2*x^(ab+1)) fun t ht=> ?_).trans ?_
     · rw[Ŝ (by norm_num:(-1:D)<=1)]at ht
       set z:A:=(ab:A)+(t:A)*I
       have b4:z.re=ab:=by simp[z]
       have bd:z.im=t:=by simp[z]
       have fq:z≠1:=fun h=>by have:=congrArg j h;rw[b4]at this;simp at this;linarith
       have hY:=gb z (by rw[b4];exact fQ) (by rw[b4];linarith)
         (by rw[bd,abs_le];exact⟨ht.1.le,ht.2⟩) fq
       have h8:‖(1:A)/(z-1)‖ <=LT/aR:=by
         rw[norm_div,norm_one]
         have gj:aR/LT<=‖z-1‖ :=by
           have:=k (z-1)
           rw[Ļ,b4,iR,show ab-1=-(aR/LT) by dsimp only[ab];ring,
             abs_neg,abs_of_pos (div_pos eR bR)]at this
           exact this
         have h1:1/‖z-1‖ <=1/(aR/LT):=
           div_le_div_of_nonneg_left zero_le_one (div_pos eR bR) gj
         simpa[one_div_div]using h1
       have gs:‖-deriv O z/O z‖ <=(b5+1/aR)*LT^2:=by
         have fE:‖-deriv O z/O z‖ <=
             ‖(-deriv O z/O z)-1/(z-1)‖ +‖(1:A)/(z-1)‖ :=by
           simpa[sub_add_cancel]using
             norm_add_le ((-deriv O z/O z)-1/(z-1)) (1/(z-1))
         have fY:LT<=LT^2:=by nlinarith
         have g5:1<=LT^2:=by nlinarith
         calc‖-deriv O z/O z‖
             <=b5+LT/aR:=by linarith
           _=b5*1+(1/aR)*LT:=by ring
           _<=b5*LT^2+(1/aR)*LT^2:=by
               have h1:b5*1<=b5*LT^2:=i g5 gA.le
               have h2:(1/aR)*LT<=(1/aR)*LT^2:=
                 i fY (by positivity)
               linarith
           _=(b5+1/aR)*LT^2:=by ring
       have hpow:‖(x:A)^(z+1)‖ =x^(ab+1):=by
         rw[â b6];simp[b4]
       have fk:1/2<=‖z*(z+1)‖ :=by
         rw[norm_mul]
         have h1:1/2<=‖z‖ :=by
           have:=k z;rw[b4,abs_of_pos f6]at this;linarith
         have h2:1<=‖z+1‖ :=by
           have:=k (z+1)
           have fl:(z+1).re=ab+1:=by simp[b4]
           rw[fl,abs_of_pos (by linarith)]at this;linarith
         nlinarith
       dsimp only[F,ag.aj]
       rw[norm_div,norm_mul,hpow]
       calc‖-deriv O z/O z‖ *x^(ab+1)/‖z*(z+1)‖
           <=((b5+1/aR)*LT^2)*x^(ab+1)/(1/2):=by
             refine div_le_div₀ (by positivity)
               (À gs (r b6.le _)) (by norm_num) fk
         _=2*(b5+1/aR)*LT^2*x^(ab+1):=by ring
     · norm_num
       linarith
   have g6:‖∫t in(-T)..T,F ((ab:A)+(t:A)*I)‖ <=
       2*b3*LT^2*x^(ab+1):=by
     rw[fP]
     have hU:=norm_add_le
       ((∫t in(-T)..(-1:D),F ((ab:A)+(t:A)*I))+
         (∫t in(-1:D)..1,F ((ab:A)+(t:A)*I)))
       (∫t in(1:D)..T,F ((ab:A)+(t:A)*I))
     have hV:=norm_add_le
       (∫t in(-T)..(-1:D),F ((ab:A)+(t:A)*I))
       (∫t in(-1:D)..1,F ((ab:A)+(t:A)*I))
     dsimp only[b3]
     linarith
   have h5:
       ‖aw.aC (1:Y A 1) x c T-((x:A)^2/2)‖ <=
         (b3/L)*LT^2*x^(ab+1)+
         (2*b1/L)*LT^2*x^2/T:=by
     rw[gu]
     have g0:‖(((2*L:D):A))⁻¹‖ =(2*L)⁻¹:=by
       rw[norm_inv,È,Æ (by positivity)]
     have fX:‖((2*L*I:A))⁻¹‖ =(2*L)⁻¹:=by
       rw[norm_inv,norm_mul,norm_mul,jw,È,
         Æ Real.pi_pos.le,iQ,mul_one]
     have fE:
         ‖((2*L:D):A)⁻¹*(∫t in(-T)..T,F ((ab:A)+(t:A)*I))+
           ((2*L*I:A))⁻¹*(∫u in ab..c,F ((u:A)+(T:A)*I))-
           ((2*L*I:A))⁻¹*(∫u in ab..c,F ((u:A)+((-T:D):A)*I))‖ <=
         (2*L)⁻¹*‖∫t in(-T)..T,F ((ab:A)+(t:A)*I)‖ +
         (2*L)⁻¹*‖∫u in ab..c,F ((u:A)+(T:A)*I)‖ +
         (2*L)⁻¹*‖∫u in ab..c,F ((u:A)+((-T:D):A)*I)‖ :=by
       have h1:=norm_sub_le
         (((2*L:D):A)⁻¹*(∫t in(-T)..T,F ((ab:A)+(t:A)*I))+
           ((2*L*I:A))⁻¹*(∫u in ab..c,F ((u:A)+(T:A)*I)))
         (((2*L*I:A))⁻¹*(∫u in ab..c,F ((u:A)+((-T:D):A)*I)))
       have h2:=norm_add_le
         (((2*L:D):A)⁻¹*(∫t in(-T)..T,F ((ab:A)+(t:A)*I)))
         (((2*L*I:A))⁻¹*(∫u in ab..c,F ((u:A)+(T:A)*I)))
       simp only[norm_mul,g0,fX]at h1 h2
       linarith
     have gY:(2*L)⁻¹*‖∫t in(-T)..T,F ((ab:A)+(t:A)*I)‖ <=
         (b3/L)*LT^2*x^(ab+1):=by
       calc(2*L)⁻¹*‖∫t in(-T)..T,F ((ab:A)+(t:A)*I)‖
           <=(2*L)⁻¹*(2*b3*LT^2*x^(ab+1)):=
             i g6 (by positivity)
         _=(b3/L)*LT^2*x^(ab+1):=by field_simp[Ż]
     have fv:∀fa:A,‖fa‖ <=2*b1*LT^2*x^(c+1)/T^2->
         (2*L)⁻¹*‖fa‖ <=(b1/L)*LT^2*x^2/T:=by
       intro fa gB
       have gm:x^(c+1)/T^2<=x^2/T:=by
         have h1:x^(c+1)/T^2<=(2*x^2)/T^2:=
           Á g8 (sq_nonneg T)
         have h2:2*x^2/T^2<=x^2/T:=by
           rw[div_le_div_iff₀ (sq_pos_of_pos b7) b7]
           have hZ:2*T<=T^2:=by nlinarith
           nlinarith[sq_nonneg x]
         linarith
       calc(2*L)⁻¹*‖fa‖
           <=(2*L)⁻¹*(2*b1*LT^2*x^(c+1)/T^2):=
             i gB (by positivity)
         _=(b1/L)*LT^2*(x^(c+1)/T^2):=by
             field_simp[Ż,b7.ne']
         _<=(b1/L)*LT^2*(x^2/T):=
             i gm (by positivity)
         _=(b1/L)*LT^2*x^2/T:=by ring
     have hM:=fv _ gl
     have hC:=fv _ gd
     change‖((2*L:D):A)⁻¹*(∫t in(-T)..T,F ((ab:A)+(t:A)*I))+
         ((2*L*I:A))⁻¹*(∫u in ab..c,F ((u:A)+(T:A)*I))-
         ((2*L*I:A))⁻¹*(∫u in ab..c,F ((u:A)+((-T:D):A)*I))‖ <=_
     have hT:(b1/L)*LT^2*x^2/T+(b1/L)*LT^2*x^2/T=
         (2*b1/L)*LT^2*x^2/T:=by ring
     linarith
   have hN:|aa x-x^2/2| <=
       (48/L)*x^2*Lx/T+
       (b3/L)*LT^2*x^(ab+1)+
       (2*b1/L)*LT^2*x^2/T:=by
     have hcast:|aa x-x^2/2| =‖(aa x:A)-((x:A)^2/2)‖ :=by
       have h:(aa x:A)-((x:A)^2/2)=(((aa x-x^2/2:D):A)):=by
         push_cast;ring
       rw[h,È,å]
     rw[hcast]
     have fE:‖(aa x:A)-((x:A)^2/2)‖ <=
         ‖(aa x:A)-aw.aC (1:Y A 1) x c T‖ +
         ‖aw.aC (1:Y A 1) x c T-((x:A)^2/2)‖ :=by
       have h1:=norm_add_le
         ((aa x:A)-aw.aC (1:Y A 1) x c T)
         (aw.aC (1:Y A 1) x c T-((x:A)^2/2))
       rwa[sub_add_sub_cancel]at h1
     linarith
   have gV:x^(ab+1)<=x^2*E (-α*J Lx):=by
     have h1:x^(ab+1)=x^2*x^(-(aR/LT)):=by
       rw[show ab+1=(2:D)+(-(aR/LT)) by dsimp only[ab];ring,
         f b6,show x^(2:D)=x^(2:ℕ) by norm_cast]
     have h2:x^(-(aR/LT))=E (-(aR*Lx/LT)):=by
       rw[ū b6,←fy];congr 1;ring
     have gh:-(aR*Lx/LT)<=-α*J Lx:=by
       have h6:0<J Lx:=Real.sqrt_pos.mpr c0
       have hdiv:α*J Lx<=aR*Lx/LT:=by
         rw[le_div_iff₀ bR]
         calc α*J Lx*LT
             <=α*J Lx*(2*(α*J Lx)):=
               i fA (by positivity)
           _=2*α^2*(J Lx)^2:=by ring
           _=2*(aR/2)*Lx:=by rw[gy,Ğ c0.le]
           _=aR*Lx:=by ring
       linarith
     rw[h1,h2]
     exact i (Real.exp_le_exp.mpr gh) (sq_nonneg x)
   have fD:(1:D)/T=E (-α*J Lx):=by
     rw[gp,one_div,←ij];congr 1;ring
   have hz:LT^2<=(4*α^2)*Lx:=by
     have h1:=pow_le_pow_left₀ bR.le fA 2
     have h2:(2*(α*J Lx))^2=(4*α^2)*Lx:=by
       rw[mul_pow,mul_pow,Ğ c0.le];ring
     linarith
   have hn:Lx*E (-α*J Lx)<=(16/α^2)*E (-b2*J Lx):=by
     have gv:E (-α*J Lx)=
         E (-2*((α/4)*J Lx))*E (-b2*J Lx):=by
       rw[←č];congr 1;dsimp only[b2];ring
     rw[gv,←mul_assoc]
     refine À ?_ (Ô _).le
     have gF:0<=(α/4)*J Lx:=by positivity
     have gw:Lx*E (-2*((α/4)*J Lx))=
         (16/α^2)*(((α/4)*J Lx)^2*E (-2*((α/4)*J Lx))):=by
       have h1:Lx=(16/α^2)*((α/4)*J Lx)^2:=by
         rw[mul_pow,Ğ c0.le]
         field_simp[fh.ne'];ring
       have h2:=congrArg (· *E (-2*((α/4)*J Lx))) h1
       simpa only[mul_assoc]using h2
     calc Lx*E (-2*((α/4)*J Lx))
         =(16/α^2)*(((α/4)*J Lx)^2*E (-2*((α/4)*J Lx))):=gw
       _<=(16/α^2)*1:=
           i (du gF) (by positivity)
       _=16/α^2:=mul_one _
   have hH:(48/L)*x^2*Lx/T=
       (48/L)*x^2*(Lx*E (-α*J Lx)):=by
     rw[div_eq_mul_inv,←one_div,fD];ring
   have hJ:(b3/L)*LT^2*x^(ab+1)<=
       ((b3/L)*(4*α^2))*x^2*(Lx*E (-α*J Lx)):=by
     calc(b3/L)*LT^2*x^(ab+1)
         <=(b3/L)*((4*α^2)*Lx)*(x^2*E (-α*J Lx)):=by
           gcongr
       _=((b3/L)*(4*α^2))*x^2*(Lx*E (-α*J Lx)):=by ring
   have hK:(2*b1/L)*LT^2*x^2/T<=
       ((2*b1/L)*(4*α^2))*x^2*(Lx*E (-α*J Lx)):=by
     rw[div_eq_mul_inv,←one_div,fD]
     calc(2*b1/L)*LT^2*x^2*E (-α*J Lx)
         <=(2*b1/L)*((4*α^2)*Lx)*x^2*E (-α*J Lx):=by
           gcongr
       _=((2*b1/L)*(4*α^2))*x^2*(Lx*E (-α*J Lx)):=by ring
   calc|aa x-x^2/2|
       <=(48/L+(b3/L+2*b1/L)*(4*α^2))*
           x^2*(Lx*E (-α*J Lx)):=by linarith
     _<=(48/L+(b3/L+2*b1/L)*(4*α^2))*
           x^2*((16/α^2)*E (-b2*J Lx)):=by
         gcongr
     _=f5*x^2*E (-b2*J Lx):=by dsimp only[f5];ring
 set f4:D:=(13/2)*E (b2*J (Q x₀))
 set fj:D:=max f5 f4
 have fR:0<fj:=lt_of_lt_of_le fK (le_max_left _ _)
 refine⟨b2,fT,fj,fR,fun x fG=> ?_⟩
 by_cases fm:x₀<=x
 · exact(gr x fm).trans (by gcongr;exact le_max_left _ _)
 · push Not at fm
   have h9:aa x<=6*x^2:=by
     have h1:aa x<=x*a8.a9.ai x:=by
       unfold aa a8.a9.ai
       rw[ā]
       refine Ë fun n _=> ?_
       have hX:max (x-(n:D)) 0<=x:=max_le (by linarith[Ï (α:=D) n]) (by linarith)
       nlinarith[Ä (n:=n)]
     have h2:=aw.aQ (by linarith:1<=x)
     nlinarith
   have ga:|aa x-x^2/2| <=(13/2)*x^2:=by
     rw[abs_le]
     constructor<;>linarith[eE x]
   have ho:E (-b2*J (Q x₀))<=E (-b2*J (Q x)):=by
     apply Real.exp_le_exp.mpr
     have gI:Q x<=Q x₀:=d (by linarith) fm.le
     have hS:J (Q x)<=J (Q x₀):=Ħ gI
     nlinarith
   have gf:f4*E (-b2*J (Q x₀))=13/2:=by
     dsimp only[f4]
     rw[mul_assoc,←č]
     have:b2*J (Q x₀)+-b2*J (Q x₀)=0:=by ring
     rw[this,Ň,mul_one]
   calc|aa x-x^2/2|
       <=(13/2)*x^2:=ga
     _=f4*x^2*E (-b2*J (Q x₀)):=by
         rw[←gf];ring
     _<=f4*x^2*E (-b2*J (Q x)):=by
         gcongr
     _<=fj*x^2*E (-b2*J (Q x)):=by
         gcongr;exact le_max_right _ _
theorem cn {x h:D} (hx:0<=x) (hh:0<=h):
   h*U x<=aa (x+h)-aa x/\
   aa (x+h)-aa x<=h*U (x+h):=by
 have ab:∀y:D,U y=a8.a9.ai y:=fun y=>
   (ar.bw y).symm
 rw[ab x,ab (x+h)]
 have b3:⌊x⌋₊+1<=⌊x+h⌋₊+1:=Nat.add_le_add_right (kh (by linarith)) 1
 have aR:P (⌊x⌋₊+1)⊆P (⌊x+h⌋₊+1):=Finset.range_mono b3
 have b2:aa x=∑n∈P (⌊x+h⌋₊+1),Λ n*max (x-(n:D)) 0:=by
   unfold aa
   refine Finset.sum_subset aR fun n _ hn=> ?_
   have b1:⌊x⌋₊+1<=n:=by simpa[ē]using hn
   have b7:x<(n:D):=lt_of_lt_of_le (ŋ x) (by exact_mod_cast b1)
   rw[max_eq_right (by linarith),mul_zero]
 have b4:aa (x+h)-aa x=
     ∑n∈P (⌊x+h⌋₊+1),Λ n*(max (x+h-(n:D)) 0-max (x-(n:D)) 0):=by
   rw[b2]
   unfold aa
   rw[←ĺ]
   refine Ã rfl fun n _=>by ring
 rw[b4]
 constructor
 ·
   unfold a8.a9.ai
   rw[ā]
   calc∑n∈P (⌊x⌋₊+1),h*Λ n
       =∑n∈P (⌊x⌋₊+1),Λ n*(max (x+h-(n:D)) 0-max (x-(n:D)) 0):=by
         refine Ã rfl fun n hn=> ?_
         have b6:(n:D)<=x:=le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
           (ĳ hx)
         rw[max_eq_left (by linarith),max_eq_left (by linarith)];ring
     _<=∑n∈P (⌊x+h⌋₊+1),Λ n*(max (x+h-(n:D)) 0-max (x-(n:D)) 0):=by
         refine æ aR fun n _ _=> ?_
         refine mul_nonneg Ä ?_
         rw[sub_nonneg]
         exact max_le_max (by linarith) le_rfl
 ·
   unfold a8.a9.ai
   rw[ā]
   refine Ë fun n _=> ?_
   have b5:max (x+h-(n:D)) 0-max (x-(n:D)) 0<=h:=by
     rcases le_or_gt (n:D) x with hle | b1
     · rw[max_eq_left (by linarith),max_eq_left (by linarith)];linarith
     · rw[max_eq_right (by linarith:x-(n:D)<=0),sub_zero]
       exact max_le (by linarith) hh
   have h1:=i b5 (Ä (n:=n))
   linarith
set_option maxHeartbeats 2000000 in
theorem cu:
   ∃c:D,0<c/\∃C:D,0<C/\
     ∀x:D,2<=x->
       |U x-x| <=C*x*E (-c*J (Q x)):=by
 obtain⟨c,hc,C,hC,b5⟩:=e5
 set c':D:=c/4 with fq
 have f6:0<c':=by positivity
 set b1:D:=1/4+20*C
 have f1:0<b1:=by positivity
 have ff:∀x:D,4<=x->
     |U x-x| <=b1*x*E (-c'*J (Q x)):=by
   intro x b2
   have f0:2<=x:=by linarith
   have bd:0<x:=by linarith
   set Lx:D:=Q x with fp
   have f5:0<Lx:=v (by linarith)
   set ab:D:=E (-c'*J Lx)with eR
   have fx:0<ab:=Ô _
   have fw:ab<=1:=Real.exp_le_one_iff.mpr (by nlinarith[ê Lx])
   set h:D:=(x/2)*ab with fy
   have b3:0<h:=by positivity
   have fi:h<=x/2:=by nlinarith
   have f8:2<=x-h:=by linarith
   have fA:x-h<=x:=by linarith
   have f4:2<=x+h:=by linarith
   have fl:x+h<=2*x:=by linarith
   have fj:E (-c*J (Q (x-h)))<=ab^2:=by
     have bR:Lx/2<=Q (x-h):=by
       have h1:x/2<=x-h:=by linarith
       have h2:Q (x/2)<=Q (x-h):=d (by linarith) h1
       rw[Ď bd.ne' two_ne_zero]at h2
       have fB:2*Q 2<=Lx:=by
         have:=d (by norm_num:(0:D)<4) b2
         rw[show(4:D)=2^(2:ℕ) by norm_num,ë]at this
         simpa[Lx]using this
       linarith
     have fm:J Lx/2<=J (Q (x-h)):=by
       have b7:(J Lx/2)^2<=Q (x-h):=by
         rw[div_pow,Ğ f5.le];norm_num;linarith
       exact Ĥ b7
     have b6:ab^2=E (-(c/2)*J Lx):=by
       rw[eR,←i6];congr 1;dsimp only[c'];push_cast;ring
     rw[b6]
     apply Real.exp_le_exp.mpr
     nlinarith
   have fb:E (-c*J Lx)<=ab^2:=by
     have b6:ab^2=E (-(c/2)*J Lx):=by
       rw[eR,←i6];congr 1;dsimp only[c'];push_cast;ring
     rw[b6]
     apply Real.exp_le_exp.mpr
     nlinarith[ê Lx]
   have fk:E (-c*J (Q (x+h)))<=ab^2:=by
     have bR:Lx<=Q (x+h):=d bd (by linarith)
     have h1:E (-c*J (Q (x+h)))<=E (-c*J Lx):=by
       apply Real.exp_le_exp.mpr
       nlinarith[Ħ bR]
     exact h1.trans fb
   have fa:|aa (x-h)-(x-h)^2/2| <=C*x^2*ab^2:=by
     calc|aa (x-h)-(x-h)^2/2|
         <=C*(x-h)^2*E (-c*J (Q (x-h))):=b5 (x-h) f8
       _<=C*x^2*ab^2:=by
           have b7:(x-h)^2<=x^2:=by nlinarith
           gcongr
   have c0:|aa x-x^2/2| <=C*x^2*ab^2:=by
     calc|aa x-x^2/2|
         <=C*x^2*E (-c*J Lx):=b5 x f0
       _<=C*x^2*ab^2:=by gcongr
   have f9:|aa (x+h)-(x+h)^2/2| <=4*C*x^2*ab^2:=by
     calc|aa (x+h)-(x+h)^2/2|
         <=C*(x+h)^2*E (-c*J (Q (x+h))):=b5 (x+h) f4
       _<=C*(2*x)^2*ab^2:=by
           have b7:(x+h)^2<=(2*x)^2:=by nlinarith
           gcongr
       _=4*C*x^2*ab^2:=by ring
   have fo:=(cn bd.le b3.le).1
   have f3:=(cn (by linarith:0<=x-h) b3.le).2
   rw[sub_add_cancel]at f3
   rw[abs_le]
   constructor
   ·
     have h1:h*U x≥h*x-h^2/2+
         (aa x-x^2/2)-(aa (x-h)-(x-h)^2/2):=by
       linarith[show x^2/2-(x-h)^2/2=h*x-h^2/2 by ring]
     have h2:-(2*C*x^2*ab^2)<=
         (aa x-x^2/2)-(aa (x-h)-(x-h)^2/2):=by
       linarith[(abs_le.mp c0).1,(abs_le.mp fa).2]
     have h3:h*(U x-x)≥-h^2/2-2*C*x^2*ab^2:=by linarith
     have h4:-((1/4+4*C)*x*ab)<=U x-x:=by
       have fh:h*(-((1/4+4*C)*x*ab))=-h^2/2-2*C*x^2*ab^2:=by
         dsimp only[h];ring
       have:h*(-((1/4+4*C)*x*ab))<=h*(U x-x):=by linarith
       exact le_of_mul_le_mul_left this b3
     have fc:0<=C*x*ab:=by positivity
     dsimp only[b1]
     linarith
   ·
     have h1:h*U x<=h*x+h^2/2+
         (aa (x+h)-(x+h)^2/2)-(aa x-x^2/2):=by
       linarith[show(x+h)^2/2-x^2/2=h*x+h^2/2 by ring]
     have h2:(aa (x+h)-(x+h)^2/2)-(aa x-x^2/2)<=
         5*C*x^2*ab^2:=by
       linarith[(abs_le.mp f9).2,(abs_le.mp c0).1]
     have h3:h*(U x-x)<=h^2/2+5*C*x^2*ab^2:=by linarith
     have h4:U x-x<=(1/4+10*C)*x*ab:=by
       have fh:h*((1/4+10*C)*x*ab)=h^2/2+5*C*x^2*ab^2:=by
         dsimp only[h];ring
       have:h*(U x-x)<=h*((1/4+10*C)*x*ab):=by linarith
       exact le_of_mul_le_mul_left this b3
     have fc:0<=C*x*ab:=by positivity
     dsimp only[b1]
     linarith
 set aR:D:=7*E (c'*J (Q 4))
 set b4:D:=max b1 aR
 have f2:0<b4:=lt_of_lt_of_le f1 (le_max_left _ _)
 refine⟨c',f6,b4,f2,fun x f0=> ?_⟩
 by_cases b2:4<=x
 · exact(ff x b2).trans (by gcongr;exact le_max_left _ _)
 · push Not at b2
   have fu:U x<=6*x:=by
     rw[←ar.bw]
     exact aw.aQ (by linarith)
   have fv:0<=U x:=jf x
   have fe:|U x-x| <=7*x:=by
     rw[abs_le];constructor<;>linarith
   have ft:E (-c'*J (Q 4))<=E (-c'*J (Q x)):=by
     apply Real.exp_le_exp.mpr
     have fC:=Ħ (d (by linarith) b2.le)
     nlinarith
   have f7:aR*E (-c'*J (Q 4))=7:=by
     dsimp only[aR]
     rw[mul_assoc,←č]
     have:c'*J (Q 4)+-c'*J (Q 4)=0:=by ring
     rw[this,Ň,mul_one]
   calc|U x-x|
       <=7*x:=fe
     _=aR*x*E (-c'*J (Q 4)):=by rw[←f7];ring
     _<=aR*x*E (-c'*J (Q x)):=by gcongr
     _<=b4*x*E (-c'*J (Q x)):=by gcongr;exact le_max_right _ _
end a8.a9.aW
end
open Filter Real Asymptotics
open scoped Topology
namespace a8.a9.aW
theorem dU:
   ∃c:D,0<c/\∃C:D,0<C/\
     ∀x:D,2<=x->
       |t x-x| <=C*x*E (-c*J (Q x)):=by
 obtain⟨c,hc,C,hC,b7⟩:=cu
 set c':D:=min c (1/4)with f1
 have b4:0<c':=lt_min hc (by norm_num)
 have c0:c'<=c:=min_le_left _ _
 have bd:c'<=1/4:=min_le_right _ _
 refine⟨c',b4,C+8,by positivity,fun x hx=> ?_⟩
 have b1:0<x:=by linarith
 set Lx:D:=Q x with b3
 have aR:0<Lx:=v (by linarith)
 have f3:|t x-U x| <=2*J x*Lx:=by
   have h1:=j7 x
   have h2:=lC (by linarith:1<=x)
   rw[abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h1)]
   exact h2
 have eR:2*J x*Lx<=8*x*E (-c'*J Lx):=by
   have b2:J x=x*E (-(1/2)*Lx):=by
     have h1:J x=x^(1/2:D):=s x
     have h2:x^(1/2:D)=x*x^(-(1/2:D)):=by
       calc x^(1/2:D)=x^((1:D)+-(1/2:D)):=by norm_num
         _=x^(1:D)*x^(-(1/2:D)):=f b1 _ _
         _=x*x^(-(1/2:D)):=by rw[ı]
     rw[h1,h2,ū b1,←b3]
     congr 2;ring
   rw[b2]
   have b6:Lx*E (-(1/2)*Lx)<=4*E (-c'*J Lx):=by
     by_cases ab:1<=Lx
     · have f0:J Lx<=Lx:=by
         have:Lx<=Lx^2:=by nlinarith
         exact(Ħ this).trans_eq (Real.sqrt_sq aR.le)
       have b5:-(1/2)*Lx<=-(Lx/4)+(-c'*J Lx):=by nlinarith
       have h1:E (-(1/2)*Lx)<=E (-(Lx/4))*E (-c'*J Lx):=by
         rw[←č];exact Real.exp_le_exp.mpr b5
       have h2:(Lx/4)*E (-(Lx/4))<=1:=by
         rw[ij,←div_eq_mul_inv,div_le_one (Ô _)]
         linarith[ip (Lx/4)]
       calc Lx*E (-(1/2)*Lx)
           <=Lx*(E (-(Lx/4))*E (-c'*J Lx)):=
             i h1 aR.le
         _=4*((Lx/4)*E (-(Lx/4)))*E (-c'*J Lx):=by ring
         _<=4*1*E (-c'*J Lx):=by gcongr
         _=4*E (-c'*J Lx):=by ring
     · push Not at ab
       have bR:J Lx<=1:=by
         rw[←Real.sqrt_one];exact Ħ ab.le
       have h1:E (-(1/2)*Lx)<=1:=Real.exp_le_one_iff.mpr (by linarith)
       have h2:E (-(1/4:D))<=E (-c'*J Lx):=by
         apply Real.exp_le_exp.mpr;nlinarith[ê Lx]
       have h3:(1/4:D)<=E (-(1/4:D)):=by
         have:=ip (-(1/4:D));linarith
       calc Lx*E (-(1/2)*Lx)<=1*1:=mul_le_mul ab.le h1 (Ô _).le zero_le_one
         _=4*(1/4):=by norm_num
         _<=4*E (-c'*J Lx):=by linarith
   have:=i b6 (show 0<=2*x by linarith)
   linarith
 have f2:|U x-x| <=C*x*E (-c'*J Lx):=by
   refine(b7 x hx).trans ?_
   gcongr
 have f4:|t x-x| <=|t x-U x| +|U x-x| :=by
   simpa[sub_add_sub_cancel]using abs_add_le (t x-U x) (U x-x)
 linarith
end a8.a9.aW
namespace a8.cC
theorem eY:
   ∃c:D,0<c/\
     ∀s:A,1-c/Q (|s.im| +2)<= s.re->s≠1-> O s≠0:=
 a8.a9.ao.b0
theorem eK:
   ∃c:D,0<c/\∃C:D,0<C/\
     ∀x:D,2<=x->
       |U x-x| <=C*x*E (-c*J (Q x)):=
 a8.a9.aW.cu
theorem eC:
   ∃c:D,0<c/\∃C:D,0<C/\
     ∀x:D,2<=x->
       |t x-x| <=C*x*E (-c*J (Q x)):=
 a8.a9.aW.dU
theorem bV (f:D->D) {c C:D} (hc:0<c)
   (bd:∀x:D,2<=x->|f x| <=C*x*E (-c*J (Q x))) (A:D):
   f=o[H] fun x:D=>x/(log x)^A:=by
 have lim:=((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*A) c hc).comp
   (tendsto_sqrt_atTop.comp tendsto_log_atTop)).const_mul C
 rw[mul_zero]at lim
 apply isLittleO_iff.mpr
 intro ε hε
 filter_upwards[lim.eventually_lt_const hε,Â (2:D)]with x sm hx
 have xp:0<x:=by linarith
 have lp:0<log x:=v (by linarith)
 have pp:=ĭ lp A
 have power:(sqrt (log x))^(2*A)=(log x)^A:=by
   rw[s,←Ā lp.le]
   congr 1
   ring
 change C*((sqrt (log x))^(2*A)*exp (-c*sqrt (log x)))<ε at sm
 rw[power]at sm
 simp only[å,abs_of_pos (div_pos xp pp)]
 calc _<=C*x*exp (-c*sqrt (log x)):=bd x hx
   _<=ε*(x/(log x)^A):=by
     rw[←mul_div_assoc,le_div_iff₀ pp]
     nlinarith only[À sm.le xp.le]
theorem dY (A:D):
   (fun x:D=>t x-x)=o[H] fun x:D=>x/(log x)^A:=by
 obtain⟨c,hc,C,-,bd⟩:=eC
 exact bV _ hc bd A
theorem eZ (A:D):
   (fun x:D=>U x-x)=o[H] fun x:D=>x/(log x)^A:=by
 obtain⟨c,hc,C,-,bd⟩:=eK
 exact bV _ hc bd A
end a8.cC
namespace OMA.bI
open Filter Asymptotics
lemma ey
   (h:(fun x:D=>t x-x)=o[H] fun x:D=>x/(Q x)^(1:D)):
   (fun x:D=>((⌊x⌋₊.primeCounting:ℕ):D)-x/Q x)=O[H]
     fun x:D=>x/Q x^2:=by
 have h1:=š
 have h2:(fun x:D=>(t x-x)/Q x)=O[H]
     fun x:D=>x/Q x^2:=by
   have h3:(fun x:D=>(t x-x)/Q x)=O[H]
       fun x:D=>(x/(Q x)^(1:D))/Q x:=
     h.isBigO.mul (isBigO_refl (fun x:D=>(Q x)⁻¹) H)|>.congr
       (fun x=>(div_eq_mul_inv _ _).symm) (fun x=>(div_eq_mul_inv _ _).symm)
   refine h3.congr_right (fun x=> ?_)
   rw[ı,div_div,pow_two]
 refine(h1.add h2).congr_left (fun x=> ?_)
 ring
lemma final (hO:(fun x:D=>((⌊x⌋₊.primeCounting:ℕ):D)-x/Q x)=O[H]
     fun x:D=>x/Q x^2):
   ∃C:D,∀n:ℕ,3<=n->
   |(e n:D)-(n:D)/Q (n:D)| <=
     C*((n:D)/(Q (n:D))^2):=by
 obtain⟨C0,b2⟩:=hO.bound
 have hN:=(tendsto_natCast_atTop_atTop (R:=D)).eventually b2
 obtain⟨N0,b3⟩:=eventually_atTop.mp hN
 let a:ℕ->D:=fun n=>|(e n:D)-(n:D)/Q (n:D)|
 let b:ℕ->D:=fun n=>(n:D)/(Q (n:D))^2
 have ab:∀n,0<=b n:=fun n=>div_nonneg (Ï n) (sq_nonneg _)
 have aR:∀n:ℕ,3<=n->0<b n:=by
   intro n hn
   have b6:(1:D)<n:=by exact_mod_cast(by omega:1<n)
   have:0<Q (n:D):=v b6
   exact div_pos (by linarith) (pow_pos this 2)
 refine⟨|C0| +∑m∈P N0,a m/b m,fun n hn=> ?_⟩
 have b7:0<=∑m∈P N0,a m/b m:=
   ũ fun m _=>div_nonneg (abs_nonneg _) (ab m)
 change a n<=_*b n
 by_cases b5:n<N0
 · have bd:a n/b n<=∑m∈P N0,a m/b m:=
     ki (f:=fun m=>a m/b m)
       (fun m _=>div_nonneg (abs_nonneg _) (ab m)) (Finset.mem_range.mpr b5)
   have b4:=aR n hn
   calc a n=a n/b n*b n:=by field_simp
     _<=(|C0| +∑m∈P N0,a m/b m)*b n:=by
       apply À _ b4.le
       linarith[abs_nonneg C0]
 · have h:=b3 n (by omega)
   simp only[Į,å]at h
   have b1:|(n:D)/Q (n:D)^2| =b n:=abs_of_nonneg (ab n)
   rw[b1]at h
   calc a n<=C0*b n:=h
     _<=(|C0| +∑m∈P N0,a m/b m)*b n:=by
       apply À _ (ab n)
       linarith[le_abs_self C0]
end OMA.bI
theorem OMA.e3:OMA.aU.H2:=
 OMA.bI.final
   (OMA.bI.ey (a8.cC.dY 1))
theorem eW:OMA.aD.H3:=
 OMA.aU.main OMA.dZ OMA.e3
end
section
namespace OMA.cq
open Filter MeasureTheory Complex Set
open scoped Topology ArithmeticFunction.vonMangoldt Chebyshev Real Interval
private lemma e7
   (bd:X (fun x:D=>ψ x/x) H (𝓝 1)):
   OMA.aD.H4:=by
 have b4:X (fun x:D=>θ x/x) H (𝓝 1):=by
   obtain⟨C,hC⟩:=iw
   have b5:X (fun x:D=>(ψ x-θ x)/x) H (𝓝 0):=by
     have h0:X (fun x:D=>C/J x) H (𝓝 0):=by
       simpa using tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp kJ)
     refine squeeze_zero' ?_ ?_ h0
     · filter_upwards[ň (0:D)]with x hx
       exact div_nonneg (sub_nonneg.mpr (j7 x)) hx.le
     · filter_upwards[ň (0:D)]with x hx
       have eR:J x*J x=x:=õ hx.le
       calc(ψ x-θ x)/x<=(C*J x)/x:=
             Á (hC x) hx.le
         _=C/J x:=by
             have b6:J x≠0:=(Real.sqrt_pos.mpr hx).ne'
             field_simp[hx.ne',b6];rw[sq,eR]
   have b2:=bd.sub b5
   rw[sub_zero]at b2
   refine b2.congr' ?_
   filter_upwards[ň (0:D)]with x _
   ring
 have b1:=š
 have bR:X (fun n:ℕ=>
     ((e n:D)-θ (n:D)/Q (n:D))/((n:D)/Q (n:D)))
     H (𝓝 0):=by
   rw[lR]at b1
   obtain⟨C,hC⟩:=b1
   have f1:0<=C:=by
     obtain⟨x,hx⟩:=(hC.and (ň (2:D))).exists
     have f0:0<‖x/Q x^2‖ :=by
       have hl:0<Q x:=v (by linarith[hx.2])
       have f2:0<x:=by linarith[hx.2]
       rw[norm_pos_iff];positivity
     have:=hx.1
     nlinarith[norm_nonneg ((e ⌊x⌋₊:D)-θ x/Q x)]
   have b7:X (fun n:ℕ=>C/Q (n:D)) H (𝓝 0):=
     by simpa using tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
   refine squeeze_zero_norm' ?_ b7
   filter_upwards[tendsto_natCast_atTop_atTop.eventually hC,Â 3]with n hn c0
   have ab:(0:D)<(n:D):=by positivity
   have aR:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
   rw[Į]at hn
   rw[norm_div,Æ (div_nonneg ab.le aR.le)]
   have h1:‖(e n:D)-θ (n:D)/Q (n:D)‖ <=C*((n:D)/Q (n:D)^2):=by
     rwa[Æ (div_nonneg ab.le (sq_nonneg _))]at hn
   calc‖(e n:D)-θ (n:D)/Q (n:D)‖ /((n:D)/Q (n:D))
       <=(C*((n:D)/Q (n:D)^2))/((n:D)/Q (n:D)):=
         Á h1 (by positivity)
     _=C/Q (n:D):=by field_simp[ab.ne',aR.ne']
 have b3:X (fun n:ℕ=>θ (n:D)/(n:D)) H (𝓝 1):=
   b4.comp tendsto_natCast_atTop_atTop
 have hsum:=b3.add bR
 rw[add_zero]at hsum
 refine hsum.congr' ?_
 filter_upwards[Â 3]with n c0
 have ab:(0:D)<(n:D):=by positivity
 have aR:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
 field_simp[ab.ne',aR.ne'];ring
private lemma bJ:∃B:D,0<B/\∀x:D,0<=x->ψ x<=B*x:=by
 obtain⟨C,hC⟩:=iw
 refine⟨Q 4+max C 0+1,by positivity,fun x hx=> ?_⟩
 by_cases ab:x<1
 · have h0:ψ x=0:=by
     unfold U
     have aR:⌊x⌋₊=0:=Nat.floor_eq_zero.mpr ab
     rw[aR];simp
   rw[h0];positivity
 · push Not at ab
   have b1:J x<=x:=by
     rw[Real.sqrt_le_left hx];nlinarith
   have h1:=lj hx
   have h2:=hC x
   have h3:C*J x<= max C 0*x:=
     calc C*J x<= max C 0*J x:=
           À (le_max_left _ _) (ê _)
       _<= max C 0*x:=i b1 (le_max_right _ _)
   nlinarith
private lemma cZ {L:D}
   (hL:X (fun T:D=>∫t in(0:D)..T,(ψ (E t)*E (-t)-1)) H (𝓝 L)):
   X (fun x:D=>ψ x/x) H (𝓝 1):=by
 have b3:Monotone fun t:D=>ψ (E t):=
   Chebyshev.psi_mono.comp jE
 have hint:∀a b:D,IntervalIntegrable (fun t=>ψ (E t)*E (-t)-1) volume a b:=by
   intro a b
   have h1:IntervalIntegrable (fun t=>ψ (E t)) volume a b:=b3.intervalIntegrable
   have h2:IntervalIntegrable (fun t=>ψ (E t)*E (-t)) volume a b:=
     h1.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn
   exact h2.sub intervalIntegrable_const
 have f6:∀δ>0,∃ab:D,∀a b:D,ab<=a->a<=b->
     |∫t in a..b,(ψ (E t)*E (-t)-1)| <δ:=by
   intro δ fo
   rw[ia]at hL
   obtain⟨ab,aR⟩:=hL (δ/2) (by linarith)
   refine⟨max ab 0,fun a b ha hab=> ?_⟩
   have f0:ab<=a:=(le_max_left _ _).trans ha
   have fh:ab<=b:=f0.trans hab
   have f9:(∫t in a..b,(ψ (E t)*E (-t)-1))=
       (∫t in(0:D)..b,(ψ (E t)*E (-t)-1))-
       (∫t in(0:D)..a,(ψ (E t)*E (-t)-1)):=by
     have:=Ñ (hint 0 a) (hint a b)
     linarith
   rw[f9]
   have f2:=aR a f0
   have f3:=aR b fh
   rw[j2]at f2 f3
   calc|(∫t in(0:D)..b,_)-(∫t in(0:D)..a,_)|
       =|((∫t in(0:D)..b,_)-L)-((∫t in(0:D)..a,_)-L)| :=by ring_nf
     _<=|(∫t in(0:D)..b,_)-L| +|(∫t in(0:D)..a,_)-L| :=abs_sub _ _
     _<δ/2+δ/2:=add_lt_add f3 f2
     _=δ:=by ring
 rw[ia]
 intro ε hε
 set η:D:=min ε (1/2)
 have hη:0<η:=lt_min hε (by norm_num)
 have fm:η<=ε:=min_le_left _ _
 have fj:η<=1/2:=min_le_right _ _
 set c₁:D:=η-Q (1+η)
 have fc:0<c₁:=by
   dsimp [c₁]
   have h:=jx (by linarith:(0:D)<1+η) (by linarith)
   linarith
 set c₂:D:=-Q (1-η)-η
 have fe:0<c₂:=by
   dsimp [c₂]
   have h:=jx (by linarith:(0:D)<1-η) (by linarith)
   linarith
 obtain⟨ab,aR⟩:=f6 (min c₁ c₂) (lt_min fc fe)
 refine⟨E (max ab 0+1),fun x hx=> ?_⟩
 rw[j2]
 have b4:0<x:=lt_of_lt_of_le (Ô _) hx
 set u:=Q x
 have f5:E u=x:=j3 b4
 have hu:max ab 0+1<=u:=by
   rw[←Ź (max ab 0+1)]
   exact d (Ô _) hx
 have fa:ab<=u:=by linarith[le_max_left ab 0]
 have fb:ab<=u+Q (1-η):=by
   have h1:Q (1/2:D)<=Q (1-η):=
     d (by norm_num) (by linarith)
   have h2:(-1:D)<=Q (1/2:D):=by
     rw[Ŗ (by norm_num)]
     have h3:(2:D)<=E 1:=by linarith[ip (1:D)]
     rw[ij,one_div]
     exact inv_anti₀ (by norm_num) h3
   linarith[le_max_left ab 0]
 rw[abs_lt]
 constructor
 ·
   by_contra hle;push Not at hle
   have f8:ψ (E u)<=(1-η)*E u:=by
     rw[f5];exact(div_le_iff₀ b4).mp (by linarith)
   set a:=u+Q (1-η)
   have f1:a<=u:=by
     have:Q (1-η)<=0:=ls (by linarith) (by linarith)
     linarith
   have fl:(∫t in a..u,(ψ (E t)*E (-t)-1))<=-c₂:=by
     have eR:∀t∈ğ a u,
         ψ (E t)*E (-t)-1<=(1-η)*E (u-t)-1:=by
       intro t ht
       have hm:=b3 ht.2
       have hmul:ψ (E t)*E (-t)<=((1-η)*E u)*E (-t):=
         À (hm.trans f8) (Ô _).le
       rw[mul_assoc,←č,←sub_eq_add_neg]at hmul
       linarith
     have b1:IntervalIntegrable (fun t=>(1-η)*E (u-t)-1) volume a u:=
       (((Real.continuous_exp.comp (continuous_const.sub continuous_id)).const_mul _).sub
         continuous_const).intervalIntegrable a u
     have h1:=Ą f1 (hint a u) b1 eR
     have h2:(∫t in a..u,((1-η)*E (u-t)-1))=-c₂:=by
       have b2:∀t∈Z a u,
           HasDerivAt (fun t=>-(1-η)*E (u-t)-t)
             ((1-η)*E (u-t)-1) t:=by
         intro t _
         have b6:HasDerivAt (fun t:D=>u-t) (-1) t:=
           (hasDerivAt_id t).const_sub u
         have b7:=(iq (u-t)).comp t b6
         have bd:HasDerivAt (fun t:D=>-(1-η)*E (u-t)-t)
             (-(1-η)*(E (u-t)*(-1))-1) t:=
           (b7.const_mul (-(1-η))).sub (hasDerivAt_id t)
         convert bd using 1;ring
       rw[Å b2 b1]
       have b5:E (u-a)=(1-η)⁻¹:=by
         have:u-a=-Q (1-η):=by dsimp [a];ring
         rw[this,ij,j3 (by linarith)]
       rw[sub_self,Ň,b5]
       have c0:(1-η)≠0:=by linarith
       dsimp [a,c₂]
       field_simp[c0];ring
     linarith
   have bR:=aR a u fb f1
   have ff:-(∫t in a..u,(ψ (E t)*E (-t)-1))< min c₁ c₂:=
     (neg_le_abs _).trans_lt bR
   linarith[min_le_right c₁ c₂]
 ·
   by_contra fi;push Not at fi
   have f7:(1+η)*E u<=ψ (E u):=by
     rw[f5];exact(le_div_iff₀ b4).mp (by linarith)
   set b:=u+Q (1+η)
   have f4:u<=b:=by
     have:0<=Q (1+η):=î (by linarith)
     linarith
   have fk:c₁<=∫t in u..b,(ψ (E t)*E (-t)-1):=by
     have eR:∀t∈ğ u b,
         (1+η)*E (u-t)-1<=ψ (E t)*E (-t)-1:=by
       intro t ht
       have hm:=b3 ht.1
       have hmul:((1+η)*E u)*E (-t)<=ψ (E t)*E (-t):=
         À (f7.trans hm) (Ô _).le
       rw[mul_assoc,←č,←sub_eq_add_neg]at hmul
       linarith
     have b1:IntervalIntegrable (fun t=>(1+η)*E (u-t)-1) volume u b:=
       (((Real.continuous_exp.comp (continuous_const.sub continuous_id)).const_mul _).sub
         continuous_const).intervalIntegrable u b
     have h1:=Ą f4 b1 (hint u b) eR
     have h2:(∫t in u..b,((1+η)*E (u-t)-1))=c₁:=by
       have b2:∀t∈Z u b,
           HasDerivAt (fun t=>-(1+η)*E (u-t)-t)
             ((1+η)*E (u-t)-1) t:=by
         intro t _
         have b6:HasDerivAt (fun t:D=>u-t) (-1) t:=
           (hasDerivAt_id t).const_sub u
         have b7:=(iq (u-t)).comp t b6
         have bd:HasDerivAt (fun t:D=>-(1+η)*E (u-t)-t)
             (-(1+η)*(E (u-t)*(-1))-1) t:=
           (b7.const_mul (-(1+η))).sub (hasDerivAt_id t)
         convert bd using 1;ring
       rw[Å b2 b1]
       have b5:E (u-b)=(1+η)⁻¹:=by
         have:u-b=-Q (1+η):=by dsimp [b];ring
         rw[this,ij,j3 (by linarith)]
       rw[sub_self,Ň,b5]
       have c0:(1+η)≠0:=by linarith
       dsimp [b,c₁]
       field_simp[c0];ring
     linarith
   have bR:=aR u b fa f4
   have ff:(∫t in u..b,(ψ (E t)*E (-t)-1))< min c₁ c₂:=
     (le_abs_self _).trans_lt bR
   linarith[min_le_left c₁ c₂]
private lemma eb {a b R:D} (ha:a<0) (hb:0<b) (hR:0<R):
   (∫x:D in a..b,((x:A)+(-R:D)*I)⁻¹)-
   (∫x:D in a..b,((x:A)+(R:D)*I)⁻¹)+
   I•(∫y:D in(-R)..R,((b:A)+(y:A)*I)⁻¹)-
   I•(∫y:D in(-R)..R,((a:A)+(y:A)*I)⁻¹)=2*L*I:=by
 have b4:∀(k:D),k≠0->
     (∫x:D in a..b,((x:A)+(k:A)*I)⁻¹)=
       (((1/2:D)*Q (b^2+k^2)-(1/2:D)*Q (a^2+k^2):D):A)-
       (((C (b/k)-C (a/k):D):A)*I):=by
   intro k hk
   have hF:∀x:D,HasDerivAt
       (fun x:D=>(((1/2:D)*Q (x^2+k^2):D):A)-
         ((C (x/k):D):A)*I)
       (((x:A)+(k:A)*I)⁻¹) x:=by
     intro x
     have aR:0<x^2+k^2:=by positivity
     have b2:HasDerivAt (fun x:D=>(1/2:D)*Q (x^2+k^2))
         (x/(x^2+k^2)) x:=by
       have h1:HasDerivAt (fun x:D=>x^2+k^2) (2*x) x:=by
         simpa using(hasDerivAt_pow 2 x).add_const (k^2)
       exact((h1.log aR.ne').const_mul (1/2:D)).congr_deriv (by ring)
     have b3:HasDerivAt (fun x:D=>C (x/k)) (k/(x^2+k^2)) x:=by
       have h1:HasDerivAt (fun x:D=>x/k) (1/k) x:=by
         simpa using(hasDerivAt_id x).div_const k
       refine((j8 (x/k)).comp x h1).congr_deriv ?_
       have ab:1+(x/k)^2≠0:=by positivity
       field_simp[hk,aR.ne',ab];ring
     have hd:HasDerivAt (fun x:D=>(((1/2:D)*Q (x^2+k^2):D):A)-
         ((C (x/k):D):A)*I)
         (((x/(x^2+k^2):D):A)-((k/(x^2+k^2):D):A)*I) x:=
       (b2.ofReal_comp).sub ((b3.ofReal_comp).mul_const I)
     refine hd.congr_deriv ?_
     have ab:(x:A)^2+(k:A)^2≠0:=by exact_mod_cast aR.ne'
     apply eq_inv_of_mul_eq_one_right
     push_cast
     field_simp[ab]
     ring_nf;rw[kn];ring
   have b1:Continuous fun x:D=>((x:A)+(k:A)*I)⁻¹:=by
     refine continuous_iff_continuousAt.mpr fun x=>ContinuousAt.inv₀ (by fun_prop) ?_
     intro h;have:=congr_arg n h;simp at this;exact hk this
   rw[Å (fun x _=>hF x) (b1.intervalIntegrable a b)]
   push_cast;ring
 have b5:∀(c:D),c≠0->
     (∫y:D in(-R)..R,((c:A)+(y:A)*I)⁻¹)=
       ((2*C (R/c):D):A):=by
   intro c hc
   have hF:∀y:D,HasDerivAt
       (fun y:D=>((C (y/c):D):A)-
         (((1/2:D)*Q (c^2+y^2):D):A)*I)
       (((c:A)+(y:A)*I)⁻¹) y:=by
     intro y
     have aR:0<c^2+y^2:=by positivity
     have b2:HasDerivAt (fun y:D=>C (y/c)) (c/(c^2+y^2)) y:=by
       have h1:HasDerivAt (fun y:D=>y/c) (1/c) y:=by
         simpa using(hasDerivAt_id y).div_const c
       refine((j8 (y/c)).comp y h1).congr_deriv ?_
       have ab:1+(y/c)^2≠0:=by positivity
       field_simp[hc,aR.ne',ab]
     have b3:HasDerivAt (fun y:D=>(1/2:D)*Q (c^2+y^2))
         (y/(c^2+y^2)) y:=by
       have h1:HasDerivAt (fun y:D=>c^2+y^2) (2*y) y:=by
         simpa using(hasDerivAt_pow 2 y).const_add (c^2)
       exact((h1.log aR.ne').const_mul (1/2:D)).congr_deriv (by ring)
     have hd:HasDerivAt (fun y:D=>((C (y/c):D):A)-
         (((1/2:D)*Q (c^2+y^2):D):A)*I)
         (((c/(c^2+y^2):D):A)-((y/(c^2+y^2):D):A)*I) y:=
       (b2.ofReal_comp).sub ((b3.ofReal_comp).mul_const I)
     refine hd.congr_deriv ?_
     have ab:(c:A)^2+(y:A)^2≠0:=by exact_mod_cast aR.ne'
     apply eq_inv_of_mul_eq_one_right
     push_cast
     field_simp[ab]
     ring_nf;rw[kn];ring
   have b1:Continuous fun y:D=>((c:A)+(y:A)*I)⁻¹:=by
     refine continuous_iff_continuousAt.mpr fun y=>ContinuousAt.inv₀ (by fun_prop) ?_
     intro h;have:=congr_arg j h;simp at this;exact hc this
   rw[Å (fun y _=>hF y) (b1.intervalIntegrable (-R) R)]
   have f0:(-R)^2=R^2:=by ring
   have b6:C ((-R)/c)=-C (R/c):=by
     rw[neg_div,ţ]
   rw[f0,b6]
   push_cast;ring
 have h1:=b4 (-R) (neg_ne_zero.mpr hR.ne')
 have h2:=b4 R hR.ne'
 have h3:=b5 b hb.ne'
 have h4:=b5 a ha.ne
 have f2:(∫x:D in a..b,((x:A)+(-R:D)*I)⁻¹)=
     (((1/2:D)*Q (b^2+(-R)^2)-(1/2:D)*Q (a^2+(-R)^2):D):A)-
     (((C (b/(-R))-C (a/(-R)):D):A)*I):=by
   simpa[ofReal_neg]using h1
 simp only[smul_eq_mul]
 rw[f2,h2,h3,h4]
 have f1:(-R)^2=R^2:=by ring
 rw[f1]
 have f3:C (b/R)+C (R/b)=L/2:=by
   have:=ź (div_pos hb hR)
   rw[inv_div]at this;linarith
 have f4:C ((-a)/R)+C (R/(-a))=L/2:=by
   have:=ź (div_pos (neg_pos.mpr ha) hR)
   rw[inv_div]at this;linarith
 have c0:C (b/(-R))=-C (b/R):=by rw[div_neg,ţ]
 have b7:C (a/(-R))=C ((-a)/R):=by rw[div_neg,←neg_div]
 have bd:C (a/R)=-C ((-a)/R):=by
   have:a/R=-((-a)/R):=by ring
   rw[this,ţ]
 have bR:C (R/a)=-C (R/(-a)):=by
   have:R/a=-(R/(-a)):=by ring
   rw[this,ţ]
 rw[c0,b7,bd,bR]
 have eR:(2*C (b/R)+2*C ((-a)/R)+
     2*C (R/b)+2*C (R/(-a)))=2*L:=by linarith
 have hcast:((2*C (b/R)+2*C ((-a)/R)+
     2*C (R/b)+2*C (R/(-a)):D):A)=(2*L:A):=by
   exact_mod_cast eR
 calc _=((2*C (b/R)+2*C ((-a)/R)+
       2*C (R/b)+2*C (R/(-a)):D):A)*I:=by push_cast;ring
   _=2*L*I:=by rw[hcast]
private lemma dN {a b R:D} (ha:a<0) (hb:0<b) (hR:0<R)
   {H:A->A} (hH:Î A H ([[a,b]]×ℂ [[-R,R]])):
   (∫x:D in a..b,H (x+(-R:D)*I)/(x+(-R:D)*I))-
   (∫x:D in a..b,H (x+(R:D)*I)/(x+(R:D)*I))+
   I•(∫y:D in(-R)..R,H (b+y*I)/(b+y*I))-
   I•(∫y:D in(-R)..R,H (a+y*I)/(a+y*I))=2*L*I*H 0:=by
 let S:Set A:=[[a,b]]×ℂ [[-R,R]]
 have bR:(0:A)∈interior S:=by
   have b5:IsOpen (Ioo a b×ℂ Ioo (-R) R):=isOpen_Ioo.reProdIm isOpen_Ioo
   have b7:Ioo a b×ℂ Ioo (-R) R⊆S:=by
     intro z hz
     exact⟨Ioo_subset_Icc_self (by simpa[min_eq_left (by linarith:a<=b),max_eq_right (by linarith:a<=b)]using hz.1),
       Ioo_subset_Icc_self (by simpa[min_eq_left (by linarith:-R<=R),max_eq_right (by linarith:-R<=R)]using hz.2)⟩
   exact interior_maximal b7 b5 ⟨⟨ha,hb⟩,⟨neg_lt_zero.mpr hR,hR⟩⟩
 have b2:S∈𝓝 (0:A):=mem_interior_iff_mem_nhds.mp bR
 have b1:Î A (dslope H 0) S:=
   (ō b2).mpr hH
 have hzero:=ĕ (dslope H 0)
   ((a:A)+(-R:D)*I) ((b:A)+(R:D)*I) (by
     simpa[Ō,iT,Ĕ,Ŵ]using b1)
 simp only[Ō,iT,é,be,
   Ĕ,Ŵ,j5,j6,mul_zero,mul_one,
   sub_zero,add_zero,zero_add]at hzero
 have aR:∀z:A,z≠0->H z/z=dslope H 0 z+H 0*z⁻¹:=by
   intro z hz
   rw[dslope_of_ne _ hz,slope_def_field,sub_zero,div_eq_mul_inv]
   ring
 have ab:ContinuousOn (dslope H 0) S:=b1.continuousOn
 have b6:(∫x:D in a..b,H (x+(-R:D)*I)/(x+(-R:D)*I))=
     (∫x:D in a..b,dslope H 0 (x+(-R:D)*I))+
     H 0*(∫x:D in a..b,((x:A)+(-R:D)*I)⁻¹):=by
   have h1:∀x∈Z a b,H (x+(-R:D)*I)/(x+(-R:D)*I)=
       dslope H 0 (x+(-R:D)*I)+H 0*((x:A)+(-R:D)*I)⁻¹:=fun x _=>
     aR _ (fun h=>by have:=congr_arg n h;simp at this;linarith)
   rw[Ò h1,ç,
       Ç]
   · exact(ab.comp (ñ (by fun_prop)) fun x hx=>
       ⟨by simpa using hx,by simp⟩).intervalIntegrable
   · exact((continuous_iff_continuousAt.mpr fun x=>ContinuousAt.inv₀ (by fun_prop)
       (fun h=>by have:=congr_arg n h;simp at this;linarith)).const_mul _).intervalIntegrable a b
 have bd:(∫x:D in a..b,H (x+(R:D)*I)/(x+(R:D)*I))=
     (∫x:D in a..b,dslope H 0 (x+(R:D)*I))+
     H 0*(∫x:D in a..b,((x:A)+(R:D)*I)⁻¹):=by
   have h1:∀x∈Z a b,H (x+(R:D)*I)/(x+(R:D)*I)=
       dslope H 0 (x+(R:D)*I)+H 0*((x:A)+(R:D)*I)⁻¹:=fun x _=>
     aR _ (fun h=>by have:=congr_arg n h;simp at this;linarith)
   rw[Ò h1,ç,
       Ç]
   · exact(ab.comp (ñ (by fun_prop)) fun x hx=>
       ⟨by simpa using hx,by simp⟩).intervalIntegrable
   · exact((continuous_iff_continuousAt.mpr fun x=>ContinuousAt.inv₀ (by fun_prop)
       (fun h=>by have:=congr_arg n h;simp at this;linarith)).const_mul _).intervalIntegrable a b
 have b3:(∫y:D in(-R)..R,H (b+y*I)/(b+y*I))=
     (∫y:D in(-R)..R,dslope H 0 (b+y*I))+
     H 0*(∫y:D in(-R)..R,((b:A)+(y:A)*I)⁻¹):=by
   have h1:∀y∈Z (-R) R,H (b+y*I)/(b+y*I)=
       dslope H 0 (b+y*I)+H 0*((b:A)+(y:A)*I)⁻¹:=fun y _=>
     aR _ (fun h=>by have:=congr_arg j h;simp at this;linarith)
   rw[Ò h1,ç,
       Ç]
   · exact(ab.comp (ñ (by fun_prop)) fun y hy=>
       ⟨by simp,by simpa using hy⟩).intervalIntegrable
   · exact((continuous_iff_continuousAt.mpr fun y=>ContinuousAt.inv₀ (by fun_prop)
       (fun h=>by have:=congr_arg j h;simp at this;linarith)).const_mul _).intervalIntegrable (-R) R
 have b4:(∫y:D in(-R)..R,H (a+y*I)/(a+y*I))=
     (∫y:D in(-R)..R,dslope H 0 (a+y*I))+
     H 0*(∫y:D in(-R)..R,((a:A)+(y:A)*I)⁻¹):=by
   have h1:∀y∈Z (-R) R,H (a+y*I)/(a+y*I)=
       dslope H 0 (a+y*I)+H 0*((a:A)+(y:A)*I)⁻¹:=fun y _=>
     aR _ (fun h=>by have:=congr_arg j h;simp at this;linarith)
   rw[Ò h1,ç,
       Ç]
   · exact(ab.comp (ñ (by fun_prop)) fun y hy=>
       ⟨by simp,by simpa using hy⟩).intervalIntegrable
   · exact((continuous_iff_continuousAt.mpr fun y=>ContinuousAt.inv₀ (by fun_prop)
       (fun h=>by have:=congr_arg j h;simp at this;linarith)).const_mul _).intervalIntegrable (-R) R
 rw[b6,bd,b3,b4]
 have hinv:=eb ha hb hR
 simp only[smul_eq_mul]at hzero hinv⊢
 calc _=((∫x:D in a..b,dslope H 0 (x+(-R:D)*I))-
       (∫x:D in a..b,dslope H 0 (x+(R:D)*I))+
       I*(∫y:D in(-R)..R,dslope H 0 (b+y*I))-
       I*(∫y:D in(-R)..R,dslope H 0 (a+y*I)))+
     H 0*((∫x:D in a..b,((x:A)+(-R:D)*I)⁻¹)-
       (∫x:D in a..b,((x:A)+(R:D)*I)⁻¹)+
       I*(∫y:D in(-R)..R,((b:A)+(y:A)*I)⁻¹)-
       I*(∫y:D in(-R)..R,((a:A)+(y:A)*I)⁻¹)):=by ring
   _=0+H 0*(2*L*I):=by rw[hzero,hinv]
   _=2*L*I*H 0:=by ring
private lemma dy {f:D->D} {B:D} (hB:0<=B)
   (b2:Ĩ f volume) (b1:∀t≥0,|f t| <=B)
   (T:D) (hT:0<=T) (z:A):
   HasDerivAt (fun w:A=>∫t in(0:D)..T,(f t:A)*q (-w*t))
     (∫t in(0:D)..T,(f t:A)*(-(t:A))*q (-z*t)) z:=by
 have h:=ĵ (μ:=volume)
   (ħ z zero_lt_one)
   (F:=fun w t=>(f t:A)*q (-w*t))
   (F':=fun w t=>(f t:A)*(-(t:A))*q (-w*t))
   (bound:=fun _=>B*T*E ((‖z‖ +1)*T))
   (a:=0) (b:=T)
 have ab:Ĩ (fun t:D=>(f t:A)) volume:=
   Complex.continuous_ofReal.comp_aestronglyMeasurable b2
 apply(h ?_ ?_ ?_ ?_ ?_ ?_).2
 · exact Eventually.of_forall fun w=>
     (ab.mono_measure Measure.restrict_le_self).mul
       (Č (by fun_prop))
 · refine(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ?_
   refine Integrable.mono' (kL (C:=B*E (‖z‖ *T)) (hs:=measure_Ioc_lt_top.ne))
     ((ab.mono_measure Measure.restrict_le_self).mul
       (Č (by fun_prop))) ?_
   filter_upwards[Œ measurableSet_Ioc]with t ht
   rw[norm_mul,È,å,ð]
   have aR:(-z*(t:A)).re<=‖z‖ *T:=by
     have:(-z*(t:A)).re=-z.re*t:=by simp
     rw[this]
     calc-z.re*t<=|z.re| *t:=À (neg_le_abs _) ht.1.le
       _<=‖z‖ *T:=mul_le_mul (k z) ht.2 ht.1.le (norm_nonneg _)
   exact mul_le_mul (b1 t ht.1.le) (Real.exp_le_exp.mpr aR) (Ô _).le hB
 · exact((ab.mono_measure Measure.restrict_le_self).mul
     (Č (by fun_prop))).mul
     (Č (by fun_prop))
 · filter_upwards with t ht
   rw[Ŝ hT]at ht
   intro w hw
   rw[ú,dist_eq_norm]at hw
   have b3:‖w‖ <=‖z‖ +1:=by
     have:=norm_sub_norm_le w z;linarith
   rw[norm_mul,norm_mul,È,å,norm_neg,
       È,Æ ht.1.le,ð]
   have aR:(-w*(t:A)).re<=(‖z‖ +1)*T:=by
     have:(-w*(t:A)).re=-w.re*t:=by simp
     rw[this]
     calc-w.re*t<=|w.re| *t:=À (neg_le_abs _) ht.1.le
       _<=‖w‖ *T:=mul_le_mul (k w) ht.2 ht.1.le (norm_nonneg _)
       _<=(‖z‖ +1)*T:=À b3 hT
   exact mul_le_mul (mul_le_mul (b1 t ht.1.le) ht.2 ht.1.le hB)
     (Real.exp_le_exp.mpr aR) (Ô _).le (by positivity)
 · exact intervalIntegrable_const
 · filter_upwards with t _
   intro w _
   have h1:HasDerivAt (fun w:A=>-w*(t:A)) (-(t:A)) w:=by
     simpa using((hasDerivAt_id w).neg).mul_const (t:A)
   have h2:=(lS (-w*(t:A))).comp w h1
   have h3:=h2.const_mul (f t:A)
   exact h3.congr_deriv (by ring)
private lemma ef {f:D->D} {B:D} (hB:0<B)
   (fA:Ĩ f volume) (f2:∀t≥0,|f t| <=B)
   {g:A->A} {U:Set A} (fY:IsOpen U) (fB:{z:A | 0<=z.re}⊆U)
   (fZ:Î A g U)
   (g1:∀z:A,0<z.re-> g z=∫t in u (0:D),(f t:A)*q (-z*t)):
   X (fun T:D=>∫t in(0:D)..T,(f t:A)) H (𝓝 (g 0)):=by
 let gT (T:D) (z:A):A:=∫t in(0:D)..T,(f t:A)*q (-z*t)
 have fb:∀T≥0,Differentiable A (gT T):=fun T hT z=>
   (dy hB.le fA f2 T hT z).differentiableAt
 have fW:∀T:D,gT T 0=∫t in(0:D)..T,(f t:A):=fun T=>by
   simp[gT]
 have ft:∀T≥0,∀z:A,0<z.re->
     ‖(g z-gT T z)*q (z*T)‖ <=B/z.re:=by
   intro T hT z hz
   have fy:ò (fun t:D=>(f t:A)*q (-z*t)) (u 0) volume:=by
     refine Integrable.mono' ((integrableOn_exp_mul_Ioi (show-z.re<0 by linarith) 0).const_mul B)
       (((Complex.continuous_ofReal.comp_aestronglyMeasurable fA).mono_measure Measure.restrict_le_self).mul
         (Č (by fun_prop))) ?_
     filter_upwards[Œ measurableSet_Ioi]with t ht
     rw[norm_mul,È,å,ð]
     have ab:(-z*(t:A)).re=-z.re*t:=by simp
     rw[ab]
     exact À (f2 t ht.le) (Ô _).le
   have g3:g z-gT T z=∫t in u T,(f t:A)*q (-z*t):=by
     rw[g1 z hz]
     dsimp [gT]
     rw[iU hT]
     have g6:u (0:D)=Set.Ioc 0 T∪u T:=(Set.Ioc_union_Ioi_eq_Ioi hT).symm
     rw[g6,cl (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
         (fy.mono_set (Set.Ioc_subset_Ioi_self)) (fy.mono_set (Set.Ioi_subset_Ioi hT))]
     ring
   rw[norm_mul,g3,ð]
   have fj:(z*(T:A)).re=z.re*T:=by simp
   rw[fj]
   have gh:‖∫t in u T,(f t:A)*q (-z*t)‖ <=B*E (-z.re*T)/z.re:=by
     have fX:ò (fun t:D=>B*E (-z.re*t)) (u T) volume:=
       (integrableOn_exp_mul_Ioi (show-z.re<0 by linarith) T).const_mul B
     have h1:‖∫t in u T,(f t:A)*q (-z*t)‖ <=
         ∫t in u T,B*E (-z.re*t):=by
       refine(Ņ _).trans (jX ?_ fX ?_)
       · exact Eventually.of_forall fun _=>norm_nonneg _
       · filter_upwards[Œ measurableSet_Ioi]with t ht
         rw[norm_mul,È,å,ð]
         have ab:(-z*(t:A)).re=-z.re*t:=by simp
         rw[ab]
         exact À (f2 t (hT.trans ht.le)) (Ô _).le
     have h2:(∫t in u T,B*E (-z.re*t))=B*E (-z.re*T)/z.re:=by
       rw[ī,integral_exp_mul_Ioi (show-z.re<0 by linarith) T]
       ring
     linarith
   calc‖∫t in u T,(f t:A)*q (-z*t)‖ *E (z.re*T)
       <=(B*E (-z.re*T)/z.re)*E (z.re*T):=
         À gh (Ô _).le
     _=B/z.re:=by
         rw[div_mul_eq_mul_div,mul_assoc,←č]
         have:-z.re*T+z.re*T=0:=by ring
         rw[this,Ň,mul_one]
 have fv:∀T≥0,∀z:A,z.re<0->
     ‖gT T z*q (z*T)‖ <=B/(-z.re):=by
   intro T hT z hz
   rw[norm_mul,ð]
   have fj:(z*(T:A)).re=z.re*T:=by simp
   rw[fj]
   have g0:‖gT T z‖ <=B*E (-z.re*T)/(-z.re):=by
     dsimp [gT]
     have h1:‖∫t in(0:D)..T,(f t:A)*q (-z*t)‖ <=
         ∫t in(0:D)..T,B*E (-z.re*t):=by
       refine ß hT ?_
         (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul B).intervalIntegrable 0 T)
       filter_upwards with t ht
       rw[norm_mul,È,å,ð]
       have ab:(-z*(t:A)).re=-z.re*t:=by simp
       rw[ab]
       exact À (f2 t ht.1.le) (Ô _).le
     have h2:(∫t in(0:D)..T,B*E (-z.re*t))=
         B*(E (-z.re*T)-1)/(-z.re):=by
       have fi:∀t∈Z 0 T,
           HasDerivAt (fun t=>B*E (-z.re*t)/(-z.re)) (B*E (-z.re*t)) t:=by
         intro t _
         have fl:HasDerivAt (fun t=>-z.re*t) (-z.re) t:=by
           simpa using(hasDerivAt_id t).const_mul (-z.re)
         have fm:=(((iq (-z.re*t)).comp t fl).const_mul B).div_const (-z.re)
         refine fm.congr_deriv ?_
         have gv:-z.re≠0:=by linarith
         have gn:z.re≠0:=by linarith
         field_simp[gv,gn]
       rw[Å fi
         (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul B).intervalIntegrable 0 T)]
       simp only[mul_zero,Ň];ring
     have h3:B*(E (-z.re*T)-1)/(-z.re)<=B*E (-z.re*T)/(-z.re):=by
       apply Á _ (by linarith)
       nlinarith
     linarith
   calc‖gT T z‖ *E (z.re*T)
       <=(B*E (-z.re*T)/(-z.re))*E (z.re*T):=
         À g0 (Ô _).le
     _=B/(-z.re):=by
         rw[div_mul_eq_mul_div,mul_assoc,←č]
         have:-z.re*T+z.re*T=0:=by ring
         rw[this,Ň,mul_one]
 rw[ia]
 intro ε hε
 set R:D:=max 1 (24*B/(L*ε))
 have hR:0<R:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
 have gB:24*B/(2*L*R)<=ε/2:=by
   have h1:24*B/(L*ε)<=R:=le_max_right _ _
   have gH:0<L:=Real.pi_pos
   rw[div_le_iff₀ (by positivity)]at h1⊢
   nlinarith
 have fM:∃δ:D,0<δ/\δ<=R/2/\([[-δ,R]]×ℂ [[-R,R]])⊆U:=by
   have fU:IsCompact (({(0:D)}:Set D)×ℂ ğ (-R) R):=
     isCompact_singleton.reProdIm isCompact_Icc
   have g4:(({(0:D)}:Set D)×ℂ ğ (-R) R)⊆U:=fun z hz=>
     fB (by change 0<=z.re;exact(Set.mem_singleton_iff.mp hz.1).symm.le)
   obtain⟨r,hr,gb⟩:=fU.exists_thickening_subset_open fY g4
   refine⟨min (r/2) (R/2),lt_min (by linarith) (by linarith),min_le_right _ _,fun z hz=> ?_⟩
   rw[uIcc_of_le (by linarith[lt_min (show 0<r/2 by linarith) (show 0<R/2 by linarith)]:
       -min (r/2) (R/2)<=R),uIcc_of_le (by linarith:-R<=R)]at hz
   by_cases ab:0<=z.re
   · exact fB ab
   · push Not at ab
     apply gb
     rw[Metric.mem_thickening_iff]
     refine⟨(z.im:A)*I,⟨by simp,by simpa using hz.2⟩, ?_⟩
     have gf:z-(z.im:A)*I=(z.re:A):=by
       apply ŵ<;>simp
     rw[dist_eq_norm,gf,È,å,abs_of_neg ab]
     have h1:-z.re<= min (r/2) (R/2):=by linarith[hz.1.1]
     linarith[min_le_left (r/2) (R/2)]
 obtain⟨δ,b7,gF,fQ⟩:=fM
 have f6:Î A g ([[-δ,R]]×ℂ [[-R,R]]):=fZ.mono fQ
 have g7:∃M:D,0<=M/\∀z∈(ğ (-δ) 0×ℂ ğ (-R) R),‖g z‖ <=M:=by
   have hcomp:IsCompact (ğ (-δ) 0×ℂ ğ (-R) R):=
     isCompact_Icc.reProdIm isCompact_Icc
   have gs:(ğ (-δ) 0×ℂ ğ (-R) R)⊆([[-δ,R]]×ℂ [[-R,R]]):=by
     intro z hz
     rw[uIcc_of_le (by linarith:-δ<=R),uIcc_of_le (by linarith:-R<=R)]
     exact⟨⟨hz.1.1,hz.1.2.trans hR.le⟩,hz.2⟩
   obtain⟨M,hM⟩:=hcomp.exists_bound_of_continuousOn (f6.continuousOn.mono gs)
   exact⟨max M 0,le_max_right _ _,fun z hz=>(hM z hz).trans (le_max_left _ _)⟩
 obtain⟨M,gG,hM⟩:=g7
 let KR (z:A):A:=1+z^2/(R:A)^2
 have f8:∀x:D,|x| <=R->∀s:D,|s| =R->
     ‖KR ((x:A)+(s:A)*I)/((x:A)+(s:A)*I)‖ <=3*|x| /R^2:=by
   intro x hx s hs
   have gw:s^2=R^2:=by rw[←sq_abs,hs]
   have gq:KR ((x:A)+(s:A)*I)=(x:A)*((x:A)+2*(s:A)*I)/(R:A)^2:=by
     dsimp [KR]
     have gm:(R:A)≠0:=by exact_mod_cast hR.ne'
     have gr:(s:A)^2=(R:A)^2:=by exact_mod_cast gw
     field_simp[gm]
     ring_nf;rw[kn];linear_combination-gr
   have fP:‖(x:A)+2*(s:A)*I‖ <=3*R:=by
     calc‖(x:A)+2*(s:A)*I‖ <=‖(x:A)‖ +‖2*(s:A)*I‖ :=norm_add_le _ _
       _=|x| +2*|s| :=by simp[È,å]
       _<=R+2*R:=by rw[hs];linarith
       _=3*R:=by ring
   have fN:R<=‖(x:A)+(s:A)*I‖ :=by
     have gu:((x:A)+(s:A)*I).im=s:=by simp
     calc R=|s| :=hs.symm
       _=|((x:A)+(s:A)*I).im| :=by rw[gu]
       _<=‖(x:A)+(s:A)*I‖ :=á _
   rw[norm_div,gq,norm_div,norm_mul,È,å,norm_pow,
       È,Æ hR.le]
   calc|x| *‖(x:A)+2*(s:A)*I‖ /R^2/‖(x:A)+(s:A)*I‖
       <=|x| *(3*R)/R^2/R:=by
         apply div_le_div₀ (by positivity) _ hR fN
         exact Á (i fP (abs_nonneg x)) (by positivity)
     _=3*|x| /R^2:=by field_simp[hR.ne']
 have fa:∀c y:D,|c| <=R->|y| <=R->‖KR ((c:A)+(y:A)*I)‖ <=3:=by
   intro c y hc hy
   dsimp [KR]
   have gC:‖(c:A)+(y:A)*I‖ ^2<=2*R^2:=by
     rw[mh,Ū]
     simp only[Ō,iT,é,be,
       Ĕ,Ŵ,j5,j6,mul_zero,mul_one,
       sub_zero,add_zero,zero_add]
     have h1:c^2<=R^2:=by rw[←sq_abs];exact sq_le_sq' (by linarith[abs_nonneg c]) hc
     have h2:y^2<=R^2:=by rw[←sq_abs];exact sq_le_sq' (by linarith[abs_nonneg y]) hy
     nlinarith
   calc‖(1:A)+((c:A)+(y:A)*I)^2/(R:A)^2‖
       <=‖(1:A)‖ +‖((c:A)+(y:A)*I)^2/(R:A)^2‖ :=norm_add_le _ _
     _=1+‖(c:A)+(y:A)*I‖ ^2/R^2:=by
         rw[norm_one,norm_div,norm_pow,norm_pow,È,Æ hR.le]
     _<=1+(2*R^2)/R^2:=by gcongr
     _=3:=by field_simp[hR.ne'];ring
 have fJ:∀T:D,0<T->
     2*L*‖g 0-gT T 0‖ <=
       24*B/R+6*M*R/δ*E (-δ*T)+6*M*δ/(R^2*T):=by
   intro T hT
   let HT (z:A):A:=(g z-gT T z)*q (z*T)*KR z
   have fw:Î A HT ([[-δ,R]]×ℂ [[-R,R]]):=by
     refine((f6.sub ((fb T hT.le).differentiableOn)).mul ?_).mul ?_
     · exact((differentiable_id.mul_const (T:A)).cexp).differentiableOn
     · exact((differentiable_const 1).add ((differentiable_id.pow 2).div_const _)).differentiableOn
   have fS:HT 0=g 0-gT T 0:=by simp[HT,KR]
   have f5:=dN (neg_lt_zero.mpr b7) hR hR fw
   rw[fS]at f5
   let FT (z:A):A:=HT z/z
   let GT (z:A):A:=g z*q (z*T)*KR z/z
   let JT (z:A):A:=gT T z*q (z*T)*KR z/z
   have f7:∀z:A,FT z=GT z-JT z:=fun z=>by dsimp [FT,HT,GT,JT];ring
   have fT:Î A JT ([[-R,-δ]]×ℂ [[-R,R]]):=by
     refine(((((fb T hT.le).differentiableOn).mul
       (((differentiable_id.mul_const (T:A)).cexp).differentiableOn)).mul
       (((differentiable_const 1).add ((differentiable_id.pow 2).div_const _)).differentiableOn)).div
       differentiableOn_id) ?_
     intro z hz h0
     dsimp at h0
     rw[uIcc_of_le (by linarith:-R<=-δ)]at hz
     have:z.re=0:=by rw[h0];simp
     linarith[hz.1.2]
   have fx:=ĕ JT
     ((-R:D)+(-R:D)*I) ((-δ:D)+(R:D)*I) (by
       simpa[Ō,iT,Ĕ,Ŵ]using fT)
   simp only[Ō,iT,é,be,
     Ĕ,Ŵ,j5,j6,mul_zero,mul_one,
     sub_zero,add_zero,zero_add,smul_eq_mul]at fx f5
   have f1:ContinuousOn FT (([[-δ,R]]×ℂ [[-R,R]])\{0}):=
     (fw.continuousOn.mono jW).div continuousOn_id (fun _ hz=>hz.2)
   have f9:ContinuousOn GT (([[-δ,R]]×ℂ [[-R,R]])\{0}):=by
     refine((((f6.continuousOn.mono jW).mul
       (ñ (by fun_prop))).mul
       (ñ (by fun_prop))).div continuousOn_id) (fun _ hz=>hz.2)
   have bR:ContinuousOn JT (l0\{0}):=by
     refine(((((fb T hT.le).continuous.continuousOn.mono jW).mul
       (ñ (by fun_prop))).mul
       (ñ (by fun_prop))).div continuousOn_id) (fun _ hz=>hz.2)
   have aR:∀{F:A->A} {c d s:D},s≠0->
       ContinuousOn F (([[c,d]]×ℂ [[-|s|,|s|]])\{0})->
       IntervalIntegrable (fun x:D=>F (x+(s:A)*I)) volume c d:=by
     intro F c d s hs hF
     refine(hF.comp (ñ (by fun_prop)) fun x hx=>⟨⟨by simpa using hx, ?_⟩,fun h0=> ?_⟩).intervalIntegrable
     · simp[neg_abs_le,le_abs_self]
     · have:=congr_arg n h0;simp at this;exact hs this
   have fu:∀{F:A->A} {c:D},c≠0->
       ContinuousOn F (([[c,c]]×ℂ [[-R,R]])\{0})->
       IntervalIntegrable (fun y:D=>F (c+(y:A)*I)) volume (-R) R:=by
     intro F c hc hF
     refine(hF.comp (ñ (by fun_prop)) fun y hy=>⟨⟨by simp,by simpa using hy⟩,fun h0=> ?_⟩).intervalIntegrable
     have:=congr_arg j h0;simp at this;exact hc this
   have eR:∀(c d:D),-δ<=c->c<=d->d<=R->([[c,d]]×ℂ [[-|-R|,|-R|]])\{0}⊆([[-δ,R]]×ℂ [[-R,R]])\{0}:=by
     intro c d hc fk hd z hz
     refine⟨⟨?_, ?_⟩,hz.2⟩
     · rw[uIcc_of_le (by linarith:-δ<=R)]
       have h1:z.re∈[[c,d]]:=hz.1.1
       rw[uIcc_of_le fk]at h1
       exact⟨by linarith[h1.1],by linarith[h1.2]⟩
     · simpa[abs_neg,abs_of_pos hR]using hz.1.2
   have fK:(∫x:D in(-δ)..R,FT (x+(-R:D)*I))=
       (∫x:D in(0:D)..R,FT (x+(-R:D)*I))+
       (∫x:D in(-δ)..0,GT (x+(-R:D)*I))-
       (∫x:D in(-δ)..0,JT (x+(-R:D)*I)):=by
     have h1:=Ñ
       (aR (neg_ne_zero.mpr hR.ne') (f1.mono (eR (-δ) 0 le_rfl (by linarith) hR.le)))
       (aR (neg_ne_zero.mpr hR.ne') (f1.mono (eR 0 R (by linarith) hR.le le_rfl)))
     have h2:(∫x:D in(-δ)..0,FT (x+(-R:D)*I))=
         (∫x:D in(-δ)..0,GT (x+(-R:D)*I))-(∫x:D in(-δ)..0,JT (x+(-R:D)*I)):=by
       simp_rw[f7]
       exact ę
         (aR (neg_ne_zero.mpr hR.ne') (f9.mono (eR (-δ) 0 le_rfl (by linarith) hR.le)))
         (aR (neg_ne_zero.mpr hR.ne') (bR.mono (fun _ hz=>⟨trivial,hz.2⟩)))
     linear_combination-h1+h2
   have fL:(∫x:D in(-δ)..R,FT (x+(R:D)*I))=
       (∫x:D in(0:D)..R,FT (x+(R:D)*I))+
       (∫x:D in(-δ)..0,GT (x+(R:D)*I))-
       (∫x:D in(-δ)..0,JT (x+(R:D)*I)):=by
     have fc:∀(c d:D),-δ<=c->c<=d->d<=R->([[c,d]]×ℂ [[-|R|,|R|]])\{0}⊆([[-δ,R]]×ℂ [[-R,R]])\{0}:=by
       intro c d hc fk hd;simp only[abs_neg]at eR;exact eR c d hc fk hd
     have h1:=Ñ
       (aR hR.ne' (f1.mono (fc (-δ) 0 le_rfl (by linarith) hR.le)))
       (aR hR.ne' (f1.mono (fc 0 R (by linarith) hR.le le_rfl)))
     have h2:(∫x:D in(-δ)..0,FT (x+(R:D)*I))=
         (∫x:D in(-δ)..0,GT (x+(R:D)*I))-(∫x:D in(-δ)..0,JT (x+(R:D)*I)):=by
       simp_rw[f7]
       exact ę
         (aR hR.ne' (f9.mono (fc (-δ) 0 le_rfl (by linarith) hR.le)))
         (aR hR.ne' (bR.mono (fun _ hz=>⟨trivial,hz.2⟩)))
     linear_combination-h1+h2
   have fI:(∫y:D in(-R)..R,FT ((-δ:D)+y*I))=
       (∫y:D in(-R)..R,GT ((-δ:D)+y*I))-(∫y:D in(-R)..R,JT ((-δ:D)+y*I)):=by
     simp_rw[f7]
     have g5:(([[-δ,-δ]]×ℂ [[-R,R]])\{0})⊆([[-δ,R]]×ℂ [[-R,R]])\{0}:=by
       intro z hz;refine⟨⟨?_,hz.1.2⟩,hz.2⟩
       rw[uIcc_of_le (by linarith:-δ<=R)]
       have gI:z.re=-δ:=by simpa using hz.1.1
       exact⟨by linarith,by linarith⟩
     exact ę
       (fu (neg_ne_zero.mpr b7.ne') (f9.mono g5))
       (fu (neg_ne_zero.mpr b7.ne') (bR.mono (fun _ hz=>⟨trivial,hz.2⟩)))
   have fG:(∫x:D in(-R)..(-δ),JT (x+(-R:D)*I))+
       (∫x:D in(-δ)..0,JT (x+(-R:D)*I))=∫x:D in(-R)..0,JT (x+(-R:D)*I):=
     Ñ
       (aR (neg_ne_zero.mpr hR.ne') (bR.mono (fun _ hz=>⟨trivial,hz.2⟩)))
       (aR (neg_ne_zero.mpr hR.ne') (bR.mono (fun _ hz=>⟨trivial,hz.2⟩)))
   have fH:(∫x:D in(-R)..(-δ),JT (x+(R:D)*I))+
       (∫x:D in(-δ)..0,JT (x+(R:D)*I))=∫x:D in(-R)..0,JT (x+(R:D)*I):=
     Ñ
       (aR hR.ne' (bR.mono (fun _ hz=>⟨trivial,hz.2⟩)))
       (aR hR.ne' (bR.mono (fun _ hz=>⟨trivial,hz.2⟩)))
   have gd:2*L*I*(g 0-gT T 0)=
       (∫x:D in(0:D)..R,FT (x+(-R:D)*I))-
       (∫x:D in(0:D)..R,FT (x+(R:D)*I))+
       I*(∫y:D in(-R)..R,FT (R+y*I))-
       (∫x:D in(-R)..0,JT (x+(-R:D)*I))+
       (∫x:D in(-R)..0,JT (x+(R:D)*I))+
       I*(∫y:D in(-R)..R,JT ((-R:D)+y*I))+
       (∫x:D in(-δ)..0,GT (x+(-R:D)*I))-
       (∫x:D in(-δ)..0,GT (x+(R:D)*I))-
       I*(∫y:D in(-R)..R,GT ((-δ:D)+y*I)):=by
     change(∫x:D in(-δ)..R,FT (x+(-R:D)*I))-
       (∫x:D in(-δ)..R,FT (x+(R:D)*I))+
       I*(∫y:D in(-R)..R,FT (R+y*I))-
       I*(∫y:D in(-R)..R,FT ((-δ:D)+y*I))=2*L*I*(g 0-gT T 0)at f5
     linear_combination-f5+fK-fL-I*fI+fx-fG+fH
   have fo:∀s:D,|s| =R->‖∫x:D in(0:D)..R,FT (x+(s:A)*I)‖ <=3*B/R:=by
     intro s hs
     have hle:‖∫x:D in(0:D)..R,FT (x+(s:A)*I)‖ <=∫_x:D in(0:D)..R,(3*B/R^2):=by
       refine ß hR.le ?_ intervalIntegrable_const
       filter_upwards with x hx
       have h1:‖(g ((x:A)+(s:A)*I)-gT T ((x:A)+(s:A)*I))*
           q (((x:A)+(s:A)*I)*T)‖ <=B/x:=by
         simpa using ft T hT.le ((x:A)+(s:A)*I) (by simpa using hx.1)
       have h2:=f8 x (by rw[abs_of_pos hx.1];exact hx.2) s hs
       have fe:FT ((x:A)+(s:A)*I)=
           ((g ((x:A)+(s:A)*I)-gT T ((x:A)+(s:A)*I))*
             q (((x:A)+(s:A)*I)*T))*
           (KR ((x:A)+(s:A)*I)/((x:A)+(s:A)*I)):=by dsimp [FT,HT];ring
       rw[fe,norm_mul]
       have fC:0<x:=hx.1
       calc _<=(B/x)*(3*|x| /R^2):=mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
         _=3*B/R^2:=by rw[abs_of_pos fC];field_simp[fC.ne',hR.ne']
     rw[ċ,sub_zero,smul_eq_mul]at hle
     calc _<=R*(3*B/R^2):=hle
       _=3*B/R:=by field_simp[hR.ne']
   have gy:‖∫y:D in(-R)..R,FT (R+y*I)‖ <=6*B/R:=by
     have hle:‖∫y:D in(-R)..R,FT (R+y*I)‖ <=∫_y:D in(-R)..R,(3*B/R^2):=by
       refine ß (by linarith) ?_ intervalIntegrable_const
       filter_upwards with y hy
       have h1:‖(g ((R:A)+(y:A)*I)-gT T ((R:A)+(y:A)*I))*
           q (((R:A)+(y:A)*I)*T)‖ <=B/R:=by
         simpa using ft T hT.le ((R:A)+(y:A)*I) (by simpa using hR)
       have h2:=fa R y (by rw[abs_of_pos hR]) (abs_le.mpr ⟨hy.1.le,hy.2⟩)
       have h3:R<=‖(R:A)+(y:A)*I‖ :=by
         have ab:((R:A)+(y:A)*I).re=R:=by simp
         calc R=|((R:A)+(y:A)*I).re| :=by rw[ab,abs_of_pos hR]
           _<=‖(R:A)+(y:A)*I‖ :=k _
       have fe:FT ((R:A)+(y:A)*I)=
           ((g ((R:A)+(y:A)*I)-gT T ((R:A)+(y:A)*I))*
             q (((R:A)+(y:A)*I)*T))*
           (KR ((R:A)+(y:A)*I)/((R:A)+(y:A)*I)):=by dsimp [FT,HT];ring
       rw[fe,norm_mul,norm_div]
       calc _<=(B/R)*(3/R):=mul_le_mul h1 (div_le_div₀ (by norm_num) h2 hR h3) (by positivity) (by positivity)
         _=3*B/R^2:=by ring
     rw[ċ,smul_eq_mul]at hle
     calc _<=(R- -R)*(3*B/R^2):=hle
       _=6*B/R:=by field_simp[hR.ne'];ring
   have fq:∀s:D,|s| =R->‖∫x:D in(-R)..0,JT (x+(s:A)*I)‖ <=3*B/R:=by
     intro s hs
     have hle:‖∫x:D in(-R)..0,JT (x+(s:A)*I)‖ <=∫_x:D in(-R)..0,(3*B/R^2):=by
       refine ß (by linarith) ?_ intervalIntegrable_const
       have gp:∀ᵐ x:D∂volume,x≠0:=by simp[l7]
       filter_upwards[gp]with x gx hx
       have f3:x<0:=lt_of_le_of_ne hx.2 gx
       have h1:‖gT T ((x:A)+(s:A)*I)*q (((x:A)+(s:A)*I)*T)‖ <=B/(-x):=by
         simpa using fv T hT.le ((x:A)+(s:A)*I) (by simpa using f3)
       have h2:=f8 x (by rw[abs_of_neg f3];linarith[hx.1]) s hs
       have fh:JT ((x:A)+(s:A)*I)=
           (gT T ((x:A)+(s:A)*I)*q (((x:A)+(s:A)*I)*T))*
           (KR ((x:A)+(s:A)*I)/((x:A)+(s:A)*I)):=by dsimp [JT];ring
       rw[fh,norm_mul]
       have g2:0< -x:=neg_pos.mpr f3
       calc _<=(B/(-x))*(3*|x| /R^2):=mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
         _=3*B/R^2:=by rw[abs_of_neg f3];field_simp[g2.ne',hR.ne']
     rw[ċ,smul_eq_mul]at hle
     calc _<=(0- -R)*(3*B/R^2):=hle
       _=3*B/R:=by field_simp[hR.ne'];ring
   have gA:‖∫y:D in(-R)..R,JT ((-R:D)+y*I)‖ <=6*B/R:=by
     have hle:‖∫y:D in(-R)..R,JT ((-R:D)+y*I)‖ <=∫_y:D in(-R)..R,(3*B/R^2):=by
       refine ß (by linarith) ?_ intervalIntegrable_const
       filter_upwards with y hy
       have h1:‖gT T ((-R:D)+(y:A)*I)*q (((-R:D)+(y:A)*I)*T)‖ <=B/R:=by
         simpa using fv T hT.le ((-R:D)+(y:A)*I) (by simpa using neg_lt_zero.mpr hR)
       have h2:=fa (-R) y (by rw[abs_neg,abs_of_pos hR]) (abs_le.mpr ⟨hy.1.le,hy.2⟩)
       have h3:R<=‖(-R:D)+(y:A)*I‖ :=by
         have ab:((-R:D)+(y:A)*I).re=-R:=by simp
         calc R=|((-R:D)+(y:A)*I).re| :=by rw[ab,abs_neg,abs_of_pos hR]
           _<=‖(-R:D)+(y:A)*I‖ :=k _
       have fh:JT ((-R:D)+(y:A)*I)=
           (gT T ((-R:D)+(y:A)*I)*q (((-R:D)+(y:A)*I)*T))*
           (KR ((-R:D)+(y:A)*I)/((-R:D)+(y:A)*I)):=by dsimp [JT];ring
       rw[fh,norm_mul,norm_div]
       calc _<=(B/R)*(3/R):=mul_le_mul h1 (div_le_div₀ (by norm_num) h2 hR h3) (by positivity) (by positivity)
         _=3*B/R^2:=by ring
     rw[ċ,smul_eq_mul]at hle
     calc _<=(R- -R)*(3*B/R^2):=hle
       _=6*B/R:=by field_simp[hR.ne'];ring
   have fp:∀s:D,|s| =R->‖∫x:D in(-δ)..0,GT (x+(s:A)*I)‖ <=3*M*δ/(R^2*T):=by
     intro s hs
     have hle:‖∫x:D in(-δ)..0,GT (x+(s:A)*I)‖ <=
         ∫x:D in(-δ)..0,(3*M*δ/R^2)*E (x*T):=by
       refine ß (by linarith) ?_
         (((Real.continuous_exp.comp (continuous_id.mul continuous_const)).const_mul _).intervalIntegrable (-δ) 0)
       filter_upwards with x hx
       have h1:‖g ((x:A)+(s:A)*I)‖ <=M:=
         hM _ ⟨⟨by simpa using hx.1.le,by simpa using hx.2⟩,by simp;exact abs_le.mp hs.le⟩
       have gk:|x| <=δ:=by rw[abs_of_nonpos hx.2];linarith[hx.1]
       have h2:=f8 x (gk.trans (by linarith)) s hs
       have ff:GT ((x:A)+(s:A)*I)=
           g ((x:A)+(s:A)*I)*q (((x:A)+(s:A)*I)*T)*
           (KR ((x:A)+(s:A)*I)/((x:A)+(s:A)*I)):=by dsimp [GT];ring
       rw[ff,norm_mul,norm_mul,ð]
       have ab:(((x:A)+(s:A)*I)*T).re=x*T:=by simp
       rw[ab]
       calc _<=(M*E (x*T))*(3*|x| /R^2):=
             mul_le_mul (À h1 (Ô _).le) h2 (norm_nonneg _) (by positivity)
         _<=(M*E (x*T))*(3*δ/R^2):=by
             gcongr
         _=(3*M*δ/R^2)*E (x*T):=by ring
     have heval:(∫x:D in(-δ)..0,(3*M*δ/R^2)*E (x*T))=
         (3*M*δ/(R^2*T))*(1-E (-δ*T)):=by
       have fi:∀x∈Z (-δ) 0,
           HasDerivAt (fun x=>(3*M*δ/(R^2*T))*E (x*T))
             ((3*M*δ/R^2)*E (x*T)) x:=by
         intro x _
         have fl:HasDerivAt (fun x=>x*T) T x:=by simpa using(hasDerivAt_id x).mul_const T
         have fm:=((iq (x*T)).comp x fl).const_mul (3*M*δ/(R^2*T))
         refine fm.congr_deriv ?_
         field_simp[hT.ne',hR.ne']
       rw[Å fi
         (((Real.continuous_exp.comp (continuous_id.mul continuous_const)).const_mul _).intervalIntegrable (-δ) 0)]
       simp only[zero_mul,Ň];ring
     rw[heval]at hle
     have gg:1-E (-δ*T)<=1:=by linarith[Ô (-δ*T)]
     calc _<=(3*M*δ/(R^2*T))*(1-E (-δ*T)):=hle
       _<=(3*M*δ/(R^2*T))*1:=i gg (by positivity)
       _=3*M*δ/(R^2*T):=mul_one _
   have gz:‖∫y:D in(-R)..R,GT ((-δ:D)+y*I)‖ <=6*M*R/δ*E (-δ*T):=by
     have hle:‖∫y:D in(-R)..R,GT ((-δ:D)+y*I)‖ <=
         ∫_y:D in(-R)..R,(3*M/δ*E (-δ*T)):=by
       refine ß (by linarith) ?_ intervalIntegrable_const
       filter_upwards with y hy
       have h1:‖g ((-δ:D)+(y:A)*I)‖ <=M:=
         hM _ ⟨⟨by simp,by simp[b7.le]⟩,by simp;exact⟨hy.1.le,hy.2⟩⟩
       have h2:=fa (-δ) y (by rw[abs_neg,abs_of_pos b7];linarith) (abs_le.mpr ⟨hy.1.le,hy.2⟩)
       have h3:δ<=‖(-δ:D)+(y:A)*I‖ :=by
         have ab:((-δ:D)+(y:A)*I).re=-δ:=by simp
         calc δ=|((-δ:D)+(y:A)*I).re| :=by rw[ab,abs_neg,abs_of_pos b7]
           _<=‖(-δ:D)+(y:A)*I‖ :=k _
       have ff:GT ((-δ:D)+(y:A)*I)=
           g ((-δ:D)+(y:A)*I)*q (((-δ:D)+(y:A)*I)*T)*
           (KR ((-δ:D)+(y:A)*I)/((-δ:D)+(y:A)*I)):=by dsimp [GT];ring
       rw[ff,norm_mul,norm_mul,norm_div,ð]
       have ab:(((-δ:D)+(y:A)*I)*T).re=-δ*T:=by simp
       rw[ab]
       calc _<=(M*E (-δ*T))*(3/δ):=
             mul_le_mul (À h1 (Ô _).le)
               (div_le_div₀ (by norm_num) h2 b7 h3) (by positivity) (by positivity)
         _=3*M/δ*E (-δ*T):=by ring
     rw[ċ,smul_eq_mul]at hle
     calc _<=(R- -R)*(3*M/δ*E (-δ*T)):=hle
       _=6*M*R/δ*E (-δ*T):=by ring
   have fO:‖2*(L:A)*I*(g 0-gT T 0)‖ =2*L*‖g 0-gT T 0‖ :=by
     rw[norm_mul,norm_mul,norm_mul,iQ,mul_one,
         jw,È,Æ Real.pi_pos.le]
   rw[←fO,gd]
   have b1:=fo (-R) (by rw[abs_neg,abs_of_pos hR])
   have b2:=fo R (abs_of_pos hR)
   have b3:=fq (-R) (by rw[abs_neg,abs_of_pos hR])
   have b4:=fq R (abs_of_pos hR)
   have b5:=fp (-R) (by rw[abs_neg,abs_of_pos hR])
   have b6:=fp R (abs_of_pos hR)
   have gj:∀(a₁ a₂ a₃ a₄ bd a₆ c0 f0 f4:A),
       ‖(((((((a₁-a₂)+a₃)-a₄)+bd)+a₆)+c0)-f0)-f4‖ <=
         ‖a₁‖ +‖a₂‖ +‖a₃‖ +‖a₄‖ +‖bd‖ +‖a₆‖ +‖c0‖ +‖f0‖ +‖f4‖ :=by
     intro a₁ a₂ a₃ a₄ bd a₆ c0 f0 f4
     have h1:=norm_sub_le (((((((a₁-a₂)+a₃)-a₄)+bd)+a₆)+c0)-f0) f4
     have h2:=norm_sub_le ((((((a₁-a₂)+a₃)-a₄)+bd)+a₆)+c0) f0
     have h3:=norm_add_le (((((a₁-a₂)+a₃)-a₄)+bd)+a₆) c0
     have h4:=norm_add_le ((((a₁-a₂)+a₃)-a₄)+bd) a₆
     have h5:=norm_add_le (((a₁-a₂)+a₃)-a₄) bd
     have h6:=norm_sub_le ((a₁-a₂)+a₃) a₄
     have h7:=norm_add_le (a₁-a₂) a₃
     have h8:=norm_sub_le a₁ a₂
     linarith
   refine(gj _ _ _ _ _ _ _ _ _).trans ?_
   simp only[norm_mul,iQ,one_mul]
   have gE:3*B/R+3*B/R+6*B/R+3*B/R+3*B/R+6*B/R+
       3*M*δ/(R^2*T)+3*M*δ/(R^2*T)+6*M*R/δ*E (-δ*T)=
       24*B/R+6*M*R/δ*E (-δ*T)+6*M*δ/(R^2*T):=by ring
   linarith
 have fR:X (fun T:D=>
     (6*M*R/δ*E (-δ*T)+6*M*δ/(R^2*T))/(2*L)) H (𝓝 0):=by
   have h1:X (fun T:D=>E (-δ*T)) H (𝓝 0):=
     Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr b7) kJ)
   have h2:X (fun T:D=>6*M*δ/(R^2*T)) H (𝓝 0):=by
     simpa using tendsto_const_nhds.div_atTop
       (Tendsto.const_mul_atTop (show 0<R^2 by positivity) kJ)
   simpa using((h1.const_mul (6*M*R/δ)).add h2).div_const (2*L)
 have fE:=(tendsto_order.mp fR).2 (ε/2) (by linarith)
 rw[js]at fE
 obtain⟨fD,ga⟩:=fE
 refine⟨max fD 1,fun T hT=> ?_⟩
 have g9:0<T:=lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hT)
 have g8:fD<=T:=le_trans (le_max_left _ _) hT
 rw[dist_eq_norm,←fW T,norm_sub_rev]
 have fF:=fJ T g9
 have gD:=ga T g8
 have hdiv:‖g 0-gT T 0‖ <=
     24*B/(2*L*R)+
     (6*M*R/δ*E (-δ*T)+6*M*δ/(R^2*T))/(2*L):=by
   have gl:0<2*L:=by positivity
   rw[←le_div_iff₀' gl]at fF
   calc‖g 0-gT T 0‖ <=(24*B/R+6*M*R/δ*E (-δ*T)+
         6*M*δ/(R^2*T))/(2*L):=fF
     _=24*B/(2*L*R)+
         (6*M*R/δ*E (-δ*T)+6*M*δ/(R^2*T))/(2*L):=by
         field_simp[hR.ne',Real.pi_pos.ne'];ring
 linarith
private lemma dL:
   ∃(g:A->A) (U:Set A),IsOpen U/\{z:A | 0<=z.re}⊆U/\
     Î A g U/\
     ∀z:A,0<z.re->
       g z=-deriv O (z+1)/((z+1)*O (z+1))-1/z:=by
 let φ:A->A:=mi (fun s=>(s-1)*O s) 1 1
 have aR:Differentiable A φ:=by
   have b6:Î A (fun s=>(s-1)*O s) (l0\{1}):=
     fun s hs=>((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs.2)).differentiableWithinAt
   have b3:X (fun s=>(s-1)*O s) (𝓝[≠] 1) (𝓝 1):=riemannZeta_residue_one
   have b4:=jl (s:=l0) Filter.univ_mem b6 ?_
   · rw[b3.limUnder_eq]at b4
     exact differentiableOn_univ.mp b4
   · rw[lE]
     intro c hc
     have h1:∀ᶠ s in 𝓝[≠] (1:A),‖(s-1)*O s‖ <=2:=by
       filter_upwards[b3.eventually (ħ 1 zero_lt_one)]with s hs
       rw[dist_eq_norm]at hs
       have:=norm_sub_norm_le ((s-1)*O s) 1
       rw[norm_one]at this;linarith
     have h2:∀ᶠ s in 𝓝[≠] (1:A),‖s-1‖ <=c/2:=by
       have f4:m (1:A) (c/2)∈𝓝 (1:A):=ħ 1 (by linarith)
       filter_upwards[nhdsWithin_le_nhds f4]with s hs
       rw[ú,dist_eq_norm]at hs;exact hs.le
     filter_upwards[h1,h2,self_mem_nhdsWithin]with s ab f8 f7
     have f5:0<‖s-1‖ :=norm_pos_iff.mpr (sub_ne_zero.mpr f7)
     rw[sub_self,zero_mul,sub_zero,norm_inv]
     calc‖(s-1)*O s‖ <=2:=ab
       _=c*(c/2)⁻¹:=by field_simp[hc.ne']
       _<=c*‖s-1‖⁻¹:=i (inv_anti₀ f5 f8) hc.le
 have f1:∀s:A,1<= s.re->φ s≠0:=by
   intro s hs
   by_cases ab:s=1
   · subst ab;simp[φ]
   · simp only[φ,iX ab]
     exact mul_ne_zero (sub_ne_zero.mpr ab) (a hs)
 let g:A->A:=fun z=>-deriv φ (z+1)/((z+1)*φ (z+1))-1/(z+1)
 let U:Set A:={z:A | z+1≠0/\φ (z+1)≠0}
 have bd:IsOpen U:=
   (isOpen_ne.preimage (continuous_id.add continuous_const)).inter
     (isOpen_ne.preimage (aR.continuous.comp (continuous_id.add continuous_const)))
 have c0:{z:A | 0<=z.re}⊆U:=by
   intro z hz
   have f9:0<=z.re:=hz
   have b2:1<=(z+1).re:=by simp;linarith
   refine⟨fun h0=>by have:=congr_arg j h0;simp at this;linarith,f1 (z+1) b2⟩
 have bR:Î A g U:=by
   intro z hz
   have f3:Differentiable A (deriv φ):=aR.deriv
   have h1:DifferentiableAt A (fun z=>-deriv φ (z+1)) z:=
     ((f3 (z+1)).comp z (differentiableAt_id.add_const 1)).neg
   have h2:DifferentiableAt A (fun z=>(z+1)*φ (z+1)) z:=
     (differentiableAt_id.add_const 1).mul ((aR (z+1)).comp z (differentiableAt_id.add_const 1))
   have h3:DifferentiableAt A (fun z=>(1:A)/(z+1)) z:=
     (differentiableAt_const 1).div (differentiableAt_id.add_const 1) hz.1
   exact((h1.div h2 (mul_ne_zero hz.1 hz.2)).sub h3).differentiableWithinAt
 refine⟨g,U,bd,c0,bR,fun z hz=> ?_⟩
 have b5:z≠0:=fun h=>by rw[h]at hz;simp at hz
 have b1:z+1≠1:=fun h=>b5 (by linear_combination h)
 have f2:z+1≠0:=fun h=>by have:=congr_arg j h;simp at this;linarith
 have b2:1<=(z+1).re:=by simp;linarith
 have eR:O (z+1)≠0:=a b2
 have f0:φ (z+1)=z*O (z+1):=by
   simp[φ,iX b1]
 have b7:deriv φ (z+1)=O (z+1)+z*deriv O (z+1):=by
   have f6:φ=ᶠ[𝓝 (z+1)] fun s=>(s-1)*O s:=by
     filter_upwards[isOpen_ne.mem_nhds b1]with s hs
     simp[φ,iX hs]
   rw[f6.deriv_eq]
   have hd:HasDerivAt (fun s=>(s-1)*O s)
       (1*O (z+1)+((z+1)-1)*deriv O (z+1)) (z+1):=
     ((hasDerivAt_id (z+1)).sub_const 1).mul (differentiableAt_riemannZeta b1).hasDerivAt
   simpa using hd.deriv
 dsimp [g]
 rw[f0,b7]
 field_simp[b5,f2,eR]
 ring
private lemma dV {z:A} (hz:0<z.re):
   (∫t in u (0:D),((ψ (E t)*E (-t)-1:D):A)*q (-z*t))=
     -deriv O (z+1)/((z+1)*O (z+1))-1/z:=by
 set s:A:=z+1
 have hs:1<s.re:=by simp[s];linarith
 have fc:s≠0:=fun h=>by have:=congr_arg j h;simp at this;linarith
 have ff:z≠0:=fun h=>by rw[h]at hz;simp at hz
 have b6:(∫t in u (0:D),q (-z*t))=1/z:=by
   have h:=integral_exp_mul_complex_Ioi (show(-z).re<0 by simp;linarith) 0
   rw[h]
   simp[div_eq_mul_inv]
 have b7:(∫t in u (0:D),(ψ (E t):A)*q (-s*t))=
     LSeries (fun n=>(Λ n:A)) s/s:=by
   obtain⟨B,hB,b1⟩:=bJ
   let fN (N:ℕ) (t:D):A:=
     (∑n∈K 1 N,if(n:D)<=E t then(Λ n:A)else 0)*q (-s*t)
   have b5:∀N,Ĩ (fN N) (volume.restrict (u 0)):=by
     intro N
     have f5:∀n:ℕ,Measurable (fun t:D=>if(n:D)<=E t then(Λ n:A)else 0):=fun n=>
       lD (measurableSet_le measurable_const Real.continuous_exp.measurable)
         measurable_const measurable_const
     exact((Finset.measurable_sum _ fun n _=>f5 n).mul
       (iY (by fun_prop))).aestronglyMeasurable
   have b4:ò (fun t:D=>B*E ((1-s.re)*t)) (u 0) volume:=
     (integrableOn_exp_mul_Ioi (show 1-s.re<0 by linarith) 0).const_mul B
   have bd:∀N,∀ᵐ t∂(volume.restrict (u 0)),
       ‖fN N t‖ <=B*E ((1-s.re)*t):=by
     intro N
     filter_upwards[Œ measurableSet_Ioi]with t ht
     dsimp [fN]
     rw[norm_mul,ð]
     have aR:(-s*(t:A)).re=-s.re*t:=by simp
     rw[aR]
     have c0:‖∑n∈K 1 N,if(n:D)<=E t then(Λ n:A)else 0‖ <=ψ (E t):=by
       have hcast:(∑n∈K 1 N,if(n:D)<=E t then(Λ n:A)else 0)=
           ((∑n∈K 1 N,if(n:D)<=E t then Λ n else 0:D):A):=by
         push_cast;refine Ã rfl fun n _=> ?_;split_ifs<;>simp
       rw[hcast,È,Æ
         (ũ fun n _=>by split_ifs<;>[exact Ä;exact le_rfl])]
       unfold U
       rw[←Ĺ]
       refine æ ?_ (fun _ _ _=>Ä)
       intro n hn
       have b2:=Finset.mem_filter.mp hn
       exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Icc.mp b2.1).1,ŧ b2.2⟩
     calc _<=ψ (E t)*E (-s.re*t):=À c0 (Ô _).le
       _<=(B*E t)*E (-s.re*t):=
           À (b1 _ (Ô t).le) (Ô _).le
       _=B*E ((1-s.re)*t):=by rw[mul_assoc,←č];ring_nf
   have bR:∀ᵐ t∂(volume.restrict (u 0)),
       X (fun N=>fN N t) H (𝓝 ((ψ (E t):A)*q (-s*t))):=by
     filter_upwards[Œ measurableSet_Ioi]with t _
     refine tendsto_const_nhds.congr' ?_
     filter_upwards[Â ⌊E t⌋₊]with N hN
     dsimp [fN];congr 1
     unfold U
     push_cast
     rw[←Ĺ]
     refine(Ã ?_ fun _ _=>rfl).symm
     ext n;simp only[Ų,c,R]
     constructor
     · intro h
       exact⟨h.1.1,ŧ h.2⟩
     · intro h
       exact⟨⟨h.1,h.2.trans hN⟩,(Nat.le_floor_iff (Ô t).le).mp h.2⟩
   have f6:=jg
     (fun t=>B*E ((1-s.re)*t)) b5 b4 bd bR
   have f9:∀N:ℕ,(∫t in u (0:D),fN N t)=
       (∑n∈K 1 N,(Λ n:A)/(n:A)^s)/s:=by
     intro N
     dsimp [fN]
     simp_rw[iM]
     rw[kW]
     · rw[ju]
       refine Ã rfl fun n hn=> ?_
       have b3:1<=n:=(Finset.mem_Icc.mp hn).1
       have ab:(0:D)<(n:D):=by positivity
       have fe:0<=Q (n:D):=î (by exact_mod_cast b3)
       have f8:(fun t:D=>(if(n:D)<=E t then(Λ n:A)else 0)*q (-s*t))=
           Set.indicator (kX (Q (n:D))) (fun t:D=>(Λ n:A)*q (-s*t)):=by
         ext t;by_cases h:Q (n:D)<=t
         · rw[jd (show t∈kX (Q (n:D)) from h),
               if_pos ((iL ab).mp h)]
         · rw[iI (show t∉kX (Q (n:D)) from h),
               if_neg (fun h'=>h ((iL ab).mpr h')),zero_mul]
       rw[f8,ky measurableSet_Ici,
           ī]
       have f1:(u (0:D)∩kX (Q (n:D)):Set D)=ᵐ[volume] u (Q (n:D)):=by
         have h1:u (0:D)∩kX (Q (n:D))=
             if n=1 then u 0 else kX (Q (n:D)):=by
           split_ifs with h1
           · subst h1;simp[Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self]
           · have f7:0<Q (n:D):=v (by exact_mod_cast(show 1<n by omega))
             exact Set.inter_eq_right.mpr fun t ht=>f7.trans_le ht
         rw[h1]
         split_ifs with h1
         · subst h1;simp[lP];rfl
         · exact MeasureTheory.Ioi_ae_eq_Ici.symm
       rw[kz f1]
       have f0:=integral_exp_mul_complex_Ioi (show(-s).re<0 by simp;linarith) (Q (n:D))
       rw[f0]
       have f3:q (-s*(Q (n:D):A))=((n:A)^s)⁻¹:=by
         rw[Ö (by exact_mod_cast ab.ne'),←lu]
         congr 1;rw[Ġ ab.le,Ĭ];ring
       rw[f3]
       field_simp[fc]
     · intro n hn
       have b3:1<=n:=(Finset.mem_Icc.mp hn).1
       have ab:(0:D)<(n:D):=by positivity
       refine Integrable.mono' ((integrableOn_exp_mul_Ioi (show-s.re<0 by linarith) 0).const_mul (Λ n))
         (((lD (measurableSet_le measurable_const Real.continuous_exp.measurable)
           measurable_const measurable_const).mul
           (iY (by fun_prop))).aestronglyMeasurable) ?_
       filter_upwards[Œ measurableSet_Ioi]with t _
       rw[norm_mul,ð]
       have aR:(-s*(t:A)).re=-s.re*t:=by simp
       rw[aR]
       split_ifs
       · rw[È,Æ Ä]
       · rw[norm_zero,zero_mul];exact mul_nonneg Ä (Ô _).le
   have eR:X (fun N:ℕ=>(∑n∈K 1 N,(Λ n:A)/(n:A)^s)/s)
       H (𝓝 (LSeries (fun n=>(Λ n:A)) s/s)):=by
     have hsum:HasSum (fun n:ℕ=>p (fun k=>(Λ k:A)) s n) (LSeries (fun k=>(Λ k:A)) s):=
       (Þ hs).hasSum
     have f4:=(hsum.tendsto_sum_nat.comp (iZ 1)).div_const s
     refine f4.congr fun N=> ?_
     dsimp [i8]
     congr 1
     have h0:p (fun k=>(Λ k:A)) s 0=0:=by simp[p]
     have fb:P (N+1)=insert 0 (K 1 N):=by ext k;simp;omega
     rw[fb,è (by simp),h0,zero_add]
     refine Ã rfl fun n hn=> ?_
     have fa:n≠0:=by have:=(Finset.mem_Icc.mp hn).1;omega
     simp[p,fa]
   exact tendsto_nhds_unique (f6.congr f9) eR
 have f2:(fun t:D=>((ψ (E t)*E (-t)-1:D):A)*q (-z*t))=
     fun t:D=>(ψ (E t):A)*q (-s*t)-q (-z*t):=by
   ext t;push_cast
   rw[sub_mul,one_mul,mul_assoc,←iy]
   congr 2;dsimp [s];ring
 rw[f2,jJ]
 · rw[b7,b6,ķ hs]
   dsimp [s];rw[div_div,mul_comm (O (z+1))]
 · obtain⟨B,hB,b1⟩:=bJ
   refine Integrable.mono' ((integrableOn_exp_mul_Ioi (show 1-s.re<0 by linarith) 0).const_mul B)
     (((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.comp jE).measurable).mul
       (iY (by fun_prop))).aestronglyMeasurable) ?_
   filter_upwards[Œ measurableSet_Ioi]with t _
   rw[norm_mul,È,Æ (jf _),ð]
   have aR:(-s*(t:A)).re=-s.re*t:=by simp
   rw[aR]
   calc ψ (E t)*E (-s.re*t)<=(B*E t)*E (-s.re*t):=
         À (b1 _ (Ô t).le) (Ô _).le
     _=B*E ((1-s.re)*t):=by rw[mul_assoc,←č];ring_nf
 · refine Integrable.mono' (integrableOn_exp_mul_Ioi (show-z.re<0 by linarith) 0)
     (Č (by fun_prop)) ?_
   filter_upwards[Œ measurableSet_Ioi]with t _
   rw[ð];simp
theorem main:OMA.aD.H4:=by
 obtain⟨B,hB,bd⟩:=bJ
 obtain⟨g,U,ab,b2,b1,b6⟩:=dL
 let f:D->D:=fun t=>ψ (E t)*E (-t)-1
 have aR:Ĩ f volume:=
   (((Chebyshev.psi_mono.comp jE).measurable.mul
     (Real.continuous_exp.comp continuous_neg).measurable).sub measurable_const).aestronglyMeasurable
 have b3:∀t≥0,|f t| <=B+1:=by
   intro t _
   dsimp [f]
   have h0:0<=ψ (E t)*E (-t):=
     mul_nonneg (jf _) (Ô _).le
   have h1:ψ (E t)*E (-t)<=B:=by
     calc ψ (E t)*E (-t)<=(B*E t)*E (-t):=
           À (bd _ (Ô t).le) (Ô _).le
       _=B:=by rw[mul_assoc,←č,add_neg_cancel,Ň,mul_one]
   rw[abs_le];constructor<;>linarith
 have b4:∀z:A,0<z.re-> g z=∫t in u (0:D),(f t:A)*q (-z*t):=
   fun z hz=>(b6 z hz).trans (dV hz).symm
 have b5:=ef (by linarith:0<B+1) aR b3 ab b2 b1 b4
 have b7:X (fun T:D=>∫t in(0:D)..T,f t) H (𝓝 (g 0).re):=by
   have h:=(Complex.continuous_re.tendsto (g 0)).comp b5
   refine h.congr fun T=> ?_
   dsimp [i8]
   rw[iP,é]
 exact e7 (cZ b7)
end OMA.cq
theorem eX:OMA.aD.H4:=
 OMA.cq.main
end
theorem OMA.solution:type_of%@OMA.S_erdos_796.main:=
 OMA.aD.main eU eV eW eX
