import OMAReductions.R_wp_voronoi_diagram_R1
/-! Proof of `wp-voronoi-diagram.R1.H1` (Venkov 1954 / McMullen 1980 lattice-tiling theorem for convex translational tiles in dimension >= 2). -/
open Set MeasureTheory Filter
open scoped Topology BigOperators Pointwise
namespace VoronoiMcMullen
open _root_.AffineMap renaming image_convexHull->n2
open _root_.Bornology renaming IsBounded->V9
open _root_.ContinuousLinearMap renaming coe_coe->Q3,apply->Kp,ext->Kq
open _root_.ENNReal renaming toReal_nonneg->G7,toReal_mono->H6,toReal_ofReal->J1,toReal_mul->K4,ofReal->X3,toReal_natCast->d0,ofReal_pow->e4,mul_ne_top->x9,natCast_ne_top->xg,ofReal_ne_top->xr,toReal_sum->Ql,toReal_sub_of_le->Zu,ofReal_toReal->Vd,sub_ne_top->Vv
open _root_.EuclideanSpace renaming norm_eq->C0,single->C2,inner_eq_star_dotProduct->L9,inner_single_left->Q4
open _root_.Filter.Eventually renaming of_forall->M4
open _root_.Filter renaming Tendsto->J3,atTop->M8,frequently_atTop->Vb
open _root_.Fin renaming sum_univ_succ->J8,sum_univ_two->U4,cases->Vp,sum_univ_three->Kr,succ_ne_zero->Jd,cons->Jf
open _root_.Finset renaming mem_filter->B,mem_singleton->S,mem_image->B0,mem_insert->B2,sum_congr->E3,mem_erase->J5,sum_eq_zero->L3,notMem_empty->L8,mem_sdiff->N1,mem_union_left->O6,card_insert_of_notMem->Q9,sum_nonneg->R5,lt_inf'_iff->S0,mem_coe->T9,sum_const->U1,not_nonempty_iff_eq_empty->U5,mem_of_mem_erase->V1,mem_union_right->V8,mem_singleton_self->W1,mem_insert_of_mem->X7,inf'_le->X8,mem_product->Y5,filter_subset->Y7,mem_insert_self->Z4,ne_of_mem_erase->Z5,mem_union->i5,eq_of_subset_of_card_le->i6,centerMass_eq_of_sum_1->j3,card_pos->y0,card_eq_two->y3,mem_biUnion->y4,mem_image_of_mem->z3,card_pair->zx,mem_inter->zy,le_sup'->vz,sum_le_sum->jr,sum_add_distrib->xj,countable_toSet->xk,sum_sub_distrib->xl,convexHull_eq->xx,sum_eq_single->xz,induction_on->Qj,card_eq_one->Qp,pair_comm->Zf,sum_union->Zg,sum_comm->Zk,singleton_injective->Zo,card_erase_add_one->Zv,card_erase_of_mem->Zy,insert_nonempty->Vh,card_singleton->Vn,disjoint_left->Vr,card_eq_zero->Vw,card_le_card->Vx,card_le_two->Kb,sum_lt_sum->Kc,sum_subset->Kd,sum_insert->Kf,sum_filter->Kh,max'_mem->Ks,mul_sum->Ku,sup'_le->Kv,le_max'->Kw
open _root_.Function renaming comp->jj
open _root_.Homeomorph renaming neg->S4,addLeft->a0,addRight->vf,smulOfNeZero->jk
open _root_.LinearEquiv renaming apply_symm_apply->D,symm_apply_apply->X1,refl->Vm
open _root_.LinearMap renaming ker->U,continuous_of_finiteDimensional->Y,neg_apply->B3,smul_apply->C8,add_apply->G9,zero_apply->M5,mem_ker->O2,ext->R6,range->X5,toContinuousLinearMap->g3,finrank_range_add_finrank_ker->m8,sub_apply->o3,inr->xy,smulRight_apply->Zj,mem_range_self->Zm,id_apply->Vl,snd->Kl,fst->Kn
open _root_.MeasureTheory.Measure renaming addHaar_submodule->O8,addHaar_smul_of_nonneg->P5,measure_preimage_neg->m2,real->Qt,restrict_le_self->Zt,volume_eq_prod->Va
open _root_.MeasureTheory renaming volume->O,measure_mono->G0,measure_preimage_add->K5,measure_mono_null->L6,measure_biUnion_finset_le->N3,IntegrableOn->c5,integrable_finsetSum->g9,integrableOn_zero->n7,measure_union_null->z6,measure_biUnion_finset->zw
open _root_.Metric renaming closedBall->A1,mem_ball->A4,ball->A7,mem_closedBall->B1,mem_nhds_iff->F5,mem_ball_self->G8,isOpen_iff->H2,ball_subset_ball->Q2,isOpen_ball->R9,closedBall_subset_closedBall->X6,isBounded_closedBall->Y9,mem_sphere->g4,ball_subset_closedBall->j6,measure_ball_pos->z1,continuousAt_iff->z2,continuous_iff->zv,closedBall_mem_nhds->Zn,sphere->Zw,tendsto_atTop->Vo
open _root_.Module renaming finrank->F0,finrank_self->w5,finrank_prod->Qh,Basis->Qu
open _root_.Nat renaming cast_nonneg->L0,succ_ne_zero->e8,cast_ne_zero->j5,cast_pos->zt,strong_induction_on->xs,pos_of_ne_zero->Zb,sub_zero->Jq
open _root_.PiLp renaming smul_apply->g7,add_apply->zq,norm_single->xm,sub_apply->Qf,neg_apply->Qi,volume_preserving_ofLp->Zs
open _root_.Prod renaming ext->E0,fst_add->H3,snd_add->N6,smul_fst->Q8,smul_snd->i1,fst_sub->vy,fst->Qg,ext_iff->Ze,snd->Zx
open _root_.RCLike renaming conj_to_real->H7
open _root_.Real renaming norm_of_nonneg->W,norm_eq_abs->L1,sqrt->W0,rpow_natCast->X4,sq_sqrt->Y4,rpow_mul->Z7,dist_eq->b2,rpow_pos_of_pos->b8,rpow_one->n3,sqrt_le_sqrt->zp,rpow_nonneg->vh,volume_Icc->vr,sqrt_sq->vw,cos->xn,sin->xo,geom_mean_le_arith_mean2_weighted->Qe,sqrt_sq_eq_abs->Qo,div_rpow->Ve,sqrt_pos->Vf,mul_rpow->Vg,sqrt_nonneg->Kx,sqrt_one->Jl,sqrt_lt'->Jm
open _root_.Set renaming mem_image->C7,mem_ofPred_eq->D1,disjoint_left->D7,Icc->D8,mem_biUnion->E6,mem_iUnion->I1,mem_preimage->J6,Ioo->N5,not_nonempty_iff_eq_empty->O3,image_mono->V7,mem_iInter->W5,mem_iUnion->Y1,inter_subset_left->a8,uIcc_of_le->c3,disjoint_image_of_injective->d7,inter_subset_right->e5,indicator_of_notMem->j4,eq_empty_iff_forall_notMem->j7,mem_univ->m6,univ->w3,inter_eq_left->zu,mem_empty_iff_false->ja,inter_subset_inter_left->jf,mem_sdiff->xh,Ioc->xv,sdiff_eq_empty->Za,mem_ofPred_eq->Zi,range->Vq,toFinset_singleton->Vy,preimage_image_eq->Vz,mem_singleton_iff->Ka,PairwiseDisjoint->Ke,indicator_of_mem->Kg,infinite_coe_iff->Ki,projIcc->Kj,inter_iUnion₂->Km,toFinset_insert->Ko,infinite_univ->Kt,to_countable->Jb,mem_smul_set->Jc,image_image->Je,uIcc->Jh,uIoc_of_le->Ji,finite_Iio->Jj,inter_comm->Jk,indicator->Jo
open _root_.Submodule renaming span->B6,smul_mem->I6,subset_span->I9,add_mem->L4,zero_mem->O4,finrank_sup_add_finrank_inf_eq->P9,starProjection_orthogonal_val->Q5,coe_mem->S6,exists_mem_ne_zero_of_ne_bot->V0,mem_sup_right->Y2,span_le->b1,mem_sup_left->i9,sub_mem->m3,finrank_lt_finrank_of_lt->w9,finrank_le->zs,mem_span_singleton->vg,sup_orthogonal_of_hasOrthogonalProjection->vp,neg_mem->vx,finrank_mono->jy,finrank_add_finrank_orthogonal->xi,eq_top_of_finrank_eq->Qr,span_empty->Zz
open _root_.Subtype renaming val->Vj,ext->Vk
open _root_.WithLp renaming toLp->d2,ofLp->Jg
open _root_ renaming Real->C,convexHull->H,interior->M,smul_eq_mul->P,map_smul->X,Set->A5,Finset->A6,interior_subset->A8,continuous_const->A9,map_add->B4,dist_zero_right->B5,norm_nonneg->B8,dist_eq_norm->B9,congrArg->C3,IsCompact->C4,norm_smul->C5,finrank_euclideanSpace_fin->C9,continuous_id->D3,Nat->D5,min_le_right->D6,lt_of_lt_of_le->D9,inner->E1,min_le_left->E2,mul_le_mul_of_nonneg_left->E4,map_sub->E7,inv_mul_cancel₀->E8,mul_le_mul_of_nonneg_right->E9,inner_smul_right->F6,smul_smul->F8,lt_of_le_of_ne->G1,real_inner_self_eq_norm_sq->G2,map_neg->G4,add_sub_cancel_left->G5,mul_inv_cancel₀->H0,one_smul->H4,isCompact_closedBall->H8,isOpen_interior->I0,mul_pos->I3,add_zero->I4,neg_neg->I5,inner_smul_left->J0,div_lt_iff₀->J2,frontier->J4,interior_maximal->K1,zero_le_one->K2,Convex->K8,Continuous->L2,mul_one->L5,mul_zero->L7,le_antisymm->M1,div_pos->M3,lt_of_le_of_lt->M6,sub_eq_add_neg->M7,sub_zero->N0,div_mul_cancel₀->N2,ContinuousOn->N7,MeasurableSet->N8,div_nonneg->O0,real_inner_comm->O1,IsClosed->O5,lt_min->O9,le_div_iff₀->P2,div_mul_eq_mul_div->P3,sq_nonneg->P6,isOpen_biInter_finset->P7,abs_of_pos->Q0,half_pos->Q1,convex_convexHull->Q7,lt_or_eq_of_le->S1,mul_nonneg->S2,mul_neg_of_pos_of_neg->S3,two_pos->S7,mul_nonpos_of_nonneg_of_nonpos->S8,norm_add_le->T0,IsOpen->T1,Disjoint->T3,sub_self->T4,mem_interior_iff_mem_nhds->T5,tendsto_atTop_add_const_right->T6,tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within->U0,zero_lt_one->U2,continuous_neg->U6,tendsto_natCast_atTop_atTop->U7,zero_add->U8,isClosed_biUnion_finset->U9,IntervalIntegrable->V2,pow_nonneg->W2,HasDerivAt->W3,inv_mul_lt_iff₀->W4,isClosed_le->X2,div_le_one->Y3,ContinuousAt->Y8,lt_or_gt_of_ne->Z0,smul_zero->Z2,mul_lt_mul_of_pos_left->Z6,Submodule->a3,one_ne_zero->a4,le_refl->a5,if_neg->a6,eq_or_lt_of_le->a9,add_sub_cancel_right->b3,subset_convexHull->b9,norm_sub_le->c4,div_self->d3,smul_add->d4,if_pos->d5,isOpen_lt->d6,mul_left_cancel₀->e7,finrank_top->f0,div_le_div_of_nonneg_right->f5,div_pos_of_neg_of_neg->f6,le_abs_self->f7,nsmul_eq_mul->f8,le_trans->f9,inner_zero_left->g0,inv_mul_le_iff₀->g5,add_assoc->g6,finrank_span_le_card->g8,intervalIntegrable_const->i2,norm_neg->i3,inner_add_left->i4,innerSL_apply_apply->i7,le_max_left->i8,mul_assoc->j1,le_csSup->m4,inner_sub_right->m5,div_lt_one->n4,div_lt_div_iff₀->n5,eq_sub_of_add_eq'->n6,le_max_right->o4,add_smul->o5,star_trivial->o6,eq_sub_of_add_eq->w4,ENNReal->x1,innerSL->x2,norm_zero->x3,sub_sub_cancel_left->x4,one_mul->x5,dif_pos->x6,map_zero->y5,smul_sub->y6,le_total->y7,inner_add_right->y8,le_of_tendsto_of_tendsto->z4,one_div_mul_cancel->z5,mul_pow->zf,max_eq_right->zg,mul_lt_mul_of_pos_right->zh,div_eq_mul_inv->zk,continuous_const_smul->vi,pow_ne_zero->vj,norm_add_sq_real->vk,tendsto_add_atTop_nat->vl,Int->vo,half_le_self->vv,sub_add_cancel->jl,two_ne_zero->js,abs_lt->jt,add_comm->jz,lt_div_iff₀->xa,zero_smul->xb,lt_irrefl->xc,exists_nat_gt->xd,sub_le_sub_right->xt,zero_pow->Qa,smul_neg->Qb,zero_mul->Qc,sq_abs->Qk,add_sub_cancel->Qm,sub_neg_eq_add->Qn,abs_nonneg->Qv,sq_pos_of_pos->Qw,lt_trichotomy->Qx,isOpen_iUnion->Qy,sub_smul->Zc,mul_comm->Zd,closure->Zp,pow_pos->Zq,abs_neg->Zr,one_pos->Vs,abs_div->Vt,norm_one->Kk,map_sum->Ky,one_div->Kz,abs_mul->Ja,isCompact_sphere->Jn,neg_smul->Jp,div_lt_iff₀'->Jr,neg_add_cancel->Js
abbrev G (d:D5):=EuclideanSpace C (Fin d)
private abbrev E5 (d:D5):=G d →ₗ[C] C
private def I7 {d:D5} (e f:A5 (G d)):Prop:=
  (⋃t∈f,(λx=>t+x) '' e)=univ /\
  ∀t∈f,∀g∈f,t≠g->
    T3 (M ((λx=>t+x) '' e)) (M ((λx=>g+x) '' e))
private lemma B7 {d:D5}(t:G d)(e:A5 (G d)):M ((λx=>t+x) '' e)=(λx=>t+x) '' M e:=by exact(a0 t).image_interior e |>.symm
private lemma isTiling_translate {d:D5}{e f:A5 (G d)}(g:G d)(h:I7 e f):I7 ((λx=>x-g) '' e) f:=by
 have m:∀t:G d,(λx=>t+x) '' ((λx=>x-g) '' e)=(λy=>y-g) '' ((λx=>t+x) '' e):=(by intro t;ext z;simp only[C7];constructor;{rintro⟨_,⟨p,l,rfl⟩,rfl⟩;exact⟨t+p,⟨p,l,rfl⟩,by abel⟩};{rintro⟨_,⟨p,l,rfl⟩,rfl⟩;exact⟨p-g,⟨p,l,rfl⟩,by abel⟩});refine⟨?_,?_⟩
 . ext z;simp only[I1,m6,iff_true];have hz:z+g∈⋃t∈f,(λx=>t+x) '' e:=by rw[h.1];trivial
   rcases mem_iUnion₂.mp hz with⟨t,ht,p,l,n⟩;refine⟨t,ht,p-g,⟨p,l,rfl⟩,?_⟩;dsimp only at n ⊢;rw[<-add_sub_assoc,n,b3]
 {intro t ht w h0 o;rw[m t,m w];have j:(λy:G d=>y-g)=vf (-g):=(by ext y;simp[M7]);rw[j,<-(vf (-g)).image_interior,<-(vf (-g)).image_interior];exact d7 (vf (-g)).injective (h.2 t ht w h0 o)}
private lemma zl {d:D5}(e:A6 (G d))(g:G d):(λx=>x-g) '' H C (e:A5 (G d))=H C ((e.image (λx=>x-g):A6 (G d)):A5 (G d)):=by
 classical
 let f:G d →ᵃ[C] G d:=AffineMap.const C (G d) (-g)+AffineMap.id C (G d);have j:(f:G d->G d)=λx=>x-g:=by ext x;simp[f,M7,jz]
 rw[<-j,Finset.coe_image,<-n2]
private lemma d8 {d:D5}{e f:A5 (G d)}{r:C}(_hr:0< r)(l:A7 (0:G d) r⊆M e)(n:∀t∈f,∀g∈f,t≠g->T3 (M ((λx=>t+x) '' e)) (M ((λx=>g+x) '' e))){t g:G d}(ht:t∈f)(h2:g∈f)(h1:t≠g):2*r≤‖t-g‖:=by by_contra w;push Not at w;let m:G d:=(2:C)⁻¹•(t+g);have h0:m∈M ((λx=>t+x) '' e):=(by rw[B7];refine⟨m-t,l ?_,by abel⟩;rw[A4,B5];have j:m-t=(2:C)⁻¹•(g-t):=(by dsimp only[m];rw[d4,y6];module);rw[j,C5,W (by positivity),norm_sub_rev];linarith);have o:m∈M ((λx=>g+x) '' e):=(by rw[B7];refine⟨m-g,l ?_,by abel⟩;rw[A4,B5];have j:m-g=(2:C)⁻¹•(t-g):=(by dsimp only[m];rw[d4,y6];module);rw[j,C5,W (by positivity)];linarith);exact D7.mp (n t ht g h2 h1) h0 o
private lemma z7 {d:D5}{e:A5 (G d)}{g:C}(n:0< g)(j:∀t∈e,∀w∈e,t≠w->g≤‖t-w‖):DiscreteTopology e:=by rw[discreteTopology_iff_isOpen_singleton];intro⟨t,ht⟩;rw[H2];intro⟨x,hx⟩ m;have l:x=t:=C3 Vj m;refine⟨g,n,?_⟩;intro⟨y,hy⟩ f;simp only[A4,Subtype.dist_eq,B9]at f;rw[l]at f;rw[mem_singleton_iff];apply Vk;by_contra o;have h0:=j y hy t ht o;linarith
private lemma T7 {d:D5}{f K:A5 (G d)}{δ : C}(h9:0< δ)(hK:V9 K)(h4:∀t∈f,∀t'∈f,t≠t'->δ≤‖t-t'‖):(f∩K).Finite:=by
 obtain⟨g,hR⟩:=hK.subset_closedBall 0;have h5:C4 (A1 (0:G d) g):=H8 0 g
 have j:O5 f:=by
  rw[<-isSeqClosed_iff_isClosed];intro u l hu w;have hlim':=Vo.mp w;obtain⟨e,hN⟩:=hlim' (δ / 2) (by positivity);have o:∀n≥ e,u n=u e:=(by intro n hn;by_contra m;have h1:=h4 (u n) (hu n) (u e) (hu e) m;have h2:=hN n hn;have h3:=hN e le_rfl;have hc:‖u n-u e‖≤ dist (u n) l+dist (u e) l:=(by rw[<-B9];exact dist_triangle_right (u n) (u e) l);linarith);have h8:u =ᶠ[M8] λ_=>u e:=Filter.eventually_atTop.mpr ⟨e,o⟩
  have hl:l=u e:=tendsto_nhds_unique w (tendsto_const_nhds.congr' h8.symm);rw[hl];exact hu e
 have h7:(A1 (0:G d) g∩f).Finite:=by
  have h0:C4 (A1 (0:G d) g∩f):=h5.inter_right j
  have h6:DiscreteTopology (A1 (0:G d) g∩f:A5 (G d)):=
   z7 h9 (λa ha b hb m=>h4 a ha.2 b hb.2 m)
  exact h0.finite (@DiscreteTopology.isDiscrete _ _ _ h6)
 exact h7.subset (λx hx=>⟨hR hx.2,hx.1⟩)
private lemma ju {d:D5}{e f K:A5 (G d)}{r:C}(hr:0< r)(m:A7 (0:G d) r⊆M e)(hP:V9 e)(hK:V9 K)(n:∀t∈f,∀w∈f,t≠w->T3 (M ((λx=>t+x) '' e)) (M ((λx=>w+x) '' e))):{t∈f|(((λx=>t+x) '' e)∩K).Nonempty}.Finite:=by
 obtain⟨g,l⟩:=hP.subset_closedBall 0;obtain⟨j,o⟩:=hK.subset_closedBall 0
 have h0:{t∈f|(((λx=>t+x) '' e)∩K).Nonempty}⊆f∩A1 (0:G d) (g+j):=by
  rintro t ⟨ht,y,⟨p,hp,rfl⟩,h1⟩;refine⟨ht,?_⟩;rw[B1,B5];have h6:‖p‖≤ g:=by simpa[B1,B5]using l hp
  have h5:‖t+p‖≤ j:=by simpa[B1,B5]using o h1
  have h4:‖t‖≤‖t+p‖+‖p‖:=by
   calc ‖t‖=‖(t+p)-p‖:=by rw[b3]
    _≤‖t+p‖+‖p‖:=c4 _ _
  linarith
 refine(T7 (by positivity) (Y9) (λt ht w h3 h2=>d8 hr m n ht h3 h2)).subset h0
private def R7 {d:D5} (e:A6 (G d)) (f:E5 d):Prop:=
  (∀v∈e,f v≤1)/\B6 C {v:G d|v∈e/\f v=1}=⊤
private lemma F2 {d:D5}(n:1≤ d){e:A6 (G d)}{j:E5 d}(h:R7 e j):j≠0:=by intro m;have g:{v:G d|v∈e/\j v=1}=∅:=(by ext v;simp[m]);have f:=h.2;rw[g,Zz]at f;have l:F0 C (⊤:a3 C (G d))=d:=(by rw[f0,C9]);rw[<-f,finrank_bot]at l;omega
private lemma o9 {d:D5}{e:A6 (G d)}{f g:E5 d}(l:R7 e f)(_h₂ : R7 e g)(o:{v:G d|v∈e/\f v=1}={v:G d|v∈e/\g v=1}):f=g:=by
 apply R6;intro x;have hx:x∈B6 C {v:G d|v∈e/\f v=1}:=by rw[l.2];trivial
 have j:B6 C {v:G d|v∈e/\f v=1}≤ U (f-g):=(by rw[b1];intro v m;have w:v∈{v:G d|v∈e/\g v=1}:=o▸m;simp[O2,m.2,w.2]);have n:=j hx;simp only[O2,o3,sub_eq_zero]at n;exact n
private lemma jm {d:D5}(e:A6 (G d)):{f:E5 d|R7 e f}.Finite:=by
 classical
 let g:(E5 d)->A6 (G d):=(λf=>e.filter (λv=>f v=1));have m:Set.InjOn g {f|R7 e f}:=(by intro h0 n o l w;apply o9 n l;ext v;have hv:=Finset.ext_iff.mp w v;simpa[g,B]using hv);have j:g '' {f|R7 e f}⊆(e.powerset:A5 (A6 (G d))):=(by rintro _ ⟨f,_,rfl⟩;exact T9.mpr (Finset.mem_powerset.mpr (Y7 _ e)));exact Set.Finite.of_finite_image ((e.powerset.finite_toSet).subset j) m
private lemma zi {d:D5}{e:A6 (G d)}{f:E5 d}(n:∀v∈e,f v≤1){x:G d}(l:x∈H C (e:A5 (G d))):f x≤1:=by have g:H C (e:A5 (G d))⊆{y|f y≤1}:=(by apply convexHull_min;{intro v j;exact n v j};{intro a ha b m u v w j o;simp only[D1,B4,X,P]at ha m ⊢;nlinarith});exact g l
private lemma T8 {d:D5} (e:A5 (G d)) :
    H C e⊆(B6 C e:A5 (G d)):=
  convexHull_min I9 (B6 C e).convex
private lemma R2 {d:D5}{e:A6 (G d)}{g:E5 d}(hF:∀v∈e,g v≤1){x:G d}(hx:x∈H C (e:A5 (G d)))(h1:g x=1):x∈H C {v:G d|v∈e/\g v=1}:=by
 classical
 rw[xx]at hx;rcases hx with⟨w,o,h2,rfl⟩;have h3:∀v∈e,0< w v->g v=1:=(by intro v j h5;by_contra m;have h7:g v<1:=G1 (hF v j) m;have h0:∑u∈e,w u*g u< ∑u∈e,w u*1:=(by apply Kc;{intro u hu;exact E4 (hF u hu) (o u hu)};{exact⟨v,j,Z6 h7 h5⟩});have h1':∑u∈e,w u*g u=1:=(by have:=h1;rw[j3 _ id h2,Ky]at this;simpa[X,P]using this);simp only[L5]at h0;linarith);let f:=e.filter (λv=>g v=1);have hS:(f:A5 (G d))={v:G d|v∈e/\g v=1}:=by ext v;simp[f]
 have h6:∑y∈f,w y=1:=by
  rw[<-h2];apply Kd (Y7 _ _);intro v j h4;have m:g v≠1:=by simpa[f,j]using h4
  have n:w v≤0:=(by by_contra l;push Not at l;exact m (h3 v j l));exact M1 n (o v j)
 rw[<-hS,xx];refine⟨w,λv j=>o v (B.mp j).1,h6,?_⟩;rw[j3 _ id h2,j3 _ id h6];apply Kd (Y7 _ _);intro v j h4;have m:g v≠1:=by simpa[f,j]using h4
 have h8:w v=0:=(by have n:w v≤0:=(by by_contra l;push Not at l;exact m (h3 v j l));exact M1 n (o v j));simp[h8]
private lemma y9 {d:D5}{e:A6 (G d)}(n:(0:G d)∈M (H C (e:A5 (G d)))):B6 C (e:A5 (G d))=⊤:=by
 obtain⟨r,o,f⟩:=F5.mp (T5.mp n);rw[eq_top_iff];intro x _;by_cases m:x=0;{subst m;exact O4 _}
 . have l:0<‖x‖:=norm_pos_iff.mpr m;let t:C:=r/(2*‖x‖);have ht:0< t:=by positivity
   have j:t•x∈H C (e:A5 (G d)):=by apply f;rw[A4,B5,C5,W ht.le];dsimp only[t];field_simp[l.ne'];linarith
   have g:t•x∈B6 C (e:A5 (G d)):=
    T8 (e:A5 (G d)) j
   have:x=t⁻¹•(t•x):=(by rw[F8,E8 ht.ne',H4]);rw[this];exact I6 _ _ g
private lemma X9 {d:D5}(e:a3 C (G d))(o:e≠⊤):∃μ : E5 d,μ≠0/\∀x∈e,μ x=0:=by have f:eᗮ≠⊥:=(by intro g;apply o;rw[<-e.orthogonal_orthogonal,g,Submodule.bot_orthogonal_eq_top]);obtain⟨v,l,j⟩:=V0 f;refine⟨(x2 C v).toLinearMap,?_,?_⟩;{intro m;have:=LinearMap.congr_fun m v;simp at this;exact j this};{intro x n;exact(Submodule.mem_orthogonal e v).mp l x n |>.symm▸O1 v x▸rfl}
private lemma o2 {d:D5}{e:A6 (G d)}(h0:(0:G d)∈M (H C (e:A5 (G d)))){o:G d}(hp:o∈H C (e:A5 (G d)))(h7:E5 d)(hq:∀v∈e,h7 v≤1)(hn:h7 o=1):∃m:E5 d,R7 e m/\m o=1:=by
 classical
 have hi:B6 C (e:A5 (G d))=⊤:=y9 h0
 suffices h:∀k:D5,∀m:E5 d,(∀v∈e,m v≤1)->m o=1->d-F0 C (B6 C {v:G d|v∈e/\m v=1})≤ k->∃l:E5 d,R7 e l/\l o=1 by
  exact h d h7 hq hn (Nat.sub_le d _)
 intro k
 induction k with
 | zero=>
  intro m hF h1 k7;set f:=B6 C {v:G d|v∈e/\m v=1};have k3:f=⊤:=(by apply Qr;rw[C9];have ka:F0 C f≤ d:=(by simpa[C9]using zs f);omega);exact⟨m,⟨hF,k3⟩,h1⟩
 | succ k ih=>
  intro m hF h1 k7;set j:A5 (G d):={v:G d|v∈e/\m v=1};set f:=B6 C j;by_cases hW:f=⊤;{exact⟨m,⟨hF,hW⟩,h1⟩}
  . obtain⟨h6,he,h3⟩:=X9 f hW
    have hk:∃v∈e,h6 v≠0:=by
     by_contra hj;push Not at hj;apply he;apply R6;intro x;have hx:x∈B6 C (e:A5 (G d)):=by rw[hi];trivial
     have k0:B6 C (e:A5 (G d))≤ U h6:=(by rw[b1];intro v hv;exact hj v hv);exact k0 hx
    obtain⟨μ,h4,hf⟩:∃μ : E5 d,(∀x∈f,μ x=0)/\∃v∈e,0< μ v:=by
     rcases hk with⟨v,hv,k6⟩;rcases Z0 k6 with kd|k5;{exact⟨-h6,λx hx=>by simp[h3 x hx],v,hv,by simp;linarith⟩};{exact⟨h6,h3,v,hv,k5⟩}
    let g:A6 (G d):=e.filter (λv=>0< μ v);have hz:g.Nonempty:=(by rcases hf with⟨v,hv,k2⟩;exact⟨v,B.mpr ⟨hv,k2⟩⟩);let hb:G d->C:=(λv=>(1-m v) / μ v);obtain⟨n,h8,hd⟩:=Finset.exists_min_image g hb hz;have h5:n∈e:=(B.mp h8).1;have h2:0< μ n:=(B.mp h8).2;have w:n∉f:=(λk1=>h2.ne' (h4 n k1));have hg:m n<1:=(by refine G1 (hF n h5) ?_;intro hh;exact w (I9 ⟨h5,hh⟩));set t:C:=hb n;have hl:0< t:=M3 (by linarith) h2;let l:E5 d:=m+t•μ;have hF':∀v∈e,l v≤1:=(by intro v hv;simp only[l,G9,C8,P];by_cases hc:0< μ v;{have k8:v∈g:=B.mpr ⟨hv,hc⟩;have hw:=hd v k8;have kb:t * μ v≤1-m v:=(P2 hc).mp hw;linarith};{push Not at hc;have kc:t * μ v≤0:=S8 hl.le hc;have k9:=hF v hv;linarith});have hu:j⊆{v:G d|v∈e/\l v=1}:=(by intro v hv;refine⟨hv.1,?_⟩;simp only[l,G9,C8,P];rw[h4 v (I9 hv),L7,I4,hv.2]);have ho:o∈f:=T8 j (R2 hF hp h1);have h1':l o=1:=(by simp only[l,G9,C8,P];rw[h4 o ho,L7,I4,h1]);have h9:n∈{v:G d|v∈e/\l v=1}:=(by refine⟨h5,?_⟩;simp only[l,G9,C8,P,t,hb];field_simp[h2.ne'];ring);have hr:f< B6 C {v:G d|v∈e/\l v=1}:=by rw[lt_iff_le_and_ne];refine⟨Submodule.span_mono hu,?_⟩;intro hh;exact w (hh▸I9 h9)
    have k4:F0 C f< F0 C (B6 C {v:G d|v∈e/\l v=1}):=
     w9 hr
    exact ih l hF' h1' (by omega)
private lemma j8 {d:D5}{g:A6 (G d)}(h0:(0:G d)∈M (H C (g:A5 (G d)))){x:G d}(hx:x∉H C (g:A5 (G d))):∃hj:E5 d,R7 g hj/\1< hj x:=by
 set e:=H C (g:A5 (G d));have h8:K8 C e:=Q7 C _;have k9:C4 e:=g.finite_toSet.isCompact_convexHull (𝕜:=C);have k7:O5 e:=k9.isClosed;have hf:(0:G d)∈e:=A8 h0;obtain⟨r,hr,hw⟩:=F5.mp (T5.mp h0);have kn:x≠0:=λh=>hx (h▸hf)
 let j:A5 C:={t:C|0≤ t/\t•x∈e};have ke:(0:C)∈j:=⟨le_rfl,by simpa using hf⟩
 have he:BddAbove j:=by
  refine⟨1,?_⟩;rintro t ⟨kw,kr⟩;by_contra h6;push Not at h6;have h4:0< t:=by linarith
  have h3:(1:C)•x∈e:=by
   have hd:=h8 hf kr (a:=1-1/t) (b:=1/t)
    (by rw[sub_nonneg];exact(Y3 h4).mpr h6.le) (by positivity) (by ring)
   have hh:(1-1/t)•(0:G d)+(1/t)•(t•x)=(1:C)•x:=(by rw[Z2,U8,F8,z5 h4.ne']);rwa[hh]at hd
  rw[H4]at h3;exact hx h3
 set l:C:=sSup j;have h5:0< l:=(by have kb:0<‖x‖:=norm_pos_iff.mpr kn;have h3:r/(2*‖x‖)∈j:=(by refine⟨by positivity,hw ?_⟩;rw[A4,B5,C5,W (by positivity)];field_simp[kb.ne'];linarith);exact D9 (by positivity) (m4 he h3))
 have hk:l≤1:=csSup_le ⟨0,ke⟩ (λt ht=>by
  by_contra h6;push Not at h6;have h4:0< t:=by linarith
  have h3:x∈e:=by
   have hd:=h8 hf ht.2 (a:=1-1/t) (b:=1/t)
    (by rw[sub_nonneg];exact(Y3 h4).mpr h6.le) (by positivity) (by ring)
   have hh:(1-1/t)•(0:G d)+(1/t)•(t•x)=x:=(by rw[Z2,U8,F8,z5 h4.ne',H4]);rwa[hh]at hd
  exact hx h3)
 have m:l•x∈e:=by
  have kh:O5 j:=
   isClosed_Ici.inter (k7.preimage (continuous_id.smul A9))
  exact(kh.csSup_mem ⟨0,ke⟩ he).2
 have hg:l<1:=(by refine G1 hk ?_;intro hh;rw[hh,H4]at m;exact hx m);have hc:∀t:C,l< t->t•x∉e:=by intro t ht h3;have kx:t≤ l:=m4 he ⟨by linarith,h3⟩;linarith
 have ko:∀n:D5,∃f:G d →L[C] C,‖f‖=1/\∀y∈e,f y< f ((l+1/((n:C)+1))•x):=by
  intro n
  have kj:(l+1/((n:C)+1))•x∉e:=
   hc _ (by
    have kv:(0:C)<1/((n:C)+1):=(by positivity);linarith)
  obtain⟨f,u,kg,kf⟩:=geometric_hahn_banach_closed_point h8 k7 kj;have kt:f≠0:=(by intro k4;have h1:=kg 0 hf;simp[k4]at h1 kf;linarith);have k5:0<‖f‖:=norm_pos_iff.mpr kt;refine⟨‖f‖⁻¹•f,?_,?_⟩;{rw[C5,W (inv_nonneg.mpr k5.le),E8 k5.ne']};{intro y hy;simp only[FunLike.coe_smul,Pi.smul_apply,P];exact Z6 ((kg y hy).trans kf) (inv_pos.mpr k5)}
 choose fn hn k2 using ko;have k1:C4 (Zw (0:G d →L[C] C) 1):=Jn 0 1;have k0:∀n,fn n∈Zw (0:G d →L[C] C) 1:=(by intro n;simp[hn n]);obtain⟨f,ka,φ,hp,h9⟩:=k1.tendsto_subseq k0;have hb:‖f‖=1:=by simpa using ka
 have hq:∀y∈e,f y≤ f (l•x):=by
  intro y hy
  have k8:J3 (λn=>fn (φ n) y) M8 (𝓝 (f y)):=
   (Kp C C y).continuous.tendsto f |>.comp h9
  have k3:J3 (λn=>fn (φ n) ((l+1/((φ n:C)+1))•x)) M8
   (𝓝 (f (l•x))):=by
   have kl:J3 (λn=>(l+1/((φ n:C)+1))•x) M8 (𝓝 (l•x)):=by
    have ki:J3 (λn:D5=>(1:C)/((φ n:C)+1)) M8 (𝓝 0):=
     (tendsto_one_div_add_atTop_nhds_zero_nat).comp hp.tendsto_atTop
    simpa using (tendsto_const_nhds.add ki).smul_const x
   have kq:L2 (λp:(G d →L[C] C) × G d=>p.1 p.2):=
    isBoundedBilinearMap_apply.continuous
   exact(kq.tendsto (f,l•x)).comp (h9.prodMk_nhds kl)
  exact z4 k8 k3 (M4 λn=>(k2 (φ n) y hy).le)
 have hi:0< f (l•x):=by
  have km:f≠0:=by intro k4;rw[k4,x3]at hb;norm_num at hb
  obtain⟨z,hz⟩:∃z:G d,f z≠0:=by
   by_contra k6;push Not at k6;exact km (Kq k6)
  obtain⟨w,hu⟩:∃w:G d,0< f w:=by
   rcases Z0 hz with ky|h6;{exact⟨-z,by simp;linarith⟩};{exact⟨z,h6⟩}
  have kk:w≠0:=(λh=>by simp[h]at hu);have kp:0<‖w‖:=norm_pos_iff.mpr kk;let s:C:=r/(2*‖w‖);have hs:0< s:=(by positivity);have ku:s•w∈e:=(by apply hw;rw[A4,B5,C5,W hs.le];dsimp only[s];field_simp[kp.ne'];linarith);have h1:=hq (s•w) ku;have h2:0< f (s•w):=(by rw[X,P];exact I3 hs hu);linarith
 let o:E5 d:=(f (l•x))⁻¹•f.toLinearMap;have hl:∀v∈g,o v≤1:=(by intro v hv;simp only[o,C8,Q3,P];have ks:v∈e:=b9 C (g:A5 (G d)) hv;rw[g5 hi,L5];exact hq v ks);have ho:o (l•x)=1:=(by simp only[o,C8,Q3,P];exact E8 hi.ne');obtain⟨hj,kd,h7⟩:=o2 h0 m o hl ho;refine⟨hj,kd,?_⟩;rw[X,P]at h7;have kc:hj x=l⁻¹:=(by field_simp[h5.ne']at h7 ⊢;linarith);rw[kc];exact one_lt_inv₀ h5 |>.mpr hg
private noncomputable def J {d:D5} (e:A6 (G d)):A6 (E5 d):=
  (jm e).toFinset
private lemma F3 {d:D5} {e:A6 (G d)} {f:E5 d} :
    f∈J e↔R7 e f:=
  Set.Finite.mem_toFinset _
private lemma A0 {d:D5}{e:A6 (G d)}(m:(0:G d)∈M (H C (e:A5 (G d))))(x:G d):x∈H C (e:A5 (G d))↔∀g∈J e,g x≤1:=by constructor;{intro j g f;exact zi (F3.mp f).1 j};{intro l;by_contra j;obtain⟨g,f,n⟩:=j8 m j;have o:=l g (F3.mpr f);linarith}
private lemma G3 {d:D5}(hd:1≤ d){e:A6 (G d)}(h0:(0:G d)∈M (H C (e:A5 (G d))))(x:G d):x∈M (H C (e:A5 (G d)))↔∀g∈J e,g x<1:=by
 constructor
 . intro hx g j;have h7:g x≤1:=(A0 h0 x).mp (A8 hx) g j;refine G1 h7 ?_;intro h5;have h6:=F2 hd (F3.mp j)
   obtain⟨w,hw⟩:∃w:G d,0< g w:=by
    have:∃z,g z≠0:=(by by_contra h;push Not at h;exact h6 (R6 h));rcases this with⟨z,hz⟩;rcases Z0 hz with o|h4;{exact⟨-z,by simp;linarith⟩};{exact⟨z,h4⟩}
   obtain⟨ε,hb,n⟩:=F5.mp (T5.mp hx);have h3:w≠0:=λh=>by simp[h]at hw
   have h8:0<‖w‖:=norm_pos_iff.mpr h3;let t:C:=ε / (2*‖w‖);have ht:0< t:=(by positivity);have h2:x+t•w∈H C (e:A5 (G d)):=(by apply n;rw[A4,B9,G5,C5,W ht.le];dsimp only[t];field_simp[h8.ne'];linarith);have hle':=(A0 h0 _).mp h2 g j;rw[B4,X,P,h5]at hle';have:0< t*g w:=I3 ht hw;linarith
 . intro h1;let f:A5 (G d):=⋂g∈J e,{y:G d|g y<1}
   have l:T1 f:=
    P7 λg _=>
     d6 (Y g) A9
   have m:f⊆H C (e:A5 (G d)):=(by intro y hy;rw[A0 h0];intro g j;have o:g y<1:=Set.mem_iInter₂.mp hy g j;exact le_of_lt o);have h9:x∈f:=(by simpa[f]using h1);exact K1 m l h9
private lemma K7 {d:D5}(hd:1≤ d){f:A6 (G d)}(_h0:(0:G d)∈M (H C (f:A5 (G d)))){l:E5 d}(h2:l∈J f):∃x∈H C (f:A5 (G d)),l x=1/\∀g∈J f,g≠l->g x<1:=by
 classical
 let e:A6 (G d):=f.filter (λv=>l v=1);have o:(e:A5 (G d))={v:G d|v∈f/\l v=1}:=(by ext v;simp[e]);have he:e.Nonempty:=(by by_contra h8;rw[U5]at h8;have n:=(F3.mp h2).2;rw[<-o,h8,Finset.coe_empty,Zz]at n;have h9:F0 C (⊤:a3 C (G d))=d:=(by rw[f0,C9]);rw[<-n,finrank_bot]at h9;omega);have j:(0:C)< e.card:=zt.mpr he.card_pos;let x:G d:=(e.card:C)⁻¹•∑v∈e,v
 have hh:x∈H C (f:A5 (G d)):=by
  refine convexHull_mono (λv (m:v∈(e:A5 (G d)))=>
   (B.mp (T9.mp m)).1) ?_
  rw[xx];refine⟨λ_=>(e.card:C)⁻¹,λ_ _=>by positivity,?_,?_⟩;{simp[j.ne']}
  . have h4:∑_v∈e,(e.card:C)⁻¹ = 1:=by simp[j.ne']
    rw[j3 _ id h4,<-Finset.smul_sum]
    rfl
 have h3:l x=1:=by
  simp only[x,X,Ky,P]
  have hc:∑v∈e,l v=(e.card:C):=by
   calc ∑v∈e,l v=∑_v∈e,(1:C):=
         E3 rfl λv m=>(B.mp m).2
    _=e.card:=by simp
  rw[hc,E8 j.ne']
 refine⟨x,hh,h3,λg h5 hg=>?_⟩
 have h6:∀v∈e,g v≤1:=λv m=>
  (F3.mp h5).1 v (B.mp m).1
 have h1:∃v∈e,g v<1:=by
  by_contra w;push Not at w;have hf:∀v∈e,g v=1:=λv m=>M1 (h6 v m) (w v m)
  apply hg;apply R6;intro y;have hy:y∈B6 C (e:A5 (G d)):=(by rw[o,(F3.mp h2).2];trivial);have hb:B6 C (e:A5 (G d))≤ U (g-l):=(by rw[b1];intro v m;have h7:v∈e:=m;simp[O2,hf v h7,(B.mp h7).2]);have h0:=hb hy;simp only[O2,o3,sub_eq_zero]at h0;exact h0
 simp only[x,X,Ky,P];rw[W4 j,L5]
 calc ∑v∈e,g v< ∑_v∈e,(1:C):=Kc h6 h1
  _=e.card:=by simp
private noncomputable def K3 {m:D5}(hm:1≤ m)(e:G m)(_he:‖e‖=1):G m ≃ₗᵢ[C] G m:=by
 classical
 let d:G m:=C2 ⟨0,hm⟩ (1:C);by_cases h:e=d;{exact LinearIsometryEquiv.refl C (G m)}
 . let w:G m:=e-d;have n:w≠0:=sub_ne_zero.mpr h;have j:‖w‖^2≠0:=vj 2 (norm_ne_zero_iff.mpr n)
   let f:G m →ₗ[C] G m:=
    LinearMap.id-((2/‖w‖^2)•(x2 C w).toLinearMap).smulRight w
   have g:∀x:G m,‖f x‖=‖x‖:=(by intro x;have h0:‖f x‖^2=‖x‖^2:=(by simp only[f,o3,Vl,Zj,C8,Q3,i7,P];rw[norm_sub_sq_real,C5,L1,zf,Qk,F6,O1 x w];field_simp[j];ring);nlinarith[B8 (f x),B8 x]);have l:∀x:G m,f (f x)=x:=(by intro x;simp only[f,o3,Vl,Zj,C8,Q3,i7,P];rw[m5,F6,G2];have o:(2/‖w‖^2*(E1 C w x-2/‖w‖^2*E1 C w x*‖w‖^2)) = -(2/‖w‖^2*E1 C w x):=(by field_simp[j];ring);rw[o,Jp,Qn,jl]);exact { toLinearEquiv:=LinearEquiv.ofInvolutive f l,norm_map':=g }
private lemma N9 {m:D5}(hm:1≤ m)(e:G m)(l:‖e‖=1):K3 hm e l e=C2 ⟨0,hm⟩ (1:C):=by
 classical
 let d:G m:=C2 ⟨0,hm⟩ (1:C);have f:‖d‖=1:=(by simp[d]);dsimp only[K3];split_ifs with h;{simpa using h};{let w:G m:=e-d;have n:w≠0:=sub_ne_zero.mpr h;have g:‖w‖^2≠0:=vj 2 (norm_ne_zero_iff.mpr n);change e-(2/‖w‖^2*E1 C w e)•w=d;have j:2*E1 C w e=‖w‖^2:=(by dsimp only[w];rw[norm_sub_sq_real,inner_sub_left,G2,l,f,O1 d e];ring);have o:2/‖w‖^2*E1 C w e=1:=(by field_simp[g];linarith);rw[o,H4];dsimp only[w];abel}
private noncomputable def A (m:D5):G (m+1) ≃ₗ[C] C × G m where
  toFun x:=(x 0,d2 2 (λi:Fin m=>x i.succ))
  invFun p:=d2 2 (Jf p.1 (λi:Fin m=>p.2 i))
  map_add' x y:=by
    apply E0
    . rfl
    . ext i;rfl
  map_smul' c x:=by
    apply E0
    . rfl
    . ext i;rfl
  left_inv x:=by
    ext i
    refine Vp ?_ ?_ i
    . simp
    . intro j;simp
  right_inv p:=by
    apply E0
    . simp
    . ext i;simp
private lemma A3 {m:D5} (x:G (m+1)) :
    (A m x).1=x 0:=rfl
private lemma zm {m:D5} (x:G (m+1)) (i:Fin m) :
    (A m x).2 i=x i.succ:=rfl
private lemma Z {m:D5}(t:C)(y:G m):((A m).symm (t,y)) 0=t:=by simp[A]
private lemma G6 {m:D5}(t:C)(y:G m)(i:Fin m):((A m).symm (t,y)) i.succ=y i:=by simp[A]
private noncomputable def S5 (m:D5):G (m+1) ≃ₜ C × G m where
  toEquiv:=(A m).toEquiv
  continuous_toFun:=(A m).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun:=(A m).symm.toLinearMap.continuous_of_finiteDimensional
private lemma d1 (m:D5):MeasurePreserving (A m) O O:=by
 have f:MeasurePreserving (λx:G (m+1)=>Jg x) O O:=
  Zs (Fin (m+1))
 have g:MeasurePreserving (MeasurableEquiv.piFinSuccAbove (λ_:Fin (m+1)=>C) 0)
  O O:=
  volume_preserving_piFinSuccAbove (λ_:Fin (m+1)=>C) 0
 have j:MeasurePreserving
  (λp:C × (Fin m->C)=>(p.1,d2 2 p.2)) O O:=
  (MeasurePreserving.id O).prod (PiLp.volume_preserving_toLp (Fin m))
 have d:=(j.comp g).comp f;have e:(((λp:C × (Fin m->C)=>(p.1,d2 2 p.2)) ∘ ⇑(MeasurableEquiv.piFinSuccAbove (λ_:Fin (m+1)=>C) 0)) ∘ λx:G (m+1)=>Jg x) = ⇑(A m):=(by funext x;apply E0;{rfl};{ext i;simp[A,Fin.tail]});rwa[e]at d
private def D4 {m:D5} (d:A5 (G (m+1))) (t:C):A5 (G m):=
  {y:G m|(A m).symm (t,y)∈d}
private noncomputable def A2 {m:D5} (d:A5 (G (m+1))) (t:C):C:=
  (O (D4 d t)).toReal
private lemma F1 {m:D5}{d:A5 (G (m+1))}(n:C4 d)(t:C):C4 (D4 d t):=by
 have j:L2 (λy:G m=>(A m).symm (t,y)):=
  (A m).symm.toLinearMap.continuous_of_finiteDimensional.comp
   (continuous_const.prodMk D3)
 have w:O5 (D4 d t):=n.isClosed.preimage j;obtain⟨e,hR⟩:=n.isBounded.subset_closedBall 0
 have l:D4 d t⊆A1 (0:G m) e:=by
  intro y hy
  have f:(A m).symm (t,y)∈A1 (0:G (m+1)) e:=
   hR hy
  rw[B1,B5]at f ⊢
  have o:‖y‖≤‖(A m).symm (t,y)‖:=by
   rw[C0,C0];apply zp
   conv_rhs=>rw[J8]
   have g:∑i:Fin m,‖((A m).symm (t,y)) i.succ‖^2=∑i:Fin m,‖y i‖^2:=
    E3 rfl λi _=>by rw[G6]
   rw[g];linarith[P6 ‖((A m).symm (t,y)) 0‖]
  exact o.trans f
 exact(H8 (0:G m) e).of_isClosed_subset w l
private lemma R3 {m:D5}{d:A5 (G (m+1))}(o:K8 C d)(t:C):K8 C (D4 d t):=by
 intro e j f g a b ha w l;show (A m).symm (t,a•e+b•f)∈d
 have n:(t,a•e+b•f)=a•(t,e)+b•(t,f):=by
  apply E0
  . simp only[H3,Q8,P];have:a*t+b*t=t:=by linear_combination t*l
    exact this.symm
  {simp}
 rw[n,B4,X,X];exact o j g ha w l
private def Q6 {m:D5} (d e:A5 (G m)):A5 (G m):=
  {z:G m|∃a∈d,∃b∈e,z=a+b}
private lemma Qz {m:D5}(d e:A5 (G m)):(λp:G m × G m=>p.1+p.2) '' (d ×ˢ e)=Q6 d e:=by ext z;simp only[C7,mem_prod,Q6,D1,Prod.exists];constructor;{rintro⟨a,b,⟨ha,f⟩,rfl⟩;exact⟨a,ha,b,f,rfl⟩};{rintro⟨a,ha,b,f,rfl⟩;exact⟨a,b,⟨ha,f⟩,rfl⟩}
private lemma b4 {m:D5}{d e:A5 (G m)}(f:C4 d)(g:C4 e):C4 (Q6 d e):=by rw[<-Qz];exact(f.prod g).image (continuous_fst.add continuous_snd)
private lemma z8 {m:D5}{d e:A5 (G m)}(hA:K8 C d)(hB:K8 C e):K8 C (Q6 d e):=by rintro _ ⟨h1,g,w,l,rfl⟩ _ ⟨h0,j,o,f,rfl⟩ u v hu hv n;refine⟨u•h1+v•h0,hA g j hu hv n,u•w+v•o,hB l f hu hv n,?_⟩;module
private lemma Z8 {m:D5}{d e:A5 (G m)}(n:(M d).Nonempty)(o:(M e).Nonempty):(M (Q6 d e)).Nonempty:=by
 obtain⟨a,ha⟩:=n;obtain⟨b,w⟩:=o;obtain⟨j,g,f⟩:=F5.mp (T5.mp ha);refine⟨a+b,T5.mpr (F5.mpr ⟨j,g,?_⟩)⟩;intro z l;rw[A4,B9]at l;refine⟨z-b,f ?_,b,A8 w,by abel⟩;rw[A4,B9];have:z-b - a=z-(a+b):=by abel
 rw[this];exact l
private lemma zn {m:D5}(d e:A5 (G (m+1)))(f g:C):Q6 (D4 d f) (D4 e g)⊆D4 (Q6 d e) (f+g):=by rintro _ ⟨o,l,n,j,rfl⟩;refine⟨(A m).symm (f,o),l,(A m).symm (g,n),j,?_⟩;rw[<-B4];congr 1
private def m9 {m:D5} (d e:A5 (G m)):A5 (G m):=
  {z:G m|∃a∈d,∃b∈e,z=(2:C)⁻¹•(a+b)}
private lemma c6 {m:D5}(d e:A5 (G m)):m9 d e=(λz:G m=>(2:C)⁻¹•z) '' Q6 d e:=by ext z;simp only[m9,Q6,D1,C7];constructor;{rintro⟨a,ha,b,f,rfl⟩;exact⟨a+b,⟨a,ha,b,f,rfl⟩,rfl⟩};{rintro⟨_,⟨a,ha,b,f,rfl⟩,rfl⟩;exact⟨a,ha,b,f,rfl⟩}
private lemma z9 {m:D5}(d e:A5 (G m)):O (m9 d e)=X3 (((2:C)⁻¹)^m)*O (Q6 d e):=by rw[c6];change O ((2:C)⁻¹•Q6 d e)=_;rw[P5 _ (by positivity),C9,e4 (by positivity)]
private lemma a7 {m:D5}(d e:A5 (G m)):(O (Q6 d e)).toReal=(2:C)^m*(O (m9 d e)).toReal:=by have h:=C3 ENNReal.toReal (z9 d e);rw[K4,J1 (by positivity)]at h;rw[h,<-j1,<-zf];have f:(2:C)*(2:C)⁻¹ = 1:=(by norm_num);rw[f,one_pow,x5]
private lemma za {m:D5}{d:A5 (G m)}(f:(M d).Nonempty):0< O d:=by obtain⟨x,j⟩:=f;obtain⟨r,g,e⟩:=F5.mp (T5.mp j);exact D9 (z1 O x g) (G0 e)
private lemma C1 {m:D5} {d:A5 (G m)}
    (hAc:C4 d) (hAi:(M d).Nonempty):0<(O d).toReal:=
  ENNReal.toReal_pos (za hAi).ne' hAc.measure_lt_top.ne
private lemma W7 {m:D5}{d:A5 (G (m+1))}(hA:C4 d){u v:C}(hf:u≤ v)(h6:∀x∈d,x 0∈D8 u v):(O d).toReal=∫ t in u..v,A2 d t:=by
 have hb:=d1 m
 have hd:C4 ((A m) '' d):=
  hA.image (A m).toLinearMap.continuous_of_finiteDimensional
 have h1:N8 ((A m) '' d):=hd.isClosed.measurableSet
 have h7:(A m) ⁻¹' ((A m) '' d)=d:=
  Vz d (A m).injective
 have e:O d=O ((A m) '' d):=by
  conv_lhs=>rw[<-h7]
  exact hb.measure_preimage h1.nullMeasurableSet
 have j:O ((A m) '' d)=∫⁻ t:C,O (D4 d t):=(by rw[Va,Measure.prod_apply h1];apply lintegral_congr;intro t;congr 1;ext y;simp only[Set.mem_preimage,Set.mem_image,D4,D1];constructor;{rintro⟨x,he,h2⟩;have:x=(A m).symm (t,y):=(by rw[<-h2,X1]);rwa[<-this]};{intro hy;exact⟨(A m).symm (t,y),hy,D _ _⟩});have h4:∀t:C,t∉D8 u v->D4 d t=∅:=(by intro t ht;ext y;simp only[D4,D1,ja,iff_false];intro hy;have h0:=h6 _ hy;rw[Z]at h0;exact ht h0);have l:∫⁻ t:C,O (D4 d t)=∫⁻ t in xv u v,O (D4 d t):=(by have h8:∫⁻ t:C,O (D4 d t)=∫⁻ t in D8 u v,O (D4 d t):=(by symm;apply setLIntegral_eq_of_support_subset;intro t ht;by_contra f;simp[h4 t f]at ht);rw[h8];exact setLIntegral_congr Ioc_ae_eq_Icc.symm);have w:∀t:C,O (D4 d t)≠⊤:=(λt=>(F1 hA t).measure_lt_top.ne)
 have h5:c5 (A2 d) (xv u v) O:=by
  have g:AEMeasurable (λt=>O (D4 d t)) (volume.restrict (xv u v)):=by
   have hc:=Measurable.lintegral_prod_right' (ν:=(O:Measure (G m)))
    ((measurable_const (a:=(1:x1))).indicator h1)
   have h3:(λt:C=>O (D4 d t))=λt:C=>∫⁻ y:G m,Jo ((A m) '' d) (λ_=>1) (t,y):=by
    funext t;rw[<-lintegral_indicator_one (F1 hA t).isClosed.measurableSet];apply lintegral_congr;intro y;by_cases hy:y∈D4 d t
    . have h9:(t,y)∈(A m) '' d:=
       ⟨(A m).symm (t,y),hy,D _ _⟩
      simp[hy,h9]
    . have f:(t,y)∉(A m) '' d:=by
       rintro⟨x,he,h2⟩;apply hy;have:x=(A m).symm (t,y):=(by rw[<-h2,X1]);show (A m).symm (t,y)∈d;rwa[<-this]
      simp[hy,f]
   rw[h3];exact hc.aemeasurable
  refine⟨g.ennreal_toReal.aestronglyMeasurable,?_⟩;rw[HasFiniteIntegral];have o:∫⁻ t in xv u v,‖A2 d t‖ₑ = ∫⁻ t in xv u v,O (D4 d t):=(by apply lintegral_congr;intro t;rw[A2,Real.enorm_of_nonneg G7,Vd (w t)]);rw[o,<-l,<-j,<-e];exact hA.measure_lt_top
 rw[intervalIntegral.integral_of_le hf,e,j,l]
 have n:∫ x in xv u v,A2 d x=(∫⁻ t in xv u v,X3 (A2 d t)).toReal:=
  integral_eq_lintegral_of_nonneg_ae (M4 λ_=>G7)
   h5.aestronglyMeasurable
 rw[n];congr 1;apply lintegral_congr;intro t;exact(Vd (w t)).symm
private lemma vm {m:D5}{d:A5 (G (m+1))}(hA:C4 d){u v:C}(h9:u≤ v)(h3:∀x∈d,x 0∈D8 u v):∫ x in d,x 0=∫ t in u..v,t*A2 d t:=by
 have h8:=d1 m;let e:A5 (C × G m):=(A m) '' d;have o:C4 e:=hA.image (A m).toLinearMap.continuous_of_finiteDimensional;have w:N8 e:=o.isClosed.measurableSet
 have h1:∫ x in d,x 0=∫ p in e,p.1:=by
  have h5:(A m) ⁻¹' e=d:=
   Vz d (A m).injective
  have h4:MeasurableEmbedding (A m):=
   (S5 m).measurableEmbedding
  have j:=h8.setIntegral_preimage_emb h4 (λp:C × G m=>p.1) e;rw[h5]at j;exact j
 rw[h1,Va]
 have f:Integrable (λp:C × G m=>e.indicator (λq=>q.1) p)
  (volume.prod O):=by
  have n:N7 (λq:C × G m=>q.1) e:=continuous_fst.continuousOn;exact(n.integrableOn_compact o).integrable_indicator w
 rw[<-integral_indicator w,integral_prod _ f]
 have g:∀t:C,(∫ y:G m,e.indicator (λq:C × G m=>q.1) (t,y))=t*A2 d t:=by
  intro t
  have h2:(λy:G m=>e.indicator (λq:C × G m=>q.1) (t,y))=(D4 d t).indicator (λ_=>t):=by
   funext y;by_cases hy:y∈D4 d t
   . have h7:(t,y)∈e:=
      ⟨(A m).symm (t,y),hy,D _ _⟩
     simp[hy,h7]
   . have h6:(t,y)∉e:=by
      rintro⟨x,hd,hb⟩;apply hy;have:x=(A m).symm (t,y):=(by rw[<-hb,X1]);show (A m).symm (t,y)∈d;rwa[<-this]
     simp[hy,h6]
  rw[h2,integral_indicator_const _ (F1 hA t).isClosed.measurableSet,Qt,P,Zd,A2]
 simp_rw[g];rw[intervalIntegral.integral_of_le h9];have l:∀t:C,t∉D8 u v->t*A2 d t=0:=(by intro t ht;have hc:D4 d t=∅:=(by ext y;simp only[D4,D1,ja,iff_false];intro hy;have h0:=h3 _ hy;rw[Z]at h0;exact ht h0);simp[A2,hc]);rw[<-setIntegral_eq_integral_of_forall_compl_eq_zero (s:=D8 u v) l];exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
private lemma Z1 {m:D5} {d:A5 (G (m+1))}
    (hAc:C4 d) (hAv:K8 C d) (hAi:(M d).Nonempty) :
    let u:=sInf ((λx:G (m+1)=>x 0) '' d)
    let v:=sSup ((λx:G (m+1)=>x 0) '' d)
    u< v /\
    (∀x∈d,x 0∈D8 u v) /\
    (∀t∈N5 u v,(M (D4 d t)).Nonempty/\0< A2 d t) /\
    N7 (A2 d) (N5 u v):=by
 intro u v
 have hh:L2 (λx:G (m+1)=>x 0):=
  continuous_fst.comp (S5 m).continuous
 have n:C4 ((λx:G (m+1)=>x 0) '' d):=
  hAc.image hh
 have ko:d.Nonempty:=hAi.mono A8;have he:((λx:G (m+1)=>x 0) '' d).Nonempty:=ko.image _;have ka:u∈(λx:G (m+1)=>x 0) '' d:=n.sInf_mem he;have k9:v∈(λx:G (m+1)=>x 0) '' d:=n.sSup_mem he;obtain⟨pu,kb,k3⟩:=ka;obtain⟨pv,kc,k1⟩:=k9;dsimp only at k3 k1
 have hu:∀x∈d,x 0∈D8 u v:=λx hx=>
  ⟨csInf_le n.bddBelow ⟨x,hx,rfl⟩,m4 n.bddAbove ⟨x,hx,rfl⟩⟩
 obtain⟨f,kl⟩:=hAi;obtain⟨r,hr,h7⟩:=F5.mp (T5.mp kl);let h4:G (m+1):=C2 0 (1:C);have h5:‖h4‖=1:=by simp[h4]
 have h6:h4 0=1:=by simp[h4]
 have hd:u< f 0/\f 0< v:=by
  have kd:f-(r/2)•h4∈d:=(by apply h7;rw[A4,B9,x4,i3,C5,W (by positivity),h5,L5];linarith);have kg:f+(r/2)•h4∈d:=(by apply h7;rw[A4,B9,G5,C5,W (by positivity),h5,L5];linarith);have h1:=(hu _ kd).1;have h2:=(hu _ kg).2;have h1':(f-(r/2)•h4) 0=f 0-r/2:=(by simp[h6]);have h2':(f+(r/2)•h4) 0=f 0+r/2:=(by simp[h6]);rw[h1']at h1;rw[h2']at h2;constructor <;> linarith
 have ks:u< v:=hd.1.trans hd.2
 have h8:∀t∈N5 u v,(M (D4 d t)).Nonempty:=by
  intro t ⟨kz,ku⟩
  have h0:∀(q:G (m+1)) (s:C),0< s->A7 q s⊆d->q 0=t->(M (D4 d t)).Nonempty:=by
   intro q s hs kv hn;refine⟨(A m q).2,T5.mpr (F5.mpr ⟨s,hs,?_⟩)⟩;intro y hy;show (A m).symm (t,y)∈d;apply kv;rw[A4,B9]at hy ⊢;have kp:q=(A m).symm (t,(A m q).2):=(by have:(t,(A m q).2)=A m q:=(by apply E0;{rw[A3,hn]};{rfl});rw[this,X1]);rw[kp,<-E7,C0]
   have kq:∑i:Fin (m+1),‖((A m).symm ((t,y)-(t,(A m q).2))) i‖^2=‖y-(A m q).2‖^2:=by
    rw[J8];have h0':((A m).symm ((t,y)-(t,(A m q).2))) 0=0:=by change ((A m).symm (t-t,y-(A m q).2)) 0=0;rw[Z,T4]
    have kh:∑i:Fin m,‖((A m).symm ((t,y)-(t,(A m q).2))) i.succ‖^2=∑i:Fin m,‖(y-(A m q).2) i‖^2:=
     E3 rfl λi _=>by
      change ‖((A m).symm (t-t,y-(A m q).2)) i.succ‖^2=_;rw[G6]
    rw[h0',x3,Qa js,U8,kh,C0,Y4 (R5 λ_ _=>P6 _)]
   rw[kq,vw (B8 _)];exact hy
  by_cases km:t=f 0;{exact h0 f r hr h7 km.symm}
  . rcases Z0 km with l1|kx
    . let j:C:=(t-u)/(f 0-u);have l:0< j:=M3 (by linarith) (by linarith);have kj:j<1:=(n4 (by linarith)).mpr (by linarith);let q:G (m+1):=(1-j)•pu+j•f
      have hn:q 0=t:=by
       simp only[q,zq,g7,P,k3,j];have hb:f 0-u≠0:=by linarith
       field_simp[hb];ring
      refine h0 q (j*r) (I3 l hr) ?_ hn;intro x hx;rw[A4,B9]at hx;let y:G (m+1):=f+j⁻¹•(x-q);have kf:y∈d:=(by apply h7;rw[A4,B9,G5,C5,W (inv_nonneg.mpr l.le)];rw[W4 l];exact hx);have ho:x=(1-j)•pu+j•y:=(by simp only[y,q,d4,F8,H0 l.ne',H4];abel);rw[ho];exact hAv kb kf (by linarith) l.le (by ring)
    . let j:C:=(v-t)/(v-f 0);have l:0< j:=M3 (by linarith) (by linarith);have kj:j<1:=(n4 (by linarith)).mpr (by linarith);let q:G (m+1):=(1-j)•pv+j•f
      have hn:q 0=t:=by
       simp only[q,zq,g7,P,k1,j];have hb:v-f 0≠0:=by linarith
       field_simp[hb];ring
      refine h0 q (j*r) (I3 l hr) ?_ hn;intro x hx;rw[A4,B9]at hx;let y:G (m+1):=f+j⁻¹•(x-q);have kf:y∈d:=(by apply h7;rw[A4,B9,G5,C5,W (inv_nonneg.mpr l.le)];rw[W4 l];exact hx);have ho:x=(1-j)•pv+j•y:=(by simp only[y,q,d4,F8,H0 l.ne',H4];abel);rw[ho];exact hAv kc kf (by linarith) l.le (by ring)
 have h3:∀{s t:C},u< s->s≤ t->t< v->((v-t)/(v-s))^m*A2 d s≤ A2 d t/\((s-u)/(t-u))^m*A2 d t≤ A2 d s:=by
  intro s t kw l0 ku;have hk:∀(w:G (m+1)),w∈d->∀(c s' t':C),0< c->c≤1->(1-c)*w 0+c*s'=t'->c^m*A2 d s'≤ A2 d t':=(by intro w hw c s' t' k4 ky kr;let o:G m:=(A m w).2;have ke:(λy:G m=>(1-c)•o+c•y) '' D4 d s'⊆D4 d t':=(by rintro _ ⟨y,hy,rfl⟩;show (A m).symm (t',(1-c)•o+c•y)∈d;have kt:(t',(1-c)•o+c•y)=(1-c)•A m w+c•(s',y):=(by apply E0;{simp only[H3,Q8,A3,P];exact kr.symm};{simp[o]});rw[kt,B4,X,X,X1];exact hAv hw hy (by linarith) k4.le (by ring));have hp:O ((λy:G m=>(1-c)•o+c•y) '' D4 d s')=X3 (c^m)*O (D4 d s'):=(by have ki:(λy:G m=>(1-c)•o+c•y) '' D4 d s'=(λz=>-((1-c)•o)+z) ⁻¹' ((λy=>c•y) '' D4 d s'):=(by ext z;simp only[C7,J6];constructor;{rintro⟨y,hy,rfl⟩;exact⟨y,hy,by abel⟩};{rintro⟨y,hy,hz⟩;exact⟨y,hy,by rw[hz];abel⟩});rw[ki,K5];change O (c•D4 d s')=_;rw[P5 _ k4.le,C9,e4 k4.le]);have k5:X3 (c^m)*O (D4 d s')≤ O (D4 d t'):=(by rw[<-hp];exact G0 ke);have k8:O (D4 d t')≠⊤:=(F1 hAc t').measure_lt_top.ne;have kn:=H6 k8 k5;rw[K4,J1 (W2 k4.le m)]at kn;exact kn);constructor
  . refine hk pv kc ((v-t)/(v-s)) s t
     (M3 (by linarith) (by linarith))
     ((Y3 (by linarith)).mpr (by linarith)) ?_
    rw[k1];have hb:v-s≠0:=by linarith
    field_simp[hb];ring
  . refine hk pu kb ((s-u)/(t-u)) t s
     (M3 (by linarith) (by linarith))
     ((Y3 (by linarith)).mpr (by linarith)) ?_
    rw[k3];have hb:t-u≠0:=by linarith
    field_simp[hb];ring
 have kk:N7 (A2 d) (N5 u v):=by
  intro e g;have hj:N5 u v∈𝓝 e:=isOpen_Ioo.mem_nhds g;rw[ContinuousWithinAt,nhdsWithin_eq_nhds.mpr hj]
  let lo:C->C:=λt=>
   min (((v-t)/(v-e))^m) (((t-u)/(e-u))^m)*A2 d e
  let hi:C->C:=λt=>
   max (((t-u)/(e-u))^m) (((v-t)/(v-e))^m)*A2 d e
  have k6:J3 lo (𝓝 e) (𝓝 (A2 d e)):=by
   have h1:J3 (λt=>((v-t)/(v-e))^m) (𝓝 e) (𝓝 1):=by
    have hc:Y8 (λt=>((v-t)/(v-e))^m) e:=
     (((continuous_const.sub D3).div_const _).pow m).continuousAt
    have h9:((v-e)/(v-e))^m=1:=(by rw[d3 (by linarith[g.2]),one_pow]);simpa[h9]using hc.tendsto
   have h2:J3 (λt=>((t-u)/(e-u))^m) (𝓝 e) (𝓝 1):=by
    have hc:Y8 (λt=>((t-u)/(e-u))^m) e:=
     (((continuous_id.sub A9).div_const _).pow m).continuousAt
    have h9:((e-u)/(e-u))^m=1:=(by rw[d3 (by linarith[g.1]),one_pow]);simpa[h9]using hc.tendsto
   simpa using (h1.min h2).mul_const (A2 d e)
  have k7:J3 hi (𝓝 e) (𝓝 (A2 d e)):=by
   have h1:J3 (λt=>((t-u)/(e-u))^m) (𝓝 e) (𝓝 1):=by
    have hc:Y8 (λt=>((t-u)/(e-u))^m) e:=
     (((continuous_id.sub A9).div_const _).pow m).continuousAt
    have h9:((e-u)/(e-u))^m=1:=(by rw[d3 (by linarith[g.1]),one_pow]);simpa[h9]using hc.tendsto
   have h2:J3 (λt=>((v-t)/(v-e))^m) (𝓝 e) (𝓝 1):=by
    have hc:Y8 (λt=>((v-t)/(v-e))^m) e:=
     (((continuous_const.sub D3).div_const _).pow m).continuousAt
    have h9:((v-e)/(v-e))^m=1:=(by rw[d3 (by linarith[g.2]),one_pow]);simpa[h9]using hc.tendsto
   simpa using (h1.max h2).mul_const (A2 d e)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' k6 k7 ?_ ?_;{filter_upwards [hj] with t ht;have hl:0≤ A2 d e:=G7;rcases y7 e t with hg|hg;{have h1:=(h3 g.1 hg ht.2).1;exact f9 (E9 (E2 _ _) hl) h1};{have h1:=(h3 ht.1 hg g.2).2;exact f9 (E9 (D6 _ _) hl) h1}}
  . filter_upwards [hj] with t ht;have hl:0≤ A2 d e:=G7;rcases y7 e t with hg|hg
    . have h2:=(h3 g.1 hg ht.2).2
      have k2:A2 d t≤((t-u)/(e-u))^m*A2 d e:=by
       have hv:((e-u)/(t-u))^m*((t-u)/(e-u))^m=1:=by
        rw[<-zf];have hq:t-u≠0:=by linarith[ht.1]
        have k0:e-u≠0:=(by linarith[g.1]);have:(e-u)/(t-u)*((t-u)/(e-u))=1:=(by field_simp[hq,k0]);rw[this,one_pow]
       have hnn':0≤((t-u)/(e-u))^m:=
        W2 (O0 (by linarith[ht.1]) (by linarith[g.1])) m
       have hf:=E4 h2 hnn';rw[<-j1,Zd (((t-u)/(e-u))^m),hv,x5]at hf;exact hf
      exact f9 k2 (E9 (i8 _ _) hl)
    . have h1:=(h3 ht.1 hg g.2).1
      have k2:A2 d t≤((v-t)/(v-e))^m*A2 d e:=by
       have hv:((v-e)/(v-t))^m*((v-t)/(v-e))^m=1:=by
        rw[<-zf];have hq:v-t≠0:=by linarith[ht.2]
        have k0:v-e≠0:=(by linarith[g.2]);have:(v-e)/(v-t)*((v-t)/(v-e))=1:=(by field_simp[hq,k0]);rw[this,one_pow]
       have hnn':0≤((v-t)/(v-e))^m:=
        W2 (O0 (by linarith[ht.2]) (by linarith[g.2])) m
       have hf:=E4 h1 hnn';rw[<-j1,Zd (((v-t)/(v-e))^m),hv,x5]at hf;exact hf
      exact f9 k2 (E9 (o4 _ _) hl)
 refine⟨ks,hu,λt ht=>⟨h8 t ht,?_⟩,kk⟩;exact C1 (F1 hAc t) (h8 t ht)
private lemma W8 {m:D5}{d:A5 (G (m+1))}(hAc:C4 d)(hAv:K8 C d)(hAi:(M d).Nonempty)(a b:C):V2 (A2 d) O a b:=by
 obtain⟨_,h3,_,o⟩:=Z1 hAc hAv hAi;set u:=sInf ((λx:G (m+1)=>x 0) '' d);set v:=sSup ((λx:G (m+1)=>x 0) '' d);have n:∀t∉D8 u v,A2 d t=0:=(by intro t ht;have h6:D4 d t=∅:=(by ext y;simp only[D4,D1,ja,iff_false];intro hy;have h0:=h3 _ hy;rw[Z]at h0;exact ht h0);simp[A2,h6]);have j:A2 d =ᵐ[O] Jo (N5 u v) (A2 d):=by filter_upwards [compl_mem_ae_iff.mpr ((Jb ({u,v}:A5 C)).measure_zero O)] with t ht;by_cases g:t∈N5 u v;{simp[g]};{simp only[j4 g];apply n;intro w;apply ht;rcases a9 w.1 with rfl|h1;{exact Or.inl rfl};{rcases a9 w.2 with rfl|h2;{exact Or.inr rfl};{exact absurd ⟨h1,h2⟩ g}}}
 have h5:AEStronglyMeasurable (A2 d) O:=
  ((aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet).mpr (o.aestronglyMeasurable isOpen_Ioo.measurableSet)).congr j.symm
 obtain⟨e,hR⟩:=hAc.isBounded.subset_closedBall 0;let f:C:=(O (A1 (0:G m) e)).toReal
 have hM:∀t:C,A2 d t≤ f:=by
  intro t;apply H6 (H8 (0:G m) e).measure_lt_top.ne;apply G0;intro y hy;have g:(A m).symm (t,y)∈A1 (0:G (m+1)) e:=hR hy;rw[B1,B5]at g ⊢
  have h4:‖y‖≤‖(A m).symm (t,y)‖:=by
   rw[C0,C0];apply zp
   conv_rhs=>rw[J8]
   have l:∑i:Fin m,‖((A m).symm (t,y)) i.succ‖^2=∑i:Fin m,‖y i‖^2:=
    E3 rfl λi _=>by rw[G6]
   rw[l];linarith[P6 ‖((A m).symm (t,y)) 0‖]
  exact h4.trans g
 exact(i2 (c:=max f 0)).mono_fun' h5.restrict
  (M4 λt=>by
   change ‖(O (D4 d t)).toReal‖≤ max f 0;rw[W G7];exact f9 (hM t) (i8 _ _))
private lemma i0 {m:D5} {d:A5 (G (m+1))}
    (hAc:C4 d) (hAv:K8 C d) (hAi:(M d).Nonempty) :
    let u:=sInf ((λx:G (m+1)=>x 0) '' d)
    let v:=sSup ((λx:G (m+1)=>x 0) '' d)
    let j:=(O d).toReal
    ∃q:C->C,
      N7 q (D8 0 1) /\
      q 0=u/\q 1=v /\
      StrictMonoOn q (D8 0 1) /\
      (∀s∈N5 (0:C) 1,q s∈N5 u v) /\
      (∀s∈N5 (0:C) 1,W3 q (j/A2 d (q s)) s) /\
      (∀s∈D8 (0:C) 1,(∫ t in u..q s,A2 d t)=s*j):=by
 intro u v j;obtain⟨h3,ka,k1,hc⟩:=Z1 hAc hAv hAi;have h5:0< j:=C1 hAc hAi
 have n:∀a b:C,V2 (A2 d) O a b:=
  W8 hAc hAv hAi
 let g:C->C:=(λt=>(∫ τ in u..t,A2 d τ)/j);have hh:g u=0:=(by simp[g]);have hg:g v=1:=by dsimp only[g];rw[<-W7 hAc h3.le ka,d3 h5.ne']
 have h7:L2 g:=
  (intervalIntegral.continuous_primitive n u).div_const j
 have hk:∀t∈N5 u v,W3 g (A2 d t/j) t:=by
  intro t ht
  have hd:W3 (λx=>∫ τ in u..x,A2 d τ) (A2 d t) t:=
   intervalIntegral.integral_hasDerivAt_right (n u t)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  exact hd.div_const j
 have o:StrictMonoOn g (D8 u v):=by
  intro a ha b hb k9;dsimp only[g];rw[div_lt_div_iff_of_pos_right h5];rw[<-intervalIntegral.integral_add_adjacent_intervals (n u a) (n a b)]
  suffices hpos_ab:0< ∫ τ in a..b,A2 d τ by linarith
  let l:C:=(a+b)/2;have hp:l∈N5 u v:=⟨by dsimp only[l];linarith[ha.1,k9],by dsimp only[l];linarith[hb.2,k9]⟩;have k5:0< A2 d l:=(k1 l hp).2;have h9:Y8 (A2 d) l:=hc.continuousAt (isOpen_Ioo.mem_nhds hp);obtain⟨δ,kj,hi⟩:=z2.mp h9 (A2 d l/2) (by positivity);let η : C:=min (δ / 2) ((b-a)/4);have kk:0< η:=O9 (by positivity) (by linarith);have h1:a≤ l - η:=(by have : η≤(b-a)/4:=D6 _ _;dsimp only[l];linarith);have h2:l + η≤ b:=by have : η≤(b-a)/4:=D6 _ _;dsimp only[l];linarith
  have kc:∀τ∈D8 (l - η) (l + η),A2 d l/2≤ A2 d τ:=by
   intro τ k6
   have k2:dist τ l< δ:=by
    rw[b2,jt];have : η≤ δ / 2:=E2 _ _;constructor <;> linarith[k6.1,k6.2]
   have kb:=hi k2;rw[b2,jt]at kb;linarith
  have kf:0≤ ∫ τ in a..(l - η),A2 d τ:=
   intervalIntegral.integral_nonneg h1 λ_ _=>G7
  have kg:0≤ ∫ τ in (l + η)..b,A2 d τ:=
   intervalIntegral.integral_nonneg h2 λ_ _=>G7
  have kh:(2 * η)*(A2 d l/2)≤ ∫ τ in (l - η)..(l + η),A2 d τ:=by
   have hw:=intervalIntegral.integral_mono_on (by linarith:l - η≤ l + η)
    i2 (n _ _) kc
   rw[intervalIntegral.integral_const,P]at hw;linarith
  have hv:(∫ τ in a..b,A2 d τ)=(∫ τ in a..(l - η),A2 d τ)+(∫ τ in (l - η)..(l + η),A2 d τ)+(∫ τ in (l + η)..b,A2 d τ):=(by rw[intervalIntegral.integral_add_adjacent_intervals (n a (l - η)) (n (l - η) (l + η)),intervalIntegral.integral_add_adjacent_intervals (n a (l + η)) (n (l + η) b)]);rw[hv];have:0<(2 * η)*(A2 d l/2):=(by positivity);linarith
 have h8:D8 (0:C) 1⊆g '' D8 u v:=by rw[<-hh,<-hg];exact intermediate_value_Icc h3.le h7.continuousOn
 let q:C->C:=λs=>
  if hs:s∈D8 (0:C) 1 then (h8 hs).choose else u
 have w:∀s∈D8 (0:C) 1,q s∈D8 u v/\g (q s)=s:=(by intro s hs;simp only[q,x6 hs];exact(h8 hs).choose_spec);have h0:∀t∈D8 u v,q (g t)=t:=(by intro t ht;have ke:g t∈D8 (0:C) 1:=(by refine⟨?_,?_⟩;{rw[<-hh];exact o.monotoneOn (left_mem_Icc.mpr h3.le) ht ht.1};{rw[<-hg];exact o.monotoneOn ht (right_mem_Icc.mpr h3.le) ht.2});have ⟨hqm,hqF⟩:=w (g t) ke;exact o.injOn hqm ht hqF);have k8:q 0=u:=(by simpa[hh]using h0 u (left_mem_Icc.mpr h3.le));have k4:q 1=v:=(by simpa[hg]using h0 v (right_mem_Icc.mpr h3.le));have h4:StrictMonoOn q (D8 0 1):=(by intro k0 hq hz hn ki;by_contra k7;push Not at k7;have hw:=o.monotoneOn (w hz hn).1 (w k0 hq).1 k7;rw[(w hz hn).2,(w k0 hq).2]at hw;linarith);have he:∀s∈N5 (0:C) 1,q s∈N5 u v:=by intro s hs;have hs':s∈D8 (0:C) 1:=Ioo_subset_Icc_self hs;refine⟨?_,?_⟩;{rw[<-k8];exact h4 (left_mem_Icc.mpr K2) hs' hs.1};{rw[<-k4];exact h4 hs' (right_mem_Icc.mpr K2) hs.2}
 have h6:N7 q (D8 0 1):=by
  let e:D8 u v ≃ₜ D8 (0:C) 1:=
   Continuous.homeoOfEquivCompactToT2 (f:={
    toFun:=λx=>⟨g x.1,by
     refine⟨?_,?_⟩;{rw[<-hh];exact o.monotoneOn (left_mem_Icc.mpr h3.le) x.2 x.2.1}
     . rw[<-hg];exact o.monotoneOn x.2 (right_mem_Icc.mpr h3.le) x.2.2⟩
    invFun:=λs=>⟨q s.1,(w s.1 s.2).1⟩
    left_inv:=λx=>Vk (h0 x.1 x.2)
    right_inv:=λs=>Vk (w s.1 s.2).2 })
    ((h7.comp continuous_subtype_val).subtype_mk λx=>by
     refine⟨?_,?_⟩;{rw[<-hh];exact o.monotoneOn (left_mem_Icc.mpr h3.le) x.2 x.2.1}
     . rw[<-hg];exact o.monotoneOn x.2 (right_mem_Icc.mpr h3.le) x.2.2)
  have hf:L2 (λs:D8 (0:C) 1=>q s.1):=
   continuous_subtype_val.comp e.symm.continuous
  exact continuousOn_iff_continuous_domRestrict.mpr hf
 have hl:∀s∈N5 (0:C) 1,W3 q (j/A2 d (q s)) s:=(by intro s hs;have ho:q s∈N5 u v:=he s hs;have kd:=hk (q s) ho;have hj:0< A2 d (q s)/j:=M3 (k1 (q s) ho).2 h5;have k3:Y8 q s:=h6.continuousAt (Icc_mem_nhds hs.1 hs.2);have hu:∀ᶠ y in 𝓝 s,g (q y)=y:=(by filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy;exact(w y (Ioo_subset_Icc_self hy)).2);have hd:=HasDerivAt.of_local_left_inverse k3 kd hj.ne' hu;have hr:(A2 d (q s)/j)⁻¹ = j/A2 d (q s):=inv_div _ _;rwa[hr]at hd);refine⟨q,h6,k8,k4,h4,he,hl,λs hs=>?_⟩;have hx:=(w s hs).2;dsimp only[g]at hx;exact(div_eq_iff h5.ne').mp hx
private lemma Zh {n:D5}(hn:1≤ n){a b m l:C}(ha:0< a)(hb:0< b)(hf:0< m)(he:0< l):(m^(1/((n+1:D5):C))+l^(1/((n+1:D5):C)))^(n+1)≤(a^(1/(n:C))+b^(1/(n:C)))^n*(m/a+l/b):=by
 have hr:(0:C)<(n:C):=zt.mpr (by omega);have h6:(0:C)<((n+1:D5):C):=zt.mpr (by omega);have h4:((n+1:D5):C)=(n:C)+1:=(by push_cast;ring);let j:C:=(n:C)/((n+1:D5):C);let g:C:=1/((n+1:D5):C);have h9:0≤ j:=(by positivity);have h8:0≤ g:=(by positivity);have o:j+g=1:=(by dsimp only[j,g];rw[<-add_div,h4,d3 (by positivity)]);let e:C:=a^(1/(n:C))+b^(1/(n:C));let d:C:=m/a+l/b;have hS:0< e:=add_pos (b8 ha _) (b8 hb _);have hT:0< d:=add_pos (M3 hf ha) (M3 he hb)
 have h3:∀{x f:C},0< x->0< f->f^g/(e^j*d^g)≤ j*(x^(1/(n:C))/e)+g*(f/x / d):=by
  intro x f w hV
  have hd:=Qe h9 h8
   (O0 (vh w.le (1/(n:C))) hS.le)
   (O0 (O0 hV.le w.le) hT.le) o
  have h7:(x^(1/(n:C))/e)^j*(f/x / d)^g=f^g/(e^j*d^g):=(by rw[Ve (vh w.le _) hS.le,Ve (O0 hV.le w.le) hT.le,Ve hV.le w.le,<-Z7 w.le];have hk:1/(n:C)*j=g:=(by dsimp only[j,g];field_simp[hr.ne',h6.ne']);rw[hk];have hl:x^g≠0:=(b8 w _).ne';have hp:e^j≠0:=(b8 hS _).ne';have hu:d^g≠0:=(b8 hT _).ne';field_simp[hl,hp,hu]);rw[h7]at hd;exact hd
 have h1:=h3 ha hf;have h2:=h3 hb he
 have hj:(m^g+l^g)/(e^j*d^g)≤1:=by
  have hw:=add_le_add h1 h2;have hv:m^g/(e^j*d^g)+l^g/(e^j*d^g)=(m^g+l^g)/(e^j*d^g):=by ring
  have hz:(j*(a^(1/(n:C))/e)+g*(m/a / d))+(j*(b^(1/(n:C))/e)+g*(l/b / d))=1:=by
   have hq:a^(1/(n:C))/e+b^(1/(n:C))/e=1:=(by rw[<-add_div,d3 hS.ne']);have ho:m/a / d+l/b / d=1:=by rw[<-add_div,d3 hT.ne']
   calc _=j*(a^(1/(n:C))/e+b^(1/(n:C))/e) +
         g*(m/a / d+l/b / d):=by ring
    _=j*1+g*1:=by rw[hq,ho]
    _=1:=by linarith[o]
  linarith
 have hg:0< e^j*d^g:=
  I3 (b8 hS _) (b8 hT _)
 have hc:m^g+l^g≤ e^j*d^g:=(Y3 hg).mp hj;have h5:=pow_le_pow_left₀ (by positivity) hc (n+1);have h0:(e^j*d^g)^(n+1)=e^n*d:=(by rw[zf,<-X4 (e^j),<-Z7 hS.le,<-X4 (d^g),<-Z7 hT.le];have hh:j*((n+1:D5):C)=(n:C):=(by dsimp only[j];field_simp[h6.ne']);have hi:g*((n+1:D5):C)=1:=(by dsimp only[g];field_simp[h6.ne']);rw[hh,hi,X4,n3]);rw[h0]at h5;exact h5
private lemma n8:∀(m:D5),1≤ m->∀(d f:A5 (G m)),C4 d->K8 C d->(M d).Nonempty->C4 f->K8 C f->(M f).Nonempty->((O d).toReal^(1/(m:C))+(O f).toReal^(1/(m:C)))^m≤(O (Q6 d f)).toReal
 | 0,hm,_,_,_,_,_,_,_,_=>by omega
 | 1,_,d,f,hAc,hAv,hAi,hBc,hBv,hBi=>by
  let e:G 1 ≃ₗᵢ[C] C:=
   { toFun:=λx=>x 0
     invFun:=λt=>C2 0 t
     map_add':=λx y=>rfl
     map_smul':=λc x=>rfl
     left_inv:=λx=>by ext i;fin_cases i;simp
     right_inv:=λt=>by simp
     norm_map':=λx=>by
      change ‖x 0‖=‖x‖;rw[L1,C0];simp[Qo] }
  have hi:∀l:A5 (G 1),O l=O (e '' l):=(by intro l;have lb:e '' l=e.symm ⁻¹' l:=(by ext t;simp only[C7,J6];constructor;{rintro⟨x,hx,rfl⟩;simpa using hx};{intro hx;exact⟨e.symm t,hx,e.apply_symm_apply t⟩});rw[lb];exact(e.symm.measurePreserving.measure_preimage_emb e.symm.toHomeomorph.measurableEmbedding l).symm);have hf:∀l:A5 (G 1),C4 l->K8 C l->(M l).Nonempty->∃u v:C,u< v/\e '' l=D8 u v/\(O l).toReal=v-u:=(by intro l kx lo kz;have h6:C4 (e '' l):=kx.image e.continuous;have kr:K8 C (e '' l):=lo.linear_image e.toLinearMap;have ku:(e '' l).Nonempty:=(kz.mono A8).image e;let u:=sInf (e '' l);let v:=sSup (e '' l);have hu:u∈e '' l:=h6.sInf_mem ku;have hv:v∈e '' l:=h6.sSup_mem ku;have kw:e '' l=D8 u v:=(by apply Set.Subset.antisymm;{intro t ht;exact⟨csInf_le h6.bddBelow ht,m4 h6.bddAbove ht⟩};{exact kr.ordConnected.out hu hv});have p1:0<(O l).toReal:=C1 kx kz;have l3:(O l).toReal=v-u:=(by rw[hi l,kw,vr,J1];have:u≤ v:=csInf_le h6.bddBelow hv;linarith);exact⟨u,v,by linarith,kw,l3⟩);obtain⟨uA,vA,ke,ky,li⟩:=hf d hAc hAv hAi;obtain⟨uB,vB,kd,kt,ln⟩:=hf f hBc hBv hBi
  have hl:D8 (uA+uB) (vA+vB)⊆e '' Q6 d f:=by
   intro z hz
   have hj:K8 C (e '' Q6 d f):=
    (z8 hAv hBv).linear_image e.toLinearMap
   have ks:uA+uB∈e '' Q6 d f:=(by have ha:e.symm uA∈d:=(by obtain⟨a,ha,kl⟩:=ky▸left_mem_Icc.mpr ke.le;simpa[<-kl]using ha);have hb:e.symm uB∈f:=(by obtain⟨b,hb,km⟩:=kt▸left_mem_Icc.mpr kd.le;simpa[<-km]using hb);refine⟨e.symm uA+e.symm uB,⟨_,ha,_,hb,rfl⟩,?_⟩;rw[B4,e.apply_symm_apply,e.apply_symm_apply]);have kf:vA+vB∈e '' Q6 d f:=(by have ha:e.symm vA∈d:=(by obtain⟨a,ha,kl⟩:=ky▸right_mem_Icc.mpr ke.le;simpa[<-kl]using ha);have hb:e.symm vB∈f:=(by obtain⟨b,hb,km⟩:=kt▸right_mem_Icc.mpr kd.le;simpa[<-km]using hb);refine⟨e.symm vA+e.symm vB,⟨_,ha,_,hb,rfl⟩,?_⟩;rw[B4,e.apply_symm_apply,e.apply_symm_apply]);exact hj.ordConnected.out ks kf hz
  have kq:(vA-uA)+(vB-uB)≤(O (Q6 d f)).toReal:=(by have k9:O (Q6 d f)≠⊤:=(b4 hAc hBc).measure_lt_top.ne;rw[hi (Q6 d f)]at k9 ⊢;have kj:=H6 k9 (G0 hl);rw[vr,J1 (by linarith)]at kj;linarith);simp only[Nat.cast_one,div_one,n3,pow_one,li,ln];exact kq
 | m+2,_,d,f,hAc,hAv,hAi,hBc,hBv,hBi=>by
  have ih:=n8 (m+1) (by omega);set VA:=(O d).toReal;set VB:=(O f).toReal;have ka:0< VA:=C1 hAc hAi;have kk:0< VB:=C1 hBc hBi;obtain⟨qA,kg,_,_,ld,h2,l4,_⟩:=i0 hAc hAv hAi;obtain⟨qB,ki,_,_,l5,w,la,_⟩:=i0 hBc hBv hBi;obtain⟨_,lr,h4,l2⟩:=Z1 hAc hAv hAi;obtain⟨_,ls,h5,lf⟩:=Z1 hBc hBv hBi;let j:=Q6 d f;have k0:C4 j:=b4 hAc hBc;have l0:K8 C j:=z8 hAv hBv;have l1:(M j).Nonempty:=Z8 hAi hBi;obtain⟨lc,hq,_,l9⟩:=Z1 k0 l0 l1;set uC:=sInf ((λx:G (m+2)=>x 0) '' j);set vC:=sSup ((λx:G (m+2)=>x 0) '' j);let z:C->C:=(λs=>qA s+qB s);let z':C->C:=(λs=>VA/A2 d (qA s)+VB/A2 f (qB s));let L:C:=(VA^(1/((m+2:D5):C))+VB^(1/((m+2:D5):C)))^(m+2);have hr:0< L:=by positivity
  have kp:(O j).toReal=∫ t in uC..vC,A2 j t:=
   W7 k0 lc.le hq
  have hc:∀a b:C,V2 (A2 j) O a b:=
   W8 k0 l0 l1
  have hd:∀s∈N5 (0:C) 1,z s∈D8 uC vC:=by
   intro s hs;obtain⟨yA,lq⟩:=(h4 (qA s) (h2 s hs)).1.mono A8;obtain⟨yB,lh⟩:=(h5 (qB s) (w s hs)).1.mono A8
   have lg:(A (m+1)).symm (qA s,yA)+(A (m+1)).symm (qB s,yB)∈j:=
    ⟨_,lq,_,lh,rfl⟩
   have h0:=hq _ lg;simp only[zq,Z]at h0;exact h0
  have h9:StrictMonoOn z (D8 0 1):=λp2 hw lw hp k1=>
   add_lt_add (ld hw hp k1) (l5 hw hp k1)
  have kn:∀n:C,0< n->n<1/4->(1-2*n)*L≤(O j).toReal:=by
   intro n ho kb;have h8:n≤1-n:=by linarith
   have h7:N7 z (Jh n (1-n)):=(by rw[c3 h8];exact(kg.add ki).mono (λs hs=>⟨by linarith[hs.1],by linarith[hs.2]⟩));have hn:∀s∈N5 (min n (1-n)) (max n (1-n)),W3 z (z' s) s:=(by intro s hs;rw[min_eq_left h8,zg h8]at hs;have o:s∈N5 (0:C) 1:=⟨by linarith[hs.1],by linarith[hs.2]⟩;exact(l4 s o).add (la s o));have kc:∀s∈N5 (min n (1-n)) (max n (1-n)),0≤ z' s:=by intro s hs;rw[min_eq_left h8,zg h8]at hs;have o:s∈N5 (0:C) 1:=⟨by linarith[hs.1],by linarith[hs.2]⟩;have ha:=(h4 (qA s) (h2 s o)).2;have hb:=(h5 (qB s) (w s o)).2;dsimp only[z'];positivity
   have l6:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g:=A2 j) h7 hn kc
   have lk:uC≤ z n:=(hd n ⟨ho,by linarith⟩).1;have lm:z (1-n)≤ vC:=(hd (1-n) ⟨by linarith,by linarith⟩).2
   have k4:∫ t in z n..z (1-n),A2 j t≤(O j).toReal:=by
    rw[kp];have k8:(∫ t in uC..vC,A2 j t)=(∫ t in uC..z n,A2 j t)+(∫ t in z n..z (1-n),A2 j t)+(∫ t in z (1-n)..vC,A2 j t):=(by rw[intervalIntegral.integral_add_adjacent_intervals (hc uC (z n)) (hc (z n) (z (1-n))),intervalIntegral.integral_add_adjacent_intervals (hc uC (z (1-n))) (hc (z (1-n)) vC)]);rw[k8]
    have h1:0≤ ∫ t in uC..z n,A2 j t:=
     intervalIntegral.integral_nonneg lk λ_ _=>G7
    have h3:0≤ ∫ t in z (1-n)..vC,A2 j t:=
     intervalIntegral.integral_nonneg lm λ_ _=>G7
    linarith
   have ll:∀s∈D8 n (1-n),L≤(A2 j ∘ z) s*z' s:=by
    intro s hs;have o:s∈N5 (0:C) 1:=⟨by linarith[hs.1],by linarith[hs.2]⟩;have k3:=(h4 (qA s) (h2 s o)).1;have k7:=(h5 (qB s) (w s o)).1;have k2:=(h4 (qA s) (h2 s o)).2;have k6:=(h5 (qB s) (w s o)).2
    have lp:=ih (D4 d (qA s)) (D4 f (qB s))
     (F1 hAc _) (R3 hAv _) k3
     (F1 hBc _) (R3 hBv _) k7
    have hh:(O (Q6 (D4 d (qA s)) (D4 f (qB s)))).toReal≤ A2 j (z s):=by apply H6 (F1 k0 _).measure_lt_top.ne;exact G0 (zn d f (qA s) (qB s))
    have lj:(A2 d (qA s)^(1/((m+1:D5):C))+A2 f (qB s)^(1/((m+1:D5):C)))^(m+1)≤ A2 j (z s):=
     lp.trans hh
    have ko:0≤ z' s:=by dsimp only[z'];positivity
    exact(Zh (by omega) k2 k6 ka kk).trans
     (E9 lj ko)
   have hk:V2 (λs=>(A2 j ∘ z) s*z' s) O n (1-n):=by
    have hcont_z':N7 z' (D8 n (1-n)):=by
     have l8:N7 (λs=>A2 d (qA s)) (D8 n (1-n)):=
      l2.comp (kg.mono λs hs=>⟨by linarith[hs.1],by linarith[hs.2]⟩)
       (λs hs=>h2 s ⟨by linarith[hs.1],by linarith[hs.2]⟩)
     have l7:N7 (λs=>A2 f (qB s)) (D8 n (1-n)):=
      lf.comp (ki.mono λs hs=>⟨by linarith[hs.1],by linarith[hs.2]⟩)
       (λs hs=>w s ⟨by linarith[hs.1],by linarith[hs.2]⟩)
     exact(continuousOn_const.div l8 (λs hs=>
      (h4 _ (h2 s ⟨by linarith[hs.1],by linarith[hs.2]⟩)).2.ne')).add
      (continuousOn_const.div l7 (λs hs=>
       (h5 _ (w s ⟨by linarith[hs.1],by linarith[hs.2]⟩)).2.ne'))
    have k5:N7 (A2 j ∘ z) (D8 n (1-n)):=by
     refine l9.comp (by rw[c3 h8]at h7;exact h7) ?_;intro s hs
     have p0:z (n/2)< z s:=
      h9 ⟨by linarith,by linarith⟩ ⟨by linarith[hs.1],by linarith[hs.2]⟩ (by linarith[hs.1])
     have lv:z s< z (1-n/2):=
      h9 ⟨by linarith[hs.1],by linarith[hs.2]⟩ ⟨by linarith,by linarith⟩ (by linarith[hs.2])
     have hzu':uC≤ z (n/2):=(hd (n/2) ⟨by linarith,by linarith⟩).1;have hzv':z (1-n/2)≤ vC:=(hd (1-n/2) ⟨by linarith,by linarith⟩).2;exact⟨by linarith,by linarith⟩
    exact(k5.mul hcont_z').intervalIntegrable_of_Icc h8
   have hg:=intervalIntegral.integral_mono_on h8 i2 hk ll;rw[l6]at hg;have kh:(∫ _s in n..(1-n),L)=(1-2*n)*L:=(by rw[intervalIntegral.integral_const,P];ring);rw[kh]at hg;exact hg.trans k4
  by_contra k1;push Not at k1;set he:=L-(O j).toReal;have ly:0< he:=by linarith
  let n:=min (1/8:C) (he/(4*L));have ho:0< n:=O9 (by norm_num) (by positivity);have kb:n<1/4:=M6 (E2 _ _) (by norm_num);have kv:2*n * L≤ he/2:=(by have kj:n≤ he/(4*L):=D6 _ _;have lz:=E9 kj hr.le;have lu:he/(4*L)*L=he/4:=(by field_simp[hr.ne']);linarith);have lx:=kn n ho kb;linarith
private lemma n9 {m:D5}{d:A5 (G (m+1))}(hAc:C4 d)(hAv:K8 C d)(hAi:(M d).Nonempty){q:C->C}(o:N7 q (D8 0 1))(k8:q 0=sInf ((λx:G (m+1)=>x 0) '' d))(k7:q 1=sSup ((λx:G (m+1)=>x 0) '' d))(hh:∀s∈N5 (0:C) 1,q s∈N5 (sInf ((λx:G (m+1)=>x 0) '' d)) (sSup ((λx:G (m+1)=>x 0) '' d)))(ho:∀s∈N5 (0:C) 1,W3 q ((O d).toReal/A2 d (q s)) s):(O d).toReal*∫ s in (0:C)..1,q s=∫ x in d,x 0:=by
 obtain⟨ka,k2,hv,_⟩:=Z1 hAc hAv hAi;set u:=sInf ((λx:G (m+1)=>x 0) '' d);set v:=sSup ((λx:G (m+1)=>x 0) '' d);set e:=(O d).toReal;have kb:0< e:=C1 hAc hAi;rw[vm hAc ka.le k2];have hd:∀a b:C,V2 (λt=>t*A2 d t) O a b:=by intro a b;exact(W8 hAc hAv hAi a b).continuousOn_mul continuousOn_id
 have hl:∀l:C,0< l->l<1/4->e*∫ s in l..(1-l),q s=∫ t in q l..q (1-l),t*A2 d t:=by
  intro l kd kc;have hf:l≤1-l:=by linarith
  have k4:N7 q (Jh l (1-l)):=by
   rw[c3 hf];exact o.mono λs hs=>⟨by linarith[hs.1],by linarith[hs.2]⟩
  have k5:∀s∈N5 (min l (1-l)) (max l (1-l)),W3 q (e/A2 d (q s)) s:=(by intro s hs;rw[min_eq_left hf,zg hf]at hs;exact ho s ⟨by linarith[hs.1],by linarith[hs.2]⟩);have hz:∀s∈N5 (min l (1-l)) (max l (1-l)),0≤ e/A2 d (q s):=by intro s hs;rw[min_eq_left hf,zg hf]at hs;have ha:=(hv (q s) (hh s ⟨by linarith[hs.1],by linarith[hs.2]⟩)).2;positivity
  have k1:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
   (g:=λt=>t*A2 d t) k4 k5 hz
  have hw:∫ s in l..(1-l),((λt=>t*A2 d t) ∘ q) s*(e/A2 d (q s))=e*∫ s in l..(1-l),q s:=by
   rw[<-intervalIntegral.integral_const_mul];refine intervalIntegral.integral_congr_ae ?_
   filter_upwards with s hs;rw[Ji hf]at hs;have k3:s∈N5 (0:C) 1:=⟨by linarith[hs.1],by linarith[hs.2]⟩;have ha:A2 d (q s)≠0:=(hv (q s) (hh s k3)).2.ne';change q s*A2 d (q s)*(e/A2 d (q s))=e*q s;field_simp[ha]
  rw[<-hw,k1]
 let f:D5->C:=(λk=>1/((k:C)+5));have h3:J3 f M8 (𝓝 0):=(by have hp:f=(λn:D5=>(1:C)/((n:C)+1)) ∘ (λk:D5=>k+4):=(by funext k;dsimp only[f,jj];push_cast;ring_nf);rw[hp];exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (vl 4));have h5:J3 (λk=>1-f k) M8 (𝓝 1):=by simpa using tendsto_const_nhds.sub h3
 have j:∀k:D5,f k∈D8 (0:C) 1/\1-f k∈D8 (0:C) 1:=by
  intro k;have hk:(5:C)≤(k:C)+5:=by linarith[L0 (α:=C) k]
  have h1:0< f k:=(by dsimp only[f];positivity);have h2:f k<1/4:=(by dsimp only[f];rw[n5 (by linarith) (by norm_num)];linarith);exact⟨⟨h1.le,by linarith⟩,⟨by linarith,by linarith⟩⟩
 have he:J3 (λk=>q (f k)) M8 (𝓝 u):=by
  rw[<-k8]
  exact(o 0 (left_mem_Icc.mpr K2)).tendsto.comp
   (U0 _ h3 (M4 λk=>(j k).1))
 have h8:J3 (λk=>q (1-f k)) M8 (𝓝 v):=by
  rw[<-k7]
  exact(o 1 (right_mem_Icc.mpr K2)).tendsto.comp
   (U0 _ h5 (M4 λk=>(j k).2))
 have h7:J3 (λk=>e*∫ s in f k..(1-f k),q s) M8
  (𝓝 (e*∫ s in (0:C)..1,q s)):=by
  let w:C->C:=(λx=>∫ s in (0:C)..x,q s)
  have hj:∀a b:C,a∈D8 (0:C) 1->b∈D8 (0:C) 1->V2 q O a b:=λa b ha hb=>
   (o.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hc:N7 w (D8 (0:C) 1):=by
   let qc:C->C:=(λs=>q (max 0 (min 1 s)))
   have hn:L2 qc:=
    o.comp_continuous (continuous_const.max (continuous_const.min D3))
     (λs=>⟨i8 _ _,max_le K2 (E2 _ _)⟩)
   have hq:Set.EqOn w (λx=>∫ s in (0:C)..x,qc s) (D8 (0:C) 1):=by
    intro x hx;refine intervalIntegral.integral_congr λs hs=>?_
    rw[c3 hx.1]at hs;have hu:max 0 (min 1 s)=s:=(by rw[min_eq_right (hs.2.trans hx.2),zg hs.1]);simp[qc,hu]
   exact(intervalIntegral.continuous_primitive (λa b=>hn.intervalIntegrable a b) 0).continuousOn.congr hq
  have hg:∀k:D5,(∫ s in f k..(1-f k),q s)=w (1-f k)-w (f k):=by
   intro k
   have h1:=intervalIntegral.integral_add_adjacent_intervals
    (hj 0 (f k) (left_mem_Icc.mpr K2) (j k).1)
    (hj (f k) (1-f k) (j k).1 (j k).2)
   dsimp only[w];linarith
  have h0:w 0=0:=by simp[w]
  have k9:J3 (λk=>w (1-f k)) M8 (𝓝 (w 1)):=
   (hc 1 (right_mem_Icc.mpr K2)).tendsto.comp
    (U0 _ h5 (M4 λk=>(j k).2))
  have k6:J3 (λk=>w (f k)) M8 (𝓝 (w 0)):=
   (hc 0 (left_mem_Icc.mpr K2)).tendsto.comp
    (U0 _ h3 (M4 λk=>(j k).1))
  have h4:=k9.sub k6;rw[h0,N0]at h4;simpa only[hg]using h4.const_mul e
 have hi:J3 (λk=>∫ t in q (f k)..q (1-f k),t*A2 d t) M8
  (𝓝 (∫ t in u..v,t*A2 d t)):=by
  let h6:C->C:=(λx=>∫ t in u..x,t*A2 d t);have h9:L2 h6:=intervalIntegral.continuous_primitive hd u
  have hg:∀k:D5,(∫ t in q (f k)..q (1-f k),t*A2 d t)=h6 (q (1-f k))-h6 (q (f k)):=by
   intro k
   have h1:=intervalIntegral.integral_add_adjacent_intervals
    (hd u (q (f k))) (hd (q (f k)) (q (1-f k)))
   dsimp only[h6];linarith
  have h0:h6 u=0:=by simp[h6]
  have h4:=(h9.continuousAt.tendsto.comp h8).sub
   (h9.continuousAt.tendsto.comp he)
  rw[h0,N0]at h4;have k0:(λk=>∫ t in q (f k)..q (1-f k),t*A2 d t)=λk=>(h6 ∘ λk=>q (1-f k)) k-(h6 ∘ λk=>q (f k)) k:=by funext k;exact hg k
  rw[k0];exact h4
 have hr:(λk=>e*∫ s in f k..(1-f k),q s)=λk=>∫ t in q (f k)..q (1-f k),t*A2 d t:=by
  funext k;have hk:(5:C)≤(k:C)+5:=by linarith[L0 (α:=C) k]
  have h1:0< f k:=(by dsimp only[f];positivity);have h2:f k<1/4:=(by dsimp only[f];rw[n5 (by linarith) (by norm_num)];linarith);exact hl (f k) h1 h2
 rw[hr]at h7;exact tendsto_nhds_unique h7 hi
private lemma vn {k:D5}{A':A5 (G (k+2))}(l1:C4 A')(pu:K8 C A')(ls:(M A').Nonempty)(kd:∫ x in A',x=0)(ld:(O (Q6 A' ((λx=>-x) '' A'))).toReal≤(2:C)^(k+2)*(O A').toReal)(e:G (k+2))(he:‖e‖=1):sSup ((λx:G (k+2)=>E1 C e x) '' A')=sSup ((λx:G (k+2)=>E1 C e x) '' ((λx=>-x) '' A')):=by
 set j:=(O A').toReal;have lk:0< j:=C1 l1 ls;let d:G (k+2) ≃ₗᵢ[C] G (k+2):=K3 (by omega) e he;let w:A5 (G (k+2)):=d '' A';let h6:A5 (G (k+2)):=(λx=>-x) '' w;have kv:∀l:A5 (G (k+2)),O (d '' l)=O l:=(by intro l;have lb:d '' l=d.symm ⁻¹' l:=(by ext y;simp only[C7,J6];exact⟨λ⟨x,hx,kj⟩=>by rw[<-kj,d.symm_apply_apply];exact hx,λhy=>⟨d.symm y,hy,d.apply_symm_apply y⟩⟩);rw[lb];exact d.symm.measurePreserving.measure_preimage_emb d.symm.toHomeomorph.measurableEmbedding l);have l9:∀l:A5 (G (k+2)),O ((λx:G (k+2)=>-x) '' l)=O l:=(by intro l;have lb:(λx:G (k+2)=>-x) '' l=(λx=>-x) ⁻¹' l:=(by ext y;simp only[C7,J6];exact⟨λ⟨x,hx,kj⟩=>by rw[<-kj,I5];exact hx,λhy=>⟨-y,hy,I5 y⟩⟩);rw[lb,m2]);have hf:C4 w:=l1.image d.continuous;have hh:K8 C w:=pu.linear_image d.toLinearMap;have hp:(M w).Nonempty:=(by obtain⟨x,hx⟩:=ls;have ks:T1 (d '' M A'):=d.toHomeomorph.isOpenMap _ I0;exact⟨d x,K1 (V7 A8) ks ⟨x,hx,rfl⟩⟩);have hr:C4 h6:=hf.image U6;have hk:K8 C h6:=by rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv qi;exact⟨u•a+v•b,hh ha hb hu hv qi,by module⟩
 have k1:(M h6).Nonempty:=by
  obtain⟨x,hx⟩:=hp
  have ks:T1 ((λy:G (k+2)=>-y) '' M w):=
   (S4 (G (k+2))).isOpenMap _ I0
  exact⟨-x,K1 (V7 A8) ks ⟨x,hx,rfl⟩⟩
 have k4:(O w).toReal=j:=(by rw[kv]);have kg:(O h6).toReal=j:=(by rw[l9,k4]);let o:=Q6 w h6;have l7:o=d '' Q6 A' ((λx=>-x) '' A'):=(by ext z;simp only[o,Q6,w,h6,D1,C7];constructor;{rintro⟨_,⟨a,ha,rfl⟩,_,⟨_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩;exact⟨a+(-b),⟨a,ha,-b,⟨b,hb,rfl⟩,rfl⟩,by rw[B4,G4]⟩};{rintro⟨_,⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩;exact⟨d a,⟨a,ha,rfl⟩,-d b,⟨d b,⟨b,hb,rfl⟩,rfl⟩,by rw[B4,G4]⟩});have pc:(O o).toReal≤(2:C)^(k+2)*j:=(by rw[l7,kv];exact ld);obtain⟨qA,kh,pw,lv,q0,ho,l4,_⟩:=i0 hf hh hp;obtain⟨qB,ki,pm,lx,pq,hn,la,_⟩:=i0 hr hk k1;obtain⟨_,_,kp,pl⟩:=Z1 hf hh hp;obtain⟨_,_,kr,q1⟩:=Z1 hr hk k1;have k2:C4 o:=b4 hf hr;have ky:K8 C o:=z8 hh hk;have l0:(M o).Nonempty:=Z8 hp k1;obtain⟨py,li,_,px⟩:=Z1 k2 ky l0;set uC:=sInf ((λx:G (k+2)=>x 0) '' o);set vC:=sSup ((λx:G (k+2)=>x 0) '' o);have kb:=W8 k2 ky l0
 have kx:∀s∈N5 (0:C) 1,A2 w (qA s)=A2 h6 (qB s):=by
  intro m hi;by_contra qc;let a:C->C:=λs=>A2 w (qA s)
  let b:C->C:=(λs=>A2 h6 (qB s));let z:C->C:=(λs=>qA s+qB s);let z':C->C:=(λs=>j/a s+j/b s);let f:C->C:=(λs=>(2:C)^(k+1)*j * (W0 (a s)-W0 (b s))^2/W0 (a s*b s));have hg:∀s∈N5 (0:C) 1,0< a s:=(λs hs=>(kp (qA s) (ho s hs)).2);have hd:∀s∈N5 (0:C) 1,0< b s:=(λs hs=>(kr (qB s) (hn s hs)).2)
  have lw:0< f m:=by
   have q8:=hg m hi;have q6:=hd m hi;have ly:W0 (a m)-W0 (b m)≠0:=by intro qj;have h1:W0 (a m)=W0 (b m):=sub_eq_zero.mp qj;have h2:=C3 (λt=>t^2) h1;rw[Y4 q8.le,Y4 q6.le]at h2;exact qc h2
   have q2:0<(W0 (a m)-W0 (b m))^2:=
    sq_pos_of_ne_zero ly
   dsimp only[f];positivity
  have k6:N7 a (N5 (0:C) 1):=
   pl.comp (kh.mono Ioo_subset_Icc_self) ho
  have k7:N7 b (N5 (0:C) 1):=
   q1.comp (ki.mono Ioo_subset_Icc_self) hn
  have kn:N7 f (N5 (0:C) 1):=by
   have h1:N7 (λs=>(2:C)^(k+1)*j * (W0 (a s)-W0 (b s))^2) (N5 (0:C) 1):=
    continuousOn_const.mul ((k6.sqrt.sub k7.sqrt).pow 2)
   have h2:N7 (λs=>W0 (a s*b s)) (N5 (0:C) 1):=
    (k6.mul k7).sqrt
   exact h1.div h2 λs hs=>(Vf.mpr (I3 (hg s hs) (hd s hs))).ne'
  have p0:Y8 f m:=kn.continuousAt (isOpen_Ioo.mem_nhds hi);obtain⟨kq,q4,kk⟩:=z2.mp p0 (f m/2) (by positivity);let η : C:=min (kq/2) (min (m/2) ((1-m)/2));have pk:0< η:=O9 (by positivity) (O9 (by linarith[hi.1]) (by linarith[hi.2]));have qk:0< m - η:=(by have : η≤ m/2:=(D6 _ _).trans (E2 _ _);linarith[hi.1]);have qd:m + η < 1:=(by have : η≤(1-m)/2:=(D6 _ _).trans (D6 _ _);linarith[hi.2]);let n:C:=min ((m - η)/2) (min ((1-(m + η))/2) ((η * f m)/(4*(2:C)^(k+2)*j)));have h7:0< n:=O9 (by linarith) (O9 (by linarith) (by positivity));have k3:n< m - η:=M6 (E2 _ _) (by linarith);have hq:m + η < 1-n:=(by have:n≤(1-(m + η))/2:=(D6 _ _).trans (E2 _ _);linarith);have hj:n<1/2:=by linarith
  have ph:2*n * ((2:C)^(k+2)*j)< η * f m:=by
   have h1:n≤(η * f m)/(4*(2:C)^(k+2)*j):=
    (D6 _ _).trans (D6 _ _)
   have h2:0<(2:C)^(k+2)*j:=(by positivity);have h3:=E9 h1 h2.le;have h4:(η * f m)/(4*(2:C)^(k+2)*j)*((2:C)^(k+2)*j) = η * f m/4:=(by have hne':(2:C)^(k+2)*j≠0:=h2.ne';have pp:4*(2:C)^(k+2)*j=4*((2:C)^(k+2)*j):=(by ring);rw[pp,div_mul_eq_div_mul_one_div];field_simp[hne']);have h5:0< η * f m:=I3 pk lw;linarith
  have hz:n≤1-n:=by linarith
  have qh:∀s∈D8 n (1-n),(2:C)^(k+2)*j+f s≤(A2 o ∘ z) s*z' s:=by
   intro s hs;have h8:s∈N5 (0:C) 1:=⟨by linarith[hs.1],by linarith[hs.2]⟩;have k5:=hg s h8;have ke:=hd s h8
   have qm:=n8 (k+1) (by omega)
    (D4 w (qA s)) (D4 h6 (qB s))
    (F1 hf _) (R3 hh _) (kp (qA s) (ho s h8)).1
    (F1 hr _) (R3 hk _) (kr (qB s) (hn s h8)).1
   have lm:(O (Q6 (D4 w (qA s)) (D4 h6 (qB s)))).toReal≤ A2 o (z s):=
    H6 (F1 k2 _).measure_lt_top.ne
     (G0 (zn w h6 (qA s) (qB s)))
   have qb:(2:C)^(k+1)*W0 (a s*b s)≤(a s^(1/((k+1:D5):C))+b s^(1/((k+1:D5):C)))^(k+1):=by
    have qo:(0:C)<((k+1:D5):C):=zt.mpr (by omega);have hx:0≤ a s^(1/((k+1:D5):C)):=vh k5.le _;have hy:0≤ b s^(1/((k+1:D5):C)):=vh ke.le _
    have h2:2*(a s*b s)^(1/(2*((k+1:D5):C)))≤ a s^(1/((k+1:D5):C))+b s^(1/((k+1:D5):C)):=by
     have qv:=Qe
      (w₁:=(1/2:C)) (w₂:=1/2) (by norm_num) (by norm_num) hx hy (by norm_num)
     have hl:(a s^(1/((k+1:D5):C)))^(1/2:C)*(b s^(1/((k+1:D5):C)))^(1/2:C)=(a s*b s)^(1/(2*((k+1:D5):C))):=(by rw[<-Z7 k5.le,<-Z7 ke.le,<-Vg k5.le ke.le];congr 1;ring);linarith
    have lg:=pow_le_pow_left₀ (by positivity) h2 (k+1);rw[zf,<-X4 ((a s*b s)^_),<-Z7 (by positivity)]at lg;have pt:1/(2*((k+1:D5):C))*((k+1:D5):C)=1/2:=(by field_simp[qo.ne']);rw[pt,<-Real.sqrt_eq_rpow]at lg;exact lg
   have qe:(2:C)^(k+1)*W0 (a s*b s)≤ A2 o (z s):=
    (qb.trans qm).trans lm
   have p1:0≤ z' s:=by dsimp only[z'];positivity
   have qf:(2:C)^(k+2)*j+f s=(2:C)^(k+1)*W0 (a s*b s)*z' s:=by
    dsimp only[f,z'];rw[Real.sqrt_mul k5.le];set ra:=W0 (a s);set rb:=W0 (b s);have q5:ra≠0:=(Vf.mpr k5).ne';have qn:rb≠0:=(Vf.mpr ke).ne';have po:a s=ra^2:=(Y4 k5.le).symm;have pv:b s=rb^2:=(Y4 ke.le).symm;rw[po,pv];have p2:(2:C)^(k+2)=(2:C)^(k+1)*2:=by ring
    rw[p2];field_simp[q5,qn];ring
   rw[qf];exact E9 qe p1
  have k8:N7 z (Jh n (1-n)):=by
   rw[c3 hz];exact(kh.add ki).mono λs hs=>⟨by linarith[hs.1],by linarith[hs.2]⟩
  have l6:∀s∈N5 (min n (1-n)) (max n (1-n)),W3 z (z' s) s:=(by intro s hs;rw[min_eq_left hz,zg hz]at hs;have h8:s∈N5 (0:C) 1:=⟨by linarith[hs.1],by linarith[hs.2]⟩;have h1:=l4 s h8;rw[k4]at h1;have h2:=la s h8;rw[kg]at h2;exact h1.add h2);have lr:∀s∈N5 (min n (1-n)) (max n (1-n)),0≤ z' s:=by intro s hs;rw[min_eq_left hz,zg hz]at hs;have h8:s∈N5 (0:C) 1:=⟨by linarith[hs.1],by linarith[hs.2]⟩;have ha:=hg s h8;have hb:=hd s h8;dsimp only[z'];positivity
  have pr:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
   (g:=A2 o) k8 l6 lr
  have kc:∀s∈N5 (0:C) 1,z s∈D8 uC vC:=by intro s hs;obtain⟨yA,qp⟩:=(kp (qA s) (ho s hs)).1.mono A8;obtain⟨yB,qa⟩:=(kr (qB s) (hn s hs)).1.mono A8;have h0:=li _ ⟨_,qp,_,qa,rfl⟩;simp only[zq,Z]at h0;exact h0
  have q3:∫ t in z n..z (1-n),A2 o t≤(O o).toReal:=by
   rw[W7 k2 py.le li];have lp:(∫ t in uC..vC,A2 o t)=(∫ t in uC..z n,A2 o t)+(∫ t in z n..z (1-n),A2 o t)+(∫ t in z (1-n)..vC,A2 o t):=(by rw[intervalIntegral.integral_add_adjacent_intervals (kb uC (z n)) (kb (z n) (z (1-n))),intervalIntegral.integral_add_adjacent_intervals (kb uC (z (1-n))) (kb (z (1-n)) vC)]);rw[lp]
   have h1:0≤ ∫ t in uC..z n,A2 o t:=
    intervalIntegral.integral_nonneg (kc n ⟨h7,by linarith⟩).1 λ_ _=>G7
   have h3:0≤ ∫ t in z (1-n)..vC,A2 o t:=
    intervalIntegral.integral_nonneg (kc (1-n) ⟨by linarith,by linarith⟩).2 λ_ _=>G7
   linarith
  have l2:V2 (λs=>(A2 o ∘ z) s*z' s) O n (1-n):=by
   have hw:D8 n (1-n)⊆N5 (0:C) 1:=λs hs=>
    ⟨by linarith[hs.1],by linarith[hs.2]⟩
   have hcont_z':N7 z' (D8 n (1-n)):=
    (continuousOn_const.div (k6.mono hw) λs hs=>(hg s (hw hs)).ne').add
     (continuousOn_const.div (k7.mono hw) λs hs=>(hd s (hw hs)).ne')
   have ka:StrictMonoOn z (D8 0 1):=λqt lj qr lh pj=>
    add_lt_add (q0 lj lh pj) (pq lj lh pj)
   have ln:N7 (A2 o ∘ z) (D8 n (1-n)):=by
    refine px.comp (by rw[c3 hz]at k8;exact k8) ?_;intro s hs
    have h1:z (n/2)< z s:=ka ⟨by linarith[h7],by linarith[hj]⟩
     ⟨by linarith[h7,hs.1],by linarith[h7,hs.2]⟩ (by linarith[h7,hs.1])
    have h2:z s< z (1-n/2):=ka ⟨by linarith[h7,hs.1],by linarith[h7,hs.2]⟩
     ⟨by linarith[hj],by linarith[h7]⟩ (by linarith[h7,hs.2])
    exact⟨M6 (kc (n/2) ⟨by linarith[h7],by linarith[hj]⟩).1 h1,D9 h2 (kc (1-n/2) ⟨by linarith[hj],by linarith[h7]⟩).2⟩
   exact(ln.mul hcont_z').intervalIntegrable_of_Icc hz
  have hc:∀a' b':C,n≤ a'->a'≤ b'->b'≤1-n->V2 f O a' b':=by intro a' b' ha' hab' hb';refine(kn.mono ?_).intervalIntegrable;intro s hs;rw[c3 hab']at hs;exact⟨by linarith[h7,ha',hs.1],by linarith[h7,hb',hs.2]⟩
  have p4:=intervalIntegral.integral_mono_on hz
   (intervalIntegrable_const.add (hc n (1-n) le_rfl hz le_rfl)) l2 qh
  rw[pr,intervalIntegral.integral_add i2 (hc n (1-n) le_rfl hz le_rfl),intervalIntegral.integral_const,P]at p4
  have pe : η * f m≤ ∫ s in n..(1-n),f s:=by
   have q9:(∫ s in n..(1-n),f s)=(∫ s in n..(m - η),f s)+(∫ s in (m - η)..(m + η),f s)+(∫ s in (m + η)..(1-n),f s):=by
    rw[intervalIntegral.integral_add_adjacent_intervals (hc n (m - η) le_rfl k3.le (by linarith)) (hc (m - η) (m + η) k3.le (by linarith) hq.le),
     intervalIntegral.integral_add_adjacent_intervals
      (hc n (m + η) le_rfl (by linarith) hq.le)
      (hc (m + η) (1-n) (by linarith) hq.le le_rfl)]
   have ll:∀s∈D8 n (1-n),0≤ f s:=(λs hs=>by have h8:s∈N5 (0:C) 1:=⟨by linarith[hs.1],by linarith[hs.2]⟩;have ha:=hg s h8;have hb:=hd s h8;dsimp only[f];positivity)
   have qu:0≤ ∫ s in n..(m - η),f s:=
    intervalIntegral.integral_nonneg k3.le λs hs=>ll s ⟨hs.1,by linarith[hs.2]⟩
   have qx:0≤ ∫ s in (m + η)..(1-n),f s:=
    intervalIntegral.integral_nonneg hq.le λs hs=>ll s ⟨by linarith[hs.1],hs.2⟩
   have qw:(2 * η)*(f m/2)≤ ∫ s in (m - η)..(m + η),f s:=by
    have q7:∀s∈D8 (m - η) (m + η),f m/2≤ f s:=by
     intro s hs
     have p6:dist s m< kq:=by
      rw[b2,jt];have : η≤ kq/2:=E2 _ _;constructor <;> linarith[hs.1,hs.2]
     have ps:=kk p6;rw[b2,jt]at ps;linarith
    have ql:=intervalIntegral.integral_mono_on (by linarith:m - η≤ m + η)
     i2 (hc (m - η) (m + η) k3.le (by linarith) hq.le) q7
    rw[intervalIntegral.integral_const,P]at ql;linarith
   rw[q9];linarith
  linarith
 have k0:∀s∈D8 (0:C) 1,qB s-qA s=qB 0-qA 0:=by
  intro s hs;rcases a9 hs.1 with rfl|lu;{rfl}
  . have kt:N7 (λt=>qB t-qA t) (D8 0 s):=
     (ki.sub kh).mono λt ht=>⟨ht.1,ht.2.trans hs.2⟩
    have kl:∀t∈N5 (0:C) s,W3 (λt=>qB t-qA t) 0 t:=by intro t ht;have lf:t∈N5 (0:C) 1:=⟨ht.1,ht.2.trans_le hs.2⟩;have pd:=la t lf;rw[kg]at pd;have pg:=l4 t lf;rw[k4]at pg;have lq:=pd.sub pg;rw[kx t lf,T4]at lq;exact lq
    obtain⟨qs,_,p5⟩:=exists_hasDerivAt_eq_slope (λt=>qB t-qA t)
     (λ_=>0) lu kt kl
    have qq:(qB s-qA s)-(qB 0-qA 0)=0:=(by have h1:=(div_eq_iff (by linarith:s-0≠0)).mp p5.symm;linarith);linarith
 have h9:∀y:G (k+2),(d y) 0=E1 C e y:=by
  intro y
  have p8:d e=C2 (0:Fin (k+2)) (1:C):=
   N9 (by omega) e he
  have h1:E1 C e y=E1 C (d e) (d y):=(d.inner_map_map e y).symm;simp[h1,p8,Q4]
 have k9:∫ x in w,x 0=0:=by
  have l3:w=d.symm ⁻¹' A':=by ext y;simp only[w,C7,J6];exact⟨λ⟨x,hx,kj⟩=>by rw[<-kj,d.symm_apply_apply];exact hx,λhy=>⟨d.symm y,hy,d.apply_symm_apply y⟩⟩
  have kf:=d.symm.measurePreserving.setIntegral_preimage_emb
   d.symm.toHomeomorph.measurableEmbedding (λy:G (k+2)=>(d y) 0) A'
  have l5:(λx:G (k+2)=>(d (d.symm x)) 0)=λx=>x 0:=by funext x;rw[d.apply_symm_apply]
  rw[<-l3,l5]at kf;rw[kf]
  have kw:(λy:G (k+2)=>(d y) 0)=λy=>E1 C e y:=
   funext h9
  rw[kw]
  have lo:c5 (λy:G (k+2)=>y) A' O:=
   continuous_id.continuousOn.integrableOn_compact l1
  have p7:=(x2 C e).integral_comp_comm lo;simpa[kd]using p7
 have kz:∫ x in h6,x 0=0:=by
  have l3:h6=(λx:G (k+2)=>-x) ⁻¹' w:=by ext y;simp only[h6,C7,J6];exact⟨λ⟨x,hx,kj⟩=>by rw[<-kj,I5];exact hx,λhy=>⟨-y,hy,I5 y⟩⟩
  have kf:=(Measure.measurePreserving_neg (O:Measure (G (k+2)))).setIntegral_preimage_emb
   (S4 (G (k+2))).measurableEmbedding (λy:G (k+2)=>(-y) 0) w
  have l5:(λx:G (k+2)=>(-(-x)) 0)=λx=>x 0:=by funext x;rw[I5]
  rw[<-l3,l5]at kf;rw[kf];have pz:(λy:G (k+2)=>(-y) 0)=λy=>-(y 0):=by funext y;rfl
  rw[pz,integral_neg,k9,neg_zero]
 have ko:=n9 hf hh hp kh pw lv ho l4;have km:=n9 hr hk k1 ki pm lx hn la;rw[k4,k9]at ko;rw[kg,kz]at km;have l8:∫ s in (0:C)..1,qA s=0:=(mul_eq_zero.mp ko).resolve_left lk.ne';have lc:∫ s in (0:C)..1,qB s=0:=(mul_eq_zero.mp km).resolve_left lk.ne'
 have pn:qB 0-qA 0=0:=by
  have p3:V2 qA O 0 1:=
   (kh.mono (by rw[c3 K2])).intervalIntegrable
  have p9:V2 qB O 0 1:=
   (ki.mono (by rw[c3 K2])).intervalIntegrable
  have pf:(∫ s in (0:C)..1,(qB s-qA s))=0:=by rw[intervalIntegral.integral_sub p9 p3,lc,l8,T4]
  have pa:(∫ s in (0:C)..1,(qB s-qA s))=qB 0-qA 0:=by
   have qg:∫ s in (0:C)..1,(qB s-qA s)=∫ _s in (0:C)..1,(qB 0-qA 0):=
    intervalIntegral.integral_congr λs hs=>by
     rw[c3 K2]at hs;exact k0 s hs
   rw[qg,intervalIntegral.integral_const,N0,H4]
  linarith
 have ku:qB 1=qA 1:=(by have h1:=k0 1 (right_mem_Icc.mpr K2);linarith);rw[lx,lv]at ku;have lz:(λx:G (k+2)=>x 0) '' w=(λx:G (k+2)=>E1 C e x) '' A':=(by ext t;simp only[w,C7];exact⟨λ⟨_,⟨x,hx,rfl⟩,ht⟩=>⟨x,hx,by rwa[<-h9 x]⟩,λ⟨x,hx,ht⟩=>⟨d x,⟨x,hx,rfl⟩,by rwa[h9 x]⟩⟩);have pb:(λx:G (k+2)=>x 0) '' h6=(λx:G (k+2)=>E1 C e x) '' ((λx=>-x) '' A'):=(by ext t;simp only[h6,w,C7];constructor;{rintro⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩;exact⟨-x,⟨x,hx,rfl⟩,by rw[<-G4,h9 (-x)]⟩};{rintro⟨_,⟨x,hx,rfl⟩,rfl⟩;exact⟨-(d x),⟨d x,⟨x,hx,rfl⟩,rfl⟩,by rw[<-G4,h9 (-x)]⟩});rw[lz,pb]at ku;exact ku.symm
private lemma V4 {m:D5}(hm:1≤ m){d:A5 (G m)}(hAc:C4 d)(hAv:K8 C d)(hAi:(M d).Nonempty)(k9:(O (m9 d ((λx=>-x) '' d))).toReal≤(O d).toReal):∃c:G m,∀x:G m,x∈d↔(2:C)•c-x∈d:=by
 by_cases ke:m=1
 . subst ke
   let e:G 1 ≃ₗᵢ[C] C:=
    { toFun:=λx=>x 0
      invFun:=λt=>C2 0 t
      map_add':=λ_ _=>rfl
      map_smul':=λ_ _=>rfl
      left_inv:=λx=>by ext i;fin_cases i;simp
      right_inv:=λt=>by simp
      norm_map':=λx=>by
       change ‖x 0‖=‖x‖;rw[L1,C0];simp[Qo] }
   have l:C4 (e '' d):=hAc.image e.continuous;have hw:K8 C (e '' d):=hAv.linear_image e.toLinearMap;have k3:(e '' d).Nonempty:=(hAi.mono A8).image e;let u:=sInf (e '' d);let v:=sSup (e '' d);have hu:u∈e '' d:=l.sInf_mem k3;have hv:v∈e '' d:=l.sSup_mem k3
   have hg:e '' d=D8 u v:=Set.Subset.antisymm
    (λt ht=>⟨csInf_le l.bddBelow ht,m4 l.bddAbove ht⟩)
    (hw.ordConnected.out hu hv)
   refine⟨e.symm ((u+v)/2),λx=>?_⟩;have o:∀y:G 1,y∈d↔e y∈D8 u v:=(λy=>by rw[<-hg];exact⟨λhy=>⟨y,hy,rfl⟩,λ⟨z,hz,hn⟩=>e.injective hn▸hz⟩);rw[o x,o ((2:C)•e.symm ((u+v)/2)-x),E7,X,e.apply_symm_apply,P];constructor <;> intro⟨h1,h2⟩ <;> constructor <;> linarith
 . obtain⟨k,rfl⟩:∃k:D5,m=k+2:=⟨m-2,by omega⟩;set g:=(O d).toReal;have hq:0< g:=C1 hAc hAi;let c:G (k+2):=g⁻¹•∫ x in d,x;let A':A5 (G (k+2)):=(λx=>x-c) '' d;have h3:C4 A':=hAc.image (continuous_id.sub A9)
   have hk:K8 C A':=by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv k7;refine⟨u•a+v•b,hAv ha hb hu hv k7,?_⟩;have h1:(u+v)•c=c:=by rw[k7,H4]
    change u•a+v•b-c=u•(a-c)+v•(b-c)
    calc u•a+v•b-c=u•a+v•b-(u+v)•c:=by rw[h1]
     _=u•(a-c)+v•(b-c):=by module
   have hh:(M A').Nonempty:=by
    obtain⟨h7,hp⟩:=hAi;obtain⟨r,hr,k1⟩:=F5.mp (T5.mp hp);refine⟨h7-c,T5.mpr (F5.mpr ⟨r,hr,?_⟩)⟩;intro y hy;refine⟨y+c,k1 ?_,by abel⟩;rw[A4,B9]at hy ⊢;have:y+c-h7=y-(h7-c):=by abel
    rw[this];exact hy
   have hf:O A'=O d:=(by have h6:A'=(λx=>c+x) ⁻¹' d:=(by ext y;simp only[A',C7,J6];exact⟨λ⟨x,hx,ho⟩=>by rw[<-ho];simpa[Qm]using hx,λhy=>⟨c+y,hy,by abel⟩⟩);rw[h6,K5]);have k0:(O A').toReal=g:=by rw[hf]
   have n:∫ x in A',x=0:=by
    have h6:A'=(λx=>c+x) ⁻¹' d:=by ext y;simp only[A',C7,J6];exact⟨λ⟨x,hx,ho⟩=>by rw[<-ho];simpa[Qm]using hx,λhy=>⟨c+y,hy,by abel⟩⟩
    have k6:=(measurePreserving_add_left O c).setIntegral_preimage_emb
     (a0 c).measurableEmbedding (λy:G (k+2)=>y-c) d
    have k2:(λx:G (k+2)=>(c+x)-c)=id:=(by funext x;abel);rw[<-h6,k2]at k6
    have hc:c5 (λy:G (k+2)=>y) d O:=
     continuous_id.continuousOn.integrableOn_compact hAc
    have hj:c5 (λ_:G (k+2)=>c) d O:=
     continuousOn_const.integrableOn_compact hAc
    change ∫ x in A',id x=0;rw[k6,integral_sub hc hj,setIntegral_const,Qt,show (O d).toReal=g from rfl];dsimp only[c];rw[F8,H0 hq.ne',H4,T4]
   have hd:m9 A' ((λx=>-x) '' A')=m9 d ((λx=>-x) '' d):=(by ext z;simp only[m9,D1,A',C7];constructor;{rintro⟨_,⟨a,ha,rfl⟩,_,⟨_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩;exact⟨a,ha,-b,⟨b,hb,rfl⟩,by module⟩};{rintro⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩;exact⟨a-c,⟨a,ha,rfl⟩,-(b-c),⟨b-c,⟨b,hb,rfl⟩,rfl⟩,by module⟩});have h5:(O (Q6 A' ((λx=>-x) '' A'))).toReal≤(2:C)^(k+2)*(O A').toReal:=(by rw[a7,hd,k0];exact E4 k9 (by positivity));have h8:=vn h3 hk hh n h5
   have h0:∀x:G (k+2),x∈A'->-x∈A':=by
    intro x hx;by_contra k8
    obtain⟨f,α,hl,k5⟩:=
     geometric_hahn_banach_closed_point hk h3.isClosed k8
    let w:G (k+2):=(InnerProductSpace.toDual C (G (k+2))).symm f;have j:∀y:G (k+2),f y=E1 C w y:=(λy=>by have:=InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G (k+2)) (y:=f) (x:=y);exact this.symm);have h9:w≠0:=(by intro k4;have h1:=hl x hx;rw[j x,k4,g0]at h1;rw[j (-x),k4,g0]at k5;linarith);let e:G (k+2):=‖w‖⁻¹•w;have he:‖e‖=1:=by dsimp only[e];rw[C5,W (inv_nonneg.mpr (B8 w)),E8 (norm_ne_zero_iff.mpr h9)]
    have kb:BddAbove ((λy:G (k+2)=>E1 C e y) '' A'):=
     (h3.image (x2 C e).continuous).bddAbove
    have h4:BddAbove ((λy:G (k+2)=>E1 C e y) '' ((λy=>-y) '' A')):=
     ((h3.image U6).image (x2 C e).continuous).bddAbove
    have kc:sSup ((λy:G (k+2)=>E1 C e y) '' A')≤‖w‖⁻¹ * α:=by apply csSup_le ((hh.mono A8).image _);rintro _ ⟨y,hy,rfl⟩;have h1:=hl y hy;rw[j y]at h1;dsimp only[e];rw[J0,H7];exact E4 h1.le (inv_nonneg.mpr (B8 w))
    have kd:‖w‖⁻¹ * α < sSup ((λy:G (k+2)=>E1 C e y) '' ((λy=>-y) '' A')):=by
     have ka:E1 C e (-x)∈(λy:G (k+2)=>E1 C e y) '' ((λy=>-y) '' A'):=
      ⟨-x,⟨x,hx,rfl⟩,rfl⟩
     have kf:=m4 h4 ka;have kg:‖w‖⁻¹ * α < E1 C e (-x):=(by dsimp only[e];rw[J0,H7,<-j (-x)];exact Z6 k5 (inv_pos.mpr (norm_pos_iff.mpr h9)));linarith
    linarith[h8 e he]
   refine⟨c,λx=>?_⟩
   have hi:∀y:G (k+2),y∈d↔y-c∈A':=λy=>by
    simp only[A',C7]
    exact⟨λhy=>⟨y,hy,rfl⟩,λ⟨z,hz,hn⟩=>by
     have:z=y:=sub_left_inj.mp hn;rwa[<-this]⟩
   rw[hi x,hi ((2:C)•c-x)];have hg:(2:C)•c-x - c = -(x-c):=by module
   rw[hg];exact⟨λhx=>h0 _ hx,λhx=>by simpa[I5]using h0 _ hx⟩
private lemma J7 {m:D5}{d:A5 (G m)}(hAv:K8 C d){a b:G m}(ha:a∈d)(n:b∈M d){t:C}(e:0< t)(o:t≤1):(1-t)•a+t•b∈M d:=by obtain⟨r,l,f⟩:=F5.mp (T5.mp n);rw[T5,F5];refine⟨t*r,I3 e l,λx j=>?_⟩;rw[A4,B9]at j;let y:G m:=b+t⁻¹•(x-((1-t)•a+t•b));have hy:y∈d:=(by apply f;rw[A4,B9,G5,C5,W (inv_nonneg.mpr e.le),W4 e];exact j);have g:x=(1-t)•a+t•y:=(by simp only[y,d4,F8,H0 e.ne',H4];abel);rw[g];exact hAv ha hy (by linarith) e.le (by ring)
private lemma m7 {m:D5}{d:A5 (G m)}(hAv:K8 C d)(hAi:M d=∅):O d=0:=by
 by_cases he:d.Nonempty
 . obtain⟨n,hn⟩:=he;let l:A5 (G m):=(λx=>x-n) '' d;let e:a3 C (G m):=B6 C l;by_cases hW:e=⊤
   . exfalso;obtain⟨s,hf,h0,hj⟩:=exists_linearIndependent C l;change B6 C s=e at h0;rw[hW]at h0
     let b:Qu s C (G m):=
      Module.Basis.mk hj (by rw[Subtype.range_coe_subtype];simpa using h0.ge)
     have:Finite s:=Module.Finite.finite_basis b;have:Fintype s:=Fintype.ofFinite s;let g:D5:=Fintype.card s
     let f:A5 (G m):=
      {x:G m|(∀i:s,0< b.repr x i)/\∑i:s,b.repr x i<1}
     have h9:T1 f:=by
      have h1:T1 {x:G m|∀i:s,0< b.repr x i}:=by
       have:{x:G m|∀i:s,0< b.repr x i}=⋂i:s,{x:G m|0< b.repr x i}:=(by ext x;simp);rw[this]
       exact isOpen_iInter_of_finite λi=>
        d6 A9
         ((Y (b.coord i)))
      have h2:T1 {x:G m|∑i:s,b.repr x i<1}:=by
       have hk:L2 (λx:G m=>∑i:s,b.repr x i):=
        continuous_finsetSum _ λi _=>
         Y (b.coord i)
       exact d6 hk A9
      exact h1.inter h2
     have hc:(λx=>n+x) '' f⊆d:=by
      rintro _ ⟨x,⟨hh,hw⟩,rfl⟩;have hi:x=∑i:s,b.repr x i•(i:G m):=(by have h:=b.sum_repr x;simpa[b,Module.Basis.mk_apply]using h.symm);let h4:C:=1-∑i:s,b.repr x i;have ho:0≤ h4:=by dsimp only[h4];linarith
      have hq:∀i:s,n+(i:G m)∈d:=by
       intro i;obtain⟨y,hz,hp⟩:=hf i.2;dsimp only at hp;have:n+(i:G m)=y:=by rw[<-hp];abel
       rwa[this]
      let h8:Option s->G m:=(λo=>Option.elim o n (λi=>n+(i:G m)));let h6:Option s->C:=(λo=>Option.elim o h4 (λi=>b.repr x i));have hd:∑o:Option s,h6 o=1:=(by rw[Fintype.sum_option];simp only[h6,h4,Option.elim_none,Option.elim_some];ring);have hb:∑o:Option s,h6 o•h8 o=n+x:=(by rw[Fintype.sum_option];simp only[h6,h8,h4,Option.elim_none,Option.elim_some,d4,xj,<-Finset.sum_smul];rw[<-hi,<-g6,<-o5,jl,H4]);show n+x∈d;rw[<-hb]
      exact hAv.sum_mem (λo _=>by cases o <;> simp[h6,ho,(hh _).le])
       hd (λo _=>by cases o <;> simp[h8,hn,hq])
     let h3:G m:=∑i:s,(1/((g+1:D5):C))•(i:G m);have w:∀i:s,b.repr h3 i=1/((g+1:D5):C):=(by intro i;have h1:h3=∑j:s,(1/((g+1:D5):C))•b j:=(by dsimp only[h3];congr 1;funext j;simp[b,Module.Basis.mk_apply]);rw[h1,Ky,Finsupp.coe_finsetSum,Finset.sum_apply];simp[b.repr_self,Finsupp.single_apply])
     have hg:h3∈f:=by
      refine⟨λi=>by rw[w i];positivity,?_⟩
      simp_rw[w,U1,Finset.card_univ,f8];change (g:C)*(1/((g+1:D5):C))<1;rw[mul_one_div,n4 (by positivity)];push_cast;linarith
     have h7:T1 ((λx=>n+x) '' f):=
      (a0 n).isOpenMap f h9
     have h5:n+h3∈M d:=
      K1 hc h7 ⟨h3,hg,rfl⟩
     rw[hAi]at h5;exact h5
   . have hr:d⊆(λx=>n+x) '' (e:A5 (G m)):=by
      intro x hx;refine⟨x-n,I9 ⟨x,hx,rfl⟩,by abel⟩
     have hl:O ((λx=>n+x) '' (e:A5 (G m)))=0:=(by have hu:(λx=>n+x) '' (e:A5 (G m))=(λx=>(-n)+x) ⁻¹' (e:A5 (G m)):=(by ext y;simp only[C7,J6];exact⟨λ⟨x,hx,hv⟩=>by rw[<-hv];simpa using hx,λhy=>⟨-n+y,hy,by abel⟩⟩);rw[hu,K5];exact O8 O e hW);exact L6 hr hl
 {rw[O3.mp he,measure_empty]}
private lemma K6 {m:D5}{d:A5 (G m)}(hAc:C4 d)(hAv:K8 C d):O (M d)=O d/\O (J4 d)=0:=by
 by_cases hAi:(M d).Nonempty
 . obtain⟨e,he⟩:=hAi;let A':A5 (G m):=(λx=>x-e) '' d;have j:C4 A':=hAc.image (continuous_id.sub A9)
   have hj:K8 C A':=by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv hg;refine⟨u•a+v•b,hAv ha hb hu hv hg,?_⟩;have h1:(u+v)•e=e:=by rw[hg,H4]
    change u•a+v•b-e=u•(a-e)+v•(b-e)
    calc u•a+v•b-e=u•a+v•b-(u+v)•e:=by rw[h1]
     _=u•(a-e)+v•(b-e):=by module
   have h8:(0:G m)∈M A':=(by obtain⟨r,hr,hd⟩:=F5.mp (T5.mp he);rw[T5,F5];refine⟨r,hr,λx hx=>⟨x+e,hd ?_,by abel⟩⟩;rw[A4,B9,b3];simpa[A4,B5]using hx);have h6:O A'=O d:=(by have w:A'=(λx=>e+x) ⁻¹' d:=(by ext y;simp only[A',C7,J6];exact⟨λ⟨x,hx,hc⟩=>by rw[<-hc];simpa using hx,λhy=>⟨e+y,hy,by abel⟩⟩);rw[w,K5]);have h7:O (M A')=O (M d):=(by have hl:M A'=(λx=>e+x) ⁻¹' M d:=(by have w:A'=(λx=>e+x) ⁻¹' d:=(by ext y;simp only[A',C7,J6];exact⟨λ⟨x,hx,hc⟩=>by rw[<-hc];simpa using hx,λhy=>⟨e+y,hy,by abel⟩⟩);rw[w];exact((a0 e).preimage_interior d).symm);rw[hl,K5])
   have h5:∀f:C,0< f->f<1->f^m*(O A').toReal≤(O (M A')).toReal:=by
    intro f l hq
    have hh:f•A'⊆M A':=by
     rintro _ ⟨x,hx,rfl⟩;have ho:f•x=(1-(1-f))•x+(1-f)•(0:G m):=by module
     show f•x∈M A';rw[ho];exact J7 hj hx h8 (by linarith) (by linarith)
    have o:O (f•A')=X3 (f^m)*O A':=by rw[P5 _ l.le,C9,e4 l.le]
    have h2:(O:Measure (G m)) (M A')≠⊤:=
     (M6 (G0 (A8 (s:=A'))) j.measure_lt_top).ne
    have h4:=H6 h2 (G0 hh);rw[o,K4,J1 (W2 l.le m)]at h4;exact h4
   have h9:(O (M A')).toReal=(O A').toReal:=by
    apply M1;{exact H6 j.measure_lt_top.ne (G0 A8)}
    . have hf:J3 (λn:D5=>(1-1/((n:C)+2))^m*(O A').toReal)
       M8 (𝓝 ((O A').toReal)):=by
       have h1:J3 (λn:D5=>1-1/((n:C)+2)) M8 (𝓝 1):=(by have h0:J3 (λn:D5=>(1:C)/((n:C)+2)) M8 (𝓝 0):=(by have:(λn:D5=>(1:C)/((n:C)+2))=(λk:D5=>(1:C)/((k:C)+1)) ∘ (λn:D5=>n+1):=(by funext n;dsimp only[jj];push_cast;ring_nf);rw[this];exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (vl 1));simpa using tendsto_const_nhds.sub h0);simpa using (h1.pow m).mul_const (O A').toReal
      exact le_of_tendsto hf (M4 λn:D5=>by
       have hn:(2:C)≤(n:C)+2:=(by linarith[L0 (α:=C) n]);have hk:0<1-1/((n:C)+2):=(by have:(1:C)/((n:C)+2)<1:=(n4 (by linarith)).mpr (by linarith);linarith);have hi:1-1/((n:C)+2)<1:=(by have:(0:C)<1/((n:C)+2):=(by positivity);linarith);exact h5 _ hk hi)
   have g:O (M d)=O d:=(by rw[<-h7,<-h6];exact(ENNReal.toReal_eq_toReal_iff' (M6 (G0 A8) j.measure_lt_top).ne j.measure_lt_top.ne).mp h9);refine⟨g,?_⟩;have hp:J4 d=d \ M d:=(by rw[J4,hAc.isClosed.closure_eq]);rw[hp,measure_sdiff A8 isOpen_interior.nullMeasurableSet (M6 (G0 A8) hAc.measure_lt_top).ne,g,tsub_self]
 {rw[O3]at hAi;have h3:O d=0:=m7 hAv hAi;refine⟨by rw[hAi,measure_empty,h3],?_⟩;exact L6 hAc.isClosed.frontier_subset h3}
private lemma O7 {m:D5}{r:C}(d:0< r):O (A1 (0:G m) r)=X3 (r^m)*O (A1 (0:G m) 1):=by have e:A1 (0:G m) r=r•A1 (0:G m) 1:=(by ext x;simp only[B1,B5,Jc];constructor;{intro f;refine⟨r⁻¹•x,?_,by rw[F8,H0 d.ne',H4]⟩;rw[C5,W (inv_nonneg.mpr d.le)];exact(g5 d).mpr (by linarith)};{rintro⟨y,hy,rfl⟩;rw[C5,W d.le];nlinarith});rw[e,P5 _ d.le,C9,e4 d.le]
private lemma jb {d:D5}(hd:1≤ d){f l:A5 (G d)}(hf:C4 f)(h8:K8 C f)(h0:(0:G d)∈M f)(k4:I7 f l):∃c:G d,∀x:G d,x∈f↔(2:C)•c-x∈f:=by
 have ku:(M f).Nonempty:=⟨0,h0⟩;let g:A5 (G d):=m9 f ((λx=>-x) '' f);have ke:C4 ((λx=>-x) '' f):=hf.image U6;have lb:K8 C ((λx=>-x) '' f):=(by rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv k6;exact⟨u•a+v•b,h8 ha hb hu hv k6,by module⟩);have lf:C4 g:=(by have:g=(2:C)⁻¹•Q6 f ((λx=>-x) '' f):=c6 _ _;rw[this];exact(b4 hf ke).image (vi _));have lk:K8 C g:=(by rintro _ ⟨h5,hk,_,⟨o,hi,rfl⟩,rfl⟩ _ ⟨h6,hj,_,⟨m,hh,rfl⟩,rfl⟩ u v hu hv k6;refine⟨u•h5+v•h6,h8 hk hj hu hv k6,-(u•o+v•m),⟨u•o+v•m,h8 hi hh hu hv k6,rfl⟩,by module⟩);have ls:(0:G d)∈M g:=by obtain⟨r,hr,h9⟩:=F5.mp (T5.mp h0);rw[T5,F5];refine⟨r,hr,λz hz=>⟨z,h9 hz,-(-z),⟨-z,h9 (by simpa[A4,B5]using hz),rfl⟩,?_⟩⟩;module
 have k8:∀t∈l,∀t'∈l,t≠t'->T3 (M ((λx=>t+x) '' g)) (M ((λx=>t'+x) '' g)):=by
  intro t ht t' hp he;rw[D7];intro z kw k9;rw[B7]at kw k9;obtain⟨l8,kt,kd⟩:=kw;obtain⟨l7,km,ka⟩:=k9
  have hc:∀q∈M g,∃a∈M f,∃b∈M f,q=(2:C)⁻¹•(a-b):=by
   intro q hq;obtain⟨r,hr,h9⟩:=F5.mp (T5.mp hq);let δ : C:=r/(2*(‖q‖+1));have lh:0< δ:=by positivity
   have la:(1 + δ)•q∈g:=by
    apply h9;rw[A4,B9];have l3:(1 + δ)•q-q = δ•q:=by module
    rw[l3,C5,W lh.le];dsimp only[δ];have l1:0<2*(‖q‖+1):=by positivity
    rw[P3,J2 l1];nlinarith[B8 q]
   obtain⟨a,ha,_,⟨b,hb,rfl⟩,l4⟩:=la;have hw:0<1 + δ:=by linarith
   let w:C:=(1 + δ)⁻¹;have lm:0< w:=inv_pos.mpr hw;have lp:w<1:=(by dsimp only[w];exact(inv_lt_one₀ hw).mpr (by linarith));have ha':w•a∈M f:=(by have:w•a=(1-(1-w))•a+(1-w)•(0:G d):=(by module);rw[this];exact J7 h8 ha h0 (by linarith) (by linarith));have hb':w•b∈M f:=(by have:w•b=(1-(1-w))•b+(1-w)•(0:G d):=(by module);rw[this];exact J7 h8 hb h0 (by linarith) (by linarith));refine⟨w•a,ha',w•b,hb',?_⟩;have hq':=C3 (λv=>w•v) l4;rw[F8,E8 hw.ne',H4]at hq';rw[hq'];module
  obtain⟨h5,hk,o,hi,rfl⟩:=hc l8 kt;obtain⟨h6,hj,m,hh,rfl⟩:=hc l7 km;let h3:G d:=(2:C)⁻¹•(h5+m);let h7:G d:=(2:C)⁻¹•(h6+o);have kl:h3∈M f:=(by have:h3=(1/2:C)•h5+(1/2:C)•m:=(by dsimp only[h3];module);rw[this];exact h8.interior hk hh (by norm_num) (by norm_num) (by norm_num));have kg:h7∈M f:=(by have:h7=(1/2:C)•h6+(1/2:C)•o:=(by dsimp only[h7];module);rw[this];exact h8.interior hj hi (by norm_num) (by norm_num) (by norm_num))
  have kb:t+h3=t'+h7:=by
   have h1:t+(2:C)⁻¹•(h5-o)=t'+(2:C)⁻¹•(h6-m):=kd.trans ka.symm;dsimp only[h3,h7];have h2:=C3 (λv=>v+(2:C)⁻¹•(o+m)) h1
   calc t+(2:C)⁻¹•(h5+m)=t+(2:C)⁻¹•(h5-o)+(2:C)⁻¹•(o+m):=by module
    _=t'+(2:C)⁻¹•(h6-m)+(2:C)⁻¹•(o+m):=h2
    _=t'+(2:C)⁻¹•(h6+o):=by module
  have kn:t+h3∈M ((λx=>t+x) '' f):=(by rw[B7];exact⟨h3,kl,rfl⟩);have kq:t+h3∈M ((λx=>t'+x) '' f):=(by rw[kb,B7];exact⟨h7,kg,rfl⟩);exact D7.mp (k4.2 t ht t' hp he) kn kq
 obtain⟨lr,kp,k2⟩:=H2.mp I0 0 h0;obtain⟨l9,kj⟩:=hf.isBounded.subset_closedBall 0;let e:C:=max l9 1;have lq:0< e:=D9 Vs (o4 _ _)
 have kc:f⊆A1 0 e:=
  kj.trans (X6 (i8 _ _))
 have lj:g⊆A1 0 e:=by
  rintro _ ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩;rw[B1,B5];have lu:‖a‖≤ e:=by simpa[B1,B5]using kc ha
  have lx:‖b‖≤ e:=by simpa[B1,B5]using kc hb
  calc ‖(2:C)⁻¹•(a + -b)‖=(2:C)⁻¹ * ‖a + -b‖:=by
        rw[C5,W (by positivity)]
   _≤(2:C)⁻¹ * (‖a‖+‖-b‖):=E4 (T0 _ _) (by positivity)
   _=(2:C)⁻¹ * (‖a‖+‖b‖):=by rw[i3]
   _≤ e:=by linarith
 have hl:0<(O f).toReal:=C1 hf ku
 have ki:0<(O (A1 (0:G d) 1)).toReal:=
  C1 (H8 0 1)
   ⟨0,T5.mpr (Zn 0 Vs)⟩
 have k1:(O g).toReal≤(O f).toReal:=by
  have kh:∀j:C,2*e< j->((j-e)/(j+e))^d*(O g).toReal≤(O f).toReal:=by
   intro j hR;have lc:0< j-e:=by linarith
   have kz:0< j+e:=by linarith
   have l0:(l∩A1 0 j).Finite:=
    T7 (by positivity) Y9
     (λt ht t' hp he=>d8 kp k2 k4.2 ht hp he)
   let TR:A6 (G d):=l0.toFinset;have h4:∀t:G d,t∈TR↔t∈l/\‖t‖≤ j:=(λt=>by simp[TR,B1,B5])
   have l2:A1 (0:G d) (j-e)⊆⋃t∈(TR:A5 (G d)),(λx=>t+x) '' f:=by
    intro x hx;have hx':x∈⋃t∈l,(λy=>t+y) '' f:=by rw[k4.1];trivial
    obtain⟨t,ld,p,kv,rfl⟩:=by simpa only[I1,C7]using hx'
    have lv:‖t+p‖≤ j-e:=(by simpa[B1,B5]using hx);have lw:‖p‖≤ e:=by simpa[B1,B5]using kc kv
    have kx:‖t‖≤ j:=by
     have:‖t‖≤‖t+p‖+‖p‖:=by
      calc ‖t‖=‖(t+p)-p‖:=by rw[b3]
       _≤‖t+p‖+‖p‖:=c4 _ _
     linarith
    exact E6 ((h4 t).mpr ⟨ld,kx⟩) ⟨p,kv,rfl⟩
   have k3:O (A1 (0:G d) (j-e))≤(TR.card:x1)*O f:=by
    calc O (A1 (0:G d) (j-e))
          ≤ O (⋃t∈(TR:A5 (G d)),(λx=>t+x) '' f):=G0 l2
     _≤ ∑t∈TR,O ((λx=>t+x) '' f):=N3 TR _
     _=∑_t∈TR,O f:=E3 rfl λt _=>by
      have k0:(λx=>t+x) '' f=(λx=>(-t)+x) ⁻¹' f:=(by ext y;simp only[C7,J6];exact⟨λ⟨x,hx,kf⟩=>by rw[<-kf];simpa using hx,λhy=>⟨-t+y,hy,by abel⟩⟩);rw[k0,K5]
     _=(TR.card:x1)*O f:=by simp
   have kr:(⋃t∈(TR:A5 (G d)),M ((λx=>t+x) '' g))⊆A1 (0:G d) (j+e):=by
    intro x hx;obtain⟨t,l6,ll⟩:=by simpa only[I1]using hx
    obtain⟨q,li,rfl⟩:=A8 ll;have kx:‖t‖≤ j:=((h4 t).mp l6).2;have ly:‖q‖≤ e:=by simpa[B1,B5]using lj li
    rw[B1,B5];exact(T0 t q).trans (by linarith)
   have ho:(TR.card:x1)*O g≤ O (A1 (0:G d) (j+e)):=by
    have k5:Ke (TR:A5 (G d))
     (λt=>M ((λx=>t+x) '' g)):=by
     intro t ht t' hp he;exact k8 t ((h4 t).mp ht).1 t' ((h4 t').mp hp).1 he
    have k7:O (⋃t∈(TR:A5 (G d)),M ((λx=>t+x) '' g))=∑t∈TR,O (M ((λx=>t+x) '' g)):=
     zw k5 (λ_ _=>isOpen_interior.measurableSet)
    have ko:∀t:G d,O (M ((λx=>t+x) '' g))=O g:=(by intro t;rw[B7];have k0:(λx=>t+x) '' M g=(λx=>(-t)+x) ⁻¹' M g:=(by ext y;simp only[C7,J6];exact⟨λ⟨x,hx,kf⟩=>by rw[<-kf];simpa using hx,λhy=>⟨-t+y,hy,by abel⟩⟩);rw[k0,K5,(K6 lf lk).1])
    calc (TR.card:x1)*O g
          = ∑t∈TR,O (M ((λx=>t+x) '' g)):=by simp_rw[ko];simp
     _=O (⋃t∈(TR:A5 (G d)),M ((λx=>t+x) '' g)):=k7.symm
     _≤ O (A1 (0:G d) (j+e)):=G0 kr
   have hn:=H6 (x9 (xg _) hf.measure_lt_top.ne) k3;have hg:=H6 (H8 (0:G d) (j+e)).measure_lt_top.ne ho;rw[O7 lc,K4,J1 (by positivity),K4,d0]at hn;rw[O7 kz,K4,d0,K4,J1 (by positivity)]at hg;have ky:0<(TR.card:C):=(by have:0<(j-e)^d*(O (A1 (0:G d) 1)).toReal:=(by positivity);nlinarith);have ln:(j-e)^d*(O (A1 (0:G d) 1)).toReal*(O g).toReal≤(j+e)^d*(O (A1 (0:G d) 1)).toReal*(O f).toReal:=(by have ha:=E9 hn (G7 (a:=O g));have hb:=E4 hg hl.le;nlinarith);have lo:(j-e)^d*(O g).toReal≤(j+e)^d*(O f).toReal:=(by nlinarith);rw[div_pow,P3,div_le_iff₀ (by positivity)];linarith
  have kk:J3 (λn:D5=>
   ((((n:C)+3*e)-e)/(((n:C)+3*e)+e))^d*(O g).toReal)
   M8 (𝓝 ((O g).toReal)):=by
   have l5:J3 (λn:D5=>(((n:C)+3*e)-e)/(((n:C)+3*e)+e))
    M8 (𝓝 1):=by
    have lg:(λn:D5=>(((n:C)+3*e)-e)/(((n:C)+3*e)+e))=λn:D5=>1-(2*e)/((n:C)+4*e):=by
     funext n;have he:(n:C)+4*e≠0:=by linarith[L0 (α:=C) n]
     have hne':(n:C)+3*e+e≠0:=(by linarith[L0 (α:=C) n]);field_simp[he,hne'];ring
    rw[lg]
    have ks:J3 (λn:D5=>(2*e)/((n:C)+4*e)) M8 (𝓝 0):=by
     have h1:J3 (λn:D5=>(n:C)+4*e) M8 M8:=
      T6 M8 (4*e) U7
     simpa using tendsto_const_nhds.div_atTop h1
    simpa using tendsto_const_nhds.sub ks
   simpa using (l5.pow d).mul_const (O g).toReal
  exact le_of_tendsto kk (M4 λn=>
   kh ((n:C)+3*e) (by linarith[L0 (α:=C) n]))
 exact V4 hd hf h8 ku k1
private lemma tiling_centered_symmetric {d:D5}(hd:1≤ d){e:A6 (G d)}{f:A5 (G d)}(hl:(M (H C (e:A5 (G d)))).Nonempty)(h9:I7 (H C (e:A5 (G d))) f):∃(c:G d) (g:A6 (G d)) (T':A5 (G d)),(∀v∈g,-v∈g)/\H C (g:A5 (G d))=(λx=>x-c) '' H C (e:A5 (G d))/\(0:G d)∈M (H C (g:A5 (G d)))/\(∀x:G d,x∈H C (g:A5 (G d))↔-x∈H C (g:A5 (G d)))/\I7 (H C (g:A5 (G d))) T':=by
 classical
 obtain⟨l,h6⟩:=hl;let j:A5 (G d):=(λx=>x-l) '' H C (e:A5 (G d))
 have he:C4 j:=
  (e.finite_toSet.isCompact_convexHull (𝕜:=C)).image (continuous_id.sub A9)
 have h8:K8 C j:=(by have h1:=(Q7 C (e:A5 (G d))).translate (-l);have h4:(λx=>-l+x) '' H C (e:A5 (G d))=j:=(by ext x;simp[j,M7,jz]);rwa[h4]at h1);have hb:(0:G d)∈M j:=(by have h4:j=(λx=>-l+x) '' H C (e:A5 (G d)):=(by ext x;simp[j,M7,jz]);rw[h4,B7];exact⟨l,h6,by abel⟩);have h7:I7 j f:=isTiling_translate l h9;obtain⟨h0,hh⟩:=jb hd he h8 hb h7;let c:G d:=l+h0;let h5:A6 (G d):=e.image (λv=>v-c);let g:A6 (G d):=h5∪h5.image (λv=>-v);have hsym_F':∀v∈g,-v∈g:=by intro v hv;rcases i5.mp hv with hg|hf;{exact V8 _ (B0.mpr ⟨v,hg,rfl⟩)};{obtain⟨w,hw,rfl⟩:=B0.mp hf;rw[I5];exact O6 _ hw}
 have n:H C (h5:A5 (G d))=(λx=>x-c) '' H C (e:A5 (G d)):=
  (zl e c).symm
 have h3:∀x:G d,x∈H C (h5:A5 (G d))↔-x∈H C (h5:A5 (G d)):=by
  intro x;rw[n]
  have h2:∀y:G d,y∈(λz=>z-c) '' H C (e:A5 (G d))↔y+h0∈j:=λy=>by
   simp only[j,C7,c];constructor;{rintro⟨z,hz,rfl⟩;exact⟨z,hz,by abel⟩}
   . rintro⟨z,hz,hn⟩
     exact⟨z,hz,by
      have:y=z-l - h0:=w4 hn.symm;rw[this];abel⟩
  rw[h2 x,h2 (-x),hh (x+h0)];have h4:(2:C)•h0-(x+h0) = -x+h0:=by module
  rw[h4]
 have m:H C (g:A5 (G d))=(λx=>x-c) '' H C (e:A5 (G d)):=(by rw[<-n];apply Set.Subset.antisymm;{refine convexHull_min ?_ (Q7 C _);intro v hv;rcases i5.mp (T9.mp hv) with hg|hf;{exact b9 C _ (T9.mpr hg)};{obtain⟨w,hw,rfl⟩:=B0.mp hf;exact(h3 w).mp (b9 C _ (T9.mpr hw))}};{exact convexHull_mono (by intro v hv;exact T9.mpr (O6 _ hv))});have o:∀x:G d,x∈H C (g:A5 (G d))↔-x∈H C (g:A5 (G d)):=(by rw[m,<-n];exact h3);have h0_F':(0:G d)∈M (H C (g:A5 (G d))):=(by have hk:(M (H C (g:A5 (G d)))).Nonempty:=(by have h4:H C (g:A5 (G d))=(λx=>(-c)+x) '' H C (e:A5 (G d)):=(by rw[m];ext x;simp[M7,jz]);rw[h4,B7];exact⟨-c+l,⟨l,h6,rfl⟩⟩);obtain⟨x,hx⟩:=hk;have hc : -x∈M (H C (g:A5 (G d))):=(by have h1:=(S4 (G d)).preimage_interior (H C (g:A5 (G d)));have hj:(S4 (G d)) ⁻¹' H C (g:A5 (G d))=H C (g:A5 (G d)):=(by ext y;simp[o y]);rw[hj]at h1;have:x∈(S4 (G d)) ⁻¹' M (H C (g:A5 (G d))):=(by rwa[h1]);exact this);have hi:(0:G d)=(1/2:C)•x+(1/2:C)•(-x):=(by module);rw[hi];exact(Q7 C _).interior hx hc (by norm_num) (by norm_num) (by norm_num));have hTil':I7 (H C (g:A5 (G d))) f:=(by rw[m];exact isTiling_translate c h9);exact⟨c,g,f,hsym_F',m,h0_F',o,hTil'⟩
private lemma W6 {m:D5}{e:A5 (G (m+1))}(hAv:K8 C e){pu pv:G (m+1)}(hf:pu∈e)(hh:pv∈e){t:C}(ho:pu 0< t)(hp:t< pv 0){u:G m}(hu:u∈M (D4 e t)):(A m).symm (t,u)∈M e:=by
 obtain⟨g,hl,w⟩:=F5.mp (T5.mp hu);let l:G m:=(A m pu).2;let j:G m:=(A m pv).2;let f:=min (pv 0-t) (t-pu 0);have hj:0< f:=O9 (by linarith) (by linarith);let d:=‖j‖+‖l‖+‖u‖+1;have hM:0< d:=by positivity
 let η:=min (f/2) (f*g/(4*d));have hi:0< η:=O9 (by positivity) (by positivity);rw[T5,F5];refine⟨min η (g/4),O9 hi (by positivity),λx hx=>?_⟩;rw[A4,B9]at hx;have h4 : |x 0-t| < η:=(by have h1 : |x 0-t|≤‖x-(A m).symm (t,u)‖:=(by have hd:=PiLp.norm_apply_le (x-(A m).symm (t,u)) 0;simpa[Z,L1]using hd);exact M6 h1 (D9 hx (E2 _ _)))
 have hk:‖(A m x).2-u‖< g/4:=by
  have h1:‖(A m x).2-u‖≤‖x-(A m).symm (t,u)‖:=by
   rw[C0,C0];apply zp
   conv_rhs=>rw[J8]
   have hc:∑i:Fin m,‖(x-(A m).symm (t,u)) i.succ‖^2=∑i:Fin m,‖((A m x).2-u) i‖^2:=
    E3 rfl λi _=>by simp[zm,G6]
   rw[hc];linarith[P6 ‖(x-(A m).symm (t,u)) 0‖]
  exact M6 h1 (D9 hx (D6 _ _))
 rcases y7 t (x 0) with hn|hd
 . let c:C:=(x 0-t)/(pv 0-t);have n:0≤ c:=O0 (by linarith) (by linarith);have h8:c<1/2:=(by dsimp only[c];rw[J2 (by linarith)];have h1:x 0-t< f/2:=D9 (jt.mp h4).2 (E2 _ _);have h2:f≤ pv 0-t:=E2 _ _;linarith);let v':G m:=(1-c)⁻¹•((A m x).2-c•j)
   have h7:v'∈D4 e t:=by
    apply w;rw[A4,B9];have o:0<1-c:=by linarith
    have h5:v'-u=(1-c)⁻¹•(((A m x).2-u)+c•(u-j)):=by
     dsimp only[v'];have:(1-c)⁻¹•((1-c)•u)=u:=by rw[F8,E8 o.ne',H4]
     conv_lhs=>rw[<-this]
     rw[<-y6];congr 1;module
    rw[h5,C5,W (inv_nonneg.mpr o.le),W4 o]
    have he:‖((A m x).2-u)+c•(u-j)‖≤‖(A m x).2-u‖+c*‖u-j‖:=by
     calc _≤‖(A m x).2-u‖+‖c•(u-j)‖:=T0 _ _
      _=_:=by rw[C5,W n]
    have hg:c*‖u-j‖< g/4:=by
     have hb:‖u-j‖≤ d:=by dsimp only[d];linarith[c4 u j,B8 l]
     have h0:c< g/(4*d):=by
      dsimp only[c]
      have h1:x 0-t< f*g/(4*d):=
       D9 (jt.mp h4).2 (D6 _ _)
      have h2:f≤ pv 0-t:=E2 _ _;rw[n5 (by linarith) (by positivity)];have h3:=(xa (by positivity:(0:C)<4*d)).mp h1;nlinarith
     calc c*‖u-j‖≤ c*d:=E4 hb n
      _<(g/(4*d))*d:=zh h0 hM
      _=g/4:=by field_simp[hM.ne']
    nlinarith
   have h6:x=(1-c)•(A m).symm (t,v')+c•pv:=by
    apply(A m).injective;rw[B4,X,X,D];apply E0
    . simp only[H3,Q8,A3,P,c];have h9:pv 0-t≠0:=by linarith
      field_simp[h9];ring
    {simp only[N6,i1,j,v',F8,H0 (by linarith:1-c≠0),H4];abel}
   rw[h6];exact hAv h7 hh (by linarith) n (by ring)
 . let c:C:=(t-x 0)/(t-pu 0);have n:0≤ c:=O0 (by linarith) (by linarith);have h8:c<1/2:=(by dsimp only[c];rw[J2 (by linarith)];have h1:t-x 0< f/2:=(by have:=(jt.mp h4).1;have:=E2 (f/2) (f*g/(4*d));linarith);have h2:f≤ t-pu 0:=D6 _ _;linarith);let v':G m:=(1-c)⁻¹•((A m x).2-c•l)
   have h7:v'∈D4 e t:=by
    apply w;rw[A4,B9];have o:0<1-c:=by linarith
    have h5:v'-u=(1-c)⁻¹•(((A m x).2-u)+c•(u-l)):=by
     dsimp only[v'];have:(1-c)⁻¹•((1-c)•u)=u:=by rw[F8,E8 o.ne',H4]
     conv_lhs=>rw[<-this]
     rw[<-y6];congr 1;module
    rw[h5,C5,W (inv_nonneg.mpr o.le),W4 o]
    have he:‖((A m x).2-u)+c•(u-l)‖≤‖(A m x).2-u‖+c*‖u-l‖:=by
     calc _≤‖(A m x).2-u‖+‖c•(u-l)‖:=T0 _ _
      _=_:=by rw[C5,W n]
    have hg:c*‖u-l‖< g/4:=by
     have hb:‖u-l‖≤ d:=(by dsimp only[d];linarith[c4 u l,B8 j]);have h0:c< g/(4*d):=(by dsimp only[c];have h1:t-x 0< f*g/(4*d):=(by have:=(jt.mp h4).1;have:=D6 (f/2) (f*g/(4*d));linarith);have h2:f≤ t-pu 0:=D6 _ _;rw[n5 (by linarith) (by positivity)];have h3:=(xa (by positivity:(0:C)<4*d)).mp h1;nlinarith)
     calc c*‖u-l‖≤ c*d:=E4 hb n
      _<(g/(4*d))*d:=zh h0 hM
      _=g/4:=by field_simp[hM.ne']
    nlinarith
   have h6:x=(1-c)•(A m).symm (t,v')+c•pu:=by
    apply(A m).injective;rw[B4,X,X,D];apply E0
    . simp only[H3,Q8,A3,P,c];have h9:t-pu 0≠0:=by linarith
      field_simp[h9];ring
    {simp only[N6,i1,l,v',F8,H0 (by linarith:1-c≠0),H4];abel}
   rw[h6];exact hAv h7 hf (by linarith) n (by ring)
private lemma vs {m:D5} {d g:A5 (G (m+1))} {h:C}
    (kp:C4 d) (ln:K8 C d) (h0:(0:G (m+1))∈M d)
    (km:∀x,x∈d↔-x∈d) (hh:0< h)
    (l4:∀x∈d,x 0∈D8 (-h) h)
    (q3:(M (D4 d h)).Nonempty)
    (kh:I7 d g) (h3:C) :
    let e:=D4 d h
    let hi:={t∈g|t 0=h3-h}
    let hg:={s∈g|s 0=h3+h}
    (∀t∈hi,∀t'∈hi,t≠t'->
      T3 (M ((λy=>(A m t).2+y) '' e))
        (M ((λy=>(A m t').2+y) '' e))) /\
    (∀s∈hg,∀s'∈hg,s≠s'->
      T3 (M ((λy=>(A m s).2+y) '' ((λy=>-y) '' e)))
        (M ((λy=>(A m s').2+y) '' ((λy=>-y) '' e)))) /\
    (⋃t∈hi,(λy=>(A m t).2+y) '' e) =
      (⋃s∈hg,(λy=>(A m s).2+y) '' ((λy=>-y) '' e)):=by
 intro e hi hg
 have p1:D4 d (-h)=(λy=>-y) '' e:=by
  ext y;simp only[D4,e,D1,C7];constructor
  . intro hy;refine⟨-y,?_,I5 y⟩;show (A m).symm (h,-y)∈d
    have ku:(A m).symm (h,-y) = -(A m).symm (-h,y):=by
     rw[<-G4];congr 1;apply E0 <;> simp
    rw[ku];exact(km _).mp hy
  {rintro⟨z,hz,rfl⟩;have ku:(A m).symm (-h,-z) = -(A m).symm (h,z):=(by rw[<-G4];congr 1);rw[ku];exact(km _).mp hz}
 have h8:∀y∈M e,∃kb>0,∀δ : C,0< δ->δ < kb->(A m).symm (h - δ,y)∈M d:=by
  intro y hy;obtain⟨r,hr,qg⟩:=F5.mp (T5.mp hy);refine⟨min (h/2) (h*r/(2*(‖y‖+1))),O9 (by positivity) (by positivity),λδ hc kv=>?_⟩;have qp : δ < h:=D9 (D9 kv (E2 _ _)) (by linarith);let t:C:=δ / h;have lh:0< t:=M3 hc hh;have pe:t<1:=(n4 hh).mpr qp;let w:G m:=(1-t)⁻¹•y
  have rd:w∈e:=by
   apply qg;rw[A4,B9]
   have ks:w-y=(t/(1-t))•y:=by
    dsimp only[w];have ri:1-t≠0:=by linarith
    have pl:(1-t)⁻¹ - 1=t/(1-t):=by field_simp[ri];ring
    calc (1-t)⁻¹•y-y=((1-t)⁻¹ - 1)•y:=by module
     _=(t/(1-t))•y:=by rw[pl]
   rw[ks,C5,W (O0 lh.le (by linarith))];have r8:(1:C)/2≤1-t:=(by have h1 : δ≤ h/2:=(le_of_lt kv).trans (E2 _ _);have h2:t≤1/2:=(by dsimp only[t];exact(div_le_iff₀ hh).mpr (by linarith));linarith);have qw:t*(‖y‖+1)< r/2:=(by have h1 : δ < h*r/(2*(‖y‖+1)):=D9 kv (D6 _ _);dsimp only[t];rw[P3,J2 hh];have lr:0<2*(‖y‖+1):=(by positivity);have h2:=(xa lr).mp h1;nlinarith);rw[P3,J2 (by linarith)];nlinarith[B8 y]
  have qc:(A m).symm (h - δ,y)=(1-t)•(A m).symm (h,w)+t•(0:G (m+1)):=(by rw[Z2,I4,<-X];congr 1;apply E0;{simp only[Q8,P,t];field_simp[hh.ne']};{simp only[i1,w,F8,H0 (by linarith:1-t≠0),H4]});rw[qc];exact J7 ln rd h0 lh pe.le
 have he:∀y∈M ((λz=>-z) '' e),∃kb>0,∀δ : C,0< δ->δ < kb->(A m).symm (-h + δ,y)∈M d:=by
  intro y hy;have ra : -y∈M e:=(by have qo:(λz=>-z) '' e=(S4 (G m)) ⁻¹' e:=(by ext z;simp only[C7,J6];change (∃a∈e,-a=z)↔-z∈e;exact⟨λ⟨a,ha,h⟩=>by rw[<-h,I5];exact ha,λhz=>⟨-z,hz,I5 z⟩⟩);rw[qo]at hy;have h1:=(S4 (G m)).preimage_interior e;rw[<-h1]at hy;exact hy);obtain⟨kb,pc,kd⟩:=h8 (-y) ra;refine⟨kb,pc,λδ hc kv=>?_⟩;have h1:=kd δ hc kv;have ku:(A m).symm (-h + δ,y) = -((A m).symm (h - δ,-y)):=(by rw[<-G4];congr 1;apply E0;{simp;ring};{simp});rw[ku];have qf:(S4 (G (m+1))) ⁻¹' d=d:=by ext x;simp[km x]
  have h2:=(S4 (G (m+1))).preimage_interior d;rw[qf]at h2;have k9:(A m).symm (h - δ,-y)∈(S4 (G (m+1))) ⁻¹' M d:=(by rwa[h2]);exact k9
 have l1:∀t∈hi,∀t'∈hi,t≠t'->
  T3 (M ((λy=>(A m t).2+y) '' e))
   (M ((λy=>(A m t').2+y) '' e)):=by
  intro t ht t' qj hl;rw[D7];intro z qk pg;rw[B7]at qk pg;obtain⟨h4,k8,l9⟩:=qk;obtain⟨kw,lf,lg⟩:=pg;obtain⟨h9,kx,la⟩:=h8 h4 k8;obtain⟨k2,pr,l8⟩:=h8 kw lf;let δ:=min h9 k2/2;have hc:0< δ:=by positivity
  have lb:(A m).symm (h3 - δ,z)∈M ((λx=>t+x) '' d):=(by rw[B7];refine⟨(A m).symm (h - δ,h4),la δ hc (by dsimp only[δ];linarith[E2 h9 k2]),?_⟩;apply(A m).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,ht.2];ring};{simp only[N6,l9]});have ld:(A m).symm (h3 - δ,z)∈M ((λx=>t'+x) '' d):=(by rw[B7];refine⟨(A m).symm (h - δ,kw),l8 δ hc (by dsimp only[δ];linarith[D6 h9 k2]),?_⟩;apply(A m).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,qj.2];ring};{simp only[N6,lg]});exact D7.mp (kh.2 t ht.1 t' qj.1 hl) lb ld
 have l2:∀s∈hg,∀s'∈hg,s≠s'->
  T3 (M ((λy=>(A m s).2+y) '' ((λy=>-y) '' e)))
   (M ((λy=>(A m s').2+y) '' ((λy=>-y) '' e))):=by
  intro s hs s' hs' hl;rw[D7];intro z p3 pq;rw[B7]at p3 pq;obtain⟨h4,k8,l9⟩:=p3;obtain⟨kw,lf,lg⟩:=pq;obtain⟨h9,kx,la⟩:=he h4 k8;obtain⟨k2,pr,l8⟩:=he kw lf;let δ:=min h9 k2/2;have hc:0< δ:=by positivity
  have lb:(A m).symm (h3 + δ,z)∈M ((λx=>s+x) '' d):=(by rw[B7];refine⟨(A m).symm (-h + δ,h4),la δ hc (by dsimp only[δ];linarith[E2 h9 k2]),?_⟩;apply(A m).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,hs.2];ring};{simp only[N6,l9]});have ld:(A m).symm (h3 + δ,z)∈M ((λx=>s'+x) '' d):=(by rw[B7];refine⟨(A m).symm (-h + δ,kw),l8 δ hc (by dsimp only[δ];linarith[D6 h9 k2]),?_⟩;apply(A m).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,hs'.2];ring};{simp only[N6,lg]});exact D7.mp (kh.2 s hs.1 s' hs'.1 hl) lb ld
 obtain⟨rm,qe,lz⟩:=H2.mp I0 0 h0
 have l7:∀(j:A5 (G (m+1))),V9 j->{t∈g|((λx=>t+x) '' d∩j).Nonempty}.Finite:=λj hK=>
  ju qe lz kp.isBounded hK kh.2
 have ko:∀f:A5 (G m),C4 f->K8 C f->(M f).Nonempty->f⊆Zp (M f):=by
  intro f hAc hAv ⟨ho,qa⟩ x hx;rw[Metric.mem_closure_iff];intro ε rr;let t:C:=min (1/2) (ε / (2*(‖ho-x‖+1)));have lh:0< t:=O9 (by norm_num) (by positivity);have pe:t≤1:=(E2 _ _).trans (by norm_num);refine⟨(1-t)•x+t•ho,J7 hAv hx qa lh pe,?_⟩;rw[B9];have ks:x-((1-t)•x+t•ho) = -(t•(ho-x)):=by module
  rw[ks,i3,C5,W lh.le];have rf:t≤ ε / (2*(‖ho-x‖+1)):=D6 _ _;have lr:0<2*(‖ho-x‖+1):=by positivity
  have h1:=E9 rf (B8 (ho-x));have h2 : ε / (2*(‖ho-x‖+1))*‖ho-x‖< ε:=(by rw[P3,J2 lr];nlinarith[B8 (ho-x)]);linarith
 have lj:∀(l:A5 (G (m+1))) (f:A5 (G m)),l⊆g->C4 f->(∀s∈l,∀a∈f,(A m).symm (h3,(A m s).2+a)∈(λx=>s+x) '' d)->O5 (⋃s∈l,(λy=>(A m s).2+y) '' f):=by
  intro l f r2 hAc qb;rw[<-isOpen_compl_iff,H2];intro z hz
  let j:A5 (G (m+1)):=
   A1 ((A m).symm (h3,z)) 1
  have hd:{s∈l|((λy=>(A m s).2+y) '' f∩A1 z 1).Nonempty}.Finite:=by
   refine(l7 j Y9).subset ?_;rintro s ⟨l5,w,⟨a,ha,rfl⟩,kc⟩;refine⟨r2 l5,(A m).symm (h3,(A m s).2+a),qb s l5 a ha,?_⟩;rw[B1,B9,<-E7];rw[B1,B9]at kc
   have q8:‖(A m).symm ((h3,(A m s).2+a)-(h3,z))‖=‖(A m s).2+a-z‖:=by
    rw[C0,C0];congr 1;rw[J8];have h0':((A m).symm (h3-h3,(A m s).2+a-z)) 0=0:=by rw[Z,T4]
    have k1:∑i:Fin m,‖((A m).symm (h3-h3,(A m s).2+a-z)) i.succ‖^2=∑i:Fin m,‖((A m s).2+a-z) i‖^2:=
     E3 rfl λi _=>by rw[G6]
    change ‖((A m).symm (h3-h3,(A m s).2+a-z)) 0‖^2+∑i:Fin m,‖((A m).symm (h3-h3,(A m s).2+a-z)) i.succ‖^2=_;rw[h0',x3,Qa js,U8,k1]
   rw[q8];exact kc
  let p0:A5 (G m):=⋃s∈hd.toFinset,(λy=>(A m s).2+y) '' f
  have pb:O5 p0:=
   U9 λs _=>(hAc.image (continuous_const.add D3)).isClosed
  have py:z∉p0:=by
   intro k9;obtain⟨s,hs,p3⟩:=by simpa only[p0,I1]using k9
   have l5:s∈l:=(hd.mem_toFinset.mp hs).1;exact hz (E6 l5 p3)
  obtain⟨ε,ky,kg⟩:=H2.mp pb.isOpen_compl z py;refine⟨min ε 1,O9 ky Vs,λw hw=>?_⟩;intro k9;obtain⟨s,l5,a,ha,rfl⟩:=by simpa only[I1,C7]using k9
  have rc:(A m s).2+a∈A1 z 1:=by rw[B1];exact(D9 (A4.mp hw) (D6 _ _)).le
  have kq:s∈hd.toFinset:=
   hd.mem_toFinset.mpr ⟨l5,_,⟨a,ha,rfl⟩,rc⟩
  have r0:(A m s).2+a∈A7 z ε:=
   Q2 (E2 _ _) hw
  exact kg r0 (E6 kq ⟨a,ha,rfl⟩)
 have kr:∀(h7:Bool),
  let lu:=if h7 then hi else hg;let k4:=if h7 then hg else hi;let hj:=if h7 then e else (λy=>-y) '' e;let k3:=if h7 then (λy=>-y) '' e else e
  (⋃t∈lu,(λy=>(A m t).2+y) '' hj)⊆(⋃s∈k4,(λy=>(A m s).2+y) '' k3):=by
  intro h7 lu k4 hj k3;have ql:lu⊆g:=by cases h7 <;> exact λt ht=>ht.1
  have lp:k4⊆g:=by cases h7 <;> exact λs hs=>hs.1
  have po:C4 hj:=by
   cases h7
   {exact(F1 kp h).image U6};{exact F1 kp h}
  have q2:C4 k3:=by
   cases h7
   {exact F1 kp h};{exact(F1 kp h).image U6}
  have q1:K8 C hj:=by
   cases h7
   {rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv r7;exact⟨u•a+v•b,R3 ln h ha hb hu hv r7,by module⟩};{exact R3 ln h}
  have pm:(M hj).Nonempty:=by
   cases h7
   . obtain⟨y,hy⟩:=q3
     have q9:T1 ((λz=>-z) '' M e):=
      (S4 (G m)).isOpenMap _ I0
     exact⟨-y,K1 (V7 A8) q9 ⟨y,hy,rfl⟩⟩
   {exact q3}
  have k5:O5 (⋃s∈k4,(λy=>(A m s).2+y) '' k3):=by
   refine lj k4 k3 lp q2 λs hs a ha=>?_
   cases h7
   .
    refine⟨(A m).symm (h,a),ha,?_⟩;apply(A m).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,hs.2];ring};{rfl}
   .
    have ha':a∈D4 d (-h):=(by rwa[p1]);refine⟨(A m).symm (-h,a),ha',?_⟩;apply(A m).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,hs.2];ring};{rfl}
  intro z hz;obtain⟨t,hq,y,pf,rfl⟩:=by simpa only[I1,C7]using hz
  suffices h_int:(λw=>(A m t).2+w) '' M hj⊆⋃s∈k4,(λw=>(A m s).2+w) '' k3 by
   have pa:(A m t).2+y∈Zp ((λw=>(A m t).2+w) '' M hj):=(by have h1:y∈Zp (M hj):=ko hj po q1 pm pf;exact image_closure_subset_closure_image (continuous_const.add D3) ⟨y,h1,rfl⟩);exact k5.closure_subset (closure_mono h_int pa)
  rintro _ ⟨ph,q4,rfl⟩;let h5:G m:=(A m t).2+ph
  obtain⟨ε,ky,kg⟩:=F5.mp
   (T5.mp (by rw[B7];exact⟨ph,q4,rfl⟩:h5∈M ((λw=>(A m t).2+w) '' hj)))
  let j:A5 (G (m+1)):=
   A1 ((A m).symm (h3,h5)) (ε + 1)
  have hd:=l7 j Y9
  let kn:A6 (G (m+1)):=
   hd.toFinset.filter (λr=>h3-h< r 0/\r 0< h3+h)
  have l3:∀r∈kn,
   T3 (A7 h5 ε)
    (M ((λw=>(A m r).2+w) '' D4 d (h3-r 0))):=by
   intro r hr;have qi:r∈g:=(hd.mem_toFinset.mp (B.mp hr).1).1;have rk:h3-h< r 0/\r 0< h3+h:=(B.mp hr).2
   have lq:r≠t:=by
    intro ku;subst ku
    cases h7
    {linarith[hq.2]};{linarith[hq.2]}
   rw[D7];intro w kc qm
   have ps:(A m).symm (h3,w)∈M ((λx=>r+x) '' d):=by
    rw[B7]at qm ⊢;obtain⟨u,hu,r5⟩:=qm;refine⟨(A m).symm (h3-r 0,u),?_,?_⟩
    . obtain⟨q₀,hq₀⟩:=q3;let pv:G (m+1):=(A m).symm (h,q₀);have px:pv∈d:=A8 (s:=D4 d h) hq₀;let pu:G (m+1):=-pv;have qy:pu∈d:=(km pv).mp px;have qx:pv 0=h:=Z h q₀;have rq:pu 0 = -h:=by change -(pv 0) = -h;rw[qx]
      exact W6 ln qy px
       (by linarith) (by linarith) hu
    {apply(A m).injective;rw[B4,D,D];apply E0;{simp only[H3,A3];ring};{simp only[N6,r5]}}
   have pp:w∈M ((λx=>(A m t).2+x) '' hj):=
    K1 kg R9 kc
   rw[B7]at pp;obtain⟨h4,k8,rfl⟩:=pp;obtain⟨ki,rj,kt⟩:=F5.mp (T5.mp ps)
   cases h7
   .
    obtain⟨h9,kx,kd⟩:=he h4 k8;let δ:=min h9 (ki/2)/2;have hc:0< δ:=by positivity
    have h1:(A m).symm (h3 + δ,(A m t).2+h4)∈M ((λx=>t+x) '' d):=(by rw[B7];refine⟨(A m).symm (-h + δ,h4),kd δ hc (by dsimp only[δ];linarith[E2 h9 (ki/2)]),?_⟩;apply(A m).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,hq.2];ring};{rfl});have h2:(A m).symm (h3 + δ,(A m t).2+h4)∈M ((λx=>r+x) '' d):=(by apply K1 kt R9;rw[A4,B9,<-E7];have q0:‖(A m).symm (h3 + δ - h3,(A m t).2+h4-((A m t).2+h4))‖ = δ:=(by rw[C0,J8];have h0':((A m).symm (h3 + δ - h3,(A m t).2+h4-((A m t).2+h4))) 0 = δ:=(by rw[Z];ring);have k1:∑i:Fin m,‖((A m).symm (h3 + δ - h3,(A m t).2+h4-((A m t).2+h4))) i.succ‖^2=0:=(by apply L3;intro i _;rw[G6,T4];simp);rw[h0',k1,I4,W hc.le,vw hc.le]);change ‖(A m).symm (h3 + δ - h3,(A m t).2+h4-((A m t).2+h4))‖< ki;rw[q0];dsimp only[δ];linarith[D6 h9 (ki/2)]);exact D7.mp (kh.2 r qi t hq.1 lq) h2 h1
   .
    obtain⟨h9,kx,kd⟩:=h8 h4 k8;let δ:=min h9 (ki/2)/2;have hc:0< δ:=by positivity
    have h1:(A m).symm (h3 - δ,(A m t).2+h4)∈M ((λx=>t+x) '' d):=(by rw[B7];refine⟨(A m).symm (h - δ,h4),kd δ hc (by dsimp only[δ];linarith[E2 h9 (ki/2)]),?_⟩;apply(A m).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,hq.2];ring};{rfl});have h2:(A m).symm (h3 - δ,(A m t).2+h4)∈M ((λx=>r+x) '' d):=(by apply K1 kt R9;rw[A4,B9,<-E7];have q0:‖(A m).symm (h3 - δ - h3,(A m t).2+h4-((A m t).2+h4))‖ = δ:=(by rw[C0,J8];have h0':((A m).symm (h3 - δ - h3,(A m t).2+h4-((A m t).2+h4))) 0 = -δ:=(by rw[Z];ring);have k1:∑i:Fin m,‖((A m).symm (h3 - δ - h3,(A m t).2+h4-((A m t).2+h4))) i.succ‖^2=0:=(by apply L3;intro i _;rw[G6,T4];simp);rw[h0',k1,I4,i3,W hc.le,vw hc.le]);change ‖(A m).symm (h3 - δ - h3,(A m t).2+h4-((A m t).2+h4))‖< ki;rw[q0];dsimp only[δ];linarith[D6 h9 (ki/2)]);exact D7.mp (kh.2 r qi t hq.1 lq) h2 h1
  let k0:A5 (G m):=
   ⋃r∈kn,A7 h5 ε∩((λw=>(A m r).2+w) '' D4 d (h3-r 0))
  have kf:O k0=0:=by
   refine measure_biUnion_null_iff (xk kn) |>.mpr λr hr=>?_
   let Sr:=(λw=>(A m r).2+w) '' D4 d (h3-r 0)
   have pz:C4 Sr:=
    (F1 kp _).image (continuous_const.add D3)
   have qs:K8 C Sr:=(R3 ln _).translate _;have p6:A7 h5 ε∩Sr⊆J4 Sr:=(by intro w ⟨kc,qv⟩;rw[J4,pz.isClosed.closure_eq];exact⟨qv,λr3=>D7.mp (l3 r hr) kc r3⟩);exact L6 p6 (K6 pz qs).2
  have lx:∀w∈A7 h5 ε,w∉k0->w∈⋃s∈k4,(λu=>(A m s).2+u) '' k3:=by
   intro w kc rh;let h6:D5->C:=λn=>if h7 then h3+1/((n:C)+2) else h3-1/((n:C)+2)
   have p8:∀n:D5,(A m).symm (h6 n,w)∈j:=by
    intro n;rw[B1,B9,<-E7]
    have r1 : |h6 n-h3|≤1/2:=by
     have hn:(2:C)≤(n:C)+2:=(by linarith[L0 (α:=C) n]);have h1:(1:C)/((n:C)+2)≤1/2:=one_div_le_one_div_of_le (by norm_num) hn;have k6:(0:C)<1/((n:C)+2):=by positivity
     cases h7 <;> simp only[h6,Bool.false_eq_true,↓reduceIte,G5,x4,Zr,Q0 k6] <;> linarith
    have rl:‖w-h5‖< ε:=by simpa[A4,B9]using kc
    have qt:‖(A m).symm (h6 n-h3,w-h5)‖ ≤
     |h6 n-h3| + ‖w-h5‖:=by
     rw[C0,J8]
     have h0':((A m).symm (h6 n-h3,w-h5)) 0=h6 n-h3:=
      Z _ _
     have k1:∑i:Fin m,‖((A m).symm (h6 n-h3,w-h5)) i.succ‖^2=‖w-h5‖^2:=by
      have h1:∑i:Fin m,‖((A m).symm (h6 n-h3,w-h5)) i.succ‖^2=∑i:Fin m,‖(w-h5) i‖^2:=
       E3 rfl λi _=>by rw[G6]
      rw[h1,C0,Y4 (R5 λ_ _=>P6 _)]
     rw[h0',k1,L1];exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith[Qv (h6 n-h3),B8 (w-h5)]⟩
    change ‖(A m).symm (h6 n-h3,w-h5)‖≤ ε + 1;linarith
   have q5:∀n:D5,∃s∈hd.toFinset,(A m).symm (h6 n,w)∈(λx=>s+x) '' d:=by
    intro n;have qr:(A m).symm (h6 n,w)∈⋃s∈g,(λx=>s+x) '' d:=(by rw[kh.1];trivial);obtain⟨s,p2,hp⟩:=by simpa only[I1]using qr
    exact⟨s,hd.mem_toFinset.mpr ⟨p2,_,hp,p8 n⟩,hp⟩
   choose k7 kq lm using q5
   have p9:∃s∈hd.toFinset,{n:D5|k7 n=s}.Infinite:=by
    by_contra pj;push Not at pj;have qh:(w3:A5 D5)=⋃s∈hd.toFinset,{n:D5|k7 n=s}:=by ext n;simp only[m6,I1,D1,true_iff];exact⟨k7 n,kq n,rfl⟩
    have lo:(w3:A5 D5).Finite:=by
     rw[qh];exact hd.toFinset.finite_toSet.biUnion λs hs=>pj s hs
    exact Kt lo
   obtain⟨s,p5,pk⟩:=p9;have p2:s∈g:=(hd.mem_toFinset.mp p5).1
   have lc:J3 (λn:D5=>(A m).symm (h6 n,w)) M8
    (𝓝 ((A m).symm (h3,w))):=by
    have h1:J3 h6 M8 (𝓝 h3):=by
     have h0:J3 (λn:D5=>(1:C)/((n:C)+2)) M8 (𝓝 0):=(by have:(λn:D5=>(1:C)/((n:C)+2))=(λk:D5=>(1:C)/((k:C)+1)) ∘ (λn:D5=>n+1):=(by funext n;dsimp only[jj];push_cast;ring_nf);rw[this];exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (vl 1))
     cases h7
     {simpa[h6]using tendsto_const_nhds.sub h0};{simpa[h6]using tendsto_const_nhds.add h0}
    exact((S5 m).symm.continuous.tendsto _).comp (h1.prodMk_nhds tendsto_const_nhds)
   have lw:(A m).symm (h3,w)∈(λx=>s+x) '' d:=by
    have rb:O5 ((λx=>s+x) '' d):=
     (kp.image (continuous_const.add D3)).isClosed
    have qd:∃ᶠ n in M8,(A m).symm (h6 n,w)∈(λx=>s+x) '' d:=by
     rw[Vb];intro o
     obtain⟨n,q6,q7⟩:∃n∈{k:D5|k7 k=s},o≤ n:=by
      by_contra pt;push Not at pt;have ks:{k:D5|k7 k=s}⊆Set.Iio o:=λk hk=>pt k hk
      exact pk ((Jj o).subset ks)
     exact⟨n,q7,by rw[<-q6];exact lm n⟩
    exact rb.mem_of_frequently_of_tendsto qd lc
   obtain⟨p,r6,lk⟩:=lw;have kj:=l4 p r6
   have kk:h3-h≤ s 0/\s 0≤ h3+h:=by
    have pw:s 0+p 0=h3:=(by have:=C3 (λx:G (m+1)=>x 0) lk;simpa[Z]using this);constructor <;> linarith[kj.1,kj.2]
   have ke:¬(h3-h< s 0/\s 0< h3+h):=by
    intro qz;apply rh;have ls:s∈kn:=B.mpr ⟨p5,qz⟩;refine E6 ls ⟨kc,?_⟩;refine⟨(A m p).2,?_,?_⟩
    . show (A m).symm (h3-s 0,(A m p).2)∈d
      have l0:(A m).symm (h3-s 0,(A m p).2)=p:=by
       apply(A m).injective;rw[D];apply E0
       . have pw:s 0+p 0=h3:=by
          have:=C3 (λx:G (m+1)=>x 0) lk;simpa[Z]using this
         simp only[A3];linarith
       {rfl}
      rwa[l0]
    {have:=C3 (λx:G (m+1)=>(A m x).2) lk;simpa[B4,D]using this}
   obtain⟨ka,lv⟩:=pk.nonempty;have p7:(A m).symm (h6 ka,w)∈(λx=>s+x) '' d:=(by have qu:k7 ka=s:=lv;rw[<-qu];exact lm ka);obtain⟨pn,qq,qn⟩:=p7;have li:=l4 pn qq;have l6:s 0+pn 0=h6 ka:=by have:=C3 (λx:G (m+1)=>x 0) qn;simpa[Z]using this
   have hf:if h7 then h3< h6 ka else h6 ka< h3:=by
    have k6:(0:C)<1/((ka:C)+2):=by positivity
    cases h7 <;> simp[h6] <;> linarith
   have kz:s∈k4:=by
    cases h7
    . simp only[Bool.false_eq_true,↓reduceIte]at hf;refine⟨p2,?_⟩;have rg:s 0< h3+h:=by linarith[li.1,l6,hf]
      by_contra hl;exact ke ⟨G1 kk.1 (Ne.symm hl),rg⟩
    . simp only[↓reduceIte]at hf;refine⟨p2,?_⟩;have r4:h3-h< s 0:=by linarith[li.2,l6,hf]
      by_contra hl;exact ke ⟨r4,G1 kk.2 hl⟩
   refine E6 kz ⟨(A m p).2,?_,?_⟩
   . have pw:s 0+p 0=h3:=by
      have:=C3 (λx:G (m+1)=>x 0) lk;simpa[Z]using this
     cases h7
     . have pd:p 0=h:=by linarith[kz.2]
       show (A m).symm (h,(A m p).2)∈d;have l0:(A m).symm (h,(A m p).2)=p:=(by apply(A m).injective;rw[D];apply E0;{simp[A3,pd]};{rfl});rwa[l0]
     . have pd:p 0 = -h:=by linarith[kz.2]
       dsimp only[k3];rw[d5 rfl,<-p1];show (A m).symm (-h,(A m p).2)∈d;have l0:(A m).symm (-h,(A m p).2)=p:=(by apply(A m).injective;rw[D];apply E0;{simp[A3,pd]};{rfl});rwa[l0]
   {have:=C3 (λx:G (m+1)=>(A m x).2) lk;simpa[B4,D]using this}
  let p4:D5->G m:=λn=>
   let ρ:=min ε (1/((n:C)+1))
   have hl:(A7 h5 ρ \ k0).Nonempty:=by
    by_contra kl;rw[O3,Za]at kl
    have k6:0< O (A7 h5 ρ):=
     z1 O h5 (O9 ky (by positivity))
    exact k6.ne' (L6 kl kf)
   hl.choose
  have ll:J3 p4 M8 (𝓝 h5):=by
   rw[Vo];intro δ r9;obtain⟨o,hN⟩:=exists_nat_one_div_lt r9;refine⟨o,λn hn=>?_⟩;set ρ:=min ε (1/((n:C)+1))
   have hl:(A7 h5 ρ \ k0).Nonempty:=by
    by_contra kl;rw[O3,Za]at kl
    have k6:0< O (A7 h5 ρ):=
     z1 O h5 (O9 ky (by positivity))
    exact k6.ne' (L6 kl kf)
   have k9:p4 n∈A7 h5 ρ:=hl.choose_spec.1;have ro:dist (p4 n) h5< ρ:=A4.mp k9;have rp : ρ≤1/((n:C)+1):=D6 _ _
   have rn:(1:C)/((n:C)+1)≤1/((o:C)+1):=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
   linarith
  have ly:∀ᶠ n in M8,p4 n∈⋃s∈k4,(λu=>(A m s).2+u) '' k3:=
   M4 λn=>by
    set ρ:=min ε (1/((n:C)+1))
    have hl:(A7 h5 ρ \ k0).Nonempty:=by
     by_contra kl;rw[O3,Za]at kl
     have k6:0< O (A7 h5 ρ):=
      z1 O h5 (O9 ky (by positivity))
     exact k6.ne' (L6 kl kf)
    exact lx _ (Q2 (E2 _ _) hl.choose_spec.1) hl.choose_spec.2
  exact k5.mem_of_tendsto ll ly
 refine⟨l1,l2,Set.Subset.antisymm (kr true) (kr false)⟩
private lemma V3 {m:D5}{ι : Type*}(e:A6 ι)(K : ι->A5 (G m))(d:A5 (G m))(h4:∀i∈e,C4 (K i))(h8:∀i∈e,K8 C (K i))(h7:∀i∈e,∀j∈e,i≠j->T3 (M (K i)) (M (K j)))(hc:N8 d):O ((⋃i∈(e:A5 ι),K i)∩d)=∑i∈e,O (K i∩d):=by
 have hb:∀i∈e,O (K i∩d)=O (M (K i)∩d):=by
  intro i f
  have h2:M (K i)∩d⊆K i∩d:=
   jf d A8
  have n:(K i∩d) \ (M (K i)∩d)⊆J4 (K i):=by intro x ⟨⟨h5,h0⟩,h3⟩;rw[J4,(h4 i f).isClosed.closure_eq];exact⟨h5,λw=>h3 ⟨w,h0⟩⟩
  have l:O ((K i∩d) \ (M (K i)∩d))=0:=
   L6 n (K6 (h4 i f) (h8 i f)).2
  have h1:O (K i∩d)≤ O (M (K i)∩d):=by
   calc O (K i∩d)≤ O ((M (K i)∩d)∪((K i∩d) \ (M (K i)∩d))):=
         G0 (λx hx=>by by_cases h:x∈M (K i)∩d <;> [exact Or.inl h;exact Or.inr ⟨hx,h⟩])
    _≤ O (M (K i)∩d)+O ((K i∩d) \ (M (K i)∩d)):=measure_union_le _ _
    _=O (M (K i)∩d):=by rw[l,I4]
  exact M1 h1 (G0 h2)
 have o:O ((⋃i∈(e:A5 ι),K i)∩d)=O (⋃i∈(e:A5 ι),(M (K i)∩d)):=by
  have h2:(⋃i∈(e:A5 ι),(M (K i)∩d))⊆(⋃i∈(e:A5 ι),K i)∩d:=by
   intro x hx;obtain⟨i,f,w,h0⟩:=by simpa only[I1]using hx
   exact⟨E6 f (A8 w),h0⟩
  have n:((⋃i∈(e:A5 ι),K i)∩d) \ (⋃i∈(e:A5 ι),(M (K i)∩d))⊆⋃i∈(e:A5 ι),J4 (K i):=by
   intro x ⟨⟨hd,h0⟩,h3⟩;obtain⟨i,f,h5⟩:=by simpa only[I1]using hd
   refine E6 f ?_;rw[J4,(h4 i f).isClosed.closure_eq];exact⟨h5,λw=>h3 (E6 f ⟨w,h0⟩)⟩
  have l:O (((⋃i∈(e:A5 ι),K i)∩d) \ (⋃i∈(e:A5 ι),(M (K i)∩d)))=0:=
   L6 n
    ((measure_biUnion_null_iff (xk e)).mpr λi f=>
     (K6 (h4 i f) (h8 i f)).2)
  have h1:O ((⋃i∈(e:A5 ι),K i)∩d)≤ O (⋃i∈(e:A5 ι),(M (K i)∩d)):=by
   have h6:(⋃i∈(e:A5 ι),K i)∩d⊆(⋃i∈(e:A5 ι),(M (K i)∩d))∪(((⋃i∈(e:A5 ι),K i)∩d) \ (⋃i∈(e:A5 ι),(M (K i)∩d))):=by intro x hx;by_cases h:x∈⋃i∈(e:A5 ι),(M (K i)∩d);{exact Or.inl h};{exact Or.inr ⟨hx,h⟩}
   calc _≤ O ((⋃i∈(e:A5 ι),(M (K i)∩d)) ∪
         (((⋃i∈(e:A5 ι),K i)∩d) \ (⋃i∈(e:A5 ι),(M (K i)∩d)))):=
         G0 h6
    _≤ O (⋃i∈(e:A5 ι),(M (K i)∩d)) +
     O (((⋃i∈(e:A5 ι),K i)∩d) \ (⋃i∈(e:A5 ι),(M (K i)∩d))):=
     measure_union_le _ _
    _=O (⋃i∈(e:A5 ι),(M (K i)∩d)):=by rw[l,I4]
  exact M1 h1 (G0 h2)
 have g:(⋃i∈(e:A5 ι),(M (K i)∩d))=⋃i∈e,(M (K i)∩d):=(by ext x;simp);rw[o,g,zw (λi f j hj h9=>(h7 i f j hj h9).mono a8 a8) (λ_ _=>isOpen_interior.measurableSet.inter hc)];exact E3 rfl λi f=>(hb i f).symm
private lemma jn {m:D5}(o h2:G (m+1) ≃ₗᵢ[C] G (m+1)){u:G (m+1)}(hg:o u=C2 0 (1:C))(hj:h2 u=C2 0 (1:C))(f:A5 (G (m+1)))(t:C):A2 (o '' f) t=A2 (h2 '' f) t:=by
 let d:G (m+1) ≃ₗᵢ[C] G (m+1):=o.symm.trans h2;have hc:d (C2 0 (1:C))=C2 0 (1:C):=(by simp[d,<-hg,hj]);have h0:∀x:G (m+1),(d x) 0=x 0:=(by intro x;have h5:=d.inner_map_map (C2 0 (1:C)) x;rw[hc]at h5;simpa[Q4]using h5);have h4:∀x:G (m+1),(d.symm x) 0=x 0:=by intro x;have h:=h0 (d.symm x);rw[d.apply_symm_apply]at h;exact h.symm
 let g:G m →ₗ[C] G (m+1):=
  (A m).symm.toLinearMap.comp (xy C C (G m))
 let n:G (m+1) →ₗ[C] G m:=
  (Kl C C (G m)).comp (A m).toLinearMap
 have h9:∀y:G m,‖n (d (g y))‖=‖y‖:=by
  intro y;have h1:‖d (g y)‖=‖g y‖:=d.norm_map _;have l:(g y) 0=0:=Z 0 y;have h7:(d (g y)) 0=0:=by rw[h0,l]
  have w:∀z:G (m+1),z 0=0->‖n z‖=‖z‖:=by
   intro z hn;rw[C0,C0];congr 1
   conv_rhs=>rw[J8]
   rw[hn,x3,Qa js,U8];exact E3 rfl λi _=>rfl
  rw[w _ h7,h1,<-w _ l];change ‖((A m) ((A m).symm (0,y))).2‖=‖y‖;rw[D]
 let hf:G m ≃ₗ[C] G m:=
  { toFun:=λy=>n (d (g y))
    invFun:=λy=>n (d.symm (g y))
    map_add':=λa b=>by simp[B4]
    map_smul':=λc a=>by simp[X]
    left_inv:=λy=>by
     dsimp only;have l:(g y) 0=0:=Z 0 y;have h7:(d (g y)) 0=0:=by rw[h0,l]
     have h6:g (n (d (g y)))=d (g y):=(by apply(A m).injective;apply E0;{change ((A m) ((A m).symm (0,n (d (g y))))).1=((A m) (d (g y))).1;rw[D,A3,h7]};{change ((A m) ((A m).symm (0,n (d (g y))))).2=((A m) (d (g y))).2;rw[D];rfl});rw[h6,d.symm_apply_apply];change ((A m) ((A m).symm (0,y))).2=y;rw[D]
    right_inv:=λy=>by
     dsimp only;have l:(g y) 0=0:=Z 0 y;have he:(d.symm (g y)) 0=0:=by rw[h4,l]
     have h6:g (n (d.symm (g y)))=d.symm (g y):=(by apply(A m).injective;apply E0;{change ((A m) ((A m).symm (0,n (d.symm (g y))))).1=((A m) (d.symm (g y))).1;rw[D,A3,he]};{change ((A m) ((A m).symm (0,n (d.symm (g y))))).2=((A m) (d.symm (g y))).2;rw[D];rfl});rw[h6,d.apply_symm_apply];change ((A m) ((A m).symm (0,y))).2=y;rw[D] }
 let e:G m ≃ₗᵢ[C] G m:={ toLinearEquiv:=hf,norm_map':=h9 }
 have hl:e '' D4 (o '' f) t=D4 (h2 '' f) t:=by
  have h3:∀y:G m,d ((A m).symm (t,y))=(A m).symm (t,e y):=by
   intro y;have h8:(A m).symm (t,y)=t•C2 0 (1:C)+g y:=(by ext i;refine Vp ?_ ?_ i;{simp[g,Z]};{intro j;simp[g,G6,Jd]});rw[h8,B4,X,hc];apply(A m).injective;apply E0
   . have l:(g y) 0=0:=Z 0 y;have hp:(d (g y)) 0=0:=by rw[h0,l]
     simp[A3,hp]
   . ext i;simp only[B4,X,N6,i1,zm,D,zq,g7,P];have hd:(C2 (0:Fin (m+1)) (1:C)) i.succ=0:=(by simp[Jd]);rw[hd,L7,U8]
     rfl
  ext z;simp only[C7,D4,D1];constructor;{rintro⟨y,⟨s,hb,hk⟩,rfl⟩;refine⟨s,hb,?_⟩;have h1:=C3 d hk;simp only[d,LinearIsometryEquiv.trans_apply,o.symm_apply_apply]at h1;exact h1.trans (h3 y)}
  . rintro⟨s,hb,hi⟩;refine⟨e.symm z,⟨s,hb,?_⟩,e.apply_symm_apply z⟩;apply d.injective;have h1:d (o s)=h2 s:=by simp[d]
    rw[h1,hi,h3,e.apply_symm_apply]
 have hh:e '' D4 (o '' f) t=e.symm ⁻¹' D4 (o '' f) t:=(by ext z;simp only[C7,J6];exact⟨λ⟨y,hy,ho⟩=>by rw[<-ho,e.symm_apply_apply];exact hy,λhz=>⟨e.symm z,hz,e.apply_symm_apply z⟩⟩);dsimp only[A2];rw[<-hl,hh,e.symm.measurePreserving.measure_preimage_emb e.symm.toHomeomorph.measurableEmbedding]
private lemma F7 {m:D5}{e:A5 (G (m+1))}(hb:K8 C e){q₀ : G (m+1)}(hq₀ : q₀∈M e){t:C}{y:G m}(hy:y∈M (D4 e t)):(q₀ 0< t->∃h3>0,∀j:C,0< j->j< h3->(A m).symm (t-j,y)∈M e)/\(t< q₀ 0->∃h3>0,∀j:C,0< j->j< h3->(A m).symm (t+j,y)∈M e):=by
 obtain⟨r,hr,h7⟩:=F5.mp (T5.mp hy);let f:G m:=(A m q₀).2;constructor
 . intro he;have g:0< t-q₀ 0:=by linarith
   let d:C:=‖y-f‖+1;refine⟨min ((t-q₀ 0)/2) ((t-q₀ 0)*r/(2*d)),O9 (by positivity) (by positivity),λj h5 l=>?_⟩;let c:C:=j/(t-q₀ 0);have n:0< c:=M3 h5 g;have h8:c<1/2:=(by dsimp only[c];rw[J2 g];have:j<(t-q₀ 0)/2:=D9 l (E2 _ _);linarith);let w:G m:=(1-c)⁻¹•(y-c•f)
   have h9:w∈D4 e t:=by
    apply h7;rw[A4,B9];have o:0<1-c:=by linarith
    have h6:w-y=(c/(1-c))•(y-f):=by
     dsimp only[w];have h1:(1-c)⁻¹•((1-c)•y)=y:=by rw[F8,E8 o.ne',H4]
     calc (1-c)⁻¹•(y-c•f)-y
           = (1-c)⁻¹•(y-c•f)-(1-c)⁻¹•((1-c)•y):=by rw[h1]
      _=(1-c)⁻¹•(y-c•f-(1-c)•y):=by rw[<-y6]
      _=(1-c)⁻¹•(c•(y-f)):=by congr 1;module
      _=(c/(1-c))•(y-f):=by rw[F8,div_eq_inv_mul]
    rw[h6,C5,W (O0 n.le o.le),P3,J2 o]
    have hc:c*‖y-f‖< r/2:=by
     have h1:j<(t-q₀ 0)*r/(2*d):=D9 l (D6 _ _);have hM:0< d:=(by positivity);have h0:c< r/(2*d):=by dsimp only[c];rw[n5 g (by positivity)];have h2:=(xa (by positivity:(0:C)<2*d)).mp h1;nlinarith
     calc c*‖y-f‖≤ c*d:=E4 (by dsimp only[d];linarith) n.le
      _<(r/(2*d))*d:=zh h0 hM
      _=r/2:=by field_simp[hM.ne']
    nlinarith
   have h4:(A m).symm (t-j,y)=(1-c)•(A m).symm (t,w)+c•q₀:=(by apply(A m).injective;rw[B4,X,X,D,D];apply E0;{simp only[H3,Q8,A3,P,c];field_simp[g.ne'];ring};{simp only[N6,i1,f,w,F8,H0 (by linarith:1-c≠0),H4];abel});rw[h4];exact J7 hb h9 hq₀ n (by linarith)
 . intro hd;have g:0< q₀ 0-t:=by linarith
   let d:C:=‖y-f‖+1;refine⟨min ((q₀ 0-t)/2) ((q₀ 0-t)*r/(2*d)),O9 (by positivity) (by positivity),λj h5 l=>?_⟩;let c:C:=j/(q₀ 0-t);have n:0< c:=M3 h5 g;have h8:c<1/2:=(by dsimp only[c];rw[J2 g];have:j<(q₀ 0-t)/2:=D9 l (E2 _ _);linarith);let w:G m:=(1-c)⁻¹•(y-c•f)
   have h9:w∈D4 e t:=by
    apply h7;rw[A4,B9];have o:0<1-c:=by linarith
    have h6:w-y=(c/(1-c))•(y-f):=by
     dsimp only[w];have h1:(1-c)⁻¹•((1-c)•y)=y:=by rw[F8,E8 o.ne',H4]
     calc (1-c)⁻¹•(y-c•f)-y
           = (1-c)⁻¹•(y-c•f)-(1-c)⁻¹•((1-c)•y):=by rw[h1]
      _=(1-c)⁻¹•(y-c•f-(1-c)•y):=by rw[<-y6]
      _=(1-c)⁻¹•(c•(y-f)):=by congr 1;module
      _=(c/(1-c))•(y-f):=by rw[F8,div_eq_inv_mul]
    rw[h6,C5,W (O0 n.le o.le),P3,J2 o]
    have hc:c*‖y-f‖< r/2:=by
     have h1:j<(q₀ 0-t)*r/(2*d):=D9 l (D6 _ _);have hM:0< d:=(by positivity);have h0:c< r/(2*d):=by dsimp only[c];rw[n5 g (by positivity)];have h2:=(xa (by positivity:(0:C)<2*d)).mp h1;nlinarith
     calc c*‖y-f‖≤ c*d:=E4 (by dsimp only[d];linarith) n.le
      _<(r/(2*d))*d:=zh h0 hM
      _=r/2:=by field_simp[hM.ne']
    nlinarith
   have h4:(A m).symm (t+j,y)=(1-c)•(A m).symm (t,w)+c•q₀:=(by apply(A m).injective;rw[B4,X,X,D,D];apply E0;{simp only[H3,Q8,A3,P,c];field_simp[g.ne'];ring};{simp only[N6,i1,f,w,F8,H0 (by linarith:1-c≠0),H4];abel});rw[h4];exact J7 hb h9 hq₀ n (by linarith)
private lemma W9 {k:D5}{TR:A6 (G (k+3))}{d:A5 (G (k+2))}(hAc:C4 d){mu e:C}(hD:0< e){z:G (k+1)}{sgn:C}{h0:C}(h9:0< h0){Pcond:G (k+3)->Prop}(hi:∀δ : C,0< δ->δ < min h0 e->∃t∈TR,Pcond t/\(A (k+1)).symm (mu+sgn * δ,z)∈(λy=>(A (k+2) t).2+y) '' d):∃t∈TR,Pcond t/\(A (k+1)).symm (mu,z)∈(λy=>(A (k+2) t).2+y) '' d/\∃δ > 0,(A (k+1)).symm (mu+sgn * δ,z)∈(λy=>(A (k+2) t).2+y) '' d:=by
 let m0:=min h0 e;have hu:0< m0:=O9 h9 hD;let m:D5->C:=(λn=>m0/((n:C)+2));have w:∀n:D5,0< m n:=(λn=>by dsimp only[m];positivity)
 have hc:∀n:D5,m n< m0:=λn=>by
  dsimp only[m];have hn:(1:C)<(n:C)+2:=by linarith[L0 (α:=C) n]
  exact(J2 (by linarith)).mpr (by nlinarith)
 choose g hf hl h2 using λn=>hi (m n) (w n) (hc n)
 have h7:∃t∈TR,{n:D5|g n=t}.Infinite:=(by by_contra hb;push Not at hb;have hk:(w3:A5 D5)=⋃t∈TR,{n:D5|g n=t}:=(by ext n;simp only[m6,I1,D1,true_iff];exact⟨g n,hf n,rfl⟩);exact Kt (hk▸TR.finite_toSet.biUnion λt ht=>hb t ht));obtain⟨t,hg,hd⟩:=h7;obtain⟨l,h5⟩:=hd.nonempty;have hq:Pcond t:=by have o:g l=t:=h5;rw[<-o];exact hl l
 have h4:J3 m M8 (𝓝 0):=
  tendsto_const_nhds.div_atTop (T6 M8 2 U7)
 have h3:J3 (λn=>(A (k+1)).symm (mu+sgn*m n,z)) M8
  (𝓝 ((A (k+1)).symm (mu,z))):=by
  have h1:J3 (λn=>mu+sgn*m n) M8 (𝓝 mu):=(by simpa using tendsto_const_nhds.add (h4.const_mul sgn));exact((S5 (k+1)).symm.continuous.tendsto _).comp (h1.prodMk_nhds tendsto_const_nhds)
 have hr:O5 ((λy=>(A (k+2) t).2+y) '' d):=
  (hAc.image (continuous_const.add D3)).isClosed
 have hh:∃ᶠ n in M8,(A (k+1)).symm (mu+sgn*m n,z)∈(λy=>(A (k+2) t).2+y) '' d:=by
  rw[Vb];intro f
  obtain⟨n,ho,hp⟩:∃n∈{j:D5|g j=t},f≤ n:=by
   by_contra he;push Not at he;exact hd ((Jj f).subset λj hj=>he j hj)
  exact⟨n,hp,by have o:g n=t:=ho;rw[<-o];exact h2 n⟩
 have h8:=hr.mem_of_frequently_of_tendsto hh h3;have h6:(A (k+1)).symm (mu+sgn*m l,z)∈(λy=>(A (k+2) t).2+y) '' d:=(by have o:g l=t:=h5;rw[<-o];exact h2 l);exact⟨t,hg,hq,h8,m l,w l,h6⟩
set_option maxHeartbeats 400000 in
private lemma zb {k:D5} {g e:A5 (G (k+3))} {h j R:C}
    (rg:C4 g) (rh:K8 C g) (h0:(0:G (k+3))∈M g)
    (r1:∀x,x∈g↔-x∈g) (hh:0< h)
    (r4:∀x∈g,x 0∈D8 (-h) h)
    (pq:(M (D4 g h)).Nonempty)
    (rs:I7 g e)
    (hD:0< j) (rz:g⊆A1 0 j) (_hR:5*j< R)
    (TR:A6 (G (k+3))) (h8:∀t,t∈TR↔t∈e/\‖t‖≤ R)
    (he mu:C) :
    let d:=D4 g h
    let uQ:=sInf ((λy:G (k+2)=>y 0) '' d)
    let vQ:=sSup ((λy:G (k+2)=>y 0) '' d)
    let Gp:=D4 d vQ
    let Gm:=D4 d uQ
    let t1:G (k+3)->G (k+2):=λt=>(A (k+2) t).2
    let t2:G (k+3)->G (k+1):=λt=>(A (k+1) (t1 t)).2
    let p3:G (k+1)->G (k+3):=λz=>
      (A (k+2)).symm (he,(A (k+1)).symm (mu,z))
    let k8:A5 (G (k+1)):={z|‖p3 z‖≤ R-2*j}
    let pb:=TR.filter (λt=>t 0=he-h/\(t1 t) 0=mu-vQ)
    let pg:=TR.filter (λt=>t 0=he-h/\(t1 t) 0=mu-uQ)
    let pe:=TR.filter (λs=>s 0=he+h/\(t1 s) 0=mu+uQ)
    let pj:=TR.filter (λs=>s 0=he+h/\(t1 s) 0=mu+vQ)
    (∑t∈pb,(O (((λz=>t2 t+z) '' Gp)∩k8)).toReal) -
    (∑t∈pg,(O (((λz=>t2 t+z) '' Gm)∩k8)).toReal) =
    (∑s∈pe,(O (((λz=>t2 s+z) '' ((λz=>-z) '' Gm))∩k8)).toReal) -
    (∑s∈pj,(O (((λz=>t2 s+z) '' ((λz=>-z) '' Gp))∩k8)).toReal):=by
 classical
 intro d uQ vQ Gp Gm t1 t2 p3 k8 pb pg pe pj;have li:C4 d:=F1 rg h;have l2:K8 C d:=R3 rh h;obtain⟨s4,lg,_,_⟩:=Z1 li l2 pq;have ⟨q₀,hq₀⟩:=pq
 have hc:uQ< q₀ 0/\q₀ 0< vQ:=by
  obtain⟨r,hr,r2⟩:=F5.mp (T5.mp hq₀);let p6:G (k+2):=C2 0 (1:C);have p1:‖p6‖=1:=by simp[p6]
  have r5:p6 0=1:=by simp[p6]
  have h1:=(lg (q₀ - (r/2)•p6) (r2 (by
   rw[A4,B9,x4,i3,C5,W (by positivity),p1,L5];linarith))).1
  have h2:=(lg (q₀ + (r/2)•p6) (r2 (by
   rw[A4,B9,G5,C5,W (by positivity),p1,L5];linarith))).2
  simp only[Qf,zq,g7,P,r5,L5]at h1 h2;exact⟨by linarith,by linarith⟩
 let hd:A5 (G (k+2)):=(λy=>-y) '' d;have p2:C4 hd:=li.image U6;have k5:K8 C hd:=by rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv qi;exact⟨u•a+v•b,l2 ha hb hu hv qi,by module⟩
 have kh : -q₀∈M hd:=by
  have rd:T1 ((λy=>-y) '' M d):=
   (S4 (G (k+2))).isOpenMap _ I0
  exact K1 (V7 A8) rd ⟨q₀,hq₀,rfl⟩
 have l1:∀y∈hd,y 0∈D8 (-vQ) (-uQ):=(by rintro _ ⟨y,hy,rfl⟩;have:=lg y hy;change -(y 0)∈D8 (-vQ) (-uQ);exact⟨by linarith[this.2],by linarith[this.1]⟩);have hj:D4 hd (-uQ)=(λz=>-z) '' Gm/\D4 hd (-vQ)=(λz=>-z) '' Gp:=(by have r6:∀a:C,D4 hd (-a)=(λz=>-z) '' D4 d a:=(by intro a;ext z;simp only[D4,hd,D1,C7];constructor;{rintro⟨y,hy,ru⟩;refine⟨-z,?_,I5 z⟩;have ll:(A (k+1)).symm (a,-z)=y:=(by have:=C3 (λx=>-x) ru;rw[I5,<-G4]at this;simpa using this.symm);show (A (k+1)).symm (a,-z)∈d;rwa[ll]};{rintro⟨w,hw,rfl⟩;refine⟨(A (k+1)).symm (a,w),hw,?_⟩;rw[<-G4];congr 1});exact⟨r6 uQ,r6 vQ⟩)
 obtain⟨lo,lp,pm⟩:=
  vs rg rh h0 r1 hh r4 pq rs he
 have lk:C4 k8:=by
  have qz:L2 p3:=
   (S5 (k+2)).symm.continuous.comp
    (continuous_const.prodMk ((S5 (k+1)).symm.continuous.comp (continuous_const.prodMk D3)))
  have qj:O5 k8:=X2 qz.norm A9
  have ro:k8⊆A1 (0:G (k+1)) (R-2*j):=by
   intro z hz;rw[B1,B5]
   have h1:‖z‖≤‖(A (k+1)).symm (mu,z)‖:=by
    rw[C0,C0];apply zp;conv_rhs=>rw[J8]
    have kj:∑i:Fin (k+1),‖((A (k+1)).symm (mu,z)) i.succ‖^2=∑i:Fin (k+1),‖z i‖^2:=
     E3 rfl λi _=>by rw[G6]
    rw[kj];linarith[P6 ‖((A (k+1)).symm (mu,z)) 0‖]
   have h2:‖(A (k+1)).symm (mu,z)‖≤‖p3 z‖:=by
    rw[C0,C0];apply zp;conv_rhs=>rw[J8]
    have kj:∑i:Fin (k+2),‖(p3 z) i.succ‖^2=∑i:Fin (k+2),‖((A (k+1)).symm (mu,z)) i‖^2:=
     E3 rfl λi _=>by simp[p3,G6]
    rw[kj];linarith[P6 ‖(p3 z) 0‖]
   exact(h1.trans h2).trans hz
  exact(H8 _ _).of_isClosed_subset qj ro
 have pf:N8 k8:=lk.isClosed.measurableSet;let kt:A5 (G (k+1)):=⋃t∈(pb:A5 (G (k+3))),(λz=>t2 t+z) '' Gp;let kw:A5 (G (k+1)):=⋃t∈(pg:A5 (G (k+3))),(λz=>t2 t+z) '' Gm;let ko:A5 (G (k+1)):=⋃s∈(pe:A5 (G (k+3))),(λz=>t2 s+z) '' ((λz=>-z) '' Gm);let kv:A5 (G (k+1)):=⋃s∈(pj:A5 (G (k+3))),(λz=>t2 s+z) '' ((λz=>-z) '' Gp);have p9:C4 Gp:=F1 li vQ;have qo:K8 C Gp:=R3 l2 vQ;have p8:C4 Gm:=F1 li uQ;have qq:K8 C Gm:=R3 l2 uQ;have l3:C4 ((λz=>-z) '' Gm):=p8.image U6;have q3:K8 C ((λz=>-z) '' Gm):=(by rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv qi;exact⟨u•a+v•b,qq ha hb hu hv qi,by module⟩);have l5:C4 ((λz=>-z) '' Gp):=p9.image U6;have q5:K8 C ((λz=>-z) '' Gp):=by rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv qi;exact⟨u•a+v•b,qo ha hb hu hv qi,by module⟩
 have qp:∀t∈pb,∀t'∈pb,t≠t'->T3 (M ((λz=>t2 t+z) '' Gp)) (M ((λz=>t2 t'+z) '' Gp)):=by
  intro t ht t' l4 ks;rw[D7];intro z h1 h2;rw[B7]at h1 h2;obtain⟨p0,lb,lv⟩:=h1;obtain⟨lu,lh,lz⟩:=h2;obtain⟨h7,ky,hx⟩:=(F7 l2 hq₀ lb).1 hc.2;obtain⟨k2,pp,la⟩:=(F7 l2 hq₀ lh).1 hc.2;let o:=min h7 k2/2;have h9:0< o:=by positivity
  have kp:t∈{x∈e|x 0=he-h}:=
   ⟨((h8 t).mp (B.mp ht).1).1,(B.mp ht).2.1⟩
  have q8:t'∈{x∈e|x 0=he-h}:=
   ⟨((h8 t').mp (B.mp l4).1).1,(B.mp l4).2.1⟩
  have kq:(A (k+1)).symm (mu-o,z)∈M ((λy=>t1 t+y) '' d):=(by rw[B7];refine⟨(A (k+1)).symm (vQ-o,p0),hx o h9 (by dsimp only[o];linarith[E2 h7 k2]),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,(B.mp ht).2.2];ring};{simp only[N6];exact lv});have kg:(A (k+1)).symm (mu-o,z)∈M ((λy=>t1 t'+y) '' d):=(by rw[B7];refine⟨(A (k+1)).symm (vQ-o,lu),la o h9 (by dsimp only[o];linarith[D6 h7 k2]),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,(B.mp l4).2.2];ring};{simp only[N6];exact lz});exact D7.mp (lo t kp t' q8 ks) kq kg
 have qu:∀t∈pg,∀t'∈pg,t≠t'->T3 (M ((λz=>t2 t+z) '' Gm)) (M ((λz=>t2 t'+z) '' Gm)):=by
  intro t ht t' l4 ks;rw[D7];intro z h1 h2;rw[B7]at h1 h2;obtain⟨p0,lb,lv⟩:=h1;obtain⟨lu,lh,lz⟩:=h2;obtain⟨h7,ky,hx⟩:=(F7 l2 hq₀ lb).2 hc.1;obtain⟨k2,pp,la⟩:=(F7 l2 hq₀ lh).2 hc.1;let o:=min h7 k2/2;have h9:0< o:=by positivity
  have kp:t∈{x∈e|x 0=he-h}:=
   ⟨((h8 t).mp (B.mp ht).1).1,(B.mp ht).2.1⟩
  have q8:t'∈{x∈e|x 0=he-h}:=
   ⟨((h8 t').mp (B.mp l4).1).1,(B.mp l4).2.1⟩
  have kq:(A (k+1)).symm (mu+o,z)∈M ((λy=>t1 t+y) '' d):=(by rw[B7];refine⟨(A (k+1)).symm (uQ+o,p0),hx o h9 (by dsimp only[o];linarith[E2 h7 k2]),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,(B.mp ht).2.2];ring};{simp only[N6];exact lv});have kg:(A (k+1)).symm (mu+o,z)∈M ((λy=>t1 t'+y) '' d):=(by rw[B7];refine⟨(A (k+1)).symm (uQ+o,lu),la o h9 (by dsimp only[o];linarith[D6 h7 k2]),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,(B.mp l4).2.2];ring};{simp only[N6];exact lz});exact D7.mp (lo t kp t' q8 ks) kq kg
 have ql:∀s∈pe,∀s'∈pe,s≠s'->
  T3 (M ((λz=>t2 s+z) '' ((λz=>-z) '' Gm)))
   (M ((λz=>t2 s'+z) '' ((λz=>-z) '' Gm))):=by
  intro s hs s' hs' ks;rw[D7];intro z h1 h2;rw[B7,<-hj.1]at h1 h2;obtain⟨p0,lb,lv⟩:=h1;obtain⟨lu,lh,lz⟩:=h2;have hi:(-q₀) 0< -uQ:=by change -(q₀ 0)< -uQ;linarith[hc.1]
  obtain⟨h7,ky,hx⟩:=(F7 k5 kh lb).1 hi;obtain⟨k2,pp,la⟩:=(F7 k5 kh lh).1 hi;let o:=min h7 k2/2;have h9:0< o:=by positivity
  have ku:s∈{x∈e|x 0=he+h}:=
   ⟨((h8 s).mp (B.mp hs).1).1,(B.mp hs).2.1⟩
  have qg:s'∈{x∈e|x 0=he+h}:=
   ⟨((h8 s').mp (B.mp hs').1).1,(B.mp hs').2.1⟩
  have kq:(A (k+1)).symm (mu-o,z)∈M ((λy=>t1 s+y) '' hd):=(by rw[B7];refine⟨(A (k+1)).symm (-uQ-o,p0),hx o h9 (by dsimp only[o];linarith[E2 h7 k2]),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,(B.mp hs).2.2];ring};{simp only[N6];exact lv});have kg:(A (k+1)).symm (mu-o,z)∈M ((λy=>t1 s'+y) '' hd):=(by rw[B7];refine⟨(A (k+1)).symm (-uQ-o,lu),la o h9 (by dsimp only[o];linarith[D6 h7 k2]),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,(B.mp hs').2.2];ring};{simp only[N6];exact lz});exact D7.mp (lp s ku s' qg ks) kq kg
 have qs:∀s∈pj,∀s'∈pj,s≠s'->
  T3 (M ((λz=>t2 s+z) '' ((λz=>-z) '' Gp)))
   (M ((λz=>t2 s'+z) '' ((λz=>-z) '' Gp))):=by
  intro s hs s' hs' ks;rw[D7];intro z h1 h2;rw[B7,<-hj.2]at h1 h2;obtain⟨p0,lb,lv⟩:=h1;obtain⟨lu,lh,lz⟩:=h2;have hi : -vQ<(-q₀) 0:=by change -vQ< -(q₀ 0);linarith[hc.2]
  obtain⟨h7,ky,hx⟩:=(F7 k5 kh lb).2 hi;obtain⟨k2,pp,la⟩:=(F7 k5 kh lh).2 hi;let o:=min h7 k2/2;have h9:0< o:=by positivity
  have ku:s∈{x∈e|x 0=he+h}:=
   ⟨((h8 s).mp (B.mp hs).1).1,(B.mp hs).2.1⟩
  have qg:s'∈{x∈e|x 0=he+h}:=
   ⟨((h8 s').mp (B.mp hs').1).1,(B.mp hs').2.1⟩
  have kq:(A (k+1)).symm (mu+o,z)∈M ((λy=>t1 s+y) '' hd):=(by rw[B7];refine⟨(A (k+1)).symm (-vQ+o,p0),hx o h9 (by dsimp only[o];linarith[E2 h7 k2]),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,(B.mp hs).2.2];ring};{simp only[N6];exact lv});have kg:(A (k+1)).symm (mu+o,z)∈M ((λy=>t1 s'+y) '' hd):=(by rw[B7];refine⟨(A (k+1)).symm (-vQ+o,lu),la o h9 (by dsimp only[o];linarith[D6 h7 k2]),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,(B.mp hs').2.2];ring};{simp only[N6];exact lz});exact D7.mp (lp s ku s' qg ks) kq kg
 have ke:∀(f:A6 (G (k+3))) (l:A5 (G (k+1))),C4 l->K8 C l->(∀t∈f,∀t'∈f,t≠t'->T3 (M ((λz=>t2 t+z) '' l)) (M ((λz=>t2 t'+z) '' l)))->(∑t∈f,(O (((λz=>t2 t+z) '' l)∩k8)).toReal)=(O ((⋃t∈(f:A5 (G (k+3))),(λz=>t2 t+z) '' l)∩k8)).toReal:=by
  intro f l hAc hAv s2
  have rl:=V3 f
   (λt=>(λz=>t2 t+z) '' l) k8
   (λ_ _=>hAc.image (continuous_const.add D3))
   (λ_ _=>hAv.translate _) s2 pf
  rw[rl,Ql];intro t _;exact(M6 (G0 e5) lk.measure_lt_top).ne
 rw[ke pb Gp p9 qo qp,ke pg Gm p8 qq qu,ke pe ((λz=>-z) '' Gm) l3 q3 ql,ke pj ((λz=>-z) '' Gp) l5 q5 qs];let ly:=TR.filter (λt=>t 0=he-h/\(t1 t) 0+uQ< mu/\mu<(t1 t) 0+vQ);let lx:=TR.filter (λs=>s 0=he+h/\(t1 s) 0-vQ< mu/\mu<(t1 s) 0-uQ)
 let po:A5 (G (k+1)):=
  (⋃t∈pb,J4 ((λz=>t2 t+z) '' Gp)) ∪
  (⋃t∈pg,J4 ((λz=>t2 t+z) '' Gm)) ∪
  (⋃s∈pe,J4 ((λz=>t2 s+z) '' ((λz=>-z) '' Gm))) ∪
  (⋃s∈pj,J4 ((λz=>t2 s+z) '' ((λz=>-z) '' Gp))) ∪
  (⋃t∈ly,J4 ((λz=>t2 t+z) '' D4 d (mu-(t1 t) 0))) ∪
  (⋃s∈lx,J4 ((λz=>t2 s+z) '' D4 hd (mu-(t1 s) 0)))
 have qf:O po=0:=by
  have kl:∀(f:A6 (G (k+3))) (n:G (k+3)->A5 (G (k+1))),(∀t∈f,C4 (n t))->(∀t∈f,K8 C (n t))->O (⋃t∈f,J4 (n t))=0:=λf n rr rm=>
   (measure_biUnion_null_iff (xk f)).mpr λt ht=>
    (K6 (rr t ht) (rm t ht)).2
  have h1:=kl pb (λt=>(λz=>t2 t+z) '' Gp)
   (λ_ _=>p9.image (continuous_const.add D3))
   (λ_ _=>qo.translate _)
  have h2:=kl pg (λt=>(λz=>t2 t+z) '' Gm)
   (λ_ _=>p8.image (continuous_const.add D3))
   (λ_ _=>qq.translate _)
  have h3:=kl pe (λs=>(λz=>t2 s+z) '' ((λz=>-z) '' Gm))
   (λ_ _=>l3.image (continuous_const.add D3))
   (λ_ _=>q3.translate _)
  have h4:=kl pj (λs=>(λz=>t2 s+z) '' ((λz=>-z) '' Gp))
   (λ_ _=>l5.image (continuous_const.add D3))
   (λ_ _=>q5.translate _)
  have h5:=kl ly (λt=>(λz=>t2 t+z) '' D4 d (mu-(t1 t) 0))
   (λt _=>(F1 li _).image (continuous_const.add D3))
   (λt _=>(R3 l2 _).translate _)
  have h6:=kl lx (λs=>(λz=>t2 s+z) '' D4 hd (mu-(t1 s) 0))
   (λs _=>(F1 p2 _).image (continuous_const.add D3))
   (λs _=>(R3 k5 _).translate _)
  simp only[po];exact z6 (z6 (z6 (z6 (z6 h1 h2) h3) h4) h5) h6
 let lf:A5 (G (k+2)):=⋃t∈{t∈e|t 0=he-h},(λy=>t1 t+y) '' d
 have ry:∀z∈k8,z∉po->kt.indicator (λ_=>(1:C)) z-kw.indicator (λ_=>(1:C)) z=ko.indicator (λ_=>(1:C)) z-kv.indicator (λ_=>(1:C)) z:=by
  intro z rc kd
  have kf:∀(o:C),|o| < j->∀t∈e,(A (k+2)).symm (he,(A (k+1)).symm (mu+o,z))∈(λx=>t+x) '' g->t∈TR:=by
   intro o s5 t rv ⟨p,rx,rj⟩;rw[h8];refine⟨rv,?_⟩;have s7:‖p‖≤ j:=by simpa[B1,B5]using rz rx
   have q7:‖(A (k+2)).symm (he,(A (k+1)).symm (mu+o,z))-p3 z‖ = |o|:=by
    dsimp only[p3];rw[<-E7,C0,J8];have h0':((A (k+2)).symm (he-he,(A (k+1)).symm (mu+o,z)-(A (k+1)).symm (mu,z))) 0=0:=by rw[Z,T4]
    have kj:∑i:Fin (k+2),‖((A (k+2)).symm (he-he,(A (k+1)).symm (mu+o,z)-(A (k+1)).symm (mu,z))) i.succ‖^2 = |o| ^ 2:=by
     have h1:∑i:Fin (k+2),‖((A (k+2)).symm (he-he,(A (k+1)).symm (mu+o,z)-(A (k+1)).symm (mu,z))) i.succ‖^2=∑i:Fin (k+2),‖((A (k+1)).symm (mu+o-mu,z-z)) i‖^2:=
      E3 rfl λi _=>by rw[G6,<-E7];rfl
     rw[h1,J8,Z,G5];have h2:∑i:Fin (k+1),‖((A (k+1)).symm (o,z-z)) i.succ‖^2=0:=(by apply L3;intro i _;rw[G6,T4];simp);rw[h2,I4,L1]
    change √(‖((A (k+2)).symm (he-he,(A (k+1)).symm (mu+o,z)-(A (k+1)).symm (mu,z))) 0‖^2+∑i:Fin (k+2),‖((A (k+2)).symm (he-he,(A (k+1)).symm (mu+o,z)-(A (k+1)).symm (mu,z))) i.succ‖^2) = |o|
    rw[h0',x3,Qa js,U8,kj,vw (Qv o)]
   have rt:‖t+p‖≤ R-j:=by
    dsimp only at rj;rw[rj]
    have s6:‖(A (k+2)).symm (he,(A (k+1)).symm (mu+o,z))‖≤‖p3 z‖ + |o|:=by
     calc _=‖p3 z+((A (k+2)).symm (he,(A (k+1)).symm (mu+o,z))-p3 z)‖:=by abel_nf
      _≤‖p3 z‖+‖(A (k+2)).symm (he,(A (k+1)).symm (mu+o,z))-p3 z‖:=T0 _ _
      _=‖p3 z‖ + |o|:=by rw[q7]
    have hzBin':‖p3 z‖≤ R-2*j:=rc;linarith
   have s3:‖t‖≤‖t+p‖+‖p‖:=by
    calc ‖t‖=‖(t+p)-p‖:=by rw[b3]
     _≤‖t+p‖+‖p‖:=c4 _ _
   linarith
  let Eb:Prop:=∃hq>0,∀o:C,0< o->o< hq->(A (k+1)).symm (mu-o,z)∈lf;let Ea:Prop:=∃hq>0,∀o:C,0< o->o< hq->(A (k+1)).symm (mu+o,z)∈lf;let l9:Prop:=∃t∈ly,z∈(λw=>t2 t+w) '' D4 d (mu-(t1 t) 0);let l7:Prop:=∃s∈lx,z∈(λw=>t2 s+w) '' D4 hd (mu-(t1 s) 0)
  have km:l9->Eb/\Ea/\z∉kt/\z∉kw:=by
   rintro⟨t,ht,qc⟩
   have ho:z∉J4 ((λw=>t2 t+w) '' D4 d (mu-(t1 t) 0)):=λhf=>
    kd (Or.inl (Or.inr (E6 ht hf)))
   have qj:O5 ((λw=>t2 t+w) '' D4 d (mu-(t1 t) 0)):=
    ((F1 li _).image (continuous_const.add D3)).isClosed
   have hk:z∈M ((λw=>t2 t+w) '' D4 d (mu-(t1 t) 0)):=(by by_contra k9;exact ho (by rw[J4,qj.closure_eq];exact⟨qc,k9⟩));rw[B7]at hk;obtain⟨w,hw,ln⟩:=hk;have k3:=B.mp ht;have q9:t∈e:=((h8 t).mp k3.1).1
   obtain⟨pu,qn,qy⟩:=(li.image (continuous_fst.comp (S5 (k+1)).continuous)).sInf_mem
    ((pq.mono A8).image _)
   obtain⟨pv,qt,qw⟩:=(li.image (continuous_fst.comp (S5 (k+1)).continuous)).sSup_mem
    ((pq.mono A8).image _)
   have hpu0':pu 0=uQ:=qy;have hpv0':pv 0=vQ:=qw
   have p7:(A (k+1)).symm (mu,z)∈M ((λy=>t1 t+y) '' d):=by
    rw[B7]
    refine⟨(A (k+1)).symm (mu-(t1 t) 0,w),
     W6 l2 qn qt
      (by linarith[k3.2.2.1,hpu0']) (by linarith[k3.2.2.2,hpv0']) hw,?_⟩
    apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3];ring};{exact ln}
   obtain⟨ρ,ps,pa⟩:=H2.mp I0 _ p7;have k1:∀o:C,|o| < ρ->(A (k+1)).symm (mu+o,z)∈M ((λy=>t1 t+y) '' d):=(by intro o s0;apply pa;rw[A4,B9,<-E7];have ra:‖(A (k+1)).symm (mu+o-mu,z-z)‖ = |o|:=(by rw[C0,J8,Z,G5];have kj:∑i:Fin (k+1),‖((A (k+1)).symm (o,z-z)) i.succ‖^2=0:=(by apply L3;intro i _;rw[G6,T4];simp);rw[kj,I4,L1,vw (Qv o)]);change ‖(A (k+1)).symm (mu+o-mu,z-z)‖< ρ;rwa[ra]);refine⟨⟨ρ,ps,λo h9 hg=>E6 ⟨q9,k3.2.1⟩ (A8 (k1 (-o) (by simpa[Q0 h9]using hg)))⟩,⟨ρ,ps,λo h9 hg=>E6 ⟨q9,k3.2.1⟩ (A8 (k1 o (by simpa[Q0 h9]using hg)))⟩,?_,?_⟩
   . intro qk;obtain⟨t',l4,kz⟩:=by simpa only[kt,I1]using qk
     have kk:=B.mp l4;have ks:t'≠t:=by intro ll;subst ll;linarith[k3.2.2.2,kk.2.2]
     have hnot_fr':z∉J4 ((λw=>t2 t'+w) '' Gp):=λhf=>
      kd (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (E6 l4 hf))))))
     have hn:z∈M ((λw=>t2 t'+w) '' Gp):=by
      have hcl':O5 ((λw=>t2 t'+w) '' Gp):=
       (p9.image (continuous_const.add D3)).isClosed
      by_contra k9;exact hnot_fr' (by rw[J4,hcl'.closure_eq];exact⟨kz,k9⟩)
     rw[B7]at hn;obtain⟨w',pl,lw⟩:=hn;obtain⟨h7,ky,hx⟩:=(F7 l2 hq₀ pl).1 hc.2;let o:=min h7 ρ / 2;have h9:0< o:=by positivity
     have kq:(A (k+1)).symm (mu-o,z)∈M ((λy=>t1 t'+y) '' d):=(by rw[B7];refine⟨(A (k+1)).symm (vQ-o,w'),hx o h9 (by dsimp only[o];linarith[E2 h7 ρ]),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,kk.2.2];ring};{exact lw});have kg:=k1 (-o) (by rw[Zr,Q0 h9];dsimp only[o];linarith[D6 h7 ρ]);have:mu + -o=mu-o:=(by ring);rw[this]at kg;exact D7.mp (lo t' ⟨((h8 t').mp kk.1).1,kk.2.1⟩ t ⟨q9,k3.2.1⟩ ks) kq kg
   . intro r0;obtain⟨t',l4,kz⟩:=by simpa only[kw,I1]using r0
     have kk:=B.mp l4;have ks:t'≠t:=by intro ll;subst ll;linarith[k3.2.2.1,kk.2.2]
     have hnot_fr':z∉J4 ((λw=>t2 t'+w) '' Gm):=λhf=>
      kd (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (E6 l4 hf))))))
     have hn:z∈M ((λw=>t2 t'+w) '' Gm):=by
      have hcl':O5 ((λw=>t2 t'+w) '' Gm):=
       (p8.image (continuous_const.add D3)).isClosed
      by_contra k9;exact hnot_fr' (by rw[J4,hcl'.closure_eq];exact⟨kz,k9⟩)
     rw[B7]at hn;obtain⟨w',pl,lw⟩:=hn;obtain⟨h7,ky,hx⟩:=(F7 l2 hq₀ pl).2 hc.1;let o:=min h7 ρ / 2;have h9:0< o:=by positivity
     have kq:(A (k+1)).symm (mu+o,z)∈M ((λy=>t1 t'+y) '' d):=(by rw[B7];refine⟨(A (k+1)).symm (uQ+o,w'),hx o h9 (by dsimp only[o];linarith[E2 h7 ρ]),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,kk.2.2];ring};{exact lw});have kg:=k1 o (by rw[Q0 h9];dsimp only[o];linarith[D6 h7 ρ]);exact D7.mp (lo t' ⟨((h8 t').mp kk.1).1,kk.2.1⟩ t ⟨q9,k3.2.1⟩ ks) kq kg
  have kx:l7->Eb/\Ea/\z∉ko/\z∉kv:=by
   rintro⟨s,hs,qc⟩
   have ho:z∉J4 ((λw=>t2 s+w) '' D4 hd (mu-(t1 s) 0)):=λhf=>
    kd (Or.inr (E6 hs hf))
   have qj:O5 ((λw=>t2 s+w) '' D4 hd (mu-(t1 s) 0)):=
    ((F1 p2 _).image (continuous_const.add D3)).isClosed
   have hk:z∈M ((λw=>t2 s+w) '' D4 hd (mu-(t1 s) 0)):=(by by_contra k9;exact ho (by rw[J4,qj.closure_eq];exact⟨qc,k9⟩));rw[B7]at hk;obtain⟨w,hw,ln⟩:=hk;have k4:=B.mp hs;have qe:s∈e:=((h8 s).mp k4.1).1
   obtain⟨pu,qn,qy⟩:=(li.image (continuous_fst.comp (S5 (k+1)).continuous)).sInf_mem
    ((pq.mono A8).image _)
   obtain⟨pv,qt,qw⟩:=(li.image (continuous_fst.comp (S5 (k+1)).continuous)).sSup_mem
    ((pq.mono A8).image _)
   have hpu0':pu 0=uQ:=qy;have hpv0':pv 0=vQ:=qw
   have p7:(A (k+1)).symm (mu,z)∈M ((λy=>t1 s+y) '' hd):=by
    rw[B7]
    refine⟨(A (k+1)).symm (mu-(t1 s) 0,w),
     W6 k5 ⟨pv,qt,rfl⟩ ⟨pu,qn,rfl⟩
      (by change -(pv 0)< mu-(t1 s) 0;linarith[hpv0',k4.2.2.1])
      (by change mu-(t1 s) 0< -(pu 0);linarith[hpu0',k4.2.2.2]) hw,?_⟩
    apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3];ring};{exact ln}
   obtain⟨ρ,ps,pa⟩:=H2.mp I0 _ p7;have k1:∀o:C,|o| < ρ->(A (k+1)).symm (mu+o,z)∈M ((λy=>t1 s+y) '' hd):=(by intro o s0;apply pa;rw[A4,B9,<-E7];have ra:‖(A (k+1)).symm (mu+o-mu,z-z)‖ = |o|:=(by rw[C0,J8,Z,G5];have kj:∑i:Fin (k+1),‖((A (k+1)).symm (o,z-z)) i.succ‖^2=0:=(by apply L3;intro i _;rw[G6,T4];simp);rw[kj,I4,L1,vw (Qv o)]);change ‖(A (k+1)).symm (mu+o-mu,z-z)‖< ρ;rwa[ra]);have pn:lf=⋃r∈{r∈e|r 0=he+h},(λy=>t1 r+y) '' hd:=pm
   refine⟨⟨ρ,ps,λo h9 hg=>by
    rw[pn];exact E6 ⟨qe,k4.2.1⟩ (A8 (k1 (-o) (by simpa[Q0 h9]using hg)))⟩,
    ⟨ρ,ps,λo h9 hg=>by
     rw[pn];exact E6 ⟨qe,k4.2.1⟩ (A8 (k1 o (by simpa[Q0 h9]using hg)))⟩,?_,?_⟩
   . intro qx;obtain⟨s',hs',kz⟩:=by simpa only[ko,I1]using qx
     have ki:=B.mp hs';have ks:s'≠s:=by intro ll;subst ll;linarith[k4.2.2.2,ki.2.2]
     have hnot_fr':z∉J4 ((λw=>t2 s'+w) '' ((λw=>-w) '' Gm)):=λhf=>
      kd (Or.inl (Or.inl (Or.inl (Or.inr (E6 hs' hf)))))
     have hn:z∈M ((λw=>t2 s'+w) '' ((λw=>-w) '' Gm)):=by
      have hcl':O5 ((λw=>t2 s'+w) '' ((λw=>-w) '' Gm)):=
       (l3.image (continuous_const.add D3)).isClosed
      by_contra k9;exact hnot_fr' (by rw[J4,hcl'.closure_eq];exact⟨kz,k9⟩)
     rw[B7,<-hj.1]at hn;obtain⟨w',pl,lw⟩:=hn;have hi:(-q₀) 0< -uQ:=by change -(q₀ 0)< -uQ;linarith[hc.1]
     obtain⟨h7,ky,hx⟩:=(F7 k5 kh pl).1 hi;let o:=min h7 ρ / 2;have h9:0< o:=by positivity
     have kq:(A (k+1)).symm (mu-o,z)∈M ((λy=>t1 s'+y) '' hd):=(by rw[B7];refine⟨(A (k+1)).symm (-uQ-o,w'),hx o h9 (by dsimp only[o];linarith[E2 h7 ρ]),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3];linarith[ki.2.2]};{exact lw});have kg:=k1 (-o) (by rw[Zr,Q0 h9];dsimp only[o];linarith[D6 h7 ρ]);have:mu + -o=mu-o:=(by ring);rw[this]at kg;exact D7.mp (lp s' ⟨((h8 s').mp ki.1).1,ki.2.1⟩ s ⟨qe,k4.2.1⟩ ks) kq kg
   . intro qm;obtain⟨s',hs',kz⟩:=by simpa only[kv,I1]using qm
     have ki:=B.mp hs';have ks:s'≠s:=by intro ll;subst ll;linarith[k4.2.2.1,ki.2.2]
     have hnot_fr':z∉J4 ((λw=>t2 s'+w) '' ((λw=>-w) '' Gp)):=λhf=>
      kd (Or.inl (Or.inl (Or.inr (E6 hs' hf))))
     have hn:z∈M ((λw=>t2 s'+w) '' ((λw=>-w) '' Gp)):=by
      have hcl':O5 ((λw=>t2 s'+w) '' ((λw=>-w) '' Gp)):=
       (l5.image (continuous_const.add D3)).isClosed
      by_contra k9;exact hnot_fr' (by rw[J4,hcl'.closure_eq];exact⟨kz,k9⟩)
     rw[B7,<-hj.2]at hn;obtain⟨w',pl,lw⟩:=hn;have hi : -vQ<(-q₀) 0:=by change -vQ< -(q₀ 0);linarith[hc.2]
     obtain⟨h7,ky,hx⟩:=(F7 k5 kh pl).2 hi;let o:=min h7 ρ / 2;have h9:0< o:=by positivity
     have kq:(A (k+1)).symm (mu+o,z)∈M ((λy=>t1 s'+y) '' hd):=(by rw[B7];refine⟨(A (k+1)).symm (-vQ+o,w'),hx o h9 (by dsimp only[o];linarith[E2 h7 ρ]),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,ki.2.2];ring};{exact lw});have kg:=k1 o (by rw[Q0 h9];dsimp only[o];linarith[D6 h7 ρ]);exact D7.mp (lp s' ⟨((h8 s').mp ki.1).1,ki.2.1⟩ s ⟨qe,k4.2.1⟩ ks) kq kg
  have pz:z∈kt->Eb:=by
   intro qk;obtain⟨t,ht,kz⟩:=by simpa only[kt,I1]using qk
   have k3:=B.mp ht
   have ho:z∉J4 ((λw=>t2 t+w) '' Gp):=λhf=>
    kd (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (E6 ht hf))))))
   have hk:z∈M ((λw=>t2 t+w) '' Gp):=by
    have hcl':O5 ((λw=>t2 t+w) '' Gp):=
     (p9.image (continuous_const.add D3)).isClosed
    by_contra k9;exact ho (by rw[J4,hcl'.closure_eq];exact⟨kz,k9⟩)
   rw[B7]at hk;obtain⟨w,hw,ln⟩:=hk;obtain⟨hq,hl,hp⟩:=(F7 l2 hq₀ hw).1 hc.2;refine⟨hq,hl,λo hg k0=>E6 ⟨((h8 t).mp k3.1).1,k3.2.1⟩ ?_⟩;refine⟨(A (k+1)).symm (vQ-o,w),A8 (hp o hg k0),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,k3.2.2];ring};{exact ln}
  have q0:z∈kw->Ea:=by
   intro r0;obtain⟨t,ht,kz⟩:=by simpa only[kw,I1]using r0
   have k3:=B.mp ht
   have ho:z∉J4 ((λw=>t2 t+w) '' Gm):=λhf=>
    kd (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (E6 ht hf))))))
   have hk:z∈M ((λw=>t2 t+w) '' Gm):=by
    have hcl':O5 ((λw=>t2 t+w) '' Gm):=
     (p8.image (continuous_const.add D3)).isClosed
    by_contra k9;exact ho (by rw[J4,hcl'.closure_eq];exact⟨kz,k9⟩)
   rw[B7]at hk;obtain⟨w,hw,ln⟩:=hk;obtain⟨hq,hl,hp⟩:=(F7 l2 hq₀ hw).2 hc.1;refine⟨hq,hl,λo hg k0=>E6 ⟨((h8 t).mp k3.1).1,k3.2.1⟩ ?_⟩;refine⟨(A (k+1)).symm (uQ+o,w),A8 (hp o hg k0),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,k3.2.2];ring};{exact ln}
  have q2:z∈ko->Eb:=by
   intro qx;obtain⟨s,hs,kz⟩:=by simpa only[ko,I1]using qx
   have k4:=B.mp hs
   have ho:z∉J4 ((λw=>t2 s+w) '' ((λw=>-w) '' Gm)):=λhf=>
    kd (Or.inl (Or.inl (Or.inl (Or.inr (E6 hs hf)))))
   have hk:z∈M ((λw=>t2 s+w) '' ((λw=>-w) '' Gm)):=by
    have hcl':O5 ((λw=>t2 s+w) '' ((λw=>-w) '' Gm)):=
     (l3.image (continuous_const.add D3)).isClosed
    by_contra k9;exact ho (by rw[J4,hcl'.closure_eq];exact⟨kz,k9⟩)
   rw[B7,<-hj.1]at hk;obtain⟨w,hw,ln⟩:=hk;have hi:(-q₀) 0< -uQ:=by change -(q₀ 0)< -uQ;linarith[hc.1]
   obtain⟨hq,hl,hp⟩:=(F7 k5 kh hw).1 hi;refine⟨hq,hl,λo hg k0=>?_⟩;dsimp only[lf];rw[pm];refine E6 ⟨((h8 s).mp k4.1).1,k4.2.1⟩ ?_;refine⟨(A (k+1)).symm (-uQ-o,w),A8 (hp o hg k0),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3];linarith[k4.2.2]};{exact ln}
  have py:z∈kv->Ea:=by
   intro qm;obtain⟨s,hs,kz⟩:=by simpa only[kv,I1]using qm
   have k4:=B.mp hs
   have ho:z∉J4 ((λw=>t2 s+w) '' ((λw=>-w) '' Gp)):=λhf=>
    kd (Or.inl (Or.inl (Or.inr (E6 hs hf))))
   have hk:z∈M ((λw=>t2 s+w) '' ((λw=>-w) '' Gp)):=by
    have hcl':O5 ((λw=>t2 s+w) '' ((λw=>-w) '' Gp)):=
     (l5.image (continuous_const.add D3)).isClosed
    by_contra k9;exact ho (by rw[J4,hcl'.closure_eq];exact⟨kz,k9⟩)
   rw[B7,<-hj.2]at hk;obtain⟨w,hw,ln⟩:=hk;have hi : -vQ<(-q₀) 0:=by change -vQ< -(q₀ 0);linarith[hc.2]
   obtain⟨hq,hl,hp⟩:=(F7 k5 kh hw).2 hi;refine⟨hq,hl,λo hg k0=>?_⟩;dsimp only[lf];rw[pm];refine E6 ⟨((h8 s).mp k4.1).1,k4.2.1⟩ ?_;refine⟨(A (k+1)).symm (-vQ+o,w),A8 (hp o hg k0),?_⟩;apply(A (k+1)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3];linarith[k4.2.2]};{exact ln}
  have r3:∀y∈hd,(A (k+2)).symm (-h,y)∈g:=(by rintro _ ⟨q,s1,rfl⟩;have ll:(A (k+2)).symm (-h,-q) = -(A (k+2)).symm (h,q):=(by rw[<-G4];congr 1);rw[ll];exact(r1 _).mp s1)
  have pd:Eb->z∈kt\/l9:=by
   rintro⟨hq,hl,kn⟩
   obtain⟨t,p4,lj,⟨y,ka,l6⟩,o,kb,⟨yn,ls,qv⟩⟩:=
    W9 (TR:=TR) li hD hl (sgn:=-1) (Pcond:=λt=>t 0=he-h)
     λo hg k0=>by
      have l0:=kn o hg (D9 k0 (E2 _ _));obtain⟨t,kp,y,ka,l6⟩:=(by simpa only[lf,I1,C7]using l0);have qa:t∈TR:=(by refine kf (-o) (by rw[Zr,Q0 hg];exact D9 k0 (D6 _ _)) t kp.1 ?_;refine⟨(A (k+2)).symm (h,y),ka,?_⟩;apply(A (k+2)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,kp.2];ring};{simp only[N6];change t1 t+y=_;rw[l6,M7]});exact⟨t,qa,kp.2,y,ka,by simpa[M7]using l6⟩
   have kr:(t1 t) 0+y 0=mu:=(by have:=C3 (λx:G (k+2)=>x 0) l6;simpa[Z]using this);have kc:(t1 t) 0+yn 0=mu-o:=(by have:=C3 (λx:G (k+2)=>x 0) qv;simpa[Z,neg_one_mul,M7]using this);have lc:(t1 t) 0+uQ< mu:=(by linarith[(lg yn ls).1,kc,kb]);have qh:mu≤(t1 t) 0+vQ:=(by linarith[(lg y ka).2,kr]);rcases a9 qh with rf|ld
   . left;refine E6 (B.mpr ⟨p4,lj,by linarith⟩) ⟨(A (k+1) y).2,?_,?_⟩
     . show (A (k+1)).symm (vQ,(A (k+1) y).2)∈d
       have k6:(A (k+1)).symm (vQ,(A (k+1) y).2)=y:=by
        apply(A (k+1)).injective;rw[D];apply E0;· simp[A3];linarith
        {rfl}
       rwa[k6]
     {have:=C3 (λx:G (k+2)=>(A (k+1) x).2) l6;simpa[B4,D]using this}
   . right;refine⟨t,B.mpr ⟨p4,lj,lc,ld⟩,(A (k+1) y).2,?_,?_⟩
     . show (A (k+1)).symm (mu-(t1 t) 0,(A (k+1) y).2)∈d
       have k6:(A (k+1)).symm (mu-(t1 t) 0,(A (k+1) y).2)=y:=by
        apply(A (k+1)).injective;rw[D];apply E0;· simp[A3];linarith
        {rfl}
       rwa[k6]
     {have:=C3 (λx:G (k+2)=>(A (k+1) x).2) l6;simpa[B4,D]using this}
  have pk:Ea->z∈kw\/l9:=by
   rintro⟨hq,hl,kn⟩
   obtain⟨t,p4,lj,⟨y,ka,l6⟩,o,kb,⟨yn,ls,qv⟩⟩:=
    W9 (TR:=TR) li hD hl (sgn:=1) (Pcond:=λt=>t 0=he-h)
     λo hg k0=>by
      have l0:=kn o hg (D9 k0 (E2 _ _));obtain⟨t,kp,y,ka,l6⟩:=(by simpa only[lf,I1,C7]using l0);have qa:t∈TR:=(by refine kf o (by rw[Q0 hg];exact D9 k0 (D6 _ _)) t kp.1 ?_;refine⟨(A (k+2)).symm (h,y),ka,?_⟩;apply(A (k+2)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,kp.2];ring};{simp only[N6];change t1 t+y=_;exact l6});exact⟨t,qa,kp.2,y,ka,by simpa using l6⟩
   have kr:(t1 t) 0+y 0=mu:=(by have:=C3 (λx:G (k+2)=>x 0) l6;simpa[Z]using this);have kc:(t1 t) 0+yn 0=mu+o:=(by have:=C3 (λx:G (k+2)=>x 0) qv;simpa[Z]using this);have ld:mu<(t1 t) 0+vQ:=(by linarith[(lg yn ls).2,kc,kb]);have qd:(t1 t) 0+uQ≤ mu:=(by linarith[(lg y ka).1,kr]);rcases a9 qd with rb|lc
   . left;refine E6 (B.mpr ⟨p4,lj,by linarith⟩) ⟨(A (k+1) y).2,?_,?_⟩
     . show (A (k+1)).symm (uQ,(A (k+1) y).2)∈d
       have k6:(A (k+1)).symm (uQ,(A (k+1) y).2)=y:=by
        apply(A (k+1)).injective;rw[D];apply E0;· simp[A3];linarith
        {rfl}
       rwa[k6]
     {have:=C3 (λx:G (k+2)=>(A (k+1) x).2) l6;simpa[B4,D]using this}
   . right;refine⟨t,B.mpr ⟨p4,lj,lc,ld⟩,(A (k+1) y).2,?_,?_⟩
     . show (A (k+1)).symm (mu-(t1 t) 0,(A (k+1) y).2)∈d
       have k6:(A (k+1)).symm (mu-(t1 t) 0,(A (k+1) y).2)=y:=by
        apply(A (k+1)).injective;rw[D];apply E0;· simp[A3];linarith
        {rfl}
       rwa[k6]
     {have:=C3 (λx:G (k+2)=>(A (k+1) x).2) l6;simpa[B4,D]using this}
  have pc:Eb->z∈ko\/l7:=by
   rintro⟨hq,hl,kn⟩
   obtain⟨s,p5,lm,⟨y,ka,l8⟩,o,kb,⟨yn,ls,qr⟩⟩:=
    W9 (TR:=TR) p2 hD hl (sgn:=-1) (Pcond:=λs=>s 0=he+h)
     λo hg k0=>by
      have l0:=kn o hg (D9 k0 (E2 _ _));dsimp only[lf]at l0;rw[pm]at l0;obtain⟨s,ku,y,ka,l8⟩:=(by simpa only[I1,C7]using l0);have qb:s∈TR:=(by refine kf (-o) (by rw[Zr,Q0 hg];exact D9 k0 (D6 _ _)) s ku.1 ?_;refine⟨(A (k+2)).symm (-h,y),r3 y ka,?_⟩;apply(A (k+2)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,ku.2];ring};{simp only[N6];change t1 s+y=_;rw[l8,M7]});exact⟨s,qb,ku.2,y,ka,by simpa[M7]using l8⟩
   have kr:(t1 s) 0+y 0=mu:=(by have:=C3 (λx:G (k+2)=>x 0) l8;simpa[Z]using this);have kc:(t1 s) 0+yn 0=mu-o:=(by have:=C3 (λx:G (k+2)=>x 0) qr;simpa[Z,neg_one_mul,M7]using this);have ld:(t1 s) 0-vQ< mu:=(by linarith[(l1 yn ls).1,kc,kb]);have qd:mu≤(t1 s) 0-uQ:=(by linarith[(l1 y ka).2,kr]);rcases a9 qd with rb|lc
   . left;refine E6 (B.mpr ⟨p5,lm,by linarith⟩) ⟨(A (k+1) y).2,?_,?_⟩
     . rw[<-hj.1];show (A (k+1)).symm (-uQ,(A (k+1) y).2)∈hd
       have k6:(A (k+1)).symm (-uQ,(A (k+1) y).2)=y:=by
        apply(A (k+1)).injective;rw[D];apply E0;· simp[A3];linarith
        {rfl}
       rwa[k6]
     {have:=C3 (λx:G (k+2)=>(A (k+1) x).2) l8;simpa[B4,D]using this}
   . right;refine⟨s,B.mpr ⟨p5,lm,ld,lc⟩,(A (k+1) y).2,?_,?_⟩
     . show (A (k+1)).symm (mu-(t1 s) 0,(A (k+1) y).2)∈hd
       have k6:(A (k+1)).symm (mu-(t1 s) 0,(A (k+1) y).2)=y:=by
        apply(A (k+1)).injective;rw[D];apply E0;· simp[A3];linarith
        {rfl}
       rwa[k6]
     {have:=C3 (λx:G (k+2)=>(A (k+1) x).2) l8;simpa[B4,D]using this}
  have ph:Ea->z∈kv\/l7:=by
   rintro⟨hq,hl,kn⟩
   obtain⟨s,p5,lm,⟨y,ka,l8⟩,o,kb,⟨yn,ls,qr⟩⟩:=
    W9 (TR:=TR) p2 hD hl (sgn:=1) (Pcond:=λs=>s 0=he+h)
     λo hg k0=>by
      have l0:=kn o hg (D9 k0 (E2 _ _));dsimp only[lf]at l0;rw[pm]at l0;obtain⟨s,ku,y,ka,l8⟩:=(by simpa only[I1,C7]using l0);have qb:s∈TR:=(by refine kf o (by rw[Q0 hg];exact D9 k0 (D6 _ _)) s ku.1 ?_;refine⟨(A (k+2)).symm (-h,y),r3 y ka,?_⟩;apply(A (k+2)).injective;rw[B4,D,D];apply E0;{simp only[H3,A3,ku.2];ring};{simp only[N6];change t1 s+y=_;exact l8});exact⟨s,qb,ku.2,y,ka,by simpa using l8⟩
   have kr:(t1 s) 0+y 0=mu:=(by have:=C3 (λx:G (k+2)=>x 0) l8;simpa[Z]using this);have kc:(t1 s) 0+yn 0=mu+o:=(by have:=C3 (λx:G (k+2)=>x 0) qr;simpa[Z]using this);have lc:mu<(t1 s) 0-uQ:=(by linarith[(l1 yn ls).2,kc,kb]);have qh:(t1 s) 0-vQ≤ mu:=(by linarith[(l1 y ka).1,kr]);rcases a9 qh with rf|ld
   . left;refine E6 (B.mpr ⟨p5,lm,by linarith⟩) ⟨(A (k+1) y).2,?_,?_⟩
     . rw[<-hj.2];show (A (k+1)).symm (-vQ,(A (k+1) y).2)∈hd
       have k6:(A (k+1)).symm (-vQ,(A (k+1) y).2)=y:=by
        apply(A (k+1)).injective;rw[D];apply E0;· simp[A3];linarith
        {rfl}
       rwa[k6]
     {have:=C3 (λx:G (k+2)=>(A (k+1) x).2) l8;simpa[B4,D]using this}
   . right;refine⟨s,B.mpr ⟨p5,lm,ld,lc⟩,(A (k+1) y).2,?_,?_⟩
     . show (A (k+1)).symm (mu-(t1 s) 0,(A (k+1) y).2)∈hd
       have k6:(A (k+1)).symm (mu-(t1 s) 0,(A (k+1) y).2)=y:=by
        apply(A (k+1)).injective;rw[D];apply E0;· simp[A3];linarith
        {rfl}
       rwa[k6]
     {have:=C3 (λx:G (k+2)=>(A (k+1) x).2) l8;simpa[B4,D]using this}
  by_cases lq:Eb <;> by_cases lr:Ea
  .
   have rq:kt.indicator (λ_=>(1:C)) z-kw.indicator (λ_=>(1:C)) z=0:=(by by_cases pr:l9;{obtain⟨_,_,h1,h2⟩:=km pr;simp[h1,h2]};{have h1:z∈kt:=(pd lq).resolve_right pr;have h2:z∈kw:=(pk lr).resolve_right pr;simp[h1,h2]});have rp:ko.indicator (λ_=>(1:C)) z-kv.indicator (λ_=>(1:C)) z=0:=(by by_cases pr:l7;{obtain⟨_,_,h1,h2⟩:=kx pr;simp[h1,h2]};{have h1:z∈ko:=(pc lq).resolve_right pr;have h2:z∈kv:=(ph lr).resolve_right pr;simp[h1,h2]});rw[rq,rp]
  .
   have r8:¬l9:=(λh=>lr (km h).2.1);have r9:¬l7:=(λh=>lr (kx h).2.1);have h1:z∈kt:=(pd lq).resolve_right r8;have h2:z∉kw:=(λh=>lr (q0 h));have h3:z∈ko:=(pc lq).resolve_right r9;have h4:z∉kv:=(λh=>lr (py h));simp[h1,h2,h3,h4]
  .
   have r8:¬l9:=(λh=>lq (km h).1);have r9:¬l7:=(λh=>lq (kx h).1);have h1:z∉kt:=(λh=>lq (pz h));have h2:z∈kw:=(pk lr).resolve_right r8;have h3:z∉ko:=(λh=>lq (q2 h));have h4:z∈kv:=(ph lr).resolve_right r9;simp[h1,h2,h3,h4]
  .
   have h1:z∉kt:=(λh=>lq (pz h));have h2:z∉kw:=(λh=>lr (q0 h));have h3:z∉ko:=(λh=>lq (q2 h));have h4:z∉kv:=(λh=>lr (py h));simp[h1,h2,h3,h4]
 have k7:∀m:A5 (G (k+1)),O5 m->c5 (m.indicator (λ_=>(1:C))) k8 O/\∫ z in k8,m.indicator (λ_=>(1:C)) z=(O (m∩k8)).toReal:=by
  intro m rn;have ri:N8 m:=rn.measurableSet
  have rk:c5 (m.indicator (λ_=>(1:C))) k8 O:=by
   have h1:c5 (λ_:G (k+1)=>(1:C)) k8 O:=
    continuousOn_const.integrableOn_compact lk
   exact h1.indicator ri
  refine⟨rk,?_⟩;rw[setIntegral_indicator ri,setIntegral_const,Qt,P,L5,Jk]
 have q6:O5 kt:=
  U9 λ_ _=>(p9.image (continuous_const.add D3)).isClosed
 have px:O5 kw:=
  U9 λ_ _=>(p8.image (continuous_const.add D3)).isClosed
 have q1:O5 ko:=
  U9 λ_ _=>(l3.image (continuous_const.add D3)).isClosed
 have q4:O5 kv:=
  U9 λ_ _=>(l5.image (continuous_const.add D3)).isClosed
 have r7:(λz=>kt.indicator (λ_=>(1:C)) z-kw.indicator (λ_=>(1:C)) z) =ᵐ[volume.restrict k8]
  λz=>ko.indicator (λ_=>(1:C)) z-kv.indicator (λ_=>(1:C)) z:=by
  have pt:volume.restrict k8 po=0:=
   M1 ((Zt po).trans qf.le) bot_le
  filter_upwards [ae_restrict_mem pf,compl_mem_ae_iff.mpr pt] with z hzB hzZ;exact ry z hzB hzZ
 have pw:=integral_congr_ae r7;rw[integral_sub (k7 kt q6).1 (k7 kw px).1,integral_sub (k7 ko q1).1 (k7 kv q4).1,(k7 kt q6).2,(k7 kw px).2,(k7 ko q1).2,(k7 kv q4).2]at pw;exact pw
private lemma zz {k:D5} {j o:A5 (G (k+3))} {h:C}
    (hq:C4 j) (l7:K8 C j) (h0:(0:G (k+3))∈M j)
    (hw:∀x,x∈j↔-x∈j) (hh:0< h)
    (ki:∀x∈j,x 0∈D8 (-h) h)
    (ln:(M (D4 j h)).Nonempty)
    (k2:I7 j o) :
    let m:=D4 j h
    let uQ:=sInf ((λy:G (k+2)=>y 0) '' m)
    let vQ:=sSup ((λy:G (k+2)=>y 0) '' m)
    A2 m vQ=A2 m uQ:=by
 classical
 intro m uQ vQ;let Gp:=D4 m vQ;let Gm:=D4 m uQ;let ap:=A2 m vQ;let am:=A2 m uQ;let t1:G (k+3)->G (k+2):=λt=>(A (k+2) t).2
 let t2:G (k+3)->G (k+1):=(λt=>(A (k+1) (t1 t)).2);obtain⟨lq,l1,kd⟩:=H2.mp I0 0 h0;obtain⟨lf,kz⟩:=hq.isBounded.subset_closedBall 0;let d:C:=max lf 1;have l3:0< d:=D9 Vs (o4 _ _)
 have kg:j⊆A1 0 d:=
  kz.trans (X6 (i8 _ _))
 have k5:0<(O j).toReal:=C1 hq ⟨0,h0⟩
 have ky:0<(O (A1 (0:G (k+3)) 1)).toReal:=
  C1 (H8 0 1)
   ⟨0,T5.mpr (Zn 0 Vs)⟩
 have l5:C4 m:=F1 hq h;have ks:C4 Gp:=F1 l5 vQ;have kp:C4 Gm:=F1 l5 uQ;have hf:∀l:A5 (G (k+1)),O ((λz=>-z) '' l)=O l:=(by intro l;have hi:(λz=>-z) '' l=(λz=>-z) ⁻¹' l:=(by ext z;simp only[C7,J6];exact⟨λ⟨a,ha,h⟩=>by rw[<-h,I5];exact ha,λhz=>⟨-z,hz,I5 z⟩⟩);rw[hi,m2]);have h7:∀(v:G (k+1)) (l:A5 (G (k+1))),O ((λz=>v+z) '' l)=O l:=(by intro v l;have hi:(λz=>v+z) '' l=(λz=>(-v)+z) ⁻¹' l:=(by ext z;simp only[C7,J6];exact⟨λ⟨a,ha,h⟩=>by rw[<-h];simpa using ha,λhz=>⟨-v+z,hz,by abel⟩⟩);rw[hi,K5])
 have ke:∀e:C,5*d< e->(e-4*d)^(k+3) * |ap-am|≤((e+d)^(k+3)-(e-4*d)^(k+3))*(ap+am):=by
  intro e hR
  have l9:(o∩A1 0 e).Finite:=
   T7 (by positivity) Y9
    (λt ht t' kt kq=>d8 l1 kd k2.2 ht kt kq)
  let TR:A6 (G (k+3)):=l9.toFinset;have hd:∀t,t∈TR↔t∈o/\‖t‖≤ e:=(λt=>by simp[TR,B1,B5]);let f1:G (k+3)->C × C:=(λt=>(t 0+h,(t1 t) 0+vQ));let f2:G (k+3)->C × C:=(λt=>(t 0+h,(t1 t) 0+uQ));let f3:G (k+3)->C × C:=(λs=>(s 0-h,(t1 s) 0-uQ));let f4:G (k+3)->C × C:=(λs=>(s 0-h,(t1 s) 0-vQ));let hc:A6 (C × C):=TR.image f1∪TR.image f2∪TR.image f3∪TR.image f4
  let h6:C->C->A5 (G (k+1)):=λli mu=>
   {z|‖(A (k+2)).symm (li,(A (k+1)).symm (mu,z))‖≤ e-2*d}
  have hj:(∑p∈hc,∑t∈TR.filter (λt=>f1 t=p),(O (((λz=>t2 t+z) '' Gp)∩h6 p.1 p.2)).toReal)-(∑p∈hc,∑t∈TR.filter (λt=>f2 t=p),(O (((λz=>t2 t+z) '' Gm)∩h6 p.1 p.2)).toReal)=(∑p∈hc,∑s∈TR.filter (λs=>f3 s=p),(O (((λz=>t2 s+z) '' ((λz=>-z) '' Gm))∩h6 p.1 p.2)).toReal) -
   (∑p∈hc,∑s∈TR.filter (λs=>f4 s=p),(O (((λz=>t2 s+z) '' ((λz=>-z) '' Gp))∩h6 p.1 p.2)).toReal):=by
   rw[<-xl,<-xl];refine E3 rfl λp _=>?_
   have l8:=zb hq l7 h0 hw hh ki ln k2 l3 kg hR TR hd p.1 p.2
   have kr:TR.filter (λt=>f1 t=p)=TR.filter (λt=>t 0=p.1-h/\(t1 t) 0=p.2-vQ):=by
    ext t;simp only[B,f1,Ze];constructor <;> rintro⟨ht,h1,h2⟩ <;> exact⟨ht,by linarith,by linarith⟩
   have ku:TR.filter (λt=>f2 t=p)=TR.filter (λt=>t 0=p.1-h/\(t1 t) 0=p.2-uQ):=by
    ext t;simp only[B,f2,Ze];constructor <;> rintro⟨ht,h1,h2⟩ <;> exact⟨ht,by linarith,by linarith⟩
   have kv:TR.filter (λs=>f3 s=p)=TR.filter (λs=>s 0=p.1+h/\(t1 s) 0=p.2+uQ):=by
    ext s;simp only[B,f3,Ze];constructor <;> rintro⟨hs,h1,h2⟩ <;> exact⟨hs,by linarith,by linarith⟩
   have kw:TR.filter (λs=>f4 s=p)=TR.filter (λs=>s 0=p.1+h/\(t1 s) 0=p.2+vQ):=by
    ext s;simp only[B,f4,Ze];constructor <;> rintro⟨hs,h1,h2⟩ <;> exact⟨hs,by linarith,by linarith⟩
   rw[kr,ku,kv,kw];exact l8
  have hv:∀(f:G (k+3)->C × C) (g:G (k+3)->C->C->C),(∀t∈TR,f t∈hc)->(∑p∈hc,∑t∈TR.filter (λt=>f t=p),g t p.1 p.2)=∑t∈TR,g t (f t).1 (f t).2:=by
   intro f g hl
   have h1:(∑p∈hc,∑t∈TR.filter (λt=>f t=p),g t p.1 p.2)=∑p∈hc,∑t∈TR.filter (λt=>f t=p),g t (f t).1 (f t).2:=
    E3 rfl λp _=>E3 rfl λt ht=>by
     rw[(B.mp ht).2]
   rw[h1];exact Finset.sum_fiberwise_of_maps_to hl _
  rw[hv f1 (λt a b=>(O (((λz=>t2 t+z) '' Gp)∩h6 a b)).toReal) (λt ht=>O6 _ (O6 _ (O6 _ (z3 f1 ht)))),
   hv f2 (λt a b=>(O (((λz=>t2 t+z) '' Gm)∩h6 a b)).toReal)
    (λt ht=>O6 _ (O6 _ (V8 _ (z3 f2 ht)))),
   hv f3 (λs a b=>(O (((λz=>t2 s+z) '' ((λz=>-z) '' Gm))∩h6 a b)).toReal)
    (λs hs=>O6 _ (V8 _ (z3 f3 hs))),
   hv f4 (λs a b=>(O (((λz=>t2 s+z) '' ((λz=>-z) '' Gp))∩h6 a b)).toReal)
    (λs hs=>V8 _ (z3 f4 hs))]at hj
  let h8:=TR.filter (λt=>‖t‖≤ e-3*d);let h5:=TR.filter (λt=>¬ ‖t‖≤ e-3*d)
  let h9:G (k+3)->C:=λt=>
   (O (((λz=>t2 t+z) '' Gp)∩h6 (f1 t).1 (f1 t).2)).toReal -
   (O (((λz=>t2 t+z) '' Gm)∩h6 (f2 t).1 (f2 t).2)).toReal -
   (O (((λz=>t2 t+z) '' ((λz=>-z) '' Gm))∩h6 (f3 t).1 (f3 t).2)).toReal +
   (O (((λz=>t2 t+z) '' ((λz=>-z) '' Gp))∩h6 (f4 t).1 (f4 t).2)).toReal
  have k8:∑t∈TR,h9 t=0:=(by have h1:(∑t∈TR,h9 t)=((∑t∈TR,(O (((λz=>t2 t+z) '' Gp)∩h6 (f1 t).1 (f1 t).2)).toReal)-(∑t∈TR,(O (((λz=>t2 t+z) '' Gm)∩h6 (f2 t).1 (f2 t).2)).toReal))-((∑t∈TR,(O (((λz=>t2 t+z) '' ((λz=>-z) '' Gm))∩h6 (f3 t).1 (f3 t).2)).toReal)-(∑t∈TR,(O (((λz=>t2 t+z) '' ((λz=>-z) '' Gp))∩h6 (f4 t).1 (f4 t).2)).toReal)):=(by simp only[h9,xj,xl];ring);rw[h1,hj,T4])
  have k1:∀t∈h8,h9 t=2*(ap-am):=by
   intro t ht;have lg:‖t‖≤ e-3*d:=(B.mp ht).2;have he:∀(a b:C) (w:A5 (G (k+1))),(∀z∈w,(A (k+2)).symm (a,(A (k+1)).symm (b,z))∈j)->(λz=>t2 t+z) '' w⊆h6 (t 0+a) ((t1 t) 0+b):=(by rintro a b w lh _ ⟨z,lk,rfl⟩;show ‖(A (k+2)).symm (t 0+a,(A (k+1)).symm ((t1 t) 0+b,t2 t+z))‖≤ e-2*d;have hp:(A (k+2)).symm (a,(A (k+1)).symm (b,z))∈j:=lh z lk;have k7:(A (k+2)).symm (t 0+a,(A (k+1)).symm ((t1 t) 0+b,t2 t+z))=t+(A (k+2)).symm (a,(A (k+1)).symm (b,z)):=(by apply(A (k+2)).injective;rw[B4,D,D];apply E0;{simp[A3]};{apply(A (k+1)).injective;rw[N6,B4,D,D];apply E0;{simp[t1,A3]};{simp[t1,t2]}});rw[k7];have l6:‖(A (k+2)).symm (a,(A (k+1)).symm (b,z))‖≤ d:=(by simpa[B1,B5]using kg hp);exact(T0 _ _).trans (by linarith))
   have h1:((λz=>t2 t+z) '' Gp)∩h6 (f1 t).1 (f1 t).2=(λz=>t2 t+z) '' Gp:=
    zu.mpr (he h vQ Gp λz hz=>hz)
   have h2:((λz=>t2 t+z) '' Gm)∩h6 (f2 t).1 (f2 t).2=(λz=>t2 t+z) '' Gm:=
    zu.mpr (he h uQ Gm λz hz=>hz)
   have h3:((λz=>t2 t+z) '' ((λz=>-z) '' Gm))∩h6 (f3 t).1 (f3 t).2=(λz=>t2 t+z) '' ((λz=>-z) '' Gm):=
    zu.mpr (by
     have hl:=he (-h) (-uQ) ((λz=>-z) '' Gm) (by
      rintro _ ⟨z,hz,rfl⟩
      have k7:(A (k+2)).symm (-h,(A (k+1)).symm (-uQ,-z)) = -(A (k+2)).symm (h,(A (k+1)).symm (uQ,z)):=by
       rw[<-G4];congr 1;apply E0;· simp
       {change (A (k+1)).symm (-uQ,-z) = -(A (k+1)).symm (uQ,z);rw[<-G4];congr 1}
      rw[k7];exact(hw _).mp hz)
     show (λz=>t2 t+z) '' ((λz=>-z) '' Gm)⊆h6 (t 0-h) ((t1 t) 0-uQ);simpa only[M7]using hl)
   have h4:((λz=>t2 t+z) '' ((λz=>-z) '' Gp))∩h6 (f4 t).1 (f4 t).2=(λz=>t2 t+z) '' ((λz=>-z) '' Gp):=
    zu.mpr (by
     have hl:=he (-h) (-vQ) ((λz=>-z) '' Gp) (by
      rintro _ ⟨z,hz,rfl⟩
      have k7:(A (k+2)).symm (-h,(A (k+1)).symm (-vQ,-z)) = -(A (k+2)).symm (h,(A (k+1)).symm (vQ,z)):=by
       rw[<-G4];congr 1;apply E0;· simp
       {change (A (k+1)).symm (-vQ,-z) = -(A (k+1)).symm (vQ,z);rw[<-G4];congr 1}
      rw[k7];exact(hw _).mp hz)
     show (λz=>t2 t+z) '' ((λz=>-z) '' Gp)⊆h6 (t 0-h) ((t1 t) 0-vQ);simpa only[M7]using hl)
   dsimp only[h9];rw[h1,h2,h3,h4,h7,h7,h7,h7,hf,hf];change ap-am-am+ap=2*(ap-am);ring
  have ho:∀t∈h5,|h9 t|≤2*(ap+am):=by
   intro t _
   have hb1:(O (((λz=>t2 t+z) '' Gp)∩h6 (f1 t).1 (f1 t).2)).toReal≤ ap:=by
    have hfin':O ((λz=>t2 t+z) '' Gp)≠⊤:=
     (ks.image (continuous_const.add D3)).measure_lt_top.ne
    have hn:=H6 hfin'
     (G0 (a8 (t:=h6 (f1 t).1 (f1 t).2)))
    rwa[h7]at hn
   have hb2:(O (((λz=>t2 t+z) '' Gm)∩h6 (f2 t).1 (f2 t).2)).toReal≤ am:=by
    have hfin':O ((λz=>t2 t+z) '' Gm)≠⊤:=
     (kp.image (continuous_const.add D3)).measure_lt_top.ne
    have hn:=H6 hfin'
     (G0 (a8 (t:=h6 (f2 t).1 (f2 t).2)))
    rwa[h7]at hn
   have hb3:(O (((λz=>t2 t+z) '' ((λz=>-z) '' Gm))∩h6 (f3 t).1 (f3 t).2)).toReal≤ am:=by
    have hfin':O ((λz=>t2 t+z) '' ((λz=>-z) '' Gm))≠⊤:=
     ((kp.image U6).image (continuous_const.add D3)).measure_lt_top.ne
    have hn:=H6 hfin'
     (G0 (a8 (t:=h6 (f3 t).1 (f3 t).2)))
    rwa[h7,hf]at hn
   have ls:(O (((λz=>t2 t+z) '' ((λz=>-z) '' Gp))∩h6 (f4 t).1 (f4 t).2)).toReal≤ ap:=by
    have hfin':O ((λz=>t2 t+z) '' ((λz=>-z) '' Gp))≠⊤:=
     ((ks.image U6).image (continuous_const.add D3)).measure_lt_top.ne
    have hn:=H6 hfin'
     (G0 (a8 (t:=h6 (f4 t).1 (f4 t).2)))
    rwa[h7,hf]at hn
   have lw:0≤(O (((λz=>t2 t+z) '' Gp)∩h6 (f1 t).1 (f1 t).2)).toReal:=G7;have ly:0≤(O (((λz=>t2 t+z) '' Gm)∩h6 (f2 t).1 (f2 t).2)).toReal:=G7;have lv:0≤(O (((λz=>t2 t+z) '' ((λz=>-z) '' Gm))∩h6 (f3 t).1 (f3 t).2)).toReal:=G7;have lr:0≤(O (((λz=>t2 t+z) '' ((λz=>-z) '' Gp))∩h6 (f4 t).1 (f4 t).2)).toReal:=G7;dsimp only[h9];rw[abs_le];constructor <;> linarith
  have l4:(∑t∈h8,h9 t)+(∑t∈h5,h9 t)=0:=(by rw[Finset.sum_filter_add_sum_filter_not,k8]);have k4:∑t∈h8,h9 t=(h8.card:C)*(2*(ap-am)):=by rw[E3 rfl k1,U1,f8]
  have k3:(h8.card:C) * |ap-am|≤(h5.card:C)*(ap+am):=by
   have h1 : |∑t∈h8,h9 t| = |∑t∈h5,h9 t|:=(by have:∑t∈h8,h9 t = -(∑t∈h5,h9 t):=(by linarith);rw[this,Zr]);rw[k4,Ja,abs_of_nonneg (L0 _),Ja,abs_of_nonneg (by norm_num:(0:C)≤2)]at h1;have h2 : |∑t∈h5,h9 t|≤ ∑t∈h5,|h9 t|:=Finset.abs_sum_le_sum_abs _ _
   have h3:∑t∈h5,|h9 t|≤(h5.card:C)*(2*(ap+am)):=by
    calc _≤ ∑_t∈h5,(2*(ap+am)):=jr ho
     _=_:=by rw[U1,f8]
   linarith
  have ka:(e-4*d)^(k+3)*(O (A1 (0:G (k+3)) 1)).toReal≤(h8.card:C)*(O j).toReal:=by
   have la:A1 (0:G (k+3)) (e-4*d)⊆⋃t∈(h8:A5 (G (k+3))),(λx=>t+x) '' j:=by
    intro x hx;have hx':x∈⋃t∈o,(λy=>t+y) '' j:=by rw[k2.1];trivial
    obtain⟨t,lj,p,kf,rfl⟩:=by simpa only[I1,C7]using hx'
    have lu:‖t+p‖≤ e-4*d:=(by simpa[B1,B5]using hx);have l6:‖p‖≤ d:=by simpa[B1,B5]using kg kf
    have l0:‖t‖≤ e-3*d:=by
     have:‖t‖≤‖t+p‖+‖p‖:=by
      calc ‖t‖=‖(t+p)-p‖:=by rw[b3]
       _≤‖t+p‖+‖p‖:=c4 _ _
     linarith
    have kl:t∈h8:=
     B.mpr ⟨(hd t).mpr ⟨lj,by linarith⟩,l0⟩
    exact E6 kl ⟨p,kf,rfl⟩
   have hu:O (A1 (0:G (k+3)) (e-4*d))≤(h8.card:x1)*O j:=by
    calc _≤ O (⋃t∈(h8:A5 (G (k+3))),(λx=>t+x) '' j):=G0 la
     _≤ ∑t∈h8,O ((λx=>t+x) '' j):=N3 h8 _
     _=∑_t∈h8,O j:=E3 rfl λt _=>by
      have hi:(λx=>t+x) '' j=(λx=>(-t)+x) ⁻¹' j:=(by ext y;simp only[C7,J6];exact⟨λ⟨x,hx,kx⟩=>by rw[<-kx];simpa using hx,λhy=>⟨-t+y,hy,by abel⟩⟩);rw[hi,K5]
     _=(h8.card:x1)*O j:=by simp
   have kh:=H6 (x9 (xg _) hq.measure_lt_top.ne) hu;rw[O7 (by linarith:0< e-4*d),K4,J1 (W2 (by linarith) _),K4,d0]at kh;exact kh
  have k9:(h5.card:C)*(O j).toReal≤((e+d)^(k+3)-(e-4*d)^(k+3))*(O (A1 (0:G (k+3)) 1)).toReal:=by
   have l2:(⋃t∈(h5:A5 (G (k+3))),M ((λx=>t+x) '' j))⊆A1 (0:G (k+3)) (e+d) \ A1 (0:G (k+3)) (e-4*d):=by
    intro x hx;obtain⟨t,ll,lm⟩:=by simpa only[I1]using hx
    obtain⟨p,kf,rfl⟩:=A8 lm;have ko:=B.mp ll;have lx:‖t‖≤ e:=((hd t).mp ko.1).2;have lp:e-3*d<‖t‖:=lt_of_not_ge ko.2;have l6:‖p‖≤ d:=by simpa[B1,B5]using kg kf
    refine⟨?_,?_⟩;{rw[B1,B5];exact(T0 _ _).trans (by linarith)}
    . rw[B1,B5,not_le]
      have:‖t‖≤‖t+p‖+‖p‖:=by
       calc ‖t‖=‖(t+p)-p‖:=by rw[b3]
        _≤‖t+p‖+‖p‖:=c4 _ _
      linarith
   have kn:Ke (h5:A5 (G (k+3)))
    (λt=>M ((λx=>t+x) '' j)):=by
    intro t ht t' kt kq
    exact k2.2 t ((hd t).mp (B.mp ht).1).1
     t' ((hd t').mp (B.mp kt).1).1 kq
   have k6:∀t:G (k+3),O (M ((λx=>t+x) '' j))=O j:=(by intro t;rw[B7];have hi:(λx=>t+x) '' M j=(λx=>(-t)+x) ⁻¹' M j:=(by ext y;simp only[C7,J6];exact⟨λ⟨x,hx,kx⟩=>by rw[<-kx];simpa using hx,λhy=>⟨-t+y,hy,by abel⟩⟩);rw[hi,K5,(K6 hq l7).1])
   have hu:(h5.card:x1)*O j≤ O (A1 (0:G (k+3)) (e+d) \ A1 (0:G (k+3)) (e-4*d)):=by
    calc (h5.card:x1)*O j
          = ∑t∈h5,O (M ((λx=>t+x) '' j)):=by simp_rw[k6];simp
     _=O (⋃t∈(h5:A5 (G (k+3))),M ((λx=>t+x) '' j)):=(zw kn (λ_ _=>isOpen_interior.measurableSet)).symm
     _≤ _:=G0 l2
   have hk:A1 (0:G (k+3)) (e-4*d)⊆A1 (0:G (k+3)) (e+d):=X6 (by linarith)
   have kk:O (A1 (0:G (k+3)) (e-4*d))≠⊤:=
    (H8 _ _).measure_lt_top.ne
   have hr:O (A1 (0:G (k+3)) (e+d))≠⊤:=
    (H8 _ _).measure_lt_top.ne
   rw[measure_sdiff hk Metric.isClosed_closedBall.nullMeasurableSet kk]at hu;have kh:=H6 (Vv hr) hu;rw[K4,d0,Zu (G0 hk) hr,O7 (by linarith:0< e+d),O7 (by linarith:0< e-4*d),K4,J1 (W2 (by linarith) _),K4,J1 (W2 (by linarith) _)]at kh;linarith
  have h1:=E9 ka (Qv (ap-am));have h2:=E9 k3 k5.le
  have h3:=E9 k9
   (add_nonneg (a:=ap) (b:=am) G7 G7)
  have lo:(e-4*d)^(k+3)*(O (A1 (0:G (k+3)) 1)).toReal * |ap-am|≤((e+d)^(k+3)-(e-4*d)^(k+3))*(O (A1 (0:G (k+3)) 1)).toReal*(ap+am):=(by nlinarith);nlinarith
 have kc : |ap-am|≤0:=by
  have ld:∀n:D5,
   let e:=(n:C)+6*d
   (1-4*d/e)^(k+3) * |ap-am|≤((1+d/e)^(k+3)-(1-4*d/e)^(k+3))*(ap+am):=by
   intro n e;have hR:5*d< e:=by dsimp only[e];linarith[L0 (α:=C) n]
   have k0:0< e:=(by linarith);have kb:0< e^(k+3):=Zq k0 _;have hb:=ke e hR;have h1:(e-4*d)^(k+3)/e^(k+3)=(1-4*d/e)^(k+3):=(by rw[<-div_pow];congr 1;field_simp[k0.ne']);have h2:(e+d)^(k+3)/e^(k+3)=(1+d/e)^(k+3):=(by rw[<-div_pow];congr 1;field_simp[k0.ne']);have h3:=f5 hb kb.le;have lc:(e-4*d)^(k+3) * |ap-am| / e^(k+3)=(1-4*d/e)^(k+3) * |ap-am|:=(by rw[mul_div_right_comm,h1]);have lb:((e+d)^(k+3)-(e-4*d)^(k+3))*(ap+am)/e^(k+3)=((1+d/e)^(k+3)-(1-4*d/e)^(k+3))*(ap+am):=(by rw[mul_div_right_comm,sub_div,h2,h1]);rw[lc,lb]at h3;exact h3
  have hg:J3 (λn:D5=>(1:C)/((n:C)+6*d)) M8 (𝓝 0):=
   tendsto_const_nhds.div_atTop (T6 M8 (6*d) U7)
  have km:J3 (λn:D5=>(1-4*d/((n:C)+6*d))^(k+3) * |ap-am|)
   M8 (𝓝 |ap-am|):=by
   have h1:J3 (λn:D5=>1-4*d/((n:C)+6*d)) M8 (𝓝 1):=(by have h0:J3 (λn:D5=>4*d/((n:C)+6*d)) M8 (𝓝 0):=(by simpa[zk]using (hg.const_mul (4*d)));simpa using tendsto_const_nhds.sub h0);simpa using (h1.pow (k+3)).mul_const |ap-am|
  have kj:J3 (λn:D5=>
   ((1+d/((n:C)+6*d))^(k+3)-(1-4*d/((n:C)+6*d))^(k+3))*(ap+am))
   M8 (𝓝 0):=by
   have h1:J3 (λn:D5=>1+d/((n:C)+6*d)) M8 (𝓝 1):=(by have h0:J3 (λn:D5=>d/((n:C)+6*d)) M8 (𝓝 0):=(by simpa[zk]using (hg.const_mul d));simpa using tendsto_const_nhds.add h0);have h2:J3 (λn:D5=>1-4*d/((n:C)+6*d)) M8 (𝓝 1):=(by have h0:J3 (λn:D5=>4*d/((n:C)+6*d)) M8 (𝓝 0):=(by simpa[zk]using (hg.const_mul (4*d)));simpa using tendsto_const_nhds.sub h0);have h3:=(h1.pow (k+3)).sub (h2.pow (k+3));simpa using h3.mul_const (ap+am)
  exact z4 km kj (M4 ld)
 exact sub_eq_zero.mp (abs_nonpos_iff.mp kc)
private lemma o7 {n:D5} {FQ:A6 (G (n+1))}
    (h0:(0:G (n+1))∈M (H C (FQ:A5 (G (n+1))))) :
    let e:=H C (FQ:A5 (G (n+1)))
    let h6:(E5 (n+1))->G (n+1):=λg=>
      (InnerProductSpace.toDual C (G (n+1))).symm g.toContinuousLinearMap
    let hOf:(E5 (n+1))->C:=λg=>‖h6 g‖⁻¹
    let h3:(E5 (n+1))->G (n+1):=λg=>‖h6 g‖⁻¹•h6 g
    let m:(E5 (n+1))->A5 (G (n+1)):=λg=>
      {x∈e|∀l∈J FQ,l x≤ g x}
    (∀g∈J FQ,0<‖h6 g‖/\‖h3 g‖=1/\0< hOf g /\
      (∀x:G (n+1),g x=(hOf g)⁻¹ * E1 C (h3 g) x)) /\
    (∀g (o:g∈J FQ),
      let hu:‖h3 g‖=1:=by
        have hw:h6 g≠0:=by
          intro kc
          apply F2 (by omega) (F3.mp o)
          ext x
          have h1:=InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G (n+1))
            (y:=g.toContinuousLinearMap) (x:=x)
          dsimp only[h6]at kc
          change g.toContinuousLinearMap x=0
          rw[<-h1,kc,g0]
        dsimp only[h3]
        rw[C5,W (inv_nonneg.mpr (B8 _)),
          E8 (norm_ne_zero_iff.mpr hw)]
      let d:=K3 (by omega) (h3 g) hu
      0< A2 (d '' e) (hOf g) /\
      (O (m g)).toReal=hOf g*A2 (d '' e) (hOf g)/((n+1:D5):C)) /\
    (O e).toReal=∑g∈J FQ,(O (m g)).toReal:=by
 classical
 intro e h6 hOf h3 m;have k9:C4 e:=FQ.finite_toSet.isCompact_convexHull (𝕜:=C);have l0:K8 C e:=Q7 C _
 have j:∀g∈J FQ,0<‖h6 g‖/\‖h3 g‖=1/\0< hOf g/\(∀x:G (n+1),g x=(hOf g)⁻¹ * E1 C (h3 g) x):=by
  intro g o
  have he:∀x:G (n+1),g x=E1 C (h6 g) x:=λx=>by
   have h1:=InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G (n+1))
    (y:=g.toContinuousLinearMap) (x:=x)
   exact h1.symm
  have kv:h6 g≠0:=(by intro kc;apply F2 (by omega) (F3.mp o);ext x;rw[he x,kc,g0];rfl);have hj:0<‖h6 g‖:=norm_pos_iff.mpr kv;have hu:‖h3 g‖=1:=(by dsimp only[h3];rw[C5,W (inv_nonneg.mpr hj.le),E8 hj.ne']);have hh:0< hOf g:=inv_pos.mpr hj;refine⟨hj,hu,hh,λx=>?_⟩;rw[he x];dsimp only[hOf,h3];rw[inv_inv,J0,H7,<-j1,H0 hj.ne',x5]
 have kq:∀g∈J FQ,C4 (m g):=by
  intro g _
  have lp:O5 {x:G (n+1)|∀l∈J FQ,l x≤ g x}:=by
   have:{x:G (n+1)|∀l∈J FQ,l x≤ g x}=⋂l∈J FQ,{x:G (n+1)|l x≤ g x}:=(by ext x;simp);rw[this]
   exact isClosed_biInter λl _=>
    X2 (Y l)
     (Y g)
  exact k9.inter_right lp
 have lq:∀g∈J FQ,K8 C (m g):=by intro g _ a ha b hb u v hu hv lm;refine⟨l0 ha.1 hb.1 hu hv lm,λl h5=>?_⟩;simp only[B4,X,P];nlinarith[ha.2 l h5,hb.2 l h5]
 have l2:(J FQ).Nonempty:=by
  obtain⟨f,hR⟩:=k9.isBounded.subset_closedBall 0;let hf:G (n+1):=(f+1)•C2 0 (1:C)
  have hc:hf∉e:=by
   intro hx;have kb:‖hf‖≤ f:=by simpa[B1,B5]using hR hx
   have lz:‖hf‖=f+1:=(by dsimp only[hf];have lk:0≤ f:=(by have:=hR (A8 h0);simpa[B1,B5]using this);rw[C5,W (by linarith),xm,Kk,L5]);linarith
  rw[A0 h0]at hc;push Not at hc;obtain⟨g,o,_⟩:=hc;exact⟨g,o⟩
 have k3:e=⋃g∈(J FQ:A5 (E5 (n+1))),m g:=by
  apply Set.Subset.antisymm;{intro x ls;obtain⟨g,o,l1⟩:=(J FQ).exists_max_image (λl=>l x) l2;exact E6 o ⟨ls,l1⟩}
  . intro x hx;obtain⟨g,_,hl⟩:=by simpa only[I1]using hx
    exact hl.1
 have kh:∀g∈J FQ,∀hg∈J FQ,g≠hg->T3 (M (m g)) (M (m hg)):=by
  intro g o hg la kl;rw[D7];intro x lo ld;have ks:T1 (M (m g)∩M (m hg)):=isOpen_interior.inter I0;obtain⟨ε,l3,kd⟩:=H2.mp ks x ⟨lo,ld⟩;have km:∀y∈A7 x ε,(g-hg) y=0:=(by intro y hy;have ⟨hy1,hy2⟩:=kd hy;have l6:=(A8 hy1).2 hg la;have ly:=(A8 hy2).2 g o;simp only[o3];linarith);have lf:∃v:G (n+1),(g-hg) v≠0:=(by by_contra kn;push Not at kn;apply kl;ext v;exact sub_eq_zero.mp (kn v));obtain⟨v,hv⟩:=lf;have lw:0<‖v‖:=norm_pos_iff.mpr λh=>hv (by simp[h])
  let y:G (n+1):=x+(ε / (2*‖v‖))•v;have lh:y∈A7 x ε:=(by rw[A4,B9,G5,C5,W (by positivity)];field_simp[lw.ne'];linarith);have h1:=km x (G8 l3);have h2:=km y lh;simp only[y,B4,X,P,h1,U8]at h2;have l5 : ε / (2*‖v‖)≠0:=(by positivity);exact hv ((mul_eq_zero.mp h2).resolve_left l5)
 have k5:(O e).toReal=∑g∈J FQ,(O (m g)).toReal:=by
  have h1:=V3 (J FQ) m w3
   kq lq kh MeasurableSet.univ
  simp only[Set.inter_univ]at h1;rw[k3,h1,Ql];intro g o;exact(kq g o).measure_lt_top.ne
 have hq:∀g (o:g∈J FQ),
  let hu:‖h3 g‖=1:=(j g o).2.1;let d:=K3 (by omega) (h3 g) hu
  0< A2 (d '' e) (hOf g) /\
  (O (m g)).toReal=hOf g*A2 (d '' e) (hOf g)/((n+1:D5):C):=by
  intro g o hu d;have hj:=(j g o).1;have hh:=(j g o).2.2.1;have hp:=(j g o).2.2.2
  have h4:∀x:G (n+1),(d x) 0=hOf g*g x:=by
   intro x
   have ku:d (h3 g)=C2 0 (1:C):=
    N9 (by omega) (h3 g) hu
   have h1:E1 C (h3 g) x=E1 C (d (h3 g)) (d x):=(d.inner_map_map _ _).symm;have h2:(d x) 0=E1 C (h3 g) x:=(by simp[h1,ku,Q4]);rw[h2,hp x,<-j1,H0 hh.ne',x5]
  have hn:0< A2 (d '' e) (hOf g):=by
   obtain⟨h7,lu,kg,kj⟩:=K7 (by omega) h0 o;let h9:G n:=(A n (d h7)).2
   have hr:h9∈M (D4 (d '' e) (hOf g)):=by
    let h8:=(J FQ).erase g
    have hi:T1 (⋂l∈h8,{x:G (n+1)|l x<1}):=
     P7 λl _=>
      d6 (Y l) A9
    have k4:h7∈⋂l∈h8,{x:G (n+1)|l x<1}:=(by simp only[W5,D1,h8,J5];intro l ⟨kl,h5⟩;exact kj l h5 kl);obtain⟨ρ,lb,ki⟩:=H2.mp hi h7 k4;rw[T5,F5];refine⟨ρ,lb,λy hy=>?_⟩;show (A n).symm (hOf g,y)∈d '' e;refine⟨d.symm ((A n).symm (hOf g,y)),?_,d.apply_symm_apply _⟩;rw[A0 h0];intro l h5;by_cases k8:l=g;{rw[k8];have kr:=h4 (d.symm ((A n).symm (hOf g,y)));rw[d.apply_symm_apply,Z]at kr;have:g (d.symm ((A n).symm (hOf g,y)))=1:=(by have:=e7 hh.ne' (kr.symm.trans (L5 (hOf g)).symm);exact this);linarith}
    . have kt:d.symm ((A n).symm (hOf g,y))∈A7 h7 ρ:=by
       rw[A4,B9];have kk:d h7=(A n).symm (hOf g,h9):=by apply(A n).injective;rw[D];apply E0;{rw[A3,h4 h7,kg,L5]};{rfl}
       have k2:‖d.symm ((A n).symm (hOf g,y))-h7‖=‖y-h9‖:=by
        calc _=‖d (d.symm ((A n).symm (hOf g,y))-h7)‖:=(d.norm_map _).symm
         _=‖(A n).symm (hOf g,y)-(A n).symm (hOf g,h9)‖:=by rw[E7,d.apply_symm_apply,kk]
         _=‖(A n).symm (0,y-h9)‖:=by
          rw[<-E7];congr 2;apply E0 <;> simp
         _=‖y-h9‖:=by
          rw[C0,C0,J8,Z,x3,Qa js,U8];congr 1
       rw[k2];simpa[A4,B9]using hy
      have hd:=ki kt;simp only[W5,D1,h8,J5]at hd;exact(hd l ⟨k8,h5⟩).le
   exact C1
    (F1 (k9.image d.continuous) (hOf g)) ⟨h9,hr⟩
  have hz:O (m g)=O (d '' m g):=(by have l4:d '' m g=d.symm ⁻¹' m g:=(by ext y;simp only[C7,J6];exact⟨λ⟨x,hx,lx⟩=>by rw[<-lx,d.symm_apply_apply];exact hx,λhy=>⟨d.symm y,hy,d.apply_symm_apply y⟩⟩);rw[l4];exact(d.symm.measurePreserving.measure_preimage_emb d.symm.toHomeomorph.measurableEmbedding _).symm)
  have kf:∀x∈d '' m g,x 0∈D8 0 (hOf g):=by
   rintro _ ⟨x,hl,rfl⟩;rw[h4 x];refine⟨?_,?_⟩
   .
    have ll:0≤ g x:=by
     by_cases kz:x=0;{simp[kz]}
     . obtain⟨f,hR⟩:=k9.isBounded.subset_closedBall 0;have lg:0<‖x‖:=norm_pos_iff.mpr kz;let t:C:=(f+1)/‖x‖;have k6:0< t:=(by have lk:0≤ f:=(by have:=hR (A8 h0);simpa[B1,B5]using this);positivity)
       have hc:t•x∉e:=by
        intro l9;have kb:‖t•x‖≤ f:=by simpa[B1,B5]using hR l9
        rw[C5,W k6.le]at kb;dsimp only[t]at kb;rw[N2 _ lg.ne']at kb;linarith
       rw[A0 h0]at hc;push Not at hc;obtain⟨l,h5,li⟩:=hc;rw[X,P]at li;have lc:0< l x:=by nlinarith
       linarith[hl.2 l h5]
    exact S2 hh.le ll
   {have l6:g x≤1:=(A0 h0 x).mp hl.1 g o;nlinarith}
  have k0:∀t∈N5 0 (hOf g),D4 (d '' m g) t=(t/hOf g)•D4 (d '' e) (hOf g):=by
   intro t ⟨k6,lr⟩;have ka:0< t/hOf g:=M3 k6 hh;have p0:t/hOf g≤1:=(Y3 hh).mpr lr.le;ext y;simp only[D4,D1,Jc,C7];constructor;{rintro⟨x,hl,ky⟩;let c:C:=t/hOf g;have l7:g x=c:=(by have h1:=h4 x;rw[ky,Z]at h1;dsimp only[c];exact eq_div_of_mul_eq hh.ne' (by linarith[h1]));let x':G (n+1):=c⁻¹•x;have ho:x'∈e:=(by rw[A0 h0];intro l h5;simp only[x',X,P];have hc0':0< c:=ka;rw[g5 hc0',L5,<-l7];exact hl.2 l h5);refine⟨c⁻¹•y,⟨x',ho,?_⟩,by rw[F8,H0 ka.ne',H4]⟩;dsimp only[x'];rw[X,ky,<-X];congr 1;apply E0;{simp only[Q8,P,c];field_simp[k6.ne',hh.ne']};{rfl}}
   . rintro⟨w,⟨x',ho,kp⟩,rfl⟩;let c:C:=t/hOf g;have kx:g x'=1:=(by have h1:=h4 x';rw[kp,Z]at h1;exact e7 hh.ne' (h1.symm.trans (L5 (hOf g)).symm));refine⟨c•x',⟨?_,λl h5=>?_⟩,?_⟩
     . have:c•x'=(1-c)•(0:G (n+1))+c•x':=by module
       rw[this];exact l0 (A8 h0) ho (by linarith) ka.le (by ring)
     {simp only[X,P,kx,L5];simpa[L5]using E4 ((A0 h0 x').mp ho l h5) ka.le};{rw[X,kp,<-X];congr 1;apply E0;{simp only[Q8,P,c];field_simp[hh.ne']};{rfl}}
  have ke:(O (d '' m g)).toReal=hOf g*A2 (d '' e) (hOf g)/((n+1:D5):C):=by
   rw[W7 ((kq g o).image d.continuous) hh.le kf]
   have ko:∫ t in (0:C)..hOf g,A2 (d '' m g) t=∫ t in (0:C)..hOf g,(t/hOf g)^n*A2 (d '' e) (hOf g):=by
    refine intervalIntegral.integral_congr_ae ?_
    have lv:∀ᵐ t ∂O,t≠0/\t≠hOf g:=by
     have kw:O ({0,hOf g}:A5 C)=0:=(Jb _).measure_zero O
     filter_upwards [compl_mem_ae_iff.mpr kw] with t ht;exact⟨λh=>ht (Or.inl h),λh=>ht (Or.inr h)⟩
    filter_upwards [lv] with t ⟨htne0,htneh⟩ htI;rw[Ji hh.le]at htI;have k7:t∈N5 0 (hOf g):=⟨htI.1,G1 htI.2 htneh⟩;have hk:0≤ t/hOf g:=O0 k7.1.le hh.le;dsimp only[A2];rw[k0 t k7,P5 _ hk,C9,K4,J1 (W2 hk n)]
   rw[ko,intervalIntegral.integral_mul_const]
   have k1:∫ t in (0:C)..hOf g,(t/hOf g)^n=hOf g/((n+1:D5):C):=by
    have ln:(λt:C=>(t/hOf g)^n)=λt=>(hOf g^n)⁻¹ * t^n:=by funext t;rw[div_pow,div_eq_inv_mul]
    rw[ln,intervalIntegral.integral_const_mul,integral_pow,Qa (e8 n),N0];have l8:hOf g^(n+1)=hOf g^n*hOf g:=pow_succ (hOf g) n;have lj:hOf g^n≠0:=vj n hh.ne';rw[l8];push_cast;field_simp[lj]
   rw[k1];ring
  refine⟨hn,?_⟩;rw[hz,ke]
 exact⟨j,hq,k5⟩
private lemma xp {n:D5} (hn:1≤ n)
    {FQ:A6 (G (n+1))}
    (h0:(0:G (n+1))∈M (H C (FQ:A5 (G (n+1)))))
    (l6:∀(v:G (n+1)) (hv:‖v‖=1),
      let Q':=(K3 (by omega) v hv) '' H C (FQ:A5 (G (n+1)))
      A2 Q' (sSup ((λy:G (n+1)=>y 0) '' Q')) =
        A2 Q' (sInf ((λy:G (n+1)=>y 0) '' Q'))) :
    let e:=H C (FQ:A5 (G (n+1)))
    let hi:(E5 (n+1))->G (n+1):=λg=>
      (InnerProductSpace.toDual C (G (n+1))).symm g.toContinuousLinearMap
    let hOf:(E5 (n+1))->C:=λg=>‖hi g‖⁻¹
    let l:(E5 (n+1))->G (n+1):=λg=>‖hi g‖⁻¹•hi g
    let j:(E5 (n+1))->C:=λg=>
      sSup ((λx:G (n+1)=>E1 C (-l g) x) '' e)
    let m:(E5 (n+1))->(E5 (n+1)):=λg=>
      (j g)⁻¹•(x2 C (-l g)).toLinearMap
    (∀g∈J FQ,0< j g/\(∀x∈e,E1 C (-l g) x≤ j g)) /\
    (∀g∈J FQ,
      m g∈J FQ/\m (m g)=g/\hOf (m g)=j g /\
      (∀(hu:‖l g‖=1) (kt:‖l (m g)‖=1),
        A2 ((K3 (by omega) (l (m g)) kt) '' e) (hOf (m g)) =
          A2 ((K3 (by omega) (l g) hu) '' e) (hOf g))):=by
 classical
 intro e hi hOf l j m;have l2:C4 e:=FQ.finite_toSet.isCompact_convexHull (𝕜:=C);have l4:(M e).Nonempty:=⟨0,h0⟩;obtain⟨h7,k3,_⟩:=o7 h0
 have hd:∀g (h6:g∈J FQ),
  let d:=K3 (by omega) (l g) (h7 g h6).2.1
  sSup ((λy:G (n+1)=>y 0) '' (d '' e))=hOf g /\
  sInf ((λy:G (n+1)=>y 0) '' (d '' e)) = -j g /\
  0< j g /\
  (∀x∈e,E1 C (-l g) x≤ j g):=by
  intro g h6 d;have hu:=(h7 g h6).2.1;have hh:=(h7 g h6).2.2.1;have ka:=(h7 g h6).2.2.2;have hp:∀x:G (n+1),(d x) 0=E1 C (l g) x:=(by intro x;have k1:d (l g)=C2 0 (1:C):=N9 (by omega) (l g) hu;have h1:E1 C (l g) x=E1 C (d (l g)) (d x):=(d.inner_map_map _ _).symm;simp[h1,k1,Q4]);have hb:(λy:G (n+1)=>y 0) '' (d '' e)=(λx:G (n+1)=>E1 C (l g) x) '' e:=by ext t;simp only[C7];exact⟨λ⟨_,⟨x,hx,rfl⟩,ht⟩=>⟨x,hx,by rwa[<-hp x]⟩,λ⟨x,hx,ht⟩=>⟨d x,⟨x,hx,rfl⟩,by rwa[hp x]⟩⟩
  have he:C4 ((λx:G (n+1)=>E1 C (l g) x) '' e):=
   l2.image (x2 C (l g)).continuous
  have hg:C4 ((λx:G (n+1)=>E1 C (-l g) x) '' e):=
   l2.image (x2 C (-l g)).continuous
  have h9:sSup ((λy:G (n+1)=>y 0) '' (d '' e))=hOf g:=(by rw[hb];apply M1;{apply csSup_le ((l4.mono A8).image _);rintro _ ⟨x,hx,rfl⟩;have ky:g x≤1:=(A0 h0 x).mp hx g h6;rw[ka x,g5 hh,L5]at ky;exact ky};{obtain⟨h4,kz,km,_⟩:=K7 (by omega) h0 h6;have l5:E1 C (l g) h4=hOf g:=(by have:=ka h4;rw[km]at this;have h1:=C3 (λt=>hOf g*t) this;rw[L5,<-j1,H0 hh.ne',x5]at h1;exact h1.symm);exact m4 he.bddAbove ⟨h4,kz,l5⟩})
  have hf:sInf ((λy:G (n+1)=>y 0) '' (d '' e)) = -j g:=by
   rw[hb];have ki:(λx:G (n+1)=>E1 C (-l g) x) '' e=(λt=>-t) '' ((λx:G (n+1)=>E1 C (l g) x) '' e):=(by ext t;simp only[C7];exact⟨λ⟨x,hx,h⟩=>⟨E1 C (l g) x,⟨x,hx,rfl⟩,by simpa[inner_neg_left]using h⟩,λ⟨_,⟨x,hx,rfl⟩,h⟩=>⟨x,hx,by simpa[inner_neg_left]using h⟩⟩);change sInf ((λx:G (n+1)=>E1 C (l g) x) '' e) = -(sSup ((λx:G (n+1)=>E1 C (-l g) x) '' e));rw[ki]
   have kk:((λx:G (n+1)=>E1 C (l g) x) '' e).Nonempty:=
    (l4.mono A8).image _
   apply M1
   . have h1:sSup ((λt=>-t) '' ((λx:G (n+1)=>E1 C (l g) x) '' e))≤ -(sInf ((λx:G (n+1)=>E1 C (l g) x) '' e)):=by
      apply csSup_le (kk.image _);rintro _ ⟨t,ht,rfl⟩;exact neg_le_neg (csInf_le he.bddBelow ht)
     linarith
   . apply le_csInf kk;intro t ht
     have h1 : -t≤ sSup ((λs=>-s) '' ((λx:G (n+1)=>E1 C (l g) x) '' e)):=
      m4 (he.image U6).bddAbove ⟨t,ht,rfl⟩
     linarith
  have o:0< j g:=by
   obtain⟨r,hr,l0⟩:=H2.mp I0 0 h0
   have l7:(r/2)•(-l g)∈e:=A8 (l0 (by
    rw[A4,B5,C5,i3,W (by positivity),hu,L5];linarith))
   have l3:=m4 hg.bddAbove ⟨(r/2)•(-l g),l7,rfl⟩;dsimp only at l3;rw[F6,G2,i3,hu,one_pow,L5]at l3;linarith
  exact⟨h9,hf,o,λx hx=>m4 hg.bddAbove ⟨x,hx,rfl⟩⟩
 refine⟨λg h6=>⟨(hd g h6).2.2.1,(hd g h6).2.2.2⟩,?_⟩;intro g h6;obtain⟨h9,hf,o,hw⟩:=hd g h6;have hu:=(h7 g h6).2.1;let d:=K3 (by omega) (l g) hu;have hp:∀x:G (n+1),(d x) 0=E1 C (l g) x:=(by intro x;have k1:d (l g)=C2 0 (1:C):=N9 (by omega) (l g) hu;have h1:E1 C (l g) x=E1 C (d (l g)) (d x):=(d.inner_map_map _ _).symm;simp[h1,k1,Q4]);have la:0< A2 (d '' e) (hOf g):=(k3 g h6).1;have k7:A2 (d '' e) (-j g)=A2 (d '' e) (hOf g):=by rw[<-h9,<-hf];exact(l6 (l g) hu).symm
 have kg:m g∈J FQ:=by
  rw[F3];refine⟨λv hv=>?_,?_⟩;{simp only[m,C8,Q3,i7,P];rw[g5 o,L5];exact hw v (b9 C _ (T9.mpr hv))}
  . by_contra ko;let f:=B6 C {v:G (n+1)|v∈FQ/\m g v=1};obtain⟨η,kw,kd⟩:=X9 f ko;have hslice_pos':0< O (D4 (d '' e) (-j g)):=(by have hpos':0<(O (D4 (d '' e) (-j g))).toReal:=(by change 0< A2 (d '' e) (-j g);linarith);exact pos_iff_ne_zero.mpr (λh0'=>by simp[h0']at hpos'));have k5:(D4 (d '' e) (-j g)).Nonempty:=(by by_contra lb;rw[O3.mp lb,measure_empty]at hslice_pos';exact xc _ hslice_pos');obtain⟨h5,kl⟩:=k5
    have ho:∀z∈D4 (d '' e) (-j g),d.symm ((A n).symm (-j g,z))∈f:=by
     intro z hz;have hq:d.symm ((A n).symm (-j g,z))∈e:=(by obtain⟨x,hq,ku⟩:=hz;have:d.symm ((A n).symm (-j g,z))=x:=(by rw[<-ku,d.symm_apply_apply]);rwa[this]);have h1:m g (d.symm ((A n).symm (-j g,z)))=1:=by simp only[m,C8,Q3,i7,P,inner_neg_left];have kx:=hp (d.symm ((A n).symm (-j g,z)));rw[d.apply_symm_apply,Z]at kx;rw[<-kx,I5,E8 o.ne']
     exact T8 _
      (R2 (λv hv=>by
       simp only[m,C8,Q3,i7,P];rw[g5 o,L5];exact hw v (b9 C _ (T9.mpr hv))) hq h1)
    let h8:G n →ₗ[C] G (n+1):=
     (A n).symm.toLinearMap.comp (xy C C (G n))
    let hk:E5 n:=η.comp (d.symm.toLinearMap.comp h8)
    have kp:hk≠0:=by
     intro l1;apply kw;ext x;let h4:=d.symm ((A n).symm (-j g,h5));let c:C:=(d x) 0/(-j g);let y:G n:=(A n (d (x-c•h4))).2;have ks:(d (x-c•h4)) 0=0:=by dsimp only[h4];rw[E7,X,Qf,g7,P,d.apply_symm_apply,Z];have kk : -j g≠0:=neg_ne_zero.mpr o.ne';dsimp only[c];rw[N2 _ kk,T4]
     have kq:x=c•h4+d.symm (h8 y):=by
      have h1:d (x-c•h4)=h8 y:=by apply(A n).injective;apply E0;{change (d (x-c•h4)) 0=(h8 y) 0;rw[ks];exact(Z 0 y).symm};{change y=(A n ((A n).symm (0,y))).2;rw[D]}
      have h2:x-c•h4=d.symm (h8 y):=
       d.injective (by rw[d.apply_symm_apply];exact h1)
      exact eq_add_of_sub_eq' h2
     rw[kq,B4,X,kd h4 (ho h5 kl),Z2,U8];have h2:hk y=0:=by rw[l1];rfl
     exact h2
    have kn:U hk≠⊤:=by
     intro l8;apply kp;ext y;have:y∈U hk:=by rw[l8];trivial
     exact this
    have ke:D4 (d '' e) (-j g)⊆(λy=>h5+y) '' (U hk:A5 (G n)):=by
     intro z hz;refine⟨z-h5,?_,by abel⟩;change η (d.symm (h8 (z-h5)))=0
     have l9:h8 (z-h5)=(A n).symm (-j g,z)-(A n).symm (-j g,h5):=by
      change (A n).symm (0,z-h5)=_;rw[<-E7];congr 1;apply E0 <;> simp
     rw[l9,E7,E7,kd _ (ho z hz),kd _ (ho h5 kl),T4]
    have k4:O (D4 (d '' e) (-j g))=0:=(by refine L6 ke ?_;have kb:(λy=>h5+y) '' (U hk:A5 (G n))=(λy=>(-h5)+y) ⁻¹' (U hk:A5 (G n)):=(by ext y;simp only[C7,J6];exact⟨λ⟨a,ha,h⟩=>by rw[<-h];simpa using ha,λhy=>⟨-h5+y,hy,by abel⟩⟩);rw[kb,K5];exact O8 O (U hk) kn);exact hslice_pos'.ne' k4
 have k8:hi (m g)=(j g)⁻¹•(-l g):=by
  apply(InnerProductSpace.toDual C (G (n+1))).injective;ext x;have h1:=InnerProductSpace.toDual_apply_apply (𝕜:=C) (x:=hi (m g)) (y:=x);have h2:=InnerProductSpace.toDual_apply_apply (𝕜:=C) (x:=(j g)⁻¹•(-l g)) (y:=x)
  have h3:=InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G (n+1))
   (y:=(m g).toContinuousLinearMap) (x:=x)
  rw[h1,h2];dsimp only[hi];rw[h3];simp[m,J0]
 have hj:‖hi (m g)‖=(j g)⁻¹:=(by rw[k8,C5,i3,W (inv_nonneg.mpr o.le),hu,L5]);have k6:hOf (m g)=j g:=(by dsimp only[hOf];rw[hj,inv_inv]);have hl:l (m g) = -l g:=by dsimp only[l];rw[hj,k8,inv_inv,F8,H0 o.ne',H4]
 have k9:j (m g)=hOf g:=by
  dsimp only[j]
  simp_rw[hl,I5];have hb:(λx:G (n+1)=>E1 C (l g) x) '' e=(λy:G (n+1)=>y 0) '' (d '' e):=(by ext t;simp only[C7];exact⟨λ⟨x,hx,ht⟩=>⟨d x,⟨x,hx,rfl⟩,by rwa[hp x]⟩,λ⟨_,⟨x,hx,rfl⟩,ht⟩=>⟨x,hx,by rwa[<-hp x]⟩⟩);rw[hb,h9]
 have kc:m (m g)=g:=(by ext x;simp only[m,C8,Q3,i7,P,hl,I5,k9];exact((h7 g h6).2.2.2 x).symm);refine⟨kg,kc,k6,?_⟩;intro lc kt;rw[k6];let kj:=K3 (by omega) (l (m g)) kt
 let kv:G (n+1) ≃ₗᵢ[C] G (n+1):=
  { toFun:=λx=>-x
    invFun:=λx=>-x
    left_inv:=I5
    right_inv:=I5
    map_add':=neg_add
    map_smul':=λr x=>by simp
    norm_map':=i3 }
 let k0:G (n+1) ≃ₗᵢ[C] G (n+1):=d.trans kv;have hc:∀x:G (n+1),k0 x = -(d x):=(λ_=>rfl);have kf:kj (-l g)=C2 0 (1:C):=(by rw[<-hl];exact N9 (by omega) _ _);have kr:k0 (-l g)=C2 0 (1:C):=(by rw[hc,G4,I5];exact N9 (by omega) (l g) hu);rw[jn kj k0 kf kr e (j g)]
 have k2:D4 (k0 '' e) (j g)=(λz=>-z) '' D4 (d '' e) (-j g):=by
  ext z;simp only[D4,D1,C7,hc];constructor;{rintro⟨x,hq,hx⟩;refine⟨-z,⟨x,hq,?_⟩,I5 z⟩;have h1:=C3 (λv=>-v) hx;rw[I5,<-G4]at h1;simpa using h1}
  . rintro⟨w,⟨x,hq,ku⟩,rfl⟩;refine⟨x,hq,?_⟩;rw[ku,<-G4];congr 1;apply E0 <;> simp
 have kh:O ((λz:G n=>-z) '' D4 (d '' e) (-j g))=O (D4 (d '' e) (-j g)):=(by have kb:(λz:G n=>-z) '' D4 (d '' e) (-j g)=(λz=>-z) ⁻¹' D4 (d '' e) (-j g):=(by ext z;simp only[C7,J6];exact⟨λ⟨a,ha,h⟩=>by rw[<-h,I5];exact ha,λhz=>⟨-z,hz,I5 z⟩⟩);rw[kb,m2]);dsimp only[A2];rw[k2,kh];exact k7
private lemma g1 {n:D5} (hn:1≤ n)
    {FQ:A6 (G (n+1))}
    (h0:(0:G (n+1))∈M (H C (FQ:A5 (G (n+1)))))
    (p0:∀(v:G (n+1)) (hv:‖v‖=1),
      let Q':=(K3 (by omega) v hv) '' H C (FQ:A5 (G (n+1)))
      A2 Q' (sSup ((λy:G (n+1)=>y 0) '' Q')) =
        A2 Q' (sInf ((λy:G (n+1)=>y 0) '' Q'))) :
    ∃c:G (n+1),∀y:G (n+1),
      y∈H C (FQ:A5 (G (n+1))) ↔
        (2:C)•c-y∈H C (FQ:A5 (G (n+1))):=by
 classical
 let d:=H C (FQ:A5 (G (n+1)));have hg:C4 d:=FQ.finite_toSet.isCompact_convexHull (𝕜:=C);have kc:K8 C d:=Q7 C _;have kp:(M d).Nonempty:=⟨0,h0⟩;obtain⟨h8,hw,kj⟩:=o7 h0;obtain⟨hd,k1⟩:=xp hn h0 p0
 let kv:(E5 (n+1))->G (n+1):=λl=>
  (InnerProductSpace.toDual C (G (n+1))).symm l.toContinuousLinearMap
 let hOf:(E5 (n+1))->C:=(λl=>‖kv l‖⁻¹);let ko:(E5 (n+1))->G (n+1):=(λl=>‖kv l‖⁻¹•kv l)
 let k4:(E5 (n+1))->A5 (G (n+1)):=λl=>
  {x∈d|∀ν∈J FQ,ν x≤ l x}
 let h5:(E5 (n+1))->C:=λl=>
  sSup ((λx:G (n+1)=>E1 C (-ko l) x) '' d)
 let hi:(E5 (n+1))->(E5 (n+1)):=λl=>
  (h5 l)⁻¹•(x2 C (-ko l)).toLinearMap
 let h9:(E5 (n+1))->C:=λl=>
  if o:l∈J FQ then
   A2 ((K3 (by omega) (ko l) (h8 l o).2.1) '' d) (hOf l)
  else 0
 have k2:∀l (o:l∈J FQ),h9 l=A2 ((K3 (by omega) (ko l) (h8 l o).2.1) '' d) (hOf l):=
  λl o=>x6 o
 have h7:∀l (o:l∈J FQ),hi l∈J FQ/\hi (hi l)=l/\hOf (hi l)=h5 l/\h9 (hi l)=h9 l:=(by intro l o;obtain⟨k9,ly,kz,ky⟩:=k1 l o;refine⟨k9,ly,kz,?_⟩;rw[k2 (hi l) k9,k2 l o];exact ky (h8 l o).2.1 (h8 (hi l) k9).2.1);set VQ:=(O d).toReal;set h6:=(O (m9 d ((λx=>-x) '' d))).toReal;have hq:0< VQ:=C1 hg kp
 have k0:0< h6:=by
  have k6:(M ((λx=>-x) '' d)).Nonempty:=
   ⟨0,by
    have hc:T1 ((λx=>-x) '' M d):=
     (S4 _).isOpenMap _ I0
    exact K1 (V7 A8) hc ⟨0,h0,neg_zero⟩⟩
  have l4:C4 (m9 d ((λx=>-x) '' d)):=by rw[c6];exact(b4 hg (hg.image U6)).image (vi _)
  have kx:(M (m9 d ((λx=>-x) '' d))).Nonempty:=by
   rw[c6];obtain⟨x,hx⟩:=Z8 kp k6
   have hc:T1 ((λz:G (n+1)=>(2:C)⁻¹•z) '' M (Q6 d ((λx=>-x) '' d))):=
    (jk (2:C)⁻¹ (by norm_num)).isOpenMap _ I0
   exact⟨(2:C)⁻¹•x,K1 (V7 A8) hc ⟨x,hx,rfl⟩⟩
  exact C1 l4 kx
 have he:∑l∈J FQ,hOf l*h9 l/((n+1:D5):C)=VQ:=by
  rw[kj];refine E3 rfl λl o=>?_
  rw[k2 l o];exact(hw l o).2.symm
 have ka:∑l∈J FQ,h5 l*h9 l=((n+1:D5):C)*VQ:=by
  have p1:∑l∈J FQ,h5 l*h9 l=∑l∈J FQ,hOf l*h9 l:=by
   refine Finset.sum_bij (λl _=>hi l) (λl o=>(h7 l o).1)
    (λl9 kt lb l8 pb=>by
     have:=C3 hi pb;rwa[(h7 l9 kt).2.1,(h7 lb l8).2.1]at this)
    (λl o=>⟨hi l,(h7 l o).1,(h7 l o).2.1⟩)
    (λl o=>by rw[(h7 l o).2.2.1,(h7 l o).2.2.2])
  rw[p1];have h1:=C3 (λt=>((n+1:D5):C)*t) he;rw[Ku]at h1;have p8:((n+1:D5):C)≠0:=j5.mpr (e8 n)
  have h2:∑l∈J FQ,((n+1:D5):C)*(hOf l*h9 l/((n+1:D5):C))=∑l∈J FQ,hOf l*h9 l:=
   E3 rfl λl _=>by field_simp[p8]
  linarith
 let m:D5:=n+1
 let g:C->C:=λw=>
  ((1-w)*VQ^(1/(m:C))+2*w * h6^(1/(m:C)))^m
 let f:C->C:=λw=>
  ∑l∈J FQ,(1+w*(h5 l/hOf l))^m*(hOf l*h9 l/(m:C))
 have l6:∀w:C,0< w->w<1->g w≤ f w:=by
  intro w k5 pf;let hf:A5 (G (n+1)):=(1-w)•d;let hj:A5 (G (n+1)):=w•Q6 d ((λx=>-x) '' d);have hl:0<1-w:=by linarith
  have ln:C4 hf:=hg.image (vi _);have lj:K8 C hf:=kc.smul _
  have lg:(M hf).Nonempty:=by
   have hc:T1 ((1-w)•M d):=
    (jk (1-w) hl.ne').isOpenMap _ I0
   exact⟨0,K1 (V7 A8) hc ⟨0,h0,Z2 _⟩⟩
  have l1:C4 ((λx=>-x) '' d):=hg.image U6;have l7:K8 C ((λx=>-x) '' d):=by rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv p9;exact⟨u•a+v•b,kc ha hb hu hv p9,by module⟩
  have k6:(M ((λx=>-x) '' d)).Nonempty:=by
   have hc:T1 ((λx=>-x) '' M d):=
    (S4 _).isOpenMap _ I0
   exact⟨0,K1 (V7 A8) hc ⟨0,h0,neg_zero⟩⟩
  have ld:C4 hj:=(b4 hg l1).image (vi _);have lc:K8 C hj:=(z8 kc l7).smul _
  have lm:(M hj).Nonempty:=by
   obtain⟨x,hx⟩:=Z8 kp k6
   have hc:T1 (w•M (Q6 d ((λx=>-x) '' d))):=
    (jk w k5.ne').isOpenMap _ I0
   exact⟨w•x,K1 (V7 A8) hc ⟨x,hx,rfl⟩⟩
  have lr:=n8 m (by omega) hf hj ln lj lg ld lc lm;have li:(O hf).toReal^(1/(m:C))=(1-w)*VQ^(1/(m:C)):=(by have ke:O hf=X3 ((1-w)^m)*O d:=(by dsimp only[hf];rw[P5 _ hl.le,C9,e4 hl.le]);rw[ke,K4,J1 (W2 hl.le m),Vg (W2 hl.le m) G7,<-X4 (1-w),<-Z7 hl.le];have ho:(m:C)≠0:=j5.mpr (e8 n);rw[mul_one_div_cancel ho,n3]);have la:(O hj).toReal^(1/(m:C))=2*w * h6^(1/(m:C)):=(by have ke:O hj=X3 (w^m)*O (Q6 d ((λx=>-x) '' d)):=(by dsimp only[hj];rw[P5 _ k5.le,C9,e4 k5.le]);rw[ke,K4,J1 (W2 k5.le m),a7,<-j1,<-zf,Vg (W2 (by positivity) m) G7,<-X4 (w*2),<-Z7 (by positivity)];have ho:(m:C)≠0:=j5.mpr (e8 n);rw[mul_one_div_cancel ho,n3,Zd w 2]);rw[li,la]at lr
  have lx:Q6 hf hj⊆⋃l∈(J FQ:A5 (E5 (n+1))),(1+w*(h5 l/hOf l))•k4 l:=by
   rintro x ⟨_,⟨k8,lo,rfl⟩,_,⟨_,⟨k7,lf,_,⟨hp,lk,rfl⟩,rfl⟩,rfl⟩,rfl⟩;have lw:(1-w)•k8+w•k7∈d:=kc lo lf hl.le k5.le (by ring);have pe:(1-w)•k8+w•(k7 + -hp)=((1-w)•k8+w•k7)+w•(-hp):=by module
   let z:=(1-w)•k8+w•(k7 + -hp);have l2:(J FQ).Nonempty:=by by_contra lu;rw[U5]at lu;rw[lu,Finset.sum_empty]at he;linarith
   have kw:∀l∈J FQ,l z≤1+w*(h5 l/hOf l):=by
    intro l o;dsimp only[z];rw[pe,B4,X,P];have h1:l ((1-w)•k8+w•k7)≤1:=(A0 h0 _).mp lw l o
    have h2:l (-hp)≤ h5 l/hOf l:=by
     rw[(h8 l o).2.2.2 (-hp),inner_neg_right,<-inner_neg_left,div_eq_inv_mul]
     exact E4 ((hd l o).2 hp lk)
      (inv_nonneg.mpr (h8 l o).2.2.1.le)
    nlinarith
   by_cases lq:z=0;{obtain⟨l,o⟩:=l2;refine E6 o ⟨0,⟨A8 h0,λν _=>by simp⟩,?_⟩;change (1+w*(h5 l/hOf l))•(0:G (n+1))=z;rw[Z2];exact lq.symm}
   . obtain⟨l,o,kf⟩:=(J FQ).exists_max_image (λν=>ν z) l2
     have p5:0< l z:=by
      obtain⟨e,hR⟩:=hg.isBounded.subset_closedBall 0;have pa:0<‖z‖:=norm_pos_iff.mpr lq;have pg:0≤ e:=(by have:=hR (A8 h0);simpa[B1,B5]using this);let t:C:=(e+1)/‖z‖;have p6:0< t:=by positivity
      have ki:t•z∉d:=by
       intro k9;have l3:‖t•z‖≤ e:=by simpa[B1,B5]using hR k9
       rw[C5,W p6.le]at l3;dsimp only[t]at l3;rw[N2 _ pa.ne']at l3;linarith
      rw[A0 h0]at ki;push Not at ki;obtain⟨ν,kb,ku⟩:=ki;rw[X,P]at ku;have p4:0< ν z:=by nlinarith
      linarith[kf ν kb]
     let c:C:=1+w*(h5 l/hOf l);have k3:0< c:=(by have:=(hd l o).1;have:=(h8 l o).2.2.1;dsimp only[c];positivity);refine E6 o ⟨c⁻¹•z,⟨?_,λν kb=>?_⟩,?_⟩;{rw[A0 h0];intro ν kb;simp only[X,P];rw[g5 k3,L5];exact(kf ν kb).trans (kw l o)};{simp only[X,P];exact E4 (kf ν kb) (inv_nonneg.mpr k3.le)};{show c•(c⁻¹•z)=z;rw[F8,H0 k3.ne',H4]}
  have ks:O (Q6 hf hj)≤ ∑l∈J FQ,X3 ((1+w*(h5 l/hOf l))^m)*O (k4 l):=by
   calc O (Q6 hf hj)
         ≤ O (⋃l∈(J FQ:A5 (E5 (n+1))),(1+w*(h5 l/hOf l))•k4 l):=G0 lx
    _≤ ∑l∈J FQ,O ((1+w*(h5 l/hOf l))•k4 l):=N3 _ _
    _=∑l∈J FQ,
     X3 ((1+w*(h5 l/hOf l))^m)*O (k4 l):=
     E3 rfl λl o=>by
      have kn:0≤1+w*(h5 l/hOf l):=(by have:=(hd l o).1;have:=(h8 l o).2.2.1;positivity);rw[P5 _ kn,C9,e4 kn]
  have kd:(∑l∈J FQ,X3 ((1+w*(h5 l/hOf l))^m)*O (k4 l))≠⊤:=by
   rw[ENNReal.sum_ne_top];intro l o
   exact x9 xr
    (M6 (G0 (λ_ h=>h.1)) hg.measure_lt_top).ne
  have l5:=H6 kd ks;rw[Ql (λl o=>x9 xr (M6 (G0 (λ_ h=>h.1)) hg.measure_lt_top).ne)]at l5
  have kq:(∑l∈J FQ,(X3 ((1+w*(h5 l/hOf l))^m)*O (k4 l)).toReal)=f w:=by
   refine E3 rfl λl o=>?_
   have kn:0≤1+w*(h5 l/hOf l):=(by have:=(hd l o).1;have:=(h8 l o).2.2.1;positivity);rw[K4,J1 (W2 kn m),(hw l o).2,k2 l o]
  rw[kq]at l5;exact lr.trans l5
 have pd:g 0=VQ:=(by dsimp only[g];rw[N0,x5,L7,Qc,I4,<-X4,<-Z7 hq.le,z5 (j5.mpr (e8 n)),n3]);have pc:f 0=VQ:=by dsimp only[f];simpa[m]using he
 have km:W3 g
  ((m:C)*(VQ^(1/(m:C)))^n*(2*h6^(1/(m:C))-VQ^(1/(m:C)))) 0:=by
  have lz:W3 (λw:C=>(1-w)*VQ^(1/(m:C))+2*w * h6^(1/(m:C)))
   (2*h6^(1/(m:C))-VQ^(1/(m:C))) 0:=by
   have h1:W3 (λw:C=>(1-w)*VQ^(1/(m:C))) (-VQ^(1/(m:C))) 0:=by simpa using ((hasDerivAt_const (0:C) (1:C)).sub (hasDerivAt_id (0:C))).mul_const (VQ^(1/(m:C)))
   have h2:W3 (λw:C=>2*w * h6^(1/(m:C))) (2*h6^(1/(m:C))) 0:=by
    have:(λw:C=>2*w * h6^(1/(m:C)))=λw=>w*(2*h6^(1/(m:C))):=by funext w;ring
    rw[this];simpa using (hasDerivAt_id (0:C)).mul_const (2*h6^(1/(m:C)))
   have l0 : -VQ^(1/(m:C))+2*h6^(1/(m:C))=2*h6^(1/(m:C))-VQ^(1/(m:C)):=(by ring);rw[<-l0];exact h1.add h2
  have p3:=lz.pow m;have ll:(m:C)*((1-0)*VQ^(1/(m:C))+2*0 * h6^(1/(m:C)))^(m-1)*(2*h6^(1/(m:C))-VQ^(1/(m:C)))=(m:C)*(VQ^(1/(m:C)))^n*(2*h6^(1/(m:C))-VQ^(1/(m:C))):=(by simp[m]);rw[<-ll];exact p3
 have kk:W3 f ((m:C)*VQ) 0:=by
  have lh:∀l∈J FQ,
   W3 (λw:C=>(1+w*(h5 l/hOf l))^m*(hOf l*h9 l/(m:C)))
    (h5 l*h9 l) 0:=by
   intro l o;have hh:=(h8 l o).2.2.1;have h1:W3 (λw:C=>1+w*(h5 l/hOf l)) (h5 l/hOf l) 0:=(by have lp:W3 (λw:C=>w*(h5 l/hOf l)) (h5 l/hOf l) 0:=(by simpa using (hasDerivAt_id (0:C)).mul_const (h5 l/hOf l));exact lp.const_add 1);have h2:=(h1.pow m).mul_const (hOf l*h9 l/(m:C))
   have lv:(m:C)*(1+0*(h5 l/hOf l))^(m-1)*(h5 l/hOf l)*(hOf l*h9 l/(m:C))=h5 l*h9 l:=by
    have ho:(m:C)≠0:=j5.mpr (e8 n);simp only[Qc,I4,one_pow,L5]
    calc (m:C)*(h5 l/hOf l)*(hOf l*h9 l/(m:C))
          = ((m:C)/(m:C))*(hOf l/hOf l)*(h5 l*h9 l):=by ring
     _=h5 l*h9 l:=by rw[d3 ho,d3 hh.ne',x5,x5]
   rw[lv]at h2;exact h2
  have p2:=HasDerivAt.fun_sum lh;rwa[ka]at p2
 have ls:(m:C)*(VQ^(1/(m:C)))^n*(2*h6^(1/(m:C))-VQ^(1/(m:C)))≤(m:C)*VQ:=by
  let hz:D5->C:=(λj=>1/((j:C)+2));have hk:∀j:D5,0< hz j:=(λj=>by dsimp only[hz];positivity)
  have kh:∀j:D5,hz j<1:=λj=>by
   dsimp only[hz];have:(1:C)<(j:C)+2:=by linarith[L0 (α:=C) j]
   exact(n4 (by linarith)).mpr this
  have hr:J3 hz M8 (𝓝[≠] 0):=(by rw[tendsto_nhdsWithin_iff];refine⟨?_,M4 λj=>(hk j).ne'⟩;have:hz=(λk:D5=>(1:C)/((k:C)+1)) ∘ (λj:D5=>j+1):=(by funext j;dsimp only[hz,jj];push_cast;ring_nf);rw[this];exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (vl 1));have ku:=(hasDerivAt_iff_tendsto_slope.mp km).comp hr;have p7:=(hasDerivAt_iff_tendsto_slope.mp kk).comp hr;refine z4 ku p7 (M4 λj=>?_);simp only[jj,slope_def_field,N0,pd,pc]
  exact f5 (xt (l6 (hz j) (hk j) (kh j)) VQ)
   (hk j).le
 have kg:h6≤ VQ:=by
  have kr:(VQ^(1/(m:C)))^n*VQ^(1/(m:C))=VQ:=(by rw[<-pow_succ,<-X4,<-Z7 hq.le];have:(1/(m:C))*(m:C)=1:=z5 (j5.mpr (e8 n));rw[show ((n+1:D5):C)=(m:C) from rfl,this,n3]);have kl:0<(m:C)*(VQ^(1/(m:C)))^n:=(by positivity);have h1:(m:C)*(VQ^(1/(m:C)))^n*(2*h6^(1/(m:C))-VQ^(1/(m:C)))≤(m:C)*(VQ^(1/(m:C)))^n*VQ^(1/(m:C)):=(by have:(m:C)*(VQ^(1/(m:C)))^n*VQ^(1/(m:C))=(m:C)*VQ:=(by rw[j1,kr]);linarith)
  have h2:2*h6^(1/(m:C))-VQ^(1/(m:C))≤ VQ^(1/(m:C)):=
   le_of_mul_le_mul_left h1 kl
  have h3:h6^(1/(m:C))≤ VQ^(1/(m:C)):=(by linarith);have h4:=pow_le_pow_left₀ (vh k0.le _) h3 m;rw[<-X4 (h6^_),<-Z7 k0.le,<-X4 (VQ^_),<-Z7 hq.le,z5 (j5.mpr (e8 n)),n3,n3]at h4;exact h4
 exact V4 (by omega) hg kc kp kg
private lemma d9 {d:D5}(hd:2≤ d){l:A6 (G d)}{h3:A5 (G d)}(h0:(0:G d)∈M (H C (l:A5 (G d))))(kj:∀x,x∈H C (l:A5 (G d))↔-x∈H C (l:A5 (G d)))(lj:I7 (H C (l:A5 (G d))) h3){h6:E5 d}(k8:h6∈J l):∃c:G d,h6 c=1/\∀x:G d,(x∈H C (l:A5 (G d))/\h6 x=1)↔((2:C)•c-x∈H C (l:A5 (G d))/\h6 ((2:C)•c-x)=1):=by
 classical
 obtain⟨m,rfl⟩:∃m:D5,d=m+1:=⟨d-1,by omega⟩;have hm:1≤ m:=by omega
 let n:=H C (l:A5 (G (m+1)));have pa:C4 n:=l.finite_toSet.isCompact_convexHull (𝕜:=C);have pm:K8 C n:=Q7 C _;let w:G (m+1):=(InnerProductSpace.toDual C (G (m+1))).symm h6.toContinuousLinearMap
 have k2:∀x:G (m+1),h6 x=E1 C w x:=λx=>
  (InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G (m+1)) (y:=h6.toContinuousLinearMap) (x:=x)).symm
 have lw:w≠0:=(by intro lk;apply F2 (by omega) (F3.mp k8);ext x;rw[k2 x,lk,g0];rfl);have l9:0<‖w‖:=norm_pos_iff.mpr lw;let u:G (m+1):=‖w‖⁻¹•w;have hu:‖u‖=1:=(by dsimp only[u];rw[C5,W (inv_nonneg.mpr l9.le),E8 l9.ne']);let h:C:=‖w‖⁻¹;have hh:0< h:=inv_pos.mpr l9;let f:G (m+1) ≃ₗᵢ[C] G (m+1):=K3 (by omega) u hu
 have h5:∀x:G (m+1),(f x) 0=h*h6 x:=by
  intro x;have lu:f u=C2 0 (1:C):=N9 (by omega) u hu;have h1:E1 C u x=E1 C (f u) (f x):=(f.inner_map_map _ _).symm;have h2:(f x) 0=E1 C u x:=by simp[h1,lu,Q4]
  rw[h2,k2 x];dsimp only[u,h];rw[J0,H7]
 let P':A5 (G (m+1)):=f '' n;let T':A5 (G (m+1)):=f '' h3;have kk:C4 P':=pa.image f.continuous;have kw:K8 C P':=pm.linear_image f.toLinearMap;have h0':(0:G (m+1))∈M P':=(by have k0:T1 (f '' M n):=f.toHomeomorph.isOpenMap _ I0;exact K1 (V7 A8) k0 ⟨0,h0,y5 f⟩);have km:∀x,x∈P'↔-x∈P':=(by intro x;simp only[P',C7];constructor;{rintro⟨y,hy,rfl⟩;exact⟨-y,(kj y).mp hy,G4 f y⟩};{rintro⟨y,hy,pj⟩;refine⟨-y,(kj y).mp hy,?_⟩;rw[G4,pj,I5]});have kx:∀x∈P',x 0∈D8 (-h) h:=by rintro _ ⟨x,kd,rfl⟩;rw[h5 x];have h1:h6 x≤1:=(A0 h0 x).mp kd h6 k8;have h2:h6 (-x)≤1:=(A0 h0 (-x)).mp ((kj x).mp kd) h6 k8;rw[G4]at h2;exact⟨by nlinarith,by nlinarith⟩
 have hTil':I7 P' T':=by
  refine⟨?_,?_⟩
  . ext z;simp only[I1,m6,iff_true,T',P',C7];have hz:f.symm z∈⋃t∈h3,(λx=>t+x) '' n:=by rw[lj.1];trivial
    obtain⟨t,ht,p,hp,lh⟩:=by simpa only[I1,C7]using hz
    refine⟨f t,⟨t,ht,rfl⟩,f p,⟨p,hp,rfl⟩,?_⟩;rw[<-B4,lh,f.apply_symm_apply]
  . rintro _ ⟨t,ht,rfl⟩ _ ⟨t',lc,rfl⟩ k5;have hne':t≠t':=λhj=>k5 (C3 f hj)
    have ho:∀s:G (m+1),(λx=>f s+x) '' P'=f '' ((λx=>s+x) '' n):=(by intro s;ext z;simp only[P',C7];constructor;{rintro⟨_,⟨p,hp,rfl⟩,rfl⟩;exact⟨s+p,⟨p,hp,rfl⟩,B4 f s p⟩};{rintro⟨_,⟨p,hp,rfl⟩,rfl⟩;exact⟨f p,⟨p,hp,rfl⟩,(B4 f s p).symm⟩});rw[ho t,ho t'];change T3 (M (⇑f.toHomeomorph '' _)) (M (⇑f.toHomeomorph '' _));rw[<-f.toHomeomorph.image_interior,<-f.toHomeomorph.image_interior];exact d7 f.injective (lj.2 t ht t' lc hne')
 let j:A5 (G m):=D4 P' h;let hf:A6 (G (m+1)):=l.filter (λv=>h6 v=1);let FQ:A6 (G m):=hf.image (λv=>(A m (f v)).2)
 have kh:j=H C (FQ:A5 (G m)):=by
  let k9:G (m+1) →ₗ[C] G m:=
   (Kl C C (G m)).comp ((A m).toLinearMap.comp f.toLinearMap)
  have l4:(FQ:A5 (G m))=k9 '' (hf:A5 (G (m+1))):=(by ext y;simp[FQ,k9]);have ky:k9 '' (hf:A5 (G (m+1)))=k9.toAffineMap '' (hf:A5 (G (m+1))):=rfl;rw[l4,ky,<-n2 k9.toAffineMap];ext y;simp only[j,D4,P',D1,C7];constructor;{rintro⟨x,kd,p1⟩;have ke:h6 x=1:=(by have h1:=h5 x;rw[p1,Z]at h1;exact e7 hh.ne' (h1.symm.trans (L5 h).symm));have l0:x∈H C (hf:A5 (G (m+1))):=(by have lq:(hf:A5 (G (m+1)))={v:G (m+1)|v∈l/\h6 v=1}:=(by ext v;simp[hf]);rw[lq];exact R2 (F3.mp k8).1 kd ke);refine⟨x,l0,?_⟩;change (A m (f x)).2=y;rw[p1,D]};{rintro⟨x,l0,rfl⟩;have kd:x∈n:=convexHull_mono (by intro v hv;exact(B.mp hv).1) l0;have ke:h6 x=1:=(by have p6:H C (hf:A5 (G (m+1)))⊆{z|h6 z=1}:=(by refine convexHull_min (λv hv=>(B.mp hv).2) ?_;intro a ha b hb u' v' _ _ pt;simp only[D1,B4,X,P]at ha hb ⊢;rw[ha,hb];linarith);exact p6 l0);refine⟨x,kd,?_⟩;apply(A m).injective;rw[D];apply E0;{rw[A3,h5 x,ke,L5]};{rfl}}
 have ln:(M j).Nonempty:=by
  obtain⟨he,pn,kv,l7⟩:=K7 (by omega) h0 k8;let k4:G m:=(A m (f he)).2;refine⟨k4,?_⟩;let hi:=(J l).erase h6
  have kc:T1 (⋂h9∈hi,{x:G (m+1)|h9 x<1}):=
   P7 λh9 _=>
    d6 (Y h9) A9
  have ku:he∈⋂h9∈hi,{x:G (m+1)|h9 x<1}:=(by simp only[W5,D1,hi,J5];intro h9 ⟨k5,kg⟩;exact l7 h9 kg k5);obtain⟨ρ,p8,l3⟩:=H2.mp kc he ku;rw[T5,F5];refine⟨ρ,p8,λy hy=>?_⟩;refine⟨f.symm ((A m).symm (h,y)),?_,f.apply_symm_apply _⟩;rw[A0 h0];intro h9 kg;by_cases hj:h9=h6
  . rw[hj];have h1:=h5 (f.symm ((A m).symm (h,y)));rw[f.apply_symm_apply,Z]at h1
    have:h6 (f.symm ((A m).symm (h,y)))=1:=
     e7 hh.ne' (h1.symm.trans (L5 h).symm)
    linarith
  . have la:f he=(A m).symm (h,k4):=by
     apply(A m).injective;rw[D];apply E0;· rw[A3,h5 he,kv,L5]
     {rfl}
    have ls:f.symm ((A m).symm (h,y))∈A7 he ρ:=by
     rw[A4,B9]
     have ks:‖f.symm ((A m).symm (h,y))-he‖=‖y-k4‖:=by
      calc _=‖f (f.symm ((A m).symm (h,y))-he)‖:=(f.norm_map _).symm
       _=‖(A m).symm (h,y)-(A m).symm (h,k4)‖:=by rw[E7,f.apply_symm_apply,la]
       _=‖(A m).symm (0,y-k4)‖:=by
        rw[<-E7];congr 2;apply E0 <;> simp
       _=‖y-k4‖:=by
        rw[C0,C0,J8,Z,x3,Qa js,U8];congr 1
     rw[ks];simpa[A4,B9]using hy
    have k3:=l3 ls;simp only[W5,D1,hi,J5]at k3;exact(k3 h9 ⟨hj,kg⟩).le
 have lg:∃cQ:G m,∀y:G m,y∈j↔(2:C)•cQ-y∈j:=by
  by_cases pf:m=1
  . subst pf
    exact V4 le_rfl (F1 kk h)
     (R3 kw h) ln (by
      let e:G 1 ≃ₗᵢ[C] C:=
       { toFun:=λx=>x 0
         invFun:=λt=>C2 0 t
         map_add':=λ_ _=>rfl
         map_smul':=λ_ _=>rfl
         left_inv:=λx=>by ext i;fin_cases i;simp
         right_inv:=λt=>by simp
         norm_map':=λx=>by
          change ‖x 0‖=‖x‖;rw[L1,C0];simp[Qo] }
      have kl:∀o:A5 (G 1),O o=O (e '' o):=(by intro o;have ho:e '' o=e.symm ⁻¹' o:=(by ext t;simp only[C7,J6];exact⟨λ⟨x,hx,lm⟩=>by rw[<-lm,e.symm_apply_apply];exact hx,λht=>⟨e.symm t,ht,e.apply_symm_apply t⟩⟩);rw[ho];exact(e.symm.measurePreserving.measure_preimage_emb e.symm.toHomeomorph.measurableEmbedding o).symm);have k1:C4 (e '' j):=(F1 kk h).image e.continuous;have lx:K8 C (e '' j):=(R3 kw h).linear_image e.toLinearMap;have k5:(e '' j).Nonempty:=(ln.mono A8).image e;let a:=sInf (e '' j);let b:=sSup (e '' j);have ha:a∈e '' j:=k1.sInf_mem k5;have hb:b∈e '' j:=k1.sSup_mem k5
      have kb:e '' j=D8 a b:=Set.Subset.antisymm
       (λt ht=>⟨csInf_le k1.bddBelow ht,m4 k1.bddAbove ht⟩)
       (lx.ordConnected.out ha hb)
      have kt:e '' m9 j ((λy=>-y) '' j)⊆D8 (-(b-a)/2) ((b-a)/2):=(by rintro _ ⟨_,⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩;have p2:e x∈D8 a b:=kb▸⟨x,hx,rfl⟩;have lz:e y∈D8 a b:=kb▸⟨y,hy,rfl⟩;rw[X,B4,G4,P];exact⟨by linarith[p2.1,lz.2],by linarith[p2.2,lz.1]⟩);have ps:a≤ b:=csInf_le k1.bddBelow hb;rw[kl (m9 j ((λy=>-y) '' j)),kl j,kb]
      have pp:=H6 (by rw[vr];exact xr)
       (G0 kt)
      rw[vr,J1 (by linarith)]at pp;rw[vr,J1 (by linarith)];linarith)
  . obtain⟨k,rfl⟩:∃k:D5,m=k+2:=⟨m-2,by omega⟩;obtain⟨q₀,hq₀⟩:=ln;let kz:A6 (G (k+2)):=FQ.image (λy=>y-q₀);let h7:A5 (G (k+2)):=H C (kz:A5 (G (k+2)));have hn:h7=(λy=>y-q₀) '' j:=(by dsimp only[h7,kz];rw[kh,<-zl FQ q₀]);have l8:(0:G (k+2))∈M h7:=(by have hj:h7=(λy=>(-q₀)+y) '' j:=(by rw[hn];ext y;simp[M7,jz]);rw[hj,B7];exact⟨q₀,hq₀,by abel⟩)
    have kp:∀(v:G (k+2)) (hv:‖v‖=1),
     let Q':=(K3 (by omega) v hv) '' h7
     A2 Q' (sSup ((λy:G (k+2)=>y 0) '' Q'))=A2 Q' (sInf ((λy:G (k+2)=>y 0) '' Q')):=by
     intro v hv;let g:G (k+2) ≃ₗᵢ[C] G (k+2):=K3 (by omega) v hv
     let h8:G (k+3) ≃ₗ[C] G (k+3):=
      (A (k+2)).trans
       (((Vm C C).prodCongr g.toLinearEquiv).trans (A (k+2)).symm)
     have l2:∀x:G (k+3),‖h8 x‖=‖x‖:=by
      intro x
      have hl:∀z:G (k+3),‖z‖^2=(z 0)^2+‖(A (k+2) z).2‖^2:=by
       intro z;rw[C0,Y4 (R5 λ_ _=>P6 _),J8,L1,Qk];congr 1;rw[C0,Y4 (R5 λ_ _=>P6 _)];exact E3 rfl λi _=>rfl
      have pr:‖h8 x‖^2=‖x‖^2:=(by rw[hl (h8 x),hl x];have pl:(h8 x) 0=x 0:=(by change ((A (k+2)).symm (x 0,g (A (k+2) x).2)) 0=x 0;exact Z _ _);have pe:(A (k+2) (h8 x)).2=g (A (k+2) x).2:=(by change ((A (k+2)) ((A (k+2)).symm (x 0,g (A (k+2) x).2))).2=_;rw[D]);rw[pl,pe,g.norm_map]);nlinarith[B8 (h8 x),B8 x]
     let h4:G (k+3) ≃ₗᵢ[C] G (k+3):=
      { toLinearEquiv:=h8,norm_map':=l2 }
     have k7:∀x:G (k+3),(h4 x) 0=x 0:=λx=>
      Z _ _
     have hc:D4 (h4 '' P') h=g '' j:=by
      ext y;simp only[D4,j,D1,C7];constructor
      . rintro⟨x,pq,hx⟩;refine⟨(A (k+2) x).2,?_,?_⟩
        . have pk:x 0=h:=by
           have:=C3 (λz:G (k+3)=>z 0) hx;rw[k7,Z]at this;exact this
          have lm:(A (k+2)).symm (h,(A (k+2) x).2)=x:=by
           apply(A (k+2)).injective;rw[D];apply E0;· rw[A3,pk]
           {rfl}
          show (A (k+2)).symm (h,(A (k+2) x).2)∈P';rwa[lm]
        {have:=C3 (λz:G (k+3)=>(A (k+2) z).2) hx;change g (A (k+2) x).2=y;simpa[h4,h8]using this}
      {rintro⟨w,po,rfl⟩;refine⟨(A (k+2)).symm (h,w),po,?_⟩;change (A (k+2)).symm (((A (k+2)).symm (h,w)) 0,g ((A (k+2)) ((A (k+2)).symm (h,w))).2)=_;rw[Z,D]}
     have lp:(M (D4 (h4 '' P') h)).Nonempty:=(by rw[hc];have k0:T1 (g '' M j):=g.toHomeomorph.isOpenMap _ I0;exact⟨g q₀,K1 (V7 A8) k0 ⟨q₀,hq₀,rfl⟩⟩);have lo:C4 (h4 '' P'):=kk.image h4.continuous;have ly:K8 C (h4 '' P'):=kw.linear_image h4.toLinearMap;have h0'':(0:G (k+3))∈M (h4 '' P'):=(by have k0:T1 (h4 '' M P'):=h4.toHomeomorph.isOpenMap _ I0;exact K1 (V7 A8) k0 ⟨0,h0',y5 h4⟩);have l6:∀x,x∈h4 '' P'↔-x∈h4 '' P':=(by intro x;simp only[C7];exact⟨λ⟨y,hy,h⟩=>⟨-y,(km y).mp hy,by rw[G4,h]⟩,λ⟨y,hy,h⟩=>⟨-y,(km y).mp hy,by rw[G4,h,I5]⟩⟩);have ld:∀x∈h4 '' P',x 0∈D8 (-h) h:=by rintro _ ⟨x,hx,rfl⟩;rw[k7];exact kx x hx
     have hTil'':I7 (h4 '' P') (h4 '' T'):=by
      refine⟨?_,?_⟩
      . ext z;simp only[I1,m6,iff_true,C7];have hz:h4.symm z∈⋃t∈T',(λx=>t+x) '' P':=by rw[hTil'.1];trivial
        obtain⟨t,ht,p,hp,lh⟩:=by simpa only[I1,C7]using hz
        exact⟨h4 t,⟨t,ht,rfl⟩,h4 p,⟨p,hp,rfl⟩,by rw[<-B4,lh,h4.apply_symm_apply]⟩
      . rintro _ ⟨t,ht,rfl⟩ _ ⟨t',lc,rfl⟩ k5;have hne':t≠t':=λhj=>k5 (C3 h4 hj)
        have ho:∀s:G (k+3),(λx=>h4 s+x) '' (h4 '' P')=h4 '' ((λx=>s+x) '' P'):=(by intro s;ext z;simp only[C7];constructor;{rintro⟨_,⟨p,hp,rfl⟩,rfl⟩;exact⟨s+p,⟨p,hp,rfl⟩,B4 h4 s p⟩};{rintro⟨_,⟨p,hp,rfl⟩,rfl⟩;exact⟨h4 p,⟨p,hp,rfl⟩,(B4 h4 s p).symm⟩});rw[ho t,ho t'];change T3 (M (⇑h4.toHomeomorph '' _)) (M (⇑h4.toHomeomorph '' _));rw[<-h4.toHomeomorph.image_interior,<-h4.toHomeomorph.image_interior];exact d7 h4.injective (hTil'.2 t ht t' lc hne')
     have ko:=zz lo ly h0'' l6 hh ld lp hTil'';rw[hc]at ko;let cV:G (k+2):=g q₀;have kr:g '' h7=(λy=>y-cV) '' (g '' j):=by rw[hn];ext y;simp only[C7,cV];constructor;{rintro⟨_,⟨a,ha,rfl⟩,rfl⟩;exact⟨g a,⟨a,ha,rfl⟩,(E7 g a q₀).symm⟩};{rintro⟨_,⟨a,ha,rfl⟩,rfl⟩;exact⟨a-q₀,⟨a,ha,rfl⟩,E7 g a q₀⟩}
     have ka:∀t:C,D4 (g '' h7) (t-cV 0)=(λz=>z-(A (k+1) cV).2) '' D4 (g '' j) t:=by
      intro t;ext z;simp only[D4,kr,D1,C7];constructor
      . rintro⟨w,hw,p0⟩;refine⟨(A (k+1) w).2,?_,?_⟩
        . have lk:w 0=t:=by
           have:=C3 (λx:G (k+2)=>x 0) p0;simp only[Qf,Z]at this;linarith
          have p7:(A (k+1)).symm (t,(A (k+1) w).2)=w:=by
           apply(A (k+1)).injective;rw[D];apply E0;· rw[A3,lk]
           {rfl}
          show (A (k+1)).symm (t,(A (k+1) w).2)∈g '' j;rwa[p7]
        {have:=C3 (λx:G (k+2)=>(A (k+1) x).2) p0;simpa[E7,D]using this}
      . rintro⟨u',pc,rfl⟩;refine⟨(A (k+1)).symm (t,u'),pc,?_⟩;apply(A (k+1)).injective;rw[E7,D,D];apply E0 <;> [simp[A3];rfl]
     have hr:∀t:C,A2 (g '' h7) (t-cV 0)=A2 (g '' j) t:=(by intro t;dsimp only[A2];rw[ka t];have p3:(λz=>z-(A (k+1) cV).2) '' D4 (g '' j) t=(λz=>(A (k+1) cV).2+z) ⁻¹' D4 (g '' j) t:=(by ext z;simp only[C7,J6];exact⟨λ⟨a,ha,h⟩=>by rw[<-h];simpa using ha,λhz=>⟨(A (k+1) cV).2+z,hz,by abel⟩⟩);rw[p3,K5]);have hk:(λy:G (k+2)=>y 0) '' (g '' h7)=(λt=>t-cV 0) '' ((λy:G (k+2)=>y 0) '' (g '' j)):=by rw[kr];ext t;simp only[C7];constructor;{rintro⟨_,⟨a,ha,rfl⟩,rfl⟩;exact⟨a 0,⟨a,ha,rfl⟩,rfl⟩};{rintro⟨_,⟨a,ha,rfl⟩,rfl⟩;exact⟨a-cV,⟨a,ha,rfl⟩,rfl⟩}
     have hg:C4 ((λy:G (k+2)=>y 0) '' (g '' j)):=
      ((F1 kk h).image g.continuous).image
       (continuous_fst.comp (S5 (k+1)).continuous)
     have hq:((λy:G (k+2)=>y 0) '' (g '' j)).Nonempty:=
      ⟨(g q₀) 0,g q₀,⟨q₀,A8 hq₀,rfl⟩,rfl⟩
     have l5:sSup ((λy:G (k+2)=>y 0) '' (g '' h7))=sSup ((λy:G (k+2)=>y 0) '' (g '' j))-cV 0:=by
      rw[hk];apply M1;{refine csSup_le (hq.image _) ?_;rintro _ ⟨t,ht,rfl⟩;exact xt (m4 hg.bddAbove ht) _}
      . exact m4 (hg.image (continuous_id.sub A9)).bddAbove
         ⟨_,hg.sSup_mem hq,rfl⟩
     have l1:sInf ((λy:G (k+2)=>y 0) '' (g '' h7))=sInf ((λy:G (k+2)=>y 0) '' (g '' j))-cV 0:=by
      rw[hk];apply M1
      . exact csInf_le (hg.image (continuous_id.sub A9)).bddBelow
         ⟨_,hg.sInf_mem hq,rfl⟩
      {refine le_csInf (hq.image _) ?_;rintro _ ⟨t,ht,rfl⟩;exact xt (csInf_le hg.bddBelow ht) _}
     show A2 (g '' h7) (sSup ((λy:G (k+2)=>y 0) '' (g '' h7)))=A2 (g '' h7) (sInf ((λy:G (k+2)=>y 0) '' (g '' h7)));rw[l5,l1,hr,hr];exact ko
    obtain⟨ki,lr⟩:=g1 (by omega) l8 kp;refine⟨ki+q₀,λy=>?_⟩;have lf:∀z:G (k+2),z∈j↔z-q₀∈h7:=(λz=>by rw[hn];simp only[C7];exact⟨λhz=>⟨z,hz,rfl⟩,λ⟨a,ha,h⟩=>by have:a=z:=sub_left_inj.mp h;rwa[<-this]⟩);rw[lf y,lf ((2:C)•(ki+q₀)-y),lr (y-q₀)];have hj:(2:C)•(ki+q₀)-y - q₀ = (2:C)•ki-(y-q₀):=by module
    rw[hj]
 obtain⟨cQ,ph⟩:=lg;let c:G (m+1):=f.symm ((A m).symm (h,cQ));have lv:h6 c=1:=(by have h1:=h5 c;rw[f.apply_symm_apply,Z]at h1;exact e7 hh.ne' (h1.symm.trans (L5 h).symm));refine⟨c,lv,λx=>?_⟩
 have k6:∀z:G (m+1),(z∈n/\h6 z=1)↔(A m (f z)).2∈j/\(f z) 0=h:=by
  intro z;constructor
  . rintro⟨pd,kf⟩;have kn:(f z) 0=h:=by rw[h5 z,kf,L5]
    refine⟨?_,kn⟩;show (A m).symm (h,(A m (f z)).2)∈P'
    have ll:(A m).symm (h,(A m (f z)).2)=f z:=by
     apply(A m).injective;rw[D];apply E0;· rw[A3,kn]
     {rfl}
    rw[ll];exact⟨z,pd,rfl⟩
  . rintro⟨p9,kn⟩;have kf:h6 z=1:=by have h1:=h5 z;rw[kn]at h1;exact e7 hh.ne' (h1.symm.trans (L5 h).symm)
    have ll:(A m).symm (h,(A m (f z)).2)=f z:=by
     apply(A m).injective;rw[D];apply E0;· rw[A3,kn]
     {rfl}
    have pg:f z∈P':=(by rw[<-ll];exact p9);obtain⟨z',p5,p4⟩:=pg;exact⟨f.injective p4▸p5,kf⟩
 rw[k6 x,k6 ((2:C)•c-x)];have pb:f c=(A m).symm (h,cQ):=f.apply_symm_apply _;have kq:f ((2:C)•c-x)=(2:C)•(A m).symm (h,cQ)-f x:=(by rw[E7,X,pb]);have li:(f ((2:C)•c-x)) 0=2*h-(f x) 0:=(by rw[kq,Qf,g7,P,Z]);have lb:(A m (f ((2:C)•c-x))).2=(2:C)•cQ-(A m (f x)).2:=(by rw[kq,E7,X,D];rfl);rw[li,lb,ph ((A m (f x)).2)];constructor <;> rintro⟨h1,h2⟩ <;> exact⟨h1,by linarith⟩
private lemma X0 {d:D5}{e:A6 (G d)}(_h0:(0:G d)∈M (H C (e:A5 (G d)))){l m n:E5 d}(h1:l∈J e)(h2:m∈J e)(h3:n∈J e)(hu:l≠m)(hv:l≠n)(hi:m≠n)(hf:∃x∈H C (e:A5 (G d)),l x=1/\m x=1/\n x=1):∀a b c:C,a•l+b•m+c•n=0->a=0/\b=0/\c=0:=by
 have o:∀{μ j g:E5 d},μ∈J e->j∈J e->g∈J e->j≠g->∀α β : C,0< α->0< β->α + β = 1->μ≠α•j + β•g:=by
  intro μ j g k4 ho hw hp α β kf kg kd k3;have k2:{v:G d|v∈e/\μ v=1}⊆(U (j-g):A5 (G d)):=(by intro v ⟨k0,k1⟩;have kc:j v≤1:=(F3.mp ho).1 v k0;have ka:g v≤1:=(F3.mp hw).1 v k0;have hd : α * j v + β * g v=1:=(by have:=C3 (λf:E5 d=>f v) k3;simpa[k1]using this.symm);have k8:j v=1:=(by nlinarith);have k6:g v=1:=(by nlinarith);show (j-g) v=0;simp[k8,k6])
  have h6:B6 C {v:G d|v∈e/\μ v=1}≤ U (j-g):=
   b1.mpr k2
  rw[(F3.mp k4).2]at h6;apply hp;ext x;have hx:x∈U (j-g):=h6 trivial;exact sub_eq_zero.mp hx
 obtain⟨x,_,hk,hj,hq⟩:=hf;intro a b c w;have k9:a+b + c=0:=(by have:=C3 (λf:E5 d=>f x) w;simp[hk,hj,hq]at this;exact this);by_contra kb;have hg:a≠0\/b≠0\/c≠0:=by tauto
 have h0:∀{μ ν : E5 d},μ∈J e->ν∈J e->μ≠ν->∀r:C,r≠0->μ x=1->ν x=1->r•μ + (-r)•ν≠0:=by
  intro μ ν _ _ hp r hr _ _ hd;apply hp;ext y;have:=C3 (λf:E5 d=>f y) hd;simp only[G9,C8,P,M5]at this;have:r*(μ y - ν y)=0:=by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hr)
 by_cases hc:c=0
 . subst hc;have hz:b = -a:=by linarith
   have ha:a≠0:=by rcases hg with h|h|h <;> [exact h;(rw[hz]at h;exact neg_ne_zero.mp h);exact absurd rfl h]
   rw[hz,xb,I4]at w;exact h0 h1 h2 hu a ha hk hj w
 . by_cases ha:a=0
   . subst ha;have k7:c = -b:=by linarith
     have hb:b≠0:=(by intro ke;apply hc;linarith);rw[xb,U8,k7]at w;exact h0 h2 h3 hi b hb hj hq w
   . by_cases hb:b=0
     . subst hb;have k5:c = -a:=by linarith
       rw[xb,I4,k5]at w;exact h0 h1 h3 hv a ha hk hq w
     .
      have hh:n=(-a/c)•l+(-b/c)•m:=(by ext y;have:=C3 (λf:E5 d=>f y) w;simp only[G9,C8,P,M5]at this;simp only[G9,C8,P];field_simp[hc];linarith);have hl:l=(-b/a)•m+(-c/a)•n:=(by ext y;have:=C3 (λf:E5 d=>f y) w;simp only[G9,C8,P,M5]at this;simp only[G9,C8,P];field_simp[ha];linarith);have hn:m=(-a/b)•l+(-c/b)•n:=(by ext y;have:=C3 (λf:E5 d=>f y) w;simp only[G9,C8,P,M5]at this;simp only[G9,C8,P];field_simp[hb];linarith);rcases Z0 ha with h9|he
      . rcases Z0 hb with h8|h7
        . have h4:0< c:=by linarith
          exact o h3 h1 h2 hu (-a/c) (-b/c) (M3 (by linarith) h4)
           (M3 (by linarith) h4) (by field_simp[hc];linarith) hh
        . rcases Z0 hc with h5|h4
          . exact o h2 h1 h3 hv (-a/b) (-c/b) (M3 (by linarith) h7)
             (M3 (by linarith) h7) (by field_simp[hb];linarith) hn
          . exact o h1 h2 h3 hi (-b/a) (-c/a) (f6 (by linarith) h9)
             (f6 (by linarith) h9) (by field_simp[ha];linarith) hl
      . rcases Z0 hb with h8|h7
        . rcases Z0 hc with h5|h4
          . exact o h1 h2 h3 hi (-b/a) (-c/a) (M3 (by linarith) he)
             (M3 (by linarith) he) (by field_simp[ha];linarith) hl
          . exact o h2 h1 h3 hv (-a/b) (-c/b) (f6 (by linarith) h8)
             (f6 (by linarith) h8) (by field_simp[hb];linarith) hn
        . have h5:c<0:=by linarith
          exact o h3 h1 h2 hu (-a/c) (-b/c) (f6 (by linarith) h5)
           (f6 (by linarith) h5) (by field_simp[hc];linarith) hh
private lemma F9 {d:D5}{e:A6 (G d)}(j:∀v∈e,-v∈e){f:E5 d}(g:f∈J e) : -f∈J e:=by
 rw[F3]at g ⊢;refine⟨λv hv=>?_,?_⟩;{have h1:=g.1 (-v) (j v hv);simpa using h1}
 . have n:{v:G d|v∈e/\f v=1}⊆(B6 C {v:G d|v∈e/\(-f) v=1}:A5 (G d)):=by
    intro v ⟨h2,l⟩;have o : -v∈{w:G d|w∈e/\(-f) w=1}:=⟨j v h2,by simp[l]⟩;have h0:=I9 (R:=C) o;simpa using vx _ h0
   have m:B6 C {v:G d|v∈e/\f v=1}≤ B6 C {v:G d|v∈e/\(-f) v=1}:=b1.mpr n;rw[g.2]at m;exact top_unique m
private lemma K9 {d:D5}(hd:1≤ d){e:A6 (G d)}(h0:(0:G d)∈M (H C (e:A5 (G d))))(h7:∀v∈e,-v∈e){j g:E5 d}(h1:j∈J e)(h2:g∈J e)(hj:j≠g)(h8:j≠-g):∀a b:C,a•j+b•g=0->a=0/\b=0:=by
 intro a b h3;by_cases ha:a=0;{refine⟨ha,?_⟩;rw[ha,xb,U8]at h3;by_contra hb;apply F2 hd (F3.mp h2);ext x;have:=C3 (λf:E5 d=>f x) h3;simp only[C8,P,M5]at this;exact(mul_eq_zero.mp this).resolve_left hb}
 . exfalso;have hb:b≠0:=(by intro hk;rw[hk,xb,I4]at h3;apply F2 hd (F3.mp h1);ext x;have:=C3 (λf:E5 d=>f x) h3;simp only[C8,P,M5]at this;exact(mul_eq_zero.mp this).resolve_left ha);let r:C:=-b/a;have n:j=r•g:=(by ext x;have:=C3 (λf:E5 d=>f x) h3;simp only[G9,C8,P,M5]at this;simp only[C8,P,r];field_simp[ha];linarith);obtain⟨m,h5,o,_⟩:=K7 hd h0 h1;obtain⟨l,h6,w,_⟩:=K7 hd h0 h2;have hc : -g∈J e:=F9 h7 h2;have he : -j∈J e:=F9 h7 h1;rcases Z0 (div_ne_zero (neg_ne_zero.mpr hb) ha:r≠0) with hl|hn
   .
    have hf:(-g) m≤1:=(A0 h0 m).mp h5 (-g) hc;have hh:1=(-r)*(-g) m:=(by have:=C3 (λf:E5 d=>f m) n;simp only[o,C8,P]at this;simp only[B3];linarith);have hi:1≤ -r:=(by nlinarith);have h9:(-j) l≤1:=(A0 h0 l).mp h6 (-j) he;have hg:(-j) l = -r:=(by have:=C3 (λf:E5 d=>f l) n;simp only[C8,P,w,L5]at this;simp only[B3];linarith);have h4:r = -1:=(by linarith);apply h8;rw[n,h4,neg_one_smul C g]
   .
    have hf:g m≤1:=(A0 h0 m).mp h5 g h2;have hh:1=r*g m:=(by have:=C3 (λf:E5 d=>f m) n;simpa[o]using this);have hi:1≤ r:=(by nlinarith);have h9:j l≤1:=(A0 h0 l).mp h6 j h1;have hg:j l=r:=(by have:=C3 (λf:E5 d=>f l) n;simpa[w]using this);have h4:r=1:=(by linarith);apply hj;rw[n,h4,H4]
private lemma o8 {d:D5}{e:A5 (G d)}(h6:V9 e)(h7:e.Nonempty){g j:G d}(h1:∀x,x∈e↔(2:C)•g-x∈e)(h2:∀x,x∈e↔(2:C)•j-x∈e):g=j:=by
 by_contra h4;let v:G d:=(2:C)•(j-g);have w:v≠0:=(by intro h8;apply h4;have:j-g=0:=(by have:=C3 (λz:G d=>(2:C)⁻¹•z) h8;simpa[v,F8]using this);exact(sub_eq_zero.mp this).symm)
 have o:∀x∈e,x+v∈e:=by
  intro x hx;have hb:(2:C)•g-x∈e:=(h1 x).mp hx;have hd:(2:C)•j-((2:C)•g-x)∈e:=(h2 _).mp hb;have m:(2:C)•j-((2:C)•g-x)=x+v:=by dsimp only[v];module
  rwa[m]at hd
 obtain⟨l,h0⟩:=h7
 have h3:∀n:D5,l+(n:C)•v∈e:=by
  intro n
  induction n with
  | zero=>simpa using h0
  | succ k ih=>
   have:=o _ ih;have m:l+(k:C)•v+v=l+((k+1:D5):C)•v:=(by push_cast;module);rwa[m]at this
 obtain⟨f,hR⟩:=h6.subset_closedBall l;have hc:0<‖v‖:=norm_pos_iff.mpr w;obtain⟨n,hn⟩:=xd (f/‖v‖);have h9:‖(n:C)•v‖≤ f:=(by have h5:=hR (h3 n);simpa[B1,B9,G5]using h5);rw[C5,W (L0 n)]at h9;have he:f<(n:C)*‖v‖:=(J2 hc).mp hn;linarith
private noncomputable def V (m:D5):G (m+2) ≃ₗ[C] G 2 × G m where
  toFun x:=(d2 2 (λi:Fin 2=>if i=0 then x 0 else x 1),
    d2 2 (λj:Fin m=>x j.succ.succ))
  invFun p:=d2 2 (Jf (p.1 0) (Jf (p.1 1) (λj:Fin m=>p.2 j)))
  map_add' x y:=by
    apply E0
    . ext i;fin_cases i <;> rfl
    . ext j;rfl
  map_smul' r x:=by
    apply E0
    . ext i;fin_cases i <;> rfl
    . ext j;rfl
  left_inv x:=by
    ext k
    refine Vp ?_ (λd=>Vp ?_ (λj=>?_) d) k
    . rfl
    . rfl
    . rfl
  right_inv p:=by
    apply E0
    . ext i;fin_cases i <;> rfl
    . ext j;rfl
private lemma e1 {m:D5}(x:G (m+2)):‖x‖^2=‖(V m x).1‖^2+‖(V m x).2‖^2:=by
 rw[C0,Y4 (R5 λ_ _=>P6 _),C0,Y4 (R5 λ_ _=>P6 _),C0,Y4 (R5 λ_ _=>P6 _),J8,J8,U4,<-g6]
 rfl
private def I2 {m:D5} (d:A5 (G (m+2))) (q:G 2):A5 (G m):=
  {z:G m|(V m).symm (q,z)∈d}
private noncomputable def c0 {m:D5} (d:A5 (G (m+2))) (q:G 2):C:=
  (O (I2 d q)).toReal
private lemma jg:O (w3:A5 (G 0))=1:=by have d:=Zs (Fin 0);have e:=d.measure_preimage (s:=(w3:A5 (Fin 0->C))) MeasurableSet.univ.nullMeasurableSet;rw[Set.preimage_univ]at e;rw[e];change Measure.pi (λ_:Fin 0=>(O:Measure C)) w3=1;rw[Measure.pi_univ];simp
private lemma Z3 {m:D5}{e:A5 (G (m+2))}(j:C4 e)(q:G 2):C4 (I2 e q):=by let f:G m->G (m+2):=(λz=>(V m).symm (q,z));have g:L2 f:=(by have h1:L2 (V m).symm:=(V m).symm.toLinearMap.continuous_of_finiteDimensional;exact h1.comp (continuous_const.prodMk D3));have w:O5 (I2 e q):=j.isClosed.preimage g;obtain⟨d,hR⟩:=j.isBounded.subset_closedBall 0;have l:I2 e q⊆A1 (0:G m) d:=(by intro z hz;have o:‖(V m).symm (q,z)‖≤ d:=(by simpa[B1,B5]using hR hz);have h0:‖z‖^2≤‖(V m).symm (q,z)‖^2:=(by rw[e1,D];nlinarith[P6 ‖q‖]);have h2:0≤ d:=(B8 _).trans o;have n:‖z‖≤ d:=(by nlinarith[B8 z,B8 ((V m).symm (q,z))]);simpa[B1,B5]using n);exact(H8 (0:G m) d).of_isClosed_subset w l
private lemma Zl {m:D5}{d:A5 (G (m+2))}(o:K8 C d)(q:G 2):K8 C (I2 d q):=by intro f j e g a b ha w l;show (V m).symm (q,a•f+b•e)∈d;have n:(V m).symm (q,a•f+b•e)=a•(V m).symm (q,f)+b•(V m).symm (q,e):=(by rw[<-X,<-X,<-B4];congr 1;apply E0;{simp only[H3,Q8,<-o5,l,H4]};{simp});rw[n];exact o j g ha w l
private lemma zo {m:D5}{f e:E5 (m+2)}(ka:∀a b:C,a•f+b•e=0->a=0/\b=0):∃R:G (m+2) ≃ₗᵢ[C] G (m+2),(∀x:G (m+2),(f x=0/\e x=0)↔(V m (R x)).1=0)/\(∀hl:E5 (m+2),(U f⊓U e≤ U hl)↔∃η : E5 2,∀x:G (m+2),hl x = η (V m (R x)).1):=by
 let d:G (m+2):=(InnerProductSpace.toDual C (G (m+2))).symm f.toContinuousLinearMap;let g:G (m+2):=(InnerProductSpace.toDual C (G (m+2))).symm e.toContinuousLinearMap
 have hg:∀x,f x=E1 C d x:=λx=>
  (InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G (m+2)) (y:=f.toContinuousLinearMap) (x:=x)).symm
 have hf:∀x,e x=E1 C g x:=λx=>
  (InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G (m+2)) (y:=e.toContinuousLinearMap) (x:=x)).symm
 have hr:∀a b:C,a•d+b•g=0->a=0/\b=0:=(by intro a b kf;apply ka a b;ext x;simp only[G9,C8,P,M5,hg,hf];have k7:a*E1 C d x+b*E1 C g x=E1 C (a•d+b•g) x:=(by rw[i4,J0,J0,H7,H7]);rw[k7,kf,g0]);have hw:d≠0:=(λh0=>a4 (hr 1 0 (by simp[h0])).1);have h8:0<‖d‖:=norm_pos_iff.mpr hw;let w:G (m+2):=‖d‖⁻¹•d;have k2:‖w‖=1:=(by dsimp only[w];rw[C5,W (inv_nonneg.mpr h8.le),E8 h8.ne']);let n:G (m+2) ≃ₗᵢ[C] G (m+2):=K3 (by omega) w k2;have h5:n w=C2 0 (1:C):=N9 (by omega) w k2;let o:G (m+1):=(A (m+1) (n g)).2;have hv:o≠0:=(by intro kd;set hj:C:=(n g) 0;have ho:n g=hj•n w:=(by apply(A (m+1)).injective;apply E0;{rw[A3,A3,g7,h5,PiLp.single_eq_same,P,L5]};{change o=(A (m+1) (hj•n w)).2;rw[kd,h5,X];ext i;simp[A]});have h1:n g=n (hj•w):=(by rw[X];exact ho);have hx:g=(hj*‖d‖⁻¹)•d:=(by simpa[w,F8]using n.injective h1);have h0:=hr (-(hj*‖d‖⁻¹)) 1 (by rw[hx];module);exact a4 h0.2);have h7:0<‖o‖:=norm_pos_iff.mpr hv;let hd:G (m+1):=‖o‖⁻¹•o;have k3:‖hd‖=1:=(by dsimp only[hd];rw[C5,W (inv_nonneg.mpr h7.le),E8 h7.ne']);let hb:G (m+1) ≃ₗᵢ[C] G (m+1):=K3 (by omega) hd k3;have hp:hb hd=C2 0 (1:C):=N9 (by omega) hd k3
 let l:G (m+2) ≃ₗ[C] G (m+2):=
  (A (m+1)).trans
   (((Vm C C).prodCongr hb.toLinearEquiv).trans (A (m+1)).symm)
 have hn:∀x:G (m+2),‖l x‖=‖x‖:=by
  intro x
  have hk:∀z:G (m+2),‖z‖^2=(z 0)^2+‖(A (m+1) z).2‖^2:=by
   intro z;rw[C0,Y4 (R5 λ_ _=>P6 _),J8,L1,Qk];congr 1;rw[C0,Y4 (R5 λ_ _=>P6 _)]
   rfl
  have kh:‖l x‖^2=‖x‖^2:=(by rw[hk (l x),hk x];have ke:(l x) 0=x 0:=Z _ _;have kc:(A (m+1) (l x)).2=hb (A (m+1) x).2:=(by change (A (m+1) ((A (m+1)).symm (x 0,hb (A (m+1) x).2))).2=_;rw[D]);rw[ke,kc,hb.norm_map]);nlinarith[B8 (l x),B8 x]
 let he:G (m+2) ≃ₗᵢ[C] G (m+2):=
  { toLinearEquiv:=l,norm_map':=hn }
 let R:G (m+2) ≃ₗᵢ[C] G (m+2):=n.trans he
 have k5:R d=‖d‖•C2 0 (1:C):=by
  have h1:n d=‖d‖•C2 0 (1:C):=by
   have k9:d=‖d‖•w:=by dsimp only[w];rw[F8,H0 h8.ne',H4]
   conv_lhs=>rw[k9]
   rw[X,h5]
  change he (n d)=_;rw[h1,X];congr 1;apply(A (m+1)).injective;apply E0;{rw[A3,A3];exact Z _ _};{change (A (m+1) ((A (m+1)).symm ((C2 0 (1:C):G (m+2)) 0,hb (A (m+1) (C2 0 (1:C))).2))).2=_;rw[D];have k4:(A (m+1) (C2 0 (1:C):G (m+2))).2=0:=(by ext i;simp[A]);rw[k4,y5]}
 have h6:(R g) 1=‖o‖/\∀j:Fin m,(R g) j.succ.succ=0:=by
  have hz:(A (m+1) (R g)).2=‖o‖•C2 0 (1:C):=by
   change (A (m+1) ((A (m+1)).symm ((n g) 0,hb o))).2=_;rw[D];have k8:o=‖o‖•hd:=by dsimp only[hd];rw[F8,H0 h7.ne',H4]
   conv_lhs=>rw[k8]
   rw[X,hp]
  constructor;{have:=C3 (λv:G (m+1)=>v 0) hz;simpa[A]using this};{intro j;have:=C3 (λv:G (m+1)=>v j.succ) hz;simpa[A]using this}
 have h3:∀x,f x=‖d‖*(R x) 0:=by intro x;rw[hg x,<-R.inner_map_map,k5,J0,H7,Q4,map_one,x5]
 have h4:∀x,e x=(R g) 0*(R x) 0+‖o‖*(R x) 1:=by
  intro x;rw[hf x,<-R.inner_map_map,L9,dotProduct,J8,J8];simp only[Pi.star_apply,o6]
  have k6:∑j:Fin m,(R x) j.succ.succ*(R g) j.succ.succ=0:=by
   refine L3 λj _=>?_
   rw[h6.2 j,L7]
  rw[k6,I4];simp only[Fin.succ_zero_eq_one,h6.1];ring
 refine⟨R,?_,?_⟩;{intro x;constructor;{rintro⟨h1,h2⟩;rw[h3 x]at h1;rw[h4 x]at h2;have h9:(R x) 0=0:=(mul_eq_zero.mp h1).resolve_left h8.ne';rw[h9,L7,U8]at h2;have hh:(R x) 1=0:=(mul_eq_zero.mp h2).resolve_left h7.ne';ext i;fin_cases i;{exact h9};{exact hh}};{intro k0;have h9:(R x) 0=0:=C3 (λq:G 2=>q 0) k0;have hh:(R x) 1=0:=C3 (λq:G 2=>q 1) k0;exact⟨by rw[h3 x,h9,L7],by rw[h4 x,h9,hh,L7,L7,I4]⟩}}
 . intro hl;constructor
   . intro kb
     let k1:G 2 →ₗ[C] G (m+2):=
      R.symm.toLinearMap.comp ((V m).symm.toLinearMap.comp (LinearMap.inl C (G 2) (G m)))
     refine⟨hl.comp k1,λx=>?_⟩;let hc:G (m+2):=k1 (V m (R x)).1;have hu:x-hc∈U f⊓U e:=(by have hq:(V m (R (x-hc))).1=0:=(by change (V m (R (x-R.symm ((V m).symm ((V m (R x)).1,0))))).1=0;rw[E7,R.apply_symm_apply,E7,vy,D,T4]);have h9:(R (x-hc)) 0=0:=C3 (λq:G 2=>q 0) hq;have hh:(R (x-hc)) 1=0:=C3 (λq:G 2=>q 1) hq;exact⟨by show f (x-hc)=0;rw[h3,h9,L7],by show e (x-hc)=0;rw[h4,h9,hh,L7,L7,I4]⟩);have hi:hl (x-hc)=0:=kb hu;rw[E7,sub_eq_zero]at hi;exact hi
   {rintro⟨η,kg⟩ x ⟨h1,h2⟩;show hl x=0;change f x=0 at h1;change e x=0 at h2;rw[h3 x]at h1;rw[h4 x]at h2;have h9:(R x) 0=0:=(mul_eq_zero.mp h1).resolve_left h8.ne';rw[h9,L7,U8]at h2;have hh:(R x) 1=0:=(mul_eq_zero.mp h2).resolve_left h7.ne';have k0:(V m (R x)).1=0:=(by ext i;fin_cases i;{exact h9};{exact hh});rw[kg x,k0,y5]}
private noncomputable def P4:G 2 ≃ₗᵢ[C] G 2 where
  toFun u:=d2 2 (λi:Fin 2=>if i=0 then -(u 1) else u 0)
  invFun u:=d2 2 (λi:Fin 2=>if i=0 then u 1 else -(u 0))
  map_add' u v:=by
    ext i;fin_cases i
    . change -(u 1+v 1) = -(u 1) + -(v 1);ring
    . rfl
  map_smul' r u:=by ext i;fin_cases i <;> simp[g7]
  left_inv u:=by ext i;fin_cases i <;> simp
  right_inv u:=by ext i;fin_cases i <;> simp
  norm_map' u:=by
    rw[C0,C0,U4,U4]
    congr 1;simp[L1];ring
private lemma Vi (u:G 2):(P4 u) 0 = -(u 1):=rfl
private lemma Vu (u:G 2):(P4 u) 1=u 0:=rfl
private lemma V5 (u v:G 2):E1 C (P4 u) v=u 0*v 1-u 1*v 0:=by rw[L9,dotProduct,U4];simp only[o6,Vi,Vu];ring
private noncomputable def C6 (d:A5 (G 2)):C:=(O (d∩A1 (0:G 2) 1)).toReal/(O (A1 (0:G 2) 1)).toReal
private lemma Y6:0<(O (A1 (0:G 2) 1)).toReal:=C1 (H8 0 1) ⟨0,K1 j6 R9 (G8 U2)⟩
private lemma Qd (d:A5 (G 2)):0≤ C6 d:=O0 G7 Y6.le
private lemma jh:C6 w3=1:=by dsimp only[C6];rw[Set.univ_inter,d3 Y6.ne']
private lemma c7 (d:G 2 ≃ₗᵢ[C] G 2)(e:A5 (G 2)):C6 (d '' e)=C6 e:=by dsimp only[C6];congr 1;have f:(d '' e)∩A1 (0:G 2) 1=d.symm ⁻¹' (e∩A1 (0:G 2) 1):=(by ext x;simp only[mem_inter_iff,C7,J6,B1,B5];constructor;{rintro⟨⟨y,hy,rfl⟩,l⟩;refine⟨by rwa[d.symm_apply_apply],?_⟩;rwa[d.symm_apply_apply,<-d.norm_map y]};{rintro⟨g,j⟩;exact⟨⟨d.symm x,g,d.apply_symm_apply x⟩,by rwa[d.symm.norm_map]at j⟩});rw[f,d.symm.measurePreserving.measure_preimage_emb d.symm.toHomeomorph.measurableEmbedding]
private lemma zc (d:A5 (G 2)):C6 ((λu=>-u) '' d)=C6 d:=by
 let e:G 2 ≃ₗᵢ[C] G 2:=
  { toFun:=λx=>-x,invFun:=λx=>-x,left_inv:=I5,right_inv:=I5,
    map_add':=neg_add,map_smul':=λr x=>by simp,norm_map':=i3 }
 exact c7 e d
private lemma R4 {e d:A5 (G 2)}(_hAm:N8 e)(h2:N8 d)(h0:O (e∩d)=0):C6 (e∪d)=C6 e+C6 d:=by
 dsimp only[C6];rw[<-add_div];congr 1;let f:=A1 (0:G 2) 1
 have l:O (e∩f)≠⊤:=
  (M6 (G0 e5) (H8 0 1).measure_lt_top).ne
 have j:O (d∩f)≠⊤:=
  (M6 (G0 e5) (H8 0 1).measure_lt_top).ne
 have g:O ((e∩f)∩(d∩f))=0:=
  L6 (λx o=>Set.mem_inter o.1.1 o.2.1) h0
 have h3:(e∪d)∩f=(e∩f)∪(d∩f):=Set.union_inter_distrib_right e d f;have n:O ((e∩f)∪(d∩f))=O (e∩f)+O (d∩f):=(by have m:N8 (d∩f):=h2.inter Metric.isClosed_closedBall.measurableSet;have w:=measure_union_add_inter (μ:=O) (e∩f) m;rw[g,I4]at w;exact w);rw[h3,n,ENNReal.toReal_add l j]
private lemma j2 {η : E5 2}(w : η≠0):C6 {u:G 2|η u≤0}=1/2:=by
 let d:={u:G 2|η u≤0};have o:N8 d:=(X2 (Y η) A9).measurableSet;have e:(λu=>-u) '' d={u:G 2|0≤ η u}:=(by ext u;simp only[C7,d,D1];exact⟨λ⟨v,hv,h⟩=>by rw[<-h,G4];linarith,λhu=>⟨-u,by simp;linarith,I5 u⟩⟩);have n:d∪((λu=>-u) '' d)=w3:=by rw[e];ext u;simp only[d,mem_union,D1,m6,iff_true];exact y7 (η u) 0
 have g:O (d∩((λu=>-u) '' d))=0:=by
  rw[e]
  have j:U η≠⊤:=by
   intro m;apply w;ext u;have:u∈U η:=by rw[m];trivial
   exact this
  exact L6 (λu ⟨h1,h2⟩=>by
   show η u=0;have h1' : η u≤0:=h1;have h2':0≤ η u:=h2;linarith)
   (O8 O (U η) j)
 have f:N8 ((λu=>-u) '' d):=(by rw[e];exact(X2 A9 (Y η)).measurableSet);have l:=R4 o f g;rw[n,jh,zc]at l;linarith
private lemma jc {g f:E5 2}(hd:∀a b:C,a•g+b•f=0->a=0/\b=0):0< C6 {u:G 2|g u≤0/\f u≤0}/\C6 {u:G 2|g u≤0/\f u≤0}<1/2:=by
 have h7:g≠0:=(λh0=>a4 (hd 1 0 (by simp[h0])).1);have k1:f≠0:=(λh0=>a4 (hd 0 1 (by simp[h0])).2);let Φ : G 2 →ₗ[C] C × C:=g.prod f
 have he:Function.Surjective Φ:=by
  have kc:U Φ = ⊥:=by
   by_contra hn;have kd:∃v:G 2,v≠0/\g v=0/\f v=0:=(by obtain⟨v,hw,j⟩:=V0 hn;have hq : Φ v=0:=hw;exact⟨v,j,C3 Qg hq,C3 Zx hq⟩);obtain⟨v,j,hk,k0⟩:=kd;let w:=P4 v;have k7:w≠0:=λh0=>j (by simpa[w]using C3 P4.symm h0)
   have k2:∀u:G 2,(E1 C w u)=0->∃t:C,u=t•v:=by
    intro u hu;have ho:v 0*u 1-v 1*u 0=0:=by rwa[<-V5]
    by_cases hj:v 0=0
    . have hv1':v 1≠0:=λh1=>j (by ext i;fin_cases i <;> assumption)
      refine⟨u 1/v 1,?_⟩;ext i;fin_cases i;{change u 0=(u 1/v 1)*v 0;rw[hj,L7];rw[hj,Qc,zero_sub,neg_eq_zero]at ho;exact(mul_eq_zero.mp ho).resolve_left hv1'};{simp[N2 _ hv1']}
    {refine⟨u 0/v 0,?_⟩;ext i;fin_cases i;{simp[N2 _ hj]};{simp;field_simp[hj];linarith}}
   have hz:∃h9:C,∀u,g u=h9*E1 C w u:=by
    refine⟨g w/‖w‖^2,λu=>?_⟩;have hv:E1 C w w=‖w‖^2:=G2 w;have hg:‖w‖^2≠0:=vj 2 (norm_ne_zero_iff.mpr k7);have m:E1 C w (u-(E1 C w u/‖w‖^2)•w)=0:=(by rw[m5,F6,hv,N2 _ hg,T4]);obtain⟨t,ht⟩:=k2 _ m;have h6:u=t•v+(E1 C w u/‖w‖^2)•w:=eq_add_of_sub_eq ht
    conv_lhs=>rw[h6]
    rw[B4,X,X,hk,Z2,U8,P];ring
   have hp:∃h8:C,∀u,f u=h8*E1 C w u:=by
    refine⟨f w/‖w‖^2,λu=>?_⟩;have hv:E1 C w w=‖w‖^2:=G2 w;have hg:‖w‖^2≠0:=vj 2 (norm_ne_zero_iff.mpr k7);have m:E1 C w (u-(E1 C w u/‖w‖^2)•w)=0:=(by rw[m5,F6,hv,N2 _ hg,T4]);obtain⟨t,ht⟩:=k2 _ m;have h6:u=t•v+(E1 C w u/‖w‖^2)•w:=eq_add_of_sub_eq ht
    conv_lhs=>rw[h6]
    rw[B4,X,X,k0,Z2,U8,P];ring
   obtain⟨h9,hh⟩:=hz;obtain⟨h8,k4⟩:=hp;have ka:=hd h8 (-h9) (by ext u;simp[hh u,k4 u];ring);apply h7;ext u;rw[hh u,neg_eq_zero.mp ka.2,Qc];rfl
  have n:F0 C (G 2)=F0 C (C × C):=by rw[C9,Qh,w5]
  exact(LinearMap.injective_iff_surjective_of_finrank_eq_finrank n).mp
   (LinearMap.ker_eq_bot.mp kc)
 have h3:∀{a b:C},a≠0->b≠0->0< C6 {u:G 2|a*g u<0/\b*f u<0}:=by
  intro a b ha hb;obtain⟨o,hi⟩:=he (-a,-b);have hk:g o = -a:=C3 Qg hi;have k0:f o = -b:=C3 Zx hi;have j:o≠0:=λh0=>ha (by rw[h0,y5]at hk;linarith)
  let l:G 2:=(2*‖o‖)⁻¹•o;have hf:l∈{u:G 2|a*g u<0/\b*f u<0}∩A7 (0:G 2) 1:=(by have h5:0<(2*‖o‖)⁻¹:=(by positivity);refine⟨⟨?_,?_⟩,?_⟩;{simp only[l,X,P,hk];nlinarith[sq_pos_of_ne_zero ha]};{simp only[l,X,P,k0];nlinarith[sq_pos_of_ne_zero hb]};{rw[A4,B5,C5,W h5.le,mul_inv,j1,E8 (norm_ne_zero_iff.mpr j),L5];norm_num})
  have k5:T1 ({u:G 2|a*g u<0/\b*f u<0}∩A7 (0:G 2) 1):=
   ((d6 (continuous_const.mul (Y g)) A9).inter (d6 (continuous_const.mul (Y f)) A9)).inter
    R9
  obtain⟨r,hr,k3⟩:=H2.mp k5 l hf;have h4:A1 l (r/2)⊆{u:G 2|a*g u<0/\b*f u<0}∩A1 (0:G 2) 1:=by intro x hx;have k6:=k3 (Metric.closedBall_subset_ball (by linarith) hx);exact⟨k6.1,j6 k6.2⟩
  have hc:0<(O ({u:G 2|a*g u<0/\b*f u<0}∩A1 (0:G 2) 1)).toReal:=by
   have n:O ({u:G 2|a*g u<0/\b*f u<0}∩A1 (0:G 2) 1)≠⊤:=
    (M6 (G0 e5) (H8 0 1).measure_lt_top).ne
   have hl:0<(O (A1 l (r/2))).toReal:=
    C1 (H8 _ _)
     ⟨l,K1 j6 R9 (G8 (by linarith))⟩
   exact D9 hl (H6 n (G0 h4))
  exact M3 hc Y6
 constructor
 . have h5:=h3 (a:=1) (b:=1) a4 a4
   have h4:{u:G 2|1*g u<0/\1*f u<0}⊆{u:G 2|g u≤0/\f u≤0}:=
    λu ⟨h1,h2⟩=>⟨by linarith,by linarith⟩
   have n:O ({u:G 2|g u≤0/\f u≤0}∩A1 (0:G 2) 1)≠⊤:=
    (M6 (G0 e5) (H8 0 1).measure_lt_top).ne
   have kg:C6 {u:G 2|1*g u<0/\1*f u<0}≤ C6 {u:G 2|g u≤0/\f u≤0}:=
    f5 (H6 n (G0 (jf _ h4)))
     Y6.le
   exact D9 h5 kg
 . let e:={u:G 2|g u≤0/\f u≤0};let d:={u:G 2|g u≤0/\0≤ f u}
   have ki:N8 e:=
    ((X2 (Y g) A9).inter (X2 (Y f) A9)).measurableSet
   have kh:N8 d:=
    ((X2 (Y g) A9).inter (X2 A9 (Y f))).measurableSet
   have kj:O (e∩d)=0:=by
    have k8:U f≠⊤:=by
     intro kb;apply k1;ext u;have:u∈U f:=by rw[kb];trivial
     exact this
    exact L6 (λu ⟨h1,h2⟩=>by show f u=0;linarith[h1.2,h2.2])
     (O8 O (U f) k8)
   have kf:e∪d={u:G 2|g u≤0}:=(by ext u;simp only[e,d,mem_union,D1];exact⟨λh=>h.elim And.left And.left,λh=>(y7 (f u) 0).imp (λh2=>⟨h,h2⟩) (λh2=>⟨h,h2⟩)⟩);have k9:=R4 ki kh kj;rw[kf,j2 h7]at k9
   have ke:0< C6 d:=by
    have h5:=h3 (a:=1) (b:=-1) a4 (by norm_num)
    have h4:{u:G 2|1*g u<0/\(-1)*f u<0}⊆d:=
     λu ⟨h1,h2⟩=>⟨by linarith,by linarith⟩
    have n:O (d∩A1 (0:G 2) 1)≠⊤:=
     (M6 (G0 e5) (H8 0 1).measure_lt_top).ne
    exact D9 h5 (f5 (H6 n (G0 (jf _ h4))) Y6.le)
   linarith
private lemma b5 {g j:E5 2}(n:∀a b:C,a•g+b•j=0->a=0/\b=0):∃! q:G 2,g q=1/\j q=1:=by
 let e:G 2:=(InnerProductSpace.toDual C (G 2)).symm g.toContinuousLinearMap;let f:G 2:=(InnerProductSpace.toDual C (G 2)).symm j.toContinuousLinearMap;have h1:∀u,g u=e 0*u 0+e 1*u 1:=(λu=>by have h:=(InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G 2) (y:=g.toContinuousLinearMap) (x:=u)).symm;change g u=E1 C e u at h;rw[h,L9,dotProduct,U4];simp only[Pi.star_apply,o6];ring);have h2:∀u,j u=f 0*u 0+f 1*u 1:=(λu=>by have h:=(InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G 2) (y:=j.toContinuousLinearMap) (x:=u)).symm;change j u=E1 C f u at h;rw[h,L9,dotProduct,U4];simp only[Pi.star_apply,o6];ring);let d:C:=e 0*f 1-e 1*f 0
 have hD:d≠0:=by
  intro o;by_cases l:e 0=0
  . by_cases m:e 1=0;{have h0:=n 1 0 (by ext u;simp[h1 u,l,m]);exact a4 h0.1}
    . have h4:f 0=0:=by
       dsimp only[d]at o;rw[l,Qc,zero_sub,neg_eq_zero]at o;exact(mul_eq_zero.mp o).resolve_left m
      have h0:=n (f 1) (-e 1) (by ext u;simp[h1 u,h2 u,l,h4];ring);exact m (neg_eq_zero.mp h0.2)
  . have h0:=n (f 0) (-e 0) (by
     ext u;simp only[G9,C8,P,M5,h1 u,h2 u];have h5:f 0*(e 0*u 0+e 1*u 1) + -e 0*(f 0*u 0+f 1*u 1) = -u 1*d:=by dsimp only[d];ring
     rw[h5,o,L7])
    exact l (neg_eq_zero.mp h0.2)
 let q:G 2:=d2 2 (λi:Fin 2=>if i=0 then (f 1-e 1)/d else (e 0-f 0)/d);refine⟨q,⟨?_,?_⟩,?_⟩;{rw[h1 q];change e 0*((f 1-e 1)/d)+e 1*((e 0-f 0)/d)=1;field_simp[hD];dsimp only[d];ring};{rw[h2 q];change f 0*((f 1-e 1)/d)+f 1*((e 0-f 0)/d)=1;field_simp[hD];dsimp only[d];ring};{intro q' ⟨w,h3⟩;rw[h1 q']at w;rw[h2 q']at h3;ext i;fin_cases i;{change q' 0=(f 1-e 1)/d;apply eq_div_of_mul_eq hD;dsimp only[d];linear_combination f 1*w-e 1*h3};{change q' 1=(e 0-f 0)/d;apply eq_div_of_mul_eq hD;dsimp only[d];linear_combination -f 0*w+e 0*h3}}
private lemma e6 {j:A6 (G 2)}(h0:(0:G 2)∈M (H C (j:A5 (G 2)))){q:G 2}(m:q∈H C (j:A5 (G 2))){e f d:E5 2}(h1:e∈J j)(h2:f∈J j)(h3:d∈J j)(w:e q=1)(h4:f q=1)(h9:d q=1):e=f\/e=d\/f=d:=by
 by_contra l;push Not at l;obtain⟨h6,hb,h5⟩:=l;have o:=X0 h0 h1 h2 h3 h6 hb h5 ⟨q,m,w,h4,h9⟩
 have h8:LinearIndependent C ![e,f,d]:=by
  rw[Fintype.linearIndependent_iff];intro g hg;have n:g 0•e+g 1•f+g 2•d=0:=(by simpa[Kr,g6]using hg);obtain⟨h0',h1',h2'⟩:=o (g 0) (g 1) (g 2) n;intro i;fin_cases i <;> assumption
 have hcard:=h8.fintype_card_le_finrank;have h7:F0 C (E5 2)=2:=(by rw[Module.finrank_linearMap,C9,w5,L5]);simp[h7]at hcard
private lemma o0 {l:A6 (G 2)}(h0:(0:G 2)∈M (H C (l:A5 (G 2))))(kz:∀v∈l,-v∈l){he:A6 (G 2)}(h7:∀q:G 2,q∈he↔q∈H C (l:A5 (G 2))/\∃hb∈J l,∃hk∈J l,hb≠hk/\hb q=1/\hk q=1){η : E5 2}(k6 : η∈J l):∃o n:G 2,o≠n/\he.filter (λq=>η q=1)={o,n}/\∀p∈H C (l:A5 (G 2)),η p=1->∃j:C,0≤ j/\j≤1/\p=j•o+(1-j)•n:=by
 classical
 let kl:=H C (l:A5 (G 2));have ko:C4 kl:=l.finite_toSet.isCompact_convexHull (𝕜:=C);let w:G 2:=(InnerProductSpace.toDual C (G 2)).symm η.toContinuousLinearMap
 have hn:∀u,η u=E1 C w u:=λu=>
  (InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G 2) (y:=η.toContinuousLinearMap) (x:=u)).symm
 have k8:w≠0:=(by intro h0';apply F2 (by omega) (F3.mp k6);ext u;rw[hn u,h0',g0];rfl);let e:G 2:=P4 w;have m:e≠0:=(λh0'=>k8 (by simpa[e]using C3 P4.symm h0'));have h5 : η e=0:=(by rw[hn e,O1,V5];ring);have k3:∀u:G 2,η u=0->∃t:C,u=t•e:=(by intro u hu;have ka:w 0*u 0+w 1*u 1=0:=(by rw[hn u,L9,dotProduct,U4]at hu;simp only[Pi.star_apply,o6]at hu;linarith);have kh:w 0^2+w 1^2≠0:=(by intro h0';apply k8;ext i;fin_cases i;{change w 0=0;nlinarith[P6 (w 0),P6 (w 1)]};{change w 1=0;nlinarith[P6 (w 0),P6 (w 1)]});refine⟨(w 0*u 1-w 1*u 0)/(w 0^2+w 1^2),?_⟩;ext i;fin_cases i;{change u 0=((w 0*u 1-w 1*u 0)/(w 0^2+w 1^2)) * -(w 1);field_simp[kh];linear_combination w 0*ka};{change u 1=((w 0*u 1-w 1*u 0)/(w 0^2+w 1^2))*w 0;field_simp[kh];linear_combination w 1*ka});obtain⟨q₀,k2,h6,hz⟩:=K7 (by omega) h0 k6;let hd:A5 (G 2):={q∈kl|η q=1}
 have k1:C4 hd:=
  ko.inter_right (isClosed_eq (Y η) A9)
 have hx:hd.Nonempty:=⟨q₀,k2,h6⟩;let d:G 2->C:=(λq=>E1 C e (q-q₀))
 obtain⟨o,hl,hf⟩:=k1.exists_isMinOn hx
  ((x2 C e).continuous.comp (continuous_id.sub A9)).continuousOn
 obtain⟨n,hq,hh⟩:=k1.exists_isMaxOn hx
  ((x2 C e).continuous.comp (continuous_id.sub A9)).continuousOn
 have h9:T1 (⋂g∈(J l).erase η,{q:G 2|g q<1}):=
  P7 λg _=>
   d6 (Y g) A9
 have k4:q₀∈⋂g∈(J l).erase η,{q:G 2|g q<1}:=(by simp only[W5,D1,J5];intro g ⟨kf,h4⟩;exact hz g h4 kf);obtain⟨ρ,li,hr⟩:=H2.mp h9 q₀ k4;let δ : C:=ρ / (2*‖e‖);have kg:0< δ:=by have:0<‖e‖:=norm_pos_iff.mpr m;positivity
 have kq:q₀ + δ•e∈hd:=by
  refine⟨(A0 h0 _).mpr λg h4=>?_,by rw[B4,X,h6,h5,Z2,I4]⟩;by_cases h3:g = η;{rw[h3,B4,X,h6,h5,Z2,I4]}
  . have hc:q₀ + δ•e∈A7 q₀ ρ:=by
     rw[A4,B9,G5,C5,W kg.le];dsimp only[δ];field_simp[(norm_pos_iff.mpr m).ne'];linarith
    have hm:=hr hc;simp only[W5,D1,J5]at hm;exact(hm g ⟨h3,h4⟩).le
 have kp:q₀ - δ•e∈hd:=by
  refine⟨(A0 h0 _).mpr λg h4=>?_,by rw[E7,X,h6,h5,Z2,N0]⟩;by_cases h3:g = η;{rw[h3,E7,X,h6,h5,Z2,N0]}
  . have hc:q₀ - δ•e∈A7 q₀ ρ:=by
     rw[A4,B9,x4,i3,C5,W kg.le];dsimp only[δ];field_simp[(norm_pos_iff.mpr m).ne'];linarith
    have hm:=hr hc;simp only[W5,D1,J5]at hm;exact(hm g ⟨h3,h4⟩).le
 have hj:d o< d n:=(by have h1:d o≤ d (q₀ - δ•e):=hf kp;have h2:d (q₀ + δ•e)≤ d n:=hh kq;have hp:d (q₀ + δ•e) = δ * ‖e‖^2:=(by dsimp only[d];rw[G5,F6,G2]);have hm:d (q₀ - δ•e) = -(δ * ‖e‖^2):=(by dsimp only[d];rw[x4,inner_neg_right,F6,G2]);have hw:0<‖e‖^2:=Zq (norm_pos_iff.mpr m) 2;nlinarith);have hv:o≠n:=(λh=>ne_of_lt hj (C3 d h))
 have h8:∀(q:G 2) (s:C),s≠0->q∈hd->(∀ε : C,0< ε->q+(ε * s)•e∉hd)->q∈he:=by
  intro q s hs ho l2;by_contra kv
  have k9:∀g∈(J l).erase η,g q<1:=by
   intro g h4;obtain⟨kf,hi⟩:=J5.mp h4;have lc:g q≤1:=(A0 h0 q).mp ho.1 g hi;exact G1 lc λh3=>kv ((h7 q).mpr ⟨ho.1,η,k6,g,hi,kf.symm,ho.2,h3⟩)
  have kw:q∈⋂g∈(J l).erase η,{p:G 2|g p<1}:=(by simp only[W5,D1];exact k9);obtain⟨r,lk,km⟩:=H2.mp h9 q kw;let ε : C:=r/(2 * |s| * ‖e‖);have kn:0< ε:=(by have:0< |s|:=abs_pos.mpr hs;have:0<‖e‖:=norm_pos_iff.mpr m;positivity);apply l2 ε kn;refine⟨(A0 h0 _).mpr λg h4=>?_,by rw[B4,X,ho.2,h5,Z2,I4]⟩;by_cases h3:g = η;{rw[h3,B4,X,ho.2,h5,Z2,I4]}
  . have hc:q+(ε * s)•e∈A7 q r:=by
     rw[A4,B9,G5,C5,L1,Ja,Q0 kn];dsimp only[ε];have h1 : |s|≠0:=(abs_pos.mpr hs).ne';have h2:‖e‖≠0:=(norm_pos_iff.mpr m).ne';field_simp[h1,h2];linarith
    have hm:=km hc;simp only[W5,D1,J5]at hm;exact(hm g ⟨h3,h4⟩).le
 have ks:o∈he:=h8 o (-1) (by norm_num) hl λε la hi=>by
  have h1:d o≤ d (o+(ε * -1)•e):=hf hi
  have h2:d (o+(ε * -1)•e)=d o - ε * ‖e‖^2:=by
   dsimp only[d];have h3:o+(ε * -1)•e-q₀ = (o-q₀) - ε•e:=by module
   rw[h3,m5,F6,G2]
  have hw:0<‖e‖^2:=Zq (norm_pos_iff.mpr m) 2;nlinarith
 have kt:n∈he:=h8 n 1 a4 hq λε la hi=>by
  have h1:d (n+(ε * 1)•e)≤ d n:=hh hi
  have h2:d (n+(ε * 1)•e)=d n + ε * ‖e‖^2:=by
   dsimp only[d];have h3:n+(ε * 1)•e-q₀ = (n-q₀) + ε•e:=by module
   rw[h3,y8,F6,G2]
  have hw:0<‖e‖^2:=Zq (norm_pos_iff.mpr m) 2;nlinarith
 have k0:∀p∈hd,p=q₀ + (d p/‖e‖^2)•e:=(by intro p hp;obtain⟨t,ht⟩:=k3 (p-q₀) (by rw[E7,hp.2,h6,T4]);have l8:d p=t*‖e‖^2:=(by dsimp only[d];rw[ht,F6,G2]);have hw:‖e‖^2≠0:=vj 2 (norm_ne_zero_iff.mpr m);have ku:t=d p/‖e‖^2:=eq_div_of_mul_eq hw l8.symm;rw[<-ku,<-ht,Qm])
 have kb:∀p∈hd,∃j:C,0≤ j/\j≤1/\p=j•o+(1-j)•n:=by
  intro p hp;have lh:d o≤ d p:=hf hp;have lg:d p≤ d n:=hh hp;let j:C:=(d n-d p)/(d n-d o);refine⟨j,O0 (by linarith) (by linarith),(Y3 (by linarith)).mpr (by linarith),?_⟩;rw[k0 p hp,k0 o hl,k0 n hq];have hw:‖e‖^2≠0:=vj 2 (norm_ne_zero_iff.mpr m);have kj:j*(d o/‖e‖^2)+(1-j)*(d n/‖e‖^2)=d p/‖e‖^2:=by dsimp only[j];field_simp[hw,(sub_ne_zero.mpr (ne_of_gt hj))];ring
  calc q₀ + (d p/‖e‖^2)•e
        = (j+(1-j))•q₀ + (j*(d o/‖e‖^2)+(1-j)*(d n/‖e‖^2))•e:=by
         rw[kj];simp
   _=j•(q₀ + (d o/‖e‖^2)•e)+(1-j)•(q₀ + (d n/‖e‖^2)•e):=by module
 refine⟨o,n,hv,?_,λp kk l4=>kb p ⟨kk,l4⟩⟩;ext q;simp only[B,B2,S];constructor
 . rintro⟨l0,kd⟩;have ho:q∈hd:=⟨((h7 q).mp l0).1,kd⟩;obtain⟨j,kr,kx,hg⟩:=kb q ho;by_cases h0':j=0;{exact Or.inr (by rw[hg,h0'];simp)}
   . by_cases h1':j=1;{exact Or.inl (by rw[hg,h1'];simp)}
     . exfalso;have l3:0< j:=G1 kr (Ne.symm h0');have l6:j<1:=G1 kx h1';obtain⟨_,hb,ki,hk,ke,ky,l9,lb⟩:=(h7 q).mp l0
       obtain⟨g,h4,hne',k5⟩:∃g∈J l,g≠η/\g q=1:=by
        by_cases h:hb = η;{exact⟨hk,ke,λh3=>ky (h.trans h3.symm),lb⟩};{exact⟨hb,ki,h,l9⟩}
       have lf:g o≤1:=(A0 h0 o).mp hl.1 g h4;have lj:g n≤1:=(A0 h0 n).mp hq.1 g h4;have l5:j*g o+(1-j)*g n=1:=(by have:=C3 g hg;simpa[k5,B4,X,P]using this.symm);have ld:g o=1:=(by nlinarith);have l7:g n=1:=by nlinarith
       have l1:=K9 (by omega) h0 kz k6 h4 hne'.symm (by
        intro h3;have kc:=C3 (λf:E5 2=>f q) h3;simp only[B3,kd,k5]at kc;norm_num at kc)
       obtain⟨_,_,k7⟩:=b5 l1;exact hv ((k7 o ⟨hl.2,ld⟩).trans (k7 n ⟨hq.2,l7⟩).symm)
 {rintro (rfl|rfl);{exact⟨ks,hl.2⟩};{exact⟨kt,hq.2⟩}}
private lemma vd {h5:A6 (G 2)}
    (h0:(0:G 2)∈M (H C (h5:A5 (G 2))))
    (kg:∀v∈h5,-v∈h5)
    {q:G 2} (hp:q∈H C (h5:A5 (G 2)))
    {m j:E5 2} (h7:m∈J h5) (h6:j∈J h5)
    (ki:m≠j) (h1:m q=1) (h2:j q=1) :
    let hv:=H C (h5:A5 (G 2))
    let h4:A5 (G 2):={u:G 2|∀η∈J h5,η q=1->η u≤0}
    let h3:A5 (G 2):={u:G 2|∀p∈hv,E1 C u p≤ E1 C u q}
    0< C6 h4/\C6 h4<1/2 /\
      C6 h4+C6 h3=1/2:=by
 classical
 intro hv h4 h3;have k9:m≠-j:=(by intro h8;have kb:=C3 (λf:E5 2=>f q) h8;simp only[B3,h1,h2]at kb;norm_num at kb);have hr:=K9 (by omega) h0 kg h7 h6 ki k9;have hb:m≠0:=F2 (by omega) (F3.mp h7);have hl:j≠0:=F2 (by omega) (F3.mp h6)
 have hi:∀η∈J h5,η q=1↔η = m\/η = j:=by
  intro η hc;constructor;{intro hq;rcases e6 h0 hp h7 h6 hc h1 h2 hq with h|h|h;{exact absurd h ki};{exact Or.inl h.symm};{exact Or.inr h.symm}}
  . rintro (rfl|rfl) <;> assumption
 have ho:h4={u:G 2|m u≤0/\j u≤0}:=(by ext u;simp only[h4,D1];exact⟨λh=>⟨h m h7 h1,h j h6 h2⟩,λ⟨kw,ku⟩ η hc hq=>((hi η hc).mp hq).elim (λh=>h▸kw) (λh=>h▸ku)⟩);rw[ho];obtain⟨kp,ky⟩:=jc hr;refine⟨kp,ky,?_⟩;let n:G 2:=(InnerProductSpace.toDual C (G 2)).symm m.toContinuousLinearMap;let l:G 2:=(InnerProductSpace.toDual C (G 2)).symm j.toContinuousLinearMap
 have o:∀u,m u=E1 C n u:=λu=>
  (InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G 2) (y:=m.toContinuousLinearMap) (x:=u)).symm
 have w:∀u,j u=E1 C l u:=λu=>
  (InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G 2) (y:=j.toContinuousLinearMap) (x:=u)).symm
 have ke:∀u,m u=n 0*u 0+n 1*u 1:=(λu=>by rw[o u,L9,dotProduct,U4];simp only[Pi.star_apply,o6];ring);have kh:∀u,j u=l 0*u 0+l 1*u 1:=(λu=>by rw[w u,L9,dotProduct,U4];simp only[Pi.star_apply,o6];ring);let d:C:=n 0*l 1-n 1*l 0
 have hD:d≠0:=by
  intro k1;by_cases hk:n 0=0
  . by_cases hw:n 1=0;{exact hb (by ext u;simp[ke u,hk,hw])}
    . have kn:l 0=0:=by
       dsimp only[d]at k1;rw[hk,Qc,zero_sub,neg_eq_zero]at k1;exact(mul_eq_zero.mp k1).resolve_left hw
      have h0':=hr (l 1) (-n 1) (by ext u;simp[ke u,kh u,hk,kn];ring);exact hw (neg_eq_zero.mp h0'.2)
  . have h0':=hr (l 0) (-n 0) (by
     ext u;simp only[G9,C8,P,M5,ke u,kh u];have h8:l 0*(n 0*u 0+n 1*u 1) + -n 0*(l 0*u 0+l 1*u 1) = -u 1*d:=by dsimp only[d];ring
     rw[h8,k1,L7])
    exact hk (neg_eq_zero.mp h0'.2)
 have h9:∀u:G 2,
  let a:=(u 0*l 1-u 1*l 0)/d;let b:=(n 0*u 1-n 1*u 0)/d
  u=a•n+b•l/\a*d = -(E1 C (P4 l) u)/\b*d=E1 C (P4 n) u:=by
  intro u a b;refine⟨?_,?_,?_⟩;{ext i;fin_cases i;{change u 0=a*n 0+b*l 0;dsimp only[a,b];field_simp[hD];dsimp only[d];ring};{change u 1=a*n 1+b*l 1;dsimp only[a,b];field_simp[hD];dsimp only[d];ring}};{dsimp only[a];rw[N2 _ hD,V5];ring};{dsimp only[b];rw[N2 _ hD,V5]}
 have hz:h3={u:G 2|0≤(u 0*l 1-u 1*l 0)/d/\0≤(n 0*u 1-n 1*u 0)/d}:=by
  ext u;simp only[h3,D1];obtain⟨hj,_,_⟩:=h9 u;set a:=(u 0*l 1-u 1*l 0)/d;set b:=(n 0*u 1-n 1*u 0)/d;constructor
  . intro kx;let hx:G 2:=(-d⁻¹)•P4 n;let hu:G 2:=d⁻¹•P4 l;have k7:m hx=0:=(by rw[o,F6,O1,V5];ring);have k4:j hx = -1:=by rw[w,F6,O1,V5];change (-d⁻¹)*d = -1;field_simp[hD]
    have k5:m hu = -1:=by
     rw[o,F6,O1,V5];have:l 0*n 1-l 1*n 0 = -d:=by dsimp only[d];ring
     rw[this];field_simp[hD]
    have k6:j hu=0:=by rw[w,F6,O1,V5];ring
    have ka:T1 (⋂η∈((J h5).erase m).erase j,{p:G 2|η p<1}):=
     P7 λη _=>
      d6 (Y η) A9
    have kj:q∈⋂η∈((J h5).erase m).erase j,{p:G 2|η p<1}:=by
     simp only[W5,D1,J5];intro η ⟨km,kk,hc⟩;have hf:=(A0 h0 q).mp hp η hc;exact G1 hf λh8=>((hi η hc).mp h8).elim kk km
    obtain⟨ρ,l1,k8⟩:=H2.mp ka q kj
    have k2:∀v:G 2,m v≤0->j v≤0->E1 C u v≤0:=by
     intro v k3 k0;let ε : C:=ρ / (2*(‖v‖+1));have ko:0< ε:=by positivity
     have kq:q + ε•v∈hv:=by
      rw[A0 h0];intro η hc;by_cases h1' : η = m;{rw[h1',B4,X,P,h1];nlinarith}
      . by_cases h2' : η = j;{rw[h2',B4,X,P,h2];nlinarith}
        . have kf:q + ε•v∈A7 q ρ:=by
           rw[A4,B9,G5,C5,W ko.le];have hlt':‖v‖<‖v‖+1:=by linarith
           have hpos':0<‖v‖+1:=(by positivity);dsimp only[ε]
           calc ρ / (2*(‖v‖+1))*‖v‖< ρ / (2*(‖v‖+1))*(‖v‖+1):=
                 Z6 hlt' (by positivity)
            _ = ρ / 2:=by field_simp[hpos'.ne']
            _< ρ:=by linarith
          have hm:=k8 kf;simp only[W5,D1,J5]at hm;exact(hm η ⟨h2',h1',hc⟩).le
     have hf:=kx (q + ε•v) kq;rw[y8,F6]at hf;nlinarith
    have hg:0≤ b:=(by have hf:=k2 hx (by linarith) (by linarith);rw[hj,i4,J0,J0,H7,H7,<-o,<-w,k7,k4]at hf;linarith);have hh:0≤ a:=(by have hf:=k2 hu (by linarith) (by linarith);rw[hj,i4,J0,J0,H7,H7,<-o,<-w,k5,k6]at hf;linarith);exact⟨hh,hg⟩
  {rintro⟨hh,hg⟩ p hn;rw[hj,i4,i4,J0,J0,J0,J0,H7,H7,<-o,<-w,<-o,<-w,h1,h2];have l3:=(A0 h0 p).mp hn m h7;have l2:=(A0 h0 p).mp hn j h6;nlinarith}
 have kc:C6 h3=C6 {v:G 2|m v≤0/\0≤ j v}:=by
  rcases Z0 hD with he|hd
  . have h8:h3=P4 '' {v:G 2|m v≤0/\0≤ j v}:=by
     rw[hz];ext u;simp only[D1,C7];obtain⟨_,ks,kd⟩:=h9 u;constructor;{rintro⟨hh,hg⟩;refine⟨P4.symm u,⟨?_,?_⟩,P4.apply_symm_apply u⟩;{rw[o,<-P4.inner_map_map,P4.apply_symm_apply,<-kd];exact S8 hg he.le};{rw[w,<-P4.inner_map_map,P4.apply_symm_apply];have:(u 0*l 1-u 1*l 0)/d*d≤0:=S8 hh he.le;linarith}};{rintro⟨v,⟨k3,k0⟩,rfl⟩;rw[o,<-P4.inner_map_map]at k3;rw[w,<-P4.inner_map_map]at k0;have h1':(P4 v) 0*l 1-(P4 v) 1*l 0 = -(E1 C (P4 l) (P4 v)):=(by rw[V5];ring);have h2':n 0*(P4 v) 1-n 1*(P4 v) 0=E1 C (P4 n) (P4 v):=(by rw[V5]);exact⟨div_nonneg_of_nonpos (by linarith) he.le,div_nonneg_of_nonpos (by linarith) he.le⟩}
    rw[h8,c7]
  . have h8:h3=P4 '' ((λv=>-v) '' {v:G 2|m v≤0/\0≤ j v}):=by
     rw[hz];ext u;simp only[D1,C7];obtain⟨_,ks,kd⟩:=h9 u;constructor;{rintro⟨hh,hg⟩;refine⟨P4.symm u,⟨-(P4.symm u),⟨?_,?_⟩,I5 _⟩,P4.apply_symm_apply u⟩;{rw[G4,o,<-P4.inner_map_map,P4.apply_symm_apply,<-kd];have:0≤(n 0*u 1-n 1*u 0)/d*d:=S2 hg hd.le;linarith};{rw[G4,w,<-P4.inner_map_map,P4.apply_symm_apply];have:0≤(u 0*l 1-u 1*l 0)/d*d:=S2 hh hd.le;linarith}};{rintro⟨_,⟨v,⟨k3,k0⟩,rfl⟩,rfl⟩;rw[o,<-P4.inner_map_map]at k3;rw[w,<-P4.inner_map_map]at k0;have h1':(P4 (-v)) 0*l 1-(P4 (-v)) 1*l 0=E1 C (P4 l) (P4 v):=(by rw[G4,Qi,Qi,V5];ring);have h2':n 0*(P4 (-v)) 1-n 1*(P4 (-v)) 0 = -(E1 C (P4 n) (P4 v)):=(by rw[G4,Qi,Qi,V5];ring);exact⟨O0 (by linarith) hd.le,O0 (by linarith) hd.le⟩}
    rw[h8,c7,zc]
 rw[kc];let e:={u:G 2|m u≤0/\j u≤0};let g:={u:G 2|m u≤0/\0≤ j u}
 have kt:N8 e:=
  ((X2 (Y m) A9).inter (X2 (Y j) A9)).measurableSet
 have kz:N8 g:=
  ((X2 (Y m) A9).inter (X2 A9 (Y j))).measurableSet
 have l0:O (e∩g)=0:=by
  have kl:U j≠⊤:=by
   intro kr;apply hl;ext u;have:u∈U j:=by rw[kr];trivial
   exact this
  exact L6 (λu ⟨h1',h2'⟩=>by show j u=0;linarith[h1'.2,h2'.2])
   (O8 O (U j) kl)
 have kv:e∪g={u:G 2|m u≤0}:=(by ext u;simp only[e,g,mem_union,D1];exact⟨λh=>h.elim And.left And.left,λh=>(y7 (j u) 0).imp (λh2'=>⟨h,h2'⟩) (λh2'=>⟨h,h2'⟩)⟩);rw[<-R4 kt kz l0,kv,j2 hb]
private lemma w1 {l:A6 (G 2)}
    (h0:(0:G 2)∈M (H C (l:A5 (G 2))))
    (hn:∀v∈l,-v∈l) :
    let h5:=H C (l:A5 (G 2))
    let m:G 2->A5 (G 2):=λq=>
      {u:G 2|∀n∈J l,n q=1->n u≤0}
    ∃j:A6 (G 2),
      (∀q:G 2,q∈j↔q∈h5/\∃w∈J l,∃h3∈J l,
        w≠h3/\w q=1/\h3 q=1) /\
      (∀q∈j,((J l).filter (λn=>n q=1)).card=2) /\
      (∀n∈J l,(j.filter (λq=>n q=1)).card=2) /\
      j.card=(J l).card /\
      (∀q∈j,0< C6 (m q)/\C6 (m q)<1/2) /\
      ∑q∈j,C6 (m q)=((J l).card:C)/2-1:=by
 classical
 intro h5 m;have k0:C4 h5:=l.finite_toSet.isCompact_convexHull (𝕜:=C);let hl:=((J l) ×ˢ (J l)).filter (λp=>p.1≠p.2/\p.1≠-p.2);have hb:∀p∈hl,∃! q:G 2,p.1 q=1/\p.2 q=1:=by intro p hp;have hp':=B.mp hp;have hu:=Y5.mp hp'.1;exact b5 (K9 (by omega) h0 hn hu.1 hu.2 hp'.2.1 hp'.2.2)
 let hh:(E5 2) × (E5 2)->G 2:=λp=>
  if h:p∈hl then (hb p h).choose else 0
 let j:A6 (G 2):=(hl.image hh).filter (λq=>q∈h5)
 have o:∀q:G 2,q∈j↔q∈h5/\∃w∈J l,∃h3∈J l,w≠h3/\w q=1/\h3 q=1:=by
  intro q;simp only[j,B,B0];constructor;{rintro⟨⟨p,hp,rfl⟩,h4⟩;have hp':=B.mp hp;have hu:=Y5.mp hp'.1;have k6:=(hb p hp).choose_spec.1;refine⟨h4,p.1,hu.1,p.2,hu.2,hp'.2.1,?_,?_⟩;{simpa[hh,hp]using k6.1};{simpa[hh,hp]using k6.2}}
  . rintro⟨h4,w,h9,h3,h8,he,h1,h2⟩;have ka:w≠-h3:=by intro ke;have kb:=C3 (λf:E5 2=>f q) ke;simp only[B3,h1,h2]at kb;norm_num at kb
    have hp:(w,h3)∈hl:=
     B.mpr ⟨Y5.mpr ⟨h9,h8⟩,he,ka⟩
    refine⟨⟨(w,h3),hp,?_⟩,h4⟩;dsimp only[hh];rw[x6 hp];exact((hb (w,h3) hp).choose_spec.2 q ⟨h1,h2⟩).symm
 have hw:∀q∈j,((J l).filter (λn=>n q=1)).card=2:=(by intro q hq;obtain⟨h4,w,h9,h3,h8,he,h1,h2⟩:=(o q).mp hq;have hd:(J l).filter (λn=>n q=1)={w,h3}:=(by ext n;simp only[B,B2,S];constructor;{rintro⟨h6,kr⟩;rcases e6 h0 h4 h9 h8 h6 h1 h2 kr with h|h|h;{exact absurd h he};{exact Or.inl h.symm};{exact Or.inr h.symm}};{rintro (rfl|rfl);{exact⟨h9,h1⟩};{exact⟨h8,h2⟩}});rw[hd,zx he]);have hv:∀n∈J l,(j.filter (λq=>n q=1)).card=2:=(by intro n h6;obtain⟨qL,qR,he,hd,_⟩:=o0 h0 hn o h6;rw[hd,zx he]);have ho:j.card=(J l).card:=(by have h1:∑q∈j,((J l).filter (λn=>n q=1)).card=2*j.card:=(by rw[E3 rfl λq hq=>hw q hq,U1,P,Zd]);have h2:∑n∈J l,(j.filter (λq=>n q=1)).card=2*(J l).card:=(by rw[E3 rfl λn h6=>hv n h6,U1,P,Zd]);have l1:∑q∈j,((J l).filter (λn=>n q=1)).card=∑n∈J l,(j.filter (λq=>n q=1)).card:=(by simp only[Finset.card_filter];exact Zk);omega);let g:G 2->A5 (G 2):=(λq=>{u:G 2|∀p∈h5,E1 C u p≤ E1 C u q});have h7:∀q∈j,0< C6 (m q)/\C6 (m q)<1/2/\C6 (m q)+C6 (g q)=1/2:=by intro q hq;obtain⟨h4,w,h9,h3,h8,he,h1,h2⟩:=(o q).mp hq;exact vd h0 hn h4 h9 h8 he h1 h2
 have kj:∑q∈j,C6 (g q)=1:=by
  have k7:∀q∈j,O5 (g q):=by
   intro q _;have ke:g q=⋂p∈h5,{u:G 2|E1 C u p≤ E1 C u q}:=by ext u;simp[g]
   rw[ke]
   exact isClosed_biInter λp _=>
    X2 (continuous_inner.comp (continuous_id.prodMk A9))
     (continuous_inner.comp (continuous_id.prodMk A9))
  have k2:⋃q∈(j:A5 (G 2)),g q=w3:=by
   ext u;simp only[I1,m6,iff_true]
   obtain⟨hc,hi,hg⟩:=k0.exists_isMaxOn ⟨0,A8 h0⟩
    (x2 C u).continuous.continuousOn
   by_cases ko:u=0
   . have kt:(J l).Nonempty:=by
      obtain⟨e,hR⟩:=k0.isBounded.subset_closedBall 0;have l4:0≤ e:=(by have:=hR (A8 h0);simpa[B1,B5]using this);let ki:G 2:=(e+1)•C2 0 (1:C);have k4:ki∉h5:=(by intro hx;have hf:=hR hx;rw[B1,B5]at hf;dsimp only[ki]at hf;rw[C5,W (by linarith),xm,Kk,L5]at hf;linarith);rw[A0 h0]at k4;push Not at k4;obtain⟨n,h6,_⟩:=k4;exact⟨n,h6⟩
     obtain⟨n,h6⟩:=kt;obtain⟨q,hq⟩:=y0.mp (by rw[hv n h6];norm_num:0<(j.filter (λq=>n q=1)).card);exact⟨q,(B.mp hq).1,λp _=>by simp[ko]⟩
   . have hk:hc∉M h5:=by
      intro kp;obtain⟨r,l5,kg⟩:=H2.mp I0 hc kp;let k3:=hc+(r/(2*‖u‖))•u
      have km:k3∈h5:=A8 (kg (by
       rw[A4,B9,G5,C5,W (by positivity)];field_simp[(norm_pos_iff.mpr ko).ne'];linarith))
      have hf:=hg km;change E1 C u k3≤ E1 C u hc at hf;rw[show k3=hc+(r/(2*‖u‖))•u from rfl,y8,F6,G2]at hf;have:0< r/(2*‖u‖)*‖u‖^2:=(by positivity);linarith
     obtain⟨n,h6,k9⟩:∃n∈J l,n hc=1:=by
      by_contra kd;push Not at kd;apply hk;rw[G3 (by omega) h0];intro n h6;exact G1 ((A0 h0 hc).mp hi n h6) (kd n h6)
     obtain⟨qL,qR,_,hd,kq⟩:=o0 h0 hn o h6;have kk:qL∈j:=(B.mp (hd▸Z4 qL {qR})).1;have kl:qR∈j:=(B.mp (hd▸X7 (W1 qR))).1;obtain⟨l3,l0,l2,k5⟩:=kq hc hi k9;have hr:E1 C u hc≤ max (E1 C u qL) (E1 C u qR):=(by rw[k5,y8,F6,F6];have h1:=i8 (E1 C u qL) (E1 C u qR);have h2:=o4 (E1 C u qL) (E1 C u qR);nlinarith);rcases y7 (E1 C u qL) (E1 C u qR) with hf|hf;{refine⟨qR,kl,λp hp=>(hg hp).trans (hr.trans (max_le hf le_rfl))⟩};{refine⟨qL,kk,λp hp=>(hg hp).trans (hr.trans (max_le le_rfl hf))⟩}
  have hj:∀q∈j,∀q'∈j,q≠q'->O (g q∩g q')=0:=by
   intro q hq q' hq' he;have h4:q∈h5:=((o q).mp hq).1;have k8:q'∈h5:=((o q').mp hq').1;let n:E5 2:=(x2 C (q-q')).toLinearMap
   have ks:U n≠⊤:=by
    intro ku;have h0':n (q-q')=0:=by rw[<-O2,ku];trivial
    have h0'':E1 C (q-q') (q-q')=0:=h0';rw[G2,sq_eq_zero_iff,norm_eq_zero]at h0'';exact he (sub_eq_zero.mp h0'')
   refine L6 (λu ⟨kx,kw⟩=>?_) (O8 O (U n) ks);show E1 C (q-q') u=0;rw[O1,m5];have h1:E1 C u q'≤ E1 C u q:=kx q' k8;have h2:E1 C u q≤ E1 C u q':=kw q h4;linarith
  have k1:∀d:A6 (G 2),(∀q∈d,q∈j)->C6 (⋃q∈(d:A5 (G 2)),g q)=∑q∈d,C6 (g q):=by
   intro d
   induction d using Qj with
   | empty=>intro _;simp[C6]
   | insert a s ha ih=>
    intro kc;have kn:a∈j:=kc a (Z4 a s);have kf:∀q∈s,q∈j:=λq hq=>kc q (X7 hq)
    have kv:N8 (g a):=(k7 a kn).measurableSet
    have ky:N8 (⋃q∈(s:A5 (G 2)),g q):=
     MeasurableSet.biUnion s.countable_toSet λq hq=>(k7 q (kf q hq)).measurableSet
    have kz:O (g a∩⋃q∈(s:A5 (G 2)),g q)=0:=by
     rw[Km];refine M1 ((N3 s _).trans ?_) bot_le
     have:∑q∈s,O (g a∩g q)=0:=
      L3 λq hq=>hj a kn q (kf q hq) (λh=>ha (h▸hq))
     rw[this]
    rw[show (⋃q∈((insert a s:A6 (G 2)):A5 (G 2)),g q)=g a∪⋃q∈(s:A5 (G 2)),g q from by ext u;simp,R4 kv ky kz,ih kf,Kf ha]
  have kh:=k1 j (λ_ h=>h);rw[k2,jh]at kh;exact kh.symm
 refine⟨j,o,hw,hv,ho,λq hq=>⟨(h7 q hq).1,(h7 q hq).2.1⟩,?_⟩;have hz:∑q∈j,(C6 (m q)+C6 (g q))=(j.card:C)*(1/2):=(by rw[E3 rfl λq hq=>(h7 q hq).2.2,U1,f8]);rw[xj,kj,ho]at hz;linarith
open Classical in
private noncomputable def M2 {d:D5} (n:2≤ d) {e:A6 (G d)} {f:A5 (G d)}
    (o:(0:G d)∈M (H C (e:A5 (G d))))
    (g:∀x,x∈H C (e:A5 (G d))↔-x∈H C (e:A5 (G d)))
    (l:I7 (H C (e:A5 (G d))) f)
    (m:E5 d):G d:=
  if j:m∈J e then
    (d9 n o g l j).choose
  else 0
open Classical in
private lemma Z9 {d:D5}(n:2≤ d){e:A6 (G d)}{f:A5 (G d)}(o:(0:G d)∈M (H C (e:A5 (G d))))(g:∀x,x∈H C (e:A5 (G d))↔-x∈H C (e:A5 (G d)))(l:I7 (H C (e:A5 (G d))) f){m:E5 d}(j:m∈J e):m (M2 n o g l m)=1:=by dsimp only[M2];rw[x6 j];exact(d9 n o g l j).choose_spec.1
open Classical in
private lemma R8 {d:D5}(n:2≤ d){e:A6 (G d)}{f:A5 (G d)}(o:(0:G d)∈M (H C (e:A5 (G d))))(g:∀x,x∈H C (e:A5 (G d))↔-x∈H C (e:A5 (G d)))(l:I7 (H C (e:A5 (G d))) f){j:E5 d}(m:j∈J e)(x:G d):(x∈H C (e:A5 (G d))/\j x=1)↔((2:C)•M2 n o g l j-x∈H C (e:A5 (G d))/\j ((2:C)•M2 n o g l j-x)=1):=by dsimp only[M2];rw[x6 m];exact(d9 n o g l m).choose_spec.2 x
private lemma jv {d:D5}(o:2≤ d){e:A6 (G d)}{g:A5 (G d)}(n:(0:G d)∈M (H C (e:A5 (G d))))(j:∀x,x∈H C (e:A5 (G d))↔-x∈H C (e:A5 (G d)))(h8:∀v∈e,-v∈e)(l:I7 (H C (e:A5 (G d))) g){m:E5 d}(h7:m∈J e):M2 o n j l (-m) = -(M2 o n j l m):=by
 have h5 : -m∈J e:=F9 h8 h7;let f:A5 (G d):={x∈H C (e:A5 (G d))|(-m) x=1}
 have h9:V9 f:=
  (e.finite_toSet.isCompact_convexHull (𝕜:=C)).isBounded.subset (λ_ hx=>hx.1)
 have hc:f.Nonempty:=(by obtain⟨hb,h6,h3,_⟩:=K7 (by omega) n h5;exact⟨hb,h6,h3⟩);refine o8 h9 hc ?_ ?_;{intro x;exact R8 o n j l h5 x};{intro x;have h1:x∈f↔(-x∈H C (e:A5 (G d))/\m (-x)=1):=(by simp only[f,D1,B3,G4];exact⟨λ⟨w,h⟩=>⟨(j x).mp w,by linarith⟩,λ⟨w,h⟩=>⟨(j x).mpr w,by linarith⟩⟩);have h2:(2:C)•-(M2 o n j l m)-x∈f↔((2:C)•M2 o n j l m-(-x)∈H C (e:A5 (G d))/\m ((2:C)•M2 o n j l m-(-x))=1):=(by have h4 : -((2:C)•-(M2 o n j l m)-x)=(2:C)•M2 o n j l m-(-x):=(by module);simp only[f,D1,B3];constructor;{rintro⟨w,h⟩;refine⟨h4▸(j _).mp w,?_⟩;rw[<-h4,G4];linarith};{rintro⟨w,h⟩;refine⟨(j _).mpr (h4.symm▸w),?_⟩;rw[<-G4,h4];linarith});rw[h1,h2];exact R8 o n j l h7 (-x)}
private lemma jo {m:A6 (G 2)}(h0:(0:G 2)∈M (H C (m:A5 (G 2)))):IsConnected (J4 (H C (m:A5 (G 2)))):=by
 classical
 let h5:=H C (m:A5 (G 2));have h6:C4 h5:=m.finite_toSet.isCompact_convexHull (𝕜:=C);have h2:(J m).Nonempty:=(by obtain⟨e,hR⟩:=h6.isBounded.subset_closedBall 0;have k5:0≤ e:=(by have:=hR (A8 h0);simpa[B1,B5]using this);let hn:G 2:=(e+1)•C2 0 (1:C);have w:hn∉h5:=(by intro hx;have h3:=hR hx;rw[B1,B5]at h3;dsimp only[hn]at h3;rw[C5,W (by linarith),xm,Kk,L5]at h3;linarith);rw[A0 h0]at w;push Not at w;obtain⟨l,n,_⟩:=w;exact⟨l,n⟩);let d:G 2->C:=(λq=>(J m).sup' h2 (λl=>l q))
 have hh:L2 d:=by
  have hv:∀(f:A6 (E5 2)) (hS:f.Nonempty),L2 (λq:G 2=>f.sup' hS (λl=>l q)):=by
   intro f
   induction f using Qj with
   | empty=>intro hS;exact absurd hS Finset.not_nonempty_empty
   | insert a s ha ih=>
    intro _;by_cases hs:s.Nonempty
    . have hk:(λq:G 2=>(insert a s).sup' (Vh a s) (λl=>l q))=λq=>max (a q) (s.sup' hs (λl=>l q)):=by
       funext q;exact Finset.sup'_insert hs _
      rw[hk];exact(Y a).max (ih hs)
    . have hs':s=∅:=U5.mp hs;subst hs';have hk:(λq:G 2=>(insert a (∅:A6 (E5 2))).sup' (Vh a ∅) (λl=>l q))=λq=>a q:=by funext q;simp
      exact hk▸Y a
  exact hv (J m) h2
 have hf:∀q:G 2,q≠0->0< d q:=by
  intro q hq;obtain⟨e,hR⟩:=h6.isBounded.subset_closedBall 0;have k5:0≤ e:=(by have:=hR (A8 h0);simpa[B1,B5]using this);have he:0<‖q‖:=norm_pos_iff.mpr hq;let t:C:=(e+1)/‖q‖;have k2:0< t:=(by positivity);have w:t•q∉h5:=(by intro hx;have h3:=hR hx;rw[B1,B5,C5,W k2.le]at h3;dsimp only[t]at h3;rw[N2 _ he.ne']at h3;linarith);rw[A0 h0]at w;push Not at w;obtain⟨l,n,k1⟩:=w;rw[X,P]at k1;have k0:0< l q:=by nlinarith
  exact D9 k0 (vz (λh4:E5 2=>h4 q) n)
 have h8:∀(c:C) (q:G 2),0< c->d (c•q)=c*d q:=by
  intro c q hc;apply M1
  . refine Kv h2 _ λl n=>?_
    rw[X,P];exact E4 (vz (λh4:E5 2=>h4 q) n) hc.le
  {obtain⟨l,n,hd⟩:=(J m).exists_mem_eq_sup' h2 (λl=>l q);have h1:d q=l q:=hd;rw[h1,<-P,<-X];exact vz (λh4:E5 2=>h4 (c•q)) n}
 have o:∀q:G 2,q∈J4 h5↔d q=1:=(by intro q;rw[J4,h6.isClosed.closure_eq,xh,A0 h0,G3 (by omega) h0];constructor;{rintro⟨h3,hg⟩;have k7:d q≤1:=Kv h2 _ h3;push Not at hg;obtain⟨l,n,k3⟩:=hg;have k6:1≤ d q:=k3.trans (vz (λh4:E5 2=>h4 q) n);linarith};{intro k4;refine⟨λl n=>(vz (λh4:E5 2=>h4 q) n).trans k4.le,?_⟩;intro hz;obtain⟨l,n,hd⟩:=(J m).exists_mem_eq_sup' h2 (λl=>l q);linarith[hz l n]});let u:C->G 2:=(λj=>d2 2 (λi:Fin 2=>if i=0 then xn j else xo j))
 have hb:L2 u:=by
  have hr:u=λj=>xn j•C2 0 (1:C)+xo j•C2 1 (1:C):=by funext j;ext i;fin_cases i;{change xn j=xn j*(1:C)+xo j*(0:C);ring};{change xo j=xn j*(0:C)+xo j*(1:C);ring}
  rw[hr];exact(Real.continuous_cos.smul A9).add (Real.continuous_sin.smul A9)
 have h9:∀j:C,‖u j‖=1:=(by intro j;rw[C0,U4];change W0 (‖xn j‖^2+‖xo j‖^2)=1;simp only[L1,Qk,Real.cos_sq_add_sin_sq,Jl]);let g:C->G 2:=(λj=>(d (u j))⁻¹•u j)
 have hi:L2 g:=
  ((hh.comp hb).inv₀ λj=>(hf (u j) (norm_ne_zero_iff.mp (by rw[h9];norm_num))).ne').smul hb
 have hl:g '' w3=J4 h5:=(by ext q;simp only[C7,m6,true_and];constructor;{rintro⟨j,rfl⟩;rw[o];have hp:0< d (u j):=hf (u j) (norm_ne_zero_iff.mp (by rw[h9];norm_num));dsimp only[g];rw[h8 _ _ (inv_pos.mpr hp),E8 hp.ne']};{intro hq;have hu:q≠0:=(λh0'=>by rw[o,h0']at hq;have k9:d 0=0:=(by obtain⟨l,_,hd⟩:=(J m).exists_mem_eq_sup' h2 (λl=>l 0);dsimp only[d];rw[hd,y5]);linarith);have he:0<‖q‖:=norm_pos_iff.mpr hu;let z : ℂ:=⟨q 0/‖q‖,q 1/‖q‖⟩;have h7:‖z‖=1:=(by rw[Complex.norm_def,Complex.normSq_apply];have k8:q 0^2+q 1^2=‖q‖^2:=(by rw[C0,Y4 (R5 λ_ _=>P6 _),U4];simp[L1]);have h1:z.re*z.re+z.im*z.im=1:=(by change (q 0/‖q‖)*(q 0/‖q‖)+(q 1/‖q‖)*(q 1/‖q‖)=1;field_simp[he.ne'];linarith);rw[h1,Jl]);let j:C:=Complex.arg z;have hw:u j=‖q‖⁻¹•q:=(by have hj:xn j=z.re/‖z‖:=Complex.cos_arg (norm_ne_zero_iff.mp (by rw[h7];norm_num));have ho:xo j=z.im/‖z‖:=Complex.sin_arg z;rw[h7,div_one]at hj ho;ext i;fin_cases i;{change xn j=‖q‖⁻¹ * q 0;rw[hj];change q 0/‖q‖=‖q‖⁻¹ * q 0;ring};{change xo j=‖q‖⁻¹ * q 1;rw[ho];change q 1/‖q‖=‖q‖⁻¹ * q 1;ring});refine⟨j,?_⟩;dsimp only[g];rw[hw,h8 _ _ (inv_pos.mpr he),(o q).mp hq,L5,inv_inv,F8,H0 he.ne',H4]});rw[<-hl];exact isConnected_univ.image g hi.continuousOn
open Classical in
private lemma j9 {m:D5} {d:A6 (G (m+2))} {j:A5 (G (m+2))}
    (h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))
    (h6:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))
    (hd:I7 (H C (d:A5 (G (m+2)))) j)
    (R:G (m+2) ≃ₗᵢ[C] G (m+2))
    {h9:E5 (m+2)} (h5:h9∈J d)
    {η : E5 2} (h3:∀x:G (m+2),h9 x = η (V m (R x)).1) :
    let e:=H C (d:A5 (G (m+2)))
    let P':=R '' e
    let l:A6 (G 2):=d.image (λv=>(V m (R v)).1)
    let o:=H C (l:A5 (G 2))
    let c:=M2 (by omega) h0 h6 hd h9
    (∀q:G 2,η q=1->
      let q':=(2:C)•(V m (R c)).1-q
      η q'=1 /\
      I2 P' q'=(λz=>(2:C)•(V m (R c)).2-z) '' I2 P' q /\
      c0 P' q'=c0 P' q /\
      ((M (I2 P' q)).Nonempty->(M (I2 P' q')).Nonempty)) /\
    (∀q q':G 2,q∈o->q'∈o->q≠q'->η q=1->η q'=1->
      η∈J l):=by
 intro e P' l o c
 let h4:G (m+2) →ₗ[C] G 2:=
  (Kn C (G 2) (G m)).comp ((V m).toLinearMap.comp R.toLinearMap)
 have hi:o=(λx=>(V m x).1) '' P':=(by have he:(l:A5 (G 2))=h4.toAffineMap '' (d:A5 (G (m+2))):=(by ext q;simp[l,h4]);have h1:o=h4.toAffineMap '' e:=(by dsimp only[o];rw[he,<-n2 h4.toAffineMap]);rw[h1];ext q;simp only[P',h4,C7];exact⟨λ⟨x,h8,h⟩=>⟨R x,⟨x,h8,rfl⟩,h⟩,λ⟨_,⟨x,h8,rfl⟩,h⟩=>⟨x,h8,h⟩⟩);have h7:∀q∈o,η q≤1:=(by intro q hf;rw[hi]at hf;obtain⟨_,⟨x,h8,rfl⟩,rfl⟩:=hf;rw[<-h3 x];exact(A0 h0 x).mp h8 h9 h5);constructor
 . intro q ho q';have hu:h9 c=1:=Z9 (by omega) h0 h6 hd h5;have k5 : η (V m (R c)).1=1:=by rw[<-h3 c,hu]
   have hj : η q'=1:=by dsimp only[q'];rw[E7,X,P,k5,ho];ring
   have n:I2 P' q'=(λz=>(2:C)•(V m (R c)).2-z) '' I2 P' q:=by
    ext z;simp only[I2,P',D1,C7]
    have hn:∀(p:G 2) (w:G m),(∃x∈e,R x=(V m).symm (p,w))↔R.symm ((V m).symm (p,w))∈e:=λp w=>
     ⟨λ⟨x,h8,kd⟩=>by
      have h1:R.symm ((V m).symm (p,w))=x:=(by rw[<-kd,R.symm_apply_apply]);rw[h1];exact h8,
      λhP=>⟨R.symm ((V m).symm (p,w)),hP,R.apply_symm_apply _⟩⟩
    rw[hn q' z]
    have hb:∀w:G m,(2:C)•c-R.symm ((V m).symm (q,w))=R.symm ((V m).symm (q',(2:C)•(V m (R c)).2-w)):=by
     intro w;apply R.injective;apply(V m).injective;rw[E7,X,R.apply_symm_apply,R.apply_symm_apply,E7,X,D,D];apply E0 <;> rfl
    constructor
    . intro k7;let w:G m:=(2:C)•(V m (R c)).2-z;have k0:(2:C)•(V m (R c)).2-w=z:=by dsimp only[w];module
      refine⟨w,?_,k0⟩;rw[hn q w];have h1:R.symm ((V m).symm (q',z))∈e/\h9 (R.symm ((V m).symm (q',z)))=1:=(by refine⟨k7,?_⟩;rw[h3,R.apply_symm_apply,D];exact hj);have h2:=(R8 (by omega) h0 h6 hd h5 _).mp h1;have kc:(2:C)•c-R.symm ((V m).symm (q',z))=R.symm ((V m).symm (q,w)):=(by have:=hb w;rw[k0]at this;rw[<-this];module);rw[kc]at h2;exact h2.1
    {rintro⟨w,hw,rfl⟩;rw[hn q w]at hw;have h1:R.symm ((V m).symm (q,w))∈e/\h9 (R.symm ((V m).symm (q,w)))=1:=(by refine⟨hw,?_⟩;rw[h3,R.apply_symm_apply,D];exact ho);have h2:=(R8 (by omega) h0 h6 hd h5 _).mp h1;rw[hb w]at h2;exact h2.1}
   have hk:c0 P' q'=c0 P' q:=(by dsimp only[c0];rw[n];let a:=(2:C)•(V m (R c)).2;have k3:(λz=>a-z) '' I2 P' q=(λz=>a+z) '' ((λz=>-z) '' I2 P' q):=(by ext z;simp only[C7];exact⟨λ⟨w,hw,h⟩=>⟨-w,⟨w,hw,rfl⟩,by rw[<-h,M7]⟩,λ⟨_,⟨w,hw,rfl⟩,h⟩=>⟨w,hw,by rw[<-h,M7]⟩⟩);have hx:(λz=>a+z) '' ((λz=>-z) '' I2 P' q)=(λz=>(-a)+z) ⁻¹' ((λz=>-z) '' I2 P' q):=(by ext z;simp only[C7,J6];exact⟨λ⟨w,hw,h⟩=>by rw[<-h];simpa using hw,λhz=>⟨-a+z,hz,by abel⟩⟩);have hp:(λz=>-z) '' I2 P' q=(λz=>-z) ⁻¹' I2 P' q:=(by ext z;simp only[C7,J6];exact⟨λ⟨w,hw,h⟩=>by rw[<-h,I5];exact hw,λhz=>⟨-z,hz,I5 z⟩⟩);rw[k3,hx,K5,hp,m2]);have hh:(M (I2 P' q)).Nonempty->(M (I2 P' q')).Nonempty:=(by rintro⟨z,hz⟩;rw[n];let f:G m ≃ₜ G m:=(S4 (G m)).trans (a0 ((2:C)•(V m (R c)).2));have hr:(λw=>(2:C)•(V m (R c)).2-w)=f:=(by funext w;simp[f,M7]);rw[hr,<-f.image_interior];exact⟨f z,z,hz,rfl⟩);exact⟨hj,n,hk,hh⟩
 . intro q q' hq hq' k8 h1' h2';rw[F3];refine⟨λv hv=>h7 v (b9 C _ (T9.mpr hv)),?_⟩
   have k6:q∈B6 C {v:G 2|v∈l/\η v=1}:=
    T8 _ (R2 (λv hv=>h7 v (b9 C _ (T9.mpr hv))) hq h1')
   have k1:q'∈B6 C {v:G 2|v∈l/\η v=1}:=
    T8 _ (R2 (λv hv=>h7 v (b9 C _ (T9.mpr hv))) hq' h2')
   have kb:LinearIndependent C ![q,q']:=by
    rw[Fintype.linearIndependent_iff];intro g hg;have hc:g 0•q+g 1•q'=0:=by simpa[U4]using hg
    have ke:g 0+g 1=0:=(by have:=C3 η hc;simp[h1',h2']at this;exact this);have k9:g 1 = -g 0:=(by linarith);rw[k9,Jp,<-M7,<-y6]at hc;have ka:g 0=0:=(smul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr k8);intro i;fin_cases i;{exact ka};{change g 1=0;linarith}
   have hl:2≤ F0 C (B6 C {v:G 2|v∈l/\η v=1}):=by
    have k2:B6 C (Vq ![q,q'])≤ B6 C {v:G 2|v∈l/\η v=1}:=by
     rw[b1];rintro _ ⟨i,rfl⟩;fin_cases i <;> assumption
    have k4:F0 C (B6 C (Vq ![q,q']))=2:=(by rw[finrank_span_eq_card kb];simp);exact f9 (by rw[k4]) (jy k2)
   exact Qr (M1 (zs _) (by rw[C9];exact hl))
open Classical in
private lemma n0 {m:D5} {d:A6 (G (m+2))} {o:A5 (G (m+2))}
    (h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))
    (k0:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))
    (s0:∀v∈d,-v∈d)
    (k7:I7 (H C (d:A5 (G (m+2)))) o)
    {h7 hc:E5 (m+2)}
    (h1:h7∈J d) (h2:hc∈J d) (qq:h7≠hc) (t6:h7≠-hc)
    (l7:∃hn∈H C (d:A5 (G (m+2))),
      h7 hn=1/\hc hn=1/\∀h3∈J d,h3≠h7->h3≠hc->h3 hn<1)
    {R:G (m+2) ≃ₗᵢ[C] G (m+2)}
    (r9:∀x:G (m+2),(h7 x=0/\hc x=0)↔(V m (R x)).1=0)
    (lp:∀h3:E5 (m+2),
      (U h7⊓U hc≤ U h3) ↔
        ∃η : E5 2,∀x:G (m+2),h3 x = η (V m (R x)).1) :
    let l:=H C (d:A5 (G (m+2)))
    let P':=R '' l
    let n:=U h7⊓U hc
    let hd:=(J d).filter (λh3=>n≤ U h3)
    let h5:A6 (G 2):=d.image (λv=>(V m (R v)).1)
    let h9:=H C (h5:A5 (G 2))
    (0:G 2)∈M h9 /\
    (∀v∈h5,-v∈h5) /\
    h9=(λx=>(V m x).1) '' P' /\
    ∃(h4:(E5 (m+2))->(E5 2)) (hf:A6 (G 2)) (aW:C),
      (∀h3∈hd,∀x:G (m+2),h3 x=h4 h3 (V m (R x)).1) /\
      (∀h3∈hd,∀h6∈hd,h4 h3=h4 h6->h3=h6) /\
      hd.image h4=J h5 /\
      hd.card=(J h5).card /\
      (∀q:G 2,q∈hf↔q∈h9/\∃lb∈J h5,∃q8∈J h5,
        lb≠q8/\lb q=1/\q8 q=1) /\
      (∀q∈hf,((J h5).filter (λη=>η q=1)).card=2) /\
      (∀η∈J h5,(hf.filter (λq=>η q=1)).card=2) /\
      hf.card=(J h5).card /\
      (∀q∈hf,0< C6 {u:G 2|∀η∈J h5,η q=1->η u≤0} /\
        C6 {u:G 2|∀η∈J h5,η q=1->η u≤0}<1/2) /\
      ∑q∈hf,C6 {u:G 2|∀η∈J h5,η q=1->η u≤0} =
        ((J h5).card:C)/2-1 /\
      0< aW /\
      (∀q∈hf,(M (I2 P' q)).Nonempty/\c0 P' q=aW) /\
      (∀h3∈hd,∀qL qR:G 2,qL≠qR->
        hf.filter (λq=>h4 h3 q=1)={qL,qR}->
        let c:=M2 (by omega) h0 k0 k7 h3
        qR=(2:C)•(V m (R c)).1-qL /\
        I2 P' qR=(λz=>(2:C)•(V m (R c)).2-z) '' I2 P' qL):=by
 intro l P' n hd h5 h9;have ss:C4 l:=d.finite_toSet.isCompact_convexHull (𝕜:=C);have pw:C4 P':=ss.image R.continuous
 let kz:G (m+2) →ₗ[C] G 2:=
  (Kn C (G 2) (G m)).comp ((V m).toLinearMap.comp R.toLinearMap)
 have hp:h9=(λx=>(V m x).1) '' P':=(by have ly:(h5:A5 (G 2))=kz.toAffineMap '' (d:A5 (G (m+2))):=(by ext q;simp[h5,kz]);have h1:h9=kz.toAffineMap '' l:=(by dsimp only[h9];rw[ly,<-n2 kz.toAffineMap]);rw[h1];ext q;simp only[P',kz,C7];constructor;{rintro⟨x,lr,rfl⟩;exact⟨R x,⟨x,lr,rfl⟩,rfl⟩};{rintro⟨_,⟨x,lr,rfl⟩,rfl⟩;exact⟨x,lr,rfl⟩});have hh:(0:G 2)∈M h9:=(by obtain⟨r,s1,li⟩:=H2.mp I0 0 h0;rw[T5,F5];refine⟨r,s1,λq hq=>?_⟩;rw[hp];let y:G (m+2):=(V m).symm (q,0);refine⟨y,⟨R.symm y,A8 (li ?_),R.apply_symm_apply y⟩,?_⟩;{rw[A4,B5,R.symm.norm_map];have sz:‖y‖^2=‖q‖^2:=(by dsimp only[y];rw[e1,D];simp);have t1:‖y‖=‖q‖:=(by nlinarith[B8 y,B8 q]);rw[t1];simpa[A4,B5]using hq};{dsimp only[y];rw[D]});have ka:∀v∈h5,-v∈h5:=by intro v hv;obtain⟨x,sv,rfl⟩:=B0.mp hv;exact B0.mpr ⟨-x,s0 x sv,by rw[G4,G4];rfl⟩
 let h4:(E5 (m+2))->(E5 2):=λh3=>
  if h:n≤ U h3 then ((lp h3).mp h).choose else 0
 have hb:∀h3∈hd,∀x:G (m+2),h3 x=h4 h3 (V m (R x)).1:=(by intro h3 h8 x;have hW:n≤ U h3:=(B.mp h8).2;dsimp only[h4];rw[x6 hW];exact((lp h3).mp hW).choose_spec x);have kg:∀h3∈hd,∀h6∈hd,h4 h3=h4 h6->h3=h6:=(by intro h3 h8 h6 kr hu;ext x;rw[hb h3 h8 x,hb h6 kr x,hu]);have q3:∀h3∈hd,∀q∈h9,h4 h3 q≤1:=by intro h3 h8 q kj;rw[hp]at kj;obtain⟨_,⟨x,lr,rfl⟩,rfl⟩:=kj;rw[<-hb h3 h8 x];exact(A0 h0 x).mp lr h3 (B.mp h8).1
 obtain⟨hf,hj,r4,ra,qc,pk,p9⟩:=
  w1 hh ka
 have he:∀h3∈hd,∀q:G 2,h4 h3 q=1->
  let c:=M2 (by omega) h0 k0 k7 h3;let q':=(2:C)•(V m (R c)).1-q
  h4 h3 q'=1 /\
  I2 P' q'=(λz=>(2:C)•(V m (R c)).2-z) '' I2 P' q /\
  c0 P' q'=c0 P' q /\
  ((M (I2 P' q)).Nonempty->(M (I2 P' q')).Nonempty):=
  λh3 h8 q kd=>(j9 h0 k0 k7 R (B.mp h8).1 (hb h3 h8)).1 q kd
 have kw:∀h3∈hd,∀q q':G 2,q∈h9->q'∈h9->q≠q'->h4 h3 q=1->h4 h3 q'=1->h4 h3∈J h5:=
  λh3 h8=>(j9 h0 k0 k7 R (B.mp h8).1 (hb h3 h8)).2
 have hl:∀h3∈hd,h4 h3∈J h5->∀q∈hf,h4 h3 q=1->
  let c:=M2 (by omega) h0 k0 k7 h3;let q':=(2:C)•(V m (R c)).1-q
  q'≠q/\hf.filter (λp=>h4 h3 p=1)={q,q'}:=by
  intro h3 h8 ld q kx kd c q';obtain⟨qL,qR,pq,k1,s6⟩:=o0 hh ka hj ld;have qn:∀p:G 2,(p∈h9/\h4 h3 p=1)↔((2:C)•(V m (R c)).1-p∈h9/\h4 h3 ((2:C)•(V m (R c)).1-p)=1):=(by intro p;have k9:∀r:G 2,r∈h9↔(I2 P' r).Nonempty:=(by intro r;rw[hp];simp only[C7,Set.Nonempty,I2,D1];constructor;{rintro⟨x,t7,rfl⟩;exact⟨(V m x).2,by rwa[X1]⟩};{rintro⟨z,hz⟩;exact⟨(V m).symm (r,z),hz,by rw[D]⟩});constructor;{rintro⟨r1,l1⟩;obtain⟨lx,p8,_,_⟩:=he h3 h8 p l1;refine⟨(k9 _).mpr ?_,lx⟩;rw[p8];exact((k9 p).mp r1).image _};{rintro⟨s5,lx⟩;have l1:h4 h3 p=1:=(by have ru:=Z9 (by omega) h0 k0 k7 (B.mp h8).1;have s7:h4 h3 (V m (R c)).1=1:=(by rw[<-hb h3 h8 c,ru]);rw[E7,X,P,s7]at lx;linarith);obtain⟨_,p8,_,_⟩:=he h3 h8 p l1;refine⟨(k9 p).mpr ?_,l1⟩;obtain⟨z,hz⟩:=(k9 _).mp s5;rw[p8]at hz;obtain⟨w,hw,_⟩:=hz;exact⟨w,hw⟩});have p7:qL∈h9/\h4 h3 qL=1:=(by have hm:=B.mp (k1▸Z4 qL {qR});exact⟨((hj qL).mp hm.1).1,hm.2⟩);have q7:qR∈h9/\h4 h3 qR=1:=by have hm:=B.mp (k1▸X7 (W1 qR));exact⟨((hj qR).mp hm.1).1,hm.2⟩
  have qo:(2:C)•(V m (R c)).1=qL+qR:=by
   have r5:{p:G 2|p∈h9/\h4 h3 p=1}={p:G 2|∃km:C,0≤ km/\km≤1/\p=km•qL+(1-km)•qR}:=(by ext p;simp only[D1];constructor;{rintro⟨r1,l1⟩;exact s6 p r1 l1};{rintro⟨km,h0',h1',rfl⟩;exact⟨Q7 C _ p7.1 q7.1 h0' (by linarith) (by ring),by rw[B4,X,X,P,P,p7.2,q7.2];ring⟩});have pv:∀p,p∈{p:G 2|p∈h9/\h4 h3 p=1}↔(2:C)•((2:C)⁻¹•(qL+qR))-p∈{p:G 2|p∈h9/\h4 h3 p=1}:=(by intro p;rw[r5];simp only[D1];constructor;{rintro⟨km,h0',h1',rfl⟩;refine⟨1-km,by linarith,by linarith,?_⟩;module};{rintro⟨km,h0',h1',h⟩;refine⟨1-km,by linarith,by linarith,?_⟩;have h1'':p=(2:C)•((2:C)⁻¹•(qL+qR))-(km•qL+(1-km)•qR):=(by rw[<-h];module);rw[h1''];module})
   have rz:V9 {p:G 2|p∈h9/\h4 h3 p=1}:=
    (h5.finite_toSet.isCompact_convexHull (𝕜:=C)).isBounded.subset (λ_ hx=>hx.1)
   have rs:=o8 rz ⟨qL,p7⟩ qn pv;rw[rs,F8];norm_num
  have lk:q∈({qL,qR}:A6 (G 2)):=k1▸B.mpr ⟨kx,kd⟩;rcases B2.mp lk with rfl|sm
  . have lf:q'=qR:=by dsimp only[q'];rw[qo];module
    rw[lf,k1];exact⟨pq.symm,rfl⟩
  . have su:q=qR:=S.mp sm;subst su;have lf:q'=qL:=by dsimp only[q'];rw[qo];module
    rw[lf,k1,Zf];exact⟨pq,rfl⟩
 obtain⟨hn,qp,lm,ln,ls⟩:=l7;have ho:h7∈hd:=B.mpr ⟨h1,inf_le_left⟩;have ke:hc∈hd:=B.mpr ⟨h2,inf_le_right⟩;let q₀ : G 2:=(V m (R hn)).1;let k8:G m:=(V m (R hn)).2;have k6:q₀∈h9:=(by rw[hp];exact⟨R hn,⟨hn,qp,rfl⟩,rfl⟩);have hi:h4 h7 q₀ = 1:=(by rw[<-hb h7 ho hn,lm]);have kb:h4 hc q₀ = 1:=by rw[<-hb hc ke hn,ln]
 have k3:k8∈M (I2 P' q₀):=by
  let kp:=((J d).erase h7).erase hc
  have lw:T1 (⋂h3∈kp,{x:G (m+2)|h3 x<1}):=
   P7 λh3 _=>d6 (Y h3) A9
  have q1:hn∈⋂h3∈kp,{x:G (m+2)|h3 x<1}:=(by simp only[W5,D1,kp,J5];intro h3 ⟨so,sl,h8⟩;exact ls h3 h8 sl so);obtain⟨ρ,qt,l4⟩:=H2.mp lw hn q1;rw[T5,F5];refine⟨ρ,qt,λz hz=>?_⟩;show (V m).symm (q₀,z)∈P';let x:G (m+2):=R.symm ((V m).symm (q₀,z));refine⟨x,?_,R.apply_symm_apply _⟩;rw[A0 h0];intro h3 h8;by_cases h1':h3=h7;{rw[h1',hb h7 ho x];dsimp only[x];rw[R.apply_symm_apply,D,hi]}
  . by_cases h2':h3=hc;{rw[h2',hb hc ke x];dsimp only[x];rw[R.apply_symm_apply,D,kb]}
    . have p6:x∈A7 hn ρ:=by
       rw[A4,B9];have rj:‖x-hn‖=‖z-k8‖:=(by have sz:‖x-hn‖^2=‖z-k8‖^2:=(by rw[<-R.norm_map (x-hn),E7,e1,E7];dsimp only[x];rw[R.apply_symm_apply,D];simp[q₀,k8]);nlinarith[B8 (x-hn),B8 (z-k8)]);rw[rj];simpa[A4,B9]using hz
      have hm:=l4 p6;simp only[W5,D1,kp,J5]at hm;exact(hm h3 ⟨h2',h1',h8⟩).le
 let aW:C:=c0 P' q₀
 have qa:0< aW:=by
  dsimp only[aW,c0]
  cases m with
  | zero=>
   have lz:I2 P' q₀ = w3:=(by ext z;simp only[m6,iff_true];have:z=k8:=Subsingleton.elim z k8;rw[this];exact A8 k3);rw[lz,jg];norm_num
  | succ k=>
   exact C1 (Z3 pw q₀) ⟨k8,k3⟩
 have hg:∀h3∈hd,∀q∈h9,h4 h3 q=1->(∃h6∈hd,h6≠h3/\h4 h6 q=1)->(M (I2 P' q)).Nonempty->
  let c:=M2 (by omega) h0 k0 k7 h3;let q':=(2:C)•(V m (R c)).1-q
  q'≠q/\h4 h3∈J h5:=by
  intro h3 h8 q st kd ⟨h6,kr,hne',ks⟩ lg c q';have ky:=(B.mp h8).1;have pl:=(B.mp kr).1;obtain⟨l0,lv,lh,kn⟩:=K7 (by omega) h0 ky;have sr:h6 l0<1:=kn h6 pl hne';have qf:=(R8 (by omega) h0 k0 k7 ky l0).mp ⟨lv,lh⟩;have px:h6 ((2:C)•c-l0)≤1:=(A0 h0 _).mp qf.1 h6 pl;have s2:h6 c<1:=(by rw[E7,X,P]at px;linarith);have pm:q'≠q:=(by intro hu;have rn:(V m (R c)).1=q:=(by have h1':(2:C)•(V m (R c)).1=(2:C)•q:=(by dsimp only[q']at hu;have:=C3 (λu=>u+q) hu;simpa[two_smul]using this);have h2':=C3 (λu:G 2=>(2:C)⁻¹•u) h1';simpa[F8]using h2');have h1':h6 c=1:=(by rw[hb h6 kr c,rn,ks]);linarith);obtain⟨rx,p8,_,rf⟩:=he h3 h8 q kd;have sb:q'∈h9:=(by obtain⟨z',r6⟩:=rf lg;have s9:(V m).symm (q',z')∈P':=(by have h1':=A8 r6;exact h1');rw[hp];exact⟨(V m).symm (q',z'),s9,C3 Qg (D (V m) (q',z'))⟩);exact⟨pm,kw h3 h8 q q' st sb pm.symm kd rx⟩
 have kc:h4 h7∈J h5:=
  (hg h7 ho q₀ k6 hi ⟨hc,ke,qq.symm,kb⟩ ⟨k8,k3⟩).2
 have qe:h4 hc∈J h5:=
  (hg hc ke q₀ k6 kb ⟨h7,ho,qq,hi⟩ ⟨k8,k3⟩).2
 have qz:q₀∈hf:=
  (hj q₀).mpr ⟨k6,h4 h7,kc,h4 hc,qe,λhu=>qq (kg h7 ho hc ke hu),hi,kb⟩
 let e:A6 (E5 2):=(J h5).filter λη=>
  (∃h3∈hd,η = h4 h3) /\
  (∀q∈hf,η q=1->(M (I2 P' q)).Nonempty/\c0 P' q=aW)
 have l3:h4 h7∈e:=by
  refine B.mpr ⟨kc,⟨h7,ho,rfl⟩,λq kx kd=>?_⟩;obtain⟨_,k1⟩:=hl h7 ho kc q₀ qz hi
  have lk:q∈({q₀,(2:C)•(V m (R (M2 (by omega) h0 k0 k7 h7))).1-q₀}:A6 (G 2)):=
   k1▸B.mpr ⟨kx,kd⟩
  rcases B2.mp lk with rfl|hq';{exact⟨⟨k8,k3⟩,rfl⟩};{rw[S.mp hq'];obtain⟨_,_,pz,ku⟩:=he h7 ho q₀ hi;exact⟨ku ⟨k8,k3⟩,pz⟩}
 have pa:e=J h5:=by
  by_contra rm;have r7:e⊆J h5:=Y7 _ _;have py:((J h5) \ e).Nonempty:=(by by_contra po;rw[U5,Finset.sdiff_eq_empty_iff_subset]at po;exact rm (Finset.Subset.antisymm r7 po));let g:A5 (G 2):=⋃η∈(e:A5 (E5 2)),{q∈h9|η q=1};let j:A5 (G 2):=⋃η∈(((J h5) \ e:A6 _):A5 (E5 2)),{q∈h9|η q=1};have ko:C4 h9:=h5.finite_toSet.isCompact_convexHull (𝕜:=C)
  have sg:O5 g:=
   U9 λη _=>
    ko.isClosed.inter (isClosed_eq (Y η) A9)
  have sk:O5 j:=
   U9 λη _=>
    ko.isClosed.inter (isClosed_eq (Y η) A9)
  have p2:J4 h9⊆g∪j:=(by intro q hq;rw[J4,ko.isClosed.closure_eq,xh]at hq;have t0:∃η∈J h5,η q=1:=(by by_contra kf;push Not at kf;apply hq.2;rw[G3 (by omega) hh];intro η lo;exact G1 ((A0 hh q).mp hq.1 η lo) (kf η lo));obtain⟨η,lo,kd⟩:=t0;by_cases lu : η∈e;{exact Or.inl (E6 lu ⟨hq.1,kd⟩)};{exact Or.inr (E6 (N1.mpr ⟨lo,lu⟩) ⟨hq.1,kd⟩)});have rq:(J4 h9∩g).Nonempty:=(by refine⟨q₀,?_,E6 l3 ⟨k6,hi⟩⟩;rw[J4,ko.isClosed.closure_eq,xh];refine⟨k6,λku=>?_⟩;have:=(G3 (by omega) hh q₀).mp ku (h4 h7) kc;linarith);have rg:(J4 h9∩j).Nonempty:=(by obtain⟨kk,pr⟩:=py;obtain⟨qb,r8,rb,_⟩:=K7 (by omega) hh (N1.mp pr).1;refine⟨qb,?_,E6 pr ⟨r8,rb⟩⟩;rw[J4,ko.isClosed.closure_eq,xh];refine⟨r8,λku=>?_⟩;have:=(G3 (by omega) hh qb).mp ku kk (N1.mp pr).1;linarith);have rc:=(jo hh).isPreconnected;have qk:(J4 h9∩(g∩j)).Nonempty:=(by by_contra l9;rw[O3]at l9;have qr:J4 h9⊆jᶜ∪gᶜ:=(by intro q hqF;by_contra pu;simp only[mem_union,mem_compl_iff,not_or,not_not]at pu;exact j7.mp l9 q ⟨hqF,pu.2,pu.1⟩);have rv:(J4 h9∩jᶜ).Nonempty:=(by obtain⟨q,hqF,pp⟩:=rq;exact⟨q,hqF,λpe=>j7.mp l9 q ⟨hqF,pp,pe⟩⟩);have rk:(J4 h9∩gᶜ).Nonempty:=(by obtain⟨q,hqF,pe⟩:=rg;exact⟨q,hqF,λpp=>j7.mp l9 q ⟨hqF,pp,pe⟩⟩);obtain⟨q,hqF,sp,sd⟩:=rc jᶜ gᶜ sk.isOpen_compl sg.isOpen_compl qr rv rk;exact(p2 hqF).elim sd sp);obtain⟨q,_,pp,pe⟩:=qk;obtain⟨qw,p0,kj,kh⟩:=(by simpa only[g,I1]using pp);obtain⟨kk,q6,_,kq⟩:=(by simpa only[j,I1]using pe);have l8:qw∈J h5:=(B.mp p0).1;have lc:kk∈J h5:=(N1.mp q6).1;have l6:kk∉e:=(N1.mp q6).2;have lj:qw≠kk:=(λhu=>l6 (hu▸p0));have kx:q∈hf:=(hj q).mpr ⟨kj,qw,l8,kk,lc,lj,kh,kq⟩;obtain⟨⟨hr,kv,rfl⟩,ps⟩:=(B.mp p0).2;obtain⟨lg,pd⟩:=ps q kx kh
  let kl:A5 (G m):=
   ⋃h3∈((J d \ hd:A6 _):A5 (E5 (m+2))),{z:G m|h3 (R.symm ((V m).symm (q,z)))=1}
  have qh:O kl=0:=by
   refine M1 ((N3 (J d \ hd) _).trans ?_) bot_le
   have ry:∑h3∈J d \ hd,O {z:G m|h3 (R.symm ((V m).symm (q,z)))=1}=0:=by
    refine L3 λh3 h8=>?_
    have ro:¬(n≤ U h3):=λhW=>(N1.mp h8).2
     (B.mpr ⟨(N1.mp h8).1,hW⟩)
    let ψ : E5 m:=h3.comp (R.symm.toLinearMap.comp ((V m).symm.toLinearMap.comp (xy C (G 2) (G m))));have ql : ψ≠0:=(by intro sc;apply ro;intro x s3;have sx:(V m (R x)).1=0:=(r9 x).mp ⟨s3.1,s3.2⟩;have rt:x=R.symm ((V m).symm (0,(V m (R x)).2)):=(by apply R.injective;apply(V m).injective;rw[R.apply_symm_apply,D];exact E0 sx rfl);show h3 x=0;rw[rt];exact C3 (λf:E5 m=>f (V m (R x)).2) sc)
    have sa:U ψ≠⊤:=by
     intro si;apply ql;ext z;have:z∈U ψ:=by rw[si];trivial
     exact this
    by_cases po:({z:G m|h3 (R.symm ((V m).symm (q,z)))=1}).Nonempty
    . obtain⟨ki,qu⟩:=po
      have pt:{z:G m|h3 (R.symm ((V m).symm (q,z)))=1}⊆(λw=>ki+w) '' (U ψ : A5 (G m)):=by
       intro z hz;refine⟨z-ki,?_,by abel⟩;show h3 (R.symm ((V m).symm (0,z-ki)))=0
       have ri:(V m).symm (0,z-ki)=(V m).symm (q,z)-(V m).symm (q,ki):=by
        rw[<-E7];congr 1;apply E0 <;> simp
       rw[ri,E7,E7,hz,qu,T4]
      refine L6 pt ?_;have sj:(λw=>ki+w) '' (U ψ : A5 (G m))=(λw=>(-ki)+w) ⁻¹' (U ψ : A5 (G m)):=(by ext w;simp only[C7,J6];exact⟨λ⟨a,ha,h⟩=>by rw[<-h];simpa using ha,λhw=>⟨-ki+w,hw,by abel⟩⟩);rw[sj,K5];exact O8 O (U ψ) sa
    {rw[O3.mp po,measure_empty]}
   rw[ry]
  have qv:∃q5∈M (I2 P' q),q5∉kl:=by
   by_contra kf;push Not at kf;have pt:M (I2 P' q)⊆kl:=kf;have la:O (M (I2 P' q))=0:=L6 pt qh
   cases m with
   | zero=>
    obtain⟨z',r6⟩:=lg;have lz:M (I2 P' q)=w3:=(by ext z;simp only[m6,iff_true];rw[Subsingleton.elim z z'];exact r6);rw[lz,jg]at la;exact a4 la
   | succ k=>
    have se:=C1 (Z3 pw q) lg;have qj:=(K6 (Z3 pw q) (Zl (Q7 C _ |>.linear_image R.toLinearMap) q)).1;rw[qj]at la;simp[la]at se
  obtain⟨q5,pn,p5⟩:=qv;let hk:G (m+2):=R.symm ((V m).symm (q,q5))
  have pf:hk∈l:=by
   obtain⟨x,lr,sy⟩:=A8 pn;have:hk=x:=by dsimp only[hk];rw[<-sy,R.symm_apply_apply]
   rwa[this]
  have ll:∀h3∈J d \ hd,h3 hk<1:=by
   intro h3 h8;have t3:=(A0 h0 hk).mp pf h3 (N1.mp h8).1;exact G1 t3 λhu=>p5 (E6 h8 hu)
  have pg:∃h6∈hd,h6≠hr/\h6 hk=1:=by
   by_contra kf;push Not at kf;have qd:∀h3∈(J d).erase hr,h3 hk<1:=(by intro h3 h8;obtain⟨r0,ky⟩:=J5.mp h8;by_cases k2:h3∈hd;{exact G1 ((A0 h0 hk).mp pf h3 ky) (kf h3 k2 r0)};{exact ll h3 (N1.mpr ⟨ky,k2⟩)});let wa:G 2:=(InnerProductSpace.toDual C (G 2)).symm (h4 hr).toContinuousLinearMap;let u2:G 2:=P4 wa;have lq:h4 hr u2=0:=by have h1':=(InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G 2) (y:=(h4 hr).toContinuousLinearMap) (x:=u2)).symm;change h4 hr u2=E1 C wa u2 at h1';rw[h1',O1,V5];ring
   have p1:kk u2≠0:=by
    intro h0'
    have s8:=K9 (by omega) hh ka l8 lc lj (by
     intro hu;have qx:=C3 (λf:E5 2=>f q) hu;simp only[B3,kh,kq]at qx;norm_num at qx)
    have r3:u2≠0:=by
     intro t2;have sn:wa=0:=by simpa[u2]using C3 P4.symm t2
     apply F2 (by omega) (F3.mp l8);ext v;have h1':=(InnerProductSpace.toDual_symm_apply (𝕜:=C) (E:=G 2) (y:=(h4 hr).toContinuousLinearMap) (x:=v)).symm;change h4 hr v=E1 C wa v at h1';rw[h1',sn,g0];rfl
    obtain⟨_,_,q9⟩:=b5 s8;have h1':=q9 q ⟨kh,kq⟩;have h2':=q9 (q+u2) ⟨by rw[B4,kh,lq,I4],by rw[B4,kq,h0',I4]⟩;have rr:q+u2=q+0:=(h2'.trans h1'.symm).trans (I4 q).symm;exact r3 (add_left_cancel rr)
   let s:C:=if 0< kk u2 then 1 else -1
   have sf:0< kk (s•u2):=by
    rw[X,P];dsimp only[s];split_ifs with h <;> [linarith;exact mul_pos_of_neg_of_neg (by norm_num) (G1 (not_lt.mp h) p1)]
   have lw:T1 (⋂h3∈(J d).erase hr,{x:G (m+2)|h3 x<1}):=
    P7 λh3 _=>d6 (Y h3) A9
   have q0:hk∈⋂h3∈(J d).erase hr,{x:G (m+2)|h3 x<1}:=(by simp only[W5,D1];exact qd);obtain⟨ρ,qt,l4⟩:=H2.mp lw hk q0;let k5:G (m+2):=R.symm ((V m).symm (s•u2,0));let ε : C:=ρ / (2*(‖k5‖+1));have q2:0< ε:=by positivity
   have rh:hk + ε•k5∈l:=by
    rw[A0 h0];intro h3 h8;by_cases hu:h3=hr;{rw[hu,B4,X,P,hb hr kv hk,hb hr kv k5];dsimp only[hk,k5];rw[R.apply_symm_apply,D,R.apply_symm_apply,D,kh,X,lq,Z2,L7,I4]}
    . have p6:hk + ε•k5∈A7 hk ρ:=by
       rw[A4,B9,G5,C5,W q2.le];have hlt':‖k5‖<‖k5‖+1:=by linarith
       have hpos':0<‖k5‖+1:=(by positivity);dsimp only[ε]
       calc ρ / (2*(‖k5‖+1))*‖k5‖< ρ / (2*(‖k5‖+1))*(‖k5‖+1):=
             Z6 hlt' (by positivity)
        _ = ρ / 2:=by field_simp[hpos'.ne']
        _< ρ:=by linarith
      have hm:=l4 p6;simp only[W5,D1,J5]at hm;exact(hm h3 ⟨hu,h8⟩).le
   have qi:q + ε•(s•u2)∈h9:=(by rw[hp];refine⟨R (hk + ε•k5),⟨_,rh,rfl⟩,?_⟩;dsimp only;rw[B4,X,B4,X,H3,Q8];dsimp only[hk,k5];rw[R.apply_symm_apply,R.apply_symm_apply,D,D]);have q4:kk (q + ε•(s•u2))≤1:=(A0 hh _).mp qi kk lc;rw[B4,X,P,kq]at q4;nlinarith
  obtain⟨h6,k4,hne',s4⟩:=pg;have ks:h4 h6 q=1:=by have:=hb h6 k4 hk;dsimp only[hk]at this;rw[R.apply_symm_apply,D]at this;linarith
  have kt:h4 h6∈J h5:=
   (hg h6 k4 q kj ks ⟨hr,kv,hne'.symm,kh⟩ lg).2
  have ph:h4 h6≠h4 hr:=(λhu=>hne' (kg h6 k4 hr kv hu));have pj:h4 h6=kk:=(by rcases e6 hh kj l8 lc kt kh kq ks with h|h|h;{exact absurd h lj};{exact absurd h.symm ph};{exact h.symm});apply l6;rw[<-pj];refine B.mpr ⟨kt,⟨h6,k4,rfl⟩,λp sw rp=>?_⟩;obtain⟨_,k1⟩:=hl h6 k4 kt q kx ks
  have qy:p∈({q,(2:C)•(V m (R (M2 (by omega) h0 k0 k7 h6))).1-q}:A6 (G 2)):=
   k1▸B.mpr ⟨sw,rp⟩
  rcases B2.mp qy with rfl|hp';{exact⟨lg,pd⟩};{rw[S.mp hp'];obtain⟨_,_,pz,ku⟩:=he h6 k4 q ks;exact⟨ku lg,pz.trans pd⟩}
 have l2:hd.image h4=J h5:=by
  apply Finset.Subset.antisymm
  . intro η lo;obtain⟨h3,k2,rfl⟩:=B0.mp lo;by_contra rd;obtain⟨l0,lv,lh,kn⟩:=K7 (by omega) h0 (B.mp k2).1;let qs:G 2:=(V m (R l0)).1;have t8:qs∈h9:=by rw[hp];exact⟨R l0,⟨l0,lv,rfl⟩,rfl⟩
    have p3:h4 h3 qs=1:=by rw[<-hb h3 k2 l0,lh]
    have qg:qs∈M h9:=by
     rw[G3 (by omega) hh];intro t5 kt;have rl:t5∈e:=pa.symm▸kt;obtain⟨h6,k4,rfl⟩:=(B.mp rl).2.1;have hne':h6≠h3:=λhu=>rd (hu▸kt)
     rw[<-hb h6 k4 l0];exact kn h6 (B.mp k4).1 hne'
    have qm:h4 h3≠0:=(λh0'=>by rw[h0']at p3;simp at p3)
    obtain⟨v,hv⟩:∃v:G 2,h4 h3 v≠0:=by
     by_contra kf;push Not at kf;apply qm;ext v;exact kf v
    obtain⟨r,s1,li⟩:=H2.mp I0 qs qg;let s:C:=if 0< h4 h3 v then 1 else -1
    have t4:0< h4 h3 (s•v):=by
     rw[X,P];dsimp only[s];split_ifs with h <;> [linarith;exact mul_pos_of_neg_of_neg (by norm_num) (G1 (not_lt.mp h) hv)]
    let ε : C:=r/(2*(‖s•v‖+1));have q2:0< ε:=by positivity
    have sh:qs + ε•(s•v)∈h9:=A8 (li (by
     rw[A4,B9,G5,C5,W q2.le];have hlt':‖s•v‖<‖s•v‖+1:=by linarith
     have hpos':0<‖s•v‖+1:=(by positivity);dsimp only[ε]
     calc r/(2*(‖s•v‖+1))*‖s•v‖< r/(2*(‖s•v‖+1))*(‖s•v‖+1):=
           Z6 hlt' (by positivity)
      _=r/2:=by field_simp[hpos'.ne']
      _< r:=by linarith))
    have q4:=q3 h3 k2 _ sh;rw[B4,X,P,p3]at q4;nlinarith
  {intro η ld;have lu : η∈e:=pa.symm▸ld;obtain⟨h3,k2,rfl⟩:=(B.mp lu).2.1;exact B0.mpr ⟨h3,k2,rfl⟩}
 have pb:hd.card=(J h5).card:=(by rw[<-l2,Finset.card_image_of_injOn (λh3 h8 h6 kr hu=>kg h3 h8 h6 kr hu)]);have p4:∀q∈hf,(M (I2 P' q)).Nonempty/\c0 P' q=aW:=(by intro q kx;obtain⟨_,lb,kc,_,_,_,h1',_⟩:=(hj q).mp kx;have l3:lb∈e:=pa.symm▸kc;exact(B.mp l3).2.2 q kx h1');refine⟨hh,ka,hp,h4,hf,aW,hb,kg,l2,pb,hj,r4,ra,qc,pk,p9,qa,p4,?_⟩;intro h3 k2 qL qR r0 k1;have ld:h4 h3∈J h5:=l2▸B0.mpr ⟨h3,k2,rfl⟩
 have l5:qL∈hf/\h4 h3 qL=1:=
  B.mp (k1▸Z4 qL {qR})
 obtain⟨_,r2⟩:=hl h3 k2 ld qL l5.1 l5.2;have pc:qR=(2:C)•(V m (R (M2 (by omega) h0 k0 k7 h3))).1-qL:=(by have h1':qR∈({qL,(2:C)•(V m (R (M2 (by omega) h0 k0 k7 h3))).1-qL}:A6 (G 2)):=(by rw[<-r2,k1];exact X7 (W1 qR));rcases B2.mp h1' with h|h;{exact absurd h.symm r0};{exact S.mp h});refine⟨pc,?_⟩;rw[pc];exact(he h3 k2 qL l5.2).2.1
open Classical in
private lemma jp {m:D5} {d:A6 (G (m+2))} {l:A5 (G (m+2))}
    (h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))
    (qc:I7 (H C (d:A5 (G (m+2)))) l)
    {k7 k8:E5 (m+2)}
    {R:G (m+2) ≃ₗᵢ[C] G (m+2)}
    (h3:(E5 (m+2))->(E5 2))
    (hh:A6 (G 2))
    (py:(0:G 2)∈M (H C ((d.image (λv=>(V m (R v)).1):A6 (G 2)):A5 (G 2))))
    (la:H C ((d.image (λv=>(V m (R v)).1):A6 (G 2)):A5 (G 2)) =
      (λx=>(V m x).1) '' (R '' H C (d:A5 (G (m+2)))))
    (h9:∀o∈(J d).filter (λo=>U k7⊓U k8≤ U o),
      ∀x:G (m+2),o x=h3 o (V m (R x)).1)
    (k2:∀o∈(J d).filter (λo=>U k7⊓U k8≤ U o),
      ∀qe∈(J d).filter (λo=>U k7⊓U k8≤ U o),
      h3 o=h3 qe->o=qe)
    (hd:((J d).filter (λo=>U k7⊓U k8≤ U o)).image h3 =
      J (d.image (λv=>(V m (R v)).1)))
    (kd:∀q:G 2,q∈hh ↔
      q∈H C ((d.image (λv=>(V m (R v)).1):A6 (G 2)):A5 (G 2)) /\
        ∃ku∈J (d.image (λv=>(V m (R v)).1)),
        ∃lo∈J (d.image (λv=>(V m (R v)).1)),
          ku≠lo/\ku q=1/\lo q=1)
    (ly:∀q∈hh,
      0< C6 {u:G 2|∀η∈J (d.image (λv=>(V m (R v)).1)),η q=1->η u≤0} /\
      C6 {u:G 2|∀η∈J (d.image (λv=>(V m (R v)).1)),η q=1->η u≤0}<1/2)
    {g k9:C} (hD:0< g)
    (q0:R '' H C (d:A5 (G (m+2)))⊆A1 0 g)
    (TR:A6 (G (m+2))) (hr:∀t,t∈TR↔t∈R '' l/\‖t‖≤ k9)
    (q₀ : G 2) (z:G m)
    (hzB:‖(V m).symm (q₀,z)‖≤ k9-2*g)
    (q2:∀t∈TR,∀o∈J d \ (J d).filter
      (λo=>U k7⊓U k8≤ U o),
      o (R.symm ((V m).symm (q₀,z)-t))≠1) :
    let P':=R '' H C (d:A5 (G (m+2)))
    let hj:A6 (G 2):=d.image (λv=>(V m (R v)).1)
    let hf:G 2->A5 (G 2):=λq=>
      {u:G 2|∀η∈J hj,η q=1->η u≤0}
    let hl:G (m+2)->G 2->A5 (G m):=λt q=>
      (λw=>(V m t).2+w) '' I2 P' q
    (∑t∈TR,∑q∈hh,
      if(V m t).1+q=q₀ then
        C6 (hf q)*(hl t q).indicator (λ_=>(1:C)) z
      else 0)
    ≤(1/3)*(∑t∈TR,∑q∈hh,
      if(V m t).1+q=q₀ then
        (hl t q).indicator (λ_=>(1:C)) z
      else 0):=by
 intro P' hj hf hl;let e:=H C (d:A5 (G (m+2)));let T':=R '' l;let n:=U k7⊓U k8;let kj:=(J d).filter (λo=>n≤ U o);let lp:=H C (hj:A5 (G 2));have qv:C4 e:=d.finite_toSet.isCompact_convexHull (𝕜:=C);have rb:C4 P':=qv.image R.continuous
 have hTil':I7 P' T':=by
  refine⟨?_,?_⟩
  . ext w;simp only[I1,m6,iff_true,T',P',C7];have hw:R.symm w∈⋃t∈l,(λx=>t+x) '' e:=by rw[qc.1];trivial
    obtain⟨t,ht,p,hp,kt⟩:=by simpa only[I1,C7]using hw
    exact⟨R t,⟨t,ht,rfl⟩,R p,⟨p,hp,rfl⟩,by rw[<-B4,kt,R.apply_symm_apply]⟩
  . rintro _ ⟨t,ht,rfl⟩ _ ⟨t',lh,rfl⟩ l2;have hne':t≠t':=λli=>l2 (C3 R li)
    have q9:∀s:G (m+2),(λx=>R s+x) '' P'=R '' ((λx=>s+x) '' e):=(by intro s;ext w;simp only[P',C7];constructor;{rintro⟨_,⟨p,hp,rfl⟩,rfl⟩;exact⟨s+p,⟨p,hp,rfl⟩,B4 R s p⟩};{rintro⟨_,⟨p,hp,rfl⟩,rfl⟩;exact⟨R p,⟨p,hp,rfl⟩,(B4 R s p).symm⟩});rw[q9 t,q9 t'];change T3 (M (⇑R.toHomeomorph '' _)) (M (⇑R.toHomeomorph '' _));rw[<-R.toHomeomorph.image_interior,<-R.toHomeomorph.image_interior];exact d7 R.injective (qc.2 t ht t' lh hne')
 let x:G (m+2):=(V m).symm (q₀,z);have l9:(V m x).1=q₀:=C3 Qg (D (V m) (q₀,z));have se:(V m x).2=z:=C3 Zx (D (V m) (q₀,z));have rf:‖x‖≤ k9-2*g:=hzB;have kg:∀(t:G (m+2)) (q:G 2),(V m t).1+q=q₀->(z∈hl t q↔R.symm (x-t)∈e):=(by intro t q lz;simp only[hl,I2,P',C7,D1];constructor;{rintro⟨w,⟨p,sv,sd⟩,s6⟩;have qg:x-t=R p:=(by apply(V m).injective;rw[E7,sd,D,D];apply E0;{change q₀ - (V m t).1=q;rw[<-lz];module};{change z-(V m t).2=w;rw[<-s6];module});rwa[qg,R.symm_apply_apply]};{intro l4;refine⟨z-(V m t).2,⟨R.symm (x-t),l4,?_⟩,by abel⟩;rw[R.apply_symm_apply];apply(V m).injective;rw[E7,D,D];apply E0;{change q₀ - (V m t).1=q;rw[<-lz];module};{rfl}})
 refine(by
  by_cases k3:∃t∈TR,∃q∈hh,(V m t).1+q=q₀/\z∈hl t q
  . obtain⟨hi,lg,lq,pk,kl,ls⟩:=k3;let h4:A6 (G (m+2)):=TR.filter (λt=>R.symm (x-t)∈e)
    have ld:hi∈h4:=
     B.mpr ⟨lg,(kg hi lq kl).mp ls⟩
    have ll:∀t∈T',x∈(λp=>t+p) '' P'->t∈h4:=by
     intro t p7 ⟨p,kq,kt⟩;have s0:‖p‖≤ g:=by simpa[B1,B5]using q0 kq
     have kn:‖t‖≤ k9:=(by have:t=x-p:=w4 kt;rw[this];exact(c4 x p).trans (by linarith));have hv:t∈TR:=(hr t).mpr ⟨p7,kn⟩;have r6:R.symm (x-t)∈e:=(by have qg:x-t=p:=(by rw[<-kt,G5]);obtain⟨y,qw,rfl⟩:=kq;rwa[qg,R.symm_apply_apply]);exact B.mpr ⟨hv,r6⟩
    have lx:∃hx>0,∀y∈A7 x hx,∃t∈h4,R.symm (y-t)∈e:=by
     let qt:A6 (G (m+2)):=TR.filter (λt=>t∉h4);let kv:A5 (G (m+2)):=⋃t∈(qt:A5 (G (m+2))),(λp=>t+p) '' P'
     have qm:O5 kv:=
      U9 λ_ _=>(rb.image (continuous_const.add D3)).isClosed
     have pu:x∉kv:=by
      intro si;obtain⟨t,qz,hp⟩:=by simpa only[kv,I1]using si
      have hv:t∈TR:=(B.mp qz).1;exact(B.mp qz).2 (ll t ((hr t).mp hv).1 hp)
     obtain⟨r1,rr,pt⟩:=H2.mp qm.isOpen_compl x pu;let hx:=min r1 (g/2);refine⟨hx,O9 rr (by linarith),λy hy=>?_⟩;have q5:y∈⋃t∈T',(λp=>t+p) '' P':=by rw[hTil'.1];trivial
     obtain⟨t,p7,p,kq,kt⟩:=by simpa only[I1,C7]using q5
     have rd:‖y‖≤ k9-3/2*g:=by
      have st:‖y-x‖< g/2:=
       (lt_min_iff.mp (by simpa[A4,B9,hx]using hy)).2
      have:y=x+(y-x):=(by abel);rw[this];exact(T0 _ _).trans (by linarith)
     have s0:‖p‖≤ g:=(by simpa[B1,B5]using q0 kq);have kn:‖t‖≤ k9:=(by have:t=y-p:=w4 kt;rw[this];exact(c4 y p).trans (by linarith));have hv:t∈TR:=(hr t).mpr ⟨p7,kn⟩;have p8:t∈h4:=(by by_contra l6;have rv:y∈kv:=E6 (B.mpr ⟨hv,l6⟩) ⟨p,kq,kt⟩;have r7:y∈A7 x r1:=Q2 (E2 _ _) hy;exact pt r7 rv);refine⟨t,p8,?_⟩;have rt:y-t=p:=(by rw[<-kt,G5]);obtain⟨w,sx,rfl⟩:=kq;rwa[rt,R.symm_apply_apply]
    obtain⟨hx,rg,qa⟩:=lx
    have po:∀t∈h4,R.symm (x-t)∉M e:=by
     intro t ht px;have lf:R.symm (x-hi)∉M e:=(by intro qn;obtain⟨_,ku,kp,_,_,_,h1',_⟩:=(kd lq).mp pk;obtain⟨h7,k0,rfl⟩:=B0.mp (hd.symm▸kp);have sa:=(G3 (by omega) h0 _).mp qn h7 (B.mp k0).1;have sk:h7 (R.symm (x-hi))=1:=(by rw[h9 h7 k0,R.apply_symm_apply,E7,vy];have qo:(V m x).1-(V m hi).1=lq:=(by rw[l9,<-kl];module);rw[qo,h1']);linarith);by_cases li:t=hi;{exact lf (li▸px)}
     .
      have qd:x∈M ((λp=>t+p) '' P'):=by
       have ln:T1 ((λp=>t+p) '' (R '' M e)):=
        (a0 t).isOpenMap _ (R.toHomeomorph.isOpenMap _ I0)
       refine K1 ?_ ln ⟨R (R.symm (x-t)),⟨_,px,rfl⟩,by rw[R.apply_symm_apply];abel⟩;rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩;exact⟨R p,⟨p,A8 hp,rfl⟩,rfl⟩
      have pw:x∈Zp (M ((λp=>hi+p) '' P')):=by
       have s2:Zp (M e)=e:=
        (Q7 C _).closure_interior_eq_closure_of_nonempty_interior ⟨0,h0⟩ |>.trans
         qv.isClosed.closure_eq
       have hcl':Zp (M ((λp=>hi+p) '' P'))=(λp=>hi+p) '' P':=(by let f:G (m+2) ≃ₜ G (m+2):=R.toHomeomorph.trans (a0 hi);have r9:(λp=>hi+p) '' P'=f '' e:=(by ext y;simp only[f,P',C7,Homeomorph.trans_apply];exact⟨λ⟨_,⟨p,hp,rfl⟩,h⟩=>⟨p,hp,h⟩,λ⟨p,hp,h⟩=>⟨R p,⟨p,hp,rfl⟩,h⟩⟩);rw[r9,<-f.image_interior,<-f.image_closure,s2]);rw[hcl'];exact⟨R (R.symm (x-hi)),⟨_,(B.mp ld).2,rfl⟩,by rw[R.apply_symm_apply];abel⟩
      obtain⟨y,hy1,hy2⟩:=mem_closure_iff.mp pw _ I0 qd;exact D7.mp (hTil'.2 t ((hr t).mp (B.mp ht).1).1 hi ((hr hi).mp lg).1 li) hy1 hy2
    let he:G (m+2)->A6 (E5 (m+2)):=λt=>
     kj.filter (λo=>o (R.symm (x-t))=1)
    let h6:G (m+2)->A5 (G 2):=λt=>
     {u:G 2|∀o∈he t,h3 o u≤0}
    have k4:∀t∈h4,∀o∈J d \ kj,o (R.symm (x-t))<1:=by intro t ht o k1;have s7:=(A0 h0 _).mp (B.mp ht).2 o (N1.mp k1).1;exact G1 s7 (q2 t (B.mp ht).1 o k1)
    have ki:∀t∈h4,(he t).card=1\/(he t).card=2:=by
     intro t ht
     have sr:1≤(he t).card:=by
      rw[Finset.one_le_card];by_contra qy;rw[U5]at qy;apply po t ht;rw[G3 (by omega) h0];intro o k1;by_cases hc:o∈kj
      . have p4:o (R.symm (x-t))≠1:=λh1=>by
         have qh:o∈he t:=B.mpr ⟨hc,h1⟩;rw[qy]at qh;exact L8 _ qh
        exact G1 ((A0 h0 _).mp (B.mp ht).2 o k1) p4
      {exact k4 t ht o (N1.mpr ⟨k1,hc⟩)}
     have sn:(he t).card≤2:=(by by_contra pz;push Not at pz;obtain⟨h7,kb,hb,kc,ko,ph,l0,s3,s4⟩:=Finset.two_lt_card.mp pz;have l7:(V m (x-t)).1∈lp:=(by dsimp only[lp];rw[la];exact⟨x-t,⟨R.symm (x-t),(B.mp ht).2,R.apply_symm_apply _⟩,rfl⟩);have pg:=(B.mp kb).1;have pf:=(B.mp kc).1;have pb:=(B.mp ph).1;have qb:h3 h7∈J hj:=hd▸B0.mpr ⟨h7,pg,rfl⟩;have qf:h3 hb∈J hj:=hd▸B0.mpr ⟨hb,pf,rfl⟩;have s1:h3 ko∈J hj:=hd▸B0.mpr ⟨ko,pb,rfl⟩;have qj:h3 h7 (V m (x-t)).1=1:=(by have:=(B.mp kb).2;rwa[h9 h7 pg,R.apply_symm_apply]at this);have hb1:h3 hb (V m (x-t)).1=1:=(by have:=(B.mp kc).2;rwa[h9 hb pf,R.apply_symm_apply]at this);have rx:h3 ko (V m (x-t)).1=1:=(by have:=(B.mp ph).2;rwa[h9 ko pb,R.apply_symm_apply]at this);rcases e6 py l7 qb qf s1 qj hb1 rx with h|h|h;{exact l0 (k2 h7 pg hb pf h)};{exact s3 (k2 h7 pg ko pb h)};{exact s4 (k2 hb pf ko pb h)});omega
    let h5:=h4.filter (λt=>(he t).card=2);let h8:=h4.filter (λt=>(he t).card=1);have k5:∀t∈h5,q₀ - (V m t).1∈hh/\h6 t=hf (q₀ - (V m t).1):=(by intro t ht;have pe:=(B.mp ht).1;have qi:=(B.mp ht).2;obtain⟨h7,hb,l0,k6⟩:=y3.mp qi;have kb:h7∈kj/\h7 (R.symm (x-t))=1:=B.mp (k6▸Z4 h7 {hb});have kc:hb∈kj/\hb (R.symm (x-t))=1:=B.mp (k6▸X7 (W1 hb));have hz:(V m (x-t)).1=q₀ - (V m t).1:=(by rw[E7,vy,l9]);have l7:q₀ - (V m t).1∈lp:=(by rw[<-hz];dsimp only[lp];rw[la];exact⟨x-t,⟨R.symm (x-t),(B.mp pe).2,R.apply_symm_apply _⟩,rfl⟩);have qb:h3 h7∈J hj:=hd▸B0.mpr ⟨h7,kb.1,rfl⟩;have qf:h3 hb∈J hj:=hd▸B0.mpr ⟨hb,kc.1,rfl⟩;have qj:h3 h7 (q₀ - (V m t).1)=1:=(by rw[<-hz,<-R.apply_symm_apply (x-t),<-h9 h7 kb.1];exact kb.2);have hb1:h3 hb (q₀ - (V m t).1)=1:=(by rw[<-hz,<-R.apply_symm_apply (x-t),<-h9 hb kc.1];exact kc.2);have hab':h3 h7≠h3 hb:=(λli=>l0 (k2 h7 kb.1 hb kc.1 li));refine⟨(kd _).mpr ⟨l7,h3 h7,qb,h3 hb,qf,hab',qj,hb1⟩,?_⟩;ext u;simp only[h6,hf,D1];constructor;{intro hu η l1 p3;obtain⟨o,hc,rfl⟩:=B0.mp (hd.symm▸l1);have km:o (R.symm (x-t))=1:=(by rw[h9 o hc,R.apply_symm_apply,hz];exact p3);exact hu o (B.mpr ⟨hc,km⟩)};{intro hu o hg;have hc:=(B.mp hg).1;have l1:h3 o∈J hj:=hd▸B0.mpr ⟨o,hc,rfl⟩;have p3:h3 o (q₀ - (V m t).1)=1:=(by rw[<-hz,<-R.apply_symm_apply (x-t),<-h9 o hc];exact(B.mp hg).2);exact hu (h3 o) l1 p3});have kz:∀t∈h8,C6 (h6 t)=1/2:=(by intro t ht;obtain⟨h7,k6⟩:=Qp.mp (B.mp ht).2;have k0:h7∈kj:=(B.mp (k6▸W1 h7)).1;have qr:h3 h7∈J hj:=hd▸B0.mpr ⟨h7,k0,rfl⟩;have pn:h3 h7≠0:=F2 (by omega) (F3.mp qr);have pa:h6 t={u:G 2|h3 h7 u≤0}:=(by ext u;simp[h6,k6]);rw[pa,j2 pn])
    have q1:∃δ > 0,δ < hx/2/\∀t∈h4,∀o∈J d \ he t,∀u∈A1 (0:G 2) 1,o (R.symm (x+(V m).symm (δ•u,0)-t))<1:=by
     let kh:A5 (G (m+2)):=
      ⋂t∈(h4:A5 (G (m+2))),⋂o∈((J d \ he t:A6 _):A5 (E5 (m+2))),{y:G (m+2)|o (R.symm (y-t))<1}
     have ps:T1 kh:=
      P7 λt _=>P7 λo _=>
       d6 ((Y o).comp (R.symm.continuous.comp (continuous_id.sub A9))) A9
     have ql:x∈kh:=by
      simp only[kh,W5,D1];intro t ht o k1;obtain⟨kw,qp⟩:=N1.mp k1;by_cases hc:o∈kj
      . have p4:o (R.symm (x-t))≠1:=λh1=>qp (B.mpr ⟨hc,h1⟩)
        exact G1 ((A0 h0 _).mp (B.mp ht).2 o kw) p4
      {exact k4 t ht o (N1.mpr ⟨kw,hc⟩)}
     obtain⟨ρ,ss,pm⟩:=H2.mp ps x ql;let δ:=min (hx/3) (ρ / 2);have pc:0< δ:=O9 (by linarith) (by linarith);refine⟨δ,pc,M6 (E2 _ _) (by linarith),?_⟩;intro t ht o k1 u hu
     have qq:x+(V m).symm (δ•u,0)∈A7 x ρ:=by
      rw[A4,B9,G5];have ri:‖(V m).symm (δ•u,(0:G m))‖^2=‖δ•u‖^2:=(by rw[e1,D];simp);have hn:‖(V m).symm (δ•u,(0:G m))‖=‖δ•u‖:=(by nlinarith[B8 ((V m).symm (δ•u,(0:G m))),B8 (δ•u)]);rw[hn,C5,W pc.le];have q7:‖u‖≤1:=by simpa[B1,B5]using hu
      have sj : δ≤ ρ / 2:=D6 _ _;have sw:0≤‖u‖:=B8 u;nlinarith
     have hm:=pm qq;simp only[kh,W5,D1]at hm;exact hm t ht o k1
    obtain⟨δ,r3,rq,lw⟩:=q1
    have p1:A1 (0:G 2) 1⊆⋃t∈(h4:A5 (G (m+2))),h6 t:=by
     intro u hu;let y:=x+(V m).symm (δ•u,0)
     have rm:y∈A7 x hx:=by
      rw[A4,B9];dsimp only[y];rw[G5];have ri:‖(V m).symm (δ•u,(0:G m))‖^2=‖δ•u‖^2:=(by rw[e1,D];simp);have hn:‖(V m).symm (δ•u,(0:G m))‖=‖δ•u‖:=(by nlinarith[B8 ((V m).symm (δ•u,(0:G m))),B8 (δ•u)]);rw[hn,C5,W r3.le];have q7:‖u‖≤1:=by simpa[B1,B5]using hu
      nlinarith
     obtain⟨t,ht,qw⟩:=qa y rm;refine E6 ht λo hg=>?_
     have hc:=(B.mp hg).1;have km:=(B.mp hg).2;have r8:=(A0 h0 _).mp qw o (B.mp hc).1;have kx:y-t=(x-t)+(V m).symm (δ•u,0):=(by dsimp only[y];module);rw[kx,B4,B4,km,h9 o hc,R.apply_symm_apply,D,X,P]at r8;nlinarith
    have lj:∀t∈h4,∀t'∈h4,t≠t'->O (h6 t∩h6 t')=0:=by
     intro t ht t' lh l2
     have l8:∀s∈h4,h6 s ⊆
      {u:G 2|∀o∈he s,h3 o u<0} ∪
       ⋃o∈(he s:A5 (E5 (m+2))),(U (h3 o):A5 (G 2)):=by
      intro s _ u hu;by_cases kr:∀o∈he s,h3 o u<0;{exact Or.inl kr};{push Not at kr;obtain⟨o,hg,su⟩:=kr;exact Or.inr (E6 hg (by show h3 o u=0;linarith[hu o hg]))}
     have ks:∀s∈h4,O (⋃o∈(he s:A5 (E5 (m+2))),(U (h3 o):A5 (G 2)))=0:=by
      intro s _;refine M1 ((N3 (he s) _).trans ?_) bot_le
      have ro:∑o∈he s,O (U (h3 o):A5 (G 2))=0:=by
       refine L3 λo hg=>?_
       have hc:=(B.mp hg).1;have l1:h3 o∈J hj:=hd▸B0.mpr ⟨o,hc,rfl⟩;have q6:h3 o≠0:=F2 (by omega) (F3.mp l1)
       have r4:U (h3 o)≠⊤:=by
        intro rc;apply q6;ext u;have:u∈U (h3 o):=by rw[rc];trivial
        exact this
       exact O8 O (U (h3 o)) r4
      rw[ro]
     have l5:{u:G 2|∀o∈he t,h3 o u<0}∩{u:G 2|∀o∈he t',h3 o u<0}=∅:=by
      ext u;simp only[mem_inter_iff,D1,ja,iff_false];rintro⟨q7,ry⟩;let v:G 2:=(‖u‖+1)⁻¹•u;have lb:0<(‖u‖+1)⁻¹:=by positivity
      have s5:v∈A1 (0:G 2) 1:=by
       rw[B1,B5,C5,W lb.le];have h1:‖u‖≤‖u‖+1:=by linarith
       calc (‖u‖+1)⁻¹ * ‖u‖≤(‖u‖+1)⁻¹ * (‖u‖+1):=E4 h1 lb.le
        _=1:=E8 (by positivity)
      let y:=x+(V m).symm (δ•v,0)
      have p0:∀s∈h4,(∀o∈he s,h3 o u<0)->y∈M ((λp=>s+p) '' P'):=by
       intro s hs rh
       have pj:R.symm (y-s)∈M e:=by
        rw[G3 (by omega) h0];intro o kw;by_cases hg:o∈he s
        . have hc:=(B.mp hg).1;have km:=(B.mp hg).2;have kx:y-s=(x-s)+(V m).symm (δ•v,0):=by dsimp only[y];module
          rw[kx,B4,B4,km,h9 o hc,R.apply_symm_apply,D,X,P];have sl:h3 o v<0:=(by dsimp only[v];rw[X,P];exact S3 lb (rh o hg));nlinarith
        {exact lw s hs o (N1.mpr ⟨kw,hg⟩) v s5}
       have ln:T1 ((λp=>s+p) '' (R '' M e)):=
        (a0 s).isOpenMap _ (R.toHomeomorph.isOpenMap _ I0)
       refine K1 ?_ ln ⟨R (R.symm (y-s)),⟨_,pj,rfl⟩,by rw[R.apply_symm_apply];abel⟩;rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩;exact⟨R p,⟨p,A8 hp,rfl⟩,rfl⟩
      exact D7.mp (hTil'.2 t ((hr t).mp (B.mp ht).1).1 t' ((hr t').mp (B.mp lh).1).1 l2) (p0 t ht q7) (p0 t' lh ry)
     have lv:h6 t∩h6 t'⊆(⋃o∈(he t:A5 _),(U (h3 o):A5 (G 2)))∪(⋃o∈(he t':A5 _),(U (h3 o):A5 (G 2))):=(by intro u ⟨h1,h2⟩;rcases l8 t ht h1 with sf|rz;{rcases l8 t' lh h2 with sg|rk;{exact False.elim (j7.mp l5 u ⟨sf,sg⟩)};{exact Or.inr rk}};{exact Or.inl rz});refine L6 lv (M1 ((measure_union_le _ _).trans ?_) bot_le);rw[ks t ht,ks t' lh,I4]
    have l3:∀t∈h4,O5 (h6 t):=by
     intro t _;have:h6 t=⋂o∈he t,{u:G 2|h3 o u≤0}:=by ext u;simp[h6]
     rw[this]
     exact isClosed_biInter λo _=>
      X2 (Y (h3 o)) A9
    have lr:∀j:A6 (G (m+2)),(∀t∈j,t∈h4)->C6 (⋃t∈(j:A5 (G (m+2))),h6 t)=∑t∈j,C6 (h6 t):=by
     intro j
     induction j using Qj with
     | empty=>intro _;simp[C6]
     | insert a s ha ih=>
      intro lk;have qx:=lk a (Z4 a s);have q3:∀t∈s,t∈h4:=λt ht=>lk t (X7 ht)
      have rs:N8 (h6 a):=(l3 a qx).measurableSet
      have sc:N8 (⋃t∈(s:A5 (G (m+2))),h6 t):=
       MeasurableSet.biUnion s.countable_toSet λt ht=>(l3 t (q3 t ht)).measurableSet
      have sh:O (h6 a∩⋃t∈(s:A5 (G (m+2))),h6 t)=0:=by
       rw[Km];refine M1 ((N3 s _).trans ?_) bot_le
       have:∑t∈s,O (h6 a∩h6 t)=0:=
        L3 λt ht=>lj a qx t (q3 t ht) (λh=>ha (h▸ht))
       rw[this]
      rw[show (⋃t∈((insert a s:A6 (G (m+2))):A5 (G (m+2))),h6 t)=h6 a∪⋃t∈(s:A5 (G (m+2))),h6 t from by ext u;simp,R4 rs sc sh,ih q3,Kf ha]
    have kk:∑t∈h4,C6 (h6 t)=1:=(by rw[<-lr h4 (λ_ h=>h)];dsimp only[C6];rw[Set.inter_eq_right.mpr p1,d3 Y6.ne']);have qu:h4=h5∪h8:=(by ext t;simp only[h5,h8,i5,B];exact⟨λht=>(ki t ht).elim (λh1=>Or.inr ⟨ht,h1⟩) (λh2=>Or.inl ⟨ht,h2⟩),λh=>h.elim And.left And.left⟩);have p9:T3 h5 h8:=(by rw[Vr];intro t h1 h2;have c2:=(B.mp h1).2;have c1:=(B.mp h2).2;omega);rw[qu,Zg p9]at kk;have p6:∑t∈h8,C6 (h6 t)=(h8.card:C)*(1/2):=(by rw[E3 rfl λt ht=>kz t ht,U1,f8]);rw[p6]at kk
    have lc:∑t∈h5,C6 (h6 t)≤(1/3)*(h5.card:C):=by
     have ka:∀t∈h5,0< C6 (h6 t)/\C6 (h6 t)<1/2:=by intro t ht;obtain⟨kf,ra⟩:=k5 t ht;rw[ra];exact ly _ kf
     have qk:0≤ ∑t∈h5,C6 (h6 t):=
      R5 λt ht=>(ka t ht).1.le
     rcases lt_or_ge h5.card 3 with sm|r2
     . interval_cases hrc:h5.card;{rw[Vw.mp hrc];simp}
       . obtain⟨ta,pd⟩:=Qp.mp hrc;have pv:ta∈h5:=pd▸W1 ta;rw[pd,Finset.sum_singleton]at kk;obtain⟨sp,sa⟩:=ka ta pv;have s9:(1:C)<(h8.card:C):=by linarith
         have rj:(h8.card:C)<2:=(by linarith);have hk1':1< h8.card:=(by exact_mod_cast s9);have hk2':h8.card<2:=(by exact_mod_cast rj);omega
       {obtain⟨ta,tb,l0,p2⟩:=y3.mp hrc;have pd:ta∈h5:=p2▸Z4 ta {tb};have sb:tb∈h5:=p2▸X7 (W1 tb);have r5:∑t∈h5,C6 (h6 t)<1:=(by rw[p2,Finset.sum_pair l0];linarith[(ka ta pd).2,(ka tb sb).2]);have q8:(0:C)<(h8.card:C):=(by linarith);have rn:(1:C)≤(h8.card:C):=(by have:0< h8.card:=(by exact_mod_cast q8);exact_mod_cast (Nat.succ_le_of_lt this));linarith}
     . have hge3':(3:C)≤(h5.card:C):=by exact_mod_cast r2
       have sy:(0:C)≤(h8.card:C):=L0 _;nlinarith
    have hk:∀t∈TR,t∈h5↔(q₀ - (V m t).1∈hh/\R.symm (x-t)∈e):=by
     intro t hv;constructor;{intro ho;exact⟨(k5 t ho).1,(B.mp (B.mp ho).1).2⟩}
     . rintro⟨kf,l4⟩;have pe:t∈h4:=B.mpr ⟨hv,l4⟩;refine B.mpr ⟨pe,?_⟩;obtain⟨_,ku,kp,lo,pl,qs,h1',h2'⟩:=(kd _).mp kf;obtain⟨h7,k0,rfl⟩:=B0.mp (hd.symm▸kp);obtain⟨hb,lu,rfl⟩:=B0.mp (hd.symm▸pl);have hz:(V m (x-t)).1=q₀ - (V m t).1:=by rw[E7,vy,l9]
       have rp:h7∈he t:=B.mpr ⟨k0,by
        rw[h9 h7 k0,R.apply_symm_apply,hz];exact h1'⟩
       have s8:hb∈he t:=B.mpr ⟨lu,by
        rw[h9 hb lu,R.apply_symm_apply,hz];exact h2'⟩
       have l0:h7≠hb:=(λh=>qs (C3 h3 h));have so:2≤(he t).card:=(by have lk:({h7,hb}:A6 _)⊆he t:=(by intro o k1;rcases B2.mp k1 with rfl|h;{exact rp};{rw[S.mp h];exact s8});exact f9 (by rw[zx l0]) (Vx lk));rcases ki t pe with h1|h2 <;> omega
    have pp:(∑t∈TR,∑q∈hh,
     if(V m t).1+q=q₀ then
      C6 (hf q)*(hl t q).indicator (λ_=>(1:C)) z
     else 0)=∑t∈h5,C6 (h6 t):=by
     have ky:∀t∈TR,(∑q∈hh,
      if(V m t).1+q=q₀ then
       C6 (hf q)*(hl t q).indicator (λ_=>(1:C)) z
      else 0)=if t∈h5 then C6 (h6 t) else 0:=by
      intro t hv;by_cases ho:t∈h5
      . rw[d5 ho];obtain⟨kf,l4⟩:=(hk t hv).mp ho
        have pr:∀q∈hh,((V m t).1+q=q₀)↔q=q₀ - (V m t).1:=
         λq _=>⟨λh=>n6 h,λh=>by rw[h];abel⟩
        rw[xz (q₀ - (V m t).1)];{rw[d5 (by abel),Kg ((kg t _ (by abel)).mpr l4),L5,(k5 t ho).2]};{intro q r0 l2;rw[a6 λh=>l2 ((pr q r0).mp h)]};{intro l6;exact absurd kf l6}
      . rw[a6 ho];refine L3 λq kf=>?_
        split_ifs with ke
        . have p5:q=q₀ - (V m t).1:=n6 ke
          have lm:z∉hl t q:=λq4=>
           ho ((hk t hv).mpr ⟨p5▸kf,(kg t q ke).mp q4⟩)
          rw[j4 lm,L7]
        {rfl}
     rw[E3 rfl ky,<-Kh];congr 1;ext t;simp only[B];exact⟨And.right,λho=>⟨(B.mp (B.mp ho).1).1,ho⟩⟩
    have pq:(∑t∈TR,∑q∈hh,
     if(V m t).1+q=q₀ then
      (hl t q).indicator (λ_=>(1:C)) z
     else 0)=(h5.card:C):=by
     have ky:∀t∈TR,(∑q∈hh,
      if(V m t).1+q=q₀ then
       (hl t q).indicator (λ_=>(1:C)) z
      else 0)=if t∈h5 then (1:C) else 0:=by
      intro t hv;by_cases ho:t∈h5;{rw[d5 ho];obtain⟨kf,l4⟩:=(hk t hv).mp ho;rw[xz (q₀ - (V m t).1)];{rw[d5 (by abel),Kg ((kg t _ (by abel)).mpr l4)]};{intro q _ l2;rw[a6 λh=>l2 (n6 h)]};{intro l6;exact absurd kf l6}}
      . rw[a6 ho];refine L3 λq kf=>?_
        split_ifs with ke
        . have p5:q=q₀ - (V m t).1:=n6 ke
          have lm:z∉hl t q:=λq4=>
           ho ((hk t hv).mpr ⟨p5▸kf,(kg t q ke).mp q4⟩)
          rw[j4 lm]
        {rfl}
     rw[E3 rfl ky,<-Kh,U1,f8,L5];congr 2;ext t;simp only[B];exact⟨And.right,λho=>⟨(B.mp (B.mp ho).1).1,ho⟩⟩
    rw[pp,pq];exact lc
  .
   push Not at k3
   have rl:(∑t∈TR,∑q∈hh,
    if(V m t).1+q=q₀ then
     C6 (hf q)*(hl t q).indicator (λ_=>(1:C)) z
    else 0)=0:=
    L3 λt ht=>L3 λq hq=>by
     split_ifs with ke;{rw[j4 (k3 t ht q hq ke),L7]};{rfl}
   have ru:(∑t∈TR,∑q∈hh,
    if(V m t).1+q=q₀ then
     (hl t q).indicator (λ_=>(1:C)) z
    else 0)=0:=
    L3 λt ht=>L3 λq hq=>by
     split_ifs with ke;{rw[j4 (k3 t ht q hq ke)]};{rfl}
   rw[rl,ru,L7])
open Classical in
private lemma vt {m:D5} {d:A6 (G (m+2))} {g:A5 (G (m+2))}
    (h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))
    (kq:I7 (H C (d:A5 (G (m+2)))) g)
    {h6 h7:E5 (m+2)}
    {R:G (m+2) ≃ₗᵢ[C] G (m+2)}
    (k8:∀x:G (m+2),(h6 x=0/\h7 x=0)↔(V m (R x)).1=0)
    (hd:(E5 (m+2))->(E5 2))
    (h3:A6 (G 2))
    (k2:(0:G 2)∈M (H C ((d.image (λv=>(V m (R v)).1):A6 (G 2)):A5 (G 2))))
    (ho:H C ((d.image (λv=>(V m (R v)).1):A6 (G 2)):A5 (G 2)) =
      (λx=>(V m x).1) '' (R '' H C (d:A5 (G (m+2)))))
    (hn:∀n∈(J d).filter (λn=>U h6⊓U h7≤ U n),
      ∀x:G (m+2),n x=hd n (V m (R x)).1)
    (hi:∀n∈(J d).filter (λn=>U h6⊓U h7≤ U n),
      ∀k7∈(J d).filter (λn=>U h6⊓U h7≤ U n),
      hd n=hd k7->n=k7)
    (k0:((J d).filter (λn=>U h6⊓U h7≤ U n)).image hd =
      J (d.image (λv=>(V m (R v)).1)))
    (hg:∀q:G 2,q∈h3 ↔
      q∈H C ((d.image (λv=>(V m (R v)).1):A6 (G 2)):A5 (G 2)) /\
        ∃hq∈J (d.image (λv=>(V m (R v)).1)),
        ∃hr∈J (d.image (λv=>(V m (R v)).1)),
          hq≠hr/\hq q=1/\hr q=1)
    (hk:∀q∈h3,
      0< C6 {u:G 2|∀η∈J (d.image (λv=>(V m (R v)).1)),η q=1->η u≤0} /\
      C6 {u:G 2|∀η∈J (d.image (λv=>(V m (R v)).1)),η q=1->η u≤0}<1/2)
    {e h9:C} (hD:0< e)
    (kj:R '' H C (d:A5 (G (m+2)))⊆A1 0 e)
    (_hR_ball:5*e< h9)
    (TR:A6 (G (m+2))) (hx:∀t,t∈TR↔t∈R '' g/\‖t‖≤ h9)
    (q₀ : G 2) :
    let P':=R '' H C (d:A5 (G (m+2)))
    let hp:A6 (G 2):=d.image (λv=>(V m (R v)).1)
    let h2:G 2->A5 (G 2):=λq=>
      {u:G 2|∀η∈J hp,η q=1->η u≤0}
    let h1:A5 (G m):={z:G m|‖(V m).symm (q₀,z)‖≤ h9-2*e}
    ∑t∈TR,∑q∈h3,
      (if(V m t).1+q=q₀ then
        C6 (h2 q) *
          (O (((λz=>(V m t).2+z) '' I2 P' q)∩h1)).toReal
      else 0)
    ≤(1/3)*∑t∈TR,∑q∈h3,
      (if(V m t).1+q=q₀ then
        (O (((λz=>(V m t).2+z) '' I2 P' q)∩h1)).toReal
      else 0):=by
 intro P' hp h2 h1;let l:=H C (d:A5 (G (m+2)));let j:=U h6⊓U h7;let kg:A6 (E5 (m+2)):=(J d).filter (λn=>j≤ U n);let h8:A6 (E5 (m+2)):=J d \ kg;have kp:C4 P':=(d.finite_toSet.isCompact_convexHull (𝕜:=C)).image R.continuous;have hb:C4 h1:=(by have hv:h1=I2 (A1 (0:G (m+2)) (h9-2*e)) q₀:=(by ext z;simp[h1,I2,B1,B5]);rw[hv];exact Z3 (H8 _ _) q₀);have hj:N8 h1:=hb.isClosed.measurableSet
 let hl:A5 (G m):=
  ⋃t∈(TR:A5 (G (m+2))),⋃n∈(h8:A5 (E5 (m+2))),{z:G m|n (R.symm ((V m).symm (q₀,z)-t))=1}
 have hh:O hl=0:=by
  refine M1 ((N3 TR _).trans ?_) bot_le
  have kb:∑t∈TR,O (⋃n∈(h8:A5 (E5 (m+2))),{z:G m|n (R.symm ((V m).symm (q₀,z)-t))=1})=0:=by
   refine L3 λt _=>?_
   refine M1 ((N3 h8 _).trans ?_) bot_le
   have hu:∑n∈h8,O {z:G m|n (R.symm ((V m).symm (q₀,z)-t))=1}=0:=by
    refine L3 λn hf=>?_
    have kc:¬(j≤ U n):=λhW=>(N1.mp hf).2
     (B.mpr ⟨(N1.mp hf).1,hW⟩)
    let ψ : E5 m:=n.comp (R.symm.toLinearMap.comp ((V m).symm.toLinearMap.comp (xy C (G 2) (G m))));have k4 : ψ≠0:=(by intro kn;apply kc;intro x ke;have kt:(V m (R x)).1=0:=(k8 x).mp ⟨ke.1,ke.2⟩;have ka:x=R.symm ((V m).symm (0,(V m (R x)).2)):=(by apply R.injective;apply(V m).injective;rw[R.apply_symm_apply,D];exact E0 kt rfl);show n x=0;rw[ka];exact C3 (λf:E5 m=>f (V m (R x)).2) kn)
    have kl:U ψ≠⊤:=by
     intro kr;apply k4;ext z;have:z∈U ψ:=by rw[kr];trivial
     exact this
    by_cases kf:({z:G m|n (R.symm ((V m).symm (q₀,z)-t))=1}).Nonempty
    . obtain⟨h4,k1⟩:=kf
      have kk:{z:G m|n (R.symm ((V m).symm (q₀,z)-t))=1}⊆(λw=>h4+w) '' (U ψ : A5 (G m)):=by
       intro z hz;refine⟨z-h4,?_,by abel⟩;show n (R.symm ((V m).symm (0,z-h4)))=0
       have k9:(V m).symm (0,z-h4)=((V m).symm (q₀,z)-t)-((V m).symm (q₀,h4)-t):=by
        rw[sub_sub_sub_cancel_right,<-E7];congr 1;apply E0 <;> simp
       rw[k9,E7,E7,hz,k1,T4]
      refine L6 kk ?_;have ki:(λw=>h4+w) '' (U ψ : A5 (G m))=(λw=>(-h4)+w) ⁻¹' (U ψ : A5 (G m)):=(by ext w;simp only[C7,J6];exact⟨λ⟨a,ha,h⟩=>by rw[<-h];simpa using ha,λhw=>⟨-h4+w,hw,by abel⟩⟩);rw[ki,K5];exact O8 O (U ψ) kl
    {rw[O3.mp kf,measure_empty]}
   rw[hu]
  rw[kb]
 let h5:G (m+2)->G 2->A5 (G m):=λt q=>
  (λz=>(V m t).2+z) '' I2 P' q
 have o:∀(t:G (m+2)) (q:G 2),c5 ((h5 t q).indicator (λ_=>(1:C))) h1 O/\∫ z in h1,(h5 t q).indicator (λ_=>(1:C)) z=(O (h5 t q∩h1)).toReal:=by
  intro t q;have hAc:C4 (h5 t q):=(Z3 kp q).image (continuous_const.add D3);have kd:N8 (h5 t q):=hAc.isClosed.measurableSet
  have kh:c5 ((h5 t q).indicator (λ_=>(1:C))) h1 O:=
   (continuousOn_const.integrableOn_compact hb).indicator kd
  refine⟨kh,?_⟩;rw[setIntegral_indicator kd,setIntegral_const,Qt,P,L5,Jk]
 let fL:G m->C:=λz=>
  ∑t∈TR,∑q∈h3,
   if(V m t).1+q=q₀ then
    C6 (h2 q)*(h5 t q).indicator (λ_=>(1:C)) z
   else 0
 let fR:G m->C:=λz=>
  (1/3)*∑t∈TR,∑q∈h3,
   if(V m t).1+q=q₀ then
    (h5 t q).indicator (λ_=>(1:C)) z
   else 0
 have k3:c5 fL h1 O:=
  g9 _ λt _=>g9 _ λq _=>by
   split_ifs;{exact(o t q).1.const_mul _};{exact n7}
 have k5:c5 fR h1 O:=
  (g9 _ λt _=>g9 _ λq _=>by
   split_ifs;{exact(o t q).1}
   . exact n7).const_mul _
 have k6:fL ≤ᵐ[volume.restrict h1] fR:=by
  have he:volume.restrict h1 hl=0:=
   M1 ((Zt hl).trans hh.le) bot_le
  filter_upwards [ae_restrict_mem hj,compl_mem_ae_iff.mpr he] with z hzB hzZ
  exact jp h0 kq hd h3 k2 ho hn hi k0
   hg hk hD kj TR hx q₀ z hzB
   (λt ht n hf ks=>hzZ (E6 ht (E6 hf ks)))
 have hc:=integral_mono_ae k3 k5 k6
 have ko:∫ z in h1,fL z=∑t∈TR,∑q∈h3,
  if(V m t).1+q=q₀ then
   C6 (h2 q)*(O (h5 t q∩h1)).toReal
  else 0:=by
  dsimp only[fL]
  rw[integral_finsetSum _ λt _=>g9 _ λq _=>by
   split_ifs;exact(o t q).1.const_mul _;exact n7]
  refine E3 rfl λt _=>?_
  rw[integral_finsetSum _ λq _=>by
   split_ifs;exact(o t q).1.const_mul _;exact n7]
  refine E3 rfl λq _=>?_
  split_ifs;{rw[integral_const_mul,(o t q).2]};{simp}
 have km:∫ z in h1,fR z=(1/3)*∑t∈TR,∑q∈h3,
  if(V m t).1+q=q₀ then
   (O (h5 t q∩h1)).toReal
  else 0:=by
  dsimp only[fR]
  rw[integral_const_mul,integral_finsetSum _ λt _=>g9 _ λq _=>by
   split_ifs;exact(o t q).1;exact n7]
  congr 1;refine E3 rfl λt _=>?_
  rw[integral_finsetSum _ λq _=>by
   split_ifs;exact(o t q).1;exact n7]
  refine E3 rfl λq _=>?_
  split_ifs;{exact(o t q).2};{simp}
 rw[ko,km]at hc;exact hc
open Classical in
private lemma w6 {α : Type*}[AddGroup α](d:A6 α)(j:∀x∈d,-x∈d)(f:∀x∈d,-x≠x):Even d.card:=by
 induction hcard:d.card using xs generalizing d with
 | _ k ih=>
  rcases d.eq_empty_or_nonempty with rfl|⟨a,ha⟩;{exact⟨0,by simp[<-hcard]⟩}
  . let S':=(d.erase a).erase (-a);have m : -a∈d.erase a:=J5.mpr ⟨f a ha,j a ha⟩;have hcard':S'.card+2=d.card:=(by have h1':S'.card+1=(d.erase a).card:=Zv m;have h2':(d.erase a).card+1=d.card:=Zv ha;omega);have hcl':∀x∈S',-x∈S':=by intro x l;have e:=J5.mp l;have g:=J5.mp e.2;refine J5.mpr ⟨λh=>g.1 (neg_inj.mp h),J5.mpr ⟨λh=>e.1 (by rw[<-h,I5]),j x g.2⟩⟩
    have hfp':∀x∈S',-x≠x:=λx l=>
     f x (J5.mp (J5.mp l).2).2
    obtain⟨r,n⟩:=ih S'.card (by omega) S' hcl' hfp' rfl;exact⟨r+1,by omega⟩
open Classical in
private lemma xe {m:D5} {j:A6 (G (m+2))} {o:A5 (G (m+2))}
    (h0:(0:G (m+2))∈M (H C (j:A5 (G (m+2)))))
    (lz:∀x,x∈H C (j:A5 (G (m+2)))↔-x∈H C (j:A5 (G (m+2))))
    (hr:∀v∈j,-v∈j)
    (kh:I7 (H C (j:A5 (G (m+2)))) o)
    {h6 h8:E5 (m+2)}
    (h1:h6∈J j) (h2:h8∈J j) (l4:h6≠h8) (kd:h6≠-h8)
    (k3:∃kw∈H C (j:A5 (G (m+2))),
      h6 kw=1/\h8 kw=1/\∀he∈J j,he≠h6->he≠h8->he kw<1) :
    let h4:=U h6⊓U h8
    let hh:=(J j).filter (λhe=>h4≤ U he)
    hh.card=4\/hh.card=6:=by
 intro h4 hh;have p9:=K9 (by omega) h0 hr h1 h2 l4 kd;obtain⟨g,kq,lf⟩:=zo p9
 obtain⟨lj,_,ky,pb,hc,aW,kx,kl,li,hu,kj,_,_,l8,ko,kg,hv,hn,_⟩:=
  n0 h0 lz hr kh h1 h2 l4 kd k3 kq lf
 let l:=H C (j:A5 (G (m+2)));let P':=g '' l;let T':=g '' o;let ls:A6 (G 2):=j.image (λv=>(V m (g v)).1)
 let hd:G 2->A5 (G 2):=λq=>
  {u:G 2|∀η∈J ls,η q=1->η u≤0}
 have pn:C4 l:=j.finite_toSet.isCompact_convexHull (𝕜:=C);have pr:K8 C l:=Q7 C _;have k8:C4 P':=pn.image g.continuous;have ph:K8 C P':=pr.linear_image g.toLinearMap;have h0':(0:G (m+2))∈M P':=by have lx:T1 (g '' M l):=g.toHomeomorph.isOpenMap _ I0;exact K1 (V7 A8) lx ⟨0,h0,y5 g⟩
 have hTil':I7 P' T':=by
  refine⟨?_,?_⟩
  . ext z;simp only[I1,m6,iff_true,T',P',C7];have hz:g.symm z∈⋃t∈o,(λx=>t+x) '' l:=by rw[kh.1];trivial
    obtain⟨t,ht,p,hp,k6⟩:=by simpa only[I1,C7]using hz
    exact⟨g t,⟨t,ht,rfl⟩,g p,⟨p,hp,rfl⟩,by rw[<-B4,k6,g.apply_symm_apply]⟩
  . rintro _ ⟨t,ht,rfl⟩ _ ⟨t',kn,rfl⟩ k5;have hne':t≠t':=λho=>k5 (C3 g ho)
    have ln:∀s:G (m+2),(λx=>g s+x) '' P'=g '' ((λx=>s+x) '' l):=(by intro s;ext z;simp only[P',C7];constructor;{rintro⟨_,⟨p,hp,rfl⟩,rfl⟩;exact⟨s+p,⟨p,hp,rfl⟩,B4 g s p⟩};{rintro⟨_,⟨p,hp,rfl⟩,rfl⟩;exact⟨g p,⟨p,hp,rfl⟩,(B4 g s p).symm⟩});rw[ln t,ln t'];change T3 (M (⇑g.toHomeomorph '' _)) (M (⇑g.toHomeomorph '' _));rw[<-g.toHomeomorph.image_interior,<-g.toHomeomorph.image_interior];exact d7 g.injective (kh.2 t ht t' kn hne')
 obtain⟨D0,p3⟩:=k8.isBounded.subset_closedBall 0;let d:=max D0 1;have hD:0< d:=D9 U2 (o4 _ _);have kc:P'⊆A1 0 d:=p3.trans (X6 (i8 _ _));have ke:0<(O P').toReal:=C1 k8 ⟨0,h0'⟩
 have lu:0<(O (A1 (0:G (m+2)) 1)).toReal:=
  C1 (H8 0 1)
   ⟨0,K1 j6 R9 (G8 U2)⟩
 let e:D5:=hh.card;have ll:hc.card=e:=l8.trans hu.symm;have hangle_sum':∑q∈hc,C6 (hd q)=(e:C)/2-1:=by rw[kg,<-hu]
 have kz:∀h5:C,5*d< h5->(h5-4*d)^(m+2)*(((e:C)/2-1 - (e:C)/3)*aW)≤((h5+d)^(m+2)-(h5-4*d)^(m+2))*((e:C)*aW):=by
  intro h5 ld;obtain⟨pj,p0,kv⟩:=H2.mp I0 (0:G (m+2)) h0'
  have l9:(T'∩A1 (0:G (m+2)) h5).Finite:=
   T7 (by linarith:0<2*pj) Y9
    (λ_ ht _ kn k5=>d8 p0 kv hTil'.2 ht kn k5)
  let TR:A6 (G (m+2)):=l9.toFinset;have hg:∀t,t∈TR↔t∈T'/\‖t‖≤ h5:=(λt=>by simp[TR,B1,B5]);let h9:A6 (G (m+2)):=TR.filter (λt=>‖t‖≤ h5-3*d);let h7:A6 (G (m+2)):=TR.filter (λt=>¬(‖t‖≤ h5-3*d));let hf:G 2->A5 (G m):=(λq₀=>{z:G m|‖(V m).symm (q₀,z)‖≤ h5-2*d});let Qs:A6 (G 2):=TR.biUnion (λt=>hc.image (λq=>(V m t).1+q))
  have k0:∑q₀∈Qs,∑t∈TR,∑q∈hc,
   (if(V m t).1+q=q₀ then
    C6 (hd q)*(O (((λz=>(V m t).2+z) '' I2 P' q)∩hf q₀)).toReal
   else 0)
   ≤(1/3)*∑q₀∈Qs,∑t∈TR,∑q∈hc,
    (if(V m t).1+q=q₀ then
     (O (((λz=>(V m t).2+z) '' I2 P' q)∩hf q₀)).toReal
    else 0):=by
   rw[Ku]
   exact jr λq₀ _=>
    vt h0 kh kq pb hc lj ky kx kl li
     kj ko hD kc ld TR hg q₀
  have l2:∀(w:G 2->C),
   (∑q₀∈Qs,∑t∈TR,∑q∈hc,
    if(V m t).1+q=q₀ then
     w q*(O (((λz=>(V m t).2+z) '' I2 P' q)∩hf q₀)).toReal
    else 0) =
   ∑t∈TR,∑q∈hc,w q*(O (((λz=>(V m t).2+z) '' I2 P' q)∩hf ((V m t).1+q))).toReal:=by
   intro w;rw[Zk];refine E3 rfl λt ht=>?_
   rw[Zk];refine E3 rfl λq hq=>?_
   have lw:(V m t).1+q∈Qs:=
    y4.mpr ⟨t,ht,B0.mpr ⟨q,hq,rfl⟩⟩
   rw[xz ((V m t).1+q)];{rw[d5 rfl]};{intro q₀ _ k5;rw[a6 k5.symm]};{intro pd;exact absurd lw pd}
  have lv:=l2 (λq=>C6 (hd q));have l1:=l2 (λ_=>(1:C));simp only[x5]at l1;rw[lv,l1]at k0;have p1:TR=h9∪h7:=(by ext t;simp only[h9,h7,i5,B];tauto);have k7:T3 h9 h7:=(by rw[Vr];intro t h1 h2;exact(B.mp h2).2 (B.mp h1).2);have hl:∀(t:G (m+2)) (q:G 2),O ((λz=>(V m t).2+z) '' I2 P' q)=O (I2 P' q):=(by intro t q;have k4:(λz=>(V m t).2+z) '' I2 P' q=(λz=>(-(V m t).2)+z) ⁻¹' I2 P' q:=(by ext z;simp only[C7,J6];exact⟨λ⟨a,ha,h⟩=>by rw[<-h];simpa using ha,λhz=>⟨-(V m t).2+z,hz,by abel⟩⟩);rw[k4,K5]);have k1:∀t∈h9,∀q∈hc,(O (((λz=>(V m t).2+z) '' I2 P' q)∩hf ((V m t).1+q))).toReal=aW:=(by intro t ht q hq;have ku:(λz=>(V m t).2+z) '' I2 P' q⊆hf ((V m t).1+q):=(by rintro _ ⟨w,hw,rfl⟩;show ‖(V m).symm ((V m t).1+q,(V m t).2+w)‖≤ h5-2*d;have ho:(V m).symm ((V m t).1+q,(V m t).2+w)=t+(V m).symm (q,w):=(by apply(V m).injective;rw[B4,D,D];rfl);rw[ho];have p5:‖(V m).symm (q,w)‖≤ d:=(by simpa[B1,B5]using kc hw);have k9:‖t‖≤ h5-3*d:=(B.mp ht).2;exact(T0 _ _).trans (by linarith));rw[zu.mpr ku,hl];exact(hn q hq).2)
  have kp:∀t∈h7,∀q∈hc,(O (((λz=>(V m t).2+z) '' I2 P' q)∩hf ((V m t).1+q))).toReal≤ aW:=by
   intro t _ q hq
   have p7:O ((λz=>(V m t).2+z) '' I2 P' q)≠⊤:=
    ((Z3 k8 q).image (continuous_const.add D3)).measure_lt_top.ne
   have p6:=H6 p7
    (G0 (a8 (t:=hf ((V m t).1+q))))
   rw[hl]at p6;exact p6.trans (hn q hq).2.le
  rw[p1,Zg k7,Zg k7]at k0;have la:(∑t∈h9,∑q∈hc,C6 (hd q)*(O (((λz=>(V m t).2+z) '' I2 P' q)∩hf ((V m t).1+q))).toReal)=(h9.card:C)*(((e:C)/2-1)*aW):=(by have h1:∀t∈h9,(∑q∈hc,C6 (hd q)*(O (((λz=>(V m t).2+z) '' I2 P' q)∩hf ((V m t).1+q))).toReal)=((e:C)/2-1)*aW:=(λt ht=>by rw[E3 rfl λq hq=>by rw[k1 t ht q hq],<-Finset.sum_mul,hangle_sum']);rw[E3 rfl h1,U1,f8]);have lg:(∑t∈h9,∑q∈hc,(O (((λz=>(V m t).2+z) '' I2 P' q)∩hf ((V m t).1+q))).toReal)=(h9.card:C)*((e:C)*aW):=by have h1:∀t∈h9,(∑q∈hc,(O (((λz=>(V m t).2+z) '' I2 P' q)∩hf ((V m t).1+q))).toReal)=(e:C)*aW:=(λt ht=>by rw[E3 rfl λq hq=>k1 t ht q hq,U1,f8,ll]);rw[E3 rfl h1,U1,f8]
  have lq:0≤ ∑t∈h7,∑q∈hc,C6 (hd q)*(O (((λz=>(V m t).2+z) '' I2 P' q)∩hf ((V m t).1+q))).toReal:=
   R5 λ_ _=>R5 λq _=>
    S2 (Qd _) G7
  have lr:(∑t∈h7,∑q∈hc,(O (((λz=>(V m t).2+z) '' I2 P' q)∩hf ((V m t).1+q))).toReal)≤(h7.card:C)*((e:C)*aW):=by
   calc _≤ ∑t∈h7,∑q∈hc,aW:=
         jr λt ht=>jr λq hq=>kp t ht q hq
    _=(h7.card:C)*((e:C)*aW):=by simp[U1,f8,ll]
  have ki:(h9.card:C)*(((e:C)/2-1 - (e:C)/3)*aW)≤(h7.card:C)*((e:C)*aW):=by
   rw[la,lg]at k0
   have pu:0≤(h7.card:C)*((e:C)*aW):=
    S2 (L0 _) (S2 (L0 _) hv.le)
   linarith
  have ks:(h5-4*d)^(m+2)*(O (A1 (0:G (m+2)) 1)).toReal≤(h9.card:C)*(O P').toReal:=by
   have p8:A1 (0:G (m+2)) (h5-4*d)⊆⋃t∈(h9:A5 (G (m+2))),(λx=>t+x) '' P':=by
    intro x hx;have px:‖x‖≤ h5-4*d:=by simpa[B1,B5]using hx
    have pk:x∈⋃t∈T',(λy=>t+y) '' P':=(by rw[hTil'.1];trivial);obtain⟨t,pc,p,kk,k6⟩:=(by simpa only[I1,C7]using pk);have p5:‖p‖≤ d:=(by simpa[B1,B5]using kc kk);have k9:‖t‖≤ h5-3*d:=(by have:t=x-p:=w4 k6;rw[this];exact(c4 x p).trans (by linarith));have pp:t∈h9:=B.mpr ⟨(hg t).mpr ⟨pc,by linarith⟩,k9⟩;exact E6 pp ⟨p,kk,k6⟩
   have kb:O (A1 (0:G (m+2)) (h5-4*d))≤(h9.card:x1)*O P':=by
    calc O (A1 (0:G (m+2)) (h5-4*d))
          ≤ O (⋃t∈(h9:A5 (G (m+2))),(λx=>t+x) '' P'):=G0 p8
     _≤ ∑t∈h9,O ((λx=>t+x) '' P'):=N3 _ _
     _=(h9.card:x1)*O P':=by
      have po:∀t:G (m+2),O ((λx=>t+x) '' P')=O P':=(λt=>by have k4:(λx=>t+x) '' P'=(λx=>(-t)+x) ⁻¹' P':=(by ext y;simp only[C7,J6];exact⟨λ⟨a,ha,h⟩=>by rw[<-h];simpa using ha,λhy=>⟨-t+y,hy,by abel⟩⟩);rw[k4,K5])
      simp_rw[po];simp
   have l3:=H6 (x9 (xg _) k8.measure_lt_top.ne) kb;rw[O7 (by linarith:0< h5-4*d),K4,J1 (W2 (by linarith) _),K4,d0]at l3;exact l3
  have kr:(h7.card:C)*(O P').toReal≤((h5+d)^(m+2)-(h5-4*d)^(m+2))*(O (A1 (0:G (m+2)) 1)).toReal:=by
   have p2:⋃t∈(h7:A5 (G (m+2))),M ((λx=>t+x) '' P') ⊆
    A1 (0:G (m+2)) (h5+d) \
     A1 (0:G (m+2)) (h5-4*d):=by
    intro x hx;obtain⟨t,p4,pt⟩:=by simpa only[I1]using hx
    have pe:t∈TR:=(B.mp p4).1;have pw:h5-3*d<‖t‖:=lt_of_not_ge (B.mp p4).2;have pv:‖t‖≤ h5:=((hg t).mp pe).2;obtain⟨p,kk,k6⟩:=A8 pt;have p5:‖p‖≤ d:=(by simpa[B1,B5]using kc kk);rw[xh,B1,B5,B1,B5,not_le];refine⟨by rw[<-k6];exact(T0 t p).trans (by linarith),?_⟩;have:‖t‖≤‖x‖+‖p‖:=(by have h1:t=x-p:=w4 k6;rw[h1];exact c4 x p);linarith
   have lh:(h7:A5 (G (m+2))).PairwiseDisjoint (λt=>M ((λx=>t+x) '' P')):=by
    intro t ht t' kn k5
    exact hTil'.2 t ((hg t).mp (B.mp ht).1).1
     t' ((hg t').mp (B.mp kn).1).1 k5
   have km:∀t:G (m+2),O (M ((λx=>t+x) '' P'))=O P':=(by intro t;rw[B7];have k4:(λx=>t+x) '' M P'=(λx=>(-t)+x) ⁻¹' M P':=(by ext y;simp only[C7,J6];exact⟨λ⟨a,ha,h⟩=>by rw[<-h];simpa using ha,λhy=>⟨-t+y,hy,by abel⟩⟩);rw[k4,K5,(K6 k8 ph).1])
   have kb:(h7.card:x1)*O P'≤ O (A1 (0:G (m+2)) (h5+d) \ A1 (0:G (m+2)) (h5-4*d)):=by
    calc (h7.card:x1)*O P'
          = ∑t∈h7,O (M ((λx=>t+x) '' P')):=by simp_rw[km];simp
     _=O (⋃t∈(h7:A5 (G (m+2))),M ((λx=>t+x) '' P')):=(zw lh (λ_ _=>isOpen_interior.measurableSet)).symm
     _≤ _:=G0 p2
   have k2:A1 (0:G (m+2)) (h5-4*d)⊆A1 (0:G (m+2)) (h5+d):=X6 (by linarith)
   have l7:O (A1 (0:G (m+2)) (h5-4*d))≠⊤:=
    (H8 _ _).measure_lt_top.ne
   have ka:O (A1 (0:G (m+2)) (h5+d))≠⊤:=
    (H8 _ _).measure_lt_top.ne
   rw[measure_sdiff k2 Metric.isClosed_closedBall.nullMeasurableSet l7]at kb;have l3:=H6 (Vv ka) kb;rw[K4,d0,Zu (G0 k2) ka,O7 (by linarith:0< h5+d),O7 (by linarith:0< h5-4*d),K4,J1 (W2 (by linarith) _),K4,J1 (W2 (by linarith) _)]at l3;linarith
  by_cases l0:0≤((e:C)/2-1 - (e:C)/3)*aW;{have h1:=E9 ks l0;have h2:=E9 ki ke.le;have h3:=E9 kr (S2 (L0 e) hv.le);nlinarith}
  . have pg:((e:C)/2-1 - (e:C)/3)*aW<0:=lt_of_not_ge l0
    have pm:(h5-4*d)^(m+2)*(((e:C)/2-1 - (e:C)/3)*aW)≤0:=
     S8 (W2 (by linarith) _) pg.le
    have pl:0≤((h5+d)^(m+2)-(h5-4*d)^(m+2))*((e:C)*aW):=
     S2 (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _))
      (S2 (L0 e) hv.le)
    linarith
 have pa:((e:C)/2-1 - (e:C)/3)*aW≤0:=by
  have pf:∀n:D5,
   let Rb:=(n:C)+6*d
   (1-4*d/Rb)^(m+2)*(((e:C)/2-1 - (e:C)/3)*aW)≤((1+d/Rb)^(m+2)-(1-4*d/Rb)^(m+2))*((e:C)*aW):=by
   intro n Rb;have hR:5*d< Rb:=by dsimp only[Rb];linarith[L0 (α:=C) n]
   have kf:0< Rb:=(by linarith);have kt:0< Rb^(m+2):=Zq kf _;have hb:=kz Rb hR;have h1':(Rb-4*d)^(m+2)/Rb^(m+2)=(1-4*d/Rb)^(m+2):=(by rw[<-div_pow];congr 1;field_simp[kf.ne']);have h2':(Rb+d)^(m+2)/Rb^(m+2)=(1+d/Rb)^(m+2):=(by rw[<-div_pow];congr 1;field_simp[kf.ne']);have h3':=f5 hb kt.le;have hL:(Rb-4*d)^(m+2)*(((e:C)/2-1 - (e:C)/3)*aW)/Rb^(m+2)=(1-4*d/Rb)^(m+2)*(((e:C)/2-1 - (e:C)/3)*aW):=(by rw[mul_div_right_comm,h1']);have hR':((Rb+d)^(m+2)-(Rb-4*d)^(m+2))*((e:C)*aW)/Rb^(m+2)=((1+d/Rb)^(m+2)-(1-4*d/Rb)^(m+2))*((e:C)*aW):=(by rw[mul_div_right_comm,sub_div,h2',h1']);rw[hL,hR']at h3';exact h3'
  have hi:J3 (λn:D5=>(1:C)/((n:C)+6*d)) M8 (𝓝 0):=
   tendsto_const_nhds.div_atTop (T6 M8 (6*d) U7)
  have lb:J3 (λn:D5=>(1-4*d/((n:C)+6*d))^(m+2)*(((e:C)/2-1 - (e:C)/3)*aW))
   M8 (𝓝 (((e:C)/2-1 - (e:C)/3)*aW)):=by
   have h1':J3 (λn:D5=>1-4*d/((n:C)+6*d)) M8 (𝓝 1):=(by have h0':J3 (λn:D5=>4*d/((n:C)+6*d)) M8 (𝓝 0):=(by simpa[zk]using (hi.const_mul (4*d)));simpa using tendsto_const_nhds.sub h0');simpa using (h1'.pow (m+2)).mul_const (((e:C)/2-1 - (e:C)/3)*aW)
  have l5:J3 (λn:D5=>
   ((1+d/((n:C)+6*d))^(m+2)-(1-4*d/((n:C)+6*d))^(m+2))*((e:C)*aW))
   M8 (𝓝 0):=by
   have h1':J3 (λn:D5=>1+d/((n:C)+6*d)) M8 (𝓝 1):=(by have h0':J3 (λn:D5=>d/((n:C)+6*d)) M8 (𝓝 0):=(by simpa[zk]using (hi.const_mul d));simpa using tendsto_const_nhds.add h0');have h2':J3 (λn:D5=>1-4*d/((n:C)+6*d)) M8 (𝓝 1):=(by have h0':J3 (λn:D5=>4*d/((n:C)+6*d)) M8 (𝓝 0):=(by simpa[zk]using (hi.const_mul (4*d)));simpa using tendsto_const_nhds.sub h0');simpa using ((h1'.pow (m+2)).sub (h2'.pow (m+2))).mul_const ((e:C)*aW)
  exact z4 lb l5 (M4 pf)
 have pq:e≤6:=(by have ly:(e:C)≤6:=(by nlinarith);exact_mod_cast ly)
 have ps:4≤ e:=by
  have lp:h6≠-h6:=(λho=>by have h0':h6=0:=(by ext x;have h:=C3 (λf:E5 (m+2)=>f x) ho;change h6 x = -(h6 x) at h;change h6 x=0;linarith);exact F2 (by omega) (F3.mp h1) h0');have lm:h8≠-h8:=(λho=>by have h0':h8=0:=(by ext x;have h:=C3 (λf:E5 (m+2)=>f x) ho;change h8 x = -(h8 x) at h;change h8 x=0;linarith);exact F2 (by omega) (F3.mp h2) h0')
  have ku:({h6,-h6,h8,-h8}:A6 (E5 (m+2)))⊆hh:=by
   intro he hj;simp only[B2,S]at hj;rcases hj with rfl|rfl|rfl|rfl;{exact B.mpr ⟨h1,inf_le_left⟩}
   . exact B.mpr ⟨F9 hr h1,λx hx=>by
      show (-h6) x=0;simp[show h6 x=0 from hx.1]⟩
   {exact B.mpr ⟨h2,inf_le_right⟩}
   . exact B.mpr ⟨F9 hr h2,λx hx=>by
      show (-h8) x=0;simp[show h8 x=0 from hx.2]⟩
  have lo:({h6,-h6,h8,-h8}:A6 (E5 (m+2))).card=4:=(by rw[Q9,Q9,Q9,Vn];{simp[lm]};{simp only[B2,S,not_or];exact⟨λh=>kd (by rw[<-I5 h6,h]),λh=>l4 (neg_inj.mp h)⟩};{simp[lp,l4,kd]});rw[<-lo];exact Vx ku
 have l6:Even e:=by
  have lk:∀he∈hh,-he∈hh:=λhe hj=>
   B.mpr ⟨F9 hr (B.mp hj).1,λx hx=>by show (-he) x=0;simp[show he x=0 from (B.mp hj).2 hx]⟩
  have lc:∀he∈hh,-he≠he:=(λhe hj ho=>by apply F2 (by omega) (F3.mp (B.mp hj).1);ext x;have h:=C3 (λf:E5 (m+2)=>f x) ho;change -(he x)=he x at h;change he x=0;linarith);exact w6 hh lk lc
 obtain⟨k,hk⟩:=l6;omega
private noncomputable def H9 {d:D5} (e:E5 d):C:=
  ‖g3 e‖+1
private lemma H5 {d:D5}(e:E5 d):0< H9 e:=by dsimp only[H9];linarith[B8 (g3 e)]
private lemma M9 {d:D5}(e:E5 d)(x:G d) :
 |e x|≤ H9 e*‖x‖:=by
  have f : |e x|≤‖g3 e‖*‖x‖:=(by simpa[L1]using (g3 e).le_opNorm x);dsimp only[H9];nlinarith[B8 x]
private lemma N4 {d:D5}{e:A5 (G d)}(h3:T1 e)(h0:e.Nonempty){ι : Type*}(f:A6 ι)(g : ι->a3 C (G d))(l:∀i∈f,g i≠⊤):∃x∈e,∀i∈f,x∉g i:=by
 let j:A5 (G d):=⋃i∈(f:A5 ι),(g i:A5 (G d))
 have h1:O j=0:=by
  refine M1 ?_ bot_le
  calc O j≤ ∑i∈f,O (g i:A5 (G d)):=N3 f _
   _=0:=by
    rw[L3];intro i w;exact O8 O (g i) (l i w)
 by_contra m;push Not at m;have o:e⊆j:=(λx hx=>by obtain⟨i,w,h2⟩:=m x hx;exact E6 w h2);have n:0< O e:=h3.measure_pos O h0;have h4:O e=0:=L6 o h1;exact n.ne' h4
open Classical in
private noncomputable def P8 {m:D5} {d:A6 (G (m+2))} {e:A5 (G (m+2))}
    (l:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))
    (f:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))
    (g:I7 (H C (d:A5 (G (m+2)))) e)
    (j:E5 (m+2)):G (m+2):=
  (2:C)•M2 (by omega) l f g j
private lemma zd {m:D5}{d:A6 (G (m+2))}{e:A5 (G (m+2))}(n:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(f:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(l:∀v∈d,-v∈d)(g:I7 (H C (d:A5 (G (m+2)))) e){j:E5 (m+2)}(o:j∈J d):P8 n f g (-j) = -P8 n f g j:=by dsimp only[P8];rw[jv (by omega) n f l g o,Qb]
private lemma vu {m:D5}{d:A6 (G (m+2))}{e:A5 (G (m+2))}(n:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(f:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(g:I7 (H C (d:A5 (G (m+2)))) e){j:E5 (m+2)}(l:j∈J d):j (P8 n f g j)=2:=by dsimp only[P8];rw[X,P,Z9 (by omega) n f g l];ring
private lemma K0 {m:D5}{d:A6 (G (m+2))}{e:A5 (G (m+2))}(n:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(f:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(g:I7 (H C (d:A5 (G (m+2)))) e){j:E5 (m+2)}(o:j∈J d){x:G (m+2)}(h2:x∈H C (d:A5 (G (m+2))))(l:j x=1):x-P8 n f g j∈H C (d:A5 (G (m+2)))/\(-j) (x-P8 n f g j)=1:=by have h1:=(R8 (by omega) n f g o x).mp ⟨h2,l⟩;have w : -(P8 n f g j-x)=x-P8 n f g j:=(by abel);refine⟨?_,?_⟩;{rw[<-w];exact(f _).mp h1.1};{simp only[B3,E7,l,vu n f g o];ring}
open Classical in
private noncomputable def o1 {m:D5} {d:A6 (G (m+2))} {e:A5 (G (m+2))}
    (j:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))
    (f:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))
    (g:I7 (H C (d:A5 (G (m+2)))) e) :
    a3 vo (G (m+2)):=
  B6 vo ((J d).image (P8 j f g):A5 (G (m+2)))
private lemma P0 {m:D5} {d:A6 (G (m+2))} {e:A5 (G (m+2))}
    (n:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))
    (f:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))
    (g:I7 (H C (d:A5 (G (m+2)))) e)
    {j:E5 (m+2)} (l:j∈J d) :
    P8 n f g j∈o1 n f g:=
  I9 (T9.mpr (B0.mpr ⟨j,l,rfl⟩))
open Classical in
private noncomputable def N {d:D5} (e:A6 (G d)) (q:G d) :
    A6 (E5 d):=
  (J e).filter (λf=>f q=1)
open Classical in
private lemma Q {d:D5}{e:A6 (G d)}{q:G d}{f:E5 d}:f∈N e q↔f∈J e/\f q=1:=by simp[N]
private noncomputable def D2 {d:D5} (e:A6 (G d)) (q:G d) :
    a3 C (G d):=
  ⨅ f∈N e q,U f
private lemma I8 {d:D5}{e:A6 (G d)}{q w:G d}:w∈D2 e q↔∀f∈N e q,f w=0:=by simp[D2,Submodule.mem_iInf,O2]
private def S9 {d:D5} (e:A6 (E5 d)):A5 (G d):=
  {u:G d|∀f∈e,f u≤0}
private def F4 {d:D5} (e:A6 (E5 d)):A5 (G d):=
  {u:G d|∀f∈e,f u<0}
private lemma Y0 {d:D5}(e:A6 (E5 d)):T1 (F4 e):=by
 have g:F4 e=⋂f∈(e:A5 (E5 d)),{u:G d|f u<0}:=(by ext u;simp[F4]);rw[g]
 exact P7 λf _=>
  d6 (Y f) A9
private lemma U3 {d:D5}{e:A6 (G d)}(q:G d) : -q∈F4 (N e q):=by intro g f;rw[G4,(Q.mp f).2];norm_num
private def J9 {m:D5} {d:A6 (G (m+2))} {f:A5 (G (m+2))}
    (o:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))
    (j:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))
    (l:I7 (H C (d:A5 (G (m+2)))) f)
    (q:G (m+2)) (e:A6 (G (m+2))):Prop:=
  (0:G (m+2))∈e /\
  (∀g∈e,g∈o1 o j l) /\
  (∀g∈e,q-g∈H C (d:A5 (G (m+2)))) /\
  (∀u:G (m+2),∃g∈e,u∈S9 (N d (q-g))) /\
  (∀g∈e,∀n∈e,g≠n->
    T3 (F4 (N d (q-g))) (F4 (N d (q-n)))) /\
  (∀g∈e,∀w∈N d (q-g),g+P8 o j l w∈e)
private lemma P1 {m:D5}{d:A6 (G (m+2))}{e:A5 (G (m+2))}(l:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(g:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(hj:∀v∈d,-v∈d)(j:I7 (H C (d:A5 (G (m+2)))) e){x:G (m+2)}(k4:x∈H C (d:A5 (G (m+2)))){h4:E5 (m+2)}(hg:h4∈N d x):D2 d (x-P8 l g j h4)=D2 d x:=by
 have k3:∀{z:G (m+2)} {η : E5 (m+2)},z∈H C (d:A5 (G (m+2)))->η∈N d z->D2 d z≤ D2 d (z-P8 l g j η):=by
  intro z η k2 hl w hw;rw[I8]at hw ⊢;intro h5 hn;have hq : η∈J d:=(Q.mp hl).1;have hp : η z=1:=(Q.mp hl).2;have hk:h5∈J d:=(Q.mp hn).1;have hi:h5 (z-P8 l g j η)=1:=(Q.mp hn).2
  have ho:∃o:C,0< o/\z+o•w∈H C (d:A5 (G (m+2)))/\z-o•w∈H C (d:A5 (G (m+2))):=by
   let h3:=(J d).filter (λf=>f z<1)
   have k7:∀f∈h3,0<(1-f z)/(H9 f*(‖w‖+1)):=λf n=>
    M3 (sub_pos.mpr (B.mp n).2)
     (I3 (H5 f) (by linarith[B8 w]))
   obtain⟨o,h9,hh⟩:∃o:C,0< o/\∀f∈h3,o≤(1-f z)/(H9 f*(‖w‖+1)):=by
    rcases h3.eq_empty_or_nonempty with hE|kb;{exact⟨1,U2,λf n=>by rw[hE]at n;exact absurd n (L8 _)⟩}
    . refine⟨h3.inf' kb (λf=>(1-f z)/(H9 f*(‖w‖+1))),?_,λf n=>
       X8 _ n⟩
      rw[S0];exact k7
   refine⟨o,h9,(A0 l _).mpr ?_,(A0 l _).mpr ?_⟩
   . intro f n;have h7:f z≤1:=(A0 l z).mp k2 f n;rcases S1 h7 with hu|h8
     . have hc:f∈h3:=B.mpr ⟨n,hu⟩;have hd:=hh f hc;have he:0< H9 f*(‖w‖+1):=I3 (H5 f) (by linarith[B8 w]);have k5:o*(H9 f*(‖w‖+1))≤1-f z:=(P2 he).mp hd;have hf:=M9 f w
       have hv:f w≤ H9 f*(‖w‖+1):=
        (f7 _).trans (hf.trans (by nlinarith[H5 f]))
       rw[B4,X,P];nlinarith
     {have hb:f∈N d z:=Q.mpr ⟨n,h8⟩;rw[B4,X,P,h8,hw f hb,L7,I4]}
   . intro f n;have h7:f z≤1:=(A0 l z).mp k2 f n;rcases S1 h7 with hu|h8
     . have hc:f∈h3:=B.mpr ⟨n,hu⟩;have hd:=hh f hc;have he:0< H9 f*(‖w‖+1):=I3 (H5 f) (by linarith[B8 w]);have k5:o*(H9 f*(‖w‖+1))≤1-f z:=(P2 he).mp hd;have hf:=M9 f w
       have hv : -f w≤ H9 f*(‖w‖+1):=
        (neg_le_abs _).trans (hf.trans (by nlinarith[H5 f]))
       rw[E7,X,P];nlinarith
     {have hb:f∈N d z:=Q.mpr ⟨n,h8⟩;rw[E7,X,P,h8,hw f hb,L7,N0]}
  obtain⟨o,h9,kc,kd⟩:=ho;have k0 : η (z+o•w)=1:=by rw[B4,X,P,hp,hw η hl,L7,I4]
  have k1 : η (z-o•w)=1:=(by rw[E7,X,P,hp,hw η hl,L7,N0]);have k9:=(K0 l g j hq kc k0).1;have ka:=(K0 l g j hq kd k1).1;have h1:h5 ((z+o•w)-P8 l g j η)≤1:=(A0 l _).mp k9 h5 hk;have h2:h5 ((z-o•w)-P8 l g j η)≤1:=(A0 l _).mp ka h5 hk;have k8:(z+o•w)-P8 l g j η = (z-P8 l g j η)+o•w:=(by abel);have k6:(z-o•w)-P8 l g j η = (z-P8 l g j η)-o•w:=(by abel);rw[k8,B4,X,P,hi]at h1;rw[k6,E7,X,P,hi]at h2;nlinarith
 classical
 have h6:h4∈J d:=(Q.mp hg).1;have hx:h4 x=1:=(Q.mp hg).2;have hy:=K0 l g j h6 k4 hx
 have hr : -h4∈N d (x-P8 l g j h4):=
  Q.mpr ⟨F9 hj h6,hy.2⟩
 have hz:(x-P8 l g j h4)-P8 l g j (-h4)=x:=(by rw[zd l g hj j h6];abel);apply M1;{have:=k3 hy.1 hr;rwa[hz]at this};{exact k3 k4 hg}
private lemma vq {m:D5}{d:A6 (G (m+2))}{e:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(n:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(k7:∀v∈d,-v∈d)(h2:I7 (H C (d:A5 (G (m+2)))) e){x z:G (m+2)}(kn:x∈H C (d:A5 (G (m+2)))){g:E5 (m+2)}(k4:g∈N d x)(hl:g z=0)(k0:∀j∈N d x,j≠g->j z<0):∀j∈N d (x-P8 h0 n h2 g),j≠-g->j z<0:=by
 classical
 have h8:g∈J d:=(Q.mp k4).1;have he:g x=1:=(Q.mp k4).2;let hk:=(J d).filter (λf=>f x<1)
 obtain⟨δ,kj,k5⟩:∃δ : C,0< δ/\∀f∈hk,δ≤(1-f x)/(2*H9 f*(‖z‖+1)):=by
  rcases hk.eq_empty_or_nonempty with hE|k1;{exact⟨1,U2,λf l=>by rw[hE]at l;exact absurd l (L8 _)⟩}
  . refine⟨hk.inf' k1 (λf=>(1-f x)/(2*H9 f*(‖z‖+1))),?_,λf l=>
     X8 _ l⟩
    rw[S0];intro f l
    exact M3 (sub_pos.mpr (B.mp l).2)
     (I3 (I3 S7 (H5 f)) (by linarith[B8 z]))
 have hv:∀f∈J d,f≠g->f (x + δ•z)<1:=by
  intro f l kl;have km:=(A0 h0 x).mp kn f l;rcases S1 km with k3|hc
  . have hd:=k5 f (B.mpr ⟨l,k3⟩)
    have kd:0<2*H9 f*(‖z‖+1):=
     I3 (I3 S7 (H5 f)) (by linarith[B8 z])
    have kc : δ * (2*H9 f*(‖z‖+1))≤1-f x:=(P2 kd).mp hd
    have ko:f z≤ H9 f*(‖z‖+1):=
     (f7 _).trans ((M9 f z).trans (by nlinarith[H5 f]))
    rw[B4,X,P];nlinarith
  {rw[B4,X,P,hc];have kp:=k0 f (Q.mpr ⟨l,hc⟩) kl;nlinarith}
 let hj:=(J d).erase g
 obtain⟨ε,hb,k8⟩:∃ε : C,0< ε/\∀f∈hj,ε≤(1-f (x + δ•z))/(H9 f):=by
  rcases hj.eq_empty_or_nonempty with hE|k1;{exact⟨1,U2,λf l=>by rw[hE]at l;exact absurd l (L8 _)⟩}
  . refine⟨hj.inf' k1 (λf=>(1-f (x + δ•z))/(H9 f)),?_,λf l=>
     X8 _ l⟩
    rw[S0];intro f l
    exact M3 (sub_pos.mpr (hv f (V1 l) (Z5 l)))
     (H5 f)
 have h9:∀w:G (m+2),g w=0->‖w‖≤ ε->(x-P8 h0 n h2 g) + δ•z+w∈H C (d:A5 (G (m+2))):=by
  intro w ho hh
  have k6:x + δ•z+w∈H C (d:A5 (G (m+2))):=by
   rw[A0 h0];intro f l;by_cases hg:f=g;{subst hg;rw[B4,B4,X,P,he,hl,ho];ring_nf;rfl}
   . have hd:=k8 f (J5.mpr ⟨hg,l⟩);have kc : ε * H9 f≤1-f (x + δ•z):=(P2 (H5 f)).mp hd
     have kq:f w≤ H9 f * ε:=
      (f7 _).trans ((M9 f w).trans (E4 hh (H5 f).le))
     rw[B4];linarith
  have hq:g (x + δ•z+w)=1:=(by rw[B4,B4,X,P,he,hl,ho];ring);have h1:=(K0 h0 n h2 h8 k6 hq).1;have hc:(x + δ•z+w)-P8 h0 n h2 g=(x-P8 h0 n h2 g) + δ•z+w:=(by abel);rwa[hc]at h1
 intro j hn hr;have h6:j∈J d:=(Q.mp hn).1;have h5:j (x-P8 h0 n h2 g)=1:=(Q.mp hn).2;have kh:(x-P8 h0 n h2 g) + δ•z∈H C (d:A5 (G (m+2))):=(by simpa using h9 0 (y5 g) (by rw[x3];exact hb.le));have kf:j z≤0:=(by have h1:=(A0 h0 _).mp kh j h6;rw[B4,X,P,h5]at h1;nlinarith);rcases S1 kf with k3|hx;{exact k3}
 . exfalso
   have hu:U g≤ U j:=by
    intro w hw;rw[O2]at hw ⊢;by_cases kb:w=0;{rw[kb,y5]}
    . have hh:0<‖w‖:=norm_pos_iff.mpr kb;let h4:G (m+2):=(ε / ‖w‖)•w;have h7:g h4=0:=by rw[X,hw,Z2]
      have hf:‖h4‖≤ ε:=(by dsimp only[h4];rw[C5,W (O0 hb.le hh.le),N2 _ hh.ne']);have ka:=h9 h4 h7 hf;have k9:=h9 (-h4) (by rw[G4,h7,neg_zero]) (by rwa[i3]);have ki:=(A0 h0 _).mp ka j h6;have kk:=(A0 h0 _).mp k9 j h6;rw[B4,B4,X,P,h5,hx,L7,I4]at ki;rw[B4,B4,X,P,G4,h5,hx,L7,I4]at kk;have h3:j h4=0:=(by linarith);dsimp only[h4]at h3;rw[X,P]at h3;exact(mul_eq_zero.mp h3).resolve_left (M3 hb hh).ne'
   have hp:j≠g:=(by intro hc;rw[hc]at h5;have:g (x-P8 h0 n h2 g) = -1:=(by rw[E7,he,vu h0 n h2 h8];ring);linarith);have ke:=K9 (by omega) h0 k7 h6 h8 hp hr
   obtain⟨o,hi⟩:∃o:G (m+2),g o≠0:=by
    by_contra hz;push Not at hz;exact F2 (by omega) (F3.mp h8) (R6 hz)
   let c:C:=j o/g o;have kg:(1:C)•j+(-c)•g=0:=(by ext v;have k2:v-(g v/g o)•o∈U g:=(by rw[O2,E7,X,P,N2 _ hi,T4]);have h0':j (v-(g v/g o)•o)=0:=hu k2;rw[E7,X,P]at h0';simp only[G9,C8,P,x5,M5];dsimp only[c];field_simp[hi]at h0' ⊢;linarith);exact a4 (ke 1 (-c) kg).1
open Classical in
private lemma b6 {m:D5}{d:A6 (G (m+2))}{g:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(kc:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(p7:∀v∈d,-v∈d)(kz:I7 (H C (d:A5 (G (m+2)))) g){q:G (m+2)}{f e:A6 (G (m+2))}(hC:J9 h0 kc kz q f)(pm:e⊆f)(rb:(0:G (m+2))∈e)(q9:∀μ∈e,∀j∈N d (q - μ),μ + P8 h0 kc kz j∈e):e=f:=by
 obtain⟨rp,_,ra,pt,ks,rf⟩:=hC;apply Finset.Subset.antisymm pm;intro kd p9;by_contra qi
 have pp:∀(a b:G (m+2)) (lm lh:G (m+2)),lm∈e->lh∈f->a∈F4 (N d (q-lm))->b∈F4 (N d (q-lh))->(∀j∈J d,j a≠0/\j b≠0)->
  (∀t∈D8 (0:C) 1,∀μ∈f,∀h6∈N d (q - μ),∀h7∈N d (q - μ),h6≠h7->¬(h6 ((1-t)•a+t•b)=0/\h7 ((1-t)•a+t•b)=0))->
  lh∈e:=by
  intro a b lm lh qo qp q8 ql kv q0;let γ : C->G (m+2):=λt=>(1-t)•a+t•b
  let l0:(E5 (m+2))->C:=(λj=>j a/(j a-j b))
  let h4:A6 C:=
   ((J d).image l0).filter (λt=>0< t/\t<1)
  have hk:∀j∈J d,∀t∈D8 (0:C) 1,j (γ t)=0->t∈h4:=by
   intro j w t ht r9;have q7:=(kv j w).1;have p1:=(kv j w).2;have h5:(1-t)*j a+t*j b=0:=by simpa[γ,B4,X,P]using r9
   have py:j a-j b≠0:=by
    intro hx;have:j a=j b:=sub_eq_zero.mp hx;rw[this]at h5;have:j b=0:=by linarith
    exact p1 this
   have qa:t=l0 j:=(by dsimp only[l0];field_simp[py];linarith);have p0:0< t:=G1 ht.1 λh=>by subst h;simp[q7]at h5
   have r6:t<1:=G1 ht.2 λh=>by subst h;simp[p1]at h5
   exact B.mpr ⟨B0.mpr ⟨j,w,qa.symm⟩,p0,r6⟩
  have l6:∀t∈D8 (0:C) 1,t∉h4->∃! μ,μ∈f/\γ t∈F4 (N d (q - μ)):=by
   intro t ht qr;obtain⟨μ,hh,pj⟩:=pt (γ t)
   have ka : γ t∈F4 (N d (q - μ)):=by
    intro j w;have ri:=pj j w;refine G1 ri λhx=>qr (hk j (Q.mp w).1 t ht hx)
   refine⟨μ,⟨hh,ka⟩,λrc ⟨qh,pn⟩=>?_⟩;by_contra hg;exact D7.mp (ks rc qh μ hh hg) pn ka
  have qd:∀n:D5,∀t∈D8 (0:C) 1,t∉h4->(h4.filter (λs=>s< t)).card=n->∀μ∈f,γ t∈F4 (N d (q - μ))->μ∈e:=by
   intro n
   induction n using xs with
   | _ n ih=>
    intro t ht qr hcard μ hh ka;by_cases pv:(h4.filter (λs=>s< t)).Nonempty
    .
     let l:C:=(h4.filter (λs=>s< t)).max' pv;have hl:l∈h4.filter (λs=>s< t):=Ks _ pv;have lj:l∈h4:=(B.mp hl).1;have hq:l< t:=(B.mp hl).2;have hu:0< l/\l<1:=(B.mp lj).2;let hv:=h4.filter (λs=>s< l);have lp:∃o:C,0≤ o/\o< l/\∀s∈h4,¬(o≤ s/\s< l):=(by rcases hv.eq_empty_or_nonempty with hE|qs;{refine⟨0,a5 0,hu.1,λs hs ⟨_,ko⟩=>?_⟩;have:s∈hv:=B.mpr ⟨hs,ko⟩;rw[hE]at this;exact L8 _ this};{let m0:=hv.max' qs;have l5:=Ks hv qs;have r8:m0< l:=(B.mp l5).2;have r2:0< m0:=(B.mp (B.mp l5).1).2.1;refine⟨(m0+l)/2,by linarith,by linarith,λs hs ⟨ro,ko⟩=>?_⟩;have kr:s≤ m0:=Kw hv s (B.mpr ⟨hs,ko⟩);linarith});obtain⟨o,km,hf,k4⟩:=lp;have k3:o∈D8 (0:C) 1:=⟨km,by linarith⟩;have hz:o∉h4:=λh=>k4 o h ⟨a5 _,hf⟩
     have l9:h4.filter (λs=>s< o) ⊂ h4.filter (λs=>s< t):=(by rw[Finset.ssubset_iff_subset_ne];refine⟨λs hs=>B.mpr ⟨(B.mp hs).1,lt_trans (B.mp hs).2 (lt_trans hf hq)⟩,λhx=>?_⟩;have:l∈h4.filter (λs=>s< o):=hx▸hl;linarith[(B.mp this).2]);have ly:(h4.filter (λs=>s< o)).card< n:=(by rw[<-hcard];exact Finset.card_lt_card l9);obtain⟨hd,⟨kg,ki⟩,_⟩:=l6 o k3 hz
     have pu:hd∈e:=
      ih _ ly o k3 hz rfl hd kg ki
     have lr:∀s∈Set.Ico o l,γ s∈F4 (N d (q-hd)):=(by intro s hs j w;have he:j (γ o)<0:=ki j w;by_contra h9;push Not at h9;have h5:∀u:C,j (γ u)=j a+u*(j b-j a):=(λu=>by dsimp only[γ];rw[B4,X,X,P,P];ring);have r0:j b-j a≠0:=(by intro qt;rw[h5 o,qt,L7,I4]at he;rw[h5 s,qt,L7,I4]at h9;linarith);let r:C:=-j a/(j b-j a);have hb:0< j b-j a:=(by rw[h5 o]at he;rw[h5 s]at h9;have rh:0< s-o:=(by rcases S1 hs.1 with h1|rfl;{linarith};{linarith});nlinarith);have lb:o≤ r:=(by rw[h5 o]at he;dsimp only[r];rw[P2 hb];linarith);have kq:r≤ s:=(by rw[h5 s]at h9;dsimp only[r];rw[div_le_iff₀ hb];linarith);have ke:j (γ r)=0:=(by rw[h5 r];dsimp only[r];field_simp[hb.ne'];ring);have ld:r∈D8 (0:C) 1:=⟨f9 km lb,by linarith[hs.2]⟩;exact k4 r (hk j (Q.mp w).1 r ld ke) ⟨lb,M6 kq hs.2⟩)
     have kn:∀s∈xv l t,γ s∈F4 (N d (q - μ)):=by
      intro s hs j w;have kf:j (γ t)<0:=ka j w;by_contra h9;push Not at h9;have h5:∀u:C,j (γ u)=j a+u*(j b-j a):=(λu=>by dsimp only[γ];rw[B4,X,X,P,P];ring);have rh:0< t-s:=(by rcases S1 hs.2 with h1|rfl;{linarith};{linarith});have rj:j b-j a<0:=(by rw[h5 t]at kf;rw[h5 s]at h9;nlinarith);let r:C:=j a/(j a-j b);have hb:0< j a-j b:=(by linarith);have lb:s≤ r:=(by rw[h5 s]at h9;dsimp only[r];rw[P2 hb];linarith);have kq:r≤ t:=(by rw[h5 t]at kf;dsimp only[r];rw[div_le_iff₀ hb];linarith);have ke:j (γ r)=0:=(by rw[h5 r];dsimp only[r];field_simp[hb.ne'];ring);have ld:r∈D8 (0:C) 1:=⟨by linarith[hs.1],f9 kq ht.2⟩;have pf:r< t:=G1 kq λh=>by subst h;linarith
      have qy:r∈h4.filter (λu=>u< t):=
       B.mpr ⟨hk j (Q.mp w).1 r ld ke,pf⟩
      have qc:r≤ l:=Kw _ r qy;linarith[hs.1]
     have kb : γ l∈S9 (N d (q-hd)):=by
      intro j w
      have qj:L2 (λu:C=>j (γ u)):=
       (Y j).comp
        (((continuous_const.sub D3).smul A9).add (continuous_id.smul A9))
      have h1:∀n:D5,j (γ (l-(l-o)/((n:C)+2)))≤0:=λk=>by
       have lx:l-(l-o)/((k:C)+2)∈Set.Ico o l:=by
        have rm:(2:C)≤(k:C)+2:=by linarith[L0 (α:=C) k]
        have qv:0<(l-o)/((k:C)+2):=
         M3 (sub_pos.mpr hf) (by linarith)
        have r4:(l-o)/((k:C)+2)≤ l-o:=
         div_le_self (sub_pos.mpr hf).le (by linarith)
        exact⟨by linarith,by linarith⟩
       exact(lr _ lx j w).le
      have q6:J3 (λk:D5=>l-(l-o)/((k:C)+2))
       M8 (𝓝 l):=by
       have h0':J3 (λk:D5=>(l-o)/((k:C)+2)) M8 (𝓝 0):=
        tendsto_const_nhds.div_atTop
         (T6 M8 2 U7)
       simpa using tendsto_const_nhds.sub h0'
      exact le_of_tendsto (qj.continuousAt.tendsto.comp q6) (M4 h1)
     by_cases k6:∃j∈N d (q-hd),j (γ l)=0
     . obtain⟨j,w,lf⟩:=k6
       have li:∀h8∈N d (q-hd),h8≠j->h8 (γ l)<0:=by
        intro h8 ho hg
        refine G1 (kb h8 ho) λhx=>
         q0 l ⟨hu.1.le,hu.2.le⟩ hd kg j w h8 ho hg.symm ⟨lf,hx⟩
       let ν:=hd+P8 h0 kc kz j;have qz : ν∈e:=q9 hd pu j w;have qw : ν∈f:=pm qz;have lk:∀h8∈N d (q - ν),h8≠-j->h8 (γ l)<0:=(by have pc:q - ν = (q-hd)-P8 h0 kc kz j:=(by dsimp only[ν];abel);rw[pc];exact vq h0 kc p7 kz (ra hd kg) w lf li)
       have kk:∀s:C,l< s->0< j (γ s):=by
        intro s hs;have he:j (γ o)<0:=ki j w;have h5:∀u:C,j (γ u)=j a+u*(j b-j a):=(λu=>by dsimp only[γ];rw[B4,X,X,P,P];ring);rw[h5 o]at he;rw[h5 l]at lf;rw[h5 s];have r5:0< j b-j a:=by nlinarith
        nlinarith
       have k8:L2 γ:=
        ((continuous_const.sub D3).smul A9).add
         (continuous_id.smul A9)
       have qb:∃s∈xv l t,γ s∈F4 (N d (q - ν)):=by
        have l8:T1 {u:C|∀h8∈(N d (q - ν)).erase (-j),h8 (γ u)<0}:=by
         have hx:{u:C|∀h8∈(N d (q - ν)).erase (-j),h8 (γ u)<0}=⋂h8∈((N d (q - ν)).erase (-j):A5 (E5 (m+2))),{u:C|h8 (γ u)<0}:=(by ext u;simp only[Zi,Set.mem_iInter,T9]);rw[hx]
         exact P7 λh8 _=>
          d6 ((Y h8).comp k8) A9
        have qq:l∈{u:C|∀h8∈(N d (q - ν)).erase (-j),h8 (γ u)<0}:=
         λh8 ho=>lk h8 (V1 ho) (Z5 ho)
        obtain⟨δ,kw,kh⟩:=H2.mp l8 l qq;let s:=l+min (δ / 2) ((t-l)/2);have k0:l< s:=(by dsimp only[s];linarith[O9 (Q1 kw) (Q1 (sub_pos.mpr hq))]);have kr:s≤ t:=(by dsimp only[s];linarith[D6 (δ / 2) ((t-l)/2)]);have kj:s∈A7 l δ:=(by rw[A4,b2,Q0 (sub_pos.mpr k0)];dsimp only[s];linarith[E2 (δ / 2) ((t-l)/2)]);refine⟨s,⟨k0,kr⟩,λh8 ho=>?_⟩;by_cases q1:h8 = -j;{subst q1;rw[B3];linarith[kk s k0]};{exact kh kj h8 (J5.mpr ⟨q1,ho⟩)}
       obtain⟨s,hs,q2⟩:=qb;have pl : γ s∈F4 (N d (q - μ)):=kn s hs;have hw : μ = ν:=(by by_contra hg;exact D7.mp (ks μ hh ν qw hg) pl q2);rwa[hw]
     .
      push Not at k6
      have lu : γ l∈F4 (N d (q-hd)):=
       λj w=>G1 (kb j w) (k6 j w)
      have k8:L2 γ:=
       ((continuous_const.sub D3).smul A9).add
        (continuous_id.smul A9)
      have l8:T1 (γ ⁻¹' F4 (N d (q-hd))):=
       (Y0 _).preimage k8
      obtain⟨δ,kw,kh⟩:=H2.mp l8 l lu;let s:=l+min (δ / 2) ((t-l)/2);have k0:l< s:=(by dsimp only[s];linarith[O9 (Q1 kw) (Q1 (sub_pos.mpr hq))]);have kr:s≤ t:=(by dsimp only[s];linarith[D6 (δ / 2) ((t-l)/2)]);have kj:s∈A7 l δ:=(by rw[A4,b2,Q0 (sub_pos.mpr k0)];dsimp only[s];linarith[E2 (δ / 2) ((t-l)/2)]);have lg : γ s∈F4 (N d (q-hd)):=kh kj;have lo : γ s∈F4 (N d (q - μ)):=kn s ⟨k0,kr⟩;have hw : μ = hd:=(by by_contra hg;exact D7.mp (ks μ hh hd kg hg) lo lg);rwa[hw]
    .
     have pw:∀s∈h4,¬(s< t):=λs hs ko=>
      pv ⟨s,B.mpr ⟨hs,ko⟩⟩
     have p3 : γ 0∈F4 (N d (q - μ)):=by
      intro j w;have kf:j (γ t)<0:=ka j w;by_contra h9;push Not at h9;have h5:∀u:C,j (γ u)=j a+u*(j b-j a):=(λu=>by dsimp only[γ];rw[B4,X,X,P,P];ring);have qg : γ 0=a:=(by simp[γ]);rw[qg]at h9;have px:0< j a:=G1 h9 (kv j (Q.mp w).1).1.symm;rw[h5 t]at kf;have rd:0< t:=G1 ht.1 λh=>by subst h;linarith
      have rl:j b-j a<0:=(by nlinarith);let r:C:=j a/(j a-j b);have hb:0< j a-j b:=(by linarith);have pq:0< r:=M3 px hb;have p6:r< t:=(by dsimp only[r];rw[J2 hb];nlinarith);have ke:j (γ r)=0:=(by rw[h5 r];dsimp only[r];field_simp[hb.ne'];ring);exact pw r (hk j (Q.mp w).1 r ⟨pq.le,f9 p6.le ht.2⟩ ke) p6
     have r1 : γ 0=a:=(by simp[γ]);rw[r1]at p3;have hw : μ = lm:=(by by_contra hg;exact D7.mp (ks μ hh lm (pm qo) hg) p3 q8);rwa[hw]
  have pb:(1:C)∉h4:=(λh=>xc (1:C) (B.mp h).2.2);have qu : γ 1=b:=(by simp[γ]);exact qd _ 1 ⟨K2,a5 1⟩ pb rfl lh qp (qu▸ql)
 have hn:∀j∈J d,U j≠⊤:=λj w lz=>
  F2 (by omega) (F3.mp w) (R6 λx=>by
   have:x∈U j:=(by rw[lz];trivial);exact this)
 obtain⟨ky,ln,kx⟩:=N4 (Y0 _)
  ⟨-(q-0),U3 (q-0)⟩ (J d) U hn
 obtain⟨hr,ls,l2⟩:=N4 (Y0 _)
  ⟨-(q-kd),U3 (q-kd)⟩ (J d) U hn
 let hj:=(f.biUnion λμ=>(N d (q - μ)).product (N d (q - μ))).filter
  (λp=>p.1≠p.2)
 have p8:∀p∈hj,F0 C ↥(U p.1⊓U p.2)+2=m+2:=by
  intro p hp;have lx:=y4.mp (B.mp hp).1;obtain⟨μ,hh,p2⟩:=lx;have h1:=(Y5.mp p2).1;have h2:=(Y5.mp p2).2;have hg:p.1≠p.2:=(B.mp hp).2;have pk:p.1≠-p.2:=(λhx=>by have rk:=(Q.mp h1).2;have rn:=(Q.mp h2).2;rw[hx,B3]at rk;linarith)
  have qx:=K9 (by omega) h0 p7
   (Q.mp h1).1 (Q.mp h2).1 hg pk
  let φ : G (m+2) →ₗ[C] C × C:=p.1.prod p.2;have pe:U φ = U p.1⊓U p.2:=by ext x;simp[φ,O2]
  have q3:X5 φ = ⊤:=by
   by_contra pd;have r3:F0 C (X5 φ)<2:=by have ko:=w9 (lt_top_iff_ne_top.mpr pd);rw[f0,Qh,w5]at ko;exact ko
   obtain⟨r,qn,ph⟩:∃r:C × C,r≠0/\∀x:G (m+2),r.1*p.1 x+r.2*p.2 x=0:=by
    by_cases lq:∀x:G (m+2),φ x=0;{refine⟨(1,0),by simp,λx=>?_⟩;have:p.1 x=0:=C3 Qg (lq x);simp[this]}
    . push Not at lq;obtain⟨x0,rg⟩:=lq;let y1:=p.1 x0;let y2:=p.2 x0;have l1:(y1,y2)∈X5 φ:=⟨x0,rfl⟩;have la:(y1,y2)≠(0:C × C):=rg;refine⟨(-y2,y1),λh=>la (E0 (by simpa using C3 Zx h) (by have h1 : -y2=0:=(by simpa using C3 Qg h);exact neg_eq_zero.mp h1)),λx=>?_⟩;have ps:F0 C (X5 φ)=1:=(by have h1:1≤ F0 C (X5 φ):=(by rw[Nat.one_le_iff_ne_zero];intro h0';have hbot':X5 φ = ⊥:=Submodule.finrank_eq_zero.mp h0';rw[hbot',Submodule.mem_bot]at l1;exact la l1);omega)
      have lv:B6 C {(y1,y2)}=X5 φ:=
       Submodule.eq_of_le_of_finrank_eq (b1.mpr (Set.singleton_subset_iff.mpr l1))
        (by rw[ps,finrank_span_singleton la])
      have pz : φ x∈B6 C {(y1,y2)}:=lv.symm▸Zm φ x;obtain⟨c,hc⟩:=vg.mp pz;have h1:c*y1=p.1 x:=C3 Qg hc;have h2:c*y2=p.2 x:=C3 Zx hc;show (-y2)*p.1 x+y1*p.2 x=0;rw[<-h1,<-h2];ring
   have h5:r.1•p.1+r.2•p.2=0:=R6 λx=>by
    simpa[G9,C8,P]using ph x
   have ⟨h1,h2⟩:=qx r.1 r.2 h5;exact qn (E0 h1 h2)
  have r7:=m8 φ;rw[q3,pe,f0,Qh,w5,C9]at r7;omega
 have k2:∀(a:G (m+2)),∀p∈hj,(U p.1⊓U p.2)⊔B6 C {a}≠⊤:=by
  intro a p hp lz
  have h1:=P9
   (U p.1⊓U p.2) (B6 C {a})
  rw[lz,f0,C9]at h1;have h2:F0 C (B6 C {a})≤1:=g8 ({a}:A5 _) |>.trans (by simp);have h3:=p8 p hp;omega
 let kt:=Sum (E5 (m+2)) (Sum ((E5 (m+2)) × (E5 (m+2))) ((E5 (m+2)) × (E5 (m+2))))
 let k5:A6 kt:=
  (J d).image Sum.inl∪(hj.image (λp=>Sum.inr (Sum.inl p))∪hj.image (λp=>Sum.inr (Sum.inr p)))
 let ku:kt->a3 C (G (m+2)):=λi=>
  match i with
  | Sum.inl j=>U j
  | Sum.inr (Sum.inl p)=>(U p.1⊓U p.2)⊔B6 C {ky}
  | Sum.inr (Sum.inr p)=>(U p.1⊓U p.2)⊔B6 C {hr}
 have kp:∀i∈k5,ku i≠⊤:=by intro i hi;simp only[k5,i5,B0]at hi;rcases hi with⟨j,w,rfl⟩|⟨p,hp,rfl⟩|⟨p,hp,rfl⟩;{exact hn j w};{exact k2 ky p hp};{exact k2 hr p hp}
 obtain⟨v,_,k7⟩:=N4 isOpen_univ ⟨0,trivial⟩
  k5 ku kp
 have lc:∀j∈J d,j v≠0:=λj w=>
  k7 (Sum.inl j) (O6 _ (B0.mpr ⟨j,w,rfl⟩))
 obtain⟨p4,q4,ll⟩:=pt v
 have l3:v∈F4 (N d (q-p4)):=λj w=>
  G1 (ll j w) (lc j (Q.mp w).1)
 have k9:∀(a:G (m+2)),(∀j∈J d,j a≠0)->(∀p∈hj,v∉(U p.1⊓U p.2)⊔B6 C {a})->∀t∈D8 (0:C) 1,∀μ∈f,∀h6∈N d (q - μ),∀h7∈N d (q - μ),h6≠h7->¬(h6 ((1-t)•a+t•v)=0/\h7 ((1-t)•a+t•v)=0):=by
  intro a q5 po t _ μ hh h6 k1 h7 kl hg ⟨l4,p5⟩;by_cases p0:t=0;{subst p0;simp at l4;exact q5 h6 (Q.mp k1).1 l4}
  . have pr:(h6,h7)∈hj:=
     B.mpr ⟨y4.mpr ⟨μ,hh,Y5.mpr ⟨k1,kl⟩⟩,hg⟩
    apply po (h6,h7) pr;have qe:((1-t)•a+t•v)∈U h6⊓U h7:=⟨l4,p5⟩
    have h1:t⁻¹•((1-t)•a+t•v)∈U h6⊓U h7:=
     I6 _ t⁻¹ qe
    have h2:(-((1-t)*t⁻¹))•a∈B6 C {a}:=
     I6 _ _ (I9 rfl)
    have qm:v=t⁻¹•((1-t)•a+t•v)+(-((1-t)*t⁻¹))•a:=by
     rw[d4,F8,F8,E8 p0,H4];have:(t⁻¹ * (1-t))•a+(-((1-t)*t⁻¹))•a=0:=by rw[<-o5];convert xb C a;ring
     calc v=0+v:=(U8 v).symm
      _=((t⁻¹ * (1-t))•a+(-((1-t)*t⁻¹))•a)+v:=by rw[this]
      _=(t⁻¹ * (1-t))•a+v + (-((1-t)*t⁻¹))•a:=by abel
    rw[qm];exact Submodule.add_mem_sup h1 h2
 have pa:∀p∈hj,v∉(U p.1⊓U p.2)⊔B6 C {ky}:=
  λp hp=>k7 (Sum.inr (Sum.inl p))
   (V8 _ (O6 _ (B0.mpr ⟨p,hp,rfl⟩)))
 have pg:∀p∈hj,v∉(U p.1⊓U p.2)⊔B6 C {hr}:=
  λp hp=>k7 (Sum.inr (Sum.inr p))
   (V8 _ (V8 _ (B0.mpr ⟨p,hp,rfl⟩)))
 have qk:p4∈e:=pp ky v 0 p4 rb q4 ln l3
  (λj w=>⟨kx j w,lc j w⟩) (k9 ky kx pa)
 have l7:∀t∈D8 (0:C) 1,∀μ∈f,∀h6∈N d (q - μ),∀h7∈N d (q - μ),h6≠h7->¬(h6 ((1-t)•v+t•hr)=0/\h7 ((1-t)•v+t•hr)=0):=by
  intro t ht μ hh h6 k1 h7 kl hg ⟨l4,p5⟩;have qf:(1-t)•v+t•hr=(1-(1-t))•hr+(1-t)•v:=(by rw[sub_sub_cancel];exact jz _ _);rw[qf]at l4 p5
  exact k9 hr l2 pg (1-t) ⟨by linarith[ht.2],by linarith[ht.1]⟩
   μ hh h6 k1 h7 kl hg ⟨l4,p5⟩
 have lw:kd∈e:=pp v hr p4 kd qk p9 l3 ls
  (λj w=>⟨lc j w,l2 j w⟩) l7
 exact qi lw
private lemma b0 {m:D5}{d:A6 (G (m+2))}{e:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(j:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(w:∀v∈d,-v∈d)(l:I7 (H C (d:A5 (G (m+2)))) e){q:G (m+2)}{f g:A6 (G (m+2))}(h1:J9 h0 j l q f)(h2:J9 h0 j l q g):f=g:=by
 classical
 have n:∀μ∈f∩g,∀o∈N d (q - μ),μ + P8 h0 j l o∈f∩g:=by intro μ h4 o h3;exact zy.mpr ⟨h1.2.2.2.2.2 μ (zy.mp h4).1 o h3,h2.2.2.2.2.2 μ (zy.mp h4).2 o h3⟩
 have h5:f∩g=f:=b6 h0 j w l h1
  Finset.inter_subset_left (zy.mpr ⟨h1.1,h2.1⟩) n
 have h6:f∩g=g:=b6 h0 j w l h2
  Finset.inter_subset_right (zy.mpr ⟨h1.1,h2.1⟩) n
 exact h5.symm.trans h6
private lemma j0 {m:D5}{d:A6 (G (m+2))}{g:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(j:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(n:∀v∈d,-v∈d)(l:I7 (H C (d:A5 (G (m+2)))) g){q:G (m+2)}{e:A6 (G (m+2))}(hC:J9 h0 j l q e){μ : G (m+2)}(h8 : μ∈e):D2 d (q - μ)=D2 d q:=by
 classical
 let f:=e.filter (λo=>D2 d (q-o)=D2 d q)
 have h7:f=e:=b6 h0 j n l hC (Y7 _ e)
  (B.mpr ⟨hC.1,by simp⟩) (λo h3 h1 h2=>by
   have w:=(B.mp h3).1;have h6:=(B.mp h3).2;refine B.mpr ⟨hC.2.2.2.2.2 o w h1 h2,?_⟩;have h5:q-(o+P8 h0 j l h1)=(q-o)-P8 h0 j l h1:=(by abel);rw[h5,P1 h0 j n l (hC.2.2.1 o w) h2,h6])
 have h4 : μ∈f:=h7.symm▸h8;exact(B.mp h4).2
open Classical in
private lemma V6 {m:D5}{d:A6 (G (m+2))}{f:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(n:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(h7:∀v∈d,-v∈d)(h3:I7 (H C (d:A5 (G (m+2)))) f){j u:G (m+2)}{ε : C}{e:A6 (G (m+2))}(hh:j∈H C (d:A5 (G (m+2))))(ho:0< ε)(hj:N d (j + ε•u)=(N d j).filter (λl=>l u=0))(hC:J9 h0 n h3 (j + ε•u) e):∀ν∈e,j - ν∈H C (d:A5 (G (m+2)))/\D2 d (j - ν)=D2 d j/\u∈S9 (N d (j - ν))/\N d (j + ε•u - ν)=(N d (j - ν)).filter (λl=>l u=0):=by
 classical
 have h9:u∈D2 d (j + ε•u):=by rw[I8,hj];intro l w;exact(B.mp w).2
 let g:=e.filter (λν=>
  j - ν∈H C (d:A5 (G (m+2)))/\D2 d (j - ν)=D2 d j)
 have hn:g=e:=b6 h0 n h7 h3 hC (Y7 _ e)
  (B.mpr ⟨hC.1,by simpa using hh,by simp⟩) (λν hi l w=>by
   have h6:=(B.mp hi).1;have hd:=(B.mp hi).2.1;have he:=(B.mp hi).2.2
   have h8:D2 d (j + ε•u - ν)=D2 d (j + ε•u):=
    j0 h0 n h7 h3 hC h6
   have h4:l u=0:=(I8.mp (h8▸h9)) l w
   classical
   have o:l∈J d:=(Q.mp w).1;have hb:l (j - ν)=1:=(by have h1:=(Q.mp w).2;have h2:j + ε•u - ν = (j - ν) + ε•u:=(by abel);rw[h2,B4,X,P,h4,L7,I4]at h1;exact h1);have hc:l∈N d (j - ν):=Q.mpr ⟨o,hb⟩;have hk:j-(ν + P8 h0 n h3 l)=(j - ν)-P8 h0 n h3 l:=(by abel);refine B.mpr ⟨hC.2.2.2.2.2 ν h6 l w,?_,?_⟩;{rw[hk];exact(K0 h0 n h3 o hd hb).1}
   . rw[hk,P1 h0 n h7 h3 hd hc,he])
 intro ν h6;have hg:=B.mp (hn▸h6);have hd:=hg.2.1;have he:=hg.2.2;have hl:(j - ν) + ε•u∈H C (d:A5 (G (m+2))):=(by have hf:(j - ν) + ε•u=j + ε•u - ν:=(by abel);rw[hf];exact hC.2.2.1 ν h6)
 have h8:D2 d (j + ε•u - ν)=D2 d (j + ε•u):=
  j0 h0 n h7 h3 hC h6
 refine⟨hd,he,?_,?_⟩;{intro l w;have h1:=(A0 h0 _).mp hl l (Q.mp w).1;rw[B4,X,P,(Q.mp w).2]at h1;nlinarith}
 . ext l;simp only[B,Q];have hf:j + ε•u - ν = (j - ν) + ε•u:=by abel
   constructor;{rintro⟨o,h5⟩;have hc:l∈N d (j + ε•u - ν):=Q.mpr ⟨o,h5⟩;have h4:l u=0:=(I8.mp (h8▸h9)) l hc;rw[hf,B4,X,P,h4,L7,I4]at h5;exact⟨⟨o,h5⟩,h4⟩};{rintro⟨⟨o,h5⟩,h4⟩;refine⟨o,?_⟩;rw[hf,B4,X,P,h5,h4,L7,I4]}
private lemma w7 {m:D5}{d:A6 (G (m+2))}{f:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(h7:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(ho:∀v∈d,-v∈d)(hd:I7 (H C (d:A5 (G (m+2)))) f){g u:G (m+2)}{l j:C}{e:A6 (G (m+2))}(hk:g∈H C (d:A5 (G (m+2))))(hc:0< l)(hj:l≤ j)(h8:N d (g+j•u)=(N d g).filter (λh1=>h1 u=0))(hC:J9 h0 h7 hd (g+j•u) e):J9 h0 h7 hd (g+l•u) e:=by
 have h3:0< j:=D9 hc hj;have hr:=V6 h0 h7 ho hd hk h3 h8 hC
 have o:∀n∈e,g+l•u-n∈H C (d:A5 (G (m+2)))/\N d (g+l•u-n)=N d (g+j•u-n):=by
  intro n h2;obtain⟨hi,_,_,he⟩:=hr n h2;have hn:g+j•u-n∈H C (d:A5 (G (m+2))):=hC.2.2.1 n h2;let t:C:=l/j;have hz:0< t:=M3 hc h3;have k5:t≤1:=(Y3 h3).mpr hj
  have hg:(1-t)•(g-n)+t•(g+j•u-n)=g+l•u-n:=by
   have hv:t*j=l:=N2 l h3.ne'
   calc (1-t)•(g-n)+t•(g+j•u-n)
         = (1-t)•(g-n)+t•((g-n)+j•u):=by congr 2;abel
    _=((1-t)+t)•(g-n)+(t*j)•u:=by rw[d4,<-g6,<-o5,F8]
    _=(g-n)+l•u:=by rw[jl,H4,hv]
    _=g+l•u-n:=by abel
  have hx:g+l•u-n∈H C (d:A5 (G (m+2))):=(by rw[<-hg];exact(Q7 C _) hi hn (by linarith) hz.le (by ring));refine⟨hx,?_⟩;rw[he];ext h1;simp only[B,Q];have k0:g+l•u-n=(g-n)+l•u:=(by abel);constructor;{rintro⟨h4,h5⟩;have k2:h1 (g-n)≤1:=(A0 h0 _).mp hi h1 h4;have k3:h1 (g+j•u-n)≤1:=(A0 h0 _).mp hn h1 h4;have k4:(1-t)*h1 (g-n)+t*h1 (g+j•u-n)=1:=(by rw[<-hg,B4,X,X,P,P]at h5;exact h5);have hq:h1 (g+j•u-n)=1:=(by nlinarith);have h6:h1∈N d (g+j•u-n):=Q.mpr ⟨h4,hq⟩;rw[he]at h6;exact⟨Q.mp (B.mp h6).1,(B.mp h6).2⟩};{rintro⟨⟨h4,h5⟩,hp⟩;refine⟨h4,?_⟩;rw[k0,B4,X,P,h5,hp,L7,I4]}
 refine⟨hC.1,hC.2.1,λn h2=>(o n h2).1,?_,?_,?_⟩;{intro w;obtain⟨n,h2,hw⟩:=hC.2.2.2.1 w;exact⟨n,h2,(o n h2).2.symm▸hw⟩};{intro hf hb hh h9 k1;rw[(o hf hb).2,(o hh h9).2];exact hC.2.2.2.2.1 hf hb hh h9 k1};{intro n hu h1 hl;rw[(o n hu).2]at hl;exact hC.2.2.2.2.2 n hu h1 hl}
private lemma Qq {d:D5}{e:A6 (G d)}(h0:(0:G d)∈M (H C (e:A5 (G d)))){x u:G d}(h6:x∈H C (e:A5 (G d)))(hu:u∈S9 (N e x)):∃l:C,0< l/\x+l•u∈H C (e:A5 (G d))/\N e (x+l•u)=(N e x).filter (λf=>f u=0):=by
 classical
 let n:=(J e).filter (λf=>f x<1)
 obtain⟨l,h1,h3⟩:∃l:C,0< l/\∀f∈n,l≤(1-f x)/(2*H9 f*(‖u‖+1)):=by
  rcases n.eq_empty_or_nonempty with hE|hb;{exact⟨1,U2,λf g=>by rw[hE]at g;exact absurd g (L8 _)⟩}
  . refine⟨n.inf' hb (λf=>(1-f x)/(2*H9 f*(‖u‖+1))),?_,λf g=>
     X8 _ g⟩
    rw[S0];intro f g
    exact M3 (sub_pos.mpr (B.mp g).2)
     (I3 (I3 S7 (H5 f)) (by linarith[B8 u]))
 have m:∀f∈J e,f x<1->f (x+l•u)<1:=by
  intro f g w;have hd:=h3 f (B.mpr ⟨g,w⟩)
  have h8:0<2*H9 f*(‖u‖+1):=
   I3 (I3 S7 (H5 f)) (by linarith[B8 u])
  have he:l*(2*H9 f*(‖u‖+1))≤1-f x:=(P2 h8).mp hd
  have hc:f u≤ H9 f*(‖u‖+1):=
   (f7 _).trans ((M9 f u).trans (by nlinarith[H5 f]))
  rw[B4,X,P];nlinarith
 refine⟨l,h1,(A0 h0 _).mpr ?_,?_⟩;{intro f g;rcases S1 ((A0 h0 x).mp h6 f g) with w|h5;{exact(m f g w).le};{rw[B4,X,P,h5];have h7:f u≤0:=hu f (Q.mpr ⟨g,h5⟩);nlinarith}}
 . ext f;simp only[B,Q];constructor
   . rintro⟨j,h4⟩;have h9:=(A0 h0 x).mp h6 f j
     have o:f x=1:=M1 h9 (by
      by_contra h2;push Not at h2;linarith[m f j h2])
     rw[B4,X,P,o]at h4;exact⟨⟨j,o⟩,by nlinarith⟩
   {rintro⟨⟨j,o⟩,h7⟩;exact⟨j,by rw[B4,X,P,o,h7,L7,I4]⟩}
open Classical in
private lemma x7 {m:D5}{d:A6 (G (m+2))}{g:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(h5:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(hc:I7 (H C (d:A5 (G (m+2)))) g){q:G (m+2)}{e:A6 (G (m+2))}(hC:J9 h0 h5 hc q e):∃r:C,0< r/\(∀y∈A7 q r,∀μ∈e,(y - μ∈H C (d:A5 (G (m+2)))↔y-q∈S9 (N d (q - μ)))/\(y - μ∈M (H C (d:A5 (G (m+2))))↔y-q∈F4 (N d (q - μ)))/\(∀l∈N d (y - μ),l∈N d (q - μ)))/\(∀y∈A7 q r,∃μ∈e,y - μ∈H C (d:A5 (G (m+2))))/\(∀y∈A7 q r,∀μ∈e,y - μ∈H C (d:A5 (G (m+2)))->J9 h0 h5 hc (y - μ) ((e.filter (λν=>y - ν∈H C (d:A5 (G (m+2))))).image (λν=>ν - μ))):=by
 let hu:=(e.product (J d)).filter (λp=>p.2 (q-p.1)<1)
 obtain⟨r,km,ky⟩:∃r:C,0< r/\∀p∈hu,r≤(1-p.2 (q-p.1))/(2*H9 p.2):=by
  rcases hu.eq_empty_or_nonempty with hE|kg;{exact⟨1,U2,λp hp=>by rw[hE]at hp;exact absurd hp (L8 _)⟩}
  . refine⟨hu.inf' kg (λp=>(1-p.2 (q-p.1))/(2*H9 p.2)),?_,λp hp=>
     X8 _ hp⟩
    rw[S0];intro p hp;exact M3 (sub_pos.mpr (B.mp hp).2) (I3 S7 (H5 p.2))
 have h8:∀y∈A7 q r,∀μ∈e,∀l∈J d,l (q - μ)<1->l (y - μ)<1:=by
  intro y hy μ h7 l n hi;have hd:=ky (μ,l) (B.mpr ⟨Y5.mpr ⟨h7,n⟩,hi⟩);have l1:r*(2*H9 l)≤1-l (q - μ):=(P2 (I3 S7 (H5 l))).mp hd;have li:‖y-q‖< r:=by simpa[A4,B9]using hy
  have o:y - μ = (q - μ)+(y-q):=(by abel);have kw:=M9 l (y-q);rw[o,B4];have h1:l (y-q)≤ H9 l*‖y-q‖:=(f7 _).trans kw;nlinarith[H5 l]
 have hf:∀y∈A7 q r,∀μ∈e,(y - μ∈H C (d:A5 (G (m+2)))↔y-q∈S9 (N d (q - μ)))/\(y - μ∈M (H C (d:A5 (G (m+2))))↔y-q∈F4 (N d (q - μ)))/\(∀l∈N d (y - μ),l∈N d (q - μ)):=by
  intro y hy μ h7;have o:y - μ = (q - μ)+(y-q):=by abel
  refine⟨?_,?_,?_⟩;{rw[A0 h0];constructor;{intro hP l n;have h1:=hP l (Q.mp n).1;rw[o,B4,(Q.mp n).2]at h1;linarith};{intro h9 l n;rcases S1 ((A0 h0 _).mp (hC.2.2.1 μ h7) l n) with hi|h1;{exact(h8 y hy μ h7 l n hi).le};{rw[o,B4,h1];linarith[h9 l (Q.mpr ⟨n,h1⟩)]}}};{rw[G3 (by omega) h0];constructor;{intro hP l n;have h1:=hP l (Q.mp n).1;rw[o,B4,(Q.mp n).2]at h1;linarith};{intro h9 l n;rcases S1 ((A0 h0 _).mp (hC.2.2.1 μ h7) l n) with hi|h1;{exact h8 y hy μ h7 l n hi};{rw[o,B4,h1];linarith[h9 l (Q.mpr ⟨n,h1⟩)]}}};{intro l n;have hr:=(Q.mp n).1;have lj:=(Q.mp n).2;refine Q.mpr ⟨hr,M1 ((A0 h0 _).mp (hC.2.2.1 μ h7) l hr) ?_⟩;by_contra ki;push Not at ki;linarith[h8 y hy μ h7 l hr ki]}
 refine⟨r,km,hf,λy hy=>?_,λy hy μ h7 l0=>?_⟩;{obtain⟨μ,h7,h9⟩:=hC.2.2.2.1 (y-q);exact⟨μ,h7,(hf y hy μ h7).1.mpr h9⟩}
 . let Cy:=e.filter (λν=>y - ν∈H C (d:A5 (G (m+2))));refine⟨B0.mpr ⟨μ,B.mpr ⟨h7,l0⟩,T4 μ⟩,?_,?_,?_,?_,?_⟩;{intro σ k0;obtain⟨ν,ho,rfl⟩:=B0.mp k0;exact m3 _ (hC.2.1 ν (B.mp ho).1) (hC.2.1 μ h7)}
   . intro σ k0;obtain⟨ν,ho,rfl⟩:=B0.mp k0;have o:y - μ - (ν - μ)=y - ν:=by abel
     rw[o];exact(B.mp ho).2
   .
    intro w;have hq:0< r-‖y-q‖:=sub_pos.mpr (by simpa[A4,B9]using hy);let h3:D5->C:=λk=>(r-‖y-q‖)/(2*(‖w‖+1)*((k:C)+1))
    have hz:∀k,0< h3 k:=λk=>
     M3 hq (I3 (I3 S7 (by linarith[B8 w])) (by linarith[L0 (α:=C) k]))
    have k8:∀k,y+h3 k•w∈A7 q r:=λk=>by
     rw[A4,B9];have o:y+h3 k•w-q=(y-q)+h3 k•w:=by abel
     rw[o]
     have l7:‖h3 k•w‖< r-‖y-q‖:=by
      rw[C5,W (hz k).le];dsimp only[h3];have lf:(1:C)≤(k:C)+1:=by linarith[L0 (α:=C) k]
      have k1:0<2*(‖w‖+1)*((k:C)+1):=
       I3 (I3 S7 (by linarith[B8 w])) (by linarith)
      rw[P3,J2 k1];have lk:‖w‖<2*(‖w‖+1)*((k:C)+1):=by nlinarith[B8 w,lf]
      nlinarith[hq]
     exact(T0 _ _).trans_lt (by linarith)
    have k4:∀k:D5,∃ν∈e,(y+h3 k•w) - ν∈H C (d:A5 (G (m+2))):=(λk=>by obtain⟨ν,he,h9⟩:=hC.2.2.2.1 ((y+h3 k•w)-q);exact⟨ν,he,(hf _ (k8 k) ν he).1.mpr h9⟩);choose f lb ku using k4;obtain⟨⟨ν,he⟩,kx⟩:=Finite.exists_infinite_fiber (λk:D5=>(⟨f k,lb k⟩:{ν // ν∈e}))
    have hh:{k:D5|f k = ν}.Infinite:=
     (Ki.mp kx).mono λk hk=>
      Zi.mpr (C3 Vj (Ka.mp hk))
    have k3:J3 h3 M8 (𝓝 0):=by
     dsimp only[h3]
     have h1:J3 (λk:D5=>(r-‖y-q‖)/(2*(‖w‖+1))/((k:C)+1)) M8 (𝓝 0):=
      tendsto_const_nhds.div_atTop
       (T6 M8 1 U7)
     simpa[div_div]using h1
    have kf:y - ν∈H C (d:A5 (G (m+2))):=by
     rw[A0 h0];intro l n;by_contra ks;push Not at ks
     have l4:J3 (λk=>l ((y+h3 k•w) - ν)) M8 (𝓝 (l (y - ν))):=by
      have kp:L2 (λt:C=>l ((y+t•w) - ν)):=
       (Y l).comp
        ((continuous_const.add (continuous_id.smul A9)).sub A9)
      have h0':l ((y+(0:C)•w) - ν)=l (y - ν):=(by simp);rw[<-h0'];exact kp.continuousAt.tendsto.comp k3
     have l8:=(l4.eventually (lt_mem_nhds ks)).exists_forall_of_atTop;obtain⟨j,hN⟩:=l8;obtain⟨k,hv,ko⟩:=hh.exists_gt j;have ll:=(A0 h0 _).mp (hv▸ku k) l n;linarith[hN k ko.le]
    refine⟨ν - μ,B0.mpr ⟨ν,B.mpr ⟨he,kf⟩,rfl⟩,?_⟩;have o:y - μ - (ν - μ)=y - ν:=by abel
    rw[o];intro l n;obtain⟨k,hv⟩:=hh.nonempty;have h1:=(A0 h0 _).mp (hv▸ku k) l (Q.mp n).1;have h2:y+h3 k•w - ν = (y - ν)+h3 k•w:=by abel
    rw[h2,B4,X,P,(Q.mp n).2]at h1;nlinarith[hz k]
   .
    intro lg kc lh kb l9;obtain⟨h4,hw,rfl⟩:=B0.mp kc;obtain⟨h6,hx,rfl⟩:=B0.mp kb;have hj:=(B.mp hw).1;have hn:=(B.mp hx).1;have k7:=(B.mp hw).2;have k6:=(B.mp hx).2;have kl:h4≠h6:=λh=>l9 (by rw[h])
    have kv:y - μ - (h4 - μ)=y-h4:=(by abel);have l3:y - μ - (h6 - μ)=y-h6:=(by abel);rw[kv,l3,D7];intro w lc ld;have hq:0< r-‖y-q‖:=sub_pos.mpr (by simpa[A4,B9]using hy);let kd:=(({h4,h6}:A6 (G (m+2))).product (J d)).filter (λp=>p.2 (y-p.1)<1)
    obtain⟨t,kj,kt,k2⟩:∃t:C,0< t/\t*(‖w‖+1)< r-‖y-q‖/\∀p∈kd,t*(H9 p.2*(‖w‖+1))<1-p.2 (y-p.1):=by
     let t0:=(r-‖y-q‖)/(2*(‖w‖+1));have ka:0< t0:=M3 hq (I3 S7 (by linarith[B8 w]));rcases kd.eq_empty_or_nonempty with hE|kg;{refine⟨t0,ka,?_,λp hp=>by rw[hE]at hp;exact absurd hp (L8 _)⟩;dsimp only[t0];rw[P3,J2 (I3 S7 (by linarith[B8 w]))];nlinarith[B8 w]}
     . let t1:=kd.inf' kg (λp=>(1-p.2 (y-p.1))/(2*H9 p.2*(‖w‖+1)))
       have kr:0< t1:=by
        rw[S0];intro p hp
        exact M3 (sub_pos.mpr (B.mp hp).2)
         (I3 (I3 S7 (H5 p.2)) (by linarith[B8 w]))
       refine⟨min t0 t1,O9 ka kr,?_,λp hp=>?_⟩
       . calc min t0 t1*(‖w‖+1)≤ t0*(‖w‖+1):=
               E9 (E2 _ _) (by linarith[B8 w])
          _< r-‖y-q‖:=by
           dsimp only[t0];rw[P3,J2 (I3 S7 (by linarith[B8 w]))];nlinarith[B8 w]
       . have kq:min t0 t1≤(1-p.2 (y-p.1))/(2*H9 p.2*(‖w‖+1)):=
          (D6 _ _).trans (X8 _ hp)
         have k1:0<2*H9 p.2*(‖w‖+1):=
          I3 (I3 S7 (H5 p.2)) (by linarith[B8 w])
         have l1:=(P2 k1).mp kq;have ke:0<1-p.2 (y-p.1):=sub_pos.mpr (B.mp hp).2;nlinarith[H5 p.2,B8 w,O9 ka kr]
    have hg:y+t•w∈A7 q r:=by
     rw[A4,B9];have o:y+t•w-q=(y-q)+t•w:=by abel
     rw[o];have l7:‖t•w‖< r-‖y-q‖:=(by rw[C5,W kj.le];nlinarith[B8 w]);exact(T0 _ _).trans_lt (by linarith)
    have hl:∀ν∈({h4,h6}:A6 (G (m+2))),y - ν∈H C (d:A5 (G (m+2)))->w∈F4 (N d (y - ν))->(y+t•w) - ν∈M (H C (d:A5 (G (m+2)))):=by
     intro ν k5 kk kz;rw[G3 (by omega) h0];intro l n;have o:y+t•w - ν = (y - ν)+t•w:=by abel
     rw[o,B4,X,P];rcases S1 ((A0 h0 _).mp kk l n) with hi|h1
     . have hb:=k2 (ν,l) (B.mpr ⟨Y5.mpr ⟨k5,n⟩,hi⟩)
       have la:l w≤ H9 l*(‖w‖+1):=
        (f7 _).trans ((M9 l w).trans (by nlinarith[H5 l]))
       nlinarith
     {rw[h1];nlinarith[kz l (Q.mpr ⟨n,h1⟩)]}
    have l5:=(hf _ hg h4 hj).2.1.mp (hl h4 (by simp) k7 lc);have l6:=(hf _ hg h6 hn).2.1.mp (hl h6 (by simp) k6 ld);exact D7.mp (hC.2.2.2.2.1 h4 hj h6 hn kl) l5 l6
   .
    intro σ k0 l n;obtain⟨ν,ho,rfl⟩:=B0.mp k0;have he:=(B.mp ho).1;have l2:=(B.mp ho).2;have o:y - μ - (ν - μ)=y - ν:=by abel
    rw[o]at n;have kn:l∈N d (q - ν):=(hf y hy ν he).2.2 l n;have k9 : ν + P8 h0 h5 hc l∈e:=hC.2.2.2.2.2 ν he l kn;have kh:y-(ν + P8 h0 h5 hc l)∈H C (d:A5 (G (m+2))):=(by have ke:y-(ν + P8 h0 h5 hc l)=(y - ν)-P8 h0 h5 hc l:=(by abel);rw[ke];exact(K0 h0 h5 hc (Q.mp n).1 l2 (Q.mp n).2).1);exact B0.mpr ⟨ν + P8 h0 h5 hc l,B.mpr ⟨k9,kh⟩,by abel⟩
open Classical in
private noncomputable def c8 {d:D5} (f:A6 (G d)) (u:G d):C:=
  let e:=(J f).filter (λg=>g u≠0)
  if h:e.Nonempty then
    min 1 (e.inf' h (λg=>|g u| / (2*H9 g)))
  else 1
private lemma m1 {d:D5}(e:A6 (G d))(u:G d):0< c8 e u:=by
 classical
 dsimp only[c8];split_ifs with h;{refine O9 U2 ?_;rw[S0];intro g f;exact M3 (abs_pos.mpr (B.mp f).2) (I3 S7 (H5 g))};{exact U2}
private lemma e2 {d:D5}(e:A6 (G d)){u v:G d}(hv:v∈A7 u (c8 e u)){f:E5 d}(h0:f∈J e):(f u<0->f v<0)/\(0< f u->0< f v):=by
 classical
 have h2:‖v-u‖< c8 e u:=(by simpa[A4,B9]using hv);have g : |f (v-u)|≤ H9 f*‖v-u‖:=M9 f (v-u);have w:∀(o:f u≠0),c8 e u≤ |f u| / (2*H9 f):=(λo=>by have j:f∈(J e).filter (λψ=>ψ u≠0):=B.mpr ⟨h0,o⟩;dsimp only[c8];rw[x6 ⟨f,j⟩];exact(D6 _ _).trans (X8 _ j));have n:f v=f u+f (v-u):=(by rw[<-B4,Qm]);constructor;{intro m;have hr:=w m.ne;have h1:c8 e u*(2*H9 f)≤ -f u:=(by have:=(P2 (I3 S7 (H5 f))).mp hr;rwa[abs_of_neg m]at this);rw[n];have:=(f7 (f (v-u))).trans g;nlinarith[H5 f]};{intro l;have hr:=w l.ne';have h1:c8 e u*(2*H9 f)≤ f u:=(by have:=(P2 (I3 S7 (H5 f))).mp hr;rwa[Q0 l]at this);rw[n];have:=(neg_le_abs (f (v-u))).trans g;nlinarith[H5 f]}
open Classical in
private lemma n1 {m:D5}{d:A6 (G (m+2))}{g:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(h4:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(l8:∀v∈d,-v∈d)(hc:I7 (H C (d:A5 (G (m+2)))) g){n u:G (m+2)}{ε : C}{e:A6 (G (m+2))}(kz:n∈H C (d:A5 (G (m+2))))(ls:0< ε)(kq:N d (n + ε•u)=(N d n).filter (λl=>l u=0))(hC:J9 h0 h4 hc (n + ε•u) e):(∀v∈A7 u (c8 d u),∀ν∈e,(v∈S9 (N d (n - ν))↔v∈S9 (N d (n + ε•u - ν)))/\(v∈F4 (N d (n - ν))↔v∈F4 (N d (n + ε•u - ν))))/\(∀v∈A7 u (c8 d u),∃ν∈e,v∈S9 (N d (n - ν)))/\(∀v∈A7 u (c8 d u),∀ν∈e,v∈S9 (N d (n - ν))->∃h2:C,0< h2/\N d ((n - ν)+h2•v)=(N d (n - ν)).filter (λl=>l v=0)/\J9 h0 h4 hc ((n - ν)+h2•v) ((e.filter (λσ=>v∈S9 (N d (n - σ)))).image (λσ=>σ - ν))):=by
 have hi:=V6 h0 h4 l8 hc kz ls kq hC;have hw:∀v∈A7 u (c8 d u),∀ν∈e,(v∈S9 (N d (n - ν))↔v∈S9 (N d (n + ε•u - ν)))/\(v∈F4 (N d (n - ν))↔v∈F4 (N d (n + ε•u - ν))):=(by intro v hv ν hu;obtain⟨_,_,hz,km⟩:=hi ν hu;rw[km];constructor;{constructor;{intro h l o;exact h l (B.mp o).1};{intro h l o;rcases S1 (hz l o) with h8|h0';{exact((e2 d hv (Q.mp o).1).1 h8).le};{exact h l (B.mpr ⟨o,h0'⟩)}}};{constructor;{intro h l o;exact h l (B.mp o).1};{intro h l o;rcases S1 (hz l o) with h8|h0';{exact(e2 d hv (Q.mp o).1).1 h8};{exact h l (B.mpr ⟨o,h0'⟩)}}});refine⟨hw,λv hv=>?_,λv hv ν hu lf=>?_⟩;{obtain⟨ν,hu,k5⟩:=hC.2.2.2.1 v;exact⟨ν,hu,(hw v hv ν hu).1.mpr k5⟩}
 .
  let Cv:=e.filter (λσ=>v∈S9 (N d (n - σ)));let hn:=(Cv.product (J d)).filter (λp=>p.2 (n-p.1)<1)
  obtain⟨h2,kb,kk⟩:∃h2:C,0< h2/\∀p∈hn,h2≤(1-p.2 (n-p.1))/(2*H9 p.2*(‖v‖+1)):=by
   rcases hn.eq_empty_or_nonempty with hE|kv;{exact⟨1,U2,λp hp=>by rw[hE]at hp;exact absurd hp (L8 _)⟩}
   . refine⟨hn.inf' kv (λp=>(1-p.2 (n-p.1))/(2*H9 p.2*(‖v‖+1))),?_,λp hp=>X8 _ hp⟩;rw[S0];intro p hp
     exact M3 (sub_pos.mpr (B.mp hp).2)
      (I3 (I3 S7 (H5 p.2)) (by linarith[B8 v]))
  have h3:∀σ∈Cv,(n - σ)+h2•v∈H C (d:A5 (G (m+2)))/\N d ((n - σ)+h2•v)=(N d (n - σ)).filter (λl=>l v=0):=by
   intro σ hf;have h9:=(B.mp hf).1;have ld:=(B.mp hf).2;have kr:=(hi σ h9).1
   have ka:∀l∈J d,l (n - σ)<1->l ((n - σ)+h2•v)<1:=by
    intro l o h8;have hd:=kk (σ,l) (B.mpr ⟨Y5.mpr ⟨hf,o⟩,h8⟩)
    have ho:0<2*H9 l*(‖v‖+1):=
     I3 (I3 S7 (H5 l)) (by linarith[B8 v])
    have lk:=(P2 ho).mp hd
    have k8:l v≤ H9 l*(‖v‖+1):=
     (f7 _).trans ((M9 l v).trans (by nlinarith[H5 l]))
    rw[B4,X,P];nlinarith
   refine⟨(A0 h0 _).mpr λl o=>?_,?_⟩;{rcases S1 ((A0 h0 _).mp kr l o) with h8|h1;{exact(ka l o h8).le};{rw[B4,X,P,h1];nlinarith[ld l (Q.mpr ⟨o,h1⟩)]}}
   . ext l;simp only[B,Q];constructor
     . rintro⟨hh,l6⟩
       have kd:l (n - σ)=1:=M1 ((A0 h0 _).mp kr l hh) (by
        by_contra kx;push Not at kx;linarith[ka l hh kx])
       rw[B4,X,P,kd]at l6;exact⟨⟨hh,kd⟩,by nlinarith⟩
     {rintro⟨⟨hh,kd⟩,lr⟩;exact⟨hh,by rw[B4,X,P,kd,lr,L7,I4]⟩}
  have kf : ν∈Cv:=B.mpr ⟨hu,lf⟩;refine⟨h2,kb,(h3 ν kf).2,?_⟩;refine⟨B0.mpr ⟨ν,kf,T4 ν⟩,?_,?_,?_,?_,?_⟩;{intro τ k6;obtain⟨σ,hf,rfl⟩:=B0.mp k6;exact m3 _ (hC.2.1 σ (B.mp hf).1) (hC.2.1 ν hu)}
  . intro τ k6;obtain⟨σ,hf,rfl⟩:=B0.mp k6;have hg:(n - ν)+h2•v-(σ - ν)=(n - σ)+h2•v:=by abel
    rw[hg];exact(h3 σ hf).1
  .
   intro w;have k3:0< c8 d u-‖v-u‖:=sub_pos.mpr (by simpa[A4,B9]using hv);let h5:D5->C:=λk=>(c8 d u-‖v-u‖)/(2*(‖w‖+1)*((k:C)+1))
   have k9:∀k,0< h5 k:=λk=>
    M3 k3 (I3 (I3 S7 (by linarith[B8 w])) (by linarith[L0 (α:=C) k]))
   have kn:∀k,v+h5 k•w∈A7 u (c8 d u):=λk=>by
    rw[A4,B9];have hg:v+h5 k•w-u=(v-u)+h5 k•w:=by abel
    rw[hg]
    have lp:‖h5 k•w‖< c8 d u-‖v-u‖:=by
     rw[C5,W (k9 k).le];dsimp only[h5];have ly:(1:C)≤(k:C)+1:=by linarith[L0 (α:=C) k]
     have ho:0<2*(‖w‖+1)*((k:C)+1):=
      I3 (I3 S7 (by linarith[B8 w])) (by linarith)
     rw[P3,J2 ho];have p1:‖w‖<2*(‖w‖+1)*((k:C)+1):=by nlinarith[B8 w,ly]
     nlinarith[k3]
    exact(T0 _ _).trans_lt (by linarith)
   have kh:∀k,∃σ∈e,v+h5 k•w∈S9 (N d (n - σ)):=(λk=>by obtain⟨σ,h9,k5⟩:=hC.2.2.2.1 (v+h5 k•w);exact⟨σ,h9,(hw _ (kn k) σ h9).1.mpr k5⟩);choose f lu k7 using kh;obtain⟨⟨σ,h9⟩,li⟩:=Finite.exists_infinite_fiber (λk:D5=>(⟨f k,lu k⟩:{σ // σ∈e}))
   have hr:{k:D5|f k = σ}.Infinite:=
    (Ki.mp li).mono λk hk=>
     Zi.mpr (C3 Vj (Ka.mp hk))
   have kg:J3 h5 M8 (𝓝 0):=by
    dsimp only[h5]
    have h1:J3 (λk:D5=>(c8 d u-‖v-u‖)/(2*(‖w‖+1))/((k:C)+1)) M8 (𝓝 0):=
     tendsto_const_nhds.div_atTop
      (T6 M8 1 U7)
    simpa[div_div]using h1
   have l7:v∈S9 (N d (n - σ)):=by
    intro l o;by_contra la;push Not at la
    have lo:J3 (λk=>l (v+h5 k•w)) M8 (𝓝 (l v)):=by
     have l5:L2 (λt:C=>l (v+t•w)):=
      (Y l).comp
       (continuous_const.add (continuous_id.smul A9))
     have h0':l (v+(0:C)•w)=l v:=(by simp);rw[<-h0'];exact l5.continuousAt.tendsto.comp kg
    obtain⟨j,hN⟩:=(lo.eventually (lt_mem_nhds la)).exists_forall_of_atTop;obtain⟨k,k4,l3⟩:=hr.exists_gt j;linarith[hN k l3.le,(k4▸k7 k) l o]
   have ke : σ∈Cv:=B.mpr ⟨h9,l7⟩;refine⟨σ - ν,B0.mpr ⟨σ,ke,rfl⟩,?_⟩;have hg:(n - ν)+h2•v-(σ - ν)=(n - σ)+h2•v:=(by abel);rw[hg,(h3 σ ke).2];intro l o;obtain⟨k,k4⟩:=hr.nonempty;have h1:=(k4▸k7 k) l (B.mp o).1;rw[B4,X,P,(B.mp o).2,U8]at h1;nlinarith[k9 k]
  .
   intro p0 ks lz kw lq;obtain⟨h6,hl,rfl⟩:=B0.mp ks;obtain⟨h7,hj,rfl⟩:=B0.mp kw;have k0:=(B.mp hl).1;have k1:=(B.mp hj).1;have ki:=(B.mp hl).2;have kj:=(B.mp hj).2;have l2:h6≠h7:=λh=>lq (by rw[h])
   have lg:(n - ν)+h2•v-(h6 - ν)=(n-h6)+h2•v:=(by abel);have ll:(n - ν)+h2•v-(h7 - ν)=(n-h7)+h2•v:=(by abel);rw[lg,ll,(h3 h6 hl).2,(h3 h7 hj).2,D7];intro w lv lx;have k3:0< c8 d u-‖v-u‖:=sub_pos.mpr (by simpa[A4,B9]using hv);let kt:=((N d (n-h6)∪N d (n-h7))).filter (λl=>l v<0)
   obtain⟨t,k2,lc,hx⟩:∃t:C,0< t/\t*(‖w‖+1)< c8 d u-‖v-u‖/\∀l∈kt,t*(H9 l*(‖w‖+1))< -l v:=by
    let t0:=(c8 d u-‖v-u‖)/(2*(‖w‖+1));have kp:0< t0:=M3 k3 (I3 S7 (by linarith[B8 w]));rcases kt.eq_empty_or_nonempty with hE|kv;{refine⟨t0,kp,?_,λl o=>by rw[hE]at o;exact absurd o (L8 _)⟩;dsimp only[t0];rw[P3,J2 (I3 S7 (by linarith[B8 w]))];nlinarith[B8 w]}
    . let t1:=kt.inf' kv (λl=>(-l v)/(2*H9 l*(‖w‖+1)))
      have l9:0< t1:=by
       rw[S0];intro l o
       exact M3 (neg_pos.mpr (B.mp o).2)
        (I3 (I3 S7 (H5 l)) (by linarith[B8 w]))
      refine⟨min t0 t1,O9 kp l9,?_,λl o=>?_⟩
      . calc min t0 t1*(‖w‖+1)≤ t0*(‖w‖+1):=
              E9 (E2 _ _) (by linarith[B8 w])
         _< c8 d u-‖v-u‖:=by
          dsimp only[t0];rw[P3,J2 (I3 S7 (by linarith[B8 w]))];nlinarith[B8 w]
      . have lw:=(D6 t0 t1).trans (X8 _ o)
        have ho:0<2*H9 l*(‖w‖+1):=
         I3 (I3 S7 (H5 l)) (by linarith[B8 w])
        have lk:=(P2 ho).mp lw;have p2:0< -l v:=neg_pos.mpr (B.mp o).2;nlinarith[H5 l,B8 w,O9 kp l9]
   have hq:v+t•w∈A7 u (c8 d u):=by
    rw[A4,B9];have hg:v+t•w-u=(v-u)+t•w:=by abel
    rw[hg];have lp:‖t•w‖< c8 d u-‖v-u‖:=(by rw[C5,W k2.le];nlinarith[B8 w]);exact(T0 _ _).trans_lt (by linarith)
   have ln:v+t•w∈F4 (N d (n-h6)):=by
    intro l o;rw[B4,X,P];rcases S1 (ki l o) with h8|h0'
    . have hb:=hx l (B.mpr ⟨O6 _ o,h8⟩)
      have k8:l w≤ H9 l*(‖w‖+1):=
       (f7 _).trans ((M9 l w).trans (by nlinarith[H5 l]))
      nlinarith
    {rw[h0',U8];exact S3 k2 (lv l (B.mpr ⟨o,h0'⟩))}
   have lj:v+t•w∈F4 (N d (n-h7)):=by
    intro l o;rw[B4,X,P];rcases S1 (kj l o) with h8|h0'
    . have hb:=hx l (B.mpr ⟨V8 _ o,h8⟩)
      have k8:l w≤ H9 l*(‖w‖+1):=
       (f7 _).trans ((M9 l w).trans (by nlinarith[H5 l]))
      nlinarith
    {rw[h0',U8];exact S3 k2 (lx l (B.mpr ⟨o,h0'⟩))}
   exact D7.mp (hC.2.2.2.2.1 h6 k0 h7 k1 l2)
    ((hw _ hq h6 k0).2.mp ln) ((hw _ hq h7 k1).2.mp lj)
  .
   intro τ k6 l o;obtain⟨σ,hf,rfl⟩:=B0.mp k6;have h9:=(B.mp hf).1;have hg:(n - ν)+h2•v-(σ - ν)=(n - σ)+h2•v:=by abel
   rw[hg,(h3 σ hf).2]at o;have he:=(B.mp o).1;have l0:=(B.mp o).2
   have ky:l u=0:=M1 ((hi σ h9).2.2.1 l he) (by
    by_contra h8;push Not at h8;linarith[(e2 d hv (Q.mp he).1).1 h8])
   have l4:l∈N d (n + ε•u - σ):=(by rw[(hi σ h9).2.2.2];exact B.mpr ⟨he,ky⟩);have ko : σ + P8 h0 h4 hc l∈e:=hC.2.2.2.2.2 σ h9 l l4;have ku:v∈S9 (N d (n-(σ + P8 h0 h4 hc l))):=(by have l1:(n - σ)+h2•v∈H C (d:A5 (G (m+2))):=(h3 σ hf).1;have kl:l ((n - σ)+h2•v)=1:=(by rw[B4,X,P,(Q.mp he).2,l0,L7,I4]);have lb:=(K0 h0 h4 hc (Q.mp he).1 l1 kl).1;have lh:((n - σ)+h2•v)-P8 h0 h4 hc l=(n-(σ + P8 h0 h4 hc l))+h2•v:=(by abel);rw[lh]at lb;intro lm kc;have h1:=(A0 h0 _).mp lb lm (Q.mp kc).1;rw[B4,X,P,(Q.mp kc).2]at h1;nlinarith);exact B0.mpr ⟨σ + P8 h0 h4 hc l,B.mpr ⟨ko,ku⟩,by abel⟩
private lemma z0 {m:D5}{d:A6 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2))))){p:G (m+2)}(hg:p∈H C (d:A5 (G (m+2)))){f e g:E5 (m+2)}(h1:f∈N d p)(h2:e∈N d p)(h3:g∈N d p)(hf:f≠e)(hh:f≠g)(he:e≠g):F0 C (D2 d p)+3≤ m+2:=by
 have hb:=X0 h0
  (Q.mp h1).1 (Q.mp h2).1 (Q.mp h3).1
  hf hh he ⟨p,hg,(Q.mp h1).2,(Q.mp h2).2,(Q.mp h3).2⟩
 let j:G (m+2) →ₗ[C] G 3:=
  { toFun:=λx=>d2 2 (λi:Fin 3=>![f,e,g] i x)
    map_add':=λx y=>by ext i;fin_cases i <;> simp
    map_smul':=λc x=>by ext i;fin_cases i <;> simp }
 have h8:X5 j=⊤:=by
  by_contra n;have l:(X5 j)ᗮ≠⊥:=(λh9=>by have h1':=vp (K:=X5 j);rw[h9,sup_bot_eq]at h1';exact n h1');obtain⟨w,h5,h6⟩:=V0 l;have h7:∀x:G (m+2),w 0*f x+w 1*e x+w 2*g x=0:=(by intro x;have h0':E1 C w (j x)=0:=(by rw[O1];exact h5 (j x) (Zm j x));rw[L9,dotProduct,Kr]at h0';simp only[Pi.star_apply,o6,j,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]at h0';linarith)
  have hc:(w 0)•f+(w 1)•e+(w 2)•g=0:=R6 λx=>by
   simpa[G9,C8,P]using h7 x
  obtain⟨hj,hk,hi⟩:=hb (w 0) (w 1) (w 2) hc;apply h6;ext i;fin_cases i;{exact hj};{exact hk};{exact hi}
 have o:D2 d p≤ U j:=(by intro x hx;rw[O2];have h4:=I8.mp hx;ext i;fin_cases i;{exact h4 f h1};{exact h4 e h2};{exact h4 g h3});have hd:=m8 j;rw[h8,f0,C9,C9]at hd;have hl:=jy o;omega
private lemma x8 {m:D5}{d:A5 (G m)}(h0:V9 d)(h6:d.Nonempty){a b:G m}(h8:(λz=>z+a) '' d=(λz=>z+b) '' d):a=b:=by
 let u:=a-b
 have l:∀z∈d,z+u∈d:=by
  intro z hz;have g:z+a∈(λw=>w+b) '' d:=h8▸⟨z,hz,rfl⟩;obtain⟨w,hd,h3⟩:=g;dsimp only at h3;have h5:w=z+u:=by dsimp only[u];rw[w4 h3];abel
  rwa[<-h5]
 obtain⟨f,o⟩:=h6
 have j:∀n:D5,f+(n:C)•u∈d:=λn=>by
  induction n with
  | zero=>simpa using o
  | succ n ih=>
   have h1:=l _ ih;have h2:f+((n:C)+1)•u=f+(n:C)•u+u:=(by rw[o5,H4,g6]);simpa[Nat.cast_succ,h2]using h1
 obtain⟨e,hR⟩:=h0.subset_closedBall 0
 have h7:u=0:=by
  by_contra h9;have hb:0<‖u‖:=norm_pos_iff.mpr h9;obtain⟨n,hn⟩:=xd ((e+‖f‖)/‖u‖);have g:=hR (j n);rw[B1,B5]at g
  have h4:‖(n:C)•u‖≤‖f+(n:C)•u‖+‖f‖:=by
   have:(n:C)•u=(f+(n:C)•u)-f:=by abel
   conv_lhs=>rw[this]
   exact c4 (f+(n:C)•u) f
  rw[C5,W (L0 n)]at h4;have hc:e+‖f‖<(n:C)*‖u‖:=(J2 hb).mp hn;linarith
 exact sub_eq_zero.mp h7
private lemma ji {d e η : E5 2}(n:∀a b:C,a•d+b•e=0->a=0/\b=0):∃a b:C,η = a•d+b•e:=by
 let f:=C2 (0:Fin 2) (1:C);let g:=C2 (1:Fin 2) (1:C);let j:=d f*e g-d g*e f
 have l:j≠0:=by
  intro h0;by_cases w:d f=0
  . by_cases h1:d g=0
    . have h2:d=0:=R6 λu=>by
       have m:u=u 0•f+u 1•g:=by
        ext i;fin_cases i <;> simp[f,g,C2]
       rw[m,B4,X,X,w,h1];simp
      exact a4 (n 1 0 (by simp[h2])).1
    . have h4:e f=0:=by
       have:d g*e f=0:=(by dsimp only[j]at h0;rw[w,Qc,zero_sub,neg_eq_zero]at h0;exact h0);exact(mul_eq_zero.mp this).resolve_left h1
      have o:(e g)•d+(-d g)•e=0:=R6 λu=>by
       have m:u=u 0•f+u 1•g:=by
        ext i;fin_cases i <;> simp[f,g,C2]
       rw[G9,C8,C8,P,P,M5,m,B4,B4,X,X,X,X,w,h4];simp;ring
      exact h1 (neg_eq_zero.mp (n _ _ o).2)
  . have o:(e f)•d+(-d f)•e=0:=R6 λu=>by
     have m:u=u 0•f+u 1•g:=by
      ext i;fin_cases i <;> simp[f,g,C2]
     rw[G9,C8,C8,P,P,M5,m,B4,B4,X,X,X,X];simp only[P];dsimp only[j]at h0;linear_combination -u 1*h0
    exact w (neg_eq_zero.mp (n _ _ o).2)
 let a:=(η f*e g - η g*e f)/j;let b:=(d f * η g-d g * η f)/j;refine⟨a,b,R6 λu=>?_⟩
 have m:u=u 0•f+u 1•g:=by
  ext i;fin_cases i <;> simp[f,g,C2]
 rw[G9,C8,C8,P,P,m,B4,B4,B4,X,X,X,X,X,X];simp only[P]
 have h3:j*(u 0 * η f+u 1 * η g)=j*(a*(u 0*d f+u 1*d g)+b*(u 0*e f+u 1*e g)):=by
  dsimp only[a,b]
  conv_rhs=>rw[mul_add,<-j1,<-j1,mul_div_cancel₀ _ l,mul_div_cancel₀ _ l]
  dsimp only[j];ring
 exact e7 l h3
open Classical in
private lemma ze {m:D5}{d:A6 (G (m+2))}{l:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(h6:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(he:∀v∈d,-v∈d)(h8:I7 (H C (d:A5 (G (m+2)))) l){p:G (m+2)}(hx:p∈H C (d:A5 (G (m+2)))){o h3:E5 (m+2)}(h9:N d p={o,h3})(hz:(J d).filter (λhd=>U o⊓U h3≤ U hd)={o,-o,h3,-h3})(hh:h3 (P8 h0 h6 h8 o)=0)(hk:o (P8 h0 h6 h8 h3)=0):∃n:A6 (G (m+2)),J9 h0 h6 h8 p n:=by
 let j:=H C (d:A5 (G (m+2)));let e:=U o⊓U h3;let v:=P8 h0 h6 h8;have k4:o∈N d p:=(by rw[h9];simp);have k5:h3∈N d p:=(by rw[h9];simp);have hq:o∈J d:=(Q.mp k4).1;have hn:h3∈J d:=(Q.mp k5).1;have hr:o p=1:=(Q.mp k4).2;have hu:h3 p=1:=(Q.mp k5).2;have hv:D2 d p=e:=(by ext x;rw[I8,h9];simp[e,O2]);have hc:∀x:G (m+2),D2 d x=e->N d x⊆({o,-o,h3,-h3}:A6 _):=(by intro x kg hd h4;rw[<-hz];refine B.mpr ⟨(Q.mp h4).1,λw hw=>?_⟩;exact(I8.mp (kg.symm▸hw)) hd h4);have hj:o (v o)=2:=vu h0 h6 h8 hq;have hi:h3 (v h3)=2:=vu h0 h6 h8 hn;have k0:p-v o∈j:=(K0 h0 h6 h8 hq hx hr).1;have kf:p-v h3∈j:=(K0 h0 h6 h8 hn hx hu).1;have ho:h3 (p-v o)=1:=(by rw[E7,hu,hh,N0]);have ka:p-(v o+v h3)∈j:=(by have k2:p-(v o+v h3)=(p-v o)-v h3:=(by abel);rw[k2];exact(K0 h0 h6 h8 hn k0 ho).1);have kc:D2 d (p-v o)=e:=(by rw[P1 h0 h6 he h8 hx k4,hv]);have kh:D2 d (p-v h3)=e:=(by rw[P1 h0 h6 he h8 hx k5,hv]);have ke:D2 d (p-(v o+v h3))=e:=(by have k2:p-(v o+v h3)=(p-v o)-v h3:=(by abel);rw[k2,P1 h0 h6 he h8 k0 (Q.mpr ⟨hn,ho⟩),kc])
 have hg:N d (p-v o)={-o,h3}:=by
  ext hd;simp only[B2,S];constructor;{intro h4;have hB:=hc _ kc h4;have hp:=(Q.mp h4).2;simp only[B2,S]at hB;rcases hB with h|h|h|h;{rw[h,E7,hr,hj]at hp;linarith};{exact Or.inl h};{exact Or.inr h};{rw[h,B3,E7,hu,hh]at hp;linarith}}
  . rintro (rfl|rfl)
    . exact Q.mpr ⟨F9 he hq,by
       rw[B3,E7,hr,hj];ring⟩
    {exact Q.mpr ⟨hn,ho⟩}
 have hf:N d (p-v h3)={o,-h3}:=by
  ext hd;simp only[B2,S];constructor;{intro h4;have hB:=hc _ kh h4;have hp:=(Q.mp h4).2;simp only[B2,S]at hB;rcases hB with h|h|h|h;{exact Or.inl h};{rw[h,B3,E7,hr,hk]at hp;linarith};{rw[h,E7,hu,hi]at hp;linarith};{exact Or.inr h}}
  . rintro (rfl|rfl);{exact Q.mpr ⟨hq,by rw[E7,hr,hk];ring⟩}
    . exact Q.mpr ⟨F9 he hn,by
       rw[B3,E7,hu,hi];ring⟩
 have hb:N d (p-(v o+v h3))={-o,-h3}:=by
  ext hd;simp only[B2,S];constructor;{intro h4;have hB:=hc _ ke h4;have hp:=(Q.mp h4).2;simp only[B2,S]at hB;rcases hB with h|h|h|h;{rw[h,E7,B4,hr,hj,hk]at hp;linarith};{exact Or.inl h};{rw[h,E7,B4,hu,hh,hi]at hp;linarith};{exact Or.inr h}}
  . rintro (rfl|rfl)
    . exact Q.mpr ⟨F9 he hq,by
       rw[B3,E7,B4,hr,hj,hk];ring⟩
    . exact Q.mpr ⟨F9 he hn,by
       rw[B3,E7,B4,hu,hh,hi];ring⟩
 refine⟨{0,v o,v h3,v o+v h3},by simp,?_,?_,?_,?_,?_⟩;{intro μ hl;simp only[B2,S]at hl;rcases hl with rfl|rfl|rfl|rfl;{exact O4 _};{exact P0 h0 h6 h8 hq};{exact P0 h0 h6 h8 hn};{exact L4 _ (P0 h0 h6 h8 hq) (P0 h0 h6 h8 hn)}};{intro μ hl;simp only[B2,S]at hl;rcases hl with rfl|rfl|rfl|rfl;{simpa using hx};{exact k0};{exact kf};{exact ka}}
 . intro u;rcases y7 (o u) 0 with kb|kb <;> rcases y7 (h3 u) 0 with kd|kd
   . refine⟨0,by simp,λhd h4=>?_⟩;rw[N0,h9]at h4;simp only[B2,S]at h4;rcases h4 with rfl|rfl <;> assumption
   {refine⟨v h3,by simp,λhd h4=>?_⟩;rw[hf]at h4;simp only[B2,S]at h4;rcases h4 with rfl|rfl;{exact kb};{rw[B3];linarith}};{refine⟨v o,by simp,λhd h4=>?_⟩;rw[hg]at h4;simp only[B2,S]at h4;rcases h4 with rfl|rfl;{rw[B3];linarith};{exact kd}}
   . refine⟨v o+v h3,by simp,λhd h4=>?_⟩;rw[hb]at h4;simp only[B2,S]at h4;rcases h4 with rfl|rfl <;> (rw[B3];linarith)
 . intro μ hl kk k6 k1;have h5:∀{f g:A6 (E5 (m+2))},(∃hd∈f,-hd∈g)->T3 (F4 f) (F4 g):=(by rintro f g ⟨hd,k8,k9⟩;rw[D7];intro u ki kj;have h1:=ki hd k8;have h2:=kj (-hd) k9;rw[B3]at h2;linarith);simp only[B2,S]at hl k6;rcases hl with rfl|rfl|rfl|rfl <;> rcases k6 with rfl|rfl|rfl|rfl
   {exact absurd rfl k1};{exact h5 ⟨o,by simp[h9],by simp[hg]⟩};{exact h5 ⟨h3,by simp[h9],by simp[hf]⟩};{exact h5 ⟨o,by simp[h9],by simp[hb]⟩};{exact h5 ⟨-o,by simp[hg],by simp[h9]⟩};{exact absurd rfl k1};{exact h5 ⟨-o,by simp[hg],by simp[hf]⟩};{exact h5 ⟨h3,by simp[hg],by simp[hb]⟩};{exact h5 ⟨-h3,by simp[hf],by simp[h9]⟩};{exact h5 ⟨o,by simp[hf],by simp[hg]⟩};{exact absurd rfl k1};{exact h5 ⟨o,by simp[hf],by simp[hb]⟩};{exact h5 ⟨-o,by simp[hb],by simp[h9]⟩};{exact h5 ⟨-h3,by simp[hb],by simp[hg]⟩};{exact h5 ⟨-o,by simp[hb],by simp[hf]⟩};{exact absurd rfl k1}
 . intro μ hl hd h4;have k7:v (-o) = -v o:=zd h0 h6 he h8 hq;have k3:v (-h3) = -v h3:=zd h0 h6 he h8 hn;simp only[B2,S]at hl ⊢;rcases hl with rfl|rfl|rfl|rfl
   . rw[N0,h9]at h4;simp only[B2,S]at h4;rcases h4 with h7|h7 <;> (rw[h7];simp[v])
   {rw[hg]at h4;simp only[B2,S]at h4;rcases h4 with h7|h7;{left;rw[h7];change v o+v (-o)=0;rw[k7];abel};{right;right;right;rw[h7]}};{rw[hf]at h4;simp only[B2,S]at h4;rcases h4 with h7|h7;{right;right;right;rw[h7];change v h3+v o=v o+v h3;abel};{left;rw[h7];change v h3+v (-h3)=0;rw[k3];abel}};{rw[hb]at h4;simp only[B2,S]at h4;rcases h4 with h7|h7;{right;right;left;rw[h7];change v o+v h3+v (-o)=v h3;rw[k7];abel};{right;left;rw[h7];change v o+v h3+v (-h3)=v o;rw[k3];abel}}
open Classical in
private lemma zj {m:D5}{d:A6 (G (m+2))}{j:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(h4:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(hi:∀v∈d,-v∈d)(h7:I7 (H C (d:A5 (G (m+2)))) j){p:G (m+2)}(hn:p∈H C (d:A5 (G (m+2)))){o n w:E5 (m+2)}(k8:w∈J d)(h8:N d p={o,n})(hd:N d (p-P8 h0 h4 h7 o)={-o,w})(hb:N d (p-P8 h0 h4 h7 n)={-n,-w}){α β : C}(h9:0< α/\0< β)(hj:∀u:G (m+2),n u = α * o u + β * w u)(hh:P8 h0 h4 h7 o+P8 h0 h4 h7 w=P8 h0 h4 h7 n):∃l:A6 (G (m+2)),J9 h0 h4 h7 p l:=by
 let g:=H C (d:A5 (G (m+2)));let v:=P8 h0 h4 h7;have hz:o∈N d p:=(by rw[h8];simp);have k0:n∈N d p:=(by rw[h8];simp);have hq:o∈J d:=(Q.mp hz).1;have ho:n∈J d:=(Q.mp k0).1;have k2:p-v o∈g:=(K0 h0 h4 h7 hq hn (Q.mp hz).2).1;have k4:p-v n∈g:=(K0 h0 h4 h7 ho hn (Q.mp k0).2).1;change N d (p-v o)={-o,w} at hd;change N d (p-v n)={-n,-w} at hb;change v o+v w=v n at hh;refine⟨{0,v o,v n},by simp,?_,?_,?_,?_,?_⟩;{intro μ he;simp only[B2,S]at he;rcases he with rfl|rfl|rfl;{exact O4 _};{exact P0 h0 h4 h7 hq};{exact P0 h0 h4 h7 ho}};{intro μ he;simp only[B2,S]at he;rcases he with rfl|rfl|rfl;{simpa using hn};{exact k2};{exact k4}}
 . intro u;by_cases h1:o u≤0/\n u≤0;{refine⟨0,by simp,λhf h3=>?_⟩;rw[N0,h8]at h3;simp only[B2,S]at h3;rcases h3 with rfl|rfl;exact h1.1;exact h1.2}
   . by_cases h2:0≤ o u/\w u≤0;{refine⟨v o,by simp,λhf h3=>?_⟩;rw[hd]at h3;simp only[B2,S]at h3;rcases h3 with rfl|rfl;{rw[B3];linarith[h2.1]};{exact h2.2}}
     . refine⟨v n,by simp,λhf h3=>?_⟩;rw[hb]at h3;simp only[B2,S]at h3;have hc:=hj u
       have hk:0≤ n u/\0≤ w u:=by
        rcases lt_or_ge 0 (o u) with hx|k3
        . have hu:0< w u:=by
           by_contra hg;push Not at hg;exact h2 ⟨hx.le,hg⟩
          exact⟨by nlinarith[h9.1,h9.2],hu.le⟩
        . have hw:0< n u:=by
           by_contra hg;push Not at hg;exact h1 ⟨k3,hg⟩
          exact⟨hw.le,by nlinarith[h9.1,h9.2]⟩
       rcases h3 with rfl|rfl <;> (rw[B3];linarith[hk.1,hk.2])
 . intro μ he ka hp hl;have h6:∀{e f:A6 (E5 (m+2))},(∃hf∈e,-hf∈f)->T3 (F4 e) (F4 f):=(by rintro e f ⟨hf,hr,hv⟩;rw[D7];intro u k7 k9;have h1:=k7 hf hr;have h2:=k9 (-hf) hv;rw[B3]at h2;linarith);simp only[B2,S]at he hp;rcases he with rfl|rfl|rfl <;> rcases hp with rfl|rfl|rfl
   {exact absurd rfl hl};{exact h6 ⟨o,by simp[h8],by simp[hd]⟩};{exact h6 ⟨n,by simp[h8],by simp[hb]⟩};{exact h6 ⟨-o,by simp[hd],by simp[h8]⟩};{exact absurd rfl hl};{exact h6 ⟨w,by simp[hd],by simp[hb]⟩};{exact h6 ⟨-n,by simp[hb],by simp[h8]⟩};{exact h6 ⟨-w,by simp[hb],by simp[hd]⟩};{exact absurd rfl hl}
 . intro μ he hf h3;have k6:v (-o) = -v o:=zd h0 h4 hi h7 hq;have k1:v (-n) = -v n:=zd h0 h4 hi h7 ho;have k5:v (-w) = -v w:=zd h0 h4 hi h7 k8;simp only[B2,S]at he ⊢;rcases he with rfl|rfl|rfl
   . rw[N0,h8]at h3;simp only[B2,S]at h3;rcases h3 with h5|h5 <;> (rw[h5];simp[v])
   {rw[hd]at h3;simp only[B2,S]at h3;rcases h3 with h5|h5;{left;rw[h5];change v o+v (-o)=0;rw[k6];abel};{right;right;rw[h5];exact hh}};{rw[hb]at h3;simp only[B2,S]at h3;rcases h3 with h5|h5;{left;rw[h5];change v n+v (-n)=0;rw[k1];abel};{right;left;rw[h5];change v n+v (-w)=v o;rw[k5,<-hh];abel}}
open Classical in
private lemma jd {m:D5}{e:A6 (G (m+2))}{n:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (e:A5 (G (m+2)))))(kc:∀x,x∈H C (e:A5 (G (m+2)))↔-x∈H C (e:A5 (G (m+2))))(kh:∀v∈e,-v∈e)(kr:I7 (H C (e:A5 (G (m+2)))) n){p:G (m+2)}(p3:p∈H C (e:A5 (G (m+2)))){h5 h6:E5 (m+2)}(l2:h5≠h6)(lc:N e p={h5,h6}):∃o:A6 (G (m+2)),J9 h0 kc kr p o:=by
 have rb:h5∈N e p:=(by rw[lc];simp);have rf:h6∈N e p:=(by rw[lc];simp);have pn:h5∈J e:=(Q.mp rb).1;have pm:h6∈J e:=(Q.mp rf).1;have qr:h5 p=1:=(Q.mp rb).2;have rx:h6 p=1:=(Q.mp rf).2;have kl:h5≠-h6:=(λhr=>by rw[hr,B3]at qr;linarith)
 have lj:∃qh∈H C (e:A5 (G (m+2))),h5 qh=1/\h6 qh=1/\∀hc∈J e,hc≠h5->hc≠h6->hc qh<1:=by
  refine⟨p,p3,qr,rx,λhc k6 ss su=>?_⟩;refine G1 ((A0 h0 p).mp p3 hc k6) λhr=>?_
  have la:hc∈N e p:=Q.mpr ⟨k6,hr⟩;rw[lc]at la;simp[ss,su]at la
 have sd:=K9 (by omega) h0 kh pn pm l2 kl;obtain⟨d,rv,r3⟩:=zo sd
 obtain⟨_,_,lh,h8,k0,_,hi,lp,k7,s6,l3,rs,p0,sk,_,_,_,pw,l0⟩:=
  n0 h0 kc kh kr pn pm l2 kl lj rv r3
 have qq:=xe h0 kc kh kr pn pm l2 kl lj;let j:=U h5⊓U h6;let k5:=(J e).filter (λhc=>j≤ U hc);let l:=H C (e:A5 (G (m+2)));let P':=d '' l;let pu:A6 (G 2):=e.image (λv=>(V m (d v)).1);let rr:=H C (pu:A5 (G 2));let v:=P8 h0 kc kr;have px:D2 e p=j:=by ext x;rw[I8,lc];simp[j,O2]
 have h9:∀hc∈k5,-hc∈k5:=λhc k6=>
  B.mpr ⟨F9 kh (B.mp k6).1,λx hx=>by show (-hc) x=0;simp[show hc x=0 from (B.mp k6).2 hx]⟩
 have ls:∀hc∈k5,-hc≠hc:=λhc k6 hr=>
  F2 (by omega) (F3.mp (B.mp k6).1)
   (R6 λx=>by
    have h:=C3 (λf:E5 (m+2)=>f x) hr;change -(hc x)=hc x at h;change hc x=0;linarith)
 have hv:h5∈k5:=B.mpr ⟨pn,inf_le_left⟩;have hu:h6∈k5:=B.mpr ⟨pm,inf_le_right⟩;have he:∀hc∈k5,h8 (-hc) = -h8 hc:=(by intro hc k6;ext q;let x:=d.symm ((V m).symm (q,0));have so:(V m (d x)).1=q:=(by dsimp only[x];rw[d.apply_symm_apply,D]);rw[<-so,<-hi (-hc) (h9 hc k6) x,B3,B3,<-hi hc k6 x]);have kz:∀q∈k0,-q∈k0:=(by intro q hq;obtain⟨qd,t3,si,q0,sb,q6,qf,hb1⟩:=(l3 q).mp hq;obtain⟨hp,kf,rfl⟩:=B0.mp (k7.symm▸si);obtain⟨hl,k4,rfl⟩:=B0.mp (k7.symm▸sb);rw[l3];refine⟨?_,-h8 hp,?_,-h8 hl,?_,λh=>q6 (neg_inj.mp h),by simp[qf],by simp[hb1]⟩;{rw[lh]at qd ⊢;obtain⟨_,⟨x,p2,rfl⟩,rfl⟩:=qd;exact⟨d (-x),⟨-x,(kc x).mp p2,rfl⟩,by dsimp only;rw[G4,G4];rfl⟩};{rw[<-he hp kf,<-k7];exact B0.mpr ⟨-hp,h9 hp kf,rfl⟩};{rw[<-he hl k4,<-k7];exact B0.mpr ⟨-hl,h9 hl k4,rfl⟩});let q₀ : G 2:=(V m (d p)).1;have pr:q₀∈rr:=(by dsimp only[rr];rw[lh];exact⟨d p,⟨p,p3,rfl⟩,rfl⟩);have hk:h8 h5 q₀ = 1:=(by dsimp only[q₀];rw[<-hi h5 hv p,qr]);have hj:h8 h6 q₀ = 1:=(by dsimp only[q₀];rw[<-hi h6 hu p,rx]);have k9:q₀∈k0:=(by rw[l3];refine⟨pr,h8 h5,k7▸B0.mpr ⟨h5,hv,rfl⟩,h8 h6,k7▸B0.mpr ⟨h6,hu,rfl⟩,λh=>l2 (lp h5 hv h6 hu h),hk,hj⟩);have li:∀x:G (m+2),D2 e x=j->N e x⊆k5:=by intro x sz hc k6;refine B.mpr ⟨(Q.mp k6).1,λw hw=>?_⟩;exact(I8.mp (sz.symm▸hw)) hc k6
 have p6:∀hp∈k5,∀hl∈k5,hp≠hl->hp≠-hl->∀a b:C,a•h8 hp+b•h8 hl=0->a=0/\b=0:=by
  intro hp kf hl k4 q6 qn a b sf
  have hlin':a•hp+b•hl=0:=R6 λx=>by
   have:=C3 (λf:E5 2=>f (V m (d x)).1) sf;simp only[G9,C8,P,M5]at this ⊢;rw[hi hp kf x,hi hl k4 x];exact this
  exact K9 (by omega) h0 kh
   (B.mp kf).1 (B.mp k4).1 q6 qn a b hlin'
 have ki:∀(hc:E5 (m+2)) (ko:hc∈k5) (qL:G 2),qL∈k0->h8 hc qL=1->∃qR∈k0,qR≠qL/\k0.filter (λq=>h8 hc q=1)={qL,qR}:=by
  intro hc ko qL sh rz
  have pg:(k0.filter (λq=>h8 hc q=1)).card=2:=
   p0 (h8 hc) (k7▸B0.mpr ⟨hc,ko,rfl⟩)
  obtain⟨qa,qb,qs,hr⟩:=y3.mp pg;have la:qL∈({qa,qb}:A6 (G 2)):=hr▸B.mpr ⟨sh,rz⟩;simp only[B2,S]at la;rcases la with rfl|rfl;{have rk:qb∈k0:=(B.mp (hr.symm▸(by simp:qb∈({qL,qb}:A6 _)))).1;exact⟨qb,rk,qs.symm,hr⟩};{have rh:qa∈k0:=(B.mp (hr.symm▸(by simp:qa∈({qa,qL}:A6 _)))).1;exact⟨qa,rh,qs,by rw[hr,Zf]⟩}
 have km:∀{hp hl:E5 (m+2)},hp∈k5->hl∈k5->hp≠hl->hp≠-hl->∀{qa qb:G 2},h8 hp qa=1->h8 hl qa=1->h8 hp qb=1->h8 hl qb=1->qa=qb:=by intro hp hl kf k4 q6 qn qa qb qf hb1 sn hb2;obtain⟨t4,_,rc⟩:=b5 (p6 hp kf hl k4 q6 qn);exact(rc qa ⟨qf,hb1⟩).trans (rc qb ⟨sn,hb2⟩).symm
 have hn:∀(q:G 2),q∈k0->∀hp∈k5,h8 hp q=1->∃hl∈k5,hl≠hp/\hl≠-hp/\h8 hl q=1/\∀hc∈k5,h8 hc q=1->hc=hp\/hc=hl:=by
  intro q p9 hp kf r0;have pg:=rs q p9;obtain⟨qx,qu,qw,hr⟩:=y3.mp pg
  have ph:h8 hp∈({qx,qu}:A6 _):=
   hr▸B.mpr ⟨k7▸B0.mpr ⟨hp,kf,rfl⟩,r0⟩
  simp only[B2,S]at ph;have r2:∃q0∈J pu,q0≠h8 hp/\q0 q=1/\(J pu).filter (λη=>η q=1)={h8 hp,q0}:=(by rcases ph with h1|h1;{rw[<-h1]at qw hr;have sa:=B.mp (hr.symm▸(by simp:qu∈({h8 hp,qu}:A6 _)));exact⟨qu,sa.1,qw.symm,sa.2,hr⟩};{rw[<-h1]at qw hr;have s9:=B.mp (hr.symm▸(by simp:qx∈({qx,h8 hp}:A6 _)));exact⟨qx,s9.1,qw,s9.2,by rw[hr,Zf]⟩});obtain⟨q0,s4,ro,qz,s2⟩:=r2;obtain⟨hl,k4,rfl⟩:=B0.mp (k7.symm▸s4);refine⟨hl,k4,λh=>ro (by rw[h]),λh=>?_,qz,λhc ko ra=>?_⟩;{rw[h,he hp kf,B3,r0]at qz;linarith}
  . have la:h8 hc∈({h8 hp,h8 hl}:A6 _):=
     s2▸B.mpr ⟨k7▸B0.mpr ⟨hc,ko,rfl⟩,ra⟩
    simp only[B2,S]at la;exact la.imp (lp hc ko hp kf) (lp hc ko hl k4)
 have q8:({h5,-h5,h6,-h6}:A6 (E5 (m+2)))⊆k5:=(by intro hc k6;simp only[B2,S]at k6;rcases k6 with rfl|rfl|rfl|rfl;{exact hv};{exact h9 h5 hv};{exact hu};{exact h9 h6 hu});have p7:({h5,-h5,h6,-h6}:A6 (E5 (m+2))).card=4:=(by rw[Q9,Q9,Q9,Vn];{simp[(ls h6 hu).symm]};{simp only[B2,S,not_or];exact⟨λh=>kl (by rw[<-I5 h5,h]),λh=>l2 (neg_inj.mp h)⟩};{simp[(ls h5 hv).symm,l2,kl]});rcases qq with sr|s8
 .
  have l7:k5={h5,-h5,h6,-h6}:=
   (i6 q8 (by rw[p7,sr])).symm
  obtain⟨hg,kk,ks,l5⟩:=ki h5 hv q₀ k9 hk;have l1:=(l0 h5 hv q₀ hg ks.symm l5).1;have k2:h8 h5 hg=1:=(by have hm:hg∈k0.filter (λq=>h8 h5 q=1):=(by rw[l5];simp);exact(B.mp hm).2);obtain⟨hl,k4,lq,lf,kj,_⟩:=hn hg kk h5 hv k2;have qk:hl = -h6:=(by rw[l7]at k4;simp only[B2,S]at k4;rcases k4 with rfl|rfl|rfl|rfl;{exact absurd rfl lq};{exact absurd rfl lf};{exact absurd (km hv hu l2 kl k2 kj hk hj) ks};{rfl});have kg:h8 h6 hg = -1:=(by rw[qk,he h6 hu,B3]at kj;linarith);have qp:h6 (v h5)=0:=(by have h1:(V m (d (v h5))).1=q₀ + hg:=(by dsimp only[v,P8];rw[X,X,Q8];rw[l1];abel);rw[hi h6 hu (v h5),h1,B4,hj,kg];ring);obtain⟨hd,kw,l4,lm⟩:=ki h6 hu q₀ k9 hj;have ky:=(l0 h6 hu q₀ hd l4.symm lm).1;have k3:h8 h6 hd=1:=(by have hm:hd∈k0.filter (λq=>h8 h6 q=1):=(by rw[lm];simp);exact(B.mp hm).2);obtain⟨ll,kv,l8,lg,kd,_⟩:=hn hd kw h6 hu k3;have qm:ll = -h5:=(by rw[l7]at kv;simp only[B2,S]at kv;rcases kv with rfl|rfl|rfl|rfl;{exact absurd (km hv hu l2 kl kd k3 hk hj) l4};{rfl};{exact absurd rfl l8};{exact absurd rfl lg});have q7:h8 h5 hd = -1:=(by rw[qm,he h5 hv,B3]at kd;linarith);have qj:h5 (v h6)=0:=(by have h1:(V m (d (v h6))).1=q₀ + hd:=(by dsimp only[v,P8];rw[X,X,Q8];rw[ky];abel);rw[hi h5 hv (v h6),h1,B4,hk,q7];ring);exact ze h0 kc kh kr p3 lc l7 qp qj
 .
  have ql:(k5 \ ({h5,-h5,h6,-h6}:A6 _)).Nonempty:=(by rw[<-y0,Finset.card_sdiff_of_subset q8,s8,p7];omega);obtain⟨k1,lo⟩:=ql;have k8:k1∈k5:=(N1.mp lo).1;have hh:k1∉({h5,-h5,h6,-h6}:A6 _):=(N1.mp lo).2;obtain⟨hg,kk,ks,l5⟩:=ki h5 hv q₀ k9 hk;have l1:=l0 h5 hv q₀ hg ks.symm l5;have k2:h8 h5 hg=1:=(by have hm:hg∈k0.filter (λq=>h8 h5 q=1):=(by rw[l5];simp);exact(B.mp hm).2);obtain⟨hl,k4,lq,lf,kj,kn⟩:=hn hg kk h5 hv k2
  have qy:∀h7∈k5,h7∉({h5,-h5,h6,-h6}:A6 _)->k5={h5,-h5,h6,-h6,h7,-h7}:=by
   intro h7 lx lu;have s1:({h5,-h5,h6,-h6,h7,-h7}:A6 _)⊆k5:=(by intro hc k6;simp only[B2,S]at k6;rcases k6 with rfl|rfl|rfl|rfl|rfl|rfl;{exact hv};{exact h9 h5 hv};{exact hu};{exact h9 h6 hu};{exact lx};{exact h9 h7 lx});have r5 : -h7∉({h5,-h5,h6,-h6}:A6 _):=by simp only[B2,S,not_or]at lu ⊢;refine⟨λh=>lu.2.1 (by rw[<-I5 h7,h]),λh=>lu.1 (neg_inj.mp h),λh=>lu.2.2.2 (by rw[<-I5 h7,h]),λh=>lu.2.2.1 (neg_inj.mp h)⟩
   have ru:({h5,-h5,h6,-h6,h7,-h7}:A6 _).card=6:=by
    have h1:({h5,-h5,h6,-h6,h7,-h7}:A6 _)=insert h7 (insert (-h7) {h5,-h5,h6,-h6}):=by
     ext x;simp only[B2,S];constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp)
    rw[h1,Q9,Q9 r5,p7];rw[B2,not_or];exact⟨(ls h7 lx).symm,lu⟩
   exact(i6 s1 (by rw[ru,s8])).symm
  have ka:hl∉({h5,-h5,h6,-h6}:A6 _):=by
   simp only[B2,S,not_or];refine⟨lq,lf,λh=>ks (km hv hu l2 kl k2 (h▸kj) hk hj),λh=>?_⟩;have kg:h8 h6 hg = -1:=by rw[h,he h6 hu,B3]at kj;linarith
   have r8:∀hc∈({h5,-h5,h6,-h6}:A6 _),∀q∈k0,h8 hc q=1->q∈({q₀,-q₀,hg,-hg}:A6 (G 2)):=by
    have p5:q₀≠-hg:=(λhr=>by have:=C3 (h8 h5) hr;rw[hk,G4,k2]at this;linarith);have p8:hg≠-q₀:=(λhr=>by have:=C3 (h8 h5) hr;rw[k2,G4,hk]at this;linarith);intro hc ku q p9 lk
    have lv:∀ke∈k5,∀qa qb:G 2,qa∈k0->qb∈k0->qa≠qb->h8 ke qa=1->h8 ke qb=1->k0.filter (λz=>h8 ke z=1)={qa,qb}:=by
     intro ke rq qa qb rh rk qs qf hb1;have qg:({qa,qb}:A6 _)⊆k0.filter (λz=>h8 ke z=1):=by intro z hz;simp only[B2,S]at hz;rcases hz with rfl|rfl;{exact B.mpr ⟨rh,qf⟩};{exact B.mpr ⟨rk,hb1⟩}
     exact(i6 qg (by
      rw[zx qs,p0 (h8 ke) (k7▸B0.mpr ⟨ke,rq,rfl⟩)])).symm
    simp only[B2,S]at ku ⊢;rcases ku with ku|ku|ku|ku
    . rw[ku]at lk;have hm:q∈({q₀,hg}:A6 _):=l5▸B.mpr ⟨p9,lk⟩;simp only[B2,S]at hm;rcases hm with rfl|rfl <;> simp
    . rw[ku]at lk
      have hf:=lv (-h5) (h9 h5 hv) (-q₀) (-hg) (kz q₀ k9) (kz hg kk)
       (λhr=>ks (neg_inj.mp hr).symm)
       (by rw[he h5 hv,B3,G4,hk,I5])
       (by rw[he h5 hv,B3,G4,k2,I5])
      have hm:q∈({-q₀,-hg}:A6 _):=hf▸B.mpr ⟨p9,lk⟩;simp only[B2,S]at hm;rcases hm with rfl|rfl <;> simp
    . rw[ku]at lk
      have hf:=lv h6 hu q₀ (-hg) k9 (kz hg kk) p5 hj
       (by rw[G4,kg,I5])
      have hm:q∈({q₀,-hg}:A6 _):=hf▸B.mpr ⟨p9,lk⟩;simp only[B2,S]at hm;rcases hm with rfl|rfl <;> simp
    . rw[ku]at lk
      have hf:=lv (-h6) (h9 h6 hu) hg (-q₀) kk (kz q₀ k9) p8
       (by rw[he h6 hu,B3,kg,I5])
       (by rw[he h6 hu,B3,G4,hj,I5])
      have hm:q∈({hg,-q₀}:A6 _):=hf▸B.mpr ⟨p9,lk⟩;simp only[B2,S]at hm;rcases hm with rfl|rfl <;> simp
   have sl:=p0 (h8 k1) (k7▸B0.mpr ⟨k1,k8,rfl⟩);obtain⟨rn,q9⟩:=y0.mp (by omega:0<(k0.filter (λq=>h8 k1 q=1)).card);have pz:=(B.mp q9).1;have kb:=(B.mp q9).2;obtain⟨rg,pe,q1,po,q2,_⟩:=hn rn pz k1 k8 kb;have q4:=qy k1 k8 hh;have q3:rg∈({h5,-h5,h6,-h6}:A6 _):=(by rw[q4]at pe;simp only[B2,S]at pe ⊢;rcases pe with h1|h1|h1|h1|h1|h1;{left;exact h1};{right;left;exact h1};{right;right;left;exact h1};{right;right;right;exact h1};{exact absurd h1 q1};{exact absurd h1 po});have pb:=r8 rg q3 rn pz q2;simp only[B2,S]at pb;rcases pb with hq|hq|hq|hq
   . rw[hq]at kb;obtain⟨ke,_,_,_,_,ho⟩:=hn q₀ k9 h5 hv hk;have py:=ho h6 hu hj;have qe:=ho k1 k8 kb;have:ke=h6:=(py.resolve_left l2.symm).symm;subst this;rcases qe with h3|h3 <;> (rw[h3]at hh;exact hh (by simp))
   . rw[hq]at kb
     obtain⟨ke,_,_,_,_,ho⟩:=hn (-q₀) (kz q₀ k9) (-h5) (h9 h5 hv)
      (by rw[he h5 hv,B3,G4,hk,I5])
     have py:=ho (-h6) (h9 h6 hu)
      (by rw[he h6 hu,B3,G4,hj,I5])
     have qe:=ho k1 k8 kb;have:ke = -h6:=(py.resolve_left λhr=>l2 (neg_inj.mp hr).symm).symm;subst this;rcases qe with h3|h3 <;> (rw[h3]at hh;exact hh (by simp))
   . rw[hq]at kb;have:=kn k1 k8 kb;rw[h]at this;rcases this with h3|h3 <;> (rw[h3]at hh;exact hh (by simp))
   . rw[hq]at kb
     obtain⟨ke,_,_,_,_,ho⟩:=hn (-hg) (kz hg kk) (-h5) (h9 h5 hv)
      (by rw[he h5 hv,B3,G4,k2,I5])
     have py:=ho h6 hu (by rw[G4,kg,I5]);have qe:=ho k1 k8 kb;have:ke=h6:=(py.resolve_left λhr=>kl (by rw[<-I5 h5,<-hr])).symm;subst this;rcases qe with h3|h3 <;> (rw[h3]at hh;exact hh (by simp))
  let h7:=-hl;have kx:h7∈k5:=h9 hl k4;have qv:h7∈J e:=(B.mp kx).1;have kt:h7∉({h5,-h5,h6,-h6}:A6 _):=(by simp only[B2,S,not_or]at ka ⊢;refine⟨λh=>ka.2.1 (by dsimp only[h7]at h;rw[<-I5 hl,h]),λh=>ka.1 (neg_inj.mp h),λh=>ka.2.2.2 (by dsimp only[h7]at h;rw[<-I5 hl,h]),λh=>ka.2.2.1 (neg_inj.mp h)⟩);have l7:k5={h5,-h5,h6,-h6,h7,-h7}:=qy h7 kx kt;have ln:h8 h7 hg = -1:=(by dsimp only[h7];rw[he hl k4,B3,kj]);obtain⟨hd,kw,l4,lm⟩:=ki h6 hu q₀ k9 hj;have ky:=l0 h6 hu q₀ hd l4.symm lm;have k3:h8 h6 hd=1:=(by have hm:hd∈k0.filter (λq=>h8 h6 q=1):=(by rw[lm];simp);exact(B.mp hm).2);obtain⟨ll,kv,l8,lg,kd,_⟩:=hn hd kw h6 hu k3;have pa:ll≠h5:=(λh=>l4 (km hv hu l2 kl (h▸kd) k3 hk hj))
  have p1:ll≠-h5:=by
   intro h;have pt:h8 h5 (-hd)=1:=by rw[h,he h5 hv,B3]at kd;rw[G4];linarith
   have p4 : -hd=hg:=by
    have hm : -hd∈({q₀,hg}:A6 _):=l5▸B.mpr ⟨kz hd kw,pt⟩;simp only[B2,S]at hm;refine hm.resolve_left λhr=>?_
    have:=C3 (h8 h6) hr;rw[G4,k3,hj]at this;linarith
   have kg:h8 (-h6) hg=1:=(by rw[<-p4,he h6 hu,B3,G4,k3,I5]);have la:=kn (-h6) (h9 h6 hu) kg;rcases la with hr|hr;{exact kl hr.symm};{exact ka (by rw[<-hr];simp)}
  have qc:ll=h7\/ll = -h7:=(by rw[l7]at kv;simp only[B2,S]at kv;rcases kv with rfl|rfl|rfl|rfl|rfl|rfl;{exact absurd rfl pa};{exact absurd rfl p1};{exact absurd rfl l8};{exact absurd rfl lg};{exact Or.inl rfl};{exact Or.inr rfl});have lw:∀hc∈k5,∀q∈k0,|h8 hc q|≤1:=(by intro hc ko q p9;have qt:=((l3 q).mp p9).1;have h1:h8 hc q≤1:=(by rw[lh]at qt;obtain⟨_,⟨x,p2,rfl⟩,rfl⟩:=qt;rw[<-hi hc ko x];exact(A0 h0 x).mp p2 hc (B.mp ko).1);have h2 : -h8 hc q≤1:=(by rw[lh]at qt;obtain⟨_,⟨x,p2,rfl⟩,rfl⟩:=qt;have:=(A0 h0 x).mp p2 (-hc) (B.mp (h9 hc ko)).1;rw[B3,hi hc ko x]at this;exact this);exact abs_le.mpr ⟨by linarith,h1⟩)
  have ld : |h8 h7 q₀| < 1:=by
   refine G1 (lw h7 kx q₀ k9) λhr=>?_
   obtain⟨ke,_,_,_,_,ho⟩:=hn q₀ k9 h5 hv hk;have l6:ke=h6:=((ho h6 hu hj).resolve_left l2.symm).symm;subst l6;rcases eq_or_eq_neg_of_abs_eq hr with h1|h1
   . rcases ho h7 kx h1 with rfl|rfl <;> exact kt (by simp)
   {rcases ho (-h7) (h9 h7 kx) (by rw[he h7 kx,B3,h1];ring) with h2|h2;{exact kt (by rw[<-I5 h7,h2];simp)};{exact kt (by rw[<-I5 h7,h2];simp)}}
  have kq : |h8 h6 hg| < 1:=by
   refine G1 (lw h6 hu hg kk) λhr=>?_
   rcases eq_or_eq_neg_of_abs_eq hr with h1|h1;{rcases kn h6 hu h1 with h2|h2;{exact l2 h2.symm};{exact ka (by rw[<-h2];simp)}};{rcases kn (-h6) (h9 h6 hu) (by rw[he h6 hu,B3,h1];ring) with h2|h2;{exact kl h2.symm};{exact ka (by rw[<-h2];simp)}}
  have kp : |h8 h5 hd| < 1:=by
   refine G1 (lw h5 hv hd kw) λhr=>?_
   obtain⟨ke,_,_,_,_,ho⟩:=hn hd kw h6 hu k3;have l6:ke=ll:=((ho ll kv kd).resolve_left l8).symm;subst l6;rcases eq_or_eq_neg_of_abs_eq hr with h1|h1;{rcases ho h5 hv h1 with h2|h2;{exact l2 h2};{exact pa h2.symm}};{rcases ho (-h5) (h9 h5 hv) (by rw[he h5 hv,B3,h1];ring) with h2|h2;{exact kl (by rw[<-I5 h5,h2])};{exact p1 h2.symm}}
  have l9:h8 h7 hd=1:=by
   rcases qc with h3|sy;{exact h3▸kd}
   . exfalso;have s7:h8 h7 hd = -1:=by rw[sy,he h7 kx,B3]at kd;linarith
     obtain⟨a,b,pq⟩:=ji (η:=h8 h7) (p6 h5 hv h6 hu l2 kl);have rm:a+b=h8 h7 q₀:=(by have:=C3 (λf:E5 2=>f q₀) pq;simp[hk,hj]at this;linarith);have sm:a+b*h8 h6 hg = -1:=(by have:=C3 (λf:E5 2=>f hg) pq;simp[k2,ln]at this;linarith);have ri:a*h8 h5 hd+b = -1:=(by have:=C3 (λf:E5 2=>f hd) pq;simp[k3,s7]at this;linarith);rw[jt]at ld kq kp;have pc:a*(1-h8 h5 hd)=b*(1-h8 h6 hg):=by linarith
     have pd:0<1-h8 h5 hd:=(by linarith);have rp:0<1-h8 h6 hg:=(by linarith);by_cases ha:0≤ a;{have hb:0≤ b:=nonneg_of_mul_nonneg_left (pc▸S2 ha pd.le) rp;have h1:=E4 kq.1.le hb;linarith};{push Not at ha;have hb:b<0:=neg_of_mul_neg_left (pc▸mul_neg_of_neg_of_pos ha pd) rp.le;have h1:=mul_le_mul_of_nonpos_left kq.2.le hb.le;linarith}
  have rt:h5≠h7:=(λh=>kt (by rw[<-h];simp));have r6:h5≠-h7:=(λh=>kt (by rw[<-I5 h7,<-h];simp));obtain⟨α,β,lr⟩:=ji (η:=h8 h6) (p6 h5 hv h7 kx rt r6);have q5:0< α/\0< β:=(by have rm : α + β * h8 h7 q₀ = 1:=(by have:=C3 (λf:E5 2=>f q₀) lr;simp[hk,hj]at this;linarith);have ri : α * h8 h5 hd + β = 1:=(by have:=C3 (λf:E5 2=>f hd) lr;simp[k3,l9]at this;linarith);rw[jt]at ld kp;have pc : α * (1-h8 h5 hd) = β * (1-h8 h7 q₀):=(by linarith);have t1 : α * (1+h8 h5 hd) + β * (1+h8 h7 q₀)=2:=(by linarith);have pd:0<1-h8 h5 hd:=(by linarith);have rj:0<1-h8 h7 q₀:=(by linarith);have sj:0<1+h8 h5 hd:=(by linarith);have sc:0<1+h8 h7 q₀:=(by linarith);have pk:0< α:=(by by_contra qi;push Not at qi;have rd : β≤0:=nonpos_of_mul_nonpos_left (pc▸mul_nonpos_of_nonpos_of_nonneg qi pd.le) rj;have h1:=mul_nonpos_of_nonpos_of_nonneg qi sj.le;have h2:=mul_nonpos_of_nonpos_of_nonneg rd sc.le;linarith);have r4:0< β:=pos_of_mul_pos_left (pc▸I3 pk pd) rj.le;exact⟨pk,r4⟩);have pv:∀u:G (m+2),h6 u = α * h5 u + β * h7 u:=(λu=>by rw[hi h6 hu u,hi h5 hv u,hi h7 kx u,lr];simp[G9,C8,P])
  have rl:v h5+v h7=v h6:=by
   have lb:hg≠-hd:=(λhr=>by have:=C3 (h8 h5) hr;rw[k2,G4]at this;rw[jt]at kp;linarith)
   have qo:k0.filter (λq=>h8 (-h7) q=1)={hg,-hd}:=by
    have qg:({hg,-hd}:A6 _)⊆k0.filter (λq=>h8 (-h7) q=1):=by intro q hq;simp only[B2,S]at hq;rcases hq with rfl|rfl;{exact B.mpr ⟨kk,by rw[he h7 kx,B3,ln];ring⟩};{exact B.mpr ⟨kz hd kw,by rw[he h7 kx,B3,G4,l9];ring⟩}
    exact(i6 qg (by
     rw[zx lb,p0 (h8 (-h7)) (k7▸B0.mpr ⟨-h7,h9 h7 kx,rfl⟩)])).symm
   have pl:=l0 (-h7) (h9 h7 kx) hg (-hd) lb qo
   have r1:M2 (by omega) h0 kc kr (-h7) = -M2 (by omega) h0 kc kr h7:=
    jv (by omega) h0 kc kh kr qv
   have r7:(V m (d (v h5+v h7))).1=(V m (d (v h6))).1:=by
    have h1:hg=(V m (d (v h5))).1-q₀:=(by dsimp only[v,P8];rw[X,X,Q8];exact l1.1);have h2 : -hd = -(V m (d (v h7))).1-hg:=(by have:=pl.1;rw[r1,G4,G4,Prod.fst_neg,Qb]at this;dsimp only[v,P8];rw[X,X,Q8];exact this);have h3:hd=(V m (d (v h6))).1-q₀:=(by dsimp only[v,P8];rw[X,X,Q8];exact ky.1);rw[B4,B4,H3]
    have h4:(V m (d (v h6))).1-q₀ = (V m (d (v h5))).1+(V m (d (v h7))).1-q₀:=by
     calc (V m (d (v h6))).1-q₀ = hd:=h3.symm
      _ = -(-hd):=(I5 hd).symm
      _ = -(-(V m (d (v h7))).1-((V m (d (v h5))).1-q₀)):=by rw[h2,h1]
      _=(V m (d (v h5))).1+(V m (d (v h7))).1-q₀:=by abel
    have:=C3 (· + q₀) h4;simpa using this.symm
   have r9:(V m (d (v h5+v h7))).2=(V m (d (v h6))).2:=by
    let g:=I2 P' q₀;have sg:C4 P':=(e.finite_toSet.isCompact_convexHull (𝕜:=C)).image d.continuous;have s5:V9 g:=(Z3 sg q₀).isBounded;have se:g.Nonempty:=(pw q₀ k9).1.mono A8;have pf:I2 P' (-hd)=(λz=>z+(-(V m (d (v h5+v h7))).2)) '' g:=(by have sp:I2 P' hg=(λz=>(V m (d (v h5))).2-z) '' g:=(by dsimp only[v,P8];rw[X,X,i1];exact l1.2);have st:I2 P' (-hd)=(λz=>-(V m (d (v h7))).2-z) '' I2 P' hg:=(by have:=pl.2;rw[r1,G4,G4,Prod.snd_neg,Qb]at this;dsimp only[v,P8];rw[X,X,i1];exact this);rw[st,sp,Je];congr 1;funext z;rw[B4,B4,N6];abel)
    have pj:I2 P' (-hd)=(λz=>z+(-(V m (d (v h6))).2)) '' g:=by
     have sx:I2 P' hd=(λz=>(V m (d (v h6))).2-z) '' g:=by dsimp only[v,P8];rw[X,X,i1];exact ky.2
     have ps:I2 P' (-hd)=(λz=>-z) '' I2 P' hd:=by
      ext z;simp only[I2,P',D1,C7];constructor
      . rintro⟨x,p2,hx⟩;refine⟨-z,⟨-x,(kc x).mp p2,?_⟩,I5 z⟩;rw[G4,hx,<-G4];congr 1;ext <;> simp
      {rintro⟨w,⟨x,p2,hx⟩,rfl⟩;refine⟨-x,(kc x).mp p2,?_⟩;rw[G4,hx,<-G4];congr 1}
     rw[ps,sx,Je];congr 1;funext z;abel
    exact neg_inj.mp (x8 s5 se (pf.symm.trans pj))
   exact d.injective ((V m).injective (E0 r7 r9))
  have t2:p-v h5∈l:=(K0 h0 kc kr pn p3 qr).1;have t0:p-v h6∈l:=(K0 h0 kc kr pm p3 rx).1;have sv:D2 e (p-v h5)=j:=(by rw[P1 h0 kc kh kr p3 rb,px]);have sw:D2 e (p-v h6)=j:=(by rw[P1 h0 kc kh kr p3 rf,px]);have ly:(V m (d (p-v h5))).1 = -hg:=(by have h1:hg=(V m (d (v h5))).1-q₀:=(by dsimp only[v,P8];rw[X,X,Q8];exact l1.1);rw[E7,E7,vy,h1];dsimp only[q₀];abel);have lz:(V m (d (p-v h6))).1 = -hd:=(by have h2:hd=(V m (d (v h6))).1-q₀:=(by dsimp only[v,P8];rw[X,X,Q8];exact ky.1);rw[E7,E7,vy,h2];dsimp only[q₀];abel)
  have s3:N e (p-v h5)={-h5,h7}:=by
   ext hc;simp only[B2,S];constructor
   . intro k6;have hB:=li _ sv k6;have ry:=(Q.mp k6).2;rw[hi hc hB (p-v h5),ly,G4]at ry;have pp:h8 (-hc) hg=1:=by rw[he hc hB,B3];linarith
     rcases kn (-hc) (h9 hc hB) pp with h|h;{left;rw[<-I5 hc,h]};{right;dsimp only[h7];rw[<-I5 hc,h]}
   . rintro (rfl|rfl)
     . exact Q.mpr ⟨F9 kh pn,by
        rw[hi (-h5) (h9 h5 hv),ly,he h5 hv,B3,G4,k2];ring⟩
     . exact Q.mpr ⟨qv,by
        rw[hi h7 kx,ly,G4,ln];ring⟩
  have s0:N e (p-v h6)={-h6,-h7}:=by
   ext hc;simp only[B2,S];constructor
   . intro k6;have hB:=li _ sw k6;have ry:=(Q.mp k6).2;rw[hi hc hB (p-v h6),lz,G4]at ry;have pp:h8 (-hc) hd=1:=by rw[he hc hB,B3];linarith
     obtain⟨ke,_,_,_,_,ho⟩:=hn hd kw h6 hu k3;have l6:ke=h7:=((ho h7 kx l9).resolve_left (λh=>kt (by rw[<-h];simp))).symm;subst l6;rcases ho (-hc) (h9 hc hB) pp with h|h;{left;rw[<-I5 hc,h]};{right;rw[<-I5 hc,h]}
   . rintro (rfl|rfl)
     . exact Q.mpr ⟨F9 kh pm,by
        rw[hi (-h6) (h9 h6 hu),lz,he h6 hu,B3,G4,k3];ring⟩
     . exact Q.mpr ⟨F9 kh qv,by
        rw[hi (-h7) (h9 h7 kx),lz,he h7 kx,B3,G4,l9];ring⟩
  exact zj h0 kc kh kr p3 qv lc s3 s0 q5 pv rl
open Classical in
private lemma zr {m:D5}{d:A6 (G (m+2))}{e:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(n:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(hc:∀v∈d,-v∈d)(h5:I7 (H C (d:A5 (G (m+2)))) e){p:G (m+2)}(he:p∈H C (d:A5 (G (m+2))))(kd:m+2-F0 C (D2 d p)≤2):∃f:A6 (G (m+2)),J9 h0 n h5 p f:=by
 have hz:(N d p).card≤2:=by
  by_contra k6;push Not at k6
  obtain⟨l,h1,h4,h2,h9,h3,hv,ke,k8⟩:∃l∈N d p,∃h4∈N d p,∃h9∈N d p,l≠h4/\l≠h9/\h4≠h9:=by
   obtain⟨l,h1⟩:=y0.mp (by omega:0<(N d p).card);have kc:2≤((N d p).erase l).card:=(by rw[Zy h1];omega);obtain⟨h4,h2'⟩:=y0.mp (by omega:0<((N d p).erase l).card);have kf:1≤(((N d p).erase l).erase h4).card:=(by rw[Zy h2'];omega);obtain⟨h9,h3'⟩:=y0.mp (by omega:0<(((N d p).erase l).erase h4).card);exact⟨l,h1,h4,V1 h2',h9,V1 (V1 h3'),(Z5 h2').symm,(Z5 (V1 h3')).symm,(Z5 h3').symm⟩
  have kh:=z0 h0 he h1 h2 h3 hv ke k8;have k7:F0 C (D2 d p)≤ m+2:=(by simpa[C9]using zs (D2 d p));omega
 interval_cases hcard:(N d p).card
 .
  have hq:N d p=∅:=Vw.mp hcard;refine⟨{0},by simp,?_,?_,?_,?_,?_⟩;{intro μ o;rw[S.mp o];exact O4 _};{intro μ o;rw[S.mp o,N0];exact he};{intro u;exact⟨0,by simp,λg hf=>by rw[N0,hq]at hf;exact absurd hf (L8 _)⟩};{intro μ o kb hi hk;exact absurd ((S.mp o).trans (S.mp hi).symm) hk};{intro μ o g hf;rw[S.mp o,N0,hq]at hf;exact absurd hf (L8 _)}
 .
  obtain⟨g,hb⟩:=Qp.mp hcard;have hh:g∈N d p:=by rw[hb];simp
  have h7:g∈J d:=(Q.mp hh).1;have hg:g p=1:=(Q.mp hh).2;have k9:D2 d p=U g:=(by ext x;rw[I8,hb];simp[O2]);have k3:=(K0 h0 n h5 h7 he hg).1;have k4:D2 d (p-P8 h0 n h5 g)=U g:=by rw[P1 h0 n hc h5 he hh,k9]
  have hd:N d (p-P8 h0 n h5 g)={-g}:=by
   ext h8;simp only[S];constructor
   . intro j;by_contra ho;have hr:=(Q.mp j).1;have hp:=(Q.mp j).2;have hl:h8≠g:=(λh=>by rw[h,E7,hg,vu h0 n h5 h7]at hp;linarith);have k1:=K9 (by omega) h0 hc hr h7 hl ho
     have hn:U g≤ U h8:=λw hw=>
      (I8.mp (k4.symm▸hw)) h8 j
     obtain⟨h6,hj⟩:∃h6:G (m+2),g h6≠0:=by
      by_contra hx;push Not at hx;exact F2 (by omega) (F3.mp h7) (R6 hx)
     let c:=h8 h6/g h6
     have k5:(1:C)•h8+(-c)•g=0:=R6 λx=>by
      have k2:x-(g x/g h6)•h6∈U g:=(by rw[O2,E7,X,P,N2 _ hj,T4]);have h0':h8 (x-(g x/g h6)•h6)=0:=hn k2;rw[E7,X,P]at h0';simp only[G9,C8,P,x5,M5];dsimp only[c];field_simp[hj]at h0' ⊢;linarith
     exact a4 (k1 1 (-c) k5).1
   {rintro rfl;exact Q.mpr ⟨F9 hc h7,(K0 h0 n h5 h7 he hg).2⟩}
  refine⟨{0,P8 h0 n h5 g},by simp,?_,?_,?_,?_,?_⟩;{intro μ o;simp only[B2,S]at o;rcases o with rfl|rfl;{exact O4 _};{exact P0 h0 n h5 h7}};{intro μ o;simp only[B2,S]at o;rcases o with rfl|rfl;{simpa using he};{exact k3}};{intro u;rcases y7 (g u) 0 with ka|kg;{refine⟨0,by simp,λh8 j=>?_⟩;rw[N0,hb,S]at j;subst j;exact ka};{refine⟨P8 h0 n h5 g,by simp,λh8 j=>?_⟩;rw[hd,S]at j;subst j;rw[B3];linarith}}
  . intro μ o kb hi hk;rw[D7];intro u hu k0;simp only[B2,S]at o hi;rcases o with rfl|rfl <;> rcases hi with rfl|rfl
    {exact hk rfl};{have h1:=hu g (by rw[N0,hb];simp);have h2:=k0 (-g) (by rw[hd];simp);rw[B3]at h2;linarith};{have h1:=hu (-g) (by rw[hd];simp);have h2:=k0 g (by rw[N0,hb];simp);rw[B3]at h1;linarith};{exact hk rfl}
  {intro μ o h8 j;simp only[B2,S]at o ⊢;rcases o with rfl|rfl;{rw[N0,hb,S]at j;subst j;simp};{rw[hd,S]at j;subst j;left;rw[zd h0 n hc h5 h7];abel}}
 .
  obtain⟨l,h4,hv,hb⟩:=y3.mp hcard;exact jd h0 n hc h5 he hv hb
private def T2 {n:D5} {α : Type*}
    (f : α->G n->Prop) (d : α->G n->A6 α)
    (e:C->G n) (g:C->A6 α):Prop:=
  (∀t∈D8 (0:C) 1,∃m,f m (e t)/\g t=d m (e t)) /\
  (∀t∈D8 (0:C) 1,∃j:C,0< j /\
    ∀s∈D8 (0:C) 1,|s-t| < j->∃l∈g t,f l (e s)/\g s=d l (e s))
private lemma b7 {n:D5}{α : Type*}{m : α->G n->Prop}[∀x,DecidablePred (λν=>m ν x)]{h5 : α->G n->A6 α}{r:C}(hr:0< r)(l5:∀μ x,m μ x->μ∈h5 μ x/\∀ν∈h5 μ x,m ν x)(hw:∀μ x,m μ x->∃f:A6 α,h5 μ x=f.filter (λν=>m ν x)/\(∀y∈A7 x r,∃ν∈f,m ν y)/\(∀y∈A7 x r,∀ν∈f,m ν y->h5 ν y=f.filter (λσ=>m σ y))){o:C->G n}(lc:L2 o){l j:C->A6 α}(h1:T2 m h5 o l)(h2:T2 m h5 o j)(l1:l 0=j 0):∀t∈D8 (0:C) 1,l t=j t:=by
 have hp:∀t∈D8 (0:C) 1,∃δ : C,0< δ/\∀s∈D8 (0:C) 1,|s-t| < δ->(l t=j t↔l s=j s):=by
  intro t ht;obtain⟨kn,kb,hk⟩:=h1.1 t ht;obtain⟨kp,ka,hc⟩:=h2.1 t ht;obtain⟨hx,hv,_,hf⟩:=hw kn (o t) kb;obtain⟨h6,hi,_,h3⟩:=hw kp (o t) ka;obtain⟨k6,kh,k4⟩:=h1.2 t ht;obtain⟨k8,kf,k5⟩:=h2.2 t ht;obtain⟨ky,l3,ke⟩:=zv.mp lc t r hr;refine⟨min ky (min k6 k8),O9 l3 (O9 kh kf),λs hs kg=>?_⟩;have ku : |s-t| < ky:=D9 kg (E2 _ _);have kr : |s-t| < k6:=D9 kg ((D6 _ _).trans (E2 _ _));have kv : |s-t| < k8:=D9 kg ((D6 _ _).trans (D6 _ _))
  have h4:o s∈A7 (o t) r:=
   A4.mpr (ke s (by simpa[b2]using ku))
  obtain⟨g,hu,he,hd⟩:=k4 s hs kr;obtain⟨hq,kq,kc,kd⟩:=k5 s hs kv;have hb:g∈hx.filter (λσ=>m σ (o t)):=by rwa[<-hv,<-hk]
  have hl:hq∈h6.filter (λσ=>m σ (o t)):=(by rwa[<-hi,<-hc]);have h9:g∈hx:=(B.mp hb).1;have hn:hq∈h6:=(B.mp hl).1;have kw:l s=hx.filter (λσ=>m σ (o s)):=hd.trans (hf (o s) h4 g h9 he);have h8:j s=h6.filter (λσ=>m σ (o s)):=kd.trans (h3 (o s) h4 hq hn kc);constructor
  . intro kj;have kt:g∈j t:=kj▸hu;have ho:g∈h6.filter (λσ=>m σ (o t)):=by rwa[<-hi,<-hc]
    have h0:g∈h6:=(B.mp ho).1;rw[h8,<-h3 (o s) h4 g h0 he,<-hd]
  . intro kl;have h7:g∈l s:=hd▸(l5 g (o s) he).1;have k2:g∈j s:=kl▸h7;have hj:g∈h6.filter (λσ=>m σ (o s)):=by rwa[<-h8]
    have h0:g∈h6:=(B.mp hj).1;have hh:m g (o t):=(B.mp hb).2;have ko:h5 g (o t)=l t:=(by rw[hf (o t) (G8 hr) g h9 hh,<-hv,<-hk]);have km:h5 g (o t)=j t:=(by rw[h3 (o t) (G8 hr) g h0 hh,<-hi,<-hc]);exact ko.symm.trans km
 choose ki w hg using λ(t:D8 (0:C) 1)=>hp t.1 t.2
 let d:A5 C:=⋃(t:D8 (0:C) 1) (_:l t.1=j t.1),A7 t.1 (ki t);let e:A5 C:=⋃(t:D8 (0:C) 1) (_:l t.1≠j t.1),A7 t.1 (ki t);have l6:T1 d:=Qy λ_=>Qy λ_=>R9
 have l4:T1 e:=Qy λ_=>Qy λ_=>R9
 have k9:D8 (0:C) 1⊆d∪e:=(λs hs=>by by_cases kx:l s=j s;{exact Or.inl (Y1.mpr ⟨⟨s,hs⟩,Y1.mpr ⟨kx,G8 (w ⟨s,hs⟩)⟩⟩)};{exact Or.inr (Y1.mpr ⟨⟨s,hs⟩,Y1.mpr ⟨kx,G8 (w ⟨s,hs⟩)⟩⟩)})
 have k0:(D8 (0:C) 1∩(d∩e))=∅:=by
  ext s;simp only[Set.mem_inter_iff,Set.mem_empty_iff_false,iff_false];rintro⟨hs,l9,l7⟩;obtain⟨l0,h1'⟩:=Y1.mp l9;obtain⟨k1,ks⟩:=Y1.mp h1';obtain⟨kz,h2'⟩:=Y1.mp l7;obtain⟨hz,kk⟩:=Y1.mp h2';have la:l s=j s:=(hg l0 s hs (by simpa[A4,b2]using ks)).mp k1;have lb:l s≠j s:=λh=>hz ((hg kz s hs (by simpa[A4,b2]using kk)).mpr h)
  exact lb la
 have l8:(0:C)∈D8 (0:C) 1∩d:=
  ⟨⟨a5 0,K2⟩,Y1.mpr ⟨⟨0,a5 0,K2⟩,Y1.mpr ⟨l1,G8 (w ⟨0,a5 0,K2⟩)⟩⟩⟩
 have k3:¬(D8 (0:C) 1∩e).Nonempty:=(λl2=>by have k7:=isPreconnected_Icc (a:=(0:C)) (b:=1) d e l6 l4 k9 ⟨0,l8⟩ l2;rw[k0]at k7;exact k7.ne_empty rfl);intro t ht;by_contra k7;exact k3 ⟨t,ht,Y1.mpr ⟨⟨t,ht⟩,Y1.mpr ⟨k7,G8 (w ⟨t,ht⟩)⟩⟩⟩
private lemma g2 {n:D5}{α : Type*}{f : α->G n->Prop}[∀x,DecidablePred (λν=>f ν x)]{h1 : α->G n->A6 α}{r:C}(h6:∀μ x,f μ x->∃δ : C,0< δ/\∀y∈A7 x δ,∃ν∈h1 μ x,f ν y){x:G n}{d:A6 α}(o:∀y∈A7 x r,∃ν∈d,f ν y)(j:∀y∈A7 x r,∀ν∈d,f ν y->h1 ν y=d.filter (λσ=>f σ y)){g:C->G n}(hd:L2 g)(e:∀t∈D8 (0:C) 1,g t∈A7 x r):T2 f h1 g (λt=>d.filter (λν=>f ν (g t))):=by
 refine⟨λt ht=>?_,λt ht=>?_⟩;{obtain⟨ν,h0,l⟩:=o (g t) (e t ht);exact⟨ν,l,(j (g t) (e t ht) ν h0 l).symm⟩}
 . obtain⟨ν,h0,l⟩:=o (g t) (e t ht);obtain⟨w,h3,h8⟩:=h6 ν (g t) l;obtain⟨δ,h5,h7⟩:=zv.mp hd t w h3;refine⟨δ,h5,λs hs hc=>?_⟩
   have h2:g s∈A7 (g t) w:=
    A4.mpr (h7 s (by simpa[b2]using hc))
   obtain⟨σ,h9,h4⟩:=h8 (g s) h2
   have m : σ∈d.filter (λτ=>f τ (g t)):=
    (j (g t) (e t ht) ν h0 l)▸h9
   have hb : σ∈d:=(B.mp m).1;exact⟨σ,m,h4,(j (g s) (e s hs) σ hb h4).symm⟩
open Classical in
private lemma jw {n:D5} {α : Type*}
    {hi : α->G n->Prop} {hg : α->G n->A6 α}
    {a b:G n} {c:C} (g:0< c) (hp:c<1)
    {o h4:C->A6 α}
    (h1:T2 hi hg (λt=>(1-t)•a+t•((1-c)•a+c•b)) o)
    (h2:T2 hi hg (λt=>(1-t)•((1-c)•a+c•b)+t•b) h4)
    (hl:o 1=h4 0) :
    let m:=λt:C=>if t≤ c then o (t/c) else h4 ((t-c)/(1-c))
    T2 hi hg (λt=>(1-t)•a+t•b) m/\m 0=o 0/\m 1=h4 1:=by
 intro m;have h8:∀t:C,(1-t/c)•a+(t/c)•((1-c)•a+c•b)=(1-t)•a+t•b:=(λt=>by rw[d4,F8,F8,<-g6,<-o5];congr 1;{congr 1;field_simp[g.ne'];ring};{congr 1;exact N2 t g.ne'});have h7:∀t:C,(1-(t-c)/(1-c))•((1-c)•a+c•b)+((t-c)/(1-c))•b=(1-t)•a+t•b:=(λt=>by have hq:1-c≠0:=(by linarith);rw[d4,F8,F8,g6,<-o5];congr 1;{congr 1;field_simp[hq];ring};{congr 1;field_simp[hq];ring});have hk:m c=o 1:=(by dsimp only[m];rw[d5 (a5 c),d3 g.ne']);have hv:m 0=o 0:=(by dsimp only[m];rw[d5 g.le,zero_div]);have hr:m 1=h4 1:=(by dsimp only[m];rw[a6 (not_le.mpr hp),d3 (by linarith:1-c≠0)]);have d:0<1-c:=sub_pos.mpr hp;refine⟨⟨λt ht=>?_,λt ht=>?_⟩,hv,hr⟩
 . by_cases hh:t≤ c;{have hu:t/c∈D8 (0:C) 1:=⟨O0 ht.1 g.le,(Y3 g).mpr hh⟩;obtain⟨μ,h3,h0⟩:=h1.1 (t/c) hu;dsimp only at h3 h0;rw[h8 t]at h3 h0;exact⟨μ,h3,by dsimp only[m];rw[d5 hh];exact h0⟩}
   . push Not at hh
     have hu:(t-c)/(1-c)∈D8 (0:C) 1:=
      ⟨O0 (by linarith) d.le,(Y3 d).mpr (by linarith[ht.2])⟩
     obtain⟨μ,h3,h0⟩:=h2.1 ((t-c)/(1-c)) hu;dsimp only at h3 h0;rw[h7 t]at h3 h0;exact⟨μ,h3,by dsimp only[m];rw[a6 (not_le.mpr hh)];exact h0⟩
 . rcases Qx t c with hn|hw|ho;{have hu:t/c∈D8 (0:C) 1:=⟨O0 ht.1 g.le,(Y3 g).mpr hn.le⟩;obtain⟨h5,he,hd⟩:=h1.2 (t/c) hu;refine⟨min (c-t) (c*h5),O9 (sub_pos.mpr hn) (I3 g he),λs hs h9=>?_⟩;have w:s≤ c:=(by have:=D9 h9 (E2 _ _);rw[jt]at this;linarith);have hb:s/c∈D8 (0:C) 1:=⟨O0 hs.1 g.le,(Y3 g).mpr w⟩;have l : |s/c-t/c| < h5:=(by rw[<-sub_div,Vt,Q0 g,J2 g];have:=D9 h9 (D6 _ _);linarith);obtain⟨ν,j,f,e⟩:=hd (s/c) hb l;dsimp only at f e;rw[h8 s]at f e;exact⟨ν,by dsimp only[m];rw[d5 hn.le];exact j,f,by dsimp only[m];rw[d5 w];exact e⟩}
   . subst t;obtain⟨h5,he,hd⟩:=h1.2 1 ⟨K2,a5 1⟩;obtain⟨h6,hc,hf⟩:=h2.2 0 ⟨a5 0,K2⟩;refine⟨min (c*h5) ((1-c)*h6),O9 (I3 g he) (I3 d hc),λs hs h9=>?_⟩;by_cases w:s≤ c;{have hb:s/c∈D8 (0:C) 1:=⟨O0 hs.1 g.le,(Y3 g).mpr w⟩;have l : |s/c-1| < h5:=(by have hj:s/c-1=(s-c)/c:=(by field_simp[g.ne']);rw[hj,Vt,Q0 g,J2 g];have:=D9 h9 (E2 _ _);linarith);obtain⟨ν,j,f,e⟩:=hd (s/c) hb l;dsimp only at f e;rw[h8 s]at f e;exact⟨ν,hk.symm▸j,f,by dsimp only[m];rw[d5 w];exact e⟩}
     . push Not at w
       have hb:(s-c)/(1-c)∈D8 (0:C) 1:=
        ⟨O0 (sub_nonneg.mpr w.le) d.le,(Y3 d).mpr (xt hs.2 c)⟩
       have l : |(s-c)/(1-c)-0| < h6:=(by rw[N0,Vt,Q0 d,J2 d];have:=D9 h9 (D6 _ _);linarith);obtain⟨ν,j,f,e⟩:=hf ((s-c)/(1-c)) hb l;dsimp only at f e;rw[h7 s]at f e;exact⟨ν,(hk.trans hl).symm▸j,f,by dsimp only[m];rw[a6 (not_le.mpr w)];exact e⟩
   . have hu:(t-c)/(1-c)∈D8 (0:C) 1:=
      ⟨O0 (by linarith) d.le,(Y3 d).mpr (by linarith[ht.2])⟩
     obtain⟨h6,hc,hf⟩:=h2.2 ((t-c)/(1-c)) hu;refine⟨min (t-c) ((1-c)*h6),O9 (sub_pos.mpr ho) (I3 d hc),λs hs h9=>?_⟩;have w:c< s:=by have:=D9 h9 (E2 _ _);rw[jt]at this;linarith
     have hb:(s-c)/(1-c)∈D8 (0:C) 1:=
      ⟨O0 (by linarith) d.le,(Y3 d).mpr (by linarith[hs.2])⟩
     have l : |(s-c)/(1-c)-(t-c)/(1-c)| < h6:=(by have hj:(s-c)/(1-c)-(t-c)/(1-c)=(s-t)/(1-c):=(by ring);rw[hj,Vt,Q0 d,J2 d];have:=D9 h9 (D6 _ _);linarith);obtain⟨ν,j,f,e⟩:=hf ((s-c)/(1-c)) hb l;dsimp only at f e;rw[h7 s]at f e;exact⟨ν,by dsimp only[m];rw[a6 (not_le.mpr ho)];exact j,f,by dsimp only[m];rw[a6 (not_le.mpr w)];exact e⟩
private lemma jx {n:D5}{α : Type*}{f : α->G n->Prop}[∀x,DecidablePred (λν=>f ν x)]{l : α->G n->A6 α}{r:C}(hr:0< r)(h6:∀μ x,f μ x->∃e:A6 α,l μ x=e.filter (λν=>f ν x)/\(∀y∈A7 x r,∃ν∈e,f ν y)/\(∀y∈A7 x r,∀ν∈e,f ν y->l ν y=e.filter (λσ=>f σ y)))(h9:∀μ x,f μ x->∃δ : C,0< δ/\∀y∈A7 x δ,∃ν∈l μ x,f ν y)(a b:G n){μ : α}(h7:f μ a):∃Ψ : C->A6 α,T2 f l (λt=>(1-t)•a+t•b) Ψ/\Ψ 0=l μ a:=by
 have hn:∀d:D5,∀(a b:G n) (μ : α),f μ a->‖b-a‖<((d:C)+1)*r->∃Ψ : C->A6 α,T2 f l (λt=>(1-t)•a+t•b) Ψ/\Ψ 0=l μ a:=by
  intro d
  induction d with
  | zero=>
   intro a b μ h7 g;obtain⟨e,hv,h4,w⟩:=h6 μ a h7
   have hj:L2 (λt:C=>(1-t)•a+t•b):=
    ((continuous_const.sub D3).smul A9).add
     (continuous_id.smul A9)
   have hi:∀t∈D8 (0:C) 1,(1-t)•a+t•b∈A7 a r:=by
    intro t ht;rw[A4,B9];have o:(1-t)•a+t•b-a=t•(b-a):=(by rw[Zc,H4,y6];abel);rw[o,C5,W ht.1];have hz:‖b-a‖< r:=by simpa using g
    nlinarith[ht.2,B8 (b-a)]
   refine⟨λt=>e.filter (λν=>f ν ((1-t)•a+t•b)),g2 h9 h4 w hj hi,?_⟩;simp[hv]
  | succ d ih=>
   intro a b μ h7 g;let c:C:=((d:C)+1)/((d:C)+2);have hg:0< c:=M3 (by positivity) (by positivity);have ho:c<1:=(n4 (by positivity)).mpr (by linarith);let m:=(1-c)•a+c•b;have hp:‖m-a‖<((d:C)+1)*r:=(by have o:m-a=c•(b-a):=(by dsimp only[m];rw[Zc,H4,y6];abel);rw[o,C5,W hg.le];have h1:c*‖b-a‖< c*(((d:C)+2)*r):=(by have:((d+1:D5):C)+1=(d:C)+2:=(by push_cast;ring);rw[this]at g;exact Z6 g hg);have h2:c*(((d:C)+2)*r)=((d:C)+1)*r:=(by dsimp only[c];field_simp[show (d:C)+2≠0 by positivity]);linarith);have hx:‖b-m‖< r:=(by have o:b-m=(1-c)•(b-a):=(by dsimp only[m];module);rw[o,C5,W (by linarith)];have hw:1-c=1/((d:C)+2):=(by dsimp only[c];field_simp[show (d:C)+2≠0 by positivity];ring);rw[hw,Kz,W4 (by positivity)];have:((d+1:D5):C)+1=(d:C)+2:=(by push_cast;ring);rw[this]at g;linarith);obtain⟨hh,j,hb⟩:=ih a m μ h7 hp;obtain⟨hq,h5,h3⟩:=j.1 1 ⟨K2,a5 1⟩;have hk:(1-(1:C))•a+(1:C)•m=m:=by simp
   dsimp only at h5 h3;rw[hk]at h5 h3;obtain⟨e,hu,h4,w⟩:=h6 hq m h5
   have hf:L2 (λt:C=>(1-t)•m+t•b):=
    ((continuous_const.sub D3).smul A9).add
     (continuous_id.smul A9)
   have hd:∀t∈D8 (0:C) 1,(1-t)•m+t•b∈A7 m r:=by
    intro t ht;rw[A4,B9];have o:(1-t)•m+t•b-m=t•(b-m):=by rw[Zc,H4,y6];abel
    rw[o,C5,W ht.1];nlinarith[ht.2,B8 (b-m)]
   let hc:=(λt:C=>e.filter (λν=>f ν ((1-t)•m+t•b)));have h0:=g2 h9 h4 w hf hd;have he:hh 1=hc 0:=(by dsimp only[hc];rw[h3,hu];simp);obtain⟨h8,hl,_⟩:=jw hg ho j h0 he;exact⟨_,h8,hl.trans hb⟩
 obtain⟨d,hN⟩:=xd (‖b-a‖/r);have g:‖b-a‖<((d:C)+1)*r:=(by have h1:‖b-a‖<(d:C)*r:=(J2 hr).mp hN;linarith);exact hn d a b μ h7 g
private lemma e9 {n:D5}{α : Type*}{w : α->G n->Prop}[∀x,DecidablePred (λν=>w ν x)]{h6 : α->G n->A6 α}{r:C}(hr:0< r)(ly:∀μ x,w μ x->μ∈h6 μ x/\∀ν∈h6 μ x,w ν x)(hn:∀μ x,w μ x->∃f:A6 α,h6 μ x=f.filter (λν=>w ν x)/\(∀y∈A7 x r,∃ν∈f,w ν y)/\(∀y∈A7 x r,∀ν∈f,w ν y->h6 ν y=f.filter (λσ=>w σ y)))(hz:∀μ x,w μ x->∃δ : C,0< δ/\∀y∈A7 x δ,∃ν∈h6 μ x,w ν y){hb:G n}{hf : α}(l3:w hf hb):∃Φ : G n->A6 α,Φ hb=h6 hf hb/\(∀x:G n,∃μ,w μ x/\Φ x=h6 μ x)/\(∀a b:G n,T2 w h6 (λt=>(1-t)•a+t•b) (λt=>Φ ((1-t)•a+t•b)))/\(∀x:G n,∀f:A6 α,(∀y∈A7 x r,∃ν∈f,w ν y)->(∀y∈A7 x r,∀ν∈f,w ν y->h6 ν y=f.filter (λσ=>w σ y))->Φ x=f.filter (λν=>w ν x)->∀y∈A7 x r,Φ y=f.filter (λν=>w ν y)):=by
 let o:G n->A6 α->Prop:=(λx e=>∃μ,w μ x/\e=h6 μ x)
 let trans:G n->G n->A6 α->A6 α:=λa b e=>
  @dite _ (o a e) (Classical.propDecidable _)
   (λh=>(jx hr hn hz a b h.choose_spec.1).choose 1)
   (λ_=>∅)
 have hd:∀a b e,o a e->∃Ψ,T2 w h6 (λt=>(1-t)•a+t•b) Ψ/\Ψ 0=e/\Ψ 1=trans a b e:=by intro a b e hG;dsimp only[trans];rw[x6 hG];have hq:=(jx hr hn hz a b hG.choose_spec.1).choose_spec;exact⟨_,hq.1,hq.2.trans hG.choose_spec.2.symm,rfl⟩
 have hl:∀a b e Ψ,T2 w h6 (λt=>(1-t)•a+t•b) Ψ->Ψ 0=e->Ψ 1=trans a b e:=by
  intro a b e Ψ ho k5
  have hG:o a e:=by
   obtain⟨μ,h9,he⟩:=ho.1 0 ⟨a5 0,K2⟩;have h0:(1-(0:C))•a+(0:C)•b=a:=by simp
   dsimp only at h9 he;rw[h0]at h9 he;exact⟨μ,h9,k5.symm.trans he⟩
  obtain⟨p8,lp,lf,li⟩:=hd a b e hG
  have kf:L2 (λt:C=>(1-t)•a+t•b):=
   ((continuous_const.sub D3).smul A9).add
    (continuous_id.smul A9)
  have p1:=b7 hr ly hn kf ho lp (k5.trans lf.symm) 1 ⟨K2,a5 1⟩;exact p1.trans li
 have l:∀a b e,o a e->o b (trans a b e):=by
  intro a b e hG;obtain⟨Ψ,ho,_,kn⟩:=hd a b e hG;obtain⟨μ,h9,he⟩:=ho.1 1 ⟨K2,a5 1⟩;have h1:(1-(1:C))•a+(1:C)•b=b:=by simp
  dsimp only at h9 he;rw[h1]at h9 he;exact⟨μ,h9,kn.symm.trans he⟩
 have h4:∀a e,o a e->trans a a e=e:=by
  intro a e hG;obtain⟨μ,h9,rfl⟩:=hG;obtain⟨f,ll,h8,h7⟩:=hn μ a h9
  have kl:L2 (λt:C=>(1-t)•a+t•a):=
   ((continuous_const.sub D3).smul A9).add (continuous_id.smul A9)
  have ho:=g2 hz h8 h7 kl
   (λt _=>by
    rw[show (1-t)•a+t•a=a from by rw[<-o5,jl,H4]];exact G8 hr)
  have h1:=hl a a (h6 μ a) _ ho (by simp[ll]);simpa[ll]using h1.symm
 have hh:∀a b e (c:C),0< c->c<1->o a e->
  let m:=(1-c)•a+c•b
  trans m b (trans a m e)=trans a b e:=by
  intro a b e c lx p0 hG m;obtain⟨p5,l8,ky,kr⟩:=hd a m e hG;obtain⟨p6,l7,kt,kz⟩:=hd m b (trans a m e) (l a m e hG);obtain⟨lr,lb,lg⟩:=jw lx p0 l8 l7 (kr.trans kt.symm);have:=hl a b e _ lr (lb.trans ky);exact kz.symm.trans (lg.symm.trans this)
 have h5:∀(p u v:G n) (f:A6 α),u∈A7 p r->v∈A7 p r->(∀y∈A7 p r,∃ν∈f,w ν y)->(∀y∈A7 p r,∀ν∈f,w ν y->h6 ν y=f.filter (λσ=>w σ y))->trans u v (f.filter (λν=>w ν u))=f.filter (λν=>w ν v):=by
  intro p u v f hu hv h8 h7
  have kf:L2 (λt:C=>(1-t)•u+t•v):=
   ((continuous_const.sub D3).smul A9).add
    (continuous_id.smul A9)
  have kk:∀t∈D8 (0:C) 1,(1-t)•u+t•v∈A7 p r:=λt ht=>
   (convex_ball p r) hu hv (by linarith[ht.2]) ht.1 (by ring)
  have ho:=g2 hz h8 h7 kf kk;have h1:=hl u v (f.filter (λν=>w ν u)) _ ho (by simp);simpa using h1.symm
 have lu:∀a b c e,o a e->trans b c (trans a b e)=trans a c e:=by
  intro a b c e hG;obtain⟨M0,lz⟩:=xd ((‖b-a‖+‖c-a‖)/r);let d:D5:=M0+1;have lw:‖b-a‖+‖c-a‖<(d:C)*r:=(by have h1:‖b-a‖+‖c-a‖<(M0:C)*r:=(J2 hr).mp lz;have h2:(d:C)=(M0:C)+1:=(by dsimp only[d];push_cast;ring);nlinarith[hr]);have hg:(0:C)<(d:C):=by dsimp only[d];positivity
  let p:D5->D5->G n:=λi j=>
   a+((i:C)/(d:C))•(b-a)+((j:C)/(d:C))•(c-a)
  let g:D5->D5->A6 α:=(λi j=>trans (p i 0) (p i j) (trans a (p i 0) e));have l6:p 0 0=a:=(by simp[p]);have ke:p d 0=b:=(by dsimp only[p];rw[d3 hg.ne'];simp);have l9:p 0 d=c:=by dsimp only[p];rw[d3 hg.ne'];simp
  have k3:∀i j,o (p i j) (g i j):=λi j=>
   l _ _ _ (l _ _ _ hG)
  have hw:∀i j,p (i+1) j∈A7 (p i j) r/\p i (j+1)∈A7 (p i j) r/\p (i+1) (j+1)∈A7 (p i j) r:=by
   intro i j
   have kb:∀k,p (i+1) k-p i k=((1:C)/(d:C))•(b-a):=λk=>by
    dsimp only[p];have h1:(((i+1:D5):C)/(d:C))-((i:C)/(d:C))=1/(d:C):=by push_cast;ring
    calc a+(((i+1:D5):C)/(d:C))•(b-a)+((k:C)/(d:C))•(c-a) -
          (a+((i:C)/(d:C))•(b-a)+((k:C)/(d:C))•(c-a))
          = ((((i+1:D5):C)/(d:C))-((i:C)/(d:C)))•(b-a):=by rw[Zc];abel
     _=(1/(d:C))•(b-a):=by rw[h1]
   have ka:∀k,p k (j+1)-p k j=((1:C)/(d:C))•(c-a):=λk=>by
    dsimp only[p];have h1:(((j+1:D5):C)/(d:C))-((j:C)/(d:C))=1/(d:C):=by push_cast;ring
    calc a+((k:C)/(d:C))•(b-a)+(((j+1:D5):C)/(d:C))•(c-a) -
          (a+((k:C)/(d:C))•(b-a)+((j:C)/(d:C))•(c-a))
          = ((((j+1:D5):C)/(d:C))-((j:C)/(d:C)))•(c-a):=by rw[Zc];abel
     _=(1/(d:C))•(c-a):=by rw[h1]
   have la:p (i+1) (j+1)-p i j=((1:C)/(d:C))•((b-a)+(c-a)):=(by have:p (i+1) (j+1)-p i j=(p (i+1) (j+1)-p (i+1) j)+(p (i+1) j-p i j):=(by abel);rw[this,ka (i+1),kb j,<-d4,jz]);refine⟨?_,?_,?_⟩;{rw[A4,B9,kb j,C5,W (by positivity),Kz,W4 hg];linarith[B8 (c-a)]};{rw[A4,B9,ka i,C5,W (by positivity),Kz,W4 hg];linarith[B8 (b-a)]};{rw[A4,B9,la,C5,W (by positivity),Kz,W4 hg];exact(T0 _ _).trans_lt lw}
  have kd:∀i j,trans (p i j) (p i (j+1)) (g i j)=g i (j+1):=by
   intro i j;dsimp only[g];by_cases lm:j=0;{subst lm;rw[h4 _ _ (l _ _ _ hG)]}
   . have lk:(0:C)<(j:C):=zt.mpr (Zb lm);let hc:C:=(j:C)/((j:C)+1);have hx:0< hc:=M3 lk (by positivity);have k0:hc<1:=(n4 (by positivity)).mpr (by linarith);have k7:(1-hc)•p i 0+hc•p i (j+1)=p i j:=(by have ki:p i 0=a+((i:C)/(d:C))•(b-a):=(by simp[p]);have kv:p i (j+1)=p i 0+(((j+1:D5):C)/(d:C))•(c-a):=(by rw[ki]);have l4:p i j=p i 0+((j:C)/(d:C))•(c-a):=(by rw[ki]);rw[kv,l4,d4 hc (p i 0),<-g6,<-o5,jl,H4,F8];congr 2;dsimp only[hc];push_cast;field_simp[show (j:C)+1≠0 by positivity,hg.ne'])
     have hq:=hh (p i 0) (p i (j+1)) (trans a (p i 0) e) hc hx k0
      (l _ _ _ hG)
     simpa[k7]using hq
  have ks:∀i,trans (p i 0) (p (i+1) 0) (g i 0)=g (i+1) 0:=(by intro i;dsimp only[g];rw[h4 _ _ (l _ _ _ hG),h4 _ _ (l _ _ _ hG)];by_cases ln:i=0;{subst ln;rw[l6,h4 _ _ hG]};{have lj:(0:C)<(i:C):=zt.mpr (Zb ln);let hc:C:=(i:C)/((i:C)+1);have hx:0< hc:=M3 lj (by positivity);have k0:hc<1:=(n4 (by positivity)).mpr (by linarith);have k7:(1-hc)•a+hc•p (i+1) 0=p i 0:=(by dsimp only[p,hc];have h1:1-(i:C)/((i:C)+1)=1/((i:C)+1):=(by field_simp[show (i:C)+1≠0 by positivity];ring);have h2:(i:C)/((i:C)+1)*(((i+1:D5):C)/(d:C))=(i:C)/(d:C):=(by push_cast;field_simp[show (i:C)+1≠0 by positivity,hg.ne']);simp only[Nat.cast_zero,zero_div,xb,I4];rw[d4,<-g6,<-o5,F8,h1,h2];have h3:1/((i:C)+1)+(i:C)/((i:C)+1)=1:=(by field_simp[show (i:C)+1≠0 by positivity];ring);rw[h3,H4]);have hq:=hh a (p (i+1) 0) e hc hx k0 hG;simpa[k7]using hq})
  have l2:∀i j,trans (p i j) (p (i+1) j) (g i j)=g (i+1) j:=by
   intro i j
   induction j with
   | zero=>exact ks i
   | succ j ih=>
    obtain⟨μ,h9,he⟩:=k3 i j;obtain⟨f,l5,h8,h7⟩:=hn μ (p i j) h9;have k1:g i j=f.filter (λν=>w ν (p i j)):=he.trans l5;have ⟨hb1,hb2,hb3⟩:=hw i j;have k2:g (i+1) j=f.filter (λν=>w ν (p (i+1) j)):=(by rw[<-ih,k1];exact h5 (p i j) (p i j) (p (i+1) j) f (G8 hr) hb1 h8 h7);have k8:g i (j+1)=f.filter (λν=>w ν (p i (j+1))):=(by rw[<-kd i j,k1];exact h5 (p i j) (p i j) (p i (j+1)) f (G8 hr) hb2 h8 h7);have kx:g (i+1) (j+1)=f.filter (λν=>w ν (p (i+1) (j+1))):=(by rw[<-kd (i+1) j,k2];exact h5 (p i j) (p (i+1) j) (p (i+1) (j+1)) f hb1 hb3 h8 h7);rw[k8,kx];exact h5 (p i j) (p i (j+1)) (p (i+1) (j+1)) f hb2 hb3 h8 h7
  have kg:∀i j,trans (p (i+1) j) (p i (j+1)) (g (i+1) j)=g i (j+1):=(by intro i j;obtain⟨μ,h9,he⟩:=k3 i j;obtain⟨f,l5,h8,h7⟩:=hn μ (p i j) h9;have k1:g i j=f.filter (λν=>w ν (p i j)):=he.trans l5;have ⟨hb1,hb2,_⟩:=hw i j;have k2:g (i+1) j=f.filter (λν=>w ν (p (i+1) j)):=(by rw[<-l2 i j,k1];exact h5 (p i j) (p i j) (p (i+1) j) f (G8 hr) hb1 h8 h7);have k8:g i (j+1)=f.filter (λν=>w ν (p i (j+1))):=(by rw[<-kd i j,k1];exact h5 (p i j) (p i j) (p i (j+1)) f (G8 hr) hb2 h8 h7);rw[k2,k8];exact h5 (p i j) (p (i+1) j) (p i (j+1)) f hb1 hb2 h8 h7)
  have lh:∀k,k≤ d->trans b (p (d-k) k) (trans a b e)=g (d-k) k:=by
   intro k hk
   induction k with
   | zero=>
    simp only[Jq,ke];dsimp only[g];rw[ke,h4 _ _ (l _ _ _ hG)]
   | succ k ih=>
    have kq:k≤ d:=(by omega);have hi:=kg (d-(k+1)) k;have ku:d-(k+1)+1=d-k:=(by omega);rw[ku]at hi;by_cases lo:k=0
    . subst lo;simp only[Jq,ke]at hi;have lv:g d 0=trans a b e:=by dsimp only[g];rw[ke,h4 _ _ (l _ _ _ hG)]
      rwa[lv]at hi
    . have lc:(0:C)<(k:C):=zt.mpr (Zb lo);let hc:C:=(k:C)/((k:C)+1);have hx:0< hc:=M3 lc (by positivity);have k0:hc<1:=(n4 (by positivity)).mpr (by linarith);have kc:∀j≤ d,p (d-j) j=b+((j:C)/(d:C))•(c-b):=(λj hj=>by dsimp only[p];have h1:((d-j:D5):C)/(d:C)=1-(j:C)/(d:C):=(by rw[Nat.cast_sub hj];field_simp[hg.ne']);rw[h1];module);have k7:(1-hc)•b+hc•p (d-(k+1)) (k+1)=p (d-k) k:=(by rw[kc (k+1) hk,kc k kq];dsimp only[hc];have h1:1-(k:C)/((k:C)+1)=1/((k:C)+1):=(by field_simp[show (k:C)+1≠0 by positivity];ring);have h2:(k:C)/((k:C)+1)*(((k+1:D5):C)/(d:C))=(k:C)/(d:C):=(by push_cast;field_simp[show (k:C)+1≠0 by positivity,hg.ne']);rw[d4,<-g6,<-o5,F8,h1,h2];have h3:1/((k:C)+1)+(k:C)/((k:C)+1)=1:=(by field_simp[show (k:C)+1≠0 by positivity];ring);rw[h3,H4])
      have hq:=hh b (p (d-(k+1)) (k+1)) (trans a b e) hc hx k0
       (l _ _ _ hG)
      dsimp only at hq;rw[k7,ih kq]at hq;exact hq.symm.trans hi
  have l1:=lh d (a5 d);simp only[Nat.sub_self,l9]at l1;rw[l1];dsimp only[g];rw[l6,l9,h4 _ _ hG]
 let Φ : G n->A6 α:=(λx=>trans hb x (h6 hf hb));have kp:o hb (h6 hf hb):=⟨hf,l3,rfl⟩;have ls : Φ hb=h6 hf hb:=h4 hb (h6 hf hb) kp;have hp:∀a b:G n,trans a b (Φ a) = Φ b:=(λa b=>lu hb a b (h6 hf hb) kp);refine⟨Φ,ls,λx=>l hb x (h6 hf hb) kp,λa b=>?_,λx f h8 h7 lq y hy=>?_⟩
 .
  obtain⟨Ψ,ho,k5,kn⟩:=hd a b (Φ a) (l hb a (h6 hf hb) kp);have k4:∀t∈D8 (0:C) 1,Φ ((1-t)•a+t•b) = Ψ t:=(by intro t ht;rcases a9 ht.1 with rfl|k9;{simpa using k5.symm};{rcases a9 ht.2 with rfl|p7;{simpa using (hp a b).symm.trans kn.symm};{let m:=(1-t)•a+t•b;have kh:∀s:C,(1-s)•a+s•m=(1-t*s)•a+(t*s)•b:=(λs=>by dsimp only[m];rw[d4,F8,F8,<-g6,<-o5];congr 1;{congr 1;ring};{congr 1;ring});have kj:T2 w h6 (λs=>(1-s)•a+s•m) (λs=>Ψ (t*s)):=(by refine⟨λs hs=>?_,λs hs=>?_⟩;{have l0:t*s∈D8 (0:C) 1:=⟨S2 k9.le hs.1,by nlinarith[ht.2,hs.2]⟩;obtain⟨μ,h9,he⟩:=ho.1 (t*s) l0;dsimp only at h9 he;rw[<-kh s]at h9 he;exact⟨μ,h9,he⟩};{have l0:t*s∈D8 (0:C) 1:=⟨S2 k9.le hs.1,by nlinarith[ht.2,hs.2]⟩;obtain⟨δ,k6,hi⟩:=ho.2 (t*s) l0;refine⟨δ / t,M3 k6 k9,λu hu p2=>?_⟩;have p3:t*u∈D8 (0:C) 1:=⟨S2 k9.le hu.1,by nlinarith[ht.2,hu.2]⟩;have ld : |t*u-t*s| < δ:=(by rw[<-mul_sub,Ja,Q0 k9];exact(lt_div_iff₀' k9).mp p2);obtain⟨ν,kw,km,ko⟩:=hi (t*u) p3 ld;dsimp only at km ko;rw[<-kh u]at km ko;exact⟨ν,kw,km,ko⟩});have h1:=hl a m (Φ a) (λs=>Ψ (t*s)) kj (by simpa using k5);rw[L5]at h1;exact(hp a m).symm.trans h1.symm}});refine⟨λt ht=>?_,λt ht=>?_⟩;{dsimp only;rw[k4 t ht];exact ho.1 t ht};{obtain⟨δ,k6,hi⟩:=ho.2 t ht;refine⟨δ,k6,λs hs p4=>?_⟩;dsimp only;rw[k4 t ht,k4 s hs];exact hi s hs p4}
 {have:=h5 x x y f (G8 hr) hy h8 h7;rw[<-lq,hp x y]at this;exact this}
private lemma e3 {n:D5}{α : Type*}{e : α->G n->Prop}[∀x,DecidablePred (λν=>e ν x)]{g : α->G n->A6 α}{r:C}(hr:0< r)(h4:∀μ x,e μ x->∃d:A6 α,g μ x=d.filter (λν=>e ν x)/\(∀y∈A7 x r,∃ν∈d,e ν y)/\(∀y∈A7 x r,∀ν∈d,e ν y->g ν y=d.filter (λσ=>e σ y)))(h7:∀μ x,e μ x->∃δ : C,0< δ/\∀y∈A7 x δ,∃ν∈g μ x,e ν y){Φ : G n->A6 α}(j:∀x:G n,∃μ,e μ x/\Φ x=g μ x)(w:∀x:G n,∀d:A6 α,(∀y∈A7 x r,∃ν∈d,e ν y)->(∀y∈A7 x r,∀ν∈d,e ν y->g ν y=d.filter (λσ=>e σ y))->Φ x=d.filter (λν=>e ν x)->∀y∈A7 x r,Φ y=d.filter (λν=>e ν y)){f:C->G n}(hj:L2 f):T2 e g f (λt=>Φ (f t)):=by
 refine⟨λt _=>j (f t),λt _=>?_⟩;obtain⟨μ,h9,h5⟩:=j (f t);obtain⟨d,he,hd,o⟩:=h4 μ (f t) h9;obtain⟨l,h3,hf⟩:=h7 μ (f t) h9;obtain⟨δ,h6,hc⟩:=zv.mp hj t (min l r) (O9 h3 hr);refine⟨δ,h6,λs _ hi=>?_⟩;have h1:dist (f s) (f t)< min l r:=hc s (by simpa[b2]using hi)
 have h0:f s∈A7 (f t) l:=
  A4.mpr (D9 h1 (E2 _ _))
 have m:f s∈A7 (f t) r:=
  A4.mpr (D9 h1 (D6 _ _))
 obtain⟨ν,h8,hb⟩:=hf (f s) h0;have h2 : ν∈Φ (f t):=h5.symm▸h8;have hg : ν∈d:=(B.mp (he▸h8)).1
 have hh : Φ (f s)=d.filter (λσ=>e σ (f s)):=
  w (f t) d hd o (h5.trans he) (f s) m
 exact⟨ν,h2,hb,hh.trans (o (f s) m ν hg hb).symm⟩
private lemma je {m k:D5}(f:a3 C (G (m+2)))(kj:F0 C f+(k+1)=m+2)(g:G (m+2))(hb:g∈fᗮ)(o:‖g‖=1):∃(n:G k->G (m+2)) (h4:G (m+2)->G k),n 0=g/\(∀y:G k,n y∈fᗮ/\‖n y‖=1/\n y≠-g)/\(∀l j:G k,‖n l-n j‖≤2*‖l-j‖)/\(∀y:G k,‖n y+g‖^2=4/(1+‖y‖^2))/\(∀u:G (m+2),u∈fᗮ->‖u‖=1->u≠-g->n (h4 u)=u)/\(∀y:G k,h4 (n y)=y)/\(∀u:G (m+2),u∈fᗮ->‖u‖=1->u≠-g->Y8 h4 u):=by
 let d:a3 C (G (m+2)):=(f⊔B6 C {g})ᗮ;have hp:g≠0:=norm_ne_zero_iff.mp (by rw[o];norm_num)
 have ho:f⊓B6 C {g}=⊥:=by
  rw[eq_bot_iff];intro x ⟨ke,k7⟩;obtain⟨c,rfl⟩:=vg.mp k7;have h0':E1 C (c•g) g=0:=hb (c•g) ke;rw[J0,H7,G2,o]at h0';have hc:c=0:=by nlinarith
  simp[hc]
 have k5:F0 C d=k:=(by have h1:=P9 f (B6 C {g});rw[ho,finrank_bot,I4,finrank_span_singleton hp]at h1;have h2:=xi (f⊔B6 C {g});rw[C9]at h2;dsimp only[d];omega);let bU:OrthonormalBasis (Fin k) C d:=(stdOrthonormalBasis C d).reindex (finCongr k5);let e:G k →ₗᵢ[C] G (m+2):=d.subtypeₗᵢ.comp bU.repr.symm.toLinearIsometry;have hl:∀y:G k,e y∈d:=(λy=>(bU.repr.symm y).2)
 have k8:∀y:G k,e y∈fᗮ:=λy w hw=>
  (hl y) w (i9 hw)
 have h7:∀y:G k,E1 C (e y) g=0:=(λy=>by rw[O1];exact(hl y) g (Y2 (I9 rfl)));have k0:∀y:G k,‖e y‖=‖y‖:=(λy=>e.norm_map y)
 let n:G k->G (m+2):=λy=>
  (2/(1+‖y‖^2))•e y+((1-‖y‖^2)/(1+‖y‖^2))•g
 let h4:G (m+2)->G k:=λu=>
  (1/(1+E1 C u g))•bU.repr (d.orthogonalProjectionOnto u)
 have h5:∀y:G k,E1 C (n y) g=(1-‖y‖^2)/(1+‖y‖^2):=(λy=>by dsimp only[n];rw[i4,J0,J0,H7,H7,h7 y,G2,o];ring);have h0:∀y:G k,‖n y‖^2=1:=(λy=>by have h9:1+‖y‖^2≠0:=(by positivity);dsimp only[n];rw[vk,J0,F6,H7,h7 y,C5,C5,k0 y,o,L1,L1,zf,zf,Qk,Qk];field_simp[h9];ring);have hr:∀y:G k,‖n y‖=1:=(λy=>by have:=h0 y;nlinarith[B8 (n y)]);have h6:∀y:G k,‖n y+g‖^2=4/(1+‖y‖^2):=(λy=>by have h9:1+‖y‖^2≠0:=(by positivity);rw[vk,h0 y,h5 y,o];field_simp[h9];ring);have h8:∀u:G (m+2),‖u‖=1->u≠-g->0<1+E1 C u g:=(by intro u hd hj;have k3:0<‖u+g‖^2:=(by have k9:u+g≠0:=(λh=>hj (eq_neg_of_add_eq_zero_left h));exact Zq (norm_pos_iff.mpr k9) 2);rw[vk,hd,o]at k3;linarith);refine⟨n,h4,?_,?_,?_,h6,?_,?_,?_⟩;{dsimp only[n];simp}
 . intro y;refine⟨L4 _ (I6 _ _ (k8 y)) (I6 _ _ hb),hr y,λh=>?_⟩;have h0':‖n y+g‖^2=0:=by rw[h,Js,x3];norm_num
   rw[h6 y]at h0';have k3:0<4/(1+‖y‖^2):=by positivity
   linarith
 .
  intro l j;have hq:E1 C (e l) (e j)=E1 C l j:=e.inner_map_map l j;have hk:E1 C (n l) (n j)=(4*E1 C l j+(1-‖l‖^2)*(1-‖j‖^2))/((1+‖l‖^2)*(1+‖j‖^2)):=(by have hE_u₀':E1 C g (e j)=0:=(by rw[O1];exact h7 j);dsimp only[n];simp only[i4,y8,J0,F6,H7,hq,h7,hE_u₀',G2,o];have k2:1+‖l‖^2≠0:=(by positivity);have k1:1+‖j‖^2≠0:=(by positivity);field_simp[k2,k1];ring)
  have kc:‖n l-n j‖^2=4*‖l-j‖^2/((1+‖l‖^2)*(1+‖j‖^2)):=by
   rw[norm_sub_sq_real,h0 l,h0 j,hk,norm_sub_sq_real];have k2:1+‖l‖^2≠0:=by positivity
   have k1:1+‖j‖^2≠0:=(by positivity);field_simp[k2,k1];ring
  have ka:1≤(1+‖l‖^2)*(1+‖j‖^2):=by nlinarith[P6 ‖l‖,P6 ‖j‖]
  have kg:‖n l-n j‖^2≤(2*‖l-j‖)^2:=by
   rw[kc]
   have h1:4*‖l-j‖^2/((1+‖l‖^2)*(1+‖j‖^2))≤4*‖l-j‖^2:=
    div_le_self (by positivity) ka
   linarith
  nlinarith[B8 (n l-n j),B8 (l-j)]
 .
  intro u kf hd hj;let t:=E1 C u g;have he:0<1+t:=h8 u hd hj;let w:=u-t•g;have hv:w∈d:=(by intro x hx;obtain⟨xw,k6,xu,ki,rfl⟩:=Submodule.mem_sup.mp hx;obtain⟨c,rfl⟩:=vg.mp ki;rw[i4,m5,F6,J0,H7];have h1:E1 C xw u=0:=kf xw k6;have h2:E1 C xw g=0:=hb xw k6;have h3:E1 C g w=0:=(by dsimp only[w,t];rw[m5,F6,G2,o,O1];ring);rw[h1,h2,L7,N0,U8,h3,L7])
  have hg:d.orthogonalProjectionOnto u=⟨w,hv⟩:=by
   have k4:u=w+t•g:=by dsimp only[w];abel
   have hn:t•g∈dᗮ:=by
    intro z hz;rw[F6];have:E1 C z g=0:=by rw[O1];exact hz g (Y2 (I9 rfl))
    rw[this,L7]
   rw[k4,B4,d.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w,hv⟩,d.orthogonalProjectionOnto_apply_of_mem_orthogonal hn,I4]
  have hu:h4 u=(1/(1+t))•bU.repr ⟨w,hv⟩:=(by dsimp only[h4,t];rw[hg]);have hh:‖w‖^2=1-t^2:=(by dsimp only[w,t];rw[norm_sub_sq_real,hd,F6,C5,o,L1,L5,Qk];ring);have hf:‖h4 u‖^2=(1-t)/(1+t):=(by rw[hu,C5,W (O0 K2 he.le),bU.repr.norm_map,zf];change (1/(1+t))^2*‖w‖^2=(1-t)/(1+t);rw[hh];field_simp[he.ne'];ring);have kd:e (h4 u)=(1/(1+t))•w:=(by rw[hu,X];congr 1;change ((bU.repr.symm (bU.repr ⟨w,hv⟩):d):G (m+2))=w;rw[bU.repr.symm_apply_apply]);dsimp only[n];rw[hf,kd,F8];have h1':2/(1+(1-t)/(1+t))*(1/(1+t))=1:=(by field_simp[he.ne'];ring);have h2':(1-(1-t)/(1+t))/(1+(1-t)/(1+t))=t:=(by field_simp[he.ne'];ring);rw[h1',h2',H4];dsimp only[w];abel
 .
  intro y
  have hg:d.orthogonalProjectionOnto (n y)=(2/(1+‖y‖^2))•bU.repr.symm y:=by
   have hi:((1-‖y‖^2)/(1+‖y‖^2))•g∈dᗮ:=by
    intro z hz;rw[F6];have:E1 C z g=0:=by rw[O1];exact hz g (Y2 (I9 rfl))
    rw[this,L7]
   dsimp only[n];rw[B4,d.orthogonalProjectionOnto_apply_of_mem_orthogonal hi,I4,X];congr 1;exact d.orthogonalProjectionOnto_mem_subspace_eq_self (bU.repr.symm y)
  dsimp only[h4];rw[h5 y,hg,X,bU.repr.apply_symm_apply,F8];have h9:1+‖y‖^2≠0:=by positivity
  have h1':1/(1+(1-‖y‖^2)/(1+‖y‖^2))*(2/(1+‖y‖^2))=1:=(by field_simp[h9];ring);rw[h1',H4]
 .
  intro u _ hd hj;have he:1+E1 C u g≠0:=(h8 u hd hj).ne'
  have kb:Y8 (λx:G (m+2)=>1/(1+E1 C x g)) u:=
   continuousAt_const.div (continuousAt_const.add (Continuous.inner D3 A9).continuousAt) he
  have kh:Y8 (λx:G (m+2)=>bU.repr (d.orthogonalProjectionOnto x)) u:=
   (bU.repr.continuous.comp d.orthogonalProjectionOnto.continuous).continuousAt
  exact kb.smul kh
private lemma ve {j:D5}{R:C}(hR:0≤ R){l g:G (j+2)}(h0:R<‖l‖)(h1:R<‖g‖):∃he hf hh:G (j+2),(∀t∈D8 (0:C) 1,R<‖(1-t)•l+t•he‖)/\(∀t∈D8 (0:C) 1,R<‖(1-t)•he+t•hf‖)/\(∀t∈D8 (0:C) 1,R<‖(1-t)•hf+t•hh‖)/\(∀t∈D8 (0:C) 1,R<‖(1-t)•hh+t•g‖):=by
 have h2:0<‖l‖:=M6 hR h0;have h3:0<‖g‖:=M6 hR h1;let f:=‖l‖⁻¹•l;let m:=‖g‖⁻¹•g;have h6:‖f‖=1:=(by dsimp only[f];rw[C5,W (inv_nonneg.mpr h2.le),E8 h2.ne']);have h7:‖m‖=1:=by dsimp only[m];rw[C5,W (inv_nonneg.mpr h3.le),E8 h3.ne']
 have h4:(B6 C {f})ᗮ≠⊥:=by
  intro hj;have hp:=xi (B6 C {f});rw[hj,finrank_bot,I4,C9]at hp
  have hu:F0 C (B6 C {f})≤1:=
   (g8 ({f}:A5 _)).trans (by simp)
  omega
 obtain⟨e0,h8,hd⟩:=V0 h4;let n:=‖e0‖⁻¹•e0;have h5:‖n‖=1:=(by dsimp only[n];have hn:0<‖e0‖:=norm_pos_iff.mpr hd;rw[C5,W (inv_nonneg.mpr hn.le),E8 hn.ne']);have o:E1 C f n=0:=(by dsimp only[n];rw[F6,h8 f (I9 rfl),L7]);let e:=if 0≤ E1 C n m then n else -n;have hb:‖e‖=1:=by dsimp only[e];split_ifs <;> simp[h5]
 have h9:E1 C f e=0:=(by dsimp only[e];split_ifs;{exact o};{rw[inner_neg_right,o,neg_zero]});have hi:0≤ E1 C e m:=(by dsimp only[e];split_ifs with h;{exact h};{rw[inner_neg_left];linarith});let d:C:=2*max R (max ‖l‖ ‖g‖)+2;have hv:R< d:=(by dsimp only[d];linarith[i8 R (max ‖l‖ ‖g‖)]);have hq:‖l‖< d:=(by dsimp only[d];linarith[(i8 ‖l‖ ‖g‖).trans (o4 R _)]);have hk:‖g‖< d:=(by dsimp only[d];linarith[(o4 ‖l‖ ‖g‖).trans (o4 R _)]);have hr:R^2< d^2/2:=(by have h1:2*R< d:=(by dsimp only[d];linarith[i8 R (max ‖l‖ ‖g‖)]);nlinarith);refine⟨d•f,d•e,d•m,?_,?_,?_,?_⟩
 . intro t ht;have hc:l=‖l‖•f:=by dsimp only[f];rw[F8,H0 h2.ne',H4]
   have w:(1-t)•l+t•(d•f)=((1-t)*‖l‖+t*d)•f:=by
    conv_lhs=>rw[hc]
    module
   rw[w,C5,h6,L5,W (by nlinarith[ht.1,ht.2,h2,hq])];nlinarith[ht.1,ht.2]
 {intro t ht;have hl:‖(1-t)•(d•f)+t•(d•e)‖^2≥ d^2/2:=(by rw[vk,C5 (1-t),C5 d f,C5 t,C5 d e,h6,hb,J0,F6,J0,F6,H7,H7,h9];simp only[L5,L7,I4,L1,zf,Qk];nlinarith[P6 (1-2*t),P6 d]);nlinarith[B8 ((1-t)•(d•f)+t•(d•e))]}
 . intro t ht
   have hl:‖(1-t)•(d•e)+t•(d•m)‖^2≥ d^2/2:=by
    rw[vk,C5 (1-t),C5 d e,C5 t,C5 d m,hb,h7,J0,F6,J0,F6,H7,H7];simp only[L5,L1,zf,Qk]
    have ho:0≤2*((1-t)*(t*(d*(d*E1 C e m)))):=
     S2 (by norm_num) (S2 (by linarith[ht.2]) (S2 ht.1 (S2 (by linarith) (S2 (by linarith) hi))))
    nlinarith[P6 (1-2*t),P6 d]
   nlinarith[B8 ((1-t)•(d•e)+t•(d•m))]
 . intro t ht;have hg:g=‖g‖•m:=by dsimp only[m];rw[F8,H0 h3.ne',H4]
   have w:(1-t)•(d•m)+t•g=((1-t)*d+t*‖g‖)•m:=by
    conv_lhs=>rw[hg]
    module
   rw[w,C5,h7,L5,W (by nlinarith[ht.1,ht.2,h3,hk])];nlinarith[ht.1,ht.2]
private lemma w2 {m j:D5}{l:A6 (G (m+2))}{p:G (m+2)}{d:a3 C (G (m+2))}(l8:F0 C d+(j+3)=m+2){w:G (m+2)}{σ : G (j+2)->G (m+2)}{h9:G (m+2)->G (j+2)}(hh:∀y,σ y∈dᗮ/\‖σ y‖=1/\σ y≠-w)(hl:∀u,u∈dᗮ->‖u‖=1->u≠-w->σ (h9 u)=u)(hw:∀y,h9 (σ y)=y)(k0:∀u,u∈dᗮ->‖u‖=1->u≠-w->Y8 h9 u){h0:G (m+2)->G (j+2)->Prop}[∀y,DecidablePred (λν=>h0 ν y)]{hb:G (m+2)->G (j+2)->A6 (G (m+2))}{r:C}(hr:0< r)(l4:∀μ y,h0 μ y->μ∈hb μ y/\∀ν∈hb μ y,h0 ν y)(k3:∀μ y,h0 μ y->∃e:A6 (G (m+2)),hb μ y=e.filter (λν=>h0 ν y)/\(∀z∈A7 y r,∃ν∈e,h0 ν z)/\(∀z∈A7 y r,∀ν∈e,h0 ν z->hb ν z=e.filter (λτ=>h0 τ z)))(kq:∀μ y,h0 μ y->∃δ : C,0< δ/\∀z∈A7 y δ,∃ν∈hb μ y,h0 ν z){Φ : G (j+2)->A6 (G (m+2))}(k4:∀y,∃μ,h0 μ y/\Φ y=hb μ y)(ka:∀y (e:A6 (G (m+2))),(∀z∈A7 y r,∃ν∈e,h0 ν z)->(∀z∈A7 y r,∀ν∈e,h0 ν z->hb ν z=e.filter (λτ=>h0 τ z))->Φ y=e.filter (λν=>h0 ν y)->∀z∈A7 y r,Φ z=e.filter (λν=>h0 ν z)){μ : G (m+2)}(l2:D2 l (p - μ)=d)(k2:∀y,σ y∈F4 (N l (p - μ))->h0 μ y/\hb μ y={μ}){he h6:G (j+2)}(kb : σ he∈F4 (N l (p - μ)))(k8 : σ h6∈F4 (N l (p - μ)))(kn : Φ he={μ}) : Φ h6={μ}:=by
 have k7:∀(h5 h4:G (m+2)),h5∈dᗮ->h4∈dᗮ->h5∈F4 (N l (p - μ))->h4∈F4 (N l (p - μ))->(∀t∈D8 (0:C) 1,(1-t)•h5+t•h4≠0/\‖(1-t)•h5+t•h4‖⁻¹•((1-t)•h5+t•h4)≠-w)->
  Φ (h9 (‖h5‖⁻¹•h5))={μ}->
  Φ (h9 (‖h4‖⁻¹•h4))={μ}:=by
  intro h5 h4 kt ks ke kd hv ki;let c:C->G (m+2):=λt=>(1-t)•h5+t•h4
  let h3:C->G (m+2):=(λt=>‖c t‖⁻¹•c t);let γ : C->G (j+2):=(λt=>h9 (h3 t))
  have k1:L2 c:=
   ((continuous_const.sub D3).smul A9).add
    (continuous_id.smul A9)
  have h8:∀t∈D8 (0:C) 1,h3 t∈dᗮ/\‖h3 t‖=1/\h3 t≠-w/\h3 t∈F4 (N l (p - μ)):=(by intro t ht;have hq:=(hv t ht).1;have hi:0<‖c t‖:=norm_pos_iff.mpr hq;have l6:c t∈dᗮ:=L4 _ (I6 _ _ kt) (I6 _ _ ks);refine⟨I6 _ _ l6,?_,(hv t ht).2,?_⟩;{dsimp only[h3];rw[C5,W (inv_nonneg.mpr hi.le),E8 hi.ne']};{intro hc ho;dsimp only[h3,c];rw[X,B4,X,X,P,P,P];have h1:hc h5<0:=ke hc ho;have h2:hc h4<0:=kd hc ho;have kc:(1-t)*hc h5+t*hc h4<0:=(by rcases a9 ht.1 with rfl|kg;{linarith};{have h1':(1-t)*hc h5≤0:=S8 (by linarith[ht.2]) h1.le;have h2':t*hc h4<0:=S3 kg h2;linarith});exact S3 (inv_pos.mpr hi) kc});let hf:C->G (j+2):=(λt=>γ (Kj (0:C) 1 K2 t))
  have hu:L2 hf:=by
   rw[continuous_iff_continuousAt];intro t;let s:=Kj (0:C) 1 K2 t;have kh:(s:C)∈D8 (0:C) 1:=s.2;have kk:Y8 h3 s:=by have hq:=(hv s kh).1;exact((k1.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hq)).smul k1.continuousAt)
   have kz:Y8 γ s:=
    (k0 (h3 s) (h8 s kh).1 (h8 s kh).2.1 (h8 s kh).2.2.1).comp kk
   exact ContinuousAt.comp (g:=γ) (f:=λx:C=>(Kj (0:C) 1 K2 x:C))
    kz (continuous_subtype_val.comp continuous_projIcc).continuousAt
  have h7:∀t∈D8 (0:C) 1,hf t = γ t:=(λt ht=>by dsimp only[hf];rw[Set.projIcc_of_mem K2 ht]);have kf:=e3 hr k3 kq k4 ka hu;have hz:T2 h0 hb hf (λ_=>{μ}):=(by refine⟨λt ht=>?_,λt ht=>?_⟩;{rw[h7 t ht];have hp:=h8 t ht;have k9 : σ (γ t)=h3 t:=hl _ hp.1 hp.2.1 hp.2.2.1;obtain⟨hA,hG⟩:=k2 (γ t) (k9▸hp.2.2.2);exact⟨μ,hA,hG.symm⟩};{refine⟨1,U2,λs hs _=>?_⟩;rw[h7 s hs];have hp:=h8 s hs;have k9 : σ (γ s)=h3 s:=hl _ hp.1 hp.2.1 hp.2.2.1;obtain⟨hA,hG⟩:=k2 (γ s) (k9▸hp.2.2.2);exact⟨μ,by simp,hA,hG.symm⟩});have l1 : Φ (hf 0)={μ}:=(by rw[h7 0 ⟨a5 0,K2⟩];simpa[γ,h3,c]using ki);have ko:=b7 hr l4 k3 hu kf hz l1 1 ⟨K2,a5 1⟩;rw[h7 1 ⟨K2,a5 1⟩]at ko;simpa[γ,h3,c]using ko
 let kp:a3 C (G (m+2)):=d⊔B6 C {σ he,w};let kr:a3 C (G (m+2)):=d⊔B6 C {σ h6,w}
 have k6:∀u:G (m+2),d⊔B6 C {u,w}≠⊤:=by
  intro u ky;have h1:=P9 d (B6 C {u,w});rw[ky,f0,C9]at h1
  have h2:F0 C (B6 C {u,w})≤2:=by
   classical
   have:=g8 (R:=C) ({u,w}:A5 (G (m+2)));simp only[Ko,Vy]at this;exact this.trans Kb
  omega
 obtain⟨o,k5,hg⟩:=N4
  (Y0 _) ⟨-(p - μ),U3 (p - μ)⟩
  ({0,1}:A6 (Fin 2)) (λi=>if i=0 then kp else kr)
  (λi _=>by split_ifs <;> exact k6 _)
 let n:G (m+2):=dᗮ.starProjection o;have hx:n∈dᗮ:=S6 (dᗮ.orthogonalProjectionOnto o);have hn:o-n∈d:=(by have h1:n=o-d.starProjection o:=Q5 o;have h2:o-n=d.starProjection o:=(by rw[h1];abel);rw[h2];exact S6 (d.orthogonalProjectionOnto o));have hk:n∈F4 (N l (p - μ)):=by intro hc ho;have h0':hc (o-n)=0:=(I8.mp (l2.symm▸hn)) hc ho;rw[E7]at h0';linarith[k5 hc ho]
 have hj:∀(y:G (j+2)),o∉d⊔B6 C {σ y,w}->∀t∈D8 (0:C) 1,(1-t)•σ y+t•n≠0/\‖(1-t)•σ y+t•n‖⁻¹•((1-t)•σ y+t•n)≠-w:=by
  intro y l0 t ht;by_cases kg:t=0;{subst kg;have h1:=(hh y).2.1;have h2:=(hh y).2.2;simp[norm_ne_zero_iff.mp (by rw[h1];norm_num:‖σ y‖≠0),h1,h2]}
  . have ku:0< t:=G1 ht.1 (Ne.symm kg);have kj:n∉d⊔B6 C {σ y,w}:=(λl3=>by have:o=(o-n)+n:=(by abel);exact l0 (this▸L4 _ (i9 hn) l3))
    have hd:∀c:C,(1-t)•σ y+t•n≠c•w:=λc l5=>by
     apply kj
     have kw:n=(c*t⁻¹)•w+(-((1-t)*t⁻¹))•σ y:=by
      have h1:t•n=c•w-(1-t)•σ y:=n6 l5;have h2:=C3 (t⁻¹•·) h1
      rw[F8,E8 ku.ne',H4,y6,F8,F8]at h2;rw[h2];module
     rw[kw];exact Y2 (L4 _ (I6 _ _ (I9 (by simp))) (I6 _ _ (I9 (by simp))))
    refine⟨λh0'=>hd 0 (by simpa using h0'),λkc=>?_⟩;have hq:(1-t)•σ y+t•n≠0:=λh0'=>hd 0 (by simpa using h0')
    have hi:0<‖(1-t)•σ y+t•n‖:=norm_pos_iff.mpr hq;have h1:=C3 (‖(1-t)•σ y+t•n‖•·) kc
    rw[F8,H0 hi.ne',H4,Qb]at h1;exact hd (-‖(1-t)•σ y+t•n‖) (by simpa[Jp]using h1)
 have kx:o∉kp:=(by simpa using hg 0 (by simp));have kv:o∉kr:=(by simpa using hg 1 (by simp));have kl : Φ (h9 (‖n‖⁻¹•n))={μ}:=(by apply k7 (σ he) n (hh he).1 hx kb hk (hj he kx);rw[(hh he).2.1,inv_one,H4,hw he];exact kn);have km : Φ (h9 (‖σ h6‖⁻¹•σ h6))={μ}:=(by apply k7 n (σ h6) hx (hh h6).1 hk k8 _ kl;intro t ht;have l7:(1-t)•n+t•σ h6=(1-(1-t))•σ h6+(1-t)•n:=(by rw[sub_sub_cancel];exact jz _ _);rw[l7];exact hj h6 kv (1-t) ⟨by linarith[ht.2],by linarith[ht.1]⟩);rwa[(hh h6).2.1,inv_one,H4,hw h6]at km
open Classical in
private lemma c9 {m j:D5}{e:A6 (G (m+2))}{d:a3 C (G (m+2))}(hx:F0 C d+(j+3)=m+2){q w g:G (m+2)}{δ : C}(hu:0< δ)(hv:D2 e q=d)(hl:g∈dᗮ)(h8:‖g‖=1)(h9:g∈S9 (N e q)):∃n:G (m+2),n∈dᗮ/\‖n‖=1/\n≠-w/\n∈A7 g δ/\n∈F4 (N e q):=by
 have hg:d⊔B6 C {g,w}≠⊤:=(λho=>by have h1:=P9 d (B6 C {g,w});rw[ho,f0,C9]at h1;have h2:F0 C (B6 C {g,w})≤2:=(by have:=g8 (R:=C) ({g,w}:A5 (G (m+2)));simp only[Ko,Vy]at this;exact this.trans Kb);omega)
 obtain⟨w0,hj,hh⟩:=N4 (Y0 _)
  ⟨-q,U3 q⟩ ({0}:A6 (Fin 1))
  (λ_=>d⊔B6 C {g,w}) (λ_ _=>hg)
 let f:G (m+2):=dᗮ.starProjection w0;have hf:f∈dᗮ:=S6 (dᗮ.orthogonalProjectionOnto w0);have h4:w0-f∈d:=(by have h1:f=w0-d.starProjection w0:=Q5 w0;have h2:w0-f=d.starProjection w0:=(by rw[h1];abel);rw[h2];exact S6 (d.orthogonalProjectionOnto w0));have hd:f∈F4 (N e q):=(λh0 h3=>by have h0':h0 (w0-f)=0:=(I8.mp (hv.symm▸h4)) h0 h3;rw[E7]at h0';linarith[hj h0 h3]);have h7:f∉d⊔B6 C {g,w}:=(λhq=>by have:w0=(w0-f)+f:=(by abel);exact hh 0 (by simp) (this▸L4 _ (i9 h4) hq));let t:C:=min (1/(2*(‖f‖+1))) (δ / (4*(‖f‖+1)))
 have o:0< t:=O9 (M3 U2 (I3 S7 (by linarith[B8 f])))
  (M3 hu (I3 (by norm_num) (by linarith[B8 f])))
 have hb:t*‖f‖< min (1/2) (δ / 4):=(by refine O9 ?_ ?_;{have h1:=(E2 _ _:t≤1/(2*(‖f‖+1)));have h2:=(P2 (I3 S7 (by linarith[B8 f]))).mp h1;nlinarith[B8 f,o]};{have h1:=(D6 _ _:t≤ δ / (4*(‖f‖+1)));have h2:=(P2 (I3 (by norm_num:(0:C)<4) (by linarith[B8 f]))).mp h1;nlinarith[B8 f,o]});let z:=g+t•f;have hr:1/2<‖z‖:=(by have h1:‖g‖-‖t•f‖≤‖z‖:=(by have:=norm_sub_norm_le g (-(t•f));simpa[z,i3]using this);rw[h8,C5,W o.le]at h1;linarith[D9 hb (E2 _ _)]);have l:0<‖z‖:=(by linarith);let n:=‖z‖⁻¹•z;have h6:‖n‖=1:=by dsimp only[n];rw[C5,W (inv_nonneg.mpr l.le),E8 l.ne']
 have he:n≠-w:=λhi=>by
  apply h7;have h1:=C3 (‖z‖•·) hi
  dsimp only[n]at h1;rw[F8,H0 l.ne',H4,Qb]at h1
  have h2:f=(-‖z‖*t⁻¹)•w+(-t⁻¹)•g:=by
   have hw:t•f = -(‖z‖•w)-g:=n6 h1;have hn:=C3 (t⁻¹•·) hw
   rw[F8,E8 o.ne',H4]at hn;rw[hn];module
  rw[h2];exact Y2 (L4 _ (I6 _ _ (I9 (by simp))) (I6 _ _ (I9 (by simp))))
 have h5:‖n-g‖< δ:=by
  have hk:n-g=(‖z‖⁻¹ - 1)•g+(‖z‖⁻¹ * t)•f:=(by dsimp only[n,z];rw[d4,F8,Zc,H4];abel);have hp : |‖z‖-1|≤ t*‖f‖:=(by have h1 : |‖z‖-‖g‖|≤‖z-g‖:=abs_norm_sub_norm_le z g;rw[h8]at h1;have h2:z-g=t•f:=(by dsimp only[z];abel);rw[h2,C5,W o.le]at h1;exact h1)
  have hc : |‖z‖⁻¹ - 1|≤2*(t*‖f‖):=by
   have hi:‖z‖⁻¹ - 1=(1-‖z‖)/‖z‖:=(by field_simp[l.ne']);rw[hi,Vt,Q0 l,abs_sub_comm,div_le_iff₀ l];have h1:1≤2*‖z‖:=by linarith
   have h2:t*‖f‖≤ t*‖f‖*(2*‖z‖):=
    le_mul_of_one_le_right (S2 o.le (B8 f)) h1
   linarith
  rw[hk];have h1:‖(‖z‖⁻¹ - 1)•g‖≤2*(t*‖f‖):=(by rw[C5,h8,L5,L1];exact hc);have h2:‖(‖z‖⁻¹ * t)•f‖≤2*(t*‖f‖):=(by rw[C5,W (S2 (inv_nonneg.mpr l.le) o.le),j1];have:‖z‖⁻¹≤2:=(inv_le_comm₀ l S7).mpr (by linarith);exact E9 this (S2 o.le (B8 f)));have hz:t*‖f‖< δ / 4:=D9 hb (D6 _ _);exact(T0 _ _).trans_lt (by linarith)
 refine⟨n,I6 _ _ (L4 _ hl (I6 _ _ hf)),h6,he,by simpa[A4,B9]using h5,λh0 h3=>?_⟩;dsimp only[n,z];rw[X,B4,X,P,P];have h1:h0 g≤0:=h9 h0 h3;have h2:t*h0 f<0:=S3 o (hd h0 h3);exact S3 (inv_pos.mpr l) (by linarith)
private lemma xf {m j:D5}{f:G (m+2)}{o:G (j+2)->G (m+2)}(l:∀z,‖o z+f‖^2=4/(1+‖z‖^2)){d:C}(e:0< d)(h4:d≤1)(z:G (j+2)):o z∈A7 (-f) (d/2)↔W0 (16/d^2-1)<‖z‖:=by
 rw[A4,B9,Qn];have w:0≤16/d^2-1:=(by have h1:d^2≤1:=(by nlinarith);have h2:16/d^2≥16:=(P2 (Qw e)).mpr (by linarith);linarith);constructor;{intro h5;have h0:4/(1+‖z‖^2)<(d/2)^2:=(by rw[<-l z];nlinarith[B8 (o z+f),Q1 e]);rw[J2 (by positivity)]at h0;have n:16/d^2-1<‖z‖^2:=(by have h1:16< d^2*(1+‖z‖^2):=(by linarith);have h2:16/d^2<1+‖z‖^2:=(Jr (Qw e)).mpr h1;linarith);have g:0<‖z‖:=(by nlinarith[B8 z]);exact(Jm g).mpr n}
 . intro n;have g:0<‖z‖:=M6 (Kx _) n;have h3:16/d^2-1<‖z‖^2:=(Jm g).mp n
   have h1:16< d^2*(1+‖z‖^2):=
    (Jr (Qw e)).mp (by linarith:16/d^2<1+‖z‖^2)
   have h2:‖o z+f‖^2<(d/2)^2:=(by rw[l z,J2 (by positivity)];linarith);nlinarith[B8 (o z+f),Q1 e]
open Classical in
private lemma jq {m j:D5}{e:A6 (G (m+2))}(h0:(0:G (m+2))∈M (H C (e:A5 (G (m+2))))){d:a3 C (G (m+2))}(km:F0 C d+(j+3)=m+2){q h5:G (m+2)}(kc:D2 e q=d){h4:E5 (m+2)}(ho:h4∈N e q):∃h8:G (m+2),h8∈dᗮ/\‖h8‖=1/\h8≠-h5/\h4 h8=0/\∀g∈N e q,g≠h4->g h8<0:=by
 have hr:=(Q.mp ho).1;have k5:=(Q.mp ho).2;obtain⟨k7,_,hn,hh⟩:=K7 (by omega) h0 hr;let w:=k7-q;have he:h4 w=0:=(by dsimp only[w];rw[E7,hn,k5,T4]);have h7:∀g∈N e q,g≠h4->g w<0:=(λg l hj=>by dsimp only[w];rw[E7,(Q.mp l).2];linarith[hh g (Q.mp l).1 hj])
 have hg:¬(U h4≤ d⊔B6 C {h5}):=λk2=>by
  have h1:=jy k2;have h2:=P9 d (B6 C {h5})
  have h3:F0 C (B6 C {h5})≤1:=
   (g8 (R:=C) ({h5}:A5 _)).trans (by simp)
  have kg:F0 C (U h4)=m+1:=by
   have k6:X5 h4=⊤:=by
    obtain⟨x0,kh⟩:∃x0,h4 x0≠0:=by
     by_contra hd;push Not at hd;exact F2 (by omega) (F3.mp hr) (R6 hd)
    rw[eq_top_iff];intro r _;exact⟨(r/h4 x0)•x0,by rw[X,P,N2 _ kh]⟩
   have ki:=m8 h4;rw[k6,f0,w5,C9]at ki;omega
  omega
 obtain⟨n,hu,hx⟩:∃n∈U h4,n∉d⊔B6 C {h5}:=by
  by_contra hd;push Not at hd;exact hg hd
 let hk:=(N e q).erase h4
 obtain⟨hb,k0,k8⟩:∃s:C,0< s/\∀g∈hk,g (w+s•n)<0:=by
  rcases hk.eq_empty_or_nonempty with hE|kk;{exact⟨1,U2,λg l=>by rw[hE]at l;exact absurd l (L8 _)⟩}
  . let s0:=hk.inf' kk (λg=>(-g w)/(2*H9 g*(‖n‖+1)))
    have ka:0< s0:=by
     rw[S0];intro g l
     exact M3 (neg_pos.mpr (h7 g (V1 l) (Z5 l)))
      (I3 (I3 S7 (H5 g)) (by linarith[B8 n]))
    refine⟨s0,ka,λg l=>?_⟩;have k2:=X8 (f:=λg=>(-g w)/(2*H9 g*(‖n‖+1))) l
    have kf:0<2*H9 g*(‖n‖+1):=
     I3 (I3 S7 (H5 g)) (by linarith[B8 n])
    have kd:=(P2 kf).mp k2
    have kj:g n≤ H9 g*(‖n‖+1):=by
     have h1:g n≤ H9 g*‖n‖:=(f7 _).trans (M9 g n)
     have h2:H9 g*‖n‖≤ H9 g*(‖n‖+1):=
      E4 (by linarith) (H5 g).le
     exact h1.trans h2
    have kn:g w<0:=h7 g (V1 l) (Z5 l);have kl:s0*g n≤(-g w)/2:=(by have h1:s0*g n≤ s0*(H9 g*(‖n‖+1)):=E4 kj ka.le;have h2:2*(s0*(H9 g*(‖n‖+1)))≤ -g w:=(by have hz:2*(s0*(H9 g*(‖n‖+1)))=s0*(2*H9 g*(‖n‖+1)):=(by ring);rw[hz];exact kd);linarith);rw[B4,X,P];linarith
 let o:=if w∈d⊔B6 C {h5} then w+hb•n else w
 have hl:o∉d⊔B6 C {h5}:=by
  dsimp only[o];split_ifs with kb
  . intro hp;have:hb•n=(w+hb•n)-w:=by abel
    have k1:hb•n∈d⊔B6 C {h5}:=this▸m3 _ hp kb;have k4:n∈d⊔B6 C {h5}:=(by have:=I6 _ hb⁻¹ k1;rwa[F8,E8 k0.ne',H4]at this);exact hx k4
  {exact kb}
 have hq:h4 o=0:=(by dsimp only[o];split_ifs;{rw[B4,X,he,O2.mp hu,Z2,I4]};{exact he});have hi:∀g∈N e q,g≠h4->g o<0:=(λg l hj=>by dsimp only[o];split_ifs;{exact k8 g (J5.mpr ⟨hj,l⟩)};{exact h7 g l hj});let h6:=dᗮ.starProjection o;have k9:h6∈dᗮ:=S6 (dᗮ.orthogonalProjectionOnto o);have hc:o-h6∈d:=(by have h1:h6=o-d.starProjection o:=Q5 o;have h2:o-h6=d.starProjection o:=(by rw[h1];abel);rw[h2];exact S6 (d.orthogonalProjectionOnto o));have hf:h6∉d⊔B6 C {h5}:=(λhp=>by have:o=(o-h6)+h6:=(by abel);exact hl (this▸L4 _ (i9 hc) hp));have hw:h6≠0:=(λh0'=>hf (h0'▸O4 _));have h9:0<‖h6‖:=norm_pos_iff.mpr hw;let h8:=‖h6‖⁻¹•h6;have k3:‖h8‖=1:=by dsimp only[h8];rw[C5,W (inv_nonneg.mpr h9.le),E8 h9.ne']
 have hv:h8≠-h5:=λhz=>by
  apply hf;have h1:=C3 (‖h6‖•·) hz
  dsimp only[h8]at h1;rw[F8,H0 h9.ne',H4,Qb]at h1;exact Y2 (h1▸vx _ (I6 _ _ (I9 rfl)))
 refine⟨h8,I6 _ _ k9,k3,hv,?_,?_⟩
 . have h0':h4 (o-h6)=0:=(I8.mp (kc.symm▸hc)) h4 ho;rw[E7,hq]at h0';have ke:h4 h6=0:=by linarith
   dsimp only[h8];rw[X,P,ke,L7]
 {intro g l hj;have h0':g (o-h6)=0:=(I8.mp (kc.symm▸hc)) g l;rw[E7]at h0';dsimp only[h8];rw[X,P];exact S3 (inv_pos.mpr h9) (by linarith[hi g l hj])}
open Classical in
private lemma xq {m j:D5}{d:A6 (G (m+2))}{n:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(hf:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(l4:∀v∈d,-v∈d)(hq:I7 (H C (d:A5 (G (m+2)))) n)(uj:∀q∈H C (d:A5 (G (m+2))),m+2-F0 C (D2 d q)< j+3->∃g:A6 (G (m+2)),J9 h0 hf hq q g){p:G (m+2)}(uy:p∈H C (d:A5 (G (m+2))))(un:m+2-F0 C (D2 d p)=j+3):∃g:A6 (G (m+2)),J9 h0 hf hq p g:=by
 let f:=H C (d:A5 (G (m+2)));let Λ:=o1 h0 hf hq;let e:=D2 d p;have r1:F0 C e≤ m+2:=(by simpa[C9]using zs e);have lf:F0 C e+(j+3)=m+2:=by dsimp only[e]at r1 ⊢;omega
 have s4:(N d p).Nonempty:=by
  by_contra hE;rw[U5]at hE;have tf:e=⊤:=by ext x;simp[e,I8,hE]
  have va:F0 C e=m+2:=(by rw[tf,f0,C9]);omega
 let k2:G (m+2):=eᗮ.starProjection (-p);have qe:k2∈eᗮ:=S6 (eᗮ.orthogonalProjectionOnto (-p));have lr:k2∈F4 (N d p):=(by intro h8 h5;have sr : -p-k2∈e:=(by have h1:k2 = -p-e.starProjection (-p):=Q5 (-p);have h2 : -p-k2=e.starProjection (-p):=(by rw[h1];abel);rw[h2];exact S6 (e.orthogonalProjectionOnto (-p)));have h0':h8 (-p-k2)=0:=(I8.mp sr) h8 h5;rw[E7,G4,(Q.mp h5).2]at h0';linarith);have q6:k2≠0:=(by obtain⟨h8,h5⟩:=s4;intro h0';have:=lr h8 h5;rw[h0',y5]at this;linarith);have ks:0<‖k2‖:=norm_pos_iff.mpr q6;let h9:G (m+2):=‖k2‖⁻¹•k2;have pe:h9∈eᗮ:=I6 _ _ qe;have pm:‖h9‖=1:=(by dsimp only[h9];rw[C5,W (inv_nonneg.mpr ks.le),E8 ks.ne']);have r0:h9∈F4 (N d p):=(λh8 h5=>by dsimp only[h9];rw[X,P];exact S3 (inv_pos.mpr ks) (lr h8 h5))
 obtain⟨σ,k8,tz,kr,lw,pz,k1,ll,kd⟩:=
  je e lf h9 pe pm
 let kh:A5 (G (m+2)):=(eᗮ : A5 (G (m+2)))∩Zw 0 1
 have ly:C4 kh:=
  (Jn (0:G (m+2)) 1).inter_left (Submodule.closed_of_finiteDimensional eᗮ)
 have rk:kh⊆⋃u∈kh,A7 u (c8 d u/2):=λu hu=>
  E6 hu (G8 (Q1 (m1 d u)))
 obtain⟨v7,qu,l8,qn⟩:=
  ly.elim_finite_subcover_image (λu _=>R9) rk
 let pj:A6 (G (m+2)):=l8.toFinset;have qt:∀{u},u∈pj->u∈kh:=(λ{u} hu=>qu (l8.mem_toFinset.mp hu));have p1:kh⊆⋃u∈pj,A7 u (c8 d u/2):=(by intro u hu;obtain⟨v,um,uk⟩:=mem_iUnion₂.mp (qn hu);exact E6 (l8.mem_toFinset.mpr um) uk);have rg:pj.Nonempty:=(by have sy:h9∈kh:=⟨pe,by simpa[g4,B5]using pm⟩;obtain⟨u,uw,_⟩:=mem_iUnion₂.mp (p1 sy);exact⟨u,uw⟩);let h6:C:=min (min (c8 d (-h9)) 1) (pj.inf' rg (λu=>c8 d u/2));have h4:0< h6:=(by refine O9 (O9 (m1 d (-h9)) U2) ?_;rw[S0];intro u _;exact Q1 (m1 d u));have hk:h6≤ c8 d (-h9):=(E2 _ _).trans (E2 _ _);have p6:h6≤1:=(E2 _ _).trans (D6 _ _)
 have pt:∀u∈pj,h6≤ c8 d u/2:=λu hu=>
  (D6 _ _).trans (X8 _ hu)
 have pk:∀(x u:G (m+2)),x∈f->D2 d x=e->u∈kh->u∈S9 (N d x)->∃ε : C,0< ε/\x + ε•u∈f/\N d (x + ε•u)=(N d x).filter (λh8=>h8 u=0)/\∃g:A6 (G (m+2)),J9 h0 hf hq (x + ε•u) g:=by
  intro x u pq ry qh lq;obtain⟨ε,ke,rv,k4⟩:=Qq h0 pq lq
  have tu:e< D2 d (x + ε•u):=by
   rw[lt_iff_le_and_ne];refine⟨λw hw=>?_,λqg=>?_⟩;{rw[I8,k4];intro h8 h5;exact(I8.mp (ry.symm▸hw)) h8 (B.mp h5).1}
   . have tb:u∈D2 d (x + ε•u):=by
      rw[I8,k4];intro h8 h5;exact(B.mp h5).2
     have u8:u∈e:=qg▸tb;have h0':E1 C u u=0:=qh.1 u u8;rw[G2]at h0';have uv:‖u‖=1:=(by simpa[g4,B5]using qh.2);rw[uv]at h0';norm_num at h0'
  have uu:F0 C e< F0 C (D2 d (x + ε•u)):=
   w9 tu
  have sg:m+2-F0 C (D2 d (x + ε•u))< j+3:=(by omega);obtain⟨g,hC⟩:=uj (x + ε•u) rv sg;exact⟨ε,ke,rv,k4,g,hC⟩
 have pf:∀{x u:G (m+2)} {ln lo:C} {r8 rn:A6 (G (m+2))},x∈f->0< ln->0< lo->N d (x+ln•u)=(N d x).filter (λh8=>h8 u=0)->N d (x+lo•u)=(N d x).filter (λh8=>h8 u=0)->J9 h0 hf hq (x+ln•u) r8->
  J9 h0 hf hq (x+lo•u) rn->r8=rn:=by
  intro x u ln lo r8 rn pq sv t6 uq us ux uz;let tp:=min ln lo;have qp:0< tp:=O9 sv t6;have h1:=w7 h0 hf l4 hq pq qp (E2 _ _) uq ux;have h2:=w7 h0 hf l4 hq pq qp (D6 _ _) us uz;exact b0 h0 hf l4 hq h1 h2
 let k5:G (m+2)->G (m+2)->A6 (G (m+2)):=λx u=>
  if h:x∈f/\D2 d x=e/\u∈kh/\u∈S9 (N d x) then
   (pk x u h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.2.2.2.choose
  else ∅
 have hj:∀{x u:G (m+2)},x∈f->D2 d x=e->u∈kh->u∈S9 (N d x)->∃ε : C,0< ε/\x + ε•u∈f/\N d (x + ε•u)=(N d x).filter (λh8=>h8 u=0)/\J9 h0 hf hq (x + ε•u) (k5 x u):=by
  intro x u pq ry qh lq
  have ta:x∈f/\D2 d x=e/\u∈kh/\u∈S9 (N d x):=
   ⟨pq,ry,qh,lq⟩
  dsimp only[k5];rw[x6 ta];have rq:=(pk x u pq ry qh lq).choose_spec;exact⟨_,rq.1,rq.2.1,rq.2.2.1,rq.2.2.2.choose_spec⟩
 let hg:G (m+2)->G (j+2)->Prop:=λo y=>
  o∈Λ/\p-o∈f/\D2 d (p-o)=e/\σ y∈S9 (N d (p-o))
 let kk:G (m+2)->G (j+2)->A6 (G (m+2)):=λo y=>
  (k5 (p-o) (σ y)).image (λτ=>o + τ)
 have he:∀y:G (j+2),σ y∈kh:=λy=>
  ⟨(kr y).1,by simpa[g4,B5]using (kr y).2.1⟩
 have hc:∀{o hp:G (m+2)},o∈Λ->p-o∈f->D2 d (p-o)=e->hp∈kh->hp∈S9 (N d (p-o))->
  let la:=(k5 (p-o) hp).image (λτ=>o + τ)
  (∀ν∈la,ν∈Λ/\p - ν∈f/\D2 d (p - ν)=e/\hp∈S9 (N d (p - ν))) /\
  (∀y:G (j+2),σ y∈A7 hp (c8 d hp)->∃ν∈la,hg ν y) /\
  (∀y:G (j+2),σ y∈A7 hp (c8 d hp)->∀ν∈la,hg ν y->kk ν y=la.filter (λτ=>hg τ y)):=by
  intro o hp th r3 t0 p7 kq la;obtain⟨ε,ke,_,k4,hC⟩:=hj r3 t0 p7 kq;have p8:=V6 h0 hf l4 hq r3 ke k4 hC;have lb:=n1 h0 hf l4 hq r3 ke k4 hC
  have l2:∀ν∈la,ν∈Λ/\p - ν∈f/\D2 d (p - ν)=e/\hp∈S9 (N d (p - ν)):=by
   intro ν po;obtain⟨τ,kg,rfl⟩:=B0.mp po;have kn:p-(o + τ)=(p-o) - τ:=by abel
   rw[kn];obtain⟨qz,ri,rj,_⟩:=p8 τ kg;exact⟨L4 _ th (hC.2.1 τ kg),qz,ri.trans t0,rj⟩
  refine⟨l2,λy hy=>?_,λy hy ν po ku=>?_⟩
  . obtain⟨τ,kg,u1⟩:=lb.2.1 (σ y) hy;have lu:o + τ∈la:=B0.mpr ⟨τ,kg,rfl⟩;have ho:=l2 (o + τ) lu;have kn:p-(o + τ)=(p-o) - τ:=by abel
    exact⟨o + τ,lu,ho.1,ho.2.1,ho.2.2.1,kn▸u1⟩
  . obtain⟨τ,kg,rfl⟩:=B0.mp po;have kn:p-(o + τ)=(p-o) - τ:=by abel
    obtain⟨v8,uh,u7,v0⟩:=lb.2.2 (σ y) hy τ kg (kn▸ku.2.2.2);obtain⟨v9,u2,_,t8,tx⟩:=hj ku.2.1 ku.2.2.1 (he y) ku.2.2.2;rw[kn]at t8 tx;have ue:k5 (p-(o + τ)) (σ y)=((k5 (p-o) hp).filter (λkb=>σ y∈S9 (N d ((p-o)-kb)))).image (λkb=>kb - τ):=(by rw[kn];exact pf (p8 τ kg).1 u2 uh t8 u7 tx v0);dsimp only[kk];rw[ue];ext z;simp only[B0,B];constructor
    . rintro⟨_,⟨kb,⟨qc,te⟩,rfl⟩,rfl⟩;have tj:o + τ + (kb - τ)=o+kb:=by abel
      rw[tj];have rz:o+kb∈la:=B0.mpr ⟨kb,qc,rfl⟩;have ho:=l2 (o+kb) rz;have hsub':p-(o+kb)=(p-o)-kb:=by abel
      exact⟨rz,ho.1,ho.2.1,ho.2.2.1,hsub'▸te⟩
    . rintro⟨rz,_,_,_,ut⟩;obtain⟨kb,qc,rfl⟩:=B0.mp rz;have hsub':p-(o+kb)=(p-o)-kb:=by abel
      exact⟨kb - τ,⟨kb,⟨qc,hsub'▸ut⟩,rfl⟩,by abel⟩
 have l5:∀o y,hg o y->o∈kk o y/\∀ν∈kk o y,hg ν y:=by
  intro o y hd;obtain⟨ε,ke,_,k4,hC⟩:=hj hd.2.1 hd.2.2.1 (he y) hd.2.2.2;have p8:=V6 h0 hf l4 hq hd.2.1 ke k4 hC;refine⟨B0.mpr ⟨0,hC.1,I4 o⟩,λν po=>?_⟩;obtain⟨τ,kg,rfl⟩:=B0.mp po;have kn:p-(o + τ)=(p-o) - τ:=by abel
  obtain⟨qz,ri,rj,_⟩:=p8 τ kg;exact⟨L4 _ hd.1 (hC.2.1 τ kg),kn▸qz,kn▸(ri.trans hd.2.2.1),kn▸rj⟩
 have kx:∀o y,hg o y->∃g:A6 (G (m+2)),kk o y=g.filter (λν=>hg ν y)/\(∀z∈A7 y (h6/2),∃ν∈g,hg ν z)/\(∀z∈A7 y (h6/2),∀ν∈g,hg ν z->kk ν z=g.filter (λτ=>hg τ z)):=by
  intro o y hd;obtain⟨hp,rs,ru⟩:=mem_iUnion₂.mp (p1 (he y));have p7:hp∈kh:=qt rs
  have q0 : σ y∈A7 hp (c8 d hp):=
   Q2 (vv (m1 d hp).le) ru
  have kq:hp∈S9 (N d (p-o)):=(by intro h8 h5;by_contra qs;push Not at qs;have:=(e2 d q0 (Q.mp h5).1).2 qs;linarith[hd.2.2.2 h8 h5]);have lb:=hc hd.1 hd.2.1 hd.2.2.1 p7 kq
  have lz:∀z∈A7 y (h6/2),σ z∈A7 hp (c8 d hp):=by
   intro z hz;rw[A4,B9]at hz ru ⊢;have h1:‖σ z - σ y‖< h6:=(lw z y).trans_lt (by linarith);have h2:h6≤ c8 d hp/2:=pt hp rs;have h3 : σ z-hp=(σ z - σ y)+(σ y-hp):=by abel
   rw[h3];exact(T0 _ _).trans_lt (by linarith)
  have sp:o∈(k5 (p-o) hp).image (λτ=>o + τ):=(by obtain⟨_,_,_,_,hC⟩:=hj hd.2.1 hd.2.2.1 p7 kq;exact B0.mpr ⟨0,hC.1,I4 o⟩);refine⟨(k5 (p-o) hp).image (λτ=>o + τ),lb.2.2 y q0 o sp hd,λz hz=>lb.2.1 z (lz z hz),λz hz=>lb.2.2 z (lz z hz)⟩
 have kw:∀o y,hg o y->∃δ : C,0< δ/\∀z∈A7 y δ,∃ν∈kk o y,hg ν z:=(by intro o y hd;have lb:=hc hd.1 hd.2.1 hd.2.2.1 (he y) hd.2.2.2;refine⟨c8 d (σ y)/2,Q1 (m1 d (σ y)),λz hz=>?_⟩;have u5 : σ z∈A7 (σ y) (c8 d (σ y)):=(by rw[A4,B9]at hz ⊢;exact(lw z y).trans_lt (by linarith));exact lb.2.1 z u5);have pa:hg 0 0:=⟨O4 _,by simpa using uy,by simp[e],λh8 h5=>by rw[N0]at h5;rw[tz];exact(r0 h8 h5).le⟩
 obtain⟨Φ,rc,hi,_,li⟩:=
  e9 (Q1 h4) l5 kx kw pa
 let rp:C:=4/h6;let k7:G (j+2):=(rp+2)•C2 0 (1:C);have q8:‖k7‖=rp+2:=by dsimp only[k7];rw[C5,W (by dsimp only[rp];positivity),xm,Kk,L5]
 have ky : σ k7∈A7 (-h9) (h6/2):=by
  rw[A4,B9,Qn];have vb:=pz k7;have v4:(4/h6)^2<1+‖k7‖^2:=by rw[q8];dsimp only[rp];nlinarith[M3 (show (0:C)<4 by norm_num) h4]
  have vc:4/(1+‖k7‖^2)<(h6/2)^2:=by
   rw[J2 (by positivity)];have h1:(h6/2)^2*(4/h6)^2=4:=by field_simp[h4.ne'];ring
   nlinarith[Qw (Q1 h4)]
  nlinarith[B8 (σ k7+h9),Q1 h4]
 obtain⟨p2,kj,tl⟩:=hi k7
 have hx : -h9∈kh:=
  ⟨vx _ pe,by simpa[g4,B5,i3]using pm⟩
 have l9 : σ k7∈A7 (-h9) (c8 d (-h9)):=
  Q2 (f9 (vv h4.le) hk) ky
 have kc : -h9∈S9 (N d (p-p2)):=(by intro h8 h5;by_contra qs;push Not at qs;have:=(e2 d l9 (Q.mp h5).1).2 qs;linarith[kj.2.2.2 h8 h5]);let hl:A6 (G (m+2)):=(k5 (p-p2) (-h9)).image (λτ=>p2 + τ);have hb:=hc kj.1 kj.2.1 kj.2.2.1 hx kc
 have p3:∀y:G (j+2),σ y∈A7 (-h9) (h6/2)->Φ y=hl.filter (λν=>hg ν y):=by
  intro y hy;have l7:∀z:G (j+2),σ z∈A7 (-h9) (h6/2)↔W0 (16/h6^2-1)<‖z‖:=xf pz h4 p6;let R0:=W0 (16/h6^2-1)
  obtain⟨ss,st,t2,ts,tc,tv,tr⟩:=
   ve (Kx _) ((l7 k7).mp ky) ((l7 y).mp hy)
  have lh:∀a b:G (j+2),(∀t∈D8 (0:C) 1,R0<‖(1-t)•a+t•b‖)->Φ a=hl.filter (λν=>hg ν a)->Φ b=hl.filter (λν=>hg ν b):=by
   intro a b rd ha;let γ : C->G (j+2):=λt=>(1-t)•a+t•b
   have l0:L2 γ:=
    ((continuous_const.sub D3).smul A9).add (continuous_id.smul A9)
   have lm:=e3 (Q1 h4) kx kw hi li l0
   have r9:T2 hg kk γ (λt=>hl.filter (λν=>hg ν (γ t))):=by
    refine⟨λt ht=>?_,λt ht=>?_⟩
    . have pg:=Q2 (f9 (vv h4.le) hk)
       ((l7 (γ t)).mpr (rd t ht))
      obtain⟨ν,lu,ku⟩:=hb.2.1 (γ t) pg;exact⟨ν,ku,(hb.2.2 (γ t) pg ν lu ku).symm⟩
    . have pg:=Q2 (f9 (vv h4.le) hk)
       ((l7 (γ t)).mpr (rd t ht))
      obtain⟨ν,lu,ku⟩:=hb.2.1 (γ t) pg;obtain⟨ql,s3,u4⟩:=kw ν (γ t) ku;obtain⟨δ,ph,tq⟩:=zv.mp l0 t ql s3;refine⟨δ,ph,λs hs uo=>?_⟩
      have rl : γ s∈A7 (γ t) ql:=
       A4.mpr (tq s (by simpa[b2]using uo))
      obtain⟨τ,ug,t1⟩:=u4 (γ s) rl
      have q4 : τ∈hl.filter (λkb=>hg kb (γ t)):=
       (hb.2.2 (γ t) pg ν lu ku)▸ug
      have kg : τ∈hl:=(B.mp q4).1
      have u3:=Q2 (f9 (vv h4.le) hk)
       ((l7 (γ s)).mpr (rd s hs))
      exact⟨τ,q4,t1,(hb.2.2 (γ s) u3 τ kg t1).symm⟩
   have r4 : Φ (γ 0)=hl.filter (λν=>hg ν (γ 0)):=(by simpa[γ]using ha);have rf:=b7 (Q1 h4) l5 kx l0 lm r9 r4 1 ⟨K2,a5 1⟩;simpa[γ]using rf
  have s1:p2∈hl:=by obtain⟨_,_,_,_,hC⟩:=hj kj.2.1 kj.2.2.1 hx kc;exact B0.mpr ⟨0,hC.1,I4 p2⟩
  have sa : Φ k7=hl.filter (λν=>hg ν k7):=
   tl.trans (hb.2.2 k7 l9 p2 s1 kj)
  exact lh t2 y tr (lh st t2 tv (lh ss st tc (lh k7 ss ts sa)))
 let l:A5 (G (m+2)):=kh∩{u:G (m+2)|h6/2≤‖u+h9‖}
 have sb:C4 l:=
  ly.inter_right (X2 A9 (continuous_id.add A9).norm)
 have pv:∀u∈l,u≠-h9:=(λu hu qg=>by have v1:h6/2≤‖u+h9‖:=hu.2;rw[qg,Js,x3]at v1;linarith[Q1 h4])
 have kp:∀h7:G (j+2),∀y:G (j+2),y∈A7 h7 (min (c8 d (σ h7)/2) (h6/2))->Φ y=(Φ h7).filter (λν=>hg ν y):=by
  intro h7 y hy;obtain⟨kz,hn,kl⟩:=hi h7;have lb:=hc hn.1 hn.2.1 hn.2.2.1 (he h7) hn.2.2.2;let γ : C->G (j+2):=λt=>(1-t)•h7+t•y
  have l0:L2 γ:=
   ((continuous_const.sub D3).smul A9).add (continuous_id.smul A9)
  have lm:=e3 (Q1 h4) kx kw hi li l0
  have r6:∀t∈D8 (0:C) 1,γ t∈A7 h7 (min (c8 d (σ h7)/2) (h6/2)):=
   λt ht=>(convex_ball _ _) (G8 (O9 (Q1 (m1 d (σ h7))) (Q1 h4)))
    hy (by linarith[ht.2]) ht.1 (by ring)
  have qj:∀z∈A7 h7 (min (c8 d (σ h7)/2) (h6/2)),σ z∈A7 (σ h7) (c8 d (σ h7)):=by intro z hz;rw[A4,B9]at hz ⊢;exact(lw z h7).trans_lt (by linarith[D9 hz (E2 _ _)])
  have q3:=g2 (r:=min (c8 d (σ h7)/2) (h6/2)) kw
   (λz hz=>lb.2.1 z (qj z hz)) (λz hz=>lb.2.2 z (qj z hz)) l0 r6
  have lg : Φ h7=(k5 (p-kz) (σ h7)).image (λτ=>kz + τ):=kl;rw[<-lg]at q3;have r4 : Φ (γ 0)=(Φ h7).filter (λν=>hg ν (γ 0)):=(by have ub : γ 0=h7:=(by simp[γ]);rw[ub];ext ν;simp only[B];exact⟨λh=>⟨h,(l5 kz h7 hn).2 ν (kl▸h)⟩,And.left⟩);have rf:=b7 (Q1 h4) l5 kx l0 lm q3 r4 1 ⟨K2,a5 1⟩;simpa[γ]using rf
 have qd:C4 (k8 '' l):=
  sb.image_of_continuousOn λu hu=>
   (kd u hu.1.1 (by simpa[g4,B5]using hu.1.2) (pv u hu)).continuousWithinAt
 have qv:k8 '' l⊆⋃y∈k8 '' l,A7 y (min (c8 d (σ y)/2) (h6/2)):=
  λy hy=>E6 hy (G8 (O9 (Q1 (m1 d (σ y))) (Q1 h4)))
 obtain⟨v6,_,lx,qo⟩:=
  qd.elim_finite_subcover_image (λy _=>R9) qv
 let sx:A6 (G (j+2)):=lx.toFinset;have qx:k8 '' l⊆⋃y∈sx,A7 y (min (c8 d (σ y)/2) (h6/2)):=(by intro y hy;obtain⟨yi,uf,u0⟩:=mem_iUnion₂.mp (qo hy);exact E6 (lx.mem_toFinset.mpr uf) u0);let p4:A6 (G (m+2)):=hl∪sx.biUnion Φ;have hv:∀o∈p4,o∈Λ/\p-o∈f/\D2 d (p-o)=e:=by intro o k3;rcases i5.mp k3 with hS|hY;{have h1:=hb.1 o hS;exact⟨h1.1,h1.2.1,h1.2.2.1⟩};{obtain⟨h7,_,qb⟩:=y4.mp hY;obtain⟨kz,hn,kl⟩:=hi h7;have h1:=(l5 kz h7 hn).2 o (kl▸qb);exact⟨h1.1,h1.2.1,h1.2.2.1⟩}
 have ka:∀y:G (j+2),Φ y⊆p4:=by
  intro y;by_cases hs : σ y∈A7 (-h9) (h6/2);{rw[p3 y hs];exact(Y7 _ _).trans Finset.subset_union_left}
  . have tt : σ y∈l:=by
     refine⟨he y,?_⟩;rw[A4,B9,Qn,not_lt]at hs;exact hs
    have si:y∈k8 '' l:=⟨σ y,tt,ll y⟩;obtain⟨h7,tm,sh⟩:=mem_iUnion₂.mp (qx si);rw[kp h7 y sh]
    exact(Y7 _ _).trans
     ((Finset.subset_biUnion_of_mem Φ tm).trans Finset.subset_union_right)
 have ko:∀o∈p4,∀y:G (j+2),σ y∈F4 (N d (p-o))->hg o y/\kk o y={o}:=(by intro o k3 y pc;have ho:=hv o k3;have hd:hg o y:=⟨ho.1,ho.2.1,ho.2.2,λh8 h5=>(pc h8 h5).le⟩;refine⟨hd,?_⟩;obtain⟨ε,ke,rv,k4,hC⟩:=hj ho.2.1 ho.2.2 (he y) hd.2.2.2;have qi:N d ((p-o) + ε•σ y)=∅:=(by rw[k4,Finset.filter_eq_empty_iff];intro h8 h5;exact(pc h8 h5).ne);have s2:J9 h0 hf hq ((p-o) + ε•σ y) {0}:=(by refine⟨by simp,λτ qw=>by rw[S.mp qw];exact O4 _,λτ qw=>by rw[S.mp qw,N0];exact rv,λu=>⟨0,by simp,λh8 h5=>by rw[N0,qi]at h5;exact absurd h5 (L8 _)⟩,λv2 h1 v3 h2 t5=>absurd ((S.mp h1).trans (S.mp h2).symm) t5,λτ qw h8 h5=>by rw[S.mp qw,N0,qi]at h5;exact absurd h5 (L8 _)⟩);have s8:k5 (p-o) (σ y)={0}:=b0 h0 hf l4 hq hC s2;dsimp only[kk];rw[s8];simp)
 have kf:∀o∈p4,∀y:G (j+2),σ y∈F4 (N d (p-o))->Φ y={o}:=by
  intro o k3 y pc;have ho:=hv o k3
  have ro:∃hh:G (j+2),σ hh∈F4 (N d (p-o))/\Φ hh={o}:=by
   rcases i5.mp k3 with hS|hY
   . obtain⟨lk,pl,pn,lj,k9,km⟩:=
      c9 lf (Q1 h4) ho.2.2 hx.1
       (by simpa[g4,B5]using hx.2) (hb.1 o hS).2.2.2
     let hh:=k8 lk;have k6 : σ hh=lk:=k1 lk pl pn lj;have l6 : Φ hh=hl.filter (λν=>hg ν hh):=p3 hh (k6▸k9);have lp:=ko o k3 hh (k6▸km)
     have kt : σ hh∈A7 (-h9) (c8 d (-h9)):=
      Q2 (f9 (vv h4.le) hk) (k6▸k9)
     have l3:=hb.2.2 hh kt o hS lp.1;exact⟨hh,k6▸km,l6.trans (l3.symm.trans lp.2)⟩
   . obtain⟨h7,_,qb⟩:=y4.mp hY;obtain⟨kz,hn,kl⟩:=hi h7;have qm:hg o h7:=(l5 kz h7 hn).2 o (kl▸qb);let sm:=min (c8 d (σ h7)/2) (h6/2);have ra:0< sm:=O9 (Q1 (m1 d (σ h7))) (Q1 h4)
     obtain⟨δ,ph,s7⟩:=z2.mp
      (kd (σ h7) (kr h7).1 (kr h7).2.1 (kr h7).2.2) sm ra
     obtain⟨lk,pl,pn,lj,k9,km⟩:=
      c9 lf (O9 ph (m1 d (σ h7))) ho.2.2
       (kr h7).1 (kr h7).2.1 qm.2.2.2
     let hh:=k8 lk;have k6 : σ hh=lk:=k1 lk pl pn lj;have q5:hh∈A7 h7 sm:=(by rw[A4,<-ll h7];exact s7 (D9 (A4.mp k9) (E2 _ _)));have l6 : Φ hh=(Φ h7).filter (λν=>hg ν hh):=kp h7 hh q5;have tn:=hc hn.1 hn.2.1 hn.2.2.1 (he h7) hn.2.2.2;have lp:=ko o k3 hh (k6▸km)
     have kt : σ hh∈A7 (σ h7) (c8 d (σ h7)):=
      Q2 (D6 _ _) (k6▸k9)
     have lg : Φ h7=(k5 (p-kz) (σ h7)).image (λτ=>kz + τ):=kl;have l3:=tn.2.2 hh kt o (lg▸qb) lp.1;rw[<-lg]at l3;exact⟨hh,k6▸km,l6.trans (l3.symm.trans lp.2)⟩
  obtain⟨hh,rh,l6⟩:=ro
  exact w2 lf kr k1 ll kd
   (Q1 h4) l5 kx kw hi li ho.2.2 (ko o k3) rh pc l6
 refine⟨p4,?_,λo k3=>(hv o k3).1,λo k3=>(hv o k3).2.1,?_,?_,?_⟩
 .
  exact ka 0 (rc.symm▸(l5 0 0 pa).1)
 .
  intro u;let k0:G (m+2):=eᗮ.starProjection u;have r7:u-k0∈e:=(by have h1:k0=u-e.starProjection u:=Q5 u;have h2:u-k0=e.starProjection u:=(by rw[h1];abel);rw[h2];exact S6 (e.orthogonalProjectionOnto u))
  have p5:∀o∈p4,u∈S9 (N d (p-o))↔k0∈S9 (N d (p-o)):=by
   intro o k3;have ui:=(hv o k3).2.2;constructor <;> (intro h h8 h5;have h0':h8 (u-k0)=0:=(I8.mp (ui.symm▸r7)) h8 h5;rw[E7]at h0';linarith[h h8 h5])
  by_cases so:k0=0;{refine⟨0,ka 0 (rc.symm▸(l5 0 0 pa).1),(p5 0 (ka 0 (rc.symm▸(l5 0 0 pa).1))).mpr ?_⟩;intro h8 _;rw[so,y5]}
  . have lc:0<‖k0‖:=norm_pos_iff.mpr so;let ki:=‖k0‖⁻¹•k0
    have px:ki∈kh:=
     ⟨I6 _ _ (S6 (eᗮ.orthogonalProjectionOnto u)),by simp[ki,C5,W (inv_nonneg.mpr lc.le),E8 lc.ne']⟩
    have s9:∃o∈p4,ki∈S9 (N d (p-o)):=by
     by_cases sl:ki = -h9
     . rw[sl]
       exact⟨p2,O6 _ (by
        obtain⟨_,_,_,_,hC⟩:=hj kj.2.1 kj.2.2.1 hx kc;exact B0.mpr ⟨0,hC.1,I4 p2⟩),kc⟩
     {let p9:=k8 ki;have u9 : σ p9=ki:=k1 ki px.1 (by simpa[g4,B5]using px.2) sl;obtain⟨o,hd,ud⟩:=hi p9;exact⟨o,ka p9 (ud.symm▸(l5 o p9 hd).1),u9▸hd.2.2.2⟩}
    obtain⟨o,t7,t9⟩:=s9;refine⟨o,t7,(p5 o t7).mpr λh8 h5=>?_⟩;have ti:k0=‖k0‖•ki:=by dsimp only[ki];rw[F8,H0 lc.ne',H4]
    rw[ti,X,P];exact S8 lc.le (t9 h8 h5)
 .
  intro o k3 ty t3 t5;rw[D7];intro u hu ur
  have s6:e⊔B6 C {h9}≠⊤:=λuc=>by
   have h1:=P9 e (B6 C {h9});rw[uc,f0,C9]at h1
   have h2:F0 C (B6 C {h9})≤1:=
    (g8 ({h9}:A5 _)).trans (by simp)
   omega
  obtain⟨w,⟨up,ul⟩,sw⟩:=N4
   ((Y0 _).inter (Y0 _)) ⟨u,hu,ur⟩
   ({0}:A6 (Fin 1)) (λ_=>e⊔B6 C {h9}) (λ_ _=>s6)
  let kv:=eᗮ.starProjection w;have tw:kv∈eᗮ:=S6 (eᗮ.orthogonalProjectionOnto w);have py:w-kv∈e:=(by have h1:kv=w-e.starProjection w:=Q5 w;have h2:w-kv=e.starProjection w:=(by rw[h1];abel);rw[h2];exact S6 (e.orthogonalProjectionOnto w));have pd:kv∉e⊔B6 C {h9}:=(λua=>by have:w=(w-kv)+kv:=(by abel);exact sw 0 (by simp) (this▸L4 _ (i9 py) ua));have sc:kv≠0:=(λh0'=>pd (h0'▸O4 _));have l1:0<‖kv‖:=norm_pos_iff.mpr sc;let p0:=‖kv‖⁻¹•kv;have su:‖p0‖=1:=by dsimp only[p0];rw[C5,W (inv_nonneg.mpr l1.le),E8 l1.ne']
  have s0:p0≠-h9:=λqg=>by
   apply pd;have h1:=C3 (‖kv‖•·) qg
   dsimp only[p0]at h1;rw[F8,H0 l1.ne',H4,Qb]at h1;exact Y2 (h1▸vx _ (I6 _ _ (I9 rfl)))
  let rx:=k8 p0;have tk : σ rx=p0:=k1 p0 (I6 _ _ tw) su s0;have t4:∀ν∈p4,w∈F4 (N d (p - ν))->σ rx∈F4 (N d (p - ν)):=(by intro ν po u6 h8 h5;have h0':h8 (w-kv)=0:=(I8.mp ((hv ν po).2.2.symm▸py)) h8 h5;rw[E7]at h0';rw[tk];dsimp only[p0];rw[X,P];exact S3 (inv_pos.mpr l1) (by linarith[u6 h8 h5]));have h1:=kf o k3 rx (t4 o k3 up);have h2:=kf ty t3 rx (t4 ty t3 ul);exact t5 (Zo (h1.symm.trans h2))
 .
  intro o k3 h8 h5;have ho:=hv o k3
  obtain⟨q1,q9,pr,q2,pw,qy⟩:=
   jq h0 lf ho.2.2 h5
  let hr:=k8 q1;have pb : σ hr=q1:=k1 q1 q9 pr q2
  have lv:hg o hr:=⟨ho.1,ho.2.1,ho.2.2,λsz td=>by
   rw[pb];by_cases h':sz=h8;· rw[h',pw]
   . exact(qy sz td h').le⟩
  obtain⟨pp,ld,rt⟩:=hi hr
  obtain⟨v5,tg,sf⟩:=z2.mp
   (kd q1 q9 pr q2)
   (min (c8 d q1/2) (h6/2)) (O9 (Q1 (m1 d q1)) (Q1 h4))
  obtain⟨rm,sk,sd,rb,qa,r2⟩:=
   c9 lf tg ho.2.2 q9 pr
    (pb▸lv.2.2.2)
  let ls:=k8 rm;have sj : σ ls=rm:=k1 rm sk sd rb;have s5 : Φ ls={o}:=kf o k3 ls (sj▸r2);have q7:ls∈A7 hr (min (c8 d (σ hr)/2) (h6/2)):=(by rw[pb,A4];exact sf (A4.mp qa));have qf:=kp hr ls q7;have pu:o∈(Φ hr).filter (λν=>hg ν ls):=(by rw[<-qf,s5];simp);have ps:o∈Φ hr:=(B.mp pu).1;have r5 : Φ hr=kk o hr:=(by have rr:=hc ld.1 ld.2.1 ld.2.2.1 (he hr) ld.2.2.2;have sn : Φ hr=(k5 (p-pp) (σ hr)).image (λτ=>pp + τ):=rt;have se:pp∈(k5 (p-pp) (σ hr)).image (λτ=>pp + τ):=(l5 pp hr ld).1;have h1:=rr.2.2 hr (G8 (m1 d (σ hr))) o (sn▸ps) lv;have h2:=rr.2.2 hr (G8 (m1 d (σ hr))) pp se ld;exact rt.trans (h2.trans h1.symm));obtain⟨ε,ke,_,k4,hC⟩:=hj ho.2.1 ho.2.2 (he hr) lv.2.2.2;have qr:h8∈N d ((p-o) + ε•σ hr-0):=(by rw[N0,k4,pb];exact B.mpr ⟨h5,pw⟩);have qk:P8 h0 hf hq h8∈k5 (p-o) (σ hr):=(by simpa using hC.2.2.2.2.2 0 hC.1 h8 qr);have qq:o+P8 h0 hf hq h8∈Φ hr:=(by rw[r5];exact B0.mpr ⟨P8 h0 hf hq h8,qk,rfl⟩);exact ka hr qq
private lemma w8 {m:D5}{d:A6 (G (m+2))}{f:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (d:A5 (G (m+2)))))(g:∀x,x∈H C (d:A5 (G (m+2)))↔-x∈H C (d:A5 (G (m+2))))(w:∀v∈d,-v∈d)(l:I7 (H C (d:A5 (G (m+2)))) f):∀p∈H C (d:A5 (G (m+2))),∃e:A6 (G (m+2)),J9 h0 g l p e:=by
 have h2:∀k:D5,∀p∈H C (d:A5 (G (m+2))),m+2-F0 C (D2 d p)=k->∃e:A6 (G (m+2)),J9 h0 g l p e:=by
  intro k
  induction k using xs with
  | _ k ih=>
   intro p o n;by_cases h1:k≤2;{exact zr h0 g w l o (n.symm▸h1)}
   . obtain⟨j,rfl⟩:∃j,k=j+3:=⟨k-3,by omega⟩
     exact xq h0 g w l
      (λq hq h3=>ih _ h3 q hq rfl) o n
 intro p o;exact h2 (m+2-F0 C (D2 d p)) p o rfl
open Classical in
private lemma lattice_tiling_of_venkov {m:D5}{e:A6 (G (m+2))}{g:A5 (G (m+2))}(h0:(0:G (m+2))∈M (H C (e:A5 (G (m+2)))))(l:∀x,x∈H C (e:A5 (G (m+2)))↔-x∈H C (e:A5 (G (m+2))))(hi:∀v∈e,-v∈e)(o:I7 (H C (e:A5 (G (m+2)))) g):I7 (H C (e:A5 (G (m+2)))) (o1 h0 l o:A5 (G (m+2))):=by
 let d:=H C (e:A5 (G (m+2)));let Λ:=o1 h0 l o;have py:C4 d:=e.finite_toSet.isCompact_convexHull (𝕜:=C)
 let hd:G (m+2)->A6 (G (m+2)):=λq=>
  if h:q∈d then (w8 h0 l hi o q h).choose else ∅
 have h8:∀{q:G (m+2)},q∈d->J9 h0 l o q (hd q):=(λ{q} hq=>by dsimp only[hd];rw[x6 hq];exact(w8 h0 l hi o q hq).choose_spec)
 have hw:∀q:G (m+2),q∈d->∃r:C,0< r/\(∀y∈A7 q r,∃j∈hd q,y-j∈d)/\(∀y∈A7 q r,∀j∈hd q,y-j∈d->hd (y-j)=((hd q).filter (λν=>y - ν∈d)).image (λν=>ν - j)):=by
  intro q hq;obtain⟨r,hr,_,pl,pc⟩:=x7 h0 l o (h8 hq)
  exact⟨r,hr,pl,λy hy j hb hg=>
   b0 h0 l hi o (h8 hg) (pc y hy j hb hg)⟩
 let he:G (m+2)->C:=λq=>
  if h:q∈d then (hw q h).choose else 1
 have hz:∀{q:G (m+2)},q∈d->0< he q:=(λ{q} hq=>by dsimp only[he];rw[x6 hq];exact(hw q hq).choose_spec.1);have kc:∀{q:G (m+2)},q∈d->∀y∈A7 q (he q),∃j∈hd q,y-j∈d:=(λ{q} hq=>by dsimp only[he];rw[x6 hq];exact(hw q hq).choose_spec.2.1);have kw:∀{q:G (m+2)},q∈d->∀y∈A7 q (he q),∀j∈hd q,y-j∈d->hd (y-j)=((hd q).filter (λν=>y - ν∈d)).image (λν=>ν - j):=(λ{q} hq=>by dsimp only[he];rw[x6 hq];exact(hw q hq).choose_spec.2.2)
 have p3:d⊆⋃q∈d,A7 q (he q/2):=λq hq=>
  E6 hq (G8 (Q1 (hz hq)))
 obtain⟨q9,l9,k3,ld⟩:=
  py.elim_finite_subcover_image (λq _=>R9) p3
 let km:A6 (G (m+2)):=k3.toFinset;have k9:∀{q},q∈km->q∈d:=(λ{q} hq=>l9 (k3.mem_toFinset.mp hq));have ke:d⊆⋃q∈km,A7 q (he q/2):=(by intro q hq;obtain⟨p0,pn,pp⟩:=mem_iUnion₂.mp (ld hq);exact E6 (k3.mem_toFinset.mpr pn) pp);have lg:km.Nonempty:=(by obtain⟨q,lp,_⟩:=mem_iUnion₂.mp (ke (A8 h0));exact⟨q,lp⟩);let hk:C:=km.inf' lg (λq=>he q/2);have hh:0< hk:=(by rw[S0];intro q hq;exact Q1 (hz (k9 hq)));have l3:∀q∈km,hk≤ he q/2:=(λq hq=>X8 _ hq);let ho:G (m+2)->G (m+2)->Prop:=(λj x=>j∈Λ/\x-j∈d)
 let hf:G (m+2)->G (m+2)->A6 (G (m+2)):=λj x=>
  (hd (x-j)).image (λτ=>j + τ)
 have lx:∀j x,ho j x->j∈hf j x/\∀ν∈hf j x,ho ν x:=by
  intro j x ⟨h3,hg⟩;have hC:=h8 hg;refine⟨B0.mpr ⟨0,hC.1,I4 j⟩,λν ly=>?_⟩;obtain⟨τ,hp,rfl⟩:=B0.mp ly;have k2:x-(j + τ)=(x-j) - τ:=by abel
  exact⟨L4 _ h3 (hC.2.1 τ hp),k2▸hC.2.2.1 τ hp⟩
 have kn:∀j x,ho j x->∃f:A6 (G (m+2)),hf j x=f.filter (λν=>ho ν x)/\(∀y∈A7 x hk,∃ν∈f,ho ν y)/\(∀y∈A7 x hk,∀ν∈f,ho ν y->hf ν y=f.filter (λσ=>ho σ y)):=by
  intro j x ⟨h3,hg⟩;obtain⟨q,lp,pu⟩:=mem_iUnion₂.mp (ke hg);have lu:q∈d:=k9 lp;have p4:=h8 lu;let kj:A6 (G (m+2)):=(hd q).image (λτ=>j + τ)
  have kh:∀y∈A7 x hk,y-j∈A7 q (he q):=by
   intro y hy;rw[A4,B9]at hy pu ⊢;have h1:hk≤ he q/2:=l3 q lp;have hv:y-j - q=(y-x)+(x-j - q):=by abel
   rw[hv];exact(T0 _ _).trans_lt (by linarith)
  have ki:∀y∈A7 x hk,∀ν∈kj,ho ν y->hf ν y=kj.filter (λσ=>ho σ y):=by
   intro y hy ν ly ⟨_,po⟩;obtain⟨τ,hp,rfl⟩:=B0.mp ly;have k2:y-(j + τ)=(y-j) - τ:=by abel
   have lh:=kw lu (y-j) (kh y hy) τ hp (k2▸po);dsimp only[hf];rw[k2,lh];ext z;simp only[B0,B];constructor
   . rintro⟨_,⟨σ,⟨ku,ph⟩,rfl⟩,rfl⟩;have p7:j + τ + (σ - τ)=j + σ:=by abel
     rw[p7];have hsub':y-(j + σ)=(y-j) - σ:=by abel
     exact⟨B0.mpr ⟨σ,ku,rfl⟩,L4 _ h3 (p4.2.1 σ ku),hsub'▸ph⟩
   . rintro⟨q5,_,q1⟩;obtain⟨σ,ku,rfl⟩:=B0.mp q5;have hsub':y-(j + σ)=(y-j) - σ:=by abel
     exact⟨σ - τ,⟨σ,⟨ku,hsub'▸q1⟩,rfl⟩,by abel⟩
  have p2:j∈kj:=B0.mpr ⟨0,p4.1,I4 j⟩;refine⟨kj,ki x (G8 hh) j p2 ⟨h3,hg⟩,λy hy=>?_,ki⟩;obtain⟨τ,hp,lf⟩:=kc lu (y-j) (kh y hy);have k2:y-(j + τ)=(y-j) - τ:=(by abel);exact⟨j + τ,B0.mpr ⟨τ,hp,rfl⟩,L4 _ h3 (p4.2.1 τ hp),k2▸lf⟩
 have lv:∀j x,ho j x->∃δ : C,0< δ/\∀y∈A7 x δ,∃ν∈hf j x,ho ν y:=by
  intro j x ⟨h3,hg⟩;have hC:=h8 hg;refine⟨he (x-j),hz hg,λy hy=>?_⟩
  have hy':y-j∈A7 (x-j) (he (x-j)):=by
   rw[A4,B9]at hy ⊢;have hv:y-j - (x-j)=y-x:=by abel
   rwa[hv]
  obtain⟨τ,hp,lf⟩:=kc hg (y-j) hy';have k2:y-(j + τ)=(y-j) - τ:=by abel
  exact⟨j + τ,B0.mpr ⟨τ,hp,rfl⟩,L4 _ h3 (hC.2.1 τ hp),k2▸lf⟩
 have h4:∀{j x:G (m+2)},j∈Λ->x-j∈M d->hf j x={j}:=by
  intro j x _ kq;have kp:N e (x-j)=∅:=(by rw[Finset.eq_empty_iff_forall_notMem];intro w h5;have kf:=(G3 (by omega) h0 (x-j)).mp kq w (Q.mp h5).1;linarith[(Q.mp h5).2]);have pb:J9 h0 l o (x-j) {0}:=by refine⟨by simp,λτ hn=>by rw[S.mp hn];exact O4 _,λτ hn=>by rw[S.mp hn,N0];exact A8 kq,λu=>⟨0,by simp,λw h5=>by rw[N0,kp]at h5;exact absurd h5 (L8 _)⟩,λp9 h1 p8 h2 kb=>absurd ((S.mp h1).trans (S.mp h2).symm) kb,λτ hn w h5=>by rw[S.mp hn,N0,kp]at h5;exact absurd h5 (L8 _)⟩
  have lh:hd (x-j)={0}:=
   b0 h0 l hi o (h8 (A8 kq)) pb
  dsimp only[hf];rw[lh];simp
 have p6:ho 0 0:=⟨O4 _,by simpa using A8 h0⟩
 obtain⟨Φ,lk,l6,ks,_⟩:=
  e9 hh lx kn lv p6
 have ps : Φ 0={0}:=lk.trans (h4 (O4 _) (by simpa using h0))
 have kd:∀w∈J e,∀j∈Λ,Φ j={j}->Φ (j+P8 h0 l o w)={j+P8 h0 l o w}:=by
  intro w h5 j h3 h7;let c:=M2 (by omega) h0 l o w;have l1:P8 h0 l o w=(2:C)•c:=rfl;have lo:w c=1:=Z9 (by omega) h0 l o h5;obtain⟨l8,lm,lz,la⟩:=K7 (by omega) h0 h5;have kt:=(R8 (by omega) h0 l o h5 l8).mp ⟨lm,lz⟩;have ko:c∈d:=(by have pr:(1/2:C)•l8+(1/2:C)•((2:C)•c-l8)=c:=(by module);rw[<-pr];exact(Q7 C _) lm kt.1 (by norm_num) (by norm_num) (by ring));have k0:N e c={w}:=(by ext ψ;simp only[S,Q];constructor;{rintro⟨kv,pj⟩;by_contra kb;have h1 : ψ l8<1:=la ψ kv kb;have h2 : ψ ((2:C)•c-l8)≤1:=(A0 h0 _).mp kt.1 ψ kv;rw[E7,X,P,pj]at h2;linarith};{rintro rfl;exact⟨h5,lo⟩});have hl:c-P8 h0 l o w = -c:=by rw[l1];module
  have k4:N e (-c)={-w}:=by
   ext ψ;simp only[S,Q];constructor
   . rintro⟨kv,p5⟩
     have lb : -ψ∈N e c:=
      Q.mpr ⟨F9 hi kv,by rw[B3];rw[G4]at p5;linarith⟩
     rw[k0,S]at lb;rw[<-I5 ψ,lb]
   {rintro rfl;exact⟨F9 hi h5,by rw[B3,G4,lo,I5]⟩}
  have pm:hd c={0,P8 h0 l o w}:=by
   refine b0 h0 l hi o (h8 ko) ?_;refine⟨by simp,?_,?_,?_,?_,?_⟩;{intro τ hn;simp only[B2,S]at hn;rcases hn with rfl|rfl;{exact O4 _};{exact P0 h0 l o h5}};{intro τ hn;simp only[B2,S]at hn;rcases hn with rfl|rfl;{simpa using ko};{rw[hl];exact(l c).mp ko}}
   . intro u;rcases y7 (w u) 0 with q7|qa;{exact⟨0,by simp,λψ hj=>by rw[N0,k0,S]at hj;subst hj;exact q7⟩}
     . exact⟨P8 h0 l o w,by simp,λψ hj=>by
        rw[hl,k4,S]at hj;subst hj;rw[B3];linarith⟩
   . intro p9 h1 p8 h2 kb;rw[D7];intro u pf pe;simp only[B2,S]at h1 h2;rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl
     {exact kb rfl};{have a1:=pf w (by rw[N0,k0];simp);have a2:=pe (-w) (by rw[hl,k4];simp);rw[B3]at a2;linarith};{have a1:=pf (-w) (by rw[hl,k4];simp);have a2:=pe w (by rw[N0,k0];simp);rw[B3]at a1;linarith};{exact kb rfl}
   {intro τ hn ψ hj;simp only[B2,S]at hn ⊢;rcases hn with rfl|rfl;{rw[N0,k0,S]at hj;rw[hj];simp};{rw[hl,k4,S]at hj;rw[hj];left;rw[zd h0 l hi o h5];abel}}
  have hu:j+P8 h0 l o w∈Λ:=
   L4 _ h3 (P0 h0 l o h5)
  let γ : C->G (m+2):=(λt=>(1-t)•j+t•(j+P8 h0 l o w));have k1:∀t:C,γ t=j+(2*t)•c:=(λt=>by dsimp only[γ];rw[l1];module)
  have hc:∀t:C,0≤ t->t<1/2->γ t-j∈M d:=λt px q0=>by
   rw[G3 (by omega) h0];intro ψ hj;have hv : γ t-j=(2*t)•c:=by rw[k1 t];abel
   rw[hv,X,P];have ky:=(A0 h0 c).mp ko ψ hj;have h1:(2*t) * ψ c≤(2*t)*1:=E4 ky (by linarith);linarith
  have h9:∀t:C,1/2< t->t≤1->γ t-(j+P8 h0 l o w)∈M d:=λt px q0=>by
   rw[G3 (by omega) h0];intro ψ hj;have hv : γ t-(j+P8 h0 l o w)=(2-2*t)•(-c):=by rw[k1 t,l1];module
   rw[hv,X,P];have ky:=(A0 h0 (-c)).mp ((l c).mp ko) ψ hj;have h1:(2-2*t) * ψ (-c)≤(2-2*t)*1:=E4 ky (by linarith);linarith
  have kg:hf j (γ (1/2))={j,j+P8 h0 l o w}:=(by have hv : γ (1/2)-j=c:=(by rw[k1 (1/2)];norm_num);dsimp only[hf];rw[hv,pm];simp)
  let Ψ : C->A6 (G (m+2)):=λt=>
   if t<1/2 then {j} else if t=1/2 then {j,j+P8 h0 l o w} else {j+P8 h0 l o w}
  have ll:T2 ho hf γ Ψ:=by
   refine⟨λt ht=>?_,λt ht=>?_⟩
   . rcases Qx t (1/2) with kf|rfl|ka;{exact⟨j,⟨h3,A8 (hc t ht.1 kf)⟩,by dsimp only[Ψ];rw[d5 kf];exact(h4 h3 (hc t ht.1 kf)).symm⟩};{exact⟨j,⟨h3,by rw[show γ (1/2)-j=c from by rw[k1 (1/2)];norm_num];exact ko⟩,by dsimp only[Ψ];rw[a6 (xc _),d5 rfl,kg]⟩}
     . exact⟨j+P8 h0 l o w,⟨hu,A8 (h9 t ka ht.2)⟩,by dsimp only[Ψ];rw[a6 (not_lt.mpr ka.le),a6 ka.ne'];exact(h4 hu (h9 t ka ht.2)).symm⟩
   . rcases Qx t (1/2) with kf|rfl|ka
     . refine⟨1/2-t,sub_pos.mpr kf,λs hs p1=>?_⟩;have kx:s<1/2:=by rw[jt]at p1;linarith
       exact⟨j,by dsimp only[Ψ];rw[d5 kf];simp,⟨h3,A8 (hc s hs.1 kx)⟩,by dsimp only[Ψ];rw[d5 kx];exact(h4 h3 (hc s hs.1 kx)).symm⟩
     . refine⟨1,U2,λs hs _=>?_⟩;rcases Qx s (1/2) with li|rfl|l2;{exact⟨j,by dsimp only[Ψ];rw[a6 (xc _),d5 rfl];simp,⟨h3,A8 (hc s hs.1 li)⟩,by dsimp only[Ψ];rw[d5 li];exact(h4 h3 (hc s hs.1 li)).symm⟩};{exact⟨j,by dsimp only[Ψ];rw[a6 (xc _),d5 rfl];simp,⟨h3,by rw[show γ (1/2)-j=c from by rw[k1 (1/2)];norm_num];exact ko⟩,by dsimp only[Ψ];rw[a6 (xc _),d5 rfl,kg]⟩}
       . exact⟨j+P8 h0 l o w,by dsimp only[Ψ];rw[a6 (xc _),d5 rfl];simp,⟨hu,A8 (h9 s l2 hs.2)⟩,by dsimp only[Ψ];rw[a6 (not_lt.mpr l2.le),a6 l2.ne'];exact(h4 hu (h9 s l2 hs.2)).symm⟩
     . refine⟨t-1/2,sub_pos.mpr ka,λs hs p1=>?_⟩;have kk:1/2< s:=by rw[jt]at p1;linarith
       exact⟨j+P8 h0 l o w,by dsimp only[Ψ];rw[a6 (not_lt.mpr ka.le),a6 ka.ne'];simp,⟨hu,A8 (h9 s kk hs.2)⟩,by dsimp only[Ψ];rw[a6 (not_lt.mpr kk.le),a6 kk.ne'];exact(h4 hu (h9 s kk hs.2)).symm⟩
  have kz:L2 γ:=
   ((continuous_const.sub D3).smul A9).add (continuous_id.smul A9)
  have lj : Φ (γ 0) = Ψ 0:=(by have pw : γ 0=j:=(by simp[γ]);rw[pw,h7];dsimp only[Ψ];rw[d5 (by norm_num)])
  have k8:=b7 hh lx kn kz (ks j (j+P8 h0 l o w))
   ll lj 1 ⟨K2,a5 1⟩
  have pg:(1-(1:C))•j+(1:C)•(j+P8 h0 l o w)=j+P8 h0 l o w:=(by simp);rw[pg]at k8;dsimp only[Ψ]at k8;rw[a6 (by norm_num),a6 (by norm_num)]at k8;exact k8
 have l5:∀σ∈Λ,(∀j∈Λ,Φ j={j}->Φ (j + σ)={j + σ})/\(∀j∈Λ,Φ j={j}->Φ (j - σ)={j - σ}):=by
  intro σ q4
  induction q4 using Submodule.span_induction with
  | mem x hx=>
   obtain⟨w,h5,rfl⟩:=B0.mp (T9.mp hx);refine⟨kd w h5,λj hb h7=>?_⟩;have pt:=kd (-w) (F9 hi h5) j hb h7;rwa[zd h0 l hi o h5,<-M7]at pt
  | zero=>
   exact⟨λj _ h=>by simpa using h,λj _ h=>by simpa using h⟩
  | add x y hx hy kl pd=>
   refine⟨λj hb h7=>?_,λj hb h7=>?_⟩;{have h1:=kl.1 j hb h7;have h2:=pd.1 (j+x) (L4 _ hb hx) h1;rwa[g6]at h2};{have h1:=kl.2 j hb h7;have h2:=pd.2 (j-x) (m3 _ hb hx) h1;rwa[sub_sub]at h2}
  | smul a x hx kl=>
   induction a using Int.induction_on with
   | zero=>
    exact⟨λj _ h=>by simpa using h,λj _ h=>by simpa using h⟩
   | succ n lc=>
    have l7:(n:vo)•x∈Λ:=I6 _ (n:vo) hx;have l0:((n:vo)+1)•x=(n:vo)•x+x:=(by rw[add_zsmul,one_zsmul]);rw[l0];refine⟨λj hb h7=>?_,λj hb h7=>?_⟩;{have h1:=lc.1 j hb h7;have h2:=kl.1 (j+(n:vo)•x) (L4 _ hb l7) h1;rwa[g6]at h2};{have h1:=lc.2 j hb h7;have h2:=kl.2 (j-(n:vo)•x) (m3 _ hb l7) h1;rwa[sub_sub]at h2}
   | pred n lc=>
    have l7:(-(n:vo))•x∈Λ:=I6 _ (-(n:vo)) hx;have pa:(-1:vo)•x = -x:=(by rw[neg_zsmul,one_zsmul]);have l0:(-(n:vo)-1)•x=(-(n:vo))•x-x:=(by rw[M7,add_zsmul,pa,<-M7]);rw[l0];refine⟨λj hb h7=>?_,λj hb h7=>?_⟩;{have h1:=lc.1 j hb h7;have h2:=kl.2 (j+(-(n:vo))•x) (L4 _ hb l7) h1;rwa[add_sub_assoc]at h2}
    . have h1:=lc.2 j hb h7;have h2:=kl.1 (j-(-(n:vo))•x) (m3 _ hb l7) h1;have hv:j-(-(n:vo))•x+x=j-((-(n:vo))•x-x):=by abel
      rwa[hv]at h2
 have lr:∀h6∈Λ,Φ h6={h6}:=(λh6 k6=>by simpa using (l5 h6 k6).1 0 (O4 _) ps);refine⟨?_,?_⟩;{ext x;simp only[I1,C7,m6,iff_true];obtain⟨j,⟨h3,hg⟩,_⟩:=l6 x;exact⟨j,h3,x-j,hg,by abel⟩}
 . intro q6 lq q8 ls kb;rw[D7];intro x q3 pz
   have k7:∀{h6:G (m+2)},h6∈Λ->x∈M ((λz=>h6+z) '' d)->Φ x={h6}:=by
    intro h6 k6 ln;rw[B7]at ln;obtain⟨q2,pk,l4⟩:=ln
    have lw:x-h6∈M d:=by
     dsimp only at l4;have:x-h6=q2:=by rw[<-l4,G5]
     rwa[this]
    let γ : C->G (m+2):=(λt=>(1-t)•h6+t•x)
    have kz:L2 γ:=
     ((continuous_const.sub D3).smul A9).add (continuous_id.smul A9)
    have k5:∀t∈D8 (0:C) 1,γ t-h6∈M d:=by
     intro t ht;rw[G3 (by omega) h0];intro ψ hj;have hv : γ t-h6=t•(x-h6):=by dsimp only[γ];module
     rw[hv,X,P];have kf:=(G3 (by omega) h0 (x-h6)).mp lw ψ hj;rcases le_or_gt (ψ (x-h6)) 0 with pv|pq;{have:t * ψ (x-h6)≤0:=S8 ht.1 pv;linarith};{have h1:t * ψ (x-h6)≤1 * ψ (x-h6):=E9 ht.2 pq.le;linarith}
    have kr:T2 ho hf γ (λ_=>{h6}):=
     ⟨λt ht=>⟨h6,⟨k6,A8 (k5 t ht)⟩,(h4 k6 (k5 t ht)).symm⟩,
      λ_ _=>⟨1,U2,λs hs _=>
       ⟨h6,by simp,⟨k6,A8 (k5 s hs)⟩,(h4 k6 (k5 s hs)).symm⟩⟩⟩
    have lj : Φ (γ 0)={h6}:=(by simpa[γ]using lr h6 k6);have k8:=b7 hh lx kn kz (ks h6 x) kr lj 1 ⟨K2,a5 1⟩;simpa[γ]using k8
   have h1:=k7 lq q3;have h2:=k7 ls pz;exact kb (Zo (h1.symm.trans h2))
private lemma basis_of_lattice_tiling {d:D5}{g:A6 (G d)}(h0:(0:G d)∈M (H C (g:A5 (G d)))){m:a3 vo (G d)}(hc:I7 (H C (g:A5 (G d))) (m:A5 (G d))):∃o:Qu (Fin d) C (G d),B6 vo (Vq o)=m:=by
 let l:=H C (g:A5 (G d));have hp:C4 l:=g.finite_toSet.isCompact_convexHull (𝕜:=C);obtain⟨ho,hh,h6⟩:=H2.mp I0 (0:G d) h0
 have hz:DiscreteTopology (m:A5 (G d)):=
  z7 (by linarith:0<2*ho)
   (λ_ ht _ hw hq=>d8 hh h6 hc.2 ht hw hq)
 have h3:B6 C (m:A5 (G d))=⊤:=by
  by_contra h9;have h5:(B6 C (m:A5 (G d)))ᗮ≠⊥:=(λhk=>by have h1:=vp (K:=B6 C (m:A5 (G d)));rw[hk,sup_bot_eq]at h1;exact h9 h1);obtain⟨w,hf,hg⟩:=V0 h5;have hi:0<‖w‖:=norm_pos_iff.mpr hg;obtain⟨j,hr⟩:=hp.isBounded.subset_closedBall 0;obtain⟨n,hn⟩:=xd (j/‖w‖);have hl:(n:C)•w∈⋃h4∈(m:A5 (G d)),(λx=>h4+x) '' l:=(by rw[hc.1];trivial);obtain⟨h4,hd,p,hu,hv⟩:=by simpa only[I1,C7]using hl
  have h2:E1 C w h4=0:=(by rw[O1];exact hf h4 (I9 hd));have hj:(n:C)*‖w‖^2=E1 C w p:=(by have h1:E1 C w ((n:C)•w)=E1 C w (h4+p):=(by rw[hv]);rw[F6,G2,y8,h2,U8]at h1;exact h1);have h7:‖p‖≤ j:=by simpa[B1,B5]using hr hu
  have k1:E1 C w p≤‖w‖*j:=
   (real_inner_le_norm w p).trans (E4 h7 hi.le)
  have k0:j<(n:C)*‖w‖:=(J2 hi).mp hn;nlinarith
 have:IsZLattice C m:=⟨h3⟩;have:Module.Finite vo m:=ZLattice.module_finite C m;have:Module.Free vo m:=ZLattice.module_free C m;have hcard:Fintype.card (Module.Free.ChooseBasisIndex vo m)=d:=(by rw[<-Module.finrank_eq_card_chooseBasisIndex,ZLattice.rank C m,C9]);let e:Module.Free.ChooseBasisIndex vo m ≃ Fin d:=Fintype.equivFinOfCardEq hcard;let bZ:Qu (Fin d) vo m:=(Module.Free.chooseBasis vo m).reindex e;let o:Qu (Fin d) C (G d):=bZ.ofZLatticeBasis C m;refine⟨o,?_⟩;apply M1;{rw[b1];rintro _ ⟨i,rfl⟩;change bZ.ofZLatticeBasis C m i∈(m:A5 (G d));rw[Module.Basis.ofZLatticeBasis_apply];exact(bZ i).2};{intro x hx;have h8:(⟨x,hx⟩:m)∈B6 vo (Vq bZ):=(by rw[bZ.span_eq];trivial);have he:=Submodule.mem_map_of_mem (f:=m.subtype) h8;rw[Submodule.map_span,<-Set.range_comp]at he;have hb:m.subtype ∘ bZ=o:=(by funext i;change (bZ i:G d)=bZ.ofZLatticeBasis C m i;rw[Module.Basis.ofZLatticeBasis_apply]);rwa[hb]at he}
end VoronoiMcMullen
theorem OMA.solution : OMA.R_wp_voronoi_diagram_R1.H1 := by
  intro d hd F hPi ⟨T,_,hcov,hdisj⟩
  obtain⟨m,rfl⟩:∃m,d=m+2:=⟨d-2,by omega⟩
  obtain⟨c,F',T',hF'sym,hP'eq,h0',hP'sym,hTil'⟩:=
    VoronoiMcMullen.tiling_centered_symmetric (by omega) hPi ⟨hcov,hdisj⟩
  have hLatTil':=VoronoiMcMullen.lattice_tiling_of_venkov h0' hP'sym hF'sym hTil'
  obtain⟨b₀,hspan_eq⟩:=VoronoiMcMullen.basis_of_lattice_tiling h0' hLatTil'
  have hback:(λx=>x-(-c)) '' convexHull ℝ (F':Set (EuclideanSpace ℝ (Fin (m+2)))) =
      convexHull ℝ (F:Set (EuclideanSpace ℝ (Fin (m+2)))):=by
    rw[hP'eq]
    ext z;simp only[Set.mem_image]
    constructor
    . rintro⟨_,⟨x,hx,rfl⟩,rfl⟩
      have:x-c - -c=x:=by abel
      rwa[this]
    . intro hz
      exact⟨z-c,⟨z,hz,rfl⟩,by abel⟩
  have hLatTil:=VoronoiMcMullen.isTiling_translate (-c) hLatTil'
  rw[hback,<-hspan_eq]at hLatTil
  exact⟨b₀,hLatTil.1,λt ht t' ht' hne=>hLatTil.2 t ht t' ht' hne⟩
