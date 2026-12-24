import OMAStatements.S_random_cluster_connectivity_positive_correlation
import Mathlib
namespace OMA.R_random_cluster_connectivity_positive_correlation_R1
open Finset SimpleGraph
open scoped BigOperators
open _root_.And renaming left->x9,right->Qx
open _root_.Bool renaming false_eq_true->wE,and_false->Za,and_true->Zg,or_false->Zh,or_true->Zx
open _root_.ENNReal renaming ofReal->wA,ofReal_lt_ofReal_iff->wO,ofReal_mul->xy,ofReal_pos->xI,toReal_nonneg->xK,ofReal_toReal->xZ,toReal_ofReal->x3,ofReal_tsum_of_nonneg->Qa,ofReal_sum_of_nonneg->Qc,ofReal_le_ofReal->Qq,tsum_eq_iSup_nat->Qr,toReal_lt_toReal->Qs,ofReal_ne_top->QE,tsum_le_tsum->QI,coe_toNNReal->QJ,sum_le_tsum->QP,toReal_pos->QV,tsum_eq_iSup_sum->Zd,summable_toReal->Zm,tsum_mul_left->Zy,ofReal_lt_top->Zz,tsum_comm->ZG,add_iSup->ZM,top_mul->ZN,le_tsum->ZO
open _root_.Equiv renaming ofBijective->wD,subtypeEquivRight->xU,Perm->ZE
open _root_.Finset renaming mem_filter->vw,mem_powerset->vx,sum_congr->vy,mem_sdiff->vz,mem_product->vA,mem_image_of_mem->vB,mem_erase->vC,mem_union_left->vD,sum_filter->vE,mem_univ->vF,mem_union->vG,mem_image->vH,filter_subset->vI,mem_inter->vJ,mul_sum->vK,mem_of_mem_erase->vL,disjoint_left->vM,subset_union_left->vN,sum_add_distrib->vO,mem_union_right->vP,prod_insert->vQ,subset_union_right->vR,mem_map->vS,filter_true->vT,sum_eq_zero->vU,empty_mem_powerset->vV,mem_singleton->vW,mem_insert->vX,prod_congr->vY,mem_insert_self->vZ,nonempty_iff_ne_empty->v0,union_subset->v3,prod_union->v4,sdiff_subset->v5,prod_mul_distrib->v6,add_sum_erase->v7,prod_nonneg->v8,disjoint_union_right->v9,union_sdiff_of_subset->ka,sum_mul->kb,mem_attach->kc,card_insert_of_notMem->kd,inter_subset_right->ke,erase_subset->kf,sum_bij->kg,union_empty->kh,sum_mul_sum->ki,insert_erase->kj,prod_const->kk,union_comm->kl,prod_one_add->km,prod_empty->kn,disjoint_union_left->ko,prod_pos->kp,sum_sub_distrib->kq,mem_powersetCard->kr,notMem_empty->ks,card_le_univ->kt,mem_range->ku,erase_right_comm->kv,card_sdiff_add_card_eq_card->kw,image_union->kx,prod_const_one->ky,image_subset_image->kz,single_le_sum->kA,card_erase_of_mem->kB,prod_map->kC,sdiff_union_of_subset->kD,powerset_empty->kE,mem_coe->kF,sum_singleton->kG,card_univ->kH,card_pair->kI,erase_subset_erase->kJ,sum_product->kK,prod_filter->kL,insert_comm->kM,sum_neg_distrib->kN,sum_nonneg->kO,card_singleton->kP,card_bij->kQ,erase_insert->kR,image_insert->kS,mem_singleton_self->kT,insert_subset_iff->kU,inter_subset_left->kV,image_singleton->kW,sum_eq_single->kX,card_eq_zero->kY,mem_sigma->kZ,sum_const->k3,card_image_of_injective->k4,card_union_of_disjoint->k5,sum_comm->k6,card_fin->k7,card_image_of_injOn->k8,erase_eq_of_notMem->k9,card_powersetCard->wa,filter_insert->wb,insert_subset->wc,prod_eq_one->wd,prod_attach->we,card_empty->wf,sum_le_sum->wg,inter_comm->wh,sum_sigma->wi,card_map->wj,card_pos->wk,univ->wq,union_subset_union->ww,mem_biUnion->wL,card_erase_lt_of_mem->wU,ext_iff->wW,ssubset_iff_subset_ne->wY,disjoint_filter->wZ,sum_fiberwise_of_maps_to->w4,mem_pi->w7,mem_insert_of_mem->w9,filter_subset_filter->xa,range->xb,subset_insert->xd,subset_univ->xe,one_le_prod->xf,not_nonempty_iff_eq_empty->xi,product_subset_product->xp,sum_le_sum_of_subset_of_nonneg->xs,sum_filter_add_sum_filter_not->xu,prod_fiberwise_of_maps_to->xB,inter_union_distrib_left->xE,prod_image->xW,map_subset_map->xY,inter_eq_left->x8,prod_ite->Qd,not_nonempty_empty->Qm,sum_nonpos->Qn,prod_inv_distrib->Qv,sum_range_succ'->QB,sum_range_succ->QG,mul_prod_erase->QH,erase_ssubset->QM,subset_empty->QN,prod_biUnion->QQ,prod_ite_eq'->QR,one_le_card->QT,prod_le_one->QU,card_union_add_card_inter->Q0,prod_sum->Q7,card_sdiff_of_subset->Q9,prod_union_inter->Zk,filter_singleton->Zl,ne_empty_of_mem->Zw,card->ZB,card_lt_card->ZD,map_empty->ZJ,map_union->ZK,prod_comm->ZL,prod_bij->ZP
open _root_.Fintype renaming card->wl,card_subtype_compl->wC,ofFinite->wM,card_pos_iff->wN,card_coe->wV,card_sum->xh,card_fin->xw,card_congr->xR,card_eq_one_iff->xT,bijective_iff_injective_and_card->QF,card_le_of_surjective->Q3,card_le_of_injective->Q6,equivFinOfCardEq->Ze,one_lt_card_iff->Zi,card_subtype_lt->Zj,card_subtype_eq->Zn,card_subtype->ZC,sum_equiv->ZF,card_perm->ZH,card_unit->ZI
open _root_.Function renaming Bijective->wH,Injective->w8,Surjective->xl,comp_apply->QO
open _root_.Function.Embedding renaming coeFn_mk->wJ,prodMap->xP,coe_prodMap->x5
open _root_.Iff renaming rfl->xq
open _root_.List renaming mem_singleton->xo,nodup_append->xC,tail_cons->xG,nodup_singleton->Qb,nodup_cons->Qe,mem_append->Qf,map_cons->Qt,not_mem_nil->Qz,nodup_nil->QL,mem_cons->QS,mem_map->QZ,mem_reverse->Q2
open _root_.Nat renaming card_eq_fintype_card->wu,descFactorial_eq_zero_iff_lt->wI,card_congr->wP,cast_nonneg->wQ,sub_add_cancel->wX,card->w3,succ_le_of_lt->xk,strong_induction_on->xr,factorial_ne_zero->xL,pos_of_ne_zero->xS,descFactorial_self->xV,add_sub_cancel->Qi,le_of_lt_succ->Qp,add_le_add_iff_right->Qu,cast_ne_zero->Qw,descFactorial_succ->QA,eq_zero_of_le_zero->QC,card_unique->QD,sub_self->QW,lt_succ_of_le->QY,sub_zero->Zq,cast_mul->Zr
open _root_.Option renaming some_injective->wr
open _root_.Or renaming inr->wm,inl->wn
open _root_.Prod renaming ext->xx,fst->ZA,snd->ZQ
open _root_.Quot renaming lift->xn,out_eq->Q4
open _root_.Real renaming norm_eq_abs->wG,sqrt->x6,log->Qj,sqrt_nonneg->Qy,log_mul->Zt,sq_sqrt->Zu,sqrt_sq->Zv
open _root_.Relation renaming EqvGen->w6
open _root_.Relation.EqvGen renaming trans->wK,rel->wS,symm->xD,refl->xQ
open _root_.Set renaming mem_insert_of_mem->xm,Ioo->xM,InjOn->x4,mem_insert->Ql,PairwiseDisjoint->QK,Icc->Zs,EqOn->ZR
open _root_.SimpleGraph renaming deleteEdges_adj->xO,mem_edgeFinset->Zb,mem_edgeSet->Zp,ConnectedComponent->ZS,fromEdgeSet->ZT,Reachable->ZU
open _root_.SimpleGraph.Adj renaming reachable->ws
open _root_.SimpleGraph.Reachable renaming symm->wF,trans->Qg,mono->Qh
open _root_.SimpleGraph.Walk renaming support_cons->wB,support_nil->wR,support_append->w5,length_cons->xt,edges_cons->xv,edges->xJ,length_nil->xN,support_reverse->xX,length_append->x7,edges_nil->Qk,length_reverse->Q1,edges_append->Q5,support_map->Q8,map_cons->Zc,reverse->Zf,length->Zo
open _root_.Subtype renaming ext->wo,val->wp,val_injective->xz
open _root_.Sym2 renaming eq_iff->xg,mem_iff->xA,mem_mk_left->xF,eq_swap->xH,mem_mk_right->Qo,ind->QX
open _root_ renaming mul_nonneg->Z2,add_nonneg->Z3,mul_le_mul_of_nonneg_left->Z4,mul_le_mul_of_nonneg_right->Z5,congrArg->Z6,sub_nonneg->Z7,div_div_div_cancel_right₀->Z8,ite_true->Z9,ite_false->Ja,zero_le_one->Jb,lt_of_le_of_lt->Jc,lt_of_lt_of_le->Jd,if_neg->Je,if_pos->Jf,true_and->Jg,disjoint_sdiff_self_right->Jh,disjoint_sdiff_self_left->Ji,div_pos_iff_of_pos_right->Jj,le_rfl->Jk,mul_pos->Jl,div_nonneg->Jm,mul_div_mul_left->Jn,div_le_div_iff₀->Jo,div_mul_cancel₀->Jp,mul_div_cancel₀->Jq,pow_le_pow_left₀->Jr,and_congr_right_iff->Js,and_true->Jt,and_false->Ju,or_true->Jv,or_false->Jw,le_trans->Jx,pow_add->Jy,mul_one->Jz,one_mul->JA,mul_assoc->JB,pow_nonneg->JC,abs_of_pos->JD,abs_of_nonneg->JE,abs_nonneg->JF,sq_nonneg->JG,pow_ne_zero->JH,and_congr->JI,mul_le_mul->JJ,mul_nonpos_of_nonpos_of_nonneg->JK,mul_nonpos_of_nonneg_of_nonpos->JL,mul_lt_one_of_nonneg_of_lt_one_left->JM,div_le_div_of_nonneg_right->JN,div_pos->JO,pow_succ->JP,dite_true->JQ,nhdsWithin_le_nhds->JR,div_eq_zero_iff->JS,div_lt_one->JT,sub_pos->JU,mul_comm->JV,add_comm->JW,le_of_eq->JX,pow_pos->JY,zero_add->JZ,and_self->J3,trivial->J4,Ioo_mem_nhds->J5,iteratedDeriv_succ->J6,div_eq_mul_inv->J9,inv_nonneg->Ve,not_not->Vj,or_comm->Vk,and_left_comm->Vm,exists_eq_right->Vq,add_zero->Vs,mul_zero->Vt,zero_mul->Vu,and_congr_right->VC,mul_div_mul_comm->VD,div_le_div_of_nonneg_left->VE,div_le_iff₀->VF,le_div_iff₀->VG,one_lt_inv₀->VH,inv_ne_zero->VI,mul_ne_zero->VJ,zpow_ne_zero->VK,iff_of_true->VL,iff_of_false->VM,nonneg_of_mul_nonneg_right->VO,sub_mul->VU,abs_lt->V7,add_le_add->V9,lt_of_le_of_ne->aa,exists_lt_of_lt_csSup->ac,false_and->ae,continuous_const->af,abs_mul->ag,isPreconnected_Ioo->ah,true_or->aj,pow_one->ak,not_true_eq_false->al,le_iSup_of_le->am,not_congr->an,eq_div_iff->ao,div_le_one->ap,le_of_mul_le_mul_left->aq,pow_zero->ar,le_antisymm->au,continuous_abs->av,iff_false->aw,hasDerivAt_tsum_of_isPreconnected->ax,or_self->ay,add_div->az,not_false_eq_true->aA,le_of_forall_lt_imp_le_of_dense->aB,add_pos->aC,abs_pow->aD,or_congr->aE,lt_or_gt_of_ne->aF,isOpen_lt->aG,div_lt_div_of_pos_right->aI,zero_pow->aJ,not_or->aK,div_mul_eq_mul_div->aL,mul_le_mul_right->aM
private abbrev ZV:=DecidableEq
private abbrev ZW:=Finset
private abbrev ZX:=SimpleGraph
private abbrev ZY:=Fintype
private abbrev aN {V:Type*} (G:SimpleGraph V):=G.ConnectedComponent
private abbrev aO {V:Type*} (G:SimpleGraph V):=G.connectedComponentMk
private abbrev aP {α:Type*}:=Finset.powerset (α:=α)
private abbrev aQ {α:Type*}:=Finset.Nonempty (α:=α)
private abbrev aR {V:Type*} {G:SimpleGraph V} {u v:V}(h:G.Adj u v):=h.reachable
private abbrev aS {α:Type*}:=Finset.attach (α:=α)
private lemma aT {α:Type*}:aP (∅:Finset α)={∅}:=powerset_empty
namespace RC05
private structure vk (V E:Type*) where
 O:ZW E
 x:E->V
 y:E->V
namespace vk
variable {V E:Type*}
private def s (G:vk V E) (A:ZW E):ZX V where
 Adj x y:=x≠y/\∃e∈A,(G.x e=x/\G.y e=y)\/(G.x e=y/\G.y e=x)
 symm:=⟨λ_ _=>by rintro⟨a,e,b,h⟩;exact⟨a.symm,e,b,h.symm⟩⟩
 loopless:=⟨λ_ ⟨a,_⟩=>a rfl⟩
private def Y (G:vk V E) (A:ZW E) (x y:V):Prop :=(G.s A).Reachable x y
private noncomputable def vn [Finite V] (G:vk V E) (A:ZW E):ℕ :=w3 (aN (G.s A))
private noncomputable def w [Finite V] (G:vk V E) (q:ℝ) (z:E->ℝ) (A:ZW E):ℝ :=q ^ G.vn A*∏ e∈A,z e
private noncomputable def Z [Finite V] (G:vk V E) (q:ℝ) (z:E->ℝ)
 (ev:ZW E->Prop):ℝ:=by
 classical
 exact ∑ A∈(aP G.O).filter ev,G.w q z A
private noncomputable def vl [Finite V] (G:vk V E) (q:ℝ) (z:E->ℝ):ℝ :=G.Z q z (λ_=>True)
private noncomputable def vm [Finite V] (G:vk V E) (q:ℝ) (z:E->ℝ)
 (ev:ZW E->Prop):ℝ :=G.Z q z ev/G.vl q z
private def IsConn (G:vk V E):Prop :=(G.s G.O).Connected
private def D [ZV E] (G:vk V E) (e:E):vk V E where
 O:=G.O.erase e
 x:=G.x
 y:=G.y
private def qa [ZV V] (a b:V) (c:a≠b) (x:V):{v:V // v≠b} :=if h:x=b then ⟨a,c⟩ else ⟨x,h⟩
@[simp]
lemma qf [ZV V] (a b:V) (c:a≠b) :
 qa a b c b=⟨a,c⟩:=by simp[qa]
lemma qj [ZV V] (a b:V) (c:a≠b) {x:V} (d:x≠b) :
 qa a b c x=⟨x,d⟩:=by simp[qa,d]
lemma qg [ZV V] (a b:V) (c:a≠b) :
 qa a b c a=⟨a,c⟩ :=qj a b c c
lemma qb [ZV V] (a b:V) (c:a≠b) (x y:V) :
 qa a b c x=qa a b c y ↔ x=y\/(x=a/\y=b)\/(x=b/\y=a):=by
 by_cases e:x=b<;>by_cases d:y=b<;>simp[qa,e,d]
 ·exact⟨λh=>wm h.symm,λh=>h.elim (λf=>(d f.symm).elim) Eq.symm⟩
lemma qd [ZV V] (a b:V) (c:a≠b) :
 xl (qa a b c):=by rintro⟨x,d⟩;exact⟨x,qj a b c d⟩
private def I [ZV V] (G:vk V E) (E':ZW E) (a b:V) (c:a≠b) :
 vk {v:V // v≠b} E where
 O:=E'
 x e:=qa a b c (G.x e);y e:=qa a b c (G.y e)
private def K [ZV V] [ZV E] (G:vk V E) (e:E)
 (a:G.x e≠G.y e):vk {v:V // v≠G.y e} E :=G.I (G.O.erase e) (G.x e) (G.y e) a
lemma U (G:vk V E) {A:ZW E} {e:E} (a:e∈A) :
 G.Y A (G.x e) (G.y e):=by
 by_cases h:G.x e=G.y e
 ·rw[h];exact ZU.refl _
 ·exact ws ⟨h,e,a,wn ⟨rfl,rfl⟩⟩
lemma vs (G:vk V E) {A B:ZW E} (b:A⊆B) {x y:V}
 (h:(G.s A).Adj x y):(G.s B).Adj x y :=⟨h.1,h.2.imp λ_ ⟨c,a⟩=>⟨b c,a⟩⟩
lemma J (G:vk V E) {A B:ZW E} (a:A⊆B) {x y:V}
 (h:G.Y A x y):G.Y B x y:=by exact Qh (λ_ _=>G.vs a) h
lemma vr [ZV V] (G:vk V E) (E':ZW E)
 (a b:V) (c:a≠b) {A:ZW E} {x y:V}
 (h:G.Y A x y) :
 (G.I E' a b c).Y A (qa a b c x) (qa a b c y):=by
 obtain⟨p⟩:=h;induction p with
 | nil=>exact ZU.refl _
 | @cons u v _ g _ ih =>
  rcases g with⟨_,e,k,f⟩;have d:(G.I E' a b c).Y A (qa a b c u) (qa a b c v):=by
   rcases f with⟨j,i⟩ | ⟨j,i⟩
   ·rw[<- j,<-i]
    exact(G.I E' a b c).U k
   ·rw[<- j,<-i]
    exact((G.I E' a b c).U k).symm
  exact d.trans ih
lemma X [ZV V] [ZV E] (G:vk V E) (E':ZW E)
 (e:E) (a b:V) (d:a≠b) (j:G.x e=a) (i:G.y e=b)
 (A:ZW E) (x y:V) :
 (G.I E' a b d).Y A (qa a b d x) (qa a b d y) ↔
  G.Y (insert e A) x y:=by
 constructor
 ·intro h
  have L:∀p q:{v:V // v≠b},(G.I E' a b d).Y A p q->G.Y (insert e A) p.1 q.1:=by
   intro p q N;obtain⟨w⟩:=N;induction w with
   | nil=>exact ZU.refl _
   | @cons u v _ l _ ih =>
    rcases l with⟨_,f,hf,k⟩;have o:G.Y (insert e A) u.1 v.1:=by
     have W:f∈insert e A:=w9 hf;have C:G.Y (insert e A) (G.x f) (G.y f):=G.U W;have g:G.Y (insert e A) a b:=by
      rw[<- j,<-i];exact G.U (vZ e A)
     have c:∀z:V,G.Y (insert e A) (qa a b d z).1 z:=by
      intro z;by_cases hz:z=b
      ·subst hz;simp[qa];exact g
      ·simp[qa,hz];exact ZU.refl _
     rcases k with⟨n,m⟩ | ⟨n,m⟩
     ·have M:G.Y (insert e A) u.1 (G.x f):=by
       rw[<- n];exact c (G.x f)
      have h2:G.Y (insert e A) (G.y f) v.1:=by
       rw[<- m];exact(c (G.y f)).symm
      exact(M.trans C).trans h2
     ·have M:G.Y (insert e A) u.1 (G.y f):=by
       have:=c (G.y f);dsimp only[I] at m;rwa [m] at this
      have h2:G.Y (insert e A) (G.x f) v.1:=by
       have:=(c (G.x f)).symm;dsimp only[I] at n;rwa [n] at this
      exact(M.trans C.symm).trans h2
    exact o.trans ih
  have B:=L _ _ h;have g:G.Y (insert e A) a b:=by
   rw[<- j,<-i];exact G.U (vZ e A)
  have R:G.Y (insert e A) x (qa a b d x).1:=by
   by_cases hx:x=b
   ·subst hx;simp[qa];exact g.symm
   ·simp[qa,hx];exact ZU.refl _
  have P:G.Y (insert e A) (qa a b d y).1 y:=by
   by_cases hy:y=b
   ·subst hy;simp[qa];exact g
   ·simp[qa,hy];exact ZU.refl _
  exact(R.trans B).trans P
 ·intro h
  have M:=G.vr E' a b d h;have aV:∀p q:{v:V // v≠b},(G.I E' a b d).Y (insert e A) p q ->(G.I E' a b d).Y A p q:=by
   intro p q hr;obtain⟨w⟩:=hr;induction w with
   | nil=>exact ZU.refl _
   | @cons u v _ l _ ih =>
    rcases l with⟨t,f,hf,k⟩;rcases vX.mp hf with rfl | S
    ·exfalso
     apply t;rcases k with⟨n,m⟩ | ⟨n,m⟩
     ·dsimp only[I] at n m
      rw[<- n,<-m,j,i,qg,qf]
     ·dsimp only[I] at n m
      rw[<- n,<-m,j,i,qg,qf]
    ·have r:((G.I E' a b d).s A).Adj u v:=⟨t,f,S,k⟩
     exact(aR r).trans ih
  exact aV _ _ M
lemma vo [Finite V] [ZV V] [ZV E]
 (G:vk V E) (e:E) (a:G.x e≠G.y e) (A:ZW E) :
 (G.K e a).vn A=G.vn (insert e A):=by
 unfold vn K;let d:=qa (G.x e) (G.y e) a
 have b:∀x y:V,
  (G.I (G.O.erase e) (G.x e) (G.y e) a).Y A (d x) (d y) ↔
   G.Y (insert e A) x y :=
  λx y=>G.X (G.O.erase e) e (G.x e) (G.y e) a rfl rfl A x y
 let f:(aN (G.s (insert e A))) ->(aN ((G.I (G.O.erase e) (G.x e) (G.y e) a).s A)) :=xn (λx=>(aO ((G.I (G.O.erase e) (G.x e) (G.y e) a).s A)) (d x)) (by intro x y h;exact ZS.eq.mpr ((b x y).mpr h))
 have g:wH f:=by
  constructor
  ·intro l k i
   induction l using ZS.ind with | _ x =>
   induction k using ZS.ind with | _ y =>
   exact ZS.eq.mpr ((b x y).mp (ZS.eq.mp i))
  ·intro c
   induction c using ZS.ind with | _ p =>rcases qd (G.x e) (G.y e) a p with⟨x,j⟩;refine⟨(aO (G.s (insert e A))) x,?_⟩;change(aO ((G.I (G.O.erase e) (G.x e) (G.y e) a).s A)) (d x)=_;dsimp only[d];rw[j]
 exact(wP (wD f g)).symm
lemma vp [ZV E] (G:vk V E) {e:E}
 (c:G.x e=G.y e) (A:ZW E) :
 G.s (insert e A)=G.s A:=by
 ext x y;simp only[s,vX];constructor
 ·rintro⟨b,f,rfl | h,a⟩
  ·exfalso
   rcases a with⟨g,d⟩ | ⟨g,d⟩
   ·exact b (g.symm.trans (c.trans d))
   ·exact b (d.symm.trans (c.symm.trans g))
  ·exact⟨b,f,h,a⟩
 ·rintro⟨b,f,h,a⟩
  exact⟨b,f,wm h,a⟩
lemma vq [Finite V] [ZV E] (G:vk V E) {e:E}
 (a:G.x e=G.y e) (A:ZW E) :
 G.vn (insert e A)=G.vn A:=by simp[vn,vp G a A]
lemma qq [ZV E] (S:ZW E) {e:E} (k:e∈S)
 (f:ZW E->ℝ) :
 ∑ A∈(aP S),f A=∑ A∈(aP (S.erase e)),(f A+f (insert e A)):=by
 rw[<- xu (aP S) (λA=>e∉A) f];have c:∑ A∈(aP S).filter (λA=>e∉A),f A =∑ A∈(aP (S.erase e)),f A:=by
  refine vy ?_ (λ_ _=>rfl);ext A;simp only[vw,vx];constructor
  ·rintro⟨i,g⟩ x j
   exact vC.mpr ⟨λh=>g (h ▸ j),i j⟩
  ·intro a
   exact⟨a.trans (kf e S),λh=>(vC.mp (a h)).1 rfl⟩
 have b:∑ A∈(aP S).filter (λA=>¬ e∉A),f A =∑ A∈(aP (S.erase e)),f (insert e A):=by
  refine kg (λA _=>A.erase e) ?_ ?_ ?_ ?_
  ·intro A a
   simp only[vw,vx] at a;exact vx.mpr (kJ e a.1)
  ·intro A1 c A2 b d
   simp only[vw,Vj] at c b;rw[<- kj c.2,<-kj b.2,d]
  ·intro A a
   simp only[vx] at a;refine⟨insert e A,?_,kR (λh=>(vC.mp (a h)).1 rfl)⟩;simp only[vw,vx,Vj];exact⟨kU.mpr ⟨k,a.trans (kf e S)⟩,vZ e A⟩
  ·intro A a
   simp only[vw,Vj] at a;rw[kj a.2]
 rw[c,b,vO]
lemma vv [Finite V] [ZV V] [ZV E]
 (G:vk V E) (q:ℝ) (z:E->ℝ) (e:E) (g:e∈G.O)
 (b:G.x e≠G.y e) (ev:ZW E->Prop)
 (d:ZW E->Prop)
 (c:∀A⊆G.O.erase e,ev (insert e A) ↔ d A) :
 G.Z q z ev=(G.D e).Z q z ev+z e*(G.K e b).Z q z d:=by
 classical
 unfold Z;rw[vE,qq G.O g,vO];congr 1
 ·rw[vE];rfl
 ·rw[vK]
  simp only[K,vE];refine vy rfl λA j=>?_;have a:A⊆G.O.erase e:=vx.mp j;have f:e∉A:=λh=>(vC.mp (a h)).1 rfl;rw[c A a];split_ifs with h
  ·unfold w
   have i:(G.I (G.O.erase e) (G.x e) (G.y e) b).vn A =G.vn (insert e A):=G.vo e b A
   rw[i,vQ f];ring
  ·ring
lemma vt [Finite V] [ZV E] (G:vk V E) (q:ℝ) (z:E->ℝ)
 (e:E) (g:e∈G.O) (c:G.x e=G.y e) (ev:ZW E->Prop)
 (d:∀A⊆G.O.erase e,ev (insert e A) ↔ ev A) :
 G.Z q z ev=(1+z e)*(G.D e).Z q z ev:=by
 classical
 unfold Z;rw[vE,vE,qq G.O g,vK];refine vy rfl λA i=>?_;have b:A⊆G.O.erase e:=vx.mp i;have f:e∉A:=λh=>(vC.mp (b h)).1 rfl;rw[d A b];have a:(G.D e).w q z A=G.w q z A:=rfl;split_ifs with h
 ·rw[a]
  unfold w;rw[G.vq c A,vQ f];ring
 ·ring
lemma Q [Finite V] (G:vk V E) (q:ℝ) (z:E->ℝ)
 (h:0<q) (i:∀e∈G.O,0<=z e) :
 0<G.vl q z:=by
 classical
 unfold vl Z;have d:(∅:ZW E)∈(aP G.O).filter (λ_=>True):=by
  simp
 have g:∀A∈(aP G.O).filter (λ_=>True),0<=G.w q z A:=by
  intro A k;have c:A⊆G.O:=vx.mp (vw.mp k).1;unfold w;exact Z2 (JC h.le _) (v8 λe j=>i e (c j))
 have b:0<G.w q z ∅:=by
  unfold w;simp[JY h]
 have a:=kA (s:=(aP G.O).filter (λ_=>True))
  (f:=λA=>G.w q z A) g d
 exact Jd b (by simpa using a)
lemma vu [Finite V] [ZV E] (G:vk V E) (q:ℝ) (z:E->ℝ)
 (_hq:0<q) (h:∀f∈G.O,0<=z f)
 (e:E) (d:e∈G.O) (a:G.x e=G.y e) (ev:ZW E->Prop)
 (c:∀A⊆G.O.erase e,ev (insert e A) ↔ ev A) :
 G.vm q z ev=(G.D e).vm q z ev:=by
 unfold vm;rw[G.vt q z e d a ev c];unfold vl;have b:G.Z q z (λ_=>True)=(1+z e)*(G.D e).Z q z (λ_=>True) :=G.vt q z e d a _ (λ_ _=>xq)
 rw[b];have g:1+z e≠0:=by linarith [h e d]
 exact Jn _ _ g
private noncomputable def zt [ZY V] (G:ZX V):vk V (Sym2 V):=by
 classical
 exact {
  O:=G.edgeFinset
  x:=λe=>e.out.1
  y:=λe=>e.out.2
 }
lemma q5 [ZY V] (G:ZX V) (A:ZW (Sym2 V)) :
 (zt G).s A=ZT (A:Set (Sym2 V)):=by
 ext x y;simp only[s,zt,fromEdgeSet_adj,kF];constructor
 ·rintro⟨a,e,g,h⟩
  refine⟨?_,a⟩;have f:s(x,y)=e:=by
   rcases h with⟨d,c⟩ | ⟨d,c⟩
   ·rw[<- d,<-c];exact e.out_eq
   ·rw[<- d,<-c,xH];exact e.out_eq
  rw[f];exact g
 ·rintro⟨b,a⟩
  refine⟨a,s(x,y),b,?_⟩;exact xg.mp (s(x,y)).out_eq
end vk
end RC05
namespace RC05.SitePressure
open RC05.vk
variable {V E:Type*}
lemma qC {M:Type*} [AddCommMonoid M] [ZV E]
 (S:ZW E) {e:E} (k:e∈S) (f:ZW E->M) :
 ∑ A∈(aP S),f A=∑ A∈(aP (S.erase e)),(f A+f (insert e A)):=by
 classical
 rw[<- xu (aP S) (λA=>e∉A) f];have c:∑ A∈(aP S).filter (λA=>e∉A),f A =∑ A∈(aP (S.erase e)),f A:=by
  refine vy ?_ (λ_ _=>rfl);ext A;simp only[vw,vx];constructor
  ·rintro⟨i,g⟩ x j
   exact vC.mpr ⟨λh=>g (h ▸ j),i j⟩
  ·intro a
   exact⟨a.trans (kf e S),λh=>(vC.mp (a h)).1 rfl⟩
 have b:∑ A∈(aP S).filter (λA=>¬ e∉A),f A =∑ A∈(aP (S.erase e)),f (insert e A):=by
  refine kg (λA _=>A.erase e) ?_ ?_ ?_ ?_
  ·intro A a
   simp only[vw,vx] at a;exact vx.mpr (kJ e a.1)
  ·intro A1 c A2 b d
   simp only[vw,Vj] at c b;rw[<- kj c.2,<-kj b.2,d]
  ·intro A a
   simp only[vx] at a;refine⟨insert e A,?_,kR (λh=>(vC.mp (a h)).1 rfl)⟩;simp only[vw,vx,Vj];exact⟨kU.mpr ⟨k,a.trans (kf e S)⟩,vZ e A⟩
  ·intro A a
   simp only[vw,Vj] at a;rw[kj a.2]
 rw[c,b,vO]
private noncomputable def qF [Finite V] (G:vk V E) (s:ℝ) (w:E->ℝ):ℝ :=∑ A∈(aP G.O),s ^ G.vn A*∏ e∈A,w e
lemma j5 [ZY V] (G:vk V E) (b:G.O=∅) (c:G.IsConn)
 (s:ℝ) (w:E->ℝ):qF G s w=s:=by
 unfold qF;rw[b,aT,kG,kn,Jz];have d:G.vn ∅=1:=by
  unfold vn;have a:G.s ∅=G.s G.O:=by rw[b]
  rw[a]
  have:Nonempty (aN (G.s G.O)) :=⟨(aO (G.s G.O)) c.nonempty.some⟩
  have:Subsingleton (aN (G.s G.O)):=by
   constructor;intro f e;induction f using ZS.ind with | _ x =>
   induction e using ZS.ind with | _ y =>exact ZS.eq.mpr (c.preconnected x y)
  exact QD
 rw[d,ak]
lemma j8 [Finite V] [ZV E] (G:vk V E) (s:ℝ) (w:E->ℝ)
 {e:E} (d:e∈G.O) (b:G.x e=G.y e) :
 qF G s w=(1+w e)*qF (G.D e) s w:=by unfold qF;rw[qC G.O d,vK];refine vy rfl λA f=>?_;have c:e∉A:=λh=>(vC.mp (vx.mp f h)).1 rfl;have a:(G.D e).vn A=G.vn A:=rfl;rw[a,G.vq b A,vQ c];ring
lemma zK [Finite V] [ZV V] [ZV E]
 (G:vk V E) (s:ℝ) (w:E->ℝ)
 {e:E} (c:e∈G.O) (a:G.x e≠G.y e) :
 qF G s w=qF (G.D e) s w+w e*qF (G.K e a) s w:=by unfold qF;rw[qC G.O c,vO];congr 1;rw[vK];refine vy rfl λA d=>?_;have b:e∉A:=λh=>(vC.mp (vx.mp d h)).1 rfl;rw[G.vo e a A,vQ b];ring
lemma ju [ZV E] (G:vk V E) {e:E}
 (a:G.x e=G.y e) (d:G.IsConn):(G.D e).IsConn:=by
 unfold IsConn at d ⊢;have b:(G.D e).s (G.D e).O=G.s G.O:=by
  by_cases c:e∈G.O
  ·have:=G.vp a (G.O.erase e)
   rw[kj c] at this;exact this.symm
  ·simp[D,k9 c]
 rwa [b]
lemma z6 [ZV V] [ZV E] (G:vk V E)
 {e:E} (f:e∈G.O) (a:G.x e≠G.y e) (b:G.IsConn) :
 (G.K e a).IsConn:=by
 unfold IsConn at b ⊢;let c:=qa (G.x e) (G.y e) a
 have:Nonempty {v:V // v≠G.y e}:=⟨c b.nonempty.some⟩
 refine⟨λp q=>?_⟩;rcases qd (G.x e) (G.y e) a p with⟨x,rfl⟩;rcases qd (G.x e) (G.y e) a q with⟨y,rfl⟩;have d:G.Y (insert e (G.O.erase e)) x y:=by
  rw[kj f];exact b.preconnected x y
 exact(G.X (G.O.erase e) e (G.x e) (G.y e) a rfl rfl
  (G.O.erase e) x y).mpr d
lemma jF [Finite V] [ZV V] [ZV E]
 (G:vk V E) {e:E} (he:e∈G.O) (hne:G.x e≠G.y e)
 (aU:¬ (G.D e).IsConn) (hC:G.IsConn) (A:ZW E) (hA:A⊆G.O.erase e) :
 G.vn A=G.vn (insert e A)+1:=by
 have j:¬ (G.D e).Y (G.O.erase e) (G.x e) (G.y e):=by
  intro g;apply aU
  have:Nonempty V:=hC.nonempty
  refine⟨λx y=>?_⟩;have B:G.Y (insert e (G.O.erase e)) x y:=by
   rw[kj he];exact hC.preconnected x y
  obtain⟨w⟩:=B;induction w with
  | nil=>exact ZU.refl _
  | @cons u v _ m _ ih =>
   rcases m with⟨C,f,hf,b⟩;have L:(G.D e).Y (G.O.erase e) u v:=by
    rcases vX.mp hf with rfl | aW
    ·rcases b with⟨t,q⟩ | ⟨t,q⟩
     ·rw[<- t,<-q];exact g
     ·rw[<- t,<-q];exact g.symm
    ·exact ws ⟨C,f,aW,b⟩
   exact L.trans ih
 have d:¬ G.Y A (G.x e) (G.y e):=λh =>
  j (G.J hA h)
 let c0:=(aO (G.s A)) (G.x e)
 let z:=(aO (G.s A)) (G.y e)
 have P:c0≠z:=λh=>d (ZS.eq.mp h);have a:∀x y:V,G.Y (insert e A) x y ↔
  G.Y A x y \/
  (G.Y A x (G.x e)/\G.Y A (G.y e) y) \/
  (G.Y A x (G.y e)/\G.Y A (G.x e) y):=by
  intro x y;constructor
  ·intro h
   obtain⟨w⟩:=h;induction w with
   | nil=>exact wn (ZU.refl _)
   | @cons u v _ m _ ih =>
    rcases m with⟨C,f,hf,b⟩;rcases vX.mp hf with rfl | aV
    ·rcases b with⟨t,q⟩ | ⟨t,q⟩
     ·rcases ih with k | ⟨o,p⟩ | ⟨n,r⟩
      ·exact wm (wn ⟨t ▸ ZU.refl _,q ▸ k⟩)
      ·exact(d (q ▸ o.symm)).elim
      ·exact wn (t ▸ r)
     ·rcases ih with k | ⟨o,p⟩ | ⟨n,r⟩
      ·exact wm (wm ⟨q ▸ ZU.refl _,t ▸ k⟩)
      ·exact wn (q ▸ p)
      ·exact(d (t ▸ n)).elim
    ·have l:G.Y A u v:=ws ⟨C,f,aV,b⟩
     rcases ih with k | ⟨o,p⟩ | ⟨n,r⟩
     ·exact wn (l.trans k)
     ·exact wm (wn ⟨l.trans o,p⟩)
     ·exact wm (wm ⟨l.trans n,r⟩)
  ·rintro(h | ⟨M,S⟩ | ⟨M,S⟩)
   ·exact G.J (xd e A) h
   ·exact((G.J (xd e A) M).trans
     (G.U (vZ e A))).trans
     (G.J (xd e A) S)
   ·exact((G.J (xd e A) M).trans
     (G.U (vZ e A)).symm).trans
     (G.J (xd e A) S)
 let φ:{c:(aN (G.s A)) // c≠z} ->(aN (G.s (insert e A))) :=
  λc=>xn (λx=>(aO (G.s (insert e A))) x)
   (λx y B=>ZS.eq.mpr
    (G.J (xd e A) B))
   c.1
 have R:wH φ:=by
  constructor
  ·rintro⟨a1,a3⟩ ⟨a2,aZ⟩ aY
   apply wo;induction a1 using ZS.ind with | _ x =>
   induction a2 using ZS.ind with | _ y =>
   have hr:=(a x y).mp (ZS.eq.mp aY);rcases hr with h | ⟨_,S⟩ | ⟨M,_⟩
   ·exact ZS.eq.mpr h
   ·exact(aZ (ZS.eq.mpr S.symm)).elim
   ·exact(a3 (ZS.eq.mpr M)).elim
  ·intro c
   induction c using ZS.ind with | _ x =>
   by_cases W:(aO (G.s A)) x=z
   ·refine⟨⟨c0,P⟩,?_⟩
    exact ZS.eq.mpr
     ((G.U (vZ e A)).trans
      (G.J (xd e A) (ZS.eq.mp W).symm))
   ·exact⟨⟨(aO (G.s A)) x,W⟩,rfl⟩
 have i:w3 {c:(aN (G.s A)) // c≠z} =G.vn (insert e A):=wP (wD φ R)
 unfold vn at i ⊢;classical
 have:ZY (aN (G.s A)):=wM _
 rw[<- i,wu,wu];have N:wl {c:(aN (G.s A)) // c≠z} =wl (aN (G.s A))-1:=by
  rw[wC];have M:wl {c:(aN (G.s A)) // c=z}=1 :=xT.mpr ⟨⟨z,rfl⟩,λ⟨_,W⟩=>wo W⟩
  rw[M]
 rw[N];have hpos:0<wl (aN (G.s A)):=wN.mpr ⟨z⟩;omega
lemma zg [ZV E]
 (u:ℝ) (hu0:0<u) (hu1:u<1) :
 ∀(m:ℕ) (k:Type*) [ZY k] [ZV k] (G:vk k E) (w:E->ℝ),G.O.card=m->G.IsConn->(∀e∈G.O,1<=w e)->qF G (-u) w<0:=by
 intro m;induction m using xr with
 | h m ih =>
  intro k _ _ G w l o p;by_cases t:G.O=∅
  ·rw[j5 G t o];linarith
  ·obtain⟨e,i⟩:=v0.mpr t
   have b:(G.D e).O.card< m:=by
    rw[<- l];exact wU i
   have c:∀f∈(G.D e).O,1<=w f:=λf z=>p f (vL z);by_cases a:G.x e=G.y e
   ·rw[j8 G (-u) w i a]
    have q:=ih _ b k (G.D e) w rfl (ju G a o) c;have r:0<1+w e:=by linarith [p e i]
    exact mul_neg_of_pos_of_neg r q
   ·by_cases d:(G.D e).IsConn
    ·rw[zK G (-u) w i a]
     have h1:=ih _ b k (G.D e) w rfl d c;have L:=ih _ b {v:k // v≠G.y e} (G.K e a) w rfl
      (z6 G i a o) c
     have hwe:0<w e:=by linarith [p e i]
     nlinarith
    ·rw[zK G (-u) w i a]
     have g:qF (G.D e) (-u) w=(-u)*qF (G.K e a) (-u) w:=by
      unfold qF;rw[vK];refine vy rfl λA C=>?_;have n:A⊆G.O.erase e:=vx.mp C;have B:=jF G i a d o A n;have j:(G.D e).vn A=G.vn A:=rfl;rw[j,G.vo e a A,B,JP];ring
     rw[g];have L:=ih _ b {v:k // v≠G.y e} (G.K e a) w rfl
      (z6 G i a o) c
     have hwu:0<w e-u:=by linarith [p e i]
     nlinarith
private noncomputable def qK [ZY V] (G:vk V E):ℤ:=by
 classical
 exact ∑ A∈(aP G.O).filter (λA=>(G.s A).Connected),(-1:ℤ) ^ A.card
lemma jY [ZV E] :
 ∀(m:ℕ) (b:Type*) [ZY b] [ZV b] (G:vk b E),G.O.card=m->Nonempty b ->0<=(-1:ℤ) ^ (wl b-1)*qK G:=by
 intro m;induction m using xr with
 | h m ih =>
  intro b _ _ G l g;classical
  by_cases L:G.O=∅
  ·unfold qK
   rw[L,aT,vE,kG];split_ifs with P
   ·have B:wl b=1:=by
     have:Subsingleton b:=by
      constructor;intro x y;obtain⟨w⟩:=P.preconnected x y;cases w with
      | nil=>rfl
      | cons t _ =>rcases t with⟨_,f,N,_⟩;exact(ks f N).elim
     exact xT.mpr ⟨g.some,λy=>Subsingleton.elim y g.some⟩
    rw[B];norm_num
   ·simp
  ·obtain⟨e,C⟩:=v0.mpr L
   have c:(G.D e).O.card< m:=by
    rw[<- l];exact wU C
   by_cases a:G.x e=G.y e
   ·have j:qK G=0:=by
     unfold qK;rw[vE,qC G.O C];refine vU λA u=>?_;have k:e∉A:=λh=>(vC.mp (vx.mp u h)).1 rfl;rw[G.vp a A,kd k,JP];split_ifs<;>ring
    rw[j,Vt]
   ·have n:qK G=qK (G.D e)-qK (G.K e a):=by
     unfold qK;rw[vE,vE,vE];rw[qC G.O C,vO,sub_eq_add_neg,<- kN]
     congr 1;refine vy rfl λA u=>?_;have k:e∉A:=λh=>(vC.mp (vx.mp u h)).1 rfl;have d:(G.s (insert e A)).Connected ↔
      ((G.K e a).s A).Connected:=by
      constructor
      ·intro z
       have:Nonempty {v:b // v≠G.y e}:=⟨qa (G.x e) (G.y e) a z.nonempty.some⟩
       refine⟨λp q=>?_⟩;rcases qd (G.x e) (G.y e) a p with⟨x,rfl⟩;rcases qd (G.x e) (G.y e) a q with⟨y,rfl⟩;exact(G.X (G.O.erase e) e (G.x e) (G.y e) a rfl rfl A x y).mpr
        (z.preconnected x y)
      ·intro z
       have:Nonempty b:=g
       refine⟨λx y=>?_⟩;exact(G.X (G.O.erase e) e (G.x e) (G.y e) a rfl rfl A x y).mp
        (z.preconnected _ _)
     simp only[d,kd k,JP];split_ifs<;>ring
    rw[n,mul_sub];have B:=ih _ c b (G.D e) rfl g;have r:Nonempty {v:b // v≠G.y e}:=⟨⟨G.x e,a⟩⟩;have h2:=ih _ c {v:b // v≠G.y e} (G.K e a) rfl r;have i:wl {v:b // v≠G.y e}=wl b-1:=by
     rw[wC];have B:wl {v:b // v=G.y e}=1 :=xT.mpr ⟨⟨G.y e,rfl⟩,λ⟨_,M⟩=>wo M⟩
     rw[B]
    have hcard_ge2:2<=wl b :=Zi.mpr ⟨G.x e,G.y e,a⟩
    have o:(-1:ℤ) ^ (wl b-1) =-((-1:ℤ) ^ (wl {v:b // v≠G.y e} - 1)):=by
     rw[i];have u:wl b-1=(wl b-2)+1:=by omega
     have R:wl b-1 - 1=wl b-2:=by omega
     rw[R,u,JP];ring
    have hneg:0<=-((-1:ℤ) ^ (wl b-1)*qK (G.K e a)):=by
     rw[o];linarith
    linarith
end RC05.SitePressure
open scoped BigOperators ENNReal NNReal
namespace RC05.SitePressure
open RC05.vk
section Labeled
private def qe (k:ℕ) (S:ZW (Fin k×Fin k)):vk (Fin k) (Fin k×Fin k) where
 O:=S
 x:=ZA
 y:=ZQ
private noncomputable def qr {k:ℕ} (J:ZW (Fin k)) (a:(aQ J))
 (S:ZW (Fin k×Fin k)) :
 vk {x:Fin k // x∈J} (Fin k×Fin k) where
 O:=S.filter (λe=>e.1∈J/\e.2∈J)
 x e:=if h:e.1∈J then ⟨e.1,h⟩ else ⟨a.choose,a.choose_spec⟩;y e:=if h:e.2∈J then ⟨e.2,h⟩ else ⟨a.choose,a.choose_spec⟩
lemma qL {k:ℕ} (J:ZW (Fin k)) (r:(aQ J))
 (S:ZW (Fin k×Fin k)) (B:S⊆J ×ˢ J) (x y:{v:Fin k // v∈J}) :
 (qr J r S).Y S x y ↔ (qe k S).Y S x.1 y.1:=by
 constructor
 ·intro p
  obtain⟨w⟩:=p;induction w with
  | nil=>exact ZU.refl _
  | @cons u v _ g _ ih =>
   rcases g with⟨l,e,m,c⟩;have d:e.1∈J/\e.2∈J:=vA.mp (B m);have f:((qe k S).s S).Adj u.1 v.1:=by
    refine⟨λh=>l (wo h),e,m,?_⟩;dsimp[qr,qe] at c ⊢;simp only[d.1,d.2,JQ] at c;rcases c with⟨j,i⟩ | ⟨j,i⟩
    ·exact wn ⟨Z6 wp j,Z6 wp i⟩
    ·exact wm ⟨Z6 wp j,Z6 wp i⟩
   exact(aR f).trans ih
 ·intro p
  have n:∀a b:Fin k,(qe k S).Y S a b ->∀(A:a∈J) (z:b∈J),(qr J r S).Y S ⟨a,A⟩ ⟨b,z⟩:=by
   intro a b q;obtain⟨w⟩:=q;induction w with
   | nil=>intro A z;exact ZU.refl _
   | @cons u v _ g _ ih =>
    intro C o;rcases g with⟨l,e,m,c⟩;have d:e.1∈J/\e.2∈J:=vA.mp (B m);have t:v∈J:=by
     dsimp[qe] at c;rcases c with⟨_,i⟩ | ⟨j,_⟩
     ·exact i ▸ d.2
     ·exact j ▸ d.1
    have f:((qr J r S).s S).Adj ⟨u,C⟩ ⟨v,t⟩:=by
     refine⟨λh=>l (Z6 wp h),e,m,?_⟩;dsimp[qr,qe] at c ⊢;simp only[d.1,d.2,JQ];rcases c with⟨j,i⟩ | ⟨j,i⟩
     ·exact wn ⟨wo j,wo i⟩
     ·exact wm ⟨wo j,wo i⟩
    exact(aR f).trans (ih t o)
  exact n x.1 y.1 p x.2 y.2
lemma qO {k:ℕ} (J:ZW (Fin k))
 (S:ZW (Fin k×Fin k)) (j:S⊆J ×ˢ J) {x y:Fin k} (d:x∉J)
 (h:(qe k S).Y S x y):x=y:=by
 obtain⟨w⟩:=h;cases w with
 | nil=>rfl
 | @cons _ v _ c _ =>
  rcases c with⟨_,e,i,b⟩;have a:e.1∈J/\e.2∈J:=vA.mp (j i);dsimp[qe] at b;rcases b with⟨g,_⟩ | ⟨_,f⟩
  ·exact(d (g ▸ a.1)).elim
  ·exact(d (f ▸ a.2)).elim
private noncomputable def qN {k:ℕ} (J:ZW (Fin k)) (A:ZW (Fin k×Fin k)):ℕ :=(qe k A).vn A-(k-J.card)
lemma q6 {k:ℕ} (J:ZW (Fin k)) (g:(aQ J))
 (A:ZW (Fin k×Fin k)) (i:A⊆J ×ˢ J) :
 qN J A=(qr J g A).vn A:=by
 unfold qN vn;let f:(aN ((qr J g A).s A)) ⊕ {x:Fin k // x∉J} ->(aN ((qe k A).s A)) :=
  Sum.elim
   (xn (λx=>(aO ((qe k A).s A)) x.1)
    (λx y d=>ZS.eq.mpr
     ((qL J g A i x y).mp d)))
   (λx=>(aO ((qe k A).s A)) x.1)
 have h:wH f:=by
  constructor
  ·intro a b e
   cases a with
   | inl n =>
    cases b with
    | inl l =>
     congr 1;induction n using ZS.ind with | _ x =>
     induction l using ZS.ind with | _ y =>
     exact ZS.eq.mpr
      ((qL J g A i x y).mpr (ZS.eq.mp e))
    | inr y =>
     induction n using ZS.ind with | _ x =>
     have j:=(ZS.eq.mp e).symm;have d:=qO J A i y.2 j;exact(y.2 (d ▸ x.2)).elim
   | inr x =>
    cases b with
    | inl l =>
     induction l using ZS.ind with | _ y =>
     have j:=ZS.eq.mp e;have d:=qO J A i x.2 j;exact(x.2 (d ▸ y.2)).elim
    | inr y =>
     congr 1;apply wo;exact qO J A i x.2 (ZS.eq.mp e)
  ·intro c
   induction c using ZS.ind with | _ x =>
   by_cases m:x∈J
   ·exact⟨Sum.inl ((aO ((qr J g A).s A)) ⟨x,m⟩),rfl⟩
   ·exact⟨Sum.inr ⟨x,m⟩,rfl⟩
 have hcard:w3 (aN ((qe k A).s A)) =w3 (aN ((qr J g A).s A))+(k-J.card):=by
  rw[<- wP (wD f h)];classical
  let:ZY (aN ((qr J g A).s A)):=wM _
  rw[wu,wu,xh,wC,xw,wV]
 omega
private def zl {k:ℕ} (J:ZW (Fin k)) (S:ZW (Fin k×Fin k)):Prop :=(aQ J)/\∀x∈J,∀y∈J,(qe k S).Y S x y
lemma jg {E:Type*} [ZV E]
 (u:ℝ) (bL:0<u) (bK:u<1) :
 ∀(n:ℕ) (W:Type*) [ZY W] [ZV W] (G:vk W E) (w:E->ℝ),wl W=n->(∀e∈G.O,1<=w e) ->0<(-1:ℝ) ^ G.vn G.O*qF G (-u) w:=by
 intro n;induction n using xr with
 | h n ih =>
  intro W _ _ G w bG hw;by_cases hE:IsEmpty W
  ·have bR:G.O=∅:=by
    ext e;simp only[ks,aw];intro _;exact hE.false (G.x e)
   have bP:G.vn G.O=0:=by
    unfold vn
    have:IsEmpty (aN (G.s G.O)) :=⟨λc=>by induction c using ZS.ind with | _ x=>exact hE.false x⟩
    simp
   rw[bP,ar,JA];unfold qF;rw[bR,aT,kG,kn,Jz];have bO:G.vn ∅=0:=by rw[<- bR];exact bP
   rw[bO,ar];norm_num
  ·rw[not_isEmpty_iff] at hE
   classical
   let x0:W:=hE.some
   let C:ZW W:=Finset.univ.filter (λx=>G.Y G.O x0 x)
   have a5:x0∈C:=vw.mpr ⟨vF _,ZU.refl _⟩;let L:ZW E:=G.O.filter (λe=>G.x e∈C)
   let R:ZW E:=G.O.filter (λe=>G.x e∉C)
   have a4:Disjoint L R :=wZ.mpr (λ_ _ k j=>j k)
   have l:G.O=L∪R:=by
    ext e;simp only[L,R,vG,vw];tauto
   have f:∀e∈G.O,G.x e∈C ↔ G.y e∈C:=by
    intro e t;simp only[C,vw,vF,Jg];exact⟨λh=>h.trans (G.U t),λh=>h.trans (G.U t).symm⟩
   let GC:vk {x:W // x∈C} E :=
    {O:=L
     x:=λe=>if h:G.x e∈C then ⟨G.x e,h⟩ else ⟨x0,a5⟩
     y:=λe=>if h:G.y e∈C then ⟨G.y e,h⟩ else ⟨x0,a5⟩ }
   have q:∀x y:{v:W // v∈C},∀A⊆L,GC.Y A x y ↔ G.Y A x.1 y.1:=by
    intro x y A hA;constructor
    ·intro hr;obtain⟨p⟩:=hr
     induction p with
     | nil=>exact ZU.refl _
     | @cons a b _ i _ ihp =>
      rcases i with⟨B,e,t,d⟩;have o:e∈G.O:=(vw.mp (hA t)).1;have m:G.x e∈C:=(vw.mp (hA t)).2;have S:G.y e∈C:=(f e o).mp m;dsimp[GC] at d;simp only[m,S,JQ] at d;have g:(G.s A).Adj a.1 b.1 :=
       ⟨λh=>B (wo h),e,t,
        d.imp (λ⟨k,j⟩=>⟨Z6 wp k,Z6 wp j⟩)
         (λ⟨k,j⟩=>⟨Z6 wp k,Z6 wp j⟩)⟩
      exact(aR g).trans ihp
    ·intro hr
     have bm:∀a b:W,G.Y A a b->∀(ha:a∈C) (hb:b∈C),GC.Y A ⟨a,ha⟩ ⟨b,hb⟩:=by
      intro a b B;obtain⟨p⟩:=B;induction p with
      | nil=>intro _ _;exact ZU.refl _
      | @cons a b _ i _ ihp =>
       intro ha bI;rcases i with⟨a6,e,t,d⟩;have o:e∈G.O:=(vw.mp (hA t)).1;have m:G.x e∈C:=(vw.mp (hA t)).2;have S:G.y e∈C:=(f e o).mp m;have hb:b∈C:=d.elim (λ⟨_,j⟩=>j ▸ S) (λ⟨k,_⟩=>k ▸ m);have g:(GC.s A).Adj ⟨a,ha⟩ ⟨b,hb⟩:=by
        refine⟨λh=>a6 (Z6 wp h),e,t,?_⟩;dsimp[GC];simp only[m,S,JQ];exact d.imp (λ⟨k,j⟩=>⟨wo k,wo j⟩)
         (λ⟨k,j⟩=>⟨wo k,wo j⟩)
       exact(aR g).trans (ihp hb bI)
     exact bm x.1 y.1 hr x.2 y.2
   have P:GC.IsConn:=by
    have:Nonempty {x:W // x∈C}:=⟨⟨x0,a5⟩⟩
    refine⟨λx y=>(q x y L (Subset.refl _)).mpr ?_⟩;have hx:G.Y G.O x0 x.1:=(vw.mp x.2).2;have hy:G.Y G.O x0 y.1:=(vw.mp y.2).2;have bh:=hx.symm.trans hy;obtain⟨p⟩:=bh;have aV:∀a b:W,(G.s G.O).Walk a b->a∈C->G.Y L a b:=by
     intro a b p;induction p with
     | nil=>intro _;exact ZU.refl _
     | @cons a b _ i _ ihp =>
      intro ha;rcases i with⟨a6,e,t,d⟩;have m:G.x e∈C :=
       d.elim (λ⟨k,_⟩=>k.symm ▸ ha)
        (λ⟨_,j⟩=>(f e t).mpr (j.symm ▸ ha))
      have S:G.y e∈C:=(f e t).mp m;have hb:b∈C:=d.elim (λ⟨_,j⟩=>j ▸ S) (λ⟨k,_⟩=>k ▸ m);have g:(G.s L).Adj a b:=⟨a6,e,vw.mpr ⟨t,m⟩,d⟩;exact(aR g).trans (ihp hb)
    exact aV x.1 y.1 p x.2
   have hGC_neg:qF GC (-u) w<0 :=
    zg u bL bK L.card {x:W // x∈C} GC w rfl P
     (λe t=>hw e (vw.mp t).1)
   have bg:GC.vn L=1:=by
    unfold vn
    have:Nonempty (aN (GC.s L)) :=⟨(aO (GC.s L)) ⟨x0,a5⟩⟩
    have:Subsingleton (aN (GC.s L)):=⟨λc1 c2=>by
     induction c1 using ZS.ind with | _ a =>
     induction c2 using ZS.ind with | _ b =>exact ZS.eq.mpr (P.preconnected a b)⟩
    exact QD
   by_cases hR:∀x:W,x∈C
   ·have bb:R=∅:=by
     ext e;simp only[R,vw,ks,aw,not_and];intro _ hn;exact hn (hR _)
    have bz:L=G.O:=by rw[l,bb,kh]
    have a7:G.IsConn:=by
     have:Nonempty W:=hE
     exact⟨λa b=>(G.J (by rw[bz])
      ((q ⟨a,hR a⟩ ⟨b,hR b⟩ L (Subset.refl _)).mp
       (P.preconnected ⟨a,hR a⟩ ⟨b,hR b⟩)))⟩
    have hG_neg:qF G (-u) w<0 :=zg u bL bK G.O.card W G w rfl a7 hw
    have bn:G.vn G.O=1:=by
     unfold vn
     have:Nonempty (aN (G.s G.O)) :=⟨(aO (G.s G.O)) x0⟩
     have:Subsingleton (aN (G.s G.O)):=⟨λc1 c2=>by
      induction c1 using ZS.ind with | _ a =>
      induction c2 using ZS.ind with | _ b =>exact ZS.eq.mpr (a7.preconnected a b)⟩
     exact QD
    rw[bn,ak];linarith
   ·push Not at hR
    obtain⟨y0,bD⟩:=hR;let GR:vk {x:W // x∉C} E :=
     {O:=R
      x:=λe=>if h:G.x e∉C then ⟨G.x e,h⟩ else ⟨y0,bD⟩
      y:=λe=>if h:G.y e∉C then ⟨G.y e,h⟩ else ⟨y0,bD⟩ }
    have bv:wl {x:W // x∉C}<n:=by
     rw[<- bG];exact Zj (p:=λx:W=>x∉C) (Vj.mpr a5)
    have bx:=ih _ bv {x:W // x∉C} GR w rfl
     (λe t=>hw e (vw.mp t).1)
    have aY:∀x y:{v:W // v∉C},∀A⊆R,GR.Y A x y ↔ G.Y A x.1 y.1:=by
     intro x y A hA;constructor
     ·intro hr;obtain⟨p⟩:=hr
      induction p with
      | nil=>exact ZU.refl _
      | @cons a b _ i _ ihp =>
       rcases i with⟨B,e,t,d⟩;have o:e∈G.O:=(vw.mp (hA t)).1;have r:G.x e∉C:=(vw.mp (hA t)).2;have a3:G.y e∉C:=λht=>r ((f e o).mpr ht);dsimp[GR] at d;simp only[r,a3,aA,JQ] at d;have g:(G.s A).Adj a.1 b.1 :=
        ⟨λh=>B (wo h),e,t,
         d.imp (λ⟨k,j⟩=>⟨Z6 wp k,Z6 wp j⟩)
          (λ⟨k,j⟩=>⟨Z6 wp k,Z6 wp j⟩)⟩
       exact(aR g).trans ihp
     ·intro hr
      have bm:∀a b:W,G.Y A a b->∀(ha:a∉C) (hb:b∉C),GR.Y A ⟨a,ha⟩ ⟨b,hb⟩:=by
       intro a b B;obtain⟨p⟩:=B;induction p with
       | nil=>intro _ _;exact ZU.refl _
       | @cons a b _ i _ ihp =>
        intro ha bI;rcases i with⟨a6,e,t,d⟩;have o:e∈G.O:=(vw.mp (hA t)).1;have r:G.x e∉C:=(vw.mp (hA t)).2;have a3:G.y e∉C:=λht=>r ((f e o).mpr ht);have hb:b∉C:=d.elim (λ⟨_,j⟩=>j ▸ a3) (λ⟨k,_⟩=>k ▸ r);have g:(GR.s A).Adj ⟨a,ha⟩ ⟨b,hb⟩:=by
         refine⟨λh=>a6 (Z6 wp h),e,t,?_⟩;dsimp[GR];simp only[r,a3,aA,JQ];exact d.imp (λ⟨k,j⟩=>⟨wo k,wo j⟩)
          (λ⟨k,j⟩=>⟨wo k,wo j⟩)
        exact(aR g).trans (ihp hb bI)
      exact bm x.1 y.1 hr x.2 y.2
    have z:∀N⊆L,∀M⊆R,G.vn (N∪M)=GC.vn N+GR.vn M:=by
     intro N a9 M a8;unfold vn;have aU:∀a b:W,G.Y (N∪M) a b->(a∈C ↔ b∈C):=by
      intro a b B;obtain⟨p⟩:=B;induction p with
      | nil=>exact xq
      | @cons a b _ i _ ihp =>
       rcases i with⟨_,e,t,d⟩;rcases vG.mp t with aX | aW
       ·have o:e∈G.O:=(vw.mp (a9 aX)).1
        have m:G.x e∈C:=(vw.mp (a9 aX)).2;have S:G.y e∈C:=(f e o).mp m;have b5:a∈C:=d.elim (λ⟨k,_⟩=>k ▸ m) (λ⟨_,j⟩=>j ▸ S);have bZ:b∈C:=d.elim (λ⟨_,j⟩=>j ▸ S) (λ⟨k,_⟩=>k ▸ m);exact(VL b5 bZ).trans ihp
       ·have o:e∈G.O:=(vw.mp (a8 aW)).1
        have r:G.x e∉C:=(vw.mp (a8 aW)).2;have a3:G.y e∉C:=λht=>r ((f e o).mpr ht);have b4:a∉C:=d.elim (λ⟨k,_⟩=>k ▸ r) (λ⟨_,j⟩=>j ▸ a3);have bY:b∉C:=d.elim (λ⟨_,j⟩=>j ▸ a3) (λ⟨k,_⟩=>k ▸ r);exact(VM b4 bY).trans ihp
     have be:∀a b:W,a∈C->b∈C ->(G.Y (N∪M) a b ↔ G.Y N a b):=by
      intro a b ha hb;constructor
      ·intro hr;obtain⟨p⟩:=hr
       have aV:∀u v:W,(G.s (N∪M)).Walk u v->u∈C->G.Y N u v:=by
        intro u v p;induction p with
        | nil=>intro _;exact ZU.refl _
        | @cons u v _ i _ ihp =>
         intro hu;rcases i with⟨bE,e,t,d⟩;rcases vG.mp t with aX | aW
         ·have o:=(vw.mp (a9 aX)).1
          have m:=(vw.mp (a9 aX)).2;have hv:v∈C:=d.elim (λ⟨_,j⟩=>j ▸ (f e o).mp m)
           (λ⟨k,_⟩=>k ▸ m)
          have g:(G.s N).Adj u v:=⟨bE,e,aX,d⟩;exact(aR g).trans (ihp hv)
         ·have o:=(vw.mp (a8 aW)).1
          have r:=(vw.mp (a8 aW)).2;have a3:G.y e∉C:=λht=>r ((f e o).mpr ht);exact(d.elim (λ⟨k,_⟩=>r (k.symm ▸ hu))
           (λ⟨_,j⟩=>a3 (j.symm ▸ hu))).elim
       exact aV a b p ha
      ·exact G.J vN
     have bd:∀a b:W,a∉C->b∉C ->(G.Y (N∪M) a b ↔ G.Y M a b):=by
      intro a b ha hb;constructor
      ·intro hr;obtain⟨p⟩:=hr
       have aV:∀u v:W,(G.s (N∪M)).Walk u v->u∉C->G.Y M u v:=by
        intro u v p;induction p with
        | nil=>intro _;exact ZU.refl _
        | @cons u v _ i _ ihp =>
         intro hu;rcases i with⟨bE,e,t,d⟩;rcases vG.mp t with aX | aW
         ·have o:=(vw.mp (a9 aX)).1
          have m:=(vw.mp (a9 aX)).2;have S:=(f e o).mp m;exact(d.elim (λ⟨k,_⟩=>hu (k.symm ▸ m))
           (λ⟨_,j⟩=>hu (j.symm ▸ S))).elim
         ·have o:=(vw.mp (a8 aW)).1
          have r:=(vw.mp (a8 aW)).2;have hv:v∉C:=d.elim
           (λ⟨_,j⟩=>j ▸ λht=>r ((f e o).mpr ht))
           (λ⟨k,_⟩=>k ▸ r)
          have g:(G.s M).Adj u v:=⟨bE,e,aW,d⟩;exact(aR g).trans (ihp hv)
       exact aV a b p ha
      ·exact G.J vR
     let φ:(aN (GC.s N)) ⊕ (aN (GR.s M)) ->(aN (G.s (N∪M))) :=
      Sum.elim
       (xn (λx=>(aO (G.s (N∪M))) x.1)
        (λx y bh=>ZS.eq.mpr
         (G.J vN ((q x y N a9).mp bh))))
       (xn (λx=>(aO (G.s (N∪M))) x.1)
        (λx y bh=>ZS.eq.mpr
         (G.J vR ((aY x y M a8).mp bh))))
     have bQ:wH φ:=by
      constructor
      ·intro a b B;cases a with
       | inl c1=>cases b with
        | inl c2 =>
         congr 1;induction c1 using ZS.ind with | _ x =>
         induction c2 using ZS.ind with | _ y =>
         exact ZS.eq.mpr
          ((q x y N a9).mpr ((be x.1 y.1 x.2 y.2).mp
           (ZS.eq.mp B)))
        | inr c2 =>
         induction c1 using ZS.ind with | _ x =>
         induction c2 using ZS.ind with | _ y =>
         exact(y.2 ((aU x.1 y.1 (ZS.eq.mp B)).mp x.2)).elim
       | inr c1=>cases b with
        | inl c2 =>
         induction c1 using ZS.ind with | _ x =>
         induction c2 using ZS.ind with | _ y =>
         exact(x.2 ((aU x.1 y.1 (ZS.eq.mp B)).mpr y.2)).elim
        | inr c2 =>
         congr 1;induction c1 using ZS.ind with | _ x =>
         induction c2 using ZS.ind with | _ y =>
         exact ZS.eq.mpr
          ((aY x y M a8).mpr ((bd x.1 y.1 x.2 y.2).mp
           (ZS.eq.mp B)))
      ·intro c;induction c using ZS.ind with | _ x =>
       by_cases hx:x∈C
       ·exact⟨Sum.inl ((aO (GC.s N)) ⟨x,hx⟩),rfl⟩
       ·exact⟨Sum.inr ((aO (GR.s M)) ⟨x,hx⟩),rfl⟩
     rw[<- wP (wD φ bQ)];have k:ZY (aN (GC.s N)):=wM _;have j:ZY (aN (GR.s M)):=wM _;exact wu.trans (by rw[xh,<-wu,<-wu])
    have bw:qF G (-u) w=qF GC (-u) w*qF GR (-u) w:=by
     unfold qF;rw[ki,<-sum_product'];refine kg (λA _=>(A∩L,A∩R)) ?_ ?_ ?_ ?_
     ·intro A _
      exact vA.mpr ⟨vx.mpr ke,vx.mpr ke⟩
     ·intro N k M j bN
      have bq:=vx.mp k;have bp:=vx.mp j;have aX:N∩L=M∩L:=Z6 ZA bN;have aW:N∩R=M∩R:=Z6 ZQ bN
      calc N=N∩(L∪R):=by rw[<- l,x8.mpr bq]
       _=(N∩L)∪(N∩R):=xE N L R
       _=(M∩L)∪(M∩R):=by rw[aX,aW]
       _=M∩(L∪R):=(xE M L R).symm
       _=M:=by rw[<- l,x8.mpr bp]
     ·intro⟨N,M⟩ hP
      rcases vA.mp hP with⟨k,j⟩;have bq:=vx.mp k;have bp:=vx.mp j;refine⟨N∪M,vx.mpr (by rw[l];exact ww bq bp),?_⟩;apply xx
      ·ext e;simp only[vJ,vG]
       exact⟨λ⟨h,bX⟩=>h.elim id (λbA=>(vM.mp a4 bX (bp bA)).elim),λbB=>⟨wn bB,bq bB⟩⟩
      ·ext e;simp only[vJ,vG]
       exact⟨λ⟨h,bW⟩=>h.elim (λbB=>(vM.mp a4 (bq bB) bW).elim) id,λbA=>⟨wm bA,bp bA⟩⟩
     ·intro A hA
      have b6:=vx.mp hA;have bj:A=(A∩L)∪(A∩R):=by
       rw[<- xE,<-l,x8.mpr b6]
      have bu:Disjoint (A∩L) (A∩R) :=a4.mono ke ke
      conv_lhs=>rw[bj]
      rw[z (A∩L) ke (A∩R) ke,Jy,v4 bu]
      ring
    have bl:G.vn G.O=1+GR.vn R:=by
     rw[l,z L (Subset.refl _) R (Subset.refl _),bg]
    rw[bl,bw,Jy,ak];have bF:0<(-1:ℝ)*qF GC (-u) w:=by linarith
    calc (0:ℝ)<((-1:ℝ)*qF GC (-u) w)*((-1:ℝ) ^ GR.vn R*qF GR (-u) w) :=Jl bF bx
     _=(-1)*(-1) ^ GR.vn R*(qF GC (-u) w*qF GR (-u) w):=by ring
variable {V:Type*} [DecidableEq V]
private def qx (H:ZX V) [DecidableRel H.Adj] {k:ℕ} (τ:Fin k->V) (J:ZW (Fin k)) :
 ZW (Fin k×Fin k) :=(J ×ˢ J).filter (λe=>e.1<e.2/\H.Adj (τ e.1) (τ e.2))
private def qD {k:ℕ} (τ:Fin k->V) (J:ZW (Fin k)):ZW (Fin k×Fin k) :=(J ×ˢ J).filter (λe=>e.1<e.2/\τ e.1=τ e.2)
private noncomputable def qw (u:ℝ) (v:Sym2 V->ℝ) {k:ℕ} (τ:Fin k->V)
 (J:ZW (Fin k)) (A B L:ZW (Fin k×Fin k)):ℝ :=
 (∏ e∈A,v s(τ e.1,τ e.2))*(∏ e∈B,v s(τ e.1,τ e.2)) *(-u) ^ qN J A*(-1:ℝ) ^ L.card
private noncomputable def FL (H:ZX V) [DecidableRel H.Adj] (u:ℝ) (v:Sym2 V->ℝ)
 {k:ℕ} (τ:Fin k->V) (J:ZW (Fin k)):ℝ:=by
 classical
 exact ∑ A∈(aP (qx H τ J)),
  ∑ B∈(aP (qx H τ J)),
   ∑ L∈(aP (qD τ J)),qw u v τ J A B L
private noncomputable def cL (H:ZX V) [DecidableRel H.Adj] (u:ℝ) (v:Sym2 V->ℝ)
 {k:ℕ} (τ:Fin k->V) (J:ZW (Fin k)):ℝ:=by
 classical
 exact ∑ A∈(aP (qx H τ J)),
  ∑ B∈(aP (qx H τ J)),
   ∑ L∈(aP (qD τ J)).filter (λL=>zl J (A∪B∪L)),qw u v τ J A B L
lemma zh (H:ZX V) [DecidableRel H.Adj] (u:ℝ) (v:Sym2 V->ℝ)
 {k:ℕ} (τ:Fin k->V) (J:ZW (Fin k)) (a:¬ x4 τ J) :
 FL H u v τ J=0:=by
 classical
 unfold x4 at a;push Not at a;rcases a with⟨p,j,q,i,hτ,c⟩;have b:∃e∈qD τ J,True:=by
  rcases aF c with d | f
  ·exact⟨(p,q),vw.mpr ⟨vA.mpr ⟨j,i⟩,d,hτ⟩,J4⟩
  ·exact⟨(q,p),vw.mpr ⟨vA.mpr ⟨i,j⟩,f,hτ.symm⟩,J4⟩
 rcases b with⟨e,l,_⟩;unfold FL;refine vU λA _=>vU λB _=>?_;rw[qC (qD τ J) l];refine vU λL m=>?_;have g:e∉L:=λh=>(vC.mp (vx.mp m h)).1 rfl;unfold qw;rw[kd g,JP];ring
lemma jH (H:ZX V) [DecidableRel H.Adj] (u:ℝ) (v:Sym2 V->ℝ)
 {k:ℕ} (τ:Fin k->V) (J:ZW (Fin k)) (c:x4 τ J) :
 FL H u v τ J =
  (∏ e∈qx H τ J,(1+v s(τ e.1,τ e.2))) *
   ∑ A∈(aP (qx H τ J)),(-u) ^ qN J A*∏ e∈A,v s(τ e.1,τ e.2):=by
 classical
 have a:qD τ J=∅:=by
  ext e;simp only[qD,vw,vA,ks,aw,not_and];intro⟨i,g⟩ d hτ;exact ne_of_lt d (c i g hτ)
 unfold FL;simp only[a,aT,kG,qw,wf,ar,Jz]
 have b:∑ B∈(aP (qx H τ J)),∏ e∈B,v s(τ e.1,τ e.2) =∏ e∈qx H τ J,(1+v s(τ e.1,τ e.2)):=by exact(km (s:=qx H τ J) (f:=λe=>v s(τ e.1,τ e.2))).symm
 rw[vK];refine vy rfl λA _=>?_
 calc ∑ B∈(aP (qx H τ J)),(∏ e∈A,v s(τ e.1,τ e.2))*(∏ e∈B,v s(τ e.1,τ e.2))*(-u) ^ qN J A
  =(∑ B∈(aP (qx H τ J)),∏ e∈B,v s(τ e.1,τ e.2)) *((-u) ^ qN J A*∏ e∈A,v s(τ e.1,τ e.2)):=by rw[kb];refine vy rfl λB _=>by ring
  _=(∏ e∈qx H τ J,(1+v s(τ e.1,τ e.2))) *((-u) ^ qN J A*∏ e∈A,v s(τ e.1,τ e.2)):=by rw[b]
lemma jU (H:ZX V) [DecidableRel H.Adj]
 (u:ℝ) (bG:0<u) (bF:u<1) (v:Sym2 V->ℝ) (hv:∀e,0<=v e)
 {k:ℕ} (τ:Fin k->V) (J:ZW (Fin k)) (hJ:(aQ J)) :
 cL H u v τ J<=0:=by
 classical
 let r:=qx H τ J
 let EH:=qD τ J
 let d:Fin k×Fin k->ℝ:=λe=>v s(τ e.1,τ e.2)
 have aY:r⊆J ×ˢ J:=vI _ _;have aZ:EH⊆J ×ˢ J:=vI _ _;have bK:cL H u v τ J =
  ∑ D∈(aP r),
   (∑ p∈((aP r) ×ˢ (aP r)).filter (λp=>p.1∪p.2=D),(∏ e∈p.1,d e)*(∏ e∈p.2,d e)*(-u) ^ qN J p.1) *
   (∑ L∈(aP EH).filter (λL=>zl J (D∪L)),(-1:ℝ) ^ L.card):=by
  unfold cL
  calc ∑ A∈(aP r),∑ B∈(aP r),∑ L∈(aP EH).filter (λL=>zl J (A∪B∪L)),qw u v τ J A B L
   = ∑ p∈(aP r) ×ˢ (aP r),
    ((∏ e∈p.1,d e)*(∏ e∈p.2,d e)*(-u) ^ qN J p.1) *∑ L∈(aP EH).filter (λL=>zl J (p.1∪p.2∪L)),(-1:ℝ) ^ L.card:=by rw[kK];refine vy rfl λA _=>vy rfl λB _=>?_;rw[vK];rfl
   _=∑ D∈(aP r),∑ p∈((aP r) ×ˢ (aP r)).filter (λp=>p.1∪p.2=D),
    ((∏ e∈p.1,d e)*(∏ e∈p.2,d e)*(-u) ^ qN J p.1) *∑ L∈(aP EH).filter (λL=>zl J (D∪L)),(-1:ℝ) ^ L.card:=by
        rw[<- w4 (s:=(aP r) ×ˢ (aP r)) (t:=(aP r))
         (g:=λp=>p.1∪p.2)
         (λp hp=>by
          rcases vA.mp hp with⟨M,G⟩;exact vx.mpr
           (v3 (vx.mp M) (vx.mp G)))]
        refine vy rfl λD _=>vy rfl λp hp=>?_;rw[(vw.mp hp).2]
   _=_:=by refine vy rfl λD _=>?_;rw[kb]
 rw[bK];refine Qn λD hD=>?_;have E:D⊆r:=vx.mp hD;have C:D⊆J ×ˢ J:=E.trans aY;let j:=qr J hJ D
 have o:j.O=D:=by
  ext e;simp only[j,qr,vw,and_iff_left_iff_imp];intro he;exact vA.mp (C he)
 have bT:∑ p∈((aP r) ×ˢ (aP r)).filter (λp=>p.1∪p.2=D),(∏ e∈p.1,d e)*(∏ e∈p.2,d e)*(-u) ^ qN J p.1 =(∏ e∈D,d e)*qF j (-u) (λe=>1+d e):=by
  have a5:∑ p∈((aP r) ×ˢ (aP r)).filter (λp=>p.1∪p.2=D),(∏ e∈p.1,d e)*(∏ e∈p.2,d e)*(-u) ^ qN J p.1 =
   ∑ q∈(aP D).sigma (λA=>(aP A)),(∏ e∈D,d e)*(∏ e∈q.2,d e)*(-u) ^ qN J q.1:=by
   refine kg (λp _=>⟨p.1,p.1∩p.2⟩) ?_ ?_ ?_ ?_
   ·intro p hp
    rcases vw.mp hp with⟨_,hU⟩;exact kZ.mpr ⟨vx.mpr (hU ▸ vN),vx.mpr kV⟩
   ·intro p1 M p2 G bz
    have bQ:=(vw.mp M).2;have bP:=(vw.mp G).2;have hA:p1.1=p2.1:=Z6 Sigma.fst bz;have hI:p1.1∩p1.2=p2.1∩p2.2:=by
     have:=eq_of_heq (Sigma.mk.inj bz).2
     exact this
    apply xx hA;ext e;have bN:e∈p1.1∪p1.2 ↔ e∈D:=by rw[bQ]
    have bM:e∈p2.1∪p2.2 ↔ e∈D:=by rw[bP]
    have hi:e∈p1.1∩p1.2 ↔ e∈p2.1∩p2.2:=by rw[hI]
    simp only[vG,vJ,hA] at bN bM hi;tauto
   ·intro q hq
    rcases kZ.mp hq with⟨bq,bS⟩;have S:=vx.mp bq;have a3:=vx.mp bS;refine⟨(q.1,(D \ q.1)∪q.2),?_,?_⟩
    ·refine vw.mpr ⟨vA.mpr ⟨vx.mpr (S.trans E),vx.mpr ((v3 v5 (a3.trans S)).trans E)⟩,?_⟩
     ext e;simp only[vG,vz];exact⟨λh=>h.elim (λM=>S M) (λG=>G.elim x9 (λh3=>S (a3 h3))),λh=>by
    by_cases he:e∈q.1;exact wn he;exact wm (wn ⟨h,he⟩)⟩
    ·refine Sigma.ext rfl (heq_of_eq ?_)
     ext e;simp only[vJ,vG,vz];exact⟨λ⟨M,G⟩=>G.elim (λ⟨_,hn⟩=>(hn M).elim) id,λh=>⟨a3 h,wm h⟩⟩
   ·intro p hp
    have hU:=(vw.mp hp).2;have bg:(∏ e∈p.1,d e)*(∏ e∈p.2,d e) =(∏ e∈p.1∪p.2,d e)*(∏ e∈p.1∩p.2,d e) :=(Zk (s₁:=p.1) (s₂:=p.2) (f:=d)).symm
    rw[bg,hU]
  rw[a5,wi];unfold qF;rw[o,vK];refine vy rfl λA hA=>?_;have bq:A⊆D:=vx.mp hA;have bk:qN J A=j.vn A:=by
   rw[q6 J hJ A (bq.trans C)];rfl
  dsimp only;rw[bk];have a9:∑ B∈(aP A),∏ e∈B,d e=∏ e∈A,(1+d e):=by
   exact(km (s:=A) (f:=d)).symm
  calc ∑ B∈(aP A),(∏ e∈D,d e)*(∏ e∈B,d e)*(-u) ^ j.vn A
   =(∏ e∈D,d e)*((-u) ^ j.vn A*∑ B∈(aP A),∏ e∈B,d e):=by rw[vK,vK];refine vy rfl λB _=>by ring
   _=(∏ e∈D,d e)*((-u) ^ j.vn A*∏ e∈A,(1+d e)):=by rw[a9]
 let VQ:=(aN (j.s D))
 let N:{x:Fin k // x∈J}:=⟨hJ.choose,hJ.choose_spec⟩
 let mk:Fin k->VQ:=λx =>
  if h:x∈J then (aO (j.s D)) ⟨x,h⟩
  else (aO (j.s D)) N
 let c:vk VQ (Fin k×Fin k) :={O:=EH,x:=λe=>mk e.1,y:=λe=>mk e.2 }
 have n:∀L⊆EH,zl J (D∪L) ↔ (c.s L).Connected:=by
  intro L hL;have bb:L⊆J ×ˢ J:=hL.trans aZ;have hDL_J:D∪L⊆J ×ˢ J:=v3 C bb;constructor
  ·rintro⟨_,a6⟩
   have:Nonempty VQ:=⟨(aO (j.s D)) N⟩
   refine⟨λc1 c2=>?_⟩;induction c1 using ZS.ind with | _ x =>
   induction c2 using ZS.ind with | _ y =>
   obtain⟨p⟩:=a6 x.1 x.2 y.1 y.2;have bf:∀a b:Fin k,((qe k (D∪L)).s (D∪L)).Walk a b ->(c.s L).Reachable (mk a) (mk b):=by
    intro a b p;induction p with
    | nil=>exact ZU.refl _
    | @cons a b _ aX _ ih =>
     rcases aX with⟨hab,e,he,m⟩;have be:(c.s L).Reachable (mk a) (mk b):=by
      rcases vG.mp he with bA | a7
      ·have P:e.1∈J/\e.2∈J:=vA.mp (C bA)
       have R:mk e.1=mk e.2:=by
        dsimp only[mk];simp only[P.1,P.2,JQ];have l:=j.U bA;dsimp only[j,qr] at l;simp only[P.1,P.2,JQ] at l;exact ZS.eq.mpr l
       dsimp[qe] at m;rcases m with⟨M,G⟩ | ⟨M,G⟩
       ·rw[<- M,<-G,R]
       ·rw[<- M,<-G,R]
      ·have P:=c.U a7
       dsimp[qe] at m;rcases m with⟨M,G⟩ | ⟨M,G⟩
       ·rw[<- M,<-G];exact P
       ·rw[<- M,<-G];exact P.symm
     exact be.trans ih
   have:=bf x.1 y.1 p
   dsimp only[mk] at this;simpa only [x.2,y.2,JQ] using this
  ·intro hC
   refine⟨hJ,λx hx y hy=>?_⟩;have i:∀u v:{a:Fin k // a∈J},(aO (j.s D)) u=(aO (j.s D)) v ->(qe k (D∪L)).Y (D∪L) u.1 v.1:=λu v h =>
    (qe k (D∪L)).J vN
     ((qL J hJ D C u v).mp (ZS.eq.mp h))
   have bj:∀c1 c2:VQ,(c.s L).Reachable c1 c2 ->
    ∀u v:{a:Fin k // a∈J},(aO (j.s D)) u=c1 ->(aO (j.s D)) v=c2 ->(qe k (D∪L)).Y (D∪L) u.1 v.1:=by
    intro c1 c2 hr;obtain⟨p⟩:=hr;induction p with
    | nil=>intro u v hu hv;exact i u v (hu.trans hv.symm)
    | @cons c1 c2 _ aX _ ih =>
     intro u v hu hv;rcases aX with⟨_,e,a7,m⟩;have P:e.1∈J/\e.2∈J:=vA.mp (bb a7);have bB:(qe k (D∪L)).Y (D∪L) e.1 e.2 :=(qe k (D∪L)).U (vP D a7)
     have bx:∃w:{a:Fin k // a∈J},(aO (j.s D)) w=c2 /\(qe k (D∪L)).Y (D∪L) u.1 w.1:=by
      dsimp only[c,mk] at m;simp only[P.1,P.2,JQ] at m;rcases m with⟨hs,ht⟩ | ⟨hs,ht⟩
      ·refine⟨⟨e.2,P.2⟩,ht,?_⟩
       exact(i u ⟨e.1,P.1⟩ (hu.trans hs.symm)).trans bB
      ·refine⟨⟨e.1,P.1⟩,hs,?_⟩
       exact(i u ⟨e.2,P.2⟩ (hu.trans ht.symm)).trans bB.symm
     rcases bx with⟨w,hw,bE⟩;exact bE.trans (ih w v hw hv)
   exact bj _ _ (hC.preconnected _ _) ⟨x,hx⟩ ⟨y,hy⟩ rfl rfl
 let:ZY VQ:=wM VQ
 let:ZV VQ:=Classical.decEq VQ
 have bl:∑ L∈(aP EH).filter (λL=>zl J (D∪L)),(-1:ℝ) ^ L.card =(qK c:ℝ):=by
  unfold qK;push_cast;refine vy ?_ (λ_ _=>rfl);ext L;simp only[vw,vx];exact⟨λ⟨hL,hc⟩=>⟨hL,(n L hL).mp hc⟩,λ⟨hL,hc⟩=>⟨hL,(n L hL).mpr hc⟩⟩
 rw[bT,bl];set b:=j.vn D;have bn:=jg u bG bF (wl {x:Fin k // x∈J})
  {x:Fin k // x∈J} j (λe=>1+d e) rfl
  (λe _=>by linarith [hv s(τ e.1,τ e.2)])
 have a8:0<(-1:ℝ) ^ b*qF j (-u) (λe=>1+d e):=by
  simpa only [b,o] using bn
 have aV:Nonempty VQ:=⟨(aO (j.s D)) N⟩;have bo:=jY EH.card VQ c rfl aV;have aW:wl VQ=b:=by
  dsimp only[VQ,b,vn];exact(wu).symm
 have hb_pos:1<=b:=by
  rw[<- aW];exact wN.mpr aV
 have bp:0<=(-1:ℝ) ^ (b-1)*(qK c:ℝ):=by
  have:(0:ℝ)<=((-1:ℤ) ^ (wl VQ-1)*qK c:ℤ):=by
   exact_mod_cast bo
  simpa[aW] using this
 have z:((-1:ℝ) ^ b*qF j (-u) (λe=>1+d e)) *((-1:ℝ) ^ (b-1)*(qK c:ℝ)) =-(qF j (-u) (λe=>1+d e)*(qK c:ℝ)):=by
  have bw:(-1:ℝ) ^ b*(-1:ℝ) ^ (b-1)=-1:=by
   rw[<- Jy]
   have:b+(b-1)=2*(b-1)+1:=by omega
   rw[this,JP,pow_mul];norm_num
  calc ((-1:ℝ) ^ b*qF j (-u) (λe=>1+d e)) *((-1:ℝ) ^ (b-1)*(qK c:ℝ))
   =((-1:ℝ) ^ b*(-1:ℝ) ^ (b-1)) *(qF j (-u) (λe=>1+d e)*(qK c:ℝ)):=by ring
   _=-(qF j (-u) (λe=>1+d e)*(qK c:ℝ)):=by rw[bw];ring
 have W:qF j (-u) (λe=>1+d e)*(qK c:ℝ)<=0:=by
  have bL:=Z2 a8.le bp;linarith only [bL,z]
 have a4:0<=∏ e∈D,d e:=v8 (λe _=>hv s(τ e.1,τ e.2))
 calc (∏ e∈D,d e)*qF j (-u) (λe=>1+d e)*(qK c:ℝ)
  =(∏ e∈D,d e)*(qF j (-u) (λe=>1+d e)*(qK c:ℝ)):=by ring
  _<=0:=JL a4 W
end Labeled
section ExpFormula
lemma jc {k:ℕ} {z v:ZW (Fin k)} (n:Disjoint z v)
 {i g:ZW (Fin k×Fin k)} (aU:i⊆z ×ˢ z) (W:g⊆v ×ˢ v) :
 qN (z∪v) (i∪g)=qN z i+qN v g:=by
 classical
 have r:∀x y:Fin k,(qe k (i∪g)).Y (i∪g) x y ->(x∈z->y∈z)/\(x∈v->y∈v):=by
  intro x y R;obtain⟨p⟩:=R;induction p with
  | nil=>exact⟨id,id⟩
  | @cons a b _ l _ ih =>
   rcases l with⟨_,e,he,d⟩;rcases vG.mp he with C | B
   ·have m:=vA.mp (aU C)
    have a7:b∈z:=d.elim (λ⟨_,E⟩=>E ▸ m.2) (λ⟨G,_⟩=>G ▸ m.1);have N:a∈z:=d.elim (λ⟨G,_⟩=>G ▸ m.1) (λ⟨_,E⟩=>E ▸ m.2);exact⟨λ_=>ih.1 a7,λM=>(vM.mp n N M).elim⟩
   ·have m:=vA.mp (W B)
    have a6:b∈v:=d.elim (λ⟨_,E⟩=>E ▸ m.2) (λ⟨G,_⟩=>G ▸ m.1);have M:a∈v:=d.elim (λ⟨G,_⟩=>G ▸ m.1) (λ⟨_,E⟩=>E ▸ m.2);exact⟨λN=>(vM.mp n N M).elim,λ_=>ih.2 a6⟩
 have a5:∀x y:Fin k,x∈z ->((qe k (i∪g)).Y (i∪g) x y ↔ (qe k i).Y i x y):=by
  intro x y u;constructor
  ·intro R;obtain⟨p⟩:=R
   have P:∀a b:Fin k,((qe k (i∪g)).s (i∪g)).Walk a b ->a∈z->(qe k i).Y i a b:=by
    intro a b p;induction p with
    | nil=>intro _;exact ZU.refl _
    | @cons a b _ l _ ih =>
     intro N;rcases l with⟨q,e,he,d⟩;rcases vG.mp he with C | B
     ·have m:=vA.mp (aU C)
      have a7:b∈z:=d.elim (λ⟨_,E⟩=>E ▸ m.2) (λ⟨G,_⟩=>G ▸ m.1);have j:((qe k i).s i).Adj a b:=⟨q,e,C,d⟩;exact(aR j).trans (ih a7)
     ·have m:=vA.mp (W B)
      have M:a∈v:=d.elim (λ⟨G,_⟩=>G ▸ m.1) (λ⟨_,E⟩=>E ▸ m.2);exact(vM.mp n N M).elim
   exact P x y p u
  ·intro R;obtain⟨p⟩:=R
   revert u;induction p with
   | nil=>intro _;exact ZU.refl _
   | @cons a b _ l _ ih =>
    intro N;rcases l with⟨q,e,C,d⟩;have m:=vA.mp (aU C);have a7:b∈z:=d.elim (λ⟨_,E⟩=>E ▸ m.2) (λ⟨G,_⟩=>G ▸ m.1);have j:((qe k (i∪g)).s (i∪g)).Adj a b :=⟨q,e,vD _ C,d⟩
    exact Qg (aR j) (ih a7)
 have a4:∀x y:Fin k,x∈v ->((qe k (i∪g)).Y (i∪g) x y ↔ (qe k g).Y g x y):=by
  intro x y t;constructor
  ·intro R;obtain⟨p⟩:=R
   have P:∀a b:Fin k,((qe k (i∪g)).s (i∪g)).Walk a b ->a∈v->(qe k g).Y g a b:=by
    intro a b p;induction p with
    | nil=>intro _;exact ZU.refl _
    | @cons a b _ l _ ih =>
     intro M;rcases l with⟨q,e,he,d⟩;rcases vG.mp he with C | B
     ·have m:=vA.mp (aU C)
      have N:a∈z:=d.elim (λ⟨G,_⟩=>G ▸ m.1) (λ⟨_,E⟩=>E ▸ m.2);exact(vM.mp n N M).elim
     ·have m:=vA.mp (W B)
      have a6:b∈v:=d.elim (λ⟨_,E⟩=>E ▸ m.2) (λ⟨G,_⟩=>G ▸ m.1);have j:((qe k g).s g).Adj a b:=⟨q,e,B,d⟩;exact(aR j).trans (ih a6)
   exact P x y p t
  ·intro R;obtain⟨p⟩:=R
   revert t;induction p with
   | nil=>intro _;exact ZU.refl _
   | @cons a b _ l _ ih =>
    intro M;rcases l with⟨q,e,B,d⟩;have m:=vA.mp (W B);have a6:b∈v:=d.elim (λ⟨_,E⟩=>E ▸ m.2) (λ⟨G,_⟩=>G ▸ m.1);have j:((qe k (i∪g)).s (i∪g)).Adj a b :=⟨q,e,vP _ B,d⟩
    exact Qg (aR j) (ih a6)
 have o:∀(J:ZW (Fin k)) (A:ZW (Fin k×Fin k)),A⊆J ×ˢ J ->qN J A=(Finset.univ.image (λx:J=>(aO ((qe k A).s A)) x.1)).card:=by
  intro J A hA;by_cases hJ:(aQ J)
  ·rw[q6 J hJ A hA]
   unfold vn
   let:ZY (aN ((qr J hJ A).s A)):=wM _
   rw[wu];let S:=Finset.univ.image (λx:J=>(aO ((qe k A).s A)) x.1)
   let f:(aN ((qr J hJ A).s A))->{c // c∈S} :=
    xn (λx=>⟨(aO ((qe k A).s A)) x.1,vH.mpr ⟨x,vF _,rfl⟩⟩)
     (λx y aY=>wo (ZS.eq.mpr
      ((qL J hJ A hA x y).mp aY)))
   have L:wH f:=by
    constructor
    ·intro c1 c2 ba
     induction c1 using ZS.ind with | _ x =>
     induction c2 using ZS.ind with | _ y =>
     have h:=Z6 wp ba;exact ZS.eq.mpr
      ((qL J hJ A hA x y).mpr (ZS.eq.mp h))
    ·rintro⟨c,hc⟩
     obtain⟨⟨x,bk⟩,_,rfl⟩:=vH.mp hc;exact⟨(aO ((qr J hJ A).s A)) ⟨x,bk⟩,rfl⟩
   rw[xR (wD f L),wV]
  ·rw[xi.mp hJ] at hA ⊢
   have bl:A=∅:=QN.mp (by simpa using hA);subst bl;unfold qN vn;have hc:w3 (aN ((qe k ∅).s ∅))=k:=by
    let e:Fin k->(aN ((qe k ∅).s ∅)) :=(aO ((qe k ∅).s ∅))
    have L:wH e:=by
     constructor
     ·intro x y ba
      exact qO ∅ ∅ (by simp) (by simp) (ZS.eq.mp ba)
     ·intro c;induction c using ZS.ind with | _ x=>exact⟨x,rfl⟩
    rw[<- wP (wD e L),wu,xw]
   rw[hc];simp
 have a8:i∪g⊆(z∪v) ×ˢ (z∪v) :=
  v3 (aU.trans (xp vN vN))
   (W.trans (xp vR vR))
 rw[o (z∪v) (i∪g) a8,o z i aU,o v g W];let S1:=Finset.univ.image (λx:z=>(aO ((qe k i).s i)) x.1)
 let S2:=Finset.univ.image (λx:v=>(aO ((qe k g).s g)) x.1)
 let SU:=Finset.univ.image (λx:↥(z∪v)=>(aO ((qe k (i∪g)).s (i∪g))) x.1)
 let φ:{c // c∈S1} ⊕ {c // c∈S2}->{c // c∈SU} :=
  Sum.elim
   (λ⟨c,hc⟩=>⟨xn (λx=>(aO ((qe k (i∪g)).s (i∪g))) x)
    (λx y aY=>ZS.eq.mpr
     ((qe k (i∪g)).J vN aY)) c,
    by obtain⟨⟨x,u⟩,_,rfl⟩:=vH.mp hc;exact vH.mpr ⟨⟨x,vD _ u⟩,vF _,rfl⟩⟩)
   (λ⟨c,hc⟩=>⟨xn (λx=>(aO ((qe k (i∪g)).s (i∪g))) x)
    (λx y aY=>ZS.eq.mpr
     ((qe k (i∪g)).J vR aY)) c,
    by obtain⟨⟨x,t⟩,_,rfl⟩:=vH.mp hc;exact vH.mpr ⟨⟨x,vP _ t⟩,vF _,rfl⟩⟩)
 have L:wH φ:=by
  constructor
  ·intro a b q;cases a with
   | inl c1=>cases b with
    | inl c2 =>
     congr 1;apply wo;obtain⟨⟨x,u⟩,_,a3⟩:=vH.mp c1.2;obtain⟨⟨y,_⟩,_,aX⟩:=vH.mp c2.2;have h:=Z6 wp q;dsimp only[φ,Sum.elim_inl] at h;rw[<- a3,<-aX] at h ⊢;exact ZS.eq.mpr
      ((a5 x y u).mp (ZS.eq.mp h))
    | inr c2 =>
     obtain⟨⟨x,u⟩,_,a3⟩:=vH.mp c1.2;obtain⟨⟨y,bg⟩,_,aW⟩:=vH.mp c2.2;have h:=Z6 wp q;dsimp only[φ,Sum.elim_inl,Sum.elim_inr] at h;rw[<- a3,<-aW] at h;have R:=ZS.eq.mp h;exact(vM.mp n ((r x y R).1 u) bg).elim
   | inr c1=>cases b with
    | inl c2 =>
     obtain⟨⟨x,t⟩,_,aZ⟩:=vH.mp c1.2;obtain⟨⟨y,bh⟩,_,aX⟩:=vH.mp c2.2;have h:=Z6 wp q;dsimp only[φ,Sum.elim_inl,Sum.elim_inr] at h;rw[<- aZ,<-aX] at h;have R:=ZS.eq.mp h;exact(vM.mp n bh ((r x y R).2 t)).elim
    | inr c2 =>
     congr 1;apply wo;obtain⟨⟨x,t⟩,_,aZ⟩:=vH.mp c1.2;obtain⟨⟨y,_⟩,_,aW⟩:=vH.mp c2.2;have h:=Z6 wp q;dsimp only[φ,Sum.elim_inr] at h;rw[<- aZ,<-aW] at h ⊢;exact ZS.eq.mpr
      ((a4 x y t).mp (ZS.eq.mp h))
  ·rintro⟨c,hc⟩
   obtain⟨⟨x,bj⟩,_,rfl⟩:=vH.mp hc;rcases vG.mp bj with u | t
   ·exact⟨Sum.inl ⟨(aO ((qe k i).s i)) x,vH.mpr ⟨⟨x,u⟩,vF _,rfl⟩⟩,rfl⟩
   ·exact⟨Sum.inr ⟨(aO ((qe k g).s g)) x,vH.mpr ⟨⟨x,t⟩,vF _,rfl⟩⟩,rfl⟩
 have hc:=xR (wD φ L);rw[xh,wV,wV,wV] at hc;exact hc.symm
variable {V:Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] in
lemma vj (H:ZX V) [DecidableRel H.Adj] (u:ℝ) (v:Sym2 V->ℝ)
 {k:ℕ} (τ:Fin (k+1)->V) (J:ZW (Fin (k+1))) (h0:(0:Fin (k+1))∈J) :
 FL H u v τ J =
  ∑ P∈(aP J).filter (λP=>(0:Fin (k+1))∈P),cL H u v τ P*FL H u v τ (J \ P):=by
 classical
 let EO:=qx H τ J
 let EH:=qD τ J
 let bV:=(aP EO) ×ˢ (aP EO) ×ˢ (aP EH)
 let bf:ZW (Fin (k+1)×Fin (k+1))×ZW (Fin (k+1)×Fin (k+1)) ×
  ZW (Fin (k+1)×Fin (k+1))->ZW (Fin (k+1)) :=λt=>J.filter (λx=>(qe (k+1) (t.1∪t.2.1∪t.2.2)).Y (t.1∪t.2.1∪t.2.2) 0 x)
 have bG:∀t∈bV,bf t∈(aP J).filter (λP=>(0:Fin (k+1))∈P):=by
  intro t _;exact vw.mpr ⟨vx.mpr (vI _ _),vw.mpr ⟨h0,ZU.refl _⟩⟩
 have br:FL H u v τ J =∑ t∈bV,qw u v τ J t.1 t.2.1 t.2.2:=by unfold FL;dsimp only[bV,EO,EH];simp_rw[kK]
 rw[br,<-w4 bG];refine vy rfl λP hP=>?_;rcases vw.mp hP with⟨b8,bT⟩;have bb:P⊆J:=vx.mp b8;let Q:=J \ P
 have bo:Disjoint P Q:=Jh;have bl:P∪Q=J:=ka bb;let o:=qx H τ P;let aX:=qx H τ Q
 let a3:=qD τ P;let bg:=qD τ Q
 let cd:=((aP o) ×ˢ (aP o) ×ˢ (aP a3)).filter
  (λt=>zl P (t.1∪t.2.1∪t.2.2))
 let bz:=(aP aX) ×ˢ (aP aX) ×ˢ (aP bg)
 have bm:cL H u v τ P=∑ t∈cd,qw u v τ P t.1 t.2.1 t.2.2:=by
  unfold cL;rw[vE]
  have:∑ t∈(aP o) ×ˢ (aP o) ×ˢ (aP a3),(if zl P (t.1∪t.2.1∪t.2.2) then qw u v τ P t.1 t.2.1 t.2.2 else 0) =
   ∑ A∈(aP o),∑ B∈(aP o),
    ∑ L∈(aP a3).filter (λL=>zl P (A∪B∪L)),qw u v τ P A B L:=by
   simp_rw[kK,vE]
  exact this.symm
 have bc:FL H u v τ Q=∑ t∈bz,qw u v τ Q t.1 t.2.1 t.2.2:=by
  unfold FL;dsimp only[bz,aX,bg];simp_rw[kK]
 rw[bm,bc,ki,<-sum_product'];symm;refine kg (λpq _=>(pq.1.1∪pq.2.1,pq.1.2.1∪pq.2.2.1,pq.1.2.2∪pq.2.2.2))
  ?_ ?_ ?_ ?_
 ·intro⟨⟨N,M,G⟩,⟨A2,B2,L2⟩⟩ bE
  rcases vA.mp bE with⟨C,z⟩;rcases vw.mp C with⟨aW,r⟩;have be:N⊆o:=vx.mp (vA.mp aW).1;have bt:M⊆o:=vx.mp (vA.mp (vA.mp aW).2).1;have bq:G⊆a3:=vx.mp (vA.mp (vA.mp aW).2).2;have bd:A2⊆aX:=vx.mp (vA.mp z).1;have bs:B2⊆aX:=vx.mp (vA.mp (vA.mp z).2).1;have bp:L2⊆bg:=vx.mp (vA.mp (vA.mp z).2).2;have m:∀R⊆J,qx H τ R⊆EO:=λR hR =>
   xa _ (xp hR hR)
  have aY:∀R⊆J,qD τ R⊆EH:=λR hR =>
   xa _ (xp hR hR)
  refine vw.mpr ⟨vA.mpr ⟨vx.mpr (v3 (be.trans (m P bb)) (bd.trans (m Q v5))),
   vA.mpr ⟨vx.mpr (v3 (bt.trans (m P bb)) (bs.trans (m Q v5))),vx.mpr (v3 (bq.trans (aY P bb)) (bp.trans (aY Q v5)))⟩⟩,?_⟩
  dsimp only[bf];ext x;simp only[vw];have ba:N∪M∪G⊆P ×ˢ P :=
   v3 (v3 (be.trans (vI _ _))
    (bt.trans (vI _ _))) (bq.trans (vI _ _))
  have a9:A2∪B2∪L2⊆Q ×ˢ Q :=
   v3 (v3 (bd.trans (vI _ _))
    (bs.trans (vI _ _))) (bp.trans (vI _ _))
  have b5:(N∪A2)∪(M∪B2)∪(G∪L2)=(N∪M∪G)∪(A2∪B2∪L2):=by
   ext e;simp only[vG];tauto
  rw[b5];constructor
  ·rintro⟨_,hr⟩
   obtain⟨p⟩:=hr;have bB:∀a b,((qe (k+1) ((N∪M∪G)∪(A2∪B2∪L2))).s
    ((N∪M∪G)∪(A2∪B2∪L2))).Walk a b->a∈P->b∈P:=by
    intro a b p;induction p with
    | nil=>exact id
    | @cons a b _ a8 _ ih =>
     intro bn;rcases a8 with⟨_,e,E,q⟩;rcases vG.mp E with aV | a6
     ·have hm:=vA.mp (ba aV)
      exact ih (q.elim (λ⟨_,bR⟩=>bR ▸ hm.2) (λ⟨bS,_⟩=>bS ▸ hm.1))
     ·have hm:=vA.mp (a9 a6)
      have cn:a∈Q:=q.elim (λ⟨bS,_⟩=>bS ▸ hm.1) (λ⟨_,bR⟩=>bR ▸ hm.2);exact(vM.mp bo bn cn).elim
   exact bB 0 x p bT
  ·intro bX
   refine⟨bb bX,?_⟩;exact(qe (k+1) _).J vN (r.2 0 bT x bX)
 ·intro⟨⟨N,M,G⟩,⟨A2,B2,L2⟩⟩ C ⟨⟨A1',B1',L1'⟩,⟨A2',B2',L2'⟩⟩ z bJ
  have g:∀{X1 X2 X1' X2':ZW (Fin (k+1)×Fin (k+1))},X1⊆P ×ˢ P->X2⊆Q ×ˢ Q->X1'⊆P ×ˢ P->X2'⊆Q ×ˢ Q ->X1∪X2=X1'∪X2'->X1=X1'/\X2=X2':=by
   intro X1 X2 X1' X2' b4 bZ bx bw hU;have hd:Disjoint (P ×ˢ P) (Q ×ˢ Q):=vM.mpr λe aV a6 =>
    vM.mp bo (vA.mp aV).1 (vA.mp a6).1
   constructor
   ·ext e;have:=wW.mp hU e;simp only[vG] at this
    exact⟨λh=>(this.mp (wn h)).elim id (λh'=>(vM.mp hd (b4 h) (bw h')).elim),λh=>(this.mpr (wn h)).elim id (λh'=>(vM.mp hd (bx h) (bZ h')).elim)⟩
   ·ext e;have:=wW.mp hU e;simp only[vG] at this
    exact⟨λh=>(this.mp (wm h)).elim (λh'=>(vM.mp hd (bx h') (bZ h)).elim) id,λh=>(this.mpr (wm h)).elim (λh'=>(vM.mp hd (b4 h') (bw h)).elim) id⟩
  have f:∀{X},X∈(aP o)->X⊆P ×ˢ P:=λh =>
   (vx.mp h).trans (vI _ _)
  have l:∀{X},X∈(aP a3)->X⊆P ×ˢ P:=λh =>
   (vx.mp h).trans (vI _ _)
  have d:∀{X},X∈(aP aX)->X⊆Q ×ˢ Q:=λh =>
   (vx.mp h).trans (vI _ _)
  have j:∀{X},X∈(aP bg)->X⊆Q ×ˢ Q:=λh =>
   (vx.mp h).trans (vI _ _)
  have aU:=(vw.mp (vA.mp C).1).1;have bD:=(vA.mp C).2;have bF:=(vw.mp (vA.mp z).1).1;have bC:=(vA.mp z).2;have hA:=g (f (vA.mp aU).1) (d (vA.mp bD).1)
   (f (vA.mp bF).1) (d (vA.mp bC).1) (Z6 ZA bJ)
  have hB:=g (f (vA.mp (vA.mp aU).2).1)
   (d (vA.mp (vA.mp bD).2).1)
   (f (vA.mp (vA.mp bF).2).1)
   (d (vA.mp (vA.mp bC).2).1) (Z6 (λt=>t.2.1) bJ)
  have hL:=g (l (vA.mp (vA.mp aU).2).2)
   (j (vA.mp (vA.mp bD).2).2)
   (l (vA.mp (vA.mp bF).2).2)
   (j (vA.mp (vA.mp bC).2).2) (Z6 (λt=>t.2.2) bJ)
  exact xx (xx hA.1 (xx hB.1 hL.1)) (xx hA.2 (xx hB.2 hL.2))
 ·intro⟨A,B,L⟩ cc
  rcases vw.mp cc with⟨a4,i⟩;have hA:A⊆EO:=vx.mp (vA.mp a4).1;have hB:B⊆EO:=vx.mp (vA.mp (vA.mp a4).2).1;have hL:L⊆EH:=vx.mp (vA.mp (vA.mp a4).2).2;let S:=A∪B∪L
  have c:∀e∈S,e.1∈P ↔ e.2∈P:=by
   intro e E;have hr:(qe (k+1) S).Y S e.1 e.2:=(qe (k+1) S).U E;have b6:S⊆J ×ˢ J :=
    v3 (v3 (hA.trans (vI _ _))
     (hB.trans (vI _ _))) (hL.trans (vI _ _))
   have hm:=vA.mp (b6 E);constructor
   ·intro C
    have cE:(qe (k+1) S).Y S 0 e.1:=(vw.mp (i ▸ C)).2;exact i ▸ vw.mpr ⟨hm.2,cE.trans hr⟩
   ·intro z
    have cD:(qe (k+1) S).Y S 0 e.2:=(vw.mp (i ▸ z)).2;exact i ▸ vw.mpr ⟨hm.1,cD.trans hr.symm⟩
  have W:∀X⊆J ×ˢ J,X⊆S ->X=X.filter (λe=>e∈P ×ˢ P)∪X.filter (λe=>e∈Q ×ˢ Q):=by
   intro X cp bY;ext e;simp only[vG,vw,vA];constructor
   ·intro E
    have hm:=vA.mp (cp E);by_cases C:e.1∈P
    ·exact wn ⟨E,C,(c e (bY E)).mp C⟩
    ·exact wm ⟨E,vz.mpr ⟨hm.1,C⟩,vz.mpr ⟨hm.2,λz=>C ((c e (bY E)).mpr z)⟩⟩
   ·rintro(⟨E,_⟩ | ⟨E,_⟩)<;>exact E
  have cw:A⊆S:=vN.trans vN;have cu:B⊆S:=vR.trans vN;have cs:L⊆S:=vR
  let N:=A.filter (·∈P ×ˢ P);let A2:=A.filter (·∈Q ×ˢ Q)
  let M:=B.filter (·∈P ×ˢ P);let B2:=B.filter (·∈Q ×ˢ Q)
  let G:=L.filter (·∈P ×ˢ P);let L2:=L.filter (·∈Q ×ˢ Q)
  have cb:=W A (hA.trans (vI _ _)) cw;have ca:=W B (hB.trans (vI _ _)) cu;have b9:=W L (hL.trans (vI _ _)) cs
  have n:∀X⊆EO,∀R,X.filter (·∈R ×ˢ R)⊆qx H τ R:=by
   intro X hX R e E;rcases vw.mp E with⟨bK,bM⟩;exact vw.mpr ⟨bM,(vw.mp (hX bK)).2⟩
  have aZ:∀X⊆EH,∀R,X.filter (·∈R ×ˢ R)⊆qD τ R:=by
   intro X hX R e E;rcases vw.mp E with⟨bK,bM⟩;exact vw.mpr ⟨bM,(vw.mp (hX bK)).2⟩
  have r:zl P (N∪M∪G):=by
   refine⟨⟨0,bT⟩,λx hx y hy=>?_⟩;have cC:(qe (k+1) S).Y S 0 x:=(vw.mp (i ▸ hx)).2;have cB:(qe (k+1) S).Y S 0 y:=(vw.mp (i ▸ hy)).2;have ck:=cC.symm.trans cB;obtain⟨p⟩:=ck;have bI:∀a b,((qe (k+1) S).s S).Walk a b->a∈P ->(qe (k+1) (N∪M∪G)).Y (N∪M∪G) a b:=by
    intro a b p;induction p with
    | nil=>intro _;exact ZU.refl _
    | @cons a b _ a8 _ ih =>
     intro bn;rcases a8 with⟨cm,e,bL,q⟩;have a7:e.1∈P:=q.elim (λ⟨C,_⟩=>by dsimp[qe] at C;rw[C];exact bn)
      (λ⟨_,z⟩=>(c e bL).mpr (by dsimp[qe] at z;rw[z];exact bn))
     have bu:e.2∈P:=(c e bL).mp a7;have cl:b∈P:=q.elim (λ⟨_,z⟩=>z ▸ bu) (λ⟨C,_⟩=>C ▸ a7);have bN:e∈P ×ˢ P:=vA.mpr ⟨a7,bu⟩;have aV:e∈N∪M∪G:=by
      rcases vG.mp bL with cz | ct
      ·rcases vG.mp cz with cA | cv
       ·exact vD _ (vD _ (vw.mpr ⟨cA,bN⟩))
       ·exact vD _ (vP _ (vw.mpr ⟨cv,bN⟩))
      ·exact vP _ (vw.mpr ⟨ct,bN⟩)
     have bA:((qe (k+1) (N∪M∪G)).s (N∪M∪G)).Adj a b :=⟨cm,e,aV,q⟩
     exact(aR bA).trans (ih cl)
   exact bI x y p hx
  refine⟨((N,M,G),(A2,B2,L2)),
   vA.mpr ⟨
    vw.mpr ⟨vA.mpr ⟨vx.mpr (n A hA P),
     vA.mpr ⟨vx.mpr (n B hB P),vx.mpr (aZ L hL P)⟩⟩,r⟩,
    vA.mpr ⟨vx.mpr (n A hA Q),
     vA.mpr ⟨vx.mpr (n B hB Q),vx.mpr (aZ L hL Q)⟩⟩⟩,?_⟩
  exact xx cb.symm (xx ca.symm b9.symm)
 ·intro⟨⟨N,M,G⟩,⟨A2,B2,L2⟩⟩ bE
  rcases vA.mp bE with⟨C,z⟩;have aU:=(vw.mp C).1;have f:∀{X},X∈(aP o)->X⊆P ×ˢ P:=λh =>
   (vx.mp h).trans (vI _ _)
  have l:∀{X},X∈(aP a3)->X⊆P ×ˢ P:=λh =>
   (vx.mp h).trans (vI _ _)
  have d:∀{X},X∈(aP aX)->X⊆Q ×ˢ Q:=λh =>
   (vx.mp h).trans (vI _ _)
  have j:∀{X},X∈(aP bg)->X⊆Q ×ˢ Q:=λh =>
   (vx.mp h).trans (vI _ _)
  have hd:Disjoint (P ×ˢ P) (Q ×ˢ Q):=vM.mpr λe aV a6 =>
   vM.mp bo (vA.mp aV).1 (vA.mp a6).1
  have be:=f (vA.mp aU).1;have bd:=d (vA.mp z).1;have bt:=f (vA.mp (vA.mp aU).2).1;have bs:=d (vA.mp (vA.mp z).2).1;have bq:=l (vA.mp (vA.mp aU).2).2;have bp:=j (vA.mp (vA.mp z).2).2;unfold qw;have hc:=jc bo be bd;rw[bl] at hc;rw[hc,Jy,v4 (hd.mono be bd),v4 (hd.mono bt bs),k5 (hd.mono bq bp),Jy]
  ring
lemma jq {r k:ℕ} (d:Fin r ↪o Fin k)
 (A:ZW (Fin r×Fin r)) :
 qN (Finset.univ.map d.toEmbedding) (A.map (xP d.toEmbedding d.toEmbedding)) =qN wq A:=by
 let S:=Finset.univ.map d.toEmbedding
 let M:Fin r×Fin r ↪ Fin k×Fin k:=xP d.toEmbedding d.toEmbedding
 let G:=A.map M
 have j:∀(E:0<r),S.Nonempty:=λE=>⟨d ⟨0,E⟩,vS.mpr ⟨⟨0,E⟩,vF _,rfl⟩⟩;by_cases E:r=0
 ·subst E
  have aU:A=∅:=Subsingleton.elim _ _;subst aU;unfold qN vn;have hc:w3 (aN ((qe k ∅).s ∅))=k:=by
   let e:Fin k->(aN ((qe k ∅).s ∅)) :=(aO ((qe k ∅).s ∅))
   have L:wH e:=by
    constructor
    ·intro x y R
     exact qO ∅ ∅ (by simp) (by simp) (ZS.eq.mp R)
    ·intro c;induction c using ZS.ind with | _ x=>exact⟨x,rfl⟩
   rw[<- wP (wD e L),wu,xw]
  simp only[ZJ];rw[hc];simp
 ·have n:0<r:=xS E
  have m:G⊆S ×ˢ S:=by
   intro e he;rcases vS.mp he with⟨⟨a,b⟩,_,rfl⟩;exact vA.mpr ⟨vS.mpr ⟨a,vF _,rfl⟩,vS.mpr ⟨b,vF _,rfl⟩⟩
  rw[q6 S (j n) G m];unfold qN vn;simp only[xw,kH,QW,Zq];let f:Fin r ≃ {x:Fin k // x∈S} :=
   {toFun:=λa=>⟨d a,vS.mpr ⟨a,vF _,rfl⟩⟩
    invFun:=λ⟨x,P⟩=>(vS.mp P).choose
    left_inv:=λa=>d.injective (vS.mp (vS.mpr ⟨a,vF _,rfl⟩)).choose_spec.2
    right_inv:=λ⟨x,P⟩=>wo (vS.mp P).choose_spec.2 }
  have l:∀a b:Fin r,((qe r A).s A).Adj a b ↔
   ((qr S (j n) G).s G).Adj (f a) (f b):=by
   intro a b;constructor
   ·rintro⟨z,⟨p,q⟩,t,i⟩
    refine⟨λh=>z (f.injective h),M (p,q),vS.mpr ⟨(p,q),t,rfl⟩,?_⟩;dsimp[qr,qe,M,f] at i ⊢;have v:d p∈S:=vS.mpr ⟨p,vF _,rfl⟩;have u:d q∈S:=vS.mpr ⟨q,vF _,rfl⟩;simp only[v,u,JQ];exact i.imp (λ⟨C,B⟩=>⟨wo (Z6 d C),wo (Z6 d B)⟩)
     (λ⟨C,B⟩=>⟨wo (Z6 d C),wo (Z6 d B)⟩)
   ·rintro⟨z,e',W,i⟩
    rcases vS.mp W with⟨⟨p,q⟩,t,rfl⟩;refine⟨λh=>z (Z6 f h),(p,q),t,?_⟩;dsimp[qr,qe,M,f] at i ⊢;have v:d p∈S:=vS.mpr ⟨p,vF _,rfl⟩;have u:d q∈S:=vS.mpr ⟨q,vF _,rfl⟩;simp only[v,u,JQ] at i;exact i.imp (λ⟨C,B⟩=>⟨d.injective (Z6 wp C),d.injective (Z6 wp B)⟩)
     (λ⟨C,B⟩=>⟨d.injective (Z6 wp C),d.injective (Z6 wp B)⟩)
  let N:(qe r A).s A ≃g (qr S (j n) G).s G :={toEquiv:=f,map_rel_iff':=λ{a b}=>(l a b).symm }
  exact(wP N.connectedComponentEquiv).symm
omit [Fintype V] in
lemma zL (H:ZX V) [DecidableRel H.Adj] (u:ℝ) (v:Sym2 V->ℝ)
 {r k:ℕ} (c:Fin r ↪o Fin k) (τ:Fin k->V) :
 let P:=Finset.univ.map c.toEmbedding;FL H u v τ P=FL H u v (τ ∘ c) wq /\
 cL H u v τ P=cL H u v (τ ∘ c) wq:=by
 intro P;let d:Fin r×Fin r ↪ Fin k×Fin k:=xP c.toEmbedding c.toEmbedding
 have aZ:qx H τ P=(qx H (τ ∘ c) wq).map d:=by
  ext ⟨x,y⟩;simp only[qx,vw,vA,vS,vF,Jg,d,x5,P,QO]
  constructor
  ·rintro⟨⟨⟨a,rfl⟩,⟨b,rfl⟩⟩,l,i⟩
   exact⟨(a,b),⟨c.lt_iff_lt.mp l,i⟩,rfl⟩
  ·rintro⟨⟨a,b⟩,⟨l,i⟩,m⟩
   obtain⟨rfl,rfl⟩:=Prod.mk.inj m;exact⟨⟨⟨a,rfl⟩,⟨b,rfl⟩⟩,c.lt_iff_lt.mpr l,i⟩
 have a3:qD τ P=(qD (τ ∘ c) wq).map d:=by
  ext ⟨x,y⟩;simp only[qD,vw,vA,vS,vF,Jg,d,x5,P,QO]
  constructor
  ·rintro⟨⟨⟨a,rfl⟩,⟨b,rfl⟩⟩,l,m⟩
   exact⟨(a,b),⟨c.lt_iff_lt.mp l,m⟩,rfl⟩
  ·rintro⟨⟨a,b⟩,⟨l,m⟩,hp⟩
   obtain⟨rfl,rfl⟩:=Prod.mk.inj hp;exact⟨⟨⟨a,rfl⟩,⟨b,rfl⟩⟩,c.lt_iff_lt.mpr l,m⟩
 have aV:∀A B L:ZW (Fin r×Fin r),qw u v τ P (A.map d) (B.map d) (L.map d) =qw u v (τ ∘ c) wq A B L:=by intro A B L;unfold qw;rw[kC,kC,wj,jq c A];rfl
 have R:∀S:ZW (Fin r×Fin r),zl P (S.map d) ↔ zl wq S:=by
  intro S;unfold zl;constructor
  ·rintro⟨hP,hr⟩
   have ba:(aQ (wq:ZW (Fin r))):=by
    rcases hP with⟨x,hx⟩;rcases vS.mp hx with⟨a,_,_⟩;exact⟨a,vF _⟩
   refine⟨ba,λa _ b _=>?_⟩
   have:=hr (c a) (vS.mpr ⟨a,vF _,rfl⟩)
    (c b) (vS.mpr ⟨b,vF _,rfl⟩)
   obtain⟨p⟩:=this;have N:∀x y,((qe k (S.map d)).s (S.map d)).Walk x y ->∀a' b',c a'=x->c b'=y->(qe r S).Y S a' b':=by
    intro x y p;induction p with
    | nil=>intro a' b' W hb;rw[c.injective (W.trans hb.symm)];exact ZU.refl _
    | @cons x y _ i _ ih =>
     intro a' b' W hb;rcases i with⟨aU,e',t,n⟩;rcases vS.mp t with⟨⟨G,E⟩,hu,rfl⟩;dsimp[qe,d] at n;rcases n with⟨C,z⟩ | ⟨C,z⟩
     ·have aY:a'=G:=c.injective (W.trans C.symm)
      have f:((qe r S).s S).Adj a' E :=⟨λh=>aU (by rw[<- W,<-z,<-h,aY,C]),(G,E),hu,wn ⟨aY.symm,rfl⟩⟩
      exact(aR f).trans (ih E b' z hb)
     ·have aX:a'=E:=c.injective (W.trans z.symm)
      have f:((qe r S).s S).Adj a' G :=⟨λh=>aU (by rw[<- W,<-C,<-h,aX,z]),(G,E),hu,wm ⟨rfl,aX.symm⟩⟩
      exact(aR f).trans (ih G b' C hb)
   exact N _ _ p a b rfl rfl
  ·rintro⟨⟨a0,_⟩,hr⟩
   refine⟨⟨c a0,vS.mpr ⟨a0,vF _,rfl⟩⟩,λx hx y hy=>?_⟩;rcases vS.mp hx with⟨a,_,rfl⟩;rcases vS.mp hy with⟨b,_,rfl⟩;have M:∀a1 b1,((qe r S).s S).Walk a1 b1 ->(qe k (S.map d)).Y (S.map d) (c a1) (c b1):=by
    intro a1 b1 p;induction p with
    | nil=>exact ZU.refl _
    | @cons a1 b1 _ i _ ih =>
     rcases i with⟨bc,⟨G,E⟩,hu,n⟩;have f:((qe k (S.map d)).s (S.map d)).Adj (c a1) (c b1) :=
      ⟨λh=>bc (c.injective h),d (G,E),vS.mpr ⟨(G,E),hu,rfl⟩,
       n.imp (λ⟨C,z⟩=>⟨Z6 c C,Z6 c z⟩)
        (λ⟨C,z⟩=>⟨Z6 c C,Z6 c z⟩)⟩
     exact(aR f).trans ih
   obtain⟨p⟩:=hr a (vF _) b (vF _);exact M a b p
 have j:∀(s:ZW (Fin r×Fin r)) (g:ZW (Fin k×Fin k)->ℝ),∑ A∈(aP (s.map d)),g A=∑ A∈(aP s),g (A.map d):=by
  intro s g;symm;refine kg (λA _=>A.map d) ?_ ?_ ?_ (λ_ _=>rfl)
  ·intro A hA
   exact vx.mpr (xY.mpr (vx.mp hA))
  ·intro A1 _ A2 _ m
   ext e
   have:=wW.mp m (d e)
   simpa[vS,d.injective.eq_iff] using this
  ·intro B hB
   have bd:=vx.mp hB;let A:=s.filter (λe=>d e∈B);refine⟨A,vx.mpr (vI _ _),?_⟩;ext e';simp only[vS,A,vw];constructor
   ·rintro⟨e,⟨_,aW⟩,rfl⟩;exact aW
   ·intro t
    rcases vS.mp (bd t) with⟨e,bb,rfl⟩;exact⟨e,⟨bb,t⟩,rfl⟩
 constructor
 ·unfold FL;rw[aZ,a3]
  simp_rw[j,aV]
 ·unfold cL;rw[aZ,a3]
  simp_rw[vE,j];refine vy rfl λA _=>vy rfl λB _=>vy rfl λL _=>?_;have q:A.map d∪B.map d∪L.map d=(A∪B∪L).map d:=by
   simp[ZK]
  rw[q,R,aV]
private noncomputable def zN (H:ZX V) [DecidableRel H.Adj] (u:ℝ) (v:Sym2 V->ℝ)
 (y:V->ℝ) (k:ℕ):ℝ :=∑ τ:Fin k->V,FL H u v τ wq*∏ i:Fin k,y (τ i)
private noncomputable def zz (H:ZX V) [DecidableRel H.Adj] (u:ℝ) (v:Sym2 V->ℝ)
 (y:V->ℝ) (k:ℕ):ℝ :=∑ τ:Fin k->V,cL H u v τ wq*∏ i:Fin k,y (τ i)
lemma j4 (H:ZX V) [DecidableRel H.Adj]
 (u:ℝ) (b:0<u) (a:u<1) (v:Sym2 V->ℝ) (f:∀e,0<=v e)
 (y:V->ℝ) (d:∀i,0<=y i) (k:ℕ) (g:1<=k) :
 zz H u v y k<=0:=by
 unfold zz;refine Qn λ τ _=>?_;have c:(aQ (wq:ZW (Fin k))):=⟨⟨0,g⟩,vF _⟩;exact JK (jU H u b a v f τ wq c)
  (v8 λi _=>d (τ i))
lemma vd (H:ZX V) [DecidableRel H.Adj] (u:ℝ) (v:Sym2 V->ℝ) (y:V->ℝ) :
 zN H u v y 0=1:=by unfold zN;simp[FL,qx,qD,qw,qN,vn]
lemma vg (H:ZX V) [DecidableRel H.Adj] (u:ℝ) (v:Sym2 V->ℝ)
 (y:V->ℝ) (k:ℕ) :
 zN H u v y (k+1) =∑ r∈xb (k+1),(k.choose r:ℝ)*zz H u v y (r+1)*zN H u v y (k-r):=by
 classical
 unfold zN;have B:∑ τ:Fin (k+1)->V,FL H u v τ wq*∏ i:Fin (k+1),y (τ i) =
  ∑ P∈(aP (wq:ZW (Fin (k+1)))).filter (λP=>(0:Fin (k+1))∈P),
   ∑ τ:Fin (k+1)->V,(cL H u v τ P*∏ i∈P,y (τ i)) *(FL H u v τ (wq \ P)*∏ i∈wq \ P,y (τ i)):=by
  calc _=∑ τ:Fin (k+1)->V,
   ∑ P∈(aP (wq:ZW (Fin (k+1)))).filter (λP=>(0:Fin (k+1))∈P),cL H u v τ P*FL H u v τ (wq \ P)*∏ i:Fin (k+1),y (τ i):=by refine vy rfl λ τ _=>?_;rw[vj H u v τ wq (vF _),kb]
   _=_:=by
        rw[k6];refine vy rfl λP _=>vy rfl λ τ _=>?_;have hp:∏ i:Fin (k+1),y (τ i)=(∏ i∈P,y (τ i))*∏ i∈wq \ P,y (τ i):=by
         rw[<- v4 Jh,ka (xe P)]
        rw[hp];ring
 rw[B];have p:∀P∈(aP (wq:ZW (Fin (k+1)))).filter (λP=>(0:Fin (k+1))∈P),
  ∑ τ:Fin (k+1)->V,(cL H u v τ P*∏ i∈P,y (τ i)) *(FL H u v τ (wq \ P)*∏ i∈wq \ P,y (τ i)) =
  zz H u v y P.card*zN H u v y (k+1-P.card):=by
  intro P G;let Q:ZW (Fin (k+1)):=wq \ P
  have A:Q.card=k+1-P.card:=by
   dsimp only[Q];rw[Q9 (xe P),kH,xw]
  let l:Fin P.card ↪o Fin (k+1):=P.orderEmbOfFin rfl
  let j:Fin Q.card ↪o Fin (k+1):=Q.orderEmbOfFin rfl
  have f:Finset.univ.map l.toEmbedding=P:=by
   ext x;simp[l]
  have d:Finset.univ.map j.toEmbedding=Q:=by
   ext x;simp[j]
  let b:Equiv (Fin (k+1)->V) ((Fin P.card->V)×(Fin Q.card->V)) :=
   {toFun:=λ τ=>(τ ∘ l,τ ∘ j)
    invFun:=λ⟨τ1,τ2⟩ x =>
     if h:x∈P then τ1 ((P.orderIsoOfFin rfl).symm ⟨x,h⟩)
     else τ2 ((Q.orderIsoOfFin rfl).symm ⟨x,vz.mpr ⟨vF x,h⟩⟩)
    left_inv:=λ τ=>by
     funext x;dsimp only;by_cases h:x∈P
     ·rw[dif_pos h];change τ (l ((P.orderIsoOfFin rfl).symm ⟨x,h⟩))=τ x
      congr 1;exact Z6 wp ((P.orderIsoOfFin rfl).apply_symm_apply ⟨x,h⟩)
     ·rw[dif_neg h];change τ (j ((Q.orderIsoOfFin rfl).symm ⟨x,_⟩))=τ x
      congr 1;exact Z6 wp ((Q.orderIsoOfFin rfl).apply_symm_apply ⟨x,_⟩)
    right_inv:=λ⟨τ1,τ2⟩=>by
     ext i
     ·have hi:l i∈P:=Finset.orderEmbOfFin_mem P rfl i
      change(if h:l i∈P then τ1 ((P.orderIsoOfFin rfl).symm ⟨l i,h⟩) else _)=τ1 i;rw[dif_pos hi];congr 1;exact(P.orderIsoOfFin rfl).symm_apply_apply i
     ·have hi:j i∉P:=(vz.mp (Finset.orderEmbOfFin_mem Q rfl i)).2
      change(if h:j i∈P then _ else τ2 ((Q.orderIsoOfFin rfl).symm ⟨j i,_⟩))=τ2 i;rw[dif_neg hi];congr 1;exact(Q.orderIsoOfFin rfl).symm_apply_apply i }
  rw[<- A];unfold zz zN;rw[ki,<-sum_product'];refine ZF b _ _ λ τ=>?_;have e:=(zL H u v l τ).2;have c:=(zL H u v j τ).1;rw[f] at e;rw[d] at c;have n:∏ i∈P,y (τ i)=∏ i:Fin P.card,y ((τ ∘ l) i):=by
   have W:∏ i∈P,y (τ i)=∏ i∈Finset.univ.map l.toEmbedding,y (τ i):=by
    congr 1;exact f.symm
   rw[W,kC];rfl
  have m:∏ i∈Q,y (τ i)=∏ i:Fin Q.card,y ((τ ∘ j) i):=by
   have W:∏ i∈Q,y (τ i)=∏ i∈Finset.univ.map j.toEmbedding,y (τ i):=by
    congr 1;exact d.symm
   rw[W,kC];rfl
  dsimp only[b,Equiv.coe_fn_mk];rw[e,c,n,m]
 rw[vy rfl p];let S0:=(aP (wq:ZW (Fin (k+1)))).filter (λP=>(0:Fin (k+1))∈P);rw[<- w4 (s:=S0) (t:=xb (k+1))
  (g:=λP=>P.card-1)
  (λP G=>by
   have M:1<=P.card:=QT.mpr ⟨0,(vw.mp G).2⟩;have hle:P.card<=k+1:=by
    simpa using kt P
   exact ku.mpr (by omega))]
 refine vy rfl λr hr=>?_;have hr_le:r<=k:=Nat.lt_succ_iff.mp (ku.mp hr);have q:∑ P∈S0.filter (λP=>P.card-1=r),zz H u v y P.card*zN H u v y (k+1-P.card) =
  ((S0.filter (λP=>P.card-1=r)).card:ℝ) *(zz H u v y (r+1)*zN H u v y (k-r)):=by
  rw[<- nsmul_eq_mul,<-k3];refine vy rfl λP G=>?_;have L:(0:Fin (k+1))∈P:=(vw.mp (vw.mp G).1).2;have M:1<=P.card:=QT.mpr ⟨0,L⟩;have C:P.card=r+1:=by have:=(vw.mp G).2;omega
  rw[C,Nat.succ_sub_succ]
 rw[q];have a:(S0.filter (λP=>P.card-1=r)).card=k.choose r:=by
  let T:=(Finset.univ.erase (0:Fin (k+1))).powersetCard r
  have N:(S0.filter (λP=>P.card-1=r)).card=T.card:=by
   refine kQ (λP _=>P.erase 0) ?_ ?_ ?_
   ·intro P G
    rcases vw.mp G with⟨S,C⟩;have L:(0:Fin (k+1))∈P:=(vw.mp S).2;refine kr.mpr ⟨kJ 0 (xe P),?_⟩;rw[kB L];exact C
   ·intro P1 W P2 h2 aX
    have aZ:(0:Fin (k+1))∈P1:=(vw.mp (vw.mp W).1).2;have aY:(0:Fin (k+1))∈P2:=(vw.mp (vw.mp h2).1).2;rw[<- kj aZ,<-kj aY,aX]
   ·intro R hR
    rcases kr.mp hR with⟨E,z⟩;have aU:(0:Fin (k+1))∉R:=λh=>(vC.mp (E h)).1 rfl;refine⟨insert 0 R,vw.mpr ⟨vw.mpr
     ⟨vx.mpr (xe _),vZ 0 R⟩,?_⟩,
     kR aU⟩
    rw[kd aU,z];omega
  rw[N,wa,kB (vF _),k7];simp
 rw[a,JB];rfl
private noncomputable def qk (H:ZX V) [DecidableRel H.Adj]
 (u:ℝ) (v:Sym2 V->ℝ) (x:V->ℝ):ℝ:=by
 classical
 exact(∏ e∈H.edgeFinset,(1+v e))⁻¹ *
  ∑ A∈(aP H.edgeFinset),(∏ e∈A,v e) *
   ∏ c∈Finset.univ.image (aO (ZT (A:Set (Sym2 V)))),
    (1-u*∏ i∈Finset.univ.filter
     (λi=>(aO (ZT (A:Set (Sym2 V)))) i=c),x i)
private noncomputable def qm (H:ZX V) [DecidableRel H.Adj]
 (v:Sym2 V->ℝ) (i:V):ℝ :=∏ e∈H.edgeFinset.filter (λe=>i∈e),(1+v e)⁻¹
private noncomputable def jV (H:ZX V) [DecidableRel H.Adj]
 (u:ℝ) (v:Sym2 V->ℝ) (T:ZW V):ℝ:=by
 classical
 let a:=H.edgeFinset.filter (λe=>∀i∈e,i∈T);exact(∏ e∈a,(1+v e)) *
  ∑ A∈(aP a),
   (-u) ^ (w3 (aN (ZT (A:Set (Sym2 V)))) -
    (wl V-T.card))*∏ e∈A,v e
omit [DecidableEq V] in
lemma jB (H:ZX V) [DecidableRel H.Adj]
 (u:ℝ) (h:0<u) (hu1:u<1) (v:Sym2 V->ℝ) (k:∀e,0<=v e)
 (x:V->ℝ) (g:∀i,0<=x i) (f:∀i,x i<=1) :
 0<qk H u v x:=by
 classical
 unfold qk;have b:0<∏ e∈H.edgeFinset,(1+v e) :=kp λe _=>by linarith [k e]
 refine Jl (inv_pos.mpr b) ?_;have j:∀A∈(aP H.edgeFinset),0<=(∏ e∈A,v e) *
  ∏ c∈Finset.univ.image (aO (ZT (A:Set (Sym2 V)))),
   (1-u*∏ i∈Finset.univ.filter
    (λi=>(aO (ZT (A:Set (Sym2 V)))) i=c),x i):=by
  intro A _;refine Z2 (v8 λe _=>k e) (v8 λc _=>?_);have a:∏ i∈Finset.univ.filter
   (λi=>(aO (ZT (A:Set (Sym2 V)))) i=c),x i<=1 :=QU (λi _=>g i) (λi _=>f i)
  have:=Z4 a h.le
  linarith
 have d:0<(∏ e∈(∅:ZW (Sym2 V)),v e) *
  ∏ c∈Finset.univ.image (aO (ZT ((∅:ZW (Sym2 V)):Set (Sym2 V)))),
   (1-u*∏ i∈Finset.univ.filter
    (λi=>(aO (ZT ((∅:ZW (Sym2 V)):Set (Sym2 V)))) i=c),x i):=by
  simp only[kn,JA];refine kp λc _=>?_;have a:∏ i∈Finset.univ.filter
   (λi=>(aO (ZT ((∅:ZW (Sym2 V)):Set (Sym2 V)))) i=c),x i<=1 :=QU (λi _=>g i) (λi _=>f i)
  have:=Z4 a h.le
  linarith
 exact Jd d (kA j (vV _))
omit [DecidableEq V] in
lemma jS (H:ZX V) [DecidableRel H.Adj] (u:ℝ) (v:Sym2 V->ℝ)
 (h:∀e,0<=v e) :
 qk H u v (λ_=>0)=1:=by
 classical
 unfold qk;have b:∀A:ZW (Sym2 V),
  ∏ c∈Finset.univ.image (aO (ZT (A:Set (Sym2 V)))),
   (1-u*∏ i∈Finset.univ.filter
    (λi=>(aO (ZT (A:Set (Sym2 V)))) i=c),(0:ℝ))=1:=by
  intro A;refine wd λc j=>?_;obtain⟨g,_,rfl⟩:=vH.mp j;have a:(Finset.univ.filter (λi =>
   (aO (ZT (A:Set (Sym2 V)))) i =
   (aO (ZT (A:Set (Sym2 V)))) g)).card≠0:=by refine(wk.mpr ?_).ne';exact⟨g,vw.mpr ⟨vF _,rfl⟩⟩
  rw[kk,aJ a];ring
 simp_rw[b,Jz];have d:∑ A∈(aP H.edgeFinset),∏ e∈A,v e=∏ e∈H.edgeFinset,(1+v e):=by
  simpa[JW] using (km (s:=H.edgeFinset) (f:=v)).symm
 rw[d,inv_mul_cancel₀ (kp λe _=>by linarith [h e]).ne']
lemma jn (H:ZX V) [DecidableRel H.Adj]
 (u:ℝ) (v:Sym2 V->ℝ) (hv:∀e,0<=v e) (x:V->ℝ) :
 qk H u v x =
  ∑ T∈(aP (wq:ZW V)),jV H u v T*∏ i∈T,(qm H v i*x i):=by
 classical
 have hnorm_pos:0<∏ e∈H.edgeFinset,(1+v e) :=kp λe _=>by linarith [hv e]
 have ba:∀A∈(aP H.edgeFinset),
  ∏ c∈Finset.univ.image (aO (ZT (A:Set (Sym2 V)))),
   (1-u*∏ i∈Finset.univ.filter
    (λi=>(aO (ZT (A:Set (Sym2 V)))) i=c),x i) =
  ∑ T∈(aP (wq:ZW V)).filter
   (λT=>∀e∈A,(∀i∈e,i∈T)\/(∀i∈e,i∉T)),
   (-u) ^ (w3 (aN (ZT ((A.filter (λe=>∀i∈e,i∈T)):Set (Sym2 V)))) -
    (wl V-T.card))*∏ i∈T,x i:=by
  intro A _;let l:=ZT (A:Set (Sym2 V))
  let L:ZW (aN l):=Finset.univ.image (aO l)
  let fC:(aN l)->ℝ:=λc =>
   (-u)*∏ i∈Finset.univ.filter (λi=>(aO l) i=c),x i
  have G:∏ c∈L,(1+fC c) =∑ S∈(aP L),∏ c∈S,fC c :=km L
  have h1:∀c,1-u*∏ i∈Finset.univ.filter (λi=>(aO l) i=c),x i =1+fC c:=λc=>by dsimp only[fC];ring
  rw[vY rfl λc _=>h1 c,G];let k:ZW (aN l)->ZW V :=λS=>Finset.univ.filter (λi=>(aO l) i∈S)
  refine kg (λS _=>k S) ?_ ?_ ?_ ?_
  ·intro S _
   refine vw.mpr ⟨vx.mpr (xe _),λe R=>?_⟩;induction e using QX with | _ a b =>
   by_cases r:a=b
   ·subst r
    by_cases ha:(aO l) a∈S
    ·left;intro i M;simp[xA] at M;subst M
     exact vw.mpr ⟨vF _,ha⟩
    ·right;intro i M;simp[xA] at M;subst M
     simp[k,ha]
   ·have o:l.Adj a b:=⟨R,r⟩
    have a8:(aO l) a=(aO l) b :=ZS.eq.mpr (aR o)
    by_cases ha:(aO l) a∈S
    ·left;intro i M;rcases xA.mp M with rfl | rfl
     ·exact vw.mpr ⟨vF _,ha⟩
     ·exact vw.mpr ⟨vF _,a8 ▸ ha⟩
    ·right;intro i M;rcases xA.mp M with rfl | rfl
     ·simp[k,ha]
     ·simp[k,<-a8,ha]
  ·intro S1 _ S2 _ P
   ext c;induction c using ZS.ind with | _ i =>
   have:=wW.mp P i
   simpa[k] using this
  ·intro T hT
   have aY:=(vw.mp hT).2;let S:ZW (aN l):=T.image (aO l);refine⟨S,vx.mpr (kz (xe T)),?_⟩;ext i;simp only[k,S,vw,vH,vF,Jg];constructor
   ·rintro⟨j,bK,bJ⟩
    have hr:l.Reachable j i:=ZS.eq.mp bJ;obtain⟨p⟩:=hr;have bf:∀a b:V,l.Walk a b->a∈T->b∈T:=by
     intro a b p;induction p with
     | nil=>exact id
     | @cons a b _ o _ ih =>
      intro a4;have bk:s(a,b)∈A:=o.1;rcases aY s(a,b) bk with bL | bt
      ·exact ih (bL b (Qo a b))
      ·exact(bt a (xF a b) a4).elim
    exact bf j i p bK
   ·intro bM;exact⟨i,bM,rfl⟩
  ·intro S _
   set T:=k S;have aZ:∏ c∈S,fC c=(-u) ^ S.card*∏ i∈T,x i:=by
    dsimp only[fC];rw[v6,kk];congr 1;symm;rw[<- xB (s:=T) (t:=S) (g:=(aO l))
     (λi M=>(vw.mp M).2)]
    refine vY rfl λc hc=>?_;refine vY ?_ (λ_ _=>rfl);ext i;simp only[vw,T,k,vF,Jg,and_iff_right_iff_imp];intro P;exact P.symm ▸ hc
   rw[aZ];congr 2;let AT:=A.filter (λe=>∀i∈e,i∈T)
   let n:=ZT (AT:Set (Sym2 V))
   have W:∀a b:V,l.Reachable a b->a∈T->n.Reachable a b:=by
    intro a b hr a4;obtain⟨p⟩:=hr;induction p with
    | nil=>exact ZU.refl _
    | @cons a b _ o _ ih =>
     have bk:s(a,b)∈A:=o.1;have bQ:b∈T:=by
      have a8:(aO l) a=(aO l) b :=ZS.eq.mpr (aR o)
      exact vw.mpr ⟨vF _,a8 ▸ (vw.mp a4).2⟩
     have bu:s(a,b)∈AT:=vw.mpr ⟨bk,λz hz=>by rcases xA.mp hz with rfl | rfl<;>assumption⟩
     have bm:n.Adj a b:=⟨bu,o.2⟩;exact(aR bm).trans (ih bQ)
   have B:∀a b:V,n.Reachable a b->a∉T->a=b:=by
    intro a b hr a4;obtain⟨p⟩:=hr;cases p with
    | nil=>rfl
    | @cons a b _ o _ =>exact(a4 ((vw.mp o.1).2 a (xF a b))).elim
   have bb:∀a b:V,n.Reachable a b->l.Reachable a b:=λ_ _ hr =>
    have bI:n<=l:=λ_ _ h=>⟨(vw.mp h.1).1,h.2⟩;Qh bI hr
   let ψ:{c:(aN l) // c∈S} ⊕ {i:V // i∉T}->(aN n) :=
    Sum.elim
     (λ⟨c,_⟩=>(aO n) c.out)
     (λi=>(aO n) i.1)
   have q:∀(c:(aN l)),c∈S->c.out∈T:=λc hc =>
    vw.mpr ⟨vF _,by
     have hm:(aO l) c.out=c:=c.out_eq;exact hm.symm ▸ hc⟩
   have blψ:wH ψ:=by
    constructor
    ·intro a b r;cases a with
     | inl c1=>cases b with
      | inl c2 =>
       congr 1;apply wo;rw[<- c1.1.out_eq,<-c2.1.out_eq];exact ZS.eq.mpr
        (bb _ _ (ZS.eq.mp r))
      | inr i2 =>
       have:=B i2.1 c1.1.out (ZS.eq.mp r).symm i2.2
       exact(i2.2 (this ▸ q c1.1 c1.2)).elim
     | inr i1=>cases b with
      | inl c2 =>
       have:=B i1.1 c2.1.out (ZS.eq.mp r) i1.2
       exact(i1.2 (this ▸ q c2.1 c2.2)).elim
      | inr i2 =>
       congr 1;apply wo;exact B i1.1 i2.1 (ZS.eq.mp r) i1.2
    ·intro d
     induction d using ZS.ind with | _ i =>
     by_cases M:i∈T
     ·let c:=(aO l) i
      have bv:c∈S:=(vw.mp M).2;refine⟨Sum.inl ⟨c,bv⟩,?_⟩;exact ZS.eq.mpr
       (W c.out i (ZS.eq.mp c.out_eq) (q c bv))
     ·exact⟨Sum.inr ⟨i,M⟩,rfl⟩
   have hcard_eq:w3 (aN n)=S.card+(wl V-T.card):=by
    rw[<- wP (wD ψ blψ)];rw[wu,xh,wV,wC,wV]
   change S.card=w3 (aN n)-(wl V-T.card);omega
 unfold qk;rw[vy rfl (λA hA=>by rw[ba A hA])]
 simp_rw[vK,vE];rw[k6];refine vy rfl λT hT=>?_;let ET:=H.edgeFinset.filter (λe=>∀i∈e,i∈T)
 let ER:=H.edgeFinset.filter (λe=>∀i∈e,i∉T)
 have m:Disjoint ET ER:=wZ.mpr λe _ h1 h2=>by induction e using QX with | _ a _=>exact h2 a (xF _ _) (h1 a (xF _ _))
 have bj:∑ A∈(aP H.edgeFinset).filter
  (λA=>∀e∈A,(∀i∈e,i∈T)\/(∀i∈e,i∉T)),
  (∏ e∈A,v e) *
  ((-u) ^ (w3 (aN (ZT ((A.filter (λe=>∀i∈e,i∈T)):Set (Sym2 V)))) -
   (wl V-T.card))*∏ i∈T,x i) =
  (∑ C∈(aP ET),(-u) ^ (w3 (aN (ZT (C:Set (Sym2 V)))) -
   (wl V-T.card))*∏ e∈C,v e) *
  (∏ e∈ER,(1+v e))*∏ i∈T,x i:=by
  have aU:∑ A2∈(aP ER),∏ e∈A2,v e=∏ e∈ER,(1+v e) :=(km (s:=ER) (f:=v)).symm
  rw[<- aU,kb];simp_rw[vK,kb];rw[<- sum_product'];symm;refine kg (λp _=>p.1∪p.2) ?_ ?_ ?_ ?_
  ·intro⟨C,A2⟩ hp
   rcases vA.mp hp with⟨h1,h2⟩;have a6:=vx.mp h1;have aV:=vx.mp h2;refine vw.mpr ⟨vx.mpr
    (v3 (a6.trans (vI _ _)) (aV.trans (vI _ _))),
    λe R=>?_⟩
   rcases vG.mp R with bO | bN
   ·exact wn (vw.mp (a6 bO)).2
   ·exact wm (vw.mp (aV bN)).2
  ·intro⟨C,A2⟩ h1 ⟨A1',A2'⟩ h2 P
   have bC:=vx.mp (vA.mp h1).1;have bB:=vx.mp (vA.mp h1).2;have bA:=vx.mp (vA.mp h2).1;have bz:=vx.mp (vA.mp h2).2;apply xx
   ·ext e;have:=wW.mp P e;simp only[vG] at this
    exact⟨λh=>(this.mp (wn h)).elim id (λh'=>(vM.mp m (bC h) (bz h')).elim),λh=>(this.mpr (wn h)).elim id (λh'=>(vM.mp m (bA h) (bB h')).elim)⟩
   ·ext e;have:=wW.mp P e;simp only[vG] at this
    exact⟨λh=>(this.mp (wm h)).elim (λh'=>(vM.mp m (bA h') (bB h)).elim) id,λh=>(this.mpr (wm h)).elim (λh'=>(vM.mp m (bC h') (bz h)).elim) id⟩
  ·intro A hA
   rcases vw.mp hA with⟨bw,aY⟩;have bx:=vx.mp bw;let C:=A.filter (λe=>∀i∈e,i∈T)
   let A2:=A.filter (λe=>∀i∈e,i∉T);refine⟨(C,A2),vA.mpr ⟨vx.mpr (xa _ bx),vx.mpr (xa _ bx)⟩,?_⟩
   ext e;simp only[vG,C,A2,vw];exact⟨λh=>h.elim x9 x9,λR=>(aY e R).imp (λh=>⟨R,h⟩) (λh=>⟨R,h⟩)⟩
  ·intro⟨C,A2⟩ hp
   rcases vA.mp hp with⟨h1,h2⟩;have a6:=vx.mp h1;have aV:=vx.mp h2;have bh:(C∪A2).filter (λe=>∀i∈e,i∈T)=C:=by
    ext e;simp only[vw,vG];constructor
    ·rintro⟨h | h,bS⟩
     ·exact h
     ·exact(vM.mp m (vw.mpr ⟨(vI _ _) (aV h),bS⟩) (aV h)).elim
    ·intro R;exact⟨wn R,(vw.mp (a6 R)).2⟩
   rw[bh,v4 (m.mono a6 aV)];ring
 have aX:∑ A∈(aP H.edgeFinset),
  (if ∀e∈A,(∀i∈e,i∈T)\/(∀i∈e,i∉T) then
   (∏ e∈A,v e)*((-u) ^ (w3 (aN (ZT ((A.filter (λe=>∀i∈e,i∈T)):Set (Sym2 V)))) -
    (wl V-T.card))*∏ i∈T,x i) else 0) =
  ∑ A∈(aP H.edgeFinset).filter (λA=>∀e∈A,(∀i∈e,i∈T)\/(∀i∈e,i∉T)),
   (∏ e∈A,v e)*((-u) ^ (w3 (aN (ZT ((A.filter (λe=>∀i∈e,i∈T)):Set (Sym2 V)))) -
    (wl V-T.card))*∏ i∈T,x i):=(vE _ _).symm
 have a9:(∏ e∈H.edgeFinset,(1+v e))⁻¹*(∏ e∈ER,(1+v e)) =(∏ e∈ET,(1+v e))*∏ i∈T,qm H v i:=by
  have a7:∀e∈H.edgeFinset,(1+v e)≠0:=λe _=>by linarith [hv e]
  unfold qm;have E:∏ i∈T,∏ e∈H.edgeFinset.filter (λe=>i∈e),(1+v e)⁻¹ =∏ e∈H.edgeFinset,((1+v e)⁻¹) ^ ((T.filter (λi=>i∈e)).card):=by
   have h1:∀i∈T,∏ e∈H.edgeFinset.filter (λe=>i∈e),(1+v e)⁻¹ =∏ e∈H.edgeFinset,(if i∈e then (1+v e)⁻¹ else 1):=λi _ =>kL _ _
   rw[vY rfl h1,ZL];refine vY rfl λe _=>?_;rw[<- kL,kk]
  rw[E];have N:(∏ e∈H.edgeFinset,(1+v e))⁻¹=∏ e∈H.edgeFinset,(1+v e)⁻¹ :=(Qv (λe=>1+v e)).symm
  rw[N,kL,kL,<- v6,<-v6];refine vY rfl λe R=>?_;induction e using QX with | _ a b =>
  have r:a≠b:=H.ne_of_adj (H.mem_edgeFinset.mp R);have a3:(T.filter (λi=>i∈s(a,b))).card =(if a∈T then 1 else 0)+(if b∈T then 1 else 0):=by
   have bs:T.filter (λi=>i∈s(a,b))=({a,b}:ZW V).filter (·∈T):=by
    ext i;simp[xA];tauto
   rw[bs,wb,Zl];by_cases ha:a∈T<;>by_cases hb:b∈T<;>simp[ha,hb,r]
  have bG:(1+v s(a,b))≠0:=a7 _ R;rw[a3];by_cases ha:a∈T<;>by_cases hb:b∈T <;>
   simp[xA,ha,hb]<;>field_simp[bG]
 rw[show ∑ A∈(aP H.edgeFinset),
  (if ∀e∈A,(∀i∈e,i∈T)\/(∀i∈e,i∉T) then
   (∏ e∈H.edgeFinset,(1+v e))⁻¹ *
    ((∏ e∈A,v e)*((-u) ^ (w3 (aN (ZT ((A.filter (λe=>∀i∈e,i∈T)):Set (Sym2 V)))) -
     (wl V-T.card))*∏ i∈T,x i)) else 0) =
  (∏ e∈H.edgeFinset,(1+v e))⁻¹ *
   ∑ A∈(aP H.edgeFinset),
    (if ∀e∈A,(∀i∈e,i∈T)\/(∀i∈e,i∉T) then
     (∏ e∈A,v e)*((-u) ^ (w3 (aN (ZT ((A.filter (λe=>∀i∈e,i∈T)):Set (Sym2 V)))) -
      (wl V-T.card))*∏ i∈T,x i) else 0) by
  rw[vK];refine vy rfl λA _=>by split_ifs<;>ring]
 rw[aX,bj];unfold jV;rw[v6]
 calc (∏ e∈H.edgeFinset,(1+v e))⁻¹ *
  ((∑ C∈(aP ET),(-u) ^ (w3 (aN (ZT (C:Set (Sym2 V)))) -
   (wl V-T.card))*∏ e∈C,v e) *
   (∏ e∈ER,(1+v e))*∏ i∈T,x i)
  =((∏ e∈H.edgeFinset,(1+v e))⁻¹*(∏ e∈ER,(1+v e))) *
   (∑ C∈(aP ET),(-u) ^ (w3 (aN (ZT (C:Set (Sym2 V)))) -
    (wl V-T.card))*∏ e∈C,v e)*∏ i∈T,x i:=by ring
  _=((∏ e∈ET,(1+v e))*∏ i∈T,qm H v i) *
   (∑ C∈(aP ET),(-u) ^ (w3 (aN (ZT (C:Set (Sym2 V)))) -
    (wl V-T.card))*∏ e∈C,v e)*∏ i∈T,x i:=by rw[a9]
  _=_:=by ring
end ExpFormula
end RC05.SitePressure
open scoped BigOperators ENNReal NNReal
open Filter Topology
namespace RC05.Pringsheim
lemma jw {a:ℕ->ℝ≥0∞} {R:ℝ} (n:0<R) :
 (⨆ (t:{x:ℝ // 0<x/\x<R}),∑' k:ℕ,a k*wA (t.1 ^ k)) =∑' k:ℕ,a k*wA (R ^ k):=by
 apply au
 ·refine iSup_le λ⟨t,p,o⟩=>QI λk=>?_
  exact aM (Qq (Jr p.le o.le k)) _
 ·rw[Zd]
  refine iSup_le λs=>?_;have hle_sup:∀ᶠ t in 𝓝[<] R,∑ k∈s,a k*wA (t ^ k) <=⨆ (x:{x:ℝ // 0<x/\x<R}),∑' k:ℕ,a k*wA (x.1 ^ k):=by filter_upwards [Ioo_mem_nhdsLT n] with t e;exact am ⟨t,e.1,e.2⟩ (QP s)
  by_cases d:∃k∈s,a k=⊤
  ·obtain⟨m,l,j⟩:=d
   have c:∀t:ℝ,0<t->a m*wA (t ^ m)=⊤:=λt e=>by rw[j,ZN (xI.mpr (JY e m)).ne']
   have i:∑ k∈s,a k*wA (R ^ k)=⊤ :=
    top_unique (by
     rw[<- c R n];exact kA (f:=λk=>a k*wA (R ^ k))
      (λ_ _=>zero_le) l)
   rw[i];exact am ⟨R/2,by linarith,by linarith⟩
    (by rw[<- c (R/2) (by linarith)];exact ZO m)
  ·push Not at d
   have h:Continuous (λt:ℝ=>∑ k∈s,(a k).toReal*t ^ k) :=continuous_finsetSum s λk _=>af.mul (continuous_pow k)
   have b:∀t:ℝ,0<=t ->∑ k∈s,a k*wA (t ^ k)=wA (∑ k∈s,(a k).toReal*t ^ k):=by intro t e;rw[Qc (λk _=>Z2 xK (JC e k))];refine vy rfl λk q=>?_;rw[xy xK,xZ (d k q)]
   rw[b R n.le];have g:Tendsto (λt:ℝ=>wA (∑ k∈s,(a k).toReal*t ^ k)) (𝓝[<] R)
    (𝓝 (wA (∑ k∈s,(a k).toReal*R ^ k))) :=(ENNReal.continuous_ofReal.tendsto _).comp ((h.tendsto R).mono_left JR)
   refine le_of_tendsto g ?_;filter_upwards [Ioo_mem_nhdsLT n] with t e;rw[<- b t e.1.le];exact am ⟨t,e.1,e.2⟩ (QP s)
lemma qn {c:ℕ->ℝ} (A:∀k,0<=c k)
 {r t:ℝ} (v:0<r) (L:|t|<r)
 (P:Summable (λk=>c k*r ^ k)) (j:ℕ) :
 Summable (λk:ℕ=>(k.descFactorial j:ℝ)*c k*t ^ (k-j)):=by
 set ρ:=|t|/r;have hρ0:0<=ρ:=by positivity
 have hρ1:ρ<1:=(JT v).mpr L;obtain⟨M,E⟩:∃M:ℝ,∀k:ℕ,(k.descFactorial j:ℝ)*ρ ^ (k-j)<=M:=by
  have e:Tendsto (λk:ℕ=>(k:ℝ) ^ j*ρ ^ k) atTop (𝓝 0) :=tendsto_pow_const_mul_const_pow_of_lt_one j hρ0 hρ1
  have u:=e.isBoundedUnder_le;rcases u with⟨B,G⟩;rw[Filter.eventually_map,Filter.eventually_atTop] at G;rcases G with⟨N,R⟩;have q:∃C:ℝ,∀k<N,(k.descFactorial j:ℝ)*ρ ^ (k-j)<=C:=by
   refine⟨∑ k∈xb N,(k.descFactorial j:ℝ)*ρ ^ (k-j),λk m=>?_⟩;exact kA (f:=λi:ℕ=>(i.descFactorial j:ℝ)*ρ ^ (i-j))
    (λi _=>Z2 (wQ _) (JC hρ0 _)) (ku.mpr m)
  rcases q with⟨C,S⟩;by_cases hρz:ρ=0
  ·refine⟨max 1 (j.factorial:ℝ),λk=>?_⟩
   by_cases m:k=j
   ·subst m;simp[xV]
   ·by_cases a:k<j
    ·simp[wI.mpr a]
    ·have o:0<k-j:=by omega
     simp[hρz,aJ o.ne']
  ·have hρp:0<ρ:=aa hρ0 (Ne.symm hρz)
   refine⟨max (max 0 C) (B/ρ ^ j),λk=>?_⟩;by_cases m:k<N
   ·exact(S k m).trans ((le_max_right 0 C).trans (le_max_left _ _))
   ·push Not at m
    by_cases a:k<j
    ·simp[wI.mpr a]
    ·push Not at a
     have n:(k.descFactorial j:ℝ)<=(k:ℝ) ^ j:=by
      exact_mod_cast Nat.descFactorial_le_pow k j
     have b:ρ ^ (k-j)=ρ ^ k/ρ ^ j:=by
      rw[ao (JH j hρp.ne'),<-Jy,wX a]
     calc (k.descFactorial j:ℝ)*ρ ^ (k-j)
      <=(k:ℝ) ^ j*(ρ ^ k/ρ ^ j):=by rw[b];exact Z5 n (by positivity)
      _=((k:ℝ) ^ j*ρ ^ k)/ρ ^ j:=by ring
      _<=B/ρ ^ j:=JN (R k m) (by positivity)
      _<=max (max 0 C) (B/ρ ^ j):=le_max_right _ _
 have hM_nn:0<=M:=Jx (by positivity) (E 0);have d:Summable (λk:ℕ=>(M/r ^ j)*(c k*r ^ k)) :=P.mul_left (M/r ^ j)
 refine Summable.of_norm_bounded (g:=λk=>(M/r ^ j)*(c k*r ^ k)) d λk=>?_;rw[wG,ag,ag,JE (wQ _),JE (A k),aD]
 by_cases a:k<j
 ·simp[wI.mpr a]
  have:=A k;positivity
 ·push Not at a
  have b:|t| ^ (k-j)=ρ ^ (k-j)*r ^ (k-j):=by
   rw[<- mul_pow];dsimp only[ρ];rw[Jp _ v.ne']
  have l:r ^ (k-j)=r ^ k/r ^ j:=by
   rw[ao (JH j v.ne'),<-Jy,wX a]
  rw[b,l]
  calc (k.descFactorial j:ℝ)*c k*(ρ ^ (k-j)*(r ^ k/r ^ j))
   =((k.descFactorial j:ℝ)*ρ ^ (k-j))*(c k*r ^ k/r ^ j):=by ring
   _<=M*(c k*r ^ k/r ^ j):=Z5 (E k) (by have:=A k;positivity)
   _=(M/r ^ j)*(c k*r ^ k):=by ring
lemma qP {c:ℕ->ℝ} (n:∀k,0<=c k)
 {r:ℝ} (A:0<r) (z:Summable (λk=>c k*r ^ k)) :
 ∀(j:ℕ) (t:ℝ),|t|<r ->
  iteratedDeriv j (λx=>∑' k:ℕ,c k*x ^ k) t =∑' k:ℕ,(k.descFactorial j:ℝ)*c k*t ^ (k-j):=by
 intro j;induction j with
 | zero =>
  intro t _;simp
 | succ j ih =>
  intro t v;rw[J6];have d:iteratedDeriv j (λx=>∑' k:ℕ,c k*x ^ k) =ᶠ[𝓝 t]
   (λx=>∑' k:ℕ,(k.descFactorial j:ℝ)*c k*x ^ (k-j)):=by filter_upwards [aG av af |>.mem_nhds v] with x o;exact ih x o
  rw[d.deriv_eq];set e:=(|t|+r)/2;have f:0<e:=by dsimp[e];linarith [JF t]
  have a:|t|<e:=by dsimp[e];linarith
  have ht1_lt_r:e<r:=by dsimp[e];linarith
  have h:Summable (λk:ℕ=>(k.descFactorial (j+1):ℝ)*c k*e ^ (k-(j+1))) :=qn n A (by rwa [JD f]) z (j+1)
  have b:∀(k:ℕ) (x:ℝ),
   HasDerivAt (λy=>(k.descFactorial j:ℝ)*c k*y ^ (k-j))
    ((k.descFactorial (j+1):ℝ)*c k*x ^ (k-(j+1))) x:=by
   intro k x;have B:=(hasDerivAt_pow (k-j) x).const_mul ((k.descFactorial j:ℝ)*c k);have i:(k.descFactorial j:ℝ)*c k*((k-j:ℕ)*x ^ (k-j - 1)) =(k.descFactorial (j+1):ℝ)*c k*x ^ (k-(j+1)):=by
    have q:k.descFactorial (j+1)=(k-j)*k.descFactorial j :=QA k j
    have l:k-j - 1=k-(j+1):=by omega
    rw[q,Zr,l];ring
   exact i ▸ B
  have p:=ax (𝕜:=ℝ) (t:={x:ℝ | |x|<e})
   (g:=λk x=>(k.descFactorial j:ℝ)*c k*x ^ (k-j))
   (g':=λk x=>(k.descFactorial (j+1):ℝ)*c k*x ^ (k-(j+1)))
   (u:=λk=>(k.descFactorial (j+1):ℝ)*c k*e ^ (k-(j+1)))
   h (aG av af)
   (by
    have m:{x:ℝ | |x|<e}=xM (-e) e:=by ext x;simp[V7]
    rw[m];exact ah)
   (λk x _=>b k x)
   (λk x o=>by
    rw[wG,ag,ag,JE (wQ _),JE (n k),aD]
    exact Z4 (Jr (JF x) o.le _)
     (Z2 (wQ _) (n k)))
   a
   (qn n A v z j)
   a
  exact p.deriv
lemma qy {f g:ℝ->ℝ} {t:ℝ} (h:f =ᶠ[𝓝 t] g) :
 ∀j:ℕ,iteratedDeriv j f t=iteratedDeriv j g t:=by
 intro j;induction j generalizing t with
 | zero=>exact h.self_of_nhds
 | succ j ih =>rw[J6,J6];refine Filter.EventuallyEq.deriv_eq ?_;filter_upwards [h.eventually_nhds] with x a;exact ih a
lemma zH (f:ℝ->ℝ) (a:ℝ) :
 ∀(j:ℕ) (x:ℝ),iteratedDeriv j (λy=>f (a+y)) x=iteratedDeriv j f (a+x):=by
 intro j;induction j with
 | zero=>intro x;simp
 | succ j ih =>
  intro x;rw[J6,J6];have c:iteratedDeriv j (λy=>f (a+y))=λy=>iteratedDeriv j f (a+y) :=funext ih
  rw[c];have b:∀g:ℝ->ℝ,deriv (λy=>g (a+y)) x=deriv g (a+x):=λg=>by
   by_cases e:DifferentiableAt ℝ g (a+x)
   ·exact((e.hasDerivAt.comp x ((hasDerivAt_id x).const_add a)).congr_deriv (Jz _)).deriv
   ·have d:¬ DifferentiableAt ℝ (λy=>g (a+y)) x:=λh=>by
     have i:DifferentiableAt ℝ (λz=>g (a+(z-a))) (a+x) :=
      DifferentiableAt.comp (g:=λy=>g (a+y)) (f:=λz=>z-a) (a+x)
       (by simpa[add_sub_cancel_left] using h) (differentiableAt_id.sub_const a)
     exact e (by simpa[add_sub_cancel] using i)
    rw[deriv_zero_of_not_differentiableAt e,deriv_zero_of_not_differentiableAt d]
  exact b (iteratedDeriv j f)
lemma jv (g:ℕ->ℝ≥0∞) :
 (∑' m:ℕ,g m)=g 0+∑' m:ℕ,g (m+1):=by
 rw[Qr,Qr,ZM];apply au
 ·refine iSup_le λn=>?_
  cases n with
  | zero=>simp
  | succ n=>rw[QB];exact am n (by rw[JW])
 ·refine iSup_le λn=>am (n+1) (by rw[QB,JW])
lemma zx {f:ℕ->ℝ≥0∞} :
 ∀j:ℕ,(∀i<j,f i=0)->(∑' k:ℕ,f k)=∑' m:ℕ,f (m+j):=by
 intro j;induction j with
 | zero=>intro _;simp
 | succ j ih =>intro b;have a:=ih (λi c=>b i (Nat.lt_succ_of_lt c));rw[a,jv (λm=>f (m+j)),JZ,b j (Nat.lt_succ_self j),JZ];refine tsum_congr λm=>by congr 1;omega
lemma qE {f:ℝ->ℝ} {x:ℝ}
 (l:AnalyticAt ℝ f x) (j:ℕ) :
 ContinuousAt (iteratedDeriv j f) x:=by
 have i:∀ᶠ y in 𝓝 x,ContDiffAt ℝ (j:WithTop ℕ∞) f y :=l.eventually_analyticAt.mono λ_ g=>g.contDiffAt.of_le (by exact_mod_cast le_top)
 obtain⟨ε,hε,e⟩:=Metric.eventually_nhds_iff.mp i;have d:ContDiffOn ℝ (j:WithTop ℕ∞) f (xM (x - ε) (x+ε)):=λy g =>
  (e (by rw[Real.dist_eq,V7];constructor<;>linarith [g.1,g.2])).contDiffWithinAt
 have c:ContinuousOn (iteratedDerivWithin j f (xM (x - ε) (x+ε)))
  (xM (x - ε) (x+ε)) :=d.continuousOn_iteratedDerivWithin Jk isOpen_Ioo.uniqueDiffOn
 have k:iteratedDerivWithin j f (xM (x - ε) (x+ε)) =ᶠ[𝓝 x] iteratedDeriv j f:=by
  filter_upwards [J5 (a:=x - ε) (b:=x+ε) (by linarith) (by linarith)] with y g;exact iteratedDerivWithin_of_isOpen isOpen_Ioo g
 exact(c.continuousAt (J5 (a:=x - ε) (b:=x+ε) (by linarith) (by linarith))).congr k
lemma hasFPowerSeriesOnBall_coeff_eq {f:ℝ->ℝ} {z e:ℝ}
 {q:FormalMultilinearSeries ℝ ℝ ℝ}
 (hq:HasFPowerSeriesOnBall f q z (wA e))
 (P:0<e) (j:ℕ) :
 q j (λ_=>1)=iteratedDeriv j f z/j.factorial:=by
 let a:ℕ->ℝ:=λk=>q k (λ_=>1)
 have G:∀y:ℝ,|y|<e->HasSum (λk:ℕ=>a k*y ^ k) (f (z+y)):=by
  intro y L;have V:y∈Metric.eball (0:ℝ) (wA e):=by
   rw[Metric.mem_eball,edist_zero_right,<-ofReal_norm,wG];exact(wO P).mpr L
  have aZ:=hq.hasSum V;refine aZ.congr_fun λk=>?_;have C:=(q k).map_smul_univ (λ_=>y) (λ_=>(1:ℝ));simp[a,smul_eq_mul,kk,JV] at C ⊢
 have b:Summable (λk:ℕ=>|a k| *(e/2) ^ k):=by
  have aV:wA (e/2)<q.radius :=((wO P).mpr (by linarith)).trans_le hq.r_le
  have aU:=q.summable_norm_mul_pow aV;refine aU.congr λk=>?_;have A:‖q k‖=|a k|:=by
   have:‖q k (λ_=>(1:ℝ))‖<=‖q k‖*∏ _i:Fin k,‖(1:ℝ)‖:=(q k).le_opNorm _
   have a4:|a k|<=‖q k‖:=by
    simpa only [a,wG,norm_one,ky,Jz] using this
   have aY:‖q k‖<=|a k|:=by
    refine ContinuousMultilinearMap.opNorm_le_bound (JF _) λv=>?_;have aW:q k v=(∏ i:Fin k,v i)*a k:=by
     have:=(q k).map_smul_univ v (λ_=>(1:ℝ))
     simp[a,smul_eq_mul] at this ⊢
    rw[aW,wG,ag,Finset.abs_prod,JV];simp only[wG];exact Jk
   exact au aY a4
  simp[A,Real.coe_toNNReal _ (by linarith:0<=e/2)]
 have p:∀(m:ℕ) (y:ℝ),|y|<e/2 ->
  iteratedDeriv m (λx=>f (z+x)) y =∑' k:ℕ,(k.descFactorial m:ℝ)*a k*y ^ (k-m):=by
  intro m;induction m with
  | zero=>intro y L;simp[(G y (by linarith)).tsum_eq]
  | succ m ihm =>
   intro y L;rw[J6];have B:iteratedDeriv m (λx=>f (z+x)) =ᶠ[𝓝 y]
    (λx=>∑' k:ℕ,(k.descFactorial m:ℝ)*a k*x ^ (k-m)):=by filter_upwards [aG av af |>.mem_nhds L] with x W;exact ihm x W
   rw[B.deriv_eq];set h:=(|y|+e/2)/2;have n:0<h:=by dsimp[h];linarith [JF y]
   have l:|y|<h:=by dsimp[h];linarith
   have hy1_lt:h<e/2:=by dsimp[h];linarith
   have o:=qn (c:=λk=>|a k|) (λ_=>JF _)
    (r:=e/2) (by linarith) (by rwa [JD n]) b (m+1)
   have a3:=ax (𝕜:=ℝ) (t:={x:ℝ | |x|<h})
    (g:=λk x=>(k.descFactorial m:ℝ)*a k*x ^ (k-m))
    (g':=λk x=>(k.descFactorial (m+1):ℝ)*a k*x ^ (k-(m+1)))
    (u:=λk=>(k.descFactorial (m+1):ℝ)*|a k| *h ^ (k-(m+1)))
    o (aG av af)
    (by
     have N:{x:ℝ | |x|<h}=xM (-h) h:=by ext x;simp[V7]
     rw[N];exact ah)
    (λk x _=>by
     have hp:=(hasDerivAt_pow (k-m) x).const_mul ((k.descFactorial m:ℝ)*a k);have E:(k.descFactorial m:ℝ)*a k*((k-m:ℕ)*x ^ (k-m - 1)) =(k.descFactorial (m+1):ℝ)*a k*x ^ (k-(m+1)):=by
      have a5:=QA k m;have M:k-m - 1=k-(m+1):=by omega
      rw[a5,Zr,M];ring
     exact E ▸ hp)
    (λk x W=>by
     rw[wG,ag,ag,JE (wQ _),aD];exact Z4 (Jr (JF x) W.le _)
      (Z2 (wQ _) (JF _)))
    l
    (Summable.of_norm_bounded (qn (c:=λk=>|a k|)
     (λ_=>JF _) (r:=e/2) (by linarith) (t:=|y|) (by simpa using L) b m) λk=>by rw[wG,ag,ag,JE (wQ _),aD])
    l
   exact a3.deriv
 have h0:=p j 0 (by simp;linarith);have d:iteratedDeriv j (λx=>f (z+x)) 0=iteratedDeriv j f z:=by
  simpa using zH f z j 0
 rw[d,tsum_eq_single j (λk hk=>by
  by_cases aX:k<j
  ·simp[wI.mpr aX]
  ·have R:0<k-j:=by omega
   simp[aJ R.ne'])] at h0
 simp only[xV,QW,ar,Jz] at h0;have S:(j.factorial:ℝ)≠0:=Qw.mpr (xL j);rw[h0,mul_div_cancel_left₀ _ S]
lemma pringsheim_nonneg {f:ℝ->ℝ} {c:ℕ->ℝ} {R_target:ℝ}
 (N:0<R_target)
 (a:∀k,0<=c k)
 (bo:∃ ε>0,∀t,|t|<ε->HasSum (λk=>c k*t ^ k) (f t))
 (A:∀t,0<=t->t<=R_target->AnalyticAt ℝ f t) :
 HasSum (λk=>c k*R_target ^ k) (f R_target):=by
 let S:Set ℝ:={r:ℝ | 0<=r/\Summable (λk=>c k*r ^ k)}
 obtain⟨ε,hε,o⟩:=bo;have B:ε/2∈S :=⟨by linarith,(o (ε/2) (by rw[JD (by linarith)];linarith)).summable⟩
 have M:S.Nonempty:=⟨ε/2,B⟩;have bm:∀{r1 r2:ℝ},0<=r1->r1<=r2->r2∈S->r1∈S:=by
  intro r1 r2 bz bR bN;refine⟨bz,Summable.of_nonneg_of_le (λk=>Z2 (a k) (JC bz k))
   (λk=>Z4 (Jr bz bR k) (a k)) bN.2⟩
 have bU:∃r∈S,R_target<r:=by
  by_contra bB;push Not at bB;have bu:BddAbove S:=⟨R_target,λr hr=>bB r hr⟩;set R:=sSup S;have hR_ge:ε/2<=R:=le_csSup bu B;have bb:0<R:=by linarith
  have aV:R<=R_target:=csSup_le M (λr hr=>bB r hr);let g:ℝ->ℝ:=λt=>∑' k:ℕ,c k*t ^ k
  have bg:AnalyticOnNhd ℝ g (Metric.ball 0 R):=by
   intro t q;rw[Metric.mem_ball,dist_zero_right,wG] at q;obtain⟨r,u,aZ⟩:∃r∈S,|t|<r:=by
    obtain⟨r,u,bJ⟩:=ac M q;exact⟨r,u,bJ⟩
   have b:0<r:=Jc (JF t) aZ;have hp:HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ c) 0 (wA r):=by
    refine⟨?_,xI.mpr b,λ{y} hy=>?_⟩
    ·refine aB λ ρ hρ=>?_
     have hρ_lt:ρ<wA r:=hρ;have v:ρ≠⊤:=λq=>by subst q;exact not_top_lt hρ_lt
     have hρ_real:ρ.toReal<r:=by
      have:=(Qs v QE).mpr hρ_lt
      rwa [x3 b.le] at this
     have bF:=(FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_bound
      (C:=∑' k,c k*r ^ k) (r:=ρ.toNNReal) λk=>by
      have a3:c k*(ρ.toReal) ^ k<=∑' i,c i*r ^ i :=
       Jx (Z4 (Jr xK hρ_real.le k) (a k))
        (u.2.le_tsum k (λi _=>Z2 (a i) (JC u.1 i)))
      have bl:(ρ.toNNReal:ℝ)=ρ.toReal:=by rfl
      rw[FormalMultilinearSeries.ofScalars_norm,wG,JE (a k),bl];exact a3
     rwa [QJ v] at bF
    ·have bv:|y|<r:=by
      have aX:‖y‖ₑ<wA r:=by simpa[enorm_eq_nnnorm] using hy
      rw[<- ofReal_norm,wG] at aX;exact(wO b).mp aX
     have bx:Summable (λk=>c k*y ^ k) :=Summable.of_norm_bounded u.2 λk=>by rw[wG,ag,JE (a k),aD];exact Z4 (Jr (JF y) bv.le k) (a k)
     simpa[g,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,JV] using bx.hasSum
   exact hp.analyticOnNhd t (by rw[Metric.mem_eball,edist_zero_right,<-ofReal_norm,wG];exact(wO b).mpr aZ)
  have l:AnalyticOnNhd ℝ f (xM 0 R):=λt q =>
   A t q.1.le (q.2.le.trans aV)
  have d:AnalyticOnNhd ℝ g (xM 0 R):=λt q =>
   bg t (by rw[Metric.mem_ball,dist_zero_right,wG,JD q.1];exact q.2)
  have a5:∃ᶠ t in 𝓝[≠] (min (ε/2) (R/2)),g t=f t:=by
   set t0:=min (ε/2) (R/2);have L:0<t0:=lt_min (by linarith) (by linarith);have n:t0<ε:=Jc (min_le_left _ _) (by linarith);refine Filter.Eventually.frequently ?_;filter_upwards [JR (J5 L n)] with t q;exact(o t (by rw[JD q.1];exact q.2)).tsum_eq
  have e:ZR g f (xM 0 R) :=
   d.eqOn_of_preconnected_of_frequently_eq l ah
    ⟨lt_min (by linarith) (by linarith),Jc (min_le_right _ _) (by linarith)⟩ a5
  have bk:∀j:ℕ,
   ∑' k:ℕ,wA ((k.descFactorial j:ℝ)*c k*R ^ (k-j)) <=wA (iteratedDeriv j f R):=by
   intro j;have hrewrite:∀k:ℕ,wA ((k.descFactorial j:ℝ)*c k*R ^ (k-j)) =
    (if j<=k then wA ((k.descFactorial j:ℝ)*c k) else 0) *wA (R ^ (k-j)):=by
    intro k;split_ifs with hjk
    ·rw[<- xy (Z2 (wQ _) (a k))]
    ·have hz:k.descFactorial j=0:=wI.mpr (by omega)
     simp[hz]
   have bp:∑' k:ℕ,wA ((k.descFactorial j:ℝ)*c k*R ^ (k-j)) =
    ∑' m:ℕ,wA (((m+j).descFactorial j:ℝ)*c (m+j)) *wA (R ^ m):=by
    rw[zx j (λi hi=>by simp[wI.mpr hi])]
    refine tsum_congr λm=>?_;rw[Qi,<-xy (Z2 (wQ _) (a _))]
   rw[bp,<-jw bb];refine iSup_le λ⟨t,G,bw⟩=>?_;obtain⟨r,u,aZ⟩:=ac M bw;have b4:iteratedDeriv j g t=∑' k:ℕ,(k.descFactorial j:ℝ)*c k*t ^ (k-j) :=
    qP a (Jd G aZ.le) u.2 j t
     (by rwa [JD G])
   have bj:iteratedDeriv j g t=iteratedDeriv j f t:=by
    have a4:g =ᶠ[𝓝 t] f:=by
     filter_upwards [J5 G bw] with x hx;exact e hx
    exact qy a4 j
   have bn:Summable (λk:ℕ=>(k.descFactorial j:ℝ)*c k*t ^ (k-j)) :=qn a (Jd G aZ.le) (by rwa [JD G]) u.2 j
   have bc:∑' m:ℕ,wA (((m+j).descFactorial j:ℝ)*c (m+j)) *wA (t ^ m)=wA (iteratedDeriv j f t):=by
    rw[<- bj,b4,Qa
     (λk=>Z2 (Z2 (wQ _) (a k)) (JC G.le _)) bn]
    symm;rw[zx j (λi hi=>by simp[wI.mpr hi])]
    refine tsum_congr λm=>by rw[Qi,<-xy (Z2 (wQ _) (a _))]
   rw[bc];have bf:∀x∈xM 0 R,iteratedDeriv j f x<=iteratedDeriv j f R:=by
    intro x hx;have a6:ContinuousOn (iteratedDeriv j f) (Zs x R):=by
     intro y hy;exact(qE
      (A y (by linarith [hx.1,hy.1]) (hy.2.trans aV)) j).continuousWithinAt
    have bs:∀y∈xM x R,iteratedDeriv j f x<=iteratedDeriv j f y:=by
     intro y hy;have aY:0<y:=lt_trans hx.1 hy.1;obtain⟨ry,a8,P⟩:=ac M hy.2;have bZ:=qP a (Jd aY P.le) a8.2 j x
      (by rw[JD hx.1];linarith [hy.1])
     have bY:=qP a (Jd aY P.le) a8.2 j y
      (by rw[JD aY];exact P)
     have bQ:g =ᶠ[𝓝 x] f:=by
      filter_upwards [J5 hx.1 hx.2] with z hz;exact e hz
     have bP:g =ᶠ[𝓝 y] f:=by
      filter_upwards [J5 aY hy.2] with z hz;exact e hz
     rw[<- qy bQ j,<-qy bP j,bZ,bY];exact Summable.tsum_le_tsum
      (λk=>Z4 (Jr hx.1.le hy.1.le _)
       (Z2 (wQ _) (a k)))
      (qn a (Jd aY P.le)
       (by rw[JD hx.1];linarith [hy.1]) a8.2 j)
      (qn a (Jd aY P.le)
       (by rw[JD aY];exact P) a8.2 j)
    have bD:𝓝[<] R<=𝓝[Zs x R] R :=le_inf JR (le_principal_iff.mpr (Icc_mem_nhdsLT hx.2))
    exact ge_of_tendsto ((a6 R ⟨hx.2.le,Jk⟩).tendsto.mono_left bD)
     (by filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy;exact bs y hy)
   exact Qq (bf t ⟨G,bw⟩)
  have bX:AnalyticAt ℝ f R:=A R bb.le aV;obtain⟨p,rp,hp⟩:=bX;have bd:0<rp:=hp.r_pos;obtain⟨δ,hδ_pos,hδ_lt⟩:∃ δ:ℝ,0<δ/\wA δ<rp:=by
   by_cases v:rp=⊤
   ·exact⟨1,by norm_num,by simp[v]⟩
   ·have a9:0<rp.toReal:=QV bd.ne' v
    refine⟨rp.toReal/2,by linarith,?_⟩;conv_rhs=>rw[<- xZ v]
    exact(wO a9).mpr (by linarith [a9])
  have hδ_ball:HasFPowerSeriesOnBall f p R (wA δ) :=hp.mono (xI.mpr hδ_pos) hδ_lt.le
  have W:Summable (λj:ℕ=>(iteratedDeriv j f R/j.factorial)*δ ^ j):=by
   have bT:=hp.hasSum (y:=δ) (by rw[Metric.mem_eball,edist_zero_right,<-ofReal_norm,wG,JD hδ_pos];exact hδ_lt)
   have bt:∀j:ℕ,p j (λ_=>δ)=(iteratedDeriv j f R/j.factorial)*δ ^ j:=by
    intro j;have bE:p j (λ_=>δ)=δ ^ j*p j (λ_=>1):=by
     have:=(p j).map_smul_univ (λ_=>δ) (λ_=>(1:ℝ))
     simp[smul_eq_mul,kk] at this ⊢
    rw[bE,hasFPowerSeriesOnBall_coeff_eq hδ_ball hδ_pos j];ring
   exact(bT.congr_fun λj=>(bt j).symm).summable
  have be:∑' k:ℕ,wA (c k*(R+δ) ^ k)<⊤:=by
   calc ∑' k:ℕ,wA (c k*(R+δ) ^ k)
    = ∑' k:ℕ,∑' j:ℕ,wA ((k.choose j:ℝ)*c k*R ^ (k-j)*δ ^ j):=by
         refine tsum_congr λk=>?_;rw[tsum_eq_sum (s:=xb (k+1)) (λj hj=>by
          have bK:k<j:=by
           have:=ku.not.mp hj;omega
          simp[Nat.choose_eq_zero_of_lt bK])]
         rw[<- Qc (λj _=>by have:=a k;positivity)]
         congr 1;rw[JW R δ,add_pow,vK];refine vy rfl λj _=>by ring
    _=∑' j:ℕ,∑' k:ℕ,wA ((k.choose j:ℝ)*c k*R ^ (k-j)*δ ^ j) :=ZG
    _=∑' j:ℕ,wA (δ ^ j/j.factorial) *∑' k:ℕ,wA ((k.descFactorial j:ℝ)*c k*R ^ (k-j)):=by
         refine tsum_congr λj=>?_;rw[<- Zy];refine tsum_congr λk=>?_;rw[<- xy (by positivity)];congr 1;have b5:(k.choose j:ℝ)=(k.descFactorial j:ℝ)/(j.factorial:ℝ):=by
          rw[Nat.choose_eq_descFactorial_div_factorial,Nat.cast_div (Nat.factorial_dvd_descFactorial k j) (Qw.mpr (xL j))]
         rw[b5];ring
    _<=∑' j:ℕ,wA (δ ^ j/j.factorial)*wA (iteratedDeriv j f R) :=QI λj=>aM (bk j) _
    _=∑' j:ℕ,wA ((iteratedDeriv j f R/j.factorial)*δ ^ j):=by refine tsum_congr λj=>?_;rw[<- xy (by positivity)];congr 1;ring
    _<⊤:=by
         rw[<- Qa (λj=>?_) W]
         ·exact Zz
         ·have bC:0<=iteratedDeriv j f R:=by
           have a6:ContinuousOn (iteratedDeriv j f) (Zs (R/2) R):=by
            intro y hy;exact(qE
             (A y (by linarith [hy.1]) (hy.2.trans aV)) j).continuousWithinAt
           have bq:∀t∈xM (R/2) R,0<=iteratedDeriv j f t:=by
            intro t q;have G:0<t:=by linarith [q.1]
            obtain⟨r,u,aZ⟩:=ac M q.2;have a4:g =ᶠ[𝓝 t] f:=by
             filter_upwards [J5 G q.2] with x hx;exact e hx
            rw[<- qy a4 j,
             qP a (Jd G aZ.le) u.2 j t
              (by rwa [JD G])]
            exact tsum_nonneg λk=>Z2 (Z2 (wQ _) (a k)) (JC G.le _)
           have bD:𝓝[<] R<=𝓝[Zs (R/2) R] R :=le_inf JR (le_principal_iff.mpr (Icc_mem_nhdsLT (by linarith)))
           exact ge_of_tendsto ((a6 R ⟨by linarith,Jk⟩).tendsto.mono_left bD)
            (by filter_upwards [Ioo_mem_nhdsLT (by linarith:R/2<R)] with t q;exact bq t q)
          exact Jm bC (wQ _) |> λh=>Z2 h (JC hδ_pos.le j)
  have aUδ:Summable (λk:ℕ=>c k*(R+δ) ^ k) :=Zm be.ne |>.congr λk =>x3 (Z2 (a k) (JC (by linarith) k))
  have brδ:R+δ∈S:=⟨by linarith,aUδ⟩
  have:=le_csSup bu brδ
  linarith
 obtain⟨r,u,ba⟩:=bU;have b:0<r:=Jd N ba.le;have aU:HasSum (λk:ℕ=>c k*R_target ^ k) (∑' k:ℕ,c k*R_target ^ k) :=(bm N.le ba.le u).2.hasSum
 have bh:(∑' k:ℕ,c k*R_target ^ k)=f R_target:=by
  let g:ℝ->ℝ:=λt=>∑' k:ℕ,c k*t ^ k
  have d:AnalyticOnNhd ℝ g (xM 0 r):=by
   intro t q;have hp:HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ c) 0 (wA r):=by
    refine⟨?_,xI.mpr b,λ{y} hy=>?_⟩
    ·refine aB λ ρ hρ=>?_
     have v:ρ≠⊤:=λq=>by subst q;exact not_top_lt hρ
     have hρ_real:ρ.toReal<r:=by
      have:=(Qs v QE).mpr hρ
      rwa [x3 b.le] at this
     have bF:=(FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_bound
      (C:=∑' k,c k*r ^ k) (r:=ρ.toNNReal) λk=>by
      have a3:c k*(ρ.toReal) ^ k<=∑' i,c i*r ^ i :=
       Jx (Z4 (Jr xK hρ_real.le k) (a k))
        (u.2.le_tsum k (λi _=>Z2 (a i) (JC u.1 i)))
      have bl:(ρ.toNNReal:ℝ)=ρ.toReal:=by rfl
      rw[FormalMultilinearSeries.ofScalars_norm,wG,JE (a k),bl];exact a3
     rwa [QJ v] at bF
    ·have bv:|y|<r:=by
      have aX:‖y‖ₑ<wA r:=by simpa[enorm_eq_nnnorm] using hy
      rw[<- ofReal_norm,wG] at aX;exact(wO b).mp aX
     have bx:Summable (λk=>c k*y ^ k) :=Summable.of_norm_bounded u.2 λk=>by rw[wG,ag,JE (a k),aD];exact Z4 (Jr (JF y) bv.le k) (a k)
     simpa[g,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,JV] using bx.hasSum
   exact hp.analyticOnNhd t (by rw[Metric.mem_eball,edist_zero_right,<-ofReal_norm,wG,JD q.1];exact(wO b).mpr q.2)
  have l:AnalyticOnNhd ℝ f (xM 0 R_target):=λt q =>
   A t q.1.le q.2.le
  have a5:∃ᶠ t in 𝓝[≠] (min (ε/2) (R_target/2)),g t=f t:=by
   set t0:=min (ε/2) (R_target/2);have L:0<t0:=lt_min (by linarith) (by linarith);have n:t0<ε:=Jc (min_le_left _ _) (by linarith);refine Filter.Eventually.frequently ?_;filter_upwards [JR (J5 L n)] with t q;exact(o t (by rw[JD q.1];exact q.2)).tsum_eq
  have e:ZR g f (xM 0 R_target) :=
   (d.mono (Set.Ioo_subset_Ioo_right ba.le)).eqOn_of_preconnected_of_frequently_eq
    l ah
    ⟨lt_min (by linarith) (by linarith),Jc (min_le_right _ _) (by linarith)⟩ a5
  have bV:=(d R_target ⟨N,ba⟩).continuousAt;have bW:=(A R_target N.le Jk).continuousAt;exact tendsto_nhds_unique
   ((bV.tendsto.mono_left JR).congr' (by filter_upwards [Ioo_mem_nhdsLT N] with t q;exact e q))
   (bW.tendsto.mono_left JR)
 exact bh ▸ aU
end RC05.Pringsheim
open scoped BigOperators ENNReal NNReal
namespace RC05.SitePressure
open RC05.vk
section Bilinear
variable {V E:Type*} [Finite V] [DecidableEq V] [DecidableEq E]
private noncomputable def ql (G:vk V E) (q:ℝ) (z:E->ℝ) (e f:E)
 (c a:Bool):ℝ:=by
 classical
 let b:E->ℝ:=λg=>if g=e\/g=f then 1 else z g;exact ∑ A∈(aP (G.O.erase e |>.erase f)),
  G.w q b (if c then (if a then insert e (insert f A) else insert e A)
   else (if a then insert f A else A))
private def qU (G:vk V E) (q:ℝ) (z:E->ℝ) (e f:E):Prop :=
 ql G q z e f false false*ql G q z e f true true <=ql G q z e f true false*ql G q z e f false true
omit [DecidableEq V] in
omit [DecidableEq V] in
lemma jf (G:vk V E) (q:ℝ) (z:E->ℝ)
 (N:0<q) (S:q<1) (hz:∀g∈G.O,0<=z g)
 (e f:E) (aV:e≠f) (hne:G.x e≠G.y e)
 (r:(G.x e=G.x f/\G.y e=G.y f)\/(G.x e=G.y f/\G.y e=G.x f)) :
 qU G q z e f:=by
 classical
 have l:ql G q z e f true false=ql G q z e f false true /\ql G q z e f true true=ql G q z e f true false:=by
  have k:∀A:ZW E,G.vn (insert e (insert f A))=G.vn (insert e A) /\G.vn (insert f A)=G.vn (insert e A):=by
   intro A;have M:G.s (insert e (insert f A))=G.s (insert e A):=by
    ext x y;simp only[s,vX];constructor
    ·rintro⟨j,g,o,d⟩
     rcases o with rfl | rfl | t
     ·exact⟨j,g,wn rfl,d⟩
     ·refine⟨j,e,wn rfl,?_⟩
      rcases r with⟨n,m⟩ | ⟨n,m⟩
      ·exact d.imp (λ⟨a,b⟩=>⟨n.trans a,m.trans b⟩) (λ⟨a,b⟩=>⟨n.trans a,m.trans b⟩)
      ·exact d.elim (λ⟨a,b⟩=>wm ⟨n.trans b,m.trans a⟩) (λ⟨a,b⟩=>wn ⟨n.trans b,m.trans a⟩)
     ·exact⟨j,g,wm t,d⟩
    ·rintro⟨j,g,o,d⟩
     rcases o with rfl | t
     ·exact⟨j,g,wn rfl,d⟩
     ·exact⟨j,g,wm (wm t),d⟩
   have L:G.s (insert f A)=G.s (insert e A):=by
    ext x y;simp only[s,vX];constructor
    ·rintro⟨j,g,o,d⟩
     rcases o with rfl | t
     ·refine⟨j,e,wn rfl,?_⟩
      rcases r with⟨n,m⟩ | ⟨n,m⟩
      ·exact d.imp (λ⟨a,b⟩=>⟨n.trans a,m.trans b⟩) (λ⟨a,b⟩=>⟨n.trans a,m.trans b⟩)
      ·exact d.elim (λ⟨a,b⟩=>wm ⟨n.trans b,m.trans a⟩) (λ⟨a,b⟩=>wn ⟨n.trans b,m.trans a⟩)
     ·exact⟨j,g,wm t,d⟩
    ·rintro⟨j,g,o,d⟩
     rcases o with rfl | t
     ·refine⟨j,f,wn rfl,?_⟩
      rcases r with⟨n,m⟩ | ⟨n,m⟩
      ·exact d.imp (λ⟨a,b⟩=>⟨n.symm.trans a,m.symm.trans b⟩) (λ⟨a,b⟩=>⟨n.symm.trans a,m.symm.trans b⟩)
      ·exact d.elim (λ⟨a,b⟩=>wm ⟨m.symm.trans b,n.symm.trans a⟩) (λ⟨a,b⟩=>wn ⟨m.symm.trans b,n.symm.trans a⟩)
     ·exact⟨j,g,wm t,d⟩
   exact⟨by simp[vn,M],by simp[vn,L]⟩
  constructor
  ·unfold ql;refine vy rfl λA C=>?_
   have i:=vx.mp C;have v:e∉A:=λh=>(vC.mp (vC.mp (i h)).2).1 rfl;have u:f∉A:=λh=>(vC.mp (i h)).1 rfl;simp only[Z9,wE,Ja];unfold w;rw[(k A).2,vQ v,vQ u];simp
  ·unfold ql;refine vy rfl λA C=>?_
   have i:=vx.mp C;have v:e∉A:=λh=>(vC.mp (vC.mp (i h)).2).1 rfl;have u:f∉A:=λh=>(vC.mp (i h)).1 rfl;simp only[Z9,wE,Ja];unfold w;rw[(k A).1,vQ (by simp[aV,v]),vQ u,vQ v];simp
 unfold qU;rw[l.2,l.1];have W:ql G q z e f false false<=ql G q z e f false true:=by
  unfold ql;refine wg λA C=>?_;have i:=vx.mp C;have u:f∉A:=λh=>(vC.mp (i h)).1 rfl;have v:e∉A:=λh=>(vC.mp (vC.mp (i h)).2).1 rfl;simp only[wE,Ja,Z9];unfold w;rw[vQ u];simp only[Jv,Z9,JA];have p:0<=∏ g∈A,(if g=e\/g=f then (1:ℝ) else z g) :=
   v8 λg t=>by
    split_ifs
    ·norm_num
    ·exact hz g (vL (vL (i t)))
  refine Z5 ?_ p;have R:G.vn (insert f A)<=G.vn A:=by
   let π:(aN (G.s A))->(aN (G.s (insert f A))) :=
    xn (λx=>(aO (G.s (insert f A))) x)
     (λx y j=>ZS.eq.mpr (G.J (xd f A) j))
   have B:xl π:=λc=>by induction c using ZS.ind with | _ x =>exact⟨(aO (G.s A)) x,rfl⟩
   unfold vn
   have:ZY (aN (G.s A)):=wM _
   have:ZY (aN (G.s (insert f A))):=wM _
   rw[wu,wu];exact Q3 π B
  exact pow_le_pow_of_le_one N.le S.le R
 have P:0<=ql G q z e f false true:=by
  unfold ql;refine kO λA C=>?_;have i:=vx.mp C;simp only[wE,Ja,Z9];unfold w;refine Z2 (JC N.le _) (v8 λg t=>?_);split_ifs
  ·norm_num
  ·rcases vX.mp t with rfl | aU
   ·exfalso;simp at *
   ·exact hz g (vL (vL (i aU)))
 exact Z5 W P
omit [DecidableEq V] in
lemma zp (G:vk V E) (q:ℝ) (z:E->ℝ)
 (e f:E) (d:e≠f) (a:G.x e=G.y e) :
 qU G q z e f:=by
 classical
 have j:ql G q z e f true false=ql G q z e f false false:=by
  unfold ql;refine vy rfl λA g=>?_;have b:e∉A:=λh=>(vC.mp (vC.mp (vx.mp g h)).2).1 rfl;simp only[Z9,wE,Ja];unfold w;rw[G.vq a A,vQ b];simp
 have i:ql G q z e f true true=ql G q z e f false true:=by
  unfold ql;refine vy rfl λA g=>?_;have c:=vx.mp g;have b:e∉A:=λh=>(vC.mp (vC.mp (c h)).2).1 rfl;simp only[Z9,wE,Ja];unfold w;rw[G.vq a (insert f A),vQ (by simp[d,b])];simp
 unfold qU;rw[j,i]
lemma zn (G:vk V E) (q:ℝ) (z:E->ℝ)
 (P:0<q) (hz:∀g∈G.O,0<=z g)
 (e f:E) (he:e∈G.O) (_hf:f∈G.O) (N:e≠f)
 (c:G.x f≠G.y f)
 (hR:qU G q z e f) :
 (G.K f c).vm q z (λA=>e∈A)<=(G.D f).vm q z (λA=>e∈A):=by
 classical
 set C:=ql G q z e f false false;set m:=ql G q z e f true false;set B:=ql G q z e f false true;set l:=ql G q z e f true true;have hz_nn:∀b1 b2,0<=ql G q z e f b1 b2:=by
  intro b1 b2;unfold ql;refine kO λA v=>?_;have a:=vx.mp v;unfold w;refine Z2 (JC P.le _) (v8 λg i=>?_);by_cases aU:g=e\/g=f
  ·simp[aU]
  ·simp only[aU,Ja]
   have aX:g∈A:=by
    cases b1<;>cases b2<;>simp_all
   exact hz g (vL (vL (a aX)))
 have p:e∈(G.D f).O:=vC.mpr ⟨N,he⟩;have r:e∈(G.K f c).O:=vC.mpr ⟨N,he⟩;have t:(G.D f).Z q z (λA=>e∈A)=z e*m:=by
  unfold Z;rw[vE,qq (G.D f).O p];have o:(G.D f).O.erase e=(G.O.erase e).erase f:=by
   simp[D,kv]
  rw[o];dsimp only[m,ql];rw[vK];refine vy rfl λA v=>?_;have a:=vx.mp v;have b:e∉A:=λh=>(vC.mp (vC.mp (a h)).2).1 rfl;have d:f∉A:=λh=>(vC.mp (a h)).1 rfl;simp only[b,vZ,Ja,Z9,JZ,wE];unfold w;have W:(G.D f).vn (insert e A)=G.vn (insert e A):=rfl;rw[W,vQ b,vQ b];simp only[aj,Z9,JA];have n:∏ g∈A,z g=∏ g∈A,(if g=e\/g=f then 1 else z g) :=vY rfl λg i=>by simp[show g≠e from λh=>b (h ▸ i),show g≠f from λh=>d (h ▸ i)]
  rw[n];ring
 have j:(G.D f).vl q z=C+z e*m:=by
  unfold vl Z;simp only[vT];rw[qq (G.D f).O p,vO];have o:(G.D f).O.erase e=(G.O.erase e).erase f:=by
   simp[D,kv]
  rw[o];congr 1
  ·rw[vy rfl λA _=>by rfl]
   dsimp only[C,ql];refine vy rfl λA v=>?_;have a:=vx.mp v;have b:e∉A:=λh=>(vC.mp (vC.mp (a h)).2).1 rfl;have d:f∉A:=λh=>(vC.mp (a h)).1 rfl;simp only[wE,Ja];unfold w;have W:(G.D f).vn A=G.vn A:=rfl;rw[W];congr 1;refine vY rfl λg i=>?_;simp[show g≠e from λh=>b (h ▸ i),show g≠f from λh=>d (h ▸ i)]
  ·dsimp only[m,ql];rw[vK];refine vy rfl λA v=>?_
   have a:=vx.mp v;have b:e∉A:=λh=>(vC.mp (vC.mp (a h)).2).1 rfl;have d:f∉A:=λh=>(vC.mp (a h)).1 rfl;simp only[Z9,wE,Ja];unfold w;have W:(G.D f).vn (insert e A)=G.vn (insert e A):=rfl;rw[W,vQ b,vQ b];simp only[aj,Z9,JA];have n:∏ g∈A,z g=∏ g∈A,(if g=e\/g=f then 1 else z g) :=vY rfl λg i=>by simp[show g≠e from λh=>b (h ▸ i),show g≠f from λh=>d (h ▸ i)]
   rw[n];ring
 have u:(G.K f c).Z q z (λA=>e∈A)=z e*l:=by
  unfold Z;rw[vE,qq (G.K f c).O r];have o:(G.K f c).O.erase e=(G.O.erase e).erase f:=by
   simp[K,I,kv]
  rw[o];dsimp only[l,ql];rw[vK];refine vy rfl λA v=>?_;have a:=vx.mp v;have b:e∉A:=λh=>(vC.mp (vC.mp (a h)).2).1 rfl;have d:f∉A:=λh=>(vC.mp (a h)).1 rfl;simp only[b,vZ,Ja,Z9,JZ];unfold w;have W:(G.K f c).vn (insert e A)=G.vn (insert f (insert e A)) :=G.vo f c (insert e A)
  have S:insert f (insert e A)=insert e (insert f A):=kM f e A;rw[W,S,vQ b,vQ (by simp[N,b]),vQ d];simp only[aj,Jv,Z9,JA];have n:∏ g∈A,z g=∏ g∈A,(if g=e\/g=f then 1 else z g) :=vY rfl λg i=>by simp[show g≠e from λh=>b (h ▸ i),show g≠f from λh=>d (h ▸ i)]
  rw[n];ring
 have k:(G.K f c).vl q z=B+z e*l:=by
  unfold vl Z;simp only[vT];rw[qq (G.K f c).O r,vO];have o:(G.K f c).O.erase e=(G.O.erase e).erase f:=by
   simp[K,I,kv]
  rw[o];congr 1
  ·dsimp only[B,ql];refine vy rfl λA v=>?_
   have a:=vx.mp v;have b:e∉A:=λh=>(vC.mp (vC.mp (a h)).2).1 rfl;have d:f∉A:=λh=>(vC.mp (a h)).1 rfl;simp only[wE,Ja,Z9];unfold w;rw[G.vo f c A,vQ d];simp only[Jv,Z9,JA];congr 1;refine vY rfl λg i=>?_;simp[show g≠e from λh=>b (h ▸ i),show g≠f from λh=>d (h ▸ i)]
  ·dsimp only[l,ql];rw[vK];refine vy rfl λA v=>?_
   have a:=vx.mp v;have b:e∉A:=λh=>(vC.mp (vC.mp (a h)).2).1 rfl;have d:f∉A:=λh=>(vC.mp (a h)).1 rfl;simp only[Z9];unfold w;rw[G.vo f c (insert e A),kM f e A,vQ b,vQ (by simp[N,b]),vQ d]
   simp only[aj,Jv,Z9,JA];have n:∏ g∈A,z g=∏ g∈A,(if g=e\/g=f then 1 else z g) :=vY rfl λg i=>by simp[show g≠e from λh=>b (h ▸ i),show g≠f from λh=>d (h ▸ i)]
   rw[n];ring
 have L:0<(G.D f).vl q z:=(G.D f).Q q z P (λg i=>hz g (vL i));have M:0<(G.K f c).vl q z :=(G.K f c).Q q z P (λg i=>hz g (vL i))
 unfold vm;rw[u,k,t,j,Jo (k ▸ M) (j ▸ L)];have R:z e*m*(B+z e*l)-z e*l*(C+z e*m) =z e*(m*B-C*l):=by ring
 have aW:0<=z e:=hz e he;have aZ:0<=m*B-C*l:=Z7.mpr hR;linarith only [R,Z2 aW aZ]
end Bilinear
section PressureSeries
variable {V:Type*} [Fintype V] [DecidableEq V]
lemma jj (H:ZX V) [DecidableRel H.Adj]
 (u:ℝ) (v:Sym2 V->ℝ) {k:ℕ} (τ:Fin k->V) (j:w8 τ) :
 FL H u v τ wq=jV H u v (Finset.univ.image τ):=by
 classical
 have a6:x4 τ (wq:ZW (Fin k)):=λa _ b _ h=>j h;rw[jH H u v τ wq a6];set T:=Finset.univ.image τ;let ET:=H.edgeFinset.filter (λe=>∀i∈e,i∈T)
 let c:Fin k×Fin k->Sym2 V:=λe=>s(τ e.1,τ e.2)
 have a7:∀(g:Sym2 V->ℝ),∏ e∈qx H τ wq,g (c e)=∏ f∈ET,g f:=by
  intro g;refine ZP (λe _=>c e) ?_ ?_ ?_ (λ_ _=>rfl)
  ·intro⟨a,b⟩ t
   rcases vw.mp t with⟨_,_,m⟩;exact vw.mpr ⟨H.mem_edgeFinset.mpr m,λi hi=>by
    rcases xA.mp hi with rfl | rfl
    ·exact vB τ (vF a)
    ·exact vB τ (vF b)⟩
  ·intro⟨a1,b1⟩ S ⟨a2,b2⟩ R r
   have o:a1<b1:=(vw.mp S).2.1;have E:a2<b2:=(vw.mp R).2.1;rcases xg.mp r with⟨C,L⟩ | ⟨C,L⟩
   ·exact xx (j C) (j L)
   ·have aZ:a1=b2:=j C;have aY:b1=a2:=j L;rw[aZ,aY] at o;exact(lt_asymm o E).elim
  ·intro f hf
   rcases vw.mp hf with⟨bj,aV⟩;induction f using QX with | _ x y =>
   have z:H.Adj x y:=H.mem_edgeFinset.mp bj;rcases vH.mp (aV x (xF x y)) with⟨a,_,rfl⟩;rcases vH.mp (aV y (Qo (τ a) y)) with⟨b,_,rfl⟩;have t:a≠b:=λh=>H.ne_of_adj z (Z6 τ h);rcases aF t with bf | bh
   ·exact⟨(a,b),vw.mpr ⟨vA.mpr ⟨vF _,vF _⟩,bf,z⟩,rfl⟩
   ·exact⟨(b,a),vw.mpr ⟨vA.mpr ⟨vF _,vF _⟩,bh,z.symm⟩,xH⟩
 unfold jV;congr 1
 ·exact a7 (λf=>1+v f)
 ·refine kg (λA _=>A.image c) ?_ ?_ ?_ ?_
  ·intro A hA
   refine vx.mpr λf hf=>?_;rcases vH.mp hf with⟨⟨a,b⟩,t,rfl⟩;rcases vw.mp (vx.mp hA t) with⟨_,_,m⟩;exact vw.mpr ⟨H.mem_edgeFinset.mpr m,λi hi=>by
    rcases xA.mp hi with rfl | rfl
    ·exact vB τ (vF a)
    ·exact vB τ (vF b)⟩
  ·intro A1 S A2 R r
   have bv:=vx.mp S;have bu:=vx.mp R;have l:x4 c (qx H τ wq):=by
    intro⟨a1,b1⟩ bn ⟨a2,b2⟩ bm hp;have o:a1<b1:=(vw.mp bn).2.1;have E:a2<b2:=(vw.mp bm).2.1;rcases xg.mp hp with⟨C,L⟩ | ⟨C,L⟩
    ·exact xx (j C) (j L)
    ·have aZ:a1=b2:=j C;have aY:b1=a2:=j L;rw[aZ,aY] at o;exact(lt_asymm o E).elim
   ext e;constructor
   ·intro aX
    have:c e∈A2.image c:=r ▸ vB c aX
    rcases vH.mp this with⟨e',aW,be⟩;rwa [<- l (bv aX) (bu aW) be.symm] at aW
   ·intro aW
    have:c e∈A1.image c:=r.symm ▸ vB c aW
    rcases vH.mp this with⟨e',aX,be⟩;rwa [<- l (bu aW) (bv aX) be.symm] at aX
  ·intro B hB
   have bE:=vx.mp hB;let A:=(qx H τ wq).filter (λe=>c e∈B);refine⟨A,vx.mpr (vI _ _),?_⟩;ext f;simp only[vH,A,vw];constructor
   ·rintro⟨e,⟨_,bB⟩,rfl⟩;exact bB
   ·intro bk
    rcases vw.mp (bE bk) with⟨bj,aV⟩;induction f using QX with | _ x y =>
    have z:H.Adj x y:=H.mem_edgeFinset.mp bj;rcases vH.mp (aV x (xF x y)) with⟨a,_,rfl⟩;rcases vH.mp (aV y (Qo (τ a) y)) with⟨b,_,rfl⟩;have t:a≠b:=λh=>H.ne_of_adj z (Z6 τ h);rcases aF t with bf | bh
    ·exact⟨(a,b),⟨vw.mpr ⟨vA.mpr ⟨vF _,vF _⟩,bf,z⟩,bk⟩,rfl⟩
    ·exact⟨(b,a),⟨vw.mpr ⟨vA.mpr ⟨vF _,vF _⟩,bh,z.symm⟩,by simpa[c,xH] using bk⟩,xH⟩
  ·intro A hA
   have bt:=vx.mp hA;have l:x4 c A:=by
    intro⟨a1,b1⟩ bn ⟨a2,b2⟩ bm hp;have o:a1<b1:=(vw.mp (bt bn)).2.1;have E:a2<b2:=(vw.mp (bt bm)).2.1;rcases xg.mp hp with⟨C,L⟩ | ⟨C,L⟩
    ·exact xx (j C) (j L)
    ·have aZ:a1=b2:=j C;have aY:b1=a2:=j L;rw[aZ,aY] at o;exact(lt_asymm o E).elim
   have P:∏ e∈A,v (c e)=∏ f∈A.image c,v f :=(xW l).symm
   rw[P];congr 2;let G:=ZT ((A.image c):Set (Sym2 V))
   have n:∀a b:Fin k,(qe k A).Y A a b ↔ G.Reachable (τ a) (τ b):=by
    intro a b;constructor
    ·intro hr;obtain⟨p⟩:=hr
     induction p with
     | nil=>exact ZU.refl _
     | @cons a b _ m _ ih =>
      rcases m with⟨t,⟨p1,p2⟩,a5,a8⟩;have q:G.Adj (τ a) (τ b):=by
       refine⟨kF.mpr ?_,λh=>t (j h)⟩;have r:s(τ a,τ b)=c (p1,p2):=by
        dsimp[qe,c] at a8 ⊢;rcases a8 with⟨S,R⟩ | ⟨S,R⟩
        ·rw[<- S,<-R]
        ·rw[<- S,<-R,xH]
       exact r ▸ vB c a5
      exact(aR q).trans ih
    ·intro hr
     have bg:∀x y:V,G.Reachable x y ->∀a b:Fin k,τ a=x->τ b=y->(qe k A).Y A a b:=by
      intro x y z;obtain⟨p⟩:=z;induction p with
      | nil=>intro a b C L;rw[j (C.trans L.symm)];exact ZU.refl _
      | @cons x y _ m _ ih =>
       intro a b C L;rcases vH.mp (kF.mp m.1) with⟨⟨p1,p2⟩,a5,M⟩;have N:x≠y:=m.2;rcases xg.mp M with⟨S,R⟩ | ⟨S,R⟩
       ·have bD:a=p1:=j (C.trans S.symm)
        have W:τ p2=y:=R;have q:((qe k A).s A).Adj a p2 :=⟨λh=>N (by rw[<- C,<-W,h]),(p1,p2),a5,wn ⟨bD.symm,rfl⟩⟩
        exact(aR q).trans (ih p2 b W L)
       ·have bC:a=p2:=j (C.trans R.symm)
        have W:τ p1=y:=S;have q:((qe k A).s A).Adj a p1 :=⟨λh=>N (by rw[<- C,<-W,h]),(p1,p2),a5,wm ⟨rfl,bC.symm⟩⟩
        exact(aR q).trans (ih p1 b W L)
     exact bg (τ a) (τ b) hr a b rfl rfl
   have aU:∀x y:V,G.Reachable x y->x∉T->x=y:=by
    intro x y hr br;obtain⟨p⟩:=hr;cases p with
    | nil=>rfl
    | @cons x y _ m _ =>
     rcases vH.mp (kF.mp m.1) with⟨⟨p1,p2⟩,_,M⟩;rcases xg.mp M with⟨S,_⟩ | ⟨_,R⟩
     ·exact(br (S ▸ vB τ (vF p1))).elim
     ·exact(br (R ▸ vB τ (vF p2))).elim
   let ψ:(aN ((qe k A).s A)) ⊕ {x:V // x∉T}->(aN G) :=
    Sum.elim
     (xn (λa=>(aO G) (τ a))
      (λa b t=>ZS.eq.mpr ((n a b).mp t)))
     (λx=>(aO G) x.1)
   have blψ:wH ψ:=by
    constructor
    ·intro c1 c2 r;cases c1 with
     | inl c1=>cases c2 with
      | inl c2 =>
       congr 1;induction c1 using ZS.ind with | _ a =>
       induction c2 using ZS.ind with | _ b =>
       exact ZS.eq.mpr
        ((n a b).mpr (ZS.eq.mp r))
      | inr x2 =>
       induction c1 using ZS.ind with | _ a =>
       have:=aU x2.1 (τ a) (ZS.eq.mp r).symm x2.2
       exact(x2.2 (this ▸ vB τ (vF a))).elim
     | inr x1=>cases c2 with
      | inl c2 =>
       induction c2 using ZS.ind with | _ b =>
       have:=aU x1.1 (τ b) (ZS.eq.mp r) x1.2
       exact(x1.2 (this ▸ vB τ (vF b))).elim
      | inr x2 =>
       congr 1;apply wo;exact aU x1.1 x2.1 (ZS.eq.mp r) x1.2
    ·intro d;induction d using ZS.ind with | _ x =>
     by_cases hx:x∈T
     ·rcases vH.mp hx with⟨a,_,rfl⟩
      exact⟨Sum.inl ((aO ((qe k A).s A)) a),rfl⟩
     ·exact⟨Sum.inr ⟨x,hx⟩,rfl⟩
   have hc:w3 (aN G) =w3 (aN ((qe k A).s A))+(wl V-T.card):=by
    rw[<- wP (wD ψ blψ)]
    let:ZY (aN ((qe k A).s A)):=wM _
    rw[wu,wu,xh,wC,wV]
   unfold qN vn;have bd:k-(wq:ZW (Fin k)).card=0:=by simp
   rw[bd,Zq,hc,Qi]
lemma jC (H:ZX V) [DecidableRel H.Adj]
 (u:ℝ) (v:Sym2 V->ℝ) (y:V->ℝ) (k:ℕ) :
 zN H u v y k =
  (k.factorial:ℝ) *∑ T∈(wq:ZW V).powersetCard k,jV H u v T*∏ i∈T,y i:=by
 classical
 unfold zN;rw[<- xu wq (λ τ:Fin k->V=>w8 τ)];have l:∑ τ∈Finset.univ.filter (λ τ:Fin k->V=>¬ w8 τ),FL H u v τ wq*∏ i:Fin k,y (τ i)=0 :=
  vU λ τ hτ=>by
   have o:¬ x4 τ (wq:ZW (Fin k)):=λh =>
    (vw.mp hτ).2 (λa b e=>h (vF a) (vF b) e)
   rw[zh H u v τ wq o,Vu]
 rw[l,Vs];rw[<- w4 (s:=Finset.univ.filter (λ τ:Fin k->V=>w8 τ))
  (t:=(wq:ZW V).powersetCard k) (g:=λ τ=>Finset.univ.image τ)
  (λ τ hτ=>kr.mpr ⟨xe _,by rw[k4 _ (vw.mp hτ).2,k7]⟩)]
 rw[vK];refine vy rfl λT A=>?_;have j:T.card=k:=(kr.mp A).2;have f:∑ τ∈(Finset.univ.filter (λ τ:Fin k->V=>w8 τ)).filter
  (λ τ=>Finset.univ.image τ=T),
  FL H u v τ wq*∏ i:Fin k,y (τ i) =
  (((Finset.univ.filter (λ τ:Fin k->V=>w8 τ)).filter
   (λ τ=>Finset.univ.image τ=T)).card:ℝ) *
   (jV H u v T*∏ i∈T,y i):=by
  rw[<- nsmul_eq_mul,<-k3];refine vy rfl λ τ hτ=>?_;rcases vw.mp hτ with⟨hτinj,hτim⟩;have c:=(vw.mp hτinj).2;rw[jj H u v τ c,hτim];congr 1;rw[<- hτim,xW (λa _ b _ h=>c h)]
 rw[f];congr 1;have d:((Finset.univ.filter (λ τ:Fin k->V=>w8 τ)).filter
  (λ τ=>Finset.univ.image τ=T)).card=k.factorial:=by
  let m:Fin k ≃ T:=(Ze (by simp[j])).symm
  have n:((Finset.univ.filter (λ τ:Fin k->V=>w8 τ)).filter
   (λ τ=>Finset.univ.image τ=T)).card=wl (ZE (Fin k)):=by
   refine kQ (λ τ hτ=>by
    have c:w8 τ:=(vw.mp (vw.mp hτ).1).2;have p:Finset.univ.image τ=T:=(vw.mp hτ).2;exact wD (λi=>m.symm ⟨τ i,by rw[<- p];exact vB τ (vF i)⟩) (by
     refine(QF _).mpr ⟨λa b e=>?_,rfl⟩
     have:=m.symm.injective e
     exact c (Z6 wp this))) ?_ ?_ ?_
   ·intro _ _;exact vF _
   ·intro τ1 h1 τ2 h2 q
    funext i
    have:=Z6 (λ σ:ZE (Fin k)=>(m (σ i)).1) q
    simpa using this
   ·intro σ _
    refine⟨λi=>(m (σ i)).1,vw.mpr ⟨vw.mpr ⟨vF _,λa b e=>σ.injective (m.injective (wo e))⟩,?_⟩,?_⟩
    ·ext x;simp only[vH,vF,Jg]
     exact⟨λ⟨i,z⟩=>z ▸ (m (σ i)).2,λr=>⟨σ.symm (m.symm ⟨x,r⟩),by simp⟩⟩
    ·ext i;simp
  rw[n,ZH,xw]
 exact_mod_cast d
lemma z9 (H:ZX V) [DecidableRel H.Adj]
 (u:ℝ) (v:Sym2 V->ℝ) (d:∀e,0<=v e) (x:V->ℝ) (t:ℝ) :
 qk H u v (λi=>t*x i) =
  ∑ k∈xb (wl V+1),(zN H u v (λi=>qm H v i*x i) k/k.factorial)*t ^ k:=by
 classical
 let y:V->ℝ:=λi=>qm H v i*x i;rw[jn H u v d];rw[<- w4 (s:=(aP (wq:ZW V)))
  (t:=xb (wl V+1)) (g:=ZB)
  (λT _=>ku.mpr (QY (kt T)))]
 refine vy rfl λk _=>?_;rw[jC H u v y k];have c:(k.factorial:ℝ)≠0:=Qw.mpr (xL k);rw[mul_div_cancel_left₀ _ c,kb];refine vy (by ext T;simp[kr]) λT f=>?_;have b:T.card=k:=(kr.mp f).2;have a:∏ i∈T,(qm H v i*(t*x i))=(∏ i∈T,y i)*t ^ k:=by
  calc ∏ i∈T,(qm H v i*(t*x i))
   = ∏ i∈T,(y i*t):=vY rfl λi _=>by dsimp[y];ring
   _=(∏ i∈T,y i)*∏ _i∈T,t:=v6
   _=(∏ i∈T,y i)*t ^ k:=by rw[kk,b]
 rw[a];ring
lemma zV (H:ZX V) [DecidableRel H.Adj]
 (u:ℝ) (a8:0<u) (a7:u<1) (v:Sym2 V->ℝ) (hv:∀e,0<=v e)
 (x:V->ℝ) (S:∀i,0<=x i) (bg:∀i,x i<=1) :
 let y:=λi=>qm H v i*x i;HasSum (λk:ℕ=>if k=0 then (0:ℝ) else (-zz H u v y k)/k.factorial)
  (-Qj (qk H u v x)):=by
 intro y;let f:ℝ->ℝ:=λt=>qk H u v (λi=>t*x i)
 let g:ℝ->ℝ:=λt=>-Qj (f t)
 let c:ℕ->ℝ:=λk=>if k=0 then 0 else (-zz H u v y k)/k.factorial
 have R:∀i,0<=y i:=λi =>
  Z2 (v8 λe _=>Ve.mpr (by linarith [hv e])) (S i)
 have a5:∀k,0<=c k:=λk=>by
  dsimp only[c];split_ifs with hk
  ·exact Jk
  ·exact Jm (neg_nonneg.mpr (j4 H u a8 a7 v hv y R k (xS hk)))
    (wQ _)
 have E:∀t:ℝ,f t=∑ k∈xb (wl V+1),(zN H u v y k/k.factorial)*t ^ k :=λt=>z9 H u v hv x t
 have M:∀t:ℝ,0<=t->t<=1->0<f t:=λt aV aU =>
  jB H u a8 a7 v hv (λi=>t*x i) (λi=>Z2 aV (S i))
   (λi=>(JJ aU (bg i) (S i) Jb).trans (by norm_num))
 have l:∀t:ℝ,AnalyticAt ℝ f t:=λt=>by
  have:f=λt=>∑ k∈xb (wl V+1),(zN H u v y k/k.factorial)*t ^ k :=funext E
  rw[this];refine Finset.analyticAt_fun_sum _ λk _=>analyticAt_const.mul ((analyticAt_id (𝕜:=ℝ) (z:=t)).pow k)
 have o:∀t:ℝ,0<=t->t<=1->AnalyticAt ℝ g t:=λt aV aU =>
  ((analyticAt_log (M t aV aU)).comp (l t)).neg
 have bd:f 0=1:=by simpa[f] using jS H u v hv
 have bp:g 0=0:=by simp[g,bd]
 have A:∀k:ℕ,iteratedDeriv k f 0=zN H u v y k:=by
  intro k
  have:f=λt=>∑ j∈xb (wl V+1),(zN H u v y j/j.factorial)*t ^ j :=funext E
  rw[this,iteratedDeriv_fun_sum (λj _=>contDiff_const.mul (contDiff_id.pow j) |>.contDiffAt)];by_cases hk:k<=wl V
  ·rw[kX k (λj _ bc=>by
    rw[iteratedDeriv_const_mul _ (contDiff_id.pow j |>.contDiffAt),iteratedDeriv_pow];by_cases bl:j<k
    ·simp[wI.mpr bl]
    ·have:0<j-k:=by omega
     simp[aJ this.ne']) (λh=>(h (ku.mpr (QY hk))).elim)]
   rw[iteratedDeriv_const_mul _ (contDiff_id.pow k |>.contDiffAt),iteratedDeriv_pow];simp[xV,xL]
  ·push Not at hk
   have bt:zN H u v y k=0:=by
    unfold zN;refine vU λ τ _=>?_;have bk:¬ x4 τ (wq:ZW (Fin k)):=λh=>by
     have:=Q6 τ (λa b bs=>h (vF a) (vF b) bs)
     rw[xw] at this;omega
    rw[zh H u v τ wq bk,Vu]
   rw[bt];refine vU λj hj=>?_;have bc:j<k:=by have:=ku.mp hj;omega
   rw[iteratedDeriv_const_mul _ (contDiff_id.pow j |>.contDiffAt),iteratedDeriv_pow];simp[wI.mpr bc]
 have bo:∀k:ℕ,1<=k->iteratedDeriv k g 0=-zz H u v y k:=by
  intro k;induction k using xr with
  | h k ih =>
   intro hk1;obtain⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0);have q:∀ᶠ t in nhds (0:ℝ),0<f t :=(l 0).continuousAt.eventually (lt_mem_nhds (bd.symm ▸ zero_lt_one))
   have bb:deriv f =ᶠ[nhds (0:ℝ)] λt=>-(deriv g t*f t):=by
    filter_upwards [q] with t ht;have bq:HasDerivAt f (deriv f t) t:=(l t).differentiableAt.hasDerivAt;have bn:HasDerivAt g (-(deriv f t/f t)) t:=by
     exact(bq.log ht.ne').neg
    rw[bn.deriv];field_simp[ht.ne']
   have C:iteratedDeriv (m+1) f 0 =
    -∑ r∈xb (m+1),(m.choose r:ℝ) *iteratedDeriv (r+1) g 0*iteratedDeriv (m-r) f 0:=by
    rw[iteratedDeriv_succ',bb.iteratedDeriv_eq m,iteratedDeriv_fun_neg];congr 1;have P:ContDiffAt ℝ m (deriv g) 0:=by
     have aZ:ContDiffAt ℝ ((m:ℕ)+1:ℕ) g 0 :=(o 0 Jk Jb).contDiffAt (n:=((m+1:ℕ):WithTop ℕ∞))
     have a3:ContDiffAt ℝ (m:ℕ) (fderiv ℝ g) 0:=by
      obtain⟨f',⟨u,hu,br⟩,be⟩:=contDiffAt_succ_iff_hasFDerivAt.mp (by simpa using aZ);exact be.congr_of_eventuallyEq (Filter.eventually_of_mem hu λy hy=>(br y hy).fderiv)
     exact(ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).contDiff.contDiffAt.comp 0 a3
    have a4:ContDiffAt ℝ m f 0:=(l 0).contDiffAt (n:=(m:WithTop ℕ∞));change iteratedDeriv m (deriv g*f) 0=_;rw[iteratedDeriv_mul P a4];refine vy rfl λr _=>?_;rw[<- iteratedDeriv_succ']
   rw[A (m+1),vg H u v y m] at C;have d:∑ r∈xb (m+1),(m.choose r:ℝ) *(-iteratedDeriv (r+1) g 0)*zN H u v y (m-r) =
    ∑ r∈xb (m+1),(m.choose r:ℝ) *zz H u v y (r+1)*zN H u v y (m-r):=by
    calc _=-∑ r∈xb (m+1),(m.choose r:ℝ) *iteratedDeriv (r+1) g 0*iteratedDeriv (m-r) f 0:=by rw[<- kN];refine vy rfl λr _=>by rw[A (m-r)];ring
     _=_:=C.symm
   rw[QG,QG] at d;have W:∑ r∈xb m,(m.choose r:ℝ) *(-iteratedDeriv (r+1) g 0)*zN H u v y (m-r) =
    ∑ r∈xb m,(m.choose r:ℝ) *zz H u v y (r+1)*zN H u v y (m-r) :=
    vy rfl λr hr=>by
     have aW:r+1< m+1:=Nat.succ_lt_succ (ku.mp hr);rw[ih (r+1) aW (by omega)];ring
   rw[W,Nat.choose_self,QW,vd] at d;have G:=add_left_cancel d;simp only[Nat.cast_one,JA,Jz] at G;linarith
 have L:∃ ε>0,∀t,|t|<ε->HasSum (λk=>c k*t ^ k) (g t):=by
  obtain⟨p,rp,hp⟩:=o 0 Jk Jb;obtain⟨ε,hε,hε_lt⟩:∃ ε:ℝ,0<ε/\wA ε<rp:=by
   by_cases B:rp=⊤
   ·exact⟨1,by norm_num,by simp[B]⟩
   ·have ba:=QV hp.r_pos.ne' B
    refine⟨rp.toReal/2,by linarith,?_⟩
    calc wA (rp.toReal/2)
     < wA rp.toReal:=(wO ba).mpr (by linarith)
     _=rp:=xZ B
  refine⟨ε,hε,λt ht=>?_⟩;have bh:‖t‖ₑ<rp :=lt_trans (by simpa[<- ofReal_norm,wG] using wO hε |>.mpr ht) hε_lt
  have bm:=hp.hasSum (y:=t) (by simpa[Metric.mem_eball,edist_zero_right] using bh);have N:∀k:ℕ,p k (λ_=>t)=c k*t ^ k:=by
   intro k;have aX:p k (λ_=>t)=t ^ k*p k (λ_=>1):=by
    simp[smul_eq_mul,kk]
   rw[aX,RC05.Pringsheim.hasFPowerSeriesOnBall_coeff_eq
    (hp.mono (xI.mpr hε) hε_lt.le) hε k]
   dsimp only[c];split_ifs with hk
   ·subst hk;simp[bp]
   ·rw[bo k (xS hk)];ring
  simpa[JZ] using bm.congr_fun (λk=>(N k).symm)
 have a9:=RC05.Pringsheim.pringsheim_nonneg (f:=g) (c:=c) (R_target:=1)
  zero_lt_one a5 L o
 simpa[c,g,f] using a9
end PressureSeries
lemma zU {α β:Type*} [ZV α] [ZV β]
 (U:ZW α) (T:ZW β) (π:α->β) (r:∀a∈U,π a∈T) (f:α->ℝ)
 (g:ZW β->ℝ) :
 ∑ A∈(aP U),(∏ a∈A,f a)*g (A.image π) =∑ S∈(aP T),(∏ b∈S,((∏ a∈U.filter (λa=>π a=b),(1+f a))-1))*g S:=by
 classical
 rw[<- w4 (s:=(aP U)) (t:=(aP T))
  (g:=λA=>A.image π)
  (λA V=>vx.mpr λb c=>by rcases vH.mp c with⟨a,e,rfl⟩;exact r a (vx.mp V e))]
 refine vy rfl λS hS=>?_;have hST:S⊆T:=vx.mp hS;have o:∑ A∈(aP U).filter (λA=>A.image π=S),(∏ a∈A,f a)*g (A.image π) =(∑ A∈(aP U).filter (λA=>A.image π=S),∏ a∈A,f a)*g S:=by rw[kb];refine vy rfl λA V=>by rw[(vw.mp V).2]
 rw[o];congr 1;let k:β->ZW α:=λb=>U.filter (λa=>π a=b)
 let d:β->ZW (ZW α):=λb=>(aP (k b)).erase ∅
 have L:∀b∈S,(∏ a∈k b,(1+f a))-1=∑ B∈d b,∏ a∈B,f a:=by
  intro b _;have C:∏ a∈k b,(1+f a)=∑ B∈(aP (k b)),∏ a∈B,f a:=by
   simpa[JW] using km (s:=k b) (f:=f)
  rw[C,<-v7 (aP (k b)) _ (vV (k b))];simp[d]
 rw[vY rfl L,Q7];symm;refine kg (λp _=>(aS S).biUnion (λb=>p b.1 b.2)) ?_ ?_ ?_ ?_
 ·intro p C
  have m:∀b (c:b∈S),p b c∈d b:=λb c=>w7.mp C b c;refine vw.mpr ⟨vx.mpr λa z=>?_,?_⟩
  ·rcases wL.mp z with⟨⟨b,c⟩,_,aV⟩
   exact(vw.mp (vx.mp (vC.mp (m b c)).2 aV)).1
  ·ext b;simp only[vH,wL,kc,Jg,Subtype.exists]
   constructor
   ·rintro⟨a,⟨b',l,P⟩,rfl⟩
    have hπ:=(vw.mp (vx.mp (vC.mp (m b' l)).2 P)).2;rwa [hπ]
   ·intro c
    have q:(aQ (p b c)):=v0.mpr (vC.mp (m b c)).1;obtain⟨a,z⟩:=q;exact⟨a,⟨b,c,z⟩,(vw.mp (vx.mp (vC.mp (m b c)).2 z)).2⟩
 ·intro p1 aU p2 W M
  have G:∀b (c:b∈S),p1 b c∈d b:=λb c=>w7.mp aU b c;have E:∀b (c:b∈S),p2 b c∈d b:=λb c=>w7.mp W b c;funext b c;ext a;constructor
  ·intro j
   have hπ:π a=b:=(vw.mp (vx.mp (vC.mp (G b c)).2 j)).2
   have:a∈(aS S).biUnion (λx=>p2 x.1 x.2) :=M ▸ wL.mpr ⟨⟨b,c⟩,kc _ _,j⟩
   rcases wL.mp this with⟨⟨b',l⟩,_,i⟩;have hπ':π a=b':=(vw.mp (vx.mp (vC.mp (E b' l)).2 i)).2;have v:b'=b:=hπ'.symm.trans hπ;subst v;exact i
  ·intro i
   have hπ:π a=b:=(vw.mp (vx.mp (vC.mp (E b c)).2 i)).2
   have:a∈(aS S).biUnion (λx=>p1 x.1 x.2) :=M.symm ▸ wL.mpr ⟨⟨b,c⟩,kc _ _,i⟩
   rcases wL.mp this with⟨⟨b',l⟩,_,j⟩;have hπ':π a=b':=(vw.mp (vx.mp (vC.mp (G b' l)).2 j)).2;have v:b'=b:=hπ'.symm.trans hπ;subst v;exact j
 ·intro A V
  rcases vw.mp V with⟨R,n⟩;have aW:=vx.mp R;let p:∀b,b∈S->ZW α:=λb _=>A.filter (λa=>π a=b);refine⟨p,w7.mpr λb c=>?_,?_⟩
  ·refine vC.mpr ⟨?_,vx.mpr λa z=>?_⟩
   ·intro N
    have:b∈A.image π:=n.symm ▸ c
    rcases vH.mp this with⟨a,e,hπ⟩
    have:a∈p b c:=vw.mpr ⟨e,hπ⟩
    simp[N] at this
   ·rcases vw.mp z with⟨e,hπ⟩
    exact vw.mpr ⟨aW e,hπ⟩
  ·ext a;simp only[wL,kc,Jg,p,vw,Subtype.exists]
   constructor
   ·rintro⟨_,_,e,_⟩;exact e
   ·intro e;exact⟨π a,n ▸ vB π e,e,rfl⟩
 ·intro p C
  have hm:∀b (c:b∈S),p b c∈d b:=λb c=>w7.mp C b c;have u:QK ((aS S):Set {x // x∈S}) (λb=>p b.1 b.2):=by
   intro⟨b1,h1⟩ _ ⟨b2,h2⟩ _ q;refine vM.mpr λa j i=>?_;have hπ1:=(vw.mp (vx.mp (vC.mp (hm b1 h1)).2 j)).2;have hπ2:=(vw.mp (vx.mp (vC.mp (hm b2 h2)).2 i)).2;exact q (wo (hπ1.symm.trans hπ2))
  rw[QQ u]
lemma z3 {α β:Type*} [ZV α] [ZV β]
 (U:ZW α) (T:ZW β) (π:α->β) (o:∀a∈U,π a∈T) (f:α->ℝ) (q:ℝ) :
 ∑ A∈(aP U),q ^ (T.filter (λb=>∀a∈A,π a≠b)).card*∏ a∈A,f a =∏ b∈T,((∏ a∈U.filter (λa=>π a=b),(1+f a))-(1-q)):=by
 classical
 let c:β->ZW α:=λb=>U.filter (λa=>π a=b)
 have G:∀b∈T,(∏ a∈c b,(1+f a))-(1-q) =∑ B∈(aP (c b)),(if B=∅ then q else 1)*∏ a∈B,f a:=by
  intro b _;have m:∏ a∈c b,(1+f a)=∑ B∈(aP (c b)),∏ a∈B,f a:=by
   simpa[JW] using km (s:=c b) (f:=f)
  rw[m,<-v7 (aP (c b)) _ (vV (c b)),<- v7 (aP (c b)) _ (vV (c b))]
  simp only[kn,Z9,Jz];have n:∑ B∈(aP (c b)).erase ∅,(if B=∅ then q else 1)*∏ a∈B,f a =∑ B∈(aP (c b)).erase ∅,∏ a∈B,f a :=vy rfl λB hB=>by simp[(vC.mp hB).1]
  rw[n];ring
 rw[vY rfl G,Q7];symm;refine kg (λp _=>(aS T).biUnion (λb=>p b.1 b.2)) ?_ ?_ ?_ ?_
 ·intro p m
  refine vx.mpr λa v=>?_;rcases wL.mp v with⟨⟨b,j⟩,_,W⟩;exact(vw.mp (vx.mp (w7.mp m b j) W)).1
 ·intro p1 C p2 z k
  funext b j;ext a;constructor
  ·intro e
   have hπ:=(vw.mp (vx.mp (w7.mp C b j) e)).2
   have:a∈(aS T).biUnion (λx=>p2 x.1 x.2) :=k ▸ wL.mpr ⟨⟨b,j⟩,kc _ _,e⟩
   rcases wL.mp this with⟨⟨b',i⟩,_,d⟩;have hπ':=(vw.mp (vx.mp (w7.mp z b' i) d)).2;have g:b'=b:=hπ'.symm.trans hπ;subst g;exact d
  ·intro d
   have hπ:=(vw.mp (vx.mp (w7.mp z b j) d)).2
   have:a∈(aS T).biUnion (λx=>p1 x.1 x.2) :=k.symm ▸ wL.mpr ⟨⟨b,j⟩,kc _ _,d⟩
   rcases wL.mp this with⟨⟨b',i⟩,_,e⟩;have hπ':=(vw.mp (vx.mp (w7.mp C b' i) e)).2;have g:b'=b:=hπ'.symm.trans hπ;subst g;exact e
 ·intro A hA
  have N:=vx.mp hA;let p:∀b,b∈T->ZW α:=λb _=>A.filter (λa=>π a=b);refine⟨p,w7.mpr λb _ =>
   vx.mpr (xa _ N),?_⟩
  ext a;simp only[wL,kc,Jg,p,vw,Subtype.exists];exact⟨λ⟨_,_,l,_⟩=>l,λl=>⟨π a,o a (N l),l,rfl⟩⟩
 ·intro p m
  have r:QK ((aS T):Set {x // x∈T}) (λb=>p b.1 b.2):=by
   intro⟨b1,h1⟩ _ ⟨b2,h2⟩ _ R;refine vM.mpr λa e d=>?_;have hπ1:=(vw.mp (vx.mp (w7.mp m b1 h1) e)).2;have hπ2:=(vw.mp (vx.mp (w7.mp m b2 h2) d)).2;exact R (wo (hπ1.symm.trans hπ2))
  rw[v6,QQ r];congr 1;rw[Qd,kk,ky,Jz];have t:((aS T).filter (λb=>p b.1 b.2=∅)).card =(T.filter (λb=>∀a∈(aS T).biUnion (λx=>p x.1 x.2),π a≠b)).card:=by
   refine kQ (λb _=>b.1) ?_ ?_ ?_
   ·intro⟨b,j⟩ S
    have L:p b j=∅:=(vw.mp S).2;refine vw.mpr ⟨j,λa v hπ=>?_⟩;rcases wL.mp v with⟨⟨b',i⟩,_,M⟩;have hπ':=(vw.mp (vx.mp (w7.mp m b' i) M)).2;have g:b'=b:=hπ'.symm.trans hπ;subst g;simp[L] at M
   ·intro⟨b1,_⟩ _ ⟨b2,_⟩ _ k;exact wo k
   ·intro b j
    rcases vw.mp j with⟨u,P⟩;refine⟨⟨b,u⟩,vw.mpr ⟨kc _ _,?_⟩,rfl⟩;ext a;simp only[ks,aw];intro v;have hπ:=(vw.mp (vx.mp (w7.mp m b u) v)).2;exact P a (wL.mpr ⟨⟨b,u⟩,kc _ _,v⟩) hπ
  rw[t]
section HubRayleigh
variable {V E:Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
omit [DecidableEq V] in
lemma zu (G:vk V E) (q:ℝ) (z:E->ℝ)
 {e f:E} (L:e∈G.O) (C:f∈G.O) (j:e≠f) (ve vf:ℝ) :
 let b:E->ℝ:=λg=>if g=e then ve else if g=f then vf else z g;G.vl q b =ql G q z e f false false +ve*ql G q z e f true false +vf*ql G q z e f false true +ve*vf*ql G q z e f true true:=by
 classical
 intro b;have t:f∈G.O.erase e:=vC.mpr ⟨j.symm,C⟩;let i:E->ℝ:=λg=>if g=e\/g=f then 1 else z g
 have a:∀A∈(aP (G.O.erase e |>.erase f)),∏ g∈A,b g=∏ g∈A,i g:=λA c =>
  vY rfl λg B=>by
   have l:=vx.mp c B;have u:g≠f:=(vC.mp l).1;have v:g≠e:=(vC.mp (vC.mp l).2).1;simp[b,i,v,u]
 unfold vl Z ql;simp only[vT];rw[qq G.O L,vO,qq (G.O.erase e) t,qq (G.O.erase e) t,vO,vO]
 simp only[vK];have R:∀A∈(aP (G.O.erase e |>.erase f)),G.w q b A=G.w q i A:=λA c=>by unfold w;rw[a A c]
 have P:∀A∈(aP (G.O.erase e |>.erase f)),G.w q b (insert f A)=vf*G.w q i (insert f A):=λA c=>by
  have d:f∉A:=λh=>(vC.mp (vx.mp c h)).1 rfl;unfold w;rw[vQ d,vQ d,a A c];simp[b,i,j.symm];ring
 have N:∀A∈(aP (G.O.erase e |>.erase f)),G.w q b (insert e A)=ve*G.w q i (insert e A):=λA c=>by
  have k:e∉A:=λh=>(vC.mp (vC.mp (vx.mp c h)).2).1 rfl;unfold w;rw[vQ k,vQ k,a A c];simp[b,i];ring
 have M:∀A∈(aP (G.O.erase e |>.erase f)),G.w q b (insert e (insert f A))=ve*vf*G.w q i (insert e (insert f A)):=λA c=>by
  have d:f∉A:=λh=>(vC.mp (vx.mp c h)).1 rfl;have k:e∉A:=λh=>(vC.mp (vC.mp (vx.mp c h)).2).1 rfl;have m:e∉insert f A:=by simp[j,k]
  unfold w;rw[vQ m,vQ d,vQ m,vQ d,a A c]
  simp[b,i,j.symm];ring
 have r:=vy rfl R;have p:=vy rfl P;have o:=vy rfl N;have n:=vy rfl M;simp only[wE,Ja,Z9];change(∑ x∈(aP (G.O.erase e |>.erase f)),G.w q b x +∑ x∈(aP (G.O.erase e |>.erase f)),G.w q b (insert f x)) +
  (∑ x∈(aP (G.O.erase e |>.erase f)),G.w q b (insert e x) +∑ x∈(aP (G.O.erase e |>.erase f)),G.w q b (insert e (insert f x)))=_
 rw[r,p,o,n];simp only[<- vK];ring
set_option maxHeartbeats 400000 in
lemma jD (G:vk V E) (q:ℝ) (z:E->ℝ)
 (hq0:0<q) (hz:∀g∈G.O,0<=z g) (o:V) :
 let W:={w:V // w≠o}
 let H:ZX W:=⊤
 let m:=G.O.filter (λg=>G.x g=G.y g)
 let l:=G.O.filter (λg=>G.x g≠G.y g/\(G.x g=o\/G.y g=o))
 let C:=G.O.filter (λg=>G.x g≠G.y g/\G.x g≠o/\G.y g≠o)
 let k:{g // g∈C}->Sym2 W:=λg =>
  let h:=(vw.mp g.2).2;s(⟨G.x g.1,h.2.1⟩,⟨G.y g.1,h.2.2⟩)
 let a8:Sym2 W->ℝ:=λe =>
  (∏ g∈(aS C).filter (λg=>k g=e),(1+z g.1))-1
 let i:{g // g∈l}->W:=λg =>
  let h:=(vw.mp g.2).2
  if u:G.x g.1=o then ⟨G.y g.1,λht=>h.1 (u.trans ht.symm)⟩
  else ⟨G.x g.1,u⟩
 let x:W->ℝ:=λw =>
  (∏ g∈(aS l).filter (λg=>i g=w),(1+z g.1))⁻¹
 G.vl q z =q*(∏ g∈m,(1+z g))*(∏ e∈H.edgeFinset,(1+a8 e)) *(∏ g∈l,(1+z g))*qk H (1-q) a8 x:=by
 classical
 intro W H m l C k a8 i x;have bd:∀g∈G.O,0<1+z g:=λg M=>by linarith [hz g M]
 have a3:G.O=m∪(C∪l):=by
  ext g;simp only[vG,m,C,l,vw];by_cases hl:G.x g=G.y g
  ·simp[hl]
  ·by_cases hs:G.x g=o<;>by_cases ht:G.y g=o<;>(simp[hl,hs,ht];try tauto)
 have bz:Disjoint m C:=wZ.mpr λ_ _ u N=>N.1 u;have bx:Disjoint m l:=wZ.mpr λ_ _ u N=>N.1 u;have a5:Disjoint C l:=wZ.mpr λ_ _ u N =>
  N.2.elim u.2.1 u.2.2
 have bb:G.vl q z =(∏ g∈m,(1+z g)) *∑ A∈(aP (C∪l)),q ^ G.vn A*∏ g∈A,z g:=by
  unfold vl Z;simp only[vT];have bp:∏ g∈m,(1+z g)=∑ L∈(aP m),∏ g∈L,z g:=by
   simpa[JW] using km (s:=m) (f:=z)
  rw[bp,ki,<-sum_product'];symm;refine kg (λp _=>p.1∪p.2) ?_ ?_ ?_ ?_
  ·intro⟨L,A⟩ hp
   exact vx.mpr (by
    rw[a3];exact ww (vx.mp (vA.mp hp).1)
     (vx.mp (vA.mp hp).2))
  ·intro⟨L1,A1⟩ u ⟨L2,A2⟩ N a7
   have cd:=vx.mp (vA.mp u).1;have ch:=vx.mp (vA.mp u).2;have cc:=vx.mp (vA.mp N).1;have cg:=vx.mp (vA.mp N).2;have hd:=v9.mpr ⟨bz,bx⟩;apply xx
   ·ext g;have:=wW.mp a7 g;simp only[vG] at this
    exact⟨λh=>(this.mp (wn h)).elim id (λh'=>(vM.mp hd (cd h) (cg h')).elim),λh=>(this.mpr (wn h)).elim id (λh'=>(vM.mp hd (cc h) (ch h')).elim)⟩
   ·ext g;have:=wW.mp a7 g;simp only[vG] at this
    exact⟨λh=>(this.mp (wm h)).elim (λh'=>(vM.mp hd (cc h') (ch h)).elim) id,λh=>(this.mpr (wm h)).elim (λh'=>(vM.mp hd (cd h') (cg h)).elim) id⟩
  ·intro S hS
   have b9:=vx.mp hS;let L:=S.filter (λg=>G.x g=G.y g)
   let A:=S.filter (λg=>G.x g≠G.y g);refine⟨(L,A),vA.mpr ⟨vx.mpr (xa _ b9),
    vx.mpr λg M=>by
     rcases vw.mp M with⟨bu,ct⟩;rcases vG.mp (a3 ▸ b9 bu) with hl | bI
     ·exact(ct (vw.mp hl).2).elim
     ·exact bI⟩,?_⟩
   ext g;simp only[vG,L,A,vw];tauto
  ·intro⟨L,A⟩ hp
   have cb:=vx.mp (vA.mp hp).1;have cB:=vx.mp (vA.mp hp).2;have hd:=v9.mpr ⟨bz,bx⟩;have cp:G.s (L∪A)=G.s A:=by
    ext a b;simp only[s,vG];constructor
    ·rintro⟨aV,g,cu | bO,r⟩
     ·have bZ:=(vw.mp (cb cu)).2
      rcases r with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      ·exact(aV bZ).elim
      ·exact(aV bZ.symm).elim
     ·exact⟨aV,g,bO,r⟩
    ·rintro⟨aV,g,bO,r⟩;exact⟨aV,g,wm bO,r⟩
   unfold w vn;rw[cp,v4 (hd.mono cb cB)];ring
 have be:∑ A∈(aP (C∪l)),q ^ G.vn A*∏ g∈A,z g =
  ∑ AH∈(aP (aS C)),(∏ g∈AH,z g.1) *
   ∑ Ao∈(aP (aS l)),q ^ G.vn (AH.image wp∪Ao.image wp) *∏ g∈Ao,z g.1:=by
  simp_rw[vK];rw[<- sum_product'];symm;refine kg (λp _=>p.1.image wp∪p.2.image wp) ?_ ?_ ?_ ?_
  ·intro⟨AH,Ao⟩ _
   refine vx.mpr (v3 ?_ ?_)
   ·intro g M;rcases vH.mp M with⟨⟨g',n⟩,_,rfl⟩
    exact vD _ n
   ·intro g M;rcases vH.mp M with⟨⟨g',n⟩,_,rfl⟩
    exact vP _ n
  ·intro⟨A1,B1⟩ _ ⟨A2,B2⟩ _ a7
   have hsub1:A1.image wp⊆C:=λg M=>by rcases vH.mp M with⟨⟨_,h⟩,_,rfl⟩;exact h
   have hsub2:A2.image wp⊆C:=λg M=>by rcases vH.mp M with⟨⟨_,h⟩,_,rfl⟩;exact h
   have hsubB1:B1.image wp⊆l:=λg M=>by rcases vH.mp M with⟨⟨_,h⟩,_,rfl⟩;exact h
   have hsubB2:B2.image wp⊆l:=λg M=>by rcases vH.mp M with⟨⟨_,h⟩,_,rfl⟩;exact h
   apply xx
   ·ext ⟨g,M⟩
    have:=wW.mp a7 g;simp only[vG,vH] at this
    constructor
    ·intro u
     rcases this.mp (wn ⟨⟨g,M⟩,u,rfl⟩) with⟨⟨g',_⟩,N,rfl⟩ | ⟨⟨g',n⟩,_,rfl⟩
     ·exact N
     ·exact(vM.mp a5 M n).elim
    ·intro N
     rcases this.mpr (wn ⟨⟨g,M⟩,N,rfl⟩) with⟨⟨g',_⟩,u,rfl⟩ | ⟨⟨g',n⟩,_,rfl⟩
     ·exact u
     ·exact(vM.mp a5 M n).elim
   ·ext ⟨g,M⟩
    have:=wW.mp a7 g;simp only[vG,vH] at this
    constructor
    ·intro u
     rcases this.mp (wm ⟨⟨g,M⟩,u,rfl⟩) with⟨⟨g',n⟩,_,rfl⟩ | ⟨⟨g',_⟩,N,rfl⟩
     ·exact(vM.mp a5 n M).elim
     ·exact N
    ·intro N
     rcases this.mpr (wm ⟨⟨g,M⟩,N,rfl⟩) with⟨⟨g',n⟩,_,rfl⟩ | ⟨⟨g',_⟩,u,rfl⟩
     ·exact(vM.mp a5 n M).elim
     ·exact u
  ·intro S hS
   have cz:=vx.mp hS;let AH:=(aS C).filter (λg=>g.1∈S)
   let Ao:=(aS l).filter (λg=>g.1∈S);refine⟨(AH,Ao),vA.mpr
    ⟨vx.mpr (vI _ _),vx.mpr (vI _ _)⟩,?_⟩
   ext g;simp only[vG,vH,AH,Ao,vw,kc,Jg,Subtype.exists]
   constructor
   ·rintro(⟨g',_,ca,rfl⟩ | ⟨g',_,ca,rfl⟩)<;>exact ca
   ·intro bu
    rcases vG.mp (cz bu) with hH | ho
    ·exact wn ⟨g,hH,bu,rfl⟩
    ·exact wm ⟨g,ho,bu,rfl⟩
  ·intro⟨AH,Ao⟩ _
   have cf:AH.image wp⊆C:=λg M=>by rcases vH.mp M with⟨⟨_,h⟩,_,rfl⟩;exact h
   have ce:Ao.image wp⊆l:=λg M=>by rcases vH.mp M with⟨⟨_,h⟩,_,rfl⟩;exact h
   rw[v4 (a5.mono cf ce),xW (λ_ _ _ _ h=>wo h),xW (λ_ _ _ _ h=>wo h)];ring
 have bE:∀AH:ZW {g // g∈C},
  ∑ Ao∈(aP (aS l)),q ^ G.vn (AH.image wp∪Ao.image wp) *∏ g∈Ao,z g.1 =
  q*(∏ g∈l,(1+z g)) *
   ∏ c∈Finset.univ.image (aO (ZT ((AH.image k):Set (Sym2 W)))),(1-(1-q)*∏ w∈Finset.univ.filter (λw =>(aO (ZT ((AH.image k):Set (Sym2 W)))) w=c),x w):=by
  intro AH;let j:ZX W:=ZT ((AH.image k):Set (Sym2 W))
  let aU:ZW (aN j):=Finset.univ.image (aO j)
  have B:∀w1 w2:W,j.Reachable w1 w2 ↔ G.Y (AH.image wp) w1.1 w2.1:=by
   intro w1 w2;constructor
   ·intro hr;obtain⟨p⟩:=hr
    induction p with
    | nil=>exact ZU.refl _
    | @cons a b _ aY _ ih =>
     rcases vH.mp (kF.mp aY.1) with⟨g,a4,bt⟩;have P:(G.s (AH.image wp)).Adj a.1 b.1:=by
      refine⟨λh=>aY.2 (wo h),g.1,vB _ a4,?_⟩;dsimp[k] at bt;rcases xg.mp bt with⟨u,N⟩ | ⟨u,N⟩
      ·exact wn ⟨Z6 wp u,Z6 wp N⟩
      ·exact wm ⟨Z6 wp u,Z6 wp N⟩
     exact(aR P).trans ih
   ·intro hr
    have bL:∀a b:V,(G.s (AH.image wp)).Walk a b ->∀ha:a≠o,∀hb:b≠o,j.Reachable ⟨a,ha⟩ ⟨b,hb⟩:=by
     intro a b p;induction p with
     | nil=>intro _ _;exact ZU.refl _
     | @cons a b _ aY _ ih =>
      intro ha hb;rcases aY with⟨aV,g,b5,r⟩;rcases vH.mp b5 with⟨⟨g',n⟩,a4,rfl⟩;have b6:=(vw.mp n).2;have ba:b≠o:=r.elim (λ⟨_,N⟩=>N ▸ b6.2.2) (λ⟨u,_⟩=>u ▸ b6.2.1);have bK:s(⟨a,ha⟩,⟨b,ba⟩)=k ⟨g',n⟩:=by
       dsimp[k];rcases r with⟨u,N⟩ | ⟨u,N⟩
       ·congr 1
        ·exact wo u.symm
        ·exact wo N.symm
       ·rw[xH];congr 1
        ·exact wo u.symm
        ·exact wo N.symm
      have P:j.Adj ⟨a,ha⟩ ⟨b,ba⟩ :=
       ⟨kF.mpr (bK ▸ vB k a4),λh=>aV (Z6 wp h)⟩
      exact(aR P).trans (ih ba hb)
    obtain⟨p⟩:=hr;exact bL w1.1 w2.1 p w1.2 w2.2
  have bh:∀Ao:ZW {g // g∈l},
   G.vn (AH.image wp∪Ao.image wp) =1+(aU.filter (λc=>∀g∈Ao,(aO j) (i g)≠c)).card:=by
   intro Ao;set bc:=AH.image wp∪Ao.image wp;let R:=aU.filter (λc=>∀g∈Ao,(aO j) (i g)≠c)
   let ψ:Unit ⊕ {c // c∈R}->(aN (G.s bc)) :=
    Sum.elim
     (λ_=>(aO (G.s bc)) o)
     (λ⟨c,_⟩=>(aO (G.s bc)) c.out.1)
   have a6:∀w:W,G.Y bc w.1 o ↔ (aO j) w∉R:=by
    intro w;constructor
    ·intro hr bY;obtain⟨p⟩:=hr
     have b4:∀a b:V,(G.s bc).Walk a b->b=o ->∀ha:a≠o,∃g∈Ao,(aO j) (i g)=(aO j) ⟨a,ha⟩:=by
      intro a b p;induction p with
      | nil=>intro hb ha;exact(ha hb).elim
      | @cons a b _ aY _ ih =>
       intro hb ha;rcases aY with⟨aV,g,bN,r⟩;rcases vG.mp bN with bw | br
       ·rcases vH.mp bw with⟨⟨g',n⟩,a4,rfl⟩
        have bv:=(vw.mp n).2;have ba:b≠o:=r.elim (λ⟨_,N⟩=>N ▸ bv.2.2) (λ⟨u,_⟩=>u ▸ bv.2.1);obtain⟨g0,bP,bs⟩:=ih hb ba;have bV:=(B ⟨a,ha⟩ ⟨b,ba⟩).mpr
         (ws ⟨aV,g',vB _ a4,r⟩)
        exact⟨g0,bP,bs.trans (ZS.eq.mpr bV).symm⟩
       ·rcases vH.mp br with⟨⟨g',n⟩,a9,rfl⟩
        have bm:=(vw.mp n).2;have bM:i ⟨g',n⟩=⟨a,ha⟩:=by
         dsimp[i];rcases r with⟨u,_⟩ | ⟨_,N⟩
         ·rw[dif_neg (by rw[u];exact ha)];exact wo u
         ·have cq:G.x g'=o:=bm.2.resolve_right (by rw[N];exact ha)
          rw[dif_pos cq];exact wo N
        exact⟨⟨g',n⟩,a9,by rw[bM]⟩
     obtain⟨g0,bP,bs⟩:=b4 w.1 o p rfl w.2;exact(vw.mp bY).2 g0 bP bs
    ·intro cs
     have cv:∃g∈Ao,(aO j) (i g)=(aO j) w:=by
      by_contra bX;push Not at bX;exact cs (vw.mpr ⟨vB _ (vF _),bX⟩)
     obtain⟨⟨g,M⟩,a9,bs⟩:=cv;have cm:=(B w (i ⟨g,M⟩)).mp (ZS.eq.mp bs.symm);have P:G.Y bc (i ⟨g,M⟩).1 o:=by
      have bm:=(vw.mp M).2;dsimp[i];split_ifs with hs
      ·have ht:G.y g≠o:=λht=>bm.1 (hs.trans ht.symm)
       exact ws ⟨ht,g,vP _ (vB _ a9),wm ⟨hs,rfl⟩⟩
      ·have ht:G.y g=o:=bm.2.resolve_left hs
       exact ws ⟨hs,g,vP _ (vB _ a9),wn ⟨rfl,ht⟩⟩
     exact(G.J vN cm).trans P
   have bg:∀w1 w2:W,(aO j) w1∈R ->(G.Y bc w1.1 w2.1 ↔ j.Reachable w1 w2):=by
    intro w1 w2 cn;constructor
    ·intro hr;obtain⟨p⟩:=hr
     have bG:∀a b:V,(G.s bc).Walk a b ->∀ha:a≠o,(aO j) ⟨a,ha⟩∈R ->∀hb:b≠o,j.Reachable ⟨a,ha⟩ ⟨b,hb⟩:=by
      intro a b p;induction p with
      | nil=>intro _ _ _;exact ZU.refl _
      | @cons a b _ aY _ ih =>
       intro ha b8 hb;rcases aY with⟨aV,g,bN,r⟩;rcases vG.mp bN with bw | br
       ·rcases vH.mp bw with⟨⟨g',n⟩,a4,rfl⟩
        have bv:=(vw.mp n).2;have ba:b≠o:=r.elim (λ⟨_,N⟩=>N ▸ bv.2.2) (λ⟨u,_⟩=>u ▸ bv.2.1);have P:=(B ⟨a,ha⟩ ⟨b,ba⟩).mpr
         (ws ⟨aV,g',vB _ a4,r⟩)
        exact P.trans (ih ba (by
       exact Eq.mp (Z6 (·∈_) (ZS.eq.mpr P)) b8) hb)
       ·rcases vH.mp br with⟨⟨g',n⟩,a9,rfl⟩
        have bm:=(vw.mp n).2;have bM:i ⟨g',n⟩=⟨a,ha⟩:=by
         dsimp[i];rcases r with⟨u,_⟩ | ⟨_,N⟩
         ·rw[dif_neg (by rw[u];exact ha)];exact wo u
         ·rw[dif_pos (bm.2.resolve_right (by rw[N];exact ha))];exact wo N
        exact((vw.mp b8).2 ⟨g',n⟩ a9 (by rw[bM])).elim
     exact bG w1.1 w2.1 p w1.2 cn w2.2
    ·intro hr;exact G.J vN ((B w1 w2).mp hr)
   have bRψ:wH ψ:=by
    constructor
    ·intro a b aV;cases a with
     | inl _=>cases b with
      | inl _=>rfl
      | inr c2 =>
       have cw:(aO j) c2.1.out∈R:=by
        have:=Q4 c2.1
        change(aO j) c2.1.out∈R;exact(show (aO j) c2.1.out=c2.1 from this).symm ▸ c2.2
       exact((a6 c2.1.out).mp (ZS.eq.mp aV).symm cw).elim
     | inr c1=>cases b with
      | inl _ =>
       have bQ:(aO j) c1.1.out∈R:=by
        have:=Q4 c1.1
        change(aO j) c1.1.out∈R;exact(show (aO j) c1.1.out=c1.1 from this).symm ▸ c1.2
       exact((a6 c1.1.out).mp (ZS.eq.mp aV) bQ).elim
      | inr c2 =>
       congr 1;apply wo;have bQ:(aO j) c1.1.out∈R:=by
        have:=Q4 c1.1
        change(aO j) c1.1.out∈R;exact(show (aO j) c1.1.out=c1.1 from this).symm ▸ c1.2
       have hr:=(bg c1.1.out c2.1.out bQ).mp (ZS.eq.mp aV);rw[<- c1.1.out_eq,<-c2.1.out_eq];exact ZS.eq.mpr hr
    ·intro d;induction d using ZS.ind with | _ v =>
     by_cases hv:v=o
     ·subst hv;exact⟨Sum.inl (),rfl⟩
     ·let c:=(aO j) ⟨v,hv⟩
      by_cases b7:c∈R
      ·refine⟨Sum.inr ⟨c,b7⟩,ZS.eq.mpr ?_⟩
       exact G.J vN
        ((B c.out ⟨v,hv⟩).mp (ZS.eq.mp c.out_eq))
      ·exact⟨Sum.inl (),ZS.eq.mpr ((a6 ⟨v,hv⟩).mpr b7).symm⟩
   unfold vn
   let:ZY (aN (G.s bc)):=wM _
   rw[<- wP (wD ψ bRψ),wu,xh,ZI,wV]
  calc ∑ Ao∈(aP (aS l)),q ^ G.vn (AH.image wp∪Ao.image wp)*∏ g∈Ao,z g.1
   = q*∑ Ao∈(aP (aS l)),q ^ (aU.filter (λc=>∀g∈Ao,(aO j) (i g)≠c)).card*∏ g∈Ao,z g.1:=by rw[vK];refine vy rfl λAo _=>?_;rw[bh Ao,Jy,ak];ring
   _=q*∏ c∈aU,((∏ g∈(aS l).filter (λg=>(aO j) (i g)=c),(1+z g.1))-(1-q)):=by
        congr 1;convert z3 (aS l) aU (λg=>(aO j) (i g))
         (λ_ _=>vB _ (vF _)) (λg=>z g.1) q
   _=q*(∏ g∈l,(1+z g)) *∏ c∈aU,(1-(1-q)*∏ w∈Finset.univ.filter (λw=>(aO j) w=c),x w):=by
        rw[JB];congr 1;have bj:∏ g∈l,(1+z g) =∏ c∈aU,∏ g∈(aS l).filter (λg=>(aO j) (i g)=c),(1+z g.1):=by
         rw[<- we l (λg=>1+z g)];rw[<- xB (s:=(aS l)) (t:=aU)
          (g:=λg=>(aO j) (i g))
          (λ_ _=>vB _ (vF _))]
        rw[bj,<-v6];refine vY rfl λc _=>?_;have bF:∏ w∈Finset.univ.filter (λw=>(aO j) w=c),x w =(∏ g∈(aS l).filter (λg=>(aO j) (i g)=c),(1+z g.1))⁻¹:=by
         dsimp only[x];rw[Qv];congr 1;symm;rw[<- xB
          (s:=(aS l).filter (λg=>(aO j) (i g)=c))
          (t:=Finset.univ.filter (λw=>(aO j) w=c))
          (g:=i)
          (λg M=>vw.mpr ⟨vF _,(vw.mp M).2⟩)]
         refine vY rfl λw hw=>?_;congr 1;ext g;simp only[vw];exact⟨λ⟨⟨ha,_⟩,a7⟩=>⟨ha,a7⟩,λ⟨ha,a7⟩=>⟨⟨ha,a7 ▸ (vw.mp hw).2⟩,a7⟩⟩
        have bD:0<∏ g∈(aS l).filter (λg=>(aO j) (i g)=c),(1+z g.1) :=kp λg _=>bd g.1 (vw.mp g.2).1
        rw[bF];field_simp[bD.ne']
 rw[bb,be];simp_rw[bE];have bq:∀g∈(aS C),k g∈H.edgeFinset:=λg _=>by
  have M:=(vw.mp g.2).2;refine H.mem_edgeFinset.mpr ?_;change(⟨G.x g.1,M.2.1⟩:W)≠⟨G.y g.1,M.2.2⟩;exact λh=>M.1 (Z6 wp h)
 have bJ:∑ AH∈(aP (aS C)),(∏ g∈AH,z g.1) *
  (q*(∏ g∈l,(1+z g)) *
   ∏ c∈Finset.univ.image (aO (ZT ((AH.image k):Set (Sym2 W)))),(1-(1-q)*∏ w∈Finset.univ.filter (λw =>(aO (ZT ((AH.image k):Set (Sym2 W)))) w=c),x w)) =
  q*(∏ g∈l,(1+z g)) *
   ∑ S∈(aP H.edgeFinset),(∏ e∈S,a8 e) *
    ∏ c∈Finset.univ.image (aO (ZT (S:Set (Sym2 W)))),(1-(1-q)*∏ w∈Finset.univ.filter (λw =>(aO (ZT (S:Set (Sym2 W)))) w=c),x w):=by
  have u:=zU (aS C) H.edgeFinset k bq (λg=>z g.1)
   (λS=>∏ c∈Finset.univ.image (aO (ZT (S:Set (Sym2 W)))),(1-(1-q)*∏ w∈Finset.univ.filter (λw =>(aO (ZT (S:Set (Sym2 W)))) w=c),x w))
  calc _=q*(∏ g∈l,(1+z g)) *
   ∑ AH∈(aP (aS C)),(∏ g∈AH,z g.1) *
    ∏ c∈Finset.univ.image (aO (ZT ((AH.image k):Set (Sym2 W)))),(1-(1-q)*∏ w∈Finset.univ.filter (λw =>(aO (ZT ((AH.image k):Set (Sym2 W)))) w=c),x w):=by rw[vK];refine vy rfl λ_ _=>by ring
   _=_:=by rw[u]
 rw[bJ];have bf:0<∏ e∈H.edgeFinset,(1+a8 e) :=
  kp λe _=>by
   dsimp only[a8];linarith [kp (s:=(aS C).filter (λg=>k g=e))
    (f:=λg=>1+z g.1) (λg _=>bd g.1 (vw.mp g.2).1)]
 unfold qk;field_simp[bf.ne']
lemma zQ (G:vk V E) (q:ℝ) (z:E->ℝ)
 (bA:0<q) (bM:q<1) (hz:∀g∈G.O,0<=z g)
 (e f:E) (he:e∈G.O) (hf:f∈G.O) (S:e≠f)
 (o:V) (bE:G.x e=o\/G.y e=o) (bD:G.x f=o\/G.y f=o) :
 qU G q z e f:=by
 classical
 by_cases aZ:G.x e=G.y e
 ·exact zp G q z e f S aZ
 by_cases a9:G.x f=G.y f
 ·have be:=zp G q z f e S.symm a9
  unfold qU at be ⊢;have aU:∀b1 b2,ql G q z f e b2 b1=ql G q z e f b1 b2:=by
   intro b1 b2;unfold ql;have bL:(G.O.erase f).erase e=(G.O.erase e).erase f:=kv;rw[bL];refine vy rfl λA _=>?_;have b4:(λg=>if g=f\/g=e then (1:ℝ) else z g) =(λg=>if g=e\/g=f then (1:ℝ) else z g):=by funext g;by_cases N:g=e<;>by_cases h2:g=f<;>simp[N,h2]
   rw[b4];cases b1<;>cases b2<;>simp[kM]
  rw[<- aU false false,<-aU true true,<-aU true false,<-aU false true];linarith [be]
 let W:={w:V // w≠o}
 let ie:W:=if h:G.x e=o then ⟨G.y e,λht=>aZ (h.trans ht.symm)⟩ else ⟨G.x e,h⟩
 let M:W:=if h:G.x f=o then ⟨G.y f,λht=>a9 (h.trans ht.symm)⟩ else ⟨G.x f,h⟩;by_cases b7:ie=M
 ·have bN:(G.x e=G.x f/\G.y e=G.y f)\/(G.x e=G.y f/\G.y e=G.x f):=by
   have B:=Z6 wp b7;dsimp only[ie,M] at B;rcases bE with aW | br<;>rcases bD with aV | bq
   ·simp[aW,aV] at B;exact wn ⟨aW.trans aV.symm,B⟩
   ·have aV:G.x f≠o:=λh=>a9 (h.trans bq.symm)
    simp[aW,aV] at B;exact wm ⟨aW.trans bq.symm,B⟩
   ·have aW:G.x e≠o:=λh=>aZ (h.trans br.symm)
    simp[aW,aV] at B;exact wm ⟨B,br.trans aV.symm⟩
   ·have aW:G.x e≠o:=λh=>aZ (h.trans br.symm)
    have aV:G.x f≠o:=λh=>a9 (h.trans bq.symm);simp[aW,aV] at B;exact wn ⟨B,br.trans bq.symm⟩
  exact jf G q z bA bM hz e f S aZ bN
 let L:ℝ->ℝ->E->ℝ:=λj d g=>if g=e then j else if g=f then d else z g
 have R:∀j d,0<=j->0<=d->∀g∈G.O,0<=L j d g:=by
  intro j d v u g hg;dsimp only[L];split_ifs<;>first | exact v | exact u | exact hz g hg
 let H:ZX W:=⊤
 let C:=G.O.filter (λg=>G.x g=G.y g)
 let p:=G.O.filter (λg=>G.x g≠G.y g/\(G.x g=o\/G.y g=o))
 let bb:=G.O.filter (λg=>G.x g≠G.y g/\G.x g≠o/\G.y g≠o)
 let P:{g // g∈bb}->Sym2 W:=λg =>
  let h:=(vw.mp g.2).2;s(⟨G.x g.1,h.2.1⟩,⟨G.y g.1,h.2.2⟩)
 let b:Sym2 W->ℝ:=λa =>
  (∏ g∈(aS bb).filter (λg=>P g=a),(1+z g.1))-1
 have n:∀a:Sym2 W,0<=b a:=λa=>by
  dsimp only[b];have bu:1<=∏ g∈(aS bb).filter (λg=>P g=a),(1+z g.1) :=xf λg _=>by linarith [hz g.1 (vw.mp g.2).1]
  linarith
 let l:{g // g∈p}->W:=λg =>
  let h:=(vw.mp g.2).2
  if N:G.x g.1=o then ⟨G.y g.1,λht=>h.1 (N.trans ht.symm)⟩ else ⟨G.x g.1,N⟩
 let m:ℝ->ℝ->W->ℝ:=λj d w =>
  (∏ g∈(aS p).filter (λg=>l g=w),(1+L j d g.1))⁻¹
 have a4:e∈p:=vw.mpr ⟨he,aZ,bE⟩;have a3:f∈p:=vw.mpr ⟨hf,a9,bD⟩;have t:∀j d,0<=j->0<=d->∀w:W,0<=m j d w/\m j d w<=1:=by
  intro j d v u w;have bu:1<=∏ g∈(aS p).filter (λg=>l g=w),(1+L j d g.1) :=xf λg _=>by linarith [R j d v u g.1 (vw.mp g.2).1]
  exact⟨Ve.mpr (by linarith),inv_le_one_of_one_le₀ bu⟩
 have bp:∀j d,0<=j->0<=d->∀w:W,m j d w=m 0 0 w*(if w=ie then (1+j)⁻¹ else 1)*(if w=M then (1+d)⁻¹ else 1):=by
  intro j d v u w;have bT:∀g∈(aS p).filter (λg=>l g=w),1+L j d g.1=(1+L 0 0 g.1)*(if g.1=e then 1+j else 1)*(if g.1=f then 1+d else 1):=by
   intro g _;dsimp only[L];by_cases N:g.1=e
   ·subst N;simp[S]
   ·by_cases h2:g.1=f
    ·subst h2;simp[N]
    ·simp[N,h2]
  dsimp only[m];rw[vY rfl bT,v6,v6,mul_inv,mul_inv]
  have bP:∏ g∈(aS p).filter (λg=>l g=w),(if g.1=e then 1+j else 1) =if w=ie then 1+j else 1:=by
   rw[Qd,kk,ky,Jz];have bh:l ⟨e,a4⟩=ie:=rfl;by_cases hw:w=ie
   ·subst hw
    have aY:((aS p).filter (λg=>l g=ie)).filter (λg=>g.1=e)={⟨e,a4⟩}:=by
     ext ⟨g,hg⟩;simp only[vw,kc,Jg,vW,Subtype.mk.injEq];exact⟨Qx,λh=>by subst h;exact⟨bh,rfl⟩⟩
    rw[aY];simp
   ·have bn:((aS p).filter (λg=>l g=w)).filter (λg=>g.1=e)=∅:=by
     ext ⟨g,hg⟩;simp only[vw,kc,Jg,ks,aw];rintro⟨N,rfl⟩;exact hw (N.symm.trans bh)
    rw[bn];simp[hw]
  have bO:∏ g∈(aS p).filter (λg=>l g=w),(if g.1=f then 1+d else 1) =if w=M then 1+d else 1:=by
   rw[Qd,kk,ky,Jz];have bg:l ⟨f,a3⟩=M:=rfl;by_cases hw:w=M
   ·subst hw
    have aY:((aS p).filter (λg=>l g=M)).filter (λg=>g.1=f)={⟨f,a3⟩}:=by
     ext ⟨g,hg⟩;simp only[vw,kc,Jg,vW,Subtype.mk.injEq];exact⟨Qx,λh=>by subst h;exact⟨bg,rfl⟩⟩
    rw[aY];simp
   ·have bn:((aS p).filter (λg=>l g=w)).filter (λg=>g.1=f)=∅:=by
     ext ⟨g,hg⟩;simp only[vw,kc,Jg,ks,aw];rintro⟨N,rfl⟩;exact hw (N.symm.trans bg)
    rw[bn];simp[hw]
  rw[bP,bO];split_ifs<;>simp
 have bx:0<1-q:=JU.mpr bM;have bw:1-q<1:=by linarith
 let hs:=λ(j d:ℝ) (v:0<=j) (u:0<=d) =>
  zV H (1-q) bx bw b n (m j d)
   (λw=>(t j d v u w).1) (λw=>(t j d v u w).2)
 have cc:=hs 0 0 Jk Jk;have ca:=hs 1 0 Jb Jk;have cb:=hs 0 1 Jk Jb;have b9:=hs 1 1 Jb Jb;have bF:=((ca.add cb).sub b9).sub cc;have bQ:(-Qj (qk H (1-q) b (m 1 0))+-Qj (qk H (1-q) b (m 0 1))
  - -Qj (qk H (1-q) b (m 1 1)) - -Qj (qk H (1-q) b (m 0 0)))<=0:=by
  refine bF.nonpos λk=>?_;split_ifs with hk
  ·ring_nf;exact Jk
  ·have b6:1<=k:=xS hk
   have bz:-zz H (1-q) b (λi=>qm H b i*m 1 0 i) k +-zz H (1-q) b (λi=>qm H b i*m 0 1 i) k -
    -zz H (1-q) b (λi=>qm H b i*m 1 1 i) k -
    -zz H (1-q) b (λi=>qm H b i*m 0 0 i) k =
    ∑ τ:Fin k->W,cL H (1-q) b τ wq *(∏ i:Fin k,qm H b (τ i)*m 0 0 (τ i)) *
     ((1-(1/2:ℝ) ^ (Finset.univ.filter (λi=>τ i=ie)).card) *(1-(1/2:ℝ) ^ (Finset.univ.filter (λi=>τ i=M)).card)):=by
    unfold zz;have a8:∀j d,0<=j->0<=d->∀ τ:Fin k->W,
     ∏ i:Fin k,qm H b (τ i)*m j d (τ i) =(∏ i:Fin k,qm H b (τ i)*m 0 0 (τ i)) *((1+j)⁻¹) ^ (Finset.univ.filter (λi=>τ i=ie)).card *((1+d)⁻¹) ^ (Finset.univ.filter (λi=>τ i=M)).card:=by
     intro j d v u τ;have N:∀i:Fin k,qm H b (τ i)*m j d (τ i) =(qm H b (τ i)*m 0 0 (τ i)) *(if τ i=ie then (1+j)⁻¹ else 1)*(if τ i=M then (1+d)⁻¹ else 1):=by intro i;rw[bp j d v u (τ i)];ring
     have a5:∀(a:W) (c:ℝ),(∏ i:Fin k,if τ i=a then c else (1:ℝ)) =c ^ (Finset.univ.filter (λi=>τ i=a)).card:=λa c=>by rw[Qd,kk,ky,Jz]
     simp_rw[N];rw[v6,v6,a5 ie,a5 M]
    simp_rw[<- kN,<-vO,<-kq];refine vy rfl λ τ _=>?_;rw[a8 1 0 Jb Jk τ,a8 0 1 Jk Jb τ,a8 1 1 Jb Jb τ,a8 0 0 Jk Jk τ]
    norm_num;ring
   have bf:(-zz H (1-q) b (λi=>qm H b i*m 1 0 i) k/k.factorial +-zz H (1-q) b (λi=>qm H b i*m 0 1 i) k/k.factorial -
    -zz H (1-q) b (λi=>qm H b i*m 1 1 i) k/k.factorial -
    -zz H (1-q) b (λi=>qm H b i*m 0 0 i) k/k.factorial) =
    (-zz H (1-q) b (λi=>qm H b i*m 1 0 i) k +-zz H (1-q) b (λi=>qm H b i*m 0 1 i) k -
     -zz H (1-q) b (λi=>qm H b i*m 1 1 i) k -
     -zz H (1-q) b (λi=>qm H b i*m 0 0 i) k)/k.factorial:=by ring
   rw[bf,bz];refine div_nonpos_of_nonpos_of_nonneg (Qn λ τ _=>?_) (wQ _);have bG:=jU H (1-q) bx bw b n τ wq ⟨⟨0,b6⟩,vF _⟩;have bl:0<=∏ i:Fin k,qm H b (τ i)*m 0 0 (τ i) :=
    v8 λi _=>Z2
     (v8 λa _=>Ve.mpr (by linarith [n a]))
     (t 0 0 Jk Jk (τ i)).1
   have bk:0<=1-(1/2:ℝ) ^ (Finset.univ.filter (λi=>τ i=ie)).card :=Z7.mpr (pow_le_one₀ (by norm_num) (by norm_num))
   have bj:0<=1-(1/2:ℝ) ^ (Finset.univ.filter (λi=>τ i=M)).card :=Z7.mpr (pow_le_one₀ (by norm_num) (by norm_num))
   exact JK (JK bG bl)
    (Z2 bk bj)
 have r:∀j d,0<=j->0<=d->0<qk H (1-q) b (m j d):=λj d v u =>
  jB H (1-q) bx bw b n (m j d)
   (λw=>(t j d v u w).1) (λw=>(t j d v u w).2)
 have bo:qk H (1-q) b (m 1 1)*qk H (1-q) b (m 0 0) <=qk H (1-q) b (m 1 0)*qk H (1-q) b (m 0 1):=by
  have bS:Qj (qk H (1-q) b (m 1 1)*qk H (1-q) b (m 0 0)) <=Qj (qk H (1-q) b (m 1 0)*qk H (1-q) b (m 0 1)):=by
   rw[Zt (r 1 1 Jb Jb).ne' (r 0 0 Jk Jk).ne',Zt (r 1 0 Jb Jk).ne' (r 0 1 Jk Jb).ne']
   linarith [bQ]
  exact(Real.log_le_log_iff
   (Jl (r 1 1 Jb Jb) (r 0 0 Jk Jk))
   (Jl (r 1 0 Jb Jk) (r 0 1 Jk Jb))).mp bS
 have a6:∀j d,0<=j->0<=d ->
  G.vl q (L j d) =q*(∏ g∈C,(1+z g))*(∏ a∈H.edgeFinset,(1+b a)) *(∏ g∈p,(1+L 0 0 g))*((1+j)*(1+d)) *qk H (1-q) b (m j d):=by
  intro j d v u;have bt:=jD G q (L j d) bA (R j d v u) o;dsimp only at bt;have bC:∏ g∈C,(1+L j d g)=∏ g∈C,(1+z g) :=
   vY rfl λg hg=>by
    have bR:=(vw.mp hg).2;have N:g≠e:=λh=>aZ (h ▸ bR);have h2:g≠f:=λh=>a9 (h ▸ bR);simp[L,N,h2]
  have bd:(λa:Sym2 W=>(∏ g∈(aS bb).filter (λg=>P g=a),(1+L j d g.1))-1)=b:=by
   funext a;dsimp only[b];congr 1;refine vY rfl λg _=>?_;have bs:=(vw.mp g.2).2;have N:g.1≠e:=λh=>bE.elim (λh'=>bs.2.1 (h ▸ h')) (λh'=>bs.2.2 (h ▸ h'));have h2:g.1≠f:=λh=>bD.elim (λh'=>bs.2.1 (h ▸ h')) (λh'=>bs.2.2 (h ▸ h'));simp[L,N,h2]
  have bB:∏ g∈p,(1+L j d g)=(∏ g∈p,(1+L 0 0 g))*((1+j)*(1+d)):=by
   have b8:∀g∈p,1+L j d g =(1+L 0 0 g)*(if g=e then 1+j else 1)*(if g=f then 1+d else 1):=by
    intro g _;dsimp only[L];by_cases N:g=e
    ·subst N;simp[S]
    ·by_cases h2:g=f
     ·subst h2;simp[N]
     ·simp[N,h2]
   rw[vY rfl b8,v6,v6];have a8:∏ g∈p,(if g=e then 1+j else 1)=1+j:=by
    simp[QR,a4]
   have b5:∏ g∈p,(if g=f then 1+d else 1)=1+d:=by
    simp[QR,a3]
   rw[a8,b5];ring
  rw[bt,bC,bd,bB];have a7:(∏ a∈H.edgeFinset,(1+(∏ g∈(aS bb).filter (λg=>P g=a),(1+L j d g.1)-1))) =∏ a∈H.edgeFinset,(1+b a) :=vY rfl λa _=>Z6 (1+·) (congrFun bd a)
  change q*(∏ g∈C,(1+z g))*(∏ a∈H.edgeFinset,(1+(∏ g∈(aS bb).filter (λg=>P g=a),(1+L j d g.1)-1))) *((∏ g∈p,(1+L 0 0 g))*((1+j)*(1+d)))*qk H (1-q) b (m j d)=_
  rw[a7];ring
 set P0:=q*(∏ g∈C,(1+z g))*(∏ a∈H.edgeFinset,(1+b a))*(∏ g∈p,(1+L 0 0 g));have hP0_pos:0<P0 :=
  Jl (Jl (Jl bA
   (kp λg hg=>by linarith [hz g (vw.mp hg).1]))
   (kp λa _=>by linarith [n a]))
   (kp λg hg=>by linarith [R 0 0 Jk Jk g (vw.mp hg).1])
 have aX:G.vl q (L 1 1)*G.vl q (L 0 0)<=G.vl q (L 1 0)*G.vl q (L 0 1):=by
  rw[a6 1 1 Jb Jb,a6 0 0 Jk Jk,a6 1 0 Jb Jk,a6 0 1 Jk Jb]
  have N:P0*((1+1)*(1+1))*qk H (1-q) b (m 1 1) *(P0*((1+0)*(1+0))*qk H (1-q) b (m 0 0)) =(4*P0 ^ 2)*(qk H (1-q) b (m 1 1)*qk H (1-q) b (m 0 0)):=by ring
  have h2:P0*((1+1)*(1+0))*qk H (1-q) b (m 1 0) *(P0*((1+0)*(1+1))*qk H (1-q) b (m 0 1)) =(4*P0 ^ 2)*(qk H (1-q) b (m 1 0)*qk H (1-q) b (m 0 1)):=by ring
  rw[N,h2];exact Z4 bo (by positivity)
 rw[zu G q z he hf S 1 1,zu G q z he hf S 0 0,zu G q z he hf S 1 0,zu G q z he hf S 0 1] at aX
 unfold qU;linarith [aX]
lemma qX {n m i:Type*} [Finite n] [Finite m]
 (h:vk n i) (f:vk m i) (a:n ≃ m)
 (t:h.O=f.O)
 (r:∀g,f.x g=a (h.x g)) (p:∀g,f.y g=a (h.y g))
 (q:ℝ) (z:i->ℝ) (ev:ZW i->Prop) :
 h.vm q z ev=f.vm q z ev:=by
 have j:∀A:ZW i,h.s A ≃g f.s A:=λA =>
  {toEquiv:=a
   map_rel_iff':=λ{x y}=>by
    simp only[s,a.injective.eq_iff.not,r,p];constructor
    ·rintro⟨c,g,l,b⟩
     refine⟨c,g,l,b.imp (λ⟨e,d⟩=>⟨a.injective e,a.injective d⟩)
      (λ⟨e,d⟩=>⟨a.injective e,a.injective d⟩)⟩
    ·rintro⟨c,g,l,b⟩
     exact⟨c,g,l,b.imp (λ⟨e,d⟩=>⟨Z6 a e,Z6 a d⟩)
      (λ⟨e,d⟩=>⟨Z6 a e,Z6 a d⟩)⟩ }
 have k:∀A:ZW i,h.w q z A=f.w q z A:=λA=>by unfold w vn;rw[wP (j A).connectedComponentEquiv]
 have o:∀P:ZW i->Prop,h.Z q z P=f.Z q z P:=λP=>by unfold Z;rw[t];exact vy rfl λA _=>k A
 unfold vm vl;rw[o ev,o (λ_=>True)]
lemma qT {k m l:Type*}
 (i:vk k l) (h:vk m l) (a:k ≃ m)
 (o:∀g,h.x g=a (i.x g)) (n:∀g,h.y g=a (i.y g))
 (A:ZW l) (x y:k) :
 h.Y A (a x) (a y) ↔ i.Y A x y:=by
 let f:i.s A ≃g h.s A :=
  {toEquiv:=a
   map_rel_iff':=λ{u v}=>by
    simp only[s,o,n,a.injective.eq_iff.not];constructor
    ·rintro⟨c,g,j,b⟩
     exact⟨c,g,j,b.imp (λ⟨e,d⟩=>⟨a.injective e,a.injective d⟩)
      (λ⟨e,d⟩=>⟨a.injective e,a.injective d⟩)⟩
    ·rintro⟨c,g,j,b⟩
     exact⟨c,g,j,b.imp (λ⟨e,d⟩=>⟨Z6 a e,Z6 a d⟩)
      (λ⟨e,d⟩=>⟨Z6 a e,Z6 a d⟩)⟩ }
 constructor
 ·intro⟨p⟩;exact⟨(p.map f.symm.toHom).copy (by exact a.symm_apply_apply x) (by exact a.symm_apply_apply y)⟩
 ·intro⟨p⟩;exact⟨p.map f.toHom⟩
private def qt (G:vk V E) (x y:V):vk V (Option E) where
 O:=insert none (G.O.map ⟨some,wr E⟩)
 x g:=match g with | none=>x | some g=>G.x g
 y g:=match g with | none=>y | some g=>G.y g
omit [Fintype V] [DecidableEq V] in
lemma qV (G:vk V E) (x y:V) (A:ZW E) :
 (qt G x y).s (A.map ⟨some,wr E⟩)=G.s A:=by
 ext u v;simp only[s,qt,vS,wJ];exact⟨λ⟨b,_,⟨g,c,rfl⟩,a⟩=>⟨b,g,c,a⟩,λ⟨b,g,c,a⟩=>⟨b,some g,⟨g,c,rfl⟩,a⟩⟩
open scoped Classical in
omit [DecidableEq V] in
lemma zm (G:vk V E) (x y:V) (A:ZW E) :
 (qt G x y).vn (insert none (A.map ⟨some,wr E⟩)) =if G.Y A x y then G.vn A else G.vn A-1:=by
 classical
 let l:=qt G x y
 let m:=A.map ⟨some,wr E⟩
 have R:=qV G x y A;have e:∀{u v},G.Y A u v->l.Y (insert none m) u v:=λo=>by
  have W:G.s A<=l.s (insert none m):=by
   rw[<- R];intro u v ⟨i,g,N,f⟩;exact⟨i,g,w9 N,f⟩
  exact o.mono W
 by_cases o:G.Y A x y
 ·rw[Jf o]
  have q:∀u v:V,l.Y (insert none m) u v ↔ G.Y A u v:=by
   intro u v;constructor
   ·intro⟨p⟩
    have r:∀a b:V,(l.s (insert none m)).Walk a b->G.Y A a b:=by
     intro a b w;induction w with
     | nil=>exact ZU.refl _
     | @cons a b _ n _ ih =>
      rcases n with⟨aW,g,N,f⟩;rcases vX.mp N with rfl | t
      ·rcases f with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       ·exact o.trans ih
       ·exact o.symm.trans ih
      ·rcases vS.mp t with⟨g',z,rfl⟩
       exact(ws (G:=G.s A) ⟨aW,g',z,f⟩).trans ih
    exact r u v p
   ·exact e
  let φ:(aN (l.s (insert none m)))->(aN (G.s A)) :=
   xn (aO (G.s A))
    (λu v i=>ZS.eq.mpr ((q u v).mp i))
  unfold vn;exact wP (wD φ ⟨by
   intro c1 c2 h;induction c1 using ZS.ind with | _ u =>
   induction c2 using ZS.ind with | _ v =>
   exact ZS.eq.mpr ((q u v).mpr (ZS.eq.mp h)),
   λc=>by induction c using ZS.ind with | _ u =>
    exact⟨(aO (l.s (insert none m))) u,rfl⟩⟩)
 ·rw[Je o]
  have L:x≠y:=λh=>o (h ▸ ZU.refl x);have M:∀u v:V,l.Y (insert none m) u v ↔
   G.Y A u v\/(G.Y A u x/\G.Y A y v)\/(G.Y A u y/\G.Y A x v):=by
   intro u v;constructor
   ·rintro⟨p⟩;induction p with
    | nil=>exact wn (ZU.refl _)
    | @cons u v _ n _ ih =>
     rcases n with⟨i,g,N,f⟩;rcases vX.mp N with rfl | t
     ·rcases f with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      ·rcases ih with h | ⟨k,_⟩ | ⟨_,j⟩
       ·exact wm (wn ⟨ZU.refl _,h⟩)
       ·exact(o k.symm).elim
       ·exact wn j
      ·rcases ih with h | ⟨_,j⟩ | ⟨k,_⟩
       ·exact wm (wm ⟨ZU.refl _,h⟩)
       ·exact wn j
       ·exact(o k).elim
     ·rcases vS.mp t with⟨g',z,rfl⟩
      have S:G.Y A u v:=ws ⟨i,g',z,f⟩;rcases ih with h | ⟨k,j⟩ | ⟨k,j⟩
      ·exact wn (S.trans h)
      ·exact wm (wn ⟨S.trans k,j⟩)
      ·exact wm (wm ⟨S.trans k,j⟩)
   ·rintro(h | ⟨k,j⟩ | ⟨k,j⟩)
    ·exact e h
    ·exact(e k).trans ((ws (G:=l.s (insert none m))
      ⟨L,none,vZ _ _,wn ⟨rfl,rfl⟩⟩).trans (e j))
    ·exact(e k).trans ((ws (G:=l.s (insert none m))
      ⟨L.symm,none,vZ _ _,wm ⟨rfl,rfl⟩⟩).trans (e j))
  let cx:=(aO (G.s A)) x
  let cy:=(aO (G.s A)) y
  have P:cx≠cy:=λh=>o (ZS.eq.mp h)
  let:ZY (aN (G.s A)):=wM _
  let:ZY (aN (l.s (insert none m))):=wM _
  let C:(aN (G.s A))->(aN (l.s (insert none m))) :=xn (aO (l.s (insert none m))) λu v i =>ZS.eq.mpr (e i)
  let B:{c:(aN (G.s A)) // c≠cy} ≃
   (aN (l.s (insert none m))) :=
   wD (λc=>C c.1) ⟨by
    intro⟨c1,aV⟩ ⟨c2,aU⟩ h;apply wo;induction c1 using ZS.ind with | _ u =>
    induction c2 using ZS.ind with | _ v =>
    rcases (M u v).mp (ZS.eq.mp h) with h' | ⟨_,j⟩ | ⟨k,_⟩
    ·exact ZS.eq.mpr h'
    ·exact(aU (ZS.eq.mpr j.symm)).elim
    ·exact(aV (ZS.eq.mpr k)).elim,
   λd=>by
    induction d using ZS.ind with | _ u =>
    by_cases hu:(aO (G.s A)) u=cy
    ·exact⟨⟨cx,P⟩,ZS.eq.mpr
      ((M x u).mpr (wm (wn ⟨ZU.refl _,(ZS.eq.mp hu).symm⟩)))⟩
    ·exact⟨⟨(aO (G.s A)) u,hu⟩,rfl⟩⟩
  unfold vn;rw[wu,wu,<-xR B,wC,Zn]
open scoped Classical in
lemma jx (G:vk V E) (E':ZW E) (a b:V) (c:a≠b) (A:ZW E) :
 (G.I E' a b c).vn A =if G.Y A a b then G.vn A else G.vn A-1:=by
 let j:=qt G a b
 have f:((j.K none c).s (A.map ⟨some,wr E⟩)) =(G.I E' a b c).s A:=by
  ext u v;simp only[s,K,I,vS,wJ];exact⟨λ⟨e,_,⟨g,h,rfl⟩,d⟩=>⟨e,g,h,d⟩,λ⟨e,g,h,d⟩=>⟨e,some g,⟨g,h,rfl⟩,d⟩⟩
 have i:(G.I E' a b c).vn A =(j.K none c).vn (A.map ⟨some,wr E⟩):=by exact Z6 (λM=>w3 (aN M)) f.symm
 rw[i,j.vo none c];exact zm G a b A
omit [Fintype V] in
lemma zW (G:vk V E) (E':ZW E) (a b:V) (d:a≠b)
 (A:ZW E) (o:V) :
 (G.I E' a b d).Y A (qa a b d o) (qa a b d a) ↔
  G.Y A o a\/G.Y A o b:=by
 let l:=qt G a b
 have m:=l.X (E'.map ⟨some,wr E⟩) none a b d rfl rfl
  (A.map ⟨some,wr E⟩) o a
 have i:(l.I (E'.map ⟨some,wr E⟩) a b d).s
  (A.map ⟨some,wr E⟩)=(G.I E' a b d).s A:=by
  ext u v;simp only[s,I,vS,wJ];exact⟨λ⟨e,_,⟨g,k,rfl⟩,c⟩=>⟨e,g,k,c⟩,λ⟨e,g,k,c⟩=>⟨e,some g,⟨g,k,rfl⟩,c⟩⟩
 have L:(G.I E' a b d).Y A (qa a b d o) (qa a b d a) ↔
  l.Y (insert none (A.map ⟨some,wr E⟩)) o a:=by simpa[Y,i] using m
 rw[L];have f:∀{u v},G.Y A u v ->l.Y (insert none (A.map ⟨some,wr E⟩)) u v:=λC=>by
  have r:G.s A<=l.s (insert none (A.map ⟨some,wr E⟩)):=by
   rw[<- qV G a b A];intro u v ⟨e,g,k,c⟩;exact⟨e,g,w9 k,c⟩
  exact C.mono r
 constructor
 ·rintro⟨p⟩
  have j:∀u v,(l.s (insert none (A.map ⟨some,wr E⟩))).Walk u v ->v=a->G.Y A u a\/G.Y A u b:=by
   intro u v p;induction p with
   | nil=>intro q;exact wn (q ▸ ZU.refl _)
   | @cons u v _ n _ ih =>
    intro q;rcases n with⟨e,g,k,c⟩;rcases vX.mp k with rfl | t
    ·rcases c with⟨rfl,_⟩ | ⟨_,rfl⟩
     ·exact wn (ZU.refl _)
     ·exact wm (ZU.refl _)
    ·rcases vS.mp t with⟨g',z,rfl⟩
     have B:G.Y A u v:=ws ⟨e,g',z,c⟩;exact(ih q).imp B.trans B.trans
  exact j o a p rfl
 ·rintro(h | h)
  ·exact f h
  ·exact(f h).trans (ws
    ⟨d.symm,none,vZ _ _,wm ⟨rfl,rfl⟩⟩)
lemma qp (G:vk V E) (q:ℝ) (z:E->ℝ)
 (c:0<q) (j:∀g∈G.O,0<=z g)
 (e:E) (l:e∈G.O) (a:G.x e≠G.y e)
 (ev evC:ZW E->Prop)
 (d:∀A⊆G.O.erase e,ev (insert e A) ↔ evC A) :
 G.vm q z ev =(1-G.vm q z (λA=>e∈A))*(G.D e).vm q z ev +G.vm q z (λA=>e∈A)*(G.K e a).vm q z evC:=by
 have o:=(G.D e).Q q z c (λg k=>j g (vL k));have p:=(G.K e a).Q q z c (λg k=>j g (vL k));have m:=G.Q q z c j;have b:G.vl q z=(G.D e).vl q z+z e*(G.K e a).vl q z :=G.vv q z e l a _ _ (λ_ _=>xq)
 have i:G.Z q z ev=(G.D e).Z q z ev+z e*(G.K e a).Z q z evC :=G.vv q z e l a ev evC d
 have n:G.Z q z (λA=>e∈A)=z e*(G.K e a).vl q z:=by
  classical
  unfold vl;unfold Z;simp only[vT];rw[vE,qq G.O l,vK];refine vy rfl λA r=>?_;have f:e∉A:=λh=>(vC.mp (vx.mp r h)).1 rfl;simp only[f,vZ,Ja,Z9,JZ];unfold w;rw[G.vo e a A,vQ f];ring
 unfold vm;rw[i,n,b];field_simp[o.ne',p.ne',(b ▸ m).ne'];ring
omit [DecidableEq V] [DecidableEq E] in
lemma qA (G:vk V E) (q:ℝ) (z:E->ℝ)
 (a:0<q) (e:∀g∈G.O,0<=z g) (ev:ZW E->Prop) :
 0<=G.vm q z ev/\G.vm q z ev<=1:=by
 classical
 have c:=G.Q q z a e;have b:∀A∈(aP G.O),0<=G.w q z A:=λA d =>
  Z2 (JC a.le _) (v8 λg f=>e g (vx.mp d f))
 unfold vm;refine⟨Jm (kO λA d=>b A (vw.mp d).1) c.le,?_⟩;rw[ap c];unfold vl Z;simp only[vT];exact xs (vI _ _) λA d _=>b A d
omit [DecidableEq V] [DecidableEq E] in
lemma q2 (G:vk V E) (q:ℝ) (z:E->ℝ)
 (b:0<q) (d:∀g∈G.O,0<=z g) {ev:ZW E->Prop}
 (h:∀A⊆G.O,ev A):G.vm q z ev=1:=by
 classical
 unfold vm;have a:G.Z q z ev=G.vl q z:=by
  unfold vl Z;congr 1;ext A;simp only[vw,vx,Jt];exact⟨x9,λc=>⟨c,h A c⟩⟩
 rw[a,div_self (G.Q q z b d).ne']
open scoped Classical in
lemma qR (G:vk V E) (E':ZW E) (a b:V) (f:a≠b)
 (q:ℝ) (e:0<q) (z:E->ℝ) (A:ZW E) :
 (G.I E' a b f).w q z A =(if G.Y A a b then 1 else q⁻¹)*G.w q z A:=by
 unfold w;rw[jx];split_ifs with hr
 ·ring
 ·have c:1<=G.vn A:=by
   unfold vn;have d:Nonempty (aN (G.s A)):=⟨(aO (G.s A)) a⟩
   let:ZY (aN (G.s A)):=wM _
   rw[wu];exact wN.mpr d
  have g:q ^ (G.vn A-1)=q⁻¹*q ^ G.vn A:=by
   conv_rhs=>rw[<- wX c,JP]
   field_simp[e.ne']
  rw[g];ring
lemma zX {V:Type*} [Finite V] (H1:vk V (Option E)) (H2:vk V E)
 (R:H1.O=H2.O.map ⟨some,wr E⟩)
 (hs:∀g,H1.x (some g)=H2.x g) (W:∀g,H1.y (some g)=H2.y g)
 (q:ℝ) (z:E->ℝ) (n:Option E->ℝ) (hz:∀g,n (some g)=z g)
 (e:E) :
 H1.vm q n (λB=>some e∈B)=H2.vm q z (λA=>e∈A):=by
 classical
 have f:∀P:ZW E->Prop,H1.Z q n (λB=>∃A,B=A.map ⟨some,wr E⟩/\P A)=H2.Z q z P:=by
  intro P;unfold Z;rw[R,vE,vE];refine kg (λB _=>H2.O.filter (λg=>some g∈B)) ?_ ?_ ?_ ?_
  ·intro _ _;exact vx.mpr (vI _ _)
  ·intro B1 h1 B2 h2 L
   have C:=vx.mp h1;have t:=vx.mp h2;ext x;cases x with
   | none =>
    simp[show none∉B1 from λh=>by have:=C h;simp at this,show none∉B2 from λh=>by
   have:=t h;simp at this]
   | some g =>
    have:=wW.mp L g;simp only[vw] at this
    exact⟨λh=>(this.mp ⟨by have:=C h;simpa using this,h⟩).2,λh=>(this.mpr ⟨by
  have:=t h;simpa using this,h⟩).2⟩
  ·intro A hA
   refine⟨A.map ⟨some,wr E⟩,vx.mpr (xY.mpr (vx.mp hA)),?_⟩
   ext g;simp only[vw,vS,wJ,Option.some.injEq,Vq];exact⟨Qx,λhg=>⟨vx.mp hA hg,hg⟩⟩
  ·intro B b
   have i:=vx.mp b;let A:=H2.O.filter (λg=>some g∈B)
   have a:B=A.map ⟨some,wr E⟩:=by
    ext x;cases x with
    | none=>simp[A];intro h;have:=i h;simp at this
    | some g =>simp only[A,vS,vw,wJ,Option.some.injEq,Vq];exact⟨λh=>⟨by have:=i h;simpa using this,h⟩,Qx⟩
   have G:H1.s B=H2.s A:=by
    ext u v;rw[a];simp only[s,vS,wJ];constructor
    ·rintro⟨j,_,⟨g',l,rfl⟩,d⟩;exact⟨j,g',l,by simpa[hs,W] using d⟩
    ·rintro⟨j,g',l,d⟩;exact⟨j,some g',⟨g',l,rfl⟩,by simpa[hs,W] using d⟩
   have m:(∃A',B=A'.map ⟨some,wr E⟩/\P A') ↔ P A :=
    ⟨λ⟨A',S,hPA'⟩=>by
     have:A'=A:=by
      ext g;have:=wW.mp (S.symm.trans a) (some g);simpa[vS] using this
     rwa [<- this],λN=>⟨A,a,N⟩⟩
   simp only[m];split_ifs
   ·unfold w vn;rw[G]
    have k:∏ g∈B,n g=∏ g∈A,z g:=by
     rw[a,kC];exact vY rfl λg _=>hz g
    rw[k]
   ·rfl
 have c:∀B∈(aP H1.O),B=(H2.O.filter (λg=>some g∈B)).map ⟨some,wr E⟩:=by
  intro B b;have i:=vx.mp (R ▸ b);ext x;cases x with
  | none=>simp;intro h;have:=i h;simp at this
  | some g =>simp only[vS,vw,wJ,Option.some.injEq,Vq];exact⟨λh=>⟨by have:=i h;simpa using this,h⟩,Qx⟩
 unfold vm vl;have o:H1.Z q n (λB=>some e∈B)=H2.Z q z (λA=>e∈A):=by
  rw[<- f (λA=>e∈A)];unfold Z;refine vy (by
   ext B;simp only[vw];constructor
   ·rintro⟨b,p⟩;exact⟨b,H2.O.filter (λg=>some g∈B),c B b,vw.mpr ⟨by
   have:=vx.mp (R ▸ b) p;simpa using this,p⟩⟩
   ·rintro⟨b,A,rfl,M⟩;exact⟨b,by simp[M]⟩) (λ_ _=>rfl)
 have r:H1.Z q n (λ_=>True)=H2.Z q z (λ_=>True):=by
  rw[<- f (λ_=>True)];unfold Z;refine vy (by ext B;simp only[vw,Jt];exact⟨λb=>⟨b,H2.O.filter (λg=>some g∈B),c B b⟩,λb=>b.1⟩) (λ_ _=>rfl)
 rw[o,r]
lemma zv {W E':Type*} [ZY W] [ZV W] [ZV E']
 (H:vk W E') (q:ℝ) (z:E'->ℝ) (P:ZW E'->Prop) :
 H.Z q z P+H.Z q z (λA=>¬ P A)=H.vl q z:=by
 classical
 unfold vl Z;simp only[vT];rw[vE,vE,<-vO];exact vy rfl λA _=>by by_cases h:P A<;>simp[h]
lemma qs (G:vk V E) (q:ℝ) (z:E->ℝ)
 (m:0<q) (bb:q<1) (hz:∀g∈G.O,0<=z g)
 (e:E) (he:e∈G.O) (b:G.x e≠G.y e)
 (o a:V) (bg:G.x e=o\/G.y e=o) :
 (G.D e).vm q z (λA=>(G.D e).Y A a o) <=
  (G.K e b).vm q z
   (λA=>(G.K e b).Y A (qa (G.x e) (G.y e) b a)
    (qa (G.x e) (G.y e) b o)):=by
 classical
 have t:=(qA (G.D e) q z m (λg hg=>hz g (vL hg))
  (λA=>(G.D e).Y A a o)).2
 by_cases bc:qa (G.x e) (G.y e) b a=qa (G.x e) (G.y e) b o
 ·rw[q2 (G.K e b) q z m (λg hg=>hz g (vL hg))
   (λA _=>by rw[bc];exact ZU.refl _)]
  exact t
 have hao:a≠o:=λh=>bc (Z6 _ h);let j:=qt G a o
 let z':Option E->ℝ:=λx=>match x with | none=>1 | some g=>z g
 have hR:=zQ j q z' m bb
  (λx hx=>by cases x with | none=>simp[z'] | some g=>exact hz g (by simpa[j,qt] using hx))
  none (some e) (vZ _ _)
  (w9 (vS.mpr ⟨e,he,rfl⟩)) (by simp) o (wm rfl) bg
 have r:(j.O.erase none).erase (some e)=(G.O.erase e).map ⟨some,wr E⟩:=by
  ext x;cases x with | none=>simp[j,qt] | some g=>simp[j,qt,vS]
 have d:∀(s:ZW E) (F:ZW (Option E)->ℝ),
  ∑ B∈(aP (s.map ⟨some,wr E⟩)),F B =∑ A∈(aP s),F (A.map ⟨some,wr E⟩):=by
  intro s F;symm;refine kg (λA _=>A.map ⟨some,wr E⟩)
   (λ_ C=>vx.mpr (xY.mpr (vx.mp C)))
   (λ_ _ _ _ bf=>by ext g;simpa[vS] using wW.mp bf (some g))
   (λB hB=>⟨s.filter (λg=>some g∈B),vx.mpr (vI _ _),by
    ext x;cases x with
    | none=>simp;intro h;have:=vx.mp hB h;simp at this
    | some g=>
     simp only[vS,vw,wJ,Option.some.injEq,Vq]
     exact⟨Qx,λh=>⟨by have:=vx.mp hB h;simpa using this,h⟩⟩⟩)
   (λ_ _=>rfl)
 let l:=qa (G.x e) (G.y e) b;set C0:=(G.D e).Z q z (λA=>(G.D e).Y A a o);set N:=(G.D e).Z q z (λA=>¬ (G.D e).Y A a o);set P:=(G.K e b).Z q z (λA=>(G.K e b).Y A (l a) (l o));set L:=(G.K e b).Z q z (λA=>¬ (G.K e b).Y A (l a) (l o))
 have c:∀A∈(aP (G.O.erase e)),
  ∏ g∈A.map ⟨some,wr E⟩,(if g=none\/g=some e then (1:ℝ) else z' g)=∏ g∈A,z g:=λA C=>by rw[kC];refine vY rfl λg hg=>?_;have be:g≠e:=(vC.mp (vx.mp C hg)).1;simp[z',be]
 have p:∀(k:ℕ),1<=k->q ^ (k-1)=q⁻¹*q ^ k:=λk hk=>by
  conv_rhs=>rw[<- wX hk,JP]
  field_simp[m.ne']
 have a8:ql j q z' none (some e) false false=C0+N:=by
  have bd:C0+N=(G.D e).vl q z:=by
   dsimp only[C0,N];exact zv (G.D e) q z _
  unfold ql;rw[r,d,bd];unfold vl Z;simp only[vT];refine vy rfl λA C=>?_;have bj:j.vn (A.map ⟨some,wr E⟩)=(G.D e).vn A:=by
   change w3 (aN ((qt G a o).s (A.map ⟨some,wr E⟩))) =w3 (aN (G.s A))
   rw[qV G a o A]
  have aY:(G.D e).w q z A=q ^ (G.D e).vn A*∏ g∈A,z g:=rfl;simp only[wE,Ja];rw[aY];unfold w;rw[c A C,bj]
 have a6:ql j q z' none (some e) true false=C0+q⁻¹*N:=by
  unfold ql;rw[r,d];have a3:C0+q⁻¹*N=∑ A∈(G.D e).O.powerset,(if (G.D e).Y A a o then 1 else q⁻¹)*(G.D e).w q z A:=by unfold C0 N Z;rw[vK,vE,vE,<-vO];exact vy rfl λA _=>by split_ifs<;>ring
  rw[a3];refine vy rfl λA C=>?_;simp only[Z9,wE,Ja];unfold w;rw[vQ (by simp),c A C];simp only[aj,Z9,JA];rw[show j.vn (insert none (A.map ⟨some,wr E⟩)) =
   if (G.D e).Y A a o then (G.D e).vn A else (G.D e).vn A-1 from
    zm (G.D e) a o A]
  split_ifs with hr
  ·ring
  ·have aU:1<=(G.D e).vn A:=by
    unfold vn;let:ZY (aN ((G.D e).s A)):=wM _;rw[wu];exact wN.mpr ⟨(aO ((G.D e).s A)) a⟩
   rw[p _ aU];ring
 have a7:ql j q z' none (some e) false true=P+L:=by
  unfold ql;rw[r,d];have ba:P+L=(G.K e b).vl q z:=by
   dsimp only[P,L];exact zv (G.K e b) q z _
  rw[ba];unfold vl Z;simp only[vT];refine vy rfl λA C=>?_;have W:some e∉A.map ⟨some,wr E⟩:=by
   simp[show e∉A from λh=>(vC.mp (vx.mp C h)).1 rfl]
  simp only[wE,Ja,Z9];unfold w;rw[vQ W,c A C,
   show j.vn (insert (some e) (A.map ⟨some,wr E⟩))=(G.K e b).vn A by
    rw[<- j.vo (some e) b];unfold vn;congr 2;ext u v;simp only[s,K,I,vS,wJ];exact⟨λ⟨i,_,⟨g',n,rfl⟩,f⟩=>⟨i,g',n,f⟩,λ⟨i,g',n,f⟩=>⟨i,some g',⟨g',n,rfl⟩,f⟩⟩]
  simp
 have a5:ql j q z' none (some e) true true=P+q⁻¹*L:=by
  unfold ql;rw[r,d];have a3:P+q⁻¹*L=∑ A∈(G.K e b).O.powerset,(if (G.K e b).Y A (l a) (l o) then 1 else q⁻¹)*(G.K e b).w q z A:=by unfold P L Z;rw[vK,vE,vE,<-vO];exact vy rfl λA _=>by split_ifs<;>ring
  rw[a3];refine vy rfl λA C=>?_;have W:some e∉A.map ⟨some,wr E⟩:=by
   simp[show e∉A from λh=>(vC.mp (vx.mp C h)).1 rfl]
  simp only[Z9];unfold w;rw[vQ (by simp),vQ W,c A C];simp only[aj,Jv,Z9,JA];rw[kM none (some e),<-j.vo (some e) b];have bh:(j.K (some e) b).vn (insert none (A.map ⟨some,wr E⟩)) =if (G.K e b).Y A (l a) (l o) then (G.K e b).vn A else (G.K e b).vn A-1:=by
   have aZ:(j.K (some e) b).s (insert none (A.map ⟨some,wr E⟩)) =(qt (G.K e b) (l a) (l o)).s (insert none (A.map ⟨some,wr E⟩)):=by
    ext u v;simp only[s,K,I,qt,vX,vS,wJ];constructor
    ·rintro⟨i,g,rfl | ⟨g',n,rfl⟩,f⟩
     ·exact⟨i,none,wn rfl,f⟩
     ·exact⟨i,some g',wm ⟨g',n,rfl⟩,f⟩
    ·rintro⟨i,g,rfl | ⟨g',n,rfl⟩,f⟩
     ·exact⟨i,none,wn rfl,f⟩
     ·exact⟨i,some g',wm ⟨g',n,rfl⟩,f⟩
   rw[show (j.K (some e) b).vn (insert none (A.map ⟨some,wr E⟩)) =(qt (G.K e b) (l a) (l o)).vn (insert none (A.map ⟨some,wr E⟩)) from
    Z6 (λM:ZX {v:V // v≠G.y e}=>w3 (aN M)) aZ]
   exact zm (G.K e b) (l a) (l o) A
  rw[bh];split_ifs with hr
  ·ring
  ·have aU:1<=(G.K e b).vn A:=by
    unfold vn;let:ZY (aN ((G.K e b).s A)):=wM _;rw[wu];exact wN.mpr ⟨(aO ((G.K e b).s A)) (l a)⟩
   rw[p _ aU];ring
 unfold qU at hR;rw[a8,a6,a7,a5] at hR;have a4:0<q⁻¹ - 1:=by rw[JU,VH m];exact bb
 have bn:(C0+N)*L<=N*(P+L) :=aq (by linarith [hR]:(q⁻¹ - 1)*((C0+N)*L)<=(q⁻¹ - 1)*(N*(P+L))) a4
 have S:(G.D e).vl q z=C0+N:=(zv (G.D e) q z _).symm;have R:(G.K e b).vl q z=P+L:=by
  dsimp only[P,L];exact(zv (G.K e b) q z _).symm
 have bl:=(G.D e).Q q z m (λg hg=>hz g (vL hg));have bk:=(G.K e b).Q q z m (λg hg=>hz g (vL hg));unfold vm;rw[S,R,Jo (S ▸ bl) (R ▸ bk)];change C0*(P+L)<=P*(C0+N);linarith [bn]
lemma jo (G:vk V E) (q:ℝ) (z:E->ℝ)
 (a:0<q) (d:q<1) (j:∀g∈G.O,0<=z g)
 (e f:E) (l:e∈G.O) (k:f∈G.O) (c:e≠f)
 (b:G.x f≠G.y f)
 (s:V) (i:G.x e=s\/G.y e=s) (h:G.x f=s\/G.y f=s) :
 (G.K f b).vm q z (λA=>e∈A)<=(G.D f).vm q z (λA=>e∈A) :=
 zn G q z a j e f l k c b
  (zQ G q z a d j e f l k c s i h)
lemma zw {u:Type*} [ZV u]
 (b a f e:u) (k:b≠a)
 (B:qa b a k f≠qa b a k e)
 (p:b=f\/a=f\/b=e\/a=e) (x y:u) :
 qa (qa b a k f) (qa b a k e) B (qa b a k x) =
 qa (qa b a k f) (qa b a k e) B (qa b a k y) ↔
 x=y\/((x=b\/x=a\/x=f\/x=e)/\(y=b\/y=a\/y=f\/y=e)):=by
 let i:=qa b a k
 let G:=qa (i f) (i e) B
 let g:u->{v:{w:u // w≠a} // v≠i e}:=λz=>G (i z)
 have m:∀z,z=b\/z=a\/z=f\/z=e->g z=g b:=λz l=>by
  have d:g a=g b:=by dsimp only[g,i];rw[qf,qg]
  have c:g f=g e:=by dsimp only[g,G];rw[qg,qf]
  rcases l with rfl | rfl | rfl | rfl
  ·rfl
  ·exact d
  ·rcases p with h | h | h | h
   ·exact Z6 g h.symm
   ·exact(Z6 g h.symm).trans d
   ·exact c.trans (Z6 g h.symm)
   ·exact(c.trans (Z6 g h.symm)).trans d
  ·rcases p with h | h | h | h
   ·exact c.symm.trans (Z6 g h.symm)
   ·exact(c.symm.trans (Z6 g h.symm)).trans d
   ·exact Z6 g h.symm
   ·exact(Z6 g h.symm).trans d
 have j:∀z,¬ (z=b\/z=a\/z=f\/z=e)->∀w,g z=g w->z=w:=by
  intro z l w C;push Not at l;have t:i z≠i f:=λh=>by
   rcases (qb b a k z f).mp h with r | ⟨r,_⟩ | ⟨r,_⟩
   ·exact l.2.2.1 r
   ·exact l.1 r
   ·exact l.2.1 r
  have q:i z≠i e:=λh=>by
   rcases (qb b a k z e).mp h with r | ⟨r,_⟩ | ⟨r,_⟩
   ·exact l.2.2.2 r
   ·exact l.1 r
   ·exact l.2.1 r
  have E:i z=i w:=by
   rcases (qb (i f) (i e) B (i z) (i w)).mp C with r | ⟨r,_⟩ | ⟨r,_⟩
   ·exact r
   ·exact(t r).elim
   ·exact(q r).elim
  rcases (qb b a k z w).mp E with r | ⟨r,_⟩ | ⟨r,_⟩
  ·exact r
  ·exact(l.1 r).elim
  ·exact(l.2.1 r).elim
 constructor
 ·intro n
  by_cases o:x=b\/x=a\/x=f\/x=e
  ·right;refine⟨o,?_⟩;by_contra A
   exact A ((j y A x n.symm).symm ▸ o)
  ·left;exact j x o y n
 ·rintro(rfl | ⟨o,A⟩)
  ·rfl
  ·exact(m x o).trans (m y A).symm
lemma zM:∀(n:ℕ) {V':Type*} [ZY V'] [ZV V']
 (G:vk V' E) (_hn:G.O.card=n) (q:ℝ) (z:E->ℝ)
 (_hq0:0<q) (_hq1:q<1) (_hz:∀g∈G.O,0<=z g)
 (a d i:V') (B:d≠i),
 (G.I G.O d i B).vm q z
  (λA=>(G.I G.O d i B).Y A (qa d i B a) (qa d i B d)) <=
  G.vm q z (λA=>G.Y A a d\/G.Y A a i):=by
 intro n;induction n using xr with
 | h n ih =>
  intro V' _ _ G hn q z o bf S a d i B;classical
  let b:=G.I G.O d i B
  let j:=qa d i B;by_cases bc:a=d\/a=i
  ·rw[q2 G q z o S (λA _ =>
    bc.imp (λh=>h ▸ ZU.refl _) (λh=>h ▸ ZU.refl _))]
   exact(qA b q z o S _).2
  push Not at bc;by_cases bx:∃e∈G.O,G.x e=d\/G.y e=d\/G.x e=i\/G.y e=i
  ·obtain⟨e,he,C⟩:=bx
   have aW:(G.D e).O.card<n:=by rw[<- hn];exact wU he
   by_cases c:G.x e=G.y e
   ·have R:=G.vu q z o S e he c (λA=>G.Y A a d\/G.Y A a i)
     (λA _=>by simp[Y,G.vp c A])
    have h2:=b.vu q z o S e he (Z6 j c)
     (λA=>b.Y A (j a) (j d))
     (λA _=>by simp[Y,b.vp (Z6 j c) A])
    rw[R,h2];exact ih _ aW (G.D e) rfl q z o bf (λg hg=>S g (vL hg)) a d i B
   by_cases V:(G.x e=d/\G.y e=i)\/(G.x e=i/\G.y e=d)
   ·have a6:b.x e=b.y e:=by
     dsimp[b,I];rcases V with⟨R,h2⟩ | ⟨R,h2⟩<;>simp[R,h2,qg,qf]
    have h2:=b.vu q z o S e he a6
     (λA=>b.Y A (j a) (j d))
     (λA _=>by simp[Y,b.vp a6 A])
    have a4:(G.K e c).vm q z
     (λA=>(G.K e c).Y A (qa (G.x e) (G.y e) c a)
      (qa (G.x e) (G.y e) c d) \/
      (G.K e c).Y A (qa (G.x e) (G.y e) c a)
       (qa (G.x e) (G.y e) c i)) =
     (b.D e).vm q z (λA=>(b.D e).Y A (j a) (j d)):=by
     have bb:∀(eV:{v:V' // v≠G.y e} ≃ {v:V' // v≠i})
      (a5:∀x:V',eV (qa (G.x e) (G.y e) c x)=j x)
      (bK:qa (G.x e) (G.y e) c i=qa (G.x e) (G.y e) c d),
      (G.K e c).vm q z
       (λA=>(G.K e c).Y A (qa (G.x e) (G.y e) c a)
        (qa (G.x e) (G.y e) c d) \/
        (G.K e c).Y A (qa (G.x e) (G.y e) c a)
         (qa (G.x e) (G.y e) c i)) =
      (b.D e).vm q z (λA=>(b.D e).Y A (j a) (j d)):=by
      intro eV a5 bK;have a3:∀g,(b.D e).x g=eV ((G.K e c).x g):=λg=>(a5 _).symm;have aZ:∀g,(b.D e).y g=eV ((G.K e c).y g):=λg=>(a5 _).symm;rw[<- qX (G.K e c) (b.D e) eV rfl a3 aZ q z
       (λA=>(b.D e).Y A (j a) (j d))]
      congr 1;funext A;have bk:=qT (G.K e c) (b.D e) eV a3 aZ A
       (qa (G.x e) (G.y e) c a) (qa (G.x e) (G.y e) c d)
      rw[a5 a,a5 d] at bk;simp[bK,bk]
     rcases V with⟨R,P⟩ | ⟨R,P⟩
     ·refine bb (xU λx=>by rw[P]) (λx=>wo ?_)
       (by rw[<- R,<-P,qf,qg])
      dsimp[j,qa];by_cases bS:x=i<;>simp[R,P,bS]
     ·refine bb
       {toFun:=λ⟨x,_⟩=>if h:x=i then ⟨d,B⟩ else ⟨x,h⟩
        invFun:=λ⟨x,_⟩=>if h:x=d then ⟨i,by rw[P];exact B.symm⟩ else ⟨x,by rw[P];exact h⟩
        left_inv:=λ⟨x,hx⟩=>wo (by
         by_cases h:x=i;· subst h;simp
         by_cases W:x=d;· exact(hx (by rw[P,W])).elim
         simp[h,W])
        right_inv:=λ⟨x,hx⟩=>wo (by by_cases h:x=d<;>simp[h,hx]) }
       (λx=>wo (by dsimp[j,qa];by_cases bO:x=d<;>by_cases bN:x=i<;>simp[R,P,bO,bN,B,B.symm]))
       (by rw[<- R,<-P,qg,qf])
    have L:=ih _ aW (G.D e) rfl q z o bf (λg hg=>S g (vL hg)) a d i B;have bo:=qp G q z o S e he c
     (λA=>G.Y A a d\/G.Y A a i)
     (λA=>(G.K e c).Y A (qa (G.x e) (G.y e) c a) (qa (G.x e) (G.y e) c d) \/(G.K e c).Y A (qa (G.x e) (G.y e) c a) (qa (G.x e) (G.y e) c i))
     (λA _=>aE (G.X (G.O.erase e) e (G.x e) (G.y e) c rfl rfl A a d).symm
      (G.X (G.O.erase e) e (G.x e) (G.y e) c rfl rfl A a i).symm)
    have hp:=qA G q z o S (λA=>e∈A);have P:(b.vm q z λA=>b.Y A (j a) (j d)) =(b.D e).vm q z (λA=>(b.D e).Y A (j a) (j d)):=h2
    have N:b.D e=(G.D e).I (G.D e).O d i B:=rfl;rw[P,bo,a4,N];set pG:=G.vm q z (λA=>e∈A);set pD:=(G.D e).vm q z (λA=>(G.D e).Y A a d\/(G.D e).Y A a i);set bd:=((G.D e).I (G.D e).O d i B).vm q z
     (λA=>((G.D e).I (G.D e).O d i B).Y A (qa d i B a) (qa d i B d))
    have bU:0<=1-pG:=Z7.mpr hp.2;have bF:bd<=(1-pG)*pD+pG*bd:=by
     have h:=Z4 (show bd<=pD from L) bU;have R:(1-pG)*bd+pG*bd=bd:=by ring
     linarith
    exact bF
   have f:b.x e≠b.y e:=λh=>by
    have W:=(qb d i B (G.x e) (G.y e)).mp h;rcases W with W | W | W
    ·exact c W
    ·exact V (wn W)
    ·exact V (wm W)
   have bv:b.vm q z (λA=>e∈A)<=G.vm q z (λA=>e∈A):=by
    let k:=qt G d i
    let aU:Option E->ℝ:=λg=>match g with | none=>1 | some g=>z g
    let s0:V':=if G.x e=d\/G.y e=d then d else i
    have bI:k.x (some e)=s0\/k.y (some e)=s0:=by
     dsimp[k,qt,s0];split_ifs with h
     ·exact h
     ·rcases C with R | R | h2 | h2
      ·exact(h (wn R)).elim
      ·exact(h (wm R)).elim
      ·exact wn h2
      ·exact wm h2
    have hR:=jo k q aU o bf
     (λg hg=>by cases g with | none=>simp[aU] | some g=>exact S g (by simpa[k,qt] using hg))
     (some e) none (w9 (vS.mpr ⟨e,he,rfl⟩))
     (vZ _ _) (by simp) B s0 bI (by dsimp[k,qt,s0];split_ifs<;>simp)
    rw[zX (k.K none B) b (by simp[k,qt,K,I,b])
     (λ_=>rfl) (λ_=>rfl) q z aU (λ_=>rfl) e,
     zX (k.D none) G (by simp[k,qt,D])
      (λ_=>rfl) (λ_=>rfl) q z aU (λ_=>rfl) e] at hR
    exact hR
   have L:=ih _ aW (G.D e) rfl q z o bf (λg hg=>S g (vL hg)) a d i B;let r:=qa (G.x e) (G.y e) c
   have m:r d≠r i:=λh=>by
    have W:=(qb (G.x e) (G.y e) c d i).mp h;rcases W with W | W | W
    ·exact B W
    ·exact V (wn ⟨W.1.symm,W.2.symm⟩)
    ·exact V (wm ⟨W.2.symm,W.1.symm⟩)
   have bl:(b.K e f).vm q z
    (λA=>(b.K e f).Y A (qa (b.x e) (b.y e) f (j a))
     (qa (b.x e) (b.y e) f (j d))) <=
    (G.K e c).vm q z
     (λA=>(G.K e c).Y A (r a) (r d)\/(G.K e c).Y A (r a) (r i)):=by
    have a7:=ih _ aW (G.K e c) rfl q z o bf
     (λg hg=>S g (vL hg)) (r a) (r d) (r i) m
    let fL:V'->{v:{w:V' // w≠G.y e} // v≠r i}:=λx=>qa (r d) (r i) m (r x)
    let fR:V'->{v:{w:V' // w≠i} // v≠b.y e}:=λx=>qa (b.x e) (b.y e) f (j x)
    have M:∀x y:V',fL x=fL y ↔ fR x=fR y:=λx y=>by
     have hL:fL x=fL y ↔
      x=y\/((x=G.x e\/x=G.y e\/x=d\/x=i)/\(y=G.x e\/y=G.y e\/y=d\/y=i)) :=zw (G.x e) (G.y e) d i c m C x y
     have bE:d=G.x e\/i=G.x e\/d=G.y e\/i=G.y e:=by
      rcases C with h | h | h | h
      ·exact wn h.symm
      ·exact wm (wm (wn h.symm))
      ·exact wm (wn h.symm)
      ·exact wm (wm (wm h.symm))
     have hR:fR x=fR y ↔
      x=y\/((x=d\/x=i\/x=G.x e\/x=G.y e)/\(y=d\/y=i\/y=G.x e\/y=G.y e)) :=zw d i (G.x e) (G.y e) B f bE x y
     have bj:∀w:V',(w=G.x e\/w=G.y e\/w=d\/w=i) ↔
      (w=d\/w=i\/w=G.x e\/w=G.y e):=λw=>by
      constructor<;>rintro(h | h | h | h)
      ·exact wm (wm (wn h))
      ·exact wm (wm (wm h))
      ·exact wn h
      ·exact wm (wn h)
      ·exact wm (wm (wn h))
      ·exact wm (wm (wm h))
      ·exact wn h
      ·exact wm (wn h)
     exact hL.trans ((aE xq (JI (bj x) (bj y))).trans hR.symm)
    have t:xl fL:=λp=>by rcases qd (r d) (r i) m p with⟨q',rfl⟩;rcases qd (G.x e) (G.y e) c q' with⟨x,rfl⟩;exact⟨x,rfl⟩
    have l:xl fR:=λp=>by rcases qd (b.x e) (b.y e) f p with⟨q',rfl⟩;rcases qd d i B q' with⟨x,rfl⟩;exact⟨x,rfl⟩
    let eV:{v:{w:V' // w≠i} // v≠b.y e} ≃ {v:{w:V' // w≠G.y e} // v≠r i} :=
     {toFun:=λp=>fL (l p).choose
      invFun:=λq'=>fR (t q').choose
      left_inv:=λp=>by
       have R:=(l p).choose_spec;have h2:=(t (fL (l p).choose)).choose_spec;exact((M _ _).mp h2).trans R
      right_inv:=λq'=>by
       have R:=(t q').choose_spec;have h2:=(l (fR (t q').choose)).choose_spec;exact((M _ _).mpr h2).trans R }
    have aV:∀x:V',eV (fR x)=fL x:=λx =>
     (M _ _).mpr (l (fR x)).choose_spec
    have a3:∀g,((G.K e c).I (G.K e c).O (r d) (r i) m).x g =eV ((b.K e f).x g):=λg=>(aV (G.x g)).symm
    have aZ:∀g,((G.K e c).I (G.K e c).O (r d) (r i) m).y g =eV ((b.K e f).y g):=λg=>(aV (G.y g)).symm
    have hp:=qX (b.K e f)
     ((G.K e c).I (G.K e c).O (r d) (r i) m) eV rfl a3 aZ q z
     (λA=>((G.K e c).I (G.K e c).O (r d) (r i) m).Y A (fL a) (fL d))
    rw[<- hp] at a7;refine Jx (JX ?_) a7;congr 1;funext A;have bk:=qT (b.K e f)
     ((G.K e c).I (G.K e c).O (r d) (r i) m) eV a3 aZ A (fR a) (fR d)
    rw[aV a,aV d] at bk;exact propext bk.symm
   have bg:b.x e=j d\/b.y e=j d:=by
    dsimp[b,I,j];rcases C with h | h | h | h
    ·exact wn (by rw[h,qg])
    ·exact wm (by rw[h,qg])
    ·exact wn (by rw[h,qf,qg])
    ·exact wm (by rw[h,qf,qg])
   have bw:=qs b q z o bf S e he f (j d) (j a) bg;have be:=qp G q z o S e he c
    (λA=>G.Y A a d\/G.Y A a i)
    (λA=>(G.K e c).Y A (r a) (r d)\/(G.K e c).Y A (r a) (r i))
    (λA _=>aE (G.X (G.O.erase e) e (G.x e) (G.y e) c rfl rfl A a d).symm
     (G.X (G.O.erase e) e (G.x e) (G.y e) c rfl rfl A a i).symm)
   have ba:=qp b q z o S e he f
    (λA=>b.Y A (j a) (j d))
    (λA=>(b.K e f).Y A (qa (b.x e) (b.y e) f (j a))
     (qa (b.x e) (b.y e) f (j d)))
    (λA _=>(b.X (b.O.erase e) e (b.x e) (b.y e) f rfl rfl A (j a) (j d)).symm)
   have bD:=qA G q z o S (λA=>e∈A);rw[be,ba];have N:b.D e=(G.D e).I (G.D e).O d i B:=rfl;set pG:=G.vm q z (λA=>e∈A);set pW:=b.vm q z (λA=>e∈A);set dW:=(b.D e).vm q z (λA=>(b.D e).Y A (j a) (j d));set cW:=(b.K e f).vm q z
    (λA=>(b.K e f).Y A (qa (b.x e) (b.y e) f (j a))
     (qa (b.x e) (b.y e) f (j d)))
   set dG:=(G.D e).vm q z (λA=>(G.D e).Y A a d\/(G.D e).Y A a i);set cG:=(G.K e c).vm q z
    (λA=>(G.K e c).Y A (r a) (r d)\/(G.K e c).Y A (r a) (r i))
   have br:dW<=dG:=by change(b.D e).vm q z _<=_;rw[N];exact L
   have R:(1-pW)*dW+pW*cW<=(1-pG)*dW+pG*cW:=by
    have h:=Z2 (Z7.mpr (show pW<=pG from bv)) (Z7.mpr (show dW<=cW from bw));have heq:((1-pG)*dW+pG*cW)-((1-pW)*dW+pW*cW)=(pG-pW)*(cW-dW):=by ring
    linarith
   have h2:(1-pG)*dW+pG*cW<=(1-pG)*dG+pG*cG :=
    V9 (Z4 br (Z7.mpr bD.2))
     (Z4 bl bD.1)
   exact R.trans h2
  ·push Not at bx
   have bt:b.Z q z (λA=>b.Y A (j a) (j d))=0:=by
    unfold Z;refine vU λA hA=>?_;have bp:j a≠j d:=λh=>by
     rcases (qb d i B a d).mp h with h | ⟨_,h⟩ | ⟨h,_⟩
     ·exact bc.1 h
     ·exact B h
     ·exact bc.2 h
    obtain⟨p⟩:=(vw.mp hA).2;have bu:∀{u v:{v:V' // v≠i}} (w:(b.s A).Walk u v),v=j d->u≠v ->∃g∈A,b.x g=j d\/b.y g=j d:=by
     intro u v w;induction w with
     | nil=>intro _ bR;exact(bR rfl).elim
     | @cons x y z bM _ ih' =>
      intro S hxz;by_cases bC:y=z
      ·subst bC;subst S;rcases bM with⟨_,g,hg,bJ⟩
       exact⟨g,hg,bJ.elim (λh=>wm h.2) (λh=>wn h.1)⟩
      ·exact ih' S bC
    obtain⟨g,bT,bG⟩:=bu p rfl bp;have hg:=bx g (vx.mp (vw.mp hA).1 bT);rcases bG with R | h2
    ·rcases (qb d i B (G.x g) d).mp R with h | ⟨_,h⟩ | ⟨h,_⟩
     ·exact(hg.1 h).elim
     ·exact(B h).elim
     ·exact(hg.2.2.1 h).elim
    ·rcases (qb d i B (G.y g) d).mp h2 with h | ⟨_,h⟩ | ⟨h,_⟩
     ·exact(hg.2.1 h).elim
     ·exact(B h).elim
     ·exact(hg.2.2.2 h).elim
   have h0:b.vm q z (λA=>b.Y A (j a) (j d))=0:=by
    unfold vm;rw[bt,zero_div]
   rw[h0];exact(qA G q z o S _).1
lemma zo (G:vk V E) (q:ℝ) (z:E->ℝ)
 (f:0<q) (e:q<1) (h:∀g∈G.O,0<=z g)
 (a b c:V) (d:b≠c) :
 (G.I G.O b c d).vm q z
  (λA=>(G.I G.O b c d).Y A (qa b c d a) (qa b c d b)) <=
  G.vm q z (λA=>G.Y A a b\/G.Y A a c) :=
 zM G.O.card G rfl q z f e h a b c d
lemma zy (G:vk V E) (q:ℝ) (z:E->ℝ)
 (l:0<q) (S:q<1) (hz:∀g∈G.O,0<=z g)
 (o i j:V) (b:i≠j) :
 0<G.vm q z (λA=>¬ G.Y A i j) /\
 G.vm q z (λA=>(G.Y A o i\/G.Y A o j)/\¬ G.Y A i j) /
  G.vm q z (λA=>¬ G.Y A i j) <=
  (G.I G.O i j b).vm q z
   (λA=>(G.I G.O i j b).Y A (qa i j b o) (qa i j b i)):=by
 classical
 have d:=G.Q q z l hz;have a:0<G.vm q z (λA=>¬ G.Y A i j):=by
  unfold vm;refine JO ?_ d;unfold Z;have h0:∅∈(aP G.O).filter (λA=>¬ G.Y A i j):=by
   refine vw.mpr ⟨vV _,λ⟨p⟩=>?_⟩;cases p with | nil=>exact b rfl | @cons _ _ _ h _=>exact by rcases h with⟨_,_,hg,_⟩;simp at hg
  have aW:∀A∈(aP G.O).filter (λA=>¬ G.Y A i j),0<=G.w q z A:=λA hA =>
   Z2 (JC l.le _) (v8 λg hg =>hz g (vx.mp (vw.mp hA).1 hg))
  have P:0<G.w q z ∅:=by unfold w;simp[JY l]
  exact Jd P (by convert kA (f:=G.w q z) aW h0)
 refine⟨a,?_⟩;have hw:=zo G q z l S hz o i j b;set u:=G.Z q z (λA=>(G.Y A o i\/G.Y A o j)/\G.Y A i j);set R:=G.Z q z (λA=>¬ (G.Y A o i\/G.Y A o j)/\G.Y A i j);set r:=G.Z q z (λA=>(G.Y A o i\/G.Y A o j)/\¬ G.Y A i j);set M:=G.Z q z (λA=>¬ (G.Y A o i\/G.Y A o j)/\¬ G.Y A i j);have m:(G.I G.O i j b).Z q z
  (λA=>(G.I G.O i j b).Y A (qa i j b o) (qa i j b i))=u+q⁻¹*r:=by dsimp only[u,r];unfold Z;rw[vK,vE,vE,vE,<-vO];refine vy rfl λA _=>?_;simp only[zW,qR G G.O i j b q l z A];by_cases L:G.Y A o i\/G.Y A o j<;>by_cases C:G.Y A i j<;>simp[L,C]
 have c:(G.I G.O i j b).vl q z=(u+R)+q⁻¹*(r+M):=by
  dsimp only[u,R,r,M];unfold vl Z;simp only[vT];rw[vE,vE,vE,vE,mul_add,vK,vK,<-vO,<-vO,<-vO]
  refine vy rfl λA _=>?_;rw[qR G G.O i j b q l z A];by_cases L:G.Y A o i\/G.Y A o j<;>by_cases C:G.Y A i j<;>simp[L,C]
 have v:G.Z q z (λA=>G.Y A o i\/G.Y A o j)=u+r:=by
  dsimp only[u,r];unfold Z;rw[vE,vE,vE,<-vO];exact vy rfl λA _=>by by_cases L:G.Y A o i\/G.Y A o j<;>by_cases C:G.Y A i j<;>simp[L,C]
 have t:G.vl q z=(u+R)+(r+M):=by
  dsimp only[u,R,r,M];unfold vl Z;simp only[vT];rw[vE,vE,vE,vE,<- vO,<-vO,<-vO]
  exact vy rfl λA _=>by by_cases L:G.Y A o i\/G.Y A o j<;>by_cases C:G.Y A i j<;>simp[L,C]
 have k:G.Z q z (λA=>¬ G.Y A i j)=r+M:=by
  dsimp only[r,M];unfold Z;rw[vE,vE,vE,<-vO];exact vy rfl λA _=>by by_cases L:G.Y A o i\/G.Y A o j<;>by_cases C:G.Y A i j<;>simp[L,C]
 have e:=(G.I G.O i j b).Q q z l hz;have n:0<r+M:=by
  unfold vm at a;rw[k] at a;exact(Jj d).mp a
 unfold vm at hw ⊢;rw[m,c,v,t] at hw;rw[m,c,k,Z8 d.ne'];rw[Jo (c ▸ e) (t ▸ d)] at hw;rw[Jo n (c ▸ e)];have N:1<q⁻¹:=(VH l).mpr S;have W:0<=(q⁻¹ - 1)*(u*(r+M)-r*(u+R)):=by linarith [hw]
 have B:r*(u+R)<=u*(r+M):=by
  have:=VO W (JU.mpr N);linarith
 linarith [B]
end HubRayleigh
end RC05.SitePressure
namespace RC05.Matrix3Pt
private noncomputable def F (q b a:ℝ):ℝ :=x6 ((b+a) ^ 2+4*q/(1-q)*b*a)
private noncomputable def T (q b a:ℝ):ℝ :=((b+a)+F q b a)/2
private def M3 (q b a m:ℝ):Prop :=0<=b/\0<=a/\b+a<=m/\m<=T q b a/\m<1
lemma zE {q:ℝ} (a:q<1):0<1-q:=JU.mpr a
lemma jR {q b a:ℝ} (hq0:0<q) (c:q<1) (hv1:0<=b) (hv2:0<=a) :
 F q b a ^ 2=(b+a) ^ 2+4*q/(1-q)*b*a:=by unfold F;exact Zu (by have:=zE c;positivity)
lemma q1 (q b a:ℝ):0<=F q b a:=Qy _
lemma jN {q b a:ℝ} (hq0:0<q) (c:q<1) (hv1:0<=b) (hv2:0<=a) :
 b+a<=F q b a:=by
 unfold F
 calc b+a=x6 ((b+a) ^ 2):=(Zv (by linarith)).symm
  _<=x6 ((b+a) ^ 2+4*q/(1-q)*b*a) :=Real.sqrt_le_sqrt (by have:=zE c;nlinarith [show 0<=4*q/(1-q)*b*a by positivity])
lemma jA {q b a:ℝ} (f:0<q) (e:q<1) (d:0<=b) (c:0<=a) :
 b+a<=T q b a:=by unfold T;linarith [jN f e d c]
lemma q8 {q b a:ℝ} (f:0<q) (c:q<1) (e:0<=b) (d:0<=a) :
 (1-q)*F q b a ^ 2<=(b+a) ^ 2:=by
 have hh:0<1-q:=zE c;rw[jR f c e d];have g:(1-q)*((b+a) ^ 2+4*q/(1-q)*b*a) =(1-q)*(b+a) ^ 2+4*q*b*a:=by field_simp
 rw[g];nlinarith [JG (b-a)]
lemma jM {q b a:ℝ} (f:0<q) (c:q<1) (e:0<=b) (d:0<=a) :
 x6 (1-q)*F q b a<=b+a:=by
 have g:0<1-q:=zE c;have hsq:(x6 (1-q)*F q b a) ^ 2<=(b+a) ^ 2:=by
  rw[mul_pow,Zu g.le];exact q8 f c e d
 nlinarith [Qy (1-q),q1 q b a]
lemma j9 {q b a m:ℝ} (d:0<=b) (c:0<=a)
 (f:b+a<=m) (hhi:2*m-(b+a)<=F q b a) (e:m<1) :
 M3 q b a m:=by exact⟨d,c,f,by unfold T;linarith,e⟩
lemma qG {q b a m:ℝ} (c:M3 q b a m) :
 2*m-(b+a)<=F q b a:=by have:=c.2.2.2.1;unfold T at this;linarith
lemma qi {q c b m:ℝ} (a:M3 q c b m) :
 0<=2*m-(c+b):=by linarith [a.1,a.2.1,a.2.2.1]
lemma vc {q:ℝ} (_hq0:0<q) (_hq1:q<1):M3 q 0 0 0:=by refine⟨Jk,Jk,by norm_num,?_,by norm_num⟩;simp[T,F]
lemma vi {q r:ℝ} (d:0<q) (c:q<1) (a:0<=r) (b:r<1) :
 M3 q r 0 r:=by
 refine⟨a,Jk,by linarith,?_,b⟩
 have:=jA d c a Jk
 linarith
lemma vh {q r:ℝ} (d:0<q) (c:q<1) (a:0<=r) (b:r<1) :
 M3 q 0 r r:=by
 refine⟨Jk,a,by linarith,?_,b⟩
 have:=jA d c Jk a
 linarith
lemma vb {q c b a:ℝ} (d:0<=c) :
 F q (c*b) (c*a)=c*F q b a:=by
 unfold F;have h:(c*b+c*a) ^ 2+4*q/(1-q)*(c*b)*(c*a) =c ^ 2*((b+a) ^ 2+4*q/(1-q)*b*a):=by ring
 rw[h,Real.sqrt_mul (JG c),Zv d]
lemma jG {q c b a:ℝ} (d:0<=c) :
 T q (c*b) (c*a)=c*T q b a:=by unfold T;rw[vb d];ring
lemma jZ {q c e d m:ℝ} (a:0<=c) (hc1:c<=1) (b:M3 q e d m) :
 M3 q (c*e) (c*d) (c*m):=by
 refine⟨Z2 a b.1,Z2 a b.2.1,by nlinarith [b.2.2.1],?_,?_⟩
 ·rw[jG a];exact Z4 b.2.2.2.1 a
 ·nlinarith [b.1,b.2.1,b.2.2.1,b.2.2.2.2]
lemma zZ {q d c b a:ℝ} (g:0<q) (e:q<1)
 (l:0<=d) (k:0<=c) (j:0<=b) (i:0<=a) :
 (1-q)*F q d c*F q b a <=(1-q)*(d+c)*(b+a)+2*q*(d*a+c*b):=by
 have n:0<1-q:=zE e;have m:((1-q)*F q d c*F q b a) ^ 2 <=((1-q)*(d+c)*(b+a)+2*q*(d*a+c*b)) ^ 2:=by
  calc ((1-q)*F q d c*F q b a) ^ 2
   =((1-q)*F q d c ^ 2)*((1-q)*F q b a ^ 2):=by ring
   _=((1-q)*(d+c) ^ 2+4*q*d*c) *((1-q)*(b+a) ^ 2+4*q*b*a):=by rw[jR g e l k,jR g e j i];congr 1<;>field_simp
   _<=((1-q)*(d+c)*(b+a)+2*q*(d*a+c*b)) ^ 2:=by
        have hdiff:((1-q)*(d+c)*(b+a)+2*q*(d*a+c*b)) ^ 2 -
         ((1-q)*(d+c) ^ 2+4*q*d*c) *
         ((1-q)*(b+a) ^ 2+4*q*b*a) =
         4*q*(d*a-c*b) ^ 2:=by ring
        nlinarith [JG (d*a-c*b)]
 have h:0<=(1-q)*(d+c)*(b+a)+2*q*(d*a+c*b):=by positivity
 have f:0<=(1-q)*F q d c*F q b a :=Z2 (Z2 n.le (q1 q d c)) (q1 q b a)
 nlinarith [m,h,f]
lemma jK {q d c b a h g:ℝ} (f:0<q) (e:q<1)
 (n:0<=d) (m:0<=c) (l:0<=b) (k:0<=a)
 (p:0<=h) (o:0<=g)
 (j:h<=F q d c) (i:g<=F q b a) :
 (1-q)*(F q (d+b) (c+a) ^ 2-(h+g) ^ 2) >=2*(((1-q)*(d+c)*(b+a)+2*q*(d*a+c*b))-(1-q)*h*g):=by
 have r:0<1-q:=zE e;have h1:(1-q)*h ^ 2<=(1-q)*(d+c) ^ 2+4*q*d*c:=by
  have:=Z4 (Jr p j 2) r.le
  rw[jR f e n m] at this
  calc (1-q)*h ^ 2<=(1-q)*((d+c) ^ 2+4*q/(1-q)*d*c):=this
   _=(1-q)*(d+c) ^ 2+4*q*d*c:=by field_simp
 have h2:(1-q)*g ^ 2<=(1-q)*(b+a) ^ 2+4*q*b*a:=by
  have:=Z4 (Jr o i 2) r.le
  rw[jR f e l k] at this
  calc (1-q)*g ^ 2<=(1-q)*((b+a) ^ 2+4*q/(1-q)*b*a):=this
   _=(1-q)*(b+a) ^ 2+4*q*b*a:=by field_simp
 have hsum:(1-q)*F q (d+b) (c+a) ^ 2 =(1-q)*(d+b+(c+a)) ^ 2+4*q*(d+b)*(c+a):=by rw[jR f e (by linarith) (by linarith)];field_simp
 linarith
lemma va {q d c b a:ℝ} (j:0<q) (e:q<1)
 (i:0<=d) (h:0<=c) (g:0<=b) (f:0<=a) :
 F q d c+F q b a<=F q (d+b) (c+a):=by
 have hh:0<1-q:=zE e;have hpol:=jK j e i h g f
  (q1 q d c) (q1 q b a) Jk Jk
 have hH:=zZ j e i h g f;have hsq:(F q d c+F q b a) ^ 2<=F q (d+b) (c+a) ^ 2:=by nlinarith
 nlinarith [q1 q d c,q1 q b a,q1 q (d+b) (c+a)]
lemma jy {q d c b a:ℝ} (j:0<q) (i:q<1)
 (h:0<=d) (g:0<=c) (f:0<=b) (e:0<=a) :
 T q d c+T q b a<=T q (d+b) (c+a):=by unfold T;linarith [va j i h g f e]
lemma zB {q d c m b a n:ℝ} (j:0<q) (f:q<1)
 (i:M3 q d c m) (g:M3 q b a n) :
 let h:=1-q
 let u:=d+c
 let t:=b+a
 let l:=d*a+c*b
 let B:=h*u*t+q*l;0<=B-h*m*n-h*(m-u)*(n-t):=by
 have o:0<1-q:=zE f;have hH:=zZ j f i.1 i.2.1 g.1 g.2.1;have hp1:0<=2*m-(d+c):=qi i;have k:0<=2*n-(b+a):=qi g;have e:(2*m-(d+c))*(2*n-(b+a))<=F q d c*F q b a :=JJ (qG i) (qG g) k (q1 _ _ _)
 have hmul:(1-q)*((2*m-(d+c))*(2*n-(b+a))) <=(1-q)*(d+c)*(b+a)+2*q*(d*a+c*b):=by
  calc (1-q)*((2*m-(d+c))*(2*n-(b+a)))
   <=(1-q)*(F q d c*F q b a):=Z4 e o.le
   _<=(1-q)*(d+c)*(b+a)+2*q*(d*a+c*b):=by linarith
 dsimp;linarith
lemma q0 {q e d m c b n:ℝ} (f:0<q) (a:q<1)
 (i:M3 q e d m) (g:M3 q c b n) :
 let h:=1-q
 let u:=e+d
 let t:=c+b
 let j:=e*b+d*c
 let B:=h*u*t+q*j;0<=B-h*m*n:=by
 have k:=zB f a i g;have hh:0<1-q:=zE a;have hK:0<=(m-(e+d))*(n-(c+b)) :=Z2 (Z7.mpr i.2.2.1) (Z7.mpr g.2.2.1)
 dsimp at k ⊢;nlinarith
lemma jJ {q v1 v2 m w1 w2 n:ℝ} (i:0<q) (l:q<1)
 (c:M3 q v1 v2 m) (b:M3 q w1 w2 n) :
 let h:=1-q
 let u:=v1+v2
 let t:=w1+w2
 let p:=v1*w2+v2*w1
 let B:=h*u*t+q*p
 let A:=(1-t)*v1+(1-u)*w1+q*(v1*w1)
 let z:=(1-t)*v2+(1-u)*w2+q*(v2*w2)
 let D:=1-h*m*n
 let M:=(m+n-(1+h)*m*n)/D;M3 q (A/(1-B)) (z/(1-B)) M:=by
 intro h u t p B A z D M;have hh:0<h:=zE l;have a3:0<=u:=by linarith [c.1,c.2.1]
 have bb:0<=t:=by linarith [b.1,b.2.1]
 have g:u<1:=Jc c.2.2.1 c.2.2.2.2;have j:t<1:=Jc b.2.2.1 b.2.2.2.2;have bI:0<=m:=Jx a3 c.2.2.1;have bS:0<=n:=Jx bb b.2.2.1;have d:0<D:=by
  have bT:m<1:=c.2.2.2.2;have bR:n<1:=b.2.2.2.2;have a5:m*n<1:=by
   calc m*n<=m*1:=Z4 bR.le bI
    _=m:=Jz m
    _<1:=bT
  have be:0<=m*n:=Z2 bI bS;have hprod_lt1:h*(m*n)<1:=by
   calc h*(m*n)<=1*(m*n):=Z5 (by linarith) be
    _=m*n:=JA _
    _<1:=a5
  dsimp[D];linarith
 have bg:p<=u*t:=by
  dsimp[p,u,t];nlinarith [c.1,c.2.1,b.1,b.2.1]
 have aV:B<=u*t:=by
  dsimp[B];nlinarith [bg]
 have hB_nonneg:0<=B:=by
  have bf:0<=p:=Z3 (Z2 c.1 b.2.1) (Z2 c.2.1 b.1);exact Z3 (Z2 (Z2 hh.le a3) bb) (Z2 i.le bf)
 have a:0<1-B:=by
  have hut_lt1:u*t<1:=by
   calc u*t<=u*1:=Z4 j.le a3
    _=u:=Jz u
    _<1:=g
  linarith
 have N:0<=A :=
  Z3 (Z3 (Z2 (by linarith) c.1) (Z2 (by linarith) b.1))
   (Z2 i.le (Z2 c.1 b.1))
 have G:0<=z :=
  Z3 (Z3 (Z2 (by linarith) c.2.1) (Z2 (by linarith) b.2.1))
   (Z2 i.le (Z2 c.2.1 b.2.1))
 have R:M<1:=by
  dsimp[M];rw[JT d];dsimp[D]
  have:0<(1-m)*(1-n):=Jl (JU.mpr c.2.2.2.2) (JU.mpr b.2.2.2.2)
  linarith
 have o:1-M=(1-m)*(1-n)/D:=by
  dsimp[M];have bO:D≠0:=d.ne';field_simp[bO];dsimp[D];ring
 have bm:1-(A+z)/(1-B)=(1-u)*(1-t)/(1-B):=by
  field_simp[a.ne'];dsimp[A,z,B,p,u,t];ring
 have bU:(A+z)/(1-B)<=M:=by
  suffices hsub:1-M<=1-(A+z)/(1-B) by linarith
  rw[o,bm];have hZ:0<=B-h*m*n:=by
   simpa[h,u,t,p,B] using q0 i l c b
  have bL:1-B<=D:=by dsimp[D];linarith
  have bG:(1-m)*(1-n)<=(1-u)*(1-t) :=
   JJ (by linarith [c.2.2.1]) (by linarith [b.2.2.1])
    (Z7.mpr b.2.2.2.2.le) (Z7.mpr g.le)
  exact(JN bG d.le).trans
   (VE
    (Z2 (Z7.mpr g.le) (Z7.mpr j.le)) a bL)
 have bW:M<=T q (A/(1-B)) (z/(1-B)):=by
  have a6:T q (A/(1-B)) (z/(1-B))=T q A z/(1-B):=by
   have:=@jG q (1-B)⁻¹ A z (Ve.mpr a.le)
   simpa[div_eq_inv_mul] using this
  rw[a6,VG a];let f:=(1-t)*v1+(1-u)*w1
  let e:=(1-t)*v2+(1-u)*w2
  let p1:=2*m-u
  let p2:=2*n-t
  let P:=(1-t)*p1+(1-u)*p2
  let K:=(m-u)*(n-t)
  let Z:=B-h*m*n
  let L:=Z-h*K
  have a8:0<=L:=by
   have:=zB i l c b
   dsimp only at this;dsimp only[L,Z,B,p,u,t,h,K];linarith only [this]
  have bz:0<=K:=Z2 (Z7.mpr c.2.2.1) (Z7.mpr b.2.2.1);have E:0<=f :=Z3 (Z2 (Z7.mpr j.le) c.1) (Z2 (Z7.mpr g.le) b.1)
  have C:0<=e :=Z3 (Z2 (Z7.mpr j.le) c.2.1) (Z2 (Z7.mpr g.le) b.2.1)
  have bv:0<=P :=
   Z3 (Z2 (Z7.mpr j.le) (qi c))
    (Z2 (Z7.mpr g.le) (qi b))
  have bq:=jK i l
   (Z2 (Z7.mpr j.le) c.1) (Z2 (Z7.mpr j.le) c.2.1)
   (Z2 (Z7.mpr g.le) b.1) (Z2 (Z7.mpr g.le) b.2.1)
   (Z2 (Z7.mpr j.le) (qi c))
   (Z2 (Z7.mpr g.le) (qi b))
   (by
    rw[vb (Z7.mpr j.le)]
    exact Z4 (qG c) (Z7.mpr j.le))
   (by
    rw[vb (Z7.mpr g.le)]
    exact Z4 (qG b) (Z7.mpr g.le))
  have a9:h*(F q f e ^ 2-P ^ 2)>=4*(1-u)*(1-t)*L:=by
   have bV:2*(((1-q)*((1-t)*v1+(1-t)*v2)*((1-u)*w1+(1-u)*w2) +2*q*((1-t)*v1*((1-u)*w2)+(1-t)*v2*((1-u)*w1))) -
    (1-q)*((1-t)*p1)*((1-u)*p2)) =
    4*(1-u)*(1-t)*L:=by dsimp only[L,Z,B,K,p,u,t,p1,p2,h];ring
   change(1-q)*(F q f e ^ 2-P ^ 2)>=_ at bq;change(1-q)*(F q f e ^ 2-P ^ 2)>=4*(1-u)*(1-t)*L;linarith only [bq,bV]
  have a7:P<=F q f e:=by
   have bs:0<=4*(1-u)*(1-t)*L :=
    Z2 (Z2 (Z2 (by norm_num) (Z7.mpr g.le))
     (Z7.mpr j.le)) a8
   have bP:P ^ 2<=F q f e ^ 2:=by
    nlinarith only [a9,bs,hh]
   nlinarith only [bP,bv,q1 q f e]
  have aU:h*(F q f e+P)<=2*D:=by
   have bD:=jM i l E C;have a4:x6 h<=1:=(Real.sqrt_le_one).mpr (by dsimp[h];linarith);have W:f+e<=1-u*t:=by
    have k:f+e=u+t-2*u*t:=by dsimp only[f,e,u,t];ring
    have:0<=(1-u)*(1-t):=Z2 (Z7.mpr g.le) (Z7.mpr j.le)
    linarith only [k,this,Z2 a3 bb]
   have v:1-u*t<=D:=by
    have hZ:0<=B-h*m*n:=by
     simpa[h,u,t,p,B] using q0 i l c b
    dsimp only[D];linarith only [hZ,aV]
   have bX:h*F q f e<=f+e:=by
    have S:h*F q f e=x6 h*(x6 h*F q f e):=by
     rw[<- JB,Real.mul_self_sqrt hh.le]
    rw[S];exact(JJ a4 bD
     (Z2 (Qy _) (q1 _ _ _)) Jb).trans (by rw[JA])
   have r:h*P<=f+e:=by
    have bd:h*p1<=u:=by
     have:h*p1 ^ 2<=u ^ 2:=by
      calc h*p1 ^ 2<=h*F q v1 v2 ^ 2 :=Z4 (Jr (qi c) (qG c) 2) hh.le
       _<=u ^ 2:=q8 i l c.1 c.2.1
     have bu:h<=1:=by dsimp[h];linarith
     nlinarith only [this,hh,bu,qi c,a3]
    have bc:h*p2<=t:=by
     have:h*p2 ^ 2<=t ^ 2:=by
      calc h*p2 ^ 2<=h*F q w1 w2 ^ 2 :=Z4 (Jr (qi b) (qG b) 2) hh.le
       _<=t ^ 2:=q8 i l b.1 b.2.1
     have bu:h<=1:=by dsimp[h];linarith
     nlinarith only [this,hh,bu,qi b,bb]
    have k:f+e=(1-t)*u+(1-u)*t:=by dsimp only[f,e,u,t];ring
    have bw:h*P=(1-t)*(h*p1)+(1-u)*(h*p2):=by dsimp only[P];ring
    rw[bw,k];exact V9 (Z4 bd (Z7.mpr j.le))
     (Z4 bc (Z7.mpr g.le))
   linarith only [bX,r,W,v]
  have bj:(F q f e-P)/2>=(1-M)*L:=by
   have bn:1-M<=(1-u)*(1-t)/D:=by
    rw[o];exact JN
     (JJ (by linarith [c.2.2.1]) (by linarith [b.2.2.1])
      (Z7.mpr b.2.2.2.2.le) (Z7.mpr g.le))
     d.le
   calc (1-M)*L<=((1-u)*(1-t)/D)*L:=Z5 bn a8
    _=(1-u)*(1-t)*L/D:=by ring
    _<=(F q f e-P)/2:=by
         rw[Jo d (by norm_num:(0:ℝ)<2)];have V:h*(F q f e-P)*(F q f e+P)=h*(F q f e ^ 2-P ^ 2):=by ring
         have bt:(F q f e-P)*(h*(F q f e+P))<=(F q f e-P)*(2*D) :=Z4 aU (Z7.mpr a7)
         linarith only [a9,V,bt]
  have bl:T q A z>=T q f e+q*(u*t-p):=by
   have bF:0<=q*(v1*w1):=Z2 i.le (Z2 c.1 b.1);have bE:0<=q*(v2*w2):=Z2 i.le (Z2 c.2.1 b.2.1);have bB:=jy i l E C bF bE;have bC:=jA i l bF bE;have bN:A=f+q*(v1*w1):=by dsimp only[A,f]
   have bM:z=e+q*(v2*w2):=by dsimp only[z,e]
   have bQ:q*(v1*w1)+q*(v2*w2)=q*(u*t-p):=by
    dsimp only[u,t,p];ring
   rw[bN,bM];linarith only [bB,bC,bQ]
  have bk:T q f e=(1-t)*m+(1-u)*n+(F q f e-P)/2:=by
   unfold T;dsimp only[f,e,P,p1,p2,u,t];ring
  have bK:(1-t)*m+(1-u)*n+q*(u*t-p)-(1-B)*M=K-Z*(1-M):=by
   rw[show (1-B)*M=(1-B)*(1-(1-M)) by ring,o]
   dsimp only[Z,B,K,p,u,t,h];field_simp[d.ne'];dsimp only[D,h];ring
  have bx:0<=M:=Jx (Jm (Z3 N G) a.le) bU;have bA:0<=1-h*(1-M):=by
   have h1M_nn:0<=1-M:=Z7.mpr R.le;have ba:1-M<=1:=by linarith only [bx]
   have:h*(1-M)<=h*1:=Z4 ba hh.le
   dsimp only[h] at this ⊢;linarith only [this,i]
  have bh:K-Z*(1-M)+(1-M)*L=K*(1-h*(1-M)):=by
   dsimp only[L];ring
  have bY:0<=K*(1-h*(1-M)):=Z2 bz bA;linarith only [bl,bk,bj,bK,bh,bY]
 have bJ:A/(1-B)+z/(1-B)<=M:=by rwa [<- az]
 exact⟨Jm N a.le,Jm G a.le,bJ,bW,R⟩
lemma z8 {q p o m:ℝ} (L:0<q) (G:q<1) (i:M3 q p o m) :
 ∃(d a1 a2 b1 b2:ℝ),0<=d/\d<=1 /\M3 q a1 a2 m/\M3 q b1 b2 m /\F q a1 a2=2*m-(a1+a2) /\F q b1 b2=2*m-(b1+b2) /\p=d*a1+(1-d)*b1 /\o=d*a2+(1-d)*b2:=by
 let h:=1-q
 have hh:0<h:=zE G;let u:=p+o
 let ζ:=(m-u)/q
 have hζ_nn:0<=ζ:=Jm (Z7.mpr i.2.2.1) L.le;let g:=p-h*ζ
 let k:=o-h*ζ
 have r:g*k>=h*ζ ^ 2:=by
  have hp:2*m-u<=F q p o:=qG i;have aV:(2*m-u) ^ 2<=F q p o ^ 2 :=Jr (qi i) hp 2
  rw[jR L G i.1 i.2.1] at aV;have bq:g*k-h*ζ ^ 2 =(h/(4*q))*((u ^ 2+4*q/h*p*o)-(2*m-u) ^ 2):=by dsimp only[g,k,ζ,u,h];field_simp[L.ne',(zE G).ne'];ring
  have N:0<=(u ^ 2+4*q/h*p*o)-(2*m-u) ^ 2:=by
   dsimp only[u,h] at *;linarith only [aV]
  have R:0<=h/(4*q):=by positivity
  linarith only [bq,Z2 R N]
 have hg_nn:0<=g:=by
  by_contra B;push Not at B;have E:p<h*ζ:=by dsimp only[g] at B;linarith only [B]
  have hζ_pos:0<ζ:=by nlinarith only [i.1,E,hh]
  have S:g*k-h*ζ ^ 2 =(p-h*ζ)*o-h*ζ*p-h*q*ζ ^ 2:=by dsimp only[g,k,h];ring
  have t1:(p-h*ζ)*o<=0:=JK (by linarith only [E]) i.2.1;have t2:0<=h*ζ*p:=Z2 (Z2 hh.le hζ_pos.le) i.1;have t3:0<h*q*ζ ^ 2:=by positivity
  linarith only [r,S,t1,t2,t3]
 have a9:0<=k:=by
  by_contra B;push Not at B;have C:o<h*ζ:=by dsimp only[k] at B;linarith only [B]
  have hζ_pos:0<ζ:=by nlinarith only [i.2.1,C,hh]
  have S:g*k-h*ζ ^ 2 =(o-h*ζ)*p-h*ζ*o-h*q*ζ ^ 2:=by dsimp only[g,k,h];ring
  have t1:(o-h*ζ)*p<=0:=JK (by linarith only [C]) i.1;have t2:0<=h*ζ*o:=Z2 (Z2 hh.le hζ_pos.le) i.2.1;have t3:0<h*q*ζ ^ 2:=by positivity
  linarith only [r,S,t1,t2,t3]
 have f:g+k+(1+h)*ζ=m:=by dsimp only[g,k,ζ,u,h];field_simp[L.ne'];ring
 have j:∀(g' k' ζ':ℝ),0<=g'->0<=k'->0<=ζ'->g'*k'=h*ζ' ^ 2 ->g'+k'+(1+h)*ζ'=m ->M3 q (g'+h*ζ') (k'+h*ζ') m /\F q (g'+h*ζ') (k'+h*ζ')=2*m-((g'+h*ζ')+(k'+h*ζ')):=by
  intro g' k' ζ' hg' hk' hζ' hd hm';set A:=g'+h*ζ';set z:=k'+h*ζ';have a4:0<=A:=by nlinarith
  have a3:0<=z:=by nlinarith
  have bf:A+z+q*ζ'=m:=by dsimp[A,z,h] at *;linarith
  have bg:A+z<=m:=by nlinarith
  have aV:F q A z ^ 2=(2*m-(A+z)) ^ 2:=by
   rw[jR L G a4 a3];have a5:m=A+z+q*ζ':=by linarith only [bf]
   have ba:(A+z) ^ 2+4*q/(1-q)*A*z-(2*m-(A+z)) ^ 2 =4*q/h*(g'*k'-h*ζ' ^ 2):=by rw[a5];dsimp only[A,z,h];field_simp[(zE G).ne'];ring
   have aZ:4*q/h*(g'*k'-h*ζ' ^ 2)=0:=by rw[hd];ring
   linarith only [ba,aZ]
  have aW:0<=2*m-(A+z):=by linarith only [bg,a4,a3]
  have aX:F q A z=2*m-(A+z):=by nlinarith only [aV,aW,q1 q A z]
  exact⟨j9 a4 a3 bg aX.symm.le i.2.2.2.2,aX⟩
 by_cases a6:m=0
 ·have be:p=0:=by linarith [i.1,i.2.1,i.2.2.1]
  have P:o=0:=by linarith [i.1,i.2.1,i.2.2.1]
  refine⟨1,0,0,0,0,by norm_num,by norm_num,?_,?_,?_,?_,by simp[be],by simp[P]⟩
  all_goals first | exact(a6 ▸ vc L G) | (simp[F,a6])
 have b:0< m:=aa (by linarith [i.1,i.2.1,i.2.2.1]) (Ne.symm a6);by_cases M:k=0
 ·have hζ0:ζ=0:=by
   have:0<=h*ζ ^ 2:=Z2 hh.le (JG ζ)
   have bc:ζ ^ 2=0:=by
    rw[M,Vt] at r;nlinarith only [r,hh,this]
   exact sq_eq_zero_iff.mp bc
  have P:o=0:=by dsimp only[k] at M;rw[hζ0] at M;linarith only [M]
  have bd:p=m:=by
   dsimp only[g] at f;rw[M,hζ0] at f;linarith only [f]
  have l:=j m 0 0 b.le Jk Jk (by ring) (by ring);exact⟨1,m,0,m,0,by norm_num,by norm_num,by simpa using l.1,by simpa using l.1,by simpa using l.2,by simpa using l.2,by simp[bd],by simp[P]⟩
 have n:0<k:=aa a9 (Ne.symm M);let W:=h*ζ ^ 2/k
 let δ:=g-W
 have hδ_nn:0<=δ:=by
  dsimp[δ,W];rw[Z7,VF n];linarith [r]
 let w0:=W+k+(1+h)*ζ
 have c:0<w0:=by dsimp[w0,W];positivity
 let d:=w0/m
 have aU:w0<=m:=by dsimp[w0,δ] at f ⊢;linarith
 have a8:0<=d:=Jm c.le b.le;have a7:d<=1:=(ap b).mpr aU;have V:1-d=δ/m:=by
  dsimp[d,w0,δ];field_simp;linarith [f]
 let a:=m/w0
 have e:0<a:=JO b c;have v:=j (a*W) (a*k) (a*ζ)
  (Z2 e.le (by dsimp[W];positivity))
  (Z2 e.le n.le)
  (Z2 e.le hζ_nn)
  (by
   have bh:W*k=h*ζ ^ 2:=Jp _ n.ne'
   calc (a*W)*(a*k)=a ^ 2*(W*k):=by ring
    _=a ^ 2*(h*ζ ^ 2):=by rw[bh]
    _=h*(a*ζ) ^ 2:=by ring)
  (by dsimp only[a];field_simp[c.ne'];rfl)
 have t:=j m 0 0 b.le Jk Jk (by ring) (by ring);refine⟨d,a*W+h*(a*ζ),a*k+h*(a*ζ),m,0,a8,a7,v.1,by simpa using t.1,v.2,by simpa using t.2,?_,?_⟩
 ·rw[V];dsimp only[d,a,δ,g];field_simp[b.ne',c.ne'];ring
 ·rw[V];dsimp only[d,a,k];field_simp[b.ne',c.ne'];ring
lemma j3 {q ρ m n:ℝ}
 (o:0<q) (M:q<1) (_hρ0:0<=ρ) (hρ1:ρ<=1)
 (f:0< m) (P:0<1-m) (i:0<n) (N:0<1-n)
 (R:(1 - ρ)*(m/(1-m)+n/(1-n))<=q) :
 let h:=1-q
 let e:=m/(1-m)
 let d:=n/(1-n)
 let s:=e+d
 let l:=q*e*d/s
 let D:=(1 - ρ*(m+n-m*n))/(1 - ρ*h*m*n);h*s+q/8+l<=1/D:=by
 intro h e d s l D;have hh:0<h:=zE M;have k:0<1 - ρ*h*m*n:=by
  have aX:m*n<1:=by
   calc m*n<=m*1:=Z4 (by linarith only [N]) f.le
    _=m:=Jz m
    _<1:=by linarith only [P]
  have aW:ρ*h<=1:=by
   have aZ:h<=1:=by dsimp only[h];linarith only [o]
   calc ρ*h<=1*1:=JJ hρ1 aZ hh.le Jb
    _=1:=JA 1
  have:ρ*h*m*n=(ρ*h)*(m*n):=by ring
  have aY:(ρ*h)*(m*n)<=1*(m*n) :=Z5 aW (Z2 f.le i.le)
  linarith only [this,aY,aX]
 have b:0<e:=JO f P;have a:0<d:=JO i N;have c:0<s:=aC b a;have g:0<l:=JO (Jl (Jl o b) a) c;set δ:=1 - ρ;have hδ0:0<=δ:=Z7.mpr hρ1;have hδs:δ*s<=q:=by simpa[δ,s,e,d] using R
 have G:s*l=q*e*d:=Jq _ c.ne';have hδab:δ*(e*d)<=l:=by
  apply aq _ c
  calc s*(δ*(e*d))=(δ*s)*(e*d):=by ring
   _<=q*(e*d):=Z5 hδs (Z2 b.le a.le)
   _=s*l:=by linarith only [G]
 have L:4*l ^ 2<=q ^ 2*(e*d):=by
  apply aq _ (sq_pos_of_pos c);have W:(s*l) ^ 2=(q*e*d) ^ 2:=Z6 (λx=>x ^ 2) G;have S:4*(e*d)<=s ^ 2:=by
   have:s ^ 2-4*(e*d)=(e-d) ^ 2:=by dsimp only[s];ring
   linarith only [this,JG (e-d)]
  calc s ^ 2*(4*l ^ 2)=4*(s*l) ^ 2:=by ring
   _=4*(q*e*d) ^ 2:=by rw[W]
   _=(4*(e*d))*(q ^ 2*(e*d)):=by ring
   _<=s ^ 2*(q ^ 2*(e*d)) :=Z5 S (Z2 (JG q) (Z2 b.le a.le))
 have j:1/D=(1+s+q*e*d+δ*h*e*d)/(1+δ*(s+e*d)):=by
  dsimp only[D,s,e,d,δ,h];rw[one_div_div];field_simp[P.ne',N.ne',k.ne'];ring
 have A:0<1+δ*(s+e*d):=by
  linarith only [Z2 hδ0 (Z3 c.le (Z2 b.le a.le))]
 have z:0<1+q+l:=by linarith only [o,g]
 have E:(1+s+q*e*d)/(1+q+l)<=1/D:=by
  rw[j];have t:1+s+q*e*d<=1+s+q*e*d+δ*h*e*d:=by
   linarith only [Z2 (Z2 (Z2 hδ0 hh.le) b.le) a.le]
  have v:1+δ*(s+e*d)<=1+q+l:=by
   have aV:δ*(s+e*d)=δ*s+δ*(e*d):=by ring
   linarith only [aV,hδs,hδab]
  have r:0<=1+s+q*e*d:=by
   linarith only [c,Z2 (Z2 o.le b.le) a.le]
  exact(VE r A v).trans
   (JN t A.le)
 have C:q/8+l<=(1+q ^ 2*s+q ^ 2*e*d)/(1+q+l):=by
  rw[VG z];have V:1+4*l ^ 2<=1+q ^ 2*s+q ^ 2*e*d:=by
   linarith only [L,Z2 (JG q) c.le]
  have u:0<1+4*l ^ 2-(1/8+l)*(2+l):=by
   have p:768*(1+4*l ^ 2-(1/8+l)*(2+l)) =(48*l-17) ^ 2+287:=by ring
   linarith only [JG (48*l-17),p]
  have h2:(q/8+l)*(1+q+l)<=(1/8+l)*(2+l) :=
   JJ (by linarith only [M]) (by linarith only [M])
    (by linarith only [o,g]) (by linarith only [g])
  linarith only [V,u,h2]
 have B:(1+q ^ 2*s+q ^ 2*e*d)/(1+q+l) =(1+s+q*e*d)/(1+q+l)-h*s:=by
  have aU:1+q ^ 2*s+q ^ 2*e*d =(1+s+q*e*d)-h*s*(1+q+l):=by dsimp only[h];linear_combination (1-q)*G
  rw[aU,sub_div,mul_div_cancel_right₀ _ z.ne']
 linarith only [E,C,B]
set_option maxHeartbeats 400000 in
lemma zT {q ρ m n M G B A:ℝ}
 (j:0<q) (z:q<1) (hρ0:0<=ρ) (hρ1:ρ<=1)
 (o:M3 q M G m) (k:M3 q B A n)
 (bI:F q M G=2*m-(M+G))
 (bG:F q B A=2*n-(B+A))
 (b8:(1 - ρ)*(m/(1-m)+n/(1-n))<=q) :
 let h:=1-q
 let a:=M+G
 let b:=B+A
 let ja:=M*A+G*B
 let Ba:=h*a*b+q*ja
 let aV:=(1-b)*M+(1-a)*B+q*(M*B)
 let aU:=(1-b)*G+(1-a)*A+q*(G*A)
 let C:=m+n-(1+h)*m*n;C*(1 - ρ*Ba)/(1 - ρ*h*m*n)<=T q aV aU:=by
 intro h a b ja Ba aV aU C;have hh:0<h:=zE z;have hδ0:0<=1 - ρ:=Z7.mpr hρ1;have bb:0<1-m:=JU.mpr o.2.2.2.2;have bl:0<1-n:=JU.mpr k.2.2.2.2;have bh:0<=a:=by linarith [o.1,o.2.1]
 have a7:0<=b:=by linarith [k.1,k.2.1]
 have cm:a<1:=Jc o.2.2.1 o.2.2.2.2;have cn:b<1:=Jc k.2.2.1 k.2.2.2.2;have bo:0<=m:=Jx bh o.2.2.1;have bY:0<=n:=Jx a7 k.2.2.1;have f:0<1 - ρ*h*m*n:=by
  have bm:m*n<1:=by
   calc m*n<=m*1:=Z4 k.2.2.2.2.le bo
    _=m:=Jz m
    _<1:=o.2.2.2.2
  have aZ:ρ*h*m*n<1:=by
   calc ρ*h*m*n=(ρ*h)*(m*n):=by ring
    _<=(1*1)*(m*n):=Z5
     (JJ hρ1 (by dsimp[h];linarith) hh.le Jb) (Z2 bo bY)
    _=m*n:=by ring
    _<1:=bm
  linarith only [aZ]
 by_cases bn:m=0
 ·have bE:M=0:=by linarith [o.1,o.2.1,o.2.2.1]
  have bD:G=0:=by linarith [o.1,o.2.1,o.2.2.1]
  have hC:C=n:=by dsimp[C];rw[bn];ring
  have br:1 - ρ*h*m*n=1:=by rw[bn];ring
  have ck:Ba=0:=by dsimp[Ba,ja,a];rw[bE,bD];ring
  rw[hC,br,ck];simp only[Vt,sub_zero,Jz,div_one];have hR:aV=B/\aU=A:=by
   constructor<;>(dsimp[aV,aU,a];rw[bE,bD];ring)
  rw[hR.1,hR.2];exact k.2.2.2.1
 by_cases bk:n=0
 ·have bC:B=0:=by linarith [k.1,k.2.1,k.2.2.1]
  have bB:A=0:=by linarith [k.1,k.2.1,k.2.2.1]
  have hC:C=m:=by dsimp[C];rw[bk];ring
  have br:1 - ρ*h*m*n=1:=by rw[bk];ring
  have ck:Ba=0:=by dsimp[Ba,ja,b];rw[bC,bB];ring
  rw[hC,br,ck];simp only[Vt,sub_zero,Jz,div_one];have hR:aV=M/\aU=G:=by
   constructor<;>(dsimp[aV,aU,b];rw[bC,bB];ring)
  rw[hR.1,hR.2];exact o.2.2.2.1
 have u:0< m:=aa bo (Ne.symm bn);have t:0<n:=aa bY (Ne.symm bk);have p:0<a:=by
  by_contra a3;push Not at a3;have hua_z:a=0:=au a3 bh;have bE:M=0:=by linarith [o.1,o.2.1]
  have bD:G=0:=by linarith [o.1,o.2.1]
  rw[bE,bD] at bI;simp[F] at bI;linarith
 have r:0<b:=by
  by_contra a3;push Not at a3;have htb_z:b=0:=au a3 a7;have bC:B=0:=by linarith [k.1,k.2.1]
  have bB:A=0:=by linarith [k.1,k.2.1]
  rw[bC,bB] at bG;simp[F] at bG;linarith
 let i:=(1-b)*M+(1-a)*B
 let g:=(1-b)*G+(1-a)*A
 let P:=(1-b)*(2*m-a)+(1-a)*(2*n-b)
 let E:=(F q i g-P)/2
 let K:=(m-a)*(n-b)
 let Z:=Ba-h*m*n
 let L:=Z-h*K
 let B0:=h*(F q i g+P)/(2*(1-a)*(1-b))
 let D:=(1 - ρ*(m+n-m*n))/(1 - ρ*h*m*n)
 let a':=m/(1-m)
 let b':=n/(1-n)
 let s:=a'+b'
 let l:=q*a'*b'/s
 have ha'_pos:0<a':=JO u bb;have hb'_pos:0<b':=JO t bl;have bw:0<s:=by positivity
 have hl_pos:0<l:=by positivity
 have c:0<1-a:=JU.mpr cm;have d:0<1-b:=JU.mpr cn;have R:0<=i:=by dsimp[i];nlinarith [o.1,k.1,c,d]
 have N:0<=g:=by dsimp[g];nlinarith [o.2.1,k.2.1,c,d]
 have bF:0<P:=by
  dsimp[P];nlinarith [qi o,qi k,c,d,u,t,o.2.2.1,k.2.2.1]
 have bJ:0<F q i g:=Jd (by dsimp[i,g];nlinarith [p,r,c,d]) (jN j z R N);have bt:0<B0:=by dsimp[B0];positivity
 have hZ_nn:0<=Z:=by simpa[Z,Ba,ja,a,b,h] using q0 j z o k
 have cd:0<=L:=by
  have:=zB j z o k
  dsimp only at this;dsimp only[L,Z,Ba,ja,a,b,h,K];linarith only [this]
 have bs:0<=K:=Z2 (Z7.mpr o.2.2.1) (Z7.mpr k.2.2.1);have bA:ja<=a*b:=by
  have:a*b-ja=M*B+G*A:=by dsimp only[a,b,ja];ring
  linarith only [this,Z3 (Z2 o.1 k.1) (Z2 o.2.1 k.2.1)]
 have a5:L<=q*a*b:=by
  have ce:0<=h*K:=Z2 hh.le bs;have bz:a*b<=m*n:=JJ o.2.2.1 k.2.2.1 a7 bo;have cB:h*a*b<=h*m*n:=by
   have:=Z4 bz hh.le
   linarith only [this]
  have bM:Ba<=h*a*b+q*(a*b):=by
   have:=Z4 bA j.le
   dsimp only[Ba];linarith only [this]
  dsimp only[L,Z];linarith only [ce,cB,bM]
 have bT:h*(F q i g ^ 2-P ^ 2)=4*(1-a)*(1-b)*L:=by
  have bp:(1-q)≠0:=(zE z).ne';have cO:h*(2*m-a) ^ 2=h*a ^ 2+4*q*M*G:=by
   have aW:F q M G ^ 2=(2*m-a) ^ 2:=Z6 (λx=>x ^ 2) bI;rw[jR j z o.1 o.2.1] at aW;have S:(1-q)*((M+G) ^ 2+4*q/(1-q)*M*G) =(1-q)*(M+G) ^ 2+4*q*M*G:=by field_simp[bp]
   change(1-q)*(2*m-(M+G)) ^ 2=(1-q)*(M+G) ^ 2+4*q*M*G
   linarith only [Z6 ((1-q)*·) aW,S]
  have cN:h*(2*n-b) ^ 2=h*b ^ 2+4*q*B*A:=by
   have aW:F q B A ^ 2=(2*n-b) ^ 2:=Z6 (λx=>x ^ 2) bG;rw[jR j z k.1 k.2.1] at aW;have S:(1-q)*((B+A) ^ 2+4*q/(1-q)*B*A) =(1-q)*(B+A) ^ 2+4*q*B*A:=by field_simp[bp]
   change(1-q)*(2*n-(B+A)) ^ 2=(1-q)*(B+A) ^ 2+4*q*B*A
   linarith only [Z6 ((1-q)*·) aW,S]
  have cF:h*F q i g ^ 2=h*(i+g) ^ 2+4*q*i*g:=by
   rw[jR j z R N];dsimp only[h];field_simp[bp]
  have bU:h*(i+g) ^ 2+4*q*i*g-h*P ^ 2-4*(1-a)*(1-b)*L =(1-b) ^ 2*(h*a ^ 2+4*q*M*G-h*(2*m-a) ^ 2) +(1-a) ^ 2*(h*b ^ 2+4*q*B*A-h*(2*n-b) ^ 2):=by dsimp only[i,g,P,L,Z,Ba,K,ja,a,b,h];ring
  rw[mul_sub,cF];rw[cO,cN] at bU;linarith only [bU]
 have bV:E*B0=L:=by
  dsimp only[E,B0];field_simp[c.ne',d.ne'];linarith only [bT]
 have aX:∀(x1 x2 e:ℝ),M3 q x1 x2 e->F q x1 x2=2*e-(x1+x2) ->h*(2*e-(x1+x2))/(1-(x1+x2))-h*(e/(1-e))<=q/16:=by
  intro x1 x2 e hx df;set v:=x1+x2;have bg:0<=v:=Z3 hx.1 hx.2.1;have bf:0<1-v:=JU.mpr (Jc hx.2.2.1 hx.2.2.2.2);have a8:0<1-e:=JU.mpr hx.2.2.2.2;have cT:h*(2*e-v) ^ 2<=v ^ 2:=by
   rw[<- df];exact q8 j z hx.1 hx.2.1
  have cY:4*h*(e-v)<=q*e:=by
   by_cases bS:e=0
   ·rw[bS];linarith only [Z2 hh.le bg]
   have cu:0<e:=aa (Jx bg hx.2.2.1) (Ne.symm bS);have cE:4*h*e*(e-v)<=q*v ^ 2:=by
    have b4:h*(2*e-v) ^ 2=4*h*e*(e-v)+h*v ^ 2:=by ring
    have c6:v ^ 2-h*v ^ 2=q*v ^ 2:=by dsimp only[h];ring
    linarith only [cT,b4,c6]
   have cD:v ^ 2<=e ^ 2:=Jr bg hx.2.2.1 2;have cC:4*h*e*(e-v)<=q*e ^ 2 :=cE.trans (Z4 cD j.le)
   nlinarith only [cC,cu]
  have b7:h*(2*e-v)/(1-v)-h*(e/(1-e)) =h*(e-v)*(1-2*e)/((1-v)*(1-e)):=by field_simp[bf.ne',a8.ne'];ring
  rw[b7,Jo (Jl bf a8) (by norm_num:(0:ℝ)<16)];have cZ:4*e*(1-2*e)<=(1-e)*(1-v):=by
   have cA:(1-e) ^ 2-4*e*(1-2*e)=(1-3*e) ^ 2:=by ring
   have cz:(1-e)*(1-v)-(1-e) ^ 2=(1-e)*(e-v):=by ring
   linarith only [cA,cz,JG (1-3*e),Z2 a8.le (Z7.mpr hx.2.2.1)]
  by_cases cQ:1-2*e<=0
  ·have c7:h*(e-v)*(1-2*e)<=0 :=JL (Z2 hh.le (Z7.mpr hx.2.2.1)) cQ
   linarith only [c7,Jl j (Jl bf a8)]
  ·push Not at cQ
   calc h*(e-v)*(1-2*e)*16
    =(4*h*(e-v))*(4*(1-2*e)):=by ring
    _<=(q*e)*(4*(1-2*e)):=Z5 cY (by linarith)
    _=q*(4*e*(1-2*e)):=by ring
    _<=q*((1-e)*(1-v)):=Z4 cZ j.le
    _=q*((1-v)*(1-e)):=by ring
 have cc:h*P/((1-a)*(1-b))<=h*s+q/8:=by
  have dk:=aX M G m o bI;have di:=aX B A n k bG;have cX:h*P/((1-a)*(1-b)) =h*(2*m-a)/(1-a)+h*(2*n-b)/(1-b):=by dsimp only[P];field_simp[c.ne',d.ne']
  rw[cX];dsimp only[s,a',b'];linarith only [dk,di]
 have ch:h*E/((1-a)*(1-b))<=l:=by
  have V:0< i+g:=by
   have cH:i+g=(1-b)*a+(1-a)*b:=by dsimp only[i,g,a,b];ring
   rw[cH];exact aC (Jl d p) (Jl c r)
  have aY:0<F q i g+P:=aC bJ bF;have cP:h*E/((1-a)*(1-b))=2*L/(F q i g+P):=by
   dsimp only[E];field_simp[c.ne',d.ne',aY.ne']
   have:h*(F q i g-P)*(F q i g+P)=h*(F q i g ^ 2-P ^ 2):=by ring
   linarith only [this,bT]
  rw[cP];have bZ:q*a*b/(i+g)<=l:=by
   have W:i+g=a*(1-b)+b*(1-a):=by dsimp only[i,g,a,b];ring
   rw[W];dsimp only[l,s,a',b'];have a4:0<a*(1-b)+b*(1-a):=W ▸ V;rw[Jo a4 bw];have h3:(1-m)/m<=(1-a)/a:=by
    rw[Jo u p];linarith only [o.2.2.1]
   have h4:(1-n)/n<=(1-b)/b:=by
    rw[Jo t r];linarith only [k.2.2.1]
   have cw:(1-m)/m+(1-n)/n<=(1-a)/a+(1-b)/b:=V9 h3 h4;have bq:0<=q*(a*b*(m/(1-m)*(n/(1-n)))):=by positivity
   have ba:=Z4 cw bq;have b6:q*a*b*(m/(1-m)+n/(1-n)) =q*(a*b*(m/(1-m)*(n/(1-n))))*((1-m)/m+(1-n)/n):=by field_simp[u.ne',t.ne',bb.ne',bl.ne'];ring
   have b5:q*(m/(1-m))*(n/(1-n))*(a*(1-b)+b*(1-a)) =q*(a*b*(m/(1-m)*(n/(1-n))))*((1-a)/a+(1-b)/b):=by field_simp[p.ne',r.ne',bb.ne',bl.ne'];ring
   rw[b6,b5];exact ba
  have dc:i+g<=F q i g:=jN j z R N;have db:i+g<=P:=by
   have W:i+g=(1-b)*a+(1-a)*b:=by dsimp only[i,g,a,b];ring
   rw[W];dsimp only[P];have ca:a<=m:=o.2.2.1;have b9:b<=n:=k.2.2.1;exact V9
    (Z4 (by linarith only [ca]) d.le)
    (Z4 (by linarith only [b9]) c.le)
  have bd:0<=2*(q*a*b) :=Z2 zero_le_two (Z2 (Z2 j.le bh) a7)
  have bu:0<2*(i+g):=Jl zero_lt_two V;have bQ:2*(i+g)<=F q i g+P:=by
   rw[two_mul];exact V9 dc db
  calc 2*L/(F q i g+P)
   <= 2*(q*a*b)/(F q i g+P) :=JN (by linarith only [a5]) aY.le
   _<=2*(q*a*b)/(2*(i+g)) :=VE bd bu bQ
   _=q*a*b/(i+g):=by field_simp[V.ne']
   _<=l:=bZ
 have bP:B0<=h*s+q/8+l:=by
  have bN:B0=h*P/((1-a)*(1-b))+h*E/((1-a)*(1-b)):=by
   dsimp only[B0,E];field_simp[c.ne',d.ne'];ring
  linarith only [bN,cc,ch]
 have bK:0<D:=by
  dsimp only[D];refine JO ?_ f;have cv:m+n-m*n<1:=by
   have:=Jl bb bl;linarith only [this]
  have bx:0<=m+n-m*n:=by
   have:m+n-m*n=m+n*(1-m):=by ring
   rw[this];exact Z3 bo (Z2 bY bb.le)
  have hρmn:ρ*(m+n-m*n)<1:=by
   calc ρ*(m+n-m*n)<=1*(m+n-m*n):=Z5 hρ1 bx
    _=m+n-m*n:=JA _
    _<1:=cv
  linarith only [hρmn]
 have bL:D<=1:=by
  dsimp only[D];rw[ap f];have a3:h*m*n<=m+n-m*n:=by
   have:(m+n-m*n)-h*m*n=(1-m)*n+(1-n)*m+q*m*n:=by
    dsimp only[h];ring
   have c8:0<=(1-m)*n+(1-n)*m+q*m*n:=by positivity
   linarith only [this,c8]
  have:=Z4 a3 hρ0
  linarith only [this]
 have bc:h*s+q/8+l<=1/D :=j3 j z hρ0 hρ1 u bb t bl b8
 have bO:B0<=1/D:=bP.trans bc;have cg:D*L<=E:=by
  have cf:0<=E:=by
   by_contra bR;push Not at bR
   have:E*B0<0:=mul_neg_of_neg_of_pos bR bt
   linarith only [bV,cd,this]
  have S:E*B0<=E*(1/D):=Z4 bO cf;have dd:L<=E/D:=by
   rw[bV] at S;simpa[J9] using S
  rwa [VG bK,JV] at dd
 have cb:T q aV aU>=C+K-Z+E:=by
  have ct:0<=q*(M*B):=Z2 j.le (Z2 o.1 k.1);have cs:0<=q*(G*A):=Z2 j.le (Z2 o.2.1 k.2.1);have cp:=jy j z R N ct cs;have cq:=jA j z ct cs;have cK:aV=i+q*(M*B):=by dsimp only[aV,i]
  have cJ:aU=g+q*(G*A):=by dsimp only[aU,g]
  have cI:T q i g=(1-b)*m+(1-a)*n+E:=by
   unfold T;dsimp only[i,g,E,P,a,b];ring
  have c5:q*(M*B)+q*(G*A)=q*(a*b-ja):=by
   dsimp only[a,b,ja];ring
  have c9:(1-b)*m+(1-a)*n+q*(a*b-ja)=C+K-Z:=by
   dsimp only[C,K,Z,Ba,a,b,ja,h];ring
  rw[cK,cJ];linarith only [cp,cq,cI,c5,c9]
 have bj:C*(1 - ρ*Ba)/(1 - ρ*h*m*n)=C-Z*(1-D):=by
  have dj:1-D=ρ*(m+n-m*n-h*m*n)/(1 - ρ*h*m*n):=by
   dsimp only[D];rw[ao f.ne',VU,JA,Jp _ f.ne'];ring
  rw[dj,div_eq_iff f.ne',
   show (C-Z*(ρ*(m+n-m*n-h*m*n)/(1 - ρ*h*m*n)))*(1 - ρ*h*m*n) =C*(1 - ρ*h*m*n)-Z*(ρ*(m+n-m*n-h*m*n)) by rw[VU,JB Z,Jp _ f.ne']]
  dsimp only[C,Z];ring
 rw[bj];have da:0<=1-h*D:=by
  have:h*D<=h*1:=Z4 bL hh.le
  dsimp only[h] at this ⊢;linarith only [this,j]
 have de:0<=(1-h*D)*K:=Z2 da bs;have dg:D*L=D*Z-h*D*K:=by dsimp only[L];ring
 linarith only [cb,cg,dg,de]
lemma jk {q ρ v r m w1 w2 n:ℝ}
 (d:0<q) (W:q<1) (hρ0:0<=ρ) (hρ1:ρ<=1)
 (V:M3 q v r m) (h2:M3 q w1 w2 n)
 (ba:(1 - ρ)*(m/(1-m)+n/(1-n))<=q) :
 let h:=1-q
 let u:=v+r
 let t:=w1+w2
 let j0:=v*w2+r*w1
 let B:=h*u*t+q*j0
 let R1:=(1-t)*v+(1-u)*w1+q*(v*w1)
 let R2:=(1-t)*r+(1-u)*w2+q*(r*w2)
 let C:=m+n-(1+h)*m*n;C*(1 - ρ*B)/(1 - ρ*h*m*n)<=T q R1 R2:=by
 intro h u t j0 B R1 R2 C;have g:∀(l k j i:ℝ),M3 q l k m->M3 q j i n ->F q l k=2*m-(l+k) ->F q j i=2*n-(j+i) ->
  let ua:=l+k
  let tb:=j+i
  let ja:=l*i+k*j
  let Ba:=h*ua*tb+q*ja
  let bD:=(1-tb)*l+(1-ua)*j+q*(l*j)
  let bC:=(1-tb)*k+(1-ua)*i+q*(k*i);C*(1 - ρ*Ba)/(1 - ρ*h*m*n)<=T q bD bC :=λ_ _ _ _ ha hb bd bc=>zT d W hρ0 hρ1 ha hb bd bc ba
 rcases z8 d W V with⟨la,l,k,a1',a2',a5,a4,ha,A,bd,bk,N,M⟩;rcases z8 d W h2 with⟨lb,j,i,b1',b2',a3,aZ,hb,z,bc,bj,L,G⟩;have p:∀(α x1 x2 y1 y2:ℝ),0<=α->α<=1->0<=x1->0<=x2->0<=y1->0<=y2 ->α*T q x1 x2+(1 - α)*T q y1 y2<=T q (α*x1+(1 - α)*y1) (α*x2+(1 - α)*y2):=by
  intro α x1 x2 y1 y2 hα0 hα1 bA bz bx bw;rw[<- jG hα0,<-jG (Z7.mpr hα1)];exact jy d W (Z2 hα0 bA) (Z2 hα0 bz)
   (Z2 (Z7.mpr hα1) bx) (Z2 (Z7.mpr hα1) bw)
 have o:∀(b a:ℝ),M3 q b a n->F q b a=2*n-(b+a) ->
  let E:=b+a
  let a9:=v*a+r*b
  let B0:=h*u*E+q*a9
  let aY:=(1-E)*v+(1-u)*b+q*(v*b)
  let aX:=(1-E)*r+(1-u)*a+q*(r*a);C*(1 - ρ*B0)/(1 - ρ*h*m*n)<=T q aY aX:=by
  intro b a e a6 E a9 B0 aY aX;have aW:=g l k b a ha e bd a6;have bB:=g a1' a2' b a A e bk a6;have S:aY=la*((1-E)*l+(1-(l+k))*b+q*(l*b)) +(1-la)*((1-E)*a1'+(1-(a1'+a2'))*b+q*(a1'*b)):=by dsimp[aY,u];rw[N,M];ring
  have R:aX=la*((1-E)*k+(1-(l+k))*a+q*(k*a)) +(1-la)*((1-E)*a2'+(1-(a1'+a2'))*a+q*(a2'*a)):=by dsimp[aX,u];rw[N,M];ring
  have bb:B0=la*(h*(l+k)*E+q*(l*a+k*b)) +(1-la)*(h*(a1'+a2')*E+q*(a1'*a+a2'*b)):=by dsimp[B0,a9,u];rw[N,M];ring
  have P:C*(1 - ρ*B0)/(1 - ρ*h*m*n) =la*(C*(1 - ρ*(h*(l+k)*E+q*(l*a+k*b)))/(1 - ρ*h*m*n)) +(1-la)*(C*(1 - ρ*(h*(a1'+a2')*E+q*(a1'*a+a2'*b)))/(1 - ρ*h*m*n)):=by rw[bb];ring
  rw[P,S,R];have c:E<1:=Jc e.2.2.1 e.2.2.2.2;have bl:l+k<1:=Jc ha.2.2.1 ha.2.2.2.2;have a8:a1'+a2'<1:=Jc A.2.2.1 A.2.2.2.2;refine Jx (V9 (Z4 aW a5) (Z4 bB (Z7.mpr a4))) ?_;exact p la _ _ _ _ a5 a4
   (Z3 (Z3 (Z2 (Z7.mpr c.le) ha.1)
    (Z2 (Z7.mpr bl.le) e.1)) (Z2 d.le (Z2 ha.1 e.1)))
   (Z3 (Z3 (Z2 (Z7.mpr c.le) ha.2.1)
    (Z2 (Z7.mpr bl.le) e.2.1)) (Z2 d.le (Z2 ha.2.1 e.2.1)))
   (Z3 (Z3 (Z2 (Z7.mpr c.le) A.1)
    (Z2 (Z7.mpr a8.le) e.1)) (Z2 d.le (Z2 A.1 e.1)))
   (Z3 (Z3 (Z2 (Z7.mpr c.le) A.2.1)
    (Z2 (Z7.mpr a8.le) e.2.1)) (Z2 d.le (Z2 A.2.1 e.2.1)))
 have bh:=o j i hb bc;have bg:=o b1' b2' z bj;have S:R1=lb*((1-(j+i))*v+(1-u)*j+q*(v*j)) +(1-lb)*((1-(b1'+b2'))*v+(1-u)*b1'+q*(v*b1')):=by dsimp[R1,t];rw[L,G];ring
 have R:R2=lb*((1-(j+i))*r+(1-u)*i+q*(r*i)) +(1-lb)*((1-(b1'+b2'))*r+(1-u)*b2'+q*(r*b2')):=by dsimp[R2,t];rw[L,G];ring
 have bb:B=lb*(h*u*(j+i)+q*(v*i+r*j)) +(1-lb)*(h*u*(b1'+b2')+q*(v*b2'+r*b1')):=by dsimp[B,j0,t];rw[L,G];ring
 have P:C*(1 - ρ*B)/(1 - ρ*h*m*n) =lb*(C*(1 - ρ*(h*u*(j+i)+q*(v*i+r*j)))/(1 - ρ*h*m*n)) +(1-lb)*(C*(1 - ρ*(h*u*(b1'+b2')+q*(v*b2'+r*b1')))/(1 - ρ*h*m*n)):=by rw[bb];ring
 rw[P,S,R];have f:u<1:=Jc V.2.2.1 V.2.2.2.2;have aW:j+i<1:=Jc hb.2.2.1 hb.2.2.2.2;have a7:b1'+b2'<1:=Jc z.2.2.1 z.2.2.2.2;refine Jx (V9 (Z4 bh a3) (Z4 bg (Z7.mpr aZ))) ?_;exact p lb _ _ _ _ a3 aZ
  (Z3 (Z3 (Z2 (Z7.mpr aW.le) V.1)
   (Z2 (Z7.mpr f.le) hb.1)) (Z2 d.le (Z2 V.1 hb.1)))
  (Z3 (Z3 (Z2 (Z7.mpr aW.le) V.2.1)
   (Z2 (Z7.mpr f.le) hb.2.1)) (Z2 d.le (Z2 V.2.1 hb.2.1)))
  (Z3 (Z3 (Z2 (Z7.mpr a7.le) V.1)
   (Z2 (Z7.mpr f.le) z.1)) (Z2 d.le (Z2 V.1 z.1)))
  (Z3 (Z3 (Z2 (Z7.mpr a7.le) V.2.1)
   (Z2 (Z7.mpr f.le) z.2.1)) (Z2 d.le (Z2 V.2.1 z.2.1)))
lemma zf {q x y z:ℝ} (d:0<q) (_hq1:q<1)
 (u:0<x) (t:0<y) (A:0<z) :
 let a:=x*y+z*(x+y)+x*y*z
 let e:=q ^ 2+q*(x+y+z)+a
 let p:=(a+q*x)/e
 let o:=(a+q*y)/e
 let c :=(a+q*z)/e
 let b :=a/e
 let η :=b/o
 let ξ :=b/p
 let ρ :=c*p*o/b ^ 2;0<b/\b<p/\b<o/\p<1/\o<1 /\
 (1 - ρ)*(η/(1 - η)+ξ/(1 - ξ))<=q:=by
 intro a e p o c b η ξ ρ;have n:0<a:=by positivity
 have g:0<e:=by positivity
 have k:0<b:=JO n g;have m:b<p:=aI (by linarith [Jl d u]) g;have l:b<o:=aI (by linarith [Jl d t]) g;have j:p<1:=(JT g).mpr (by dsimp[e];nlinarith [d,t,A]);have i:o<1:=(JT g).mpr (by dsimp[e];nlinarith [d,u,A]);refine⟨k,m,l,j,i,?_⟩;have Gρ:1 - ρ=q ^ 2*x*y*z*(a-q)/(a ^ 2*e):=by
  dsimp[ρ,p,o,c,b,a,e];field_simp;ring
 have hη:η/(1 - η)=a/(q*y):=by
  dsimp[η,b,o];field_simp;ring
 have hξ:ξ/(1 - ξ)=a/(q*x):=by
  dsimp[ξ,b,p];field_simp;ring
 rw[Gρ,hη,hξ];have C:q ^ 2*x*y*z*(a-q)/(a ^ 2*e)*(a/(q*y)+a/(q*x)) =q*(z*(x+y)*(a-q))/(a*e):=by field_simp
 rw[C,VF (Jl n g)];have v:z*(x+y)<=a:=by dsimp only[a];linarith only [Z2 u.le t.le,Z2 (Z2 u.le t.le) A.le]
 have E:a-q<=e:=by
  dsimp only[e];linarith only [d,JG q,Z2 d.le (by positivity:0<=x+y+z)]
 by_cases f:a-q<=0
 ·have B:q*(z*(x+y)*(a-q))<=0 :=JL d.le (JL (by positivity) f)
  have r:0<q*(a*e):=Jl d (Jl n g);linarith only [B,r]
 ·push Not at f
  have:z*(x+y)*(a-q)<=a*e :=JJ v E f.le n.le
  exact Z4 this d.le
end RC05.Matrix3Pt
namespace RC05.CactusAlgebra
lemma zs (q pX p pXY J s:ℝ)
 (hq0:0<q) (hq1:q<1) (hp1:p<1)
 (b:s=(pX+J-(1-q)*pXY)/(1-(1-q)*p)) :
 let h:=1-q;h*(pXY-pX*p-p*J)=(1-h*p)*(pX+J-s):=by
 intro h;have a:1-h*p≠0:=by nlinarith
 rw[b];dsimp only[h] at a ⊢;field_simp[a];ring
lemma j7 (q d a c b pX0 pX1 C B pXY0 pXY1 j i:ℝ)
 (r:0<q) (m:q<1)
 (hl:d+a=1) (aU:0<=d) (W:0<=a) (M:c<1) (L:b<1)
 (G:j=(pX0+C-(1-q)*pXY0)/(1-(1-q)*c))
 (E:i=(pX1+B-(1-q)*pXY1)/(1-(1-q)*b)) :
 let h:=1-q
 let p:=d*c+a*b
 let n:=d*pX0+a*pX1
 let J:=d*C+a*B
 let l:=d*pXY0+a*pXY1
 let g:=l-n*p-p*J
 let f:=pXY0-pX0*c-c*C
 let e:=pXY1-pX1*b-b*B;g=(1-h*p)*(d*f/(1-h*c)+a*e/(1-h*b)) +d*a*(b-c)*(i-j):=by
 intro h p n J l g f e;let s:=(d*(1-h*c)*j+a*(1-h*b)*i)/(1-h*p)
 have hh:0<h:=JU.mpr m;have v:1-h*c≠0:=by nlinarith
 have u:1-h*b≠0:=by nlinarith
 have t:p<1:=by
  have hpos:0<d*(1-c)+a*(1-b):=by
   rcases eq_or_lt_of_le aU with rfl | aW
   ·have:a=1:=by linarith
    rw[this];linarith
   ·have h1:0<d*(1-c):=Jl aW (JU.mpr M)
    have h2:0<=a*(1-b):=Z2 W (Z7.mpr L.le);linarith
  dsimp[p];linarith
 have S:1-h*p≠0:=by nlinarith
 have h0:=zs q pX0 c pXY0 C j r m M G;have h1:=zs q pX1 b pXY1 B i r m L E;have hm:=zs q n p l J s r m t (by dsimp only[s,n,J,l,p,h] at v u S ⊢;rw[G,E];field_simp[v,u,S];ring)
 have aX:pX0+C-j=h*f/(1-h*c):=by
  rw[ao v];dsimp only[h,f];linarith only [h0]
 have aV:pX1+B-i=h*e/(1-h*b):=by
  rw[ao u];dsimp only[h,e];linarith only [h1]
 have V:n+J-s=h*g/(1-h*p):=by
  rw[ao S];dsimp only[h,g];linarith only [hm]
 have k:(1-h*p)*(n+J-s) =(1-h*p)*(d*(pX0+C-j)+a*(pX1+B-i)) +h*(d*a*(b-c)*(i-j)):=by
  have o:(1-h*p)*(n+J-s) =(1-h*p)*(d*(pX0+C-j)+a*(pX1+B-i)) +h*(d*(c-p)*j+a*(b-p)*i):=by dsimp only[n,J,s];field_simp[S];ring
  rw[o];congr 2;have A:c-p=-a*(b-c):=by
   dsimp only[p];have R:d=1-a:=by linarith only [hl]
   rw[R];ring
  have z:b-p=d*(b-c):=by
   dsimp only[p];have P:a=1-d:=by linarith only [hl]
   rw[P];ring
  rw[A,z];ring
 rw[V,aX,aV] at k;have N:(1-h*p)*(h*g/(1-h*p))=h*g:=Jq _ S;rw[N] at k;apply mul_left_cancel₀ hh.ne'
 calc h*g=(1-h*p)*(d*(h*f/(1-h*c))+a*(h*e/(1-h*b))) +h*(d*a*(b-c)*(i-j)):=k
  _=h*((1-h*p)*(d*f/(1-h*c)+a*e/(1-h*b)) +d*a*(b-c)*(i-j)):=by ring
lemma jL (w00 w10 w01 w11 s00 s10 s01 s11:ℝ)
 (d:0<=w00) (e:0<=w10) (f:0<=w01) (c:0<=w11)
 (h01:s00<=s01) (h10:s00<=s10) (h01':s01<=s11) (h10':s10<=s11) :
 let b:=(w10*s10+w11*s11)*(w00+w01)-(w00*s00+w01*s01)*(w10+w11)
 let a:=(w01*s01+w11*s11)*(w00+w10)-(w00*s00+w10*s10)*(w01+w11);0<=b\/0<=a:=by
 intro b a;have g:b+a =2*w00*w11*(s11-s00) +w00*w10*(s10-s00)+w00*w01*(s01-s00) +w10*w11*(s11-s10)+w01*w11*(s11-s01):=by dsimp[b,a];ring
 have hnn:0<=b+a:=by
  rw[g];have t1:0<=2*w00*w11*(s11-s00) :=Z2 (Z2 (Z2 (by norm_num) d) c) (by linarith)
  have t2:0<=w00*w10*(s10-s00) :=Z2 (Z2 d e) (by linarith)
  have t3:0<=w00*w01*(s01-s00) :=Z2 (Z2 d f) (by linarith)
  have t4:0<=w10*w11*(s11-s10) :=Z2 (Z2 e c) (by linarith)
  have t5:0<=w01*w11*(s11-s01) :=Z2 (Z2 f c) (by linarith)
  linarith
 by_contra h;push Not at h;linarith
lemma jO (C B h m n ρ1 ρ2:ℝ)
 (hC:0<=C) (c:0<=B-h*m*n) (hρ:ρ1<=ρ2)
 (b:0<1 - ρ1*h*m*n) (a:0<1 - ρ2*h*m*n) :
 C*(1 - ρ2*B)/(1 - ρ2*h*m*n) <=C*(1 - ρ1*B)/(1 - ρ1*h*m*n):=by
 rw[Jo a b];have hdiff:(1 - ρ1*B)*(1 - ρ2*h*m*n)-(1 - ρ2*B)*(1 - ρ1*h*m*n) =(ρ2 - ρ1)*(B-h*m*n):=by ring
 have:0<=(ρ2 - ρ1)*(B-h*m*n):=Z2 (Z7.mpr hρ) c
 nlinarith
lemma jz (q i g b c r p m o l n:ℝ)
 (ha1:0< i) (ha2:0< g) (hb:0<b) :
 let h:=1-q
 let η:=b/g
 let ξ:=b/i
 let ρ:=c*i*g/b ^ 2
 let u:=r+p
 let t:=o+l
 let B:=h*u*t+q*(r*l+p*o)
 let N:=(1-t)*r+(1-u)*o+q*(r*o)
 let M:=(1-t)*p+(1-u)*l+q*(p*l)
 let C:=m+n-(1+h)*m*n
 let f:=η*r;let e:=η*p;let G:=η*m
 let d:=ξ*o;let a:=ξ*l;let A:=ξ*n
 let v:=f+e;let z:=d+a
 let L:=h*v*z+q*(f*a+e*d)
 let k:=(1-z)*f+(1-v)*d+q*(f*d)
 let j:=(1-z)*e+(1-v)*a+q*(e*a)
 let P:=G+A-(1+h)*G*A
 ((i-b)*r+(g-b)*o+b*N)/(1-c*B) =(i*g/b)*(k/(1 - ρ*L)) /\
 ((i-b)*p+(g-b)*l+b*M)/(1-c*B) =(i*g/b)*(j/(1 - ρ*L)) /\
 ((i-b)*m+(g-b)*n+b*C)/(1-c*h*m*n) =(i*g/b)*(P/(1 - ρ*h*G*A)):=by
 intro h η ξ ρ u t B N M C f e G d a A v z L k j P;refine⟨?_,?_,?_⟩<;>(
  dsimp[η,ξ,ρ,u,t,B,N,M,C,f,e,G,d,a,A,v,z,L,k,j,P,h];field_simp;ring)
end RC05.CactusAlgebra
namespace RC05.TriCactus
open RC05.vk RC05.SitePressure RC05.Matrix3Pt RC05.CactusAlgebra
section CactusGraph
variable {V E:Type*}
private def IsTriCactus (K:ZX V):Prop :=∀(u:V) (p:K.Walk u u),p.IsCycle->p.length=3
private def qo (G:vk V E):ZX V where
 Adj u v:=u≠v/\∃e∈G.O,(G.x e=u/\G.y e=v)\/(G.x e=v/\G.y e=u)
 symm:=⟨λ_ _ ⟨h,e,b,a⟩=>⟨h.symm,e,b,a.symm⟩⟩
 loopless:=⟨λ_ ⟨h,_⟩=>h rfl⟩
lemma qB {H1 H2:ZX V} (b:H1<=H2) (d:IsTriCactus H2) :
 IsTriCactus H1:=λu p c=>by
 let a:H1 →g H2:=SimpleGraph.Hom.ofLE b;simpa using d u (p.map a) (c.map (λ_ _ h=>h))
lemma qv {H:ZX V} (r:IsTriCactus H)
 {o x y:V} (f:x≠y) (m:H.Adj o x) (g:H.Adj o y)
 (P:H.Walk x y) (p:P.IsPath) (a:o∉P.support) :
 P.length=1/\H.Adj x y:=by
 classical
 let C:=SimpleGraph.Walk.cons m (P.append (SimpleGraph.Walk.cons g.symm SimpleGraph.Walk.nil))
 have j:C.IsCycle:=by
  refine⟨⟨⟨?_⟩,by simp[C]⟩,?_⟩
  ·have u:s(o,x)∉xJ P:=λb=>a (P.fst_mem_support_of_mem_edges b)
   have t:s(y,o)∉xJ P:=λb=>a (P.snd_mem_support_of_mem_edges b);have n:s(o,x)≠s(y,o):=λb=>by
    rcases xg.mp b with⟨h,_⟩ | ⟨_,h⟩
    ·exact H.ne_of_adj g h
    ·exact f h
   simp only[C,xv,Q5,Qk,Qe,xC,Qf,xo,aK]
   exact⟨⟨u,n⟩,p.edges_nodup,⟨Qz,QL⟩,λe b he' c=>by
  rw[c];exact λh=>t (h ▸ b)⟩
  ·simp only[C,wB,w5,wR,xG,xC,Qb]
   exact⟨p.support_nodup,J4,λz q o' d c=>by rw[xo] at d;exact a (d ▸ c ▸ q)⟩
 have i:=r o C j;have k:P.length=1:=by simp[C] at i;omega
 refine⟨k,?_⟩;cases P with
 | nil=>exact(f rfl).elim
 | @cons _ _ _ l Q =>
  cases Q with
  | nil=>exact l
  | cons _ _=>simp at k
private def contractSimple [ZV V] (H:ZX V) (a b:V) (c:a≠b) :
 ZX {v:V // v≠b} where
 Adj x y:=x≠y/\∃u v:V,H.Adj u v/\qa a b c u=x/\qa a b c v=y
 symm:=⟨λ_ _ ⟨e,u,v,d,g,f⟩=>⟨e.symm,v,u,d.symm,f,g⟩⟩
 loopless:=⟨λ_ ⟨h,_⟩=>h rfl⟩
lemma zS [ZV V] {H:ZX V} (hH:IsTriCactus H)
 {a b:V} (d:H.Adj a b) :
 IsTriCactus (contractSimple H a b (H.ne_of_adj d)):=by
 have j:a≠b:=H.ne_of_adj d;let K:=contractSimple H a b j
 let m:{v:V // v≠b}:=⟨a,j⟩
 have i:∀(x y:{z:V // z≠b}) (s:K.Walk x y),
  m∉s.support->∃R:H.Walk x.1 y.1,R.length=s.length/\R.support=s.support.map wp:=by
  intro x y s;induction s with
  | nil=>intro _;exact⟨SimpleGraph.Walk.nil,rfl,rfl⟩
  | @cons x y _ bw s ih =>
   intro ba;have a6:x≠m:=λh=>ba (by simp[h]);have a5:y≠m:=λh=>ba (by simp only[wB,QS];exact wm (h ▸ s.start_mem_support));obtain⟨R,aZ,o⟩:=ih (λh=>ba (by simp[h]));obtain⟨_,u1,v1,aU,a8,a7⟩:=bw;have bA:u1=x.1:=by
    rcases (qb a b j u1 x.1).mp (a8.trans (qj a b j x.2).symm)
     with h | ⟨_,L⟩ | ⟨_,L⟩
    ·exact h
    ·exact(x.2 L).elim
    ·exact(a6 (wo L)).elim
   have bz:v1=y.1:=by
    rcases (qb a b j v1 y.1).mp (a7.trans (qj a b j y.2).symm)
     with h | ⟨_,L⟩ | ⟨_,L⟩
    ·exact h
    ·exact(y.2 L).elim
    ·exact(a5 (wo L)).elim
   exact⟨SimpleGraph.Walk.cons (bA ▸ bz ▸ aU) R,Z6 (·+1) aZ,by change x.1 :: R.support=x.1 :: s.support.map wp;exact Z6 (x.1 :: ·) o⟩
 intro u p hp;have hge3:3<=p.length:=hp.three_le_length;by_contra hne3;have hge4:4<=p.length:=by omega
 by_cases G:m∈p.support
 ·let p':=p.rotate m G
  have bm:p'.IsCycle:=hp.rotate G;have S:p'.length=p.length:=p.length_rotate m G;cases E:p' with
  | nil=>rw[E] at S;simp at S;omega
  | @cons _ v _ P q =>
   rw[E] at bm S;cases C:q.reverse with
   | nil =>
    have bB:q.length=0:=by simpa using Z6 Zo C
    have:(SimpleGraph.Walk.cons P q).length=1:=by simp[bB]
    omega
   | @cons _ w _ bb r_rev =>
    let r:=r_rev.reverse
    have A:q=r.append (SimpleGraph.Walk.cons bb.symm SimpleGraph.Walk.nil):=by
     simpa[r] using Z6 Zf C
    have aX:v≠m:=(K.ne_of_adj P).symm;have aW:w≠m:=(K.ne_of_adj bb).symm;have c:=bm.support_nodup;rw[wB,xG,A,w5,wB,wR,xG] at c
    have bk:v≠w:=λbE=>by
     subst bE;have aV:1<=r.length:=by
      have:(SimpleGraph.Walk.cons P q).length=r.length+2:=by rw[A];simp
      omega
     cases N:r with
     | nil=>rw[N,xN] at aV;omega
     | @cons _ z _ _ s =>rw[N,wB] at c;simp only[List.cons_append,Qe,Qf] at c;exact c.1 (wn s.end_mem_support)
    have n:m∉r.support:=λbD =>
     (xC.mp c).2.2 m bD m (by simp) rfl
    obtain⟨R,aZ,o⟩:=i v w r n;have e:R.IsPath:=SimpleGraph.Walk.IsPath.mk' (by rw[o];exact(xC.mp c).1.map xz)
    have g:a∉R.support:=λh=>by rw[o] at h;rcases QZ.mp h with⟨z,hz,bv⟩;exact n ((wo bv:z=m) ▸ hz)
    have f:b∉R.support:=λh=>by rw[o] at h;rcases QZ.mp h with⟨z,_,t⟩;exact z.2 t
    have hR_len:2<=R.length:=by
     have:(SimpleGraph.Walk.cons P q).length=r.length+2:=by rw[A];simp
     omega
    have k:∀z:{x:V // x≠b},K.Adj m z->z≠m->H.Adj a z.1\/H.Adj b z.1:=by
     intro z bC bu;obtain⟨_,u1,v1,aU,a8,a7⟩:=bC;have bj:v1=z.1:=by
      rcases (qb a b j v1 z.1).mp (a7.trans (qj a b j z.2).symm)
       with h | ⟨_,L⟩ | ⟨_,L⟩
      ·exact h
      ·exact(z.2 L).elim
      ·exact(bu (wo L)).elim
     have bl:u1=a\/u1=b:=by
      rcases (qb a b j u1 a).mp (a8.trans (qg a b j).symm)
       with h | ⟨h1,_⟩ | ⟨h1,_⟩
      ·exact wn h
      ·exact wn h1
      ·exact wm h1
     exact bl.imp (λh=>by subst h;exact bj ▸ aU) (λh=>by subst h;exact bj ▸ aU)
    rcases k v P aX with bq | bo <;>
    rcases k w bb aW with bp | bn
    ·have:=(qv hH (λh=>bk (wo h)) bq bp R e g).1;omega
    ·let M:H.Walk v.1 b:=R.append (SimpleGraph.Walk.cons bn.symm SimpleGraph.Walk.nil)
     have bc:M.IsPath:=SimpleGraph.Walk.IsPath.mk' (by
      simp only[M,w5,wB,wR,xG,xC,Qb]
      exact⟨e.support_nodup,J4,λz hz b' t bd=>by rw[xo] at t;exact f (t ▸ bd ▸ hz)⟩)
     have W:a∉M.support:=by
      simp only[M,w5,wB,wR,xG,Qf,xo,aK]
      exact⟨g,j⟩
     have:=(qv hH v.2 bq d M bc W).1
     simp only[M,x7,xt,xN] at this;omega
    ·let M:H.Walk w.1 b:=R.reverse.append (SimpleGraph.Walk.cons bo.symm SimpleGraph.Walk.nil)
     have bc:M.IsPath:=SimpleGraph.Walk.IsPath.mk' (by
      simp only[M,w5,wB,wR,xG,xC,Qb,xX]
      exact⟨List.nodup_reverse.mpr e.support_nodup,J4,λz hz b' t bd=>by rw[xo] at t;exact f (by rw[Q2] at hz;exact t ▸ bd ▸ hz)⟩)
     have W:a∉M.support:=by
      simp only[M,w5,wB,wR,xG,Qf,xo,xX,Q2,aK]
      exact⟨g,j⟩
     have:=(qv hH w.2 bp d M bc W).1
     simp only[M,x7,xt,xN,Q1] at this;omega
    ·have:=(qv hH (λh=>bk (wo h)) bo bn R e f).1;omega
 ·obtain⟨R,aZ,o⟩:=i u u p G
  have a3:R.IsCycle:=by
   refine⟨⟨⟨?_⟩,by intro hn;simp[hn] at aZ;omega⟩,?_⟩
   ·have aY:∀{x y:{z:V // z≠b}} (s:K.Walk x y) {x' y':V} (R':H.Walk x' y'),R'.support=s.support.map wp->xJ R'=(xJ s).map (Sym2.map wp):=by
     intro x y s;induction s with
     | nil=>intro x' y' R' B;cases R' with | nil=>rfl | cons _ _=>simp at B
     | @cons x y _ _ s ih =>
      intro x' y' R' B;cases R' with
      | nil =>
       have:=Z6 List.length B
       rw[wR,wB,Qt] at this;simp at this
      | @cons _ z' _ _ R'' =>
       have h1:=Z6 List.head? B;have L:=Z6 (λl=>l.tail.head?) B;rw[wB,wB,Qt] at h1 L;have bx:x'=x.1:=by simpa using h1
       have hz:z'=y.1:=by
        have bF:R''.support.head?=s.support.unattach.head?:=by simpa using L
        cases R''<;>cases s<;>simpa using bF
       have a9:R''.support=s.support.map wp:=by
        rw[wB,wB,Qt] at B;exact(List.cons.inj B).2
       rw[xv,xv,Qt,Sym2.map_mk,ih R'' a9,bx,hz]
    rw[aY p R o];exact hp.edges_nodup.map (Sym2.map.injective xz)
   ·rw[show R.support.tail=p.support.tail.map wp by rw[o];cases p.support<;>rfl]
    exact hp.support_nodup.map xz
  have:=hH u.1 R a3;omega
lemma qY [ZV V] {H:ZX V} (S:IsTriCactus H)
 (o:V) (u v:{w:V // w≠o}) (f:u≠v)
 (c:(H.induce {w:V | w≠o}).Reachable u v)
 (i:H.Adj o u.1) (g:H.Adj o v.1) :
 H.Adj u.1 v.1 /\
 ¬ ((H.induce {w:V | w≠o}).deleteEdges {s(u,v)}).Reachable u v /\
 ∀w:{x:V // x≠o},(H.induce {x:V | x≠o}).Reachable u w->H.Adj o w.1 ->w=u\/w=v:=by
 let W:=H.induce {w:V | w≠o}
 have a:∀x y:{w:V // w≠o},x≠y->W.Reachable x y->H.Adj o x.1->H.Adj o y.1 ->H.Adj x.1 y.1:=λx y G hr R N=>by
  obtain⟨p⟩:=hr;let P:=p.toPath.val.map (SimpleGraph.Embedding.induce {w:V | w≠o}).toHom
  have B:P.IsPath:=p.toPath.property.map xz;have e:o∉P.support:=by
   simp only[P,Q8,QZ];rintro⟨z,_,hz⟩;exact z.2 hz
  exact(qv S (λh=>G (wo h)) R N P B e).2
 have b:=a u v f c i g;refine⟨b,?_,?_⟩
 ·intro⟨p⟩
  let q:=p.toPath
  let P:H.Walk u.1 v.1:=(q.val.map (SimpleGraph.Hom.ofLE (deleteEdges_le _))).map
   (SimpleGraph.Embedding.induce {w:V | w≠o}).toHom
  have B:P.IsPath:=(q.property.map (λ_ _ h=>h)).map xz;have e:o∉P.support:=by
   intro hm;have l:∀{x y:{w:V | w≠o}} (s:(W.deleteEdges {s(u,v)}).Walk x y),
    o∉((s.map (SimpleGraph.Hom.ofLE (deleteEdges_le _))).map
     (SimpleGraph.Embedding.induce {w:V | w≠o}).toHom).support:=by
    intro x y s;induction s with
    | @nil x'=>simp[x'.2.symm]
    | @cons x' y' _ _ _ ih =>simp only[Zc,wB,QS,aK];exact⟨x'.2.symm,ih⟩
   exact l q.val hm
  have h1:=(qv S (λh=>f (wo h)) i g P B e).1;have j:∀{x y:{w:V | w≠o}} (s:(W.deleteEdges {s(u,v)}).Walk x y),
   ((s.map (SimpleGraph.Hom.ofLE (deleteEdges_le _))).map
    (SimpleGraph.Embedding.induce {w:V | w≠o}).toHom).length=s.length:=by
   intro x y s;induction s with | nil=>rfl | cons _ _ ih=>exact Z6 (·+1) ih
  have n:q.val.length=1:=(j q.val).symm.trans h1;cases m:q.val with
  | nil=>simp[m] at n
  | @cons _ _ _ C r =>
   cases r with
   | nil=>have A:=(xO.mp C).2;simp at A
   | cons _ _=>simp[m] at n
 ·intro w M k
  by_contra d;push Not at d;have L:=a v w d.2.symm (c.symm.trans M) g k;let P:H.Walk u.1 w.1:=SimpleGraph.Walk.cons b (SimpleGraph.Walk.cons L SimpleGraph.Walk.nil)
  have B:P.IsPath:=⟨⟨by
   simp only[P,xv,Qk,Qe,xo,QL,Jt,Qz]
   refine⟨λhe=>?_,not_false⟩;rcases xg.mp he with⟨h,_⟩ | ⟨h,_⟩
   ·exact f (wo h)
   ·exact d.1 (wo (Eq.symm h))⟩,by
   simp only[P,wB,wR,Qe,QS,Qz,QL,Jw,aK,Jt]
   exact⟨⟨λh=>f (wo h),λh=>d.1 (wo (Eq.symm h))⟩,⟨λh=>d.2 (wo (Eq.symm h)),not_false⟩⟩⟩
  have e:o∉P.support:=by
   simp[P,H.ne_of_adj i,H.ne_of_adj g,H.ne_of_adj k]
  have t:=(qv S (λh=>d.1.symm (wo h)) i k P B e).1;simp[P] at t
end CactusGraph
section Gluing
variable {V E:Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
private noncomputable def zj (G:vk V E) (q:ℝ) (z:E->ℝ) (i j o:V):ℝ :=G.vm q z (λA=>G.Y A o i/\¬ G.Y A i j)/G.vm q z (λA=>¬ G.Y A i j)
private noncomputable def zi (G:vk V E) (q:ℝ) (z:E->ℝ) (i j o:V):ℝ :=G.vm q z (λA=>G.Y A o j/\¬ G.Y A i j)/G.vm q z (λA=>¬ G.Y A i j)
private noncomputable def mG (G:vk V E) (q:ℝ) (z:E->ℝ) (i j o:V) (a:i≠j):ℝ :=
 (G.I G.O i j a).vm q z
  (λA=>(G.I G.O i j a).Y A (qa i j a o) (qa i j a i))
private def jQ (G:vk V E) (q:ℝ) (z:E->ℝ) (i j o:V) (a:i≠j):Prop :=M3 q (zj G q z i j o) (zi G q z i j o) (mG G q z i j o a)
lemma zY (G:vk V E) (q:ℝ) (z:E->ℝ)
 (k:0<q) (N:∀g∈G.O,0<=z g)
 (i j o:V) (a:i≠j) (r:o≠i) (n:o≠j) :
 mG G q z i j o a<1:=by
 classical
 let K:=G.I G.O i j a
 have M:=K.Q q z k N;unfold mG vm;rw[JT M];have b:qa i j a o≠qa i j a i:=λh=>by
  rcases (qb i j a o i).mp h with h | ⟨_,h⟩ | ⟨h,_⟩
  ·exact r h
  ·exact a h
  ·exact n h
 have e:∅∈(aP K.O):=vV _;have d:¬ K.Y ∅ (qa i j a o) (qa i j a i):=λ⟨p⟩=>by
  have f:∀{u v:{v:V // v≠j}},(K.s ∅).Walk u v->u≠v->False:=λw B=>by cases w with | nil=>exact B rfl | @cons _ _ _ h _=>rcases h with⟨_,_,L,_⟩;simp at L
  exact f p b
 have t:∀A∈(aP K.O),0<=K.w q z A:=λA m =>
  Z2 (JC k.le _) (v8 λg L=>N g (vx.mp m L))
 have c:0<K.w q z ∅:=by unfold w;simp[JY k]
 unfold vl Z;rw[vT,<- v7 _ _ e];have l:(aP K.O).filter (λA=>K.Y A (qa i j a o) (qa i j a i)) ⊆(aP K.O).erase ∅:=λA m=>by rcases vw.mp m with⟨R,P⟩;exact vC.mpr ⟨λh=>d (h ▸ P),R⟩
 have C:=xs l λA m _=>t A (vL m);linarith [c,C]
open scoped Classical in
lemma q3 (G:vk V E) (m l:ZW E)
 (z v:ZW V) (hU:z∪v=wq)
 (a6:∀g∈m,G.x g∈z/\G.y g∈z)
 (a5:∀g∈l,G.x g∈v/\G.y g∈v) :
 let S:=z∩v;G.vn (m∪l)+wl V +(S.image (aO (G.s m))).card +(S.image (aO (G.s l))).card =
  G.vn m+G.vn l+S.card +(S.image (aO (G.s (m∪l)))).card:=by
 classical
 intro S;have o:∀(A:ZW E) (W:ZW V),(∀g∈A,G.x g∈W/\G.y g∈W) ->∀x y:V,G.Y A x y->x∉W->x=y:=by
  intro A W hA x y ⟨p⟩ hx;cases p with
  | nil=>rfl
  | @cons _ _ _ aW _ =>rcases aW with⟨_,g,hg,n⟩;exact(hx (n.elim (λ⟨h1,_⟩=>h1 ▸ (hA g hg).1) (λ⟨_,h2⟩=>h2 ▸ (hA g hg).2))).elim
 have L:∀(A:ZW E) (W:ZW V),(∀g∈A,G.x g∈W/\G.y g∈W) ->G.vn A=(W.image (aO (G.s A))).card+(wl V-W.card):=by
  intro A W hA;let CW:=W.image (aO (G.s A))
  let f:{c // c∈CW} ⊕ {x:V // x∉W}->(aN (G.s A)) :=Sum.elim wp (λx=>(aO (G.s A)) x.1)
  have bd:wH f:=⟨by
   intro a b u;cases a with
   | inl c1=>cases b with
    | inl c2=>congr 1;exact wo u
    | inr x2 =>
     rcases vH.mp c1.2 with⟨w,bo,bm⟩
     have:=o A W hA x2.1 w (ZS.eq.mp (u.symm.trans bm.symm)) x2.2
     exact(x2.2 (this ▸ bo)).elim
   | inr x1=>cases b with
    | inl c2 =>
     rcases vH.mp c2.2 with⟨w,bo,bm⟩
     have:=o A W hA x1.1 w (ZS.eq.mp (u.trans bm.symm)) x1.2
     exact(x1.2 (this ▸ bo)).elim
    | inr x2=>congr 1;exact wo (o A W hA x1.1 x2.1 (ZS.eq.mp u) x1.2),
   λc=>by
    induction c using ZS.ind with | _ x =>
    by_cases hx:x∈W
    ·exact⟨Sum.inl ⟨(aO (G.s A)) x,vB _ hx⟩,rfl⟩
    ·exact⟨Sum.inr ⟨x,hx⟩,rfl⟩⟩
  unfold vn;rw[<- wP (wD f bd),wu,xh,wV,wC,wV]
 have aU:∀(i k:ZW E) (e j:ZW V),(∀g∈i,G.x g∈e/\G.y g∈e) ->(∀g∈k,G.x g∈j/\G.y g∈j) ->∀x y:V,G.Y (i∪k) x y ->(∀s∈e∩j,¬ G.Y (i∪k) x s) ->x∈e->y∈e/\G.Y i x y:=by
  intro i k e j be aX x y ⟨p⟩ bO R;have bn:∀a b:V,(G.s (i∪k)).Walk a b ->a∈e->(∀s∈e∩j,¬ G.Y (i∪k) a s) ->b∈e/\G.Y i a b:=by
   intro a b w;induction w with
   | nil=>intro ha _;exact⟨ha,ZU.refl _⟩
   | @cons a b _ aW _ ih =>
    intro ha bz;rcases aW with⟨u,g,bh,n⟩;have bg:G.Y (i∪k) a b:=ws ⟨u,g,bh,n⟩;have bP:∀s∈e∩j,¬ G.Y (i∪k) b s :=λs hs hr=>bz s hs (bg.trans hr)
    rcases vG.mp bh with a4 | bc
    ·have br:=n.elim (λ⟨_,h⟩=>h ▸ (be g a4).2) (λ⟨h,_⟩=>h ▸ (be g a4).1)
     obtain⟨bA,hr⟩:=ih br bP;exact⟨bA,(ws (G:=G.s i) ⟨u,g,a4,n⟩).trans hr⟩
    ·have bs:=n.elim (λ⟨h,_⟩=>h ▸ (aX g bc).1) (λ⟨_,h⟩=>h ▸ (aX g bc).2)
     exact(bz a (vJ.mpr ⟨ha,bs⟩) (ZU.refl _)).elim
  exact bn x y p R bO
 have bk:∀(i k:ZW E) (e j:ZW V),(∀g∈i,G.x g∈e/\G.y g∈e) ->(∀g∈k,G.x g∈j/\G.y g∈j) ->∀a b:V,(G.s (i∪k)).Walk a b ->a∈e->b∈e∩j->∃s'∈e∩j,G.Y i a s':=by
  intro i k e j be aX a b w;induction w with
  | @nil a'=>intro _ hb;exact⟨a',hb,ZU.refl _⟩
  | @cons a b _ aW _ ih =>
   intro ha hb;rcases aW with⟨u,g,bh,n⟩;rcases vG.mp bh with a4 | bc
   ·have br:=n.elim (λ⟨_,h⟩=>h ▸ (be g a4).2) (λ⟨h,_⟩=>h ▸ (be g a4).1)
    obtain⟨s',a9,hr⟩:=ih br hb;exact⟨s',a9,(ws (G:=G.s i) ⟨u,g,a4,n⟩).trans hr⟩
   ·have bs:=n.elim (λ⟨h,_⟩=>h ▸ (aX g bc).1) (λ⟨_,h⟩=>h ▸ (aX g bc).2)
    exact⟨a,vJ.mpr ⟨ha,bs⟩,ZU.refl _⟩
 let t:=(aO (G.s m))
 let r:=(aO (G.s l))
 let d:=(aO (G.s (m∪l)))
 let O1:=(z.image t) \ (S.image t)
 let O2:=(v.image r) \ (S.image r)
 let OU:=(Finset.univ.image d) \ (S.image d)
 let φ:{c // c∈O1} ⊕ {c // c∈O2}->{c // c∈OU} :=
  Sum.elim
   (λ⟨c,hc⟩=>⟨xn d (λ_ _ h=>ZS.eq.mpr
    (G.J vN h)) c,by rcases vz.mp hc with⟨bC,C⟩;rcases vH.mp bC with⟨x,R,rfl⟩;refine vz.mpr ⟨vB _ (vF x),λhm=>?_⟩;rcases vH.mp hm with⟨s,a3,aZ⟩;obtain⟨p⟩:=ZS.eq.mp aZ.symm;obtain⟨s',a9,bN⟩:=bk m l z v a6 a5 x s p R a3;exact C (vH.mpr ⟨s',a9,ZS.eq.mpr bN.symm⟩)⟩)
   (λ⟨c,hc⟩=>⟨xn d (λ_ _ h=>ZS.eq.mpr
    (G.J vR h)) c,by rcases vz.mp hc with⟨bB,C⟩;rcases vH.mp bB with⟨x,aY,rfl⟩;refine vz.mpr ⟨vB _ (vF x),λhm=>?_⟩;rcases vH.mp hm with⟨s,a3,aZ⟩;have bL:G.Y (l∪m) x s:=(kl m l) ▸ ZS.eq.mp aZ.symm;obtain⟨p⟩:=bL;obtain⟨s',a9,bM⟩:=bk l m v z a5 a6 x s p aY (wh z v ▸ a3);exact C (vH.mpr ⟨s',vJ.mpr (vJ.mp a9).symm,ZS.eq.mpr bM.symm⟩)⟩)
 have B:∀x:V,d x∉S.image d->∀s∈S,¬ G.Y (m∪l) x s :=λx hx s hs hr=>hx (vH.mpr ⟨s,hs,ZS.eq.mpr hr.symm⟩)
 have bd:wH φ:=⟨by
  intro a b u;have hv:=Z6 wp u;cases a with
  | inl c1=>cases b with
   | inl c2 =>
    rcases vH.mp (vz.mp c1.2).1 with⟨x,R,q⟩;rcases vH.mp (vz.mp c2.2).1 with⟨y,_,M⟩;have P:d x∉S.image d:=by
     have:(φ (Sum.inl c1)).1=d x:=by dsimp[φ];rw[<- q];rfl
     rw[<- this];exact(vz.mp (φ (Sum.inl c1)).2).2
    have N:G.Y (m∪l) x y:=ZS.eq.mp (by dsimp[φ] at hv;rw[<- q,<-M] at hv;exact hv)
    congr 1;apply wo;rw[<- q,<-M];exact ZS.eq.mpr (aU m l z v a6 a5 x y N (B x P) R).2
   | inr c2 =>
    rcases vH.mp (vz.mp c1.2).1 with⟨x,R,q⟩;rcases vH.mp (vz.mp c2.2).1 with⟨y,bl,M⟩;have P:d x∉S.image d:=by
     have:(φ (Sum.inl c1)).1=d x:=by dsimp[φ];rw[<- q];rfl
     rw[<- this];exact(vz.mp (φ (Sum.inl c1)).2).2
    have N:G.Y (m∪l) x y:=ZS.eq.mp (by dsimp[φ] at hv;rw[<- q,<-M] at hv;exact hv)
    exact(B x P y (vJ.mpr ⟨(aU m l z v a6 a5 x y N (B x P) R).1,bl⟩) N).elim
  | inr c1=>cases b with
   | inl c2 =>
    rcases vH.mp (vz.mp c1.2).1 with⟨x,aY,q⟩;rcases vH.mp (vz.mp c2.2).1 with⟨y,bK,M⟩;have P:d x∉S.image d:=by
     have:(φ (Sum.inr c1)).1=d x:=by dsimp[φ];rw[<- q];rfl
     rw[<- this];exact(vz.mp (φ (Sum.inr c1)).2).2
    have N:G.Y (l∪m) x y:=(kl m l) ▸ ZS.eq.mp (by dsimp[φ] at hv;rw[<- q,<-M] at hv;exact hv)
    have bb:∀s∈v∩z,¬ G.Y (l∪m) x s:=λs hs hr =>
     B x P s (vJ.mpr (vJ.mp hs).symm) (kl l m ▸ hr)
    have bl:=(aU l m v z a5 a6 x y N bb aY).1;exact(B x P y (vJ.mpr ⟨bK,bl⟩) (kl l m ▸ N)).elim
   | inr c2 =>
    rcases vH.mp (vz.mp c1.2).1 with⟨x,aY,q⟩;rcases vH.mp (vz.mp c2.2).1 with⟨y,_,M⟩;have P:d x∉S.image d:=by
     have:(φ (Sum.inr c1)).1=d x:=by dsimp[φ];rw[<- q];rfl
     rw[<- this];exact(vz.mp (φ (Sum.inr c1)).2).2
    have N:G.Y (l∪m) x y:=(kl m l) ▸ ZS.eq.mp (by dsimp[φ] at hv;rw[<- q,<-M] at hv;exact hv)
    have bb:∀s∈v∩z,¬ G.Y (l∪m) x s:=λs hs hr =>
     B x P s (vJ.mpr (vJ.mp hs).symm) (kl l m ▸ hr)
    congr 1;apply wo;rw[<- q,<-M];exact ZS.eq.mpr (aU l m v z a5 a6 x y N bb aY).2,
  λ⟨c,hc⟩=>by
   rcases vz.mp hc with⟨bQ,C⟩;rcases vH.mp bQ with⟨x,_,rfl⟩;rcases vG.mp (hU ▸ vF x) with R | aY
   ·refine⟨Sum.inl ⟨t x,vz.mpr ⟨vB _ R,λhm=>?_⟩⟩,rfl⟩
    rcases vH.mp hm with⟨s,a3,aZ⟩;exact C (vH.mpr ⟨s,a3,ZS.eq.mpr
     (G.J vN (ZS.eq.mp aZ))⟩)
   ·refine⟨Sum.inr ⟨r x,vz.mpr ⟨vB _ aY,λhm=>?_⟩⟩,rfl⟩
    rcases vH.mp hm with⟨s,a3,aZ⟩;exact C (vH.mpr ⟨s,a3,ZS.eq.mpr
     (G.J vR (ZS.eq.mp aZ))⟩)⟩
 have bt:O1.card+O2.card=OU.card:=by
  simpa[xh,wV] using xR (wD φ bd)
 have bU:=kw (kz (f:=t) (s₁:=S) (s₂:=z) kV);have bT:=kw (kz (f:=r) (s₁:=S) (s₂:=v) ke);have bS:=kw (kz (f:=d) (s₁:=S) (s₂:=wq) (xe S));have bj:G.vn (m∪l)=(Finset.univ.image d).card:=by
  unfold vn;let:ZY (aN (G.s (m∪l))):=wM _;rw[wu,show Finset.univ.image d=wq by
   ext c;simp only[vH,vF,Jg,iff_true];induction c using ZS.ind with | _ x=>exact⟨x,rfl⟩,
   kH]
 have bC:=L m z a6;have bB:=L l v a5;have hUV:z.card+v.card=wl V+S.card:=by
  have h:=Q0 z v;rw[hU,kH] at h;exact h.symm
 have h1le:z.card<=wl V:=kt z;have h2le:v.card<=wl V:=kt v;have bF:OU.card+(S.image d).card=G.vn (m∪l):=by rw[bS,<-bj]
 have bV:(z.image t).card+(v.image r).card+(S.image d).card =G.vn (m∪l)+(S.image t).card+(S.image r).card:=by
  calc (z.image t).card+(v.image r).card+(S.image d).card
   =(O1.card+(S.image t).card)+(O2.card+(S.image r).card)+(S.image d).card:=by rw[bU,bT]
   _=(O1.card+O2.card+(S.image d).card)+(S.image t).card+(S.image r).card:=by ring
   _=(OU.card+(S.image d).card)+(S.image t).card+(S.image r).card:=by rw[bt]
   _=G.vn (m∪l)+(S.image t).card+(S.image r).card:=by rw[bF]
 dsimp only[t,r,d] at bV;omega
omit [Fintype V] in
lemma qS (G:vk V E) (r q:ZW E)
 (P N:ZW V) (l:∀g∈r,G.x g∈P/\G.y g∈P)
 (k:∀g∈q,G.x g∈N/\G.y g∈N)
 (s t:V) (hs:s∈P∩N) (ht:t∈P∩N) :
 let S:=P∩N
 let R:S->S->Prop:=λx y=>G.Y r x.1 y.1\/G.Y q x.1 y.1;G.Y (r∪q) s t ↔ w6 R ⟨s,hs⟩ ⟨t,ht⟩:=by
 intro S R;constructor
 ·rintro⟨p⟩
  have v:∀(a b:V),(G.s (r∪q)).Walk a b ->(∀ha:a∈P,∀C:b∈S,∃z:S,G.Y r a z.1/\w6 R z ⟨b,C⟩) /\(∀ha:a∈N,∀C:b∈S,∃z:S,G.Y q a z.1/\w6 R z ⟨b,C⟩):=by
   intro a b w;induction w with
   | @nil a =>
    exact⟨λ_ C=>⟨⟨a,C⟩,ZU.refl _,xQ _⟩,λ_ C=>⟨⟨a,C⟩,ZU.refl _,xQ _⟩⟩
   | @cons a b c aU _ ih =>
    rcases aU with⟨o,g,W,d⟩;constructor
    ·intro M j
     rcases vG.mp W with i | f
     ·have B:=d.elim (λ⟨_,h⟩=>h ▸ (l g i).2) (λ⟨h,_⟩=>h ▸ (l g i).1)
      obtain⟨z,m,e⟩:=ih.1 B j;exact⟨z,(ws (G:=G.s r) ⟨o,g,i,d⟩).trans m,e⟩
     ·have L:=d.elim (λ⟨h,_⟩=>h ▸ (k g f).1) (λ⟨_,h⟩=>h ▸ (k g f).2)
      have A:=d.elim (λ⟨_,h⟩=>h ▸ (k g f).2) (λ⟨h,_⟩=>h ▸ (k g f).1);obtain⟨z,u,e⟩:=ih.2 A j;have n:a∈S:=vJ.mpr ⟨M,L⟩;exact⟨⟨a,n⟩,ZU.refl _,
       wK ⟨a,n⟩ z ⟨c,j⟩
        (wS _ _ (wm ((ws (G:=G.s q) ⟨o,g,f,d⟩).trans u))) e⟩
    ·intro L j
     rcases vG.mp W with i | f
     ·have M:=d.elim (λ⟨h,_⟩=>h ▸ (l g i).1) (λ⟨_,h⟩=>h ▸ (l g i).2)
      have B:=d.elim (λ⟨_,h⟩=>h ▸ (l g i).2) (λ⟨h,_⟩=>h ▸ (l g i).1);obtain⟨z,m,e⟩:=ih.1 B j;have n:a∈S:=vJ.mpr ⟨M,L⟩;exact⟨⟨a,n⟩,ZU.refl _,
       wK ⟨a,n⟩ z ⟨c,j⟩
        (wS _ _ (wn ((ws (G:=G.s r) ⟨o,g,i,d⟩).trans m))) e⟩
     ·have A:=d.elim (λ⟨_,h⟩=>h ▸ (k g f).2) (λ⟨h,_⟩=>h ▸ (k g f).1)
      obtain⟨z,u,e⟩:=ih.2 A j;exact⟨z,(ws (G:=G.s q) ⟨o,g,f,d⟩).trans u,e⟩
  obtain⟨z,m,e⟩:=(v s t p).1 (vJ.mp hs).1 ht;exact wK ⟨s,hs⟩ z ⟨t,ht⟩ (wS _ _ (wn m)) e
 ·intro aY
  suffices ∀x y:S,w6 R x y->G.Y (r∪q) x.1 y.1 from this ⟨s,hs⟩ ⟨t,ht⟩ aY;intro x y aX;induction aX with
  | rel x y h=>exact h.elim (G.J vN) (G.J vR)
  | refl _=>exact ZU.refl _
  | symm _ _ _ ih=>exact ih.symm
  | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
end Gluing
section GluingCorollaries
variable {V E:Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
open scoped Classical in
lemma qz (G:vk V E) (k f:ZW E)
 (m l:ZW V) (P:m∪l=wq)
 (L:∀g∈k,G.x g∈m/\G.y g∈m)
 (C:∀g∈f,G.x g∈l/\G.y g∈l)
 {i j:V} (v:i≠j) (q:m∩l={i,j}) :
 (G.Y (k∪f) i j ↔ G.Y k i j\/G.Y f i j) /\
 G.vn (k∪f)+wl V =G.vn k+G.vn f+(if G.Y k i j/\G.Y f i j then 1 else 0):=by
 classical
 have z:i∈m∩l:=by rw[q];simp
 have u:j∈m∩l:=by rw[q];simp
 have d:G.Y (k∪f) i j ↔ G.Y k i j\/G.Y f i j:=by
  have r:=qS G k f m l L C i j z u;dsimp only at r;rw[r];constructor
  ·intro h
   by_contra t;have n:∀x y:↥(m∩l),w6 (λa b=>G.Y k a.1 b.1\/G.Y f a.1 b.1) x y->x=y:=by
    intro x y N;induction N with
    | rel a b B =>
     have p:a.1=i\/a.1=j:=by simpa[q] using a.2
     have o:b.1=i\/b.1=j:=by simpa[q] using b.2
     rcases p with p | p<;>rcases o with o | o
     ·exact wo (p.trans o.symm)
     ·exact(t (by rwa [p,o] at B)).elim
     ·exact(t ((by rwa [p,o] at B:G.Y k j i\/G.Y f j i).imp wF wF)).elim
     ·exact wo (p.trans o.symm)
    | refl _=>rfl
    | symm _ _ _ ih=>exact ih.symm
    | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
   exact v (Z6 wp (n ⟨i,z⟩ ⟨j,u⟩ h))
  ·exact λh=>wS _ _ h
 have c:∀(A:ZW E),
  ((m∩l).image (aO (G.s A))).card =if G.Y A i j then 1 else 2:=λA=>by
  rw[q,kS,kW];by_cases M:G.Y A i j
  ·simp only[Jf M,ZS.eq.mpr M,Finset.pair_eq_singleton,kP]
  ·rw[Je M,kI (λh=>M (ZS.eq.mp h))]
 have e:=q3 G k f m l P L C;dsimp only at e;rw[c k,c f,c (k∪f),d,q,kI v] at e;refine⟨d,?_⟩;by_cases S:G.Y k i j<;>by_cases R:G.Y f i j<;>simp[S,R] at e ⊢<;>omega
lemma zJ {α:Type*} [ZV α] {x y z:α}
 (a:x≠y) (b:z=x\/z=y):({x,y,z}:ZW α).card=2:=by
 rcases b with rfl | rfl
 ·rw[show ({z,y,z}:ZW α)={z,y} by ext c;simp[Vk],kI a]
 ·rw[show ({x,z,z}:ZW α)={x,z} by ext c;simp,kI a]
open scoped Classical in
lemma zq (G:vk V E) (d c:ZW E)
 (m l:ZW V) (hU:m∪l=wq)
 (bb:∀g∈d,G.x g∈m/\G.y g∈m)
 (ba:∀g∈c,G.x g∈l/\G.y g∈l)
 {i j o:V} (a4:i≠j) (a3:o≠i) (aZ:o≠j)
 (hI:m∩l={i,j,o})
 (p:¬ G.Y d i j) (n:¬ G.Y c i j) :
 (G.Y (d∪c) i j ↔ (G.Y d o i/\G.Y c o j)\/(G.Y d o j/\G.Y c o i)) /\
 (¬ G.Y (d∪c) i j ->(G.Y (d∪c) o i ↔ G.Y d o i\/G.Y c o i) /\(G.Y (d∪c) o j ↔ G.Y d o j\/G.Y c o j) /\
  G.vn (d∪c)+wl V =
   G.vn d+G.vn c +(if (G.Y d o i/\G.Y c o i)\/(G.Y d o j/\G.Y c o j) then 1 else 0)):=by
 classical
 have aY:i∈m∩l:=by rw[hI];simp
 have aX:j∈m∩l:=by rw[hI];simp
 have aW:o∈m∩l:=by rw[hI];simp
 let R:↥(m∩l)->↥(m∩l)->Prop:=λa b=>G.Y d a.1 b.1\/G.Y c a.1 b.1
 have v:¬ (G.Y d o i/\G.Y d o j):=λ⟨a,b⟩=>p (a.symm.trans b);have u:¬ (G.Y c o i/\G.Y c o j):=λ⟨a,b⟩=>n (a.symm.trans b);have f:G.Y (d∪c) i j ↔
  (G.Y d o i/\G.Y c o j)\/(G.Y d o j/\G.Y c o i):=by
  have C:=qS G d c m l bb ba i j aY aX;dsimp only at C;rw[C];constructor
  ·intro h;by_contra e;push Not at e
   let k:↥(m∩l)->Bool:=λx =>
    if x.1=j then true
    else if x.1=o/\(G.Y d o j\/G.Y c o j) then true
    else false
   have r:∀a b:↥(m∩l),w6 R a b->k a=k b:=by
    intro a b a5;induction a5 with
    | rel a b q =>
     have P:a.1=i\/a.1=j\/a.1=o:=by simpa[hI] using a.2
     have N:b.1=i\/b.1=j\/b.1=o:=by simpa[hI] using b.2
     rcases P with P | P | P<;>rcases N with N | N | N <;>
      simp[R,k,P,N,a4,aZ,a3.symm,aZ.symm] at q ⊢
     ·exact(q.elim p n).elim
     ·rcases q with q | q
      ·by_cases S:G.Y c o j
       ·exact(e.1 q.symm S).elim
       ·by_cases W:G.Y d o j
        ·exact(v ⟨q.symm,W⟩).elim
        ·simp[W,S]
      ·by_cases W:G.Y d o j
       ·exact(e.2 W q.symm).elim
       ·by_cases S:G.Y c o j
        ·exact(u ⟨q.symm,S⟩).elim
        ·simp[W,S]
     ·exact(q.elim (λh=>p h.symm) (λh=>n h.symm)).elim
     ·exact q.imp wF wF
     ·rcases q with q | q
      ·by_cases W:G.Y d o j
       ·exact(v ⟨q,W⟩).elim
       ·by_cases S:G.Y c o j
        ·exact(e.1 q S).elim
        ·simp[W,S]
      ·by_cases W:G.Y d o j
       ·exact(e.2 W q).elim
       ·by_cases S:G.Y c o j
        ·exact(u ⟨q,S⟩).elim
        ·simp[W,S]
     ·exact q
    | refl _=>rfl
    | symm _ _ _ ih=>exact ih.symm
    | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
   have bh:=r ⟨i,aY⟩ ⟨j,aX⟩ h;simp[k,a4,a3.symm] at bh
  ·rintro(⟨W,S⟩ | ⟨W,S⟩)
   ·exact wK (⟨i,aY⟩:↥(m∩l)) (⟨o,aW⟩:↥(m∩l)) (⟨j,aX⟩:↥(m∩l))
     (wS _ _ (wn W.symm)) (wS _ _ (wm S))
   ·exact wK (⟨i,aY⟩:↥(m∩l)) (⟨o,aW⟩:↥(m∩l)) (⟨j,aX⟩:↥(m∩l))
     (wS _ _ (wm S.symm)) (wS _ _ (wn W))
 refine⟨f,λz=>?_⟩;have W:=λbf be=>z (f.mpr (wn ⟨bf,be⟩));have S:=λbf be=>z (f.mpr (wm ⟨bf,be⟩));have M:G.Y (d∪c) o i ↔ G.Y d o i\/G.Y c o i:=by
  refine⟨λq=>?_,λh=>h.elim (G.J vN) (G.J vR)⟩;have C:=qS G d c m l bb ba o i aW aY;dsimp only at C;rw[C] at q;by_contra e;push Not at e;let k:↥(m∩l)->Bool:=λx=>if x.1=i then true else false
  have r:∀a b:↥(m∩l),w6 R a b->k a=k b:=by
   intro a b a5;induction a5 with
   | rel a b h =>
    have P:a.1=i\/a.1=j\/a.1=o:=by simpa[hI] using a.2
    have N:b.1=i\/b.1=j\/b.1=o:=by simpa[hI] using b.2
    rcases P with P | P | P<;>rcases N with N | N | N <;>
     simp[R,k,P,N,a3,a4.symm] at h ⊢
    ·exact(h.elim p n).elim
    ·exact(h.elim (λh'=>e.1 h'.symm) (λh'=>e.2 h'.symm)).elim
    ·exact(h.elim (λh'=>p h'.symm) (λh'=>n h'.symm)).elim
    ·exact(h.elim e.1 e.2).elim
   | refl _=>rfl
   | symm _ _ _ ih=>exact ih.symm
   | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
  have:=r ⟨o,aW⟩ ⟨i,aY⟩ q;simp[k,a3] at this
 have L:G.Y (d∪c) o j ↔ G.Y d o j\/G.Y c o j:=by
  refine⟨λq=>?_,λh=>h.elim (G.J vN) (G.J vR)⟩;have C:=qS G d c m l bb ba o j aW aX;dsimp only at C;rw[C] at q;by_contra e;push Not at e;let k:↥(m∩l)->Bool:=λx=>if x.1=j then true else false
  have r:∀a b:↥(m∩l),w6 R a b->k a=k b:=by
   intro a b a5;induction a5 with
   | rel a b h =>
    have P:a.1=i\/a.1=j\/a.1=o:=by simpa[hI] using a.2
    have N:b.1=i\/b.1=j\/b.1=o:=by simpa[hI] using b.2
    rcases P with P | P | P<;>rcases N with N | N | N <;>
     simp[R,k,P,N,a4,aZ] at h ⊢
    ·exact(h.elim p n).elim
    ·exact(h.elim (λh'=>p h'.symm) (λh'=>n h'.symm)).elim
    ·exact(h.elim (λh'=>e.1 h'.symm) (λh'=>e.2 h'.symm)).elim
    ·exact(h.elim e.1 e.2).elim
   | refl _=>rfl
   | symm _ _ _ ih=>exact ih.symm
   | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
  have:=r ⟨o,aW⟩ ⟨j,aX⟩ q;simp[k,aZ] at this
 have t:∀(A:ZW E),¬ G.Y A i j ->
  ((m∩l).image (aO (G.s A))).card =if G.Y A o i\/G.Y A o j then 2 else 3:=λA bg=>by
  rw[hI,kS,kS,kW];set ci:=(aO (G.s A)) i;set cj:=(aO (G.s A)) j;set co:=(aO (G.s A)) o;have B:ci≠cj :=λh=>bg (ZS.eq.mp h)
  by_cases bd:G.Y A o i
  ·rw[Jf (wn bd)]
   convert zJ B (wn (ZS.eq.mpr bd))
  ·by_cases bc:G.Y A o j
   ·rw[Jf (wm bc)]
    convert zJ B (wm (ZS.eq.mpr bc))
   ·rw[Je (λh=>h.elim bd bc)]
    have a8:ci≠co :=λh=>bd (ZS.eq.mp h).symm
    have a7:cj≠co :=λh=>bc (ZS.eq.mp h).symm
    rw[kd (by simp[B,a8]),kd (by simp[a7]),kP]
 have a9:(m∩l).card=3:=by
  rw[hI,kd (by simp[a4,a3.symm]),kd (by simp[aZ.symm]),kP]
 have aU:=q3 G d c m l hU bb ba;dsimp only at aU;rw[t d p,t c n,t (d∪c) z,M,L,a9] at aU;refine⟨M,L,?_⟩;by_cases a1:G.Y d o i<;>by_cases a2:G.Y d o j <;>
 by_cases b1:G.Y c o i<;>by_cases b2:G.Y c o j
 all_goals try exact(v ⟨a1,a2⟩).elim
 all_goals try exact(u ⟨b1,b2⟩).elim
 all_goals try exact(W a1 b2).elim
 all_goals try exact(S a2 b1).elim
 all_goals (simp[a1,a2,b1,b2] at aU ⊢;omega)
lemma qc {l k:ZW E} (j:Disjoint l k) (f:ZW E->ℝ) :
 ∑ A∈(aP (l∪k)),f A=∑ t∈(aP l),∑ r∈(aP k),f (t∪r):=by
 rw[<- sum_product'];symm;refine kg (λp _=>p.1∪p.2)
  (λ⟨_,_⟩ n=>vx.mpr (ww
   (vx.mp (vA.mp n).1)
   (vx.mp (vA.mp n).2)))
  (λ⟨t,r⟩ q ⟨B1,B2⟩ o b=>by
   have i:=vx.mp (vA.mp q).1;have e:=vx.mp (vA.mp q).2;have d:=vx.mp (vA.mp o).1;have c:=vx.mp (vA.mp o).2;apply xx
   ·ext g;have:=wW.mp b g;simp only[vG] at this
    exact⟨λh=>(this.mp (wn h)).elim id (λa=>(vM.mp j (i h) (c a)).elim),λh=>(this.mpr (wn h)).elim id (λa=>(vM.mp j (d h) (e a)).elim)⟩
   ·ext g;have:=wW.mp b g;simp only[vG] at this
    exact⟨λh=>(this.mp (wm h)).elim (λa=>(vM.mp j (d a) (e h)).elim) id,λh=>(this.mpr (wm h)).elim (λa=>(vM.mp j (i a) (c h)).elim) id⟩)
  (λA u=>⟨(A∩l,A∩k),vA.mpr
   ⟨vx.mpr ke,vx.mpr ke⟩,by
   ext g;simp only[vG,vJ];exact⟨λh=>h.elim x9 x9,λm=>(vG.mp (vx.mp u m)).imp (λh=>⟨m,h⟩) (λh=>⟨m,h⟩)⟩⟩)
  (λ_ _=>rfl)
end GluingCorollaries
section BridgeAndTriangle
variable {V E:Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
lemma zr (G:vk V E) (e d:ZW E)
 (c b:ZW V) (i:c∪b=wq)
 (h:∀g∈e,G.x g∈c/\G.y g∈c)
 (f:∀g∈d,G.x g∈b/\G.y g∈b)
 (r:V) (j:c∩b={r}) :
 G.vn (e∪d)+wl V=G.vn e+G.vn d:=by
 have a:=q3 G e d c b i h f;simp[j] at a;omega
lemma js {W E':Type*} [ZY W] [ZV W] [ZV E']
 (G:vk W E') (q:ℝ) (z:E'->ℝ) (b:0<q) (i j:W) (a:i≠j) :
 (G.I G.O i j a).vl q z =G.vl q z+(q⁻¹ - 1)*G.Z q z (λA=>¬ G.Y A i j):=by
 classical
 unfold vl Z;rw[vT,vT,vE,vK,<-vO]
 refine vy rfl λA _=>?_;rw[qR G G.O i j a q b z A];by_cases c:G.Y A i j<;>(simp[c];try ring)
lemma zC {W E':Type*} [ZY W] [ZV W] [ZV E']
 (G:vk W E') (q:ℝ) (z:E'->ℝ) (a:0<q) (b:∀g∈G.O,0<=z g)
 (P:ZW E'->Prop) :
 G.vm q z P=1-G.vm q z (λA=>¬ P A):=by
 classical
 have d:=G.Q q z a b;unfold vm;rw[eq_sub_iff_add_eq,<-az,div_eq_one_iff_eq d.ne'];unfold vl Z;rw[vE,vE,<-vO,vT];exact vy rfl λA _=>by by_cases c:P A<;>simp[c]
open scoped Classical in
lemma q7 {U E':Type*} [ZY U] [ZV U] [ZV E']
 (H:vk U E') (A:ZW E') (W:ZW U)
 (q:∀g∈A,H.x g∈W/\H.y g∈W) :
 H.vn A=(W.image (aO (H.s A))).card+(wl U-W.card):=by
 classical
 have d:∀x:U,x∉W->∀u,H.Y A x u->x=u:=λx m u ⟨p⟩=>by cases p with | nil=>rfl | @cons _ _ _ h _ =>rcases h with⟨_,g,o,k⟩;exact(m (k.elim (λ⟨a,_⟩=>a ▸ (q g o).1) (λ⟨_,b⟩=>b ▸ (q g o).2))).elim
 let v:=W.image (aO (H.s A))
 let g:{c // c∈v} ⊕ {x:U // x∉W}->(aN (H.s A)) :=Sum.elim wp (λx=>(aO (H.s A)) x.1)
 have l:wH g:=⟨by
  intro a b e;cases a with
  | inl t=>cases b with
   | inl r=>congr 1;exact wo e
   | inr i =>
    rcases vH.mp t.2 with⟨w,n,f⟩
    have:=d i.1 i.2 w (ZS.eq.mp (e.symm.trans f.symm))
    exact(i.2 (this ▸ n)).elim
  | inr j=>cases b with
   | inl r =>
    rcases vH.mp r.2 with⟨w,n,f⟩
    have:=d j.1 j.2 w (ZS.eq.mp (e.trans f.symm))
    exact(j.2 (this ▸ n)).elim
   | inr i=>congr 1;exact wo (d j.1 j.2 i.1 (ZS.eq.mp e)),
  λc=>by
   induction c using ZS.ind with | _ x =>
   by_cases m:x∈W
   ·exact⟨Sum.inl ⟨(aO (H.s A)) x,vB _ m⟩,rfl⟩
   ·exact⟨Sum.inr ⟨x,m⟩,rfl⟩⟩
 unfold vn
 let:ZY (aN (H.s A)):=wM _
 rw[<- wP (wD g l),wu,xh,wV,wC,wV]
lemma qJ {U1 U2 E':Type*} [ZY U1] [ZV U1] [ZY U2] [ZV U2] [ZV E']
 (H1:vk U1 E') (H2:vk U2 E') (t:ZW E') (e:ZW U1) (f:U1->U2)
 (ba:∀g∈t,H1.x g∈e/\H1.y g∈e)
 (a7:∀g∈t,H2.x g=f (H1.x g)/\H2.y g=f (H1.y g))
 (l:∀x∈e,∀y∈e,f x=f y->x=y)
 (A:ZW E') (bb:A∈(aP t)) :
 H2.vn A+wl U1=H1.vn A+wl U2 /\
 (∀x∈e,∀y∈e,H2.Y A (f x) (f y) ↔ H1.Y A x y):=by
 classical
 have n:∀g∈A,H1.x g∈e/\H1.y g∈e:=λg V=>ba g (vx.mp bb V);have j:∀g∈A,H2.x g=f (H1.x g)/\H2.y g=f (H1.y g):=λg V=>a7 g (vx.mp bb V);have i:∀x∈e,∀y∈e,H2.Y A (f x) (f y) ↔ H1.Y A x y:=by
  intro x hx y hy;constructor
  ·rintro⟨p⟩
   have o:∀(u v:U2),(H2.s A).Walk u v ->∀L∈e,u=f L->∀y0∈e,v=f y0->H1.Y A L y0:=by
    intro u v w;induction w with
    | nil =>
     intro L N hu y0 M hv;exact(l L N y0 M (hu.symm.trans hv)) ▸ ZU.refl _
    | @cons u v _ E _ ih =>
     intro L N hu y0 M hv;rcases E with⟨P,g,m,z⟩;have B:=j g m;have hi:=n g m;rcases z with⟨h1,h2⟩ | ⟨h1,h2⟩
     ·have aW:L=H1.x g:=l L N _ hi.1 (hu.symm.trans (h1.symm.trans B.1))
      have C:H1.x g≠H1.y g:=λq=>P (by rw[<- h1,<-h2,B.1,B.2,q]);have r:(H1.s A).Adj (H1.x g) (H1.y g):=⟨C,g,m,wn ⟨rfl,rfl⟩⟩;exact aW ▸ (aR r).trans (ih (H1.y g) hi.2 (h2.symm.trans B.2) y0 M hv)
     ·have aW:L=H1.y g:=l L N _ hi.2 (hu.symm.trans (h2.symm.trans B.2))
      have C:H1.y g≠H1.x g:=λq=>P (by rw[<- h1,<-h2,B.1,B.2,q]);have r:(H1.s A).Adj (H1.y g) (H1.x g):=⟨C,g,m,wm ⟨rfl,rfl⟩⟩;exact aW ▸ (aR r).trans (ih (H1.x g) hi.1 (h1.symm.trans B.1) y0 M hv)
   exact o (f x) (f y) p x hx rfl y hy rfl
  ·rintro⟨p⟩
   have o:∀(u v:U1),(H1.s A).Walk u v->u∈e->v∈e->H2.Y A (f u) (f v):=by
    intro u v w;induction w with
    | nil=>intro _ _;exact ZU.refl _
    | @cons u v _ E _ ih =>
     intro hu hv;rcases E with⟨P,g,m,z⟩;have B:=j g m;have hi:=n g m;have a6:v∈e:=z.elim (λ⟨_,b⟩=>b ▸ hi.2) (λ⟨a,_⟩=>a ▸ hi.1);have C:f u≠f v:=λq=>P (l u hu v a6 q);have aZ:(H2.x g=f u/\H2.y g=f v)\/(H2.x g=f v/\H2.y g=f u) :=
      z.imp (λ⟨a,b⟩=>⟨B.1.trans (by rw[a]),B.2.trans (by rw[b])⟩)
       (λ⟨a,b⟩=>⟨B.1.trans (by rw[a]),B.2.trans (by rw[b])⟩)
     exact(ws (G:=H2.s A) ⟨C,g,m,aZ⟩).trans (ih a6 hv)
   exact o x y p hx hy
 have S:∀g∈A,H2.x g∈e.image f/\H2.y g∈e.image f:=λg V =>
  ⟨(j g V).1 ▸ vB f (n g V).1,(j g V).2 ▸ vB f (n g V).2⟩
 have hc1:=q7 H1 A e n;have hc2:=q7 H2 A (e.image f) S;have R:(e.image f).card=e.card :=k8 λx hx y hy h=>l x hx y hy h
 have hCcard:(e.image (aO (H1.s A))).card =((e.image f).image (aO (H2.s A))).card:=by
  have k:∀c:(aN (H1.s A)),c∈e.image (aO (H1.s A)) ->∃x∈e,(aO (H1.s A)) x=c:=λc W=>vH.mp W
  refine kQ
   (λc W=>(aO (H2.s A)) (f (k c W).choose)) ?_ ?_ ?_
  ·intro c W;exact vB _ (vB f (k c W).choose_spec.1)
  ·intro c1 a9 c2 a8 q
   have be:=(k c1 a9).choose_spec;have bc:=(k c2 a8).choose_spec;rw[<- be.2,<-bc.2];exact ZS.eq.mpr
    ((i _ be.1 _ bc.1).mp (ZS.eq.mp q))
  ·intro d hd
   rcases vH.mp hd with⟨_,hp,rfl⟩;rcases vH.mp hp with⟨x,hx,rfl⟩;let c:=(aO (H1.s A)) x
   have W:c∈e.image (aO (H1.s A)):=vB _ hx;have hs:=(k c W).choose_spec;refine⟨c,W,ZS.eq.mpr
    ((i _ hs.1 x hx).mpr (ZS.eq.mp hs.2))⟩
 have hle1:e.card<=wl U1:=kt _;have hle2:e.card<=wl U2:=by rw[<- R];exact kt _
 exact⟨by omega,i⟩
lemma zb {b j E':Type*} [ZY b] [ZV b] [ZY j] [ZV j] [ZV E']
 (H1:vk b E') (H2:vk j E') (q:ℝ) (z:E'->ℝ) (k:0<q)
 (a:ZW b) (f:b->j)
 (h:H1.O=H2.O)
 (hcard:wl j+1=wl b)
 (e:∀g∈H1.O,H1.x g∈a/\H1.y g∈a)
 (c:∀g∈H1.O,H2.x g=f (H1.x g)/\H2.y g=f (H1.y g))
 (d:∀x∈a,∀y∈a,f x=f y->x=y)
 (n m:ZW E'->Prop) (p:∀A∈(aP H1.O),m A ↔ n A) :
 H2.Z q z m=q⁻¹*H1.Z q z n:=by
 classical
 unfold Z;rw[<- h,vE,vE,vK];refine vy rfl λA i=>?_;have hc:=(qJ H1 H2 H1.O a f e c d A i).1;have l:H2.vn A+1=H1.vn A:=by omega
 have o:H2.w q z A=q⁻¹*H1.w q z A:=by
  unfold w;rw[<- l,JP];field_simp[k.ne']
 rw[p A i];split_ifs<;>simp[o]
lemma jp {o n:Type*} [ZY o] [ZV o] [ZY n] [ZV n]
 (H:vk o E) (K:vk n E) (q:ℝ) (z:E->ℝ)
 (a:0<q) (j:q<1)
 (h:∀g∈H.O,0<=z g) (f:∀g∈K.O,0<=z g)
 (c e:o) (u:c≠e) (b d:n) (t:b≠d)
 (i:(H.I H.O c e u).vl q z/H.Z q z (λA=>¬ H.Y A c e) <=(K.I K.O b d t).vl q z/K.Z q z (λA=>¬ K.Y A b d)) :
 H.vm q z (λA=>H.Y A c e)<=K.vm q z (λA=>K.Y A b d):=by
 have m:0<H.Z q z (λA=>¬ H.Y A c e):=by
  have:=(zy H q z a j h c c e u).1
  unfold vm at this;exact(Jj (H.Q q z a h)).mp this
 have l:0<K.Z q z (λA=>¬ K.Y A b d):=by
  have:=(zy K q z a j f b b d t).1
  unfold vm at this;exact(Jj (K.Q q z a f)).mp this
 have r:=H.Q q z a h;have p:=K.Q q z a f;rw[js H q z a c e u,js K q z a b d t,az,az,mul_div_cancel_right₀ _ m.ne',mul_div_cancel_right₀ _ l.ne'] at i
 have k:H.vl q z/H.Z q z (λA=>¬ H.Y A c e) <=K.vl q z/K.Z q z (λA=>¬ K.Y A b d):=by linarith
 have hsep:K.vm q z (λA=>¬ K.Y A b d)<=H.vm q z (λA=>¬ H.Y A c e):=by
  unfold vm;rw[Jo p r];rw[Jo m l] at k;linarith
 rw[zC H q z a h,zC K q z a f];linarith
lemma zI (G:vk V E) (q:ℝ) (z:E->ℝ)
 (bg:0<q) (cH:q<1) (hz:∀g∈G.O,0<=z g)
 (E1 E2:ZW E) (bK:Disjoint E1 E2) (bL:E1∪E2=G.O)
 (V1 V2:ZW V) (ca:V1∪V2=wq)
 (bX:∀g∈E1,G.x g∈V1/\G.y g∈V1)
 (bW:∀g∈E2,G.x g∈V2/\G.y g∈V2)
 {i j o:V} (N:i≠j) (b7:o≠i) (b6:o≠j)
 (hI:V1∩V2={i,j,o}) :
 let W:vk V E:=⟨E1,G.x,G.y⟩
 let S:vk V E:=⟨E2,G.x,G.y⟩
 let v1:=zj W q z i j o;let v2:=zi W q z i j o;let u:=v1+v2
 let w1:=zj S q z i j o;let w2:=zi S q z i j o;let t:=w1+w2
 let m:=mG W q z i j o N;let n:=mG S q z i j o N
 let h:=1-q
 let B:=h*u*t+q*(v1*w2+v2*w1)
 let R1:=(1-t)*v1+(1-u)*w1+q*(v1*w1)
 let R2:=(1-t)*v2+(1-u)*w2+q*(v2*w2)
 let C:=m+n-(1+h)*m*n
 let S1:=W.Z q z (λA=>¬ W.Y A i j)
 let S2:=S.Z q z (λA=>¬ S.Y A i j)
 let a5:=(W.I W.O i j N).vl q z
 let a4:=(S.I S.O i j N).vl q z;G.Z q z (λA=>¬ G.Y A i j)=q ^ (-(wl V:ℤ))*S1*S2*(1-B) /\
 G.Z q z (λA=>G.Y A o i/\¬ G.Y A i j)=q ^ (-(wl V:ℤ))*S1*S2*R1 /\
 G.Z q z (λA=>G.Y A o j/\¬ G.Y A i j)=q ^ (-(wl V:ℤ))*S1*S2*R2 /\
 (G.I G.O i j N).vl q z =q ^ (-(wl {v:V // v≠j}:ℤ))*a5*a4*(1-h*m*n) /\
 (G.I G.O i j N).Z q z
  (λA=>(G.I G.O i j N).Y A (qa i j N o) (qa i j N i)) =
  q ^ (-(wl {v:V // v≠j}:ℤ))*a5*a4*C:=by
 classical
 intro W S v1 v2 u w1 w2 t m n h B R1 R2 C S1 S2 a5 a4;have bP:∀g∈W.O,0<=z g:=λg hg=>hz g (bL ▸ vD _ hg);have bO:∀g∈S.O,0<=z g:=λg hg=>hz g (bL ▸ vP _ hg);have cg:0<S1:=by
  have:=(zy W q z bg cH bP o i j N).1
  unfold vm at this;exact(Jj (W.Q q z bg bP)).mp this
 have cf:0<S2:=by
  have:=(zy S q z bg cH bO o i j N).1
  unfold vm at this;exact(Jj (S.Q q z bg bO)).mp this
 have bd:∀(k c1 c2 cU d:ℕ),(d=0\/d=1)->cU+k=c1+c2+d ->q ^ cU=q ^ (-(k:ℤ))*q ^ c1*q ^ c2*(if d=1 then q else 1):=by
  intro k c1 c2 cU d cK cq;rw[zpow_neg,zpow_natCast];have cJ:q ^ k≠0:=JH _ bg.ne'
  have hd:=Z6 (q ^ ·) cq;rw[Jy,Jy,Jy] at hd
  rcases cK with rfl | rfl
  ·simp at hd;rw[Je (by norm_num)];field_simp[cJ];linarith [hd]
  ·rw[ak] at hd;rw[Jf rfl];field_simp[cJ];linarith [hd]
 have bQ:∀L∈(aP E1),∀l∈(aP E2),¬ G.Y L i j->¬ G.Y l i j->¬ G.Y (L∪l) i j ->
  G.w q z (L∪l)=q ^ (-(wl V:ℤ))*W.w q z L*S.w q z l *(if (G.Y L o i/\G.Y l o i)\/(G.Y L o j/\G.Y l o j) then q else 1):=by
  intro L R l P da c9 bk;have aW:=((zq G L l V1 V2 ca
   (λg hg=>bX g (vx.mp R hg))
   (λg hg=>bW g (vx.mp P hg)) N b7 b6 hI da c9).2 bk).2.2
  unfold w;rw[v4 (bK.mono (vx.mp R) (vx.mp P))];have c7:W.vn L=G.vn L:=rfl;have c6:S.vn l=G.vn l:=rfl;simp_rw[c7,c6];by_cases hc:(G.Y L o i/\G.Y l o i)\/(G.Y L o j/\G.Y l o j)
  ·rw[Jf hc] at aW ⊢
   have:=bd (wl V) (G.vn L) (G.vn l) (G.vn (L∪l)) 1 (wm rfl) aW
   rw[Jf rfl] at this;rw[this];ring
  ·rw[Je hc] at aW ⊢
   have:=bd (wl V) (G.vn L) (G.vn l) (G.vn (L∪l)) 0 (wn rfl) aW
   rw[Je (by norm_num)] at this;rw[this];ring
 set bf:=W.Z q z (λA=>¬ W.Y A o i/\¬ W.Y A o j/\¬ W.Y A i j);set bu:=W.Z q z (λA=>W.Y A o i/\¬ W.Y A i j);set bt:=W.Z q z (λA=>W.Y A o j/\¬ W.Y A i j);set be:=S.Z q z (λA=>¬ S.Y A o i/\¬ S.Y A o j/\¬ S.Y A i j);set bs:=S.Z q z (λA=>S.Y A o i/\¬ S.Y A i j);set br:=S.Z q z (λA=>S.Y A o j/\¬ S.Y A i j);have bE:bu=v1*S1:=by
  dsimp[v1,zj,bu,S1,vm];rw[Z8 (W.Q q z bg bP).ne',Jp _ cg.ne']
 have bD:bt=v2*S1:=by
  dsimp[v2,zi,bt,S1,vm];rw[Z8 (W.Q q z bg bP).ne',Jp _ cg.ne']
 have bC:bs=w1*S2:=by
  dsimp[w1,zj,bs,S2,vm];rw[Z8 (S.Q q z bg bO).ne',Jp _ cf.ne']
 have bB:br=w2*S2:=by
  dsimp[w2,zi,br,S2,vm];rw[Z8 (S.Q q z bg bO).ne',Jp _ cf.ne']
 have bv:∀(H:vk V E) (Sh:ℝ),H.Z q z (λA=>¬ H.Y A i j)=Sh ->H.Z q z (λA=>¬ H.Y A o i/\¬ H.Y A o j/\¬ H.Y A i j) +H.Z q z (λA=>H.Y A o i/\¬ H.Y A i j) +H.Z q z (λA=>H.Y A o j/\¬ H.Y A i j)=Sh:=λH Sh hS=>by
  rw[<- hS];unfold Z;simp_rw[vE];rw[<- vO,<-vO];exact vy rfl λA _=>by
   by_cases a:H.Y A o i<;>by_cases b:H.Y A o j<;>by_cases c:H.Y A i j
   all_goals try exact(c (a.symm.trans b)).elim
   all_goals simp[a,b,c]
 have bT:bf=(1-u)*S1:=by linarith [bv W S1 rfl,bE,bD]
 have bS:be=(1-t)*S2:=by linarith [bv S S2 rfl,bC,bB]
 set cV:ℝ:=q ^ (-(wl V:ℤ));have cI:∀(P1 P2:ZW E->Prop) (f:ℝ),
  f*W.Z q z P1*S.Z q z P2=∑ L∈(aP E1),∑ l∈(aP E2),if P1 L/\P2 l then f*W.w q z L*S.w q z l else 0:=λP1 P2 f=>by unfold Z;have bx:W.O=E1:=rfl;have bw:S.O=E2:=rfl;rw[bx,bw,vE,vE,JB,ki,vK];refine vy rfl λL _=>?_;rw[vK];exact vy rfl λl _=>by by_cases h1:P1 L<;>by_cases h2:P2 l<;>(simp[h1,h2];try ring)
 have bj:∀(aV aY aU aX bm:Prop) (w1 w2 c:ℝ),¬(aV/\aY)->¬(aU/\aX)->(bm ↔ (aV/\aX)\/(aY/\aU)) ->(if ¬ bm then c*w1*w2*(if (aV/\aU)\/(aY/\aX) then q else 1) else 0) =(if (¬ aV/\¬ aY)/\(¬ aU/\¬ aX) then c*w1*w2 else 0) +(if aV/\(¬ aU/\¬ aX) then c*w1*w2 else 0) +(if (¬ aV/\¬ aY)/\aU then c*w1*w2 else 0) +(if aY/\(¬ aU/\¬ aX) then c*w1*w2 else 0) +(if (¬ aV/\¬ aY)/\aX then c*w1*w2 else 0) +(if aV/\aU then c*q*w1*w2 else 0) +(if aY/\aX then c*q*w1*w2 else 0):=by
  intro aV aY aU aX bm w1 w2 c b9 b8 bb;by_cases a:aV<;>by_cases b:aY<;>by_cases d:aU<;>by_cases e:aX <;>
   simp[a,b,d,e,bb] at b9 b8 ⊢<;>try ring
 have bo:∀(aV aY aU aX bm ce:Prop) (w1 w2 c:ℝ),¬(aV/\aY)->¬(aU/\aX)->(bm ↔ (aV/\aX)\/(aY/\aU)) ->(¬ bm->(ce ↔ aV\/aU)) ->(if ce/\¬ bm then c*w1*w2*(if (aV/\aU)\/(aY/\aX) then q else 1) else 0) =(if aV/\(¬ aU/\¬ aX) then c*w1*w2 else 0) +(if (¬ aV/\¬ aY)/\aU then c*w1*w2 else 0) +(if aV/\aU then c*q*w1*w2 else 0):=by
  intro aV aY aU aX bm ce w1 w2 c b9 b8 bb bn;by_cases bk:bm
  ·by_cases x:aV<;>by_cases y:aY<;>by_cases z':aU<;>by_cases w':aX <;>
    simp[bk,x,y,z',w'] at b9 b8 bb ⊢
  ·simp only[show (ce/\¬ bm) ↔ (aV\/aU) from ⟨λ⟨h',_⟩=>(bn bk).mp h',λh'=>⟨(bn bk).mpr h',bk⟩⟩]
   by_cases a:aV<;>by_cases b:aY<;>by_cases d:aU<;>by_cases e:aX <;>(simp[a,b,d,e,bb] at b9 b8 bk ⊢;try ring)
 have cd:G.Z q z (λA=>¬ G.Y A i j)=cV*S1*S2*(1-B):=by
  have bh:cV*S1*S2*(1-B) =cV*bf*be+cV*bu*be+cV*bf*bs +cV*bt*be+cV*bf*br+(cV*q)*bu*bs+(cV*q)*bt*br:=by rw[bT,bE,bD,bS,bC,bB];dsimp[B,h,u,t];ring
  rw[bh];unfold Z;rw[vE,<-bL,qc bK];unfold bf bu bt be bs br;simp_rw[cI,<-vO];refine vy rfl λL R=>vy rfl λl P=>?_;simp_rw[show ∀x y,W.Y L x y ↔ G.Y L x y from λ_ _=>xq,show ∀x y,S.Y l x y ↔ G.Y l x y from λ_ _=>xq]
  by_cases a3:G.Y L i j;· simp[a3,G.J vN a3]
  by_cases aZ:G.Y l i j;· simp[aZ,G.J vR aZ]
  have aW:=zq G L l V1 V2 ca
   (λg hg=>bX g (vx.mp R hg))
   (λg hg=>bW g (vx.mp P hg)) N b7 b6 hI a3 aZ
  by_cases hU:G.Y (L∪l) i j
  ·simpa[hU,a3,aZ] using bj (G.Y L o i) (G.Y L o j) (G.Y l o i) (G.Y l o j)
    (G.Y (L∪l) i j) (W.w q z L) (S.w q z l) cV
    (λ⟨a,b⟩=>a3 (a.symm.trans b)) (λ⟨a,b⟩=>aZ (a.symm.trans b)) aW.1
  ·simpa[cV,hU,a3,aZ,bQ L R l P a3 aZ hU] using
    bj (G.Y L o i) (G.Y L o j) (G.Y l o i) (G.Y l o j)
    (G.Y (L∪l) i j) (W.w q z L) (S.w q z l) cV
    (λ⟨a,b⟩=>a3 (a.symm.trans b)) (λ⟨a,b⟩=>aZ (a.symm.trans b)) aW.1
 have bl:∀(r r':V),(r=i/\r'=j)\/(r=j/\r'=i) ->G.Z q z (λA=>G.Y A o r/\¬ G.Y A i j) =cV*S1*S2*((1-t)*(if r=i then v1 else v2)+(1-u)*(if r=i then w1 else w2)+q*((if r=i then v1 else v2)*(if r=i then w1 else w2))):=by
  intro r r' b5;have cS:W.Z q z (λA=>W.Y A o r/\¬ W.Y A i j)=(if r=i then v1 else v2)*S1:=by
   rcases b5 with⟨bU,_⟩ | ⟨bU,_⟩<;>rw[bU]
   ·simp only[Z9];exact bE
   ·simp only[Je N.symm];exact bD
  have cR:S.Z q z (λA=>S.Y A o r/\¬ S.Y A i j)=(if r=i then w1 else w2)*S2:=by
   rcases b5 with⟨bU,_⟩ | ⟨bU,_⟩<;>rw[bU]
   ·simp only[Z9];exact bC
   ·simp only[Je N.symm];exact bB
  set a1:=W.Z q z (λA=>W.Y A o r/\¬ W.Y A i j);set a2:=S.Z q z (λA=>S.Y A o r/\¬ S.Y A i j);have bh:cV*S1*S2*((1-t)*(if r=i then v1 else v2)+(1-u)*(if r=i then w1 else w2)+q*((if r=i then v1 else v2)*(if r=i then w1 else w2))) =cV*a1*be+cV*bf*a2+(cV*q)*a1*a2:=by rw[bT,bS,cS,cR];ring
  rw[bh];unfold Z;rw[vE,<-bL,qc bK];unfold a1 a2 bf be;simp_rw[cI,<-vO];refine vy rfl λL R=>vy rfl λl P=>?_;simp_rw[show ∀x y,W.Y L x y ↔ G.Y L x y from λ_ _=>xq,show ∀x y,S.Y l x y ↔ G.Y l x y from λ_ _=>xq]
  by_cases a3:G.Y L i j;· simp[a3,G.J vN a3]
  by_cases aZ:G.Y l i j;· simp[aZ,G.J vR aZ]
  have aW:=zq G L l V1 V2 ca
   (λg hg=>bX g (vx.mp R hg))
   (λg hg=>bW g (vx.mp P hg)) N b7 b6 hI a3 aZ
  have bV:∀(bG:¬ (G.Y L o r/\G.Y L o r'))
   (bF:¬ (G.Y l o r/\G.Y l o r'))
   (bb:G.Y (L∪l) i j ↔ (G.Y L o r/\G.Y l o r')\/(G.Y L o r'/\G.Y l o r))
   (bn:¬ G.Y (L∪l) i j->(G.Y (L∪l) o r ↔ G.Y L o r\/G.Y l o r)),
   (if G.Y (L∪l) o r/\¬ G.Y (L∪l) i j then G.w q z (L∪l) else 0) =
   (if (G.Y L o r/\¬ G.Y L i j)/\(¬ G.Y l o r/\¬ G.Y l o r'/\¬ G.Y l i j) then cV*W.w q z L*S.w q z l else 0) +
   (if (¬ G.Y L o r/\¬ G.Y L o r'/\¬ G.Y L i j)/\(G.Y l o r/\¬ G.Y l i j) then cV*W.w q z L*S.w q z l else 0) +
   (if (G.Y L o r/\¬ G.Y L i j)/\(G.Y l o r/\¬ G.Y l i j) then cV*q*W.w q z L*S.w q z l else 0):=by
   intro bG bF bb bn;have cp:((G.Y L o r/\G.Y l o r)\/(G.Y L o r'/\G.Y l o r')) ↔
    ((G.Y L o i/\G.Y l o i)\/(G.Y L o j/\G.Y l o j)):=by rcases b5 with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>[exact xq;exact Vk]
   by_cases hU:G.Y (L∪l) i j
   ·simpa[hU,a3,aZ] using bo (G.Y L o r) (G.Y L o r') (G.Y l o r) (G.Y l o r')
     (G.Y (L∪l) i j) (G.Y (L∪l) o r) (W.w q z L) (S.w q z l) cV
     bG bF bb bn
   ·simpa[cV,hU,a3,aZ,bQ L R l P a3 aZ hU,cp] using
     bo (G.Y L o r) (G.Y L o r') (G.Y l o r) (G.Y l o r')
     (G.Y (L∪l) i j) (G.Y (L∪l) o r) (W.w q z L) (S.w q z l) cV
     bG bF bb bn
  rcases b5 with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·convert bV (λ⟨a,b⟩=>a3 (a.symm.trans b)) (λ⟨a,b⟩=>aZ (a.symm.trans b)) aW.1 (λbk=>(aW.2 bk).1) using 1
   by_cases bI:G.Y (L∪l) o r/\¬ G.Y (L∪l) r r'<;>simp[bI]
  ·have h:=bV (λ⟨a,b⟩=>a3 (b.symm.trans a)) (λ⟨a,b⟩=>aZ (b.symm.trans a))
    (aW.1.trans Vk) (λbk=>(aW.2 bk).2.1)
   simp only[Vm (a:=¬ G.Y L o r),Vm (a:=¬ G.Y l o r)] at h;convert h using 1;by_cases bI:G.Y (L∪l) o r/\¬ G.Y (L∪l) r' r<;>simp[bI]
 have cA:G.Z q z (λA=>G.Y A o i/\¬ G.Y A i j)=cV*S1*S2*R1:=by
  simpa only [Z9] using bl i j (wn ⟨rfl,rfl⟩)
 have cz:G.Z q z (λA=>G.Y A o j/\¬ G.Y A i j)=cV*S1*S2*R2:=by
  simpa only [Je N.symm] using bl j i (wm ⟨rfl,rfl⟩)
 let M:=qa i j N
 let K:=G.I G.O i j N
 let K1:=W.I W.O i j N
 let K2:=S.I S.O i j N
 let W1:=V1.image M;let W2:=V2.image M
 have cN:W1∪W2=wq:=by
  rw[<- kx,ca];ext p;simpa[vH] using qd i j N p
 have cO:W1∩W2={M i,M o}:=by
  ext p;simp only[W1,W2,vJ,vH,vX,vW];constructor
  ·rintro⟨⟨x1,c5,rfl⟩,⟨x2,cZ,cq⟩⟩
   rcases (qb i j N x2 x1).mp cq with rfl | ⟨_,h1⟩ | ⟨_,h1⟩
   ·have:=hI ▸ vJ.mpr ⟨c5,cZ⟩
    simp only[vX,vW] at this;rcases this with rfl | rfl | rfl<;>simp[M,qa]
   ·simp[M,h1,qa]
   ·simp[M,h1,qa]
  ·rintro(rfl | rfl)
   ·exact⟨⟨i,(vJ.mp (by rw[hI];simp)).1,rfl⟩,⟨i,(vJ.mp (by rw[hI];simp)).2,rfl⟩⟩
   ·exact⟨⟨o,(vJ.mp (by rw[hI];simp)).1,rfl⟩,⟨o,(vJ.mp (by rw[hI];simp)).2,rfl⟩⟩
 have bJ:M i≠M o:=λh'=>by
  rcases (qb i j N i o).mp h' with h' | ⟨_,h'⟩ | ⟨h',_⟩
  ·exact b7 h'.symm
  ·exact b6 h'
  ·exact N h'
 have ck:∀g∈E1,K.x g∈W1/\K.y g∈W1:=λg hg =>
  ⟨vB _ (bX g hg).1,vB _ (bX g hg).2⟩
 have ch:∀g∈E2,K.x g∈W2/\K.y g∈W2:=λg hg =>
  ⟨vB _ (bW g hg).1,vB _ (bW g hg).2⟩
 set cW:ℝ:=q ^ (-(wl {v:V // v≠j}:ℤ));have bR:∀L∈(aP E1),∀l∈(aP E2),
  K.w q z (L∪l)=cW*K1.w q z L*K2.w q z l *(if K1.Y L (M i) (M o)/\K2.Y l (M i) (M o) then q else 1):=by
  intro L R l P;have aW:=(qz K L l W1 W2 cN
   (λg hg=>ck g (vx.mp R hg))
   (λg hg=>ch g (vx.mp P hg)) bJ cO).2
  unfold w;rw[v4 (bK.mono (vx.mp R) (vx.mp P))];by_cases hc:K.Y L (M i) (M o)/\K.Y l (M i) (M o)
  ·rw[Jf hc] at aW
   have cs:K1.Y L (M i) (M o)/\K2.Y l (M i) (M o):=hc;rw[Jf cs]
   have:=bd (wl {v:V // v≠j}) (K1.vn L) (K2.vn l) (K.vn (L∪l)) 1 (wm rfl) aW
   rw[Jf rfl] at this;rw[this];ring
  ·rw[Je hc] at aW
   have cs:¬ (K1.Y L (M i) (M o)/\K2.Y l (M i) (M o)):=hc;rw[Je cs]
   have:=bd (wl {v:V // v≠j}) (K1.vn L) (K2.vn l) (K.vn (L∪l)) 0 (wn rfl) aW
   rw[Je (by norm_num)] at this;rw[this];ring
 set N1:=K1.Z q z (λA=>K1.Y A (M i) (M o));set N2:=K2.Z q z (λA=>K2.Y A (M i) (M o));have cv:=K1.Q q z bg bP;have cu:=K2.Q q z bg bO;have cQ:N1=m*a5:=by
  dsimp[m,mG,N1,a5,vm];rw[show K1.Z q z (λA=>K1.Y A (M o) (M i))=K1.Z q z (λA=>K1.Y A (M i) (M o)) by unfold Z;congr 1;ext A;simp only[vw];exact VC λ_=>⟨(·.symm),(·.symm)⟩,Jp _ cv.ne']
 have cP:N2=n*a4:=by
  dsimp[n,mG,N2,a4,vm];rw[show K2.Z q z (λA=>K2.Y A (M o) (M i))=K2.Z q z (λA=>K2.Y A (M i) (M o)) by unfold Z;congr 1;ext A;simp only[vw];exact VC λ_=>⟨(·.symm),(·.symm)⟩,Jp _ cu.ne']
 have cb:K.vl q z=cW*a5*a4*(1-h*m*n):=by
  have bh:cW*a5*a4*(1-h*m*n)=cW*(a5*a4-h*(N1*N2)):=by
   rw[cQ,cP];ring
  rw[bh];unfold vl Z;rw[vT];change ∑ A∈(aP G.O),K.w q z A=_;rw[<- bL,qc bK];have bx:K1.O=E1:=rfl;have bw:K2.O=E2:=rfl;have cC:a5*a4=∑ L∈(aP E1),∑ l∈(aP E2),K1.w q z L*K2.w q z l:=by
   unfold a5 a4 vl Z;rw[bx,bw,vT,vT,ki]
  have cB:N1*N2=∑ L∈(aP E1),∑ l∈(aP E2),if K1.Y L (M i) (M o)/\K2.Y l (M i) (M o) then K1.w q z L*K2.w q z l else 0:=by unfold N1 N2 Z;rw[bx,bw,vE,vE,ki];exact vy rfl λL _=>vy rfl λl _=>by by_cases a:K1.Y L (M i) (M o)<;>by_cases b:K2.Y l (M i) (M o)<;>simp[a,b]
  rw[cC,cB];simp_rw[vK,<-kq,vK];refine vy rfl λL R=>vy rfl λl P=>?_;rw[bR L R l P];split_ifs<;>dsimp[h]<;>ring
 have cc:K.Z q z (λA=>K.Y A (M o) (M i))=cW*a5*a4*C:=by
  have bh:cW*a5*a4*C=cW*(N1*a4+a5*N2-(1+h)*(N1*N2)):=by
   rw[cQ,cP];dsimp[C];ring
  rw[bh];unfold Z;rw[vE];change ∑ A∈(aP G.O),_=_;rw[<- bL,qc bK];have bx:K1.O=E1:=rfl;have bw:K2.O=E2:=rfl;have cC:N1*a4=∑ L∈(aP E1),∑ l∈(aP E2),if K1.Y L (M i) (M o) then K1.w q z L*K2.w q z l else 0:=by unfold N1 a4 vl Z;rw[bx,bw,vE,vT,ki];exact vy rfl λL _=>vy rfl λl _=>by split_ifs<;>ring
  have cB:a5*N2=∑ L∈(aP E1),∑ l∈(aP E2),if K2.Y l (M i) (M o) then K1.w q z L*K2.w q z l else 0:=by unfold a5 N2 vl Z;rw[bx,bw,vT,vE,ki];exact vy rfl λL _=>vy rfl λl _=>by split_ifs<;>ring
  have c8:N1*N2=∑ L∈(aP E1),∑ l∈(aP E2),if K1.Y L (M i) (M o)/\K2.Y l (M i) (M o) then K1.w q z L*K2.w q z l else 0:=by unfold N1 N2 Z;rw[bx,bw,vE,vE,ki];exact vy rfl λL _=>vy rfl λl _=>by by_cases a:K1.Y L (M i) (M o)<;>by_cases b:K2.Y l (M i) (M o)<;>simp[a,b]
  rw[cC,cB,c8];simp_rw[vK,<-vO,<-kq,vK];refine vy rfl λL R=>vy rfl λl P=>?_;have aW:=(qz K L l W1 W2 cN
   (λg hg=>ck g (vx.mp R hg))
   (λg hg=>ch g (vx.mp P hg)) bJ cO).1
  simp only[show K.Y (L∪l) (M o) (M i) ↔ K1.Y L (M i) (M o)\/K2.Y l (M i) (M o) from
   (⟨(·.symm),(·.symm)⟩:K.Y (L∪l) (M o) (M i) ↔ K.Y (L∪l) (M i) (M o)).trans aW]
  rw[bR L R l P];by_cases a:K1.Y L (M i) (M o)<;>by_cases b:K2.Y l (M i) (M o)
  ·simp[a,b,h];ring
  ·simp[a,b];ring
  ·simp[a,b];ring
  ·simp[a,b]
 exact⟨cd,cA,cz,cb,cc⟩
lemma zR (G:vk V E) (q:ℝ) (z:E->ℝ)
 (a:0<q) (e:q<1) (N:∀g∈G.O,0<=z g)
 (t r:ZW E) (S:Disjoint t r) (n:t∪r=G.O)
 (M L:ZW V) (W:M∪L=wq)
 (aV:∀g∈t,G.x g∈M/\G.y g∈M)
 (aU:∀g∈r,G.x g∈L/\G.y g∈L)
 {i j o:V} (b:i≠j) (R:o≠i) (P:o≠j)
 (hI:M∩L={i,j,o})
 (h1:jQ ⟨t,G.x,G.y⟩ q z i j o b)
 (h2:jQ ⟨r,G.x,G.y⟩ q z i j o b) :
 jQ G q z i j o b:=by
 have p:=zI G q z a e N t r S n M L W aV aU b R P hI;dsimp only at p;let d:vk V E:=⟨t,G.x,G.y⟩
 let c:vk V E:=⟨r,G.x,G.y⟩
 have l:∀g∈d.O,0<=z g:=λg m=>N g (n ▸ vD _ m);have k:∀g∈c.O,0<=z g:=λg m=>N g (n ▸ vP _ m);have C:0<d.Z q z (λA=>¬ d.Y A i j):=by
  have:=(zy d q z a e l o i j b).1
  unfold vm at this;exact(Jj (d.Q q z a l)).mp this
 have B:0<c.Z q z (λA=>¬ c.Y A i j):=by
  have:=(zy c q z a e k o i j b).1
  unfold vm at this;exact(Jj (c.Q q z a k)).mp this
 have f:0<q ^ (-(wl V:ℤ))*d.Z q z (λA=>¬ d.Y A i j)*c.Z q z (λA=>¬ c.Y A i j) :=Jl (Jl (zpow_pos a _) C) B
 have u:0<q ^ (-(wl {v:V // v≠j}:ℤ)) *(d.I d.O i j b).vl q z*(c.I c.O i j b).vl q z :=
  Jl (Jl (zpow_pos a _) ((d.I d.O i j b).Q q z a l))
   ((c.I c.O i j b).Q q z a k)
 have h:=(G.Q q z a N).ne';unfold jQ zj zi mG vm;rw[Z8 h,Z8 h,p.2.1,p.2.2.1,p.1,p.2.2.2.2,p.2.2.2.1,Jn _ _ f.ne',Jn _ _ f.ne',Jn _ _ u.ne']
 exact jJ a e h1 h2
lemma q9 (G:vk V E) (q:ℝ) (z:E->ℝ)
 (r:0<q) (bC:q<1) (hz:∀g∈G.O,0<=z g)
 (E1 E2:ZW E) (bT:Disjoint E1 E2) (bU:E1∪E2=G.O)
 (V1 V2:ZW V) (cw:V1∪V2=wq)
 (bj:∀g∈E1,G.x g∈V1/\G.y g∈V1)
 (bh:∀g∈E2,G.x g∈V2/\G.y g∈V2)
 {i j n m:V} (e:i≠j) (hI:V1∩V2={i,j})
 (a3:n∈V1) (a5:n≠i) (aZ:n≠j)
 (aY:m∈V2) (bz:m≠i) (bn:m≠j)
 (h1:jQ ⟨E1,G.x,G.y⟩ q z i j n e)
 (h2:jQ ⟨E2,G.x,G.y⟩ q z i j m e) :
 let Gw:=G.I G.O n m (λh=>by
  have:n∈V1∩V2:=vJ.mpr ⟨a3,h ▸ aY⟩
  rw[hI] at this;simp[a5,aZ] at this)
 let d:=qa n m (λh=>by
  have:n∈V1∩V2:=vJ.mpr ⟨a3,h ▸ aY⟩
  rw[hI] at this;simp[a5,aZ] at this)
 G.vm q z (λA=>G.Y A i j)<=Gw.vm q z (λA=>Gw.Y A (d i) (d j)):=by
 classical
 have L:n≠m:=λh=>by
  have:n∈V1∩V2:=vJ.mpr ⟨a3,h ▸ aY⟩
  rw[hI] at this;simp[a5,aZ] at this
 let Gw:=G.I G.O n m L
 let d:=qa n m L
 let B:vk V E:=⟨E1,G.x,G.y⟩
 let t:vk V E:=⟨E2,G.x,G.y⟩
 have bI:∀g∈B.O,0<=z g:=λg P=>hz g (bU ▸ vD _ P);have bG:∀g∈t.O,0<=z g:=λg P=>hz g (bU ▸ vP _ P);set S1:=B.Z q z (λA=>¬ B.Y A i j);set S2:=t.Z q z (λA=>¬ t.Y A i j);set aW:=(B.I B.O i j e).vl q z;set aV:=(t.I t.O i j e).vl q z;have cJ:0<S1:=by
  have:=(zy B q z r bC bI n i j e).1
  unfold vm at this;exact(Jj (B.Q q z r bI)).mp this
 have cI:0<S2:=by
  have:=(zy t q z r bC bG m i j e).1
  unfold vm at this;exact(Jj (t.Q q z r bG)).mp this
 have hZ1mp:=(B.I B.O i j e).Q q z r bI;have hZ2mp:=(t.I t.O i j e).Q q z r bG;have b6:G.Z q z (λA=>¬ G.Y A i j)=q ^ (-(wl V:ℤ))*S1*S2:=by
  unfold Z;rw[vE,<-bU,qc bT];have bs:q ^ (-(wl V:ℤ))*S1*S2 =
   ∑ A1∈(aP E1),∑ A2∈(aP E2),if ¬ B.Y A1 i j/\¬ t.Y A2 i j
    then q ^ (-(wl V:ℤ))*B.w q z A1*t.w q z A2 else 0:=by
   unfold S1 S2 Z;have c9:B.O=E1:=rfl;have c8:t.O=E2:=rfl;rw[c9,c8,vE,vE,JB,ki,vK];exact vy rfl λA1 _=>by rw[vK];exact vy rfl λA2 _=>by by_cases h1:¬ B.Y A1 i j<;>by_cases h2:¬ t.Y A2 i j<;>(simp[h1,h2];try ring)
  rw[bs];refine vy rfl λA1 bc=>vy rfl λA2 bb=>?_;have bM:=qz G A1 A2 V1 V2 cw
   (λg P=>bj g (vx.mp bc P))
   (λg P=>bh g (vx.mp bb P)) e hI
  simp_rw[show B.Y A1 i j ↔ G.Y A1 i j from xq,show t.Y A2 i j ↔ G.Y A2 i j from xq,bM.1]
  by_cases a:G.Y A1 i j<;>by_cases b:G.Y A2 i j
  all_goals simp[a,b]
  have hc:=bM.2;simp[a,b] at hc;unfold w;rw[v4 (bT.mono (vx.mp bc) (vx.mp bb))];have cs:q ^ wl V≠0:=JH _ r.ne';have hq:q ^ G.vn (A1∪A2)*q ^ wl V=q ^ B.vn A1*q ^ t.vn A2:=by
   have:=Z6 (q ^ ·) hc;rwa [Jy,Jy] at this
  field_simp[cs];linear_combination hq*(∏ g∈A1,z g)*(∏ g∈A2,z g)
 have cz:(G.I G.O i j e).vl q z =q ^ (-(wl {v:V // v≠j}:ℤ))*aW*aV:=by
  let φ:=qa i j e
  let K:=G.I G.O i j e
  let K1:=B.I B.O i j e
  let K2:=t.I t.O i j e
  let W1:=V1.image φ;let W2:=V2.image φ
  have cu:W1∪W2=wq:=by
   rw[<- kx,cw];ext p;simpa[vH] using qd i j e p
  have cv:W1∩W2={φ i}:=by
   ext p;simp only[W1,W2,vJ,vH,vW];constructor
   ·rintro⟨⟨x1,cm,rfl⟩,⟨x2,cl,ct⟩⟩
    rcases (qb i j e x2 x1).mp ct with rfl | ⟨_,h1⟩ | ⟨_,h1⟩
    ·have:=hI ▸ vJ.mpr ⟨cm,cl⟩
     simp only[vX,vW] at this;rcases this with rfl | rfl<;>simp[φ,qa]
    ·simp[φ,h1,qa]
    ·simp[φ,h1,qa]
   ·rintro rfl;exact⟨⟨i,(vJ.mp (by rw[hI];simp)).1,rfl⟩,⟨i,(vJ.mp (by rw[hI];simp)).2,rfl⟩⟩
  unfold vl Z;rw[vT];change ∑ A∈(aP G.O),K.w q z A=_;rw[<- bU,qc bT];have bs:q ^ (-(wl {v:V // v≠j}:ℤ))*aW*aV =
   ∑ A1∈(aP E1),∑ A2∈(aP E2),q ^ (-(wl {v:V // v≠j}:ℤ))*K1.w q z A1*K2.w q z A2:=by
   unfold aW aV vl Z;dsimp only[K1,K2];rw[vT,vT,JB,ki,vK];exact vy rfl λ_ _=>by rw[vK];exact vy rfl λ_ _=>by ring
  rw[bs];refine vy rfl λA1 bc=>vy rfl λA2 bb=>?_;have hc:=zr K A1 A2 W1 W2 cu
   (λg P=>⟨vB _ (bj g (vx.mp bc P)).1,vB _ (bj g (vx.mp bc P)).2⟩)
   (λg P=>⟨vB _ (bh g (vx.mp bb P)).1,vB _ (bh g (vx.mp bb P)).2⟩) (φ i) cv
  unfold w;rw[v4 (bT.mono (vx.mp bc) (vx.mp bb))];have cs:q ^ wl {v:V // v≠j}≠0:=JH _ r.ne';have hq:q ^ K.vn (A1∪A2)*q ^ wl {v:V // v≠j} =q ^ K1.vn A1*q ^ K2.vn A2:=by have:=Z6 (q ^ ·) hc;rwa [Jy,Jy] at this
  rw[zpow_neg,zpow_natCast];field_simp[cs];linear_combination hq*(∏ g∈A1,z g)*(∏ g∈A2,z g)
 have l:d i≠d j:=λS=>by
  rcases (qb n m L i j).mp S with S | ⟨S,_⟩ | ⟨S,_⟩
  ·exact e S
  ·exact a5 S.symm
  ·exact bz S.symm
 have cq:d n≠d i:=λS=>by
  rcases (qb n m L n i).mp S with S | ⟨_,S⟩ | ⟨S,_⟩
  ·exact a5 S
  ·exact bz S.symm
  ·exact L S
 have cp:d n≠d j:=λS=>by
  rcases (qb n m L n j).mp S with S | ⟨_,S⟩ | ⟨S,_⟩
  ·exact aZ S
  ·exact bn S.symm
  ·exact L S
 let W1:=V1.image d;let W2:=V2.image d
 have cu:W1∪W2=wq:=by
  rw[<- kx,cw];ext p;simpa[vH] using qd n m L p
 have cv:W1∩W2={d i,d j,d n}:=by
  ext p;simp only[W1,W2,vJ,vH,vX,vW];constructor
  ·rintro⟨⟨x1,cm,rfl⟩,⟨x2,cl,ct⟩⟩
   rcases (qb n m L x2 x1).mp ct with rfl | ⟨_,h1⟩ | ⟨_,h1⟩
   ·have:=hI ▸ vJ.mpr ⟨cm,cl⟩
    simp only[vX,vW] at this;rcases this with rfl | rfl<;>simp
   ·simp[h1,d,qa]
   ·simp[h1,d,qa]
  ·rintro(rfl | rfl | rfl)
   ·exact⟨⟨i,(vJ.mp (by rw[hI];simp)).1,rfl⟩,⟨i,(vJ.mp (by rw[hI];simp)).2,rfl⟩⟩
   ·exact⟨⟨j,(vJ.mp (by rw[hI];simp)).1,rfl⟩,⟨j,(vJ.mp (by rw[hI];simp)).2,rfl⟩⟩
   ·exact⟨⟨n,a3,rfl⟩,⟨m,aY,by simp[d,qa]⟩⟩
 have cM:∀g∈E1,Gw.x g∈W1/\Gw.y g∈W1:=λg P =>
  ⟨vB _ (bj g P).1,vB _ (bj g P).2⟩
 have cK:∀g∈E2,Gw.x g∈W2/\Gw.y g∈W2:=λg P =>
  ⟨vB _ (bh g P).1,vB _ (bh g P).2⟩
 have bV:=zI Gw q z r bC hz E1 E2 bT bU W1 W2 cu cM cK l cq cp cv;have hψ1_inj:∀x∈V1,∀y∈V1,d x=d y->x=y:=λx hx y hy bJ=>by
  rcases (qb n m L x y).mp bJ with h | ⟨_,h2⟩ | ⟨h1,_⟩
  ·exact h
  ·have:m∈V1∩V2:=vJ.mpr ⟨h2 ▸ hy,aY⟩;rw[hI] at this;simp[bz,bn] at this
  ·have:m∈V1∩V2:=vJ.mpr ⟨h1 ▸ hx,aY⟩;rw[hI] at this;simp[bz,bn] at this
 have hψ2_inj:∀x∈V2,∀y∈V2,d x=d y->x=y:=λx hx y hy bJ=>by
  rcases (qb n m L x y).mp bJ with h | ⟨h1,_⟩ | ⟨_,h2⟩
  ·exact h
  ·have:n∈V1∩V2:=vJ.mpr ⟨a3,h1 ▸ hx⟩;rw[hI] at this;simp[a5,aZ] at this
  ·have:n∈V1∩V2:=vJ.mpr ⟨a3,h2 ▸ hy⟩;rw[hI] at this;simp[a5,aZ] at this
 let bw:vk {v:V // v≠m} E:=⟨E1,Gw.x,Gw.y⟩
 let bv:vk {v:V // v≠m} E:=⟨E2,Gw.x,Gw.y⟩
 have a6:wl {v:V // v≠m}+1=wl V:=by
  simpa[wC] using wX (xk (wN.mpr ⟨m⟩))
 have bO:=λA M=>(qJ B bw E1 V1 d bj (λ_ _=>⟨rfl,rfl⟩) hψ1_inj A M).2;have bN:=λA M=>(qJ t bv E2 V2 d bh (λ_ _=>⟨rfl,rfl⟩) hψ2_inj A M).2;have ce:bw.Z q z (λA=>¬ bw.Y A (d i) (d j))=q⁻¹*S1 :=zb B bw q z r V1 d rfl a6 bj (λ_ _=>⟨rfl,rfl⟩) hψ1_inj _ _ λA M =>an (bO A M i (vJ.mp (by rw[hI];simp)).1 j (vJ.mp (by rw[hI];simp)).1)
 have cd:bv.Z q z (λA=>¬ bv.Y A (d i) (d j))=q⁻¹*S2 :=zb t bv q z r V2 d rfl a6 bh (λ_ _=>⟨rfl,rfl⟩) hψ2_inj _ _ λA M =>an (bN A M i (vJ.mp (by rw[hI];simp)).2 j (vJ.mp (by rw[hI];simp)).2)
 have bK:∀(c:vk V E) (k:vk {v:V // v≠m} E) (N:ZW V),c.O=k.O->(∀g∈c.O,c.x g∈N/\c.y g∈N) ->(∀g∈c.O,k.x g=d (c.x g)/\k.y g=d (c.y g)) ->(∀x∈N,∀y∈N,d x=d y->x=y) ->i∈N->j∈N->∀o∈N,(∀g∈c.O,0<=z g) ->zj k q z (d i) (d j) (d o)=zj c q z i j o /\zi k q z (d i) (d j) (d o)=zi c q z i j o:=by
  intro c k N bW aU bd aX bo bS o b5 cg;have cc:=c.Q q z r cg;have cb:=k.Q q z r (bW ▸ cg);have cn:∀(P1 P2:ZW E->Prop),(∀A∈(aP c.O),P2 A ↔ P1 A) ->k.Z q z P2=q⁻¹*c.Z q z P1:=λP1 P2 hP =>zb c k q z r N d bW a6 aU bd aX P1 P2 hP
  have bm:=cn (λA=>¬ c.Y A i j) (λA=>¬ k.Y A (d i) (d j)) λA M =>
   an ((qJ c k c.O N d aU bd aX A M).2 i bo j bS)
  have b4:=cn (λA=>c.Y A o i/\¬ c.Y A i j)
   (λA=>k.Y A (d o) (d i)/\¬ k.Y A (d i) (d j)) λA M =>
   JI ((qJ c k c.O N d aU bd aX A M).2 o b5 i bo)
    (an ((qJ c k c.O N d aU bd aX A M).2 i bo j bS))
  have bZ:=cn (λA=>c.Y A o j/\¬ c.Y A i j)
   (λA=>k.Y A (d o) (d j)/\¬ k.Y A (d i) (d j)) λA M =>
   JI ((qJ c k c.O N d aU bd aX A M).2 o b5 j bS)
    (an ((qJ c k c.O N d aU bd aX A M).2 i bo j bS))
  constructor
  ·unfold zj vm;rw[Z8 cb.ne',Z8 cc.ne',b4,bm,Jn _ _ (VI r.ne')]
  ·unfold zi vm;rw[Z8 cb.ne',Z8 cc.ne',bZ,bm,Jn _ _ (VI r.ne')]
 have ca:i∈V1:=(vJ.mp (by rw[hI];simp)).1;have b8:j∈V1:=(vJ.mp (by rw[hI];simp)).1;have b9:i∈V2:=(vJ.mp (by rw[hI];simp)).2;have b7:j∈V2:=(vJ.mp (by rw[hI];simp)).2;have bL:=bK B bw V1 rfl bj (λ_ _=>⟨rfl,rfl⟩) hψ1_inj ca b8 n a3 bI;have hψo12:d m=d n:=by simp[d,qa]
 have bx:=bK t bv V2 rfl bh (λ_ _=>⟨rfl,rfl⟩) hψ2_inj b9 b7 m aY bG;rw[hψo12] at bx;have bQ:∀(c:vk V E) (k:vk {v:V // v≠m} E) (N:ZW V),c.O=k.O->(∀g∈c.O,c.x g∈N/\c.y g∈N) ->(∀g∈c.O,k.x g=d (c.x g)/\k.y g=d (c.y g)) ->(∀x∈N,∀y∈N,d x=d y->x=y) ->i∈N->j∈N->∀o∈N,(∀g∈c.O,0<=z g) ->
  (k.I k.O (d i) (d j) l).vl q z =q⁻¹*(c.I c.O i j e).vl q z /\
  mG k q z (d i) (d j) (d o) l=mG c q z i j o e:=by
  intro c k N bW aU bd aX bo bS o b5 cg;let f:{v:V // v≠j}->{p:{v:V // v≠m} // p≠d j} :=
   λx=>⟨d x.1,λS=>by
    rcases (qb n m L x.1 j).mp S with S | ⟨_,h2⟩ | ⟨_,h2⟩
    ·exact x.2 S
    ·exact bn h2.symm
    ·exact aZ h2.symm⟩
  have W:∀x:V,f (qa i j e x)=qa (d i) (d j) l (d x):=λx=>by
   by_cases ck:x=j
   ·subst ck;apply wo;simp[f,qa]
   ·have hψxj:d x≠d j:=λS=>by
     rcases (qb n m L x j).mp S with S | ⟨_,h2⟩ | ⟨_,h2⟩
     ·exact ck S
     ·exact bn h2.symm
     ·exact aZ h2.symm
    apply wo;simp[f,qa,ck,hψxj]
  have bB:wl {p:{v:V // v≠m} // p≠d j}+1=wl {v:V // v≠j}:=by
   have c1:wl {v:V // v≠j}+1=wl V:=by
    simpa[wC] using wX (xk (wN.mpr ⟨j⟩))
   have c2:wl {p:{v:V // v≠m} // p≠d j}+1=wl {v:V // v≠m}:=by
    simpa[wC] using wX (xk (wN.mpr ⟨d j⟩))
   omega
  have bg:∀g∈(c.I c.O i j e).O,(c.I c.O i j e).x g∈N.image (qa i j e) /\(c.I c.O i j e).y g∈N.image (qa i j e):=λg P =>⟨vB _ (aU g P).1,vB _ (aU g P).2⟩
  have bf:∀g∈(c.I c.O i j e).O,(k.I k.O (d i) (d j) l).x g=f ((c.I c.O i j e).x g) /\(k.I k.O (d i) (d j) l).y g=f ((c.I c.O i j e).y g):=λg P =>
   ⟨by
    change qa (d i) (d j) l (k.x g)=f (qa i j e (c.x g))
    rw[(bd g P).1,W],
    by
     change qa (d i) (d j) l (k.y g)=f (qa i j e (c.y g))
     rw[(bd g P).2,W]⟩
  have be:∀x∈N.image (qa i j e),∀y∈N.image (qa i j e),f x=f y->x=y:=by
   intro x hx y hy bJ;rcases vH.mp hx with⟨ux,cT,rfl⟩;rcases vH.mp hy with⟨uy,cS,rfl⟩;have hψeq:d (qa i j e ux).1=d (qa i j e uy).1:=Z6 wp bJ;have c7:(qa i j e ux).1∈N:=by by_cases h:ux=j<;>simp[qa,h,bo,cT]
   have c6:(qa i j e uy).1∈N:=by by_cases h:uy=j<;>simp[qa,h,bo,cS]
   exact wo (aX _ c7 _ c6 hψeq)
  have ba:(k.I k.O (d i) (d j) l).vl q z =q⁻¹*(c.I c.O i j e).vl q z:=by
   unfold vl;exact zb (c.I c.O i j e) (k.I k.O (d i) (d j) l) q z r
    (N.image (qa i j e)) f bW bB bg bf be _ _ (λ_ _=>xq)
  have bP:(k.I k.O (d i) (d j) l).Z q z
   (λA=>(k.I k.O (d i) (d j) l).Y A
    (qa (d i) (d j) l (d o)) (qa (d i) (d j) l (d i))) =
   q⁻¹*(c.I c.O i j e).Z q z
   (λA=>(c.I c.O i j e).Y A (qa i j e o) (qa i j e i)) :=
   zb (c.I c.O i j e) (k.I k.O (d i) (d j) l) q z r
    (N.image (qa i j e)) f bW bB bg bf be _ _ λA M=>by
    rw[<- W o,<-W i];exact(qJ (c.I c.O i j e) (k.I k.O (d i) (d j) l)
     (c.I c.O i j e).O (N.image (qa i j e)) f bg bf be A M).2
     _ (vB _ b5) _ (vB _ bo)
  refine⟨ba,?_⟩;unfold mG vm;rw[bP,ba,Jn _ _ (VI r.ne')]
 have bR:=bQ B bw V1 rfl bj (λ_ _=>⟨rfl,rfl⟩) hψ1_inj ca b8 n a3 bI;have bA:=bQ t bv V2 rfl bh (λ_ _=>⟨rfl,rfl⟩) hψ2_inj b9 b7 m aY bG;rw[hψo12] at bA;have cA:=q0 r bC h1 h2;have C:=bV.1;have R:=bV.2.2.2.1;dsimp only[bw,bv] at ce cd bL bx bR bA;change Gw.Z q z (λA=>¬ Gw.Y A (d i) (d j))=_ at C;change(Gw.I Gw.O (d i) (d j) l).vl q z=_ at R;rw[ce,cd,bL.1,bL.2,bx.1,bx.2] at C;rw[bR.1,bA.1,bR.2,bA.2] at R;refine jp G Gw q z r bC hz (λg P=>hz g P) i j e (d i) (d j) l ?_;rw[cz,b6,R,C];have hcard_K:wl {v:V // v≠j}+1=wl V:=by
  simpa[wC] using wX (xk (wN.mpr ⟨j⟩))
 have hcard_Kw:wl {p:{v:V // v≠m} // p≠d j}+1=wl {v:V // v≠m}:=by
  simpa[wC] using wX (xk (wN.mpr ⟨d j⟩))
 have cZ:q ^ (-(wl {v:V // v≠j}:ℤ))/q ^ (-(wl V:ℤ))=q:=by
  rw[<- zpow_sub₀ r.ne',show -(wl {v:V // v≠j}:ℤ) - -(wl V:ℤ)=1 by omega,zpow_one]
 have cD:q ^ (-(wl {p:{v:V // v≠m} // p≠d j}:ℤ)) /
  q ^ (-(wl {v:V // v≠m}:ℤ))=q:=by
  rw[<- zpow_sub₀ r.ne',show -(wl {p:{v:V // v≠m} // p≠d j}:ℤ) -
   -(wl {v:V // v≠m}:ℤ)=1 by omega,zpow_one]
 have bp:0<1-((1-q)*(zj B q z i j n+zi B q z i j n) *(zj t q z i j m+zi t q z i j m) +q*(zj B q z i j n*zi t q z i j m+zi B q z i j n*zj t q z i j m)):=by
  have bM:=(zy Gw q z r bC (λg P=>hz g P) (d n) (d i) (d j) l).1;have cH:0<Gw.Z q z (λA=>¬ Gw.Y A (d i) (d j)):=by
   unfold vm at bM;exact(Jj (Gw.Q q z r (λg P=>hz g P))).mp bM
  rw[C] at cH;have cE:0<q ^ (-(wl {v:V // v≠m}:ℤ))*(q⁻¹*S1)*(q⁻¹*S2):=by
   positivity
  exact(mul_pos_iff_of_pos_left cE).mp cH
 have cY:q ^ (-(wl {v:V // v≠j}:ℤ))*aW*aV /
  (q ^ (-(wl V:ℤ))*S1*S2)=q*(aW*aV/(S1*S2)):=by
  rw[show q ^ (-(wl {v:V // v≠j}:ℤ))*aW*aV /
   (q ^ (-(wl V:ℤ))*S1*S2) =
   (q ^ (-(wl {v:V // v≠j}:ℤ))/q ^ (-(wl V:ℤ))) *(aW*aV/(S1*S2)) by ring,cZ]
 have cX:q ^ (-(wl {p:{v:V // v≠m} // p≠d j}:ℤ))*(q⁻¹*aW)*(q⁻¹*aV) *(1-(1-q)*mG B q z i j n e*mG t q z i j m e) /
  (q ^ (-(wl {v:V // v≠m}:ℤ))*(q⁻¹*S1)*(q⁻¹*S2) *
   (1-((1-q)*(zj B q z i j n+zi B q z i j n)*(zj t q z i j m+zi t q z i j m) +q*(zj B q z i j n*zi t q z i j m+zi B q z i j n*zj t q z i j m)))) =
  q*(aW*aV/(S1*S2)) *
   ((1-(1-q)*mG B q z i j n e*mG t q z i j m e) /
    (1-((1-q)*(zj B q z i j n+zi B q z i j n)*(zj t q z i j m+zi t q z i j m) +q*(zj B q z i j n*zi t q z i j m+zi B q z i j n*zj t q z i j m)))):=by
  rw[show q ^ (-(wl {p:{v:V // v≠m} // p≠d j}:ℤ))*(q⁻¹*aW)*(q⁻¹*aV) *(1-(1-q)*mG B q z i j n e*mG t q z i j m e) /
   (q ^ (-(wl {v:V // v≠m}:ℤ))*(q⁻¹*S1)*(q⁻¹*S2) *
    (1-((1-q)*(zj B q z i j n+zi B q z i j n)*(zj t q z i j m+zi t q z i j m) +q*(zj B q z i j n*zi t q z i j m+zi B q z i j n*zj t q z i j m)))) =
   (q ^ (-(wl {p:{v:V // v≠m} // p≠d j}:ℤ)) /
    q ^ (-(wl {v:V // v≠m}:ℤ)))*(aW*aV/(S1*S2)) *
    ((1-(1-q)*mG B q z i j n e*mG t q z i j m e) /
     (1-((1-q)*(zj B q z i j n+zi B q z i j n)*(zj t q z i j m+zi t q z i j m) +q*(zj B q z i j n*zi t q z i j m+zi B q z i j n*zj t q z i j m)))) by
   field_simp[r.ne',cJ.ne',cI.ne',bp.ne'],cD]
 rw[cY,cX];have cF:1<=(1-(1-q)*mG B q z i j n e*mG t q z i j m e) /
  (1-((1-q)*(zj B q z i j n+zi B q z i j n)*(zj t q z i j m+zi t q z i j m) +q*(zj B q z i j n*zi t q z i j m+zi B q z i j n*zj t q z i j m))):=by
  rw[one_le_div bp];linarith [cA]
 have bD:0<=q*(aW*aV/(S1*S2)):=by positivity
 calc q*(aW*aV/(S1*S2))=q*(aW*aV/(S1*S2))*1:=by ring
  _<=_:=Z4 cF bD
end BridgeAndTriangle
section BridgeAndJoin
universe u
variable {V:Type u} {E:Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
lemma zO (B:ZW E) (z:E->ℝ) :
 ∑ A∈(aP B),∏ g∈A,z g=∏ g∈B,(1+z g):=by simpa[JW] using (km (s:=B) (f:=z)).symm
omit [Fintype V] [DecidableEq V] in
lemma qh (B:ZW E) (z:E->ℝ) :
 ∑ A∈(aP B).erase ∅,∏ g∈A,z g=(∏ g∈B,(1+z g))-1:=by
 have h:=v7 (aP B) (λA=>∏ g∈A,z g) (vV B);simp only[kn] at h;linarith [zO B z,h]
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
lemma zA {W:Type*} [ZY W] [ZV W] (G:vk W E) :
 G.vn ∅=wl W:=by
 unfold vn;have c:G.s ∅=⊥:=by ext a b;simp[s]
 rw[c];let e:(aN (⊥:ZX W)) ≃ W:=wD
  (xn id λa b (h:(⊥:ZX W).Reachable a b)=>by obtain⟨p⟩:=h;cases p with | nil=>rfl | @cons _ _ _ d _=>exact False.elim d)
  ⟨λa b h=>by
   induction a using ZS.ind;induction b using ZS.ind;exact Z6 _ h,
   λv=>⟨(aO (⊥:ZX W)) v,rfl⟩⟩
 rw[wP e,wu]
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
lemma qH {W:Type*} [ZY W] [ZV W] (G:vk W E)
 {a b:W} (n:a≠b) (A:ZW E) (hA:(aQ A))
 (h:∀g∈A,(G.x g=a/\G.y g=b)\/(G.x g=b/\G.y g=a)) :
 G.vn A+1=wl W:=by
 rcases hA with⟨C,l⟩;have r:G.s A=ZT {s(a,b)}:=by
  ext x y;simp only[s,fromEdgeSet_adj];constructor
  ·rintro⟨j,g,P,R⟩;refine⟨?_,j⟩
   rcases h g P with⟨s,t⟩ | ⟨s,t⟩<;>rcases R with⟨e,d⟩ | ⟨e,d⟩ <;>
    simp[<- e,<-d,s,t,xH]
  ·rintro⟨k,j⟩;refine⟨j,C,l,?_⟩
   rcases h C l with⟨s,t⟩ | ⟨s,t⟩<;>rcases xg.mp k with⟨e,d⟩ | ⟨e,d⟩ <;>
    simp[s,t,e,d]
 unfold vn;rw[r];let f:{v:W // v≠a}->(aN (ZT ({s(a,b)}:Set (Sym2 W)))) :=λx=>(aO (ZT {s(a,b)})) x.1
 have m:wH f:=⟨by
  intro x y q;obtain⟨p⟩:=ZS.eq.mp q;have N:∀u v:W,(ZT ({s(a,b)}:Set (Sym2 W))).Walk u v ->((u=a\/u=b)/\(v=a\/v=b))\/u=v:=by
   intro u v w;induction w with
   | nil=>exact wm rfl
   | @cons u c v S _ ih =>
    have i:(u=a\/u=b)/\(c=a\/c=b):=by
     rcases xg.mp S.1 with⟨e,d⟩ | ⟨e,d⟩
     ·exact⟨wn e,wm d⟩
     ·exact⟨wm e,wn d⟩
    rcases ih with⟨_,o⟩ | B
    ·exact wn ⟨i.1,o⟩
    ·exact wn ⟨i.1,B ▸ i.2⟩
  rcases N x.1 y.1 p with⟨M,L⟩ | z
  ·exact wo ((M.resolve_left x.2).trans (L.resolve_left y.2).symm)
  ·exact wo z,
  λc=>by
   induction c using ZS.ind with | _ v =>
   by_cases o:v=a
   ·subst o;exact⟨⟨b,n.symm⟩,ZS.eq.mpr
     (ws ⟨by
   simp[xH],n.symm⟩)⟩
   ·exact⟨⟨v,o⟩,rfl⟩⟩
 rw[<- wP (wD f m),wu];simpa[wC] using wX (xk (wN.mpr ⟨a⟩))
omit [DecidableEq V] in
lemma zd (G:vk V E) (q:ℝ) (z:E->ℝ)
 (A:∀g∈G.O,0<=z g)
 (E':ZW E) (l:E'⊆G.O)
 (j:∀g∈G.O \ E',G.x g=G.y g)
 (P:ZW E->Prop)
 (N:∀e∈(aP E'),∀h∈(aP (G.O \ E')),P (e∪h) ↔ P e) :
 G.vm q z P=(⟨E',G.x,G.y⟩:vk V E).vm q z P:=by
 classical
 let L:=G.O \ E'
 let t:vk V E:=⟨E',G.x,G.y⟩
 have C:E'∪L=G.O:=ka l;have v:Disjoint E' L:=Jh;have c:∀(Q:ZW E->Prop),(∀e∈(aP E'),∀h∈(aP L),Q (e∪h) ↔ Q e) ->G.Z q z Q=(∏ g∈L,(1+z g))*t.Z q z Q:=by
  intro Q M;unfold Z;rw[vE,<-C,qc v,<- zO L z,vE,JV,kb]
  refine vy rfl λe n=>?_;rw[vK];refine vy rfl λh k=>?_;have o:G.s (e∪h)=t.s e:=by
   ext x y;simp only[s];constructor
   ·rintro⟨f,g,m,d⟩
    rcases vG.mp m with r | p
    ·exact⟨f,g,r,d⟩
    ·have u:=j g (vx.mp k p)
     rcases d with⟨a,b⟩ | ⟨a,b⟩
     ·exact(f (a.symm.trans (u.trans b))).elim
     ·exact(f (b.symm.trans (u.symm.trans a))).elim
   ·rintro⟨f,g,m,d⟩;exact⟨f,g,vD _ m,d⟩
  have B:G.w q z (e∪h)=(∏ g∈h,z g)*t.w q z e:=by
   unfold w vn;rw[o,v4 (v.mono (vx.mp n) (vx.mp k))];ring
  rw[M e n h k,B];by_cases R:Q e<;>(simp[R];try ring)
 have i:0<∏ g∈L,(1+z g):=kp λg m=>by linarith [A g (vz.mp m).1]
 unfold vm vl;rw[c P N,c (λ_=>True) (λ_ _ _ _=>xq),Jn _ _ i.ne']
lemma j6 (G:vk V E) (q:ℝ) (z:E->ℝ)
 (aW:0<q) (hz:∀g∈G.O,0<=z g)
 (i j o:V) (l:i≠j)
 (E':ZW E) (C:E'⊆G.O)
 (p:∀g∈G.O \ E',(G.x g=i/\G.y g=j)\/(G.x g=j/\G.y g=i)) :
 let S:vk V E:=⟨E',G.x,G.y⟩;zj G q z i j o=zj S q z i j o /\
 zi G q z i j o=zi S q z i j o /\
 mG G q z i j o l=mG S q z i j o l:=by
 classical
 intro S;let L:=G.O \ E'
 have hU:E'∪L=G.O:=ka C;have hd:Disjoint E' L:=Jh;have f:∀c∈(aP E'),∀n∈(aP L),¬ G.Y (c∪n) i j->n=∅:=by
  intro c _ n e aX;by_contra k;rcases v0.mpr k with⟨g,W⟩;have v:=G.U (vP c W);rcases p g (vx.mp e W) with⟨u,B⟩ | ⟨u,B⟩
  ·exact aX (u ▸ B ▸ v)
  ·exact aX (u ▸ B ▸ v.symm)
 have d:∀(P:ZW E->Prop),
  (∀c∈(aP E'),∀n∈(aP L),(P (c∪n)/\¬ G.Y (c∪n) i j) ↔
   (n=∅/\P c/\¬ S.Y c i j)) ->
  G.Z q z (λA=>P A/\¬ G.Y A i j)=S.Z q z (λA=>P A/\¬ S.Y A i j):=by
  intro P hP;unfold Z;rw[vE,vE,<-hU,qc hd];refine vy rfl λc m=>?_;rw[kX ∅]
  ·simp only[kh]
   have aV:=hP c m ∅ (vV _);simp only[kh,Jg] at aV;by_cases u:P c/\¬ S.Y c i j
   ·have B:P c/\¬ G.Y c i j:=aV.mpr u
    simp only[u.1,u.2,B.2,aA,J3,Z9];rfl
   ·have B:¬ (P c/\¬ G.Y c i j):=λh=>u (aV.mp h)
    by_cases h3:P c<;>simp_all
  ·intro n e k;rw[Je];intro h;exact k ((hP c m n e).mp h).1
  ·intro h;exact(h (vV _)).elim
 have r:=d (λ_=>True) λc m n e=>⟨λ⟨_,h⟩=>by have R:=f c m n e h;subst R;rw[kh] at h;exact⟨rfl,J4,h⟩,λ⟨R,_,h⟩=>by subst R;rw[kh];exact⟨J4,h⟩⟩
 simp only[Jg] at r;have a6:=d (λA=>G.Y A o i) λc m n e=>⟨λ⟨v,M⟩=>by have R:=f c m n e M;subst R;rw[kh] at v M;exact⟨rfl,v,M⟩,λ⟨R,v,M⟩=>by subst R;rw[kh];exact⟨v,M⟩⟩
 have a5:=d (λA=>G.Y A o j) λc m n e=>⟨λ⟨v,M⟩=>by have R:=f c m n e M;subst R;rw[kh] at v M;exact⟨rfl,v,M⟩,λ⟨R,v,M⟩=>by subst R;rw[kh];exact⟨v,M⟩⟩
 have aU:=G.Q q z aW hz;have N:=S.Q q z aW (λg W=>hz g (C W));refine⟨?_,?_,?_⟩
 ·unfold zj vm;rw[Z8 aU.ne',Z8 N.ne'];exact congrArg₂ (·/·) a6 r
 ·unfold zi vm;rw[Z8 aU.ne',Z8 N.ne'];exact congrArg₂ (·/·) a5 r
 ·unfold mG
  let K:=G.I G.O i j l;exact zd K q z hz E' C (λg W=>by
   change qa i j l (G.x g)=qa i j l (G.y g);rcases p g W with⟨u,B⟩ | ⟨u,B⟩<;>simp[u,B,qg,qf]) _ (λc _ n e=>by
    have aZ:K.s (c∪n)=(S.I S.O i j l).s c:=by
     ext x y;simp only[s,K,I];constructor
     ·rintro⟨k,g,W,t⟩
      rcases vG.mp W with a4 | a3
      ·exact⟨k,g,a4,t⟩
      ·have hl:qa i j l (G.x g)=qa i j l (G.y g):=by
        rcases p g (vx.mp e a3) with⟨u,B⟩ | ⟨u,B⟩ <;>
         simp[u,B,qg,qf]
       rcases t with⟨a,b⟩ | ⟨a,b⟩
       ·exact(k (a.symm.trans (hl.trans b))).elim
       ·exact(k (b.symm.trans (hl.symm.trans a))).elim
     ·rintro⟨k,g,W,t⟩;exact⟨k,g,vD _ W,t⟩
    simp only[Y];rw[aZ];rfl)
lemma z7 {W:Type*} [ZY W] [ZV W]
 (K:vk W E) (S E2:ZW E) (r L:ZW W) (M:W)
 (P:r∩L={M})
 (m:∀g∈S,K.x g∈r/\K.y g∈r)
 (l:∀g∈E2,K.x g∈L/\K.y g∈L)
 (t:ZW E) (k:t⊆S) (V:ZW E) (j:V⊆E2) :
 ∀x y:W,K.Y (t∪V) x y->x∈r->y∈r->(⟨S,K.x,K.y⟩:vk W E).Y t x y:=by
 let R:vk W E:=⟨S,K.x,K.y⟩
 have e:∀u:W,u∈r->u∈L->u=M:=λu h1 h2=>by have:u∈r∩L:=vJ.mpr ⟨h1,h2⟩;rwa [P,vW] at this
 have hs1:M∈r:=(vJ.mp (P.symm ▸ kT M)).1;have N:∀n:ℕ,(∀(a b:W) (w:(K.s (t∪V)).Walk a b),w.length<=n->a∈r->b∈r->R.Y t a b) /\(∀(a b:W) (w:(K.s (t∪V)).Walk a b),w.length<=n->a∈L->b∈r->R.Y t M b):=by
  intro n;induction n with
  | zero =>
   refine⟨λa b w o _ _=>by cases w with | nil=>exact .refl _ | cons _ _=>simp at o,
    λa b w o C v=>by
     cases w with
     | nil=>rw[e a v C];exact .refl _
     | cons _ _=>simp at o⟩
  | succ n ih =>
   refine⟨λa b w o C v=>?_,λa b w o C v=>?_⟩
   ·cases w with
    | nil=>exact .refl _
    | @cons a c _ q rest =>
     simp only[xt,Qu] at o;rcases q with⟨B,g,hg,d⟩;rcases vG.mp hg with f | i
     ·have A:=d.elim (λ⟨_,h⟩=>h ▸ (m g (k f)).2) (λ⟨h,_⟩=>h ▸ (m g (k f)).1)
      exact(ws (G:=R.s t) ⟨B,g,f,d⟩).trans (ih.1 c b rest o A v)
     ·have aW:=d.elim (λ⟨h,_⟩=>h ▸ (l g (j i)).1) (λ⟨_,h⟩=>h ▸ (l g (j i)).2)
      have z:=d.elim (λ⟨_,h⟩=>h ▸ (l g (j i)).2) (λ⟨h,_⟩=>h ▸ (l g (j i)).1);rw[e a C aW];exact ih.2 c b rest o z v
   ·cases w with
    | nil=>rw[e a v C];exact .refl _
    | @cons a c _ q rest =>
     simp only[xt,Qu] at o;rcases q with⟨B,g,hg,d⟩;rcases vG.mp hg with f | i
     ·have aX:=d.elim (λ⟨h,_⟩=>h ▸ (m g (k f)).1) (λ⟨_,h⟩=>h ▸ (m g (k f)).2)
      have A:=d.elim (λ⟨_,h⟩=>h ▸ (m g (k f)).2) (λ⟨h,_⟩=>h ▸ (m g (k f)).1);have aV:=e a aX C;subst aV;exact(ws (G:=R.s t) ⟨B,g,f,d⟩).trans (ih.1 c b rest o A v)
     ·have z:=d.elim (λ⟨_,h⟩=>h ▸ (l g (j i)).2) (λ⟨h,_⟩=>h ▸ (l g (j i)).1)
      exact ih.2 c b rest o z v
 intro x y ⟨p⟩ hx hy;exact(N p.length).1 x y p Jk hx hy
lemma jP (G:vk V E) (q:ℝ) (z:E->ℝ)
 (a3:0<q) (_hq1:q<1) (hz:∀g∈G.O,0<=z g)
 (E1 B:ZW E) (a9:Disjoint E1 B) (L:E1∪B=G.O)
 (V1:ZW V) {i j s o:V} (k:i≠j) (_hsi:s≠i) (_hsj:s≠j)
 (aY:o∉V1) (R:i∈V1) (aZ:j∈V1) (bk:s∈V1)
 (bu:∀g∈E1,G.x g∈V1/\G.y g∈V1)
 (bN:∀g∈B,(G.x g=o/\G.y g=s)\/(G.x g=s/\G.y g=o))
 (h1:jQ ⟨E1,G.x,G.y⟩ q z i j s k) :
 jQ G q z i j o k:=by
 classical
 let m:vk V E:=⟨E1,G.x,G.y⟩
 have bC:∀g∈m.O,0<=z g:=λg C=>hz g (L ▸ vD _ C);let x:ℝ:=(∏ g∈B,(1+z g))-1
 have bS:0<=x:=by
  have:=xf (s:=B) (f:=λg=>1+z g) λg C=>by linarith [hz g (L ▸ vP _ C)]
  dsimp[x];linarith
 let r:ℝ:=x/(q+x)
 have bn:0<q+x:=by linarith
 have bT:0<=r:=Jm bS bn.le;have aW:r<=1:=(ap bn).mpr (by linarith);have n:∀{W:Type u} [ZY W] [ZV W]
  (K:vk W E) (S:ZW W) (s' o':W),
  o'∉S->s'∈S ->
  (∀g∈E1,K.x g∈S/\K.y g∈S) ->
  (∀g∈B,(K.x g=o'/\K.y g=s')\/(K.x g=s'/\K.y g=o')) ->
  K.O=E1∪B ->
  let K1:vk W E:=⟨E1,K.x,K.y⟩
  (∀e∈(aP E1),∀c∈(aP B),K.w q z (e∪c)=K1.w q z e*(if c=∅ then 1 else q⁻¹)*∏ g∈c,z g) /\
  (∀e∈(aP E1),∀c∈(aP B),∀a∈S,∀b∈S,K.Y (e∪c) a b ↔ K1.Y e a b) /\
  (∀e∈(aP E1),∀c∈(aP B),∀a∈S,K.Y (e∪c) o' a ↔ c≠∅/\K1.Y e s' a):=by
  intro W _ _ K S s' o' bh bm bc bj hKE K1;let W2:ZW W:=(wq \ S)∪{s'}
  have bV:S∪W2=wq:=by ext v;by_cases hv:v∈S<;>simp[W2,hv]
  have bt:S∩W2={s'}:=by ext v;by_cases hv:v∈S<;>simp[W2,bm]
  have bF:o'∈W2:=vD _ (vz.mpr ⟨vF _,bh⟩);have bD:s'∈W2:=vP _ (kT s');have bE:o'≠s':=λh=>bh (h ▸ bm);have bv:∀g∈B,K.x g∈W2/\K.y g∈W2:=λg C=>by rcases bj g C with⟨a,b⟩ | ⟨a,b⟩<;>simp[a,b,bF,bD]
  refine⟨λe l c d=>?_,λe l c d a ha b hb=>?_,λe l c d a ha=>?_⟩
  ·have hgl:=zr K e c S W2 bV
    (λg C=>bc g (vx.mp l C))
    (λg C=>bv g (vx.mp d C)) s' bt
   unfold w;rw[v4 (a9.mono (vx.mp l) (vx.mp d))];by_cases h0:c=∅
   ·subst h0
    simp only[kh,kn,Jz,Z9];rfl
   ·have hc1:=qH K bE c (v0.mpr h0)
     (λg C=>bj g (vx.mp d C))
    have hce:K.vn e=K1.vn e:=rfl;have bK:K.vn (e∪c)+1=K1.vn e:=by omega
    have hq:q ^ K.vn (e∪c)=q ^ K1.vn e*q⁻¹:=by
     rw[<- bK,JP];field_simp[a3.ne']
    simp[h0,hq];ring
  ·exact⟨λh=>z7 K E1 B S W2 s' bt bc bv e (vx.mp l) c (vx.mp d) a b h ha hb,K.J vN⟩
  ·constructor
   ·rintro⟨p⟩;cases p with
    | nil=>exact(bh ha).elim
    | @cons _ b _ bL rest =>
     rcases bL with⟨_,g,C,bl⟩;rcases vG.mp C with bJ | bI
     ·exact(bh (bl.elim (λ⟨a',_⟩=>a' ▸ (bc g (vx.mp l bJ)).1)
       (λ⟨_,b'⟩=>b' ▸ (bc g (vx.mp l bJ)).2))).elim
     ·have bp:c≠∅:=Zw bI
      have hb_s:b=s':=by
       rcases bj g (vx.mp d bI) with⟨u1,u2⟩ | ⟨u1,u2⟩ <;>
       rcases bl with⟨N,bw⟩ | ⟨N,bw⟩<;>simp_all
      subst b;exact⟨bp,z7 K E1 B S W2 s' bt bc bv e (vx.mp l)
       c (vx.mp d) s' a ⟨rest⟩ bm ha⟩
   ·rintro⟨bp,aW⟩
    rcases v0.mpr bp with⟨g,C⟩;have a6:=K.U (vP e C);have bo:K.Y (e∪c) o' s':=by
     rcases bj g (vx.mp d C) with⟨u1,u2⟩ | ⟨u1,u2⟩
     ·exact u1 ▸ u2 ▸ a6
     ·exact u1 ▸ u2 ▸ a6.symm
    exact bo.trans (K.J vN aW)
 have a5:∑ c∈(aP B),(if c=∅ then (1:ℝ) else q⁻¹)*∏ g∈c,z g=1+q⁻¹*x:=by
  rw[<- v7 _ _ (vV B)];simp only[Z9,kn,Jz];congr 1;rw[show ∑ c∈(aP B).erase ∅,(if c=∅ then (1:ℝ) else q⁻¹)*∏ g∈c,z g =q⁻¹*∑ c∈(aP B).erase ∅,∏ g∈c,z g by
   rw[vK];exact vy rfl λc d=>by simp[(vC.mp d).1],
   qh]
 have a4:∑ c∈(aP B),(if c=∅ then (0:ℝ) else q⁻¹)*∏ g∈c,z g=q⁻¹*x:=by
  rw[<- v7 _ _ (vV B)];simp only[Z9,Vu,JZ];rw[show ∑ c∈(aP B).erase ∅,(if c=∅ then (0:ℝ) else q⁻¹)*∏ g∈c,z g =q⁻¹*∑ c∈(aP B).erase ∅,∏ g∈c,z g by
   rw[vK];exact vy rfl λc d=>by simp[(vC.mp d).1],
   qh]
 have a8:=n G V1 s o aY bk bu bN L.symm;have bM:∀(P1:ZW E->Prop),(∀e∈(aP E1),∀c∈(aP B),(P1 (e∪c) ↔ P1 e)) ->
  G.Z q z (λA=>P1 A/\¬ G.Y A i j) =(1+q⁻¹*x)*m.Z q z (λA=>P1 A/\¬ m.Y A i j):=by
  intro P1 bW;unfold Z;rw[vE,vE,<-L,qc a9,vK];refine vy rfl λe l=>?_;rw[<- a5,kb];refine vy rfl λc d=>?_;rw[a8.1 e l c d];simp only[a8.2.1 e l c d i R j aZ,bW e l c d];split_ifs<;>ring
 have ba:∀(t:V),t∈V1 ->
  G.Z q z (λA=>G.Y A o t/\¬ G.Y A i j) =(q⁻¹*x)*m.Z q z (λA=>m.Y A s t/\¬ m.Y A i j):=by
  intro t ht;unfold Z;rw[vE,vE,<-L,qc a9,vK];refine vy rfl λe l=>?_;rw[<- a4,kb];refine vy rfl λc d=>?_;rw[a8.1 e l c d];simp only[a8.2.1 e l c d i R j aZ,a8.2.2 e l c d t ht];change(if (c≠∅/\m.Y e s t)/\¬ m.Y e i j then
   (m.w q z e*if c=∅ then 1 else q⁻¹)*∏ g∈c,z g else 0)=_
  by_cases h0:c=∅<;>by_cases aW:m.Y e s t<;>by_cases bG:m.Y e i j <;>(simp[h0,aW,bG];try ring)
 have M:=bM (λ_=>True) (λ_ _ _ _=>xq);simp only[Jg] at M;have aV:q⁻¹*x/(1+q⁻¹*x)=r:=by dsimp[r];field_simp[a3.ne',bn.ne']
 have bg:zj G q z i j o=r*zj m q z i j s:=by
  unfold zj vm;rw[Z8 (G.Q q z a3 hz).ne',Z8 (m.Q q z a3 bC).ne',ba i R,M,VD,aV]
 have bf:zi G q z i j o=r*zi m q z i j s:=by
  unfold zi vm;rw[Z8 (G.Q q z a3 hz).ne',Z8 (m.Q q z a3 bC).ne',ba j aZ,M,VD,aV]
 let P:=qa i j k
 have aX:P o∉V1.image P:=by
  intro hm;rcases vH.mp hm with⟨v,hv,bU⟩;rcases (qb i j k o v).mp bU.symm with rfl | ⟨N,_⟩ | ⟨N,_⟩
  ·exact aY hv
  ·exact aY (N ▸ R)
  ·exact aY (N ▸ aZ)
 have a7:=n (G.I G.O i j k) (V1.image P) (P s) (P o)
  aX (vB _ bk)
  (λg C=>⟨vB _ (bu g C).1,vB _ (bu g C).2⟩)
  (λg C=>(bN g C).imp
   (λ⟨a,b⟩=>⟨Z6 P a,Z6 P b⟩)
   (λ⟨a,b⟩=>⟨Z6 P a,Z6 P b⟩)) L.symm
 have br:(G.I G.O i j k).vl q z =(1+q⁻¹*x)*(m.I m.O i j k).vl q z:=by
  unfold vl Z;rw[vT,vT];change ∑ A∈(aP G.O),_=_;rw[<- L,qc a9,vK];refine vy rfl λe l=>?_;rw[<- a5,kb];refine vy rfl λc d=>?_;have N:=a7.1 e l c d;have bb:G.I (E1∪B) i j k=G.I G.O i j k:=by rw[L]
  rw[bb,N];change((m.I m.O i j k).w q z e*if c=∅ then 1 else q⁻¹)*∏ g∈c,z g=_;ring
 have bs:(G.I G.O i j k).Z q z
  (λA=>(G.I G.O i j k).Y A (P o) (P i)) =
  (q⁻¹*x)*(m.I m.O i j k).Z q z
   (λA=>(m.I m.O i j k).Y A (P s) (P i)):=by
  unfold Z;rw[vE,vE];change ∑ A∈(aP G.O),_=_;rw[<- L,qc a9,vK];refine vy rfl λe l=>?_;rw[<- a4,kb];refine vy rfl λc d=>?_;have N:=a7.1 e l c d;have bw:=a7.2.2 e l c d (P i) (vB _ R);have bb:G.I (E1∪B) i j k=G.I G.O i j k:=by rw[L]
  rw[bb,N];simp only[bw];change(if c≠∅/\(m.I m.O i j k).Y e (P s) (P i) then
   ((m.I m.O i j k).w q z e*if c=∅ then 1 else q⁻¹)*∏ g∈c,z g else 0)=_
  by_cases h0:c=∅<;>by_cases aW:(m.I m.O i j k).Y e (P s) (P i) <;>(simp[h0,aW];try ring)
 have bq:mG G q z i j o k=r*mG m q z i j s k:=by
  unfold mG vm;rw[bs,br,VD,aV]
 unfold jQ;rw[bg,bf,bq];exact jZ bT aW h1
lemma z0 (G:vk V E) (Ex Ey Ez:ZW E)
 {o i e:V} (z:o≠i) (q:o≠e) (n:i≠e)
 (bb:∀g∈Ex,(G.x g=o/\G.y g=i)\/(G.x g=i/\G.y g=o))
 (ba:∀g∈Ey,(G.x g=o/\G.y g=e)\/(G.x g=e/\G.y g=o))
 (a9:∀g∈Ez,(G.x g=i/\G.y g=e)\/(G.x g=e/\G.y g=i)) :
 ∀Ax∈(aP Ex),∀Ay∈(aP Ey),∀Az∈(aP Ez),
  let A:=(Ax∪Ay)∪Az
  let c1:=(aQ Ax);let c2:=(aQ Ay);let c3:=(aQ Az)
  (G.Y A i e ↔ c3\/(c1/\c2)) /\
  (G.Y A o i ↔ c1\/(c2/\c3)) /\
  (G.Y A o e ↔ c2\/(c1/\c3)) /\
  (G.vn A+(if c1/\c2\/c1/\c3\/c2/\c3 then 2 else if c1\/c2\/c3 then 1 else 0)=wl V):=by
 classical
 let VT:ZW V:={o,i,e}
 intro Ax bz Ay bx Az bw A c1 c2 c3;have aV:=vx.mp bz;have aU:=vx.mp bx;have W:=vx.mp bw;have a7:c1->G.Y A o i:=λ⟨g,c⟩=>by
  have hr:=G.U (vD Az (vD Ay c));rcases bb g (aV c) with⟨u,v⟩ | ⟨u,v⟩<;>[exact u ▸ v ▸ hr;exact u ▸ v ▸ hr.symm]
 have a6:c2->G.Y A o e:=λ⟨g,c⟩=>by
  have hr:=G.U (vD Az (vP Ax c));rcases ba g (aU c) with⟨u,v⟩ | ⟨u,v⟩<;>[exact u ▸ v ▸ hr;exact u ▸ v ▸ hr.symm]
 have a5:c3->G.Y A i e:=λ⟨g,c⟩=>by
  have hr:=G.U (vP (Ax∪Ay) c);rcases a9 g (W c) with⟨u,v⟩ | ⟨u,v⟩<;>[exact u ▸ v ▸ hr;exact u ▸ v ▸ hr.symm]
 have t:∀(P:Set (Sym2 V)),P={s(o,i),s(o,e)}\/P={s(o,i),s(i,e)} \/P={s(o,e),s(i,e)}\/P={s(o,i),s(o,e),s(i,e)} ->w3 (aN (ZT P))+2=wl V:=by
  intro P hP;let f:{v:V // v≠o/\v≠i}->(aN (ZT P)) :=λv=>(aO (ZT P)) v.1
  have L:(ZT P).Reachable o e/\(ZT P).Reachable i e:=by
   rcases hP with rfl | rfl | rfl | rfl
   ·have M:(ZT {s(o,i),s(o,e)}).Adj o i:=⟨Ql _ _,z⟩
    have C:(ZT {s(o,i),s(o,e)}).Adj o e:=⟨xm _ rfl,q⟩;exact⟨aR C,(aR M.symm).trans (aR C)⟩
   ·have M:(ZT {s(o,i),s(i,e)}).Adj o i:=⟨Ql _ _,z⟩
    have C:(ZT {s(o,i),s(i,e)}).Adj i e:=⟨xm _ rfl,n⟩;exact⟨(aR M).trans (aR C),(aR C)⟩
   ·have M:(ZT {s(o,e),s(i,e)}).Adj o e:=⟨Ql _ _,q⟩
    have C:(ZT {s(o,e),s(i,e)}).Adj i e:=⟨xm _ rfl,n⟩;exact⟨aR M,(aR C)⟩
   ·have M:(ZT {s(o,i),s(o,e),s(i,e)}).Adj o e:=⟨xm _ (Ql _ _),q⟩
    have C:(ZT {s(o,i),s(o,e),s(i,e)}).Adj i e:=⟨xm _ (xm _ rfl),n⟩;exact⟨aR M,(aR C)⟩
  have be:∀a b:V,(ZT P).Adj a b->a∈VT/\b∈VT:=by
   intro a b br;have bh:s(a,b)∈({s(o,i),s(o,e),s(i,e)}:Set (Sym2 V)):=by
    have hm:=br.1;rcases hP with rfl | rfl | rfl | rfl
    ·rcases hm with h | h<;>[exact wn h;exact wm (wn h)]
    ·rcases hm with h | h<;>[exact wn h;exact wm (wm h)]
    ·rcases hm with h | h<;>[exact wm (wn h);exact wm (wm h)]
    ·exact hm
   simp only[Set.mem_insert_iff,Set.mem_singleton_iff,xg] at bh;rcases bh with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)<;>simp[VT]
  have bq:wH f:=⟨by
   intro u v bt;obtain⟨p⟩:=ZS.eq.mp bt;have hk:∀a b:V,(ZT P).Walk a b->a∉VT->a=b:=by
    intro a b w ha;cases w with | nil=>rfl | @cons _ _ _ h _=>exact(ha (be _ _ h).1).elim
   by_cases hu:u.1=e
   ·by_cases hv:v.1=e
    ·exact wo (hu.trans hv.symm)
    ·have a4:v.1∉VT:=by simp[VT,v.2.1,v.2.2,hv]
     exact(a4 (by rw[hk v.1 u.1 p.reverse a4,hu];simp[VT])).elim
   ·have bc:u.1∉VT:=by simp[VT,u.2.1,u.2.2,hu]
    exact wo (hk u.1 v.1 p bc),
   λd=>by
    induction d using ZS.ind with | _ v =>
    by_cases hv:v=o
    ·subst hv;exact⟨⟨e,q.symm,n.symm⟩,ZS.eq.mpr L.1.symm⟩
    ·by_cases bn:v=i
     ·subst bn;exact⟨⟨e,q.symm,n.symm⟩,ZS.eq.mpr L.2.symm⟩
     ·exact⟨⟨v,hv,bn⟩,rfl⟩⟩
  rw[<- wP (wD f bq),wu];have a8:wl {v:V // v≠o/\v≠i}+2=wl V:=by
   have bp:(Finset.univ.filter (λv:V=>v≠o/\v≠i))=(Finset.univ.erase o).erase i:=by
    ext v;simp[and_comm]
   have:=Z6 ZB bp
   rw[kB (vC.mpr ⟨z.symm,vF _⟩),kB (vF _),kH] at this
   have hle:2<=wl V:=by
    have:({o,i}:ZW V).card<=wl V:=kt _
    rwa [kI z] at this
   rw[ZC];omega
  exact a8
 have bd:∀(P:Set (Sym2 V)),(∀x y:V,x≠y->((∃g∈A,(G.x g=x/\G.y g=y)\/(G.x g=y/\G.y g=x)) ↔ s(x,y)∈P)) ->G.s A=ZT P:=λP hP=>by
  ext x y;simp only[s,fromEdgeSet_adj];constructor
  ·rintro⟨aZ,h⟩;exact⟨(hP x y aZ).mp h,aZ⟩
  ·rintro⟨hp,aZ⟩;exact⟨aZ,(hP x y aZ).mpr hp⟩
 have S:¬ c1->¬ c2->∀a b:V,G.Y A a b->a=o->a=b:=λM C a b ⟨p⟩ ha=>by
  cases p with | nil=>rfl | @cons _ _ _ h _ =>
   rcases h with⟨_,g,c,he⟩;subst ha;simp only[A,vG] at c;rcases c with (c | c) | c
   ·exact(M ⟨g,c⟩).elim
   ·exact(C ⟨g,c⟩).elim
   ·rcases a9 g (W c) with⟨u,v⟩ | ⟨u,v⟩<;>rcases he with⟨p,_⟩ | ⟨_,p⟩ <;>
     first | exact(z (p.symm.trans u)).elim | exact(q (p.symm.trans u)).elim | exact(z (p.symm.trans v)).elim | exact(q (p.symm.trans v)).elim
 have R:¬ c1->¬ c3->∀a b:V,G.Y A a b->a=i->a=b:=λM bm a b ⟨p⟩ ha=>by
  cases p with | nil=>rfl | @cons _ _ _ h _ =>
   rcases h with⟨_,g,c,he⟩;subst ha;simp only[A,vG] at c;rcases c with (c | c) | c
   ·exact(M ⟨g,c⟩).elim
   ·rcases ba g (aU c) with⟨u,v⟩ | ⟨u,v⟩<;>rcases he with⟨p,_⟩ | ⟨_,p⟩ <;>
     first | exact(z.symm (p.symm.trans u)).elim | exact(n (p.symm.trans u)).elim | exact(z.symm (p.symm.trans v)).elim | exact(n (p.symm.trans v)).elim
   ·exact(bm ⟨g,c⟩).elim
 have N:¬ c2->¬ c3->∀a b:V,G.Y A a b->a=e->a=b:=λC bm a b ⟨p⟩ ha=>by
  cases p with | nil=>rfl | @cons _ _ _ h _ =>
   rcases h with⟨_,g,c,he⟩;subst ha;simp only[A,vG] at c;rcases c with (c | c) | c
   ·rcases bb g (aV c) with⟨u,v⟩ | ⟨u,v⟩<;>rcases he with⟨p,_⟩ | ⟨_,p⟩ <;>
     first | exact(q.symm (p.symm.trans u)).elim | exact(n.symm (p.symm.trans u)).elim | exact(q.symm (p.symm.trans v)).elim | exact(n.symm (p.symm.trans v)).elim
   ·exact(C ⟨g,c⟩).elim
   ·exact(bm ⟨g,c⟩).elim
 have j:∀{a b:V} (g:E) (x y:V),((G.x g=a/\G.y g=b)\/(G.x g=b/\G.y g=a)) ->
  (((G.x g=x/\G.y g=y)\/(G.x g=y/\G.y g=x)) ↔
   ((x=a/\y=b)\/(x=b/\y=a))):=by
  intro a b g x y hp;rcases hp with⟨u,v⟩ | ⟨u,v⟩<;>rw[u,v]
  ·exact⟨λh=>h.elim (λ⟨p,r⟩=>wn ⟨p.symm,r.symm⟩) (λ⟨p,r⟩=>wm ⟨r.symm,p.symm⟩),λh=>h.elim (λ⟨p,r⟩=>wn ⟨p.symm,r.symm⟩) (λ⟨p,r⟩=>wm ⟨r.symm,p.symm⟩)⟩
  ·exact⟨λh=>h.elim (λ⟨p,r⟩=>wm ⟨p.symm,r.symm⟩) (λ⟨p,r⟩=>wn ⟨r.symm,p.symm⟩),λh=>h.elim (λ⟨p,r⟩=>wm ⟨r.symm,p.symm⟩) (λ⟨p,r⟩=>wn ⟨p.symm,r.symm⟩)⟩
 have B:∀(P:Set (Sym2 V)),
  (∀x y:V,x≠y->(s(x,y)∈P ↔
   (c1/\((x=o/\y=i)\/(x=i/\y=o))) \/
   (c2/\((x=o/\y=e)\/(x=e/\y=o))) \/
   (c3/\((x=i/\y=e)\/(x=e/\y=i))))) ->
  G.s A=ZT P:=λP hP=>bd P λx y aZ=>by
  rw[hP x y aZ];constructor
  ·rintro⟨g,c,he⟩;simp only[A,vG] at c
   rcases c with (c | c) | c
   ·exact wn ⟨⟨g,c⟩,(j g x y (bb g (aV c))).mp he⟩
   ·exact wm (wn ⟨⟨g,c⟩,(j g x y (ba g (aU c))).mp he⟩)
   ·exact wm (wm ⟨⟨g,c⟩,(j g x y (a9 g (W c))).mp he⟩)
  ·rintro(⟨⟨g,c⟩,he⟩ | ⟨⟨g,c⟩,he⟩ | ⟨⟨g,c⟩,he⟩)
   ·exact⟨g,by simp[A,c],(j g x y (bb g (aV c))).mpr he⟩
   ·exact⟨g,by simp[A,c],(j g x y (ba g (aU c))).mpr he⟩
   ·exact⟨g,by simp[A,c],(j g x y (a9 g (W c))).mpr he⟩
 by_cases m:c1<;>by_cases l:c2<;>by_cases k:c3
 ·refine⟨by simp[m,l,k,a5 k],by simp[m,l,k,a7 m],by simp[m,l,k,a6 l],?_⟩
  simp only[m,l,k,J3,ay,Z9];unfold vn;rw[B {s(o,i),s(o,e),s(i,e)} λ_ _ _=>by simp[m,l,k]]
  exact t _ (wm (wm (wm rfl)))
 ·refine⟨by simp[m,l,k];exact(a7 m).symm.trans (a6 l),by simp[m,l,k,a7 m],by simp[m,l,k,a6 l],?_⟩
  simp only[m,l,k,J3,aj,Z9];unfold vn;rw[B {s(o,i),s(o,e)} λ_ _ _=>by simp[m,l,k]]
  exact t _ (wn rfl)
 ·refine⟨by simp[m,l,k,a5 k],by simp[m,l,k,a7 m],by simp[m,l,k];exact(a7 m).trans (a5 k),?_⟩
  simp only[m,l,k,J3,Jv,aj,Z9];unfold vn;rw[B {s(o,i),s(i,e)} λ_ _ _=>by simp[m,l,k]]
  exact t _ (wm (wn rfl))
 ·refine⟨by simp[m,l,k];intro h;exact n.symm (N l k e i h.symm rfl),by simp[m,l,k,a7 m],by simp[m,l,k];intro h;exact q.symm (N l k e o h.symm rfl),?_⟩
  simp only[m,l,k,Ju,ay,Ja,aj,Z9];exact qH G z A (by rcases m with⟨g,c⟩;exact⟨g,by simp[A,c]⟩)
   (λg c=>by
    simp only[A,vG] at c;rcases c with (c | c) | c
    ·exact bb g (aV c)
    ·exact(l ⟨g,c⟩).elim
    ·exact(k ⟨g,c⟩).elim)
 ·refine⟨by simp[m,l,k,a5 k],by simp[m,l,k];exact(a6 l).trans (a5 k).symm,by simp[m,l,k,a6 l],?_⟩
  simp only[m,l,k,J3,Jv,Z9];unfold vn;rw[B {s(o,e),s(i,e)} λ_ _ _=>by simp[m,l,k]]
  exact t _ (wm (wm (wn rfl)))
 ·refine⟨by simp[m,l,k];intro h;exact n (R m k i e h rfl),by simp[m,l,k];intro h;exact z.symm (R m k i o h.symm rfl),by simp[m,l,k,a6 l],?_⟩
  simp only[m,l,k,Ju,ay,Jv,aj,Z9];exact qH G q A (by rcases l with⟨g,c⟩;exact⟨g,by simp[A,c]⟩)
   (λg c=>by
    simp only[A,vG] at c;rcases c with (c | c) | c
    ·exact(m ⟨g,c⟩).elim
    ·exact ba g (aU c)
    ·exact(k ⟨g,c⟩).elim)
 ·refine⟨by simp[m,l,k,a5 k],by simp[m,l,k];intro h;exact z (S m l o i h rfl),by simp[m,l,k];intro h;exact q (S m l o e h rfl),?_⟩
  simp only[m,l,k,Ju,ay,Jv,Z9];exact qH G n A (by rcases k with⟨g,c⟩;exact⟨g,by simp[A,c]⟩)
   (λg c=>by
    simp only[A,vG] at c;rcases c with (c | c) | c
    ·exact(m ⟨g,c⟩).elim
    ·exact(l ⟨g,c⟩).elim
    ·exact a9 g (W c))
 ·have bC:Ax=∅:=xi.mp m
  have bB:Ay=∅:=xi.mp l;have bA:Az=∅:=xi.mp k;subst bC bB bA;have bj:∀a b:V,G.Y ∅ a b->a=b:=λa b ⟨p⟩=>by cases p with | nil=>rfl | @cons _ _ _ h _=>simp[s] at h
  refine⟨by simp[A,c1,c2,c3];exact λh=>n (bj _ _ h),by simp[A,c1,c2,c3];exact λh=>z (bj _ _ h),by simp[A,c1,c2,c3];exact λh=>q (bj _ _ h),by simp[A,c1,c2,c3,zA]⟩
lemma jT (G:vk V E) (q:ℝ) (z:E->ℝ) (P:0<q)
 (Ex Ey Ez:ZW E) (a6:Disjoint Ex Ey) (a5:Disjoint Ex Ez) (a4:Disjoint Ey Ez)
 {o s1 s2:V} (a3:o≠s1) (aZ:o≠s2) (aY:s1≠s2)
 (bf:∀g∈Ex,(G.x g=o/\G.y g=s1)\/(G.x g=s1/\G.y g=o))
 (be:∀g∈Ey,(G.x g=o/\G.y g=s2)\/(G.x g=s2/\G.y g=o))
 (bd:∀g∈Ez,(G.x g=s1/\G.y g=s2)\/(G.x g=s2/\G.y g=s1))
 (x y ze T0 L a1 a2 c b:ℝ)
 (N:x=(∏ g∈Ex,(1+z g))-1)
 (M:y=(∏ g∈Ey,(1+z g))-1)
 (k:ze=(∏ g∈Ez,(1+z g))-1)
 (n:T0=x*y+ze*(x+y)+x*y*ze)
 (r:L=q ^ 2+q*(x+y+ze)+T0)
 (a7:0<L)
 (m:a1=(T0+q*x)/L)
 (l:a2=(T0+q*y)/L)
 (S:c=(T0+q*ze)/L)
 (W:b=T0/L) (w0 wx wy wz wall:ℝ) :
 ∑ Ax∈(aP Ex),∑ Ay∈(aP Ey),∑ Az∈(aP Ez),
  (let i:=(aQ Ax);let h:=(aQ Ay);let f:=(aQ Az)
   if (i/\h)\/(i/\f)\/(h/\f) then wall
   else if i then wx else if h then wy else if f then wz else w0) *
  (q ^ (-(wl V:ℤ))*G.w q z ((Ax∪Ay)∪Az)) =
 (q⁻¹ ^ 2*L)*((1-a1-a2-c+2*b)*w0+(a1-b)*wx+(a2-b)*wy +(c-b)*wz+b*wall):=by
 classical
 have j:=z0 G Ex Ey Ez a3 aZ aY bf be bd;have e:∀(Bx:ZW E) (s:ℝ),s=(∏ g∈Bx,(1+z g))-1->∀(p:Bool->ℝ),∑ A∈(aP Bx),p (decide (aQ A))*∏ g∈A,z g=p false+p true*s:=λBx s hs p=>by
  rw[<- v7 _ _ (vV Bx)];simp only[Qm,decide_false,kn,Jz];congr 1;rw[show ∑ A∈(aP Bx).erase ∅,p (decide (aQ A))*∏ g∈A,z g =
   p true*∑ A∈(aP Bx).erase ∅,∏ g∈A,z g by
    rw[vK];exact vy rfl λA hA=>by simp[v0.mpr (vC.mp hA).1],
   qh,hs]
 set cV:ℝ:=q ^ (-(wl V:ℤ));set c0:ℝ:=q⁻¹ ^ 2*L;let a:Bool->Bool->Bool->ℝ:=λi h f =>
  (if (i && h) || (i && f) || (h && f) then wall
   else if i then wx else if h then wy else if f then wz else w0) *
  q⁻¹ ^ (if (i && h) || (i && f) || (h && f) then 2
   else if i || h || f then 1 else 0)
 have bb:∀Ax∈(aP Ex),∀Ay∈(aP Ey),∀Az∈(aP Ez),
  (let i:=(aQ Ax);let h:=(aQ Ay);let f:=(aQ Az)
   if (i/\h)\/(i/\f)\/(h/\f) then wall
   else if i then wx else if h then wy else if f then wz else w0) *
  (cV*G.w q z ((Ax∪Ay)∪Az)) =
  a (decide (aQ Ax)) (decide (aQ Ay)) (decide (aQ Az)) *
  (∏ g∈Ax,z g)*(∏ g∈Ay,z g)*(∏ g∈Az,z g):=by
  intro Ax v Ay u Az t;have hc:=(j Ax v Ay u Az t).2.2.2;have a9:=ko.mpr ⟨a5,a4⟩;have C:=vx.mp v;have B:=vx.mp u;have a8:=vx.mp t;unfold w cV;rw[v4 (a9.mono (ww C B) a8),v4 (a6.mono C B),zpow_neg,zpow_natCast]
  have bc:=JH (wl V) P.ne';set d:=if ((aQ Ax)/\(aQ Ay))\/((aQ Ax)/\(aQ Az))\/((aQ Ay)/\(aQ Az)) then 2
   else if (aQ Ax)\/(aQ Ay)\/(aQ Az) then 1 else 0
  have hq:=Z6 (q ^ ·) hc;rw[Jy] at hq
  have R:(q ^ wl V)⁻¹*q ^ G.vn ((Ax∪Ay)∪Az)=q⁻¹ ^ d:=by
   rw[inv_pow];field_simp[bc,JH d P.ne'];linarith [hq]
  have bh:(q ^ wl V)⁻¹*(q ^ G.vn ((Ax∪Ay)∪Az) *((∏ g∈Ax,z g)*(∏ g∈Ay,z g)*(∏ g∈Az,z g))) =q⁻¹ ^ d*(∏ g∈Ax,z g)*(∏ g∈Ay,z g)*(∏ g∈Az,z g):=by rw[<- R];ring
  rw[bh];dsimp only[a,d];cases h1b:decide (aQ Ax)<;>cases h2b:decide (aQ Ay)<;>cases h3b:decide (aQ Az) <;>
   simp_all only [decide_eq_true_eq,decide_eq_false_iff_not,wE,Za,Zg,Zh,Zx,J3,Ju,ae,ay,Jw,Jv,Z9,Ja]<;>ring
 rw[vy rfl λAx v=>vy rfl λAy u=>vy rfl λAz t=>bb Ax v Ay u Az t];have h3:∀Ax Ay,∑ Az∈(aP Ez),a (decide (aQ Ax)) (decide (aQ Ay)) (decide (aQ Az)) *(∏ g∈Ax,z g)*(∏ g∈Ay,z g)*(∏ g∈Az,z g) =(a (decide (aQ Ax)) (decide (aQ Ay)) false+a (decide (aQ Ax)) (decide (aQ Ay)) true*ze) *(∏ g∈Ax,z g)*(∏ g∈Ay,z g):=λAx Ay=>by rw[show (∑ Az∈(aP Ez),a (decide (aQ Ax)) (decide (aQ Ay)) (decide (aQ Az)) *(∏ g∈Ax,z g)*(∏ g∈Ay,z g)*(∏ g∈Az,z g)) =(∑ Az∈(aP Ez),a (decide (aQ Ax)) (decide (aQ Ay)) (decide (aQ Az))*∏ g∈Az,z g) *((∏ g∈Ax,z g)*(∏ g∈Ay,z g)) by rw[kb];exact vy rfl λ_ _=>by ring,e Ez ze k];ring
 rw[vy rfl λAx _=>vy rfl λAy _=>h3 Ax Ay];have bg:∀Ax,∑ Ay∈(aP Ey),(a (decide (aQ Ax)) (decide (aQ Ay)) false +a (decide (aQ Ax)) (decide (aQ Ay)) true*ze)*(∏ g∈Ax,z g)*(∏ g∈Ay,z g) =
  ((a (decide (aQ Ax)) false false+a (decide (aQ Ax)) false true*ze) +(a (decide (aQ Ax)) true false+a (decide (aQ Ax)) true true*ze)*y)*(∏ g∈Ax,z g):=λAx=>by
  rw[show (∑ Ay∈(aP Ey),(a (decide (aQ Ax)) (decide (aQ Ay)) false +a (decide (aQ Ax)) (decide (aQ Ay)) true*ze)*(∏ g∈Ax,z g)*(∏ g∈Ay,z g)) =
   (∑ Ay∈(aP Ey),(a (decide (aQ Ax)) (decide (aQ Ay)) false +a (decide (aQ Ax)) (decide (aQ Ay)) true*ze)*∏ g∈Ay,z g)*(∏ g∈Ax,z g) by
    rw[kb];exact vy rfl λ_ _=>by ring,
    e Ey y M (λb=>a (decide (aQ Ax)) b false+a (decide (aQ Ax)) b true*ze)]
 rw[vy rfl λAx _=>bg Ax,e Ex x N (λb=>(a b false false+a b false true*ze)+(a b true false+a b true true*ze)*y)]
 dsimp only[a,c0];rw[m,l,S,W];simp only[Za,Zg,Zh,Zx,wE,Z9,Ja,ar,ak]
 field_simp[P.ne',a7.ne'];rw[r,n];ring
open Classical in
lemma jI (cV d j i b q f e:ℝ)
 (c h a g:Prop) (p:¬(c/\h)) (o:¬(a/\g)) :
 cV*f*e*(d*((j-b)*(if c then (1:ℝ) else 0)+(i-b)*(if a then 1 else 0) +b*(if (c/\g)\/(h/\a) then 0 else if c/\a then q else if c\/a then 1 else 0))) =
 (if c/\¬a/\¬g then cV*d*j*f*e else 0) +
 (if (¬c/\¬h)/\a then cV*d*i*f*e else 0) +
 (if c/\a then (cV*d*(j+i-2*b)+cV*d*b*q)*f*e else 0) +
 (if c/\g then cV*d*(j-b)*f*e else 0) +
 (if h/\a then cV*d*(i-b)*f*e else 0):=by
 by_cases n:c<;>by_cases m:h<;>by_cases l:a<;>by_cases k:g
 all_goals try exact(p ⟨n,m⟩).elim
 all_goals try exact(o ⟨l,k⟩).elim
 all_goals (simp[n,m,l,k];try ring)
lemma qZ {U:Type u} [ZY U] [ZV U] (K:vk U E)
 (M L:ZW E) (h m:ZW U)
 (f:∀g∈M,K.x g∈h/\K.y g∈h)
 (e:∀g∈L,K.x g∈m/\K.y g∈m)
 (n k:U->Prop)
 (G:∀v∈h,∀w∈h,(K.s M).Adj v w->(n v ↔ n w))
 (C:∀v∈m,∀w∈m,(K.s L).Adj v w->(k v ↔ k w))
 (B:∀x∈h∩m,n x ↔ k x)
 (x y:U) (N:K.Y (M∪L) x y) :
 ((if x∈h then n x else k x) ↔ (if y∈h then n y else k y)):=by
 obtain⟨p⟩:=N;induction p with
 | nil=>exact xq
 | @cons a b _ R _ ih =>
  refine Iff.trans ?_ ih;rcases R with⟨r,g,P,l⟩;rcases vG.mp P with d | c
  ·have z:=l.elim (λ⟨u',_⟩=>u' ▸ (f g d).1) (λ⟨_,v'⟩=>v' ▸ (f g d).2)
   have q:=l.elim (λ⟨_,v'⟩=>v' ▸ (f g d).2) (λ⟨u',_⟩=>u' ▸ (f g d).1);rw[Jf z,Jf q];exact G a z b q ⟨r,g,d,l⟩
  ·have t:=l.elim (λ⟨u',_⟩=>u' ▸ (e g c).1) (λ⟨_,v'⟩=>v' ▸ (e g c).2)
   have o:=l.elim (λ⟨_,v'⟩=>v' ▸ (e g c).2) (λ⟨u',_⟩=>u' ▸ (e g c).1);have i:∀x,x∈m->((if x∈h then n x else k x) ↔ k x):=λx A=>by
    by_cases j:x∈h
    ·rw[Jf j];exact B x (vJ.mpr ⟨j,A⟩)
    ·rw[Je j]
   exact(i a t).trans ((C a t b o ⟨r,g,c,l⟩).trans (i b o).symm)
lemma jd {U:Type u} [ZY U] [ZV U] (K:vk U E)
 (f e:ZW E) (d r:ZW U) (c:U)
 (q:∀g∈f,K.x g∈d/\K.y g∈d)
 (p:∀g∈e,K.x g∈r/\K.y g∈r)
 (A:d∩r={c}) (n:c∈d) {a b:U}
 (t:K.Y (f∪e) a b) :
 (a∈d->b∉d->K.Y f a c/\K.Y e b c) /\
 (a∈d->b=c->K.Y f a c) /\
 (a∉d->b=c->K.Y e a c):=by
 have C:∀{u v},K.Y (f∪e) u v->u∈d->(v∉d\/v=c)->K.Y f u c:=λk o j=>by
  have h:=qZ K f e d r q p (K.Y f · c) (λ_=>True)
   (λ_ _ _ _ ad=>⟨(aR ad.symm).trans,(aR ad).trans⟩) (λ_ _ _ _ _=>xq)
   (λx z=>by have i:x=c:=(by simpa[A] using z);subst i;exact VL (.refl _) J4)
   _ _ k
  rcases j with j | rfl
  ·simp only[o,j,Z9,Ja] at h;exact h.mpr J4
  ·simp only[o,n,Z9] at h;exact h.mpr (.refl _)
 have B:∀{u v},K.Y (f∪e) u v->u∉d->(v∈d\/v=c)->K.Y e u c:=λk o j=>by
  have h:=qZ K f e d r q p (λ_=>True) (K.Y e · c)
   (λ_ _ _ _ _=>xq) (λ_ _ _ _ ad=>⟨(aR ad.symm).trans,(aR ad).trans⟩)
   (λx z=>by have i:x=c:=(by simpa[A] using z);subst i;exact VL J4 (.refl _))
   _ _ k
  rcases j with j | rfl
  ·simp only[o,j,Ja,Z9] at h;exact h.mpr J4
  ·simp only[o,n,Ja,Z9] at h;exact h.mpr J4
 exact⟨λm l=>⟨C t m (wn l),B t.symm l (wn m)⟩,λm l=>C t m (wm l),λm l=>B t m (wm l)⟩
lemma z5 {U:Type u} [ZY U] [ZV U] (K:vk U E)
 (f c:ZW E) (i j:ZW U) {o e d r:U}
 (n:∀g∈f,K.x g∈i/\K.y g∈i)
 (m:∀g∈c,K.x g∈j/\K.y g∈j)
 (B:i∩j={e,d}) (A:o∉i) (l:r∈i)
 (z:K.Y (f∪c) o r) :
 (K.Y c o e/\K.Y f e r)\/(K.Y c o d/\K.Y f d r):=by
 have h:=qZ K f c i j n m
  (λv=>(K.Y c o e/\K.Y f e v)\/(K.Y c o d/\K.Y f d v))
  (λv=>K.Y c o v\/(K.Y c o e/\K.Y c d v/\K.Y f e d) \/(K.Y c o d/\K.Y c e v/\K.Y f e d))
  (λ_ _ _ _ ad=>⟨λp=>p.imp (λ⟨a,b⟩=>⟨a,b.trans (aR ad)⟩) (λ⟨a,b⟩=>⟨a,b.trans (aR ad)⟩),λp=>p.imp (λ⟨a,b⟩=>⟨a,b.trans (aR ad.symm)⟩) (λ⟨a,b⟩=>⟨a,b.trans (aR ad.symm)⟩)⟩)
  (λ_ _ _ _ ad=>⟨λp=>p.imp (λa=>a.trans (aR ad))
   (λq=>q.imp (λ⟨a,b,c'⟩=>⟨a,b.trans (aR ad),c'⟩) (λ⟨a,b,c'⟩=>⟨a,b.trans (aR ad),c'⟩)),
   λp=>p.imp (λa=>a.trans (aR ad.symm))
    (λq=>q.imp (λ⟨a,b,c'⟩=>⟨a,b.trans (aR ad.symm),c'⟩) (λ⟨a,b,c'⟩=>⟨a,b.trans (aR ad.symm),c'⟩))⟩)
  (λx t=>by
   have k:x=e\/x=d:=by simpa[B] using t
   rcases k with rfl | rfl
   ·exact⟨λp=>p.elim (λ⟨a,_⟩=>wn a) (λ⟨a,b⟩=>wm (wm ⟨a,.refl _,b.symm⟩)),λp=>p.elim (λa=>wn ⟨a,.refl _⟩) (λq=>q.elim (λ⟨a,_,_⟩=>wn ⟨a,.refl _⟩) (λ⟨a,_,c'⟩=>wm ⟨a,c'.symm⟩))⟩
   ·exact⟨λp=>p.elim (λ⟨a,b⟩=>wm (wn ⟨a,.refl _,b⟩)) (λ⟨a,_⟩=>wn a),λp=>p.elim (λa=>wm ⟨a,.refl _⟩) (λq=>q.elim (λ⟨a,_,c'⟩=>wn ⟨a,c'⟩) (λ⟨a,_,_⟩=>wm ⟨a,.refl _⟩))⟩)
  o r z
 simp only[A,l,Ja,Z9] at h;exact h.mp (wn (.refl _))
omit [Fintype V] [DecidableEq V] in
lemma jr (G:vk V E)
 (c b Ex Ey Ez:ZW E)
 (n:Disjoint c b) (m:Disjoint c Ex) (l:Disjoint c Ey) (k:Disjoint c Ez)
 (j:Disjoint b Ex) (i:Disjoint b Ey) (h:Disjoint b Ez)
 (g:Disjoint Ex Ey) (e:Disjoint Ex Ez) (d:Disjoint Ey Ez)
 (o:(c∪b)∪((Ex∪Ey)∪Ez)=G.O) (f:ZW E->ℝ) :
 ∑ A∈(aP G.O),f A =
 ∑ q∈(aP c),∑ p∈(aP b),∑ Ax∈(aP Ex),∑ Ay∈(aP Ey),∑ Az∈(aP Ez),f ((q∪p)∪((Ax∪Ay)∪Az)):=by
 have a:Disjoint (c∪b) ((Ex∪Ey)∪Ez) :=
  ko.mpr
   ⟨v9.mpr ⟨v9.mpr ⟨m,l⟩,k⟩,v9.mpr ⟨v9.mpr ⟨j,i⟩,h⟩⟩
 rw[<- o,qc a,qc n];refine vy rfl λq _=>vy rfl λp _=>?_;rw[qc (ko.mpr ⟨e,d⟩)];exact qc g _
lemma jE (G:vk V E) (q:ℝ) (z:E->ℝ)
 (P:0<q) (bl:q<1) (hz:∀g∈G.O,0<z g)
 (E1 W Ex Ey Ez:ZW E)
 (_:Disjoint E1 W) (bL:Disjoint E1 Ex) (bK:Disjoint E1 Ey) (bJ:Disjoint E1 Ez)
 (bI:Disjoint W Ex) (bG:Disjoint W Ey) (bF:Disjoint W Ez)
 (_:Disjoint Ex Ey) (_:Disjoint Ex Ez) (_:Disjoint Ey Ez)
 (b8:(E1∪W)∪((Ex∪Ey)∪Ez)=G.O)
 (be:(aQ Ex)) (bd:(aQ Ey)) (bc:(aQ Ez))
 (S p:ZW V) {i j k l o:V}
 (r:i≠j) (bD:k≠i) (bC:k≠j) (hs2i:l≠i) (hs2j:l≠j)
 (aZ:o∉S) (bE:o∉p) (bM:S∪p=Finset.univ.erase o)
 (hI:S∩p={i,j})
 (aY:k∈S) (aX:l∈p)
 (bV:∀g∈E1,G.x g∈S/\G.y g∈S)
 (bf:∀g∈W,G.x g∈p/\G.y g∈p)
 (bT:∀g∈Ex,(G.x g=o/\G.y g=k)\/(G.x g=k/\G.y g=o))
 (bS:∀g∈Ey,(G.x g=o/\G.y g=l)\/(G.x g=l/\G.y g=o))
 (bR:∀g∈Ez,(G.x g=k/\G.y g=l)\/(G.x g=l/\G.y g=k)) :
 let x:=(∏ g∈Ex,(1+z g))-1
 let y:=(∏ g∈Ey,(1+z g))-1
 let ze:=(∏ g∈Ez,(1+z g))-1
 let T0:=x*y+ze*(x+y)+x*y*ze
 let D0:=q ^ 2+q*(x+y+ze)+T0
 let a1:=(T0+q*x)/D0;let a2:=(T0+q*y)/D0;let b:=T0/D0
 let M:vk V E:=⟨E1,G.x,G.y⟩
 let L:vk V E:=⟨W,G.x,G.y⟩
 let a7:=E1∪W;let ET:=(Ex∪Ey)∪Ez
 let f:ZW V:=S∪p;let R:ZW V:={o,k,l}
 (∀g∈G.O,0<=z g)/\k≠l/\o≠k/\o≠l/\o≠i/\o≠j /\
 0<x/\0<y/\0<ze/\0<T0/\0<D0/\0<a1/\0<a2/\0<b /\
 b/a2<=1/\b/a1<=1/\Disjoint a7 ET/\f∪R=wq/\f∩R={k,l} /\
 (∀g∈a7,G.x g∈f/\G.y g∈f)/\(∀g∈ET,G.x g∈R/\G.y g∈R) /\
 (∀g∈M.O,0<=z g)/\(∀g∈L.O,0<=z g) /\
 0<M.Z q z (λA=>¬ M.Y A i j)/\0<L.Z q z (λA=>¬ L.Y A i j) /\
 S∪(p∪{o})=wq/\S∩(p∪{o})={i,j} /\
 (∀g∈W,G.x g∈p∪{o}/\G.y g∈p∪{o}):=by
 classical
 have N:∀g∈G.O,0<=z g:=λg d=>(hz g d).le;have e:∀{g:E},g∈E1\/g∈W\/g∈Ex\/g∈Ey\/g∈Ez->g∈G.O:=λh=>by rw[<- b8];rcases h with h | h | h | h | h<;>simp[h]
 have bg:k≠l:=λh=>by
  have:k∈S∩p:=vJ.mpr ⟨aY,h ▸ aX⟩
  rw[hI] at this;simp[bD,bC] at this
 have bj:o≠k:=λh=>aZ (h ▸ aY);have bh:o≠l:=λh=>bE (h ▸ aX);have b7:o≠i:=λh=>aZ (h ▸ (vJ.mp (by rw[hI];simp)).1);have b6:o≠j:=λh=>aZ (h ▸ (vJ.mp (by rw[hI];simp)).1);let x:=(∏ g∈Ex,(1+z g))-1
 let y:=(∏ g∈Ey,(1+z g))-1
 let ze:=(∏ g∈Ez,(1+z g))-1
 have a:∀(B:ZW E),(aQ B)->(∀g∈B,g∈G.O) ->0<(∏ g∈B,(1+z g))-1:=λB ⟨g0,bm⟩ bu=>by
  have hgt:1<∏ g∈B,(1+z g):=by
   have h1':1+z g0<=∏ g∈B,(1+z g):=by
    rw[<- QH B (λg=>1+z g) bm];have hrest:1<=∏ g∈B.erase g0,(1+z g):=xf λg d=>by linarith [hz g (bu g (vL d))]
    nlinarith [hz g0 (bu g0 bm)]
   linarith [hz g0 (bu g0 bm)]
  linarith
 have hx:0<x:=a Ex be λg d=>e (wm (wm (wn d)));have hy:0<y:=a Ey bd λg d=>e (wm (wm (wm (wn d))));have bA:0<ze:=a Ez bc λg d=>e (wm (wm (wm (wm d))));let T0:=x*y+ze*(x+y)+x*y*ze
 let D0:=q ^ 2+q*(x+y+ze)+T0
 let a1:=(T0+q*x)/D0
 let a2:=(T0+q*y)/D0
 let c:=(T0+q*ze)/D0
 let b:=T0/D0
 let η:=b/a2
 let ξ:=b/a1
 let ρ:=c*a1*a2/b ^ 2
 have aW:=zf P bl hx hy bA;have bN:0<T0:=by positivity
 have a6:0<D0:=by positivity
 have a4:0<a1:=JO (by positivity) a6;have a3:0<a2:=JO (by positivity) a6;have bo:0<b:=aW.1;have hη0:0<=η:=Jm bo.le a3.le;have hη1:η<=1:=(ap a3).mpr aW.2.2.1.le;have hξ0:0<=ξ:=Jm bo.le a4.le;have hξ1:ξ<=1:=(ap a4).mpr aW.2.1.le;let M:vk V E:=⟨E1,G.x,G.y⟩
 let L:vk V E:=⟨W,G.x,G.y⟩
 let a7:=E1∪W
 let ET:=(Ex∪Ey)∪Ez
 have bn:Disjoint a7 ET :=
  ko.mpr
   ⟨v9.mpr ⟨v9.mpr ⟨bL,bK⟩,bJ⟩,v9.mpr ⟨v9.mpr ⟨bI,bG⟩,bF⟩⟩
 let f:ZW V:=S∪p
 let R:ZW V:={o,k,l}
 have br:f∪R=wq:=by
  ext v;by_cases hv:v=o
  ·subst hv;simp[R]
  ·have hm:v∈S∪p:=by rw[bM];exact vC.mpr ⟨hv,vF v⟩
   simp[f,R,hm]
 have bs:f∩R={k,l}:=by
  ext v;simp only[vJ,R,vX,vW,f,vG];constructor
  ·rintro⟨b9,rfl | rfl | rfl⟩
   ·exact(b9.elim aZ bE).elim
   ·exact wn rfl
   ·exact wm rfl
  ·rintro(rfl | rfl)
   ·exact⟨wn aY,wm (wn rfl)⟩
   ·exact⟨wm aX,wm (wm rfl)⟩
 have bt:∀g∈a7,G.x g∈f/\G.y g∈f:=λg d =>
  (vG.mp d).elim
   (λh=>⟨vD _ (bV g h).1,vD _ (bV g h).2⟩)
   (λh=>⟨vP _ (bf g h).1,vP _ (bf g h).2⟩)
 have bU:∀g∈ET,G.x g∈R/\G.y g∈R:=λg d=>by
  simp only[ET,vG] at d;rcases d with (d | d) | d
  ·rcases bT g d with⟨u,v⟩ | ⟨u,v⟩<;>simp[u,v,R]
  ·rcases bS g d with⟨u,v⟩ | ⟨u,v⟩<;>simp[u,v,R]
  ·rcases bR g d with⟨u,v⟩ | ⟨u,v⟩<;>simp[u,v,R]
 have hT_spec:=z0 G Ex Ey Ez bj bh bg bT bS bR;set v1:=zj M q z i j k;set v2:=zi M q z i j k;set u:=v1+v2;set w1:=zj L q z i j l;set w2:=zi L q z i j l;set t:=w1+w2;set m:=mG M q z i j k r;set n:=mG L q z i j l r;set h:=1-q;set B:=h*u*t+q*(v1*w2+v2*w1);set R1:=(1-t)*v1+(1-u)*w1+q*(v1*w1);set R2:=(1-t)*v2+(1-u)*w2+q*(v2*w2);set C:=m+n-(1+h)*m*n;have bb:∀g∈M.O,0<=z g:=λg d=>N g (e (wn d));have ba:∀g∈L.O,0<=z g:=λg d=>N g (e (wm (wn d)));set S1:=M.Z q z (λA=>¬ M.Y A i j);set S2:=L.Z q z (λA=>¬ L.Y A i j);set Z1m:=(M.I M.O i j r).vl q z;set Z2m:=(L.I L.O i j r).vl q z;have bP:0<S1:=by
  have:=(zy M q z P bl bb k i j r).1
  unfold vm at this;exact(Jj (M.Q q z P bb)).mp this
 have bO:0<S2:=by
  have:=(zy L q z P bl ba l i j r).1
  unfold vm at this;exact(Jj (L.Q q z P ba)).mp this
 have hZ1mp:=(M.I M.O i j r).Q q z P bb;have hZ2mp:=(L.I L.O i j r).Q q z P ba;let G12:vk V E:=⟨E1∪W,G.x,G.y⟩
 let ET:=(Ex∪Ey)∪Ez
 have bp:S∪(p∪{o})=wq:=by
  ext v;by_cases hv:v=o
  ·subst hv;simp
  ·have:v∈Finset.univ.erase o:=vC.mpr ⟨hv,vF v⟩
   rw[<- bM] at this;simp[this]
 have bq:S∩(p∪{o})={i,j}:=by
  ext v;simp only[vJ,vG,vW];constructor
  ·rintro⟨bB,b5 | rfl⟩
   ·exact hI ▸ vJ.mpr ⟨bB,b5⟩
   ·exact(aZ bB).elim
  ·intro hv;have:=hI.symm ▸ hv;exact⟨(vJ.mp this).1,wn (vJ.mp this).2⟩
 have a5:∀g∈W,G.x g∈p∪{o}/\G.y g∈p∪{o}:=λg d =>
  ⟨vD _ (bf g d).1,vD _ (bf g d).2⟩
 exact⟨N,bg,bj,bh,b7,b6,hx,hy,bA,bN,a6,a4,a3,bo,hη1,hξ1,bn,br,bs,bt,bU,bb,ba,bP,bO,bp,bq,a5⟩
set_option maxHeartbeats 400000 in
lemma jX (G:vk V E) (q:ℝ) (z:E->ℝ)
 (bQ:0<q) (el:q<1) (hz:∀g∈G.O,0<z g)
 (E1 E2 Ex Ey Ez:ZW E)
 (cE:Disjoint E1 E2) (ds:Disjoint E1 Ex) (dr:Disjoint E1 Ey) (dq:Disjoint E1 Ez)
 (dp:Disjoint E2 Ex) (dn:Disjoint E2 Ey) (dm:Disjoint E2 Ez)
 (cD:Disjoint Ex Ey) (cC:Disjoint Ex Ez) (cB:Disjoint Ey Ez)
 (d7:(E1∪E2)∪((Ex∪Ey)∪Ez)=G.O)
 (dd:(aQ Ex)) (dc:(aQ Ey)) (db:(aQ Ez))
 (V1 V2:ZW V) {i j k l o:V}
 (bw:i≠j) (dX:k≠i) (dV:k≠j) (dg:l≠i) (df:l≠j)
 (d0:o∉V1) (dZ:o∉V2) (er:V1∪V2=Finset.univ.erase o)
 (hI:V1∩V2={i,j})
 (bP:k∈V1) (b9:l∈V2)
 (bx:∀g∈E1,G.x g∈V1/\G.y g∈V1)
 (de:∀g∈E2,G.x g∈V2/\G.y g∈V2)
 (dL:∀g∈Ex,(G.x g=o/\G.y g=k)\/(G.x g=k/\G.y g=o))
 (dK:∀g∈Ey,(G.x g=o/\G.y g=l)\/(G.x g=l/\G.y g=o))
 (dJ:∀g∈Ez,(G.x g=k/\G.y g=l)\/(G.x g=l/\G.y g=k)) :
 let x:=(∏ g∈Ex,(1+z g))-1
 let y:=(∏ g∈Ey,(1+z g))-1
 let ze:=(∏ g∈Ez,(1+z g))-1
 let T0:=x*y+ze*(x+y)+x*y*ze
 let D0:=q ^ 2+q*(x+y+ze)+T0
 let a1:=(T0+q*x)/D0
 let a2:=(T0+q*y)/D0
 let c:=(T0+q*ze)/D0
 let b:=T0/D0
 let m:vk V E:=⟨E1,G.x,G.y⟩
 let n:vk V E:=⟨E2,G.x,G.y⟩
 let v1:=zj m q z i j k;let v2:=zi m q z i j k;let u:=v1+v2
 let w1:=zj n q z i j l;let w2:=zi n q z i j l;let t:=w1+w2
 let h:=1-q
 let B:=h*u*t+q*(v1*w2+v2*w1)
 let R1:=(1-t)*v1+(1-u)*w1+q*(v1*w1)
 let R2:=(1-t)*v2+(1-u)*w2+q*(v2*w2);zj G q z i j o=((a1-b)*v1+(a2-b)*w1+b*R1)/(1-c*B) /\
 zi G q z i j o=((a1-b)*v2+(a2-b)*w2+b*R2)/(1-c*B):=by
 classical
 let x:=(∏ g∈Ex,(1+z g))-1;let y:=(∏ g∈Ey,(1+z g))-1;let ze:=(∏ g∈Ez,(1+z g))-1
 let T0:=x*y+ze*(x+y)+x*y*ze;let D0:=q ^ 2+q*(x+y+ze)+T0
 let a1:=(T0+q*x)/D0;let a2:=(T0+q*y)/D0;let c:=(T0+q*ze)/D0;let b:=T0/D0
 let m:vk V E:=⟨E1,G.x,G.y⟩;let n:vk V E:=⟨E2,G.x,G.y⟩
 let eB:=E1∪E2;let ET:=(Ex∪Ey)∪Ez;let bu:ZW V:=V1∪V2;let VT:ZW V:={o,k,l}
 let aU:vk V E:=⟨eB,G.x,G.y⟩;rcases jE G q z bQ el hz E1 E2 Ex Ey Ez cE ds dr dq dp dn dm cD cC cB d7 dd dc db V1 V2 bw dX dV dg df d0 dZ er hI bP b9 bx de dL dK dJ with
  ⟨dD,cw,dj,di,hoi,hoj,hx,hy,hze,hT0p,dz,ha1p,ha2p,hbp,hη1,hξ1,dH,dI,bZ,cQ,dy,eh,eg,cO,cN,bg,bh,a5⟩
 have bR:=z0 G Ex Ey Ez dj di cw dL dK dJ;set v1:=zj m q z i j k;set v2:=zi m q z i j k;set u:=v1+v2;set w1:=zj n q z i j l;set w2:=zi n q z i j l;set t:=w1+w2;set h:=1-q;set B:=h*u*t+q*(v1*w2+v2*w1);set R1:=(1-t)*v1+(1-u)*w1+q*(v1*w1);set R2:=(1-t)*v2+(1-u)*w2+q*(v2*w2);set S1:=m.Z q z (λA=>¬ m.Y A i j);set S2:=n.Z q z (λA=>¬ n.Y A i j);have bf:∀d∈(aP E1),∀e∈(aP E2),¬ m.Y d i j->¬ n.Y e i j ->(aU.Y (d∪e) k l ↔ (m.Y d k i/\n.Y e l i)\/(m.Y d k j/\n.Y e l j)) /\(∀r:V,(r=i\/r=j)->(aU.Y (d∪e) k r ↔ m.Y d k r)) /\(∀r:V,(r=i\/r=j)->(aU.Y (d∪e) l r ↔ n.Y e l r)):=by
  intro d a7 e a6 bG bz;have ba:=vx.mp a7;have a9:=vx.mp a6;have d5:i∈V1:=(vJ.mp (by rw[hI];simp)).1;have d4:j∈V1:=(vJ.mp (by rw[hI];simp)).1;have ct:l∉V1:=λh'=>by have:l∈({i,j}:ZW V):=hI ▸ vJ.mpr ⟨h',b9⟩;simp[dg,df] at this
  have dU:∀(r:V),(r=i\/r=j) ->(aU.Y (d∪e) k r ↔ m.Y d k r)/\(aU.Y (d∪e) l r ↔ n.Y e l r):=by
   intro r hr
   have dh:r∈V1:=hr.elim (· ▸ d5) (· ▸ d4)
   have cs:∀(x:V),x∈V1\/x∈V2 ->(∀a b,(m.Y d a r ↔ m.Y d b r)->True) ->(aU.Y (d∪e) k r->m.Y d k r)/\(aU.Y (d∪e) l r->n.Y e l r):=λ_ _ _ =>
    ⟨λh'=>by
     have:=qZ aU d e V1 V2 (λg hg=>bx g (ba hg)) (λg hg=>de g (a9 hg))
      (m.Y d · r) (n.Y e · r)
      (λ_ _ _ _ ad=>⟨λq'=>(aR ad.symm).trans q',λq'=>(aR ad).trans q'⟩)
      (λ_ _ _ _ ad=>⟨λq'=>(aR ad.symm).trans q',λq'=>(aR ad).trans q'⟩)
      (λx hx=>by
       have cq:x=i\/x=j:=by simpa[hI] using hx
       have cT:=mt wF bG;have cS:=mt wF bz;rcases hr with rfl | rfl<;>rcases cq with rfl | rfl <;>
        first | exact VL (.refl _) (.refl _) | exact VM bG bz | exact VM cT cS)
      k r h'
     simp[bP,dh] at this;exact this.mpr (.refl _),
     λh'=>by
      have:=qZ aU d e V1 V2 (λg hg=>bx g (ba hg)) (λg hg=>de g (a9 hg))
       (m.Y d · r) (n.Y e · r)
       (λ_ _ _ _ ad=>⟨λq'=>(aR ad.symm).trans q',λq'=>(aR ad).trans q'⟩)
       (λ_ _ _ _ ad=>⟨λq'=>(aR ad.symm).trans q',λq'=>(aR ad).trans q'⟩)
       (λx hx=>by
        have cq:x=i\/x=j:=by simpa[hI] using hx
        have cT:=mt wF bG;have cS:=mt wF bz;rcases hr with rfl | rfl<;>rcases cq with rfl | rfl <;>
         first | exact VL (.refl _) (.refl _) | exact VM bG bz | exact VM cT cS)
       l r h'
      simp[ct,dh] at this;exact this.mpr (.refl _)⟩
   exact⟨⟨(cs k (wn bP) (λ_ _ _=>J4)).1,aU.J vN⟩,⟨(cs l (wm b9) (λ_ _ _=>J4)).2,aU.J vR⟩⟩
  refine⟨⟨λhr=>?_,λh'=>h'.elim
   (λ⟨a,b⟩=>(aU.J vN a).trans (aU.J vR b.symm))
   (λ⟨a,b⟩=>(aU.J vN a).trans (aU.J vR b.symm))⟩,
   λr hr=>(dU r hr).1,λr hr=>(dU r hr).2⟩
  have:=qZ aU d e V1 V2 (λg hg=>bx g (ba hg)) (λg hg=>de g (a9 hg))
   (m.Y d k ·)
   (λv=>(m.Y d k i/\n.Y e i v)\/(m.Y d k j/\n.Y e j v))
   (λ_ _ _ _ ad=>⟨λp=>p.trans (aR ad),λp=>p.trans (aR ad.symm)⟩)
   (λ_ _ _ _ ad=>⟨λp=>p.imp (λ⟨a,b⟩=>⟨a,b.trans (aR ad)⟩) (λ⟨a,b⟩=>⟨a,b.trans (aR ad)⟩),λp=>p.imp (λ⟨a,b⟩=>⟨a,b.trans (aR ad.symm)⟩) (λ⟨a,b⟩=>⟨a,b.trans (aR ad.symm)⟩)⟩)
   (λx hx=>by
    have cq:x=i\/x=j:=by simpa[hI] using hx
    rcases cq with rfl | rfl
    ·exact⟨λp=>wn ⟨p,.refl _⟩,λp=>p.elim x9 (λ⟨_,r'⟩=>(bz r'.symm).elim)⟩
    ·exact⟨λp=>wm ⟨p,.refl _⟩,λp=>p.elim (λ⟨_,r'⟩=>(bz r').elim) x9⟩)
   k l hr
  simp only[bP,ct,Z9,Ja] at this;exact(this.mp (.refl _)).imp (λ⟨a,b⟩=>⟨a,b.symm⟩) (λ⟨a,b⟩=>⟨a,b.symm⟩)
 have bo:∀d∈(aP E1),∀e∈(aP E2),∀Ax∈(aP Ex),∀Ay∈(aP Ey),∀Az∈(aP Ez),¬ m.Y d i j->¬ n.Y e i j ->
  let W:=d∪e;let AT:=(Ax∪Ay)∪Az
  (G.Y (W∪AT) i j ↔ G.Y AT k l /\((m.Y d k i/\n.Y e l j)\/(m.Y d k j/\n.Y e l i))) /\
  (∀r:V,(r=i\/r=j)->¬ G.Y (W∪AT) i j ->
   (G.Y (W∪AT) o r ↔
    (G.Y AT o k/\m.Y d k r)\/(G.Y AT o l/\n.Y e l r))):=by
  intro d a7 e a6 Ax bt Ay bs Az br bG bz W AT;have ba:=vx.mp a7;have a9:=vx.mp a6;have ce:=vx.mp bt;have cd:=vx.mp bs;have cc:=vx.mp br;have cR:∀g∈W,G.x g∈bu/\G.y g∈bu:=λg hg =>
   cQ g (ww ba a9 hg)
  have dA:∀g∈AT,G.x g∈VT/\G.y g∈VT:=λg hg =>
   dy g (ww (ww ce cd) cc hg)
  have aV:=bf d a7 e a6 bG bz;have bW:=qz G d e V1 (V2∪{o}) bg (λg hg=>bx g (ba hg))
   (λg hg=>a5 g (a9 hg)) bw bh
  have d9:¬ aU.Y W i j:=λhr=>(bW.1.mp hr).elim bG bz;have dl:i∈bu:=vD _ (vJ.mp (by rw[hI];simp)).1;have dk:j∈bu:=vD _ (vJ.mp (by rw[hI];simp)).1;have dF:o∉bu:=λhm=>(vG.mp hm).elim d0 dZ;have hs1_12:k∈bu:=vD _ bP;have hs2_12:l∈bu:=vP _ b9;have cA:G.Y (W∪AT) i j ↔ G.Y AT k l /\((m.Y d k i/\n.Y e l j)\/(m.Y d k j/\n.Y e l i)):=by
   refine⟨λhr=>?_,λ⟨dx,ep⟩=>ep.elim
    (λ⟨a,b⟩=>(G.J vN ((aV.2.1 i (wn rfl)).mpr a).symm).trans
     ((G.J vR dx).trans (G.J vN ((aV.2.2 j (wm rfl)).mpr b))))
    (λ⟨a,b⟩=>(G.J vN ((aV.2.2 i (wn rfl)).mpr b).symm).trans
     ((G.J vR dx.symm).trans (G.J vN ((aV.2.1 j (wm rfl)).mpr a))))⟩
   by_contra d3;let dR:V->Prop:=λv=>aU.Y W i v \/(G.Y AT k l/\((m.Y d k i/\aU.Y W l v)\/(n.Y e l i/\aU.Y W k v)))
   let PT:V->Prop:=λv =>
    (G.Y AT v k/\m.Y d k i)\/(G.Y AT v l/\n.Y e l i)
   have c9:∀x,(x=k\/x=l)->(dR x ↔ PT x):=λx hx=>by
    rcases hx with rfl | rfl
    ·constructor
     ·rintro(r' | ⟨ht,⟨a,_⟩ | ⟨a,_⟩⟩)
      ·exact wn ⟨.refl _,(aV.2.1 i (wn rfl)).mp r'.symm⟩
      ·exact wn ⟨.refl _,a⟩
      ·exact wm ⟨ht,a⟩
     ·rintro(⟨_,a⟩ | ⟨ht,a⟩)
      ·exact wn ((aV.2.1 i (wn rfl)).mpr a).symm
      ·exact wm ⟨ht,wm ⟨a,.refl _⟩⟩
    ·constructor
     ·rintro(r' | ⟨ht,⟨a,_⟩ | ⟨a,_⟩⟩)
      ·exact wm ⟨.refl _,(aV.2.2 i (wn rfl)).mp r'.symm⟩
      ·exact wn ⟨ht.symm,a⟩
      ·exact wm ⟨.refl _,a⟩
     ·rintro(⟨ht,a⟩ | ⟨_,a⟩)
      ·exact wm ⟨ht.symm,wn ⟨a,.refl _⟩⟩
      ·exact wn ((aV.2.2 i (wn rfl)).mpr a).symm
   have:=qZ G W AT bu VT cR dA dR PT
    (λ_ _ _ _ ad=>⟨λp=>p.imp (λr'=>r'.trans (aR ad))
     (λ⟨ht,q⟩=>⟨ht,q.imp (λ⟨a,b⟩=>⟨a,b.trans (aR ad)⟩) (λ⟨a,b⟩=>⟨a,b.trans (aR ad)⟩)⟩),
     λp=>p.imp (λr'=>r'.trans (aR ad.symm))
      (λ⟨ht,q⟩=>⟨ht,q.imp (λ⟨a,b⟩=>⟨a,b.trans (aR ad.symm)⟩) (λ⟨a,b⟩=>⟨a,b.trans (aR ad.symm)⟩)⟩)⟩)
    (λ_ _ _ _ ad=>⟨λp=>p.imp (λ⟨r',a⟩=>⟨(aR ad.symm).trans r',a⟩) (λ⟨r',a⟩=>⟨(aR ad.symm).trans r',a⟩),λp=>p.imp (λ⟨r',a⟩=>⟨(aR ad).trans r',a⟩) (λ⟨r',a⟩=>⟨(aR ad).trans r',a⟩)⟩)
    (λx hx=>c9 x (by change x∈bu∩VT at hx;rw[bZ] at hx;simpa using hx)) i j hr
   simp only[dl,dk,Z9,dR] at this;rcases this.mp (wn (.refl _)) with r' | ⟨ht,⟨a,b⟩ | ⟨a,b⟩⟩
   ·exact d9 r'
   ·exact d3 ⟨ht,wn ⟨a,(aV.2.2 j (wm rfl)).mp b⟩⟩
   ·exact d3 ⟨ht,wm ⟨(aV.2.1 j (wm rfl)).mp b,a⟩⟩
  refine⟨cA,λr bp _=>⟨λhr=>?_,λh'=>h'.elim
   (λ⟨a,b⟩=>(G.J vR a).trans (G.J vN ((aV.2.1 r bp).mpr b)))
   (λ⟨a,b⟩=>(G.J vR a).trans (G.J vN ((aV.2.2 r bp).mpr b)))⟩⟩
  exact(z5 G W AT bu VT cR dA bZ dF (bp.elim (· ▸ dl) (· ▸ dk)) hr).imp
   (λ⟨a,b⟩=>⟨a,(aV.2.1 r bp).mp b⟩) (λ⟨a,b⟩=>⟨a,(aV.2.2 r bp).mp b⟩)
 set cV:ℝ:=q ^ (-(wl V:ℤ));set c0:ℝ:=q⁻¹ ^ 2*D0;have b8:=jT G q z bQ Ex Ey Ez cD cC cB dj di cw dL dK dJ x y ze T0 D0 a1 a2 c b rfl rfl rfl rfl rfl dz rfl rfl rfl rfl;have bj:=jr G E1 E2 Ex Ey Ez cE ds dr dq dp dn dm cD cC cB d7;have bA:∀d∈(aP E1),∀e∈(aP E2),∀Ax∈(aP Ex),∀Ay∈(aP Ey),∀Az∈(aP Ez),¬ m.Y d i j->¬ n.Y e i j ->
  G.w q z ((d∪e)∪((Ax∪Ay)∪Az)) =cV*m.w q z d*n.w q z e*(cV*G.w q z ((Ax∪Ay)∪Az)) *(if aU.Y (d∪e) k l/\G.Y ((Ax∪Ay)∪Az) k l then q else 1):=by
  intro d a7 e a6 Ax bt Ay bs Az br bG bz;have ba:=vx.mp a7;have a9:=vx.mp a6;have ce:=vx.mp bt;have cd:=vx.mp bs;have cc:=vx.mp br;set W:=d∪e;set AT:=(Ax∪Ay)∪Az;have bW:=qz G d e V1 (V2∪{o}) bg (λg hg=>bx g (ba hg))
   (λg hg=>a5 g (a9 hg)) bw bh
  have d6:=qz G W AT bu VT dI
   (λg hg=>cQ g (ww ba a9 hg))
   (λg hg=>dy g (ww (ww ce cd) cc hg))
   cw bZ
  have cH:=bW.2;rw[Je (λh'=>bG h'.1),Vs] at cH;have eo:=d6.2;unfold w cV;have c8:=dH.mono (ww ba a9)
   (ww (ww ce cd) cc)
  rw[v4 c8,v4 (cE.mono ba a9),zpow_neg,zpow_natCast];have em:=JH (wl V) bQ.ne'
  have dY:=Z6 (q ^ ·) cH;rw[Jy] at dY
  have dE:=Z6 (q ^ ·) eo;rw[Jy,Jy,Jy] at dE
  have ca:q ^ G.vn (W∪AT)*(q ^ wl V) ^ 2 =q ^ m.vn d*q ^ n.vn e*q ^ G.vn AT *(if aU.Y W k l/\G.Y AT k l then q else 1):=by
   have hf:q ^ (if G.Y W k l/\G.Y AT k l then 1 else 0) =if aU.Y W k l/\G.Y AT k l then q else 1:=by
    by_cases hb:aU.Y W k l/\G.Y AT k l
    ·rw[Jf (show G.Y W k l/\G.Y AT k l from hb),Jf hb,ak]
    ·rw[Je (show ¬ (G.Y W k l/\G.Y AT k l) from hb),Je hb,ar]
   rw[hf] at dE
   calc q ^ G.vn (W∪AT)*(q ^ wl V) ^ 2
    =(q ^ G.vn (W∪AT)*q ^ wl V)*q ^ wl V:=by ring
    _=(q ^ G.vn W*q ^ G.vn AT*(if aU.Y W k l/\G.Y AT k l then q else 1))*q ^ wl V:=by rw[dE]
    _=(q ^ G.vn (d∪e)*q ^ wl V)*q ^ G.vn AT*(if aU.Y W k l/\G.Y AT k l then q else 1):=by simp only[W];ring
    _=q ^ (m.vn d+n.vn e)*q ^ G.vn AT*(if aU.Y W k l/\G.Y AT k l then q else 1):=by rw[<- Jy,cH];rfl
    _=q ^ m.vn d*q ^ n.vn e*q ^ G.vn AT*(if aU.Y W k l/\G.Y AT k l then q else 1):=by rw[Jy]
  field_simp[em];rw[show (q ^ wl V) ^ 2=q ^ wl V*q ^ wl V by ring] at ca
  linear_combination (∏ g∈d,z g)*(∏ g∈e,z g)*(∏ g∈AT,z g)*ca
 have be:∀(P1 P2:ZW E->Prop) (f:ℝ),
  f*m.Z q z P1*n.Z q z P2=∑ d∈(aP E1),∑ e∈(aP E2),if P1 d/\P2 e then f*m.w q z d*n.w q z e else 0:=λP1 P2 f=>by unfold Z;rw[vE,vE,JB,kb,vK];exact vy rfl λd _=>by rw[vK,vK];exact vy rfl λe _=>by by_cases dN:P1 d<;>by_cases dM:P2 e<;>simp[dN,dM];ring
 set aZ:=m.Z q z (λA=>¬ m.Y A k i/\¬ m.Y A k j/\¬ m.Y A i j);set N:=m.Z q z (λA=>m.Y A k i/\¬ m.Y A i j);set M:=m.Z q z (λA=>m.Y A k j/\¬ m.Y A i j);set aY:=n.Z q z (λA=>¬ n.Y A l i/\¬ n.Y A l j/\¬ n.Y A i j);set L:=n.Z q z (λA=>n.Y A l i/\¬ n.Y A i j);set C:=n.Z q z (λA=>n.Y A l j/\¬ n.Y A i j);have dw:=m.Q q z bQ eh;have dv:=n.Q q z bQ eg;have bV:N=v1*S1:=by dsimp[v1,zj,N,S1,vm];rw[Z8 dw.ne',Jp _ cO.ne']
 have bU:M=v2*S1:=by dsimp[v2,zi,M,S1,vm];rw[Z8 dw.ne',Jp _ cO.ne']
 have bT:L=w1*S2:=by dsimp[w1,zj,L,S2,vm];rw[Z8 dv.ne',Jp _ cN.ne']
 have bS:C=w2*S2:=by dsimp[w2,zi,C,S2,vm];rw[Z8 dv.ne',Jp _ cN.ne']
 have cv:aZ=(1-u)*S1:=by
  have ht:aZ+N+M=S1:=by
   unfold aZ N M S1 Z;simp_rw[vE];rw[<- vO,<-vO];exact vy rfl λA _=>by
    by_cases c':m.Y A i j
    ·simp[c']
    ·by_cases a:m.Y A k i
     ·have b':¬ m.Y A k j:=λhb=>c' (a.symm.trans hb)
      simp[c',a,b']
     ·by_cases b':m.Y A k j<;>simp[c',a,b']
  linarith [ht,bV,bU]
 have cu:aY=(1-t)*S2:=by
  have ht:aY+L+C=S2:=by
   unfold aY L C S2 Z;simp_rw[vE];rw[<- vO,<-vO];exact vy rfl λA _=>by
    by_cases c':n.Y A i j
    ·simp[c']
    ·by_cases a:n.Y A l i
     ·have b':¬ n.Y A l j:=λhb=>c' (a.symm.trans hb)
      simp[c',a,b']
     ·by_cases b':n.Y A l j<;>simp[c',a,b']
  linarith [ht,bT,bS]
 have cb:G.Z q z (λA=>¬ G.Y A i j)=cV*c0*S1*S2*(1-c*B):=by
  have cz:cV*c0*S1*S2*(1-c*B)=cV*c0 *
   (aZ*aY+N*aY+aZ*L+M*aY+aZ*C +((1-c)+c*q)*N*L+((1-c)+c*q)*M*C +(1-c)*N*C+(1-c)*M*L):=by
   rw[cv,bV,bU,cu,bT,bS];dsimp[B,h,u,t];ring
  rw[cz];unfold Z;rw[vE,bj];unfold aZ N M aY L C;simp only[mul_add,<-JB];simp_rw[be,<-vO];refine vy rfl λd a7=>vy rfl λe a6=>?_;by_cases aX:m.Y d i j
  ·have bX:=(qz G d e V1 (V2∪{o}) bg (λg hg=>bx g (vx.mp a7 hg))
    (λg hg=>a5 g (vx.mp a6 hg)) bw bh).1
   simp only[aX,al,ae,Ju,Ja,Vs];refine vU λAx _=>vU λAy _=>vU λAz _=>?_;exact Je (λhn=>hn (G.J vN (bX.mpr (wn aX))))
  by_cases aW:n.Y e i j
  ·have bX:=(qz G d e V1 (V2∪{o}) bg (λg hg=>bx g (vx.mp a7 hg))
    (λg hg=>a5 g (vx.mp a6 hg)) bw bh).1
   simp only[aW,al,Ju,Ja,Vs];refine vU λAx _=>vU λAy _=>vU λAz _=>?_;exact Je (λhn=>hn (G.J vN (bX.mpr (wm aW))))
  have aV:=(bf d a7 e a6 aX aW).1;let wT (ey:Prop) (cr:Prop):ℝ:=if cr then 0 else if ey then q else 1
  have bD:∑ Ax∈(aP Ex),∑ Ay∈(aP Ey),∑ Az∈(aP Ez),(if ¬ G.Y ((d∪e)∪((Ax∪Ay)∪Az)) i j then G.w q z ((d∪e)∪((Ax∪Ay)∪Az)) else 0) =cV*m.w q z d*n.w q z e *
   (c0*((1-c)*1+c*(if (m.Y d k i/\n.Y e l j)\/(m.Y d k j/\n.Y e l i) then 0
    else if (m.Y d k i/\n.Y e l i)\/(m.Y d k j/\n.Y e l j) then q else 1))):=by
   set S:=if (m.Y d k i/\n.Y e l j)\/(m.Y d k j/\n.Y e l i) then (0:ℝ)
    else if (m.Y d k i/\n.Y e l i)\/(m.Y d k j/\n.Y e l j) then q else 1
   have h5:=b8 1 1 1 S S;rw[show (1-a1-a2-c+2*b)*1+(a1-b)*1+(a2-b)*1+(c-b)*S+b*S =(1-c)*1+c*S by ring] at h5
   rw[<- h5,vK];refine vy rfl λAx bt=>?_;rw[vK];refine vy rfl λAy bs=>?_;rw[vK];refine vy rfl λAz br=>?_;have bY:=bR Ax bt Ay bs Az br;have cP:=(bo d a7 e a6 Ax bt Ay bs Az br aX aW).1;rw[bA d a7 e a6 Ax bt Ay bs Az br aX aW,cP,bY.1,aV];have en:((let c1:=(aQ Ax);let c2:=(aQ Ay);let c3:=(aQ Az)
    if (c1/\c2)\/(c1/\c3)\/(c2/\c3) then S
    else if c1 then (1:ℝ) else if c2 then 1 else if c3 then S else 1) =
    if (aQ Az)\/(aQ Ax)/\(aQ Ay) then S else 1):=by
    dsimp only;by_cases dN:(aQ Ax)<;>by_cases dM:(aQ Ay)<;>by_cases es:(aQ Az) <;>
     simp[dN,dM,es]
   rw[en];by_cases hc:(aQ Az)\/(aQ Ax)/\(aQ Ay)
   ·rw[Jf hc]
    by_cases bE:(m.Y d k i/\n.Y e l j)\/(m.Y d k j/\n.Y e l i)
    ·rw[Je (λhn=>hn ⟨hc,bE⟩)];simp only[S,Jf bE];ring
    ·rw[Jf (λhn=>bE hn.2)]
     by_cases c6:(m.Y d k i/\n.Y e l i)\/(m.Y d k j/\n.Y e l j)
     ·rw[Jf ⟨c6,hc⟩];simp only[S,Je bE,Jf c6];ring
     ·rw[Je (λx=>c6 x.1)];simp only[S,Je bE,Je c6];ring
   ·rw[Je hc,Jf (λhn=>hc hn.1),Je (show ¬ (_/\((aQ Az)\/(aQ Ax)/\(aQ Ay))) from λx=>hc x.2)];ring
  trans cV*m.w q z d*n.w q z e *
   (c0*((1-c)*1+c*(if (m.Y d k i/\n.Y e l j)\/(m.Y d k j/\n.Y e l i) then 0
    else if (m.Y d k i/\n.Y e l i)\/(m.Y d k j/\n.Y e l j) then q else 1)))
  ·convert bD
  by_cases a1':m.Y d k i<;>by_cases a2':m.Y d k j <;>
  by_cases b1':n.Y e l i<;>by_cases b2':n.Y e l j
  all_goals try exact(aX (a1'.symm.trans a2')).elim
  all_goals try exact(aW (b1'.symm.trans b2')).elim
  all_goals simp[a1',a2',b1',b2',aX,aW];ring
 have cJ:∀(r:V),(r=i\/r=j) ->G.Z q z (λA=>G.Y A o r/\¬ G.Y A i j) =
  cV*c0*S1*S2*(if r=i then (a1-b)*v1+(a2-b)*w1+b*R1
   else (a1-b)*v2+(a2-b)*w2+b*R2):=by
  intro r hr;have cz:cV*c0*S1*S2*(if r=i then (a1-b)*v1+(a2-b)*w1+b*R1
   else (a1-b)*v2+(a2-b)*w2+b*R2) =
   cV*c0*(if r=i then a1*N*aY+a2*aZ*L+(a1+a2-2*b+b*q)*N*L +(a1-b)*N*C+(a2-b)*M*L
    else a1*M*aY+a2*aZ*C+(a1+a2-2*b+b*q)*M*C +(a1-b)*M*L+(a2-b)*N*C):=by
   rcases hr with rfl | rfl<;>rw[cv,bV,bU,cu,bT,bS] <;>(simp only[Z9,Je bw.symm,R1,R2,u,t];ring)
  rw[cz];unfold Z;rw[vE,bj];rw[show (cV*c0*(if r=i then a1*N*aY+a2*aZ*L+(a1+a2-2*b+b*q)*N*L +(a1-b)*N*C+(a2-b)*M*L
   else a1*M*aY+a2*aZ*C+(a1+a2-2*b+b*q)*M*C +(a1-b)*M*L+(a2-b)*N*C)) =
   (if r=i then cV*c0*a1*N*aY+cV*c0*a2*aZ*L+cV*c0*(a1+a2-2*b+b*q)*N*L +cV*c0*(a1-b)*N*C+cV*c0*(a2-b)*M*L
    else cV*c0*a1*M*aY+cV*c0*a2*aZ*C+cV*c0*(a1+a2-2*b+b*q)*M*C +cV*c0*(a1-b)*M*L+cV*c0*(a2-b)*N*C) by
   by_cases ek:r=i<;>simp[ek]<;>ring]
  unfold aZ N M aY L C;simp_rw[be];have cg:∀(P:Prop) [Decidable P] (f g:ZW E->ZW E->ℝ),
   (if P then ∑ d∈(aP E1),∑ e∈(aP E2),f d e
    else ∑ d∈(aP E1),∑ e∈(aP E2),g d e) =
   ∑ d∈(aP E1),∑ e∈(aP E2),if P then f d e else g d e:=by intro P _ f g;by_cases hp:P<;>simp[hp]
  simp_rw[<- vO,cg];refine vy rfl λd a7=>vy rfl λe a6=>?_;by_cases aX:m.Y d i j
  ·have bX:=(qz G d e V1 (V2∪{o}) bg (λg hg=>bx g (vx.mp a7 hg))
    (λg hg=>a5 g (vx.mp a6 hg)) bw bh).1
   rcases hr with rfl | rfl <;>
   ·simp only[aX,al,ae,Ju,Ja,ite_self,Vs]
    exact vU λAx _=>vU λAy _=>vU λAz _=>by rw[Je (λh'=>h'.2 (G.J vN (bX.mpr (wn aX))))]
  by_cases aW:n.Y e i j
  ·have bX:=(qz G d e V1 (V2∪{o}) bg (λg hg=>bx g (vx.mp a7 hg))
    (λg hg=>a5 g (vx.mp a6 hg)) bw bh).1
   rcases hr with rfl | rfl <;>
   ·simp only[aW,al,Ju,Ja,ite_self,Vs]
    exact vU λAx _=>vU λAy _=>vU λAz _=>by rw[Je (λh'=>h'.2 (G.J vN (bX.mpr (wm aW))))]
  have aV:=(bf d a7 e a6 aX aW).1;let bO:ℝ:=if m.Y d k r then 1 else 0
  let bN:ℝ:=if n.Y e l r then 1 else 0
  let bn:ℝ:=if (m.Y d k i/\n.Y e l j)\/(m.Y d k j/\n.Y e l i) then 0
   else if m.Y d k r/\n.Y e l r then q
   else if m.Y d k r\/n.Y e l r then 1 else 0
  have h5:=b8 0 bO bN 0 bn;rw[show (1-a1-a2-c+2*b)*0+(a1-b)*bO+(a2-b)*bN+(c-b)*0+b*bn =(a1-b)*bO+(a2-b)*bN+b*bn by ring] at h5
  have bD:∑ Ax∈(aP Ex),∑ Ay∈(aP Ey),∑ Az∈(aP Ez),
   (if G.Y ((d∪e)∪((Ax∪Ay)∪Az)) o r/\¬ G.Y ((d∪e)∪((Ax∪Ay)∪Az)) i j
    then G.w q z ((d∪e)∪((Ax∪Ay)∪Az)) else 0) =
   cV*m.w q z d*n.w q z e*(c0*((a1-b)*bO+(a2-b)*bN+b*bn)):=by
   rw[<- h5,vK];refine vy rfl λAx bt=>?_;rw[vK];refine vy rfl λAy bs=>?_;rw[vK];refine vy rfl λAz br=>?_;have bY:=bR Ax bt Ay bs Az br;have cP:=bo d a7 e a6 Ax bt Ay bs Az br aX aW;rw[bA d a7 e a6 Ax bt Ay bs Az br aX aW];by_cases bk:¬ G.Y ((d∪e)∪((Ax∪Ay)∪Az)) i j
   ·rw[if_congr (and_iff_left bk) rfl rfl]
    rw[cP.2 r hr bk,bY.2.1,bY.2.2.1,aV,bY.1];rw[cP.1,bY.1] at bk;have bB:((aQ Az)\/(aQ Ax)/\(aQ Ay)) ->¬ ((m.Y d k i/\n.Y e l j)\/(m.Y d k j/\n.Y e l i)) :=λhc bE=>bk ⟨hc,bE⟩
    have cf:(m.Y d k r\/n.Y e l r) ->
     (((m.Y d k i/\n.Y e l i)\/(m.Y d k j/\n.Y e l j)) ↔
      (m.Y d k r/\n.Y e l r)):=λbC=>by
     rcases hr with hr | hr<;>subst r
     ·constructor
      ·rintro(⟨a,b⟩ | ⟨a,b⟩)
       ·exact⟨a,b⟩
       ·exact bC.elim (λh1=>(aX (h1.symm.trans a)).elim) (λh2=>(aW (h2.symm.trans b)).elim)
      ·exact wn
     ·constructor
      ·rintro(⟨a,b⟩ | ⟨a,b⟩)
       ·exact bC.elim (λh1=>(aX (a.symm.trans h1)).elim) (λh2=>(aW (b.symm.trans h2)).elim)
       ·exact⟨a,b⟩
      ·exact wm
    have a3:((aQ Az)\/(aQ Ax)/\(aQ Ay)) ->
     (if m.Y d k r\/n.Y e l r then
      cV*m.w q z d*n.w q z e*(cV*G.w q z ((Ax∪Ay)∪Az)) *(if (m.Y d k i/\n.Y e l i)\/(m.Y d k j/\n.Y e l j) then q else 1)
      else 0) =
     cV*m.w q z d*n.w q z e*(bn*(cV*G.w q z ((Ax∪Ay)∪Az))):=λhc=>by
     by_cases bC:m.Y d k r\/n.Y e l r
     ·rw[Jf bC,if_congr (cf bC) rfl rfl]
      dsimp only[bn];rw[Je (bB hc)];by_cases bF:m.Y d k r/\n.Y e l r
      ·rw[Jf bF,Jf bF];ring
      ·rw[Je bF,Je bF,Jf bC];ring
     ·rw[Je bC];dsimp only[bn]
      rw[Je (bB hc),Je (λh'=>bC (wn h'.1)),Je bC];ring
    dsimp only;by_cases b1:(aQ Ax)<;>by_cases b2:(aQ Ay)<;>by_cases b3:(aQ Az)
    ·simp only[b1,b2,b3,Jg,Jt,Jv,Z9]
     exact a3 (wn b3)
    ·simp only[b1,b2,b3,Jg,Jt,Ju,Jv,Jw,Z9,Ja]
     exact a3 (wm ⟨b1,b2⟩)
    ·simp only[b1,b2,b3,Jg,Jt,Ju,Jv,Jw,Z9,Ja]
     exact a3 (wn b3)
    ·simp only[b1,b2,b3,bO,Jg,Ju,ae,Jw,Z9,Ja]
     by_cases k1:m.Y d k r<;>(simp only[k1,Z9,Ja];ring)
    ·simp only[b1,b2,b3,Jg,Jt,Jv,Jw,Z9,Ja]
     exact a3 (wn b3)
    ·simp only[b1,b2,b3,bN,Jt,Jg,Ju,ae,Jw,false_or,Z9,Ja]
     by_cases k2:n.Y e l r<;>(simp only[k2,Z9,Ja];ring)
    ·simp[b1,b2,b3]
    ·simp[b1,b2,b3]
   ·push Not at bk;rw[Je (λh'=>h'.2 bk)]
    rw[cP.1,bY.1] at bk;rcases bk with⟨hc,bE⟩;have dT:bn=0:=Jf bE;dsimp only;by_cases b1:(aQ Ax)<;>by_cases b2:(aQ Ay)<;>by_cases b3:(aQ Az) <;>
     simp[b1,b2,b3,dT] at hc ⊢
  trans cV*m.w q z d*n.w q z e*(c0*((a1-b)*bO+(a2-b)*bN+b*bn))
  ·convert bD
  have R:∀{P Q:Prop} {dP:Decidable P} {dQ:Decidable Q} (u v:ℝ),u=v->(P ↔ Q)->@ite ℝ P dP u 0=@ite ℝ Q dQ v 0:=by
   intro P Q dP dQ u v ei hp;subst ei;by_cases hP:P
   ·rw[Jf hP,Jf (hp.mp hP)]
   ·rw[Je hP,Je (mt hp.mpr hP)]
  have cI:∀{a1' a2' a3' a4' a5' b1' b2' b3' b4' b5':ℝ},a1'=b1'->a2'=b2'->a3'=b3'->a4'=b4'->a5'=b5' ->(((a1'+a2')+a3')+a4')+a5'=(((b1'+b2')+b3')+b4')+b5':=by rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl;rfl
  rcases hr with bq | bq
  ·rw[Jf bq];dsimp only[bO,bN,bn];rw[bq]
   refine(jI cV c0 a1 a2 b q (m.w q z d) (n.w q z e)
    (m.Y d k i) (m.Y d k j) (n.Y e l i) (n.Y e l j)
    (λ⟨p1,p2⟩=>aX (p1.symm.trans p2)) (λ⟨p1,p2⟩=>aW (p1.symm.trans p2))).trans ?_
   exact cI
    (R _ _ rfl ⟨λ⟨p,q',r'⟩=>⟨⟨p,aX⟩,q',r',aW⟩,λ⟨⟨p,_⟩,q',r',_⟩=>⟨p,q',r'⟩⟩)
    (R _ _ rfl ⟨λ⟨⟨p,q'⟩,r'⟩=>⟨⟨p,q',aX⟩,r',aW⟩,λ⟨⟨p,q',_⟩,r',_⟩=>⟨⟨p,q'⟩,r'⟩⟩)
    (R _ _ (by ring) ⟨λ⟨p,q'⟩=>⟨⟨p,aX⟩,q',aW⟩,λ⟨⟨p,_⟩,q',_⟩=>⟨p,q'⟩⟩)
    (R _ _ rfl ⟨λ⟨p,q'⟩=>⟨⟨p,aX⟩,q',aW⟩,λ⟨⟨p,_⟩,q',_⟩=>⟨p,q'⟩⟩)
    (R _ _ rfl ⟨λ⟨p,q'⟩=>⟨⟨p,aX⟩,q',aW⟩,λ⟨⟨p,_⟩,q',_⟩=>⟨p,q'⟩⟩)
  ·rw[Je (by rw[bq];exact bw.symm)];dsimp only[bO,bN,bn];rw[bq]
   have ej:((m.Y d k i/\n.Y e l j)\/(m.Y d k j/\n.Y e l i)) ↔
    ((m.Y d k j/\n.Y e l i)\/(m.Y d k i/\n.Y e l j)):=Vk
   rw[if_congr ej rfl rfl];refine(jI cV c0 a1 a2 b q (m.w q z d) (n.w q z e)
    (m.Y d k j) (m.Y d k i) (n.Y e l j) (n.Y e l i)
    (λ⟨p1,p2⟩=>aX (p2.symm.trans p1)) (λ⟨p1,p2⟩=>aW (p2.symm.trans p1))).trans ?_
   exact cI
    (R _ _ rfl ⟨λ⟨p,q',r'⟩=>⟨⟨p,aX⟩,r',q',aW⟩,λ⟨⟨p,_⟩,q',r',_⟩=>⟨p,r',q'⟩⟩)
    (R _ _ rfl ⟨λ⟨⟨p,q'⟩,r'⟩=>⟨⟨q',p,aX⟩,r',aW⟩,λ⟨⟨p,q',_⟩,r',_⟩=>⟨⟨q',p⟩,r'⟩⟩)
    (R _ _ (by ring) ⟨λ⟨p,q'⟩=>⟨⟨p,aX⟩,q',aW⟩,λ⟨⟨p,_⟩,q',_⟩=>⟨p,q'⟩⟩)
    (R _ _ rfl ⟨λ⟨p,q'⟩=>⟨⟨p,aX⟩,q',aW⟩,λ⟨⟨p,_⟩,q',_⟩=>⟨p,q'⟩⟩)
    (R _ _ rfl ⟨λ⟨p,q'⟩=>⟨⟨p,aX⟩,q',aW⟩,λ⟨⟨p,_⟩,q',_⟩=>⟨p,q'⟩⟩)
 have cM:=cJ i (wn rfl);simp only[Z9] at cM;have cK:=cJ j (wm rfl);simp only[Je bw.symm] at cK;have du:=G.Q q z bQ dD;have cF:cV*c0*S1*S2≠0 :=VJ (VJ (VJ (VK _ bQ.ne') (VJ (JH 2 (VI bQ.ne')) dz.ne')) cO.ne') cN.ne'
 refine⟨?_,?_⟩
 · · change G.Z q z (λA=>G.Y A o i/\¬ G.Y A i j)/G.vl q z /(G.Z q z (λA=>¬ G.Y A i j)/G.vl q z)=_
     rw[Z8 du.ne',cM,cb,Jn _ _ cF]
 · · change G.Z q z (λA=>G.Y A o j/\¬ G.Y A i j)/G.vl q z /(G.Z q z (λA=>¬ G.Y A i j)/G.vl q z)=_
     rw[Z8 du.ne',cK,cb,Jn _ _ cF]
lemma jW (G:vk V E) (q:ℝ) (z:E->ℝ)
 (bh:0<q) (dR:q<1) (hz:∀g∈G.O,0<z g)
 (E1 E2 Ex Ey Ez:ZW E)
 (bX:Disjoint E1 E2) (cF:Disjoint E1 Ex) (cE:Disjoint E1 Ey) (cD:Disjoint E1 Ez)
 (cC:Disjoint E2 Ex) (cB:Disjoint E2 Ey) (cA:Disjoint E2 Ez)
 (bW:Disjoint Ex Ey) (bV:Disjoint Ex Ez) (bU:Disjoint Ey Ez)
 (dv:(E1∪E2)∪((Ex∪Ey)∪Ez)=G.O)
 (cp:(aQ Ex)) (cn:(aQ Ey)) (cm:(aQ Ez))
 (V1 V2:ZW V) {i j k e o:V}
 (l:i≠j) (dk:k≠i) (bg:k≠j) (bN:e≠i) (a7:e≠j)
 (cR:o∉V1) (dn:o∉V2) (dV:V1∪V2=Finset.univ.erase o)
 (hI:V1∩V2={i,j})
 (bz:k∈V1) (bx:e∈V2)
 (bu:∀g∈E1,G.x g∈V1/\G.y g∈V1)
 (bt:∀g∈E2,G.x g∈V2/\G.y g∈V2)
 (dc:∀g∈Ex,(G.x g=o/\G.y g=k)\/(G.x g=k/\G.y g=o))
 (db:∀g∈Ey,(G.x g=o/\G.y g=e)\/(G.x g=e/\G.y g=o))
 (da:∀g∈Ez,(G.x g=k/\G.y g=e)\/(G.x g=e/\G.y g=k)) :
 let x:=(∏ g∈Ex,(1+z g))-1;let y:=(∏ g∈Ey,(1+z g))-1;let ze:=(∏ g∈Ez,(1+z g))-1
 let T0:=x*y+ze*(x+y)+x*y*ze;let D0:=q ^ 2+q*(x+y+ze)+T0
 let a1:=(T0+q*x)/D0;let a2:=(T0+q*y)/D0;let c:=(T0+q*ze)/D0;let b:=T0/D0
 let G1:vk V E:=⟨E1,G.x,G.y⟩;let G2:vk V E:=⟨E2,G.x,G.y⟩
 let m:=mG G1 q z i j k l;let n:=mG G2 q z i j e l;let h:=1-q;let C:=m+n-(1+h)*m*n;mG G q z i j o l=((a1-b)*m+(a2-b)*n+b*C)/(1-c*h*m*n):=by
 classical
 let x:=(∏ g∈Ex,(1+z g))-1;let y:=(∏ g∈Ey,(1+z g))-1;let ze:=(∏ g∈Ez,(1+z g))-1
 let T0:=x*y+ze*(x+y)+x*y*ze;let D0:=q ^ 2+q*(x+y+ze)+T0
 let a1:=(T0+q*x)/D0;let a2:=(T0+q*y)/D0;let c:=(T0+q*ze)/D0;let b:=T0/D0
 let G1:vk V E:=⟨E1,G.x,G.y⟩;let G2:vk V E:=⟨E2,G.x,G.y⟩
 let d4:=E1∪E2;let ET:=(Ex∪Ey)∪Ez;let ct:ZW V:=V1∪V2;let VT:ZW V:={o,k,e}
 let dB:vk V E:=⟨d4,G.x,G.y⟩;rcases jE G q z bh dR hz E1 E2 Ex Ey Ez bX cF cE cD cC cB cA bW bV bU dv cp cn cm V1 V2 l dk bg bN a7 cR dn dV hI bz bx bu bt dc db da with
  ⟨hz_nn,bO,bQ,bP,ck,bj,hx,hy,hze,hT0p,cJ,ha1p,ha2p,hbp,hη1,hξ1,cX,c6,hI_VT,bd,b5,dK,dJ,hS1p,hS2p,c5,hV1_I,hE2_V2o⟩
 set h:=1-q;set m:=mG G1 q z i j k l;set n:=mG G2 q z i j e l;set C:=m+n-(1+h)*m*n;set a4:=(G1.I G1.O i j l).vl q z;set a3:=(G2.I G2.O i j l).vl q z;have bZ:=(G1.I G1.O i j l).Q q z bh dK;have bY:=(G2.I G2.O i j l).Q q z bh dJ;have bl:=z0 G Ex Ey Ez bQ bP bO dc db da;set cV:ℝ:=q ^ (-(wl V:ℤ));set c0:ℝ:=q⁻¹ ^ 2*D0;have bw:=jT G q z bh Ex Ey Ez bW bV bU bQ bP bO dc db da x y ze T0 D0 a1 a2 c b rfl rfl rfl rfl rfl cJ rfl rfl rfl rfl;have aV:=jr G E1 E2 Ex Ey Ez bX cF cE cD cC cB cA bW bV bU dv;let d:=qa i j l
 let K:=G.I G.O i j l
 let B:=G1.I G1.O i j l
 let u:=G2.I G2.O i j l
 let bq:=dB.I dB.O i j l;set W:ℝ:=q ^ (-(wl {v:V // v≠j}:ℤ))
 have aW:K.vl q z=W*c0*a4*a3*(1-c*h*m*n) /\K.Z q z (λA=>K.Y A (d o) (d i))=W*c0*a4*a3*((a1-b)*m+(a2-b)*n+b*C):=by
  let W1:=V1.image d;let W2:=V2.image d
  let bv:=ct.image d;let WT:=VT.image d
  have cZ:W1∪(W2∪{d o})=wq:=by
   rw[show W1∪(W2∪{d o})=(V1∪(V2∪{o})).image d by simp[W1,W2,kx],c5]
   ext p;simpa[vH] using qd i j l p
  have bR:o∉ct:=λhm=>(vG.mp hm).elim cR dn;have cg:k∈ct:=vD _ bz;have cf:e∈ct:=vP _ bx;have a9:W1∩(W2∪{d o})={d i}:=by
   ext p;simp only[W1,W2,vJ,vG,vH,vW];constructor
   ·rintro⟨⟨x1,ce,rfl⟩,⟨x2,bG,aU⟩ | aU⟩
    ·rcases (qb i j l x2 x1).mp aU with rfl | ⟨_,S⟩ | ⟨_,S⟩
     ·have:=hI ▸ vJ.mpr ⟨ce,bG⟩
      simp only[vX,vW] at this;rcases this with rfl | rfl<;>simp[d,qa]
     ·simp[d,S,qa]
     ·simp[d,S,qa]
    ·rcases (qb i j l o x1).mp aU.symm with rfl | ⟨S,_⟩ | ⟨S,_⟩
     ·exact(cR ce).elim
     ·exact(ck S).elim
     ·exact(bj S).elim
   ·rintro rfl;exact⟨⟨i,(vJ.mp (by rw[hI];simp)).1,rfl⟩,wn ⟨i,(vJ.mp (by rw[hI];simp)).2,rfl⟩⟩
  have du:bv∪WT=wq:=by
   rw[<- kx,c6];ext p;simpa[vH] using qd i j l p
  have a8φ:∀x y:V,x≠j->y≠j->x≠y->d x≠d y:=λx y hx hy dL aU=>by
   rcases (qb i j l x y).mp aU with h' | ⟨_,h'⟩ | ⟨h',_⟩
   ·exact dL h'
   ·exact hy h'
   ·exact hx h'
  have cH:bv∩WT={d k,d e}:=by
   ext p;simp only[bv,WT,vJ,vH,vX,vW];constructor
   ·rintro⟨⟨x1,ce,rfl⟩,⟨x2,bG,aU⟩⟩
    have cK:x2=o\/x2=k\/x2=e:=by simpa[VT] using bG
    rcases cK with bG | bG | bG<;>subst x2
    ·exfalso;rcases (qb i j l o x1).mp aU with h0 | ⟨S,_⟩ | ⟨S,_⟩
     ·exact bR (h0 ▸ ce)
     ·exact ck S
     ·exact bj S
    ·exact wn aU.symm
    ·exact wm aU.symm
   ·rintro(rfl | rfl)
    ·exact⟨⟨k,cg,rfl⟩,⟨k,by simp[VT],rfl⟩⟩
    ·exact⟨⟨e,cf,rfl⟩,⟨e,by simp[VT],rfl⟩⟩
  have hφs12:d k≠d e:=a8φ k e bg a7 bO;have hφos1:d o≠d k:=a8φ o k bj bg bQ;have hφos2:d o≠d e:=a8φ o e bj a7 bP;have hφoi:d o≠d i:=a8φ o i bj l ck;have hφon12:d o∉bv:=λhm=>by
   rcases vH.mp hm with⟨x,hx,aU⟩;rcases (qb i j l x o).mp aU with rfl | ⟨_,h'⟩ | ⟨_,h'⟩
   ·exact bR hx
   ·exact bj h'
   ·exact ck h'
  have cI:∀Ax∈(aP Ex),∀Ay∈(aP Ey),∀Az∈(aP Ez),
   let R:=(Ax∪Ay)∪Az
   (K.Y R (d k) (d e) ↔ G.Y R k e) /\
   (K.Y R (d o) (d k) ↔ G.Y R o k) /\
   (K.Y R (d o) (d e) ↔ G.Y R o e) /\
   K.vn R+1=G.vn R:=by
   intro Ax aZ Ay aY Az aX R;have dy:R∈(aP ET):=vx.mpr λg P=>by
    simp only[R,ET,vG] at P ⊢;rcases P with (h' | h') | h'
    ·exact wn (wn (vx.mp aZ h'))
    ·exact wn (wm (vx.mp aY h'))
    ·exact wm (vx.mp aX h')
   have hφinj:∀x∈VT,∀y∈VT,d x=d y->x=y:=λx hx y hy aU=>by
    by_contra dS;exact a8φ x y (λh'=>by
     subst h';simp[VT,bj.symm,bg.symm,a7.symm] at hx)
     (λh'=>by subst h';simp[VT,bj.symm,bg.symm,a7.symm] at hy) dS aU
   have cO:=qJ G K ET VT d b5 (λ_ _=>⟨rfl,rfl⟩) hφinj R dy;have bk:wl {v:V // v≠j}+1=wl V:=by
    simpa[wC] using wX (xk (wN.mpr ⟨j⟩))
   exact⟨cO.2 k (by simp[VT]) e (by simp[VT]),cO.2 o (by simp[VT]) k (by simp[VT]),cO.2 o (by simp[VT]) e (by simp[VT]),by omega⟩
  have b4:∀t∈(aP E1),∀r∈(aP E2),∀Ax∈(aP Ex),∀Ay∈(aP Ey),∀Az∈(aP Ez),
   K.w q z ((t∪r)∪((Ax∪Ay)∪Az)) =W*B.w q z t*u.w q z r*(cV*G.w q z ((Ax∪Ay)∪Az)) *(if (B.Y t (d k) (d i)/\u.Y r (d e) (d i))/\G.Y ((Ax∪Ay)∪Az) k e then q else 1):=by
   intro t bJ r bI Ax aZ Ay aY Az aX;have N:=vx.mp bJ;have M:=vx.mp bI;have bD:=vx.mp aZ;have bC:=vx.mp aY;have bB:=vx.mp aX;set ba:=t∪r;set R:=(Ax∪Ay)∪Az;have dt:=zr K t r W1 (W2∪{d o}) cZ
    (λg P=>⟨vB _ (bu g (N P)).1,vB _ (bu g (N P)).2⟩)
    (λg P=>⟨vD _ (vB _ (bt g (M P)).1),vD _ (vB _ (bt g (M P)).2)⟩) (d i) a9
   have bn:∀g∈R,G.x g∈VT/\G.y g∈VT:=λg P =>
    b5 g (ww (ww bD bC) bB P)
   have ds:=qz K ba R bv WT du
    (λg P=>⟨vB _ (bd g (ww N M P)).1,vB _ (bd g (ww N M P)).2⟩)
    (λg P=>⟨vB _ (bn g P).1,vB _ (bn g P).2⟩)
    hφs12 cH
   have bm:=cI Ax aZ Ay aY Az aX;have bA:bq.Y ba (d k) (d e) ↔ B.Y t (d k) (d i)/\u.Y r (d e) (d i):=by
    constructor
    ·intro hr
     have bT:d i∈W1:=vB _ (vJ.mp (by rw[hI];simp)).1;have cP:d k∈W1:=vB _ bz;have bb:d e∉W1:=λhm=>by
      have:d e∈W1∩(W2∪{d o}):=vJ.mpr ⟨hm,vD _ (vB d bx)⟩
      rw[a9,vW] at this;exact a8φ e i a7 l bN this
     exact(jd bq t r W1 (W2∪{d o}) (d i)
      (λg P=>⟨vB _ (bu g (N P)).1,vB _ (bu g (N P)).2⟩)
      (λg P=>⟨vD _ (vB _ (bt g (M P)).1),vD _ (vB _ (bt g (M P)).2)⟩)
      a9 bT hr).1 cP bb
    ·rintro⟨a,b⟩;exact(bq.J vN a).trans (bq.J vR b.symm)
   unfold w W cV;have cl:=cX.mono (ww N M)
    (ww (ww bD bC) bB)
   rw[v4 cl,v4 (bX.mono N M),zpow_neg,zpow_natCast,zpow_neg,zpow_natCast];have bk:wl {v:V // v≠j}+1=wl V:=by
    simpa[wC] using wX (xk (wN.mpr ⟨j⟩))
   have dp:=JH (wl {v:V // v≠j}) bh.ne';have dq:=JH (wl V) bh.ne'
   have cz:=Z6 (q ^ ·) dt;rw[Jy,Jy] at cz
   have cw:=Z6 (q ^ ·) bm.2.2.2;rw[Jy,ak] at cw
   have dm:=Z6 (q ^ ·) bk;rw[Jy,ak] at dm
   have cQ:=Z6 (q ^ ·) ds.2;rw[Jy,Jy,Jy] at cQ
   have ch:q ^ K.vn (ba∪R)*(q ^ wl {v:V // v≠j}*q ^ wl V) =q ^ B.vn t*q ^ u.vn r*q ^ G.vn R *(if (B.Y t (d k) (d i)/\u.Y r (d e) (d i))/\G.Y R k e then q else 1):=by
    have hf:q ^ (if K.Y ba (d k) (d e)/\K.Y R (d k) (d e) then 1 else 0) =if (B.Y t (d k) (d i)/\u.Y r (d e) (d i))/\G.Y R k e then q else 1:=by
     by_cases hb:(B.Y t (d k) (d i)/\u.Y r (d e) (d i))/\G.Y R k e
     ·rw[Jf (show K.Y ba (d k) (d e)/\K.Y R (d k) (d e) from (JI bA bm.1).mpr hb),Jf hb,ak]
     ·rw[Je (show ¬ (K.Y ba (d k) (d e)/\K.Y R (d k) (d e)) from mt (JI bA bm.1).mp hb),Je hb,ar]
    rw[hf] at cQ
    calc q ^ K.vn (ba∪R)*(q ^ wl {v:V // v≠j}*q ^ wl V)
     =(q ^ K.vn (ba∪R)*q ^ wl {v:V // v≠j})*q ^ wl V:=by ring
     _=(q ^ K.vn ba*q ^ K.vn R*(if (B.Y t (d k) (d i)/\u.Y r (d e) (d i))/\G.Y R k e then q else 1))*(q ^ wl {v:V // v≠j}*q):=by rw[cQ,<-dm]
     _=(q ^ K.vn (t∪r)*q ^ wl {v:V // v≠j})*(q ^ K.vn R*q)*(if (B.Y t (d k) (d i)/\u.Y r (d e) (d i))/\G.Y R k e then q else 1):=by simp only[ba];ring
     _=q ^ B.vn t*q ^ u.vn r*q ^ G.vn R*(if (B.Y t (d k) (d i)/\u.Y r (d e) (d i))/\G.Y R k e then q else 1):=by rw[cz,cw];rfl
   field_simp[dp,dq];linear_combination (∏ g∈t,z g)*(∏ g∈r,z g)*(∏ g∈R,z g)*ch
  set N1:=B.Z q z (λA=>B.Y A (d k) (d i));set N2:=u.Z q z (λA=>u.Y A (d e) (d i));have dx:N1=m*a4:=by dsimp[m,mG,N1,a4,vm];rw[Jp _ bZ.ne']
  have dw:N2=n*a3:=by dsimp[n,mG,N2,a3,vm];rw[Jp _ bY.ne']
  have L:∀(P1 P2:ZW E->Prop) (f:ℝ),
   f*B.Z q z P1*u.Z q z P2=∑ t∈(aP E1),∑ r∈(aP E2),if P1 t/\P2 r then f*B.w q z t*u.w q z r else 0:=λP1 P2 f=>by unfold Z;rw[vE,vE,JB,kb,vK];exact vy rfl λt _=>by rw[vK,vK];exact vy rfl λr _=>by by_cases S:P1 t<;>by_cases dd:P2 r<;>simp[S,dd];ring
  constructor
  ·have bS:W*c0*a4*a3*(1-c*h*m*n) =W*c0*(a4*a3-c*h*N1*N2):=by rw[dx,dw];ring
   rw[bS];unfold vl Z;rw[vT];change ∑ A∈(aP G.O),K.w q z A=_;rw[aV];unfold a4 a3 vl N1 N2;have cN:=L (λ_=>True) (λ_=>True) (W*c0);have cM:=L (λA=>B.Y A (d k) (d i)) (λA=>u.Y A (d e) (d i)) (W*c0*c*h);rw[show W*c0*(B.Z q z (λ_=>True)*u.Z q z (λ_=>True) -
    c*h*B.Z q z (λA=>B.Y A (d k) (d i))*u.Z q z (λA=>u.Y A (d e) (d i))) =
    W*c0*B.Z q z (λ_=>True)*u.Z q z (λ_=>True) -
    W*c0*c*h*B.Z q z (λA=>B.Y A (d k) (d i))*u.Z q z (λA=>u.Y A (d e) (d i)) by ring,
    cN,cM]
   simp_rw[<- kq];refine vy rfl λt bJ=>vy rfl λr bI=>?_;set a6:ℝ:=if B.Y t (d k) (d i)/\u.Y r (d e) (d i) then q else 1;have h5:=bw 1 1 1 a6 a6;rw[show (1-a1-a2-c+2*b)*1+(a1-b)*1+(a2-b)*1+(c-b)*a6+b*a6 =(1-c)+c*a6 by ring] at h5
   have cT:∑ Ax∈(aP Ex),∑ Ay∈(aP Ey),∑ Az∈(aP Ez),K.w q z ((t∪r)∪((Ax∪Ay)∪Az)) =W*B.w q z t*u.w q z r*(c0*((1-c)+c*a6)):=by
    rw[<- h5,vK];refine vy rfl λAx aZ=>?_;rw[vK];refine vy rfl λAy aY=>?_;rw[vK];refine vy rfl λAz aX=>?_;rw[b4 t bJ r bI Ax aZ Ay aY Az aX,(bl Ax aZ Ay aY Az aX).1];have dU:((let c1:=(aQ Ax);let c2:=(aQ Ay);let c3:=(aQ Az)
     if (c1/\c2)\/(c1/\c3)\/(c2/\c3) then a6
     else if c1 then (1:ℝ) else if c2 then 1 else if c3 then a6 else 1) =
     if (aQ Az)\/(aQ Ax)/\(aQ Ay) then a6 else 1):=by
     dsimp only;by_cases S:(aQ Ax)<;>by_cases dd:(aQ Ay)<;>by_cases dX:(aQ Az) <;>
      simp[S,dd,dX]
    rw[dU];by_cases hc:(aQ Az)\/(aQ Ax)/\(aQ Ay) <;>
    by_cases hk:B.Y t (d k) (d i)/\u.Y r (d e) (d i) <;>
    (simp only[hc,hk,a6,Jt,Ju,Z9,Ja];try ring)
   rw[cT];by_cases hk:B.Y t (d k) (d i)/\u.Y r (d e) (d i) <;>
    simp[a6,hk,h]<;>ring
  ·have bS:W*c0*a4*a3*((a1-b)*m+(a2-b)*n+b*C) =W*c0*(a1*N1*a3+a2*a4*N2-b*(1+h)*N1*N2):=by rw[dx,dw];dsimp[C];ring
   rw[bS];unfold Z;rw[vE];change ∑ A∈(aP G.O),_=_;rw[aV];have cN:=L (λA=>B.Y A (d k) (d i)) (λ_=>True) (W*c0*a1);have cM:=L (λ_=>True) (λA=>u.Y A (d e) (d i)) (W*c0*a2);have dM:=L (λA=>B.Y A (d k) (d i)) (λA=>u.Y A (d e) (d i)) (W*c0*b*(1+h));rw[show W*c0*(a1*N1*a3+a2*a4*N2-b*(1+h)*N1*N2) =W*c0*a1*N1*a3+W*c0*a2*a4*N2-W*c0*b*(1+h)*N1*N2 by ring]
   change _=(W*c0*a1)*B.Z q z _*u.Z q z (λ_=>True) +(W*c0*a2)*B.Z q z (λ_=>True)*u.Z q z _ -
    (W*c0*b*(1+h))*B.Z q z _*u.Z q z _
   rw[cN,cM,dM];simp_rw[<- vO,<-kq];refine vy rfl λt bJ=>vy rfl λr bI=>?_;let bF:ℝ:=if B.Y t (d k) (d i) then 1 else 0
   let bE:ℝ:=if u.Y r (d e) (d i) then 1 else 0
   let bs:ℝ:=if B.Y t (d k) (d i)/\u.Y r (d e) (d i) then q
    else if B.Y t (d k) (d i)\/u.Y r (d e) (d i) then 1 else 0
   have h5:=bw 0 bF bE 0 bs;rw[show (1-a1-a2-c+2*b)*0+(a1-b)*bF+(a2-b)*bE+(c-b)*0+b*bs =(a1-b)*bF+(a2-b)*bE+b*bs by ring] at h5
   have cT:∑ Ax∈(aP Ex),∑ Ay∈(aP Ey),∑ Az∈(aP Ez),
    (if K.Y ((t∪r)∪((Ax∪Ay)∪Az)) (d o) (d i)
     then K.w q z ((t∪r)∪((Ax∪Ay)∪Az)) else 0) =
    W*B.w q z t*u.w q z r*(c0*((a1-b)*bF+(a2-b)*bE+b*bs)):=by
    rw[<- h5,vK];refine vy rfl λAx aZ=>?_;rw[vK];refine vy rfl λAy aY=>?_;rw[vK];refine vy rfl λAz aX=>?_;have c7:=bl Ax aZ Ay aY Az aX;have bm:=cI Ax aZ Ay aY Az aX;have N:=vx.mp bJ;have M:=vx.mp bI;have bD:=vx.mp aZ;have bC:=vx.mp aY;have bB:=vx.mp aX;have c8:K.Y ((t∪r)∪((Ax∪Ay)∪Az)) (d o) (d i) ↔
     (G.Y ((Ax∪Ay)∪Az) o k/\B.Y t (d k) (d i)) \/
     (G.Y ((Ax∪Ay)∪Az) o e/\u.Y r (d e) (d i)):=by
     constructor
     ·intro hr
      have bn:∀g∈(Ax∪Ay)∪Az,G.x g∈VT/\G.y g∈VT:=λg P =>
       b5 g (ww (ww bD bC) bB P)
      have hφiW12:d i∈bv:=vB _ (vD _ (vJ.mp (by rw[hI];simp)).1);have dr:=z5 K (t∪r) ((Ax∪Ay)∪Az) bv WT
       (λg P=>⟨vB _ (bd g (ww N M P)).1,vB _ (bd g (ww N M P)).2⟩)
       (λg P=>⟨vB _ (bn g P).1,vB _ (bn g P).2⟩)
       cH hφon12 hφiW12 hr
      have dj:d k∈W1:=vB _ bz;have bb:d e∉W1:=λhm=>by
       have:d e∈W1∩(W2∪{d o}):=vJ.mpr ⟨hm,vD _ (vB d bx)⟩
       rw[a9,vW] at this;exact a8φ e i a7 l bN this
      have bT:d i∈W1:=vB _ (vJ.mp (by rw[hI];simp)).1;have di:=λ{a b} (dN:bq.Y (t∪r) a b)=>jd bq t r W1 (W2∪{d o}) (d i)
       (λg P=>⟨vB _ (bu g (N P)).1,vB _ (bu g (N P)).2⟩)
       (λg P=>⟨vD _ (vB _ (bt g (M P)).1),vD _ (vB _ (bt g (M P)).2)⟩)
       a9 bT dN
      exact dr.imp (λ⟨a,b⟩=>⟨bm.2.1.mp a,(di b).2.1 dj rfl⟩)
       (λ⟨a,b⟩=>⟨bm.2.2.1.mp a,(di b).2.2 bb rfl⟩)
     ·rintro(⟨a,b⟩ | ⟨a,b⟩)
      ·exact(K.J vR (bm.2.1.mpr a)).trans
        (K.J vN (bq.J vN b))
      ·exact(K.J vR (bm.2.2.1.mpr a)).trans
        (K.J vN (bq.J vR b))
    rw[c8,b4 t bJ r bI Ax aZ Ay aY Az aX,c7.1,c7.2.1,c7.2.2.1];have bc:((aQ Az)\/(aQ Ax)/\(aQ Ay)) ->
     (if (True/\B.Y t (d k) (d i))\/(True/\u.Y r (d e) (d i)) then
      W*B.w q z t*u.w q z r*(cV*G.w q z ((Ax∪Ay)∪Az)) *(if (B.Y t (d k) (d i)/\u.Y r (d e) (d i))/\True then q else 1)
      else 0) =
     W*B.w q z t*u.w q z r*(bs*(cV*G.w q z ((Ax∪Ay)∪Az))):=λ_=>by simp only[Jg,Jt];by_cases k1:B.Y t (d k) (d i)<;>by_cases k2:u.Y r (d e) (d i) <;>(simp only[k1,k2,bs,J3,Ju,ae,ay,Jw,Jv,Z9,Ja];ring)
    dsimp only;by_cases b1:(aQ Ax)<;>by_cases b2:(aQ Ay)<;>by_cases b3:(aQ Az)
    ·simp only[b1,b2,b3,Jg,Jt,Jv,Z9]
     exact by simpa only [Jg,Jt] using bc (wn b3)
    ·simp only[b1,b2,b3,Jg,Jt,Ju,Jv,Jw,Z9,Ja]
     exact by simpa only [Jg,Jt] using bc (wm ⟨b1,b2⟩)
    ·simp only[b1,b2,b3,Jg,Jt,Ju,Jv,Jw,Z9,Ja]
     exact by simpa only [Jg,Jt] using bc (wn b3)
    ·simp only[b1,b2,b3,bF,Jg,Ju,ae,Jw,Z9,Ja]
     by_cases k1:B.Y t (d k) (d i)<;>(simp only[k1,Z9,Ja];ring)
    ·simp only[b1,b2,b3,Jg,Jt,Jv,Jw,Z9,Ja]
     exact by simpa only [Jg,Jt] using bc (wn b3)
    ·simp only[b1,b2,b3,bE,Jg,Jt,Ju,ae,Jw,false_or,Z9,Ja]
     by_cases k2:u.Y r (d e) (d i)<;>(simp only[k2,Z9,Ja];ring)
    ·simp[b1,b2,b3]
    ·simp[b1,b2,b3]
   rw[cT];by_cases k1:B.Y t (d k) (d i)<;>by_cases k2:u.Y r (d e) (d i) <;>(simp only[bF,bE,bs,k1,k2,h,J3,Ju,ae,ay,Jw,Jv,Z9,Ja];ring)
 have cY:W*c0*a4*a3≠0 :=VJ (VJ (VJ (VK _ bh.ne') (VJ (JH 2 (VI bh.ne')) cJ.ne')) bZ.ne') bY.ne'
 have dl:mG G q z i j o l=((a1-b)*m+(a2-b)*n+b*C)/(1-c*h*m*n):=by
  unfold mG vm;rw[aW.2,aW.1,Jn _ _ cY]
 exact dl
set_option maxHeartbeats 400000 in
lemma z4 (G:vk V E) (q:ℝ) (z:E->ℝ)
 (f:0<q) (aV:q<1) (hz:∀g∈G.O,0<z g)
 (E1 E2 Ex Ey Ez:ZW E)
 (bF:Disjoint E1 E2) (bE:Disjoint E1 Ex) (bD:Disjoint E1 Ey) (bC:Disjoint E1 Ez)
 (bB:Disjoint E2 Ex) (bA:Disjoint E2 Ey) (bz:Disjoint E2 Ez)
 (bw:Disjoint Ex Ey) (bv:Disjoint Ex Ez) (bu:Disjoint Ey Ez)
 (b6:(E1∪E2)∪((Ex∪Ey)∪Ez)=G.O)
 (a3:(aQ Ex)) (aZ:(aQ Ey)) (aY:(aQ Ez))
 (V1 V2:ZW V) {i j s1 s2 o:V}
 (k:i≠j) (a7:s1≠i) (a6:s1≠j) (a5:s2≠i) (a4:s2≠j)
 (bU:o∉V1) (bT:o∉V2) (b5:V1∪V2=Finset.univ.erase o)
 (hI:V1∩V2={i,j})
 (bq:s1∈V1) (bp:s2∈V2)
 (cb:∀g∈E1,G.x g∈V1/\G.y g∈V1)
 (ca:∀g∈E2,G.x g∈V2/\G.y g∈V2)
 (b9:∀g∈Ex,(G.x g=o/\G.y g=s1)\/(G.x g=s1/\G.y g=o))
 (b8:∀g∈Ey,(G.x g=o/\G.y g=s2)\/(G.x g=s2/\G.y g=o))
 (b7:∀g∈Ez,(G.x g=s1/\G.y g=s2)\/(G.x g=s2/\G.y g=s1))
 (h1:jQ ⟨E1,G.x,G.y⟩ q z i j s1 k)
 (h2:jQ ⟨E2,G.x,G.y⟩ q z i j s2 k) :
 jQ G q z i j o k:=by
 classical
 let x:=(∏ g∈Ex,(1+z g))-1;let y:=(∏ g∈Ey,(1+z g))-1;let ze:=(∏ g∈Ez,(1+z g))-1
 let T0:=x*y+ze*(x+y)+x*y*ze;let D0:=q ^ 2+q*(x+y+ze)+T0
 let a1:=(T0+q*x)/D0;let a2:=(T0+q*y)/D0;let c:=(T0+q*ze)/D0;let b:=T0/D0
 let G1:vk V E:=⟨E1,G.x,G.y⟩;let G2:vk V E:=⟨E2,G.x,G.y⟩
 let cN:=E1∪E2;let ET:=(Ex∪Ey)∪Ez;let V12:ZW V:=V1∪V2;let VT:ZW V:={o,s1,s2}
 let G12:vk V E:=⟨cN,G.x,G.y⟩;rcases jE G q z f aV hz E1 E2 Ex Ey Ez bF bE bD bC bB bA bz bw bv bu b6 a3 aZ aY V1 V2 k a7 a6 a5 a4 bU bT b5 hI bq bp cb ca b9 b8 b7 with
  ⟨aW,hs12,hos1,hos2,cH,cF,hx,hy,bN,bI,ba,W,S,bj,hη1,hξ1,hd12T,hU_VT,hI_VT,hE12V,hETV,cg,cf,hS1p,hS2p,hV1_U,hV1_I,hE2_V2o⟩
 let η:=b/a2;let ξ:=b/a1;let ρ:=c*a1*a2/b ^ 2
 have bo:=zf f aV hx hy bN;have hη0:0<=η:=Jm bj.le S.le;have hξ0:0<=ξ:=Jm bj.le W.le;set v:=zj G1 q z i j s1;set r:=zi G1 q z i j s1;set u:=v+r;set M:=zj G2 q z i j s2;set L:=zi G2 q z i j s2;set t:=M+L;set m:=mG G1 q z i j s1 k;set n:=mG G2 q z i j s2 k;set h:=1-q;set B:=h*u*t+q*(v*L+r*M);set R1:=(1-t)*v+(1-u)*M+q*(v*M);set R2:=(1-t)*r+(1-u)*L+q*(r*L);set C:=m+n-(1+h)*m*n;have l :
  zj G q z i j o=((a1-b)*v+(a2-b)*M+b*R1)/(1-c*B) /\
  zi G q z i j o=((a1-b)*r+(a2-b)*L+b*R2)/(1-c*B) /\
  mG G q z i j o k=((a1-b)*m+(a2-b)*n+b*C)/(1-c*h*m*n):=by
  have cm:=jX G q z f aV hz E1 E2 Ex Ey Ez bF bE bD bC bB bA bz bw bv bu b6 a3 aZ aY V1 V2 k a7 a6 a5 a4 bU bT b5 hI bq bp cb ca b9 b8 b7;have cI:=jW G q z f aV hz E1 E2 Ex Ey Ez bF bE bD bC bB bA bz bw bv bu b6 a3 aZ aY V1 V2 k a7 a6 a5 a4 bU bT b5 hI bq bp cb ca b9 b8 b7;exact⟨cm.1,cm.2,cI⟩
 have bS:=jz q a1 a2 b c v r m M L n W S bj;have a:M3 q (η*v) (η*r) (η*m):=jZ hη0 hη1 h1;have e:M3 q (ξ*M) (ξ*L) (ξ*n):=jZ hξ0 hξ1 h2;have R:0<a1*a2/b:=JO (Jl W S) bj;have bO:0<1 - ρ*h*(η*m)*(ξ*n):=by
  have bP:∀(a1' a2' b' c' m' n':ℝ),a1'≠0->a2'≠0->b'≠0 ->(c'*a1'*a2'/b' ^ 2)*h*((b'/a2')*m')*((b'/a1')*n')=c'*h*m'*n':=by intros;field_simp
  have bX:ρ*h*(η*m)*(ξ*n)=c*h*m*n :=bP a1 a2 b c m n W.ne' S.ne' bj.ne'
  rw[bX];have bY:c<1:=(JT ba).mpr (by nlinarith [f,hx,hy]);have bZ:0<c:=JO (aC bI (Jl f bN)) ba;have bh:m<1:=zY G1 q z f cg i j s1 k a7 a6;have bg:n<1:=zY G2 q z f cf i j s2 k a5 a4;have a8:0<=m:=by linarith [h1.1,h1.2.1,h1.2.2.1]
  have bs:0<=n:=by linarith [h2.1,h2.2.1,h2.2.2.1]
  have hmn0:0<=m*n:=Z2 a8 bs;have ck:m*n<1:=by
   calc m*n<=m*1:=Z4 bg.le a8
    _=m:=Jz m
    _<1:=bh
  have N:(1-q)*(m*n)<1:=by
   calc (1-q)*(m*n)<=(1-q)*1:=Z4 ck.le (Z7.mpr aV.le)
    _=1-q:=Jz _
    _<1:=by linarith
  have aU:c*((1-q)*(m*n))<1:=by
   calc c*((1-q)*(m*n))<=c*1:=Z4 N.le bZ.le
    _=c:=Jz c
    _<1:=bY
  have ce:c*h*m*n=c*((1-q)*(m*n)):=by dsimp[h];ring
  linarith
 have bf:0<1 - ρ*(h*(η*v+η*r)*(ξ*M+ξ*L) +q*(η*v*(ξ*L)+η*r*(ξ*M))):=by
  have cn:∀(a1' a2' b' c' v1' v2' w1' w2':ℝ),a1'≠0->a2'≠0->b'≠0 ->
   (c'*a1'*a2'/b' ^ 2)*(h*((b'/a2')*v1'+(b'/a2')*v2')*((b'/a1')*w1'+(b'/a1')*w2') +q*((b'/a2')*v1'*((b'/a1')*w2')+(b'/a2')*v2'*((b'/a1')*w1'))) =
   c'*(h*(v1'+v2')*(w1'+w2')+q*(v1'*w2'+v2'*w1')):=by intros;field_simp
  have bX:ρ*(h*(η*v+η*r)*(ξ*M+ξ*L) +q*(η*v*(ξ*L)+η*r*(ξ*M)))=c*B :=cn a1 a2 b c v r M L W.ne' S.ne' bj.ne'
  rw[bX];have cd:B<=1:=by
   have cC:u<1:=Jc h1.2.2.1 h1.2.2.2.2;have cD:t<1:=Jc h2.2.2.1 h2.2.2.2.2;have ch:0<=u:=Z3 h1.1 h1.2.1;have cE:0<=t:=Z3 h2.1 h2.2.1;have aX:v*L+r*M<=u*t:=by
    have:u*t-(v*L+r*M)=v*M+r*L:=by dsimp[u,t];ring
    linarith [Z2 h1.1 h2.1,Z2 h1.2.1 h2.2.1]
   have br:B<=u*t:=by
    have hstep:=Z4 aX f.le;dsimp[B,h];linarith
   calc B<=u*t:=br
    _<=1*1:=JJ cC.le cD.le cE Jb
    _=1:=JA 1
  have bY:c<1:=(JT ba).mpr (by linarith [Jl f hx,Jl f hy,sq_pos_of_pos f]);have bZ:0<c:=JO (aC bI (Jl f bN)) ba;have hB0:0<=B:=Z3 (Z2 (Z2 (Z7.mpr aV.le) (Z3 h1.1 h1.2.1)) (Z3 h2.1 h2.2.1))
   (Z2 f.le (Z3 (Z2 h1.1 h2.2.1) (Z2 h1.2.1 h2.1)))
  have hcB:c*B<1:=by
   calc c*B<=c*1:=Z4 cd bZ.le
    _=c:=Jz c
    _<1:=bY
  linarith
 have bR:=zy G q z f aV aW o i j k;have cl:=zY G q z f aW i j o k cH cF;have hR1_nn:0<=(1-(ξ*M+ξ*L))*(η*v)+(1-(η*v+η*r))*(ξ*M)+q*(η*v*(ξ*M)):=by
  have N:η*v+η*r<1:=Jc a.2.2.1 a.2.2.2.2;have aU:ξ*M+ξ*L<1:=Jc e.2.2.1 e.2.2.2.2;exact Z3 (Z3 (Z2 (Z7.mpr aU.le) a.1) (Z2 (Z7.mpr N.le) e.1))
   (Z2 f.le (Z2 a.1 e.1))
 have hR2_nn:0<=(1-(ξ*M+ξ*L))*(η*r)+(1-(η*v+η*r))*(ξ*L)+q*(η*r*(ξ*L)):=by
  have N:η*v+η*r<1:=Jc a.2.2.1 a.2.2.2.2;have aU:ξ*M+ξ*L<1:=Jc e.2.2.1 e.2.2.2.2;exact Z3 (Z3 (Z2 (Z7.mpr aU.le) a.2.1) (Z2 (Z7.mpr N.le) e.2.1))
   (Z2 f.le (Z2 a.2.1 e.2.1))
 have bm:∀P:ZW E->Prop,0<=G.vm q z P/G.vm q z (λA=>¬ G.Y A i j):=λP=>by refine Jm (Jm (kO λA hA=>Z2 (JC f.le _) (v8 λg hg=>?_)) (G.Q q z f aW).le) bR.1.le;rw[vw] at hA;exact aW g (vx.mp hA.1 hg)
 have bn:zj G q z i j o+zi G q z i j o =G.vm q z (λA=>(G.Y A o i\/G.Y A o j)/\¬ G.Y A i j)/G.vm q z (λA=>¬ G.Y A i j):=by
  unfold zj zi vm;rw[<- az,<-az];congr 2;unfold Z;simp only[vE,<-vO];refine vy rfl λA _=>?_;by_cases N:G.Y A o i<;>by_cases aU:G.Y A o j<;>by_cases ce:G.Y A i j
  all_goals try exact(ce (N.symm.trans aU)).elim
  all_goals simp[N,aU,ce]
 refine⟨bm _,bm _,bn.le.trans bR.2,?_,cl⟩;rw[l.1,l.2.1,l.2.2,bS.1,bS.2.1,bS.2.2];rw[jG R.le,show ∀(p r':ℝ),a1*a2/b*p<=a1*a2/b*r' ↔ p<=r' from
  λp r'=>mul_le_mul_iff_right₀ R]
 have bG:∀(x1 x2 d:ℝ),0<d->T q (x1/d) (x2/d)=T q x1 x2/d:=λx1 x2 d hd=>by simp only[J9,JV _ d⁻¹,<-jG (Ve.mpr hd.le)]
 rw[bG _ _ _ bf,VG bf];rw[aL];by_cases hρ1:ρ<=1
 ·have hρ0:0<=ρ:=Jm (Z2 (Z2 (JO (aC bI (Jl f bN)) ba).le W.le) S.le) (JG b)
  exact jk f aV hρ0 hρ1 a e (by
   have a8:0<=m:=by linarith [h1.1,h1.2.1,h1.2.2.1]
   have bs:0<=n:=by linarith [h2.1,h2.2.1,h2.2.2.1]
   have bW:η*m/(1 - η*m)<=η/(1 - η):=by
    have bh:m<1:=zY G1 q z f cg i j s1 k a7 a6;have hηlt:η<1:=(JT S).mpr bo.2.2.1;have cK:0<1 - η*m:=by
     linarith [JM hη0 hηlt bh.le]
    rw[Jo cK (by linarith)]
    have:=Z4 bh.le hη0;linarith
   have bV:ξ*n/(1 - ξ*n)<=ξ/(1 - ξ):=by
    have bg:n<1:=zY G2 q z f cf i j s2 k a5 a4;have hξlt:ξ<1:=(JT W).mpr bo.2.1;have cJ:0<1 - ξ*n:=by
     linarith [JM hξ0 hξlt bg.le]
    rw[Jo cJ (by linarith)]
    have:=Z4 bg.le hξ0;linarith
   exact(Z4 (V9 bW bV) (Z7.mpr hρ1)).trans bo.2.2.2.2.2)
 ·push Not at hρ1
  have b4:=q0 f aV a e;have cc:0<=η*m+ξ*n-(1+h)*(η*m)*(ξ*n):=by
   have a8:0<=η*m:=by linarith [a.1,a.2.1,a.2.2.1]
   have bs:0<=ξ*n:=by linarith [e.1,e.2.1,e.2.2.1]
   have bh:=a.2.2.2.2;have bg:=e.2.2.2.2;have N:0<=η*m*(1 - ξ*n):=Z2 a8 (Z7.mpr bg.le);have aU:0<=ξ*n*(1-h*(η*m)):=Z2 bs (by have:=JJ (by dsimp[h];linarith:h<=1) bh.le a8 Jb;linarith)
   linarith
  have a9:0<1-(h*(η*v+η*r)*(ξ*M+ξ*L)+q*(η*v*(ξ*L)+η*r*(ξ*M))):=by
   have N:η*v+η*r<1:=Jc a.2.2.1 a.2.2.2.2;have aU:ξ*M+ξ*L<1:=Jc e.2.2.1 e.2.2.2.2;have ch:0<=η*v+η*r:=Z3 a.1 a.2.1;have aX:η*v*(ξ*L)+η*r*(ξ*M)<=(η*v+η*r)*(ξ*M+ξ*L):=by
    linarith [Z2 a.1 e.1,Z2 a.2.1 e.2.1]
   have br:=Z4 aX f.le;have hprod:(η*v+η*r)*(ξ*M+ξ*L)<1:=JM ch N aU.le;dsimp[h];linarith
  have bx:0<1-h*(η*m)*(ξ*n):=by
   have a8:0<=η*m:=by linarith [a.1,a.2.1,a.2.2.1]
   have bs:0<=ξ*n:=by linarith [e.1,e.2.1,e.2.2.1]
   have N:(η*m)*(ξ*n)<1:=JM a8 a.2.2.2.2 e.2.2.2.2.le;have aU:h*((η*m)*(ξ*n))<1:=by
    have:=Z4 N.le (show 0<=h by dsimp[h];linarith)
    dsimp[h] at this ⊢;linarith
   linarith
  have bt:=jO _ _ h (η*m) (ξ*n) 1 ρ cc b4 hρ1.le
   (by simpa only [JA] using bx) bO
  simp only[JA] at bt;have bQ:=(jJ f aV a e).2.2.2.1;rw[bG _ _ _ a9,VG a9] at bQ
  calc _<=(η*m+ξ*n-(1+h)*(η*m)*(ξ*n)) *(1-(h*(η*v+η*r)*(ξ*M+ξ*L)+q*(η*v*(ξ*L)+η*r*(ξ*M)))) /
   (1-h*(η*m)*(ξ*n)):=bt
   _<=_:=by rw[<- aL];exact bQ
end BridgeAndJoin
section MainTheorems
universe u
lemma qu {V:Type u} {E:Type*} (G:vk V E)
 {E':ZW E} (a:E'⊆G.O) :
 qo (⟨E',G.x,G.y⟩:vk V E)<=qo G :=λ_ _ ⟨c,g,d,b⟩=>⟨c,g,a d,b⟩
lemma q4 {V:Type u} {E:Type*} [ZV V] [ZV E]
 (G:vk V E) (e:E) {i j:V} (b:G.x e≠G.y e)
 (M:G.x e≠i) (L:G.x e≠j) (C:G.y e≠i) (B:G.y e≠j)
 (aZ:e∈G.O)
 (a4:IsTriCactus ((qo G).induce {v:V | v≠i/\v≠j})) :
 let c:=qa (G.x e) (G.y e) b;IsTriCactus ((qo (G.K e b)).induce {w:{v:V // v≠G.y e} | w≠c i/\w≠c j}):=by
 intro c;let S:Set V:={v:V | v≠i/\v≠j}
 let H:=(qo G).induce S
 let R:S:=⟨G.x e,M,L⟩
 let t:S:=⟨G.y e,C,B⟩
 have a:H.Adj R t:=⟨b,e,aZ,wn ⟨rfl,rfl⟩⟩;have P:=zS a4 a;let f:{w:{v:V // v≠G.y e} // w≠c i/\w≠c j}->{v:S // v≠t} :=
  λw=>⟨⟨w.1.1,
   λhi=>w.2.1 (wo (by
    have aX:i≠G.y e:=hi ▸ w.1.2;change w.1.1=(qa (G.x e) (G.y e) b i).1;rw[qj _ _ _ aX];exact hi)),
   λhj=>w.2.2 (wo (by
    have aW:j≠G.y e:=hj ▸ w.1.2;change w.1.1=(qa (G.x e) (G.y e) b j).1;rw[qj _ _ _ aW];exact hj))⟩,
   λhb=>w.1.2 (Z6 wp hb)⟩
 have q:w8 f:=λx y h =>
  wo (wo (Z6 (λz=>z.1.1) h))
 intro u p hp;let aV:(qo (G.K e b)).induce {w | w≠c i/\w≠c j} →g
  contractSimple H R t (H.ne_of_adj a) :=
  ⟨f,by
   rintro x y ⟨A,g,hg,l⟩;have N:g∈G.O:=(vC.mp hg).2;have k:G.x g∈S:=by
    constructor<;>intro n
    ·rcases l with⟨a',b'⟩ | ⟨a',b'⟩
     ·exact x.2.1 (by exact a'.symm.trans (by
     change c (G.x g)=c i;rw[n]))
     ·exact y.2.1 (by exact a'.symm.trans (by
    change c (G.x g)=c i;rw[n]))
    ·rcases l with⟨a',b'⟩ | ⟨a',b'⟩
     ·exact x.2.2 (by exact a'.symm.trans (by
     change c (G.x g)=c j;rw[n]))
     ·exact y.2.2 (by exact a'.symm.trans (by change c (G.x g)=c j;rw[n]))
   have d:G.y g∈S:=by
    constructor<;>intro n
    ·rcases l with⟨a',b'⟩ | ⟨a',b'⟩
     ·exact y.2.1 (by exact b'.symm.trans (by
     change c (G.y g)=c i;rw[n]))
     ·exact x.2.1 (by exact b'.symm.trans (by
    change c (G.y g)=c i;rw[n]))
    ·rcases l with⟨a',b'⟩ | ⟨a',b'⟩
     ·exact y.2.2 (by exact b'.symm.trans (by
     change c (G.y g)=c j;rw[n]))
     ·exact x.2.2 (by exact b'.symm.trans (by change c (G.y g)=c j;rw[n]))
   have o:G.x g≠G.y g:=λh=>A (wo (by
    have hc:(G.K e b).x g=(G.K e b).y g :=Z6 (qa (G.x e) (G.y e) b) h
    rcases l with⟨a',b'⟩ | ⟨a',b'⟩
    ·exact Z6 wp (a'.symm.trans (hc.trans b'))
    ·exact Z6 wp (b'.symm.trans (hc.symm.trans a'))))
   have m:∀z:V,∀W:z∈S,∀w:{w:{v:V // v≠G.y e} // w≠c i/\w≠c j},qa (G.x e) (G.y e) b z=w.1->qa R t (H.ne_of_adj a) ⟨z,W⟩=f w:=by
    intro z W w hw;by_cases r:z=G.y e
    ·apply wo;apply wo
     have hv:(qa (G.x e) (G.y e) b z).1=w.1.1:=Z6 wp hw;have a3:(⟨z,W⟩:S)=t:=wo r;rw[a3,qf];subst r;simpa[qf,f,R] using hv
    ·apply wo;apply wo
     have hv:(qa (G.x e) (G.y e) b z).1=w.1.1:=Z6 wp hw;have aY:(⟨z,W⟩:S)≠t:=λh=>r (Z6 wp h);rw[qj R t (H.ne_of_adj a) aY];simpa[qj (G.x e) (G.y e) b r,f] using hv
   refine⟨λh=>A (Z6 _ (q h)),?_⟩;rcases l with⟨a',b'⟩ | ⟨a',b'⟩
   ·exact⟨⟨G.x g,k⟩,⟨G.y g,d⟩,⟨o,g,N,wn ⟨rfl,rfl⟩⟩,m _ k x a',m _ d y b'⟩
   ·exact⟨⟨G.y g,d⟩,⟨G.x g,k⟩,⟨o.symm,g,N,wm ⟨rfl,rfl⟩⟩,m _ d x b',m _ k y a'⟩⟩
 simpa using P (f u) (p.map aV) (hp.map q)
lemma jh {V:Type u} {E:Type*} [ZY V] [ZV V] [ZV E]
 (G:vk V E) (q:ℝ) (z:E->ℝ) (aU:0<q) (W:q<1)
 (hz:∀g∈G.O,0<=z g) {i j o:V} (c:i≠j) (m:o≠i) (l:o≠j)
 (e:∀g∈G.O,G.x g≠o/\G.y g≠o) :
 jQ G q z i j o c:=by
 classical
 have k:∀A∈(aP G.O),∀x:V,x≠o->¬ G.Y A o x:=λA f x R ⟨p⟩=>by
  cases p with | nil=>exact R rfl | @cons _ _ _ h _ =>
   rcases h with⟨_,g,L,he⟩;exact he.elim (λ⟨a,_⟩=>(e g (vx.mp f L)).1 a)
    (λ⟨_,b⟩=>(e g (vx.mp f L)).2 b)
 have t:∀A∈(G.I G.O i j c).O.powerset,¬ (G.I G.O i j c).Y A (qa i j c o) (qa i j c i):=λA f ⟨p⟩=>by
  have r:qa i j c o≠qa i j c i:=λh=>by rcases (qb i j c o i).mp h with h | ⟨_,h⟩ | ⟨h,_⟩<;>[exact m h;exact c h;exact l h]
  have n:∀x y:{v:V // v≠j},((G.I G.O i j c).s A).Walk x y->x=qa i j c o->y=qa i j c i->False:=by
   intro x y w S hy;cases w with
   | nil=>exact r (S.symm.trans hy)
   | @cons _ _ _ h _ =>
    rcases h with⟨_,g,L,he⟩;have C:qa i j c (G.x g)≠qa i j c o:=λd=>by
     rcases (qb i j c (G.x g) o).mp d with d | ⟨_,d⟩ | ⟨_,d⟩
     ·exact(e g (vx.mp f L)).1 d
     ·exact l d
     ·exact m d
    have B:qa i j c (G.y g)≠qa i j c o:=λd=>by
     rcases (qb i j c (G.y g) o).mp d with d | ⟨_,d⟩ | ⟨_,d⟩
     ·exact(e g (vx.mp f L)).2 d
     ·exact l d
     ·exact m d
    exact he.elim (λ⟨a,_⟩=>C (a.trans S)) (λ⟨_,b⟩=>B (b.trans S))
  exact n _ _ p rfl rfl
 have P:zj G q z i j o=0:=by
  unfold zj vm Z;refine JS.mpr (wn (JS.mpr (wn ?_)));rw[vE];exact vU λA f=>by split_ifs with h;exact(k A f i m.symm h.1).elim;rfl
 have N:zi G q z i j o=0:=by
  unfold zi vm Z;refine JS.mpr (wn (JS.mpr (wn ?_)));rw[vE];exact vU λA f=>by split_ifs with h;exact(k A f j l.symm h.1).elim;rfl
 have M:mG G q z i j o c=0:=by
  unfold mG vm Z;rw[vU λA f=>by
   have h1:=(vw.mp f).1;exact(t A h1 (vw.mp f).2).elim];simp
 have _:=hz;unfold jQ;rw[P,N,M];exact vc aU W
lemma ji {V:Type u} {E:Type*} [ZY V] [ZV V] [ZV E]
 (G:vk V E) (q:ℝ) (z:E->ℝ) (k:0<q) (bf:q<1)
 (hz:∀g∈G.O,0<=z g) {i j o:V} (f:i≠j) (aW:o≠i) (aV:o≠j)
 (left:Bool)
 (hE:∀g∈G.O,if left then (G.x g=o/\G.y g=i)\/(G.x g=i/\G.y g=o)
  else (G.x g=o/\G.y g=j)\/(G.x g=j/\G.y g=o)) :
 jQ G q z i j o f:=by
 classical
 let x:=(∏ g∈G.O,(1+z g))-1
 have bl:0<=x:=by
  have h1:(1:ℝ)<=∏ g∈G.O,(1+z g):=xf λg n=>by linarith [hz g n]
  dsimp[x];linarith
 let r:=x/(q+x)
 have aU:0<q+x:=by linarith
 have be:0<=r:=Jm bl aU.le;have bd:r<1:=(JT aU).mpr (by linarith);have m:∀A∈(aP G.O),¬ G.Y A i j:=λA d ⟨p⟩=>by
  have aX:∀a b:V,(G.s A).Walk a b->a=(if left then j else i)->b=(if left then i else j)->False:=by
   intro a b w ha hb;cases w with
   | nil=>cases left<;>[exact f (ha.symm.trans hb);exact f (hb.symm.trans ha)]
   | @cons _ _ _ h _ =>
    rcases h with⟨_,g,n,he⟩;have B:=hE g (vx.mp d n);cases left<;>simp only[wE,Z9,Ja] at ha hb B
    ·rcases B with⟨u,v⟩ | ⟨u,v⟩<;>rcases he with⟨a',_⟩ | ⟨a',_⟩ <;>simp_all
    ·rcases B with⟨u,v⟩ | ⟨u,v⟩<;>rcases he with⟨a',_⟩ | ⟨a',_⟩ <;>simp_all
  cases left
  ·exact aX i j p rfl rfl
  ·exact aX j i p.reverse rfl rfl
 have P:∀A∈(aP G.O),G.w q z A=q ^ wl V*(if A=∅ then 1 else q⁻¹)*∏ g∈A,z g:=by
  intro A d;unfold w;by_cases L:A=∅
  ·subst L;simp[zA]
  ·have hc:G.vn A+1=wl V:=by
    cases left
    ·exact qH G aV A (v0.mpr L) (λg n=>by
    simpa using hE g (vx.mp d n))
    ·exact qH G aW A (v0.mpr L) (λg n=>by simpa using hE g (vx.mp d n))
   have hq:q ^ G.vn A=q ^ wl V*q⁻¹:=by
    rw[<- hc,JP];field_simp[k.ne']
   simp[L,hq]
 have M:G.vl q z=q ^ wl V*(1+q⁻¹*x):=by
  unfold vl Z;rw[vT,vy rfl P];simp only[JB,<-vK];congr 1;rw[<- v7 _ _ (vV G.O)];simp only[Z9,kn,Jz];congr 1;rw[show ∑ A∈(aP G.O).erase ∅,(if A=∅ then (1:ℝ) else q⁻¹)*∏ g∈A,z g =q⁻¹*∑ A∈(aP G.O).erase ∅,∏ g∈A,z g by
   rw[vK];exact vy rfl λA d=>by simp[(vC.mp d).1],
   qh]
 have R:∑ A∈(aP G.O).filter (λA=>(aQ A)),G.w q z A =q ^ wl V*(q⁻¹*x):=by
  rw[vE,vy rfl λA d=>by rw[P A d]]
  rw[<- v7 _ _ (vV G.O)];simp only[Qm,Ja,JZ];rw[show ∑ A∈(aP G.O).erase ∅,(if (aQ A) then (q ^ wl V*if A=∅ then 1 else q⁻¹)*∏ g∈A,z g else 0) =q ^ wl V*(q⁻¹*∑ A∈(aP G.O).erase ∅,∏ g∈A,z g) by
   rw[vK,vK];exact vy rfl λA d=>by
    have aY:A≠∅:=(vC.mp d).1;simp[aY,v0.mpr aY];ring,
   qh]
 have e:G.Z q z (λA=>¬ G.Y A i j)=G.vl q z:=by
  unfold vl Z;refine vy ?_ (λ_ _=>rfl);ext A;simp only[vw,Jt];exact⟨x9,λd=>⟨d,m A d⟩⟩
 have C:G.vm q z (λA=>(aQ A))=r:=by
  unfold vm;rw[show G.Z q z (λA=>(aQ A))=q ^ wl V*(q⁻¹*x) by unfold Z;convert R]
  rw[M,Jn _ _ (JY k _).ne'];dsimp[r];field_simp[k.ne',aU.ne']
 have c:∀A∈(aP G.O),∀t:V,t∈({i,j}:ZW V) ->(G.Y A o t ↔ (aQ A)/\(if left then t=i else t=j)):=λA d t ht=>by
  constructor
  ·rintro⟨p⟩;cases p with
   | nil=>simp at ht;rcases ht with rfl | rfl<;>[exact(aW rfl).elim;exact(aV rfl).elim]
   | @cons _ b _ h rest =>
    rcases h with⟨_,g,n,he⟩;have aY:(aQ A):=⟨g,n⟩;have B:=hE g (vx.mp d n);refine⟨aY,?_⟩;have a8:t=(if left then i else j):=by
     by_contra aX;simp at ht;have N:∀a b':V,(G.s A).Walk a b'->a=(if left then i else j)\/a=o->b'=(if left then i else j)\/b'=o:=by
      intro a b' w;induction w with
      | nil=>exact id
      | @cons _ _ _ h' _ ih =>
       intro _;rcases h' with⟨_,g',bn,bo⟩;have aZ:=hE g' (vx.mp d bn);refine ih ?_;cases left<;>simp only[wE,Z9,Ja] at aZ ⊢ <;>
        rcases aZ with⟨u,v⟩ | ⟨u,v⟩<;>rcases bo with⟨a',b''⟩ | ⟨a',b''⟩<;>simp_all
     have a9:b=(if left then i else j)\/b=o:=by
      cases left<;>simp only[wE,Z9,Ja] at B ⊢ <;>
       rcases B with⟨u,v⟩ | ⟨u,v⟩<;>rcases he with⟨a',b''⟩ | ⟨a',b''⟩<;>simp_all
     rcases N b t rest a9 with rfl | rfl
     ·exact aX rfl
     ·rcases ht with rfl | rfl<;>[exact aW rfl;exact aV rfl]
    cases left<;>simpa using a8
  ·rintro⟨⟨g,n⟩,bc⟩
   have hr:=G.U n;have B:=hE g (vx.mp d n);cases left<;>simp only[wE,Z9,Ja] at B bc<;>subst bc
   ·rcases B with⟨u,v⟩ | ⟨u,v⟩<;>[exact u ▸ v ▸ hr;exact u ▸ v ▸ hr.symm]
   ·rcases B with⟨u,v⟩ | ⟨u,v⟩<;>[exact u ▸ v ▸ hr;exact u ▸ v ▸ hr.symm]
 have S:mG G q z i j o f=r:=by
  let l:=qa i j f
  let K:=G.I G.O i j f
  have W:l o≠l i:=λh=>by rcases (qb i j f o i).mp h with h | ⟨_,h⟩ | ⟨h,_⟩<;>[exact aW h;exact f h;exact aV h]
  have bh:∀g∈K.O,(K.x g=l o/\K.y g=l i)\/(K.x g=l i/\K.y g=l o):=λg n=>by
   have:=hE g n;cases left<;>simp only[wE,Z9,Ja] at this
   ·exact this.imp (λ⟨a,b⟩=>⟨Z6 l a,by change l (G.y g)=l i;rw[b];exact(qf i j f).trans (qg i j f).symm⟩)
     (λ⟨a,b⟩=>⟨by
   change l (G.x g)=l i;rw[a];exact(qf i j f).trans (qg i j f).symm,Z6 l b⟩)
   ·exact this.imp (λ⟨a,b⟩=>⟨Z6 l a,Z6 l b⟩)
     (λ⟨a,b⟩=>⟨Z6 l a,Z6 l b⟩)
  have a3:∀A∈(aP K.O),K.w q z A=q ^ wl {v:V // v≠j}*(if A=∅ then 1 else q⁻¹)*∏ g∈A,z g:=by
   intro A d;unfold w;by_cases L:A=∅
   ·subst L;simp[zA]
   ·have hc:=qH K W A (v0.mpr L) (λg n=>bh g (vx.mp d n))
    have hq:q ^ K.vn A=q ^ wl {v:V // v≠j}*q⁻¹:=by rw[<- hc,JP];field_simp[k.ne']
    simp[L,hq]
  have bs:K.vl q z=q ^ wl {v:V // v≠j}*(1+q⁻¹*x):=by
   unfold vl Z;rw[vT,vy rfl a3];simp only[JB,<-vK];congr 1;rw[<- v7 _ _ (vV K.O)];simp only[Z9,kn,Jz];congr 1;rw[show ∑ A∈(aP K.O).erase ∅,(if A=∅ then (1:ℝ) else q⁻¹)*∏ g∈A,z g =q⁻¹*∑ A∈(aP K.O).erase ∅,∏ g∈A,z g by
    rw[vK];exact vy rfl λA d=>by simp[(vC.mp d).1],
    qh];rfl
  have bt:K.Z q z (λA=>K.Y A (l o) (l i))=q ^ wl {v:V // v≠j}*(q⁻¹*x):=by
   have bg:∀A∈(aP K.O),K.Y A (l o) (l i) ↔ A≠∅:=λA d=>by
    constructor
    ·rintro⟨p⟩ L;subst L
     have a6:∀x y:{v:V // v≠j},(K.s ∅).Walk x y->x=l o->y=l i->False:=λx y w hx hy=>by cases w with | nil=>exact W (hx.symm.trans hy) | @cons _ _ _ h _=>rcases h with⟨_,_,n,_⟩;simp at n
     exact a6 _ _ p rfl rfl
    ·intro L;rcases v0.mpr L with⟨g,n⟩
     have hr:=K.U n;exact(bh g (vx.mp d n)).elim (λ⟨a,b⟩=>a ▸ b ▸ hr) (λ⟨a,b⟩=>a ▸ b ▸ hr.symm)
   unfold Z;rw[vE];rw[vy rfl λA d=>show (if K.Y A (l o) (l i) then K.w q z A else 0) =if A=∅ then 0 else q ^ wl {v:V // v≠j}*q⁻¹*∏ g∈A,z g by rw[bg A d,a3 A d];by_cases L:A=∅<;>simp[L]]
   rw[<- v7 _ _ (vV K.O)];simp only[Z9,JZ];rw[show ∑ A∈(aP K.O).erase ∅,(if A=∅ then (0:ℝ) else q ^ wl {v:V // v≠j}*q⁻¹*∏ g∈A,z g) =q ^ wl {v:V // v≠j}*(q⁻¹*∑ A∈(aP K.O).erase ∅,∏ g∈A,z g) by
    rw[vK,vK];exact vy rfl λA d=>by simp[(vC.mp d).1];ring,
    qh];rfl
  unfold mG vm;rw[bt,bs,Jn _ _ (JY k _).ne'];dsimp[r];field_simp[k.ne',aU.ne']
 unfold jQ;cases left
 ·have a5:zj G q z i j o=0:=by
   unfold zj vm;rw[Z8 (G.Q q z k hz).ne',e];unfold Z;refine JS.mpr (wn ?_);rw[vE];exact vU λA d=>by split_ifs with h;have:=(c A d i (by simp)).mp h.1;simp[f] at this;rfl
  have a4:zi G q z i j o=r:=by
   unfold zi vm;rw[Z8 (G.Q q z k hz).ne',e];rw[show G.Z q z (λA=>G.Y A o j/\¬ G.Y A i j)=G.Z q z (λA=>(aQ A)) by
    unfold Z;exact vy (by ext A;simp only[vw];exact VC λd=>by rw[c A d j (by simp)];simp[m A d]) (λ_ _=>rfl)]
   rw[<- C];unfold vm;rfl
  rw[a5,a4,S];exact vh k bf be bd
 ·have a5:zj G q z i j o=r:=by
   unfold zj vm;rw[Z8 (G.Q q z k hz).ne',e];rw[show G.Z q z (λA=>G.Y A o i/\¬ G.Y A i j)=G.Z q z (λA=>(aQ A)) by
    unfold Z;exact vy (by ext A;simp only[vw];exact VC λd=>by rw[c A d i (by simp)];simp[m A d]) (λ_ _=>rfl)]
   rw[<- C];unfold vm;rfl
  have a4:zi G q z i j o=0:=by
   unfold zi vm;rw[Z8 (G.Q q z k hz).ne',e];unfold Z;refine JS.mpr (wn ?_);rw[vE];exact vU λA d=>by split_ifs with h;have:=(c A d j (by simp)).mp h.1;simp[f.symm] at this;rfl
  rw[a5,a4,S];exact vi k bf be bd
lemma z2 {V:Type u} {E:Type*} [ZY V] [ZV V] [ZV E] :
 ∀(m:ℕ) (K:vk V E) (q:ℝ) (z:E->ℝ) (i j o:V) (k:i≠j),K.O.card<=m ->0<q->q<1->(∀g∈K.O,0<z g) ->o≠i->o≠j ->IsTriCactus ((qo K).induce {v:V | v≠i/\v≠j}) ->jQ K q z i j o k:=by
 intro m;induction m with
 | zero =>
  intro K q z i j o k bt a8 ba hz G B _;have h0:K.O=∅:=kY.mp (QC bt);exact jh K q z a8 ba (λg e=>(hz g e).le) k G B (λg e=>by
 simp[h0] at e)
 | succ m ih =>
  intro K q z i j o k bt a8 ba hz G B dm;classical
  have r:∀g∈K.O,0<=z g:=λg e=>(hz g e).le;have bN:∀(E':ZW E),E'⊆K.O ->IsTriCactus ((qo (⟨E',K.x,K.y⟩:vk V E)).induce {v:V | v≠i/\v≠j}) :=λE' dd=>qB (λ_ _ b4=>qu K dd b4) dm
  have f:∀(E':ZW E) (s:V),E'⊂K.O->s≠i->s≠j ->jQ (⟨E',K.x,K.y⟩:vk V E) q z i j s k :=
   λE' s a9 dA dz=>ih ⟨E',K.x,K.y⟩ q z i j s k
    (Qp (Jd (ZD a9) bt)) a8 ba
    (λg e=>hz g (a9.1 e)) dA dz (bN E' a9.1)
  by_cases M:∃g∈K.O,K.x g=K.y g
  ·rcases M with⟨g0,cN,bX⟩
   let E':=K.O.erase g0
   have a9:E'⊂K.O:=QM cN;have bs:∀P,(∀A1∈(aP E'),∀A2∈(aP (K.O \ E')),P (A1∪A2) ↔ P A1) ->K.vm q z P=(⟨E',K.x,K.y⟩:vk V E).vm q z P:=λP hP =>
    zd K q z r E' a9.1 (λg e=>by
     have hh:=vz.mp e
     have:g=g0:=by by_contra n;exact hh.2 (vC.mpr ⟨n,hh.1⟩)
     exact this ▸ bX) P hP
   have br:∀A1∈(aP E'),∀A2∈(aP (K.O \ E')),K.s (A1∪A2)=(⟨E',K.x,K.y⟩:vk V E).s A1:=λA1 _ A2 cT=>by
    ext x y;simp only[s];refine⟨λ⟨n,g,e,he⟩=>(vG.mp e).elim (λh1=>⟨n,g,h1,he⟩) (λh2=>by
     have hh:=vz.mp (vx.mp cT h2);have cM:g=g0:=by by_contra bV;exact hh.2 (vC.mpr ⟨bV,hh.1⟩)
     rw[cM] at he;exact(n (he.elim (λ⟨a,b⟩=>a.symm.trans (bX.trans b)) (λ⟨a,b⟩=>(a.symm.trans (bX.trans b)).symm))).elim),
     λ⟨n,g,e,he⟩=>⟨n,g,vD _ e,he⟩⟩
   have h1:=bs (λA=>¬ K.Y A i j) λA1 h1 A2 h2=>by have:=br A1 h1 A2 h2;unfold Y;rw[this];rfl
   have h2:=bs (λA=>K.Y A o i/\¬ K.Y A i j) λA1 h1 A2 h2=>by have:=br A1 h1 A2 h2;unfold Y;rw[this];rfl
   have h3:=bs (λA=>K.Y A o j/\¬ K.Y A i j) λA1 h1 A2 h2=>by have:=br A1 h1 A2 h2;unfold Y;rw[this];rfl
   have dg:mG K q z i j o k=mG (⟨E',K.x,K.y⟩:vk V E) q z i j o k :=
    zd (K.I K.O i j k) q z r E' a9.1
     (λg e=>by
      have hh:=vz.mp e
      have:g=g0:=by by_contra n;exact hh.2 (vC.mpr ⟨n,hh.1⟩)
      change qa i j k (K.x g)=qa i j k (K.y g);rw[this,bX])
     _ λA1 _ A2 cT=>by
      have dB:(K.I K.O i j k).s (A1∪A2) =((⟨E',K.x,K.y⟩:vk V E).I E' i j k).s A1:=by
       ext x y;simp only[s,I];refine⟨λ⟨n,g,e,he⟩=>(vG.mp e).elim (λh1=>⟨n,g,h1,he⟩) (λh2=>by
        have hh:=vz.mp (vx.mp cT h2);have cM:g=g0:=by by_contra bV;exact hh.2 (vC.mpr ⟨bV,hh.1⟩)
        have hl:qa i j k (K.x g)=qa i j k (K.y g):=by rw[cM,bX]
        exact(n (he.elim (λ⟨a,b⟩=>a.symm.trans (hl.trans b)) (λ⟨a,b⟩=>(a.symm.trans (hl.trans b)).symm))).elim),
        λ⟨n,g,e,he⟩=>⟨n,g,vD _ e,he⟩⟩
      unfold Y;rw[dB];rfl
   unfold jQ zj zi;rw[h1,h2,h3,dg];exact f E' o a9 G B
  push Not at M;by_cases cv:∃g∈K.O,(K.x g=i/\K.y g=j)\/(K.x g=j/\K.y g=i)
  ·rcases cv with⟨g0,cN,dE⟩
   let E':=K.O.erase g0
   have a9:E'⊂K.O:=QM cN;have bZ:=j6 K q z a8 r i j o k E' a9.1 λg e=>by
    have hh:=vz.mp e
    have:g=g0:=by by_contra n;exact hh.2 (vC.mpr ⟨n,hh.1⟩)
    exact this ▸ dE
   unfold jQ;rw[bZ.1,bZ.2.1,bZ.2.2];exact f E' o a9 G B
  push Not at cv;have bS:∀(b:Bool) (t:V) (Eb:ZW E),t=(if b then i else j) ->Eb=K.O.filter (λg=>(K.x g=o/\K.y g=t)\/(K.x g=t/\K.y g=o)) ->(aQ Eb)->jQ K q z i j o k:=λb t Eb ht cl n=>by
   by_cases cw:Eb=K.O
   ·exact ji K q z a8 ba r k G B b λg e=>by
     have:=(vw.mp (cl ▸ cw.symm ▸ e)).2
     rw[ht] at this;cases b<;>simpa using this
   ·let E2:=K.O \ Eb
    have aX:Eb⊂K.O:=wY.mpr ⟨cl ▸ vI _ _,cw⟩;have bO:E2⊂K.O:=wY.mpr ⟨v5,λh=>by rcases n with⟨g,e⟩;exact(vz.mp (h ▸ aX.1 e)).2 e⟩
    have dI:jQ ⟨Eb,K.x,K.y⟩ q z i j o k :=
     ji ⟨Eb,K.x,K.y⟩ q z a8 ba (λg e=>r g (aX.1 e)) k G B b
      λg e=>by rw[cl] at e;have:=(vw.mp e).2;rw[ht] at this;cases b<;>simpa using this
    have dH:=f E2 o bO G B;exact zR K q z a8 ba r Eb E2 Jh
     (ka aX.1) {i,j,o} wq
     (by simp) (λg e=>by
      rw[cl] at e;rcases (vw.mp e).2 with⟨a,c⟩ | ⟨a,c⟩ <;>
       cases b<;>simp_all)
     (λ_ _=>⟨vF _,vF _⟩) k G B (by simp) dI dH
  let ds:=K.O.filter (λg=>(K.x g=o/\K.y g=i)\/(K.x g=i/\K.y g=o))
  by_cases bl:(aQ ds);· exact bS true i ds rfl rfl bl
  let dr:=K.O.filter (λg=>(K.x g=o/\K.y g=j)\/(K.x g=j/\K.y g=o))
  by_cases bk:(aQ dr);· exact bS false j dr rfl rfl bk
  by_cases bW:∃g∈K.O,K.x g=o\/K.y g=o
  ·rcases bW with⟨e0,R,cP⟩
   have cf:∃s1:V,s1≠o/\s1≠i/\s1≠j /\((K.x e0=o/\K.y e0=s1)\/(K.x e0=s1/\K.y e0=o)):=by
    rcases cP with hs | ht
    ·refine⟨K.y e0,λh=>M e0 R (hs.trans h.symm),λh=>bl ⟨e0,vw.mpr ⟨R,wn ⟨hs,h⟩⟩⟩,λh=>bk ⟨e0,vw.mpr ⟨R,wn ⟨hs,h⟩⟩⟩,wn ⟨hs,rfl⟩⟩
    ·refine⟨K.x e0,λh=>M e0 R (h.trans ht.symm),λh=>bl ⟨e0,vw.mpr ⟨R,wm ⟨h,ht⟩⟩⟩,λh=>bk ⟨e0,vw.mpr ⟨R,wm ⟨h,ht⟩⟩⟩,wm ⟨rfl,ht⟩⟩
   rcases cf with⟨s1,L,a7,a6,p⟩;let S:Set V:={v:V | v≠i/\v≠j}
   let H:=(qo K).induce S
   let oH:S:=⟨o,G,B⟩
   let c6:S:=⟨s1,a7,a6⟩
   let Ho:=H.induce {w:S | w≠oH}
   let bg:{w:S | w≠oH}:=⟨c6,λh=>L (Z6 wp h)⟩
   let C:ZW V:=Finset.univ.filter λv=>∃(hv:v∈S) (bp:(⟨v,hv⟩:S)≠oH),Ho.Reachable bg ⟨⟨v,hv⟩,bp⟩
   have bR:s1∈C:=vw.mpr ⟨vF _,⟨a7,a6⟩,λh=>L (Z6 wp h),.refl _⟩;have W:o∉C:=λhm=>by rcases (vw.mp hm).2 with⟨_,bp,_⟩;exact bp rfl
   have cK:i∉C:=λhm=>by rcases (vw.mp hm).2 with⟨hv,_,_⟩;exact hv.1 rfl
   have cJ:j∉C:=λhm=>by rcases (vw.mp hm).2 with⟨hv,_,_⟩;exact hv.2 rfl
   let EC:=K.O.filter (λg=>K.x g∈C\/K.y g∈C)
   have di:e0∈EC:=vw.mpr ⟨R,p.elim (λ⟨_,b⟩=>wm (b ▸ bR)) (λ⟨a,_⟩=>wn (a ▸ bR))⟩;have cS:∀g∈EC,K.x g∈C∪{i,j,o}/\K.y g∈C∪{i,j,o}:=by
    intro g e;rcases vw.mp e with⟨l,bY⟩;have a5:∀x y:V,((K.x g=x/\K.y g=y)\/(K.x g=y/\K.y g=x)) ->x∈C->y∈C∪{i,j,o}:=λx y be cD=>by
     by_cases bd:y=i;· simp[bd]
     by_cases bc:y=j;· simp[bc]
     by_cases bh:y=o;· simp[bh]
     have cb:x≠y:=λh=>by subst h;rcases be with⟨a,b⟩ | ⟨a,b⟩<;>exact M g l (a.trans b.symm)
     rcases (vw.mp cD).2 with⟨cd,cc,cC⟩;have b4:Ho.Adj ⟨⟨x,cd⟩,cc⟩ ⟨⟨y,bd,bc⟩,λh=>bh (Z6 wp h)⟩ :=⟨cb,g,l,be⟩
     exact vD _ (vw.mpr ⟨vF _,⟨bd,bc⟩,λh=>bh (Z6 wp h),cC.trans (aR b4)⟩)
    rcases bY with h1 | h2
    ·exact⟨vD _ h1,a5 _ _ (wn ⟨rfl,rfl⟩) h1⟩
    ·exact⟨a5 _ _ (wm ⟨rfl,rfl⟩) h2,vD _ h2⟩
   by_cases bA:(aQ (K.O \ EC))
   ·let E2:=K.O \ EC
    have aX:EC⊂K.O:=wY.mpr ⟨vI _ _,λh=>by rcases bA with⟨g,e⟩;exact(vz.mp e).2 (h.symm ▸ (vz.mp e).1)⟩
    have bO:E2⊂K.O:=wY.mpr ⟨v5,λh=>by exact(vz.mp (h.symm ▸ R)).2 di⟩
    have cQ:∀g∈E2,K.x g∈wq \ C/\K.y g∈wq \ C:=λg e=>by
     have cI:=(vz.mp e).2;have cu:¬ (K.x g∈C\/K.y g∈C):=λh'=>cI (vw.mpr ⟨(vz.mp e).1,h'⟩);push Not at cu;simp[cu]
    have cR:(C∪{i,j,o})∪(wq \ C)=wq:=by
     ext v;by_cases hv:v∈C<;>simp[hv]
    have hI:(C∪{i,j,o})∩(wq \ C)={i,j,o}:=by
     ext v;simp[W,cK,cJ]
    exact zR K q z a8 ba r EC E2 Jh
     (ka aX.1) (C∪{i,j,o}) (wq \ C)
     cR cS cQ k G B hI (f EC o aX G B) (f E2 o bO G B)
   have bC:∀g∈K.O,K.x g∈C\/K.y g∈C:=λg e=>by by_contra cI;exact bA ⟨g,vz.mpr ⟨e,λhm=>cI (vw.mp hm).2⟩⟩
   have bG:H.Adj oH c6:=⟨L.symm,e0,R,p⟩;by_cases cp:∃s2∈C,s2≠s1/\∃g∈K.O,(K.x g=o/\K.y g=s2)\/(K.x g=s2/\K.y g=o)
   ·rcases cp with⟨s2,de,bQ,g2,dh,bo⟩
    rcases (vw.mp de).2 with⟨bj,bz,bE⟩;let c5:S:=⟨s2,bj⟩
    let bM:{w:S | w≠oH}:=⟨c5,bz⟩
    have bF:H.Adj oH c5:=⟨λh=>bz (wo h.symm),g2,dh,bo⟩;have a4:=qY dm oH bg bM (λh=>bQ (Z6 (λx=>x.1.1) h.symm))
     bE bG bF
    let Ex:=K.O.filter λg=>(K.x g=o/\K.y g=s1)\/(K.x g=s1/\K.y g=o)
    let Ey:=K.O.filter λg=>(K.x g=o/\K.y g=s2)\/(K.x g=s2/\K.y g=o)
    let Ez:=K.O.filter λg=>(K.x g=s1/\K.y g=s2)\/(K.x g=s2/\K.y g=s1)
    have ck:(aQ Ex):=⟨e0,vw.mpr ⟨R,p⟩⟩;have ch:(aQ Ey):=⟨g2,vw.mpr ⟨dh,bo⟩⟩;have cg:(aQ Ez):=by rcases a4.1 with⟨_,g,e,he⟩;exact⟨g,vw.mpr ⟨e,he⟩⟩
    let dq:=Ho.deleteEdges {s(bg,bM)}
    let C1:ZW V:=C.filter λv=>∃(hv:v∈S) (bp:(⟨v,hv⟩:S)≠oH),dq.Reachable bg ⟨⟨v,hv⟩,bp⟩
    have cH:s1∈C1:=vw.mpr ⟨bR,⟨a7,a6⟩,λh=>L (Z6 wp h),.refl _⟩;have bP:s2∉C1:=λhm=>by rcases (vw.mp hm).2 with⟨_,_,hr⟩;exact a4.2.1 hr
    let V1:=C1∪{i,j}
    let V2:=((Finset.univ.erase o) \ C1)∪{i,j}
    have cR:V1∪V2=Finset.univ.erase o:=by
     ext v;simp only[V1,V2,vG,vz,vC,vF,Jt,vX,vW];constructor
     ·rintro((h | rfl | rfl) | (⟨h,_⟩ | rfl | rfl))
      ·exact λho=>W (ho ▸ (vw.mp h).1)
      ·exact G.symm
      ·exact B.symm
      ·exact h
      ·exact G.symm
      ·exact B.symm
     ·intro bp;by_cases db:v∈C1
      ·exact wn (wn db)
      ·exact wm (wn ⟨bp,db⟩)
    have hI:V1∩V2={i,j}:=by
     ext v;simp only[V1,V2,vJ,vG,vz,vC,vF,Jt,vX,vW];constructor
     ·rintro⟨h1 | h1,h2 | h2⟩
      ·exact(h2.2 h1).elim
      ·exact h2
      ·exact h1
      ·exact h1
     ·intro hv;exact⟨wm hv,wm hv⟩
    let bv:=K.O \ ((Ex∪Ey)∪Ez)
    let E1:=bv.filter λg=>K.x g∈C1\/K.y g∈C1
    let E2:=bv \ E1
    have aY:∀g∈bv,K.x g≠o/\K.y g≠o:=by
     intro g e;have l:=(vz.mp e).1;have ct:=(vz.mp e).2;have bn:∀w:V,((K.x g=o/\K.y g=w)\/(K.x g=w/\K.y g=o))->False:=λw N=>by
      have da:w≠o:=λh=>M g l (N.elim (λ⟨a,b⟩=>a.trans (b.trans h |>.symm)) (λ⟨a,b⟩=>(a.trans h).trans b.symm));have dx:w≠i:=λh=>bl ⟨g,vw.mpr ⟨l,h ▸ N⟩⟩;have dw:w≠j:=λh=>bk ⟨g,vw.mpr ⟨l,h ▸ N⟩⟩;have ce:w∈C:=by
       rcases bC g l with hs | ht
       ·rcases N with⟨a,_⟩ | ⟨a,_⟩<;>[exact(W (a ▸ hs)).elim;exact a ▸ hs]
       ·rcases N with⟨_,b⟩ | ⟨_,b⟩<;>[exact b ▸ ht;exact(W (b ▸ ht)).elim]
      rcases (vw.mp ce).2 with⟨dy,c9,dv⟩;have du:=a4.2.2 ⟨⟨w,dy⟩,c9⟩ dv ⟨da.symm,g,l,N⟩;rcases du with h1 | h2
      ·have:w=s1:=Z6 (λx=>x.1.1) h1
       exact ct (by simp[Ex,l,this ▸ N])
      ·have:w=s2:=Z6 (λx=>x.1.1) h2
       exact ct (by simp[Ey,l,this ▸ N])
     exact⟨λhs=>bn (K.y g) (wn ⟨hs,rfl⟩),λht=>bn (K.x g) (wm ⟨rfl,ht⟩)⟩
    have b5:∀g∈E1,K.x g∈V1/\K.y g∈V1:=by
     intro g e;rcases vw.mp e with⟨bI,bY⟩;have l:=(vz.mp bI).1;have bm:=aY g bI;have cs:¬ ((K.x g=s1/\K.y g=s2)\/(K.x g=s2/\K.y g=s1)) :=λh'=>(vz.mp bI).2 (by simp[Ez,l,h'])
     have a5:∀x y:V,((K.x g=x/\K.y g=y)\/(K.x g=y/\K.y g=x)) ->x∈C1->y∈V1:=λx y be c8=>by
      by_cases bd:y=i;· simp[V1,bd]
      by_cases bc:y=j;· simp[V1,bc]
      have bh:y≠o:=by rcases be with⟨_,b⟩ | ⟨a,_⟩<;>[exact b ▸ bm.2;exact a ▸ bm.1]
      have n:x≠y:=λh=>by subst h;rcases be with⟨a,b⟩ | ⟨a,b⟩<;>exact M g l (a.trans b.symm)
      rcases (vw.mp c8).2 with⟨cd,cc,cC⟩;have dD:s((⟨⟨x,cd⟩,cc⟩:{w:S | w≠oH}),⟨⟨y,bd,bc⟩,λh=>bh (Z6 wp h)⟩)≠s(bg,bM):=by
       intro dc;rcases xg.mp dc with⟨a,b⟩ | ⟨a,b⟩
       ·have cE:x=s1:=Z6 (λu=>u.1.1) a
        have cB:y=s2:=Z6 (λu=>u.1.1) b;exact cs (by subst cE cB;exact be)
       ·have cE:x=s2:=Z6 (λu=>u.1.1) a
        have cB:y=s1:=Z6 (λu=>u.1.1) b;exact cs (by subst cE cB;exact be.symm)
      have cD:=(vw.mp c8).1;have dt:y∈C:=by
       rcases (vw.mp cD).2 with⟨_,_,dC⟩;exact vw.mpr ⟨vF _,⟨bd,bc⟩,λh=>bh (Z6 wp h),dC.trans (ws ⟨n,g,l,be⟩)⟩
      have cO:dq.Adj ⟨⟨x,cd⟩,cc⟩ ⟨⟨y,bd,bc⟩,λh=>bh (Z6 wp h)⟩ :=xO.mpr ⟨⟨n,g,l,be⟩,by simp[dD]⟩
      exact vD _ (vw.mpr ⟨dt,⟨bd,bc⟩,λh=>bh (Z6 wp h),cC.trans (aR cO)⟩)
     rcases bY with h1 | h2
     ·exact⟨vD _ h1,a5 _ _ (wn ⟨rfl,rfl⟩) h1⟩
     ·exact⟨a5 _ _ (wm ⟨rfl,rfl⟩) h2,vD _ h2⟩
    have dn:∀g∈E2,K.x g∈V2/\K.y g∈V2:=λg e=>by
     have bI:=(vz.mp e).1;have bm:=aY g bI;have bU:¬ (K.x g∈C1\/K.y g∈C1):=λh'=>(vz.mp e).2 (vw.mpr ⟨bI,h'⟩);push Not at bU;exact⟨vD _ (vz.mpr ⟨vC.mpr ⟨bm.1,vF _⟩,bU.1⟩),vD _ (vz.mpr ⟨vC.mpr ⟨bm.2,vF _⟩,bU.2⟩)⟩
    have a3:s2≠o:=λh=>bz (wo h);have dl:Disjoint Ex Ey:=wZ.mpr λg _ h1 h2=>by
     rcases h1 with⟨a,b⟩ | ⟨a,b⟩<;>rcases h2 with⟨c,d⟩ | ⟨c,d⟩
     ·exact bQ (d.symm.trans b)
     ·exact L (b.symm.trans d)
     ·exact L (a.symm.trans c)
     ·exact bQ (c.symm.trans a)
    have dk:Disjoint Ex Ez:=wZ.mpr λg _ h1 h2=>by
     rcases h1 with⟨a,b⟩ | ⟨a,b⟩<;>rcases h2 with⟨c,d⟩ | ⟨c,d⟩
     ·exact L (c.symm.trans a)
     ·exact a3 (c.symm.trans a)
     ·exact a3 (d.symm.trans b)
     ·exact L (d.symm.trans b)
    have dj:Disjoint Ey Ez:=wZ.mpr λg _ h1 h2=>by
     rcases h1 with⟨a,b⟩ | ⟨a,b⟩<;>rcases h2 with⟨c,d⟩ | ⟨c,d⟩
     ·exact L (c.symm.trans a)
     ·exact a3 (c.symm.trans a)
     ·exact a3 (d.symm.trans b)
     ·exact L (d.symm.trans b)
    have cn:E1⊂K.O:=wY.mpr
     ⟨(vI _ _).trans v5,λh=>by
      have:=vz.mp (vI _ _ (h.symm ▸ R))
      exact this.2 (vD _ (vD _ (vw.mpr ⟨R,p⟩)))⟩
    have cm:E2⊂K.O:=wY.mpr
     ⟨v5.trans v5,λh=>by
      have:=vz.mp (v5 (h.symm ▸ R))
      exact this.2 (vD _ (vD _ (vw.mpr ⟨R,p⟩)))⟩
    have dF:(E1∪E2)∪((Ex∪Ey)∪Ez)=K.O:=by
     rw[ka (vI _ _),kD];refine v3 (v3 (vI _ _) (vI _ _)) (vI _ _)
    exact z4 K q z a8 ba hz E1 E2 Ex Ey Ez
     Jh
     (vM.mpr λg e hm=>(vz.mp (vw.mp e).1).2 (by simp[hm]))
     (vM.mpr λg e hm=>(vz.mp (vw.mp e).1).2 (by simp[hm]))
     (vM.mpr λg e hm=>(vz.mp (vw.mp e).1).2 (by simp[hm]))
     (vM.mpr λg e hm=>(vz.mp (vz.mp e).1).2 (by simp[hm]))
     (vM.mpr λg e hm=>(vz.mp (vz.mp e).1).2 (by simp[hm]))
     (vM.mpr λg e hm=>(vz.mp (vz.mp e).1).2 (by simp[hm]))
     dl dk dj dF ck ch cg V1 V2 k a7 a6
     (λh=>bj.1 h) (λh=>bj.2 h)
     (by simp[V1,G,B];intro h;exact W (vw.mp h).1)
     (by simp[V2,G,B]) cR hI (vD _ cH)
     (vD _ (vz.mpr ⟨vC.mpr ⟨λh=>bz (wo h),vF _⟩,bP⟩))
     b5 dn
     (λg e=>(vw.mp e).2)
     (λg e=>(vw.mp e).2)
     (λg e=>(vw.mp e).2)
     (f E1 s1 cn a7 a6)
     (f E2 s2 cm bj.1 bj.2)
   ·
    push Not at cp;let Ex:=K.O.filter λg=>(K.x g=o/\K.y g=s1)\/(K.x g=s1/\K.y g=o)
    let E1:=K.O \ Ex
    have aX:E1⊂K.O:=wY.mpr ⟨v5,λh=>by exact(vz.mp (h.symm ▸ R)).2 (vw.mpr ⟨R,p⟩)⟩
    have b5:∀g∈E1,K.x g∈Finset.univ.erase o/\K.y g∈Finset.univ.erase o:=by
     intro g e;have l:=(vz.mp e).1;have df:=(vz.mp e).2;have bT:∀w:V,((K.x g=o/\K.y g=w)\/(K.x g=w/\K.y g=o))->False:=λw N=>by
      have da:w≠o:=λh=>M g l (N.elim (λ⟨a,b⟩=>a.trans (b.trans h |>.symm)) (λ⟨a,b⟩=>(a.trans h).trans b.symm));have dx:w≠i:=λh=>bl ⟨g,vw.mpr ⟨l,h ▸ N⟩⟩;have dw:w≠j:=λh=>bk ⟨g,vw.mpr ⟨l,h ▸ N⟩⟩;have ce:w∈C:=by
       rcases bC g l with hs | ht
       ·rcases N with⟨a,_⟩ | ⟨a,_⟩<;>[exact(W (a ▸ hs)).elim;exact a ▸ hs]
       ·rcases N with⟨_,b⟩ | ⟨_,b⟩<;>[exact b ▸ ht;exact(W (b ▸ ht)).elim]
      by_cases cF:w=s1
      ·exact df (vw.mpr ⟨l,cF ▸ N⟩)
      ·exact N.elim (λ⟨a,b⟩=>(cp w ce cF g l).1 a b) (λ⟨a,b⟩=>(cp w ce cF g l).2 a b)
     exact⟨vC.mpr ⟨λh=>bT (K.y g) (wn ⟨h,rfl⟩),vF _⟩,vC.mpr ⟨λh=>bT (K.x g) (wm ⟨rfl,h⟩),vF _⟩⟩
    exact jP K q z a8 ba r E1 Ex Ji
     (kD (vI _ _)) (Finset.univ.erase o)
     k a7 a6 (by simp) (vC.mpr ⟨G.symm,vF _⟩)
     (vC.mpr ⟨B.symm,vF _⟩)
     (vC.mpr ⟨L,vF _⟩) b5 (λg e=>(vw.mp e).2)
     (f E1 s1 aX a7 a6)
  ·push Not at bW
   exact jh K q z a8 ba r k G B bW
end MainTheorems
section CovarianceTheorem
universe u
lemma qQ {W:Type u} {E:Type*} [ZY W] [ZV W] [ZV E]
 (M:vk W E) (q:ℝ) (z:E->ℝ)
 (P B:ZW E) (hd:Disjoint P B) (hU:P∪B=M.O)
 {a b:W} (N:a≠b)
 (hB:∀g∈B,(M.x g=a/\M.y g=b)\/(M.x g=b/\M.y g=a))
 (u v:W) :
 let M0:vk W E:=⟨P,M.x,M.y⟩
 let l:vk {w:W // w≠b} E:=M0.I P a b N
 let e:=qa a b N
 let x:=(∏ g∈B,(1+z g))-1;M.vl q z=M0.vl q z+x*l.vl q z /\
 M.Z q z (λA=>M.Y A u v) =M0.Z q z (λA=>M0.Y A u v)+x*l.Z q z (λA=>l.Y A (e u) (e v)):=by
 classical
 intro M0 l e x;have n:∀c∈(aP P),∀AB∈(aP B),AB≠∅ ->M.vn (c∪AB)=l.vn c /\(M.Y (c∪AB) u v ↔ l.Y c (e u) (e v)):=λc _ AB k o=>by
  rcases v0.mpr o with⟨g0,aZ⟩;have R:=vx.mp k;have i:∀s t:W,M.Y (c∪AB) s t ↔ l.Y c (e s) (e t):=λs t=>by
   constructor
   ·rintro⟨p⟩;induction p with
    | nil=>exact .refl _
    | @cons s t _ aV _ ih =>
     rcases aV with⟨_,g,hg,he⟩;rcases vG.mp hg with aY | bb
     ·by_cases hφ:e s=e t
      ·exact hφ ▸ ih
      ·have a4:(l.s c).Adj (e s) (e t):=⟨hφ,g,aY,
        he.imp (λ⟨G,C⟩=>⟨Z6 e G,Z6 e C⟩)
         (λ⟨G,C⟩=>⟨Z6 e G,Z6 e C⟩)⟩
       exact(aR a4).trans ih
     ·have hφ:e s=e t:=by
       rcases hB g (R bb) with⟨s',t'⟩ | ⟨s',t'⟩<;>rcases he with⟨G,C⟩ | ⟨G,C⟩ <;>
        simp[e,<-G,<-C,s',t',qg,qf]
      exact hφ ▸ ih
   ·rintro⟨p⟩
    have aW:M.Y (c∪AB) a b:=by
     have L:=M.U (vP c aZ);rcases hB g0 (R aZ) with⟨s',t'⟩ | ⟨s',t'⟩<;>[exact s' ▸ t' ▸ L;exact s' ▸ t' ▸ L.symm]
    have hφ_r:∀w:W,M.Y (c∪AB) w (e w).1:=λw=>by
     by_cases aX:w=b
     ·subst aX;change(M.s (c∪AB)).Reachable w (e w).1
      rw[show (e w).1=a from by simp[e,qf]];exact aW.symm
     ·change(M.s (c∪AB)).Reachable w (e w).1
      rw[show (e w).1=w from by simp[e,qj a b N aX]]
    have hw:∀x' y':{w:W // w≠b},(l.s c).Walk x' y' ->∀V S:W,e V=x'->e S=y'->M.Y (c∪AB) V S:=by
     intro x' y' w;induction w with
     | nil=>intro V S hs ht;exact(hφ_r V).trans (by
     rw[hs.trans ht.symm];exact(hφ_r S).symm)
     | @cons x' y' _ aV _ ih =>
      intro V S hs ht;rcases aV with⟨_,g,hg,he⟩;have m:M.Y (c∪AB) (M.x g) (M.y g):=M.U (vD AB hg);rcases he with⟨G,C⟩ | ⟨G,C⟩
      ·exact(hφ_r V).trans (by
      rw[hs,<-G];exact(hφ_r _).symm) |>.trans (m.trans (ih (M.y g) S C ht))
      ·exact(hφ_r V).trans (by rw[hs,<-C];exact(hφ_r _).symm) |>.trans (m.symm.trans (ih (M.x g) S G ht))
    exact hw (e s) (e t) p s t rfl rfl
  let f:(aN (M.s (c∪AB)))->(aN (l.s c)) :=
   xn (λw=>(aO (l.s c)) (e w))
    (λs t L=>ZS.eq.mpr ((i s t).mp L))
  have a3:wH f:=⟨
   λc1 c2 bd=>by
    induction c1 using ZS.ind with | _ s =>
    induction c2 using ZS.ind with | _ t =>exact ZS.eq.mpr ((i s t).mpr (ZS.eq.mp bd)),
   λd=>by induction d using ZS.ind with | _ w =>obtain⟨s,rfl⟩:=qd a b N w;exact⟨(aO (M.s (c∪AB))) s,rfl⟩⟩
  exact⟨by unfold vn;rw[wP (wD f a3)],i u v⟩
 constructor
 ·unfold vl Z;rw[vT,vT,vT]
  change ∑ A∈(aP M.O),_=∑ c∈(aP P),_+x*∑ c∈(aP P),_;rw[<- hU,qc hd,vK,<-vO];refine vy rfl λc r=>?_;rw[<- v7 _ _ (vV B),kh];congr 1;rw[show x*l.w q z c=(∑ AB∈(aP B).erase ∅,∏ g∈AB,z g)*l.w q z c by
   rw[qh],kb]
  refine vy rfl λAB k=>?_;have j:=(vC.mp k).2;have o:=(vC.mp k).1;unfold w;rw[(n c r AB j o).1,v4 (hd.mono (vx.mp r) (vx.mp j))];ring
 ·unfold Z;rw[vE,vE,vE]
  change ∑ A∈(aP M.O),_=∑ c∈(aP P),_+x*∑ c∈(aP P),_;rw[<- hU,qc hd,vK,<-vO];refine vy rfl λc r=>?_;rw[<- v7 _ _ (vV B),kh];congr 1;rw[show x*_=(∑ AB∈(aP B).erase ∅,∏ g∈AB,z g)*_ by
   rw[qh],kb]
  refine vy rfl λAB k=>?_;have j:=(vC.mp k).2;have o:=(vC.mp k).1;have aU:=n c r AB j o;have ba:M.w q z (c∪AB)=(∏ g∈AB,z g)*l.w q z c:=by
   unfold w;rw[aU.1,v4 (hd.mono (vx.mp r) (vx.mp j))];ring
  by_cases L:l.Y c (e u) (e v)
  ·rw[Jf (aU.2.mpr L),Jf L,ba]
  ·rw[Je (mt aU.2.mp L),Je L,Vt]
private def qM {V:Type u} [ZV V] (a b:V) (c:a≠b) :
 {v:V // v≠b} ≃ {v:V // v≠a} where
 toFun x:=if e:x.1=a then ⟨b,c.symm⟩ else ⟨x.1,e⟩;invFun y:=if d:y.1=b then ⟨a,c⟩ else ⟨y.1,d⟩;left_inv x:=by
  apply wo;by_cases e:x.1=a<;>simp[e,x.2]
 right_inv y:=by apply wo;by_cases d:y.1=b<;>simp[d,y.2]
lemma zk {V:Type u} [ZV V] (a b:V) (c:a≠b) (x:V) :
 qM a b c (qa a b c x)=qa b a c.symm x:=by
 apply wo;by_cases d:x=b
 ·subst d;dsimp[qM,qa];rw[dif_pos rfl,dif_pos rfl,dif_neg c.symm]
 ·by_cases e:x=a
  ·subst e;dsimp[qM,qa];rw[dif_neg c,dif_pos rfl]
  ·dsimp[qM,qa];rw[dif_neg d,dif_neg e]
lemma zF {V:Type u} {E:Type*} [ZY V] [ZV V] [ZV E]
 (M:vk V E) (E':ZW E) (q:ℝ) (z:E->ℝ) (a b:V) (c:a≠b) (u v:V) :
 (M.I E' a b c).vm q z (λA=>(M.I E' a b c).Y A
  (qa a b c u) (qa a b c v)) =
  (M.I E' b a c.symm).vm q z (λA=>(M.I E' b a c.symm).Y A
   (qa b a c.symm u) (qa b a c.symm v)):=by
 let e:=qM a b c
 have d:=zk a b c;have f:=qX (M.I E' a b c) (M.I E' b a c.symm) e rfl
  (λg=>(d (M.x g)).symm) (λg=>(d (M.y g)).symm) q z
  (λA=>(M.I E' a b c).Y A (qa a b c u) (qa a b c v))
 rw[f];unfold vm;congr 1;unfold Z;congr 1;ext A;simp only[vw,Js];intro _;rw[<- d u,<-d v];exact(qT (M.I E' a b c) (M.I E' b a c.symm) e
  (λg=>(d (M.x g)).symm) (λg=>(d (M.y g)).symm) A _ _).symm
lemma je {V:Type u} [ZV V] (a b c:V)
 (f:a≠c) (m:b≠c) (n:b≠a) :
 let d:=qa a c f
 have e:d b≠d a:=λh=>by rcases (qb a c f b a).mp h with h | ⟨_,j⟩ | ⟨k,_⟩ <;>[exact n h;exact f j;exact m k]
 let g:=λv=>qa (d b) (d a) e (d v)
 (∀u v:V,g u=g v ↔ u=v\/(u∈({c,a,b}:ZW V)/\v∈({c,a,b}:ZW V))) /\
 xl g:=by
 intro d e g;refine⟨λu v=>⟨λl=>?_,λh=>?_⟩,λz'=>by
 obtain⟨y',rfl⟩:=qd (d b) (d a) e z';obtain⟨x',rfl⟩:=qd a c f y';exact⟨x',rfl⟩⟩
 ·rcases (qb (d b) (d a) e (d u) (d v)).mp l with h | ⟨k,j⟩ | ⟨k,j⟩
  ·rcases (qb a c f u v).mp h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp
  ·exact wm ⟨by
  rcases (qb a c f u b).mp k with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩<;>simp,by rcases (qb a c f v a).mp j with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩<;>simp⟩
  ·exact wm ⟨by
 rcases (qb a c f u a).mp k with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩<;>simp,by rcases (qb a c f v b).mp j with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩<;>simp⟩
 ·rcases h with rfl | ⟨q,p⟩;· rfl
  have o:∀w∈({c,a,b}:ZW V),g w=g c:=λw i=>by
   simp only[vX,vW] at i;rcases i with i | i | i<;>rw[i]
   ·show qa (d b) (d a) e (d a)=qa (d b) (d a) e (d c)
    rw[show d c=d a by simp[d,qg,qf]]
   ·show qa (d b) (d a) e (d b)=qa (d b) (d a) e (d c)
    rw[show d c=d a by simp[d,qg,qf]];simp[qg,qf]
  exact(o u q).trans (o v p).symm
lemma zG {V:Type u} {E:Type*} [ZY V] [ZV V] [ZV E]
 (K:vk V E) (E':ZW E) (c:E'⊆K.O) (q:ℝ) (z:E->ℝ)
 (l:∀g∈K.O,0<=z g)
 (b:∀g∈K.O \ E',K.x g=K.y g) (u v:V) :
 let d:vk V E:=⟨E',K.x,K.y⟩;K.vm q z (λA=>K.Y A u v)=d.vm q z (λA=>d.Y A u v):=by
 intro d;exact zd K q z l E' c b _ λk _ o i=>by
  have f:K.s (k∪o)=d.s k:=by
   ext x y;simp only[s,d];refine⟨λ⟨a,g,h,e⟩=>(vG.mp h).elim (λn=>⟨a,g,n,e⟩) (λm=>by
    have j:=b g (vx.mp i m);exact(a (e.elim (λ⟨p,r⟩=>p.symm.trans (j.trans r)) (λ⟨p,r⟩=>(p.symm.trans (j.trans r)).symm))).elim),
    λ⟨a,g,h,e⟩=>⟨a,g,vD _ h,e⟩⟩
  unfold Y;rw[f];rfl
lemma za {V:Type u} {E:Type*} [ZY V] [ZV V] [ZV E]
 (M:vk V E) (q:ℝ) (z:E->ℝ) (e:E) (c:M.x e≠M.y e)
 (a b:V) (d:a≠b)
 (f:(M.x e=a/\M.y e=b)\/(M.x e=b/\M.y e=a))
 (u v:V) :
 (M.K e c).vm q z (λA=>(M.K e c).Y A
  (qa (M.x e) (M.y e) c u) (qa (M.x e) (M.y e) c v)) =
  (M.I (M.O.erase e) a b d).vm q z (λA=>(M.I (M.O.erase e) a b d).Y A
   (qa a b d u) (qa a b d v)):=by
 rcases f with⟨h,g⟩ | ⟨h,g⟩
 ·subst h g;rfl
 ·subst h g;exact zF M (M.O.erase e) q z _ _ c u v
lemma qW {V:Type u} {E:Type*} [ZY V] [ZV V] [ZV E]
 (M:vk V E) (q:ℝ) (z:E->ℝ) (m:∀g∈M.O,0<=z g)
 (B:ZW E) (e:E) (i:e∈B) (_hBM:B⊆M.O)
 (d:M.x e≠M.y e) (a b:V) (c:a≠b)
 (l:∀g∈B,(M.x g=a/\M.y g=b)\/(M.x g=b/\M.y g=a))
 (u v:V) :
 let k:vk V E:=⟨M.O \ B,M.x,M.y⟩
 (M.K e d).vm q z (λA=>(M.K e d).Y A
  (qa (M.x e) (M.y e) d u) (qa (M.x e) (M.y e) d v)) =
  (k.I (M.O \ B) a b c).vm q z (λA=>(k.I (M.O \ B) a b c).Y A
   (qa a b c u) (qa a b c v)):=by
 intro k;rw[za M q z e d a b c (l e i) u v];exact zG (M.I (M.O.erase e) a b c) (M.O \ B)
  (λg f=>vC.mpr ⟨λh=>(vz.mp f).2 (h ▸ i),(vz.mp f).1⟩)
  q z (λg f=>m g (vL f))
  (λg f=>by
   have j:g∈B:=by
    have o:=(vC.mp (vz.mp f).1).2;by_contra n;exact(vz.mp f).2 (vz.mpr ⟨o,n⟩)
   change qa a b c (M.x g)=qa a b c (M.y g);rcases l g j with⟨s,t⟩ | ⟨s,t⟩<;>simp[s,t,qg,qf])
  (qa a b c u) (qa a b c v)
set_option maxHeartbeats 400000 in
lemma jl {V:Type u} {E:Type*} [ZY V] [ZV V] [ZV E]
 (K:vk V E) (q:ℝ) (z:E->ℝ) (bs:0<q) (cP:q<1)
 (hz:∀g∈K.O,0<z g) {i j o:V} (dw:i≠j) (bW:o≠i) (b4:o≠j)
 (r:∀g∈K.O,K.x g≠K.y g)
 (c9:∀g∈K.O,¬ ((K.x g=o/\K.y g=i)\/(K.x g=i/\K.y g=o)))
 (c8:∀g∈K.O,¬ ((K.x g=o/\K.y g=j)\/(K.x g=j/\K.y g=o)))
 (fp:IsTriCactus ((qo K).induce {v:V | v≠i/\v≠j}))
 (fg:∃g∈K.O,K.x g=o\/K.y g=o) :
 ∃(e:E) (_he:e∈K.O) (ct:K.x e≠K.y e),((K.x e=o/\K.y e≠i/\K.y e≠j)\/(K.y e=o/\K.x e≠i/\K.x e≠j)) /\
  (K.D e).vm q z (λA=>(K.D e).Y A i j) <=
   (K.K e ct).vm q z
    (λA=>(K.K e ct).Y A (qa (K.x e) (K.y e) ct i)
     (qa (K.x e) (K.y e) ct j)):=by
 classical
 have aU:∀g∈K.O,0<=z g:=λg m=>(hz g m).le;have bp:∀(Z0 Z1 N0 N1 c:ℝ),0<Z0->0<Z1->0<=c ->N0/Z0<=N1/Z1->(N0+c*N1)/(Z0+c*Z1)<=N1/Z1:=λZ0 Z1 N0 N1 c f9 fl hc fY=>by rw[Jo (by nlinarith) fl];rw[Jo f9 fl] at fY;nlinarith
 rcases fg with⟨e0,ba,eL⟩;have ee:∃P:V,P≠o/\P≠i/\P≠j /\((K.x e0=o/\K.y e0=P)\/(K.x e0=P/\K.y e0=o)):=by
  rcases eL with hs | ht
  ·refine⟨K.y e0,λh=>r e0 ba (hs.trans h.symm),λh=>c9 e0 ba (wn ⟨hs,h⟩),λh=>c8 e0 ba (wn ⟨hs,h⟩),wn ⟨hs,rfl⟩⟩
  ·refine⟨K.x e0,λh=>r e0 ba (h.trans ht.symm),λh=>c9 e0 ba (wm ⟨h,ht⟩),λh=>c8 e0 ba (wm ⟨h,ht⟩),wm ⟨rfl,ht⟩⟩
 rcases ee with⟨P,t,be,bd,G⟩;let S:Set V:={v:V | v≠i/\v≠j}
 let H:=(qo K).induce S
 let oH:S:=⟨o,bW,b4⟩
 let eS:S:=⟨P,be,bd⟩
 let Ho:=H.induce {w:S | w≠oH}
 let cn:{w:S | w≠oH}:=⟨eS,λh=>t (Z6 wp h)⟩
 let C:ZW V:=Finset.univ.filter λv=>∃(hv:v∈S) (cO:(⟨v,hv⟩:S)≠oH),Ho.Reachable cn ⟨⟨v,hv⟩,cO⟩
 have bD:P∈C:=vw.mpr ⟨vF _,⟨be,bd⟩,λh=>t (Z6 wp h),.refl _⟩;have bg:o∉C:=λhm=>by rcases (vw.mp hm).2 with⟨_,cO,_⟩;exact cO rfl
 have bv:i∉C:=λhm=>by rcases (vw.mp hm).2 with⟨hv,_,_⟩;exact hv.1 rfl
 have bu:j∉C:=λhm=>by rcases (vw.mp hm).2 with⟨hv,_,_⟩;exact hv.2 rfl
 let EC:=K.O.filter λg=>K.x g∈C\/K.y g∈C
 let R:=K.O \ EC
 have d4:∀g∈EC,K.x g∈C∪{i,j,o}/\K.y g∈C∪{i,j,o}:=by
  intro g m;rcases vw.mp m with⟨a9,bE⟩;have bU:∀x y:V,((K.x g=x/\K.y g=y)\/(K.x g=y/\K.y g=x)) ->x∈C->y∈C∪{i,j,o}:=λx y bB fJ=>by
   by_cases cN:y=i;· simp[cN]
   by_cases cM:y=j;· simp[cM]
   by_cases dB:y=o;· simp[dB]
   have ct:x≠y:=λh=>by subst h;rcases bB with⟨a,b⟩ | ⟨a,b⟩<;>exact r g a9 (a.trans b.symm)
   rcases (vw.mp fJ).2 with⟨eY,eX,eB⟩;exact vD _ (vw.mpr ⟨vF _,⟨cN,cM⟩,λh=>dB (Z6 wp h),eB.trans (ws ⟨ct,g,a9,bB⟩)⟩)
  rcases bE with h1 | h2
  ·exact⟨vD _ h1,bU _ _ (wn ⟨rfl,rfl⟩) h1⟩
  ·exact⟨bU _ _ (wm ⟨rfl,rfl⟩) h2,vD _ h2⟩
 have bl:∀g∈R,K.x g∈wq \ C/\K.y g∈wq \ C:=λg m=>by
  have fd:¬ (K.x g∈C\/K.y g∈C):=λh'=>(vz.mp m).2 (vw.mpr ⟨(vz.mp m).1,h'⟩);push Not at fd;simp[fd]
 have cD:∀E':ZW E,E'⊆K.O->IsTriCactus ((qo (⟨E',K.x,K.y⟩:vk V E)).induce S) :=λE' cZ=>qB (λ_ _ cB=>qu K cZ cB) fp
 have bk:∀(E':ZW E) (s:V),E'⊆K.O->s≠i->s≠j ->jQ ⟨E',K.x,K.y⟩ q z i j s dw :=
  λE' s cZ fT fS=>z2 E'.card ⟨E',K.x,K.y⟩ q z i j s dw Jk bs cP
   (λg m=>hz g (cZ m)) fT fS (cD E' cZ)
 have b9:∀B:ZW E,B⊆K.O->0<=(∏ g∈B,(1+z g))-1:=λB cg=>by
  have eI:(1:ℝ)<=∏ g∈B,(1+z g):=xf λg m=>by linarith [hz g (cg m)]
  linarith
 have aX:∀(eA:E) (B:ZW E),eA∈B->B⊆K.O ->Disjoint (K.O \ B) (B.erase eA)/\(K.O \ B)∪B.erase eA=(K.D eA).O :=
  λeA B f0 cg=>⟨Ji.mono_right (kf _ _),by
   ext g;simp only[vG,vz,vC,D];exact⟨λh=>h.elim (λ⟨m,hn⟩=>⟨λhe=>hn (he ▸ f0),m⟩) (λ⟨hn,m⟩=>⟨hn,cg m⟩),λ⟨hn,m⟩=>if hb:g∈B then wm ⟨hn,hb⟩ else wn ⟨m,hb⟩⟩⟩
 have c7:∀(B:ZW E),(aQ B)->B⊆K.O->0<(∏ g∈B,(1+z g))-1 :=
  λB ⟨g0,eJ⟩ cg=>by
   have h1':1+z g0<=∏ g∈B,(1+z g):=by
    rw[<- QH B (λg=>1+z g) eJ];have eI:(1:ℝ)<=∏ g∈B.erase g0,(1+z g) :=xf λg m=>by linarith [hz g (cg (vL m))]
    nlinarith [hz g0 (cg eJ),eI]
   linarith [hz g0 (cg eJ)]
 by_cases el:∃s2∈C,s2≠P/\∃g∈K.O,(K.x g=o/\K.y g=s2)\/(K.x g=s2/\K.y g=o)
 ·rcases el with⟨s2,cq,bC,g2,b5,a6⟩
  rcases (vw.mp cq).2 with⟨bc,en,ds⟩;have N:s2≠o:=λh=>en (wo h);let eR:S:=⟨s2,bc⟩
  let dz:{w:S | w≠oH}:=⟨eR,en⟩
  have du:H.Adj oH eS:=⟨t.symm,e0,ba,G⟩;have dt:H.Adj oH eR:=⟨N.symm,g2,b5,a6⟩;have cp:=qY fp oH cn dz (λh=>bC (Z6 (λx=>x.1.1) h.symm))
   ds du dt
  let Ex:=K.O.filter λg=>(K.x g=o/\K.y g=P)\/(K.x g=P/\K.y g=o)
  let Ey:=K.O.filter λg=>(K.x g=o/\K.y g=s2)\/(K.x g=s2/\K.y g=o)
  let Ez:=K.O.filter λg=>(K.x g=P/\K.y g=s2)\/(K.x g=s2/\K.y g=P)
  have ek:(aQ Ex):=⟨e0,vw.mpr ⟨ba,G⟩⟩;have ej:(aQ Ey):=⟨g2,vw.mpr ⟨b5,a6⟩⟩;have cH:Ex⊆EC:=λg m=>vw.mpr ⟨(vw.mp m).1,(vw.mp m).2.elim (λ⟨_,b⟩=>wm (b ▸ bD)) (λ⟨a,_⟩=>wn (a ▸ bD))⟩
  have cE:Ey⊆EC:=λg m=>vw.mpr ⟨(vw.mp m).1,(vw.mp m).2.elim (λ⟨_,b⟩=>wm (b ▸ cq)) (λ⟨a,_⟩=>wn (a ▸ cq))⟩
  have d3:Ez⊆EC:=λg m=>vw.mpr ⟨(vw.mp m).1,(vw.mp m).2.elim (λ⟨a,_⟩=>wn (a ▸ bD)) (λ⟨_,b⟩=>wm (b ▸ bD))⟩
  have cu:Disjoint Ex Ey:=wZ.mpr λg _ h1 h2=>by
   rcases h1 with⟨a,b⟩ | ⟨a,b⟩<;>rcases h2 with⟨c,d⟩ | ⟨c,d⟩
   ·exact bC (d.symm.trans b)
   ·exact t (b.symm.trans d)
   ·exact t (a.symm.trans c)
   ·exact bC (c.symm.trans a)
  have ca:=c7 Ex ek (vI _ _);have b8:=c7 Ey ej (vI _ _);let x:=(∏ g∈Ex,(1+z g))-1
  let y:=(∏ g∈Ey,(1+z g))-1
  let gd:=Ho.deleteEdges {s(cn,dz)}
  let C1:ZW V:=C.filter λv=>∃(hv:v∈S) (cO:(⟨v,hv⟩:S)≠oH),gd.Reachable cn ⟨⟨v,hv⟩,cO⟩
  let C2:ZW V:=C \ C1
  have dF:P∈C1:=vw.mpr ⟨bD,⟨be,bd⟩,λh=>t (Z6 wp h),.refl _⟩;have dE:s2∈C2:=vz.mpr ⟨cq,λhm=>by rcases (vw.mp hm).2 with⟨_,_,hr⟩;exact cp.2.1 hr⟩
  let n:=K.O \ (Ex∪Ey)
  let a3:vk V E:=⟨n,K.x,K.y⟩
  let bz:=a3.I n P o t
  let a4:=a3.I n s2 o N
  let L:=qa P o t
  let f:=qa s2 o N
  have cc:L s2≠L P:=λh=>by
   rcases (qb P o t s2 P).mp h with h | ⟨_,h2⟩ | ⟨h1,_⟩
   ·exact bC h
   ·exact t h2
   ·exact N h1
  let bm:=bz.I n (L s2) (L P) cc
  have dU:0<a3.vl q z:=a3.Q q z bs (λg m=>aU g (vz.mp m).1);have dS:0<bz.vl q z:=bz.Q q z bs (λg m=>aU g (vz.mp m).1);have dT:0<a4.vl q z:=a4.Q q z bs (λg m=>aU g (vz.mp m).1);have cS:0<bm.vl q z:=bm.Q q z bs (λg m=>aU g (vz.mp m).1);let cJ:=a3.vl q z;let ch:=bz.vl q z;let ck:=a4.vl q z;let bx:=bm.vl q z
  let dp:=a3.vm q z (λA=>a3.Y A i j)
  let dm:=bz.vm q z (λA=>bz.Y A (L i) (L j))
  let dn:=a4.vm q z (λA=>a4.Y A (f i) (f j))
  let bA:=qa (L s2) (L P) cc
  let b7:=bm.vm q z (λA=>bm.Y A (bA (L i)) (bA (L j)))
  let bn:=EC \ (Ex∪Ey)
  have bG:∀g∈bn,K.x g∈C∪{i,j}/\K.y g∈C∪{i,j}:=λg m=>by
   rcases vz.mp m with⟨ce,bt⟩;have a9:=(vw.mp ce).1;have bO:∀w,((K.x g=o/\K.y g=w)\/(K.x g=w/\K.y g=o))->False:=λw bQ=>by
    have dC:w≠o:=λh=>r g a9 (bQ.elim (λ⟨a,b⟩=>a.trans (b.trans h |>.symm)) (λ⟨a,b⟩=>(a.trans h).trans b.symm));have ec:w∈C:=by
     rcases (vw.mp ce).2 with hs | ht
     ·rcases bQ with⟨a,_⟩ | ⟨a,_⟩<;>[exact(bg (a ▸ hs)).elim;exact a ▸ hs]
     ·rcases bQ with⟨_,b⟩ | ⟨_,b⟩<;>[exact b ▸ ht;exact(bg (b ▸ ht)).elim]
    rcases (vw.mp ec).2 with⟨fO,e4,fK⟩;rcases cp.2.2 ⟨⟨w,fO⟩,e4⟩ fK ⟨dC.symm,g,a9,bQ⟩ with h1 | h2
    ·have fQ:w=P:=Z6 (λu=>u.1.1) h1
     exact bt (vD _ (vw.mpr ⟨a9,fQ ▸ bQ⟩))
    ·have fP:w=s2:=Z6 (λu=>u.1.1) h2
     exact bt (vP _ (vw.mpr ⟨a9,fP ▸ bQ⟩))
   have eo:K.x g≠o/\K.y g≠o:=⟨λhs=>bO _ (wn ⟨hs,rfl⟩),λht=>bO _ (wm ⟨rfl,ht⟩)⟩;have hv:=d4 g ce;exact⟨by simp[eo.1] at hv ⊢;exact hv.1,by simp[eo.2] at hv ⊢;exact hv.2⟩
  have es:Disjoint bn R:=vM.mpr λg h1 h2 =>
   (vz.mp h2).2 (vz.mp h1).1
  have eu:bn∪R=n:=by
   ext g;simp only[bn,R,n,vG,vz];constructor
   ·rintro(⟨h1,h2⟩ | ⟨h1,h2⟩)
    ·exact⟨(vw.mp h1).1,h2⟩
    ·exact⟨h1,λhx=>h2 (v3 cH cE (vG.mpr hx))⟩
   ·rintro⟨a9,bt⟩;by_cases hc:g∈EC;exact wn ⟨hc,bt⟩;exact wm ⟨a9,hc⟩
  have dZ:=bk bn P (v5.trans (vI _ _)) be bd;have dY:=bk bn s2 (v5.trans (vI _ _)) bc.1 bc.2;have di:=bk R o v5 bW b4;have dJ:dp<=dm:=q9 a3 q z bs cP (λg m=>aU g (vz.mp m).1)
   bn R es eu (C∪{i,j}) (wq \ C)
   (by ext v;by_cases hv:v∈C<;>simp[hv]) bG bl dw
   (by ext v;simp[bv,bu]) (vD _ bD) be bd
   (vz.mpr ⟨vF _,bg⟩) bW b4 dZ di
  have dK:dp<=dn:=q9 a3 q z bs cP (λg m=>aU g (vz.mp m).1)
   bn R es eu (C∪{i,j}) (wq \ C)
   (by ext v;by_cases hv:v∈C<;>simp[hv]) bG bl dw
   (by ext v;simp[bv,bu]) (vD _ cq) bc.1 bc.2
   (vz.mpr ⟨vF _,bg⟩) bW b4 dY di
  let E1:=(bn \ Ez).filter λg=>K.x g∈C1\/K.y g∈C1
  let E2:=(bn \ Ez) \ E1
  have cf:∀g∈E1,K.x g∈C1∪{i,j}/\K.y g∈C1∪{i,j}:=λg m=>by
   rcases vw.mp m with⟨dR,bE⟩;have ep:=(vz.mp dR).1;have ce:=(vz.mp ep).1;have a9:=(vw.mp ce).1;have cs:¬ ((K.x g=P/\K.y g=s2)\/(K.x g=s2/\K.y g=P)) :=λh'=>(vz.mp dR).2 (vw.mpr ⟨a9,h'⟩)
   have hv:=bG g ep;have bU:∀x y:V,((K.x g=x/\K.y g=y)\/(K.x g=y/\K.y g=x)) ->x∈C1->y∈C1∪{i,j}:=λx y bB eD=>by
    by_cases cN:y=i;· simp[cN]
    by_cases cM:y=j;· simp[cM]
    have eU:y∈C:=by
     have:=bB.elim (λ⟨_,b⟩=>b ▸ hv.2) (λ⟨a,_⟩=>a ▸ hv.1)
     simp[cN,cM] at this;exact this
    have ct:x≠y:=λh=>by subst h;rcases bB with⟨a,b⟩ | ⟨a,b⟩<;>exact r g a9 (a.trans b.symm)
    rcases (vw.mp eD).2 with⟨eY,eX,eB⟩;have dB:y≠o:=λh=>bg (h ▸ eU);have fX:s((⟨⟨x,eY⟩,eX⟩:{w:S | w≠oH}),⟨⟨y,cN,cM⟩,λh=>dB (Z6 wp h)⟩)≠s(cn,dz):=by
     intro e8;rcases xg.mp e8 with⟨a,b⟩ | ⟨a,b⟩
     ·have eE:x=P:=Z6 (λu=>u.1.1) a
      have ez:y=s2:=Z6 (λu=>u.1.1) b;exact cs (by subst eE ez;exact bB)
     ·have eE:x=s2:=Z6 (λu=>u.1.1) a
      have ez:y=P:=Z6 (λu=>u.1.1) b;exact cs (by subst eE ez;exact bB.symm)
    exact vD _ (vw.mpr ⟨eU,⟨cN,cM⟩,λh=>dB (Z6 wp h),eB.trans (ws (xO.mpr ⟨⟨ct,g,a9,bB⟩,by simp[fX]⟩))⟩)
   rcases bE with h1 | h2
   ·exact⟨vD _ h1,bU _ _ (wn ⟨rfl,rfl⟩) h1⟩
   ·exact⟨bU _ _ (wm ⟨rfl,rfl⟩) h2,vD _ h2⟩
  have d5:∀g∈E2,K.x g∈C2∪{i,j}/\K.y g∈C2∪{i,j}:=λg m=>by
   have dR:=(vz.mp m).1;have dN:¬ (K.x g∈C1\/K.y g∈C1):=λh'=>(vz.mp m).2 (vw.mpr ⟨dR,h'⟩);push Not at dN;have hv:=bG g (vz.mp dR).1;exact⟨by rcases vG.mp hv.1 with h | h;exact vD _ (vz.mpr ⟨h,dN.1⟩);exact vP _ h,by rcases vG.mp hv.2 with h | h;exact vD _ (vz.mpr ⟨h,dN.2⟩);exact vP _ h⟩
  have hdEz:Disjoint (n \ Ez) Ez:=Ji;have bY:Ez⊆n:=λg m=>vz.mpr ⟨(vw.mp m).1,λhm=>by
   have eb:=(vw.mp m).2;rcases vG.mp hm with hx | hy
   ·rcases (vw.mp hx).2 with⟨c,d⟩ | ⟨c,d⟩<;>rcases eb with⟨a,b⟩ | ⟨a,b⟩
    ·exact t (a.symm.trans c)
    ·exact N (a.symm.trans c)
    ·exact N (b.symm.trans d)
    ·exact t (b.symm.trans d)
   ·rcases (vw.mp hy).2 with⟨c,d⟩ | ⟨c,d⟩<;>rcases eb with⟨a,b⟩ | ⟨a,b⟩
    ·exact t (a.symm.trans c)
    ·exact N (a.symm.trans c)
    ·exact N (b.symm.trans d)
    ·exact t (b.symm.trans d)⟩
  have bX:∀(eA:E) (sA sB:V) (CA CB:ZW V) (EA EB:ZW E),eA∈K.O->eA∈Ex∪Ey->((K.x eA=o/\K.y eA=sA)\/(K.x eA=sA/\K.y eA=o)) ->∀(aZ:sA≠o) (bM:sB≠o) (em:sA≠sB),sA≠i->sA≠j->sB≠i->sB≠j ->CA∪CB=C->Disjoint CA CB->sA∈CA->sB∈CB ->(∀g∈EA,K.x g∈CA∪{i,j}/\K.y g∈CA∪{i,j}) ->(∀g∈EB,K.x g∈CB∪{i,j}/\K.y g∈CB∪{i,j}) ->Disjoint (R∪EA) EB->(R∪EA)∪EB=n \ Ez ->(∀g∈Ez,(K.x g=sA/\K.y g=sB)\/(K.x g=sB/\K.y g=sA)) ->
   let GA:=a3.I n sA o aZ
   let k:=qa sA o aZ
   have bI:k sB≠k sA:=λh=>by
    rcases (qb sA o aZ sB sA).mp h with h | ⟨_,h2⟩ | ⟨h1,_⟩
    ·exact em h.symm
    ·exact aZ h2
    ·exact bM h1
   let dx:=GA.I n (k sB) (k sA) bI
   let a7:=qa (k sB) (k sA) bI;GA.vm q z (λA=>GA.Y A (k i) (k j)) <=dx.vm q z (λA=>dx.Y A (a7 (k i)) (a7 (k j))):=by
   intro eA sA sB CA CB EA EB er eg bj aZ bM em bV b6 c6 c5 d6 fs dD eG ex ew fh cC cX GA k bI dx a7;have bY:Ez⊆n:=λg m=>vz.mpr ⟨(vw.mp m).1,λhm=>by
    have eb:=cX g m;have bO:∀w:V,((K.x g=o/\K.y g=w)\/(K.x g=w/\K.y g=o))->False:=λw hw=>by
     rcases hw with⟨c,_⟩ | ⟨_,d⟩<;>rcases eb with⟨a,b⟩ | ⟨a,b⟩
     ·exact aZ (a.symm.trans c)
     ·exact bM (a.symm.trans c)
     ·exact bM (b.symm.trans d)
     ·exact aZ (b.symm.trans d)
    exact(vG.mp hm).elim
     (λhx=>bO _ (vw.mp hx).2) (λhy=>bO _ (vw.mp hy).2)⟩
   let a5:vk {v:V // v≠o} E:=⟨n \ Ez,GA.x,GA.y⟩
   have hφA_ij:k i≠k j:=λh=>by rcases (qb sA o aZ i j).mp h with h | ⟨h1,_⟩ | ⟨h1,_⟩<;>[exact dw h;exact bV h1.symm;exact bW h1.symm]
   have hφA_n:∀w:V,w≠i->w≠j->w≠o->k w≠k i/\k w≠k j:=λw fN fM dC =>
    ⟨λh=>by rcases (qb sA o aZ w i).mp h with h | ⟨_,h2⟩ | ⟨h1,_⟩<;>[exact fN h;exact bW h2.symm;exact dC h1],λh=>by rcases (qb sA o aZ w j).mp h with h | ⟨_,h2⟩ | ⟨h1,_⟩<;>[exact fM h;exact b4 h2.symm;exact dC h1]⟩
   have dh:IsTriCactus ((qo GA).induce {w:{v:V // v≠o} | w≠k i/\w≠k j}):=by
    let Ke:vk V E:=⟨insert eA n,K.x,K.y⟩
    have d0:insert eA n⊆K.O:=wc er v5;have bL:K.x eA≠K.y eA:=r eA er;have fb:K.x eA≠i:=bj.elim (λ⟨a,_⟩=>a ▸ bW) (λ⟨a,_⟩=>a ▸ bV);have fa:K.x eA≠j:=bj.elim (λ⟨a,_⟩=>a ▸ b4) (λ⟨a,_⟩=>a ▸ b6);have e7:K.y eA≠i:=bj.elim (λ⟨_,b⟩=>b ▸ bV) (λ⟨_,b⟩=>b ▸ bW);have e6:K.y eA≠j:=bj.elim (λ⟨_,b⟩=>b ▸ b6) (λ⟨_,b⟩=>b ▸ b4);have eM:=q4 Ke eA bL fb fa e7 e6 (vZ _ _)
     (cD (insert eA n) d0)
    have ed:n⊆(insert eA n).erase eA:=λg m =>
     vC.mpr ⟨λhe=>(vz.mp m).2 (he ▸ eg),w9 m⟩
    have fe:∀(eV:{v:V // v≠o} ≃ {v:V // v≠K.y eA}),(∀v:V,eV (k v)=qa (K.x eA) (K.y eA) bL v) ->IsTriCactus ((qo GA).induce {w:{v:V // v≠o} | w≠k i/\w≠k j}):=λeV bw=>by
     intro u p hp;let fV:(qo GA).induce {w | w≠k i/\w≠k j} →g
      (qo (Ke.K eA bL)).induce {w | w≠qa (K.x eA) (K.y eA) bL i /\w≠qa (K.x eA) (K.y eA) bL j} :=
      ⟨λw=>⟨eV w.1,λh=>w.2.1 (eV.injective (h.trans (bw i).symm)),λh=>w.2.2 (eV.injective (h.trans (bw j).symm))⟩,
       λ{x y} ⟨bB,g,m,bE⟩=>⟨λh=>bB (eV.injective h),g,ed m,
        bE.imp (λ⟨p1,p2⟩=>⟨(bw (K.x g)).symm.trans (Z6 eV p1),(bw (K.y g)).symm.trans (Z6 eV p2)⟩)
         (λ⟨p1,p2⟩=>⟨(bw (K.x g)).symm.trans (Z6 eV p1),(bw (K.y g)).symm.trans (Z6 eV p2)⟩)⟩⟩
     simpa using eM _ (p.map fV) (hp.map λ_ _ h=>wo (eV.injective (Z6 wp h)))
    rcases bj with⟨ha,hb⟩ | ⟨ha,hb⟩
    ·exact fe ((qM sA o aZ).trans (xU λv=>by rw[hb])) λv=>by
      apply wo;have h1:=Z6 wp (zk sA o aZ v);have h2:(qa o sA aZ.symm v).1=(qa (K.x eA) (K.y eA) bL v).1:=by
       by_cases e5:v=sA
       ·subst e5;simp[qa,ha,hb]
       ·simp[qa,hb,e5]
      exact h1.trans h2
    ·exact fe (xU λv=>by rw[hb]) λv=>by apply wo;by_cases cO:v=o<;>simp[k,ha,hb,qa,cO]
   let W1:=((wq \ C)∪CA).image k
   let W2:=(CB∪{i,j}).image k
   have fm:W1∪W2=wq:=by
    ext p;simp only[vF,iff_true];rw[<- kx];rcases qd sA o aZ p with⟨v,rfl⟩;refine vB _ ?_;by_cases hv:v∈C
    ·rcases vG.mp (d6.symm ▸ hv) with h | h
     ·exact vD _ (vP _ h)
     ·exact vP _ (vD _ h)
    ·exact vD _ (vD _ (vz.mpr ⟨vF _,hv⟩))
   have fn:W1∩W2={k i,k j}:=by
    ext p;simp only[W1,W2,vJ,vH,vX,vW];constructor
    ·rintro⟨⟨x1,eD,rfl⟩,⟨x2,eC,eK⟩⟩
     have e1:x2∉CA:=λh=>by
      rcases vG.mp eC with h' | h';exact vM.mp fs h h'
      simp at h';rcases h' with rfl | rfl<;>[exact bv (d6 ▸ vD _ h);exact bu (d6 ▸ vD _ h)]
     have eZ:x2≠o:=λh=>by subst h;rcases vG.mp eC with h' | h';exact bg (d6 ▸ vP _ h');simp[bW,b4] at h'
     have e2:x2≠sA:=λh=>e1 (h ▸ dD);rcases (qb sA o aZ x2 x1).mp eK with rfl | ⟨h,_⟩ | ⟨h,_⟩
     ·rcases vG.mp eD with h1 | h1<;>rcases vG.mp eC with h2 | h2
      ·exact((vz.mp h1).2 (d6 ▸ vP _ h2)).elim
      ·simp at h2;rcases h2 with rfl | rfl<;>simp
      ·exact(vM.mp fs h1 h2).elim
      ·simp at h2;rcases h2 with rfl | rfl<;>simp
     ·exact(e2 h).elim
     ·exact(eZ h).elim
    ·rintro(rfl | rfl)
     ·exact⟨⟨i,vD _ (vz.mpr ⟨vF _,bv⟩),rfl⟩,⟨i,vP _ (by simp),rfl⟩⟩
     ·exact⟨⟨j,vD _ (vz.mpr ⟨vF _,bu⟩),rfl⟩,⟨j,vP _ (by simp),rfl⟩⟩
   have fr:=z2 (R∪EA).card ⟨R∪EA,GA.x,GA.y⟩ q z (k i) (k j) (k sA) hφA_ij Jk bs cP
    (λg m=>hz g (vz.mp (vz.mp (cC ▸ vD EB m)).1).1)
    (hφA_n sA bV b6 aZ).1 (hφA_n sA bV b6 aZ).2
    (qB (λ_ _ cB=>qu GA (λg m=>vz.mp (cC ▸ vD EB m) |>.1) cB) dh)
   have fq:=z2 EB.card ⟨EB,GA.x,GA.y⟩ q z (k i) (k j) (k sB) hφA_ij Jk bs cP
    (λg m=>hz g (vz.mp (vz.mp (cC ▸ vP (R∪EA) m)).1).1)
    (hφA_n sB c6 c5 bM).1 (hφA_n sB c6 c5 bM).2
    (qB (λ_ _ cB=>qu GA (λg m=>vz.mp (cC ▸ vP (R∪EA) m) |>.1) cB) dh)
   have dc:=q9 a5 q z bs cP
    (λg m=>aU g (vz.mp (vz.mp m).1).1)
    (R∪EA) EB fh cC W1 W2 fm
    (λg m=>(vG.mp m).elim
     (λh=>⟨vB _ (vD _ (bl g h).1),vB _ (vD _ (bl g h).2)⟩)
     (λh=>⟨vB _ (by rcases vG.mp (ex g h).1 with u | u;exact vP _ u;simp only[vX,vW] at u;rcases u with u | u<;>[exact vD _ (vz.mpr ⟨vF _,u ▸ bv⟩);exact vD _ (vz.mpr ⟨vF _,u ▸ bu⟩)]),vB _ (by rcases vG.mp (ex g h).2 with u | u;exact vP _ u;simp only[vX,vW] at u;rcases u with u | u<;>[exact vD _ (vz.mpr ⟨vF _,u ▸ bv⟩);exact vD _ (vz.mpr ⟨vF _,u ▸ bu⟩)])⟩))
    (λg m=>⟨vB _ (ew g m).1,vB _ (ew g m).2⟩)
    hφA_ij fn (vB _ (vP _ dD))
    (hφA_n sA bV b6 aZ).1 (hφA_n sA bV b6 aZ).2
    (vB _ (vD _ eG))
    (hφA_n sB c6 c5 bM).1 (hφA_n sB c6 c5 bM).2 fr fq
   have et:=qQ GA q z (n \ Ez) Ez Ji (kD bY) bI
    (λg m=>(cX g m).elim (λ⟨a,b⟩=>wm ⟨Z6 k a,Z6 k b⟩) (λ⟨a,b⟩=>wn ⟨Z6 k a,Z6 k b⟩))
    (k i) (k j)
   have ea:0<=(∏ g∈Ez,(1+z g))-1:=by
    have eI:(1:ℝ)<=∏ g∈Ez,(1+z g):=xf λg m=>by linarith [hz g (vw.mp m).1]
    linarith
   have dL:(a5.I (n \ Ez) (k sB) (k sA) bI).vm q z
    (λA=>(a5.I (n \ Ez) (k sB) (k sA) bI).Y A (a7 (k i)) (a7 (k j))) =
    dx.vm q z (λA=>dx.Y A (a7 (k i)) (a7 (k j))) :=
    (zG dx (n \ Ez) v5 q z
     (λg m=>aU g (vz.mp m).1)
     (λg m=>by
      have fZ:g∈Ez:=by by_contra hn;exact(vz.mp m).2 (vz.mpr ⟨(vz.mp m).1,hn⟩)
      change a7 (k (a3.x g))=a7 (k (a3.y g));rcases cX g fZ with⟨a,b⟩ | ⟨a,b⟩ <;>
       exact(Z6 (λx=>a7 (k x)) a).trans (by rw[b];simp[a7,qg,qf]))
     (a7 (k i)) (a7 (k j))).symm
   have dr:(a5.I (n \ Ez) (k sA) (k sB) bI.symm).vm q z
    (λA=>(a5.I (n \ Ez) (k sA) (k sB) bI.symm).Y A
     (qa (k sA) (k sB) bI.symm (k i)) (qa (k sA) (k sB) bI.symm (k j))) =
    (a5.I (n \ Ez) (k sB) (k sA) bI).vm q z
    (λA=>(a5.I (n \ Ez) (k sB) (k sA) bI).Y A (a7 (k i)) (a7 (k j))) :=zF a5 (n \ Ez) q z (k sA) (k sB) bI.symm (k i) (k j)
   dsimp only at dc;rw[dr] at dc;unfold vm at dc ⊢;rw[et.2,et.1];exact(bp _ _ _ _ _ (a5.Q q z bs (λg m=>aU g (vz.mp (vz.mp m).1).1))
    ((a5.I (n \ Ez) (k sB) (k sA) bI).Q q z bs (λg m=>aU g (vz.mp (vz.mp m).1).1))
    ea dc).trans_eq dL
  have dV:(R∪E1)∪E2=n \ Ez:=by
   ext g;simp only[R,E1,E2,bn,n,vG,vz,vw];constructor
   ·rintro((⟨h1,h2⟩ | ⟨⟨⟨h1,h3⟩,h4⟩,_⟩) | ⟨⟨⟨h1,h3⟩,h4⟩,_⟩)
    ·exact⟨⟨h1,λhx=>h2 (v3 cH cE (vG.mpr hx))⟩,λhz=>h2 (d3 hz)⟩
    ·exact⟨⟨(vw.mp h1).1,h3⟩,h4⟩
    ·exact⟨⟨(vw.mp h1).1,h3⟩,h4⟩
   ·rintro⟨⟨a9,bt⟩,cs⟩
    by_cases hc:g∈EC
    ·by_cases h1:K.x g∈C1\/K.y g∈C1
     ·exact wn (wm ⟨⟨⟨hc,bt⟩,cs⟩,h1⟩)
     ·exact wm ⟨⟨⟨hc,bt⟩,cs⟩,λhm=>h1 hm.2⟩
    ·exact wn (wn ⟨a9,hc⟩)
  have fj:Disjoint (R∪E1) E2:=ko.mpr
   ⟨vM.mpr λg h1 h2=>(vz.mp h1).2 (vz.mp (vz.mp (vz.mp h2).1).1).1,Jh⟩
  have dH:dm<=b7:=bX e0 P s2 C1 C2 E1 E2 ba (vD _ (vw.mpr ⟨ba,G⟩)) G t N bC.symm be bd bc.1 bc.2
   (ka (vI _ _)) Jh dF dE cf d5 fj dV
   (λg m=>(vw.mp m).2)
  have cI:=bX g2 s2 P C2 C1 E2 E1 b5 (vP _ (vw.mpr ⟨b5,a6⟩)) a6 N t bC bc.1 bc.2 be bd
   (by rw[kl];exact ka (vI _ _))
   Ji dE dF d5 cf
   (ko.mpr
    ⟨vM.mpr λg h1 h2=>(vz.mp h1).2 (vz.mp (vz.mp (vw.mp h2).1).1).1,Ji⟩)
   (by ext g;have:=wW.mp dV g;simp only[vG] at this ⊢;rw[<- this];exact⟨by
      rintro((h | h) | h);exact wn (wn h);exact wm h;exact wn (wm h),by rintro((h | h) | h);exact wn (wn h);exact wm h;exact wn (wm h)⟩)
   (λg m=>(vw.mp m).2.symm)
  have l:f P≠f s2:=λh=>by rcases (qb s2 o N P s2).mp h with h | ⟨_,h2⟩ | ⟨h1,_⟩<;>[exact bC.symm h;exact N h2;exact t h1]
  have bf :
   (a4.I n (f P) (f s2) l).vl q z=bx /\
   (a4.I n (f P) (f s2) l).vm q z
    (λA=>(a4.I n (f P) (f s2) l).Y A
     (qa (f P) (f s2) l (f i)) (qa (f P) (f s2) l (f j)))=b7:=by
   let bZ:=a4.I n (f P) (f s2) l
   let dl:V->{w:{v:V // v≠o} // w≠L P}:=λv=>bA (L v)
   let bP:V->{w:{v:V // v≠o} // w≠f s2}:=λv=>qa (f P) (f s2) l (f v)
   have ⟨hψ1_iff,hψ1_surj⟩:=je P s2 o t N bC;have ⟨hψ2_iff_raw,hψ2_surj⟩:=je s2 P o N t bC.symm;have e9:({o,s2,P}:ZW V)={o,P,s2}:=by
    ext w;simp only[vX,vW];exact⟨λh=>h.elim wn (λh'=>h'.elim (wm ∘ wm) (wm ∘ wn)),λh=>h.elim wn (λh'=>h'.elim (wm ∘ wm) (wm ∘ wn))⟩
   have hψ2_iff:∀u v:V,bP u=bP v ↔ u=v\/(u∈({o,P,s2}:ZW V)/\v∈({o,P,s2}:ZW V)) :=λu v=>by simpa[e9] using hψ2_iff_raw u v
   let eV:{w:{v:V // v≠o} // w≠f s2} ≃ {w:{v:V // v≠o} // w≠L P} :=
    wD (λw=>dl (hψ2_surj w).choose) ⟨
     λw1 w2 eK=>by
      have:=(hψ1_iff _ _).mp eK
      have f3:=(hψ2_iff _ _).mpr this;have f6:=(hψ2_surj w1).choose_spec;have f5:=(hψ2_surj w2).choose_spec;exact f6.symm.trans (f3.trans f5),
     λz'=>by obtain⟨u,rfl⟩:=hψ1_surj z';exact⟨bP u,(hψ1_iff _ _).mpr ((hψ2_iff _ _).mp (hψ2_surj (bP u)).choose_spec)⟩⟩
   have bw:∀v:V,eV (bP v)=dl v:=λv =>
    (hψ1_iff _ _).mpr ((hψ2_iff _ _).mp (hψ2_surj (bP v)).choose_spec)
   have ff:∀A:ZW E,bZ.s A ≃g bm.s A:=λA =>
    {toEquiv:=eV
     map_rel_iff':=λ{x y}=>by
      simp only[s,bZ,bm,I];have hs:∀g,dl (a3.x g)=eV (bP (a3.x g)):=λg=>(bw (a3.x g)).symm;have ht:∀g,dl (a3.y g)=eV (bP (a3.y g)):=λg=>(bw (a3.y g)).symm;exact⟨λ⟨bB,g,m,bE⟩=>⟨λh=>bB (Z6 eV h),g,m,bE.imp
       (λ⟨h1,h2⟩=>⟨eV.injective ((hs g).symm.trans h1),eV.injective ((ht g).symm.trans h2)⟩)
       (λ⟨h1,h2⟩=>⟨eV.injective ((hs g).symm.trans h1),eV.injective ((ht g).symm.trans h2)⟩)⟩,
       λ⟨bB,g,m,bE⟩=>⟨λh=>bB (eV.injective h),g,m,bE.imp
        (λ⟨h1,h2⟩=>⟨(hs g).trans (Z6 eV h1),(ht g).trans (Z6 eV h2)⟩)
        (λ⟨h1,h2⟩=>⟨(hs g).trans (Z6 eV h1),(ht g).trans (Z6 eV h2)⟩)⟩⟩ }
   have f8:bZ.vl q z=bx:=by
    unfold bx vl Z;refine vy rfl λA _=>?_;unfold w vn;rw[wP (ff A).connectedComponentEquiv]
   refine⟨f8,?_⟩;have hp:=qX bZ bm eV rfl
    (λg=>(bw (a3.x g)).symm) (λg=>(bw (a3.y g)).symm) q z
    (λA=>bZ.Y A (bP i) (bP j))
   rw[hp];unfold vm;congr 1;unfold Z;congr 1;ext A;simp only[vw,Js];intro _;change bZ.Y A (bP i) (bP j) ↔ bm.Y A (dl i) (dl j);rw[<- bw i,<-bw j];exact(qT bZ bm eV (λg=>(bw (a3.x g)).symm) (λg=>(bw (a3.y g)).symm) A _ _).symm
  have dd:(a4.I n (f P) (f s2) l).vl q z=bx:=bf.1;have bN:=bf.2;have dI:dn<=b7:=by rw[<- bN];exact cI
  have eH:=jL cJ (x*ch) (y*ck) (x*y*bx) dp dm dn b7
   dU.le (Z2 ca.le dS.le) (Z2 b8.le dT.le)
   (Z2 (Z2 ca.le b8.le) cS.le) dK dJ dI dH
  have a8:∀(EA EB:ZW E),Disjoint EA EB->EB⊆K.O ->Disjoint (K.O \ (EA∪EB)) EB/\(K.O \ (EA∪EB))∪EB=K.O \ EA :=
   λEA EB hd cg=>⟨vM.mpr λg h1 h2=>(vz.mp h1).2 (vP _ h2),by
    ext g;simp only[vG,vz];exact⟨λh=>h.elim (λ⟨m,hn⟩=>⟨m,λhx=>hn (wn hx)⟩)
     (λhb=>⟨cg hb,λhx=>vM.mp hd hx hb⟩),
     λ⟨m,fW⟩=>if hb:g∈EB then wm hb else wn ⟨m,by simp[fW,hb]⟩⟩⟩
  have cw:=qQ ((⟨K.O \ Ex,K.x,K.y⟩:vk V E).I (K.O \ Ex) P o t)
   q z n Ey (a8 Ex Ey cu (vI _ _)).1
   (a8 Ex Ey cu (vI _ _)).2
   cc (λg m=>(vw.mp m).2.elim
    (λ⟨a,b⟩=>wm ⟨by change L (K.x g)=L P;rw[a];simp[L,qg,qf],Z6 L b⟩)
    (λ⟨a,b⟩=>wn ⟨Z6 L a,by change L (K.y g)=L P;rw[b];simp[L,qg,qf]⟩))
   (L i) (L j)
  have bT:=a8 Ey Ex cu.symm (vI _ _);have cz:=qQ ((⟨K.O \ Ey,K.x,K.y⟩:vk V E).I (K.O \ Ey) s2 o N)
   q z n Ex (by simpa[n,kl] using bT.1)
   (show n∪Ex=K.O \ Ey from by simpa[n,kl] using bT.2)
   l (λg m=>(vw.mp m).2.elim
    (λ⟨a,b⟩=>wm ⟨by change f (K.x g)=f s2;rw[a];simp[f,qg,qf],Z6 f b⟩)
    (λ⟨a,b⟩=>wn ⟨Z6 f a,by change f (K.y g)=f s2;rw[b];simp[f,qg,qf]⟩))
   (f i) (f j)
  have bF:∀{W:Type u} [ZY W] [ZV W] (M:vk W E) (ev:ZW E->Prop),0<M.vl q z->M.Z q z ev=M.vl q z*M.vm q z ev :=λM ev fc=>by simp[vm,Jq _ fc.ne']
  have dg:a3.Z q z (λA=>a3.Y A i j)=cJ*dp:=bF a3 _ dU;have df:a4.Z q z (λA=>a4.Y A (f i) (f j))=ck*dn:=bF a4 _ dT;have de:bz.Z q z (λA=>bz.Y A (L i) (L j))=ch*dm:=bF bz _ dS;have ei:bm.Z q z (λA=>bm.Y A (bA (L i)) (bA (L j)))=bx*b7:=bF bm _ cS;have dX:(a4.I n (f P) (f s2) l).Z q z
   (λA=>(a4.I n (f P) (f s2) l).Y A
    (qa (f P) (f s2) l (f i)) (qa (f P) (f s2) l (f j)))=bx*b7:=by
   have cT:=Z6 (·*bx) bN
   simp only[vm] at cT;rw[dd,Jp _ cS.ne'] at cT;exact cT.trans (JV b7 bx)
  rcases eH with h1 | h2
  ·refine⟨e0,ba,r e0 ba,G.imp (λ⟨a,b⟩=>⟨a,b ▸ be,b ▸ bd⟩) (λ⟨a,b⟩=>⟨b,a ▸ be,a ▸ bd⟩),?_⟩
   let x':=(∏ g∈Ex.erase e0,(1+z g))-1
   have e3:0<=x':=b9 _ ((kf _ _).trans (vI _ _));have db:=qQ (K.D e0) q z (K.O \ Ex) (Ex.erase e0)
    (aX e0 Ex (vw.mpr ⟨ba,G⟩) (vI _ _)).1
    (aX e0 Ex (vw.mpr ⟨ba,G⟩) (vI _ _)).2
    t (λg m=>(vw.mp (vC.mp m).2).2.symm) i j
   have cA:=qQ ⟨K.O \ Ex,K.x,K.y⟩ q z n Ey
    (a8 Ex Ey cu (vI _ _)).1 (a8 Ex Ey cu (vI _ _)).2
    N (λg m=>(vw.mp m).2.symm) i j
   have cQ:(cJ*dp+y*ck*dn)/(cJ+y*ck)<=(ch*dm+y*bx*b7)/(ch+y*bx):=by
    rw[Jo (by positivity) (by positivity)];nlinarith [ca,h1]
   rw[qW K q z aU Ex e0 (vw.mpr ⟨ba,G⟩)
    (vI _ _) (r e0 ba) P o t (λg m=>(vw.mp m).2.symm) i j]
   unfold vm;rw[db.2,db.1];dsimp only[D];rw[cA.2,cA.1,cw.2,cw.1];change(a3.Z q z (λA=>a3.Y A i j)+y*a4.Z q z (λA=>a4.Y A (f i) (f j)) +x'*(bz.Z q z (λA=>bz.Y A (L i) (L j))+y*bm.Z q z (λA=>bm.Y A (bA (L i)) (bA (L j))))) /
    (cJ+y*ck+x'*(ch+y*bx)) <=
    (bz.Z q z (λA=>bz.Y A (L i) (L j))+y*bm.Z q z (λA=>bm.Y A (bA (L i)) (bA (L j))))/(ch+y*bx)
   rw[dg,df,de,ei];simp only[<- JB];exact bp _ _ _ _ _ (by positivity) (by positivity) e3 cQ
  ·refine⟨g2,b5,r g2 b5,a6.imp (λ⟨a,b⟩=>⟨a,b ▸ bc.1,b ▸ bc.2⟩) (λ⟨a,b⟩=>⟨b,a ▸ bc.1,a ▸ bc.2⟩),?_⟩
   let y':=(∏ g∈Ey.erase g2,(1+z g))-1
   have eW:0<=y':=b9 _ ((kf _ _).trans (vI _ _));have da:=qQ (K.D g2) q z (K.O \ Ey) (Ey.erase g2)
    (aX g2 Ey (vw.mpr ⟨b5,a6⟩) (vI _ _)).1
    (aX g2 Ey (vw.mpr ⟨b5,a6⟩) (vI _ _)).2
    N (λg m=>(vw.mp (vC.mp m).2).2.symm) i j
   have cA:=qQ ⟨K.O \ Ey,K.x,K.y⟩ q z n Ex
    (by simpa[n,kl] using bT.1) (by simpa[n,kl] using bT.2)
    t (λg m=>(vw.mp m).2.symm) i j
   have cQ:(cJ*dp+x*ch*dm)/(cJ+x*ch)<=(ck*dn+x*bx*b7)/(ck+x*bx):=by
    rw[Jo (by positivity) (by positivity)];nlinarith [b8,h2]
   rw[qW K q z aU Ey g2 (vw.mpr ⟨b5,a6⟩)
    (vI _ _) (r g2 b5) s2 o N (λg m=>(vw.mp m).2.symm) i j]
   unfold vm;rw[da.2,da.1];dsimp only[D];rw[cA.2,cA.1,cz.2,cz.1];change(a3.Z q z (λA=>a3.Y A i j)+x*bz.Z q z (λA=>bz.Y A (L i) (L j)) +
    y'*(a4.Z q z (λA=>a4.Y A (f i) (f j))+x*(a4.I n (f P) (f s2) l).Z q z
     (λA=>(a4.I n (f P) (f s2) l).Y A
      (qa (f P) (f s2) l (f i)) (qa (f P) (f s2) l (f j))))) /
    (cJ+x*ch+y'*(ck+x*(a4.I n (f P) (f s2) l).vl q z)) <=
    (a4.Z q z (λA=>a4.Y A (f i) (f j))+x*(a4.I n (f P) (f s2) l).Z q z
     (λA=>(a4.I n (f P) (f s2) l).Y A
      (qa (f P) (f s2) l (f i)) (qa (f P) (f s2) l (f j)))) /
    (ck+x*(a4.I n (f P) (f s2) l).vl q z)
   rw[dg,de,df,dX,dd];simp only[<- JB];exact bp _ _ _ _ _ (by positivity) (by positivity) eW cQ
 ·push Not at el
  let Ex:=K.O.filter λg=>(K.x g=o/\K.y g=P)\/(K.x g=P/\K.y g=o)
  let E1:=EC \ Ex
  let E0:=K.O \ Ex
  have cF:Ex⊆EC:=λg m=>vw.mpr ⟨(vw.mp m).1,(vw.mp m).2.elim (λ⟨_,b⟩=>wm (b ▸ bD)) (λ⟨a,_⟩=>wn (a ▸ bD))⟩
  have cf:∀g∈E1,K.x g∈C∪{i,j}/\K.y g∈C∪{i,j}:=λg m=>by
   rcases vz.mp m with⟨ce,dM⟩;have a9:=(vw.mp ce).1;have bO:∀w,((K.x g=o/\K.y g=w)\/(K.x g=w/\K.y g=o))->False:=λw bQ=>by
    have dC:w≠o:=λh=>r g a9 (bQ.elim (λ⟨a,b⟩=>a.trans (b.trans h |>.symm)) (λ⟨a,b⟩=>(a.trans h).trans b.symm));have ec:w∈C:=by
     rcases (vw.mp ce).2 with hs | ht
     ·rcases bQ with⟨a,_⟩ | ⟨a,_⟩<;>[exact(bg (a ▸ hs)).elim;exact a ▸ hs]
     ·rcases bQ with⟨_,b⟩ | ⟨_,b⟩<;>[exact b ▸ ht;exact(bg (b ▸ ht)).elim]
    by_cases eF:w=P
    ·exact dM (vw.mpr ⟨a9,eF ▸ bQ⟩)
    ·exact bQ.elim (λ⟨a,b⟩=>(el w ec eF g a9).1 a b) (λ⟨a,b⟩=>(el w ec eF g a9).2 a b)
   have dO:K.x g≠o/\K.y g≠o:=⟨λhs=>bO _ (wn ⟨hs,rfl⟩),λht=>bO _ (wm ⟨rfl,ht⟩)⟩;have hv:=d4 g ce;exact⟨by simp[dO.1] at hv ⊢;exact hv.1,by simp[dO.2] at hv ⊢;exact hv.2⟩
  have fi:Disjoint E1 R:=vM.mpr λg h1 h2=>(vz.mp h2).2 (vz.mp h1).1;have fo:E1∪R=E0:=by
   ext g;simp only[E1,R,E0,vG,vz];exact⟨λh=>h.elim (λ⟨h1,h2⟩=>⟨(vw.mp h1).1,h2⟩)
    (λ⟨h1,h2⟩=>⟨h1,λhx=>h2 (cF hx)⟩),
    λ⟨a9,dM⟩=>if hc:g∈EC then wn ⟨hc,dM⟩ else wm ⟨a9,hc⟩⟩
  let G0:vk V E:=⟨E0,K.x,K.y⟩
  have fk:=q9 G0 q z bs cP (λg m=>aU g (vz.mp m).1)
   E1 R fi fo (C∪{i,j}) (wq \ C)
   (by ext v;by_cases hv:v∈C<;>simp[hv]) cf bl dw
   (by ext v;simp[bv,bu])
   (vD _ bD) be bd
   (vz.mpr ⟨vF _,bg⟩) bW b4
   (bk E1 P (v5.trans (vI _ _)) be bd)
   (bk R o v5 bW b4)
  have cv:=qQ (K.D e0) q z E0 (Ex.erase e0)
   (aX e0 Ex (vw.mpr ⟨ba,G⟩) (vI _ _)).1
   (aX e0 Ex (vw.mpr ⟨ba,G⟩) (vI _ _)).2
   t (λg m=>(vw.mp (vC.mp m).2).2.symm) i j
  have eh:0<=(∏ g∈Ex.erase e0,(1+z g))-1:=b9 _ ((kf _ _).trans (vI _ _));refine⟨e0,ba,r e0 ba,G.imp (λ⟨a,b⟩=>⟨a,b ▸ be,b ▸ bd⟩) (λ⟨a,b⟩=>⟨b,a ▸ be,a ▸ bd⟩),?_⟩
  rw[qW K q z aU Ex e0 (vw.mpr ⟨ba,G⟩)
   (vI _ _) (r e0 ba) P o t (λg m=>(vw.mp m).2.symm) i j]
  unfold vm at fk ⊢;rw[cv.2,cv.1];exact bp _ _ _ _ _ (G0.Q q z bs (λg m=>aU g (vz.mp m).1))
   ((G0.I E0 P o t).Q q z bs (λg m=>aU g (vz.mp m).1))
   eh fk
end CovarianceTheorem
section FinalCorrelation
universe u
private def qI {V:Type u} {E:Type*} (G:vk V E) (a b i j:V) (A:ZW E):Prop :=((G.Y A a i/\G.Y A b j)\/(G.Y A a j/\G.Y A b i))/\¬ G.Y A a b
lemma zD {V:Type u} [ZV V]
 (a b u v:V) (j:a≠b) (g:u≠v)
 (hφuv:qa a b j u≠qa a b j v)
 (hψab:qa u v g a≠qa u v g b) :
 ∃eV:{w:{x:V // x≠b} // w≠qa a b j v} ≃
  {w:{x:V // x≠v} // w≠qa u v g b},
  ∀x:V,
   eV (qa (qa a b j u) (qa a b j v) hφuv (qa a b j x)) =qa (qa u v g a) (qa u v g b) hψab (qa u v g x):=by
 let P:=qa a b j;let N:=qa u v g
 let S:V->{w:{x:V // x≠b} // w≠P v}:=λx=>qa (P u) (P v) hφuv (P x)
 let p2:V->{w:{x:V // x≠v} // w≠N b}:=λx=>qa (N a) (N b) hψab (N x)
 let R:V->V->Prop:=λx y=>(x=a/\y=b)\/(x=u/\y=v)
 have f:∀(o n q k:V) (p:o≠n) (h2:qa o n p q≠qa o n p k)
  (M:V->V->Prop),(∀x y,M x y ↔ (x=o/\y=n)\/(x=q/\y=k)) ->
  ∀x y:V,qa (qa o n p q) (qa o n p k) h2 (qa o n p x) =qa (qa o n p q) (qa o n p k) h2 (qa o n p y) ↔
   w6 M x y:=by
  intro o n q k p h2 M L x y;let d:=qa o n p;let m:=qa (d q) (d k) h2
  have c:∀z,w6 M z (d z).1:=λz=>by
   by_cases W:z=n
   ·subst W;simp[d,qf]
    exact xD _ _ (wS _ _ ((L o z).mpr (wn ⟨rfl,rfl⟩)))
   ·simp[d,qj o n p W];exact xQ _
  have l:∀z,w6 M z (m (d z)).1.1:=λz=>by
   refine wK _ _ _ (c z) ?_;by_cases W:d z=d k
   ·rw[show m (d z)=m (d k) from Z6 m W]
    have C:w6 M (d z).1 k :=
     wK _ _ _ (xD _ _ (c z)) (by
      have:d z=d k:=W
      exact wK _ _ _ (c z) (this ▸ xD _ _ (c k)))
    have B:w6 M k q:=xD _ _ (wS _ _ ((L q k).mpr (wm ⟨rfl,rfl⟩)));have A:=c q;have aV:(m (d k)).1.1=(d q).1:=by simp[m,qf]
    rw[aV];exact wK _ _ _ C (wK _ _ _ B A)
   ·rw[show (m (d z)).1.1=(d z).1 from Z6 wp (Z6 wp (qj (d q) (d k) h2 W))]
    exact xQ _
  constructor
  ·intro G
   have aX:=l x;have a4:=l y;rw[show (m (d x)).1.1=(m (d y)).1.1 from Z6 (λt=>t.1.1) G] at aX;exact wK _ _ _ aX (xD _ _ a4)
  ·intro aU;induction aU with
   | rel x y hr =>
    rcases (L x y).mp hr with⟨hx,hy⟩ | ⟨hx,hy⟩
    ·change m (d x)=m (d y);rw[hx,hy];congr 1;simp[d,qg,qf]
    ·change m (d x)=m (d y);rw[hx,hy];simp[m,qg,qf]
   | refl _=>rfl
   | symm _ _ _ ih=>exact ih.symm
   | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
 have i:∀x y:V,S x=S y ↔ p2 x=p2 y:=λx y=>by
  rw[f a b u v j hφuv R (λ_ _=>xq),f u v a b g hψab (λs t=>R t s |> λ_=>(s=u/\t=v)\/(s=a/\t=b)) (λ_ _=>xq)]
  exact⟨λh=>by
   induction h with
   | rel _ _ r=>exact wS _ _ r.symm
   | refl _=>exact .refl _
   | symm _ _ _ ih=>exact ih.symm
   | trans _ _ _ _ _ ih1 ih2=>
   exact wK _ _ _ ih1 ih2,
   λh=>by
   induction h with
   | rel _ _ r=>exact wS _ _ r.symm
   | refl _=>exact .refl _
   | symm _ _ _ ih=>exact ih.symm
   | trans _ _ _ _ _ ih1 ih2=>exact wK _ _ _ ih1 ih2⟩
 have e:xl S:=λz=>by obtain⟨y,rfl⟩:=qd (P u) (P v) hφuv z;obtain⟨x,rfl⟩:=qd a b j y;exact⟨x,rfl⟩
 have E:xl p2:=λz=>by obtain⟨y,rfl⟩:=qd (N a) (N b) hψab z;obtain⟨x,rfl⟩:=qd u v g y;exact⟨x,rfl⟩
 refine⟨wD (λw=>p2 (e w).choose) ⟨
  λw1 w2 G=>by
   have:=(i _ _).mpr G
   rwa [(e w1).choose_spec,(e w2).choose_spec] at this,
  λz=>by obtain⟨x,rfl⟩:=E z;exact⟨S x,(i _ _).mp (e (S x)).choose_spec⟩⟩,
  λx=>(i _ _).mp (e (S x)).choose_spec⟩
lemma jt {V:Type u} {E:Type*} [ZY V] [ZV V] [ZV E]
 (G:vk V E) (a b i j:V) (c:a≠b) (A:ZW E) :
 (G.I G.O a b c).Y A (qa a b c i) (qa a b c j) ↔
  G.Y A i j\/(G.Y A a i/\G.Y A b j)\/(G.Y A a j/\G.Y A b i):=by
 let K:=G.I G.O a b c
 let m:=qa a b c;constructor
 ·intro P
  by_contra e;push Not at e;let Q:{v:V // v≠b}->Prop:=λx =>
   G.Y A x.1 i\/(G.Y A b i/\(G.Y A x.1 a\/G.Y A x.1 b)) \/
   (G.Y A a i/\(G.Y A x.1 a\/G.Y A x.1 b))
  have p:∀x y:{v:V // v≠b},(K.s A).Adj x y->(Q x ↔ Q y):=by
   intro x y ⟨_,g,hg,he⟩;have C:G.Y A (G.x g) (G.y g):=G.U hg;have n:∀(u:V) (z:{v:V // v≠b}),m u=z ->
    ((G.Y A u i\/(G.Y A b i/\(G.Y A u a\/G.Y A u b)) \/(G.Y A a i/\(G.Y A u a\/G.Y A u b))) ↔ Q z):=λu z hu=>by
    by_cases t:u=b
    ·subst t;have o:z.1=a:=by have:=Z6 wp hu;simpa[m,qf] using this.symm
     simp only[Q,o];exact⟨by
      rintro(f | ⟨f,_⟩ | ⟨k,_⟩) <;>
      [exact wm (wn ⟨f,wn (.refl _)⟩);
       exact wm (wn ⟨f,wn (.refl _)⟩);
       exact wn k],
      by
       rintro(k | ⟨f,_⟩ | ⟨k,_⟩) <;>
       [exact wm (wm ⟨k,wm (.refl _)⟩);
        exact wn f;
        exact wm (wm ⟨k,wm (.refl _)⟩)]⟩
    ·have o:z.1=u:=by have:=Z6 wp hu;simpa[m,qj a b c t] using this.symm
     simp only[Q,o]
   have l:∀(u v:V),G.Y A u v ->
    ((G.Y A u i\/(G.Y A b i/\(G.Y A u a\/G.Y A u b)) \/(G.Y A a i/\(G.Y A u a\/G.Y A u b))) ↔
     (G.Y A v i\/(G.Y A b i/\(G.Y A v a\/G.Y A v b)) \/(G.Y A a i/\(G.Y A v a\/G.Y A v b)))):=λu v d=>by
    constructor<;>intro hp<;>rcases hp with r | ⟨f,ua | ub⟩ | ⟨k,ua | ub⟩
    ·exact wn (d.symm.trans r)
    ·exact wm (wn ⟨f,wn (d.symm.trans ua)⟩)
    ·exact wm (wn ⟨f,wm (d.symm.trans ub)⟩)
    ·exact wm (wm ⟨k,wn (d.symm.trans ua)⟩)
    ·exact wm (wm ⟨k,wm (d.symm.trans ub)⟩)
    ·exact wn (d.trans r)
    ·exact wm (wn ⟨f,wn (d.trans ua)⟩)
    ·exact wm (wn ⟨f,wm (d.trans ub)⟩)
    ·exact wm (wm ⟨k,wn (d.trans ua)⟩)
    ·exact wm (wm ⟨k,wm (d.trans ub)⟩)
   rcases he with⟨N,M⟩ | ⟨N,M⟩
   ·exact(n _ x N).symm.trans ((l _ _ C).trans (n _ y M))
   ·exact(n _ x M).symm.trans ((l _ _ C.symm).trans (n _ y N))
  have B:Q (m i) ↔ Q (m j):=by
   have hw:∀x y:{v:V // v≠b},(K.s A).Walk x y->(Q x ↔ Q y):=λx y w=>by
    induction w with
    | nil=>exact xq
    | @cons _ _ _ hd _ ih=>exact(p _ _ hd).trans ih
   rcases P with⟨w⟩;exact hw _ _ w
  have R:Q (m i):=by
   by_cases L:i=b
   ·subst L;dsimp[Q,m];rw[qf];exact wm (wn ⟨.refl _,wn (.refl _)⟩)
   ·dsimp[Q,m];rw[qj a b c L];exact wn (.refl _)
  have q:=B.mp R;have S:G.Y A j i\/(G.Y A b i/\(G.Y A j a\/G.Y A j b)) \/(G.Y A a i/\(G.Y A j a\/G.Y A j b)):=by
   by_cases L:j=b
   ·subst L;simp[Q,m,qf] at q
    rcases q with h | ⟨h,_⟩ | ⟨h,_⟩
    ·exact wm (wm ⟨h,wm (.refl _)⟩)
    ·exact wm (wn ⟨h,wm (.refl _)⟩)
    ·exact wm (wm ⟨h,wm (.refl _)⟩)
   ·simpa[Q,m,qj a b c L] using q
  rcases S with h | ⟨f,ja | jb⟩ | ⟨k,ja | jb⟩
  ·exact e.1 h.symm
  ·exact e.2.2 ja.symm f
  ·exact e.1 (f.symm.trans jb.symm)
  ·exact e.1 (k.symm.trans ja.symm)
  ·exact e.2.1 k jb.symm
 ·rintro(P | ⟨h1,W⟩ | ⟨h1,W⟩)
  ·exact vr G G.O a b c P
  ·exact(vr G G.O a b c h1.symm).trans
    (by rw[show qa a b c a=qa a b c b by simp[qg,qf]];exact vr G G.O a b c W)
  ·exact(vr G G.O a b c W.symm).trans
    (by rw[show qa a b c b=qa a b c a by simp[qg,qf]];exact vr G G.O a b c h1)
lemma zP {V:Type u} {E:Type*} [ZY V] [ZV V] [ZV E]
 (G:vk V E) (q:ℝ) (z:E->ℝ) (d:0<q) (P:∀g∈G.O,0<=z g)
 (a b i j:V) (c:a≠b) :
 let p:=G.vm q z (λA=>G.Y A a b)
 let v:=G.vm q z (λA=>G.Y A i j)
 let h:=G.vm q z (λA=>G.Y A i j/\G.Y A a b)
 let J:=G.vm q z (qI G a b i j)
 let s:=(G.I G.O a b c).vm q z
  (λA=>(G.I G.O a b c).Y A (qa a b c i) (qa a b c j))
 s=(v+J-(1-q)*h)/(1-(1-q)*p):=by
 classical
 intro p v h J s;have L:=G.Q q z d P;have m:(G.I G.O a b c).vl q z=q⁻¹*(1-(1-q)*p)*G.vl q z:=by
  have e:q*(G.I G.O a b c).vl q z=(1-(1-q)*p)*G.vl q z:=by
   rw[VU,JA,show (1-q)*p*G.vl q z=(1-q)*G.Z q z (λA=>G.Y A a b) by
    unfold p vm;rw[JB,Jp _ L.ne']]
   unfold vl Z;simp only[vT];rw[vK,vE,vK,<-kq];refine vy rfl λA _=>?_;rw[qR G G.O a b c q d z A];by_cases N:G.Y A a b
   ·simp[N];field_simp[d.ne'];ring
   ·simp[N];field_simp[d.ne']
  rw[show q⁻¹*(1-(1-q)*p)*G.vl q z=q⁻¹*((1-(1-q)*p)*G.vl q z) by ring,<-e]
  field_simp[d.ne']
 have n:(G.I G.O a b c).Z q z
  (λA=>(G.I G.O a b c).Y A (qa a b c i) (qa a b c j)) =
  q⁻¹*(v+J-(1-q)*h)*G.vl q z:=by
  have e:q*(G.I G.O a b c).Z q z
   (λA=>(G.I G.O a b c).Y A (qa a b c i) (qa a b c j)) =
   G.Z q z (λA=>G.Y A i j)+G.Z q z (qI G a b i j) -
   (1-q)*G.Z q z (λA=>G.Y A i j/\G.Y A a b):=by
   unfold Z;simp_rw[vE,vK];rw[<- vO,<-kq];refine vy rfl λA _=>?_;rw[qR G G.O a b c q d z A];have l:=jt G a b i j c A;have o:qI G a b i j A ↔ ((G.Y A a i/\G.Y A b j)\/(G.Y A a j/\G.Y A b i))/\¬ G.Y A a b:=xq;by_cases e:G.Y A i j<;>by_cases k:G.Y A a b <;>
   by_cases t:(G.Y A a i/\G.Y A b j)\/(G.Y A a j/\G.Y A b i)
   ·rw[Jf (l.mpr (wn e)),Jf k,Jf e,Je (λf=>f.2 k),Jf ⟨e,k⟩];field_simp[d.ne'];ring
   ·rw[Jf (l.mpr (wn e)),Jf k,Jf e,Je (λf=>f.2 k),Jf ⟨e,k⟩];field_simp[d.ne'];ring
   ·rcases t with⟨C,B⟩ | ⟨C,B⟩<;>[exact(k (C.trans (e.trans B.symm))).elim;exact(k (C.trans (e.symm.trans B.symm))).elim]
   ·rw[Jf (l.mpr (wn e)),Je k,Jf e,Je (λf=>t f.1),Je (λf=>k f.2)];field_simp[d.ne'];ring
   ·rcases t with⟨C,B⟩ | ⟨C,B⟩<;>[exact(e (C.symm.trans (k.trans B))).elim;exact(e (B.symm.trans (k.symm.trans C))).elim]
   ·rw[Je (mt l.mp (by
   rintro(r | r)<;>[exact e r;exact t r])),Je e,Je (λf=>f.2 k),Je (λf=>e f.1)];ring
   ·rw[Jf (l.mpr (wm t)),Je k,Je e,Jf (o.mpr ⟨t,k⟩),Je (λf=>e f.1)];field_simp[d.ne'];ring
   ·rw[Je (mt l.mp (by rintro(r | r)<;>[exact e r;exact t r])),Je e,Je (λf=>t f.1),Je (λf=>e f.1)];ring
  have M:(v+J-(1-q)*h)*G.vl q z =G.Z q z (λA=>G.Y A i j)+G.Z q z (qI G a b i j) -
   (1-q)*G.Z q z (λA=>G.Y A i j/\G.Y A a b):=by unfold v J h vm;field_simp[L.ne']
  rw[show q⁻¹*(v+J-(1-q)*h)*G.vl q z=q⁻¹*((v+J-(1-q)*h)*G.vl q z) by ring,M,<-e]
  field_simp[d.ne']
 unfold s vm;rw[n,m];field_simp[d.ne',L.ne']
set_option maxHeartbeats 400000 in
lemma jm {E:Type*} [ZV E] :
 ∀(m:ℕ) {V:Type u} [ZY V] [ZV V] (G:vk V E) (q:ℝ) (z:E->ℝ)
  (a b i j:V) (o:a≠b) (_:a≠i) (_:a≠j) (_:b≠i) (_:b≠j) (_:i≠j),
  G.O.card<=m ->
  0<q->q<1->(∀g∈G.O,0<z g) ->
  IsTriCactus ((qo (G.I G.O a b o)).induce
   {w:{v:V // v≠b} | w≠qa a b o i/\w≠qa a b o j}) ->
  let p:=G.vm q z (λA=>G.Y A a b)
  let pX:=G.vm q z (λA=>G.Y A i j)
  let ba:=G.vm q z (λA=>G.Y A i j/\G.Y A a b)
  let J:=G.vm q z (qI G a b i j);0<=ba-pX*p-p*J:=by
 intro m;induction m with
 | zero =>
  intro V _ _ G q z a b i j o bm bq bl bp bG bs n aU hz _ p pX ba J;classical
  have h0:G.O=∅:=kY.mp (QC bs);have b4:∀A∈(aP G.O),¬ G.Y A a b:=λA hA ⟨w⟩=>by
   have dw:A=∅:=QN.mp (h0 ▸ vx.mp hA);subst dw;cases w with | nil=>exact o rfl | @cons _ _ _ h _=>rcases h with⟨_,_,C,_⟩;simp at C
  have cD:p=0:=by
   unfold p vm Z;rw[vE,vU λA hA=>Je (b4 A hA)];simp
  have bU:ba=0:=by
   unfold ba vm Z;refine JS.mpr (wn ?_);rw[vE];exact vU λA hA=>Je λhh=>b4 A hA hh.2
  simp[cD,bU]
 | succ m ih =>
  intro V _ _ G q z a b i j o bm bq bl bp bG bs n aU hz bQ p pX ba J;classical
  have d:∀g∈G.O,0<=z g:=λg C=>(hz g C).le;have aV:∀{W:Type u} [ZY W] [ZV W] (M:vk W E) (x y:W),x≠y->(∀g∈M.O,0<=z g)->M.vm q z (λA=>M.Y A x y)<1:=by
   intro W _ _ M x y bV cS;unfold vm;rw[JT (M.Q q z n cS)];have dx:0<M.w q z ∅:=by unfold w;simp[JY n]
   have dn:∀A∈(aP M.O),0<=M.w q z A:=λA hA =>
    Z2 (JC n.le _) (v8 λg C=>cS g (vx.mp hA C))
   unfold vl Z;simp only[vT];rw[<- v7 _ _ (vV M.O)];have cT:(aP M.O).filter (λA=>M.Y A x y)⊆(aP M.O).erase ∅:=λA hA=>by rcases vw.mp hA with⟨N,⟨w⟩⟩;refine vC.mpr ⟨λh0=>?_,N⟩;subst h0;cases w with | nil=>exact bV rfl | @cons _ _ _ h _=>rcases h with⟨_,_,C,_⟩;simp at C
   linarith [dx,xs cT λA hA _=>dn A (vL hA)]
  by_cases bb:∃e∈G.O,G.x e=G.y e
  ·rcases bb with⟨e,he,hl⟩
   have cz:∀A⊆G.O.erase e,G.s (insert e A)=G.s A:=λA _=>by
    ext x y;simp only[s];exact⟨λ⟨l,g,C,hd⟩=>(vX.mp C).elim
     (λh=>by subst h;exact(l (hd.elim (λ⟨u,v⟩=>u.symm.trans (hl.trans v)) (λ⟨u,v⟩=>(u.symm.trans (hl.trans v)).symm))).elim)
     (λh=>⟨l,g,h,hd⟩),
     λ⟨l,g,C,hd⟩=>⟨l,g,w9 C,hd⟩⟩
   have S:∀A⊆G.O.erase e,∀u v,G.Y (insert e A) u v ↔ (G.D e).Y A u v :=λA hA u v=>by unfold Y;rw[cz A hA];rfl
   have cp:(G.D e).O.card<=m:=by
    have:=wU he;simp only[D];omega
   have c9:IsTriCactus ((qo ((G.D e).I (G.D e).O a b o)).induce
    {w:{v:V // v≠b} | w≠qa a b o i/\w≠qa a b o j}) :=qB (λ_ _ bn=>qu (G.I G.O a b o) (kf _ _) bn) bQ
   have dk:=G.vu q z n d e he hl (λA=>G.Y A a b) λA hA=>S A hA a b;have dt:=G.vu q z n d e he hl (λA=>G.Y A i j) λA hA=>S A hA i j;have c7:=G.vu q z n d e he hl (λA=>G.Y A i j/\G.Y A a b) λA hA =>
    JI (S A hA i j) (S A hA a b)
   have dv:=G.vu q z n d e he hl (qI G a b i j) λA hA=>by
    unfold qI;exact JI (aE (JI (S A hA a i) (S A hA b j))
     (JI (S A hA a j) (S A hA b i))) (an (S A hA a b))
   dsimp only[p,pX,ba,J];rw[dk,dt,c7,dv];exact ih (G.D e) q z a b i j o bm bq bl bp bG cp n aU (λg C=>hz g (vL C)) c9
  push Not at bb;let B:=qa a b o
  let K:=G.I G.O a b o
  let h:=1-q
  have hh:0<h:=JU.mpr aU;have hh1:h<1:=by dsimp[h];linarith
  have bD:∀x:ℝ,x<1->0<1-h*x:=λx hx=>by
   have:h*x<h*1:=mul_lt_mul_of_pos_left hx hh
   linarith
  have b7:∀x:ℝ,x<=1->0<=1-h*x:=λx hx=>by
   have:h*x<=h*1:=Z4 hx hh.le
   linarith
  have bN:∀(e:E) (he:e∈G.O) (l:G.x e≠G.y e) (f:K.x e≠K.y e)
   (hψab:qa (G.x e) (G.y e) l a≠qa (G.x e) (G.y e) l b),
   let L:=G.D e;let k:=G.K e l;let c:=qa (G.x e) (G.y e) l
   (0<=L.vm q z (λA=>L.Y A i j/\L.Y A a b) -
    L.vm q z (λA=>L.Y A i j)*L.vm q z (λA=>L.Y A a b) -
    L.vm q z (λA=>L.Y A a b)*L.vm q z (qI L a b i j)) ->
   (0<=k.vm q z (λA=>k.Y A (c i) (c j)/\k.Y A (c a) (c b)) -
    k.vm q z (λA=>k.Y A (c i) (c j))*k.vm q z (λA=>k.Y A (c a) (c b)) -
    k.vm q z (λA=>k.Y A (c a) (c b))*k.vm q z (qI k (c a) (c b) (c i) (c j))) ->
   L.vm q z (λA=>L.Y A a b)<=k.vm q z (λA=>k.Y A (c a) (c b)) ->
   (K.D e).vm q z (λA=>(K.D e).Y A (B i) (B j)) <=
    (K.K e f).vm q z (λA=>(K.K e f).Y A
     (qa (K.x e) (K.y e) f (B i)) (qa (K.x e) (K.y e) f (B j))) ->
   0<=ba-pX*p-p*J:=by
   intro e he l f hψab L k c be bo bx bw;let l1:=G.vm q z (λA=>e∈A);let l0:=1-l1
   have bg:=qA G q z n d (λA=>e∈A);have cm:(K.K e f).vm q z (λA=>(K.K e f).Y A
    (qa (K.x e) (K.y e) f (B i)) (qa (K.x e) (K.y e) f (B j))) =
    (k.I k.O (c a) (c b) hψab).vm q z (λA=>(k.I k.O (c a) (c b) hψab).Y A
     (qa (c a) (c b) hψab (c i)) (qa (c a) (c b) hψab (c j))):=by
    obtain⟨eV,bc⟩:=zD a b (G.x e) (G.y e) o l f hψab;have hp:=qX (K.K e f) (k.I k.O (c a) (c b) hψab) eV rfl
     (λg=>(bc (G.x g)).symm) (λg=>(bc (G.y g)).symm) q z
     (λA=>(K.K e f).Y A (qa (K.x e) (K.y e) f (B i)) (qa (K.x e) (K.y e) f (B j)))
    rw[hp];unfold vm;congr 1;unfold Z;congr 1;ext A;simp only[vw,Js];intro _;rw[<- bc i,<-bc j];exact(qT (K.K e f) (k.I k.O (c a) (c b) hψab) eV
     (λg=>(bc (G.x g)).symm) (λg=>(bc (G.y g)).symm) A _ _).symm
   have ds:=j7 q l0 l1
    (L.vm q z (λA=>L.Y A a b)) (k.vm q z (λA=>k.Y A (c a) (c b)))
    (L.vm q z (λA=>L.Y A i j)) (k.vm q z (λA=>k.Y A (c i) (c j)))
    (L.vm q z (qI L a b i j)) (k.vm q z (qI k (c a) (c b) (c i) (c j)))
    (L.vm q z (λA=>L.Y A i j/\L.Y A a b))
    (k.vm q z (λA=>k.Y A (c i) (c j)/\k.Y A (c a) (c b)))
    _ _ n aU (by ring) (Z7.mpr bg.2) bg.1
    (aV L a b o (λg C=>d g (vL C)))
    (aV k (c a) (c b) hψab (λg C=>d g (vL C)))
    (zP L q z n (λg C=>d g (vL C)) a b i j o)
    (zP k q z n (λg C=>d g (vL C)) (c a) (c b) (c i) (c j) hψab)
   have cY:G.vm q z (λA=>G.Y A a b) =l0*L.vm q z (λA=>L.Y A a b)+l1*k.vm q z (λA=>k.Y A (c a) (c b)) :=
    qp G q z n d e he l (λA=>G.Y A a b) (λA=>k.Y A (c a) (c b))
     λA _=>(G.X (G.O.erase e) e (G.x e) (G.y e) l rfl rfl A a b).symm
   have cC:G.vm q z (λA=>G.Y A i j) =l0*L.vm q z (λA=>L.Y A i j)+l1*k.vm q z (λA=>k.Y A (c i) (c j)) :=
    qp G q z n d e he l (λA=>G.Y A i j) (λA=>k.Y A (c i) (c j))
     λA _=>(G.X (G.O.erase e) e (G.x e) (G.y e) l rfl rfl A i j).symm
   have cf:G.vm q z (λA=>G.Y A i j/\G.Y A a b) =l0*L.vm q z (λA=>L.Y A i j/\L.Y A a b) +l1*k.vm q z (λA=>k.Y A (c i) (c j)/\k.Y A (c a) (c b)) :=
    qp G q z n d e he l (λA=>G.Y A i j/\G.Y A a b)
     (λA=>k.Y A (c i) (c j)/\k.Y A (c a) (c b))
     λA _=>JI (G.X (G.O.erase e) e (G.x e) (G.y e) l rfl rfl A i j).symm
      (G.X (G.O.erase e) e (G.x e) (G.y e) l rfl rfl A a b).symm
   have da:G.vm q z (qI G a b i j) =l0*L.vm q z (qI L a b i j)+l1*k.vm q z (qI k (c a) (c b) (c i) (c j)) :=
    qp G q z n d e he l (qI G a b i j) (qI k (c a) (c b) (c i) (c j))
     λA _=>by
      have hr:=G.X (G.O.erase e) e (G.x e) (G.y e) l rfl rfl A;unfold qI;exact JI (aE (JI (hr a i).symm (hr b j).symm)
       (JI (hr a j).symm (hr b i).symm)) (an (hr a b).symm)
   dsimp only[p,pX,ba,J];rw[cY,cC,cf,da,ds];have cl:0<1-h*L.vm q z (λA=>L.Y A a b) :=bD _ (aV L a b o (λg C=>d g (vL C)))
   have cH:0<1-h*k.vm q z (λA=>k.Y A (c a) (c b)) :=bD _ (aV k (c a) (c b) hψab (λg C=>d g (vL C)))
   have dr:0<=1-h*(l0*L.vm q z (λA=>L.Y A a b)+l1*k.vm q z (λA=>k.Y A (c a) (c b))):=by
    refine b7 _ ?_;have b0:=(qA L q z n (λg C=>d g (vL C)) (λA=>L.Y A a b)).2;have b1:=(qA k q z n (λg C=>d g (vL C)) (λA=>k.Y A (c a) (c b))).2;have dp:0<=l0:=Z7.mpr bg.2
    have:=V9 (Z4 b0 dp) (Z4 b1 bg.1)
    dsimp only[l0] at this;linarith
   exact Z3 (Z2 dr (Z3 (Jm (Z2 (Z7.mpr bg.2) be) cl.le)
    (Jm (Z2 bg.1 bo) cH.le)))
    (Z2 (Z2 (Z2 (Z7.mpr bg.2) bg.1) (Z7.mpr bx))
     (Z7.mpr (cm ▸ bw)))
  by_cases bd:∃e∈G.O,(G.x e=a/\G.y e=b)\/(G.x e=b/\G.y e=a)
  ·rcases bd with⟨e,he,a8⟩
   have l:=bb e he;let l1:=G.vm q z (λA=>e∈A);let l0:=1-l1
   have bg:=qA G q z n d (λA=>e∈A);have hl0_nn:0<=l0:=Z7.mpr bg.2;let aY:=G.D e;let b6:=G.K e l
   have a9:aY.O.card<=m:=by have:=wU he;simp only[aY,D];omega
   have bC:IsTriCactus ((qo (aY.I aY.O a b o)).induce {w | w≠B i/\w≠B j}) :=qB (λ_ _ bn=>qu K (show aY.O⊆K.O from kf _ _) bn) bQ
   have be:=ih aY q z a b i j o bm bq bl bp bG a9 n aU (λg C=>hz g (vL C)) bC;set p0:=aY.vm q z (λA=>aY.Y A a b);set b8:=aY.vm q z (λA=>aY.Y A i j);set bI:=aY.vm q z (λA=>aY.Y A i j/\aY.Y A a b);set J0:=aY.vm q z (qI aY a b i j);set s0:=(aY.I aY.O a b o).vm q z (λA=>(aY.I aY.O a b o).Y A (B i) (B j));have cg:p0<1:=aV aY a b o (λg C=>d g (vL C));have di:=zP aY q z n (λg C=>d g (vL C)) a b i j o;have bk:∀A⊆G.O.erase e,G.Y (insert e A) a b:=λA _=>by
    have hr:=G.U (vZ e A);rcases a8 with⟨u,v⟩ | ⟨u,v⟩<;>[exact u ▸ v ▸ hr;exact u ▸ v ▸ hr.symm]
   have bB:∀A⊆G.O.erase e,G.Y (insert e A) i j ↔
    b6.Y A (qa (G.x e) (G.y e) l i) (qa (G.x e) (G.y e) l j) :=λA _=>(G.X (G.O.erase e) e (G.x e) (G.y e) l rfl rfl A i j).symm
   have bh:b6.vm q z (λA=>b6.Y A (qa (G.x e) (G.y e) l i) (qa (G.x e) (G.y e) l j))=s0 :=za G q z e l a b o a8 i j
   have cB:p=l0*p0+l1:=by
    have h:=qp G q z n d e he l (λA=>G.Y A a b) (λ_=>True) λA hA=>by simp[bk A hA]
    rw[q2 b6 q z n (λg C=>d g (vL C)) (λ_ _=>J4),Jz] at h;exact h
   have ce:pX=l0*b8+l1*s0:=by
    rw[<- bh];exact qp G q z n d e he l (λA=>G.Y A i j) _ bB
   have bY:ba=l0*bI+l1*s0:=by
    rw[<- bh];exact qp G q z n d e he l (λA=>G.Y A i j/\G.Y A a b) _ λA hA=>by simp[bk A hA,bB A hA]
   have cP:J=l0*J0:=by
    have h:=qp G q z n d e he l (qI G a b i j) (λ_=>False) λA hA=>by simp[qI,bk A hA]
    rw[show b6.vm q z (λ_=>False)=0 by unfold vm Z;simp,Vt,Vs] at h
    exact h
   have cl:0<1-h*p0:=bD p0 cg;have cA:p<1:=aV G a b o d;have hd:0<1-h*p:=bD p cA;have dq:(1-h*p0)*(ba-pX*p-p*J) =l0*(1-h*p)*(bI-b8*p0-p0*J0):=by
    have cX:(1-h*p0)*s0=b8+J0-h*bI:=by
     have:s0=(b8+J0-h*bI)/(1-h*p0):=di
     rw[this];field_simp[cl.ne']
    rw[cB,ce,bY,cP];dsimp only[l0] at *;linear_combination (1-l1)*l1*(1-p0)*cX
   have:0<=(1-h*p0)*(ba-pX*p-p*J):=by rw[dq];positivity
   exact VO this cl
  push Not at bd;have bf:∀g∈K.O,K.x g≠K.y g:=λg C bA=>by
   change B (G.x g)=B (G.y g) at bA;rcases (qb a b o (G.x g) (G.y g)).mp bA with h' | ⟨N,h2⟩ | ⟨N,h2⟩
   ·exact bb g C h'
   ·exact(bd g C).1 N h2
   ·exact(bd g C).2 N h2
  by_cases br:∃e∈G.O,((G.x e=a\/G.x e=b)/\(G.y e=i\/G.y e=j)) \/((G.y e=a\/G.y e=b)/\(G.x e=i\/G.x e=j))
  ·rcases br with⟨e,he,a8⟩
   have l:=bb e he;let l1:=G.vm q z (λA=>e∈A);let l0:=1-l1
   have bg:=qA G q z n d (λA=>e∈A);let L:=G.D e;let k:=G.K e l
   let c:=qa (G.x e) (G.y e) l
   have a9:L.O.card<=m:=by have:=wU he;simp only[L,D];omega
   have bC:IsTriCactus ((qo (L.I L.O a b o)).induce {w | w≠B i/\w≠B j}) :=qB (λ_ _ bn=>qu K (kf _ _) bn) bQ
   have be:=ih L q z a b i j o bm bq bl bp bG a9 n aU (λg C=>hz g (vL C)) bC;have hψab:c a≠c b:=λbA=>by
    rcases (qb (G.x e) (G.y e) l a b).mp bA with h' | ⟨N,h2⟩ | ⟨N,h2⟩
    ·exact o h'
    ·rcases a8 with⟨_,ht⟩ | ⟨_,hs⟩
     ·exact ht.elim (λht=>bl (h2.trans ht)) (λht=>bp (h2.trans ht))
     ·exact hs.elim (λhs=>bm (N.trans hs)) (λhs=>bq (N.trans hs))
    ·rcases a8 with⟨_,ht⟩ | ⟨_,hs⟩
     ·exact ht.elim (λht=>bm (N.trans ht)) (λht=>bq (N.trans ht))
     ·exact hs.elim (λhs=>bl (h2.trans hs)) (λhs=>bp (h2.trans hs))
   have bo:0<=k.vm q z (λA=>k.Y A (c i) (c j)/\k.Y A (c a) (c b)) -
    k.vm q z (λA=>k.Y A (c i) (c j))*k.vm q z (λA=>k.Y A (c a) (c b)) -
    k.vm q z (λA=>k.Y A (c a) (c b))*k.vm q z (qI k (c a) (c b) (c i) (c j)):=by
    have dh:=zP k q z n (λg C=>d g (vL C)) (c a) (c b) (c i) (c j) hψab;have bK:=aV k (c a) (c b) hψab (λg C=>d g (vL C));have dj:=zs q (k.vm q z (λA=>k.Y A (c i) (c j)))
     (k.vm q z (λA=>k.Y A (c a) (c b)))
     (k.vm q z (λA=>k.Y A (c i) (c j)/\k.Y A (c a) (c b)))
     (k.vm q z (qI k (c a) (c b) (c i) (c j))) _ n aU bK dh
    have cH:0<1-h*k.vm q z (λA=>k.Y A (c a) (c b)):=bD _ bK;have cw:(k.I k.O (c a) (c b) hψab).vm q z
     (λA=>(k.I k.O (c a) (c b) hψab).Y A (qa (c a) (c b) hψab (c i))
      (qa (c a) (c b) hψab (c j))) <=
     k.vm q z (λA=>k.Y A (c i) (c j))+k.vm q z (qI k (c a) (c b) (c i) (c j)):=by
     have c6:(c i=c a\/c i=c b)\/(c j=c a\/c j=c b):=by
      have bv:c (G.x e)=c (G.y e):=by simp[c,qg,qf]
      rcases a8 with⟨ha | hb,ht | ht⟩ | ⟨ha | hb,hs | hs⟩
      ·left;left;rw[<- ha,<-ht];exact bv.symm
      ·right;left;rw[<- ha,<-ht];exact bv.symm
      ·left;right;rw[<- hb,<-ht];exact bv.symm
      ·right;right;rw[<- hb,<-ht];exact bv.symm
      ·left;left;rw[<- ha,<-hs];exact bv
      ·right;left;rw[<- ha,<-hs];exact bv
      ·left;right;rw[<- hb,<-hs];exact bv
      ·right;right;rw[<- hb,<-hs];exact bv
     have bX:k.vm q z (λA=>k.Y A (c i) (c j))+k.vm q z (qI k (c a) (c b) (c i) (c j)) =
      k.vm q z (λA=>k.Y A (c i) (c j)\/(k.Y A (c a) (c i)/\k.Y A (c b) (c j)) \/(k.Y A (c a) (c j)/\k.Y A (c b) (c i))):=by
      unfold vm Z;rw[<- az];congr 1;simp_rw[vE,<-vO];exact vy rfl λA _=>by
       unfold qI;by_cases N:k.Y A (c i) (c j)<;>by_cases h2:k.Y A (c a) (c b) <;>
        by_cases h3:(k.Y A (c a) (c i)/\k.Y A (c b) (c j))\/(k.Y A (c a) (c j)/\k.Y A (c b) (c i))
       ·simp[N,h2,h3]
       ·simp[N,h2,h3]
       ·exfalso;rcases h3 with⟨p1,p2⟩ | ⟨p1,p2⟩<;>[exact h2 (p1.trans (N.trans p2.symm));exact h2 (p1.trans (N.symm.trans p2.symm))]
       ·simp[N,h2,h3]
       ·exfalso;rcases h3 with⟨p1,p2⟩ | ⟨p1,p2⟩<;>[exact N (p1.symm.trans (h2.trans p2));exact N (p2.symm.trans (h2.symm.trans p1))]
       ·simp[N,h2,h3]
       ·simp[N,h2,h3]
       ·simp[N,h2,h3]
     rw[bX];have a7:∀{W:Type u} [ZY W] [ZV W] (M:vk W E) (A:ZW E) (x y:W),M.Y A x y ↔ M.Y A y x:=λ_ _ _ _=>⟨wF,wF⟩
     have hw:=λ(t:{v:V // v≠G.y e}) =>
      zo k q z n aU (λg C=>d g (vL C)) t (c a) (c b) hψab
     have bJ:∀t:{v:V // v≠G.y e},
      (k.I k.O (c a) (c b) hψab).vm q z
       (λA=>(k.I k.O (c a) (c b) hψab).Y A (qa (c a) (c b) hψab (c a)) (qa (c a) (c b) hψab t)) <=
      k.vm q z (λA=>k.Y A t (c a)\/k.Y A t (c b)):=λt=>by refine Jx (JX ?_) (hw t);unfold vm Z;congr 1;congr 1;ext A;simp[a7]
     rcases c6 with (hi | hi) | (hj | hj)
     ·rw[hi];refine Jx (bJ (c j)) (JX ?_)
      unfold vm Z;congr 1;congr 1;ext A;simp only[vw,Js];intro _;exact⟨by
     rintro(h | h)<;>[exact wn h.symm;exact wm (wn ⟨.refl _,h.symm⟩)],by rintro(h | ⟨_,h⟩ | ⟨h,_⟩)<;>[exact wn h.symm;exact wm h.symm;exact wn h.symm]⟩
     ·rw[hi,show qa (c a) (c b) hψab (c b)=qa (c a) (c b) hψab (c a) by simp[qg,qf]]
      refine Jx (bJ (c j)) (JX ?_);unfold vm Z;congr 1;congr 1;ext A;simp only[vw,Js];intro _;exact⟨by
     rintro(h | h)<;>[exact wm (wm ⟨h.symm,.refl _⟩);exact wn h.symm],by rintro(h | ⟨_,h⟩ | ⟨h,_⟩)<;>[exact wm h.symm;exact wm h.symm;exact wn h.symm]⟩
     ·rw[hj];refine Jx (hw (c i)) (JX ?_)
      unfold vm Z;congr 1;congr 1;ext A;simp only[vw,Js];intro _;exact⟨by
     rintro(h | h)<;>[exact wn h;exact wm (wm ⟨.refl _,h.symm⟩)],by rintro(h | ⟨h,_⟩ | ⟨_,h⟩)<;>[exact wn h;exact wn h.symm;exact wm h.symm]⟩
     ·rw[hj,show qa (c a) (c b) hψab (c b)=qa (c a) (c b) hψab (c a) by simp[qg,qf]]
      refine Jx (hw (c i)) (JX ?_);unfold vm Z;congr 1;congr 1;ext A;simp only[vw,Js];intro _;exact⟨by
      rintro(h | h)<;>[exact wm (wn ⟨h.symm,.refl _⟩);exact wn h],by rintro(h | ⟨h,_⟩ | ⟨_,h⟩)<;>[exact wm h;exact wn h.symm;exact wm h.symm]⟩
    have:0<=h*(k.vm q z (λA=>k.Y A (c i) (c j)/\k.Y A (c a) (c b)) -
     k.vm q z (λA=>k.Y A (c i) (c j))*k.vm q z (λA=>k.Y A (c a) (c b)) -
     k.vm q z (λA=>k.Y A (c a) (c b))*k.vm q z (qI k (c a) (c b) (c i) (c j))):=by rw[dj];exact Z2 cH.le (Z7.mpr cw)
    exact VO this hh
   have a7:∀{W:Type u} [ZY W] [ZV W] (M:vk W E) (A:ZW E) (x y:W),M.Y A x y ↔ M.Y A y x:=λ_ _ _ _=>⟨wF,wF⟩
   have bx:L.vm q z (λA=>L.Y A a b)<=k.vm q z (λA=>k.Y A (c a) (c b)):=by
    have a6:∀(x y:V),L.vm q z (λA=>L.Y A x y)<=k.vm q z (λA=>k.Y A (c x) (c y)) ->L.vm q z (λA=>L.Y A y x)<=k.vm q z (λA=>k.Y A (c y) (c x)):=λx y N=>by refine Jx (JX ?_) (Jx N (JX ?_)) <;>(unfold vm Z;congr 1;congr 1;ext A;simp only[vw,Js];intro _;exact a7 _ A _ _)
    rcases a8 with⟨ha | hb,_⟩ | ⟨ha | hb,_⟩
    ·exact a6 b a (qs G q z n aU d e he l a b (wn ha))
    ·exact qs G q z n aU d e he l b a (wn hb)
    ·exact a6 b a (qs G q z n aU d e he l a b (wm ha))
    ·exact qs G q z n aU d e he l b a (wm hb)
   have f:K.x e≠K.y e:=bf e he;have bw:(K.D e).vm q z (λA=>(K.D e).Y A (B i) (B j)) <=
    (K.K e f).vm q z (λA=>(K.K e f).Y A
     (qa (K.x e) (K.y e) f (B i)) (qa (K.x e) (K.y e) f (B j))):=by
    let χ:=qa (K.x e) (K.y e) f
    have a6:∀(x y:{v:V // v≠b}),(K.D e).vm q z (λA=>(K.D e).Y A x y)<=(K.K e f).vm q z (λA=>(K.K e f).Y A (χ x) (χ y)) ->(K.D e).vm q z (λA=>(K.D e).Y A y x)<=(K.K e f).vm q z (λA=>(K.K e f).Y A (χ y) (χ x)):=λx y N=>by refine Jx (JX ?_) (Jx N (JX ?_)) <;>(unfold vm Z;congr 1;congr 1;ext A;simp only[vw,Js];intro _;exact a7 _ A _ _)
    have du:K.x e=B i\/K.y e=B i\/K.x e=B j\/K.y e=B j:=by
     rcases a8 with⟨_,ht | ht⟩ | ⟨_,hs | hs⟩
     ·exact wm (wn (Z6 B ht))
     ·exact wm (wm (wm (Z6 B ht)))
     ·exact wn (Z6 B hs)
     ·exact wm (wm (wn (Z6 B hs)))
    rcases du with N | h2 | h3 | h4
    ·exact a6 (B j) (B i) (qs K q z n aU d e he f (B i) (B j) (wn N))
    ·exact a6 (B j) (B i) (qs K q z n aU d e he f (B i) (B j) (wm h2))
    ·exact qs K q z n aU d e he f (B j) (B i) (wn h3)
    ·exact qs K q z n aU d e he f (B j) (B i) (wm h4)
   exact bN e he l f hψab be bo bx bw
  push Not at br;by_cases bM:∃g∈G.O,G.x g=a\/G.y g=a\/G.x g=b\/G.y g=b
  ·
   have cq:∃g∈K.O,K.x g=B a\/K.y g=B a:=by
    rcases bM with⟨g,C,N | h2 | h3 | h4⟩
    ·exact⟨g,C,wn (Z6 B N)⟩
    ·exact⟨g,C,wm (Z6 B h2)⟩
    ·exact⟨g,C,wn (by
    change B (G.x g)=B a;rw[h3];simp[B,qg,qf])⟩
    ·exact⟨g,C,wm (by change B (G.y g)=B a;rw[h4];simp[B,qg,qf])⟩
   have hφ_ij:B i≠B j:=λh'=>by rcases (qb a b o i j).mp h' with h' | ⟨h',_⟩ | ⟨h',_⟩<;>[exact bG h';exact bm h'.symm;exact bl h'.symm]
   have hφ_ai:B a≠B i:=λh'=>by rcases (qb a b o a i).mp h' with h' | ⟨_,h'⟩ | ⟨h',_⟩<;>[exact bm h';exact bl h'.symm;exact o h']
   have hφ_aj:B a≠B j:=λh'=>by rcases (qb a b o a j).mp h' with h' | ⟨_,h'⟩ | ⟨h',_⟩<;>[exact bq h';exact bp h'.symm;exact o h']
   have bL:∀t:V,(t=i\/t=j) ->∀g∈K.O,¬ ((K.x g=B a/\K.y g=B t)\/(K.x g=B t/\K.y g=B a)):=λt ht g C h'=>by
    have dg:t≠a:=ht.elim (λh=>h ▸ bm.symm) (λh=>h ▸ bq.symm);have df:t≠b:=ht.elim (λh=>h ▸ bl.symm) (λh=>h ▸ bp.symm);have N:∀u v:V,B u=B a->B v=B t->(u=a\/u=b)/\v=t:=λu v hu hv =>
     ⟨by rcases (qb a b o u a).mp hu with r | ⟨r,_⟩ | ⟨r,_⟩<;>simp[r],by rcases (qb a b o v t).mp hv with r | ⟨_,r⟩ | ⟨_,r⟩<;>[exact r;exact(df r).elim;exact(dg r).elim]⟩
    rcases h' with⟨p1,p2⟩ | ⟨p1,p2⟩
    ·rcases N _ _ p1 p2 with⟨hs,bW⟩
     rcases ht.imp (· ▸ bW) (· ▸ bW) with h | h<;>[exact((br g C).1 hs).1 h;exact((br g C).1 hs).2 h]
    ·rcases N _ _ p2 p1 with⟨bW,hs⟩
     rcases ht.imp (· ▸ hs) (· ▸ hs) with h | h<;>[exact((br g C).2 bW).1 h;exact((br g C).2 bW).2 h]
   have ck:=bL i (wn rfl);have ch:=bL j (wm rfl);rcases jl K q z n aU hz hφ_ij hφ_ai hφ_aj bf ck ch bQ cq
    with⟨e,he,f,P,bw⟩
   have l:=bb e he;let L:=G.D e;let k:=G.K e l;let c:=qa (G.x e) (G.y e) l
   let l1:=G.vm q z (λA=>e∈A);let l0:=1-l1
   have bg:=qA G q z n d (λA=>e∈A);have a9:L.O.card<=m:=by
    have cE:=wU he;exact Qp (Jd cE bs)
   have cn:k.O.card<=m:=by
    have cE:=wU he;exact Qp (Jd cE bs)
   have bC:IsTriCactus ((qo (L.I L.O a b o)).induce {w | w≠B i/\w≠B j}) :=qB (λ_ _ bn=>qu K (kf _ _) bn) bQ
   have be:=ih L q z a b i j o bm bq bl bp bG a9 n aU (λg C=>hz g (vL C)) bC;have hψ_dist:c a≠c b/\c a≠c i/\c a≠c j/\c b≠c i/\c b≠c j/\c i≠c j:=by
    have R:G.x e≠i/\G.x e≠j/\G.y e≠i/\G.y e≠j:=by
     have N:∀u:V,B u≠B i->B u≠B j->u≠i/\u≠j:=λu hi hj =>
      ⟨λr=>hi (Z6 B r),λr=>hj (Z6 B r)⟩
     have h2:∀u:V,B u=B a->u≠i/\u≠j:=λu hu =>
      ⟨λr=>hφ_ai (hu.symm.trans (Z6 B r)),λr=>hφ_aj (hu.symm.trans (Z6 B r))⟩
     rcases P with⟨hs,cb,ca⟩ | ⟨ht,cd,cc⟩
     ·exact⟨(h2 _ hs).1,(h2 _ hs).2,(N _ cb ca).1,(N _ cb ca).2⟩
     ·exact⟨(N _ cd cc).1,(N _ cd cc).2,(h2 _ ht).1,(h2 _ ht).2⟩
    have hother_n:∀u:V,(u=G.x e\/u=G.y e)->u=a\/u=b\/(u≠a/\u≠b/\u≠i/\u≠j):=by
     intro u hu;by_cases ha:u=a;· exact wn ha
     by_cases hb:u=b;· exact wm (wn hb)
     refine wm (wm ⟨ha,hb,?_,?_⟩)<;>rcases hu with rfl | rfl<;>tauto
    have bZ:¬ ((G.x e=a/\G.y e=b)\/(G.x e=b/\G.y e=a)):=by
     rintro(⟨N,h2⟩ | ⟨N,h2⟩)<;>[exact(bd e he).1 N h2;exact(bd e he).2 N h2]
    have bj:∀x y:V,x≠y->(x=i\/x=j\/y=i\/y=j)->c x≠c y:=λx y bV cv bA=>by
     rcases (qb (G.x e) (G.y e) l x y).mp bA with h | ⟨N,h2⟩ | ⟨N,h2⟩
     ·exact bV h
     ·rcases cv with rfl | rfl | rfl | rfl
      ·exact R.1 N.symm
      ·exact R.2.1 N.symm
      ·exact R.2.2.1 h2.symm
      ·exact R.2.2.2 h2.symm
     ·rcases cv with rfl | rfl | rfl | rfl
      ·exact R.2.2.1 N.symm
      ·exact R.2.2.2 N.symm
      ·exact R.1 h2.symm
      ·exact R.2.1 h2.symm
    refine⟨λbA=>by
     rcases (qb (G.x e) (G.y e) l a b).mp bA with h | ⟨N,h2⟩ | ⟨N,h2⟩
     ·exact o h
     ·exact bZ (wn ⟨N.symm,h2.symm⟩)
     ·exact bZ (wm ⟨h2.symm,N.symm⟩),
     bj a i bm (wm (wm (wn rfl))),bj a j bq (wm (wm (wm rfl))),
     bj b i bl (wm (wm (wn rfl))),bj b j bp (wm (wm (wm rfl))),
     bj i j bG (wn rfl)⟩
   have bP:=zD a b (G.x e) (G.y e) o l f hψ_dist.1;have c8:IsTriCactus ((qo (k.I k.O (c a) (c b) hψ_dist.1)).induce
    {w | w≠qa (c a) (c b) hψ_dist.1 (c i)/\w≠qa (c a) (c b) hψ_dist.1 (c j)}):=by
    obtain⟨eV,bc⟩:=bP;have cO:K.x e≠B i:=by
     rcases P with⟨hs,_,_⟩ | ⟨_,cd,_⟩
     ·rw[hs];exact hφ_ai
     ·exact cd
    have cN:K.x e≠B j:=by
     rcases P with⟨hs,_,_⟩ | ⟨_,_,cc⟩
     ·rw[hs];exact hφ_aj
     ·exact cc
    have cM:K.y e≠B i:=by
     rcases P with⟨_,cb,_⟩ | ⟨ht,_,_⟩
     ·exact cb
     ·rw[ht];exact hφ_ai
    have cK:K.y e≠B j:=by
     rcases P with⟨_,_,ca⟩ | ⟨ht,_,_⟩
     ·exact ca
     ·rw[ht];exact hφ_aj
    have cJ:=q4 K e f cO cN cM cK he bQ;intro u p hp;let dm:(qo (k.I k.O (c a) (c b) hψ_dist.1)).induce
     {w | w≠qa (c a) (c b) hψ_dist.1 (c i)/\w≠qa (c a) (c b) hψ_dist.1 (c j)} →g
     (qo (K.K e f)).induce
     {w | w≠qa (K.x e) (K.y e) f (B i)/\w≠qa (K.x e) (K.y e) f (B j)} :=
     ⟨λw=>⟨eV.symm w.1,λh=>w.2.1 (by have h':=Z6 eV h;rw[eV.apply_symm_apply] at h';exact h'.trans (bc i)),λh=>w.2.2 (by have h':=Z6 eV h;rw[eV.apply_symm_apply] at h';exact h'.trans (bc j))⟩,
      λ{x y} ⟨bV,g,C,a8⟩=>⟨λh=>bV (eV.symm.injective h),g,C,
       a8.imp (λ⟨p1,p2⟩=>⟨eV.injective ((bc (G.x g)).trans (p1.trans (eV.apply_symm_apply _).symm)),eV.injective ((bc (G.y g)).trans (p2.trans (eV.apply_symm_apply _).symm))⟩)
        (λ⟨p1,p2⟩=>⟨eV.injective ((bc (G.x g)).trans (p1.trans (eV.apply_symm_apply _).symm)),eV.injective ((bc (G.y g)).trans (p2.trans (eV.apply_symm_apply _).symm))⟩)⟩⟩
    simpa using cJ _ (p.map dm) (hp.map λ_ _ h=>wo (eV.symm.injective (Z6 wp h)))
   have bo:=ih k q z (c a) (c b) (c i) (c j) hψ_dist.1 hψ_dist.2.1 hψ_dist.2.2.1 hψ_dist.2.2.2.1 hψ_dist.2.2.2.2.1 hψ_dist.2.2.2.2.2
    cn n aU (λg C=>hz g (vL C)) c8
   have bx:L.vm q z (λA=>L.Y A a b)<=k.vm q z (λA=>k.Y A (c a) (c b)):=by
    have a7:∀{W:Type u} [ZY W] [ZV W] (M:vk W E) (A:ZW E) (x y:W),M.Y A x y ↔ M.Y A y x:=λ_ _ _ _=>⟨wF,wF⟩
    have a6:∀(x y:V),L.vm q z (λA=>L.Y A x y)<=k.vm q z (λA=>k.Y A (c x) (c y)) ->L.vm q z (λA=>L.Y A y x)<=k.vm q z (λA=>k.Y A (c y) (c x)):=λx y N=>by refine Jx (JX ?_) (Jx N (JX ?_)) <;>(unfold vm Z;congr 1;congr 1;ext A;simp only[vw,Js];intro _;exact a7 _ A _ _)
    have bz:∀u:V,B u=B a->u=a\/u=b:=λu hu=>by rcases (qb a b o u a).mp hu with r | ⟨r,_⟩ | ⟨r,_⟩<;>simp[r]
    have b5:G.x e=a\/G.y e=a\/G.x e=b\/G.y e=b:=by
     rcases P with⟨hs,_,_⟩ | ⟨ht,_,_⟩
     ·rcases bz _ hs with r | r<;>[exact wn r;exact wm (wm (wn r))]
     ·rcases bz _ ht with r | r<;>[exact wm (wn r);exact wm (wm (wm r))]
    rcases b5 with N | h2 | h3 | h4
    ·exact a6 b a (qs G q z n aU d e he l a b (wn N))
    ·exact a6 b a (qs G q z n aU d e he l a b (wm h2))
    ·exact qs G q z n aU d e he l b a (wn h3)
    ·exact qs G q z n aU d e he l b a (wm h4)
   exact bN e he l f hψ_dist.1 be bo bx bw
  ·push Not at bM
   have b4:∀A∈(aP G.O),¬ G.Y A a b:=λA hA ⟨w⟩=>by
    cases w with | nil=>exact o rfl | @cons _ _ _ h' _ =>
     rcases h' with⟨_,g,C,hd⟩;exact hd.elim (λ⟨u,_⟩=>(bM g (vx.mp hA C)).1 u)
      (λ⟨_,v⟩=>(bM g (vx.mp hA C)).2.1 v)
   have cD:p=0:=by
    unfold p vm Z;rw[vE,vU λA hA=>Je (b4 A hA)];simp
   have bU:ba=0:=by
    unfold ba vm Z;refine JS.mpr (wn ?_);rw[vE];exact vU λA hA=>Je λhh=>b4 A hA hh.2
   simp[cD,bU]
lemma triCactus_corr_ineq {V:Type u} [ZY V] [ZV V] (G:ZX V) (q:ℝ) (z:Sym2 V->ℝ)
 (n:0<q) (aY:q<1) (hz:∀e∈G.edgeSet,0<z e)
 (a b c d:V) (i:a≠b) (a6:a≠c) (a5:a≠d) (aU:b≠c) (W:b≠d) (a4:c≠d)
 (a7:IsTriCactus ((contractSimple G a b i).induce
  {w:{v:V // v≠b} | w.1≠c/\w.1≠d})) :
 let k:=λ(A:ZW (Sym2 V))=>ZT (A:Set (Sym2 V))
 let wt:=λ(A:ZW (Sym2 V))=>q ^ (w3 (aN (k A)))*∏ e∈A,z e
 let ps:=λ(ev:ZW (Sym2 V)->Prop)=>by
  classical
  exact ∑ A∈(aP G.edgeFinset).filter ev,wt A
 ps (λA=>(k A).Reachable a b)*ps (λA=>(k A).Reachable c d) <=ps (λA=>(k A).Reachable a b/\(k A).Reachable c d)*ps (λ_=>True):=by
 classical
 let M:=zt G
 have m:∀e∈M.O,0<z e:=λe he=>hz e (by simpa[M,zt] using he);have L:IsTriCactus ((qo (M.I M.O a b i)).induce
  {w:{v:V // v≠b} | w≠qa a b i c/\w≠qa a b i d}):=by
  let φ:=qa a b i;intro u p hp
  let P:(qo (M.I M.O a b i)).induce {w | w≠φ c/\w≠φ d} →g
   (contractSimple G a b i).induce {w:{v:V // v≠b} | w.1≠c/\w.1≠d} :=
   ⟨λw=>⟨w.1,λhc=>w.2.1 (wo (by simp[φ,qj a b i aU.symm,hc])),λhd=>w.2.2 (wo (by simp[φ,qj a b i W.symm,hd]))⟩,
    λ{x y} ⟨aX,e,he,S⟩=>by
     have N:G.Adj (M.x e) (M.y e):=by
      have hm:e∈G.edgeSet:=Zb.mp he
      have:=e.out_eq;rw[<- this] at hm;exact(Zp G).mp hm
     exact⟨λh=>aX h,S.elim
      (λ⟨r,C⟩=>⟨M.x e,M.y e,N,r,C⟩)
      (λ⟨r,C⟩=>⟨M.y e,M.x e,N.symm,C,r⟩)⟩⟩
  simpa using a7 (P u) (p.map P) (hp.map λx y h=>wo (Z6 (λt=>t.1) h))
 have hPhi:=jm M.O.card M q z a b c d i a6 a5 aU W a4 Jk n aY m L;have hp_nn:0<=M.vm q z (λA=>M.Y A a b):=(qA M q z n (λg R=>(m g R).le) _).1;have hJ_nn:0<=M.vm q z (qI M a b c d):=(qA M q z n (λg R=>(m g R).le) _).1;have B:M.vm q z (λA=>M.Y A c d)*M.vm q z (λA=>M.Y A a b) <=M.vm q z (λA=>M.Y A c d/\M.Y A a b):=by nlinarith
 have o:=M.Q q z n (λg R=>(m g R).le);have E:M.Z q z (λA=>M.Y A a b)*M.Z q z (λA=>M.Y A c d) <=M.Z q z (λA=>M.Y A a b/\M.Y A c d)*M.vl q z:=by
  unfold vm at B;rw[div_mul_div_comm,Jo (Jl o o) o] at B;rw[show M.Z q z (λA=>M.Y A a b/\M.Y A c d)=M.Z q z (λA=>M.Y A c d/\M.Y A a b) by
   unfold Z;congr 1;ext A;simp[and_comm]]
  nlinarith [o]
 have l:∀(ev:ZW (Sym2 V)->Prop),
  M.Z q z ev=∑ A∈(aP G.edgeFinset).filter ev,q ^ (w3 (aN (ZT (A:Set (Sym2 V)))))*∏ e∈A,z e:=λev=>by unfold Z w vn;refine vy rfl λA _=>?_;rw[q5 G A]
 have j:∀(A:ZW (Sym2 V)) (u v:V),M.Y A u v ↔ (ZT (A:Set (Sym2 V))).Reachable u v :=λA u v=>by unfold Y;rw[q5 G A]
 dsimp only;have f:∀(r C:ZW (Sym2 V)->Prop),(∀A,r A ↔ C A) ->
  M.Z q z r=∑ A∈(aP G.edgeFinset).filter C,q ^ (w3 (aN (ZT (A:Set (Sym2 V)))))*∏ e∈A,z e :=
  λr C hp=>by rw[l r];exact vy (by ext A;simp[hp A]) (λ_ _=>rfl)
 rw[<- f _ _ (λA=>j A a b),<-f _ _ (λA=>j A c d),<- f _ _ (λA=>JI (j A a b) (j A c d)),<-l (λ_=>True)]
 simpa[vl] using E
end FinalCorrelation
end RC05.TriCactus
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (q : ℝ) (z : Sym2 (Fin n) → ℝ),
    0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
    ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      let Hab : SimpleGraph {w : {v : Fin n // v ≠ b} // w.1 ≠ c ∧ w.1 ≠ d} := {
        Adj := fun x y => x ≠ y ∧ ∃ u v : Fin n, G.Adj u v ∧
          (if u = b then a else u) = x.1.1 ∧ (if v = b then a else v) = y.1.1
        symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ => ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
      let Hcd : SimpleGraph {w : {v : Fin n // v ≠ d} // w.1 ≠ a ∧ w.1 ≠ b} := {
        Adj := fun x y => x ≠ y ∧ ∃ u v : Fin n, G.Adj u v ∧
          (if u = d then c else u) = x.1.1 ∧ (if v = d then c else v) = y.1.1
        symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ => ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
      (∃ u, ∃ p : Hab.Walk u u, p.IsCycle ∧ p.length ≠ 3) →
      (∃ u, ∃ p : Hcd.Walk u u, p.IsCycle ∧ p.length ≠ 3) →
      (∀ x y z, ¬ (Hab.Adj x y ∧ Hab.Adj y z ∧ Hab.Adj x z)) →
      OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality G q z a b c d
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (q : ℝ) (z : Sym2 (Fin n) → ℝ),
    0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
    ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      let Hab : SimpleGraph {w : {v : Fin n // v ≠ b} // w.1 ≠ c ∧ w.1 ≠ d} := {
        Adj := fun x y => x ≠ y ∧ ∃ u v : Fin n, G.Adj u v ∧
          (if u = b then a else u) = x.1.1 ∧ (if v = b then a else v) = y.1.1
        symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ => ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
      let Hcd : SimpleGraph {w : {v : Fin n // v ≠ d} // w.1 ≠ a ∧ w.1 ≠ b} := {
        Adj := fun x y => x ≠ y ∧ ∃ u v : Fin n, G.Adj u v ∧
          (if u = d then c else u) = x.1.1 ∧ (if v = d then c else v) = y.1.1
        symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ => ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
      (∃ u, ∃ p : Hab.Walk u u, p.IsCycle ∧ p.length ≠ 3) →
      (∃ u, ∃ p : Hcd.Walk u u, p.IsCycle ∧ p.length ≠ 3) →
      (∃ x y z, Hab.Adj x y ∧ Hab.Adj y z ∧ Hab.Adj x z) →
      OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality G q z a b c d
theorem main : H1 → H2 → type_of% @OMA.S_random_cluster_connectivity_positive_correlation.main := by
 intro h1 h2 V _ G q z hq0 hq1 hz a b c d hab hac had hbc hbd hcd
 classical
 let n:=Fintype.card V;let e:V≃Fin n:=Fintype.equivFin V
 let G':SimpleGraph (Fin n):=⟨λx y=>G.Adj (e.symm x) (e.symm y),⟨λ_ _ h=>G.symm.1 _ _ h⟩,⟨λx h=>G.loopless.1 _ h⟩⟩
 let z':Sym2 (Fin n)->ℝ:=λs=>z (s.map e.symm)
 have hz':∀s∈G'.edgeSet,0<z' s:=λs hs=>by induction s using Sym2.ind with | _ x y=>exact hz _ hs
 let fm:Sym2 (Fin n)↪Sym2 V:=⟨Sym2.map e.symm,Sym2.map.injective e.symm.injective⟩
 let gm:Sym2 V↪Sym2 (Fin n):=⟨Sym2.map e,Sym2.map.injective e.injective⟩
 let Hab:SimpleGraph {w:{v:Fin n // v≠e b} // w.1≠e c∧w.1≠e d}:=⟨λx y=>x≠y∧∃u v:Fin n,G'.Adj u v∧(if u=e b then e a else u)=x.1.1∧(if v=e b then e a else v)=y.1.1,⟨λ_ _ ⟨h,u,v,huv,hu,hv⟩=>⟨h.symm,v,u,huv.symm,hv,hu⟩⟩,⟨λ_ ⟨h,_⟩=>h rfl⟩⟩
 let Hcd:SimpleGraph {w:{v:Fin n // v≠e d} // w.1≠e a∧w.1≠e b}:=⟨λx y=>x≠y∧∃u v:Fin n,G'.Adj u v∧(if u=e d then e c else u)=x.1.1∧(if v=e d then e c else v)=y.1.1,⟨λ_ _ ⟨h,u,v,huv,hu,hv⟩=>⟨h.symm,v,u,huv.symm,hv,hu⟩⟩,⟨λ_ ⟨h,_⟩=>h rfl⟩⟩
 have hG':OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality G' q z' (e a) (e b) (e c) (e d):=by
  by_cases htc1:RC05.TriCactus.IsTriCactus ((RC05.TriCactus.contractSimple G' (e a) (e b) (e.injective.ne hab)).induce {w:{v:Fin n // v≠e b} | w.1≠e c∧w.1≠e d})
  ·exact RC05.TriCactus.triCactus_corr_ineq G' q z' hq0 hq1 hz' (e a) (e b) (e c) (e d) (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne had) (e.injective.ne hbc) (e.injective.ne hbd) (e.injective.ne hcd) htc1
  ·by_cases htc2:RC05.TriCactus.IsTriCactus ((RC05.TriCactus.contractSimple G' (e c) (e d) (e.injective.ne hcd)).induce {w:{v:Fin n // v≠e d} | w.1≠e a∧w.1≠e b})
   ·have hs:=RC05.TriCactus.triCactus_corr_ineq G' q z' hq0 hq1 hz' (e c) (e d) (e a) (e b) (e.injective.ne hcd) (e.injective.ne hac.symm) (e.injective.ne hbc.symm) (e.injective.ne had.symm) (e.injective.ne hbd.symm) (e.injective.ne hab) htc2
    have he:∀{s₁ s₂:Finset (Finset (Sym2 (Fin n)))}{P Q:Finset (Sym2 (Fin n))->Prop}{i₁:DecidablePred P}{i₂:DecidablePred Q}{f:Finset (Sym2 (Fin n))->ℝ},s₁=s₂->(∀A,P A↔Q A)->(∑ A∈@Finset.filter _ P i₁ s₁,f A)=(∑ A∈@Finset.filter _ Q i₂ s₂,f A):=λh1 h2=>Finset.sum_congr (by ext A;simp only [Finset.mem_filter,h1,h2]) (λ_ _=>rfl)
    have hS:∀{j₁ j₂:Fintype G'.edgeSet},(@SimpleGraph.edgeFinset _ G' j₁).powerset=(@SimpleGraph.edgeFinset _ G' j₂).powerset:=λ{j₁ j₂}=>by rw[Subsingleton.elim j₁ j₂]
    simp only [OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality,OMA.S_random_cluster_connectivity_positive_correlation.partitionSum,OMA.S_random_cluster_connectivity_positive_correlation.connectivityEvent,OMA.S_random_cluster_connectivity_positive_correlation.weight,OMA.S_random_cluster_connectivity_positive_correlation.componentCount,OMA.S_random_cluster_connectivity_positive_correlation.spanningGraph] at hs ⊢
    rw[mul_comm] at hs
    refine le_of_le_of_eq (le_of_eq_of_le ?_ hs) ?_
    ·exact congrArg₂ (·*·) (he hS (λ_=>Iff.rfl)) (he hS (λ_=>Iff.rfl))
    ·exact congrArg₂ (·*·) (he hS (λ_=>and_comm)) (he hS (λ_=>Iff.rfl))
   ·have hqa:∀{x y:Fin n}(hxy:x≠y)(u:Fin n),(RC05.vk.qa x y hxy u).1=if u=y then x else u:=λhxy u=>by unfold RC05.vk.qa;split_ifs<;>rfl
    have hE1:(RC05.TriCactus.contractSimple G' (e a) (e b) (e.injective.ne hab)).induce {w:{v:Fin n // v≠e b} | w.1≠e c∧w.1≠e d}=Hab:=by ext x y;simp only [Hab,RC05.TriCactus.contractSimple,SimpleGraph.induce_adj,Subtype.val_injective.ne_iff,Subtype.ext_iff,hqa]
    have hE2:(RC05.TriCactus.contractSimple G' (e c) (e d) (e.injective.ne hcd)).induce {w:{v:Fin n // v≠e d} | w.1≠e a∧w.1≠e b}=Hcd:=by ext x y;simp only [Hcd,RC05.TriCactus.contractSimple,SimpleGraph.induce_adj,Subtype.val_injective.ne_iff,Subtype.ext_iff,hqa]
    have hn1:∃u,∃p:Hab.Walk u u,p.IsCycle∧p.length≠3:=by by_contra h;exact htc1 (hE1.symm ▸ λu p hp=>by_contra λhne=>h ⟨u,p,hp,hne⟩)
    have hn2:∃u,∃p:Hcd.Walk u u,p.IsCycle∧p.length≠3:=by by_contra h;exact htc2 (hE2.symm ▸ λu p hp=>by_contra λhne=>h ⟨u,p,hp,hne⟩)
    by_cases htri:∃x y z,Hab.Adj x y∧Hab.Adj y z∧Hab.Adj x z
    ·exact h2 n G' q z' hq0 hq1 hz' (e a) (e b) (e c) (e d) (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne had) (e.injective.ne hbc) (e.injective.ne hbd) (e.injective.ne hcd) hn1 hn2 htri
    ·exact h1 n G' q z' hq0 hq1 hz' (e a) (e b) (e c) (e d) (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne had) (e.injective.ne hbc) (e.injective.ne hbd) (e.injective.ne hcd) hn1 hn2 (λx y z h=>htri ⟨x,y,z,h⟩)
 let hiso:∀A:Finset (Sym2 (Fin n)),SimpleGraph.fromEdgeSet (A:Set (Sym2 (Fin n)))≃g SimpleGraph.fromEdgeSet ((A.map fm:Finset (Sym2 V)):Set (Sym2 V)):=λA=>
  ⟨e.symm,λ{x y}=>by
   simp only [SimpleGraph.fromEdgeSet_adj,Finset.mem_coe,Finset.mem_map,fm,Function.Embedding.coeFn_mk,ne_eq,EmbeddingLike.apply_eq_iff_eq]
   exact⟨λ⟨⟨t,ht,he⟩,hn⟩=>⟨by induction t using Sym2.ind with | _ u v=>have hhe:s(e.symm u,e.symm v)=s(e.symm x,e.symm y):=(by simpa[Sym2.map_mk] using he);exact (Sym2.eq_iff.mp hhe).elim (λ⟨h1,h2⟩=>by rw[e.symm.injective h1,e.symm.injective h2] at ht;exact ht) (λ⟨h1,h2⟩=>by rw[e.symm.injective h1,e.symm.injective h2] at ht;exact Sym2.eq_swap ▸ ht),hn⟩,λ⟨hm,hn⟩=>⟨⟨s(x,y),hm,rfl⟩,hn⟩⟩⟩
 have hps:∀(ev:Finset (Sym2 V)->Prop)(ev':Finset (Sym2 (Fin n))->Prop),(∀A,ev' A↔ev (A.map fm))->OMA.S_random_cluster_connectivity_positive_correlation.partitionSum G' q z' ev'=OMA.S_random_cluster_connectivity_positive_correlation.partitionSum G q z ev:=λev ev' hev=>by
  unfold OMA.S_random_cluster_connectivity_positive_correlation.partitionSum OMA.S_random_cluster_connectivity_positive_correlation.weight OMA.S_random_cluster_connectivity_positive_correlation.componentCount OMA.S_random_cluster_connectivity_positive_correlation.spanningGraph
  refine Finset.sum_bij (λA _=>A.map fm) ?_ ?_ ?_ ?_
  ·intro A hA;rcases Finset.mem_filter.mp hA with ⟨hAp,hAe⟩;refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr λs hs=>?_,(hev A).mp hAe⟩;rcases Finset.mem_map.mp hs with ⟨t,ht,rfl⟩;have ht':=SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hAp ht);induction t using Sym2.ind with | _ x y=>exact SimpleGraph.mem_edgeFinset.mpr ht'
  ·intro A1 _ A2 _ he;ext t;exact⟨λh1=>by rcases Finset.mem_map.mp (he ▸ Finset.mem_map_of_mem fm h1) with ⟨t',ht',he'⟩;rwa[fm.injective he'] at ht',λh2=>by rcases Finset.mem_map.mp (he.symm ▸ Finset.mem_map_of_mem fm h2) with ⟨t',ht',he'⟩;rwa[fm.injective he'] at ht'⟩
  ·intro B hB;rcases Finset.mem_filter.mp hB with ⟨hBp,hBe⟩
   have hmp:(B.map gm).map fm=B:=by ext s;simp only [Finset.mem_map,fm,gm,Function.Embedding.coeFn_mk];exact⟨λ⟨_,⟨t,ht,rfl⟩,he⟩=>by rwa[show s=t by simpa[Sym2.map_map] using he.symm],λhs=>⟨s.map e,⟨s,hs,rfl⟩,by simp[Sym2.map_map]⟩⟩
   refine⟨B.map gm,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr λt ht=>?_,(hev _).mpr (hmp.symm ▸ hBe)⟩,hmp⟩;rcases Finset.mem_map.mp ht with ⟨s,hs,rfl⟩;have hs':=SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hBp hs);induction s using Sym2.ind with | _ x y=>exact SimpleGraph.mem_edgeFinset.mpr (by simpa[G',gm] using hs')
  ·intro A _;rw[Nat.card_congr (hiso A).connectedComponentEquiv,Finset.prod_map];rfl
 have hr:∀(A:Finset (Sym2 (Fin n)))(u v:V),(SimpleGraph.fromEdgeSet (A:Set (Sym2 (Fin n)))).Reachable (e u) (e v)↔(SimpleGraph.fromEdgeSet ((A.map fm:Finset (Sym2 V)):Set (Sym2 V))).Reachable u v:=λA u v=>by simpa[show ∀w,(hiso A) w=e.symm w from λ_=>rfl] using ((hiso A).reachable_iff (u:=e u) (v:=e v)).symm
 unfold OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality OMA.S_random_cluster_connectivity_positive_correlation.connectivityEvent OMA.S_random_cluster_connectivity_positive_correlation.spanningGraph at hG' ⊢
 rw[hps (λB=>(SimpleGraph.fromEdgeSet (B:Set (Sym2 V))).Reachable a b) _ (λA=>hr A a b),hps (λB=>(SimpleGraph.fromEdgeSet (B:Set (Sym2 V))).Reachable c d) _ (λA=>hr A c d),hps (λB=>(SimpleGraph.fromEdgeSet (B:Set (Sym2 V))).Reachable a b∧(SimpleGraph.fromEdgeSet (B:Set (Sym2 V))).Reachable c d) _ (λA=>and_congr (hr A a b) (hr A c d)),hps (λ_=>True) _ (λ_=>Iff.rfl)] at hG'
 exact hG'
end OMA.R_random_cluster_connectivity_positive_correlation_R1
