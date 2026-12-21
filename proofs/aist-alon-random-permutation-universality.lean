import OMAStatements.S_aist_alon_random_permutation_universality
/-! Disproof of Alon's sharp 1/4 permutation universality conjecture.
Based on Adam Ever-Hadani's 2026-11-10 manuscript (flagged by @csjune). -/
namespace AlonDisproof
open Filter Topology
open scoped BigOperators Classical
open Finset renaming mem_filter->_a,univ->_b,mem_image->_d,mem_univ->_g,sum_congr->_l,range->_n,mul_sum->_x,sum_le_sum->_y,mem_range->_A,sum_nonneg->_F,mem_image_of_mem->_I,card_image_of_injective->_N,mem_singleton->_O,mem_sdiff->_R,sum_le_sum_of_subset_of_nonneg->_S,sum_const->_T,Ico->_Y,eq_empty_iff_forall_notMem->_1,card_le_card->_2,sum_add_distrib->_5,sum_comm->_6,card_univ->_8,mem_product->_9,mem_insert->_aa,card_range->_ab,mem_powersetCard->_ae,prod_congr->_af,sum_mul->_an,single_le_sum->_ao,filter_subset->_ap,sum_filter->_av,disjoint_left->_ay,prod_const->_az,sum_boole->_aD,mem_union->_aM,card_filter_le->_aP,prod_nonneg->_aT,mem_Ico->_aU,card_union_of_disjoint->_a0,subset_univ->_a3,sum_eq_zero->_be,card_image_of_injOn->_bn,card_fin->_bp,card_image_le->_br,Ioo->_bu,sum_image->_bF,mem_erase->_bG,sdiff_empty->_bK,mem_Ioo->_bO,card_powersetCard->_bU,sum_eq_single->_b3,prod_le_prod->_b5,card_sdiff_add_card_eq_card->_b7,le_max'->_ca,disjoint_right->_cd,notMem_empty->_cf,card_product->_cg
open Equiv renaming Perm->_e
open Real renaming exp->_f,sqrt->_m,log->_s,exp_nonneg->_L,exp_nat_mul->_W,exp_add->_am,exp_le_exp->_aA,exp_pos->_aG,sqrt_nonneg->_aO,add_one_le_exp->_aQ,sqrt_le_sqrt->_aS,exp_zero->_a2,sqrt_sq->_bg,sq_sqrt->_bh,sum_le_exp_of_nonneg->_bq,exp_log->_bt,sqrt_pos->_bx,norm_eq_abs->_bI,exp_neg->_bR,log_le_iff_le_exp->_b0,le_log_iff_exp_le->_b1,log_nonpos->_b2
open _root_ renaming mul_le_mul_of_nonneg_left->_h,le_of_lt->_p,mul_le_mul_of_nonneg_right->_w,ne_of_gt->_D,lt_of_lt_of_le->_E,lt_trans->_H,congrArg->_J,mul_nonneg->_Q,if_pos->_U,dif_pos->_V,le_rfl->_X,absurd->_0,div_le_div_of_nonneg_right->_3,lt_irrefl->_4,if_neg->_ac,pow_le_pow_left₀->_ad,nsmul_eq_mul->_ai,div_le_iff₀->_aj,le_trans->_ak,le_div_iff₀->_aq,sq_nonneg->_as,abs_of_nonneg->_at,lt_trichotomy->_aB,sq_pos_of_pos->_aE,dif_neg->_aF,zero_le_one->_aI,div_le_div_iff₀->_aK,mul_le_mul->_aN,one_mul->_aV,mul_one->_aW,div_nonneg->_a8,ne_of_lt->_a9,div_le_div_of_nonneg_left->_bf,le_of_eq->_bi,lt_or_gt_of_ne->_bj,mul_assoc->_bm,mul_zero->_bs,pow_nonneg->_by,lt_of_le_of_lt->_bA,lt_asymm->_bB,pow_lt_pow_left₀->_bL,mul_comm->_bP,div_le_one->_bQ,not_lt->_bX,add_zero->_bY,pow_le_pow_right₀->_bZ,zero_add->_b4,div_pos->_b8,not_le->_b9,zero_mul->_cb,mul_pos->_ce,pow_pos->_ch,add_nonneg->_ci,not_not->_cj
open _root_.Nat renaming factorial->_o,cast_nonneg->_B,cast_pos->_G,mul_le_mul_right->_ag,factorial_pos->_ah,ceil->_al,succ_pos->_aw,cast_ne_zero->_aR,lt_floor_add_one->_aX,le_ceil->_aY,choose->_aZ,div_add_mod->_a4,cast_mul->_a5,findGreatest->_a6,cast_le->_a7,add_sub_of_le->_ba,floor->_bb,findGreatest_le->_bc,div_mul_le_self->_bk,ceil_lt_add_one->_bl,factorial_ne_zero->_bo,floor_le->_bv,cast_sub->_bw,zero_le->_bz,mod_lt->_bC,factorial_succ->_bD,findGreatest_spec->_bE,mul_div_le->_bH,cast_one->_bJ,sub_le->_bM,sub_add_cancel->_bN,le_findGreatest->_bS,sub_mul->_b6
open Fin renaming lt_def->_z,ext->_K,cons->_M
open Prod.mk renaming inj->_C
open Prod renaming fst->_P,snd->_ar,ext->_ax
open Function renaming Involutive->_Z,Injective->_au,update->_aC
open Fintype renaming card_fin->_7,card_perm->_aJ,prod_sum->_aL,sum_prod_type->_a1,card_prod->_bT,card_fun->_bV,card_coe->_bW,sum_prod_type'->_cc
open Classical renaming choose_spec->_aH,choose->_bd
def Vs (p q:ℕ×ℕ):Prop:=p.1<q.1/\p.2<q.2
def Vt (p q:ℕ×ℕ):Prop:=p.1<=q.1/\p.2<=q.2
def Vu (p q:ℕ×ℕ):Prop:=p.1<q.1/\q.2<p.2
def WC (P:Finset (ℕ×ℕ)):Prop:=∀ p∈P,∀ q∈P,p≠q->p.1≠q.1/\p.2≠q.2
def WX {n:ℕ} (σ:_e (Fin n)):Finset (ℕ×ℕ):=_b.image (fun i:Fin n=>(i.1,(σ i).1))
def Vd (P:Finset (ℕ×ℕ)) {k:ℕ} (τ:_e (Fin k)):Prop:=∃ f:Fin k->ℕ×ℕ,(∀ i,f i∈P) /\
  (∀ i j,i<j->(f i).1<(f j).1) /\
  (∀ i j,τ i<τ j↔(f i).2<(f j).2)
def Vj (k:ℕ):_e (Fin k):=1
def Wm {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b)) (x:Fin (a+b)):
  Fin (a+b):=
 if h:x.1<a then ⟨(α ⟨x.1,h⟩).1,Nat.lt_of_lt_of_le (α ⟨x.1,h⟩).2 (Nat.le_add_right a b)⟩
 else ⟨a+(β ⟨x.1-a,by omega⟩).1,by
   have:=(β ⟨x.1-a,by omega⟩).2
   omega⟩
lemma Yc {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b)):
   Function.LeftInverse (Wm α.symm β.symm) (Wm α β):=by
 intro x;unfold Wm
 by_cases h:x.1<a
 · simp only[_V h]
   have h1:(α ⟨x.1,h⟩).1<a:=(α ⟨x.1,h⟩).2;simp only[_V h1];ext;simp
 · simp only[_aF h]
   have h1:¬ (a+(β ⟨x.1-a,by omega⟩).1<a):=by omega
   simp only[_aF h1];ext
   have q1:a+(β ⟨x.1-a,by omega⟩).1-a=(β ⟨x.1-a,by omega⟩).1:=by omega
   have q0:β.symm ⟨a+(β ⟨x.1-a,by omega⟩).1-a,by
     have:=(β ⟨x.1-a,by omega⟩).2;omega⟩=⟨x.1-a,by omega⟩:=by
    have:(⟨a+(β ⟨x.1-a,by omega⟩).1-a,by
      have:=(β ⟨x.1-a,by omega⟩).2;omega⟩:Fin b)=β ⟨x.1-a,by omega⟩:=
     _K q1
    rw[this,Equiv.symm_apply_apply]
   show a+(β.symm ⟨a+(β ⟨x.1-a,by omega⟩).1-a,_⟩).1=x.1
   rw[q0];dsimp only;omega
def Ve {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b)):
  _e (Fin (a+b)) where
 toFun:=Wm α β
 invFun:=Wm α.symm β.symm
 left_inv:=Yc α β
 right_inv:=Yc α.symm β.symm
def Vk:_e (Fin 2):=1
def Vl:_e (Fin 2):=Equiv.swap 0 1
def XO (S:Finset ℕ) (t:ℕ) (x:Fin t):Fin t:=if x.1/2∈S then if x.1 % 2=0 then if hlt:x.1+1<t then ⟨x.1+1,hlt⟩ else x
  else ⟨x.1-1,by omega⟩
 else x
lemma Zy (S:Finset ℕ) (t:ℕ):
   _Z (XO S t):=by
 intro x;unfold XO
 by_cases hS:x.1/2∈S
 · simp only[_U hS]
   by_cases he:x.1 % 2=0
   · simp only[_U he]
     by_cases hlt:x.1+1<t
     · simp only[_V hlt]
       have q1:(x.1+1)/2=x.1/2:=by omega
       have q0:(x.1+1) % 2≠0:=by omega
       simp only[q1,_U hS,_ac q0];ext;simp
     · simp only[_U hS,_U he,_aF hlt]
   · simp only[_ac he]
     have q1:(x.1-1)/2=x.1/2:=by omega
     have q0:(x.1-1) % 2=0:=by omega
     have hlt:x.1-1+1<t:=by omega
     simp only[q1,_U hS,_U q0,_V hlt];ext;simp;omega
 · simp only[_ac hS]
def WY (S:Finset ℕ) (t:ℕ):_e (Fin t):=(Zy S t).toPerm (XO S t)
def Vf (m:ℕ):_e (Fin (2*m)):=WY (_n m) (2*m)
noncomputable def VA (P:Finset (ℕ×ℕ)):ℕ:=_a6 (fun k=>Vd P (Vj k)) P.card
noncomputable def VB (P:Finset (ℕ×ℕ)):ℕ:=_a6 (fun m=>Vd P (Vf m)) P.card
noncomputable def Vm (S:Finset ℕ) (P:Finset (ℕ×ℕ)):ℕ:=_a6 (fun t=>Vd P (WY S t)) P.card
noncomputable def SW (P:Finset (ℕ×ℕ)) (z:ℕ×ℕ):Finset (ℕ×ℕ):=P.filter (fun q=>Vs q z)
noncomputable def NE (P:Finset (ℕ×ℕ)) (z:ℕ×ℕ):Finset (ℕ×ℕ):=P.filter (fun q=>Vs z q)
def VC {a:ℕ} (α:_e (Fin a)) (P:Finset (ℕ×ℕ)) (z:ℕ×ℕ):Prop:=Vd (SW P z) α
def VD {b:ℕ} (β:_e (Fin b)) (P:Finset (ℕ×ℕ)) (z:ℕ×ℕ):Prop:=Vd (NE P z) β
noncomputable def Wn {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
  (P:Finset (ℕ×ℕ)):Finset (ℕ×ℕ):=
 P.filter (fun z=>VC α P z/\VD β P z)
noncomputable def Wb {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
  (P:Finset (ℕ×ℕ)):Finset (ℕ×ℕ):=
 P \ Wn α β P
noncomputable def WD {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
  (P:Finset (ℕ×ℕ)):Finset (ℕ×ℕ)×Finset ℕ×Finset ℕ:=
 (Wb α β P,(Wn α β P).image _P,(Wn α β P).image _ar)
def WZ {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
  (P:Finset (ℕ×ℕ)):Prop:=
 ∃ x₁ x₂ x₃ y₁ y₂ y₃:ℕ,x₁<x₂/\x₂<x₃/\y₁<y₂/\y₂<y₃ /\
  (Wn α β P).image _P={x₁,x₂,x₃} /\
  (Wn α β P).image _ar={y₁,y₂,y₃} /\
  ¬ VC α (Wb α β P) (x₁,y₁) /\
  VC α (Wb α β P) (x₁,y₂) /\
  VC α (Wb α β P) (x₂,y₁) /\
  ¬ VD β (Wb α β P) (x₃,y₃) /\
  VD β (Wb α β P) (x₂,y₃) /\
  VD β (Wb α β P) (x₃,y₂)
def YS {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
  (O:Finset (ℕ×ℕ)) (X Y:Finset ℕ) (f:{x // x∈X} ≃ {y // y∈Y}):Prop:=
 ∀ x:{x // x∈X},VC α O (x.1,(f x).1)/\VD β O (x.1,(f x).1)
def Wc {X Y:Finset ℕ} (f:{x // x∈X} ≃ {y // y∈Y}):Prop:=∃ x₁ x₂:{x // x∈X},x₁.1<x₂.1/\(f x₁).1<(f x₂).1
def W0 {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
  (O:Finset (ℕ×ℕ)) {X Y:Finset ℕ} (f:{x // x∈X} ≃ {y // y∈Y}):Prop:=
 ∃ x₁ x₂:{x // x∈X},x₁.1<x₂.1/\(f x₂).1<(f x₁).1 /\
  VC α O (x₁.1,(f x₂).1)/\VD β O (x₂.1,(f x₁).1)
def WE {X Y:Finset ℕ} (f:{x // x∈X} ≃ {y // y∈Y}):ℕ:=(_b.filter (fun p:{x // x∈X}×{x // x∈X} =>p.1.1<p.2.1/\(f p.2).1<(f p.1).1)).card
def Xs {X Y:Finset ℕ} (f:{x // x∈X} ≃ {y // y∈Y}):Finset (ℕ×ℕ):=_b.image (fun x:{x // x∈X}=>(x.1,(f x).1))
noncomputable def Xc {n a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
  (σ:_e (Fin n)):
  {x // x∈(Wn α β (WX σ)).image _P} ≃
  {y // y∈(Wn α β (WX σ)).image _ar}:=by
 let I:=Wn α β (WX σ);let X:=I.image _P;let Y:=I.image _ar
 have q1:∀ x∈X,x<n:=fun x hx=>by
  rcases _d.mp hx with ⟨p,hpI,rfl⟩;rcases _d.mp (_a.mp hpI).1 with ⟨i,_,hi⟩;rw[← hi];exact i.isLt
 have q0:∀ y∈Y,y<n:=fun y hy=>by
  rcases _d.mp hy with ⟨p,hpI,rfl⟩;rcases _d.mp (_a.mp hpI).1 with ⟨i,_,hi⟩;rw[← hi];exact (σ i).isLt
 have q2:∀ x (hx:x∈X),(σ ⟨x,q1 x hx⟩).1∈Y:=fun x hx=>by
  rcases _d.mp hx with ⟨p,hpI,rfl⟩;rcases _d.mp (_a.mp hpI).1 with ⟨i,_,hi⟩
  have hp1:p.1=i.1:=by rw[← hi]
  have hp2:p.2=(σ i).1:=by rw[← hi]
  have q4:(⟨p.1,q1 p.1 hx⟩:Fin n)=i:=_K hp1;rw[q4,← hp2];exact _I _ar hpI
 have q3:∀ y (hy:y∈Y),(σ.symm ⟨y,q0 y hy⟩).1∈X:=fun y hy=>by
  rcases _d.mp hy with ⟨p,hpI,rfl⟩;rcases _d.mp (_a.mp hpI).1 with ⟨i,_,hi⟩
  have hp1:p.1=i.1:=by rw[← hi]
  have hp2:p.2=(σ i).1:=by rw[← hi]
  have q4:(⟨p.2,q0 p.2 hy⟩:Fin n)=σ i:=_K hp2;rw[q4,Equiv.symm_apply_apply,← hp1];exact _I _P hpI
 exact
  { toFun:=fun x=>⟨(σ ⟨x.1,q1 x.1 x.2⟩).1,q2 x.1 x.2⟩
    invFun:=fun y=>⟨(σ.symm ⟨y.1,q0 y.1 y.2⟩).1,q3 y.1 y.2⟩
    left_inv:=fun x=>by
     ext;have h1:(⟨(σ ⟨x.1,q1 x.1 x.2⟩).1,q0 _ (q2 x.1 x.2)⟩:Fin n) =σ ⟨x.1,q1 x.1 x.2⟩:=_K rfl
     show (σ.symm ⟨(σ ⟨x.1,q1 x.1 x.2⟩).1,q0 _ (q2 x.1 x.2)⟩).1=x.1
     rw[h1,Equiv.symm_apply_apply]
    right_inv:=fun y=>by
     ext;have h1:(⟨(σ.symm ⟨y.1,q0 y.1 y.2⟩).1,q1 _ (q3 y.1 y.2)⟩:Fin n) =σ.symm ⟨y.1,q0 y.1 y.2⟩:=_K rfl
     show (σ ⟨(σ.symm ⟨y.1,q0 y.1 y.2⟩).1,q1 _ (q3 y.1 y.2)⟩).1=y.1
     rw[h1,Equiv.apply_symm_apply] }
noncomputable def Xd {n a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
  (σ₀:_e (Fin n))
  (f:{x // x∈(Wn α β (WX σ₀)).image _P} ≃
    {y // y∈(Wn α β (WX σ₀)).image _ar}):
  _e (Fin n):=by
 let I:=Wn α β (WX σ₀);let X:=I.image _P;let Y:=I.image _ar
 have q2:∀ x∈X,x<n:=fun x hx=>by
  rcases _d.mp hx with ⟨p,hpI,rfl⟩;rcases _d.mp (_a.mp hpI).1 with ⟨i,_,hi⟩;rw[← hi];exact i.isLt
 have q1:∀ y∈Y,y<n:=fun y hy=>by
  rcases _d.mp hy with ⟨p,hpI,rfl⟩;rcases _d.mp (_a.mp hpI).1 with ⟨i,_,hi⟩;rw[← hi];exact (σ₀ i).isLt
 have q0:∀ i:Fin n,i.1∈X↔(σ₀ i).1∈Y:=fun i=>by
  constructor
  · intro hi
    rcases _d.mp hi with ⟨p,hpI,hp1⟩;rcases _d.mp (_a.mp hpI).1 with ⟨j,_,hj⟩
    have hji:j=i:=_K (by rw[← hp1,← hj])
    rw[← hji]
    have:(σ₀ j).1=p.2:=by rw[← hj]
    rw[this];exact _I _ar hpI
  · intro hi
    rcases _d.mp hi with ⟨p,hpI,hp2⟩;rcases _d.mp (_a.mp hpI).1 with ⟨j,_,hj⟩
    have hji:j=i:=σ₀.injective (_K (by rw[← hp2,← hj]))
    rw[← hji]
    have:j.1=p.1:=by rw[← hj]
    rw[this];exact _I _P hpI
 exact
  { toFun:=fun i =>if h:i.1∈X then ⟨(f ⟨i.1,h⟩).1,q1 _ (f ⟨i.1,h⟩).2⟩ else σ₀ i
    invFun:=fun j =>if h:j.1∈Y then ⟨(f.symm ⟨j.1,h⟩).1,q2 _ (f.symm ⟨j.1,h⟩).2⟩ else σ₀.symm j
    left_inv:=fun i=>by
     by_cases h:i.1∈X
     · simp only[_V h]
       have hY:(f ⟨i.1,h⟩).1∈Y:=(f ⟨i.1,h⟩).2;simp only[_V hY];ext;have heq:(⟨(f ⟨i.1,h⟩).1,hY⟩:{y // y∈Y})=f ⟨i.1,h⟩:=Subtype.ext rfl
       show (f.symm ⟨(f ⟨i.1,h⟩).1,hY⟩).1=i.1
       rw[heq,Equiv.symm_apply_apply]
     · simp only[_aF h]
       have hY:(σ₀ i).1∉Y:=fun hy=>h ((q0 i).mpr hy)
       simp only[_aF hY,Equiv.symm_apply_apply]
    right_inv:=fun j=>by
     by_cases h:j.1∈Y
     · simp only[_V h]
       have hX:(f.symm ⟨j.1,h⟩).1∈X:=(f.symm ⟨j.1,h⟩).2;simp only[_V hX];ext;have heq:(⟨(f.symm ⟨j.1,h⟩).1,hX⟩:{x // x∈X})=f.symm ⟨j.1,h⟩:=Subtype.ext rfl
       show (f ⟨(f.symm ⟨j.1,h⟩).1,hX⟩).1=j.1
       rw[heq,Equiv.apply_symm_apply]
     · simp only[_aF h]
       have hX:(σ₀.symm j).1∉X:=fun hx=>h (by
        have:=(q0 (σ₀.symm j)).mp hx;simpa using this)
       simp only[_aF hX,Equiv.apply_symm_apply] }
def WF {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
  (P:Finset (ℕ×ℕ)):Prop:=
 ∃ x₁ x₂ x₃ y₁ y₂ y₃:ℕ,x₁<x₂/\x₂<x₃/\y₁<y₂/\y₂<y₃ /\
  (Wn α β P).image _P={x₁,x₂,x₃} /\
  (Wn α β P).image _ar={y₁,y₂,y₃} /\
  ¬ VC α P (x₁,y₁)/\VC α P (x₁,y₂)/\VC α P (x₂,y₁) /\
  ¬ VD β P (x₃,y₃)/\VD β P (x₂,y₃)/\VD β P (x₃,y₂)
def WG (Φ:Finset (ℕ×ℕ)->ℝ):Prop:=∀ (P:Finset (ℕ×ℕ)) (fx fy:ℕ->ℕ),(∀ p∈P,∀ q∈P,p.1<q.1->fx p.1<fx q.1) ->(∀ p∈P,∀ q∈P,p.2<q.2->fy p.2<fy q.2) ->(∀ p∈P,∀ q∈P,p.1=q.1->fx p.1=fx q.1) ->(∀ p∈P,∀ q∈P,p.2=q.2->fy p.2=fy q.2) ->Φ (P.image fun p=>(fx p.1,fy p.2))=Φ P
abbrev Vv (a b:ℕ):=Fin a×Fin b->Bool
def Vn {a b:ℕ} (p:ℝ) (g:Vv a b):ℝ:=∏ c:Fin a×Fin b,if g c then p else 1-p
def W1 {a b:ℕ} (p:ℝ) (F:Vv a b->ℝ):ℝ:=∑ g:Vv a b,Vn p g*F g
noncomputable def WH {a b:ℕ} (p:ℝ) (E:Vv a b->Prop):ℝ:=open Classical in W1 p (fun g=>if E g then 1 else 0)
def W2 {a b:ℕ} (g:Vv a b):Finset (ℕ×ℕ):=(_b.filter (fun c:Fin a×Fin b=>g c=true)).image (fun c=>(c.1.1,c.2.1))
def Xt {a b:ℕ} (g:Vv a b):Prop:=WC (W2 g)
noncomputable def Vo (lam:ℝ) (n:ℕ):ℝ:=_f (-lam)*lam^n/(_o n:ℝ)
noncomputable def W3 (lam:ℝ) (φ:ℕ->ℝ):ℝ:=∑' n:ℕ,Vo lam n*φ n
noncomputable def Vg (S:Finset ℕ) (n:ℕ):ℝ:=(∑ σ:_e (Fin n),(Vm S (WX σ):ℝ))/(_o n:ℝ)
noncomputable def Vp (n:ℕ):ℝ:=(∑ σ:_e (Fin n),(VA (WX σ):ℝ))/(_o n:ℝ)
noncomputable def Vw (n:ℕ):ℝ:=(∑ σ:_e (Fin n),(VB (WX σ):ℝ))/(_o n:ℝ)
noncomputable def Vx (T:ℝ):ℝ:=W3 (T^2) Vp
noncomputable def Vy (T:ℝ):ℝ:=W3 (T^2) Vw
def Vq {n:ℕ} (key:Fin n->ℕ) (τ:_e (Fin n)) (i j:Fin n):Prop:=key i<key j\/(key i=key j/\τ i<τ j)
lemma Xu {n:ℕ} (key:Fin n->ℕ) (τ:_e (Fin n)) (i:Fin n):
  ¬ Vq key τ i i:=by
 rintro (h | ⟨_,h⟩) <;> exact _4 _ h
lemma XP {n:ℕ} (key:Fin n->ℕ) (τ:_e (Fin n)) {i j k:Fin n}
   (h1:Vq key τ i j) (h2:Vq key τ j k):Vq key τ i k:=by
 rcases h1 with h1 | ⟨e1,t1⟩ <;> rcases h2 with h2 | ⟨e2,t2⟩
 · exact Or.inl (_H h1 h2)
 · exact Or.inl (e2 ▸ h1)
 · exact Or.inl (e1.symm ▸ h2)
 · exact Or.inr ⟨e1.trans e2,_H t1 t2⟩
lemma Yr {n:ℕ} (key:Fin n->ℕ) (τ:_e (Fin n)) (i j:Fin n):
   Vq key τ i j\/i=j\/Vq key τ j i:=by
 rcases _aB (key i) (key j) with h | h | h
 · exact Or.inl (Or.inl h)
 · rcases _aB (τ i) (τ j) with ht | ht | ht
   · exact Or.inl (Or.inr ⟨h,ht⟩)
   · exact Or.inr (Or.inl (τ.injective ht))
   · exact Or.inr (Or.inr (Or.inr ⟨h.symm,ht⟩))
 · exact Or.inr (Or.inr (Or.inl h))
open scoped Classical in
noncomputable def W4 {n:ℕ} (key:Fin n->ℕ) (τ:_e (Fin n)) (i:Fin n):Fin n:=⟨(_b.filter (fun j:Fin n=>Vq key τ j i)).card,by
  have q0:_b.filter (fun j:Fin n=>Vq key τ j i) ⊂ _b:=by
   rw[Finset.ssubset_iff_of_subset (_ap _ _)]
   exact ⟨i,_g i,by simp[Xu]⟩
  simpa using Finset.card_lt_card q0⟩
open scoped Classical in
lemma YT {n:ℕ} (key:Fin n->ℕ) (τ:_e (Fin n)) (i j:Fin n):
   W4 key τ i<W4 key τ j↔Vq key τ i j:=by
 have q0:∀ u v,Vq key τ u v->W4 key τ u<W4 key τ v:=by
   intro u v huv;rw[_z];dsimp only[W4]
   refine Finset.card_lt_card ?_
   rw[Finset.ssubset_iff_of_subset]
   · exact ⟨u,_a.mpr ⟨_g u,huv⟩,by simp[Xu]⟩
   · intro w hw
     exact _a.mpr ⟨_g w,XP key τ (_a.mp hw).2 huv⟩
 constructor
 · intro hlt
   rcases Yr key τ i j with h | rfl | h
   · exact h
   · exact _0 hlt (_4 _)
   · exact _0 (_H hlt (q0 j i h)) (_4 _)
 · exact q0 i j
noncomputable def WI {n:ℕ} (key:Fin n->ℕ) (τ:_e (Fin n)):_e (Fin n):=Equiv.ofBijective (W4 key τ)
  ((Fintype.bijective_iff_injective_and_card _).mpr
   ⟨fun i j hij=>by
    rcases Yr key τ i j with h | h | h
    · exact _0 ((YT key τ i j).mpr h) (by rw[hij];exact _4 _)
    · exact h
    · exact _0 ((YT key τ j i).mpr h) (by rw[hij];exact _4 _),rfl⟩)
open scoped Classical in
noncomputable def WJ {a b n:ℕ} (fx:Fin n->Fin a) (fy:Fin n->Fin b)
  (τx τy:_e (Fin n)):_e (Fin n):=
 WI (fun k=>(fy k).1) τy*(WI (fun k=>(fx k).1) τx)⁻¹
def W5 {a b n:ℕ} (fx:Fin n->Fin a) (fy:Fin n->Fin b):Finset (ℕ×ℕ):=_b.image (fun k:Fin n=>((fx k).1,(fy k).1))
noncomputable def VE (M:ℕ) (p:ℝ) (n:ℕ):ℝ:=if n<=M then ((_aZ M n:ℝ)^2)*(_o n:ℝ)*p^n*(1-p)^(M*M-n)
 else 0
def W6 {n:ℕ} (p x:Fin (n+1)) (h:x≠p):Fin n:=if hx:x.1<p.1 then ⟨x.1,by have:=p.isLt;omega⟩
 else ⟨x.1-1,by
  have:=x.isLt;have hne:x.1≠p.1:=fun e=>h (_K e);omega⟩
lemma Yd {n:ℕ} (p:Fin (n+1)) (k:Fin n):
   W6 p (p.succAbove k) (p.succAbove_ne k)=k:=by
 ext
 by_cases hk:k.castSucc<p
 · have h1:p.succAbove k=k.castSucc:=Fin.succAbove_of_castSucc_lt p k hk
   have h2:k.1<p.1:=hk;simp only[W6,h1,Fin.val_castSucc,_V h2]
 · have h1:p.succAbove k=k.succ:=Fin.succAbove_of_le_castSucc p k (_bX.mp hk)
   have h2:¬ k.1+1<p.1:=by have:p.1<=k.1:=_bX.mp hk;omega
   simp only[W6,h1,Fin.val_succ,_aF h2];omega
lemma Ye {n:ℕ} (p x:Fin (n+1)) (h:x≠p):
   p.succAbove (W6 p x h)=x:=by
 ext
 have hne:x.1≠p.1:=fun e=>h (_K e)
 by_cases hx:x.1<p.1
 · have h1:(W6 p x h).castSucc<p:=by
    rw[_z,Fin.val_castSucc];simp only[W6,_V hx];exact hx
   rw[Fin.succAbove_of_castSucc_lt p _ h1,Fin.val_castSucc];simp only[W6,_V hx]
 · have h1:p<=(W6 p x h).castSucc:=by
    rw[Fin.le_def,Fin.val_castSucc];simp only[W6,_aF hx];omega
   rw[Fin.succAbove_of_le_castSucc p _ h1,Fin.val_succ];simp only[W6,_aF hx];omega
lemma YU {n:ℕ} {p x:Fin (n+1)} {h:x≠p} {k:Fin n}:
  W6 p x h=k↔x=p.succAbove k:=
 ⟨fun e=>by rw[← e,Ye],fun e=>by subst e;exact Yd p k⟩
def W7 {n:ℕ} (σ:_e (Fin (n+1))) (i:Fin (n+1)):_e (Fin n):=
 let y:=σ i
 { toFun:=fun k=>W6 y (σ (i.succAbove k)) (fun h=>i.succAbove_ne k (σ.injective h))
   invFun:=fun k=>W6 i (σ.symm (y.succAbove k))
    (fun h=>y.succAbove_ne k (by have:=_J σ h;simp[y] at this))
   left_inv:=fun k=>by
    dsimp only;rw[YU,Equiv.symm_apply_eq,Ye]
   right_inv:=fun k=>by
    dsimp only;rw[YU,Ye,Equiv.apply_symm_apply] }
def Vr (q:ℝ) (b:Bool):ℝ:=if b then q else 1-q
def WK {m:ℕ} (q:ℝ) (v:Fin m->Bool):ℝ:=∏ i:Fin m,Vr q (v i)
def Wo (b l w:Bool):Bool×Bool:=match b,l with
 | false,false=>(w,w)
 | true,false=>(true,false)
 | false,true=>(false,true)
 | true,true=>(false,false)
def WL:∀ {m:ℕ},(Fin m->Bool)->Bool->(Fin m->Bool)->(Fin m->Bool)×Bool
 | 0,_,l,_=>(Fin.elim0,l)
 | _+1,bot,l,row =>
  let q1:=Wo (bot 0) l (row 0)
  let q0:=WL (fun i=>bot i.succ) q1.2 (fun i=>row i.succ)
  (_M q1.1 q0.1,q0.2)
def Wp:∀ {k m:ℕ},(Fin m->Bool)->(Fin k->Bool)->(Fin k->Fin m->Bool) ->(Fin m->Bool)×(Fin k->Bool)
 | 0,_,bot,_,_=>(bot,Fin.elim0)
 | _+1,_,bot,left,grid =>
   let r1:=WL bot (left 0) (grid 0)
   let q0:=Wp r1.1 (fun j=>left j.succ) (fun j=>grid j.succ)
   (q0.1,_M r1.2 q0.2)
def Vz {k m:ℕ} (bot:Fin m->Bool) (left:Fin k->Bool) (grid:Fin k->Fin m->Bool):
  ∀ (j:ℕ) (i:ℕ),j<=k->i<=m->ℕ
 | 0,0,_,_=>0
 | 0,i+1,hj,hi=>Vz bot left grid 0 i hj (by omega)+if bot ⟨i,hi⟩ then 1 else 0
 | j+1,0,hj,hi=>Vz bot left grid j 0 (by omega) hi+if left ⟨j,hj⟩ then 1 else 0
 | j+1,i+1,hj,hi =>max (max (Vz bot left grid (j+1) i hj (by omega))
     (Vz bot left grid j (i+1) (by omega) hi))
    (Vz bot left grid j i (by omega) (by omega)+if grid ⟨j,hj⟩ ⟨i,hi⟩ then 1 else 0)
noncomputable def W8 (S:Finset ℕ) (P:Finset (ℕ×ℕ)) (q:ℕ×ℕ):ℕ:=1+_a6 (fun t=>Vd (SW P q) (WY S t)) P.card
noncomputable def WM (P:Finset (ℕ×ℕ)) (q:ℕ×ℕ):ℕ:=1+_a6 (fun b=>Vd (NE P q) (Vj b)) P.card
noncomputable def WN (e x:ℕ×ℕ) (P:Finset (ℕ×ℕ)):Finset (ℕ×ℕ):=P.filter (fun q=>Vs e q/\Vs q x)
def W9:_e (Fin 7) where
 toFun:=![2,3,0,5,6,1,4]
 invFun:=![2,5,0,1,6,3,4]
 left_inv:=by decide
 right_inv:=by decide
def Va:_e (Fin 8) where
 toFun:=![0,3,4,1,6,7,2,5]
 invFun:=![0,3,6,1,2,7,4,5]
 left_inv:=by decide
 right_inv:=by decide
def WO (s:Bool) (P:Finset (ℕ×ℕ)) (e x:ℕ×ℕ):Prop:=if s then (WN e x P).card=8/\Vd (WN e x P) Va
 else (WN e x P).card=7/\Vd (WN e x P) W9
def XQ (S:Finset ℕ) (r:ℕ) (s:Bool) (P:Finset (ℕ×ℕ)) (e x:ℕ×ℕ):Prop:=
 let sv:ℕ:=if s then 1 else 0
 (2*r+1<=W8 S P e) /\
 (∀ q∈P,q∉WN e x P->q≠e->q≠x->Vs q x->W8 S P q<=W8 S P e) /\
 (∀ q∈P,q∉WN e x P->q≠e->q≠x->Vs e q->WM P q<=WM P x) /\
 (∀ q∈P,q∉WN e x P->q≠e->q≠x->¬ Vs q x->¬ Vs e q ->¬ (W8 S P e+sv+2<=W8 S P q/\WM P x+2<=WM P q)) /\
 (∀ e'∈P,e'∉WN e x P->e'≠e->e'≠x->Vs e' x ->W8 S P e'=W8 S P e->Vu e' e->(WN e' x P \ WN e x P).Nonempty) /\
 (∀ x'∈P,x'∉WN e x P->x'≠e->x'≠x->Vs e x' ->WM P x'=WM P x->Vu x' x->(WN e x' P \ WN e x P).Nonempty)
def Wq {α:Type*} (A:Finset α) (w:α->ℝ):Prop:=(∀ y∈A,0<=w y)/\∑ y∈A,w y=1
def Wr (N:ℕ) (A:Finset (Fin N->Bool)) (x:Fin N->Bool)
  (w:(Fin N->Bool)->ℝ):ℝ:=
 ∑ i:Fin N,(∑ y∈A,if y i≠x i then w y else 0)^2
noncomputable def VF (N:ℕ) (A:Finset (Fin N->Bool)) (x:Fin N->Bool):ℝ:=sInf {r:ℝ | ∃ w,Wq A w/\Wr N A x w=r}
def WP {N:ℕ} (p:ℝ) (A:Finset (Fin N->Bool)):ℝ:=∑ x∈A,WK p x
noncomputable def Ws (S:Finset ℕ) (i:ℕ) (P:Finset (ℕ×ℕ)):ℕ:=((_n (P.card+1)).filter (fun b=>WF (WY S (2*i)) (Vj b) P)).card
def Wd (M h_q r:ℕ) (dx dy:ℕ):Finset (Fin M×Fin M):=_b.filter (fun c:Fin M×Fin M =>(2*r+dx)*h_q<=c.1.1/\c.1.1<(2*r+dx+1)*h_q /\
  (2*r+dy)*h_q<=c.2.1/\c.2.1<(2*r+dy+1)*h_q)
def Vb (M h_q:ℕ) (r:ℕ) (g:Vv M M):Prop:=(∃ c∈Wd M h_q r 0 0,g c=true) /\
 (∃ c∈Wd M h_q r 1 0,g c=true) /\
 (∃ c∈Wd M h_q r 0 1,g c=true) /\
 (∃ c∈Wd M h_q r 1 1,g c=true)
def Vh (M K:ℕ) (p:ℝ) (g:Vv M M):Prop:=∀ e x:Fin M×Fin M,e.1.1<x.1.1->e.2.1<x.2.1 ->VA (WN (e.1.1,e.2.1) (x.1.1,x.2.1) (W2 g))<=2*K+2 ->((x.1.1-e.1.1:ℕ):ℝ)*((x.2.1-e.2.1:ℕ):ℝ)*p<=400*((K+1:ℕ):ℝ)^2
def Xv (M m:ℕ) (p B A0:ℝ) (g:Vv M M):Prop:=∃ (u v:Fin m->Fin M×Fin M),(∀ j,g (u j)=true/\g (v j)=true) /\
  (∀ j,(u j).1.1<(v j).1.1/\(u j).2.1<(v j).2.1) /\
  (∀ j (hj:j+1 < m),(v ⟨j,by omega⟩).1.1<(u ⟨j+1,hj⟩).1.1 /\
    (v ⟨j,by omega⟩).2.1<(u ⟨j+1,hj⟩).2.1) /\
  (∀ hm:0 < m,(((v ⟨m-1,by omega⟩).1.1-(u ⟨0,hm⟩).1.1:ℕ):ℝ) *(((v ⟨m-1,by omega⟩).2.1-(u ⟨0,hm⟩).2.1:ℕ):ℝ)*p<=B) /\
  (∀ j,(((v j).1.1-(u j).1.1:ℕ):ℝ)*(((v j).2.1-(u j).2.1:ℕ):ℝ)*p<=A0)
def Yf (M m:ℕ) (p A0 a b:ℝ) (g:Vv M M):Prop:=∃ (u v:Fin m->Fin M×Fin M),(∀ j,g (u j)=true/\g (v j)=true) /\
  (∀ j,(u j).1.1<(v j).1.1/\(u j).2.1<(v j).2.1) /\
  (∀ j (hj:j+1 < m),(v ⟨j,by omega⟩).1.1<(u ⟨j+1,hj⟩).1.1 /\
    (v ⟨j,by omega⟩).2.1<(u ⟨j+1,hj⟩).2.1) /\
  (∀ hm:0 < m,(((v ⟨m-1,by omega⟩).1.1-(u ⟨0,hm⟩).1.1:ℕ):ℝ)<=a /\
   (((v ⟨m-1,by omega⟩).2.1-(u ⟨0,hm⟩).2.1:ℕ):ℝ)<=b) /\
  (∀ j,(((v j).1.1-(u j).1.1:ℕ):ℝ)*(((v j).2.1-(u j).2.1:ℕ):ℝ)*p<=A0)
noncomputable def We (M:ℕ) (p A0 α β:ℝ) (g:Vv M M):ℕ->(Fin M×Fin M)->ℝ
 | 0,u =>(if g u=true then 1 else 0) *∑ v∈_b.filter (fun c:Fin M×Fin M =>u.1.1<c.1.1/\u.2.1<c.2.1 /\
   ((c.1.1-u.1.1:ℕ):ℝ)*((c.2.1-u.2.1:ℕ):ℝ)*p<=A0),
   (if g v=true then 1 else 0) *
   _f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ)))
 | k+1,u =>(if g u=true then 1 else 0) *∑ v∈_b.filter (fun c:Fin M×Fin M =>u.1.1<c.1.1/\u.2.1<c.2.1 /\
   ((c.1.1-u.1.1:ℕ):ℝ)*((c.2.1-u.2.1:ℕ):ℝ)*p<=A0),
   (if g v=true then 1 else 0) *
   _f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ))) *
   ∑ u'∈_b.filter (fun c:Fin M×Fin M=>v.1.1<c.1.1/\v.2.1<c.2.1),_f (-(α*((u'.1.1-v.1.1:ℕ):ℝ)+β*((u'.2.1-v.2.1:ℕ):ℝ))) *We M p A0 α β g k u'
noncomputable def WQ:ℝ:=1/10^9
noncomputable def WR:ℝ:=(WQ/4)^7/((_o 7:ℝ)^2)
def Xw (M:ℕ) (e_c x_c:Fin M×Fin M):Finset (Fin M×Fin M):=_b.filter (fun c:Fin M×Fin M =>e_c.1.1<c.1.1/\c.1.1<x_c.1.1/\e_c.2.1<c.2.1/\c.2.1<x_c.2.1)
def Vc (M:ℕ) (S:Finset ℕ) (r i:ℕ) (T:ℝ) (e_c x_c:Fin M×Fin M) (g:Vv M M):Prop:=
 let e:ℕ×ℕ:=(e_c.1.1,e_c.2.1);let x:ℕ×ℕ:=(x_c.1.1,x_c.2.1);let q0:Finset (ℕ×ℕ):=W2 g \ WN e x (W2 g)
 g e_c=true/\g x_c=true/\WC q0/\(q0.card:ℝ)<=100*T^2 /\
 W8 S q0 e=2*i-1/\XQ S r false q0 e x
noncomputable def WS (M:ℕ) (p:ℝ):Finset ((Fin M×Fin M)×(Fin M×Fin M)):=_b.filter (fun pr:(Fin M×Fin M)×(Fin M×Fin M) =>pr.1.1.1+1<pr.2.1.1/\pr.1.2.1+1<pr.2.2.1 /\
  WQ<=((pr.2.1.1-pr.1.1.1-1:ℕ):ℝ)*((pr.2.2.1-pr.1.2.1-1:ℕ):ℝ)*p)
lemma Wf {p q r:ℕ×ℕ} (h1:Vs p q) (h2:Vs q r):Vs p r:=⟨_H h1.1 h2.1,_H h1.2 h2.2⟩
lemma Yg {p q r:ℕ×ℕ} (h1:Vt p q) (h2:Vs q r):Vs p r:=⟨_bA h1.1 h2.1,_bA h1.2 h2.2⟩
lemma Yh {p q r:ℕ×ℕ} (h1:Vs p q) (h2:Vt q r):Vs p r:=⟨_E h1.1 h2.1,_E h1.2 h2.2⟩
lemma Xx {n:ℕ} (σ:_e (Fin n)):(WX σ).card=n:=by
 unfold WX;rw[_N]
 · simp
 · intro i j h
   exact _K (_C h).1
lemma XR {P Q:Finset (ℕ×ℕ)} (hPQ:P⊆Q) {k:ℕ} {τ:_e (Fin k)}
  (h:Vd P τ):Vd Q τ:=by
 rcases h with ⟨f,hfP,hfx,hfy⟩
 exact ⟨f,fun i=>hPQ (hfP i),hfx,hfy⟩
lemma YV {P:Finset (ℕ×ℕ)} {k:ℕ} {τ:_e (Fin k)}
  (h:Vd P τ):k<=P.card:=by
 rcases h with ⟨f,hfP,hfx,_⟩
 have q1:_au f:=by
  intro i j hij
  rcases _aB i j with hlt | heq | hgt
  · exact _0 (_J _P hij) (_a9 (hfx i j hlt))
  · exact heq
  · exact _0 (_J _P hij) (_D (hfx j i hgt))
 have q0:_b.image f⊆P:=by
  intro p hp;rcases _d.mp hp with ⟨i,_,rfl⟩;exact hfP i
 calc
  k=Fintype.card (Fin k):=(_7 k).symm
  _ = (_b.image f).card:=(_N _ q1).symm
  _ <= P.card:=_2 q0
lemma XS (P:Finset (ℕ×ℕ)) (τ:_e (Fin 0)):Vd P τ:=⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
lemma Yi {P:Finset (ℕ×ℕ)} {a b:ℕ}
   (α:_e (Fin a)) (β:_e (Fin b)):
   Vd P (Ve α β) ↔
     ∃ (f:Fin a->ℕ×ℕ) (g:Fin b->ℕ×ℕ),(∀ i,f i∈P)/\(∀ j,g j∈P) /\
       (∀ i₁ i₂,i₁ < i₂->(f i₁).1<(f i₂).1) /\
       (∀ i₁ i₂,α i₁<α i₂↔(f i₁).2<(f i₂).2) /\
       (∀ j₁ j₂,j₁<j₂->(g j₁).1<(g j₂).1) /\
       (∀ j₁ j₂,β j₁<β j₂↔(g j₁).2<(g j₂).2) /\
       (∀ i j,Vs (f i) (g j)):=by
 constructor
 · rintro ⟨h,hP,hx,hy⟩
   refine ⟨fun i=>h (Fin.castAdd b i),fun j=>h (Fin.natAdd a j),fun i=>hP _,fun j=>hP _,?_,?_,?_,?_,?_⟩
   · intro i₁ i₂ hi
     exact hx _ _ (_z.mpr (by simpa only [Fin.val_castAdd] using _z.mp hi))
   · intro i₁ i₂
     have:=hy (Fin.castAdd b i₁) (Fin.castAdd b i₂);simp only[Ve,Wm,Equiv.coe_fn_mk,Fin.val_castAdd,_V i₁.isLt,_V i₂.isLt,_z,Fin.eta] at this;exact this
   · intro j₁ j₂ hj
     exact hx _ _ (_z.mpr (by simp only[Fin.val_natAdd];exact Nat.add_lt_add_left (_z.mp hj) a))
   · intro j₁ j₂
     have:=hy (Fin.natAdd a j₁) (Fin.natAdd a j₂)
     have h1:¬ (a+j₁.1<a):=by omega
     have h2:¬ (a+j₂.1<a):=by omega
     have hs1:(⟨a+j₁.1-a,by omega⟩:Fin b)=j₁:=by ext;simp
     have hs2:(⟨a+j₂.1-a,by omega⟩:Fin b)=j₂:=by ext;simp
     simp only[Ve,Wm,Equiv.coe_fn_mk,Fin.val_natAdd,_aF h1,_aF h2,hs1,hs2,_z,add_lt_add_iff_left] at this;exact this
   · intro i j
     constructor
     · exact hx (Fin.castAdd b i) (Fin.natAdd a j) (_z.mpr (by
         simp only[Fin.val_castAdd,Fin.val_natAdd];have:=i.isLt;omega))
     · have:=(hy (Fin.castAdd b i) (Fin.natAdd a j)).mp
       apply this
       have h2:¬ (a+j.1<a):=by omega
       simp only[Ve,Wm,Equiv.coe_fn_mk,Fin.val_castAdd,Fin.val_natAdd,_V i.isLt,_aF h2,_z];have hi:=(α i).isLt;omega
 · rintro ⟨f,g,hfP,hgP,hfx,hfy,hgx,hgy,hfg⟩
   let h:Fin (a+b)->ℕ×ℕ:=fun x =>if hx:x.1<a then f ⟨x.1,hx⟩ else g ⟨x.1-a,by omega⟩
   refine ⟨h,?_,?_,?_⟩
   · intro x
     dsimp only[h]
     split_ifs with hx
     · exact hfP _
     · exact hgP _
   · intro x y hxy
     dsimp only[h]
     split_ifs with hx hy hy
     · exact hfx _ _ (_z.mpr (_z.mp hxy))
     · exact (hfg _ _).1
     · exfalso;have:=_z.mp hxy;omega
     · exact hgx _ _ (_z.mpr (by have:=_z.mp hxy;dsimp only;omega))
   · intro x y
     simp only[h,Ve,Equiv.coe_fn_mk,Wm]
     split_ifs with hx hy hy
     · have:=hfy ⟨x.1,hx⟩ ⟨y.1,hy⟩
       simpa only [_z] using this
     · constructor
       · intro _;exact (hfg _ _).2
       · intro _
         simp only[_z];have:=(α ⟨x.1,hx⟩).isLt;omega
     · constructor
       · intro hlt
         exfalso;simp only[_z] at hlt;have:=(α ⟨y.1,hy⟩).isLt;omega
       · intro hlt
         exfalso
         have:=(hfg ⟨y.1,hy⟩ ⟨x.1-a,by omega⟩).2
         omega
     · have:=hgy ⟨x.1-a,by omega⟩ ⟨y.1-a,by omega⟩
       simpa only [_z,add_lt_add_iff_left] using this
lemma WT {a:ℕ} {α:_e (Fin a)} {P Q:Finset (ℕ×ℕ)} (hPQ:P⊆Q)
  {z:ℕ×ℕ} (hz:VC α P z):VC α Q z:=
 XR (Finset.filter_subset_filter _ hPQ) hz
lemma WU {b:ℕ} {β:_e (Fin b)} {P Q:Finset (ℕ×ℕ)} (hPQ:P⊆Q)
  {z:ℕ×ℕ} (hz:VD β P z):VD β Q z:=
 XR (Finset.filter_subset_filter _ hPQ) hz
lemma Vi {a:ℕ} {α:_e (Fin a)} {P:Finset (ℕ×ℕ)} {z z':ℕ×ℕ}
  (hz:VC α P z) (hle:Vt z z'):VC α P z':=by
 refine XR ?_ hz
 intro q hq;simp only[SW,_a] at hq ⊢;exact ⟨hq.1,Yh hq.2 hle⟩
lemma WV {b:ℕ} {β:_e (Fin b)} {P:Finset (ℕ×ℕ)} {z z':ℕ×ℕ}
  (hz:VD β P z') (hle:Vt z z'):VD β P z:=by
 refine XR ?_ hz
 intro q hq;simp only[NE,_a] at hq ⊢;exact ⟨hq.1,Yg hle hq.2⟩
lemma Ys {P:Finset (ℕ×ℕ)} {a b:ℕ}
   (α:_e (Fin a)) (β:_e (Fin b)):
   Vd P (Ve (Ve α Vk) β) ↔
     ∃ p∈Wn α β P,∃ q∈Wn α β P,Vs p q:=by
 rw[Yi];constructor
 · rintro ⟨f,g,hfP,hgP,hfx,hfy,hgx,hgy,hfg⟩
   have hα12:Vd (_b.image f) (Ve α Vk):=by
     refine ⟨f,fun i=>_I f (_g i),hfx,hfy⟩
   rw[Yi] at hα12;rcases hα12 with ⟨fA,fM,hfA,hfM,hfAx,hfAy,hfMx,hfMy,hfAM⟩
   have q4:∀ i,fA i∈P:=fun i=>by
     rcases _d.mp (hfA i) with ⟨u,_,hu⟩;rw[← hu];exact hfP u
   have q1:∀ i,fM i∈P:=fun i=>by
     rcases _d.mp (hfM i) with ⟨u,_,hu⟩;rw[← hu];exact hfP u
   have q3:∀ i j,Vs (fM i) (g j):=fun i j=>by
     rcases _d.mp (hfM i) with ⟨u,_,hu⟩;rw[← hu];exact hfg u j
   let p:=fM 0;let q:=fM 1
   have hpq:Vs p q:=by
     refine ⟨hfMx 0 1 (by decide),(hfMy 0 1).mp (by decide)⟩
   have hpU:VC α P p:=by
     refine ⟨fA,fun i=>?_,hfAx,hfAy⟩
     simp only[SW,_a];exact ⟨q4 i,hfAM i 0⟩
   have hqS:VD β P q:=by
     refine ⟨g,fun j=>?_,hgx,hgy⟩
     simp only[NE,_a];exact ⟨hgP j,q3 1 j⟩
   have hpS:VD β P p:=WV hqS ⟨_p hpq.1,_p hpq.2⟩;have hqU:VC α P q:=Vi hpU ⟨_p hpq.1,_p hpq.2⟩
   refine ⟨p,?_,q,?_,hpq⟩
   · simp only[Wn,_a];exact ⟨q1 0,hpU,hpS⟩
   · simp only[Wn,_a];exact ⟨q1 1,hqU,hqS⟩
 · rintro ⟨p,hpI,q,hqI,hpq⟩
   simp only[Wn,_a] at hpI hqI;rcases hpI.2.1 with ⟨fA,hfA,hfAx,hfAy⟩;rcases hqI.2.2 with ⟨g,hg,hgx,hgy⟩
   let fM:Fin 2->ℕ×ℕ:=fun i=>if i=0 then p else q
   let f:Fin (a+2)->ℕ×ℕ:=fun x =>if hx:x.1<a then fA ⟨x.1,hx⟩ else fM ⟨x.1-a,by omega⟩
   have q0:∀ x:Fin (a+2),Vt (f x) q:=by
     intro x;dsimp only[f]
     split_ifs with hx
     · have hlt:=Wf (_a.mp (hfA ⟨x.1,hx⟩)).2 hpq
       exact ⟨_p hlt.1,_p hlt.2⟩
     · dsimp only[fM]
       split_ifs
       · exact ⟨_p hpq.1,_p hpq.2⟩
       · exact ⟨le_refl _,le_refl _⟩
   have hα12_spec:(∀ x,f x∈P)/\(∀ x y,x<y->(f x).1<(f y).1) /\
       (∀ x y,Ve α Vk x<Ve α Vk y↔(f x).2<(f y).2):=by
     refine ⟨?_,?_,?_⟩
     · intro x;dsimp only[f];split_ifs with hx
       · exact (_a.mp (hfA _)).1
       · dsimp only[fM];split_ifs;exact hpI.1;exact hqI.1
     · intro x y hxy
       dsimp only[f]
       split_ifs with hx hy hy
       · exact hfAx _ _ (_z.mpr (_z.mp hxy))
       · have hlt:=(_a.mp (hfA ⟨x.1,hx⟩)).2
         dsimp only[fM];split_ifs
         · exact hlt.1
         · exact _H hlt.1 hpq.1
       · exfalso;have:=_z.mp hxy;omega
       · have hx0:x.1-a=0:=by have:=_z.mp hxy;omega
         have hy1:y.1-a=1:=by have:=_z.mp hxy;omega
         have h1:(⟨x.1-a,by omega⟩:Fin 2)=0:=_K hx0
         have h2:(⟨y.1-a,by omega⟩:Fin 2)=1:=_K hy1
         simp only[fM,h1,h2,if_true,show (1:Fin 2)≠0 by decide,if_false]
         exact hpq.1
     · intro x y
       simp only[f,Ve,Equiv.coe_fn_mk,Wm]
       split_ifs with hx hy hy
       · have:=hfAy ⟨x.1,hx⟩ ⟨y.1,hy⟩
         simpa only [_z] using this
       · constructor
         · intro _
           have hlt:=(_a.mp (hfA ⟨x.1,hx⟩)).2;dsimp only[fM];split_ifs
           · exact hlt.2
           · exact _H hlt.2 hpq.2
         · intro _
           simp only[_z];have:=(α ⟨x.1,hx⟩).isLt;omega
       · constructor
         · intro hlt
           exfalso;simp only[_z] at hlt;have:=(α ⟨y.1,hy⟩).isLt;omega
         · intro hlt
           exfalso;have q2:=(_a.mp (hfA ⟨y.1,hy⟩)).2;dsimp only[fM] at hlt
           split_ifs at hlt
           · exact _bB hlt q2.2
           · exact _bB hlt (_H q2.2 hpq.2)
       · have hxa:x.1-a=0\/x.1-a=1:=by omega
         have hya:y.1-a=0\/y.1-a=1:=by omega
         rcases hxa with hxa | hxa <;> rcases hya with hya | hya
         · have h1:(⟨x.1-a,by omega⟩:Fin 2)=0:=_K hxa
           have h2:(⟨y.1-a,by omega⟩:Fin 2)=0:=_K hya
           simp only[h1,h2,fM,if_true,lt_self_iff_false]
         · have h1:(⟨x.1-a,by omega⟩:Fin 2)=0:=_K hxa
           have h2:(⟨y.1-a,by omega⟩:Fin 2)=1:=_K hya
           simp only[h1,h2,fM,if_true,show (1:Fin 2)≠0 by decide,if_false,Vk,_e.coe_one,id_eq,_z,Fin.val_zero,Fin.val_one]
           exact ⟨fun _=>hpq.2,fun _=>by omega⟩
         · have h1:(⟨x.1-a,by omega⟩:Fin 2)=1:=_K hxa
           have h2:(⟨y.1-a,by omega⟩:Fin 2)=0:=_K hya
           simp only[h1,h2,fM,if_true,show (1:Fin 2)≠0 by decide,if_false,Vk,_e.coe_one,id_eq,_z,Fin.val_zero,Fin.val_one]
           exact ⟨fun h=>by omega,fun h=>_0 h (_bB hpq.2)⟩
         · have h1:(⟨x.1-a,by omega⟩:Fin 2)=1:=_K hxa
           have h2:(⟨y.1-a,by omega⟩:Fin 2)=1:=_K hya
           simp only[h1,h2,fM,show (1:Fin 2)≠0 by decide,if_false,lt_self_iff_false]
   refine ⟨f,g,hα12_spec.1,fun j=>(_a.mp (hg j)).1,hα12_spec.2.1,hα12_spec.2.2,hgx,hgy,fun i j=>?_⟩
   exact Yg (q0 i) (_a.mp (hg j)).2
lemma Yt {P:Finset (ℕ×ℕ)} {a b:ℕ}
   (α:_e (Fin a)) (β:_e (Fin b)):
   Vd P (Ve (Ve α Vl) β) ↔
     ∃ p∈Wn α β P,∃ q∈Wn α β P,Vu p q/\VC α P (p.1,q.2)/\VD β P (q.1,p.2):=by
 rw[Yi];constructor
 · rintro ⟨f,g,hfP,hgP,hfx,hfy,hgx,hgy,hfg⟩
   have hα21:Vd (_b.image f) (Ve α Vl):=⟨f,fun i=>_I f (_g i),hfx,hfy⟩
   rw[Yi] at hα21;rcases hα21 with ⟨fA,fM,hfA,hfM,hfAx,hfAy,hfMx,hfMy,hfAM⟩
   have q4:∀ i,fA i∈P:=fun i=>by
     rcases _d.mp (hfA i) with ⟨u,_,hu⟩;rw[← hu];exact hfP u
   have q1:∀ i,fM i∈P:=fun i=>by
     rcases _d.mp (hfM i) with ⟨u,_,hu⟩;rw[← hu];exact hfP u
   have q0:∀ i j,Vs (fM i) (g j):=fun i j=>by
     rcases _d.mp (hfM i) with ⟨u,_,hu⟩;rw[← hu];exact hfg u j
   let p:=fM 0;let q:=fM 1
   have hpq:Vu p q:=by
     refine ⟨hfMx 0 1 (by decide),(hfMy 1 0).mp (by decide)⟩
   have hU:VC α P (p.1,q.2):=by
     refine ⟨fA,fun i=>?_,hfAx,hfAy⟩
     simp only[SW,_a];exact ⟨q4 i,(hfAM i 0).1,(hfAM i 1).2⟩
   have hS:VD β P (q.1,p.2):=by
     refine ⟨g,fun j=>?_,hgx,hgy⟩
     simp only[NE,_a];exact ⟨hgP j,(q0 1 j).1,(q0 0 j).2⟩
   have hpI:p∈Wn α β P:=by
     simp only[Wn,_a];exact ⟨q1 0,Vi hU ⟨le_refl _,_p hpq.2⟩,WV hS ⟨_p hpq.1,le_refl _⟩⟩
   have hqI:q∈Wn α β P:=by
     simp only[Wn,_a];exact ⟨q1 1,Vi hU ⟨_p hpq.1,le_refl _⟩,WV hS ⟨le_refl _,_p hpq.2⟩⟩
   exact ⟨p,hpI,q,hqI,hpq,hU,hS⟩
 · rintro ⟨p,hpI,q,hqI,hpq,hU,hS⟩
   simp only[Wn,_a] at hpI hqI;rcases hU with ⟨fA,hfA,hfAx,hfAy⟩;rcases hS with ⟨g,hg,hgx,hgy⟩
   let fM:Fin 2->ℕ×ℕ:=fun i=>if i=0 then p else q
   let f:Fin (a+2)->ℕ×ℕ:=fun x =>if hx:x.1<a then fA ⟨x.1,hx⟩ else fM ⟨x.1-a,by omega⟩
   have q3:∀ x:Fin (a+2),Vt (f x) (q.1,p.2):=by
     intro x;dsimp only[f]
     split_ifs with hx
     · have hlt:=(_a.mp (hfA ⟨x.1,hx⟩)).2
       exact ⟨_p (_H hlt.1 hpq.1),_p (_H hlt.2 hpq.2)⟩
     · dsimp only[fM]
       split_ifs
       · exact ⟨_p hpq.1,le_refl _⟩
       · exact ⟨le_refl _,_p hpq.2⟩
   refine ⟨f,g,?_,fun j=>(_a.mp (hg j)).1,?_,?_,hgx,hgy,fun i j=>?_⟩
   · intro x;dsimp only[f];split_ifs with hx
     · exact (_a.mp (hfA _)).1
     · dsimp only[fM];split_ifs;exact hpI.1;exact hqI.1
   · intro x y hxy
     dsimp only[f]
     split_ifs with hx hy hy
     · exact hfAx _ _ (_z.mpr (_z.mp hxy))
     · have hlt:=(_a.mp (hfA ⟨x.1,hx⟩)).2
       dsimp only[fM];split_ifs
       · exact hlt.1
       · exact _H hlt.1 hpq.1
     · exfalso;have:=_z.mp hxy;omega
     · have hx0:x.1-a=0:=by have:=_z.mp hxy;omega
       have hy1:y.1-a=1:=by have:=_z.mp hxy;omega
       have h1:(⟨x.1-a,by omega⟩:Fin 2)=0:=_K hx0
       have h2:(⟨y.1-a,by omega⟩:Fin 2)=1:=_K hy1
       simp only[fM,h1,h2,if_true,show (1:Fin 2)≠0 by decide,if_false]
       exact hpq.1
   · intro x y
     simp only[f,Ve,Equiv.coe_fn_mk,Wm]
     split_ifs with hx hy hy
     · have:=hfAy ⟨x.1,hx⟩ ⟨y.1,hy⟩
       simpa only [_z] using this
     · constructor
       · intro _
         have hlt:=(_a.mp (hfA ⟨x.1,hx⟩)).2;dsimp only[fM];split_ifs
         · exact _H hlt.2 hpq.2
         · exact hlt.2
       · intro _
         simp only[_z];have:=(α ⟨x.1,hx⟩).isLt;omega
     · constructor
       · intro hlt
         exfalso;simp only[_z] at hlt;have:=(α ⟨y.1,hy⟩).isLt;omega
       · intro hlt
         exfalso;have q2:=(_a.mp (hfA ⟨y.1,hy⟩)).2;dsimp only[fM] at hlt
         split_ifs at hlt
         · exact _bB hlt (_H q2.2 hpq.2)
         · exact _bB hlt q2.2
     · have hxa:x.1-a=0\/x.1-a=1:=by omega
       have hya:y.1-a=0\/y.1-a=1:=by omega
       rcases hxa with hxa | hxa <;> rcases hya with hya | hya
       · have h1:(⟨x.1-a,by omega⟩:Fin 2)=0:=_K hxa
         have h2:(⟨y.1-a,by omega⟩:Fin 2)=0:=_K hya
         simp only[h1,h2,fM,if_true,lt_self_iff_false]
       · have h1:(⟨x.1-a,by omega⟩:Fin 2)=0:=_K hxa
         have h2:(⟨y.1-a,by omega⟩:Fin 2)=1:=_K hya
         simp only[h1,h2,fM,if_true,show (1:Fin 2)≠0 by decide,if_false,Vl,Equiv.swap_apply_left,Equiv.swap_apply_right,_z,Fin.val_zero,Fin.val_one]
         exact ⟨fun h=>by omega,fun h=>_0 h (_bB hpq.2)⟩
       · have h1:(⟨x.1-a,by omega⟩:Fin 2)=1:=_K hxa
         have h2:(⟨y.1-a,by omega⟩:Fin 2)=0:=_K hya
         simp only[h1,h2,fM,if_true,show (1:Fin 2)≠0 by decide,if_false,Vl,Equiv.swap_apply_left,Equiv.swap_apply_right,_z,Fin.val_zero,Fin.val_one]
         exact ⟨fun _=>hpq.2,fun _=>by omega⟩
       · have h1:(⟨x.1-a,by omega⟩:Fin 2)=1:=_K hxa
         have h2:(⟨y.1-a,by omega⟩:Fin 2)=1:=_K hya
         simp only[h1,h2,fM,show (1:Fin 2)≠0 by decide,if_false,lt_self_iff_false]
   · exact Yg (q3 i) (_a.mp (hg j)).2
lemma YG {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
   (P:Finset (ℕ×ℕ)) (z:ℕ×ℕ):
   VC α P z↔VC α (Wb α β P) z:=by
 constructor
 · intro hz
   by_cases ha:a=0
   · subst ha;exact XS _ _
   ·
     have hpos:0<a:=Nat.pos_of_ne_zero ha
     let last:Fin a:=⟨a-1,by omega⟩
     have hex:∃ m:ℕ,∃ f:Fin a->ℕ×ℕ,(∀ i,f i∈SW P z)/\(∀ i j,i<j->(f i).1<(f j).1) /\
       (∀ i j,α i<α j↔(f i).2<(f j).2)/\(f last).1=m:=by
      rcases hz with ⟨f,hf,hfx,hfy⟩;exact ⟨(f last).1,f,hf,hfx,hfy,rfl⟩
     let m:=Nat.find hex;rcases Nat.find_spec hex with ⟨f,hf,hfx,hfy,hm⟩
     refine ⟨f,fun i=>?_,hfx,hfy⟩
     have hfi:=_a.mp (hf i);simp only[SW,_a]
     refine ⟨?_,hfi.2⟩
     simp only[Wb,_R]
     refine ⟨hfi.1,fun hIn=>?_⟩
     have q2:VC α P (f i):=(_a.mp hIn).2.1;rcases q2 with ⟨g,hg,hgx,hgy⟩
     have q0:(g last).1<Nat.find hex:=by
      have h1:(g last).1<(f i).1:=(_a.mp (hg last)).2.1
      have h2:(f i).1<=(f last).1:=by
       by_cases hil:i=last
       · subst hil;exact le_refl _
       · exact _p (hfx i last (_z.mpr (by
         have:=i.isLt
         have hne:i.1≠a-1:=fun h=>hil (_K h)
         dsimp only[last];omega)))
      rw[← hm];omega
     have q1:∀ j,g j∈SW P z:=fun j=>by
      have hgj:=_a.mp (hg j);simp only[SW,_a];exact ⟨hgj.1,Wf hgj.2 hfi.2⟩
     exact Nat.find_min hex q0 ⟨g,q1,hgx,hgy,rfl⟩
 · exact WT Finset.sdiff_subset
lemma YH {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
   (P:Finset (ℕ×ℕ)) (z:ℕ×ℕ):
   VD β P z↔VD β (Wb α β P) z:=by
 constructor
 · intro hz
   by_cases hb:b=0
   · subst hb;exact XS _ _
   · have q5:0<b:=Nat.pos_of_ne_zero hb
     let q0:Fin b:=⟨0,q5⟩;let B:=1+P.sup _P
     have q1:∀ p∈P,p.1<B:=fun p hp=>by
      have:=Finset.le_sup (f:=_P) hp;omega
     have hex:∃ m:ℕ,∃ f:Fin b->ℕ×ℕ,(∀ i,f i∈NE P z)/\(∀ i j,i<j->(f i).1<(f j).1) /\
       (∀ i j,β i<β j↔(f i).2<(f j).2)/\B-(f q0).1=m:=by
      rcases hz with ⟨f,hf,hfx,hfy⟩;exact ⟨B-(f q0).1,f,hf,hfx,hfy,rfl⟩
     let m:=Nat.find hex;rcases Nat.find_spec hex with ⟨f,hf,hfx,hfy,hm⟩
     refine ⟨f,fun i=>?_,hfx,hfy⟩
     have hfi:=_a.mp (hf i);simp only[NE,_a]
     refine ⟨?_,hfi.2⟩
     simp only[Wb,_R]
     refine ⟨hfi.1,fun hIn=>?_⟩
     have q4:VD β P (f i):=(_a.mp hIn).2.2;rcases q4 with ⟨g,hg,hgx,hgy⟩
     have q2:B-(g q0).1 < m:=by
      have h1:(f i).1<(g q0).1:=(_a.mp (hg q0)).2.1
      have h2:(f q0).1<=(f i).1:=by
       by_cases hif:q0=i
       · subst hif;exact le_refl _
       · exact _p (hfx q0 i (by
         simp only[_z,q0]
         have:i.1≠0:=fun h0=>hif (_K h0.symm)
         omega))
      have h3:(g q0).1<B:=q1 _ (_a.mp (hg q0)).1;omega
     have q3:∀ j,g j∈NE P z:=fun j=>by
      have hgj:=_a.mp (hg j);simp only[NE,_a];exact ⟨hgj.1,Wf hfi.2 hgj.2⟩
     exact Nat.find_min hex q2 ⟨g,q3,hgx,hgy,rfl⟩
 · exact WU Finset.sdiff_subset
lemma Yu {X Y:Finset ℕ} (f:{x // x∈X} ≃ {y // y∈Y})
  (u v:{x // x∈X}) (huv:u.1<v.1) (hfuv:(f u).1<(f v).1):
  WE f<WE ((Equiv.swap u v).trans f):=by
 let g:=(Equiv.swap u v).trans f
 have hgu:g u=f v:=by simp[g]
 have hgv:g v=f u:=by simp[g]
 have hgo:∀ w,w≠u->w≠v->g w=f w:=fun w hwu hwv=>by
  simp[g,Equiv.swap_apply_of_ne_of_ne hwu hwv]
 let S_f:=_b.filter (fun p:{x // x∈X}×{x // x∈X} =>p.1.1<p.2.1/\(f p.2).1<(f p.1).1)
 let S_g:=_b.filter (fun p:{x // x∈X}×{x // x∈X} =>p.1.1<p.2.1/\(g p.2).1<(g p.1).1)
 let φ:{x // x∈X}×{x // x∈X}->{x // x∈X}×{x // x∈X}:=fun p =>if p.1=u/\v.1<p.2.1 then (v,p.2)
  else if p.1=v/\v.1<p.2.1 then (u,p.2)
  else if p.2=u/\p.1.1<u.1 then (p.1,v)
  else if p.2=v/\p.1.1<u.1 then (p.1,u)
  else p
 have hφ_inj:Set.InjOn φ S_f:=by
  intro p hp q hq hpq;simp only[S_f,Finset.mem_coe,_a,_g,true_and] at hp hq;dsimp only[φ] at hpq
  split_ifs at hpq with h1 h2 h3 h4 h5 h6 h7 h8 <;>
    rcases _C hpq with ⟨hF,hS⟩ <;>
    ext <;> simp_all
 have hφ_mem:∀ p∈S_f,φ p∈S_g.erase (u,v):=by
  intro p hp;simp only[S_f,_a,_g,true_and] at hp;simp only[_bG,S_g,_a,_g,true_and];dsimp only[φ]
  split_ifs with h1 h2 h3 h4
  · refine ⟨?_,h1.2,?_⟩
    · intro heq;have:=_J _P heq;have:v.1=u.1:=_J Subtype.val this;omega
    · rw[hgv,hgo p.2 (by intro h;subst h;omega) (by intro h;subst h;omega)]
      rw[h1.1] at hp;exact hp.2
  · refine ⟨?_,_H huv h2.2,?_⟩
    · intro heq;have:=_J _ar heq;have:p.2.1=v.1:=_J Subtype.val this;omega
    · rw[hgu,hgo p.2 (by intro h;subst h;omega) (by intro h;subst h;omega)]
      rw[h2.1] at hp;exact hp.2
  · refine ⟨?_,_H h3.2 huv,?_⟩
    · intro heq;have:=_J _P heq;have:p.1.1=u.1:=_J Subtype.val this;omega
    · rw[hgv,hgo p.1 (by intro h;subst h;omega) (by intro h;subst h;omega)]
      rw[h3.1] at hp;exact hp.2
  · refine ⟨?_,h4.2,?_⟩
    · intro heq;have:=_J _ar heq;have:u.1=v.1:=_J Subtype.val this;omega
    · rw[hgu,hgo p.1 (by intro h;subst h;omega) (by intro h;subst h;omega)]
      rw[h4.1] at hp;exact hp.2
  · refine ⟨?_,hp.1,?_⟩
    · intro heq;simp only[heq] at hp;exact _bB hp.2 hfuv
    · by_cases hp1u:p.1=u
      · have q2:p.2.1<v.1:=by
          by_contra hge
          push Not at hge
          rcases lt_or_eq_of_le hge with hlt | heq
          · exact h1 ⟨hp1u,hlt⟩
          · have:p.2=v:=Subtype.ext heq.symm
            rw[hp1u,this] at hp;omega
        rw[hp1u,hgu,hgo p.2 (by intro h;subst h;rw[hp1u] at hp;omega)
          (by intro h;subst h;omega)]
        rw[hp1u] at hp;exact _H hp.2 hfuv
      · by_cases hp1v:p.1=v
        · exfalso;exact h2 ⟨hp1v,by rw[hp1v] at hp;exact hp.1⟩
        · by_cases hp2u:p.2=u
          · exfalso;exact h3 ⟨hp2u,by rw[hp2u] at hp;exact hp.1⟩
          · by_cases hp2v:p.2=v
            · have q1:u.1<p.1.1:=by
               by_contra hle
               push Not at hle
               rcases lt_or_eq_of_le hle with hlt | heq
               · exact h4 ⟨hp2v,hlt⟩
               · exact hp1u (Subtype.ext heq)
              rw[hp2v,hgv,hgo p.1 hp1u hp1v];rw[hp2v] at hp;exact _H hfuv hp.2
            · rw[hgo p.1 hp1u hp1v,hgo p.2 hp2u hp2v];exact hp.2
 have q0:(u,v)∈S_g:=by
  simp only[S_g,_a,_g,true_and,hgu,hgv];exact ⟨huv,hfuv⟩
 calc
  WE f=S_f.card:=rfl
  _ <= (S_g.erase (u,v)).card:=Finset.card_le_card_of_injOn φ hφ_mem hφ_inj
  _ < S_g.card:=Finset.card_erase_lt_of_mem q0
lemma Zq {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
  (O:Finset (ℕ×ℕ)) (X Y:Finset ℕ)
  (hf:∃ f:{x // x∈X} ≃ {y // y∈Y},YS α β O X Y f):
  ∃ f:{x // x∈X} ≃ {y // y∈Y},YS α β O X Y f/\¬ Wc f:=by
 let M:=X.card*X.card
 have hle:∀ f:{x // x∈X} ≃ {y // y∈Y},WE f<=M:=fun f=>by
  calc
    WE f<=(_b:Finset ({x // x∈X}×{x // x∈X})).card:=_aP _ _
    _ = X.card*X.card:=by simp
 have hex:∃ d:ℕ,∃ f:{x // x∈X} ≃ {y // y∈Y},YS α β O X Y f/\M-WE f=d:=by
  rcases hf with ⟨f,hfv⟩;exact ⟨M-WE f,f,hfv,rfl⟩
 rcases Nat.find_spec hex with ⟨f,hfv,hfd⟩
 refine ⟨f,hfv,fun ⟨u,v,huv,hfuv⟩=>?_⟩
 let g:=(Equiv.swap u v).trans f
 have hgv:YS α β O X Y g:=by
  intro w
  by_cases hwu:w=u
  · subst hwu
    have:g w=f v:=by simp[g]
    rw[this];exact ⟨Vi (hfv w).1 ⟨le_refl _,_p hfuv⟩,WV (hfv v).2 ⟨_p huv,le_refl _⟩⟩
  · by_cases hwv:w=v
    · subst hwv
      have:g w=f u:=by simp[g]
      rw[this];exact ⟨Vi (hfv u).1 ⟨_p huv,le_refl _⟩,WV (hfv w).2 ⟨le_refl _,_p hfuv⟩⟩
    · have:g w=f w:=by simp[g,Equiv.swap_apply_of_ne_of_ne hwu hwv]
      rw[this];exact hfv w
 have hlt:WE f<WE g:=Yu f u v huv hfuv;have hM:=hle g
 have q0:M-WE g<Nat.find hex:=by rw[← hfd];omega
 exact Nat.find_min hex q0 ⟨g,hgv,rfl⟩
lemma Yj {X Y:Finset ℕ}
   (f g:{x // x∈X} ≃ {y // y∈Y}) (hf:¬ Wc f) (hg:¬ Wc g):
   f=g:=by
 have q2:∀ u v:{x // x∈X},u.1<v.1->(f v).1<(f u).1:=by
   intro u v huv
   have hne:(f u).1≠(f v).1:=fun h =>_a9 huv (_J Subtype.val (f.injective (Subtype.ext h)))
   by_contra hge
   push Not at hge;exact hf ⟨u,v,huv,lt_of_le_of_ne hge hne⟩
 have q1:∀ u v:{x // x∈X},u.1<v.1->(g v).1<(g u).1:=by
   intro u v huv
   have hne:(g u).1≠(g v).1:=fun h =>_a9 huv (_J Subtype.val (g.injective (Subtype.ext h)))
   by_contra hge
   push Not at hge;exact hg ⟨u,v,huv,lt_of_le_of_ne hge hne⟩
 ext u
 by_contra hne
 have q3:∀ (h:{x // x∈X} ≃ {y // y∈Y}),(∀ a b,a.1<b.1->(h b).1<(h a).1) ->(_b.filter (fun y:{y // y∈Y}=>(h u).1<y.1)).card =(_b.filter (fun v:{x // x∈X}=>v.1<u.1)).card:=by
   intro h hanti
   refine Finset.card_bij (fun y _=>h.symm y) ?_ ?_ ?_
   · intro y hy
     simp only[_a,_g,true_and] at hy ⊢
     by_contra hge
     push Not at hge
     rcases lt_or_eq_of_le hge with hlt | heq
     · have h1:=hanti u (h.symm y) hlt
       rw[Equiv.apply_symm_apply] at h1;omega
     · have:h.symm y=u:=Subtype.ext heq.symm
       have:y=h u:=by simpa using _J h this
       rw[this] at hy;omega
   · intro y₁ _ y₂ _ heq;exact h.symm.injective heq
   · intro v hv
     simp only[_a,_g,true_and] at hv
     exact ⟨h v,by simp only[_a,_g,true_and];exact hanti v u hv,by simp⟩
 have q5:(_b.filter (fun y:{y // y∈Y}=>(f u).1<y.1)).card =(_b.filter (fun y:{y // y∈Y}=>(g u).1<y.1)).card:=by
   rw[q3 f q2,q3 g q1]
 rcases _bj hne with hlt | hgt
 · have q4:_b.filter (fun y:{y // y∈Y}=>(g u).1<y.1) ⊂
       _b.filter (fun y:{y // y∈Y}=>(f u).1<y.1):=by
     rw[Finset.ssubset_iff_subset_ne]
     refine ⟨fun y hy=>?_,fun heq=>?_⟩
     · simp only[_a,_g,true_and] at hy ⊢
       exact _H hlt hy
     · have q0:g u∈_b.filter (fun y:{y // y∈Y}=>(f u).1<y.1):=by
        simp only[_a,_g,true_and];exact hlt
       rw[← heq] at q0;simp only[_a,_g,true_and,lt_self_iff_false] at q0
   have:=Finset.card_lt_card q4;omega
 · have q4:_b.filter (fun y:{y // y∈Y}=>(f u).1<y.1) ⊂
       _b.filter (fun y:{y // y∈Y}=>(g u).1<y.1):=by
     rw[Finset.ssubset_iff_subset_ne]
     refine ⟨fun y hy=>?_,fun heq=>?_⟩
     · simp only[_a,_g,true_and] at hy ⊢
       exact _H hgt hy
     · have q0:f u∈_b.filter (fun y:{y // y∈Y}=>(g u).1<y.1):=by
        simp only[_a,_g,true_and];exact hgt
       rw[← heq] at q0;simp only[_a,_g,true_and,lt_self_iff_false] at q0
   have:=Finset.card_lt_card q4;omega
lemma ZK {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
  (O:Finset (ℕ×ℕ)) (X Y:Finset ℕ)
  (hf:∃ f:{x // x∈X} ≃ {y // y∈Y},YS α β O X Y f):
  ∃ f:{x // x∈X} ≃ {y // y∈Y},YS α β O X Y f/\¬ W0 α β O f:=by
 have hex:∃ d:ℕ,∃ f:{x // x∈X} ≃ {y // y∈Y},YS α β O X Y f/\WE f=d:=by
  rcases hf with ⟨f,hfv⟩;exact ⟨WE f,f,hfv,rfl⟩
 rcases Nat.find_spec hex with ⟨f,hfv,hfd⟩
 refine ⟨f,hfv,fun ⟨u,v,huv,hfvu,hU,hS⟩=>?_⟩
 let g:=(Equiv.swap u v).trans f
 have hgv:YS α β O X Y g:=by
  intro w
  by_cases hwu:w=u
  · subst hwu
    have:g w=f v:=by simp[g]
    rw[this];exact ⟨hU,WV (hfv w).2 ⟨le_refl _,_p hfvu⟩⟩
  · by_cases hwv:w=v
    · subst hwv
      have:g w=f u:=by simp[g]
      rw[this];exact ⟨Vi (hfv w).1 ⟨le_refl _,_p hfvu⟩,hS⟩
    · have:g w=f w:=by simp[g,Equiv.swap_apply_of_ne_of_ne hwu hwv]
      rw[this];exact hfv w
 have hfg:(Equiv.swap u v).trans g=f:=by
  ext x;simp[g]
 have hlt:WE g<WE f:=by
  have:=Yu g u v huv (by simp[g,hfvu])
  rwa[hfg] at this
 exact Nat.find_min hex (by omega:WE g<Nat.find hex) ⟨g,hgv,rfl⟩
lemma Za {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
   (P:Finset (ℕ×ℕ)) (f:{x // x∈(Wn α β P).image _P} ≃
     {y // y∈(Wn α β P).image _ar})
   (hf:YS α β (Wb α β P)
     ((Wn α β P).image _P) ((Wn α β P).image _ar) f):
   let O:=Wb α β P;let Pf:=O∪Xs f
   Wn α β Pf=Xs f/\Wb α β Pf=O:=by
 intro O Pf
 have z1:Disjoint O (Xs f):=by
   rw[_ay];intro p hpO hpG;rcases _d.mp hpG with ⟨x,_,rfl⟩;have q3:=hf x;have hU:VC α P (x.1,(f x).1):=(YG α β P _).mpr q3.1;have hS:VD β P (x.1,(f x).1):=(YH α β P _).mpr q3.2;have hP:(x.1,(f x).1)∈P:=(_R.mp hpO).1
   have hIn:(x.1,(f x).1)∈Wn α β P:=by
     simp only[Wn,_a];exact ⟨hP,hU,hS⟩
   exact (_R.mp hpO).2 hIn
 have q6:O⊆Pf:=Finset.subset_union_left;have z0:Xs f⊆Pf:=Finset.subset_union_right
 have z2:∀ p∈Xs f,p∈Wn α β Pf:=by
   intro p hp;rcases _d.mp hp with ⟨x,_,rfl⟩;simp only[Wn,_a];exact ⟨z0 hp,WT q6 (hf x).1,WU q6 (hf x).2⟩
 have q9:∀ o∈O,o∉Wn α β Pf:=by
   intro o ho hIn;simp only[Wn,_a] at hIn;have hoP:o∈P:=(_R.mp ho).1;have q8:o∉Wn α β P:=(_R.mp ho).2
   have q4:¬ (VC α O o/\VD β O o):=by
     intro ⟨hU,hS⟩;apply q8;simp only[Wn,_a];exact ⟨hoP,(YG α β P o).mpr hU,(YH α β P o).mpr hS⟩
   have q1:VC α Pf o->VC α O o:=by
     intro hU
     by_cases ha:a=0
     · subst ha;exact XS _ _
     · rcases hU with ⟨g,hg,hgx,hgy⟩
       by_cases hall:∀ i,g i∈O
       · exact ⟨g,fun i=>_a.mpr ⟨hall i,(_a.mp (hg i)).2⟩,hgx,hgy⟩
       · push Not at hall
         rcases hall with ⟨i,hi⟩;have q0:g i∈Pf:=(_a.mp (hg i)).1
         have q5:g i∈Xs f:=by
          rcases _aM.mp q0 with h | h
          · exact _0 h hi
          · exact h
         rcases _d.mp q5 with ⟨x,_,hx⟩;have hxU:VC α O (g i):=hx ▸ (hf x).1;exact Vi hxU ⟨_p (_a.mp (hg i)).2.1,_p (_a.mp (hg i)).2.2⟩
   have q2:VD β Pf o->VD β O o:=by
     intro hS
     by_cases hb:b=0
     · subst hb;exact XS _ _
     · rcases hS with ⟨g,hg,hgx,hgy⟩
       by_cases hall:∀ i,g i∈O
       · exact ⟨g,fun i=>_a.mpr ⟨hall i,(_a.mp (hg i)).2⟩,hgx,hgy⟩
       · push Not at hall
         rcases hall with ⟨i,hi⟩;have q0:g i∈Pf:=(_a.mp (hg i)).1
         have q5:g i∈Xs f:=by
          rcases _aM.mp q0 with h | h
          · exact _0 h hi
          · exact h
         rcases _d.mp q5 with ⟨x,_,hx⟩;have hxS:VD β O (g i):=hx ▸ (hf x).2;exact WV hxS ⟨_p (_a.mp (hg i)).2.1,_p (_a.mp (hg i)).2.2⟩
   exact q4 ⟨q1 hIn.2.1,q2 hIn.2.2⟩
 have q7:Wn α β Pf=Xs f:=by
   ext p;constructor
   · intro hp
     rcases _aM.mp (_a.mp hp).1 with hO | hG
     · exact _0 hp (q9 p hO)
     · exact hG
   · exact z2 p
 refine ⟨q7,?_⟩
 unfold Wb;rw[q7];ext p;simp only[Pf,_R,_aM];constructor
 · rintro ⟨hO | hG,hnotG⟩
   · exact hO
   · exact _0 hG hnotG
 · intro hO
   exact ⟨Or.inl hO,_ay.mp z1 hO⟩
lemma ZF {n a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
   (σ₀:_e (Fin n))
   (f:{x // x∈(Wn α β (WX σ₀)).image _P} ≃
     {y // y∈(Wn α β (WX σ₀)).image _ar}):
   WX (Xd α β σ₀ f)=Wb α β (WX σ₀)∪Xs f:=by
 let I:=Wn α β (WX σ₀);let X:=I.image _P;ext p;simp only[WX,_d,_g,true_and,_aM,Xs,Wb,_R];constructor
 · rintro ⟨i,rfl⟩
   unfold Xd;dsimp only[Equiv.coe_fn_mk]
   by_cases h:i.1∈Finset.image _P (Wn α β (WX σ₀))
   · right
     refine ⟨⟨i.1,h⟩,_g _,?_⟩
     simp only[_V h];rfl
   · left
     simp only[_aF h]
     refine ⟨⟨i,rfl⟩,fun hI=>h ?_⟩
     exact _I _P hI
 · rintro (⟨⟨i,hi⟩,hnotI⟩ | ⟨x,_,rfl⟩)
   · refine ⟨i,?_⟩
     unfold Xd;dsimp only[Equiv.coe_fn_mk]
     have q1:i.1∉Finset.image _P (Wn α β (WX σ₀)):=fun hx=>by
      rcases _d.mp hx with ⟨q,hqI,hq1⟩;rcases _d.mp (_a.mp hqI).1 with ⟨j,_,hj⟩
      have hji:j=i:=_K (by rw[← hq1,← hj])
      have hqp:q=p:=by rw[← hj,hji,hi]
      exact hnotI (hqp ▸ hqI)
     simp only[_aF q1,hi]
   · have hx2:x.1∈Finset.image _P (Wn α β (WX σ₀)):=x.2
     have q0:x.1<n:=by
      rcases _d.mp hx2 with ⟨q,hqI,hq1⟩;rcases _d.mp (_a.mp hqI).1 with ⟨j,_,hj⟩;rw[← hq1,← hj];exact j.isLt
     refine ⟨⟨x.1,q0⟩,?_⟩
     unfold Xd;dsimp only[Equiv.coe_fn_mk];simp only[_V hx2];rfl
lemma Yv {n a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
  (σ₀:_e (Fin n)):
  let key:=WD α β (WX σ₀)
  let F:=_b.filter (fun σ:_e (Fin n)=>WD α β (WX σ)=key)
  let F12:=F.filter (fun σ=>Vd (WX σ) (Ve (Ve α Vk) β))
  let F21:=F.filter (fun σ=>Vd (WX σ) (Ve (Ve α Vl) β))
  F21.card<=F12.card /\
    (WZ α β (WX σ₀)->3*F21.card+F.card<=3*F12.card):=by
 intro key F F12 F21;let I₀:=Wn α β (WX σ₀);let O:=Wb α β (WX σ₀);let X:=I₀.image _P;let Y:=I₀.image _ar
 let V:=_b.filter (fun f:{x // x∈X} ≃ {y // y∈Y}=>YS α β O X Y f)
 let V12:=V.filter (fun f=>Wc f)
 let V21:=V.filter (fun f=>W0 α β O f)
 have z0:∀ f∈V,Xd α β σ₀ f∈F:=by
  intro f hf;have hfv:YS α β O X Y f:=(_a.mp hf).2;have q6:=ZF α β σ₀ f;have hio:=Za α β (WX σ₀) f hfv;simp only[F,_a,_g,true_and,key,WD,q6,hio.1,hio.2]
  refine _ax rfl (_ax ?_ ?_)
  · ext u
    constructor
    · intro hu
      rcases _d.mp hu with ⟨p,hp,rfl⟩;rcases _d.mp hp with ⟨x,_,rfl⟩;exact x.2
    · intro hu
      exact _d.mpr ⟨(u,(f ⟨u,hu⟩).1),_d.mpr ⟨⟨u,hu⟩,_g _,rfl⟩,rfl⟩
  · ext v
    constructor
    · intro hv
      rcases _d.mp hv with ⟨p,hp,rfl⟩;rcases _d.mp hp with ⟨x,_,rfl⟩;exact (f x).2
    · intro hv
      exact _d.mpr ⟨((f.symm ⟨v,hv⟩).1,v),_d.mpr ⟨f.symm ⟨v,hv⟩,_g _,by simp⟩,rfl⟩
 have q9:Set.InjOn (Xd α β σ₀) V:=by
  intro f₁ _ f₂ _ heq;ext x
  have q5:x.1<n:=by
    rcases _d.mp x.2 with ⟨q,hqI,hq1⟩;rcases _d.mp (_a.mp hqI).1 with ⟨j,_,hj⟩;rw[← hq1,← hj];exact j.isLt
  have w8:=_J (fun σ=>(σ ⟨x.1,q5⟩).1) heq
  unfold Xd at w8;simp only[Equiv.coe_fn_mk,_V x.2] at w8;exact w8
 have q4:∀ σ∈F,∃ f∈V,Xd α β σ₀ f=σ:=by
  intro σ hσ;have v0:WD α β (WX σ)=key:=(_a.mp hσ).2;have w7:Wb α β (WX σ)=O:=_J _P v0
  have z1:(Wn α β (WX σ)).image _P=X:=_J (fun t=>t.2.1) v0
  have v4:(Wn α β (WX σ)).image _ar=Y:=_J (fun t=>t.2.2) v0
  let f0:=Xc α β σ
  let eX:{x // x∈X} ≃ {x // x∈(Wn α β (WX σ)).image _P}:=Equiv.subtypeEquivRight (fun x=>by rw[z1])
  let eY:{y // y∈(Wn α β (WX σ)).image _ar} ≃ {y // y∈Y}:=Equiv.subtypeEquivRight (fun y=>by rw[v4])
  let f:{x // x∈X} ≃ {y // y∈Y}:=(eX.trans f0).trans eY
  have z6:∀ x:{x // x∈X},∃ hx:x.1<n,(f x).1=(σ ⟨x.1,hx⟩).1:=by
    intro x;have hx':x.1∈(Wn α β (WX σ)).image _P:=z1.symm ▸ x.2;rcases _d.mp hx' with ⟨q,hqI,hq1⟩;rcases _d.mp (_a.mp hqI).1 with ⟨j,_,hj⟩
    have q5:x.1<n:=by rw[← hq1,← hj];exact j.isLt
    refine ⟨q5,?_⟩
    change (f0 ⟨x.1,hx'⟩).1=(σ ⟨x.1,q5⟩).1;rfl
  have hfV:f∈V:=by
    simp only[V,_a,_g,true_and];intro x;have hx':x.1∈(Wn α β (WX σ)).image _P:=z1.symm ▸ x.2;rcases _d.mp hx' with ⟨q,hqI,hq1⟩;rcases _d.mp (_a.mp hqI).1 with ⟨j,_,hj⟩;rcases z6 x with ⟨q5,hfx⟩
    have hji:j=⟨x.1,q5⟩:=_K (by show j.1=x.1;rw[← hq1,← hj])
    have v3:(x.1,(f x).1)=q:=by
      rw[hfx,← hji,← hj];exact _ax (_J Fin.val hji).symm rfl
    rw[v3];have hqF:=_a.mp hqI;rw[← w7];exact ⟨(YG α β (WX σ) q).mp hqF.2.1,(YH α β (WX σ) q).mp hqF.2.2⟩
  refine ⟨f,hfV,?_⟩
  ext i;unfold Xd;dsimp only[Equiv.coe_fn_mk]
  by_cases hi:i.1∈Finset.image _P (Wn α β (WX σ₀))
  · simp only[_V hi]
    rcases z6 ⟨i.1,hi⟩ with ⟨q5,hfx⟩;exact hfx
  · simp only[_aF hi]
    have hiO:(i.1,(σ i).1)∈Wb α β (WX σ):=by
      simp only[Wb,_R]
      refine ⟨_I _ (_g i),fun hI=>hi ?_⟩
      change i.1∈X;rw[← z1];exact _I _P hI
    rw[w7] at hiO;have v7:(i.1,(σ i).1)∈WX σ₀:=(_R.mp hiO).1;rcases _d.mp v7 with ⟨j,_,hj⟩;have hji:j=i:=_K (_C hj).1;have:=(_C hj).2;rw[hji] at this;exact this
 have z3:∀ f∈V,Vd (WX (Xd α β σ₀ f)) (Ve (Ve α Vk) β) ↔
    Wc f:=by
  intro f hf;have hfv:=(_a.mp hf).2;have q6:=ZF α β σ₀ f;have hio:=Za α β (WX σ₀) f hfv;rw[Ys,q6,hio.1];constructor
  · rintro ⟨p,hp,q,hq,hpq⟩
    rcases _d.mp hp with ⟨x₁,_,rfl⟩;rcases _d.mp hq with ⟨x₂,_,rfl⟩;exact ⟨x₁,x₂,hpq.1,hpq.2⟩
  · rintro ⟨x₁,x₂,hx,hy⟩
    exact ⟨(x₁.1,(f x₁).1),_I _ (_g x₁),(x₂.1,(f x₂).1),_I _ (_g x₂),⟨hx,hy⟩⟩
 have z2:∀ f∈V,Vd (WX (Xd α β σ₀ f)) (Ve (Ve α Vl) β) ↔
    W0 α β O f:=by
  intro f hf;have hfv:=(_a.mp hf).2;have q6:=ZF α β σ₀ f;have hio:=Za α β (WX σ₀) f hfv;rw[Yt];constructor
  · rintro ⟨p,hp,q,hq,hpq,hU,hS⟩
    rw[q6,hio.1] at hp hq;rcases _d.mp hp with ⟨x₁,_,rfl⟩;rcases _d.mp hq with ⟨x₂,_,rfl⟩;rw[YG α β,q6,hio.2] at hU;rw[YH α β,q6,hio.2] at hS;exact ⟨x₁,x₂,hpq.1,hpq.2,hU,hS⟩
  · rintro ⟨x₁,x₂,hx,hy,hU,hS⟩
    refine ⟨(x₁.1,(f x₁).1),?_,(x₂.1,(f x₂).1),?_,⟨hx,hy⟩,?_,?_⟩
    · rw[q6,hio.1];exact _I _ (_g x₁)
    · rw[q6,hio.1];exact _I _ (_g x₂)
    · rw[YG α β,q6,hio.2];exact hU
    · rw[YH α β,q6,hio.2];exact hS
 have w5:F.card=V.card:=(Finset.card_bij (fun f _=>Xd α β σ₀ f) z0 q9
    (fun σ hσ=>let ⟨f,hfV,heq⟩:=q4 σ hσ;⟨f,hfV,heq⟩)).symm
 have w1:F12.card=V12.card:=by
  refine (Finset.card_bij (fun f _=>Xd α β σ₀ f) ?_ ?_ ?_).symm
  · intro f hf
    have hfV:f∈V:=(_a.mp hf).1;exact _a.mpr ⟨z0 f hfV,(z3 f hfV).mpr (_a.mp hf).2⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    exact q9 (_a.mp hf₁).1 (_a.mp hf₂).1 heq
  · intro σ hσ
    rcases q4 σ (_a.mp hσ).1 with ⟨f,hfV,rfl⟩;exact ⟨f,_a.mpr ⟨hfV,(z3 f hfV).mp (_a.mp hσ).2⟩,rfl⟩
 have w0:F21.card=V21.card:=by
  refine (Finset.card_bij (fun f _=>Xd α β σ₀ f) ?_ ?_ ?_).symm
  · intro f hf
    have hfV:f∈V:=(_a.mp hf).1;exact _a.mpr ⟨z0 f hfV,(z2 f hfV).mpr (_a.mp hf).2⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    exact q9 (_a.mp hf₁).1 (_a.mp hf₂).1 heq
  · intro σ hσ
    rcases q4 σ (_a.mp hσ).1 with ⟨f,hfV,rfl⟩;exact ⟨f,_a.mpr ⟨hfV,(z2 f hfV).mp (_a.mp hσ).2⟩,rfl⟩
 have q8:V.Nonempty:=by
  have hσ₀:σ₀∈F:=by simp[F,key]
  rcases q4 σ₀ hσ₀ with ⟨f,hfV,_⟩;exact ⟨f,hfV⟩
 have w6:∃ f:{x // x∈X} ≃ {y // y∈Y},YS α β O X Y f:=by
  rcases q8 with ⟨f,hfV⟩;exact ⟨f,(_a.mp hfV).2⟩
 have z5:(V.filter (fun f=>¬ Wc f)).card=1:=by
  rcases Zq α β O X Y w6 with ⟨f_dec,hfv,hno⟩;rw[Finset.card_eq_one]
  refine ⟨f_dec,?_⟩
  ext f;simp only[_a,_O];constructor
  · rintro ⟨_,hfno⟩;exact Yj f f_dec hfno hno
  · rintro rfl;exact ⟨_a.mpr ⟨_g _,hfv⟩,hno⟩
 have v6:V12.card+1=V.card:=by
  have v2:V12.card+(V.filter (fun f=>¬ Wc f)).card=V.card:=Finset.card_filter_add_card_filter_not (s:=V) (p:=Wc)
  rw[z5] at v2;exact v2
 have w2:1<=(V.filter (fun f=>¬ W0 α β O f)).card:=by
  rcases ZK α β O X Y w6 with ⟨f0,hfv,hno⟩
  exact Finset.card_pos.mpr ⟨f0,_a.mpr
    ⟨_a.mpr ⟨_g _,hfv⟩,hno⟩⟩
 have v5:V21.card+(V.filter (fun f=>¬ W0 α β O f)).card=V.card:=Finset.card_filter_add_card_filter_not (s:=V) (p:=W0 α β O)
 rw[w5,w1,w0]
 refine ⟨by omega,fun hLens=>?_⟩
 rcases hLens with ⟨x₁,x₂,x₃,y₁,y₂,y₃,hx12,hx23,hy12,hy23,hX3,hY3,hnoU11,hU12,hU21,hnoS33,hS23,hS32⟩;change X={x₁,x₂,x₃} at hX3;change Y={y₁,y₂,y₃} at hY3;change ¬ VC α O (x₁,y₁) at hnoU11;change VC α O (x₁,y₂) at hU12;change VC α O (x₂,y₁) at hU21;change ¬ VD β O (x₃,y₃) at hnoS33;change VD β O (x₂,y₃) at hS23;change VD β O (x₃,y₂) at hS32
 have hx1:x₁∈X:=by rw[hX3];simp
 have hx2:x₂∈X:=by rw[hX3];simp
 have hx3:x₃∈X:=by rw[hX3];simp
 have hy1:y₁∈Y:=by rw[hY3];simp
 have hy2:y₂∈Y:=by rw[hY3];simp
 have hy3:y₃∈Y:=by rw[hY3];simp
 have q0:∀ x y,x∈X->y∈Y->(x,y)≠(x₁,y₁)->VC α O (x,y):=by
  intro x y hx hy hne;rw[hX3] at hx;rw[hY3] at hy;simp only[_aa,_O] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact _0 rfl hne
  · exact hU12
  · exact Vi hU12 ⟨le_refl _,_p hy23⟩
  · exact hU21
  · exact Vi hU21 ⟨le_refl _,_p hy12⟩
  · exact Vi hU21 ⟨le_refl _,_p (_H hy12 hy23)⟩
  · exact Vi hU21 ⟨_p hx23,le_refl _⟩
  · exact Vi hU21 ⟨_p hx23,_p hy12⟩
  · exact Vi hU21 ⟨_p hx23,_p (_H hy12 hy23)⟩
 have q1:∀ x y,x∈X->y∈Y->(x,y)≠(x₃,y₃)->VD β O (x,y):=by
  intro x y hx hy hne;rw[hX3] at hx;rw[hY3] at hy;simp only[_aa,_O] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact WV hS23 ⟨_p hx12,_p (_H hy12 hy23)⟩
  · exact WV hS23 ⟨_p hx12,_p hy23⟩
  · exact WV hS23 ⟨_p hx12,le_refl _⟩
  · exact WV hS23 ⟨le_refl _,_p (_H hy12 hy23)⟩
  · exact WV hS23 ⟨le_refl _,_p hy23⟩
  · exact hS23
  · exact WV hS32 ⟨le_refl _,_p hy12⟩
  · exact hS32
  · exact _0 rfl hne
 let e3X:Fin 3 ≃ {x // x∈X}:=
  { toFun:=fun i =>match i with
      | ⟨0,_⟩=>⟨x₁,hx1⟩
      | ⟨1,_⟩=>⟨x₂,hx2⟩
      | ⟨2,_⟩=>⟨x₃,hx3⟩
    invFun:=fun x =>if x.1=x₁ then 0 else if x.1=x₂ then 1 else 2
    left_inv:=fun i=>by fin_cases i <;> simp[_D hx12,_D hx23,_D (_H hx12 hx23)]
    right_inv:=fun ⟨xv,hxv⟩=>by
      rw[hX3] at hxv;simp only[_aa,_O] at hxv;ext
      rcases hxv with rfl | rfl | rfl <;> simp[_D hx12,_D hx23,_D (_H hx12 hx23)] }
 let e3Y:Fin 3 ≃ {y // y∈Y}:=
  { toFun:=fun i =>match i with
      | ⟨0,_⟩=>⟨y₁,hy1⟩
      | ⟨1,_⟩=>⟨y₂,hy2⟩
      | ⟨2,_⟩=>⟨y₃,hy3⟩
    invFun:=fun y =>if y.1=y₁ then 0 else if y.1=y₂ then 1 else 2
    left_inv:=fun i=>by fin_cases i <;> simp[_D hy12,_D hy23,_D (_H hy12 hy23)]
    right_inv:=fun ⟨yv,hyv⟩=>by
      rw[hY3] at hyv;simp only[_aa,_O] at hyv;ext
      rcases hyv with rfl | rfl | rfl <;> simp[_D hy12,_D hy23,_D (_H hy12 hy23)] }
 let q7:({x // x∈X} ≃ {y // y∈Y})->_e (Fin 3):=fun f =>(e3X.trans f).trans e3Y.symm
 have z4:_au q7:=fun f₁ f₂ heq=>by
  ext x
  have h1:=_J (fun π=>(e3Y (π (e3X.symm x))).1) heq
  simpa[q7] using h1
 have h3:V.card<=3:=by
  have w9:V.image q7⊆_b.filter (fun π:_e (Fin 3)=>π 0≠0/\π 2≠2):=by
    intro π hπ;rcases _d.mp hπ with ⟨f,hfV,rfl⟩;have hfv:=(_a.mp hfV).2;simp only[_a,_g,true_and];constructor
    · intro h0
      have v9:(f ⟨x₁,hx1⟩).1=y₁:=by
       have h1:e3Y (q7 f 0)=e3Y 0:=_J e3Y h0
       have h2:e3Y (q7 f 0)=f (e3X 0):=by
        dsimp only[q7];simp
       rw[h2] at h1;exact _J Subtype.val h1
      have hU:=(hfv ⟨x₁,hx1⟩).1;rw[v9] at hU;exact hnoU11 hU
    · intro h2
      have v8:(f ⟨x₃,hx3⟩).1=y₃:=by
       have h1:e3Y (q7 f 2)=e3Y 2:=_J e3Y h2
       have h2':e3Y (q7 f 2)=f (e3X 2):=by
        dsimp only[q7];simp
       rw[h2'] at h1;exact _J Subtype.val h1
      have hS:=(hfv ⟨x₃,hx3⟩).2;rw[v8] at hS;exact hnoS33 hS
  calc
    V.card=(V.image q7).card:=(_N V z4).symm
    _ <= (_b.filter (fun π:_e (Fin 3)=>π 0≠0/\π 2≠2)).card:=_2 w9
    _ = 3:=by decide
 let π231:_e (Fin 3):=
  { toFun:=![1,2,0]
    invFun:=![2,0,1]
    left_inv:=by decide
    right_inv:=by decide }
 let π312:_e (Fin 3):=
  { toFun:=![2,0,1]
    invFun:=![1,2,0]
    left_inv:=by decide
    right_inv:=by decide }
 let q3:{x // x∈X} ≃ {y // y∈Y}:=(e3X.symm.trans π231).trans e3Y;let q2:{x // x∈X} ≃ {y // y∈Y}:=(e3X.symm.trans π312).trans e3Y
 have z9:q3≠q2:=by
  intro heq
  have:=_J (fun f=>(e3Y.symm (f (e3X 0)))) heq
  simp[q3,q2,π231,π312] at this
 have w4:q3∈V:=by
  simp only[V,_a,_g,true_and];intro x;obtain ⟨i,rfl⟩:=e3X.surjective x
  have hi:q3 (e3X i)=e3Y (π231 i):=by simp[q3]
  rw[hi]
  fin_cases i
  · exact ⟨q0 _ _ hx1 hy2 (by intro h;have:=(_C h).2;simp[e3Y,π231] at this;omega),q1 _ _ hx1 hy2 (by intro h;have:=(_C h).1;simp[e3X] at this;omega)⟩
  · exact ⟨q0 _ _ hx2 hy3 (by intro h;have:=(_C h).1;simp[e3X] at this;omega),q1 _ _ hx2 hy3 (by intro h;have:=(_C h).1;simp[e3X] at this;omega)⟩
  · exact ⟨q0 _ _ hx3 hy1 (by intro h;have:=(_C h).1;simp[e3X] at this;omega),q1 _ _ hx3 hy1 (by intro h;have:=(_C h).2;simp[e3Y,π231] at this;omega)⟩
 have w3:q2∈V:=by
  simp only[V,_a,_g,true_and];intro x;obtain ⟨i,rfl⟩:=e3X.surjective x
  have hi:q2 (e3X i)=e3Y (π312 i):=by simp[q2]
  rw[hi]
  fin_cases i
  · exact ⟨q0 _ _ hx1 hy3 (by intro h;have:=(_C h).2;simp[e3Y,π312] at this;omega),q1 _ _ hx1 hy3 (by intro h;have:=(_C h).1;simp[e3X] at this;omega)⟩
  · exact ⟨q0 _ _ hx2 hy1 (by intro h;have:=(_C h).1;simp[e3X] at this;omega),q1 _ _ hx2 hy1 (by intro h;have:=(_C h).1;simp[e3X] at this;omega)⟩
  · exact ⟨q0 _ _ hx3 hy2 (by intro h;have:=(_C h).1;simp[e3X] at this;omega),q1 _ _ hx3 hy2 (by intro h;have:=(_C h).2;simp[e3Y,π312] at this;omega)⟩
 have z8:¬ W0 α β O q3:=by
  rintro ⟨u,v,huv,hfvu,hU,hS⟩
  obtain ⟨i,rfl⟩:=e3X.surjective u;obtain ⟨j,rfl⟩:=e3X.surjective v
  have hi:(q3 (e3X i)).1=(e3Y (π231 i)).1:=by simp[q3]
  have hj:(q3 (e3X j)).1=(e3Y (π231 j)).1:=by simp[q3]
  rw[hi,hj] at hfvu;rw[hj] at hU;rw[hi] at hS
  fin_cases i <;> fin_cases j <;> simp[e3X,e3Y,π231] at huv hfvu hU hS <;>
    first | omega | exact hnoU11 hU | exact hnoS33 hS
 have z7:¬ W0 α β O q2:=by
  rintro ⟨u,v,huv,hfvu,hU,hS⟩
  obtain ⟨i,rfl⟩:=e3X.surjective u;obtain ⟨j,rfl⟩:=e3X.surjective v
  have hi:(q2 (e3X i)).1=(e3Y (π312 i)).1:=by simp[q2]
  have hj:(q2 (e3X j)).1=(e3Y (π312 j)).1:=by simp[q2]
  rw[hi,hj] at hfvu;rw[hj] at hU;rw[hi] at hS
  fin_cases i <;> fin_cases j <;> simp[e3X,e3Y,π312] at huv hfvu hU hS <;>
    first | omega | exact hnoU11 hU | exact hnoS33 hS
 have v1:2<=(V.filter (fun f=>¬ W0 α β O f)).card:=by
  have w9:({q3,q2}:Finset _)⊆V.filter (fun f=>¬ W0 α β O f):=by
    intro f hf;simp only[_aa,_O] at hf
    rcases hf with rfl | rfl
    · exact _a.mpr ⟨w4,z8⟩
    · exact _a.mpr ⟨w3,z7⟩
  calc
    2=({q3,q2}:Finset _).card:=(Finset.card_pair z9).symm
    _ <= (V.filter (fun f=>¬ W0 α β O f)).card:=_2 w9
 omega
theorem ZT {n a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b)):
  (_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve α Vl) β))).card <=(_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve α Vk) β))).card /\
  3*(_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve α Vl) β))).card +(_b.filter (fun σ:_e (Fin n) =>WZ α β (WX σ))).card <=3*(_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve α Vk) β))).card:=by
 let fk:=fun σ:_e (Fin n)=>WD α β (WX σ)
 let q2:=_b.image fk
 have q0:∀ (P:_e (Fin n)->Prop),(_b.filter P).card =∑ k∈q2,((_b.filter (fun σ=>fk σ=k)).filter P).card:=by
  intro P
  rw[Finset.card_eq_sum_card_fiberwise (f:=fk) (t:=q2)
    (fun σ _=>_I fk (_g σ))]
  refine _l rfl fun k _=>?_
  congr 1;ext σ;simp[and_comm]
 rw[q0 (fun σ=>Vd (WX σ) (Ve (Ve α Vl) β)),q0 (fun σ=>Vd (WX σ) (Ve (Ve α Vk) β)),q0 (fun σ=>WZ α β (WX σ)),_x,_x,← _5]
 have q1:∀ k∈q2,((_b.filter (fun σ=>fk σ=k)).filter
     (fun σ=>Vd (WX σ) (Ve (Ve α Vl) β))).card <=
    ((_b.filter (fun σ=>fk σ=k)).filter
     (fun σ=>Vd (WX σ) (Ve (Ve α Vk) β))).card /\
    3*((_b.filter (fun σ=>fk σ=k)).filter
     (fun σ=>Vd (WX σ) (Ve (Ve α Vl) β))).card +
    ((_b.filter (fun σ=>fk σ=k)).filter
     (fun σ=>WZ α β (WX σ))).card <=
    3*((_b.filter (fun σ=>fk σ=k)).filter
     (fun σ=>Vd (WX σ) (Ve (Ve α Vk) β))).card:=by
  intro k hk;rcases _d.mp hk with ⟨σ₀,_,rfl⟩;have hfb:=Yv α β σ₀
  refine ⟨hfb.1,?_⟩
  by_cases hL:WZ α β (WX σ₀)
  · have hle:((_b.filter (fun σ=>fk σ=fk σ₀)).filter
      (fun σ=>WZ α β (WX σ))).card <=
      (_b.filter (fun σ=>fk σ=fk σ₀)).card:=_aP _ _
    exact (Nat.add_le_add_left hle _).trans (hfb.2 hL)
  · have q4:((_b.filter (fun σ=>fk σ=fk σ₀)).filter
      (fun σ=>WZ α β (WX σ))).card=0:=by
     rw[Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro σ hσ hLσ;have q3:WD α β (WX σ)=WD α β (WX σ₀):=(_a.mp hσ).2;apply hL;rcases hLσ with ⟨x₁,x₂,x₃,y₁,y₂,y₃,h1,h2,h3,h4,hX,hY,hU1,hU2,hU3,hS1,hS2,hS3⟩;have q7:Wb α β (WX σ)=Wb α β (WX σ₀):=_J _P q3
     have q6:(Wn α β (WX σ)).image _P =(Wn α β (WX σ₀)).image _P:=_J (fun t=>t.2.1) q3
     have q5:(Wn α β (WX σ)).image _ar =(Wn α β (WX σ₀)).image _ar:=_J (fun t=>t.2.2) q3
     rw[q7] at hU1 hU2 hU3 hS1 hS2 hS3;rw[q6] at hX;rw[q5] at hY;exact ⟨x₁,x₂,x₃,y₁,y₂,y₃,h1,h2,h3,h4,hX,hY,hU1,hU2,hU3,hS1,hS2,hS3⟩
    rw[q4,_bY];exact Nat.mul_le_mul_left 3 hfb.1
 exact ⟨_y (fun k hk=>(q1 k hk).1),_y (fun k hk=>(q1 k hk).2)⟩
lemma Yw {P:Finset (ℕ×ℕ)} {fx fy:ℕ->ℕ}
   (hx:∀ p∈P,∀ q∈P,p.1<q.1->fx p.1<fx q.1)
   (hy:∀ p∈P,∀ q∈P,p.2<q.2->fy p.2<fy q.2)
   {k:ℕ} (τ:_e (Fin k)):
   Vd (P.image fun p=>(fx p.1,fy p.2)) τ↔Vd P τ:=by
 have q1:∀ p∈P,∀ q∈P,fx p.1<fx q.1↔p.1<q.1:=fun p hp q hq=>by
   constructor
   · intro hlt
     rcases _aB p.1 q.1 with h | h | h
     · exact h
     · rw[h] at hlt;exact _0 hlt (_4 _)
     · exact _0 (_H hlt (hx q hq p hp h)) (_4 _)
   · exact hx p hp q hq
 have q0:∀ p∈P,∀ q∈P,fy p.2<fy q.2↔p.2<q.2:=fun p hp q hq=>by
   constructor
   · intro hlt
     rcases _aB p.2 q.2 with h | h | h
     · exact h
     · rw[h] at hlt;exact _0 hlt (_4 _)
     · exact _0 (_H hlt (hy q hq p hp h)) (_4 _)
   · exact hy p hp q hq
 constructor
 · rintro ⟨f,hfI,hfx,hfy⟩
   choose g hgP hgEq using fun i=>_d.mp (hfI i)
   refine ⟨g,hgP,fun i j hij=>?_,fun i j=>?_⟩
   · rw[← q1 (g i) (hgP i) (g j) (hgP j)]
     have:=hfx i j hij;rw[← hgEq i,← hgEq j] at this;exact this
   · rw[hfy i j,← hgEq i,← hgEq j,q0 (g i) (hgP i) (g j) (hgP j)]
 · rintro ⟨g,hgP,hgx,hgy⟩
   refine ⟨fun i=>(fx (g i).1,fy (g i).2),fun i=>_d.mpr ⟨g i,hgP i,rfl⟩,fun i j hij=>hx (g i) (hgP i) (g j) (hgP j) (hgx i j hij),fun i j=>by rw[q0 (g i) (hgP i) (g j) (hgP j)];exact hgy i j⟩
lemma ZU {P:Finset (ℕ×ℕ)} {S:Finset ℕ} {t:ℕ}
   (h:Vd P (WY S (t+1))):Vd P (WY S t):=by
 rcases h with ⟨f,hfP,hfx,hfy⟩
 refine ⟨fun i=>f i.castSucc,fun i=>hfP _,fun i j hij=>hfx _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij),?_⟩
 intro i j
 by_cases hij:i=j
 · subst hij;simp
 have hne:i.1≠j.1:=fun h=>hij (_K h)
 rw[← hfy i.castSucc j.castSucc];simp only[WY,_Z.coe_toPerm,XO,Fin.val_castSucc,_z];have hi:=i.isLt;have hj:=j.isLt
 split_ifs <;> (try simp only[Fin.val_castSucc]) <;> omega
lemma ZL {P:Finset (ℕ×ℕ)} {S:Finset ℕ} {t₁ t₂:ℕ} (hle:t₁<=t₂)
  (h:Vd P (WY S t₂)):Vd P (WY S t₁):=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact ih (ZU h)
lemma ZV {P:Finset (ℕ×ℕ)} {m₁ m₂:ℕ} (hle:m₁<=m₂)
  (h:Vd P (Vf m₂)):Vd P (Vf m₁):=by
 rcases h with ⟨f,hfP,hfx,hfy⟩
 refine ⟨fun i=>f ⟨i.1,by omega⟩,fun i=>hfP _,fun i j hij=>hfx _ _ (_z.mpr (_z.mp hij)),fun i j=>?_⟩
 rw[← hfy ⟨i.1,by omega⟩ ⟨j.1,by omega⟩]
 simp only[Vf,WY,_Z.coe_toPerm,XO,_z];have hi:=i.isLt;have hj:=j.isLt
 have hi1:i.1/2∈_n m₁:=_A.mpr (by omega)
 have hi2:i.1/2∈_n m₂:=_A.mpr (by omega)
 have hj1:j.1/2∈_n m₁:=_A.mpr (by omega)
 have hj2:j.1/2∈_n m₂:=_A.mpr (by omega)
 simp only[_U hi1,_U hi2,_U hj1,_U hj2]
 split_ifs <;> dsimp only <;> omega
open scoped Classical in
lemma Xy {S:Finset ℕ} {P:Finset (ℕ×ℕ)} {t:ℕ}:
   t<=Vm S P↔Vd P (WY S t):=by
 unfold Vm;constructor
 · intro ht
   have q0:Vd P (WY S (_a6 (fun t=>Vd P (WY S t)) P.card)):=_bE (P:=fun t=>Vd P (WY S t)) (m:=0) (_bz _) (XS P _)
   exact ZL ht q0
 · intro hpat
   exact _bS (YV hpat) hpat
open scoped Classical in
lemma Z0 (P:Finset (ℕ×ℕ)):VA P=Vm ∅ P:=by
 have heq:∀ t,Vj t=WY ∅ t:=fun t=>by ext x;simp[Vj,WY,XO]
 unfold VA Vm;congr 1
open scoped Classical in
lemma Wg {P:Finset (ℕ×ℕ)} {k:ℕ}:
  k<=VA P↔Vd P (Vj k):=by
 have heq:∀ t,Vj t=WY ∅ t:=fun t=>by ext x;simp[Vj,WY,XO]
 rw[Z0 P,Xy,heq]
open scoped Classical in
lemma Wh {P:Finset (ℕ×ℕ)} {m:ℕ}:
   m<=VB P↔Vd P (Vf m):=by
 unfold VB;constructor
 · intro hm
   have q0:Vd P (Vf (_a6 (fun m=>Vd P (Vf m)) P.card)):=_bE (P:=fun m=>Vd P (Vf m)) (m:=0) (_bz _) (XS P _)
   exact ZV hm q0
 · intro hpat
   have hle:m<=P.card:=by have:=YV hpat;omega
   exact _bS hle hpat
open scoped Classical in
lemma XT (P:Finset (ℕ×ℕ)):VA P<=P.card:=by
 unfold VA;exact _bc P.card
open scoped Classical in
lemma XU (P:Finset (ℕ×ℕ)):VB P<=P.card:=by
 unfold VB;exact _bc P.card
lemma ZW (P:Finset (ℕ×ℕ)):2*VB P<=P.card:=YV (Wh.mp _X)
open scoped Classical in
lemma Xe (S:Finset ℕ) (P:Finset (ℕ×ℕ)):Vm S P<=P.card:=by
 unfold Vm;exact _bc P.card
lemma Xz:WG (fun P=>(VA P:ℝ)):=by
 intro P fx fy hx hy _ _
 refine _J Nat.cast (le_antisymm ?_ ?_)
 · rw[Wg,← Yw hx hy];exact Wg.mp _X
 · rw[Wg,Yw hx hy];exact Wg.mp _X
lemma XA:WG (fun P=>(VB P:ℝ)):=by
 intro P fx fy hx hy _ _
 refine _J Nat.cast (le_antisymm ?_ ?_)
 · rw[Wh,← Yw hx hy];exact Wh.mp _X
 · rw[Wh,Yw hx hy];exact Wh.mp _X
lemma XB {a b:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1) (g:Vv a b):
  0<=Vn p g:=
 _aT fun c _=>by split_ifs <;> linarith
lemma Wt {a b:ℕ} (p:ℝ):∑ g:Vv a b,Vn p g=1:=by
 unfold Vn
 rw[← _aL (fun (_:Fin a×Fin b) (v:Bool)=>if v then p else 1-p)]
 simp
lemma Xf {a b:ℕ} (p c:ℝ):W1 (a:=a) (b:=b) p (fun _=>c)=c:=by
 unfold W1;rw[← _an,Wt,_aV]
lemma XV {a b:ℕ} (p:ℝ) (F G:Vv a b->ℝ):
  W1 p (fun g=>F g+G g)=W1 p F+W1 p G:=by
 unfold W1;simp_rw[mul_add,_5]
lemma Yx {a b:ℕ} (p c:ℝ) (F:Vv a b->ℝ):
  W1 p (fun g=>c*F g)=c*W1 p F:=by
 unfold W1;rw[_x]
 refine _l rfl fun g _=>by ring
lemma Z1 {a b:ℕ} {ι:Type*} (p:ℝ) (s:Finset ι) (F:ι->Vv a b->ℝ):
  W1 p (fun g=>∑ i∈s,F i g)=∑ i∈s,W1 p (F i):=by
 unfold W1;simp_rw[_x];exact _6
lemma XC {a b:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1) {F G:Vv a b->ℝ}
  (h:∀ g,F g<=G g):W1 p F<=W1 p G:=
 _y fun g _=>_h (h g) (XB hp0 hp1 g)
lemma Xg {a b:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1) {E₁ E₂:Vv a b->Prop}
   (h:∀ g,E₁ g->E₂ g):WH p E₁<=WH p E₂:=by
 classical
 refine XC hp0 hp1 fun g=>?_
 by_cases h1:E₁ g
 · simp[h1,h g h1]
 · simp only[_ac h1];split_ifs <;> linarith
lemma ZM {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F:Vv a b->ℝ):
  W1 p F =∑ g_out:{c:Fin a×Fin b // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *∑ g_in:{c:Fin a×Fin b // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩):=by
 let e:Vv a b ≃ ({c:Fin a×Fin b // c∉S}->Bool)×({c:Fin a×Fin b // c∈S}->Bool):=
  { toFun:=fun g=>(fun c=>g c.1,fun c=>g c.1)
    invFun:=fun p=>fun c=>if h:c∈S then p.2 ⟨c,h⟩ else p.1 ⟨c,h⟩
    left_inv:=fun g=>by ext c;by_cases h:c∈S <;> simp[h]
    right_inv:=fun ⟨g1,g2⟩=>by
     ext c
     · simp[c.2]
     · simp[c.2] }
 unfold W1;rw[← e.symm.sum_comp,_a1]
 refine _l rfl fun g_out _=>?_
 rw[_x]
 refine _l rfl fun g_in _=>?_
 have hw:Vn p (e.symm (g_out,g_in)) =(∏ c:{c:Fin a×Fin b // c∉S},if g_out c then p else 1-p) *(∏ c:{c:Fin a×Fin b // c∈S},if g_in c then p else 1-p):=by
  unfold Vn
  rw[← Finset.prod_filter_mul_prod_filter_not _b (fun c:Fin a×Fin b=>c∈S),_bP]
  congr 1
  · refine Finset.prod_bij (fun c hc=>⟨c,(_a.mp hc).2⟩)
     (fun _ _=>_g _)
     (fun _ _ _ _ h=>_J Subtype.val h)
     (fun c _=>⟨c.1,_a.mpr ⟨_g _,c.2⟩,rfl⟩)
     (fun c hc=>by simp[e,(_a.mp hc).2])
  · refine Finset.prod_bij (fun c hc=>⟨c,(_a.mp hc).2⟩)
     (fun _ _=>_g _)
     (fun _ _ _ _ h=>_J Subtype.val h)
     (fun c _=>⟨c.1,_a.mpr ⟨_g _,c.2⟩,rfl⟩)
     (fun c hc=>by simp[e,(_a.mp hc).2])
 have h1:e.symm (g_out,g_in)=fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩:=rfl
 rw[← h1,hw];ring
lemma Z2 {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ)
  (F₁ F₂:Vv a b->ℝ)
  (h1:∀ g₁ g₂,(∀ c∈S,g₁ c=g₂ c)->F₁ g₁=F₁ g₂)
  (h2:∀ g₁ g₂,(∀ c∉S,g₁ c=g₂ c)->F₂ g₁=F₂ g₂):
  W1 p (fun g=>F₁ g*F₂ g)=W1 p F₁*W1 p F₂:=by
 let g0:Vv a b:=fun _=>false
 have q3:∀ g_out:{c // c∉S}->Bool,∑ g_in:{c // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F₁ (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩) =W1 p F₁:=by
  intro g_out;rw[ZM S p F₁]
  have q0:∀ g_o:{c // c∉S}->Bool,∑ g_in:{c // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F₁ (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_o ⟨c,h⟩) =∑ g_in:{c // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F₁ (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩):=by
   intro g_o
   refine _l rfl fun g_in _=>?_
   congr 1;exact h1 _ _ fun c hc=>by simp[hc]
  simp_rw[q0,← _an]
  have q2:∑ g_o:{c // c∉S}->Bool,∏ c,(if g_o c then p else 1-p)=1:=by
   rw[← _aL (fun (_:{c // c∉S}) (v:Bool)=>if v then p else 1-p)];simp
  rw[q2,_aV]
 have q1:W1 p F₂ =∑ g_out:{c // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *F₂ (fun c=>if h:c∈S then false else g_out ⟨c,h⟩):=by
  rw[ZM S p F₂]
  refine _l rfl fun g_out _=>?_
  congr 1
  have q0:∀ g_in:{c // c∈S}->Bool,F₂ (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩) =F₂ (fun c=>if h:c∈S then false else g_out ⟨c,h⟩):=fun g_in =>h2 _ _ fun c hc=>by simp[hc]
  simp_rw[q0,← _an]
  have q2:∑ g_in:{c // c∈S}->Bool,∏ c,(if g_in c then p else 1-p)=1:=by
   rw[← _aL (fun (_:{c // c∈S}) (v:Bool)=>if v then p else 1-p)];simp
  rw[q2,_aV]
 rw[ZM S p (fun g=>F₁ g*F₂ g),q1,_x]
 refine _l rfl fun g_out _=>?_
 have q4:∑ g_in:{c // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *(F₁ (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩) *F₂ (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩)) =W1 p F₁*F₂ (fun c=>if h:c∈S then false else g_out ⟨c,h⟩):=by
  rw[← q3 g_out,_an]
  refine _l rfl fun g_in _=>?_
  have hf2:F₂ (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩) =F₂ (fun c=>if h:c∈S then false else g_out ⟨c,h⟩):=h2 _ _ fun c hc=>by simp[hc]
  rw[hf2];ring
 rw[q4];ring
lemma Yk {a b:ℕ} (p:ℝ) (c₀:Fin a×Fin b):
  W1 (a:=a) (b:=b) p (fun g=>if g c₀=true then (1:ℝ) else 0)=p:=by
 rw[ZM {c₀} p]
 have q0:∀ g_out:{c // c∉({c₀}:Finset _)}->Bool,∑ g_in:{c // c∈({c₀}:Finset _)}->Bool,(∏ c,if g_in c then p else 1-p) *(if (if h:c₀∈({c₀}:Finset _) then g_in ⟨c₀,h⟩ else g_out ⟨c₀,h⟩)=true then 1 else 0)=p:=by
  intro g_out
  let e:({c // c∈({c₀}:Finset _)}->Bool) ≃ Bool:=
   { toFun:=fun f=>f ⟨c₀,Finset.mem_singleton_self c₀⟩
     invFun:=fun v _=>v
     left_inv:=fun f=>by
      ext ⟨c,hc⟩;exact _J f (Subtype.ext (_O.mp hc).symm)
     right_inv:=fun _=>rfl }
  rw[← e.symm.sum_comp]
  have q3:∀ v:Bool,(∏ c:{c // c∈({c₀}:Finset _)},if e.symm v c then p else 1-p) =if v then p else 1-p:=by
   intro v
   have q1:(_b:Finset {c // c∈({c₀}:Finset _)})={⟨c₀,Finset.mem_singleton_self c₀⟩}:=by
     ext ⟨c,hc⟩;simp only[_g,_O,true_iff];exact Subtype.ext (_O.mp hc)
   rw[q1,Finset.prod_singleton];rfl
  simp only[Finset.mem_singleton_self,dite_true,q3];simp[e]
 simp_rw[q0];rw[← _an]
 have q2:∑ g_out:{c // c∉({c₀}:Finset _)}->Bool,∏ c,(if g_out c then p else 1-p)=1:=by
  rw[← _aL (fun (_:{c // c∉({c₀}:Finset _)}) (v:Bool)=>if v then p else 1-p)];simp
 rw[q2,_aV]
lemma Yl {a b a' b':ℕ} (φ:Fin a'×Fin b' ↪ Fin a×Fin b) (p:ℝ)
  (G:Vv a' b'->ℝ):
  W1 (a:=a) (b:=b) p (fun g=>G (fun c=>g (φ c))) =
  W1 (a:=a') (b:=b') p G:=by
 let S:Finset (Fin a×Fin b):=_b.image φ;rw[ZM S p]
 let q0:(Fin a'×Fin b') ≃ {c:Fin a×Fin b // c∈S}:=
  { toFun:=fun c=>⟨φ c,_I φ (_g c)⟩
    invFun:=fun c=>_bd (_d.mp c.2)
    left_inv:=fun c=>by
     have h:=(_aH (_d.mp (_I φ (_g c)))).2;exact φ.injective h
    right_inv:=fun c=>Subtype.ext (_aH (_d.mp c.2)).2 }
 let eG:Vv a' b' ≃ ({c:Fin a×Fin b // c∈S}->Bool):=Equiv.arrowCongr q0 (Equiv.refl Bool)
 have q1:∀ g_out:{c // c∉S}->Bool,∑ g_in:{c // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *G (fun c=>if h:φ c∈S then g_in ⟨φ c,h⟩ else g_out ⟨φ c,h⟩) =W1 p G:=by
  intro g_out;unfold W1;rw[← eG.sum_comp]
  refine _l rfl fun g' _=>?_
  have hw:(∏ c:{c // c∈S},if eG g' c then p else 1-p)=Vn p g':=by
    unfold Vn;rw[← q0.prod_comp]
    refine _af rfl fun c _=>?_
    simp[eG]
  have hg:(fun c=>if h:φ c∈S then eG g' ⟨φ c,h⟩ else g_out ⟨φ c,h⟩)=g':=by
    ext c;have hcS:φ c∈S:=_I φ (_g c);rw[_V hcS];change g' (q0.symm (q0 c))=g' c;rw[q0.symm_apply_apply]
  rw[hw,hg]
 simp_rw[q1,← _an]
 have q2:∑ g_out:{c // c∉S}->Bool,∏ c,(if g_out c then p else 1-p)=1:=by
  rw[← _aL (fun (_:{c // c∉S}) (v:Bool)=>if v then p else 1-p)];simp
 rw[q2,_aV]
lemma Zk (x:ℝ):
  HasSum (fun n:ℕ=>x^n/(_o n:ℝ)) (_f x):=by
 have h:=(NormedSpace.expSeries_div_summable x).hasSum
 have heq:_f x=∑' n:ℕ,x^n/(_o n:ℝ):=by
  rw[Real.exp_eq_exp_ℝ];exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸:=ℝ)) x
 rwa[← heq] at h
lemma XD {lam:ℝ} (hlam:0<=lam) (n:ℕ):0<=Vo lam n:=_a8 (_Q (_L _) (_by hlam n)) (_B _)
lemma XE (lam:ℝ):HasSum (Vo lam) 1:=by
 have h:=(Zk lam).mul_left (_f (-lam));rw[← _am,neg_add_cancel,_a2] at h
 exact h.congr_fun fun n=>by unfold Vo;ring
lemma YW (lam:ℝ):Summable (Vo lam):=(XE lam).summable
lemma ZN (lam:ℝ):
  HasSum (fun n:ℕ=>Vo lam n*(n:ℝ)) lam:=by
 have h0:HasSum (fun k:ℕ=>Vo lam (k+1)*((k+1:ℕ):ℝ)) lam:=by
  have h:=(XE lam).mul_left lam;rw[_aW] at h
  refine h.congr_fun fun k=>?_
  unfold Vo;rw[_bD,_a5,pow_succ];have hk:((k+1:ℕ):ℝ)≠0:=_aR.mpr (Nat.succ_ne_zero k);have q0:(_o k:ℝ)≠0:=_aR.mpr (_bo k);field_simp[hk,q0]
 exact (hasSum_nat_add_iff' (f:=fun n=>Vo lam n*(n:ℝ)) 1).mp (by simpa using h0)
lemma Zg (lam:ℝ):
  HasSum (fun n:ℕ=>Vo lam n*((n:ℝ)*((n:ℝ)-1))) (lam^2):=by
 have h0:HasSum (fun k:ℕ=>Vo lam (k+2)*(((k+2:ℕ):ℝ)*(((k+2:ℕ):ℝ)-1))) (lam^2):=by
  have h:=(XE lam).mul_left (lam^2);rw[_aW] at h
  refine h.congr_fun fun k=>?_
  unfold Vo;rw[_bD,_bD,_a5,_a5,pow_succ,pow_succ]
  have h1:((k+2:ℕ):ℝ)≠0:=_aR.mpr (by omega)
  have h2:((k+1:ℕ):ℝ)≠0:=_aR.mpr (by omega)
  have q1:(_o k:ℝ)≠0:=_aR.mpr (_bo k)
  have q0:((k+2:ℕ):ℝ)-1=((k+1:ℕ):ℝ):=by push_cast;ring
  rw[q0];field_simp[h1,h2,q1]
 exact (hasSum_nat_add_iff' (f:=fun n=>Vo lam n*((n:ℝ)*((n:ℝ)-1))) 2).mp
  (by simpa[Finset.sum_range_succ] using h0)
lemma Zl (lam:ℝ):
  HasSum (fun n:ℕ=>Vo lam n*((n:ℝ)-lam)^2) lam:=by
 have h1:=Zg lam;have h2:=(ZN lam).mul_left (1-2*lam);have h3:=(XE lam).mul_left (lam^2);have h:=(h1.add h2).add h3
 have q0:lam^2+(1-2*lam)*lam+lam^2*1=lam:=by ring
 rw[q0] at h
 exact h.congr_fun fun n=>by ring
lemma Zc {lam C:ℝ} (hlam:0<=lam) (_hC:0<=C) {φ:ℕ->ℝ}
  (hφ:∀ n,|φ n|<=C*((n:ℝ)+1)):
  Summable (fun n=>Vo lam n*φ n):=by
 have q0:Summable (fun n:ℕ=>C*(Vo lam n*(n:ℝ)+Vo lam n)):=((ZN lam).summable.add (YW lam)).mul_left C
 refine Summable.of_norm_bounded q0 fun n=>?_
 rw[_bI,abs_mul,_at (XD hlam n)];have:=_h (hφ n) (XD hlam n);linarith
lemma XF (n:ℕ):0<=Vp n:=_a8 (_F fun _ _=>_B _) (_B _)
lemma XW (n:ℕ):0<=Vw n:=_a8 (_F fun _ _=>_B _) (_B _)
lemma Xh (n:ℕ):Vp n<=n:=by
 unfold Vp;have q0:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);rw[_aj q0]
 calc
  ∑ σ:_e (Fin n),(VA (WX σ):ℝ)
   <= ∑ _σ:_e (Fin n),(n:ℝ):=_y fun σ _=>by
    exact_mod_cast (XT (WX σ)).trans (_bi (Xx σ))
  _ = (n:ℝ)*(_o n:ℝ):=by simp[_aJ,_bP]
lemma XG (n:ℕ):Vw n<=n:=by
 unfold Vw;have q0:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);rw[_aj q0]
 calc
  ∑ σ:_e (Fin n),(VB (WX σ):ℝ)
   <= ∑ _σ:_e (Fin n),(n:ℝ):=_y fun σ _=>by
    exact_mod_cast (XU (WX σ)).trans (_bi (Xx σ))
  _ = (n:ℝ)*(_o n:ℝ):=by simp[_aJ,_bP]
lemma Xi {n:ℕ} (key:Fin n->ℕ) (τ α:_e (Fin n)):
   WI (key ∘ α) (τ*α)=WI key τ*α:=by
 ext i
 change (_b.filter (fun j:Fin n=>Vq (key ∘ α) (τ*α) j i)).card =(_b.filter (fun j:Fin n=>Vq key τ j (α i))).card
 refine Finset.card_bij (fun j _=>α j) ?_ (fun _ _ _ _ h=>α.injective h) ?_
 · intro j hj
   exact _a.mpr ⟨_g _,(_a.mp hj).2⟩
 · intro j hj
   refine ⟨α.symm j,_a.mpr ⟨_g _,?_⟩,α.apply_symm_apply j⟩
   have h:=(_a.mp hj).2;simpa[Vq] using h
lemma Zf {a b n k:ℕ} (fx:Fin n->Fin a) (fy:Fin n->Fin b)
   (τx τy:_e (Fin n)) (π:_e (Fin k))
   (h:Vd (W5 fx fy) π):Vd (WX (WJ fx fy τx τy)) π:=by
 rcases h with ⟨φ,hφP,hφx,hφy⟩
 choose idx hidx using fun i=>_d.mp (hφP i)
 let rx:=WI (fun m=>(fx m).1) τx
 let ry:=WI (fun m=>(fy m).1) τy
 refine ⟨fun i=>((rx (idx i)).1,(ry (idx i)).1),?_,?_,?_⟩
 · intro i
   refine _d.mpr ⟨rx (idx i),_g _,?_⟩
   simp[WJ,rx,ry,_e.mul_apply]
 · intro i j hij
   have q1:(fx (idx i)).1<(fx (idx j)).1:=by
     have:=hφx i j hij;rw[← (hidx i).2,← (hidx j).2] at this;exact this
   exact (YT (fun m=>(fx m).1) τx (idx i) (idx j)).mpr (Or.inl q1)
 · intro i j
   constructor
   · intro hπ
     have q0:(fy (idx i)).1<(fy (idx j)).1:=by
       have:=(hφy i j).mp hπ;rw[← (hidx i).2,← (hidx j).2] at this;exact this
     exact (YT (fun m=>(fy m).1) τy (idx i) (idx j)).mpr (Or.inl q0)
   · intro hlt
     rcases _aB (π i) (π j) with h1 | h1 | h1
     · exact h1
     · have hij:i=j:=π.injective h1
       subst hij;exact _0 hlt (_4 _)
     · have q0:(fy (idx j)).1<(fy (idx i)).1:=by
        have:=(hφy j i).mp h1;rw[← (hidx i).2,← (hidx j).2] at this;exact this
       have hgt:(ry (idx j)).1<(ry (idx i)).1:=(YT (fun m=>(fy m).1) τy (idx j) (idx i)).mpr (Or.inl q0)
       exact _0 (_H hlt hgt) (_4 _)
lemma YI {a b n:ℕ} (ψ:_e (Fin n)->ℝ):
  ∑ fx:Fin n->Fin a,∑ fy:Fin n->Fin b,∑ τx:_e (Fin n),∑ τy:_e (Fin n),ψ (WJ fx fy τx τy) =
  ((a*b:ℝ)^n)*(_o n:ℝ)*∑ σ:_e (Fin n),ψ σ:=by
 have q0:(_o n:ℝ)≠0:=_aR.mpr (_bo n)
 suffices h:(_o n:ℝ) *(∑ fx:Fin n->Fin a,∑ fy:Fin n->Fin b,∑ τx:_e (Fin n),∑ τy:_e (Fin n),ψ (WJ fx fy τx τy)) =((a*b:ℝ)^n)*(_o n:ℝ)^2*∑ σ:_e (Fin n),ψ σ by
  apply mul_left_cancel₀ q0;linarith
 have q4:(_o n:ℝ) *(∑ fx:Fin n->Fin a,∑ fy:Fin n->Fin b,∑ τx:_e (Fin n),∑ τy:_e (Fin n),ψ (WJ fx fy τx τy)) =∑ α:_e (Fin n),∑ fx:Fin n->Fin a,∑ fy:Fin n->Fin b,∑ τx:_e (Fin n),∑ τy:_e (Fin n),ψ (WJ (fx ∘ α) fy (τx*α) τy):=by
  have q3:((_b:Finset (_e (Fin n))).card:ℝ)=(_o n:ℝ):=by
   simp[_aJ]
  rw[← q3,← _ai,← _T]
  refine _l rfl fun α _=>?_
  let efx:(Fin n->Fin a) ≃ (Fin n->Fin a):=Equiv.arrowCongr α.symm (Equiv.refl (Fin a));rw[← efx.sum_comp]
  refine _l rfl fun fx _=>?_
  refine _l rfl fun fy _=>?_
  let eτ:_e (Fin n) ≃ _e (Fin n):=Equiv.mulRight α;rw[← eτ.sum_comp]
  refine _l rfl fun τx _=>?_
  refine _l rfl fun τy _=>?_
  rfl
 rw[q4];rw[_6]
 have q1:∀ fx:Fin n->Fin a,∑ α:_e (Fin n),∑ fy:Fin n->Fin b,∑ τx:_e (Fin n),∑ τy:_e (Fin n),ψ (WJ (fx ∘ α) fy (τx*α) τy) =∑ fy:Fin n->Fin b,∑ τx:_e (Fin n),∑ τy:_e (Fin n),∑ σ:_e (Fin n),ψ σ:=by
  intro fx;rw[_6]
  refine _l rfl fun fy _=>?_
  rw[_6]
  refine _l rfl fun τx _=>?_
  rw[_6]
  refine _l rfl fun τy _=>?_
  let rx:=WI (fun k=>(fx k).1) τx
  let ry:=WI (fun k=>(fy k).1) τy
  have q2:∀ α:_e (Fin n),WJ (fx ∘ α) fy (τx*α) τy=ry*α⁻¹*rx⁻¹:=by
   intro α
   change ry*(WI ((fun k=>(fx k).1) ∘ α) (τx*α))⁻¹=ry*α⁻¹*rx⁻¹
   rw[Xi,mul_inv_rev,_bm]
  simp_rw[q2];let eα:_e (Fin n) ≃ _e (Fin n):=((Equiv.inv (_e (Fin n))).trans (Equiv.mulLeft ry)).trans (Equiv.mulRight rx⁻¹);exact eα.sum_comp ψ
 simp_rw[q1];simp only[_T,_8,_bV,_7,_aJ,_ai,Nat.cast_pow];rw[mul_pow];ring
lemma Zj {α:Type*} [Fintype α] [DecidableEq α]
  (S:Finset α) (n:ℕ):
  ((_b.filter (fun f:Fin n->α=>_b.image f=S)).card:ℝ) =
  ∑ T∈S.powerset,(-1:ℝ)^(S.card-T.card)*(T.card:ℝ)^n:=by
 have h1:∀ T∈S.powerset,((T.card:ℝ)^n) =∑ f:Fin n->α,if _b.image f⊆T then (1:ℝ) else 0:=by
  intro T _;rw[_aD]
  have q3:(_b.filter (fun f:Fin n->α=>_b.image f⊆T)).card=T.card^n:=by
   let e:{f:Fin n->α // _b.image f⊆T} ≃ (Fin n->{x // x∈T}):=
    { toFun:=fun ⟨f,hf⟩ i=>⟨f i,hf (_I f (_g i))⟩
      invFun:=fun g=>⟨fun i=>(g i).1,fun x hx=>by
        rcases _d.mp hx with ⟨i,_,rfl⟩;exact (g i).2⟩
      left_inv:=fun ⟨f,_⟩=>by ext i;rfl
      right_inv:=fun g=>by ext i;rfl }
   have q0:=Fintype.card_congr e;simp only[Fintype.card_subtype,_bV,_7,Finset.filter_mem_eq_inter,Finset.univ_inter] at q0;exact q0
  rw[q3];push_cast;rfl
 symm
 calc
  ∑ T∈S.powerset,(-1:ℝ)^(S.card-T.card)*(T.card:ℝ)^n
   = ∑ T∈S.powerset,∑ f:Fin n->α,if _b.image f⊆T then (-1:ℝ)^(S.card-T.card) else 0:=by
    refine _l rfl fun T hT=>?_
    rw[h1 T hT,_x]
    refine _l rfl fun f _=>by split_ifs <;> ring
  _ = ∑ f:Fin n->α,∑ T∈S.powerset,if _b.image f⊆T then (-1:ℝ)^(S.card-T.card) else 0:=_6
  _ = ∑ f:Fin n->α,if _b.image f=S then (1:ℝ) else 0:=by
    refine _l rfl fun f _=>?_
    by_cases q0:_b.image f⊆S
    · let D:=S \ _b.image f
      have q4:(∑ T∈S.powerset,if _b.image f⊆T then (-1:ℝ)^(S.card-T.card) else 0) =∑ U∈D.powerset,(-1:ℝ)^U.card:=by
        rw[← _av]
        refine Finset.sum_bij (fun T _=>S \ T) ?_ ?_ ?_ ?_
        · intro T hT
          rw[Finset.mem_powerset];have hTS:=Finset.mem_powerset.mp (_a.mp hT).1;have hfT:=(_a.mp hT).2;intro x hx;rw[_R] at hx ⊢
          exact ⟨hx.1,fun hf=>hx.2 (hfT hf)⟩
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1S:=Finset.mem_powerset.mp (_a.mp hT₁).1;have h2S:=Finset.mem_powerset.mp (_a.mp hT₂).1
          calc
            T₁=S \ (S \ T₁):=(Finset.sdiff_sdiff_eq_self h1S).symm
            _ = S \ (S \ T₂):=by rw[heq]
            _ = T₂:=Finset.sdiff_sdiff_eq_self h2S
        · intro U hU
          have hUD:=Finset.mem_powerset.mp hU;have hUS:U⊆S:=hUD.trans Finset.sdiff_subset
          refine ⟨S \ U,_a.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,?_⟩,Finset.sdiff_sdiff_eq_self hUS⟩
          intro x hx;rw[_R]
          exact ⟨q0 hx,fun hxU=>(_R.mp (hUD hxU)).2 hx⟩
        · intro T hT
          have hTS:=Finset.mem_powerset.mp (_a.mp hT).1;rw[Finset.card_sdiff_of_subset hTS]
      rw[q4]
      have q5:∑ U∈D.powerset,(-1:ℝ)^U.card=if D=∅ then 1 else 0:=by
        by_cases hD:D=∅
        · simp[hD]
        · rw[_ac hD]
          have hne:D.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hD;rcases hne with ⟨x,hx⟩;let D':=D.erase x;have q2:D=insert x D':=(Finset.insert_erase hx).symm;have q1:x∉D':=Finset.notMem_erase x D;rw[q2,Finset.powerset_insert];rw[Finset.sum_union]
          · rw[_bF]
            · rw[← _5]
              refine _be fun U hU=>?_
              have hxU:x∉U:=fun h=>q1 (Finset.mem_powerset.mp hU h)
              rw[Finset.card_insert_of_notMem hxU,pow_succ];ring
            · intro U₁ hU₁ U₂ hU₂ heq
              have h1:x∉U₁:=fun h=>q1 (Finset.mem_powerset.mp hU₁ h)
              have h2:x∉U₂:=fun h=>q1 (Finset.mem_powerset.mp hU₂ h)
              have:=_J (fun s=>s.erase x) heq
              simpa[Finset.erase_insert h1,Finset.erase_insert h2] using this
          · rw[_ay]
            intro U hU hUimg;rcases _d.mp hUimg with ⟨V,_,rfl⟩;exact q1 (Finset.mem_powerset.mp hU (Finset.mem_insert_self x V))
      rw[q5]
      have q2:D=∅↔_b.image f=S:=by
        rw[Finset.sdiff_eq_empty_iff_subset]
        exact ⟨fun h=>Finset.Subset.antisymm q0 h,fun h=>h ▸ Finset.Subset.refl S⟩
      by_cases heq:_b.image f=S
      · simp[heq,q2.mpr heq]
      · have q6:D≠∅:=mt q2.mp heq
        simp[heq,q6]
    · have hne:_b.image f≠S:=fun h=>q0 (h ▸ Finset.Subset.refl S)
      rw[_ac hne]
      refine _be fun T hT=>?_
      rw[_ac (fun hfT=>q0 (hfT.trans (Finset.mem_powerset.mp hT)))]
  _ = ((_b.filter (fun f:Fin n->α=>_b.image f=S)).card:ℝ):=by
    rw[_aD]
lemma Zr {a b:ℕ} (ha:0<a) (hb:0<b) {p:ℝ}
  (_hp0:0<=p) (hp1:p<1) (g:Vv a b):
  let lam:=-((a*b:ℕ):ℝ)*_s (1-p)
  let Sg:=_b.filter (fun c:Fin a×Fin b=>g c=true)
  HasSum (fun n:ℕ=>Vo lam n *((_b.filter (fun f:Fin n->Fin a×Fin b=>_b.image f=Sg)).card:ℝ) /(((a*b:ℕ):ℝ)^n)) (Vn p g):=by
 intro lam Sg;have z4:(0:ℝ)<((a*b:ℕ):ℝ):=_G.mpr (Nat.mul_pos ha hb)
 have q8:0<1-p:=by linarith
 have q9:∀ n:ℕ,Vo lam n *((_b.filter (fun f:Fin n->Fin a×Fin b=>_b.image f=Sg)).card:ℝ) /(((a*b:ℕ):ℝ)^n) =∑ T∈Sg.powerset,((-1:ℝ)^(Sg.card-T.card)*_f (-lam)) *((lam*(T.card:ℝ)/((a*b:ℕ):ℝ))^n/(_o n:ℝ)):=by
  intro n;rw[Zj Sg n,_x,Finset.sum_div]
  refine _l rfl fun T _=>?_
  unfold Vo;rw[mul_pow,div_pow];ring
 simp_rw[q9]
 have z0:∀ T∈Sg.powerset,HasSum (fun n:ℕ=>((-1:ℝ)^(Sg.card-T.card)*_f (-lam)) *((lam*(T.card:ℝ)/((a*b:ℕ):ℝ))^n/(_o n:ℝ)))
    (((-1:ℝ)^(Sg.card-T.card)*_f (-lam)) *_f (lam*(T.card:ℝ)/((a*b:ℕ):ℝ))):=fun T _ =>
  (Zk _).mul_left _
 have z5:=hasSum_sum z0
 have z3:(∑ T∈Sg.powerset,((-1:ℝ)^(Sg.card-T.card)*_f (-lam)) *_f (lam*(T.card:ℝ)/((a*b:ℕ):ℝ)))=Vn p g:=by
  have hq:_f (lam/((a*b:ℕ):ℝ))=(1-p)⁻¹:=by
   have:lam/((a*b:ℕ):ℝ)=-_s (1-p):=by
    dsimp only[lam];field_simp[_D z4]
   rw[this,_bR,_bt q8]
  have q0:_f (-lam)=(1-p)^(a*b):=by
   have:-lam=((a*b:ℕ):ℝ)*_s (1-p):=by dsimp only[lam];ring
   rw[this,_W,_bt q8]
  have z1:∀ T:Finset (Fin a×Fin b),_f (lam*(T.card:ℝ)/((a*b:ℕ):ℝ))=((1-p)⁻¹)^T.card:=by
   intro T
   have:lam*(T.card:ℝ)/((a*b:ℕ):ℝ)=(T.card:ℝ)*(lam/((a*b:ℕ):ℝ)):=by ring
   rw[this,_W,hq]
  simp_rw[z1,q0]
  have q6:∀ s:Finset (Fin a×Fin b),∀ x y:ℝ,∑ T∈s.powerset,x^(s.card-T.card)*y^T.card=(x+y)^s.card:=by
   intro s x y
   induction s using Finset.induction_on with
   | empty=>simp
   | @insert c s hc ih =>
    rw[Finset.powerset_insert,Finset.sum_union]
    · rw[_bF]
      · rw[Finset.card_insert_of_notMem hc]
        have z2:∑ T∈s.powerset,x^(s.card+1-T.card)*y^T.card =x*∑ T∈s.powerset,x^(s.card-T.card)*y^T.card:=by
         rw[_x]
         refine _l rfl fun T hT=>?_
         have hle:T.card<=s.card:=_2 (Finset.mem_powerset.mp hT)
         have z6:s.card+1-T.card=(s.card-T.card)+1:=by omega
         rw[z6,pow_succ];ring
        have q5:∑ T∈s.powerset,x^(s.card+1-(insert c T).card)*y^(insert c T).card =y*∑ T∈s.powerset,x^(s.card-T.card)*y^T.card:=by
         rw[_x]
         refine _l rfl fun T hT=>?_
         have hcT:c∉T:=fun h=>hc (Finset.mem_powerset.mp hT h)
         rw[Finset.card_insert_of_notMem hcT,Nat.add_sub_add_right,pow_succ];ring
        rw[z2,q5,ih,pow_succ];ring
      · intro U₁ hU₁ U₂ hU₂ heq
        have h1:c∉U₁:=fun h=>hc (Finset.mem_powerset.mp hU₁ h)
        have h2:c∉U₂:=fun h=>hc (Finset.mem_powerset.mp hU₂ h)
        have:=_J (fun u=>u.erase c) heq
        simpa[Finset.erase_insert h1,Finset.erase_insert h2] using this
    · rw[_ay]
      intro U hU hUimg;rcases _d.mp hUimg with ⟨V,_,rfl⟩;exact hc (Finset.mem_powerset.mp hU (Finset.mem_insert_self c V))
  have q3:(∑ T∈Sg.powerset,((-1:ℝ)^(Sg.card-T.card)*(1-p)^(a*b))*((1-p)⁻¹)^T.card) =(1-p)^(a*b)*∑ T∈Sg.powerset,(-1:ℝ)^(Sg.card-T.card)*((1-p)⁻¹)^T.card:=by
   rw[_x]
   refine _l rfl fun T _=>by ring
  rw[q3,q6 Sg (-1) (1-p)⁻¹]
  have q7:Sg.card<=a*b:=by
   calc
    Sg.card<=(_b:Finset (Fin a×Fin b)).card:=_aP _ _
    _ = a*b:=by simp
  have q4:(1-p)^(a*b)*(-1+(1-p)⁻¹)^Sg.card =p^Sg.card*(1-p)^(a*b-Sg.card):=by
   have z7:(1-p)^(a*b)=(1-p)^Sg.card*(1-p)^(a*b-Sg.card):=by
    rw[← pow_add,_ba q7]
   rw[z7,_bm,_bP ((1-p)^(a*b-Sg.card)),← _bm,← mul_pow];congr 1;congr 1;field_simp[_D q8];ring
  rw[q4];unfold Vn
  rw[← Finset.prod_filter_mul_prod_filter_not _b (fun c:Fin a×Fin b=>g c=true)]
  have z9:∏ c∈_b.filter (fun c:Fin a×Fin b=>g c=true),(if g c then p else 1-p) =p^Sg.card:=by
   calc
    ∏ c∈Sg,(if g c then p else 1-p)
      = ∏ _c∈Sg,p:=_af rfl fun c hc=>by simp[(_a.mp hc).2]
    _ = p^Sg.card:=by simp
  have z8:∏ c∈_b.filter (fun c:Fin a×Fin b=>¬ g c=true),(if g c then p else 1-p) =(1-p)^(a*b-Sg.card):=by
   have q1:(_b.filter (fun c:Fin a×Fin b=>¬ g c=true)).card=a*b-Sg.card:=by
    have q2:=Finset.card_filter_add_card_filter_not (s:=(_b:Finset (Fin a×Fin b)))
      (p:=fun c=>g c=true)
    simp only[_8,_bT,_7] at q2;change Sg.card+_=a*b at q2;omega
   calc
    ∏ c∈_b.filter (fun c:Fin a×Fin b=>¬ g c=true),(if g c then p else 1-p)
      = ∏ _c∈_b.filter (fun c:Fin a×Fin b=>¬ g c=true),(1-p):=_af rfl fun c hc=>by simp[(_a.mp hc).2]
    _ = (1-p)^(a*b-Sg.card):=by rw[_az,q1]
  rw[z9,z8]
 exact z3 ▸ z5
lemma Zz {a b:ℕ} (ha:0<a) (hb:0<b) {p:ℝ}
  (hp0:0<=p) (hp1:p<1) (F:Finset (ℕ×ℕ)->ℝ)
  (hF_nn:∀ P,0<=F P)
  (hF_tie:∀ {n:ℕ} (fx:Fin n->Fin a) (fy:Fin n->Fin b) (τx τy:_e (Fin n)),F (W5 fx fy)<=F (WX (WJ fx fy τx τy)))
  {C:ℝ} (hC:0<=C) (hF_lin:∀ {n:ℕ} (σ:_e (Fin n)),F (WX σ)<=C*((n:ℝ)+1)):
  let lam:=-((a*b:ℕ):ℝ)*_s (1-p)
  W1 (a:=a) (b:=b) p (fun g=>F (W2 g)) <=W3 lam (fun n=>(∑ σ:_e (Fin n),F (WX σ))/(_o n:ℝ)):=by
 intro lam;have z2:(0:ℝ)<((a*b:ℕ):ℝ):=_G.mpr (Nat.mul_pos ha hb)
 have z1:0<=lam:=by
  have hlog:_s (1-p)<=0:=_b2 (by linarith) (by linarith)
  dsimp only[lam];nlinarith
 have q6:∀ g:Vv a b,HasSum (fun n:ℕ =>(Vo lam n *((_b.filter (fun f:Fin n->Fin a×Fin b =>_b.image f=_b.filter (fun c=>g c=true))).card:ℝ) /(((a*b:ℕ):ℝ)^n))*F (W2 g))
    (Vn p g*F (W2 g)):=fun g =>
  (Zr ha hb hp0 hp1 g).mul_right (F (W2 g))
 have z0:=hasSum_sum (s:=(_b:Finset (Vv a b))) (fun g _=>q6 g)
 have q4:W1 (a:=a) (b:=b) p (fun g=>F (W2 g)) =∑' n:ℕ,∑ g:Vv a b,(Vo lam n *((_b.filter (fun f:Fin n->Fin a×Fin b =>_b.image f=_b.filter (fun c=>g c=true))).card:ℝ) /(((a*b:ℕ):ℝ)^n))*F (W2 g):=z0.tsum_eq.symm
 rw[q4]
 have q1:∀ n:ℕ,(∑ g:Vv a b,(Vo lam n *((_b.filter (fun f:Fin n->Fin a×Fin b =>_b.image f=_b.filter (fun c=>g c=true))).card:ℝ) /(((a*b:ℕ):ℝ)^n))*F (W2 g)) <=Vo lam n*((∑ σ:_e (Fin n),F (WX σ))/(_o n:ℝ)):=by
  intro n;have q0:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);have q3:(0:ℝ)<((a*b:ℕ):ℝ)^n:=_ch z2 n
  have z4:∑ g:Vv a b,((_b.filter (fun f:Fin n->Fin a×Fin b =>_b.image f=_b.filter (fun c=>g c=true))).card:ℝ)*F (W2 g) =∑ f:Fin n->Fin a×Fin b,F (W5 (fun k=>(f k).1) (fun k=>(f k).2)):=by
   calc
    ∑ g:Vv a b,((_b.filter (fun f:Fin n->Fin a×Fin b =>_b.image f=_b.filter (fun c=>g c=true))).card:ℝ)*F (W2 g)
     = ∑ g:Vv a b,∑ f∈_b.filter (fun f:Fin n->Fin a×Fin b =>_b.image f=_b.filter (fun c=>g c=true)),F (W5 (fun k=>(f k).1) (fun k=>(f k).2)):=by
      refine _l rfl fun g _=>?_
      rw[← _ai,← _T]
      refine _l rfl fun f hf=>?_
      have z3:=(_a.mp hf).2;congr 1;unfold W2 W5;rw[← z3,Finset.image_image];rfl
    _ = ∑ f:Fin n->Fin a×Fin b,F (W5 (fun k=>(f k).1) (fun k=>(f k).2)):=by
      symm
      rw[← Finset.sum_fiberwise_of_maps_to (g:=fun f=>fun c=>decide (c∈_b.image f))
        (fun _ _=>_g _)]
      refine _l rfl fun g _=>?_
      refine _l ?_ (fun _ _=>rfl)
      ext f;simp only[_a,_g,true_and];constructor
      · intro h;rw[← h];ext c;simp
      · intro h;ext c
        have hmem:c∈_b.image f↔g c=true:=by rw[h];simp
        cases hgc:g c <;> simp_all
  have q5:(∑ g:Vv a b,(Vo lam n *((_b.filter (fun f:Fin n->Fin a×Fin b =>_b.image f=_b.filter (fun c=>g c=true))).card:ℝ) /(((a*b:ℕ):ℝ)^n))*F (W2 g)) =Vo lam n/(((a*b:ℕ):ℝ)^n) *∑ f:Fin n->Fin a×Fin b,F (W5 (fun k=>(f k).1) (fun k=>(f k).2)):=by
   rw[← z4,_x]
   refine _l rfl fun g _=>by ring
  rw[q5]
  have q9:(_o n:ℝ)^2 *∑ f:Fin n->Fin a×Fin b,F (W5 (fun k=>(f k).1) (fun k=>(f k).2)) <=((a*b:ℝ)^n)*(_o n:ℝ)*∑ σ:_e (Fin n),F (WX σ):=by
   let ef:(Fin n->Fin a×Fin b) ≃ (Fin n->Fin a)×(Fin n->Fin b):=Equiv.arrowProdEquivProdArrow _ _ _
   have q7:∑ f:Fin n->Fin a×Fin b,F (W5 (fun k=>(f k).1) (fun k=>(f k).2)) =∑ fx:Fin n->Fin a,∑ fy:Fin n->Fin b,F (W5 fx fy):=by
    rw[← ef.symm.sum_comp,_a1];rfl
   rw[q7]
   have z7:(_o n:ℝ)^2 *∑ fx:Fin n->Fin a,∑ fy:Fin n->Fin b,F (W5 fx fy) =∑ fx:Fin n->Fin a,∑ fy:Fin n->Fin b,∑ _τx:_e (Fin n),∑ _τy:_e (Fin n),F (W5 fx fy):=by
    simp only[_T,_8,_aJ,_7,_ai,_x]
    refine _l rfl fun fx _=>_l rfl fun fy _=>by ring
   calc
    (_o n:ℝ)^2*∑ fx:Fin n->Fin a,∑ fy:Fin n->Fin b,F (W5 fx fy)
     = ∑ fx:Fin n->Fin a,∑ fy:Fin n->Fin b,∑ _τx:_e (Fin n),∑ _τy:_e (Fin n),F (W5 fx fy):=z7
    _ <= ∑ fx:Fin n->Fin a,∑ fy:Fin n->Fin b,∑ τx:_e (Fin n),∑ τy:_e (Fin n),F (WX (WJ fx fy τx τy)):=_y fun fx _=>_y fun fy _ =>_y fun τx _=>_y fun τy _=>hF_tie fx fy τx τy
    _ = ((a*b:ℝ)^n)*(_o n:ℝ)*∑ σ:_e (Fin n),F (WX σ):=YI (fun σ=>F (WX σ))
  have q8:((a*b:ℕ):ℝ)^n=((a*b:ℝ)^n):=by push_cast;rfl
  have z6:(∑ f:Fin n->Fin a×Fin b,F (W5 (fun k=>(f k).1) (fun k=>(f k).2))) /(((a*b:ℕ):ℝ)^n)<=(∑ σ:_e (Fin n),F (WX σ))/(_o n:ℝ):=by
   rw[_aK q3 q0,q8];have z8:(0:ℝ)<(_o n:ℝ):=q0;nlinarith
  have hpw:=_h z6 (XD z1 n)
  calc
   Vo lam n/((a*b:ℕ):ℝ)^n *∑ f:Fin n->Fin a×Fin b,F (W5 (fun k=>(f k).1) (fun k=>(f k).2))
    = Vo lam n*((∑ f:Fin n->Fin a×Fin b,F (W5 (fun k=>(f k).1) (fun k=>(f k).2)))/((a*b:ℕ):ℝ)^n):=by ring
   _ <= Vo lam n*((∑ σ:_e (Fin n),F (WX σ))/(_o n:ℝ)):=hpw
 have q2:Summable (fun n=>Vo lam n*((∑ σ:_e (Fin n),F (WX σ))/(_o n:ℝ))):=by
  refine Zc z1 hC fun n=>?_
  have hnn:0<=(∑ σ:_e (Fin n),F (WX σ))/(_o n:ℝ):=_a8 (_F fun σ _=>hF_nn _) (_B _)
  rw[_at hnn];have z5:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);rw[_aj z5]
  calc
   ∑ σ:_e (Fin n),F (WX σ)
    <= ∑ _σ:_e (Fin n),C*((n:ℝ)+1):=_y fun σ _=>hF_lin σ
   _ = C*((n:ℝ)+1)*(_o n:ℝ):=by simp[_aJ,_bP]
 exact Summable.tsum_le_tsum q1 z0.summable q2
theorem ZA {a b:ℕ} (ha:0<a) (hb:0<b) {p:ℝ}
  (hp0:0<=p) (hp1:p<1):
  W1 (a:=a) (b:=b) p (fun g=>(VB (W2 g):ℝ)) <=Vy (_m (-((a*b:ℕ):ℝ)*_s (1-p))):=by
 have q0:0<=-((a*b:ℕ):ℝ)*_s (1-p):=by
  have hlog:_s (1-p)<=0:=_b2 (by linarith) (by linarith)
  nlinarith [_B (α:=ℝ) (a*b)]
 have hsq:_m (-((a*b:ℕ):ℝ)*_s (1-p))^2 =-((a*b:ℕ):ℝ)*_s (1-p):=_bh q0;unfold Vy;rw[hsq]
 exact Zz ha hb hp0 hp1 (fun P=>(VB P:ℝ))
  (fun _=>_B _)
  (fun fx fy τx τy=>by
   exact_mod_cast Wh.mpr (Zf fx fy τx τy _ (Wh.mp _X)))
  _aI
  (fun {n} σ=>by
   have h:VB (WX σ)<=n:=(XU _).trans (_bi (Xx σ))
   have h':(VB (WX σ):ℝ)<=(n:ℝ):=by exact_mod_cast h
   linarith)
lemma Xj (M:ℕ) (p:ℝ) (Φ:Finset (ℕ×ℕ)->ℝ) (hΦ:WG Φ):
  W1 (a:=M) (b:=M) p (fun g=>if Xt g then Φ (W2 g) else 0) =∑ n∈_n (M+1),VE M p n*((∑ σ:_e (Fin n),Φ (WX σ))/(_o n:ℝ)):=by
 classical
 have q9:∀ g:Vv M M,Xt g->(W2 g).card<=M:=by
  intro g hCF
  have q7:Set.InjOn _P (W2 g:Set (ℕ×ℕ)):=fun p hp q hq heq=>by
    by_contra hne;exact (hCF p hp q hq hne).1 heq
  calc
    (W2 g).card=((W2 g).image _P).card:=(_bn q7).symm
    _ <= (_n M).card:=_2 fun x hx=>by
          rcases _d.mp hx with ⟨q,hq,rfl⟩;rcases _d.mp hq with ⟨c,_,rfl⟩;exact _A.mpr c.1.isLt
    _ = M:=_ab M
 have w0:W1 (a:=M) (b:=M) p (fun g=>if Xt g then Φ (W2 g) else 0) =∑ n∈_n (M+1),∑ g∈_b.filter (fun g:Vv M M=>Xt g/\(W2 g).card=n),Vn p g*Φ (W2 g):=by
  unfold W1;simp_rw[mul_ite,_bs];rw[← _av]
  rw[← Finset.sum_fiberwise_of_maps_to (g:=fun g:Vv M M=>(W2 g).card)
    (t:=_n (M+1)) (fun g hg=>_A.mpr (Nat.lt_succ_of_le (q9 g (_a.mp hg).2)))]
  refine _l rfl fun n _=>?_
  refine _l ?_ (fun _ _=>rfl)
  ext g;simp
 rw[w0]
 refine _l rfl fun n hn=>?_
 have hnM:n<=M:=Nat.lt_succ_iff.mp (_A.mp hn);have z3:(_o n:ℝ)≠0:=_aR.mpr (_bo n)
 have hgw:∀ g:Vv M M,(W2 g).card=n->Vn p g=p^n*(1-p)^(M*M-n):=by
  intro g hgn
  have q2:(_b.filter (fun c:Fin M×Fin M=>g c=true)).card=n:=by
    have q7:_au (fun c:Fin M×Fin M=>(c.1.1,c.2.1)):=fun c₁ c₂ h=>_ax (_K (_C h).1) (_K (_C h).2)
    rw[← hgn];unfold W2;exact (_N _ q7).symm
  unfold Vn
  rw[← Finset.prod_filter_mul_prod_filter_not _b (fun c:Fin M×Fin M=>g c=true)]
  have hp1:∏ c∈_b.filter (fun c:Fin M×Fin M=>g c=true),(if g c then p else 1-p)=p^n:=by
    calc
      _ = ∏ _c∈_b.filter (fun c:Fin M×Fin M=>g c=true),p:=_af rfl fun c hc=>by simp[(_a.mp hc).2]
      _ = p^n:=by rw[_az,q2]
  have q6:(_b.filter (fun c:Fin M×Fin M=>¬ g c=true)).card=M*M-n:=by
    have z7:=Finset.card_filter_add_card_filter_not (s:=(_b:Finset (Fin M×Fin M)))
      (p:=fun c=>g c=true)
    simp only[_8,_bT,_7] at z7;omega
  have hp2:∏ c∈_b.filter (fun c:Fin M×Fin M=>¬ g c=true),(if g c then p else 1-p)=(1-p)^(M*M-n):=by
    calc
      _ = ∏ _c∈_b.filter (fun c:Fin M×Fin M=>¬ g c=true),(1-p):=_af rfl fun c hc=>by simp[(_a.mp hc).2]
      _ = (1-p)^(M*M-n):=by rw[_az,q6]
  rw[hp1,hp2]
 let z5:=Finset.powersetCard n (_b:Finset (Fin M))
 let mkGrid (X Y:Finset (Fin M)) (hX:X.card=n) (hY:Y.card=n)
    (σ:_e (Fin n)):Vv M M:=
  let eX:=X.orderIsoOfFin hX;let eY:=Y.orderIsoOfFin hY
  fun c=>decide (∃ i:Fin n,(eX i).1=c.1/\(eY (σ i)).1=c.2)
 have z1:∀ X Y hX hY σ,W2 (mkGrid X Y hX hY σ) =(WX σ).image (fun q =>((if h:q.1<n then ((X.orderIsoOfFin hX ⟨q.1,h⟩).1:Fin M).1 else 0),(if h:q.2<n then ((Y.orderIsoOfFin hY ⟨q.2,h⟩).1:Fin M).1 else 0))):=by
  intro X Y hX hY σ;ext ⟨x,y⟩;simp only[W2,mkGrid,WX,_d,_a,_g,true_and,decide_eq_true_eq];constructor
  · rintro ⟨⟨cx,cy⟩,⟨i,hcx,hcy⟩,hxy⟩
    refine ⟨(i.1,(σ i).1),⟨i,rfl⟩,?_⟩
    simp only[i.isLt,(σ i).isLt,dite_true,Fin.eta];rw[hcx,hcy];exact hxy
  · rintro ⟨⟨qx,qy⟩,⟨i,hq⟩,hxy⟩
    have hq1:=(_C hq).1;have hq2:=(_C hq).2;subst hq1;subst hq2;simp only[i.isLt,(σ i).isLt,dite_true,Fin.eta] at hxy;exact ⟨((X.orderIsoOfFin hX i).1,(Y.orderIsoOfFin hY (σ i)).1),⟨i,rfl,rfl⟩,hxy⟩
 have hmk_Φ:∀ X Y hX hY σ,Φ (W2 (mkGrid X Y hX hY σ))=Φ (WX σ):=by
  intro X Y hX hY σ;rw[z1 X Y hX hY σ]
  refine hΦ (WX σ)
    (fun a=>if h:a<n then ((X.orderIsoOfFin hX ⟨a,h⟩).1:Fin M).1 else 0)
    (fun a=>if h:a<n then ((Y.orderIsoOfFin hY ⟨a,h⟩).1:Fin M).1 else 0)
    ?_ ?_ (fun _ _ _ _ h=>by rw[h]) (fun _ _ _ _ h=>by rw[h])
  · intro p hp q hq hlt
    rcases _d.mp hp with ⟨i,_,rfl⟩;rcases _d.mp hq with ⟨j,_,rfl⟩;simp only[i.isLt,j.isLt,dite_true,Fin.eta];exact (X.orderIsoOfFin hX).strictMono (_z.mpr hlt)
  · intro p hp q hq hlt
    rcases _d.mp hp with ⟨i,_,rfl⟩;rcases _d.mp hq with ⟨j,_,rfl⟩;simp only[(σ i).isLt,(σ j).isLt,dite_true,Fin.eta];exact (Y.orderIsoOfFin hY).strictMono (_z.mpr hlt)
 have z2:∀ X Y hX hY σ,Xt (mkGrid X Y hX hY σ)/\(W2 (mkGrid X Y hX hY σ)).card=n:=by
  intro X Y hX hY σ;let eX:=X.orderIsoOfFin hX;let eY:=Y.orderIsoOfFin hY
  have z0:W2 (mkGrid X Y hX hY σ) =_b.image (fun i:Fin n=>((eX i).1.1,(eY (σ i)).1.1)):=by
    ext ⟨x,y⟩;simp only[W2,mkGrid,_d,_a,_g,true_and,decide_eq_true_eq];constructor
    · rintro ⟨⟨cx,cy⟩,⟨i,hcx,hcy⟩,hxy⟩
      exact ⟨i,by rw[hcx,hcy];exact hxy⟩
    · rintro ⟨i,h⟩;exact ⟨((eX i).1,(eY (σ i)).1),⟨i,rfl,rfl⟩,h⟩
  unfold Xt;rw[z0];constructor
  · intro p hp q hq hpq
    rcases _d.mp hp with ⟨i,_,rfl⟩;rcases _d.mp hq with ⟨j,_,rfl⟩
    have hij:i≠j:=fun h=>hpq (by rw[h])
    refine ⟨fun h=>hij (eX.injective (Subtype.ext (_K (show ((eX i).1:Fin M).1=((eX j).1:Fin M).1 from h)))),fun h=>hij (σ.injective (eY.injective (Subtype.ext (_K (show ((eY (σ i)).1:Fin M).1=((eY (σ j)).1:Fin M).1 from h)))))⟩
  · rw[_N _ (fun i j h =>eX.injective (Subtype.ext (_K (_C h).1))),_bp]
 have w3:∑ g∈_b.filter (fun g:Vv M M=>Xt g/\(W2 g).card=n),Φ (W2 g) =∑ p∈(z5×ˢz5)×ˢ(_b:Finset (_e (Fin n))),Φ (WX p.2):=by
  refine (Finset.sum_bij
    (fun (p:(Finset (Fin M)×Finset (Fin M))×_e (Fin n)) hp =>mkGrid p.1.1 p.1.2
        (_ae.mp (_9.mp (_9.mp hp).1).1).2
        (_ae.mp (_9.mp (_9.mp hp).1).2).2
        p.2)
    ?_ ?_ ?_ ?_).symm
  · intro p hp
    exact _a.mpr ⟨_g _,z2 _ _ _ _ _⟩
  · intro ⟨⟨X₁,Y₁⟩,σ₁⟩ h₁ ⟨⟨X₂,Y₂⟩,σ₂⟩ h₂ heq
    have hX₁:=(_ae.mp (_9.mp (_9.mp h₁).1).1).2;have hY₁:=(_ae.mp (_9.mp (_9.mp h₁).1).2).2;have hX₂:=(_ae.mp (_9.mp (_9.mp h₂).1).1).2;have hY₂:=(_ae.mp (_9.mp (_9.mp h₂).1).2).2
    have w5:X₁=X₂:=by
      ext c
      have h1:c∈X₁↔∃ y:Fin M,mkGrid X₁ Y₁ hX₁ hY₁ σ₁ (c,y)=true:=by
        simp only[mkGrid,decide_eq_true_eq];constructor
        · intro hc
          let i:=(X₁.orderIsoOfFin hX₁).symm ⟨c,hc⟩
          exact ⟨(Y₁.orderIsoOfFin hY₁ (σ₁ i)).1,i,by simp[i],rfl⟩
        · rintro ⟨y,i,rfl,_⟩;exact (X₁.orderIsoOfFin hX₁ i).2
      have h2:c∈X₂↔∃ y:Fin M,mkGrid X₂ Y₂ hX₂ hY₂ σ₂ (c,y)=true:=by
        simp only[mkGrid,decide_eq_true_eq];constructor
        · intro hc
          let i:=(X₂.orderIsoOfFin hX₂).symm ⟨c,hc⟩
          exact ⟨(Y₂.orderIsoOfFin hY₂ (σ₂ i)).1,i,by simp[i],rfl⟩
        · rintro ⟨y,i,rfl,_⟩;exact (X₂.orderIsoOfFin hX₂ i).2
      rw[h1,h2,heq]
    have w4:Y₁=Y₂:=by
      ext c
      have h1:c∈Y₁↔∃ x:Fin M,mkGrid X₁ Y₁ hX₁ hY₁ σ₁ (x,c)=true:=by
        simp only[mkGrid,decide_eq_true_eq];constructor
        · intro hc
          let j:=(Y₁.orderIsoOfFin hY₁).symm ⟨c,hc⟩
          exact ⟨(X₁.orderIsoOfFin hX₁ (σ₁.symm j)).1,σ₁.symm j,rfl,by simp[j]⟩
        · rintro ⟨x,i,_,rfl⟩;exact (Y₁.orderIsoOfFin hY₁ (σ₁ i)).2
      have h2:c∈Y₂↔∃ x:Fin M,mkGrid X₂ Y₂ hX₂ hY₂ σ₂ (x,c)=true:=by
        simp only[mkGrid,decide_eq_true_eq];constructor
        · intro hc
          let j:=(Y₂.orderIsoOfFin hY₂).symm ⟨c,hc⟩
          exact ⟨(X₂.orderIsoOfFin hX₂ (σ₂.symm j)).1,σ₂.symm j,rfl,by simp[j]⟩
        · rintro ⟨x,i,_,rfl⟩;exact (Y₂.orderIsoOfFin hY₂ (σ₂ i)).2
      rw[h1,h2,heq]
    subst w5;subst w4
    have hσ:σ₁=σ₂:=by
      ext i;have z6:=congrFun heq ((X₁.orderIsoOfFin hX₁ i).1,(Y₁.orderIsoOfFin hY₁ (σ₁ i)).1)
      have ht:mkGrid X₁ Y₁ hX₁ hY₁ σ₁ ((X₁.orderIsoOfFin hX₁ i).1,(Y₁.orderIsoOfFin hY₁ (σ₁ i)).1)=true:=by
        simp only[mkGrid,decide_eq_true_eq];exact ⟨i,rfl,rfl⟩
      rw[z6] at ht;simp only[mkGrid,decide_eq_true_eq] at ht;rcases ht with ⟨j,hjx,hjy⟩;have hij:j=i:=(X₁.orderIsoOfFin hX₁).injective (Subtype.ext hjx);subst hij;have:=(Y₁.orderIsoOfFin hY₁).injective (Subtype.ext hjy);exact _J Fin.val this.symm
    rw[hσ]
  · intro g hg
    rcases (_a.mp hg).2 with ⟨hCF,hgn⟩
    let S_c:=_b.filter (fun c:Fin M×Fin M=>g c=true)
    have q1:S_c.card=n:=by
      have q7:_au (fun c:Fin M×Fin M=>(c.1.1,c.2.1)):=fun c₁ c₂ h=>_ax (_K (_C h).1) (_K (_C h).2)
      rw[← hgn];unfold W2;exact (_N _ q7).symm
    let X:=S_c.image _P;let Y:=S_c.image _ar
    have q5:∀ c₁∈S_c,∀ c₂∈S_c,c₁≠c₂->c₁.1≠c₂.1/\c₁.2≠c₂.2:=by
      intro c₁ h1 c₂ h2 hne;have hp1:(c₁.1.1,c₁.2.1)∈W2 g:=_I _ h1;have hp2:(c₂.1.1,c₂.2.1)∈W2 g:=_I _ h2
      have z8:(c₁.1.1,c₁.2.1)≠(c₂.1.1,c₂.2.1):=fun h =>hne (_ax (_K (_C h).1) (_K (_C h).2))
      have h:=hCF _ hp1 _ hp2 z8
      exact ⟨fun hx=>h.1 (_J Fin.val hx),fun hy=>h.2 (_J Fin.val hy)⟩
    have q4:X.card=n:=by
      rw[_bn (fun c₁ h1 c₂ h2 hx=>by
        by_contra hne;exact (q5 c₁ h1 c₂ h2 hne).1 hx),q1]
    have q3:Y.card=n:=by
      rw[_bn (fun c₁ h1 c₂ h2 hy=>by
        by_contra hne;exact (q5 c₁ h1 c₂ h2 hne).2 hy),q1]
    let eX:=X.orderIsoOfFin q4;let eY:=Y.orderIsoOfFin q3
    have w1:∀ i:Fin n,∃ y:Fin M,((eX i).1,y)∈S_c:=by
      intro i;rcases _d.mp (eX i).2 with ⟨⟨cx,cy⟩,hcS,hcx⟩;dsimp only at hcx;rw[← hcx];exact ⟨cy,hcS⟩
    choose yOf hyOf using w1
    have q0:∀ i,yOf i∈Y:=fun i=>_I _ar (hyOf i)
    let σfun:Fin n->Fin n:=fun i=>eY.symm ⟨yOf i,q0 i⟩
    have hσ_inj:_au σfun:=by
      intro i j hij;have z4:yOf i=yOf j:=_J Subtype.val (eY.symm.injective hij)
      have w2:((eX i).1,yOf i)=((eX j).1,yOf j):=by
        by_contra hne;exact (q5 _ (hyOf i) _ (hyOf j) hne).2 z4
      exact eX.injective (Subtype.ext (_C w2).1)
    let σ:_e (Fin n):=Equiv.ofBijective σfun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ_inj,rfl⟩)
    refine ⟨((X,Y),σ),_9.mpr ⟨_9.mpr
      ⟨_ae.mpr ⟨_a3 _,q4⟩,_ae.mpr ⟨_a3 _,q3⟩⟩,_g _⟩,?_⟩
    ext ⟨cx,cy⟩;apply Bool.eq_iff_iff.mpr;simp only[mkGrid,decide_eq_true_eq]
    have hσ_val:∀ i,(eY (σ i)).1=yOf i:=fun i=>by
      change (eY (eY.symm ⟨yOf i,q0 i⟩)).1=yOf i;rw[eY.apply_symm_apply]
    constructor
    · rintro ⟨i,hcx,hcy⟩
      have z9:=hyOf i;rw[hσ_val i] at hcy;rw[← hcx,← hcy];exact (_a.mp z9).2
    · intro hgt
      have hcS:(cx,cy)∈S_c:=_a.mpr ⟨_g _,hgt⟩;have hxX:cx∈X:=_I _P hcS;let i:=eX.symm ⟨cx,hxX⟩
      have q8:(eX i).1=cx:=by dsimp only[i];rw[eX.apply_symm_apply]
      refine ⟨i,q8,?_⟩
      rw[hσ_val i];have h1:(cx,yOf i)∈S_c:=q8 ▸ hyOf i
      by_contra hne
      exact (q5 _ h1 _ hcS (fun h=>hne (_C h).2)).1 rfl
  · intro ⟨⟨X,Y⟩,σ⟩ hp
    exact (hmk_Φ X Y _ _ σ).symm
 calc
  ∑ g∈_b.filter (fun g:Vv M M=>Xt g/\(W2 g).card=n),Vn p g*Φ (W2 g)
    = p^n*(1-p)^(M*M-n) *∑ g∈_b.filter (fun g:Vv M M=>Xt g/\(W2 g).card=n),Φ (W2 g):=by
      rw[_x]
      refine _l rfl fun g hg=>?_
      rw[hgw g (_a.mp hg).2.2]
  _ = p^n*(1-p)^(M*M-n) *((_aZ M n:ℝ)^2*∑ σ:_e (Fin n),Φ (WX σ)):=by
      rw[w3,Finset.sum_product];dsimp only;rw[_T,_cg,_bU,_8,_7,_ai];push_cast;ring
  _ = VE M p n*((∑ σ:_e (Fin n),Φ (WX σ))/(_o n:ℝ)):=by
      unfold VE;rw[_U hnM];field_simp[z3]
lemma Zm (M:ℕ) {p:ℝ} (hp0:0<=p) (hp1:p<=1):
  WH (a:=M) (b:=M) p (fun g=>¬ Xt g)<=(M:ℝ)^3*p^2:=by
 classical
 let q0:=(_b:Finset (Fin M×Fin M×Fin M)).filter (fun t=>t.2.1<t.2.2)
 let q1:=(_b:Finset (Fin M×Fin M×Fin M)).filter (fun t=>t.2.1<t.2.2)
 have q4:∀ g:Vv M M,(if ¬ Xt g then (1:ℝ) else 0) <=(∑ t∈q0,if g (t.2.1,t.1)=true/\g (t.2.2,t.1)=true then (1:ℝ) else 0) +(∑ t∈q1,if g (t.1,t.2.1)=true/\g (t.1,t.2.2)=true then (1:ℝ) else 0):=by
  intro g
  by_cases hcf:Xt g
  · rw[_ac (_cj.mpr hcf)]
    exact _ci (_F fun _ _=>by split_ifs <;> linarith)
      (_F fun _ _=>by split_ifs <;> linarith)
  · rw[_U hcf]
    have q8:∃ p₁∈W2 g,∃ p₂∈W2 g,p₁≠p₂/\(p₁.1=p₂.1\/p₁.2=p₂.2):=by
      unfold Xt WC at hcf;push Not at hcf;rcases hcf with ⟨p₁,hp₁,p₂,hp₂,hne,q8⟩
      by_cases h1:p₁.1=p₂.1
      · exact ⟨p₁,hp₁,p₂,hp₂,hne,Or.inl h1⟩
      · exact ⟨p₁,hp₁,p₂,hp₂,hne,Or.inr (by tauto)⟩
    rcases q8 with ⟨p₁,hp₁,p₂,hp₂,hne,hx | hy⟩
    · rcases _d.mp hp₁ with ⟨⟨x₁,y₁⟩,h1,rfl⟩
      rcases _d.mp hp₂ with ⟨⟨x₂,y₂⟩,h2,rfl⟩;have hx':x₁=x₂:=_K hx;subst hx'
      have z1:y₁≠y₂:=fun h=>hne (by rw[h])
      have hg1:=(_a.mp h1).2;have hg2:=(_a.mp h2).2
      have hcol:(1:ℝ)<=∑ t∈q1,if g (t.1,t.2.1)=true/\g (t.1,t.2.2)=true then (1:ℝ) else 0:=by
        rcases _bj z1 with hlt | hgt
        · calc
           (1:ℝ)=(if g (x₁,y₁)=true/\g (x₁,y₂)=true then 1 else 0):=by simp[hg1,hg2]
           _ <= _:=_ao (f:=fun t:Fin M×Fin M×Fin M =>if g (t.1,t.2.1)=true/\g (t.1,t.2.2)=true then (1:ℝ) else 0)
            (fun _ _=>by split_ifs <;> linarith)
            (_a.mpr ⟨_g (x₁,y₁,y₂),hlt⟩)
        · calc
           (1:ℝ)=(if g (x₁,y₂)=true/\g (x₁,y₁)=true then 1 else 0):=by simp[hg1,hg2]
           _ <= _:=_ao (f:=fun t:Fin M×Fin M×Fin M =>if g (t.1,t.2.1)=true/\g (t.1,t.2.2)=true then (1:ℝ) else 0)
            (fun _ _=>by split_ifs <;> linarith)
            (_a.mpr ⟨_g (x₁,y₂,y₁),hgt⟩)
      have q9:0<=∑ t∈q0,if g (t.2.1,t.1)=true/\g (t.2.2,t.1)=true then (1:ℝ) else 0:=_F fun _ _=>by split_ifs <;> linarith
      linarith
    · rcases _d.mp hp₁ with ⟨⟨x₁,y₁⟩,h1,rfl⟩
      rcases _d.mp hp₂ with ⟨⟨x₂,y₂⟩,h2,rfl⟩;have hy':y₁=y₂:=_K hy;subst hy'
      have z2:x₁≠x₂:=fun h=>hne (by rw[h])
      have hg1:=(_a.mp h1).2;have hg2:=(_a.mp h2).2
      have hrow:(1:ℝ)<=∑ t∈q0,if g (t.2.1,t.1)=true/\g (t.2.2,t.1)=true then (1:ℝ) else 0:=by
        rcases _bj z2 with hlt | hgt
        · calc
           (1:ℝ)=(if g (x₁,y₁)=true/\g (x₂,y₁)=true then 1 else 0):=by simp[hg1,hg2]
           _ <= _:=_ao (f:=fun t:Fin M×Fin M×Fin M =>if g (t.2.1,t.1)=true/\g (t.2.2,t.1)=true then (1:ℝ) else 0)
            (fun _ _=>by split_ifs <;> linarith)
            (_a.mpr ⟨_g (y₁,x₁,x₂),hlt⟩)
        · calc
           (1:ℝ)=(if g (x₂,y₁)=true/\g (x₁,y₁)=true then 1 else 0):=by simp[hg1,hg2]
           _ <= _:=_ao (f:=fun t:Fin M×Fin M×Fin M =>if g (t.2.1,t.1)=true/\g (t.2.2,t.1)=true then (1:ℝ) else 0)
            (fun _ _=>by split_ifs <;> linarith)
            (_a.mpr ⟨_g (y₁,x₂,x₁),hgt⟩)
      have z0:0<=∑ t∈q1,if g (t.1,t.2.1)=true/\g (t.1,t.2.2)=true then (1:ℝ) else 0:=_F fun _ _=>by split_ifs <;> linarith
      linarith
 have q2:∀ c₁ c₂:Fin M×Fin M,c₁≠c₂ ->W1 p (fun g=>if g c₁=true/\g c₂=true then (1:ℝ) else 0)=p^2:=by
  intro c₁ c₂ hne
  have z3:(fun g:Vv M M=>if g c₁=true/\g c₂=true then (1:ℝ) else 0) =fun g=>(if g c₁=true then (1:ℝ) else 0)*(if g c₂=true then (1:ℝ) else 0):=by
    ext g;by_cases h1:g c₁=true <;> by_cases h2:g c₂=true <;> simp[h1,h2]
  rw[z3,Z2 {c₁} p _ _
    (fun g₁ g₂ h=>by rw[h c₁ (Finset.mem_singleton_self c₁)])
    (fun g₁ g₂ h=>by rw[h c₂ (by simp[hne.symm])])]
  have h1:W1 p (fun g=>if g c₁=true then (1:ℝ) else 0)=p:=Yk p c₁
  have h2:W1 p (fun g=>if g c₂=true then (1:ℝ) else 0)=p:=Yk p c₂
  rw[h1,h2,sq]
 have q3:2*q0.card<=M^3:=by
  have q6:Disjoint q0 ((_b:Finset (Fin M×Fin M×Fin M)).filter (fun t=>t.2.2<t.2.1)):=by
    rw[Finset.disjoint_filter];intro t _ h1 h2;exact _bB h1 h2
  have q5:((_b:Finset (Fin M×Fin M×Fin M)).filter (fun t=>t.2.2<t.2.1)).card =q0.card:=by
    refine Finset.card_bij (fun t _=>(t.1,t.2.2,t.2.1))
      (fun t ht=>_a.mpr ⟨_g _,(_a.mp ht).2⟩)
      (fun t₁ _ t₂ _ h=>by
        rcases t₁ with ⟨a₁,b₁,c₁⟩;rcases t₂ with ⟨a₂,b₂,c₂⟩;simp_all)
      (fun t ht=>⟨(t.1,t.2.2,t.2.1),_a.mpr ⟨_g _,(_a.mp ht).2⟩,rfl⟩)
  calc
    2*q0.card=q0.card +((_b:Finset (Fin M×Fin M×Fin M)).filter (fun t=>t.2.2<t.2.1)).card:=by omega
    _ = (q0∪(_b:Finset (Fin M×Fin M×Fin M)).filter (fun t=>t.2.2<t.2.1)).card:=(_a0 q6).symm
    _ <= (_b:Finset (Fin M×Fin M×Fin M)).card:=Finset.card_le_univ _
    _ = M^3:=by simp[pow_succ,_bm]
 calc
  WH p (fun g=>¬ Xt g)
    <= W1 p (fun g =>(∑ t∈q0,if g (t.2.1,t.1)=true/\g (t.2.2,t.1)=true then (1:ℝ) else 0) +(∑ t∈q1,if g (t.1,t.2.1)=true/\g (t.1,t.2.2)=true then (1:ℝ) else 0)):=by
      unfold WH
      refine XC hp0 hp1 fun g=>?_
      have hg:=q4 g
      by_cases hcf:Xt g <;> simpa[hcf] using hg
  _ = (∑ t∈q0,p^2)+(∑ t∈q1,p^2):=by
      rw[XV,Z1,Z1];congr 1
      · refine _l rfl fun t ht=>q2 _ _ fun h =>_a9 (_a.mp ht).2 (_C h).1
      · refine _l rfl fun t ht=>q2 _ _ fun h =>_a9 (_a.mp ht).2 (_C h).2
  _ = ((2*q0.card:ℕ):ℝ)*p^2:=by
      simp only[_T,_ai,_a5,Nat.cast_ofNat];change (q0.card:ℝ)*p^2+(q0.card:ℝ)*p^2=_;ring
  _ <= (M:ℝ)^3*p^2:=by
      have q7:((2*q0.card:ℕ):ℝ)<=(M:ℝ)^3:=by exact_mod_cast q3
      exact _w q7 (_as p)
lemma Zd (M:ℕ) {p:ℝ} (hp0:0<=p) (hp1:p<=1):
  W1 (a:=M) (b:=M) p (fun g=>if ¬ Xt g then ((W2 g).card:ℝ) else 0) <=(M:ℝ)^3*p^2*(2+(M:ℝ)^2*p):=by
 classical
 let q0:=(_b:Finset (Fin M×Fin M×Fin M)).filter (fun t=>t.2.1<t.2.2)
 let q1:=(_b:Finset (Fin M×Fin M×Fin M)).filter (fun t=>t.2.1<t.2.2)
 have q4:∀ g:Vv M M,((W2 g).card:ℝ) =∑ c:Fin M×Fin M,if g c=true then (1:ℝ) else 0:=by
  intro g
  have z8:_au (fun c:Fin M×Fin M=>(c.1.1,c.2.1)):=fun c₁ c₂ h=>_ax (_K (_C h).1) (_K (_C h).2)
  unfold W2;rw[_N _ z8,← _aD]
 have q2:∀ c₁ c₂:Fin M×Fin M,c₁≠c₂ ->W1 p (fun g=>if g c₁=true/\g c₂=true then ((W2 g).card:ℝ) else 0) <=p^2*(2+(M:ℝ)^2*p):=by
  intro c₁ c₂ hne
  have q7:∀ g:Vv M M,(if g c₁=true/\g c₂=true then ((W2 g).card:ℝ) else 0) <=(if g c₁=true/\g c₂=true then (1:ℝ) else 0) *(2+∑ c∈_b.filter (fun c=>c≠c₁/\c≠c₂),if g c=true then (1:ℝ) else 0):=by
   intro g
   by_cases h12:g c₁=true/\g c₂=true
   · rw[_U h12,_U h12,_aV,q4 g]
     have q5:∑ c:Fin M×Fin M,(if g c=true then (1:ℝ) else 0) =(∑ c∈({c₁,c₂}:Finset _),if g c=true then (1:ℝ) else 0) +(∑ c∈_b.filter (fun c=>c≠c₁/\c≠c₂),if g c=true then (1:ℝ) else 0):=by
       rw[← Finset.sum_union]
       · congr 1;ext c;simp;tauto
       · rw[_ay];intro c hc;simp only[_aa,_O] at hc
         simp only[_a,_g,true_and,not_and];rcases hc with rfl | rfl <;> tauto
     rw[q5,Finset.sum_pair hne,_U h12.1,_U h12.2];linarith
   · simp[h12]
  calc
   W1 p (fun g=>if g c₁=true/\g c₂=true then ((W2 g).card:ℝ) else 0)
     <= W1 p (fun g=>(if g c₁=true/\g c₂=true then (1:ℝ) else 0) *(2+∑ c∈_b.filter (fun c=>c≠c₁/\c≠c₂),if g c=true then (1:ℝ) else 0)):=XC hp0 hp1 q7
   _ = W1 p (fun g=>if g c₁=true/\g c₂=true then (1:ℝ) else 0) *W1 p (fun g=>2+∑ c∈_b.filter (fun c=>c≠c₁/\c≠c₂),if g c=true then (1:ℝ) else 0):=by
       refine Z2 ({c₁,c₂}:Finset _) p _ _ ?_ ?_
       · intro g₁ g₂ h
         rw[h c₁ (Finset.mem_insert_self _ _),h c₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
       · intro g₁ g₂ h
         congr 1;refine _l rfl fun c hc=>?_
         have z2:c∉({c₁,c₂}:Finset _):=by
           have:=(_a.mp hc).2;simp[this.1,this.2]
         rw[h c z2]
   _ = p^2*(2+((_b.filter (fun c:Fin M×Fin M=>c≠c₁/\c≠c₂)).card:ℝ)*p):=by
       have hp2:W1 p (fun g=>if g c₁=true/\g c₂=true then (1:ℝ) else 0)=p^2:=by
         have z7:(fun g:Vv M M=>if g c₁=true/\g c₂=true then (1:ℝ) else 0) =fun g=>(if g c₁=true then (1:ℝ) else 0)*(if g c₂=true then (1:ℝ) else 0):=by
           ext g;by_cases h1:g c₁=true <;> by_cases h2:g c₂=true <;> simp[h1,h2]
         rw[z7,Z2 {c₁} p _ _
           (fun g₁ g₂ h=>by rw[h c₁ (Finset.mem_singleton_self c₁)])
           (fun g₁ g₂ h=>by rw[h c₂ (by simp[hne.symm])])]
         rw[Yk,Yk,sq]
       rw[hp2,XV,Xf,Z1];congr 1;congr 1;simp_rw[Yk,_T,_ai]
   _ <= p^2*(2+(M:ℝ)^2*p):=by
       have hle:(_b.filter (fun c:Fin M×Fin M=>c≠c₁/\c≠c₂)).card<=M*M:=by
         calc
           _ <= (_b:Finset (Fin M×Fin M)).card:=_aP _ _
           _ = M*M:=by simp
       have q6:((_b.filter (fun c:Fin M×Fin M=>c≠c₁/\c≠c₂)).card:ℝ)<=(M:ℝ)*M:=by
         exact_mod_cast hle
       have hsq:(M:ℝ)*M=(M:ℝ)^2:=(sq (M:ℝ)).symm;rw[hsq] at q6
       gcongr
 have q8:∀ g:Vv M M,(if ¬ Xt g then ((W2 g).card:ℝ) else 0) <=(∑ t∈q0,if g (t.2.1,t.1)=true/\g (t.2.2,t.1)=true then ((W2 g).card:ℝ) else 0) +(∑ t∈q1,if g (t.1,t.2.1)=true/\g (t.1,t.2.2)=true then ((W2 g).card:ℝ) else 0):=by
  intro g;have hnn:(0:ℝ)<=((W2 g).card:ℝ):=_B _
  have h1:(if ¬ Xt g then (1:ℝ) else 0) <=(∑ t∈q0,if g (t.2.1,t.1)=true/\g (t.2.2,t.1)=true then (1:ℝ) else 0) +(∑ t∈q1,if g (t.1,t.2.1)=true/\g (t.1,t.2.2)=true then (1:ℝ) else 0):=by
   by_cases hcf:Xt g
   · rw[_ac (_cj.mpr hcf)]
     exact _ci (_F fun _ _=>by split_ifs <;> linarith)
       (_F fun _ _=>by split_ifs <;> linarith)
   · rw[_U hcf]
     unfold Xt WC at hcf;push Not at hcf;rcases hcf with ⟨p₁,hp₁,p₂,hp₂,hne,hbad⟩;rcases _d.mp hp₁ with ⟨⟨x₁,y₁⟩,h1,rfl⟩;rcases _d.mp hp₂ with ⟨⟨x₂,y₂⟩,h2,rfl⟩;have hg1:=(_a.mp h1).2;have hg2:=(_a.mp h2).2
     by_cases hx:x₁.1=x₂.1
     · have hx':x₁=x₂:=_K hx;subst hx'
       have z5:y₁≠y₂:=fun h=>hne (by rw[h])
       have hcol:(1:ℝ)<=∑ t∈q1,if g (t.1,t.2.1)=true/\g (t.1,t.2.2)=true then (1:ℝ) else 0:=by
         rcases _bj z5 with hlt | hgt
         · calc
            (1:ℝ)=(if g (x₁,y₁)=true/\g (x₁,y₂)=true then 1 else 0):=by simp[hg1,hg2]
            _ <= _:=_ao (f:=fun t:Fin M×Fin M×Fin M =>if g (t.1,t.2.1)=true/\g (t.1,t.2.2)=true then (1:ℝ) else 0)
             (fun _ _=>by split_ifs <;> linarith)
             (_a.mpr ⟨_g (x₁,y₁,y₂),hlt⟩)
         · calc
            (1:ℝ)=(if g (x₁,y₂)=true/\g (x₁,y₁)=true then 1 else 0):=by simp[hg1,hg2]
            _ <= _:=_ao (f:=fun t:Fin M×Fin M×Fin M =>if g (t.1,t.2.1)=true/\g (t.1,t.2.2)=true then (1:ℝ) else 0)
             (fun _ _=>by split_ifs <;> linarith)
             (_a.mpr ⟨_g (x₁,y₂,y₁),hgt⟩)
       have z3:0<=∑ t∈q0,if g (t.2.1,t.1)=true/\g (t.2.2,t.1)=true then (1:ℝ) else 0:=_F fun _ _=>by split_ifs <;> linarith
       linarith
     · have hy:y₁.1=y₂.1:=by tauto
       have hy':y₁=y₂:=_K hy;subst hy'
       have z6:x₁≠x₂:=fun h=>hx (_J Fin.val h)
       have hrow:(1:ℝ)<=∑ t∈q0,if g (t.2.1,t.1)=true/\g (t.2.2,t.1)=true then (1:ℝ) else 0:=by
         rcases _bj z6 with hlt | hgt
         · calc
            (1:ℝ)=(if g (x₁,y₁)=true/\g (x₂,y₁)=true then 1 else 0):=by simp[hg1,hg2]
            _ <= _:=_ao (f:=fun t:Fin M×Fin M×Fin M =>if g (t.2.1,t.1)=true/\g (t.2.2,t.1)=true then (1:ℝ) else 0)
             (fun _ _=>by split_ifs <;> linarith)
             (_a.mpr ⟨_g (y₁,x₁,x₂),hlt⟩)
         · calc
            (1:ℝ)=(if g (x₂,y₁)=true/\g (x₁,y₁)=true then 1 else 0):=by simp[hg1,hg2]
            _ <= _:=_ao (f:=fun t:Fin M×Fin M×Fin M =>if g (t.2.1,t.1)=true/\g (t.2.2,t.1)=true then (1:ℝ) else 0)
             (fun _ _=>by split_ifs <;> linarith)
             (_a.mpr ⟨_g (y₁,x₂,x₁),hgt⟩)
       have z4:0<=∑ t∈q1,if g (t.1,t.2.1)=true/\g (t.1,t.2.2)=true then (1:ℝ) else 0:=_F fun _ _=>by split_ifs <;> linarith
       linarith
  have z0:=_w h1 hnn;simp only[ite_mul,_cb,_aV,add_mul,_an] at z0;exact z0
 have q3:2*q0.card<=M^3:=by
  have z1:Disjoint q0 ((_b:Finset (Fin M×Fin M×Fin M)).filter (fun t=>t.2.2<t.2.1)):=by
   rw[Finset.disjoint_filter];intro t _ h1 h2;exact _bB h1 h2
  have q9:((_b:Finset (Fin M×Fin M×Fin M)).filter (fun t=>t.2.2<t.2.1)).card =q0.card:=by
   refine Finset.card_bij (fun t _=>(t.1,t.2.2,t.2.1))
     (fun t ht=>_a.mpr ⟨_g _,(_a.mp ht).2⟩)
     (fun t₁ _ t₂ _ h=>by rcases t₁ with ⟨a₁,b₁,c₁⟩;rcases t₂ with ⟨a₂,b₂,c₂⟩;simp_all)
     (fun t ht=>⟨(t.1,t.2.2,t.2.1),_a.mpr ⟨_g _,(_a.mp ht).2⟩,rfl⟩)
  calc
   2*q0.card=q0.card +((_b:Finset (Fin M×Fin M×Fin M)).filter (fun t=>t.2.2<t.2.1)).card:=by omega
   _ = (q0∪(_b:Finset (Fin M×Fin M×Fin M)).filter (fun t=>t.2.2<t.2.1)).card:=(_a0 z1).symm
   _ <= (_b:Finset (Fin M×Fin M×Fin M)).card:=Finset.card_le_univ _
   _ = M^3:=by simp[pow_succ,_bm]
 calc
  W1 p (fun g=>if ¬ Xt g then ((W2 g).card:ℝ) else 0)
   <= (∑ t∈q0,W1 p (fun g =>if g (t.2.1,t.1)=true/\g (t.2.2,t.1)=true then ((W2 g).card:ℝ) else 0)) +(∑ t∈q1,W1 p (fun g =>if g (t.1,t.2.1)=true/\g (t.1,t.2.2)=true then ((W2 g).card:ℝ) else 0)):=by
     rw[← Z1,← Z1,← XV];exact XC hp0 hp1 q8
  _ <= (∑ _t∈q0,p^2*(2+(M:ℝ)^2*p)) +(∑ _t∈q1,p^2*(2+(M:ℝ)^2*p)):=add_le_add
       (_y fun t ht=>q2 _ _ fun h =>_a9 (_a.mp ht).2 (_C h).1)
       (_y fun t ht=>q2 _ _ fun h =>_a9 (_a.mp ht).2 (_C h).2)
  _ = ((2*q0.card:ℕ):ℝ)*(p^2*(2+(M:ℝ)^2*p)):=by
     simp only[_T,_ai,_a5,Nat.cast_ofNat];change (q0.card:ℝ)*_+(q0.card:ℝ)*_=_;ring
  _ <= (M:ℝ)^3*p^2*(2+(M:ℝ)^2*p):=by
     have q6:((2*q0.card:ℕ):ℝ)<=(M:ℝ)^3:=by exact_mod_cast q3
     have hnn:0<=p^2*(2+(M:ℝ)^2*p):=by positivity
     nlinarith
lemma Zs {N:ℕ->ℕ} {u:ℕ->ℝ} {lam:ℝ}
  (hN:Tendsto (fun k=>(N k:ℝ)) atTop atTop)
  (hNu:Tendsto (fun k=>(N k:ℝ)*u k) atTop (𝓝 lam)):
  Tendsto (fun k=>(1-u k)^(N k)) atTop (𝓝 (_f (-lam))):=by
 have hu0:Tendsto u atTop (𝓝 0):=by
  have q7:Tendsto (fun k=>((N k:ℝ))⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hN
  have q4:=q7.mul hNu;rw[_cb] at q4
  refine q4.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with k hk
  field_simp[_D hk]
 have q0:HasDerivAt (fun x:ℝ=>_s (1-x)) (-1) 0:=by
  have h1:HasDerivAt (fun x:ℝ=>1-x) (-1) 0:=(hasDerivAt_id (0:ℝ)).const_sub (1:ℝ)
  have h2:=h1.log (by norm_num:(1:ℝ)-0≠0)
  simpa using h2
 have q1:Tendsto (fun k=>(N k:ℝ)*_s (1-u k)) atTop (𝓝 (-lam)):=by
  have q3:Tendsto (fun x:ℝ=>if x=0 then (-1:ℝ) else _s (1-x)/x) (𝓝 0) (𝓝 (-1)):=by
    have q5:=q0.tendsto_slope_zero;rw[Metric.tendsto_nhdsWithin_nhds] at q5;rw[Metric.tendsto_nhds_nhds];intro ε hε;rcases q5 ε hε with ⟨δ,hδ,h⟩
    refine ⟨δ,hδ,fun x hx=>?_⟩
    by_cases hx0:x=0
    · simp[hx0,hε]
    · simp only[_ac hx0]
      have h':=h hx0 hx;simpa[smul_eq_mul,div_eq_inv_mul] using h'
  have q2:=hNu.mul (q3.comp hu0);rw[mul_neg_one] at q2
  refine q2.congr' ?_
  filter_upwards with k
  by_cases huk:u k=0
  · simp[huk]
  · simp only[Function.comp_apply,_ac huk]
    field_simp[huk]
 have q8:=Real.continuous_exp.continuousAt.tendsto.comp q1
 refine q8.congr' ?_
 filter_upwards [hu0.eventually (Metric.ball_mem_nhds 0 (by norm_num:(0:ℝ)<1/2))] with k hk
 have q6:0<1-u k:=by
  rw[Real.dist_eq,sub_zero,abs_lt] at hk;linarith
 simp only[Function.comp_apply,_W,_bt q6]
theorem Zb {M:ℕ->ℕ} {p:ℕ->ℝ} {lam:ℝ}
  (hlam:0<=lam)
  (hM:Tendsto (fun k=>(M k:ℝ)) atTop atTop)
  (hp0:∀ᶠ k in atTop,0<=p k)
  (hp1:∀ᶠ k in atTop,p k<1)
  (hMp:Tendsto (fun k=>(M k:ℝ)^2*p k) atTop (𝓝 lam))
  (Φ:Finset (ℕ×ℕ)->ℝ) (hΦ:WG Φ)
  {C:ℝ} (hC:0<=C) (hΦ_lin:∀ P,|Φ P|<=C*((P.card:ℝ)+1)):
  Tendsto (fun k=>W1 (a:=M k) (b:=M k) (p k)
      (fun g=>if Xt g then Φ (W2 g) else 0))
    atTop (𝓝 (W3 lam (fun n=>(∑ σ:_e (Fin n),Φ (WX σ))/(_o n:ℝ)))):=by
 let φ:ℕ->ℝ:=fun n=>(∑ σ:_e (Fin n),Φ (WX σ))/(_o n:ℝ)
 have hφ_lin:∀ n,|φ n|<=C*((n:ℝ)+1):=by
  intro n;have w4:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);unfold φ;rw[abs_div,abs_of_pos w4,_aj w4]
  calc
    |∑ σ:_e (Fin n),Φ (WX σ)|
      <= ∑ σ:_e (Fin n),|Φ (WX σ)|:=Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ _σ:_e (Fin n),C*((n:ℝ)+1):=_y fun σ _=>by
        have:=hΦ_lin (WX σ);rw[Xx] at this;exact this
    _ = C*((n:ℝ)+1)*(_o n:ℝ):=by simp[_aJ,_bP]
 have q5:∀ k,W1 (a:=M k) (b:=M k) (p k)
      (fun g=>if Xt g then Φ (W2 g) else 0) =
    ∑' n:ℕ,VE (M k) (p k) n*φ n:=by
  intro k;rw[Xj (M k) (p k) Φ hΦ];symm
  refine tsum_eq_sum fun n hn=>?_
  have hgt:¬ n<=M k:=by simp only[_A] at hn;omega
  simp[VE,hgt]
 simp_rw[q5]
 have hpt:∀ n:ℕ,Tendsto (fun k=>VE (M k) (p k) n*φ n) atTop (𝓝 (Vo lam n*φ n)):=by
  intro n
  refine Tendsto.mul_const (φ n) ?_
  have w5:∀ m:ℕ,n<=m ->((_aZ m n:ℝ)*(_o n:ℝ))=∏ j∈_n n,((m:ℝ)-(j:ℝ)):=by
    intro m hnm;have z7:_aZ m n*_o n=Nat.descFactorial m n:=(_bP _ _).trans (Nat.descFactorial_eq_factorial_mul_choose m n).symm
    have w6:((_aZ m n:ℝ)*(_o n:ℝ))=(Nat.descFactorial m n:ℝ):=by
      exact_mod_cast z7
    rw[w6,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    refine _af rfl fun j hj=>?_
    have hjm:j<=m:=_ak (_p (_A.mp hj)) hnm;rw[_bw hjm]
  have q4:Tendsto (fun k=>∏ j∈_n n,(1-(j:ℝ)/(M k:ℝ))) atTop (𝓝 1):=by
    have h1:(1:ℝ)=∏ _j∈_n n,(1:ℝ):=by simp
    rw[h1]
    refine tendsto_finsetProd _ fun j _=>?_
    have hj0:Tendsto (fun k=>(j:ℝ)/(M k:ℝ)) atTop (𝓝 0):=by
      simpa[div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hM).const_mul (j:ℝ)
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hj0
  have z0:Tendsto (fun k=>(1-p k)^(M k*M k)) atTop (𝓝 (_f (-lam))):=by
    refine Zs (N:=fun k=>M k*M k) (u:=p) ?_ ?_
    · have hsq:Tendsto (fun k=>(M k:ℝ)*(M k:ℝ)) atTop atTop:=Filter.Tendsto.atTop_mul_atTop₀ hM hM
      simpa[_a5] using hsq
    · simpa[_a5,sq] using hMp
  have z6:Tendsto p atTop (𝓝 0):=by
    have hM2:Tendsto (fun k=>((M k:ℝ)^2)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (by simpa[sq] using Filter.Tendsto.atTop_mul_atTop₀ hM hM)
    have w3:=hM2.mul hMp;rw[_cb] at w3
    refine w3.congr' ?_
    filter_upwards [hM.eventually_gt_atTop 0] with k hk
    field_simp[_D hk]
  have q2:Tendsto (fun k=>((1-p k)^n)⁻¹) atTop (𝓝 1):=by
    have h1:Tendsto (fun k=>(1-p k)^n) atTop (𝓝 1):=by
      simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub z6).pow n
    simpa using h1.inv₀ one_ne_zero
  have q9:Tendsto (fun k=>((M k:ℝ)^2*p k)^n/(_o n:ℝ))
      atTop (𝓝 (lam^n/(_o n:ℝ))):=
    (hMp.pow n).div_const _
  have w2:=(((q4.pow 2).mul q9).mul z0).mul q2
  have z2:1^2*(lam^n/(_o n:ℝ))*_f (-lam)*1=Vo lam n:=by
    unfold Vo;ring
  rw[z2] at w2
  refine w2.congr' ?_
  filter_upwards [hM.eventually_ge_atTop (max (n:ℝ) 1),hp1] with k hkM hpk1
  have z8:n<=M k:=by
    have:(n:ℝ)<=(M k:ℝ):=_ak (le_max_left _ _) hkM;exact_mod_cast this
  have z1:(0:ℝ)<(M k:ℝ):=_E zero_lt_one (_ak (le_max_right _ _) hkM)
  have v1:0<1-p k:=by linarith
  have q8:n<=M k*M k:=_ak z8 (Nat.le_mul_self (M k));unfold VE;rw[_U z8]
  have hch:(_aZ (M k) n:ℝ) =((M k:ℝ)^n/(_o n:ℝ))*∏ j∈_n n,(1-(j:ℝ)/(M k:ℝ)):=by
    have q0:(_o n:ℝ)≠0:=_aR.mpr (_bo n);have hd:=w5 (M k) z8
    have q6:∏ j∈_n n,((M k:ℝ)-(j:ℝ)) =(M k:ℝ)^n*∏ j∈_n n,(1-(j:ℝ)/(M k:ℝ)):=by
      calc
       ∏ j∈_n n,((M k:ℝ)-(j:ℝ))
        = ∏ j∈_n n,((M k:ℝ)*(1-(j:ℝ)/(M k:ℝ))):=_af rfl fun j _=>by field_simp[_D z1]
       _ = (M k:ℝ)^n*∏ j∈_n n,(1-(j:ℝ)/(M k:ℝ)):=by
         rw[Finset.prod_mul_distrib,_az,_ab]
    rw[q6] at hd;field_simp[q0] at hd ⊢;linarith
  have q7:(1-p k)^(M k*M k-n)=(1-p k)^(M k*M k)*((1-p k)^n)⁻¹:=by
    have h1:(1-p k)^(M k*M k)=(1-p k)^(M k*M k-n)*(1-p k)^n:=by
      rw[← pow_add,_bN q8]
    rw[h1,mul_inv_cancel_right₀ (pow_ne_zero n (_D v1))]
  rw[hch,q7];have q0:(_o n:ℝ)≠0:=_aR.mpr (_bo n);rw[mul_pow,pow_mul,mul_pow,div_pow];field_simp[q0,_D z1];ring
 let L:=lam+1
 have hL:0<=L:=by linarith
 let z5:ℕ->ℝ:=fun n=>(L^n/(_o n:ℝ))*(C*((n:ℝ)+1))
 have q3:Summable z5:=by
  have h1:=Zc hL hC (φ:=fun n=>C*((n:ℝ)+1))
    (fun n=>by rw[_at (by positivity)])
  have h2:=h1.mul_left (_f L)
  refine h2.congr fun n=>?_
  unfold Vo z5
  have w8:_f L*_f (-L)=1:=by
    rw[← _am,add_neg_cancel,_a2]
  calc
    _f L*(_f (-L)*L^n/↑n.factorial*(C*(↑n+1)))
      = (_f L*_f (-L))*(L^n/↑n.factorial*(C*(↑n+1))):=by ring
    _ = L^n/↑n.factorial*(C*(↑n+1)):=by rw[w8,_aV]
 refine tendsto_tsum_of_dominated_convergence q3 hpt ?_
 filter_upwards [hp0,hp1,hMp.eventually (ge_mem_nhds (show lam<lam+1 by linarith))] with k hpk0 hpk1 hMpL
 intro n;rw[_bI,abs_mul]
 have w0:0<=VE (M k) (p k) n:=by
  unfold VE;split_ifs
  · have:0<=1-p k:=by linarith
    positivity
  · exact _X
 rw[_at w0]
 have w1:VE (M k) (p k) n<=L^n/(_o n:ℝ):=by
  unfold VE
  split_ifs with hnM
  · have z9:(_aZ (M k) n:ℝ)*(_o n:ℝ)<=(M k:ℝ)^n:=by
      have z7:_aZ (M k) n*_o n<=(M k)^n:=by
       rw[_bP,← Nat.descFactorial_eq_factorial_mul_choose];exact Nat.descFactorial_le_pow (M k) n
      exact_mod_cast z7
    have q1:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);have z3:(_aZ (M k) n:ℝ)<=(M k:ℝ)^n/(_o n:ℝ):=(_aq q1).mpr z9
    have z4:(1-p k)^(M k*M k-n)<=1:=pow_le_one₀ (by linarith) (by linarith)
    have w7:(_aZ (M k) n:ℝ)^2<=((M k:ℝ)^n/(_o n:ℝ))^2:=_ad (_B _) z3 2;have w9:0<=(M k:ℝ)^2*p k:=_Q (_as _) hpk0
    calc
      (_aZ (M k) n:ℝ)^2*(_o n:ℝ)*p k^n*(1-p k)^(M k*M k-n)
       <= ((M k:ℝ)^n/(_o n:ℝ))^2*(_o n:ℝ)*p k^n*1:=by
        have hA:(_aZ (M k) n:ℝ)^2*(_o n:ℝ)*p k^n <=((M k:ℝ)^n/(_o n:ℝ))^2*(_o n:ℝ)*p k^n:=by
         gcongr
        exact _aN hA z4 (by positivity) (by positivity)
      _ = ((M k:ℝ)^2*p k)^n/(_o n:ℝ):=by
        rw[div_pow,mul_pow,← pow_mul,← pow_mul,_bP n 2];field_simp[_D q1]
      _ <= L^n/(_o n:ℝ):=by
        have v0:(M k:ℝ)^2*p k<=L:=hMpL
        gcongr
  · positivity
 exact _aN w1 (hφ_lin n) (abs_nonneg _) (by positivity)
theorem Zh {M:ℕ->ℕ} {p:ℕ->ℝ} {lam:ℝ}
  (hlam:0<=lam)
  (hM:Tendsto (fun k=>(M k:ℝ)) atTop atTop)
  (hp0:∀ᶠ k in atTop,0<=p k)
  (hp1:∀ᶠ k in atTop,p k<1)
  (hMp:Tendsto (fun k=>(M k:ℝ)^2*p k) atTop (𝓝 lam))
  (Φ:Finset (ℕ×ℕ)->ℝ) (hΦ:WG Φ)
  {C:ℝ} (hC:0<=C) (hΦ_lin:∀ P,|Φ P|<=C*((P.card:ℝ)+1)):
  Tendsto (fun k=>W1 (a:=M k) (b:=M k) (p k) (fun g=>Φ (W2 g)))
   atTop (𝓝 (W3 lam (fun n=>(∑ σ:_e (Fin n),Φ (WX σ))/(_o n:ℝ)))):=by
 have hcf:=Zb hlam hM hp0 hp1 hMp Φ hΦ hC hΦ_lin
 have q4:Tendsto (fun k =>W1 (a:=M k) (b:=M k) (p k) (fun g=>if ¬ Xt g then Φ (W2 g) else 0))
   atTop (𝓝 0):=by
  have q1:Tendsto (fun k =>C*((M k:ℝ)^3*p k^2*(2+(M k:ℝ)^2*p k)+(M k:ℝ)^3*p k^2))
    atTop (𝓝 0):=by
   have q0:Tendsto (fun k=>(M k:ℝ)^3*p k^2) atTop (𝓝 0):=by
    have h1:Tendsto (fun k=>((M k:ℝ)^2*p k)^2*((M k:ℝ))⁻¹) atTop (𝓝 (lam^2*0)):=(hMp.pow 2).mul (tendsto_inv_atTop_zero.comp hM)
    rw[_bs] at h1
    refine h1.congr' ?_
    filter_upwards [hM.eventually_gt_atTop 0] with k hk
    field_simp[_D hk]
   have q3:=((q0.mul ((tendsto_const_nhds (x:=(2:ℝ))).add hMp)).add q0).const_mul C;simpa using q3
  refine squeeze_zero_norm' ?_ q1
  filter_upwards [hp0,hp1] with k hpk0 hpk1
  rw[_bI]
  calc
   |W1 (a:=M k) (b:=M k) (p k) (fun g=>if ¬ Xt g then Φ (W2 g) else 0)|
    <= W1 (a:=M k) (b:=M k) (p k) (fun g=>if ¬ Xt g then |Φ (W2 g)| else 0):=by
     unfold W1
     calc
       |∑ g,Vn (p k) g*(if ¬ Xt g then Φ (W2 g) else 0)|
        <= ∑ g,|Vn (p k) g*(if ¬ Xt g then Φ (W2 g) else 0)|:=Finset.abs_sum_le_sum_abs _ _
       _ = ∑ g,Vn (p k) g*(if ¬ Xt g then |Φ (W2 g)| else 0):=by
          refine _l rfl fun g _=>?_
          rw[abs_mul,_at (XB hpk0 (_p hpk1) g)]
          split_ifs <;> simp
   _ <= W1 (a:=M k) (b:=M k) (p k) (fun g =>C*((if ¬ Xt g then ((W2 g).card:ℝ) else 0) +(if ¬ Xt g then (1:ℝ) else 0))):=by
     refine XC hpk0 (_p hpk1) fun g=>?_
     by_cases hcf:Xt g
     · simp[hcf]
     · simp only[_U hcf];exact hΦ_lin (W2 g)
   _ = C*(W1 (a:=M k) (b:=M k) (p k) (fun g=>if ¬ Xt g then ((W2 g).card:ℝ) else 0) +WH (a:=M k) (b:=M k) (p k) (fun g=>¬ Xt g)):=by
     rw[Yx,XV]
     congr 2;unfold WH;congr 1;ext g;by_cases h:Xt g <;> simp[h]
   _ <= C*((M k:ℝ)^3*p k^2*(2+(M k:ℝ)^2*p k)+(M k:ℝ)^3*p k^2):=by
     refine _h (add_le_add
       (Zd (M k) hpk0 (_p hpk1))
       (Zm (M k) hpk0 (_p hpk1))) hC
 have q2:=hcf.add q4;rw[_bY] at q2
 refine q2.congr fun k=>?_
 rw[← XV]
 congr 1;ext g;by_cases h:Xt g <;> simp[h]
theorem YJ
  (hburke:∀ (M:ℕ) (p:ℝ),0<=p->p<=1 ->W1 (a:=M) (b:=M) p (fun g=>(VA (W2 g):ℝ))<=2*(M:ℝ)*_m p)
  {T:ℝ} (hT:0<=T):Vx T<=2*T:=by
 let M:ℕ->ℕ:=fun k=>k+_al T+1
 let p:ℕ->ℝ:=fun k=>T^2/(M k:ℝ)^2
 have hM:Tendsto (fun k=>(M k:ℝ)) atTop atTop:=by
  refine tendsto_atTop_mono (fun k=>?_) tendsto_natCast_atTop_atTop
  dsimp only[M];push_cast;linarith [_B (α:=ℝ) (_al T)]
 have hp0:∀ k,0<=p k:=fun k=>by positivity
 have q0:∀ k,T<(M k:ℝ):=fun k=>by
  have h1:T<=(_al T:ℝ):=_aY T
  have h2:((_al T:ℕ):ℝ)<(M k:ℝ):=by
   exact_mod_cast (show _al T<k+_al T+1 by omega)
  linarith
 have hp1:∀ k,p k<1:=fun k=>by
  dsimp only[p];rw[div_lt_one (_aE (_bA hT (q0 k)))]
  exact _bL (q0 k) hT (by norm_num)
 have hMp:Tendsto (fun k=>(M k:ℝ)^2*p k) atTop (𝓝 (T^2)):=by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards with k
  dsimp only[p];have q2:(0:ℝ)<(M k:ℝ):=_bA hT (q0 k);field_simp[_D q2]
 have q3:=Zh (_as T) hM
  (Eventually.of_forall hp0) (Eventually.of_forall hp1) hMp
  (fun P=>(VA P:ℝ)) Xz _aI
  (fun P=>by
   rw[_at (_B _)]
   have h:(VA P:ℝ)<=(P.card:ℝ):=by exact_mod_cast XT P
   linarith)
 refine le_of_tendsto q3 (Eventually.of_forall fun k=>?_)
 have hb:=hburke (M k) (p k) (hp0 k) (_p (hp1 k))
 have q4:2*(M k:ℝ)*_m (p k)=2*T:=by
  have q1:0<(M k:ℝ):=_bA hT (q0 k);dsimp only[p];rw[Real.sqrt_div (_as T),_bg hT,_bg (_p q1)];field_simp[_D q1]
 linarith
lemma ZB {P Q:Finset (ℕ×ℕ)} {a b:ℕ}
   {α:_e (Fin a)} {β:_e (Fin b)}
   (hSW:∀ p∈P,∀ q∈Q,Vs p q)
   (hP:Vd P α) (hQ:Vd Q β):Vd (P∪Q) (Ve α β):=by
 rcases hP with ⟨f,hfP,hfx,hfy⟩;rcases hQ with ⟨g,hgQ,hgx,hgy⟩
 let h:Fin (a+b)->ℕ×ℕ:=fun i =>if hi:i.1<a then f ⟨i.1,hi⟩ else g ⟨i.1-a,by omega⟩
 refine ⟨h,fun i=>?_,fun i j hij=>?_,fun i j=>?_⟩
 · dsimp only[h];split_ifs
   · exact Finset.mem_union_left Q (hfP _)
   · exact Finset.mem_union_right P (hgQ _)
 · dsimp only[h]
   by_cases hi:i.1<a <;> by_cases hj:j.1<a
   · simp only[_V hi,_V hj];exact hfx _ _ (_z.mpr (_z.mp hij))
   · simp only[_V hi,_aF hj];exact (hSW _ (hfP _) _ (hgQ _)).1
   · exfalso;have:=_z.mp hij;omega
   · simp only[_aF hi,_aF hj]
     exact hgx _ _ (_z.mpr (by have:=_z.mp hij;change i.1-a<j.1-a;omega))
 · dsimp only[h]
   simp only[Ve,Equiv.coe_fn_mk,Wm,_z]
   by_cases hi:i.1<a <;> by_cases hj:j.1<a
   · simp only[_V hi,_V hj];exact hfy _ _
   · simp only[_V hi,_aF hj]
     have h1:(α ⟨i.1,hi⟩).1<a+(β ⟨j.1-a,by omega⟩).1:=_E (α ⟨i.1,hi⟩).2 (Nat.le_add_right _ _)
     have h2:=(hSW _ (hfP ⟨i.1,hi⟩) _ (hgQ ⟨j.1-a,by omega⟩)).2
     exact ⟨fun _=>h2,fun _=>h1⟩
   · simp only[_aF hi,_V hj]
     have h1:¬ (a+(β ⟨i.1-a,by omega⟩).1<(α ⟨j.1,hj⟩).1):=by
      have:=(α ⟨j.1,hj⟩).2;omega
     have h2:¬ ((g ⟨i.1-a,by omega⟩).2<(f ⟨j.1,hj⟩).2):=_bX.mpr (_p (hSW _ (hfP ⟨j.1,hj⟩) _ (hgQ ⟨i.1-a,by omega⟩)).2)
     exact ⟨fun hh=>_0 hh h1,fun hh=>_0 hh h2⟩
   · simp only[_aF hi,_aF hj,add_lt_add_iff_left];exact hgy _ _
lemma Wi (m₁ m₂:ℕ):
  ∀ P:Finset (ℕ×ℕ),Vd P (Ve (Vf m₁) (Vf m₂))->Vd P (Vf (m₁+m₂)):=by
 intro P ⟨f,hfP,hfx,hfy⟩
 refine ⟨fun i=>f ⟨i.1,by omega⟩,fun i=>hfP _,fun i j hij=>hfx _ _ (_z.mpr (_z.mp hij)),fun i j=>?_⟩
 rw[← hfy ⟨i.1,by omega⟩ ⟨j.1,by omega⟩]
 have q1:∀ k:Fin (2*(m₁+m₂)),(Vf (m₁+m₂) k).1=(Ve (Vf m₁) (Vf m₂) ⟨k.1,by omega⟩).1:=by
  intro k;simp only[Ve,Equiv.coe_fn_mk,Wm,Vf,WY,_Z.coe_toPerm,XO];have hk:=k.isLt
  have q0:k.1/2∈_n (m₁+m₂):=_A.mpr (by omega)
  simp only[_U q0]
  by_cases h1:k.1<2*m₁
  · have hm1:k.1/2∈_n m₁:=_A.mpr (by omega)
    simp only[_V h1,_U hm1]
    split_ifs <;> dsimp only <;> omega
  · have hm2:(k.1-2*m₁)/2∈_n m₂:=_A.mpr (by omega)
    simp only[_aF h1,_U hm2]
    split_ifs <;> dsimp only <;> omega
 rw[_z,_z,q1 i,q1 j]
theorem Xk {S T:ℝ} (hS:0<=S) (hT:0<=T):
   Vy S+Vy T<=Vy (S+T):=by
 let M₁:ℕ->ℕ:=fun k=>_bb (S*(k+1:ℕ))+1
 let M₂:ℕ->ℕ:=fun k=>_bb (T*(k+1:ℕ))+1
 let p:ℕ->ℝ:=fun k=>1/(((k+1:ℕ):ℝ)^2)
 have q2:Tendsto (fun k:ℕ=>((k+1:ℕ):ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
 have q1:∀ A:ℝ,0<=A ->Tendsto (fun k=>((_bb (A*(k+1:ℕ))+1:ℕ):ℝ)^2*p k) atTop (𝓝 (A^2)):=by
   intro A hA
   have q6:Tendsto (fun k=>((_bb (A*(k+1:ℕ))+1:ℕ):ℝ)/((k+1:ℕ):ℝ))
      atTop (𝓝 A):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k=>A+1/((k+1:ℕ):ℝ)) atTop (𝓝 A) by
        simpa[one_div] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp q2))
      (fun k=>?_) (fun k=>?_)
    · have q0:(0:ℝ)<((k+1:ℕ):ℝ):=_G.mpr (_aw k)
      rw[_aq q0];have hfl:=_aX (A*((k+1:ℕ):ℝ));push_cast at hfl ⊢;linarith
    · have q0:(0:ℝ)<((k+1:ℕ):ℝ):=_G.mpr (_aw k)
      rw[_aj q0];have hfl:=_bv (_Q hA (_p q0));push_cast at hfl ⊢;field_simp[_D q0];linarith
   have hsq:=q6.pow 2
   refine hsq.congr fun k=>?_
   dsimp only[p];ring
 have h0:Vy 0=0:=by
   unfold Vy W3
   rw[show (0:ℝ)^2=0 by ring]
   have z1:∀ n:ℕ,Vo 0 n*Vw n=0:=by
    intro n
    cases n with
    | zero =>
      have hμ0:Vw 0=0:=by
        unfold Vw;simp only[Nat.factorial_zero,_bJ,div_one]
        refine _be fun σ _=>?_
        have h:=XU (WX σ);rw[Xx] at h;simp[Nat.eq_zero_of_le_zero h]
      rw[hμ0,_bs]
    | succ m=>unfold Vo;simp[zero_pow (Nat.succ_ne_zero m)]
   simp[z1]
 by_cases hS0:S=0
 · subst hS0;simp[h0]
 by_cases hT0:T=0
 · subst hT0;simp[h0]
 have z7:0<S:=lt_of_le_of_ne hS (Ne.symm hS0);have z6:0<T:=lt_of_le_of_ne hT (Ne.symm hT0)
 have q3:Tendsto (fun k=>(M₁ k:ℝ)) atTop atTop:=by
   refine tendsto_atTop_mono (fun k=>?_) (q2.const_mul_atTop z7)
   have hfl:=_aX (S*((k+1:ℕ):ℝ));dsimp only[M₁];push_cast at hfl ⊢;linarith
 have q5:Tendsto (fun k=>(M₂ k:ℝ)) atTop atTop:=by
   refine tendsto_atTop_mono (fun k=>?_) (q2.const_mul_atTop z6)
   have hfl:=_aX (T*((k+1:ℕ):ℝ));dsimp only[M₂];push_cast at hfl ⊢;linarith
 have q4:Tendsto (fun k=>((M₁ k+M₂ k:ℕ):ℝ)) atTop atTop:=by
   refine tendsto_atTop_mono (fun k=>?_) q3
   push_cast;linarith [_B (α:=ℝ) (M₂ k)]
 have q9:Tendsto (fun k=>((M₁ k+M₂ k:ℕ):ℝ)^2*p k) atTop (𝓝 ((S+T)^2)):=by
   have hr1:Tendsto (fun k=>(M₁ k:ℝ)/((k+1:ℕ):ℝ)) atTop (𝓝 S):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k=>S+1/((k+1:ℕ):ℝ)) atTop (𝓝 S) by
        simpa[one_div] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp q2))
      (fun k=>?_) (fun k=>?_)
    · have q0:(0:ℝ)<((k+1:ℕ):ℝ):=_G.mpr (_aw k)
      rw[_aq q0];dsimp only[M₁];have hfl:=_aX (S*((k+1:ℕ):ℝ));push_cast at hfl ⊢;linarith
    · have q0:(0:ℝ)<((k+1:ℕ):ℝ):=_G.mpr (_aw k)
      rw[_aj q0];dsimp only[M₁];have hfl:=_bv (_Q hS (_p q0));push_cast at hfl ⊢;field_simp[_D q0];linarith
   have hr2:Tendsto (fun k=>(M₂ k:ℝ)/((k+1:ℕ):ℝ)) atTop (𝓝 T):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k=>T+1/((k+1:ℕ):ℝ)) atTop (𝓝 T) by
        simpa[one_div] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp q2))
      (fun k=>?_) (fun k=>?_)
    · have q0:(0:ℝ)<((k+1:ℕ):ℝ):=_G.mpr (_aw k)
      rw[_aq q0];dsimp only[M₂];have hfl:=_aX (T*((k+1:ℕ):ℝ));push_cast at hfl ⊢;linarith
    · have q0:(0:ℝ)<((k+1:ℕ):ℝ):=_G.mpr (_aw k)
      rw[_aj q0];dsimp only[M₂];have hfl:=_bv (_Q hT (_p q0));push_cast at hfl ⊢;field_simp[_D q0];linarith
   have z8:=(hr1.add hr2).pow 2
   refine z8.congr fun k=>?_
   have q0:(0:ℝ)<((k+1:ℕ):ℝ):=_G.mpr (_aw k);dsimp only[p];push_cast at q0 ⊢;field_simp[_D q0]
 have hp0:∀ᶠ k in atTop,0<=p k:=Eventually.of_forall fun k=>by positivity
 have hp1:∀ᶠ k in atTop,p k<1:=by
   filter_upwards [Filter.eventually_ge_atTop 1] with k hk
   dsimp only[p]
   rw[div_lt_one (by positivity)]
   have:(2:ℝ)<=((k+1:ℕ):ℝ):=by exact_mod_cast (show 2<=k+1 by omega)
   nlinarith
 have q7:∀ P:Finset (ℕ×ℕ),|(VB P:ℝ)|<=1*((P.card:ℝ)+1):=fun P=>by
   rw[_at (_B _),_aV]
   have:(VB P:ℝ)<=(P.card:ℝ):=by exact_mod_cast XU P
   linarith
 have z3:=Zh (_as S) q3 hp0 hp1 (q1 S hS)
   (fun P=>(VB P:ℝ)) XA _aI q7
 have z2:=Zh (_as T) q5 hp0 hp1 (q1 T hT)
   (fun P=>(VB P:ℝ)) XA _aI q7
 have q8:=Zh (_as (S+T)) q4 hp0 hp1 q9
   (fun P=>(VB P:ℝ)) XA _aI q7
 have z4:∀ᶠ k in atTop,W1 (a:=M₁ k) (b:=M₁ k) (p k) (fun g=>(VB (W2 g):ℝ)) +W1 (a:=M₂ k) (b:=M₂ k) (p k) (fun g=>(VB (W2 g):ℝ)) <=W1 (a:=M₁ k+M₂ k) (b:=M₁ k+M₂ k) (p k) (fun g=>(VB (W2 g):ℝ)):=by
   filter_upwards [hp0,hp1] with k hpk0 hpk1
   let φ₁:Fin (M₁ k)×Fin (M₁ k) ↪ Fin (M₁ k+M₂ k)×Fin (M₁ k+M₂ k):=⟨fun c=>(⟨c.1.1,by omega⟩,⟨c.2.1,by omega⟩),fun c₁ c₂ h=>_ax (_K (Fin.mk.inj (_C h).1)) (_K (Fin.mk.inj (_C h).2))⟩
   let φ₂:Fin (M₂ k)×Fin (M₂ k) ↪ Fin (M₁ k+M₂ k)×Fin (M₁ k+M₂ k):=⟨fun c=>(⟨M₁ k+c.1.1,by omega⟩,⟨M₁ k+c.2.1,by omega⟩),fun c₁ c₂ h=>_ax
       (_K (Nat.add_left_cancel (Fin.mk.inj (_C h).1)))
       (_K (Nat.add_left_cancel (Fin.mk.inj (_C h).2)))⟩
   rw[← Yl φ₁ (p k) (fun g=>(VB (W2 g):ℝ)),← Yl φ₂ (p k) (fun g=>(VB (W2 g):ℝ)),← XV]
   refine XC hpk0 (_p hpk1) fun g=>?_
   have z9:VB (W2 (fun c=>g (φ₁ c)))+VB (W2 (fun c=>g (φ₂ c)))<=VB (W2 g):=by
    rw[Wh];apply Wi
    have h1:Vd (W2 (fun c=>g (φ₁ c))) (Vf (VB (W2 (fun c=>g (φ₁ c))))):=Wh.mp _X
    have z0:Vd (W2 (fun c=>g (φ₂ c))) (Vf (VB (W2 (fun c=>g (φ₂ c))))):=Wh.mp _X
    let Q₂:=(W2 (fun c=>g (φ₂ c))).image (fun q=>(M₁ k+q.1,M₁ k+q.2))
    have h2:Vd Q₂ (Vf (VB (W2 (fun c=>g (φ₂ c))))):=(Yw (fun _ _ _ _ h=>Nat.add_lt_add_left h _)
        (fun _ _ _ _ h=>Nat.add_lt_add_left h _) _).mpr z0
    have z5:=ZB (P:=W2 (fun c=>g (φ₁ c))) (Q:=Q₂)
      (fun p hp q hq=>by
        rcases _d.mp hp with ⟨c₁,_,rfl⟩;rcases _d.mp hq with ⟨q',_,rfl⟩
        exact ⟨by have:=c₁.1.isLt;omega,by have:=c₁.2.isLt;omega⟩)
      h1 h2
    refine XR ?_ z5
    intro q hq
    rcases _aM.mp hq with hq1 | hq2
    · rcases _d.mp hq1 with ⟨c₁,hc₁,rfl⟩
      exact _d.mpr ⟨φ₁ c₁,_a.mpr ⟨_g _,(_a.mp hc₁).2⟩,rfl⟩
    · rcases _d.mp hq2 with ⟨q',hq',rfl⟩
      rcases _d.mp hq' with ⟨c₂,hc₂,rfl⟩;exact _d.mpr ⟨φ₂ c₂,_a.mpr ⟨_g _,(_a.mp hc₂).2⟩,rfl⟩
   exact_mod_cast z9
 exact le_of_tendsto_of_tendsto (z3.add z2) q8 z4
theorem XX {T:ℝ} (_hT:0<=T):0<=Vy T:=tsum_nonneg fun n=>_Q (XD (_as T) n) (XW n)
theorem Wu {S T:ℝ} (hS:0<=S) (hST:S<=T):Vy S<=Vy T:=by
 have q0:=Xk hS (sub_nonneg.mpr hST);rw[add_sub_cancel] at q0;linarith [XX (sub_nonneg.mpr hST)]
lemma YX {n:ℕ} (p x y:Fin (n+1)) (hx:x≠p) (hy:y≠p):
  W6 p x hx<W6 p y hy↔x<y:=by
 rw[← Fin.succAbove_lt_succAbove_iff (p:=p),Ye,Ye]
lemma Z3 {n k:ℕ} (σ:_e (Fin (n+1))) (i:Fin (n+1))
   (π:_e (Fin k)) (h:Vd (WX (W7 σ i)) π):Vd (WX σ) π:=by
 rcases h with ⟨f,hfP,hfx,hfy⟩
 choose idx hidx using fun j=>_d.mp (hfP j)
 refine ⟨fun j=>((i.succAbove (idx j)).1,(σ (i.succAbove (idx j))).1),fun j=>_d.mpr ⟨i.succAbove (idx j),_g _,rfl⟩,?_,?_⟩
 · intro j₁ j₂ hj
   have hlt:idx j₁ < idx j₂:=by
    have:=hfx j₁ j₂ hj;rw[← (hidx j₁).2,← (hidx j₂).2] at this;exact this
   exact Fin.succAbove_lt_succAbove_iff.mpr hlt
 · intro j₁ j₂
   have q1:σ (i.succAbove (idx j₁))≠σ i:=fun heq=>i.succAbove_ne _ (σ.injective heq)
   have q0:σ (i.succAbove (idx j₂))≠σ i:=fun heq=>i.succAbove_ne _ (σ.injective heq)
   have h1:(f j₁).2=(W6 (σ i) (σ (i.succAbove (idx j₁))) q1).1:=by
    rw[← (hidx j₁).2];rfl
   have h2:(f j₂).2=(W6 (σ i) (σ (i.succAbove (idx j₂))) q0).1:=by
    rw[← (hidx j₂).2];rfl
   rw[hfy j₁ j₂,h1,h2];exact YX (σ i) _ _ q1 q0
lemma YY {n:ℕ} (ψ:_e (Fin n)->ℝ):
  ∑ σ:_e (Fin (n+1)),∑ i:Fin (n+1),ψ (W7 σ i) =
  ((n+1:ℕ):ℝ)^2*∑ τ:_e (Fin n),ψ τ:=by
 let insPerm (i y:Fin (n+1)) (τ:_e (Fin n)):_e (Fin (n+1)):=
  { toFun:=fun x=>if hx:x=i then y else y.succAbove (τ (W6 i x hx))
    invFun:=fun z=>if hz:z=y then i else i.succAbove (τ.symm (W6 y z hz))
    left_inv:=fun x=>by
     by_cases hx:x=i
     · simp[hx]
     · simp only[_aF hx,_aF (y.succAbove_ne _),Yd,Equiv.symm_apply_apply,Ye]
    right_inv:=fun z=>by
     by_cases hz:z=y
     · simp[hz]
     · simp only[_aF hz,_aF (i.succAbove_ne _),Yd,Equiv.apply_symm_apply,Ye] }
 let e:(_e (Fin (n+1))×Fin (n+1)) ≃ (Fin (n+1)×Fin (n+1)×_e (Fin n)):=
  { toFun:=fun ⟨σ,i⟩=>(i,σ i,W7 σ i)
    invFun:=fun ⟨i,y,τ⟩=>(insPerm i y τ,i)
    left_inv:=fun ⟨σ,i⟩=>by
     refine _ax ?_ rfl
     ext x
     by_cases hx:x=i
     · simp[insPerm,hx]
     · have h1:insPerm i (σ i) (W7 σ i) x=(σ i).succAbove (W7 σ i (W6 i x hx)):=by
        simp[insPerm,hx]
       have h2:W7 σ i (W6 i x hx) =W6 (σ i) (σ (i.succAbove (W6 i x hx)))
          (fun h=>i.succAbove_ne _ (σ.injective h)):=rfl
       rw[h1,h2,Ye,Ye]
    right_inv:=fun ⟨i,y,τ⟩=>by
     have h1:insPerm i y τ i=y:=by simp[insPerm]
     refine _ax rfl (_ax h1 ?_)
     ext k
     have h2:W7 (insPerm i y τ) i k=τ k:=by
       rw[W7,Equiv.coe_fn_mk,YU];simp[insPerm,i.succAbove_ne k,Yd]
     exact _J Fin.val h2 }
 rw[← _cc,← e.symm.sum_comp];simp only[_a1]
 have q0:∀ i y:Fin (n+1),∀ τ:_e (Fin n),ψ (W7 (e.symm (i,y,τ)).1 (e.symm (i,y,τ)).2)=ψ τ:=by
  intro i y τ;have:=e.apply_symm_apply (i,y,τ);change (i,_,W7 (insPerm i y τ) i)=(i,y,τ) at this;have hτ:W7 (insPerm i y τ) i=τ:=(_C (_C this).2).2;exact _J ψ hτ
 simp_rw[q0,_T,_8,_7,_ai,Nat.cast_add,_bJ];ring
lemma Wj (n:ℕ):Vp n<=Vp (n+1):=by
 unfold Vp;have hfn:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);have q0:(0:ℝ)<(_o (n+1):ℝ):=_G.mpr (_ah (n+1))
 have q1:=YY (n:=n) (fun τ=>(VA (WX τ):ℝ))
 have hle:∑ σ:_e (Fin (n+1)),∑ i:Fin (n+1),(VA (WX (W7 σ i)):ℝ) <=∑ σ:_e (Fin (n+1)),∑ _i:Fin (n+1),(VA (WX σ):ℝ):=_y fun σ _=>_y fun i _=>by
   exact_mod_cast Wg.mpr (Z3 σ i _ (Wg.mp _X))
 rw[q1] at hle;simp only[_T,_8,_7,_ai] at hle;rw[← _x] at hle;rw[_aK hfn q0,_bD,_a5];have hn1:(0:ℝ)<((n+1:ℕ):ℝ):=_G.mpr (_aw n);nlinarith
lemma Wv (n:ℕ):Vw n<=Vw (n+1):=by
 unfold Vw;have hfn:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);have q0:(0:ℝ)<(_o (n+1):ℝ):=_G.mpr (_ah (n+1))
 have q1:=YY (n:=n) (fun τ=>(VB (WX τ):ℝ))
 have hle:∑ σ:_e (Fin (n+1)),∑ i:Fin (n+1),(VB (WX (W7 σ i)):ℝ) <=∑ σ:_e (Fin (n+1)),∑ _i:Fin (n+1),(VB (WX σ):ℝ):=_y fun σ _=>_y fun i _=>by
   exact_mod_cast Wh.mpr (Z3 σ i _ (Wh.mp _X))
 rw[q1] at hle;simp only[_T,_8,_7,_ai] at hle;rw[← _x] at hle;rw[_aK hfn q0,_bD,_a5];have hn1:(0:ℝ)<((n+1:ℕ):ℝ):=_G.mpr (_aw n);nlinarith
lemma XH (n:ℕ):
  Vw (n+1)-Vw n<=2*Vw (n+1)/((n+1:ℕ):ℝ):=by
 have z3:∀ σ:_e (Fin (n+1)),∑ i:Fin (n+1),((VB (WX σ):ℝ)-(VB (WX (W7 σ i)):ℝ)) <=2*(VB (WX σ):ℝ):=by
  intro σ;set m:=VB (WX σ);have z5:Vd (WX σ) (Vf m):=Wh.mp _X;rcases z5 with ⟨f,hfP,hfx,hfy⟩
  choose idx hidx using fun j:Fin (2*m)=>_d.mp (hfP j)
  let q7:Finset (Fin (n+1)):=_b.image idx
  have q5:q7.card<=2*m:=(_br).trans (by simp)
  have q2:∀ i:Fin (n+1),i∉q7->VB (WX (W7 σ i))=m:=by
   intro i hi;apply le_antisymm
   · exact Wh.mpr (Z3 σ i _ (Wh.mp _X))
   · rw[Wh]
     have hne:∀ j:Fin (2*m),idx j≠i:=fun j heq =>hi (_d.mpr ⟨j,_g j,heq⟩)
     refine ⟨fun j=>((W6 i (idx j) (hne j)).1,(W7 σ i (W6 i (idx j) (hne j))).1),fun j=>_d.mpr ⟨W6 i (idx j) (hne j),_g _,rfl⟩,?_,?_⟩
     · intro j₁ j₂ hj
       have hlt:idx j₁ < idx j₂:=by
         have:=hfx j₁ j₂ hj;rw[← (hidx j₁).2,← (hidx j₂).2] at this;exact this
       exact (YX i _ _ (hne j₁) (hne j₂)).mpr hlt
     · intro j₁ j₂
       have hσne1:σ (idx j₁)≠σ i:=fun h=>hne j₁ (σ.injective h)
       have hσne2:σ (idx j₂)≠σ i:=fun h=>hne j₂ (σ.injective h)
       have h1:W7 σ i (W6 i (idx j₁) (hne j₁))=W6 (σ i) (σ (idx j₁)) hσne1:=by
         rw[W7,Equiv.coe_fn_mk,YU,Ye,Ye]
       have h2:W7 σ i (W6 i (idx j₂) (hne j₂))=W6 (σ i) (σ (idx j₂)) hσne2:=by
         rw[W7,Equiv.coe_fn_mk,YU,Ye,Ye]
       change Vf m j₁<Vf m j₂ ↔
         W7 σ i (W6 i (idx j₁) (hne j₁))<W7 σ i (W6 i (idx j₂) (hne j₂))
       rw[h1,h2,YX];have:=hfy j₁ j₂;rw[← (hidx j₁).2,← (hidx j₂).2] at this;exact this
  have q6:∀ i:Fin (n+1),m-1<=VB (WX (W7 σ i)):=by
   intro i
   by_cases hm0:m=0
   · simp[hm0]
   by_cases hi:i∉q7
   · rw[q2 i hi];omega
   rw[_cj] at hi;rcases _d.mp hi with ⟨j₀,_,hj₀⟩;let b₀:=j₀.1/2
   have hb₀:b₀ < m:=by have:=j₀.isLt;omega
   let emb:Fin (2*(m-1))->Fin (2*m):=fun k =>if hk:k.1<2*b₀ then ⟨k.1,by omega⟩ else ⟨k.1+2,by omega⟩
   have q4:StrictMono emb:=by
     intro k₁ k₂ hk;simp only[emb,_z]
     split_ifs <;> dsimp only <;> have:=_z.mp hk <;> omega
   have q0:∀ k:Fin (2*(m-1)),idx (emb k)≠i:=by
     intro k heq
     have z1:emb k=j₀:=by
       have z7:_au idx:=fun a b hab=>by
         rcases _aB a b with hlt | h | hgt
         · have:=hfx a b hlt;rw[← (hidx a).2,← (hidx b).2,hab] at this;exact _0 this (_4 _)
         · exact h
         · have:=hfx b a hgt;rw[← (hidx a).2,← (hidx b).2,hab] at this;exact _0 this (_4 _)
       exact z7 (heq.trans hj₀.symm)
     have q9:=_J Fin.val z1;simp only[emb] at q9
     split_ifs at q9 <;> dsimp only at q9 <;> omega
   rw[Wh]
   refine ⟨fun k=>((W6 i (idx (emb k)) (q0 k)).1,(W7 σ i (W6 i (idx (emb k)) (q0 k))).1),fun k=>_d.mpr ⟨W6 i (idx (emb k)) (q0 k),_g _,rfl⟩,?_,?_⟩
   · intro k₁ k₂ hk
     have hlt:idx (emb k₁) < idx (emb k₂):=by
       have:=hfx _ _ (q4 hk);rw[← (hidx _).2,← (hidx _).2] at this;exact this
     exact (YX i _ _ (q0 k₁) (q0 k₂)).mpr hlt
   · intro k₁ k₂
     have hσne1:σ (idx (emb k₁))≠σ i:=fun h=>q0 k₁ (σ.injective h)
     have hσne2:σ (idx (emb k₂))≠σ i:=fun h=>q0 k₂ (σ.injective h)
     have h1:W7 σ i (W6 i (idx (emb k₁)) (q0 k₁))=W6 (σ i) (σ (idx (emb k₁))) hσne1:=by
       rw[W7,Equiv.coe_fn_mk,YU,Ye,Ye]
     have h2:W7 σ i (W6 i (idx (emb k₂)) (q0 k₂))=W6 (σ i) (σ (idx (emb k₂))) hσne2:=by
       rw[W7,Equiv.coe_fn_mk,YU,Ye,Ye]
     change Vf (m-1) k₁<Vf (m-1) k₂ ↔
       W7 σ i (W6 i (idx (emb k₁)) (q0 k₁))<W7 σ i (W6 i (idx (emb k₂)) (q0 k₂))
     rw[h1,h2,YX];have q8:=hfy (emb k₁) (emb k₂);rw[← (hidx _).2,← (hidx _).2] at q8;dsimp only at q8;rw[← _z] at q8;rw[← q8]
     have q1:∀ (r:ℕ) (x:Fin (2*r)),(Vf r x).1=if x.1 % 2=0 then x.1+1 else x.1-1:=by
       intro r x;simp only[Vf,WY,_Z.coe_toPerm,XO]
       have z6:x.1/2∈_n r:=_A.mpr (by have:=x.isLt;omega)
       simp only[_U z6]
       by_cases he:x.1 % 2=0
       · have hlt:x.1+1<2*r:=by have:=x.isLt;omega
         simp only[_U he,_V hlt]
       · simp only[_ac he]
     rw[_z,_z,q1,q1,q1,q1]
     have q3:∀ k:Fin (2*(m-1)),(emb k).1=if k.1<2*b₀ then k.1 else k.1+2:=fun k=>by
       dsimp only[emb];split_ifs <;> rfl
     rw[q3 k₁,q3 k₂]
     by_cases h1:k₁.1<2*b₀ <;> by_cases h2:k₂.1<2*b₀ <;>
       simp only[h1,h2,if_true,if_false] <;>
       (by_cases e1:k₁.1 % 2=0 <;> by_cases e2:k₂.1 % 2=0 <;>
         simp only[e1,e2,if_true,if_false,show (k₁.1+2) % 2=0↔k₁.1 % 2=0 by omega,show (k₂.1+2) % 2=0↔k₂.1 % 2=0 by omega] <;> omega)
  calc
   ∑ i:Fin (n+1),((m:ℝ)-(VB (WX (W7 σ i)):ℝ))
     <= ∑ i:Fin (n+1),if i∈q7 then (1:ℝ) else 0:=by
       refine _y fun i _=>?_
       by_cases hi:i∈q7
       · rw[_U hi]
         have h1:=q6 i
         have h1':(m:ℝ)-1<=(VB (WX (W7 σ i)):ℝ):=by
           cases hm:m with
           | zero=>simp;linarith [_B (α:=ℝ) (VB (WX (W7 σ i)))]
           | succ m' =>
            have:m'<=VB (WX (W7 σ i)):=by simpa[hm] using h1
            have w0:(m':ℝ)<=(VB (WX (W7 σ i)):ℝ):=by exact_mod_cast this
            push_cast;linarith
         linarith
       · rw[_ac hi,q2 i hi];linarith
   _ = (q7.card:ℝ):=by rw[_aD,Finset.filter_mem_eq_inter,Finset.univ_inter]
   _ <= 2*(m:ℝ):=by exact_mod_cast q5
 have z0:=_y fun σ (_:σ∈_b)=>z3 σ
 simp_rw[Finset.sum_sub_distrib,_T,_8,_7,_ai,← _x] at z0
 rw[YY (n:=n) (fun τ=>(VB (WX τ):ℝ))] at z0
 have hfn:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);have hn1:(0:ℝ)<((n+1:ℕ):ℝ):=_G.mpr (_aw n)
 have z2:(_o (n+1):ℝ)=((n+1:ℕ):ℝ)*(_o n:ℝ):=by
  rw[_bD,_a5]
 unfold Vw;rw[z2]
 have z4:(((n+1:ℕ):ℝ)*∑ σ:_e (Fin (n+1)),(VB (WX σ):ℝ) - ((n+1:ℕ):ℝ)^2*∑ τ:_e (Fin n),(VB (WX τ):ℝ)) /(((n+1:ℕ):ℝ)^2*(_o n:ℝ)) <=(2*∑ σ:_e (Fin (n+1)),(VB (WX σ):ℝ)) /(((n+1:ℕ):ℝ)^2*(_o n:ℝ)):=_3 z0 (by positivity)
 have z9:(((n+1:ℕ):ℝ)*∑ σ:_e (Fin (n+1)),(VB (WX σ):ℝ) - ((n+1:ℕ):ℝ)^2*∑ τ:_e (Fin n),(VB (WX τ):ℝ)) /(((n+1:ℕ):ℝ)^2*(_o n:ℝ)) =(∑ σ:_e (Fin (n+1)),(VB (WX σ):ℝ))/(((n+1:ℕ):ℝ)*(_o n:ℝ)) - (∑ τ:_e (Fin n),(VB (WX τ):ℝ))/(_o n:ℝ):=by
  field_simp[_D hn1,_D hfn]
 have z8:(2*∑ σ:_e (Fin (n+1)),(VB (WX σ):ℝ)) /(((n+1:ℕ):ℝ)^2*(_o n:ℝ)) =2*((∑ σ:_e (Fin (n+1)),(VB (WX σ):ℝ)) /(((n+1:ℕ):ℝ)*(_o n:ℝ)))/((n+1:ℕ):ℝ):=by
  field_simp[_D hn1,_D hfn]
 rw[z9,z8] at z4;exact z4
lemma Ym (hlam:∀ T:ℝ,0<=T->Vx T<=2*T) (n:ℕ):
   Vp n<=6*_m (n:ℝ):=by
 by_cases hn4:n<4
 · have hle:=Xh n
   have hsq:(n:ℝ)<=6*_m (n:ℝ):=by
    interval_cases n
    · simp
    · norm_num
    · have h1:(1:ℝ)<=_m 2:=by
        rw[Real.le_sqrt (by norm_num) (by norm_num)];norm_num
      push_cast;linarith
    · have h1:(1:ℝ)<=_m 3:=by
        rw[Real.le_sqrt (by norm_num) (by norm_num)];norm_num
      push_cast;linarith
   linarith
 have q7:4<=n:=by omega
 have q3:(0:ℝ)<(n:ℝ):=_G.mpr (by omega)
 let lam:=2*(n:ℝ)
 have q0:0<=lam:=by positivity
 have z4:∑ m∈_n n,Vo lam m<=1/2:=by
   have q6:∑ m∈_n n,Vo lam m*((n:ℝ)^2) <=∑ m∈_n n,Vo lam m*((m:ℝ)-lam)^2:=by
    refine _y fun m hm=>_h ?_ (XD q0 m)
    have hmn:(m:ℝ)<(n:ℝ):=Nat.cast_lt.mpr (_A.mp hm)
    have:(n:ℝ)<=lam-(m:ℝ):=by dsimp only[lam];linarith
    nlinarith
   have q4:∑ m∈_n n,Vo lam m*((m:ℝ)-lam)^2<=lam:=
    calc
      ∑ m∈_n n,Vo lam m*((m:ℝ)-lam)^2
        <= ∑' m:ℕ,Vo lam m*((m:ℝ)-lam)^2:=Summable.sum_le_tsum (_n n)
           (fun m _=>_Q (XD q0 m) (_as _))
           (Zl lam).summable
      _ = lam:=(Zl lam).tsum_eq
   rw[← _an] at q6
   have z1:∑ m∈_n n,Vo lam m<=2/(n:ℝ):=by
    have:(∑ m∈_n n,Vo lam m)*(n:ℝ)^2<=2*(n:ℝ):=_ak q6 q4;rw[_aq q3];nlinarith
   have h4:(4:ℝ)<=(n:ℝ):=by exact_mod_cast q7
   have:2/(n:ℝ)<=1/2:=by rw[_aK q3 (by norm_num)];linarith
   linarith
 have q5:(1/2:ℝ)<=∑' m:ℕ,if n<=m then Vo lam m else 0:=by
   have z3:(∑ m∈_n n,Vo lam m) +(∑' m:ℕ,if n<=m then Vo lam m else 0)=1:=by
    have h1:HasSum (fun m:ℕ=>if m<n then Vo lam m else 0) (∑ m∈_n n,Vo lam m):=by
      rw[hasSum_iff_tendsto_nat_of_nonneg (fun m=>by split_ifs;exact XD q0 m;exact _X)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop n] with N hN
      symm;rw[← _av]
      refine _l ?_ (fun _ _=>rfl)
      ext m;simp only[_a,_A];omega
    have q9:Summable (fun m:ℕ=>if n<=m then Vo lam m else 0):=Summable.of_nonneg_of_le (fun m=>by split_ifs;exact XD q0 m;exact _X)
        (fun m=>by split_ifs;exact _X;exact XD q0 m) (YW lam)
    have z0:=h1.add q9.hasSum
    have q8:(fun m:ℕ=>(if m<n then Vo lam m else 0)+(if n<=m then Vo lam m else 0)) =Vo lam:=by
      ext m;by_cases hm:m<n
      · simp[hm,_b9.mpr hm]
      · simp[hm,_bX.mp hm]
    rw[q8] at z0;exact z0.unique (XE lam)
   linarith
 have hμ_mono:∀ m,n<=m->Vp n<=Vp m:=by
   intro m hm
   induction hm with
   | refl=>exact _X
   | step _ ih=>exact ih.trans (Wj _)
 have q1:Summable (fun m=>Vo lam m*Vp m):=Zc q0 _aI fun m=>by
    rw[_at (XF m),_aV];linarith [Xh m]
 have q2:Summable (fun m=>(if n<=m then Vo lam m else 0)*Vp n):=(Summable.of_nonneg_of_le (fun m=>by split_ifs;exact XD q0 m;exact _X)
    (fun m=>by split_ifs;exact _X;exact XD q0 m) (YW lam)).mul_right _
 have hlow:(1/2:ℝ)*Vp n<=Vx (_m lam):=by
   calc
    (1/2:ℝ)*Vp n
      <= (∑' m:ℕ,if n<=m then Vo lam m else 0)*Vp n:=_w q5 (XF n)
    _ = ∑' m:ℕ,(if n<=m then Vo lam m else 0)*Vp n:=tsum_mul_right.symm
    _ <= ∑' m:ℕ,Vo lam m*Vp m:=Summable.tsum_le_tsum (fun m=>by
         split_ifs with hm
         · exact _h (hμ_mono m hm) (XD q0 m)
         · rw[_cb];exact _Q (XD q0 m) (XF m))
         q2 q1
    _ = Vx (_m lam):=by unfold Vx W3;rw[_bh q0]
 have hup:Vx (_m lam)<=2*_m lam:=hlam _ (_aO _)
 have z2:_m lam<=1.5*_m (n:ℝ):=by
   rw[show lam=2*(n:ℝ) from rfl,Real.sqrt_mul (by norm_num)]
   have h2:_m 2<=1.5:=by
    rw[Real.sqrt_le_iff];constructor <;> norm_num
   nlinarith [_aO (n:ℝ)]
 linarith
lemma XI {a b:ℕ} (h:a<=b):Vw a<=Vw b:=by
 induction h with
 | refl=>exact _X
 | step _ ih=>exact ih.trans (Wv _)
theorem ZO
  (hlam:∀ T:ℝ,0<=T->Vx T<=2*T)
  (h21_le:∀ k:ℕ,2*Vw k<=Vp k)
  {n:ℕ} (hn:2<=n):
  |Vy (_m (n:ℝ))-Vw n|<=16:=by
 have q0:(0:ℝ)<(n:ℝ):=_G.mpr (by omega)
 have q3:0<_m (n:ℝ):=_bx.mpr q0
 have hμ_bound:∀ k:ℕ,Vw k<=3*_m (k:ℝ):=fun k=>by
  have:=h21_le k;have:=Ym hlam k;linarith
 have z3:∀ j:ℕ,Vw (j+1)-Vw j<=6/_m ((j+1:ℕ):ℝ):=fun j=>by
  have h1:=XH j;have h2:=hμ_bound (j+1);have z1:(0:ℝ)<((j+1:ℕ):ℝ):=_G.mpr (_aw j);have hsq:_m ((j+1:ℕ):ℝ)*_m ((j+1:ℕ):ℝ)=((j+1:ℕ):ℝ):=Real.mul_self_sqrt (_p z1);have q9:0<_m ((j+1:ℕ):ℝ):=_bx.mpr z1
  calc
    Vw (j+1)-Vw j
     <= 2*Vw (j+1)/((j+1:ℕ):ℝ):=h1
    _ <= 2*(3*_m ((j+1:ℕ):ℝ))/((j+1:ℕ):ℝ):=_3 (by linarith) (_p z1)
    _ = 6/_m ((j+1:ℕ):ℝ):=by
       calc
        2*(3*_m ((j+1:ℕ):ℝ))/((j+1:ℕ):ℝ)
         = 6*_m ((j+1:ℕ):ℝ)/(_m ((j+1:ℕ):ℝ)*_m ((j+1:ℕ):ℝ)):=by
          rw[hsq];ring
        _ = 6/_m ((j+1:ℕ):ℝ):=by field_simp[_D q9]
 have hpt:∀ m:ℕ,|Vw m-Vw n|<=6+10*((m:ℝ)-(n:ℝ))^2/(n:ℝ):=by
  intro m
  by_cases hbig:n<=2*m
  ·
    have z4:∀ a b:ℕ,a<=b->n<=2*a ->Vw b-Vw a<=(12/_m (n:ℝ))*((b:ℝ)-(a:ℝ)):=by
     intro a b hab ha
     induction b,hab using Nat.le_induction with
     | base=>simp
     | succ k hak ih =>
       have hk1:(n:ℝ)<=2*((k+1:ℕ):ℝ):=by
        have:n<=2*(k+1):=by omega
        exact_mod_cast this
       have z9:_m (n:ℝ)<=2*_m ((k+1:ℕ):ℝ):=by
        have h1:_m (n:ℝ)<=_m (4*((k+1:ℕ):ℝ)):=_aS (by linarith)
        rw[Real.sqrt_mul (by norm_num),show _m 4=2 by
         rw[show (4:ℝ)=2^2 by norm_num,_bg (by norm_num)]] at h1
        exact h1
       have z6:Vw (k+1)-Vw k<=12/_m (n:ℝ):=by
        have hs:=z3 k;have z8:0<_m ((k+1:ℕ):ℝ):=_bx.mpr (_G.mpr (_aw k))
        have w0:6/_m ((k+1:ℕ):ℝ)<=12/_m (n:ℝ):=by
         rw[_aK z8 q3];linarith
        exact hs.trans w0
       push_cast;linarith
    have habs:|Vw m-Vw n|<=(12/_m (n:ℝ))*|(m:ℝ)-(n:ℝ)|:=by
     rcases le_total m n with hmn | hnm
     · have hμle:Vw m<=Vw n:=XI hmn
       rw[abs_of_nonpos (sub_nonpos.mpr hμle),abs_of_nonpos (sub_nonpos.mpr (_a7.mpr hmn))];simpa using z4 m n hmn hbig
     · have hμle:Vw n<=Vw m:=XI hnm
       rw[_at (sub_nonneg.mpr hμle),_at (sub_nonneg.mpr (_a7.mpr hnm))]
       exact z4 n m hnm (by omega)
    have w2:(12/_m (n:ℝ))*|(m:ℝ)-(n:ℝ)| <=6+6*((m:ℝ)-(n:ℝ))^2/(n:ℝ):=by
     set d:=|(m:ℝ)-(n:ℝ)|
     have hsq:0<=(1-d/_m (n:ℝ))^2:=_as _
     have hd2:(d/_m (n:ℝ))^2=((m:ℝ)-(n:ℝ))^2/(n:ℝ):=by
       rw[div_pow,_bh (_p q0),sq_abs]
     have h1:2*(d/_m (n:ℝ))<=1+(d/_m (n:ℝ))^2:=by nlinarith
     rw[hd2] at h1
     have h2:(12/_m (n:ℝ))*d=6*(2*(d/_m (n:ℝ))):=by ring
     have h3:6*(((m:ℝ)-(n:ℝ))^2/(n:ℝ))=6*((m:ℝ)-(n:ℝ))^2/(n:ℝ):=by ring
     change (12/_m (n:ℝ))*d<=6+6*((m:ℝ)-(n:ℝ))^2/(n:ℝ);linarith
    have z0:0<=((m:ℝ)-(n:ℝ))^2/(n:ℝ):=by positivity
    have w3:6*((m:ℝ)-(n:ℝ))^2/(n:ℝ)<=10*((m:ℝ)-(n:ℝ))^2/(n:ℝ):=by
     have:10*((m:ℝ)-(n:ℝ))^2/(n:ℝ)-6*((m:ℝ)-(n:ℝ))^2/(n:ℝ) =4*(((m:ℝ)-(n:ℝ))^2/(n:ℝ)):=by ring
     linarith
    linarith
  ·
    have hmn:m<=n:=by omega
    have hμle:Vw m<=Vw n:=XI hmn;rw[abs_of_nonpos (sub_nonpos.mpr hμle)]
    have z5:Vw n-Vw m<=(n:ℝ):=by linarith [XW m,XG n]
    have hgap:(n:ℝ)<=2*((n:ℝ)-(m:ℝ)):=by
     have:n<=2*(n-m):=by omega
     have q8:(n:ℝ)<=2*((n-m:ℕ):ℝ):=by exact_mod_cast this
     rw[_bw hmn] at q8;exact q8
    have w1:(n:ℝ)<=4*((m:ℝ)-(n:ℝ))^2/(n:ℝ):=by
     rw[_aq q0];nlinarith
    have z0:0<=((m:ℝ)-(n:ℝ))^2/(n:ℝ):=by positivity
    have w4:4*((m:ℝ)-(n:ℝ))^2/(n:ℝ)<=10*((m:ℝ)-(n:ℝ))^2/(n:ℝ):=by
     have:10*((m:ℝ)-(n:ℝ))^2/(n:ℝ)-4*((m:ℝ)-(n:ℝ))^2/(n:ℝ) =6*(((m:ℝ)-(n:ℝ))^2/(n:ℝ)):=by ring
     linarith
    linarith
 have q2:Summable (fun m=>Vo (n:ℝ) m*Vw m):=Zc (_p q0) _aI fun m=>by
    rw[_at (XW m),_aV];linarith [XG m]
 have q5:Summable (fun m=>Vo (n:ℝ) m*Vw n):=(YW (n:ℝ)).mul_right (Vw n)
 have q1:Summable (fun m=>Vo (n:ℝ) m*(Vw m-Vw n)):=by
  simpa[mul_sub] using q2.sub q5
 have q4:Summable (fun m=>Vo (n:ℝ) m*(6+10*((m:ℝ)-(n:ℝ))^2/(n:ℝ))):=by
  have h1:=(XE (n:ℝ)).summable.mul_left 6;have h2:=(Zl (n:ℝ)).summable.mul_left (10/(n:ℝ))
  refine (h1.add h2).congr fun m=>by ring
 have q6:Vy (_m (n:ℝ))-Vw n =∑' m:ℕ,Vo (n:ℝ) m*(Vw m-Vw n):=by
  unfold Vy W3;rw[_bh (_p q0)]
  have hmc:Vw n=∑' m:ℕ,Vo (n:ℝ) m*Vw n:=by
    rw[tsum_mul_right,(XE (n:ℝ)).tsum_eq,_aV]
  conv_lhs=>rw[hmc]
  rw[← Summable.tsum_sub q2 q5];congr 1;ext m;ring
 have q7:(∑' m:ℕ,Vo (n:ℝ) m*(6+10*((m:ℝ)-(n:ℝ))^2/(n:ℝ)))=16:=by
  have h1:=(XE (n:ℝ)).mul_left 6;have h2:=(Zl (n:ℝ)).mul_left (10/(n:ℝ));have z2:=h1.add h2
  have z7:6*1+10/(n:ℝ)*(n:ℝ)=16:=by
    field_simp[_D q0];ring
  rw[z7] at z2
  exact (z2.congr_fun fun m=>by ring).tsum_eq
 rw[q6]
 calc
  |∑' m:ℕ,Vo (n:ℝ) m*(Vw m-Vw n)|
    <= ∑' m:ℕ,‖Vo (n:ℝ) m*(Vw m-Vw n)‖:=norm_tsum_le_tsum_norm q1.norm
  _ = ∑' m:ℕ,Vo (n:ℝ) m*|Vw m-Vw n|:=by
     congr 1;ext m;rw[_bI,abs_mul,_at (XD (_p q0) m)]
  _ <= ∑' m:ℕ,Vo (n:ℝ) m*(6+10*((m:ℝ)-(n:ℝ))^2/(n:ℝ)):=Summable.tsum_le_tsum (fun m=>_h (hpt m) (XD (_p q0) m))
       (by simpa[_bI,abs_mul,_at (XD (_p q0) _)] using q1.norm)
       q4
  _ = 16:=q7
lemma Ze {P:Finset (ℕ×ℕ)} {S:Finset ℕ} {i t:ℕ}
  (hiS:i∉S) (ht:2*i+2<=t):
  let α:=WY (S.filter (· < i)) (2*i)
  let q1:=(S.filter (i < ·)).image (fun j=>j-(i+1))
  let β:=WY q1 (t-2*i-2)
  (Vd P (WY S t)↔Vd P (Ve (Ve α Vk) β)) /\
  (Vd P (WY (insert i S) t)↔Vd P (Ve (Ve α Vl) β)):=by
 intro α q1 β
 have z4:2*i+2+(t-2*i-2)=t:=by omega
 have q7:∀ k:ℕ,k∈q1↔k+(i+1)∈S:=by
  intro k;simp only[q1,_d,_a];constructor
  · rintro ⟨j,⟨hjS,hji⟩,rfl⟩
    have:j-(i+1)+(i+1)=j:=by omega
    rwa[this]
  · intro hkS
    exact ⟨k+(i+1),⟨hkS,by omega⟩,by omega⟩
 have q5:∀ (bflag:Bool) (S':Finset ℕ) (π2:_e (Fin 2)),(∀ k,k∈S'↔(if bflag then k=i\/k∈S else k∈S)) ->(π2=if bflag then Vl else Vk) ->(Vd P (WY S' t)↔Vd P (Ve (Ve α π2) β)):=by
  intro bflag S' π2 hS' hπ2
  have q6:∀ k:Fin t,(WY S' t k).1=(Ve (Ve α π2) β ⟨k.1,by omega⟩).1:=by
    intro k;have hk:=k.isLt;simp only[α,β,WY,_Z.coe_toPerm,XO,Ve,Equiv.coe_fn_mk,Wm]
    by_cases h1:k.1<2*i
    · have h1':k.1<2*i+2:=by omega
      have z3:k.1/2 < i:=by omega
      have q4:k.1/2≠i:=by omega
      have q0:k.1/2∈S'↔k.1/2∈S.filter (· < i):=by
        rw[hS',_a];split_ifs <;> tauto
      simp only[_V h1',_V h1,q0]
      by_cases hmem:k.1/2∈S.filter (· < i)
      · simp only[_U hmem]
        by_cases he:k.1 % 2=0
        · have q8:k.1+1<t:=by omega
          have q3:k.1+1<2*i:=by omega
          simp only[_U he,_V q8,_V q3]
        · simp only[_ac he]
      · simp only[_ac hmem]
    · by_cases h2:k.1<2*i+2
      · simp only[_V h2,_aF h1]
        have z2:k.1/2=i:=by omega
        rw[z2]
        cases bflag
        · have hni:i∉S':=by rw[hS'];simpa using hiS
          simp only[_ac hni,hπ2,Bool.false_eq_true,if_false,Vk,_e.coe_one,id_eq];omega
        · have hyi:i∈S':=by rw[hS'];simp
          simp only[_U hyi,hπ2,if_true,Vl]
          have z1:k.1=2*i\/k.1=2*i+1:=by omega
          rcases z1 with hk0 | hk1
          · have he:k.1 % 2=0:=by omega
            have hlt:k.1+1<t:=by omega
            simp only[_U he,_V hlt]
            have z0:(⟨k.1-2*i,by omega⟩:Fin 2)=0:=_K (by dsimp only;omega)
            rw[z0];simp;omega
          · have he:¬ k.1 % 2=0:=by omega
            simp only[_ac he]
            have z0:(⟨k.1-2*i,by omega⟩:Fin 2)=1:=_K (by dsimp only;omega)
            rw[z0];simp;omega
      · simp only[_aF h2]
        have q9:(k.1-(2*i+2))/2+(i+1)=k.1/2:=by omega
        have q4:k.1/2≠i:=by omega
        have q0:k.1/2∈S'↔(k.1-(2*i+2))/2∈q1:=by
          rw[q7,q9,hS'];split_ifs <;> tauto
        have q2:(k.1-(2*i+2)) % 2=0↔k.1 % 2=0:=by omega
        simp only[q0,q2]
        by_cases hmem:(k.1-(2*i+2))/2∈q1
        · simp only[_U hmem]
          by_cases he:k.1 % 2=0
          · simp only[_U he]
            by_cases q8:k.1+1<t
            · have q3:k.1-(2*i+2)+1<t-2*i-2:=by omega
              simp only[_V q8,_V q3];omega
            · have q3:¬ k.1-(2*i+2)+1<t-2*i-2:=by omega
              simp only[_aF q8,_aF q3];omega
          · simp only[_ac he];omega
        · simp only[_ac hmem];omega
  constructor
  · rintro ⟨f,hfP,hfx,hfy⟩
    refine ⟨fun k=>f ⟨k.1,by omega⟩,fun k=>hfP _,fun k₁ k₂ hk=>hfx _ _ (_z.mpr (_z.mp hk)),fun k₁ k₂=>?_⟩
    rw[← hfy ⟨k₁.1,by omega⟩ ⟨k₂.1,by omega⟩,_z,_z,q6,q6]
  · rintro ⟨f,hfP,hfx,hfy⟩
    refine ⟨fun k=>f ⟨k.1,by omega⟩,fun k=>hfP _,fun k₁ k₂ hk=>hfx _ _ (_z.mpr (_z.mp hk)),fun k₁ k₂=>?_⟩
    rw[← hfy ⟨k₁.1,by omega⟩ ⟨k₂.1,by omega⟩,_z,_z,q6,q6]
 exact ⟨q5 false S Vk (fun k=>by simp) rfl,q5 true (insert i S) Vl (fun k=>by simp) rfl⟩
lemma Zt {S:Finset ℕ} {i t:ℕ} (_hiS:i∉S) (ht:t<=2*i+1):
   WY (insert i S) t=WY S t:=by
 ext k;simp only[WY,_Z.coe_toPerm,XO,_aa];have hk:=k.isLt
 by_cases hdiv:k.1/2=i
 · have he:k.1 % 2=0:=by omega
   have hlt:¬ k.1+1<t:=by omega
   simp[hdiv,he,hlt]
 · simp[hdiv]
open scoped Classical in
theorem Yn
  (hbf:∀ {n a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b)),(_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve α Vl) β))).card <=(_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve α Vk) β))).card /\
    3*(_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve α Vl) β))).card +(_b.filter (fun σ:_e (Fin n) =>WF α β (WX σ))).card <=3*(_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve α Vk) β))).card)
  (n:ℕ) (S:Finset ℕ):
  2*Vw n<=Vp n /\
  (1/3:ℝ)*∑ i∈S,(∑ σ:_e (Fin n),((_n (n+1)).filter (fun b =>WF (WY (S.filter (· < i)) (2*i)) (Vj b) (WX σ))).card:ℝ) /(_o n:ℝ) <=Vp n-2*Vw n:=by
 have q3:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n)
 have q4:∀ (S':Finset ℕ) (σ:_e (Fin n)),Vm S' (WX σ) =∑ t∈_n n,if Vd (WX σ) (WY S' (t+1)) then 1 else 0:=by
  intro S' σ;have hle:Vm S' (WX σ)<=n:=(Xe S' (WX σ)).trans (_bi (Xx σ))
  have v6:∀ t∈_n n,(if Vd (WX σ) (WY S' (t+1)) then 1 else 0) =if t<Vm S' (WX σ) then 1 else 0:=fun t _=>by
    by_cases h:t+1<=Vm S' (WX σ)
    · rw[_U (Xy.mp h),_U (by omega)]
    · rw[_ac (mt Xy.mpr h),_ac (by omega)]
  rw[_l rfl v6,_aD,Nat.cast_id]
  have h0:(_n n).filter (fun t=>t<Vm S' (WX σ))=_n (Vm S' (WX σ)):=by
    ext t;simp only[_a,_A];omega
  rw[h0,_ab]
 have z1:∀ (S':Finset ℕ) (i:ℕ),i∉S'->Vg (insert i S') n<=Vg S' n:=by
  intro S' i hiS;unfold Vg
  refine _3 ?_ (_p q3)
  have q0:∀ T:Finset ℕ,∑ σ:_e (Fin n),(Vm T (WX σ):ℝ) =∑ t∈_n n,((_b.filter (fun σ:_e (Fin n)=>Vd (WX σ) (WY T (t+1)))).card:ℝ):=by
    intro T;simp_rw[q4 T,Nat.cast_sum];rw[_6]
    refine _l rfl fun t _=>?_
    simp only[Nat.cast_ite,_bJ,Nat.cast_zero,_aD]
  rw[q0 (insert i S'),q0 S']
  refine _y fun t _=>?_
  by_cases ht:2*i+2<=t+1
  · have hd:=fun σ:_e (Fin n)=>Ze (P:=WX σ) hiS ht
    have h1:_b.filter (fun σ:_e (Fin n)=>Vd (WX σ) (WY (insert i S') (t+1))) =_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve (WY (S'.filter (· < i)) (2*i)) Vl)
           (WY ((S'.filter (i < ·)).image (fun j=>j-(i+1))) (t+1-2*i-2)))):=by
      ext σ;simp only[_a,_g,true_and];exact (hd σ).2
    have h2:_b.filter (fun σ:_e (Fin n)=>Vd (WX σ) (WY S' (t+1))) =_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve (WY (S'.filter (· < i)) (2*i)) Vk)
           (WY ((S'.filter (i < ·)).image (fun j=>j-(i+1))) (t+1-2*i-2)))):=by
      ext σ;simp only[_a,_g,true_and];exact (hd σ).1
    rw[h1,h2];exact _a7.mpr (hbf _ _).1
  · rw[Zt hiS (by omega)]
 have q6:∀ (A D:Finset ℕ),Disjoint A D->Vg (A∪D) n<=Vg A n:=by
  intro A D
  induction D using Finset.induction_on with
  | empty=>intro _;simp
  | @insert i D hiD ih =>
    intro hdisj;have w5:Disjoint A D:=Finset.disjoint_of_subset_right (Finset.subset_insert i D) hdisj;have hiA:i∉A:=_cd.mp hdisj (Finset.mem_insert_self i D)
    have v9:i∉A∪D:=by simp[hiA,hiD]
    rw[Finset.union_insert];exact (z1 (A∪D) i v9).trans (ih w5)
 have q1:∀ (A B:Finset ℕ),A⊆B->Vg B n<=Vg A n:=by
  intro A B hAB;rw[← Finset.union_sdiff_of_subset hAB];exact q6 A (B \ A) Finset.disjoint_sdiff
 have hμ_LIS_eq:Vp n=Vg ∅ n:=by
  unfold Vp Vg;simp_rw[Z0]
 have q2:∀ T:Finset ℕ,_n n⊆T->2*Vw n<=Vg T n:=by
  intro T hT;unfold Vw Vg;rw[mul_div_assoc',div_le_div_iff_of_pos_right q3,_x]
  refine _y fun σ _=>?_
  have v8:2*VB (WX σ)<=Vm T (WX σ):=by
    rw[Xy];have v7:Vd (WX σ) (Vf (VB (WX σ))):=Wh.mp _X;have h2m:2*VB (WX σ)<=n:=(ZW _).trans (_bi (Xx σ))
    have heq:WY T (2*VB (WX σ))=Vf (VB (WX σ)):=by
      ext k;simp only[Vf,WY,_Z.coe_toPerm,XO]
      have hk:k.1/2<VB (WX σ):=by have:=k.isLt;omega
      have h1:k.1/2∈_n (VB (WX σ)):=_A.mpr hk
      have h2:k.1/2∈T:=hT (_A.mpr (by omega))
      simp[h1,h2]
    rw[heq];exact v7
  exact_mod_cast v8
 have w4:2*Vw n<=Vp n:=by
  rw[hμ_LIS_eq];exact (q2 (_n n) (Finset.Subset.refl _)).trans (q1 ∅ _ (Finset.empty_subset _))
 refine ⟨w4,?_⟩
 have q7:∀ (S':Finset ℕ) (i:ℕ),(∀ j∈S',j < i) ->(1/3:ℝ) *((∑ σ:_e (Fin n),((_n (n+1)).filter (fun b=>WF (WY S' (2*i)) (Vj b) (WX σ))).card:ℝ) /(_o n:ℝ)) <=Vg S' n-Vg (insert i S') n:=by
  intro S' i hlt
  have hiS:i∉S':=fun hm=>_4 i (hlt i hm)
  have z2:S'.filter (· < i)=S':=Finset.filter_true_of_mem hlt
  have w7:S'.filter (i < ·)=∅:=by
    ext j;simp only[_a,_cf,iff_false,not_and];intro hj;exact _bX.mpr (_p (hlt j hj))
  have q5:∀ (σ:_e (Fin n)) (b:ℕ),WF (WY S' (2*i)) (Vj b) (WX σ)->2*i+2+b<=n:=by
    intro σ b ⟨x₁,x₂,x₃,y₁,y₂,y₃,hx12,hx23,hy12,hy23,himx,_,_,hU12,_,_,_,hS32⟩;rcases hU12 with ⟨fU,hfU,hfxU,_⟩;rcases hS32 with ⟨fS,hfS,hfxS,_⟩;let AU:=_b.image fU;let AS:=_b.image fS;let AIn:=Wn (WY S' (2*i)) (Vj b) (WX σ)
    have z6:AU.card=2*i:=by
      rw[_N _ (fun u v h=>by
        rcases _aB u v with hlt' | heq | hgt'
        · exact _0 (_J _P h) (_a9 (hfxU u v hlt'))
        · exact heq
        · exact _0 (_J _P h) (_D (hfxU v u hgt'))),_bp]
    have z7:AS.card=b:=by
      rw[_N _ (fun u v h=>by
        rcases _aB u v with hlt' | heq | hgt'
        · exact _0 (_J _P h) (_a9 (hfxS u v hlt'))
        · exact heq
        · exact _0 (_J _P h) (_D (hfxS v u hgt'))),_bp]
    have w9:3<=AIn.card:=by
      have h1:(AIn.image _P).card=3:=by
        rw[himx,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
        · simp;omega
        · simp;omega
      exact h1 ▸ _br
    have w0:AU⊆WX σ:=fun q hq=>by
      rcases _d.mp hq with ⟨k,_,rfl⟩;exact (_a.mp (hfU k)).1
    have w1:AS⊆WX σ:=fun q hq=>by
      rcases _d.mp hq with ⟨k,_,rfl⟩;exact (_a.mp (hfS k)).1
    have z8:AIn⊆WX σ:=_ap _ _
    have w2:∀ q∈AU,q.1<x₁:=fun q hq=>by
      rcases _d.mp hq with ⟨k,_,rfl⟩;exact (_a.mp (hfU k)).2.1
    have w3:∀ q∈AS,x₃<q.1:=fun q hq=>by
      rcases _d.mp hq with ⟨k,_,rfl⟩;exact (_a.mp (hfS k)).2.1
    have w8:∀ q∈AIn,x₁<=q.1/\q.1<=x₃:=fun q hq=>by
      have hm:q.1∈AIn.image _P:=_I _P hq;rw[himx] at hm;simp only[_aa,_O] at hm
      rcases hm with h | h | h <;> omega
    have hd1:Disjoint AU AS:=_ay.mpr fun q h1 h2=>by
      have:=w2 q h1;have:=w3 q h2;omega
    have hd2:Disjoint (AU∪AS) AIn:=_ay.mpr fun q h1 h2=>by
      have:=w8 q h2
      rcases _aM.mp h1 with h | h
      · have:=w2 q h;omega
      · have:=w3 q h;omega
    have v5:(AU∪AS∪AIn).card<=n:=by
      rw[← Xx σ];exact _2 (Finset.union_subset (Finset.union_subset w0 w1) z8)
    rw[_a0 hd2,_a0 hd1,z6,z7] at v5;omega
  unfold Vg;rw[← sub_div,← mul_div_assoc,div_le_div_iff_of_pos_right q3]
  have q0:∀ T:Finset ℕ,∑ σ:_e (Fin n),(Vm T (WX σ):ℝ) =∑ t∈_n n,((_b.filter (fun σ:_e (Fin n)=>Vd (WX σ) (WY T (t+1)))).card:ℝ):=by
    intro T;simp_rw[q4 T,Nat.cast_sum];rw[_6]
    refine _l rfl fun t _=>?_
    simp only[Nat.cast_ite,_bJ,Nat.cast_zero,_aD]
  rw[q0 S',q0 (insert i S'),← Finset.sum_sub_distrib]
  have z0:(∑ σ:_e (Fin n),((_n (n+1)).filter (fun b=>WF (WY S' (2*i)) (Vj b) (WX σ))).card:ℝ) =∑ t∈_n n,if 2*i+2<=t+1 then ((_b.filter (fun σ:_e (Fin n) =>WF (WY S' (2*i)) (Vj (t+1-2*i-2)) (WX σ))).card:ℝ)
        else 0:=by
    have v0:(∑ σ:_e (Fin n),((_n (n+1)).filter (fun b=>WF (WY S' (2*i)) (Vj b) (WX σ))).card:ℝ) =∑ b∈_n (n+1),((_b.filter (fun σ:_e (Fin n) =>WF (WY S' (2*i)) (Vj b) (WX σ))).card:ℝ):=by
      have v2:∀ σ:_e (Fin n),(((_n (n+1)).filter (fun b=>WF (WY S' (2*i)) (Vj b) (WX σ))).card:ℝ) =∑ b∈_n (n+1),if WF (WY S' (2*i)) (Vj b) (WX σ) then (1:ℝ) else 0:=by
        intro σ;rw[_aD]
      simp_rw[v2];rw[_6]
      refine _l rfl fun b _=>by rw[_aD]
    rw[v0]
    have z9:∑ b∈_n (n+1),((_b.filter (fun σ:_e (Fin n) =>WF (WY S' (2*i)) (Vj b) (WX σ))).card:ℝ) =∑ b∈(_n (n+1)).filter (fun b=>2*i+2+b<=n),((_b.filter (fun σ:_e (Fin n) =>WF (WY S' (2*i)) (Vj b) (WX σ))).card:ℝ):=by
      symm
      refine Finset.sum_subset (_ap _ _) fun b hb hnot=>?_
      have hgt:¬ 2*i+2+b<=n:=by simpa[hb] using hnot
      have h3:_b.filter (fun σ:_e (Fin n) =>WF (WY S' (2*i)) (Vj b) (WX σ))=∅:=by
        rw[_1];intro σ hσ;exact hgt (q5 σ b (_a.mp hσ).2)
      simp[h3]
    rw[z9,← _av]
    refine Finset.sum_bij (fun b _=>2*i+1+b) ?_ ?_ ?_ ?_
    · intro b hb
      have hle:=(_a.mp hb).2
      exact _a.mpr ⟨_A.mpr (by omega),by omega⟩
    · intro b₁ _ b₂ _ h;omega
    · intro t ht
      have h1:=_A.mp (_a.mp ht).1;have h2:=(_a.mp ht).2
      exact ⟨t+1-2*i-2,_a.mpr ⟨_A.mpr (by omega),by omega⟩,by omega⟩
    · intro b hb
      have heq:2*i+1+b+1-2*i-2=b:=by omega
      rw[heq]
  rw[z0,_x]
  refine _y fun t _=>?_
  by_cases ht:2*i+2<=t+1
  · rw[_U ht]
    have hd:=fun σ:_e (Fin n)=>Ze (P:=WX σ) hiS ht
    have hβ:WY ((S'.filter (i < ·)).image (fun j=>j-(i+1))) (t+1-2*i-2) =Vj (t+1-2*i-2):=by
      rw[w7,Finset.image_empty];ext x;simp[Vj,WY,XO]
    have h1:_b.filter (fun σ:_e (Fin n)=>Vd (WX σ) (WY (insert i S') (t+1))) =_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve (WY S' (2*i)) Vl) (Vj (t+1-2*i-2)))):=by
      ext σ;simp only[_a,_g,true_and];have:=(hd σ).2;rwa[z2,hβ] at this
    have h2:_b.filter (fun σ:_e (Fin n)=>Vd (WX σ) (WY S' (t+1))) =_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve (WY S' (2*i)) Vk) (Vj (t+1-2*i-2)))):=by
      ext σ;simp only[_a,_g,true_and];have:=(hd σ).1;rwa[z2,hβ] at this
    rw[h1,h2];have v3:=(hbf (n:=n) (WY S' (2*i)) (Vj (t+1-2*i-2))).2
    have h5:(3:ℝ)*((_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve (WY S' (2*i)) Vl) (Vj (t+1-2*i-2))))).card:ℝ) +((_b.filter (fun σ:_e (Fin n) =>WF (WY S' (2*i)) (Vj (t+1-2*i-2)) (WX σ))).card:ℝ) <=(3:ℝ)*((_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve (WY S' (2*i)) Vk) (Vj (t+1-2*i-2))))).card:ℝ):=by
      exact_mod_cast v3
    linarith
  · rw[_ac ht,_bs,Zt hiS (by omega),sub_self]
 have htel:(1/3:ℝ)*∑ i∈S,(∑ σ:_e (Fin n),((_n (n+1)).filter (fun b =>WF (WY (S.filter (· < i)) (2*i)) (Vj b) (WX σ))).card:ℝ) /(_o n:ℝ) <=Vg ∅ n-Vg S n:=by
  induction hcard:S.card generalizing S with
  | zero =>
    have hSe:S=∅:=Finset.card_eq_zero.mp hcard;subst hSe;simp
  | succ k ih =>
    have v4:S.Nonempty:=Finset.card_pos.mp (by omega)
    let m:=S.max' v4;have hmS:m∈S:=Finset.max'_mem S v4;let S':=S.erase m
    have z5:S'.card=k:=by rw[Finset.card_erase_of_mem hmS,hcard];omega
    have z4:∀ j∈S',j < m:=fun j hj =>lt_of_le_of_ne (_ca S j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
    have z3:S=insert m S':=(Finset.insert_erase hmS).symm
    have q8:S.filter (· < m)=S':=by
      ext j;simp only[_a,S',_bG]
      exact ⟨fun ⟨hjS,hjm⟩=>⟨_a9 hjm,hjS⟩,fun ⟨hne,hjS⟩=>⟨hjS,lt_of_le_of_ne (_ca S j hjS) hne⟩⟩
    have q9:∀ j∈S',S.filter (· < j)=S'.filter (· < j):=by
      intro j hj;have hjm:j < m:=z4 j hj;ext u;simp only[_a,S',_bG]
      exact ⟨fun ⟨huS,huj⟩=>⟨⟨by omega,huS⟩,huj⟩,fun ⟨⟨_,huS⟩,huj⟩=>⟨huS,huj⟩⟩
    have v1:=q7 S' m z4;have hih:=ih S' z5;rw[z3,Finset.sum_insert (Finset.notMem_erase m S),← z3,q8]
    have w6:∑ i∈S',(∑ σ:_e (Fin n),((_n (n+1)).filter (fun b =>WF (WY (S.filter (· < i)) (2*i)) (Vj b) (WX σ))).card:ℝ) /(_o n:ℝ) =∑ i∈S',(∑ σ:_e (Fin n),((_n (n+1)).filter (fun b =>WF (WY (S'.filter (· < i)) (2*i)) (Vj b) (WX σ))).card:ℝ) /(_o n:ℝ):=_l rfl fun j hj=>by rw[q9 j hj]
    rw[w6,mul_add];rw[← z3] at v1;linarith
 have h4:2*Vw n<=Vg S n:=(q2 (S∪_n n) Finset.subset_union_right).trans
    (q1 S (S∪_n n) Finset.subset_union_left)
 rw[hμ_LIS_eq];linarith
lemma Ww (q:ℝ):∑ b:Bool,Vr q b=1:=by
 simp[Vr]
lemma XJ {m:ℕ} (q:ℝ):∑ v:Fin m->Bool,WK q v=1:=by
 unfold WK
 rw[← _aL (fun (_:Fin m) (b:Bool)=>Vr q b)]
 simp[Vr]
lemma YK {m:ℕ} {q:ℝ} (hq0:0<=q) (hq1:q<=1) (v:Fin m->Bool):
  0<=WK q v:=by
 refine _aT fun i _=>?_
 unfold Vr;split_ifs <;> linarith
lemma Xl {m:ℕ} (q:ℝ) (v:Fin (m+1)->Bool):
  WK q v=Vr q (v 0)*WK q (fun i=>v i.succ):=by
 unfold WK;rw[Fin.prod_univ_succ]
lemma YZ (α p:ℝ) (hstat:(1-α)^2*p=α^2) (f:Bool×Bool->ℝ):
  ∑ b:Bool,∑ l:Bool,∑ w:Bool,Vr α b*Vr α l*Vr p w*f (Wo b l w) =
  ∑ b':Bool,∑ l':Bool,Vr α b'*Vr α l'*f (b',l'):=by
 simp only[Fintype.sum_bool,Wo,Vr,if_true,Bool.false_eq_true,if_false]
 linear_combination (f (true,true)-f (false,false))*hstat
lemma Xm:∀ {m:ℕ} (α p:ℝ),(1-α)^2*p=α^2 ->∀ (f:(Fin m->Bool)×Bool->ℝ),∑ bot:Fin m->Bool,∑ l:Bool,∑ row:Fin m->Bool,WK α bot*Vr α l*WK p row*f (WL bot l row) =∑ top:Fin m->Bool,∑ r:Bool,WK α top*Vr α r*f (top,r)
 | 0,α,p,_,f=>by
   have q2:∀ v:Fin 0->Bool,v=Fin.elim0:=fun v=>funext fun i=>Fin.elim0 i
   simp only[Fintype.sum_unique,WK,Finset.univ_eq_empty,Finset.prod_empty,_aV,_aW,WL]
   refine _l rfl fun l _=>?_
   congr 2
 | m+1,α,p,hstat,f=>by
   let e:=(Fin.consEquiv (fun _:Fin (m+1)=>Bool)).symm
   have q0:∀ (F:(Fin (m+1)->Bool)->ℝ),∑ v:Fin (m+1)->Bool,F v =∑ b0:Bool,∑ v':Fin m->Bool,F (_M b0 v'):=by
    intro F
    rw[← (Fin.consEquiv (fun _:Fin (m+1)=>Bool)).sum_comp,_a1]
    rfl
   rw[q0]
   simp_rw[q0 (fun row:Fin (m+1)->Bool=>_)]
   have q1:∀ (b0:Bool) (bot':Fin m->Bool) (l:Bool) (w0:Bool) (row':Fin m->Bool),WK α (_M b0 bot')*Vr α l*WK p (_M w0 row') *f (WL (_M b0 bot') l (_M w0 row')) =(Vr α b0*Vr α l*Vr p w0) *(WK α bot'*WK p row' *f (_M (Wo b0 l w0).1 (WL bot' (Wo b0 l w0).2 row').1,(WL bot' (Wo b0 l w0).2 row').2)):=by
    intro b0 bot' l w0 row';rw[Xl,Xl];simp only[Fin.cons_zero,Fin.cons_succ,WL];ring
   simp_rw[q1]
   calc
    ∑ b0:Bool,∑ bot':Fin m->Bool,∑ l:Bool,∑ w0:Bool,∑ row':Fin m->Bool,(Vr α b0*Vr α l*Vr p w0) *(WK α bot'*WK p row' *f (_M (Wo b0 l w0).1 (WL bot' (Wo b0 l w0).2 row').1,(WL bot' (Wo b0 l w0).2 row').2))
     = ∑ b0:Bool,∑ l:Bool,∑ w0:Bool,Vr α b0*Vr α l*Vr p w0 *(∑ bot':Fin m->Bool,∑ row':Fin m->Bool,WK α bot'*WK p row' *f (_M (Wo b0 l w0).1 (WL bot' (Wo b0 l w0).2 row').1,(WL bot' (Wo b0 l w0).2 row').2)):=by
      refine _l rfl fun b0 _=>?_
      rw[_6]
      refine _l rfl fun l _=>?_
      rw[_6]
      refine _l rfl fun w0 _=>?_
      rw[_x]
      refine _l rfl fun bot' _=>?_
      rw[_x]
    _ = ∑ t0:Bool,∑ l':Bool,Vr α t0*Vr α l' *(∑ bot':Fin m->Bool,∑ row':Fin m->Bool,WK α bot'*WK p row' *f (_M t0 (WL bot' l' row').1,(WL bot' l' row').2)):=YZ α p hstat (fun p' =>∑ bot':Fin m->Bool,∑ row':Fin m->Bool,WK α bot'*WK p row' *f (_M p'.1 (WL bot' p'.2 row').1,(WL bot' p'.2 row').2))
    _ = ∑ t0:Bool,Vr α t0 *(∑ bot':Fin m->Bool,∑ l':Bool,∑ row':Fin m->Bool,WK α bot'*Vr α l'*WK p row' *f (_M t0 (WL bot' l' row').1,(WL bot' l' row').2)):=by
      refine _l rfl fun t0 _=>?_
      rw[_6 (f:=fun (bot':Fin m->Bool) (l':Bool)=>_),_x]
      refine _l rfl fun l' _=>?_
      rw[_x,_x]
      refine _l rfl fun bot' _=>?_
      rw[_x,_x]
      refine _l rfl fun row' _=>by ring
    _ = ∑ t0:Bool,Vr α t0 *(∑ top':Fin m->Bool,∑ r:Bool,WK α top'*Vr α r*f (_M t0 top',r)):=by
      refine _l rfl fun t0 _=>?_
      congr 1
      exact Xm α p hstat (fun q=>f (_M t0 q.1,q.2))
    _ = ∑ t0:Bool,∑ top':Fin m->Bool,∑ r:Bool,WK α (_M t0 top')*Vr α r*f (_M t0 top',r):=by
      refine _l rfl fun t0 _=>?_
      rw[_x]
      refine _l rfl fun top' _=>?_
      rw[_x]
      refine _l rfl fun r _=>?_
      rw[Xl];simp only[Fin.cons_zero,Fin.cons_succ];ring
lemma Z4:∀ {k m:ℕ} (α p:ℝ),(1-α)^2*p=α^2 ->∀ (f:(Fin m->Bool)->ℝ),∑ bot:Fin m->Bool,∑ left:Fin k->Bool,∑ grid:Fin k->Fin m->Bool,WK α bot*WK α left*(∏ j:Fin k,WK p (grid j)) *f (Wp bot left grid).1 =∑ top:Fin m->Bool,WK α top*f top
 | 0,m,α,p,_,f=>by
   simp only[Fintype.sum_unique,WK,Finset.univ_eq_empty,Finset.prod_empty,_aW,Wp]
 | k+1,m,α,p,hstat,f=>by
   have q0:∀ (F:(Fin (k+1)->Bool)->ℝ),∑ v:Fin (k+1)->Bool,F v =∑ l0:Bool,∑ v':Fin k->Bool,F (_M l0 v'):=by
    intro F
    rw[← (Fin.consEquiv (fun _:Fin (k+1)=>Bool)).sum_comp,_a1]
    rfl
   have q1:∀ (F:(Fin (k+1)->Fin m->Bool)->ℝ),∑ g:Fin (k+1)->Fin m->Bool,F g =∑ r0:Fin m->Bool,∑ g':Fin k->Fin m->Bool,F (_M r0 g'):=by
    intro F
    rw[← (Fin.consEquiv (fun _:Fin (k+1)=>Fin m->Bool)).sum_comp,_a1]
    rfl
   simp_rw[q0,q1]
   have q3:∀ bot l0 left' r0 grid',WK α bot*WK α (_M l0 left') *(∏ j:Fin (k+1),WK p ((_M r0 grid':Fin (k+1)->Fin m->Bool) j)) *f (Wp bot (_M l0 left') (_M r0 grid')).1 =(WK α bot*Vr α l0*WK p r0) *(WK α left'*(∏ j:Fin k,WK p (grid' j)) *f (Wp (WL bot l0 r0).1 left' grid').1):=by
    intro bot l0 left' r0 grid';rw[Xl,Fin.prod_univ_succ];simp only[Fin.cons_zero,Fin.cons_succ,Wp];ring
   simp_rw[q3]
   calc
    ∑ bot:Fin m->Bool,∑ l0:Bool,∑ left':Fin k->Bool,∑ r0:Fin m->Bool,∑ grid':Fin k->Fin m->Bool,(WK α bot*Vr α l0*WK p r0) *(WK α left'*(∏ j:Fin k,WK p (grid' j)) *f (Wp (WL bot l0 r0).1 left' grid').1)
     = ∑ bot:Fin m->Bool,∑ l0:Bool,∑ r0:Fin m->Bool,WK α bot*Vr α l0*WK p r0 *(∑ left':Fin k->Bool,∑ grid':Fin k->Fin m->Bool,WK α left'*(∏ j:Fin k,WK p (grid' j)) *f (Wp (WL bot l0 r0).1 left' grid').1):=by
      refine _l rfl fun bot _=>_l rfl fun l0 _=>?_
      rw[_6]
      refine _l rfl fun r0 _=>?_
      rw[_x]
      refine _l rfl fun left' _=>?_
      rw[_x]
    _ = ∑ top1:Fin m->Bool,∑ r:Bool,WK α top1*Vr α r *(∑ left':Fin k->Bool,∑ grid':Fin k->Fin m->Bool,WK α left'*(∏ j:Fin k,WK p (grid' j)) *f (Wp top1 left' grid').1):=Xm α p hstat (fun q =>∑ left':Fin k->Bool,∑ grid':Fin k->Fin m->Bool,WK α left'*(∏ j:Fin k,WK p (grid' j)) *f (Wp q.1 left' grid').1)
    _ = ∑ top1:Fin m->Bool,∑ left':Fin k->Bool,∑ grid':Fin k->Fin m->Bool,WK α top1*WK α left'*(∏ j:Fin k,WK p (grid' j)) *f (Wp top1 left' grid').1:=by
      refine _l rfl fun top1 _=>?_
      rw[← _an]
      have q2:∑ r:Bool,WK α top1*Vr α r=WK α top1:=by
       rw[← _x,Ww,_aW]
      rw[q2,_x]
      refine _l rfl fun left' _=>?_
      rw[_x]
      refine _l rfl fun grid' _=>by ring
    _ = ∑ top:Fin m->Bool,WK α top*f top:=Z4 α p hstat f
lemma Xn:∀ {m:ℕ} (bot:Fin m->Bool) (l:Bool) (row:Fin m->Bool)
  (h0:ℕ->ℕ) (h1:ℕ->ℕ),
  (∀ (i:ℕ) (hi:i < m),h0 (i+1)=h0 i+if bot ⟨i,hi⟩ then 1 else 0) ->
  h1 0=h0 0+(if l then 1 else 0) ->
  (∀ (i:ℕ) (hi:i < m),h1 (i+1) =max (max (h1 i) (h0 (i+1))) (h0 i+if row ⟨i,hi⟩ then 1 else 0)) ->
  (∀ (i:ℕ) (hi:i < m),h1 (i+1)=h1 i+if (WL bot l row).1 ⟨i,hi⟩ then 1 else 0) /\
  h1 m=h0 m+if (WL bot l row).2 then 1 else 0
 | 0,_,l,_,h0,h1,_,hinit,_=>by
   refine ⟨fun i hi=>by omega,?_⟩
   exact hinit
 | m+1,bot,l,row,h0,h1,hh0,hinit,hrec=>by
   have q3:h0 1=h0 0+if bot 0 then 1 else 0:=hh0 0 (Nat.zero_lt_succ m)
   have q2:h1 1=max (max (h1 0) (h0 1)) (h0 0+if row 0 then 1 else 0):=hrec 0 (Nat.zero_lt_succ m)
   have q1:h1 1=h1 0+if (Wo (bot 0) l (row 0)).1 then 1 else 0:=by
     rw[q2,q3,hinit]
     cases hbot:bot 0 <;> cases l <;> cases hrow:row 0 <;>
      simp only[Wo,if_true,Bool.false_eq_true,if_false] <;> omega
   have q0:h1 1=h0 1+if (Wo (bot 0) l (row 0)).2 then 1 else 0:=by
     rw[q2,q3,hinit]
     cases hbot:bot 0 <;> cases l <;> cases hrow:row 0 <;>
      simp only[Wo,if_true,Bool.false_eq_true,if_false] <;> omega
   have ih:=Xn (fun i:Fin m=>bot i.succ) (Wo (bot 0) l (row 0)).2
     (fun i:Fin m=>row i.succ) (fun i=>h0 (i+1)) (fun i=>h1 (i+1))
     (fun i hi=>by simpa using hh0 (i+1) (Nat.succ_lt_succ hi))
     q0
     (fun i hi=>by simpa using hrec (i+1) (Nat.succ_lt_succ hi))
   refine ⟨fun i hi=>?_,?_⟩
   · cases i with
     | zero =>
       simpa only [WL,Fin.mk_zero,Fin.cons_zero] using q1
     | succ i' =>
       have q4:(⟨i'+1,hi⟩:Fin (m+1))=(⟨i',Nat.lt_of_succ_lt_succ hi⟩:Fin m).succ:=rfl;rw[q4];simpa only [WL,Fin.cons_succ] using ih.1 i' (Nat.lt_of_succ_lt_succ hi)
   · exact ih.2
lemma Y0:∀ {k m:ℕ} (bot:Fin m->Bool) (left:Fin k->Bool)
  (grid:Fin k->Fin m->Bool),
  (∀ (i:ℕ) (hi:i < m),Vz bot left grid k (i+1) _X hi =Vz bot left grid k i _X (by omega) +if (Wp bot left grid).1 ⟨i,hi⟩ then 1 else 0) /\
  Vz bot left grid k m _X _X =(∑ j:Fin k,if left j then 1 else 0) +(∑ i:Fin m,if (Wp bot left grid).1 i then 1 else 0)
 | 0,m,bot,left,grid=>by
   have q4:∀ (i:ℕ) (hi:i < m),Vz bot left grid 0 (i+1) _X hi =Vz bot left grid 0 i _X (by omega)+if bot ⟨i,hi⟩ then 1 else 0:=by
     intro i hi;simp[Vz]
   refine ⟨fun i hi=>q4 i hi,?_⟩
   simp only[Wp,Finset.univ_eq_empty,Finset.sum_empty,_b4]
   have aux:∀ (r:ℕ) (hr:r<=m),Vz bot left grid 0 r _X hr =∑ i:Fin m,if i.1<r then (if bot i then 1 else 0) else 0:=by
     intro r
     induction r with
     | zero=>intro _;simp[Vz]
     | succ r ih =>
       intro hr
       rw[Vz,ih (by omega)]
       have:(∑ i:Fin m,if i.1<r+1 then (if bot i then 1 else 0) else 0) =(∑ i:Fin m,if i.1<r then (if bot i then 1 else 0) else 0) +(if bot ⟨r,hr⟩ then 1 else 0):=by
        have q3:(if bot ⟨r,hr⟩ then 1 else 0) =∑ i:Fin m,if i=⟨r,hr⟩ then (if bot i then 1 else 0) else 0:=by
          simp
        rw[q3,← _5]
        refine _l rfl fun i _=>?_
        by_cases hir:i.1<r
        · have hne:i≠⟨r,hr⟩:=fun h=>by rw[h] at hir;dsimp only at hir;omega
          simp[hir,hne,show i.1<r+1 by omega]
        · by_cases heq:i=⟨r,hr⟩
          · subst heq;simp
          · have hge:¬ (i.1<r+1):=by
             have:i.1≠r:=fun h=>heq (_K h)
             omega
            simp[hir,heq,hge]
       exact this.symm
   rw[aux m _X]
   refine _l rfl fun i _=>by rw[_U i.isLt];rfl
 | k+1,m,bot,left,grid=>by
   let r1:=WL bot (left 0) (grid 0)
   have q5:=Xn bot (left 0) (grid 0)
     (fun i=>if hi:i<=m then Vz bot left grid 0 i (_bz _) hi else 0)
     (fun i=>if hi:i<=m then Vz bot left grid 1 i (Nat.succ_le_succ (_bz _)) hi else 0)
     (fun i hi=>by
      have hi1:i+1<=m:=Nat.succ_le_of_lt hi;simp only[_V hi1,_V (Nat.le_of_lt hi),Vz])
     (by simp only[_V (_bz m),Vz];rfl)
     (fun i hi=>by
      have hi1:i+1<=m:=Nat.succ_le_of_lt hi;simp only[_V hi1,_V (Nat.le_of_lt hi),Vz];rfl)
   let q1:Fin k->Bool:=fun j=>left j.succ
   let q2:Fin k->Fin m->Bool:=fun j=>grid j.succ
   have q0:∀ (j i:ℕ) (hj:j<=k) (hi:i<=m),Vz bot left grid (j+1) i (Nat.succ_le_succ hj) hi =(if left 0 then 1 else 0)+Vz r1.1 q1 q2 j i hj hi:=by
     intro j
     induction j with
     | zero =>
       intro i
       induction i with
       | zero=>intro _ _;simp only[Vz,_b4,_bY];rfl
       | succ i ihi =>
          intro hj hi;have hi1:i+1<=m:=hi;have h1:=q5.1 i hi;simp only[_V hi1,_V (Nat.le_of_lt hi)] at h1
          rw[h1,ihi hj (by omega)]
          simp only[Vz,r1];omega
     | succ j ihj =>
       intro i
       induction i with
       | zero =>
          intro hj hi
          simp only[Vz,ihj 0 (by omega) hi,q1,Fin.succ_mk]
          omega
       | succ i ihi =>
          intro hj hi
          simp only[Vz,ihi hj (by omega),ihj (i+1) (by omega) hi,ihj i (by omega) (by omega),q2,Fin.succ_mk]
          omega
   have ih:=Y0 r1.1 q1 q2
   refine ⟨fun i hi=>?_,?_⟩
   · have h1:=q0 k (i+1) _X hi
     have h2:=q0 k i _X (by omega)
     have h3:=ih.1 i hi;rw[h1,h2,h3,← add_assoc];rfl
   · have h1:=q0 k m _X _X
     have h2:=ih.2;rw[h1,h2,Fin.sum_univ_succ,← add_assoc];rfl
lemma XY {k m:ℕ} (bot:Fin m->Bool) (left:Fin k->Bool) (grid:Fin k->Fin m->Bool)
  {j i:ℕ} (hj:j<=k) (hi:i < m):
  Vz bot left grid j i hj (by omega)<=Vz bot left grid j (i+1) hj hi:=by
 cases j with
 | zero=>simp[Vz]
 | succ j =>
   simp only[Vz];exact _ak (le_max_left _ _) (le_max_left _ _)
lemma XZ {k m:ℕ} (bot:Fin m->Bool) (left:Fin k->Bool) (grid:Fin k->Fin m->Bool)
  {j i:ℕ} (hj:j<k) (hi:i<=m):
  Vz bot left grid j i (by omega) hi<=Vz bot left grid (j+1) i hj hi:=by
 cases i with
 | zero=>simp[Vz]
 | succ i =>
   simp only[Vz];exact _ak (le_max_right _ _) (le_max_left _ _)
lemma Wx {k m:ℕ} (bot:Fin m->Bool) (left:Fin k->Bool) (grid:Fin k->Fin m->Bool)
  {j₁ j₂ i₁ i₂:ℕ} (hj:j₁<=j₂) (hj2:j₂<=k) (hi:i₁<=i₂) (hi2:i₂<=m):
  Vz bot left grid j₁ i₁ (hj.trans hj2) (hi.trans hi2)<=Vz bot left grid j₂ i₂ hj2 hi2:=by
 have h1:∀ d j₁ (h:j₁+d<=k),Vz bot left grid j₁ i₁ (by omega) (hi.trans hi2) <=Vz bot left grid (j₁+d) i₁ h (hi.trans hi2):=by
  intro d
  induction d with
  | zero=>intro j₁ _;exact _X
  | succ d ih =>
    intro j₁ h
    exact _ak (ih j₁ (by omega)) (XZ bot left grid (by omega) _)
 have h2:∀ d i₁ (h:i₁+d<=m),Vz bot left grid j₂ i₁ hj2 (by omega) <=Vz bot left grid j₂ (i₁+d) hj2 h:=by
  intro d
  induction d with
  | zero=>intro i₁ _;exact _X
  | succ d ih =>
    intro i₁ h
    exact _ak (ih i₁ (by omega)) (XY bot left grid hj2 (by omega))
 obtain ⟨d1,rfl⟩:=Nat.exists_eq_add_of_le hj;obtain ⟨d2,rfl⟩:=Nat.exists_eq_add_of_le hi;exact (h1 d1 j₁ hj2).trans (h2 d2 i₁ hi2)
lemma Xo {k m r:ℕ} (bot:Fin m->Bool) (left:Fin k->Bool)
  (grid:Fin k->Fin m->Bool)
  (f:Fin r->Fin k×Fin m)
  (hocc:∀ t,grid (f t).1 (f t).2=true)
  (hx:∀ t₁ t₂,t₁<t₂->(f t₁).2<(f t₂).2)
  (hy:∀ t₁ t₂,t₁<t₂->(f t₁).1<(f t₂).1):
  r<=Vz bot left grid k m _X _X:=by
 have aux:∀ (s:ℕ) (hs:s<=r),∀ (j i:ℕ) (hj:j<=k) (hi:i<=m),(∀ t:Fin r,t.1<s->(f t).1.1<j/\(f t).2.1 < i) ->s<=Vz bot left grid j i hj hi:=by
  intro s
  induction s with
  | zero=>intro _ _ _ _ _ _;exact _bz _
  | succ s ih =>
    intro hs j i hj hi hlt;let last:Fin r:=⟨s,hs⟩;have q1:=hlt last (Nat.lt_succ_self s)
    have q3:s<=Vz bot left grid (f last).1.1 (f last).2.1
      (Nat.le_of_lt (f last).1.isLt) (Nat.le_of_lt (f last).2.isLt):=by
     refine ih (by omega) _ _ _ _ fun t ht=>?_
     have q0:t<last:=_z.mpr ht;exact ⟨_z.mp (hy t last q0),_z.mp (hx t last q0)⟩
    have q2:Vz bot left grid (f last).1.1 (f last).2.1
       (Nat.le_of_lt (f last).1.isLt) (Nat.le_of_lt (f last).2.isLt)+1 <=
      Vz bot left grid ((f last).1.1+1) ((f last).2.1+1) (f last).1.isLt (f last).2.isLt:=by
     have q4:grid ⟨(f last).1.1,(f last).1.isLt⟩ ⟨(f last).2.1,(f last).2.isLt⟩=true:=by
      simpa only [Fin.eta] using hocc last
     simp only[Vz,q4,if_true];exact le_max_right _ _
    have q5:=Wx bot left grid q1.1 hj q1.2 hi;exact _ak (Nat.succ_le_succ q3) (q2.trans q5)
 exact aux r _X k m _X _X fun t _=>⟨(f t).1.isLt,(f t).2.isLt⟩
theorem YL (m:ℕ) (p:ℝ) (hp0:0<=p) (hp1:p<=1)
  (lis:(Fin m->Fin m->Bool)->ℕ)
  (hlis:∀ (bot left:Fin m->Bool) (grid:Fin m->Fin m->Bool),lis grid<=Vz bot left grid m m _X _X):
  ∑ grid:Fin m->Fin m->Bool,(∏ j:Fin m,WK p (grid j))*(lis grid:ℝ) <=2*(m:ℝ)*_m p:=by
 let s:=_m p;have hs0:0<=s:=_aO p;let α:ℝ:=s/(1+s)
 have q6:0<1+s:=by linarith
 have hα0:0<=α:=_a8 hs0 (_p q6)
 have hα1:α<=1:=by
  rw[_bQ q6];linarith
 have z0:(1-α)^2*p=α^2:=by
  have h1:1-α=1/(1+s):=by
   dsimp only[α];field_simp[_D q6];ring
  rw[h1];have hsq:s^2=p:=_bh hp0;dsimp only[α];field_simp[_D q6];linarith
 have q0:∑ top:Fin m->Bool,WK α top*(∑ i:Fin m,if top i then (1:ℝ) else 0)=(m:ℝ)*α:=by
  simp_rw[_x];rw[_6]
  have q8:∀ i:Fin m,∑ top:Fin m->Bool,WK α top*(if top i then (1:ℝ) else 0)=α:=by
   intro i
   have q9:∀ top:Fin m->Bool,WK α top*(if top i then (1:ℝ) else 0) =∏ j:Fin m,(if j=i then (if top j then α else 0) else Vr α (top j)):=by
    intro top;unfold WK
    cases hti:top i
    · simp only[Bool.false_eq_true,if_false,_bs]
      symm
      refine Finset.prod_eq_zero (_g i) ?_
      simp[hti]
    · simp only[if_true,_aW]
      refine _af rfl fun j _=>?_
      by_cases hji:j=i
      · subst hji;simp[hti,Vr]
      · simp[hji]
   simp_rw[q9]
   rw[← _aL (fun j b=>if j=i then (if b then α else 0) else Vr α b)]
   have z1:∏ j:Fin m,(∑ b:Bool,if j=i then (if b then α else 0) else Vr α b) =∏ j:Fin m,(if j=i then α else 1):=by
    refine _af rfl fun j _=>?_
    split_ifs
    · simp
    · exact Ww α
   rw[z1,Finset.prod_ite_eq'];simp
  simp_rw[q8];simp
 have q4:∑ grid:Fin m->Fin m->Bool,(∏ j:Fin m,WK p (grid j))*(lis grid:ℝ) <=∑ bot:Fin m->Bool,∑ left:Fin m->Bool,∑ grid:Fin m->Fin m->Bool,WK α bot*WK α left*(∏ j:Fin m,WK p (grid j)) *(Vz bot left grid m m _X _X:ℝ):=by
  have z3:∑ grid:Fin m->Fin m->Bool,(∏ j:Fin m,WK p (grid j))*(lis grid:ℝ) =∑ bot:Fin m->Bool,∑ left:Fin m->Bool,∑ grid:Fin m->Fin m->Bool,WK α bot*WK α left*(∏ j:Fin m,WK p (grid j)) *(lis grid:ℝ):=by
   have q7:∑ bot:Fin m->Bool,WK α bot=1:=XJ α
   calc
    ∑ grid:Fin m->Fin m->Bool,(∏ j:Fin m,WK p (grid j))*(lis grid:ℝ)
      = (∑ bot:Fin m->Bool,WK α bot) *((∑ left:Fin m->Bool,WK α left) *(∑ grid:Fin m->Fin m->Bool,(∏ j:Fin m,WK p (grid j))*(lis grid:ℝ))):=by
        rw[q7,_aV,_aV]
    _ = ∑ bot:Fin m->Bool,∑ left:Fin m->Bool,∑ grid:Fin m->Fin m->Bool,WK α bot*WK α left*(∏ j:Fin m,WK p (grid j)) *(lis grid:ℝ):=by
        rw[_an]
        refine _l rfl fun bot _=>?_
        rw[_an,_x]
        refine _l rfl fun left _=>?_
        rw[_x,_x]
        refine _l rfl fun grid _=>by ring
  rw[z3]
  refine _y fun bot _=>_y fun left _ =>_y fun grid _=>?_
  have hw:0<=WK α bot*WK α left*(∏ j:Fin m,WK p (grid j)):=_Q (_Q (YK hα0 hα1 bot) (YK hα0 hα1 left))
    (_aT fun j _=>YK hp0 hp1 (grid j))
  exact _h (_a7.mpr (hlis bot left grid)) hw
 have q5:∑ bot:Fin m->Bool,∑ left:Fin m->Bool,∑ grid:Fin m->Fin m->Bool,WK α bot*WK α left*(∏ j:Fin m,WK p (grid j)) *(Vz bot left grid m m _X _X:ℝ) =2*(m:ℝ)*α:=by
  have z2:∀ bot left grid,(Vz bot left grid m m _X _X:ℝ) =(∑ j:Fin m,if left j then (1:ℝ) else 0) +(∑ i:Fin m,if (Wp bot left grid).1 i then (1:ℝ) else 0):=by
   intro bot left grid;rw[(Y0 bot left grid).2];push_cast;rfl
  simp_rw[z2,mul_add,_5]
  have q1:∑ bot:Fin m->Bool,∑ left:Fin m->Bool,∑ grid:Fin m->Fin m->Bool,WK α bot*WK α left*(∏ j:Fin m,WK p (grid j)) *(∑ j:Fin m,if left j then (1:ℝ) else 0)=(m:ℝ)*α:=by
   have q3:∑ grid:Fin m->Fin m->Bool,∏ j:Fin m,WK p (grid j)=1:=by
    rw[← _aL (fun (_:Fin m) (row:Fin m->Bool)=>WK p row)]
    simp[XJ]
   calc
    ∑ bot:Fin m->Bool,∑ left:Fin m->Bool,∑ grid:Fin m->Fin m->Bool,WK α bot*WK α left*(∏ j:Fin m,WK p (grid j)) *(∑ j:Fin m,if left j then (1:ℝ) else 0)
      = (∑ bot:Fin m->Bool,WK α bot) *((∑ left:Fin m->Bool,WK α left*(∑ j:Fin m,if left j then (1:ℝ) else 0)) *(∑ grid:Fin m->Fin m->Bool,∏ j:Fin m,WK p (grid j))):=by
        rw[_an]
        refine _l rfl fun bot _=>?_
        rw[_an,_x]
        refine _l rfl fun left _=>?_
        rw[_x,_x]
        refine _l rfl fun grid _=>by ring
    _ = (m:ℝ)*α:=by rw[XJ,q0,q3,_aV,_aW]
  have q2:∑ bot:Fin m->Bool,∑ left:Fin m->Bool,∑ grid:Fin m->Fin m->Bool,WK α bot*WK α left*(∏ j:Fin m,WK p (grid j)) *(∑ i:Fin m,if (Wp bot left grid).1 i then (1:ℝ) else 0)=(m:ℝ)*α:=by
   rw[Z4 α p z0 (fun top=>∑ i:Fin m,if top i then (1:ℝ) else 0)]
   exact q0
  rw[q1,q2];ring
 have hα_le_s:α<=s:=by
  dsimp only[α]
  exact div_le_self hs0 (by linarith)
 calc
  ∑ grid:Fin m->Fin m->Bool,(∏ j:Fin m,WK p (grid j))*(lis grid:ℝ)
   <= 2*(m:ℝ)*α:=q4.trans_eq q5
  _ <= 2*(m:ℝ)*s:=by
    have hm0:(0:ℝ)<=2*(m:ℝ):=by positivity
    exact _h hα_le_s hm0
lemma Z5 {P:Finset (ℕ×ℕ)} {b₁ b₂:ℕ} (hle:b₁<=b₂)
  (h:Vd P (Vj b₂)):Vd P (Vj b₁):=by
 have heq:∀ k,Vj k=WY ∅ k:=fun k=>by
  ext x;simp[Vj,WY,XO]
 rw[heq] at h ⊢;exact ZL hle h
lemma Zu {P:Finset (ℕ×ℕ)} {S:Finset ℕ} {r t:ℕ}
   (hS:∀ i∈S,i<r) (ht:2*r<=t):
   Vd P (WY S (t+1))↔∃ q∈P,Vd (SW P q) (WY S t):=by
 have q1:WY S (t+1) (Fin.last t)=Fin.last t:=by
   ext;simp only[WY,_Z.coe_toPerm,XO,Fin.val_last]
   have q2:t/2∉S:=fun hm=>by have:=hS _ hm;omega
   simp[q2]
 have q0:∀ i:Fin t,(WY S (t+1) i.castSucc).1=(WY S t i).1:=by
   intro i;simp only[WY,_Z.coe_toPerm,XO,Fin.val_castSucc]
   by_cases hmem:i.1/2∈S
   · have hilt:i.1/2<r:=hS _ hmem
     simp only[_U hmem]
     by_cases he:i.1 % 2=0
     · have hi1:i.1+1<t:=by omega
       have hi2:i.1+1<t+1:=by omega
       simp only[_U he,_V hi1,_V hi2]
     · simp only[_ac he]
   · simp only[_ac hmem]
     rfl
 constructor
 · rintro ⟨f,hfP,hfx,hfy⟩
   refine ⟨f (Fin.last t),hfP _,fun i=>f i.castSucc,fun i=>?_,fun i j hij=>hfx _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij),fun i j=>?_⟩
   · simp only[SW,_a]
     refine ⟨hfP _,hfx _ _ (Fin.castSucc_lt_last i),(hfy _ _).mp ?_⟩
     rw[_z,q1,q0 i];simp only[Fin.val_last];exact (WY S t i).isLt
   · rw[← hfy i.castSucc j.castSucc,_z,_z,q0 i,q0 j]
 · rintro ⟨q,hqP,f,hfSW,hfx,hfy⟩
   let g:Fin (t+1)->ℕ×ℕ:=Fin.snoc (α:=fun _=>ℕ×ℕ) f q
   refine ⟨g,fun i=>?_,fun i j hij=>?_,fun i j=>?_⟩
   · refine Fin.lastCases ?_ (fun i'=>?_) i
     · simpa[g] using hqP
     · simpa[g] using (_a.mp (hfSW i')).1
   · refine Fin.lastCases (fun h=>?_) (fun j' h=>?_) j hij
     · refine Fin.lastCases (fun h'=>_0 h' (_4 _)) (fun i' _=>?_) i h
       simpa[g] using (_a.mp (hfSW i')).2.1
     · refine Fin.lastCases (fun h'=>_0 h' (_bX.mpr (Fin.le_last _))) (fun i' h'=>?_) i h
       simpa[g] using hfx i' j' (Fin.castSucc_lt_castSucc_iff.mp h')
   · refine Fin.lastCases ?_ (fun j'=>?_) j
     · refine Fin.lastCases ?_ (fun i'=>?_) i
       · simp[g]
       · simp only[g,Fin.snoc_castSucc,Fin.snoc_last]
         have h1:WY S (t+1) i'.castSucc<WY S (t+1) (Fin.last t):=by
          rw[_z,q1,q0 i'];simp only[Fin.val_last];exact (WY S t i').isLt
         have h2:(f i').2<q.2:=(_a.mp (hfSW i')).2.2
         exact ⟨fun _=>h2,fun _=>h1⟩
     · refine Fin.lastCases ?_ (fun i'=>?_) i
       · simp only[g,Fin.snoc_castSucc,Fin.snoc_last]
         have h1:¬ WY S (t+1) (Fin.last t)<WY S (t+1) j'.castSucc:=by
          rw[_z,q1,q0 j'];simp only[Fin.val_last];exact _bX.mpr (Nat.le_of_lt (WY S t j').isLt)
         have h2:¬ q.2<(f j').2:=_bX.mpr (_p (_a.mp (hfSW j')).2.2)
         exact ⟨fun h=>_0 h h1,fun h=>_0 h h2⟩
       · simp only[g,Fin.snoc_castSucc]
         rw[_z,q0 i',q0 j',← _z];exact hfy i' j'
lemma ZG {P:Finset (ℕ×ℕ)} {b:ℕ}:
   Vd P (Vj (b+1))↔∃ q∈P,Vd (NE P q) (Vj b):=by
 constructor
 · rintro ⟨f,hfP,hfx,hfy⟩
   refine ⟨f 0,hfP 0,fun i=>f i.succ,fun i=>?_,fun i j hij=>hfx _ _ (Fin.succ_lt_succ_iff.mpr hij),fun i j=>by
       have:=hfy i.succ j.succ;simpa only [Vj,_e.coe_one,id_eq,Fin.succ_lt_succ_iff] using this⟩
   simp only[NE,_a]
   exact ⟨hfP _,hfx 0 i.succ (Fin.succ_pos i),(hfy 0 i.succ).mp (by
     simp only[Vj,_e.coe_one,id_eq];exact Fin.succ_pos i)⟩
 · rintro ⟨q,hqP,f,hfNE,hfx,hfy⟩
   let g:Fin (b+1)->ℕ×ℕ:=_M (α:=fun _=>ℕ×ℕ) q f
   refine ⟨g,fun i=>?_,fun i j hij=>?_,fun i j=>?_⟩
   · refine Fin.cases (by simpa[g] using hqP) (fun i'=>by simpa[g] using (_a.mp (hfNE i')).1) i
   · refine Fin.cases (fun h=>?_) (fun i' h=>?_) i hij
     · refine Fin.cases (fun h'=>_0 h' (_4 _)) (fun j' _=>?_) j h
       simpa[g] using (_a.mp (hfNE j')).2.1
     · refine Fin.cases (fun h'=>_0 h' (_bX.mpr (Fin.zero_le _))) (fun j' h'=>?_) j h
       simpa[g] using hfx i' j' (Fin.succ_lt_succ_iff.mp h')
   · refine Fin.cases ?_ (fun i'=>?_) i
     · refine Fin.cases (by simp[g]) (fun j'=>?_) j
       simp only[g,Fin.cons_zero,Fin.cons_succ,Vj,_e.coe_one,id_eq]
       exact ⟨fun _=>(_a.mp (hfNE j')).2.2,fun _=>Fin.succ_pos j'⟩
     · refine Fin.cases ?_ (fun j'=>?_) j
       · simp only[g,Fin.cons_zero,Fin.cons_succ,Vj,_e.coe_one,id_eq]
         exact ⟨fun h=>_0 h (_bX.mpr (Fin.zero_le _)),fun h=>_0 h (_bB (_a.mp (hfNE i')).2.2)⟩
       · simp only[g,Fin.cons_succ,Vj,_e.coe_one,id_eq,Fin.succ_lt_succ_iff]
         simpa only [Vj,_e.coe_one,id_eq] using hfy i' j'
lemma Y3 {S:Finset ℕ} {P:Finset (ℕ×ℕ)} {q:ℕ×ℕ} {t:ℕ}:
   t+1<=W8 S P q↔Vd (SW P q) (WY S t):=by
 unfold W8;constructor
 · intro hle
   have q0:Vd (SW P q) (WY S (_a6 (fun k=>Vd (SW P q) (WY S k)) P.card)):=_bE (P:=fun k=>Vd (SW P q) (WY S k)) (_bz _) (XS _ _)
   exact ZL (by omega) q0
 · intro h
   have q1:t<=P.card:=(YV h).trans (_aP _ _)
   have:=_bS (P:=fun k=>Vd (SW P q) (WY S k)) q1 h
   omega
lemma YM {P:Finset (ℕ×ℕ)} {q:ℕ×ℕ} {b:ℕ}:
   b+1<=WM P q↔Vd (NE P q) (Vj b):=by
 unfold WM;constructor
 · intro hle
   have q0:Vd (NE P q) (Vj (_a6 (fun k=>Vd (NE P q) (Vj k)) P.card)):=_bE (P:=fun k=>Vd (NE P q) (Vj k)) (_bz _) (XS _ _)
   exact Z5 (by omega) q0
 · intro h
   have q1:b<=P.card:=(YV h).trans (_aP _ _)
   have:=_bS (P:=fun k=>Vd (NE P q) (Vj k)) q1 h
   omega
lemma X3 {S:Finset ℕ} {r t:ℕ} (hS:∀ i∈S,i<r) (ht:2*r<=t)
   (P:Finset (ℕ×ℕ)) (z:ℕ×ℕ):
   Vd (SW P z) (WY S (t+1))↔∃ q∈SW P z,t+1<=W8 S P q:=by
 rw[Zu hS ht];constructor
 · rintro ⟨q,hq,q0⟩
   refine ⟨q,hq,Y3.mpr (XR ?_ q0)⟩
   intro u hu;simp only[SW,_a] at hu ⊢;exact ⟨hu.1.1,hu.2⟩
 · rintro ⟨q,hq,hlev⟩
   have q0:=Y3.mp hlev
   refine ⟨q,hq,XR ?_ q0⟩
   intro u hu;simp only[SW,_a] at hu hq ⊢;exact ⟨⟨hu.1,Wf hu.2 hq.2⟩,hu.2⟩
lemma Yy {S:Finset ℕ} {r:ℕ} (hS:∀ i∈S,i<r)
  {P:Finset (ℕ×ℕ)} {u v:ℕ×ℕ} (hu:u∈P) (huv:Vs u v)
  (hlev:2*r+1<=W8 S P u):
  W8 S P u+1<=W8 S P v:=by
 rw[Y3]
 have h1:∃ t,W8 S P u=t+1/\2*r<=t:=⟨W8 S P u-1,by omega,by omega⟩
 rcases h1 with ⟨t,ht_eq,ht_ge⟩;rw[ht_eq,X3 hS ht_ge P v]
 exact ⟨u,_a.mpr ⟨hu,huv⟩,by omega⟩
lemma Y4 {S:Finset ℕ} {r:ℕ} (hS:∀ i∈S,i<r)
   {P:Finset (ℕ×ℕ)} {q:ℕ×ℕ} (hlev:2*r+1<=W8 S P q):
   W8 S P q=1+max (2*r) ((SW P q).sup (W8 S P)):=by
 apply le_antisymm
 · by_cases hgt:2*r+1<W8 S P q
   · have q0:2*r<=W8 S P q-2:=by omega
     have q1:Vd (SW P q) (WY S ((W8 S P q-2)+1)):=by
      apply Y3.mp;omega
     rw[X3 hS q0] at q1;rcases q1 with ⟨u,hu,hulev⟩;have hsup:W8 S P u<=(SW P q).sup (W8 S P):=Finset.le_sup hu;omega
   · omega
 · have h1:2*r+1<=W8 S P q:=hlev
   have h2:(SW P q).sup (W8 S P)+1<=W8 S P q:=by
     have q2:(SW P q).sup (W8 S P)<=W8 S P q-1:=by
      refine Finset.sup_le fun u hu=>?_
      have huP:=(_a.mp hu).1;have huq:=(_a.mp hu).2
      by_cases hulev:2*r+1<=W8 S P u
      · have:=Yy hS huP huq hulev;omega
      · omega
     omega
   omega
lemma X4 {S:Finset ℕ} {r:ℕ} (hS:∀ i∈S,i<r)
  {P:Finset (ℕ×ℕ)} {q:ℕ×ℕ} (hq:q∈P) (hlev:2*r+1<=W8 S P q):
  W8 S P q+WM P q-1<=Vm S P:=by
 have q0:∀ (b:ℕ) (q:ℕ×ℕ),q∈P->2*r+1<=W8 S P q ->b+1<=WM P q->W8 S P q+b<=Vm S P:=by
  intro b
  induction b with
  | zero =>
    intro q hq hlev _;rw[_bY,Xy]
    have h1:∃ t,W8 S P q=t+1/\2*r<=t:=⟨W8 S P q-1,by omega,by omega⟩
    rcases h1 with ⟨t,hteq,htge⟩;rw[hteq,Zu hS htge]
    exact ⟨q,hq,Y3.mp (by omega)⟩
  | succ b ih =>
    intro q hq hlev hht;have hne:Vd (NE P q) (Vj (b+1)):=YM.mp hht;rw[ZG] at hne;rcases hne with ⟨u,hu,huNE⟩;have huP:u∈P:=(_a.mp hu).1;have hqu:Vs q u:=(_a.mp hu).2;have q3:W8 S P q+1<=W8 S P u:=Yy hS hq hqu hlev
    have q2:b+1<=WM P u:=by
     rw[YM]
     refine XR ?_ huNE
     intro v hv;simp only[NE,_a] at hv ⊢;exact ⟨hv.1.1,hv.2⟩
    have hres:=ih u huP (by omega) q2
    omega
 have q1:1<=WM P q:=by unfold WM;omega
 have:=q0 (WM P q-1) q hq hlev (by omega)
 omega
lemma X5 {P:Finset (ℕ×ℕ)} {b:ℕ} (z:ℕ×ℕ):
   Vd (NE P z) (Vj (b+1))↔∃ q∈NE P z,b+1<=WM P q:=by
 rw[ZG];constructor
 · rintro ⟨q,hq,hpat⟩
   refine ⟨q,hq,YM.mpr (XR ?_ hpat)⟩
   intro u hu;simp only[NE,_a] at hu ⊢;exact ⟨hu.1.1,hu.2⟩
 · rintro ⟨q,hq,hht⟩
   refine ⟨q,hq,XR ?_ (YM.mp hht)⟩
   intro u hu;simp only[NE,_a] at hu hq ⊢;exact ⟨⟨hu.1,Wf hq.2 hu.2⟩,hu.2⟩
lemma Zv {P:Finset (ℕ×ℕ)} (q:ℕ×ℕ):
   WM P q=1+(NE P q).sup (WM P):=by
 apply le_antisymm
 · by_cases hgt:1<WM P q
   · have q0:Vd (NE P q) (Vj ((WM P q-2)+1)):=by
      apply YM.mp;omega
     rw[X5] at q0;rcases q0 with ⟨u,hu,huht⟩;have hsup:WM P u<=(NE P q).sup (WM P):=Finset.le_sup hu;omega
   · have h1:1<=WM P q:=by unfold WM;omega
     omega
 · have q1:(NE P q).sup (WM P)<=WM P q-1:=by
     refine Finset.sup_le fun u hu=>?_
     have h1:1<=WM P u:=by unfold WM;omega
     have q0:Vd (NE P q) (Vj ((WM P u-1)+1)):=by
      rw[X5];exact ⟨u,hu,by omega⟩
     have hle:(WM P u-1)+1+1<=WM P q:=YM.mpr q0;omega
   have h1:1<=WM P q:=by unfold WM;omega
   omega
lemma Wy {S:Finset ℕ} {r:ℕ} {s:Bool} {P P':Finset (ℕ×ℕ)} {e x:ℕ×ℕ}
   (hdiff:P \ WN e x P=P' \ WN e x P'):
   W8 S P e=W8 S P' e /\
   WM P x=WM P' x /\
   (XQ S r s P e x↔XQ S r s P' e x):=by
 have q0:∀ u:ℕ×ℕ,¬ (Vs e u/\Vs u x)->(u∈P↔u∈P'):=by
   intro u hu
   have h1:u∈P \ WN e x P↔u∈P' \ WN e x P':=by rw[hdiff]
   simp only[_R,WN,_a] at h1
   tauto
 have q9:∀ q:ℕ×ℕ,¬ (Vs e q/\Vs q x) ->(Vs q x\/q=e\/(¬ Vs q x/\¬ Vs e q))->SW P q=SW P' q:=by
   intro q hqNot hq;ext u;simp only[SW,_a]
   have q2:Vs u q->¬ (Vs e u/\Vs u x):=by
     intro huq ⟨heu,hux⟩
     rcases hq with hqx | rfl | ⟨hnx,hne⟩
     · exact hqNot ⟨Wf heu huq,hqx⟩
     · exact _bB heu.1 huq.1
     · exact hne (Wf heu huq)
   constructor
   · rintro ⟨huP,huq⟩;exact ⟨(q0 u (q2 huq)).mp huP,huq⟩
   · rintro ⟨huP',huq⟩;exact ⟨(q0 u (q2 huq)).mpr huP',huq⟩
 have z0:∀ q:ℕ×ℕ,¬ (Vs e q/\Vs q x) ->(Vs e q\/q=x\/(¬ Vs q x/\¬ Vs e q))->NE P q=NE P' q:=by
   intro q hqNot hq;ext u;simp only[NE,_a]
   have q2:Vs q u->¬ (Vs e u/\Vs u x):=by
     intro hqu ⟨heu,hux⟩
     rcases hq with heq | rfl | ⟨hnx,hne⟩
     · exact hqNot ⟨heq,Wf hqu hux⟩
     · exact _bB hqu.1 hux.1
     · exact hnx (Wf hqu hux)
   constructor
   · rintro ⟨huP,hqu⟩;exact ⟨(q0 u (q2 hqu)).mp huP,hqu⟩
   · rintro ⟨huP',hqu⟩;exact ⟨(q0 u (q2 hqu)).mpr huP',hqu⟩
 have q6:∀ q:ℕ×ℕ,SW P q=SW P' q->W8 S P q=W8 S P' q:=by
   intro q hSW;apply le_antisymm
   · have z2:1<=W8 S P q:=by unfold W8;omega
     have q5:=Y3.mp (show (W8 S P q-1)+1<=W8 S P q by omega)
     rw[hSW] at q5;have:=Y3.mpr q5;omega
   · have z2:1<=W8 S P' q:=by unfold W8;omega
     have q5:=Y3.mp (show (W8 S P' q-1)+1<=W8 S P' q by omega)
     rw[← hSW] at q5;have:=Y3.mpr q5;omega
 have q8:∀ q:ℕ×ℕ,NE P q=NE P' q->WM P q=WM P' q:=by
   intro q hNE;apply le_antisymm
   · have z2:1<=WM P q:=by unfold WM;omega
     have q5:=YM.mp (show (WM P q-1)+1<=WM P q by omega)
     rw[hNE] at q5;have:=YM.mpr q5;omega
   · have z2:1<=WM P' q:=by unfold WM;omega
     have q5:=YM.mp (show (WM P' q-1)+1<=WM P' q by omega)
     rw[← hNE] at q5;have:=YM.mpr q5;omega
 have hle:W8 S P e=W8 S P' e:=q6 e (q9 e (fun h=>_4 _ h.1.1) (Or.inr (Or.inl rfl)))
 have hhx:WM P x=WM P' x:=q8 x (z0 x (fun h=>_4 _ h.2.1) (Or.inr (Or.inl rfl)))
 have q3:∀ a b:ℕ×ℕ,WN a b P \ WN e x P=WN a b P' \ WN e x P':=by
   intro a b;ext u;simp only[_R,WN,_a];constructor
   · rintro ⟨⟨huP,hua,hub⟩,hnot⟩
     have q7:¬ (Vs e u/\Vs u x):=fun h=>hnot ⟨huP,h⟩
     exact ⟨⟨(q0 u q7).mp huP,hua,hub⟩,fun h=>q7 h.2⟩
   · rintro ⟨⟨huP',hua,hub⟩,hnot⟩
     have q7:¬ (Vs e u/\Vs u x):=fun h=>hnot ⟨huP',h⟩
     exact ⟨⟨(q0 u q7).mpr huP',hua,hub⟩,fun h=>q7 h.2⟩
 refine ⟨hle,hhx,?_⟩
 have z1:∀ (Q Q':Finset (ℕ×ℕ)),Q \ WN e x Q=Q' \ WN e x Q' ->W8 S Q e=W8 S Q' e ->WM Q x=WM Q' x ->(∀ q:ℕ×ℕ,¬ (Vs e q/\Vs q x)->(Vs q x\/q=e\/(¬ Vs q x/\¬ Vs e q)) ->W8 S Q q=W8 S Q' q) ->(∀ q:ℕ×ℕ,¬ (Vs e q/\Vs q x)->(Vs e q\/q=x\/(¬ Vs q x/\¬ Vs e q)) ->WM Q q=WM Q' q) ->(∀ a b,WN a b Q \ WN e x Q=WN a b Q' \ WN e x Q') ->XQ S r s Q e x->XQ S r s Q' e x:=by
   intro Q Q' hd hle' hhx' hlq hhq hrd ⟨o1,o2,o3,o4,o5,o6⟩
   have q4:∀ q,(q∈Q/\q∉WN e x Q)↔(q∈Q'/\q∉WN e x Q'):=by
     intro q
     have:q∈Q \ WN e x Q↔q∈Q' \ WN e x Q':=by rw[hd]
     simpa only [_R] using this
   have q1:∀ q,q∈Q'->q∉WN e x Q'->¬ (Vs e q/\Vs q x):=fun q hq hn h =>hn (_a.mpr ⟨hq,h⟩)
   refine ⟨by omega,?_,?_,?_,?_,?_⟩
   · intro q hq hqn hqe hqx hqlt
     have hq':=(q4 q).mpr ⟨hq,hqn⟩;have:=o2 q hq'.1 hq'.2 hqe hqx hqlt;have:=hlq q (q1 q hq hqn) (Or.inl hqlt);omega
   · intro q hq hqn hqe hqx hqlt
     have hq':=(q4 q).mpr ⟨hq,hqn⟩;have:=o3 q hq'.1 hq'.2 hqe hqx hqlt;have:=hhq q (q1 q hq hqn) (Or.inl hqlt);omega
   · intro q hq hqn hqe hqx hnx hne
     have hq':=(q4 q).mpr ⟨hq,hqn⟩;have:=o4 q hq'.1 hq'.2 hqe hqx hnx hne;have:=hlq q (q1 q hq hqn) (Or.inr (Or.inr ⟨hnx,hne⟩));have:=hhq q (q1 q hq hqn) (Or.inr (Or.inr ⟨hnx,hne⟩));omega
   · intro e' he' he'n hne hnx hlt hlev hnw
     have z4:=(q4 e').mpr ⟨he',he'n⟩;have hlv:=hlq e' (q1 e' he' he'n) (Or.inl hlt);rw[← hrd e' x]
     exact o5 e' z4.1 z4.2 hne hnx hlt (by omega) hnw
   · intro x' hx' hx'n hne hnx hlt hht hnw
     have z3:=(q4 x').mpr ⟨hx',hx'n⟩;have hhv:=hhq x' (q1 x' hx' hx'n) (Or.inl hlt);rw[← hrd e x']
     exact o6 x' z3.1 z3.2 hne hnx hlt (by omega) hnw
 constructor
 · exact z1 P P' hdiff hle hhx
     (fun q h1 h2=>q6 q (q9 q h1 h2))
     (fun q h1 h2=>q8 q (z0 q h1 h2)) q3
 · exact z1 P' P hdiff.symm hle.symm hhx.symm
     (fun q h1 h2=>(q6 q (q9 q h1 h2)).symm)
     (fun q h1 h2=>(q8 q (z0 q h1 h2)).symm)
     (fun a b=>(q3 a b).symm)
lemma X6 {S:Finset ℕ} {r:ℕ} (hS:∀ i∈S,i<r)
  {s:Bool} {P:Finset (ℕ×ℕ)} {e x:ℕ×ℕ}
  (heP:e∈P) (hxP:x∈P) (hex:Vs e x)
  (hO:XQ S r s P e x)
  (u₁ p₁ u₂ p₂ v₁ p₃ v₂:ℕ×ℕ) (oa:Option (ℕ×ℕ))
  (hQ_eq:WN e x P =oa.toFinset∪{u₁,p₁,u₂,p₂,v₁,p₃,v₂})
  (hsa:s=true↔oa.isSome)
  (hord_x:(∀ a,oa=some a->a.1<u₁.1) /\
    u₁.1<p₁.1/\p₁.1<u₂.1/\u₂.1<p₂.1/\p₂.1<v₁.1/\v₁.1<p₃.1/\p₃.1<v₂.1)
  (hord_y:(∀ a,oa=some a->a.2<u₂.2) /\
    u₂.2<p₃.2/\p₃.2<u₁.2/\u₁.2<p₁.2/\p₁.2<v₂.2/\v₂.2<p₂.2/\p₂.2<v₁.2):
  let sv:=if s then 1 else 0
  let p:=W8 S P e+sv+1;let b:=WM P x+1
  Wn (WY S p) (Vj b) P={p₁,p₂,p₃} /\
  WF (WY S p) (Vj b) P /\
  WN e x P∩SW P p₂=(SW P p₂).filter (fun q=>W8 S P e+1<=W8 S P q) /\
  WN e x P∩NE P p₁=(NE P p₁).filter (fun q=>b<=WM P q) /\
  WN e x P=(WN e x P∩SW P p₂)∪(WN e x P∩NE P p₁)∪{p₁,p₂,p₃}:=by
 intro sv p b;rcases hO with ⟨hO1,hO2,hO3,hO4,_,_⟩
 have q2:∀ q∈WN e x P,q∈P/\Vs e q/\Vs q x:=fun q hq=>by
  have:=_a.mp hq;exact ⟨this.1,this.2.1,this.2.2⟩
 have q0:u₁∈WN e x P/\p₁∈WN e x P/\u₂∈WN e x P /\
    p₂∈WN e x P/\v₁∈WN e x P/\p₃∈WN e x P/\v₂∈WN e x P /\
    (∀ a,oa=some a->a∈WN e x P):=by
  refine ⟨by rw[hQ_eq];simp,by rw[hQ_eq];simp,by rw[hQ_eq];simp,by rw[hQ_eq];simp,by rw[hQ_eq];simp,by rw[hQ_eq];simp,by rw[hQ_eq];simp,?_⟩
  intro a ha;rw[hQ_eq,ha];simp
 have z0:∀ q∈WN e x P,W8 S P e+1<=W8 S P q:=fun q hq =>Yy hS heP (q2 q hq).2.1 hO1
 have q3:∀ q∈WN e x P,W8 S P q=1+max (W8 S P e) ((SW (WN e x P) q).sup (W8 S P)):=by
  intro q hq
  have z8:2*r+1<=W8 S P q:=by have:=z0 q hq;omega
  rw[Y4 hS z8]
  have z5:max (2*r) ((SW P q).sup (W8 S P)) =max (W8 S P e) ((SW (WN e x P) q).sup (W8 S P)):=by
    apply le_antisymm
    · refine max_le (by omega) (Finset.sup_le fun u hu=>?_)
      have huP:=(_a.mp hu).1;have huq:=(_a.mp hu).2
      by_cases huQ:u∈WN e x P
      · exact _ak (Finset.le_sup (_a.mpr ⟨huQ,huq⟩)) (le_max_right _ _)
      · by_cases hue:u=e
        · subst hue;exact le_max_left _ _
        · have hux:Vs u x:=Wf huq (q2 q hq).2.2
          have z6:u≠x:=fun h=>by rw[h] at hux;exact _4 _ hux.1
          exact _ak (hO2 u huP huQ hue z6 hux) (le_max_left _ _)
    · refine max_le ?_ ?_
      · exact _ak (Finset.le_sup (_a.mpr ⟨heP,(q2 q hq).2.1⟩))
          (le_max_right _ _)
      · refine _ak (Finset.sup_mono ?_) (le_max_right _ _)
        exact Finset.filter_subset_filter _ (_ap _ _)
  omega
 have q5:∀ q∈WN e x P,WM P q=1+max (WM P x) ((NE (WN e x P) q).sup (WM P)):=by
  intro q hq;rw[Zv]
  have z5:(NE P q).sup (WM P) =max (WM P x) ((NE (WN e x P) q).sup (WM P)):=by
    apply le_antisymm
    · refine Finset.sup_le fun u hu=>?_
      have huP:=(_a.mp hu).1;have hqu:=(_a.mp hu).2
      by_cases huQ:u∈WN e x P
      · exact _ak (Finset.le_sup (_a.mpr ⟨huQ,hqu⟩)) (le_max_right _ _)
      · by_cases hux:u=x
        · subst hux;exact le_max_left _ _
        · have heu:Vs e u:=Wf (q2 q hq).2.1 hqu
          have z7:u≠e:=fun h=>by rw[h] at heu;exact _4 _ heu.1
          exact _ak (hO3 u huP huQ z7 hux heu) (le_max_left _ _)
    · refine max_le ?_ ?_
      · exact Finset.le_sup (_a.mpr ⟨hxP,(q2 q hq).2.2⟩)
      · exact Finset.sup_mono (Finset.filter_subset_filter _ (_ap _ _))
  omega
 have q1:∀ q∈WN e x P,(∃ a,oa=some a/\q=a)\/q=u₁\/q=p₁\/q=u₂\/q=p₂\/q=v₁\/q=p₃\/q=v₂:=by
  intro q hq;rw[hQ_eq] at hq;simp only[_aM,Option.mem_toFinset,_aa,_O] at hq
  rcases hq with h | h
  · exact Or.inl ⟨q,h,rfl⟩
  · exact Or.inr h
 have hla:∀ a,oa=some a->W8 S P a=W8 S P e+1:=by
  intro a ha;rw[q3 a (q0.2.2.2.2.2.2.2 a ha)]
  have q6:SW (WN e x P) a=∅:=by
    rw[_1];intro q hq;have hqQ:=(_a.mp hq).1;have hqa:=(_a.mp hq).2;have ha1:=hord_x.1 a ha
    rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · subst hq_a;rw[ha] at ha';injection ha' with hae;subst hae;exact _4 _ hqa.1
    all_goals (have:=hqa.1;omega)
  rw[q6,Finset.sup_empty,Nat.bot_eq_zero];omega
 have w6:W8 S P u₁=p:=by
  rw[q3 u₁ q0.1]
  cases hoa:oa with
  | none =>
      have hs0:s=false:=by
        cases hs:s;rfl
        have:=hsa.mp hs;rw[hoa] at this;simp at this
      have q6:SW (WN e x P) u₁=∅:=by
        rw[_1];intro q hq;have hqQ:=(_a.mp hq).1;have hqu:=(_a.mp hq).2
        rcases q1 q hqQ with ⟨a',ha',_⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw[hoa] at ha';simp at ha'
        all_goals (have:=hqu.1;omega)
      rw[q6,Finset.sup_empty,Nat.bot_eq_zero];simp only[p,sv,hs0,Bool.false_eq_true,if_false];omega
  | some a =>
      have hs1:s=true:=hsa.mpr (by simp[hoa])
      have hsw:SW (WN e x P) u₁={a}:=by
        ext q;simp only[SW,_a,_O];constructor
        · rintro ⟨hqQ,hqu⟩
          rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · subst hq_a;rw[hoa] at ha';injection ha' with hae;exact hae.symm
          all_goals (have:=hqu.1;omega)
        · rintro hqa;rw[hqa]
          exact ⟨q0.2.2.2.2.2.2.2 a hoa,hord_x.1 a hoa,_H (hord_y.1 a hoa) (_H hord_y.2.1 hord_y.2.2.1)⟩
      rw[hsw,Finset.sup_singleton,hla a hoa];simp only[p,sv,hs1,if_true];omega
 have w5:W8 S P u₂=p:=by
  rw[q3 u₂ q0.2.2.1]
  cases hoa:oa with
  | none =>
      have hs0:s=false:=by
        cases hs:s;rfl
        have:=hsa.mp hs;rw[hoa] at this;simp at this
      have q6:SW (WN e x P) u₂=∅:=by
        rw[_1];intro q hq;have hqQ:=(_a.mp hq).1;have hqu:=(_a.mp hq).2
        rcases q1 q hqQ with ⟨a',ha',_⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw[hoa] at ha';simp at ha'
        all_goals (have:=hqu.2;omega)
      rw[q6,Finset.sup_empty,Nat.bot_eq_zero];simp only[p,sv,hs0,Bool.false_eq_true,if_false];omega
  | some a =>
      have hs1:s=true:=hsa.mpr (by simp[hoa])
      have hsw:SW (WN e x P) u₂={a}:=by
        ext q;simp only[SW,_a,_O];constructor
        · rintro ⟨hqQ,hqu⟩
          rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · subst hq_a;rw[hoa] at ha';injection ha' with hae;exact hae.symm
          all_goals (have:=hqu.2;omega)
        · rintro hqa;rw[hqa]
          exact ⟨q0.2.2.2.2.2.2.2 a hoa,_H (hord_x.1 a hoa) (_H hord_x.2.1 hord_x.2.2.1),hord_y.1 a hoa⟩
      rw[hsw,Finset.sup_singleton,hla a hoa];simp only[p,sv,hs1,if_true];omega
 have w7:W8 S P p₁=p+1:=by
  rw[q3 p₁ q0.2.1]
  have q9:(SW (WN e x P) p₁).sup (W8 S P)=p:=by
    apply le_antisymm
    · refine Finset.sup_le fun q hq=>?_
      have hqQ:=(_a.mp hq).1;have hqp:=(_a.mp hq).2
      rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · subst q;have:=hla a' ha';simp only[p,sv];split_ifs <;> omega
      · omega
      all_goals (have:=hqp.1;omega)
    · rw[← w6]
      exact Finset.le_sup (_a.mpr ⟨q0.1,hord_x.2.1,hord_y.2.2.2.1⟩)
  rw[q9];simp only[p,sv];split_ifs <;> omega
 have hlp3:W8 S P p₃=p+1:=by
  rw[q3 p₃ q0.2.2.2.2.2.1]
  have q9:(SW (WN e x P) p₃).sup (W8 S P)=p:=by
    apply le_antisymm
    · refine Finset.sup_le fun q hq=>?_
      have hqQ:=(_a.mp hq).1;have hqp:=(_a.mp hq).2
      rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · subst q;have:=hla a' ha';simp only[p,sv];split_ifs <;> omega
      · have:=hqp.2;omega
      · have:=hqp.2;omega
      · omega
      all_goals (have:=hqp.2;omega)
    · rw[← w5]
      exact Finset.le_sup (_a.mpr ⟨q0.2.2.1,_H hord_x.2.2.2.1 (_H hord_x.2.2.2.2.1 hord_x.2.2.2.2.2.1),hord_y.2.1⟩)
  rw[q9];simp only[p,sv];split_ifs <;> omega
 have hlp2:W8 S P p₂=p+2:=by
  rw[q3 p₂ q0.2.2.2.1]
  have q9:(SW (WN e x P) p₂).sup (W8 S P)=p+1:=by
    apply le_antisymm
    · refine Finset.sup_le fun q hq=>?_
      have hqQ:=(_a.mp hq).1;have hqp:=(_a.mp hq).2
      rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · subst q;have:=hla a' ha';simp only[p,sv];split_ifs <;> omega
      · omega
      · omega
      · omega
      all_goals (have:=hqp.1;omega)
    · rw[← w7]
      exact Finset.le_sup (_a.mpr ⟨q0.2.1,_H hord_x.2.2.1 hord_x.2.2.2.1,_H hord_y.2.2.2.2.1 hord_y.2.2.2.2.2.1⟩)
  rw[q9];simp only[p,sv];split_ifs <;> omega
 have w9:WM P v₁=b:=by
  rw[q5 v₁ q0.2.2.2.2.1]
  have q6:NE (WN e x P) v₁=∅:=by
    rw[_1];intro q hq;have hqQ:=(_a.mp hq).1;have hqv:=(_a.mp hq).2
    rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · subst q;have:=hord_y.1 a' ha';have:=hqv.2;omega
    all_goals (have:=hqv.2;omega)
  rw[q6,Finset.sup_empty,Nat.bot_eq_zero];simp only[b];omega
 have w8:WM P v₂=b:=by
  rw[q5 v₂ q0.2.2.2.2.2.2.1]
  have q6:NE (WN e x P) v₂=∅:=by
    rw[_1];intro q hq;have hqQ:=(_a.mp hq).1;have hqv:=(_a.mp hq).2
    rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · subst q;have:=hord_x.1 a' ha';have:=hqv.1;omega
    all_goals (have:=hqv.1;omega)
  rw[q6,Finset.sup_empty,Nat.bot_eq_zero];simp only[b];omega
 have v0:WM P p₂=b+1:=by
  rw[q5 p₂ q0.2.2.2.1]
  have q9:(NE (WN e x P) p₂).sup (WM P)=b:=by
    apply le_antisymm
    · refine Finset.sup_le fun q hq=>?_
      have hqQ:=(_a.mp hq).1;have hqp:=(_a.mp hq).2
      rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · subst q;have:=hord_y.1 a' ha';have:=hqp.2;omega
      · have:=hqp.2;omega
      · have:=hqp.2;omega
      · have:=hqp.2;omega
      · have:=hqp.2;omega
      · omega
      · have:=hqp.2;omega
      · have:=hqp.2;omega
    · rw[← w9]
      exact Finset.le_sup (_a.mpr ⟨q0.2.2.2.2.1,hord_x.2.2.2.2.1,hord_y.2.2.2.2.2.2⟩)
  rw[q9];simp only[b];omega
 have hhp3:WM P p₃=b+1:=by
  rw[q5 p₃ q0.2.2.2.2.2.1]
  have q9:(NE (WN e x P) p₃).sup (WM P)=b:=by
    apply le_antisymm
    · refine Finset.sup_le fun q hq=>?_
      have hqQ:=(_a.mp hq).1;have hqp:=(_a.mp hq).2
      rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · subst q;have:=hord_x.1 a' ha';have:=hqp.1;omega
      · have:=hqp.1;omega
      · have:=hqp.1;omega
      · have:=hqp.1;omega
      · have:=hqp.1;omega
      · have:=hqp.1;omega
      · have:=hqp.1;omega
      · omega
    · rw[← w8]
      exact Finset.le_sup (_a.mpr ⟨q0.2.2.2.2.2.2.1,hord_x.2.2.2.2.2.2,_H hord_y.2.2.1 (_H hord_y.2.2.2.1 hord_y.2.2.2.2.1)⟩)
  rw[q9];simp only[b];omega
 have hhp1:WM P p₁=b+2:=by
  rw[q5 p₁ q0.2.1]
  have q9:(NE (WN e x P) p₁).sup (WM P)=b+1:=by
    apply le_antisymm
    · refine Finset.sup_le fun q hq=>?_
      have hqQ:=(_a.mp hq).1;have hqp:=(_a.mp hq).2
      rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · subst q;have:=hord_y.1 a' ha';have:=hqp.2;omega
      · have:=hqp.2;omega
      · have:=hqp.2;omega
      · have:=hqp.2;omega
      · omega
      · omega
      · have:=hqp.2;omega
      · omega
    · rw[← v0]
      exact Finset.le_sup (_a.mpr ⟨q0.2.2.2.1,_H hord_x.2.2.1 hord_x.2.2.2.1,_H hord_y.2.2.2.2.1 hord_y.2.2.2.2.2.1⟩)
  rw[q9];simp only[b];omega
 have z2:Wn (WY S p) (Vj b) P={p₁,p₂,p₃}:=by
  ext q;simp only[Wn,_a,VC,VD,← Y3,← YM,_aa,_O];constructor
  · rintro ⟨hqP,hlev,hht⟩
    by_cases hqQ:q∈WN e x P
    · rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · subst q;have:=hla a' ha';simp only[p,sv] at hlev;split_ifs at hlev <;> omega
      · omega
      · exact Or.inl rfl
      · omega
      · exact Or.inr (Or.inl rfl)
      · omega
      · exact Or.inr (Or.inr rfl)
      · omega
    · exfalso
      by_cases hqe:q=e
      · subst hqe;simp only[p,sv] at hlev;split_ifs at hlev <;> omega
      · by_cases hqx:q=x
        · subst hqx;omega
        · by_cases hlt_x:Vs q x
          · have:=hO2 q hqP hqQ hqe hqx hlt_x
            simp only[p,sv] at hlev;split_ifs at hlev <;> omega
          · by_cases hlt_e:Vs e q
            · have:=hO3 q hqP hqQ hqe hqx hlt_e;omega
            · exact hO4 q hqP hqQ hqe hqx hlt_x hlt_e ⟨by simp only[p,sv] at hlev ⊢;omega,by omega⟩
  · rintro (hq1 | hq2 | hq3)
    · rw[hq1];exact ⟨(q2 p₁ q0.2.1).1,by omega,by omega⟩
    · rw[hq2];exact ⟨(q2 p₂ q0.2.2.2.1).1,by omega,by omega⟩
    · rw[hq3];exact ⟨(q2 p₃ q0.2.2.2.2.2.1).1,by omega,by omega⟩
 have w2:WF (WY S p) (Vj b) P:=by
  refine ⟨p₁.1,p₂.1,p₃.1,p₃.2,p₁.2,p₂.2,_H hord_x.2.2.1 hord_x.2.2.2.1,_H hord_x.2.2.2.2.1 hord_x.2.2.2.2.2.1,_H hord_y.2.2.1 hord_y.2.2.2.1,_H hord_y.2.2.2.2.1 hord_y.2.2.2.2.2.1,by rw[z2];ext;simp,by rw[z2];ext;simp[or_left_comm,or_comm],?_,?_,?_,?_,?_,?_⟩
  ·
    intro hU
    have z1:2*r<=p-1:=by simp only[p,sv];split_ifs <;> omega
    have z3:p=(p-1)+1:=by simp only[p,sv];split_ifs <;> omega
    rw[VC,z3,X3 hS z1 P (p₁.1,p₃.2)] at hU;rcases hU with ⟨q,hqSW,hqlev⟩;have hqP:=(_a.mp hqSW).1;have q4:=(_a.mp hqSW).2
    by_cases hqQ:q∈WN e x P
    · rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · subst q;have hs1:s=true:=hsa.mpr (by simp[ha'])
        have:=hla a' ha';simp only[p,sv,hs1,if_true] at hqlev;omega
      · have:=q4.2;omega
      · have:=q4.1;omega
      · have:=q4.1;omega
      · have:=q4.1;omega
      · have:=q4.1;omega
      · have:=q4.1;omega
      · have:=q4.1;omega
    · by_cases hqe:q=e
      · subst hqe;simp only[p,sv] at hqlev;split_ifs at hqlev <;> omega
      · have q7:Vs q x:=⟨_H q4.1 (q2 p₁ q0.2.1).2.2.1,_H q4.2 (q2 p₃ q0.2.2.2.2.2.1).2.2.2⟩
        have hqx:q≠x:=fun h=>by rw[h] at q7;exact _4 _ q7.1
        have:=hO2 q hqP hqQ hqe hqx q7
        simp only[p,sv] at hqlev;split_ifs at hqlev <;> omega
  ·
    have z1:2*r<=p-1:=by simp only[p,sv];split_ifs <;> omega
    have z3:p=(p-1)+1:=by simp only[p,sv];split_ifs <;> omega
    rw[VC,z3,X3 hS z1 P (p₁.1,p₁.2)]
    exact ⟨u₁,_a.mpr ⟨(q2 u₁ q0.1).1,hord_x.2.1,hord_y.2.2.2.1⟩,by omega⟩
  ·
    have z1:2*r<=p-1:=by simp only[p,sv];split_ifs <;> omega
    have z3:p=(p-1)+1:=by simp only[p,sv];split_ifs <;> omega
    rw[VC,z3,X3 hS z1 P (p₂.1,p₃.2)]
    exact ⟨u₂,_a.mpr ⟨(q2 u₂ q0.2.2.1).1,hord_x.2.2.2.1,hord_y.2.1⟩,by omega⟩
  ·
    intro hS'
    have z4:b=(b-1)+1:=by simp only[b];omega
    rw[VD,z4,X5] at hS';rcases hS' with ⟨q,hqNE,hqht⟩;have hqP:=(_a.mp hqNE).1;have q4:=(_a.mp hqNE).2
    by_cases hqQ:q∈WN e x P
    · rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · subst q;have:=hord_x.1 a' ha';have:=q4.1;omega
      · have:=q4.1;omega
      · have:=q4.1;omega
      · have:=q4.1;omega
      · have:=q4.1;omega
      · have:=q4.1;omega
      · have:=q4.1;omega
      · have:=q4.2;omega
    · by_cases hqx:q=x
      · subst hqx;omega
      · have q8:Vs e q:=⟨_H (q2 p₃ q0.2.2.2.2.2.1).2.1.1 q4.1,_H (q2 p₂ q0.2.2.2.1).2.1.2 q4.2⟩
        have hqe:q≠e:=fun h=>by rw[h] at q8;exact _4 _ q8.1
        have:=hO3 q hqP hqQ hqe hqx q8;omega
  ·
    have z4:b=(b-1)+1:=by simp only[b];omega
    rw[VD,z4,X5]
    exact ⟨v₁,_a.mpr ⟨(q2 v₁ q0.2.2.2.2.1).1,hord_x.2.2.2.2.1,hord_y.2.2.2.2.2.2⟩,by omega⟩
  ·
    have z4:b=(b-1)+1:=by simp only[b];omega
    rw[VD,z4,X5]
    exact ⟨v₂,_a.mpr ⟨(q2 v₂ q0.2.2.2.2.2.2.1).1,hord_x.2.2.2.2.2.2,hord_y.2.2.2.2.1⟩,by omega⟩
 have w1:WN e x P∩SW P p₂ =(SW P p₂).filter (fun q=>W8 S P e+1<=W8 S P q):=by
  ext q;simp only[Finset.mem_inter,_a];constructor
  · rintro ⟨hqQ,hqSW⟩;exact ⟨hqSW,z0 q hqQ⟩
  · rintro ⟨hqSW,hqlev⟩
    refine ⟨?_,hqSW⟩
    by_contra hqQ
    have hqP:=(_a.mp hqSW).1;have w3:=(_a.mp hqSW).2
    by_cases hqe:q=e
    · subst hqe;omega
    · have q7:Vs q x:=Wf w3 (q2 p₂ q0.2.2.2.1).2.2
      have hqx:q≠x:=fun h=>by rw[h] at q7;exact _4 _ q7.1
      have:=hO2 q hqP hqQ hqe hqx q7;omega
 have w0:WN e x P∩NE P p₁ =(NE P p₁).filter (fun q=>b<=WM P q):=by
  ext q;simp only[Finset.mem_inter,_a];constructor
  · rintro ⟨hqQ,hqNE⟩
    refine ⟨hqNE,?_⟩
    have h1:=q5 q hqQ;omega
  · rintro ⟨hqNE,hqht⟩
    refine ⟨?_,hqNE⟩
    by_contra hqQ
    have hqP:=(_a.mp hqNE).1;have w4:=(_a.mp hqNE).2
    by_cases hqx:q=x
    · subst hqx;omega
    · have q8:Vs e q:=Wf (q2 p₁ q0.2.1).2.1 w4
      have hqe:q≠e:=fun h=>by rw[h] at q8;exact _4 _ q8.1
      have:=hO3 q hqP hqQ hqe hqx q8;omega
 have z9:WN e x P=(WN e x P∩SW P p₂)∪(WN e x P∩NE P p₁)∪{p₁,p₂,p₃}:=by
  ext q;simp only[_aM,Finset.mem_inter,SW,NE,_a,_aa,_O];constructor
  · intro hqQ
    rcases q1 q hqQ with ⟨a',ha',hq_a⟩ | hq | hq | hq | hq | hq | hq | hq
    · rw[hq_a] at hqQ ⊢;left;left
      exact ⟨hqQ,(q2 a' hqQ).1,_H (hord_x.1 a' ha') (_H hord_x.2.1 (_H hord_x.2.2.1 hord_x.2.2.2.1)),_H (hord_y.1 a' ha') (_H hord_y.2.1 (_H hord_y.2.2.1
          (_H hord_y.2.2.2.1 (_H hord_y.2.2.2.2.1 hord_y.2.2.2.2.2.1))))⟩
    · rw[hq] at hqQ ⊢;left;left
      exact ⟨hqQ,(q2 u₁ hqQ).1,_H hord_x.2.1 (_H hord_x.2.2.1 hord_x.2.2.2.1),_H hord_y.2.2.2.1 (_H hord_y.2.2.2.2.1 hord_y.2.2.2.2.2.1)⟩
    · rw[hq];right;exact Or.inl rfl
    · rw[hq] at hqQ ⊢;left;left
      exact ⟨hqQ,(q2 u₂ hqQ).1,hord_x.2.2.2.1,_H hord_y.2.1 (_H hord_y.2.2.1
          (_H hord_y.2.2.2.1 (_H hord_y.2.2.2.2.1 hord_y.2.2.2.2.2.1)))⟩
    · rw[hq];right;exact Or.inr (Or.inl rfl)
    · rw[hq] at hqQ ⊢;left;right
      exact ⟨hqQ,(q2 v₁ hqQ).1,_H hord_x.2.2.1 (_H hord_x.2.2.2.1 hord_x.2.2.2.2.1),_H hord_y.2.2.2.2.1 (_H hord_y.2.2.2.2.2.1 hord_y.2.2.2.2.2.2)⟩
    · rw[hq];right;exact Or.inr (Or.inr rfl)
    · rw[hq] at hqQ ⊢;left;right
      exact ⟨hqQ,(q2 v₂ hqQ).1,_H hord_x.2.2.1 (_H hord_x.2.2.2.1
          (_H hord_x.2.2.2.2.1 (_H hord_x.2.2.2.2.2.1 hord_x.2.2.2.2.2.2))),
        hord_y.2.2.2.2.1⟩
  · rintro ((⟨hqQ,_⟩ | ⟨hqQ,_⟩) | (rfl | rfl | rfl))
    · exact hqQ
    · exact hqQ
    · exact q0.2.1
    · exact q0.2.2.2.1
    · exact q0.2.2.2.2.2.1
 exact ⟨z2,w2,w1,w0,z9⟩
lemma Wz {S:Finset ℕ} {r:ℕ} (hS:∀ i∈S,i<r)
  {s:Bool} {P:Finset (ℕ×ℕ)} {e x:ℕ×ℕ}
  (heP:e∈P) (hxP:x∈P) (hex:Vs e x)
  (hO:XQ S r s P e x) (hG:WO s P e x):
  let sv:=if s then 1 else 0
  let p:=W8 S P e+sv+1;let b:=WM P x+1
  WF (WY S p) (Vj b) P /\
  ∃ p₁ p₂ p₃:ℕ×ℕ,Wn (WY S p) (Vj b) P={p₁,p₂,p₃} /\
   Vs p₁ p₂/\¬ Vs p₁ p₃/\¬ Vs p₃ p₁/\¬ Vs p₂ p₃/\¬ Vs p₃ p₂ /\
   WN e x P =((SW P p₂).filter (fun q=>W8 S P e+1<=W8 S P q)) ∪((NE P p₁).filter (fun q=>b<=WM P q))∪{p₁,p₂,p₃}:=by
 cases s with
 | false =>
   rcases hG with ⟨hcard,f,hfQ,hfx,hfy⟩
   have q4:_au f:=fun i j hij=>by
    rcases _aB i j with h | h | h
    · exact _0 (_J _P hij) (_a9 (hfx i j h))
    · exact h
    · exact _0 (_J _P hij) (_D (hfx j i h))
   have q5:_b.image f=WN e x P:=by
    refine Finset.eq_of_subset_of_card_le (fun q hq=>by
      rcases _d.mp hq with ⟨i,_,rfl⟩;exact hfQ i) ?_
    rw[_N _ q4,_bp,hcard]
   have q3:WN e x P=∅∪{f 0,f 1,f 2,f 3,f 4,f 5,f 6}:=by
    rw[← q5];ext q;simp only[Finset.empty_union,_d,_g,true_and,_aa,_O];constructor
    · rintro ⟨i,rfl⟩;fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨5,rfl⟩
      · exact ⟨6,rfl⟩
   have q2:(∀ a,(none:Option (ℕ×ℕ))=some a->a.1<(f 0).1) /\
      (f 0).1<(f 1).1/\(f 1).1<(f 2).1/\(f 2).1<(f 3).1 /\
      (f 3).1<(f 4).1/\(f 4).1<(f 5).1/\(f 5).1<(f 6).1:=
    ⟨fun _ h=>by simp at h,hfx 0 1 (by decide),hfx 1 2 (by decide),hfx 2 3 (by decide),hfx 3 4 (by decide),hfx 4 5 (by decide),hfx 5 6 (by decide)⟩
   have q1:(∀ a,(none:Option (ℕ×ℕ))=some a->a.2<(f 2).2) /\
      (f 2).2<(f 5).2/\(f 5).2<(f 0).2/\(f 0).2<(f 1).2 /\
      (f 1).2<(f 6).2/\(f 6).2<(f 3).2/\(f 3).2<(f 4).2:=
    ⟨fun _ h=>by simp at h,(hfy 2 5).mp (by decide),(hfy 5 0).mp (by decide),(hfy 0 1).mp (by decide),(hfy 1 6).mp (by decide),(hfy 6 3).mp (by decide),(hfy 3 4).mp (by decide)⟩
   have q0:=X6 hS heP hxP hex hO (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) none
    q3 (by simp) q2 q1
   refine ⟨q0.2.1,f 1,f 3,f 5,q0.1,⟨_H q2.2.2.1 q2.2.2.2.1,_H q1.2.2.2.2.1 q1.2.2.2.2.2.1⟩,fun h=>by have:=h.2;omega,fun h=>by have:=h.1;omega,fun h=>by have:=h.2;omega,fun h=>by have:=h.1;omega,?_⟩
   rw[← q0.2.2.1,← q0.2.2.2.1];exact q0.2.2.2.2
 | true =>
   rcases hG with ⟨hcard,f,hfQ,hfx,hfy⟩
   have q4:_au f:=fun i j hij=>by
    rcases _aB i j with h | h | h
    · exact _0 (_J _P hij) (_a9 (hfx i j h))
    · exact h
    · exact _0 (_J _P hij) (_D (hfx j i h))
   have q5:_b.image f=WN e x P:=by
    refine Finset.eq_of_subset_of_card_le (fun q hq=>by
      rcases _d.mp hq with ⟨i,_,rfl⟩;exact hfQ i) ?_
    rw[_N _ q4,_bp,hcard]
   have q3:WN e x P={f 0}∪{f 1,f 2,f 3,f 4,f 5,f 6,f 7}:=by
    rw[← q5];ext q;simp only[Finset.singleton_union,_d,_g,true_and,_aa,_O];constructor
    · rintro ⟨i,rfl⟩;fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨5,rfl⟩
      · exact ⟨6,rfl⟩
      · exact ⟨7,rfl⟩
   have q2:(∀ a,some (f 0)=some a->a.1<(f 1).1) /\
      (f 1).1<(f 2).1/\(f 2).1<(f 3).1/\(f 3).1<(f 4).1 /\
      (f 4).1<(f 5).1/\(f 5).1<(f 6).1/\(f 6).1<(f 7).1:=
    ⟨fun a h=>by injection h with ha;rw[← ha];exact hfx 0 1 (by decide),hfx 1 2 (by decide),hfx 2 3 (by decide),hfx 3 4 (by decide),hfx 4 5 (by decide),hfx 5 6 (by decide),hfx 6 7 (by decide)⟩
   have q1:(∀ a,some (f 0)=some a->a.2<(f 3).2) /\
      (f 3).2<(f 6).2/\(f 6).2<(f 1).2/\(f 1).2<(f 2).2 /\
      (f 2).2<(f 7).2/\(f 7).2<(f 4).2/\(f 4).2<(f 5).2:=
    ⟨fun a h=>by injection h with ha;rw[← ha];exact (hfy 0 3).mp (by decide),(hfy 3 6).mp (by decide),(hfy 6 1).mp (by decide),(hfy 1 2).mp (by decide),(hfy 2 7).mp (by decide),(hfy 7 4).mp (by decide),(hfy 4 5).mp (by decide)⟩
   have q0:=X6 hS heP hxP hex hO (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
    (some (f 0)) q3 (by simp) q2 q1
   refine ⟨q0.2.1,f 2,f 4,f 6,q0.1,⟨_H q2.2.2.1 q2.2.2.2.1,_H q1.2.2.2.2.1 q1.2.2.2.2.2.1⟩,fun h=>by have:=h.2;omega,fun h=>by have:=h.1;omega,fun h=>by have:=h.2;omega,fun h=>by have:=h.1;omega,?_⟩
   rw[← q0.2.2.1,← q0.2.2.2.1];exact q0.2.2.2.2
lemma WA {S:Finset ℕ} {r:ℕ} (hS:∀ i∈S,i<r)
   {s:Bool} {P:Finset (ℕ×ℕ)} (hCF:WC P) {p:ℕ}
   {e x e' x':ℕ×ℕ}
   (heP:e∈P) (hxP:x∈P) (hex:Vs e x)
   (he'P:e'∈P) (hx'P:x'∈P) (he'x':Vs e' x')
   (hle:W8 S P e+(if s then 1 else 0)+1=p)
   (hle':W8 S P e'+(if s then 1 else 0)+1=p)
   (hO:XQ S r s P e x) (hG:WO s P e x)
   (hO':XQ S r s P e' x') (hG':WO s P e' x')
   (hht:WM P x=WM P x'):
   e=e'/\x=x':=by
 have h1:=Wz hS heP hxP hex hO hG;have h2:=Wz hS he'P hx'P he'x' hO' hG';rcases h1.2 with ⟨p₁,p₂,p₃,hIn1,hp12,hnp13,hnp31,hnp23,hnp32,hQ1⟩;rcases h2.2 with ⟨q₁,q₂,q₃,hIn2,hq12,hnq13,hnq31,hnq23,hnq32,hQ2⟩
 have q1:W8 S P e=W8 S P e':=by omega
 have q5:({p₁,p₂,p₃}:Finset (ℕ×ℕ))={q₁,q₂,q₃}:=by
   rw[← hIn1,← hIn2,hle,hle',hht]
 have q9:p₁=q₁/\p₂=q₂:=by
   have w1:p₁∈({q₁,q₂,q₃}:Finset (ℕ×ℕ)):=by rw[← q5];simp
   have w0:p₂∈({q₁,q₂,q₃}:Finset (ℕ×ℕ)):=by rw[← q5];simp
   simp only[_aa,_O] at w1 w0
   rcases w1 with rfl | rfl | rfl <;> rcases w0 with rfl | rfl | rfl
   · exact _0 hp12 (fun h=>_4 _ h.1)
   · exact ⟨rfl,rfl⟩
   · exact _0 hp12 hnq13
   · exact _0 (Wf hq12 hp12) (fun h=>_4 _ h.1)
   · exact _0 hp12 (fun h=>_4 _ h.1)
   · exact _0 hp12 hnq23
   · exact _0 hp12 hnq31
   · exact _0 hp12 hnq32
   · exact _0 hp12 (fun h=>_4 _ h.1)
 have q3:WN e x P=WN e' x' P:=by
   rw[hQ1,hQ2,q5,q9.1,q9.2,q1,hht]
 have w5:(WN e x P).Nonempty:=by
   refine Finset.card_pos.mp ?_
   cases s <;> simp[WO] at hG <;> omega
 rcases w5 with ⟨u₀,hu₀⟩;have hu₀':u₀∈WN e' x' P:=q3 ▸ hu₀;have hu₀1:=(_a.mp hu₀).2;have hu₀2:=(_a.mp hu₀').2
 have w4:e=e':=by
   by_contra hne
   have w3:¬ Vs e e':=fun h=>by
     have:=Yy hS heP h hO.1;omega
   have w2:¬ Vs e' e:=fun h=>by
     have:=Yy hS he'P h hO'.1;omega
   have hcf:=hCF e heP e' he'P hne
   have q4:Vu e' e\/Vu e e':=by
     unfold Vu Vs at *;omega
   have z7:∀ (a b a' b':ℕ×ℕ),a∈P->b∈P->a'∈P->b'∈P ->Vs a' u₀->Vs u₀ b->Vs a u₀->Vs u₀ b' ->WN a b P=WN a' b' P ->W8 S P a=W8 S P a'->WM P b=WM P b' ->XQ S r s P a b->XQ S r s P a' b' ->Vu a' a->False:=by
     intro a b a' b' haP hbP ha'P hb'P ha'u hub hau hub' hQab hlab hhbb hOab hOa'b' hnw
     have z3:a'∉WN a b P:=fun h =>_bB hnw.1 (_a.mp h).2.1.1
     have z5:a'≠a:=fun h=>by rw[h] at hnw;exact _4 _ hnw.1
     have q0:Vs a' b:=Wf ha'u hub
     have z4:a'≠b:=fun h=>by rw[h] at q0;exact _4 _ q0.1
     rcases hOab.2.2.2.2.1 a' ha'P z3 z5 z4 q0 hlab.symm hnw with ⟨z,hz⟩;simp only[_R,WN,_a] at hz;have hzP:z∈P:=hz.1.1;have z9:Vs a' z:=hz.1.2.1;have hzb:Vs z b:=hz.1.2.2
     have z6:z∉WN a' b' P:=fun h=>by
      have h':z∈WN a b P:=hQab.symm ▸ h;exact hz.2 (_a.mp h')
     have q8:z≠a':=fun h=>by rw[h] at z9;exact _4 _ z9.1
     have q7:z≠b':=by
      intro h;subst h
      have z8:WM P b+1<=WM P z:=by
       have:=Zv (P:=P) z;have q2:WM P b<=(NE P z).sup (WM P):=Finset.le_sup (_a.mpr ⟨hbP,hzb⟩);omega
      omega
     have w6:WM P z<=WM P b':=hOa'b'.2.2.1 z hzP z6 q8 q7 z9
     have z8:WM P b+1<=WM P z:=by
      have:=Zv (P:=P) z;have q2:WM P b<=(NE P z).sup (WM P):=Finset.le_sup (_a.mpr ⟨hbP,hzb⟩);omega
     omega
   rcases q4 with hnw | hnw
   · exact z7 e x e' x' heP hxP he'P hx'P hu₀2.1 hu₀1.2 hu₀1.1 hu₀2.2 q3 q1 hht hO hO' hnw
   · exact z7 e' x' e x he'P hx'P heP hxP hu₀1.1 hu₀2.2 hu₀2.1 hu₀1.2 q3.symm q1.symm hht.symm hO' hO hnw
 subst w4
 refine ⟨rfl,?_⟩
 by_contra hne
 have w3:¬ Vs x x':=fun h=>by
   have:=Zv (P:=P) x;have q2:WM P x'<=(NE P x).sup (WM P):=Finset.le_sup (_a.mpr ⟨hx'P,h⟩);omega
 have w2:¬ Vs x' x:=fun h=>by
   have:=Zv (P:=P) x';have q2:WM P x<=(NE P x').sup (WM P):=Finset.le_sup (_a.mpr ⟨hxP,h⟩);omega
 have hcf:=hCF x hxP x' hx'P hne
 have q4:Vu x' x\/Vu x x':=by
   unfold Vu Vs at *;omega
 have q6:∀ (b b':ℕ×ℕ),b∈P->b'∈P->Vs e b->Vs e b' ->WN e b P=WN e b' P->WM P b=WM P b' ->XQ S r s P e b->Vu b' b->False:=by
   intro b b' hbP hb'P heb heb' hQbb hhbb hOb hnw
   have z0:b'∉WN e b P:=fun h =>_bB hnw.2 (_a.mp h).2.2.2
   have z1:b'≠e:=fun h=>by rw[h] at heb';exact _4 _ heb'.1
   have z2:b'≠b:=fun h=>by rw[h] at hnw;exact _4 _ hnw.1
   rcases hOb.2.2.2.2.2 b' hb'P z0 z1 z2 heb' hhbb.symm hnw with ⟨z,hz⟩;rw[_R,← hQbb] at hz;exact hz.2 hz.1
 rcases q4 with hnw | hnw
 · exact q6 x x' hxP hx'P hex he'x' q3 hht hO hnw
 · exact q6 x' x hx'P hxP he'x' hex q3.symm hht.symm hO' hnw
lemma WB {S:Finset ℕ} {r:ℕ} (hS:∀ i∈S,i<r)
   {P:Finset (ℕ×ℕ)} (hCF:WC P) (hN:2*r+2<=Vm S P):
   ∃ z:ℕ->ℕ×ℕ,(∀ i,2*r+1<=i->i<=Vm S P ->z i∈P/\W8 S P (z i)=i/\WM P (z i)=Vm S P-i+1) /\
     (∀ i,2*r+1<=i->i<Vm S P ->Vs (z i) (z (i+1))/\WN (z i) (z (i+1)) P=∅ /\
       XQ S r false P (z i) (z (i+1)) /\
       XQ S r true P (z i) (z (i+1))):=by
 let N:=Vm S P
 let G:ℕ->Finset (ℕ×ℕ):=fun i =>P.filter (fun q=>W8 S P q=i/\WM P q=N-i+1)
 have w3:∀ i,2*r+1<=i->i<=N->(G i).Nonempty:=by
   intro i hi1 hi2;have q1:Vd P (WY S N):=Xy.mp _X;rcases q1 with ⟨f,hfP,hfx,hfy⟩
   let idx:Fin N:=⟨i-1,by omega⟩
   have z1:∀ j:Fin (i-1),Vs (f ⟨j.1,by omega⟩) (f idx):=by
     intro j
     refine ⟨hfx _ _ (_z.mpr (by dsimp only[idx];omega)),(hfy _ _).mp ?_⟩
     have z4:(WY S N idx).1=i-1:=by
       simp only[WY,_Z.coe_toPerm,XO,idx]
       have q2:(i-1)/2∉S:=fun hm=>by have:=hS _ hm;omega
       simp[q2]
     have w0:(WY S N ⟨j.1,by omega⟩).1 < i-1:=by
       simp only[WY,_Z.coe_toPerm,XO]
       by_cases hmem:j.1/2∈S
       · have hjr:j.1/2<r:=hS _ hmem
         simp only[_U hmem];split_ifs <;> dsimp only <;> omega
       · simp only[_ac hmem];exact j.isLt
     rw[_z,z4];exact w0
   have z2:∀ k:Fin (N-i),Vs (f idx) (f ⟨i+k.1,by omega⟩):=by
     intro k
     refine ⟨hfx _ _ (_z.mpr (by dsimp only[idx];omega)),(hfy _ _).mp ?_⟩
     have w2:(WY S N idx).1=i-1:=by
       simp only[WY,_Z.coe_toPerm,XO,idx]
       have q2:(i-1)/2∉S:=fun hm=>by have:=hS _ hm;omega
       simp[q2]
     have w1:(WY S N ⟨i+k.1,by omega⟩).1=i+k.1:=by
       simp only[WY,_Z.coe_toPerm,XO]
       have q2:(i+k.1)/2∉S:=fun hm=>by have:=hS _ hm;omega
       simp[q2]
     rw[_z,w2,w1];omega
   have q4:i<=W8 S P (f idx):=by
     have:(i-1)+1<=W8 S P (f idx):=by
       rw[Y3]
       refine ⟨fun j=>f ⟨j.1,by omega⟩,fun j=>_a.mpr ⟨hfP _,z1 j⟩,fun j₁ j₂ hj=>hfx _ _ (_z.mpr (_z.mp hj)),fun j₁ j₂=>?_⟩
       rw[← hfy ⟨j₁.1,by omega⟩ ⟨j₂.1,by omega⟩]
       have q9:∀ j:Fin (i-1),(WY S N ⟨j.1,by omega⟩).1=(WY S (i-1) j).1:=by
         intro j;simp only[WY,_Z.coe_toPerm,XO]
         by_cases hmem:j.1/2∈S
         · have hjr:j.1/2<r:=hS _ hmem
           simp only[_U hmem]
           by_cases he:j.1 % 2=0
           · have h1:j.1+1<N:=by omega
             have h2:j.1+1 < i-1:=by omega
             simp only[_U he,_V h1,_V h2]
           · simp only[_ac he]
         · simp only[_ac hmem]
       rw[_z,_z,q9 j₁,q9 j₂]
     omega
   have q8:N-i+1<=WM P (f idx):=by
     rw[YM]
     refine ⟨fun k=>f ⟨i+k.1,by omega⟩,fun k=>_a.mpr ⟨hfP _,z2 k⟩,fun k₁ k₂ hk=>hfx _ _ (_z.mpr (by have:=_z.mp hk;dsimp only;omega)),fun k₁ k₂=>?_⟩
     rw[← hfy ⟨i+k₁.1,by omega⟩ ⟨i+k₂.1,by omega⟩]
     have z4:∀ k:Fin (N-i),(WY S N ⟨i+k.1,by omega⟩).1=i+k.1:=by
       intro k;simp only[WY,_Z.coe_toPerm,XO]
       have q2:(i+k.1)/2∉S:=fun hm=>by have:=hS _ hm;omega
       simp[q2]
     simp only[Vj,_e.coe_one,id_eq,_z,z4,add_lt_add_iff_left]
   have w4:W8 S P (f idx)+WM P (f idx)-1<=N:=X4 hS (hfP idx) (by omega)
   refine ⟨f idx,_a.mpr ⟨hfP idx,by omega,by omega⟩⟩
 let z:ℕ->ℕ×ℕ:=fun i =>if h:(G i).Nonempty then _bd (Finset.exists_min_image (G i) _P h)
   else (0,0)
 have q0:∀ i,2*r+1<=i->i<=N ->z i∈G i/\∀ q∈G i,(z i).1<=q.1:=by
   intro i hi1 hi2;have hne:=w3 i hi1 hi2;dsimp only[z];rw[_V hne];exact _aH (Finset.exists_min_image (G i) _P hne)
 have q6:∀ i,2*r+1<=i->i<=N->∀ q∈G i,q.2<=(z i).2:=by
   intro i hi1 hi2 q hq
   by_cases heq:q=z i
   · rw[heq]
   · have hzG:=(q0 i hi1 hi2).1
     have hzx:=(q0 i hi1 hi2).2 q hq;have hqP:=(_a.mp hq).1;have hzP:=(_a.mp hzG).1;have hcf:=hCF (z i) hzP q hqP (Ne.symm heq);have w5:(z i).1<q.1:=lt_of_le_of_ne hzx hcf.1
     by_contra hgt
     push Not at hgt;have hlt:Vs (z i) q:=⟨w5,hgt⟩
     have w9:=Yy hS hzP hlt (by have:=(_a.mp hzG).2.1;omega)
     have hlz:=(_a.mp hzG).2.1;have hlq:=(_a.mp hq).2.1;omega
 refine ⟨z,fun i hi1 hi2=>?_,fun i hi1 hi2=>?_⟩
 · have hzG:=_a.mp (q0 i hi1 hi2).1
   exact ⟨hzG.1,hzG.2.1,hzG.2.2⟩
 · have hz1:=_a.mp (q0 i hi1 (by omega)).1
   have hz2:=_a.mp (q0 (i+1) (by omega) (by omega)).1
   have z9:∃ w∈G i,Vs w (z (i+1)):=by
     have q1:Vd (SW P (z (i+1))) (WY S (i-1+1)):=by
       apply Y3.mp;omega
     rw[X3 hS (by omega)] at q1
     rcases q1 with ⟨w,hwSW,hwlev⟩;have hwP:=(_a.mp hwSW).1;have q7:=(_a.mp hwSW).2
     have v0:W8 S P w<=i:=by
       have:=Yy hS hwP q7 (by omega);omega
     have q8:N-i+1<=WM P w:=by
       have:=Zv (P:=P) w;have z7:WM P (z (i+1))<=(NE P w).sup (WM P):=Finset.le_sup (_a.mpr ⟨hz2.1,q7⟩);omega
     have z0:=X4 hS hwP (by omega)
     exact ⟨w,_a.mpr ⟨hwP,by omega,by omega⟩,q7⟩
   have z8:∃ w'∈G (i+1),Vs (z i) w':=by
     have q1:Vd (NE P (z i)) (Vj ((N-(i+1))+1)):=by
       apply YM.mp;omega
     rw[X5] at q1;rcases q1 with ⟨w',hw'NE,hw'ht⟩;have z6:=(_a.mp hw'NE).1;have q3:=(_a.mp hw'NE).2
     have q4:i+1<=W8 S P w':=by
       have:=Yy hS hz1.1 q3 (by omega);omega
     have z0:=X4 hS z6 (by omega)
     exact ⟨w',_a.mpr ⟨z6,by omega,by omega⟩,q3⟩
   rcases z9 with ⟨w,hwG,q7⟩;rcases z8 with ⟨w',hw'G,q3⟩
   have z3:Vs (z i) (z (i+1)):=⟨_bA ((q0 i hi1 (by omega)).2 w hwG) q7.1,_E q3.2 (q6 (i+1) (by omega) (by omega) w' hw'G)⟩
   have z5:WN (z i) (z (i+1)) P=∅:=by
     rw[_1];intro q hq;have hqF:=_a.mp hq
     have h1:=Yy hS hz1.1 hqF.2.1 (by omega)
     have h2:=Yy hS hqF.1 hqF.2.2 (by omega)
     omega
   have q5:∀ s:Bool,XQ S r s P (z i) (z (i+1)):=by
     intro s
     refine ⟨by omega,?_,?_,?_,?_,?_⟩
     · intro q hqP _ _ _ hqlt
       by_cases hql:2*r+1<=W8 S P q
       · have:=Yy hS hqP hqlt hql;omega
       · omega
     · intro q hqP _ _ _ hqlt
       have:=Zv (P:=P) (z i);have z7:WM P q<=(NE P (z i)).sup (WM P):=Finset.le_sup (_a.mpr ⟨hqP,hqlt⟩);omega
     · intro q hqP _ _ _ _ _ ⟨hql,hqh⟩
       have z0:=X4 hS hqP (by split_ifs at hql <;> omega)
       split_ifs at hql <;> omega
     · intro e' he'P _ _ _ hlt hlev hnw
       exfalso
       have q8:N-i+1<=WM P e':=by
         have:=Zv (P:=P) e';have z7:WM P (z (i+1))<=(NE P e').sup (WM P):=Finset.le_sup (_a.mpr ⟨hz2.1,hlt⟩);omega
       have z0:=X4 hS he'P (by omega)
       have w8:e'∈G i:=_a.mpr ⟨he'P,by omega,by omega⟩
       have w7:=(q0 i hi1 (by omega)).2 e' w8
       have:=hnw.1;omega
     · intro x' hx'P _ _ _ hlt hht hnw
       exfalso
       have q4:i+1<=W8 S P x':=by
         have:=Yy hS hz1.1 hlt (by omega);omega
       have z0:=X4 hS hx'P (by omega)
       have w6:x'∈G (i+1):=_a.mpr ⟨hx'P,by omega,by omega⟩
       have w7:=(q0 (i+1) (by omega) (by omega)).2 x' w6
       have:=hnw.1;omega
   exact ⟨z3,z5,q5 false,q5 true⟩
lemma XK {p:ℝ} (hp0:0<=p) (hp1:p<=1) (b:Bool):0<=Vr p b:=by
 unfold Vr;split_ifs <;> linarith
lemma YN {N:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1)
  (A:Finset (Fin N->Bool)):0<=WP p A:=
 _F fun x _=>YK hp0 hp1 x
lemma Xp {N:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1)
  {A B:Finset (Fin N->Bool)} (hAB:A⊆B):WP p A<=WP p B:=
 _S hAB fun x _ _=>YK hp0 hp1 x
lemma Yz (N:ℕ) (A:Finset (Fin N->Bool)) (x:Fin N->Bool)
  (w:(Fin N->Bool)->ℝ):0<=Wr N A x w:=
 _F fun _ _=>_as _
lemma YA {N:ℕ} {A:Finset (Fin N->Bool)} (hA:A.Nonempty)
   (x:Fin N->Bool):
   {r:ℝ | ∃ w,Wq A w/\Wr N A x w=r}.Nonempty:=by
 rcases hA with ⟨y₀,hy₀⟩
 refine ⟨Wr N A x (fun y=>if y=y₀ then 1 else 0),fun y=>if y=y₀ then 1 else 0,⟨?_,?_⟩,rfl⟩
 · intro y _;dsimp only;split_ifs <;> linarith
 · simp[hy₀]
lemma XL (N:ℕ) (A:Finset (Fin N->Bool)) (x:Fin N->Bool):
  BddBelow {r:ℝ | ∃ w,Wq A w/\Wr N A x w=r}:=
 ⟨0,by rintro _ ⟨w,_,rfl⟩;exact Yz N A x w⟩
lemma Wk (N:ℕ) {A:Finset (Fin N->Bool)} (hA:A.Nonempty)
  (x:Fin N->Bool):0<=VF N A x:=
 le_csInf (YA hA x) (by rintro _ ⟨w,_,rfl⟩;exact Yz N A x w)
lemma YB {N:ℕ} {A:Finset (Fin N->Bool)} {x:Fin N->Bool}
  {w:(Fin N->Bool)->ℝ} (hw:Wq A w):
  VF N A x<=Wr N A x w:=
 csInf_le (XL N A x) ⟨w,hw,rfl⟩
lemma ZC {α:Type*} [Fintype α] {μ f g:α->ℝ} {t:ℝ}
   (hμ:∀ x,0<=μ x) (hf:∀ x,0<=f x) (hg:∀ x,0<=g x)
   (ht0:0<t) (ht1:t<1):
   ∑ x:α,μ x*(f x)^(1-t)*(g x)^t <=(∑ x:α,μ x*f x)^(1-t)*(∑ x:α,μ x*g x)^t:=by
 set F:=∑ x:α,μ x*f x;set G:=∑ x:α,μ x*g x
 have hF0:0<=F:=_F fun x _=>_Q (hμ x) (hf x)
 have hG0:0<=G:=_F fun x _=>_Q (hμ x) (hg x)
 by_cases hF:F=0
 · have q0:∀ x:α,μ x*f x=0:=fun x =>(Finset.sum_eq_zero_iff_of_nonneg (fun y _=>_Q (hμ y) (hf y))).mp hF x
       (_g x)
   have q4:∑ x:α,μ x*(f x)^(1-t)*(g x)^t=0:=by
     refine _be fun x _=>?_
     rcases mul_eq_zero.mp (q0 x) with h1 | h2
     · simp[h1]
     · simp[h2,Real.zero_rpow (by linarith:(1-t)≠0)]
   rw[q4,hF,Real.zero_rpow (by linarith:(1-t)≠0),_cb]
 · by_cases hG:G=0
   · have q0:∀ x:α,μ x*g x=0:=fun x =>(Finset.sum_eq_zero_iff_of_nonneg (fun y _=>_Q (hμ y) (hg y))).mp hG x
         (_g x)
     have q4:∑ x:α,μ x*(f x)^(1-t)*(g x)^t=0:=by
       refine _be fun x _=>?_
       rcases mul_eq_zero.mp (q0 x) with h1 | h2
       · simp[h1]
       · simp[h2,Real.zero_rpow (_D ht0)]
     rw[q4,hG,Real.zero_rpow (_D ht0),_bs]
   · have q2:0<F:=lt_of_le_of_ne hF0 (Ne.symm hF)
     have q1:0<G:=lt_of_le_of_ne hG0 (Ne.symm hG);have q5:0<F^(1-t)*G^t:=_ce (Real.rpow_pos_of_pos q2 _) (Real.rpow_pos_of_pos q1 _);rw[← _bQ q5,Finset.sum_div]
     have q6:∀ x:α,μ x*(f x)^(1-t)*(g x)^t/(F^(1-t)*G^t) <=(1-t)*(μ x*f x/F)+t*(μ x*g x/G):=by
       intro x
       have heq:μ x*(f x)^(1-t)*(g x)^t/(F^(1-t)*G^t) =μ x*((f x/F)^(1-t)*(g x/G)^t):=by
         rw[Real.div_rpow (hf x) (_p q2),Real.div_rpow (hg x) (_p q1)];ring
       rw[heq]
       have q3:=Real.geom_mean_le_arith_mean2_weighted
         (by linarith:(0:ℝ)<=1-t) (_p ht0)
         (_a8 (hf x) (_p q2)) (_a8 (hg x) (_p q1))
         (by ring:(1-t)+t=1)
       have hmul:=_h q3 (hμ x)
       have hrew:μ x*((1-t)*(f x/F)+t*(g x/G)) =(1-t)*(μ x*f x/F)+t*(μ x*g x/G):=by ring
       linarith
     calc
       ∑ x:α,μ x*(f x)^(1-t)*(g x)^t/(F^(1-t)*G^t)
         <= ∑ x:α,((1-t)*(μ x*f x/F)+t*(μ x*g x/G)):=_y fun x _=>q6 x
       _ = (1-t)*(F/F)+t*(G/G):=by
          rw[_5,← _x,← _x,← Finset.sum_div,← Finset.sum_div]
       _ = 1:=by rw[div_self hF,div_self hG];ring
lemma YC {r:ℝ} (hr0:0<r) (hr1:r<=1):
   ∃ t:ℝ,0<=t/\t<=1/\_f (t^2/4)*r^(t-1)<=2-r:=by
 have q6:∀ u:ℝ,0<=u->u<=1/2->_f (u-u^2)+_f (-u)<=2:=by
   intro u hu0 hu1
   let q:ℝ->ℝ:=fun x=>(1-2*x)*_f (2*x-x^2)
   have q0:∀ x:ℝ,HasDerivAt q ((4*x^2-6*x)*_f (2*x-x^2)) x:=by
    intro x
    have h1:HasDerivAt (fun y:ℝ=>1-2*y) (-2) x:=by
      have ha:HasDerivAt (fun _:ℝ=>(1:ℝ)) 0 x:=hasDerivAt_const x (1:ℝ)
      have hb:HasDerivAt (fun y:ℝ=>2*y) (2*1) x:=(hasDerivAt_id x).const_mul 2
      have q2:HasDerivAt (fun y:ℝ=>(1:ℝ)-2*y) (0-2*1) x:=HasDerivAt.sub (f:=fun _:ℝ=>(1:ℝ)) (g:=fun y:ℝ=>2*y) ha hb
      simpa using q2
    have h2:HasDerivAt (fun y:ℝ=>2*y-y^2) (2-2*x) x:=by
      have ha:HasDerivAt (fun y:ℝ=>2*y) (2*1) x:=(hasDerivAt_id x).const_mul 2
      have hb:HasDerivAt (fun y:ℝ=>y^2) (2*x^(2-1)) x:=hasDerivAt_pow 2 x
      have q2:HasDerivAt (fun y:ℝ=>2*y-y^2) (2*1-2*x^(2-1)) x:=HasDerivAt.sub (f:=fun y:ℝ=>2*y) (g:=fun y:ℝ=>y^2) ha hb
      simpa using q2
    have h3:HasDerivAt (fun y:ℝ=>_f (2*y-y^2))
       (_f (2*x-x^2)*(2-2*x)) x:=h2.exp
    have h4:HasDerivAt q ((-2)*_f (2*x-x^2) +(1-2*x)*(_f (2*x-x^2)*(2-2*x))) x:=h1.mul h3
    convert h4 using 1
    ring
   have q3:AntitoneOn q (Set.Icc 0 (1/2)):=by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1/2)) ?_ ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · exact fun x _=>(q0 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw[interior_Icc] at hx;rw[(q0 x).deriv];have he:0<=_f (2*x-x^2):=_p (_aG _)
      have z2:4*x^2-6*x<=0:=by nlinarith [hx.1,hx.2]
      exact mul_nonpos_of_nonpos_of_nonneg z2 he
   have q7:∀ x∈Set.Icc (0:ℝ) (1/2),q x<=1:=by
    intro x hx
    have hle:=q3 (Set.left_mem_Icc.mpr (by norm_num)) hx hx.1
    simpa[q] using hle
   let h:ℝ->ℝ:=fun x=>2-_f (-x)-_f (x-x^2)
   have q1:∀ x:ℝ,HasDerivAt h (_f (-x)*(1-q x)) x:=by
    intro x
    have h1:HasDerivAt (fun y:ℝ=>_f (-y)) (_f (-x)*(-1)) x:=(hasDerivAt_neg x).exp
    have h3:HasDerivAt (fun y:ℝ=>y-y^2) (1-2*x) x:=by
      have ha:HasDerivAt (fun y:ℝ=>y) 1 x:=hasDerivAt_id x
      have hb:HasDerivAt (fun y:ℝ=>y^2) (2*x^(2-1)) x:=hasDerivAt_pow 2 x
      have q2:HasDerivAt (fun y:ℝ=>y-y^2) (1-2*x^(2-1)) x:=HasDerivAt.sub (f:=fun y:ℝ=>y) (g:=fun y:ℝ=>y^2) ha hb
      simpa using q2
    have h4:HasDerivAt (fun y:ℝ=>_f (y-y^2))
       (_f (x-x^2)*(1-2*x)) x:=h3.exp
    have h5:HasDerivAt h (0-_f (-x)*(-1)-_f (x-x^2)*(1-2*x)) x:=((hasDerivAt_const x (2:ℝ)).sub h1).sub h4
    convert h5 using 1
    have z3:_f (-x)*_f (2*x-x^2)=_f (x-x^2):=by
      rw[← _am];congr 1;ring
    show _f (-x)*(1-(1-2*x)*_f (2*x-x^2)) =0-_f (-x)*-1-_f (x-x^2)*(1-2*x)
    linear_combination -(1-2*x)*z3
   have q4:MonotoneOn h (Set.Icc 0 (1/2)):=by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1/2)) ?_ ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · exact fun x _=>(q1 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw[interior_Icc] at hx;rw[(q1 x).deriv];have hx':x∈Set.Icc (0:ℝ) (1/2):=⟨_p hx.1,_p hx.2⟩
      exact _Q (_p (_aG _)) (by linarith [q7 x hx'])
   have h0:=q4 (Set.left_mem_Icc.mpr (by norm_num)) ⟨hu0,hu1⟩ hu0
   simp only[h,neg_zero,_a2,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at h0;linarith
 by_cases hsmall:r<=_f (-1/2)
 · refine ⟨1,_aI,_X,?_⟩
   have h12:=q6 (1/2) (by norm_num) _X
   have q8:r^((1:ℝ)-1)=1:=by simp
   rw[q8,_aW]
   have z0:(1:ℝ)^2/4=1/2-(1/2:ℝ)^2:=by norm_num
   have q9:-(1/2:ℝ)=-1/2:=by norm_num
   rw[z0];rw[q9] at h12;linarith
 · push Not at hsmall
   let u:=-_s r
   have hu0:0<=u:=by
    dsimp only[u];have:=_b2 (_p hr0) hr1;linarith
   have hu1:u<=1/2:=by
    dsimp only[u]
    have hlog:-1/2<_s r:=by
      rw[← Real.log_exp (-1/2)];exact Real.log_lt_log (_aG _) hsmall
    linarith
   refine ⟨2*u,by linarith,by linarith,?_⟩
   have z1:r=_f (-u):=by
    simp only[u,neg_neg,_bt hr0]
   have q8:r^(2*u-1)=_f (-u*(2*u-1)):=by
    conv_lhs=>rw[z1]
    rw[← Real.exp_mul]
   rw[q8,← _am]
   have q5:(2*u)^2/4+-u*(2*u-1)=u-u^2:=by ring
   rw[q5];have hbd:=q6 u hu0 hu1;linarith
theorem ZP:∀ (N:ℕ) (p:ℝ),0<=p->p<=1 ->∀ (A:Finset (Fin N->Bool)),0<WP p A ->∑ x:Fin N->Bool,WK p x*_f (VF N A x/4)<=1/WP p A
 | 0,p,hp0,hp1,A,hApos=>by
   have z9:A.Nonempty:=by
    by_contra hempty
    rw[Finset.not_nonempty_iff_eq_empty] at hempty;simp[hempty,WP] at hApos
   have w0:A=_b:=by
    ext x;simp only[_g,iff_true];rcases z9 with ⟨y,hy⟩
    have hxy:x=y:=funext fun i=>Fin.elim0 i
    rwa[hxy]
   have hd0:∀ x:Fin 0->Bool,VF 0 A x=0:=fun x=>by
    refine le_antisymm ?_ (Wk 0 z9 x)
    rcases z9 with ⟨y₀,hy₀⟩
    have hw:Wq A (fun y=>if y=y₀ then 1 else 0):=⟨fun y _=>by dsimp only;split_ifs <;> linarith,by simp[hy₀]⟩
    calc
      VF 0 A x<=Wr 0 A x (fun y=>if y=y₀ then 1 else 0):=YB hw
      _ = 0:=by simp[Wr]
   simp_rw[hd0,zero_div,_a2,_aW];rw[XJ p];unfold WP;rw[w0,XJ p,div_one]
 | N+1,p,hp0,hp1,A,hApos=>by
   let q0:Bool->Finset (Fin N->Bool):=fun b =>_b.filter (fun x'=>_M b x'∈A)
   let B:Finset (Fin N->Bool):=q0 true∪q0 false
   have z1:∀ (F:(Fin (N+1)->Bool)->ℝ),∑ x:Fin (N+1)->Bool,F x =∑ b:Bool,∑ x':Fin N->Bool,F (_M b x'):=by
    intro F
    rw[← (Fin.consEquiv (fun _:Fin (N+1)=>Bool)).sum_comp,_a1]
    rfl
   have z4:WP p A=Vr p true*WP p (q0 true) +Vr p false*WP p (q0 false):=by
    unfold WP
    have h1:∑ x∈A,WK p x =∑ x:Fin (N+1)->Bool,if x∈A then WK p x else 0:=by
      rw[Finset.sum_ite_mem,Finset.univ_inter]
    rw[h1,z1,Fintype.sum_bool];congr 1
    · rw[_x]
      have:∑ x':Fin N->Bool,(if _M true x'∈A then WK p (_M true x') else 0) =∑ x'∈q0 true,WK p (_M true x'):=by
        rw[← _av]
      rw[this]
      refine _l rfl fun x' _=>?_
      rw[Xl];simp
    · rw[_x]
      have:∑ x':Fin N->Bool,(if _M false x'∈A then WK p (_M false x') else 0) =∑ x'∈q0 false,WK p (_M false x'):=by
        rw[← _av]
      rw[this]
      refine _l rfl fun x' _=>?_
      rw[Xl];simp
   have q1:0<WP p B:=by
    have h1:WP p (q0 true)<=WP p B:=Xp hp0 hp1 Finset.subset_union_left;have h2:WP p (q0 false)<=WP p B:=Xp hp0 hp1 Finset.subset_union_right
    have hle:WP p A<=WP p B:=by
      rw[z4];have hw1:0<=Vr p true:=XK hp0 hp1 true;have hw2:0<=Vr p false:=XK hp0 hp1 false
      have hsum:Vr p true+Vr p false=1:=by simp[Vr]
      nlinarith
    linarith
   have z7:B.Nonempty:=by
    by_contra hempty
    rw[Finset.not_nonempty_iff_eq_empty] at hempty;simp[hempty,WP] at q1
   let bit:(Fin N->Bool)->Bool:=fun y'=>if _M true y'∈A then true else false
   have z0:∀ y'∈B,_M (bit y') y'∈A:=by
    intro y' hy';dsimp only[bit]
    split_ifs with ht
    · exact ht
    · rcases _aM.mp hy' with h1 | h2
      · exact _0 (_a.mp h1).2 ht
      · exact (_a.mp h2).2
   have z5:∀ (b:Bool) (x':Fin N->Bool) (t:ℝ),0<=t->t<=1 ->∀ (w1 w2:(Fin N->Bool)->ℝ),((t=1/\∀ y',w1 y'=0)\/Wq (q0 b) w1) ->Wq B w2 ->VF (N+1) A (_M b x') <=t^2+(1-t)*Wr N (q0 b) x' w1+t*Wr N B x' w2:=by
    intro b x' t ht0 ht1 w1 w2 hw1 hw2
    let W:(Fin (N+1)->Bool)->ℝ:=fun y =>
      let y':Fin N->Bool:=fun i=>y i.succ
      (if y 0=b/\y'∈q0 b then (1-t)*w1 y' else 0) +
      (if y 0=bit y'/\y'∈B then t*w2 y' else 0)
    have q6:∀ (f:(Fin (N+1)->Bool)->ℝ),(∑ y∈A,f y) =∑ b':Bool,∑ y':Fin N->Bool,if _M b' y'∈A then f (_M b' y') else 0:=by
      intro f
      have h1:∑ y∈A,f y=∑ y:Fin (N+1)->Bool,if y∈A then f y else 0:=by
        rw[Finset.sum_ite_mem,Finset.univ_inter]
      rw[h1,z1]
    have q3:∀ (Q:(Fin N->Bool)->Prop),∑ y∈A,(if Q (fun i=>y i.succ) then W y else 0) =(1-t)*(∑ y'∈q0 b,if Q y' then w1 y' else 0) +t*(∑ y'∈B,if Q y' then w2 y' else 0):=by
      intro Q;rw[q6]
      have q8:∀ (b':Bool) (y':Fin N->Bool),(if _M b' y'∈A then (if Q (fun i=>(_M b' y':Fin (N+1)->Bool) i.succ) then W (_M b' y') else 0) else 0) =(if b'=b/\y'∈q0 b then (if Q y' then (1-t)*w1 y' else 0) else 0) +(if b'=bit y'/\y'∈B then (if Q y' then t*w2 y' else 0) else 0):=by
        intro b' y'
        have h0:(_M (α:=fun _=>Bool) b' y') 0=b':=Fin.cons_zero (α:=fun _=>Bool) b' y'
        have hs:(fun i:Fin N=>(_M (α:=fun _=>Bool) b' y') i.succ)=y':=funext fun i=>Fin.cons_succ (α:=fun _=>Bool) b' y' i
        dsimp only[W];rw[h0,hs]
        by_cases hA':_M b' y'∈A
        · simp only[_U hA']
          by_cases hQ:Q y' <;> simp[hQ]
        · simp only[_ac hA']
          have h1:¬ (b'=b/\y'∈q0 b):=by
            rintro ⟨rfl,hy'⟩;exact hA' (_a.mp hy').2
          have h2:¬ (b'=bit y'/\y'∈B):=by
            rintro ⟨rfl,hy'⟩;exact hA' (z0 y' hy')
          simp[h1,h2]
      simp_rw[q8,_5];congr 1
      · rw[_6]
        have q4:∀ y':Fin N->Bool,∑ b':Bool,(if b'=b/\y'∈q0 b then (if Q y' then (1-t)*w1 y' else 0) else 0) =if y'∈q0 b then (if Q y' then (1-t)*w1 y' else 0) else 0:=by
          intro y'
          by_cases hy':y'∈q0 b
          · simp[hy']
          · simp[hy']
        simp_rw[q4];rw[Finset.sum_ite_mem,Finset.univ_inter,_x]
        refine _l rfl fun y' _=>by split_ifs <;> ring
      · rw[_6]
        have q4:∀ y':Fin N->Bool,∑ b':Bool,(if b'=bit y'/\y'∈B then (if Q y' then t*w2 y' else 0) else 0) =if y'∈B then (if Q y' then t*w2 y' else 0) else 0:=by
          intro y'
          by_cases hy':y'∈B
          · simp[hy']
          · simp[hy']
        simp_rw[q4];rw[Finset.sum_ite_mem,Finset.univ_inter,_x]
        refine _l rfl fun y' _=>by split_ifs <;> ring
    have q7:∀ y∈A,0<=W y:=by
      intro y _;dsimp only[W]
      refine _ci ?_ ?_
      · split_ifs with hc
        · rcases hw1 with ⟨ht1',hw1z⟩ | hw1c
          · rw[hw1z];simp
          · exact _Q (by linarith) (hw1c.1 _ hc.2)
        · exact _X
      · split_ifs with hc
        · exact _Q ht0 (hw2.1 _ hc.2)
        · exact _X
    have v3:Wq A W:=by
      refine ⟨q7,?_⟩
      have h:=q3 (fun _=>True)
      simp only[if_true] at h;rw[h,hw2.2]
      rcases hw1 with ⟨ht1',hw1z⟩ | hw1c
      · rw[ht1'];ring
      · rw[hw1c.2];ring
    have h4:=YB (N:=N+1) (x:=_M b x') v3
    refine h4.trans ?_
    unfold Wr;rw[Fin.sum_univ_succ]
    have h6:(∑ y∈A,if y 0≠_M (α:=fun _=>Bool) b x' 0 then W y else 0)^2<=t^2:=by
      have h5:0<=∑ y∈A,if y 0≠_M (α:=fun _=>Bool) b x' 0 then W y else 0:=_F fun y hy=>by split_ifs;exact q7 y hy;exact _X
      have k3:(∑ y∈A,if y 0≠_M (α:=fun _=>Bool) b x' 0 then W y else 0)<=t:=by
        have v6:∀ y∈A,(if y 0≠_M (α:=fun _=>Bool) b x' 0 then W y else 0) <=if y 0=bit (fun i=>y i.succ)/\(fun i=>y i.succ)∈B then t*w2 (fun i=>y i.succ) else 0:=by
          intro y _;simp only[Fin.cons_zero]
          by_cases hne:y 0≠b
          · simp only[_U hne,W,hne,false_and,if_false,_b4,le_refl]
          · simp only[_ac hne]
            split_ifs with hc
            · exact _Q ht0 (hw2.1 _ hc.2)
            · exact _X
        calc
          (∑ y∈A,if y 0≠_M (α:=fun _=>Bool) b x' 0 then W y else 0)
            <= ∑ y∈A,(if y 0=bit (fun i=>y i.succ)/\(fun i=>y i.succ)∈B then t*w2 (fun i=>y i.succ) else 0):=_y v6
          _ = t*∑ y'∈B,w2 y':=by
              rw[q6]
              have h7:∀ b' y',(if _M (α:=fun _=>Bool) b' y'∈A then (if _M (α:=fun _=>Bool) b' y' 0=bit (fun i=>_M (α:=fun _=>Bool) b' y' i.succ) /\
                    (fun i=>_M (α:=fun _=>Bool) b' y' i.succ)∈B then
                    t*w2 (fun i=>_M (α:=fun _=>Bool) b' y' i.succ) else 0) else 0) =
                  if b'=bit y'/\y'∈B then t*w2 y' else 0:=by
                intro b' y'
                have h0:(_M (α:=fun _=>Bool) b' y') 0=b':=Fin.cons_zero (α:=fun _=>Bool) b' y'
                have hs:(fun i:Fin N=>(_M (α:=fun _=>Bool) b' y') i.succ)=y':=funext fun i=>Fin.cons_succ (α:=fun _=>Bool) b' y' i
                change (if _M b' y'∈A then (if (_M (α:=fun _=>Bool) b' y') 0=bit (fun i=>(_M (α:=fun _=>Bool) b' y') i.succ) /\
                    (fun i=>(_M (α:=fun _=>Bool) b' y') i.succ)∈B then
                    t*w2 (fun i=>(_M (α:=fun _=>Bool) b' y') i.succ) else 0) else 0)=_
                rw[h0,hs]
                by_cases hA':_M b' y'∈A
                · simp[hA']
                · have:¬ (b'=bit y'/\y'∈B):=by
                   rintro ⟨rfl,hy'⟩;exact hA' (z0 y' hy')
                  simp[hA',this]
              simp_rw[h7];rw[_6]
              have q4:∀ y':Fin N->Bool,∑ b':Bool,(if b'=bit y'/\y'∈B then t*w2 y' else 0) =if y'∈B then t*w2 y' else 0:=by
                intro y';by_cases hy':y'∈B <;> simp[hy']
              simp_rw[q4];rw[Finset.sum_ite_mem,Finset.univ_inter,_x]
          _ = t:=by rw[hw2.2,_aW]
      nlinarith
    have k2:∑ i:Fin N,(∑ y∈A,if y i.succ≠_M (α:=fun _=>Bool) b x' i.succ then W y else 0)^2 <=(1-t)*(∑ i:Fin N,(∑ y'∈q0 b,if y' i≠x' i then w1 y' else 0)^2) +t*(∑ i:Fin N,(∑ y'∈B,if y' i≠x' i then w2 y' else 0)^2):=by
      rw[_x,_x,← _5]
      refine _y fun i _=>?_
      have v2:(∑ y∈A,if y i.succ≠x' i then W y else 0) =(1-t)*(∑ y'∈q0 b,if y' i≠x' i then w1 y' else 0) +t*(∑ y'∈B,if y' i≠x' i then w2 y' else 0):=by
        convert q3 (fun y'=>y' i≠x' i)
      simp only[Fin.cons_succ];rw[v2]
      set u:=∑ y'∈q0 b,if y' i≠x' i then w1 y' else 0
      set v:=∑ y'∈B,if y' i≠x' i then w2 y' else 0
      have hsq:((1-t)*u+t*v)^2<=(1-t)*u^2+t*v^2:=by
        have:(1-t)*u^2+t*v^2-((1-t)*u+t*v)^2 =t*(1-t)*(u-v)^2:=by ring
        have hnn:0<=t*(1-t)*(u-v)^2:=_Q (_Q ht0 (by linarith)) (_as _)
        linarith
      exact hsq
    linarith
   have q5:∀ (b:Bool) (x':Fin N->Bool),VF (N+1) A (_M b x')<=1+VF N B x':=by
    intro b x'
    have hle:∀ r∈{r:ℝ | ∃ w,Wq B w/\Wr N B x' w=r},VF (N+1) A (_M b x')-1<=r:=by
      rintro _ ⟨w2,hw2,rfl⟩
      have h:=z5 b x' 1 _aI _X (fun _=>0) w2 (Or.inl ⟨rfl,fun _=>rfl⟩) hw2
      linarith
    have v0:=le_csInf (YA z7 x') hle;change VF (N+1) A (_M b x')-1<=VF N B x' at v0;linarith
   have z6:∀ (b:Bool) (hAb:(q0 b).Nonempty) (x':Fin N->Bool) (t:ℝ),0<=t->t<=1 ->VF (N+1) A (_M b x')<=t^2+(1-t)*VF N (q0 b) x'+t*VF N B x':=by
    intro b hAb x' t ht0 ht1
    by_cases ht1':t=1
    · subst ht1';have:=q5 b x';linarith
    · by_cases ht0':t=0
      · subst ht0'
        have hle:∀ r∈{r:ℝ | ∃ w,Wq (q0 b) w/\Wr N (q0 b) x' w=r},VF (N+1) A (_M b x')<=r:=by
          rintro _ ⟨w1,hw1,rfl⟩
          rcases YA z7 x' with ⟨_,w2,hw2,_⟩;have h:=z5 b x' 0 _X _aI w1 w2 (Or.inr hw1) hw2;linarith
        have v0:=le_csInf (YA hAb x') hle;change VF (N+1) A (_M b x')<=VF N (q0 b) x' at v0;linarith
      · have z2:0<t:=lt_of_le_of_ne ht0 (Ne.symm ht0')
        have z3:0<1-t:=by
          have:t<1:=lt_of_le_of_ne ht1 ht1';linarith
        have h9:∀ r1∈{r:ℝ | ∃ w,Wq (q0 b) w/\Wr N (q0 b) x' w=r},VF (N+1) A (_M b x')-t^2-(1-t)*r1<=t*VF N B x':=by
          rintro _ ⟨w1,hw1,rfl⟩
          have h8:∀ r2∈{r:ℝ | ∃ w,Wq B w/\Wr N B x' w=r},(VF (N+1) A (_M b x')-t^2-(1-t)*Wr N (q0 b) x' w1)/t<=r2:=by
            rintro _ ⟨w2,hw2,rfl⟩
            rw[_aj z2];have h:=z5 b x' t ht0 ht1 w1 w2 (Or.inr hw1) hw2;linarith
          have w3:=le_csInf (YA z7 x') h8;change _/t<=VF N B x' at w3;rw[_aj z2] at w3;linarith
        have v9:∀ r1∈{r:ℝ | ∃ w,Wq (q0 b) w/\Wr N (q0 b) x' w=r},(VF (N+1) A (_M b x')-t^2-t*VF N B x')/(1-t)<=r1:=by
          intro r1 hr1;rw[_aj z3];have:=h9 r1 hr1;linarith
        have w4:=le_csInf (YA hAb x') v9;change _/(1-t)<=VF N (q0 b) x' at w4;rw[_aj z3] at w4;linarith
   have w5:=ZP N p hp0 hp1 B q1
   have w7:∀ b:Bool,∑ x':Fin N->Bool,WK p x'*_f (VF (N+1) A (_M b x')/4) <=(2-WP p (q0 b)/WP p B)/WP p B:=by
    intro b
    by_cases hAb0:WP p (q0 b)=0
    · rw[hAb0,zero_div,sub_zero]
      have v7:∀ x':Fin N->Bool,WK p x'*_f (VF (N+1) A (_M b x')/4) <=_f (1/4)*(WK p x'*_f (VF N B x'/4)):=by
        intro x';have h1:=q5 b x'
        have h2:_f (VF (N+1) A (_M b x')/4) <=_f (1/4)*_f (VF N B x'/4):=by
          rw[← _am]
          exact _aA.mpr (by linarith)
        have hnn:=YK hp0 hp1 x';nlinarith
      have v1:_f (1/4:ℝ)<=2:=by
        have hsc:=YC (r:=_f (-1/2)) (_aG _)
          (Real.exp_le_one_iff.mpr (by norm_num))
        have h1:(3:ℝ)/4<=_f (-1/4):=by
          have:=_aQ (-1/4:ℝ);linarith
        have h2:_f (1/4:ℝ)*_f (-1/4)=1:=by
          rw[← _am];norm_num
        nlinarith [_aG (1/4:ℝ)]
      calc
        ∑ x':Fin N->Bool,WK p x'*_f (VF (N+1) A (_M b x')/4)
          <= ∑ x':Fin N->Bool,_f (1/4)*(WK p x'*_f (VF N B x'/4)):=_y fun x' _=>v7 x'
        _ = _f (1/4)*∑ x':Fin N->Bool,WK p x'*_f (VF N B x'/4):=by
            rw[_x]
        _ <= _f (1/4)*(1/WP p B):=_h w5 (_p (_aG _))
        _ <= 2*(1/WP p B):=_w v1 (_a8 _aI (_p q1))
        _ = 2/WP p B:=by ring
    · have q2:0<WP p (q0 b):=lt_of_le_of_ne (YN hp0 hp1 (q0 b)) (Ne.symm hAb0)
      have v5:(q0 b).Nonempty:=by
        by_contra hempty
        rw[Finset.not_nonempty_iff_eq_empty] at hempty;simp[hempty,WP] at q2
      have v4:=ZP N p hp0 hp1 (q0 b) q2
      have z8:WP p (q0 b)<=WP p B:=Xp hp0 hp1 (by cases b <;> [exact Finset.subset_union_right;exact Finset.subset_union_left])
      set r:=WP p (q0 b)/WP p B;have hr0:0<r:=_b8 q2 q1;have hr1:r<=1:=(_bQ q1).mpr z8;rcases YC hr0 hr1 with ⟨t,ht0,ht1,hsc⟩
      have q9:∑ x':Fin N->Bool,WK p x'*_f (VF (N+1) A (_M b x')/4) <=_f (t^2/4)*(1/WP p (q0 b))^(1-t)*(1/WP p B)^t:=by
        have w9:∀ x':Fin N->Bool,WK p x'*_f (VF (N+1) A (_M b x')/4) <=_f (t^2/4)*(WK p x' *(_f (VF N (q0 b) x'/4))^(1-t) *(_f (VF N B x'/4))^t):=by
          intro x';have hd:=z6 b v5 x' t ht0 ht1
          have hexp:_f (VF (N+1) A (_M b x')/4) <=_f (t^2/4) *(_f (VF N (q0 b) x'/4))^(1-t) *(_f (VF N B x'/4))^t:=by
            rw[← Real.exp_mul,← Real.exp_mul,← _am,← _am]
            exact _aA.mpr (by linarith)
          have hnn:=YK hp0 hp1 x';nlinarith
        calc
          ∑ x':Fin N->Bool,WK p x'*_f (VF (N+1) A (_M b x')/4)
            <= _f (t^2/4)*∑ x':Fin N->Bool,WK p x' *(_f (VF N (q0 b) x'/4))^(1-t) *(_f (VF N B x'/4))^t:=by
              rw[_x];exact _y fun x' _=>w9 x'
          _ <= _f (t^2/4) *((∑ x':Fin N->Bool,WK p x'*_f (VF N (q0 b) x'/4))^(1-t) *(∑ x':Fin N->Bool,WK p x'*_f (VF N B x'/4))^t):=by
              refine _h ?_ (_p (_aG _))
              by_cases ht0':t=0
              · subst ht0'
                simp only[sub_zero,Real.rpow_one,Real.rpow_zero,_aW,le_refl]
              · by_cases ht1':t=1
                · subst ht1'
                  simp only[sub_self,Real.rpow_zero,_aW,Real.rpow_one,_aV,le_refl]
                · exact ZC (fun x'=>YK hp0 hp1 x')
                   (fun x'=>_p (_aG _))
                   (fun x'=>_p (_aG _))
                   (lt_of_le_of_ne ht0 (Ne.symm ht0'))
                   (lt_of_le_of_ne ht1 ht1')
          _ <= _f (t^2/4)*((1/WP p (q0 b))^(1-t)*(1/WP p B)^t):=by
              refine _h ?_ (_p (_aG _))
              refine _aN ?_ ?_ (Real.rpow_nonneg (_F fun x' _ =>_Q (YK hp0 hp1 x') (_p (_aG _))) _)
                (Real.rpow_nonneg (_a8 _aI (_p q2)) _)
              · exact Real.rpow_le_rpow (_F fun x' _ =>_Q (YK hp0 hp1 x') (_p (_aG _)))
                  v4 (by linarith)
              · exact Real.rpow_le_rpow (_F fun x' _ =>_Q (YK hp0 hp1 x') (_p (_aG _)))
                  w5 ht0
          _ = _f (t^2/4)*(1/WP p (q0 b))^(1-t)*(1/WP p B)^t:=by ring
      have k0:_f (t^2/4)*(1/WP p (q0 b))^(1-t)*(1/WP p B)^t =(_f (t^2/4)*r^(t-1))/WP p B:=by
        have v8:(1/WP p (q0 b))^(1-t)*(1/WP p B)^t =r^(t-1)/WP p B:=by
          rw[one_div,one_div,Real.inv_rpow (_p q2),Real.inv_rpow (_p q1)];have w8:r^(t-1)=(WP p (q0 b))^(t-1)/(WP p B)^(t-1):=Real.div_rpow (_p q2) (_p q1) (t-1);rw[w8]
          have h1:(WP p (q0 b))^(t-1)=((WP p (q0 b))^(1-t))⁻¹:=by
            rw[← Real.rpow_neg (_p q2)];congr 1;ring
          have h2:(WP p B)^(t-1)*WP p B=(WP p B)^t:=by
            conv_lhs=>rhs;rw[← Real.rpow_one (WP p B)]
            rw[← Real.rpow_add q1];congr 1;ring
          rw[h1,div_div,h2,div_eq_mul_inv]
        rw[_bm,v8,mul_div_assoc]
      rw[k0] at q9;exact q9.trans (_3 hsc (_p q1))
   calc
    ∑ x:Fin (N+1)->Bool,WK p x*_f (VF (N+1) A x/4)
      = ∑ b:Bool,Vr p b *∑ x':Fin N->Bool,WK p x'*_f (VF (N+1) A (_M b x')/4):=by
        rw[z1]
        refine _l rfl fun b _=>?_
        rw[_x]
        refine _l rfl fun x' _=>?_
        rw[Xl];simp only[Fin.cons_zero,Fin.cons_succ];ring
    _ <= ∑ b:Bool,Vr p b*((2-WP p (q0 b)/WP p B)/WP p B):=_y fun b _ =>_h (w7 b) (XK hp0 hp1 b)
    _ = (2-WP p A/WP p B)/WP p B:=by
        rw[Fintype.sum_bool,z4]
        have w6:Vr p true+Vr p false=1:=by simp[Vr]
        have k1:WP p B≠0:=_D q1;field_simp[k1]
        linear_combination 2*WP p B*w6
    _ <= 1/WP p A:=by
        rw[_aK q1 hApos];set u:=WP p A/WP p B
        have hmul:(2-u)*WP p A<=WP p B:=by
          have h1:(2-u)*u<=1:=by nlinarith [_as (1-u)]
          have h2:=_w h1 (_p q1);have h3:u*WP p B=WP p A:=div_mul_cancel₀ _ (_D q1)
          linarith [show (2-u)*u*WP p B=(2-u)*WP p A by rw[_bm,h3]]
        linarith
theorem ZX {N:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1)
   (X:(Fin N->Bool)->ℕ)
   (hcert:∀ (x:Fin N->Bool) (b:ℕ),b<=X x ->∃ J:Finset (Fin N),J.card<=2*b /\
     ∀ y:Fin N->Bool,b<=X y+(J.filter (fun i=>y i≠x i)).card)
   (b:ℕ) (hb:0<b) (t:ℝ) (ht0:0<=t):
   WP p (_b.filter (fun y=>(X y:ℝ)<=(b:ℝ)-t*_m (2*(b:ℝ)))) *
   WP p (_b.filter (fun x=>b<=X x))<=_f (-(t^2/4)):=by
 set A:=_b.filter (fun y:Fin N->Bool=>(X y:ℝ)<=(b:ℝ)-t*_m (2*(b:ℝ)))
 set B:=_b.filter (fun x:Fin N->Bool=>b<=X x)
 by_cases hA0:WP p A=0
 · rw[hA0,_cb];exact _p (_aG _)
 · have q0:0<WP p A:=lt_of_le_of_ne (YN hp0 hp1 A) (Ne.symm hA0)
   have q9:A.Nonempty:=by
    by_contra hempty
    rw[Finset.not_nonempty_iff_eq_empty] at hempty;simp[hempty,WP] at q0
   have q7:∀ x∈B,t^2<=VF N A x:=by
    intro x hx;have hxb:b<=X x:=(_a.mp hx).2;rcases hcert x b hxb with ⟨J,hJcard,hJdrop⟩
    refine le_csInf (YA q9 x) ?_
    rintro _ ⟨w,hw,rfl⟩
    have q5:(0:ℝ)<2*(b:ℝ):=by positivity
    have z1:t*_m (2*(b:ℝ)) <=∑ i∈J,∑ y∈A,if y i≠x i then w y else 0:=by
     rw[_6]
     have q6:∀ y∈A,t*_m (2*(b:ℝ))*w y <=∑ i∈J,if y i≠x i then w y else 0:=by
      intro y hy;have hyA:(X y:ℝ)<=(b:ℝ)-t*_m (2*(b:ℝ)):=(_a.mp hy).2
      have z7:(b:ℝ)<=(X y:ℝ)+((J.filter (fun i=>y i≠x i)).card:ℝ):=by
       exact_mod_cast hJdrop y
      have q2:t*_m (2*(b:ℝ))<=((J.filter (fun i=>y i≠x i)).card:ℝ):=by
       linarith
      have q3:(∑ i∈J,if y i≠x i then w y else 0) =((J.filter (fun i=>y i≠x i)).card:ℝ)*w y:=by
       rw[← _av,_T,_ai]
      rw[q3];exact _w q2 (hw.1 y hy)
     calc
      t*_m (2*(b:ℝ))
       = ∑ y∈A,t*_m (2*(b:ℝ))*w y:=by
        rw[← _x,hw.2,_aW]
      _ <= ∑ y∈A,∑ i∈J,if y i≠x i then w y else 0:=_y q6
    have hcs:=sq_sum_le_card_mul_sum_sq (s:=J)
     (f:=fun i=>∑ y∈A,if y i≠x i then w y else 0)
    have z3:t^2*(2*(b:ℝ))<=(∑ i∈J,∑ y∈A,if y i≠x i then w y else 0)^2:=by
     have h1:(t*_m (2*(b:ℝ)))^2=t^2*(2*(b:ℝ)):=by
      rw[mul_pow,_bh (_p q5)]
     rw[← h1];have hnn:0<=t*_m (2*(b:ℝ)):=_Q ht0 (_aO _);nlinarith
    have z2:(J.card:ℝ)<=2*(b:ℝ):=by exact_mod_cast hJcard
    have q8:∑ i∈J,(∑ y∈A,if y i≠x i then w y else 0)^2<=Wr N A x w:=_S (_a3 J) fun _ _ _=>_as _
    have z0:0<=∑ i∈J,(∑ y∈A,if y i≠x i then w y else 0)^2:=_F fun _ _=>_as _
    have z5:t^2*(2*(b:ℝ))<=(2*(b:ℝ))*Wr N A x w:=by
     nlinarith
    nlinarith
   have z4:=ZP N p hp0 hp1 A q0
   have q4:WP p B*_f (t^2/4) <=∑ x:Fin N->Bool,WK p x*_f (VF N A x/4):=by
    unfold WP;rw[_an]
    calc
     ∑ x∈B,WK p x*_f (t^2/4)
      <= ∑ x∈B,WK p x*_f (VF N A x/4):=by
       refine _y fun x hx=>?_
       exact _h (_aA.mpr (by linarith [q7 x hx]))
        (YK hp0 hp1 x)
     _ <= ∑ x:Fin N->Bool,WK p x*_f (VF N A x/4):=_S (_a3 B)
        fun x _ _=>_Q (YK hp0 hp1 x) (_p (_aG _))
   have z6:WP p A*(WP p B*_f (t^2/4))<=1:=by
    have h1:=q4.trans z4;have h2:=_h h1 (_p q0);rwa[mul_one_div_cancel (_D q0)] at h2
   have q1:0<_f (t^2/4):=_aG _;rw[_bR,← one_div,_aq q1];linarith
lemma Y5:(2:ℝ)<_f 1:=by
 have h:=Real.add_one_lt_exp (by norm_num:(1:ℝ)≠0);linarith
lemma YD:_f 1<3:=by
 linarith [Real.exp_one_lt_d9]
lemma Z6 {c:ℝ} (hc:0<c) (M:ℕ):
   ∑ n∈_Y 1 M,_f (-(c*(n:ℝ)))<=1/c:=by
 by_cases hM:M<=1
 · have:_Y 1 M=∅:=Finset.Ico_eq_empty (by omega)
   rw[this,Finset.sum_empty];positivity
 let r:=_f (-c);have hr0:0<r:=_aG (-c)
 have hr1:r<1:=by dsimp only[r];rw[Real.exp_lt_one_iff];linarith
 have q2:0<1-r:=by linarith
 have q3:∑ n∈_Y 1 M,_f (-(c*(n:ℝ))) =r*∑ j∈_n (M-1),r^j:=by
   rw[_x]
   refine Finset.sum_bij (fun n _=>n-1) ?_ ?_ ?_ ?_
   · intro n hn;have:=_aU.mp hn;exact _A.mpr (by omega)
   · intro n₁ h1 n₂ h2 heq
     have:=_aU.mp h1;have:=_aU.mp h2;omega
   · intro j hj;have:=_A.mp hj
     exact ⟨j+1,_aU.mpr ⟨by omega,by omega⟩,by omega⟩
   · intro n hn
     have hn1:1<=n:=(_aU.mp hn).1;dsimp only[r];rw[← _W,← _am];congr 1
     have q1:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[_bw hn1,_bJ]
     rw[q1];ring
 rw[q3,geom_sum_eq (_a9 hr1)]
 have q0:(r^(M-1)-1)/(r-1)=(1-r^(M-1))/(1-r):=by
   rw[← neg_div_neg_eq,neg_sub,neg_sub]
 rw[q0]
 have hnum:1-r^(M-1)<=1:=by linarith [_by (_p hr0) (M-1)]
 have q6:r*((1-r^(M-1))/(1-r))<=r/(1-r):=by
   rw[← mul_div_assoc];exact _3 (by nlinarith) (_p q2)
 have q5:r/(1-r)<=1/c:=by
   rw[_aK q2 hc]
   have q7:1+c<=_f c:=by linarith [_aQ c]
   have q4:=_h q7 (_p hr0)
   have q8:r*_f c=1:=by dsimp only[r];rw[← _am,neg_add_cancel,_a2]
   rw[q8] at q4;linarith
 exact q6.trans q5
lemma Y6 {a b:ℕ} (ha:1<=a) (hab:a<=b):
  ∑ n∈Finset.Icc a b,(1/(n:ℝ))<=1+_s ((b:ℝ)/(a:ℝ)):=by
 induction b with
 | zero=>omega
 | succ k ih =>
  by_cases hka:a=k+1
  · subst hka
    have hne:((k+1:ℕ):ℝ)≠0:=_aR.mpr (Nat.succ_ne_zero k);rw[Finset.Icc_self,Finset.sum_singleton,div_self hne,Real.log_one,_bY];have:(1:ℝ)<=((k+1:ℕ):ℝ):=Nat.one_le_cast.mpr (_aw k)
    exact div_le_one_of_le₀ this (by linarith)
  · have hak:a<=k:=by omega
    have q3:Finset.Icc a (k+1)=insert (k+1) (Finset.Icc a k):=by
     ext n;simp only[Finset.mem_Icc,_aa];omega
    have q5:k+1∉Finset.Icc a k:=by simp
    rw[q3,Finset.sum_insert q5];have hih:=ih hak
    have q1:(0:ℝ)<(k:ℝ):=_G.mpr (by omega)
    have q2:(0:ℝ)<(a:ℝ):=_G.mpr (by omega)
    have q0:(0:ℝ)<((k+1:ℕ):ℝ):=_G.mpr (by omega)
    have q6:1/((k+1:ℕ):ℝ)<=_s (((k+1:ℕ):ℝ)/(k:ℝ)):=by
     have h1:_s ((k:ℝ)/((k+1:ℕ):ℝ))<=(k:ℝ)/((k+1:ℕ):ℝ)-1:=Real.log_le_sub_one_of_pos (_b8 q1 q0)
     have h2:_s ((k:ℝ)/((k+1:ℕ):ℝ))=-_s (((k+1:ℕ):ℝ)/(k:ℝ)):=by
      rw[Real.log_div (_D q1) (_D q0),Real.log_div (_D q0) (_D q1)];ring
     have h3:(k:ℝ)/((k+1:ℕ):ℝ)-1=-(1/((k+1:ℕ):ℝ)):=by
      push_cast;field_simp[_D q0];ring
     linarith
    have q4:_s ((k:ℝ)/(a:ℝ))+_s (((k+1:ℕ):ℝ)/(k:ℝ)) =_s (((k+1:ℕ):ℝ)/(a:ℝ)):=by
     rw[← Real.log_mul (_D (_b8 q1 q2)) (_D (_b8 q0 q1))];congr 1;field_simp[_D q1,_D q2]
    linarith
lemma Zn {a b:ℕ} {ι:Type*} {p:ℝ} (hp0:0<=p) (hp1:p<=1)
   (I:Finset ι) (E:ι->Vv a b->Prop):
   WH p (fun g=>∃ i∈I,E i g)<=∑ i∈I,WH p (E i):=by
 rw[show ∑ i∈I,WH p (E i)=W1 p (fun g=>∑ i∈I,if E i g then (1:ℝ) else 0) from
   (Z1 p I _).symm]
 refine XC hp0 hp1 fun g=>?_
 by_cases hex:∃ i∈I,E i g
 · rw[_U hex]
   rcases hex with ⟨i,hiI,hEi⟩
   calc
    (1:ℝ)=(if E i g then (1:ℝ) else 0):=(_U hEi).symm
    _ <= ∑ j∈I,if E j g then (1:ℝ) else 0:=_ao (f:=fun j=>if E j g then (1:ℝ) else 0)
      (fun j _=>by split_ifs <;> norm_num) hiI
 · rw[_ac hex]
   exact _F fun j _=>by split_ifs <;> norm_num
lemma Y8 {a b:ℕ} (p v1 v0:ℝ) (E:Vv a b->Prop) [DecidablePred E]:
  W1 p (fun g=>if E g then v1 else v0)=v0+(v1-v0)*WH p E:=by
 have hw:=Wt (a:=a) (b:=b) p;unfold W1
 calc
  ∑ g:Vv a b,Vn p g*(if E g then v1 else v0)
   = ∑ g:Vv a b,(Vn p g*v0+(v1-v0)*(Vn p g*if E g then 1 else 0)):=_l rfl fun g _=>by by_cases h:E g <;> (simp only[h,↓reduceIte];ring)
  _ = (∑ g:Vv a b,Vn p g)*v0+(v1-v0)*∑ g:Vv a b,Vn p g*if E g then 1 else 0:=by
    rw[_5,← _an,← _x]
  _ = v0+(v1-v0)*WH p E:=by
    rw[hw,_aV];unfold WH W1;congr 1;congr 1
    exact _l rfl fun g _=>by by_cases h:E g <;> simp[h]
lemma Y9 {a b:ℕ} (p:ℝ) (E:Vv a b->Prop):
  WH p E+WH p (fun g=>¬ E g)=1:=by
 unfold WH W1;rw[← _5]
 calc
  _ = ∑ g:Vv a b,Vn p g:=_l rfl fun g _=>by by_cases h:E g <;> simp[h]
  _ = 1:=Wt p
lemma ZH
  (hgrid_indep:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F₁ F₂:Vv a b->ℝ),(∀ g₁ g₂,(∀ c∈S,g₁ c=g₂ c)->F₁ g₁=F₁ g₂) ->(∀ g₁ g₂,(∀ c∉S,g₁ c=g₂ c)->F₂ g₁=F₂ g₂) ->W1 p (fun g=>F₁ g*F₂ g)=W1 p F₁*W1 p F₂)
  {a b:ℕ} {p:ℝ} {ι:Type*} [DecidableEq ι]
  (I:Finset ι) (B:ι->Finset (Fin a×Fin b))
  (hdisj:∀ i∈I,∀ j∈I,i≠j->Disjoint (B i) (B j))
  (f:ι->Vv a b->ℝ)
  (hdep:∀ i∈I,∀ g₁ g₂,(∀ c∈B i,g₁ c=g₂ c)->f i g₁=f i g₂):
  W1 p (fun g=>∏ i∈I,f i g)=∏ i∈I,W1 p (f i):=by
 induction I using Finset.induction_on with
 | empty=>simp[Xf]
 | @insert i s hi ih =>
  simp_rw[Finset.prod_insert hi]
  have q1:∀ j∈s,∀ k∈s,j≠k->Disjoint (B j) (B k):=fun j hj k hk hne=>hdisj j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne
  have q0:∀ j∈s,∀ g₁ g₂,(∀ c∈B j,g₁ c=g₂ c)->f j g₁=f j g₂:=fun j hj=>hdep j (Finset.mem_insert_of_mem hj)
  rw[hgrid_indep (B i) p (f i) (fun g=>∏ j∈s,f j g)
   (hdep i (Finset.mem_insert_self i s))
   (fun g₁ g₂ h=>_af rfl fun j hj=>q0 j hj g₁ g₂ fun c hc =>h c (_cd.mp (hdisj i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj)
     (fun heq=>hi (heq ▸ hj))) hc))]
  rw[ih q1 q0]
lemma Z7
  (hgrid_split:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F:Vv a b->ℝ),W1 p F =∑ g_out:{c:Fin a×Fin b // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *∑ g_in:{c:Fin a×Fin b // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩))
  {a b:ℕ} (p:ℝ) (B:Finset (Fin a×Fin b)):
  WH (a:=a) (b:=b) p (fun g=>∀ c∈B,g c=false)=(1-p)^B.card:=by
 unfold WH;rw[hgrid_split B p];dsimp only
 have q1:∀ g_out:{c:Fin a×Fin b // c∉B}->Bool,∑ g_in:{c:Fin a×Fin b // c∈B}->Bool,(∏ c,if g_in c then p else 1-p) *(if ∀ c∈B,(if h:c∈B then g_in ⟨c,h⟩ else g_out ⟨c,h⟩)=false then (1:ℝ) else 0) =(1-p)^B.card:=by
  intro g_out
  let g0:{c:Fin a×Fin b // c∈B}->Bool:=fun _=>false
  rw[_b3 g0]
  · have q0:∀ c∈B,(if h:c∈B then g0 ⟨c,h⟩ else g_out ⟨c,h⟩)=false:=fun c hc=>by rw[_V hc]
    rw[_U q0,_aW]
    calc
     (∏ c:{c // c∈B},if g0 c=true then p else 1-p)
      = ∏ _c:{c // c∈B},(1-p):=_af rfl fun _ _=>rfl
     _ = (1-p)^B.card:=by rw[_az,_8,_bW]
  · intro g_in _ hne
    have hex:∃ c:{c // c∈B},g_in c≠false:=by
     by_contra q0;push Not at q0;exact hne (funext q0)
    rcases hex with ⟨⟨c,hc⟩,hcf⟩
    have q3:¬ ∀ c'∈B,(if h:c'∈B then g_in ⟨c',h⟩ else g_out ⟨c',h⟩)=false:=by
     intro q0;have:=q0 c hc;rw[_V hc] at this;exact hcf this
    rw[_ac q3,_bs]
  · intro h;exact _0 (_g g0) h
 calc
  _ = ∑ g_out:{c:Fin a×Fin b // c∉B}->Bool,(∏ c,if g_out c then p else 1-p)*(1-p)^B.card:=_l rfl fun g_out _=>by
      congr 1
      exact (_l rfl fun g_in _=>by
       congr 1;by_cases hb:∀ c∈B,(if h:c∈B then g_in ⟨c,h⟩ else g_out ⟨c,h⟩)=false
       · rw[_U hb,_U hb]
       · rw[_ac hb,_ac hb]).trans (q1 g_out)
  _ = (∑ g_out:{c:Fin a×Fin b // c∉B}->Bool,∏ c,if g_out c then p else 1-p)*(1-p)^B.card:=(_an _ _ _).symm
  _ = (1-p)^B.card:=by
     have q2:∑ g_out:{c:Fin a×Fin b // c∉B}->Bool,∏ c,(if g_out c then p else 1-p)=1:=by
      rw[← _aL (fun (_:{c:Fin a×Fin b // c∉B}) (v:Bool)=>if v then p else 1-p)];simp
     rw[q2,_aV]
lemma Yo
  (hgrid_split:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F:Vv a b->ℝ),W1 p F =∑ g_out:{c:Fin a×Fin b // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *∑ g_in:{c:Fin a×Fin b // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩))
  {a b:ℕ} (p:ℝ) (B:Finset (Fin a×Fin b)):
  WH (a:=a) (b:=b) p (fun g=>∀ c∈B,g c=true)=p^B.card:=by
 unfold WH;rw[hgrid_split B p];dsimp only
 have q1:∀ g_out:{c:Fin a×Fin b // c∉B}->Bool,∑ g_in:{c:Fin a×Fin b // c∈B}->Bool,(∏ c,if g_in c then p else 1-p) *(if ∀ c∈B,(if h:c∈B then g_in ⟨c,h⟩ else g_out ⟨c,h⟩)=true then (1:ℝ) else 0) =p^B.card:=by
  intro g_out
  let g1:{c:Fin a×Fin b // c∈B}->Bool:=fun _=>true
  rw[_b3 g1]
  · have q0:∀ c∈B,(if h:c∈B then g1 ⟨c,h⟩ else g_out ⟨c,h⟩)=true:=fun c hc=>by rw[_V hc]
    rw[_U q0,_aW]
    calc
     (∏ c:{c // c∈B},if g1 c=true then p else 1-p)
      = ∏ _c:{c // c∈B},p:=_af rfl fun _ _=>rfl
     _ = p^B.card:=by rw[_az,_8,_bW]
  · intro g_in _ hne
    have hex:∃ c:{c // c∈B},g_in c≠true:=by
     by_contra q0;push Not at q0;exact hne (funext q0)
    rcases hex with ⟨⟨c,hc⟩,hct⟩
    have q3:¬ ∀ c'∈B,(if h:c'∈B then g_in ⟨c',h⟩ else g_out ⟨c',h⟩)=true:=by
     intro q0;have:=q0 c hc;rw[_V hc] at this;exact hct this
    rw[_ac q3,_bs]
  · intro h;exact _0 (_g g1) h
 calc
  _ = ∑ g_out:{c:Fin a×Fin b // c∉B}->Bool,(∏ c,if g_out c then p else 1-p)*p^B.card:=_l rfl fun g_out _=>by
      congr 1
      exact (_l rfl fun g_in _=>by
       congr 1;by_cases hb:∀ c∈B,(if h:c∈B then g_in ⟨c,h⟩ else g_out ⟨c,h⟩)=true
       · rw[_U hb,_U hb]
       · rw[_ac hb,_ac hb]).trans (q1 g_out)
  _ = (∑ g_out:{c:Fin a×Fin b // c∉B}->Bool,∏ c,if g_out c then p else 1-p)*p^B.card:=(_an _ _ _).symm
  _ = p^B.card:=by
     have q2:∑ g_out:{c:Fin a×Fin b // c∉B}->Bool,∏ c,(if g_out c then p else 1-p)=1:=by
      rw[← _aL (fun (_:{c:Fin a×Fin b // c∉B}) (v:Bool)=>if v then p else 1-p)];simp
     rw[q2,_aV]
lemma ZY
  (hgrid_split:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F:Vv a b->ℝ),W1 p F =∑ g_out:{c:Fin a×Fin b // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *∑ g_in:{c:Fin a×Fin b // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩))
  {M:ℕ} {p T:ℝ} (hp0:0<=p) (hp1:p<=1) (hT:0<T) (hMp:(M:ℝ)^2*p=T^2):
  WH (a:=M) (b:=M) p (fun g=>100*T^2<((W2 g).card:ℝ))<=1/100:=by
 have q0:W1 (a:=M) (b:=M) p (fun g=>((W2 g).card:ℝ))=T^2:=by
  have hpt:∀ g:Vv M M,((W2 g).card:ℝ)=∑ c:Fin M×Fin M,if g c=true then (1:ℝ) else 0:=by
    intro g;unfold W2
    rw[_N _ (fun c₁ c₂ h =>_ax (_K (_C h).1) (_K (_C h).2)),_aD]
  simp_rw[hpt,Z1]
  have q2:∀ c:Fin M×Fin M,W1 (a:=M) (b:=M) p (fun g=>if g c=true then (1:ℝ) else 0)=p:=by
    intro c;have:=Yo hgrid_split (a:=M) (b:=M) p {c};simpa[WH] using this
  simp_rw[q2,_T,_8,_bT,_7,_ai,_a5,← sq];exact hMp
 have q1:100*T^2*WH (a:=M) (b:=M) p (fun g=>100*T^2<((W2 g).card:ℝ)) <=W1 (a:=M) (b:=M) p (fun g=>((W2 g).card:ℝ)):=by
  rw[show 100*T^2*WH (a:=M) (b:=M) p (fun g=>100*T^2<((W2 g).card:ℝ)) =W1 p (fun g=>100*T^2*if 100*T^2<((W2 g).card:ℝ) then 1 else 0) by
    unfold WH W1;rw[_x];refine _l rfl fun g _=>by ring]
  refine XC hp0 hp1 fun g=>?_
  split_ifs with h
  · linarith
  · rw[_bs];exact _B _
 rw[q0] at q1;have hT2:0<T^2:=_aE hT;nlinarith
lemma Z8 (S:Finset ℕ) (i:ℕ):WG (fun P=>(Ws S i P:ℝ)):=by
 intro P fx fy hx hy _ _
 have q3:∀ p∈P,∀ q∈P,fx p.1<fx q.1↔p.1<q.1:=fun p hp q hq=>by
  constructor
  · intro hlt;rcases _aB p.1 q.1 with h | h | h
    · exact h
    · rw[h] at hlt;exact _0 hlt (_4 _)
    · exact _0 (_H hlt (hx q hq p hp h)) (_4 _)
  · exact hx p hp q hq
 have q2:∀ p∈P,∀ q∈P,fy p.2<fy q.2↔p.2<q.2:=fun p hp q hq=>by
  constructor
  · intro hlt;rcases _aB p.2 q.2 with h | h | h
    · exact h
    · rw[h] at hlt;exact _0 hlt (_4 _)
    · exact _0 (_H hlt (hy q hq p hp h)) (_4 _)
  · exact hy p hp q hq
 have q8:∀ {Q:Finset (ℕ×ℕ)},Q⊆P->∀ {k:ℕ} (τ:_e (Fin k)),Vd (Q.image fun p=>(fx p.1,fy p.2)) τ↔Vd Q τ:=by
  intro Q hQP k τ;constructor
  · rintro ⟨f,hfI,hfx,hfy⟩
    choose g hgQ hgEq using fun j=>_d.mp (hfI j)
    refine ⟨g,hgQ,fun j₁ j₂ hj=>?_,fun j₁ j₂=>?_⟩
    · rw[← q3 (g j₁) (hQP (hgQ j₁)) (g j₂) (hQP (hgQ j₂))]
      have:=hfx j₁ j₂ hj;rw[← hgEq j₁,← hgEq j₂] at this;exact this
    · rw[hfy j₁ j₂,← hgEq j₁,← hgEq j₂,q2 (g j₁) (hQP (hgQ j₁)) (g j₂) (hQP (hgQ j₂))]
  · rintro ⟨g,hgQ,hgx,hgy⟩
    refine ⟨fun j=>(fx (g j).1,fy (g j).2),fun j=>_d.mpr ⟨g j,hgQ j,rfl⟩,fun j₁ j₂ hj=>hx (g j₁) (hQP (hgQ j₁)) (g j₂) (hQP (hgQ j₂)) (hgx j₁ j₂ hj),fun j₁ j₂=>by rw[q2 (g j₁) (hQP (hgQ j₁)) (g j₂) (hQP (hgQ j₂))];exact hgy j₁ j₂⟩
 let P':=P.image fun p=>(fx p.1,fy p.2)
 have z3:P'.card=P.card:=by
  refine _bn fun p hp q hq heq=>?_
  have h1:p.1=q.1:=by
    rcases _aB p.1 q.1 with h | h | h
    · exact _0 (_C heq).1 (_a9 (hx p hp q hq h))
    · exact h
    · exact _0 (_C heq).1 (_D (hx q hq p hp h))
  have h2:p.2=q.2:=by
    rcases _aB p.2 q.2 with h | h | h
    · exact _0 (_C heq).2 (_a9 (hy p hp q hq h))
    · exact h
    · exact _0 (_C heq).2 (_D (hy q hq p hp h))
  exact _ax h1 h2
 have q0:∀ (a:ℕ) (α:_e (Fin a)) (px py:ℕ×ℕ),px∈P->py∈P ->(VC α P' (fx px.1,fy py.2)↔VC α P (px.1,py.2)):=by
  intro a α px py hpx hpy;unfold VC
  have hSW:SW P' (fx px.1,fy py.2)=(SW P (px.1,py.2)).image fun p=>(fx p.1,fy p.2):=by
    ext q;simp only[SW,P',_a,_d];simp only[Vs];constructor
    · rintro ⟨⟨p,hpP,rfl⟩,h1,h2⟩
      exact ⟨p,⟨hpP,(q3 p hpP px hpx).mp h1,(q2 p hpP py hpy).mp h2⟩,rfl⟩
    · rintro ⟨p,⟨hpP,h1,h2⟩,rfl⟩
      exact ⟨⟨p,hpP,rfl⟩,hx p hpP px hpx h1,hy p hpP py hpy h2⟩
  rw[hSW];exact q8 (_ap _ _) α
 have q1:∀ (b:ℕ) (β:_e (Fin b)) (px py:ℕ×ℕ),px∈P->py∈P ->(VD β P' (fx px.1,fy py.2)↔VD β P (px.1,py.2)):=by
  intro b β px py hpx hpy;unfold VD
  have hNE:NE P' (fx px.1,fy py.2)=(NE P (px.1,py.2)).image fun p=>(fx p.1,fy p.2):=by
    ext q;simp only[NE,P',_a,_d];simp only[Vs];constructor
    · rintro ⟨⟨p,hpP,rfl⟩,h1,h2⟩
      exact ⟨p,⟨hpP,(q3 px hpx p hpP).mp h1,(q2 py hpy p hpP).mp h2⟩,rfl⟩
    · rintro ⟨p,⟨hpP,h1,h2⟩,rfl⟩
      exact ⟨⟨p,hpP,rfl⟩,hx px hpx p hpP h1,hy py hpy p hpP h2⟩
  rw[hNE];exact q8 (_ap _ _) β
 have q9:∀ b:ℕ,WF (WY S (2*i)) (Vj b) P'↔WF (WY S (2*i)) (Vj b) P:=by
  intro b;let α:=WY S (2*i);let β:=Vj b
  have hIn:Wn α β P'=(Wn α β P).image fun p=>(fx p.1,fy p.2):=by
    ext q;simp only[Wn,P',_a,_d];constructor
    · rintro ⟨⟨p,hpP,rfl⟩,hu,hs⟩
      exact ⟨p,⟨hpP,(q0 _ α p p hpP hpP).mp hu,(q1 _ β p p hpP hpP).mp hs⟩,rfl⟩
    · rintro ⟨p,⟨hpP,hu,hs⟩,rfl⟩
      exact ⟨⟨p,hpP,rfl⟩,(q0 _ α p p hpP hpP).mpr hu,(q1 _ β p p hpP hpP).mpr hs⟩
  have z2:(Wn α β P').image _P=((Wn α β P).image _P).image fx:=by
    rw[hIn,Finset.image_image,Finset.image_image];rfl
  have z1:(Wn α β P').image _ar=((Wn α β P).image _ar).image fy:=by
    rw[hIn,Finset.image_image,Finset.image_image];rfl
  constructor
  · rintro ⟨x₁',x₂',x₃',y₁',y₂',y₃',hx12',hx23',hy12',hy23',hX',hY',hU11,hU12,hU21,hS33,hS23,hS32⟩
    have q7:∀ z∈({x₁',x₂',x₃'}:Finset ℕ),∃ p∈Wn α β P,fx p.1=z:=fun z hz=>by
      rw[← hX',z2] at hz;rcases _d.mp hz with ⟨x,hxIn,rfl⟩;rcases _d.mp hxIn with ⟨p,hpIn,rfl⟩;exact ⟨p,hpIn,rfl⟩
    have q6:∀ z∈({y₁',y₂',y₃'}:Finset ℕ),∃ p∈Wn α β P,fy p.2=z:=fun z hz=>by
      rw[← hY',z1] at hz;rcases _d.mp hz with ⟨y,hyIn,rfl⟩;rcases _d.mp hyIn with ⟨p,hpIn,rfl⟩;exact ⟨p,hpIn,rfl⟩
    rcases q7 x₁' (by simp) with ⟨px₁,hpx₁,hfx₁⟩
    rcases q7 x₂' (by simp) with ⟨px₂,hpx₂,hfx₂⟩
    rcases q7 x₃' (by simp) with ⟨px₃,hpx₃,hfx₃⟩
    rcases q6 y₁' (by simp) with ⟨py₁,hpy₁,hfy₁⟩
    rcases q6 y₂' (by simp) with ⟨py₂,hpy₂,hfy₂⟩
    rcases q6 y₃' (by simp) with ⟨py₃,hpy₃,hfy₃⟩
    have hpx₁P:=(_a.mp hpx₁).1;have hpx₂P:=(_a.mp hpx₂).1;have hpx₃P:=(_a.mp hpx₃).1;have hpy₁P:=(_a.mp hpy₁).1;have hpy₂P:=(_a.mp hpy₂).1;have hpy₃P:=(_a.mp hpy₃).1
    refine ⟨px₁.1,px₂.1,px₃.1,py₁.2,py₂.2,py₃.2,(q3 _ hpx₁P _ hpx₂P).mp (by rw[hfx₁,hfx₂];exact hx12'),(q3 _ hpx₂P _ hpx₃P).mp (by rw[hfx₂,hfx₃];exact hx23'),(q2 _ hpy₁P _ hpy₂P).mp (by rw[hfy₁,hfy₂];exact hy12'),(q2 _ hpy₂P _ hpy₃P).mp (by rw[hfy₂,hfy₃];exact hy23'),?_,?_,?_,?_,?_,?_,?_,?_⟩
    · ext x;simp only[_d,_aa,_O]
      constructor
      · rintro ⟨p,hpIn,rfl⟩
        have hpP:=(_a.mp hpIn).1
        have z0:fx p.1∈({x₁',x₂',x₃'}:Finset ℕ):=by
          rw[← hX',z2];exact _d.mpr ⟨p.1,_d.mpr ⟨p,hpIn,rfl⟩,rfl⟩
        simp only[_aa,_O] at z0
        have q5:∀ q∈P,fx p.1=fx q.1->p.1=q.1:=fun q hq h=>by
          rcases _aB p.1 q.1 with hlt | heq | hgt
          · exact _0 h (_a9 (hx p hpP q hq hlt))
          · exact heq
          · exact _0 h (_D (hx q hq p hpP hgt))
        rcases z0 with h | h | h
        · left;exact q5 px₁ hpx₁P (h.trans hfx₁.symm)
        · right;left;exact q5 px₂ hpx₂P (h.trans hfx₂.symm)
        · right;right;exact q5 px₃ hpx₃P (h.trans hfx₃.symm)
      · rintro (rfl | rfl | rfl)
        · exact ⟨px₁,hpx₁,rfl⟩
        · exact ⟨px₂,hpx₂,rfl⟩
        · exact ⟨px₃,hpx₃,rfl⟩
    · ext y;simp only[_d,_aa,_O]
      constructor
      · rintro ⟨p,hpIn,rfl⟩
        have hpP:=(_a.mp hpIn).1
        have z0:fy p.2∈({y₁',y₂',y₃'}:Finset ℕ):=by
          rw[← hY',z1];exact _d.mpr ⟨p.2,_d.mpr ⟨p,hpIn,rfl⟩,rfl⟩
        simp only[_aa,_O] at z0
        have q4:∀ q∈P,fy p.2=fy q.2->p.2=q.2:=fun q hq h=>by
          rcases _aB p.2 q.2 with hlt | heq | hgt
          · exact _0 h (_a9 (hy p hpP q hq hlt))
          · exact heq
          · exact _0 h (_D (hy q hq p hpP hgt))
        rcases z0 with h | h | h
        · left;exact q4 py₁ hpy₁P (h.trans hfy₁.symm)
        · right;left;exact q4 py₂ hpy₂P (h.trans hfy₂.symm)
        · right;right;exact q4 py₃ hpy₃P (h.trans hfy₃.symm)
      · rintro (rfl | rfl | rfl)
        · exact ⟨py₁,hpy₁,rfl⟩
        · exact ⟨py₂,hpy₂,rfl⟩
        · exact ⟨py₃,hpy₃,rfl⟩
    · rw[← q0 _ α px₁ py₁ hpx₁P hpy₁P,hfx₁,hfy₁];exact hU11
    · rw[← q0 _ α px₁ py₂ hpx₁P hpy₂P,hfx₁,hfy₂];exact hU12
    · rw[← q0 _ α px₂ py₁ hpx₂P hpy₁P,hfx₂,hfy₁];exact hU21
    · rw[← q1 _ β px₃ py₃ hpx₃P hpy₃P,hfx₃,hfy₃];exact hS33
    · rw[← q1 _ β px₂ py₃ hpx₂P hpy₃P,hfx₂,hfy₃];exact hS23
    · rw[← q1 _ β px₃ py₂ hpx₃P hpy₂P,hfx₃,hfy₂];exact hS32
  · rintro ⟨x₁,x₂,x₃,y₁,y₂,y₃,hx12,hx23,hy12,hy23,hX,hY,hU11,hU12,hU21,hS33,hS23,hS32⟩
    have q7:∀ z∈({x₁,x₂,x₃}:Finset ℕ),∃ p∈P,p.1=z:=fun z hz=>by
      rw[← hX] at hz;rcases _d.mp hz with ⟨p,hpIn,rfl⟩;exact ⟨p,(_a.mp hpIn).1,rfl⟩
    have q6:∀ z∈({y₁,y₂,y₃}:Finset ℕ),∃ p∈P,p.2=z:=fun z hz=>by
      rw[← hY] at hz;rcases _d.mp hz with ⟨p,hpIn,rfl⟩;exact ⟨p,(_a.mp hpIn).1,rfl⟩
    rcases q7 x₁ (by simp) with ⟨px₁,hpx₁,rfl⟩
    rcases q7 x₂ (by simp) with ⟨px₂,hpx₂,rfl⟩
    rcases q7 x₃ (by simp) with ⟨px₃,hpx₃,rfl⟩
    rcases q6 y₁ (by simp) with ⟨py₁,hpy₁,rfl⟩
    rcases q6 y₂ (by simp) with ⟨py₂,hpy₂,rfl⟩
    rcases q6 y₃ (by simp) with ⟨py₃,hpy₃,rfl⟩
    refine ⟨fx px₁.1,fx px₂.1,fx px₃.1,fy py₁.2,fy py₂.2,fy py₃.2,hx px₁ hpx₁ px₂ hpx₂ hx12,hx px₂ hpx₂ px₃ hpx₃ hx23,hy py₁ hpy₁ py₂ hpy₂ hy12,hy py₂ hpy₂ py₃ hpy₃ hy23,by rw[z2,hX];simp,by rw[z1,hY];simp,by rwa[q0 _ α px₁ py₁ hpx₁ hpy₁],by rwa[q0 _ α px₁ py₂ hpx₁ hpy₂],by rwa[q0 _ α px₂ py₁ hpx₂ hpy₁],by rwa[q1 _ β px₃ py₃ hpx₃ hpy₃],by rwa[q1 _ β px₂ py₃ hpx₂ hpy₃],by rwa[q1 _ β px₃ py₂ hpx₃ hpy₂]⟩
 change (((_n (P'.card+1)).filter (fun b=>WF (WY S (2*i)) (Vj b) P')).card:ℝ) =(((_n (P.card+1)).filter (fun b=>WF (WY S (2*i)) (Vj b) P)).card:ℝ)
 rw[z3];congr 1;congr 1;ext b;simp only[_a,q9 b]
lemma YO {M h_q r dx dy:ℕ} (hbound:(2*r+dx+1)*h_q<=M)
  (hboundy:(2*r+dy+1)*h_q<=M):
  (Wd M h_q r dx dy).card=h_q*h_q:=by
 let φ:Fin h_q×Fin h_q->Fin M×Fin M:=fun u =>(⟨(2*r+dx)*h_q+u.1.1,by have:=u.1.isLt;nlinarith⟩,⟨(2*r+dy)*h_q+u.2.1,by have:=u.2.isLt;nlinarith⟩)
 have q2:_au φ:=fun u₁ u₂ h =>_ax (_K (Nat.add_left_cancel (Fin.mk.inj (_C h).1)))
      (_K (Nat.add_left_cancel (Fin.mk.inj (_C h).2)))
 have heq:Wd M h_q r dx dy=_b.image φ:=by
  ext ⟨cx,cy⟩;simp only[Wd,_a,_g,true_and,_d];constructor
  · rintro ⟨h1,h2,h3,h4⟩
    have hx1:(2*r+dx+1)*h_q=(2*r+dx)*h_q+h_q:=by ring
    have hy1:(2*r+dy+1)*h_q=(2*r+dy)*h_q+h_q:=by ring
    have q1:cx.1-(2*r+dx)*h_q<h_q:=by omega
    have q0:cy.1-(2*r+dy)*h_q<h_q:=by omega
    exact ⟨(⟨cx.1-(2*r+dx)*h_q,q1⟩,⟨cy.1-(2*r+dy)*h_q,q0⟩),_ax (_K (_ba h1)) (_K (_ba h3))⟩
  · rintro ⟨⟨u,v⟩,h⟩
    have h1:=_J Fin.val (_C h).1;have h2:=_J Fin.val (_C h).2;dsimp only[φ] at h1 h2;have hu:=u.isLt;have hv:=v.isLt
    exact ⟨by omega,by nlinarith,by omega,by nlinarith⟩
 rw[heq,_N _ q2];simp
lemma ZI (M N_sq:ℕ) (g:Vv M M) (S:Finset ℕ):
   let h_q:=M/(2*N_sq)
   2*((_n N_sq).filter (fun r=>Vb M h_q r g)).card<=Vm S (W2 g):=by
 intro h_q
 set Z:=(_n N_sq).filter (fun r=>Vb M h_q r g)
 rw[Xy];let eZ:=Z.orderIsoOfFin rfl
 let rOf:Fin (2*Z.card)->ℕ:=fun k=>(eZ ⟨k.1/2,by have:=k.isLt;omega⟩).1
 have q2:∀ k:Fin (2*Z.card),Vb M h_q (rOf k) g:=fun k =>(_a.mp (eZ ⟨k.1/2,by have:=k.isLt;omega⟩).2).2
 let q0:Fin (2*Z.card)->Fin M×Fin M:=fun k =>if k.1/2∈S then if k.1 % 2=0 then _bd (q2 k).2.2.1 else _bd (q2 k).2.1
   else if k.1 % 2=0 then _bd (q2 k).1 else _bd (q2 k).2.2.2
 have q1:∀ k:Fin (2*Z.card),g (q0 k)=true /\
     ((k.1 % 2=0->(2*rOf k)*h_q<=(q0 k).1.1/\(q0 k).1.1<(2*rOf k+1)*h_q) /\
      (k.1 % 2≠0->(2*rOf k+1)*h_q<=(q0 k).1.1/\(q0 k).1.1<(2*rOf k+2)*h_q)) /\
     ((2*rOf k)*h_q<=(q0 k).2.1/\(q0 k).2.1<(2*rOf k+2)*h_q) /\
     ((k.1/2∈S->(k.1 % 2=0->(2*rOf k+1)*h_q<=(q0 k).2.1) /\
          (k.1 % 2≠0->(q0 k).2.1<(2*rOf k+1)*h_q)) /\
      (k.1/2∉S->(k.1 % 2=0->(q0 k).2.1<(2*rOf k+1)*h_q) /\
          (k.1 % 2≠0->(2*rOf k+1)*h_q<=(q0 k).2.1))):=by
   intro k;dsimp only[q0]
   by_cases hS:k.1/2∈S
   · simp only[_U hS]
     by_cases he:k.1 % 2=0
     · simp only[_U he]
       have hs:=_aH (q2 k).2.2.1;have hb:=(_a.mp hs.1).2
       refine ⟨hs.2,⟨fun _=>⟨by nlinarith,by nlinarith⟩,fun h=>_0 he h⟩,⟨by nlinarith,by nlinarith⟩,⟨fun _=>⟨fun _=>by nlinarith,fun h=>_0 he h⟩,fun h=>_0 hS h⟩⟩
     · simp only[_ac he]
       have hs:=_aH (q2 k).2.1;have hb:=(_a.mp hs.1).2
       refine ⟨hs.2,⟨fun h=>_0 h he,fun _=>⟨by nlinarith,by nlinarith⟩⟩,⟨by nlinarith,by nlinarith⟩,⟨fun _=>⟨fun h=>_0 h he,fun _=>by nlinarith⟩,fun h=>_0 hS h⟩⟩
   · simp only[_ac hS]
     by_cases he:k.1 % 2=0
     · simp only[_U he]
       have hs:=_aH (q2 k).1;have hb:=(_a.mp hs.1).2
       refine ⟨hs.2,⟨fun _=>⟨by nlinarith,by nlinarith⟩,fun h=>_0 he h⟩,⟨by nlinarith,by nlinarith⟩,⟨fun h=>_0 h hS,fun _=>⟨fun _=>by nlinarith,fun h=>_0 he h⟩⟩⟩
     · simp only[_ac he]
       have hs:=_aH (q2 k).2.2.2;have hb:=(_a.mp hs.1).2
       refine ⟨hs.2,⟨fun h=>_0 h he,fun _=>⟨by nlinarith,by nlinarith⟩⟩,⟨by nlinarith,by nlinarith⟩,⟨fun h=>_0 h hS,fun _=>⟨fun h=>_0 h he,fun _=>by nlinarith⟩⟩⟩
 refine ⟨fun k=>((q0 k).1.1,(q0 k).2.1),fun k=>_d.mpr ⟨q0 k,_a.mpr ⟨_g _,(q1 k).1⟩,rfl⟩,?_,?_⟩
 · intro k₁ k₂ hk
   have hklt:k₁.1<k₂.1:=_z.mp hk;have h1:=(q1 k₁).2.1;have h2:=(q1 k₂).2.1
   by_cases hq:k₁.1/2=k₂.1/2
   · have q3:rOf k₁=rOf k₂:=by dsimp only[rOf];congr 2;exact _K hq
     have he1:k₁.1 % 2=0:=by omega
     have he2:k₂.1 % 2≠0:=by omega
     have ha:=h1.1 he1;have hb:=h2.2 he2;rw[q3] at ha;dsimp only;omega
   · have q4:k₁.1/2<k₂.1/2:=by omega
     have q7:rOf k₁<rOf k₂:=eZ.strictMono (_z.mpr q4)
     have hx1:(q0 k₁).1.1<(2*rOf k₁+2)*h_q:=by
       by_cases he:k₁.1 % 2=0
       · have:=(h1.1 he).2;nlinarith
       · exact (h1.2 he).2
     have hx2:(2*rOf k₂)*h_q<=(q0 k₂).1.1:=by
       by_cases he:k₂.1 % 2=0
       · exact (h2.1 he).1
       · have:=(h2.2 he).1;nlinarith
     nlinarith
 · intro k₁ k₂
   have hwp:∀ k:Fin (2*Z.card),(WY S (2*Z.card) k).1/2=k.1/2:=by
     intro k;simp only[WY,_Z.coe_toPerm,XO]
     have hk:=k.isLt;split_ifs <;> dsimp only <;> omega
   have h1y:=(q1 k₁).2.2.1;have h2y:=(q1 k₂).2.2.1;have h1s:=(q1 k₁).2.2.2;have h2s:=(q1 k₂).2.2.2
   by_cases hq:k₁.1/2=k₂.1/2
   · have q3:rOf k₁=rOf k₂:=by dsimp only[rOf];congr 2;exact _K hq
     rw[_z];simp only[WY,_Z.coe_toPerm,XO,hq];have hk1:=k₁.isLt;have hk2:=k₂.isLt
     by_cases hS:k₂.1/2∈S
     · simp only[_U hS]
       have hS1:k₁.1/2∈S:=by rwa[hq]
       by_cases e1:k₁.1 % 2=0 <;> by_cases e2:k₂.1 % 2=0
       · have heq:k₁=k₂:=_K (by omega)
         subst heq;simp
       · have z1:k₁.1+1<2*Z.card:=by omega
         simp only[_U e1,_ac e2,_V z1];have ha:=(h1s.1 hS1).1 e1;have hb:=(h2s.1 hS).2 e2
         rw[q3] at ha;constructor <;> intro h <;> omega
       · have z0:k₂.1+1<2*Z.card:=by omega
         simp only[_ac e1,_U e2,_V z0];have ha:=(h1s.1 hS1).2 e1;have hb:=(h2s.1 hS).1 e2
         rw[q3] at ha;constructor <;> intro h <;> omega
       · have heq:k₁=k₂:=_K (by omega)
         subst heq;simp
     · simp only[_ac hS]
       have hS1:k₁.1/2∉S:=by rwa[hq]
       by_cases e1:k₁.1 % 2=0 <;> by_cases e2:k₂.1 % 2=0
       · have heq:k₁=k₂:=_K (by omega)
         subst heq;simp
       · have ha:=(h1s.2 hS1).1 e1;have hb:=(h2s.2 hS).2 e2
         rw[q3] at ha;constructor <;> intro h <;> omega
       · have ha:=(h1s.2 hS1).2 e1;have hb:=(h2s.2 hS).1 e2
         rw[q3] at ha;constructor <;> intro h <;> omega
       · have heq:k₁=k₂:=_K (by omega)
         subst heq;simp
   · rcases _bj hq with q4 | hgtq
     · have q7:rOf k₁<rOf k₂:=eZ.strictMono (_z.mpr q4)
       have q5:(q0 k₁).2.1<(q0 k₂).2.1:=by nlinarith
       have q8:WY S (2*Z.card) k₁<WY S (2*Z.card) k₂:=by
         rw[_z];have:=hwp k₁;have:=hwp k₂;omega
       exact iff_of_true q8 q5
     · have hrgt:rOf k₂<rOf k₁:=eZ.strictMono (_z.mpr hgtq)
       have q6:(q0 k₂).2.1<(q0 k₁).2.1:=by nlinarith
       have q9:WY S (2*Z.card) k₂<WY S (2*Z.card) k₁:=by
         rw[_z];have:=hwp k₁;have:=hwp k₂;omega
       exact iff_of_false (_bX.mpr (_p q9)) (_bX.mpr (_p q6))
lemma ZD
  (hgrid_split:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F:Vv a b->ℝ),W1 p F =∑ g_out:{c:Fin a×Fin b // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *∑ g_in:{c:Fin a×Fin b // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩))
  (hgrid_indep:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F₁ F₂:Vv a b->ℝ),(∀ g₁ g₂,(∀ c∈S,g₁ c=g₂ c)->F₁ g₁=F₁ g₂) ->(∀ g₁ g₂,(∀ c∉S,g₁ c=g₂ c)->F₂ g₁=F₂ g₂) ->W1 p (fun g=>F₁ g*F₂ g)=W1 p F₁*W1 p F₂)
  {T p:ℝ} {M:ℕ} (hT:(10:ℝ)^10<=T) (hM:4*T<=(M:ℝ))
  (hp0:0<=p) (hp1:p<=1) (hMp:(M:ℝ)^2*p=T^2):
  let q0:=_bb (T/2);let h_q:=M/(2*q0)
  WH (a:=M) (b:=M) p
    (fun g=>(((_n q0).filter (fun r=>Vb M h_q r g)).card:ℝ)<=(q0:ℝ)/400)<=1/100:=by
 intro q0 h_q
 have z1:0<T:=by positivity
 have v4:T/2-1<(q0:ℝ):=by
  have:=_aX (T/2);linarith
 have v3:(q0:ℝ)<=T/2:=_bv (by positivity)
 have v0:0<q0:=by
  have:(0:ℝ)<(q0:ℝ):=by linarith
  exact_mod_cast this
 have z7:(3/4:ℝ)*((M:ℝ)/T)<=(h_q:ℝ):=by
  have v7:(M:ℝ)/(2*(q0:ℝ))-1<=(h_q:ℝ):=by
    have h1:(2*q0)*(h_q+1)>M:=by
      have hm:=_a4 M (2*q0)
      have hmod:=_bC M (show 0<2*q0 by omega)
      have heq:2*q0*(h_q+1)=2*q0*(M/(2*q0))+2*q0:=by dsimp only[h_q];ring
      omega
    have h1R:(M:ℝ)<((h_q:ℝ)+1)*(2*(q0:ℝ)):=by
      have w5:(M:ℝ)<(2*(q0:ℝ))*((h_q:ℝ)+1):=by exact_mod_cast h1
      linarith only[w5,show (2*(q0:ℝ))*((h_q:ℝ)+1)=((h_q:ℝ)+1)*(2*(q0:ℝ)) by ring]
    have v8:0<2*(q0:ℝ):=by positivity
    have h2:=(div_lt_iff₀ v8).mpr h1R;linarith only[h2]
  have h2N:2*(q0:ℝ)<=T:=by linarith
  have w4:(M:ℝ)/T<=(M:ℝ)/(2*(q0:ℝ)):=_bf (_B M) (by positivity) h2N
  have h4:(1:ℝ)<=(1/4:ℝ)*((M:ℝ)/T):=by
    rw[← mul_div_assoc,_aq z1];linarith
  linarith only[v7,w4,h4]
 have h5:(1/2:ℝ)<=(h_q:ℝ)^2*p:=by
  have hsq:(9/16:ℝ)*((M:ℝ)/T)^2<=(h_q:ℝ)^2:=by
    have:=_ad (by positivity) z7 2
    linarith [show ((3/4:ℝ)*((M:ℝ)/T))^2=(9/16:ℝ)*((M:ℝ)/T)^2 by ring]
  have q6:=_w hsq hp0
  have heq:(9/16:ℝ)*((M:ℝ)/T)^2*p=9/16:=by
    rw[div_pow];field_simp[_D z1];linarith
  linarith
 have q3:∀ r<q0,∀ dx<2,∀ dy<2,(1/3:ℝ)<=WH (a:=M) (b:=M) p (fun g=>∃ c∈Wd M h_q r dx dy,g c=true):=by
  intro r hr dx hdx dy hdy
  have hbx:(2*r+dx+1)*h_q<=M:=by
    calc
      (2*r+dx+1)*h_q<=(2*q0)*h_q:=_ag h_q (by omega)
      _ <= M:=_bH M (2*q0)
  have hby:(2*r+dy+1)*h_q<=M:=by
    calc
      (2*r+dy+1)*h_q<=(2*q0)*h_q:=_ag h_q (by omega)
      _ <= M:=_bH M (2*q0)
  have w6:(Wd M h_q r dx dy).card=h_q*h_q:=YO hbx hby
  have z9:=Y9 (a:=M) (b:=M) p (fun g=>∃ c∈Wd M h_q r dx dy,g c=true)
  have q8:WH (a:=M) (b:=M) p (fun g=>¬ ∃ c∈Wd M h_q r dx dy,g c=true) =WH (a:=M) (b:=M) p (fun g=>∀ c∈Wd M h_q r dx dy,g c=false):=by
    unfold WH W1;refine _l rfl fun g _=>?_
    congr 1;dsimp only
    by_cases h:∃ c∈Wd M h_q r dx dy,g c=true
    · rw[_ac (_cj.mpr h),_ac]
      rintro hall;rcases h with ⟨c,hc,hct⟩;have:=hall c hc;simp[hct] at this
    · rw[_U h,_U]
      intro c hc;cases hgc:g c;rfl;exact _0 ⟨c,hc,hgc⟩ h
  rw[q8,Z7 hgrid_split,w6] at z9
  have v9:(1-p)^(h_q*h_q)<=_f (-((h_q:ℝ)^2*p)):=by
    have h1:1-p<=_f (-p):=by linarith [_aQ (-p)]
    calc
      (1-p)^(h_q*h_q)<=(_f (-p))^(h_q*h_q):=_ad (by linarith) h1 _
      _ = _f (-((h_q:ℝ)^2*p)):=by
        rw[← _W];congr 1;push_cast;ring
  have q7:_f (-(1/2:ℝ))<=2/3:=by
    have h1:(3/2:ℝ)<=_f (1/2:ℝ):=by linarith [_aQ (1/2:ℝ)]
    have h2:=_h h1 (_L (-(1/2:ℝ)))
    have w9:_f (-(1/2:ℝ))*_f (1/2:ℝ)=1:=by
      rw[← _am,neg_add_cancel,_a2]
    linarith
  have hle:(1-p)^(h_q*h_q)<=2/3:=v9.trans ((_aA.mpr (by linarith)).trans q7)
  linarith
 have q4:∀ r<q0,(1/100:ℝ)<=WH (a:=M) (b:=M) p (Vb M h_q r):=by
  intro r hr
  let B4:Fin 4->Finset (Fin M×Fin M):=fun q =>match q.1 with
    | 0=>Wd M h_q r 0 0
    | 1=>Wd M h_q r 1 0
    | 2=>Wd M h_q r 0 1
    | _=>Wd M h_q r 1 1
  let F4:Fin 4->Vv M M->ℝ:=fun q g=>if ∃ c∈B4 q,g c=true then 1 else 0
  have z8:∀ i∈(_b:Finset (Fin 4)),∀ j∈_b,i≠j->Disjoint (B4 i) (B4 j):=by
    intro i _ j _ hij;rw[_ay];intro c h1 h2
    fin_cases i <;> fin_cases j <;> try exact _0 rfl hij
    all_goals
      simp only[B4,Wd,_a,_bY] at h1 h2;omega
  have q2:WH (a:=M) (b:=M) p (Vb M h_q r) =W1 p (fun g=>∏ q:Fin 4,F4 q g):=by
    unfold WH W1;refine _l rfl fun g _=>?_
    congr 1;dsimp only;rw[Fin.prod_univ_four];dsimp only[Vb,F4,B4]
    by_cases h0:∃ c∈Wd M h_q r 0 0,g c=true <;>
    by_cases h1:∃ c∈Wd M h_q r 1 0,g c=true <;>
    by_cases h2:∃ c∈Wd M h_q r 0 1,g c=true <;>
    by_cases h3:∃ c∈Wd M h_q r 1 1,g c=true <;>
    simp[h0,h1,h2,h3]
  rw[q2,ZH hgrid_indep _b B4 z8 F4 (fun q _ g₁ g₂ h=>by
    dsimp only[F4]
    by_cases h1:∃ c∈B4 q,g₁ c=true
    · have h2:∃ c∈B4 q,g₂ c=true:=by rcases h1 with ⟨c,hc,hct⟩;exact ⟨c,hc,by rwa[← h c hc]⟩
      rw[_U h1,_U h2]
    · have h2:¬ ∃ c∈B4 q,g₂ c=true:=fun ⟨c,hc,hct⟩=>h1 ⟨c,hc,by rwa[h c hc]⟩
      rw[_ac h1,_ac h2])]
  rw[Fin.prod_univ_four]
  have q5:∀ q:Fin 4,W1 p (F4 q)=WH (a:=M) (b:=M) p (fun g=>∃ c∈B4 q,g c=true):=by
    intro q;have:=Y8 (a:=M) (b:=M) p 1 0 (fun g=>∃ c∈B4 q,g c=true);simpa[F4] using this
  rw[q5 0,q5 1,q5 2,q5 3]
  have z6:=q3 r hr 0 (by omega) 0 (by omega)
  have w2:=q3 r hr 1 (by omega) 0 (by omega)
  have z5:=q3 r hr 0 (by omega) 1 (by omega)
  have w1:=q3 r hr 1 (by omega) 1 (by omega)
  change (1/3:ℝ)<=WH p (fun g=>∃ c∈B4 0,g c=true) at z6
  change (1/3:ℝ)<=WH p (fun g=>∃ c∈B4 1,g c=true) at w2
  change (1/3:ℝ)<=WH p (fun g=>∃ c∈B4 2,g c=true) at z5
  change (1/3:ℝ)<=WH p (fun g=>∃ c∈B4 3,g c=true) at w1
  have h12:=_aN z6 w2 (by norm_num) (by linarith only[z6])
  have h34:=_aN z5 w1 (by norm_num) (by linarith only[z5])
  have v2:=_aN h12 h34 (by norm_num) (by linarith only[h12])
  linarith only[v2,show WH p (fun g=>∃ c∈B4 0,g c=true) *WH p (fun g=>∃ c∈B4 1,g c=true) *WH p (fun g=>∃ c∈B4 2,g c=true) *WH p (fun g=>∃ c∈B4 3,g c=true) =(WH p (fun g=>∃ c∈B4 0,g c=true)*WH p (fun g=>∃ c∈B4 1,g c=true)) *(WH p (fun g=>∃ c∈B4 2,g c=true)*WH p (fun g=>∃ c∈B4 3,g c=true)) by ring]
 let q9:ℕ->Finset (Fin M×Fin M):=fun r =>_b.filter (fun c:Fin M×Fin M =>2*r*h_q<=c.1.1/\c.1.1<(2*r+2)*h_q /\
    2*r*h_q<=c.2.1/\c.2.1<(2*r+2)*h_q)
 let q1:ℕ->Vv M M->ℝ:=fun r g=>if Vb M h_q r g then _f (-1) else 1
 have z4:W1 (a:=M) (b:=M) p (fun g=>∏ r∈_n q0,q1 r g) <=_f (-((q0:ℝ)/200)):=by
  rw[ZH hgrid_indep (_n q0) q9
    (fun r₁ _ r₂ _ hne=>_ay.mpr fun c h1 h2=>by
      simp only[q9,_a,_g,true_and] at h1 h2
      rcases _bj hne with h | h <;> nlinarith)
    q1
    (fun r _ g₁ g₂ h=>by
      dsimp only[q1];apply if_congr _ rfl rfl
      have v5:∀ dx<2,∀ dy<2,Wd M h_q r dx dy⊆q9 r:=fun dx hdx dy hdy c hc=>by
       have hb:=(_a.mp hc).2
       exact _a.mpr ⟨_g _,by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩
      have z2:∀ dx<2,∀ dy<2,(∃ c∈Wd M h_q r dx dy,g₁ c=true) ↔
        (∃ c∈Wd M h_q r dx dy,g₂ c=true):=fun dx hdx dy hdy =>
       exists_congr fun c=>and_congr_right fun hc=>by rw[h c (v5 dx hdx dy hdy hc)]
      unfold Vb
      rw[z2 0 (by omega) 0 (by omega),z2 1 (by omega) 0 (by omega),z2 0 (by omega) 1 (by omega),z2 1 (by omega) 1 (by omega)])]
  have v6:∀ r∈_n q0,W1 p (q1 r)<=_f (-(1/200:ℝ)):=by
    intro r hr
    have h1:W1 p (q1 r)=1-(1-_f (-1))*WH p (Vb M h_q r):=by
      unfold q1 WH W1
      calc
       ∑ g,Vn p g*(if Vb M h_q r g then _f (-1) else 1)
        = ∑ g,(Vn p g*1-(1-_f (-1))*(Vn p g*if Vb M h_q r g then 1 else 0)):=by
         refine _l rfl fun g _=>by split_ifs <;> ring
       _ = 1-(1-_f (-1))*∑ g,Vn p g*if Vb M h_q r g then 1 else 0:=by
         rw[Finset.sum_sub_distrib,← _x];simp only[_aW,Wt]
    rw[h1]
    have he1:_f (-1)<=1/2:=by
      have q6:=_h (_p Y5) (_L (-1))
      have w9:_f (-1)*_f 1=1:=by rw[← _am,neg_add_cancel,_a2]
      linarith
    have w0:=q4 r (_A.mp hr)
    have hle:1-(1-_f (-1))*WH p (Vb M h_q r)<=1-1/200:=by
      have v1:(1/2:ℝ)<=1-_f (-1):=by linarith only[he1]
      have q6:=_aN v1 w0 (by norm_num) (by linarith only[v1])
      linarith only[q6]
    exact hle.trans (by linarith [_aQ (-(1/200:ℝ))])
  calc
    ∏ r∈_n q0,W1 p (q1 r)
      <= ∏ _r∈_n q0,_f (-(1/200:ℝ)):=_b5 (fun r _=>_F fun g _ =>_Q (XB hp0 hp1 g) (by dsimp only[q1];split_ifs <;> positivity)) v6
    _ = _f (-((q0:ℝ)/200)):=by
       rw[_az,_ab,← _W];congr 1;ring
 have z0:∀ g:Vv M M,_f (-((q0:ℝ)/400)) *(if (((_n q0).filter (fun r=>Vb M h_q r g)).card:ℝ)<=(q0:ℝ)/400 then 1 else 0) <=∏ r∈_n q0,q1 r g:=by
  intro g
  have q2:∏ r∈_n q0,q1 r g =_f (-((((_n q0).filter (fun r=>Vb M h_q r g)).card:ℝ))):=by
    dsimp only[q1]
    rw[← Finset.prod_filter_mul_prod_filter_not (_n q0) (fun r=>Vb M h_q r g)]
    have h1:∏ r∈(_n q0).filter (fun r=>Vb M h_q r g),(if Vb M h_q r g then _f (-1) else 1) =(_f (-1))^((_n q0).filter (fun r=>Vb M h_q r g)).card:=by
      rw[_af rfl (fun r hr=>_U (_a.mp hr).2),_az]
    have h2:∏ r∈(_n q0).filter (fun r=>¬ Vb M h_q r g),(if Vb M h_q r g then _f (-1) else 1)=1:=by
      rw[_af rfl (fun r hr=>_ac (_a.mp hr).2),Finset.prod_const_one]
    rw[h1,h2,_aW,← _W];congr 1;ring
  rw[q2]
  split_ifs with hle
  · rw[_aW];exact _aA.mpr (by linarith)
  · rw[_bs];exact _L _
 have w3:_f (-((q0:ℝ)/400)) *WH (a:=M) (b:=M) p
      (fun g=>(((_n q0).filter (fun r=>Vb M h_q r g)).card:ℝ)<=(q0:ℝ)/400) <=
    _f (-((q0:ℝ)/200)):=by
  calc
    _ = W1 p (fun g=>_f (-((q0:ℝ)/400)) *(if (((_n q0).filter (fun r=>Vb M h_q r g)).card:ℝ)<=(q0:ℝ)/400 then 1 else 0)):=by
        unfold WH W1;rw[_x];refine _l rfl fun g _=>by ring
    _ <= W1 p (fun g=>∏ r∈_n q0,q1 r g):=XC hp0 hp1 z0
    _ <= _f (-((q0:ℝ)/200)):=z4
 have q6:=_h w3 (_L ((q0:ℝ)/400))
 have w8:_f ((q0:ℝ)/400)*(_f (-((q0:ℝ)/400)) *WH (a:=M) (b:=M) p
      (fun g=>(((_n q0).filter (fun r=>Vb M h_q r g)).card:ℝ)<=(q0:ℝ)/400)) =
    WH (a:=M) (b:=M) p
      (fun g=>(((_n q0).filter (fun r=>Vb M h_q r g)).card:ℝ)<=(q0:ℝ)/400):=by
  rw[← _bm,← _am,add_neg_cancel,_a2,_aV]
 have w7:_f ((q0:ℝ)/400)*_f (-((q0:ℝ)/200)) =_f (-((q0:ℝ)/400)):=by
  rw[← _am];congr 1;ring
 rw[w8,w7] at q6
 have h100:(100:ℝ)<=(q0:ℝ)/400:=by linarith
 have z3:_f (-((q0:ℝ)/400))<=1/100:=by
  have h1:(100:ℝ)<=_f ((q0:ℝ)/400):=by
    linarith [_aQ ((q0:ℝ)/400)]
  have h2:=_h h1 (_L (-((q0:ℝ)/400)))
  have w9:_f (-((q0:ℝ)/400))*_f ((q0:ℝ)/400)=1:=by
    rw[← _am,neg_add_cancel,_a2]
  linarith
 exact q6.trans z3
lemma Z9
   (h21b:∀ {S:Finset ℕ} {r:ℕ},(∀ i∈S,i<r) ->∀ {P:Finset (ℕ×ℕ)} {p q:ℕ×ℕ},p∈P->Vs p q ->2*r+1<=W8 S P p->W8 S P p+1<=W8 S P q)
   {S:Finset ℕ} {r:ℕ} (hS:∀ i∈S,i<r)
   {P:Finset (ℕ×ℕ)} {z:ℕ->ℕ×ℕ} {a b:ℕ}
   (ha_r:2*r+1<=a) (hab:a<b)
   (hzaP:z a∈P) (hzaL:W8 S P (z a)=a) (hzbL:W8 S P (z b)=b):
   VA (WN (z a) (z b) P)<=b-a-1:=by
 set m:=VA (WN (z a) (z b) P)
 by_cases hm0:m=0
 · omega
 rcases Wg.mp (_X:m<=VA (WN (z a) (z b) P)) with ⟨f,hfR,hfx,hfy⟩
 have hfP:∀ j:Fin m,f j∈P:=fun j=>(_a.mp (hfR j)).1
 have q1:∀ j:Fin m,Vs (z a) (f j):=fun j=>(_a.mp (hfR j)).2.1
 have q0:∀ j:Fin m,Vs (f j) (z b):=fun j=>(_a.mp (hfR j)).2.2
 have q3:∀ k (hk:k < m),a+k+1<=W8 S P (f ⟨k,hk⟩):=by
   intro k
   induction k with
   | zero =>
    intro hk
    have:=h21b hS hzaP (q1 ⟨0,hk⟩) (by omega)
    omega
   | succ k ih =>
    intro hk
    have hk':k < m:=by omega
    have hih:=ih hk'
    have hlt:Vs (f ⟨k,hk'⟩) (f ⟨k+1,hk⟩):=⟨hfx _ _ (_z.mpr (by dsimp only;omega)),(hfy _ _).mp (by simp[Vj,_z])⟩
    have:=h21b hS (hfP ⟨k,hk'⟩) hlt (by omega)
    omega
 have q4:=q3 (m-1) (by omega)
 have q2:=h21b hS (hfP ⟨m-1,by omega⟩) (q0 ⟨m-1,by omega⟩) (by omega)
 omega
lemma YP
  (hgrid_split:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F:Vv a b->ℝ),W1 p F =∑ g_out:{c:Fin a×Fin b // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *∑ g_in:{c:Fin a×Fin b // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩))
  (hgrid_indep:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F₁ F₂:Vv a b->ℝ),(∀ g₁ g₂,(∀ c∈S,g₁ c=g₂ c)->F₁ g₁=F₁ g₂) ->(∀ g₁ g₂,(∀ c∉S,g₁ c=g₂ c)->F₂ g₁=F₂ g₂) ->W1 p (fun g=>F₁ g*F₂ g)=W1 p F₁*W1 p F₂)
  {T p:ℝ} {M K x0 x1 y0 y1:ℕ} (hT_pos:0<T)
  (hM:100*((K+1:ℕ):ℝ)*T^2<=(M:ℝ))
  (hp0:0<=p) (hp1:p<=1) (hMp:(M:ℝ)^2*p=T^2)
  (hxlt:x0<x1) (hylt:y0<y1) (hxM:x1<=M) (hyM:y1<=M)
  (hbig:100*((K+1:ℕ):ℝ)^2<=((x1-x0:ℕ):ℝ)*((y1-y0:ℕ):ℝ)*p):
  WH (a:=M) (b:=M) p
    (fun g=>VA ((((_b.filter (fun c:Fin M×Fin M =>x0<=c.1.1/\c.1.1<x1/\y0<=c.2.1/\c.2.1<y1)).filter (fun c=>g c=true)).image
      (fun c=>(c.1.1,c.2.1))))<=2*K+2) <=
  _f (-(5*((K+1:ℕ):ℝ))):=by
 have z7:(0:ℝ)<(M:ℝ):=_E (by positivity) hM
 let cB:Finset (Fin M×Fin M):=_b.filter (fun c:Fin M×Fin M =>x0<=c.1.1/\c.1.1<x1/\y0<=c.2.1/\c.2.1<y1)
 let z2:Vv M M->Finset (ℕ×ℕ):=fun g =>(cB.filter (fun c=>g c=true)).image (fun c=>(c.1.1,c.2.1))
 let W:=x1-x0;let H:=y1-y0;let q0:=3*(K+1);let w_s:=W/q0;let h_s:=H/q0
 have q7:0<q0:=by dsimp only[q0];omega
 have z9:100*((K+1:ℕ):ℝ)^2*(M:ℝ)/T^2<=(W:ℝ):=by
  have h0:(H:ℝ)<=(M:ℝ):=by exact_mod_cast _ak (_bM y1 y0) hyM
  have h1:100*((K+1:ℕ):ℝ)^2<=(W:ℝ)*(M:ℝ)*p:=hbig.trans (_w (_h h0 (_B W)) hp0);rw[_aj (_aE hT_pos)];have q4:=_w h1 (_p z7)
  have heq:(W:ℝ)*(M:ℝ)*p*(M:ℝ)=(W:ℝ)*((M:ℝ)^2*p):=by ring
  rw[heq,hMp] at q4;linarith only[q4]
 have w0:100*((K+1:ℕ):ℝ)^2*(M:ℝ)/T^2<=(H:ℝ):=by
  have v9:(W:ℝ)<=(M:ℝ):=by exact_mod_cast _ak (_bM x1 x0) hxM
  have h1:100*((K+1:ℕ):ℝ)^2<=(M:ℝ)*(H:ℝ)*p:=hbig.trans (_w (_w v9 (_B H)) hp0);rw[_aj (_aE hT_pos)];have q4:=_w h1 (_p z7)
  have heq:(M:ℝ)*(H:ℝ)*p*(M:ℝ)=(H:ℝ)*((M:ℝ)^2*p):=by ring
  rw[heq,hMp] at q4;linarith only[q4]
 have v0:10*(q0:ℝ)<=(W:ℝ):=by
  have h1:100*((K+1:ℕ):ℝ)<=(M:ℝ)/T^2:=by rw[_aq (_aE hT_pos)];linarith only[hM]
  have h2:10*(q0:ℝ)<=100*((K+1:ℕ):ℝ)^2*((M:ℝ)/T^2):=by
    have hK1:(1:ℝ)<=((K+1:ℕ):ℝ):=by exact_mod_cast _aw K
    have hN:(q0:ℝ)=3*((K+1:ℕ):ℝ):=by dsimp only[q0];push_cast;ring
    nlinarith only[h1,hK1,hN]
  linarith only[h2,z9,show 100*((K+1:ℕ):ℝ)^2*(M:ℝ)/T^2 =100*((K+1:ℕ):ℝ)^2*((M:ℝ)/T^2) by ring]
 have v1:10*(q0:ℝ)<=(H:ℝ):=by
  have h1:100*((K+1:ℕ):ℝ)<=(M:ℝ)/T^2:=by rw[_aq (_aE hT_pos)];linarith only[hM]
  have h2:10*(q0:ℝ)<=100*((K+1:ℕ):ℝ)^2*((M:ℝ)/T^2):=by
    have hK1:(1:ℝ)<=((K+1:ℕ):ℝ):=by exact_mod_cast _aw K
    have hN:(q0:ℝ)=3*((K+1:ℕ):ℝ):=by dsimp only[q0];push_cast;ring
    nlinarith only[h1,hK1,hN]
  linarith only[h2,w0,show 100*((K+1:ℕ):ℝ)^2*(M:ℝ)/T^2 =100*((K+1:ℕ):ℝ)^2*((M:ℝ)/T^2) by ring]
 have q5:(0:ℝ)<(q0:ℝ):=_G.mpr q7
 have w5:(9/10:ℝ)*((W:ℝ)/(q0:ℝ))<=(w_s:ℝ):=by
  have h1:(W:ℝ)/(q0:ℝ)-1<=(w_s:ℝ):=by
    have w8:W<q0*(w_s+1):=by
      have hm:=_a4 W q0;have h6:=_bC W q7
      have heq:q0*(w_s+1)=q0*(W/q0)+q0:=by dsimp only[w_s];ring
      omega
    have hR:(W:ℝ)<((w_s:ℝ)+1)*(q0:ℝ):=by
      have z6:(W:ℝ)<(q0:ℝ)*((w_s:ℝ)+1):=by exact_mod_cast w8
      linarith only[z6,show (q0:ℝ)*((w_s:ℝ)+1)=((w_s:ℝ)+1)*(q0:ℝ) by ring]
    have:=(div_lt_iff₀ q5).mpr hR;linarith only[this]
  have h2:(1:ℝ)<=(1/10:ℝ)*((W:ℝ)/(q0:ℝ)):=by
    rw[← mul_div_assoc,_aq q5];linarith only[v0]
  linarith only[h1,h2]
 have w9:(9/10:ℝ)*((H:ℝ)/(q0:ℝ))<=(h_s:ℝ):=by
  have h1:(H:ℝ)/(q0:ℝ)-1<=(h_s:ℝ):=by
    have w8:H<q0*(h_s+1):=by
      have hm:=_a4 H q0;have h6:=_bC H q7
      have heq:q0*(h_s+1)=q0*(H/q0)+q0:=by dsimp only[h_s];ring
      omega
    have hR:(H:ℝ)<((h_s:ℝ)+1)*(q0:ℝ):=by
      have z6:(H:ℝ)<(q0:ℝ)*((h_s:ℝ)+1):=by exact_mod_cast w8
      linarith only[z6,show (q0:ℝ)*((h_s:ℝ)+1)=((h_s:ℝ)+1)*(q0:ℝ) by ring]
    have:=(div_lt_iff₀ q5).mpr hR;linarith only[this]
  have h2:(1:ℝ)<=(1/10:ℝ)*((H:ℝ)/(q0:ℝ)):=by
    rw[← mul_div_assoc,_aq q5];linarith only[v1]
  linarith only[h1,h2]
 have z0:(9:ℝ)<=(w_s:ℝ)*(h_s:ℝ)*p:=by
  have q4:=_aN w5 w9 (by positivity) (_B w_s)
  have w4:=_w q4 hp0
  have k0:(q0:ℝ)^2=9*((K+1:ℕ):ℝ)^2:=by
    dsimp only[q0];push_cast;ring
  have z5:(0:ℝ)<(q0:ℝ)^2:=by positivity
  have heq:(9/10:ℝ)*((W:ℝ)/(q0:ℝ))*((9/10:ℝ)*((H:ℝ)/(q0:ℝ)))*p =(81/100:ℝ)*((W:ℝ)*(H:ℝ)*p/(q0:ℝ)^2):=by ring
  rw[heq] at w4
  have v5:(100/9:ℝ)<=(W:ℝ)*(H:ℝ)*p/(q0:ℝ)^2:=by
    rw[_aq z5,k0];linarith only[hbig]
  linarith only[w4,v5]
 let q1:Fin q0->Finset (Fin M×Fin M):=fun r =>_b.filter (fun c:Fin M×Fin M =>x0+r.1*w_s<=c.1.1/\c.1.1<x0+(r.1+1)*w_s /\
    y0+r.1*h_s<=c.2.1/\c.2.1<y0+(r.1+1)*h_s)
 have z8:∀ r:Fin q0,q1 r⊆cB:=fun r c hc=>by
  have hb:=(_a.mp hc).2;have hx:(r.1+1)*w_s<=W:=_ak (_ag w_s r.isLt) (_bH W q0);have hy:(r.1+1)*h_s<=H:=_ak (_ag h_s r.isLt) (_bH H q0)
  exact _a.mpr ⟨_g _,by omega,by omega,by omega,by omega⟩
 have q9:∀ r:Fin q0,(q1 r).card=w_s*h_s:=by
  intro r;have hx:(r.1+1)*w_s<=W:=_ak (_ag w_s r.isLt) (_bH W q0);have hy:(r.1+1)*h_s<=H:=_ak (_ag h_s r.isLt) (_bH H q0)
  have hrw:(r.1+1)*w_s=r.1*w_s+w_s:=by ring
  have hrh:(r.1+1)*h_s=r.1*h_s+h_s:=by ring
  let φ:Fin w_s×Fin h_s->Fin M×Fin M:=fun u =>(⟨x0+r.1*w_s+u.1.1,by have:=u.1.isLt;omega⟩,⟨y0+r.1*h_s+u.2.1,by have:=u.2.isLt;omega⟩)
  have h8:_au φ:=fun u₁ u₂ h =>_ax (_K (Nat.add_left_cancel (Fin.mk.inj (_C h).1)))
            (_K (Nat.add_left_cancel (Fin.mk.inj (_C h).2)))
  have heq:q1 r=_b.image φ:=by
    ext ⟨cx,cy⟩;simp only[q1,_a,_g,true_and,_d];constructor
    · rintro ⟨h1,h2,h3,h4⟩
      exact ⟨(⟨cx.1-(x0+r.1*w_s),by omega⟩,⟨cy.1-(y0+r.1*h_s),by omega⟩),_ax (_K (_ba h1)) (_K (_ba h3))⟩
    · rintro ⟨⟨u,v⟩,h⟩
      have h1:=_J Fin.val (_C h).1;have h2:=_J Fin.val (_C h).2;dsimp only[φ] at h1 h2;have:=u.isLt;have:=v.isLt
      exact ⟨by omega,by omega,by omega,by omega⟩
  rw[heq,_N _ h8];simp
 let q2:Vv M M->Finset (Fin q0):=fun g =>_b.filter (fun r:Fin q0=>∀ c∈q1 r,g c=false)
 have z1:∀ g:Vv M M,VA (z2 g)<=2*K+2->K+1<=(q2 g).card:=by
  intro g hLIS
  let Hit:=_b.filter (fun r:Fin q0=>∃ c∈q1 r,g c=true)
  have h5:Hit.card<=2*K+2:=by
    refine _ak ?_ hLIS
    rw[Wg];let eH:=Hit.orderIsoOfFin rfl
    have q8:∀ j:Fin Hit.card,∃ c∈q1 (eH j).1,g c=true:=fun j=>(_a.mp (eH j).2).2
    let z3:Fin Hit.card->Fin M×Fin M:=fun j=>_bd (q8 j)
    have q3:∀ j:Fin Hit.card,z3 j∈q1 (eH j).1/\g (z3 j)=true:=fun j=>_aH (q8 j)
    refine ⟨fun j=>((z3 j).1.1,(z3 j).2.1),fun j=>_d.mpr ⟨z3 j,_a.mpr ⟨z8 _ (q3 j).1,(q3 j).2⟩,rfl⟩,fun j₁ j₂ hj=>?_,fun j₁ j₂=>?_⟩
    · have h1:=(_a.mp (q3 j₁).1).2
      have h2:=(_a.mp (q3 j₂).1).2;have q4:((eH j₁).1.1+1)*w_s<=(eH j₂).1.1*w_s:=_ag w_s (_z.mp (eH.strictMono hj));dsimp only;omega
    · simp only[Vj,_e.coe_one,id_eq]
      constructor
      · intro hj
        have h1:=(_a.mp (q3 j₁).1).2;have h2:=(_a.mp (q3 j₂).1).2;have q4:((eH j₁).1.1+1)*h_s<=(eH j₂).1.1*h_s:=_ag h_s (_z.mp (eH.strictMono hj));omega
      · intro hylt
        rcases _aB j₁ j₂ with h | rfl | h
        · exact h
        · exact _0 hylt (_4 _)
        · have h1:=(_a.mp (q3 j₁).1).2
          have h2:=(_a.mp (q3 j₂).1).2;have q4:((eH j₂).1.1+1)*h_s<=(eH j₁).1.1*h_s:=_ag h_s (_z.mp (eH.strictMono h));omega
  have q6:Hit.card+(q2 g).card=q0:=by
    have v6:Disjoint Hit (q2 g):=_ay.mpr fun r h1 h2=>by
        rcases (_a.mp h1).2 with ⟨c,hc,hct⟩;have:=(_a.mp h2).2 c hc;simp[hct] at this
    have w6:Hit∪q2 g=_b:=by
      ext r;simp only[Hit,q2,_aM,_a,_g,true_and,iff_true]
      by_cases h:∃ c∈q1 r,g c=true
      · exact Or.inl h
      · right;intro c hc;cases hg:g c;rfl;exact _0 ⟨c,hc,hg⟩ h
    rw[← _a0 v6,w6,_8,_7]
  dsimp only[q0] at q6;omega
 let fE:Fin q0->Vv M M->ℝ:=fun r g =>if ∀ c∈q1 r,g c=false then _f 8 else 1
 have w1:W1 (a:=M) (b:=M) p (fun g=>∏ r:Fin q0,fE r g)<=(2:ℝ)^q0:=by
  rw[ZH hgrid_indep _b q1
    (fun r₁ _ r₂ _ hne=>_ay.mpr fun c h1 h2=>by
      have hb1:=(_a.mp h1).2;have hb2:=(_a.mp h2).2
      rcases _bj (Fin.val_ne_of_ne hne) with h | h
      · have:(r₁.1+1)*w_s<=r₂.1*w_s:=_ag w_s h
        omega
      · have:(r₂.1+1)*w_s<=r₁.1*w_s:=_ag w_s h
        omega)
    fE
    (fun r _ g₁ g₂ h=>by
      dsimp only[fE]
      by_cases h1:∀ c∈q1 r,g₁ c=false
      · have h2:∀ c∈q1 r,g₂ c=false:=fun c hc=>by rw[← h c hc];exact h1 c hc
        rw[_U h1,_U h2]
      · have h2:¬ ∀ c∈q1 r,g₂ c=false:=fun hall=>h1 fun c hc=>by rw[h c hc];exact hall c hc
        rw[_ac h1,_ac h2])]
  have h9:∀ r:Fin q0,W1 p (fE r)<=2:=by
    intro r
    have h1:W1 p (fE r)=1+(_f 8-1)*(1-p)^(w_s*h_s):=by
      have w3:=Z7 hgrid_split (a:=M) (b:=M) p (q1 r);rw[q9 r] at w3;rw[← w3]
      exact Y8 (a:=M) (b:=M) p (_f 8) 1 (fun g=>∀ c∈q1 r,g c=false)
    rw[h1]
    have k1:(1-p)^(w_s*h_s)<=_f (-9):=by
      have h7:1-p<=_f (-p):=by linarith only[_aQ (-p)]
      calc
        (1-p)^(w_s*h_s)<=(_f (-p))^(w_s*h_s):=_ad (by linarith only[hp1]) h7 _
        _ = _f (-((w_s:ℝ)*(h_s:ℝ)*p)):=by
           rw[← _W];congr 1;push_cast;ring
        _ <= _f (-9):=_aA.mpr (by linarith only[z0])
    have w7:(_f 8-1)*_f (-9)<=1:=by
      have h2:_f 8*_f (-9)=_f (-1):=by rw[← _am];norm_num
      have h3:_f (-1)<=1:=Real.exp_le_one_iff.mpr (by norm_num)
      have h4:0<=_f (-9):=_L (-9)
      linarith only[h2,h3,h4,show (_f 8-1)*_f (-9)=_f 8*_f (-9)-_f (-9) by ring]
    have v3:0<=_f 8-1:=by linarith only[Real.one_le_exp (by norm_num:(0:ℝ)<=8)]
    linarith only[_h k1 v3,w7]
  calc
    ∏ r:Fin q0,W1 p (fE r)
      <= ∏ _r:Fin q0,(2:ℝ):=_b5 (fun r _=>_F fun g _ =>_Q (XB hp0 hp1 g) (by dsimp only[fE];split_ifs <;> positivity)) (fun r _=>h9 r)
    _ = (2:ℝ)^q0:=by rw[_az,_8,_7]
 have v2:∀ g:Vv M M,_f (8*((K+1:ℕ):ℝ))*(if VA (z2 g)<=2*K+2 then (1:ℝ) else 0) <=∏ r:Fin q0,fE r g:=by
  intro g
  have z4:∏ r:Fin q0,fE r g=_f (8*((q2 g).card:ℝ)):=by
    dsimp only[fE]
    rw[← Finset.prod_filter_mul_prod_filter_not _b (fun r:Fin q0=>∀ c∈q1 r,g c=false)]
    have h1:∏ r∈q2 g,(if ∀ c∈q1 r,g c=false then _f 8 else 1) =(_f 8)^(q2 g).card:=by
      rw[_af rfl (fun r hr=>_U (_a.mp hr).2),_az]
    have h2:∏ r∈_b.filter (fun r:Fin q0=>¬ ∀ c∈q1 r,g c=false),(if ∀ c∈q1 r,g c=false then _f 8 else 1)=1:=by
      rw[_af rfl (fun r hr=>_ac (_a.mp hr).2),Finset.prod_const_one]
    change (∏ r∈q2 g,(if ∀ c∈q1 r,g c=false then _f 8 else 1))*_=_
    rw[h1,h2,_aW,← _W];congr 1;ring
  rw[z4]
  split_ifs with hL
  · rw[_aW];apply _aA.mpr
    have hge:((K+1:ℕ):ℝ)<=((q2 g).card:ℝ):=_a7.mpr (z1 g hL);linarith only[hge]
  · rw[_bs];exact _L _
 have v4:_f (8*((K+1:ℕ):ℝ)) *WH (a:=M) (b:=M) p (fun g=>VA (z2 g)<=2*K+2)<=(2:ℝ)^q0:=by
  calc
    _ = W1 p (fun g=>_f (8*((K+1:ℕ):ℝ))*(if VA (z2 g)<=2*K+2 then 1 else 0)):=by
          unfold WH W1;rw[_x];refine _l rfl fun g _=>by ring
    _ <= W1 p (fun g=>∏ r:Fin q0,fE r g):=XC hp0 hp1 v2
    _ <= (2:ℝ)^q0:=w1
 have w2:(2:ℝ)^q0<=_f (3*((K+1:ℕ):ℝ)):=by
  have h1:(2:ℝ)^(3*(K+1))<=(_f 1)^(3*(K+1)):=_ad (by norm_num) (_p Y5) _
  rw[← _W] at h1;simpa[q0] using h1
 have q4:=_h (v4.trans w2) (_L (-(8*((K+1:ℕ):ℝ))))
 have v8:_f (-(8*((K+1:ℕ):ℝ)))*(_f (8*((K+1:ℕ):ℝ)) *WH (a:=M) (b:=M) p (fun g=>VA (z2 g)<=2*K+2)) =WH (a:=M) (b:=M) p (fun g=>VA (z2 g)<=2*K+2):=by
  rw[← _bm,← _am,neg_add_cancel,_a2,_aV]
 have v7:_f (-(8*((K+1:ℕ):ℝ)))*_f (3*((K+1:ℕ):ℝ)) =_f (-(5*((K+1:ℕ):ℝ))):=by
  rw[← _am];congr 1;ring
 rwa[v8,v7] at q4
lemma ZE
  (hgrid_split:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F:Vv a b->ℝ),W1 p F =∑ g_out:{c:Fin a×Fin b // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *∑ g_in:{c:Fin a×Fin b // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩))
  (hgrid_indep:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F₁ F₂:Vv a b->ℝ),(∀ g₁ g₂,(∀ c∈S,g₁ c=g₂ c)->F₁ g₁=F₁ g₂) ->(∀ g₁ g₂,(∀ c∉S,g₁ c=g₂ c)->F₂ g₁=F₂ g₂) ->W1 p (fun g=>F₁ g*F₂ g)=W1 p F₁*W1 p F₂)
  {T p:ℝ} {M K:ℕ} (hT:(10:ℝ)^10<=T)
  (hK_ge:10*_s T<=(K:ℝ))
  (hM:100*((K+1:ℕ):ℝ)*T^2<=(M:ℝ))
  (hp0:0<=p) (hp1:p<=1) (hMp:(M:ℝ)^2*p=T^2):
  WH (a:=M) (b:=M) p (fun g=>¬ Vh M K p g)<=1/100:=by
 have q3:0<T:=by positivity
 have v0:(0:ℝ)<(M:ℝ):=_E (by positivity) hM
 have v9:0<p:=by
  have:0<(M:ℝ)^2*p:=by rw[hMp];positivity
  exact pos_of_mul_pos_right this (_as _)
 let D:=_al (10*T^2);have w0:10*T^2<=(D:ℝ):=_aY _
 have v8:(D:ℝ)<10*T^2+1:=_bl (by positivity)
 have z4:0<D:=_G.mp (_E (by positivity) w0)
 let q0:=M/D+1;have q1:0<q0:=_aw _
 have v3:(q0:ℝ)<=(M:ℝ)/(5*T^2):=by
  have h1:((M/D:ℕ):ℝ)<=(M:ℝ)/(D:ℝ):=by
   rw[_aq (_G.mpr z4)];have z1:(M/D)*D<=M:=_bk M D;exact_mod_cast z1
  have h2:(M:ℝ)/(D:ℝ)<=(M:ℝ)/(10*T^2):=_bf (_p v0) (by positivity) w0
  have h3:(1:ℝ)<=(M:ℝ)/(10*T^2):=by
   rw[_aq (by positivity)]
   have:(1:ℝ)<=((K+1:ℕ):ℝ):=by exact_mod_cast _aw K
   nlinarith only[hM,this,_aE q3]
  have q6:(q0:ℝ)=((M/D:ℕ):ℝ)+1:=by dsimp only[q0];push_cast;ring
  have h5:(M:ℝ)/(10*T^2)+(M:ℝ)/(10*T^2)=(M:ℝ)/(5*T^2):=by ring
  linarith only[q6,h1,h2,h3,h5]
 let Idx:=Fin (D+1)×Fin (D+1)×Fin (D+1)×Fin (D+1)
 let k4:Idx->Finset (Fin M×Fin M):=fun q =>_b.filter (fun c:Fin M×Fin M =>q.1.1*q0<=c.1.1/\c.1.1<q.2.1.1*q0 /\
   q.2.2.1.1*q0<=c.2.1/\c.2.1<q.2.2.2.1*q0)
 let q4:Idx->Prop:=fun q =>q.1.1<q.2.1.1/\q.2.2.1.1<q.2.2.2.1 /\
  q.2.1.1*q0<=M/\q.2.2.2.1*q0<=M /\
  100*((K+1:ℕ):ℝ)^2 <=(((q.2.1.1-q.1.1)*q0:ℕ):ℝ)*(((q.2.2.2.1-q.2.2.1.1)*q0:ℕ):ℝ)*p
 let q2:Idx->Vv M M->Finset (ℕ×ℕ):=fun q g =>((k4 q).filter (fun c=>g c=true)).image (fun c=>(c.1.1,c.2.1))
 have w9:∀ g:Vv M M,¬ Vh M K p g ->∃ q∈_b.filter q4,VA (q2 q g)<=2*K+2:=by
  intro g hng;unfold Vh at hng;push Not at hng;rcases hng with ⟨e,x,z6,z5,hLIS,harea⟩
  have hx4:4*q0<x.1.1-e.1.1:=by
   by_contra hle;push Not at hle
   have h1:((x.1.1-e.1.1:ℕ):ℝ)<=4*(q0:ℝ):=by exact_mod_cast hle
   have h2:((x.2.1-e.2.1:ℕ):ℝ)<=(M:ℝ):=by exact_mod_cast _ak (_bM _ _) (_p x.2.isLt)
   have h3:((x.1.1-e.1.1:ℕ):ℝ)*((x.2.1-e.2.1:ℕ):ℝ)*p <=(4*((M:ℝ)/(5*T^2)))*(M:ℝ)*p:=by
    have q7:((x.1.1-e.1.1:ℕ):ℝ)<=4*((M:ℝ)/(5*T^2)):=by linarith
    have:=_aN q7 h2 (_B _) (by positivity)
    exact _w this hp0
   have h4:4*((M:ℝ)/(5*T^2))*(M:ℝ)*p=4/5:=by
    have z2:T^2≠0:=_D (_aE q3)
    calc
     4*((M:ℝ)/(5*T^2))*(M:ℝ)*p
      = 4/5*((M:ℝ)^2*p/T^2):=by ring
     _ = 4/5:=by rw[hMp,div_self z2,_aW]
   have hK1:(1:ℝ)<=((K+1:ℕ):ℝ)^2:=by
    have:(1:ℝ)<=((K+1:ℕ):ℝ):=by exact_mod_cast _aw K
    nlinarith
   linarith
  have hy4:4*q0<x.2.1-e.2.1:=by
   by_contra hle;push Not at hle
   have h1:((x.2.1-e.2.1:ℕ):ℝ)<=4*(q0:ℝ):=by exact_mod_cast hle
   have h2:((x.1.1-e.1.1:ℕ):ℝ)<=(M:ℝ):=by exact_mod_cast _ak (_bM _ _) (_p x.1.isLt)
   have h3:((x.1.1-e.1.1:ℕ):ℝ)*((x.2.1-e.2.1:ℕ):ℝ)*p <=(M:ℝ)*(4*((M:ℝ)/(5*T^2)))*p:=by
    have q7:((x.2.1-e.2.1:ℕ):ℝ)<=4*((M:ℝ)/(5*T^2)):=by linarith
    have:=_aN h2 q7 (_B _) (by positivity)
    exact _w this hp0
   have h4:(M:ℝ)*(4*((M:ℝ)/(5*T^2)))*p=4/5:=by
    have z2:T^2≠0:=_D (_aE q3)
    calc
     (M:ℝ)*(4*((M:ℝ)/(5*T^2)))*p
      = 4/5*((M:ℝ)^2*p/T^2):=by ring
     _ = 4/5:=by rw[hMp,div_self z2,_aW]
   have hK1:(1:ℝ)<=((K+1:ℕ):ℝ)^2:=by
    have:(1:ℝ)<=((K+1:ℕ):ℝ):=by exact_mod_cast _aw K
    nlinarith
   linarith
  have z3:M<D*q0:=by
   have hm:=_a4 M D;have z8:=_bC M z4
   have heq:D*q0=D*(M/D)+D:=by dsimp only[q0];ring
   omega
  have w6:x.1.1/q0<D+1:=by
   have:x.1.1/q0<D:=(Nat.div_lt_iff_lt_mul q1).mpr (_H x.1.isLt z3);omega
  have w3:x.2.1/q0<D+1:=by
   have:x.2.1/q0<D:=(Nat.div_lt_iff_lt_mul q1).mpr (_H x.2.isLt z3);omega
  let i₁:=e.1.1/q0+1;let i₂:=x.1.1/q0;let j₁:=e.2.1/q0+1;let j₂:=x.2.1/q0
  have k1:e.1.1 < i₁*q0:=by
   have hm:=_a4 e.1.1 q0;have z8:=_bC e.1.1 q1
   have heq:i₁*q0=q0*(e.1.1/q0)+q0:=by dsimp only[i₁];ring
   omega
  have k0:i₁*q0<=e.1.1+q0:=by
   have hle:=_bk e.1.1 q0
   have heq:i₁*q0=(e.1.1/q0)*q0+q0:=by dsimp only[i₁];ring
   omega
  have w7:i₂*q0<=x.1.1:=_bk x.1.1 q0
  have h9:x.1.1 < i₂*q0+q0:=by
   have hm:=_a4 x.1.1 q0;have z8:=_bC x.1.1 q1
   have heq:i₂*q0=q0*(x.1.1/q0):=by dsimp only[i₂];ring
   omega
  have h8:e.2.1<j₁*q0:=by
   have hm:=_a4 e.2.1 q0;have z8:=_bC e.2.1 q1
   have heq:j₁*q0=q0*(e.2.1/q0)+q0:=by dsimp only[j₁];ring
   omega
  have h7:j₁*q0<=e.2.1+q0:=by
   have hle:=_bk e.2.1 q0
   have heq:j₁*q0=(e.2.1/q0)*q0+q0:=by dsimp only[j₁];ring
   omega
  have w4:j₂*q0<=x.2.1:=_bk x.2.1 q0
  have h6:x.2.1<j₂*q0+q0:=by
   have hm:=_a4 x.2.1 q0;have z8:=_bC x.2.1 q1
   have heq:j₂*q0=q0*(x.2.1/q0):=by dsimp only[j₂];ring
   omega
  have w8:i₁ < i₂:=by
   by_contra hle;push Not at hle
   have:i₂*q0<=i₁*q0:=_ag q0 hle;omega
  have w5:j₁<j₂:=by
   by_contra hle;push Not at hle
   have:j₂*q0<=j₁*q0:=_ag q0 hle;omega
  let q:Idx:=(⟨i₁,by omega⟩,⟨i₂,w6⟩,⟨j₁,by omega⟩,⟨j₂,w3⟩)
  have v6:(x.1.1-e.1.1:ℝ)/2<=(((i₂-i₁)*q0:ℕ):ℝ):=by
   have z1:x.1.1-e.1.1<=2*((i₂-i₁)*q0):=by
    have w1:(i₂-i₁)*q0=i₂*q0-i₁*q0:=_b6 i₂ i₁ q0;rw[w1];omega
   have q5:((x.1.1-e.1.1:ℕ):ℝ)<=2*(((i₂-i₁)*q0:ℕ):ℝ):=by exact_mod_cast z1
   have q9:((x.1.1-e.1.1:ℕ):ℝ)=(x.1.1:ℝ)-(e.1.1:ℝ):=_bw (_p z6);linarith
  have v7:(x.2.1-e.2.1:ℝ)/2<=(((j₂-j₁)*q0:ℕ):ℝ):=by
   have z1:x.2.1-e.2.1<=2*((j₂-j₁)*q0):=by
    have w1:(j₂-j₁)*q0=j₂*q0-j₁*q0:=_b6 j₂ j₁ q0;rw[w1];omega
   have q5:((x.2.1-e.2.1:ℕ):ℝ)<=2*(((j₂-j₁)*q0:ℕ):ℝ):=by exact_mod_cast z1
   have q8:((x.2.1-e.2.1:ℕ):ℝ)=(x.2.1:ℝ)-(e.2.1:ℝ):=_bw (_p z5);linarith
  have w2:q4 q:=by
   refine ⟨w8,w5,_ak w7 (_p x.1.isLt),_ak w4 (_p x.2.isLt),?_⟩
   have q9:((x.1.1-e.1.1:ℕ):ℝ)=(x.1.1:ℝ)-(e.1.1:ℝ):=_bw (_p z6);have q8:((x.2.1-e.2.1:ℕ):ℝ)=(x.2.1:ℝ)-(e.2.1:ℝ):=_bw (_p z5)
   have h0:=_aN v6 v7 (by linarith [_B (α:=ℝ) (x.2.1-e.2.1)]) (_B _)
   have v5:=_w h0 hp0;rw[← q9,← q8] at v5;linarith
  have z0:q2 q g⊆WN (e.1.1,e.2.1) (x.1.1,x.2.1) (W2 g):=by
   intro pt hpt;rcases _d.mp hpt with ⟨c,hc,rfl⟩;have hc1:=(_a.mp hc).1;have hcg:=(_a.mp hc).2;have hcb:=(_a.mp hc1).2
   refine _a.mpr ⟨_d.mpr ⟨c,_a.mpr ⟨_g _,hcg⟩,rfl⟩,⟨by dsimp only[q] at hcb;omega,by dsimp only[q] at hcb;omega⟩,⟨by dsimp only[q] at hcb;omega,by dsimp only[q] at hcb;omega⟩⟩
  have v1:VA (q2 q g)<=2*K+2:=by
   have hle:VA (q2 q g)<=VA (WN (e.1.1,e.2.1) (x.1.1,x.2.1) (W2 g)):=by
    rw[Wg];rcases Wg.mp (_X:VA (q2 q g)<=VA (q2 q g)) with ⟨f,hf,hfx,hfy⟩
    exact ⟨f,fun k=>z0 (hf k),hfx,hfy⟩
   omega
  exact ⟨q,_a.mpr ⟨_g _,w2⟩,v1⟩
 have z7:∀ q∈_b.filter q4,WH (a:=M) (b:=M) p (fun g=>VA (q2 q g)<=2*K+2) <=_f (-(5*((K+1:ℕ):ℝ))):=by
  intro q hq;rcases (_a.mp hq).2 with ⟨w8,w5,hiM,hjM,hbig⟩;have z6:q.1.1*q0<q.2.1.1*q0:=Nat.mul_lt_mul_of_pos_right w8 q1;have z5:q.2.2.1.1*q0<q.2.2.2.1*q0:=Nat.mul_lt_mul_of_pos_right w5 q1;have q9:q.2.1.1*q0-q.1.1*q0=(q.2.1.1-q.1.1)*q0:=(_b6 _ _ _).symm;have q8:q.2.2.2.1*q0-q.2.2.1.1*q0=(q.2.2.2.1-q.2.2.1.1)*q0:=(_b6 _ _ _).symm
  rw[← q9,← q8] at hbig;exact YP hgrid_split hgrid_indep q3 hM hp0 hp1 hMp z6 z5 hiM hjM hbig
 calc
  WH (a:=M) (b:=M) p (fun g=>¬ Vh M K p g)
   <= WH (a:=M) (b:=M) p (fun g=>∃ q∈_b.filter q4,VA (q2 q g)<=2*K+2):=Xg hp0 hp1 w9
  _ <= ∑ q∈_b.filter q4,WH (a:=M) (b:=M) p (fun g=>VA (q2 q g)<=2*K+2):=Zn hp0 hp1 _ _
  _ <= ∑ _q∈_b.filter q4,_f (-(5*((K+1:ℕ):ℝ))):=_y z7
  _ <= (((D+1:ℕ):ℝ)^4)*_f (-(5*((K+1:ℕ):ℝ))):=by
    rw[_T,_ai]
    refine _w ?_ (_L _)
    have hle:(_b.filter q4).card<=(D+1)^4:=by
     calc
      _ <= (_b:Finset Idx).card:=_aP _ _
      _ = (D+1)^4:=by simp[Idx];ring
    exact_mod_cast hle
  _ <= 1/100:=by
    have hD1:((D+1:ℕ):ℝ)<=12*T^2:=by
     have k2:(1:ℝ)<=T^2:=by nlinarith only[hT]
     have q5:((D+1:ℕ):ℝ)=(D:ℝ)+1:=by push_cast;ring
     linarith only[q5,v8,k2]
    have hD4:((D+1:ℕ):ℝ)^4<=20736*T^8:=by
     have:=_ad (_B _) hD1 4
     linarith only[this,show (12*T^2)^4=20736*T^8 by ring]
    have z9:_f (-(5*((K+1:ℕ):ℝ)))<=(T^50)⁻¹:=by
     have h1:50*_s T<=5*((K+1:ℕ):ℝ):=by
      have q5:((K+1:ℕ):ℝ)=(K:ℝ)+1:=by push_cast;ring
      linarith only[q5,hK_ge]
     calc
      _f (-(5*((K+1:ℕ):ℝ)))
       <= _f (-(50*_s T)):=_aA.mpr (by linarith only[h1])
      _ = (T^50)⁻¹:=by
        rw[_bR,show (50:ℝ)*_s T=((50:ℕ):ℝ)*_s T by norm_num,_W,_bt q3]
    have v4:=_aN hD4 z9 (_L _) (by positivity)
    refine v4.trans ?_
    have k3:(2073600:ℝ)<=T^42:=by
     have hT1:(1:ℝ)<=T:=by linarith only[hT]
     have hT2:(10:ℝ)^10<=T^42:=by
      calc
       (10:ℝ)^10<=T:=hT
       _ = T^1:=(pow_one T).symm
       _ <= T^42:=_bZ hT1 (by norm_num)
     linarith only[hT2]
    have heq:20736*T^8*(T^50)⁻¹=20736/T^42:=by
     rw[div_eq_mul_inv,show T^50=T^8*T^42 by ring,mul_inv,← _bm,_bm (20736:ℝ),mul_inv_cancel₀ (pow_ne_zero 8 (_D q3)),_aW]
    have v2:0<T^42:=_ch q3 42
    rw[heq,_aK v2 (by norm_num)]
    linarith only[k3]
lemma XM {M:ℕ} {p A0 α β:ℝ}
  (hp:0<p) (hA0:0<A0) (hα:0<α) (hβ:0<β)
  (hX0:1<=A0*β/p) (hC:A0<=p/(α*β)):
  p*∑ dx∈_Y 1 M,∑ dy∈(_Y 1 M).filter (fun dy:ℕ=>(dx:ℝ)*(dy:ℝ)*p<=A0),_f (-(α*(dx:ℝ)+β*(dy:ℝ))) <=A0*(3+_s (p/(α*β*A0))):=by
 let X0:=A0*β/p;let X1:=1/α
 let q3:ℕ->ℝ:=fun dx =>∑ dy∈(_Y 1 M).filter (fun dy:ℕ=>(dx:ℝ)*(dy:ℝ)*p<=A0),_f (-(α*(dx:ℝ)+β*(dy:ℝ)))
 have q1:∀ dx∈_Y 1 M,q3 dx<=1/β:=fun dx _=>by
  calc
    q3 dx
      <= ∑ dy∈(_Y 1 M).filter (fun dy:ℕ=>(dx:ℝ)*(dy:ℝ)*p<=A0),_f (-(β*(dy:ℝ))):=_y fun dy _=>_aA.mpr (by linarith [_Q (_p hα) (_B (α:=ℝ) dx)])
    _ <= ∑ dy∈_Y 1 M,_f (-(β*(dy:ℝ))):=_S (_ap _ _) fun _ _ _=>_L _
    _ <= 1/β:=Z6 hβ M
 have q0:∀ dx∈_Y 1 M,q3 dx<=_f (-(α*(dx:ℝ)))*(A0/(p*(dx:ℝ))):=fun dx hdx=>by
  have q4:(0:ℝ)<(dx:ℝ):=_G.mpr (by have:=(_aU.mp hdx).1;omega)
  have q7:(_Y 1 M).filter (fun dy:ℕ=>(dx:ℝ)*(dy:ℝ)*p<=A0) ⊆Finset.Icc 1 (_bb (A0/(p*(dx:ℝ)))):=by
    intro dy hdy;have h1:=(_aU.mp (_a.mp hdy).1).1;have h2:=(_a.mp hdy).2
    have hle:(dy:ℝ)<=A0/(p*(dx:ℝ)):=by
      rw[_aq (_ce hp q4)];linarith only[h2,show (dy:ℝ)*(p*(dx:ℝ))=(dx:ℝ)*(dy:ℝ)*p by ring]
    exact Finset.mem_Icc.mpr ⟨h1,Nat.le_floor hle⟩
  calc
    q3 dx
      <= ∑ _dy∈(_Y 1 M).filter (fun dy:ℕ=>(dx:ℝ)*(dy:ℝ)*p<=A0),_f (-(α*(dx:ℝ))):=_y fun dy _=>_aA.mpr (by linarith [_Q (_p hβ) (_B (α:=ℝ) dy)])
    _ = (((_Y 1 M).filter (fun dy:ℕ=>(dx:ℝ)*(dy:ℝ)*p<=A0)).card:ℝ) *_f (-(α*(dx:ℝ))):=by rw[_T,_ai]
    _ <= (_bb (A0/(p*(dx:ℝ))):ℝ)*_f (-(α*(dx:ℝ))):=by
       refine _w ?_ (_L _)
       have z0:((_Y 1 M).filter (fun dy:ℕ=>(dx:ℝ)*(dy:ℝ)*p<=A0)).card <=_bb (A0/(p*(dx:ℝ))):=(_2 q7).trans (by rw[Nat.card_Icc];omega)
       exact_mod_cast z0
    _ <= (A0/(p*(dx:ℝ)))*_f (-(α*(dx:ℝ))):=_w (_bv (by positivity)) (_L _)
    _ = _f (-(α*(dx:ℝ)))*(A0/(p*(dx:ℝ))):=by ring
 have z1:∑ dx∈_Y 1 M,q3 dx <=(∑ dx∈(_Y 1 M).filter (fun dx:ℕ=>(dx:ℝ)<=X0),(1/β)) +(∑ dx∈(_Y 1 M).filter (fun dx:ℕ=>X0<(dx:ℝ)/\(dx:ℝ)<=X1),(A0/p)*(1/(dx:ℝ))) +(∑ dx∈_Y 1 M,(A0*α/p)*_f (-(α*(dx:ℝ)))):=by
  rw[_av,_av,← _5,← _5]
  refine _y fun dx hdx=>?_
  have w5:0<=(if (dx:ℝ)<=X0 then 1/β else 0):=by split_ifs <;> positivity
  have w0:0<=(if X0<(dx:ℝ)/\(dx:ℝ)<=X1 then (A0/p)*(1/(dx:ℝ)) else 0):=by split_ifs <;> positivity
  have z9:0<=(A0*α/p)*_f (-(α*(dx:ℝ))):=by positivity
  by_cases h1:(dx:ℝ)<=X0
  · rw[_U h1];linarith only[q1 dx hdx,w0,z9]
  · by_cases h2:(dx:ℝ)<=X1
    · have h12:X0<(dx:ℝ)/\(dx:ℝ)<=X1:=⟨_b9.mp h1,h2⟩
      rw[_ac h1,_U h12];have z5:=q0 dx hdx
      have v0:_f (-(α*(dx:ℝ)))<=1:=Real.exp_le_one_iff.mpr (by linarith [_Q (_p hα) (_B (α:=ℝ) dx)])
      have q8:_f (-(α*(dx:ℝ)))*(A0/(p*(dx:ℝ)))<=(A0/p)*(1/(dx:ℝ)):=by
       have:A0/(p*(dx:ℝ))=(A0/p)*(1/(dx:ℝ)):=by ring
       rw[this];nlinarith [show 0<=(A0/p)*(1/(dx:ℝ)) by positivity]
      linarith only[z5,q8,z9]
    · have hgt:X1<(dx:ℝ):=_b9.mp h2
      have z5:=q0 dx hdx
      have q4:(0:ℝ)<(dx:ℝ):=_G.mpr (by have:=(_aU.mp hdx).1;omega)
      have w7:1/(dx:ℝ)<=α:=by
       rw[_aj q4];have:=(div_lt_iff₀ hα).mp hgt;linarith only[this]
      have q8:_f (-(α*(dx:ℝ)))*(A0/(p*(dx:ℝ)))<=(A0*α/p)*_f (-(α*(dx:ℝ))):=by
       have heq:A0/(p*(dx:ℝ))=(A0/p)*(1/(dx:ℝ)):=by ring
       have h1':(A0/p)*(1/(dx:ℝ))<=A0*α/p:=by
        have:=_h w7 (show 0<=A0/p by positivity)
        linarith only[this,show (A0/p)*α=A0*α/p by ring]
       have:=_h h1' (_L (-(α*(dx:ℝ))))
       rw[← heq] at this;linarith only[this,show _f (-(α*(dx:ℝ)))*(A0*α/p)=(A0*α/p)*_f (-(α*(dx:ℝ))) by ring]
      linarith only[z5,q8,w5,w0]
 have z4:∑ dx∈(_Y 1 M).filter (fun dx:ℕ=>(dx:ℝ)<=X0),(1/β)<=A0/p:=by
  rw[_T,_ai]
  have q7:(_Y 1 M).filter (fun dx:ℕ=>(dx:ℝ)<=X0)⊆Finset.Icc 1 (_bb X0):=fun dx hdx =>Finset.mem_Icc.mpr ⟨(_aU.mp (_a.mp hdx).1).1,Nat.le_floor (_a.mp hdx).2⟩
  have z0:(((_Y 1 M).filter (fun dx:ℕ=>(dx:ℝ)<=X0)).card:ℝ)<=X0:=by
    have w6:((_Y 1 M).filter (fun dx:ℕ=>(dx:ℝ)<=X0)).card<=_bb X0:=(_2 q7).trans (by rw[Nat.card_Icc];omega)
    exact (_a7.mpr w6).trans (_bv (by positivity))
  have q9:=_w z0 (show 0<=1/β by positivity)
  have heq:X0*(1/β)=A0/p:=by dsimp only[X0];field_simp[_D hβ,_D hp]
  linarith only[q9,heq]
 have z3:∑ dx∈(_Y 1 M).filter (fun dx:ℕ=>X0<(dx:ℝ)/\(dx:ℝ)<=X1),(A0/p)*(1/(dx:ℝ)) <=(A0/p)*(1+_s (p/(α*β*A0))):=by
  rw[← _x]
  refine _h ?_ (by positivity)
  let q2:=_al X0;let q5:=_bb X1
  have w3:1<=q2:=by
    have:(1:ℝ)<=(q2:ℝ):=hX0.trans (_aY X0);exact_mod_cast this
  have q7:(_Y 1 M).filter (fun dx:ℕ=>X0<(dx:ℝ)/\(dx:ℝ)<=X1)⊆Finset.Icc q2 q5:=fun dx hdx =>Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (_p (_a.mp hdx).2.1),Nat.le_floor (_a.mp hdx).2.2⟩
  have q6:1<=p/(α*β*A0):=by
    rw[one_le_div (by positivity)]
    have:=(_aq (_ce hα hβ)).mp hC
    linarith only[this,show α*β*A0=A0*(α*β) by ring]
  by_cases hab:q2<=q5
  · calc
      ∑ dx∈(_Y 1 M).filter (fun dx:ℕ=>X0<(dx:ℝ)/\(dx:ℝ)<=X1),(1/(dx:ℝ))
       <= ∑ dx∈Finset.Icc q2 q5,(1/(dx:ℝ)):=_S q7 fun _ _ _=>by positivity
      _ <= 1+_s ((q5:ℝ)/(q2:ℝ)):=Y6 w3 hab
      _ <= 1+_s (p/(α*β*A0)):=by
        have hba:(q5:ℝ)/(q2:ℝ)<=p/(α*β*A0):=by
         have w2:(q5:ℝ)<=X1:=_bv (by positivity)
         have z8:X0<=(q2:ℝ):=_aY X0
         have w9:(q5:ℝ)/(q2:ℝ)<=X1/X0:=div_le_div₀ (by positivity) w2 (by positivity) z8
         have heq:X1/X0=p/(α*β*A0):=by
          dsimp only[X0,X1];field_simp[_D hα,_D hβ,_D hp,_D hA0]
         linarith only[w9,heq]
        have z6:(0:ℝ)<(q5:ℝ):=_G.mpr (by omega)
        have z7:(0:ℝ)<(q2:ℝ):=_G.mpr (by omega)
        linarith only[Real.log_le_log (_b8 z6 z7) hba]
  · have w8:Finset.Icc q2 q5=∅:=Finset.Icc_eq_empty hab
    have w1:(_Y 1 M).filter (fun dx:ℕ=>X0<(dx:ℝ)/\(dx:ℝ)<=X1)=∅:=Finset.subset_empty.mp (w8 ▸ q7)
    rw[w1,Finset.sum_empty];linarith only[Real.log_nonneg q6]
 have z2:∑ dx∈_Y 1 M,(A0*α/p)*_f (-(α*(dx:ℝ)))<=A0/p:=by
  rw[← _x]
  have q9:=_h (Z6 hα M) (show 0<=A0*α/p by positivity)
  have heq:A0*α/p*(1/α)=A0/p:=by field_simp[_D hα,_D hp]
  linarith only[q9,heq]
 have w4:∑ dx∈_Y 1 M,q3 dx<=(A0/p)*(3+_s (p/(α*β*A0))):=by
  linarith only[z1,z4,z3,z2]
 have q9:=_h w4 (_p hp)
 have heq:p*((A0/p)*(3+_s (p/(α*β*A0))))=A0*(3+_s (p/(α*β*A0))):=by
  field_simp[_D hp]
 linarith only[q9,heq]
lemma Yp (M:ℕ) (p A0 α β:ℝ) (g:Vv M M):
  ∀ k u,0<=We M p A0 α β g k u:=by
 intro k
 induction k with
 | zero =>
  intro u;unfold We
  exact _Q (by split_ifs <;> norm_num) (_F fun v _=>by split_ifs <;> positivity)
 | succ k ih =>
  intro u;unfold We
  refine _Q (by split_ifs <;> norm_num) (_F fun v _=>?_)
  exact _Q (_Q (by split_ifs <;> norm_num) (_L _))
   (_F fun u' _=>_Q (_L _) (ih u'))
lemma Xa (M:ℕ) (p A0 α β:ℝ):
  ∀ k u (g₁ g₂:Vv M M),(∀ c:Fin M×Fin M,u.1.1<=c.1.1->u.2.1<=c.2.1->g₁ c=g₂ c) ->We M p A0 α β g₁ k u=We M p A0 α β g₂ k u:=by
 intro k
 induction k with
 | zero =>
  intro u g₁ g₂ h;unfold We;rw[h u _X _X];congr 1
  refine _l rfl fun v hv=>?_
  have hlt:=(_a.mp hv).2;rw[h v (_p hlt.1) (_p hlt.2.1)]
 | succ k ih =>
  intro u g₁ g₂ h;unfold We;rw[h u _X _X];congr 1
  refine _l rfl fun v hv=>?_
  have hlt:=(_a.mp hv).2;rw[h v (_p hlt.1) (_p hlt.2.1)];congr 1
  refine _l rfl fun u' hu'=>?_
  have hlt':=(_a.mp hu').2
  rw[ih u' g₁ g₂ fun c h1 h2=>h c (by omega) (by omega)]
lemma ZJ
  (hgrid_split:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F:Vv a b->ℝ),W1 p F =∑ g_out:{c:Fin a×Fin b // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *∑ g_in:{c:Fin a×Fin b // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩))
  (hgrid_indep:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F₁ F₂:Vv a b->ℝ),(∀ g₁ g₂,(∀ c∈S,g₁ c=g₂ c)->F₁ g₁=F₁ g₂) ->(∀ g₁ g₂,(∀ c∉S,g₁ c=g₂ c)->F₂ g₁=F₂ g₂) ->W1 p (fun g=>F₁ g*F₂ g)=W1 p F₁*W1 p F₂)
  {M:ℕ} {p A0 α β S_thin S_gap:ℝ} (hp0:0<=p) (_hp1:p<=1)
  (hSthin_nn:0<=S_thin) (hSgap_nn:0<=S_gap)
  (hSthin:∀ u:Fin M×Fin M,p*∑ v∈_b.filter (fun c:Fin M×Fin M =>u.1.1<c.1.1/\u.2.1<c.2.1 /\
    ((c.1.1-u.1.1:ℕ):ℝ)*((c.2.1-u.2.1:ℕ):ℝ)*p<=A0),
    _f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ)))<=S_thin)
  (hSgap:∀ v:Fin M×Fin M,p*∑ u'∈_b.filter (fun c:Fin M×Fin M=>v.1.1<c.1.1/\v.2.1<c.2.1),_f (-(α*((u'.1.1-v.1.1:ℕ):ℝ)+β*((u'.2.1-v.2.1:ℕ):ℝ)))<=S_gap):
  ∀ k u,W1 (a:=M) (b:=M) p (fun g=>We M p A0 α β g k u) <=p*S_thin^(k+1)*S_gap^k:=by
 have q0:∀ c:Fin M×Fin M,W1 (a:=M) (b:=M) p (fun g=>if g c=true then (1:ℝ) else 0)=p:=fun c=>by
  have:=Yo hgrid_split (a:=M) (b:=M) p {c};simpa[WH] using this
 intro k
 induction k with
 | zero =>
  intro u;unfold We
  rw[hgrid_indep {u} p _ _ (fun g₁ g₂ h=>by rw[h u (Finset.mem_singleton_self u)])
   (fun g₁ g₂ h=>_l rfl fun v hv=>by
    have hlt:=(_a.mp hv).2
    have hne:v≠u:=fun e=>by rw[e] at hlt;exact _4 _ hlt.1
    rw[h v (by simp[hne])])]
  rw[q0 u,Z1]
  have q3:∀ v:Fin M×Fin M,W1 p (fun g=>(if g v=true then (1:ℝ) else 0) *_f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ)))) =p*_f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ))):=fun v=>by
   have q1:W1 p (fun g=>(if g v=true then (1:ℝ) else 0) *_f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ)))) =_f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ))) *W1 p (fun g=>if g v=true then (1:ℝ) else 0):=by
    unfold W1;rw[_x];refine _l rfl fun g _=>by ring
   rw[q1,q0 v];ring
  simp_rw[q3,← _x];rw[_b4,pow_one,pow_zero,_aW];exact _h (hSthin u) hp0
 | succ k ih =>
  intro u;unfold We
  rw[hgrid_indep {u} p _ _ (fun g₁ g₂ h=>by rw[h u (Finset.mem_singleton_self u)])
   (fun g₁ g₂ h=>_l rfl fun v hv=>by
    have hlt:=(_a.mp hv).2
    have hne:v≠u:=fun e=>by rw[e] at hlt;exact _4 _ hlt.1
    rw[h v (Finset.notMem_singleton.mpr hne)];congr 1
    refine _l rfl fun u' hu'=>?_
    have q5:=(_a.mp hu').2;congr 1
    exact Xa M p A0 α β k u' g₁ g₂ fun c h1 h2 =>h c (by simp only[_O];intro e;subst e;omega))]
  rw[q0 u,Z1]
  have q2:∀ v∈_b.filter (fun c:Fin M×Fin M =>u.1.1<c.1.1/\u.2.1<c.2.1 /\
    ((c.1.1-u.1.1:ℕ):ℝ)*((c.2.1-u.2.1:ℕ):ℝ)*p<=A0),
    W1 p (fun g=>(if g v=true then (1:ℝ) else 0) *_f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ))) *∑ u'∈_b.filter (fun c:Fin M×Fin M=>v.1.1<c.1.1/\v.2.1<c.2.1),_f (-(α*((u'.1.1-v.1.1:ℕ):ℝ)+β*((u'.2.1-v.2.1:ℕ):ℝ))) *We M p A0 α β g k u') <=
    (p*_f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ)))) *
    (S_gap*(S_thin^(k+1)*S_gap^k)):=by
   intro v _
   have q4:W1 p (fun g=>((if g v=true then (1:ℝ) else 0) *_f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ)))) *∑ u'∈_b.filter (fun c:Fin M×Fin M=>v.1.1<c.1.1/\v.2.1<c.2.1),_f (-(α*((u'.1.1-v.1.1:ℕ):ℝ)+β*((u'.2.1-v.2.1:ℕ):ℝ))) *We M p A0 α β g k u') =(p*_f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ)))) *∑ u'∈_b.filter (fun c:Fin M×Fin M=>v.1.1<c.1.1/\v.2.1<c.2.1),_f (-(α*((u'.1.1-v.1.1:ℕ):ℝ)+β*((u'.2.1-v.2.1:ℕ):ℝ))) *W1 p (fun g=>We M p A0 α β g k u'):=by
    rw[hgrid_indep {v} p _ _ (fun g₁ g₂ h=>by rw[h v (Finset.mem_singleton_self v)])
      (fun g₁ g₂ h=>_l rfl fun u' hu'=>by
       have q5:=(_a.mp hu').2
       congr 1;exact Xa M p A0 α β k u' g₁ g₂ fun c h1 h2 =>h c (by simp only[_O];intro e;subst e;omega))]
    congr 1
    · have q1:W1 p (fun g=>(if g v=true then (1:ℝ) else 0) *_f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ)))) =_f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ))) *W1 p (fun g=>if g v=true then (1:ℝ) else 0):=by
       unfold W1;rw[_x];refine _l rfl fun g _=>by ring
      rw[q1,q0 v];ring
    · rw[Z1]
      refine _l rfl fun u' _=>?_
      unfold W1;rw[_x];refine _l rfl fun g _=>by ring
   rw[q4]
   refine _h ?_ (_Q hp0 (_L _))
   calc
    ∑ u'∈_b.filter (fun c:Fin M×Fin M=>v.1.1<c.1.1/\v.2.1<c.2.1),_f (-(α*((u'.1.1-v.1.1:ℕ):ℝ)+β*((u'.2.1-v.2.1:ℕ):ℝ))) *W1 p (fun g=>We M p A0 α β g k u')
      <= ∑ u'∈_b.filter (fun c:Fin M×Fin M=>v.1.1<c.1.1/\v.2.1<c.2.1),_f (-(α*((u'.1.1-v.1.1:ℕ):ℝ)+β*((u'.2.1-v.2.1:ℕ):ℝ))) *(p*S_thin^(k+1)*S_gap^k):=_y fun u' _=>_h (ih u') (_L _)
    _ = (p*∑ u'∈_b.filter (fun c:Fin M×Fin M=>v.1.1<c.1.1/\v.2.1<c.2.1),_f (-(α*((u'.1.1-v.1.1:ℕ):ℝ)+β*((u'.2.1-v.2.1:ℕ):ℝ)))) *(S_thin^(k+1)*S_gap^k):=by rw[← _an];ring
    _ <= S_gap*(S_thin^(k+1)*S_gap^k):=_w (hSgap v) (_Q (_by hSthin_nn _) (_by hSgap_nn _))
  calc
   p*∑ v∈_b.filter (fun c:Fin M×Fin M =>u.1.1<c.1.1/\u.2.1<c.2.1 /\
       ((c.1.1-u.1.1:ℕ):ℝ)*((c.2.1-u.2.1:ℕ):ℝ)*p<=A0),_
    <= p*∑ v∈_b.filter (fun c:Fin M×Fin M =>u.1.1<c.1.1/\u.2.1<c.2.1 /\
       ((c.1.1-u.1.1:ℕ):ℝ)*((c.2.1-u.2.1:ℕ):ℝ)*p<=A0),
       (p*_f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ)))) *
       (S_gap*(S_thin^(k+1)*S_gap^k)):=
      _h (_y q2) hp0
   _ = p*((p*∑ v∈_b.filter (fun c:Fin M×Fin M =>u.1.1<c.1.1/\u.2.1<c.2.1 /\
       ((c.1.1-u.1.1:ℕ):ℝ)*((c.2.1-u.2.1:ℕ):ℝ)*p<=A0),
       _f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ)))) *
       (S_gap*(S_thin^(k+1)*S_gap^k))):=by
      rw[← _an,_x]
   _ <= p*(S_thin*(S_gap*(S_thin^(k+1)*S_gap^k))):=_h (_w (hSthin u)
       (_Q hSgap_nn (_Q (_by hSthin_nn _) (_by hSgap_nn _)))) hp0
   _ = p*S_thin^(k+2)*S_gap^(k+1):=by ring
lemma Zo {M:ℕ} {p A0 α β:ℝ} {g:Vv M M}:
  ∀ (k:ℕ) (u v:Fin (k+1)->Fin M×Fin M),(∀ j,g (u j)=true/\g (v j)=true) ->(∀ j,(u j).1.1<(v j).1.1/\(u j).2.1<(v j).2.1) ->(∀ j (hj:j+1<k+1),(v ⟨j,by omega⟩).1.1<(u ⟨j+1,hj⟩).1.1 /\
              (v ⟨j,by omega⟩).2.1<(u ⟨j+1,hj⟩).2.1) ->
   (∀ j,(((v j).1.1-(u j).1.1:ℕ):ℝ)*(((v j).2.1-(u j).2.1:ℕ):ℝ)*p<=A0) ->
   _f (-(α*(((v ⟨k,by omega⟩).1.1-(u ⟨0,by omega⟩).1.1:ℕ):ℝ) +β*(((v ⟨k,by omega⟩).2.1-(u ⟨0,by omega⟩).2.1:ℕ):ℝ))) <=We M p A0 α β g k (u ⟨0,by omega⟩):=by
 intro k
 induction k with
 | zero =>
  intro u v hact huv _ hthin;unfold We
  rw[_U (hact ⟨0,by omega⟩).1,_aV]
  have q9:v ⟨0,by omega⟩∈_b.filter (fun c:Fin M×Fin M =>(u ⟨0,by omega⟩).1.1<c.1.1/\(u ⟨0,by omega⟩).2.1<c.2.1 /\
    ((c.1.1-(u ⟨0,by omega⟩).1.1:ℕ):ℝ)*((c.2.1-(u ⟨0,by omega⟩).2.1:ℕ):ℝ)*p<=A0):=
   _a.mpr ⟨_g _,(huv ⟨0,by omega⟩).1,(huv ⟨0,by omega⟩).2,hthin ⟨0,by omega⟩⟩
  calc
   _f (-(α*(((v ⟨0,by omega⟩).1.1-(u ⟨0,by omega⟩).1.1:ℕ):ℝ) +β*(((v ⟨0,by omega⟩).2.1-(u ⟨0,by omega⟩).2.1:ℕ):ℝ)))
    = (if g (v ⟨0,by omega⟩)=true then (1:ℝ) else 0) *_f (-(α*(((v ⟨0,by omega⟩).1.1-(u ⟨0,by omega⟩).1.1:ℕ):ℝ) +β*(((v ⟨0,by omega⟩).2.1-(u ⟨0,by omega⟩).2.1:ℕ):ℝ))):=by
      rw[_U (hact ⟨0,by omega⟩).2,_aV]
   _ <= _:=_ao (f:=fun c:Fin M×Fin M =>(if g c=true then (1:ℝ) else 0) *_f (-(α*((c.1.1-(u ⟨0,by omega⟩).1.1:ℕ):ℝ)+β*((c.2.1-(u ⟨0,by omega⟩).2.1:ℕ):ℝ))))
      (fun c _=>_Q (by split_ifs <;> norm_num) (_L _)) q9
 | succ k ih =>
  intro u v hact huv hvu hthin;unfold We
  rw[_U (hact ⟨0,by omega⟩).1,_aV]
  let u':Fin (k+1)->Fin M×Fin M:=fun j=>u ⟨j.1+1,by omega⟩
  let v':Fin (k+1)->Fin M×Fin M:=fun j=>v ⟨j.1+1,by omega⟩
  have hih:=ih u' v' (fun j=>hact _) (fun j=>huv _)
   (fun j hj=>hvu (j+1) (by omega)) (fun j=>hthin _)
  have q3:v ⟨0,by omega⟩∈_b.filter (fun c:Fin M×Fin M =>(u ⟨0,by omega⟩).1.1<c.1.1/\(u ⟨0,by omega⟩).2.1<c.2.1 /\
    ((c.1.1-(u ⟨0,by omega⟩).1.1:ℕ):ℝ)*((c.2.1-(u ⟨0,by omega⟩).2.1:ℕ):ℝ)*p<=A0):=
   _a.mpr ⟨_g _,(huv ⟨0,by omega⟩).1,(huv ⟨0,by omega⟩).2,hthin ⟨0,by omega⟩⟩
  have q4:u ⟨1,by omega⟩∈_b.filter (fun c:Fin M×Fin M =>(v ⟨0,by omega⟩).1.1<c.1.1/\(v ⟨0,by omega⟩).2.1<c.2.1):=_a.mpr ⟨_g _,(hvu 0 (by omega)).1,(hvu 0 (by omega)).2⟩
  have q6:∀ j₁ j₂:Fin (k+2),j₁.1<=j₂.1->(u j₁).1.1<=(u j₂).1.1/\(v j₁).1.1<=(v j₂).1.1:=by
   intro j₁ j₂ hle
   have q2:∀ n (hn:n+1<k+2),(u ⟨n,by omega⟩).1.1<(u ⟨n+1,hn⟩).1.1 /\
      (v ⟨n,by omega⟩).1.1<(v ⟨n+1,hn⟩).1.1:=fun n hn =>
    ⟨_H (huv ⟨n,by omega⟩).1 (hvu n hn).1,_H (hvu n hn).1 (huv ⟨n+1,hn⟩).1⟩
   suffices h:∀ d (hd:j₁.1+d<k+2),(u j₁).1.1<=(u ⟨j₁.1+d,hd⟩).1.1 /\
      (v j₁).1.1<=(v ⟨j₁.1+d,hd⟩).1.1 by
    have h1:=h (j₂.1-j₁.1) (by omega)
    have heq:(⟨j₁.1+(j₂.1-j₁.1),by omega⟩:Fin (k+2))=j₂:=_K (by dsimp only;omega)
    rwa[heq] at h1
   intro d;induction d with
   | zero=>intro _;exact ⟨_X,_X⟩
   | succ d ihd =>
    intro hd
    have h1:=ihd (by omega)
    have h2:=q2 (j₁.1+d) hd;exact ⟨_ak h1.1 (_p h2.1),_ak h1.2 (_p h2.2)⟩
  have q5:∀ j₁ j₂:Fin (k+2),j₁.1<=j₂.1->(u j₁).2.1<=(u j₂).2.1/\(v j₁).2.1<=(v j₂).2.1:=by
   intro j₁ j₂ hle
   have q2:∀ n (hn:n+1<k+2),(u ⟨n,by omega⟩).2.1<(u ⟨n+1,hn⟩).2.1 /\
      (v ⟨n,by omega⟩).2.1<(v ⟨n+1,hn⟩).2.1:=fun n hn =>
    ⟨_H (huv ⟨n,by omega⟩).2 (hvu n hn).2,_H (hvu n hn).2 (huv ⟨n+1,hn⟩).2⟩
   suffices h:∀ d (hd:j₁.1+d<k+2),(u j₁).2.1<=(u ⟨j₁.1+d,hd⟩).2.1 /\
      (v j₁).2.1<=(v ⟨j₁.1+d,hd⟩).2.1 by
    have h1:=h (j₂.1-j₁.1) (by omega)
    have heq:(⟨j₁.1+(j₂.1-j₁.1),by omega⟩:Fin (k+2))=j₂:=_K (by dsimp only;omega)
    rwa[heq] at h1
   intro d;induction d with
   | zero=>intro _;exact ⟨_X,_X⟩
   | succ d ihd =>
    intro hd
    have h1:=ihd (by omega)
    have h2:=q2 (j₁.1+d) hd;exact ⟨_ak h1.1 (_p h2.1),_ak h1.2 (_p h2.2)⟩
  have q8:((v ⟨k+1,by omega⟩).1.1-(u ⟨0,by omega⟩).1.1:ℕ) =((v ⟨0,by omega⟩).1.1-(u ⟨0,by omega⟩).1.1) +((u ⟨1,by omega⟩).1.1-(v ⟨0,by omega⟩).1.1) +((v ⟨k+1,by omega⟩).1.1-(u ⟨1,by omega⟩).1.1):=by
   have h1:=(huv ⟨0,by omega⟩).1;have h2:=(hvu 0 (by omega)).1
   have h01:(⟨0+1,by omega⟩:Fin (k+2))=⟨1,by omega⟩:=rfl
   rw[h01] at h2
   have h3:=(q6 ⟨1,by omega⟩ ⟨k+1,by omega⟩ (by dsimp only;omega)).1
   have h4:=(huv ⟨k+1,by omega⟩).1;omega
  have q7:((v ⟨k+1,by omega⟩).2.1-(u ⟨0,by omega⟩).2.1:ℕ) =((v ⟨0,by omega⟩).2.1-(u ⟨0,by omega⟩).2.1) +((u ⟨1,by omega⟩).2.1-(v ⟨0,by omega⟩).2.1) +((v ⟨k+1,by omega⟩).2.1-(u ⟨1,by omega⟩).2.1):=by
   have h1:=(huv ⟨0,by omega⟩).2;have h2:=(hvu 0 (by omega)).2
   have h01:(⟨0+1,by omega⟩:Fin (k+2))=⟨1,by omega⟩:=rfl
   rw[h01] at h2
   have h3:=(q5 ⟨1,by omega⟩ ⟨k+1,by omega⟩ (by dsimp only;omega)).1
   have h4:=(huv ⟨k+1,by omega⟩).2;omega
  have q0:
    _f (-(α*(((v ⟨k+1,by omega⟩).1.1-(u ⟨0,by omega⟩).1.1:ℕ):ℝ) +β*(((v ⟨k+1,by omega⟩).2.1-(u ⟨0,by omega⟩).2.1:ℕ):ℝ))) =
    _f (-(α*(((v ⟨0,by omega⟩).1.1-(u ⟨0,by omega⟩).1.1:ℕ):ℝ) +β*(((v ⟨0,by omega⟩).2.1-(u ⟨0,by omega⟩).2.1:ℕ):ℝ))) *
    (_f (-(α*(((u ⟨1,by omega⟩).1.1-(v ⟨0,by omega⟩).1.1:ℕ):ℝ) +β*(((u ⟨1,by omega⟩).2.1-(v ⟨0,by omega⟩).2.1:ℕ):ℝ))) *_f (-(α*(((v ⟨k+1,by omega⟩).1.1-(u ⟨1,by omega⟩).1.1:ℕ):ℝ) +β*(((v ⟨k+1,by omega⟩).2.1-(u ⟨1,by omega⟩).2.1:ℕ):ℝ)))):=by
   rw[← _am,← _am,q8,q7];congr 1;push_cast;ring
  have q1:_f (-(α*(((u ⟨1,by omega⟩).1.1-(v ⟨0,by omega⟩).1.1:ℕ):ℝ) +β*(((u ⟨1,by omega⟩).2.1-(v ⟨0,by omega⟩).2.1:ℕ):ℝ))) *_f (-(α*(((v ⟨k+1,by omega⟩).1.1-(u ⟨1,by omega⟩).1.1:ℕ):ℝ) +β*(((v ⟨k+1,by omega⟩).2.1-(u ⟨1,by omega⟩).2.1:ℕ):ℝ))) <=∑ c∈_b.filter (fun c:Fin M×Fin M=>(v ⟨0,by omega⟩).1.1<c.1.1/\(v ⟨0,by omega⟩).2.1<c.2.1),_f (-(α*((c.1.1-(v ⟨0,by omega⟩).1.1:ℕ):ℝ)+β*((c.2.1-(v ⟨0,by omega⟩).2.1:ℕ):ℝ))) *We M p A0 α β g k c:=by
   calc
    _ <= _f (-(α*(((u ⟨1,by omega⟩).1.1-(v ⟨0,by omega⟩).1.1:ℕ):ℝ) +β*(((u ⟨1,by omega⟩).2.1-(v ⟨0,by omega⟩).2.1:ℕ):ℝ))) *We M p A0 α β g k (u ⟨1,by omega⟩):=_h hih (_L _)
    _ <= _:=_ao (f:=fun c:Fin M×Fin M =>_f (-(α*((c.1.1-(v ⟨0,by omega⟩).1.1:ℕ):ℝ)+β*((c.2.1-(v ⟨0,by omega⟩).2.1:ℕ):ℝ))) *We M p A0 α β g k c)
       (fun c _=>_Q (_L _) (Yp M p A0 α β g k c)) q4
  calc
   _f (-(α*(((v ⟨k+1,by omega⟩).1.1-(u ⟨0,by omega⟩).1.1:ℕ):ℝ) +β*(((v ⟨k+1,by omega⟩).2.1-(u ⟨0,by omega⟩).2.1:ℕ):ℝ)))
    <= (if g (v ⟨0,by omega⟩)=true then (1:ℝ) else 0) *_f (-(α*(((v ⟨0,by omega⟩).1.1-(u ⟨0,by omega⟩).1.1:ℕ):ℝ) +β*(((v ⟨0,by omega⟩).2.1-(u ⟨0,by omega⟩).2.1:ℕ):ℝ))) *∑ c∈_b.filter (fun c:Fin M×Fin M=>(v ⟨0,by omega⟩).1.1<c.1.1/\(v ⟨0,by omega⟩).2.1<c.2.1),_f (-(α*((c.1.1-(v ⟨0,by omega⟩).1.1:ℕ):ℝ)+β*((c.2.1-(v ⟨0,by omega⟩).2.1:ℕ):ℝ))) *We M p A0 α β g k c:=by
      rw[q0,_U (hact ⟨0,by omega⟩).2,_aV]
      exact _h q1 (_L _)
   _ <= _:=_ao (f:=fun v0:Fin M×Fin M =>(if g v0=true then (1:ℝ) else 0) *_f (-(α*((v0.1.1-(u ⟨0,by omega⟩).1.1:ℕ):ℝ)+β*((v0.2.1-(u ⟨0,by omega⟩).2.1:ℕ):ℝ))) *∑ c∈_b.filter (fun c:Fin M×Fin M=>v0.1.1<c.1.1/\v0.2.1<c.2.1),_f (-(α*((c.1.1-v0.1.1:ℕ):ℝ)+β*((c.2.1-v0.2.1:ℕ):ℝ))) *We M p A0 α β g k c)
      (fun v0 _=>_Q (_Q (by split_ifs <;> norm_num) (_L _))
       (_F fun c _=>_Q (_L _) (Yp M p A0 α β g k c))) q3
lemma Zp
  (hgrid_split:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F:Vv a b->ℝ),W1 p F =∑ g_out:{c:Fin a×Fin b // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *∑ g_in:{c:Fin a×Fin b // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩))
  (hgrid_indep:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F₁ F₂:Vv a b->ℝ),(∀ g₁ g₂,(∀ c∈S,g₁ c=g₂ c)->F₁ g₁=F₁ g₂) ->(∀ g₁ g₂,(∀ c∉S,g₁ c=g₂ c)->F₂ g₁=F₂ g₂) ->W1 p (fun g=>F₁ g*F₂ g)=W1 p F₁*W1 p F₂)
  {T p:ℝ} {M K:ℕ} (hT:(10:ℝ)^10<=T)
  (hK_ge:10*_s T<=(K:ℝ)) (_hK_le:(K:ℝ)<=11*_s T)
  (hM_big:(2:ℝ)^(5*_al (_s T))*(10^12*((K+1:ℕ):ℝ)^2)<=(M:ℝ))
  (hp0:0<=p) (hp1:p<=1) (hMp:(M:ℝ)^2*p=T^2):
  let m:=K/2;let B:=400*((K+1:ℕ):ℝ)^2;let A0:ℝ:=4/10^9
  WH (a:=M) (b:=M) p (Xv M m p B A0)<=1/100:=by
 intro m B A0
 have q5:0<T:=by positivity
 have q4:20<=_s T:=by
  have t2:(3:ℝ)^20<(10:ℝ)^10:=by norm_num
  have k5:_f 20<T:=by
   calc
     _f 20=(_f 1)^20:=by rw[← _W];norm_num
     _ < (3:ℝ)^20:=_bL YD (_L 1) (by norm_num)
     _ < T:=_E t2 hT
  exact _p ((Real.lt_log_iff_exp_lt q5).mpr k5)
 have r9:200<=K:=by
  have:(200:ℝ)<=(K:ℝ):=by linarith only[hK_ge,q4]
  exact_mod_cast this
 have j9:100<=m:=by dsimp only[m];omega
 have q2:0 < m:=by omega
 have q7:(0:ℝ)<(m:ℝ):=_G.mpr q2
 have z5:(0:ℝ)<(M:ℝ):=_E (by positivity) hM_big
 have q9:0<p:=by
  have:0<(M:ℝ)^2*p:=by rw[hMp];positivity
  exact pos_of_mul_pos_right this (_as _)
 have w7:1<=B:=by
  have:(1:ℝ)<=((K+1:ℕ):ℝ):=by exact_mod_cast _aw K
  dsimp only[B];nlinarith only[this]
 let q3:=5*_al (_s T)
 have j3:T^3<=(2:ℝ)^q3:=by
  have h32:_f 3<=(2:ℝ)^5:=by
   calc
     _f 3=(_f 1)^3:=by rw[← _W];norm_num
     _ <= (3:ℝ)^3:=_ad (_L 1) (_p YD) 3
     _ <= (2:ℝ)^5:=by norm_num
  calc
   T^3=_f (3*_s T):=by
      rw[show (3:ℝ)*_s T=((3:ℕ):ℝ)*_s T by norm_num,_W,_bt q5]
   _ <= _f (3*(_al (_s T):ℝ)):=_aA.mpr (_h (_aY _) (by norm_num))
   _ = (_f 3)^(_al (_s T)):=by rw[← _W];congr 1;ring
   _ <= ((2:ℝ)^5)^(_al (_s T)):=_ad (_L 3) h32 _
   _ = (2:ℝ)^q3:=by dsimp only[q3];rw[← pow_mul]
 let aOf:ℕ->ℝ:=fun j=>(M:ℝ)/(2:ℝ)^j
 let bOf:ℕ->ℝ:=fun j=>2*B/(aOf j*p)
 have k7:∀ g:Vv M M,Xv M m p B A0 g ->∃ j∈_n (q3+1),Yf M m p A0 (aOf j) (bOf j) g:=by
  intro g ⟨u,v,hact,huv,hvu,hspan,hthin⟩
  let W:ℝ:=(((v ⟨m-1,by omega⟩).1.1-(u ⟨0,q2⟩).1.1:ℕ):ℝ)
  let H:ℝ:=(((v ⟨m-1,by omega⟩).2.1-(u ⟨0,q2⟩).2.1:ℕ):ℝ)
  have v2:W<=(M:ℝ):=by
   have:(v ⟨m-1,by omega⟩).1.1-(u ⟨0,q2⟩).1.1<=M:=_ak (_bM _ _) (_p (v ⟨m-1,by omega⟩).1.isLt)
   dsimp only[W];exact_mod_cast this
  have v6:H<=(M:ℝ):=by
   have:(v ⟨m-1,by omega⟩).2.1-(u ⟨0,q2⟩).2.1<=M:=_ak (_bM _ _) (_p (v ⟨m-1,by omega⟩).2.isLt)
   dsimp only[H];exact_mod_cast this
  let z2:ℝ:=(M:ℝ)/T^3;let W':ℝ:=max W z2
  have w4:(M:ℝ)/(2:ℝ)^q3<=W':=by
   have:(M:ℝ)/(2:ℝ)^q3<=z2:=_bf (_p z5) (_ch q5 3) j3;exact this.trans (le_max_right _ _)
  have k9:W'<=(M:ℝ):=max_le v2 (div_le_self (_p z5) (by
   have hT1:(1:ℝ)<=T:=by linarith only[hT]
   calc
     (1:ℝ)=1^3:=by norm_num
     _ <= T^3:=_ad (by norm_num) hT1 3))
  have v3:0<W':=_E (by positivity) w4
  have t6:W'*H*p<=B:=by
   dsimp only[W']
   rcases max_cases W z2 with ⟨hW'eq,_⟩ | ⟨hW'eq,_⟩
   · rw[hW'eq];exact hspan q2
   · rw[hW'eq]
     have h1:z2*H*p<=z2*(M:ℝ)*p:=_w (_h v6 (by positivity)) hp0
     have h2:z2*(M:ℝ)*p=1/T:=by
      dsimp only[z2];field_simp[_D q5];linarith only[hMp]
     have h3:1/T<=1:=by rw[_bQ q5];linarith only[hT]
     linarith only[h1,h2,h3,w7]
  have r4:∃ j≤q3,W'<=aOf j/\aOf j<=2*W':=by
   let S:=(_n (q3+1)).filter (fun j=>W'<=aOf j)
   have h0S:0∈S:=_a.mpr ⟨_A.mpr (_aw _),by dsimp only[aOf];simpa using k9⟩
   let j:=S.max' ⟨0,h0S⟩;have hjS:j∈S:=Finset.max'_mem S ⟨0,h0S⟩;have z6:j<=q3:=Nat.lt_succ_iff.mp (_A.mp (_a.mp hjS).1);have k2:W'<=aOf j:=(_a.mp hjS).2
   refine ⟨j,z6,k2,?_⟩
   by_cases htop:j=q3
   · rw[htop];linarith only[w4,v3,show aOf q3=(M:ℝ)/(2:ℝ)^q3 from rfl]
   · have v0:j+1∉S:=fun hm=>by have:=_ca S (j+1) hm;omega
     have hgt:aOf (j+1)<W':=by
      by_contra hle;push Not at hle
      exact v0 (_a.mpr ⟨_A.mpr (by omega),hle⟩)
     have r3:aOf j=2*aOf (j+1):=by dsimp only[aOf];rw[pow_succ];ring
     linarith only[hgt,r3]
  rcases r4 with ⟨j,z6,hj_W,hj_2W⟩
  refine ⟨j,_A.mpr (by omega),u,v,hact,huv,hvu,fun _=>⟨_ak (le_max_left W z2) hj_W,?_⟩,hthin⟩
  have q6:0<aOf j:=by dsimp only[aOf];positivity
  rw[show bOf j=2*B/(aOf j*p) from rfl,_aq (_ce q6 q9)]
  have z9:H*(aOf j*p)<=2*(W'*H*p):=by
   have t1:0<=H:=_B _;have:=_w (_h hj_2W t1) hp0
   linarith only[this,show H*(aOf j*p)=H*aOf j*p by ring,show H*(2*W')*p=2*(W'*H*p) by ring]
  linarith only[z9,t6]
 have h6:∀ j∈_n (q3+1),WH (a:=M) (b:=M) p (Yf M m p A0 (aOf j) (bOf j))<=(T^12)⁻¹:=by
  intro j hj;have z6:j<=q3:=Nat.lt_succ_iff.mp (_A.mp hj);let a:=aOf j;let b:=bOf j
  have q6:0<a:=by dsimp only[a,aOf];positivity
  have z0:0<b:=by dsimp only[b,bOf];positivity
  have r6:a*b*p=2*B:=by
   have r7:aOf j≠0:=_D q6;dsimp only[a,b,bOf];field_simp[r7,_D q9]
  let α:=(m:ℝ)/a;let β:=(m:ℝ)/b;have hα:0<α:=_b8 q7 q6;have hβ:0<β:=_b8 q7 z0
  have z1:p/(α*β)<=10000:=by
   have heq:p/(α*β)=2*B/(m:ℝ)^2:=by
     dsimp only[α,β]
     have w1:p/((m:ℝ)/a*((m:ℝ)/b))=a*b*p/(m:ℝ)^2:=by
      field_simp[_D q6,_D z0,_D q7]
     rw[w1,r6]
   rw[heq,_aj (_aE q7)]
   have t0:((K+1:ℕ):ℝ)<=3*(m:ℝ):=by
     have h9:K+1<=3*m:=by dsimp only[m];omega
     exact_mod_cast h9
   have hsq:((K+1:ℕ):ℝ)^2<=9*(m:ℝ)^2:=by
     have:=_ad (_B _) t0 2
     linarith only[this,show (3*(m:ℝ))^2=9*(m:ℝ)^2 by ring]
   dsimp only[B];linarith only[hsq,_as (m:ℝ)]
  have w6:A0<=p/(α*β):=by
   have heq:p/(α*β)=2*B/(m:ℝ)^2:=by
     dsimp only[α,β]
     have w1:p/((m:ℝ)/a*((m:ℝ)/b))=a*b*p/(m:ℝ)^2:=by
      field_simp[_D q6,_D z0,_D q7]
     rw[w1,r6]
   rw[heq,_aq (_aE q7)]
   have j8:(m:ℝ)<=((K+1:ℕ):ℝ):=by exact_mod_cast (show m<=K+1 by dsimp only[m];omega)
   have hsq:(m:ℝ)^2<=((K+1:ℕ):ℝ)^2:=_ad (_B _) j8 2;have hK1:(0:ℝ)<=((K+1:ℕ):ℝ)^2:=_as _;dsimp only[A0,B];nlinarith only[hsq,hK1]
  have v1:1<=A0*β/p:=by
   have j2:0<B:=by linarith only[w7]
   have heq:A0*β/p=A0*(m:ℝ)*a/(2*B):=by
     dsimp only[β,a,b,bOf];field_simp[_D q6,_D q9,_D j2]
   rw[heq,one_le_div (by positivity)]
   have r8:(M:ℝ)/(2:ℝ)^q3<=a:=_bf (_p z5) (by positivity)
      (_bZ (by norm_num) z6)
   have k8:10^12*((K+1:ℕ):ℝ)^2<=a:=by
     have h1:10^12*((K+1:ℕ):ℝ)^2<=(M:ℝ)/(2:ℝ)^q3:=by
      rw[_aq (by positivity)]
      linarith only[hM_big,show 10^12*((K+1:ℕ):ℝ)^2*(2:ℝ)^q3 =(2:ℝ)^q3*(10^12*((K+1:ℕ):ℝ)^2) by ring]
     exact h1.trans r8
   have k0:(1:ℝ)<=(m:ℝ):=by exact_mod_cast q2
   have h1:A0*(1:ℝ)*(10^12*((K+1:ℕ):ℝ)^2)<=A0*(m:ℝ)*a:=_aN (_h k0 (by positivity)) k8 (by positivity) (by positivity)
   have h2:A0*(1:ℝ)*(10^12*((K+1:ℕ):ℝ)^2)=4000*((K+1:ℕ):ℝ)^2:=by
     dsimp only[A0];ring
   dsimp only[B];linarith only[h1,h2,_as ((K+1:ℕ):ℝ)]
  have z4:A0*(3+_s (p/(α*β*A0)))<=2/10^7:=by
   have h7:p/(α*β*A0)<=25*10^11:=by
     have w1:p/(α*β*A0)=(p/(α*β))/A0:=by ring
     rw[w1,_aj (by positivity)]
     dsimp only[A0];linarith only[z1]
   have k1:_s (p/(α*β*A0))<=42:=by
     have t3:(25:ℝ)*10^11<=(2:ℝ)^42:=by norm_num
     have t4:(2:ℝ)^42<=_f 42:=by
      calc
       (2:ℝ)^42<=(_f 1)^42:=_ad (by norm_num) (_p Y5) 42
       _ = _f 42:=by rw[← _W];norm_num
     exact (_b0 (by positivity)).mpr (h7.trans (t3.trans t4))
   dsimp only[A0];linarith only[k1]
  let q0:ℝ:=2/10^7;let q1:ℝ:=10000
  have w5:∀ u:Fin M×Fin M,p*∑ v∈_b.filter (fun c:Fin M×Fin M =>u.1.1<c.1.1/\u.2.1<c.2.1 /\
      ((c.1.1-u.1.1:ℕ):ℝ)*((c.2.1-u.2.1:ℕ):ℝ)*p<=A0),
      _f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ)))<=q0:=by
   intro u
   have q8:∑ v∈_b.filter (fun c:Fin M×Fin M =>u.1.1<c.1.1/\u.2.1<c.2.1 /\
      ((c.1.1-u.1.1:ℕ):ℝ)*((c.2.1-u.2.1:ℕ):ℝ)*p<=A0),
      _f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ))) <=
      ∑ dx∈_Y 1 M,∑ dy∈(_Y 1 M).filter (fun dy:ℕ=>(dx:ℝ)*(dy:ℝ)*p<=A0),_f (-(α*(dx:ℝ)+β*(dy:ℝ))):=by
     let v8:=_b.filter (fun c:Fin M×Fin M =>u.1.1<c.1.1/\u.2.1<c.2.1 /\
      ((c.1.1-u.1.1:ℕ):ℝ)*((c.2.1-u.2.1:ℕ):ℝ)*p<=A0)
     let h4:=(_Y 1 M×ˢ_Y 1 M).filter (fun d:ℕ×ℕ=>(d.1:ℝ)*(d.2:ℝ)*p<=A0)
     have j0:∑ d∈h4,_f (-(α*(d.1:ℝ)+β*(d.2:ℝ))) =∑ dx∈_Y 1 M,∑ dy∈(_Y 1 M).filter (fun dy:ℕ=>(dx:ℝ)*(dy:ℝ)*p<=A0),_f (-(α*(dx:ℝ)+β*(dy:ℝ))):=by
      dsimp only[h4];rw[_av,Finset.sum_product]
      refine _l rfl fun dx _=>by rw[_av]
     rw[← j0]
     have k3:Set.InjOn (fun v:Fin M×Fin M=>(v.1.1-u.1.1,v.2.1-u.2.1)) (v8:Set _):=by
      intro v₁ h1 v₂ h2 heq;have hb1:=(_a.mp h1).2;have hb2:=(_a.mp h2).2
      exact _ax (_K (by have:=(_C heq).1;omega))
           (_K (by have:=(_C heq).2;omega))
     have h5:v8.image (fun v:Fin M×Fin M=>(v.1.1-u.1.1,v.2.1-u.2.1))⊆h4:=by
      intro d hd;rcases _d.mp hd with ⟨v,hv,rfl⟩;have h:=(_a.mp hv).2
      exact _a.mpr ⟨_9.mpr
       ⟨_aU.mpr ⟨by omega,by have:=v.1.isLt;omega⟩,_aU.mpr ⟨by omega,by have:=v.2.isLt;omega⟩⟩,h.2.2⟩
     calc
      ∑ v∈v8,_f (-(α*((v.1.1-u.1.1:ℕ):ℝ)+β*((v.2.1-u.2.1:ℕ):ℝ)))
       = ∑ d∈v8.image (fun v:Fin M×Fin M=>(v.1.1-u.1.1,v.2.1-u.2.1)),_f (-(α*(d.1:ℝ)+β*(d.2:ℝ))):=(_bF (f:=fun d:ℕ×ℕ=>_f (-(α*(d.1:ℝ)+β*(d.2:ℝ)))) k3).symm
      _ <= ∑ d∈h4,_f (-(α*(d.1:ℝ)+β*(d.2:ℝ))):=_S h5 fun _ _ _=>_L _
   exact (_h q8 hp0).trans
     ((XM q9 (by positivity) hα hβ v1 w6).trans z4)
  have v4:∀ v:Fin M×Fin M,p*∑ u'∈_b.filter (fun c:Fin M×Fin M=>v.1.1<c.1.1/\v.2.1<c.2.1),_f (-(α*((u'.1.1-v.1.1:ℕ):ℝ)+β*((u'.2.1-v.2.1:ℕ):ℝ)))<=q1:=by
   intro v
   have q8:∑ u'∈_b.filter (fun c:Fin M×Fin M=>v.1.1<c.1.1/\v.2.1<c.2.1),_f (-(α*((u'.1.1-v.1.1:ℕ):ℝ)+β*((u'.2.1-v.2.1:ℕ):ℝ))) <=(∑ dx∈_Y 1 M,_f (-(α*(dx:ℝ)))) *(∑ dy∈_Y 1 M,_f (-(β*(dy:ℝ)))):=by
     let v9:=_b.filter (fun c:Fin M×Fin M=>v.1.1<c.1.1/\v.2.1<c.2.1)
     rw[Finset.sum_mul_sum]
     have k3:Set.InjOn (fun u':Fin M×Fin M=>(u'.1.1-v.1.1,u'.2.1-v.2.1)) (v9:Set _):=by
      intro u₁ h1 u₂ h2 heq;have hb1:=(_a.mp h1).2;have hb2:=(_a.mp h2).2
      exact _ax (_K (by have:=(_C heq).1;omega))
           (_K (by have:=(_C heq).2;omega))
     have h5:v9.image (fun u':Fin M×Fin M=>(u'.1.1-v.1.1,u'.2.1-v.2.1)) ⊆_Y 1 M×ˢ_Y 1 M:=by
      intro d hd;rcases _d.mp hd with ⟨u',hu',rfl⟩;have h:=(_a.mp hu').2
      exact _9.mpr
       ⟨_aU.mpr ⟨by omega,by have:=u'.1.isLt;omega⟩,_aU.mpr ⟨by omega,by have:=u'.2.isLt;omega⟩⟩
     calc
      ∑ u'∈v9,_f (-(α*((u'.1.1-v.1.1:ℕ):ℝ)+β*((u'.2.1-v.2.1:ℕ):ℝ)))
       = ∑ d∈v9.image (fun u':Fin M×Fin M=>(u'.1.1-v.1.1,u'.2.1-v.2.1)),(_f (-(α*(d.1:ℝ)))*_f (-(β*(d.2:ℝ)))):=by
         rw[_bF k3]
         refine _l rfl fun u' _=>by rw[← _am];congr 1;ring
      _ <= ∑ d∈_Y 1 M×ˢ_Y 1 M,(_f (-(α*(d.1:ℝ)))*_f (-(β*(d.2:ℝ)))):=_S h5 fun _ _ _=>by positivity
      _ = ∑ i∈_Y 1 M,∑ j∈_Y 1 M,_f (-(α*(i:ℝ)))*_f (-(β*(j:ℝ))):=Finset.sum_product _ _ _
   have j6:=_aN (Z6 hα M) (Z6 hβ M)
     (_F fun _ _=>_L _) (by positivity)
   have h1:=_h (q8.trans j6) hp0
   have heq:p*(1/α*(1/β))=p/(α*β):=by ring
   linarith only[h1,heq,z1]
  have j1:W1 (a:=M) (b:=M) p (fun g=>∑ u:Fin M×Fin M,We M p A0 α β g (m-1) u) <=T^2*q0^m*q1^(m-1):=by
   rw[Z1]
   calc
     ∑ u:Fin M×Fin M,W1 p (fun g=>We M p A0 α β g (m-1) u)
      <= ∑ _u:Fin M×Fin M,(p*q0^(m-1+1)*q1^(m-1)):=_y fun u _=>ZJ hgrid_split hgrid_indep hp0 hp1
         (by positivity) (by positivity) w5 v4 (m-1) u
     _ = ((M*M:ℕ):ℝ)*(p*q0^m*q1^(m-1)):=by
       rw[_T,_8,_bT,_7,_ai,_bN q2,_a5]
     _ = T^2*q0^m*q1^(m-1):=by
       rw[_a5];rw[show (M:ℝ)*(M:ℝ)*(p*q0^m*q1^(m-1)) =((M:ℝ)^2*p)*q0^m*q1^(m-1) by ring,hMp]
  have j5:∀ g:Vv M M,_f (-(2*(m:ℝ)))*(if Yf M m p A0 a b g then (1:ℝ) else 0) <=∑ u:Fin M×Fin M,We M p A0 α β g (m-1) u:=by
   intro g
   split_ifs with hsh
   · rw[_aW]
     rcases hsh with ⟨u,v,hact,huv,hvu,hspan,hthin⟩;have r0:m-1+1=m:=_bN q2;let v7:Fin (m-1+1) ≃ Fin m:=finCongr r0
     have j4:=Zo (M:=M) (p:=p) (A0:=A0) (α:=α) (β:=β) (g:=g)
      (m-1) (fun j=>u (v7 j)) (fun j=>v (v7 j))
      (fun j=>hact _) (fun j=>huv _) (fun j hj=>hvu j (by omega)) (fun j=>hthin _)
     have h2m:-(2*(m:ℝ))<=-(α*(((v ⟨m-1,by omega⟩).1.1-(u ⟨0,q2⟩).1.1:ℕ):ℝ) +β*(((v ⟨m-1,by omega⟩).2.1-(u ⟨0,q2⟩).2.1:ℕ):ℝ)):=by
      have hs:=hspan q2;have h1:=_h hs.1 (_p hα);have h2:=_h hs.2 (_p hβ);have hαa:α*a=(m:ℝ):=div_mul_cancel₀ _ (_D q6);have hβb:β*b=(m:ℝ):=div_mul_cancel₀ _ (_D z0);linarith only[h1,h2,hαa,hβb]
     calc
      _f (-(2*(m:ℝ)))
       <= _f (-(α*(((v ⟨m-1,by omega⟩).1.1-(u ⟨0,q2⟩).1.1:ℕ):ℝ) +β*(((v ⟨m-1,by omega⟩).2.1-(u ⟨0,q2⟩).2.1:ℕ):ℝ))):=_aA.mpr h2m
      _ <= We M p A0 α β g (m-1) (u ⟨0,q2⟩):=by
         have h0:v7 ⟨0,by omega⟩=⟨0,q2⟩:=_K rfl
         have r1:v7 ⟨m-1,by omega⟩=⟨m-1,by omega⟩:=_K rfl
         rw[h0,r1] at j4;exact j4
      _ <= ∑ u0:Fin M×Fin M,We M p A0 α β g (m-1) u0:=_ao (f:=fun u0=>We M p A0 α β g (m-1) u0)
          (fun u0 _=>Yp M p A0 α β g (m-1) u0) (_g _)
   · rw[_bs];exact _F fun u0 _=>Yp M p A0 α β g (m-1) u0
  have j7:_f (-(2*(m:ℝ)))*WH (a:=M) (b:=M) p (Yf M m p A0 a b) <=T^2*q0^m*q1^(m-1):=by
   calc
     _ = W1 p (fun g=>_f (-(2*(m:ℝ)))*(if Yf M m p A0 a b g then 1 else 0)):=by
         unfold WH W1;rw[_x];refine _l rfl fun g _=>by ring
     _ <= W1 p (fun g=>∑ u:Fin M×Fin M,We M p A0 α β g (m-1) u):=XC hp0 hp1 j5
     _ <= T^2*q0^m*q1^(m-1):=j1
  have z9:=_h j7 (_L (2*(m:ℝ)))
  have t5:_f (2*(m:ℝ))*(_f (-(2*(m:ℝ))) *WH (a:=M) (b:=M) p (Yf M m p A0 a b)) =WH (a:=M) (b:=M) p (Yf M m p A0 a b):=by
   rw[← _bm,← _am,add_neg_cancel,_a2,_aV]
  rw[t5] at z9
  refine z9.trans ?_
  have z7:_f 2<9:=by
   calc
     _f 2=(_f 1)^2:=by rw[← _W];norm_num
     _ < 3^2:=_bL YD (_L 1) (by norm_num)
     _ = 9:=by norm_num
  have z3:_f 2*q0*q1<=_f (-3):=by
   have h1:_f 2*q0*q1<=9*(2/10^7)*10000:=by
     dsimp only[q0,q1];nlinarith only[z7]
   have h2:(9:ℝ)*(2/10^7)*10000<=(27:ℝ)⁻¹:=by norm_num
   have h3:(27:ℝ)⁻¹<=_f (-3):=by
     rw[_bR,inv_le_inv₀ (by norm_num) (_aG 3)]
     calc
      _f 3=(_f 1)^3:=by rw[← _W];norm_num
      _ <= 3^3:=_ad (_L 1) (_p YD) 3
      _ = 27:=by norm_num
   exact h1.trans (h2.trans h3)
  have r2:_f 2*q0<=1:=by dsimp only[q0];linarith only[z7]
  have z8:_f (2*(m:ℝ))*(T^2*q0^m*q1^(m-1)) =T^2*(_f 2*q0)*(_f 2*q0*q1)^(m-1):=by
   have hm1:(m:ℝ)=((m-1:ℕ):ℝ)+1:=by
     have:=_bN q2;exact_mod_cast this.symm
   have k4:_f (2*(m:ℝ))=_f 2*(_f 2)^(m-1):=by
     rw[hm1,mul_add,_aW,_am,_bP,← _W];congr 2;ring
   have h8:q0^m=q0*q0^(m-1):=by
     conv_lhs=>rw[← _bN q2,pow_succ];ring
   rw[k4,h8,mul_pow,mul_pow];ring
  rw[z8]
  have w8:(_f 2*q0*q1)^(m-1)<=_f (-(14*_s T)):=by
   have h1:(_f 2*q0*q1)^(m-1)<=(_f (-3))^(m-1):=_ad (by positivity) z3 (m-1)
   rw[← _W] at h1
   refine h1.trans (_aA.mpr ?_)
   have w0:5*_s T-1<=(m:ℝ):=by
     have h9:K<=2*m+1:=by dsimp only[m];omega
     have r5:(K:ℝ)<=2*(m:ℝ)+1:=by exact_mod_cast h9
     linarith only[hK_ge,r5]
   have w2:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw[_bw q2,_bJ]
   rw[w2];linarith only[w0,q4]
  have k6:_f (-(14*_s T))=(T^14)⁻¹:=by
   rw[_bR,show (14:ℝ)*_s T=((14:ℕ):ℝ)*_s T by norm_num,_W,_bt q5]
  calc
   T^2*(_f 2*q0)*(_f 2*q0*q1)^(m-1)
     <= T^2*1*(T^14)⁻¹:=by
      have h1:=_h r2 (_as T)
      exact _aN h1 (w8.trans (_bi k6)) (by positivity) (by positivity)
   _ = (T^12)⁻¹:=by field_simp[_D q5]
 calc
  WH (a:=M) (b:=M) p (Xv M m p B A0)
   <= WH (a:=M) (b:=M) p (fun g=>∃ j∈_n (q3+1),Yf M m p A0 (aOf j) (bOf j) g):=Xg hp0 hp1 k7
  _ <= ∑ j∈_n (q3+1),WH (a:=M) (b:=M) p (Yf M m p A0 (aOf j) (bOf j)):=Zn hp0 hp1 _ _
  _ <= ∑ _j∈_n (q3+1),(T^12)⁻¹:=_y h6
  _ = ((q3+1:ℕ):ℝ)*(T^12)⁻¹:=by rw[_T,_ab,_ai]
  _ <= 1/100:=by
     have v5:((q3+1:ℕ):ℝ)<=T:=by
      have w9:_s T<=T/100:=by
       have h1:=_bq (show 0<=_s T by linarith only[q4]) 3
       simp only[Finset.sum_range_succ,Finset.sum_range_zero,_o,pow_zero,pow_one,_bJ,div_one,_b4] at h1;rw[_bt q5] at h1
       have hsq:(_s T)^2<=2*T:=by
         have h2:(_o 2:ℝ)=2:=by norm_num
         linarith only[h1,q4]
       nlinarith only[hsq,hT,q4]
      have w3:(_al (_s T):ℝ)<_s T+1:=_bl (by linarith only[q4])
      dsimp only[q3];push_cast;linarith only[w3,w9,hT]
     have z9:=_w v5 (inv_nonneg.mpr (_by (_p q5) 12))
     refine z9.trans ?_
     have heq:T*(T^12)⁻¹=1/T^11:=by field_simp[_D q5]
     rw[heq,_aK (_ch q5 11) (by norm_num)]
     have hT1:(1:ℝ)<=T:=by linarith only[hT]
     have t7:T<=T^11:=by
      calc
       T=T^1:=(pow_one T).symm
       _ <= T^11:=_bZ hT1 (by norm_num)
     linarith only[hT,t7]
lemma XN:0<WR:=by
 unfold WR WQ;positivity
lemma YQ {n:ℕ} (hn:7<=n):
  ((n:ℝ)-6)^7/(_o 7:ℝ)<=(_aZ n 7:ℝ):=by
 have q0:(0:ℝ)<(_o 7:ℝ):=_G.mpr (_ah 7);rw[_aj q0]
 have q3:(n-6)^7<=_aZ n 7*_o 7:=by
  rw[_bP,← Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_prod_range]
  calc
   (n-6)^7=∏ _j∈_n 7,(n-6):=by rw[_az,_ab]
   _ <= ∏ j∈_n 7,(n-j):=_b5 (fun _ _=>_bz _) fun j hj=>by
     have:=_A.mp hj;omega
 have q1:(((n-6:ℕ):ℝ)^7)<=(_aZ n 7:ℝ)*(_o 7:ℝ):=by
  exact_mod_cast q3
 have q2:((n-6:ℕ):ℝ)=(n:ℝ)-6:=by rw[_bw (by omega)];norm_num
 rwa[q2] at q1
lemma YR
   (hgrid_split:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F:Vv a b->ℝ),W1 p F =∑ g_out:{c:Fin a×Fin b // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *∑ g_in:{c:Fin a×Fin b // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩))
   {M r i:ℕ} {S:Finset ℕ} {T p:ℝ} (hT:(10:ℝ)^10<=T)
   (hM:(10:ℝ)^13*T^4<=(M:ℝ)) (hp0:0<=p) (hp1:p<=1)
   (hMp:(M:ℝ)^2*p=T^2)
   (e_c x_c:Fin M×Fin M) (hbig:(e_c,x_c)∈WS M p):
   WR*WH (a:=M) (b:=M) p
       (fun g=>Vc M S r i T e_c x_c g/\∀ c∈Xw M e_c x_c,g c=false) <=
     WH (a:=M) (b:=M) p
       (fun g=>Xt g/\Vc M S r i T e_c x_c g /\
         WO false (W2 g) (e_c.1.1,e_c.2.1) (x_c.1.1,x_c.2.1)):=by
 have v4:0<T:=by positivity
 have v5:(0:ℝ)<(M:ℝ):=_E (by positivity) hM
 have j1:0<p:=by
   have:0<(M:ℝ)^2*p:=by rw[hMp];positivity
   exact pos_of_mul_pos_right this (_as _)
 let R:=Xw M e_c x_c;let e:ℕ×ℕ:=(e_c.1.1,e_c.2.1);let x:ℕ×ℕ:=(x_c.1.1,x_c.2.1);rcases (_a.mp hbig).2 with ⟨hxlt,hylt,harea⟩;let w:=x_c.1.1-e_c.1.1-1;let h:=x_c.2.1-e_c.2.1-1
 have w6:200*T^2+12<=(w:ℝ):=by
   have k5:(h:ℝ)<=(M:ℝ):=by
     have:h<=M:=by dsimp only[h];have:=x_c.2.isLt;omega
     exact_mod_cast this
   have h1:WQ<=(w:ℝ)*(M:ℝ)*p:=harea.trans (_w (_h k5 (_B w)) hp0);have z4:=_w h1 (_p v5)
   have heq:(w:ℝ)*(M:ℝ)*p*(M:ℝ)=(w:ℝ)*((M:ℝ)^2*p):=by ring
   rw[heq,hMp] at z4
   have h2:WQ*((10:ℝ)^13*T^4)<=(w:ℝ)*T^2:=(_h hM (by unfold WQ;positivity)).trans z4
   have h3:(10000:ℝ)*T^2<=(w:ℝ):=by
     have z7:0<T^2:=_aE v4
     have h4:(10000:ℝ)*T^2*T^2=WQ*((10:ℝ)^13*T^4):=by
       unfold WQ;ring
     nlinarith only[h2,h4,z7]
   have z6:(1:ℝ)<=T^2:=by nlinarith only[hT]
   linarith only[h3,z6]
 have w8:200*T^2+12<=(h:ℝ):=by
   have k2:(w:ℝ)<=(M:ℝ):=by
     have:w<=M:=by dsimp only[w];have:=x_c.1.isLt;omega
     exact_mod_cast this
   have h1:WQ<=(M:ℝ)*(h:ℝ)*p:=harea.trans (_w (_w k2 (_B h)) hp0);have z4:=_w h1 (_p v5)
   have heq:(M:ℝ)*(h:ℝ)*p*(M:ℝ)=(h:ℝ)*((M:ℝ)^2*p):=by ring
   rw[heq,hMp] at z4
   have h2:WQ*((10:ℝ)^13*T^4)<=(h:ℝ)*T^2:=(_h hM (by unfold WQ;positivity)).trans z4
   have h3:(10000:ℝ)*T^2<=(h:ℝ):=by
     have z7:0<T^2:=_aE v4
     have h4:(10000:ℝ)*T^2*T^2=WQ*((10:ℝ)^13*T^4):=by
       unfold WQ;ring
     nlinarith only[h2,h4,z7]
   have z6:(1:ℝ)<=T^2:=by nlinarith only[hT]
   linarith only[h3,z6]
 let q0:({c:Fin M×Fin M // c∉R}->Bool)->({c:Fin M×Fin M // c∈R}->Bool)->Vv M M:=fun g_out g_in c=>if hc:c∈R then g_in ⟨c,hc⟩ else g_out ⟨c,hc⟩
 have w0:e_c∉R:=fun hm=>_4 _ (_a.mp hm).2.1
 have z9:x_c∉R:=fun hm=>_4 _ (_a.mp hm).2.2.1
 have z3:∀ g_out g_in,W2 (q0 g_out g_in) \ WN e x (W2 (q0 g_out g_in)) =W2 (q0 g_out (fun _=>false)):=by
   intro g_out g_in;ext q;simp only[_R,WN,_a,W2,_d,_g,true_and];constructor
   · rintro ⟨⟨c,hc_t,rfl⟩,w7⟩
     have hcR:c∉R:=fun hm=>by
       have hb:=(_a.mp hm).2;exact w7 ⟨⟨c,hc_t,rfl⟩,⟨hb.1,hb.2.2.1⟩,⟨hb.2.1,hb.2.2.2⟩⟩
     refine ⟨c,?_,rfl⟩
     dsimp only[q0] at hc_t ⊢;rwa[_aF hcR] at hc_t ⊢
   · rintro ⟨c,hc_t,rfl⟩
     have hcR:c∉R:=fun hm=>by
       dsimp only[q0] at hc_t;rw[_V hm] at hc_t;simp at hc_t
     have j2:q0 g_out g_in c=true:=by
       dsimp only[q0] at hc_t ⊢;rwa[_aF hcR] at hc_t ⊢
     refine ⟨⟨c,j2,rfl⟩,fun ⟨_,h1,h2⟩=>hcR ?_⟩
     exact _a.mpr ⟨_g _,h1.1,h2.1,h1.2,h2.2⟩
 have q4:∀ g_out g_in,Vc M S r i T e_c x_c (q0 g_out g_in) ↔
     Vc M S r i T e_c x_c (q0 g_out (fun _=>false)):=by
   intro g_out g_in;unfold Vc;dsimp only
   rw[show (e_c.1.1,e_c.2.1)=e from rfl,show (x_c.1.1,x_c.2.1)=x from rfl,z3 g_out g_in,show WN e x (W2 (q0 g_out (fun _=>false)))=∅ from by
       rw[_1];intro q hq;rcases _a.mp hq with ⟨hqP,h1,h2⟩;rcases _d.mp hqP with ⟨c,hc,rfl⟩;have hcR:c∈R:=_a.mpr ⟨_g _,h1.1,h2.1,h1.2,h2.2⟩;have ht:=(_a.mp hc).2;dsimp only[q0] at ht;rw[_V hcR] at ht;simp at ht,
     _bK]
   have j5:q0 g_out g_in e_c=q0 g_out (fun _=>false) e_c:=by
     dsimp only[q0];rw[_aF w0,_aF w0]
   have j4:q0 g_out g_in x_c=q0 g_out (fun _=>false) x_c:=by
     dsimp only[q0];rw[_aF z9,_aF z9]
   rw[j5,j4]
 unfold WH;rw[hgrid_split R p,hgrid_split R p];dsimp only;rw[_x]
 refine _y fun g_out _=>?_
 rw[← _bm,_bP WR,_bm]
 have w3:0<=∏ c:{c:Fin M×Fin M // c∉R},if g_out c=true then p else 1-p:=_aT fun c _=>by split_ifs <;> linarith only[hp0,hp1]
 refine _h ?_ w3
 let g0:=q0 g_out (fun _=>false)
 by_cases hgo:Vc M S r i T e_c x_c g0
 ·
   have j3:∑ g_in:{c:Fin M×Fin M // c∈R}->Bool,(∏ c,if g_in c=true then p else 1-p) *(if Vc M S r i T e_c x_c (q0 g_out g_in)/\∀ c∈R,q0 g_out g_in c=false then (1:ℝ) else 0) =(1-p)^R.card:=by
     let z0:{c:Fin M×Fin M // c∈R}->Bool:=fun _=>false
     rw[_b3 z0]
     · have k6:Vc M S r i T e_c x_c (q0 g_out z0)/\∀ c∈R,q0 g_out z0 c=false:=⟨(q4 g_out z0).mpr hgo,fun c hc=>by dsimp only[q0,z0];rw[_V hc]⟩
       rw[_U k6,_aW]
       calc
         (∏ c:{c // c∈R},if z0 c=true then p else 1-p)
           = ∏ _c:{c // c∈R},(1-p):=_af rfl fun _ _=>rfl
         _ = (1-p)^R.card:=by rw[_az,_8,_bW]
     · intro g_in _ hne
       have hex:∃ c:{c // c∈R},g_in c≠false:=by
         by_contra hall;push Not at hall;exact hne (funext hall)
       rcases hex with ⟨⟨c,hc⟩,hcf⟩
       have w7:¬ (Vc M S r i T e_c x_c (q0 g_out g_in)/\∀ c'∈R,q0 g_out g_in c'=false):=by
         intro h1;have:=h1.2 c hc;dsimp only[q0] at this;rw[_V hc] at this;exact hcf this
       rw[_ac w7,_bs]
     · intro h;exact _0 (_g z0) h
   refine _ak (b:=WR*(1-p)^R.card) (_bi ?_) ?_
   · congr 1
     refine (_l rfl fun g_in _=>?_).trans j3
     congr 1
     by_cases h1:Vc M S r i T e_c x_c (q0 g_out g_in)/\∀ c∈R,q0 g_out g_in c=false
     · rw[_U h1,_U h1]
     · rw[_ac h1,_ac h1]
   let q2:=W2 g0
   have h0:WC q2:=by
     have z5:=hgo;unfold Vc at z5;dsimp only at z5
     have k1:WN e x q2=∅:=by
       rw[_1];intro q hq;rcases _a.mp hq with ⟨hqP,h1,h2⟩;rcases _d.mp hqP with ⟨c,hc,rfl⟩;have hcR:c∈R:=_a.mpr ⟨_g _,h1.1,h2.1,h1.2,h2.2⟩;have ht:=(_a.mp hc).2;dsimp only[g0,q0] at ht;rw[_V hcR] at ht;simp at ht
     have hsd:q2 \ WN e x q2=q2:=by rw[k1,_bK]
     simpa[q2,g0,e,x,hsd] using z5.2.2.1
   have q8:(q2.card:ℝ)<=100*T^2:=by
     have z5:=hgo;unfold Vc at z5;dsimp only at z5
     have k1:WN e x q2=∅:=by
       rw[_1];intro q hq;rcases _a.mp hq with ⟨hqP,h1,h2⟩;rcases _d.mp hqP with ⟨c,hc,rfl⟩;have hcR:c∈R:=_a.mpr ⟨_g _,h1.1,h2.1,h1.2,h2.2⟩;have ht:=(_a.mp hc).2;dsimp only[g0,q0] at ht;rw[_V hcR] at ht;simp at ht
     have hsd:q2 \ WN e x q2=q2:=by rw[k1,_bK]
     simpa[q2,g0,e,x,hsd] using z5.2.2.2.1
   let Ux:=(_bu e_c.1.1 x_c.1.1).filter (fun u=>∀ q∈q2,q.1≠u)
   let Uy:=(_bu e_c.2.1 x_c.2.1).filter (fun u=>∀ q∈q2,q.2≠u)
   have v3:(w:ℝ)/2<=(Ux.card:ℝ)-6:=by
     have w5:(_bu e_c.1.1 x_c.1.1).card=w:=by simp[w,Nat.card_Ioo]
     have h9:_bu e_c.1.1 x_c.1.1 \ Ux⊆q2.image _P:=by
       intro u hu;rcases _R.mp hu with ⟨huI,huN⟩;simp only[Ux,_a,huI,true_and,not_forall,Classical.not_not] at huN;rcases huN with ⟨q,hqP,rfl⟩;exact _I _P hqP
     have hle:w<=Ux.card+q2.card:=by
       have h1:(_bu e_c.1.1 x_c.1.1 \ Ux).card<=q2.card:=(_2 h9).trans _br;have h2:(_bu e_c.1.1 x_c.1.1 \ Ux).card+Ux.card=(_bu e_c.1.1 x_c.1.1).card:=_b7 (_ap _ _);omega
     have w9:(w:ℝ)<=(Ux.card:ℝ)+(q2.card:ℝ):=by exact_mod_cast hle
     linarith only[w9,q8,w6]
   have v2:(h:ℝ)/2<=(Uy.card:ℝ)-6:=by
     have w5:(_bu e_c.2.1 x_c.2.1).card=h:=by simp[h,Nat.card_Ioo]
     have h9:_bu e_c.2.1 x_c.2.1 \ Uy⊆q2.image _ar:=by
       intro u hu;rcases _R.mp hu with ⟨huI,huN⟩;simp only[Uy,_a,huI,true_and,not_forall,Classical.not_not] at huN;rcases huN with ⟨q,hqP,rfl⟩;exact _I _ar hqP
     have hle:h<=Uy.card+q2.card:=by
       have h1:(_bu e_c.2.1 x_c.2.1 \ Uy).card<=q2.card:=(_2 h9).trans _br;have h2:(_bu e_c.2.1 x_c.2.1 \ Uy).card+Uy.card=(_bu e_c.2.1 x_c.2.1).card:=_b7 (_ap _ _);omega
     have w9:(h:ℝ)<=(Uy.card:ℝ)+(q2.card:ℝ):=by exact_mod_cast hle
     linarith only[w9,q8,w8]
   have k8:7<=Ux.card:=by
     have h8:(1:ℝ)<=(w:ℝ)/2:=by
       have z6:(1:ℝ)<=T^2:=by nlinarith only[hT]
       linarith only[w6,z6]
     have:(7:ℝ)<=(Ux.card:ℝ):=by linarith only[v3,h8]
     exact_mod_cast this
   have k7:7<=Uy.card:=by
     have k0:(1:ℝ)<=(h:ℝ)/2:=by
       have z6:(1:ℝ)<=T^2:=by nlinarith only[hT]
       linarith only[w8,z6]
     have:(7:ℝ)<=(Uy.card:ℝ):=by linarith only[v2,k0]
     exact_mod_cast this
   let q3:=Ux.powersetCard 7×ˢUy.powersetCard 7
   let q1:Finset ℕ×Finset ℕ->({c:Fin M×Fin M // c∈R}->Bool):=fun pr c =>if hcard:pr.1.card=7/\pr.2.card=7 then
       let eX:=pr.1.orderIsoOfFin hcard.1;let eY:=pr.2.orderIsoOfFin hcard.2
       decide (∃ k:Fin 7,c.1.1.1=(eX k).1/\c.1.2.1=(eY (W9 k)).1)
     else false
   have z2:∀ pr∈q3,(∏ c:{c // c∈R},if q1 pr c=true then p else 1-p)=p^7*(1-p)^(R.card-7) /\
       Xt (q0 g_out (q1 pr)) /\
       Vc M S r i T e_c x_c (q0 g_out (q1 pr)) /\
       WO false (W2 (q0 g_out (q1 pr))) e x:=by
     intro ⟨X7,Y7⟩ hpr;rcases _9.mp hpr with ⟨hX,hY⟩;rcases _ae.mp hX with ⟨hXsub,hXcard⟩;rcases _ae.mp hY with ⟨hYsub,hYcard⟩;let eX:=X7.orderIsoOfFin hXcard;let eY:=Y7.orderIsoOfFin hYcard
     have q7:∀ k:Fin 7,e_c.1.1<(eX k).1/\(eX k).1<x_c.1.1:=fun k =>_bO.mp (_a.mp (hXsub (eX k).2)).1
     have q6:∀ k:Fin 7,e_c.2.1<(eY k).1/\(eY k).1<x_c.2.1:=fun k =>_bO.mp (_a.mp (hYsub (eY k).2)).1
     have w2:∀ k:Fin 7,∀ q∈q2,q.1≠(eX k).1:=fun k =>(_a.mp (hXsub (eX k).2)).2
     have w1:∀ k:Fin 7,∀ q∈q2,q.2≠(eY k).1:=fun k =>(_a.mp (hYsub (eY k).2)).2
     let z8:Fin 7->{c:Fin M×Fin M // c∈R}:=fun k =>⟨(⟨(eX k).1,_H (q7 k).2 x_c.1.isLt⟩,⟨(eY (W9 k)).1,_H (q6 (W9 k)).2 x_c.2.isLt⟩),_a.mpr ⟨_g _,(q7 k).1,(q7 k).2,(q6 (W9 k)).1,(q6 (W9 k)).2⟩⟩
     have w4:_au z8:=fun k₁ k₂ heq=>by
       have h1:(eX k₁).1=(eX k₂).1:=_J (fun c:{c:Fin M×Fin M // c∈R}=>c.1.1.1) heq
       exact eX.injective (Subtype.ext h1)
     have z1:∀ c:{c // c∈R},q1 (X7,Y7) c=true↔c∈_b.image z8:=by
       intro c;simp only[q1,_V (And.intro hXcard hYcard),decide_eq_true_eq,_d,_g,true_and];constructor
       · rintro ⟨k,h1,h2⟩
         exact ⟨k,Subtype.ext (_ax (_K h1.symm) (_K h2.symm))⟩
       · rintro ⟨k,rfl⟩;exact ⟨k,rfl,rfl⟩
     have v9:_b.filter (fun c:{c // c∈R}=>q1 (X7,Y7) c=true)=_b.image z8:=by
       ext c;simp[z1]
     have q9:(_b.filter (fun c:{c // c∈R}=>q1 (X7,Y7) c=true)).card=7:=by
       rw[v9,_N _ w4,_bp]
     have hwt:(∏ c:{c // c∈R},if q1 (X7,Y7) c=true then p else 1-p)=p^7*(1-p)^(R.card-7):=by
       rw[← Finset.prod_filter_mul_prod_filter_not _b (fun c:{c // c∈R}=>q1 (X7,Y7) c=true)]
       have h1:∏ c∈_b.filter (fun c:{c // c∈R}=>q1 (X7,Y7) c=true),(if q1 (X7,Y7) c=true then p else 1-p)=p^7:=by
         rw[_af rfl (fun c hc=>_U (_a.mp hc).2),_az,q9]
       have h2:∏ c∈_b.filter (fun c:{c // c∈R}=>¬ q1 (X7,Y7) c=true),(if q1 (X7,Y7) c=true then p else 1-p)=(1-p)^(R.card-7):=by
         rw[_af rfl (fun c hc=>_ac (_a.mp hc).2),_az]
         have k9:=Finset.card_filter_add_card_filter_not (s:=(_b:Finset {c // c∈R}))
           (p:=fun c=>q1 (X7,Y7) c=true)
         rw[q9,_8,_bW] at k9;congr 1;omega
       rw[h1,h2]
     let fG:Fin 7->ℕ×ℕ:=fun k=>((eX k).1,(eY (W9 k)).1)
     have v8:_au fG:=fun k₁ k₂ heq =>eX.injective (Subtype.ext (_C heq).1)
     have q5:WN e x (W2 (q0 g_out (q1 (X7,Y7))))=_b.image fG:=by
       ext q;simp only[WN,_a,W2,_d,_g,true_and];constructor
       · rintro ⟨⟨c,hc_t,rfl⟩,h1,h2⟩
         have hcR:c∈R:=_a.mpr ⟨_g _,h1.1,h2.1,h1.2,h2.2⟩;dsimp only[q0] at hc_t;rw[_V hcR] at hc_t;rcases _d.mp ((z1 ⟨c,hcR⟩).mp hc_t) with ⟨k,_,hk⟩
         exact ⟨k,_J (fun u:{c:Fin M×Fin M // c∈R}=>(u.1.1.1,u.1.2.1)) hk⟩
       · rintro ⟨k,rfl⟩
         refine ⟨⟨(z8 k).1,?_,rfl⟩,⟨(q7 k).1,(q6 (W9 k)).1⟩,⟨(q7 k).2,(q6 (W9 k)).2⟩⟩
         dsimp only[q0];rw[_V (z8 k).2];exact (z1 (z8 k)).mpr (_I z8 (_g k))
     have j8:WO false (W2 (q0 g_out (q1 (X7,Y7)))) e x:=by
       unfold WO;simp only[Bool.false_eq_true,↓reduceIte]
       refine ⟨by rw[q5,_N _ v8,_bp],fG,fun k=>by rw[q5];exact _I fG (_g k),fun k₁ k₂ hk=>eX.strictMono hk,fun k₁ k₂=>?_⟩
       exact ⟨fun hlt=>eY.strictMono hlt,fun hlt=>eY.strictMono.lt_iff_lt.mp hlt⟩
     have h5:Xt (q0 g_out (q1 (X7,Y7))):=by
       intro q₁ h1 q₂ h2 hne
       have h6:∀ q∈W2 (q0 g_out (q1 (X7,Y7))),q∈q2\/q∈_b.image fG:=by
         intro q hq
         by_cases hin:q∈WN e x (W2 (q0 g_out (q1 (X7,Y7))))
         · right;rwa[← q5]
         · left;dsimp only[q2,g0];rw[← z3 g_out (q1 (X7,Y7))];exact _R.mpr ⟨hq,hin⟩
       rcases h6 q₁ h1 with h1o | h1i <;> rcases h6 q₂ h2 with h2o | h2i
       · exact h0 q₁ h1o q₂ h2o hne
       · rcases _d.mp h2i with ⟨k,_,rfl⟩
         exact ⟨w2 k q₁ h1o,w1 (W9 k) q₁ h1o⟩
       · rcases _d.mp h1i with ⟨k,_,rfl⟩
         exact ⟨(w2 k q₂ h2o).symm,(w1 (W9 k) q₂ h2o).symm⟩
       · rcases _d.mp h1i with ⟨k₁,_,rfl⟩
         rcases _d.mp h2i with ⟨k₂,_,rfl⟩
         have h7:k₁≠k₂:=fun e=>hne (by rw[e])
         refine ⟨fun hx=>h7 (eX.injective (Subtype.ext hx)),fun hy=>h7 (W9.injective (eY.injective (Subtype.ext hy)))⟩
     exact ⟨hwt,h5,(q4 g_out (q1 (X7,Y7))).mpr hgo,j8⟩
   have v7:Set.InjOn q1 (q3:Set _):=by
     intro ⟨X1,Y1⟩ h1 ⟨X2,Y2⟩ h2 heq;rcases _9.mp h1 with ⟨hX1,hY1⟩;rcases _9.mp h2 with ⟨hX2,hY2⟩;rcases _ae.mp hX1 with ⟨hX1sub,hX1c⟩;rcases _ae.mp hY1 with ⟨hY1sub,hY1c⟩;rcases _ae.mp hX2 with ⟨hX2sub,hX2c⟩;rcases _ae.mp hY2 with ⟨hY2sub,hY2c⟩
     have j7:X1=X2:=by
       apply Finset.eq_of_subset_of_card_le
       · intro u hu
         let eX1:=X1.orderIsoOfFin hX1c;let eY1:=Y1.orderIsoOfFin hY1c;let k:=eX1.symm ⟨u,hu⟩;have k4:(eX1 k).1=u:=_J Subtype.val (eX1.apply_symm_apply ⟨u,hu⟩);have hXI:=_bO.mp (_a.mp (hX1sub hu)).1;have hYI:=_bO.mp (_a.mp (hY1sub (eY1 (W9 k)).2)).1
         let c:{c:Fin M×Fin M // c∈R}:=⟨(⟨u,_H hXI.2 x_c.1.isLt⟩,⟨(eY1 (W9 k)).1,_H hYI.2 x_c.2.isLt⟩),_a.mpr ⟨_g _,hXI.1,hXI.2,hYI.1,hYI.2⟩⟩
         have ht1:q1 (X1,Y1) c=true:=by
           simp only[q1,_V (And.intro hX1c hY1c),decide_eq_true_eq];exact ⟨k,k4.symm,rfl⟩
         rw[heq] at ht1;simp only[q1,_V (And.intro hX2c hY2c),decide_eq_true_eq] at ht1;rcases ht1 with ⟨k',hk',_⟩;have hu2:u=(X2.orderIsoOfFin hX2c k').1:=hk';rw[hu2];exact (X2.orderIsoOfFin hX2c k').2
       · dsimp only at hX1c hX2c;omega
     have j6:Y1=Y2:=by
       apply Finset.eq_of_subset_of_card_le
       · intro v hv
         let eX1:=X1.orderIsoOfFin hX1c;let eY1:=Y1.orderIsoOfFin hY1c;let k:=W9.symm (eY1.symm ⟨v,hv⟩)
         have k3:(eY1 (W9 k)).1=v:=by
           simp only[k,Equiv.apply_symm_apply];exact _J Subtype.val (eY1.apply_symm_apply ⟨v,hv⟩)
         have hXI:=_bO.mp (_a.mp (hX1sub (eX1 k).2)).1;have hYI:=_bO.mp (_a.mp (hY1sub hv)).1;let c:{c:Fin M×Fin M // c∈R}:=⟨(⟨(eX1 k).1,_H hXI.2 x_c.1.isLt⟩,⟨v,_H hYI.2 x_c.2.isLt⟩),_a.mpr ⟨_g _,hXI.1,hXI.2,hYI.1,hYI.2⟩⟩
         have ht1:q1 (X1,Y1) c=true:=by
           simp only[q1,_V (And.intro hX1c hY1c),decide_eq_true_eq];exact ⟨k,rfl,k3.symm⟩
         rw[heq] at ht1;simp only[q1,_V (And.intro hX2c hY2c),decide_eq_true_eq] at ht1;rcases ht1 with ⟨k',_,hk'⟩;have hv2:v=(Y2.orderIsoOfFin hY2c (W9 k')).1:=hk';rw[hv2];exact (Y2.orderIsoOfFin hY2c (W9 k')).2
       · dsimp only at hY1c hY2c;omega
     exact _ax j7 j6
   have v0:WR<=(q3.card:ℝ)*p^7:=by
     have v1:(q3.card:ℝ)=(_aZ Ux.card 7:ℝ)*(_aZ Uy.card 7:ℝ):=by
       dsimp only[q3];rw[_cg,_bU,_bU,_a5]
     rw[v1]
     have hcX:((w:ℝ)/2)^7/(_o 7:ℝ)<=(_aZ Ux.card 7:ℝ):=(_3 (_ad (by positivity) v3 7) (by positivity)).trans
         (YQ k8)
     have hcY:((h:ℝ)/2)^7/(_o 7:ℝ)<=(_aZ Uy.card 7:ℝ):=(_3 (_ad (by positivity) v2 7) (by positivity)).trans
         (YQ k7)
     have z4:=_w (_aN hcX hcY (by positivity) (by positivity)) (_by hp0 7)
     refine (_ak ?_ z4)
     have j0:((w:ℝ)/2)^7/(_o 7:ℝ)*(((h:ℝ)/2)^7/(_o 7:ℝ))*p^7 =((w:ℝ)*(h:ℝ)*p/4)^7/((_o 7:ℝ)^2):=by ring
     rw[j0];unfold WR
     refine _3 (_ad (by unfold WQ;positivity) ?_ 7) (by positivity)
     linarith only[harea]
   have v6:(1-p)^R.card<=(1-p)^(R.card-7):=pow_le_pow_of_le_one (by linarith only[hp1]) (by linarith only[hp0]) (_bM R.card 7)
   refine (calc WR*(1-p)^R.card
       <= ((q3.card:ℝ)*p^7)*(1-p)^R.card:=_w v0 (_by (by linarith only[hp1]) _)
     _ <= (q3.card:ℝ)*(p^7*(1-p)^(R.card-7)):=by
         rw[_bm];exact _h (_h v6 (_by hp0 7)) (_B _)
     _ = ∑ _pr∈q3,(p^7*(1-p)^(R.card-7)):=by rw[_T,_ai]
     _ = ∑ pr∈q3,(∏ c:{c // c∈R},if q1 pr c=true then p else 1-p):=_l rfl fun pr hpr=>(z2 pr hpr).1.symm
     _ = ∑ g_in∈q3.image q1,(∏ c:{c // c∈R},if g_in c=true then p else 1-p):=(_bF (f:=fun g_in:{c // c∈R}->Bool =>∏ c:{c // c∈R},if g_in c=true then p else 1-p) v7).symm
     _ = ∑ g_in∈q3.image q1,(∏ c:{c // c∈R},if g_in c=true then p else 1-p) *(if Xt (q0 g_out g_in) /\
             Vc M S r i T e_c x_c (q0 g_out g_in) /\
             WO false (W2 (q0 g_out g_in)) e x
            then (1:ℝ) else 0):=
         _l rfl fun g_in hg=>by
           rcases _d.mp hg with ⟨pr,hpr,rfl⟩;have hs:=z2 pr hpr;rw[_U ⟨hs.2.1,hs.2.2.1,hs.2.2.2⟩,_aW]
     _ <= ∑ g_in:{c // c∈R}->Bool,(∏ c:{c // c∈R},if g_in c=true then p else 1-p) *(if Xt (q0 g_out g_in) /\
             Vc M S r i T e_c x_c (q0 g_out g_in) /\
             WO false (W2 (q0 g_out g_in)) e x
            then (1:ℝ) else 0):=
         _S (_a3 _) fun g_in _ _ =>_Q (_aT fun c _=>by split_ifs <;> linarith only[hp0,hp1])
            (by split_ifs <;> norm_num)).trans (_bi (_l rfl fun g_in _=>by
       congr 1
       by_cases h1:Xt (q0 g_out g_in)/\Vc M S r i T e_c x_c (q0 g_out g_in) /\
           WO false (W2 (q0 g_out g_in)) e x
       · rw[_U h1,_U h1]
       · rw[_ac h1,_ac h1]))
 ·
   refine _ak (b:=0) (_bi ?_) ?_
   · rw[_be (fun g_in _=>?_),_bs]
     have w7:¬ (Vc M S r i T e_c x_c (q0 g_out g_in)/\∀ c∈R,q0 g_out g_in c=false):=fun h1=>hgo ((q4 g_out g_in).mp h1.1)
     rw[_ac w7,_bs]
   exact _F fun g_in _ =>_Q (_aT fun c _=>by split_ifs <;> linarith only[hp0,hp1])
       (by split_ifs <;> norm_num)
lemma ZZ
  (hgrid_split:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F:Vv a b->ℝ),W1 p F =∑ g_out:{c:Fin a×Fin b // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *∑ g_in:{c:Fin a×Fin b // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩))
  (h22:∀ {S:Finset ℕ} {r:ℕ} {s:Bool} {P P':Finset (ℕ×ℕ)} {e x:ℕ×ℕ},P \ WN e x P=P' \ WN e x P' ->W8 S P e=W8 S P' e/\WM P x=WM P' x /\
    (XQ S r s P e x↔XQ S r s P' e x))
  (h23:∀ {S:Finset ℕ} {r:ℕ},(∀ j∈S,j<r) ->∀ {s:Bool} {P:Finset (ℕ×ℕ)} {e x:ℕ×ℕ},e∈P->x∈P->Vs e x->XQ S r s P e x->WO s P e x ->WF (WY S (W8 S P e+(if s then 1 else 0)+1)) (Vj (WM P x+1)) P)
  (h24:∀ {S:Finset ℕ} {r:ℕ},(∀ j∈S,j<r) ->∀ {s:Bool} {P:Finset (ℕ×ℕ)},WC P->∀ {p0:ℕ} {e x e' x':ℕ×ℕ},e∈P->x∈P->Vs e x->e'∈P->x'∈P->Vs e' x' ->W8 S P e+(if s then 1 else 0)+1=p0 ->W8 S P e'+(if s then 1 else 0)+1=p0 ->XQ S r s P e x->WO s P e x ->XQ S r s P e' x'->WO s P e' x' ->WM P x=WM P x'->e=e'/\x=x')
  {M r i:ℕ} {S:Finset ℕ} (hS:∀ j∈S,j<r) (hi:r+1<=i)
  {T p:ℝ} (hT:(10:ℝ)^10<=T) (hM:(10:ℝ)^13*T^4<=(M:ℝ))
  (hp0:0<=p) (hp1:p<=1) (hMp:(M:ℝ)^2*p=T^2):
  WR*W1 (a:=M) (b:=M) p (fun g =>(((WS M p).filter (fun pr =>Vc M S r i T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false)).card:ℝ)) <=W1 (a:=M) (b:=M) p (fun g=>if Xt g then (Ws S i (W2 g):ℝ) else 0):=by
 have hpt:∀ g:Vv M M,(∑ pr∈WS M p,if Xt g/\Vc M S r i T pr.1 pr.2 g /\
       WO false (W2 g) (pr.1.1.1,pr.1.2.1) (pr.2.1.1,pr.2.2.1)
      then (1:ℝ) else 0) <=
    if Xt g then (Ws S i (W2 g):ℝ) else 0:=by
  intro g
  by_cases hcf:Xt g
  · rw[_U hcf]
    let P:=W2 g
    let GP:=(WS M p).filter (fun pr =>Xt g/\Vc M S r i T pr.1 pr.2 g /\
     WO false P (pr.1.1.1,pr.1.2.1) (pr.2.1.1,pr.2.2.1))
    have q3:(∑ pr∈WS M p,if Xt g/\Vc M S r i T pr.1 pr.2 g /\
         WO false P (pr.1.1.1,pr.1.2.1) (pr.2.1.1,pr.2.2.1)
       then (1:ℝ) else 0)=(GP.card:ℝ):=by
     rw[← _av,_T,_ai,_aW]
    rw[q3]
    have q0:∀ pr∈GP,
      let e:=(pr.1.1.1,pr.1.2.1);let x:=(pr.2.1.1,pr.2.2.1)
      e∈P/\x∈P/\Vs e x/\W8 S P e=2*i-1 /\
      XQ S r false P e x/\WO false P e x:=by
     intro pr hpr;rcases _a.mp hpr with ⟨hbig,_,hgo,hG⟩;rcases (_a.mp hbig).2 with ⟨hxlt,hylt,_⟩;unfold Vc at hgo;dsimp only at hgo;rcases hgo with ⟨he_t,hx_t,_,_,hlev_out,hO_out⟩;let e:=(pr.1.1.1,pr.1.2.1);let x:=(pr.2.1.1,pr.2.2.1);let q8:=P \ WN e x P
     have q9:P \ WN e x P=q8 \ WN e x q8:=by
      have z5:WN e x q8=∅:=by
       rw[_1];intro q hq;have hqF:=_a.mp hq;have hqS:=_R.mp hqF.1;exact hqS.2 (_a.mpr ⟨hqS.1,hqF.2⟩)
      rw[z5,_bK]
     have z3:=h22 (S:=S) (r:=r) (s:=false) q9
     refine ⟨_d.mpr ⟨pr.1,_a.mpr ⟨_g _,he_t⟩,rfl⟩,_d.mpr ⟨pr.2,_a.mpr ⟨_g _,hx_t⟩,rfl⟩,⟨by omega,by omega⟩,z3.1.trans hlev_out,z3.2.2.mpr hO_out,hG⟩
    let φ:((Fin M×Fin M)×(Fin M×Fin M))->ℕ:=fun pr=>WM P (pr.2.1.1,pr.2.2.1)+1
    have q2:GP.card<=Ws S i P:=by
     unfold Ws
     have q1:GP.image φ⊆(_n (P.card+1)).filter
       (fun b=>WF (WY S (2*i)) (Vj b) P):=by
      intro b hb;rcases _d.mp hb with ⟨pr,hpr,rfl⟩;rcases q0 pr hpr with ⟨heP,hxP,hex,hlev,hO,hG⟩;have z2:=h23 hS heP hxP hex hO hG
      have h2i:W8 S P (pr.1.1.1,pr.1.2.1)+(if false=true then 1 else 0)+1=2*i:=by
       simp only[Bool.false_eq_true,↓reduceIte,_bY];omega
      rw[h2i] at z2
      have z1:φ pr<P.card+1:=by
       dsimp only[φ,WM]
       let k0:=_a6 (fun k=>Vd (NE P (pr.2.1.1,pr.2.2.1)) (Vj k)) P.card
       have q4:Vd (NE P (pr.2.1.1,pr.2.2.1)) (Vj k0):=_bE (P:=fun k=>Vd (NE P (pr.2.1.1,pr.2.2.1)) (Vj k))
          (_bz _) ⟨fun j=>Fin.elim0 j,fun j=>Fin.elim0 j,fun j=>Fin.elim0 j,fun j=>Fin.elim0 j⟩
       have z4:k0<=(NE P (pr.2.1.1,pr.2.2.1)).card:=YV q4
       have q5:NE P (pr.2.1.1,pr.2.2.1)⊆(P.erase (pr.1.1.1,pr.1.2.1)).erase (pr.2.1.1,pr.2.2.1):=by
         intro q hq;have hqF:=_a.mp hq
         refine _bG.mpr ⟨fun heq=>by rw[heq] at hqF;exact _4 _ hqF.2.1,_bG.mpr ⟨fun heq=>by rw[heq] at hqF;exact _bB hex.1 hqF.2.1,hqF.1⟩⟩
       have q7:(pr.2.1.1,pr.2.2.1)≠(pr.1.1.1,pr.1.2.1):=fun h=>_4 _ (by rw[h] at hex;exact hex.1)
       have z0:((P.erase (pr.1.1.1,pr.1.2.1)).erase (pr.2.1.1,pr.2.2.1)).card+2=P.card:=by
         have h1:(pr.2.1.1,pr.2.2.1)∈P.erase (pr.1.1.1,pr.1.2.1):=_bG.mpr ⟨q7,hxP⟩;have h2:=Finset.card_erase_add_one h1;have h3:=Finset.card_erase_add_one heP;omega
       have z6:=_2 q5;omega
      exact _a.mpr ⟨_A.mpr z1,z2⟩
     have hφ_inj:Set.InjOn φ (GP:Set _):=by
      intro pr₁ h1 pr₂ h2 heq;rcases q0 pr₁ h1 with ⟨he1,hx1,hex1,hlev1,hO1,hG1⟩;rcases q0 pr₂ h2 with ⟨he2,hx2,hex2,hlev2,hO2,hG2⟩
      have hht:WM P (pr₁.2.1.1,pr₁.2.2.1)=WM P (pr₂.2.1.1,pr₂.2.2.1):=by
       dsimp only[φ] at heq;omega
      have q6:=h24 hS hcf (p0:=2*i) he1 hx1 hex1 he2 hx2 hex2
       (by dsimp only[P] at hlev1;simp only[Bool.false_eq_true,↓reduceIte,_bY];omega)
       (by dsimp only[P] at hlev2;simp only[Bool.false_eq_true,↓reduceIte,_bY];omega) hO1 hG1 hO2 hG2 hht
      exact _ax
       (_ax (_K (_C q6.1).1) (_K (_C q6.1).2))
       (_ax (_K (_C q6.2).1) (_K (_C q6.2).2))
     calc
      GP.card=(GP.image φ).card:=(_bn hφ_inj).symm
      _ <= _:=_2 q1
    exact_mod_cast q2
  · rw[_ac hcf]
    refine _bi (_be fun pr _=>?_)
    simp[hcf]
 calc
  WR*W1 (a:=M) (b:=M) p (fun g =>(((WS M p).filter (fun pr =>Vc M S r i T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false)).card:ℝ))
    = WR*∑ pr∈WS M p,WH (a:=M) (b:=M) p
       (fun g=>Vc M S r i T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false):=by
      congr 1;unfold WH;rw[← Z1]
      refine _l rfl fun g _=>?_
      congr 1;dsimp only
      calc
       (((WS M p).filter (fun pr =>Vc M S r i T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false)).card:ℝ)
         = ∑ pr∈WS M p,if Vc M S r i T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false then (1:ℝ) else 0:=by
          rw[← _av,_T,_ai,_aW]
       _ = _:=_l rfl fun pr _=>by
          by_cases h:Vc M S r i T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false
          · rw[_U h,_U h]
          · rw[_ac h,_ac h]
  _ = ∑ pr∈WS M p,WR *WH (a:=M) (b:=M) p
       (fun g=>Vc M S r i T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false):=
      _x _ _ _
  _ <= ∑ pr∈WS M p,WH (a:=M) (b:=M) p
       (fun g=>Xt g/\Vc M S r i T pr.1 pr.2 g /\
         WO false (W2 g) (pr.1.1.1,pr.1.2.1) (pr.2.1.1,pr.2.2.1)):=
      _y fun pr hpr=>YR hgrid_split hT hM hp0 hp1 hMp pr.1 pr.2 hpr
  _ = W1 (a:=M) (b:=M) p (fun g=>∑ pr∈WS M p,if Xt g/\Vc M S r i T pr.1 pr.2 g /\
         WO false (W2 g) (pr.1.1.1,pr.1.2.1) (pr.2.1.1,pr.2.2.1)
       then (1:ℝ) else 0):=by
      unfold WH;rw[← Z1]
      refine _l rfl fun g _=>?_
      congr 1;dsimp only
      exact _l rfl fun pr _=>by
       by_cases h:Xt g/\Vc M S r i T pr.1 pr.2 g /\
         WO false (W2 g) (pr.1.1.1,pr.1.2.1) (pr.2.1.1,pr.2.2.1)
       · rw[_U h,_U h]
       · rw[_ac h,_ac h]
  _ <= W1 (a:=M) (b:=M) p (fun g=>if Xt g then (Ws S i (W2 g):ℝ) else 0):=XC hp0 hp1 hpt
lemma Zw
  (hgrid_split:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F:Vv a b->ℝ),W1 p F =∑ g_out:{c:Fin a×Fin b // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *∑ g_in:{c:Fin a×Fin b // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩))
  (hgrid_indep:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F₁ F₂:Vv a b->ℝ),(∀ g₁ g₂,(∀ c∈S,g₁ c=g₂ c)->F₁ g₁=F₁ g₂) ->(∀ g₁ g₂,(∀ c∉S,g₁ c=g₂ c)->F₂ g₁=F₂ g₂) ->W1 p (fun g=>F₁ g*F₂ g)=W1 p F₁*W1 p F₂)
  (hncf:∀ (M:ℕ) {p:ℝ},0<=p->p<=1 ->WH (a:=M) (b:=M) p (fun g=>¬ Xt g)<=(M:ℝ)^3*p^2)
  (h21b:∀ {S:Finset ℕ} {r:ℕ},(∀ j∈S,j<r) ->∀ {P:Finset (ℕ×ℕ)} {q₁ q₂:ℕ×ℕ},q₁∈P->Vs q₁ q₂ ->2*r+1<=W8 S P q₁->W8 S P q₁+1<=W8 S P q₂)
  (h22:∀ {S:Finset ℕ} {r:ℕ} {s:Bool} {P P':Finset (ℕ×ℕ)} {e x:ℕ×ℕ},P \ WN e x P=P' \ WN e x P' ->W8 S P e=W8 S P' e/\WM P x=WM P' x /\
   (XQ S r s P e x↔XQ S r s P' e x))
  (h23:∀ {S:Finset ℕ} {r:ℕ},(∀ j∈S,j<r) ->∀ {s:Bool} {P:Finset (ℕ×ℕ)} {e x:ℕ×ℕ},e∈P->x∈P->Vs e x->XQ S r s P e x->WO s P e x ->WF (WY S (W8 S P e+(if s then 1 else 0)+1)) (Vj (WM P x+1)) P)
  (h24:∀ {S:Finset ℕ} {r:ℕ},(∀ j∈S,j<r) ->∀ {s:Bool} {P:Finset (ℕ×ℕ)},WC P->∀ {p0:ℕ} {e x e' x':ℕ×ℕ},e∈P->x∈P->Vs e x->e'∈P->x'∈P->Vs e' x' ->W8 S P e+(if s then 1 else 0)+1=p0 ->W8 S P e'+(if s then 1 else 0)+1=p0 ->XQ S r s P e x->WO s P e x ->XQ S r s P e' x'->WO s P e' x' ->WM P x=WM P x'->e=e'/\x=x')
  (h25:∀ {S:Finset ℕ} {r:ℕ},(∀ j∈S,j<r) ->∀ {P:Finset (ℕ×ℕ)},WC P->2*r+2<=Vm S P ->∃ z:ℕ->ℕ×ℕ,(∀ t,2*r+1<=t->t<=Vm S P ->z t∈P/\W8 S P (z t)=t/\WM P (z t)=Vm S P-t+1) /\
     (∀ t,2*r+1<=t->t<Vm S P ->Vs (z t) (z (t+1))/\WN (z t) (z (t+1)) P=∅ /\
       XQ S r false P (z t) (z (t+1)) /\
       XQ S r true P (z t) (z (t+1))))
  {T p:ℝ} {M K r:ℕ} {S:Finset ℕ}
  (hT:(10:ℝ)^10<=T)
  (hK_ge:10*_s T<=(K:ℝ)) (hK_le:(K:ℝ)<=11*_s T)
  (hS:∀ j∈S,j<r) (hrK:(2*(r+1+K):ℝ)<=T/1000)
  (hM1:(10:ℝ)^13*T^4<=(M:ℝ))
  (hM2:(2:ℝ)^(5*_al (_s T))*(10^12*((K+1:ℕ):ℝ)^2)<=(M:ℝ))
  (hM3:100*((K+1:ℕ):ℝ)*T^2<=(M:ℝ))
  (hp0:0<=p) (hp1:p<=1) (hMp:(M:ℝ)^2*p=T^2):
  WR*(K:ℝ)/4 <=∑ u:Fin K,W1 (a:=M) (b:=M) p
     (fun g=>if Xt g then (Ws S (r+1+u.1) (W2 g):ℝ) else 0):=by
 have z5:0<T:=by positivity
 have z6:(0:ℝ)<(M:ℝ):=_E (by positivity) hM1
 have h7:(20:ℝ)<=_s T:=by
  have h1:_f 20<=(10:ℝ)^10:=by
   calc
     _f 20=(_f 1)^20:=by rw[← _W];norm_num
     _ <= 3^20:=_ad (_L 1) (_p YD) 20
     _ <= (10:ℝ)^10:=by norm_num
  exact (_b1 z5).mpr (h1.trans hT)
 have k9:200<=K:=by
  have:(200:ℝ)<=(K:ℝ):=by linarith only[hK_ge,h7]
  exact_mod_cast this
 let m:=K/2;let B:ℝ:=400*((K+1:ℕ):ℝ)^2;let A0:ℝ:=4/10^9;let q6:=_bb (T/2);let h_q:=M/(2*q6)
 let q0:Vv M M->Prop:=fun g =>Xt g/\((W2 g).card:ℝ)<=100*T^2 /\
  (q6:ℝ)/400<(((_n q6).filter (fun s=>Vb M h_q s g)).card:ℝ) /\
  Vh M K p g/\¬ Xv M m p B A0 g
 have v4:(1/2:ℝ)<=WH (a:=M) (b:=M) p q0:=by
  have v9:WH (a:=M) (b:=M) p (fun g=>¬ Xt g)<=1/100:=by
   refine (hncf M hp0 hp1).trans ?_
   have heq:(M:ℝ)^3*p^2=T^4/(M:ℝ):=by
     have h1:((M:ℝ)^2*p)^2=T^4:=by rw[hMp];ring
     field_simp[_D z6];linarith only[h1,show (M:ℝ)^3*p^2*(M:ℝ)=((M:ℝ)^2*p)^2 by ring]
   rw[heq,_aj z6]
   linarith only[hM1,show (0:ℝ)<=T^4 by positivity]
  have w3:WH (a:=M) (b:=M) p (fun g=>100*T^2<((W2 g).card:ℝ))<=1/100:=ZY hgrid_split hp0 hp1 z5 hMp
  have w2:WH (a:=M) (b:=M) p
     (fun g=>(((_n q6).filter (fun s=>Vb M h_q s g)).card:ℝ)<=(q6:ℝ)/400)<=1/100:=by
   have j7:4*T<=(M:ℝ):=by
     have hT3:(1:ℝ)<=T^3:=by
       calc
         (1:ℝ)<=T:=by linarith only[hT]
         _ = T^1:=(pow_one T).symm
         _ <= T^3:=_bZ (by linarith only[hT]) (by norm_num)
     nlinarith only[hM1,hT,hT3]
   exact ZD hgrid_split hgrid_indep hT j7 hp0 hp1 hMp
  have v2:WH (a:=M) (b:=M) p (fun g=>¬ Vh M K p g)<=1/100:=ZE hgrid_split hgrid_indep hT hK_ge hM3 hp0 hp1 hMp
  have w1:WH (a:=M) (b:=M) p (Xv M m p B A0)<=1/100:=Zp hgrid_split hgrid_indep hT hK_ge hK_le hM2 hp0 hp1 hMp
  have v3:WH (a:=M) (b:=M) p (fun g=>¬ q0 g)<=5/100:=by
   let Ev:Fin 5->Vv M M->Prop:=fun j g =>match j.1 with
     | 0=>¬ Xt g
     | 1=>100*T^2<((W2 g).card:ℝ)
     | 2=>(((_n q6).filter (fun s=>Vb M h_q s g)).card:ℝ)<=(q6:ℝ)/400
     | 3=>¬ Vh M K p g
     | _=>Xv M m p B A0 g
   have j3:∀ g:Vv M M,¬ q0 g->∃ j∈(_b:Finset (Fin 5)),Ev j g:=by
     intro g hng;unfold q0 at hng
     by_cases h1:Xt g
     · by_cases h2:((W2 g).card:ℝ)<=100*T^2
       · by_cases h3:(q6:ℝ)/400<(((_n q6).filter (fun s=>Vb M h_q s g)).card:ℝ)
         · by_cases h4:Vh M K p g
           · refine ⟨4,_g _,?_⟩
             by_contra h5;exact hng ⟨h1,h2,h3,h4,h5⟩
           · exact ⟨3,_g _,h4⟩
         · exact ⟨2,_g _,le_of_not_gt h3⟩
       · exact ⟨1,_g _,lt_of_not_ge h2⟩
     · exact ⟨0,_g _,h1⟩
   calc
     WH (a:=M) (b:=M) p (fun g=>¬ q0 g)
       <= WH (a:=M) (b:=M) p (fun g=>∃ j∈(_b:Finset (Fin 5)),Ev j g):=Xg hp0 hp1 j3
     _ <= ∑ j∈(_b:Finset (Fin 5)),WH (a:=M) (b:=M) p (Ev j):=Zn hp0 hp1 _ _
     _ = WH p (Ev 0)+WH p (Ev 1)+WH p (Ev 2)+WH p (Ev 3)+WH p (Ev 4):=by
         simp only[Fin.sum_univ_five]
     _ <= 5/100:=by
         have h0:Ev 0=fun g=>¬ Xt g:=rfl
         have h1:Ev 1=fun g=>100*T^2<((W2 g).card:ℝ):=rfl
         have h2:Ev 2=fun g=>(((_n q6).filter (fun s=>Vb M h_q s g)).card:ℝ)<=(q6:ℝ)/400:=rfl
         have h3:Ev 3=fun g=>¬ Vh M K p g:=rfl
         have h4:Ev 4=Xv M m p B A0:=rfl;rw[h0,h1,h2,h3,h4];linarith only[v9,w3,w2,v2,w1]
  have hc:=Y9 (a:=M) (b:=M) p q0;linarith only[hc,v3]
 have j6:∀ g:Vv M M,q0 g ->(K:ℝ)/2<=∑ u:Fin K,(((WS M p).filter (fun pr =>Vc M S r (r+1+u.1) T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false)).card:ℝ):=by
  intro g ⟨hcf,hcard,hZ_gt,hG42,hNoThin⟩;let P:=W2 g
  have j2:2*(r+1+K)<=Vm S P:=by
   have k2:2*((_n q6).filter (fun s=>Vb M h_q s g)).card<=Vm S P:=ZI M q6 g S
   have v6:2*(((_n q6).filter (fun s=>Vb M h_q s g)).card:ℝ)<=(Vm S P:ℝ):=by
     exact_mod_cast k2
   have v5:T/2-1<=(q6:ℝ):=by
     have:=_aX (T/2);linarith only[this]
   have z1:((2*(r+1+K):ℕ):ℝ)<=(Vm S P:ℝ):=by
     have k0:((2*(r+1+K):ℕ):ℝ)=2*((r:ℝ)+1+(K:ℝ)):=by push_cast;ring
     linarith only[k0,hrK,v5,hZ_gt,v6,hT]
   exact_mod_cast z1
  rcases h25 hS hcf (P:=P) (by omega) with ⟨z,hz_prop,hz_step⟩
  have q4:∀ t₁ t₂,2*r+1<=t₁->t₁<t₂->t₂<=Vm S P->Vs (z t₁) (z t₂):=by
   intro t₁ t₂ h1 hlt h2
   suffices h:∀ d,t₁+d+1<=Vm S P->Vs (z t₁) (z (t₁+d+1)) by
     have:=h (t₂-t₁-1) (by omega)
     rwa[show t₁+(t₂-t₁-1)+1=t₂ by omega] at this
   intro d;induction d with
   | zero=>intro hd;exact (hz_step t₁ h1 (by omega)).1
   | succ d ihd =>
     intro hd
     exact ⟨_H (ihd (by omega)).1 (hz_step (t₁+d+1) (by omega) (by omega)).1.1,_H (ihd (by omega)).2 (hz_step (t₁+d+1) (by omega) (by omega)).1.2⟩
  have z9:∀ t,2*r+1<=t->t<=Vm S P ->∃ c:Fin M×Fin M,g c=true/\(c.1.1,c.2.1)=z t:=by
   intro t h1 h2;rcases _d.mp (hz_prop t h1 h2).1 with ⟨c,hc,heq⟩;exact ⟨c,(_a.mp hc).2,heq⟩
  let cOf:∀ t,2*r+1<=t->t<=Vm S P->Fin M×Fin M:=fun t h1 h2=>_bd (z9 t h1 h2)
  have z4:∀ t (h1:2*r+1<=t) (h2:t<=Vm S P),g (cOf t h1 h2)=true/\((cOf t h1 h2).1.1,(cOf t h1 h2).2.1)=z t:=fun t h1 h2=>_aH (z9 t h1 h2)
  let ec:Fin K->Fin M×Fin M:=fun u=>cOf (2*(r+1+u.1)-1) (by omega) (by have:=u.isLt;omega)
  let xc:Fin K->Fin M×Fin M:=fun u=>cOf (2*(r+1+u.1)) (by omega) (by have:=u.isLt;omega)
  have q2:∀ u:Fin K,g (ec u)=true/\((ec u).1.1,(ec u).2.1)=z (2*(r+1+u.1)-1):=fun u=>z4 _ (by omega) (by have:=u.isLt;omega)
  have q1:∀ u:Fin K,g (xc u)=true/\((xc u).1.1,(xc u).2.1)=z (2*(r+1+u.1)):=fun u=>z4 _ (by omega) (by have:=u.isLt;omega)
  let cA:=ec ⟨0,by omega⟩
  let cB:=xc ⟨K-1,by omega⟩
  have w8:((cB.1.1-cA.1.1:ℕ):ℝ)*((cB.2.1-cA.2.1:ℕ):ℝ)*p<=B:=by
   have q8:(cA.1.1,cA.2.1)=z (2*r+1):=by
     simpa[cA,show 2*(r+1+0)-1=2*r+1 by omega] using (q2 ⟨0,by omega⟩).2
   have q7:(cB.1.1,cB.2.1)=z (2*r+2*K):=by
     simpa[cB,show 2*(r+1+(K-1))=2*r+2*K by omega] using (q1 ⟨K-1,by omega⟩).2
   have w7:Vs (z (2*r+1)) (z (2*r+2*K)):=q4 _ _ _X (by omega) (by omega)
   have j8:VA (WN (cA.1.1,cA.2.1) (cB.1.1,cB.2.1) P)<=2*K+2:=by
     rw[q8,q7]
     have hle:=Z9 h21b hS (P:=P) (z:=z) (a:=2*r+1) (b:=2*r+2*K)
       _X (by omega) (hz_prop _ _X (by omega)).1 (hz_prop _ _X (by omega)).2.1
       (hz_prop _ (by omega) (by omega)).2.1
     omega
   have hcx:cA.1.1<cB.1.1:=by
     have:=_J _P q8;have:=_J _P q7;have:=w7.1;omega
   have hcy:cA.2.1<cB.2.1:=by
     have:=_J _ar q8;have:=_J _ar q7;have:=w7.2;omega
   exact hG42 cA cB hcx hcy j8
  let w9:Finset (Fin K):=_b.filter (fun u:Fin K =>(((xc u).1.1-(ec u).1.1:ℕ):ℝ)*(((xc u).2.1-(ec u).2.1:ℕ):ℝ)*p<=A0)
  have w6:w9.card < m:=by
   by_contra hge;push Not at hge
   apply hNoThin;let eT:=w9.orderIsoOfFin rfl
   let uCh:Fin m->Fin M×Fin M:=fun j=>ec (eT ⟨j.1,_E j.isLt hge⟩).1
   let vCh:Fin m->Fin M×Fin M:=fun j=>xc (eT ⟨j.1,_E j.isLt hge⟩).1
   refine ⟨uCh,vCh,fun j=>⟨(q2 _).1,(q1 _).1⟩,fun j=>?_,fun j hj=>?_,fun hm=>?_,fun j=>?_⟩
   · have q5:=(hz_step (2*(r+1+(eT ⟨j.1,_E j.isLt hge⟩).1.1)-1) (by omega)
       (by have:=(eT ⟨j.1,_E j.isLt hge⟩).1.isLt;omega)).1
     rw[show 2*(r+1+(eT ⟨j.1,_E j.isLt hge⟩).1.1)-1+1 =2*(r+1+(eT ⟨j.1,_E j.isLt hge⟩).1.1) by omega] at q5
     have he1:=(q2 (eT ⟨j.1,_E j.isLt hge⟩).1).2;have hx1:=(q1 (eT ⟨j.1,_E j.isLt hge⟩).1).2;dsimp only[uCh,vCh]
     exact ⟨by have:=_J _P he1;have:=_J _P hx1;have:=q5.1;omega,by have:=_J _ar he1;have:=_J _ar hx1;have:=q5.2;omega⟩
   · have j9:(eT ⟨j,_E (by omega) hge⟩).1.1<(eT ⟨j+1,_E hj hge⟩).1.1:=_z.mp (eT.strictMono (_z.mpr (by dsimp only;omega)))
     have q5:=q4 (2*(r+1+(eT ⟨j,_E (by omega) hge⟩).1.1))
       (2*(r+1+(eT ⟨j+1,_E hj hge⟩).1.1)-1)
       (by omega) (by omega) (by have:=(eT ⟨j+1,_E hj hge⟩).1.isLt;omega)
     have hv1:=(q1 (eT ⟨j,_E (by omega) hge⟩).1).2
     have hu2:=(q2 (eT ⟨j+1,_E hj hge⟩).1).2;dsimp only[uCh,vCh]
     exact ⟨by have:=_J _P hv1;have:=_J _P hu2;have:=q5.1;omega,by have:=_J _ar hv1;have:=_J _ar hu2;have:=q5.2;omega⟩
   · have k5:(vCh ⟨m-1,by omega⟩).1.1-(uCh ⟨0,hm⟩).1.1<=cB.1.1-cA.1.1:=by
       have h1:cA.1.1<=(uCh ⟨0,hm⟩).1.1:=by
         have q8:=(q2 ⟨0,by omega⟩).2
         have z0:=(q2 (eT ⟨0,_E hm hge⟩).1).2
         by_cases hz0:(eT ⟨0,_E hm hge⟩).1.1=0
         · rw[hz0] at z0
           have:=_J _P q8;have:=_J _P z0;dsimp only[cA,uCh] at *;omega
         · have hlt:=q4 (2*(r+1+0)-1)
             (2*(r+1+(eT ⟨0,_E hm hge⟩).1.1)-1) (by omega) (by omega)
             (by have:=(eT ⟨0,_E hm hge⟩).1.isLt;omega)
           have:=_J _P q8;have:=_J _P z0;have:=hlt.1;dsimp only[cA,uCh] at *;omega
       have h2:(vCh ⟨m-1,by omega⟩).1.1<=cB.1.1:=by
         have q7:=(q1 ⟨K-1,by omega⟩).2
         have q9:=(q1 (eT ⟨m-1,_E (by omega) hge⟩).1).2
         by_cases hzk:(eT ⟨m-1,_E (by omega) hge⟩).1.1=K-1
         · rw[hzk] at q9
           have:=_J _P q7;have:=_J _P q9;dsimp only[cB,vCh] at *;omega
         · have hlt:=q4 (2*(r+1+(eT ⟨m-1,_E (by omega) hge⟩).1.1))
             (2*(r+1+(K-1))) (by omega) (by have:=(eT ⟨m-1,_E (by omega) hge⟩).1.isLt;omega) (by omega)
           have:=_J _P q7;have:=_J _P q9;have:=hlt.1;dsimp only[cB,vCh] at *;omega
       omega
     have k4:(vCh ⟨m-1,by omega⟩).2.1-(uCh ⟨0,hm⟩).2.1<=cB.2.1-cA.2.1:=by
       have h1:cA.2.1<=(uCh ⟨0,hm⟩).2.1:=by
         have q8:=(q2 ⟨0,by omega⟩).2
         have z0:=(q2 (eT ⟨0,_E hm hge⟩).1).2
         by_cases hz0:(eT ⟨0,_E hm hge⟩).1.1=0
         · rw[hz0] at z0
           have:=_J _ar q8;have:=_J _ar z0;dsimp only[cA,uCh] at *;omega
         · have hlt:=q4 (2*(r+1+0)-1)
             (2*(r+1+(eT ⟨0,_E hm hge⟩).1.1)-1) (by omega) (by omega)
             (by have:=(eT ⟨0,_E hm hge⟩).1.isLt;omega)
           have:=_J _ar q8;have:=_J _ar z0;have:=hlt.2;dsimp only[cA,uCh] at *;omega
       have h2:(vCh ⟨m-1,by omega⟩).2.1<=cB.2.1:=by
         have q7:=(q1 ⟨K-1,by omega⟩).2
         have q9:=(q1 (eT ⟨m-1,_E (by omega) hge⟩).1).2
         by_cases hzk:(eT ⟨m-1,_E (by omega) hge⟩).1.1=K-1
         · rw[hzk] at q9
           have:=_J _ar q7;have:=_J _ar q9;dsimp only[cB,vCh] at *;omega
         · have hlt:=q4 (2*(r+1+(eT ⟨m-1,_E (by omega) hge⟩).1.1))
             (2*(r+1+(K-1))) (by omega) (by have:=(eT ⟨m-1,_E (by omega) hge⟩).1.isLt;omega) (by omega)
           have:=_J _ar q7;have:=_J _ar q9;have:=hlt.2;dsimp only[cB,vCh] at *;omega
       omega
     have hxR:(((vCh ⟨m-1,by omega⟩).1.1-(uCh ⟨0,hm⟩).1.1:ℕ):ℝ)<=((cB.1.1-cA.1.1:ℕ):ℝ):=by
       exact_mod_cast k5
     have hyR:(((vCh ⟨m-1,by omega⟩).2.1-(uCh ⟨0,hm⟩).2.1:ℕ):ℝ)<=((cB.2.1-cA.2.1:ℕ):ℝ):=by
       exact_mod_cast k4
     exact (_w (_aN hxR hyR (_B _) (_B _)) hp0).trans w8
   · exact (_a.mp (eT ⟨j.1,_E j.isLt hge⟩).2).2
  let q3:Finset (Fin K):=_b.filter (fun u:Fin K =>A0<(((xc u).1.1-(ec u).1.1:ℕ):ℝ)*(((xc u).2.1-(ec u).2.1:ℕ):ℝ)*p)
  have z2:(K:ℝ)/2<=(q3.card:ℝ):=by
   have k6:=Finset.card_filter_add_card_filter_not (s:=(_b:Finset (Fin K)))
     (p:=fun u:Fin K=>(((xc u).1.1-(ec u).1.1:ℕ):ℝ)*(((xc u).2.1-(ec u).2.1:ℕ):ℝ)*p<=A0)
   have k3:q3=_b.filter (fun u:Fin K =>¬ (((xc u).1.1-(ec u).1.1:ℕ):ℝ)*(((xc u).2.1-(ec u).2.1:ℕ):ℝ)*p<=A0):=by
     ext u;simp[q3,_b9]
   rw[← k3,_8,_7] at k6;change w9.card+q3.card=K at k6
   have w4:K<=2*q3.card:=by dsimp only[m] at w6;omega
   have z1:(K:ℝ)<=2*(q3.card:ℝ):=by exact_mod_cast w4
   linarith only[z1]
  have j5:∀ u∈q3,(1:ℝ)<=(((WS M p).filter (fun pr =>Vc M S r (r+1+u.1) T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false)).card:ℝ):=by
   intro u hu;have w0:A0<(((xc u).1.1-(ec u).1.1:ℕ):ℝ)*(((xc u).2.1-(ec u).2.1:ℕ):ℝ)*p:=(_a.mp hu).2
   have q5:=hz_step (2*(r+1+u.1)-1) (by omega) (by have:=u.isLt;omega)
   rw[show 2*(r+1+u.1)-1+1=2*(r+1+u.1) by omega] at q5
   have v8:=(q2 u).2;have v7:=(q1 u).2
   have j1:2<=(xc u).1.1-(ec u).1.1:=by
     have h8:(((xc u).2.1-(ec u).2.1:ℕ):ℝ)<=(M:ℝ):=by
       exact_mod_cast _ak (_bM _ _) (_p (xc u).2.isLt)
     have h1:A0<(((xc u).1.1-(ec u).1.1:ℕ):ℝ)*(M:ℝ)*p:=_E w0 (_w (_h h8 (_B _)) hp0);have z7:=mul_lt_mul_of_pos_right h1 z6
     have heq:(((xc u).1.1-(ec u).1.1:ℕ):ℝ)*(M:ℝ)*p*(M:ℝ) =(((xc u).1.1-(ec u).1.1:ℕ):ℝ)*((M:ℝ)^2*p):=by ring
     rw[heq,hMp] at z7
     have h2:A0*((10:ℝ)^13*T^4)<(((xc u).1.1-(ec u).1.1:ℕ):ℝ)*T^2:=_bA (_h hM1 (by dsimp only[A0];positivity)) z7
     have h3:(2:ℝ)<(((xc u).1.1-(ec u).1.1:ℕ):ℝ):=by
       have hT2:0<T^2:=_aE z5
       have k1:(1:ℝ)<=T^2:=by nlinarith only[hT]
       have h4:(40000:ℝ)*T^2*T^2=A0*((10:ℝ)^13*T^4):=by dsimp only[A0];ring
       nlinarith only[h2,h4,hT2,k1]
     exact_mod_cast _p h3
   have j0:2<=(xc u).2.1-(ec u).2.1:=by
     have h9:(((xc u).1.1-(ec u).1.1:ℕ):ℝ)<=(M:ℝ):=by
       exact_mod_cast _ak (_bM _ _) (_p (xc u).1.isLt)
     have h1:A0<(M:ℝ)*(((xc u).2.1-(ec u).2.1:ℕ):ℝ)*p:=_E w0 (_w (_w h9 (_B _)) hp0);have z7:=mul_lt_mul_of_pos_right h1 z6
     have heq:(M:ℝ)*(((xc u).2.1-(ec u).2.1:ℕ):ℝ)*p*(M:ℝ) =(((xc u).2.1-(ec u).2.1:ℕ):ℝ)*((M:ℝ)^2*p):=by ring
     rw[heq,hMp] at z7
     have h2:A0*((10:ℝ)^13*T^4)<(((xc u).2.1-(ec u).2.1:ℕ):ℝ)*T^2:=_bA (_h hM1 (by dsimp only[A0];positivity)) z7
     have h3:(2:ℝ)<(((xc u).2.1-(ec u).2.1:ℕ):ℝ):=by
       have hT2:0<T^2:=_aE z5
       have k1:(1:ℝ)<=T^2:=by nlinarith only[hT]
       have h4:(40000:ℝ)*T^2*T^2=A0*((10:ℝ)^13*T^4):=by dsimp only[A0];ring
       nlinarith only[h2,h4,hT2,k1]
     exact_mod_cast _p h3
   have w5:(ec u,xc u)∈WS M p:=by
     refine _a.mpr ⟨_g _,by dsimp only;omega,by dsimp only;omega,?_⟩
     have v1:(((xc u).1.1-(ec u).1.1:ℕ):ℝ)/2<=(((xc u).1.1-(ec u).1.1-1:ℕ):ℝ):=by
       have w4:(xc u).1.1-(ec u).1.1<=2*((xc u).1.1-(ec u).1.1-1):=by omega
       have z1:(((xc u).1.1-(ec u).1.1:ℕ):ℝ)<=2*(((xc u).1.1-(ec u).1.1-1:ℕ):ℝ):=by
         exact_mod_cast w4
       linarith only[z1]
     have v0:(((xc u).2.1-(ec u).2.1:ℕ):ℝ)/2<=(((xc u).2.1-(ec u).2.1-1:ℕ):ℝ):=by
       have w4:(xc u).2.1-(ec u).2.1<=2*((xc u).2.1-(ec u).2.1-1):=by omega
       have z1:(((xc u).2.1-(ec u).2.1:ℕ):ℝ)<=2*(((xc u).2.1-(ec u).2.1-1:ℕ):ℝ):=by
         exact_mod_cast w4
       linarith only[z1]
     have z7:=_w (_aN v1 v0 (by positivity) (_B _)) hp0
     have heq:(((xc u).1.1-(ec u).1.1:ℕ):ℝ)/2*((((xc u).2.1-(ec u).2.1:ℕ):ℝ)/2)*p =((((xc u).1.1-(ec u).1.1:ℕ):ℝ)*(((xc u).2.1-(ec u).2.1:ℕ):ℝ)*p)/4:=by ring
     rw[heq] at z7
     have hA1:WQ=A0/4:=by unfold WQ;dsimp only[A0];ring
     dsimp only
     exact (show WQ<=(((xc u).1.1-(ec u).1.1:ℕ):ℝ)*(((xc u).2.1-(ec u).2.1:ℕ):ℝ)*p/4 by
       rw[hA1];exact _3 (_p w0) (by norm_num)).trans z7
   have z3:WN ((ec u).1.1,(ec u).2.1) ((xc u).1.1,(xc u).2.1) P=∅:=by
     rw[v8,v7];exact q5.2.1
   have z8:∀ c∈Xw M (ec u) (xc u),g c=false:=by
     intro c hc
     cases hgc:g c
     · rfl
     · exfalso
       have hb:=(_a.mp hc).2;have k7:(c.1.1,c.2.1)∈WN ((ec u).1.1,(ec u).2.1) ((xc u).1.1,(xc u).2.1) P:=_a.mpr ⟨_d.mpr ⟨c,_a.mpr ⟨_g _,hgc⟩,rfl⟩,⟨hb.1,hb.2.2.1⟩,⟨hb.2.1,hb.2.2.2⟩⟩;rw[z3] at k7;simp at k7
   have k8:Vc M S r (r+1+u.1) T (ec u) (xc u) g:=by
     unfold Vc;dsimp only
     change g (ec u)=true/\g (xc u)=true/\WC (P \ WN ((ec u).1.1,(ec u).2.1) ((xc u).1.1,(xc u).2.1) P) /\
       (((P \ WN ((ec u).1.1,(ec u).2.1) ((xc u).1.1,(xc u).2.1) P).card:ℝ)<=100*T^2) /\
       W8 S (P \ WN ((ec u).1.1,(ec u).2.1) ((xc u).1.1,(xc u).2.1) P) ((ec u).1.1,(ec u).2.1)=2*(r+1+u.1)-1 /\
       XQ S r false (P \ WN ((ec u).1.1,(ec u).2.1) ((xc u).1.1,(xc u).2.1) P) ((ec u).1.1,(ec u).2.1) ((xc u).1.1,(xc u).2.1)
     rw[z3,_bK,v8,v7]
     exact ⟨(q2 u).1,(q1 u).1,hcf,hcard,(hz_prop _ (by omega) (by have:=u.isLt;omega)).2.1,q5.2.2.1⟩
   have h6:(ec u,xc u)∈(WS M p).filter (fun pr =>Vc M S r (r+1+u.1) T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false):=_a.mpr ⟨w5,k8,z8⟩
   have j4:1<=((WS M p).filter (fun pr =>Vc M S r (r+1+u.1) T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false)).card:=Finset.card_pos.mpr ⟨_,h6⟩
   exact_mod_cast j4
  calc
   (K:ℝ)/2<=(q3.card:ℝ):=z2
   _ = ∑ _u∈q3,(1:ℝ):=by rw[_T,_ai,_aW]
   _ <= ∑ u∈q3,(((WS M p).filter (fun pr =>Vc M S r (r+1+u.1) T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false)).card:ℝ):=_y j5
   _ <= ∑ u:Fin K,(((WS M p).filter (fun pr =>Vc M S r (r+1+u.1) T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false)).card:ℝ):=_S (_a3 _) fun _ _ _=>_B _
 calc
  WR*(K:ℝ)/4
   = WR*(((K:ℝ)/2)*(1/2)):=by ring
  _ <= WR*(((K:ℝ)/2)*WH (a:=M) (b:=M) p q0):=_h (_h v4 (by positivity)) (_p XN)
  _ = WR*W1 (a:=M) (b:=M) p (fun g=>if q0 g then (K:ℝ)/2 else 0):=by
     congr 1;unfold WH W1;rw[_x]
     refine _l rfl fun g _=>by by_cases h:q0 g <;> (simp only[h,↓reduceIte];ring)
  _ <= WR*W1 (a:=M) (b:=M) p (fun g=>∑ u:Fin K,(((WS M p).filter (fun pr =>Vc M S r (r+1+u.1) T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false)).card:ℝ)):=by
     refine _h (XC hp0 hp1 fun g=>?_) (_p XN)
     by_cases hg:q0 g
     · rw[_U hg];exact j6 g hg
     · rw[_ac hg];exact _F fun _ _=>_B _
  _ = ∑ u:Fin K,WR*W1 (a:=M) (b:=M) p (fun g =>(((WS M p).filter (fun pr =>Vc M S r (r+1+u.1) T pr.1 pr.2 g/\∀ c∈Xw M pr.1 pr.2,g c=false)).card:ℝ)):=by
     rw[Z1,_x]
  _ <= ∑ u:Fin K,W1 (a:=M) (b:=M) p
       (fun g=>if Xt g then (Ws S (r+1+u.1) (W2 g):ℝ) else 0):=
     _y fun u _ =>ZZ hgrid_split h22 h23 h24 hS (by omega) hT hM1 hp0 hp1 hMp
lemma Xq {J K:ℕ} (k:Fin J) (F:(Fin J->Fin K)->ℝ):
  ∑ v:Fin J->Fin K,∑ u:Fin K,F (_aC v k u) =
  (K:ℝ)*∑ v:Fin J->Fin K,F v:=by
 let sw:(Fin J->Fin K)×Fin K->(Fin J->Fin K)×Fin K:=fun p=>(_aC p.1 k p.2,p.1 k)
 have q1:_Z sw:=fun ⟨v,u⟩=>by
  dsimp only[sw]
  refine _ax ?_ (by simp)
  ext j
  by_cases hj:j=k
  · subst hj;simp
  · simp[hj]
 let e:((Fin J->Fin K)×Fin K) ≃ ((Fin J->Fin K)×Fin K):=q1.toPerm sw
 have q0:∑ p:(Fin J->Fin K)×Fin K,F (_aC p.1 k p.2) =∑ p:(Fin J->Fin K)×Fin K,F p.1:=by
  rw[← e.sum_comp]
  refine _l rfl fun ⟨v,u⟩ _=>?_
  change F (_aC (_aC v k u) k (v k))=F v;congr 1;ext j
  by_cases hj:j=k
  · subst hj;simp
  · simp[hj]
 rw[← _cc,q0,_a1];simp only[_T,_8,_7,_ai,← _x]
theorem WW
  (hgrid_split:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F:Vv a b->ℝ),W1 p F =∑ g_out:{c:Fin a×Fin b // c∉S}->Bool,(∏ c,if g_out c then p else 1-p) *∑ g_in:{c:Fin a×Fin b // c∈S}->Bool,(∏ c,if g_in c then p else 1-p) *F (fun c=>if h:c∈S then g_in ⟨c,h⟩ else g_out ⟨c,h⟩))
  (hgrid_indep:∀ {a b:ℕ} (S:Finset (Fin a×Fin b)) (p:ℝ) (F₁ F₂:Vv a b->ℝ),(∀ g₁ g₂,(∀ c∈S,g₁ c=g₂ c)->F₁ g₁=F₁ g₂) ->(∀ g₁ g₂,(∀ c∉S,g₁ c=g₂ c)->F₂ g₁=F₂ g₂) ->W1 p (fun g=>F₁ g*F₂ g)=W1 p F₁*W1 p F₂)
  (hncf:∀ (M:ℕ) {p:ℝ},0<=p->p<=1 ->WH (a:=M) (b:=M) p (fun g=>¬ Xt g)<=(M:ℝ)^3*p^2)
  (htend:∀ {M:ℕ->ℕ} {p:ℕ->ℝ} {lam:ℝ},0<=lam ->Tendsto (fun n=>(M n:ℝ)) atTop atTop ->(∀ᶠ n in atTop,0<=p n)->(∀ᶠ n in atTop,p n<1) ->Tendsto (fun n=>(M n:ℝ)^2*p n) atTop (𝓝 lam) ->∀ (Φ:Finset (ℕ×ℕ)->ℝ),WG Φ ->∀ {C:ℝ},0<=C->(∀ P,|Φ P|<=C*((P.card:ℝ)+1)) ->Tendsto (fun n=>W1 (a:=M n) (b:=M n) (p n)
      (fun g=>if Xt g then Φ (W2 g) else 0))
     atTop (𝓝 (W3 lam (fun n=>(∑ σ:_e (Fin n),Φ (WX σ))/(_o n:ℝ)))))
  (hstage_tel:∀ (n:ℕ) (S:Finset ℕ),2*Vw n<=Vp n /\
    (1/3:ℝ)*∑ i∈S,(∑ σ:_e (Fin n),((_n (n+1)).filter (fun b =>WF (WY (S.filter (· < i)) (2*i)) (Vj b) (WX σ))).card:ℝ) /(_o n:ℝ) <=Vp n-2*Vw n)
  (h21b:∀ {S:Finset ℕ} {r:ℕ},(∀ j∈S,j<r) ->∀ {P:Finset (ℕ×ℕ)} {q₁ q₂:ℕ×ℕ},q₁∈P->Vs q₁ q₂ ->2*r+1<=W8 S P q₁->W8 S P q₁+1<=W8 S P q₂)
  (h22:∀ {S:Finset ℕ} {r:ℕ} {s:Bool} {P P':Finset (ℕ×ℕ)} {e x:ℕ×ℕ},P \ WN e x P=P' \ WN e x P' ->W8 S P e=W8 S P' e/\WM P x=WM P' x /\
    (XQ S r s P e x↔XQ S r s P' e x))
  (h23:∀ {S:Finset ℕ} {r:ℕ},(∀ j∈S,j<r) ->∀ {s:Bool} {P:Finset (ℕ×ℕ)} {e x:ℕ×ℕ},e∈P->x∈P->Vs e x->XQ S r s P e x->WO s P e x ->WF (WY S (W8 S P e+(if s then 1 else 0)+1)) (Vj (WM P x+1)) P)
  (h24:∀ {S:Finset ℕ} {r:ℕ},(∀ j∈S,j<r) ->∀ {s:Bool} {P:Finset (ℕ×ℕ)},WC P->∀ {p0:ℕ} {e x e' x':ℕ×ℕ},e∈P->x∈P->Vs e x->e'∈P->x'∈P->Vs e' x' ->W8 S P e+(if s then 1 else 0)+1=p0 ->W8 S P e'+(if s then 1 else 0)+1=p0 ->XQ S r s P e x->WO s P e x ->XQ S r s P e' x'->WO s P e' x' ->WM P x=WM P x'->e=e'/\x=x')
  (h25:∀ {S:Finset ℕ} {r:ℕ},(∀ j∈S,j<r) ->∀ {P:Finset (ℕ×ℕ)},WC P->2*r+2<=Vm S P ->∃ z:ℕ->ℕ×ℕ,(∀ t,2*r+1<=t->t<=Vm S P ->z t∈P/\W8 S P (z t)=t/\WM P (z t)=Vm S P-t+1) /\
     (∀ t,2*r+1<=t->t<Vm S P ->Vs (z t) (z (t+1))/\WN (z t) (z (t+1)) P=∅ /\
      XQ S r false P (z t) (z (t+1)) /\
      XQ S r true P (z t) (z (t+1)))):
  ∃ (cB TB:ℝ),0<cB/\2<=TB/\∀ T:ℝ,TB<=T ->2*Vy T<=Vx T-cB*T/_s T:=by
 refine ⟨WR/1152000,(10:ℝ)^10,_b8 XN (by norm_num),by norm_num,?_⟩
 intro T hT
 have q5:0<T:=by positivity
 have z1:(20:ℝ)<=_s T:=by
  have h1:_f 20<=(10:ℝ)^10:=by
    calc
     _f 20=(_f 1)^20:=by rw[← _W];norm_num
     _ <= 3^20:=_ad (_L 1) (_p YD) 20
     _ <= (10:ℝ)^10:=by norm_num
  exact (_b1 q5).mpr (h1.trans hT)
 have q8:0<_s T:=by linarith only[z1]
 have w6:_s T<=T/10^6:=by
  have h1:=_bq (_p q8) 4;simp only[Finset.sum_range_succ,Finset.sum_range_zero,_o,pow_zero,pow_one,_bJ,div_one,_b4] at h1;rw[_bt q5] at h1
  have k6:(_s T)^3<=6*T:=by
    have h2:(0:ℝ)<=(_s T)^2/((2:ℕ):ℝ):=by positivity
    have h3:(_o 3:ℝ)=6:=by norm_num
    have h4:(_s T)^3/6<=T:=by
     have j0:0<=(1:ℝ)+_s T:=by linarith only[q8]
     have k9:0<=(_s T)^2/(2:ℝ):=by positivity
     norm_num at h1;linarith only[h1,j0,k9]
    linarith only[h4]
  by_contra hgt;push Not at hgt
  have hc2:(T/10^6)^3<(_s T)^3:=_bL hgt (by positivity) (by norm_num)
  have hT2:(10:ℝ)^20<=T^2:=by nlinarith only[hT]
  have hT3:(10:ℝ)^20*T<=T^3:=by
    have:=_w hT2 (_p q5)
    linarith only[this,show T^2*T=T^3 by ring]
  have v1:(T/10^6)^3=T^3/10^18:=by ring
  rw[v1] at hc2;linarith only[k6,hc2,hT3,q5]
 let K:=_al (10*_s T);have h0:10*_s T<=(K:ℝ):=_aY _
 have k7:(K:ℝ)<10*_s T+1:=_bl (by positivity)
 have v9:(K:ℝ)<=11*_s T:=by linarith only[k7,z1]
 have k2:0<K:=_G.mp (_E (by positivity) h0)
 have w3:(0:ℝ)<(K:ℝ):=_G.mpr k2
 have v2:((K+2:ℕ):ℝ)<=12*_s T:=by push_cast;linarith only[v9,z1]
 let J:=_bb (T/(4000*((K+2:ℕ):ℝ)))
 have z7:T/(96000*_s T)<=(J:ℝ):=by
  have z2:(20:ℝ)<=T/(4000*((K+2:ℕ):ℝ)):=by
    rw[_aq (by positivity)]
    have h1:20*(4000*((K+2:ℕ):ℝ))<=960000*_s T:=by linarith only[v2]
    linarith only[h1,w6]
  have hfl:=_aX (T/(4000*((K+2:ℕ):ℝ)))
  have k5:T/(4000*((K+2:ℕ):ℝ))/2<=(J:ℝ):=by
    dsimp only[J];linarith only[hfl,z2]
  have j3:T/(96000*_s T)<=T/(4000*((K+2:ℕ):ℝ))/2:=by
    rw[div_div]
    exact _bf (_p q5) (by positivity) (by linarith only[v2])
  exact j3.trans k5
 have z6:(J:ℝ)<=T/(4000*((K+2:ℕ):ℝ)):=_bv (by positivity)
 let q2:Finset ℕ->ℕ->ℕ->ℝ:=fun S' i n =>(∑ σ:_e (Fin n),(Ws S' i (WX σ):ℝ))/(_o n:ℝ)
 have w5:∀ (r:ℕ) (S':Finset ℕ),(∀ j∈S',j<r)->(2*(r+1+K):ℝ)<=T/1000 ->WR*(K:ℝ)/4<=∑ u:Fin K,W3 (T^2) (q2 S' (r+1+u.1)):=by
  intro r S' hS' hrK;let M0:ℕ:=_al ((10:ℝ)^13*T^4) +_al ((2:ℝ)^(5*_al (_s T))*(10^12*((K+1:ℕ):ℝ)^2)) +_al (100*((K+1:ℕ):ℝ)*T^2)+_al T+2
  let q0:ℕ->ℕ:=fun n=>n+M0
  let q6:ℕ->ℝ:=fun n=>T^2/(q0 n:ℝ)^2
  have w2:∀ n,T+1<=(q0 n:ℝ):=fun n=>by
    have h1:T<=(_al T:ℝ):=_aY T
    have h2:_al T+2<=q0 n:=by dsimp only[q0,M0];omega
    have h3:((_al T+2:ℕ):ℝ)<=(q0 n:ℝ):=by exact_mod_cast h2
    push_cast at h3;linarith only[h1,h3]
  have k1:Tendsto (fun n=>(q0 n:ℝ)) atTop atTop:=by
    have:(fun n:ℕ=>(q0 n:ℝ))=fun n:ℕ=>(n:ℝ)+(M0:ℝ):=by ext n;simp[q0]
    rw[this];exact (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add tendsto_const_nhds
  have w0:∀ n,0<=q6 n:=fun n=>by dsimp only[q6];positivity
  have z9:∀ n,q6 n<1:=fun n=>by
    dsimp only[q6]
    have v8:T<(q0 n:ℝ):=by linarith only[w2 n]
    have z5:0<(q0 n:ℝ):=_H q5 v8;rw[div_lt_one (_aE z5)]
    exact _bL v8 (_p q5) (by norm_num)
  have w1:∀ n,(q0 n:ℝ)^2*q6 n=T^2:=fun n=>by
    have z5:0<(q0 n:ℝ):=_E (by linarith only[q5]) (w2 n)
    dsimp only[q6];field_simp[_D z5]
  have v3:∀ u:Fin K,Tendsto (fun n =>W1 (a:=q0 n) (b:=q0 n) (q6 n)
      (fun g=>if Xt g then (Ws S' (r+1+u.1) (W2 g):ℝ) else 0))
     atTop (𝓝 (W3 (T^2) (q2 S' (r+1+u.1)))):=fun u=>by
    exact htend (_as T) k1 (Eventually.of_forall w0) (Eventually.of_forall z9)
     (by simp_rw[w1];exact tendsto_const_nhds)
     (fun P=>(Ws S' (r+1+u.1) P:ℝ)) (Z8 S' (r+1+u.1))
     (C:=1) _aI (fun P=>by
      rw[_at (_B _),_aV]
      have hle:Ws S' (r+1+u.1) P<=P.card+1:=by
       unfold Ws
       exact (_aP _ _).trans (by rw[_ab])
      exact_mod_cast hle)
  have w4:Tendsto (fun n=>∑ u:Fin K,W1 (a:=q0 n) (b:=q0 n) (q6 n)
      (fun g=>if Xt g then (Ws S' (r+1+u.1) (W2 g):ℝ) else 0))
     atTop (𝓝 (∑ u:Fin K,W3 (T^2) (q2 S' (r+1+u.1)))):=
    tendsto_finsetSum _b fun u _=>v3 u
  refine ge_of_tendsto' w4 fun n=>?_
  have hM1:(10:ℝ)^13*T^4<=(q0 n:ℝ):=by
    have h1:=_aY ((10:ℝ)^13*T^4)
    have h2:_al ((10:ℝ)^13*T^4)<=q0 n:=by dsimp only[q0,M0];omega
    exact h1.trans (by exact_mod_cast h2)
  have hM2:(2:ℝ)^(5*_al (_s T))*(10^12*((K+1:ℕ):ℝ)^2)<=(q0 n:ℝ):=by
    have h1:=_aY ((2:ℝ)^(5*_al (_s T))*(10^12*((K+1:ℕ):ℝ)^2))
    have h2:_al ((2:ℝ)^(5*_al (_s T))*(10^12*((K+1:ℕ):ℝ)^2))<=q0 n:=by
     dsimp only[q0,M0];omega
    exact h1.trans (by exact_mod_cast h2)
  have hM3:100*((K+1:ℕ):ℝ)*T^2<=(q0 n:ℝ):=by
    have h1:=_aY (100*((K+1:ℕ):ℝ)*T^2)
    have h2:_al (100*((K+1:ℕ):ℝ)*T^2)<=q0 n:=by dsimp only[q0,M0];omega
    exact h1.trans (by exact_mod_cast h2)
  exact Zw hgrid_split hgrid_indep hncf h21b h22 h23 h24 h25
    hT h0 v9 hS' hrK hM1 hM2 hM3 (w0 n) (_p (z9 n)) (w1 n)
 let idx:(Fin J->Fin K)->Fin J->ℕ:=fun v k=>3+k.1*(K+2)+(v k).1
 let q3:(Fin J->Fin K)->Finset ℕ:=fun v=>_b.image (idx v)
 have q1:∀ v:Fin J->Fin K,StrictMono (idx v):=by
  intro v k₁ k₂ hk;have hlt:k₁.1+1<=k₂.1:=_z.mp hk;have j2:(k₁.1+1)*(K+2)<=k₂.1*(K+2):=_ag (K+2) hlt;have hv1:=(v k₁).isLt
  have h1:(k₁.1+1)*(K+2)=k₁.1*(K+2)+K+2:=by ring
  dsimp only[idx];omega
 have z4:∀ (v:Fin J->Fin K) (k:Fin J) (u:Fin K),(q3 (_aC v k u)).filter (· < idx (_aC v k u) k) =(q3 v).filter (· < idx v k):=by
  intro v k u;ext j;simp only[q3,_a,_d,_g,true_and];constructor
  · rintro ⟨⟨k',rfl⟩,hlt⟩
    have hk':k'<k:=(q1 (_aC v k u)).lt_iff_lt.mp hlt;have hne:k'≠k:=_a9 hk'
    have heq:idx (_aC v k u) k'=idx v k':=by simp[idx,hne]
    rw[heq];exact ⟨⟨k',rfl⟩,q1 v hk'⟩
  · rintro ⟨⟨k',rfl⟩,hlt⟩
    have hk':k'<k:=(q1 v).lt_iff_lt.mp hlt;have hne:k'≠k:=_a9 hk'
    have heq:idx v k'=idx (_aC v k u) k':=by simp[idx,hne]
    rw[heq];exact ⟨⟨k',rfl⟩,q1 (_aC v k u) hk'⟩
 have z3:∀ (v:Fin J->Fin K) (k:Fin J),∀ j∈(q3 v).filter (· < idx v k),j<2+k.1*(K+2):=by
  intro v k j hj;rcases _a.mp hj with ⟨himg,hlt⟩;rcases _d.mp himg with ⟨k',_,rfl⟩;have hk':k'<k:=(q1 v).lt_iff_lt.mp hlt;have h1:k'.1+1<=k.1:=_z.mp hk';have j2:(k'.1+1)*(K+2)<=k.1*(K+2):=_ag (K+2) h1
  have h2:(k'.1+1)*(K+2)=k'.1*(K+2)+K+2:=by ring
  have hv':=(v k').isLt;dsimp only[idx];omega
 have q4:∀ (n:ℕ) (σ:_e (Fin n)),(WX σ).card=n:=fun n σ=>by
  unfold WX
  rw[_N _ (fun i j h=>_K (_C h).1),_bp]
 have q7:Summable (fun n=>Vo (T^2) n*Vp n):=by
  refine Zc (_as T) _aI (C:=1) fun n=>?_
  have q9:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);unfold Vp
  rw[_at (_a8 (_F fun _ _=>_B _) (_p q9)),_aj q9]
  calc
    ∑ σ:_e (Fin n),(VA (WX σ):ℝ)
     <= ∑ _σ:_e (Fin n),((n:ℝ)+1):=_y fun σ _=>by
      have hle:VA (WX σ)<=n:=(_bc _).trans (_bi (q4 n σ))
      have z0:(VA (WX σ):ℝ)<=(n:ℝ):=by exact_mod_cast hle
      linarith only[z0]
    _ = 1*((n:ℝ)+1)*(_o n:ℝ):=by simp[_aJ];ring
 have z8:Summable (fun n=>Vo (T^2) n*Vw n):=by
  refine Zc (_as T) _aI (C:=1) fun n=>?_
  have q9:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);unfold Vw
  rw[_at (_a8 (_F fun _ _=>_B _) (_p q9)),_aj q9]
  calc
    ∑ σ:_e (Fin n),(VB (WX σ):ℝ)
     <= ∑ _σ:_e (Fin n),((n:ℝ)+1):=_y fun σ _=>by
      have hle:VB (WX σ)<=n:=(_bc _).trans (_bi (q4 n σ))
      have z0:(VB (WX σ):ℝ)<=(n:ℝ):=by exact_mod_cast hle
      linarith only[z0]
    _ = 1*((n:ℝ)+1)*(_o n:ℝ):=by simp[_aJ];ring
 have v0:∀ (S':Finset ℕ) (i:ℕ),Summable (fun n=>Vo (T^2) n*q2 S' i n):=fun S' i=>by
  refine Zc (_as T) _aI (C:=1) fun n=>?_
  have q9:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);dsimp only[q2]
  rw[_at (_a8 (_F fun _ _=>_B _) (_p q9)),_aj q9]
  calc
    ∑ σ:_e (Fin n),(Ws S' i (WX σ):ℝ)
     <= ∑ _σ:_e (Fin n),((n:ℝ)+1):=_y fun σ _=>by
      have hle:Ws S' i (WX σ)<=n+1:=by
       unfold Ws;rw[q4 n σ]
       exact (_aP _ _).trans (by rw[_ab])
      exact_mod_cast hle
    _ = 1*((n:ℝ)+1)*(_o n:ℝ):=by simp[_aJ];ring
 have h5:∀ v:Fin J->Fin K,(1/3:ℝ)*∑ k:Fin J,W3 (T^2) (q2 ((q3 v).filter (· < idx v k)) (idx v k)) <=Vx T-2*Vy T:=by
  intro v
  have k3:∀ n:ℕ,Vo (T^2) n*((1/3:ℝ)*∑ k:Fin J,q2 ((q3 v).filter (· < idx v k)) (idx v k) n) <=Vo (T^2) n*(Vp n-2*Vw n):=by
    intro n
    have h6:0<=Vo (T^2) n:=by unfold Vo;positivity
    refine _h ?_ h6
    have ht:=(hstage_tel n (q3 v)).2
    have v4:∑ i∈q3 v,(∑ σ:_e (Fin n),((_n (n+1)).filter (fun b =>WF (WY ((q3 v).filter (· < i)) (2*i)) (Vj b) (WX σ))).card:ℝ) /(_o n:ℝ) =∑ k:Fin J,q2 ((q3 v).filter (· < idx v k)) (idx v k) n:=by
     dsimp only[q3]
     rw[_bF (fun k₁ _ k₂ _ h=>(q1 v).injective h)]
     refine _l rfl fun k _=>?_
     dsimp only[q2];congr 1
     refine _l rfl fun σ _=>?_
     unfold Ws;rw[q4 n σ]
    rwa[v4] at ht
  have w8:Summable (fun n:ℕ =>Vo (T^2) n*((1/3:ℝ)*∑ k:Fin J,q2 ((q3 v).filter (· < idx v k)) (idx v k) n)):=by
    have h1:Summable (fun n:ℕ=>(1/3:ℝ)*∑ k:Fin J,Vo (T^2) n*q2 ((q3 v).filter (· < idx v k)) (idx v k) n):=(summable_sum fun k _=>v0 ((q3 v).filter (· < idx v k)) (idx v k)).mul_left (1/3)
    refine h1.congr fun n=>?_
    rw[← _x];ring
  have w7:Summable (fun n:ℕ=>Vo (T^2) n*(Vp n-2*Vw n)):=by
    refine (q7.sub (z8.mul_left 2)).congr fun n=>?_;ring
  have hts:=Summable.tsum_le_tsum k3 w8 w7
  have v6:(∑' n:ℕ,Vo (T^2) n*((1/3:ℝ)*∑ k:Fin J,q2 ((q3 v).filter (· < idx v k)) (idx v k) n)) =(1/3:ℝ)*∑ k:Fin J,W3 (T^2) (q2 ((q3 v).filter (· < idx v k)) (idx v k)):=by
    have v1:(fun n:ℕ=>Vo (T^2) n*((1/3:ℝ)*∑ k:Fin J,q2 ((q3 v).filter (· < idx v k)) (idx v k) n)) =fun n=>(1/3:ℝ)*∑ k:Fin J,Vo (T^2) n*q2 ((q3 v).filter (· < idx v k)) (idx v k) n:=by
     ext n;rw[← _x];ring
    rw[v1,tsum_mul_left,Summable.tsum_finsetSum (fun k _=>v0 _ _)]
    rfl
  have v5:(∑' n:ℕ,Vo (T^2) n*(Vp n-2*Vw n))=Vx T-2*Vy T:=by
    have v1:(fun n:ℕ=>Vo (T^2) n*(Vp n-2*Vw n)) =fun n=>Vo (T^2) n*Vp n-2*(Vo (T^2) n*Vw n):=by ext n;ring
    rw[v1,q7.tsum_sub (z8.mul_left 2),tsum_mul_left];rfl
  rwa[v6,v5] at hts
 have k0:∀ k:Fin J,(K:ℝ)^J*(WR/4) <=∑ v:Fin J->Fin K,W3 (T^2) (q2 ((q3 v).filter (· < idx v k)) (idx v k)):=by
  intro k
  have k4:(K:ℝ)*((K:ℝ)^J*(WR/4)) <=(K:ℝ)*∑ v:Fin J->Fin K,W3 (T^2) (q2 ((q3 v).filter (· < idx v k)) (idx v k)):=by
    rw[← Xq k]
    have h7:∀ v:Fin J->Fin K,WR*(K:ℝ)/4 <=∑ u:Fin K,W3 (T^2) (q2 ((q3 (_aC v k u)).filter (· < idx (_aC v k u) k))
       (idx (_aC v k u) k)):=by
     intro v;let r_k:=2+k.1*(K+2)
     have hrk:(2*(r_k+1+K):ℝ)<=T/1000:=by
      have hk1:k.1+1<=J:=k.isLt
      have j1:r_k+1+K<=J*(K+2)+2:=by
       have h1:(k.1+1)*(K+2)<=J*(K+2):=_ag (K+2) hk1
       have h2:(k.1+1)*(K+2)=k.1*(K+2)+K+2:=by ring
       dsimp only[r_k];omega
      have z0:((r_k+1+K:ℕ):ℝ)<=(J:ℝ)*((K+2:ℕ):ℝ)+2:=by exact_mod_cast j1
      have hJK:(J:ℝ)*((K+2:ℕ):ℝ)<=T/4000:=by
       have h1:=_w z6 (_B (K+2))
       have hne:((K+2:ℕ):ℝ)≠0:=_aR.mpr (by omega)
       have h2:T/(4000*((K+2:ℕ):ℝ))*((K+2:ℕ):ℝ)=T/4000:=by field_simp[hne]
       linarith only[h1,h2]
      have h9:(2*(r_k+1+K):ℝ)=2*((r_k+1+K:ℕ):ℝ):=by push_cast;ring
      linarith only[h9,z0,hJK,hT]
     have k8:=w5 r_k ((q3 v).filter (· < idx v k)) (z3 v k) hrk
     refine k8.trans (_bi (_l rfl fun u _=>?_))
     rw[z4 v k u]
     have v7:idx (_aC v k u) k=r_k+1+u.1:=by
      simp only[idx,r_k,Function.update_self];omega
     rw[v7]
    calc
     (K:ℝ)*((K:ℝ)^J*(WR/4))
      = ((K^J:ℕ):ℝ)*(WR*(K:ℝ)/4):=by push_cast;ring
     _ = ∑ _v:Fin J->Fin K,(WR*(K:ℝ)/4):=by
       rw[_T,_8,_bV,_7,_7,_ai]
     _ <= _:=_y fun v _=>h7 v
  exact le_of_mul_le_mul_left k4 w3
 have w9:(K:ℝ)^J*((WR/12)*(J:ℝ))<=(K:ℝ)^J*(Vx T-2*Vy T):=by
  calc
    (K:ℝ)^J*((WR/12)*(J:ℝ))
     = (1/3:ℝ)*((J:ℝ)*((K:ℝ)^J*(WR/4))):=by ring
    _ = (1/3:ℝ)*∑ _k:Fin J,((K:ℝ)^J*(WR/4)):=by
      rw[_T,_8,_7,_ai]
    _ <= (1/3:ℝ)*∑ k:Fin J,∑ v:Fin J->Fin K,W3 (T^2) (q2 ((q3 v).filter (· < idx v k)) (idx v k)):=_h (_y fun k _=>k0 k) (by norm_num)
    _ = ∑ v:Fin J->Fin K,(1/3:ℝ)*∑ k:Fin J,W3 (T^2) (q2 ((q3 v).filter (· < idx v k)) (idx v k)):=by
      rw[_6,_x]
    _ <= ∑ _v:Fin J->Fin K,(Vx T-2*Vy T):=_y fun v _=>h5 v
    _ = (K:ℝ)^J*(Vx T-2*Vy T):=by
      rw[_T,_8,_bV,_7,_7,_ai];push_cast;rfl
 have h8:=le_of_mul_le_mul_left w9 (_ch w3 J)
 have hlb:WR/1152000*T/_s T<=(WR/12)*(J:ℝ):=by
  have h1:=_h z7 (show 0<=WR/12 by have:=XN;positivity)
  have h2:WR/12*(T/(96000*_s T))=WR/1152000*T/_s T:=by ring
  linarith only[h1,h2]
 linarith only[h8,hlb]
lemma Wl (m:ℕ) (k:Fin (2*m)):
   (Vf m k).1=if k.1 % 2=0 then k.1+1 else k.1-1:=by
 simp only[Vf,WY,_Z.coe_toPerm,XO]
 have q0:k.1/2∈_n m:=_A.mpr (by have:=k.isLt;omega)
 simp only[_U q0]
 by_cases he:k.1 % 2=0
 · have hlt:k.1+1<2*m:=by have:=k.isLt;omega
   simp only[_U he,_V hlt]
 · simp only[_ac he]
lemma Zx {P:Finset (ℕ×ℕ)} {m:ℕ}
   (f:Fin (2*m)->ℕ×ℕ) (hfx:∀ i j,i<j->(f i).1<(f j).1)
   (hfy:∀ i j,Vf m i<Vf m j↔(f i).2<(f j).2)
   (G:Finset ℕ) (hG:G⊆_n m)
   (hGP:∀ r (hr:r∈G),f ⟨2*r,by have:=_A.mp (hG hr);omega⟩∈P /\
         f ⟨2*r+1,by have:=_A.mp (hG hr);omega⟩∈P):
   Vd P (Vf G.card):=by
 let eG:=G.orderIsoOfFin rfl
 let rOf:Fin (2*G.card)->ℕ:=fun k=>(eG ⟨k.1/2,by have:=k.isLt;omega⟩).1
 let idx:Fin (2*G.card)->Fin (2*m):=fun k =>
   have hr:rOf k < m:=_A.mp (hG (eG ⟨k.1/2,by have:=k.isLt;omega⟩).2)
   ⟨2*rOf k+k.1 % 2,by omega⟩
 have q0:StrictMono idx:=by
   intro k₁ k₂ hk;rw[_z];dsimp only[idx]
   by_cases hq:k₁.1/2=k₂.1/2
   · have hm:k₁.1 % 2<k₂.1 % 2:=by have:=_z.mp hk;omega
     have hre:rOf k₁=rOf k₂:=by
       dsimp only[rOf];congr 2;exact _K hq
     omega
   · have q2:k₁.1/2<k₂.1/2:=by have:=_z.mp hk;omega
     have hrl:rOf k₁<rOf k₂:=eG.strictMono (_z.mpr q2);omega
 refine ⟨fun k=>f (idx k),fun k=>?_,fun k₁ k₂ hk=>hfx _ _ (q0 hk),fun k₁ k₂=>?_⟩
 · have q5:=(eG ⟨k.1/2,by have:=k.isLt;omega⟩).2
   have q1:=hGP _ q5
   by_cases he:k.1 % 2=0
   · simpa[idx,rOf,he] using q1.1
   · have h1:k.1 % 2=1:=by omega
     simpa[idx,rOf,h1] using q1.2
 · rw[← hfy (idx k₁) (idx k₂),_z,_z,Wl,Wl,Wl,Wl]
   dsimp only[idx]
   have q4:(2*rOf k₁+k₁.1 % 2) % 2=0↔k₁.1 % 2=0:=by omega
   have q3:(2*rOf k₂+k₂.1 % 2) % 2=0↔k₂.1 % 2=0:=by omega
   simp only[q4,q3]
   by_cases hq:k₁.1/2=k₂.1/2
   · have hreq:rOf k₁=rOf k₂:=by
       dsimp only[rOf];congr 2;exact _K hq
     by_cases e1:k₁.1 % 2=0 <;> by_cases e2:k₂.1 % 2=0 <;>
       simp only[e1,e2,if_true,if_false] <;> omega
   · rcases _bj hq with q2 | hgtq
     · have hrl:rOf k₁<rOf k₂:=eG.strictMono (_z.mpr q2)
       by_cases e1:k₁.1 % 2=0 <;> by_cases e2:k₂.1 % 2=0 <;>
        simp only[e1,e2,if_true,if_false] <;> omega
     · have hrg:rOf k₂<rOf k₁:=eG.strictMono (_z.mpr hgtq)
       by_cases e1:k₁.1 % 2=0 <;> by_cases e2:k₂.1 % 2=0 <;>
        simp only[e1,e2,if_true,if_false] <;> omega
lemma YE {P Q:Finset (ℕ×ℕ)}:VB Q<=VB P+(Q \ P).card:=by
 classical
 set m:=VB Q;rcases Wh.mp (_X:m<=VB Q) with ⟨f,hfQ,hfx,hfy⟩
 let Bad:=(_n m).filter (fun r =>∃ hr:r < m,f ⟨2*r,by omega⟩∉P\/f ⟨2*r+1,by omega⟩∉P)
 let q3:=_n m \ Bad
 have q1:Vd P (Vf q3.card):=by
  refine Zx f hfx hfy q3 Finset.sdiff_subset fun r hr=>?_
  have q2:r < m:=_A.mp (Finset.sdiff_subset hr);have q4:r∉Bad:=(_R.mp hr).2;simp only[Bad,_a,_A] at q4;push Not at q4;exact q4 q2 q2
 have q8:q3.card<=VB P:=Wh.mpr q1
 have q9:Bad.card<=(Q \ P).card:=by
  let q0:ℕ->ℕ×ℕ:=fun r =>if hr:r < m then if f ⟨2*r,by omega⟩∉P then f ⟨2*r,by omega⟩ else f ⟨2*r+1,by omega⟩
   else (0,0)
  have q7:∀ r∈Bad,q0 r∈Q \ P:=by
   intro r hr;have q2:r < m:=_A.mp (_a.mp hr).1
   rcases (_a.mp hr).2 with ⟨_,h0 | h1⟩
   · simp only[q0,_V q2,_U h0]
     exact _R.mpr ⟨hfQ _,h0⟩
   · simp only[q0,_V q2]
     by_cases h0:f ⟨2*r,by omega⟩∉P
     · rw[_U h0];exact _R.mpr ⟨hfQ _,h0⟩
     · rw[_ac h0];exact _R.mpr ⟨hfQ _,h1⟩
  have z0:Set.InjOn q0 (Bad:Set ℕ):=by
   intro r₁ hr₁ r₂ hr₂ heq;have h1:r₁ < m:=_A.mp (_a.mp hr₁).1;have h2:r₂ < m:=_A.mp (_a.mp hr₂).1
   by_contra hne
   have q5:∀ (a b:Fin (2*m)),a.1/2≠b.1/2->f a≠f b:=fun a b hab e=>by
     rcases _bj (show a≠b from fun h=>hab (by rw[h])) with hlt | hgt
     · exact _a9 (hfx a b hlt) (_J _P e)
     · exact _D (hfx b a hgt) (_J _P e)
   simp only[q0,_V h1,_V h2] at heq
   split_ifs at heq <;> exact q5 _ _ (by dsimp only;omega) heq
  exact Finset.card_le_card_of_injOn q0 q7 z0
 have hsum:q3.card+Bad.card=m:=by
  have q6:Bad⊆_n m:=_ap _ _;rw[Finset.card_sdiff_of_subset q6,_ab]
  have hle:Bad.card<=m:=by rw[← _ab m];exact _2 q6
  omega
 omega
lemma Xr (a b:ℕ):
  let e:=(finProdFinEquiv (m:=a) (n:=b))
  let X:(Fin (a*b)->Bool)->ℕ:=fun x=>VB (W2 (fun c=>x (e c)))
  ∀ (x:Fin (a*b)->Bool) (m:ℕ),m<=X x ->∃ J:Finset (Fin (a*b)),J.card<=2*m /\
      ∀ y:Fin (a*b)->Bool,m<=X y+(J.filter (fun i=>y i≠x i)).card:=by
 intro e X x m hm
 classical
 rcases Wh.mp hm with ⟨f,hfP,hfx,hfy⟩
 choose c hc_filt hc_eq using fun j:Fin (2*m)=>_d.mp (hfP j)
 have hcx:∀ j:Fin (2*m),x (e (c j))=true:=fun j=>(_a.mp (hc_filt j)).2
 have q4:_au c:=fun j₁ j₂ h=>by
  have q8:f j₁=f j₂:=by rw[← hc_eq j₁,← hc_eq j₂,h]
  rcases _aB j₁ j₂ with hlt | heq | hgt
  · exact _0 (_J _P q8) (_a9 (hfx j₁ j₂ hlt))
  · exact heq
  · exact _0 (_J _P q8) (_D (hfx j₂ j₁ hgt))
 let J:Finset (Fin (a*b)):=_b.image (fun j:Fin (2*m)=>e (c j))
 refine ⟨J,(_br).trans (by simp),fun y=>?_⟩
 let Bad:=(_n m).filter (fun r =>∃ hr:r < m,y (e (c ⟨2*r,by omega⟩))≠true\/y (e (c ⟨2*r+1,by omega⟩))≠true)
 let q5:=_n m \ Bad
 have q9:q5.card<=X y:=by
  rw[show X y=VB (W2 (fun u=>y (e u))) from rfl,Wh]
  refine Zx f hfx hfy q5 Finset.sdiff_subset fun r hr=>?_
  have q1:r < m:=_A.mp (Finset.sdiff_subset hr);have q3:r∉Bad:=(_R.mp hr).2;simp only[Bad,_a,_A] at q3;push Not at q3;have q2:=q3 q1 q1
  exact ⟨_d.mpr ⟨c ⟨2*r,by omega⟩,_a.mpr ⟨_g _,q2.1⟩,hc_eq _⟩,_d.mpr ⟨c ⟨2*r+1,by omega⟩,_a.mpr ⟨_g _,q2.2⟩,hc_eq _⟩⟩
 have z0:Bad.card<=(J.filter (fun i=>y i≠x i)).card:=by
  by_cases hm0:m=0
  · subst hm0;simp[Bad]
  let q0:ℕ->Fin (a*b):=fun r =>if hr:r < m then if y (e (c ⟨2*r,by omega⟩))≠true then e (c ⟨2*r,by omega⟩) else e (c ⟨2*r+1,by omega⟩)
    else e (c ⟨0,by omega⟩)
  have q7:∀ r∈Bad,q0 r∈J.filter (fun i=>y i≠x i):=by
    intro r hr;have q1:r < m:=_A.mp (_a.mp hr).1
    rcases (_a.mp hr).2 with ⟨_,h0 | h1⟩
    · simp only[q0,_V q1,_U h0,_a]
      exact ⟨_d.mpr ⟨⟨2*r,by omega⟩,_g _,rfl⟩,by rw[hcx];exact h0⟩
    · simp only[q0,_V q1,_a]
      by_cases h0:y (e (c ⟨2*r,by omega⟩))≠true
      · rw[_U h0]
        exact ⟨_d.mpr ⟨⟨2*r,by omega⟩,_g _,rfl⟩,by rw[hcx];exact h0⟩
      · rw[_ac h0]
        exact ⟨_d.mpr ⟨⟨2*r+1,by omega⟩,_g _,rfl⟩,by rw[hcx];exact h1⟩
  have z1:Set.InjOn q0 (Bad:Set ℕ):=by
    intro r₁ hr₁ r₂ hr₂ heq;have h1:r₁ < m:=_A.mp (_a.mp hr₁).1;have h2:r₂ < m:=_A.mp (_a.mp hr₂).1;simp only[q0,_V h1,_V h2] at heq
    split_ifs at heq
    all_goals
      have hce:=q4 (e.injective heq);have hv:=_J Fin.val hce;dsimp only at hv;omega
  exact Finset.card_le_card_of_injOn q0 q7 z1
 have hsum:q5.card+Bad.card=m:=by
  have q6:Bad⊆_n m:=_ap _ _;rw[Finset.card_sdiff_of_subset q6,_ab]
  have hle:Bad.card<=m:=by rw[← _ab m];exact _2 q6
  omega
 omega
lemma Ya (N:ℕ) {s:ℝ} (hs:0<s):
  ∑ j∈_n N,_f (-((j:ℝ)/s))<=1+s:=by
 let r:=_f (-(1/s));have hr0:0<=r:=_L _
 have hr1:r<1:=by
  dsimp only[r];rw[Real.exp_lt_one_iff];exact neg_lt_zero.mpr (one_div_pos.mpr hs)
 have q4:∀ j:ℕ,_f (-((j:ℝ)/s))=r^j:=fun j=>by
  dsimp only[r];rw[← _W];congr 1;ring
 simp_rw[q4];rw[geom_sum_eq (_a9 hr1)]
 have q5:1-r^N<=1:=by linarith [_by hr0 N]
 have q3:0<1-r:=by linarith
 have q1:(r^N-1)/(r-1)=(1-r^N)/(1-r):=by
  rw[← neg_div_neg_eq,neg_sub,neg_sub]
 rw[q1]
 have q6:1/(1-r)<=1+s:=by
  rw[_aj q3]
  have q7:1+1/s<=_f (1/s):=by linarith [_aQ (1/s)]
  have q2:=_h q7 (_L (-(1/s)))
  have q0:_f (-(1/s))*_f (1/s)=1:=by
   rw[← _am,neg_add_cancel,_a2]
  rw[q0] at q2
  have q8:r*(1+s)<=s:=by
   have:r*(1+1/s)*s<=1*s:=_w q2 (_p hs)
   have heq:r*(1+1/s)*s=r*(1+s):=by field_simp[_D hs];ring
   linarith
  linarith
 exact (_3 q5 (_p q3)).trans q6
lemma Yb {T:ℝ} (hT:20000<=T):_s T<=T/100:=by
 have q0:0<T:=by linarith
 rw[_b0 q0]
 have hnn:0<=T/100:=by linarith
 have h2:=_bq hnn 3;simp[Finset.sum_range_succ,_o] at h2;nlinarith
lemma X8 {T:ℝ} (hT:100000<=T):4<=_s T:=by
 rw[_b1 (by linarith)]
 have he:_f 1<=3:=_p Real.exp_one_lt_d9 |>.trans (by norm_num)
 have h4:_f 4=(_f 1)^4:=by rw[← _W];norm_num
 rw[h4];have:(_f 1)^4<=3^4:=_ad (_L _) he 4;norm_num at this;linarith
theorem Xb
  (htal:∀ {N:ℕ} {p:ℝ} (_hp0:0<=p) (_hp1:p<=1)
    (X:(Fin N->Bool)->ℕ)
    (_hcert:∀ (x:Fin N->Bool) (b:ℕ),b<=X x ->∃ J:Finset (Fin N),J.card<=2*b /\
        ∀ y:Fin N->Bool,b<=X y+(J.filter (fun i=>y i≠x i)).card)
    (b:ℕ) (_hb:0<b) (t:ℝ) (_ht0:0<=t),
    WP p (_b.filter (fun y=>(X y:ℝ)<=(b:ℝ)-t*_m (2*(b:ℝ)))) *
    WP p (_b.filter (fun x=>b<=X x))<=_f (-(t^2/4)))
  {N:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1)
  (X:(Fin N->Bool)->ℕ)
  (hcert:∀ (x:Fin N->Bool) (b:ℕ),b<=X x ->∃ J:Finset (Fin N),J.card<=2*b /\
      ∀ y:Fin N->Bool,b<=X y+(J.filter (fun i=>y i≠x i)).card)
  {T':ℝ} (hT':100000<=T')
  (hμ_le:(∑ x:Fin N->Bool,WK p x*(X x:ℝ))<=3*T'):
  let μ:=∑ x:Fin N->Bool,WK p x*(X x:ℝ)
  (∑ x:Fin N->Bool,WK p x*max ((X x:ℝ)-(μ+40*_m (T'*_s T'))) 0) <=(T'^4)⁻¹:=by
 intro μ
 have q3:∀ x:Fin N->Bool,0<=WK p x:=fun x =>_aT fun i _=>by unfold Vr;split_ifs <;> linarith
 have q6:∑ x:Fin N->Bool,WK p x=1:=by
  unfold WK Vr
  rw[← _aL (fun (_:Fin N) (b:Bool)=>if b then p else 1-p)];simp
 have z8:∀ P:(Fin N->Bool)->Prop,[DecidablePred P] ->WP p (_b.filter P)+WP p (_b.filter (fun x=>¬ P x))=1:=by
  intro P _;unfold WP
  rw[← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2=>h2 h1)]
  have hun:_b.filter P∪_b.filter (fun x=>¬ P x)=_b:=by
    ext x;simp[em]
  rw[hun,q6]
 have q1:∀ A B:Finset (Fin N->Bool),A⊆B->WP p A<=WP p B:=fun A B hAB=>_S hAB fun x _ _=>q3 x
 have q8:∀ A:Finset (Fin N->Bool),WP p A<=1:=fun A =>(q1 A _b (_a3 A)).trans (_bi q6)
 have hμ_nn:0<=μ:=_F fun x _=>_Q (q3 x) (_B _)
 let q2:=_b.sup X
 have z0:∃ m:ℕ,(1/2:ℝ)<=WP p (_b.filter (fun x=>X x<=m)):=by
  refine ⟨q2,?_⟩
  have hun:_b.filter (fun x:Fin N->Bool=>X x<=q2)=_b:=by
    ext x;simp[q2,Finset.le_sup (_g x)]
  rw[hun];unfold WP;rw[q6];norm_num
 classical
 let med:=Nat.find z0
 have w7:(1/2:ℝ)<=WP p (_b.filter (fun x=>X x<=med)):=Nat.find_spec z0
 have w8:(1/2:ℝ)<=WP p (_b.filter (fun x=>med<=X x)):=by
  cases hmed:med with
  | zero =>
    have hun:_b.filter (fun x:Fin N->Bool=>0<=X x)=_b:=by ext x;simp
    rw[hun];unfold WP;rw[q6];norm_num
  | succ m' =>
    have hlt:WP p (_b.filter (fun x=>X x<=m'))<1/2:=lt_of_not_ge (Nat.find_min z0 (by omega))
    have k4:=z8 (fun x:Fin N->Bool=>X x<=m')
    have heq:_b.filter (fun x:Fin N->Bool=>¬ X x<=m') =_b.filter (fun x:Fin N->Bool=>m'+1<=X x):=by
      ext x;simp only[_a,_g,true_and];omega
    rw[heq] at k4;linarith
 have hmed_le_2μ:(med:ℝ)<=2*μ:=by
  have h1:(med:ℝ)*WP p (_b.filter (fun x=>med<=X x))<=μ:=by
    unfold WP;rw[_x]
    calc
      ∑ x∈_b.filter (fun x=>med<=X x),(med:ℝ)*WK p x
        <= ∑ x∈_b.filter (fun x=>med<=X x),WK p x*(X x:ℝ):=_y fun x hx=>by
           have hxm:(med:ℝ)<=(X x:ℝ):=_a7.mpr (_a.mp hx).2;nlinarith [q3 x]
      _ <= μ:=_S (_a3 _)
          fun x _ _=>_Q (q3 x) (_B _)
  nlinarith [_B (α:=ℝ) med]
 have hmed_sub_μ:(med:ℝ)-μ<=12*_m μ:=by
  by_cases hmed0:med=0
  · rw[hmed0,Nat.cast_zero];linarith [_aO μ]
  have q4:0 < med:=Nat.pos_of_ne_zero hmed0;have h7:(0:ℝ)<(med:ℝ):=_G.mpr q4
  have w3:(med:ℝ)-μ <=∑ j∈_n med,WP p (_b.filter (fun x=>X x<=med-(j+1))):=by
    have hpt:∀ x:Fin N->Bool,(med:ℝ)-(X x:ℝ) <=∑ j∈_n med,if X x<=med-(j+1) then (1:ℝ) else 0:=by
      intro x;rw[_aD]
      by_cases hx:X x<=med
      · have j6:(_n med).filter (fun j=>X x<=med-(j+1))=_n (med-X x):=by
          ext j;simp only[_a,_A];omega
        rw[j6,_ab,_bw hx]
      · have hnn:(0:ℝ)<=(((_n med).filter (fun j=>X x<=med-(j+1))).card:ℝ):=_B _
        have hgt:(med:ℝ)<(X x:ℝ):=Nat.cast_lt.mpr (_b9.mp hx);linarith
    calc
      (med:ℝ)-μ
        = ∑ x:Fin N->Bool,WK p x*((med:ℝ)-(X x:ℝ)):=by
          simp_rw[mul_sub,Finset.sum_sub_distrib,← _an,q6,_aV];rfl
      _ <= ∑ x:Fin N->Bool,WK p x *∑ j∈_n med,if X x<=med-(j+1) then (1:ℝ) else 0:=_y fun x _=>_h (hpt x) (q3 x)
      _ = ∑ j∈_n med,∑ x:Fin N->Bool,if X x<=med-(j+1) then WK p x else 0:=by
          simp_rw[_x];rw[_6]
          refine _l rfl fun j _=>_l rfl fun x _=>by split_ifs <;> ring
      _ = ∑ j∈_n med,WP p (_b.filter (fun x=>X x<=med-(j+1))):=by
          refine _l rfl fun j _=>?_
          unfold WP;rw[_av]
  let s:=_m (8*(med:ℝ))
  have q5:0<s:=_bx.mpr (by positivity)
  have k1:s^2=8*(med:ℝ):=_bh (by positivity)
  have w0:∀ j∈_n med,WP p (_b.filter (fun x=>X x<=med-(j+1))) <=if (j+1:ℝ)<=s then 1 else 2*_f (-((j:ℝ)/s)):=by
    intro j hj;have r3:j < med:=_A.mp hj
    split_ifs with hjs
    · exact q8 _
    · have hgt:s<(j+1:ℝ):=_b9.mp hjs
      let t:=((j+1:ℕ):ℝ)/_m (2*(med:ℝ))
      have ht0:0<=t:=by positivity
      have v7:=htal hp0 hp1 X hcert med q4 t ht0
      have z3:_b.filter (fun y:Fin N->Bool=>X y<=med-(j+1)) ⊆_b.filter (fun y:Fin N->Bool=>(X y:ℝ)<=(med:ℝ)-t*_m (2*(med:ℝ))):=by
        intro y hy;have h1:X y<=med-(j+1):=(_a.mp hy).2
        have h2:(X y:ℝ)+((j+1:ℕ):ℝ)<=(med:ℝ):=by exact_mod_cast (show X y+(j+1)<=med by omega)
        have hsr:0<_m (2*(med:ℝ)):=_bx.mpr (by positivity)
        have htr:t*_m (2*(med:ℝ))=((j+1:ℕ):ℝ):=div_mul_cancel₀ _ (_D hsr)
        exact _a.mpr ⟨_g y,by linarith⟩
      have z6:WP p (_b.filter (fun y=>X y<=med-(j+1))) <=2*_f (-(t^2/4)):=by
        have h1:=_aN (q1 _ _ z3) w8 (by norm_num)
          (_F fun x _=>q3 x)
        linarith [h1.trans v7]
      have v9:(j:ℝ)/s<=t^2/4:=by
        have ht2:t^2/4=((j+1:ℕ):ℝ)^2/s^2:=by
          dsimp only[t];rw[div_pow,_bh (by positivity),k1];ring
        rw[ht2,_aK q5 (_aE q5)]
        have hj1:((j+1:ℕ):ℝ)=(j:ℝ)+1:=by push_cast;ring
        rw[hj1]
        have h1:(j:ℝ)*s<=((j:ℝ)+1)^2:=by
          have hj0:(0:ℝ)<=(j:ℝ):=_B j;nlinarith only[hgt,q5,hj0]
        have h2:(j:ℝ)*s*s<=((j:ℝ)+1)^2*s:=_w h1 (_p q5)
        linarith only[h2,show (j:ℝ)*s^2=(j:ℝ)*s*s by ring]
      exact z6.trans (_h (_aA.mpr (neg_le_neg v9)) (by norm_num))
  have j0:2<=s:=by
    have:(4:ℝ)<=8*(med:ℝ):=by
      have:(1:ℝ)<=(med:ℝ):=Nat.one_le_cast.mpr q4;linarith
    calc
      (2:ℝ)=_m 4:=by rw[show (4:ℝ)=2^2 by norm_num,_bg (by norm_num)]
      _ <= s:=_aS this
  have w6:∑ j∈_n med,(if (j:ℝ)+1<=s then (1:ℝ) else 2*_f (-((j:ℝ)/s)))<=3*s:=by
    have k9:∑ j∈_n med,(if (j:ℝ)+1<=s then (1:ℝ) else 2*_f (-((j:ℝ)/s))) <=(∑ j∈_n med,if (j:ℝ)+1<=s then (1:ℝ) else 0) +2*(∑ j∈_n med,if j≠0 then _f (-((j:ℝ)/s)) else 0):=by
      rw[_x,← _5]
      refine _y fun j _=>?_
      by_cases h1:(j:ℝ)+1<=s
      · by_cases h2:j=0
        · rw[_U h1,_U h1,_ac (by omega)];linarith
        · simp only[_U h1,_U h2]
          linarith [_L (-((j:ℝ)/s))]
      · by_cases h2:j=0
        · exfalso;subst h2;simp at h1;linarith
        · simp only[_ac h1,_U h2];linarith
    have j3:(∑ j∈_n med,if (j:ℝ)+1<=s then (1:ℝ) else 0)<=s:=by
      rw[_aD]
      have z3:(_n med).filter (fun j:ℕ=>(j:ℝ)+1<=s)⊆_n (_bb s):=by
        intro j hj
        have hle:((j+1:ℕ):ℝ)<=s:=by push_cast;exact (_a.mp hj).2
        have hfl:j+1<=_bb s:=Nat.le_floor hle
        exact _A.mpr (by omega)
      calc
        (((_n med).filter (fun j:ℕ=>(j:ℝ)+1<=s)).card:ℝ)
          <= ((_n (_bb s)).card:ℝ):=_a7.mpr (_2 z3)
        _ = (_bb s:ℝ):=by rw[_ab]
        _ <= s:=_bv (_p q5)
    have j2:(∑ j∈_n med,if j≠0 then _f (-((j:ℝ)/s)) else 0)<=s:=by
      have v3:0∈_n med:=_A.mpr q4;have htot:=Ya med q5
      have r1:∑ j∈_n med,_f (-((j:ℝ)/s)) =1+∑ j∈_n med,if j≠0 then _f (-((j:ℝ)/s)) else 0:=by
        rw[← Finset.add_sum_erase _ _ v3];simp only[Nat.cast_zero,zero_div,neg_zero,_a2];congr 1
        have h8:(if (0:ℕ)≠0 then _f (-(((0:ℕ):ℝ)/s)) else 0)=0:=by simp
        rw[← Finset.add_sum_erase _ _ v3,h8,_b4]
        refine _l rfl fun j hj=>by rw[_U (Finset.ne_of_mem_erase hj)]
      linarith
    linarith
  have h3s:3*s<=12*_m μ:=by
    have h1:8*(med:ℝ)<=16*μ:=by linarith
    have h2:s<=_m (16*μ):=_aS h1
    rw[Real.sqrt_mul (by norm_num),show _m 16=4 by
      rw[show (16:ℝ)=4^2 by norm_num,_bg (by norm_num)]] at h2
    linarith
  exact (w3.trans (_y w0)).trans (w6.trans h3s)
 have q0:0<T':=by linarith
 have q7:4<=_s T':=X8 hT'
 have w9:_s T'<=T'/100:=Yb (by linarith)
 let u0:=25*_m (T'*_s T')
 have w4:0<u0:=by positivity
 have z7:(med:ℝ)+u0<=μ+40*_m (T'*_s T'):=by
  have h12:12*_m μ<=15*_m (T'*_s T'):=by
    have hsq:12^2*μ<=15^2*(T'*_s T'):=by nlinarith
    calc
      12*_m μ=_m (12^2*μ):=by
          rw[Real.sqrt_mul (by norm_num),_bg (by norm_num)]
      _ <= _m (15^2*(T'*_s T')):=_aS hsq
      _ = 15*_m (T'*_s T'):=by
          rw[Real.sqrt_mul (by norm_num),_bg (by norm_num)]
  dsimp only[u0];linarith
 have z1:
    (∑ x:Fin N->Bool,WK p x*max ((X x:ℝ)-(μ+40*_m (T'*_s T'))) 0) <=
    ∑ j∈_n (q2+1),WP p (_b.filter (fun x=>(med:ℝ)+u0+(j:ℝ)<(X x:ℝ))):=by
  have hpt:∀ x:Fin N->Bool,max ((X x:ℝ)-(μ+40*_m (T'*_s T'))) 0 <=∑ j∈_n (q2+1),if (med:ℝ)+u0+(j:ℝ)<(X x:ℝ) then (1:ℝ) else 0:=by
    intro x;rw[_aD]
    refine max_le ?_ (_B _)
    by_cases hgt:(med:ℝ)+u0<(X x:ℝ)
    · let k:=_al ((X x:ℝ)-((med:ℝ)+u0))
      have r2:k<=q2+1:=by
        have hXle:(X x:ℝ)<=(q2:ℝ):=_a7.mpr (Finset.le_sup (_g x))
        have z3:(X x:ℝ)-((med:ℝ)+u0)<=(q2:ℝ):=by linarith [_B (α:=ℝ) med]
        have:k<=q2:=Nat.ceil_le.mpr z3;omega
      have z3:_n k⊆(_n (q2+1)).filter (fun j:ℕ=>(med:ℝ)+u0+(j:ℝ)<(X x:ℝ)):=by
        intro j hj;have hjk:j<k:=_A.mp hj
        have hlt:(j:ℝ)<(X x:ℝ)-((med:ℝ)+u0):=by
          by_contra hge;rw[_bX] at hge
          have:k<=j:=Nat.ceil_le.mpr hge;omega
        exact _a.mpr ⟨_A.mpr (by omega),by linarith⟩
      have k7:(k:ℝ)<=(((_n (q2+1)).filter (fun j:ℕ=>(med:ℝ)+u0+(j:ℝ)<(X x:ℝ))).card:ℝ):=by
        rw[← _ab k];exact _a7.mpr (_2 z3)
      have k6:=_aY ((X x:ℝ)-((med:ℝ)+u0));linarith only[z7,k7,k6]
    · have hnn:(0:ℝ)<=(((_n (q2+1)).filter (fun j:ℕ=>(med:ℝ)+u0+(j:ℝ)<(X x:ℝ))).card:ℝ):=_B _
      linarith
  calc
    ∑ x:Fin N->Bool,WK p x*max ((X x:ℝ)-(μ+40*_m (T'*_s T'))) 0
      <= ∑ x:Fin N->Bool,WK p x *∑ j∈_n (q2+1),if (med:ℝ)+u0+(j:ℝ)<(X x:ℝ) then (1:ℝ) else 0:=_y fun x _=>_h (hpt x) (q3 x)
    _ = ∑ j∈_n (q2+1),WP p (_b.filter (fun x=>(med:ℝ)+u0+(j:ℝ)<(X x:ℝ))):=by
        simp_rw[_x];rw[_6]
        refine _l rfl fun j _=>?_
        unfold WP;rw[_av]
        refine _l rfl fun x _=>by split_ifs <;> ring
 have w5:∀ j:ℕ,WP p (_b.filter (fun x=>(med:ℝ)+u0+(j:ℝ)<(X x:ℝ))) <=2*(T'^6)⁻¹*_f (-((j:ℝ)/(3*_m T'))) +2*(T'^6)⁻¹*_f (-((j:ℝ)/48)):=by
  intro j;let v:=u0+(j:ℝ);let b:=_al ((med:ℝ)+v);have k8:(med:ℝ)+v<=(b:ℝ):=_aY _
  have v2:(b:ℝ)<(med:ℝ)+v+1:=_bl (by positivity)
  have h4:0<b:=by
    have:(0:ℝ)<(b:ℝ):=_E (by positivity) k8
    exact_mod_cast this
  let t:=v/_m (2*(b:ℝ))
  have ht0:0<=t:=by positivity
  have v8:=htal hp0 hp1 X hcert b h4 t ht0
  have h6:_b.filter (fun y:Fin N->Bool=>X y<=med) ⊆_b.filter (fun y:Fin N->Bool=>(X y:ℝ)<=(b:ℝ)-t*_m (2*(b:ℝ))):=by
    intro y hy;have hy_m:(X y:ℝ)<=(med:ℝ):=_a7.mpr (_a.mp hy).2
    have htr:t*_m (2*(b:ℝ))=v:=div_mul_cancel₀ _ (_D (_bx.mpr (by positivity)))
    exact _a.mpr ⟨_g y,by linarith⟩
  have h5:_b.filter (fun x:Fin N->Bool=>(med:ℝ)+u0+(j:ℝ)<(X x:ℝ)) ⊆_b.filter (fun x:Fin N->Bool=>b<=X x):=by
    intro x hx
    have hlt:(med:ℝ)+v<(X x:ℝ):=by dsimp only[v];linarith [(_a.mp hx).2]
    exact _a.mpr ⟨_g x,Nat.ceil_le.mpr (_p hlt)⟩
  have z6:WP p (_b.filter (fun x=>(med:ℝ)+u0+(j:ℝ)<(X x:ℝ))) <=2*_f (-(t^2/4)):=by
    have h1:=_aN (w7.trans (q1 _ _ h6)) (q1 _ _ h5)
      (_F fun x _=>q3 x) (_F fun x _=>q3 x)
    linarith [h1.trans v8]
  have w1:t^2/4=v^2/(8*(b:ℝ)):=by
    dsimp only[t];rw[div_pow,_bh (by positivity)];ring
  have z5:_f (-(6*_s T'))=(T'^6)⁻¹:=by
    rw[_bR,show 6*_s T'=((6:ℕ):ℝ)*_s T' by norm_num,_W,_bt q0]
  by_cases hv:v<=6*T'
  ·
    have j9:(b:ℝ)<=13*T':=by linarith only[v2,hmed_le_2μ,hμ_le,hv,hT']
    have q9:6*_s T'+(j:ℝ)/(3*_m T')<=t^2/4:=by
      rw[w1]
      have h1:v^2/(104*T')<=v^2/(8*(b:ℝ)):=_bf (_as v) (by positivity) (by linarith only[j9])
      have h2:6*_s T'+(j:ℝ)/(3*_m T')<=v^2/(104*T'):=by
        rw[_aq (by positivity)]
        have hu2:u0^2=625*T'*_s T':=by
          dsimp only[u0];rw[mul_pow,_bh (by positivity)];ring
        have hv2:v^2>=u0^2+2*u0*(j:ℝ):=by
          have hj2:(0:ℝ)<=(j:ℝ)^2:=_as (j:ℝ)
          have heq:v^2=u0^2+2*u0*(j:ℝ)+(j:ℝ)^2:=by dsimp only[v];ring
          linarith only[heq,hj2]
        have k0:50*_m T'<=u0:=by
          have hsr:2*_m T'<=_m (T'*_s T'):=by
           rw[Real.sqrt_mul (_p q0)]
           have h2l:(2:ℝ)<=_m (_s T'):=by
            rw[Real.le_sqrt (by norm_num) (by linarith only[q7])];linarith only[q7]
           have:=_h h2l (_aO T');linarith only[this]
          dsimp only[u0];linarith only[hsr]
        have v0:(j:ℝ)/(3*_m T')*(104*T')<=2*u0*(j:ℝ):=by
          have z4:0<_m T':=_bx.mpr q0
          have v1:T'/_m T'=_m T':=by
           rw[div_eq_iff (_D z4),Real.mul_self_sqrt (_p q0)]
          have j1:(j:ℝ)/(3*_m T')*(104*T')=(104/3)*_m T'*(j:ℝ):=by
           calc
            (j:ℝ)/(3*_m T')*(104*T')
             = (104/3)*(T'/_m T')*(j:ℝ):=by ring
            _ = (104/3)*_m T'*(j:ℝ):=by rw[v1]
          rw[j1]
          have k5:(104/3)*_m T'<=2*u0:=by linarith only[k0,z4]
          exact _w k5 (_B j)
        have r0:6*_s T'*(104*T')<=u0^2:=by
          have w2:0<=T'*_s T':=_Q (_p q0) (by linarith only[q7])
          have heq:6*_s T'*(104*T')=624*(T'*_s T'):=by ring
          have h3:u0^2=625*(T'*_s T'):=by rw[hu2];ring
          linarith only[w2,heq,h3]
        have k3:(6*_s T'+(j:ℝ)/(3*_m T'))*(104*T') =6*_s T'*(104*T')+(j:ℝ)/(3*_m T')*(104*T'):=by ring
        linarith only[k3,r0,v0,hv2]
      exact h2.trans h1
    have v6:2*_f (-(t^2/4))<=2*(T'^6)⁻¹*_f (-((j:ℝ)/(3*_m T'))):=by
      calc
        2*_f (-(t^2/4))
          <= 2*_f (-(6*_s T'+(j:ℝ)/(3*_m T'))):=_h (_aA.mpr (neg_le_neg q9)) (by norm_num)
        _ = 2*(T'^6)⁻¹*_f (-((j:ℝ)/(3*_m T'))):=by
           rw[neg_add,_am,z5];ring
    have j5:0<=2*(T'^6)⁻¹*_f (-((j:ℝ)/48)):=by positivity
    linarith only[z6,v6,j5]
  ·
    have z9:6*T'<v:=_b9.mp hv
    have j8:(b:ℝ)<=3*v:=by linarith only[v2,hmed_le_2μ,hμ_le,z9,hT']
    have q9:6*_s T'+(j:ℝ)/48<=t^2/4:=by
      rw[w1]
      have v4:0<v:=by linarith only[z9,q0]
      have h1:v/24<=v^2/(8*(b:ℝ)):=by
        rw[_aK (by norm_num) (by positivity)]
        have:v*(8*(b:ℝ))<=v*(24*v):=_h (by linarith only[j8]) (_p v4)
        linarith only[this,show v*(24*v)=v^2*24 by ring]
      have h2:6*_s T'+(j:ℝ)/48<=v/24:=by
        have k2:(0:ℝ)<=(j:ℝ):=_B j;have h9:v=u0+(j:ℝ):=rfl;linarith only[w9,z9,h9,w4,k2]
      exact h2.trans h1
    have v5:2*_f (-(t^2/4))<=2*(T'^6)⁻¹*_f (-((j:ℝ)/48)):=by
      calc
        2*_f (-(t^2/4))
          <= 2*_f (-(6*_s T'+(j:ℝ)/48)):=_h (_aA.mpr (neg_le_neg q9)) (by norm_num)
        _ = 2*(T'^6)⁻¹*_f (-((j:ℝ)/48)):=by
           rw[neg_add,_am,z5];ring
    linarith [z6.trans v5,show 0<=2*(T'^6)⁻¹*_f (-((j:ℝ)/(3*_m T'))) by positivity]
 have z2:
    ∑ j∈_n (q2+1),(2*(T'^6)⁻¹*_f (-((j:ℝ)/(3*_m T'))) +2*(T'^6)⁻¹*_f (-((j:ℝ)/48)))<=(T'^4)⁻¹:=by
  rw[_5,← _x,← _x]
  have h1:=Ya (q2+1) (s:=3*_m T') (by positivity)
  have h2:=Ya (q2+1) (s:=48) (by norm_num)
  have hnn:0<=2*(T'^6)⁻¹:=by positivity
  have j7:2*(T'^6)⁻¹*(1+3*_m T')+2*(T'^6)⁻¹*(1+48)<=(T'^4)⁻¹:=by
    have h0:_m T'<=T':=by
      calc
        _m T'<=_m (T'^2):=_aS (by nlinarith only[hT'])
        _ = T':=_bg (_p q0)
    have j4:2*(1+3*_m T')+2*49<=T'^2:=by nlinarith only[hT',h0]
    have heq:2*(T'^6)⁻¹*(1+3*_m T')+2*(T'^6)⁻¹*(1+48) =(2*(1+3*_m T')+2*49)/T'^6:=by ring
    rw[heq,_aj (by positivity)]
    have h3:(T'^4)⁻¹*T'^6=T'^2:=by field_simp[_D q0]
    rw[h3];exact j4
  have hm1:=_h h1 hnn;have hm2:=_h h2 hnn;linarith
 exact (z1.trans (_y fun j _=>w5 j)).trans z2
lemma YF (M K:ℕ) (hK:0<K) (g:Vv (2*M) (2*M)):
   let s:=2*M/K+1
   let z1:Fin K->Finset (ℕ×ℕ):=fun k =>(W2 g).filter (fun q=>q.1<(k.1+1)*s/\q.2<(K-k.1)*s)
   let z2:Fin K->Finset (ℕ×ℕ):=fun k =>(W2 g).filter (fun q=>k.1*s<=q.1/\2*M-(k.1+1)*s<=q.2)
   VB (W2 g)<=1+_b.sup (fun k:Fin K=>VB (z1 k)) +_b.sup (fun k:Fin K=>VB (z2 k)):=by
 classical
 intro s z1 z2;set m:=VB (W2 g)
 by_cases hm1:m<=1
 · omega
 rcases Wh.mp (_X:m<=VB (W2 g)) with ⟨f,hfP,hfx,hfy⟩
 have q9:∀ j:Fin (2*m),(f j).1<2*M/\(f j).2<2*M:=fun j=>by
   rcases _d.mp (hfP j) with ⟨c,_,hce⟩;rw[← hce];exact ⟨c.1.isLt,c.2.isLt⟩
 have z0:0<s:=_aw _
 have w4:2*M<=K*s:=by
   have hdiv:=_a4 (2*M) K;have hmod:2*M % K<K:=_bC _ hK;dsimp only[s];nlinarith
 have q1:∀ (r₁ r₂:ℕ) (h1:r₁ < m) (h2:r₂ < m),r₁<r₂ ->(f ⟨2*r₁+1,by omega⟩).1<(f ⟨2*r₂,by omega⟩).1 /\
     (f ⟨2*r₁,by omega⟩).2<(f ⟨2*r₂+1,by omega⟩).2:=by
   intro r₁ r₂ h1 h2 hlt
   refine ⟨hfx _ _ (_z.mpr (by dsimp only;omega)),(hfy _ _).mp ?_⟩
   rw[_z,Wl,Wl]
   have e1:(2*r₁) % 2=0:=by omega
   have e2:¬ (2*r₂+1) % 2=0:=by omega
   simp only[e1,e2,if_true,if_false];omega
 have q4:∀ (r:ℕ) (hr:r < m),(f ⟨2*r,by omega⟩).1<(f ⟨2*r+1,by omega⟩).1 /\
     (f ⟨2*r+1,by omega⟩).2<(f ⟨2*r,by omega⟩).2:=by
   intro r hr
   refine ⟨hfx _ _ (_z.mpr (by dsimp only;omega)),(hfy _ _).mp ?_⟩
   rw[_z,Wl,Wl]
   have e1:¬ (2*r+1) % 2=0:=by omega
   have e2:(2*r) % 2=0:=by omega
   simp only[e1,e2,if_true,if_false];omega
 let z4:=(_n m).filter (fun r =>∃ hr:r < m,(f ⟨2*r+1,by omega⟩).1+(f ⟨2*r,by omega⟩).2<2*M)
 let q0:=z4.card
 have v0:∀ r₁ r₂,r₁<r₂->r₂∈z4->r₁∈z4:=by
   intro r₁ r₂ h12 hr₂;have h2:r₂ < m:=_A.mp (_a.mp hr₂).1;rcases (_a.mp hr₂).2 with ⟨_,hsum2⟩
   have w8:=q1 r₁ r₂ (by omega) h2 h12
   have hin2:=q4 r₂ h2
   exact _a.mpr ⟨_A.mpr (by omega),⟨by omega,by omega⟩⟩
 have v6:z4=_n q0:=by
   apply Finset.eq_of_subset_of_card_le
   · intro r hr
     have h8:_n (r+1)⊆z4:=fun j hj=>by
      have hjr:j<=r:=Nat.lt_succ_iff.mp (_A.mp hj)
      rcases eq_or_lt_of_le hjr with rfl | hlt
      · exact hr
      · exact v0 j r hlt hr
     have k7:r+1<=q0:=by rw[← _ab (r+1)];exact _2 h8
     exact _A.mpr (by omega)
   · rw[_ab]
 have z6:q0<=m:=by
   have:z4.card<=(_n m).card:=_2 (_ap _ _);rwa[_ab] at this
 have v9:q0<=_b.sup (fun k:Fin K=>VB (z1 k)):=by
   by_cases hr0:q0=0
   · simp[hr0]
   have z7:q0-1∈z4:=by rw[v6];exact _A.mpr (by omega)
   have q5:q0-1 < m:=by omega
   rcases (_a.mp z7).2 with ⟨_,hsum_last⟩
   let q8:=(f ⟨2*(q0-1)+1,by omega⟩).1
   let w5:=(f ⟨2*(q0-1),by omega⟩).2
   have w0:q8<2*M:=(q9 _).1
   have w2:q8/s<K:=by
     rw[Nat.div_lt_iff_lt_mul z0];exact _E w0 w4
   let k0:Fin K:=⟨q8/s,w2⟩
   have v2:q8<(k0.1+1)*s:=by
     have:=Nat.lt_div_mul_add z0 (a:=q8);dsimp only[k0];nlinarith
   have v1:w5<(K-k0.1)*s:=by
     have h1:k0.1*s<=q8:=_bk q8 s;have h2:K*s-k0.1*s=(K-k0.1)*s:=(_b6 K k0.1 s).symm;dsimp only[q8,w5] at hsum_last h1 ⊢;omega
   have w6:Vd (z1 k0) (Vf q0):=by
     have z3:(_n q0).card=q0:=_ab q0;rw[← z3]
     refine Zx f hfx hfy (_n q0)
      (fun r hr=>_A.mpr (_E (_A.mp hr) z6))
      fun r hr=>?_
     have v3:r<=q0-1:=by have:=_A.mp hr;omega
     have h6:=q4 r (by omega)
     have k5:(f ⟨2*r+1,by omega⟩).1<=q8:=by
      rcases eq_or_lt_of_le v3 with rfl | hlt
      · exact _X
      · have w8:=q1 r (q0-1) (by omega) q5 hlt
        have w3:=q4 (q0-1) q5;dsimp only[q8];omega
     have k3:(f ⟨2*r,by omega⟩).2<=w5:=by
      rcases eq_or_lt_of_le v3 with rfl | hlt
      · exact _X
      · have w8:=q1 r (q0-1) (by omega) q5 hlt
        have w3:=q4 (q0-1) q5;dsimp only[w5];omega
     exact ⟨_a.mpr ⟨hfP _,by omega,by omega⟩,_a.mpr ⟨hfP _,by omega,by omega⟩⟩
   exact (Wh.mpr w6).trans (Finset.le_sup (f:=fun k:Fin K=>VB (z1 k)) (_g k0))
 have v5:m-1-q0<=_b.sup (fun k:Fin K=>VB (z2 k)):=by
   by_cases hrem:m<=q0+1
   · have:m-1-q0=0:=by omega
     simp[this]
   have q6:q0 < m:=by omega
   have z5:q0∉z4:=by rw[v6];simp
   have v8:2*M<=(f ⟨2*q0+1,by omega⟩).1+(f ⟨2*q0,by omega⟩).2:=by
     by_contra hlt;rw[_b9] at hlt
     exact z5 (_a.mpr ⟨_A.mpr q6,⟨q6,hlt⟩⟩)
   let q2:=q0+1
   have q3:q2 < m:=by omega
   let q7:=(f ⟨2*q2,by omega⟩).1
   let z8:=(f ⟨2*q2+1,by omega⟩).2
   have h9:=q1 q0 q2 q6 q3 (by omega)
   have h5:2*M<=q7+z8:=by dsimp only[q7,z8];omega
   have z9:q7<2*M:=(q9 _).1
   have w2:q7/s<K:=by
     rw[Nat.div_lt_iff_lt_mul z0];exact _E z9 w4
   let k1:Fin K:=⟨q7/s,w2⟩;have h4:k1.1*s<=q7:=_bk q7 s
   have v7:q7<(k1.1+1)*s:=by
     have:=Nat.lt_div_mul_add z0 (a:=q7);dsimp only[k1];nlinarith
   have h3:2*M-(k1.1+1)*s<=z8:=by omega
   let h0:=(_n m).filter (fun r=>q2<=r)
   have w9:h0.card=m-1-q0:=by
     have k2:h0.card=(_n (m-1-q0)).card:=by
      refine Finset.card_bij (fun r _=>r-q2)
        (fun r hr=>_A.mpr (by
         have h1:=_A.mp (_a.mp hr).1;have h2:=(_a.mp hr).2;omega))
        (fun r₁ h1 r₂ h2 heq=>by
         have:=(_a.mp h1).2;have:=(_a.mp h2).2;omega)
        (fun j hj=>⟨j+q2,_a.mpr ⟨_A.mpr (by
         have:=_A.mp hj;omega),by omega⟩,by omega⟩)
     rw[k2,_ab]
   have w7:Vd (z2 k1) (Vf (m-1-q0)):=by
     rw[← w9]
     refine Zx f hfx hfy h0 (_ap _ _) fun r hr=>?_
     have w1:r < m:=_A.mp (_a.mp hr).1;have v4:q2<=r:=(_a.mp hr).2;have h6:=q4 r w1
     have k6:q7<=(f ⟨2*r,by omega⟩).1:=by
      rcases eq_or_lt_of_le v4 with rfl | hlt
      · exact _X
      · have w8:=q1 q2 r q3 w1 hlt
        have h7:=q4 q2 q3;dsimp only[q7];omega
     have k4:z8<=(f ⟨2*r+1,by omega⟩).2:=by
      rcases eq_or_lt_of_le v4 with rfl | hlt
      · exact _X
      · have w8:=q1 q2 r q3 w1 hlt
        have h7:=q4 q2 q3;dsimp only[z8];omega
     exact ⟨_a.mpr ⟨hfP _,by omega,by omega⟩,_a.mpr ⟨hfP _,by omega,by omega⟩⟩
   exact (Wh.mpr w7).trans (Finset.le_sup (f:=fun k:Fin K=>VB (z2 k)) (_g k1))
 omega
theorem Yq
  {Vy Vx:ℝ->ℝ}
  (hell_nn:∀ T,0<=T->0<=Vy T)
  (hell_mono:∀ S T,0<=S->S<=T->Vy S<=Vy T)
  (hell_add:∀ T δ,0<=T->0<=δ->Vy (T+δ)<=Vy T+(2*T*δ+δ^2))
  (hell_le_lam:∀ T,0<=T->2*Vy T<=Vx T)
  (hlam_le:∀ T,0<=T->Vx T<=2*T)
  (hgrid_le:∀ {a b:ℕ} (_ha:0<a) (_hb:0<b) {p:ℝ} (_hp0:0<=p) (_hp1:p<1),W1 (a:=a) (b:=b) p (fun g=>(VB (W2 g):ℝ)) <=Vy (_m (-((a*b:ℕ):ℝ)*_s (1-p))))
  (hgrid_emb:∀ {a b a' b':ℕ} (φ:Fin a'×Fin b' ↪ Fin a×Fin b) (p:ℝ) (G:Vv a' b'->ℝ),W1 (a:=a) (b:=b) p (fun g=>G (fun c=>g (φ c)))=W1 (a:=a') (b:=b') p G)
  (htend:∀ {M:ℕ->ℕ} {p:ℕ->ℝ} {T:ℝ},0<=T ->Tendsto (fun k=>(M k:ℝ)) atTop atTop ->(∀ᶠ k in atTop,0<=p k)->(∀ᶠ k in atTop,p k<1) ->Tendsto (fun k=>(M k:ℝ)^2*p k) atTop (𝓝 (T^2)) ->Tendsto (fun k=>W1 (a:=M k) (b:=M k) (p k) (fun g=>(VB (W2 g):ℝ)))
      atTop (𝓝 (Vy T)))
  (htal:∀ {N:ℕ} {p:ℝ} (_hp0:0<=p) (_hp1:p<=1)
    (X:(Fin N->Bool)->ℕ)
    (_hcert:∀ (x:Fin N->Bool) (b:ℕ),b<=X x ->∃ J:Finset (Fin N),J.card<=2*b /\
        ∀ y:Fin N->Bool,b<=X y+(J.filter (fun i=>y i≠x i)).card)
    (b:ℕ) (_hb:0<b) (t:ℝ) (_ht0:0<=t),
    WP p (_b.filter (fun y=>(X y:ℝ)<=(b:ℝ)-t*_m (2*(b:ℝ)))) *
    WP p (_b.filter (fun x=>b<=X x))<=_f (-(t^2/4)))
  {T:ℝ} (hT:100000<=T):
  Vy (2*T)<=2*Vy T+100*_m (T*_s T):=by
 have q1:0<T:=by linarith
 let K:=_al (4*T^2);have m2:4*T^2<=(K:ℝ):=_aY _
 have r5:(K:ℝ)<4*T^2+1:=_bl (by positivity)
 have q5:0<K:=by
  have:(0:ℝ)<(K:ℝ):=by linarith [_aE q1]
  exact_mod_cast this
 let T':=T+1
 have j0:100000<=T':=by dsimp only[T'];linarith
 let M:ℕ->ℕ:=fun n=>2*(n+K+1)
 let p:ℕ->ℝ:=fun n=>T^2/((n+K+1:ℕ):ℝ)^2
 have j2:Tendsto (fun n=>(M n:ℝ)) atTop atTop:=by
  refine tendsto_atTop_mono (fun n=>?_) tendsto_natCast_atTop_atTop
  dsimp only[M];push_cast;linarith
 have hp0:∀ n,0<=p n:=fun n=>by positivity
 have z3:∀ n,p n<1/2:=by
  intro n;dsimp only[p]
  have hN:4*T^2<((n+K+1:ℕ):ℝ):=by push_cast;linarith
  have hT1:1<=T:=by linarith
  rw[div_lt_div_iff₀ (by positivity) (by norm_num)]
  have h2T:2*T<((n+K+1:ℕ):ℝ):=by nlinarith only[hN,hT1]
  nlinarith only[h2T,q1]
 have hp1:∀ n,p n<1:=fun n=>_H (z3 n) (by norm_num)
 have hMp:Tendsto (fun n=>(M n:ℝ)^2*p n) atTop (𝓝 ((2*T)^2)):=by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards with n
  dsimp only[M,p]
  have z2:(0:ℝ)<((n+K+1:ℕ):ℝ):=_G.mpr (by omega)
  push_cast at z2 ⊢;field_simp[_D z2]
 have t2:=htend (by linarith:0<=2*T) j2 (Eventually.of_forall hp0)
  (Eventually.of_forall hp1) hMp
 have w4:Tendsto (fun n =>-((((K+1:ℕ):ℝ)/2*((2*(n+K+1)/K+1:ℕ):ℝ))^2)*_s (1-p n))
    atTop (𝓝 ((((K+1:ℕ):ℝ)/(K:ℝ))^2*T^2)):=by
  have z6:Tendsto (fun n:ℕ=>((n+K+1:ℕ):ℝ)) atTop atTop:=by
    refine tendsto_atTop_mono (fun n=>?_) tendsto_natCast_atTop_atTop
    push_cast;linarith
  have v8:Tendsto p atTop (𝓝 0):=by
    have h1:Tendsto (fun n=>T^2*(((n+K+1:ℕ):ℝ)^2)⁻¹) atTop (𝓝 (T^2*0)):=(tendsto_inv_atTop_zero.comp (by simpa[sq] using Filter.Tendsto.atTop_mul_atTop₀ z6 z6)).const_mul _
    rw[_bs] at h1
    exact h1.congr fun n=>by dsimp only[p];ring
  have z4:Tendsto (fun n=>(-_s (1-p n))/p n) atTop (𝓝 1):=by
    have k6:HasDerivAt (fun x:ℝ=>-_s (1-x)) 1 0:=by
      have h1:HasDerivAt (fun x:ℝ=>1-x) (-1) 0:=(hasDerivAt_id (0:ℝ)).const_sub 1
      have h2:HasDerivAt (fun x:ℝ=>_s (1-x)) (-1/(1-0)) 0:=h1.log (by norm_num)
      have h3:HasDerivAt (fun x:ℝ=>-_s (1-x)) (-(-1/(1-0))) 0:=h2.neg
      simpa using h3
    have j7:=k6.tendsto_slope_zero;rw[Metric.tendsto_nhdsWithin_nhds] at j7;rw[Metric.tendsto_atTop];intro ε hε;rcases j7 ε hε with ⟨δ,hδ,hδ_spec⟩;rcases Metric.tendsto_atTop.mp v8 δ hδ with ⟨N0,hN0⟩
    refine ⟨N0,fun n hn=>?_⟩
    have q8:0<p n:=by dsimp only[p];positivity
    have j9:=hδ_spec (_D q8) (hN0 n hn);simpa[smul_eq_mul,div_eq_inv_mul] using j9
  have w8:Tendsto (fun n =>(((2*(n+K+1)/K+1:ℕ):ℝ)/((n+K+1:ℕ):ℝ))) atTop (𝓝 (2/(K:ℝ))):=by
    have q4:(0:ℝ)<(K:ℝ):=_G.mpr q5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n=>2/(K:ℝ)+1/((n+K+1:ℕ):ℝ)) atTop (𝓝 (2/(K:ℝ))) by
        simpa[one_div] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp z6))
      (fun n=>?_) (fun n=>?_)
    · have z2:(0:ℝ)<((n+K+1:ℕ):ℝ):=_G.mpr (by omega)
      rw[_aK q4 z2]
      have k4:2*(n+K+1)<=K*(2*(n+K+1)/K+1):=by
        have:=_a4 (2*(n+K+1)) K;have:=_bC (2*(n+K+1)) q5;nlinarith
      have w2:(2*((n+K+1:ℕ):ℝ))<=(K:ℝ)*((2*(n+K+1)/K+1:ℕ):ℝ):=by
        exact_mod_cast k4
      linarith
    · have z2:(0:ℝ)<((n+K+1:ℕ):ℝ):=_G.mpr (by omega)
      rw[_aj z2];have k4:K*(2*(n+K+1)/K)<=2*(n+K+1):=_bH _ _
      have w2:(K:ℝ)*((2*(n+K+1)/K:ℕ):ℝ)<=2*((n+K+1:ℕ):ℝ):=by
        exact_mod_cast k4
      have j8:((2*(n+K+1)/K:ℕ):ℝ)<=2/(K:ℝ)*((n+K+1:ℕ):ℝ):=by
        rw[div_mul_eq_mul_div,_aq q4];linarith
      push_cast at j8 ⊢;field_simp[_D z2,_D q4] at j8 ⊢;nlinarith
  have z0:=((((w8.const_mul (((K+1:ℕ):ℝ)/2)).pow 2).const_mul (T^2)).mul z4)
  have v3:T^2*(((K+1:ℕ):ℝ)/2*(2/(K:ℝ)))^2*1 =(((K+1:ℕ):ℝ)/(K:ℝ))^2*T^2:=by
    have r4:(K:ℝ)≠0:=_aR.mpr (_D q5);field_simp[r4]
  rw[v3] at z0
  refine z0.congr' ?_
  filter_upwards with n
  have q8:0<p n:=by dsimp only[p];positivity
  have j1:(0:ℝ)<((n+K+1:ℕ):ℝ):=_G.mpr (by omega)
  dsimp only[p];field_simp[_D q8,_D j1]
 have q9:(((K+1:ℕ):ℝ)/(K:ℝ))^2*T^2<(T+1/(2*T))^2:=by
  have q4:(0:ℝ)<(K:ℝ):=_G.mpr q5
  have r0:((K+1:ℕ):ℝ)/(K:ℝ)*T<T+1/(2*T):=by
    have h1:((K+1:ℕ):ℝ)/(K:ℝ)*T=T+T/(K:ℝ):=by
      push_cast;field_simp[_D q4]
    rw[h1]
    have h2:T/(K:ℝ)<1/(2*T):=by
      rw[div_lt_div_iff₀ q4 (by positivity)];nlinarith
    linarith
  have r9:(((K+1:ℕ):ℝ)/(K:ℝ))^2*T^2=(((K+1:ℕ):ℝ)/(K:ℝ)*T)^2:=by ring
  rw[r9]
  exact _bL r0 (by positivity) (by norm_num)
 refine le_of_tendsto t2 ?_
 filter_upwards [w4.eventually (gt_mem_nhds q9)] with n harea_lt
 set m:=n+K+1;set s:=2*m/K+1
 let q3:Fin K->Vv (2*m) (2*m)->Finset (ℕ×ℕ):=fun k g =>(W2 g).filter (fun q=>q.1<(k.1+1)*s/\q.2<(K-k.1)*s)
 let q2:Fin K->Vv (2*m) (2*m)->Finset (ℕ×ℕ):=fun k g =>(W2 g).filter (fun q=>k.1*s<=q.1/\2*m-(k.1+1)*s<=q.2)
 let q0:ℝ:=Vy T+2+40*_m (T'*_s T')
 have q6:∀ (a b:ℕ) (φ:Fin a×Fin b ↪ Fin (2*m)×Fin (2*m)),(a*b:ℝ)<=(((K+1:ℕ):ℝ)/2*(s:ℝ))^2 ->W1 (a:=2*m) (b:=2*m) (p n)
      (fun g=>max ((VB (W2 (fun c=>g (φ c))):ℝ)-q0) 0)<=(T'^4)⁻¹:=by
  intro a b φ hab_area
  rw[hgrid_emb φ (p n) (fun g=>max ((VB (W2 g):ℝ)-q0) 0)]
  by_cases hab0:a=0\/b=0
  ·
    have h0:∀ g:Vv a b,VB (W2 g)=0:=fun g=>by
      have k5:W2 g=∅:=by
        ext q;simp only[W2,_d,_cf,iff_false,not_exists]
        intro c;rcases hab0 with rfl | rfl;exact c.1.elim0;exact c.2.elim0
      rw[k5];unfold VB;simp
    have r2:0<=q0:=by
      dsimp only[q0];have:=hell_nn T (_p q1);positivity
    have j4:W1 (a:=a) (b:=b) (p n) (fun g=>max ((VB (W2 g):ℝ)-q0) 0)=0:=by
      unfold W1;refine _be fun g _=>?_
      dsimp only;rw[h0 g,Nat.cast_zero,max_eq_right (by linarith only[r2]),_bs]
    rw[j4];positivity
  have k8:0<a:=Nat.pos_of_ne_zero (fun h=>hab0 (Or.inl h))
  have k7:0<b:=Nat.pos_of_ne_zero (fun h=>hab0 (Or.inr h))
  have hμ_ab:W1 (a:=a) (b:=b) (p n) (fun g=>(VB (W2 g):ℝ))<=Vy T+2:=by
    have h1:=hgrid_le k8 k7 (hp0 n) (hp1 n)
    have v0:0<=-_s (1-p n):=neg_nonneg.mpr (_b2 (by linarith [hp1 n]) (by linarith [hp0 n]))
    have v9:-((a*b:ℕ):ℝ)*_s (1-p n)<=(T+1/(2*T))^2:=by
      have w2:((a*b:ℕ):ℝ)=(a:ℝ)*(b:ℝ):=by push_cast;rfl
      rw[w2];have z0:=_w hab_area v0
      have t5:(a:ℝ)*(b:ℝ)*-_s (1-p n)=-((a:ℝ)*(b:ℝ))*_s (1-p n):=by ring
      have t4:(((K+1:ℕ):ℝ)/2*(s:ℝ))^2*-_s (1-p n) =-((((K+1:ℕ):ℝ)/2*(s:ℝ))^2)*_s (1-p n):=by ring
      rw[t5,t4] at z0;exact z0.trans (_p harea_lt)
    have k2:_m (-((a*b:ℕ):ℝ)*_s (1-p n))<=T+1/(2*T):=(_aS v9).trans (_bi (_bg (by positivity)))
    have h2:=hell_mono _ _ (_aO _) k2
    have h3:=hell_add T (1/(2*T)) (_p q1) (by positivity)
    have h4:2*T*(1/(2*T))+(1/(2*T))^2<=2:=by
      have r7:2*T*(1/(2*T))=1:=by field_simp[_D q1]
      have hsq:(1/(2*T))^2<=1:=by
        have:1/(2*T)<=1:=by rw[_bQ (by positivity)];linarith
        nlinarith [show (0:ℝ)<=1/(2*T) by positivity]
      linarith
    linarith
  have hμ_3T':W1 (a:=a) (b:=b) (p n) (fun g=>(VB (W2 g):ℝ))<=3*T':=by
    have h1:=hell_le_lam T (_p q1);have h2:=hlam_le T (_p q1);dsimp only[T'];linarith
  let e:=finProdFinEquiv (m:=a) (n:=b);let eG:Vv a b ≃ (Fin (a*b)->Bool):=Equiv.arrowCongr e (Equiv.refl Bool)
  let X:(Fin (a*b)->Bool)->ℕ:=fun x=>VB (W2 (fun c=>x (e c)))
  have q7:∀ F:ℕ->ℝ,W1 (a:=a) (b:=b) (p n) (fun g=>F (VB (W2 g))) =∑ x:Fin (a*b)->Bool,WK (p n) x*F (X x):=by
    intro F;unfold W1;rw[← eG.symm.sum_comp]
    refine _l rfl fun x _=>?_
    have hw:Vn (p n) (eG.symm x)=WK (p n) x:=by
      unfold Vn WK Vr;rw[← e.prod_comp];rfl
    rw[hw];rfl
  rw[q7 (fun v=>max ((v:ℝ)-q0) 0)]
  rw[q7 (fun v=>(v:ℝ))] at hμ_ab hμ_3T'
  have hC:=Xb htal (hp0 n) (_p (hp1 n)) X (Xr a b) j0 hμ_3T'
  refine (_y fun x _=>?_).trans hC
  have w5:0<=WK (p n) x:=_aT fun i _=>by unfold Vr;split_ifs <;> linarith [hp0 n,hp1 n]
  refine _h (max_le_max_right 0 ?_) w5
  dsimp only[q0];linarith
 have h6:∀ k:Fin K,W1 (a:=2*m) (b:=2*m) (p n) (fun g=>max ((VB (q3 k g):ℝ)-q0) 0)<=(T'^4)⁻¹:=by
  intro k;let a:=min (2*m) ((k.1+1)*s);let b:=min (2*m) ((K-k.1)*s)
  let φ:Fin a×Fin b ↪ Fin (2*m)×Fin (2*m):=⟨fun c=>(⟨c.1.1,_E c.1.isLt (min_le_left _ _)⟩,⟨c.2.1,_E c.2.isLt (min_le_left _ _)⟩),fun c₁ c₂ h=>_ax (_K (Fin.mk.inj (_C h).1)) (_K (Fin.mk.inj (_C h).2))⟩
  have v7:∀ g:Vv (2*m) (2*m),q3 k g=W2 (fun c=>g (φ c)):=by
    intro g;ext ⟨x,y⟩;simp only[q3,W2,_a,_d,_g,true_and];constructor
    · rintro ⟨⟨⟨cx,cy⟩,hgt,hxy⟩,hxb,hyb⟩
      have hx1:=(_C hxy).1;have hy1:=(_C hxy).2;subst hx1;subst hy1;have hxa:cx.1<a:=lt_min cx.isLt hxb;have j5:cy.1<b:=lt_min cy.isLt hyb;have hφeq:φ (⟨cx.1,hxa⟩,⟨cy.1,j5⟩)=(cx,cy):=_ax (_K rfl) (_K rfl)
      exact ⟨(⟨cx.1,hxa⟩,⟨cy.1,j5⟩),by rw[hφeq];exact hgt,rfl⟩
    · rintro ⟨⟨⟨cx,hcx⟩,⟨cy,hcy⟩⟩,hgt,hxy⟩
      have hxb:cx<(k.1+1)*s:=_E hcx (min_le_right _ _);have hyb:cy<(K-k.1)*s:=_E hcy (min_le_right _ _);have hx1:=(_C hxy).1;have hy1:=(_C hxy).2;subst hx1;subst hy1;exact ⟨⟨φ (⟨cx,hcx⟩,⟨cy,hcy⟩),hgt,rfl⟩,hxb,hyb⟩
  simp_rw[v7]
  refine q6 a b φ ?_
  have r3:(a:ℝ)<=((k.1+1:ℕ):ℝ)*(s:ℝ):=by exact_mod_cast min_le_right (2*m) ((k.1+1)*s)
  have r1:(b:ℝ)<=((K-k.1:ℕ):ℝ)*(s:ℝ):=by exact_mod_cast min_le_right (2*m) ((K-k.1)*s)
  have v5:(a:ℝ)+(b:ℝ)<=((K+1:ℕ):ℝ)*(s:ℝ):=by
    have m1:k.1<=K:=_p k.isLt
    have w2:((k.1+1:ℕ):ℝ)+((K-k.1:ℕ):ℝ)=((K+1:ℕ):ℝ):=by
      exact_mod_cast (show (k.1+1)+(K-k.1)=K+1 by omega)
    nlinarith [_B (α:=ℝ) s]
  nlinarith [_as ((a:ℝ)-(b:ℝ))]
 have h7:∀ k:Fin K,W1 (a:=2*m) (b:=2*m) (p n) (fun g=>max ((VB (q2 k g):ℝ)-q0) 0)<=(T'^4)⁻¹:=by
  intro k;let x0:=min (2*m) (k.1*s);let y0:=2*m-(k.1+1)*s;let a:=2*m-x0;let b:=2*m-y0
  let φ:Fin a×Fin b ↪ Fin (2*m)×Fin (2*m):=⟨fun c=>(⟨x0+c.1.1,by have:=c.1.isLt;omega⟩,⟨y0+c.2.1,by have:=c.2.isLt;omega⟩),fun c₁ c₂ h=>_ax
       (_K (Nat.add_left_cancel (Fin.mk.inj (_C h).1)))
       (_K (Nat.add_left_cancel (Fin.mk.inj (_C h).2)))⟩
  have z7:∀ g:Vv (2*m) (2*m),VB (q2 k g)=VB (W2 (fun c=>g (φ c))):=by
    intro g
    have t3:q2 k g=(W2 (fun c=>g (φ c))).image (fun q=>(x0+q.1,y0+q.2)):=by
      ext ⟨x,y⟩;simp only[q2,W2,_a,_d,_g,true_and];constructor
      · rintro ⟨⟨⟨cx,cy⟩,hgt,hxy⟩,hxb,hyb⟩
        have hx1:=(_C hxy).1;have hy1:=(_C hxy).2;subst hx1;subst hy1;have z1:x0=k.1*s:=min_eq_right (_ak hxb (_p cx.isLt))
        have v4:x0<=cx.1:=by rw[z1];exact hxb
        have w1:cx.1-x0<a:=by dsimp only[a];have:=cx.isLt;omega
        have w0:cy.1-y0<b:=by dsimp only[b];have:=cy.isLt;omega
        have hφeq:φ (⟨cx.1-x0,w1⟩,⟨cy.1-y0,w0⟩)=(cx,cy):=_ax (_K (_ba v4)) (_K (_ba hyb))
        refine ⟨(cx.1-x0,cy.1-y0),⟨(⟨cx.1-x0,w1⟩,⟨cy.1-y0,w0⟩),?_,rfl⟩,_ax (_ba v4) (_ba hyb)⟩
        rwa[hφeq]
      · rintro ⟨⟨qx,qy⟩,⟨⟨⟨cx,hcx⟩,⟨cy,hcy⟩⟩,hgt,hq⟩,hxy⟩
        have hq1:=(_C hq).1;have hq2:=(_C hq).2;subst hq1;subst hq2;have hx1:=(_C hxy).1;have hy1:=(_C hxy).2;subst hx1;subst hy1
        have h9:x0<2*m:=by dsimp only[a] at hcx;omega
        have z1:x0=k.1*s:=by
         dsimp only[x0] at h9 ⊢
         exact min_eq_right (by omega)
        exact ⟨⟨φ (⟨cx,hcx⟩,⟨cy,hcy⟩),hgt,rfl⟩,by rw[← z1];omega,by dsimp only[y0];omega⟩
    rw[t3];apply le_antisymm
    · rw[Wh];rcases Wh.mp _X with ⟨f,hfI,hfx,hfy⟩
      choose q hqP hqEq using fun i=>_d.mp (hfI i)
      refine ⟨q,hqP,fun i j hij=>?_,fun i j=>?_⟩
      · have:=hfx i j hij;rw[← hqEq i,← hqEq j] at this;exact Nat.lt_of_add_lt_add_left this
      · rw[hfy i j,← hqEq i,← hqEq j];exact (add_lt_add_iff_left y0)
    · rw[Wh];rcases Wh.mp _X with ⟨f,hfP,hfx,hfy⟩
      refine ⟨fun i=>(x0+(f i).1,y0+(f i).2),fun i=>_d.mpr ⟨f i,hfP i,rfl⟩,fun i j hij=>Nat.add_lt_add_left (hfx i j hij) x0,fun i j=>by rw[add_lt_add_iff_left];exact hfy i j⟩
  simp_rw[z7]
  refine q6 a b φ ?_
  have j3:2*m<=K*s:=by
    have:=_a4 (2*m) K;have:=_bC (2*m) q5;dsimp only[s];nlinarith
  have w6:a+b<=(K+1)*s:=by
    have r3:a=2*m-x0:=rfl
    have r1:b<=(k.1+1)*s:=by dsimp only[b,y0];omega
    have t7:(K+1)*s=K*s+s:=by ring
    have hks1:(k.1+1)*s=k.1*s+s:=by ring
    by_cases hx:k.1*s<=2*m
    · have hx0:x0=k.1*s:=min_eq_right hx
      omega
    · have hx0:x0=2*m:=min_eq_left (_p (_b9.mp hx))
      have ha0:a=0:=by omega
      have t6:b<=2*m:=by dsimp only[b];omega
      calc
        a+b=b:=by rw[ha0,_b4]
        _ <= 2*m:=t6
        _ <= K*s:=j3
        _ <= (K+1)*s:=by rw[t7];exact Nat.le_add_right _ _
  have v5:(a:ℝ)+(b:ℝ)<=((K+1:ℕ):ℝ)*(s:ℝ):=by exact_mod_cast w6
  nlinarith [_as ((a:ℝ)-(b:ℝ))]
 have k3:∀ g:Vv (2*m) (2*m),(VB (W2 g):ℝ) <=1+(q0+∑ k:Fin K,max ((VB (q3 k g):ℝ)-q0) 0) +(q0+∑ k:Fin K,max ((VB (q2 k g):ℝ)-q0) 0):=by
  intro g
  have hcut:(VB (W2 g):ℝ) <=1+((_b.sup (fun k:Fin K=>VB (q3 k g)):ℕ):ℝ) +((_b.sup (fun k:Fin K=>VB (q2 k g)):ℕ):ℝ):=by
    exact_mod_cast YF m K q5 g
  have z8:∀ F:Fin K->ℕ,((_b.sup F:ℕ):ℝ)<=q0+∑ k:Fin K,max ((F k:ℝ)-q0) 0:=by
    intro F;have hne:(_b:Finset (Fin K)).Nonempty:=⟨⟨0,q5⟩,_g _⟩;rcases Finset.exists_mem_eq_sup _b hne F with ⟨k0,_,hk0⟩;rw[hk0]
    have t8:max ((F k0:ℝ)-q0) 0<=∑ k:Fin K,max ((F k:ℝ)-q0) 0:=_ao (f:=fun k:Fin K=>max ((F k:ℝ)-q0) 0)
        (fun k _=>le_max_right _ _) (_g k0)
    linarith [le_max_left ((F k0:ℝ)-q0) 0]
  linarith [z8 (fun k=>VB (q3 k g)),z8 (fun k=>VB (q2 k g))]
 have w5:∀ g:Vv (2*m) (2*m),0<=Vn (p n) g:=fun g =>_aT fun c _=>by split_ifs <;> linarith [hp0 n,hp1 n]
 have k1:∑ g:Vv (2*m) (2*m),Vn (p n) g=1:=by
  unfold Vn
  rw[← _aL (fun (_:Fin (2*m)×Fin (2*m)) (v:Bool)=>if v then p n else 1-p n)];simp
 have z9:W1 (a:=2*m) (b:=2*m) (p n) (fun g=>(VB (W2 g):ℝ)) <=1+2*q0+2*((K:ℝ)*(T'^4)⁻¹):=by
  have j6:W1 (a:=2*m) (b:=2*m) (p n) (fun g=>(VB (W2 g):ℝ)) <=W1 (a:=2*m) (b:=2*m) (p n) (fun g =>(1+2*q0) +(∑ k:Fin K,max ((VB (q3 k g):ℝ)-q0) 0) +(∑ k:Fin K,max ((VB (q2 k g):ℝ)-q0) 0)):=_y fun g _=>_h (by linarith [k3 g]) (w5 g)
  have t1:W1 (a:=2*m) (b:=2*m) (p n) (fun g =>(1+2*q0) +(∑ k:Fin K,max ((VB (q3 k g):ℝ)-q0) 0) +(∑ k:Fin K,max ((VB (q2 k g):ℝ)-q0) 0)) =(1+2*q0) +(∑ k:Fin K,W1 (a:=2*m) (b:=2*m) (p n) (fun g=>max ((VB (q3 k g):ℝ)-q0) 0)) +(∑ k:Fin K,W1 (a:=2*m) (b:=2*m) (p n) (fun g=>max ((VB (q2 k g):ℝ)-q0) 0)):=by
    unfold W1;simp_rw[mul_add,_5,← _an,k1,_aV,_x];have hs1:∑ g,∑ k:Fin K,Vn (p n) g*max ((VB (q3 k g):ℝ)-q0) 0 =∑ k:Fin K,∑ g,Vn (p n) g*max ((VB (q3 k g):ℝ)-q0) 0:=_6;have hs2:∑ g,∑ k:Fin K,Vn (p n) g*max ((VB (q2 k g):ℝ)-q0) 0 =∑ k:Fin K,∑ g,Vn (p n) g*max ((VB (q2 k g):ℝ)-q0) 0:=_6;rw[hs1,hs2]
  rw[t1] at j6
  have m0:∑ k:Fin K,W1 (a:=2*m) (b:=2*m) (p n) (fun g=>max ((VB (q3 k g):ℝ)-q0) 0) <=(K:ℝ)*(T'^4)⁻¹:=by
    calc
      _ <= ∑ _k:Fin K,(T'^4)⁻¹:=_y fun k _=>h6 k
      _ = (K:ℝ)*(T'^4)⁻¹:=by simp
  have t9:∑ k:Fin K,W1 (a:=2*m) (b:=2*m) (p n) (fun g=>max ((VB (q2 k g):ℝ)-q0) 0) <=(K:ℝ)*(T'^4)⁻¹:=by
    calc
      _ <= ∑ _k:Fin K,(T'^4)⁻¹:=_y fun k _=>h7 k
      _ = (K:ℝ)*(T'^4)⁻¹:=by simp
  linarith
 have h8:2*((K:ℝ)*(T'^4)⁻¹)<=1:=by
  rw[← _bm,← div_eq_mul_inv,_bQ (by positivity)]
  have hT2:T^2<=T'^2:=by dsimp only[T'];nlinarith only[q1]
  have h5:(100:ℝ)<=T'^2:=by dsimp only[T'];nlinarith only[hT]
  have hT4:T'^4=(T'^2)^2:=by ring
  nlinarith only[r5,hT2,h5,hT4,hT]
 have w7:80*_m (T'*_s T')+6<=100*_m (T*_s T):=by
  have z5:4<=_s T:=X8 hT
  have w9:T'*_s T'<=(11/10)^2*(T*_s T):=by
    have w3:_s T'<=_s T+1/T:=by
      have h1:_s (T'/T)<=T'/T-1:=Real.log_le_sub_one_of_pos (by positivity)
      rw[Real.log_div (by positivity) (_D q1)] at h1
      have h2:T'/T-1=1/T:=by dsimp only[T'];field_simp[_D q1];ring
      linarith only[h1,h2]
    have h1T:1/T<=(1/100)*_s T:=by
      have:1/T<=1/100:=by rw[_aK q1 (by norm_num)];linarith only[hT]
      linarith only[this,z5]
    have k9:T'<=(11/10)*T:=by dsimp only[T'];linarith only[hT]
    have v2:_s T'<=(11/10)*_s T:=by linarith only[w3,h1T,z5]
    have v1:0<=_s T':=Real.log_nonneg (by dsimp only[T'];linarith only[hT])
    have t0:=_aN k9 v2 v1 (by linarith only[q1])
    linarith only[t0,show (11/10)*T*((11/10)*_s T)=(11/10)^2*(T*_s T) by ring]
  have r8:_m (T'*_s T')<=(11/10)*_m (T*_s T):=by
    calc
      _m (T'*_s T')
        <= _m ((11/10)^2*(T*_s T)):=_aS w9
      _ = (11/10)*_m (T*_s T):=by
         rw[Real.sqrt_mul (by norm_num),_bg (by norm_num)]
  have v6:10<=_m (T*_s T):=by
    have r6:(100:ℝ)<=T*_s T:=by nlinarith only[hT,z5]
    rw[Real.le_sqrt (by norm_num) (by linarith only[r6])];linarith only[r6]
  linarith only[r8,v6]
 dsimp only[q0] at z9;linarith only[z9,h8,w7]
lemma X9 {x:ℝ} (hx:0<=x) (n:ℕ):_m (x^n)=(_m x)^n:=by
 induction n with
 | zero=>simp
 | succ k ih=>rw[pow_succ,pow_succ,Real.sqrt_mul (_by hx k),ih]
theorem ZQ
  {Vy Vx:ℝ->ℝ}
  (hell_nn:∀ T,0<=T->0<=Vy T)
  (hell_mono:∀ S T,0<=S->S<=T->Vy S<=Vy T)
  (hell_super:∀ S T,0<=S->0<=T->Vy S+Vy T<=Vy (S+T))
  (hell_le_lam:∀ T,0<=T->2*Vy T<=Vx T)
  (hlam_le:∀ T,0<=T->Vx T<=2*T)
  (hlemmaR:∀ T,100000<=T->Vy (2*T)<=2*Vy T+100*_m (T*_s T))
  (hprop61:∃ cB TB:ℝ,0<cB/\2<=TB /\
    ∀ T,TB<=T->2*Vy T<=Vx T-cB*T/_s T):
  ∃ c21:ℝ,0<=c21/\c21<1/\∀ T:ℝ,0<=T->Vy T<=c21*T:=by
 let E:Set ℝ:={r:ℝ | ∃ T:ℝ,0<T/\r=Vy T/T}
 have k1:E.Nonempty:=⟨Vy 1/1,1,zero_lt_one,rfl⟩
 have z3:BddAbove E:=by
  refine ⟨1,?_⟩
  rintro r ⟨T,hT,rfl⟩
  rw[_bQ hT];linarith [hell_le_lam T (_p hT),hlam_le T (_p hT)]
 let c21:=sSup E
 have h9:0<=c21:=_ak (_a8 (hell_nn 1 _aI) _aI)
  (le_csSup z3 ⟨1,zero_lt_one,rfl⟩)
 have z1:∀ T:ℝ,0<=T->Vy T<=c21*T:=by
  intro T hT
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have h0:Vy 0=0:=le_antisymm (by linarith [hell_le_lam 0 _X,hlam_le 0 _X]) (hell_nn 0 _X)
    simp[h0]
  · exact (_aj hTpos).mp (le_csSup z3 ⟨T,hTpos,rfl⟩)
 have q2:∀ (q:ℕ) (S:ℝ),0<=S->(q:ℝ)*Vy S<=Vy ((q:ℝ)*S):=by
  intro q S hS
  induction q with
  | zero=>simp[hell_nn 0 _X]
  | succ k ih =>
    push_cast;have v3:=hell_super ((k:ℝ)*S) S (_Q (_B k) hS) hS
    have heq:(k:ℝ)*S+S=((k:ℝ)+1)*S:=by ring
    rw[heq] at v3;linarith
 have h7:∀ T:ℝ,100000<=T->c21<=Vy T/T+600*_m (_s T/T):=by
  intro T hT
  have q0:0<T:=by linarith
  have v7:4<=_s T:=X8 hT
  have v2:∀ k:ℕ,Vy ((2:ℝ)^k*T)/((2:ℝ)^k*T) <=Vy T/T+50*_m (_s T/T) *∑ j∈_n k,_m ((j:ℝ)+1)/(_m 2)^j:=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih =>
     have q5:(0:ℝ)<(2:ℝ)^k:=by positivity
     have w0:100000<=(2:ℝ)^k*T:=by
      have:(1:ℝ)<=(2:ℝ)^k:=one_le_pow₀ (by norm_num)
      nlinarith
     have hR:=hlemmaR ((2:ℝ)^k*T) w0
     have q1:(2:ℝ)^(k+1)*T=2*((2:ℝ)^k*T):=by rw[pow_succ];ring
     rw[q1]
     have w8:Vy (2*((2:ℝ)^k*T))/(2*((2:ℝ)^k*T)) <=Vy ((2:ℝ)^k*T)/((2:ℝ)^k*T) +50*_m ((2:ℝ)^k*T*_s ((2:ℝ)^k*T))/((2:ℝ)^k*T):=by
      have z0:0<2*((2:ℝ)^k*T):=by positivity
      have h1:=_3 hR (_p z0)
      have h2:(2*Vy ((2:ℝ)^k*T)+100*_m ((2:ℝ)^k*T*_s ((2:ℝ)^k*T))) /(2*((2:ℝ)^k*T)) =Vy ((2:ℝ)^k*T)/((2:ℝ)^k*T) +50*_m ((2:ℝ)^k*T*_s ((2:ℝ)^k*T))/((2:ℝ)^k*T):=by
       field_simp[_D q5,_D q0];ring
      linarith
     have q3:_s ((2:ℝ)^k*T)<=((k:ℝ)+1)*_s T:=by
      rw[Real.log_mul (_D q5) (_D q0),Real.log_pow]
      have k9:_s 2<=1:=by
       rw[_b0 (by norm_num)]
       linarith [_aQ (1:ℝ)]
      nlinarith [_B (α:=ℝ) k]
     have q8:_m ((2:ℝ)^k*T*_s ((2:ℝ)^k*T))/((2:ℝ)^k*T) <=_m (_s T/T)*(_m ((k:ℝ)+1)/(_m 2)^k):=by
      have h1:(2:ℝ)^k*T*_s ((2:ℝ)^k*T) <=(2:ℝ)^k*T*(((k:ℝ)+1)*_s T):=_h q3 (by positivity)
      have h2:=_aS h1
      have w4:_m ((2:ℝ)^k*T*(((k:ℝ)+1)*_s T))/((2:ℝ)^k*T) =_m (_s T/T)*(_m ((k:ℝ)+1)/(_m 2)^k):=by
       have v5:_m ((2:ℝ)^k)=(_m 2)^k:=X9 (by norm_num) k
       have z5:(_m 2)^k*(_m 2)^k=(2:ℝ)^k:=by
        rw[← mul_pow,Real.mul_self_sqrt (by norm_num)]
       have z4:_m T*_m T=T:=Real.mul_self_sqrt (_p q0)
       have k7:(_m 2)^k≠0:=pow_ne_zero k (_D (_bx.mpr (by norm_num)))
       have k6:_m T≠0:=_D (_bx.mpr q0)
       have z9:_m ((2:ℝ)^k)/(2:ℝ)^k=1/(_m 2)^k:=by
        rw[v5,← z5];field_simp[k7]
       have v0:_m T/T=1/_m T:=by
        nth_rw 2 [← z4];field_simp[k6]
       rw[Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_div (by linarith)]
       calc
        _m ((2:ℝ)^k)*_m T*(_m ((k:ℝ)+1)*_m (_s T))/((2:ℝ)^k*T)
         = (_m ((2:ℝ)^k)/(2:ℝ)^k)*(_m T/T) *(_m ((k:ℝ)+1)*_m (_s T)):=by ring
        _ = (1/(_m 2)^k)*(1/_m T) *(_m ((k:ℝ)+1)*_m (_s T)):=by rw[z9,v0]
        _ = _m (_s T)/_m T*(_m ((k:ℝ)+1)/(_m 2)^k):=by ring
      exact (_3 h2 (by positivity)).trans (_bi w4)
     have h50:50*_m ((2:ℝ)^k*T*_s ((2:ℝ)^k*T))/((2:ℝ)^k*T) <=50*_m (_s T/T)*(_m ((k:ℝ)+1)/(_m 2)^k):=by
      have hm:=_h q8 (by norm_num:(0:ℝ)<=50)
      linarith only[hm,show 50*(_m ((2:ℝ)^k*T*_s ((2:ℝ)^k*T))/((2:ℝ)^k*T)) =50*_m ((2:ℝ)^k*T*_s ((2:ℝ)^k*T))/((2:ℝ)^k*T) by ring,show 50*(_m (_s T/T)*(_m ((k:ℝ)+1)/(_m 2)^k)) =50*_m (_s T/T)*(_m ((k:ℝ)+1)/(_m 2)^k) by ring]
     rw[Finset.sum_range_succ,mul_add];linarith only[q1,ih,w8,h50]
  have q6:∀ k:ℕ,∑ j∈_n k,_m ((j:ℝ)+1)/(_m 2)^j<=12:=by
    intro k
    have v1:∀ j:ℕ,_m ((j:ℝ)+1)/(_m 2)^j<=_m 2*(7/8:ℝ)^j:=by
     intro j
     have j0:1+(j:ℝ)*(1/2)<=(3/2:ℝ)^j:=by
      have:=one_add_mul_le_pow (show (-2:ℝ)<=1/2 by norm_num) j
      have h32:(1:ℝ)+1/2=3/2:=by norm_num
      rw[h32] at this;exact this
     have hj1:(j:ℝ)+1<=2*(3/2:ℝ)^j:=by linarith
     have v4:_m ((j:ℝ)+1)<=_m 2*(_m (3/2))^j:=by
      calc
       _m ((j:ℝ)+1)<=_m (2*(3/2:ℝ)^j):=_aS hj1
       _ = _m 2*(_m (3/2))^j:=by
         rw[Real.sqrt_mul (by norm_num),X9 (by norm_num)]
     have w6:_m (3/2)/_m 2<=7/8:=by
      rw[← Real.sqrt_div (by norm_num),show (3/2:ℝ)/2=3/4 by norm_num,Real.sqrt_le_iff]
      constructor <;> norm_num
     have z7:(_m (3/2))^j/(_m 2)^j<=(7/8:ℝ)^j:=by
      rw[← div_pow];exact _ad (by positivity) w6 j
     calc
      _m ((j:ℝ)+1)/(_m 2)^j
       <= (_m 2*(_m (3/2))^j)/(_m 2)^j:=_3 v4 (by positivity)
      _ = _m 2*((_m (3/2))^j/(_m 2)^j):=by ring
      _ <= _m 2*(7/8:ℝ)^j:=_h z7 (_aO _)
    calc
     ∑ j∈_n k,_m ((j:ℝ)+1)/(_m 2)^j
      <= ∑ j∈_n k,_m 2*(7/8:ℝ)^j:=_y fun j _=>v1 j
     _ = _m 2*((1-(7/8:ℝ)^k)/(1-7/8)):=by
       rw[← _x,geom_sum_eq (by norm_num:(7/8:ℝ)≠1)]
       congr 1;ring
     _ <= _m 2*8:=by
       refine _h ?_ (_aO _)
       have z6:0<=(7/8:ℝ)^k:=by positivity
       have w9:(1-7/8:ℝ)=1/8:=by norm_num
       rw[w9];linarith only[z6]
     _ <= 12:=by
       have:_m 2<=3/2:=by rw[Real.sqrt_le_iff];constructor <;> norm_num
       linarith
  refine csSup_le k1 ?_
  rintro r ⟨S,hS_pos,rfl⟩
  have k3:∀ k:ℕ,(1-S/((2:ℝ)^k*T))*(Vy S/S)<=Vy T/T+600*_m (_s T/T):=by
    intro k;let q:=_bb ((2:ℝ)^k*T/S)
    have w7:(q:ℝ)*S<=(2:ℝ)^k*T:=by
     have:=_bv (show 0<=(2:ℝ)^k*T/S by positivity)
     exact (_aq hS_pos).mp this
    have k5:(2:ℝ)^k*T-S<(q:ℝ)*S:=by
     have:=_aX ((2:ℝ)^k*T/S);have h1:=(div_lt_iff₀ hS_pos).mp this;linarith
    have h1:(q:ℝ)*Vy S<=Vy ((2:ℝ)^k*T):=(q2 q S (_p hS_pos)).trans (hell_mono _ _ (by positivity) w7)
    have h2:((q:ℝ)*S/((2:ℝ)^k*T))*(Vy S/S) <=Vy ((2:ℝ)^k*T)/((2:ℝ)^k*T):=by
     have heq:((q:ℝ)*S/((2:ℝ)^k*T))*(Vy S/S)=(q:ℝ)*Vy S/((2:ℝ)^k*T):=by
      field_simp[_D hS_pos]
     rw[heq];exact _3 h1 (by positivity)
    have h3:1-S/((2:ℝ)^k*T)<=(q:ℝ)*S/((2:ℝ)^k*T):=by
     have z8:(0:ℝ)<(2:ℝ)^k*T:=by positivity
     rw[_aq z8]
     have:(1-S/((2:ℝ)^k*T))*((2:ℝ)^k*T)=(2:ℝ)^k*T-S:=by
      field_simp[_D z8]
     linarith
    have h4:=_w h3 (_a8 (hell_nn S (_p hS_pos)) (_p hS_pos))
    have h5:Vy ((2:ℝ)^k*T)/((2:ℝ)^k*T)<=Vy T/T+600*_m (_s T/T):=by
     have v6:=_h (q6 k) (show 0<=50*_m (_s T/T) by positivity)
     linarith only[v2 k,v6]
    linarith only[h4,h2,h5]
  have q7:Tendsto (fun k:ℕ=>(2:ℝ)^k) atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have q9:Tendsto (fun k:ℕ=>(1-S/((2:ℝ)^k*T))*(Vy S/S))
     atTop (𝓝 (Vy S/S)):=by
    have h0:Tendsto (fun k:ℕ=>S/((2:ℝ)^k*T)) atTop (𝓝 0):=by
     have w9:Tendsto (fun k:ℕ=>(2:ℝ)^k*T) atTop atTop:=Filter.Tendsto.atTop_mul_const q0 q7
     simpa[div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp w9).const_mul S
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub h0).mul_const (Vy S/S)
  exact le_of_tendsto q9 (Eventually.of_forall k3)
 rcases hprop61 with ⟨cB,TB,hcB_pos,hTB_ge2,h61⟩;let u:ℝ:=max 40 (max TB (24*(2400/cB)^2+1));have w3:40<=u:=le_max_left _ _;have k2:TB<=u:=_ak (le_max_left _ _) (le_max_right _ _);have k8:24*(2400/cB)^2+1<=u:=_ak (le_max_right _ _) (le_max_right _ _);let T:=_f u
 have q4:100000<=T:=by
  have h1:=_bq (show 0<=u by linarith only[w3]) 5
  simp[Finset.sum_range_succ,_o] at h1
  have hu2:(1600:ℝ)<=u^2:=by nlinarith only[w3]
  have hu4:(100000:ℝ)<=u^4/24:=by
    have:u^4=(u^2)^2:=by ring
    nlinarith only[hu2,this]
  have hu3:(0:ℝ)<=u^3:=by positivity
  dsimp only[T];linarith only[h1,w3,hu2,hu3,hu4]
 have z2:TB<=T:=_ak k2 (_ak (by linarith) (_aQ u))
 have w1:_s T=u:=Real.log_exp u;have q0:0<T:=_aG u;have h1:=h7 T q4;have h2:=h61 T z2;have h3:=hlam_le T (_p q0)
 have h8:2*(1-c21)>=cB/u-1200*_m (u/T):=by
  have h1':c21*T<=Vy T+600*_m (u/T)*T:=by
    have hm:=_w h1 (_p q0);rw[w1] at hm
    have heq:(Vy T/T+600*_m (u/T))*T=Vy T+600*_m (u/T)*T:=by
     field_simp[_D q0]
    linarith
  rw[w1] at h2
  have hdiv:2*(1-c21)*T>=(cB/u-1200*_m (u/T))*T:=by
    have heq:cB*T/u=(cB/u)*T:=by ring
    linarith
  nlinarith
 have w5:1200*_m (u/T)<=cB/(2*u):=by
  have v8:u^4/24<=T:=by
    have h:=_bq (show 0<=u by linarith) 5
    simp[Finset.sum_range_succ,_o] at h;dsimp only[T];nlinarith
  have w2:0<u:=by linarith
  have hsq:u/T<=(cB/(2400*u))^2:=by
    rw[_aj q0]
    have h4:(2400/cB)^2*24<=u:=by linarith
    have h5:u<=(cB/(2400*u))^2*(u^4/24):=by
     have k4:(cB/(2400*u))^2*(u^4/24)=u*(u/(24*(2400/cB)^2)):=by
      field_simp[_D hcB_pos,_D w2]
     rw[k4]
     have hge1:1<=u/(24*(2400/cB)^2):=by
      rw[one_le_div (by positivity)];linarith
     nlinarith
    have h6:=_h v8 (_as (cB/(2400*u)));linarith
  have hsr:_m (u/T)<=cB/(2400*u):=(_aS hsq).trans (_bi (_bg (by positivity)))
  have v6:=_h hsr (by norm_num:(0:ℝ)<=1200)
  have heq:1200*(cB/(2400*u))=cB/(2*u):=by ring
  linarith
 have k0:c21<1:=by
  have z8:0<cB/(2*u):=by positivity
  have v9:cB/u-cB/(2*u)=cB/(2*u):=by ring
  linarith only[h8,w5,v9,z8]
 exact ⟨c21,h9,k0,z1⟩
theorem Zi
  {Vy:ℝ->ℝ} {Vw:ℕ->ℝ}
  (hμ_def:∀ n:ℕ,Vw n=(∑ σ:_e (Fin n),(VB (WX σ):ℝ))/(_o n:ℝ))
  {c21:ℝ} (hc_nn:0<=c21) (hc_lt:c21<1)
  (hell_le:∀ T:ℝ,0<=T->Vy T<=c21*T)
  (hdepois:∀ n:ℕ,2<=n->|Vy (_m (n:ℝ))-Vw n|<=16)
  (hmain:∀ ε:ℝ,0<ε ->Tendsto (fun k:ℕ =>((Set.ncard {σ:_e (Fin ⌈(1+ε)*(k:ℝ)^2/4⌉₊) |
     ∀ τ:_e (Fin k),∃ f:Fin k->Fin ⌈(1+ε)*(k:ℝ)^2/4⌉₊,StrictMono f/\∀ i j,τ i<τ j↔σ (f i)<σ (f j)}:ℕ):ℝ) /
    ((⌈(1+ε)*(k:ℝ)^2/4⌉₊).factorial:ℝ)) atTop (𝓝 1)):
  False:=by
 let ε:ℝ:=1-c21
 have hε_pos:0<ε:=by dsimp only[ε];linarith
 let r:ℝ:=c21*_m (1+ε);have z4:0<=r:=_Q hc_nn (_aO _)
 have z5:r<1:=by
  have hsq:r^2<1:=by
   dsimp only[r,ε]
   rw[mul_pow,_bh (by linarith)]
   have z7:1-c21^2*(1+(1-c21))=(1-c21)*(1+c21*(1-c21)):=by ring
   have hpos:0<(1-c21)*(1+c21*(1-c21)):=_ce (by linarith) (by nlinarith)
   linarith
  nlinarith
 have q3:=(hmain ε hε_pos).comp (show Tendsto (fun m:ℕ=>2*m) atTop atTop from
  Filter.tendsto_atTop_atTop.mpr fun b=>⟨b,fun m hm=>by omega⟩)
 have q5:∀ m:ℕ,2<=m ->
   let n:=⌈(1+ε)*((2*m:ℕ):ℝ)^2/4⌉₊
   ((Set.ncard {σ:_e (Fin n) |
    ∀ τ:_e (Fin (2*m)),∃ f:Fin (2*m)->Fin n,StrictMono f/\∀ i j,τ i<τ j↔σ (f i)<σ (f j)}:ℕ):ℝ) /
   (n.factorial:ℝ)<=r+17/(m:ℝ):=by
  intro m hm n
  have q0:(0:ℝ)<(m:ℝ):=_G.mpr (by omega)
  have q2:(1+ε)*((2*m:ℕ):ℝ)^2/4=(1+ε)*(m:ℝ)^2:=by
   push_cast;ring
  have q8:2<=n:=by
   have h1:(2:ℝ)<=(1+ε)*(m:ℝ)^2:=by
    have hm2:(2:ℝ)<=(m:ℝ):=by exact_mod_cast hm
    nlinarith
   have h2:(2:ℝ)<=(n:ℝ):=by
    dsimp only[n];rw[q2];exact h1.trans (_aY _)
   exact_mod_cast h2
  have z6:(n:ℝ)<=(1+ε)*(m:ℝ)^2+1:=by
   dsimp only[n];rw[q2]
   exact _p (_bl (by positivity))
  have z3:_m (n:ℝ)<=_m (1+ε)*(m:ℝ)+1:=by
   have q6:(n:ℝ)<=(_m (1+ε)*(m:ℝ)+1)^2:=by
    rw[add_sq,mul_pow,_bh (by linarith)]
    nlinarith [_aO (1+ε)]
   exact (_aS q6).trans (_bi (_bg (by positivity)))
  have hμ_bound:Vw n<=r*(m:ℝ)+17:=by
   have h1:=(abs_le.mp (hdepois n q8)).1;have h2:=hell_le (_m (n:ℝ)) (_aO _)
   have h3:c21*_m (n:ℝ)<=r*(m:ℝ)+1:=by
    dsimp only[r];nlinarith
   linarith
  let U:Set (_e (Fin n)):={σ | ∀ τ:_e (Fin (2*m)),∃ f:Fin (2*m)->Fin n,StrictMono f/\∀ i j,τ i<τ j↔σ (f i)<σ (f j)}
  have q7:U⊆{σ:_e (Fin n) | m<=VB (WX σ)}:=by
   intro σ hσ;rcases hσ (Vf m) with ⟨f,hf_mono,hfy⟩
   exact Wh.mpr ⟨fun i=>((f i).1,(σ (f i)).1),fun i=>_d.mpr ⟨f i,_g _,rfl⟩,fun i j hij=>hf_mono hij,fun i j=>hfy i j⟩
  have z1:(Set.ncard U:ℝ)*(m:ℝ)<=∑ σ:_e (Fin n),(VB (WX σ):ℝ):=by
   classical
   have hnc:Set.ncard U<=(_b.filter (fun σ:_e (Fin n)=>m<=VB (WX σ))).card:=by
    rw[← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun σ hσ=>?_) (Set.toFinite _)
    simp only[Finset.coe_filter,Set.mem_ofPred_eq];exact ⟨_g σ,q7 hσ⟩
   calc
    (Set.ncard U:ℝ)*(m:ℝ)
     <= ((_b.filter (fun σ:_e (Fin n)=>m<=VB (WX σ))).card:ℝ)*(m:ℝ):=_w (_a7.mpr hnc) (_p q0)
    _ = ∑ _σ∈_b.filter (fun σ:_e (Fin n)=>m<=VB (WX σ)),(m:ℝ):=by
      simp
    _ <= ∑ σ∈_b.filter (fun σ:_e (Fin n)=>m<=VB (WX σ)),(VB (WX σ):ℝ):=_y fun σ hσ=>_a7.mpr (_a.mp hσ).2
    _ <= ∑ σ:_e (Fin n),(VB (WX σ):ℝ):=_S (_a3 _) fun _ _ _=>_B _
  have q1:(0:ℝ)<(n.factorial:ℝ):=_G.mpr (_ah n)
  have z0:((Set.ncard U:ℕ):ℝ)/(n.factorial:ℝ)<=Vw n/(m:ℝ):=by
   rw[hμ_def n,div_div,_aK q1 (_ce q1 q0)];nlinarith
  have q9:Vw n/(m:ℝ)<=r+17/(m:ℝ):=by
   rw[_aj q0]
   have heq:(r+17/(m:ℝ))*(m:ℝ)=r*(m:ℝ)+17:=by field_simp[_D q0]
   linarith
  exact z0.trans q9
 have z2:(1:ℝ)<=r:=by
  have h0:Tendsto (fun m:ℕ=>(17:ℝ)/(m:ℝ)) atTop (𝓝 0):=by
   simpa[div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (17:ℝ)
  have q4:Tendsto (fun m:ℕ=>r+17/(m:ℝ)) atTop (𝓝 r):=by
   simpa using (tendsto_const_nhds (x:=r)).add h0
  refine le_of_tendsto_of_tendsto q3 q4 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  exact q5 m hm
 linarith
theorem Wa
  {Vy:ℝ->ℝ}
  (hgrid_emb:∀ {a b a' b':ℕ} (φ:Fin a'×Fin b' ↪ Fin a×Fin b) (p:ℝ) (G:Vv a' b'->ℝ),W1 (a:=a) (b:=b) p (fun g=>G (fun c=>g (φ c)))=W1 (a:=a') (b:=b') p G)
  (htend:∀ {M:ℕ->ℕ} {p:ℕ->ℝ} {T:ℝ},0<=T ->Tendsto (fun k=>(M k:ℝ)) atTop atTop ->(∀ᶠ k in atTop,0<=p k)->(∀ᶠ k in atTop,p k<1) ->Tendsto (fun k=>(M k:ℝ)^2*p k) atTop (𝓝 (T^2)) ->Tendsto (fun k=>W1 (a:=M k) (b:=M k) (p k) (fun g=>(VB (W2 g):ℝ)))
      atTop (𝓝 (Vy T)))
  {T δ:ℝ} (hT:0<=T) (hδ:0<=δ):
  Vy (T+δ)<=Vy T+(2*T*δ+δ^2):=by
 let p:ℕ->ℝ:=fun k=>if k<=1 then 0 else 1/((k:ℝ)^2)
 let M₁':ℕ->ℕ:=fun k=>_al (T*(k:ℝ))+Nat.sqrt k+1
 let M₂':ℕ->ℕ:=fun k=>_al ((T+δ)*(k:ℝ))+Nat.sqrt k+1
 have q8:∀ k,M₁' k<=M₂' k:=fun k =>Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.ceil_mono (_w (by linarith) (_B k))) _) 1
 have q3:Tendsto (fun k:ℕ=>(Nat.sqrt k:ℝ)/(k:ℝ)) atTop (𝓝 0):=by
  refine squeeze_zero_norm' (a:=fun k:ℕ=>(Nat.sqrt k:ℝ)⁻¹) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw[_bI,_at (by positivity)]
    have z3:(0:ℝ)<(Nat.sqrt k:ℝ):=_G.mpr (Nat.sqrt_pos.mpr (by omega))
    have q0:(0:ℝ)<(k:ℝ):=_G.mpr (by omega)
    rw[_aj q0,inv_mul_eq_div,_aq z3];exact_mod_cast Nat.sqrt_le k
  · refine tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_atTop.mpr fun b=>?_)
    refine ⟨(_al (max b 0))^2,fun k hk=>?_⟩
    have h1:_al (max b 0)<=Nat.sqrt k:=Nat.le_sqrt.mpr (by simpa[sq] using hk)
    exact (le_max_left b 0).trans ((_aY (max b 0)).trans (_a7.mpr h1))
 have q2:∀ {X:ℝ},Tendsto (fun k:ℕ=>((_al (X*(k:ℝ))+Nat.sqrt k+1:ℕ):ℝ)) atTop atTop:=by
  intro X
  refine tendsto_atTop_mono (f:=fun k:ℕ=>(Nat.sqrt k:ℝ)) (fun k=>?_)
    (Filter.tendsto_atTop_atTop.mpr fun b=>?_)
  · push_cast;linarith [_B (α:=ℝ) (_al (X*(k:ℝ)))]
  · refine ⟨(_al (max b 0))^2,fun k hk=>?_⟩
    have h1:_al (max b 0)<=Nat.sqrt k:=Nat.le_sqrt.mpr (by simpa[sq] using hk)
    exact (le_max_left b 0).trans ((_aY (max b 0)).trans (_a7.mpr h1))
 have q1:∀ {X:ℝ} (hX:0<=X),Tendsto (fun k:ℕ=>((_al (X*(k:ℝ))+Nat.sqrt k+1:ℕ):ℝ)^2*p k) atTop (𝓝 (X^2)):=by
  intro X hX
  have h1:Tendsto (fun k:ℕ=>((_al (X*(k:ℝ))+Nat.sqrt k+1:ℕ):ℝ)/(k:ℝ)) atTop (𝓝 X):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun k:ℕ=>X+(Nat.sqrt k:ℝ)/(k:ℝ)+2/(k:ℝ)) atTop (𝓝 X) by
        have h2:Tendsto (fun k:ℕ=>(2:ℝ)/(k:ℝ)) atTop (𝓝 0):=by
         simpa[div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2:ℝ)
        simpa using ((tendsto_const_nhds (x:=X)).add q3).add h2) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have q0:(0:ℝ)<(k:ℝ):=_G.mpr (by omega)
      rw[_aq q0];push_cast;linarith [_aY (X*(k:ℝ)),_B (α:=ℝ) (Nat.sqrt k)]
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have q0:(0:ℝ)<(k:ℝ):=_G.mpr (by omega)
      rw[_aj q0];push_cast;have hlt:=_bl (_Q hX (_p q0))
      have heq:(X+(Nat.sqrt k:ℝ)/(k:ℝ)+2/(k:ℝ))*(k:ℝ) =X*(k:ℝ)+(Nat.sqrt k:ℝ)+2:=by field_simp[_D q0]
      linarith
  refine (h1.pow 2).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have z0:¬ k<=1:=by omega
  dsimp only[p];rw[_ac z0,div_pow];ring
 have hp0:∀ᶠ k in atTop,0<=p k:=Eventually.of_forall fun k=>by dsimp only[p];split_ifs <;> positivity
 have hp1:∀ᶠ k in atTop,p k<1:=by
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  dsimp only[p];rw[_ac (by omega),div_lt_one (by positivity)]
  have hk2:(2:ℝ)<=(k:ℝ):=by exact_mod_cast hk
  nlinarith
 have z5:=htend hT (q2 (X:=T)) hp0 hp1 (q1 hT)
 have z4:=htend (by linarith:0<=T+δ) (q2 (X:=T+δ)) hp0 hp1 (q1 (by linarith))
 have q4:Tendsto (fun k=>((M₂' k:ℝ)^2-(M₁' k:ℝ)^2)*p k) atTop (𝓝 (2*T*δ+δ^2)):=by
  have q7:=(q1 (by linarith:0<=T+δ)).sub (q1 hT)
  have heq:(T+δ)^2-T^2=2*T*δ+δ^2:=by ring
  rw[heq] at q7
  exact q7.congr fun k=>by ring
 refine le_of_tendsto_of_tendsto z4 (z5.add q4) ?_
 filter_upwards [Filter.eventually_ge_atTop 2] with k hk
 have hpk0:0<=p k:=by dsimp only[p];split_ifs <;> positivity
 have hpk1:p k<=1:=by
  dsimp only[p];rw[_ac (by omega),_bQ (by positivity)]
  have hk2:(2:ℝ)<=(k:ℝ):=by exact_mod_cast hk
  nlinarith
 let φ:Fin (M₁' k)×Fin (M₁' k) ↪ Fin (M₂' k)×Fin (M₂' k):=⟨fun c=>(⟨c.1.1,_E c.1.isLt (q8 k)⟩,⟨c.2.1,_E c.2.isLt (q8 k)⟩),fun c₁ c₂ h=>_ax (_K (Fin.mk.inj (_C h).1)) (_K (Fin.mk.inj (_C h).2))⟩
 let Out:Finset (Fin (M₂' k)×Fin (M₂' k)):=_b.filter (fun c=>¬ (c.1.1<M₁' k/\c.2.1<M₁' k))
 have hpt:∀ g:Vv (M₂' k) (M₂' k),(VB (W2 g):ℝ)<=(VB (W2 (fun c=>g (φ c))):ℝ) +∑ c∈Out,if g c=true then (1:ℝ) else 0:=by
  intro g
  have z9:VB (W2 g)<=VB (W2 (fun c=>g (φ c)))+(Out.filter (fun c=>g c=true)).card:=by
    refine (YE (P:=W2 (fun c=>g (φ c))) (Q:=W2 g)).trans (Nat.add_le_add_left ?_ _)
    have q7:W2 g \ W2 (fun c=>g (φ c))⊆(Out.filter (fun c=>g c=true)).image (fun c=>(c.1.1,c.2.1)):=by
      intro q hq;rcases _R.mp hq with ⟨hqg,hqnot⟩;rcases _d.mp hqg with ⟨⟨cx,cy⟩,hcfilt,rfl⟩;have hgt:g (cx,cy)=true:=(_a.mp hcfilt).2
      have z8:¬ (cx.1<M₁' k/\cy.1<M₁' k):=by
        intro ⟨hx1,hy1⟩;apply hqnot
        refine _d.mpr ⟨(⟨cx.1,hx1⟩,⟨cy.1,hy1⟩),_a.mpr ⟨_g _,?_⟩,rfl⟩
        have hφeq:φ (⟨cx.1,hx1⟩,⟨cy.1,hy1⟩)=(cx,cy):=_ax (_K rfl) (_K rfl);dsimp only;rwa[hφeq]
      exact _d.mpr ⟨(cx,cy),_a.mpr ⟨_a.mpr ⟨_g _,z8⟩,hgt⟩,rfl⟩
    exact (_2 q7).trans _br
  rw[_aD];exact_mod_cast z9
 have z1:∀ g:Vv (M₂' k) (M₂' k),0<=Vn (p k) g:=fun g =>_aT fun c _=>by split_ifs <;> linarith
 have z7:∀ c:Fin (M₂' k)×Fin (M₂' k),W1 (a:=M₂' k) (b:=M₂' k) (p k) (fun g=>if g c=true then (1:ℝ) else 0)=p k:=by
  intro c
  let φc:Fin 1×Fin 1 ↪ Fin (M₂' k)×Fin (M₂' k):=⟨fun _=>c,fun x y _=>_ax (_K (by omega)) (_K (by omega))⟩
  have h1:=hgrid_emb φc (p k) (fun g:Vv 1 1=>if g (0,0)=true then (1:ℝ) else 0)
  change W1 (a:=M₂' k) (b:=M₂' k) (p k) (fun g=>if g c=true then (1:ℝ) else 0) =W1 (a:=1) (b:=1) (p k) (fun g=>if g (0,0)=true then (1:ℝ) else 0) at h1
  rw[h1];unfold W1 Vn
  rw[show (_b:Finset (Vv 1 1))={fun _=>true,fun _=>false} by
    ext g;simp only[_g,_aa,_O,true_iff]
    cases h:g (0,0)
    · right;ext ⟨i,j⟩;fin_cases i;fin_cases j;exact h
    · left;ext ⟨i,j⟩;fin_cases i;fin_cases j;exact h]
  rw[Finset.sum_pair (fun h=>by have:=congrFun h (0,0);simp at this)]
  simp
 have q5:(Out.card:ℝ)=(M₂' k:ℝ)^2-(M₁' k:ℝ)^2:=by
  let In:Finset (Fin (M₂' k)×Fin (M₂' k)):=_b.filter (fun c=>c.1.1<M₁' k/\c.2.1<M₁' k)
  have q6:In.card=M₁' k*M₁' k:=by
    have h1:In=_b.image φ:=by
      ext ⟨cx,cy⟩;simp only[In,_a,_g,true_and,_d];constructor
      · rintro ⟨hx,hy⟩;exact ⟨(⟨cx.1,hx⟩,⟨cy.1,hy⟩),_ax (_K rfl) (_K rfl)⟩
      · rintro ⟨⟨a,b⟩,h⟩
        have h1:=(_C h).1;have h2:=(_C h).2;rw[← h1,← h2];exact ⟨a.isLt,b.isLt⟩
    rw[h1,_N _ φ.injective];simp
  have z6:Disjoint In Out:=_ay.mpr fun c h1 h2 =>(_a.mp h2).2 (_a.mp h1).2
  have q9:In∪Out=_b:=by
    ext c;simp only[In,Out,_aM,_a,_g,true_and];tauto
  have z2:In.card+Out.card=M₂' k*M₂' k:=by
    rw[← _a0 z6,q9];simp
  have w0:(M₁' k:ℝ)*(M₁' k:ℝ)+(Out.card:ℝ)=(M₂' k:ℝ)*(M₂' k:ℝ):=by
    rw[q6] at z2;exact_mod_cast z2
  linarith [sq (M₁' k:ℝ),sq (M₂' k:ℝ)]
 calc
  W1 (a:=M₂' k) (b:=M₂' k) (p k) (fun g=>(VB (W2 g):ℝ))
    <= W1 (a:=M₂' k) (b:=M₂' k) (p k) (fun g=>(VB (W2 (fun c=>g (φ c))):ℝ) +∑ c∈Out,if g c=true then (1:ℝ) else 0):=_y fun g _=>_h (hpt g) (z1 g)
  _ = W1 (a:=M₁' k) (b:=M₁' k) (p k) (fun g=>(VB (W2 g):ℝ)) +∑ c∈Out,W1 (a:=M₂' k) (b:=M₂' k) (p k) (fun g=>if g c=true then (1:ℝ) else 0):=by
      unfold W1;simp_rw[mul_add,_5,_x];rw[_6];congr 1
      exact hgrid_emb φ (p k) (fun g=>(VB (W2 g):ℝ))
  _ = W1 (a:=M₁' k) (b:=M₁' k) (p k) (fun g=>(VB (W2 g):ℝ)) +((M₂' k:ℝ)^2-(M₁' k:ℝ)^2)*p k:=by
      simp_rw[z7,_T,_ai,q5]
lemma ZR {a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b))
  (P:Finset (ℕ×ℕ)):WF α β P↔WZ α β P:=by
 unfold WF WZ;simp_rw[YG α β P,YH α β P]
lemma ZS (M:ℕ) (p:ℝ) (hp0:0<=p) (hp1:p<=1):
  W1 (a:=M) (b:=M) p (fun g=>(VA (W2 g):ℝ))<=2*(M:ℝ)*_m p:=by
 let eG:Vv M M ≃ (Fin M->Fin M->Bool):=⟨fun g y x=>g (x,y),fun grid c=>grid c.2 c.1,fun _=>rfl,fun _=>rfl⟩
 let lis:(Fin M->Fin M->Bool)->ℕ:=fun grid=>VA (W2 (eG.symm grid))
 have q4:∀ (bot left:Fin M->Bool) (grid:Fin M->Fin M->Bool),lis grid<=Vz bot left grid M M _X _X:=by
  intro bot left grid;set r:=lis grid;have q3:Vd (W2 (eG.symm grid)) (Vj r):=Wg.mp _X;rcases q3 with ⟨f,hfP,hfx,hfy⟩
  have q1:∀ t:Fin r,∃ c:Fin M×Fin M,grid c.2 c.1=true/\(c.1.1,c.2.1)=f t:=by
   intro t;rcases _d.mp (hfP t) with ⟨c,hc,heq⟩;exact ⟨c,(_a.mp hc).2,heq⟩
  let q0:Fin r->Fin M×Fin M:=fun t=>_bd (q1 t)
  have hps:∀ t:Fin r,grid (q0 t).2 (q0 t).1=true/\((q0 t).1.1,(q0 t).2.1)=f t:=fun t=>_aH (q1 t)
  exact Xo bot left grid (fun t=>((q0 t).2,(q0 t).1))
   (fun t=>(hps t).1)
   (fun t₁ t₂ ht=>by
    have h1:=hfx t₁ t₂ ht;rw[← (hps t₁).2,← (hps t₂).2] at h1;exact _z.mpr h1)
   (fun t₁ t₂ ht=>by
    have h2:=(hfy t₁ t₂).mp (by simpa[Vj] using ht)
    rw[← (hps t₁).2,← (hps t₂).2] at h2;exact _z.mpr h2)
 have q2:W1 (a:=M) (b:=M) p (fun g=>(VA (W2 g):ℝ)) =∑ grid:Fin M->Fin M->Bool,(∏ j:Fin M,WK p (grid j))*(lis grid:ℝ):=by
  unfold W1;rw[← eG.symm.sum_comp]
  refine _l rfl fun grid _=>?_
  congr 1;unfold Vn WK Vr
  calc
   ∏ c:Fin M×Fin M,(if grid c.2 c.1=true then p else 1-p)
    = ∏ x:Fin M,∏ y:Fin M,(if grid y x=true then p else 1-p):=Fintype.prod_prod_type _
   _ = ∏ y:Fin M,∏ x:Fin M,(if grid y x=true then p else 1-p):=Finset.prod_comm
 rw[q2];exact YL M p hp0 hp1 lis q4
lemma disproof_core
  (hmain:∀ ε:ℝ,0<ε ->Tendsto (fun k:ℕ =>OMA.S_aist_alon_random_permutation_universality.probUniversal k
     (OMA.S_aist_alon_random_permutation_universality.length ε k))
    atTop (𝓝 1)):False:=by
 have hbf:∀ {n a b:ℕ} (α:_e (Fin a)) (β:_e (Fin b)),(_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve α Vl) β))).card <=(_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve α Vk) β))).card /\
   3*(_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve α Vl) β))).card +(_b.filter (fun σ:_e (Fin n) =>WF α β (WX σ))).card <=3*(_b.filter (fun σ:_e (Fin n) =>Vd (WX σ) (Ve (Ve α Vk) β))).card:=by
  intro n a b α β;have h:=ZT (n:=n) α β;simpa only [ZR] using h
 have q2:∀ T:ℝ,0<=T->Vx T<=2*T:=fun T hT =>YJ ZS hT
 have q4:∀ T:ℝ,0<=T->0<=Vy T:=fun T _ =>tsum_nonneg fun n=>_Q (by unfold Vo;positivity)
   (_a8 (_F fun _ _=>_B _) (_B _))
 have q0:∀ T:ℝ,0<=T->2*Vy T<=Vx T:=by
  intro T _
  have z0:Summable (fun n=>Vo (T^2) n*Vp n):=by
   refine Zc (_as T) _aI (C:=1) fun n=>?_
   have q5:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);unfold Vp
   rw[_at (_a8 (_F fun _ _=>_B _) (_p q5)),_aj q5]
   calc
    ∑ σ:_e (Fin n),(VA (WX σ):ℝ)
     <= ∑ _σ:_e (Fin n),((n:ℝ)+1):=_y fun σ _=>by
      have hle:VA (WX σ)<=n:=(_bc _).trans (_bi (Xx σ))
      have q3:(VA (WX σ):ℝ)<=(n:ℝ):=by exact_mod_cast hle
      linarith only[q3]
    _ = 1*((n:ℝ)+1)*(_o n:ℝ):=by simp[_aJ];ring
  have q9:Summable (fun n=>Vo (T^2) n*Vw n):=by
   refine Zc (_as T) _aI (C:=1) fun n=>?_
   have q5:(0:ℝ)<(_o n:ℝ):=_G.mpr (_ah n);unfold Vw
   rw[_at (_a8 (_F fun _ _=>_B _) (_p q5)),_aj q5]
   calc
    ∑ σ:_e (Fin n),(VB (WX σ):ℝ)
     <= ∑ _σ:_e (Fin n),((n:ℝ)+1):=_y fun σ _=>by
      have hle:VB (WX σ)<=n:=(_bc _).trans (_bi (Xx σ))
      have q3:(VB (WX σ):ℝ)<=(n:ℝ):=by exact_mod_cast hle
      linarith only[q3]
    _ = 1*((n:ℝ)+1)*(_o n:ℝ):=by simp[_aJ];ring
  unfold Vy Vx W3;rw[← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n=>?_) (q9.mul_left 2) z0
  have hpw:0<=Vo (T^2) n:=by unfold Vo;positivity
  have z1:=(Yn hbf n ∅).1;have z2:=_h z1 hpw;linarith only[z2]
 have q1:∀ {M:ℕ->ℕ} {p:ℕ->ℝ} {T:ℝ},0<=T ->Tendsto (fun k=>(M k:ℝ)) atTop atTop ->(∀ᶠ k in atTop,0<=p k)->(∀ᶠ k in atTop,p k<1) ->Tendsto (fun k=>(M k:ℝ)^2*p k) atTop (𝓝 (T^2)) ->Tendsto (fun k=>W1 (a:=M k) (b:=M k) (p k) (fun g=>(VB (W2 g):ℝ)))
    atTop (𝓝 (Vy T)):=fun {M p T} _ hM hp0 hp1 hMp =>
  Zh (_as T) hM hp0 hp1 hMp (fun P=>(VB P:ℝ)) XA
   (C:=1) _aI fun P=>by
    rw[_at (_B _),_aV];have hle:VB P<=P.card:=_bc _
    have q3:(VB P:ℝ)<=(P.card:ℝ):=by exact_mod_cast hle
    linarith only[q3]
 have q6:∀ T δ:ℝ,0<=T->0<=δ->Vy (T+δ)<=Vy T+(2*T*δ+δ^2):=fun T δ hT hδ=>Wa Yl q1 hT hδ
 have q8:∀ T:ℝ,100000<=T->Vy (2*T)<=2*Vy T+100*_m (T*_s T):=fun T hT=>Yq q4 (fun _ _ hS hST=>Wu hS hST) q6 q0 q2
   ZA Yl q1 ZX hT
 have q7:∃ cB TB:ℝ,0<cB/\2<=TB/\∀ T:ℝ,TB<=T->2*Vy T<=Vx T-cB*T/_s T:=WW ZM Z2 Zm
   Zb (Yn hbf)
   Yy Wy
   (fun {_ _} hS {_ _ _ _} he hx hex hO hG=>(Wz hS he hx hex hO hG).1)
   WA WB
 rcases ZQ q4 (fun _ _ hS hST=>Wu hS hST)
   (fun _ _ hS hT=>Xk hS hT) q0 q2 q8 q7 with
  ⟨c21,hc_nn,hc_lt,hc_le⟩
 exact Zi (fun _=>rfl) hc_nn hc_lt hc_le
  (fun n hn=>ZO q2 (fun k=>(Yn hbf k ∅).1) hn)
  hmain
end AlonDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_aist_alon_random_permutation_universality.main) := by
  intro hmain
  exact AlonDisproof.disproof_core hmain
