import OMAStatements.S_opg_ptas_for_feedback_arc_set_in_tournaments
import Mathlib
open Turing Computability
open _root_ renaming DecidableEq→Z0,List→Za,Bool→Zb,Fintype→Zc,le_rfl→Zf,congrArg→Zg,Ordering→Zh,Option→Zi,NeZero→Zj,if_false→Zk,mul_le_mul_of_nonneg_right→Zm,if_true→Zp,mul_le_mul_of_nonneg_left→Zq,if_neg→Zt,LinearOrder→Zu,Finset→Zx,pow_two→Zy,reduceCtorEq→Zz,DecidablePred→ZA,sq_nonneg→ZC,CommSemiring→ZD,decide_eq_true_iff→ZE,div_le_iff₀→ZF,dif_pos→ZI,if_pos→ZJ,mul_nonneg→ZL,add_nonneg→ZS,lt_of_not_ge→ZU,finProdFinEquiv→ZV,ne_of_gt→W7
open Bool renaming false→Z1,true→Zd
open Computability.Γ' renaming comma→Ze,bit→Zw
open Turing.TM2.Stmt renaming halt→Zl,branch→Zr,push→ZG,pop→ZH,peek→ZR
open Turing renaming initList→Zn
open Ord renaming compare→Zo
open Option renaming none→Zs
open Computability renaming encodeNat→Zv,encodePosNum→ZB
open List renaming perm_ext_iff_of_nodup→ZK,pairwise_lt_finRange→ZN,le_of_mem_argmin→ZY,count_replicate→W0,range_eq_range'→W1,flatten_append→W8,length_flatten→W9,argmin_eq_none→Wc,mem_cons→Wd
open Finset renaming filter_eq_empty_iff→ZM,exists_min_image→ZQ,mem_union_right→ZT,mem_union_left→ZX,univ_nonempty→W4,card_eq_zero→Wb
open List.Perm renaming eq_of_pairwise'→ZO
open Fin renaming strictMono_succAbove→ZP,val_cast→Wg
open Nat renaming le_div_iff_mul_le→ZW,sub_le_of_le_add→W2,cast_mul→Wh,mul_add→Wi
open Equiv renaming permCongr_apply→ZZ,prodComm→W5,swap→Wf
open Equiv.Perm renaming one_apply→W3
open Function renaming update_comm→W6
open Polynomial renaming eval_one→Wa
open Or renaming inl→We
open Sum renaming elim→Wj
open List renaming length→List.Ao
open List renaming reverse→List.A1
open List renaming map→List.M
open Option renaming map→Option.M
open Finset renaming map→Finset.M
open List renaming flatten→List.aj
open Finset renaming card→Finset.Ao
open List renaming flatMap→List.ah
open Fin renaming succ→Fin.aa
open Turing.FinTM2 renaming step→Turing.FinTM2.af
open Function.Embedding renaming injective→Function.Embedding.ag
open Equiv renaming injective→Equiv.ag
open StateTransition.EvalsTo renaming evals_in_steps→StateTransition.EvalsTo.an
open Finset renaming orderIsoOfFin→Finset.Sc
open Option renaming getD→Option.AR
open Bool renaming toNat→Bool.Ap
open List renaming sum→List.H0
open _root_ renaming Nat→H,Fin→Z
open Option renaming some→Y
-- Uses lozeio notes 907590, 907592, 907593 and csjune R1 cd5137adb527f566af53f0f38a92c8bdf50ca0d7.
-- uses note #907590
-- uses note #907592
-- uses note #907593
open Bool renaming false_eq_true→SC
open Computability renaming Γ'→Tw
open Equiv renaming refl→Sq,symm_apply_apply→TG,sum_comp→UW,Perm→Vn
open False renaming elim→Ui
open Fin renaming elim0→Ta,update_cons_zero→Tk,ext→Ty,exists_succAbove_eq→Tz,lt_def→TB,cons_update→TT,cases→Uh,val→Uz,castLEEmb→Vd,ext_iff→Vs
open Finset renaming univ→Sz,mem_univ→SA,sum_add_distrib→SM,sum_le_sum→SQ,mem_filter→SY,sum_boole→Tl,range→Tu,card_le_card→TD,sum_sub_distrib→TH,card_le_card_of_injOn→Ud,sum_range_succ→Ug,card_equiv→Uj,card_union_le→Um,sum_congr→Up,card_sdiff_add_card_inter→UE,sum_comm→US,sum_filter→UY,Icc→Vo
open Fintype renaming card→Ts,sum_prod_type→TJ
open Function renaming update→Sb,iterate_succ_apply→Se,iterate_add_apply→Sf,update_of_ne→Ss,iterate_succ_apply'→SB,comp_def→SI,iterate_one→SO,update_eq_self→SP,Injective→TL,update_self→Un,comp_apply→Ut,update_idem→UQ
open Function.Embedding renaming inl→SR,refl→SZ
open Function.LeftInverse renaming injective→Tv
open Int renaming natAbs→Te
open List renaming replicate_succ→Sg,append_assoc→Sh,append_nil→Sj,length_cons→Sl,length_replicate→Sn,finRange→Sr,ofFn→St,length_append→Su,range→Sx,replicate_succ'→SE,map_cons→SG,replicate→SK,length_reverse→SL,reverse_reverse→SN,singleton_append→SV,drop_eq_getElem_cons→Tb,map_map→Td,length_map→Th,range_succ→Tj,ext_getElem→Tm,flatten_cons→To,reverse_append→Tp,sum_cons→Tr,length_ofFn→TI,take_append_drop→TK,mem_cons_of_mem→TM,map_append→TO,mem_finRange→TP,nodup_finRange→TW,flatMap_append→TY,cons_append→TZ,mem_cons_self→Ub,argmin_concat→Uc,map_ofFn→Uk,reverse_cons→Ul,pairwise_le_finRange→Uo,replicate_zero→Uu,take_append_getElem→Uw,nil_append→UA,reverseRecOn→UF,getElem_ofFn→UH,getElem_finRange→UJ,length_take→UK,map_singleton→UU,sum_ofFn→UZ,mem_ofFn→Va,range'→Vb,map_reverse→Ve,range'_succ→Vf,getElem_map→Vg,length_nil→Vi,map_nil→Vk,sum_append→Vm,length→Vr
open Matrix renaming vecCons→Ua
open Nat renaming zero_add→Si,add_comm→Sk,pos_of_ne_zero→Sm,mul_le_mul_right→So,compare_eq_ite_lt→Sy,mul_le_mul_left→SD,succ_mul→SF,add_assoc→SH,add_le_add→SJ,add_le_add_left→SU,compare_eq_lt→Tq,cast_nonneg→Tt,add_left_comm→TC,pow_le_pow_left→TE,add_le_add_right→TN,cast_add→TU,div_mul_le_self→TV,zero_le→TX,mul_comm→Ue,le_of_not_gt→Uq,succ_ne_zero→Ur,add_mul→Us,mul_assoc→Ux,add_lt_add_iff_left→UB,sub_add_cancel→UC,min_le_left→UD,add_sub_of_le→UG,zero_mul→UI,exists_eq_succ_of_ne_zero→UM,choose_two_right→UP,min_eq_left→UR,add_zero→UV,mul_le_mul→UX,cast_one→Vh,div_le_self→Vj,mod_add_div→Vl,one_mul→Vp,mul_one→Vq
open NeZero renaming ne→SS
open Num renaming to_of_nat→Vc
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments renaming cost→Sw
open Option renaming map_some→Ti,bind_some→Tn,getD_some→Tx
open Or renaming inr→Vt
open Polynomial renaming C→SW,eval_add→Tc,X→TA,eval_mul→TF,eval_C→TQ,eval_X→TR,eval_pow→Uv
open PosNum renaming cast_bit0→UN,cast_bit1→UO
open Prod renaming fst→Tf
open Prod.Lex renaming toLex_lt_toLex→Uy
open Real renaming sqrt→Sv,sqrt_nonneg→UL,sq_sqrt→UT
open StateTransition renaming EvalsToInTime→Sa
open StateTransition.EvalsToInTime renaming trans→Sp
open Sum renaming inr→Tg,inl→Z9
open Turing.TM2 renaming step→O,stepAux→Sd,Stmt→SX,Cfg→Uf
abbrev S:=Za Tw
abbrev AW (K:Type*):=K->S
abbrev Bo (n:H):=Z n->Z n->Zb
abbrev Be (n:H):=Vn (Z n)
abbrev BX (n k:H):=Za (Z n×Z k)
abbrev Bq:=Za H
abbrev Cr:=Polynomial H
abbrev Z8{K L:Type}[DecidableEq K][Fintype K][Fintype L](p:L->SX (fun _:K=>Tw) L Bool)(i o:K)(l:L):Turing.FinTM2 where
 k₀:=i
 k₁:=o
 Γ _:=Tw
 Λ:=L
 main:=l
 σ:=Bool
 initialState:=false
 m:=p
namespace kM
variable{al L A ah:Type*}
lemma LO (c g f:L->ℚ)(e:ℚ)(b d:L)(h:∀a,|f a-g a|≤e)(i:∀a,c b+f b≤c a+f a):c b+g b<=c d+g d+2*e:=by have h₁:=(abs_le.mp (h b)).1;have h₂:=(abs_le.mp (h d)).2;linarith[i d]
def aT (f:A->ℚ):Za A->ℚ|[]=>0|x::xs=>f x+aT f xs
@[simp]lemma DB (f:A->ℚ)(xs ys:Za A):aT f (xs++ys)=aT f xs+aT f ys:=by induction xs with|nil=>simp[aT]|cons x xs ih=>simp[aT,ih,add_assoc]
lemma yW (f g:A->ℚ)(a:Za A):aT (fun x=>f x+g x) a=aT f a+aT g a:=by induction a with|nil=>simp[aT]|cons x a ih=>simp only[aT,ih];ac_rfl
lemma sP (g:ah->ℚ)(f:A->ah)(a:Za A):aT g (a.M f)=aT (fun x=>g (f x)) a:=by induction a with|nil=>rfl|cons x a ih=>simp[aT,ih]
lemma PV (c:ℚ)(f:A->ℚ)(a:Za A):aT (fun x=>c*f x) a=c*aT f a:=by induction a with|nil=>simp[aT]|cons x a ih=>simp[aT,ih,mul_add]
lemma PU (f g:A->ℚ)(a:Za A)(h:∀x∈a,f x≤g x):aT f a<=aT g a:=by induction a with|nil=>rfl|cons x a ih=>exact add_le_add (h x Ub) (ih fun y hy=>h y (TM _ hy))
variable (g:A->A->ℚ)
def fe:Za A->ℚ|[]=>0| x::xs=>aT (g x) xs+fe xs
def iX (a b:Za A):ℚ:=aT (fun x=>aT (g x) b) a
def k8 (a:Za A)(x:A):ℚ:=aT (fun p=>g p x) a
lemma GZ (b c a:Za A):iX g (b++c) a=iX g b a+iX g c a:=DB _ _ _
lemma G0 (a b:Za A):iX g a b=aT (k8 g a) b:=by induction b with
 |nil=>induction a with|nil=>rfl|cons x a ih=>simpa[iX,aT]using ih
 |cons y b ih=>change aT (fun x=>g x y+aT (g x) b) a=k8 g a y+_;rw[yW];exact Zg (k8 g a y+·) ih
lemma Mk (a b:Za A):fe g (a++b)=fe g a+fe g b+iX g a b:=by induction a with|nil=>simp[fe,iX,aT]|cons x a ih=>simp only[TZ,fe,DB,ih,iX,aT];ac_rfl
lemma Ck (p b f:Za A):fe g (p++b++f)=fe g (p++f)+fe g b+aT (fun x=>k8 g p x+aT (g x) f) b:=by simp only[Mk,GZ,yW];rw[G0 g p b];unfold iX;ac_rfl
lemma BH (c:∀x y,0≤g x y∧g x y≤1)(a:Za A):0<=fe g a∧fe g a<=(a.Ao.choose 2:ℚ):=by
 have b (x:A)(ys:List A):0<=aT (g x) ys∧aT (g x) ys<=ys.Ao:=by induction ys with|nil=>simp[aT]|cons y ys ih=>simp only[aT,Sl,TU,Vh];exact⟨ZS (c x y).1 ih.1,by linarith[(c x y).2,ih.2]⟩
 induction a with|nil=>simp[fe]|cons x a ih=>simp only[fe,Sl,Nat.choose_succ_succ' _ 1,Nat.choose_one_right,TU];exact⟨ZS (b x a).1 ih.1,add_le_add (b x a).2 ih.2⟩
def BS (a:al->L)(v:al):al×L:=(v,a v)
variable (dr:(al×L)->(al×L)->ℚ)
def DZ (p f:Za (al×L))(b:Za al)(d:al->L)(c:al->L->ℚ)(e:al->ℚ):Prop:=∀v∈b,(∀a,|c v a-aT (dr (v,a)) f|≤e v)∧∀a,k8 dr p (v,d v)+c v (d v)≤k8 dr p (v,a)+c v a
lemma NI (j:∀x y,0≤dr x y∧dr x y≤1)(p f:Za (al×L))(b:Za al)(d c:al->L)(i:al->L->ℚ)(e:al->ℚ)(h:DZ dr p f b d i e):fe dr (p++b.M (BS d)++f)<=fe dr (p++b.M (BS c)++f)+(2*aT e b+(b.Ao.choose 2:ℚ)):=by let g:=fun (x:al×L)=>k8 dr p x+aT (dr x) f;have l (v)(hv:v∈b):g (BS d v)<=g (BS c v)+2*e v:=LO (fun a=>k8 dr p (v,a)) (fun a=>aT (dr (v,a)) f) (i v) (e v) (d v) (c v) (h v hv).1 (h v hv).2;have k:=PU _ _ b l;rw[yW (fun v=>g (BS c v)) (fun v=>2*e v),PV]at k;have m:=(BH dr j (b.M (BS d))).2;simp only[Th]at m;have n:=(BH dr j (b.M (BS c))).1;rw[Ck,Ck];change _+_+aT g (b.M (BS d))<=_+_+aT g (b.M (BS c))+_;rw[sP,sP];linarith
def gF[Zu al][Zu L](a:al->al->Zb)(x y:al×L):ℚ:=if x.1=y.1 then 0 else if x.2<y.2∨(x.2=y.2∧x.1<y.1)then if a y.1 x.1 then 1 else 0 else if a x.1 y.1 then 1 else 0
lemma PW[Zu al][Zu L](a:al->al->Zb)(x y:al×L):0<=gF a x y∧gF a x y<=1:=by unfold gF;split_ifs<;>norm_num
lemma yX (q:A->ℚ)(a:Za A):(∑i:Z a.Ao,q (a.get i))=aT q a:=by induction a with|nil=>simp[aT]|cons x a ih=>simpa[Fin.sum_univ_succ,aT]using Zg (q x+·) ih
section Sampling
open scoped BigOperators
variable[Zc A][Nonempty A]
lemma FA (f:A->ℚ)(b:∀a,0≤f a∧f a≤1)(t:ℚ):(𝔼 a,(f a-(𝔼 x,f x)+t)^2)<=1/4+t^2:=by
  let m:=𝔼 x,f x;change (𝔼 a,(f a-m+t)^2)<=_;have d:(𝔼 a,(f a-m+t)^2)=(𝔼 a,(f a)^2)+2*(t-m)*m+(t-m)^2:=by calc _=𝔼 a,((f a)^2+2*(t-m)*f a+(t-m)^2):=Finset.expect_congr rfl fun _ _=>by ring
      _=_:=by simp only[Finset.expect_add_distrib,<-Finset.mul_expect,Fintype.expect_const,m]
  have c:(𝔼 a,(f a)^2)<=m:=Finset.expect_le_expect fun a _=>by nlinarith[ZL (b a).1 (sub_nonneg.mpr (b a).2)]
  rw[d];nlinarith[ZC (m-1/2)]
def jF (f:A->ℚ)(w:Za A):=aT (fun a=>f a-(𝔼 x,f x)) w
lemma Ih{ag:Type*}[Zc ag](f:ag->A->ℚ)(e:∀i a,0≤f i a∧f i a≤1)(t:H)(g:0<t):∃w:List A,w.Ao=t^2∧∑i,|jF (f i) w|<=(Ts ag:ℚ)*t/2:=by
 let ai (w:Za A):=∑i,(jF (f i) w)^2;have c (n:H):∃w,w.Ao=n∧ai w≤(Ts ag:ℚ)*n/4:=by induction n with|zero=>exact⟨[],rfl,by simp[ai,jF,aT]⟩| succ n ih=>
   obtain⟨w,hw,hb⟩:=ih;have j:(𝔼 a,ai (a::w))<=(Ts ag:ℚ)/4+ai w:=by unfold ai;rw[Finset.expect_sum_comm];calc _<=∑i,(1/4+(jF          (f i) w)^2):=SQ                fun i _=>FA                (f i) (e i) _
     _=_:=by simp[SM];ring
   obtain⟨a,_,ha⟩:=Finset.exists_le_of_expect_le W4 j;exact⟨a::w,by simp[hw],by push_cast;linarith⟩
 obtain⟨w,hw,hb⟩:=c (t^2);refine⟨w,hw,?_⟩;have h (i:ag):(t:ℚ)*|jF (f i) w|<=(jF (f i) w)^2+((t:ℚ)/2)^2:=by nlinarith[ZC (|jF (f i) w|-(t:ℚ)/2),sq_abs (jF (f i) w)]
 have b:=SQ (s:=Sz) (fun i _=>h i);simp only[<-Finset.mul_sum,SM,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]at b;unfold ai at hb;push_cast at hb;have d:(0:ℚ)<t:=by exact_mod_cast g
 by_contra! hbad;nlinarith only[b,hb,mul_pos d (sub_pos.mpr hbad)]
omit[Nonempty A]in lemma Fz (f:A->ℚ)(w:Za A):jF f w=aT f w-(w.Ao:ℚ)*(𝔼 x,f x):=by induction w with|nil=>simp[jF,aT]|cons x w ih=>change f x-(𝔼 a,f a)+jF f w=_;rw[ih];simp only[Sl,TU,Vh,aT];ring
lemma Ig[Zc ah](f:ah->A->ℚ)(g:∀i a,0≤f i a∧f i a≤1)(t:H)(b:0<t):∃w:List A,w.Ao=t^2∧∑i,|((Ts A:ℚ)/(t:ℚ)^2)*aT (f i) w-∑a,f i a|<=(Ts ah:ℚ)*Ts A/(2*t):=by
 obtain⟨w,hw,hbound⟩:=Ih f g t b;refine⟨w,hw,?_⟩;have ht':(0:ℚ)<t:=by exact_mod_cast b
 let c:=(Ts A:ℚ)/(t:ℚ)^2;have d:0<=c:=div_nonneg (Tt _) (ZC _);have e (i:ah):c*aT (f i) w-∑a,f i a=c*jF (f i) w:=by rw[Fz,hw,<-Fintype.card_mul_expect];push_cast;dsimp[c];field_simp[W7 ht']
 change∑i,|c*aT (f i) w-∑a,f i a|<=_;simp only[e,abs_mul,abs_of_nonneg d,<-Finset.mul_sum];calc _<=c*((Ts ah:ℚ)*t/2):=Zq hbound d
  _=_:=by dsimp[c];field_simp[W7 ht']
end Sampling
section SampledBlock
open scoped BigOperators
def lX (t:H)(p:Za (al×L))(n:H)(s:Za (al×L))(v:al)(a:L):ℚ:=k8 dr p (v,a)+((n:ℚ)/(t:ℚ)^2)*aT (dr (v,a)) s
def vl (t:H)(a:Za al)(s:Za (al×L)):Prop:=s.Ao=(if a.isEmpty then 0 else t^2)∧∀x∈s,x.1∈a
variable (nb:Za (al×L)->H->Za (al×L)->al->L)
inductive qf (t:H):Za (al×L)->Za (Za al)->Za (al×L)->Prop|nil (p):qf t p [] []| cons{p b bs s tail}:vl t bs.aj s->qf t (p++b.M (BS (nb p bs.aj.Ao s))) bs tail->qf t p (b::bs) (b.M (BS (nb p bs.aj.Ao s))++tail)
def bH (k t:H):Za (Za al)->ℚ|[]=>0|b::bs=>(b.Ao:ℚ)*k*bs.aj.Ao/t+(b.Ao.choose 2:ℚ)+bH k t bs
lemma D4[Zc L](f:∀x y,0≤dr x y∧dr x y≤1)(t:H)(h:0<t)(e:al->L)(b c:Za al):∃s,vl t c s∧aT (fun v=>∑a:L,|((c.Ao:ℚ)/(t:ℚ)^2)*aT (dr (v,a)) s-aT (dr (v,a)) (c.M (BS e))|) b<=(b.Ao:ℚ)*Ts L*c.Ao/(2*t):=by cases c with|nil=>exact⟨[],by simp[vl],by simp[aT,<-yX]⟩|cons x xs=>
    let c:=x::xs;let j:Nonempty (Z c.Ao):=⟨0⟩;let d (i:Z c.Ao):=BS e (c.get i);obtain⟨w,hw,he⟩:=Ig (fun (r:Z b.Ao×L)(i:Z c.Ao)=>dr (b.get r.1,r.2) (d i)) (fun r i=>f _ _) t h;refine⟨w.M d,⟨by simp[hw],?_⟩,?_⟩;·intro v hv;obtain⟨i,_,rfl⟩:=List.mem_map.mp hv;exact c.get_mem i
    · have g (z:al×L):∑i,dr z (d i)=aT (dr z) (c.M (BS e)):=by rw[sP,<-yX]
      simp only[Fintype.card_fin,Fintype.card_prod,Wh,TJ,g]at he;rw[<-yX];simpa only[sP]using he
lemma IN[Zc L][Nonempty L](h:∀x y,0≤dr x y∧dr x y≤1)(t:H)(m:0<t)(j:∀p n s v a,lX dr t p n s v (nb p n s v)≤lX dr t p n s v a)(e:al->L)(p:Za (al×L))(f:Za (Za al)):∃B7,qf nb t p f B7∧fe dr (p++B7)<=fe dr (p++f.aj.M (BS e))+bH (Ts L) t f:=by induction f generalizing p with|nil=>exact⟨[],.nil p,by simp[bH]⟩| cons b bs ih=>let d:=bs.aj;obtain⟨s,d8,he⟩:=D4 dr h t m e b d;let g:=nb p d.Ao s;let i (x:al×L):=((d.Ao:ℚ)/(t:ℚ)^2)*aT (dr x) s;let c (x:al×L):=|i x-aT (dr x) (d.M (BS e))|;have k:=NI dr h p (d.M (BS e)) b g e (fun v a=>i (v,a)) (fun v=>∑a,c (v,a)) (fun v _=>⟨fun a=>Finset.single_le_sum (fun l _=>show 0<=c (v,l)from abs_nonneg _) (SA a),j p d.Ao s v⟩);obtain⟨B7,branch,bF⟩:=ih (p++b.M (BS g));refine⟨_,.cons d8 branch,?_⟩;simp only[To,TO,<-Sh,bH];change aT (fun v=>∑a,c (v,a)) b<=_ at he;dsimp only[g,d]at k bF he⊢;linarith[show 2*((b.Ao:ℚ)*Ts L*bs.aj.Ao/(2*t))=(b.Ao:ℚ)*Ts L*bs.aj.Ao/t by ring]
end SampledBlock
end kM
namespace iN
variable{α:Type*}
def cP (b:α->H)(a:α)(c:Za α):α:=(List.argmin b (a::c)).AR a
lemma Ew (c:α->H)(b:α)(d:Za α):cP c b d∈List.argmin c (b::d):=by unfold cP;cases h:List.argmin c (b::d)with|none=>simp only[Wc]at h;cases h|some a=>simp
lemma zT (c:α->H)(b:α)(d:Za α){a:α}(e:a∈b::d):c (cP c b d)<=c a:=ZY e (Ew c b d)
def pT (a:Za α):(d:H)->Za (Z d->α)|0=>[Ta]|d+1=>(a×ˢpT a d).M (fun p=>Fin.cons p.1 p.2)
lemma K1 (a:Za α)(d:H):(pT a d).Ao=a.Ao^d:=by induction d with|zero=>simp[pT]|succ d ih=>simp[pT,List.length_product,ih,Nat.pow_succ,Ue]
end iN
namespace qm
open kM iN
variable{al A:Type*}{k:H}
def mS (f:A->ℚ)(a:A)(b:Za A):A:=(b.argmin f).AR a
lemma KX (f:A->ℚ)(d:A){c:Za A}{a:A}(e:a∈c):mS f d c∈c∧f (mS f d c)<=f a:=by
 have g:mS f d c∈c.argmin f:=by unfold mS;cases h:c.argmin f with|none=>exact Ui (by simp[List.argmin_eq_none.mp h]at e)|some b=>simp
 exact⟨List.argmin_mem g,ZY e g⟩
variable (dr:(al×Z k)->(al×Z k)->ℚ)
def k6[Zj k](t:H)(p:Za (al×Z k))(n:H)(s:Za (al×Z k))(v:al):Z k:=mS (lX dr t p n s v) 0 (Sr k)
lemma IU[Zj k](t:H)(p:Za (al×Z k))(n:H)(s:Za (al×Z k))(v:al)(a:Z k):lX dr t p n s v (k6 dr t p n s v)<=lX dr t p n s v a:=(KX _ 0 (TP a)).2
def yw (k t:H)(a:Za al):Za (Za (al×Z k)):=(pT (a×ˢSr k) (if a.isEmpty then 0 else t^2)).M St
abbrev zi (al:Type*)(k:H):=Za (al×Z k)->H->Za (al×Z k)->al->Z k
def AO (a:zi al k)(t:H)(p:Za (al×Z k)):Za (Za al)->Za (Za (al×Z k))
 | []=>[[]]|b::bs=>(yw k t bs.aj).ah fun s=>let c:=b.M (BS (a p bs.aj.Ao s))
   (AO a t (p++c) bs).M (c++·)
def count (k t:H):Za (Za al)->H|[]=>1|_::bs=>(yw k t bs.aj).Ao*count k t bs
end qm
namespace dQ
open kM qm
variable{al L X:Type*}
def ft[Zu al][Zu L](a:al->al->Zb)(x y:al×L):H:=if x.1=y.1 then 0 else if x.2<y.2∨(x.2=y.2∧x.1<y.1)then if a y.1 x.1 then 1 else 0 else if a x.1 y.1 then 1 else 0
lemma En[Zu al][Zu L](a:al->al->Zb)(x y:al×L):(ft a x y:ℚ)=gF a x y:=by unfold ft gF;split_ifs<;>norm_num
lemma tg[Zu al][Zu L](a:al->al->Zb)(x y:al×L):ft a x y<=1:=by unfold ft;split_ifs<;>decide
def j4 (f:X->H):Za X->H|[]=>0|x::xs=>f x+j4 f xs
lemma Pl (f:X->H)(a:Za X):(j4 f a:ℚ)=aT (fun x=>(f x:ℚ)) a:=by induction a with|nil=>rfl|cons x a ih=>simp[j4,aT,ih]
lemma va (f:X->H)(h:∀x,f x≤1)(a:Za X):j4 f a<=a.Ao:=by induction a with|nil=>rfl|cons x a ih=>simpa[j4,Sk]using SJ (h x) ih
variable[Zu al][Zu L](D:al->al->Zb)
def gB (p:Za (al×L))(x:al×L):H:=j4 (fun y=>ft D y x) p
def kF (s:Za (al×L))(x:al×L):H:=j4 (ft D x) s
def bq (t:H)(p:Za (al×L))(n:H)(s:Za (al×L))(v:al)(a:L):H:=t^2*gB D p (v,a)+n*kF D s (v,a)
lemma C3 (t:H)(b:0<t)(p:Za (al×L))(n:H)(s:Za (al×L))(v:al)(a:L):(bq D t p n s v a:ℚ)=(t:ℚ)^2*lX (gF D) t p n s v a:=by
 simp only[bq,gB,kF,TU,Wh,Nat.cast_pow,Pl,En,lX,k8];have ht':(t:ℚ)≠0:=by exact_mod_cast b.ne'
 field_simp[ht']
lemma Ou (t:H)(c:0<t)(p:Za (al×L))(n:H)(s:Za (al×L))(v:al)(a b:L):bq D t p n s v a<=bq D t p n s v b↔lX (gF D) t p n s v a<=lX (gF D) t p n s v b:=by calc _↔(bq D t p n s v a:ℚ)<=(bq D t p n s v b:ℚ):=Nat.cast_le.symm
  _↔_:=by rw[C3 D t c,C3 D t c];exact mul_le_mul_iff_right₀ (by positivity)
lemma C5 (t:H)(p:Za (al×L))(n:H)(s:Za (al×L))(v:al)(a:L):bq D t p n s v a<=t^2*p.Ao+n*s.Ao:=SJ (SD _ (va _ (fun y=>tg D y (v,a)) p)) (SD _ (va _ (tg D (v,a)) s))
lemma Og{α:Type*}(f:α->H)(g:α->ℚ)(h:∀a b,f a<f b↔g a<g b)(c:Za α):c.argmin f=c.argmin g:=by induction c using UF with|nil=>rfl|append_singleton c a ih=>rw[Uc,Uc,ih];cases c.argmin g with|none=>rfl|some x=>simp only[h]
variable{k:H}
def ia[Zj k](t:H)(p:Za (al×Z k))(n:H)(s:Za (al×Z k))(v:al):Z k:=((Sr k).argmin (bq D t p n s v)).AR 0
lemma IR[Zj k](t:H)(c:0<t)(p:Za (al×Z k))(n:H)(s:Za (al×Z k))(v:al):ia D t p n s v=k6 (gF D) t p n s v:=by unfold ia k6 mS;apply congrArg (fun o:Option (Z k)=>o.AR 0);apply Og;intro a b;exact (not_le.symm.trans (not_congr (Ou D t c p n s v b a))).trans not_le
end dQ
namespace oF
def bZ (a:ℚ):H:=⌈2/a⌉₊+1
def b8 (a:ℚ):H:=⌈2*(bZ a:ℚ)/a⌉₊+1
lemma oU (a:ℚ):0<bZ a:=by simp[bZ]
lemma CX (a:ℚ):0<b8 a:=by simp[b8]
lemma EO (a:ℚ)(b:0<a):2<=a*(bZ a:ℚ):=by
 have h:2/a<=(bZ a:ℚ):=by have c:=Nat.le_ceil (2/a);dsimp[bZ];push_cast;linarith
 have:=(ZF b).mp h;linarith
lemma Oj (a:ℚ)(b:0<a):2*(bZ a:ℚ)<=a*(b8 a:ℚ):=by
 have h:2*(bZ a:ℚ)/a<=(b8 a:ℚ):=by have c:=Nat.le_ceil (2*(bZ a:ℚ)/a);dsimp[b8];push_cast;linarith
 have:=(ZF b).mp h;linarith
lemma PS (a:ℚ)(b:0<a)(n:H):(n:ℚ)^2/(2*bZ a)+(bZ a:ℚ)*(n:ℚ)^2/(2*b8 a)+(n:ℚ)^2/(2*bZ a)<=a*(n:ℚ)^2:=by
 have g:(0:ℚ)<bZ a:=by exact_mod_cast oU a
 have h:(0:ℚ)<b8 a:=by exact_mod_cast CX a
 have e:(1:ℚ)/(2*bZ a)<=a/4:=by apply (ZF (by positivity)).2;nlinarith[EO a b]
 have f:(bZ a:ℚ)/(2*b8 a)<=a/4:=by apply (ZF (by positivity)).2;nlinarith[Oj a b]
 have c:=Zm e (ZC (n:ℚ));have d:=Zm f (ZC (n:ℚ));calc _=(1/(2*bZ a))*(n:ℚ)^2+((bZ a:ℚ)/(2*b8 a))*(n:ℚ)^2+(1/(2*bZ a))*(n:ℚ)^2:=by ring
  _<=a/4*(n:ℚ)^2+a/4*(n:ℚ)^2+a/4*(n:ℚ)^2:=add_le_add (add_le_add c d) c
  _<=a*(n:ℚ)^2:=by nlinarith[ZC (n:ℚ)]
end oF
namespace ea
def cost{n:H}(a:Bo n)(b:Be n):H:=((Sz:Zx (Z n×Z n)).filter (fun e=>a e.1 e.2=true∧b e.2<b e.1)).Ao
def cK{n k:H}(a:Z n->Z k)(i:Z k):Zx (Z n):=Finset.univ.filter (fun v=>a v=i)
lemma Fr{n:H}(s:Zx (Z n))(b:Be n):((s×ˢs).filter (fun e=>b e.2<b e.1)).Ao=s.Ao.choose 2:=by let a:=s.M b.toEmbedding;let c:=(W5 (Z n) (Z n)).trans (b.prodCongr b);calc _=((a×ˢa).filter (fun e=>e.1<e.2)).Ao:=by apply Uj c;rintro⟨u,v⟩;simp[a,c,and_comm]
  _=a.Ao.choose 2:=Finset.card_product_filter_lt
  _=s.Ao.choose 2:=by simp[a]
lemma GN{n k:H}(f:Bo n)(a d:Be n)(b:Z n->Z k)(l:∀u v,b u≠b v->(d v<d u↔a v<a u)):cost f d<=cost f a+∑i,(cK b i).Ao.choose 2:=by classical
 let c (r:Be n):=(Sz:Zx (Z n×Z n)).filter (fun e=>f e.1 e.2=Zd∧r e.2<r e.1);let g (i:Z k):=((cK b i)×ˢ(cK b i)).filter (fun e=>d e.2<d e.1);have j:c d⊆c a∪Finset.univ.biUnion g:=by
  rintro⟨u,v⟩xF;obtain⟨harc,hlt⟩:=(Finset.mem_filter.mp xF).2;by_cases h:b u=b v;·exact ZT _ (Finset.mem_biUnion.mpr ⟨b u,SA _,by simpa[g,cK,h]using hlt⟩)
  ·exact ZX _ (Finset.mem_filter.mpr ⟨SA _,harc,(l u v h).mp hlt⟩)
 change (c d).Ao<=(c a).Ao+_;calc _<=(c a∪Finset.univ.biUnion g).Ao:=TD j
  _<=(c a).Ao+(Finset.univ.biUnion g).Ao:=Um _ _
  _<=(c a).Ao+∑i,(g i).Ao:=SU Finset.card_biUnion_le _
  _=_:=by simp only[g,Fr]
lemma Pm{n k:H}(a:Z n->Z k):(∑i,(cK a i).Ao)=n:=by simpa[cK]using Finset.sum_card_fiberwise_eq_card_filter Sz Sz a
lemma GO{n k:H}(e:0<k)(b:Bo n)(d c:Be n)(a:Z n->Z k)(f:∀u v,a u≠a v->(c v<c u↔d v<d u))(h:∀i,(cK a i).Ao≤n/k+1):cost b c<=cost b d+n^2/(2*k):=by
 apply (GN b d c a f).trans;apply SU;apply (ZW (Nat.mul_pos (by decide) e)).2;have g:(∑i,(cK a i).Ao.choose 2)*2<=n*(n/k):=by calc _=∑i,(cK a i).Ao.choose 2*2:=Finset.sum_mul ..
   _<=∑i,(cK a i).Ao*(n/k):=by apply SQ;intro i _;rw[UP];exact (TV _ _).trans (SD _ (W2 (h i)))
   _=n*(n/k):=by rw[<-Finset.sum_mul,Pm]
 calc (∑i,(cK a i).Ao.choose 2)*(2*k)=((∑i,(cK a i).Ao.choose 2)*2)*k:=(Ux ..).symm
  _<=(n*(n/k))*k:=So _ g
  _=n*(n/k*k):=Ux ..
  _<=n*n:=SD _ (TV n k)
  _=n^2:=(Zy n).symm
end ea
namespace jw
variable{n k:H}
def xS (a:Z n->Z k):Z n↪Z k×ₗZ n where
 toFun v:=toLex (a v,v)
 inj' _ _ h:=Zg (fun p=>(ofLex p).2) h
private def dm (a:Z n->Z k):Zx (Z k×ₗZ n):=Finset.univ.M (xS a)
lemma BO (a:Z n->Z k):(dm a).Ao=n:=by simp[dm]
def y0 (a:Z n->Z k):Z n≃↥(dm a)where
 toFun v:=⟨xS a v,Finset.mem_map.mpr ⟨v,SA v,rfl⟩⟩
 invFun p:=(ofLex p.1).2
 left_inv _:=rfl
 right_inv p:=by obtain⟨v,_,hv⟩:=Finset.mem_map.mp p.2;apply Subtype.ext;change xS a (ofLex p.1).2=p.1;rw[<-hv];rfl
def cZ (a:Z n->Z k):Be n:=(y0 a).trans ((dm a).Sc (BO a)).symm.toEquiv
lemma uK (a:Z n->Z k)(u v:Z n):cZ a u<cZ a v↔a u<a v∨a u=a v∧u<v:=by let e:=((dm a).Sc (BO a)).symm;change e (y0 a u)<e (y0 a v)↔_;exact e.lt_iff_lt.trans Uy
lemma Ng (a:Z n->Z k){u v:Z n}(h:a u≠a v):cZ a u<cZ a v↔a u<a v:=by simp[uK,h]
lemma Nd (a:Be n)(b:Z n->Z k)(c:Monotone b){u v:Z n}(h:b (a u)≠b (a v)):cZ (b∘a) u<cZ (b∘a) v↔a u<a v:=by rw[Ng (b∘a) (u:=u) (v:=v) h];exact⟨fun hlt=>ZU (fun hge=>hlt.not_ge (c hge)),fun hlt=>lt_of_le_of_ne (c hlt.le) h⟩
def eO (a:0<k)(p:Z n):Z k:=⟨k*p.1/n,(Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt p.2)).mpr (Nat.mul_lt_mul_of_pos_left p.2 a)⟩
lemma Cq (a:0<k):Monotone (eO (n:=n) a):=fun _ _ h=>Nat.div_le_div_right (SD _ h)
lemma Nh (a:Be n)(b:0<k){u v:Z n}(h:eO b (a u)≠eO b (a v)):cZ (eO b∘a) u<cZ (eO b∘a) v↔a u<a v:=Nd a _ (Cq b) h
lemma MH (a:0<k){p q:Z n}(b:p<=q)(h:eO a p=eO a q):q.1-p.1<=n/k:=by
 have e:k*p.1/n=k*q.1/n:=congrArg Uz h;have c:=Nat.zero_lt_of_lt p.2;have g:k*q.1<k*p.1+n:=calc k*q.1<(k*q.1/n+1)*n:=(Nat.div_lt_iff_lt_mul c).mp (Nat.lt_succ_self _)
  _=k*p.1/n*n+n:=by rw[<-e,Nat.add_one_mul]
  _<=k*p.1+n:=TN (TV _ _) _;have f:k*p.1+k*(q.1-p.1)=k*q.1:=by rw[<-Wi,UG b]
 have d:k*(q.1-p.1)<n:=by omega
 exact (ZW a).mpr ((Ue _ _).trans_le d.le)
lemma z2 (b:Be n)(c:0<k)(i:Z k):(Finset.univ.filter (fun v=>eO c (b v)=i)).Ao<=n/k+1:=by
  let s:=Finset.univ.filter (fun v=>eO c (b v)=i);change s.Ao<=n/k+1;obtain hempty|hs:=s.eq_empty_or_nonempty;·simp[hempty]
  obtain⟨a,ha,g5⟩:=s.exists_min_image (fun v=>(b v).1) hs;let d:=fun v=>(b v).1-(b a).1;rw[<-Finset.card_range (n/k+1)];apply Ud d;·intro v hv;apply Finset.mem_range.mpr;apply Nat.lt_succ_of_le;exact MH c (g5 v hv) ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hv).2.symm)
  ·intro u hu v hv heq;have e:=g5 u hu;have f:=g5 v hv;apply b.ag;apply Ty;change (b u).1-(b a).1=(b v).1-(b a).1 at heq;omega
end jw
namespace zm
open ea jw
def CP{n k:H}(b:Be n)(a:0<k):Be n:=cZ (eO a∘b)
lemma GS{n k:H}(a:Bo n)(b:Be n)(c:0<k):cost a (CP b c)<=cost a b+n^2/(2*k):=by
  apply GO c a b _ (eO c∘b);·intro u v h;exact Nh b c (Ne.symm h)
  ·exact z2 b c
lemma GU{n k:H}(a:Bo n)(b:Be n)(c:0<k):(cost a (CP b c):ℚ)<=(cost a b:ℚ)+(n:ℚ)^2/(2*k):=by calc _<=((cost a b+n^2/(2*k):H):ℚ):=Nat.cast_le.mpr (GS a b c)
  _<=_:=by rw[TU];apply add_le_add_right;simpa only[Zy,Wh,Nat.cast_ofNat]using (Nat.cast_div_le (α:=ℚ) (m:=n*n) (n:=2*k))
end zm
namespace zl
open kM
variable{al:Type*}
def eV:Za (Za al)->H|[]=>0|b::bs=>b.Ao.choose 2+eV bs
def mF:Za (Za al)->ℚ|[]=>0|b::bs=>(b.Ao:ℚ)*bs.aj.Ao+mF bs
lemma Mp (a:Za (Za al))(q:H)(h:∀b∈a,b.Ao≤q+1):eV a*2<=a.aj.Ao*q:=by induction a with|nil=>simp[eV]|cons b bs ih=>
  have c:b.Ao.choose 2*2<=b.Ao*q:=by rw[UP];exact (TV _ _).trans (SD _ (W2 (h b Ub)))
  have d:=ih (fun x hx=>h x (TM _ hx));simp only[eV,To,Su];nlinarith
lemma Eu (a:Za (Za al)){r:H}(f:0<r)(h:∀b∈a,b.Ao≤a.aj.Ao/r+1):(eV a:ℚ)<=(a.aj.Ao:ℚ)^2/(2*r):=by
 have d:=Mp a (a.aj.Ao/r) h;have e:=TV a.aj.Ao r;have c:eV a*2*r<=a.aj.Ao^2:=by have g:=So r d;have i:=SD a.aj.Ao e;nlinarith
 apply (le_div_iff₀ (by positivity:(0:ℚ)<2*r)).2;exact_mod_cast (by simpa only[Ux]using c:eV a*(2*r)<=a.aj.Ao^2)
lemma GY (a:Za (Za al)):2*mF a<=(a.aj.Ao:ℚ)^2:=by induction a with|nil=>simp[mF]|cons b bs ih=>simp only[mF,To,Su,TU];nlinarith[sq_nonneg (b.Ao:ℚ)]
lemma wy (k t:H)(a:Za (Za al)):bH k t a=(k:ℚ)/t*mF a+eV a:=by induction a with|nil=>simp[bH,mF,eV]|cons b bs ih=>simp only[bH,mF,eV,TU,ih];ring
lemma EP (k t:H)(a:Za (Za al)){r:H}(c:0<r)(h:∀b∈a,b.Ao≤a.aj.Ao/r+1):bH k t a<=(k:ℚ)*(a.aj.Ao:ℚ)^2/(2*t)+(a.aj.Ao:ℚ)^2/(2*r):=by
 rw[wy];have e:mF a<=(a.aj.Ao:ℚ)^2/2:=by linarith[GY a]
 have f:=Zq e (div_nonneg (Tt k) (Tt t));have d:=Eu a c h;calc _<=(k:ℚ)/t*((a.aj.Ao:ℚ)^2/2)+(a.aj.Ao:ℚ)^2/(2*r):=add_le_add f d
  _=_:=by ring
end zl
namespace f7
open jw
def cR (n:H){r:H}(a:0<r)(i:Z r):Za (Z n):=(Sr n).filter (fun v=>eO a v=i)
def bL (n:H){r:H}(a:0<r):Za (Za (Z n)):=(Sr r).M (cR n a)
lemma pF{n r:H}(a:0<r)(i:Z r)(v:Z n):v∈cR n a i↔eO a v=i:=by simp[cR,TP]
lemma tq (n:H){r:H}(a:0<r):(bL n a).Ao=r:=by simp[bL]
lemma mem_flatten{n r:H}(a:0<r)(v:Z n):v∈(bL n a).aj:=by let i:=eO a v;exact List.mem_flatten.mpr ⟨cR n a i,List.mem_map.mpr ⟨i,TP i,rfl⟩,(pF a i v).mpr rfl⟩
lemma A3 (n:H){r:H}(a:0<r):(bL n a).aj.Pairwise (·<·):=by
  apply List.pairwise_flatten.mpr;constructor;·intro b hb;obtain⟨i,_,rfl⟩:=List.mem_map.mp hb;exact (ZN n).filter _
  · apply List.pairwise_map.mpr;apply (ZN r).imp;intro i j hij u hu v hv;have h:eO a u<eO a v:=by simpa only[(pF a i u).mp hu,(pF a j v).mp hv]using hij
    exact ZU (fun hge=>h.not_ge (Cq a hge))
lemma A2 (n:H){r:H}(a:0<r):(bL n a).aj.Nodup:=(A3 n a).imp (fun h=>ne_of_lt h)
lemma xe (n:H){r:H}(a:0<r):(bL n a).aj=Sr n:=by apply ZO ((A3 n a).imp (fun h=>le_of_lt h)) (Uo n);apply (ZK (A2 n a) (TW n)).mpr;exact fun v=>⟨fun _=>TP v,fun _=>mem_flatten a v⟩
lemma xf (n:H){r:H}(a:0<r):(bL n a).aj.Ao=n:=by simp[xe]
lemma EB (n:H){r:H}(a:0<r)(i:Z r):(cR n a i).Ao<=n/r+1:=by
 have b:(cR n a i).Nodup:=(TW n).filter _;have c:(cR n a i).toFinset=Finset.univ.filter (fun v=>eO a v=i):=by ext v;simp[pF]
 rw[<-List.toFinset_card_of_nodup b,c];exact z2 (Sq (Z n)) a i
lemma K0{n r:H}(a:0<r){b:Za (Z n)}(c:b∈bL n a):b.Ao<=n/r+1:=by obtain⟨i,_,rfl⟩:=List.mem_map.mp c;exact EB n a i
lemma lG (n k t:H){r:H}(a:0<r):kM.bH k t (bL n a)<=(k:ℚ)*(n:ℚ)^2/(2*t)+(n:ℚ)^2/(2*r):=by have h:=zl.EP k t (bL n a) a (fun _ hb=>by simpa only[xf]using K0 a hb);simpa only[xf]using h
end f7
namespace v5
open kM ea jw
lemma PR{al:Type*}[Z0 al](f:al->ℚ)(a:Za al)(b:a.Nodup):aT f a=∑v∈a.toFinset,f v:=by induction a with|nil=>simp[aT]|cons v a ih=>obtain⟨hnot,nP⟩:=List.nodup_cons.mp b;simp[aT,hnot,ih nP]
lemma Ml{al A:Type*}[Z0 al](g:A->A->ℚ)(c:al->A)(b:al->al->ℚ)(h:∀v,b v v=0)(d:∀u v,g (c u) (c v)=b u v+b v u)(a:Za al)(e:a.Nodup):fe g (a.M c)=∑u∈a.toFinset,∑v∈a.toFinset,b u v:=by induction a with|nil=>simp[fe]|cons x a ih=>
  obtain⟨hnot,nP⟩:=List.nodup_cons.mp e;have f:x∉a.toFinset:=by simpa using hnot
  simp only[SG,fe,sP,PR _ _ nP,ih nP,List.toFinset_cons,Finset.sum_insert f,h,zero_add,d,SM];ac_rfl
def hO{n:H}(a:Bo n)(r:Be n)(u v:Z n):ℚ:=if a u v=Zd∧r v<r u then 1 else 0
lemma O9{n k:H}(a:Bo n)(b:Z n->Z k)(u v:Z n):gF a (BS b u) (BS b v)=hO a (cZ b) u v+hO a (cZ b) v u:=by
  by_cases c:u=v;·subst v;simp[gF,BS,hO]
  · by_cases h:cZ b u<cZ b v;·have d:=(uK b u v).mp h;cases ha:a v u<;>simp[gF,BS,hO,c,d,h,not_lt_of_ge h.le,ha]
    ·have e:cZ b v<cZ b u:=lt_of_le_of_ne (le_of_not_gt h) (fun heq=>c ((cZ b).ag heq.symm));have d:=mt (uK b u v).mpr h;cases ha:a u v<;>simp[gF,BS,hO,c,d,h,e,ha]
lemma Cj{n k:H}(a:Bo n)(c:Z n->Z k)(b:Za (Z n))(d:b.Nodup)(e:∀v,v∈b):fe (gF a) (b.M (BS c))=(cost a (cZ c):ℚ):=by have f:b.toFinset=Sz:=Finset.eq_univ_of_forall (fun v=>by simpa using e v);rw[Ml (gF a) (BS c) (hO a (cZ c)) (fun v=>by simp[hO]) (O9 a c) b d,f];unfold cost;rw[Finset.natCast_card_filter,TJ];rfl
end v5
namespace ni
open kM qm jw
variable{al:Type*}{n k:H}
def f3[Z0 al][Zj k]:Za (al×Z k)->al->Z k|[],_=>0|x::xs,v=>if v=x.1 then x.2 else f3 xs v
lemma KR[Z0 al][Zj k](b:Za (al×Z k))(c:(b.M Tf).Nodup){x:al×Z k}(a:x∈b):f3 b x.1=x.2:=by induction b with|nil=>simp at a| cons y ys ih=>
    obtain⟨hnot,nP⟩:=List.nodup_cons.mp c;rcases List.mem_cons.mp a with rfl|a;·simp[f3]
    ·have hne:x.1≠y.1:=fun heq=>hnot (heq▸List.mem_map_of_mem a);simpa[f3,hne]using ih nP a
lemma Dw[Z0 al][Zj k](a:Za (al×Z k))(b:(a.M Tf).Nodup):(a.M Tf).M (BS (f3 a))=a:=by calc _=a.M id:=by rw[Td];exact List.map_congr_left fun x hx=>Prod.ext rfl (KR a b hx)
  _=a:=List.map_id a
variable (D:Bo n)
end ni
namespace e7
open kM qm iN ni jw dQ
variable{n k:H}
abbrev cF (n k:H):=BX n k
variable[Zj k](D:Bo n)
def bA (t:H)(p:cF n k)(w:cF n k):Za (Za (Z n))->cF n k
 | []=>[]| b::bs=>let a:=b.M (BS (ia D t p bs.aj.Ao (w.take (t^2))))
  a++bA t (p++a) (w.drop (t^2)) bs
lemma AJ (t:H)(p w:cF n k)(a:Za (Za (Z n))):(bA D t p w a).M Tf=a.aj:=by induction a generalizing p w with|nil=>rfl|cons b a ih=>simp[bA,Td,SI,BS,ih]
lemma HC (t:H)(p s s':cF n k):ia D t p 0 s=ia D t p 0 s':=by funext v;have b:bq D t p 0 s v=bq D t p 0 s' v:=funext (fun a=>by simp[bq]);simp only[ia,b]
lemma Nt (v₀:Z n)(t:H){p e:cF n k}{a:Za (Za (Z n))}(h:qf (ia D t) t p a e):∃w:cF n k,w.Ao=a.Ao*t^2∧bA D t p w a=e:=by induction h with|nil=>exact⟨[],by simp,rfl⟩|@cons p b a s tail d8 branch ih=>
    obtain⟨cB,lenrest,hrest⟩:=ih;let x:cF n k:=if a.aj.isEmpty then SK (t^2) (v₀,0)else s;have f:x.Ao=t^2:=by
      unfold x;split<;>rename_i h;·simp
      ·simpa[vl,h]using d8.1
    have i:ia D t p a.aj.Ao x=ia D t p a.aj.Ao s:=by
      by_cases g:a.aj=[];·rw[g,Vi];exact HC _ _ _ _ _
      ·simp[x,List.isEmpty_iff,g]
    refine⟨x++cB,?_,?_⟩;·simp[f,lenrest,Us,Sk]
    ·have d:(x++cB).take (t^2)=x:=f▸List.take_left;have c:(x++cB).drop (t^2)=cB:=f▸List.drop_left;simp only[bA,d,c,i,hrest]
def b2 (t:H)(a:Za (Za (Z n)))(w:cF n k):Be n:=cZ (f3 (bA D t [] w a))
lemma Fl (t:H)(a:Za (Za (Z n)))(w:cF n k)(e:a.aj.Nodup)(g:∀v,v∈a.aj):fe (gF D) (bA D t [] w a)=(ea.cost D (b2 D t a w):ℚ):=by let b:=bA D t [] w a;have d:b.M Tf=a.aj:=AJ _ _ _ _ _;have c:(b.M Tf).Nodup:=d▸e;have f:a.aj.M (BS (f3 b))=b:=d▸Dw b c;change fe _ b=_;rw[<-f,v5.Cj _ _ _ e g];rfl
lemma Hn (t:H)(r:0<t)(c:Za (Za (Z n)))(h:c.aj.Nodup)(i:∀v,v∈c.aj)(l j:Be n)(m:∀w:cF n k,w.Ao=c.Ao*t^2->ea.cost D l<=ea.cost D (b2 D t c w)):(ea.cost D l:ℚ)<=ea.cost D j+(n:ℚ)^2/(2*k)+bH k t c:=by
  by_cases d:n=0;·subst n;simp only[ea.cost,Finset.univ_eq_empty,Finset.filter_empty,Finset.card_empty,Nat.cast_zero,zero_pow (by decide:(2:H)≠0),zero_div,zero_add];clear h i m;induction c with|nil=>simp[bH]|cons b c ih=>have g:b=[]:=List.eq_nil_iff_forall_not_mem.mpr fun v _=>Ta v;simpa[bH,g]using ih
  · let q:=Sm (SS k);let e:=eO q∘j;have u p f s v a:=IU (gF D (L:=Z k)) t p f s v a;have o p f s v a:=u p f s v a;simp_rw[<-IR D t r]at o;obtain⟨B7,hbranch,hc⟩:=IN (gF D) (ia D t) (PW D) t r o e [] c;obtain⟨w,hw,ho⟩:=Nt D ⟨0,Sm d⟩ t hbranch;simp only[UA,Fintype.card_fin]at hc;rw[<-ho,Fl D t c w h i,v5.Cj _ _ _ h i]at hc;have g:=zm.GU D j q;change (ea.cost D (cZ e):ℚ)<=_ at g;have x:(ea.cost D l:ℚ)<=ea.cost D (b2 D t c w):=by exact_mod_cast m w hw
    linarith
open oF f7
end e7
namespace b3
lemma KG{A ah:Type*}(f:A->A)(g:ah->ah)(c:A->ah)(a:A)(n:H)(b:∀i<n,g (c (f^[i] a))=c (f (f^[i] a))):g^[n] (c a)=c (f^[n] a):=by induction n with|zero=>rfl|succ n ih=>rw[SB,SB];rw[ih (fun i hi=>b i (Nat.lt_succ_of_lt hi)),b n n.lt_succ_self]
abbrev R{A:Type*}(b:A->Zi A)(a:Zi A):=a.bind b
def yV{A ah:Type*}(f:A->Zi A)(g:ah->Zi ah)(d:A->ah){a:A}{b:Zi A}{m:H}(c:Sa f a b m)(e:∀i<c.steps,∀x,(R f)^[i] (Y a)=Y x->g (d x)=(f x).M d):Sa g (d a) (b.M d) m where
 steps:=c.steps
 steps_le_m:=c.steps_le_m
 evals_in_steps:=by change (R g)^[c.steps] (Y (d a))=b.M d;have h:=KG (R f) (R g) (Option.M d) (Y a) c.steps (fun i hi=>by cases hx:(R f)^[i] (Y a)with|none=>rfl|some x=>exact e i hi x hx);exact h.trans (congrArg (Option.M d) c.an)
section iM
abbrev aQ:=Tw
abbrev ay (K a:Type*):=SX (fun _:K=>aQ) a (Zi aQ)
variable{K G:Type*}[Z0 K]
private def mQ:Zi aQ->Zb|some (Zw _)=>Zd|_=>Z1
def oh (aY Bp:K)(aF cq bad:G):ay K G:=ZH aY (fun _ symbol=>symbol) (Zr mQ (.push Bp (fun s=>s.AR .blank) (.load (fun _=>none) (.goto (fun _=>aF)))) (Zr (fun s=>decide (s=Y Ze)) (.load (fun _=>Zs) (.goto (fun _=>cq))) (.load (fun _=>Zs) (.goto (fun _=>bad)))))
def bI (a:AW K)(aY Bp:K)(b c:S)(k:K):S:=if k=aY then b else if k=Bp then c else a k
variable (N:G->ay K G)(T:AW K)
variable{aY Bp:K}{aF cq bad:G}(hne:aY≠Bp)
variable (aH:N aF=oh aY Bp aF cq bad)
end iM
end b3
@[simp]abbrev Z6{K L H0:Type*}{ak:K->Type*}[DecidableEq K](M:L->SX ak L H0):=b3.R (O M)
namespace a7
abbrev aQ:=Tw
abbrev aL:aQ:=Zw Zd
def W (n:H):S:=SK n aL
abbrev ay (K a:Type):=SX (fun _:K=>aQ) a Zb
def E{K a:Type}(l:a):ay K a:=.load (fun _=>Z1) (.goto (fun _=>l))
def ph{K b:Type}(e a:K)(d c:b):ay K b:=ZH e (fun _ x=>x.isSome) (Zr id (ZG a (fun _=>aL) (ZG a (fun _=>aL) (E d))) (E c))
def de{K c:Type}(e a:K)(f d:c)(b:Zb):ay K c:=ZH a (fun _ x=>x.isSome) (Zr id (ZG e (fun _=>aL) (E f)) (if b then ZG e (fun _=>aL) (E d)else E d))
abbrev B (m:H):=Zi (Zi (Z m))
def d6{m:H}(c a:S)(b:AW (Z m)):AW (B m)|none=>c|some Zs=>a|some (some i)=>b i
@[simp]private lemma Rx{m}(c a:S)(aU:AW (Z m)):d6 c a aU Zs=c:=rfl
@[simp]private lemma Rw{m}(c a:S)(aU:AW (Z m)):d6 c a aU (Y Zs)=a:=rfl
@[simp]private lemma RY{m}(c a x:S)(aU:AW (Z m)):Sb (d6 c a aU) Zs x=d6 x a aU:=by funext i;rcases i with _|(_|i)<;>rfl
@[simp]private lemma RX{m}(c a x:S)(aU:AW (Z m)):Sb (d6 c a aU) (Y Zs) x=d6 c x aU:=by funext i;rcases i with _|(_|i)<;>rfl
variable{m:H}
def fU{b:Type}(l:b)(c a:S)(d:AW (Z m)):Uf (fun _:B m=>aQ) b Zb:=⟨Y l,Z1,d6 c a d⟩
abbrev gf{a:Type}(M:a->ay (B m) a)(q:Zi (Uf (fun _:B m=>aQ) a Zb)):=q.bind (O M)
lemma Am{Ap:Type}(f:Ap->Ap)(q:H->H->Ap)(d:H)(h:∀n a,f (q (n+1) a)=q n (a+d))(n a:H):f^[n] (q n a)=q 0 (a+n*d):=by induction n generalizing a with|zero=>simp|succ n ih=>rw[Se,h,ih];simp only[Us,Vp];ac_rfl
lemma Fb{i:Type}(M:i->ay (B m) i)(h g f:i)(b:Zb)(k:M h=ph Zs (Y Zs) h g)(j:M g=de Zs (Y Zs) g f b)(n:H)(e:AW (Z m)):(gf M)^[3*n+2] (Y (fU h (W n) [] e))=Y (fU f (W (2*n+b.Ap)) [] e):=by
 let d:=fun c a=>Y (fU h (W c) (W a) e);let r:=fun a c=>Y (fU g (W c) (W a) e);have o (c a:H):gf M (d (c+1) a)=d c (a+2):=by simp[d,gf,fU,O,k,ph,E,Sd,W,Sg]
 have p (a:H):gf M (d 0 a)=r a 0:=by simp[d,r,gf,fU,O,k,ph,E,Sd,W]
 have l (a c:H):gf M (r (a+1) c)=r a (c+1):=by simp[r,gf,fU,O,j,de,E,Sd,W,Sg]
 have q (c:H):gf M (r 0 c)=Y (fU f (W (c+b.Ap)) [] e):=by cases b<;>simp[r,gf,fU,O,j,de,E,Sd,W,Sg]
 have h₁:(gf M)^[n+1] (d n 0)=r (2*n) 0:=by rw[SB,Am _ d 2 o n 0,Si,Ue n 2,p]
 have h₂:(gf M)^[2*n+1] (r (2*n) 0)=Y (fU f (W (2*n+b.Ap)) [] e):=by rw[SB,Am _ r 1 l (2*n) 0,Si,Vq,q]
 change (gf M)^[3*n+2] (d n 0)=_;rw[show 3*n+2=(2*n+1)+(n+1)by omega,Sf,h₁,h₂]
end a7
@[simp]abbrev Z5{A:Type*}(_:Bool)(s:Option A):=s.isSome
@[simp]abbrev Z4(_:Bool):=a7.aL
@[simp]abbrev Z3(_:Bool):=Computability.Γ'.comma
@[simp]abbrev Z2(_:Bool):=Computability.Γ'.bit false
open a7 (aL W E)
open b3 (bI)
namespace cy
open a7 (aQ ay)
abbrev sS (K a:Type):=Uf (fun _:K=>aQ) a Zb
abbrev R:=@b3.R
variable{K G:Type}[Z0 K]
def aG (l:G)(a:AW K)(aY Bp:K)(b c:S):sS K G:=⟨Y l,Z1,bI a aY Bp b c⟩
private def mQ:Zi aQ->Zb|some (Zw _)=>Zd|_=>Z1
private def kS:Zi aQ->Zb|some (Zw b)=>b|_=>Z1
def oh (aY Bp:K)(aF cq bad:G):ay K G:=ZR aY (fun _ s=>mQ s) (Zr id (ZH aY (fun _ s=>kS s) (ZG Bp Zw (E aF))) (ZH aY (fun _ s=>decide (s=Y Ze)) (Zr id (E cq) (E bad))))
def bB (An a8:K)(cd cq:G):ay K G:=a7.de a8 An cd cq Z1
@[simp]lemma pv (T:AW K)(aY Bp:K)(xs ys:S):bI T aY Bp xs ys aY=xs:=by simp[bI]
lemma gM (a:AW K){aY Bp:K}(hne:aY≠Bp)(c b:S):bI a aY Bp c b Bp=b:=by simp[bI,hne.symm]
lemma fK (a:AW K)(aY Bp:K)(d b c:S):Sb (bI a aY Bp d b) aY c=bI a aY Bp c b:=by funext k;by_cases h:k=aY<;>simp[bI,Sb,h]
lemma gz (a:AW K){aY Bp:K}(hne:aY≠Bp)(c e b:S):Sb (bI a aY Bp c e) Bp b=bI a aY Bp c b:=by
  funext k;by_cases d:k=Bp;·subst k;simp[bI,hne.symm]
  ·simp[bI,Sb,d]
variable (N:G->ay K G)(T:AW K)
variable{aY Bp:K}{aF cq bad:G}(hne:aY≠Bp)
variable (aH:N aF=oh aY Bp aF cq bad)
include hne aH in lemma yN (b:Zb)(a c:S):O N (aG aF T aY Bp (Zw b::a) c)=Y (aG aF T aY Bp a (Zw b::c)):=by simp[aG,O,aH,oh,E,Sd,mQ,kS,fK,gM T hne,gz T hne]
include aH in lemma Pe (a b:S):O N (aG aF T aY Bp (Ze::a) b)=Y (aG cq T aY Bp a b):=by simp[aG,O,aH,oh,Sd,mQ,E,fK]
include hne aH in lemma H9 (a:Za Zb)(d c:S):(Z6 N)^[a.Ao] (Y (aG aF T aY Bp (a.M .bit++d) c))=Y (aG aF T aY Bp d ((a.M .bit).A1++c)):=by induction a generalizing c with|nil=>rfl|cons b bs ih=>rw[Sl,Se];change (Z6 N)^[bs.Ao] (O N (aG aF T aY Bp (.bit b::(bs.M .bit++d)) c))=_;rw[yN N T hne aH,ih];simp
include hne aH in lemma H8 (a:Za Zb)(b c:S):(Z6 N)^[a.Ao+1] (Y (aG aF T aY Bp (a.M .bit++.comma::b) c))=Y (aG cq T aY Bp b ((a.M .bit).A1++c)):=by rw[SB,H9 N T hne aH];exact Pe N T aH _ _
variable{An a8:K}{cd bT:G}(hd:An≠a8)
variable (nZ:N cd=bB An a8 cd bT)
include hd nZ in lemma LD (n a:H):O N (aG cd T An a8 (W (n+1)) (W a))=Y (aG cd T An a8 (W n) (W (a+1))):=by simp[aG,O,nZ,bB,a7.de,E,Sd,W,Sg,fK,gM T hd,gz T hd]
include nZ in lemma LF (a:H):O N (aG cd T An a8 [] (W a))=Y (aG bT T An a8 [] (W a)):=by simp[aG,O,nZ,bB,a7.de,E,Sd,fK]
include hd nZ in lemma ks (n a:H):(Z6 N)^[n+1] (Y (aG cd T An a8 (W n) (W a)))=Y (aG bT T An a8 [] (W (a+n))):=by induction n generalizing a with|zero=>exact LF N T nZ a|succ n ih=>rw[Se];change (Z6 N)^[n+1] (O N (aG cd T An a8 (W (n+1)) (W a)))=_;rw[LD N T hd nZ,ih,show a+1+n=a+(n+1)by omega]
end cy
namespace bX
def encodeNatural (n:H):List Γ':=(encodeNat n).M Γ'.bit++[.comma]
def aS{n:H}(a:Bo n):Za Γ':=(St fun v:Z n=>St fun w:Z n=>Γ'.bit (a v w)).aj
def aE (a b:H){n:H}(c:Bo n):Za Γ':=encodeNatural a++encodeNatural b++encodeNatural n++aS c
lemma rN{n:H}(a:Bo n):(aS a).Ao=n^2:=by simp[aS,W9,Uk,SI,List.ofFn_const,Zy]
lemma DI (a b:H){n:H}(c:Bo n):(aE a b c).Ao=(encodeNat a).Ao+(encodeNat b).Ao+(encodeNat n).Ao+3+n^2:=by simp only[aE,encodeNatural,Su,Th,List.length_singleton,rN];omega
lemma Jr (a b:H){n:H}(c:Bo n):(encodeNat a).Ao+(encodeNat b).Ao+(encodeNat n).Ao+3<=(aE a b c).Ao:=by rw[DI];omega
lemma uw (a b:H){n:H}(c:Bo n):n^2<=(aE a b c).Ao:=by rw[DI];omega
lemma y2 (a b:H){n:H}(c:Bo n):n<=(aE a b c).Ao:=by
  apply le_trans _ (uw a b c);by_cases h:n=0;·simp[h]
  ·have:1<=n:=Nat.one_le_iff_ne_zero.mpr h;nlinarith
lemma w8 (p:Cr){n m:H}(h:n<=m):p.eval n<=p.eval m:=by induction p using Polynomial.induction_on' with|add p q hp hq=>simpa only[Tc]using add_le_add hp hq|monomial d a=>simpa only[Polynomial.eval_monomial]using SD a (TE h d)
end bX
open cy (fK gM gz pv)
namespace f8
open a7 (aQ ay)
open b3 (R)
variable{K Λ:Type}[Z0 K]
abbrev bU (K:Type):=Z 4↪K
def aq (p:bU K)(a:AW K)(d c b e:S):=bI (bI a (p 2) (p 3) b e) (p 0) (p 1) d c
def J (a:Λ)(b:AW K):cy.sS K Λ:=⟨Y a,Z1,b⟩
omit[Z0 K]in lemma n7 (p:bU K)(i j:Z 4)(h:i≠j):p i≠p j:=fun he=>h (p.ag he)
lemma DL (a:AW K){i j k:K}(b:k≠i)(c:k≠j)(x y z:S):Sb (bI a i j x y) k z=bI (Sb a k z) i j x y:=by
  funext u;by_cases h:u=k;·subst u;simp[bI,b,c]
  ·simp[bI,Sb,h]
@[simp]private lemma QL (p:bU K)(T idx mat B0 B7):aq p T idx mat B0 B7 (p 0)=idx:=pv ..
@[simp]private lemma QM (p:bU K)(T idx mat B0 B7):aq p T idx mat B0 B7 (p 1)=mat:=gM _ (n7 p 0 1 (by decide)) _ _
@[simp]private lemma IL (p:bU K)(T idx mat B0 B7):aq p T idx mat B0 B7 (p 2)=B0:=by simp[aq,bI]
@[simp]private lemma A8 (p:bU K)(T idx mat B0 B7):aq p T idx mat B0 B7 (p 3)=B7:=by simp[aq,bI]
@[simp]private lemma RH (p:bU K)(T idx mat B0 B7 x):Sb (aq p T idx mat B0 B7) (p 0) x=aq p T x mat B0 B7:=fK ..
@[simp]private lemma RI (p:bU K)(T idx mat B0 B7 x):Sb (aq p T idx mat B0 B7) (p 1) x=aq p T idx x B0 B7:=gz _ (n7 p 0 1 (by decide)) ..
@[simp]private lemma OJ (p:bU K)(T idx mat B0 B7 x):Sb (aq p T idx mat B0 B7) (p 2) x=aq p T idx mat x B7:=by simp only[aq,DL _ (n7 p 2 0 (by decide)) (n7 p 2 1 (by decide)),fK]
@[simp]private lemma Di (p:bU K)(T idx mat B0 B7 x):Sb (aq p T idx mat B0 B7) (p 3) x=aq p T idx mat B0 x:=by simp only[aq,DL _ (n7 p 3 0 (by decide)) (n7 p 3 1 (by decide)),gz _ (n7 p 2 3 (by decide))]
lemma lN (p:bU K)(T idx mat B0 B7){k:K}(h:∀i,k≠p i):aq p T idx mat B0 B7 k=T k:=by simp[aq,bI,h]
private def kS:Zi aQ->Zb|some (Zw b)=>b|_=>Z1
def dB (p:bU K)(a b:Λ):ay K Λ:=.pop (p 0) Z5 (.branch id (ZH (p 1) (fun _ x=>kS x) (ZG (p 2) Zw (E a))) (ZR (p 1) (fun _ x=>kS x) (ZG (p 3) Zw (E b))))
def de (p:bU K)(b a:Λ):ay K Λ:=.peek (p 2) Z5 (.branch id (ZH (p 2) (fun _ x=>kS x) (.push (p 1) .bit (.push (p 0) Z4 (E b)))) (E a))
variable (M:Λ->ay K Λ)(p:bU K)(dR aJ I:Λ)(hf:M dR=dB p dR aJ)(hr:M aJ=de p aJ I)(T:AW K)
include hf hr in lemma Nq (c:Za Zb)(b:Zb)(a d:S):(Z6 M)^[2*c.Ao+2] (Y (J dR (aq p T (W c.Ao) (c.M .bit++.bit b::a) [] d)))=Y (J I (aq p T (W c.Ao) (c.M .bit++.bit b::a) [] (.bit b::d))):=by
 let q:=fun (l:Λ)n mat B0 o=>Y (J l (aq p T (W n) mat B0 o));have f (xs:Za Zb)(B0:S):(Z6 M)^[xs.Ao+1] (q dR xs.Ao (xs.M .bit++.bit b::a) B0 d)=q aJ 0 (.bit b::a) ((xs.M .bit).A1++B0) (.bit b::d):=by induction xs generalizing B0 with|nil=>simp[q,R,J,O,hf,dB,E,kS,Sd,W]|cons x xs ih=>
   rw[Sl,Se];have h:Z6 M (q dR (xs.Ao+1) ((x::xs).M .bit++.bit b::a) B0 d)=q dR xs.Ao (xs.M .bit++.bit b::a) (.bit x::B0) d:=by simp[q,R,J,O,hf,dB,E,kS,Sd,W,Sg]
   rw[h,ih];simp
 have e (xs:Za Zb)(n:H)(mat o:S):(Z6 M)^[xs.Ao+1] (q aJ n mat (xs.M .bit) o)=q I (n+xs.Ao) ((xs.M .bit).A1++mat) [] o:=by induction xs generalizing n mat with|nil=>simp[q,R,J,O,hr,de,E,kS,Sd]|cons x xs ih=>
   rw[Sl,Se];have h:Z6 M (q aJ n mat ((x::xs).M .bit) o)=q aJ (n+1) (.bit x::mat) (xs.M .bit) o:=by simp[q,R,J,O,hr,de,E,kS,Sd,W,Sg]
   rw[h,ih];simp[SH,Sk 1]
 change (Z6 M)^[2*c.Ao+2] (q dR c.Ao (c.M .bit++.bit b::a) [] d)=_;rw[show 2*c.Ao+2=(c.Ao+1)+(c.Ao+1)by omega,Sf,f,Sj,<-Ve];have h:=e c.A1 0 (.bit b::a) (.bit b::d);simpa[q,Ve]using h
include hf hr in lemma Np (a:List Bool)(i:H)(c:i<a.Ao)(b:S):(Z6 M)^[2*i+2] (Y (J dR (aq p T (W i) (a.M .bit) [] b)))=Y (J I (aq p T (W i) (a.M .bit) [] (.bit a[i]::b))):=by
 have e:a.take i++a[i]::a.drop (i+1)=a:=by rw[<-Tb c,TK]
 have d:=congrArg (List.M Γ'.bit) e;simp only[TO,SG]at d;have h:=Nq M p dR aJ I hf hr T (a.take i) a[i] ((a.drop (i+1)).M .bit) b;simpa only[UK,UR c.le,d]using h
def mY{n:H}(a:Bo n)(z:Z (n*n)):Zb:=a (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
lemma Mj{n:H}(a:Bo n):(St (mY a)).M Γ'.bit=bX.aS a:=by
 rw[Uk,List.ofFn_mul];unfold bX.aS;apply congrArg List.aj;apply Zg St;funext i;apply Zg St;funext j;have h (z:Z (n*n))(hz:z.1=i.1*n+j.1):mY a z=a i j:=by
  have b:z=ZV (i,j):=by apply Ty;rw[hz];change i.1*n+j.1=j.1+n*i.1;ac_rfl
  simp[b,mY]
 exact Zg Zw (h _ rfl)
include hf hr in lemma Lu{n:H}(a:Bo n)(u v:Z n)(b:S):(Z6 M)^[2*(u.1*n+v.1)+2] (Y (J dR (aq p T (W (u.1*n+v.1)) (bX.aS a) [] b)))=Y (J I (aq p T (W (u.1*n+v.1)) (bX.aS a) [] (Zw (a u v)::b))):=by
 let j:=ZV (u,v);have c:j.1=u.1*n+v.1:=by change v.1+n*u.1=u.1*n+v.1;ac_rfl
 have hj':j.1<(St (mY a)).Ao:=by simp
 have h:=Np M p dR aJ I hf hr T (St (mY a)) j.1 hj' b;have d:(St (mY a))[j.1]=a u v:=by rw[UH];change mY a (ZV (u,v))=a u v;simp[mY]
 rw[d,Mj,c]at h;exact h
end f8
namespace bJ
open a7 (aQ ay)
open f8 (bU aq J)
open b3 (R)
def a0 (x:H):S:=W x++[Ze]
def V (a:Bq):S:=a.ah a0
@[simp]lemma k5 (x:H):(a0 x).Ao=x+1:=by simp[a0,W]
@[simp]lemma Nv:V []=[]:=rfl
@[simp]lemma jk (x:H)(xs):V (x::xs)=a0 x++V xs:=rfl
@[simp]lemma oa (xs ys):V (xs++ys)=V xs++V ys:=by simp[V]
lemma P2 (x:H)(s:S):W x++aL::s=W (x+1)++s:=by unfold W;rw[SE,Sh];rfl
@[simp]private lemma RV (x:H):(W x).count Ze=0:=by simp[W,W0]
@[simp]private lemma Rz (xs:Bq):(V xs).count .comma=xs.Ao:=by induction xs with|nil=>rfl|cons x xs ih=>simp[a0,List.count_append,ih]
lemma Nw (a:Bq)(s:aQ)(h:s∈V a):s=aL∨s=Ze:=by
 obtain⟨x,_,hs⟩:=List.mem_flatMap.mp h;rcases List.mem_append.mp hs with ht|hc;·exact We (List.mem_replicate.mp ht).2
 ·exact Vt (List.mem_singleton.mp hc)
variable{K Λ:Type}[Z0 K]
def lr (p:bU K)(a b:Λ):ay K Λ:=.peek (p 0) Z5 (.branch id (ZH (p 1) (fun _ x=>decide (x=Y Ze)) (Zr id (.pop (p 0) (fun _ _=>false) (.push (p 2) Z3 (E a))) (.push (p 2) Z4 (E a)))) (ZR (p 1) (fun _ x=>decide (x=Y Ze)) (Zr id (E b) (ZH (p 1) (fun _ _=>Z1) (.push (p 2) Z4 (.push (p 3) Z4 (E a)))))))
def de (p:bU K)(a b:Λ):ay K Λ:=.peek (p 2) Z5 (.branch id (ZH (p 2) (fun _ x=>decide (x=Y Ze)) (Zr id (.push (p 1) Z3 (.push (p 0) Z4 (E a))) (.push (p 1) Z4 (E a)))) (E b))
variable (M:Λ->ay K Λ)(p:bU K)(dC aJ I:Λ)(hs:M dC=lr p dC aJ)(hr:M aJ=de p aJ I)(T:AW K)
private def q (l:Λ)(i:H)(c b a:S):=Y (J l (aq p T (W i) c b a))
include hs in lemma OX (x i:H)(a b c:S):(Z6 M)^[x+1] (q p T dC (i+1) (a0 x++a) b c)=q p T dC i a ((a0 x).A1++b) c:=by induction x generalizing b with|zero=>simp[q,R,J,O,hs,lr,Sd,E,a0,W,Sg]|succ x ih=>
  have h:Z6 M (q p T dC (i+1) (a0 (x+1)++a) b c)=q p T dC (i+1) (a0 x++a) (aL::b) c:=by simp[q,R,J,O,hs,lr,Sd,E,a0,W,Sg]
  rw[Se,h,ih];simp[a0,W,Sg,Sh]
include hs in lemma OY (a:Bq)(b c d:S):(Z6 M)^[(V a).Ao] (q p T dC a.Ao (V a++b) c d)=q p T dC 0 b ((V a).A1++c) d:=by induction a generalizing c with|nil=>simp|cons x a ih=>rw[jk,Su,k5,Sk,Sf,Sh,Sl,OX M p dC aJ hs,ih];simp[Sh]
include hs in lemma Gz (x a:H)(b c:S):(Z6 M)^[x+1] (q p T dC 0 (a0 x++b) c (W a))=q p T aJ 0 (Ze::b) (W x++c) (W (a+x)):=by induction x generalizing a c with|zero=>simp[q,R,J,O,hs,lr,Sd,E,a0,W]|succ x ih=>
  have h:Z6 M (q p T dC 0 (a0 (x+1)++b) c (W a))=q p T dC 0 (a0 x++b) (aL::c) (W (a+1)):=by simp[q,R,J,O,hs,lr,Sd,E,a0,W,Sg]
  rw[Se,h,ih,P2,show a+1+x=a+(x+1)by omega]
include hr in lemma sR (c:S)(d:∀z∈c,z=aL∨z=Ze)(i:H)(b a:S):(Z6 M)^[c.Ao+1] (q p T aJ i b c a)=q p T I (i+c.count .comma) (c.A1++b) [] a:=by induction c generalizing i b with|nil=>simp[q,R,J,O,hr,de,Sd,E]|cons z zs ih=>
    have f:=d z Ub;have e:∀w∈zs,w=aL∨w=Ze:=fun w hw=>d w (TM _ hw);rw[Sl,Se];rcases f with rfl|rfl
    · have h:Z6 M (q p T aJ i b (aL::zs) a)=q p T aJ i (aL::b) zs a:=by simp[q,R,J,O,hr,de,Sd,E]
      rw[h,ih e];simp
    · have h:Z6 M (q p T aJ i b (.comma::zs) a)=q p T aJ (i+1) (Ze::b) zs a:=by simp[q,R,J,O,hr,de,Sd,E,W,Sg]
      rw[h,ih e];simp[SH,Sk 1]
include hs hr in lemma O5 (b:Bq)(x a:H)(c:S):(Z6 M)^[2*((V b).Ao+x)+2] (Y (J dC (aq p T (W b.Ao) (V b++a0 x++c) [] (W a))))=Y (J I (aq p T (W b.Ao) (V b++a0 x++c) [] (W (a+x)))):=by
 let d:=W x++(V b).A1;have e:∀z∈d,z=aL∨z=Ze:=by
  intro z hz;rcases List.mem_append.mp hz with h|h;·exact We (List.mem_replicate.mp h).2
  ·exact Nw b z (List.mem_reverse.mp h)
 have f:=sR M p aJ I hr T d e 0 (Ze::c) (W (a+x));have g:2*((V b).Ao+x)+2=(d.Ao+1)+((x+1)+(V b).Ao):=by simp only[d,Su,SL,W,Sn];omega
 change (Z6 M)^[_] (q p T dC b.Ao (V b++a0 x++c) [] (W a))=_;rw[g,Sf,Sf _ (x+1) (V b).Ao,Sh,OY M p dC aJ hs,Sj,Gz M p dC aJ hs];simpa[d,W,a0,List.count_append,List.count_reverse,W0,Tp,Sh,q]using f
include hs hr in lemma sg (b:Bq)(i:H)(d:i<b.Ao)(a:H):(Z6 M)^[2*((V (b.take i)).Ao+b[i])+2] (Y (J dC (aq p T (W i) (V b) [] (W a))))=Y (J I (aq p T (W i) (V b) [] (W (a+b[i])))):=by
 have h:b.take i++b[i]::b.drop (i+1)=b:=by rw[<-Tb d,TK]
 have c:=Zg V h;simp only[oa,jk]at c;have e:=O5 M p dC aJ I hs hr T (b.take i) b[i] a (V (b.drop (i+1)));simpa only[Sh,c,UK,UR d.le]using e
end bJ
open cy (bB)
namespace bf
open a7 (aQ ay)
open b3 (R)
variable{K Λ:Type}[Z0 K]
structure AG (K:Type)where
 Bb:K
 Bg:K
 B0:K
 sd:Bb≠Bg
 ts:B0≠Bb
 td:B0≠Bg
def J (a:Λ)(b:AW K):cy.sS K Λ:=⟨Y a,Z1,b⟩
def AG.aq (p:AG K)(b:AW K)(s a t:S):=bI (Sb b p.B0 t) p.Bb p.Bg s a
lemma A4 (a:AW K){s d k:K}(g:k≠s)(h:k≠d)(c e b:S):Sb (bI a s d c e) k b=bI (Sb a k b) s d c e:=by
  funext i;by_cases f:i=k;·subst i;simp[bI,g,h]
  ·simp[bI,Sb,f]
@[simp]private lemma A9 (p:AG K)(T s a t):p.aq T s a t p.Bb=s:=pv ..
@[simp]private lemma QK (p:AG K)(T s a t):p.aq T s a t p.Bg=a:=gM _ p.sd _ _
@[simp]private lemma IL (p:AG K)(T s a t):p.aq T s a t p.B0=t:=by simp[AG.aq,bI,p.ts,p.td]
@[simp]private lemma Dk (p:AG K)(T s a t x):Sb (p.aq T s a t) p.Bb x=p.aq T x a t:=fK ..
@[simp]private lemma RG (p:AG K)(T s a t x):Sb (p.aq T s a t) p.Bg x=p.aq T s x t:=gz _ p.sd ..
@[simp]private lemma OJ (p:AG K)(T s a t x):Sb (p.aq T s a t) p.B0 x=p.aq T s a x:=by simp[AG.aq,A4 _ p.ts p.td,UQ]
lemma lN (p:AG K)(T s a t){i:K}(c:i≠p.Bb)(d:i≠p.Bg)(b:i≠p.B0):p.aq T s a t i=T i:=by simp[AG.aq,bI,c,d,Ss b]
lemma zF (p:AG K)(T s a t x){i:K}(c:i≠p.Bb)(d:i≠p.Bg)(b:i≠p.B0):Sb (p.aq T s a t) i x=p.aq (Sb T i x) s a t:=by rw[AG.aq,A4 _ c d];congr 1;exact (W6 b _ _ _).symm
def cJ (p:AG K)(a b:Λ):ay K Λ:=.pop p.Bb Z5 (.branch id (.push p.Bg Z4 (.push p.B0 Z4 (E a))) (E b))
lemma ke (M:Λ->ay K Λ)(p:AG K)(e c f:Λ)(h:M e=cJ p e c)(g:M c=bB p.B0 p.Bb c f)(b:AW K)(n a:H):(Z6 M)^[2*n+2] (Y (J e (p.aq b (W n) (W a) [])))=Y (J f (p.aq b (W n) (W (a+n)) [])):=by
 let q:=fun (l:Λ)s d t=>Y (J l (p.aq b (W s) (W d) (W t)));have o (s d t:H):Z6 M (q e (s+1) d t)=q e s (d+1) (t+1):=by simp[q,R,J,O,h,cJ,E,Sd,W,Sg]
 have i (d t:H):Z6 M (q e 0 d t)=q c 0 d t:=by simp[q,R,J,O,h,cJ,E,Sd,W]
 have r (s d t:H):(Z6 M)^[s+1] (q e s d t)=q c 0 (d+s) (t+s):=by induction s generalizing d t with|zero=>simpa using i d t| succ s ih=>rw[Se,o,ih];congr 1<;>omega
 have k (s d t:H):Z6 M (q c s d (t+1))=q c (s+1) d t:=by simp[q,R,J,O,g,bB,a7.de,E,Sd,W,Sg]
 have m (s d:H):Z6 M (q c s d 0)=q f s d 0:=by simp[q,R,J,O,g,bB,a7.de,E,Sd,W]
 have j (s d t:H):(Z6 M)^[t+1] (q c s d t)=q f (s+t) d 0:=by induction t generalizing s with|zero=>simpa using m s d|succ t ih=>rw[Se,k,ih];congr 1;omega
 change (Z6 M)^[2*n+2] (q e n a 0)=q f n (a+n) 0;rw[show 2*n+2=(n+1)+(n+1)by omega,Sf,r,Si,j,Si]
lemma hY (M:Λ->ay K Λ)(p:AG K)(c b d:Λ)(f:M c=cJ p c b)(e:M b=bB p.B0 p.Bb b d)(a:AW K)(n:H):(Z6 M)^[2*n+2] (Y (J c (p.aq a (W n) [] [])))=Y (J d (p.aq a (W n) (W n) [])):=by simpa only[Si,show W 0=[]from rfl]using ke M p c b d f e a n 0
def v8 (M:Λ->ay K Λ)(p:AG K)(d c e:Λ)(g:M d=cJ p d c)(f:M c=bB p.B0 p.Bb c e)(b:AW K)(x a:H):Sa (O M) (J d (p.aq b (W x) (W a) [])) (Y (J e (p.aq b (W x) (W (a+x)) []))) (2*x+2):=⟨⟨_,ke M p d c e g f b x a⟩,Zf⟩
structure c1 (K:Type)extends AG K where
 ee:K
 aU:K
 l8:ee≠aU
 js:ee≠Bb∧ee≠Bg∧ee≠B0
 jm:aU≠Bb∧aU≠Bg∧aU≠B0
def c1.aq (p:c1 K)(a:AW K)(x Bp b n c:S):=p.toAG.aq (bI a p.ee p.aU n c) x Bp b
@[simp]private lemma QT (p:c1 K)(T x a t n s):p.aq T x a t n s p.ee=n:=by rw[c1.aq,lN _ _ _ _ _ p.js.1 p.js.2.1 p.js.2.2];exact pv ..
@[simp]private lemma QR (p:c1 K)(T x a t n s):p.aq T x a t n s p.aU=s:=by rw[c1.aq,lN _ _ _ _ _ p.jm.1 p.jm.2.1 p.jm.2.2];exact gM _ p.l8 _ _
@[simp]private lemma RN (p:c1 K)(T x a t n s v):Sb (p.aq T x a t n s) p.ee v=p.aq T x a t v s:=by simp only[c1.aq,zF _ _ _ _ _ _ p.js.1 p.js.2.1 p.js.2.2,fK]
@[simp]private lemma RL (p:c1 K)(T x a t n s v):Sb (p.aq T x a t n s) p.aU v=p.aq T x a t n v:=by simp only[c1.aq,zF _ _ _ _ _ _ p.jm.1 p.jm.2.1 p.jm.2.2,gz _ p.l8]
def ig (p:c1 K)(a b:Λ):ay K Λ:=.pop p.ee Z5 (.branch id (.push p.aU Z4 (E a)) (E b))
lemma n1 (M:Λ->ay K Λ)(p:c1 K)(e c g d f:Λ)(i:M e=ig p c d)(t:M c=cJ p.toAG c g)(y:M g=bB p.B0 p.Bb g e)(j:M d=bB p.aU p.ee d f)(b:AW K)(x n a:H):(Z6 M)^[n*(2*x+4)+2] (Y (J e (p.aq b (W x) (W a) [] (W n) [])))=Y (J f (p.aq b (W x) (W (a+n*x)) [] (W n) [])):=by
 let q:=fun (l:Λ)n s a=>Y (J l (p.aq b (W x) (W a) [] (W n) (W s)));have w (n s a:H):Z6 M (q e (n+1) s a)=q c n (s+1) a:=by simp[q,R,J,O,i,ig,E,Sd,W,Sg]
 have o (s a:H):Z6 M (q e 0 s a)=q d 0 s a:=by simp[q,R,J,O,i,ig,E,Sd,W]
 have u (n s a:H):(Z6 M)^[2*x+2] (q c n s a)=q e n s (a+x):=ke M p.toAG c g e t y (bI b p.ee p.aU (W n) (W s)) x a;have r (n s a:H):(Z6 M)^[n*(2*x+3)+1] (q e n s a)=q d 0 (s+n) (a+n*x):=by induction n generalizing s a with|zero=>simpa using o s a|succ n ih=>
   have h:(n+1)*(2*x+3)+1=(n*(2*x+3)+1)+((2*x+2)+1):=by rw[Us,Vp];omega
   rw[h,Sf,Se (Z6 M) (2*x+2),w,u,ih,Us,Vp];congr 1<;>omega
 have m (n s a:H):Z6 M (q d n (s+1) a)=q d (n+1) s a:=by simp[q,R,J,O,j,bB,a7.de,E,Sd,W,Sg]
 have v (n a:H):Z6 M (q d n 0 a)=q f n 0 a:=by simp[q,R,J,O,j,bB,a7.de,E,Sd,W]
 have k (n s a:H):(Z6 M)^[s+1] (q d n s a)=q f (n+s) 0 a:=by induction s generalizing n with|zero=>simpa using v n a|succ s ih=>rw[Se,m,ih];congr 1;omega
 have h:n*(2*x+4)+2=(n+1)+(n*(2*x+3)+1):=by ring
 change (Z6 M)^[n*(2*x+4)+2] (q e n 0 a)=q f n 0 (a+n*x);rw[h,Sf,r,Si,k,Si]
def LI (M:Λ->ay K Λ)(p:c1 K)(d c f e g:Λ)(h:M d=ig p c e)(k:M c=cJ p.toAG c f)(j:M f=bB p.B0 p.Bb f d)(i:M e=bB p.aU p.ee e g)(b:AW K)(x n a:H):Sa (O M) (J d (p.aq b (W x) (W a) [] (W n) [])) (Y (J g (p.aq b (W x) (W (a+n*x)) [] (W n) []))) (n*(2*x+4)+2):=⟨⟨_,n1 M p d c f e g h k j i b x n a⟩,Zf⟩
end bf
@[simp]abbrev Z7{K L:Type}(l:L)(b:AW K):=Y (bf.J l b)
open bJ (V)
open bf (AG)
namespace ck
open a7 (aQ ay)
open bf (J)
open b3 (R)
variable{K Λ:Type}[Z0 K]
def c6 (k:K)(c:ay K Λ)(d:aQ->ay K Λ):ay K Λ:=let a:=fun s=>ZH k (fun _ _=>Z1) (d s)
 let b:=fun s yes no=>ZR k (fun _ x=>decide (x=Y s)) (Zr id yes no)
 .peek k Z5 (.branch id (b Ze (a Ze) (b (Zw Zd) (a (Zw Zd)) (b (Zw Z1) (a (Zw Z1)) (b .bra (a .bra) (b .ket (a .ket) (a .blank)))))) c)
def dB (p:AG K)(a b:Λ):ay K Λ:=c6 p.Bb (E b) fun s=>ZG p.B0 (fun _=>s) (E a)
def dW (p:AG K)(b a:Λ):ay K Λ:=c6 p.B0 (E a) fun s=>ZG p.Bb (fun _=>s) (ZG p.Bg (fun _=>s) (E b))
variable (M:Λ->ay K Λ)(p:AG K)(dR aR I:Λ)(hf:M dR=dB p dR aR)(hb:M aR=dW p aR I)(T:AW K)
private def q (l:Λ)(s d t:S):=Z7 l (p.aq T s d t)
include hf in lemma Iq (c a Bg:S):(Z6 M)^[c.Ao+1] (q p T dR c Bg a)=q p T aR [] Bg (c.A1++a):=by induction c generalizing a with|nil=>simp[q,R,J,O,hf,dB,c6,Sd,E]|cons z zs ih=>
  have h:Z6 M (q p T dR (z::zs) Bg a)=q p T dR zs Bg (z::a):=by cases z with|bit b=>cases b<;>simp[q,R,J,O,hf,dB,c6,Sd,E]|_=>simp[q,R,J,O,hf,dB,c6,Sd,E]
  rw[Sl,Se,h,ih];simp
include hb in lemma Et (a Bb Bg:S):(Z6 M)^[a.Ao+1] (q p T aR Bb Bg a)=q p T I (a.A1++Bb) (a.A1++Bg) []:=by induction a generalizing Bb Bg with|nil=>simp[q,R,J,O,hb,dW,c6,Sd,E]|cons z zs ih=>
  have h:Z6 M (q p T aR Bb Bg (z::zs))=q p T aR (z::Bb) (z::Bg) zs:=by cases z with|bit b=>cases b<;>simp[q,R,J,O,hb,dW,c6,Sd,E]|_=>simp[q,R,J,O,hb,dW,c6,Sd,E]
  rw[Sl,Se,h,ih];simp
include hf hb in lemma eI (a b:S):(Z6 M)^[2*a.Ao+2] (Z7 dR (p.aq T a b []))=Z7 I (p.aq T a (a++b) []):=by change (Z6 M)^[_] (q p T dR a b [])=_;rw[show 2*a.Ao+2=(a.Ao+1)+(a.Ao+1)by omega,Sf,Iq M p dR aR hf,Sj];simpa[q]using Et M p aR I hb T a.A1 [] b
end ck
namespace d3
open a7 (aQ ay)
open bf (J)
open b3 (R)
variable{K Λ:Type}[Z0 K]
def eT (p:AG K)(b:Λ)(a:Zh->Λ):ay K Λ:=.peek p.Bb Z5 (.branch id (.peek p.Bg Z5 (.branch id (ZH p.Bb (fun v _=>v) (ZH p.Bg (fun v _=>v) (.push p.B0 Z4 (E b)))) (E (a .gt)))) (.peek p.Bg Z5 (.branch id (E (a .lt)) (E (a .eq)))))
def eW (p:AG K)(a bT:Λ):ay K Λ:=.pop p.B0 Z5 (.branch id (.push p.Bb Z4 (.push p.Bg Z4 (E a))) (E bT))
lemma qS (M:Λ->ay K Λ)(p:AG K)(aF:Λ)(d e:Zh->Λ)(v:M aF=eT p aF d)(l:∀o,M (d o)=eW p (d o) (e o))(c:AW K)(a b:H):(Z6 M)^[2*min a b+2] (Z7 aF (p.aq c (W a) (W b) []))=Z7 (e (compare a b)) (p.aq c (W a) (W b) []):=by
 let q:=fun (pc:Λ)(x y t:H)=>Z7 pc (p.aq c (W x) (W y) (W t));have f (x y t:H):Z6 M (q aF (x+1) (y+1) t)=q aF x y (t+1):=by simp[q,R,J,O,v,eT,Sd,E,W,Sg]
 have n (k x y t:H):(Z6 M)^[k] (q aF (x+k) (y+k) t)=q aF x y (t+k):=by induction k generalizing t with|zero=>simp|succ k ih=>rw[Se,show x+(k+1)=(x+k)+1 by omega,show y+(k+1)=(y+k)+1 by omega,f,ih,show t+1+k=t+(k+1)by omega]
 have m (x y t:H)(i:x=0∨y=0):Z6 M (q aF x y t)=q (d (compare x y)) x y t:=by cases x<;>cases y<;>simp_all[q,R,J,O,eT,Sd,E,W,Sg,Sy]
 have w (o:Zh)(x y t:H):Z6 M (q (d o) x y (t+1))=q (d o) (x+1) (y+1) t:=by simp[q,R,J,O,l,eW,Sd,E,W,Sg]
 have u (o:Zh)(x y:H):Z6 M (q (d o) x y 0)=q (e o) x y 0:=by simp[q,R,J,O,l,eW,Sd,E,W]
 have s (o:Ordering)(t x y:H):(Z6 M)^[t+1] (q (d o) x y t)=q (e o) (x+t) (y+t) 0:=by induction t generalizing x y with|zero=>simpa using u o x y|succ t ih=>rw[Se,w,ih,show x+1+t=x+(t+1)by omega,show y+1+t=y+(t+1)by omega]
 let k:=min a b;let x:=a-k;let y:=b-k;have h:x+k=a:=by dsimp[x,k];omega
 have g:y+k=b:=by dsimp[y,k];omega
 have i:x=0∨y=0:=by dsimp[x,y,k];omega
 have r:Zo x y=Zo a b:=by rw[<-h,<-g];simp[Sy]
 have j:=n k x y 0;rw[h,g,Si]at j;change (Z6 M)^[2*k+2] (q aF a b 0)=q (e (compare a b)) a b 0;rw[show 2*k+2=(k+1)+(k+1)by omega,Sf,SB (Z6 M) k (q aF a b 0),j,m x y k i,s,h,g,r]
lemma g2 (M:Λ->ay K Λ)(p:AG K)(aF:Λ)(d e:Zh->Λ)(i:M aF=eT p aF d)(f:∀o,M (d o)=eW p (d o) (e o))(c:AW K)(a b:H)(l:c p.Bb=W a)(h:c p.Bg=W b)(j:c p.B0=[]):(Z6 M)^[2*min a b+2] (Z7 aF c)=Z7 (e (compare a b)) c:=by
 have g:p.aq c (W a) (W b) []=c:=by
  funext k;by_cases h₁:k=p.Bb;·subst k;simp[l]
  by_cases h₂:k=p.Bg;·subst k;simp[h]
  by_cases h₃:k=p.B0;·subst k;simp[j]
  exact bf.lN p c _ _ _ h₁ h₂ h₃
 simpa only[g]using qS M p aF d e i f c a b
end d3
namespace cS
open ea iN
abbrev a3 (m:H):=Be m
abbrev bx (m:H):=Bo m
def dN{n:H}(A:bx n)(a m:H)(b:a+m<=n):bx m:=fun i j=>A ⟨a+i.1,by omega⟩ ⟨a+j.1,by omega⟩
def mE{k m:H}(a:k<=m):Z k⊕Z (m-k)≃Z m:=finSumFinEquiv.trans (finCongr (by omega))
def gm{m k:H}(c:k<=m)(b:a3 k)(a:a3 (m-k)):a3 m:=(mE c).symm.trans ((b.sumCongr a).trans (mE c))
lemma BL{m k:H}(c:k<=m)(a:a3 k)(b:a3 (m-k))(i:Z m)(e:i.1<k):(gm c a b i).1=(a ⟨i.1,e⟩).1:=by let u:Z k:=⟨i.1,e⟩;have d:mE c (Z9 u)=i:=Ty rfl;change ((mE c) ((a.sumCongr b) ((mE c).symm i))).1=(a u).1;rw[<-d,TG];rfl
lemma BM{m k:H}(c:k<=m)(b:a3 k)(a:a3 (m-k))(i:Z m)(e:k<=i.1):(gm c b a i).1=k+(a ⟨i.1-k,by omega⟩).1:=by
 let v:Z (m-k):=⟨i.1-k,by omega⟩;have d:mE c (Tg v)=i:=by apply Ty;change k+(i.1-k)=i.1;omega
 change ((mE c) ((b.sumCongr a) ((mE c).symm i))).1=k+(a v).1;rw[<-d,TG];rfl
lemma HP{m k:H}(e:k<=m)(b:a3 k)(a:a3 (m-k))(c:a3 m)(f:∀i:Z m,∀d:i.1<k,(c i).1=(b ⟨i.1,d⟩).1)(g:∀i:Z m,∀d:k≤ i.1,(c i).1=k+(a ⟨i.1-k,by omega⟩).1):c=gm e b a:=by
 ext i;by_cases d:i.1<k;·exact (f i d).trans (BL e b a i d).symm
 ·exact (g i (by omega)).trans (BM e b a i (by omega)).symm
abbrev f6 (m:H):=∀(k:H),0<k->k< m->a3 k×a3 (m-k)
private def b2{m:H}(b:f6 m)(i:Z m):a3 m:=if hp:0< i.1 then let a:=b i.1 hp i.2
  gm i.2.le a.1 a.2 else Sq _
def gw{m:H}(A:bx m)(b:a3 m)(a:f6 m):a3 m:=cP (cost A) b ((Sr m).M (b2 a))
lemma Fv{m:H}(A:bx m)(a:a3 m)(b:f6 m):cost A (gw A a b)<=cost A a:=zT _ _ _ Ub
lemma Fw{m:H}(A:bx m)(d:a3 m)(c:f6 m)(k:H)(b:0<k)(a:k< m):cost A (gw A d c)<=cost A (gm a.le (c k b a).1 (c k b a).2):=by apply zT;apply TM;apply List.mem_map.mpr;exact⟨⟨k,a⟩,TP _,by simp[b2,b]⟩
def eX{n:H}(A:bx n)(b:∀a m,a+m≤n->a3 m)(a m:H)(h:a+m≤n):a3 m:=gw (dN A a m h) (b a m h) (fun k t9 hlt=>(eX A b a k (by omega),eX A b (a+k) (m-k) (by omega)))termination_by m decreasing_by all_goals omega
lemma O0{n:H}(A:bx n)(b:∀a m,a+m≤n->a3 m)(a m:H)(h:a+m<=n):cost (dN A a m h) (eX A b a m h)<=cost (dN A a m h) (b a m h):=by rw[eX];apply Fv
lemma O1{n:H}(A:bx n)(d:∀a m,a+m≤n->a3 m)(a m:H)(h:a+m<=n)(l:2<=m)(k:H)(g:(m+2)/3<=k)(j:k<=(2*m)/3)(c:a3 m)(e:∀i:Z m,∀hi:i.1<k,(c i).1=(eX A d a k (by omega) ⟨i.1,hi⟩).1)(f:∀i:Z m,∀hi:k≤ i.1,(c i).1=k+(eX A d (a+k) (m-k) (by omega) ⟨i.1-k,by omega⟩).1):cost (dN A a m h) (eX A d a m h)<=cost (dN A a m h) c:=by
 have b:k< m:=by omega
 rw[HP b.le (eX A d a k (by omega)) (eX A d (a+k) (m-k) (by omega)) c e f];conv_lhs=>rw[eX]
 exact Fw _ _ _ k (by omega) b
end cS
namespace bP
open cS
abbrev c2:=Za (Σm:H,Za (a3 m))
def dh?(a m:H):c2->Zi (a3 m)
 | []=>Zs
 |⟨aD,Br⟩::older=>if eq:aD=m then ((eq▸Br):Za (a3 m))[a]?else dh? a m older
def a6 (b:c2)(a m:H):a3 m:=(dh? a m b).AR (Sq _)
abbrev e3 (n:H):=∀a m,a+m≤n->a3 m
def lV{n:H}(A:bx n)(c:e3 n)(m:H)(d:m<=n)(b:c2):Za (a3 m):=St (fun a:Z (n+1-m)=>gw (dN A a.1 m (by omega)) (c a.1 m (by omega)) (fun k _ _=>(a6 b a.1 k,a6 b (a.1+k) (m-k))))
def dk{n:H}(A:bx n)(a:e3 n):(dS:H)->dS<=n+1->c2|0,_=>[]|m+1,h=>let b:=dk A a m (by omega)
  ⟨m,lV A a m (by omega) b⟩::b
lemma rJ{n:H}(A:bx n)(f:e3 n)(e:H)(g:e<=n+1)(a m:H)(h:a+m<=n)(l:m<e):dh? a m (dk A f e g)=Y (eX A f a m h):=by induction e generalizing a m with|zero=>omega|succ d ih=>
    have o:d<=n:=by omega
    by_cases i:d=m
    · subst m;have j:a<n+1-d:=by omega
      simp[dk,dh?,lV,j];rw[eX];congr 1;funext k hp hk;have c:=ih (by omega) a k (by omega) hk;have b:=ih (by omega) (a+k) (d-k) (by omega) (by omega);simp only[a6,c,b,Tx]
    ·simp only[dk,dh?,dif_neg i];exact ih (by omega) a m h (by omega)
def j1{n:H}(A:bx n)(a:e3 n):a3 n:=a6 (dk A a (n+1) Zf) 0 n
lemma CN{n:H}(A:bx n)(a:e3 n):j1 A a=eX A a 0 n (Si n).le:=by simp only[j1,a6,rJ A a (n+1) Zf 0 n (by omega) (by omega),Tx]
def k3 (a:c2):H:=(a.M (fun r=>r.2.Ao)).H0
lemma AN{n:H}(A:bx n)(b:e3 n)(a:H)(h:a<=n+1):k3 (dk A b a h)=∑m∈Tu a,(n+1-m):=by induction a with|zero=>simp[dk,k3]|succ d ih=>change (lV A b d (by omega) (dk A b d (by omega))).Ao+k3 (dk A b d (by omega))=_;rw[ih,Ug];simp[lV,Sk]
lemma Ix{n:H}(A:bx n)(a:e3 n):k3 (dk A a (n+1) Zf)=(n+2).choose 2:=by rw[AN];calc _=∑m∈Tu (n+1),((n+1-1-m)+1):=by apply Up rfl;intro m hm;have:=Finset.mem_range.mp hm;omega
  _=∑m∈Tu (n+1),(m+1):=Finset.sum_range_reflect (fun m=>m+1) _
  _=(n+2).choose 2:=by simpa using Nat.sum_range_add_choose n 1
end bP
section
open scoped BigOperators
namespace OMA.oz
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
lemma BJ{n:H}{b:Bo n}(c:IsTournament ⟨n,b⟩){m:H}(a:Z m↪Z n):IsTournament ⟨m,fun i j=>b (a i) (a j)⟩:=⟨fun i=>c.1 (a i),fun i j hij=>c.2 (a i) (a j) (a.ag.ne hij)⟩
lemma tN{n:H}(a:Bo n)(b c:Be n):cost a (b.trans c)=cost (fun i j=>a (b.symm i) (b.symm j)) c:=by unfold cost;apply Uj (b.prodCongr b);rintro⟨u,v⟩;simp only[SY,SA,true_and];simp
lemma n9{n:H}(a:Be n)(v:Z n):(a v).1=(Finset.univ.filter (fun u:Z n=>a u<a v)).Ao:=by rw[<-Fin.card_Iio (a v)];apply Uj a.symm;intro i;simp
lemma LJ{α:Type*}[Z0 α](A ah:Zx α):Te ((A.Ao:ℤ)-(ah.Ao:ℤ))<=(A\ah).Ao+(ah\A).Ao:=by have a:=UE A ah;have b:=UE ah A;rw[Finset.inter_comm ah A]at b;omega
lemma AC{α:Type}[Zc α][Z0 α](ok ai af:α->α->Prop)[DecidableRel ok][DecidableRel ai][DecidableRel af](l:∀i j,ok i j∧¬ai i j↔af i j)(m:∀i j,ai i j∧¬ok i j↔af j i):(∑j,Te (((Finset.univ.filter (ok · j)).Ao:ℤ)-(Finset.univ.filter (ai · j)).Ao))<=2*((Sz:Finset (α×α)).filter (fun e=>af e.1 e.2)).Ao:=by
 have d (p q z:α->Prop)[ZA p][ZA q][ZA z](h:∀i,p i∧¬q i↔z i):Finset.univ.filter p\Finset.univ.filter q=Finset.univ.filter z:=by ext i;simpa using h i
 have g j:=LJ (Finset.univ.filter (ok · j)) (Finset.univ.filter (ai · j));simp_rw[d _ _ _ (l · _),d _ _ _ (m · _)]at g;apply (SQ (fun j _=>g j)).trans_eq;let b (x y:α):H:=if af x y then 1 else 0;have a j:(Finset.univ.filter (af j ·)).Ao=∑i,b j i:=by simp[b,Tl]
 have c j:(Finset.univ.filter (af · j)).Ao=∑i,b i j:=by simp[b,Tl]
 have k:((Sz:Finset (α×α)).filter (fun e=>af e.1 e.2)).Ao=∑i,∑j,b i j:=by rw[<-TJ (fun e:α×α=>b e.1 e.2)];simp[b,Tl]
 simp_rw[a,c];rw[SM,US (f:=fun j i=>b i j),k,two_mul]
lemma Ip{n:H}(c d:Be n):(∑v:Z n,Te ((c v:ℤ)-(d v:ℤ)))<=2*((Sz:Zx (Z n×Z n)).filter (fun e=>c e.1<c e.2∧d e.2<d e.1)).Ao:=by
 simp_rw[n9 c,n9 d];apply AC (fun i j=>c i<c j) (fun i j=>d i<d j) (fun i j=>c i<c j∧d j<d i)<;>intro i j;all_goals by_cases h:i=j
 all_goals first|subst j;simp|have a:=c.ag.ne h;have b:=d.ag.ne h;grind
lemma KQ{n:H}(g:Be n):((Sz:Finset (Z n×Z n)).filter (fun e=>g e.1<g e.2∧e.2<e.1)).Ao<=∑v:Z n,Te ((g v:ℤ)-(v:ℤ)):=by
  let k (v:Z n):=Finset.Ioc (min v.1 (g v).1) (max v.1 (g v).1);let f (e:Z n×Z n):Σ_:Z n,H:=if e.1<=g e.2 then⟨e.2,e.1.1⟩else⟨e.1,(g e.2).1⟩;have l:((Sz:Zx (Z n×Z n)).filter (fun e=>g e.1<g e.2∧e.2<e.1)).Ao<=(Finset.univ.sigma k).Ao:=by
    apply Ud f;·intro⟨j,i⟩h;obtain⟨a,b⟩:=(Finset.mem_filter.mp h).2;dsimp only at a b;by_cases c:j<=g i<;>simp[f,c,k]<;>omega
    · intro⟨j,i⟩h⟨v,u⟩h' eq;obtain⟨a,b⟩:=(Finset.mem_filter.mp h).2;obtain⟨a',b'⟩:=(Finset.mem_filter.mp h').2;dsimp only at a b a' b';have e:=Zg Sigma.fst eq;have z:=Zg (fun p:Σ_:Z n,H=>p.2) eq;by_cases c:j<=g i<;>by_cases d:v<=g u<;>simp only[f,c,d,Zp,Zk]at e z;·exact Prod.ext (Ty z) e
      ·subst v;omega
      ·subst j;omega
      ·exact Prod.ext e (g.ag (Ty z))
  apply l.trans_eq;rw[Finset.card_sigma];apply Up rfl;intro v _;simp only[k,Nat.card_Ioc];omega
lemma KP{n:H}(c a:Be n):((Sz:Zx (Z n×Z n)).filter (fun e=>c e.1<c e.2∧a e.2<a e.1)).Ao<=∑v:Z n,Te ((c v:ℤ)-(a v:ℤ)):=by let b:=a.symm.trans c;calc _=((Sz:Finset (Z n×Z n)).filter (fun e=>b e.1<b e.2∧e.2<e.1)).Ao:=by apply Uj (a.prodCongr a);rintro⟨i,j⟩;simp only[SY,SA,true_and];simp[b]
    _<=_:=KQ b
    _=_:=by simpa[b]using UW a.symm (fun i=>Te ((c i:ℤ)-(a i:ℤ)))
lemma z3{α:Type}[Zc α](ok ai A1:α->Prop)[ZA ok][ZA ai][ZA A1](h:∀x,ok x->ai x∨A1 x):(Finset.univ.filter ok).Ao<=(Finset.univ.filter ai).Ao+(Finset.univ.filter A1).Ao:=by classical apply (TD ?_).trans (Um _ _);intro x hx;simpa using h x (Finset.mem_filter.mp hx).2
lemma KO{n:H}{c:Bo n}(j:IsTournament ⟨n,c⟩)(d f:Be n):((Sz:Zx (Z n×Z n)).filter (fun e=>d e.1<d e.2∧f e.2<f e.1)).Ao<=cost c d+cost c f:=by
  let ah (e:Z n×Z n):=c e.2 e.1=Zd∧d e.1<d e.2;have g:(Finset.univ.filter ah).Ao=cost c d:=by apply Uj (W5 _ _);rintro⟨u,v⟩;simp[ah]
  rw[<-g];unfold cost;apply z3;rintro⟨u,v⟩⟨a,b⟩;by_cases h:c u v=Zd;·exact .inr ⟨h,b⟩
  ·have i:u≠v:=fun e=>(ne_of_lt a) (Zg d e);have k:=j.2 u v i;exact .inl ⟨by cases e:c v u<;>simp_all,a⟩
lemma GQ{n:H}(d:Bo n)(c f:Be n):cost d f<=cost d c+((Sz:Zx (Z n×Z n)).filter (fun e=>c e.1<c e.2∧f e.2<f e.1)).Ao:=by unfold cost;apply z3;rintro⟨u,v⟩⟨a,b⟩;have g:c v≠c u:=c.ag.ne fun e=>b.ne (congrArg f e);grind
lemma FC{n:H}{c:Bo n}(e:IsTournament ⟨n,c⟩)(d:Be n):(∑v:Z n,Te ((d v:ℤ)-((Finset.univ.filter (fun u:Z n=>c u v=true)).Ao:ℤ)))<=2*cost c d:=by
 simp_rw[n9 d];conv_lhs=>enter[2,v];rw[show∀a b:ℤ,(a-b).natAbs=(b-a).natAbs by intros;omega]
 apply AC (fun i j=>c i j=Zd) (fun i j=>d i<d j) (fun i j=>c i j=Zd∧d j<d i)<;>intro i j;all_goals by_cases h:i=j
 all_goals first|subst j;have f:c i i=false:=e.1 i;simp[f]|have a:=d.ag.ne h;have b:=e.2 i j h;grind
lemma FD{n:H}(a:Z n->ℤ)(b k:Be n)(w:∀u v:Z n,b u<b v->a u≤a v):(∑v:Z n,Te ((b v:ℤ)-a v))<=∑v:Z n,Te ((k v:ℤ)-a v):=by
  let e (j:H):ℤ:=if h:j<n then if a (b.symm ⟨j,h⟩)<=j then 1 else-1 else 0;let p (j:H):=∑t∈Tu j,e t;let f (v:Z n)(j:H):ℤ:=((j:ℤ)-a v).natAbs-p j;have c j:p (j+1)=p j+e j:=Ug ..;have o{u v}(h:b u<=b v):a u<=a v:=by
    obtain h|h:=lt_or_eq_of_le h;·exact w _ _ h
    ·rw[b.ag h]
  have m (g:H->ℤ){s t:H}(h:s≤t)(hg:∀j,s≤j->j<t->g j≤g (j+1)):g s≤g t:=by induction t,h using Nat.le_induction with|base=>exact Zf|succ j hj ih=>exact (ih (fun x l r=>hg x l (by omega))).trans (hg j hj (by omega))
  have q (v j:Z n):f v (b v).1<=f v j.1:=by
    rcases le_total (b v).1 j.1 with h|h
    · apply m _ h;intro t lo hi;have d:t<n:=by omega
      have z:=o (u:=v) (v:=b.symm ⟨t,d⟩) (by simpa using (show b v<=⟨t,d⟩from lo));simp only[f,c,e,ZI d,TU,Vh];split<;>omega
    ·have z:=m (fun t=>-f v t) h (by
        intro t lo hi;have d:t<n:=by have:=(b v).2;omega
        have z:=o (u:=b.symm ⟨t,d⟩) (v:=v) (by simpa using (show (⟨t,d⟩:Z n)<=b v from hi.le));simp only[f,c,e,ZI d,TU,Vh];split<;>omega);omega
  have z:=SQ (s:=Sz) (fun i _=>q i (k i));dsimp only[f]at z;rw[TH,TH,UW b (fun i:Z n=>p i.1),UW k (fun i:Z n=>p i.1),sub_le_sub_iff_right]at z;exact_mod_cast z
lemma GJ{n:H}{a:Bo n}(e:IsTournament ⟨n,a⟩)(b c:Be n)(g:∀u v:Z n,b u<b v->(Finset.univ.filter (fun x:Z n=>a x u=true)).Ao<=(Finset.univ.filter (fun x:Z n=>a x v=true)).Ao):cost a b<=5*cost a c:=by
 let d:Z n->ℤ:=fun v=>((Finset.univ.filter (fun x:Z n=>a x v=true)).Ao:ℤ);have f:∀u v:Z n,b u<b v->d u≤d v:=by intro u v huv;dsimp only[d];exact_mod_cast g u v huv
 have k:(∑v:Z n,Te ((c v:ℤ)-d v))<=2*cost a c:=FC e c;have l:(∑v:Z n,Te ((b v:ℤ)-d v))<=∑v:Z n,Te ((c v:ℤ)-d v):=FD d b c f;have h:(∑v:Z n,Te ((c v:ℤ)-(b v:ℤ)))<=(∑v:Z n,Te ((c v:ℤ)-d v))+(∑v:Z n,Te ((b v:ℤ)-d v)):=by rw[<-SM];refine SQ fun v _=>?_;omega
 have j:=GQ a c b;have i:=KP c b;omega
lemma AP{m k:H}(c:k<=m)(b:Be k)(a:Vn (Z (m-k))):∃τ_cat:Be m,(∀i:Z m,∀hi:i.1<k,(τ_cat i).1=(b ⟨i.1,hi⟩).1)∧(∀i:Z m,∀hi:k≤ i.1,(τ_cat i).1=k+(a ⟨i.1-k,by omega⟩).1):=by
  let e:(Z k⊕Z (m-k))≃Z m:=finSumFinEquiv.trans (finCongr (by omega));refine⟨e.permCongr (b.sumCongr a),?_,?_⟩<;>intro i hi
  · have h:i=e (.inl ⟨i.1,hi⟩):=Ty rfl;conv_lhs=>rw[ZZ,h,e.symm_apply_apply]
    rfl
  ·let j:Z (m-k):=⟨i.1-k,by omega⟩;have h:i=e (.inr j):=Ty (show i.1=k+(i.1-k)by omega);change _=k+(a j).1;rw[ZZ,h,e.symm_apply_apply];rfl
lemma H3{m k:H}(n:k<=m)(a:Be m)(c:∀i:Z m,(a i).1<k↔i.1<k):∃(qd:Be k)(qe:Vn (Z (m-k))),(∀i:Z m,∀hi:i.1<k,(a i).1=(qd ⟨i.1,hi⟩).1)∧(∀i:Z m,∀hi:k≤ i.1,(a i).1=k+(qe ⟨i.1-k,by omega⟩).1):=by
 have g{d:H}(e:Z d->Z m)(he:TL e)(f:Z d->Z d)(h:∀i,e (f i)=a (e i)):∃p:Be d,∀i,e (p i)=a (e i):=by refine⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2 ⟨?_,rfl⟩),h⟩;exact fun i j hij=>he (a.ag (by rw[<-h,<-h,hij]))
 let L (i:Z k):Z m:=⟨i,lt_of_lt_of_le i.2 n⟩;let A1 (i:Z (m-k)):Z m:=⟨k+i.1,by have:=i.2;omega⟩;have b i:k<=(a (A1 i)).1:=Uq (fun h=>(show¬(A1 i).1<k by dsimp[A1];omega) ((c _).1 h));obtain⟨l,hl⟩:=g L (fun i j h=>Ty (congrArg (fun x:Z m=>x.1) h)) (fun i=>⟨(a (L i)).1,(c _).2 i.2⟩) (fun _=>rfl);obtain⟨r,hr'⟩:=g A1 (fun i j h=>Ty (Nat.add_left_cancel (Zg Uz h))) (fun i=>⟨(a (A1 i)).1-k,by have:=(a (A1 i)).2;have:=b i;omega⟩) (fun i=>Ty (UG (b i)));refine⟨l,r,fun i hi=>(congrArg Uz (hl ⟨i.1,hi⟩)).symm,fun i hi=>?_⟩;let j:Z (m-k):=⟨i.1-k,by omega⟩;have h:A1 j=i:=Ty (UG hi);simpa only[h]using (Zg Uz (hr' j)).symm
lemma qV{m k:H}(l:k<=m)(c:Bo m)(g:Be k)(h:Vn (Z (m-k)))(b:Be m)(r:∀i:Z m,∀hi:i.1<k,(b i).1=(g ⟨i.1,hi⟩).1)(o:∀i:Z m,∀hi:k≤ i.1,(b i).1=k+(h ⟨i.1-k,by omega⟩).1):cost c b=cost (fun i j:Z k=>c ⟨i.1,lt_of_lt_of_le i.2 l⟩ ⟨j.1,lt_of_lt_of_le j.2 l⟩) g+cost (fun i j:Z (m-k)=>c ⟨k+i.1,by omega⟩ ⟨k+j.1,by omega⟩) h+((Sz:Zx (Z k×Z (m-k))).filter (fun p=>c ⟨k+p.2.1,by omega⟩ ⟨p.1.1,lt_of_lt_of_le p.1.2 l⟩=true)).Ao:=by
 let L (i:Z k):Z m:=⟨i,by have:=i.2;omega⟩;let A1 (i:Z (m-k)):Z m:=⟨k+i.1,by have:=i.2;omega⟩;have split (f:Z m->H):(∑i,f i)=(∑i,f (L i))+∑i,f (A1 i):=by rw[<-Fin.sum_congr' f (show k+(m-k)=m by omega),Fin.sum_univ_add];rfl
 have e{α β:Type}[Zc α][Zc β](ok:α×β->Prop)[ZA ok]:(Finset.univ.filter ok).Ao=∑i,∑j,if ok (i,j)then 1 else 0:=by calc _=∑p:α×β,if ok p then 1 else 0:=by simp[Tl]
     _=_:=TJ _
 have d i:(b (L i)).1=(g i).1:=r _ i.2;have a i:(b (A1 i)).1=k+(h i).1:=by simpa[A1]using o (A1 i) (show k<=k+i.1 by omega)
 have q i j:b (L j)<b (L i)↔g j<g i:=by simp only[TB,d]
 have u i j:b (A1 j)<b (A1 i)↔h j<h i:=by simp only[TB,a,UB]
 have n i j:b (L i)<b (A1 j):=by rw[TB,d,a];have:=(g i).2;omega
 simp only[cost,e];rw[split];simp only[split (fun j=>_),q,u,n,not_lt_of_gt (n _ _),and_true,and_false,Zk,Finset.sum_const_zero,add_zero,SM];rw[US (s:=Sz (α:=Z (m-k))) (t:=Sz (α:=Z k))];ac_rfl
lemma GR{m k:H}(b:k<=m)(a:Bo m):cost a 1=cost (fun i j:Z k=>a ⟨i.1,lt_of_lt_of_le i.2 b⟩ ⟨j.1,lt_of_lt_of_le j.2 b⟩) 1+cost (fun i j:Z (m-k)=>a ⟨k+i.1,by omega⟩ ⟨k+j.1,by omega⟩) 1+((Sz:Zx (Z k×Z (m-k))).filter (fun p=>a ⟨k+p.2.1,by omega⟩ ⟨p.1.1,lt_of_lt_of_le p.1.2 b⟩=true)).Ao:=by refine qV b a 1 1 1 (fun i _=>rfl) (fun i hi=>?_);simp only[W3,Fin.val_mk];omega
abbrev xV{n:H}(A:Bo n):=∀(u:Z n)(p:Be n),(∀x y,x≠u->y≠u->(p x<p y↔x<y))->cost A 1≤cost A p
lemma BU{n k:H}(e:k<=n)(A:Bo n)(f:xV A):xV (fun i j:Z k=>A ⟨i.1,by omega⟩ ⟨j.1,by omega⟩)∧xV (fun i j:Z (n-k)=>A ⟨k+i.1,by omega⟩ ⟨k+j.1,by omega⟩):=by
  let L (i:Z k):Z n:=⟨i.1,by omega⟩;let A1 (i:Z (n-k)):Z n:=⟨k+i.1,by omega⟩;have a (u:Z n)(l:Be k)(r:Vn (Z (n-k)))(lo:∀x y,L x≠u->L y≠u->(l x<l y↔x<y))(ro:∀x y,A1 x≠u->A1 y≠u->(r x<r y↔x<y)):cost (fun i j=>A (L i) (L j)) 1+cost (fun i j=>A (A1 i) (A1 j)) 1<=cost (fun i j=>A (L i) (L j)) l+cost (fun i j=>A (A1 i) (A1 j)) r:=by
    obtain⟨p,pl,pr⟩:=AP e l r;have b i:(p (L i)).1=(l i).1:=pl _ i.2;have c i:(p (A1 i)).1=k+(r i).1:=by simpa[A1]using pr (A1 i) (show k<=k+i.1 by omega)
    have g (x:Z n):(∃i,x=L i)∨(∃i,x=A1 i):=by
      by_cases d:x.1<k;·exact .inl ⟨⟨x.1,d⟩,rfl⟩
      ·exact .inr ⟨⟨x.1-k,by omega⟩,Ty (show x.1=k+(x.1-k)by omega)⟩
    have o:=f u p (by
      intro x y d hy;rcases g x with⟨i,rfl⟩|⟨i,rfl⟩<;>rcases g y with⟨j,rfl⟩|⟨j,rfl⟩;·exact (show (p (L i)).1<(p (L j)).1↔_ by rw[b,b];exact lo i j d hy)
      ·simp only[TB,b,c,L,A1];have:=i.2;have:=(l i).2;omega
      ·simp only[TB,b,c,L,A1];have:=j.2;have:=(l j).2;omega
      ·change (p (A1 i)).1<(p (A1 j)).1↔k+i.1<k+j.1;rw[c,c,UB,UB];exact ro i j d hy);have h₀:=qV e A 1 1 1 (fun _ _=>rfl) (fun i hi=>by simp;omega);have h₁:=qV e A l r p pl pr;dsimp only[L,A1];omega
  constructor;·intro u l o;exact Nat.le_of_add_le_add_right (a (L u) l 1 (fun i j hi hj=>o i j (fun eq=>hi (Zg L eq)) (fun eq=>hj (Zg L eq))) (by simp))
  ·intro u r o;exact Nat.le_of_add_le_add_left (a (A1 u) 1 r (by simp) (fun i j hi hj=>o i j (fun eq=>hi (Zg A1 eq)) (fun eq=>hj (Zg A1 eq))))
lemma Ky{n a m:H}(d:a+m<=n)(A:Bo n)(c:∀(u:Z n)(π':Be n),(∀x y:Z n,x≠u->y≠u->(π' x<π' y↔x<y))->cost A 1<=cost A π'):let b:Bo m:=fun i j=>A ⟨a+i.1,by omega⟩ ⟨a+j.1,by omega⟩
  ∀(u₀:Z m)(τ:Be m),(∀x y:Z m,x≠u₀->y≠u₀->(τ x<τ y↔x<y))->cost b 1<=cost b τ:=(BU (show m<=n-a by omega) _ (BU (show a<=n by omega) A c).2).1
lemma AQ{m:H}(d:Bo m)(a:Z m->ℤ)(f:TL a):∃b:Be m,(∀u v:Z m,b u<b v↔a u<a v)∧cost d b=((Sz:Zx (Z m×Z m)).filter (fun e=>d e.1 e.2=true∧a e.2<a e.1)).Ao:=by
 let s:Zx ℤ:=Finset.univ.image a;have i:s.Ao=m:=by rw[Finset.card_image_of_injective _ f,Finset.card_fin]
 let e₁:Z m≃s:=Equiv.ofBijective (fun u=>⟨a u,Finset.mem_image_of_mem a (SA u)⟩) ⟨fun u v h=>f (Subtype.ext_iff.mp h),fun⟨y,hy⟩=>by rcases Finset.mem_image.mp hy with⟨u,_,rfl⟩;exact⟨u,rfl⟩⟩;let c:s≃o Z m:=(s.Sc i).symm;let b:Be m:=e₁.trans c.toEquiv;have g:∀u v:Z m,b u<b v↔a u<a v:=by intro u v;change c (e₁ u)<c (e₁ v)↔a u<a v;rw[OrderIso.lt_iff_lt];rfl
 refine⟨b,g,?_⟩;unfold cost;congr 1;ext⟨u,v⟩;simp only[SY,SA,true_and,g]
lemma GI{m:H}(c:Bo m)(d:Z m->ℤ)(k:∀u:Z m,c u u=Z1):(((Sz:Zx (Z m×Z m)).filter (fun e=>c e.1 e.2=true∧d e.2<d e.1)).Ao:ℤ)=∑e∈(Sz:Zx (Z m×Z m)).filter (fun e=>e.1<e.2),((if c e.1 e.2=Zd∧d e.2<d e.1 then (1:ℤ)else 0)+(if c e.2 e.1=Zd∧d e.1<d e.2 then (1:ℤ)else 0)):=by
 let f (e:Z m×Z m):ℤ:=if c e.1 e.2=Zd∧d e.2<d e.1 then 1 else 0;let a (e:Z m×Z m):=if e.1<e.2 then f e else 0;let b (e:Z m×Z m):=if e.1<e.2 then f e.swap else 0;have g (e:Z m×Z m):f e=a e+b e.swap:=by
  obtain⟨i,j⟩:=e;rcases lt_trichotomy i j with h|rfl|h;·simp[a,b,h,not_lt_of_gt h]
  ·simp[a,b,f]
  ·simp[a,b,h,not_lt_of_gt h]
 calc _=∑e,f e:=by simp[f,Tl]
    _=∑e,(a e+b e.swap):=Up rfl fun e _=>g e
    _=_:=by rw[SM,show (∑e:Z m×Z m,b e.swap)=∑e,b e from UW (W5 _ _) b,SM,UY,UY];rfl
lemma Mo (au bu av bv c f12 f21:ℤ)(Q3:0<=f12∧f12<=1)(Q4:0<=f21∧f21<=1)(hd1:au≠av)(hd2:au≠bv)(hd3:bu≠av)(hd4:bu≠bv)(Bh:au≠c)(Bi:bu≠c)(Bj:av≠c)(Bk:bv≠c):let wV:Zb:=decide ((au<c∧c<bu)∨(bu<c∧c<au))
  let wW:Zb:=decide ((av<c∧c<bv)∨(bv<c∧c<av))
  let gu:ℤ:=if wV=Zd then bu else au
  let gv:ℤ:=if wW=Zd then bv else av
  let w (x y:ℤ):ℤ:=(if y<x then f12 else 0)+(if x<y then f21 else 0)
  let KB:Zb:=decide (max (min au bu) (min av bv)< min (max au bu) (max av bv)∧¬(min au bu<=min av bv∧max av bv<=max au bu)∧¬(min av bv<=min au bu∧max au bu<=max av bv))
  let KC:Prop:=KB=Zd∧(wV=Zd∨wW=Zd)
  w gu gv-w au av-(if wV=Zd then w bu bv-w au bv else 0)-(if wW=Zd then w bu bv-w bu av else 0)<=if KC then 4 else 0:=by
 intro cu cv gu gv w iX Dn;have b9 x y:0<=w x y∧w x y<=1:=by dsimp[w];split_ifs<;>omega
 have b₁:=b9 au av;have b₂:=b9 au bv;have b₃:=b9 bu av;have b₄:=b9 bu bv;have xd (h:¬iX=Zd):w au av+w bu bv=w au bv+w bu av:=by
  simp only[iX,decide_eq_true_eq]at h;have geo:((au<av↔bu<av)∧(au<bv↔bu<bv))∨((au<av↔au<bv)∧(bu<av↔bu<bv)):=by omega
  have eqw{x y z t:ℤ}(xy:x≠y)(zt:z≠t)(e:x<y↔z<t):w x y=w z t:=by dsimp[w];split_ifs<;>omega
  rcases geo with⟨a,b⟩|⟨a,b⟩;·rw[eqw hd1 hd3 a,eqw hd2 hd4 b];omega
  ·rw[eqw hd1 hd2 a,eqw hd3 hd4 b]
 by_cases h:iX=Zd<;>by_cases u:cu=Zd<;>by_cases v:cv=Zd<;>simp[gu,gv,Dn,h,u,v]<;>first|omega|have:=xd h;omega
lemma K2{m:H}(c:H->H)(n:c 0=0)(p:c m=0)(w:∀j< m,(c j:ℤ)-c (j+1)≤2∧(c (j+1):ℤ)-c j≤2):∀i≤ m,(c i)^2≤2*∑j∈Tu m,c j:=by
 let Ap (j:H):=∑s∈Tu j,(c s+c (s+1));have k j:Ap (j+1)=Ap j+(c j+c (j+1)):=Ug ..;have o j (hj:j< m):c (j+1)^2<=c j^2+2*(c j+c (j+1))∧c j^2<=c (j+1)^2+2*(c j+c (j+1)):=by
  obtain⟨a,b⟩:=w j hj;have u:c j<=c (j+1)+2:=by omega
  have v:c (j+1)<=c j+2:=by omega
  constructor<;>nlinarith[So (c j+c (j+1)) u,So (c j+c (j+1)) v]
 have g (j:H)(hj:j<=m):c j^2<=2*Ap j:=by induction j with|zero=>simp[n,Ap]|succ j ih=>have h:=ih (by omega);have e:=(o j (by omega)).1;rw[k];omega
 have f (j d:H)(h:j+d<=m):c j^2+2*Ap j<=c (j+d)^2+2*Ap (j+d):=by induction d with|zero=>simp|succ d ih=>have q:=ih (by omega);have e:=(o (j+d) (by omega)).2;rw[Nat.add_succ,Nat.succ_eq_add_one,k];omega
 intro i hi;have l:=g i hi;have r:=f i (m-i) (by omega);rw[UG hi,p]at r;have s:=Finset.sum_range_succ' c m;rw[Ug,p,n]at s;have t:Ap m=2*∑j∈Tu m,c j:=by dsimp[Ap];rw[SM];omega
 rw[t]at r;omega
lemma B4{m:H}(a:2<=m):m<=4*(Vo ((m+2)/3) ((2*m)/3)).Ao:=by rw[Nat.card_Icc];omega
lemma G3{m:H}(M:2<=m)(b:Z m->H->Zb)(n:Bo m)(ab C:H)(AR:H->ℤ)(ag:∀u v,n u v=n v u)(ak:∀u,((Finset.univ.filter fun v=>n u v=true).Ao:ℝ)≤2*Sv (2*(ab:ℝ)))(ai:∑k∈Tu m,(Finset.univ.filter fun u=>b u k=true).Ao=ab)(q:ab<=4*C)(ok:∀k∈Vo ((m+2)/3) (2*m/3),AR k≤4*((((Sz:Zx (Z m×Z m)).filter fun e=>e.1<e.2).filter fun e=>n e.1 e.2=true∧(b e.1 k=true∨b e.2 k=true)).Ao:ℤ)):∃k∈Vo ((m+2)/3) (2*m/3),(AR k:ℝ)≤400/(m:ℝ)*(C:ℝ)*Sv C:=by
  let a (k:H):=(Finset.univ.filter fun u=>b u k=true).Ao;let r:=(Sz:Zx (Z m×Z m)).filter fun e=>e.1<e.2;let l:=Vo ((m+2)/3) (2*m/3);have t:m<=4*l.Ao:=B4 M;have Ao:l.Nonempty:=Finset.card_pos.mp (by omega);obtain⟨k,hk_mem,g5⟩:=ZQ l a Ao;let X:=Finset.univ.filter fun u:Z m=>b u k=Zd;let aj (u:Z m):=Finset.univ.filter fun v:Z m=>n u v=Zd;let ah:=r.filter fun e=>n e.1 e.2=Zd∧(b e.1 k=Zd∨b e.2 k=Zd);have f:ah.Ao<=(X.sigma aj).Ao:=by
    let g (e:Z m×Z m):Σ_:Z m,Z m:=if b e.1 k then⟨e.1,e.2⟩else⟨e.2,e.1⟩;let o (s:Σ_:Z m,Z m):=(min s.1 s.2,max s.1 s.2);have i (e)(he:e∈ah):o (g e)=e:=by rcases e with⟨u,v⟩;have h:u<v:=(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2;cases c:b u k<;>simp[o,g,c,min_eq_left h.le,max_eq_right h.le,min_eq_right h.le,max_eq_left h.le]
    apply Ud g
    · intro⟨u,v⟩h;obtain⟨z,w⟩:=(Finset.mem_filter.mp h).2;dsimp only at z w;cases c:b u k
      · have d:b v k=Zd:=by simpa[c]using w
        have z':=(ag v u).trans z;simp[g,X,aj,c,d,z']
      ·simp[g,X,aj,c,z]
    ·exact fun x hx y hy e=>(i x hx).symm.trans ((Zg o e).trans (i y hy))
  have A1:(ah.Ao:ℝ)<=(a k:ℝ)*(2*Sv (2*(ab:ℝ))):=by rw[Finset.card_sigma]at f;calc _<=∑u∈X,((aj u).Ao:ℝ):=by exact_mod_cast f
      _<=∑_∈X,(2*Sv (2*(ab:ℝ))):=SQ fun u _=>ak u
      _=_:=by simp[X,a]
  have p:l.Ao*a k<=ab:=by calc _=∑_∈l,a k:=by simp
      _<=∑j∈l,a j:=SQ g5
      _<=∑j∈Tu m,a j:=by apply Finset.sum_le_sum_of_subset;intro j hj;have:=(Finset.mem_Icc.mp hj).2;exact Finset.mem_range.mpr (by omega)
      _=ab:=ai
  have A:m*a k<=4*ab:=by calc _<=(4*l.Ao)*a k:=So _ t
         _<=_:=by rw[Ux];exact SD 4 p
  let c:ℝ:=C;have Ap:(ab:ℝ)<=4*c:=by dsimp[c];exact_mod_cast q
  have H0:0<=c:=Tt _;have hm':0< m:=by omega
  have L:0<(m:ℝ):=by exact_mod_cast hm'
  have aa:Sv (2*(ab:ℝ))<=3*Sv c:=calc _<=Sv (9*c):=Real.sqrt_le_sqrt (by linarith)
    _=_:=by rw[Real.sqrt_mul (by norm_num:(0:ℝ)<=9)];norm_num
  have Sc:24*(a k:ℝ)<=400/(m:ℝ)*c:=by
    rw[div_mul_eq_mul_div,le_div_iff₀ L];have z:(m:ℝ)*(a k:ℝ)<=4*(ab:ℝ):=by exact_mod_cast A
    nlinarith
  have K:(AR k:ℝ)<=4*(ah.Ao:ℝ):=by exact_mod_cast ok k hk_mem
  have an:(AR k:ℝ)<=(400/(m:ℝ))*c*Sv c:=calc _<=4*((a k:ℝ)*(2*Sv (2*(ab:ℝ)))):=K.trans (by gcongr)
    _<=4*((a k:ℝ)*(2*(3*Sv c))):=by gcongr
    _=24*(a k:ℝ)*Sv c:=by ring
    _<=_:=Zm Sc (UL _);exact⟨k,hk_mem,an⟩
lemma HZ{m:H}(hm:2<=m){g:Bo m}(ht:IsTournament ⟨m,g⟩)(ru:∀(u:Z m)(τ:Be m),(∀x y:Z m,x≠u->y≠u->(τ x<τ y↔x<y))->cost g 1<=cost g τ)(q:Be m)(rq:(∑u:Z m,Te ((u:ℤ)-(q u:ℤ)))<=4*cost g 1):∃(k:H)(lv:Be m),(m+2)/3<=k∧k<=(2*m)/3∧(∀u:Z m,(lv u).1<k↔u.1<k)∧(cost g lv:ℝ)<=(cost g q:ℝ)+(400/(m:ℝ))*(cost g 1:ℝ)*Sv (cost g 1):=by
  let l:Z m->ℤ:=fun u=>4*(u.1:ℤ)+3;let o:Z m->ℤ:=fun u=>4*((q u).1:ℤ)+2;let r:Z m->H->Zb:=fun u j=>decide ((o u<4*(j:ℤ)∧4*(j:ℤ)<l u)∨(l u<4*(j:ℤ)∧4*(j:ℤ)<o u));have af:∀(u:Z m)(j:H),r u j=Zd↔((q u).1<j∧j<=u.1)∨(u.1<j∧j<=(q u).1):=by intro u j;dsimp[r,l,o];rw[ZE];omega
  let ab:H:=∑u:Z m,Te ((u:ℤ)-(q u:ℤ));let ah:H->H:=fun j=>(Finset.univ.filter (fun u:Z m=>r u j=true)).Ao;have B8 j (h:j=0∨j=m):ah j=0:=by rw[show ah j=_ from rfl,Wb,ZM];intro u _;rw[af];have:=u.2;have:=(q u).2;omega
  have ue:∑j∈Tu m,ah j=ab:=by
    have col j:ah j=∑u:Z m,if r u j then 1 else 0:=by simp[ah,Tl]
    simp_rw[col];rw[US];apply Up rfl;intro u _;have L:(Tu m).filter (fun j=>r u j=Zd)=Finset.Ioc (min u.1 (q u).1) (max u.1 (q u).1):=by ext j;simp only[SY,Finset.mem_range,af,Finset.mem_Ioc];have:=u.2;have:=(q u).2;omega
    rw[Tl,L,Nat.card_Ioc];change max u.1 (q u).1-min u.1 (q u).1=((u.1:ℤ)-(q u).1).natAbs;omega
  have Kg:∀j< m,(ah j:ℤ)-ah (j+1)≤2∧(ah (j+1):ℤ)-ah j≤2:=by
    intro j hj;let aj (t:H):=Finset.univ.filter (fun u=>r u t=Zd);let an:Zx (Z m):={⟨j,hj⟩,q.symm ⟨j,hj⟩};have iH u (AR:u∉an):u∈aj j↔u∈aj (j+1):=by have a:u.1≠j:=fun e=>AR (by rw[show u=⟨j,hj⟩from Ty e];exact Finset.mem_insert_self _ _);have b:(q u).1≠j:=fun e=>AR (by have he:u=q.symm ⟨j,hj⟩:=q.eq_symm_apply.mpr (Ty e);simp[an,he]);simp only[aj,SY,SA,true_and,af];omega
    have z9 (H0 Ap:Finset (Z m))(nr:∀u∉an,u∈H0->u∈Ap):H0.Ao≤Ap.Ao+2:=by
      have sub:H0⊆Ap∪an:=fun u AR=>by by_cases h:u∈an;exact ZT _ h;exact ZX _ (nr u h AR)
      have le:=(TD sub).trans (Um _ _);have e:an.Ao<=2:=Finset.card_le_two;omega
    have a:=z9 _ _ (fun u h=>(iH u h).1);have b:=z9 _ _ (fun u h=>(iH u h).2);change ((aj j).Ao:ℤ)-_<=2∧((aj (j+1)).Ao:ℤ)-(aj j).Ao<=2;change ((aj j).Ao:ℤ)-(aj (j+1)).Ao<=2∧_;omega
  have By:∀i≤ m,(ah i:ℝ)≤Sv (2*(ab:ℝ)):=by
    intro i hi;have J0:(ah i)^2<=2*ab:=by rw[<-ue];exact K2 ah (B8 0 (.inl rfl)) (B8 m (.inr rfl)) Kg i hi
    have J1:((ah i:ℝ))^2<=2*(ab:ℝ):=by exact_mod_cast J0
    exact Real.le_sqrt_of_sq_le J1
  let ak:Bo m:=fun u v=>decide (max (min (o u) (l u)) (min (o v) (l v))< min (max (o u) (l u)) (max (o v) (l v))∧¬(min (o u) (l u)<=min (o v) (l v)∧max (o v) (l v)<=max (o u) (l u))∧¬(min (o v) (l v)<=min (o u) (l u)∧max (o u) (l u)<=max (o v) (l v)));have xv:∀u:Z m,((Finset.univ.filter (fun v:Z m=>ak u v=true)).Ao:ℝ)<=2*Sv (2*(ab:ℝ)):=by
    intro u;let j₁:H:=u.1+1;let j₂:H:=(q u).1;have A1:Finset.univ.filter (fun v:Z m=>ak u v=Zd)⊆Finset.univ.filter (fun v:Z m=>r v j₁=Zd)∪Finset.univ.filter (fun v:Z m=>r v j₂=Zd):=by intro v hv;simp only[SY,SA,true_and,ak,ZE,Finset.mem_union,r,l,o,j₁,j₂]at hv⊢;omega
    have M:(Finset.univ.filter (fun v=>ak u v=true)).Ao<=ah j₁+ah j₂:=(TD A1).trans (Um _ _);have z:(((Finset.univ.filter (fun v=>ak u v=true)).Ao:ℝ))<=ah j₁+(ah j₂:ℝ):=by exact_mod_cast M
    linarith[By j₁ (by have:=u.2;omega),By j₂ (by have:=(q u).2;omega)]
  let j8:=Vo ((m+2)/3) ((2*m)/3);have Bc:m<=4*j8.Ao:=B4 hm;have Bd:j8.Nonempty:=Finset.card_pos.mp (by omega);let A:H->Z m->ℤ:=fun k u=>if r u k=Zd then l u else o u;let w:(Z m->ℤ)->H:=fun σ=>((Sz:Zx (Z m×Z m)).filter (fun e=>g e.1 e.2=true∧σ e.2<σ e.1)).Ao;have zL (p:Be m)(c:ℤ):w (fun u=>4*((p u).1:ℤ)+c)=cost g p:=by dsimp[w,cost];congr 1;ext⟨u,v⟩;simp only[SY,SA,true_and,TB];constructor<;>rintro⟨x,y⟩<;>exact⟨x,by omega⟩
  have Je:w l=cost g 1:=zL 1 3;have Jg:w o=cost g q:=zL q 2;have AA{u v:Z m}(h:u≠v):o u≠o v∧o u≠l v∧l u≠o v∧l u≠l v:=by have a:u.1≠v.1:=fun e=>h (Ty e);have b:(q u).1≠(q v).1:=fun e=>h (q.ag (Ty e));dsimp[o,l];omega
  have al (u:Z m)(k:H):o u≠4*(k:ℤ)∧l u≠4*(k:ℤ):=by dsimp[l,o];omega
  have ai (ok:Z m->Prop)[ZA ok]:TL (fun u=>if ok u then o u else l u):=by intro u v L;by_contra n;have h:=AA n;dsimp only at L;split_ifs at L<;>tauto
  let ag (u v:Z m):=if v=u then o v else l v;have JM (u:Z m):w l<=w (ag u):=by
    have xC:TL (ag u):=ai (·=u);obtain⟨τ,t8,hcost_τ⟩:=AQ g (ag u) xC;have JU:∀x y:Z m,x≠u->y≠u->(τ x<τ y↔x<y):=by intro x y hxu hyu;rw[t8];dsimp[ag,l];rw[Zt hxu,Zt hyu,TB];omega
    rw[Je];dsimp only[w];rw[<-hcost_τ];exact ru u τ JU
  let aa:=(Sz:Zx (Z m×Z m)).filter (fun e=>e.1<e.2);have xD:∀k∈j8,((w (A k):ℤ)-(w o:ℤ))<=4*((aa.filter (fun e=>ak e.1 e.2=true∧(r e.1 k=true∨r e.2 k=true))).Ao:ℤ):=by
    intro k hk;let Ao:ℤ:=∑u:Z m,if r u k=Zd then (w l:ℤ)-(w (ag u):ℤ)else 0;have QX:Ao<=0:=by
      refine Finset.sum_nonpos fun u _=>?_;split_ifs with hcr;·have:=JM u;omega
      ·rfl
    let Sc (σ:Z m->ℤ)(e:Z m×Z m):ℤ:=(if g e.1 e.2=Zd∧σ e.2<σ e.1 then 1 else 0)+(if g e.2 e.1=Zd∧σ e.1<σ e.2 then 1 else 0);have Jz:∀u:Z m,g u u=Z1:=ht.1;have co (s):(w s:ℤ)=∑e∈aa,Sc s e:=GI g s Jz;let d u e:=if r u k then Sc l e-Sc (ag u) e else 0;have vg u:(if r u k then (w l:ℤ)-w (ag u)else 0)=∑e∈aa,d u e:=by cases h:r u k<;>simp[d,h,co,TH]
    have I0:Ao=∑e∈aa,(d e.1 e+d e.2 e):=by dsimp only[Ao];simp_rw[vg];rw[US];refine Up rfl fun⟨x,y⟩hxy=>?_;have ne:x≠y:=ne_of_lt (show x<y from (Finset.mem_filter.mp hxy).2);rw[<-Finset.sum_pair (f:=fun t=>d t (x,y)) ne];symm;apply Finset.sum_subset (Finset.subset_univ _);intro u _ AR;simp only[Finset.mem_insert,Finset.mem_singleton,not_or]at AR;have a:ag u x=l x:=Zt (fun e=>AR.1 e.symm);have b:ag u y=l y:=Zt (fun e=>AR.2 e.symm);cases h:r u k<;>simp[d,h,Sc,a,b]
    have Jm:(w (A k):ℤ)-(w o:ℤ)-Ao<=∑e∈aa,if ak e.1 e.2=Zd∧(r e.1 k=Zd∨r e.2 k=Zd)then 4 else 0:=by
      rw[co,co,I0,<-TH,<-TH];refine SQ fun⟨u,v⟩huv=>?_;have hlt:u<v:=(Finset.mem_filter.mp huv).2;have hne:u≠v:=ne_of_lt hlt;obtain⟨hd1,hd2,hd3,hd4⟩:=AA hne;obtain⟨Bh,Bi⟩:=al u k;obtain⟨Bj,Bk⟩:=al v k;let C (b:Zb):ℤ:=if b then 1 else 0;have qH b:0<=C b∧C b<=1:=by cases b<;>decide
      have hp:=Mo (o u) (l u) (o v) (l v) (4*(k:ℤ)) (C (g u v)) (C (g v u)) (qH _) (qH _) hd1 hd2 hd3 hd4 Bh Bi Bj Bk;have L (s):Sc s (u,v)=(if s v<s u then C (g u v)else 0)+(if s u<s v then C (g v u)else 0):=by cases h:g u v<;>cases z:g v u<;>simp[Sc,h,z,C]
      rw[sub_add_eq_sub_sub];simp only[d,L,ag,Zp,Zt hne,Zt hne.symm];exact hp
    rw[<-UY,Finset.sum_const,nsmul_eq_mul]at Jm;linarith
  have Y (u v:Z m):ak u v=ak v u:=by dsimp[ak];rw[Bool.eq_iff_iff,ZE,ZE];omega
  obtain⟨k,hk_mem,xB⟩:=G3 hm r ak ab (cost g 1) (fun k=>(w (A k):ℤ)-w o) Y xv ue rq xD;push_cast at xB;have Jx:TL (A k):=by simpa only[A,ite_not]using ai (fun v=>¬r v k=Zd)
  obtain⟨lv,hord_good,hcost_good⟩:=AQ g (A k) Jx;rw[Finset.mem_Icc]at hk_mem;refine⟨k,lv,hk_mem.1,hk_mem.2,?_,?_⟩
  · have X:∀v:Z m,A k v<4*(k:ℤ)↔v.1<k:=by
      intro v;by_cases z:r v k=Zd;·simp only[A,ZJ z,l];omega
      ·have h:=mt (af v k).2 z;simp only[A,Zt z,o];omega
    have JT:∀u:Z m,(lv u).1=(Finset.univ.filter (fun v:Z m=>A k v<A k u)).Ao:=by intro u;simpa only[hord_good]using n9 lv u
    let K:=Finset.univ.filter (fun v:Z m=>v.1<k);have QV:K.Ao=k:=by
      let i:Z m:=⟨k,by omega⟩;have L:K=Finset.Iio i:=by ext v;simp[K,i,TB]
      rw[L,Fin.card_Iio]
    intro u;rw[JT u];by_cases AR:u.1<k
    · have Kb:A k u<4*(k:ℤ):=(X u).mpr AR;have A1:Finset.univ.filter (fun v:Z m=>A k v<A k u)⊆K.erase u:=by intro v hv;rw[SY]at hv;refine Finset.mem_erase.mpr ⟨fun h=>by subst h;exact lt_irrefl _ hv.2,?_⟩;exact Finset.mem_filter.mpr ⟨SA _,(X v).mp (lt_trans hv.2 Kb)⟩
      have Kc:u∈K:=Finset.mem_filter.mpr ⟨SA _,AR⟩;have hc1:=TD A1;have hc2:(K.erase u).Ao+1=K.Ao:=Finset.card_erase_add_one Kc;omega
    · have Ka:4*(k:ℤ)<=A k u:=not_lt.mp (mt (X u).mp AR);have A1:K⊆Finset.univ.filter (fun v:Z m=>A k v<A k u):=by intro v hv;have Kd:A k v<4*(k:ℤ):=(X v).mpr (Finset.mem_filter.mp hv).2;exact Finset.mem_filter.mpr ⟨SA _,lt_of_lt_of_le Kd Ka⟩
      have hc1:=TD A1;omega
  ·rw[hcost_good];change (w (A k):ℝ)<=_;rw[<-Jg];linarith
lemma O8{x y:ℝ}(e:0<=x)(q:x<=1)(m:(1:ℝ)/3<=y)(n:y<=2/3):(4:ℝ)/3<=x*Sv x/y+(1-x)*Sv (1-x)/(1-y):=by
 let a:ℝ:=Sv x;let b:ℝ:=Sv (1-x);have j:0<=a:=UL x;have k:0<=b:=UL (1-x);have g:a^2=x:=UT e;have d:b^2=1-x:=UT (by linarith);have l:a^2+b^2=1:=by linarith
 have h:0<y:=by linarith
 have i:0<1-y:=by linarith
 have u:0<y*(1-y):=mul_pos h i;have c:x*Sv x=a^3:=calc x*Sv x=a^2*a:=by rw[g]
   _=a^3:=by ring
 have f:(1-x)*Sv (1-x)=b^3:=calc (1-x)*Sv (1-x)=b^2*b:=by rw[d]
   _=b^3:=by ring
 rw[c,f];have t:a*y+b*(1-y)<=3/4:=by
  have w:(a*y+b*(1-y))^2+(a*(1-y)-b*y)^2=(a^2+b^2)*(y^2+(1-y)^2):=by ring
  have ah:y^2+(1-y)^2<=(3/4:ℝ)^2:=by nlinarith
  have s:(a*y+b*(1-y))^2<=(3/4:ℝ)^2:=by have r:0<=(a*(1-y)-b*y)^2:=ZC _;nlinarith
  have A:0<=a*y+b*(1-y):=by positivity
  nlinarith
 let H0:ℝ:=a^3/y+b^3/(1-y);have v:0<=H0:=by dsimp[H0];positivity
 have AR:1<=H0*(a*y+b*(1-y)):=by
  have p:H0*(y*(1-y))=a^3*(1-y)+b^3*y:=by dsimp[H0];field_simp[W7 h,W7 i]
  have o:(a^3*(1-y)+b^3*y)*(a*y+b*(1-y))-y*(1-y)*(a^2+b^2)^2=a*b*(a*(1-y)-b*y)^2:=by ring
  have z:0<=a*b*(a*(1-y)-b*y)^2:=by positivity
  rw[l,one_pow,mul_one]at o;have C:y*(1-y)<=(H0*(y*(1-y)))*(a*y+b*(1-y)):=by rw[p];linarith
  nlinarith
 change (4:ℝ)/3<=H0;nlinarith
lemma O7{l r k z m:ℝ}(e:0<=l)(g:0<=r)(n:0<k)(o:0<z)(p:k+z=m)(h₁:m<=3*k)(h₂:3*k<=2*m):4/3*((l+r)*Sv (l+r)/m)<=l*Sv l/k+r*Sv r/z:=by
  have f:0< m:=by linarith
  rcases eq_or_lt_of_le (ZS e g)with heq|h
  · have a:l=0:=by linarith
    have b:r=0:=by linarith
    simp[a,b]
  have j{q d:ℝ}(hq:0<=q)(hd:0<d):(q/(l+r)*Sv (q/(l+r))/(d/m))*((l+r)*Sv (l+r)/m)=q*Sv q/d:=by rw[Real.sqrt_div hq];field_simp[h.ne',f.ne',hd.ne',(Real.sqrt_pos.2 h).ne']
  have i:=O8 (div_nonneg e h.le) ((div_le_one h).2 (by linarith)) ((le_div_iff₀ f).2 (show 1/3*m<=k by linarith)) ((ZF f).2 (show k<=2/3*m by linarith));have s:1-l/(l+r)=r/(l+r):=by field_simp;ring
  have t:1-k/m=z/m:=by field_simp;linarith
  rw[s,t]at i;have c:=Zm i (show 0<=(l+r)*Sv (l+r)/m by positivity);conv at c=>rhs;rw[add_mul,j e n,j g o]
  exact c
lemma N1{x y:ℝ}(b:0<=x)(h:x<=y):y*Sv y-x*Sv x<=2*Sv y*(y-x):=by
 let s:=Sv y;let v:=Sv x;have f:s^2=y:=UT (b.trans h);have e:v^2=x:=UT b;have d:0<=s-v:=sub_nonneg.2 (Real.sqrt_le_sqrt h);have c:0<=v:=UL _;have a:0<=s^2+s*v-v^2:=by nlinarith[ZL d (show 0<=s+v by linarith),ZL c (show 0<=s by linarith)]
 change y*s-x*v<=2*s*(y-x);rw[<-f,<-e];nlinarith[ZL d a]
lemma Qd{m k:H}{d a b c:ℝ}(w:2<=m)(p:(m+2)/3<=k)(o:k<=(2*m)/3)(g:0<d)(e:0<=b)(f:0<=c)(i:b+c<=a)(u:a<=(d^2/(350*400^2))*(m:ℝ)^2):let r:H:=m-k
  ((7/8)*d*b-(1200/(k:ℝ))*b*Sv b)+((7/8)*d*c-(1200/(r:ℝ))*c*Sv c)+(400/(m:ℝ))*a*Sv a<=(7/8)*d*a-(1200/(m:ℝ))*a*Sv a:=by
 intro r;have M:0<(m:ℝ):=by exact_mod_cast (show 0< m by omega)
 have l:=O7 e f (show (0:ℝ)<k by exact_mod_cast (show 0<k by omega)) (show (0:ℝ)<r by exact_mod_cast (show 0<r by dsimp[r];omega)) (show (k:ℝ)+r=m by exact_mod_cast (show k+r=m by dsimp[r];omega)) (show (m:ℝ)<=3*k by exact_mod_cast (show m<=3*k by omega)) (show 3*(k:ℝ)<=2*m by exact_mod_cast (show 3*k<=2*m by omega));let s:=Sv a;have v:s^2=a:=UT ((ZS e f).trans i);have h:4000*s<=d*m:=by
  have q:(4000*s)^2<=(d*m)^2:=by rw[mul_pow,v];nlinarith only[u,ZC (d*(m:ℝ))]
  nlinarith[ZL g.le M.le]
 have j:=N1 (ZS e f) i;have t:(1600/(m:ℝ))*(a*s-(b+c)*Sv (b+c))<=7/8*d*(a-(b+c)):=by
  rw[div_mul_eq_mul_div,ZF M];have n:3200*s<=7/8*d*m:=by nlinarith only[h,ZL g.le M.le]
  change a*s-_<=2*s*_ at j;nlinarith only[j,Zm n (sub_nonneg.2 i)]
 dsimp only[s]at t;simp only[div_eq_mul_inv]at l t⊢;nlinarith only[l,t]
lemma Qc{m:H}{a c:ℝ}(l:1<=m)(e:0<a)(o:0<=c)(g:c<=9*(a^2/(350*400^2))*(m:ℝ)^2):(1/4)*a*c<=(7/8)*a*c-(1200/(m:ℝ))*c*Sv c:=by
 have i:(0:ℝ)<(m:ℝ):=by exact_mod_cast l
 have h:Sv c<=3*(a/(18*400))*(m:ℝ):=by
  have j:(18*400:ℝ)^2<=350*400^2:=by norm_num
  have f:a^2/(350*400^2)<=(a/(18*400))^2:=by rw[div_pow];exact div_le_div_of_nonneg_left (ZC a) (by norm_num) j
  have b:c<=(3*(a/(18*400))*(m:ℝ))^2:=by
   have d:9*(a/(18*400))^2*(m:ℝ)^2=(3*(a/(18*400))*(m:ℝ))^2:=by ring
   rw[<-d];exact le_trans g (Zm (Zq f (by norm_num)) (ZC _))
  exact Real.sqrt_le_iff.mpr ⟨by positivity,b⟩
 have n:(1200/(m:ℝ))*c*Sv c<=(1/2)*a*c:=by
  have k:(1200/(m:ℝ))*c*(3*(a/(18*400))*(m:ℝ))=(1/2)*a*c:=by field_simp[W7 i];ring
  rw[<-k];exact Zq h (by positivity)
 have p:(1/4)*(a*c)<=(7/8)*(a*c)-(1/2)*(a*c):=by
  have:0<=a*c:=by positivity
  linarith
 linarith
lemma Ak{m:H}(f:m<=1)(b:Bo m)(a:Be m):cost b a=0:=by unfold cost;rw[Wb,ZM];intro⟨u,v⟩_;simp only[not_and];intro _ hlt;have c:=(a u).2;have d:=(a v).2;have e:(a v).1<(a u).1:=hlt;omega
lemma Kw{n:H}{A:Bo n}(L:IsTournament ⟨n,A⟩)(JH:∀(u:Z n)(π':Be n),(∀x y:Z n,x≠u->y≠u->(π' x<π' y↔x<y))->cost A 1<=cost A π')(AR:Tolerance)(o:∀(a m:H),a+m≤n->Be m)(Jj:∀(a m:H)(ha:a+m≤n),let d:Bo m:=fun i j=>A ⟨a+i.1,by omega⟩ ⟨a+j.1,by omega⟩
      let r:ℚ:=AR.1/5
      let q:ℚ:=r^2/(350*400^2)
      let δ:ℚ:=(r/4)*q
      q*(m:ℚ)^2<=(cost d 1:ℚ)->∀mV:Be m,(cost d (o a m ha):ℚ)<=(cost d mV:ℚ)+δ*(m:ℚ)^2)(nN:∀(a m:H)(ha:a+m≤n),let d:Bo m:=fun i j=>A ⟨a+i.1,by omega⟩ ⟨a+j.1,by omega⟩
      let r:ℚ:=AR.1/5
      let q:ℚ:=r^2/(350*400^2)
      (v:2<=m)->(cost d 1:ℚ)<q*(m:ℚ)^2->∀(k:H),(m+2)/3≤k->(hk2:k≤(2*m)/3)->∀τ_cat:Be m,(∀(i:Z m)(hi:i.1<k),(τ_cat i).1=(o a k (by omega) ⟨i.1,hi⟩).1)->(∀(i:Z m)(hik:k≤ i.1),(τ_cat i).1=k+(o (a+k) (m-k) (by omega) ⟨i.1-k,by omega⟩).1)->cost d (o a m ha)<=cost d τ_cat)(C:Be n):(cost A (o 0 n (Si n).le):ℝ)<=(cost A C:ℝ)+((AR.1/5:ℚ):ℝ)*(cost A 1:ℝ):=by
  let l:ℚ:=AR.1/5;let g:ℚ:=l^2/(350*400^2);let δQ:ℚ:=(l/4)*g;let r:ℝ:=(l:ℝ);let q:ℝ:=(g:ℝ);have Ro:(0:ℚ)<AR.1:=AR.2;have Ke:0<l:=by dsimp[l];positivity
  have A1:0<r:=by dsimp[r];exact_mod_cast Ke
  have ab:q=r^2/(350*400^2):=by dsimp[q,g,r];push_cast;norm_num
  have M:(fun i j:Z n=>A ⟨0+i.1,by omega⟩ ⟨0+j.1,by omega⟩)=A:=by simp
  have cA (a m:H)(ha:a+m<=n)(π:Be m):let H0:=fun i j:Z m=>A ⟨a+i.1,by omega⟩ ⟨a+j.1,by omega⟩
      g*(m:ℚ)^2<=cost H0 1->(cost H0 (o a m ha):ℝ)-(cost H0 π:ℝ)<=(1/4)*r*(cost H0 1:ℝ):=by
    intro H0 h;have h₁:=Jj a m ha h π;change (cost H0 (o a m ha):ℚ)<=cost H0 π+(l/4*g)*(m:ℚ)^2 at h₁;have h₂:=Zq h (show 0<=l/4 by positivity);have z:(cost H0 (o a m ha):ℚ)-(cost H0 π:ℚ)<=1/4*l*(cost H0 1:ℚ):=by linarith
    have ag:(((cost H0 (o a m ha):ℚ)-cost H0 π:ℚ):ℝ)<=((1/4*l*(cost H0 1:ℚ):ℚ):ℝ):=by exact_mod_cast z
    push_cast at ag;exact ag
  have Ap (m c:H)(neg:¬g*(m:ℚ)^2<=c):(c:ℝ)<=q*(m:ℝ)^2:=by
    have h:((c:ℚ):ℝ)<=((g*(m:ℚ)^2):ℚ):=by exact_mod_cast (ZU neg).le
    simpa only[q,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]using h
  by_cases ai:n<=1;·simp[Ak ai]
  have hn2:2<=n:=by omega
  by_cases f:g*(n:ℚ)^2<=(cost A 1:ℚ);·have h:=cA 0 n (Si n).le C;dsimp only at h;rw[M]at h;have:=h f;change _<=_+r*_;nlinarith[Tt (α:=ℝ) (cost A 1)]
  have J5:∀m:H,1≤ m->∀a:H,∀ha:a+m≤n,let d:Bo m:=fun i j=>A ⟨a+i.1,by omega⟩ ⟨a+j.1,by omega⟩
      (cost d 1:ℝ)<=9*q*(m:ℝ)^2->∀mV:Be m,(cost d (o a m ha):ℝ)-(cost d mV:ℝ)<=(7/8)*r*(cost d 1:ℝ)-(1200/(m:ℝ))*(cost d 1:ℝ)*Sv (cost d 1):=by intro m;induction m using Nat.strong_induction_on with|h m ih=>
      intro K a ha d hc_inv mV;by_cases t:m<=1;·simp[Ak t]
      have v:2<=m:=by omega
      by_cases e:g*(m:ℚ)^2<=(cost d 1:ℚ);·have Q0:=cA a m ha mV e;have Q6:=Qc K A1 (Tt (cost d 1)) (by rwa[<-ab]);linarith
      · have JZ:(cost d 1:ℚ)<g*(m:ℚ)^2:=ZU e;have Re:=Ap m (cost d 1) e;let aj:Z m↪Z n:=⟨fun i=>⟨a+i.1,by omega⟩,fun i j h=>by simp only[Fin.mk.injEq]at h;exact Ty (by omega)⟩;have af:IsTournament ⟨m,d⟩:=BJ L aj;have JI:=Ky ha A JH;obtain⟨dZ,_,hstar_min⟩:=ZQ (Sz:Zx (Be m)) (cost d) W4;have J4:cost d dZ<=cost d mV:=hstar_min mV (SA _);have Rh:cost d dZ<=cost d 1:=hstar_min 1 (SA _);have rq:(∑u:Z m,Te ((u:ℤ)-(dZ u:ℤ)))<=4*cost d 1:=by have a:=Ip (1:Be m) dZ;have b:=KO af 1 dZ;simp only[W3]at a b;omega
        obtain⟨k,lv,hk1,hk2,ua,hgood_cost⟩:=HZ v af JI dZ rq;have ah:k<=m:=by omega
        obtain⟨qd,qe,hgoodL,hgoodR⟩:=H3 ah lv ua;let Ao:=o a k (by omega);let ak:=o (a+k) (m-k) (by omega);obtain⟨τ_cat,hcatL,hcatR⟩:=AP ah Ao ak;have Jn:cost d (o a m ha)<=cost d τ_cat:=nN a m ha v JZ k hk1 hk2 τ_cat hcatL hcatR;let w:Bo k:=fun i j=>A ⟨a+i.1,by omega⟩ ⟨a+j.1,by omega⟩;let s:Z (m-k)->Z (m-k)->Zb:=fun i j=>A ⟨(a+k)+i.1,by omega⟩ ⟨(a+k)+j.1,by omega⟩;have J6:(fun i j:Z k=>d ⟨i.1,lt_of_lt_of_le i.2 ah⟩ ⟨j.1,lt_of_lt_of_le j.2 ah⟩)=w:=rfl;have J7:(fun i j:Z (m-k)=>d ⟨k+i.1,by omega⟩ ⟨k+j.1,by omega⟩)=s:=by simp[d,s,SH]
        have Y:=qV ah d qd qe lv hgoodL hgoodR;have Bf:=qV ah d Ao ak τ_cat hcatL hcatR;have Jf:=GR ah d;rw[J6,J7]at Y Bf Jf;have Q1:(cost d (o a m ha):ℝ)-(cost d lv:ℝ)<=((cost w Ao:ℝ)-(cost w qd:ℝ))+((cost s ak:ℝ)-(cost s qe:ℝ)):=by have X:=Zg (fun z:H=>(z:ℝ)) Y;have al:=Zg (fun z:H=>(z:ℝ)) Bf;push_cast at X al;linarith only[X,al,(show (cost d (o a m ha):ℝ)<=cost d τ_cat by exact_mod_cast Jn)]
        have Jb:cost w 1+cost s 1<=cost d 1:=by omega
        have aa (p z:H)(hp:m<=3*p)(ag:z<=cost d 1):(z:ℝ)<=9*q*(p:ℝ)^2:=by
          have hm':(m:ℝ)<=3*(p:ℝ):=by exact_mod_cast hp
          have hz':(z:ℝ)<=(cost d 1:ℝ):=by exact_mod_cast ag
          have an:0<=q:=by rw[ab];positivity
          have sq:(m:ℝ)^2<=(3*(p:ℝ))^2:=by gcongr
          nlinarith[Zq sq an]
        have I7:=aa k (cost w 1) (by omega) (by omega);have I8:=aa (m-k) (cost s 1) (by omega) (by omega);have ok:=ih k (by omega) (by omega) a (by omega) I7 qd;have Sc:=ih (m-k) (by omega) (by omega) (a+k) (by omega) I8 qe;change (cost w Ao:ℝ)-cost w qd<=_ at ok;change (cost s ak:ℝ)-cost s qe<=_ at Sc;have Jc:(cost w 1:ℝ)+(cost s 1:ℝ)<=cost d 1:=by exact_mod_cast Jb
        have Ra:=Qd v hk1 hk2 A1 (Tt _) (Tt _) Jc (by rwa[<-ab]);have Ri:(cost d dZ:ℝ)<=(cost d mV:ℝ):=by exact_mod_cast J4
        linarith
  have JV:(cost A 1:ℝ)<=9*q*(n:ℝ)^2:=by
    have h:=Ap n (cost A 1) f;have an:0<=q*(n:ℝ)^2:=by rw[ab];positivity
    linarith
  have JL:=J5 n (by omega) 0 (Si n).le (by rw[M];exact JV) C;rw[M]at JL;have Rk:0<=(1200/(n:ℝ))*(cost A 1:ℝ)*Sv (cost A 1):=by positivity
  have Rp:(7/8)*r*(cost A 1:ℝ)<=r*(cost A 1:ℝ):=Zm (by linarith) (Tt _);linarith
end OMA.oz
end
namespace bV
open Equiv
def er{n:H}(a:Be n)(u k:Z n):Be n:=match n with|0=>a|_+1=>a.trans ((finSuccEquiv' (a u)).trans (finSuccEquiv' k).symm)
def sV{n:H}(b a:Be n)(u:Z n):Prop:=∀x y:Z n,x≠u->y≠u->(a x<a y↔b x<b y)
lemma Nz{n:H}(b a:Be n)(u:Z n)(h:sV b a u):a=er b u (a u):=by cases n with|zero=>exact Ta u|succ n=>
    let d (i:Z n):=b.symm ((b u).succAbove i);have m (i:Z n):b (d i)=(b u).succAbove i:=b.apply_symm_apply _;have k (i:Z n):d i≠u:=by intro e;exact Fin.succAbove_ne (b u) i ((m i).symm.trans (Zg b e))
    let f (i:Z n):=a (d i);have o:StrictMono f:=by intro i j hij;apply (h _ _ (k i) (k j)).2;simpa only[m]using (ZP (b u) hij)
    have t:Set.range f=Set.range (a u).succAbove:=by
      rw[Fin.range_succAbove];ext v;change (∃i,f i=v)↔v≠a u;constructor;·rintro⟨i,rfl⟩c;exact k i (a.ag c)
      · intro r;have q:a.symm v≠u:=by intro c;exact r ((a.apply_symm_apply v).symm.trans (Zg a c))
        obtain⟨i,hi⟩:=Tz (b.ag.ne q);exact⟨i,by simp[f,d,hi]⟩
    have l:=(o.range_inj (ZP (a u))).mp t;ext x;by_cases p:x=u;·subst x;simp[er]
    · obtain⟨i,hi⟩:=Tz (b.ag.ne p);have g:x=d i:=by simp[d,hi]
      have s:a x=(a u).succAbove i:=g▸congrFun l i;simpa[er,<-hi]using Zg Uz s
end bV
namespace bV
open Equiv
lemma NB{n:H}(a:Be n)(u k:Z n):sV a (er a u k) u:=by cases n with|zero=>exact Ta u|succ n=>intro x y hx hy;obtain⟨i,hi⟩:=Tz (a.ag.ne hx);obtain⟨j,hj⟩:=Tz (a.ag.ne hy);simp[er,<-hi,<-hj]
def fW{n:H}(a:Be n):Za (Be n):=((Sr n)×ˢ(Sr n)).M fun (u,k)=>er a u k
lemma Lw{n:H}(b a:Be n):a∈fW b↔∃u,sV b a u:=by
  constructor;·rintro h;obtain⟨⟨u,k⟩,_,h⟩:=List.mem_map.mp h;exact⟨u,h▸NB b u k⟩
  ·rintro⟨u,hu⟩;change a∈List.M _ _;apply List.mem_map.mpr;exact⟨(u,a u),by simp,(Nz b a u hu).symm⟩
def gN{n:H}(a:Be n->H)(b:Be n):=(fW b).find? fun σ=>decide (a σ<a b)
def dX{n:H}(a:Be n->H):H->Be n->Be n|0,π=>π| k+1,π=>match gN a π with|none=>π| some σ=>dX a k σ
lemma Ox{n:H}(a:Be n->H)(c:H)(b:Be n)(f:a b<=c):a (dX a c b)<=a b∧∀(u:Z n)(σ:Be n),sV (dX a c b) σ u->a (dX a c b)<=a σ:=by induction c generalizing b with|zero=>simp only[dX];exact⟨Zf,fun _ _ _=>f.trans (TX _)⟩|succ c ih=>cases h:gN a b with|none=>simp only[dX,h];refine⟨Zf,?_⟩;intro u σ ho;have i:=(Lw b σ).mpr ⟨u,ho⟩;have e:=List.find?_eq_none.mp h σ i;simpa using e| some σ=>have g:decide (a σ<a b)=Zd:=List.find?_some (p:=fun τ=>decide (a τ<a b)) h;have d:a σ<a b:=of_decide_eq_true g;obtain⟨hle,g5⟩:=ih σ (by omega);simpa only[dX,h]using And.intro (hle.trans d.le) g5
end bV
namespace bV
open Equiv
def Ed{n:H}(w:Z n->H):Z n↪H×ₗZ n where
 toFun v:=toLex (w v,v)
 inj' _ _ h:=Zg (fun x=>(ofLex x).2) h
def nU{n:H}(w:Z n->H):=Finset.univ.M (Ed w)
lemma tw{n:H}(w:Z n->H):(nU w).Ao=n:=by simp[nU]
def nT{n:H}(w:Z n->H):Z n≃↥(nU w)where
 toFun v:=⟨Ed w v,Finset.mem_map.mpr ⟨v,SA _,rfl⟩⟩
 invFun x:=(ofLex x.1).2
 left_inv _:=rfl
 right_inv:=by rintro⟨x,hx⟩;obtain⟨v,_,rfl⟩:=Finset.mem_map.mp hx;rfl
def lj{n:H}(w:Z n->H):Be n:=(nT w).trans ((nU w).Sc (tw w)).symm.toEquiv
lemma M9{n:H}(w:Z n->H)(u v:Z n)(h:lj w u<lj w v):w u<=w v:=by let e:=(nU w).Sc (tw w);have a:=e.strictMono h;change e (e.symm (nT w u))<e (e.symm (nT w v))at a;simp only[OrderIso.apply_symm_apply]at a;change toLex (w u,u)<toLex (w v,v)at a;exact (Prod.Lex.toLex_lt_toLex.mp a).elim le_of_lt (fun h'=>h'.1.le)
end bV
namespace bV
open Equiv OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
def nQ{n:H}(a:Bo n)(v:Z n):=(Finset.univ.filter fun u:Z n=>a u v=true).Ao
lemma lL{n:H}(a:Bo n)(b:Be n):cost a b<=n*n:=by unfold cost;simpa using Finset.card_filter_le (s:=(Sz:Zx (Z n×Z n))) (fun e=>a e.1 e.2=Zd∧b e.2<b e.1)
def jS (aY:Input):Be aY.1:=dX (cost aY.2) (aY.1*aY.1) (lj (nQ aY.2))
def iB (aY:Input):Bq:=St fun v=>((jS aY) v).1
lemma MP (aY:Input):∃π_loc d9:Be aY.1,iB aY=St (fun v:Z aY.1=>(π_loc v).1)∧cost aY.2 π_loc<=cost aY.2 d9∧(∀u v:Z aY.1,d9 u<d9 v->nQ aY.2 u≤nQ aY.2 v)∧∀(u:Z aY.1)(π':Be aY.1),(∀x y:Z aY.1,x≠u->y≠u->(π' x<π' y↔π_loc x<π_loc y))->cost aY.2 π_loc<=cost aY.2 π':=by let a:=lj (nQ aY.2);have h:=Ox (cost aY.2) (aY.1*aY.1) a (lL _ _);exact⟨jS aY,a,rfl,h.1,M9 _,h.2⟩
end bV
namespace sW
open cS OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments OMA.oz
def n8 (a:Tolerance):ℚ:=((a.1/5)/4)*((a.1/5)^2/(350*400^2))
lemma Cu (a:Tolerance):0<n8 a:=by have h:=a.2;unfold n8;positivity
end sW
namespace ch
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
def aB{n:H}(a:Be n):Bq:=St fun v=>(a v).1
lemma Cd (n:H):St (fun v:Z n=>v.1)=Sx n:=by apply Tm (by simp);simp
lemma HM{n:H}(a:Be n):(aB a).Perm (Sx n):=by rw[<-Cd];exact a.ofFn_comp_perm Uz
def fM{n:H}(a:Bo n):Za Γ':=(St fun u:Z n=>St fun v:Z n=>Γ'.bit (a u v)).aj
lemma IF{α:Type*}{m n:H}(f:Z m->Z n->α)(u:Z m)(v:Z n):(St (fun i=>St (f i))).aj[u.1*n+v.1]?=Y (f u v):=by induction m with|zero=>exact u.elim0|succ m ih=>
    refine Uh ?_ (fun i=>?_) u;·simp only[List.ofFn_succ,To,Fin.val_zero,UI,Si];rw[List.getElem?_append_left (by simp)];simp[v.2]
    ·simp only[List.ofFn_succ,To,Fin.val_succ,SF];rw[List.getElem?_append_right (by simp;omega),TI,show i.1*n+n+v.1-n=i.1*n+v.1 by omega];exact ih (fun j=>f j.aa) i
def gI (n:H)(a:Za Γ')(u v:H):Zb:=decide (a[u*n+v]?=Y (Zw Zd))
lemma nt{n:H}(a:Bo n)(u v:Z n):gI n (fM a) u v=a u v:=by unfold gI fM;rw[IF (fun i j=>Zw (a i j)) u v];cases a u v<;>rfl
def bS (a:Bq)(v:H):H:=a[v]?.getD 0
lemma se{n:H}(a:Be n)(u:Z n):bS (aB a) u.1=(a u).1:=by simp[bS,aB,u.2]
def jH (first a:Bq):Bq:=first.M (bS a)
lemma Gp{n:H}(b a:Be n):jH (aB b) (aB a)=aB (b.trans a):=by change (St (fun v=>(b v).1)).M (bS (aB a))=_;rw[Uk];exact Zg St (funext fun v=>se a (b v))
lemma Ki{n:H}(b:Be n)(v:Z n):(aB b).idxOf v.1=(b.symm v).1:=by have a:=(HM b).nodup_iff.mpr List.nodup_range;simpa[aB]using a.idxOf_getElem (b.symm v).1 (by simp[aB])
def ja (n:H)(b:Za Γ')(a:Bq):H:=((Sx n).M fun u=>((Sx n).M fun v=>if gI n b u v=true∧bS a v<bS a u then 1 else 0).H0).H0
lemma Po (n:H)(f:H->H):((Sx n).M f).H0=∑i:Z n,f i.1:=by rw[<-Cd,Uk,UZ];rfl
lemma xU{n:H}(a:Bo n)(b:Be n):ja n (fM a) (aB b)=cost a b:=by unfold ja cost;simp only[Po,nt,se];calc _=∑e:Z n×Z n,if a e.1 e.2=Zd∧b e.2<b e.1 then (1:H)else 0:=(TJ _).symm
  _=_:=Tl (R:=H) _ _
end ch
namespace b0
open Computability bJ ch bP cS
lemma Nu (a:Bq):(V a).Ao=a.H0+a.Ao:=by induction a with|nil=>rfl|cons x a ih=>simp[ih];omega
lemma jZ (a:Bq)(c:H)(b:∀x∈a,x<c):(V a).Ao<=a.Ao*c:=by induction a with|nil=>simp|cons x a ih=>have d:=b x (by simp);have e:=ih (fun y hy=>b y (by simp[hy]));simp only[jk,Su,k5,Sl];nlinarith
lemma eC{n:H}(p:Be n):(V (aB p)).Ao<=n^2:=by have h:=jZ (aB p) n (by intro x hx;rw[aB,Va]at hx;obtain⟨v,rfl⟩:=hx;exact (p v).2);simpa[aB,Zy]using h
def fa{m:H}(a:H)(p:a3 m):Za Γ':=a0 m++a0 a++V (aB p)
lemma Fx{n m:H}(a:H)(p:a3 m)(d:m<=n)(b:a<=n):(fa a p).Ao<=(n+2)^2:=by have c:=eC p;simp only[fa,Su,k5];nlinarith
def kC (r:Σm:H,Za (a3 m)):Za Γ':=(St fun a:Z r.2.Ao=>fa a.1 r.2[a.1]).aj
lemma CT (n:H)(r:Σm:H,Za (a3 m))(b:r.1<=n)(c:r.2.Ao<=n+1):(kC r).Ao<=r.2.Ao*(n+2)^2:=by unfold kC;simp only[W9,Uk,Ut,UZ];calc _<=∑_a:Z r.2.Ao,(n+2)^2:=by apply SQ;intro a _;exact Fx a.1 _ b (by have:=a.2;omega)
  _=_:=by simp
def cC (a:c2):List Γ':=a.ah kC
lemma Dv (n:H)(a:c2)(b:∀r∈a,r.1≤n∧r.2.Ao≤n+1):(cC a).Ao<=k3 a*(n+2)^2:=by induction a with|nil=>simp[cC,k3]|cons r cB ih=>have c:=b r (by simp);have first:=CT n r c.1 c.2;have d:=ih (fun x hx=>b x (by simp[hx]));simpa[cC,k3,Us]using SJ first d
lemma zX{n:H}(A:bx n)(c:e3 n)(a:H)(b:a<=n+1):∀r∈dk A c a b,r.1≤n∧r.2.Ao≤n+1:=by induction a with|zero=>simp[dk]|succ d ih=>
    intro r hr;simp only[dk,Wd]at hr;rcases hr with rfl|hr;·simp only[lV,TI];omega
    ·exact ih (by omega) r hr
lemma A6{n:H}(A:bx n)(a:e3 n):(cC (dk A a (n+1) le_rfl)).Ao<=(n+2)^4:=by
 have h:=Dv n _ (zX A a (n+1) Zf);rw[Ix]at h;have b:(n+2).choose 2<=(n+2)^2:=by rw[UP];calc _<=(n+2)*(n+2-1):=Vj _ _
   _<=(n+2)*(n+2):=SD _ (Nat.sub_le _ _)
   _=_:=(Zy (n+2)).symm
 calc _<=(n+2).choose 2*(n+2)^2:=h
  _<=(n+2)^2*(n+2)^2:=So _ b
  _=_:=by ring
end b0
namespace et
open a7 (ay aQ)
open bf (J)
open bJ (a0)
open b3 (R)
variable{K L:Type}[Z0 K]
def pZ (Bb Bg:K)(a bT:L):ay K L:=ZH Bb (fun _ s=>decide (s=Y Ze)) (Zr id (E bT) (.push Bg Z4 (E a)))
lemma yS (M:L->ay K L){Bb Bg:K}(hne:Bb≠Bg)(e bT:L)(f:M e=pZ Bb Bg e bT)(d:AW K)(x a:H)(c:S):(Z6 M)^[x+1] (Z7 e (bI d Bb Bg (a0 x++c) (W a)))=Z7 bT (bI d Bb Bg c (W (a+x))):=by
 let q:=fun (l:L)xs n=>Z7 l (bI d Bb Bg xs (W n));have h (xs:S)(b:H):Z6 M (q e (aL::xs) b)=q e xs (b+1):=by simp[q,R,J,O,f,pZ,Sd,E,fK,gz d hne,gM d hne,W,Sg]
 have g (b:H):Z6 M (q e (.comma::c) b)=q bT c b:=by simp[q,R,J,O,f,pZ,Sd,E,fK]
 change (Z6 M)^[x+1] (q e (a0 x++c) a)=q bT c (a+x);induction x generalizing a with|zero=>simpa[a0,W]using g a|succ x ih=>
  have i:a0 (x+1)++c=aL::(a0 x++c):=by simp[a0,W,Sg]
  rw[i,Se,h,ih,show a+1+x=a+(x+1)by omega]
def t5 (p:AG K)(a bT:L):ay K L:=.pop p.Bb Z5 (.branch id (E a) (E bT))
def bA (a:Zb)(p:AG K)(s:aQ)(l:L):ay K L:=if a then ZG p.B0 (fun _=>s) (E l)else E l
def uP (a:Zb)(p:AG K)(c b:L):ay K L:=ZH p.Bg (fun _ s=>decide (s=Y Ze)) (Zr id (bA a p Ze b) (bA a p aL c))
def aU (a:Bool)(c b:S):=if a then c.A1++b else b
lemma Mv (M:L->ay K L)(p:AG K)(f:Zb)(h g bT:L)(m:M h=t5 p g bT)(k:M g=uP f p g h)(e:AW K)(c:Bq)(a d:S):(Z6 M)^[c.Ao+1+(V c).Ao] (Z7 h (p.aq e (W c.Ao) (V c++a) d))=Z7 bT (p.aq e [] a (aU f (V c) d)):=by
 let q:=fun (l:L)n w b=>Z7 l (p.aq e (W n) w b);have v (n:H)(s b:S):Z6 M (q h (n+1) s b)=q g n s b:=by simp[q,R,J,O,m,t5,Sd,E,W,Sg]
 have o (s b:S):Z6 M (q h 0 s b)=q bT 0 s b:=by simp[q,R,J,O,m,t5,Sd,E,W]
 have j (n:H)(s b:S):Z6 M (q g n (aL::s) b)=q g n s (aU f [aL] b):=by cases f<;>simp[q,R,J,O,k,uP,bA,Sd,E,aU]
 have i (n:H)(s b:S):Z6 M (q g n (.comma::s) b)=q h n s (aU f [Ze] b):=by cases f<;>simp[q,R,J,O,k,uP,bA,Sd,E,aU]
 have u (x n:H)(s b:S):(Z6 M)^[x+1] (q g n (a0 x++s) b)=q h n s (aU f (a0 x) b):=by induction x generalizing b with|zero=>simpa[a0,W]using i n s b|succ x ih=>
   have r:a0 (x+1)=aL::a0 x:=by simp[a0,W,Sg]
   rw[r,TZ,Se,j,ih];cases f<;>simp[aU,Ul,Sh]
 change (Z6 M)^[c.Ao+1+(V c).Ao] (q h c.Ao (V c++a) d)=q bT 0 a (aU f (V c) d);induction c generalizing d with|nil=>simpa[aU]using o a d|cons x c ih=>
  have t:(x::c).Ao+1+(V (x::c)).Ao=(c.Ao+1+(V c).Ao)+((x+1)+1):=by simp;omega
  rw[t,Sf,Se (Z6 M) (x+1),Sl,v,bJ.jk,Sh,u,ih];cases f<;>simp[aU,Tp,Sh]
def bB (Bb Bg:K)(a bT:L):ay K L:=ck.c6 Bb (E bT) fun s=>ZG Bg (fun _=>s) (E a)
lemma ks (M:L->ay K L){Bb Bg:K}(hne:Bb≠Bg)(f bT:L)(h:M f=bB Bb Bg f bT)(a:AW K)(e c:S):(Z6 M)^[e.Ao+1] (Z7 f (bI a Bb Bg e c))=Z7 bT (bI a Bb Bg [] (e.A1++c)):=by
 let q:=fun (l:L)s d=>Z7 l (bI a Bb Bg s d);have g (s:aQ)(ss bs:S):Z6 M (q f (s::ss) bs)=q f ss (s::bs):=by cases s with|bit b=>cases b<;>simp[q,R,J,O,h,bB,ck.c6,Sd,E,fK,gz a hne,gM a hne]|_=>simp[q,R,J,O,h,bB,ck.c6,Sd,E,fK,gz a hne,gM a hne]
 change (Z6 M)^[e.Ao+1] (q f e c)=q bT [] (e.A1++c);induction e generalizing c with|nil=>simp[q,R,J,O,h,bB,ck.c6,Sd,E]|cons s ss ih=>rw[Sl,Se,g,ih];simp[Ul,Sh]
end et
namespace dw
open a7 (aQ ay)
open bf (J)
open b3 (R)
structure bC where
 gU:H
 rm:H deriving Z0,Repr
def bz (d:bC):=d.gU+d.rm+1
def a0 (d:bC):S:=W d.gU++SK d.rm (Zw Z1)++[Ze]
def aE (a:List bC):=a.ah a0
structure GF where
 g8:Zb
 eZ:Za bC
 cB:Za bC deriving Repr
def cut:Za bC->GF
 | []=>⟨Zd,[],[]⟩
 |⟨v,0⟩::xs=>let c:=cut xs
  {c with eZ:=⟨0,v⟩::c.eZ}
 |⟨v,r+1⟩::xs=>⟨Z1,[],⟨v+1,r⟩::xs⟩
def cO (a:Za bC):=(cut a).eZ++(cut a).cB
def aZ:Za bC->H|[]=>0|d::xs=>d.gU+bz d*aZ xs
def cT (a:List bC):=(a.M bz).prod
lemma vq (a:Za bC):aZ a<cT a:=by induction a with|nil=>decide|cons d a ih=>
  change d.gU+bz d*aZ a<bz d*cT a;have b:bz d*(aZ a+1)<=bz d*cT a:=SD _ ih;rw[Nat.mul_succ]at b;have:d.gU<bz d:=by unfold bz;omega
  omega
lemma np (a:List bC):(cO a).M bz=a.M bz:=by induction a with|nil=>rfl|cons d a ih=>
    rcases d with⟨v,_|r⟩;·change bz ⟨0,v⟩::(cO a).M bz=bz ⟨v,0⟩::a.M bz;simp[bz,ih]
    ·simp[cO,cut,bz,Sk,TC]
lemma wc (a:Za bC):aZ (cO a)+(if (cut a).g8 then cT a else 0)=aZ a+1:=by induction a with|nil=>decide|cons d a ih=>
    rcases d with⟨v,_|r⟩;·change (0+bz ⟨0,v⟩*aZ (cO a))+(if (cut a).g8 then bz ⟨v,0⟩*cT a else 0)=v+bz ⟨v,0⟩*aZ a+1;cases h:(cut a).g8<;>simp[h,bz]at ih⊢<;>nlinarith
    ·change (v+1+bz ⟨v+1,r⟩*aZ a)+(if Z1 then cT _ else 0)=v+bz ⟨v,r+1⟩*aZ a+1;simp[bz];ring
lemma x8 (a:Za bC):(cut a).g8=Zd↔aZ a+1=cT a:=by have b:=wc a;have v:=vq a;have h:=vq (cO a);have c:cT (cO a)=cT a:=Zg List.prod (np a);rw[c]at h;cases e:(cut a).g8<;>simp[e]at b⊢<;>omega
lemma Md (a:Za bC)(h:(cut a).g8=Zd):aZ (cO a)=0:=by have v:=wc a;simp only[h,↓reduceIte,(x8 a).1 h]at v;omega
inductive aN where|aF|cE|l3|aJ (g8:Zb)|I (g8:Zb)deriving Z0,Zc
variable{K L:Type}[Z0 K]
def ax (p:AG K)(a:aN->L):aN->ay K L
 | .aF=>ck.c6 p.Bb (E (a (.aJ Zd))) fun s=>match s with|.bit true=>.push p.Bg Z4 (E (a .aF))| .bit false=>.push p.Bb Z4 (E (a .cE))|Ze=>E (a .l3)| _=>E (a (.aJ Zd))
 |.cE=>.pop p.Bg Z5 (.branch id (.push p.Bb Z4 (E (a .cE))) (E (a (.aJ false))))| .l3=>.pop p.Bg Z5 (.branch id (.push p.B0 Z2 (E (a .l3))) (.push p.B0 Z3 (E (a .aF))))| .aJ b=>et.bB p.B0 p.Bb (a (.aJ b)) (a (.I b))|.I _=>Zl
def cI (M:L->ay K L)(p:AG K)(a:aN->L):Prop:=∀s,(∀b,s≠.I b)->M (a s)=ax p a s
def mZ:Za bC->H
 | []=>1
 |⟨v,0⟩::xs=>2*v+2+mZ xs
 |⟨v,_+1⟩::_=>2*v+2
def c5 (a:List bC):=mZ a+((aE (cut a).eZ).Ao+1)
private lemma a4{A:Type*}{f:A->A}{x y z:A}{a b:H}(d:f^[a] x=y)(c:f^[b] y=z):f^[a+b] x=z:=by rw[Sk a b,Sf,d,c]
variable (M:L->ay K L)(p:AG K)(F:aN->L)(P:cI M p F)(T:AW K)
private def q (l:aN)(w:S)(n:H)(a:S):=Z7 (F l) (p.aq T w (W n) a)
include P in lemma CZ (v b:H)(a c:S):(Z6 M)^[v] (q p F T .aF (W v++a) b c)=q p F T .aF a (b+v) c:=by
 have d (s:S)(n:H):Z6 M (q p F T .aF (aL::s) n c)=q p F T .aF s (n+1) c:=by simp[q,R,J,O,P .aF (by simp),ax,ck.c6,Sd,E,W,Sg]
 induction v generalizing b with|zero=>simp[W]|succ v ih=>rw[show W (v+1)++a=aL::(W v++a)by simp[W,Sg],Se,d,ih,show b+1+v=b+(v+1)by omega]
include P in lemma KN (v:H)(a b:S):(Z6 M)^[v+1] (q p F T .cE a v b)=q p F T (.aJ Z1) (W v++a) 0 b:=by
 have c (s:S)(n:H):Z6 M (q p F T .cE s (n+1) b)=q p F T .cE (aL::s) n b:=by simp[q,R,J,O,P .cE (by simp),ax,Sd,E,W,Sg]
 induction v generalizing a with|zero=>simp[q,R,J,O,P .cE (by simp),ax,Sd,E,W]|succ v ih=>rw[Se,c,ih];simp[W,SE,Sh]
include P in lemma NY (v:H)(a b:S):(Z6 M)^[v+1] (q p F T .l3 a v b)=q p F T .aF a 0 (Ze::(SK v (Zw Z1)++b)):=by
 have c (s:S)(n:H):Z6 M (q p F T .l3 a (n+1) s)=q p F T .l3 a n (Zw Z1::s):=by simp[q,R,J,O,P .l3 (by simp),ax,Sd,E,W,Sg]
 induction v generalizing b with|zero=>simp[q,R,J,O,P .l3 (by simp),ax,Sd,E,W]|succ v ih=>rw[Se,c,ih];simp[SE,Sh]
include P in lemma My (b:Za bC)(a:S):(Z6 M)^[mZ b] (q p F T .aF (aE b) 0 a)=q p F T (.aJ (cut b).g8) (aE (cut b).cB) 0 ((aE (cut b).eZ).A1++a):=by induction b generalizing a with|nil=>simp[mZ,cut,aE,q,R,J,O,P .aF (by simp),ax,ck.c6,Sd,E]|cons d b ih=>
    rcases d with⟨v,_|r⟩
    · let t:=aE b;have e:=CZ M p F P T v 0 (Ze::t) a;rw[Si]at e;have c:(Z6 M)^[1] (q p F T .aF (.comma::t) v a)=q p F T .l3 t v a:=by simp[q,R,J,O,P .aF (by simp),ax,ck.c6,Sd,E]
      have h:=a4 (a4 (a4 e c) (NY M p F P T v t a)) (ih _);simpa[mZ,cut,aE,a0,t,W,Tp,Sh,Nat.two_mul,SH,Sk,TC]using h
    · let t:=SK r (Zw Z1)++[Ze]++aE b;have e:=CZ M p F P T v 0 (Zw Z1::t) a;rw[Si]at e;have i:(Z6 M)^[1] (q p F T .aF (.bit false::t) v a)=q p F T .cE (aL::t) v a:=by simp[q,R,J,O,P .aF (by simp),ax,ck.c6,Sd,E]
      have h:=a4 (a4 e i) (KN M p F P T v (aL::t) a);have f:SK (r+1) (Zw Z1:aQ)=Zw Z1::SK r (Zw Z1):=Sg;have g:SK (v+1) aL=SK v aL++[aL]:=SE;simpa[mZ,cut,aE,a0,t,W,f,g,Sh,Nat.two_mul,SH,Sk,TC]using h
include P in lemma D9 (a:Za bC):(Z6 M)^[c5 a] (Z7 (F .aF) (p.aq T (aE a) [] []))=Z7 (F (.I (cut a).g8)) (p.aq T (aE (cO a)) [] []):=by
 let c:=cut a;have b (s w:S):bI (p.aq T [] [] []) p.B0 p.Bb s w=p.aq T w [] s:=by
  funext k;by_cases f:k=p.B0;·subst k;simp[bI]
  by_cases e:k=p.Bb;·subst k;simp[bI,p.ts.symm]
  simp[bI,f,e,AG.aq,Sb]
 have h:=My M p F P T a [];simp only[Sj]at h;have d:=et.ks M p.ts (F (.aJ c.g8)) (F (.I c.g8)) (P _ (by simp)) (p.aq T [] [] []) (aE c.eZ).A1 (aE c.cB);rw[SL,SN,b,b]at d;have g:=a4 h d;simpa only[q,c,c5,cO,aE,TY,W,Uu]using g
lemma Mx (a:List bC):mZ a<=2*(aE a).Ao+1:=by induction a with|nil=>decide|cons d a ih=>rcases d with⟨v,_|r⟩<;>simp[mZ,aE,a0,W]at ih⊢;omega
lemma NK (a:List bC):(aE (cut a).eZ).Ao<=(aE a).Ao:=by induction a with|nil=>rfl|cons d a ih=>rcases d with⟨v,_|r⟩<;>simp[cut,aE,a0,W]at ih⊢;omega
lemma h8 (a:List bC):c5 a<=3*(aE a).Ao+2:=by unfold c5;have h:=Mx a;have z:=NK a;omega
end dw
namespace oK
open dw
open iN (pT K1)
open qm (yw count AO zi)
def kl{b:H}(i:Z b):bC:=⟨i.1,b-(i.1+1)⟩
@[simp]lemma M3{b:H}(i:Z b):bz (kl i)=b:=by simp only[bz,kl];omega
def w0{b:H}:(d:H)->(Z d->Z b)->Za bC|0,_=>[]|d+1,f=>w0 d (Fin.tail f)++[kl (f 0)]
@[simp]lemma Fo (xs ys:Za bC):cT (xs++ys)=cT xs*cT ys:=by simp[cT]
@[simp]lemma QA{b:H}(d:H)(f:Z d->Z b):cT (w0 d f)=b^d:=by induction d with|zero=>rfl|succ d ih=>rw[w0,Fo,ih];simp[cT,pow_succ]
variable{α β:Type*}
lemma q3{c b:List bC}(f:c.M bz=b.M bz)(e:aZ c=aZ b):c=b:=by induction c generalizing b with|nil=>cases b<;>simp_all|cons x c ih=>cases b with|nil=>simp at f| cons y b=>
   simp only[SG,List.cons.injEq]at f;obtain⟨hr,ht⟩:=f;have a (d:bC)(zs:Za bC):aZ (d::zs)%bz d=d.gU:=by rw[aZ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt];unfold bz;omega
   have g:x.gU=y.gU:=by rw[<-a x c,<-a y b,e,hr]
   have h:x=y:=by cases x;cases y;simp[bz]at hr g;congr 1;omega
   subst y;simp only[aZ,Nat.add_left_cancel_iff]at e;exact Zg (x::·) (ih ht (Nat.mul_left_cancel (by unfold bz;omega) e))
end oK
open dw (bC bz cO cT)
namespace kP
open a7 (aQ ay)
open bf (J)
open b3 (R)
open dw (aN aE a0 aZ c5 cut)
def mh (a:List bC):List bC:=(a.M bz).M (fun b=>⟨0,b-1⟩)
lemma DM (a:List bC):(mh a).M bz=a.M bz:=by induction a with|nil=>rfl|cons x a ih=>change bz ⟨0,bz x-1⟩::(mh a).M bz=bz x::a.M bz;simp[bz,ih]
@[simp]lemma DN (xs:Za bC):aZ (mh xs)=0:=by induction xs with|nil=>rfl|cons x xs ih=>change 0+bz _*aZ (mh xs)=0;simp[ih]
lemma Eb (a:Za bC):mh (cO a)=mh a:=congrArg (List.M (fun b=>(⟨0,b-1⟩:bC))) (dw.np a)
lemma zK (a:Za bC):cT (cO a)=cT a:=Zg List.prod (dw.np a)
lemma xT (a:List bC):(aE a).Ao=(a.M bz).H0:=by induction a with|nil=>rfl|cons x a ih=>simp[aE,a0,W,bz]at ih⊢;omega
lemma Ea (a:List bC):(aE (cO a)).Ao=(aE a).Ao:=by rw[xT,xT,dw.np]
lemma B9 (a:Za bC)(h:aZ a+1<cT a):(cut a).g8=Z1∧aZ (cO a)=aZ a+1:=by
 have b:(cut a).g8=Z1:=by
  cases e:(cut a).g8;·rfl
  ·have:=(dw.x8 a).mp e;omega
 exact⟨b,by simpa[b]using dw.wc a⟩
lemma Qt (a:Za bC)(h:aZ a+1=cT a):(cut a).g8=Zd∧cO a=mh a:=by have b:=(dw.x8 a).mpr h;exact⟨b,oK.q3 ((dw.np a).trans (DM a).symm) ((dw.Md a b).trans (DN a).symm)⟩
variable{X K L:Type}[Z0 K]
def kK:H->Za bC->Za (Za bC)|0,_=>[]|n+1,xs=>xs::kK n (cO xs)
lemma Qi (n:H)(a:Za bC)(h:aZ a+n<=cT a):(kK n a).M aZ=Vb (aZ a) n:=by induction n generalizing a with|zero=>rfl|succ n ih=>cases n with|zero=>rfl|succ n=>
   obtain⟨_,hv⟩:=B9 a (by omega);have b:aZ (cO a)+(n+1)<=cT (cO a):=by rw[zK,hv];omega
   rw[kK,SG,ih _ b,Vf,hv];rfl
def AU (a:Za bC->X->X):H->Za bC->X->X|0,_,x=>x| n+1,ds,x=>AU a n (cO ds) (a ds x)
def ba (b:Za bC->X->X)(a:Za bC->X->H):H->Za bC->X->H|0,_,_=>0| n+1,ds,x=>(a ds x+c5 ds)+ba b a n (cO ds) (b ds x)
lemma d4 (e:Za bC->X->X)(a:Za bC->X->H)(Ap:H)(f:∀d x,a d x≤Ap)(n:H)(d:Za bC)(x:X):ba e a n d x<=n*(Ap+3*(aE d).Ao+2):=by induction n generalizing d x with|zero=>simp[ba]|succ n ih=>have h:=ih (cO d) (e d x);rw[Ea]at h;have c:=dw.h8 d;have b:=f d x;rw[ba,SF];omega
private abbrev a4:=@dw.a4
section Execution
variable (M:L->ay K L)(p:AG K)(F:aN->L)(P:dw.cI M p F)(U:X->AW K)(bn:Za bC->X->X)(steps:Za bC->X->H)
def vH (a:Bq):Prop:=∀ds x,ds.M bz=a->(Z6 M)^[steps ds x] (Z7 (F (.I false)) (p.aq (U x) (aE ds) [] []))=Z7 (F .aF) (p.aq (U (bn ds x)) (aE ds) [] [])
include P in lemma rL (c:Bq)(e:vH M p F U bn steps c)(n:H)(b:List bC)(x:X)(d:b.M bz=c)(h:aZ b+(n+1)=cT b):(Z6 M)^[ba bn steps (n+1) b x] (Z7 (F (.I false)) (p.aq (U x) (aE b) [] []))=Z7 (F (.I true)) (p.aq (U (AU bn (n+1) b x)) (aE (mh b)) [] []):=by have first (zs:List bC)(a:X)(hs:zs.M bz=c):=a4 (e zs a hs) (dw.D9 M p F P (U (bn zs a)) zs);induction n generalizing b x with|zero=>obtain⟨hb,hw⟩:=Qt b h;simpa[ba,AU,hb,hw]using first b x d|succ n ih=>
  obtain⟨hb,hv⟩:=B9 b (by omega);have g:aZ (cO b)+(n+1)=cT (cO b):=by rw[zK,hv];omega
  have f:=first b x d;rw[hb]at f;simpa only[ba,AU,Eb]using (a4 f (ih _ _ ((dw.np b).trans d) g))
include P in lemma Iv (a:List bC)(x:X)(c:vH M p F U bn steps (a.M bz))(d:aZ a=0):(Z6 M)^[ba bn steps (cT a) a x] (Z7 (F (.I false)) (p.aq (U x) (aE a) [] []))=Z7 (F (.I true)) (p.aq (U (AU bn (cT a) a x)) (aE a) [] []):=by obtain⟨n,hn⟩:∃n,cT a=n+1:=UM (by have:=dw.vq a;omega);have b:mh a=a:=oK.q3 (DM a) ((DN a).trans d.symm);rw[hn];simpa only[b]using rL M p F P U bn steps _ c n a x rfl (by omega)
include P in def xj (Ap:H)(c:Za bC)(x:X)(d:∀b a,b.M bz=c.M bz->Sa (O M) (J (F (.I Z1)) (p.aq (U a) (aE b) [] [])) (Z7 (F .aF) (p.aq (U (bn b a)) (aE b) [] [])) Ap)(g:aZ c=0):Sa (O M) (J (F (.I Z1)) (p.aq (U x) (aE c) [] [])) (Z7 (F (.I true)) (p.aq (U (AU bn (cT c) c x)) (aE c) [] [])) (cT c*(Ap+3*(aE c).Ao+2)):=by
 let s:=fun (b:List bC)(a:X)=>if h:b.M bz=c.M bz then (d b a h).steps else 0;have e (b a):s b a<=Ap:=by
  by_cases h:b.M bz=c.M bz;·simpa[s,h]using (d b a h).steps_le_m
  ·simp[s,h]
 have f:vH M p F U bn s (c.M bz):=by intro b a h;rw[show s b a=(d b a h).steps by simp only[s,ZI h]];exact (d b a h).an
 exact⟨⟨_,Iv M p F P U bn s c x f g⟩,d4 bn s Ap e _ c x⟩
end Execution
namespace D0
end D0
end kP
open e7 (cF)
open oK (kl)
namespace fp
open dw (aZ aE)
open oK (M3 q3)
open kP (kK AU)
def eV{n k:H}(w:cF n k):Za (bC×bC):=w.M (fun p=>(kl p.1,kl p.2))
def dM{n k:H}(w:cF n k):Za bC:=(eV w).ah (fun p=>[p.1,p.2])
def es (n k:H):H->Bq|0=>[]|d+1=>n::k::es n k d
lemma Cg{n k:H}(v:Z n×Z k)(w:cF n k):dM (v::w)=kl v.1::kl v.2::dM w:=rfl
lemma uC{n k:H}(w:cF n k):(dM w).M bz=es n k w.Ao:=by induction w with|nil=>rfl|cons v w ih=>simp[Cg,ih,es]
lemma Mi{n k:H}(w:cF n k):cT (dM w)=(n*k)^w.Ao:=by rw[cT,uC];induction w with|nil=>rfl|cons v w ih=>simp only[Sl,es,List.prod_cons,ih,pow_succ];ac_rfl
lemma Ci{n k:H}(w:cF n k):(aE (dM w)).Ao=w.Ao*(n+k):=by rw[kP.xT,uC];induction w with|nil=>simp[es]|cons v w ih=>simp[es,ih,SF];omega
lemma AB{b:H}(x:bC)(h:bz x=b):∃a:Z b,kl a=x:=by rcases x with⟨u,f⟩;change u+f+1=b at h;refine⟨⟨u,by omega⟩,?_⟩;simp only[kl];congr 1;omega
lemma P3{n k d:H}(b:Za bC)(h:b.M bz=es n k d):∃w:cF n k,w.Ao=d∧dM w=b:=by induction d generalizing b with|zero=>cases b<;>simp_all[es,dM,eV]|succ d ih=>cases b with|nil=>simp[es]at h| cons u b=>cases b with|nil=>simp[es]at h| cons a cB=>
    obtain⟨hu,ha,hr⟩:bz u=n∧bz a=k∧cB.M bz=es n k d:=by simpa[es]using h
    obtain⟨w,hw,rfl⟩:=ih cB hr;obtain⟨v,rfl⟩:=AB u hu;obtain⟨l,rfl⟩:=AB a ha;exact⟨(v,l)::w,by simp[hw],rfl⟩
lemma ON{c:H}{a b:Za bC}(h:b∈kK c a):b.M bz=a.M bz:=by induction c generalizing a with|zero=>simp[kK]at h| succ m ih=>
  rcases List.mem_cons.mp h with rfl|ht;·rfl
  ·exact (ih ht).trans (dw.np _)
lemma DE (b a:Za bC)(c:aZ b=0)(d:a.M bz=b.M bz):a∈kK (cT b) b:=by
 have f:aZ a<cT b:=by rw[<-show cT a=cT b from Zg List.prod d];exact dw.vq _
 have e:=kP.Qi (cT b) b (by simp[c]);have g:aZ a∈(kK (cT b) b).M aZ:=by rw[e,c];simpa using f
 obtain⟨ds,hd,hv⟩:=List.mem_map.mp g;exact q3 ((ON hd).trans d.symm) hv▸hd
lemma IP{n k d:H}(a:Za bC)(c:aZ a=0)(e:a.M bz=es n k d)(w:cF n k)(b:w.Ao=d):dM w∈kK (cT a) a:=DE _ _ c (by rw[uC,b,e])
lemma MQ{X:Type}(b:Za bC->X->X)(ok:X->Prop)(e:∀ds x,ok x->ok (b ds x))(a:H)(c:Za bC)(x:X)(d:ok x):ok (AU b a c x):=by induction a generalizing x c with|zero=>exact d|succ f ih=>exact ih _ _ (e _ _ d)
lemma BG{X:Type}(b:Za bC->X->X)(ok:X->Prop)(i:∀ds x,ok x->ok (b ds x))(d:H)(e a:Za bC)(g:∀x,ok (b a x))(x:X)(c:a∈kK d e):ok (AU b d e x):=by induction d generalizing e x with|zero=>simp[kK]at c| succ f ih=>
  rcases List.mem_cons.mp c with rfl|h;·exact MQ b ok i f (cO a) (b a x) (g x)
  ·exact ih _ _ h
end fp
namespace eh
open dw (aZ)
open fp (dM es)
open e7 (b2)
variable{n k:H}
def a6[Zj n][Zj k]:Za bC->cF n k|u::a::ds=>(Fin.ofNat n u.gU,Fin.ofNat k a.gU)::a6 ds|_=>[]
lemma CI[Zj n][Zj k](w:cF n k):a6 (dM w)=w:=by induction w with|nil=>rfl|cons v w ih=>rw[fp.Cg,a6,ih];congr 1;apply Prod.ext<;>apply Ty<;>exact Nat.mod_eq_of_lt (by first|exact v.1.2|exact v.2.2)
def jl{A1:Type}(a:A1->H)(c:A1):Zi A1->Zi A1|none=>Y c|some b=>some (if a c<a b then c else b)
lemma NQ{A1:Type}(d:A1->H)(c:A1)(a:Zi A1):∃q,jl d c a=Y q∧d q≤d c:=by cases a with|none=>exact⟨_,rfl,Zf⟩|some b=>
  by_cases h:d c<d b;·exact⟨c,by simp[jl,h],Zf⟩
  ·exact⟨b,by simp[jl,h],le_of_not_gt h⟩
lemma KM{A1:Type}(a:A1->H)(c b:A1):∃q,jl a c (Y b)=Y q∧a q≤a b:=by
 by_cases h:a c<a b;·exact⟨c,by simp[jl,h],h.le⟩
 ·exact⟨b,by simp[jl,h],Zf⟩
variable[Zj k](D:Bo n)(t:H)(bs:Za (Za (Z n)))
def gd[Zj n](a:Za bC):=jl (ea.cost D) (b2 D t bs (a6 (n:=n) (k:=k) a))
def pq[Zj n](a:Za bC):Be n:=(kP.AU (gd (k:=k) D t bs) (cT a) a none).AR 1
lemma Io[Zj n](a:Za bC)(i:aZ a=0)(j:a.M bz=es n k (bs.Ao*t^2))(w:cF n k)(f:w.Ao=bs.Ao*t^2):ea.cost D (pq (k:=k) D t bs a)<=ea.cost D (b2 D t bs w):=by
 let c:=ea.cost D;let e:=c (b2 D t bs w);let ok (s:Zi (Be n)):=∃q,s=Y q∧c q≤e;have g ds s (h:ok s):ok (gd (k:=k) D t bs ds s):=by obtain⟨b,rfl,hb⟩:=h;obtain⟨q,hq,hc⟩:=KM c (b2 D t bs (a6 (k:=k) ds)) b;exact⟨q,hq,hc.trans hb⟩
 have d s:ok (gd (k:=k) D t bs (dM w) s):=by simpa only[ok,gd,CI,e]using NQ c (b2 D t bs w) s
 obtain⟨q,hq,hc⟩:=fp.BG _ ok g (cT a) a (dM w) d Zs (fp.IP a i j w f);simpa only[pq,hq,Tx]using hc
def mg[Zj n](d:H):Za bC:=dM (SK d ((0:Z n),(0:Z k)))
lemma vC[Zj n](d:H):(mg (n:=n) (k:=k) d).M bz=es n k d:=by simp[mg,fp.uC]
lemma vD[Zj n](d:H):aZ (mg (n:=n) (k:=k) d)=0:=by induction d with|zero=>rfl|succ d ih=>change 0+bz _*(0+bz _*aZ (mg (n:=n) (k:=k) d))=0;simp[ih]
def aO:Be n:=if hn:n=0 then 1 else let _:Zj n:=⟨hn⟩
  pq (k:=k) D t bs (mg (n:=n) (k:=k) (bs.Ao*t^2))
lemma Ma (w:cF n k)(b:w.Ao=bs.Ao*t^2):ea.cost D (aO (k:=k) D t bs)<=ea.cost D (b2 D t bs w):=by
  by_cases a:n=0;·subst n;simp[ea.cost]
  ·let _:Zj n:=⟨a⟩;simp only[aO,dif_neg a];exact Io _ _ _ _ (vD _) (vC _) _ b
open f7 oF
def gq (a:ℚ){n:H}(b:Bo n):Be n:=let _:Zj (bZ a):=⟨(oU a).ne'⟩
 aO (k:=bZ a) b (b8 a) (bL n (oU a))
lemma D6 (a:ℚ)(c:0<a){n:H}(b:Bo n)(d:Be n):(ea.cost b (gq a b):ℚ)<=(ea.cost b d:ℚ)+a*(n:ℚ)^2:=by let _:Zj (bZ a):=⟨(oU a).ne'⟩;have e:=e7.Hn b (b8 a) (CX a) (bL n (oU a)) (A2 n _) (mem_flatten _) _ d (Ma (k:=bZ a) b _ _);have g:=PS a c n;have f:=lG n (bZ a) (b8 a) (oU a);unfold gq;linarith
end eh
namespace oN
open cS
open sW (n8 Cu)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments OMA.oz
def b1{n:H}(b:Tolerance)(A:bx n)(a m:H)(h:a+m<=n):a3 m:=eh.gq (n8 b) (dN A a m h)
def pC{n:H}(a:Tolerance)(A:bx n):a3 n:=bP.j1 A (b1 a A)
lemma Kx{n:H}(A:bx n)(e:IsTournament ⟨n,A⟩)(d:∀(u:Z n)(τ:a3 n),(∀x y,x≠u->y≠u->(τ x<τ y↔x<y))->cost A 1≤cost A τ)(b:Tolerance)(p:a3 n):(cost A (pC b A):ℝ)<=(cost A p:ℝ)+((b.1/5:ℚ):ℝ)*(cost A 1:ℝ):=by
  rw[pC,bP.CN];apply Kw e d b (eX A (b1 b A));·intro a m ha;dsimp only;intro _ opt;apply le_trans (Nat.cast_le.mpr (O0 A (b1 b A) a m ha));exact eh.D6 (n8 b) (Cu b) _ opt
  ·intro a m ha;dsimp only;intro f _ k hk1 hk2 c hl hr;exact O1 A (b1 b A) a m ha f k hk1 hk2 c hl hr
def gq (b:Tolerance)(aY:Input):a3 aY.1:=let a:=bV.jS aY
 let A:=fun i j=>aY.2 (a.symm i) (a.symm j)
 a.trans (pC b A)
lemma LH (c:Tolerance)(aY:Input)(m:IsTournament aY)(b:a3 aY.1):(cost aY.2 (gq c aY):ℚ)<=(1+c.1)*(cost aY.2 b:ℚ):=by
 let a:=bV.jS aY;let A:=fun i j=>aY.2 (a.symm i) (a.symm j);let d:=a.symm.trans b;obtain⟨reported,degreeOrder,henc,hdegree,hsorted,hlocal⟩:=bV.MP aY;have r:a=reported:=by ext i;exact congrFun (List.ofFn_injective henc) i
 subst reported;have f:IsTournament ⟨aY.1,A⟩:=BJ m ⟨a.symm,a.symm.ag⟩;have k:cost A 1=cost aY.2 a:=by
  have g:a.trans (1:a3 aY.1)=a:=by ext;rfl
  simpa only[g]using (tN aY.2 a 1).symm
 have s (u:Z aY.1)(τ:a3 aY.1)(hτ:∀x y,x≠u->y≠u->(τ x<τ y↔x<y)):cost A 1≤cost A τ:=by
  rw[k,<-tN aY.2 a τ];apply hlocal (a.symm u);intro x y hx hy;apply hτ;·exact fun h=>hx (a.ag (h.trans (a.apply_symm_apply u).symm))
  ·exact fun h=>hy (a.ag (h.trans (a.apply_symm_apply u).symm))
 have t:=GJ m degreeOrder b hsorted;have q:(cost A 1:ℝ)<=5*(cost aY.2 b:ℝ):=by rw[k];exact_mod_cast hdegree.trans t
 have l:=Kx A f s c d;have n:cost aY.2 (gq c aY)=cost A (pC c A):=tN aY.2 a _;have o:cost A d=cost aY.2 b:=by
  have e:a.trans d=b:=by ext v;simp[d]
  simpa only[e]using (tN aY.2 a d).symm
 rw[o]at l;rw[n];have w:(0:ℝ)<(c.1:ℝ):=by exact_mod_cast c.2
 have z:=mul_le_mul_of_nonneg_left q (show 0<=(c.1:ℝ)/5 by positivity);have p:(cost A (pC c A):ℝ)<=(1+(c.1:ℝ))*(cost aY.2 b:ℝ):=by push_cast at l;linarith
 exact_mod_cast p
end oN
namespace jv
open oF
def ny (x a:H):H:=(x+a-1)/a
def dJ (a b:H):H:=ny (2*b) a+1
def eH (a b:H):H:=ny (2*dJ a b*b) a+1
lemma z4 (x a:H):ny x a=⌈(x:ℚ)/a⌉₊:=by
 by_cases c:a=0;·simp[c,ny]
 have b:0<a:=Sm c;have ha':0<(a:ℚ):=by exact_mod_cast b
 change x⌈/⌉a=_;apply eq_of_forall_ge_iff;intro k;rw[ceilDiv_le_iff_le_mul b,Nat.ceil_le,ZF ha',mul_comm (k:ℚ)];norm_cast
lemma Mq (a b:H):dJ a b=bZ ((a:ℚ)/b)∧eH a b=b8 ((a:ℚ)/b):=by
 have c:dJ a b=bZ ((a:ℚ)/b):=by unfold dJ bZ;rw[z4];push_cast;rw[div_div_eq_mul_div]
 refine⟨c,?_⟩;unfold eH b8;rw[z4,c];push_cast;rw[div_div_eq_mul_div]
end jv
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (IsTournament Tolerance)
namespace hF
open jv oF f7 jw ni dQ cS
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (Input)
def dz (a:H):=a^3
def dy (b:H):=(5^3*4*350*400^2)*b^3
lemma Ct (c:Tolerance)(a b:H)(h:(a:ℚ)/b=c.1):(dz a:ℚ)/(dy b:ℚ)=sW.n8 c:=by
 have d:b≠0:=by
  intro e;have hz':c.1=0:=by simpa[e]using h.symm
  exact c.2.ne' hz'
 have hb':(b:ℚ)≠0:=by exact_mod_cast d
 unfold dz dy sW.n8;rw[<-h];push_cast;field_simp[hb'];ring
lemma Bn (a:Tolerance):(a.1.num.natAbs:ℚ)/a.1.den=a.1:=by
 have b:(a.1.num.natAbs:ℚ)=(a.1.num:ℚ):=by rw[<-Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr a.2.le)]
 simpa only[b]using Rat.num_div_den a.1
end hF
open hF (dy dz)
namespace lD
open cS f7 jv oF
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (Input cost)
open hF (Bn Ct)
def md{n:H}(a:bx n)(k t:H)(b:0<k):a3 n:=let _:Zj k:=⟨b.ne'⟩
 eh.aO (k:=k) a t (bL n b)
def gq{n:H}(a b:H)(c:bx n):a3 n:=md c (dJ a b) (eH a b) (by simp[dJ])
lemma HR{n:H}(a b:H)(c:bx n):gq a b c=eh.gq ((a:ℚ)/b) c:=by
 obtain⟨hk,ht⟩:=Mq a b;have d (k k' t t':H)(h:0<k)(h':0<k')(h₁:k=k')(h₂:t=t'):md c k t h=md c k' t' h':=by subst k';subst t';rfl
 exact d _ _ _ _ _ _ hk ht
def ux (a b:H)(g:Input):a3 g.1:=let c:=bV.jS g
 let A:=fun i j=>g.2 (c.symm i) (c.symm j)
 c.trans (bP.j1 A (fun x m h=>gq (dz a) (dy b) (dN A x m h)))
lemma Lz (a:Tolerance)(g:Input):ux a.1.num.natAbs a.1.den g=oN.gq a g:=by unfold ux oN.gq oN.pC oN.b1;simp only[HR,Ct a _ _ (Bn a)]
lemma M0 (a:Tolerance)(g:Input)(c:IsTournament g)(b:a3 g.1):(cost g.2 (ux a.1.num.natAbs a.1.den g):ℚ)<=(1+a.1)*cost g.2 b:=by rw[Lz];exact oN.LH a g c b
end lD
open jv (dJ eH)
namespace eL
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments cS bP ch
def b1{n:H}(A:bx n)(k t:H)(b:0<k):e3 n:=fun a m h=>lD.md (dN A a m h) k t b
def aw{n:H}(A:bx n)(k t:H)(a:0<k):c2:=dk A (b1 A k t a) (n+1) Zf
def gT (g:Input):bx g.1:=let a:=bV.jS g
 fun i j=>g.2 (a.symm i) (a.symm j)
def Bl (a b:H)(g:Input):e3 g.1:=b1 (gT g) (dJ (dz a) (dy b)) (eH (dz a) (dy b)) (by simp[dJ])
def qT (a b:H)(g:Input):c2:=dk (gT g) (Bl a b g) (g.1+1) Zf
def mX (a:Tolerance)(g:Input):Bq:=aB (lD.ux a.1.num.natAbs a.1.den g)
lemma L2 (a:Tolerance)(g:Input)(b:IsTournament g):∃π:Be g.1,mX a g=St (fun v:Z g.1=>(π v).1)∧∀p:Be g.1,(cost g.2 π:ℚ)≤(1+a.1)*cost g.2 p:=⟨_,rfl,lD.M0 a g b⟩
end eL
namespace a9
open a7 (ay aQ)
open b3 (R)
variable{K L:Type}[Z0 K]
def aG (a:L)(b:AW K):Uf (fun _:K=>aQ) L Zb:=⟨Y a,Z1,b⟩
def bR (k:K)(a cq:L):ay K L:=.pop k Z5 (.branch id (E a) (E cq))
lemma wK (M:L->ay K L)(k:K)(c cq:L)(d:M c=bR k c cq)(a:AW K)(b:S):(Z6 M)^[b.Ao+1] (Y (aG c (Sb a k b)))=Y (aG cq (Sb a k [])):=by induction b with|nil=>simp[R,aG,O,d,bR,Sd,E]|cons x b ih=>rw[Sl,Se];simpa[R,aG,O,d,bR,Sd,E]using ih
lemma da (M:L->ay K L)(k:K)(b cq:L)(c:M b=bR k b cq)(a:AW K):(Z6 M)^[(a k).Ao+1] (Y (aG b a))=Y (aG cq (Sb a k [])):=by simpa using wK M k b cq c a (a k)
def aH (bT:L):Za (K×L)->L|[]=>bT|(_,l)::_=>l
def kL (M:L->ay K L)(bT:L):Za (K×L)->Prop|[]=>True|(k,l)::cB=>M l=bR k l (aH bT cB)∧kL M bT cB
def g0:Za (K×L)->(AW K)->AW K|[],T=>T| (k,_)::cB,T=>g0 cB (Sb T k [])
def ba:Za (K×L)->(AW K)->H|[],_=>0| (k,_)::cB,T=>(T k).Ao+1+ba cB (Sb T k [])
lemma oW (b:Za (K×L))(a:AW K)(k:K):g0 b a k=if k∈b.M Tf then[]else a k:=by induction b generalizing a with|nil=>simp[g0]|cons p cB ih=>
    rcases p with⟨i,l⟩;rw[g0,ih];by_cases h:k=i;·subst k;simp
    ·simp only[SG,Wd,h,false_or];simp[Sb,h]
lemma n6 (M:L->ay K L)(bT:L)(b:Za (K×L))(c:kL M bT b)(a:AW K):(Z6 M)^[ba b a] (Y (aG (aH bT b) a))=Y (aG bT (g0 b a)):=by induction b generalizing a with|nil=>rfl|cons p cB ih=>rcases p with⟨k,l⟩;change _∧_ at c;rw[ba,Sk,Sf];change (Z6 M)^[ba cB (Sb a k [])] ((Z6 M)^[(a k).Ao+1] (Y (aG l a)))=_;rw[da M k l (aH bT cB) c.1,ih c.2];rfl
def bH (b:Za (K×L))(a:AW K):H:=(b.M (fun p=>(a p.1).Ao+1)).H0
lemma nH (b:Za (K×L))(a:AW K):ba b a<=bH b a:=by induction b generalizing a with|nil=>rfl|cons p cB ih=>
  rcases p with⟨k,l⟩;have c:bH cB (Sb a k [])<=bH cB a:=by unfold bH;clear ih;induction cB with|nil=>rfl|cons p cB ih=>simp only[SG,Tr];apply SJ _ ih;by_cases h:p.1=k<;>simp[Sb,h]
  simpa[ba,bH]using SU ((ih _).trans c) ((a k).Ao+1)
def Cp (M:L->ay K L)(bT:L)(b:Za (K×L))(d:kL M bT b)(c:M bT=Zl)(a:AW K):Sa (O M) (aG (aH bT b) a) (Y ⟨Zs,Z1,g0 b a⟩) (bH b a+1)where
 steps:=ba b a+1
 evals_in_steps:=by change (Z6 M)^[ba b a+1] (Y (aG (aH bT b) a))=_;rw[SB,n6 M bT b d];simp[R,aG,O,c,Sd]
 steps_le_m:=TN (nH b a) 1
end a9
namespace zr
open a7 (ay aQ)
open bf (J)
open b3 (R)
variable{K L:Type}
variable[Z0 K]
abbrev DR (M:L->ay K L)(t:H)(p:L)(x:AW K)(q:L)(y:AW K):=(Z6 M)^[t] (Z7 p x)=Z7 q y
end zr
namespace dV
variable{K an L L' H0 ak:Type}[Z0 K][Z0 an]
def dd (a:L->L'):SX (fun _:K=>ak) L H0->SX (fun _:K⊕an=>ak) L' H0|.push k f q=>.push (Z9 k) f (dd a q)| .peek k f q=>.peek (Z9 k) f (dd a q)| .pop k f q=>.pop (Z9 k) f (dd a q)|.load f q=>.load f (dd a q)| Zr f p q=>Zr f (dd a p) (dd a q)| .goto f=>.goto (a∘f)|Zl=>Zl
def aq (b:K->Za ak)(a:an->Za ak):K⊕an->Za ak:=Wj b a
def fB (b:L->L')(a:an->Za ak)(c:Uf (fun _:K=>ak) L H0):Uf (fun _:K⊕an=>ak) L' H0:=⟨c.l.M b,c.var,aq c.stk a⟩
lemma lO (c:K->Za ak)(a:an->Za ak)(k:K)(b:Za ak):Sb (aq c a) (Z9 k) b=aq (Sb c k b) a:=by funext i;cases i with|inl j=>simp[aq,Sb]|inr j=>simp[aq,Sb]
lemma Pb (c:L->L')(b:an->Za ak)(q:SX (fun _:K=>ak) L H0)(v:H0)(a:K->Za ak):Sd (dd c q) v (aq a b)=fB c b (Sd q v a):=by induction q generalizing v a with|push k f q ih=>simp only[dd,Sd,lO];exact ih _ _|peek k f q ih=>simp only[dd,Sd];exact ih _ _|pop k f q ih=>simp only[dd,Sd,lO];exact ih _ _|load f q ih=>simp only[dd,Sd];exact ih _ _|branch f p q ihp ihq=>cases h:f v<;>simp[dd,Sd,h,ihp,ihq]|goto f=>rfl|halt=>rfl
lemma Pg (b:L->L')(d:an->Za ak)(An:L->SX (fun _:K=>ak) L H0)(a:L'->SX (fun _:K⊕an=>ak) L' H0)(c:Uf (fun _:K=>ak) L H0)(e:∀l,c.l=Y l->a (b l)=dd b (An l)):O a (fB b d c)=(O An c).M (fB b d):=by rcases c with⟨l,v,U⟩;cases l with|none=>rfl|some l=>simp only[fB,Ti,O];rw[e l rfl,Pb];rfl
lemma yU (An:L->SX (fun _:K=>ak) L H0)(e:L)(b:An e=Zl)(h d:Uf (fun _:K=>ak) L H0)(n:H)(p:d.l=Y e)(f:(Z6 An)^[n] (Y h)=Y d)(i:H)(q:i<n)(c:Uf (fun _:K=>ak) L H0)(o:(Z6 An)^[i] (Y h)=Y c):c.l≠Y e:=by
 intro g;have first:O An c=Y ⟨Zs,c.var,c.stk⟩:=by rcases c with⟨l,v,U⟩;simp only at g;simp[O,g,b,Sd]
 have a:(Z6 An)^[n-i] (Y c)=Y d:=by rw[<-o,<-Sf];simpa[UC q.le]using f
 obtain⟨j,hj⟩:=UM (show n-i≠0 by omega);rw[hj,Se]at a;change (Z6 An)^[j] (O An c)=_ at a;rw[first]at a;cases j with|zero=>simp only[Function.iterate_zero_apply,Option.some.injEq]at a;have:=Zg TM2.Cfg.l a;simp[p]at this| succ j=>
  rw[Se]at a;have m:∀k,(Z6 An)^[k] none=none:=by intro k;induction k with|zero=>rfl|succ k ih=>simpa[Se]using ih
  change (Z6 An)^[j] none=Y d at a;rw[m]at a;contradiction
def j5 (e:L->L')(h:an->Za ak)(An:L->SX (fun _:K=>ak) L H0)(a:L'->SX (fun _:K⊕an=>ak) L' H0)(g:L)(d:An g=Zl)(k:∀l,l≠g->a (e l)=dd e (An l))(j f:Uf (fun _:K=>ak) L H0)(n:f.l=Y g){m:H}(b:Sa (O An) j (Y f) m):Sa (O a) (fB e h j) (Y (fB e h f)) m:=by apply b3.yV (O An) (O a) (fB e h) b;intro i hi c hc;apply Pg;intro l hl;apply k l;intro o;subst l;exact yU An g d j f b.steps n b.an i hi c hc hl
end dV
namespace bW
variable{K Ao L L' H0 ak:Type}[Z0 K][Z0 Ao]
def bd (a:K≃Ao)(b:L->L'):SX (fun _:K=>ak) L H0->SX (fun _:Ao=>ak) L' H0| ZG k f q=>ZG (a k) f (bd a b q)| ZR k f q=>ZR (a k) f (bd a b q)| ZH k f q=>ZH (a k) f (bd a b q)|.load f q=>.load f (bd a b q)| Zr f p q=>Zr f (bd a b p) (bd a b q)| .goto f=>.goto (b∘f)|Zl=>Zl
def aG (b:K≃Ao)(a:L->L')(c:Uf (fun _:K=>ak) L H0):Uf (fun _:Ao=>ak) L' H0:=⟨c.l.M a,c.var,c.stk∘b.symm⟩
lemma DC (a:K≃Ao)(c:K->Za ak)(k:K)(b:Za ak):Sb (c∘a.symm) (a k) b=(Sb c k b)∘a.symm:=by
  funext j;by_cases h:j=a k;·subst j;simp
  · have e:a.symm j≠k:=by intro d;exact h (by simpa using Zg a d)
    simp[Sb,h,e]
lemma Pc (b:K≃Ao)(c:L->L')(q:SX (fun _:K=>ak) L H0)(v:H0)(a:K->Za ak):Sd (bd b c q) v (a∘b.symm)=aG b c (Sd q v a):=by induction q generalizing v a with|push k f q ih=>simpa only[bd,Sd,Ut,TG,DC]using ih v (Sb a k (f v::a k))|peek k f q ih=>simpa only[bd,Sd,Ut,TG]                     using ih (f v (a   k).head?) a| pop k f q ih=>simpa only[bd,        Sd,          Ut,TG,DC]using (ih (f v (a k).head?) (Sb a k (a k).tail))| load f q ih=>simp only[bd,Sd];exact ih _ _|branch f p q ihp ihq=>cases h:f v<;>simp[bd,Sd,h,ihp,ihq]|goto f=>rfl|halt=>rfl
lemma Ph (d:K≃Ao)(b:L->L')(An:L->SX (fun _:K=>ak) L H0)(a:L'->SX (fun _:Ao=>ak) L' H0)(c:Uf (fun _:K=>ak) L H0)(e:∀l,c.l=Y l->a (b l)=bd d b (An l)):O a (aG d b c)=(O An c).M (aG d b):=by rcases c with⟨l,v,U⟩;cases l with|none=>rfl|some l=>simp only[aG,Ti,O];rw[e l rfl,Pc];rfl
def eY (h:K≃Ao)(e:L->L')(An:L->SX (fun _:K=>ak) L H0)(a:L'->SX (fun _:Ao=>ak) L' H0)(g:L)(d:An g=Zl)(k:∀l,l≠g->a (e l)=bd h e (An l))(j f:Uf (fun _:K=>ak) L H0)(n:f.l=Y g){m:H}(b:Sa (O An) j (Y f) m):Sa (O a) (aG h e j) (Y (aG h e f)) m:=by apply b3.yV (O An) (O a) (aG h e) b;intro i hi c hc;apply Ph;intro l hl;apply k l;intro o;subst l;exact dV.yU An g d j f b.steps n b.an i hi c hc hl
end bW
namespace cm
variable{ag K L ai H0 ak:Type}[Z0 ag][Z0 K]
def bd (a:ag↪K)(b:L->ai):SX (fun _:ag=>ak) L H0->SX (fun _:K=>ak) ai H0| ZG i f q=>ZG (a i) f (bd a b q)| ZR i f q=>ZR (a i) f (bd a b q)| ZH i f q=>ZH (a i) f (bd a b q)|.load f q=>.load f (bd a b q)| Zr f l r=>Zr f (bd a b l) (bd a b r)| .goto f=>.goto (b∘f)|Zl=>Zl
private noncomputable def ku (p:ag↪K)(a:K->Za ak)(b:ag->Za ak)(j:K):Za ak:=by classical exact if h:∃i,p i=j then b h.choose else a j
omit[Z0 K][Z0 ag]in lemma oT (p:ag↪K)(b:K->Za ak)(l:ag->Za ak)(i:ag):ku p b l (p i)=l i:=by classical
 unfold ku;split;next h=>exact congrArg l (p.ag h.choose_spec)
 next h=>exact Ui (h ⟨i,rfl⟩)
omit[Z0 K][Z0 ag]in lemma uB (p:ag↪K)(b:K->Za ak)(l:ag->Za ak)(j:K)(h:∀i,p i≠j):ku p b l j=b j:=by classical exact dif_neg (by simpa using h)
lemma DD (p:ag↪K)(b:K->Za ak)(l:ag->Za ak)(i:ag)(xs):Sb (ku p b l) (p i) xs=ku p b (Sb l i xs):=by
  funext j;by_cases h:∃a,p a=j
  · obtain⟨a,rfl⟩:=h;by_cases e:a=i;·subst a;simp[oT]
    ·simp[Ss e,Ss (p.ag.ne e),oT]
  ·have c:p i≠j:=fun e=>h ⟨i,e⟩;simp[Ss c.symm,uB p b _ j (fun a e=>h ⟨a,e⟩)]
private noncomputable def aG (p:ag↪K)(b:L->ai)(a:K->Za ak)(c:Uf (fun _:ag=>ak) L H0):Uf (fun _:K=>ak) ai H0:=⟨c.l.M b,c.var,ku p a c.stk⟩
lemma Es (p:ag↪K)(c:L->ai)(a:K->Za ak)(q:SX (fun _:ag=>ak) L H0)(r:H0)(b:ag->Za ak):Sd (bd p c q) r (ku p a b)=aG p c a (Sd q r b):=by induction q generalizing r b with|push i f q ih=>simpa only[bd,Sd,oT,DD]using ih r (Sb b i (f r::b i))|peek i f q ih=>simpa only[bd,Sd,oT]using ih (f r (b i).head?) b| pop i f q ih=>simpa only[bd,Sd,oT,DD]using ih (f r (b i).head?) (Sb b i (b i).tail)|load f q ih=>exact ih _ _|branch f l q hl hr=>cases h:f r<;>simp[bd,Sd,h,hl,hr]|goto f=>rfl|halt=>rfl
def BR (p:ag↪K)(a:L->ai)(ok:L->SX (fun _:ag=>ak) L H0)(M:ai->SX (fun _:K=>ak) ai H0)(k bT:L)(f:ok bT=Zl)(n:∀l,l≠bT->M (a l)=bd p a (ok l))(v w:H0)(x y:ag->Za ak)(b c:K->Za ak)(h₁:∀i,b (p i)=x i)(h₂:∀i,c (p i)=y i)(h₃:∀j,(∀i,p i≠j)->c j=b j){Ap:H}(d:Sa (O ok) ⟨Y k,v,x⟩ (Y ⟨Y bT,w,y⟩) Ap):Sa (O M) ⟨Y (a k),v,b⟩ (Y ⟨Y (a bT),w,c⟩) Ap:=by classical
  have m (nX:ag->Za ak)(xp:K->Za ak)(hon:∀i,xp (p i)=nX i)(JP:∀j,(∀i,p i≠j)->xp j=b j):ku p b nX=xp:=by
    funext j;by_cases h:∃i,p i=j;·obtain⟨i,rfl⟩:=h;exact (oT ..).trans (hon i).symm
    ·have g:∀i,p i≠j:=fun i e=>h ⟨i,e⟩;exact (uB _ _ _ _ g).trans (JP j g).symm
  have t:aG p a b ⟨Y k,v,x⟩=⟨Y (a k),v,b⟩:=by simp only[aG,Ti,m x b h₁ (fun _ _=>rfl)]
  have s:aG p a b ⟨Y bT,w,y⟩=⟨Y (a bT),w,c⟩:=by simp only[aG,Ti,m y c h₂ h₃]
  refine⟨⟨d.steps,?_⟩,d.steps_le_m⟩;rw[<-t,<-s];apply (b3.yV (O ok) (O M) (aG p a b) d ?_).an;intro i hi aW wk;have o:=dV.yU ok bT f _ _ d.steps rfl d.an i hi aW wk;rcases aW with⟨l,r,U⟩;cases l with|none=>rfl|some l=>have q:l≠bT:=fun e=>o (by simp[e]);simp only[aG,Ti,O,n l q];exact Zg Y (Es p a b (ok l) r U)
end cm
namespace zu
open a7 (ay aQ)
open bf (J)
open cm (bd)
open zr (DR)
variable{ag K L ai:Type}
lemma GX{e:ag↪K}{k:K}(a:∀j,e j≠k)(b:¬(∀j,e j≠k):=by decide):False:=b a
variable[Z0 ag][Z0 K]
def w5 (e:ag↪K)(b:L->ai){ok:L->ay ag L}{M:ai->ay K ai}{p q:L}{x y:AW ag}{u v:AW K}{t}(h:Sa (O ok) (J p x) (Z7 q y) t)(a:ok q=Zl:=by rfl)(c:∀l,l≠q->M (b l)=bd e b (ok l):=by intro l h;cases l<;>first|rfl|contradiction)(f:∀j,u (e j)=x j:=by intro j;fin_cases j<;>rfl)(d:∀j,v (e j)=y j:=by intro j;fin_cases j<;>rfl)(g:∀k,(∀j,e j≠k)->v k=u k:=by intro k off;fin_cases k<;>first|rfl|exact (GX off).elim):Sa (O M) (J (b p) u) (Z7 (b q) v) t:=cm.BR e b ok M p q a c Z1 Z1 x y u v f d g h
end zu
open b0 (fa)
open cS (a3)
open ch (aB)
namespace f9
open a7 (aQ ay)
open bf (J)
open b3 (R)
open bJ (a0)
inductive bb where|aw|aF|aO|m5|kx|aD|ao|B0|iS deriving Z0
instance:Zc bb where
 elems:={.aw,.aF,.aO,.m5,.kx,.aD,.ao,.B0,.iS}
 complete s:=by cases s<;>decide
abbrev B (m:H):=bb⊕Z m
abbrev bO{m:H}(s:bb):B m:=Z9 s
inductive G where|aA|c4|dC|p0|oq|nB|tn (o:Zh)|qO|kR (o:Zh)|mz (aV:Zb)|nK (aV:Zb)|uN (aV:Zb)|rl|f0|Dn|x4 deriving Z0,Zc
def qz:Zh->G|.eq=>.qO|_=>.mz Z1
def wj (o:Zh):G:=.mz (decide (o=.eq))
def oQ (a:Zb):G:=if a then .rl else .dC
def bY (m:H):AG (B m):=⟨bO .aw,bO .aF,bO .B0,by simp,by simp,by simp⟩
def ng (m:H):AG (B m):=⟨bO .aD,bO .m5,bO .B0,by simp,by simp,by simp⟩
def yM (m:H):AG (B m):=⟨bO .ao,bO .kx,bO .B0,by simp,by simp,by simp⟩
def wX (m:H):AG (B m):=⟨bO .aD,bO .aF,bO .iS,by simp,by simp,by simp⟩
def N (m:H):G->ay (B m) G| .aA=>ck.dB (bY m) .aA .c4| .c4=>ck.dW (bY m) .c4 .dC|.dC=>.peek (bO .aF) Z5 (.branch id (E .p0) (E .x4))|.p0=>et.pZ (bO .aF) (bO .aD) .p0 .oq| .oq=>et.pZ (bO .aF) (bO .ao) .oq .nB|.nB=>d3.eT (ng m) .nB .tn| .tn o=>d3.eW (ng m) (.tn o) (qz o)| .qO=>d3.eT (yM m) .qO .kR| .kR o=>d3.eW (yM m) (.kR o) (wj o)|.mz cE=>a9.bR (bO .ao) (.mz cE) (.nK cE)|.nK cE=>et.t5 (wX m) (.uN cE) (oQ cE)| .uN cE=>et.uP cE (wX m) (.uN cE) (.nK cE)| .rl=>et.bB (bO .iS) (bO .aO) .rl .f0| .f0=>a9.bR (bO .aF) .f0 .Dn| .Dn|.x4=>Zl
def aC (m:H):FinTM2:=Z8 (N m) (bO .aw) (bO .aO) .aA
structure Input (m:H)where
 aw:S
 aD:H
 ao:H
 Q:AW (Z m)
structure cn where
 aF:S:=[]
 aO:S:=[]
 aD:H:=0
 ao:H:=0
 F1:S:=[]
def U{m:H}(i:Input m)(s:cn):AW (B m)|Z9 .aw=>i.aw| Z9 .aF=>s.aF|Z9 .aO=>s.aO| Z9 .m5=>W i.aD|Z9 .kx=>W i.ao|Z9 .aD=>W s.aD| Z9 .ao=>W s.ao|Z9 .B0=>[]| Z9 .iS=>s.F1|Tg k=>i.Q k
def aG{m:H}(l:G)(i:Input m)(s:cn):=J l (U i s)
private abbrev a4:=@dw.a4
private abbrev Bt{m}(t:H)(p:G)(x:AW (B m))(q:G)(y:AW (B m)):=(Z6 (N m))^[t] (Z7 p x)=Z7 q y
lemma EM{m t p q}{x y u v:AW (B m)}(h:Bt t p x q y)(c:∀s:bb,x (Z9 s)=u (Z9 s)∧y (Z9 s)=v (Z9 s):=by intro s;cases s<;>constructor<;>rfl)(d:∀j,x (Tg j)=u (Tg j)∧y (Tg j)=v (Tg j):=by intro j;exact⟨rfl,rfl⟩):Bt t p u q v:=by have a:x=u:=funext fun| Z9 s=>(c s).1|Tg j=>(d j).1;have b:y=v:=funext fun| Z9 s=>(c s).2| Tg j=>(d j).2;rwa[<-a,<-b]
variable{m:H}(i:Input m)
lemma hY (a:S):(Z6 (N m))^[2*i.aw.Ao+2] (Y (aG .aA i {aO:=a}))=Y (aG .dC i {aF:=i.aw,aO:=a}):=by have h:=ck.eI (N m) (bY m) .aA .c4 .dC rfl rfl (U i {aO:=a}) i.aw [];rw[Sj]at h;exact EM h
lemma Ns (w:H)(a b:S):(Z6 (N m))^[w+1] (Y (aG .p0 i {aF:=a0 w++a,aO:=b}))=Y (aG .oq i {aF:=a,aO:=b,aD:=w}):=by have h:=et.yS (N m) (Bb:=bO .aF) (Bg:=bO .aD) (by simp) .p0 .oq rfl (U i {aO:=b}) w 0 a;rw[Si]at h;exact EM h
lemma Nr (w a:H)(b c:S):(Z6 (N m))^[a+1] (Y (aG .oq i {aF:=a0 a++b,aO:=c,aD:=w}))=Y (aG .nB i {aF:=b,aO:=c,aD:=w,ao:=a}):=by have h:=et.yS (N m) (Bb:=bO .aF) (Bg:=bO .ao) (by simp) .oq .nB rfl (U i {aO:=c,aD:=w}) a 0 b;rw[Si]at h;exact EM h
def rG (b c w a:H):=2*min w b+2+(if w=b then 2*min a c+2 else 0)
def i7 (c b w a:H):=decide (w=c∧a=b)
lemma Gm (w a:H)(z b:S):(Z6 (N m))^[rG i.aD i.ao w a] (Y (aG .nB i {aF:=z,aO:=b,aD:=w,ao:=a}))=Y (aG (.mz (i7 i.aD i.ao w a)) i {aF:=z,aO:=b,aD:=w,ao:=a}):=by
  let s:cn:={aF:=z,aO:=b,aD:=w,ao:=a};have c:=d3.g2 (N m) (ng m) .nB .tn qz rfl (fun _=>rfl) (U i s) w i.aD rfl rfl rfl;by_cases h:w=i.aD;·rw[show Zo w i.aD=.eq by simp[h],show qz .eq=.qO from rfl]at c;have f:=d3.g2 (N m) (yM m) .qO .kR wj rfl (fun _=>rfl) (U i s) a i.ao rfl rfl rfl;simpa[rG,h,i7,wj,Nat.compare_eq_eq,aG,s]using a4 c f
  · have d:qz (Zo w i.aD)=.mz Z1:=by cases e:Zo w i.aD<;>simp_all[qz]
    rw[d]at c;simpa[rG,h,i7,aG,s]using c
lemma F7 (c:Zb)(w a:H)(z b:S):(Z6 (N m))^[a+1] (Y (aG (.mz c) i {aF:=z,aO:=b,aD:=w,ao:=a}))=Y (aG (.nK c) i {aF:=z,aO:=b,aD:=w}):=by have h:=a9.da (N m) (bO .ao) (.mz c) (.nK c) rfl (U i {aF:=z,aO:=b,aD:=w,ao:=a});change Bt ((W a).Ao+1) _ _ _ _ at h;rw[show (W a).Ao=a by simp[W]]at h;exact EM h
lemma Mt (b:Zb)(d:Bq)(a c:S):(Z6 (N m))^[d.Ao+1+(V d).Ao] (Y (aG (.nK b) i {aF:=V d++a,aO:=c,aD:=d.Ao}))=Y (aG (oQ b) i {aF:=a,aO:=c,F1:=et.aU b (V d) []}):=by exact EM (et.Mv (N m) (wX m) b (.nK b) (.uN b) (oQ b) rfl rfl (U i {aO:=c}) d a [])
def tx (b c w a d:H):=1+(w+1)+(a+1)+rG b c w a+(a+1)+(w+1+d)
lemma wC{w:H}(a:H)(p:a3 w)(b c:S):(Z6 (N m))^[tx i.aD i.ao w a (V (aB p)).Ao] (Y (aG .dC i {aF:=fa a p++b,aO:=c}))=Y (aG (oQ (i7 i.aD i.ao w a)) i {aF:=b,aO:=c,F1:=et.aU (i7 i.aD i.ao w a) (V (aB p)) []}):=by
 let d:=aB p;have e:d.Ao=w:=by simp[d,aB]
 have k:(Z6 (N m))^[1] (Y (aG .dC i {aF:=fa a p++b,aO:=c}))=Y (aG .p0 i {aF:=a0 w++(a0 a++(V d++b)),aO:=c}):=by
  have j:(a0 w).head?.isSome=Zd:=by cases w<;>simp[a0,W,Sg]
  simp[R,aG,J,O,N,Sd,E,U,j,fa,Sh,d]
 have g:=Ns i w (a0 a++(V d++b)) c;have l:=Nr i w a (V d++b) c;have h:=Gm i w a (V d++b) c;have n:=F7 i (i7 i.aD i.ao w a) w a (V d++b) c;have f:=Mt i (i7 i.aD i.ao w a) d b c;rw[e]at f;exact a4 (a4 (a4 (a4 (a4 k g) l) h) n) f
lemma Fu{w:H}(a:H)(p:a3 w):tx i.aD i.ao w a (V (aB p)).Ao<=5*(fa a p).Ao:=by unfold fa tx rG;simp only[Su,bJ.k5];split<;>omega
abbrev ir:=Σw:H,H×a3 w
def pL (c:ir):=V (aB c.2.2)
def vA (c:ir):=fa c.2.1 c.2.2
def ef (a:List ir):=a.ah vA
def lJ (w a:H)(c:ir):=i7 w a c.1 c.2.1
def AU (w a:H)(b:List ir):=(b.find? (lJ w a)).M pL
def cQ (b a:H):Za ir->H|[]=>1|c::cs=>tx b a c.1 c.2.1 (pL c).Ao+if i7 b a c.1 c.2.1 then (pL c).Ao+1+((ef cs).Ao+1)else cQ b a cs
def ip:Zi (S)->G|some _=>.Dn|none=>.x4
lemma Im (c a b:S):(Z6 (N m))^[c.Ao+1+(a.Ao+1)] (Y (aG .rl i {aF:=a,aO:=b,F1:=c.A1}))=Y (aG .Dn i {aO:=c++b}):=by let t:cn:={aF:=a,aO:=c++b};have d:=et.ks (N m) (Bb:=bO .iS) (Bg:=bO .aO) (by simp) .rl .f0 rfl (U i {aF:=a,aO:=b}) c.A1 b;rw[SL,SN]at d;have e:=a9.da (N m) (bO .aF) .f0 .Dn rfl (U i t);exact a4 (EM (v:=U i t) d) (EM e)
lemma kH (d:Za ir)(b:S):(Z6 (N m))^[cQ i.aD i.ao d] (Y (aG .dC i {aF:=ef d,aO:=b}))=Y (aG (ip (AU i.aD i.ao d)) i {aO:=(AU i.aD i.ao d).AR []++b}):=by induction d with|nil=>simp[cQ,ef,AU,ip,aG,R,J,O,N,Sd,E,U]|cons c d ih=>rcases c with⟨w,a,p⟩;have h:=wC i a p (ef d) b;cases e:i7 i.aD i.ao w a with|false=>simp only[e,oQ,et.aU,SC,Zk]at h;simpa[cQ,AU,List.find?_cons,lJ,ef,vA,pL,e]using a4 h ih| true=>simp only[e,oQ,et.aU,Zp,Sj]at h;have f:=Im i (V (aB p)) (ef d) b;simpa[cQ,AU,List.find?_cons,lJ,ef,vA,pL,e,ip]using a4 h f
lemma yy (b:List ir):cQ i.aD i.ao b<=6*(ef b).Ao+2:=by induction b with|nil=>simp[cQ,ef]|cons c b ih=>
  rcases c with⟨w,a,p⟩;have e:=Fu i a p;have d:(V (aB p)).Ao<=(fa a p).Ao:=by simp[fa];omega
  change _<=6*(fa a p++ef b).Ao+2;rw[Su];simp only[cQ,pL];split<;>omega
def xX (c b:H)(a:List ir):=2*(ef a).Ao+2+cQ c b a
lemma Lf (b:Za ir)(c:i.aw=ef b)(a:S):(R (aC m).af)^[xX i.aD i.ao b] (Y (aG .aA i {aO:=a}))=Y (aG (ip (AU i.aD i.ao b)) i {aO:=(AU i.aD i.ao b).AR []++a}):=by have h:=hY i a;rw[c]at h;exact a4 h (kH i b a)
def Lg (b:Za ir)(c:i.aw=ef b)(a:S):Sa (aC m).af (aG .aA i {aO:=a}) (Y (aG (ip (AU i.aD i.ao b)) i {aO:=(AU i.aD i.ao b).AR []++a})) (8*i.aw.Ao+4)where
 steps:=xX i.aD i.ao b
 evals_in_steps:=Lf i b c a
 steps_le_m:=by rw[c,xX];have h:=yy i b;omega
def m9 (r:Σw:H,Za (a3 w)):Za ir:=St fun a:Z r.2.Ao=>⟨r.1,a.1,r.2[a.1]⟩
def a5 (a:bP.c2):=a.ah m9
lemma Oc (r:Σw:H,Za (a3 w)):ef (m9 r)=b0.kC r:=by simp only[ef,m9,List.flatMap_def,Uk,SI,vA,b0.kC]
lemma Pt (a:bP.c2):ef (a5 a)=b0.cC a:=by induction a with|nil=>rfl|cons r rs ih=>change ef (m9 r++a5 rs)=b0.kC r++b0.cC rs;rw[ef,TY];change ef (m9 r)++ef (a5 rs)=_;rw[Oc,ih]
lemma NP{w a:H}(e:bP.c2)(p:a3 w)(b:bP.dh? a w e=Y p):AU w a (a5 e)=Y (V (aB p)):=by induction e with|nil=>simp[bP.dh?]at b| cons Br cB ih=>
    rcases Br with⟨d,ps⟩;change ((m9 ⟨d,ps⟩++a5 cB).find? (lJ w a)).M _=_;rw[List.find?_append];by_cases h:d=w
    · subst d;simp only[bP.dh?]at b;obtain⟨ha,rfl⟩:=List.getElem?_eq_some_iff.mp b;have f:(m9 ⟨w,ps⟩).find? (lJ w a)=Y ⟨w,a,ps[a]⟩:=by apply List.find?_ofFn_eq_some.mpr;refine⟨by simp[lJ,i7],⟨⟨a,ha⟩,rfl,?_⟩⟩;intro j hj;simp[lJ,i7,Nat.ne_of_lt hj]
      rw[f];rfl
    · have g:(m9 ⟨d,ps⟩).find? (lJ w a)=Zs:=by apply List.find?_eq_none.mpr;intro c hc;obtain⟨j,rfl⟩:=List.mem_ofFn.mp hc;simp[lJ,i7,h]
      rw[g];exact ih (by simpa[bP.dh?,h]using b)
def pX{m:H}(c a:H)(d:bP.c2)(b:AW (Z m)):Input m:=⟨b0.cC d,c,a,b⟩
def Du{m w a:H}(b:bP.c2)(p:a3 w)(h:bP.dh? a w b=Y p)(e:AW (Z m))(d:S):Sa (aC m).af (aG .aA (pX w a b e) {aO:=d}) (Y (aG .Dn (pX w a b e) {aO:=V (aB p)++d})) (8*(b0.cC b).Ao+4):=by let c:=pX w a b e;have z:=Lg c (a5 b) (Pt b).symm d;have f:AU c.aD c.ao (a5 b)=Y (V (aB p)):=NP b p h;rw[f]at z;exact z
def z1{m w a:H}{K L:Type}[Z0 K](f:B m≃K)(M:L->ay K L)(d:G->L)(h:∀pc,pc≠.Dn->M (d pc)=bW.bd f d (N m pc))(e:bP.c2)(p:a3 w)(i:bP.dh? a w e=Y p)(g:AW (Z m))(b:S):let c:=pX w a e g
  Sa (O M) (J (d .aA) ((U c {aO:=b})∘f.symm)) (Z7 (d .Dn) ((U c {aO:=V (aB p)++b})∘f.symm)) (8*(b0.cC e).Ao+4):=bW.eY f d (N m) M .Dn rfl h _ _ rfl (Du e p i g b)
end f9
open ch (bS)
namespace oL
open a7 (aQ ay)
open bf (J)
open bJ (a0)
open f8 (aq)
open ch (jH)
open b3 (R)
inductive bb where|An|cU|Bv|g4|AU|cV|aO deriving Z0
instance:Zc bb where
 elems:={.An,.cU,.Bv,.g4,.AU,.cV,.aO}
 complete x:=by cases x<;>simp
abbrev B (m:H):=bb⊕Z m
inductive G where|cX|ec|cW|a6|jY|clear|dO|I deriving Z0
instance:Zc G where
 elems:={.cX,.ec,.cW,.a6,.jY,.clear,.dO,.I}
 complete x:=by cases x<;>simp
private def yj:Z 4↪bb:=⟨![.g4,.cU,.cV,.AU],by decide⟩
def gS (m:H):f8.bU (B m):=yj.trans SR
def ax{b:Type}(m:H)(a:G->b):G->ay (B m) b|.cX=>ck.c6 (Z9 .An) (E (a .ec)) fun s=>.push (Z9 .Bv) (fun _=>s) (E (a .cX))| .ec=>.pop (Z9 .Bv) Z5 (.branch id (.push (Z9 .An) Z3 (.push (Z9 .aO) Z3 (E (a .cW)))) (E (a .I)))| .cW=>.peek (Z9 .Bv) (fun _ s=>decide (s=Y aL)) (.branch id (.pop (Z9 .Bv) (fun _ _=>false) (.push (Z9 .An) Z4 (.push (Z9 .g4) Z4 (E (a .cW))))) (E (a .a6)))| .a6=>bJ.lr (gS m) (a .a6) (a .jY)| .jY=>bJ.de (gS m) (a .jY) (a .clear)|.clear=>a9.bR (Z9 .g4) (a .clear) (a .dO)|.dO=>cy.bB (Z9 .AU) (Z9 .aO) (a .dO) (a .ec)|.I=>Zl
def cI{m:H}{a:Type}(M:a->ay (B m) a)(b:G->a):=∀l,l≠.I->M (b l)=ax m b l
def U{m:H}(An d b:S)(x y:H)(a:S)(c:AW (Z m)):AW (B m)| Z9 .An=>An| Z9 .cU=>d|Z9 .Bv=>b| Z9 .g4=>W x| Z9 .AU=>W y| Z9 .cV=>[]| Z9 .aO=>a|Tg i=>c i
def aW{m Λ}(d:Λ)(An e b:S)(x y:H)(a:S)(c:AW (Z m)):=J d (U An e b x y a c)
section Bank
variable{m:H}(An cU Bv:S)(x y:H)(B7:S)(Q:AW (Z m))
@[simp]private lemma QS:U An cU Bv x y B7 Q (Z9 .An)=An:=rfl
@[simp]private lemma xm:U An cU Bv x y B7 Q (Z9 .Bv)=Bv:=rfl
@[simp]private lemma IG:U An cU Bv x y B7 Q (Z9 .g4)=W x:=rfl
@[simp]private lemma QP:U An cU Bv x y B7 Q (Z9 .AU)=W y:=rfl
@[simp]private lemma A8:U An cU Bv x y B7 Q (Z9 .aO)=B7:=rfl
@[simp]private lemma RM (w:S):Sb (U An cU Bv x y B7 Q) (Z9 .An) w=U w cU Bv x y B7 Q:=by funext k;rcases k with s|i;cases s<;>rfl;rfl
@[simp]private lemma yF (w:S):Sb (U An cU Bv x y B7 Q) (Z9 .Bv) w=U An cU w x y B7 Q:=by funext k;rcases k with s|i;cases s<;>rfl;rfl
@[simp]private lemma u0 (w:S):Sb (U An cU Bv x y B7 Q) (Z9 .aO) w=U An cU Bv x y w Q:=by funext k;rcases k with s|i;cases s<;>rfl;rfl
@[simp]private lemma Dg (z:H):Sb (U An cU Bv x y B7 Q) (Z9 .g4) (W z)=U An cU Bv z y B7 Q:=by funext k;rcases k with s|i;cases s<;>rfl;rfl
@[simp]private lemma OH (z:H):Sb (U An cU Bv x y B7 Q) (Z9 .AU) (W z)=U An cU Bv x z B7 Q:=by funext k;rcases k with s|i;cases s<;>rfl;rfl
private lemma uQ:aq (gS m) (U An [] Bv 0 0 B7 Q) (W x) cU [] (W y)=U An cU Bv x y B7 Q:=by funext k;rcases k with s|i;cases s<;>rfl;rfl
end Bank
private lemma a4{X:Type*}{f:X->X}{x y z:X}{i j:H}(a:f^[i] x=y)(b:f^[j] y=z):f^[i+j] x=z:=by rw[Sk,Sf,a,b]
def c0 (a:Bq):=a.ah fun x=>.comma::W x
private lemma sh (a:Bq):(V a).A1=c0 a.A1:=by induction a with|nil=>rfl|cons x a ih=>simp[ih,c0,a0,W]
private lemma ot (a:H)(b:S):W a++aL::b=W (a+1)++b:=by unfold W;rw[SE,Sh];rfl
variable{m:H}{Λ:Type}(M:Λ->ay (B m) Λ)(F:G->Λ)(P:cI M F)(Q:AW (Z m))
include P in private lemma rk (An d a c:S):(Z6 M)^[An.Ao+1] (Y (aW (F .cX) An d a 0 0 c Q))=Y (aW (F .ec) [] d (An.A1++a) 0 0 c Q):=by induction An generalizing a with|nil=>simp[aW,R,J,O,P .cX (by decide),ax,ck.c6,Sd,E]|cons z zs ih=>
  have h:Z6 M (Y (aW (F .cX) (z::zs) d a 0 0 c Q))=Y (aW (F .cX) zs d (z::a) 0 0 c Q):=by cases z with|bit b=>cases b<;>simp[aW,R,J,O,P .cX (by decide),ax,ck.c6,Sd,E]|_=>simp[aW,R,J,O,P .cX (by decide),ax,ck.c6,Sd,E]
  rw[Sl,Se,h,ih];simp
include P in private lemma qP (x:H)(c:Bq)(a:H)(An d b:S):(Z6 M)^[x+1] (Y (aW (F .cW) An d (W x++c0 c) a 0 b Q))=Y (aW (F .a6) (W x++An) d (c0 c) (a+x) 0 b Q):=by induction x generalizing a An with|zero=>cases c<;>simp[aW,R,J,O,P .cW (by decide),ax,Sd,E,W,c0]|succ x ih=>
  have h:Z6 M (Y (aW (F .cW) An d (W (x+1)++c0 c) a 0 b Q))=Y (aW (F .cW) (aL::An) d (W x++c0 c) (a+1) 0 b Q):=by simp[aW,R,J,O,P .cW (by decide),ax,Sd,E,W,Sg];exact Dg (aL::An) d (W x++c0 c) a 0 b Q (a+1)
  rw[Se,h,ih,ot,show a+1+x=a+(x+1)by omega]
def jj (a:Bq)(x:H):=2*((V (a.take x)).Ao+bS a x)+2
include P in private lemma yl (a:Bq)(x:H)(d:x<a.Ao)(An c b:S):(Z6 M)^[jj a x] (Y (aW (F .a6) An (V a) c x 0 b Q))=Y (aW (F .clear) An (V a) c x (bS a x) b Q):=by
 have h:=bJ.sg M (gS m) (F .a6) (F .jY) (F .clear) (P .a6 (by decide)) (P .jY (by decide)) (U An [] c 0 0 b Q) a x d 0;have e:bS a x=a[x]:=by simp[bS,d]
 rw[uQ,uQ,Si]at h;simpa only[aW,jj,e,f8.J,J]using h
include P in private lemma mB (An c b a:S)(x y:H):(Z6 M)^[x+1] (Y (aW (F .clear) An c b x y a Q))=Y (aW (F .dO) An c b 0 y a Q):=by have h:=a9.da M (Z9 .g4) (F .clear) (F .dO) (P .clear (by decide)) (U An c b x y a Q);simp only[IG,W,Sn]at h;rw[show ([]:S)=W 0 from rfl,Dg]at h;simpa only[aW,J,a9.aG]using h
include P in private lemma y6 (An c b a:S)(y:H):(Z6 M)^[y+1] (Y (aW (F .dO) An c b 0 y a Q))=Y (aW (F .ec) An c b 0 0 (W y++a) Q):=by induction y generalizing a with|zero=>simp[aW,R,J,O,P .dO (by decide),ax,cy.bB,a7.de,Sd,E,W]|succ y ih=>
  have h:Z6 M (Y (aW (F .dO) An c b 0 (y+1) a Q))=Y (aW (F .dO) An c b 0 y (aL::a) Q):=by simp[aW,R,J,O,P .dO (by decide),ax,cy.bB,a7.de,Sd,E,W,Sg];change Sb (Sb (U An c b 0 (y+1) a Q) (Z9 .AU) (W y)) (Z9 .aO) (aL::a)=_;rw[OH,u0]
  rw[Se,h,ih,ot]
def gy (a:Bq)(x:H):=((1+(x+1))+jj a x)+(x+1)+(bS a x+1)
def fj (a b:Bq):=(a.M (gy b)).H0+1
include P in private lemma rh (c b:Bq)(f:∀x∈c,x<b.Ao)(An a:S):(Z6 M)^[fj c b] (Y (aW (F .ec) An (V b) (c0 c) 0 0 a Q))=Y (aW (F .I) (V c.A1++An) (V b) [] 0 0 (V (jH c.A1 b)++a) Q):=by induction c generalizing An a with|nil=>simp[fj,c0,jH,aW,R,J,O,P .ec (by decide),ax,Sd,E]|cons x c ih=>
  have l:=f x (by simp);have k:∀x∈c,x<b.Ao:=fun x h=>f x (by simp[h]);have j:(Z6 M)^[1] (Y (aW (F .ec) An (V b) (c0 (x::c)) 0 0 a Q))=Y (aW (F .cW) (Ze::An) (V b) (W x++c0 c) 0 0 (Ze::a) Q):=by simp[aW,c0,R,J,O,P .ec (by decide),ax,Sd,E]
  have d:=qP M F P Q x c 0 (Ze::An) (V b) (Ze::a);simp only[Si]at d;have i:=yl M F P Q b x l (W x++Ze::An) (c0 c) (Ze::a);have e:=mB M F P Q (W x++Ze::An) (V b) (c0 c) (Ze::a) x (bS b x);have m:=y6 M F P Q (W x++Ze::An) (V b) (c0 c) (Ze::a) (bS b x);have g:=ih k (W x++Ze::An) (W (bS b x)++Ze::a);have h:=a4 (a4 (a4 (a4 (a4 j d) i) e) m) g;simpa[fj,gy,a0,jH,Sh,SH]using h
def bt (a b:Bq):=(V a).Ao+1+fj a.A1 b
include P in lemma Gq (b c:Bq)(d:∀x∈b,x<c.Ao)(a:S):(Z6 M)^[bt b c] (Y (aW (F .cX) (V b) (V c) [] 0 0 a Q))=Y (aW (F .I) (V b) (V c) [] 0 0 (V (jH b c)++a) Q):=by have h₁:=rk M F P Q (V b) (V c) [] a;rw[Sj,sh]at h₁;have h₂:=rh M F P Q b.A1 c (fun x h=>d x (List.mem_reverse.mp h)) [] a;simp only[SN,Sj]at h₂;exact a4 h₁ h₂
lemma Nl (a:Bq)(x:H)(b:x<a.Ao):jj a x<=2*(V a).Ao:=by
 have split:a.take x++a[x]::a.drop (x+1)=a:=by rw[<-Tb b,TK]
 have h:=congrArg (fun l=>(V l).Ao) split;simp only[bJ.oa,bJ.jk,Su,bJ.k5]at h;simp only[jj,bS,List.getElem?_eq_getElem b,Tx];omega
private lemma sx (n:H)(b a:Bq)(f:a.Ao=n)(g:∀y∈a,y<n)(d:∀x∈b,x<n):fj b a≤b.Ao*(2*(V a).Ao+3*n+4)+1:=by induction b with|nil=>simp[fj]|cons x b ih=>
  have h:=d x (by simp);have c:x<a.Ao:=f▸h;have j:bS a x<n:=by simpa[bS,c]using g a[x] (List.getElem_mem ..)
  have i:=Nl a x c;have e:=ih (fun z hz=>d z (by simp[hz]));simp only[fj,SG,Tr,Sl,Us,Vp]at e⊢;unfold gy at e⊢;omega
lemma PK{n:H}(a b:Be n):bt (aB a) (aB b)<=2*n^3+4*n^2+4*n+2:=by
 have c (τ:Be n):∀x∈aB τ,x<n:=by intro x hx;rw[aB,Va]at hx;obtain⟨i,rfl⟩:=hx;exact (τ i).2
 have h:=sx n (aB a).A1 (aB b) (by simp[aB]) (c b) (fun x hx=>c a x (List.mem_reverse.mp hx));rw[SL,show (aB a).Ao=n by simp[aB]]at h;have d:=b0.eC a;have e:=b0.eC b;unfold bt;calc _<=n^2+1+(n*(2*n^2+3*n+4)+1):=by nlinarith
  _=_:=by ring
abbrev aC (m:H):FinTM2:=Z8 (ax m id) (Z9 .An) (Z9 .aO) .cX
def yb{n:H}(b c:Be n)(a:S)(d:AW (Z m)):Sa (aC m).af (aW G.cX (V (aB b)) (V (aB c)) [] 0 0 a d) (Y (aW G.I (V (aB b)) (V (aB c)) [] 0 0 (V (aB (b.trans c))++a) d)) (2*n^3+4*n^2+4*n+2)where
 steps:=bt (aB b) (aB c)
 evals_in_steps:=by change (Z6 (ax m id))^[bt (aB b) (aB c)] (Y (aW G.cX (V (aB b)) (V (aB c)) [] 0 0 a d))=_;have h:=Gq (ax m id) id (fun _ _=>rfl) d (aB b) (aB c) (by intro x hx;rw[aB,Va]at hx;obtain⟨i,rfl⟩:=hx;simp only[aB,TI];exact (b i).2) a;rw[ch.Gp]at h;exact h
 steps_le_m:=PK b c
end oL
namespace fR
open a7 (aQ ay)
abbrev B (m:H):=Zi (Zi (Zi (Zi (Z m))))
abbrev count{m:H}:B m:=Zs
abbrev eG{m:H}:B m:=Y Zs
abbrev fx{m:H}:B m:=Y (Y Zs)
abbrev aO{m:H}:B m:=Y (Y (Y Zs))
inductive G where|nx|ez (RA:Zb)|cd|bA|I deriving Z0,Zc
def fX{m:H}{b:Type}(a:G->b):G->ay (B m) b|.nx=>.push aO Z3 (E (a (.ez false)))|.ez c9=>.pop count Z5 (.branch id (.pop count Z5 (.branch id (.push eG Z4 (E (a (.ez true)))) (ZG fx (fun _=>Zw Zd) (E (a .cd))))) (if c9 then .push fx Z2 (E (a .cd))else E (a .bA)))|.cd=>a7.de count eG (a .cd) (a (.ez Z1)) Z1| .bA=>.peek fx Z5 (.branch id (ZH fx (fun _ s=>decide (s=Y (Zw Zd))) (ZG aO Zw (E (a .bA)))) (E (a .I)))|.I=>Zl
private def a5{m:H}(c q b a:S)(d:AW (Z m)):AW (B m)|none=>c|some Zs=>q|some (some Zs)=>b|some (some (some Zs))=>a|some (some (some (some i)))=>d i
section ox
variable{m:H}(c q bs B7 xs:S)(aV:AW (Z m))
@[simp]private lemma QF:a5 c q bs B7 aV count=c:=rfl
@[simp]private lemma QH:a5 c q bs B7 aV eG=q:=rfl
@[simp]private lemma QE:a5 c q bs B7 aV fx=bs:=rfl
@[simp]private lemma QG:a5 c q bs B7 aV aO=B7:=rfl
@[simp]private lemma RD:Sb (a5 c q bs B7 aV) count xs=a5 xs q bs B7 aV:=by funext k;rcases k with _|(_|(_|(_|i)))<;>rfl
@[simp]private lemma RF:Sb (a5 c q bs B7 aV) eG xs=a5 c xs bs B7 aV:=by funext k;rcases k with _|(_|(_|(_|i)))<;>rfl
@[simp]private lemma RB:Sb (a5 c q bs B7 aV) fx xs=a5 c q xs B7 aV:=by funext k;rcases k with _|(_|(_|(_|i)))<;>rfl
@[simp]private lemma RE:Sb (a5 c q bs B7 aV) aO xs=a5 c q bs xs aV:=by funext k;rcases k with _|(_|(_|(_|i)))<;>rfl
end ox
abbrev Cfg (m:H)(a:Type):=Uf (fun _:B m=>aQ) a Zb
def aG{m:H}{b:Type}(d:G->b)(p:G)(c q:H)(f:Za Zb)(a:S)(e:AW (Z m)):Cfg m b:=⟨Y (d p),false,a5 (W c) (W q) (f.M .bit) a e⟩
abbrev R{m:H}{a:Type}(M:a->ay (B m) a)(x:Zi (Cfg m a)):=x.bind (O M)
def cI{m:H}{a:Type}(M:a->ay (B m) a)(b:G->a):Prop:=∀p,p≠.I->M (b p)=fX b p
section Caller
variable{m:H}{Λ:Type}(M:Λ->ay (B m) Λ)(F:G->Λ)(P:cI M F)(aV:AW (Z m))
include P in lemma Mm (b:Zb)(c q:H)(d:Za Zb)(a:S):R M (Y (aG F (.ez b) (c+2) q d a aV))=Y (aG F (.ez Zd) c (q+1) d a aV):=by simp[R,O,aG,P _ (by simp:G.ez b≠.I),fX,Sd,E,W,Sg]
include P in lemma Ic (a c:Zb)(h:a=Zd∨c=Zd)(q:H)(d:Za Zb)(b:S):R M (Y (aG F (.ez c) a.Ap q d b aV))=Y (aG F .cd 0 q (a::d) b aV):=by have e (x:Zb):=P (.ez x) (by simp);cases a<;>cases c<;>simp_all[R,O,aG,fX,Sd,E,W,Sg]
include P in lemma I2 (q Bp:H)(a c:Zb)(h:q≠0∨a=Zd∨c=Zd)(d:Za Zb)(b:S):(R M)^[q+1] (Y (aG F (.ez c) (2*q+a.Ap) Bp d b aV))=Y (aG F .cd 0 (Bp+q) (a::d) b aV):=by induction q generalizing Bp c with|zero=>simpa using Ic M F P aV a c (by simpa using h) Bp d b|succ q ih=>rw[Se,show 2*(q+1)+a.Ap=(2*q+a.Ap)+2 by omega,Mm M F P aV,ih _ Zd (Vt (Vt rfl)),show Bp+1+q=Bp+(q+1)by omega]
include P in lemma LB (q c:H)(d:Za Zb)(a:S):(R M)^[q+1] (Y (aG F .cd c q d a aV))=Y (aG F (.ez Z1) (c+q) 0 d a aV):=by
 have b (x y:H):R M (Y (aG F .cd x (y+1) d a aV))=Y (aG F .cd (x+1) y d a aV):=by simp[R,O,aG,P _ (by decide:G.cd≠.I),fX,a7.de,Sd,E,W,Sg]
 induction q generalizing c with|zero=>simp[R,O,aG,P _ (by decide:G.cd≠.I),fX,a7.de,Sd,E,W]|succ q ih=>rw[Se,b,ih,show c+1+q=c+(q+1)by omega]
include P in private lemma nG (q:H)(b:Zb)(h:q≠0∨b=Zd)(c:Za Zb)(a:S):(R M)^[2*q+2] (Y (aG F (.ez false) (2*q+b.Ap) 0 c a aV))=Y (aG F (.ez Z1) q 0 (b::c) a aV):=by rw[show 2*q+2=(q+1)+(q+1)by omega,Sf,I2 M F P aV q 0 b Z1 (h.imp_right We),Si,LB M F P aV,Si]
end Caller
def m0:PosNum->H|.one=>2|.bit0 p|.bit1 p=>m0 p+(2*(p:H)+2)
def pH:Num->H|.zero=>0|.pos p=>m0 p
def a0 (n:H):List Γ':=(encodeNat n).M .bit++[.comma]
def c5 (n:H):=1+pH (n:Num)+1+((encodeNat n).Ao+1)
private abbrev a4:=@oL.a4
section Caller
variable{m:H}{Λ:Type}(M:Λ->ay (B m) Λ)(F:G->Λ)(P:cI M F)(aV:AW (Z m))
include P in lemma Gd (p:PosNum)(b:Za Zb)(a:S):(R M)^[m0 p] (Y (aG F (.ez Z1) (p:H) 0 b a aV))=Y (aG F (.ez false) 0 0 ((encodePosNum p).A1++b) a aV):=by induction p generalizing b with|one=>exact nG M F P aV 0 Zd (Vt rfl) b a|bit0 p ih=>have c:(p:H)≠0:=(PosNum.to_nat_pos p).ne';rw[m0,Sf,UN,show (p:H)+p=2*(p:H)+false.Ap by simp[two_mul],nG M F P aV _ Z1 (We c),ih];simp[ZB,Sh]|bit1 p ih=>rw[m0,Sf,UO,show ((p:H)+p)+1=2*(p:H)+true.Ap by simp[two_mul],nG M F P aV _ Zd (Vt rfl),ih];simp[ZB,Sh]
include P in lemma Gc (n:H)(a:S):(R M)^[pH (n:Num)] (Y (aG F (.ez Z1) n 0 [] a aV))=Y (aG F (.ez false) 0 0 (encodeNat n).A1 a aV):=by
 have b (x:Num):(R M)^[pH x] (Y (aG F (.ez Z1) (x:H) 0 [] a aV))=Y (aG F (.ez false) 0 0 (encodeNum x).A1 a aV):=by cases x with|zero=>rfl|pos p=>simpa only[pH,Num.cast_pos,encodeNum,Sj]using Gd M F P aV p [] a
 simpa only[Zv,Vc]using b (n:Num)
include P in lemma Hy (c:Za Zb)(a:S):(R M)^[c.Ao+1] (Y (aG F .bA 0 0 c a aV))=Y (aG F .I 0 0 [] (c.A1.M .bit++a) aV):=by
 have d (b:Zb)(tail:Za Zb)(xs:S):R M (Y (aG F .bA 0 0 (b::tail) xs aV))=Y (aG F .bA 0 0 tail (Zw b::xs) aV):=by cases b<;>simp[R,aG,O,P _ (by decide:G.bA≠.I),fX,Sd,E]
 induction c generalizing a with|nil=>simp[R,aG,O,P _ (by decide:G.bA≠.I),fX,Sd,E]|cons b c ih=>rw[Sl,Se,d,ih];simp[Sh]
include P in lemma wz (n:H)(d:S):(R M)^[c5 n] (Y (aG F .nx n 0 [] d aV))=Y (aG F .I 0 0 [] (a0 n++d) aV):=by
 have g:(R M)^[1] (Y (aG F .nx n 0 [] d aV))=Y (aG F (.ez Z1) n 0 [] (Ze::d) aV):=by simp[R,aG,O,P _ (by decide:G.nx≠.I),fX,Sd,E]
 have e:(R M)^[1] (Y (aG F (.ez false) 0 0 (encodeNat n).A1 (.comma::d) aV))=Y (aG F .bA 0 0 (encodeNat n).A1 (.comma::d) aV):=by simp[R,aG,O,P _ (by decide:G.ez false≠.I),fX,Sd,E,W]
 have a:=a4 (f:=R M) (i:=1) g (Gc M F P aV n (Ze::d));have b:=a4 (j:=1) a e;have c:=a4 b (Hy M F P aV (encodeNat n).A1 (.comma::d));simpa only[c5,a0,SL,SN,Sh,SV]using c
end Caller
lemma MG (p:PosNum):m0 p<=2*(p:H)+2*(encodePosNum p).Ao:=by induction p with|one=>decide|bit0 p ih=>simp only[m0,UN,ZB,Sl];omega|bit1 p ih=>simp only[m0,UO,ZB,Sl];omega
lemma h8 (n:H):c5 n<=2*n+3*(encodeNat n).Ao+3:=by
 have a (x:Num):pH x<=2*(x:H)+2*(encodeNum x).Ao:=by cases x with|zero=>decide|pos p=>exact MG p
 have h:pH (n:Num)<=2*n+2*(encodeNat n).Ao:=by simpa only[Zv,Vc]using a (n:Num)
 unfold c5;omega
end fR
namespace zo
open ch hF OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
lemma MF (p:PosNum):(encodePosNum p).Ao<=(p:H):=by induction p with|one=>decide|bit0 p ih=>have:=PosNum.to_nat_pos p;simp only[ZB,Sl,UN];omega|bit1 p ih=>simp only[ZB,Sl,UO];omega
lemma Ez (n:H):(encodeNat n).Ao<=n:=by
 have h (x:Num):(encodeNum x).Ao<=(x:H):=by cases x with|zero=>decide|pos p=>exact MF p
 exact (h (n:Num)).trans_eq (Vc n)
end zo
namespace oI
open a7 (aQ ay)
open bf (J)
open bJ (a0)
open b3 (R)
abbrev B (m:H):=fR.B (m+2)
abbrev Bb{m:H}:B m:=Y (Y (Y (Y 0)))
abbrev Bv{m:H}:B m:=Y (Y (Y (Y 1)))
abbrev count{m:H}:B m:=fR.count
abbrev aO{m:H}:B m:=fR.aO
inductive G where|cX|ec|cW|aB (l:fR.G)|I deriving Z0,Zc
def q9:fR.G->G|.I=>.ec|l=>.aB l
def ax{b:Type}(m:H)(a:G->b):G->ay (B m) b| .cX=>ck.c6 Bb (E (a .ec)) fun s=>ZG Bv (fun _=>s) (E (a .cX))|.ec=>.pop Bv Z5 (.branch id (.push Bb Z3 (E (a .cW))) (E (a .I)))|.cW=>ZR Bv (fun _ s=>decide (s=Y aL)) (Zr id (ZH Bv (fun _ _=>Z1) (.push Bb Z4 (.push count Z4 (E (a .cW))))) (E (a (.aB .nx))))| .aB l=>fR.fX (fun s=>a (q9 s)) l|.I=>Zl
def cI{m:H}{a:Type}(M:a->ay (B m) a)(b:G->a):=∀l,l≠.I->M (b l)=ax m b l
def aU{m:H}(An b:S)(a:Z (m+2)->S)(i:Z (m+2)):=if i=0 then An else if i=1 then b else a i
def U{m:H}(c:H)(An d b:S)(a:Z (m+2)->S):AW (B m)|none=>W c|some Zs|some (some Zs)=>[]|some (some (some Zs))=>b|some (some (some (some i)))=>aU An d a i
def aW{m Λ}(d:Λ)(c:H)(An e b:S)(a:Z (m+2)->S):=J d (U c An e b a)
section Bank
variable{m:H}(c:H)(An dg B7:S)(T:Z (m+2)->S)
@[simp]private lemma A9:U c An dg B7 T Bb=An:=by simp[U,aU]
@[simp]private lemma xm:U c An dg B7 T Bv=dg:=by simp[U,aU]
@[simp]private lemma QJ:U c An dg B7 T count=W c:=rfl
@[simp]private lemma Dk (w:S):Sb (U c An dg B7 T) Bb w=U c w dg B7 T:=by
 funext i;rcases i with _|(_|(_|(_|i)))<;>try rfl
 by_cases h:i=0;·subst i;simp[U,aU,Bb]
 ·simp[U,aU,Bb,h]
@[simp]private lemma yF (w:S):Sb (U c An dg B7 T) Bv w=U c An w B7 T:=by
 funext i;rcases i with _|(_|(_|(_|i)))<;>try rfl
 by_cases h:i=1;·subst i;simp[U,aU,Bv]
 ·simp[U,aU,Bv,h]
@[simp]private lemma OF (d:H):Sb (U c An dg B7 T) count (W d)=U d An dg B7 T:=by funext i;rcases i with _|(_|(_|(_|i)))<;>rfl
@[simp]private lemma MU:Sb (U c An dg B7 T) count (aL::W c)=U (c+1) An dg B7 T:=by exact OF c An dg B7 T (c+1)
end Bank
private abbrev a4:=@oL.a4
def c0 (a:Bq):=a.ah fun x=>.comma::W x
private lemma sh (a:Bq):(V a).A1=c0 a.A1:=by induction a with|nil=>rfl|cons x a ih=>simp[ih,c0,a0,W]
private lemma ot (a:H)(b:S):W a++aL::b=W (a+1)++b:=by unfold W;rw[SE,Sh];rfl
variable{m:H}{Λ:Type}(M:Λ->ay (B m) Λ)(F:G->Λ)(P:cI M F)(T:Z (m+2)->S)
include P in private lemma yx (x:H)(An b a:S):(Z6 M)^[fR.c5 x] (Y (aW (F (.aB .nx)) x An b a T))=Y (aW (F .ec) 0 An b (fR.a0 x++a) T):=by
 have e:fR.cI M (fun s=>F (q9 s)):=by intro l hl;cases l<;>first|exact P (.aB _) (by simp)|contradiction
 have d (p:fR.G)(c:H)(a:S):fR.aG (fun s=>F (q9 s)) p c 0 [] a (aU An b T)=aW (F (q9 p)) c An b a T:=by unfold fR.aG aW J;congr 1;funext i;rcases i with _|(_|(_|(_|i)))<;>rfl
 have h:=fR.wz M (fun s=>F (q9 s)) e (aU An b T) x a;rw[d,d]at h;exact h
include P in private lemma rk (An c a:S):(Z6 M)^[An.Ao+1] (Y (aW (F .cX) 0 An c a T))=Y (aW (F .ec) 0 [] (An.A1++c) a T):=by induction An generalizing c with|nil=>simp[aW,R,J,O,P .cX (by decide),ax,ck.c6,Sd,E]|cons z zs ih=>
  have h:Z6 M (Y (aW (F .cX) 0 (z::zs) c a T))=Y (aW (F .cX) 0 zs (z::c) a T):=by cases z with|bit b=>cases b<;>simp[aW,R,J,O,P .cX (by decide),ax,ck.c6,Sd,E]|_=>simp[aW,R,J,O,P .cX (by decide),ax,ck.c6,Sd,E]
  rw[Sl,Se,h,ih];simp
include P in private lemma qP (x:H)(c:Bq)(a:H)(An b:S):(Z6 M)^[x+1] (Y (aW (F .cW) a An (W x++c0 c) b T))=Y (aW (F (.aB .nx)) (a+x) (W x++An) (c0 c) b T):=by induction x generalizing a An with|zero=>cases c<;>simp[aW,R,J,O,P .cW (by decide),ax,Sd,E,W,c0]|succ x ih=>
  have h:Z6 M (Y (aW (F .cW) a An (W (x+1)++c0 c) b T))=Y (aW (F .cW) (a+1) (aL::An) (W x++c0 c) b T):=by simp[aW,R,J,O,P .cW (by decide),ax,Sd,E,W,Sg];exact MU a (aL::An) (W x++c0 c) b T
  rw[Se,h,ih,ot,show a+1+x=a+(x+1)by omega]
def gy (x:H):=1+(x+1)+fR.c5 x
def fj (a:Bq):=(a.M gy).H0+1
include P in private lemma rh (b:Bq)(An a:S):(Z6 M)^[fj b] (Y (aW (F .ec) 0 An (c0 b) a T))=Y (aW (F .I) 0 (V b.A1++An) [] (b.A1.ah fR.a0++a) T):=by induction b generalizing An a with|nil=>simp[fj,c0,aW,R,J,O,P .ec (by decide),ax,Sd,E]|cons x xs ih=>
  have g:(Z6 M)^[1] (Y (aW (F .ec) 0 An (c0 (x::xs)) a T))=Y (aW (F .cW) 0 (Ze::An) (W x++c0 xs) a T):=by simp[c0,aW,R,J,O,P .ec (by decide),ax,Sd,E]
  have d:=qP M F P T x xs 0 (Ze::An) a;simp only[Si]at d;have c:=yx M F P T x (W x++Ze::An) (c0 xs) a;have e:=ih (W x++Ze::An) (fR.a0 x++a);have f:=a4 (a4 (a4 g d) c) e;simpa[fj,gy,a0,Sh,SH]using f
def bt (a:Bq):=(V a).Ao+1+fj a.A1
include P in lemma Nf (b:Bq)(a:S):(Z6 M)^[bt b] (Y (aW (F .cX) 0 (V b) [] a T))=Y (aW (F .I) 0 (V b) [] (b.ah fR.a0++a) T):=by have h₁:=rk M F P T (V b) [] a;rw[Sj,sh]at h₁;have h₂:=rh M F P T b.A1 [] a;simp only[SN,Sj]at h₂;exact a4 h₁ h₂
private lemma sx (a:Bq):fj a<=6*a.H0+5*a.Ao+1:=by induction a with|nil=>simp[fj]|cons x a ih=>have h:=fR.h8 x;have b:=zo.Ez x;simp only[fj,SG,Tr,Sl]at ih⊢;unfold gy at ih⊢;omega
lemma mb (a:Bq):bt a<=7*(V a).Ao+2:=by have h:=sx a.A1;simp only[List.sum_reverse,SL]at h;unfold bt;rw[b0.Nu];omega
abbrev aC (m:H):FinTM2:=Z8 (ax m id) Bb aO .cX
def yi (c:Bq)(b:S)(a:Z (m+2)->S):Sa (aC m).af (aW G.cX 0 (V c) [] b a) (Y (aW G.I 0 (V c) [] (c.ah fR.a0++b) a)) (7*(V c).Ao+2):=⟨⟨_,Nf (ax m id) id (fun _ _=>rfl) a c b⟩,mb c⟩
def yb{n:H}(c:Be n)(b:S)(a:Z (m+2)->S):Sa (aC m).af (aW G.cX 0 (V (ch.aB c)) [] b a) (Y (aW G.I 0 (V (ch.aB c)) [] ((ch.aB c).ah OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.encodeNatural++b) a)) (7*n^2+2):=by have h:=yi (ch.aB c) b a;refine{h with steps_le_m:=h.steps_le_m.trans ?_};exact TN (SD _ (b0.eC c)) _
end oI
open b0 (cC)
open cS (bx)
namespace dn
open zu
open a7 (aQ ay)
open bf (J)
open bP (c2 e3 dh? dk j1)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (encodeNatural)
open b3 (R)
inductive bb where|aw|bD|i6|m7|mD|kh|aF|aD|ao|B0|iS|kx deriving Z0
instance:Zc bb where
 elems:={.aw,.bD,.i6,.m7,.mD,.kh,.aF,.aD,.ao,.B0,.iS,.kx}
 complete s:=by cases s<;>simp
abbrev ly:=f9.G
abbrev y9:=oL.G
abbrev zd:=oI.G
def Ld:f9.B 0->bb| Z9 .aw=>.aw|Z9 .aF=>.aF| Z9 .aO=>.m7| Z9 .m5=>.bD|Z9 .kx=>.kx|Z9 .aD=>.aD| Z9 .ao=>.ao|Z9 .B0=>.B0| Z9 .iS=>.iS|Tg i=>i.elim0
def BW:f9.B 0↪bb:=⟨Ld,by decide⟩
def Go:oL.B 0->bb|Z9 .An=>.i6|Z9 .cU=>.m7|Z9 .aO=>.mD|Z9 .Bv=>.aF|Z9 .g4=>.aD|Z9 .AU=>.ao|Z9 .cV=>.B0|Tg i=>i.elim0
def Ad:oL.B 0↪bb:=⟨Go,by decide⟩
def HJ:oI.B 0->bb|none=>.aD|some Zs=>.ao| some (some Zs)=>.B0|some (some (some Zs))=>.kh| some (some (some (some i)))=>![.mD,.aF] i
def AM:oI.B 0↪bb:=⟨HJ,by decide⟩
inductive aN where|dh (q:ly)|jH (q:y9)|bA (q:zd)|o4|tG|tB|tF|tA|I deriving Z0,Zc
def BV:ly->aN|.Dn=>.jH .cX|q=>.dh q
def Ac:y9->aN|.I=>.bA .cX|q=>.jH q
def AL:zd->aN|.I=>.o4|q=>.bA q
def N:aN->ay bb aN|.dh q=>cm.bd BW BV (f9.N 0 q)|.jH q=>cm.bd Ad Ac (oL.ax 0 id q)|.bA q=>cm.bd AM AL (oI.ax 0 id q)|.o4=>a9.bR .aw .o4 .tG| .tG=>a9.bR .bD .tG .tB|.tB=>a9.bR .i6 .tB .tF| .tF=>a9.bR .m7 .tF .tA|.tA=>a9.bR .mD .tA .I|.I=>Zl
def aC:FinTM2:=Z8 N .aw .kh (.dh .aA)
def U (n:H)(b d e c a:S):AW bb|.aw=>b|.bD=>W n|.i6=>d|.m7=>e|.mD=>c|.kh=>a|_=>[]
def kh{n:H}(a:a3 n):=(aB a).ah encodeNatural
abbrev du{n:H}(a:a3 n):=V (aB a)
abbrev aY{n:H}(a:c2)(b:a3 n):=U n (cC a) (du b) [] [] []
abbrev aO (a:S):=U 0 [] [] [] [] a
abbrev B:=bb
abbrev aH:=aN.dh .aA
abbrev bT:=aN.I
abbrev kJ:=bb.aw
abbrev gD:=bb.bD
abbrev xP:=bb.i6
abbrev Ey:=bb.kh
abbrev rB (n:H)(a b:S):=U n a b [] [] []
abbrev x7:=aO
def Nj{n:H}(a:c2)(c b:a3 n)(d:dh? 0 n a=Y b):Sa aC.af (J (.dh .aA) (aY a c)) (Z7 (.jH .cX) (U n (cC a) (du c) (du b) [] [])) (8*(cC a).Ao+4):=by have h:=f9.Du (m:=0) a b d Ta [];simp only[Sj]at h;exact w5 BW BV h
def Ge{n:H}(c b:a3 n)(a:S):Sa aC.af (J (.jH .cX) (U n a (du c) (du b) [] [])) (Z7 (.bA .cX) (U n a (du c) (du b) (du (c.trans b)) [])) (2*n^3+4*n^2+4*n+2):=by have h:=oL.yb (m:=0) c b [] Ta;simp only[Sj]at h;exact w5 Ad Ac h
def Qu{n:H}(d c:a3 n)(a:S):let b:=d.trans c
  Sa aC.af (J (.bA .cX) (U n a (du d) (du c) (du b) [])) (Z7 .o4 (U n a (du d) (du c) (du b) (kh b))) (7*n^2+2):=by let b:=d.trans c;have h:=oI.yb (m:=0) b [] (fun _=>[]);simp only[Sj]at h;exact w5 AM AL h
def bK:Za (bb×aN):=[(.aw,.o4),(.bD,.tG),(.i6,.tB),(.m7,.tF),(.mD,.tA)]
def PJ{n:H}(d c:a3 n)(a f:S):Sa aC.af (J aN.o4 (U n a (du d) (du c) (du (d.trans c)) f)) (Z7 .I (aO f)) (a.Ao+n+3*n^2+5):=by
 let b:=U n a (du d) (du c) (du (d.trans c)) f;have h:a9.kL N .I bK:=⟨rfl,rfl,rfl,rfl,rfl,trivial⟩;have e:=a9.n6 N .I bK h b;have g:a9.g0 bK b=aO f:=by funext i;cases i<;>rfl
 rw[g]at e;refine⟨⟨_,e⟩,(a9.nH bK b).trans ?_⟩;simp only[a9.bH,bK,SG,Vk,Tr,List.sum_nil,b,U,W,Sn];have k:=b0.eC d;have l:=b0.eC c;have j:=b0.eC (d.trans c);simp only[du];omega
def bH (n L:H):=9*L+2*n^3+14*n^2+5*n+13
def JA{n:H}(g:c2)(e d:a3 n)(h:dh? 0 n g=Y d):Sa aC.af (J (.dh .aA) (aY g e)) (Z7 .I (aO (kh (e.trans d)))) (bH n (cC g).Ao):=by let a:=Nj g e d h;let b:=Sp aC.af _ _ _ _ _ a (Ge e d _);let c:=Sp aC.af _ _ _ _ _ b (Qu e d _);let f:=Sp aC.af _ _ _ _ _ c (PJ e d _ _);refine⟨⟨_,f.an⟩,f.steps_le_m.trans ?_⟩;unfold bH;omega
def mN (n:H):=bH n ((n+2)^4)
def xj{n:H}(A:bx n)(a:e3 n)(d:a3 n):let t:=dk A a (n+1) Zf
  Sa aC.af (J (.dh .aA) (aY t d)) (Z7 .I (aO (kh (d.trans (j1 A a))))) (mN n):=by
 let t:=dk A a (n+1) Zf;have c:dh? 0 n t=Y (j1 A a):=by rw[bP.CN];exact bP.rJ A a (n+1) Zf 0 n (by omega) (by omega)
 let b:=JA t d (j1 A a) c;refine⟨⟨_,b.an⟩,b.steps_le_m.trans ?_⟩;unfold mN bH;have h:=b0.A6 A a;dsimp only[t];omega
noncomputable def dt:Cr:=let x:=TA (R:=H)
 9*(x+2)^4+2*x^3+14*x^2+5*x+13
lemma k4 (n:H):dt.eval n=mN n:=by simp[dt,mN,bH]
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (Input)
end dn
namespace zA
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open bf (J)
def Gn (a:Tolerance)(g:Input):let b:=eL.qT a.1.num.natAbs a.1.den g
  Sa dn.aC.af (J dn.aH (dn.rB g.1 (cC b) (V (bV.iB g)))) (Z7 dn.bT (dn.x7 ((eL.mX a g).ah encodeNatural))) (dn.mN g.1):=dn.xj (eL.gT g) (eL.Bl a.1.num.natAbs a.1.den g) (bV.jS g)
end zA
namespace qk
def iE (a:H)(b:Bool):H:=a+a+b.Ap
def mG (a:Za Zb):H:=a.foldl iE 0
lemma At (a:Za Zb)(b:Zb):mG (a++[b])=iE (mG a) b:=by simp[mG,List.foldl_append]
lemma G6 (p:PosNum):mG (encodePosNum p).A1=(p:H):=by induction p with|one=>rfl|bit0 p ih=>simp only[ZB,Ul,At,ih,UN];rfl|bit1 p ih=>simp only[ZB,Ul,At,ih,UO];rfl
lemma G5 (u:Num):mG (encodeNum u).A1=(u:H):=by cases u with|zero=>rfl|pos p=>exact G6 p
lemma Au (n:H):mG (encodeNat n).A1=n:=(G5 (n:Num)).trans (Vc n)
def l1 (a:H):Za Zb->Bq|[]=>[]| b::bs=>a::l1 (iE a b) bs
lemma Pn (a:H)(c:Za Zb):(l1 a c).H0+a+c.count true=c.foldl iE a:=by induction c generalizing a with|nil=>simp[l1]|cons b bs ih=>have h:=ih (iE a b);cases b<;>simp[l1,iE]at h⊢<;>omega
lemma ML (n:H):(l1 0 (encodeNat n).A1).H0<=n:=by have h:=Pn 0 (encodeNat n).A1;change _=mG (encodeNat n).A1 at h;rw[Au]at h;omega
def dY (a:H->Zb->H)(c:H):Za Zb->H|[]=>0| b::bs=>a c b+dY a (iE c b) bs
lemma Qs (f:H->Zb->H)(c d:H)(g:∀v b,f v b≤c*v+d)(a:H)(e:Za Zb):dY f a e<=c*(l1 a e).H0+d*e.Ao:=by induction e generalizing a with|nil=>simp[dY,l1]|cons b bs ih=>have h:=SJ (g a b) (ih (iE a b));simpa only[dY,l1,Tr,Sl,Wi,Vq,SH,TC,Sk]using h
lemma Qr (a:H->Zb->H)(c d:H)(e:∀v b,a v b≤c*v+d)(n:H):dY a 0 (encodeNat n).A1<=c*n+d*(encodeNat n).Ao:=by calc _<=c*(l1 0 (encodeNat n).A1).H0+d*(encodeNat n).A1.Ao:=Qs a c d e _ _
  _<=_:=by rw[SL];exact TN (SD c (ML n)) _
end qk
namespace sX
open Computability Turing qk
abbrev aQ:=Tw
abbrev B:=a7.B 2
abbrev iZ:B:=Y (Y 0)
def aU (a b:S)(i:Z 2):S:=if i=0 then a else b
@[simp]private lemma No (c a xs bm:S):a7.d6 c a (aU xs bm) iZ=xs:=rfl
@[simp]private lemma Qv (c a xs ys bm:S):Sb (a7.d6 c a (aU xs bm)) iZ ys=a7.d6 c a (aU ys bm):=by
  funext k;rcases k with _|(_|i);·rfl
  ·rfl
  · by_cases h:i=0;·subst i;rfl
    · have hne:(Y (Y i):B)≠iZ:=by simpa[iZ]using h
      rw[Ss hne];simp[a7.d6,aU,h]
def lM (v:H)(a:Zb):H:=3*v+3
end sX
namespace qo
open Computability Turing qk a7
open sX (lM)
private def mQ:Zi aQ->Zb|some (Zw _)=>Zd|_=>Z1
def ll{K b:Type}(c:K)(a:Zb->b)(d bad:b):ay K b:=ZR c (fun _ s=>s.isNone) (Zr id (E d) (ZR c (fun _ s=>mQ s) (Zr id (ZH c (fun _ s=>decide (s=Y (Zw Zd))) (Zr id (E (a Zd)) (E (a Z1)))) (E bad))))
variable{m:H}{Λ:Type}
def gj (b:Λ)(d:Z m)(v:H)(c:S)(a:AW (Z m)):Uf (fun _:B m=>aQ) Λ Zb:=fU b (W v) [] (Sb a d c)
@[simp]private lemma No (c a xs:S)(aq:AW (Z m))(d:Z m):d6 c a (Sb aq d xs) (Y (Y d))=xs:=by simp[d6]
@[simp]private lemma Qv (c a xs ys:S)(aq:AW (Z m))(d:Z m):Sb (d6 c a (Sb aq d xs)) (Y (Y d)) ys=d6 c a (Sb aq d ys):=by
  funext k;rcases k with _|(_|i);·rfl
  ·rfl
  · by_cases h:i=d;·subst i;simp[d6]
    · have hh:(Y (Y i):B m)≠Y (Y d):=by simpa using h
      simp[Ss,hh,h,d6]
variable (M:Λ->ay (B m) Λ)(d:Z m)(a6 I bad:Λ)(dbl aJ:Zb->Λ)(jO:M a6=ll (Y (Y d)) dbl I bad)(py:∀b,M (dbl b)=ph Zs (Y Zs) (dbl b) (aJ b))(lP:∀b,M (aJ b)=de Zs (Y Zs) (aJ b) a6 b)
include jO in lemma yN (b:Zb)(c:S)(v:H)(a:AW (Z m)):O M (gj a6 d v (Zw b::c) a)=Y (gj (dbl b) d v c a):=by cases b<;>simp[gj,fU,O,jO,ll,Sd,mQ,E]
include jO in lemma Pf (v:H)(a:AW (Z m)):O M (gj a6 d v [] a)=Y (gj I d v [] a):=by simp[gj,fU,O,jO,ll,Sd,E]
include py lP in lemma nG (b:Zb)(c:S)(v:H)(a:AW (Z m)):(gf M)^[3*v+2] (Y (gj (dbl b) d v c a))=Y (gj a6 d (iE v b) c a):=by rw[show iE v b=2*v+b.Ap by rw[iE,two_mul]];exact Fb M (dbl b) (aJ b) a6 b (py b) (lP b) v (Sb a d c)
include jO py lP in lemma E5 (c:Za Zb)(v:H)(a:AW (Z m)):(gf M)^[dY lM v c+1] (Y (gj a6 d v (c.M .bit) a))=Y (gj I d (c.foldl iE v) [] a):=by induction c generalizing v with|nil=>exact Pf M d a6 I bad dbl jO v a| cons b bs ih=>
  have e:dY lM v (b::bs)+1=(dY lM (iE v b) bs+1)+((3*v+2)+1):=by simp only[dY,lM];omega
  rw[e,Sf,Se (gf M) (3*v+2)];change (gf M)^[dY lM (iE v b) bs+1] ((gf M)^[3*v+2] (O M (gj a6 d v (.bit b::bs.M .bit) a)))=_;rw[yN M d a6 I bad dbl jO,nG M d a6 dbl aJ py lP,ih];rfl
include jO py lP in lemma E4 (n:H)(a:AW (Z m)):(gf M)^[dY lM 0 (encodeNat n).A1+1] (Y (gj a6 d 0 ((encodeNat n).M .bit).A1 a))=Y (gj I d n [] a):=by have h:=E5 M d a6 I bad dbl aJ jO py lP (encodeNat n).A1 0 a;change _=Y (gj I d (mG (encodeNat n).A1) [] a)at h;rw[Au,Ve]at h;exact h
end qo
namespace sY
inductive iM where|n2|pb|p5 deriving Z0
instance:Zc iM where
 elems:={.n2,.pb,.p5}
 complete x:=by cases x<;>simp
abbrev aQ:=Tw
def d6 (aY:S)(a:AW iM):Zi iM->S|none=>aY|some f=>a f
@[simp]private lemma Ry (aY jN):d6 aY jN Zs=aY:=rfl
@[simp]private lemma yk (aY jN f):d6 aY jN (Y f)=jN f:=rfl
@[simp]private lemma RZ (aY jN xs):Sb (d6 aY jN) Zs xs=d6 xs jN:=by funext k;cases k<;>rfl
@[simp]private lemma y5 (aY jN f xs):Sb (d6 aY jN) (Y f) xs=d6 aY (Sb jN f xs):=by funext k;cases k with|none=>rfl|some g=>
    by_cases h:g=f;·subst g;simp
    ·simp[Ss,h]
def mM (a:Za Zb)(b:S):S:=a.M .bit++.comma::b
def rp (a b n:Za Zb)(c:S):S:=mM a (mM b (mM n c))
end sY
namespace e6
open a7 (d6 fU gf ph de)
open cy (oh)
open qo (ll)
open sY (rp mM)
abbrev aQ:=Tw
abbrev iM:=sY.iM
abbrev B:=a7.B 4
abbrev k9:B:=Y (Y 0)
abbrev iZ:B:=Y (Y 1)
abbrev mT:B:=Y (Y 2)
abbrev mH:B:=Y (Y 3)
inductive G where|aF (f:iM)|a6 (f:iM)|tR (f:iM)(b:Zb)|aJ (f:iM)(b:Zb)|sE|sD|kg|jT deriving Z0,Zc
def wY:iM->G|.n2=>.sE|.pb=>.sD|.p5=>.kg
def N:G->a7.ay B G| .aF f=>oh k9 iZ (.aF f) (.a6 f) .jT| .a6 f=>ll iZ (.tR f) (wY f) .jT|.tR f b=>ph Zs (Y Zs) (.tR f b) (.aJ f b)|.aJ f b=>de Zs (Y Zs) (.aJ f b) (.a6 f) b|.sE=>bB Zs mT .sE (.aF .pb)|.sD=>bB Zs mH .sD (.aF .p5)|.kg|.jT=>Zl
def aC:FinTM2:=Z8 N k9 none (.aF .n2)
def U (aY c:S)(a b:H)(i:Z 4):S:=match i.1 with|0=>aY|1=>c|2=>W a|_=>W b
def aG (c:G)(aY d:S)(v a b:H):aC.Cfg:=fU c (W v) [] (U aY d a b)
abbrev R (c:Option aC.Cfg):=c.bind aC.af
private lemma Bw{p q r:aC.Cfg}{i j:H}(h₁:R^[i] (Y p)=Y q)(h₂:R^[j] (Y q)=Y r):R^[i+j] (Y p)=Y r:=by rw[Sk i j,Sf,h₁,h₂]
lemma CY (c:G)(aY d:S)(a b:H):cy.aG c (d6 [] [] (U [] [] a b)) k9 iZ aY d=aG c aY d 0 a b:=by
 unfold cy.aG aG fU;congr 1;funext s;rcases s with _|(_|i);·rfl
 ·rfl
 ·fin_cases i<;>rfl
private lemma gj (d:G)(c e:S)(v a b:H):qo.gj d (1:Z 4) v e (U c [] a b)=aG d c e v a b:=by
 unfold qo.gj aG fU;congr 1;funext s;rcases s with _|(_|i);·rfl
 ·rfl
 ·fin_cases i<;>rfl
lemma Ca (c:G)(d:S)(v a b:H):cy.aG c (d6 [] [] (U d [] 0 b)) Zs mT (W v) (W a)=aG c d [] v a b:=by
 unfold cy.aG aG fU;congr 1;funext s;rcases s with _|(_|i);·rfl
 ·rfl
 ·fin_cases i<;>rfl
lemma Av (c:G)(d:S)(v a b:H):cy.aG c (d6 [] [] (U d [] a 0)) Zs mH (W v) (W b)=aG c d [] v a b:=by
 unfold cy.aG aG fU;congr 1;funext s;rcases s with _|(_|i);·rfl
 ·rfl
 ·fin_cases i<;>rfl
def gy (x:H):=((encodeNat x).Ao+1)+(qk.dY sX.lM 0 (encodeNat x).A1+1)
lemma yA (f:iM)(x:H)(c:S)(a b:H):R^[gy x] (Y (aG (.aF f) (mM (Zv x) c) [] 0 a b))=Y (aG (wY f) c [] x a b):=by have d:=cy.H8 N (d6 [] [] (U [] [] a b)) (aY:=k9) (Bp:=iZ) (aF:=.aF f) (cq:=.a6 f) (bad:=.jT) (by decide) rfl (Zv x) c [];rw[CY,Sj,CY]at d;have e:=qo.E4 N (1:Z 4) (.a6 f) (wY f) .jT (.tR f) (.aJ f) rfl (fun _=>rfl) (fun _=>rfl) x (U c [] a b);rw[gj,gj]at e;exact Bw d e
lemma Oi (v b:H)(a:S):R^[v+1] (Y (aG .sE a [] v 0 b))=Y (aG (.aF .pb) a [] 0 v b):=by have h:=cy.ks N (d6 [] [] (U a [] 0 b)) (An:=Zs) (a8:=mT) (cd:=.sE) (bT:=.aF .pb) (by decide) rfl v 0;simp only[Si]at h;change _=Y (cy.aG _ _ _ _ (W 0) (W v))at h;rw[Ca,Ca]at h;exact h
lemma Oh (a v:H)(b:S):R^[v+1] (Y (aG .sD b [] v a 0))=Y (aG (.aF .p5) b [] 0 a v):=by have h:=cy.ks N (d6 [] [] (U b [] a 0)) (An:=Zs) (a8:=mH) (cd:=.sD) (bT:=.aF .p5) (by decide) rfl v 0;simp only[Si]at h;change _=Y (cy.aG _ _ _ _ (W 0) (W v))at h;rw[Av,Av]at h;exact h
lemma Kp (a:S):Zn aC a=aG (.aF .n2) a [] 0 0 0:=by
 unfold Zn aG fU;congr 1;funext s;rcases s with _|(_|i);·rfl
 ·rfl
 ·fin_cases i<;>rfl
def uA (a b n:H):H:=gy a+(a+1)+gy b+(b+1)+gy n
lemma LQ (a b n:H)(c:S):R^[uA a b n] (Y (Zn aC (rp (Zv a) (Zv b) (Zv n) c)))=Y (aG .kg c [] n a b):=by let d:=mM (Zv n) c;let e:=mM (Zv b) d;rw[Kp];exact Bw (Bw (Bw (Bw (yA .n2 a e 0 0) (Oi a 0 e)) (yA .pb b d a 0)) (Oh a b d)) (yA .p5 n c a b)
lemma w9 (x:H):gy x<=3*x+4*(encodeNat x).Ao+2:=by have h:=qk.Qr sX.lM 3 3 (fun _ _=>Zf) x;unfold gy;omega
lemma LP (a b n:H):uA a b n<=4*(a+b+n+(encodeNat a).Ao+(encodeNat b).Ao+(encodeNat n).Ao)+8:=by have d:=w9 a;have c:=w9 b;have e:=w9 n;unfold uA;omega
def LU (a b n:H)(c:S):Sa aC.af (initList aC (rp (Zv a) (Zv b) (Zv n) c)) (Y (aG .kg c [] n a b)) (4*(a+b+n+(encodeNat a).Ao+(encodeNat b).Ao+(encodeNat n).Ao)+8)where
 steps:=uA a b n
 evals_in_steps:=LQ a b n c
 steps_le_m:=LP a b n
end e6
namespace oG
open Computability bX
def bH (a b n:H):H:=4*(a+b+n)+4*((encodeNat a).Ao+(encodeNat b).Ao+(encodeNat n).Ao)+9
noncomputable def nW (a b:H):Cr:=SW (4*(a+b))+SW 8*TA
lemma EV (a b:H){n:H}(c:Bo n):bH a b n<=4*(a+b)+8*(aE a b c).Ao:=by have e:=y2 a b c;have d:=Jr a b c;unfold bH;omega
lemma EU (a b:H){n:H}(c:Bo n):bH a b n<=(nW a b).eval (aE a b c).Ao:=by simpa only[nW,Tc,TQ,TF,TR]using EV a b c
end oG
namespace zn
open Computability bX sY
lemma Jo (a b:H){n:H}(c:Bo n):rp (Zv a) (Zv b) (Zv n) (aS c)=aE a b c:=by simp[rp,mM,aE,encodeNatural,Sh]
end zn
namespace zq
open Computability Turing bX oG e6
def Ms (a b:H){n:H}(c:Bo n):Sa aC.af (initList aC (aE a b c)) (Y (aG .kg (aS c) [] n a b)) ((nW a b).eval (aE a b c).Ao):=by
 have h:=LU a b n (aS c);rw[zn.Jo]at h;have d:4*(a+b+n+(encodeNat a).Ao+(encodeNat b).Ao+(encodeNat n).Ao)+8<=bH a b n:=by unfold bH;omega
 exact{h with steps_le_m:=h.steps_le_m.trans (d.trans (EU a b c))}
end zq
namespace qn
open Computability Turing dV e6
variable{an ai:Type}[Z0 an][Zc an][Zc ai]
def aP (a:ai):G->G⊕ai|.kg=>Tg a|l=>Z9 l
def qR (b:ai)(a:ai->SX (fun _:B⊕an=>aQ) (G⊕ai) Zb):G⊕ai->SX (fun _:B⊕an=>aQ) (G⊕ai) Zb|Z9 l=>dd (aP b) (N l)|Tg q=>a q
def qQ (b:ai)(a:ai->SX (fun _:B⊕an=>aQ) (G⊕ai) Bool):FinTM2:=Z8 (qR b a) (Z9 k9) (Z9 none) (Z9 (.aF .n2))
omit[Z0 an][Zc an][Zc ai]in lemma Gg (a:ai)(b:ai->SX (fun _:B⊕an=>aQ) (G⊕ai) Zb)(l:G)(h:l≠.kg):qR a b (aP a l)=dd (aP a) (N l):=by cases l<;>simp_all[aP,qR]
lemma ry (b:ai)(c:ai->SX (fun _:B⊕an=>aQ) (G⊕ai) Zb)(a:S):Zn (qQ b c) a=fB (aP b) (fun _=>[]) (Zn aC a):=by
 unfold Zn fB;congr 1
 funext k;cases k with|inl k=>
  by_cases d:k=k9;·subst k;rfl
  · simp[qQ,aC,aq,d,Wj]|inr k=>rfl
noncomputable def Jq (d:ai)(e:ai->SX (fun _:B⊕an=>aQ) (G⊕ai) Zb)(a b:H){n:H}(c:Bo n):Sa (qQ d e).af (Zn (qQ d e) (bX.aE a b c)) (Y (fB (aP d) (fun _=>[]) (aG .kg (bX.aS c) [] n a b))) ((oG.nW a b).eval (bX.aE a b c).Ao):=by rw[ry];exact j5 (aP d) (fun _=>[]) N (qR d e) .kg rfl (Gg d e) _ _ rfl (zq.Ms a b c)
end qn
open bf (cJ)
namespace hJ
open a7 (ay aQ)
open bf (J)
open f8 (aq)
open b3 (R)
private abbrev Bw:=@oL.a4
variable{K L:Type}[Z0 K]
private lemma s8 (M:L->ay K L)(p:AG K)(b c e:L)(i:M b=cJ p b c)(g:M c=bB p.B0 p.Bb c e)(a:AW K)(x d:H)(l:a p.Bb=W x)(m:a p.Bg=W d)(j:a p.B0=[]):(Z6 M)^[2*x+2] (Z7 b a)=Z7 e (Sb a p.Bg (W (d+x))):=by
 have f:p.aq a (W x) (W d) []=a:=by
  funext k;by_cases h₁:k=p.Bb;·subst k;simp[l]
  by_cases h₂:k=p.Bg;·subst k;simp[m]
  by_cases h₃:k=p.B0;·subst k;simp[j]
  exact bf.lN p a _ _ _ h₁ h₂ h₃
 have h:p.aq a (W x) (W (d+x)) []=Sb a p.Bg (W (d+x)):=by
  conv_rhs=>rw[<-f]
  simp
 simpa only[f,h]using bf.ke M p b c e i g a x d
inductive qh where|aA|c4|take (i8:Zb)|add (i8:Zb)|aR (i8:Zb)|cd (i8:Zb)deriving Z0,Zc
abbrev sT (K:Type):=Z 4↪K
private def fq (p:sT K)(a:Zb):AG K:=
 {Bb:=p 0,Bg:=p (if a then 2 else 1),B0:=p 3
  sd:=p.ag.ne (by cases a<;>decide)
  ts:=p.ag.ne (by decide)
  td:=p.ag.ne (by cases a<;>decide)}
def qx (b:qh->L)(a:L)(c:Zb):=if c then a else b (.take Zd)
def o9 (p:sT K)(a:qh->L)(b:L):qh->ay K L|.aA=>cJ (fq p Z1) (a .aA) (a .c4)|.c4=>bB (p 3) (p 0) (a .c4) (a (.take Z1))|.take s=>.pop (p 1) Z5 (.branch id (E (a (.add s))) (E (a (.cd s))))|.add s=>cJ (fq p Zd) (a (.add s)) (a (.aR s))|.aR s=>bB (p 3) (p 0) (a (.aR s)) (a (.take s))| .cd s=>bB (p 2) (p 1) (a (.cd s)) (qx a b s)
def t4 (x y:H):=y*(2*x+3)+1+(y*x+1)
def pa (x:H):=(2*x+2)+t4 x x+t4 x (x*x)
lemma As (M:L->ay K L)(p:sT K)(a:qh->L)(c:L)(f:∀s,M (a s)=o9 p a c s)(e:AW K)(x:H):(Z6 M)^[pa x] (Z7 (a .aA) (aq p e (W x) [] [] []))=Z7 c (aq p e (W x) (W (x^3)) [] []):=by
 let b:=fun (d z:H)=>aq p e (W x) (W d) (W z) [];let q:=fun (l:L)d z=>Z7 l (b d z);have t:(Z6 M)^[2*x+2] (q (a .aA) 0 0)=q (a (.take false)) x 0:=by have h:=s8 M (fq p Z1) (a .aA) (a .c4) (a (.take Z1)) (f .aA) (f .c4) (b 0 0) x 0 (by simp[b,fq]) (by simp[b,fq]) (by simp[b,fq]);simpa[q,b,fq]using h
 have k (s:Bool)(y:H):(Z6 M)^[t4 x y] (q (a (.take s)) y 0)=q (qx a c s) (y*x) 0:=by
  have g (d z:H):Z6 M (q (a (.take s)) (d+1) z)=q (a (.add s)) d z:=by simp[q,b,R,J,O,f,o9,Sd,E,W,Sg]
  have r (z:H):Z6 M (q (a (.take s)) 0 z)=q (a (.cd s)) 0 z:=by simp[q,b,R,J,O,f,o9,Sd,E,W]
  have i (d z:H):(Z6 M)^[2*x+2] (q (a (.add s)) d z)=q (a (.take s)) d (z+x):=by have h:=s8 M (fq p Zd) (a (.add s)) (a (.aR s)) (a (.take s)) (f (.add s)) (f (.aR s)) (b d z) x z (by simp[b,fq]) (by simp[b,fq]) (by simp[b,fq]);simpa[q,b,fq]using h
  have n (d z:H):(Z6 M)^[d*(2*x+3)+1] (q (a (.take s)) d z)=q (a (.cd s)) 0 (z+d*x):=by induction d generalizing z with|zero=>simpa using r z| succ d ih=>
    have u:(d+1)*(2*x+3)+1=(d*(2*x+3)+1)+((2*x+2)+1):=by ring
    rw[u,Sf,Se _ (2*x+2),g,i,ih];congr 1;ring
  have m (d z:H):Z6 M (q (a (.cd s)) d (z+1))=q (a (.cd s)) (d+1) z:=by simp[q,b,R,J,O,f,o9,bB,a7.de,Sd,E,W,Sg]
  have o (d:H):Z6 M (q (a (.cd s)) d 0)=q (qx a c s) d 0:=by simp[q,b,R,J,O,f,o9,bB,a7.de,Sd,E,W]
  have cd (z d:H):(Z6 M)^[z+1] (q (a (.cd s)) d z)=q (qx a c s) (d+z) 0:=by induction z generalizing d with|zero=>simpa using o d|succ z ih=>rw[Se,m,ih,show d+1+z=d+(z+1)by omega]
  have h:=n y 0;rw[Si]at h;simpa only[t4,Si]using Bw h (cd (y*x) 0)
 have h:=Bw (Bw t (k Z1 x)) (k Zd (x*x));have j:x*x*x=x^3:=by ring
 simpa only[pa,q,b,qx,SC,Zk,Zp,j,show W 0=[]from rfl]using h
inductive oy where|Gw|A0|Dl deriving Z0
def oy.aZ:oy->H|.Gw=>2|.A0=>5|.Dl=>7
def yf (k:K):H->ay K L->ay K L|0,tail=>tail|n+1,tail=>.push k Z4 (yf k n tail)
def tT (Bb a:K)(b:oy)(d c:L):ay K L:=.pop Bb Z5 (.branch id (yf a b.aZ (E d)) (E c))
lemma Ol (M:L->ay K L)(Bb a:K)(e:Bb≠a)(f:oy)(d c i:L)(k:M d=tT Bb a f d c)(j:M c=bB a Bb c i)(b:AW K)(x:H):(Z6 M)^[x+1+(x*f.aZ+1)] (Z7 d (bI b Bb a (W x) []))=Z7 i (bI b Bb a (W (x*f.aZ)) []):=by
 let q:=fun (l:L)n z=>Z7 l (bI b Bb a (W n) (W z));have g (n z:H):Z6 M (q d (n+1) z)=q d n (z+f.aZ):=by cases f<;>simp[q,R,J,O,k,tT,oy.aZ,yf,Sd,E,W,Sg,cy.fK,cy.gM _ e,cy.gz _ e]
 have m (z:H):Z6 M (q d 0 z)=q c 0 z:=by simp[q,R,J,O,k,tT,Sd,E,W,cy.fK]
 have r (n z:H):(Z6 M)^[n+1] (q d n z)=q c 0 (z+n*f.aZ):=by induction n generalizing z with|zero=>simpa using m z|succ n ih=>rw[Se,g,ih];congr 1;ring
 have o (n z:H):Z6 M (q c n (z+1))=q c (n+1) z:=by simp[q,R,J,O,j,bB,a7.de,Sd,E,W,Sg,cy.gM _ e,cy.gz _ e,cy.fK]
 have p (n:H):Z6 M (q c n 0)=q i n 0:=by simp[q,R,J,O,j,bB,a7.de,Sd,E,W,cy.gM _ e,cy.gz _ e]
 have cd (z n:H):(Z6 M)^[z+1] (q c n z)=q i (n+z) 0:=by induction z generalizing n with|zero=>simpa using p n|succ z ih=>rw[Se,o,ih,show n+1+z=n+(z+1)by omega]
 have h:=r x 0;rw[Si]at h;simpa only[q,Si,show W 0=[]from rfl]using Bw h (cd (x*f.aZ) 0)
inductive bb where|Ej (den:Zb)|AU (den:Zb)|dG|B0 deriving Z0,Zc
abbrev B (m:H):=bb⊕Z m
abbrev mj (aj:H):=Z aj->oy
inductive G (aj:H)where|hZ (den:Zb)(Do:qh)|b8 (idx:Z aj)(aR:Zb)|I deriving Z0,Zc
def K6 (s:Zb):Z 4↪bb:=⟨![.Ej s,.AU s,.dG,.B0],by cases s<;>decide⟩
def qX (m:H)(s:Zb):sT (B m):=(K6 s).trans (SR:bb↪bb⊕Z m)
def og{aj:H}:(k:H)->k<=aj->G aj|0,_=>.I| k+1,h=>.b8 ⟨k,h⟩ Z1
def N{aj:H}(a:mj aj)(m:H):G aj->ay (B m) (G aj)| .hZ s l=>o9 (qX m s) (.hZ s) (if s then og aj Zf else .hZ Zd .aA) l| .b8 i false=>tT (Z9 (.AU true)) (Z9 .dG) (a i) (.b8 i false) (.b8 i true)|.b8 i true=>bB (Z9 .dG) (Z9 (.AU true)) (.b8 i true) (og i.1 i.2.le)|.I=>Zl
def aC{aj:H}(a:mj aj)(m:H):FinTM2:=Z8 (N a m) (Z9 (.Ej false)) (Z9 (.AU false)) (.hZ false .aA)
def U{m:H}(a b x y:H)(c:AW (Z m)):AW (B m)|Z9 (.Ej false)=>W a|Z9 (.Ej true)=>W b|Z9 (.AU false)=>W x| Z9 (.AU true)=>W y| Z9 .dG|Z9 .B0=>[]|Tg i=>c i
lemma Aq{m:H}(a b x y:H)(c:AW (Z m)):aq (qX m Z1) (U a b 0 y c) (W a) (W x) [] []=U a b x y c:=by funext k;rcases k with (s|s|_|_)|i<;>first|rfl|cases s<;>rfl
lemma Ar{m:H}(a b x y:H)(c:AW (Z m)):aq (qX m Zd) (U a b x 0 c) (W b) (W y) [] []=U a b x y c:=by funext k;rcases k with (s|s|_|_)|i<;>first|rfl|cases s<;>rfl
lemma CW{m:H}(a b x y:H)(c:AW (Z m)):bI (U a b x 0 c) (Z9 (.AU true)) (Z9 .dG) (W y) []=U a b x y c:=by funext k;rcases k with (s|s|_|_)|i<;>first|rfl|cases s<;>rfl
def dG{aj:H}(a:mj aj):(k:H)->k<=aj->H|0,_=>1| k+1,h=>(a ⟨k,h⟩).aZ*dG a k (by omega)
def sF{aj:H}(a:mj aj):(k:H)->k<=aj->H->H
 | 0,_,_=>0| k+1,h,x=>let y:=x*(a ⟨k,h⟩).aZ
  (x+1+(y+1))+sF a k (by omega) y
lemma Ek{m aj:H}(d:mj aj)(a b x:H)(c:AW (Z m))(k:H)(e:k<=aj)(y:H):(Z6 (N d m))^[sF d k e y] (Z7 (og k e) (U a b x y c))=Z7 .I (U a b x (y*dG d k e) c):=by induction k generalizing y with|zero=>simp[sF,og,dG]|succ k ih=>let i:Z aj:=⟨k,e⟩;have h:=Ol (N d m) (Z9 (.AU true)) (Z9 .dG) (by simp) (d i) (.b8 i Z1) (.b8 i Zd) (og k (by omega)) rfl rfl (U a b x 0 c) y;rw[CW,CW]at h;have f:=Bw h (ih (by omega) (y*(d i).aZ));simpa only[sF,og,dG,Ux,i]using f
def ba{aj:H}(c:mj aj)(a b:H):=pa a+pa b+sF c aj Zf (b^3)
lemma FN{m aj:H}(d:mj aj)(a b:H)(c:AW (Z m)):(R (aC d m).af)^[ba d a b] (Z7 (.hZ false .aA) (U a b 0 0 c))=Z7 .I (U a b (a^3) ((b^3)*dG d aj le_rfl) c):=by have f:=As (N d m) (qX m Z1) (.hZ Z1) (.hZ Zd .aA) (fun _=>rfl) (U a b 0 0 c) a;have e:=As (N d m) (qX m Zd) (.hZ Zd) (og aj Zf) (fun _=>rfl) (U a b (a^3) 0 c) b;change (R _)^[pa a] (Z7 _ (aq _ _ (W a) (W 0) [] []))=_ at f;change (R _)^[pa b] (Z7 _ (aq _ _ (W b) (W 0) [] []))=_ at e;rw[Aq,Aq]at f;rw[Ar,Ar]at e;exact Bw (Bw f e) (Ek d a b (a^3) c aj Zf (b^3))
def jJ:mj 21:=fun i=>if i.1<11 then .Gw else if i.1<20 then .A0 else .Dl
lemma Hg:dG jJ 21 Zf=28000000000:=by decide
def Hi{m:H}(a b:H)(c:AW (Z m)):Sa (aC jJ m).af (J (.hZ Z1 .aA) (U a b 0 0 c)) (Z7 .I (U a b (hF.dz a) (hF.dy b) c)) (ba jJ a b)where
 steps:=ba jJ a b
 evals_in_steps:=by have h:=FN jJ a b c;rw[Hg,Ue (b^3)]at h;exact h
 steps_le_m:=Zf
def Fa{m:H}(e:B m≃K)(M:L->ay K L)(d:G 21->L)(f:∀pc,pc≠.I->M (d pc)=bW.bd e d (N jJ m pc))(a b:H)(c:AW (Z m)):Sa (O M) (J (d (.hZ Z1 .aA)) (U a b 0 0 c∘e.symm)) (Z7 (d .I) (U a b (hF.dz a) (hF.dy b) c∘e.symm)) (ba jJ a b):=bW.eY e d (N jJ m) M .I rfl f _ _ rfl (Hi a b c)
end hJ
namespace ga
open a7 (aQ ay)
open bf (J)
open b3 (R)
open f8 (bU aq)
variable{K Λ:Type}[Z0 K]
def a5 (p:bU K)(a:AW K)(x d t q:H):=aq p a (W x) (W d) (W t) (W q)
def hV (p:bU K):AG K where
 Bb:=p 0
 Bg:=p 1
 B0:=p 2
 sd:=fun h=>(by decide:(0:Z 4)≠1) (p.ag h)
 ts:=fun h=>(by decide:(2:Z 4)≠0) (p.ag h)
 td:=fun h=>(by decide:(2:Z 4)≠1) (p.ag h)
inductive G where|ao|aF|aJ (o:Zh)|jI|ky|I deriving Z0,Zc
def jC:Zh->G|.lt=>.I|.eq|.gt=>.jI
def fX (p:bU K)(a:G->Λ):G->ay K Λ|.ao=>.peek (p 1) Z5 (.branch id (E (a .aF)) (E (a .I)))| .aF=>d3.eT (hV p) (a .aF) (fun o=>a (.aJ o))|.aJ o=>d3.eW (hV p) (a (.aJ o)) (a (jC o))| .jI=>.pop (p 1) Z5 (.branch id (.pop (p 0) (fun v _=>v) (.push (p 2) Z4 (E (a .jI)))) (E (a .ky)))| .ky=>.pop (p 2) Z5 (.branch id (.push (p 1) Z4 (E (a .ky))) (.push (p 3) Z4 (E (a .aF))))|.I=>Zl
def cI (M:Λ->ay K Λ)(p:bU K)(a:G->Λ):Prop:=∀l,l≠.I->M (a l)=fX p a l
section Caller
variable (M:Λ->ay K Λ)(p:bU K)(F:G->Λ)(P:cI M p F)(T:AW K)
include P in lemma Pk (x d q:H):(Z6 M)^[2*d+2] (Z7 (F .jI) (a5 p T (x+d) d 0 q))=Z7 (F .aF) (a5 p T x d 0 (q+1)):=by
 let c:=fun l x d t q=>Z7 (F l) (a5 p T x d t q);have e (a b t:H):Z6 M (c .jI (a+1) (b+1) t q)=c .jI a b (t+1) q:=by simp[c,a5,R,J,O,P .jI (by decide),fX,Sd,E,W,Sg]
 have j (a t:H):Z6 M (c .jI a 0 t q)=c .ky a 0 t q:=by simp[c,a5,R,J,O,P .jI (by decide),fX,Sd,E,W]
 have h (b t:H):Z6 M (c .ky x b (t+1) q)=c .ky x (b+1) t q:=by simp[c,a5,R,J,O,P .ky (by decide),fX,Sd,E,W,Sg]
 have f (b:H):Z6 M (c .ky x b 0 q)=c .aF x b 0 (q+1):=by simp[c,a5,R,J,O,P .ky (by decide),fX,Sd,E,W,Sg]
 have i (b t:H):(Z6 M)^[b+1] (c .jI (x+b) b t q)=c .ky x 0 (b+t) q:=by induction b generalizing t with|zero=>simpa using j x t|succ b ih=>rw[show x+(b+1)=(x+b)+1 by omega,Se,e,ih];rw[show b+(t+1)=(b+1)+t by omega]
 have g (t b:H):(Z6 M)^[t+1] (c .ky x b t q)=c .aF x (b+t) 0 (q+1):=by induction t generalizing b with|zero=>simpa using f b|succ t ih=>rw[Se,h,ih];rw[show b+1+t=b+(t+1)by omega]
 change (Z6 M)^[2*d+2] (c .jI (x+d) d 0 q)=c .aF x d 0 (q+1);rw[show 2*d+2=(d+1)+(d+1)by omega,Sf,i];simpa using g d 0
include P in lemma qS (x d q:H):(Z6 M)^[2*min x d+2] (Z7 (F .aF) (a5 p T x d 0 q))=Z7 (F (jC (compare x d))) (a5 p T x d 0 q):=by exact d3.g2 M (hV p) (F .aF) (fun o=>F (.aJ o)) (fun o=>F (jC o)) (P .aF (by decide)) (fun o=>P (.aJ o) (by simp)) _ x d (by simp[a5,hV]) (by simp[a5,hV]) (by simp[a5,hV,W])
include P in lemma kH (d r:H)(c:r<d)(b q:H):(Z6 M)^[b*(4*d+4)+2*r+2] (Z7 (F .aF) (a5 p T (r+b*d) d 0 q))=Z7 (F .I) (a5 p T r d 0 (q+b)):=by induction b generalizing q with|zero=>simpa[UR c.le,Sy,c,jC]using qS M p F P T r d q|succ b ih=>
  let a:=r+b*d;have f:d<=a+d:=by omega
  have g:jC (Zo (a+d) d)=.jI:=by simp only[Sy,Zt (Nat.not_lt.mpr f)];split<;>rfl
  have e:=qS M p F P T (a+d) d q;rw[Nat.min_eq_right f,g]at e;have h:(b+1)*(4*d+4)+2*r+2=(b*(4*d+4)+2*r+2)+((2*d+2)+(2*d+2)):=by rw[SF];omega
  rw[show r+(b+1)*d=a+d by dsimp[a];rw[SF];omega,h,Sf,Sf (Z6 M) (2*d+2) (2*d+2),e,Pk M p F P T a d q];simpa[a,SH,Sk,TC]using ih (q+1)
def c5 (x d:H):=if d=0 then 1 else (x/d)*(4*d+4)+2*(x%d)+3
include P in lemma AF (x d q:H):(Z6 M)^[c5 x d] (Z7 (F .ao) (a5 p T x d 0 q))=Z7 (F .I) (a5 p T (x%d) d 0 (q+x/d)):=by cases d with|zero=>simp[c5,R,J,O,P .ao (by decide),fX,a5,Sd,E,W]|succ d=>
  have a:Z6 M (Z7 (F .ao) (a5 p T x (d+1) 0 q))=Z7 (F .aF) (a5 p T x (d+1) 0 q):=by simp[R,J,O,P .ao (by decide),fX,a5,Sd,E,W,Sg]
  have h:=kH M p F P T (d+1) (x%(d+1)) (Nat.mod_lt _ (by omega)) (x/(d+1)) q;rw[Ue (x/(d+1)) (d+1),Vl]at h;simp only[c5,Ur,Zk];rw[show (x/(d+1))*(4*(d+1)+4)+2*(x%(d+1))+3=((x/(d+1))*(4*(d+1)+4)+2*(x%(d+1))+2)+1 by omega,Se,a];exact h
lemma h8 (x d:H):c5 x d<=8*x+3:=by
  by_cases a:d=0;·simp[c5,a]
  ·rw[c5,Zt a];have b:=Vl x d;have c:=Vj x d;rw[show x/d*(4*d+4)+2*(x%d)+3=4*(d*(x/d))+4*(x/d)+2*(x%d)+3 by ring];omega
end Caller
def uU (p:bU K)(bT:Λ):ay K Λ:=.peek (p 1) Z5 (.branch id (.peek (p 0) Z5 (.branch id (.push (p 3) Z4 (E bT)) (E bT))) (E bT))
def Q (d r:H):H:=if d=0∨r=0 then 0 else 1
lemma Ft (x d:H):(x+d-1)/d=x/d+Q d (x%d):=by
 by_cases a:d=0;·simp[a,Q]
 have c:0<d:=Sm a;have e:=Vl x d;rw[Ue d (x/d)]at e;have f:=Nat.mod_lt x c;apply Nat.div_eq_of_lt_le<;>by_cases b:x%d=0<;>simp[Q,a,b,Us]<;>omega
lemma N4 (M:Λ->ay K Λ)(p:bU K)(b bT:Λ)(c:M b=uU p bT)(a:AW K)(r d q:H):Z6 M (Z7 b (a5 p a r d 0 q))=Z7 bT (a5 p a r d 0 (q+Q d r)):=by cases d<;>cases r<;>simp[R,J,O,c,uU,a5,Sd,E,W,Sg,Q]
lemma Fs (M:Λ->ay K Λ)(p:bU K)(b:G->Λ)(c:cI M p b)(bT:Λ)(e:M (b .I)=uU p bT)(a:AW K)(x d q:H):(Z6 M)^[c5 x d+1] (Z7 (b .ao) (a5 p a x d 0 q))=Z7 bT (a5 p a (x%d) d 0 (q+(x+d-1)/d)):=by rw[SB,AF M p b c a x d q,N4 M p (b .I) bT e,Ft x d,SH]
end ga
open bf (c1 ig)
namespace jx
open a7 (aQ ay)
open bf (J)
open b3 (R)
open jv (ny)
inductive bb where|a|b|k|t|num|cV|aU deriving Z0
instance:Zc bb where
 elems:={.a,.b,.k,.t,.num,.cV,.aU}
 complete x:=by cases x<;>simp
abbrev bU (K:Type):=bb↪K
inductive G where|add (di:Zb)|qv (di:Zb)|div (di:Zb)(Do:ga.G)|clear (di:Zb)|mul (di:Zb)|gO (di:Zb)|fC (di:Zb)|gP (di:Zb)|I deriving Z0,Zc
def eG (s:Zb):bb:=if s then .t else .k
def tc (s:Zb):G:=if s then .div Z1 .ao else .add Zd
def lE (s:Zb):G:=if s then .div Zd .ao else .mul Zd
def eR (s:Zb):G:=if s then .I else .mul Z1
def fq{K:Type}(p:bU K):AG K where
 Bb:=p .b
 Bg:=p .num
 B0:=p .cV
 sd:=fun h=>(by decide:bb.b≠.num) (p.ag h)
 ts:=fun h=>(by decide:bb.cV≠.b) (p.ag h)
 td:=fun h=>(by decide:bb.cV≠.num) (p.ag h)
def ek{K:Type}(p:bU K):c1 K where
 toAG:=fq p
 ee:=p .k
 aU:=p .aU
 l8:=fun h=>(by decide:bb.k≠.aU) (p.ag h)
 js:=⟨fun h=>(by decide:bb.k≠.b) (p.ag h),fun h=>(by decide:bb.k≠.num) (p.ag h),fun h=>(by decide:bb.k≠.cV) (p.ag h)⟩
 jm:=⟨fun h=>(by decide:bb.aU≠.b) (p.ag h),fun h=>(by decide:bb.aU≠.num) (p.ag h),fun h=>(by decide:bb.aU≠.cV) (p.ag h)⟩
private def q4 (s:Zb):Z 4↪bb:=⟨![.num,.a,.cV,eG s],by cases s<;>decide⟩
def jK{K:Type}(p:bU K)(s:Zb):=(q4 s).trans p
variable{K Λ:Type}[Z0 K]
def ax (p:bU K)(a:G->Λ):G->ay K Λ| .add s=>cJ (fq p) (a (.add s)) (a (.qv s))| .qv s=>bB (p .cV) (p .b) (a (.qv s)) (a (tc s))|.mul s=>ig (ek p) (a (.gO s)) (a (.gP s))| .gO s=>cJ (fq p) (a (.gO s)) (a (.fC s))|.fC s=>bB (p .cV) (p .b) (a (.fC s)) (a (.mul s))| .gP s=>bB (p .aU) (p .k) (a (.gP s)) (a (lE s))| .div s .I=>ga.uU (jK p s) (a (.clear s))|.div s l=>ga.fX (jK p s) (fun j=>a (.div s j)) l| .clear s=>.pop (p .num) Z5 (.branch id (E (a (.clear s))) (.push (p (eG s)) Z4 (E (a (eR s)))))|.I=>Zl
def cI (M:Λ->ay K Λ)(p:bU K)(a:G->Λ):Prop:=∀l,l≠.I->M (a l)=ax p a l
def U (p:bU K)(c:AW K)(a b k t x:H)(z:K):S:=if z=p .a then W a else if z=p .b then W b else if z=p .k then W k else if z=p .t then W t else if z=p .num then W x else if z=p .cV∨z=p .aU then[]else c z
lemma qG (p:bU K){f g:AW K}(a:∀s,f (p s)=g (p s))(b:∀z,(∀s,z≠p s)->f z=g z):f=g:=by
  funext z;by_cases h:∃s,z=p s;·obtain⟨s,rfl⟩:=h;exact a s
  ·exact b z (fun s he=>h ⟨s,he⟩)
private lemma s8 (p:bU K)(c:AW K)(a b k t x:H):(fq p).aq (U p c a b k t 0) (W b) (W x) []=U p c a b k t x:=by
  apply qG p;·intro s;cases s<;>simp[AG.aq,fq,bI,U,Sb]
  ·intro z hz;simp[AG.aq,fq,bI,U,Sb,hz]
private lemma uz (p:bU K)(c:AW K)(a b k t x:H):(ek p).aq (U p c a b k t 0) (W b) (W x) [] (W k) []=U p c a b k t x:=by
  apply qG p;·intro s;cases s<;>simp[c1.aq,AG.aq,fq,ek,bI,U,Sb]
  ·intro z hz;simp[c1.aq,AG.aq,fq,ek,bI,U,Sb,hz]
def eD (s:Zb)(p:bU K)(c:AW K)(a b q d x:H):=if s then U p c a b d q x else U p c a b q d x
lemma Hm (s:Zb)(p:bU K)(c:AW K)(a b q d x:H):ga.a5 (jK p s) (eD s p c a b 0 d 0) x a 0 q=eD s p c a b q d x:=by
  apply qG p;·intro j;cases s<;>cases j<;>simp[ga.a5,jK,q4,eG,f8.aq,bI,eD,U,W]
  ·intro z hz;cases s<;>simp[ga.a5,jK,q4,eG,f8.aq,bI,eD,U,hz]
lemma Cc (s:Zb)(p:bU K)(c:AW K)(a b q h x y:H):Sb (eD s p c a b q h x) (p .num) (W y)=eD s p c a b q h y:=by
  apply qG p;·intro j;cases s<;>cases j<;>simp[eD,U,Sb]
  ·intro z hz;cases s<;>simp[eD,U,Sb,hz]
lemma MZ (s:Zb)(p:bU K)(c:AW K)(a b q h x:H):Sb (eD s p c a b q h x) (p (eG s)) (W (q+1))=eD s p c a b (q+1) h x:=by
  apply qG p;·intro j;cases s<;>cases j<;>simp[eD,U,eG,Sb]
  ·intro z hz;cases s<;>simp[eD,U,eG,Sb,hz]
variable (M:Λ->ay K Λ)(p:bU K)(F:G->Λ)(P:cI M p F)(T:AW K)
include P in lemma zG (s:Zb)(a b k t x:H):(Z6 M)^[2*b+2] (Z7 (F (.add s)) (U p T a b k t x))=Z7 (F (tc s)) (U p T a b k t (x+b)):=by simpa only[s8]using bf.ke M (fq p) (F (.add s)) (F (.qv s)) (F (tc s)) (P (.add s) (by simp)) (P (.qv s) (by simp)) (U p T a b k t 0) b x
include P in lemma B6 (s:Zb)(a b k t x:H):(Z6 M)^[k*(2*b+4)+2] (Z7 (F (.mul s)) (U p T a b k t x))=Z7 (F (lE s)) (U p T a b k t (x+k*b)):=by simpa only[uz]using bf.n1 M (ek p) (F (.mul s)) (F (.gO s)) (F (.fC s)) (F (.gP s)) (F (lE s)) (P (.mul s) (by simp)) (P (.gO s) (by simp)) (P (.fC s) (by simp)) (P (.gP s) (by simp)) (U p T a b k t 0) b k x
include P in private lemma mB (s:Zb)(a b q c x:H):(Z6 M)^[x+1] (Z7 (F (.clear s)) (eD s p T a b q c x))=Z7 (F (eR s)) (eD s p T a b (q+1) c 0):=by
 have d (v:H):eD s p T a b q c v (p .num)=W v:=by cases s<;>simp[eD,U]
 have e (v:H):eD s p T a b q c v (p (eG s))=W q:=by cases s<;>simp[eD,U,eG]
 induction x with|zero=>simp only[Z7,Z6,Si,SO,R,Tn,J,O,P (.clear s) (by simp),ax,Sd,d,E];change Y (⟨Y (F (eR s)),Z1,Sb (Sb (eD s p T a b q c 0) (p .num) (W 0)) (p (eG s)) (aL::(Sb (eD s p T a b q c 0) (p .num) (W 0) (p (eG s))))⟩:cy.sS K Λ)=_;rw[Cc,e,show aL::W q=W (q+1)from (Sg).symm,MZ]|succ x ih=>
  have h:Z6 M (Z7 (F (.clear s)) (eD s p T a b q c (x+1)))=Z7 (F (.clear s)) (eD s p T a b q c x):=by simp only[Z7,Z6,R,Tn,J,O,P (.clear s) (by simp),ax,Sd,d,E];change Z7 (F (.clear s)) (Sb (eD s p T a b q c (x+1)) (p .num) (W x))=_;rw[Cc];rfl
  rw[Se,h,ih]
def m8 (x a:H):=(x%a+1)+(ga.c5 x a+1)
include P in lemma CO (s:Zb)(a b c x:H):(Z6 M)^[m8 x a] (Z7 (F (.div s .ao)) (eD s p T a b 0 c x))=Z7 (F (eR s)) (eD s p T a b (ny x a+1) c 0):=by
 have e:ga.cI M (jK p s) (fun l=>F (.div s l)):=by intro l hl;cases l<;>first|exact P (.div s _) (by simp)| contradiction
 have d:=ga.Fs M (jK p s) (fun l=>F (.div s l)) e (F (.clear s)) (P (.div s .I) (by simp)) (eD s p T a b 0 c 0) x a 0;simp only[Hm,Si]at d;rw[m8,Sf,d];exact mB M p F P T s a b (ny x a) c (x%a)
def bt (a b:H):=let k:=dJ a b
 2*(2*b+2)+m8 (2*b) a+2*(k*(2*b+4)+2)+m8 (2*k*b) a
lemma sO{α:Type}{f:α->α}{i j:H}{u v w:α}(first:f^[i] u=v)(a:f^[j] v=w):f^[j+i] u=w:=by rw[Sf,first,a]
include P in lemma wz (a b:H):(Z6 M)^[bt a b] (Z7 (F (.add false)) (U p T a b 0 0 0))=Z7 (F .I) (U p T a b (dJ a b) (eH a b) 0):=by
 let k:=dJ a b;have g:=zG M p F P T Z1 a b 0 0 0;have h:=zG M p F P T Zd a b 0 0 b;have c:=CO M p F P T Z1 a b 0 (2*b);have f:=B6 M p F P T Z1 a b k 0 0;have d:=B6 M p F P T Zd a b k 0 (k*b);have e:=CO M p F P T Zd a b k (2*k*b);simp only[tc,lE,eR,eD,SC,Zk,Zp,Si,<-two_mul,<-Ux]at g h f d c e;have i:bt a b=m8 (2*k*b) a+((k*(2*b+4)+2)+((k*(2*b+4)+2)+(m8 (2*b) a+((2*b+2)+(2*b+2))))):=by dsimp only[bt,k];ring
 rw[i];exact sO (sO (sO (sO (sO g h) c) f) d) e
def bH (a b:H):=let k:=dJ a b
 2*(2*b+2)+(9*(2*b)+5)+2*(k*(2*b+4)+2)+(9*(2*k*b)+5)
lemma mb (a b:H):bt a b<=bH a b:=by
 have h (x:H):m8 x a<=9*x+5:=by have:=ga.h8 x a;have:=Nat.mod_le x a;unfold m8;omega
 have:=h (2*b);have:=h (2*dJ a b*b);dsimp only[bt,bH];omega
end jx
namespace fS
open a7 (aQ ay)
open bf (J)
abbrev DT:=e6.B
abbrev B:=DT⊕Z 6
abbrev zb:=hJ.G 21
abbrev y8:=jx.G
abbrev aN:=zb⊕y8
abbrev G:=e6.G⊕aN
abbrev iy:y8->G:=fun l=>Tg (Tg l)
abbrev aH:aN:=Z9 (.hZ false .aA)
def iY:zb->G|.I=>iy (.add Z1)|l=>Tg (Z9 l)
def He:hJ.B 6->B|Z9 (.Ej false)=>Z9 e6.mT|Z9 (.Ej true)=>Z9 e6.mH|Z9 (.AU false)=>Tg 0| Z9 (.AU true)=>Tg 1|Z9 .dG=>Tg 2| Z9 .B0=>Z9 (Y none)|Tg i=>match i.1 with|0=>Z9 none|1=>Z9 e6.k9|2=>Z9 e6.iZ|3=>Tg 3|4=>Tg 4|_=>Tg 5
def Hf:B->hJ.B 6
 | Z9 none=>Tg 0|Z9 (Y none)=>Z9 .B0| Z9 (Y (Y i))=>match i.1 with|0=>Tg 1|1=>Tg 2|2=>Z9 (.Ej false)|_=>Z9 (.Ej true)
 |Tg i=>match i.1 with|0=>Z9 (.AU false)|1=>Z9 (.AU true)|2=>Z9 .dG|3=>Tg 3|4=>Tg 4|_=>Tg 5
def mI:hJ.B 6≃B where
 toFun:=He
 invFun:=Hf
 left_inv:=by decide
 right_inv:=by decide
def D1:jx.bb->B|.a=>Tg 0|.b=>Tg 1|.k=>Tg 3|.t=>Tg 4|.num=>Tg 2|.cV=>Z9 (Y none)|.aU=>Tg 5
def s6:jx.bU B:=⟨D1,by decide⟩
def g7:aN->ay B G|Z9 s=>bW.bd mI iY (hJ.N hJ.jJ 6 s)|Tg s=>jx.ax s6 iy s
abbrev N:=qn.qR aH g7
abbrev aC:FinTM2:=qn.qQ aH g7
def U (c:S)(n a b x y k t:H):AW B:=Wj (e6.aG .kg c [] n a b).stk (fun i=>match i.1 with|0=>W x|1=>W y|3=>W k|4=>W t|_=>[])
def aG (d:G)(c:S)(n a b x y k t:H):aC.Cfg:=J d (U c n a b x y k t)
def r7 (a:S)(n k t:H)(i:Z 6):S:=match i.1 with|0=>W n|1=>a|3=>W k|4=>W t|_=>[]
lemma Az (c:S)(n a b x y k t:H):hJ.U a b x y (r7 c n k t)∘mI.symm=U c n a b x y k t:=by
  funext i;rcases i with i|j
  · rcases i with _|(_|j);·rfl
    ·rfl
    ·fin_cases j<;>rfl
  ·fin_cases j<;>rfl
lemma zD (c:S)(n a b x y k t:H):jx.U s6 (U c n a b x y 0 0) x y k t 0=U c n a b x y k t:=by
  funext i;rcases i with i|j
  · rcases i with _|(_|j);·rfl
    ·rfl
    ·fin_cases j<;>rfl
  ·fin_cases j<;>rfl
def Hh (c:S)(n a b:H):Sa aC.af (aG (iY (.hZ Z1 .aA)) c n a b 0 0 0 0) (Y (aG (iy (.add Z1)) c n a b (dz a) (dy b) 0 0)) (hJ.ba hJ.jJ a b):=by
 have d:∀s,s≠.I->N (iY s)=bW.bd mI iY (hJ.N hJ.jJ 6 s):=by intro s hs;cases s with|hZ b s=>rfl|b8 i b=>rfl|I=>exact Ui (hs rfl)
 have h:=hJ.Fa mI N iY d a b (r7 c n 0 0);rw[Az,Az]at h;exact h
lemma D3 (c:S)(n a b x y:H):(b3.R aC.af)^[jx.bt x y] (Y (aG (iy (.add Z1)) c n a b x y 0 0))=Y (aG (iy .I) c n a b x y (dJ x y) (eH x y)):=by
 have d:jx.cI N s6 iy:=by intro l _;rfl
 have h:=jx.wz N s6 iy d (U c n a b x y 0 0) x y;rw[zD,zD]at h;exact h
lemma Jp (c:S)(n a b:H):dV.fB (qn.aP aH) (fun _:Z 6=>[]) (e6.aG .kg c [] n a b)=aG (iY (.hZ Z1 .aA)) c n a b 0 0 0 0:=by
 unfold dV.fB aG J;congr 1;funext k;rcases k with k|i;·rfl
 ·fin_cases i<;>rfl
def pK (a b:H):=hJ.ba hJ.jJ a b+jx.bH (dz a) (dy b)
noncomputable def Mr (a b:H){n:H}(d:Bo n):Sa aC.af (Zn aC (bX.aE a b d)) (Y (aG (iy .I) (bX.aS d) n a b (dz a) (dy b) (dJ (dz a) (dy b)) (eH (dz a) (dy b)))) (8*(bX.aE a b d).Ao+4*(a+b)+pK a b):=by let c:=bX.aS d;let h₁:Sa aC.af (Zn aC (bX.aE a b d)) (Y (aG (iY (.hZ Z1 .aA)) c n a b 0 0 0 0)) ((oG.nW a b).eval (bX.aE a b d).Ao):=Eq.mp (congrArg (fun HO:aC.Cfg=>Sa aC.af (Zn aC (bX.aE a b d)) (Y HO) ((oG.nW a b).eval (bX.aE a b d).Ao)) (Jp c n a b)) (qn.Jq aH g7 a b d);let h₂:=Hh c n a b;let h₃:Sa aC.af (aG (iy (.add Z1)) c n a b (dz a) (dy b) 0 0) (Y (aG (iy .I) c n a b (dz a) (dy b) (dJ (dz a) (dy b)) (eH (dz a) (dy b)))) (jx.bH (dz a) (dy b)):=⟨⟨_,D3 c n a b (dz a) (dy b)⟩,jx.mb _ _⟩;have h:=Sp aC.af _ _ _ _ _ (Sp aC.af _ _ _ _ _ h₁ h₂) h₃;refine{h with steps_le_m:=h.steps_le_m.trans ?_};simp only[oG.nW,Tc,TQ,TF,TR,pK];omega
end fS
namespace d1
open a7 (aQ ay)
open bf (J)
open b3 (R)
variable{K L X:Type}[Z0 K]
def dA (b:K)(a bT:L):ay K L:=.pop b Z5 (.branch id (E a) (E bT))
def aq (b:K)(a:X->AW K)(n:H)(x:X):AW K:=Sb (a x) b (W n)
section Controller
variable (M:L->ay K L)(aX:K)(bE bn bT:L)(ax:M bE=dA aX bn bT)(U:X->AW K)
include ax in lemma os (x:X):O M (J bE (aq aX U 0 x))=Z7 bT (aq aX U 0 x):=by simp[J,O,ax,dA,E,Sd,aq,W]
include ax in lemma ma (n:H)(x:X):O M (J bE (aq aX U (n+1) x))=Z7 bn (aq aX U n x):=by simp[J,O,ax,dA,E,Sd,aq,W,Sg]
end Controller
def b7 (a:H->X->X):H->X->X|0,x=>x|n+1,x=>b7 a n (a n x)
section Execution
variable (M:L->ay K L)(aX:K)(bE bn bT:L)(ax:M bE=dA aX bn bT)(U:X->AW K)(cO:H->X->X)
end Execution
section Checkpoints
variable (M:L->ay K L)(aX:K)(bE bn bT:L)(ax:M bE=dA aX bn bT)(U:X->AW K)(cO:H->X->X)(steps:H->X->H)(Qz:∀i x,(Z6 M)^[steps i x] (Z7 bn (aq aX U i x))=Z7 bE (aq aX U i (cO i x)))
end Checkpoints
namespace DV
end DV
end d1
namespace fQ
open a7 (aQ ay)
open bf (J)
open bJ (a0)
open b3 (R)
open d1 (dA b7)
abbrev bU (K:Type):=Z 6↪K
variable{K L:Type}[Z0 K]
def U (p:bU K)(b:AW K)(n u v a:H)(c:S)(k:K):=if k=p 0 then W n else if k=p 1 then W u else if k=p 2 then W v else if k=p 3 then[]else if k=p 4 then W a else if k=p 5 then c else b k
def Bg (a:Zb):Z 6:=if a then 1 else 2
def bY (p:bU K)(a:Zb):AG K where
 Bb:=p 0
 Bg:=p (Bg a)
 B0:=p 3
 sd:=p.ag.ne (by cases a<;>decide)
 ts:=p.ag.ne (by decide)
 td:=p.ag.ne (by cases a<;>decide)
inductive aN where|ao|g9|cH|fD|kI|dL|fZ|bA|I deriving Z0
instance:Zc aN where
 elems:={.ao,.g9,.cH,.fD,.kI,.dL,.fZ,.bA,.I}
 complete x:=by cases x<;>simp
def ax (p:bU K)(a:aN->L)(b:L):aN->ay K L| .ao=>cJ (bY p Zd) (a .ao) (a .g9)| .g9=>bB (p 3) (p 0) (a .g9) (a .cH)| .cH=>dA (p 1) (a .fD) (a .I)|.fD=>cJ (bY p Z1) (a .fD) (a .kI)| .kI=>bB (p 3) (p 0) (a .kI) (a .dL)|.dL=>dA (p 2) b (a .fZ)| .fZ=>.push (p 5) Z3 (E (a .bA))|.bA=>bB (p 4) (p 5) (a .bA) (a .cH)|.I=>Zl
def cI (M:L->ay K L)(p:bU K)(a:aN->L)(b:L):=∀s,s≠.I->M (a s)=ax p a b s
variable (M:L->ay K L)(p:bU K)(F:aN->L)(aK:L)(P:cI M p F aK)(T:AW K)
private lemma sG (n u v a i:H)(b:S):Sb (U p T n u v a b) (p 1) (W i)=U p T n i v a b:=by funext k;by_cases c:k=p 1<;>simp[U,Sb,c]
lemma Dd (n u v a j:H)(b:S):Sb (U p T n u v a b) (p 2) (W j)=U p T n u j a b:=by funext k;by_cases c:k=p 2<;>simp[U,Sb,c]
lemma C8 (n u v a b:H)(c:S):Sb (U p T n u v a c) (p 4) (W b)=U p T n u v b c:=by funext k;by_cases d:k=p 4<;>simp[U,Sb,d]
lemma De (n u v a:H)(w z:S):Sb (U p T n u v a w) (p 5) z=U p T n u v a z:=by funext k;by_cases b:k=p 5<;>simp[U,Sb,b]
lemma Ga (n v a i:H)(b:S):(bY p Zd).aq (U p T n 0 v a b) (W n) (W i) []=U p T n i v a b:=by
 funext k;by_cases h₃:k=p 3;·subst k;simp[AG.aq,bY,Bg,bI,U]
 by_cases h₀:k=p 0<;>by_cases h₁:k=p 1<;>simp_all[AG.aq,bY,Bg,bI,Sb,U]
lemma Gf (n u a j:H)(b:S):(bY p Z1).aq (U p T n u 0 a b) (W n) (W j) []=U p T n u j a b:=by
 funext k;by_cases h₃:k=p 3;·subst k;simp[AG.aq,bY,Bg,bI,U]
 by_cases h₀:k=p 0<;>by_cases h₂:k=p 2<;>simp_all[AG.aq,bY,Bg,bI,Sb,U]
include P in lemma rx (n:H)(w:S):(Z6 M)^[2*n+2] (Z7 (F .ao) (U p T n 0 0 0 w))=Z7 (F .cH) (U p T n n 0 0 w):=by have h:=bf.ke M (bY p Zd) (F .ao) (F .g9) (F .cH) (P .ao (by decide)) (P .g9 (by decide)) (U p T n 0 0 0 w) n 0;rwa[Si,Ga,Ga]at h
include P in lemma OM (n u:H)(w:S):(Z6 M)^[2*n+2] (Z7 (F .fD) (U p T n u 0 0 w))=Z7 (F .dL) (U p T n u n 0 w):=by have h:=bf.ke M (bY p Z1) (F .fD) (F .kI) (F .dL) (P .fD (by decide)) (P .kI (by decide)) (U p T n u 0 0 w) n 0;rwa[Si,Gf,Gf]at h
include P in lemma q8 (n u a:H)(w:S):(Z6 M)^[a+2] (Z7 (F .fZ) (U p T n u 0 a w))=Z7 (F .cH) (U p T n u 0 0 (a0 a++w)):=by
 let c:=fun l b z=>Z7 (F l) (U p T n u 0 b z);have h:Z6 M (c .fZ a w)=c .bA a (.comma::w):=by
  have d:U p T n u 0 a w (p 5)=w:=by simp[U]
  simp[c,R,J,O,P .fZ (by decide),ax,Sd,E,d,De]
 have i (b:H)(z:S):Z6 M (c .bA (b+1) z)=c .bA b (aL::z):=by
  have j:U p T n u 0 (b+1) z (p 4)=aL::W b:=by simp[U,W,Sg]
  have d:U p T n u 0 (b+1) z (p 5)=z:=by simp[U]
  simp[c,R,J,O,P .bA (by decide),ax,bB,a7.de,Sd,E,j,C8,De,d]
 have f (z:S):Z6 M (c .bA 0 z)=c .cH 0 z:=by
  have d:U p T n u 0 0 z (p 4)=[]:=by simp[U,W]
  have e:Sb (U p T n u 0 0 z) (p 4) []=U p T n u 0 0 z:=C8 p T n u 0 0 0 z;simp[c,R,J,O,P .bA (by decide),ax,bB,a7.de,Sd,E,d,e]
 have g (b:H)(z:S):(Z6 M)^[b+1] (c .bA b z)=c .cH 0 (W b++z):=by induction b generalizing z with|zero=>simpa[W]using f z|succ b ih=>rw[Se,i,ih];simp[W,SE,Sh]
 change (Z6 M)^[a+2] (c .fZ a w)=c .cH 0 (a0 a++w);rw[Se,h,g];simp[a0,Sh]
private lemma qZ{A X:Type}(f:A->A)(b d:H->X->A)(e:X->A)(c:H->H)(g:H->X->X)(h:H)(j:∀x,f (b 0 x)=e x)(l:∀i x,f (b (i+1) x)=d i x)(m:∀i<h,∀x,f^[c i] (d i x)=b i (g i x))(a:H)(n:a<=h)(x:X):f^[a+1+((Sx a).M c).H0] (b a x)=e (b7 g a x):=by induction a generalizing x with|zero=>simpa[b7]using j x|succ a ih=>
  have k:a+1+1+((Sx (a+1)).M c).H0=(a+1+((Sx a).M c).H0)+(c a+1):=by simp[Tj];omega
  rw[k,Sf,Se f (c a),l,m a (by omega),ih (by omega),b7]
def aZ (n:H)(a:H->H->H)(u:H):=((Sx n).M (a u)).H0
def uj (n:H)(a:H->H->H)(u:H):=n+1+((Sx n).M (a u)).H0
def pS (n:H)(b a:H->H->H)(u:H):=(2*n+2)+uj n b u+(aZ n a u+2)
def rZ (n:H)(b a:H->H->H):=(2*n+2)+(n+1+((Sx n).M (pS n b a)).H0)
lemma Ie (c:H->H)(n a:H):b7 (fun i b=>b+c i) n a=a+((Sx n).M c).H0:=by induction n generalizing a with|zero=>simp[b7]|succ n ih=>simp[b7,ih,Tj];omega
lemma If (a:H->H)(n:H)(w:S):b7 (fun i z=>a0 (a i)++z) n w=V ((Sx n).M a)++w:=by induction n generalizing w with|zero=>simp[b7]|succ n ih=>simp[b7,ih,Tj,Sh]
private abbrev a4:=@dw.a4
include P in lemma Cn (n:H)(f b:H->H->H)(k:∀u<n,∀v<n,∀a w,(Z6 M)^[f u v] (Z7 aK (U p T n u v a w))=Z7 (F .dL) (U p T n u v (a+b u v) w))(w:S):(Z6 M)^[rZ n f b] (Z7 (F .ao) (U p T n 0 0 0 w))=Z7 (F .I) (U p T n 0 0 0 (V ((Sx n).M (aZ n b))++w)):=by
 let c:=fun (l:L)u v a z=>Z7 l (U p T n u v a z);have j (u:H)(hu:u<n)(z:S):(Z6 M)^[uj n f u] (c (F .dL) u n 0 z)=
   c (F .fZ) u 0 (aZ n b u) z:=by have h:=qZ (Z6 M) (fun v a=>c (F .dL) u v a z) (fun v a=>c aK u v a z) (fun a=>c (F .fZ) u 0 a z) (f u) (fun v a=>a+b u v) n (fun a=>by
    have e:U p T n u 0 a z (p 2)=[]:=by simp[U,W]
    have d:Sb (U p T n u 0 a z) (p 2) []=U p T n u 0 a z:=Dd p T n u 0 a 0 z;simp[c,R,J,O,P .dL (by decide),ax,dA,Sd,E,e,d]) (fun v a=>by
    have e:U p T n u (v+1) a z (p 2)=aL::W v:=by simp[U,W,Sg]
    simp[c,R,J,O,P .dL (by decide),ax,dA,Sd,E,e,Dd]) (fun v hv a=>k u hu v hv a z) n Zf 0;simpa only[uj,aZ,Ie,Si]using h
 have i (u:H)(hu:u<n)(z:S):(Z6 M)^[pS n f b u] (c (F .fD) u 0 0 z)=c (F .cH) u 0 0 (a0 (aZ n b u)++z):=a4 (a4 (OM M p F aK P T n u z) (j u hu z)) (q8 M p F aK P T n u _ z);have g:=qZ (Z6 M) (fun u z=>c (F .cH) u 0 0 z) (fun u z=>c (F .fD) u 0 0 z) (fun z=>c (F .I) 0 0 0 z) (pS n f b) (fun u z=>a0 (aZ n b u)++z) n (fun z=>by
   have e:U p T n 0 0 0 z (p 1)=[]:=by simp[U,W]
   have d:Sb (U p T n 0 0 0 z) (p 1) []=U p T n 0 0 0 z:=sG p T n 0 0 0 0 z;simp[c,R,J,O,P .cH (by decide),ax,dA,Sd,E,e,d]) (fun u z=>by
   have e:U p T n (u+1) 0 0 z (p 1)=aL::W u:=by simp[U,W,Sg]
   simp[c,R,J,O,P .cH (by decide),ax,dA,Sd,E,e,sG]) i n Zf w;rw[If]at g;exact a4 (rx M p F aK P T n w) g
lemma vc (f:H->H)(n b:H)(h:∀i<n,f i≤b):((Sx n).M f).H0<=n*b:=by induction n with|zero=>simp|succ n ih=>simp only[Tj,TO,UU,Vm,List.sum_singleton,SF];exact SJ (ih (fun i hi=>h i (by omega))) (h n (by omega))
lemma Cm (n:H)(b a:H->H->H)(Ap:H)(d:∀u<n,∀v<n,b u v≤Ap)(e:∀u<n,∀v<n,a u v≤1):rZ n b a<=n^2*Ap+4*n^2+8*n+3:=by
 have c (u:H)(hu:u<n):pS n b a u<=n*Ap+4*n+5:=by have h₁:=vc (b u) n Ap (d u hu);have h₂:=vc (a u) n 1 (e u hu);simp only[Vq]at h₂;unfold pS uj aZ;omega
 have h:=vc (pS n b a) n (n*Ap+4*n+5) c;calc rZ n b a<=(2*n+2)+(n+1+n*(n*Ap+4*n+5)):=SU (SU h _) _
  _=n^2*Ap+4*n^2+8*n+3:=by ring
end fQ
namespace b5
open a7 (aQ ay)
open bf (J)
open b3 (R)
inductive bb where|cD|bm|cV|aO|aD|Br|cz|kG deriving Z0
instance:Zc bb where
 elems:={.cD,.bm,.cV,.aO,.aD,.Br,.cz,.kG}
 complete x:=by cases x<;>simp
abbrev B (m:H):=bb⊕Z m
inductive G where|aA|c4|ie|gO|fC|gP|dR|aJ|eN|I deriving Z0
instance:Zc G where
 elems:={.aA,.c4,.ie,.gO,.fC,.gP,.dR,.aJ,.eN,.I}
 complete x:=by cases x<;>simp
def bY (m:H):AG (B m)where
 Bb:=Z9 .cz
 Bg:=Z9 .cD
 B0:=Z9 .cV
 sd:=by simp
 ts:=by simp
 td:=by simp
def ek (m:H):c1 (B m)where
 Bb:=Z9 .aD
 ee:=Z9 .Br
 Bg:=Z9 .cD
 B0:=Z9 .cV
 aU:=Z9 .kG
 sd:=by simp
 ts:=by simp
 td:=by simp
 l8:=by simp
 js:=by simp
 jm:=by simp
def CH:Z 4->bb:=![.cD,.bm,.cV,.aO]
def gS (m:H):f8.bU (B m)where
 toFun i:=Z9 (CH i)
 inj':=fun i j h=>by
  have a:TL CH:=by decide
  exact a (Sum.inl.inj h)
def bR{K b:Type}(a:K)(c d:b):ay K b:=.pop a Z5 (.branch id (E c) (E d))
def N (m:H):G->ay (B m) G| .aA=>cJ (bY m) .aA .c4|.c4=>bB (bY m).B0 (bY m).Bb .c4 .ie| .ie=>ig (ek m) .gO .gP|.gO=>cJ (ek m).toAG .gO .fC| .fC=>bB (ek m).B0 (ek m).Bb .fC .ie| .gP=>bB (ek m).aU (ek m).ee .gP .dR|.dR=>f8.dB (gS m) .dR .aJ| .aJ=>f8.de (gS m) .aJ .eN|.eN=>bR (Z9 .cD) .eN .I|.I=>Zl
def aC (m:H):FinTM2:=Z8 (N m) (Z9 .bm) (Z9 .aO) .aA
def U{m:H}(n u v a:H)(c b:S)(d:AW (Z m)):AW (B m)|Z9 .cD=>W a| Z9 .bm=>c| Z9 .cV|Z9 .kG=>[]|Z9 .aO=>b| Z9 .aD=>W n|Z9 .Br=>W u| Z9 .cz=>W v|Tg i=>d i
def aG{m:H}(l:G)(n u v a:H)(b c:S)(d:AW (Z m)):(aC m).Cfg:=J l (U n u v a b c d)
variable{m:H}
lemma Ah (n u v a:H)(c b:S)(d:AW (Z m)):(bY m).aq (U n u v 0 c b d) (W v) (W a) []=U n u v a c b d:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
private lemma uz (n u v a:H)(c b:S)(d:AW (Z m)):(ek m).aq (U n u v 0 c b d) (W n) (W a) [] (W u) []=U n u v a c b d:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
private lemma sf (n u v a:H)(c b:S)(d:AW (Z m)):f8.aq (gS m) (U n u v 0 [] [] d) (W a) c [] b=U n u v a c b d:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
lemma Gx (n u v:H)(b a:S)(c:AW (Z m)):(R (aC m).af)^[2*v+2] (Y (aG .aA n u v 0 b a c))=Y (aG .ie n u v v b a c):=by have h:=bf.ke (N m) (bY m) .aA .c4 .ie rfl rfl (U n u v 0 b a c) v 0;rw[Si,Ah,Ah]at h;exact h
lemma cD (n u v:H)(b a:S)(c:AW (Z m)):(R (aC m).af)^[u*(2*n+4)+2] (Y (aG .ie n u v v b a c))=Y (aG .dR n u v (u*n+v) b a c):=by have h:=bf.n1 (N m) (ek m) .ie .gO .fC .gP .dR rfl rfl rfl rfl (U n u v 0 b a c) n u v;rw[uz,uz,Sk v (u*n)]at h;exact h
lemma Nm{n:H}(a:Bo n)(u v:Z n)(b:S)(c:AW (Z m)):(R (aC m).af)^[2*(u.1*n+v.1)+2] (Y (aG .dR n u v (u.1*n+v.1) (bX.aS a) b c))=Y (aG .eN n u v (u.1*n+v.1) (bX.aS a) (Zw (a u v)::b) c):=by have h:=f8.Lu (N m) (gS m) .dR .aJ .eN rfl rfl (U n u v 0 [] [] c) a u v b;rw[sf,sf]at h;exact h
lemma Kn{n:H}(a:Bo n)(u v:Z n)(b:S)(c:AW (Z m)):(R (aC m).af)^[4*(u.1*n+v.1)+4*u.1+6] (Y (aG .aA n u v 0 (bX.aS a) b c))=Y (aG .eN n u v (u.1*n+v.1) (bX.aS a) (Zw (a u v)::b) c):=by
 have d:4*(u.1*n+v.1)+4*u.1+6=(2*(u.1*n+v.1)+2)+((u.1*(2*n+4)+2)+(2*v.1+2)):=by ring
 rw[d,Sf,Sf _ (u.1*(2*n+4)+2) (2*v.1+2),Gx,cD,Nm]
lemma z7 (n u v a w:H)(b c:S)(d:AW (Z m)):Sb (U n u v a b c d) (Z9 .cD) (W w)=U n u v w b c d:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
private lemma wK (n u v a:H)(b c:S)(d:AW (Z m)):(R (aC m).af)^[a+1] (Y (aG .eN n u v a b c d))=Y (aG .I n u v 0 b c d):=by
 have e (a:H):(aC m).af (aG .eN n u v (a+1) b c d)=Y (aG .eN n u v a b c d):=by change Y (Sd (bR (Z9 .cD:B m) G.eN .I) Z1 (U n u v (a+1) b c d))=_;simp only[bR,Sd,E];change Y (⟨Y G.eN,Z1,Sb (U n u v (a+1) b c d) (Z9 .cD) (W a)⟩:(aC m).Cfg)=_;exact congrArg (fun s=>Z7 G.eN s) (z7 n u v (a+1) a b c d)
 induction a with|zero=>change (aC m).af (aG .eN n u v 0 b c d)=_;change Y (⟨Y G.I,Z1,Sb (U n u v 0 b c d) (Z9 .cD) (W 0)⟩:(aC m).Cfg)=_;exact congrArg (fun s=>Z7 G.I s) (z7 n u v 0 0 b c d)|succ a ih=>rw[Se];change (R (aC m).af)^[a+1] ((aC m).af (aG .eN n u v (a+1) b c d))=_;rw[e,ih]
lemma FR{n:H}(a:Bo n)(u v:Z n)(b:S)(c:AW (Z m)):(R (aC m).af)^[5*(u.1*n+v.1)+4*u.1+7] (Y (aG .aA n u v 0 (bX.aS a) b c))=Y (aG .I n u v 0 (bX.aS a) (Zw (a u v)::b) c):=by
 have d:5*(u.1*n+v.1)+4*u.1+7=(u.1*n+v.1+1)+(4*(u.1*n+v.1)+4*u.1+6):=by omega
 rw[d,Sf,Kn,wK]
def kU{n:H}(a:Bo n)(u v:Z n)(b:S)(c:AW (Z m)):Sa (aC m).af (aG .aA n u v 0 (bX.aS a) b c) (Y (aG .I n u v 0 (bX.aS a) (Zw (a u v)::b) c))
   (5*n^2+4*n):=by refine⟨⟨_,FR a u v b c⟩,?_⟩;change 5*(u.1*n+v.1)+4*u.1+7<=5*n^2+4*n;have d:u.1*n+v.1+1<=n*n:=calc u.1*n+v.1+1<=u.1*n+n:=by omega
  _=(u.1+1)*n:=(SF _ _).symm
  _<=n*n:=So n u.2;rw[Zy];omega
end b5
namespace dI
open ch
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
abbrev a3 (n:H):=Be n
lemma uv{α:Type*}(n:H)(f:H->α):(Sx n).M f=St (fun v:Z n=>f v.1):=by apply Tm (by simp);simp
private def count (n:H)(p:H->Zb):H:=((Sx n).M (fun u=>if p u then 1 else 0)).H0
lemma Al (n:H)(p:H->Zb):count n p=(Finset.univ.filter (fun u:Z n=>p u.1=true)).Ao:=by rw[count,uv,UZ];exact Tl _ _
def lu (n:H)(a:H->H):Bq:=(Sx n).M (fun v=>count n (fun u=>decide (a u<a v∨(a u=a v∧u<v))))
lemma DG (n:H)(a:H->H):lu n a=aB (bV.lj (fun i:Z n=>a i.1)):=by rw[lu,uv,aB];apply Zg St;funext v;rw[Al,OMA.oz.n9];apply congrArg Finset.Ao;ext u;simp only[SY,SA,true_and,decide_eq_true_eq];let w:=fun i:Z n=>a i.1;let e:=((bV.nU w).Sc (bV.tw w)).symm;change _↔e (bV.nT w u)<e (bV.nT w v);rw[e.lt_iff_lt];exact (Uy (x:=(w u,u)) (y:=(w v,v))).symm
def e9 (n:H)(b:Za Γ'):Bq:=let a:=(Sx n).M (fun v=>count n (fun u=>gI n b u v))
 lu n (bS a)
lemma zW (n:H)(a:Za Γ'):e9 n a=aB (bV.lj (bV.nQ (fun i j:Z n=>gI n a i j))):=by simp only[e9,DG,uv];congr 2;funext v;simp[bS,v.2,Al,bV.nQ]
def BE (b a:H):=if a<b then a else a+1
def fE (a b c:H):H:=if c=a then b else BE b (if c<a then c else c-1)
def er (a:Bq)(u k:H):Bq:=a.M (fE (bS a u) k)
lemma OT{n:H}(a c:Z (n+1))(j:Z n):fE a.1 c.1 (a.succAbove j).1=(c.succAbove j).1:=by
  have b (p:Z (n+1)):(p.succAbove j).1=if j.1<p.1 then j.1 else j.1+1:=by
    by_cases h:j.1<p.1;·rw[Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc<p from h),ZJ h];rfl
    ·rw[Fin.succAbove_of_le_castSucc _ _ (show p<=j.castSucc from Uq h),Zt h];rfl
  rw[b,b];unfold fE BE;split_ifs<;>omega
lemma ym{n:H}(a:a3 n)(u k:Z n):er (aB a) u.1 k.1=aB (bV.er a u k):=by rw[er,se];unfold aB;rw[Uk];apply Zg St;funext x;cases n with|zero=>exact u.elim0|succ n=>
    change fE (a u).1 k.1 (a x).1=((finSuccEquiv' k).symm ((finSuccEquiv' (a u)) (a x))).1;by_cases b:a x=a u;·simp[b,fE]
    ·obtain⟨j,hj⟩:=Tz b;rw[<-hj,finSuccEquiv'_succAbove,finSuccEquiv'_symm_some];exact OT _ _ _
def fW (n:H)(a:Bq):Za (Bq):=((Sx n)×ˢ(Sx n)).M (fun p=>er a p.1 p.2)
lemma Lr{A ah C AR an:Type*}(a:Za A)(b:Za ah)(f:A->C)(g:ah->AR)(h:C×AR->an):((a.M f)×ˢ(b.M g)).M h=(a×ˢb).M (fun p=>h (f p.1,g p.2)):=by induction a with|nil=>simp|cons x a ih=>simp[List.product_cons,Td,SI,ih]
lemma Fm{n:H}(a:a3 n):fW n (aB a)=(bV.fW a).M aB:=by
 have b:Sx n=(Sr n).M Uz:=by apply Tm (by simp);simp
 rw[fW,b,Lr];simp[bV.fW,Td,SI,ym]
lemma K3 (n:H)(a:Za Γ')(b:a3 n):ja n a (aB b)=cost (fun i j:Z n=>gI n a i j) b:=by unfold ja cost;simp only[uv,UZ,se];rw[Finset.card_eq_sum_ones];rw[<-Fintype.sum_prod_type'];simp
def gN (n:H)(b:Za Γ')(a:Bq):Zi (Bq):=let c:=ja n b a
 (fW n a).find? fun b2=>decide (ja n b b2<c)
lemma BB (n:H)(a:Za Γ')(b:a3 n):gN n a (aB b)=(bV.gN (cost (fun i j:Z n=>gI n a i j)) b).M aB:=by simp[gN,bV.gN,Fm,List.find?_map,K3]
def dX (n:H)(a:Za Γ'):H->Bq->Bq|0,aI=>aI| aX+1,aI=>match gN n a aI with|none=>aI|some better=>dX n a aX better
lemma C6 (n:H)(c:Za Γ')(a:H)(b:a3 n):dX n c a (aB b)=aB (bV.dX (cost (fun i j:Z n=>gI n c i j)) a b):=by induction a generalizing b with|zero=>rfl|succ a ih=>simp only[dX,bV.dX,BB];cases bV.gN (cost (fun i j:Z n=>gI n c i j)) b with|none=>rfl|some σ=>exact ih σ
def gq (n:H)(a:Za Γ'):Bq:=dX n a (n*n) (e9 n a)
lemma Eg (n:H)(a:Za Γ'):gq n a=bV.iB ⟨n,fun i j=>gI n a i j⟩:=by rw[gq,zW,C6];rfl
lemma Eh{n:H}(a:Bo n):gq n (fM a)=bV.iB ⟨n,a⟩:=by rw[Eg];have b:(fun i j:Z n=>gI n (fM a) i j)=a:=funext fun i=>funext fun j=>nt a i j;rw[b]
end dI
open bX (aS)
namespace dv
open a7 (aQ ay)
open bf (J)
open b3 (R)
open b5 (bb)
open fQ (aN)
abbrev B (m:H):=b5.B (m+2)
abbrev vF:=b5.G
def ix (m:H):Z 2↪Z (m+2):=Vd (by omega)
private def yJ:Z 6↪(bb⊕Z 2):=⟨![Z9 .aD,Z9 .cz,Z9 .Br,Z9 .cV,Tg 0,Tg 1],by decide⟩
def aM (m:H):fQ.bU (B m):=yJ.trans ((SZ bb).sumMap (ix m))
inductive G where|bG (s:aN)|mo (s:vF)|wU deriving Z0,Zc
def s9:vF->G|.I=>.wU|s=>.mo s
def N (m:H):G->ay (B m) G| .bG s=>fQ.ax (aM m) G.bG (.mo .aA) s| .mo s=>bW.bd (Sq _) s9 (b5.N (m+2) s)| .wU=>.pop (Z9 .aO) (fun _ s=>decide (s=Y (.bit true))) (.branch id (.push (Tg (ix m 0)) Z4 (E (.bG .dL))) (E (.bG .dL)))
def aC (m:H):FinTM2:=Z8 (N m) (Z9 .bm) (Tg (ix m 1)) (.bG .ao)
def f1{m:H}(a:H)(w:S)(b:Z (m+2)->S)(i:Z (m+2)):=if i=ix m 0 then W a else if i=ix m 1 then w else b i
def U{m n:H}(c:Bo n)(d:S)(b:Z (m+2)->S)(u v a:H)(w:S):=b5.U n v u 0 (aS c) d (f1 a w b)
variable{m n:H}(D:Bo n)(B7:S)(T:Z (m+2)->S)
private lemma ku (u v a:H)(w:S):fQ.U (aM m) (U D B7 T 0 0 0 []) n u v a w=U D B7 T u v a w:=by
  funext k;rcases k with s|i;·cases s<;>rfl
  ·change (if Tg i=(Tg (ix m 0):B m)then W a else if Tg i=(Tg (ix m 1):B m)then w else f1 0 [] T i)=f1 a w T i;by_cases h₀:i=ix m 0<;>by_cases h₁:i=ix m 1<;>simp_all[f1]
def h6 (u v:H):H:=if ch.gI n (aS D) v u then 1 else 0
def bt (n u v:H):=5*(v*n+u)+4*v+8
def dK:=(Sx n).M (fQ.aZ n (h6 D))
def c5:=fQ.rZ n (bt n) (h6 D)
private lemma w4 (u v:Z n)(a:H)(w:S):(Z6 (N m))^[bt n u v] (Z7 (.mo .aA) (U D B7 T u v a w))=Z7 (.bG .dL) (U D B7 T u v (a+h6 D u v) w):=by
  let d:=f1 a w T;have j (s:vF)(h:s≠.I):N m (s9 s)=bW.bd (Sq _) s9 (b5.N (m+2) s):=by cases s<;>first|rfl|contradiction
  let h:=bW.eY (Sq (B m)) s9 (b5.N (m+2)) (N m) .I rfl j (b5.aG .aA n v u 0 (aS D) B7 d) (b5.aG .I n v u 0 (aS D) (Zw (D v u)::B7) d) rfl (b5.kU D v u B7 d);have first:(Z6 (N m))^[5*(v.1*n+u.1)+4*v.1+7] (Z7 (.mo .aA) (U D B7 T u v a w))=Z7 .wU (U D (.bit (D v u)::B7) T u v a w):=h.an;have e (b:Zb):Sb (U D (.bit b::B7) T u v a w) (Z9 .aO) B7=U D B7 T u v a w:=by
    funext k;rcases k with s|i;·cases s<;>rfl
    ·rfl
  have c:Sb (U D B7 T u v a w) (Tg (ix m 0)) (aL::W a)=U D B7 T u v (a+1) w:=by
    funext k;rcases k with s|i;·cases s<;>rfl
    · by_cases g:i=ix m 0;·subst i;simp[U,b5.U,f1,W,Sg]
      ·rw[Ss (by simpa using g)];simp[U,b5.U,f1,g]
  have f (b:Bool):U D (.bit b::B7) T u v a w (Z9 .aO)=.bit b::B7:=rfl;have Bp (ct:S):U D ct T u v a w (Tg (ix m 0))=W a:=by simp[U,b5.U,f1]
  rw[show bt n u v=(5*(v.1*n+u.1)+4*v.1+7)+1 by rfl,SB,first];have l:ch.gI n (aS D) v u=D v u:=ch.nt D v u;cases hb:D v u<;>simp[h6,l,hb,R,J,O,N,Sd,E,f,e,c,Bp]
lemma G8 (w:S):(R (aC m).af)^[c5 D] (Z7 (.bG .ao) (U D B7 T 0 0 0 w))=Z7 (.bG .I) (U D B7 T 0 0 0 (V (dK D)++w)):=by let base':=U D B7 T 0 0 0 [];have h:=fQ.Cn (N m) (aM m) G.bG (.mo .aA) (fun _ _=>rfl) base' n (bt n) (h6 D) (fun u hu v hv a z=>by simpa only[base',ku]using w4 D B7 T ⟨u,hu⟩ ⟨v,hv⟩ a z) w;change (Z6 (N m))^[c5 D] (Z7 (.bG .ao) (U D B7 T 0 0 0 w))=Z7 (.bG .I) (U D B7 T 0 0 0 (V (dK D)++w));simpa only[base',ku,c5,dK]using h
def bF (n:H):=5*n^4+4*n^3+5*n^2+8*n+3
lemma h8:c5 D<=bF n:=by
 have h (u:H)(hu:u<n)(v:H)(hv:v<n):bt n u v<=5*n^2+4*n+1:=by have z:=(b5.kU D ⟨v,hv⟩ ⟨u,hu⟩ [] (fun _:Z 0=>[])).steps_le_m;change 5*(v*n+u)+4*v+7<=5*n^2+4*n at z;unfold bt;omega
 have a:=fQ.Cm n (bt n) (h6 D) (5*n^2+4*n+1) h (by intro u hu v hv;unfold h6;split<;>decide);calc c5 D<=n^2*(5*n^2+4*n+1)+4*n^2+8*n+3:=a
  _=bF n:=by unfold bF;ring
def G9 (w:S):Sa (aC m).af (J (.bG .ao) (U D B7 T 0 0 0 w)) (Z7 (.bG .I) (U D B7 T 0 0 0 (V (dK D)++w))) (bF n):=⟨⟨_,G8 D B7 T w⟩,h8 D⟩
def E9{K L:Type}[Z0 K](p:B m≃K)(M:L->ay K L)(l:G->L)(a:∀pc,pc≠.bG .I->M (l pc)=bW.bd p l (N m pc))(w:S):Sa (O M) (J (l (.bG .ao)) ((U D B7 T 0 0 0 w)∘p.symm)) (Z7 (l (.bG .I)) ((U D B7 T 0 0 0 (V (dK D)++w))∘p.symm)) (bF n):=bW.eY p l (N m) M (.bG .I) rfl a _ _ rfl (G9 D B7 T w)
@[simp]lemma tP:(dK D).Ao=n:=by simp[dK]
lemma vo (u:H):fQ.aZ n (h6 D) u<=n:=by simpa only[fQ.aZ,Vq]using fQ.vc (h6 D u) n 1 (by intro i hi;unfold h6;split<;>decide)
lemma jZ:(V (dK D)).Ao<=n*(n+1):=by have h:=b0.jZ (dK D) (n+1) (by intro v hv;obtain⟨u,_,rfl⟩:=List.mem_map.mp hv;exact Nat.lt_succ_of_le (vo D u));simpa only[tP]using h
lemma EK:dI.e9 n (aS D)=dI.lu n (ch.bS (dK D)):=rfl
end dv
namespace iP
open a7 (ay aQ)
open f8 (J aq)
open b3 (R)
abbrev bU (K:Type):=Z 6↪K
def xc:Z 4↪Z 6:=⟨![0,2,3,4],by decide⟩
def yD:Z 4↪Z 6:=⟨![1,2,3,5],by decide⟩
def wN{K:Type}(p:bU K):bf.AG K where
 Bb:=p 4
 Bg:=p 5
 B0:=p 3
 sd:=p.ag.ne (by decide)
 ts:=p.ag.ne (by decide)
 td:=p.ag.ne (by decide)
inductive aN where|iF|kR|m6|qD|CD|aJ (o:Zh)|oX (o:Zh)|oY (o:Zh)deriving Z0,Zc
def ax{K b:Type}(p:bU K)(a:aN->b)(c:Zh->b):aN->ay K b| .iF=>bJ.lr (xc.trans p) (a .iF) (a .kR)|.kR=>bJ.de (xc.trans p) (a .kR) (a .m6)| .m6=>bJ.lr (yD.trans p) (a .m6) (a .qD)| .qD=>bJ.de (yD.trans p) (a .qD) (a .CD)| .CD=>d3.eT (wN p) (a .CD) (fun o=>a (.aJ o))| .aJ o=>d3.eW (wN p) (a (.aJ o)) (a (.oX o))|.oX o=>a9.bR (p 4) (a (.oX o)) (a (.oY o))| .oY o=>a9.bR (p 5) (a (.oY o)) (c o)
def jj (a:Bq)(i:Z a.Ao):=2*((V (a.take i.1)).Ao+a.get i)+2
def ba (a:Bq)(i j:Z a.Ao):=jj a i+jj a j+(2*min (a.get i) (a.get j)+2)+(a.get i+1)+(a.get j+1)
variable{K Λ:Type}[Z0 K]
private lemma sf (M:Λ->ay K Λ)(p:f8.bU K)(c d bT:Λ)(n:M c=bJ.lr p c d)(f:M d=bJ.de p d bT)(b:AW K)(a:Bq)(i:Z a.Ao)(m:b (p 0)=W i.1)(o:b (p 1)=V a)(l:b (p 2)=[])(g:b (p 3)=[]):(Z6 M)^[jj a i] (Z7 c b)=Z7 bT (Sb b (p 3) (W (a.get i))):=by
 have e:aq p b (W i.1) (V a) [] []=b:=by
  funext k;by_cases h₀:k=p 0;·subst k;simp[m]
  by_cases h₁:k=p 1;·subst k;simp[o]
  by_cases h₂:k=p 2;·subst k;simp[l]
  by_cases h₃:k=p 3;·subst k;simp[g]
  apply f8.lN;intro s;fin_cases s<;>assumption
 have j:aq p b (W i.1) (V a) [] (W (a.get i))=Sb b (p 3) (W (a.get i)):=by
  conv_rhs=>rw[<-e]
  simp
 have h:=bJ.sg M p c d bT n f b a i.1 i.2 0;change (Z6 M)^[jj a i] (Z7 c (aq p b (W i.1) (V a) [] []))=Z7 bT (aq p b (W i.1) (V a) [] (W (0+a.get i)))at h;simpa only[Si,e,j]using h
private lemma a4{X:Type*}{f:X->X}{x y z:X}{a b:H}(d:f^[a] x=y)(c:f^[b] y=z):f^[a+b] x=z:=by rw[Sk,Sf,d,c]
lemma CA (M:Λ->ay K Λ)(p:bU K)(d:aN->Λ)(k:Zh->Λ)(g:∀s,M (d s)=ax p d k s)(e:AW K)(f:Bq)(i j:Z f.Ao)(Sc:e (p 0)=W i.1)(ab:e (p 1)=W j.1)(AR:e (p 2)=V f)(z:e (p 3)=[])(C:e (p 4)=[])(an:e (p 5)=[]):(Z6 M)^[ba f i j] (Z7 (d .iF) e)=Z7 (k (compare (f.get i) (f.get j))) e:=by
 let a:=f.get i;let b:=f.get j;let o:=Zo a b;let m:=Sb e (p 4) (W a);let c:=Sb m (p 5) (W b);let l:=Sb e (p 5) (W b);have u{v w:Z 6}(h:v≠w):p v≠p w:=p.ag.ne h;have n (v:Z 6)(h:v≠4):m (p v)=e (p v):=Ss (u h) ..;have A (v:Z 6)(h:v≠5):c (p v)=m (p v):=Ss (u h) ..;have H:=sf M (xc.trans p) (d .iF) (d .kR) (d .m6) (g .iF) (g .kR) e f i Sc AR z C;have ag:=sf M (yD.trans p) (d .m6) (d .qD) (d .CD) (g .m6) (g .qD) m f j ((n 1 (by decide)).trans ab) ((n 2 (by decide)).trans AR) ((n 3 (by decide)).trans z) ((n 5 (by decide)).trans an);have ah:c (p 4)=W a:=(A 4 (by decide)).trans (Un ..);have Ao:c (p 5)=W b:=Un ..;have L:c (p 3)=[]:=(A 3 (by decide)).trans ((n 3 (by decide)).trans z);have q:=d3.g2 M (wN p) (d .CD) (fun r=>d (.aJ r)) (fun r=>d (.oX r)) (g .CD) (fun r=>g (.aJ r)) c a b ah Ao L;have y:=a9.da M (p 4) (d (.oX o)) (d (.oY o)) (g (.oX o)) c;have t:=a9.da M (p 5) (d (.oY o)) (k o) (g (.oY o)) l;have ak:Sb c (p 4) []=l:=by unfold c m l;rw[W6 (u (by decide:(5:Z 6)≠4)),UQ,<-C,SP]
 have aj:Sb l (p 5) []=e:=by dsimp only[l];rw[UQ,<-an,SP]
 have x:l (p 5)=W b:=Un ..;rw[ah,ak]at y;rw[x,aj]at t;simp only[W,Sn]at y t;exact a4 (a4 (a4 (a4 H ag) q) y) t
lemma CE (a:Bq)(i:Z a.Ao):jj a i<=2*(V a).Ao∧a.get i+1<=(V a).Ao:=by
 have h:a.take i.1++a.get i::a.drop (i.1+1)=a:=by change a.take i.1++a[i.1]::a.drop (i.1+1)=a;rw[<-Tb i.2,TK]
 have b:=congrArg (fun l=>(V l).Ao) h;simp only[bJ.oa,bJ.jk,Su,bJ.k5]at b;unfold jj;omega
lemma d4 (a:Bq)(i j:Z a.Ao):ba a i j<=8*(V a).Ao:=by obtain⟨hi,ha⟩:=CE a i;obtain⟨hj,hb⟩:=CE a j;unfold ba;omega
end iP
open ch (gI)
namespace c3
open a7 (aQ ay)
open bf (J)
open b3 (R)
abbrev B (m:H):=b5.B (m+5)
abbrev bb:=b5.bb
abbrev DU:=fQ.aN
abbrev DY:=iP.aN
def ix (m:H):Z 5↪Z (m+5):=Vd (by omega)
def K5:Z 6↪(bb⊕Z 5):=⟨![Z9 .aD,Z9 .cz,Z9 .Br,Z9 .cV,Tg 0,Tg 2],by decide⟩
def La:Z 6↪(bb⊕Z 5):=⟨![Z9 .Br,Z9 .cz,Tg 1,Z9 .cV,Tg 3,Tg 4],by decide⟩
def qW (m:H):=K5.trans ((SZ bb).sumMap (ix m))
def gS (m:H):=La.trans ((SZ bb).sumMap (ix m))
def xM (m:H):AG (B m):=⟨Z9 .Br,Z9 .cz,Z9 .cV,by simp,by simp,by simp⟩
inductive G where|bG (s:DU)|a6 (s:DY)|Bx|uR (o:Zh)|eE (o:Zh)deriving Z0,Zc
def nq (o:Zh):=if o=.eq then G.Bx else .eE o
def N (m:H):G->ay (B m) G|.bG s=>fQ.ax (qW m) G.bG (.a6 .iF) s| .a6 s=>iP.ax (gS m) G.a6 nq s| .Bx=>d3.eT (xM m) .Bx .uR| .uR o=>d3.eW (xM m) (.uR o) (.eE o)|.eE .lt=>.push (Tg (ix m 0)) Z4 (E (.bG .dL))| .eE .eq|.eE .gt=>E (.bG .dL)
def aC (m:H):FinTM2:=Z8 (N m) (Tg (ix m 1)) (Tg (ix m 2)) (.bG .ao)
def uM{m:H}(b:Bq)(a:AW (B m))(k:B m):=if k=Tg (ix m 1)then V b else if k=Tg (ix m 3)∨k=Tg (ix m 4)then[]else a k
def U{m:H}(d:Bq)(b:AW (B m))(u v a:H)(w:S):=fQ.U (qW m) (uM d b) d.Ao u v a w
def uo (d:Bq)(u v:H):=if bS d v=bS d u then Zo v u else Zo (bS d v) (bS d u)
def delta (d:Bq)(u v:H):=if uo d u v=.lt then 1 else 0
def uO (d:Bq)(i:H):=2*((V (d.take i)).Ao+bS d i)+2
def qY (d:Bq)(u v:H):=uO d v+uO d u+(2*min (bS d v) (bS d u)+2)+(bS d v+1)+(bS d u+1)
def pI (d:Bq)(u v:H):=qY d u v+(if bS d v=bS d u then 2*min v u+2 else 0)+1
lemma CB (d:Bq)(v:Z d.Ao):bS d v.1=d.get v:=by simp[bS]
private abbrev Bw:=@oL.a4
private lemma w4{m:H}(d:Bq)(c:AW (B m))(u v:Z d.Ao)(a:H)(w:S):(Z6 (N m))^[pI d u v] (Z7 (.a6 .iF) (U d c u v a w))=Z7 (.bG .dL) (U d c u v (a+delta d u v) w):=by
  let s:=U d c u v a w;have g:=iP.CA (N m) (gS m) G.a6 nq (fun _=>rfl) s d v u rfl rfl rfl rfl rfl rfl;have e:(Z6 (N m))^[qY d u v] (Z7 (.a6 .iF) s)=Z7 (nq (compare (bS d v) (bS d u))) s:=by simp only[qY,uO,CB];exact g
  have i:=d3.g2 (N m) (xM m) G.Bx G.uR G.eE rfl (fun _=>rfl) s v.1 u.1 rfl rfl rfl;have f:Sb s (Tg (ix m 0)) (aL::W a)=U d c u v (a+1) w:=by change Sb s (qW m 4) (W (a+1))=_;funext k;by_cases l:k=qW m 4<;>simp[s,U,fQ.U,Sb,l]
  have Bp:s (Tg (ix m 0))=W a:=rfl;have j (o:Ordering):(Z6 (N m))^[1] (Z7 (.eE o) s)=Z7 (.bG .dL) (U d c u v (a+if o=.lt then 1 else 0) w):=by cases o<;>simp[R,J,O,N,Sd,E,Bp,f,s]
  by_cases h:bS d v=bS d u
  · have b:nq (Zo (bS d v) (bS d u))=.Bx:=by simp[nq,h]
    rw[b]at e;have z:=Bw (Bw e i) (j (compare v.1 u.1));simp only[pI,delta,uo,h,Zp]at z⊢;exact z
  · have b:nq (Zo (bS d v) (bS d u))=.eE (Zo (bS d v) (bS d u)):=by simp[nq,h]
    rw[b]at e;have z:=Bw e (j (Zo (bS d v) (bS d u)));simp only[pI,delta,uo,h,Zk,UV]at z⊢;exact z
lemma Hb (d:Bq)(u v:H):delta d u v=(if decide (bS d v<bS d u∨(bS d v=bS d u∧v<u))then 1 else 0):=by by_cases h:bS d v=bS d u<;>simp[delta,uo,h,Tq]
def c5 (d:Bq):=fQ.rZ d.Ao (pI d) (delta d)
def bF (n a:H):=n^2*(8*a+2*n+3)+4*n^2+8*n+3
lemma h8 (d:Bq):c5 d<=bF d.Ao (V d).Ao:=by
  apply fQ.Cm
  · intro u hu v hv;have a:=iP.d4 d ⟨v,hv⟩ ⟨u,hu⟩;have h:qY d u v<=8*(V d).Ao:=by simpa only[qY,uO,iP.ba,iP.jj,<-CB]using a
    unfold pI;split<;>omega
  ·intro u _ v _;unfold delta;split<;>decide
lemma uL{m:H}(d:Bq)(b:AW (B m))(w:S):(R (aC m).af)^[c5 d] (Z7 (.bG .ao) (U d b 0 0 0 w))=Z7 (.bG .I) (U d b 0 0 0 (V (dI.lu d.Ao (bS d))++w)):=by
 have c:=fQ.Cn (N m) (qW m) G.bG (.a6 .iF) (fun _ _=>rfl) (uM d b) d.Ao (pI d) (delta d) (fun _ hu _ hv a z=>w4 d b ⟨_,hu⟩ ⟨_,hv⟩ a z) w;have f:(Sx d.Ao).M (fQ.aZ d.Ao (delta d))=dI.lu d.Ao (bS d):=by have e:delta d=(fun u v=>if decide (bS d v<bS d u∨(bS d v=bS d u∧v<u))then 1 else 0):=funext fun u=>funext fun v=>Hb d u v;rw[e];rfl
 rw[f]at c;exact c
def Ni{m:H}(d:Bq)(a:AW (B m))(w:S):Sa (aC m).af (J (.bG .ao) (U d a 0 0 0 w)) (Z7 (.bG .I) (U d a 0 0 0 (V (dI.lu d.Ao (bS d))++w))) (bF d.Ao (V d).Ao):=⟨⟨_,uL d a w⟩,h8 d⟩
def Fi{m:H}{K L:Type}[Z0 K](c:B m≃K)(M:L->ay K L)(b:G->L)(e:∀pc,pc≠.bG .I->M (b pc)=bW.bd c b (N m pc))(d:Bq)(a:AW (B m))(w:S):Sa (O M) (J (b (.bG .ao)) (U d a 0 0 0 w∘c.symm)) (Z7 (b (.bG .I)) (U d a 0 0 0 (V (dI.lu d.Ao (bS d))++w)∘c.symm)) (bF d.Ao (V d).Ao):=bW.eY c b (N m) M (.bG .I) rfl e _ _ rfl (Ni d a w)
end c3
namespace iw
open a7 (aQ ay)
open bf (J)
open b3 (R)
abbrev B:=c3.B
abbrev vL:=dv.G
abbrev DW:=c3.G
abbrev G:=vL⊕DW
def tO:vL->G| .bG .I=>Tg (.bG .ao)|l=>Z9 l
def N (m:H):G->ay (B m) G| Z9 l=>bW.bd (Sq _) tO (dv.N (m+3) l)| Tg l=>bW.bd (Sq _) Tg (c3.N m l)
def aC (m:H):FinTM2:=Z8 (N m) (Z9 .bm) (Tg (c3.ix m 2)) (Z9 (.bG .ao))
def tU{m:H}(b:S)(a:Z (m+5)->S)(i:Z (m+5)):=if i=c3.ix m 2 then b else if i=c3.ix m 3∨i=c3.ix m 4 then[]else a i
def U{m n:H}(a:Bo n)(b:S)(c:Z (m+5)->S)(d e:S):=dv.U (m:=m+3) a b (tU e c) 0 0 0 d
lemma Cz{m n:H}(a:Bo n)(b:S)(c:Z (m+5)->S)(e:S):let d:=dv.dK a
    c3.U d (U a b c (V d) []) 0 0 0 e=U a b c (V d) e:=by
  dsimp only;funext k;rcases k with s|i;·cases s<;>first|rfl|exact Zg W (dv.tP a)
  · let d:=dv.dK a;change (if Tg i=(Tg (c3.ix m 0):B m)then W 0 else if Tg i=(Tg (c3.ix m 2):B m)then e else c3.uM d (U a b c (V d) []) (Tg i))=dv.f1 (m:=m+3) 0 (V d) (tU e c) i;have h₀:dv.ix (m+3) 0=c3.ix m 0:=rfl;have h₁:dv.ix (m+3) 1=c3.ix m 1:=rfl;by_cases p₀:i=c3.ix m 0;·subst i;rfl
    by_cases p₁:i=c3.ix m 1;·subst i;rfl
    by_cases p₂:i=c3.ix m 2;·subst i;rfl
    by_cases p₃:i=c3.ix m 3;·subst i;rfl
    by_cases p₄:i=c3.ix m 4;·subst i;rfl
    simp[c3.uM,U,dv.U,b5.U,dv.f1,tU,h₀,h₁,p₀,p₁,p₂,p₃,p₄]
def ba{n:H}(a:Bo n):=dv.c5 a+c3.c5 (dv.dK a)
def bF (n:H):=13*n^4+14*n^3+12*n^2+16*n+6
private abbrev Bw:=@oL.a4
lemma d4{n:H}(a:Bo n):ba a<=bF n:=by
 have b:=dv.h8 a;have d:=c3.h8 (dv.dK a);rw[dv.tP]at d;have c:c3.bF n (V (dv.dK a)).Ao<=c3.bF n (n*(n+1)):=by unfold c3.bF;gcongr;exact dv.jZ a
 calc _<=dv.bF n+c3.bF n (n*(n+1)):=SJ b (d.trans c)
  _=_:=by unfold dv.bF c3.bF bF;ring
lemma EJ{m n:H}(a:Bo n)(b:S)(e:Z (m+5)->S)(c:S):(R (aC m).af)^[ba a] (Z7 (Sum.inl (.bG .ao):G) (U a b e [] c))=Z7 (Tg (.bG .I):G) (U a b e (V (dv.dK a)) (V (dI.e9 n (aS a))++c)):=by
 let d:=dv.dK a;let f:=U a b e (V d) [];have i (pc:vL)(h:pc≠.bG .I):N m (tO pc)=bW.bd (Sq _) tO (dv.N (m+3) pc):=by cases pc with
  |bG s=>cases s<;>first|rfl|contradiction
  |_=>rfl
 let pass₁:=dv.E9 (m:=m+3) a b (tU c e) (Sq (B m)) (N m) tO i [];have first:(Z6 (N m))^[dv.c5 a] (Z7 (Sum.inl (.bG .ao):G) (U a b e [] c))=Z7 (Tg (.bG .ao):G) (U a b e (V d++[]) c):=pass₁.an;rw[Sj]at first;let pass₂:=c3.Fi (Sq (B m)) (N m) Tg (fun _ _=>rfl) d f c;have g:(Z6 (N m))^[c3.c5 d] (Z7 (Tg (.bG .ao):G) (c3.U d f 0 0 0 c))=Z7 (Tg (.bG .I):G) (c3.U d f 0 0 0 (V (dI.lu d.Ao (ch.bS d))++c)):=pass₂.an;dsimp only[d,f]at g;rw[Cz,Cz,dv.tP,<-dv.EK a]at g;exact Bw first g
def EL{m n:H}(a:Bo n)(b:S)(c:Z (m+5)->S)(d:S):Sa (aC m).af (J (Z9 (.bG .ao):G) (U a b c [] d)) (Z7 (Tg (.bG .I):G) (U a b c (V (dv.dK a)) (V (dI.e9 n (aS a))++d))) (bF n):=⟨⟨_,EJ a b c d⟩,d4 a⟩
def E3{m n:H}{K L:Type}[Z0 K](d:B m≃K)(M:L->ay K L)(c:G->L)(g:∀pc,pc≠Tg (.bG .I)->M (c pc)=bW.bd d c (N m pc))(a:Bo n)(b:S)(e:Z (m+5)->S)(f:S):Sa (O M) (J (c (Z9 (.bG .ao))) (U a b e [] f∘d.symm)) (Z7 (c (Tg (.bG .I))) (U a b e (V (dv.dK a)) (V (dI.e9 n (aS a))++f)∘d.symm)) (bF n):=bW.eY d c (N m) M (Tg (.bG .I)) rfl g _ _ rfl (EL a b e f)
end iw
open dV (dd fB j5)
namespace fT
open a7 (aQ ay)
open bf (J)
open dV (aq)
open bX (aE)
abbrev B:=fS.B⊕Z 9
abbrev G:=fS.G⊕iw.G
abbrev I:G:=Tg (Tg (.bG .I))
abbrev nF:B:=Tg 6
abbrev lk:B:=Tg 7
def ij (l:fS.G):G:=if l=fS.iy .I then Tg (Z9 (.bG .ao))else Z9 l
def EH:iw.B 8->B| Z9 .cD=>Tg 0| Z9 .bm=>Z9 (Z9 e6.k9)| Z9 .cV=>Tg 1|Z9 .aO=>Z9 (Z9 e6.iZ)| Z9 .aD=>Z9 (Z9 none)| Z9 .Br=>Tg 2| Z9 .cz=>Tg 3| Z9 .kG=>Tg 4|Tg i=>match i.1 with|0=>Tg 5|1=>nF|2=>lk|3=>Tg 8|4=>Z9 (Z9 (Y none))|5=>Z9 (Z9 e6.mT)|6=>Z9 (Z9 e6.mH)|7=>Z9 (Tg 0)|8=>Z9 (Tg 1)|9=>Z9 (Tg 2)|10=>Z9 (Tg 3)|11=>Z9 (Tg 4)|_=>Z9 (Tg 5)
def EI:B->iw.B 8
 | Z9 (Z9 none)=>Z9 .aD| Z9 (Z9 (Y none))=>Tg 4|Z9 (Z9 (Y (Y i)))=>match i.1 with|0=>Z9 .bm|1=>Z9 .aO| 2=>Tg 5|_=>Tg 6
 |Z9 (Tg i)=>match i.1 with|0=>Tg 7|1=>Tg 8|2=>Tg 9|3=>Tg 10| 4=>Tg 11|_=>Tg 12
 |Tg i=>match i.1 with|0=>Z9 .cD|1=>Z9 .cV| 2=>Z9 .Br| 3=>Z9 .cz|4=>Z9 .kG| 5=>Tg 0|6=>Tg 1|7=>Tg 2|_=>Tg 3
def wu:iw.B 8≃B where
 toFun:=EH
 invFun:=EI
 left_inv:=by decide
 right_inv:=by decide
def N:G->ay B G|Z9 s=>dd ij (fS.N s)|Tg s=>bW.bd wu Tg (iw.N 8 s)
def aC:FinTM2:=Z8 N (Z9 (Z9 e6.k9)) lk (Z9 (Z9 (.aF .n2)))
def aU (a b x y k t:H)(i:Z 13):S:=match i.1 with|5=>W a|6=>W b|7=>W x|8=>W y|10=>W k|11=>W t|_=>[]
def U (c:S)(n a b x y k t:H)(d e:S):AW B:=aq (fS.U c n a b x y k t) (fun i=>match i.1 with|6=>d|7=>e|_=>[])
lemma zV{n:H}(c:Bo n)(a b x y k t:H)(d r:S):iw.U (m:=8) c [] (aU a b x y k t) d r∘wu.symm=U (aS c) n a b x y k t d r:=by
  funext p;rcases p with (h|i)|j
  · rcases h with _|(_|i);·rfl
    ·rfl
    ·fin_cases i<;>rfl
  ·fin_cases i<;>rfl
  ·fin_cases j<;>rfl
private lemma ry (w:S):Zn aC w=fB ij (fun _:Z 9=>[]) (Zn fS.aC w):=by
  unfold Zn fB;congr 1;funext p;rcases p with (h|i)|j
  · rcases h with _|(_|i);·rfl
    ·rfl
    ·fin_cases i<;>rfl
  ·rfl
  ·rfl
private lemma gZ (c:S)(n a b x y k t:H):fB ij (fun _:Z 9=>[]) (fS.aG (fS.iy .I) c n a b x y k t)=J (Tg (Z9 (.bG .ao)):G) (U c n a b x y k t [] []):=by
 unfold fB J;congr 1;funext p;rcases p with h|i;·rfl
 ·fin_cases i<;>rfl
def AU (a b:H){n:H}(c:Bo n):aC.Cfg:=let x:=dz a
 let y:=dy b
 J I (U (aS c) n a b x y (dJ x y) (eH x y) (V (dv.dK c)) (V (dI.e9 n (aS c))))
noncomputable def sy (a b:H){n:H}(d:Bo n):Sa aC.af (initList aC (aE a b d)) (Y (AU a b d)) (8*(aE a b d).Ao+4*(a+b)+fS.pK a b+iw.bF n):=by
 have f (l:fS.G)(hl:l≠fS.iy .I):N (ij l)=dd ij (fS.N l):=by simp[ij,hl,N]
 have g:=j5 ij (fun _:Z 9=>[]) fS.N N (fS.iy .I) rfl f _ _ rfl (fS.Mr a b d);rw[ry];let x:=dz a;let y:=dy b;have e:=iw.E3 wu N Tg (fun _ _=>rfl) d [] (aU a b x y (dJ x y) (eH x y)) [];rw[Sj,zV,zV]at e;rw[Sk _ (iw.bF n)];apply Sp aC.af _ _ _ _ _ g;exact Eq.mpr (congrArg (fun c:aC.Cfg=>Sa aC.af c (Y (AU a b d)) (iw.bF n)) (gZ (aS d) n a b x y (dJ x y) (eH x y))) e
noncomputable def dt (a b:H):Cr:=SW 27*TA^2+SW 36*TA+SW (4*(a+b)+fS.pK a b+6)
lemma lG (a b:H){n:H}(c:Bo n):8*(aE a b c).Ao+4*(a+b)+fS.pK a b+iw.bF n<=(dt a b).eval (aE a b c).Ao:=by
 let aj:=(aE a b c).Ao;have d:n^2<=aj:=bX.uw a b c;have e:n<=aj:=bX.y2 a b c;have g:n^3<=aj^2:=by calc n^3=n^2*n:=by ring
    _<=aj*aj:=UX d e
    _=aj^2:=by ring
 have f:n^4<=aj^2:=by calc n^4=(n^2)^2:=by ring
    _<=aj^2:=TE d 2
 simp only[dt,Tc,Uv,TF,TQ,TR,iw.bF];change 8*aj+4*(a+b)+_+(13*n^4+14*n^3+12*n^2+16*n+6)<=27*aj^2+36*aj+_;omega
end fT
open d3 (eT eW)
open dI (fE)
namespace kc
open a7 (aQ ay)
open bf (J)
open f8 (bU aq)
open b3 (R)
inductive G where|CD (di:Zb)|aR (di:Zb)(o:Zh)|F3|Ec|clear|aA|c4|I deriving Z0,Zc
def cq:Zb->Zh->G|false,.lt=>.CD Zd|false,.eq=>.clear|false,.gt=>.F3|true,.lt=>.I|true,.eq|true,.gt=>.Ec
variable{K Λ:Type}[Z0 K]
def kY (p:bU K)(s:Zb):AG K where
 Bb:=p 0
 Bg:=p (if s then 3 else 1)
 B0:=p 2
 sd:=p.ag.ne (by cases s<;>decide)
 ts:=p.ag.ne (by decide)
 td:=p.ag.ne (by cases s<;>decide)
def bY (p:bU K):AG K:=⟨p 3,p 0,p 2,p.ag.ne (by decide),p.ag.ne (by decide),p.ag.ne (by decide)⟩
def ax (p:bU K)(a:G->Λ):G->ay K Λ|.CD s=>eT (kY p s) (a (.CD s)) (fun o=>a (.aR s o))| .aR s o=>eW (kY p s) (a (.aR s o)) (a (cq s o))| .F3=>ZH (p 0) (fun _ _=>Z1) (E (a (.CD Zd)))|.Ec=>.push (p 0) Z4 (E (a .I))| .clear=>a9.bR (p 0) (a .clear) (a .aA)|.aA=>cJ (bY p) (a .aA) (a .c4)| .c4=>bB (p 2) (p 3) (a .c4) (a .I)|.I=>Zl
def cI (M:Λ->ay K Λ)(p:bU K)(a:G->Λ):=∀l,l≠.I->M (a l)=ax p a l
def a5 (p:bU K)(a:AW K)(b c x:H):=aq p a (W x) (W b) [] (W c)
lemma a4{α:Type*}{f:α->α}{u v w:α}{i j:H}(h:f^[i] u=v)(h':f^[j] v=w):f^[i+j] u=w:=by rw[Sk,Sf,h,h']
def jo (a x:H):=if x<a then x else x-1
def rS (a y:H):=if y<a then y else y+1
lemma u4 (a b x:H):fE a b x=if x=a then b else rS b (jo a x):=rfl
lemma OS{n b a x:H}(c:b<n)(d:a<n)(e:x<n):fE b a x<n:=by rw[u4];unfold rS jo;split_ifs<;>omega
def rC (a y:H):=2*min y a+2+(if y<a then 0 else 1)
def bt (a b x:H):=(2*min x a+2)+(if x=a then (x+1)+(2*b+2)else (if x<a then 0 else 1)+rC b (jo a x))
lemma mb (b a x:H):bt b a x<=4*x+2*a+6:=by unfold bt rC jo;split_ifs<;>omega
variable (M:Λ->ay K Λ)(p:bU K)(F:G->Λ)(P:cI M p F)(T:AW K)
include P in private lemma tI (s:Zb)(a b x:H):(Z6 M)^[2*min x (if s then b else a)+2] (Z7 (F (.CD s)) (a5 p T a b x))=Z7 (F (cq s (compare x (if s then b else a)))) (a5 p T a b x):=by
 apply d3.g2 M (kY p s) _ _ _ (P (.CD s) (by simp)) (fun o=>P (.aR s o) (by simp));·simp[a5,kY]
 ·cases s<;>simp[a5,kY]
 ·simp[a5,kY]
include P in lemma Kt (b a y:H):(Z6 M)^[rC a y] (Z7 (F (.CD true)) (a5 p T b a y))=Z7 (F .I) (a5 p T b a (rS a y)):=by
  have d:=tI M p F P T Zd b a y;simp only[Zp]at d;by_cases h:y<a;·simpa[rC,rS,h,Sy,cq]using d
  · have c:cq Zd (Zo y a)=.Ec:=by simp only[Sy,Zt h];split<;>rfl
    rw[c]at d;have e:(Z6 M)^[1] (Z7 (F .Ec) (a5 p T b a y))=Z7 (F .I) (a5 p T b a (y+1)):=by simp[R,J,O,P .Ec (by decide),ax,Sd,E,a5,W,Sg]
    simpa[rC,rS,h]using a4 d e
private lemma o8 (p:bU K)(a:AW K)(c b x:H):(bY p).aq (a5 p a c b 0) (W b) (W x) []=a5 p a c b x:=by
 funext z;by_cases d:z=p 0;·subst z;simp[bY,AG.aq,bI,a5]
 by_cases f:z=p 2;·subst z;simp[bY,AG.aq,bI,a5]
 by_cases e:z=p 3;·subst z;simp[bY,AG.aq,bI,a5]
 simp[bY,AG.aq,bI,a5,aq,Sb,d,f,e]
include P in lemma OQ (a b x:H):(Z6 M)^[bt a b x] (Z7 (F (.CD false)) (a5 p T a b x))=Z7 (F .I) (a5 p T a b (fE a b x)):=by
  have c:=tI M p F P T Z1 a b x;simp only[SC,Zk]at c;by_cases k:x=a
  · subst x;have h:cq Z1 (Zo a a)=.clear:=by simp[cq]
    rw[h]at c;have i:=a9.da M (p 0) (F .clear) (F .aA) (P .clear (by decide)) (a5 p T a b a);change (Z6 M)^[((a5 p T a b a) (p 0)).Ao+1] (Z7 (F .clear) (a5 p T a b a))=Z7 (F .aA) (Sb (a5 p T a b a) (p 0) [])at i;have d:(Z6 M)^[a+1] (Z7 (F .clear) (a5 p T a b a))=Z7 (F .aA) (a5 p T a b 0):=by simpa[a5,W]using i
    have j:=bf.ke M (bY p) (F .aA) (F .c4) (F .I) (P .aA (by decide)) (P .c4 (by decide)) (a5 p T a b 0) b 0;simp only[Si,o8]at j;simpa[bt,u4]using a4 c (a4 d j)
  · have f:=Kt M p F P T a b (jo a x);by_cases e:x<a
    · have h:cq Z1 (Zo x a)=.CD Zd:=by simp[Sy,e,cq]
      rw[h]at c;simp only[jo,ZJ e]at f;simpa[bt,k,e,jo,u4]using a4 c f
    · have l:a<x:=by omega
      simp only[Sy,Zt e,ZJ l,cq]at c;have g:(Z6 M)^[1] (Z7 (F .F3) (a5 p T a b x))=Z7 (F (.CD true)) (a5 p T a b (x-1)):=by cases x with|zero=>omega|succ x=>simp[R,J,O,P .F3 (by decide),ax,Sd,E,a5,W,Sg]
      simp only[jo,Zt e]at f;simpa[bt,k,e,jo,u4]using a4 c (a4 g f)
end kc
open dI (er)
namespace kQ
open a7 (aQ ay)
open bJ (a0)
open f8 (bU aq)
open bf (J)
open b3 (R)
open kc (a4)
inductive bb where|cY|a8|BT|pos|Bb|Bv|B7|B0 deriving Z0
instance:Zc bb where
 elems:={.cY,.a8,.BT,.pos,.Bb,.Bv,.B7,.B0}
 complete x:=by cases x<;>simp
abbrev B (m:H):=bb⊕Z m
abbrev zk:=kc.G
inductive G where|a6|jY|cX|ec|cW|pV (l:zk)|dO|Bu|I deriving Z0,Zc
private def yj:Z 4↪bb:=⟨![.cY,.Bb,.Bv,.BT],by decide⟩
def OP:Z 4↪bb:=⟨![.pos,.BT,.B0,.a8],by decide⟩
def gS (m:H):bU (B m):=yj.trans SR
def u3 (m:H):bU (B m):=OP.trans SR
def yG:zk->G|.I=>.dO|l=>.pV l
def ax{b:Type}(m:H)(a:G->b):G->ay (B m) b|.a6=>bJ.lr (gS m) (a .a6) (a .jY)| .jY=>bJ.de (gS m) (a .jY) (a .cX)| .cX=>ck.c6 (Z9 .Bb) (E (a .ec)) fun s=>.push (Z9 .Bv) (fun _=>s) (E (a .cX))|.ec=>.pop (Z9 .Bv) Z5 (.branch id (.push (Z9 .Bb) Z3 (.push (Z9 .B7) Z3 (E (a .cW)))) (E (a .Bu)))|.cW=>.peek (Z9 .Bv) (fun _ s=>decide (s=Y aL)) (.branch id (.pop (Z9 .Bv) (fun _ _=>false) (.push (Z9 .Bb) Z4 (.push (Z9 .pos) Z4 (E (a .cW))))) (E (a (.pV (.CD Z1)))))| .pV l=>kc.ax (u3 m) (fun s=>a (yG s)) l|.dO=>.pop (Z9 .pos) Z5 (.branch id (.push (Z9 .B7) Z4 (E (a .dO))) (E (a .ec)))|.Bu=>a9.bR (Z9 .BT) (a .Bu) (a .I)|.I=>Zl
def cI{a:Type}(M:a->ay (B m) a)(b:G->a):=∀l,l≠.I->M (b l)=ax m b l
def U{m:H}(u a8 b a Bb d c:S)(e:AW (Z m)):AW (B m)| Z9 .cY=>u|Z9 .a8=>a8|Z9 .BT=>b| Z9 .pos=>a| Z9 .Bb=>Bb|Z9 .Bv=>d| Z9 .B7=>c| Z9 .B0=>[]|Tg i=>e i
section Bank
variable{m:H}(u a8 BT pos Bb Bv B7:S)(Q:AW (Z m))
@[simp]private lemma QN:U u a8 BT pos Bb Bv B7 Q (Z9 .BT)=BT:=rfl
@[simp]private lemma RJ (w:S):Sb (U u a8 BT pos Bb Bv B7 Q) (Z9 .BT) w=U u a8 w pos Bb Bv B7 Q:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
@[simp]private lemma QO:U u a8 BT pos Bb Bv B7 Q (Z9 .pos)=pos:=rfl
@[simp]private lemma RK (w:S):Sb (U u a8 BT pos Bb Bv B7 Q) (Z9 .pos) w=U u a8 BT w Bb Bv B7 Q:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
@[simp]private lemma A9:U u a8 BT pos Bb Bv B7 Q (Z9 .Bb)=Bb:=rfl
@[simp]private lemma Dk (w:S):Sb (U u a8 BT pos Bb Bv B7 Q) (Z9 .Bb) w=U u a8 BT pos w Bv B7 Q:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
@[simp]private lemma xm:U u a8 BT pos Bb Bv B7 Q (Z9 .Bv)=Bv:=rfl
@[simp]private lemma yF (w:S):Sb (U u a8 BT pos Bb Bv B7 Q) (Z9 .Bv) w=U u a8 BT pos Bb w B7 Q:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
@[simp]private lemma IH:U u a8 BT pos Bb Bv B7 Q (Z9 .B7)=B7:=rfl
@[simp]private lemma Di (w:S):Sb (U u a8 BT pos Bb Bv B7 Q) (Z9 .B7) w=U u a8 BT pos Bb Bv w Q:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
end Bank
def aW{m Λ}(l:Λ)(u a8 b a:H)(Bb d c:S)(e:AW (Z m)):=J l (U (W u) (W a8) (W b) (W a) Bb d c e)
private lemma uQ{m:H}(u a8 b:H)(Bb a:S)(c:AW (Z m)):aq (gS m) (U (W u) (W a8) [] [] [] [] a c) (W u) Bb [] (W b)=U (W u) (W a8) (W b) [] Bb [] a c:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
lemma OR{m:H}(u a8 b a:H)(Bb d c:S)(e:AW (Z m)):kc.a5 (u3 m) (U (W u) [] [] [] Bb d c e) b a8 a=U (W u) (W a8) (W b) (W a) Bb d c e:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
def c0 (a:Bq):=a.ah fun x=>.comma::W x
private lemma sh (a:Bq):(V a).A1=c0 a.A1:=by induction a with|nil=>rfl|cons x a ih=>simp[ih,c0,a0,W]
private lemma ot (a:H)(b:S):W a++aL::b=W (a+1)++b:=by unfold W;rw[SE,Sh];rfl
variable{m:H}{Λ:Type}(M:Λ->ay (B m) Λ)(F:G->Λ)(P:cI M F)(Q:AW (Z m))
include P in private lemma yl (b:Bq)(i:Z b.Ao)(a8:H)(a:S):(Z6 M)^[2*((V (b.take i)).Ao+b[i])+2] (Y (aW (F .a6) i a8 0 0 (V b) [] a Q))=Y (aW (F .cX) i a8 b[i] 0 (V b) [] a Q):=by have h:=bJ.sg M (gS m) (F .a6) (F .jY) (F .cX) (P .a6 (by decide)) (P .jY (by decide)) (U (W i) (W a8) [] [] [] [] a Q) b i i.2 0;simp only[Si,uQ]at h;exact h
include P in private lemma yx (u a8 a x:H)(Bb c b:S):(Z6 M)^[kc.bt a a8 x] (Y (aW (F (.pV (.CD Z1))) u a8 a x Bb c b Q))=Y (aW (F .dO) u a8 a (fE a a8 x) Bb c b Q):=by
 have d:kc.cI M (u3 m) (fun s=>F (yG s)):=by intro l hl;cases l<;>first|exact P (.pV _) (by simp)|contradiction
 have h:=kc.OQ M (u3 m) (fun s=>F (yG s)) d (U (W u) [] [] [] Bb c b Q) a a8 x;simp only[OR]at h;exact h
include P in private lemma rk (u a8 c:H)(Bb a d:S):(Z6 M)^[Bb.Ao+1] (Y (aW (F .cX) u a8 c 0 Bb a d Q))=Y (aW (F .ec) u a8 c 0 [] (Bb.A1++a) d Q):=by induction Bb generalizing a with|nil=>simp[aW,R,J,O,P .cX (by decide),ax,ck.c6,Sd,E]|cons z zs ih=>
  have h:Z6 M (Y (aW (F .cX) u a8 c 0 (z::zs) a d Q))=Y (aW (F .cX) u a8 c 0 zs (z::a) d Q):=by cases z with|bit b=>cases b<;>simp[aW,R,J,O,P .cX (by decide),ax,ck.c6,Sd,E]|_=>simp[aW,R,J,O,P .cX (by decide),ax,ck.c6,Sd,E]
  rw[Sl,Se,h,ih];simp
include P in private lemma qP (u a8 b x:H)(d:Bq)(a:H)(Bb c:S):(Z6 M)^[x+1] (Y (aW (F .cW) u a8 b a Bb (W x++c0 d) c Q))=Y (aW (F (.pV (.CD Z1))) u a8 b (a+x) (W x++Bb) (c0 d) c Q):=by induction x generalizing a Bb with|zero=>cases d<;>simp[aW,R,J,O,P .cW (by decide),ax,Sd,E,W,c0]|succ x ih=>
  have h:Z6 M (Y (aW (F .cW) u a8 b a Bb (W (x+1)++c0 d) c Q))=Y (aW (F .cW) u a8 b (a+1) (aL::Bb) (W x++c0 d) c Q):=by simp[aW,R,J,O,P .cW (by decide),ax,Sd,E,W,Sg]
  rw[Se,h,ih,ot,show a+1+x=a+(x+1)by omega]
include P in private lemma y6 (u a8 b x:H)(Bb c a:S):(Z6 M)^[x+1] (Y (aW (F .dO) u a8 b x Bb c a Q))=Y (aW (F .ec) u a8 b 0 Bb c (W x++a) Q):=by induction x generalizing a with|zero=>simp[aW,R,J,O,P .dO (by decide),ax,Sd,E,W]|succ x ih=>
  have h:Z6 M (Y (aW (F .dO) u a8 b (x+1) Bb c a Q))=Y (aW (F .dO) u a8 b x Bb c (aL::a) Q):=by simp[aW,R,J,O,P .dO (by decide),ax,Sd,E,W,Sg]
  rw[Se,h,ih,ot]
def gy (a a8 x:H):=((1+(x+1))+kc.bt a a8 x)+(fE a a8 x+1)
def fj (a a8:H)(b:Bq):=(b.M (gy a a8)).H0+1
include P in private lemma rh (u a8 a:H)(c:Bq)(Bb b:S):(Z6 M)^[fj a a8 c] (Y (aW (F .ec) u a8 a 0 Bb (c0 c) b Q))=Y (aW (F .Bu) u a8 a 0 (V c.A1++Bb) [] (V (c.A1.M (fE a a8))++b) Q):=by induction c generalizing Bb b with|nil=>simp[fj,c0,aW,R,J,O,P .ec (by decide),ax,Sd,E]|cons x xs ih=>
  let z:=fE a a8 x;have i:(Z6 M)^[1] (Y (aW (F .ec) u a8 a 0 Bb (c0 (x::xs)) b Q))=Y (aW (F .cW) u a8 a 0 (Ze::Bb) (W x++c0 xs) (Ze::b) Q):=by simp[c0,aW,R,J,O,P .ec (by decide),ax,Sd,E]
  have d:=qP M F P Q u a8 a x xs 0 (Ze::Bb) (Ze::b);simp only[Si]at d;have e:=yx M F P Q u a8 a x (W x++Ze::Bb) (c0 xs) (Ze::b);have g:=y6 M F P Q u a8 a z (W x++Ze::Bb) (c0 xs) (Ze::b);have f:=ih (W x++Ze::Bb) (W z++Ze::b);have h:=a4 (a4 (a4 (a4 i d) e) g) f;simpa[fj,gy,a0,z,Sh,SH]using h
include P in lemma FT (u a8 a:H)(Bb b:S):(Z6 M)^[a+1] (Y (aW (F .Bu) u a8 a 0 Bb [] b Q))=Y (aW (F .I) u a8 0 0 Bb [] b Q):=by have h:=a9.da M (Z9 .BT) (F .Bu) (F .I) (P .Bu (by decide)) (U (W u) (W a8) (W a) [] Bb [] b Q);simpa[aW,J,a9.aG,W]using h
def bt (b:Bq)(i:Z b.Ao)(a8:H):=let a:=b[i]
 let c:=2*((V (b.take i)).Ao+a)+2
 ((c+((V b).Ao+1))+fj a a8 b.A1)+(a+1)
include P in lemma NA (a:Bq)(i:Z a.Ao)(a8:H)(b:S):(Z6 M)^[bt a i a8] (Y (aW (F .a6) i a8 0 0 (V a) [] b Q))=Y (aW (F .I) i a8 0 0 (V a) [] (V (er a i a8)++b) Q):=by have r:=yl M F P Q a i a8 b;have f:=rk M F P Q i a8 a[i] (V a) [] b;rw[Sj,sh]at f;have c:=rh M F P Q i a8 a[i] a.A1 [] b;simp only[SN,Sj]at c;have d:=FT M F P Q i a8 a[i] (V a) (V (a.M (fE a[i] a8))++b);simpa[bt,er,bS,i.2]using a4 (a4 (a4 r f) c) d
private lemma sx (n a a8:H)(e:a<n)(g:a8<n)(b:Bq)(d:∀x∈b,x<n):fj a a8 b≤b.Ao*(8*n+9)+1:=by induction b with|nil=>simp[fj]|cons x b ih=>have f:=d x (by simp);have h:=kc.OS e g f;have i:=kc.mb a a8 x;have c:=ih (fun y hy=>d y (by simp[hy]));simp only[fj,SG,Tr,Sl,SF]at c⊢;unfold gy at c⊢;omega
lemma mb (n:H)(a:Bq)(c:a.Ao=n)(i:Z a.Ao)(a8:H)(g:a8<n)(b:∀x∈a,x<n):bt a i a8≤11*n^2+10*n+3:=by
 have e:=b a[i] (List.getElem_mem ..);have r:=sx n a[i] a8 e g a.A1 (fun x hx=>b x (List.mem_reverse.mp hx));rw[SL,show a.Ao*(8*n+9)=n*(8*n+9)from congrArg (·*(8*n+9)) c]at r;have f:=b0.jZ a n b;rw[c]at f;have split:a.take i.1++a[i]::a.drop (i.1+1)=a:=by change a.take i.1++a[i.1]::a.drop (i.1+1)=a;rw[<-Tb i.2,TK]
 have d:=congrArg (fun l=>(V l).Ao) split;simp only[bJ.oa,bJ.jk,Su,bJ.k5]at d;dsimp only[bt];nlinarith
include P in def wA{n:H}(a:Be n)(u k:Z n)(b:S):Sa (O M) (aW (F .a6) u k 0 0 (V (aB a)) [] b Q) (Y (aW (F .I) u k 0 0 (V (aB a)) [] (V (aB (bV.er a u k))++b) Q)) (11*n^2+10*n+3):=by
 have c:(aB a).Ao=n:=by simp[aB]
 let i:Z (aB a).Ao:=⟨u.1,by simpa only[c]using u.2⟩;have d:=NA M F P Q (aB a) i k b;have e:er (aB a) i.1 k.1=aB (bV.er a u k):=dI.ym a u k;rw[e]at d;refine⟨⟨_,d⟩,mb n (aB a) c i k k.2 ?_⟩;intro x hx;rw[aB,Va]at hx;obtain⟨v,rfl⟩:=hx;exact (a v).2
def aC (m:H):FinTM2:=Z8 (ax m id) (Z9 .Bb) (Z9 .B7) .a6
def Lm{n m:H}(b:Be n)(u k:Z n)(a:S)(c:AW (Z m)):Sa (aC m).af (aW G.a6 u k 0 0 (V (aB b)) [] a c) (Y (aW G.I u k 0 0 (V (aB b)) [] (V (aB (bV.er b u k))++a) c)) (11*n^2+10*n+3):=wA (ax m id) id (fun _ _=>rfl) c b u k a
end kQ
namespace eJ
open a7 (aQ ay)
open bf (J)
open b3 (R)
abbrev B (m:H):=b5.B (m+4)
abbrev bb:=b5.bb
abbrev j6:=b5.G
abbrev DX:=iP.aN
def ko (m:H):Z 4↪Z (m+4):=Vd (by omega)
private def yJ:Z 6↪(bb⊕Z 4):=⟨![Z9 .cz,Z9 .Br,Tg 0,Z9 .cV,Tg 1,Tg 2],by decide⟩
def pP (m:H):iP.bU (B m):=yJ.trans ((SZ bb).sumMap (ko m))
inductive G where|cD (pc:j6)|vh|cG (pc:DX)|eE (o:Zh)|I deriving Z0,Zc
def iz:j6->G|.I=>.vh|pc=>.cD pc
def N (m:H):G->ay (B m) G|.cD pc=>bW.bd (Sq _) iz (b5.N (m+4) pc)|.vh=>.pop (Z9 .aO) (fun _ s=>decide (s=Y (.bit true))) (Zr id (E (.cG .iF)) (E .I))|.cG s=>iP.ax (pP m) G.cG G.eE s|.eE .lt=>.push (Tg (ko m 3)) Z4 (E .I)| .eE .eq|.eE .gt=>E .I|.I=>Zl
def aC (m:H):FinTM2:=Z8 (N m) (Z9 .bm) (Tg (ko m 3)) (.cD .aA)
def f1{m:H}(c:Bq)(a:H)(b:Z (m+4)->S)(i:Z (m+4)):=if i=ko m 3 then W a else if i=ko m 0 then V c else if i=ko m 1∨i=ko m 2 then[]else b i
def U{m:H}(n u v a:H)(e:Bq)(c d:S)(b:Z (m+4)->S):=b5.U n u v 0 c d (f1 e a b)
lemma MC{m:H}(n u v a:H)(r:Bq)(e d:S)(c:Z (m+4)->S)(b:Zb):Sb (U n u v a r e (.bit b::d) c) (Z9 .aO) d=U n u v a r e d c:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
lemma MT{m:H}(n u v a:H)(r:Bq)(c d:S)(b:Z (m+4)->S):Sb (U n u v a r c d b) (Tg (ko m 3)) (aL::W a)=U n u v (a+1) r c d b:=by
  funext k;rcases k with s|i;·cases s<;>rfl
  · by_cases e:i=ko m 3;·subst i;simp[Un,U,b5.U,f1,W,Sg]
    ·rw[Ss (by simpa using e)];simp[U,b5.U,f1,e]
def wa (n u v:H):=5*(u*n+v)+4*u+7
private lemma wb{m n:H}(b:Bo n)(u v:Z n)(a:H)(r:Bq)(d:S)(c:Z (m+4)->S):(Z6 (N m))^[wa n u v] (Z7 (.cD .aA) (U n u v a r (aS b) d c))=Z7 .vh (U n u v a r (aS b) (.bit (b u v)::d) c):=by
 let e:=f1 r a c;have f (l:j6)(h:l≠.I):N m (iz l)=bW.bd (Sq _) iz (b5.N (m+4) l):=by cases l<;>first|rfl|contradiction
 let h:=bW.eY (Sq (B m)) iz (b5.N (m+4)) (N m) .I rfl f (b5.aG .aA n u v 0 (aS b) d e) (b5.aG .I n u v 0 (aS b) (Zw (b u v)::d) e) rfl (b5.kU b u v d e);exact h.an
lemma PF{m:H}(n u v a:H)(r:Bq)(e d:S)(c:Z (m+4)->S)(b:Zb):Z6 (N m) (Z7 .vh (U n u v a r e (.bit b::d) c))=Z7 (if b then .cG .iF else .I) (U n u v a r e d c):=by have f:U n u v a r e (.bit b::d) c (Z9 .aO)=.bit b::d:=rfl;cases b<;>simp[R,J,O,N,Sd,E,f,MC]
lemma Gi{m:H}(n u v a:H)(r:Bq)(c d:S)(b:Z (m+4)->S)(o:Zh):Z6 (N m) (Z7 (.eE o) (U n u v a r c d b))=Z7 .I (U n u v (a+if o=.lt then 1 else 0) r c d b):=by
 have e:U n u v a r c d b (Tg (ko m 3))=W a:=by simp[U,b5.U,f1]
 cases o<;>simp[R,J,O,N,Sd,E,e,MT]
def pO{n:H}(r:Z n->H)(v:Z n):Z (St r).Ao:=⟨v.1,by simp⟩
lemma IJ{n:H}(r:Z n->H)(v:Z n):(St r).get (pO r v)=r v:=by simp[pO]
def yh{n:H}(r:Z n->H)(u v:Z n):=iP.ba (St r) (pO r v) (pO r u)
private lemma uL{m n:H}(r:Z n->H)(u v:Z n)(a:H)(c d:S)(b:Z (m+4)->S):(Z6 (N m))^[yh r u v] (Z7 (.cG .iF) (U n u v a (St r) c d b))=Z7 (.eE (compare (r v) (r u))) (U n u v a (St r) c d b):=by let s:=U n u v a (St r) c d b;have h:=iP.CA (N m) (pP m) .cG .eE (fun _=>rfl) s (St r) (pO r v) (pO r u) rfl rfl rfl rfl rfl rfl;simp only[IJ]at h;exact h
def pB (a:Zb)(c b:H):H:=if a=Zd∧b<c then 1 else 0
def ba{n:H}(a:Bo n)(r:Z n->H)(u v:Z n):=wa n u v+(if a u v then 1+yh r u v+1 else 1)
private abbrev a4:=@iP.a4
lemma pJ{m n:H}(c:Bo n)(r:Z n->H)(u v:Z n)(a:H)(e:S)(d:Z (m+4)->S):(R (aC m).af)^[ba c r u v] (Z7 (.cD .aA) (U n u v a (St r) (aS c) e d))=Z7 .I (U n u v (a+pB (c u v) (r u) (r v)) (St r) (aS c) e d):=by change (Z6 (N m))^[ba c r u v] _=_;have first:=wb c u v a (St r) e d;have h:=PF n u v a (St r) (aS c) e d (c u v);cases hb:c u v with|false=>rw[hb]at first h;simp only[SC,Zk]at h;have g:=a4 (f:=Z6 (N m)) first (b:=1) (by simpa only[SO]using h);simp[ba,hb,pB]at g⊢;exact g|true=>rw[hb]at first h;simp only[Zp]at h;have j:=a4 (f:=Z6 (N m)) first (b:=1) (by simpa only[SO]using h);have k:=uL r u v a (aS c) e d;have i:=Gi n u v a (St r) (aS c) e d (Zo (r v) (r u));have g:=a4 (a4 j k) (b:=1) (by simpa only[SO]using i);simp[ba,hb,pB,Tq,SH]at g⊢;exact g
lemma D7{n:H}(u v:Z n):wa n u v<=5*n^2+4*n:=by have h:=(b5.kU (fun _ _:Z n=>Z1) u v [] (fun _:Z 0=>[])).steps_le_m;exact h
lemma d4{n:H}(a:Bo n)(r:Z n->H)(u v:Z n):ba a r u v<=5*n^2+4*n+8*(V (St r)).Ao+2:=by have c:=D7 u v;have b:yh r u v<=8*(V (St r)).Ao:=iP.d4 _ _ _;unfold ba;split<;>omega
def x9{m n:H}(b:Bo n)(r:Z n->H)(u v:Z n)(a:H)(d:S)(c:Z (m+4)->S):Sa (aC m).af (J (.cD .aA) (U n u v a (St r) (aS b) d c)) (Z7 .I (U n u v (a+pB (b u v) (r u) (r v)) (St r) (aS b) d c)) (5*n^2+4*n+8*(V (St r)).Ao+2)where
 steps:=ba b r u v
 evals_in_steps:=pJ b r u v a d c
 steps_le_m:=d4 b r u v
def Mw{m n:H}(c:Bo n)(d:Be n)(u v:Z n)(a:H)(e:S)(b:Z (m+4)->S):Sa (aC m).af (J (.cD .aA) (U n u v a (ch.aB d) (aS c) e b)) (Z7 .I (U n u v (a+pB (c u v) (d u).1 (d v).1) (ch.aB d) (aS c) e b)) (13*n^2+4*n+2):=by let f:=x9 c (fun x=>(d x).1) u v a e b;have g:=b0.eC d;change (V (St (fun x=>(d x).1))).Ao<=n^2 at g;refine{f with steps_le_m:=f.steps_le_m.trans ?_};omega
end eJ
open ch (fM ja)
namespace dF
open a7 (ay aQ)
open bf (J)
open b3 (R)
open d1 (dA)
open eJ (B)
open b5 (bb)
inductive G where|ao|g9|cH|fD|kI|dL|f4 (pc:eJ.G)|I deriving Z0,Zc
def F:eJ.G->G|.I=>.dL|l=>.f4 l
def k1 (a:Zb):bb:=if a then .Br else .cz
def aM (m:H)(a:Zb):AG (B m)where
 Bb:=Z9 .aD
 Bg:=Z9 (k1 a)
 B0:=Z9 .cV
 sd:=by cases a<;>simp[k1]
 ts:=by simp
 td:=by cases a<;>simp[k1]
def N (m:H):G->ay (B m) G| .ao=>cJ (aM m Zd) .ao .g9| .g9=>bB (aM m Zd).B0 (aM m Zd).Bb .g9 .cH| .cH=>dA (Z9 .Br) .fD .I|.fD=>cJ (aM m Z1) .fD .kI|.kI=>bB (aM m Z1).B0 (aM m Z1).Bb .kI .dL|.dL=>dA (Z9 .cz) (.f4 (.cD .aA)) .cH|.f4 l=>bW.bd (Sq _) F (eJ.N m l)|.I=>Zl
def aC (m:H):FinTM2:=Z8 (N m) (Z9 .bm) (Tg (eJ.ko m 3)) .ao
def U{m n:H}(c:Bo n)(e:Be n)(d:S)(b:Z (m+4)->S)(u v a:H):AW (B m):=eJ.U n u v a (aB e) (bX.aS c) d b
def eP (f:H->H):H->H|0=>0|i+1=>eP f i+f i
lemma MI (f:H->H)(n:H):eP f n=((Sx n).M f).H0:=by induction n with|zero=>rfl|succ n ih=>simp[eP,Tj,ih]
lemma Cw (f:H->H)(n a:H)(h:∀i<n,f i≤a):eP f n<=n*a:=by induction n with|zero=>simp[eP]|succ n ih=>rw[eP,SF];exact SJ (ih (fun i hi=>h i (by omega))) (h n (by omega))
private lemma qZ{A:Type*}(f:A->A)(d g:H->H->A)(h:H->A)(c e:H->H)(j:H)(k:∀a,f (d 0 a)=h a)(l:∀i a,f (d (i+1) a)=g i a)(m:∀i<j,∀a,f^[c i] (g i a)=d i (a+e i))(b:H)(o:b<=j)(a:H):f^[b+1+eP c b] (d b a)=h (a+eP e b):=by induction b generalizing a with|zero=>simpa[eP]using k a|succ b ih=>
  have n:b+1+1+eP c (b+1)=(b+1+eP c b)+(c b+1):=by simp only[eP];omega
  rw[n,Sf,Se f (c b),l,m b (by omega),ih (by omega),eP];congr 1;omega
variable{m n:H}(D:Bo n)(π:Be n)(B7:S)(T:Z (m+4)->S)
def iW (u v:H):=if gI n (fM D) u v=Zd∧bS (aB π) v<bS (aB π) u then 1 else 0
def n4 (u v:H):H:=if hu:u<n then if hv:v<n then eJ.ba D (fun i=>(π i).1) ⟨u,hu⟩ ⟨v,hv⟩else 0 else 0
def od (u:H):=(2*n+2)+(n+1+eP (n4 D π u) n)
def c5:=(2*n+2)+(n+1+eP (od D π) n)
def dH (n:H):=13*n^4+4*n^3+5*n^2+6*n+3
lemma PQ:eP (fun u=>eP (iW D π u) n) n=Sw D π:=by rw[<-ch.xU D π];simp only[MI,ja];rfl
private lemma pJ (u v:Z n)(a:H):(Z6 (N m))^[n4 D π u v] (Z7 (.f4 (.cD .aA)) (U D π B7 T u v a))=Z7 .dL (U D π B7 T u v (a+iW D π u v)):=by
 have g (l:eJ.G)(h:l≠.I):N m (F l)=bW.bd (Sq _) F (eJ.N m l):=by cases l<;>first|rfl|contradiction
 let b:=fun i:Z n=>(π i).1;let c:=J (eJ.G.cD .aA) (U D π B7 T u v a);let f:=J eJ.G.I (U D π B7 T u v (a+eJ.pB (D u v) (π u).1 (π v).1));let d:Sa (O (eJ.N m)) c (Y f) (eJ.ba D b u v):=⟨⟨_,eJ.pJ D b u v a B7 T⟩,Zf⟩;let e:=bW.eY (Sq (B m)) F (eJ.N m) (N m) .I rfl g c f rfl d;simp only[n4,dif_pos u.2,dif_pos v.2,iW,ch.nt,ch.se];exact e.an
lemma CS (u v a:H):d1.aq (Z9 bb.Br) (U D π B7 T 0 v) u a=U D π B7 T u v a:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
lemma Aa (u v a:H):d1.aq (Z9 bb.cz) (U D π B7 T u 0) v a=U D π B7 T u v a:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
lemma GE (a:H):(Z6 (N m))^[2*n+2] (Z7 .ao (U D π B7 T 0 0 a))=Z7 .cH (U D π B7 T n 0 a):=by
 have b (v:H):(aM m Zd).aq (U D π B7 T 0 0 a) (W n) (W v) []=U D π B7 T v 0 a:=by
  funext k;rcases k with s|i;·cases s<;>rfl
  ·rfl
 have h:=bf.ke (N m) (aM m Zd) .ao .g9 .cH rfl rfl (U D π B7 T 0 0 a) n 0;rwa[Si,b,b]at h
lemma Gy (u a:H):(Z6 (N m))^[2*n+2] (Z7 .fD (U D π B7 T u 0 a))=Z7 .dL (U D π B7 T u n a):=by
 have b (v:H):(aM m Z1).aq (U D π B7 T u 0 a) (W n) (W v) []=U D π B7 T u v a:=by
  funext k;rcases k with s|i;·cases s<;>rfl
  ·rfl
 have h:=bf.ke (N m) (aM m Z1) .fD .kI .dL rfl rfl (U D π B7 T u 0 a) n 0;rwa[Si,b,b]at h
lemma Ks (u:Z n)(a:H):(Z6 (N m))^[n+1+eP (n4 D π u) n] (Z7 .dL (U D π B7 T u n a))=Z7 .cH (U D π B7 T u 0 (a+eP (iW D π u) n)):=by
  apply qZ (Z6 (N m)) (fun v a=>Z7 .dL (U D π B7 T u v a)) (fun v a=>Z7 (.f4 (.cD .aA)) (U D π B7 T u v a)) (fun a=>Z7 .cH (U D π B7 T u 0 a)) _ _ n _ _ _ _ le_rfl;·intro a;simpa only[R,Tn,Aa D π B7 T]using d1.os (N m) (Z9 bb.cz) .dL (.f4 (.cD .aA)) .cH rfl (U D π B7 T u 0) a
  ·intro v a;simpa only[R,Tn,Aa D π B7 T]using d1.ma (N m) (Z9 bb.cz) .dL (.f4 (.cD .aA)) .cH rfl (U D π B7 T u 0) v a
  ·intro v hv a;exact pJ D π B7 T u ⟨v,hv⟩ a
private lemma yv (u:Z n)(a:H):(Z6 (N m))^[od D π u] (Z7 .fD (U D π B7 T u 0 a))=Z7 .cH (U D π B7 T u 0 (a+eP (iW D π u) n)):=by rw[od,Sk (2*n+2) (n+1+eP (n4 D π u) n),Sf,Gy,Ks]
lemma L7 (a:H):(Z6 (N m))^[n+1+eP (od D π) n] (Z7 .cH (U D π B7 T n 0 a))=Z7 .I (U D π B7 T 0 0 (a+eP (fun u=>eP (iW D π u) n) n)):=by
  apply qZ (Z6 (N m)) (fun u a=>Z7 .cH (U D π B7 T u 0 a)) (fun u a=>Z7 .fD (U D π B7 T u 0 a)) (fun a=>Z7 .I (U D π B7 T 0 0 a)) _ _ n _ _ _ _ le_rfl;·intro a;simpa only[R,Tn,CS D π B7 T]using d1.os (N m) (Z9 bb.Br) .cH .fD .I rfl (fun a=>U D π B7 T 0 0 a) a
  ·intro u a;simpa only[R,Tn,CS D π B7 T]using d1.ma (N m) (Z9 bb.Br) .cH .fD .I rfl (fun a=>U D π B7 T 0 0 a) u a
  ·intro u hu a;exact yv D π B7 T ⟨u,hu⟩ a
lemma GK (a:H):(R (aC m).af)^[c5 D π] (Z7 G.ao (U D π B7 T 0 0 a))=Z7 G.I (U D π B7 T 0 0 (a+Sw D π)):=by change (Z6 (N m))^[c5 D π] (Z7 G.ao (U D π B7 T 0 0 a))=Z7 G.I (U D π B7 T 0 0 (a+Sw D π));rw[c5,Sk (2*n+2) (n+1+eP (od D π) n),Sf,GE,L7,PQ]
lemma h8:c5 D π<=dH n:=by
 let ok:=13*n^2+4*n+2;have b (u v:H)(hu:u<n)(hv:v<n):n4 D π u v<=ok:=by simp only[n4,ZI hu,ZI hv];exact (eJ.Mw D π ⟨u,hu⟩ ⟨v,hv⟩ 0 [] (fun _:Z (0+4)=>[])).steps_le_m
 let A1:=(2*n+2)+(n+1+n*ok);have a (u:H)(hu:u<n):od D π u<=A1:=by exact SU (SU (Cw _ n ok (fun v hv=>b u v hu hv)) _) _
 have h:=Cw (od D π) n A1 a;calc c5 D π<=(2*n+2)+(n+1+n*A1):=SU (SU h _) _
  _=dH n:=by dsimp[A1,ok,dH];ring
def wT (a:H):Sa (aC m).af (J G.ao (U D π B7 T 0 0 a)) (Z7 G.I (U D π B7 T 0 0 (a+Sw D π))) (dH n):=⟨⟨_,GK D π B7 T a⟩,h8 D π⟩
def z0{K L:Type}[Z0 K](p:B m≃K)(M:L->ay K L)(b:G->L)(c:∀pc,pc≠.I->M (b pc)=bW.bd p b (N m pc))(a:H):Sa (O M) (J (b .ao) ((U D π B7 T 0 0 a)∘p.symm)) (Z7 (b .I) ((U D π B7 T 0 0 (a+Sw D π))∘p.symm)) (dH n):=bW.eY p b (N m) M .I rfl c _ _ rfl (wT D π B7 T a)
end dF
namespace e5
open a7 (ay aQ)
open bf (J)
open a9 (bR)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
abbrev B:=Z 20
abbrev vJ:=kQ.G
abbrev vU:=dF.G
def pQ:kQ.B 12≃B where
 toFun|Z9 .cY=>14| Z9 .a8=>15| Z9 .BT=>9|Z9 .pos=>10| Z9 .Bb=>12| Z9 .Bv=>0|Z9 .B7=>8| Z9 .B0=>2| Tg i=>![1,3,4,5,6,7,11,13,16,17,18,19] i
 invFun:=![Z9 .Bv,Tg 0,Z9 .B0,Tg 1,Tg 2,Tg 3,Tg 4,Tg 5,Z9 .B7,Z9 .BT,Z9 .pos,Tg 6,Z9 .Bb,Tg 7,Z9 .cY,Z9 .a8,Tg 8,Tg 9,Tg 10,Tg 11]
 left_inv:=by decide
 right_inv:=by decide
def iI:eJ.B 8≃B where
 toFun|Z9 .cD=>0| Z9 .bm=>1| Z9 .cV=>2|Z9 .aO=>3| Z9 .aD=>4| Z9 .Br=>5|Z9 .cz=>6| Z9 .kG=>7| Tg i=>![8,9,10,11,12,13,14,15,16,17,18,19] i
 invFun:=![Z9 .cD,Z9 .bm,Z9 .cV,Z9 .aO,Z9 .aD,Z9 .Br,Z9 .cz,Z9 .kG,Tg 0,Tg 1,Tg 2,Tg 3,Tg 4,Tg 5,Tg 6,Tg 7,Tg 8,Tg 9,Tg 10,Tg 11]
 left_inv:=by decide
 right_inv:=by decide
inductive aN where|Ev (l:vJ)|bq (l:vU)|compare|aR (o:Zh)|g1 (o:Zh)|f0 deriving Z0,Zc
def tY (a:aN->Λ):vJ->Λ|.I=>a (.bq .ao)|l=>a (.Ev l)
def lq (a:aN->Λ):vU->Λ|.I=>a .compare|l=>a (.bq l)
def kY:AG B:=⟨11,13,2,by decide,by decide,by decide⟩
def ax (a:aN->Λ)(b c:Λ):aN->ay B Λ| .Ev l=>bW.bd pQ (tY a) (kQ.ax 12 id l)| .bq l=>bW.bd iI (lq a) (dF.N 8 l)| .compare=>eT kY (a .compare) (fun o=>a (.aR o))|.aR o=>eW kY (a (.aR o)) (a (.g1 o))|.g1 o=>bR 11 (a (.g1 o)) (if o=.lt then b else a .f0)| .f0=>bR 8 (a .f0) c
def U (n:H)(b f d:S)(c u k e:H)(a:AW (Z 4)):AW B:=![[],b,[],[],W n,[],[],[],d,[],[],W e,f,W c,W u,W k,a 0,a 1,a 2,a 3]
def bj{X:Type*}{f:X->Zi X}{x y:X}{z:Zi X}{a b:H}(h:Sa f x (Y y) a)(h':Sa f y z b):Sa f x z (a+b):=by simpa only[Sk b a]using Sp f a b x y z h h'
def b9{X:Type*}{f:X->Zi X}{x:X}{y:Zi X}{a b:H}(h:Sa f x y a)(c:a<=b):Sa f x y b:={h with steps_le_m:=h.steps_le_m.trans c}
def A7 (n:H)(b:S)(c s:H)(a:AW (Z 4)):AW (Z 12):=![b,[],W n,[],[],[],W s,W c,a 0,a 1,a 2,a 3]
lemma IA (n:H)(b d e:S)(c u k s:H)(a:AW (Z 4)):(kQ.U (W u) (W k) (W 0) (W 0) d [] e (A7 n b c s a))∘pQ.symm=U n b d e c u k s a:=by funext j;fin_cases j<;>rfl
private def uX (b:S)(c u k:H)(a:AW (Z 4)):AW (Z 12):=![[],[],[],[],b,W c,W u,W k,a 0,a 1,a 2,a 3]
lemma On{n:H}(a:Bo n)(d:Be n)(e:S)(c u k s:H)(b:AW (Z 4)):(dF.U a d [] (uX e c u k b) 0 0 s)∘iI.symm=U n (bX.aS a) e (V (aB d)) c u k s b:=by funext j;fin_cases j<;>rfl
variable{Λ:Type}(M:Λ->ay B Λ)(F:aN->Λ)(yes no:Λ)(P:∀s,M (F s)=ax F yes no s)
include P in private def xk{n:H}(b:Be n)(u k:Z n)(e:S)(f:H)(d:AW (Z 4)):Sa (O M) (J (F (.Ev .a6)) (U n e (V (aB b)) [] f u k 0 d)) (Z7 (F (.bq .ao)) (U n e (V (aB b)) (V (aB (bV.er b u k))) f u k 0 d)) (11*n^2+10*n+3):=by
 let c:=A7 n e f 0 d;have g (l:vJ)(hl:l≠.I):M (tY F l)=bW.bd pQ (tY F) (kQ.ax 12 id l):=by cases l<;>first|exact P _| contradiction
 have a:=bW.eY pQ (tY F) (kQ.ax 12 id) M .I rfl g _ _ rfl (kQ.Lm b u k [] c);change Sa (O M) (J (F (.Ev .a6)) ((kQ.U (W u) (W k) (W 0) (W 0) (V (aB b)) [] [] c)∘pQ.symm)) (Z7 (F (.bq .ao)) ((kQ.U (W u) (W k) (W 0) (W 0) (V (aB b)) [] (V (aB (bV.er b u k))++[]) c)∘pQ.symm)) (11*n^2+10*n+3)at a;simpa only[Sj,c,IA]using a
include P in private def pU{n:H}(a:Bo n)(b:Be n)(e:S)(d u k:H)(c:AW (Z 4)):Sa (O M) (J (F (.bq .ao)) (U n (bX.aS a) e (V (aB b)) d u k 0 c)) (Z7 (F .compare) (U n (bX.aS a) e (V (aB b)) d u k (cost a b) c)) (dF.dH n):=by
 have f (l:vU)(hl:l≠.I):M (lq F l)=bW.bd iI (lq F) (dF.N 8 l):=by cases l<;>first|exact P _|contradiction
 simpa only[On,lq,Si]using dF.z0 a b [] (uX e d u k c) iI M (lq F) f 0
lemma OD (n:H)(b d e:S)(c u k s:H)(a:AW (Z 4)):Sb (U n b d e c u k s a) 11 []=U n b d e c u k 0 a:=by funext j;fin_cases j<;>rfl
lemma OB (n:H)(b d e:S)(c u k s:H)(a:AW (Z 4)):Sb (U n b d e c u k s a) 8 []=U n b d [] c u k s a:=by funext j;fin_cases j<;>rfl
def iQ (n:H):=dF.dH n+15*n^2+10*n+7
include P in def EE{n:H}(e:Bo n)(m:Be n)(u k:Z n)(d:H)(f:AW (Z 4)):let j:=V (aB m)
  let i:=bV.er m u k
  let b:=bX.aS e
  Sa (O M) (J (F (.Ev .a6)) (U n b j [] d u k 0 f)) (if cost e i<d then Z7 yes (U n b j (V (aB i)) d u k 0 f)else Z7 no (U n b j [] d u k 0 f)) (iQ n):=by
  let j:=V (aB m);let i:=bV.er m u k;let a:=cost e i;let p:=V (aB i);let b:=bX.aS e;let o:=Zo a d;let c:=fun (v:H)=>U n b j p d u k v f;have g:=xk M F yes no P m u k b d f;have z:=pU M F yes no P e i j d u k f;have A:=d3.g2 M kY (F .compare) (fun o=>F (.aR o)) (fun o=>F (.g1 o)) (P .compare) (fun o=>P (.aR o)) (c a) a d rfl rfl rfl;let r:Sa (O M) (J (F .compare) (c a)) (Z7 (F (.g1 o)) (c a)) (2*min a d+2):=⟨⟨_,A⟩,le_rfl⟩;have s:=a9.da M 11 (F (.g1 o)) (if o=.lt then yes else F .f0) (P (.g1 o)) (c a);change (Z6 M)^[(W a).Ao+1] (Z7 _ (c a))=Z7 _ (Sb (c a) 11 [])at s;have x:Sb (c a) 11 []=c 0:=OD ..;rw[x,show (W a).Ao=a by simp[W]]at s;let l:Sa (O M) (J (F (.g1 o)) (c a)) (Z7 (if o=.lt then yes else F .f0) (c 0)) (a+1):=⟨⟨_,s⟩,le_rfl⟩;have w:=bj (bj (bj g z) r) l;have ah:a<=n^2:=by simpa only[Zy]using bV.lL e i
  have C:p.Ao<=n^2:=b0.eC i;change Sa _ _ (if a<d then Z7 yes (c 0)else _) _;by_cases h:a<d
  · have t:o=.lt:=by simp[o,Sy,h]
    rw[ZJ h];simpa only[ZJ t]using b9 w (by unfold iQ;omega:_<=iQ n)
  · have t:o≠.lt:=by simp only[o,Sy,Zt h];split<;>decide
    rw[Zt h];have q:=a9.da M 8 (F .f0) no (P .f0) (c 0);change (Z6 M)^[p.Ao+1] (Z7 _ (c 0))=Z7 _ (Sb (c 0) 8 [])at q;rw[show Sb (c 0) 8 []=U n b j [] d u k 0 f from OB ..]at q;let y:Sa (O M) (J (F .f0) (c 0)) (Z7 no (U n b j [] d u k 0 f)) (p.Ao+1):=⟨⟨_,q⟩,Zf⟩;rw[Zt t]at w;exact b9 (bj w y) (by unfold iQ;omega)
end e5
open ck (dW)
open e5 (b9)
namespace kO
open a7 (ay aQ)
open bf (J)
open e5 (B aN U bj iQ)
open a9 (bR)
open ck (dB)
open dI (gN)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
inductive G where|aK (cH:Zb)|aR (cH:Zb)(o:Zh)|bn (s:aN)|lH|dx|oV|kX (won:Zb)|o0 (won:Zb)|aA|c4|I (won:Zb)deriving Z0,Zc
def vi (a:Zb):AG B:=⟨if a then 14 else 15,4,2,by cases a<;>decide,by cases a<;>decide,by decide⟩
def bY:AG B:=⟨12,8,2,by decide,by decide,by decide⟩
def hN:Zb->Zh->G|true,.lt=>.aK Z1|true,_=>.kX Z1|false,.lt=>.bn (.Ev .a6)|false,_=>.dx
def ax (a:G->Λ):G->ay B Λ| .aK s=>eT (vi s) (a (.aK s)) (fun o=>a (.aR s o))|.aR s o=>eW (vi s) (a (.aR s o)) (a (hN s o))| .bn s=>e5.ax (fun j=>a (.bn j)) (a (.kX Zd)) (a .lH) s|.lH=>.push 15 Z4 (E (a (.aK false)))| .dx=>bR 15 (a .dx) (a .oV)| .oV=>.push 14 Z4 (E (a (.aK true)))|.kX won=>bR 14 (a (.kX won)) (a (.o0 won))|.o0 won=>bR 15 (a (.o0 won)) (a (if won then .I Zd else .aA))|.aA=>dB bY (a .aA) (a .c4)| .c4=>dW bY (a .c4) (a (.I Z1))|.I _=>Zl
def cI (M:Λ->ay B Λ)(a:G->Λ):=∀l,(∀b,l≠.I b)->M (a l)=ax a l
def Br (b:Bq)(u k a:H):=(Vb k a).M (er b u)
def oe (b:Bq)(n u a:H):=(Vb u a).ah (fun j=>Br b j 0 n)
lemma Od (n:H)(a:Bq):oe a n 0 n=dI.fW n a:=by
 have b (us ds:Bq):us.ah (fun j=>ds.M (er a j))=(us×ˢds).M (fun f4=>er a f4.1 f4.2):=by induction us with|nil=>rfl|cons u us ih=>simp[List.product_cons,ih,Td,SI]
 simpa only[dI.fW,oe,Br,W1]using b (Sx n) (Sx n)
def l7{n:H}(a:Bo n)(c:Be n)(b:Za (Bq)):=b.find? (fun xs=>decide (ja n (fM a) xs<cost a c))
def a5{n:H}(a:Bo n)(b:Be n)(d:AW (Z 4))(u k:H)(c:S):=U n (bX.aS a) (V (aB b)) c (cost a b) u k 0 d
def aO{n:H}(b:Bo n)(c:Be n)(d:G->Λ)(e:AW (Z 4))(a:Zi (Bq)):=Z7 (d (.I a.isSome)) (a5 b c e 0 0 (V (a.AR (aB c))))
def ki (n:H):=2*n^2+2*n+4
def p3 (n:H):=2*n+2
def rA (n:H):=p3 n+iQ n+1
def uV (n:H):=p3 n+(n+1)+1
def yt (n:H):=p3 n+(n*rA n+uV n)
def lh (n a:H):=a*yt n+(p3 n+ki n)
variable{Λ:Type}(M:Λ->ay B Λ)(F:G->Λ)(P:cI M F){n:H}(D:Bo n)(π:Be n)(Q:AW (Z 4))
private lemma sG (u k v:H)(c:S):Sb (a5 D π Q u k c) 14 (W v)=a5 D π Q v k c:=by funext j;fin_cases j<;>rfl
lemma yE (u k v:H)(c:S):Sb (a5 D π Q u k c) 15 (W v)=a5 D π Q u v c:=by funext j;fin_cases j<;>rfl
lemma Gv (u k:H)(c:S):bY.aq (a5 D π Q u k []) (V (aB π)) c []=a5 D π Q u k c:=by funext j;fin_cases j<;>rfl
include P in def vj (a:Zb)(u k:H):Sa (O M) (J (F (.aK a)) (a5 D π Q u k [])) (Z7 (F (hN a (compare (if a then u else k) n))) (a5 D π Q u k [])) (p3 n):=by
 have Bb:(a5 D π Q u k []) (vi a).Bb=W (if a then u else k):=by cases a<;>rfl
 have h:=d3.g2 M (vi a) (F (.aK a)) (fun o=>F (.aR a o)) (fun o=>F (hN a o)) (P (.aK a) (by simp)) (fun o=>P (.aR a o) (by simp)) (a5 D π Q u k []) _ n Bb rfl rfl;exact⟨⟨_,h⟩,by change 2*min (if a then u else k) n+2<=2*n+2;omega⟩
include P in def lH (u k:H):Sa (O M) (J (F .lH) (a5 D π Q u k [])) (Z7 (F (.aK false)) (a5 D π Q u (k+1) [])) 1:=by refine⟨⟨1,?_⟩,Zf⟩;change Y (Sd (M (F .lH)) Z1 (a5 D π Q u k []))=_;rw[P .lH (by simp)];change Z7 (F (.aK false)) (Sb (a5 D π Q u k []) 15 (W (k+1)))=_;rw[yE]
include P in def N5 (u:H):Sa (O M) (J (F .dx) (a5 D π Q u n [])) (Z7 (F (.aK true)) (a5 D π Q (u+1) 0 [])) ((n+1)+1):=by have h:=a9.da M 15 (F .dx) (F .oV) (P .dx (by simp)) (a5 D π Q u n []);change (Z6 M)^[(W n).Ao+1] (Z7 (F .dx) (a5 D π Q u n []))=Z7 (F .oV) (Sb (a5 D π Q u n []) 15 (W 0))at h;rw[yE,show (W n).Ao=n by simp[W]]at h;let a:Sa (O M) _ _ (n+1):=⟨⟨_,h⟩,Zf⟩;apply bj a;refine⟨⟨1,?_⟩,Zf⟩;change Y (Sd (M (F .oV)) Z1 (a5 D π Q u 0 []))=_;rw[P .oV (by simp)];change Z7 (F (.aK true)) (Sb (a5 D π Q u 0 []) 14 (W (u+1)))=_;rw[sG]
include P in private def hQ (a:Zb)(u k:H)(l:u<=n)(j:k<=n)(e:Bq):Sa (O M) (J (F (.kX a)) (a5 D π Q u k (if a then V e else[]))) (aO D π F Q (if a then Y e else Zs)) (ki n):=by let w:=if a then V e else[];have d:=a9.da M 14 (F (.kX a)) (F (.o0 a)) (P (.kX a) (by simp)) (a5 D π Q u k w);change (Z6 M)^[(W u).Ao+1] (Z7 _ (a5 D π Q u k w))=Z7 _ (Sb (a5 D π Q u k w) 14 (W 0))at d;rw[sG,show (W u).Ao=u by simp[W]]at d;have b:=a9.da M 15 (F (.o0 a)) (F (if a then .I Zd else .aA)) (P (.o0 a) (by simp)) (a5 D π Q 0 k w);change (Z6 M)^[(W k).Ao+1] (Z7 _ (a5 D π Q 0 k w))=Z7 _ (Sb (a5 D π Q 0 k w) 15 (W 0))at b;rw[yE,show (W k).Ao=k by simp[W]]at b;let h:Sa (O M) _ _ (u+1):=⟨⟨_,d⟩,Zf⟩;let i:Sa (O M) _ _ (k+1):=⟨⟨_,b⟩,Zf⟩;have f:=bj h i;cases a with|true=>exact b9 f (by unfold ki;omega)| false=>have c:=ck.eI M bY (F .aA) (F .c4) (F (.I Z1)) (P .aA (by simp)) (P .c4 (by simp)) (a5 D π Q 0 0 []) (V (aB π)) [];simp only[Gv,Sj]at c;let g:Sa (O M) _ _ (2*(V (aB π)).Ao+2):=⟨⟨_,c⟩,Zf⟩;exact b9 (bj f g) (by have:=b0.eC π;unfold ki;omega)
include P in def FH (u k:Z n):let c:=er (aB π) u k
  Sa (O M) (J (F (.bn (.Ev .a6))) (a5 D π Q u k [])) (if ja n (fM D) c<cost D π then Z7 (F (.kX true)) (a5 D π Q u k (V c))else Z7 (F .lH) (a5 D π Q u k [])) (iQ n):=by have h:=e5.EE M (fun j=>F (.bn j)) (F (.kX Zd)) (F .lH) (fun j=>P (.bn j) (by simp)) D π u k (cost D π) Q;dsimp only;rw[dI.ym,ch.xU];exact h
include P in def Kq (u:Z n)(b:Za (Bq))(ah:H)(p:ki n<=ah)(i:Sa (O M) (J (F (.aK true)) (a5 D π Q (u.1+1) 0 [])) (aO D π F Q (l7 D π b)) ah)
  (a k:H)(q:k+a=n):Sa (O M) (J (F (.aK Z1)) (a5 D π Q u k [])) (aO D π F Q (l7 D π (Br (aB π) u k a++b))) (a*rA n+uV n+ah):=by induction a generalizing k with|zero=>
    have l:k=n:=by omega
    subst k;have t:=vj M F P D π Q Z1 u n;have h:hN Z1 (Zo n n)=.dx:=by simp[hN]
    change Sa _ _ (Z7 (F (hN false (compare n n))) _) _ at t;rw[h]at t;have m:=bj (bj t (N5 M F P D π Q u)) i;simpa only[UI,Si,Br,List.range'_zero,Vk,UA,uV,SH]using m|succ a ih=>
    have g:k<n:=by omega
    let v:Z n:=⟨k,g⟩;let c:=er (aB π) u k;have t:=vj M F P D π Q Z1 u k;have h:hN Z1 (Zo k n)=.bn (.Ev .a6):=by simp[hN,Sy,g]
    change Sa _ _ (Z7 (F (hN false (compare k n))) _) _ at t;rw[h]at t;have f:=FH M F P D π Q u v;change Sa _ _ (if ja n (fM D) c<cost D π then _ else _) _ at f;have split:Br (aB π) u k (a+1)++b=c::(Br (aB π) u (k+1) a++b):=by simp[Br,c,Vf]
    rw[split];by_cases d:ja n (fM D) c<cost D π
    · rw[ZJ d]at f;have e:l7 D π (c::(Br (aB π) u (k+1) a++b))=Y c:=by simp[l7,d]
      rw[e];have o:=hQ M F P D π Q true u k u.2.le g.le c;exact b9 (bj (bj t f) o) (by rw[SF];unfold rA;omega)
    · rw[Zt d]at f;have e:l7 D π (c::(Br (aB π) u (k+1) a++b))=l7 D π (Br (aB π) u (k+1) a++b):=by simp[l7,d]
      rw[e];have j:=ih (k+1) (by omega);exact b9 (bj (bj (bj t f) (lH M F P D π Q u k)) j) (by rw[SF];unfold rA;omega)
include P in def L6 (a u:H)(h:u+a=n):
  Sa (O M) (J (F (.aK Zd)) (a5 D π Q u 0 [])) (aO D π F Q (l7 D π (oe (aB π) n u a))) (lh n a):=by induction a generalizing u with|zero=>
  have f:u=n:=by omega
  subst u;have t:=vj M F P D π Q Zd n 0;have b:hN Zd (Zo n n)=.kX Z1:=by simp[hN]
  change Sa _ _ (Z7 (F (hN true (compare n n))) _) _ at t;rw[b]at t;exact b9 (bj t (hQ M F P D π Q Z1 n 0 Zf (TX _) [])) (by simp[lh])| succ a ih=>
  have c:u<n:=by omega
  let v:Z n:=⟨u,c⟩;have t:=vj M F P D π Q Zd u 0;have b:hN Zd (Zo u n)=.aK Z1:=by simp[hN,Sy,c]
  change Sa _ _ (Z7 (F (hN true (compare u n))) _) _ at t;rw[b]at t;have e:=ih (u+1) (by omega);have d:=Kq M F P D π Q v (oe (aB π) n (u+1) a) (lh n a) (by unfold lh;omega) e n 0 (Si _);have g:oe (aB π) n u (a+1)=Br (aB π) u 0 n++oe (aB π) n (u+1) a:=by simp[oe,Vf]
  rw[g];exact b9 (bj t d) (by unfold lh yt;rw[SF];omega)
include P in def Ik:Sa (O M) (J (F (.aK Zd)) (a5 D π Q 0 0 [])) (aO D π F Q (gN n (fM D) (aB π))) (lh n n):=by have h:=L6 M F P D π Q n 0 (Si _);rw[Od]at h;simpa only[l7,gN,ch.xU]using h
lemma MB (n:H):lh n n=13*n^6+4*n^5+20*n^4+18*n^3+20*n^2+10*n+6:=by unfold lh yt rA uV p3 ki iQ dF.dH;ring
end kO
namespace iO
open a7 (ay aQ)
open bf (J)
open e5 (B bj)
open a9 (bR)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
abbrev vV:=dF.G
abbrev zj:=kO.G
inductive G where|ep|qU|ie|gO|fC|gP|q6|bq (l:vV)|aK|aF (l:zj)|pg|fA|rD|i1 (NL:Zb)|q7 (NL:Zb)|q5|I deriving Z0,Zc
def Af:AG B:=⟨4,17,2,by decide,by decide,by decide⟩
def ek:c1 B where
 Bb:=4
 Bg:=16
 B0:=2
 ee:=17
 aU:=7
 sd:=by decide
 ts:=by decide
 td:=by decide
 l8:=by decide
 js:=by decide
 jm:=by decide
def xQ:AG B:=⟨8,12,2,by decide,by decide,by decide⟩
def iI:eJ.B 8≃B:=(e5.iI.trans (Wf 8 12)).trans (Wf 11 13)
def lq (a:G->Λ):vV->Λ|.I=>a .aK|l=>a (.bq l)
def uW (a:G->Λ):zj->Λ| .I Zd=>a .pg|.I Z1=>a (.i1 Z1)|l=>a (.aF l)
def ax (a:G->Λ):G->ay B Λ| .ep=>cJ Af (a .ep) (a .qU)| .qU=>bB 2 4 (a .qU) (a .ie)|.ie=>ig ek (a .gO) (a .gP)|.gO=>cJ ek.toAG (a .gO) (a .fC)| .fC=>bB 2 4 (a .fC) (a .ie)| .gP=>bB 7 17 (a .gP) (a .q6)| .q6=>bR 17 (a .q6) (a (.bq .ao))| .bq l=>bW.bd iI (lq a) (dF.N 8 l)|.aK=>.pop 16 Z5 (.branch id (E (a (.aF (.aK Zd)))) (E (a (.i1 Z1))))| .aF l=>kO.ax (uW a) l| .pg=>bR 12 (a .pg) (a .fA)| .fA=>ck.dB xQ (a .fA) (a .rD)| .rD=>ck.dW xQ (a .rD) (a (.i1 Zd))| .i1 s=>bR 8 (a (.i1 s)) (a (.q7 s))| .q7 s=>bR 13 (a (.q7 s)) (a (if s then .bq .ao else .q5))|.q5=>bR 16 (a .q5) (a .I)|.I=>Zl
def cI (M:Λ->ay B Λ)(a:G->Λ):=∀l,l≠.I->M (a l)=ax a l
def AT (c b:H)(a:AW (Z 2)):AW (Z 4):=![W c,W b,a 0,a 1]
def U{n:H}(b:Bo n)(f g:S)(a d e:H)(c:AW (Z 2)):AW B:=e5.U n (bX.aS b) f g a 0 0 0 (AT d e c)
def FY (M:Λ->ay B Λ)(p:B)(a cq:Λ)(h:M a=bR p a cq)(b:AW B):Sa (O M) (J a b) (Z7 cq (Sb b p [])) ((b p).Ao+1):=⟨⟨_,a9.da M p a cq h b⟩,Zf⟩
variable{Λ:Type}(M:Λ->ay B Λ)(F:G->Λ)(P:cI M F){n:H}(D:Bo n)(bg:AW (Z 2))
abbrev oE{L:Type}(M:L->ay B L)(p q:L)(x y:AW B)(t:H):=Sa (O M) (J p x) (Z7 q y) t
def tf{L:Type}{M:L->ay B L}{p q x y u v t}(a:oE M p q x y t)(b:x=u:=by funext j;fin_cases j<;>rfl)(c:y=v:=by funext j;fin_cases j<;>rfl):oE M p q u v t:=b▸c▸a
private def erase (p q:G)(k:B)(x y:AW B)(t:H)(a:ax F p=bR k (F p) (F q):=by rfl)(b:p≠.I:=by simp)(d:Sb x k []=y:=by funext j;fin_cases j<;>rfl)(c:(x k).Ao+1=t:=by first|rfl|change (W _).Ao+1=_;simp[W]):oE M (F p) (F q) x y t:=c▸d▸FY M k _ _ ((P p b).trans a) x
def AD (b:Zb)(r c:S)(a f:H):oE M (F (.i1 b)) (F (if b then .bq .ao else .q5)) (U D r c a f 0 bg) (U D r [] 0 f 0 bg) ((c.Ao+1)+(a+1)):=bj (erase M F P (.i1 b) (.q7 b) 8 _ (U D r [] a f 0 bg) _) (erase M F P (.q7 b) _ 13 _ _ _)
private def uX (f:H)(a:AW (Z 2)):AW (Z 12):=![[],[],[],[],[],[],[],[],W f,[],a 0,a 1]
include P in private def pU (a:Be n)(f:H):Sa (O M) (J (F (.bq .ao)) (U D (V (aB a)) [] 0 f 0 bg)) (Z7 (F .aK) (U D (V (aB a)) [] (cost D a) f 0 bg)) (dF.dH n):=by
 have b (l:vV)(hl:l≠.I):M (lq F l)=bW.bd iI (lq F) (dF.N 8 l):=by cases l<;>first|exact P _ (by simp)| contradiction
 have h:=dF.z0 D a [] (uX f bg) iI M (lq F) b 0;rw[Si]at h;exact tf h
def u2 (n:H):=2*n^2+7*n+5+dF.dH n
include P in def OL (a:Be n):Sa (O M) (J (F .ep) (U D (V (aB a)) [] 0 0 0 bg)) (Z7 (F .aK) (U D (V (aB a)) [] (cost D a) (n*n) 0 bg)) (u2 n):=by let r:=V (aB a);have c:=bf.v8 M Af (F .ep) (F .qU) (F .ie) (P .ep (by decide)) (P .qU (by decide)) (U D r [] 0 0 0 bg) n 0;simp only[Si]at c;have e:=bf.LI M ek (F .ie) (F .gO) (F .fC) (F .gP) (F .q6) (P .ie (by decide)) (P .gO (by decide)) (P .fC (by decide)) (P .gP (by decide)) (U D r [] 0 0 n bg) n n 0;simp only[Si]at e;let b:=U D r [] 0 (n*n) n bg;have d:=erase M F P .q6 (.bq .ao) 17 b (U D r [] 0 (n*n) 0 bg) (n+1);exact b9 (bj (bj (bj (tf (v:=U D r [] 0 0 n bg) c) (tf (v:=b) e)) d) (pU M F P D bg a (n*n))) (by unfold u2;ring_nf;omega)
def uk (n:H):=5*n^2+5+dF.dH n
include P in def Kv (c b:Be n)(d:H):Sa (O M) (J (F .pg) (U D (V (aB c)) (V (aB b)) (cost D c) d 0 bg)) (Z7 (F .aK) (U D (V (aB b)) [] (cost D b) d 0 bg)) (uk n):=by
 let o:=V (aB c);let w:=V (aB b);let a:=cost D c;have g:=erase M F P .pg .fA 12 (U D o w a d 0 bg) (U D [] w a d 0 bg) (o.Ao+1);have f:=ck.eI M xQ (F .fA) (F .rD) (F (.i1 Zd)) (P .fA (by decide)) (P .rD (by decide)) (U D [] w a d 0 bg) w [];rw[Sj]at f;let e:oE M _ _ _ _ (2*w.Ao+2):=⟨⟨_,f⟩,le_rfl⟩;have h:=AD M F P D bg Zd w w a d;have h₁:o.Ao<=n^2:=b0.eC c;have h₂:w.Ao<=n^2:=b0.eC b;have h₃:a<=n^2:=by simpa only[Zy]using bV.lL D c
 exact b9 (bj (bj (bj g (tf e)) h) (pU M F P D bg b d)) (by unfold uk;omega)
def ki (n:H):=3*n^2+3
include P in def Dq (b:Be n)(c:H)(g:c<=n*n)(w:S)(e:w.Ao<=n^2):Sa (O M) (J (F (.i1 Z1)) (U D (V (aB b)) w (cost D b) c 0 bg)) (Z7 (F .I) (U D (V (aB b)) [] 0 0 0 bg)) (ki n):=by let r:=V (aB b);let a:=cost D b;have f:=AD M F P D bg Z1 r w a c;have d:=erase M F P .q5 .I 16 (U D r [] 0 c 0 bg) (U D r [] 0 0 0 bg) (c+1);have h:a<=n*n:=bV.lL D b;exact b9 (bj f d) (by unfold ki;rw[Zy]at e⊢;omega)
include P in def A5 (a:Be n)(f:H):oE M (F .aK) (F (if f=0 then .i1 Z1 else .aF (.aK Zd))) (U D (V (aB a)) [] (cost D a) f 0 bg) (U D (V (aB a)) [] (cost D a) (f-1) 0 bg) 1:=by refine⟨⟨1,?_⟩,Zf⟩;change Y (Sd (M (F .aK)) Z1 _)=_;rw[P .aK (by decide)];cases f with|zero=>change Y (J _ (Sb _ 16 []))=Y (J _ _);congr 2;funext j;fin_cases j<;>rfl|succ f=>change Y (J _ (Sb _ 16 (W f)))=Y (J _ _);congr 2;funext j;fin_cases j<;>rfl
lemma Kj (a:Be n):dI.gN n (fM D) (aB a)=(bV.gN (cost D) a).M aB:=by simpa only[ch.nt]using dI.BB n (fM D) a
include P in def Om (a:Be n)(c:H):Sa (O M) (J (F (.aF (.aK Zd))) (U D (V (aB a)) [] (cost D a) c 0 bg)) (match bV.gN (cost D) a with|none=>Z7 (F (.i1 false)) (U D (V (aB a)) (V (aB a)) (cost D a) c 0 bg)| some σ=>some (J (F .pg) (U D (V (aB a)) (V (aB σ)) (cost D a) c 0 bg))) (kO.lh n n):=by
 have d:kO.cI M (uW F):=by intro l hl;cases l<;>first|exact P _ (by simp)|exact (hl _ rfl).elim
 have b:=kO.Ik M (uW F) d D a (AT c 0 bg);rw[Kj]at b;cases h:bV.gN (cost D) a<;>simpa[h,kO.aO,kO.a5,U,uW]using b
def uT (n:H):=1+kO.lh n n+uk n
def pw (n a:H):=a*uT n+(1+ki n)
include P in def Ow (a:Be n)(c:H)(d:c<=n*n):Sa (O M) (J (F .aK) (U D (V (aB a)) [] (cost D a) c 0 bg)) (Z7 (F .I) (U D (V (aB (bV.dX (cost D) c a))) [] 0 0 0 bg)) (pw n c):=by induction c generalizing a with|zero=>have t:=A5 M F P D bg a 0;simp only[Nat.zero_sub]at t;exact b9 (bj t (Dq M F P D bg a 0 d [] (TX _))) (by simp[pw])|succ f ih=>
  have b:f<=n*n:=by omega
  have t:=A5 M F P D bg a (f+1);simp only[Ur,Zk,Nat.add_sub_cancel]at t;have aF:=Om M F P D bg a f;cases win:bV.gN (cost D) a with|none=>rw[win]at aF;simp only[bV.dX,win];exact b9 (bj (bj t aF) (Dq M F P D bg a f b _ (b0.eC a))) (by unfold pw uT;rw[SF];omega)| some σ=>rw[win]at aF;simp only[bV.dX,win];exact b9 (bj (bj (bj t aF) (Kv M F P D bg a σ f)) (ih σ b)) (by unfold pw uT;rw[SF];omega)
def bH (n:H):=u2 n+pw n (n*n)
lemma ER (n:H):bH n=13*n^8+4*n^7+33*n^6+22*n^5+43*n^4+20*n^3+25*n^2+13*n+12:=by unfold bH u2 pw uT uk ki dF.dH;rw[kO.MB];ring
lemma ET{n aj:H}(h:n^2<=aj):bH n<=185*(aj+1)^4:=by
  have a (k:H)(hk:k<=8):n^k<=(aj+1)^4:=by
    by_cases c:n=0;·subst n;cases k with|zero=>simpa only[pow_zero]using (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 4 (Ur aj)))|succ k=>simp
    calc n^k<=n^8:=Nat.pow_le_pow_right (Sm c) hk
   _=(n^2)^4:=by ring
   _<=(aj+1)^4:=TE (by omega) _
  have b (i:Z 9):n^i.1<=(aj+1)^4:=a _ (by omega);norm_num[Fin.forall_fin_succ]at b;rw[ER];omega
include P in def o6 (a:Be n):Sa (O M) (J (F .ep) (U D (V (aB a)) [] 0 0 0 bg)) (Z7 (F .I) (U D (V (aB (bV.dX (cost D) (n*n) a))) [] 0 0 0 bg)) (bH n):=bj (OL M F P D bg a) (Ow M F P D bg a (n*n) Zf)
include P in def Iu:Sa (O M) (J (F .ep) (U D (V (dI.e9 n (fM D))) [] 0 0 0 bg)) (Z7 (F .I) (U D (V (dI.gq n (fM D))) [] 0 0 0 bg)) (bH n):=by
 let c:=bV.lj (bV.nQ D);have a:dI.e9 n (fM D)=aB c:=by rw[dI.zW];simp only[ch.nt];rfl
 have b:=dI.C6 n (fM D) (n*n) c;simp only[ch.nt]at b;rw[dI.gq,a,b];exact o6 M F P D bg c
def aC:FinTM2:=Z8 (ax id) 12 12 .ep
def Ln{n:H}(a:Bo n)(b:AW (Z 2)):Sa aC.af (J G.ep (U a (V (dI.e9 n (fM a))) [] 0 0 0 b)) (Z7 G.I (U a (V (bV.iB ⟨n,a⟩)) [] 0 0 0 b)) (bH n):=by rw[<-dI.Eh a];exact Iu (ax id) id (fun _ _=>rfl) a b
end iO
namespace eo
open a7 (aQ ay)
open bf (J)
open dV (aq)
open bX (aE)
abbrev B:=fT.B⊕Z 4
abbrev G:=fT.G⊕iO.G
abbrev I:G:=Tg .I
abbrev lk:B:=Z9 fT.lk
abbrev nF:B:=Z9 fT.nF
abbrev gl (p:e6.B):B:=Z9 (Z9 (Z9 p))
abbrev Bp (i:Z 6):B:=Z9 (Z9 (Tg i))
abbrev e9 (i:Z 9):B:=Z9 (Tg i)
abbrev nY:B:=gl e6.k9
def ij (a:fT.G):G:=if a=fT.I then Tg .ep else Z9 a
def K9:(Z 20⊕Z 5)->B| Z9 i=>![e9 0,nY,e9 1,gl e6.iZ,gl none,e9 2,e9 3,e9 4,e9 5,Tg 0,Tg 1,e9 8,lk,Tg 2,Tg 3,gl (Y none),Bp 2,Bp 5,Bp 3,Bp 4] i| Tg i=>![gl e6.mT,gl e6.mH,Bp 0,Bp 1,nF] i
def K8:B->(Z 20⊕Z 5)|Z9 (Z9 (Z9 none))=>Z9 4|Z9 (Z9 (Z9 (Y none)))=>Z9 15|Z9 (Z9 (Z9 (Y (Y i))))=>![Z9 1,Z9 3,Tg 0,Tg 1] i| Z9 (Z9 (Tg i))=>![Tg 2,Tg 3,Z9 16,Z9 18,Z9 19,Z9 17] i|Z9 (Tg i)=>![Z9 0,Z9 2,Z9 5,Z9 6,Z9 7,Z9 8,Tg 4,Z9 12,Z9 11] i| Tg i=>![Z9 9,Z9 10,Z9 13,Z9 14] i
def pD:(Z 20⊕Z 5)≃B:=⟨K9,K8,by decide,by decide⟩
def ou (a:iO.G):ay (Z 20⊕Z 5) iO.G:=dd id (iO.ax id a)
def N:G->ay B G|Z9 pc=>dd ij (fT.N pc)|Tg pc=>bW.bd pD Tg (ou pc)
def aC:FinTM2:=Z8 N nY lk (Z9 fT.aC.main)
def U (c:S)(n a b x y k t:H)(d e:S):AW B:=aq (fT.U c n a b x y k t d e) (fun _:Z 4=>[])
private def r7 (a b x y:H)(d:S):AW (Z 5):=![W a,W b,W x,W y,d]
lemma nX{n:H}(c:Bo n)(a b x y k t:H)(d r:S):aq (iO.U c r [] 0 0 0 ![W k,W t]) (r7 a b x y d)∘pD.symm=U (aS c) n a b x y k t d r:=by
  funext p;rcases p with ((h|i)|j)|e
  · rcases h with _|(_|i);·rfl
    ·rfl
    ·fin_cases i<;>rfl
  ·fin_cases i<;>rfl
  ·fin_cases j<;>rfl
  ·fin_cases e<;>rfl
private lemma ry (w:S):Zn aC w=fB ij (fun _:Z 4=>[]) (Zn fT.aC w):=by
  unfold Zn fB;congr 1;funext p;rcases p with ((h|i)|j)|e
  · rcases h with _|(_|i);·rfl
    ·rfl
    ·fin_cases i<;>rfl
  ·rfl
  ·rfl
  ·rfl
def AU (a b:H){n:H}(c:Bo n):aC.Cfg:=let x:=dz a
 let y:=dy b
 J I (U (aS c) n a b x y (dJ x y) (eH x y) (V (dv.dK c)) (V (bV.iB ⟨n,c⟩)))
def Lb{n:H}(c:Bo n)(a b x y k t:H)(d:S):Sa aC.af (J (Tg .ep:G) (U (aS c) n a b x y k t d (V (dI.e9 n (aS c))))) (Z7 I (U (aS c) n a b x y k t d (V (bV.iB ⟨n,c⟩)))) (iO.bH n):=by let f:AW (Z 2):=![W k,W t];let e:=r7 a b x y d;have g:=j5 id e (iO.ax id) ou .I rfl (fun _ _=>rfl) _ _ rfl (iO.Ln c f);have h:=bW.eY pD Tg ou N .I rfl (fun _ _=>rfl) _ _ rfl g;change Sa aC.af (J (Tg .ep:G) ((aq (iO.U c (V (dI.e9 n (aS c))) [] 0 0 0 f) e)∘pD.symm)) (Z7 I ((aq (iO.U c (V (bV.iB ⟨n,c⟩)) [] 0 0 0 f) e)∘pD.symm)) _ at h;rw[<-nX c a b x y k t d (V (dI.e9 n (aS c))),<-nX c a b x y k t d (V (bV.iB ⟨n,c⟩))];exact h
def gR (a b:H){n:H}(c:Bo n):=(8*(aE a b c).Ao+4*(a+b)+fS.pK a b+iw.bF n)+iO.bH n
noncomputable def sy (a b:H){n:H}(c:Bo n):Sa aC.af (initList aC (aE a b c)) (Y (AU a b c)) (gR a b c):=by
 have f (l:fT.G)(hl:l≠fT.I):N (ij l)=dd ij (fT.N l):=by simp[ij,hl,N]
 have e:=j5 ij (fun _:Z 4=>[]) fT.N N fT.I rfl f _ _ rfl (fT.sy a b c);rw[ry];let x:=dz a;let y:=dy b;let k:=dJ x y;let t:=eH x y;let d:=V (dv.dK c);change Sa aC.af (fB ij (fun _:Z 4=>[]) (Zn fT.aC (aE a b c))) (Z7 (Tg .ep:G) (U (aS c) n a b x y k t d (V (dI.e9 n (aS c))))) _ at e;exact e5.bj e (Lb c a b x y k t d)
noncomputable def dt (a b:H):Cr:=fT.dt a b+SW 185*(TA+1)^4
lemma lG (a b:H){n:H}(c:Bo n):gR a b c<=(dt a b).eval (aE a b c).Ao:=by have d:=fT.lG a b c;have e:=iO.ET (bX.uw a b c);simpa only[gR,dt,Tc,TF,Uv,TQ,TR,Wa]using SJ d e
end eo
namespace lA
open a7 (aQ ay)
open bf (J)
open bJ (a0)
open b3 (R)
inductive bb where|An|aF|aZ|Cl|cY|B0 deriving Z0
instance:Zc bb where
 elems:={.An,.aF,.aZ,.Cl,.cY,.B0}
 complete x:=by cases x<;>simp
abbrev B (m:H):=bb⊕Z m
inductive G where|aA|c4|aK|take|compare|aJ (o:Zh)|mA (Dn:Zb)|o3|cO|I deriving Z0,Zc
def bY (m:H):AG (B m):=⟨Z9 .An,Z9 .aF,Z9 .B0,by simp,by simp,by simp⟩
def hV (m:H):AG (B m):=⟨Z9 .aZ,Z9 .Cl,Z9 .B0,by simp,by simp,by simp⟩
def qM (a:Zb):G:=if a then .o3 else .cO
def ax{b:Type}(m:H)(a:G->b):G->ay (B m) b| .aA=>ck.dB (bY m) (a .aA) (a .c4)|.c4=>ck.dW (bY m) (a .c4) (a .aK)| .aK=>.peek (Z9 .aF) Z5 (Zr id (E (a .take)) (E (a .I)))|.take=>et.pZ (Z9 .aF) (Z9 .aZ) (a .take) (a .compare)|.compare=>d3.eT (hV m) (a .compare) (fun o=>a (.aJ o))| .aJ o=>d3.eW (hV m) (a (.aJ o)) (a (.mA (decide (o=.eq))))|.mA h=>a9.bR (Z9 .aZ) (a (.mA h)) (a (qM h))|.o3=>a9.bR (Z9 .aF) (a .o3) (a .I)| .cO=>.push (Z9 .cY) Z4 (E (a .aK))|.I=>Zl
def cI{m:H}{a:Type}(M:a->ay (B m) a)(b:G->a):=∀l,l≠.I->M (b l)=ax m b l
def U{m:H}(An aF:S)(x q i:H)(a:AW (Z m)):AW (B m)| Z9 .An=>An| Z9 .aF=>aF| Z9 .aZ=>W x|Z9 .Cl=>W q|Z9 .cY=>W i|Z9 .B0=>[]|Tg j=>a j
def aW{m Λ}(l:Λ)(An aF:S)(x q i:H)(a:AW (Z m)):=J l (U An aF x q i a)
private abbrev a4:=@oL.a4
section Frames
variable{m:H}(An aF:S)(x q i:H)(Q:AW (Z m))
@[simp]private lemma IM:U An aF x q i Q (Z9 .aZ)=W x:=rfl
@[simp]private lemma IK:U An aF x q i Q (Z9 .aF)=aF:=rfl
@[simp]private lemma OK (y:H):Sb (U An aF x q i Q) (Z9 .aZ) (W y)=U An aF y q i Q:=by
 funext k;rcases k with s|j;·cases s<;>rfl
 ·rfl
@[simp]private lemma F9:Sb (U An aF x q i Q) (Z9 .aZ) []=U An aF 0 q i Q:=OK An aF x q i Q 0
@[simp]private lemma OI (aE:S):Sb (U An aF x q i Q) (Z9 .aF) aE=U An aE x q i Q:=by
 funext k;rcases k with s|j;·cases s<;>rfl
 ·rfl
lemma Pz:bI (U An [] 0 q i Q) (Z9 .aF) (Z9 .aZ) aF (W x)=U An aF x q i Q:=by
 funext k;rcases k with s|j;·cases s<;>rfl
 ·rfl
lemma Gl:(hV m).aq (U An aF 0 0 i Q) (W x) (W q) []=U An aF x q i Q:=by
 funext k;rcases k with s|j;·cases s<;>rfl
 ·rfl
private lemma o8 (a b:S):(bY m).aq (U [] [] 0 q i Q) a b []=U a b 0 q i Q:=by
 funext k;rcases k with s|j;·cases s<;>rfl
 ·rfl
end Frames
variable{m:H}{Λ:Type}(M:Λ->ay (B m) Λ)(F:G->Λ)(P:cI M F)(Q:AW (Z m))
include P in lemma PA (An a:S)(x q i:H):(Z6 M)^[x+1] (Y (aW (F .take) An (a0 x++a) 0 q i Q))=Y (aW (F .compare) An a x q i Q):=by have h:=et.yS M (by simp:(Sum.inl bb.aF:B m)≠Z9 .aZ) (F .take) (F .compare) (P .take (by decide)) (U An [] 0 q i Q) x 0 a;simpa only[Pz,Si,aW]using h
include P in private lemma tI (An aF:S)(x q i:H):(Z6 M)^[2*min x q+2] (Y (aW (F .compare) An aF x q i Q))=Y (aW (F (.mA (decide (x=q)))) An aF x q i Q):=by
 have h:=d3.qS M (hV m) (F .compare) (fun o=>F (.aJ o)) (fun o=>F (.mA (decide (o=.eq)))) (P .compare (by decide)) (fun o=>P (.aJ o) (by simp)) (U An aF 0 0 i Q) x q;rw[Gl]at h;have e:decide (Zo x q=Ordering.eq)=decide (x=q):=by simp only[Sy];split_ifs<;>simp_all<;>omega
 simpa only[e,aW]using h
include P in lemma F8 (a:Zb)(An aF:S)(x q i:H):(Z6 M)^[x+1] (Y (aW (F (.mA a)) An aF x q i Q))=Y (aW (F (qM a)) An aF 0 q i Q):=by have h:=a9.da M (Z9 .aZ) (F (.mA a)) (F (qM a)) (P (.mA a) (by simp)) (U An aF x q i Q);simpa only[IM,W,Sn,F9,aW,J,a9.aG]using h
include P in lemma F6 (An aF:S)(q i:H):(Z6 M)^[aF.Ao+1] (Y (aW (F .o3) An aF 0 q i Q))=Y (aW (F .I) An [] 0 q i Q):=by have h:=a9.da M (Z9 .aF) (F .o3) (F .I) (P .o3 (by decide)) (U An aF 0 q i Q);simpa only[IK,OI,aW,J,a9.aG]using h
def cQ (q:H):Bq->H|[]=>1|x::xs=>((1+(x+1))+(2*min x q+2))+(x+1)+if x=q then (V xs).Ao+1 else 1+cQ q xs
include P in lemma kH (An:S)(q:H)(a:Bq)(i:H):(Z6 M)^[cQ q a] (Y (aW (F .aK) An (V a) 0 q i Q))=Y (aW (F .I) An [] 0 q (i+a.idxOf q) Q):=by induction a generalizing i with|nil=>simp[cQ,aW,R,J,O,P .aK (by decide),ax,Sd,E,V]|cons x a ih=>
    have first:(Z6 M)^[1] (Y (aW (F .aK) An (V (x::a)) 0 q i Q))=Y (aW (F .take) An (a0 x++V a) 0 q i Q):=by cases x<;>simp[aW,R,J,O,P .aK (by decide),ax,Sd,E,U,a0,W,Sg]
    have c:=PA M F P Q An (V a) x q i;have e:=tI M F P Q An (V a) x q i;have l:=F8 M F P Q (decide (x=q)) An (V a) x q i;have d:=a4 (a4 (a4 first c) e) l;by_cases b:x=q;·simp only[b,decide_true,qM,Zp]at d;have g:=F6 M F P Q An (V a) q i;have h:=a4 d g;simpa[cQ,b]using h
    · simp only[b,decide_false,qM,SC,Zk]at d;have f:(Z6 M)^[1] (Y (aW (F .cO) An (V a) 0 q i Q))=Y (aW (F .aK) An (V a) 0 q (i+1) Q):=by
        simp[aW,R,J,O,P .cO (by decide),ax,Sd,E];funext k;rcases k with s|j;·cases s<;>rfl
        ·rfl
      have h:=a4 d (a4 f (ih (i+1)));simpa[cQ,b,List.idxOf_cons_ne a b,SH,Sk,TC]using h
def bt (a:Bq)(q:H):=2*(V a).Ao+2+cQ q a
include P in lemma Kl (a:Bq)(q:H):(Z6 M)^[bt a q] (Y (aW (F .aA) (V a) [] 0 q 0 Q))=Y (aW (F .I) (V a) [] 0 q (a.idxOf q) Q):=by have b:=ck.eI M (bY m) (F .aA) (F .c4) (F .aK) (P .aA (by decide)) (P .c4 (by decide)) (U [] [] 0 q 0 Q) (V a) [];rw[o8,o8,Sj]at b;have c:=kH M F P Q (V a) q a 0;simpa only[Si,aW,bt]using a4 b c
lemma yy (q:H)(a:Bq):cQ q a<=7*(V a).Ao+1:=by induction a with|nil=>simp[cQ]|cons x a ih=>have b:=UD x q;simp only[cQ,bJ.jk,Su,bJ.k5];split_ifs<;>omega
lemma mb (a:Bq)(q:H):bt a q<=9*(V a).Ao+3:=by have h:=yy q a;unfold bt;omega
abbrev aC (m:H):FinTM2:=Z8 (ax m id) (Z9 .An) (Z9 .cY) .aA
def Km (a:Bq)(q:H)(b:AW (Z m)):Sa (aC m).af (aW G.aA (V a) [] 0 q 0 b) (Y (aW G.I (V a) [] 0 q (a.idxOf q) b)) (9*(V a).Ao+3):=⟨⟨_,Kl (ax m id) id (fun _ _=>rfl) b a q⟩,mb a q⟩
def Kz{n:H}(a:Be n)(v:Z n)(b:AW (Z m)):Sa (aC m).af (aW G.aA (V (ch.aB a)) [] 0 v 0 b) (Y (aW G.I (V (ch.aB a)) [] 0 v (a.symm v) b)) (9*n^2+3):=by have h:=Km (ch.aB a) v b;rw[ch.Ki]at h;refine{h with steps_le_m:=h.steps_le_m.trans ?_};exact TN (SD _ (b0.eC a)) _
end lA
namespace hK
open a7 (ay aQ)
open bf (J)
open e5 (bj)
open d1 (dA)
set_option maxHeartbeats 260000 in abbrev B:=Z 14
set_option maxHeartbeats 260000 in abbrev vO:=lA.G
set_option maxHeartbeats 260000 in abbrev j6:=b5.G
set_option maxHeartbeats 260000 in def oc:lA.B 8≃B where
 toFun|Z9 .An=>8|Z9 .aF=>11|Z9 .aZ=>12| Z9 .Cl=>9| Z9 .cY=>5|Z9 .B0=>2| Tg i=>![0,1,3,4,6,7,10,13] i
 invFun:=![Tg 0,Tg 1,Z9 .B0,Tg 2,Tg 3,Z9 .cY,Tg 4,Tg 5,Z9 .An,Z9 .Cl,Tg 6,Z9 .aF,Z9 .aZ,Tg 7]
 left_inv:=by decide
 right_inv:=by decide
set_option maxHeartbeats 260000 in def ug (a:Zb):lA.B 8≃B:=if a then (oc.trans (Wf 9 10)).trans (Wf 5 6)else oc
set_option maxHeartbeats 260000 in def tb:b5.B 6≃B where
 toFun|Z9 .cD=>0| Z9 .bm=>1| Z9 .cV=>2|Z9 .aO=>3| Z9 .aD=>4| Z9 .Br=>5|Z9 .cz=>6| Z9 .kG=>7| Tg i=>![8,9,10,11,12,13] i
 invFun:=![Z9 .cD,Z9 .bm,Z9 .cV,Z9 .aO,Z9 .aD,Z9 .Br,Z9 .cz,Z9 .kG,Tg 0,Tg 1,Tg 2,Tg 3,Tg 4,Tg 5]
 left_inv:=by decide
 right_inv:=by decide
set_option maxHeartbeats 260000 in inductive gG where|cY (cz:Zb)(l:vO)|cD (l:j6)|dx|fv deriving Z0,Zc
set_option maxHeartbeats 260000 in def uf (a:Zb)(b:gG->Λ):vO->Λ| .I=>if a then b (.cD .aA)else b (.cY Zd .aA)|l=>b (.cY a l)
set_option maxHeartbeats 260000 in def iz (a:gG->Λ):j6->Λ|.I=>a .dx|l=>a (.cD l)
set_option maxHeartbeats 260000 in def r4 (a:gG->Λ)(b:Λ):gG->ay B Λ|.cY col l=>bW.bd (ug col) (uf col a) (lA.ax 8 id l)| .cD l=>bW.bd tb (iz a) (b5.N 6 l)|.dx=>a9.bR 5 (a .dx) (a .fv)| .fv=>a9.bR 6 (a .fv) b
set_option maxHeartbeats 260000 in def U (n:H)(b f:S)(u v a c:H)(d e:S):AW B:=![[],b,[],d,W n,W a,W c,[],f,W u,W v,[],[],e]
set_option maxHeartbeats 260000 in def gT{n:H}(a:Bo n)(b:Be n)(u v:Z n):=a (b.symm u) (b.symm v)
set_option maxHeartbeats 260000 in def zR (c:Zb)(n:H)(a f:S)(q g i e:H)(b d:S):=if c then U n a f g q e i b d else U n a f q g i e b d
set_option maxHeartbeats 260000 in def BC (n:H)(a b:S)(e d:H)(c:S):AW (Z 8):=![[],a,b,W n,W d,[],W e,c]
set_option maxHeartbeats 260000 in lemma BD (a:Zb)(n:H)(b f:S)(q g i e:H)(c d:S):lA.U f [] 0 q i (BC n b c g e d)∘(ug a).symm=zR a n b f q g i e c d:=by funext j;cases a<;>fin_cases j<;>rfl
set_option maxHeartbeats 260000 in def zH (b:S)(u v:H)(a:S):AW (Z 6):=![b,W u,W v,[],[],a]
set_option maxHeartbeats 260000 in lemma zI (n:H)(b f:S)(u v a c:H)(d e:S):b5.U n a c 0 b d (zH f u v e)∘tb.symm=U n b f u v a c d e:=by funext j;fin_cases j<;>rfl
section hE
variable{Λ:Type}(M:Λ->ay B Λ)(F:gG->Λ)(I:Λ)(P:∀l,M (F l)=r4 F I l){n:H}(D:Bo n)(π:Be n)(bg:S)
include P in set_option maxHeartbeats 260000 in def BI (a:Zb)(q:Z n)(e d:H)(c:S):let b:=fun i=>zR a n (aS D) (V (aB π)) q e i d c bg
  Sa (O M) (J (F (.cY a .aA)) (b 0)) (Z7 (if a then F (.cD .aA)else F (.cY true .aA)) (b (π.symm q))) (9*n^2+3):=by
 let f:=BC n (aS D) c e d bg;have g (l:vO)(hl:l≠.I):M (uf a F l)=bW.bd (ug a) (uf a F) (lA.ax 8 id l):=by cases l<;>first|exact P _| contradiction
 have h:=bW.eY (ug a) (uf a F) (lA.ax 8 id) M .I rfl g _ _ rfl (lA.Kz π q f);dsimp only;rw[<-BD a n (aS D) (V (aB π)) q e 0 d c bg,<-BD a n (aS D) (V (aB π)) q e (π.symm q) d c bg];exact h
include P in set_option maxHeartbeats 260000 in private def v9 (u v:H)(c a:Z n)(d:S):let b:=fun w=>U n (aS D) (V (aB π)) u v c a w bg
  Sa (O M) (J (F (.cD .aA)) (b d)) (Z7 (F .dx) (b (.bit (D c a)::d))) (5*n^2+4*n):=by
 have e (l:j6)(hl:l≠.I):M (iz F l)=bW.bd tb (iz F) (b5.N 6 l):=by cases l<;>first|exact P _|contradiction
 have h:=bW.eY tb (iz F) (b5.N 6) M .I rfl e _ _ rfl (b5.kU D c a d (zH (V (aB π)) u v bg));dsimp only;rw[<-zI n (aS D) (V (aB π)) u v c a d bg,<-zI n (aS D) (V (aB π)) u v c a (Zw (D c a)::d) bg];exact h
set_option maxHeartbeats 260000 in private lemma wJ (u v r c:H)(a:S):Sb (U n (aS D) (V (aB π)) u v r c a bg) 5 []=U n (aS D) (V (aB π)) u v 0 c a bg:=by funext j;fin_cases j<;>rfl
set_option maxHeartbeats 260000 in private lemma wH (u v r c:H)(a:S):Sb (U n (aS D) (V (aB π)) u v r c a bg) 6 []=U n (aS D) (V (aB π)) u v r 0 a bg:=by funext j;fin_cases j<;>rfl
set_option maxHeartbeats 260000 in def ji (n:H):=23*n^2+6*n+6
set_option maxHeartbeats 260000 in lemma MA (n r c:H)(a:r<n)(b:c<n):((9*n^2+3)+(9*n^2+3)+(5*n^2+4*n))+((r+1)+(c+1))<=ji n:=by unfold ji;omega
include P in set_option maxHeartbeats 260000 in def FZ (u v:H)(r c:Z n)(w:S):let b:=fun i j=>U n (aS D) (V (aB π)) u v i j w bg
  Sa (O M) (J (F .dx) (b r c)) (Z7 I (b 0 0)) ((r.1+1)+(c.1+1)):=by let b:=fun i j=>U n (aS D) (V (aB π)) u v i j w bg;have a:=a9.da M 5 (F .dx) (F .fv) (P .dx) (b r c);change (Z6 M)^[(W r.1).Ao+1] (Z7 (F .dx) (b r c))=Z7 (F .fv) (Sb (b r c) 5 [])at a;rw[show Sb (b r c) 5 []=b 0 c from wJ D π bg u v r c w,show (W r.1).Ao=r.1 by simp[W]]at a;let f:Sa (O M) (J (F .dx) (b r c)) (Z7 (F .fv) (b 0 c)) (r.1+1):=⟨⟨_,a⟩,le_rfl⟩;have d:=a9.da M 6 (F .fv) I (P .fv) (b 0 c);change (Z6 M)^[(W c.1).Ao+1] (Z7 (F .fv) (b 0 c))=Z7 I (Sb (b 0 c) 6 [])at d;rw[show Sb (b 0 c) 6 []=b 0 0 from wH D π bg u v 0 c w,show (W c.1).Ao=c.1 by simp[W]]at d;let e:Sa (O M) (J (F .fv) (b 0 c)) (Z7 I (b 0 0)) (c.1+1):=⟨⟨_,d⟩,le_rfl⟩;exact bj f e
include P in set_option maxHeartbeats 260000 in def yd (u v:Z n)(a:S):let b:=fun w=>U n (aS D) (V (aB π)) u v 0 0 w bg
  Sa (O M) (J (F (.cY Z1 .aA)) (b a)) (Z7 I (b (.bit (gT D π u v)::a))) (ji n):=by let r:=π.symm u;let c:=π.symm v;let w:=Zw (D r c)::a;let b:=fun (x y:H)(o:S)=>U n (aS D) (V (aB π)) u v x y o bg;have d:Sa (O M) (J (F (.cY Z1 .aA)) (b 0 0 a)) (Z7 (F (.cY true .aA)) (b r 0 a)) (9*n^2+3):=BI M F I P D π bg Z1 u v 0 a;have f:Sa (O M) (J (F (.cY Zd .aA)) (b r 0 a)) (Z7 (F (.cD .aA)) (b r c a)) (9*n^2+3):=BI M F I P D π bg Zd v u r a;have g:Sa (O M) (J (F (.cD .aA)) (b r c a)) (Z7 (F .dx) (b r c w)) (5*n^2+4*n):=v9 M F I P D π bg u v r c a;have e:Sa (O M) (J (F .dx) (b r c w)) (Z7 I (b 0 0 w)) ((r.1+1)+(c.1+1)):=FZ M F I P D π bg u v r c w;exact b9 (bj (bj (bj d f) g) e) (MA n r c r.2 c.2)
end hE
end hK
namespace qt
open a7 (aQ ay)
open bf (J)
open d1 (dA)
open e5 (bj)
abbrev lF{A:Type}(b:H->H->A)(s:Zb)(i j:H):=if s then b j i else b i j
structure vM (K L:Type)[Z0 K](m:H)where
 l2:L->ay K L
 aA:Zb->L
 aR:Zb->L
 bE:Zb->L
 eF:L
 I:L
 aM:Zb->AG K
 U:H->H->S->AW K
 cp:∀s,l2 (aA s)=cJ (aM s) (aA s) (aR s)
 bk:∀s,l2 (aR s)=bB (aM s).B0 (aM s).Bb (aR s) (bE s)
 aK:∀s,l2 (bE s)=dA (aM s).Bg (if s then eF else aA Zd) (if s then bE Z1 else I)
 nJ:∀s i j w,(aM s).aq (lF U s 0 j w) (W m) (W i) []=lF U s i j w∧Sb (lF U s 0 j w) (aM s).Bg (W i)=lF U s i j w
def jr (m p:H):=(2*m+2)+(m*(1+p)+1)
variable{K L:Type}[Z0 K]{m:H}(d:vM K L m)
private abbrev Bt (p:L)(b:AW K)(q:L)(c:AW K)(t:H):=Sa (O d.l2) (J p b) (Z7 q c) t
private def vd (s:Zb)(j ok:H)(c:AW (Z m))(o:∀i:Z m,∀w,Bt d (if s then d.eF else d.aA Zd) (lF d.U s i j w) (d.bE s) (lF d.U s i j (c i++w)) ok)(w:S):Bt d (d.aA s) (lF d.U s 0 j w) (if s then d.bE Z1 else d.I) (lF d.U s 0 j ((St c).aj++w)) (jr m ok):=by
 let b:=lF d.U s;let a:=St c;let l:=if s then d.eF else d.aA Zd;let g:=if s then d.bE Z1 else d.I;let k   (B7:S):=fun _:Unit=>b 0 j B7;have f (B7 q):d1.aq                          (d.aM    s).Bg (k   B7) q ()=b q j B7:=(d.nJ     s q j B7).2;have v   (i:H)(hi:i<=m)(B7:S):Bt d (d.bE   s) (b i j B7) g   (b 0 j ((a.take    i).aj++B7)) (i*(1+ok)+1):=by induction i generalizing B7 with|zero=>have z:=d1.os d.l2 (d.aM s).Bg (d.bE s) l g (d.aK s) (k B7) ();rw[f]at z;exact⟨⟨1,z⟩,by simp⟩|succ i ih=>
   let u:Z m:=⟨i,hi⟩;have t:=d1.ma d.l2 (d.aM s).Bg (d.bE s) l g (d.aK s) (k B7) i ();rw[f,f]at t;have p:Bt d (d.bE s) (b (i+1) j B7) l (b i j B7) 1:=⟨⟨1,t⟩,Zf⟩;have r:i<a.Ao:=by simpa only[a,TI]using u.2
   have e:(a.take (i+1)).aj++B7=(a.take i).aj++(c u++B7):=by rw[<-Uw r,W8];simp[a,u,Sh]
   rw[e];exact b9 (bj (bj p (o u B7)) (ih (by omega) (c u++B7))) (by rw[SF];omega)
 have n:=bf.v8 d.l2 (d.aM s) (d.aA s) (d.aR s) (d.bE s) (d.cp s) (d.bk s) (b 0 j w) m 0;rw[Si,(d.nJ               s 0 j w).1,(d.nJ     s m j w).1]at n;have h:=v   m Zf w;rw[List.take_of_length_le (show a.Ao    <=m by simp[a])]    at h;exact bj       n    h
def bm (ok:H)(b:Bo m)(e:∀u v:Z m,∀w,Bt d d.eF (d.U u v w) (d.bE Zd) (d.U u v (Zw (b u v)::w)) ok)(w:S):Bt d (d.aA Z1) (d.U 0 0 w) d.I (d.U 0 0 (bX.aS b++w)) (jr m (jr m ok)):=by
 let a (u:Z m):=St fun v=>Zw (b u v);apply vd d Z1 0 (jr m ok) a;intro u B7;have h:=vd d true u.1 ok (fun v=>[.bit (b u v)]) (e u) B7;have c:(St fun v:Z m=>[Γ'.bit (b u v)]).aj=a u:=by change _=St _;rw[show (St fun v:Z m=>[Γ'.bit (b u v)])=(a u).M (fun x=>[x])by simp[a,SI]];exact List.flatMap_singleton' _
 rwa[c]at h
end qt
namespace hK
open a7 (ay aQ)
open bf (J)
open e5 (bj)
open d1 (dA)
inductive G where|aA (cz:Zb)|aR (cz:Zb)|bE (cz:Zb)|eF (l:gG)|I deriving Z0,Zc
def c8 (a:Zb):B:=if a then 10 else 9
def rK (a:Zb):AG B:=⟨4,c8 a,2,by cases a<;>decide,by decide,by cases a<;>decide⟩
def jX (a:Zb):G:=if a then .eF (.cY Z1 .aA)else .aA Zd
def zero (a:Zb):G:=if a then .bE Z1 else .I
def ax (a:G->Λ):G->ay B Λ| .aA s=>cJ (rK s) (a (.aA s)) (a (.aR s))| .aR s=>bB 2 4 (a (.aR s)) (a (.bE s))| .bE s=>dA (c8 s) (a (jX s)) (a (zero s))| .eF l=>r4 (fun q=>a (.eF q)) (a (.bE Zd)) l|.I=>Zl
def cI (M:Λ->ay B Λ)(a:G->Λ):=∀l,l≠.I->M (a l)=ax a l
def rz (n a:H):=a*(1+ji n)+1
def iG (n:H):=(2*n+2)+rz n n
def rV (n a:H):=a*(1+iG n)+1
def dH (n:H):=(2*n+2)+rV n n
section Full
variable{Λ:Type}(M:Λ->ay B Λ)(F:G->Λ)(P:cI M F){n:H}(D:Bo n)(π:Be n)(bg:S)
private def wZ:qt.vM B Λ n where
 l2:=M
 aA s:=F (.aA s)
 aR s:=F (.aR s)
 bE s:=F (.bE s)
 eF:=F (.eF (.cY Z1 .aA))
 I:=F .I
 aM:=rK
 U:=fun u v B7=>U n (aS D) (V (aB π)) u v 0 0 B7 bg
 cp s:=P (.aA s) (by simp)
 bk s:=P (.aR s) (by simp)
 aK s:=by cases s<;>exact P _ (by simp)
 nJ s q j B7:=by cases s<;>constructor<;>funext i<;>fin_cases i<;>rfl
include P in def x3 (a:S):let b:=fun w=>U n (aS D) (V (aB π)) 0 0 0 0 w bg
  Sa (O M) (J (F (.aA Z1)) (b a)) (Z7 (F .I) (b (aS (gT D π)++a))) (dH n):=by exact qt.bm (wZ M F P D π bg) (ji n) (gT D π) (yd M (fun l=>F (.eF l)) (F (.bE Zd)) (fun l=>P (.eF l) (by simp)) D π bg) a
end Full
lemma wv (n:H):dH n=23*n^4+6*n^3+9*n^2+6*n+3:=by unfold dH rV iG rz ji;ring
lemma wx{n aj:H}(d:n^2<=aj):dH n<=47*(aj+1)^2:=by
 have a:n<=aj+1:=by nlinarith
 have b:n^4<=(aj+1)^2:=by rw[show n^4=(n^2)^2 by ring];exact TE (by omega) _
 have c:n^3<=(aj+1)^2:=by rw[show n^3=n^2*n by ring,Zy (aj+1)];exact UX (by omega) a
 have e:aj+1<=(aj+1)^2:=by nlinarith
 rw[wv];omega
def aC:FinTM2:=Z8 (ax id) 1 3 (.aA false)
def xZ{n:H}(a:Bo n)(c:Be n)(b d:S):Sa aC.af (J (G.aA Z1) (U n (aS a) (V (aB c)) 0 0 0 0 b d)) (Z7 G.I (U n (aS a) (V (aB c)) 0 0 0 0 (aS (gT a c)++b) d)) (dH n):=x3 (ax id) id (fun _ _=>rfl) a c d b
def Fe{an e:Type}[Z0 an](M:e->ay (B⊕an) e)(d:G->e)(i:∀l,l≠.I->M (d l)=dV.dd d (ax id l)){n:H}(a:Bo n)(f:Be n)(c g:S)(h:AW an):let b:=fun Bp=>dV.aq (U n (aS a) (V (aB f)) 0 0 0 0 Bp g) h
  Sa (O M) (J (d (.aA Z1)) (b c)) (Z7 (d .I) (b (aS (gT a f)++c))) (dH n):=dV.j5 d h (ax id) M .I rfl i _ _ rfl (xZ a f c g)
end hK
open eo (Bp gl lk nF nY)
namespace d2
open a7 (aQ ay)
open bf (J)
open dV (aq)
open bX (aE)
abbrev B:=eo.B
abbrev Fn:=eo.G
abbrev e4:=hK.G
abbrev G:=Fn⊕e4
abbrev I:G:=Tg .I
abbrev sn:B:=gl e6.iZ
def iD (a:Fn):G:=if a=eo.I then Tg (.aA false)else Z9 a
def PN:(Z 14⊕Z 11)->(Z 20⊕Z 5)| Z9 i=>Z9 (![0,1,2,3,4,5,6,7,12,9,10,11,8,13] i)| Tg i=>![Z9 14,Z9 15,Z9 16,Z9 17,Z9 18,Z9 19,Tg 0,Tg 1,Tg 2,Tg 3,Tg 4] i
def It:(Z 20⊕Z 5)->(Z 14⊕Z 11)| Z9 i=>![Z9 0,Z9 1,Z9 2,Z9 3,Z9 4,Z9 5,Z9 6,Z9 7,Z9 12,Z9 9,Z9 10,Z9 11,Z9 8,Z9 13,Tg 0,Tg 1,Tg 2,Tg 3,Tg 4,Tg 5] i| Tg i=>Tg (![6,7,8,9,10] i)
def aM:(Z 14⊕Z 11)≃B:=(⟨PN,It,by decide,by decide⟩:(Z 14⊕Z 11)≃(Z 20⊕Z 5)).trans eo.pD
def ou (l:e4):ay (Z 14⊕Z 11) e4:=dd id (hK.ax id l)
def N:G->ay B G|Z9 l=>bW.bd (Sq B) iD (eo.N l)|Tg l=>bW.bd aM Tg (ou l)
def aC:FinTM2:=Z8 N nY sn (Z9 eo.aC.main)
def U (c:S)(n a b x y k t:H)(d f e:S):AW B:=Sb (eo.U c n a b x y k t d f) sn e
private def aU (a b x y k t:H)(d:S):AW (Z 11):=![[],[],[],[],W k,W t,W a,W b,W x,W y,d]
lemma kq (c g f:S)(n a b x y k t:H)(d:S):aq (hK.U n c g 0 0 0 0 f []) (aU a b x y k t d)∘aM.symm=U c n a b x y k t d g f:=by
  funext p;rcases p with ((h|i)|j)|e
  · rcases h with _|(_|i);·rfl
    ·rfl
    ·fin_cases i<;>rfl
  ·fin_cases i<;>rfl
  ·fin_cases j<;>rfl
  ·fin_cases e<;>rfl
lemma HG (c e:S)(n a b x y k t:H)(d:S):U c n a b x y k t d e []=eo.U c n a b x y k t d e:=by unfold U;exact SP _ _
private lemma eA (w:S):Zn aC w=bW.aG (Sq B) iD (Zn eo.aC w):=rfl
def eM{n:H}(a:Bo n):Bo n:=hK.gT a (bV.jS ⟨n,a⟩)
def AU (a b:H){n:H}(c:Bo n):aC.Cfg:=let x:=dz a
 let y:=dy b
 J I (U (aS c) n a b x y (dJ x y) (eH x y) (V (dv.dK c)) (V (bV.iB ⟨n,c⟩)) (aS (eM c)))
def NG{n:H}(c:Bo n)(f:Be n)(a b x y k t:H)(d:S):let r:=V (aB f)
  let ah:=fun Bp=>U (aS c) n a b x y k t d r Bp
  Sa aC.af (J (Tg (.aA false):G) (ah [])) (Z7 I (ah (aS (hK.gT c f)))) (hK.dH n):=by let r:=V (aB f);let g:=aS c;let i:=aS (hK.gT c f);let e:=aU a b x y k t d;have j:=hK.Fe ou id (fun _ _=>rfl) c f [] [] e;have h:=bW.eY aM Tg ou N .I rfl (fun _ _=>rfl) _ _ rfl j;change Sa aC.af (J (Tg (.aA Z1):G) (aq (hK.U n g r 0 0 0 0 [] []) e∘aM.symm)) (Z7 I (aq (hK.U n g r 0 0 0 0 (i++[]) []) e∘aM.symm)) _ at h;rw[Sj]at h;dsimp only;rw[<-kq g r [] n a b x y k t d,<-kq g r i n a b x y k t d];exact h
def gR (a b:H){n:H}(c:Bo n):=eo.gR a b c+hK.dH n
noncomputable def sy (a b:H){n:H}(c:Bo n):Sa aC.af (initList aC (aE a b c)) (Y (AU a b c)) (gR a b c):=by
 have f (l:Fn)(hl:l≠eo.I):N (iD l)=bW.bd (Sq B) iD (eo.N l):=by simp[iD,hl,N]
 have e:=bW.eY (Sq B) iD eo.N N eo.I rfl f _ _ rfl (eo.sy a b c);let x:=dz a;let y:=dy b;let k:=dJ x y;let t:=eH x y;let d:=V (dv.dK c);let r:=V (bV.iB ⟨n,c⟩);rw[eA];change Sa aC.af (bW.aG (Sq B) iD (initList eo.aC (aE a b c))) (Z7 (Tg (.aA false):G) (eo.U (aS c) n a b x y k t d r)) _ at e;rw[<-HG (aS c) r n a b x y k t d]at e;exact e5.bj e (NG c (bV.jS ⟨n,c⟩) a b x y k t d)
noncomputable def dt (a b:H):Cr:=eo.dt a b+SW 47*(TA+1)^2
lemma lG (a b:H){n:H}(c:Bo n):gR a b c<=(dt a b).eval (aE a b c).Ao:=by have d:=eo.lG a b c;have e:=hK.wx (bX.uw a b c);simpa only[gR,dt,Tc,TF,Uv,TR,TQ,Wa]using SJ d e
end d2
namespace oJ
open a7 (aQ)
open d2 (B sn U AU eM)
open e6 (mT mH)
def dT:Za B:=[nY,sn,lk,nF,gl Zs,gl mT,gl mH,Bp 0,Bp 1,Bp 3,Bp 4]
lemma Mb (d:S)(n a b x y k t:H)(f h g:S)(p:B)(c:p∉dT):U d n a b x y k t f h g p=[]:=by
  simp only[dT,Wd,List.not_mem_nil,or_false]at c;rcases p with ((q|i)|j)|e
  · rcases q with _|(_|i);·exact (c (by repeat first|exact We rfl|apply Vt|rfl)).elim
    ·rfl
    ·fin_cases i<;>first|rfl|exact (c (by repeat first|exact We rfl|apply Vt|rfl)).elim
  ·fin_cases i<;>first|rfl|exact (c (by repeat first|exact We rfl|apply Vt|rfl)).elim
  ·fin_cases j<;>first|rfl|exact (c (by repeat first|exact We rfl|apply Vt|rfl)).elim
  ·fin_cases e<;>rfl
lemma Mc (a b:H){n:H}(c:Bo n)(p:B)(d:p∉dT):(AU a b c).stk p=[]:=Mb _ _ _ _ _ _ _ _ _ _ _ p d
def rW (a b:H):H:=let x:=dz a
 let y:=dy b
 a+b+x+y+dJ x y+eH x y
lemma Oz (a b:H){n:H}(c:Bo n):let x:=dz a
 let y:=dy b
 dT.M (AU a b c).stk=[aS c,aS (eM c),V (aB (bV.jS ⟨n,c⟩)),V (dv.dK c),W n,W a,W b,W x,W y,W (dJ x y),W (eH x y)]:=rfl
def bD (s:AW B):=(dT.M fun p=>(s p).Ao).H0
lemma OV (a b:H){n:H}(c:Bo n):bD (AU a b c).stk<=4*n^2+2*n+rW a b:=by have e:=b0.eC (bV.jS ⟨n,c⟩);have f:=dv.jZ c;have d:=Oz a b c;change ((dT.M (AU a b c).stk).M Vr).H0<=_;rw[d];simp only[SG,Vk,Tr,List.sum_nil,bX.rN,W,Sn,rW];nlinarith
end oJ
namespace lB
open a7 (aQ ay)
open bf (J)
open dw (aE)
open bJ (a0)
open b3 (R)
abbrev cx:=S
abbrev hE:=bC×bC
def en (a:List hE):=aE (a.ah fun p=>[p.1,p.2])
def u5 (b:Zb)(p:hE):=if b then p.2 else p.1
def AU (a:List hE)(b:Bool):=V (a.M fun p=>(u5 b p).gU)
private lemma a4{A:Type*}{f:A->A}{x y z:A}{a b:H}(h:f^[a] x=y)(j:f^[b] y=z):f^[a+b] x=z:=by rw[Sk a b,Sf,h,j]
def ll{K L:Type}(Bb Bg:K)(a b:L):ay K L:=ck.c6 Bb (E b) fun s=>match s with|.bit true=>.push Bg Z4 (E a)|.comma=>.push Bg Z3 (E b)|_=>E a
lemma nG{K L:Type}[Z0 K](M:L->ay K L){Bb Bg:K}(j:Bb≠Bg)(e i:L)(k:M e=ll Bb Bg e i)(c:K->cx)(d:bC)(a Bp:cx):(Z6 M)^[bz d] (Z7 e (bI c Bb Bg (dw.a0 d++a) Bp))=Z7 i (bI c Bb Bg a ((a0 d.gU).A1++Bp)):=by
 let q:=fun (l:L)s t=>Z7 l (bI c Bb Bg s t);have g (b:Bool)(s t:cx):Z6 M (q e (.bit b::s) t)=q e s (if b then aL::t else t):=by cases b<;>simp[q,R,J,O,k,ll,ck.c6,Sd,E,fK,gz c j,gM c j,aL]
 have h (t:cx):Z6 M (q e (.comma::a) t)=q i a (.comma::t):=by simp[q,R,J,O,k,ll,ck.c6,Sd,E,fK,gz c j,gM c j]
 have m (n:H)(t:cx):(Z6 M)^[n+1] (q e (SK n (Zw Z1)++(Ze::a)) t)=q i a (Ze::t):=by induction n with|zero=>exact h t|succ n ih=>rw[Sg,TZ,Se,g];exact ih
 rcases d with⟨u,f⟩;change (Z6 M)^[u+f+1] (q e (((W u++SK f (.bit false))++[.comma])++a) Bp)=q i a ((a0 u).A1++Bp);simp only[Sh,SV];induction u generalizing Bp with|zero=>simpa[a0,W,Sh,q]using m f Bp|succ u ih=>
  rw[show u+1+f+1=(u+f+1)+1 by omega,Se];rw[show W (u+1)=aL::W u from Sg,TZ,g];have o:(a0 (u+1)).A1++Bp=(a0 u).A1++(aL::Bp):=by simp only[a0,W,Tp,List.reverse_replicate,Sh];rw[SE,Sh,SV]
  simpa only[ite_true,o]using ih (aL::Bp)
inductive aN where|aK|a6 (aP:Zb)|bA (aP:Zb)|I deriving Z0,Zc
abbrev Bb:Z 6:=0
abbrev aX:Z 6:=1
def B0 (b:Zb):Z 6:=if b then 3 else 2
def aO (b:Zb):Z 6:=if b then 5 else 4
def wg (b:Zb):aN:=if b then .aK else .a6 Zd
def wd (b:Zb):aN:=if b then .I else .bA Zd
def N:aN->ay (Z 6) aN|.aK=>.pop aX Z5 (.branch id (E (.a6 false)) (E (.bA false)))| .a6 b=>ll Bb (B0 b) (.a6 b) (wg b)| .bA b=>et.bB (B0 b) (aO b) (.bA b) (wd b)|.I=>Zl
def aC:FinTM2:=Z8 N Bb (aO false) .aK
def U (n:H)(s:cx)(r a:Zb->cx):Z 6->cx:=![s,W n,r Z1,r Zd,a Z1,a Zd]
private abbrev q (l:aN)(n:H)(s:cx)(r a:Zb->cx):=Z7 l (U n s r a)
private abbrev BR:=Z6 N
lemma CF (b:Zb)(n:H)(d:bC)(s:cx)(r a:Zb->cx):BR^[bz d] (q (.a6 b) n (dw.a0 d++s) r a)=q (wg b) n s (Sb r b ((a0 d.gU).A1++r b)) a:=by
 have c (w t):bI (U n [] r a) Bb (B0 b) w t=U n w (Sb r b t) a:=by cases b<;>funext i<;>fin_cases i<;>rfl
 have h:=nG N (Bb:=Bb) (Bg:=B0 b) (by cases b<;>decide) (.a6 b) (wg b) rfl (U n [] r a) d s (r b);rwa[c,c,SP]at h
lemma B5 (b:Zb)(n:H)(s:cx)(r a:Zb->cx):BR^[(r b).Ao+1] (q (.bA b) n s r a)=q (wd b) n s (Sb r b []) (Sb a b ((r b).A1++a b)):=by
 have c (w t):bI (U n s r a) (B0 b) (aO b) w t=U n s (Sb r b w) (Sb a b t):=by cases b<;>funext i<;>fin_cases i<;>rfl
 have h:=et.ks N (Bb:=B0 b) (Bg:=aO b) (by cases b<;>decide) (.bA b) (wd b) rfl (U n s r a) (r b) (a b);rwa[c,c,SP,SP]at h
def cQ:Za hE->H|[]=>1|p::ps=>1+bz p.1+bz p.2+cQ ps
private lemma aK (n:H)(s:cx)(r b:Zb->cx):BR (q .aK n s r b)=q (if n=0 then .bA Z1 else .a6 Z1) (n-1) s r b:=by
 let a:=fun _:Unit=>U 0 s r b;have c (i):d1.aq aX a i ()=U i s r b:=by funext k;fin_cases k<;>rfl
 cases n with|zero=>have h:=d1.os N aX .aK (.a6 Z1) (.bA Z1) rfl a ();rwa[c]at h| succ n=>have h:=d1.ma N aX .aK (.a6 Z1) (.bA Z1) rfl a n ();rwa[c,c]at h
private lemma aF (d:Za hE)(a:cx)(r c:Zb->cx):BR^[cQ d] (q .aK d.Ao (en d++a) r c)=q (.bA false) 0 a (fun b=>(AU d b).A1++r b) c:=by induction d generalizing r with|nil=>exact aK 0 a r c| cons p d ih=>
  let t:=en d++a;let l:=dw.a0 p.2++t;let s:=dw.a0 p.1++l;let v:=Sb r false ((a0 p.1.gU).A1++r false);let w:=Sb v true ((a0 p.2.gU).A1++v true);have g:BR^[1] (q .aK (d.Ao+1) s r c)=q (.a6 false) d.Ao s r c:=aK (d.Ao+1) s r c;have h:=CF false d.Ao p.1 l r c;have i:=CF true d.Ao p.2 t v c;have e:=a4 (a4 (a4 g h) i) (ih w);have aY:en (p::d)++a=s:=by simp[en,aE,s,l,t,Sh]
  have f:(fun b=>(AU d b).A1++w b)=(fun b=>(AU (p::d) b).A1++r b):=by funext b;cases b<;>simp[AU,w,v,u5,Tp,Sh]
  simpa only[cQ,Sl,aY,f]using e
def ba (a:List hE):=cQ a+((AU a false).Ao+1)+((AU a true).Ao+1)
lemma Gs (d:Za hE)(a:cx)(c:Zb->cx):BR^[ba d] (q .aK d.Ao (en d++a) (fun _=>[]) c)=q .I 0 a (fun _=>[]) (fun b=>AU d b++c b):=by
 let r (b:Bool):=(AU d b).A1;let y:=Sb c Z1 (AU d Z1++c Z1);have h:=aF d a (fun _=>[]) c;simp only[Sj]at h;have v:=B5 Z1 0 a r c;have w:=B5 Zd 0 a (Sb r Z1 []) y;simp only[r,SL,SN]at v;simp only[Ss (show Zd≠Z1 by decide),r,SL,SN]at w;have f:=a4 (a4 h v) w;have e:Sb (Sb r Z1 []) Zd []=fun _=>[]:=by funext b;cases b<;>rfl
 have g:Sb y Zd (AU d Zd++y Zd)=fun b=>AU d b++c b:=by funext b;cases b<;>rfl
 rwa[e,g]at f
def Gt (d:Za hE)(a:cx)(c:Zb->cx):Sa aC.af (J .aK (U d.Ao (en d++a) (fun _=>[]) c)) (Z7 .I (U 0 a (fun _=>[]) (fun b=>AU d b++c b))) (ba d):=⟨⟨_,Gs d a c⟩,Zf⟩
lemma Hw (p:hE)(a:Za hE):ba (p::a)=ba a+(1+bz p.1+bz p.2)+(p.1.gU+1)+(p.2.gU+1):=by simp only[ba,cQ,AU,SG,bJ.jk,Su,bJ.k5,u5,SC,ite_false,ite_true];omega
lemma d4 (a:Za hE)(n k:H)(c:∀p∈a,bz p.1≤n∧bz p.2≤k):ba a<=(2*(n+k)+1)*a.Ao+3:=by induction a with|nil=>simp[ba,cQ,AU]|cons p a ih=>obtain⟨hv,hl⟩:=c p Ub;have b:=ih (fun x hx=>c x (TM _ hx));rw[Hw,Sl,Nat.mul_succ];unfold bz at hv hl⊢;omega
def q0{n:H}(v:Z n):bC:=⟨v,n-(v+1:H)⟩
def dM{n k:H}(w:BX n k):Za hE:=w.M fun p=>(q0 p.1,q0 p.2)
lemma Hk{n:H}(v:Z n):bz (q0 v)=n:=by simp only[bz,q0];omega
lemma Ch{n k:H}(w:BX n k):AU (dM w) false=V (w.M fun p=>p.1.1)∧AU (dM w) true=V (w.M fun p=>p.2.1):=by simp[AU,dM,u5,q0,Td,SI]
lemma Mg{n k:H}(w:BX n k):ba (dM w)<=(2*(n+k)+1)*w.Ao+3:=by have h:=d4 (dM w) n k (by intro p hp;obtain⟨z,_,rfl⟩:=List.mem_map.mp hp;simp[Hk]);simpa[dM]using h
lemma Pj (b a:Za hE):en (b++a)=en b++en a:=by simp[en,aE]
lemma Mh{n k:H}(w:BX n k)(d:H):en (dM w)=en (dM (w.take d))++en (dM (w.drop d)):=by rw[<-Pj];exact Zg en (by simp[dM])
def r6{n k:H}(w:BX n k)(d:H)(g:d<=w.Ao)(a:cx)(c:Zb->cx):Sa aC.af (J .aK (U d (en (dM w)++a) (fun _=>[]) c)) (Z7 .I (U 0 (en (dM (w.drop d))++a) (fun _=>[]) (fun b=>V ((w.take d).M fun p=>if b then p.2.1 else p.1.1)++c b))) ((2*(n+k)+1)*d+3):=by
 have e:(w.take d).Ao=d:=by simp[UK,UR g]
 have f (b:Zb):AU (dM (w.take d)) b=V ((w.take d).M fun p=>if b then p.2.1 else p.1.1):=by
  cases b;·exact (Ch _).1
  ·exact (Ch _).2
 have h:=Gt (dM (w.take d)) (en (dM (w.drop d))++a) c;rw[<-Sh,<-Mh]at h;simp only[show (dM (w.take d)).Ao=d by simp only[dM,Th,e],f]at h;exact⟨h.toEvalsTo,h.steps_le_m.trans (by simpa only[e]using Mg (w.take d))⟩
end lB
open lB (cx)
namespace nk
open bf (J)
open lB (aN U N)
def vy{K L:Type}(c:K)(b a:L):a7.ay K L:=.peek c Z5 (.branch id (a7.E a) (a7.E b))
lemma DH{K L:Type}[Z0 K](M:L->a7.ay K L)(e:K)(d b c:L)(f:M d=vy e b c)(n:H)(a:K->cx)(g:a e=a7.W n):O M (J d a)=Z7 (if n=0 then b else c) a:=by cases n<;>simp[O,J,f,vy,Sd,g,a7.W,Sg,a7.E]
lemma HI (a:Bo 0)(b:Be 0):V (ch.aB b)=[]∧ea.cost a b=0:=by simp[ch.aB,ea.cost]
def Ff{K L:Type}[Z0 K](f:Z 6↪K)(e:aN->L)(M:L->a7.ay K L)(g:∀l,l≠.I->M (e l)=cm.bd f e (N l)){n k:H}(w:cF n k)(d:H)(q:d<=w.Ao)(a:cx)(c:Bool->cx)(x y:K->cx)(m:∀i,x (f i)=U d (dw.aE (fp.dM w)++a) (fun _=>[]) c i)(h:∀i,y (f i)=U 0 (dw.aE (fp.dM (w.drop d))++a) (fun _=>[]) (fun b=>V ((w.take d).M fun p=>if b then p.2.1 else p.1.1)++c b) i)(o:∀j,(∀i,f i≠j)->y j=x j):Sa (O M) (J (e .aK) x) (Z7 (e .I) y) ((2*(n+k)+1)*d+3):=cm.BR f e N M .aK .I rfl g Z1 Z1 _ _ x y m h o (lB.r6 w d q a c)
end nk
namespace fm
open a7 (aQ ay)
open bf (J)
open b3 (R)
inductive bb where|aD|bZ|cM|dG|eG|B0|aU deriving Z0
instance:Zc bb where
 elems:={.aD,.bZ,.cM,.dG,.eG,.B0,.aU}
 complete s:=by cases s<;>simp
abbrev B (m:H):=bb⊕Z m
abbrev bO{m:H}(s:bb):B m:=Z9 s
def ek (m:H):c1 (B m)where
 Bb:=bO .bZ
 Bg:=bO .dG
 B0:=bO .B0
 ee:=bO .cM
 aU:=bO .aU
 sd:=by simp
 ts:=by simp
 td:=by simp
 l8:=by simp
 js:=by simp
 jm:=by simp
def q4:Z 4↪bb:=⟨![.dG,.aD,.B0,.eG],by decide⟩
def jK (m:H):=q4.trans (SR:bb↪B m)
inductive G where|jU|add|aR|aJ|ez (pc:ga.G)|clear|I deriving Z0,Zc
def w2:ga.G->G|.I=>.clear|q=>.ez q
def N (m:H):G->ay (B m) G| .jU=>bf.ig (ek m) .add .aJ| .add=>bf.cJ (ek m).toAG .add .aR| .aR=>cy.bB (bO .B0) (bO .bZ) .aR .jU|.aJ=>cy.bB (bO .aU) (bO .cM) .aJ (.ez .ao)| .ez q=>ga.fX (jK m) w2 q|.clear=>a9.bR (bO .dG) .clear .I|.I=>Zl
def U{m:H}(n k v x q:H)(a:AW (Z m)):AW (B m)|Z9 .aD=>W n|Z9 .bZ=>W k|Z9 .cM=>W v|Z9 .dG=>W x|Z9 .eG=>W q|Z9 .B0|Z9 .aU=>[]|Tg j=>a j
def ba (n k v:H):=v*(2*k+4)+2+ga.c5 (v*k) n+(v*k%n+1)
private abbrev a4:=@dw.a4
variable{m:H}(Q:AW (Z m))
lemma EN (n k v:H):(Z6 (N m))^[ba n k v] (Z7 G.jU (U n k v 0 0 Q))=Z7 .I (U n k v 0 (k*v/n) Q):=by
 let a:=U n k v 0 0 Q;have d (x:H):(ek m).aq a (W k) (W x) [] (W v) []=U n k v x 0 Q:=by (funext j;rcases j with slot|j<;>first|(cases slot<;>rfl)|rfl)
 have h₁:=bf.n1 (N m) (ek m) .jU .add .aR .aJ (.ez .ao) rfl rfl rfl rfl a k v 0;rw[Si,d,d]at h₁;have c (x q:H):ga.a5 (jK m) a x n 0 q=U n k v x q Q:=by (funext j;rcases j with slot|j<;>first|(cases slot<;>rfl)|rfl)
 have e:ga.cI (N m) (jK m) w2:=by intro f hn;cases f<;>first|rfl|contradiction
 have h₂:=ga.AF (N m) (jK m) w2 e a (v*k) n 0;rw[Si,c,c]at h₂;let b:=v*k%n;let q:=v*k/n;have h₃:=a9.da (N m) (bO .dG) .clear .I rfl (U n k v b q Q);have g:Sb (U n k v b q Q) (bO .dG) []=U n k v 0 q Q:=by (funext j;rcases j with slot|j<;>first|(cases slot<;>rfl)|rfl)
 have h:(U n k v b q Q (bO .dG)).Ao=b:=by simp[U,W]
 rw[h,g]at h₃;rw[Ue k v];exact a4 (a4 h₁ h₂) h₃
lemma d4 (n k v:H):ba n k v<=11*v*k+4*v+6:=by have a:=ga.h8 (v*k) n;have b:=Nat.mod_le (v*k) n;unfold ba;nlinarith
end fm
namespace hH
open a7 (aQ ay)
open bf (J)
open bJ (a0)
open b3 (R)
abbrev B (m:H):=fm.B (m+5)
abbrev p{m:H}(x:fm.bb):B m:=Z9 x
abbrev Ds{m:H}(j:Z 5):B m:=Tg (Fin.castLE (by omega) j)
abbrev Ql{m:H}:B m:=Ds 0
def aO{m:H}(f:Zb):B m:=if f then Ds 2 else Ds 1
def bD{m:H}(f:Zb):B m:=if f then Ds 4 else Ds 3
def jP (m:H):AG (B m):=⟨p .aD,p .cM,p .B0,by simp,by simp,by simp⟩
def wM (m:H):AG (B m):=⟨p .eG,Ql,p .B0,by simp,by simp,by simp⟩
def ov (m:H)(f:Zb):AG (B m):=⟨p .cM,aO f,p .B0,by cases f<;>simp[aO],by simp,by cases f<;>simp[aO]⟩
inductive G where|ao|c4|i5|cK (pc:fm.G)|compare|aJ (o:Zh)|clear (o:Zh)|gl (f:Zb)|nI (f:Zb)|tW (f:Zb)|I deriving Z0,Zc
def tv:fm.G->G|.I=>.compare|pc=>.cK pc
def dT:Zh->G|.lt=>.i5|.eq=>.gl Z1|.gt=>.gl Zd
def N (m:H):G->ay (B m) G|.ao=>bf.cJ (jP m) .ao .c4| .c4=>cy.bB (p .B0) (p .aD) .c4 .i5| .i5=>.pop (p .cM) Z5 (.branch id (E (.cK .jU)) (E .I))|.cK pc=>bW.bd (Sq _) tv (fm.N (m+5) pc)|.compare=>d3.eT (wM m) .compare .aJ| .aJ o=>d3.eW (wM m) (.aJ o) (.clear o)| .clear o=>a9.bR (p .eG) (.clear o) (dT o)| .gl f=>.push (aO f) Z3 (.push (bD f) Z4 (E (.nI f)))| .nI f=>ck.dB (ov m f) (.nI f) (.tW f)|.tW f=>ck.dW (ov m f) (.tW f) .i5|.I=>Zl
def aC (m:H):FinTM2:=Z8 (N m) (p .aD) (aO false) .ao
structure Input (m:H)where
 n:H
 k:H
 j:H
 ext:AW (Z m)
structure C7 where
 bw:S:=[]
 fw:S:=[]
 bc:H:=0
 fc:H:=0
def Q{m:H}(i:Input m)(o:C7):Z (m+5)->S:=Uh (W i.j) (Uh o.bw (Uh o.fw (Uh (W o.bc) (Uh (W o.fc) i.ext))))
def U{m:H}(i:Input m)(o:C7)(v b:H):=fm.U i.n i.k v 0 b (Q i o)
def ey{m:H}(a:G)(i:Input m)(o:C7)(v b:H):=J a (U i o v b)
def pN:Zb->C7->C7|false,o=>{o with bw:=Ze::o.bw,bc:=o.bc+1}|true,o=>{o with fw:=Ze::o.fw,fc:=o.fc+1}
def sb:Zb->S->C7->C7|false,w,o=>{o with bw:=w}|true,w,o=>{o with fw:=w}
def rn (f:Zb)(o:C7):=if f then o.fw else o.bw
def il (b a:Bq)(o:C7):C7:=⟨V b++o.bw,V a++o.fw,o.bc+b.Ao,o.fc+a.Ao⟩
def aK (n k j v:H):=Zo (k*v/n) j
def iW (o:Zh)(v:H)(a8:C7):=match o with|.lt=>a8|.eq=>il [v] [] a8| .gt=>il [] [v] a8
def Br (n k j a:H)(o:Zh):=(Sx a).filter (fun v=>decide (aK n k j v=o))
def qb (v:H):Zh->H|.lt=>0|_=>2*v+3
def lT (n k j v:H):=1+fm.ba n k v+(2*min (k*v/n) j+2)+(k*v/n+1)+qb v (aK n k j v)
def cQ (n k j a:H):=((Sx a).M (lT n k j)).H0+1
def ba (n k j:H):=2*n+2+cQ n k j n
private abbrev a4:=@dw.a4
variable{m:H}(i:Input m)
private lemma wQ (o:C7):(Z6 (N m))^[2*i.n+2] (Y (ey .ao i o 0 0))=Y (ey .i5 i o i.n 0):=by
  have c (a:H):(jP m).aq (U i o 0 0) (W i.n) (W a) []=U i o a 0:=by
    (funext u;rcases u with slot|j;·cases slot<;>rfl
     · iterate 5 (refine Uh ?_ (fun j=>?_) j;rfl)
       rfl)
  have h:=bf.hY (N m) (jP m) .ao .c4 .i5 rfl rfl (U i o 0 0) i.n;have b:(jP m).aq (U i o 0 0) (W i.n) [] []=U i o 0 0:=c 0;rw[b,c]at h;exact h
lemma IW (o:C7)(v:H):(Z6 (N m))^[1] (Y (ey .i5 i o (v+1) 0))=Y (ey (.cK .jU) i o v 0):=by
  have fr:Sb (U i o (v+1) 0) (p .cM) (W v)=U i o v 0:=by
   funext u;rcases u with slot|j;·cases slot<;>rfl
   · iterate 5 (refine Uh ?_ (fun j=>?_) j;rfl)
     rfl
  simpa only[Z7,Z6,ey,R,J,O,N,Sd,E,SO,Tn,U,fm.U,W,Sg,List.head?_cons,List.tail_cons,Option.isSome_some,id_eq,cond_true]using congrArg (fun b=>Z7 (G.cK .jU) b) fr
lemma E0 (o:C7)(v:H):(Z6 (N m))^[fm.ba i.n i.k v] (Y (ey (.cK .jU) i o v 0))=Y (ey .compare i o v (i.k*v/i.n)):=by
 have c (pc:fm.G)(hn:pc≠.I):N m (tv pc)=bW.bd (Sq _) tv (fm.N (m+5) pc):=by cases pc<;>first|rfl|contradiction
 let An:Sa (O (fm.N (m+5))) (J fm.G.jU (U i o v 0)) (Z7 .I (U i o v (i.k*v/i.n))) (fm.ba i.n i.k v):=⟨⟨_,fm.EN (Q i o) i.n i.k v⟩,Zf⟩;let a:=bW.eY (Sq _) tv (fm.N (m+5)) (N m) .I rfl c _ _ rfl An;have b:a.steps=fm.ba i.n i.k v:=rfl;have h:=a.an;rw[b]at h;exact h
lemma Gk (o:C7)(v b:H):(Z6 (N m))^[2*min b i.j+2] (Y (ey .compare i o v b))=Y (ey (.clear (Zo b i.j)) i o v b):=d3.g2 (N m) (wM m) .compare .aJ .clear rfl (fun _=>rfl) (U i o v b) b i.j rfl rfl rfl
lemma F4 (o:C7)(v b:H)(c:Ordering):(Z6 (N m))^[b+1] (Y (ey (.clear c) i o v b))=Y (ey (dT c) i o v 0):=by
  have fr:Sb (U i o v b) (p .eG) []=U i o v 0:=by
   funext u;rcases u with slot|j;·cases slot<;>rfl
   · iterate 5 (refine Uh ?_ (fun j=>?_) j;rfl)
     rfl
  have h:=a9.da                                 (N      m) (p .eG)       (.clear c) (dT       c) rfl (U   i o v b);rw[fr,show (U   i o v b (p .eG)).Ao       =b by simp[U,fm.U,W]]                                 at h;exact h
lemma Bm (o:C7)(v:H)(f:Bool):(Z6 (N m))^[1] (Y (ey (.gl f) i o v 0))=Y (ey (.nI f) i (pN f o) v 0):=by
  let a:=U i o v 0;have c:bD (m:=m) f≠aO f:=by cases f<;>simp[bD,aO,Ds,Vs]
  have d:Sb (Sb a (aO f) (Ze::a (aO f))) (bD f) (aL::a (bD f))=U i (pN f o) v 0:=by
    cases f <;> (funext u;rcases u with slot|j;·cases slot<;>rfl
                 · iterate 5 (refine Uh ?_ (fun j=>?_) j;rfl)
                   rfl)
  simpa only[Z7,Z6,ey,J,R,O,N,Sd,E,SO,Tn,Ss c,a]using congrArg (fun b=>Z7 (G.nI f) b) d
private lemma y5 (o:C7)(v:H)(f:Bool):(Z6 (N m))^[2*v+2] (Y (ey (.nI f) i o v 0))=Y (ey .i5 i (sb f (W v++rn f o) o) v 0):=by
  have a (w:S):(ov m f).aq (U i o v 0) (W v) w []=U i (sb f w o) v 0:=by
    cases f <;> (funext u;rcases u with slot|j;·cases slot<;>rfl
                 · iterate 5 (refine Uh ?_ (fun j=>?_) j;rfl)
                   rfl)
  have b:sb f (rn f o) o=o:=by cases f<;>rfl
  have h:=ck.eI (N m) (ov m f) (.nI f) (.tW f) .i5 rfl rfl (U i o v 0) (W v) (rn f o);rw[a,a,b,show (W v).Ao=v by simp[W]]at h;exact h
private lemma q8 (o:C7)(v:H)(c:Zh):(Z6 (N m))^[qb v c] (Y (ey (dT c) i o v 0))=Y (ey .i5 i (iW c v o) v 0):=by cases c with|lt=>rfl|eq=>have h:=a4 (Bm i o v Z1) (y5 i (pN Z1 o) v Z1);simpa[qb,dT,iW,il,pN,sb,rn,a0,Sh,Sk 1]using h| gt=>have h:=a4 (Bm i o v Zd) (y5 i (pN Zd o) v Zd);simpa[qb,dT,iW,il,pN,sb,rn,a0,Sh,Sk 1]using h
lemma KE (o:C7)(v:H):(Z6 (N m))^[lT i.n i.k i.j v] (Y (ey .i5 i o (v+1) 0))=Y (ey .i5 i (iW (aK i.n i.k i.j v) v o) v 0):=a4 (a4 (a4 (a4 (IW i o v) (E0 i o v)) (Gk i o v _)) (F4 i o v _ _)) (q8 i o v _)
lemma CV (n k j v:H)(o:Zh):Br n k j (v+1) o=Br n k j v o++(if aK n k j v=o then[v]else[]):=by by_cases h:aK n k j v=o<;>simp[Br,Tj,h]
lemma MO (a b c d:Bq)(o:C7):il (a++c) (b++d) o=il a b (il c d o):=by simp[il,Sh,Sk,TC]
lemma kH (v:H)(o:C7):(Z6 (N m))^[cQ i.n i.k i.j v] (Y (ey .i5 i o v 0))=Y (ey .I i (il (Br i.n i.k i.j v .eq) (Br i.n i.k i.j v .gt) o) 0 0):=by
 induction v generalizing o with|zero=>
    have fr:Sb (U i o 0 0) (p .cM) []=U i o 0 0:=by
     funext u;rcases u with slot|j;·cases slot<;>rfl
     · iterate 5 (refine Uh ?_ (fun j=>?_) j;rfl)
       rfl
    simp[Br,cQ,il,ey,J,R,O,N,Sd,E,U,fm.U,W]|succ v ih=>
    have h:=a4    (KE         i o v) (ih (iW           (aK   i.n i.k i.j v) v o));have sJ   :cQ       i.n i.k i.j (v+1)=lT       i.n i.k i.j v+cQ       i.n i.k i.j v:=by simp[cQ,Tj,SH,Sk]
    rw[sJ,CV,CV,MO];cases eq:aK   i.n i.k i.j v<;>simpa[eq,iW,il]                using h
lemma KV (o:C7):(Z6 (N m))^[ba i.n i.k i.j] (Y (ey .ao i o 0 0))=Y (ey .I i (il (Br i.n i.k i.j i.n .eq) (Br i.n i.k i.j i.n .gt) o) 0 0):=a4 (wQ i o) (kH i i.n o)
def kv (n k j:H):=12*n*k+6*n+2*j+13
def bF (n k j:H):=2*n+3+n*kv n k j
lemma KD (n k j v:H)(b:v<=n):lT n k j v<=kv n k j:=by
 have c:=So k b;have h:=fm.d4 n k v;have q:=Vj (k*v) n;have a:=Nat.min_le_right (k*v/n) j;have w:qb v (aK n k j v)<=2*v+3:=by cases aK n k j v<;>simp[qb]
 unfold lT kv;nlinarith
lemma d4 (n k j:H):ba n k j<=bF n k j:=by
 have a (v:H)(hv:v<=n):cQ n k j v<=v*kv n k j+1:=by induction v with|zero=>simp[cQ]|succ v ih=>have b:=ih (by omega);have c:=KD n k j v (by omega);simp only[cQ,Tj,TO,UU,Vm,List.sum_singleton,SF]at b⊢;omega
 have h:=a n Zf;unfold ba bF;omega
def KW (o:C7):Sa (aC m).af (ey .ao i o 0 0) (Y (ey .I i (il (Br i.n i.k i.j i.n .eq) (Br i.n i.k i.j i.n .gt) o) 0 0)) (bF i.n i.k i.j):=⟨⟨_,KV i o⟩,d4 i.n i.k i.j⟩
end hH
open f7 (bL)
namespace oH
open hH (Br aK Input C7 U il bF B G N)
open jw (eO)
open f7 (cR)
open a7 (aQ ay)
open bf (J)
lemma AX (n:H):(Sr n).M Uz=Sx n:=by apply Tm<;>simp
lemma Hs{k:H}(j:Z k):(Sr k).drop (j.1+1)=(Sr k).filter (fun b=>decide (j<b)):=by
  have a:=List.drop_sublist (j.1+1) (Sr k);apply ZO (List.Pairwise.sublist a (Uo k)) ((Uo k).filter _);apply (ZK (a.nodup (TW k)) ((TW k).filter _)).mpr;intro b;simp only[List.mem_filter,TP,true_and,decide_eq_true_eq];constructor;·intro h;obtain⟨u,c,he⟩:=List.getElem_of_mem h;rw[List.getElem_drop]at he;have d:=Zg Uz he;simp only[UJ,Wg]at d;change j.1<b.1;omega
  · intro h;change j.1<b.1 at h;let u:=b.1-(j.1+1);have c:u<((Sr k).drop (j.1+1)).Ao:=by simp[u];omega
    apply List.mem_of_getElem (i:=u) (h:=c);apply Ty;simp[List.getElem_drop,u];omega
lemma Ia{n k:H}(a:0<k)(j:Z k)(e:Za (Z k)):((e.M (cR n a)).aj.filter (fun v=>decide (j<eO a v)))=((e.filter (fun r=>decide (j<r))).M (cR n a)).aj:=by induction e with|nil=>rfl|cons b bs ih=>
    by_cases h:j<b
    · have d:(cR n a b).filter (fun v=>decide (j<eO a v))=cR n a b:=by apply List.filter_eq_self.mpr;intro v hv;simp[(f7.pF a b v).mp hv,h]
      simp[h,d,ih]
    · have c:(cR n a b).filter (fun v=>decide (j<eO a v))=[]:=by apply List.filter_eq_nil_iff.mpr;intro v hv;simp[(f7.pF a b v).mp hv,h]
      simp[h,c,ih]
def db{k:H}(n:H)(a:0<k)(j:Z k):=((bL n a).drop (j.1+1)).aj
lemma Iy{k:H}(n:H)(a:0<k)(j:Z k):db n a j=(Sr n).filter (fun v=>decide (j<eO a v)):=by rw[<-f7.xe n a];unfold db bL;rw[<-List.map_drop,Hs,Ia]
lemma EC{k:H}(n:H)(a:0<k)(j:Z k):Br n k j n .eq=(cR n a j).M Uz:=by rw[Br,<-AX,List.filter_map];congr 1;apply List.filter_congr;intro v _;change decide (compare (k*v.1/n) j.1=.eq)=decide (eO a v=j);simp only[compare_eq_iff_eq,Vs];rfl
lemma Iz{k:H}(n:H)(a:0<k)(j:Z k):Br n k j n .gt=(db n a j).M Uz:=by rw[Br,<-AX,List.filter_map,Iy];congr 1;apply List.filter_congr;intro v _;change decide (compare (k*v.1/n) j.1=.gt)=decide (j<eO a v);simp only[compare_gt_iff_gt,TB];rfl
end oH
open d3 (g2)
namespace gH
open a7 (aQ ay)
open bf (J)
open b3 (R)
abbrev bb:=b5.bb
abbrev B (m:H):=b5.B (m+3)
abbrev vE:=b5.G
def ix (m:H):Z 3↪Z (m+3):=Vd (by omega)
inductive G where|iJ|vv (o:Zh)|bQ (rM:Zb)|uq (rM:Zb)(o:Zh)|cD (reverse:Zb)(pc:vE)|cW|I deriving Z0,Zc
def y1 (m:H):AG (B m)where
 Bb:=Z9 .Br
 Bg:=Z9 .cz
 B0:=Z9 .cV
 sd:=by simp
 ts:=by simp
 td:=by simp
def nV (m:H):AG (B m)where
 Bb:=Tg (ix m 0)
 Bg:=Tg (ix m 1)
 B0:=Z9 .cV
 sd:=by simp
 ts:=by simp
 td:=by simp
def qy (o:Zh):G:=if o=.eq then .I else .bQ (decide (o=.lt))
def yp (a:Zb)(o:Zh):Zb:=decide (o=.lt∨o=.eq∧a=Zd)
def zM (a:Zb)(o:Zh):G:=.cD (yp a o) .aA
def ta (a:Zb):vE->G|.I=>.cW|pc=>.cD a pc
def Ce:bb->bb|.Br=>.cz|.cz=>.Br|s=>s
def Pq:bb≃bb:=⟨Ce,Ce,by decide,by decide⟩
def aM (m:H)(a:Zb):B m≃B m:=if a then Pq.sumCongr (Sq _)else Sq _
def N (m:H):G->ay (B m) G| .iJ=>eT (y1 m) .iJ .vv| .vv o=>eW (y1 m) (.vv o) (qy o)| .bQ l=>eT (nV m) (.bQ l) (.uq l)| .uq l o=>eW (nV m) (.uq l o) (zM l o)| .cD Bv s=>bW.bd (aM m Bv) (ta Bv) (b5.N (m+3) s)|.cW=>.pop (Z9 .aO) (fun _ s=>decide (s=Y (.bit true))) (.branch id (.push (Tg (ix m 2)) Z4 (E .I)) (E .I))|.I=>Zl
def aC (m:H):FinTM2:=Z8 (N m) (Z9 .bm) (Tg (ix m 2)) .iJ
def Q{m:H}(a b Bp:H)(c:Z (m+3)->S)(i:Z (m+3)):=if i=ix m 2 then W Bp else if i=ix m 0 then W a else if i=ix m 1 then W b else c i
def U{m:H}(f u v a b Bp:H)(d e:S)(c:Z (m+3)->S):=b5.U f u v 0 d e (Q a b Bp c)
lemma L0{m}(d:Zb)(w u v a b c:H)(f g:S)(e:Z (m+3)->S):b5.U w (if d then v else u) (if d then u else v) 0 f g (Q a b c e)∘(aM m d).symm=U w u v a b c f g e:=by
 cases d<;>funext i<;>rcases i with s|j;·cases s<;>rfl
 ·rfl
 ·cases s<;>rfl
 ·rfl
private lemma wb{m n}(d:Zb)(i:Bo n)(u v:Z n)(a b c:H)(j:S)(g:Z (m+3)->S):let e:=if d then v else u
  let f:=if d then u else v
  (Z6 (N m))^[5*(e.1*n+f.1)+4*e.1+7] (Z7 (.cD d .aA) (U n u v a b c (aS i) j g))=Z7 .cW (U n u v a b c (aS i) (.bit (i e f)::j) g):=by
 dsimp only;let e:=if d then v else u;let f:=if d then u else v;have p (l:vE)(h:l≠.I):N m (ta d l)=bW.bd (aM m d) (ta d) (b5.N (m+3) l):=by cases l<;>first|rfl|contradiction
 let h:=bW.eY (aM m d) (ta d) (b5.N (m+3)) (N m) .I rfl p _ _ rfl (b5.kU i e f j (Q a b c g));have k:=h.an;change (Z6 (N m))^[5*(e.1*n+f.1)+4*e.1+7] (Z7 (.cD d .aA) (b5.U n e f 0 (aS i) j (Q a b c g)∘(aM m d).symm))=Z7 .cW (b5.U n e f 0 (aS i) (.bit (i e f)::j) (Q a b c g)∘(aM m d).symm)at k;have o:e.1=if d then v.1 else u.1:=by cases d<;>rfl
 have q:f.1=if d then u.1 else v.1:=by cases d<;>rfl
 simp only[o,q,L0]at k;cases d<;>simpa[e,f]using k
lemma cW{m}(n u v a b c:H)(g f:S)(d:Z (m+3)->S)(e:Zb):Z6 (N m) (Z7 .cW (U n u v a b c g (.bit e::f) d))=Z7 .I (U n u v a b (c+e.Ap) g f d):=by
  have l:U n u v a b c g (.bit e::f) d (Z9 .aO)=.bit e::f:=rfl;have k:Sb (U n u v a b c g (.bit e::f) d) (Z9 .aO) f=U n u v a b c g f d:=by
    funext i;rcases i with s|j;·cases s<;>rfl
    ·rfl
  have Bp:U n u v a b c g (.bit e::f) d (Tg (ix m 2))=W c:=by simp[U,b5.U,Q]
  have h:Sb (U n u v a b c g f d) (Tg (ix m 2)) (aL::W c)=U n u v a b (c+1) g f d:=by
    funext i;rcases i with s|j;·cases s<;>rfl
    · by_cases o:j=ix m 2;·subst j;simp[U,b5.U,Q,W,Sg]
      ·rw[Ss (by simpa using o)];simp[U,b5.U,Q,o]
  cases e<;>simp[R,J,O,N,Sd,E,l,k,Bp,h]
def dg (u v a b:H):=yp (decide (u<v)) (Zo a b)
lemma NW (u v a b:H):dg u v a b=decide (a<b∨a=b∧u<v):=by simp[dg,yp,Tq]
lemma Hv{n}(c:Bo n)(u v:Z n)(a b:H)(d:u≠v):(c (if dg u v a b then v else u) (if dg u v a b then u else v)).Ap=dQ.ft c (u,a) (v,b):=by
  rw[NW];by_cases h:a<b∨a=b∧u.1<v.1;·simp only[dQ.ft,d,Zk,TB,h,Zp,decide_true];cases c v u<;>rfl
  ·simp only[dQ.ft,d,Zk,TB,h,decide_false,SC];cases c u v<;>rfl
def ba (n u v a b:H):=2*min u v+2+if u=v then 0 else let c:=dg u v a b
  let r:=if c then v else u
  let s:=if c then u else v
  2*min a b+2+(5*(r*n+s)+4*r+7)+1
private lemma Bw{X:Type*}{f:X->X}{x y z:X}{i j:H}(h:f^[i] x=y)(k:f^[j] y=z):f^[i+j] x=z:=by rw[Sk i j,Sf,h,k]
lemma pJ{m n}(d:Bo n)(u v:Z n)(a b c:H)(g:S)(e:Z (m+3)->S):(Z6 (N m))^[ba n u v a b] (Z7 .iJ (U n u v a b c (aS d) g e))=Z7 .I (U n u v a b (c+dQ.ft d (u,a) (v,b)) (aS d) g e):=by
  let z:=U n u v a b c (aS d) g e;have first:=g2 (N m) (y1 m) .iJ .vv qy rfl (fun _=>rfl) z u.1 v.1 rfl rfl rfl;by_cases p:u=v
  · subst v;have A:qy (compare u.1 u.1)=.I:=by simp[qy]
    rw[A]at first;have x:dQ.ft d (u,a) (u,b)=0:=by simp[dQ.ft]
    have C:ba n u u a b=2*min u.1 u.1+2:=by simp[ba]
    simpa only[x,UV,C]using first
  · have q:u.1≠v.1:=fun h=>p (Ty h);let i:=decide (u.1<v.1);have y:z (nV m).Bb=W a:=by simp[z,U,b5.U,nV,Q]
    have ah:z (nV m).Bg=W b:=by simp[z,U,b5.U,nV,Q]
    have t:=g2 (N m) (nV m) (.bQ i) (.uq i) (zM i) rfl (fun _=>rfl) z a b y ah rfl;simp only[qy,Nat.compare_eq_eq,q,Zk,Tq]at first;have r:=wb (dg u v a b) d u v a b c g e;have w:=Bw first t;have AR:=Bw w r;let k:=if dg u v a b then v else u;let o:=if dg u v a b then u else v;have s:=cW n u v a b c (aS d) g e (d k o);have l:=Bw (f:=Z6 (N m)) AR (j:=1) (by simpa only[SO]using s);rw[Hv d u v a b p]at l;cases sw:dg u v a b<;>simpa[ba,q,z,k,o,sw,SH]using l
lemma d4{n}(u v:Z n)(a b:H):ba n u v a b<=5*n^2+6*n+2*min a b+5:=by
  let c:=dg u v a b;let r:Z n:=if c then v else u;let s:Z n:=if c then u else v;have d:=(b5.kU (fun _ _:Z n=>Z1) r s [] (fun _:Z 0=>[])).steps_le_m;change 5*(r.1*n+s.1)+4*r.1+7<=5*n^2+4*n at d;have f:r.1=if c then v.1 else u.1:=by cases h:c<;>simp[r,h]
  have g:s.1=if c then u.1 else v.1:=by cases h:c<;>simp[s,h]
  rw[f,g]at d;have j:=u.2;have i:=UD u.1 v.1;by_cases e:u.1=v.1;·simp only[ba,e,Zp,UV,Nat.min_self];omega
  ·simp only[ba,e,Zk];dsimp only[c]at d;omega
def x9{m n}(e:Bo n)(u v:Z n)(a b c:H)(f:S)(d:Z (m+3)->S):Sa (aC m).af (J .iJ (U n u v a b c (aS e) f d)) (Z7 .I (U n u v a b (c+dQ.ft e (u,a) (v,b)) (aS e) f d)) (5*n^2+6*n+2*min a b+5):=⟨⟨_,pJ e u v a b c f d⟩,d4 u v a b⟩
end gH
open ck (c6 eI)
open dQ (gB kF)
namespace eK
open a7 (aQ ay)
open bf (J)
open bJ (a0)
open dV (aq)
open ck (dB)
open a9 (bR)
open b3 (R)
open dQ (ft j4)
inductive zh where|An (lab:Zb)|dY (lab:Zb)|B0 deriving Z0,Zc
abbrev DP:=gH.B 0
abbrev B (m:H):=DP⊕(zh⊕Z m)
abbrev Bb (m:H)(a:Bool):B m:=Tg (Z9 (.An a))
abbrev dY (m:H)(a:Bool):B m:=Tg (Z9 (.dY a))
abbrev B0 (m:H):B m:=Tg (Z9 .B0)
def g4 (m:H):Zb->B m|false=>Z9 (Z9 .Br)|true=>Z9 (Tg (gH.ix 0 0))
inductive aN where|aA (lab:Zb)|aR (lab:Zb)|a6 (lab:Zb)|f4 (pc:gH.G)|clear (lab:Zb)|I|jT deriving Z0,Zc
def bY (m:H)(a:Zb):AG (B m)where
 Bb:=Bb m a
 Bg:=dY m a
 B0:=B0 m
 sd:=by simp
 ts:=by simp
 td:=by simp
def we:Zb->aN|false=>.a6 Zd| true=>.f4 .iJ
def eR:Zb->aN|false=>.clear Zd|true=>.a6 Z1
def uD:gH.G->aN|.I=>.clear Z1|l=>.f4 l
def N (m:H):aN->ay (B m) aN| .aA lab=>dB (bY m lab) (.aA lab) (.aR lab)| .aR lab=>dW (bY m lab) (.aR lab) (if lab then .a6 Z1 else .aA Zd)| .a6 lab=>c6 (dY m lab) (E (if lab then .jT else .I)) fun z=>if z=Ze then E (we lab)else if z=aL then .push (g4 m lab) Z4 (E (.a6 lab))else E .jT| .f4 pc=>dd uD (gH.N 0 pc)| .clear lab=>bR (g4 m lab) (.clear lab) (eR lab)| .I|.jT=>Zl
def aC (m:H):FinTM2:=Z8 (N m) (Bb m false) (Z9 (Tg (gH.ix 0 2))) (.aA false)
structure cb (m n:H)where
 D:Bo n
 cM:Z n
 aP:H
 B7:S
 ext:AW (Z m)
def zP{m}(s t w z b:S)(a:AW (Z m)):zh⊕Z m->S|Z9 (.An false)=>s|Z9 (.An true)=>t|Z9 (.dY false)=>w|Z9 (.dY true)=>z| Z9 .B0=>b|Tg i=>a i
def U{m n}(d:cb m n)(s t:S)(u b c:H)(w z a:S):AW (B m):=aq (gH.U (m:=0) n u d.cM b d.aP c (aS d.D) d.B7 (fun _=>[])) (zP s t w z a d.ext)
def gC{m n}(e:Zb)(d:cb m n)(s t:S)(f c:H)(g:S)(a:H)(b:S):=if e then U d s t f a c g b []else U d s t a f c b g []
private abbrev Bw:=@gH.Bw
variable{m n:H}(d:cb m n)(s t:S)(lab:Zb)(b4 c:H)(ow:S)
@[simp]private lemma QI (a:H)(inp:S):gC lab d s t b4 c ow a inp (dY m lab)=inp:=by cases lab<;>rfl
@[simp]private lemma IE (a:H)(inp:S):gC lab d s t b4 c ow a inp (g4 m lab)=W a:=by cases lab<;>rfl
lemma Df (a:H)(e x:S):Sb (gC lab d s t b4 c ow a e) (dY m lab) x=gC lab d s t b4 c ow a x:=by cases lab<;>funext p<;>rcases p with p|(p|p)<;>first|rfl|cases p with|An b=>cases b<;>rfl|dY b=>cases b<;>rfl|B0=>rfl
lemma Da (a b:H)(e:S):Sb (gC lab d s t b4 c ow a e) (g4 m lab) (W b)=gC lab d s t b4 c ow b e:=by cases lab<;>funext p<;>rcases p with (p|i)|p<;>first|rfl|cases p<;>rfl|fin_cases i<;>rfl
private lemma yk (x a:H)(b:S):(Z6 (N m))^[x+1] (Z7 (.a6 lab) (gC lab d s t b4 c ow a (a0 x++b)))=Z7 (we lab) (gC lab d s t b4 c ow (a+x) b):=by induction x generalizing a with|zero=>simp[a0,W,R,J,O,N,Sd,c6,E,Df]|succ x ih=>
  have h:Z6 (N m) (Z7 (.a6 lab) (gC lab d s t b4 c ow a (a0 (x+1)++b)))=Z7 (.a6 lab) (gC lab d s t b4 c ow (a+1) (a0 x++b)):=by have e:=Da d s t lab b4 c ow a (a+1) (a0 x++b);simp only[W,Sg]at e;simp[a0,W,Sg,R,J,O,N,Sd,c6,E,aL,Df,a7.W]at e⊢;exact e
  rw[Se,h,ih];rw[show a+1+x=a+(x+1)by omega]
lemma z8 (a:H)(b:S):(Z6 (N m))^[a+1] (Z7 (.clear lab) (gC lab d s t b4 c ow a b))=Z7 (eR lab) (gC lab d s t b4 c ow 0 b):=by have h:=a9.da (N m) (g4 m lab) (.clear lab) (eR lab) rfl (gC lab d s t b4 c ow a b);rw[IE]at h;have e:Sb (gC lab d s t b4 c ow a b) (g4 m lab) []=gC lab d s t b4 c ow 0 b:=Da d s t lab b4 c ow a 0 b;simpa only[Z7,W,Sn,e,a9.aG,J]using h
lemma Eo (u:Z n)(b c:H)(w z:S):(Z6 (N m))^[gH.ba n u d.cM b d.aP] (Z7 (.f4 .iJ) (U d s t u b c w z []))=Z7 (.clear false) (U d s t u b (c+ft d.D (u,b) (d.cM,d.aP)) w z []):=by
 have a (l:gH.G)(h:l≠.I):N m (uD l)=dd uD (gH.N 0 l):=by cases l<;>first|rfl|contradiction
 let h:=dV.j5 uD (zP s t w z [] d.ext) (gH.N 0) (N m) .I rfl a _ _ rfl (gH.x9 (m:=0) d.D u d.cM b d.aP c d.B7 (fun _=>[]));exact h.an
def f2{n}(p:List (Z n×H)):=V (p.M (fun x=>x.1.1))
def ej{n}(p:List (Z n×H)):=V (p.M Prod.snd)
def lT{m n}(d:cb m n)(x:Z n×H):=(x.1.1+1)+(x.2+1)+gH.ba n x.1 d.cM x.2 d.aP+(x.1.1+1)+(x.2+1)
def cQ{m n}(d:cb m n)(p:List (Z n×H)):=(p.M (lT d)).H0+1
lemma kH (p:Za (Z n×H))(Bp:H):(Z6 (N m))^[cQ d p] (Z7 (.a6 false) (U d s t 0 0 Bp (f2 p) (ej p) []))=Z7 .I (U d s t 0 0 (Bp+gB d.D p (d.cM,d.aP)) [] [] []):=by induction p generalizing Bp with|nil=>rfl|cons x p ih=>rcases x with⟨u,b⟩;let w:=f2 p;let z:=ej p;let a:=ft d.D (u,b) (d.cM,d.aP);have h₁:=yk d s t false 0 Bp (a0 b++z) u.1 0 w;have h₂:=yk d s t true u.1 Bp w b 0 z;have h₃:=Eo d s t u b Bp w z;have h₄:=z8 d s t false b (Bp+a) z u.1 w;have h₅:=z8 d s t Zd 0 (Bp+a) w b z;simp only[Si,gC,Zp,SC,Zk,we]at h₁ h₂;simp only[gC,Zp,SC,Zk,eR]at h₄ h₅;have c:=Bw (Bw (Bw (Bw (Bw h₁ h₂) h₃) h₄) h₅) (ih (Bp+a));simpa only[cQ,SG,Tr,lT,f2,ej,bJ.jk,gC,SC,Zk,Zp,w,z,a,gB,j4,SH]using c
lemma GA (c:H):(Z6 (N m))^[2*s.Ao+2] (Z7 (.aA false) (U d s t 0 0 c [] [] []))=Z7 (.aA true) (U d s t 0 0 c s [] []):=by
 have a (l w cp:S):(bY m Z1).aq (U d s t 0 0 c [] [] []) l w cp=U d l t 0 0 c w [] cp:=by
  funext p;rcases p with p|(p|p);·rfl
  ·cases p with|An b=>cases b<;>rfl|dY b=>cases b<;>rfl|B0=>rfl
  ·rfl
 simpa only[a,Sj]using eI (N m) (bY m Z1) (.aA Z1) (.aR Z1) (.aA Zd) rfl rfl (U d s t 0 0 c [] [] []) s []
lemma GB (c:H):(Z6 (N m))^[2*t.Ao+2] (Z7 (.aA true) (U d s t 0 0 c s [] []))=Z7 (.a6 false) (U d s t 0 0 c s t []):=by
 have a (l w cp:S):(bY m Zd).aq (U d s t 0 0 c s [] []) l w cp=U d s l 0 0 c s w cp:=by
  funext p;rcases p with p|(p|p);·rfl
  ·cases p with|An b=>cases b<;>rfl|dY b=>cases b<;>rfl|B0=>rfl
  ·rfl
 simpa only[a,Sj]using eI (N m) (bY m Zd) (.aA Zd) (.aR Zd) (.a6 Z1) rfl rfl (U d s t 0 0 c s [] []) t []
def ba{m n}(d:cb m n)(p:Za (Z n×H)):=2*(f2 p).Ao+2+(2*(ej p).Ao+2)+cQ d p
lemma MJ (p:Za (Z n×H))(Bp:H):(Z6 (N m))^[ba d p] (Z7 (.aA false) (U d (f2 p) (ej p) 0 0 Bp [] [] []))=Z7 .I (U d (f2 p) (ej p) 0 0 (Bp+gB d.D p (d.cM,d.aP)) [] [] []):=Bw (Bw (GA d (f2 p) (ej p) Bp) (GB d (f2 p) (ej p) Bp)) (kH d (f2 p) (ej p) p Bp)
lemma Mn (c:Bo n)(x y:Z n×H):ft c x y=ft c y x:=by rcases x with⟨u,a⟩;rcases y with⟨v,b⟩;simp only[ft,Vs,TB];split_ifs<;>first|rfl|omega
lemma sum_comm (p:Za (Z n×H)):gB d.D p (d.cM,d.aP)=kF d.D p (d.cM,d.aP):=by induction p with|nil=>rfl|cons x p ih=>simp only[gB,kF,j4]at ih⊢;rw[Mn d.D x (d.cM,d.aP),ih]
def bF{m n}(d:cb m n)(p:Za (Z n×H)):=4*((f2 p).Ao+(ej p).Ao)+p.Ao*(5*n^2+6*n+2*d.aP+5)+5
lemma d4 (p:Za (Z n×H)):ba d p<=bF d p:=by induction p with|nil=>simp[ba,bF,f2,ej,cQ]|cons x p ih=>have h:=gH.d4 x.1 d.cM x.2 d.aP;have a:=Nat.min_le_right x.2 d.aP;simp only[ba,bF,cQ,f2,ej,lT,SG,Tr,bJ.jk,Su,bJ.k5,Sl,Us,one_mul]at ih⊢;omega
def r6 (p:Za (Z n×H))(Bp:H):Sa (aC m).af (J (.aA false) (U d (f2 p) (ej p) 0 0 Bp [] [] [])) (Z7 .I (U d (f2 p) (ej p) 0 0 (Bp+gB d.D p (d.cM,d.aP)) [] [] [])) (bF d p):=⟨⟨_,MJ d p Bp⟩,d4 d p⟩
end eK
open a9 (da)
namespace eg
open a7 (aQ ay)
open bf (J n1)
open a9 (bR)
open eK (f2 ej)
open b3 (R)
open dQ (bq)
abbrev B:=eK.B 10
abbrev ext (i:Z 10):B:=Tg (Tg i)
abbrev Cv:B:=Z9 (Tg (gH.ix 0 2))
abbrev PY:B:=Z9 (Tg (gH.ix 0 1))
abbrev yB:B:=ext 6
abbrev vR:=eK.aN
inductive e4 where|first|di|fO deriving Z0
instance:Zc e4 where
 elems:={.first,.di,.fO}
 complete x:=by cases x<;>simp
inductive aN where|bG (fO:Zb)(pc:vR)|mul (p:e4)|add (p:e4)|aR (p:e4)|aJ (p:e4)|clear (p:e4)|I deriving Z0,Zc
def Dr:B->B
 | Z9 (Tg i)=>if i.1=2 then ext 2 else Z9 (Tg i)| Tg (Z9 (.An false))=>ext 0| Tg (Z9 (.An true))=>ext 1| Tg (Tg i)=>match i.1 with|0=>eK.Bb 10 Z1|1=>eK.Bb 10 Zd|2=>Cv|_=>ext i
 |p=>p
def Pp:B≃B:=⟨Dr,Dr,by decide,by decide⟩
def aM (a:Zb):B≃B:=if a then Pp else Sq _
def n5 (a:Zb):vR->aN| .I=>if a then .mul .first else .bG Zd (.aA Z1)|l=>.bG a l
def Bb:e4->B|.first=>Cv|.di=>ext 5|.fO=>ext 2
def Bg:e4->B|.first=>ext 5|.di|.fO=>yB
def ee:e4->B|.first|.di=>ext 3|.fO=>ext 4
def lE:e4->aN|.first=>.mul .di| .di=>.mul .fO| .fO=>.clear .first
def eR:e4->aN|.first=>.clear .di| .di=>.clear .fO|.fO=>.I
def ek (p:e4):c1 B where
 Bb:=Bb p
 Bg:=Bg p
 B0:=ext 7
 ee:=ee p
 aU:=ext 8
 sd:=by cases p<;>decide
 ts:=by cases p<;>decide
 td:=by cases p<;>decide
 l8:=by cases p<;>decide
 js:=by cases p<;>decide
 jm:=by cases p<;>decide
def N:aN->ay B aN| .bG sm pc=>bW.bd (aM sm) (n5 sm) (eK.N 10 pc)|.mul p=>ig (ek p) (.add p) (.aJ p)| .add p=>cJ (ek p).toAG (.add p) (.aR p)|.aR p=>bB (ext 7) (Bb p) (.aR p) (.mul p)|.aJ p=>bB (ext 8) (ee p) (.aJ p) (lE p)|.clear p=>bR (Bb p) (.clear p) (eR p)|.I=>Zl
def aC:FinTM2:=Z8 N (Z9 (Z9 .bm)) yB (.bG false (.aA false))
structure cb (n:H)where
 D:Bo n
 cM:Z n
 aP:H
 p:Za (Z n×H)
 s:Za (Z n×H)
 t:H
 db:H
 B7:S
 aU:S
def dT{n}(d:cb n)(a:Zb):=if a then d.s else d.p
def lY{n}(d:cb n)(a:Zb)(e b c:H):eK.cb 10 n where
 D:=d.D
 cM:=d.cM
 aP:=d.aP
 B7:=d.B7
 ext i:=match i.1 with|0=>f2 (dT d (!a))|1=>ej (dT d (!a))|2=>W e|3=>W d.t|4=>W d.db|5=>W b|6=>W c|7|8=>[]|_=>d.aU
def uF{n}(d:cb n)(a:Zb)(b f c e:H):=eK.U (lY d a f c e) (f2 (dT d a)) (ej (dT d a)) 0 0 b [] [] []
def U{n}(d:cb n)(a c b e:H):=uF d Z1 a c b e
lemma MD{n}(d:cb n)(c:Zb)(a e f g:H):uF d c a e f g∘(aM c).symm=U d (if c then e else a) (if c then a else e) f g:=by
  cases c;·rfl
  · funext k;rcases k with (s|i)|(r|j);·cases s<;>rfl
    ·fin_cases i<;>rfl
    ·cases r with|An b=>cases b<;>rfl|dY b=>cases b<;>rfl|B0=>rfl
    ·fin_cases j<;>rfl
def vb{n}(d:cb n)(p:Za (Z n×H)):=eK.ba (lY d Z1 0 0 0) p
private lemma aF{n}(d:cb n)(a:Zb)(b c e f:H):let i:=gB d.D (dT d a) (d.cM,d.aP)
  (Z6 N)^[vb d (dT d a)] (Z7 (.bG a (.aA false)) (U d (if a then c else b) (if a then b else c) e f))=Z7 (n5 a .I) (U d (if a then c else b+i) (if a then b+i else c) e f):=by
 dsimp only;have k (l:vR)(h:l≠.I):N (n5 a l)=bW.bd (aM a) (n5 a) (eK.N 10 l):=by cases l<;>first|rfl|contradiction
 let d':=lY d a c e f;let j:=dT d a;let h:=bW.eY (aM a) (n5 a) (eK.N 10) N .I rfl k _ _ rfl (eK.r6 d' j b);have g:=h.an;change (Z6 N)^[vb d j] (Z7 (.bG a (.aA false)) (uF d a b c e f∘(aM a).symm))=Z7 (n5 a .I) (uF d a (b+gB d.D j (d.cM,d.aP)) c e f∘(aM a).symm)at g;simpa only[MD]using g
def val:e4->H->H->H->H|.first,E1,_,_=>E1|.di,_,_,cL=>cL|.fO,_,el,_=>el
def w3:e4->H->H->H|.first,cL,_=>cL|.di,_,aT|.fO,_,aT=>aT
def pj{n}(d:cb n):e4->H|.first|.di=>d.t|.fO=>d.db
def n0 (a x:H):=a*(2*x+4)+2
def ye{n}(d:cb n)(p:e4)(a c b e:H):=let z:=w3 p b e+pj d p*val p a c b
 match p with|.first=>U d a c z e|.di|.fO=>U d a c b z
private lemma dG{n}(d:cb n)(p:e4)(c g e h:H):(Z6 N)^[n0 (pj d p) (val p c g e)] (Z7 (.mul p) (U d c g e h))=Z7 (lE p) (ye d p c g e h):=by
 let x:=val p c g e;let a:=w3 p e h;let f:=pj d p;have l:(ek p).aq (U d c g e h) (W x) (W a) [] (W f) []=U d c g e h:=by cases p<;>funext k<;>rcases k with (s|i)|(r|j);all_goals first|cases s<;>rfl|fin_cases i<;>rfl|fin_cases j<;>rfl|cases r with|An b=>cases b<;>rfl|dY b=>cases b<;>rfl|B0=>rfl
 have cq:(ek p).aq (U d c g e h) (W x) (W (a+f*x)) [] (W f) []=ye d p c g e h:=by cases p<;>funext k<;>rcases k with (s|i)|(r|j);all_goals first|cases s<;>rfl|fin_cases i<;>rfl|fin_cases j<;>rfl|cases r with|An b=>cases b<;>rfl|dY b=>cases b<;>rfl|B0=>rfl
 simpa only[l,cq,n0,x,f]using n1 N (ek p) (.mul p) (.add p) (.aR p) (.aJ p) (lE p) rfl rfl rfl rfl (U d c g e h) x f a
def wL{n}(d:cb n)(p:e4)(a e c b:H):=match p with|.first=>U d 0 e c b|.di=>U d a e 0 b|.fO=>U d a 0 c b
lemma clear{n}(d:cb n)(p:e4)(a e c g:H):(Z6 N)^[val p a e c+1] (Z7 (.clear p) (U d a e c g))=Z7 (eR p) (wL d p a e c g):=by
 have l:U d a e c g (Bb p)=W (val p a e c):=by cases p<;>rfl
 have f:Sb (U d a e c g) (Bb p) []=wL d p a e c g:=by cases p<;>funext k<;>rcases k with (s|i)|(r|j);all_goals first|cases s<;>rfl|fin_cases i<;>rfl|fin_cases j<;>rfl|cases r with|An b=>cases b<;>rfl|dY b=>cases b<;>rfl|B0=>rfl
 have h:=da N (Bb p) (.clear p) (eR p) rfl (U d a e c g);rw[l,f]at h;simpa only[Z7,W,Sn,a9.aG,J]using h
private abbrev Bw:=@gH.Bw
def oS (t f a b:H):=n0 t a+n0 t (t*a)+n0 f b+(a+1)+(t*a+1)+(b+1)
def ba{n}(d:cb n):=vb d d.p+vb d d.s+oS d.t d.db (gB d.D d.p (d.cM,d.aP)) (kF d.D d.s (d.cM,d.aP))
def aZ{n}(d:cb n):=bq d.D d.t d.p d.db d.s d.cM d.aP
lemma Os{n}(d:cb n)(Bp:H):(Z6 N)^[ba d] (Z7 (.bG false (.aA false)) (U d 0 0 0 Bp))=Z7 .I (U d 0 0 0 (Bp+aZ d)):=by
 let a:=gB d.D d.p (d.cM,d.aP);let b:=kF d.D d.s (d.cM,d.aP);have h₁:=aF d Z1 0 0 0 Bp;have h₂:=aF d Zd 0 a 0 Bp;have e:gB d.D d.s (d.cM,d.aP)=b:=eK.sum_comm (lY d Z1 0 0 0) d.s;simp only[dT,SC,Zk,Zp,Si,n5]at h₁ h₂;rw[e]at h₂;have h₃:=dG d .first a b 0 Bp;have h₄:=dG d .di a b (d.t*a) Bp;have h₅:=dG d .fO a b (d.t*a) (Bp+d.t*(d.t*a));have h₆:=clear d .first a b (d.t*a) (Bp+d.t*(d.t*a)+d.db*b);have h₇:=clear d .di 0 b (d.t*a) (Bp+d.t*(d.t*a)+d.db*b);have h₈:=clear d .fO 0 b 0 (Bp+d.t*(d.t*a)+d.db*b);simp only[ye,w3,val,pj,lE,Si]at h₃ h₄ h₅;simp only[wL,val,eR]at h₆ h₇ h₈;have h:=Bw (Bw (Bw (Bw (Bw (Bw (Bw h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈;have c:Bp+d.t*(d.t*a)+d.db*b=Bp+aZ d:=by simp only[aZ,bq,a,b];ring
 rw[c]at h;simpa only[ba,oS,a,b,SH]using h
def u9{n}(d:cb n)(a:Za (Z n×H)):=eK.bF (lY d Z1 0 0 0) a
def bF{n}(d:cb n):=u9 d d.p+u9 d d.s+oS d.t d.db d.p.Ao d.s.Ao
lemma d4{n}(d:cb n):ba d<=bF d:=by have a:=eK.d4 (lY d Z1 0 0 0) d.p;have b:=eK.d4 (lY d Z1 0 0 0) d.s;apply SJ (SJ a b);have e:gB d.D d.p (d.cM,d.aP)<=d.p.Ao:=dQ.va _ (fun _=>dQ.tg _ _ _) _;have c:kF d.D d.s (d.cM,d.aP)<=d.s.Ao:=dQ.va _ (fun _=>dQ.tg _ _ _) _;unfold oS n0;gcongr
def Ot{n}(d:cb n)(Bp:H):Sa aC.af (J (.bG false (.aA false)) (U d 0 0 0 Bp)) (Z7 .I (U d 0 0 0 (Bp+aZ d))) (bF d):=⟨⟨_,Os d Bp⟩,d4 d⟩
end eg
namespace dE
open a7 (aQ ay)
open bf (J)
open dV (aq)
open ck (dB)
open a9 (bR)
open b3 (R)
abbrev cb:=eg.cb
abbrev vW:=eg.aN
inductive Ei where|aD|aX|cP|gr|B0 deriving Z0
instance:Zc Ei where
 elems:={.aD,.aX,.cP,.gr,.B0}
 complete x:=by cases x<;>simp
inductive DF where|aD|mc|aX|bq|cP|gr|B0 deriving Z0
inductive qg where|mU|rQ|ob|po deriving Z0
instance:Zc qg where
 elems:={.mU,.rQ,.ob,.po}
 complete x:=by cases x<;>simp
inductive aN where|aA (aV:Zb)|aR (aV:Zb)|aK (first:Zb)|bq (first:Zb)(pc:vW)|compare|tH (o:Zh)|clear (a:qg)|cd|gs|I deriving Z0,Zc
abbrev B:=eg.B⊕Ei
def bO:DF->B|.aD=>Tg .aD| .mc=>Z9 eg.PY| .aX=>Tg .aX| .bq=>Z9 eg.yB| .cP=>Tg .cP| .gr=>Tg .gr| .B0=>Tg .B0
def g3 (a:Zb):DF:=if a then .mc else .aD
def k2 (a:Zb):DF:=if a then .cP else .aX
def hM (a:Zb):aN:=if a then .cd else .aK Zd
def bY (a:Zb):AG B:=⟨bO (g3 a),bO (k2 a),bO .B0,by cases a<;>decide,by cases a<;>decide,by cases a<;>decide⟩
def hV:AG B:=⟨bO .bq,bO .gr,bO .B0,by decide,by decide,by decide⟩
def kW:qg->DF|.mU=>.cP|.rQ=>.gr|.ob=>.bq|.po=>.mc
def eR:qg->aN|.mU=>.clear .rQ| .rQ=>.aA Zd| .ob=>.gs|.po=>.I
def jC (o:Zh):aN:=if o=.lt then .clear .mU else .clear .ob
def wh (first:Zb):aN:=if first then .clear .mU else .compare
def j3 (first:Zb):vW->aN|.I=>wh first|l=>.bq first l
def N:aN->ay B aN|.aA aV=>dB (bY aV) (.aA aV) (.aR aV)| .aR aV=>dW (bY aV) (.aR aV) (hM aV)|.aK first=>.pop (bO .aX) Z5 (.branch id (E (.bq first (.bG false (.aA false)))) (E (.clear .po)))| .bq first pc=>dd (j3 first) (eg.N pc)| .compare=>eT hV .compare .tH| .tH o=>eW hV (.tH o) (jC o)| .clear s=>bR (bO (kW s)) (.clear s) (eR s)|.cd=>bB (bO .bq) (bO .gr) .cd .gs| .gs=>.push (bO .mc) Z4 (E (.aK false))|.I=>Zl
def aC:FinTM2:=Z8 N (Tg .aD) (Tg .cP) (.aA false)
def jt (k i f c a b t:H):DF->H|.aD=>k|.mc=>i|.aX=>f|.bq=>c|.cP=>a|.gr=>b|.B0=>t
def f5{n}(d:cb n)(r:DF->H):AW B:=aq (eg.U {d with aP:=r .mc} 0 0 0 (r .bq)) (fun s=>W (r (match s with|.aD=>.aD|.aX=>.aX|.cP=>.cP|.gr=>.gr|.B0=>.B0)))
def U{n}(d:cb n)(k i f c a b:H):=f5 d (jt k i f c a b 0)
@[simp]private lemma get{n}(d:cb n)(r:DF->H)(s:DF):f5 d r (bO s)=W (r s):=by cases s<;>rfl
lemma set{n}(d:cb n)(r:DF->H)(s:DF)(v:H):Sb (f5 d r) (bO s) (W v)=f5 d (Sb r s v):=by cases s<;>(funext ix;fin_cases ix<;>rfl)
@[simp]private lemma oi (k i f c a b t v:H)(s:DF):Sb (jt k i f c a b t) s v=jt (if s=.aD then v else k) (if s=.mc then v else i) (if s=.aX then v else f) (if s=.bq then v else c) (if s=.cP then v else a) (if s=.gr then v else b) (if s=.B0 then v else t):=by cases s<;>funext r<;>cases r<;>rfl
private abbrev Bw:=@gH.Bw
variable{n:H}(d:cb n)
def aZ (i:H):=eg.aZ {d with aP:=i}
def uY (i:H):=eg.ba {d with aP:=i}
lemma yC (first:Zb)(k i f a b:H):(Z6 N)^[uY d i] (Z7 (.bq first (.bG false (.aA false))) (U d k i f 0 a b))=Z7 (wh first) (U d k i f (aZ d i) a b):=by
 have m (l:vW)(h:l≠.I):N (j3 first l)=dd (j3 first) (eg.N l):=by cases l<;>first|rfl|contradiction
 let r:=jt k i f 0 a b 0;let e:=fun s:Ei=>W (r (match s with|.aD=>.aD|.aX=>.aX| .cP=>.cP|.gr=>.gr| .B0=>.B0));let h:=dV.j5 (j3 first) e eg.N N .I rfl m _ _ rfl (eg.Ot {d with aP:=i} 0);have g:=h.an;have n (c:H):aq (eg.U {d with aP:=i} 0 0 0 c) e=U d k i f c a b:=by
  funext ix;rcases ix with j|s;·rfl
  ·cases s<;>rfl
 change (Z6 N)^[uY d i] (Z7 (.bq first (.bG false (.aA false))) (aq (eg.U {d with aP:=i} 0 0 0 0) e))=Z7 (wh first) (aq (eg.U {d with aP:=i} 0 0 0 (0+aZ d i)) e)at g;simpa only[n,Si]using g
private lemma mB (s:qg)(r:DF->H):(Z6 N)^[r (kW s)+1] (Z7 (.clear s) (f5 d r))=Z7 (eR s) (f5 d (Sb r (kW s) 0)):=by have h:=da N (bO (kW s)) (.clear s) (eR s) rfl (f5 d r);have a:Sb (f5 d r) (bO (kW s)) []=f5 d (Sb r (kW s) 0):=set d r (kW s) 0;simpa only[Z7,get,a,W,Sn,J,a9.aG]using h
lemma tK (a:Zb)(r:DF->H)(g:r (k2 a)=0)(c:r .B0=0):(Z6 N)^[2*r (g3 a)+2] (Z7 (.aA a) (f5 d r))=Z7 (hM a) (f5 d (Sb r (k2 a) (r (g3 a)))):=by
 have e:(bY a).aq (f5 d r) (W (r (g3 a))) [] []=f5 d r:=by
  have b:(bY a).aq (f5 d r) (W (r (g3 a))) (W (r (k2 a))) (W (r .B0))=f5 d r:=by cases a<;>(funext ix;fin_cases ix<;>rfl)
  simpa only[g,c,W,Uu]using b
 have f:(bY a).aq (f5 d r) (W (r (g3 a))) (W (r (g3 a))) []=f5 d (Sb r (k2 a) (r (g3 a))):=by
  have b:(bY a).aq (f5 d r) (W (r (g3 a))) (W (r (g3 a))) (W (r .B0))=f5 d (Sb r (k2 a) (r (g3 a))):=by cases a<;>(funext ix;fin_cases ix<;>rfl)
  simpa only[c,W,Uu]using b
 have h:=eI N (bY a) (.aA a) (.aR a) (hM a) rfl rfl (f5 d r) (W (r (g3 a))) [];rw[Sj,e,f]at h;simpa only[W,Sn]using h
lemma LG (k i f c a:H):(Z6 N)^[c+1] (Z7 .cd (U d k i f c a 0))=Z7 .gs (U d k i f 0 a c):=by
 have b:bI (U d k i f c a 0) (bO .bq) (bO .gr) (W c) (W 0)=U d k i f c a 0:=by (funext ix;fin_cases ix<;>rfl)
 have e:bI (U d k i f c a 0) (bO .bq) (bO .gr) [] (W c)=U d k i f 0 a c:=by (funext ix;fin_cases ix<;>rfl)
 have h:=cy.ks N (U d k i f c a 0) (An:=bO .bq) (a8:=bO .gr) (cd:=aN.cd) (bT:=aN.gs) (by decide) rfl c 0;simpa only[Z7,cy.aG,J,Si,b,e]using h
lemma Dp (k i f a b:H):Z6 N (Z7 .gs (U d k i f 0 a b))=Z7 (.aK false) (U d k (i+1) f 0 a b):=by change Z7 (aN.aK false) (Sb (U d k i f 0 a b) (bO .mc) (aL::U d k i f 0 a b (bO .mc)))=_;simp only[U,get,jt];rw[show aL::W i=W (i+1)by simp[W,Sg],set];simp only[oi,Zz,Zk,Zp]
def qu (i c a b:H):=(a+1)+(b+1)+(2*i+2)+(c+1)+1
lemma zC (k i f c a b:H):(Z6 N)^[qu i c a b] (Z7 (.clear .mU) (U d k i f c a b))=Z7 (.aK false) (U d k (i+1) f 0 i c):=by have h₁:=mB d .mU (jt k i f c a b 0);have h₂:=mB d .rQ (jt k i f c 0 b 0);have h₃:=tK d Zd (jt k i f c 0 0 0) rfl rfl;simp only[kW,eR,oi,Zz,Zk,Zp]at h₁ h₂;simp only[k2,g3,hM,Zp,oi,Zz,Zk]at h₃;exact Bw (Bw (Bw (Bw h₁ h₂) h₃) (LG d k i f c i)) (j:=1) (by simpa only[SO]using Dp d k i f i c)
lemma Ny (k i f c a b:H):(Z6 N)^[c+1+1] (Z7 (.clear .ob) (U d k i f c a b))=Z7 (.aK false) (U d k (i+1) f 0 a b):=by have e:=mB d .ob (jt k i f c a b 0);simp only[kW,eR,oi,Zz,Zk,Zp]at e;exact Bw e (j:=1) (by simpa only[SO,U]using Dp d k i f a b)
def gJ (a:Option H):=a.AR 0
def jD (a:Option H):=(a.M (aZ d)).AR 0
def choose (b:Zi H)(i:H):=match b with|none=>some i|some a=>if aZ d i<aZ d a then some i else some a
def nw (i:H)(b:Zi H):=uY d i+match b with|none=>qu i (aZ d i) 0 0| some a=>(2*min (aZ d i) (aZ d a)+2)+if aZ d i<aZ d a then qu i (aZ d i) a (aZ d a)else aZ d i+1+1
lemma ED (k i f:H)(e:Zi H):(Z6 N)^[nw d i e] (Z7 (.bq e.isNone (.bG false (.aA false))) (U d k i f 0 (gJ e) (jD d e)))=Z7 (.aK false) (U d k (i+1) f 0 (gJ (choose d e i)) (jD d (choose d e i))):=by cases e with|none=>exact Bw (yC d Zd k i f 0 0) (zC d k i f (aZ d i) 0 0)|some a=>
    let c:=aZ d i;let b:=aZ d a;let r:=U d k i f c a b;have g:=g2 N hV .compare .tH jC rfl (fun _=>rfl) r c b rfl rfl rfl;by_cases h:c<b
    · have l:jC (Zo c b)=.clear .mU:=by simp[jC,Tq,h]
      rw[l]at g;have j:=Bw (yC d Z1 k i f a b) (Bw g (zC d k i f c a b));simpa only[nw,choose,Option.isNone_some,gJ,jD,Ti,Tx,ZJ (show aZ d i<aZ d a from h),c,b]using j
    · have l:jC (Zo c b)=.clear .ob:=by simp[jC,Tq,h]
      rw[l]at g;have j:=Bw (yC d Z1 k i f a b) (Bw g (Ny d k i f c a b));simpa only[nw,choose,Option.isNone_some,gJ,jD,Ti,Tx,Zt (show¬aZ d i<aZ d a from h),c,b]using j
private lemma dA (first:Zb)(k i f a b:H):Z6 N (Z7 (.aK first) (U d k i (f+1) 0 a b))=Z7 (.bq first (.bG false (.aA false))) (U d k i f 0 a b):=by
 let r:=jt k i (f+1) 0 a b 0;have e:U d k i (f+1) 0 a b (bO .aX)=aL::W f:=by simp[U,get,jt,W,Sg]
 have c:Sb (U d k i (f+1) 0 a b) (bO .aX) (W f)=U d k i f 0 a b:=by simpa only[r,U,oi,Zz,Zk,Zp]using set d r .aX f
 simp only[Z7,Z6,R,Tn,J,O,N,Sd,e,List.head?_cons,Option.isSome_some,id_eq,cond_true,List.tail_cons,E,c]
lemma gE (first:Zb)(k i a b:H):(Z6 N)^[1+(i+1)] (Z7 (.aK first) (U d k i 0 0 a b))=Z7 .I (U d k 0 0 0 a b):=by
 have h:Z6 N (Z7 (.aK first) (U d k i 0 0 a b))=Z7 (.clear .po) (U d k i 0 0 a b):=by have e:U d k i 0 0 a b (bO .aX)=[]:=rfl;have g:Sb (U d k i 0 0 a b) (bO .aX) []=U d k i 0 0 a b:=SP _ _;simp[R,J,O,N,Sd,e,E,g]
 have c:=mB d .po (jt k i 0 0 a b 0);simp only[kW,eR,oi,Zz,Zk,Zp]at c;exact Bw (f:=Z6 N) (i:=1) (by simpa only[SO,U]using h) c
def b7 (b i:H)(a:Zi H):=(Vb i b).foldl (choose d) a
def jb:H->H->Zi H->H|0,i,_=>1+(i+1)| r+1,i,Ec=>1+nw d i Ec+jb r (i+1) (choose d Ec i)
@[simp]private lemma FM (i:H)(Ec:Zi H):(choose d Ec i).isNone=Z1:=by cases Ec with|none=>rfl|some a=>by_cases h:aZ d i<aZ d a<;>simp[choose,h]
lemma rL (k r i:H)(a:Zi H):(Z6 N)^[jb d r i a] (Z7 (.aK a.isNone) (U d k i r 0 (gJ a) (jD d a)))=Z7 .I (U d k 0 0 0 (gJ (b7 d r i a)) (jD d (b7 d r i a))):=by induction r generalizing i a with|zero=>exact gE d a.isNone k i (gJ a) (jD d a)| succ r ih=>have b:=ih (i+1) (choose d a i);rw[FM]at b;exact Bw (Bw (i:=1) (dA d a.isNone k i r (gJ a) (jD d a)) (ED d k i r a)) b
lemma Em (b:Bq)(i:H):choose d (b.argmin (aZ d)) i=(b++[i]).argmin (aZ d):=by rw[Uc];cases h:b.argmin (aZ d)with|none=>rfl|some a=>rfl
lemma In (b a:Bq):b.foldl (choose d) (a.argmin (aZ d))=(a++b).argmin (aZ d):=by induction b generalizing a with|nil=>simp|cons x b ih=>rw[List.foldl_cons,Em,ih];simp
def cP (k:H):=(Sx k).argmin (aZ d)
def ba (k:H):=2*k+2+jb d k 0 Zs
lemma xq (k:H):(Z6 N)^[ba d k] (Z7 (.aA false) (U d k 0 0 0 0 0))=Z7 .I (U d k 0 0 0 (gJ (cP d k)) (jD d (cP d k))):=by
 have a:=tK d Z1 (jt k 0 0 0 0 0 0) rfl rfl;simp only[k2,g3,hM,SC,Zk,oi,Zz,Zp]at a;have b:=rL d k k 0 Zs;have c:b7 d k 0 Zs=cP d k:=by simpa[b7,cP,W1]using In d (Vb 0 k) []
 rw[c]at b;exact Bw a b
def kr:=d.t^2*d.p.Ao+d.db*d.s.Ao
def r2 (k:H):=eg.bF {d with aP:=k}+4*kr d+3*k+10
def bF (k:H):=2*k+2+k*(r2 d k+1)+(k+2)
private lemma vo (i:H):aZ d i<=kr d:=dQ.C5 d.D d.t d.p d.db d.s d.cM i
lemma Oq{i k:H}(a:i<=k):uY d i<=eg.bF {d with aP:=k}:=by apply (eg.d4 {d with aP:=i}).trans;simp only[eg.bF,eg.u9,eK.bF,eg.lY];gcongr
lemma EG (k i:H)(b:Zi H)(c:i<=k)(e:gJ b<=k):nw d i b<=r2 d k:=by have h:=Oq d c;have g:=vo d i;unfold r2;cases b with|none=>simp only[nw,qu];omega|some a=>have f:=vo d a;change a<=k at e;have j:=UD (aZ d i) (aZ d a);simp only[nw,qu];split<;>omega
lemma Lj (k r i:H)(b:Zi H)(f:i+r<=k)(c:gJ b<=k):jb d r i b<=r*(r2 d k+1)+(k+2):=by induction r generalizing i b with|zero=>simp only[jb,UI,Si];omega|succ r ih=>
  have e:gJ (choose d b i)<=k:=by cases b with|none=>change i<=k;omega|some a=>change a<=k at c;by_cases h:aZ d i<aZ d a<;>simp[choose,gJ,h]<;>omega
  have h₁:=EG d k i b (by omega) c;have h₂:=ih (i+1) (choose d b i) (by omega) e;simp only[jb,SF];omega
lemma d4 (k:H):ba d k<=bF d k:=by have h:=Lj d k k 0 Zs (by omega) (TX _);unfold ba bF;omega
def IT (k:H):Sa aC.af (J (.aA Z1) (U d k 0 0 0 0 0)) (Z7 .I (U d k 0 0 0 (gJ (cP d k)) (jD d (cP d k)))) (bF d k):=⟨⟨_,xq d k⟩,d4 d k⟩
def iC{k}(a:BX n k):=a.M (fun x=>(x.1,x.2.1))
def sQ{k}(b:Bo n)(v:Z n)(p s:BX n k)(t f:H)(a c:S):cb n:=⟨b,v,0,iC p,iC s,t,f,a,c⟩
lemma Lq{α c:Type*}(f:α->c)(g:c->H)(h:α->H)(d:∀a,g (f a)=h a)(b:List α):(b.M f).argmin g=(b.argmin h).M f:=by induction b using UF with|nil=>rfl|append_singleton b x ih=>simp only[TO,UU,Uc,ih];cases ho:b.argmin h with|none=>rfl|some y=>simp only[Ti,d];split<;>rfl
lemma Ll{k}(b:Bo n)(v:Z n)(p s:BX n k)(t f:H)(c e:S)(a:Z k):aZ (sQ b v p s t f c e) a=dQ.bq b t p f s v a:=by
  have d (x y:Z n×Z k):dQ.ft b (x.1,x.2.1) (y.1,y.2.1)=dQ.ft b x y:=by simp only[dQ.ft,TB,Vs]
  change t^2*dQ.gB b (iC p) (v,a.1)+f*dQ.kF b (iC s) (v,a.1)=_;unfold dQ.bq;congr 2;·unfold dQ.gB iC;induction p with|nil=>rfl|cons x xs ih=>simp only[SG,dQ.j4,d x (v,a),ih]
  ·unfold dQ.kF iC;induction s with|nil=>rfl|cons x xs ih=>simp only[SG,dQ.j4,d (v,a) x,ih]
lemma L1{k}[Zj k](a:Bo n)(v:Z n)(p s:BX n k)(t f:H)(b c:S):gJ (cP (sQ a v p s t f b c) k)=(dQ.ia a t p f s v:H):=by
 have d:(Sr k).M Uz=Sx k:=by apply Tm (by simp);simp
 unfold gJ cP dQ.ia;rw[<-d,Lq Uz _ _ (Ll a v p s t f b c)];cases (Sr k).argmin (dQ.bq a t p f s v)<;>rfl
end dE
namespace d0
open a7 (aQ ay)
open bf (J)
open dV (aq)
open ck (dB)
open bJ (a0)
open b3 (R)
open dQ (ia)
open kM (BS)
inductive Ei where|cR|Bv|Bx|bQ deriving Z0
instance:Zc Ei where
 elems:={.cR,.Bv,.Bx,.bQ}
 complete x:=by cases x<;>decide
abbrev B:=dE.B⊕Ei
abbrev vN:=dE.aN
abbrev cM:B:=Z9 (Z9 (Z9 (Z9 .cz)))
abbrev cP:B:=Z9 (Tg .cP)
abbrev bq:B:=Z9 (Tg .gr)
abbrev Me:B:=Z9 (Z9 (Tg (Z9 (.An false))))
abbrev Mf:B:=Z9 (Z9 (Tg (Z9 (.An true))))
inductive fP where|Bx|lZ|l0 deriving Z0
instance:Zc fP where
 elems:={.Bx,.lZ,.l0}
 complete x:=by cases x<;>decide
inductive aN where|reverse|aK|a6|k6 (pc:vN)|comma|aP|g1|qN|aA (c:fP)|aR (c:fP)|I|jT deriving Z0,Zc
def g3:fP->B| .Bx=>Tg .cR|.lZ=>Me|.l0=>Mf
def k2:fP->B|.Bx|.lZ=>Tg .Bx| .l0=>Tg .bQ
def hM:fP->aN|.Bx=>.aA .lZ| .lZ=>.aA .l0|.l0=>.I
def bY (c:fP):AG B where
 Bb:=g3 c
 Bg:=k2 c
 B0:=Tg .Bv
 sd:=by cases c<;>decide
 ts:=by cases c<;>decide
 td:=by cases c<;>decide
def F:vN->aN|.I=>.comma|l=>.k6 l
def N:aN->ay B aN|.reverse=>et.bB (Tg .cR) (Tg .Bv) .reverse .aK| .aK=>.peek (Tg .Bv) Z5 (.branch id (.pop (Tg .Bv) (fun _ x=>decide (x=Y .comma)) (.branch id (.push (Tg .cR) Z3 (E .a6)) (E .jT))) (E (.aA .Bx)))|.a6=>.peek (Tg .Bv) (fun _ x=>decide (x=Y aL)) (.branch id (.pop (Tg .Bv) (fun _ _=>false) (.push (Tg .cR) Z4 (.push cM Z4 (E .a6)))) (E (.k6 (.aA false))))| .k6 pc=>dd F (dE.N pc)| .comma=>.push (Tg .bQ) Z3 (E .aP)|.aP=>et.bB cP (Tg .bQ) .aP .g1| .g1=>a9.bR bq .g1 .qN| .qN=>a9.bR cM .qN .aK| .aA c=>dB (bY c) (.aA c) (.aR c)| .aR c=>dW (bY c) (.aR c) (hM c)| .I|.jT=>Zl
def aC:FinTM2:=Z8 N (Tg .cR) (Tg .bQ) .reverse
structure j7 (n k:H)where
 D:Bo n
 p:BX n k
 s:BX n k
 t:H
 db:H
 B7:S
 aU:S
variable{n k:H}(d:j7 n k)
def fb (v:Z n):=dE.sQ d.D v d.p d.s d.t d.db d.B7 d.aU
def Bx{n k}(a:BX n k):=V (a.M (fun x=>x.1.1))
def bQ{n k}(a:BX n k):=V (a.M (fun x=>x.2.1))
def dq{n}(b:List (Z n)):=V (b.M Uz)
def dL (v a c:H):AW dE.B
 | Z9 (Z9 (Z9 .bm))=>bX.aS d.D|Z9 (Z9 (Z9 .aD))=>W n| Z9 (Z9 (Z9 .cz))=>W v| Z9 (Z9 (Z9 .aO))=>d.B7|Z9 (Tg (Z9 (.An false)))=>Bx d.p| Z9 (Tg (Z9 (.An true)))=>bQ d.p| Z9 (Tg (Tg i))=>match i.1 with|0=>Bx d.s|1=>bQ d.s|3=>W d.t|4=>W d.db|9=>d.aU|_=>[]
 |Tg .aD=>W k| Tg .cP=>W a|Tg .gr=>W c|_=>[]
def Ds (b r i l:S):AW Ei|.cR=>b|.Bv=>r|.Bx=>i|.bQ=>l
def U (v a c:H)(b r i l:S):AW B:=aq (dL d v a c) (Ds b r i l)
lemma p9{x y:AW B}(a:∀j,x (Z9 j)=y (Z9 j):=by
  rintro (((s|i)|(r|j))|z);·cases s<;>rfl
  ·fin_cases i<;>rfl
  ·cases r with|An b|dY b=>cases b<;>rfl|B0=>rfl
  ·fin_cases j<;>rfl
  ·cases z<;>rfl)(c:∀j,x (Tg j)=y (Tg j):=by intro j;cases j<;>rfl):x=y:=funext fun| Z9 j=>a j|Tg j=>c j
lemma BY (a:BX n k):eK.f2 (dE.iC a)=Bx a:=by simp[eK.f2,dE.iC,Bx,Td,SI]
lemma BZ (a:BX n k):eK.ej (dE.iC a)=bQ a:=by simp[eK.ej,dE.iC,bQ,Td,SI]
lemma Kr (v:Z n)(a c:H):dE.U (fb d v) k 0 0 0 a c=dL d v a c:=by
 funext ix;rcases ix with ((s|i)|(r|j))|z;·cases s<;>rfl
 ·fin_cases i<;>rfl
 ·cases r with
  |An b=>cases b<;>first|exact BY d.p|exact BZ d.p
  |dY b=>cases b<;>rfl|B0=>rfl
 ·fin_cases j<;>first|rfl|exact BY d.s|exact BZ d.s
 ·cases z<;>rfl
private abbrev q (e:aN)(v a c:H)(b r i l:S):=Z7 e (U d v a c b r i l)
abbrev step:=Z6 N
private abbrev Bw:=@gH.Bw
private abbrev Bt (t:H)(p:aN)(x:AW B)(q:aN)(y:AW B):=step^[t] (Z7 p x)=Z7 q y
lemma rR{t p q x y u v}(h:Bt t p x q y)(a:x=u:=by exact p9)(b:y=v:=by exact p9):Bt t p u q v:=a▸b▸h
lemma NU (b i l:S):step^[b.Ao+1] (q d .reverse 0 0 0 b [] i l)=q d .aK 0 0 0 [] b.A1 i l:=by have h:=et.ks N (Bb:=Tg .cR) (Bg:=Tg .Bv) (by decide) .reverse .aK rfl (U d 0 0 0 b [] i l) b [];rw[Sj]at h;exact rR h
lemma C9 (v a c:H)(b r i l e:S):Sb (U d v a c b r i l) (Tg .cR) e=U d v a c e r i l:=by exact p9
lemma Dc (v a c:H)(b r i l e:S):Sb (U d v a c b r i l) (Tg .Bv) e=U d v a c b e i l:=by exact p9
lemma OC (v a c:H)(b r i l e:S):Sb (U d v a c b r i l) (Tg .bQ) e=U d v a c b r i e:=by exact p9
lemma OE (v a c x:H)(b r i l:S):Sb (U d v a c b r i l) cM (W x)=U d x a c b r i l:=by exact p9
lemma ti (v a c:H)(b r i l:S)(j:Ei):U d v a c b r i l (Tg j)=Ds b r i l j:=rfl
lemma Qg (v a c:H)(b r i l:S):U d v a c b r i l cM=W v:=rfl
lemma Ht (b r i l:S):step (q d .aK 0 0 0 b (Ze::r) i l)=q d .a6 0 0 0 (Ze::b) r i l:=by simp[step,q,R,J,O,Sd,N,E,ti,Ds,Dc,C9]
lemma Hu (v:H)(b r i l:S):step (q d .a6 v 0 0 b (aL::r) i l)=q d .a6 (v+1) 0 0 (aL::b) r i l:=by
 have h:aL::W v=W (v+1):=by simp[W,Sg]
 simp[step,q,R,J,O,Sd,N,E,ti,Ds,Qg,Dc,C9,h,OE]
private lemma sg (x v:H)(b r i l:S)(a:r.head?≠Y aL):step^[x+1] (q d .a6 v 0 0 b (W x++r) i l)=q d (.k6 (.aA Z1)) (v+x) 0 0 (W x++b) r i l:=by induction x generalizing v b with|zero=>simp[W,step,q,R,J,O,Sd,N,E,ti,Ds,a]|succ x ih=>rw[show W (x+1)++r=aL::(W x++r)by simp[W,Sg],Se,Hu,ih];rw[show v+1+x=v+(x+1)by omega];simp[W,SE,Sh]
def kT (v:Z n):=dE.gJ (dE.cP (fb d v) k)
def cost (v:Z n):=dE.jD (fb d v) (dE.cP (fb d v) k)
def tZ (v:Z n):=dE.ba (fb d v) k
private lemma xq (v:Z n)(b r i l:S):step^[tZ d v] (q d (.k6 (.aA Z1)) v 0 0 b r i l)=q d .comma v (kT d v) (cost d v) b r i l:=by
 have c (l:vN)(h:l≠.I):N (F l)=dd F (dE.N l):=by cases l<;>first|rfl|contradiction
 let h:=dV.j5 F (Ds b r i l) dE.N N .I rfl c _ _ rfl (dE.IT (fb d v) k);have a:=h.an;change step^[tZ d v] (Z7 (.k6 (.aA false)) (aq (dE.U (fb d v) k 0 0 0 0 0) (Ds b r i l)))=Z7 .comma (aq (dE.U (fb d v) k 0 0 0 (kT d v) (cost d v)) (Ds b r i l))at a;simpa only[Kr,U,q]using a
lemma KS (v a c:H)(b r i l:S):step^[1+(a+1)] (q d .comma v a c b r i l)=q d .g1 v 0 c b r i (a0 a++l):=by
 let s:=U d v a c b r i (Ze::l);have e:step^[1] (q d .comma v a c b r i l)=Z7 .aP s:=by simp[step,q,R,J,O,Sd,N,E,ti,Ds,s,OC]
 have h:=et.ks N (Bb:=cP) (Bg:=Tg .bQ) (by decide) .aP .g1 rfl s (W a) (Ze::l);rw[show (W a).A1=W a by simp[W],show (W a).Ao=a by simp[W]]at h;simp only[a0,Sh,SV];exact Bw e (rR h)
lemma FX (v c:H)(b r i l:S):step^[(c+1)+(v+1)] (q d .g1 v 0 c b r i l)=q d .aK 0 0 0 b r i l:=by have h₁:=a9.da N bq .g1 .qN rfl (U d v 0 c b r i l);have h₂:=a9.da N cM .qN .aK rfl (U d v 0 0 b r i l);change Bt ((W c).Ao+1) _ _ _ _ at h₁;change Bt ((W v).Ao+1) _ _ _ _ at h₂;rw[show (W c).Ao=c by simp[W]]at h₁;rw[show (W v).Ao=v by simp[W]]at h₂;exact Bw (rR (v:=U d v 0 0 b r i l) h₁) (rR h₂)
lemma zU (a:Za (Z n))(v:Z n):dq (a++[v])=dq a++a0 v.1:=by simp[dq]
lemma CK (x:H):(a0 x).A1=.comma::W x:=by simp[a0,W]
lemma Qq (a:List (Z n)):(dq a).A1.head?≠Y aL:=by induction a using UF with|nil=>simp[dq]|append_singleton a v _=>simp[zU,Tp,CK,aL]
def ej (a:List (Z n)):=V (a.M (kT d))
def p6 (v:Z n):=1+(v.1+1)+tZ d v+(1+(kT d v+1))+((cost d v+1)+(v.1+1))
def cQ (a:List (Z n)):=(a.M (p6 d)).H0+1
private lemma y3 (v:Z n)(b r i l:S)(f:r.head?≠Y aL):step^[p6 d v] (q d .aK 0 0 0 b (.comma::(W v.1++r)) i l)=q d .aK 0 0 0 (a0 v.1++b) r i (a0 (kT d v)++l):=by
 have a:step^[1] (q d .aK 0 0 0 b (.comma::(W v.1++r)) i l)=q d .a6 0 0 0 (.comma::b) (W v.1++r) i l:=Ht d b (W v.1++r) i l;have c:=sg d v.1 0 (.comma::b) r i l f;have e:W v.1++(.comma::b)=a0 v.1++b:=by simp[a0,Sh]
 rw[Si,e]at c;have g:=xq d v (a0 v.1++b) r i l;exact Bw (Bw (Bw (Bw a c) g) (KS d v (kT d v) (cost d v) (a0 v.1++b) r i l)) (FX d v (cost d v) (a0 v.1++b) r i (a0 (kT d v)++l))
private lemma aF (a:Za (Z n))(b i l:S):step^[cQ d a] (q d .aK 0 0 0 b (dq a).A1 i l)=q d (.aA .Bx) 0 0 0 (dq a++b) [] i (ej d a++l):=by induction a using UF generalizing b i l with|nil=>rfl|append_singleton a v ih=>
  have c:=y3 d v b (dq a).A1 i l (Qq a);have e:=ih (a0 v.1++b) i (a0 (kT d v)++l);have f:cQ d (a++[v])=p6 d v+cQ d a:=by simp[cQ];omega
  rw[f,zU,Tp,CK];simpa[ej,Sh,bJ.oa]using Bw c e
lemma Pu (a:Za (Z n))(i l:S):step^[(dq a).Ao+1+cQ d a] (q d .reverse 0 0 0 (dq a) [] i l)=q d (.aA .Bx) 0 0 0 (dq a) [] i (ej d a++l):=by have h:=Bw (NU d (dq a) i l) (aF d a [] i l);simpa only[Sj]using h
def xh (c:fP)(b:S):=match c with|.Bx=>b|.lZ=>Bx d.p|.l0=>bQ d.p
def Hj (c:fP)(i l:S):=match c with|.Bx|.lZ=>i|.l0=>l
private def gg (c:fP)(b i l:S):=match c with|.Bx=>U d 0 0 0 b [] (b++i) l| .lZ=>U d 0 0 0 b [] (Bx d.p++i) l|.l0=>U d 0 0 0 b [] i (bQ d.p++l)
private lemma hY (c:fP)(b i l:S):step^[2*(xh d c b).Ao+2] (q d (.aA c) 0 0 0 b [] i l)=Z7 (hM c) (gg d c b i l):=by let s:=U d 0 0 0 b [] i l;have h:=eI N (bY c) (.aA c) (.aR c) (hM c) rfl rfl s (xh d c b) (Hj c i l);cases c<;>exact rR h
def ba (a:Za (Z n)):=(dq a).Ao+1+cQ d a+(2*(dq a).Ao+2)+(2*(Bx d.p).Ao+2)+(2*(bQ d.p).Ao+2)
lemma EA (a:Za (Z n))(i l:S):(Z6 N)^[ba d a] (Z7 .reverse (U d 0 0 0 (dq a) [] i l))=Z7 .I (U d 0 0 0 (dq a) [] (Bx d.p++dq a++i) (bQ d.p++ej d a++l)):=by let b:=dq a;let w:=ej d a++l;have h:=Bw (Bw (Bw (Pu d a i l) (hY d .Bx b i w)) (hY d .lZ b (b++i) w)) (hY d .l0 b (Bx d.p++(b++i)) w);simpa only[gg,xh,hM,ba,b,w,Sh]using h
def eQ[NeZero k](a:List (Z n)):=a.M (BS (ia d.D d.t d.p d.db d.s))
lemma z5[Zj k](v:Z n):kT d v=(ia d.D d.t d.p d.db d.s v:H):=dE.L1 d.D v d.p d.s d.t d.db d.B7 d.aU
lemma Dx[Zj k](a:Za (Z n)):Bx (eQ d a)=dq a∧bQ (eQ d a)=ej d a:=by have b:=funext (z5 d);simp only[Bx,bQ,eQ,dq,ej,Td,SI,BS,b,and_self]
lemma P9[Zj k](a:Za (Z n))(i l:S):(Z6 N)^[ba d a] (Z7 .reverse (U d 0 0 0 (dq a) [] i l))=Z7 .I (U d 0 0 0 (dq a) [] (Bx (d.p++eQ d a)++i) (bQ (d.p++eQ d a)++l)):=by
 have h₁:Bx (d.p++eQ d a)=Bx d.p++dq a:=by rw[<-(Dx d a).1];simp[Bx]
 have h₂:bQ (d.p++eQ d a)=bQ d.p++ej d a:=by rw[<-(Dx d a).2];simp[bQ]
 rw[h₁,h₂];exact EA d a i l
def kr:=d.t^2*d.p.Ao+d.db*d.s.Ao
def rY (v:BX n k):=4*((Bx v).Ao+(bQ v).Ao)+v.Ao*(5*n^2+6*n+2*k+5)+5
def vu:=let w:=rY (k:=k) d.p+rY (k:=k) d.s+eg.oS d.t d.db d.p.Ao d.s.Ao
 2*k+2+k*(w+4*kr d+3*k+10+1)+(k+2)
lemma IS (v:Z n):dE.bF (fb d v) k=vu d:=by simp only[dE.bF,dE.r2,dE.kr,eg.bF,eg.u9,eK.bF,eg.lY,d0.fb,dE.sQ,vu,rY,kr,dE.iC,Th,eK.f2,eK.ej,Bx,bQ,Td,SI]
lemma GM (v:Z n):cost d v<=kr d:=by unfold cost dE.jD;cases hb:dE.cP (fb d v) k with|none=>exact TX _|some a=>have h:=dQ.C5 d.D d.t (dE.iC d.p) d.db (dE.iC d.s) v a;simpa only[dE.aZ,eg.aZ,fb,dE.sQ,dE.iC,Th,kr,Ti,Tx]using h
def kv:=vu d+2*n+k+kr d+6
def bF (a:List (Z n)):=3*(dq a).Ao+2*((Bx d.p).Ao+(bQ d.p).Ao)+a.Ao*kv d+8
lemma d4[Zj k](a:Za (Z n)):ba d a<=bF d a:=by
 have b (v:Z n):p6 d v<=kv d:=by
  have c:=dE.d4 (fb d v) k;rw[IS]at c;have g:=GM d v;have h:kT d v<k:=by rw[z5];exact Fin.isLt _
  have e:=v.2;unfold p6 tZ kv;omega
 have f:(a.M (p6 d)).H0<=a.Ao*kv d:=by induction a with|nil=>simp|cons x a ih=>simp only[SG,Tr,Sl,SF];exact le_trans (SJ (b x) ih) (by omega)
 unfold ba bF cQ;omega
def Qa[Zj k](a:Za (Z n))(i l:S):Sa aC.af (J .reverse (U d 0 0 0 (dq a) [] i l)) (Z7 .I (U d 0 0 0 (dq a) [] (Bx (d.p++eQ d a)++i) (bQ (d.p++eQ d a)++l))) (bF d a):=⟨⟨_,P9 d a i l⟩,d4 d a⟩
end d0
open d0 (dq)
namespace gY
open a7 (aQ ay)
open bf (J)
open d0 (Bx bQ)
inductive bb where|aD|bZ|b8|jq|bm|B7|aU|jd|je|kt|jV|cR|db|bc|fc|kD|kE|c8|hA|jL|cY|aX|B0|a|b|c|d|e deriving Z0
instance:Zc bb where
 elems:={.aD,.bZ,.b8,.jq,.bm,.B7,.aU,.jd,.je,.kt,.jV,.cR,.db,.bc,.fc,.kD,.kE,.c8,.hA,.jL,.cY,.aX,.B0,.a,.b,.c,.d,.e}
 complete s:=by cases s<;>decide
abbrev zc:=d0.aN
abbrev zf:=hH.G
abbrev za:=lB.aN
abbrev ES:=d0.B
abbrev LS:=hH.B 0
abbrev B:=bb⊕ES
local instance:Z0 ES:=d0.aC.kDecidableEq
local instance:Zc ES:=d0.aC.kFin
instance:Z0 B:=inferInstanceAs (Z0 (bb⊕ES))
instance:Zc B:=inferInstanceAs (Zc (bb⊕ES))
abbrev p (i:bb):B:=Z9 i
def FE:LS↪B where
 toFun|Z9 .aD=>p .aD| Z9 .bZ=>p .bZ| Z9 .cM=>p .a|Z9 .dG=>p .b| Z9 .eG=>p .c| Z9 .B0=>p .d|Z9 .aU=>p .e| Tg i=>![p .cY,p .cR,p .db,p .bc,p .fc] i
 inj':=by decide
def yR:Z 6↪B:=⟨![p .hA,p .jL,p .a,p .b,p .kD,p .kE],by decide⟩
def Hz (q:ES):B:=match q with
 |Z9 (Z9 (Z9 (Z9 .bm)))=>p .bm| Z9 (Z9 (Z9 (Z9 .aD)))=>p .aD|Z9 (Z9 (Z9 (Z9 .aO)))=>p .B7|Z9 (Z9 (Tg (Z9 (.An false))))=>p .jd|Z9 (Z9 (Tg (Z9 (.An true))))=>p .je|Z9 (Z9 (Tg (Tg i)))=>match i.1 with|0=>p .kD|1=>p .kE| 3=>p .b8| 4=>p .fc| 9=>p .aU| _=>Tg q
 |Z9 (Tg .aD)=>p .bZ| Tg .cR=>p .cR| Tg .Bx=>p .kt|Tg .bQ=>p .jV|_=>Tg q
set_option maxRecDepth 2048 in set_option maxHeartbeats 1200000 in def AH:ES↪B:=⟨Hz,by decide⟩
inductive fP where|en|bL|km deriving Z0
instance:Zc fP where
 elems:={.en,.bL,.km}
 complete s:=by cases s<;>decide
inductive aN where|aA (LA:fP)|aR (LA:fP)|aK|kq (l:zf)|nC (l:za)|bA (l:zc)|clear (i:Z 8)|cd (lab aR:Zb)|gs|b7|I|aD deriving Z0,Zc
def bY (c:fP):AG B:=match c with|.en=>⟨p .c8,p .hA,p .B0,by decide,by decide,by decide⟩|.bL=>⟨p .bZ,p .aX,p .B0,by decide,by decide,by decide⟩| .km=>⟨p .jq,p .jL,p .B0,by decide,by decide,by decide⟩
def hM:fP->aN|.en=>.aA .bL| .bL=>.aK| .km=>.nC .aK
def Gj:zf->aN|.I=>.aA .km|q=>.kq q
def G4:za->aN|.I=>.bA .reverse|q=>.nC q
def G7:zc->aN|.I=>.clear 0|q=>.bA q
def Ed:Z 8->bb:=![.jd,.je,.cR,.db,.bc,.fc,.kD,.kE]
def eR (i:Z 8):aN:=if h:i.1+1<8 then .clear ⟨i.1+1,h⟩else .cd false false
def te:Zb->Zb->aN|b,Z1=>.cd b Zd|false,Zd=>.cd Zd Z1|true,Zd=>.gs
def xg (b:Zb):bb:=if b then .jV else .kt
def BT (b:Zb):bb:=if b then .je else .jd
def N:aN->ay B aN| .aA c=>ck.dB (bY c) (.aA c) (.aR c)|.aR c=>ck.dW (bY c) (.aR c) (hM c)| .aK=>.pop (p .aX) Z5 (.branch id (E (.kq .ao)) (E .b7))|.kq q=>cm.bd FE Gj (hH.N 0 q)| .nC q=>cm.bd yR G4 (lB.N q)|.bA q=>cm.bd AH G7 (d0.N q)|.clear i=>a9.bR (p (Ed i)) (.clear i) (eR i)| .cd lab aR=>et.bB (if aR then p .B0 else p (xg lab)) (if aR then p (BT lab)else p .B0) (.cd lab aR) (te lab aR)| .gs=>.push (p .cY) Z4 (E .aK)|.b7=>a9.bR (p .cY) .b7 .I|.I=>Zl| .aD=>nk.vy (p .aD) .I (.aA .en)
def aC:FinTM2:=Z8 N (p .c8) (p .je) .aD
structure cb (n k:H)where
 D:Bo n
 t:H
 c8:cx
 B7:cx:=[]
 aU:cx:=[]
structure cn where
 jd:cx:=[]
 je:cx:=[]
 kt:cx:=[]
 jV:cx:=[]
 cR:cx:=[]
 db:cx:=[]
 kD:cx:=[]
 kE:cx:=[]
 hA:cx:=[]
 B0:cx:=[]
 bc:H:=0
 fc:H:=0
 jL:H:=0
 cY:H:=0
 aX:H:=0
variable{n k:H}(d:cb n k)
def U (x:cn):B->cx|Tg _=>[]|Z9 s=>match s with|.aD=>W n|.bZ=>W k|.b8=>W d.t|.jq=>W (d.t^2)|.bm=>bX.aS d.D|.c8=>d.c8|.B7=>d.B7|.aU=>d.aU|.jd=>x.jd|.je=>x.je|.kt=>x.kt|.jV=>x.jV|.cR=>x.cR|.db=>x.db|.kD=>x.kD|.kE=>x.kE|.hA=>x.hA|.B0=>x.B0|.bc=>W x.bc|.fc=>W x.fc|.jL=>W x.jL|.cY=>W x.cY|.aX=>W x.aX|_=>[]
abbrev Bt (a:aN)(x:cn)(b:aN)(y:cn)(Ap:H):=Sa aC.af (J a (U d x)) (Z7 b (U d y)) Ap
def a4{a b c x y z s t}(h:Bt d a x b y s)(g:Bt d b y c z t):Bt d a x c z (s+t):=by rw[Sk];exact Sp aC.af s t _ _ _ h g
def p8{a b x y s t}(h:Bt d a x b y s)(c:s<=t):Bt d a x b y t:={h with steps_le_m:=h.steps_le_m.trans c}
def xt:Bt d .aD {} (if n=0 then .I else .aA .en) {} 1:=⟨⟨1,nk.DH N (p .aD) .aD .I (.aA .en) rfl n (U d {}) rfl⟩,Zf⟩
def h7 (w:cF n k):=dw.aE (fp.dM w)
def d5 (pfx:cF n k)(j aX:H)(p4:cx):cn:={jd:=Bx pfx,je:=bQ pfx,cY:=j,aX:=aX,hA:=p4}
def fy (x:cn)(b f:Za (Z n)):cn:={x with cR:=dq b,db:=dq f,bc:=b.Ao,fc:=f.Ao}
def sC (x:cn)(w:cF n k)(a:cx):cn:={x with jL:=0,hA:=a,kD:=Bx w,kE:=bQ w}
def eQ (x:cn)(w:cF n k):cn:={x with kt:=Bx w,jV:=bQ w}
def gg (c:fP)(x:cn):cn:=match c with|.en=>{x with hA:=d.c8}|.bL=>{x with aX:=k}|.km=>{x with jL:=d.t^2}
def An (c:fP):cx:=match c with|.en=>d.c8|.bL=>W k|.km=>W (d.t^2)
def wP (c:fP)(x:cn)(Bg:U d x (bY c).Bg=[])(e:x.B0=[]):Bt d (.aA c) x (hM c) (gg d c x) (2*(An d c).Ao+2):=by
 have h:=ck.eI N (bY c) (.aA c) (.aR c) (hM c) rfl rfl (U d x) (An d c) [];have a:(bY c).aq (U d x) (An d c) [] []=U d x:=by funext i;cases c<;>rcases i with j|j<;>first|rfl|cases j<;>first|rfl|exact Bg.symm|exact e.symm
 have b:(bY c).aq (U d x) (An d c) (An d c) []=U d (gg d c x):=by funext i;cases c<;>rcases i with j|j<;>first|rfl|cases j<;>first|rfl|exact e.symm
 rw[Sj,a,b]at h;exact⟨⟨_,h⟩,Zf⟩
def IC (b:0<k)(j:Z k)(x:cn)(c:x.cY=j)(e:x.cR=[])(f:x.db=[])(m:x.bc=0)(g:x.fc=0):Bt d (.kq .ao) x (.aA .km) (fy x (f7.cR n b j) (oH.db n b j)) (hH.bF n k j):=by
  let a:hH.Input                       0:=⟨n,k,j,Ta⟩;have h:=hH.KW                                   a {};rw[oH.EC                                 n b j,oH.Iz                                  n b j]at h;apply cm.BR                          FE Gj (hH.N                            0) N      .ao    .I   rfl (fun l hl=>by cases l<;>first|rfl|contradiction) Z1 Z1 _ _ _ _ ?_ ?_ ?_ h;·intro i;fin_cases i<;>first|rfl|exact e|exact f|exact Zg W    c|exact Zg W    m|exact Zg W    g
  ·intro i;fin_cases i<;>first|rfl|exact Zg W    c|simp[FE,p,U,fy,hH.U,fm.U,hH.Q,hH.il,dq,a];                                                                                       rfl
  · intro i off;rcases i with s|s;·cases s<;>first|rfl|exact (off (Tg 1) rfl).elim| exact (off (Tg 2) rfl).elim| exact (off (Tg 3) rfl).elim| exact (off (Tg 4) rfl).elim
    ·rfl
def nC (x:cn)(w:cF n k)(f:d.t^2<=w.Ao)(b:x.hA=h7 w)(e:x.jL=d.t^2)(c:x.kD=[])(a:x.kE=[]):Bt d (.nC .aK) x (.bA .reverse) (sC x (w.take (d.t^2)) (h7 (w.drop (d.t^2)))) ((2*(n+k)+1)*d.t^2+3):=by
  apply nk.Ff yR G4 N (fun l h=>by cases l<;>first|rfl|contradiction) w (d.t^2) f [] (fun _=>[]);·intro i;fin_cases i<;>first|rfl|(change x.hA=h7 w++[];simpa using b)|exact Zg W e|exact c|exact a
  ·intro i;fin_cases i<;>first|rfl|simp[yR,p,U,sC,h7,lB.U,Bx,bQ]
  · intro i off;rcases i with s|s;·cases s<;>first|rfl|exact (off 0 rfl).elim|exact (off 1 rfl).elim|exact (off 4 rfl).elim|exact (off 5 rfl).elim
    ·rfl
def iV (a c:cF n k)(b:H):d0.j7 n k:=⟨d.D,a,c,d.t,b,d.B7,d.aU⟩
def bA[Zj k](a e:cF n k)(b f:Za (Z n))(j m:H)(g:cx):let c:=iV d a e f.Ao
  let x:=sC (fy (d5 a j m g) b f) e g
  Bt d (.bA .reverse) x (.clear 0) (eQ x (a++d0.eQ c b)) (d0.bF c b):=by
  have h:=d0.Qa (iV d a e f.Ao) b [] [];simp only[Sj]at h;apply cm.BR AH G7 d0.N N .reverse .I rfl (fun l h=>by cases l<;>first|rfl|contradiction) Z1 Z1 _ _ _ _ ?_ ?_ ?_ h;·intro i;fin_cases i<;>rfl
  ·intro i;fin_cases i<;>rfl
  · intro i off;rcases i with s|s;·cases s<;>first|rfl|exact (off (Tg .Bx) rfl).elim| exact (off (Tg .bQ) rfl).elim
    ·rfl
end gY
namespace kb
open a7 (aQ ay)
open bf (J)
open dw (aE a0)
open b3 (R)
inductive G where|eS|aA|c4|bE|aF|aJ|ed|pG deriving Z0
instance:Zc G where
 elems:={.eS,.aA,.c4,.bE,.aF,.aJ,.ed,.pG}
 complete x:=by cases x<;>simp
variable{K L:Type}[Z0 K]
def ax (p:c1 K)(a:G->L):G->ay K L| .eS=>.peek p.Bb Z5 (.branch id (.peek p.ee Z5 (.branch id (E (a .aA)) (E (a .pG)))) (E (a .ed)))| .aA=>bf.cJ p.toAG (a .aA) (a .c4)| .c4=>cy.bB p.B0 p.Bb (a .c4) (a .bE)| .bE=>.pop p.Bg Z5 (.branch id (.push p.aU Z3 (.pop p.ee (fun _ _=>false) (.push p.B0 Z4 (E (a .aF))))) (E (a .ed)))| .aF=>.pop p.ee Z5 (.branch id (.push p.B0 Z4 (.push p.aU Z2 (E (a .aF)))) (E (a .aJ)))| .aJ=>cy.bB p.B0 p.ee (a .aJ) (a .bE)| .ed|.pG=>Zl
def cI (M:L->ay K L)(p:c1 K)(a:G->L):=∀q,q≠.ed->q≠.pG->M (a q)=ax p a q
def qc (d b:H):Za bC:=SK d ⟨0,b-1⟩
def d8 (d b:H):Zb:=decide (d=0∨0<b)
def AU (d b:H)(a:S):=if d8 d b then aE (qc d b)++a else a
def rd (d b:H):=if d8 d b then G.ed else .pG
def ba (d b:H):=if d=0∨b=0 then 1 else d*(2*b+2)+2*d+4
@[simp]private lemma RO (p:c1 K)(f x a t n s):p.aq f x a t n s p.Bb=x:=by simp[c1.aq]
@[simp]private lemma QC (p:c1 K)(f x a t n s):p.aq f x a t n s p.Bg=a:=by simp[c1.aq]
@[simp]private lemma RT (p:c1 K)(f x a t n s):p.aq f x a t n s p.B0=t:=by simp[c1.aq]
@[simp]private lemma RP (p:c1 K)(f x a t n s v):Sb (p.aq f x a t n s) p.Bb v=p.aq f v a t n s:=by simp[c1.aq]
@[simp]private lemma QD (p:c1 K)(f x a t n s v):Sb (p.aq f x a t n s) p.Bg v=p.aq f x v t n s:=by simp[c1.aq]
@[simp]private lemma RU (p:c1 K)(f x a t n s v):Sb (p.aq f x a t n s) p.B0 v=p.aq f x a v n s:=by simp[c1.aq]
variable (M:L->ay K L)(p:c1 K)(F:G->L)(P:cI M p F)(T:AW K)
private def q (l:G)(d f s b:H)(a:S):=Z7 (F l) (p.aq T (W d) (W f) (W s) (W b) a)
private abbrev a4:=@dw.a4
include P in private lemma kH (d f s b:H)(c:S):(Z6 M)^[b+1] (q p F T .aF d f s b c)=q p F T .aJ d f (s+b) 0 (SK b (Zw Z1)++c):=by
 have e (a r:H)(w:S):Z6 M (q p F T .aF d f a (r+1) w)=q p F T .aF d f (a+1) r (.bit false::w):=by simp[q,J,R,O,P .aF (by decide) (by decide),ax,Sd,E,W,Sg]
 induction b generalizing s c with|zero=>simp[q,J,R,O,P .aF (by decide) (by decide),ax,Sd,E,W]|succ b ih=>rw[Se,e,ih];simp[SE,Sh,show s+1+b=s+(b+1)by omega]
include P in lemma NO (d f s b:H)(c:S):(Z6 M)^[s+1] (q p F T .aJ d f s b c)=q p F T .bE d f 0 (b+s) c:=by
 have e (r a:H):Z6 M (q p F T .aJ d f (r+1) a c)=q p F T .aJ d f r (a+1) c:=by simp[q,J,R,O,P .aJ (by decide) (by decide),ax,cy.bB,a7.de,Sd,E,W,Sg]
 induction s generalizing b with|zero=>simp[q,J,R,O,P .aJ (by decide) (by decide),ax,cy.bB,a7.de,Sd,E,W]|succ s ih=>rw[Se,e,ih,show b+1+s=b+(s+1)by omega]
include P in lemma q8 (d c r:H)(b:S):(Z6 M)^[c*(2*(r+1)+2)+1] (q p F T .bE d c 0 (r+1) b)=q p F T .ed d 0 0 (r+1) (aE (qc c (r+1))++b):=by
 have e (f:H)(w:S):(Z6 M)^[1] (q p F T .bE d (f+1) 0 (r+1) w)=q p F T .aF d f 1 r (Ze::w):=by simp[q,J,R,O,P .bE (by decide) (by decide),ax,Sd,E,W,Sg]
 induction c generalizing b with|zero=>simp[q,J,R,O,P .bE (by decide) (by decide),ax,Sd,E,W,aE,qc]|succ f ih=>
  have h:=a4 (e f b) (kH M p F P T d f 1 r (Ze::b));rw[show 1+r=r+1 by omega]at h;have g:=NO M p F P T d f (r+1) 0 (SK r (Zw Z1)++Ze::b);rw[Si]at g;have a:=a4 (a4 h g) (ih _);have i:1+(r+1)+(r+1+1)+(f*(2*(r+1)+2)+1)=(f+1)*(2*(r+1)+2)+1:=by ring
  rw[i]at a;simpa[qc,SE,aE,a0,W,Sh]using a
include P in lemma rx (d b:H)(a:S):(Z6 M)^[ba d b] (Z7 (F .eS) (p.aq T (W d) [] [] (W b) a))=Z7 (F (rd d b)) (p.aq T (W d) [] [] (W b) (AU d b a)):=by cases d with|zero=>simp[ba,rd,AU,d8,qc,aE,J,R,O,P .eS (by decide) (by decide),ax,Sd,E,W]|succ d=>cases b with|zero=>simp[ba,rd,AU,d8,J,R,O,P .eS (by decide) (by decide),ax,Sd,E,W,Sg]|succ b=>
   have first:(Z6 M)^[1] (q p F T .eS (d+1) 0 0 (b+1) a)=q p F T .aA (d+1) 0 0 (b+1) a:=by simp[q,J,R,O,P .eS (by decide) (by decide),ax,Sd,E,W,Sg]
   have c:(Z6 M)^[2*(d+1)+2] (q p F T .aA (d+1) 0 0 (b+1) a)=q p F T .bE (d+1) (d+1) 0 (b+1) a:=bf.hY M p.toAG _ _ _ (P .aA (by decide) (by decide)) (P .c4 (by decide) (by decide)) (bI T p.ee p.aU (W (b+1)) a) (d+1);have h:=a4 (a4 first c) (q8 M p F P T (d+1) (d+1) b a);have e:1+(2*(d+1)+2)+((d+1)*(2*(b+1)+2)+1)=ba (d+1) (b+1):=by simp[ba];ring
   rw[e]at h;simpa[q,rd,AU,d8,W]using h
end kb
open jw (cZ)
open ni (f3)
namespace mm
open a7 (aQ ay)
open bf (J)
open c3 (B G N aC U c5)
open b3 (R)
variable{n k:H}
def fk (a:BX n k):Bq:=a.M (fun x=>x.2.1)
lemma vr (a:BX n k)(b:a.M Tf=Sr n):(fk a).Ao=n:=by simpa only[fk,Th,List.length_finRange]using congrArg Vr b
lemma jZ (a:BX n k)(b:a.M Tf=Sr n):(V (fk a)).Ao<=n*k:=by
 have c (x)(hx:x∈fk a):x<k:=by obtain⟨z,_,rfl⟩:=List.mem_map.mp hx;exact z.2.2
 simpa only[vr a b]using b0.jZ (fk a) k c
lemma Qf[NeZero k](a:BX n k)(b:a.M Tf=Sr n)(v:Z n):bS (fk a) v.1=(f3 a v).1:=by have d:=ni.Dw a (b▸TW n);rw[b]at d;have c:=Zg fk d;simp only[fk,Td]at c;rw[fk,<-c];simp[bS,v.2,kM.BS]
lemma M8 (a:Z n->Z k):bV.lj (fun v=>(a v).1)=cZ a:=by
 let w:=fun v:Z n=>(a v).1;have b (u v:Z n):bV.lj w u<bV.lj w v↔cZ a u<cZ a v:=by let e:=((bV.nU w).Sc (bV.tw w)).symm;rw[jw.uK];change e (bV.nT w u)<e (bV.nT w v)↔_;rw[e.lt_iff_lt];change toLex (w u,u)<toLex (w v,v)↔_;simp only[Uy,w,TB,Fin.val_inj]
 apply Equiv.ext;intro v;apply Ty;rw[OMA.oz.n9,OMA.oz.n9];apply congrArg Finset.Ao;ext u;simp only[SY,SA,true_and];exact b u v
lemma Qk[NeZero k](a:BX n k)(b:a.M Tf=Sr n):dI.lu (fk a).Ao (bS (fk a))=aB (cZ (f3 a)):=by rw[vr a b,dI.DG];have c:(fun v:Z n=>bS (fk a) v.1)=fun v=>(f3 a v).1:=funext (Qf a b);rw[c,M8]
def bF (n k:H):=(8*k+2)*n^3+7*n^2+8*n+3
lemma d4 (a:BX n k)(b:a.M Tf=Sr n):c5 (fk a)<=bF n k:=by have h:=c3.h8 (fk a);rw[vr a b]at h;refine h.trans ?_;calc c3.bF n (V (fk a)).Ao<=c3.bF n (n*k):=by unfold c3.bF;gcongr;exact jZ a b
       _=bF n k:=by unfold c3.bF bF;ring
lemma KT[NeZero k]{m:H}(a:BX n k)(c:a.M Tf=Sr n)(b:AW (B m))(d:S):(R (aC m).af)^[c5 (fk a)] (Z7 (.bG .ao) (U (fk a) b 0 0 0 d))=Z7 (.bG .I) (U (fk a) b 0 0 0 (V (aB (cZ (f3 a)))++d)):=by rw[<-Qk a c];exact c3.uL _ b d
def KU[NeZero k]{m:H}(a:BX n k)(c:a.M Tf=Sr n)(b:AW (B m))(d:S):Sa (aC m).af (J (.bG .ao) (U (fk a) b 0 0 0 d)) (Z7 (.bG .I) (U (fk a) b 0 0 0 (V (aB (cZ (f3 a)))++d))) (bF n k):=⟨⟨_,KT a c b d⟩,d4 a c⟩
def Fd[Zj k]{m:H}{K L:Type}[Z0 K](d:B m↪K)(c:G->L)(M:L->ay K L)(g:∀q,q≠.bG .I->M (c q)=cm.bd d c (N m q))(b:BX n k)(e:b.M Tf=Sr n)(a:AW (B m))(f:S)(x y:AW K)(o:∀i,x (d i)=U (fk b) a 0 0 0 f i)(h:∀i,y (d i)=U (fk b) a 0 0 0 (V (aB (cZ (f3 b)))++f) i)(l:∀i,(∀j,d j≠i)->y i=x i):Sa (O M) (J (c (.bG .ao)) x) (Z7 (c (.bG .I)) y) (bF n k):=cm.BR d c (N m) M (.bG .ao) (.bG .I) rfl g Z1 Z1 _ _ x y o h l (KU b e a f)
end mm
namespace zx
open a7 (aQ)
open c3 (B aC U)
open bf (J)
open e7 (bA b2)
open mm (fk)
variable{n k:H}[Zj k](D:Bo n)(t:H)(hk:0<k)(w:cF n k)
lemma Ep:(bA D t [] w (bL n hk)).M Tf=Sr n:=(e7.AJ D t [] w _).trans (f7.xe n hk)
end zx
namespace eb
open a7 (aQ ay)
open bf (J)
open ck (dB)
open a9 (bR)
open b3 (R)
abbrev bU (K:Type):=Z 5↪K
inductive aN where|compare|aJ (o:Zh)|fA|kV|aE|vz|cost|tL|I deriving Z0,Zc
variable{K L:Type}[Z0 K]
def me (p:bU K):AG K where
 Bb:=p 0
 Bg:=p 2
 B0:=p 4
 sd:=by simp
 ts:=by simp
 td:=by simp
def fY (p:bU K):AG K where
 Bb:=p 1
 Bg:=p 3
 B0:=p 4
 sd:=by simp
 ts:=by simp
 td:=by simp
def cq (o:Zh):aN:=if o=.lt then .fA else .I
def ax (p:bU K)(a:aN->L):aN->ay K L|.compare=>eT (fY p) (a .compare) (fun o=>a (.aJ o))| .aJ o=>eW (fY p) (a (.aJ o)) (a (cq o))|.fA=>bR (p 2) (a .fA) (a .kV)|.kV=>bR (p 3) (a .kV) (a .aE)|.aE=>dB (me p) (a .aE) (a .vz)|.vz=>dW (me p) (a .vz) (a .cost)|.cost=>dB (fY p) (a .cost) (a .tL)|.tL=>dW (fY p) (a .tL) (a .I)|.I=>Zl
def cI (M:L->ay K L)(p:bU K)(a:aN->L):Prop:=∀s,s≠.I->M (a s)=ax p a s
def ic (p:bU K)(a:AW K):=Sb (Sb a (p 2) (a (p 0))) (p 3) (a (p 1))
def AU (p:bU K)(c:AW K)(a b:H):=if a<b then ic p c else c
def lS (c d:S)(a b:H):=d.Ao+2*c.Ao+b+2*a+6
def mq (c d:S)(a b:H):=2*min a b+2+(if a<b then lS c d a b else 0)
private abbrev Bw:=@gH.Bw
lemma Ai (M:L->ay K L)(p:AG K)(f b a:L)(k:M f=dB p f b)(g:M b=dW p b a)(s:AW K)(n:s p.Bg=[])(m:s p.B0=[]):(Z6 M)^[2*(s p.Bb).Ao+2] (Z7 f s)=Z7 a (Sb s p.Bg (s p.Bb)):=by
 have d (Bg:S):p.aq s (s p.Bb) Bg []=Sb s p.Bg Bg:=by
  funext i;by_cases j:i=p.Bb;·subst i;simp[Ss p.sd]
  by_cases c:i=p.Bg;·subst i;simp
  by_cases e:i=p.B0;·subst i;simp[Ss p.td,m]
  rw[bf.lN _ _ _ _ _ j c e,Ss c]
 have l:p.aq s (s p.Bb) [] []=s:=by rw[d,<-n,SP]
 have h:=eI M p f b a k g s (s p.Bb) [];rw[l,Sj,d]at h;exact h
variable (M:L->ay K L)(p:bU K)(pc:aN->L)(P:cI M p pc)(s:AW K)(a b:H)(ha:s (p 1)=W a)(hb:s (p 3)=W b)(ht:s (p 4)=[])
include P ha hb ht in lemma BF:(Z6 M)^[lS (s (p 0)) (s (p 2)) a b] (Z7 (pc .fA) s)=Z7 (pc .I) (ic p s):=by
  let d:=Sb s (p 2) [];let c:=Sb d (p 3) [];let e:=Sb c (p 2) (s (p 0));have q:=da M (p 2) (pc .fA) (pc .kV) (P _ (by decide)) s;have j:=da M (p 3) (pc .kV) (pc .aE) (P _ (by decide)) d;have n:(d (p 3)).Ao=b:=by simp[d,hb,W]
  rw[n]at j;have t:c (me p).Bg=[]:=by simp[c,d,me]
  have r:c (me p).B0=[]:=by simp[c,d,me,ht]
  have g:=Ai M (me p) (pc .aE) (pc .vz) (pc .cost) (P _ (by decide)) (P _ (by decide)) c t r;have v:c (me p).Bb=s (p 0):=by simp[c,d,me]
  rw[v]at g;have u:e (fY p).Bg=[]:=by simp[e,c,d,fY]
  have y:e (fY p).B0=[]:=by simp[e,c,d,fY,ht]
  have f:=Ai M (fY p) (pc .cost) (pc .tL) (pc .I) (P _ (by decide)) (P _ (by decide)) e u y;have m:e (fY p).Bb=s (p 1):=by simp[e,c,d,fY]
  rw[m]at f;have k:(s (p 1)).Ao=a:=by simp[ha,W]
  rw[k]at f;have o:Sb e (fY p).Bg (s (p 1))=ic p s:=by
    funext i;by_cases x:i=p 3;·subst i;simp[fY,ic]
    · by_cases l:i=p 2;·subst i;simp[e,fY,ic]
      ·simp[e,c,d,fY,ic,x,l]
  rw[o]at f;have h:=Bw (Bw (Bw q j) g) f;have w:(s (p 2)).Ao+1+(b+1)+(2*(s (p 0)).Ao+2)+(2*a+2)=lS (s (p 0)) (s (p 2)) a b:=by unfold lS;omega
  rw[w]at h;exact h
include P ha hb ht in lemma FL:(Z6 M)^[mq (s (p 0)) (s (p 2)) a b] (Z7 (pc .compare) s)=Z7 (pc .I) (AU p s a b):=by
  have c:=g2 M (fY p) (pc .compare) (fun o=>pc (.aJ o)) (fun o=>pc (cq o)) (P _ (by decide)) (fun o=>P _ (by simp)) s a b ha hb ht;by_cases h:a<b
  · have d:cq (Zo a b)=.fA:=by simp[cq,Tq,h]
    rw[d]at c;simpa only[mq,AU,ZJ h]using Bw c (BF M p pc P s a b ha hb ht)
  · have d:cq (Zo a b)=.I:=by simp[cq,Tq,h]
    rw[d]at c;simpa only[mq,AU,Zt h,UV]using c
include P ha hb ht in def Fc:Sa (O M) (J (pc .fA) s) (Z7 (pc .I) (ic p s)) (lS (s (p 0)) (s (p 2)) a b):=⟨⟨_,BF M p pc P s a b ha hb ht⟩,Zf⟩
include P ha hb ht in def zZ:Sa (O M) (J (pc .compare) s) (Z7 (pc .I) (AU p s a b)) (mq (s (p 0)) (s (p 2)) a b):=⟨⟨_,FL M p pc P s a b ha hb ht⟩,Zf⟩
lemma FK{n:H}(d c:Be n){a b:H}(f:a<=n^2)(e:b<=n^2):mq (V (aB d)) (V (aB c)) a b<=8*n^2+8:=by have h₁:=b0.eC d;have h₂:=b0.eC c;have g:=UD a b;unfold mq lS;split<;>omega
include P ha hb ht in def Fg{n:H}(f e:Be n)(i:s (p 0)=V (aB f))(g:s (p 2)=V (aB e))(d:a<=n^2)(c:b<=n^2):Sa (O M) (J (pc .compare) s) (Z7 (pc .I) (AU p s a b)) (8*n^2+8):=by let h:=zZ M p pc P s a b ha hb ht;refine{h with steps_le_m:=h.steps_le_m.trans ?_};rw[i,g];exact FK f e d c
def ju{α:Type*}(a:α->H)(b c:α):=if a c<a b then c else b
lemma zS{α:Type*}(b:α->H)(a d:α)(c:Za α):iN.cP b a (c++[d])=ju b (iN.cP b a c) d:=by unfold iN.cP;change ((a::c++[d]).argmin b).AR a=_;rw[show a::c++[d]=(a::c)++[d]by rfl,Uc];cases h:(a::c).argmin b with|none=>simp only[Wc]at h;contradiction|some BT=>simp only[Tx,ju];split<;>rfl
end eb
namespace e8
open a7 (aQ ay)
open bf (J)
open d0 (Bx bQ)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
abbrev B:=b5.bb⊕Z 10
abbrev BA:B:=Tg 0
abbrev ur:B:=Tg 1
abbrev b2:B:=Tg 2
abbrev bo:B:=Tg 3
abbrev g6:B:=Tg 4
abbrev NR:B:=Tg 5
abbrev x0:B:=Tg 6
abbrev vT:=c3.G
abbrev vK:=dF.G
abbrev qi:=eb.aN
def Na:c3.B 0->B|Z9 q=>Z9 q| Tg i=>![Tg 7,ur,b2,Tg 8,Tg 9] i
def wS:eJ.B 0->B|Z9 q=>Z9 q| Tg i=>![b2,Tg 8,Tg 9,bo] i
def pP:c3.B 0↪B:=⟨Na,by decide⟩
def fY:eJ.B 0↪B:=⟨wS,by decide⟩
def jR:eb.bU B:=⟨![b2,bo,g6,NR,(Z9 .cD:B)],by decide⟩
inductive aN where|cG (q:vT)|count (q:vK)|nR|cE (q:qi)|oZ|tC|kj|kV|I deriving Z0,Zc
def uJ:vT->aN| .bG .I=>.count .ao|q=>.cG q
def tM:vK->aN|.I=>.nR|q=>.count q
def mR:qi->aN|.I=>.oZ|q=>.cE q
abbrev aH:=aN.cG (.bG .ao)
def N:aN->ay B aN|.cG q=>cm.bd pP uJ (c3.N 0 q)| .count q=>cm.bd fY tM (dF.N 0 q)| .nR=>.peek x0 Z5 (.branch id (E (.cE .compare)) (.push x0 Z4 (E (.cE .fA))))| .cE q=>eb.ax jR mR q| .oZ=>a9.bR BA .oZ .tC|.tC=>a9.bR ur .tC .kj|.kj=>a9.bR b2 .kj .kV|.kV=>a9.bR bo .kV .I|.I=>Zl
def aC:FinTM2:=Z8 N ur g6 aH
lemma Ef (q:vT)(h:q≠.bG .I):N (uJ q)=cm.bd pP uJ (c3.N 0 q):=by cases q with
 |bG q=>cases q<;>first|rfl|contradiction
 |_=>rfl
lemma Ee (q:vK)(h:q≠.I):N (tM q)=cm.bd fY tM (dF.N 0 q):=by cases q<;>first|rfl|contradiction
lemma zN:eb.cI N jR mR:=by intro q h;cases q<;>first|rfl|contradiction
structure iv where
 aE:S:=[]
 bo:H:=0
 c9:Zb:=Z1
structure cn where
 Bx:S:=[]
 bQ:S:=[]
 cG:S:=[]
 bo:H:=0
abbrev du{n:H}(r:Be n):=V (aB r)
def yo{n:H}(a:Be n)(v:H):iv:=⟨du a,v,Zd⟩
def update (a:iv)(w:S)(v:H):iv:=if a.c9∧a.bo<=v then a else⟨w,v,Zd⟩
structure cb (n:H)where
 D:Bo n
 B7:S:=[]
variable{n:H}(d:cb n)
def IQ:AW b5.bb|.bm=>bX.aS d.D|.aD=>W n|.aO=>d.B7|_=>[]
def U (a:iv)(w:cn):AW B|Z9 q=>IQ d q| Tg i=>![w.Bx,w.bQ,w.cG,W w.bo,a.aE,W a.bo,if a.c9 then[aL]else[],[],[],[]] i
abbrev Bt (c:aN)(a:iv)(x:cn)(a8:aN)(b:iv)(y:cn)(Ap:H):=Sa aC.af (J c (U d a x)) (Z7 a8 (U d b y)) Ap
def a4{A ah C:aN}{a b c:iv}{x y z:cn}{s t:H}(h:Bt d A a x ah b y s)(j:Bt d ah b y C c z t):Bt d A a x C c z (s+t):=by rw[Sk];exact Sp aC.af s t _ _ _ h j
def p8{A ah:aN}{a b:iv}{x y:cn}{u v:H}(h:Bt d A a x ah b y u)(c:u<=v):Bt d A a x ah b y v:={h with steps_le_m:=h.steps_le_m.trans c}
def bq (a:iv)(i l:S)(b:Be n):let x:cn:=⟨i,l,du b,0⟩
    Bt d (.count .ao) a x .nR a {x with bo:=cost d.D b} (dF.dH n):=by
  have h:=dF.wT (m:=0) d.D b d.B7 (fun _=>[]) 0;rw[Si (cost d.D b)]at h;apply cm.BR fY tM (dF.N 0) N .ao .I rfl Ee Z1 Z1 _ _ _ _ ?_ ?_ ?_ h
  · intro j;rcases j with q|q;·cases q<;>rfl
    ·fin_cases q<;>rfl
  · intro j;rcases j with q|q;·cases q<;>rfl
    ·fin_cases q<;>rfl
  · intro j off;rcases j with q|q;·rfl
    ·fin_cases q<;>first|rfl|exact Ui (off (Tg 3) rfl)
def nR (a:iv)(w:cn):Bt d .nR a w (.cE (if a.c9 then .compare else .fA)) {a with c9:=Zd} w 1:=by
 rcases a with⟨r,v,c9⟩;cases c9 with|false=>
  have c:Sb (U d ⟨r,v,Z1⟩ w) x0 [aL]=U d ⟨r,v,Zd⟩ w:=by funext j;rcases j with j|j;rfl;fin_cases j<;>rfl
  exact⟨⟨1,congrArg (fun b=>Z7 (aN.cE .fA) b) c⟩,le_rfl⟩|true=>exact⟨⟨1,rfl⟩,Zf⟩
def rO (a:iv)(w:cn)(m:a.aE.Ao<=n^2)(l:a.bo<=n^2)(o:w.cG.Ao<=n^2)(k:w.bo<=n^2):Bt d .nR a w .oZ (update a w.cG w.bo) w (1+(8*n^2+8)):=by
  let c:={a with c9:=Zd};have f:eb.ic jR (U d c w)=U d ⟨w.cG,w.bo,Zd⟩ w:=by funext j;rcases j with j|j;rfl;fin_cases j<;>rfl
  have g:eb.mq w.cG a.aE w.bo a.bo<=8*n^2+8:=by have:=UD w.bo a.bo;unfold eb.mq eb.lS;split<;>omega
  apply a4 d (nR d a w);cases hs:a.c9 with|false=>simp only[hs,SC,false_and,Zk,update];have h:=eb.Fc N jR mR zN (U d c w) w.bo a.bo rfl rfl rfl;rw[f]at h;refine{h with steps_le_m:=h.steps_le_m.trans ?_};change eb.lS w.cG a.aE w.bo a.bo<=8*n^2+8;unfold eb.lS;omega|true=>
    simp only[Zp];have h:=eb.zZ N jR mR zN (U d c w) w.bo a.bo rfl rfl rfl;have i:eb.AU jR (U d c w) w.bo a.bo=U d (update a w.cG w.bo) w:=by
      by_cases b:w.bo<a.bo;·simpa[eb.AU,update,hs,b,Nat.not_le.mpr b]using f
      · have e:c=a:=by cases a;simp_all[c]
        simp[eb.AU,update,hs,b,Uq b,e]
    rw[i]at h;exact{h with steps_le_m:=h.steps_le_m.trans g}
def wG:Za (B×aN):=[(BA,.oZ),(ur,.tC),(b2,.kj),(bo,.kV)]
lemma FV:a9.kL N aN.I wG:=by repeat' constructor
def hQ (a:iv)(w:cn):Bt d .oZ a w .I a {} (w.Bx.Ao+w.bQ.Ao+w.cG.Ao+w.bo+4):=by
 have h:=a9.n6 N .I wG FV (U d a w);have b:a9.g0 wG (U d a w)=U d a {}:=by
  funext j;rw[a9.oW];rcases j with q|q;·cases q<;>rfl
  ·fin_cases q<;>rfl
 rw[b]at h;refine⟨⟨_,h⟩,(a9.nH _ _).trans ?_⟩;change (w.Bx.Ao+1)+(w.bQ.Ao+1+((w.cG.Ao+1)+((W w.bo).Ao+1+0)))<=_;simp only[W,Sn];omega
def M7:c3.B 0->S|Z9 .bm=>bX.aS d.D| Z9 .aO=>d.B7|_=>[]
def Nb{k:H}[NeZero k](a:iv)(b:BX n k)(e:b.M Tf=Sr n):let w:cn:=⟨Bx b,bQ b,[],0⟩
  Bt d (.cG (.bG .ao)) a w (.count .ao) a {w with cG:=du (cZ (f3 b))} (mm.bF n k):=by
  have c:=mm.vr b e;apply mm.Fd pP uJ N Ef b e (M7 d) [] _ _ ?_ ?_ ?_
  · intro q;rcases q with q|i;·cases q<;>first|rfl|exact Zg W c.symm
    ·fin_cases i<;>rfl
  · intro q;rcases q with q|i;·cases q<;>first|rfl|exact Zg W c.symm
    ·fin_cases i<;>first|rfl|exact (Sj _).symm
  · intro q off;rcases q with q|i;·rfl
    ·fin_cases i<;>first|rfl|exact Ui (off (Tg 2) rfl)
end e8
namespace e8
open a7 (aQ ay)
open bf (J)
open d0 (Bx bQ)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
variable{n k:H}(d:cb n)
def iT:Zi (Be n)->iv|none=>{}|some r=>yo r (cost d.D r)
lemma Fp (a:Zi (Be n))(r:Be n):update (iT d a) (du r) (cost d.D r)=iT d (eh.jl (cost d.D) r a):=by cases a with|none=>rfl|some b=>
  by_cases h:cost d.D r<cost d.D b;·simp[iT,update,yo,eh.jl,h,Nat.not_le.mpr h]
  ·simp[iT,update,yo,eh.jl,h,Uq h]
lemma Aj (r:Be n):cost d.D r<=n^2:=by rw[Zy];exact bV.lL _ _
lemma Fq (a:Zi (Be n)):(iT d a).aE.Ao<=n^2∧(iT d a).bo<=n^2:=by cases a with|none=>exact⟨TX _,TX _⟩|some r=>exact⟨b0.eC _,Aj _ _⟩
def pY (n k:H):=mm.bF n k+dF.dH n+(1+(8*n^2+8))+(3*n^2+n*k+4)
def Of[NeZero k](b:BX n k)(g:b.M Tf=Sr n)(c:Zi (Be n)):let f:=cZ (f3 b)
  Bt d aH (iT d c) {Bx:=Bx b,bQ:=bQ b} .I (iT d (eh.jl (cost d.D) f c)) {} (pY n k):=by
 let f:=cZ (f3 b);let a:=iT d c;let w:cn:=⟨Bx b,bQ b,du f,cost d.D f⟩;have r:=Nb d a b g;have s:=bq d a (Bx b) (bQ b) f;have i:=b0.eC f;have m:=Aj d f;obtain⟨ho,hv⟩:=Fq d c;have h:=a4 d (a4 d (a4 d r s) (rO d a w ho hv i m)) (hQ d _ w);dsimp only;rw[<-Fp];apply p8 d h;have j:=mm.jZ b g;have l:b.Ao=n:=by simpa only[Th,List.length_finRange]using congrArg Vr g
 have o:(Bx b).Ao<=n^2:=by have e:=b0.jZ (b.M (fun p=>p.1.1)) n (by intro v h;obtain⟨p,_,rfl⟩:=List.mem_map.mp h;exact p.1.2);simpa only[Bx,Th,l,Zy]using e
 change (bQ b).Ao<=n*k at j;dsimp only[w,pY];change (V (aB f)).Ao<=n^2 at i;change _+(_+_+(V (aB f)).Ao+_+4)<=_;omega
def qI[Zj k]{K L:Type}[Z0 K](e:B↪K)(c:aN->L)(M:L->ay K L)(g:∀q,q≠.I->M (c q)=cm.bd e c (N q))(a:BX n k)(f:a.M Tf=Sr n)(b:Zi (Be n))(x y:AW K)(m:∀i,x (e i)=U d (iT d b) {Bx:=Bx a,bQ:=bQ a} i)(h:∀i,y (e i)=U d (iT d (eh.jl (cost d.D) (cZ (f3 a)) b)) {} i)(l:∀i,(∀j,e j≠i)->y i=x i):Sa (O M) (J (c aH) x) (Z7 (c .I) y) (pY n k):=cm.BR e c N M aH .I rfl g Z1 Z1 _ _ x y m h l (Of d a f b)
end e8
namespace gb
open a7 (aQ ay)
open bf (J)
open gY (bb cb cn)
open dw (aE aZ)
open e8 (iT)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
abbrev B:=gY.B⊕Z 5
abbrev p (s:bb):B:=Z9 (Z9 s)
abbrev b2:B:=Tg 0
abbrev bo:B:=Tg 1
abbrev g6:B:=Tg 2
abbrev x6:B:=Tg 3
abbrev c9:B:=Tg 4
abbrev vG:=gY.aN
abbrev v3:=e8.aN
abbrev FF:=dw.aN
def ve:e8.B->B|Z9 .aD=>p .aD| Z9 .bm=>p .bm|Z9 .aO=>p .B7| Z9 .Br=>p .d| Z9 .cz=>p .e|Z9 .cV=>p .jL| Z9 .cD=>p .B0|Z9 .kG=>p .cY| Tg i=>![p .jd,p .je,b2,bo,g6,x6,c9,p .a,p .b,p .c] i
def oo:e8.B↪B:=⟨ve,by decide⟩
def uI:AG B:=⟨p .c8,p .a,p .b,by decide,by decide,by decide⟩
inductive aN where|qB (s:vG)|tail (s:v3)|bz (s:FF)|qL|tD|I deriving Z0,Zc
abbrev aH:=aN.qB .aD
def th:vG->aN|.I=>.tail e8.aH|q=>.qB q
def om:v3->aN|.I=>.bz .aF|q=>.tail q
def yg:FF->aN|.I Z1=>aH|.I Zd=>.qL|q=>.bz q
def N:aN->ay B aN|.qB q=>cm.bd SR th (gY.N q)|.tail q=>cm.bd oo om (e8.N q)|.bz q=>dw.ax uI yg q|.qL=>a9.bR (p .c8) .qL .tD| .tD=>a9.bR c9 .tD .I|.I=>Zl
lemma Er (q:vG)(h:q≠.I):N (th q)=cm.bd SR th (gY.N q):=by cases q<;>first|rfl|contradiction
lemma Pw (q:v3)(h:q≠.I):N (om q)=cm.bd oo om (e8.N q):=by cases q<;>first|rfl|contradiction
lemma M1:dw.cI N uI yg:=by intro q h;cases q with|I b=>exact (h b rfl).elim|_=>rfl
variable{n k:H}(d:cb n k)
def Dy:e8.cb n:=⟨d.D,d.B7⟩
def U (a:Zi (Be n))(x:cn):AW B
 | Z9 q=>gY.U d x q|Tg i=>let r:=iT (Dy d) a
  ![[],[],r.aE,W r.bo,if r.c9 then[aL]else[]] i
def eN (a:Za bC):cb n k:={d with c8:=aE a}
lemma aq (b:Za bC)(a:Zi (Be n)):uI.aq (U d a {}) (aE b) [] []=U (eN d b) a {}:=by
 funext j;rcases j with (q|q)|q;·cases q<;>rfl
 ·rfl
 ·rfl
abbrev fy (n k:H)[Zj k]:=f7.bL n (Sm (SS k))
def Py[Zj k](w:cF n k)(a:Zi (Be n)):let b:=e7.bA d.D d.t [] w (fy n k)
  let c:=e7.b2 d.D d.t (fy n k) w
  Sa (O N) (J (.tail e8.aH) (U d a (gY.d5 b 0 0 []))) (Z7 (.bz .aF) (U d (eh.jl (cost d.D) c a) {})) (e8.pY n k):=by
  let b:=e7.bA d.D d.t [] w (fy n k);apply e8.qI (Dy d) oo om N Pw b (zx.Ep _ _ _ _) a
  · intro j;rcases j with q|q;·cases q<;>rfl
    ·fin_cases q<;>rfl
  · intro j;rcases j with q|q;·cases q<;>rfl
    ·fin_cases q<;>rfl
  · intro j off;rcases j with (q|q)|q;·cases q<;>first|rfl|exact (off (Tg 0) rfl).elim| exact (off (Tg 1) rfl).elim
    ·rfl
    ·fin_cases q<;>first|rfl|exact (off (Tg 4) rfl).elim| exact (off (Tg 5) rfl).elim| exact (off (Tg 6) rfl).elim
def pk (r:Be n):AW B| Z9 q=>gY.U ({d with c8:=[]}:cb n k) {} q| Tg i=>![[],[],e8.du r,W (cost d.D r),[]] i
def Bu (r:Be n)(a:Za bC):Sa (O N) (J aN.qL (U (eN d a) (Y r) {})) (Z7 .I (pk d r)) ((aE a).Ao+3):=by
 let b:=[(p .c8,aN.qL),(c9,aN.tD)];have c:a9.kL N aN.I b:=by repeat' constructor
 have h:=a9.n6 N .I b c (U (eN d a) (Y r) {});have e:a9.g0 b (U (eN d a) (Y r) {})=pk d r:=by
  funext j;rw[a9.oW];rcases j with (q|q)|q;·cases q<;>rfl
  ·rfl
  ·fin_cases q<;>rfl
 rw[e]at h;refine⟨⟨_,h⟩,(a9.nH _ _).trans ?_⟩;change (aE a).Ao+1+(1+1+0)<=(aE a).Ao+3;omega
end gb
namespace gX
open d0 (Bx bQ)
lemma iJ{n}(a:List (Z n)):(dq a).Ao<=a.Ao*n:=by simpa[dq]using b0.jZ (a.M Uz) n (by intro y hy;obtain⟨v,_,rfl⟩:=List.mem_map.mp hy;exact v.2)
lemma lb{n k}(a:BX n k):(Bx a).Ao<=a.Ao*n∧(bQ a).Ao<=a.Ao*k:=by
 constructor;·simpa[Bx,dq,Td,SI]using iJ (a.M Tf)
 ·simpa[bQ,dq,Td,SI]using iJ (a.M Prod.snd)
def bG{A1:Type*}[ZD A1](n k a:A1):=4*(a*n+a*k)+a*(5*n^2+6*n+2*k+5)+5
def tS{A1:Type*}[ZD A1](n k t:A1):=let AR:=t^2
 let a:=fun (m x:A1)=>m*(2*x+4)+2
 let c:=a t n+a t (t*n)+a n AR+(n+1)+(t*n+1)+(AR+1)
 let b:=AR*n+n*AR
 let w:=bG n k n+bG n k AR+c
 let d:=(2*k+2+k*(w+4*b+3*k+10+1)+(k+2))+2*n+k+b+6
 3*(n*n)+2*(n*n+n*k)+n*d+8
lemma Co{n k}(a:BX n k)(u:H)(h:a.Ao<=u):d0.rY a<=bG n k u:=by have i:=(lb a).1.trans (So n h);have l:=(lb a).2.trans (So k h);unfold d0.rY bG;gcongr
lemma HB{n k}(c:d0.j7 n k)(b:Za (Z n))(a:c.p.Ao<=n)(h:c.db<=n)(e:c.s.Ao<=c.t^2)(d:b.Ao<=n):d0.bF c b<=tS n k c.t:=by
 have i:=(lb c.p).1.trans (So n a);have l:=(lb c.p).2.trans (So k a);have m:=(iJ b).trans (So n d);have j:=Co c.p n a;have g:=Co c.s (c.t^2) e;have f:d0.kr c<=c.t^2*n+n*c.t^2:=by unfold d0.kr;gcongr
 unfold d0.bF d0.kv d0.vu eg.oS eg.n0 tS;dsimp only;gcongr
def qK{A1:Type*}[ZD A1](n k t:A1):=n*n+n*k+n*n+n*n+n+n+t^2*n+t^2*k+8
def rP{A1:Type*}[ZD A1](n k:A1):=(2*(n*n)+2)+(2*(n*k)+2)
def pR{A1:Type*}[ZD A1](n k t:A1):=1+(2*n+3+n*(12*n*k+6*n+2*k+13))+(2*t^2+2)+((2*(n+k)+1)*t^2+3)+tS n k t+(qK n k t+rP n k+1)
def aT{A1:Type*}[ZD A1](n k t:A1):=(2*(k*t^2*(n+k))+2)+(2*k+2)+(k*pR n k t+1)+(k+1)
noncomputable def dt (k t:H):Cr:=aT TA (SW k) (SW t)
lemma HX (n k t:H):(dt k t).eval n=aT n k t:=by simp[dt,aT,pR,tS,qK,rP,bG]
end gX
namespace zw
open Turing gY
open a7 (aQ)
open bf (J)
open b3 (R)
open d0 (Bx bQ)
open gX (qK rP)
variable{n k:H}(d:cb n k)
def bK:List (B×aN):=(Sr 8).M (fun i=>(p (Ed i),.clear i))
lemma yc:a9.kL N (.cd Z1 Z1) bK:=by repeat' constructor
def AK (x:cn):cn:={kt:=x.kt,jV:=x.jV,hA:=x.hA,B0:=x.B0,cY:=x.cY,aX:=x.aX,jL:=x.jL}
def z6 (x:cn):=x.jd.Ao+x.je.Ao+x.cR.Ao+x.db.Ao+x.bc+x.fc+x.kD.Ao+x.kE.Ao+8
def hQ (x:cn):Bt d (.clear 0) x (.cd Z1 Z1) (AK x) (z6 x):=by
 have h:=a9.n6 N (.cd Z1 Z1) bK yc (U d x);have a:a9.g0 bK (U d x)=U d (AK x):=by funext i;rw[a9.oW];rcases i with i|i;cases i<;>rfl;rfl
 rw[a]at h;refine⟨⟨_,h⟩,(a9.nH _ _).trans ?_⟩;change x.jd.Ao+1+(x.je.Ao+1+(x.cR.Ao+1+(x.db.Ao+1+((W x.bc).Ao+1+((W x.fc).Ao+1+(x.kD.Ao+1+(x.kE.Ao+1+0)))))))<=_;simp only[z6,W,Sn];omega
def lW (lab:Zb)(x:cn)(Bb Bg B0:cx):cn:=if lab then{x with jV:=Bb,je:=Bg,B0:=B0}else{x with kt:=Bb,jd:=Bg,B0:=B0}
def cd (lab:Zb)(x:cn)(w:cx):Bt d (.cd lab false) (lW lab x w [] []) (te lab true) (lW lab x [] w []) (2*w.Ao+2):=by
 let T:=U d (lW lab x [] [] []);have fr (a b:cx):bI T (p (xg lab)) (p .B0) a b=U d (lW lab x a [] b):=by funext i;cases lab<;>rcases i with i|i<;>first|rfl|cases i<;>rfl
 have bk (a b:cx):bI T (p .B0) (p (BT lab)) a b=U d (lW lab x [] b a):=by funext i;cases lab<;>rcases i with i|i<;>first|rfl|cases i<;>rfl
 have h:=et.ks N (Bb:=p (xg lab)) (Bg:=p .B0) (by cases lab<;>decide) (.cd lab Z1) (.cd lab Zd) rfl T w [];have g:=et.ks N (Bb:=p .B0) (Bg:=p (BT lab)) (by cases lab<;>decide) (.cd lab true) (te lab true) rfl T w.A1 [];rw[Sj,fr,fr]at h;rw[Sj,SN,SL,bk,bk]at g;have a:Bt d (.cd lab false) (lW lab x w [] []) (.cd lab true) (lW lab x [] [] w.A1) (w.Ao+1):=⟨⟨_,h⟩,Zf⟩;have b:Bt d (.cd lab true) (lW lab x [] [] w.A1) (te lab true) (lW lab x [] w []) (w.Ao+1):=⟨⟨_,g⟩,Zf⟩;exact p8 d (a4 d a b) (by omega)
def MS (u:cF n k)(j aX:H)(ff:cx):Bt d (.cd Z1 Z1) {kt:=Bx u,jV:=bQ u,cY:=j,aX:=aX,hA:=ff} .gs (d5 u j aX ff) ((2*(Bx u).Ao+2)+(2*(bQ u).Ao+2)):=a4 d (cd d Z1 {jV:=bQ u,cY:=j,aX:=aX,hA:=ff} (Bx u)) (cd d Zd {jd:=Bx u,cY:=j,aX:=aX,hA:=ff} (bQ u))
def PH (u:cF n k)(j c:H)(b:cx):Bt d .gs (d5 u j c b) .aK (d5 u (j+1) c b) 1:=by
 refine⟨⟨1,?_⟩,Zf⟩;have h:Sb (U d (d5 u j c b)) (p .cY) (aL::W j)=U d (d5 u (j+1) c b):=by funext i;rcases i with i|i;cases i<;>rfl;rfl
 exact congrArg (fun a=>Z7 aN.aK a) h
def b7 (u:cF n k)(j:H):Bt d .b7 (d5 u j 0 []) .I (d5 u 0 0 []) (j+1):=by
 have h:=a9.da N (p .cY) .b7 .I rfl (U d (d5 u j 0 []));have e:Sb (U d (d5 u j 0 [])) (p .cY) []=U d (d5 u 0 0 []):=by funext i;rcases i with i|i;cases i<;>rfl;rfl
 rw[e,show (U d (d5 u j 0 []) (p .cY)).Ao=j by simp[U,d5,W]]at h;exact⟨⟨_,h⟩,Zf⟩
def dA (u:cF n k)(j aX:H)(rem:cx):Bt d .aK (d5 u j aX rem) (if aX=0 then .b7 else .kq .ao) (d5 u j (aX-1) rem) 1:=by
 let T:=fun _:Unit=>U d (d5 u j 0 rem);have fr (f):d1.aq (p .aX) T f ()=U d (d5 u j f rem):=by funext i;rcases i with i|i;cases i<;>rfl;rfl
 refine⟨⟨1,?_⟩,Zf⟩;cases aX with|zero=>have h:=d1.os N (p .aX) .aK (.kq .ao) .b7 rfl T ();rwa[fr]at h| succ f=>have h:=d1.ma N (p .aX) .aK (.kq .ao) .b7 rfl T f ();rwa[fr,fr]at h
def eE (c e u:cF n k)(b f:Za (Z n))(j g:H)(a:cx)(i:c.Ao<=n)(o:b.Ao<=n)(p:f.Ao<=n)(l:u.Ao<=n)(m:e.Ao<=d.t^2):let q:=eQ (sC (fy (d5 c j g a) b f) e a) u
  Bt d (.clear 0) q .aK (d5 u (j+1) g a) (qK n k d.t+rP n k+1):=by let x:=eQ (sC (fy (d5 c j g a) b f) e a) u;have h:=a4 d (a4 d (hQ d x) (MS d u j g a)) (PH d u j g a);apply p8 d h;have z:=(gX.iJ f).trans (So n p);have ah:=(gX.iJ b).trans (So n o);have y:=(gX.lb c).1.trans (So n i);have A:=(gX.lb c).2.trans (So k i);have s:=(gX.lb e).1.trans (So n m);have r:=(gX.lb e).2.trans (So k m);have w:=(gX.lb u).1.trans (So n l);have v:=(gX.lb u).2.trans (So k l);change (Bx c).Ao+(bQ c).Ao+(dq b).Ao+(dq f).Ao+b.Ao+f.Ao+(Bx e).Ao+(bQ e).Ao+8+((2*(Bx u).Ao+2)+(2*(bQ u).Ao+2))+1<=_;unfold qK rP;omega
end zw
namespace zv
open Turing gY
open zw (dA b7 eE)
open gX (pR aT)
open f7 (cR)
open bf (J)
lemma split{n k}(a:0<k)(j:H)(b:Za (Z n))(f:Za (Za (Z n)))(h:b::f=(bL n a).drop j):∃i:Z k,i.1=j∧b=cR n a i∧f=(bL n a).drop (j+1):=by
 have c:=Zg Vr h;simp only[Sl,List.length_drop,f7.tq]at c;have d:j<k:=by omega
 have g:j<(bL n a).Ao:=by simpa[f7.tq]using d
 have e:=(List.cons.inj (h.trans (Tb g)));exact⟨⟨j,d⟩,rfl,by simpa[bL]using e.1,e.2⟩
variable{n k:H}[Zj k](d:cb n k)
def N2 (j:Z k)(b:Za (Z n))(e:Za (Za (Z n)))(a w:cF n k)(ak:b=cR n (Sm (SS k)) j)(ah:e=(bL n (Sm (SS k))).drop (j.1+1))(an:d.t^2<=w.Ao)(s:a.Ao+(b::e).aj.Ao<=n):let c:=iV d a (w.take (d.t^2)) e.aj.Ao
  let u:=a++d0.eQ c b
  Bt d .aK (d5 a j (e.Ao+1) (h7 w)) .aK (d5 u (j.1+1) e.Ao (h7 (w.drop (d.t^2)))) (pR n k d.t):=by
 let f:=Sm (SS k);let g:=w.take (d.t^2);let i:=h7 (w.drop (d.t^2));let c:=iV d a g e.aj.Ao;let u:=a++d0.eQ c b;let x:=d5 a j e.Ao (h7 w);let y:=fy x b e.aj;have p:g.Ao<=d.t^2:=by simp[g,UK]
 have A:=s;simp only[To,Su]at A;have m:a.Ao<=n:=by omega
 have o:b.Ao<=n:=by omega
 have l:e.aj.Ao<=n:=by omega
 have r:u.Ao<=n:=by simp only[u,d0.eQ,Su,Th];omega
 have AR:Bt d .aK (d5 a j (e.Ao+1) (h7 w)) (.kq .ao) x 1:=dA d _ _ _ _;have q:=IC d f j x rfl rfl rfl rfl rfl;rw[<-ak,show oH.db n f j=e.aj by rw[oH.db,<-ah]]at q;have C:Bt d (.aA .km) y (.nC .aK) (gg d .km y) (2*d.t^2+2):=by simpa only[An,hM,a7.W,Sn]using wP d .km y rfl rfl
 have v:=nC d (gg d .km y) w an rfl rfl rfl rfl;have ab:=gY.bA d a g b e.aj j e.Ao i;have H:=eE d a g u b e.aj j e.Ao i m o l r p;have h:=a4 d (a4 d (a4 d (a4 d (a4 d AR q) C) v) ab) H;apply p8 d h;have z:=gX.HB c b m l p o;have ag:hH.bF n k j.1<=2*n+3+n*(12*n*k+6*n+2*k+13):=by unfold hH.bF hH.kv;have:=j.2;gcongr
 unfold pR;gcongr;exact z
def vd (f:Za (Za (Z n)))(e w:cF n k)(j:H)(y:f=(bL n (Sm (SS k))).drop j)(s:e.Ao+f.aj.Ao<=n)(g:w.Ao=f.Ao*d.t^2):Bt d .aK (d5 e j f.Ao (h7 w)) .b7 (d5 (e++e7.bA d.D d.t e w f) (j+f.Ao) 0 []) (f.Ao*pR n k d.t+1):=by induction f generalizing e w j with|nil=>have C:w=[]:=List.length_eq_zero_iff.mp (by simpa only[Vi,UI]using g);subst w;simpa only[Vi,e7.bA,Sj,UI,Si,UV,eq_self,ite_true,Nat.zero_sub,show h7 ([]:cF n k)=[]by rfl]using dA d e j 0 []| cons b f ih=>
  have h:=split (Sm (SS k)) j b f y;have A:j<k:=by obtain⟨i,hi,_,_⟩:=h;exact hi▸i.2
  let l:Z k:=⟨j,A⟩;have m:b=cR n (Sm (SS k)) l∧f=(bL n (Sm (SS k))).drop (j+1):=by obtain⟨i,hi,bh,fh⟩:=h;exact⟨(Ty hi:i=l)▸bh,fh⟩
  have⟨hb,hf⟩:=m;have ah:d.t^2<=w.Ao:=by rw[g,Sl,SF];omega
  let c:=iV d e (w.take (d.t^2)) f.aj.Ao;let p:=d0.eQ c b;let u:=e++p;have v:u.Ao+f.aj.Ao<=n:=by simpa only[u,p,d0.eQ,Su,Th,To,SH]using s
  have z:(w.drop (d.t^2)).Ao=f.Ao*d.t^2:=by rw[List.length_drop,g,Sl,SF];omega
  have a:=N2 d l b f e w hb hf ah s;have r:=ih u (w.drop (d.t^2)) (l.1+1) hf v z;have o:=a4 d a r;have x:l.1+(b::f).Ao=l.1+1+f.Ao:=by simp;omega
  have q:e++e7.bA d.D d.t e w (b::f)=u++e7.bA d.D d.t u (w.drop (d.t^2)) f:=by change e++(p++_)=(_++_)++_;rw[Sh];rfl
  rw[x,q];exact p8 d o (by simp only[Sl,SF];omega)
def qB (w:cF n k)(hw:d.c8=h7 w)(wl:w.Ao=k*d.t^2):let bs:=bL n (Sm (SS k))
  Bt d (.aA .en) {} .I (d5 (e7.bA d.D d.t [] w bs) 0 0 []) (aT n k d.t):=by
 let bs:=bL n (Sm (SS k));have hl:bs.Ao=k:=f7.tq n _;have hf:bs.aj.Ao=n:=f7.xf n _;have a:=wP d .en {} rfl rfl;have b:=wP d .bL (gg d .en {}) rfl rfl;have ao:=a4 d a b;have sw:=vd d bs [] w 0 (by simp[bs]) (by simp[hf]) (by rwa[hl]);simp only[hl,UA,Si]at sw;rw[<-hw]at sw;have KJ:=a4 d (a4 d ao sw) (b7 d _ k);have length:d.c8.Ao=k*d.t^2*(n+k):=by rw[hw];exact wl▸fp.Ci w
 simpa only[aT,An,length,a7.W,Sn]using KJ
def IX (b:0<n)(w:cF n k)(a:d.c8=h7 w)(c:w.Ao=k*d.t^2):Bt d .aD {} .I (d5 (e7.bA d.D d.t [] w (bL n (Sm (SS k)))) 0 0 []) (1+aT n k d.t):=by have h:=xt d;rw[Zt (Nat.ne_of_gt b)]at h;exact a4 d h (qB d w a c)
def qI{K L:Type}[Z0 K](b:B↪K)(a:aN->L)(M:L->a7.ay K L)(c:∀l,l≠.I->M (a l)=cm.bd b a (N l))(g:0<n)(w:cF n k)(m:d.c8=h7 w)(f:w.Ao=k*d.t^2)(x y:K->cx)(h:∀i,x (b i)=U d {} i)(e:∀i,y (b i)=U d (d5 (e7.bA d.D d.t [] w (bL n (Sm (SS k)))) 0 0 []) i)(o:∀j,(∀i,b i≠j)->y j=x j):Sa (O M) (J (a .aD) x) (Z7 (a .I) y) (1+aT n k d.t):=cm.BR b a N M .aD .I rfl c Z1 Z1 _ _ x y h e o (IX d g w m f)
end zv
namespace gb
open a7 (aQ ay)
open bf (J)
open gY (cb)
open dw (aZ aE)
open eh (mg)
private def bj{X:Type*}{f:X->Zi X}{x y:X}{z:Zi X}{a b:H}(h:Sa f x (Y y) a)(j:Sa f y z b):Sa f x z (a+b):=by simpa only[Sk b a]using Sp f a b x y z h j
variable{n k:H}[Zj n][Zj k](d:cb n k)
def iQ (n k t:H):=(1+gX.aT n k t)+e8.pY n k
lemma Nn{AR:H}(a:List bC)(b:a.M bz=fp.es n k AR):(eh.a6 (n:=n) (k:=k) a).Ao=AR∧fp.dM (eh.a6 (n:=n) (k:=k) a)=a:=by obtain⟨w,hw,rfl⟩:=fp.P3 a b;simp[eh.CI,hw]
def bn (b:List bC)(i:b.M bz=fp.es n k (k*d.t^2))(a:Zi (Be n)):let g:=eh.gd (k:=k) d.D d.t (fy n k)
  Sa (O N) (J aH (U (eN d b) a {})) (Z7 (.bz .aF) (U (eN d b) (g b a) {})) (iQ n k d.t):=by let w:=eh.a6 (n:=n) (k:=k) b;let aY:=eN d b;let f:=e7.bA d.D d.t [] w (fy n k);obtain⟨len,hpack⟩:=Nn b i;have h:aY.c8=gY.h7 w:=Zg aE hpack.symm;let e:=U aY a (gY.d5 f 0 0 []);have c:Sa (O N) (J aH (U aY a {})) (Z7 (.tail e8.aH) e) (1+gX.aT n k d.t):=zv.qI aY SR th N Er (Sm (SS n)) w h len _ _ (fun _=>rfl) (fun _=>rfl) (by intro j off;cases j with|inl q=>exact (off q rfl).elim|inr q=>rfl);exact bj c (Py aY w a)
lemma O2 (b:Za bC)(f:aZ b=0):kP.AU (eh.gd (k:=k) d.D d.t (fy n k)) (cT b) b Zs=Y (eh.pq (k:=k) d.D d.t (fy n k) b):=by
 let c:=eh.gd (k:=k) d.D d.t (fy n k);let ok (s:Zi (Be n)):=∃q,s=Y q;have e ds a:ok (c ds a):=by cases a<;>exact⟨_,rfl⟩
 have h:=fp.BG c ok (fun ds a _=>e ds a) (cT b) b b (e b) Zs (fp.DE b b f rfl);obtain⟨r,hr⟩:=h;change kP.AU c _ _ none=Y ((kP.AU c _ _ none).AR 1);rw[hr];rfl
def jb (n k t:H):=let AR:=k*t^2
 let L:=AR*(n+k)
 (n*k)^AR*(iQ n k t+3*L+2)+(L+3)
def px (b:Za bC)(i:aZ b=0)(m:b.M bz=fp.es n k (k*d.t^2)):let r:=eh.aO (k:=k) d.D d.t (fy n k)
  Sa (O N) (J aH (U (eN d b) Zs {})) (Z7 .I (pk d r)) (jb n k d.t):=by
 let AR:=k*d.t^2;have f:(fy n k).Ao=k:=f7.tq n _;have z:b=mg (n:=n) (k:=k) AR:=oK.q3 (m.trans (eh.vC AR).symm) (i.trans (eh.vD AR).symm);have o:(aE b).Ao=AR*(n+k):=by rw[z,mg,fp.Ci,Sn]
 have h:cT b=(n*k)^AR:=by rw[z,mg,fp.Mi,Sn]
 let e:=eh.gd (k:=k) d.D d.t (fy n k);have c:=kP.xj N uI yg M1 (fun a=>U d a {}) e (iQ n k d.t) b Zs (fun ds a g=>by rw[aq,aq];exact bn d ds (g.trans m) a) i;rw[aq,aq]at c;have l:=O2 d b i;change kP.AU e _ _ Zs=_ at l;rw[l]at c;have j:=bj c (Bu d (eh.pq (k:=k) d.D d.t (fy n k) b) b);rw[h,o]at j;have g:eh.aO (k:=k) d.D d.t (fy n k)=eh.pq (k:=k) d.D d.t (fy n k) b:=by simp only[eh.aO,dif_neg (SS n),f];rw[z]
 dsimp only;rw[g];exact j
def qI{K L:Type}[Z0 K](b:B↪K)(a:aN->L)(M:L->ay K L)(e:∀q,q≠.I->M (a q)=cm.bd b a (N q))(c:List bC)(h:aZ c=0)(l:c.M bz=fp.es n k (k*d.t^2))(x y:AW K)(m:∀i,x (b i)=U (eN d c) Zs {} i)(f:∀i,y (b i)=pk d (eh.aO (k:=k) d.D d.t (fy n k)) i)(g:∀i,(∀j,b j≠i)->y i=x i):Sa (O M) (J (a aH) x) (Z7 (a .I) y) (jb n k d.t):=cm.BR b a N M aH .I rfl e Z1 Z1 _ _ x y m f g (px d c h l)
end gb
namespace gb
def DA{A1:Type*}[ZD A1](n k:A1):=((8*k+2)*n^3+7*n^2+8*n+3)+(13*n^4+4*n^3+5*n^2+6*n+3)+(1+(8*n^2+8))+(3*n^2+n*k+4)
noncomputable def xY (k t:H):Cr:=let x:=TA
 let K:=SW k
 let AR:=k*t^2
 let L:=SW AR*(x+K)
 (x*K)^AR*((1+gX.dt k t)+DA x K+3*L+2)+(L+3)
lemma HW (n k t:H):(xY k t).eval n=jb n k t:=by simp[xY,jb,iQ,gX.HX,DA,e8.pY,mm.bF,dF.dH]
end gb
namespace jA
open a7 (ay aQ)
open bf (J)
open dw (a0 aE aZ)
open b3 (R)
abbrev B:=Z 8
inductive G where|ao|aA|aR|eS|bA (aP:Zb)(Do:kb.G)|Bu|I deriving Z0,Zc
def bO (a:Zb):c1 B where
 toAG:=⟨0,1,2,by decide,by decide,by decide⟩
 ee:=if a then 4 else 3
 aU:=5
 l8:=by cases a<;>decide
 js:=by cases a<;>decide
 jm:=by cases a<;>decide
def cp:AG B:=⟨7,6,2,by decide,by decide,by decide⟩
def nA (a:Zb):kb.G->G|.ed=>if a then .bA Z1 .eS else .eS| .pG=>.I|s=>.bA a s
def N:G->ay B G| .ao=>.push 0 Z4 (E .aA)| .aA=>bf.cJ cp .aA .aR|.aR=>cy.bB 2 7 .aR .eS| .eS=>d1.dA 6 (.bA Zd .eS) .Bu| .bA aP s=>kb.ax (bO aP) (nA aP) s|.Bu=>ZH 0 (fun _ _=>Z1) (E .I)|.I=>Zl
def U (n k d b:H)(a:S):AW B:=![W 1,[],[],W n,W k,a,W b,W d]
def gZ (n k d:H)(a:S):AW B:=![[],[],[],W n,W k,a,[],W d]
def eZ (n k d:H):Za bC:=(SK d [⟨0,n-1⟩,⟨0,k-1⟩]).aj
private abbrev an (t:H)(p:G)(x:AW B)(q:G)(y:AW B):=(Z6 N)^[t] (Z7 p x)=Z7 q y
private lemma a4{a b p q r x y z}(h:an a p x q y)(g:an b q y r z):an (a+b) p x r z:=by change (Z6 N)^[a+b] _=_;rw[Sk a b,Sf,h,g]
private lemma aq (a:Zb)(n k d f:H)(w z:S):(bO a).aq (U n k d f w) (W 1) [] [] (W (if a then k else n)) z=U n k d f z:=by funext i;cases a<;>fin_cases i<;>rfl
private lemma bA (a:Zb)(n k d f:H)(b:S)(c:0< if a then k else n):an (2*(if a then k else n)+8) (.bA a .eS) (U n k d f b) (if a then .bA Z1 .eS else .eS) (U n k d f (a0 ⟨0,(if a then k else n)-1⟩++b)):=by
 have e:kb.cI N (bO a) (nA a):=by intro q h h';cases q<;>first|rfl|contradiction
 have h:=kb.rx N (bO a) (nA a) e (U n k d f b) 1 (if a then k else n) b;simpa[an,kb.ba,kb.rd,kb.AU,kb.d8,kb.qc,c,W7 c,or_self,Zk,or_true,decide_true,Zp,List.replicate_one,List.flatten_singleton,aE,List.flatMap_cons,List.flatMap_nil,Sj,nA,aq,SH]using h
lemma bE (n k d f:H)(a:S)(g:0<n)(e:0<k):an (f*(2*(n+k)+17)+1) .eS (U n k d f a) .Bu (U n k d 0 (aE (eZ n k f)++a)):=by induction f generalizing a with|zero=>simp[an,N,d1.dA,R,J,O,Sd,U,W,E,eZ,aE]|succ f ih=>
  have first:an 1 .eS (U n k d (f+1) a) (.bA Zd .eS) (U n k d f a):=by simp[an,N,d1.dA,R,J,O,Sd,U,W,E,Sg];funext i;fin_cases i<;>rfl
  have b:=a4 (a4 first (bA Zd n k d f a e)) (bA Z1 n k d f (a0 ⟨0,k-1⟩++a) g);have c:=a4 b (ih _);simp only[SC,Zp,Zk]at c;have h:1+(2*k+8)+(2*n+8)+(f*(2*(n+k)+17)+1)=(f+1)*(2*(n+k)+17)+1:=by ring
  rw[h]at c;simpa[eZ,SE,aE,TY,W8,Sh]using c
def bt (n k d:H):=d*(2*(n+k)+19)+5
lemma rx (n k d:H)(c:S)(j:0<n)(g:0<k):an (bt n k d) .ao (gZ n k d c) .I (gZ n k d (aE (eZ n k d)++c)):=by
 have l:an 1 .ao (gZ n k d c) .aA (U n k d 0 c):=by simp[an,N,R,J,O,Sd,gZ,U,W,E];funext i;fin_cases i<;>rfl
 have f:an (2*d+2) .aA (U n k d 0 c) .eS (U n k d d c):=by
  have h:=bf.hY N cp .aA .aR .eS rfl rfl (U n k d 0 c) d;have a:cp.aq (U n k d 0 c) (W d) [] []=U n k d 0 c:=by funext i;fin_cases i<;>rfl
  have b:cp.aq (U n k d 0 c) (W d) (W d) []=U n k d d c:=by funext i;fin_cases i<;>rfl
  rwa[a,b]at h
 have e (w):an 1 .Bu (U n k d 0 w) .I (gZ n k d w):=by simp[an,N,R,J,O,Sd,gZ,U,W,E];funext i;fin_cases i<;>rfl
 have h:=a4 (a4 (a4 l f) (bE n k d d c j g)) (e _);convert h using 1<;>simp[bt]<;>ring
lemma vD (n k d:H):aZ (eZ n k d)=0:=by induction d with|zero=>rfl|succ d ih=>simp_all[eZ,Sg,aZ]
lemma vC (n k d:H)(b:0<n)(a:0<k):(eZ n k d).M bz=fp.es n k d:=by induction d with|zero=>rfl|succ d ih=>simp only[eZ,Sg,To,List.flatten_nil,TO,SG,Vk,bz,Si,UC b,UC a,fp.es]at ih⊢;exact Zg (fun t=>n::k::t) ih
def aC:FinTM2:=Z8 N 7 5 .ao
def Ko (n k d:H)(a:S)(b:0<n)(c:0<k):Sa aC.af (J G.ao (gZ n k d a)) (Z7 G.I (gZ n k d (aE (eZ n k d)++a))) (bt n k d):=⟨⟨_,rx n k d a b c⟩,Zf⟩
end jA
namespace lC
open a7 (aQ ay)
open bf (J)
open b3 (R)
abbrev B:=Z 7
inductive G where|aA|aR|bE (jh:Zb)|add (jh:Zb)|fC (jh:Zb)|aJ (jh:Zb)|Bu|I deriving Z0,Zc
def cp:AG B:=⟨0,2,5,by decide,by decide,by decide⟩
def mul (a:Zb):c1 B where
 Bb:=if a then 1 else 0
 Bg:=if a then 4 else 3
 B0:=5
 ee:=if a then 3 else 2
 aU:=6
 sd:=by cases a<;>decide
 ts:=by cases a<;>decide
 td:=by cases a<;>decide
 l8:=by cases a<;>decide
 js:=by cases a<;>decide
 jm:=by cases a<;>decide
def cq:Zb->G|false=>.bE Zd|true=>.Bu
def N:G->ay B G| .aA=>cJ cp .aA .aR|.aR=>bB 5 0 .aR (.bE Z1)|.bE b=>ig (mul b) (.add b) (.aJ b)|.add b=>cJ (mul b).toAG (.add b) (.fC b)|.fC b=>bB 5 (mul b).Bb (.fC b) (.bE b)|.aJ b=>bB 6 (mul b).ee (.aJ b) (cq b)|.Bu=>a9.bR 2 .Bu .I|.I=>Zl
def aC:FinTM2:=Z8 N 0 4 .aA
def U (t k a b c:H):AW B:=![W t,W k,W a,W b,W c,[],[]]
def bt (t k:H):=2*k*t^2+6*t^2+7*t+7
private abbrev an (Ap:H)(a:G)(x:AW B)(b:G)(y:AW B):=(Z6 N)^[Ap] (Z7 a x)=Z7 b y
private lemma a4{s t a b c x y z}(h:an s a x b y)(g:an t b y c z):an (s+t) a x c z:=by change (Z6 N)^[s+t] _=_;rw[Sk s t,Sf,h,g]
private lemma dG (b:Zb)(a n:H)(c:AW B):an (n*(2*a+4)+2) (.bE b) ((mul b).aq c (W a) (W 0) [] (W n) []) (cq b) ((mul b).aq c (W a) (W (n*a)) [] (W n) []):=by simpa only[an,Si]using bf.n1 N (mul b) (.bE b) (.add b) (.fC b) (.aJ b) (cq b) rfl rfl rfl rfl c a n 0
lemma BR (t k:H):an (bt t k) .aA (U t k 0 0 0) .I (U t k 0 (t^2) (k*t^2)):=by
 have g (d):cp.aq (U t k 0 0 0) (W t) (W d) []=U t k d 0 0:=by funext i;fin_cases i<;>rfl
 have e (s):(mul Z1).aq (U t k t 0 0) (W t) (W s) [] (W t) []=U t k t s 0:=by funext i;fin_cases i<;>rfl
 have f (d):(mul Zd).aq (U t k t (t^2) 0) (W k) (W d) [] (W (t^2)) []=U t k t (t^2) d:=by funext i;fin_cases i<;>rfl
 have j:an (2*t+2) .aA (U t k 0 0 0) (.bE Z1) (U t k t 0 0):=by have h:=bf.hY N cp .aA .aR (.bE Z1) rfl rfl (U t k 0 0 0) t;change an _ _ (cp.aq _ _ (W 0) []) _ _ at h;rwa[g,g]at h
 have b:=dG Z1 t t (U t k t 0 0);change an _ _ ((mul Z1).aq _ _ (W 0) _ _ _) _ _ at b;rw[e,e,<-Zy]at b;have c:=dG Zd k (t^2) (U t k t (t^2) 0);change an _ _ ((mul Zd).aq _ _ (W 0) _ _ _) _ _ at c;rw[f,f,Ue (t^2) k]at c;have a:=a9.da N 2 .Bu .I rfl (U t k t (t^2) (k*t^2));have l:Sb (U t k t (t^2) (k*t^2)) (2:Z 7) []=U t k 0 (t^2) (k*t^2):=by funext i;fin_cases i<;>rfl
 rw[l,show (U t k t (t^2) (k*t^2) 2).Ao=t by simp[U,W]]at a;have h:=a4 (a4 (a4 j b) c) a;convert h using 1;unfold bt;ring
def Kk (t k:H):Sa aC.af (J .aA (U t k 0 0 0)) (Z7 .I (U t k 0 (t^2) (k*t^2))) (bt t k):=⟨⟨_,BR t k⟩,Zf⟩
end lC
namespace fI
open a7 (ay aQ)
open bf (J)
open gb (B p g6 x6)
open dw (aE)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
abbrev vY:=lC.G
abbrev v7:=jA.G
abbrev vX:=gb.aN
abbrev gD:B:=p .aD
abbrev kp:B:=p .bm
abbrev iR:B:=p .bZ
abbrev j2:B:=p .b8
abbrev El:B:=g6
abbrev wS:B:=x6
abbrev yK:B:=p .jq
abbrev uE:B:=p .cY
abbrev GW:B:=p .c8
def yH:Z 7↪B:=⟨![j2,iR,p .a,yK,uE,p .b,p .c],by decide⟩
def eZ:Z 8↪B:=⟨![p .a,p .b,p .c,gD,iR,GW,p .B0,uE],by decide⟩
inductive G where|ao|bD (s:vY)|zero (s:v7)|mx|dX (s:vX)|my|I deriving Z0,Zc
def u6:vY->G|.I=>.zero .ao|q=>.bD q
def vB:v7->G|.I=>.mx|q=>.zero q
def uZ:vX->G|.I=>.my|q=>.dX q
abbrev aH:=G.ao
def N:G->ay B G|.ao=>nk.vy gD .I (.bD .aA)| .bD q=>cm.bd yH u6 (lC.N q)| .zero q=>cm.bd eZ vB (jA.N q)|.mx=>a9.bR uE .mx (.dX gb.aH)| .dX q=>cm.bd (SZ _) uZ (gb.N q)| .my=>a9.bR yK .my .I|.I=>Zl
lemma OU (q:vY)(h:q≠.I):N (u6 q)=cm.bd yH u6 (lC.N q):=by cases q<;>first|rfl|contradiction
lemma Qx (q:v7)(h:q≠.I):N (vB q)=cm.bd eZ vB (jA.N q):=by cases q<;>first|rfl|contradiction
lemma Ov (q:vX)(h:q≠.I):N (uZ q)=cm.bd (SZ _) uZ (gb.N q):=by cases q<;>first|rfl|contradiction
variable{n k:H}(D:Bo n)(t:H)
def U (k:H)(b d:H)(e a:S)(c:H):AW B
 | Z9 (Z9 i)=>match i with|.aD=>W n|.bZ=>W k|.b8=>W t|.bm=>bX.aS D|.jq=>W b|.cY=>W d|.c8=>e|_=>[]
 |Z9 (Tg _)=>[]| Tg i=>![[],[],a,W c,[]] i
abbrev aY (k:H):=U D t k 0 0 [] [] 0
abbrev aO (k:H)(r:Be n):=U D t k 0 0 [] (e8.du r) (cost D r)
private abbrev an (p:G)(b:AW B)(q:G)(c:AW B)(Ap:H):=Sa (O N) (J p b) (Z7 q c) Ap
def xt (k:H):an .ao (aY D t k) (if n=0 then .I else .bD .aA) (aY D t k) 1:=by exact⟨⟨1,nk.DH N gD .ao .I (.bD .aA) rfl n (aY D t k) rfl⟩,Zf⟩
def Hl (k:H):an (.bD .aA) (aY D t k) (.zero .ao) (U D t k (t^2) (k*t^2) [] [] 0) (lC.bt t k):=by
  apply cm.BR yH u6 lC.N N .aA .I rfl OU Z1 Z1 _ _ _ _ ?_ ?_ ?_ (lC.Kk t k);·intro i;fin_cases i<;>rfl
  ·intro i;fin_cases i<;>rfl
  · intro i off;rcases i with (q|q)|q;·cases q<;>first|rfl|exact (off 3 rfl).elim|exact (off 4 rfl).elim
    ·rfl
    ·rfl
abbrev yL (n k t:H):=jA.eZ n k (k*t^2)
def MN (a:0<k)(b:0<n):an (.zero .ao) (U D t k (t^2) (k*t^2) [] [] 0) .mx (U D t k (t^2) (k*t^2) (aE (yL n k t)) [] 0) (jA.bt n k (k*t^2)):=by
  have j:=jA.Ko n k (k*t^2) [] b a;simp only[Sj]at j;apply cm.BR eZ vB jA.N N .ao .I rfl Qx Z1 Z1 _ _ _ _ ?_ ?_ ?_ j;·intro i;fin_cases i<;>rfl
  ·intro i;fin_cases i<;>rfl
  · intro i off;rcases i with (q|q)|q;·cases q<;>first|rfl|exact (off 5 rfl).elim
    ·rfl
    ·rfl
def mx (k:H)(c:S):an .mx (U D t k (t^2) (k*t^2) c [] 0) (.dX gb.aH) (U D t k (t^2) 0 c [] 0) (k*t^2+1):=by
 let a:=[(uE,G.mx)];have b:a9.kL N (.dX gb.aH) a:=by repeat' constructor
 have h:=a9.n6 N _ a b (U D t k (t^2) (k*t^2) c [] 0);have d:a9.g0 a (U D t k (t^2) (k*t^2) c [] 0)=U D t k (t^2) 0 c [] 0:=by
  funext i;rw[a9.oW];rcases i with (q|q)|q;·cases q<;>rfl
  ·rfl
  ·fin_cases q<;>rfl
 rw[d]at h;refine⟨⟨_,h⟩,(a9.nH _ _).trans ?_⟩;change (W (k*t^2)).Ao+1+0<=_;simp[W]
def my (k:H)(r:Be n):an .my (U D t k (t^2) 0 [] (e8.du r) (cost D r)) .I (aO D t k r) (t^2+1):=by
 let a:=[(yK,G.my)];have b:a9.kL N G.I a:=by repeat' constructor
 have h:=a9.n6 N .I a b (U D t k (t^2) 0 [] (e8.du r) (cost D r));have c:a9.g0 a (U D t k (t^2) 0 [] (e8.du r) (cost D r))=aO D t k r:=by
  funext i;rw[a9.oW];rcases i with (q|q)|q;·cases q<;>rfl
  ·rfl
  ·fin_cases q<;>rfl
 rw[c]at h;refine⟨⟨_,h⟩,(a9.nH _ _).trans ?_⟩;change (W (t^2)).Ao+1+0<=_;simp[W]
end fI
namespace fI
open a7 (ay aQ)
open bf (J)
open dw (aE)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
abbrev B:=gb.B
variable{n k:H}(D:Bo n)(t:H)
def dX[Zj n][Zj k]:let r:=lD.md D k t (Sm (SS k))
  Sa (O N) (J (.dX gb.aH) (U D t k (t^2) 0 (aE (yL n k t)) [] 0)) (Z7 .my (U D t k (t^2) 0 [] (e8.du r) (cost D r))) (gb.jb n k t):=by
  let d:gY.cb n k:=⟨D,t,[],[],[]⟩;have a:=Sm (SS n);have b:=Sm (SS k);apply gb.qI d (SZ _) uZ N Ov (yL n k t) (jA.vD _ _ _) (jA.vC _ _ _ a b)
  · intro i;rcases i with (q|q)|q;·cases q<;>rfl
    ·rfl
    ·fin_cases q<;>rfl
  · intro i;rcases i with (q|q)|q;·cases q<;>rfl
    ·rfl
    ·fin_cases q<;>rfl
  ·intro i h;exact (h i rfl).elim
def bt (n k t:H):=1+lC.bt t k+jA.bt n k (k*t^2)+(k*t^2+1)+gb.jb n k t+(t^2+1)
private def Bw{p q r:G}{b c e:AW B}{Ap aa:H}(h:Sa (O N) (J p b) (Z7 q c) Ap)(j:Sa (O N) (J q c) (Z7 r e) aa):Sa (O N) (J p b) (Z7 r e) (Ap+aa):=by simpa only[Sk aa Ap]using Sp _ Ap aa _ _ _ h j
def px (b:0<k):let r:=lD.md D k t b
    Sa (O N) (J aH (aY D t k)) (Z7 .I (aO D t k r)) (bt n k t):=by
  let _:Zj k:=⟨b.ne'⟩;let r:=lD.md D k t b;have a:=xt D t k;by_cases c:n=0
  · subst n;rw[ZJ rfl]at a;obtain⟨gk,rm⟩:=nk.HI D r;change cost D r=0 at rm;have d:aO D t k r=aY D t k:=by change U _ _ _ _ _ _ (bJ.V (ch.aB r)) (cost D r)=_;rw[gk,rm]
    dsimp only;rw[d];exact{a with steps_le_m:=a.steps_le_m.trans (by unfold bt;omega)}
  ·let _:Zj n:=⟨c⟩;rw[Zt c]at a;exact Bw (Bw (Bw (Bw (Bw a (Hl D t k)) (MN D t b (Sm c))) (mx D t k _)) (dX (k:=k) D t)) (my D t k r)
noncomputable def dt (k t:H):Cr:=let AR:=SW (k*t^2)
 1+SW (lC.bt t k)+(AR*(2*(TA+SW k)+19)+5)+(AR+1)+gb.xY k t+SW (t^2+1)
lemma k4 (n k t:H):(dt k t).eval n=bt n k t:=by simp[dt,bt,jA.bt,gb.HW]
end fI
namespace j9
open a7 (ay aQ)
open bf (J)
open e5 (bj)
open b5 (bb)
abbrev B:=b5.B 4
abbrev j6:=b5.G
inductive aN where|kB|na|kZ|mC deriving Z0
instance:Zc aN where
 elems:={.kB,.na,.kZ,.mC}
 complete s:=by cases s<;>simp
def An:aN->B|.kB|.kZ=>Tg 0|.na=>Tg 2|.mC=>Tg 3
def a8:aN->B|.kB| .na=>Z9 .Br|.kZ| .mC=>Z9 .cz
def aM (s:aN):AG B:=⟨An s,a8 s,Z9 .cV,by cases s<;>decide,by cases s<;>decide,by cases s<;>decide⟩
inductive gG where|add (s:aN)|aR (s:aN)|cD (l:j6)|dx|fv deriving Z0
instance:Zc gG where
 elems:=Finset.univ.image gG.add∪Finset.univ.image gG.aR∪Finset.univ.image gG.cD∪{.dx,.fv}
 complete p:=by cases p<;>simp[Finset.mem_image]
def cq:aN->gG|.kB=>.add .na| .na=>.add .kZ|.kZ=>.add .mC| .mC=>.cD .aA
def iz (a:gG->Λ):j6->Λ|.I=>a .dx|l=>a (.cD l)
def r4 (a:gG->Λ)(b:Λ):gG->ay B Λ| .add s=>cJ (aM s) (a (.add s)) (a (.aR s))| .aR s=>bB (Z9 .cV) (An s) (a (.aR s)) (a (cq s))|.cD l=>bW.bd (Sq B) (iz a) (b5.N 4 l)| .dx=>a9.bR (Z9 .Br) (a .dx) (a .fv)|.fv=>a9.bR (Z9 .cz) (a .fv) b
def U (n a m:H)(c:S)(u v b d:H)(e:S):AW B:=b5.U n b d 0 c e ![W a,W m,W u,W v]
private def k1 (s:aN)(a u v:H):=match s with|.kB|.kZ=>a|.na=>u|.mC=>v
def n3{X:Type}(s:aN)(f:H->H->X)(q a:H):X:=match s with|.kB|.na=>f q a|.kZ|.mC=>f a q
def oP (s:aN)(n a m:H)(b:S)(u v q d:H)(c:S):=n3 s (fun i j=>U n a m b u v i j c) q d
lemma D5 (s:aN)(n a m:H)(b:S)(u v q d:H)(c:S):(aM s).aq (oP s n a m b u v 0 d c) (W (k1 s a u v)) (W q) []=oP s n a m b u v q d c:=by funext j;cases s<;>cases j with|inl k=>cases k<;>rfl|inr k=>fin_cases k<;>rfl
def lf{n a m:H}(b:a+m<=n)(u:Z m):Z n:=⟨a+u.1,by omega⟩
def ji (n:H):=5*n^2+10*n+10
lemma Mz (n a u v:H)(b:a+u<n)(c:a+v<n):(((2*a+2)+(2*u+2))+((2*a+2)+(2*v+2))+(5*n^2+4*n))+((a+u+1)+(a+v+1))<=ji n:=by unfold ji;omega
section ir
variable{Λ:Type}(M:Λ->ay B Λ)(F:gG->Λ)(I:Λ)(P:∀l,M (F l)=r4 F I l)
include P in def s7 (s:aN)(n a m:H)(c:S)(u v q e:H)(d:S):let b:=fun Bg=>oP s n a m c u v Bg e d
  Sa (O M) (J (F (.add s)) (b q)) (Z7 (F (cq s)) (b (q+k1 s a u v))) (2*k1 s a u v+2):=by have h:=bf.v8 M (aM s) (F (.add s)) (F (.aR s)) (F (cq s)) (P (.add s)) (P (.aR s)) (oP s n a m c u v 0 e d) (k1 s a u v) q;simpa only[D5]using h
include P in def N7 (n a m:H)(e:S)(u v:H)(d:S):let b:=fun r c=>U n a m e u v r c d
  Sa (O M) (J (F (.add .kB)) (b 0 0)) (Z7 (F (.add .kZ)) (b (a+u) 0)) ((2*a+2)+(2*u+2)):=by have h:=s7 M F I P .kB n a m e u v 0 0 d;have t:=s7 M F I P .na n a m e u v a 0 d;simp only[oP,n3,k1,cq,Si]at h t;exact bj h t
include P in def Gb (n a m:H)(e:S)(u v r:H)(d:S):let b:=fun c=>U n a m e u v r c d
  Sa (O M) (J (F (.add .kZ)) (b 0)) (Z7 (F (.cD .aA)) (b (a+v))) ((2*a+2)+(2*v+2)):=by have h:=s7 M F I P .kZ n a m e u v 0 r d;have t:=s7 M F I P .mC n a m e u v a r d;simp only[oP,n3,k1,cq,Si]at h t;exact bj h t
include P in private def v9{n:H}(d:Bo n)(a m u v:H)(r c:Z n)(e:S):let b:=fun Bp=>U n a m (aS d) u v r c Bp
  Sa (O M) (J (F (.cD .aA)) (b e)) (Z7 (F .dx) (b (.bit (d r c)::e))) (5*n^2+4*n):=by
 have f (l:j6)(hl:l≠.I):M (iz F l)=bW.bd (Sq B) (iz F) (b5.N 4 l):=by cases l<;>first|exact P _| contradiction
 exact bW.eY (Sq B) (iz F) (b5.N 4) M .I rfl f _ _ rfl (b5.kU d r c e ![W a,W m,W u,W v])
private lemma wJ (n a m:H)(b:S)(u v r c:H)(d:S):Sb (U n a m b u v r c d) (Z9 .Br) []=U n a m b u v 0 c d:=by funext j;cases j with|inl k=>cases k<;>rfl|inr k=>rfl
private lemma wH (n a m:H)(b:S)(u v r c:H)(d:S):Sb (U n a m b u v r c d) (Z9 .cz) []=U n a m b u v r 0 d:=by funext j;cases j with|inl k=>cases k<;>rfl|inr k=>rfl
include P in def F2 (n a m:H)(d:S)(u v r c:H)(e:S):let b:=fun i j=>U n a m d u v i j e
  Sa (O M) (J (F .dx) (b r c)) (Z7 I (b 0 0)) ((r+1)+(c+1)):=by let b:=fun i j=>U n a m d u v i j e;have f:=a9.da M (Z9 .Br) (F .dx) (F .fv) (P .dx) (b r c);change (Z6 M)^[(W r).Ao+1] (Z7 (F .dx) (b r c))=Z7 (F .fv) (Sb (b r c) (Z9 .Br) [])at f;rw[show Sb (b r c) (Z9 .Br) []=b 0 c from wJ n a m d u v r c e,show (W r).Ao=r by simp[W]]at f;let first:Sa (O M) (J (F .dx) (b r c)) (Z7 (F .fv) (b 0 c)) (r+1):=⟨⟨_,f⟩,le_rfl⟩;have g:=a9.da M (Z9 .cz) (F .fv) I (P .fv) (b 0 c);change (Z6 M)^[(W c).Ao+1] (Z7 (F .fv) (b 0 c))=Z7 I (Sb (b 0 c) (Z9 .cz) [])at g;rw[show Sb (b 0 c) (Z9 .cz) []=b 0 0 from wH n a m d u v 0 c e,show (W c).Ao=c by simp[W]]at g;let h:Sa (O M) (J (F .fv) (b 0 c)) (Z7 I (b 0 0)) (c+1):=⟨⟨_,g⟩,le_rfl⟩;exact bj first h
include P in def yd{n:H}(e:Bo n)(a m:H)(k:a+m<=n)(u v:Z m)(d:S):let b:=fun Bp=>U n a m (aS e) u v 0 0 Bp
  Sa (O M) (J (F (.add .kB)) (b d)) (Z7 I (b (.bit (cS.dN e a m k u v)::d))) (ji n):=by let g:=aS e;let r:=lf k u;let c:=lf k v;let w:=Zw (e r c)::d;have h:=N7 M F I P n a m g u v d;have i:=Gb M F I P n a m g u v (a+u.1) d;have j:=v9 M F I P e a m u v r c d;have f:=F2 M F I P n a m g u v r c w;exact b9 (bj (bj (bj h i) j) f) (Mz n a u v r.2 c.2)
end ir
end j9
namespace j9
open a7 (ay aQ)
open bf (J)
open e5 (bj)
open d1 (dA)
inductive G where|aA (cz:Zb)|aR (cz:Zb)|bE (cz:Zb)|eF (l:gG)|I deriving Z0
instance:Zc G where
 elems:=Finset.univ.image G.aA∪Finset.univ.image G.aR∪Finset.univ.image G.bE∪Finset.univ.image G.eF∪{.I}
 complete l:=by cases l<;>simp[Finset.mem_image]
def c8 (a:Bool):B:=if a then Tg 3 else Tg 2
def rK (a:Zb):AG B:=⟨Tg 1,c8 a,Z9 .cV,by cases a<;>decide,by decide,by cases a<;>decide⟩
def jX (a:Zb):G:=if a then .eF (.add .kB)else .aA Zd
def zero (a:Zb):G:=if a then .bE Z1 else .I
def ax (a:G->Λ):G->ay B Λ| .aA s=>cJ (rK s) (a (.aA s)) (a (.aR s))|.aR s=>bB (Z9 .cV) (Tg 1) (a (.aR s)) (a (.bE s))| .bE s=>dA (c8 s) (a (jX s)) (a (zero s))| .eF l=>r4 (fun q=>a (.eF q)) (a (.bE Zd)) l|.I=>Zl
def cI (M:Λ->ay B Λ)(a:G->Λ):=∀l,l≠.I->M (a l)=ax a l
structure oO (m:H)where
 bD:H
 ao:H
 D:Bo bD
 AZ:ao+m<=bD
def oO.eM (w:oO m):Bo m:=cS.dN w.D w.ao m w.AZ
def oO.gZ (w:oO m)(u v:H)(a:S):=U w.bD w.ao m (aS w.D) u v 0 0 a
def rz (n a:H):=a*(1+ji n)+1
def iG (n m:H):=(2*m+2)+rz n m
def rV (n m a:H):=a*(1+iG n m)+1
def dH (n m:H):=(2*m+2)+rV n m m
section Full
variable{Λ:Type}(M:Λ->ay B Λ)(F:G->Λ)(P:cI M F){m:H}(w:oO m)
private def wZ:qt.vM B Λ m where
 l2:=M
 aA s:=F (.aA s)
 aR s:=F (.aR s)
 bE s:=F (.bE s)
 eF:=F (.eF (.add .kB))
 I:=F .I
 aM:=rK
 U:=w.gZ
 cp s:=P (.aA s) (by simp)
 bk s:=P (.aR s) (by simp)
 aK s:=by cases s<;>exact P _ (by simp)
 nJ s q j B7:=by cases s<;>constructor<;>funext i<;>fin_cases i<;>rfl
include P in def x3 (a:S):let b:=fun Bp=>w.gZ 0 0 Bp
  Sa (O M) (J (F (.aA Z1)) (b a)) (Z7 (F .I) (b (aS w.eM++a))) (dH w.bD m):=by exact qt.bm (wZ M F P w) (ji w.bD) w.eM (yd M (fun l=>F (.eF l)) (F (.bE Zd)) (fun l=>P (.eF l) (by simp)) w.D w.ao m w.AZ) a
end Full
lemma wv (n m:H):dH n m=m^2*(5*n^2+10*n+13)+6*m+3:=by unfold dH rV iG rz ji;ring
lemma wx{n m aj:H}(d:m<=n)(c:n^2<=aj):dH n m<=37*(aj+1)^2:=by
 have b:n<=aj+1:=by nlinarith
 have a:m^2<=aj:=(TE d 2).trans c;have e:m^2*n^2<=(aj+1)^2:=by rw[Zy (aj+1)];exact UX (by omega) (by omega)
 have f:m^2*n<=(aj+1)^2:=by rw[Zy (aj+1)];exact UX (by omega) b
 have g:aj+1<=(aj+1)^2:=by nlinarith
 rw[wv,show m^2*(5*n^2+10*n+13)=5*(m^2*n^2)+10*(m^2*n)+13*m^2 by ring];omega
def aC:FinTM2:=Z8 (ax id) (Z9 .bm) (Z9 .aO) (.aA false)
def xZ{n:H}(b:Bo n)(a m:H)(d:a+m<=n)(c:S):Sa aC.af (J (G.aA Z1) (U n a m (aS b) 0 0 0 0 c)) (Z7 G.I (U n a m (aS b) 0 0 0 0 (aS (cS.dN b a m d)++c))) (dH n m):=x3 (ax id) id (fun _ _=>rfl) (⟨n,a,b,d⟩:oO m) c
end j9
namespace jz
open a7 (aQ ay)
open bf (J)
open bJ (a0)
open b3 (R)
inductive bb where|aD|c8|B0|aO deriving Z0
instance:Zc bb where
 elems:={.aD,.c8,.B0,.aO}
 complete:=by intro x;cases x<;>simp
inductive G where|gK|qF|bE|fZ|nE|qE|I deriving Z0
instance:Zc G where
 elems:={.gK,.qF,.bE,.fZ,.nE,.qE,.I}
 complete:=by intro x;cases x<;>simp
abbrev B (m:H):=bb⊕Z m
def ng (m:H):AG (B m)where
 Bb:=Z9 .aD
 Bg:=Z9 .c8
 B0:=Z9 .B0
 sd:=by simp
 ts:=by simp
 td:=by simp
def vn (m:H):AG (B m)where
 Bb:=Z9 .c8
 Bg:=Z9 .aO
 B0:=Z9 .B0
 sd:=by simp
 ts:=by simp
 td:=by simp
def ax{L:Type}(m:H)(a:G->L):G->ay (B m) L| .gK=>ck.dB (ng m) (a .gK) (a .qF)|.qF=>ck.dW (ng m) (a .qF) (a .bE)| .bE=>d1.dA (Z9 .c8) (a .fZ) (a .I)| .fZ=>.push (Z9 .aO) Z3 (E (a .nE))| .nE=>ck.dB (vn m) (a .nE) (a .qE)| .qE=>ck.dW (vn m) (a .qE) (a .bE)|.I=>Zl
def cI{m:H}{L:Type}(M:L->ay (B m) L)(a:G->L):=∀l,l≠.I->M (a l)=ax m a l
def U{m:H}(b e a c:S)(d:AW (Z m)):AW (B m)|Z9 .aD=>b| Z9 .c8=>e|Z9 .B0=>a| Z9 .aO=>c|Tg i=>d i
lemma Qo{m}(w c a:S)(b:AW (Z m)):(ng m).aq (U w [] [] a b) w c []=U w c [] a b:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
lemma Qe{m}(w c a out':S)(b:AW (Z m)):(vn m).aq (U w c [] a b) c out' []=U w c [] out' b:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
@[simp]private lemma OG{m}(w c B0 B7 z:S)(Q:AW (Z m)):Sb (U w c B0 B7 Q) (Z9 .c8) z=U w z B0 B7 Q:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
@[simp]private lemma u0{m}(w c B0 B7 z:S)(Q:AW (Z m)):Sb (U w c B0 B7 Q) (Z9 .aO) z=U w c B0 z Q:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
private lemma a4{X:Type*}{f:X->X}{a b c:X}{i j:H}(h:f^[i] a=b)(k:f^[j] b=c):f^[i+j] a=c:=by rw[Sk i j,Sf,h,k]
variable{m:H}{L:Type}(M:L->ay (B m) L)(F:G->L)(P:cI M F)(Q:AW (Z m))
include P in lemma wQ (n:H)(a:S):(Z6 M)^[2*n+2] (Z7 (F .gK) (U (W n) [] [] a Q))=Z7 (F .bE) (U (W n) (W n) [] a Q):=by have h:=ck.eI M (ng m) (F .gK) (F .qF) (F .bE) (P _ (by simp)) (P _ (by simp)) (U (W n) [] [] a Q) (W n) [];simpa only[Qo,Sj,W,Sn]using h
include P in lemma GG (w:S)(c:H)(a:S):(Z6 M)^[2*c+2] (Z7 (F .nE) (U w (W c) [] a Q))=Z7 (F .bE) (U w (W c) [] (W c++a) Q):=by have h:=ck.eI M (vn m) (F .nE) (F .qE) (F .bE) (P _ (by simp)) (P _ (by simp)) (U w (W c) [] a Q) (W c) a;simpa only[Qe,W,Sn]using h
include P in private lemma ma (w:S)(c:H)(a:S):(Z6 M)^[1] (Z7 (F .bE) (U w (W (c+1)) [] a Q))=Z7 (F .fZ) (U w (W c) [] a Q):=by simp[R,J,O,P .bE (by decide),ax,d1.dA,Sd,E,W,Sg,U,OG]
include P in lemma fZ (w:S)(c:H)(a:S):(Z6 M)^[1] (Z7 (F .fZ) (U w (W c) [] a Q))=Z7 (F .nE) (U w (W c) [] (.comma::a) Q):=by simp[R,J,O,P .fZ (by decide),ax,Sd,E,U,u0]
include P in lemma rL (w:S)(c:H)(a:S):(Z6 M)^[c^2+3*c+1] (Z7 (F .bE) (U w (W c) [] a Q))=Z7 (F .I) (U w [] [] (V (Sx c)++a) Q):=by induction c generalizing a with|zero=>simp[R,J,O,P .bE (by decide),ax,d1.dA,Sd,E,W,U,V]|succ c ih=>
  have h₁:=ma M F P Q w c a;have h₂:=fZ M F P Q w c a;have h₃:=GG M F P Q w c (Ze::a);have h:=a4 (a4 (a4 h₁ h₂) h₃) (ih (W c++Ze::a));have b:1+1+(2*c+2)+(c^2+3*c+1)=(c+1)^2+3*(c+1)+1:=by ring
  rw[b]at h;simpa only[Tj,bJ.oa,bJ.jk,bJ.Nv,a0,Sh,Sj,SV]using h
def ba (n:H):=n^2+5*n+3
include P in lemma M4 (n:H)(a:S):(Z6 M)^[ba n] (Z7 (F .gK) (U (W n) [] [] a Q))=Z7 (F .I) (U (W n) [] [] (V (Sx n)++a) Q):=by
 have h:=a4 (wQ M F P Q n a) (rL M F P Q (W n) n a);have b:2*n+2+(n^2+3*n+1)=ba n:=by unfold ba;ring
 rw[b]at h;exact h
abbrev aC (m:H):FinTM2:=Z8 (ax m id) (Z9 .aD) (Z9 .aO) .gK
def M5 (n:H)(a:S)(b:AW (Z m)):Sa (aC m).af (J G.gK (U (W n) [] [] a b)) (Z7 G.I (U (W n) [] [] (V (Sx n)++a) b)) (ba n):=⟨⟨_,M4 (ax m id) id (fun _ _=>rfl) b n a⟩,Zf⟩
lemma HK (n:H):ch.aB (Sq (Z n))=Sx n:=by apply Tm (by simp[ch.aB]);simp[ch.aB]
def xN (n:H)(a:S)(b:AW (Z m)):Sa (aC m).af (J G.gK (U (W n) [] [] a b)) (Z7 G.I (U (W n) [] [] (V (ch.aB (Sq (Z n)))++a) b)) (ba n):=by rw[HK];exact M5 n a b
end jz
open cS (gm)
namespace nj
open a7 (aQ ay)
open bf (J)
open ck (dB)
open b3 (R)
open bJ (a0)
inductive bb where|left|right|lf|B7|Bv|B0 deriving Z0
instance:Zc bb where
 elems:={.left,.right,.lf,.B7,.Bv,.B0}
 complete x:=by cases x<;>simp
inductive aN where|reverse|bA|fE|sH|left|rH|I deriving Z0
instance:Zc aN where
 elems:={.reverse,.bA,.fE,.sH,.left,.rH,.I}
 complete x:=by cases x<;>simp
abbrev B (m:H):=bb⊕Z m
def bY (m:H)(a:Zb):AG (B m)where
 Bb:=Z9 (if a then .lf else .left)
 Bg:=Z9 .B7
 B0:=Z9 .B0
 sd:=by cases a<;>simp
 ts:=by cases a<;>simp
 td:=by simp
def kz (z:aQ):aN:=if z=Ze then .fE else .bA
def N (m:H):aN->ay (B m) aN| .reverse=>c6 (Z9 .right) (E .bA) fun z=>.push (Z9 .Bv) (fun _=>z) (E .reverse)| .bA=>c6 (Z9 .Bv) (E .left) fun z=>.push (Z9 .right) (fun _=>z) (.push (Z9 .B7) (fun _=>z) (E (kz z)))|.fE=>dB (bY m Zd) .fE .sH| .sH=>dW (bY m Zd) .sH .bA| .left=>dB (bY m Z1) .left .rH| .rH=>dW (bY m Z1) .rH .I|.I=>Zl
def aC (m:H):FinTM2:=Z8 (N m) (Z9 .right) (Z9 .B7) .reverse
def U{m:H}(l r s o v t:S)(a:AW (Z m)):AW (B m)| Z9 .left=>l| Z9 .right=>r| Z9 .lf=>s|Z9 .B7=>o|Z9 .Bv=>v|Z9 .B0=>t|Tg i=>a i
@[simp]private lemma QQ{m}(l r s o v t)(T:AW (Z m)):U l r s o v t T (Z9 .right)=r:=rfl
@[simp]private lemma u1{m}(l r s o v t)(T:AW (Z m))(z:S):Sb (U l r s o v t T) (Z9 .right) z=U l z s o v t T:=by
 funext p;rcases p with p|p;·cases p<;>rfl
 ·rfl
@[simp]private lemma IH{m}(l r s o v t)(T:AW (Z m)):U l r s o v t T (Z9 .B7)=o:=rfl
@[simp]private lemma Di{m}(l r s o v t)(T:AW (Z m))(z:S):Sb (U l r s o v t T) (Z9 .B7) z=U l r s z v t T:=by
 funext p;rcases p with p|p;·cases p<;>rfl
 ·rfl
@[simp]private lemma xm{m}(l r s o v t)(T:AW (Z m)):U l r s o v t T (Z9 .Bv)=v:=rfl
@[simp]private lemma yF{m}(l r s o v t)(T:AW (Z m))(z:S):Sb (U l r s o v t T) (Z9 .Bv) z=U l r s o z t T:=by
 funext p;rcases p with p|p;·cases p<;>rfl
 ·rfl
private abbrev q{m}(b:aN)(l r s o v t:S)(a:AW (Z m)):=Z7 b (U l r s o v t a)
private abbrev Bw:=@jz.a4
lemma NV{m}(z:aQ)(l r s o v:S)(a:AW (Z m)):Z6 (N m) (q .reverse l (z::r) s o v [] a)=q .reverse l r s o (z::v) [] a:=by cases z with|bit b=>cases b<;>simp[q,R,J,O,N,Sd,c6,E]|_=>simp[q,R,J,O,N,Sd,c6,E]
lemma NS{m}(l r s o v:S)(a:AW (Z m)):(Z6 (N m))^[r.Ao+1] (q .reverse l r s o v [] a)=q .bA l [] s o (r.A1++v) [] a:=by induction r generalizing v with|nil=>simp[q,R,J,O,N,Sd,c6,E]|cons z zs ih=>rw[Sl,Se,NV,ih];simp
lemma AI{m}(z:aQ)(l r s o v:S)(a:AW (Z m)):Z6 (N m) (q .bA l r s o (z::v) [] a)=q (kz z) l (z::r) s (z::o) v [] a:=by cases z with|bit b=>cases b<;>simp[q,R,J,O,N,Sd,c6,E]|_=>simp[q,R,J,O,N,Sd,c6,E]
lemma LV{m}(l r s o v t c b:S)(a:AW (Z m)):(bY m Zd).aq (U l r c b v [] a) s o t=U l r s o v t a:=by
 funext p;rcases p with p|p;·cases p<;>rfl
 ·rfl
lemma KZ{m}(l r s o t c b:S)(a:AW (Z m)):(bY m Z1).aq (U c r s b [] [] a) l o t=U l r s o [] t a:=by
 funext p;rcases p with p|p;·cases p<;>rfl
 ·rfl
lemma GC{m}(l r s o v:S)(a:AW (Z m)):(Z6 (N m))^[2*s.Ao+2] (q .fE l r s o v [] a)=q .bA l r s (s++o) v [] a:=by have h:=eI (N m) (bY m Zd) .fE .sH .bA rfl rfl (U l r s o v [] a) s o;simpa only[LV]using h
def gx (k:H)(z:aQ):=if z=Ze then W k++[Ze]else[z]
private def Q (k:H)(z:aQ):=if z=Ze then 2*k+2 else 0
private lemma y3{m}(k:H)(z:aQ)(l r o v:S)(a:AW (Z m)):(Z6 (N m))^[1+Q k z] (q .bA l r (W k) o (z::v) [] a)=q .bA l (z::r) (W k) (gx k z++o) v [] a:=by
  by_cases b:z=Ze;·subst z;rw[show 1+Q k Ze=(2*k+2)+1 by simp[Q];omega,Se,AI];simpa[gx,W,kz,Sh]using GC l (Ze::r) (W k) (Ze::o) v a
  ·simpa[Q,gx,kz,b]using AI z l r (W k) o v a
def mL (k:H)(w:S):=w.Ao+(2*k+2)*w.count .comma+1
lemma HA{m}(k:H)(l v r o:S)(a:AW (Z m)):(Z6 (N m))^[mL k v] (q .bA l r (W k) o v [] a)=q .left l (v.A1++r) (W k) (v.A1.ah (gx k)++o) [] [] a:=by induction v generalizing r o with|nil=>simp[mL,q,R,J,O,N,Sd,c6,E]|cons z zs ih=>
  have b:mL k (z::zs)=(1+Q k z)+mL k zs:=by
   by_cases c:z=Ze;·subst z;simp[mL,Q,Wi];omega
   ·simp[mL,Q,c];omega
  rw[b];simpa only[Ul,TY,List.flatMap_singleton,Sh,SV]using Bw (y3 k z l r o zs a) (ih (z::r) (gx k z++o))
lemma H4 (k x:H):(a0 x).ah (gx k)=a0 (k+x):=by induction x with|zero=>simp[a0,W,gx]|succ x ih=>simp only[a0,W,Nat.add_succ,Sg,TZ,List.flatMap_cons]at ih⊢;simp only[gx,aL,Zz,Zk,SV];exact Zg (aL::·) ih
lemma H5 (k:H)(a:Bq):(V a).ah (gx k)=V (a.M (k+·)):=by induction a with|nil=>rfl|cons x a ih=>simp only[bJ.jk,TY,H4,ih,SG]
def ba (k:H)(b a:Bq):=2*((V b).Ao+(V a).Ao)+(2*k+2)*a.Ao+4
lemma KI{m}(k:H)(c b:Bq)(d:S)(a:AW (Z m)):(Z6 (N m))^[ba k c b] (Z7 .reverse (U (V c) (V b) (W k) d [] [] a))=Z7 .I (U (V c) (V b) (W k) (V (c++b.M (k+·))++d) [] [] a):=by
 let l:=V c;let r:=V b;let o:=(V (b.M (k+·))++d);have h₁:=NS l r (W k) d [] a;rw[Sj]at h₁;have h₂:=HA k l r.A1 [] d a;rw[SN,Sj]at h₂;change (Z6 (N m))^[_] _=q .left l r (W k) ((V b).ah (gx k)++d) [] [] a at h₂;rw[H5]at h₂;have h₃:=eI (N m) (bY m Z1) .left .rH .I rfl rfl (U l r (W k) o [] [] a) l o;simp only[KZ]at h₃;have h:=Bw (Bw h₁ h₂) h₃;have e:r.Ao+1+mL k r.A1+(2*l.Ao+2)=ba k c b:=by simp[mL,ba,l,r];omega
 rw[e]at h;simpa only[bJ.oa,Sh,l,r,o]using h
lemma HL{n k:H}(c:k<=n)(b:a3 k)(a:a3 (n-k)):aB (gm c b a)=aB b++(aB a).M (k+·):=by
  unfold aB;apply Tm (by simp;omega);intro i hi hj;have d:i<n:=by simpa using hi
  by_cases h:i<k;·rw[List.getElem_append_left (by simpa using h)];simpa only[UH]using cS.BL c b a ⟨i,d⟩ h
  ·rw[List.getElem_append_right (by simp;omega)];simpa only[TI,Vg,UH]using cS.BM c b a ⟨i,d⟩ (Uq h)
lemma Hx{n k:H}(f:k<=n)(b:a3 k)(a:a3 (n-k)):ba k (aB b) (aB a)<=2*n^2+2*n+4:=by
 have d:=b0.eC b;have e:=b0.eC a;have g:(aB a).Ao=n-k:=by simp[aB]
 unfold ba;rw[g];have c:k+(n-k)=n:=by omega
 nlinarith only[d,e,Zg (·^2) c,c,f,TX (k*(n-k))]
def Nc{m n k:H}(e:k<=n)(b:a3 k)(a:a3 (n-k))(d:S)(c:AW (Z m)):Sa (aC m).af (J .reverse (U (V (aB b)) (V (aB a)) (W k) d [] [] c)) (Z7 .I (U (V (aB b)) (V (aB a)) (W k) (V (aB (gm e b a))++d) [] [] c)) (2*n^2+2*n+4):=by refine⟨⟨_,?_⟩,Hx e b a⟩;rw[HL];exact KI k (aB b) (aB a) d c
def Fh{m n k:H}{K L:Type}[Z0 K](e:B m≃K)(M:L->ay K L)(d:aN->L)(h:∀s,s≠.I->M (d s)=bW.bd e d (N m s))(g:k<=n)(b:a3 k)(a:a3 (n-k))(f:S)(c:AW (Z m)):Sa (O M) (J (d .reverse) (U (V (aB b)) (V (aB a)) (W k) f [] [] c∘e.symm)) (Z7 (d .I) (U (V (aB b)) (V (aB a)) (W k) (V (aB (gm g b a))++f) [] [] c∘e.symm)) (2*n^2+2*n+4):=bW.eY e d (N m) M .I rfl h _ _ rfl (Nc g b a f c)
end nj
namespace ka
open a7 (aQ ay)
open bf (J)
abbrev B:=Z 15
abbrev ly:=f9.G
abbrev vP:=nj.aN
inductive G where|left (pc:ly)|right (pc:ly)|rO (pc:vP)|I deriving Z0,Zc
def uu:f9.B 6≃B where
 toFun|Z9 .aw=>0|Z9 .aF=>1|Z9 .aO=>2| Z9 .m5=>3| Z9 .kx=>4| Z9 .aD=>5|Z9 .ao=>6|Z9 .B0=>7| Z9 .iS=>8| Tg i=>![9,10,11,12,13,14] i
 invFun:=![Z9 .aw,Z9 .aF,Z9 .aO,Z9 .m5,Z9 .kx,Z9 .aD,Z9 .ao,Z9 .B0,Z9 .iS,Tg 0,Tg 1,Tg 2,Tg 3,Tg 4,Tg 5]
 left_inv:=by decide
 right_inv:=by decide
def uS:f9.B 6≃B where
 toFun|Z9 .aw=>0|Z9 .aF=>1|Z9 .aO=>9| Z9 .m5=>10| Z9 .kx=>11| Z9 .aD=>5|Z9 .ao=>6|Z9 .B0=>7| Z9 .iS=>8| Tg i=>![2,3,4,12,13,14] i
 invFun:=![Z9 .aw,Z9 .aF,Tg 0,Tg 1,Tg 2,Z9 .aD,Z9 .ao,Z9 .B0,Z9 .iS,Z9 .aO,Z9 .m5,Z9 .kx,Tg 3,Tg 4,Tg 5]
 left_inv:=by decide
 right_inv:=by decide
def um:nj.B 9≃B where
 toFun|Z9 .left=>2|Z9 .right=>9|Z9 .lf=>3| Z9 .B7=>12| Z9 .Bv=>13|Z9 .B0=>14| Tg i=>![0,1,4,5,6,7,8,10,11] i
 invFun:=![Tg 0,Tg 1,Z9 .left,Z9 .lf,Tg 2,Tg 3,Tg 4,Tg 5,Tg 6,Z9 .right,Tg 7,Tg 8,Z9 .B7,Z9 .Bv,Z9 .B0]
 left_inv:=by decide
 right_inv:=by decide
def rI (a:G->L):ly->L|.Dn=>a (.right .aA)|l=>a (.left l)
def su (a:G->L):ly->L|.Dn=>a (.rO .reverse)|l=>a (.right l)
def rE (a:G->L):vP->L|.I=>a .I|l=>a (.rO l)
def ax (a:G->L):G->ay B L|.left l=>bW.bd uu (rI a) (f9.N 6 l)|.right l=>bW.bd uS (su a) (f9.N 6 l)|.rO l=>bW.bd um (rE a) (nj.N 9 l)|.I=>Zl
def U (d:S)(f e rw g:H)(b a c:S):AW B:=![d,[],b,W f,W e,[],[],[],[],a,W rw,W g,c,[],[]]
def BP (rw c:H)(a b:S):AW (Z 6):=![a,W rw,W c,b,[],[]]
def CL (d c:H)(a b:S):AW (Z 6):=![a,W d,W c,b,[],[]]
def BK (a:S)(c rw b:H):AW (Z 9):=![a,[],W c,[],[],[],[],W rw,W b]
lemma KY (d:S)(f e rw g:H)(b a c:S):f9.U ⟨d,f,e,BP rw g a c⟩ {aO:=b}∘uu.symm=U d f e rw g b a c:=by funext j;fin_cases j<;>rfl
lemma NX (d:S)(f e rw g:H)(b a c:S):f9.U ⟨d,rw,g,CL f e b c⟩ {aO:=a}∘uS.symm=U d f e rw g b a c:=by funext j;fin_cases j<;>rfl
lemma KH (d:S)(f e rw g:H)(b a c:S):nj.U b a (W f) c [] [] (BK d e rw g)∘um.symm=U d f e rw g b a c:=by funext j;fin_cases j<;>rfl
private def bj{X:Type*}{f:X->Zi X}{x y z:X}{a b:H}(h:Sa f x (Y y) a)(g:Sa f y (Y z) b):Sa f x (Y z) (a+b):=by simpa only[Sk b a]using Sp f a b x y (Y z) h g
variable{L:Type}(M:L->ay B L)(F:G->L)(P:∀l,l≠.I->M (F l)=ax F l)
include P in def O6{n k a:H}(i:k<=n)(e:bP.c2)(c:a3 k)(b:a3 (n-k))(o:bP.dh? a k e=Y c)(p:bP.dh? (a+k) (n-k) e=Y b)(d:S):Sa (O M) (J (F (.left .aA)) (U (b0.cC e) k a (n-k) (a+k) [] [] d)) (Z7 (F .I) (U (b0.cC e) k a (n-k) (a+k) (V (aB c)) (V (aB b)) (V (aB (gm i c b))++d))) (16*(b0.cC e).Ao+2*n^2+2*n+12):=by
 have s (l:ly)(h:l≠.Dn):M (rI F l)=bW.bd uu (rI F) (f9.N 6 l):=by cases l<;>first|contradiction|exact P _ (by simp)
 have q (l:ly)(h:l≠.Dn):M (su F l)=bW.bd uS (su F) (f9.N 6 l):=by cases l<;>first|contradiction|exact P _ (by simp)
 have r (l:vP)(h:l≠.I):M (rE F l)=bW.bd um (rE F) (nj.N 9 l):=by cases l<;>first|contradiction|exact P _ (by simp)
 have j:=f9.z1 uu M (rI F) s e c o (BP (n-k) (a+k) [] d) [];have g:=f9.z1 uS M (su F) q e b p (CL k a (V (aB c)) d) [];have m:=nj.Fh um M (rE F) r i c b d (BK (b0.cC e) a (n-k) (a+k));simp only[f9.pX,Sj,KY,rI]at j;simp only[f9.pX,Sj,NX,su]at g;simp only[KH,rE]at m;have f:=bj (bj j g) m;convert f using 1;omega
def Lo{n k a:H}(h:k<=n)(d:bP.c2)(c:a3 k)(b:a3 (n-k))(f:bP.dh? a k d=Y c)(g:bP.dh? (a+k) (n-k) d=Y b)(e:S):=O6 (ax id) id (fun _ _=>rfl) h d c b f g e
lemma EZ{n:H}(A:cS.bx n)(c:bP.e3 n)(a:H)(b:a<=n+1):(b0.cC (bP.dk A c a b)).Ao<=(n+2)^4:=by
 have e:bP.k3 (bP.dk A c a b)<=(n+1)^2:=by rw[bP.AN];calc _<=∑_i∈Tu a,(n+1):=by apply SQ;intro i hi;exact Nat.sub_le _ _
   _=a*(n+1):=by simp
   _<=(n+1)*(n+1):=So _ b
   _=_:=by ring
 have e':bP.k3 (bP.dk A c a b)<=(n+2)^2:=by nlinarith
 calc _<=bP.k3 (bP.dk A c a b)*(n+2)^2:=b0.Dv n _ (b0.zX A c a b)
  _<=(n+2)^2*(n+2)^2:=So _ e'
  _=_:=by ring
def Fj{an L:Type}[Z0 an](M:L->ay (B⊕an) L)(f:G->L)(p:∀l,l≠.I->M (f l)=dV.dd f (ax id l)){n k a:H}(i:k<=n)(g:bP.c2)(d:a3 k)(c:a3 (n-k))(j:bP.dh? a k g=Y d)(m:bP.dh? (a+k) (n-k) g=Y c)(e:S)(h:AW an):let b:=fun l r o=>dV.aq (U (b0.cC g) k a (n-k) (a+k) l r o) h
  Sa (O M) (J (f (.left .aA)) (b [] [] e)) (Z7 (f .I) (b (V (aB d)) (V (aB c)) (V (aB (gm i d c))++e))) (16*(b0.cC g).Ao+2*n^2+2*n+12):=dV.j5 f h (ax id) M .I rfl p _ _ rfl (Lo i g d c j m e)
end ka
open eb (ju)
namespace ew
open a7 (ay aQ)
open bf (J)
open dV (aq)
open a9 (bR)
open e5 (bj)
open ea (cost)
abbrev B:=Z 15⊕Z 6
abbrev oD:=ka.G
abbrev oB:=dF.G
abbrev qi:=eb.aN
inductive G where|split (s:oD)|bq (s:oB)|cE (s:qi)|hU|iU|kj|kk|I deriving Z0,Zc
def oj:oD->G|.I=>.hU|s=>.split s
def j3:oB->G|.I=>.cE .compare|s=>.bq s
def mR:qi->G|.I=>.kj|s=>.cE s
def Oo:eJ.B 0->B| Z9 .cD=>Z9 1| Z9 .bm=>Tg 0| Z9 .cV=>Z9 5|Z9 .aO=>Z9 6| Z9 .aD=>Tg 1| Z9 .Br=>Z9 7|Z9 .cz=>Z9 8|Z9 .kG=>Z9 13| Tg i=>![Z9 12,Z9 14,Tg 5,Tg 4] i
def iI:eJ.B 0↪B:=⟨Oo,by decide⟩
def jR:eb.bU B:=⟨![Z9 12,Tg 4,Tg 2,Tg 3,Z9 1],by decide⟩
def N:G->ay B G|.split s=>dd oj (ka.ax id s)|.bq s=>cm.bd iI j3 (dF.N 0 s)|.cE s=>eb.ax jR mR s| .hU=>bR (Z9 2) .hU .iU|.iU=>bR (Z9 9) .iU (.bq .ao)| .kj=>bR (Z9 12) .kj .kk| .kk=>bR (Tg 4) .kk .I|.I=>Zl
def aC:FinTM2:=Z8 N (Z9 0) (Tg 2) (.split (.left .aA))
structure cb where
 aw:S
 bm:S
 aD:H
 ao:H
 split:H
def load{m:H}(A:bx m)(b:bP.c2)(a k:H):cb:=⟨b0.cC b,bX.aS A,m,a,k⟩
structure cn where
 left:S:=[]
 right:S:=[]
 b2:S:=[]
 jc:H:=0
 nS:S:=[]
 rF:H:=0
def U (d:cb)(s:cn):AW B:=aq (ka.U d.aw d.split d.ao (d.aD-d.split) (d.ao+d.split) s.left s.right s.b2) ![d.bm,W d.aD,s.nS,W s.rF,W s.jc,[]]
def aE{m:H}(r:a3 m):=V (aB r)
def ed{m:H}(A:bx m)(a:a3 m):cn:={nS:=aE a,rF:=cost A a}
def AV{m k:H}(b:k<=m)(A:bx m)(a:a3 m)(l:a3 k)(r:a3 (m-k)):cn:={ed A a with left:=aE l,right:=aE r,b2:=aE (gm b l r)}
def bH (m a:H):=16*a+dF.dH m+13*m^2+2*m+24
def H7{m k a:H}(A:bx m)(f:k<=m)(c:bP.c2)(b:a3 m)(l:a3 k)(r:a3 (m-k))(g:bP.dh? a k c=Y l)(i:bP.dh? (a+k) (m-k) c=Y r):let d:=load A c a k
  Sa aC.af (J (G.split (.left .aA)) (U d (ed A b))) (Z7 G.hU (U d (AV f A b l r))) (16*(b0.cC c).Ao+2*m^2+2*m+12):=by
 have j (s:oD)(h:s≠.I):N (oj s)=dd oj (ka.ax id s):=by cases s<;>first|rfl|contradiction
 let e:AW (Z 6):=![bX.aS A,W m,aE b,W (cost A b),[],[]];have h:=ka.Fj N oj j f c l r g i [] e;simp only[Sj]at h;exact h
lemma C2{m:H}(A:bx m)(b:bP.c2)(a k:H)(s:cn)(c:a3 m)(d:s.b2=aE c)(i:eJ.B 0):U (load A b a k) s (iI i)=dF.U A c [] (fun _:Z 4=>[]) 0 0 s.jc i:=by cases i with|inl slot=>cases slot<;>rfl|inr j=>fin_cases j<;>first|rfl|exact d
lemma Db (d:cb)(s:cn)(v:H):Sb (U d s) (Tg 4) (W v)=U d {s with jc:=v}:=by funext j;cases j with|inl q=>rfl|inr q=>fin_cases q<;>rfl
private def pU{m:H}(A:bx m)(b:bP.c2)(a k:H)(s:cn)(c:a3 m)(f:s.b2=aE c)(l:s.jc=0):let d:=load A b a k
  Sa aC.af (J (G.bq .ao) (U d s)) (Z7 (G.cE .compare) (U d {s with jc:=cost A c})) (dF.dH m):=by
  have g (j:oB)(h:j≠.I):N (j3 j)=cm.bd iI j3 (dF.N 0 j):=by cases j<;>first|rfl|contradiction
  let d:=load A b a k;have e:=dF.wT (m:=0) A c [] (fun _:Z 4=>[]) 0;simp only[Si]at e;apply cm.BR iI j3 (dF.N 0) N .ao .I rfl g Z1 Z1 _ _ _ _ ?_ ?_ ?_ e;·intro i;simpa only[l]using C2 A b a k s c f i
  ·intro i;exact C2 A b a k {s with jc:=cost A c} c f i
  ·intro j hj;rw[<-Db];exact Ss ((hj (Tg 3)).symm) _ _
private def dT{m:H}(A:bx m)(s:cn)(a c:a3 m):cn:={s with nS:=aE (ju (cost A) a c),rF:=cost A (ju (cost A) a c)}
lemma Ku (d:cb)(s:cn):eb.ic jR (U d s)=U d {s with nS:=s.b2,rF:=s.jc}:=by funext j;cases j with|inl q=>rfl|inr q=>fin_cases q<;>rfl
def KL{m:H}(A:bx m)(d:cb)(s:cn)(a c:a3 m)(e:s.b2=aE c)(f:s.jc=cost A c)(g:s.nS=aE a)(k:s.rF=cost A a):Sa aC.af (J (G.cE .compare) (U d s)) (Z7 G.kj (U d (dT A s a c))) (8*m^2+8):=by
  have i:eb.cI N jR mR:=by intro j h;cases j<;>first|rfl|contradiction
  have h:=eb.Fg N jR mR i (U d s) (cost A c) (cost A a) (Zg W f) (Zg W k) rfl c a e g (by rw[Zy];exact bV.lL A c) (by rw[Zy];exact bV.lL A a);have l:eb.AU jR (U d s) (cost A c) (cost A a)=U d (dT A s a c):=by
    by_cases b:cost A c<cost A a;·simp only[eb.AU,dT,ju,ZJ b,Ku,e,f]
    ·simp only[eb.AU,dT,ju,Zt b];cases s;simp_all only
  rw[l]at h;exact h
def tE (d:cb)(u v:cn)(j:B)(b a8:G)(w:S)(c:N b=bR j b a8)(e:U d u j=w)(a:Sb (U d u) j []=U d v):Sa aC.af (J b (U d u)) (Z7 a8 (U d v)) (w.Ao+1):=by have h:=a9.da N j b a8 c (U d u);rw[e,a]at h;exact⟨⟨_,h⟩,Zf⟩
lemma HT (d:cb)(s:cn):Sb (U d s) (Z9 2) []=U d {s with left:=[]}:=by unfold U;rw[dV.lO];congr 1;change Sb (_:AW (Z 15)) ((0:Z 13).aa.aa) []=_;simp only[ka.U,Ua,<-TT,Tk]
lemma HU (d:cb)(s:cn):Sb (U d s) (Z9 9) []=U d {s with right:=[]}:=by unfold U;rw[dV.lO];congr 1;change Sb (_:AW (Z 15)) ((0:Z 6).aa.aa.aa.aa.aa.aa.aa.aa.aa) []=_;simp only[ka.U,Ua,<-TT,Tk]
lemma HS (d:cb)(s:cn):Sb (U d s) (Z9 12) []=U d {s with b2:=[]}:=by unfold U;rw[dV.lO];congr 1;change Sb (_:AW (Z 15)) ((0:Z 3).aa.aa.aa.aa.aa.aa.aa.aa.aa.aa.aa.aa) []=_;simp only[ka.U,Ua,<-TT,Tk]
def Hq (d:cb)(s:cn):Sa aC.af (J G.hU (U d s)) (Z7 (G.bq .ao) (U d {s with left:=[],right:=[]})) (s.left.Ao+s.right.Ao+2):=by let a:cn:={s with left:=[]};have l:=tE d s a (Z9 2) .hU .iU s.left rfl rfl (HT d s);have r:=tE d a {a with right:=[]} (Z9 9) .iU (.bq .ao) s.right rfl rfl (HU d a);exact b9 (bj l r) (by omega)
def i1 (d:cb)(s:cn):Sa aC.af (J G.kj (U d s)) (Z7 G.I (U d {s with b2:=[],jc:=0})) (s.b2.Ao+s.jc+2):=by let a:cn:={s with b2:=[]};have l:=tE d s a (Z9 12) .kj .kk s.b2 rfl rfl (HS d s);have r:=tE d a {a with jc:=0} (Tg 4) .kk .I (W s.jc) rfl rfl (Db d a 0);exact b9 (bj l r) (by simp only[W,Sn];omega)
def l6 (m:H):=dF.dH m+10*m^2+10
def C4{m:H}(A:bx m)(f:bP.c2)(a k:H)(b c:a3 m):let d:=load A f a k
  Sa aC.af (J (G.bq .ao) (U d {ed A b with b2:=aE c})) (Z7 G.I (U d (ed A (ju (cost A) b c)))) (l6 m):=by
 let d:=load A f a k;let s:cn:={ed A b with b2:=aE c};let t:cn:={s with jc:=cost A c};let v:=dT A t b c;have g:=pU A f a k s c rfl rfl;have h:=KL A d t b c rfl rfl rfl rfl;have e:=i1 d v;have j:(aE c).Ao<=m^2:=b0.eC c;have i:cost A c<=m^2:=by rw[Zy];exact bV.lL A c
 apply b9 (bj (bj g h) e);change _+((aE c).Ao+cost A c+2)<=l6 m;unfold l6;omega
lemma FI{m k:H}(a:k<=m)(l:a3 k)(r:a3 (m-k)):(aE l).Ao+(aE r).Ao<=m^2:=by apply (SJ (b0.eC l) (b0.eC r)).trans;have b:=UC a;nlinarith[TX (k*(m-k))]
def wA{m k a:H}(A:bx m)(h:k<=m)(e:bP.c2)(b:a3 m)(l:a3 k)(r:a3 (m-k))(i:bP.dh? a k e=Y l)(j:bP.dh? (a+k) (m-k) e=Y r):let d:=load A e a k
  let c:=gm h l r
  Sa aC.af (J (G.split (.left .aA)) (U d (ed A b))) (Z7 G.I (U d (ed A (ju (cost A) b c)))) (bH m (b0.cC e).Ao):=by let d:=load A e a k;let c:=gm h l r;let s:=AV h A b l r;have f:=H7 A h e b l r i j;have g:=Hq d s;have n:=C4 A e a k b c;apply b9 (bj (bj f g) n);change _+((aE l).Ao+(aE r).Ao+2)+l6 m<=_;have o:=FI h l r;unfold bH l6;omega
def r6{m k a:H}(A:bx m)(c:k<=m)(b:bP.c2)(i:a3 m)(e:Za (a3 m))(l:a3 k)(r:a3 (m-k))(g:bP.dh? a k b=Y l)(h:bP.dh? (a+k) (m-k) b=Y r):let d:=load A b a k
  let f:=iN.cP (cost A) i
  Sa aC.af (J (G.split (.left .aA)) (U d (ed A (f e)))) (Z7 G.I (U d (ed A (f (e++[gm c l r]))))) (bH m (b0.cC b).Ao):=by dsimp only;rw[eb.zS];exact wA A c b _ l r g h
def qJ{m:H}(b:cS.f6 m)(i:Z m):a3 m:=if hp:0< i.1 then let a:=b i.1 hp i.2
  gm i.2.le a.1 a.2 else Sq _
def jE{m:H}(b:cS.f6 m)(a:H):=((Sr m).M (qJ b)).take a
lemma Iw{m:H}(A:bx m)(b:a3 m)(a:cS.f6 m):iN.cP (cost A) b (jE a m)=cS.gw A b a:=by unfold jE;rw[List.take_of_length_le (by simp)];rfl
lemma MR{m k:H}(b:cS.f6 m)(c:0<k)(a:k< m):jE b (k+1)=jE b k++[gm a.le (b k c a).1 (b k c a).2]:=by
 unfold jE;have h:k<((Sr m).M (qJ b)).Ao:=by simpa using a
 have d:(Sr m)[k]'(by simpa using a)=⟨k,a⟩:=by apply Ty;simp only[UJ,Wg]
 rw[<-Uw h,Vg,d];simp[qJ,c]
def Fy{m k a:H}(A:bx m)(f:0<k)(e:k< m)(c:bP.c2)(g:a3 m)(b:cS.f6 m)(i:bP.dh? a k c=Y (b k f e).1)(j:bP.dh? (a+k) (m-k) c=Y (b k f e).2):let h:=iN.cP (cost A) g
  let d:=load A c a k
  Sa aC.af (J (G.split (.left .aA)) (U d (ed A (h (jE b k))))) (Z7 G.I (U d (ed A (h (jE b (k+1)))))) (bH m (b0.cC c).Ao):=by dsimp only;rw[MR b f e];exact r6 A e.le c g (jE b k) _ _ i j
end ew
open ew (ed)
namespace lz
open a7 (ay aQ)
open bf (J)
open ew (B U load aE l6)
open ea (cost)
abbrev zg:=jz.G
abbrev oB:=ew.G
inductive G where|range (s:zg)|bq (s:oB)|I deriving Z0,Zc
def Cy:jz.B 0↪B:=⟨fun s=>match s with|Z9 .aD=>Tg 1|Z9 .c8=>Z9 1| Z9 .B0=>Z9 5|Z9 .aO=>Z9 12|Tg i=>Ta i,by decide⟩
def Cx:zg->G|.I=>.bq (.bq .ao)|s=>.range s
def j3:oB->G|.I=>.I|s=>.bq s
def N:G->ay B G|.range s=>cm.bd Cy Cx (jz.ax 0 id s)| .bq s=>bW.bd (Sq B) j3 (ew.N s)|.I=>Zl
abbrev aC:FinTM2:=Z8 N (Tg 1) (Tg 2) (.range .gK)
def bH (m:H):=jz.ba m+l6 m
lemma MW (d:ew.cb)(s:ew.cn)(w:S):Sb (U d s) (Z9 12) w=U d {s with b2:=w}:=by unfold U;rw[dV.lO];congr 1;change Sb (_:AW (Z 15)) ((0:Z 3).aa.aa.aa.aa.aa.aa.aa.aa.aa.aa.aa.aa) w=_;simp only[ka.U,Ua,<-TT,Tk]
private def xk{m:H}(A:bx m)(f:bP.c2)(a k:H)(e:a3 m):let d:=load A f a k
  Sa aC.af (J (G.range .gK) (U d (ed A e))) (Z7 (G.bq (.bq .ao)) (U d {ed A e with b2:=aE (Sq (Z m))})) (jz.ba m):=by
  let d:=load A f a k;let b:=U d (ed A e);let c:=U d {ed A e with b2:=aE (Sq (Z m))};apply cm.BR Cy Cx (jz.ax 0 id) N .gK .I rfl (by intro l h;cases l<;>first|contradiction|rfl) Z1 Z1 (jz.U (W m) [] [] [] Ta) (jz.U (W m) [] [] (aE (Sq (Z m))) Ta) b c
  · intro i;rcases i with s|i;·cases s<;>rfl
    ·exact Ta i
  · intro i;rcases i with s|i;·cases s<;>rfl
    ·exact Ta i
  ·intro q h;have g:q≠Z9 (12:Z 15):=fun eq=>h (Z9 .aO) eq.symm;change U d {ed A e with b2:=aE (Sq (Z m))} q=U d (ed A e) q;rw[<-MW];exact Ss g _ _
  ·have h:=jz.xN m [] Ta;simp only[Sj]at h;exact h
def xN{m:H}(A:bx m)(c:bP.c2)(a k:H)(b:a3 m):let d:=load A c a k
  Sa aC.af (J (G.range .gK) (U d (ed A b))) (Z7 G.I (U d (ed A (ju (cost A) b (Sq (Z m)))))) (bH m):=by let d:=load A c a k;have h:=bW.eY (Sq B) j3 ew.N N .I rfl (by intro l hl;cases l<;>first|contradiction|rfl) _ _ rfl (ew.C4 A c a k b (Sq (Z m)));exact e5.bj (xk A c a k b) h
end lz
namespace kN
open a7 (ay aQ)
open bf (J)
open dV (aq)
open a9 (bR)
open cS (f6)
open ew (B aE jE)
open ea (cost)
open iN (cP)
open e5 (bj)
open b3 (R)
abbrev ze:=lz.G
abbrev oD:=ew.G
inductive G where|ao|aD|vw|sK|g9|pA (s:ze)|cO|split (s:oD)|hU|iU|I deriving Z0,Zc
def bY (a:Zb):AG B:=if a then⟨Tg 1,Z9 10,Z9 1,by decide,by decide,by decide⟩else⟨Z9 4,Z9 11,Z9 1,by decide,by decide,by decide⟩
def Bz:ze->G|.I=>.cO|s=>.pA s
def oj:oD->G|.I=>.cO|s=>.split s
def N:G->ay B G| .ao=>.peek (Tg 1) Z5 (.branch id (E .aD) (E .I))| .aD=>cJ (bY Zd) .aD .vw|.vw=>bB (Z9 1) (Tg 1) .vw .sK| .sK=>cJ (bY Z1) .sK .g9|.g9=>bB (Z9 1) (Z9 4) .g9 (.pA (.range .gK))| .pA s=>bW.bd (Sq B) Bz (lz.N s)| .cO=>.pop (Z9 10) (fun b _=>b) (.push (Z9 3) Z4 (.push (Z9 11) Z4 (.peek (Z9 10) Z5 (Zr id (E (.split (.split (.left .aA)))) (E .hU)))))| .split s=>bW.bd (Sq B) oj (ew.N s)| .hU=>bR (Z9 3) .hU .iU|.iU=>bR (Z9 11) .iU .I|.I=>Zl
def aC:FinTM2:=Z8 N (Tg 1) (Tg 2) .ao
structure hC where
 aw:S
 bm:S
 aD:H
 ao:H
 nS:S
 bo:H
def k0{m:H}(A:bx m)(b:bP.c2)(a:H)(r:a3 m):hC:=⟨b0.cC b,bX.aS A,m,a,aE r,cost A r⟩
def Dm (d:hC)(u v w:S):AW B:=aq ![d.aw,[],[],u,W d.ao,[],[],[],[],[],v,w,[],[],[]] ![d.bm,W d.aD,d.nS,W d.bo,[],[]]
def dm (d:hC)(k r t:H):=Dm d (W k) (W r) (W t)
def lI{m:H}(A:bx m)(b:bP.c2)(a:H)(r:a3 m):=dm (k0 A b a r) 0 0 0
abbrev Bt (s:G)(b:AW B)(t:G)(c:AW B)(a:H):=Sa aC.af (J s b) (Z7 t c) a
lemma BQ (d:hC)(u v w:S):Dm d u v w (Z9 3)=u:=rfl
lemma ND (d:hC)(u v w:S):Dm d u v w (Z9 10)=v:=rfl
lemma CM (d:hC)(u v w:S):Dm d u v w (Z9 11)=w:=rfl
lemma Qm (d:hC)(u v w:S):Dm d u v w (Tg 1)=W d.aD:=rfl
lemma Dh (d:hC)(u v w z:S):Sb (Dm d u v w) (Z9 3) z=Dm d z v w:=by unfold Dm;rw[dV.lO];congr 1;change Sb (_:AW (Z 15)) ((0:Z 12).aa.aa.aa) z=_;simp only[Ua,<-TT,Tk]
lemma Dj (d:hC)(u v w z:S):Sb (Dm d u v w) (Z9 10) z=Dm d u z w:=by unfold Dm;rw[dV.lO];congr 1;change Sb (_:AW (Z 15)) ((0:Z 5).aa.aa.aa.aa.aa.aa.aa.aa.aa.aa) z=_;simp only[Ua,<-TT,Tk]
private lemma u1 (d:hC)(u v w z:S):Sb (Dm d u v w) (Z9 11) z=Dm d u v z:=by unfold Dm;rw[dV.lO];congr 1;change Sb (_:AW (Z 15)) ((0:Z 4).aa.aa.aa.aa.aa.aa.aa.aa.aa.aa.aa) z=_;simp only[Ua,<-TT,Tk]
def Ag (p:AG B)(a c a8:G)(d:N a=cJ p a c)(i:N c=bB p.B0 p.Bb c a8)(b:AW B)(n:H)(o:b p.Bb=W n)(q:b p.Bg=[])(k:b p.B0=[]):Bt a b a8 (Sb b p.Bg (W n)) (2*n+2):=by
 have f:p.aq b (W n) [] []=b:=by
  funext j;by_cases l:j=p.Bb;·subst j;simp[o]
  by_cases g:j=p.Bg;·subst j;simp[q]
  by_cases m:j=p.B0;·subst j;simp[k]
  exact bf.lN p b _ _ _ l g m
 have e:p.aq b (W n) (W n) []=Sb b p.Bg (W n):=by
  conv_rhs=>rw[<-f]
  simp
 have h:=bf.hY N p a c a8 d i b n;rw[f,e]at h;exact⟨⟨_,h⟩,Zf⟩
def Gu (d:hC):Bt .aD (dm d 0 0 0) (.pA (.range .gK)) (dm d 0 d.aD d.ao) ((2*d.aD+2)+(2*d.ao+2)):=by have w:=Ag (bY Zd) .aD .vw .sK rfl rfl (dm d 0 0 0) d.aD rfl rfl rfl;have a:=Ag (bY Z1) .sK .g9 (.pA (.range .gK)) rfl rfl (dm d 0 d.aD 0) d.ao rfl rfl rfl;change Bt _ _ _ (Sb (Dm d _ _ _) (Z9 10) _) _ at w;change Bt _ _ _ (Sb (Dm d _ _ _) (Z9 11) _) _ at a;rw[Dj]at w;rw[u1]at a;exact bj w a
def AY (d:hC):Bt .ao (dm d 0 0 0) (if d.aD=0 then .I else .aD) (dm d 0 0 0) 1:=by refine⟨⟨1,?_⟩,Zf⟩;change O N (J G.ao (Dm d [] [] []))=_;cases h:d.aD<;>simp[J,O,N,Sd,E,Qm,h,W,Sg]<;>rfl
lemma D8 (d:hC)(u v w:S):O N (J G.cO (Dm d u (aL::v) w))=Z7 (if v.isEmpty then G.hU else .split (.split (.left .aA))) (Dm d (aL::u) v (aL::w)):=by cases v<;>simp[J,O,N,Sd,E,ND,BQ,CM,Dj,Dh,u1]
def zJ (d:hC)(k r t:H):Bt .cO (dm d k (r+1) t) (if r=0 then G.hU else .split (.split (.left .aA))) (dm d (k+1) r (t+1)) 1:=by refine⟨⟨1,?_⟩,Zf⟩;change O N (J G.cO (dm d k (r+1) t))=_;have h:=D8 d (W k) (W r) (W t);cases r<;>simp only[dm,W,Sg,Uu,List.isEmpty_nil,List.isEmpty_cons,Zp,Zk,Ur,Zz]at h⊢<;>exact h
def F0 (d:hC)(k t:H):Bt .hU (dm d k 0 t) .I (dm d 0 0 0) (k+t+2):=by have l:=a9.da N (Z9 3) .hU .iU rfl (dm d k 0 t);have r:=a9.da N (Z9 11) .iU .I rfl (dm d 0 0 t);simp only[dm,BQ,CM,Dh,u1,W,Sn]at l r;have h₁:Bt .hU (dm d k 0 t) .iU (dm d 0 0 t) (k+1):=⟨⟨_,l⟩,Zf⟩;have h₂:Bt .iU (dm d 0 0 t) .I (dm d 0 0 0) (t+1):=⟨⟨_,r⟩,Zf⟩;exact b9 (bj h₁ h₂) (by omega)
abbrev sU{m:H}(b:bP.c2)(a:H)(c:f6 m):=∀(k:H)(hp:0<k)(hk:k< m),bP.dh? a k b=Y (c k hp hk).1∧bP.dh? (a+k) (m-k) b=Y (c k hp hk).2
def m3{m:H}(A:bx m)(c:a3 m)(b:f6 m)(a:H):=cP (cost A) c (jE b a)
lemma Il{m:H}(h:0< m)(a:f6 m):jE a 1=[Sq (Z m)]:=by
 unfold jE;have c:0<((Sr m).M (ew.qJ a)).Ao:=by simpa using h
 have b:(Sr m)[0]'(by simpa using h)=⟨0,h⟩:=by apply Ty;simp only[UJ,Wg]
 rw[<-Uw c,Vg,b];simp[ew.qJ]
lemma Ex{m:H}(h:0< m)(A:bx m)(a:a3 m)(b:f6 m):m3 A a b 1=ju (cost A) a (Sq (Z m)):=by unfold m3;rw[Il h];have c:=eb.zS (cost A) a (Sq (Z m)) [];simpa[iN.cP]using c
def Kh{m:H}(h:0< m)(A:bx m)(b:bP.c2)(a:H)(c:a3 m)(d:f6 m):Bt (.pA (.range .gK)) (dm (k0 A b a c) 0 m a) .cO (dm (k0 A b a (m3 A c d 1)) 0 m a) (lz.bH m):=by rw[Ex h];exact bW.eY (Sq B) Bz lz.N N .I rfl (by intro j hj;cases j<;>first|contradiction|rfl) _ _ rfl (lz.xN A b a 0 c)
def O4{m k:H}(e:0<k)(d:k< m)(A:bx m)(b:bP.c2)(a:H)(f:a3 m)(c:f6 m)(g:sU b a c):Bt (.split (.split (.left .aA))) (dm (k0 A b a (m3 A f c k)) k (m-k) (a+k)) .cO (dm (k0 A b a (m3 A f c (k+1))) k (m-k) (a+k)) (ew.bH m (b0.cC b).Ao):=bW.eY (Sq B) oj ew.N N .I rfl (by intro j hj;cases j<;>first|contradiction|rfl) _ _ rfl (ew.Fy A e d b f c (g k e d).1 (g k e d).2)
def lU (m a b c:H):=c*(1+ew.bH m b)+(2*m+a+2)
def bH (m a b:H):=1+((2*m+2)+(2*a+2))+lz.bH m+lU m a b m
def Lh{m:H}(A:bx m)(h:bP.c2)(a:H)(g:a3 m)(f:f6 m)(s:sU h a f)(e k:H)(v:k+(e+1)=m):let b:=fun i=>k0 A h a (m3 A g f i)
  let d:=(b0.cC h).Ao
  Bt .cO (dm (b (k+1)) k (e+1) (a+k)) .I (lI A h a (cS.gw A g f)) (lU m a d (e+1)):=by dsimp only;induction e generalizing k with|zero=>
  have o:k+1=m:=by omega
  have q:m3 A g f (k+1)=cS.gw A g f:=by rw[o];exact ew.Iw A g f
  rw[q];let b:=k0 A h a (cS.gw A g f);have c:=zJ b k 0 (a+k);simp only[Zp]at c;have j:=F0 b (k+1) ((a+k)+1);exact b9 (bj c j) (by unfold lU;omega)| succ r ih=>
  let b:=fun i=>k0 A h a (m3 A g f i);let d:=(b0.cC h).Ao;let ah:=ew.bH m d;have t:k+1< m:=by omega
  have u:m-(k+1)=r+1:=by omega
  have p:(a+k)+1=a+(k+1):=by omega
  have c:=zJ (b (k+1)) k (r+1) (a+k);simp only[Ur,Zk,p]at c;have n:=O4 (k:=k+1) (by omega) t A h a g f s;rw[u]at n;have l:=ih (k+1) (by omega);apply b9 (bj (bj c n) l);change (1+ah)+(lU m a d (r+1))<=lU m a d (r+1+1);unfold lU;simp only[SF];dsimp only[ah];omega
def wD{m:H}(A:bx m)(c:bP.c2)(a:H)(d:a3 m)(e:f6 m)(k:sU c a e):Bt .ao (lI A c a d) .I (lI A c a (cS.gw A d e)) (bH m a (b0.cC c).Ao):=by cases m with|zero=>have j:cS.gw A d e=d:=Subsingleton.elim _ _;rw[j];have h:=AY (k0 A c a d);exact b9 h (by unfold bH;omega)|succ n=>let m:=n+1;let b:=k0 A c a d;have g:=AY b;change Bt .ao (lI A c a d) .aD (dm b 0 0 0) 1 at g;have l:=Gu b;have f:=Kh (by omega) A c a d e;have i:=Lh A c a d e k n 0 (by omega);exact bj (bj (bj g l) f) i
def EY{n m a:H}(A:bx n)(b:bP.e3 n)(e:a+m<=n)(c:H)(d:c<=n+1)(o:m<=c):let g:=cS.dN A a m e
  let f:=bP.dk A b c d
  Bt .ao (lI g f a (b a m e)) .I (lI g f a (cS.eX A b a m e)) (bH m a ((n+2)^4)):=by
 dsimp only;let i:f6 m:=fun k hp hk=>(cS.eX A b a k (by omega),cS.eX A b (a+k) (m-k) (by omega));have l:sU (bP.dk A b c d) a i:=by intro k hp hk;exact⟨bP.rJ A b c d a k (by omega) (by omega),bP.rJ A b c d (a+k) (m-k) (by omega) (by omega)⟩
 have h:=wD (cS.dN A a m e) (bP.dk A b c d) a (b a m e) i l;rw[cS.eX];apply b9 h;have j:=ka.EZ A b c d;unfold bH lU ew.bH;gcongr
lemma EX{n m a:H}(b:a+m<=n):bH m a ((n+2)^4)<=100*(n+2)^5:=by
 have c:m<=n:=by omega
 have d:a<=n:=by omega
 calc bH m a ((n+2)^4)<=bH n n ((n+2)^4):=by unfold bH lU lz.bH jz.ba ew.l6 ew.bH dF.dH;gcongr
  _<=100*(n+2)^5:=by unfold bH lU lz.bH jz.ba ew.l6 ew.bH dF.dH;ring_nf;omega
end kN
namespace mn
open a7 (aQ ay)
open bf (J)
open bJ (a0)
open b3 (R)
inductive bb where|aI|aD|ao|B0|aO deriving Z0
instance:Zc bb where
 elems:={.aI,.aD,.ao,.B0,.aO}
 complete:=by intro x;cases x<;>simp
inductive CJ where|aI|ao|aD deriving Z0
instance:Zc CJ where
 elems:={.aI,.ao,.aD}
 complete:=by intro x;cases x<;>simp
inductive G where|aA (cL:CJ)|aR (cL:CJ)|u8|vx|I deriving Z0,Zc
abbrev B (m:H):=bb⊕Z m
def An:CJ->bb|.aI=>.aI|.ao=>.ao|.aD=>.aD
def aM (m:H)(a:CJ):AG (B m)where
 Bb:=Z9 (An a)
 Bg:=Z9 .aO
 B0:=Z9 .B0
 sd:=by cases a<;>simp[An]
 ts:=by cases a<;>simp[An]
 td:=by simp
def kz:CJ->G|.aI=>.u8|.ao=>.vx|.aD=>.I
def ax{L:Type}(m:H)(a:G->L):G->ay (B m) L| .aA p=>ck.dB (aM m p) (a (.aA p)) (a (.aR p))|.aR p=>ck.dW (aM m p) (a (.aR p)) (a (kz p))| .u8=>.push (Z9 .aO) Z3 (E (a (.aA .ao)))| .vx=>.push (Z9 .aO) Z3 (E (a (.aA .aD)))|.I=>Zl
def cI{m:H}{L:Type}(M:L->ay (B m) L)(a:G->L):=∀l,l≠.I->M (a l)=ax m a l
def U{m:H}(f d e a b:S)(c:AW (Z m)):AW (B m)| Z9 .aI=>f|Z9 .aD=>d|Z9 .ao=>e| Z9 .B0=>a|Z9 .aO=>b|Tg i=>c i
def aE (p:CJ)(b c a:S):=match p with|.aI=>b|.aD=>c|.ao=>a
private lemma o8{m}(p:CJ)(r w a b out':S)(c:AW (Z m)):(aM m p).aq (U r w a [] b c) (aE p r w a) out' []=U r w a [] out' c:=by cases p<;>funext k<;>rcases k with s|i;all_goals first|cases s<;>rfl|rfl
@[simp]private lemma A8{m}(r w a B0 B7:S)(Q:AW (Z m)):U r w a B0 B7 Q (Z9 .aO)=B7:=rfl
@[simp]private lemma u0{m}(r w a B0 B7:S)(Q:AW (Z m))(z:S):Sb (U r w a B0 B7 Q) (Z9 .aO) z=U r w a B0 z Q:=by
 funext k;rcases k with s|i;·cases s<;>rfl
 ·rfl
private abbrev a4:=@jz.a4
variable{m:H}{L:Type}(M:L->ay (B m) L)(F:G->L)(P:cI M F)(Q:AW (Z m))
include P in lemma hY (p:CJ)(r w a b:S):(Z6 M)^[2*(aE p r w a).Ao+2] (Z7 (F (.aA p)) (U r w a [] b Q))=Z7 (F (kz p)) (U r w a [] (aE p r w a++b) Q):=by have h:=ck.eI M (aM m p) (F (.aA p)) (F (.aR p)) (F (kz p)) (P _ (by simp)) (P _ (by simp)) (U r w a [] b Q) (aE p r w a) b;simpa only[o8]using h
include P in lemma Pa (r w a b:S):(Z6 M)^[1] (Z7 (F .u8) (U r w a [] b Q))=Z7 (F (.aA .ao)) (U r w a [] (.comma::b) Q):=by simp[R,J,O,P .u8 (by decide),ax,Sd,E]
include P in lemma Qn (r w a b:S):(Z6 M)^[1] (Z7 (F .vx) (U r w a [] b Q))=Z7 (F (.aA .aD)) (U r w a [] (.comma::b) Q):=by simp[R,J,O,P .vx (by decide),ax,Sd,E]
def ba (c a:H)(b:Bq):=2*(V b).Ao+2*a+2*c+8
include P in lemma wC (d c:H)(b:Bq)(a:S):(Z6 M)^[ba d c b] (Z7 (F (.aA .aI)) (U (V b) (W d) (W c) [] a Q))=Z7 (F .I) (U (V b) (W d) (W c) [] (a0 d++a0 c++V b++a) Q):=by
 have h₁:=hY M F P Q .aI (V b) (W d) (W c) a;have h₂:=Pa M F P Q (V b) (W d) (W c) (V b++a);have h₃:=hY M F P Q .ao (V b) (W d) (W c) (Ze::(V b++a));have h₄:=Qn M F P Q (V b) (W d) (W c) (W c++Ze::(V b++a));have h₅:=hY M F P Q .aD (V b) (W d) (W c) (Ze::(W c++Ze::(V b++a)));have h:=a4 (a4 (a4 (a4 h₁ h₂) h₃) h₄) h₅;simp only[aE,W,Sn]at h;have e:2*(V b).Ao+2+1+(2*c+2)+1+(2*d+2)=ba d c b:=by unfold ba;omega
 rw[e]at h;simpa only[kz,a0,W,Sh,SV,TZ,UA]using h
abbrev aC (m:H):FinTM2:=Z8 (ax m id) (Z9 .aI) (Z9 .aO) (.aA .aI)
def wD (b c:H)(d:Bq)(a:S)(e:AW (Z m)):Sa (aC m).af (J (G.aA .aI) (U (V d) (W b) (W c) [] a e)) (Z7 G.I (U (V d) (W b) (W c) [] (a0 b++a0 c++V d++a) e)) (ba b c d):=⟨⟨_,wC (ax m id) id (fun _ _=>rfl) e b c d a⟩,Zf⟩
def yi{n b:H}(c:Be b)(d:H)(g:b<=n)(i:d<=n)(a:S)(e:AW (Z m)):Sa (aC m).af (J (G.aA .aI) (U (V (ch.aB c)) (W b) (W d) [] a e)) (Z7 G.I (U (V (ch.aB c)) (W b) (W d) [] (b0.fa d c++a) e)) (2*n^2+4*n+8):=by have h:=wD b d (ch.aB c) a e;refine{h with steps_le_m:=h.steps_le_m.trans ?_};have f:=b0.eC c;unfold ba;nlinarith
end mn
open b0 (kC)
namespace eu
open a7 (aQ ay)
open bf (J)
open e5 (bj)
inductive bb where|aD|ao|cG|bo|Br|aw|B0 deriving Z0
instance:Zc bb where
 elems:={.aD,.ao,.cG,.bo,.Br,.aw,.B0}
 complete:=by intro x;cases x<;>simp
abbrev B (an:Type):=bb⊕an
abbrev zB:=mn.G
inductive G (ai:Type)where|aK|gw (q:ai)|dO (q:zB)|o2|kk|nD|tl|dx|I deriving Z0,Zc
def U{an:Type}[Z0 an](w a:H)(g:S)(d:H)(c f b:S)(e:AW an):AW (B an)|Z9 .aD=>W w|Z9 .ao=>W a| Z9 .cG=>g| Z9 .bo=>W d|Z9 .Br=>c| Z9 .aw=>f| Z9 .B0=>b|Tg i=>e i
def ov (an:Type):mn.B 0↪B an:=⟨fun q=>match q with|Z9 .aI=>Z9 .cG|Z9 .aD=>Z9 .aD|Z9 .ao=>Z9 .ao| Z9 .B0=>Z9 .B0| Z9 .aO=>Z9 .Br| Tg i=>Ta i,
    by intro x y h;rcases x with x|x<;>rcases y with y|y;·cases x<;>cases y<;>simp_all
       ·exact Ta y
       ·exact Ta x
       ·exact Ta x⟩
def oc (an:Type):AG (B an):=⟨Z9 .Br,Z9 .aw,Z9 .B0,by simp,by simp,by simp⟩
def DK (a:G ai->L):zB->L|.I=>a .o2|q=>a (.dO q)
def tu[Z0 ai](b:G ai->L)(a:ai)(q:ai):L:=if q=a then b (.dO (.aA .aI))else b (.gw q)
def ax{ai L:Type}[Z0 ai](an:Type)[Z0 an](c:ai->ay (B an) ai)(d b:ai)(a:G ai->L):G ai->ay (B an) L| .aK=>d1.dA (Z9 .ao) (a (.gw d)) (a .nD)| .gw q=>bW.bd (Sq (B an)) (tu a b) (c q)|.dO q=>cm.bd (ov an) (DK a) (mn.ax 0 id q)| .o2=>a9.bR (Z9 .cG) (a .o2) (a .kk)| .kk=>a9.bR (Z9 .bo) (a .kk) (a .aK)| .nD=>ck.dB (oc an) (a .nD) (a .tl)| .tl=>ck.dW (oc an) (a .tl) (a .dx)|.dx=>a9.bR (Z9 .Br) (a .dx) (a .I)|.I=>Zl
def cI{ai L:Type}[Z0 ai]{an:Type}[Z0 an](c:ai->ay (B an) ai)(d a:ai)(M:L->ay (B an) L)(b:G ai->L):=∀q,q≠.I->M (b q)=ax an c d a b q
@[simp]private lemma P5{an:Type}[Z0 an](w a:H)(r z:S)(p:H)(Br tab B0:S)(Q:AW an):Sb (U w a r p Br tab B0 Q) (Z9 .cG) z=U w a z p Br tab B0 Q:=by
 funext q;rcases q with q|i;·cases q<;>rfl
 ·rfl
@[simp]private lemma P4{an:Type}[Z0 an](w a:H)(r:S)(p:H)(Br tab B0:S)(Q:AW an):Sb (U w a r p Br tab B0 Q) (Z9 .bo) []=U w a r 0 Br tab B0 Q:=by
 funext q;rcases q with q|i;·cases q<;>rfl
 ·rfl
@[simp]private lemma P7{an:Type}[Z0 an](w a b:H)(r:S)(p:H)(Br tab B0:S)(Q:AW an):Sb (U w a r p Br tab B0 Q) (Z9 .ao) (W b)=U w b r p Br tab B0 Q:=by
 funext q;rcases q with q|i;·cases q<;>rfl
 ·rfl
@[simp]private lemma P6{an:Type}[Z0 an](w a:H)(r:S)(p:H)(Br B7 tab B0:S)(Q:AW an):Sb (U w a r p Br tab B0 Q) (Z9 .Br) B7=U w a r p B7 tab B0 Q:=by
 funext q;rcases q with q|i;·cases q<;>rfl
 ·rfl
variable{ai L:Type}[Z0 ai]{an:Type}[Z0 an](bn:ai->ay (B an) ai)(aH ret:ai)(M:L->ay (B an) L)(pc:G ai->L)(P:cI bn aH ret M pc)(aw:S)(Q:AW an)
include P in def Qw{n m:H}(f:m<=n)(a:H)(e:a<=n)(c:a3 m)(d:H)(b:S):Sa (O M) (J (pc (.dO (.aA .aI))) (U m a (V (aB c)) d b aw [] Q)) (Z7 (pc .o2) (U m a (V (aB c)) d (fa a c++b) aw [] Q)) (2*n^2+4*n+8):=by
  apply cm.BR (ov an) (DK pc) (mn.ax 0 id) M (.aA .aI) .I rfl (by intro q h;cases q<;>first|contradiction|exact P _ (by simp)) Z1 Z1 (mn.U (V (aB c)) (W m) (W a) [] b Ta) (mn.U (V (aB c)) (W m) (W a) [] (fa a c++b) Ta) _ _
  · intro q;rcases q with q|q;·cases q<;>rfl
    ·exact Ta q
  · intro q;rcases q with q|q;·cases q<;>rfl
    ·exact Ta q
  · intro q h;rcases q with q|q;·cases q<;>first|exact Ui (h (Z9 .aO) rfl)| rfl
    ·rfl
  ·exact mn.yi c a f e b Ta
include P in def F5 (m a:H)(r:S)(c:H)(b:S):Sa (O M) (J (pc .o2) (U m a r c b aw [] Q)) (Z7 (pc .aK) (U m a [] 0 b aw [] Q)) (r.Ao+c+2):=by
 have h:=a9.da M (Z9 .cG) (pc .o2) (pc .kk) (P _ (by simp)) (U m a r c b aw [] Q);have j:=a9.da M (Z9 .bo) (pc .kk) (pc .aK) (P _ (by simp)) (U m a [] c b aw [] Q);rw[P5]at h;rw[P4]at j;have e:(U m a r c b aw [] Q (Z9 .cG)).Ao=r.Ao:=rfl;have f:(U m a [] c b aw [] Q (Z9 .bo)).Ao=c:=by simp[U,W]
 rw[e]at h;rw[f]at j;have d:=bj (⟨⟨_,h⟩,le_rfl⟩:Sa (O M) _ _ (r.Ao+1)) (⟨⟨_,j⟩,Zf⟩:Sa (O M) _ _ (c+1));exact b9 d (by omega)
include P in def ma (m a:H)(b:S):Sa (O M) (J (pc .aK) (U m (a+1) [] 0 b aw [] Q)) (Z7 (pc (.gw aH)) (U m a [] 0 b aw [] Q)) 1:=by refine⟨⟨1,?_⟩,Zf⟩;change O M (J (pc .aK) (U m (a+1) [] 0 b aw [] Q))=_;simp[J,O,P .aK (by simp),ax,d1.dA,Sd,E,W,Sg,U];exact P7 m (a+1) a [] 0 b aw [] Q
include P in def os (m:H)(a:S):Sa (O M) (J (pc .aK) (U m 0 [] 0 a aw [] Q)) (Z7 (pc .nD) (U m 0 [] 0 a aw [] Q)) 1:=by refine⟨⟨1,?_⟩,Zf⟩;change O M (J (pc .aK) (U m 0 [] 0 a aw [] Q))=_;simp[J,O,P .aK (by simp),ax,d1.dA,Sd,E,W,U]
def l5{m:H}(a:H->a3 m):AW H|0=>[]|count+1=>l5 a count++fa count (a count)
def r0 (n Ap:H):=Ap+4*n^2+4*n+11
include P in def Li{n m g:H}(p:m<=n)(v:g<=n+1)(e:H->a3 m)(h:H->H)(o:∀a<g,h a≤n^2)(Ap:H)(q:∀a<g,∀d,Sa (O M) (J (pc (.gw aH)) (U m a [] 0 d aw [] Q)) (Z7 (pc (.dO (.aA .aI))) (U m a (V (aB (e a))) (h a) d aw [] Q)) Ap)(b:H)(t:b<=g)(d:S):Sa (O M) (J (pc .aK) (U m b [] 0 d aw [] Q)) (Z7 (pc .nD) (U m 0 [] 0 (l5 e b++d) aw [] Q)) (b*r0 n Ap+1):=by induction b generalizing d with|zero=>simpa only[l5,UA,UI,Si]using os bn aH ret M pc P aw Q m d|succ b ih=>
  have i:b<g:=by omega
  have l:b<=n:=by omega
  have s:=ma bn aH ret M pc P aw Q m b d;have c:=q b i d;have w:=Qw bn aH ret M pc P aw Q p b l (e b) (h b) d;have z:=F5 bn aH ret M pc P aw Q m b (V (aB (e b))) (h b) (fa b (e b)++d);have first:=bj (bj (bj s c) w) z;have r:=b0.eC (e b);have u:=o b i;have k:Sa (O M) _ _ (r0 n Ap):=b9 first (by unfold r0;nlinarith);have f:=ih (by omega) (fa b (e b)++d);have j:=bj k f;simp only[l5,Sh]at j⊢;exact b9 j (by rw[SF];omega)
include P in def Gh (m:H)(a:S):Sa (O M) (J (pc .nD) (U m 0 [] 0 a aw [] Q)) (Z7 (pc .I) (U m 0 [] 0 [] (a++aw) [] Q)) (3*a.Ao+3):=by
 have b (Bb Bg:S):(oc an).aq (U m 0 [] 0 a aw [] Q) Bb Bg []=U m 0 [] 0 Bb Bg [] Q:=by
  funext q;rcases q with q|q;·cases q<;>rfl
  ·rfl
 have c:=ck.eI M (oc an) (pc .nD) (pc .tl) (pc .dx) (P _ (by simp)) (P _ (by simp)) (U m 0 [] 0 a aw [] Q) a aw;simp only[b]at c;have z:=a9.da M (Z9 .Br) (pc .dx) (pc .I) (P _ (by simp)) (U m 0 [] 0 a (a++aw) [] Q);rw[P6]at z;have d:(U m 0 [] 0 a (a++aw) [] Q (Z9 .Br)).Ao=a.Ao:=rfl;rw[d]at z;have h:=bj (⟨⟨_,c⟩,le_rfl⟩:Sa (O M) _ _ (2*a.Ao+2)) (⟨⟨_,z⟩,le_rfl⟩:Sa (O M) _ _ (a.Ao+1));exact b9 h (by omega)
lemma N8{m:H}(d:H->a3 m)(b:H):l5 d b=(Sx b).ah (fun a=>fa a (d a)):=by induction b with|zero=>rfl|succ c ih=>simp[l5,Tj,ih]
lemma yu{m:H}(c:H->a3 m)(b:H):l5 c b=kC ⟨m,St (fun a:Z b=>c a.1)⟩:=by
 rw[N8];have d (xs:Bq):xs.ah (fun a=>fa a (c a))=(xs.M (fun a=>fa a (c a))).aj:=by induction xs with|nil=>rfl|cons a xs ih=>simp[ih]
 rw[d];unfold kC;congr 1;apply Tm (by simp);simp
lemma N9{n m b:H}(e:m<=n)(d:b<=n+1)(c:H->a3 m):(l5 c b).Ao<=b*(n+2)^2:=by rw[yu];have h:=b0.CT n ⟨m,St (fun a:Z b=>c a.1)⟩ e (by simpa using d);simpa only[TI]using h
def iG (n a Ap:H):=a*(r0 n Ap+3*(n+2)^2)+4
include P in def Oa{n m b:H}(i:m<=n)(g:b<=n+1)(d:H->a3 m)(f:H->H)(j:∀a<b,f a≤n^2)(Ap:H)(k:∀a<b,∀B7,Sa (O M) (J (pc (.gw aH)) (U m a [] 0 B7 aw [] Q)) (Z7 (pc (.dO (.aA .aI))) (U m a (V (aB (d a))) (f a) B7 aw [] Q)) Ap):Sa (O M) (J (pc .aK) (U m b [] 0 [] aw [] Q)) (Z7 (pc .I) (U m 0 [] 0 [] (kC ⟨m,St (fun a:Z b=>d a.1)⟩++aw) [] Q)) (iG n b Ap):=by have l:=Li bn aH ret M pc P aw Q i g d f j Ap k b Zf [];simp only[Sj]at l;have c:=Gh bn aH ret M pc P aw Q m (l5 d b);have h:=bj l c;rw[yu]at h;apply b9 h;have e:=N9 i g d;rw[yu]at e;unfold iG;nlinarith
end eu
open cS (dN)
namespace jy
open a7 (aQ ay)
open bf (J)
open ck (dB)
open dV (aq)
open e5 (bj)
open eu (bb)
open cS (eX)
open bP (e3 dk lV)
open ea (cost)
abbrev oA (an:Type):=eu.B an
abbrev B (an:Type):=oA an⊕Unit
abbrev kA{an:Type}(s:bb):B an:=Z9 (Z9 s)
abbrev xo{an:Type}(s:an):B an:=Z9 (Tg s)
abbrev ff{an:Type}:B an:=Tg ()
abbrev qj (ai:Type):=eu.G ai
inductive G (ai:Type)where|ep|tj|sa|aK|o7|tk|Br (q:qj ai)|gs|o5|I deriving Z0,Zc
variable{an ai:Type}[Z0 an][Z0 ai]
def jP (a:an):AG (B an):=⟨xo a,ff,kA .B0,by simp,by simp,by simp⟩
def sj (an:Type):AG (B an):=⟨ff,kA .ao,kA .B0,by simp,by simp,by simp⟩
def CQ:qj ai->G ai|.I=>.gs|q=>.Br q
abbrev CR (b:ai->ay (oA an) ai)(c a:ai):=eu.ax an b c a id
def N (b:an)(c:ai->ay (oA an) ai)(d a:ai):G ai->ay (B an) (G ai)| .ep=>dB (jP b) .ep .tj|.tj=>dW (jP b) .tj .sa| .sa=>.push ff Z4 (E .aK)| .aK=>.peek ff Z5 (.branch id (E .o7) (E .o5))| .o7=>dB (sj an) .o7 .tk|.tk=>dW (sj an) .tk (.Br .aK)| .Br q=>dd CQ (CR c d a q)|.gs=>.pop ff (fun _ _=>false) (.push (kA .aD) Z4 (E .aK))| .o5=>a9.bR (kA .aD) .o5 .I|.I=>Zl
def aC[Fintype an][Fintype ai](b:an)(c:ai->ay (oA an) ai)(d a:ai):FinTM2:=Z8 (N b c d a) (xo b) (kA .aw) .ep
def U (b:AW an)(m r a:H)(c:S):AW (B an):=aq (eu.U m a [] 0 [] c [] b) (fun _=>W r)
variable (bD:an)(bn:ai->ay (oA an) ai)(aH ret:ai)(Q:AW an)
abbrev Bt (c:G ai)(m r a:H)(b:S)(d:G ai)(m' r' a':H)(tab':S)(Ap:H):=Sa (O (N bD bn aH ret)) (J c (U Q m r a b)) (Z7 d (U Q m' r' a' tab')) Ap
def ao{n:H}(d:Q bD=W n):Bt bD bn aH ret Q .ep 0 0 0 [] .aK 0 (n+1) 0 [] (2*n+2+1):=by
  let M:=N bD bn aH ret;have c (v:H):(jP bD).aq (U Q 0 0 0 []) (W n) (W v) []=U Q 0 v 0 []:=by
    funext j;rcases j with (s|e)|u;·cases s<;>rfl
    · by_cases f:e=bD;·subst e;simpa[jP,AG.aq,b3.bI,U,aq,eu.U]using d.symm
      ·simp[jP,AG.aq,b3.bI,xo,kA,ff,Sb,f,U,aq,eu.U]
    ·cases u;rfl
  have h:=eI M (jP bD) G.ep G.tj G.sa rfl rfl (U Q 0 0 0 []) (W n) [];rw[Sj,show (W n).Ao=n by simp[W],show (jP bD).aq (U Q 0 0 0 []) (W n) [] []=U Q 0 0 0 []from c 0,c n]at h;have a:Sb (U Q 0 n 0 []) ff (aL::W n)=U Q 0 (n+1) 0 []:=by funext j;rcases j with j|j;rfl;cases j;rfl
  exact bj (⟨⟨_,h⟩,Zf⟩:Bt bD bn aH ret Q .ep 0 0 0 [] .sa 0 n 0 [] (2*n+2)) (⟨⟨1,congrArg (fun b=>Z7 (G.aK (ai:=ai)) b) a⟩,le_rfl⟩:Bt bD bn aH ret Q .sa 0 n 0 [] .aK 0 (n+1) 0 [] 1)
def IV (m r:H)(a:S):Bt bD bn aH ret Q .aK m (r+1) 0 a .o7 m (r+1) 0 a 1:=⟨⟨1,rfl⟩,Zf⟩
def GD (m r:H)(a:S):Bt bD bn aH ret Q .o7 m r 0 a (.Br .aK) m r r a (2*r+2):=by
 have b (v:H):(sj an).aq (U Q m r 0 a) (W r) (W v) []=U Q m r v a:=by (funext j;rcases j with (s|e)|u<;>first|cases s<;>rfl|cases u<;>rfl|rfl)
 have h:=eI (N bD bn aH ret) (sj an) G.o7 G.tk (.Br .aK) rfl rfl (U Q m r 0 a) (W r) [];rw[Sj,show (W r).Ao=r by simp[W],show (sj an).aq (U Q m r 0 a) (W r) [] []=U Q m r 0 a from b 0,b r]at h;exact⟨⟨_,h⟩,Zf⟩
def gs (m r:H)(a:S):Bt bD bn aH ret Q .gs m (r+1) 0 a .aK (m+1) r 0 a 1:=by
 have c:Sb (Sb (U Q m (r+1) 0 a) ff (W r)) (kA .aD) (aL::W m)=U Q (m+1) r 0 a:=by (funext j;rcases j with (s|e)|u<;>first|cases s<;>rfl|cases u<;>rfl|rfl)
 exact⟨⟨1,congrArg (fun b=>Z7 (G.aK (ai:=ai)) b) c⟩,le_rfl⟩
def b7 (m:H)(a:S):Bt bD bn aH ret Q .aK m 0 0 a .I 0 0 0 a (1+(m+1)):=by
 have h:=a9.da (N bD bn aH ret) (kA .aD) .o5 .I rfl (U Q m 0 0 a);have b:Sb (U Q m 0 0 a) (kA .aD) []=U Q 0 0 0 a:=by (funext j;rcases j with (s|e)|u<;>first|cases s<;>rfl|cases u<;>rfl|rfl)
 rw[b,show (U Q m 0 0 a (kA .aD)).Ao=m by simp[U,aq,eu.U,W]]at h;exact bj (⟨⟨1,rfl⟩,Zf⟩:Bt bD bn aH ret Q .aK m 0 0 a .o5 m 0 0 a 1) (⟨⟨_,h⟩,Zf⟩:Bt bD bn aH ret Q .o5 m 0 0 a .I 0 0 0 a (m+1))
def bS{n:H}(A:bx n)(f:e3 n)(m a:H):a3 m:=if ha:a+m<=n then eX A f a m ha else Sq _
def r9{n:H}(A:bx n)(f:e3 n)(m a:H):=if ha:a+m<=n then cost (dN A a m ha) (bS A f m a)else 0
lemma yv{n:H}(A:bx n)(f:e3 n)(m:H)(d:m<=n):St (fun a:Z (n+1-m)=>bS A f m a.1)=lV A f m d (dk A f m (by omega)):=by
 apply Tm;·simp[lV]
 intro i hi hj;have b:i+m<=n:=by simp only[TI]at hi;omega
 have c:=bP.rJ A f (m+1) (by omega) i m b (by omega);simpa only[UH,bS,ZI b]using (show eX A f i m b=(lV A f m d (dk A f m (by omega)))[i]from by simpa only[dk,bP.dh?,ZI rfl,ZI True.intro,List.getElem?_eq_getElem hj,Option.some.injEq]using c.symm)
abbrev ox{n:H}(A:bx n)(f:e3 n)(Ap:H):=∀(m a:H)(ha:a+m≤n)(Br:S),let b:=cC (dk A f m (by omega))
  Sa (O bn) (J aH (eu.U m a [] 0 Br b [] Q)) (Z7 ret (eu.U m a (bJ.V (ch.aB (eX A f a m ha))) (cost (dN A a m ha) (eX A f a m ha)) Br b [] Q)) Ap
variable (hne:aH≠ret)(lQ:bn ret=Zl)
include hne lQ in def Ob{n:H}(A:bx n)(f:e3 n)(Ap:H)(s:ox bn aH ret Q A f Ap)(m:H)(k:m<=n):let r:=n+1-m
  let g:=cC (dk A f m (by omega))
  let o:=cC (dk A f (m+1) (by omega))
  Bt bD bn aH ret Q (.Br .aK) m r r g .gs m r 0 o (eu.iG n r Ap):=by
 let M:=CR bn aH ret;let e:=cC (dk A f m (by omega));have p:eu.cI bn aH ret M id:=fun _ _=>rfl;let d:=eu.tu (id:qj ai->qj ai) ret;have c (a:H)(ha:a<n+1-m)(Br:S):Sa (O M) (J (.gw aH) (eu.U m a [] 0 Br e [] Q)) (Z7 (.dO (.aA .aI)) (eu.U m a (bJ.V (ch.aB (bS A f m a))) (r9 A f m a) Br e [] Q)) Ap:=by
  have j:a+m<=n:=by omega
  have h:=bW.eY (Sq (oA an)) d bn M ret lQ (by intro q hq;simp only[d,eu.tu,Zt hq,id_eq];rfl) _ _ rfl (s m a j Br);simpa only[Z7,bW.aG,J,Ti,d,eu.tu,if_neg hne,if_pos rfl,Zp,id_eq,Function.comp_id,Equiv.refl_symm,Equiv.coe_refl,bS,r9,ZI j]using h
 have l (a:H)(ha:a<n+1-m):r9 A f m a<=n^2:=by
  have i:a+m<=n:=by omega
  simp only[r9,ZI i];have h:=bV.lL (dN A a m i) (bS A f m a);change cost _ _<=_ at h;calc _<=m*m:=h
     _<=n^2:=by rw[Zy];gcongr
 have h:=eu.Oa bn aH ret M id p e Q k (show n+1-m<=n+1 by omega) (bS A f m) (r9 A f m) l Ap c;have b:=dV.j5 CQ (fun _:Unit=>W (n+1-m)) M (N bD bn aH ret) (.I:qj ai) rfl (by intro q hn;cases q<;>first|rfl|contradiction) _ _ rfl h;rw[yv A f m k]at b;exact b
def sv (n Ap:H):=1+(2*(n+1)+2)+eu.iG n (n+1) Ap+1
def vk (n Ap:H):=(2*n+2+1)+(n+1)*sv n Ap+(1+(n+1+1))
include hne lQ in def MK{n:H}(A:bx n)(f:e3 n)(Ap:H)(p:ox bn aH ret Q A f Ap)(m:H)(q:m<=n+1):Bt bD bn aH ret Q .aK 0 (n+1) 0 [] .aK m (n+1-m) 0 (cC (dk A f m q)) (m*sv n Ap):=by induction m with|zero=>exact⟨⟨0,rfl⟩,TX _⟩| succ m ih=>
  have g:m<=n:=by omega
  have i:=ih (by omega);let c:=cC (dk A f m (by omega));let k:=cC (dk A f (m+1) (by omega));have b:n+1-m=(n-m)+1:=by omega
  have h:=IV bD bn aH ret Q m (n-m) c;rw[<-b]at h;have o:=GD bD bn aH ret Q m (n+1-m) c;have d:=Ob bD bn aH ret Q (hne:=hne) (lQ:=lQ) A f Ap p m g;have a:=gs bD bn aH ret Q m (n-m) k;rw[<-b]at a;have j:=bj (bj (bj h o) d) a;have r:eu.iG n (n+1-m) Ap<=eu.iG n (n+1) Ap:=by unfold eu.iG;gcongr;omega
  have l:Sa _ _ _ (sv n Ap):=b9 j (by unfold sv;omega);have e:=bj i l;have rem':n+1-(m+1)=n-m:=by omega
  rw[rem',SF];exact e
include hne lQ in def sM{n:H}(A:bx n)(f:e3 n)(Ap:H)(c:ox bn aH ret Q A f Ap)(b:Q bD=W n):Bt bD bn aH ret Q .ep 0 0 0 [] .I 0 0 0 (cC (dk A f (n+1) Zf)) (vk n Ap):=by have first:=ao bD bn aH ret Q b;have a:=MK bD bn aH ret Q (hne:=hne) (lQ:=lQ) A f Ap c (n+1) Zf;rw[Nat.sub_self]at a;exact bj (bj first a) (b7 bD bn aH ret Q (n+1) _)
end jy
namespace jB
open a7 (aQ ay)
open bf (J)
open ew (aE)
open ea (cost)
open e5 (bj)
abbrev GH:=eu.bb
abbrev TS:=ew.B
abbrev WS:=j9.B
inductive fG where|aD|bm|bZ|b8|cG|bo deriving Z0
instance:Zc fG:=⟨{.aD,.bm,.bZ,.b8,.cG,.bo},by intro i;cases i<;>simp⟩
structure gV (AR ai:Type)where
 ax:ai->ay (fG⊕AR) ai
 aH:ai
 I:ai
 AE:aH≠I
 gE:ax I=Zl
variable{AR ai:Type}[Z0 AR][Z0 ai]
inductive mi (AR:Type)where|bD|eM|bZ|b8|ld|Ay (s:AR)|yQ (s:TS)|x2 (s:WS)deriving Z0,Zc
abbrev B (AR:Type):=GH⊕mi AR
def B1:WS->B AR|Z9 .bm=>Tg .eM|Z9 .aD=>Tg .bD| Z9 .aO=>Tg .ld| Tg i=>if i=0 then Z9 .ao else if i=1 then Z9 .aD else Tg (.x2 (Tg i))|s=>Tg (.x2 s)
def Lt:B AR->WS|Tg .eM=>Z9 .bm| Tg .bD=>Z9 .aD| Tg .ld=>Z9 .aO|Z9 .ao=>Tg 0|Z9 .aD=>Tg 1|Tg (.x2 s)=>s| _=>Z9 .cV
def x1:WS↪B AR:=⟨B1,Tv (f:=B1) (g:=Lt) (by
 intro j;rcases j with j|j;·cases j<;>rfl
 ·fin_cases j<;>rfl)⟩
def Aw:fG⊕AR->B AR| Z9 .aD=>Z9 .aD|Z9 .bm=>Tg .ld| Z9 .bZ=>Tg .bZ| Z9 .b8=>Tg .b8| Z9 .cG=>Z9 .cG|Z9 .bo=>Z9 .bo|Tg i=>Tg (.Ay i)
def Hc:B AR->fG⊕AR| Z9 .aD=>Z9 .aD| Tg .ld=>Z9 .bm|Tg .bZ=>Z9 .bZ|Tg .b8=>Z9 .b8| Z9 .cG=>Z9 .cG| Z9 .bo=>Z9 .bo| Tg (.Ay i)=>Tg i| _=>Z9 .aD
def mI:fG⊕AR↪B AR:=⟨Aw,Tv (f:=Aw) (g:=Hc) (by intro j;cases j with|inl j=>cases j<;>rfl|inr j=>rfl)⟩
def Dz:TS->B AR|Z9 i=>if i=0 then Z9 .aw else if i=4 then Z9 .ao else Tg (.yQ (Z9 i))| Tg i=>if i=0 then Tg .ld else if i=1 then Z9 .aD else if i=2 then Z9 .cG else if i=3 then Z9 .bo else Tg (.yQ (Tg i))
def Pv:B AR->TS|Z9 .aw=>Z9 0|Z9 .ao=>Z9 4|Tg .ld=>Tg 0|Z9 .aD=>Tg 1| Z9 .cG=>Tg 2| Z9 .bo=>Tg 3| Tg (.yQ s)=>s|_=>Z9 1
def oo:TS↪B AR:=⟨Dz,Tv (f:=Dz) (g:=Pv) (by intro j;rcases j with i|i<;>fin_cases i<;>rfl)⟩
abbrev G1:=j9.G
abbrev FJ:=kN.G
inductive G (ai:Type)where|bm (s:G1)|cA (s:ai)|tail (s:FJ)|o1|I deriving Z0,Zc
def B2 (M:gV AR ai):G1->G ai|.I=>.cA M.aH|s=>.bm s
def iY (M:gV AR ai)(q:ai):G ai:=if q=M.I then .tail .ao else .cA q
def om:FJ->G ai|.I=>.o1|s=>.tail s
def N (M:gV AR ai):G ai->ay (B AR) (G ai)| .bm s=>cm.bd x1 (B2 M) (j9.ax id s)|.cA s=>cm.bd mI (iY M) (M.ax s)| .tail s=>cm.bd oo om (kN.N s)| .o1=>a9.bR (Tg .ld) .o1 .I|.I=>Zl
structure j7 where
 bD:H
 Ba:S
 bZ:H
 b8:H
 aD:H
 ao:H
 aw:S
 Br:S
def iV{n m k:H}(A:bx n)(a t:H)(c:bP.c2)(b:S):j7:=⟨n,aS A,k,t,m,a,b0.cC c,b⟩
def f1 (d:j7)(a:S):mi AR->S|.bD=>W d.bD|.eM=>d.Ba|.bZ=>W d.bZ|.b8=>W d.b8|.ld=>a|_=>[]
def U (d:j7)(b c:S)(a:H):AW (B AR):=eu.U d.aD d.ao c a d.Br d.aw [] (f1 d b)
abbrev Bt (M:gV AR ai)(f:G ai)(b:AW (B AR))(g:G ai)(c:AW (B AR))(Ap:H):=Sa (O (N M)) (J f b) (Z7 g c) Ap
lemma B3 (d:j7)(a:S)(i:WS):U d a [] 0 (x1 (AR:=AR) i)=j9.U d.bD d.ao d.aD d.Ba 0 0 0 0 a i:=by
 rcases i with s|i;·cases s<;>rfl
 ·fin_cases i<;>rfl
lemma DJ (d:j7)(a r:S)(c:H)(v:S):Sb (U (AR:=AR) d a r c) (Tg .ld) v=U d v r c:=by
 funext j;rcases j with s|q;·cases s<;>rfl
 ·cases q<;>rfl
def H6 (M:gV AR ai){n k m:H}(A:bx n)(a t:H)(c:a+m<=n)(e:bP.c2)(b:S):let d:=iV (m:=m) (k:=k) A a t e b
  Bt M (.bm (.aA Z1)) (U d [] [] 0) (.cA M.aH) (U d (aS (dN A a m c)) [] 0) (j9.dH n m):=by let d:=iV (m:=m) (k:=k) A a t e b;have h:=j9.xZ A a m c [];simp only[Sj]at h;apply cm.BR x1 (B2 M) (j9.ax id) (N M) (.aA Z1) .I rfl (by intro s hs;cases s<;>first|contradiction|rfl) Z1 Z1 _ _ _ _ (B3 d []) (B3 d _) ?_ h;intro i away;rw[<-DJ d [] [] 0 (aS (dN A a m c))];exact Ss (away (Z9 .aO)).symm _ _
def ef{m:H}(ak:bx m)(k t:H)(r:S)(c:H):fG⊕AR->S|Z9 .aD=>W m|Z9 .bm=>aS ak|Z9 .bZ=>W k|Z9 .b8=>W t|Z9 .cG=>r|Z9 .bo=>W c|Tg _=>[]
abbrev oC (M:gV AR ai)(ok:H->H->Cr):=∀{m k:H}[Zj k](ak:bx m)(t:H),let r:=lD.md ak k t (Sm (SS k))
  Sa (O M.ax) (J M.aH (ef ak k t [] 0)) (Z7 M.I (ef ak k t (aE r) (cost ak r))) ((ok k t).eval m)
lemma Ax{n m k:H}(A:bx n)(a t:H)(d:a+m<=n)(e:bP.c2)(b r:S)(c:H)(i:fG⊕AR):U (iV (m:=m) (k:=k) A a t e b) (aS (dN A a m d)) r c (mI i)=ef (dN A a m d) k t r c i:=by cases i with|inl i=>cases i<;>rfl|inr i=>rfl
private lemma ve{n m k:H}(A:bx n)(a t:H)(c:a+m<=n)(d:bP.c2)(b:S)(r:a3 m)(i:TS):U (iV (m:=m) (k:=k) A a t d b) (aS (dN A a m c)) (aE r) (cost (dN A a m c) r) (oo (AR:=AR) i)=kN.lI (dN A a m c) d a r i:=by rcases i with i|i<;>fin_cases i<;>rfl
lemma BN (d:j7)(a r s:S)(c e:H)(j:B AR)(b:j≠Z9 .cG)(f:j≠Z9 .bo):U d a s e j=U d a r c j:=by
 rcases j with j|q;·cases j<;>first|contradiction|rfl
 ·rfl
private def erase (M:gV AR ai)(d:j7)(a r:S)(c:H):Bt M .o1 (U d a r c) .I (U d [] r c) (a.Ao+1):=by have h:=a9.da (N M) (Tg .ld) .o1 .I rfl (U d a r c);rw[DJ]at h;exact⟨⟨_,h⟩,Zf⟩
def Hd (M:gV AR ai){n m k:H}(A:bx n)(a t:H)(c:a+m<=n)(f:bP.c2)(b:S)(r:a3 m)(Ap:H)(h:Sa (O M.ax) (J M.aH (ef (dN A a m c) k t [] 0)) (Z7 M.I (ef (dN A a m c) k t (aE r) (cost (dN A a m c) r))) Ap):let d:=iV (m:=m) (k:=k) A a t f b
  let e:=aS (dN A a m c)
  Bt M (.cA M.aH) (U d e [] 0) (.tail .ao) (U d e (aE r) (cost (dN A a m c) r)) Ap:=by have g:=cm.BR mI (iY M) M.ax (N M) M.aH M.I M.gE (by intro q hq;simp only[iY,Zt hq,N]) Z1 Z1 _ _ _ _ (Ax A a t c f b [] 0) (Ax A a t c f b _ _) (by intro j away;exact BN _ _ _ _ _ _ j (away (Z9 .cG)).symm (away (Z9 .bo)).symm) h;dsimp only;have i:iY M M.aH=.cA M.aH:=Zt M.AE;have l:iY M M.I=.tail .ao:=ZJ rfl;rw[i,l]at g;exact g
def Px (M:gV AR ai){n m k:H}(A:bx n)(a t:H)(e:a+m<=n)(c:bP.c2)(b:S)(r s:a3 m)(Ap:H)(f:kN.Bt .ao (kN.lI (dN A a m e) c a r) .I (kN.lI (dN A a m e) c a s) Ap):let d:=iV (m:=m) (k:=k) A a t c b
  let ak:=dN A a m e
  Bt M (.tail .ao) (U d (aS ak) (aE r) (cost ak r)) .o1 (U d (aS ak) (aE s) (cost ak s)) Ap:=by apply cm.BR oo om kN.N (N M) .ao .I rfl (by intro j hj;cases j<;>first|contradiction|rfl) Z1 Z1 _ _ _ _ (ve A a t e c b r) (ve A a t e c b s) ?_ f;intro j away;exact BN _ _ _ _ _ _ j (away (Tg 2)).symm (away (Tg 3)).symm
def a5 (M:gV AR ai)(ok:H->H->Cr)(h:oC M ok){n k:H}[Zj k](A:bx n)(t:H):let f:=eL.b1 A k t (Sm (SS k))
  let i:=f1 (AR:=AR) ⟨n,aS A,k,t,0,0,[],[]⟩ []
  jy.ox (N M) (.bm (.aA Z1)) .I i A f (37*(n^2+1)^2+(ok k t).eval n+100*(n+2)^5+(n^2+1)):=by
 dsimp only;intro m a ha Br;let f:=eL.b1 A k t (Sm (SS k));let b:=bP.dk A f m (by omega);let ak:=dN A a m ha;let r:=f a m ha;let s:=cS.eX A f a m ha;let d:=iV (m:=m) (k:=k) A a t b Br;have g:=erase M d (aS ak) (aE s) (cost ak s);rw[bX.rN]at g;have c:=bj (bj (bj (H6 M (k:=k) A a t ha b Br) (Hd M A a t ha b Br r _ (h ak t))) (Px M (k:=k) A a t ha b Br r s _ (kN.EY A f ha m (by omega) Zf))) g;apply b9 c;have e:m<=n:=by omega
 have o:=j9.wx (aj:=n^2) e Zf;have l:=bX.w8 (ok k t) e;have j:=kN.EX ha;have p:=TE e 2;omega
end jB
open jB (fG gV oC)
namespace sZ
open jB (ef)
open a7 (aQ ay)
open bf (J)
open ew (aE)
open ea (cost)
variable{ag ai:Type}[Z0 ag]
def Ed (p:fG↪ag)(i:ag):fG⊕ag:=if i=p .aD then Z9 .aD else if i=p .bm then Z9 .bm else if i=p .bZ then Z9 .bZ else if i=p .b8 then Z9 .b8 else if i=p .cG then Z9 .cG else if i=p .bo then Z9 .bo else Tg i
def aM (p:fG↪ag):ag↪fG⊕ag:=⟨Ed p,Tv (g:=Wj p id) (by intro i;unfold Ed;split_ifs<;>simp_all)⟩
lemma ME (p:fG↪ag)(q:fG):aM p (p q)=Z9 q:=by cases q<;>simp[aM,Ed,p.ag.eq_iff]
def yr (p:fG↪ag)(ax:ai->ay ag ai)(aH i0:ai)(hne:aH≠i0)(halt:ax i0=Zl):gV ag ai where
 ax q:=cm.bd (aM p) id (ax q)
 aH:=aH
 I:=i0
 AE:=hne
 gE:=by rw[halt];rfl
def pM{m:H}(p:fG↪ag)(ak:bx m)(k t:H)(a:S)(c:H)(i:ag):=ef ak k t a c (aM p i)
abbrev DO (p:fG↪ag)(a:ai->ay ag ai)(c b:ai)(ok:H->H->Cr):=∀{m k:H}[Zj k](ak:bx m)(t:H),let r:=lD.md ak k t (Sm (SS k))
  Sa (O a) (J c (pM p ak k t [] 0)) (Z7 b (pM p ak k t (aE r) (cost ak r))) ((ok k t).eval m)
def FB (p:fG↪ag)(ax:ai->ay ag ai)(aH i0:ai)(hne:aH≠i0)(halt:ax i0=Zl)(ok:H->H->Cr)(BR:DO p ax aH i0 ok):oC (yr p ax aH i0 hne halt) ok:=by intro m k _ ak t;apply cm.BR (aM p) id ax (yr p ax aH i0 hne halt).ax aH i0 halt (fun _ _=>rfl) Z1 Z1 _ _ _ _ (fun _=>rfl) (fun _=>rfl) ?_ (BR ak t);intro j away;cases j with|inl q=>exact Ui (away (p q) (ME p q))|inr i=>rfl
end sZ
namespace gp
open jB (mi)
open a7 (aQ ay)
open bf (J)
variable{AR ai:Type}[Z0 AR][Z0 ai]
abbrev B (AR:Type):=jy.B (mi AR)
abbrev G (ai:Type):=jy.G (jB.G ai)
abbrev gD:B AR:=Z9 (Tg .bD)
abbrev kp:B AR:=Z9 (Tg .eM)
abbrev iR:B AR:=Z9 (Tg .bZ)
abbrev j2:B AR:=Z9 (Tg .b8)
abbrev kJ:B AR:=Z9 (Z9 .aw)
abbrev aH:jB.G ai:=.bm (.aA Z1)
abbrev N (M:gV AR ai):=jy.N mi.bD (jB.N M) aH .I
abbrev aC[Zc AR][Zc ai](M:gV AR ai):=jy.aC mi.bD (jB.N M) aH .I
def AS{n:H}(A:bx n)(k t:H):mi AR->S:=jB.f1 ⟨n,aS A,k,t,0,0,[],[]⟩ []
def U{n:H}(A:bx n)(k t:H)(a:S):AW (B AR):=jy.U (AS A k t) 0 0 0 a
lemma wt{n:H}(A:bx n)(k t:H)(a:S)(j:B AR)(c:j≠gD)(g:j≠kp)(d:j≠iR)(f:j≠j2)(b:j≠kJ):U A k t a j=[]:=by
 rcases j with (s|e)|u;·cases s<;>first|contradiction|rfl
 ·cases e<;>first|contradiction|rfl
 ·rfl
def wB (p:Cr)(n:H):=37*(n^2+1)^2+p.eval n+100*(n+2)^5+(n^2+1)
def bH (p:Cr)(n:H):=jy.vk n (wB p n)
def sM (M:gV AR ai)(ok:H->H->Cr)(a:oC M ok){n k:H}[Zj k](A:bx n)(t:H):let b:=eL.aw A k t (Sm (SS k))
  Sa (O (N M)) (J .ep (U A k t [])) (Z7 .I (U A k t (cC b))) (bH (ok k t) n):=jy.sM mi.bD (jB.N M) aH .I (AS A k t) (hne:=by intro h;cases h) (lQ:=rfl) A _ _ (jB.a5 M ok a A t) rfl
noncomputable def dt (p:Cr):Cr:=let x:=TA (R:=H)
 let c:=37*(x^2+1)^2+p+100*(x+2)^5+(x^2+1)
 let a:=(x+1)*(c+4*x^2+4*x+11+3*(x+2)^2)+4
 (2*x+2+1)+(x+1)*(1+(2*(x+1)+2)+a+1)+(1+(x+1+1))
lemma k4 (p:Cr)(n:H):(dt p).eval n=bH p n:=by simp[dt,bH,wB,jy.vk,jy.sv,eu.iG,eu.r0]
end gp
namespace cN
open a7 (aQ ay)
open bf (J)
abbrev DS:=fI.B
abbrev DQ:=fI.G
def Lc:fG->DS|.aD=>fI.gD|.bm=>fI.kp|.bZ=>fI.iR|.b8=>fI.j2|.cG=>fI.El|.bo=>fI.wS
def zE:fG↪DS:=⟨Lc,by decide⟩
abbrev o6:=sZ.yr zE fI.N fI.aH .I (by decide) rfl
private lemma pM{m:H}(ak:bx m)(k t:H)(r:S)(c:H):sZ.pM zE ak k t r c=fI.U ak t k 0 0 [] r c:=by
 funext i;rcases i with (i|i)|i;·cases i<;>rfl
 ·rfl
 ·fin_cases i<;>rfl
noncomputable def Oy:jB.oC o6 fI.dt:=by apply sZ.FB;intro m k _ ak t;dsimp only;rw[pM,pM,fI.k4];exact fI.px ak t (Sm (SS k))
abbrev B:=gp.B DS
abbrev G:=gp.G DQ
abbrev gD:B:=gp.gD
abbrev kp:B:=gp.kp
abbrev iR:B:=gp.iR
abbrev j2:B:=gp.j2
abbrev kJ:B:=gp.kJ
abbrev N:=gp.N o6
abbrev aC:=gp.aC o6
abbrev U{n:H}(A:bx n)(k t:H)(a:S):AW B:=gp.U A k t a
abbrev aw{n k:H}[Zj k](A:bx n)(t:H):=eL.aw A k t (Sm (SS k))
noncomputable abbrev dt (k t:H):=gp.dt (fI.dt k t)
def bH (n k t:H):=jy.vk n (37*(n^2+1)^2+fI.bt n k t+100*(n+2)^5+(n^2+1))
lemma k4 (n k t:H):(dt k t).eval n=bH n k t:=by rw[gp.k4];simp only[gp.bH,gp.wB,fI.k4,bH]
noncomputable def sM{n k:H}[Zj k](A:bx n)(t:H):Sa (O N) (J .ep (U A k t [])) (Z7 .I (U A k t (cC (aw (k:=k) A t)))) (bH n k t):=by rw[<-k4,gp.k4];exact gp.sM o6 fI.dt Oy A t
noncomputable def Fk{K L:Type}[Z0 K](b:B↪K)(a:G->L)(M:L->ay K L)(d:∀q,q≠.I->M (a q)=cm.bd b a (N q)){n k:H}[Zj k](A:bx n)(t:H)(x y:AW K)(f:∀i,x (b i)=U A k t [] i)(e:∀i,y (b i)=U A k t (cC (aw (k:=k) A t)) i)(c:∀j,(∀i,b i≠j)->y j=x j):Sa (O M) (J (a .ep) x) (Z7 (a .I) y) (bH n k t):=cm.BR b a N M .ep .I rfl d Z1 Z1 _ _ _ _ f e c (sM A t)
lemma wt{n:H}(A:bx n)(k t:H)(a:S)(j:B)(c:j≠gD)(f:j≠kp)(d:j≠iR)(e:j≠j2)(b:j≠kJ):U A k t a j=[]:=gp.wt _ _ _ _ _ c f d e b
end cN
namespace nn
open a7 (aQ ay)
open bf (J)
abbrev iu:=d2.B
abbrev fH:=cN.B
abbrev gW:=dn.B
abbrev B:=iu⊕(fH⊕(gW⊕Unit))
abbrev vS:=d2.G
abbrev vZ:=cN.G
abbrev vQ:=dn.aN
local instance:Z0 fH:=cN.aC.kDecidableEq
local instance:Zc fH:=cN.aC.kFin
set_option synthInstance.maxSize 4096 in instance RQ:Z0 B:=inferInstanceAs (Z0 (iu⊕(fH⊕(gW⊕Unit))))
set_option synthInstance.maxSize 4096 in instance RS:Zc B:=inferInstanceAs (Zc (iu⊕(fH⊕(gW⊕Unit))))
def gQ:iu↪B:=⟨Z9,Sum.inl_injective⟩
def iq:fH↪B:=⟨fun i=>Tg (Z9 i),by intro i j h;exact Sum.inl.inj (Sum.inr.inj h)⟩
def lg:gW↪B:=⟨fun i=>Tg (Tg (Z9 i)),by intro i j h;exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))⟩
abbrev cV:B:=Tg (Tg (Tg ()))
abbrev L8:B:=lg dn.Ey
inductive kd where|bD|eM|bZ|b8|aw|i6|pn deriving Z0
instance:Zc kd where
 elems:={.bD,.eM,.bZ,.b8,.aw,.i6,.pn}
 complete:=by intro x;cases x<;>simp
inductive vI where|E1 (i:Z 11)|aw (i:Z 5)deriving Z0,Zc
inductive G where|E1 (q:vS)|fF (p:kd)(aR:Zb)|aw (q:vZ)|aO (q:vQ)|Bu (i:vI)|halt deriving Z0,Zc
def iD (q:vS):G:=if q=d2.I then .fF .bD Z1 else .E1 q
def sL (q:vZ):G:=if q=.I then .fF .aw Z1 else .aw q
def rU (q:vQ):G:=if q=.I then .Bu (.E1 0)else .aO q
def An:kd->B|.bD=>gQ (eo.gl Zs)|.eM=>gQ d2.sn|.bZ=>gQ (eo.Bp 3)|.b8=>gQ (eo.Bp 4)|.aw=>iq cN.kJ|.i6=>gQ eo.lk|.pn=>gQ (eo.gl Zs)
def pd:kd->B|.bD=>iq cN.gD|.eM=>iq cN.kp|.bZ=>iq cN.iR|.b8=>iq cN.j2|.aw=>lg dn.kJ|.i6=>lg dn.xP|.pn=>lg dn.gD
def aM (p:kd):AG B:=⟨An p,pd p,cV,by cases p<;>decide,by cases p<;>decide,by cases p<;>decide⟩
def cq:kd->G|.bD=>.fF .eM Z1|.eM=>.fF .bZ Z1| .bZ=>.fF .b8 Z1| .b8=>.aw .ep| .aw=>.fF .i6 Z1|.i6=>.fF .pn Z1|.pn=>.aO dn.aH
def Cs (i:Z 11):iu:=oJ.dT.get i
def Dt:Z 5->fH:=![cN.gD,cN.kp,cN.iR,cN.j2,cN.kJ]
def FQ:vI->B|.E1 i=>gQ (Cs i)|.aw i=>iq (Dt i)
def FO:vI->G| .E1 i=>if h:i.1+1<11 then .Bu (.E1 ⟨i.1+1,h⟩)else .Bu (.aw 0)| .aw i=>if h:i.1+1<5 then .Bu (.aw ⟨i.1+1,h⟩)else .halt
def N:G->ay B G|.E1 q=>cm.bd gQ iD (d2.N q)|.aw q=>cm.bd iq sL (cN.N q)| .aO q=>cm.bd lg rU (dn.N q)| .fF p Z1=>ck.dB (aM p) (.fF p Z1) (.fF p Zd)|.fF p Zd=>ck.dW (aM p) (.fF p Zd) (cq p)| .Bu i=>a9.bR (FQ i) (.Bu i) (FO i)|.halt=>Zl
abbrev aC:FinTM2:=Z8 N (gQ d2.aC.k₀) L8 (.E1 d2.aC.main)
def U (a:AW iu)(d:AW fH)(b:AW gW)(c:S):AW B|Z9 i=>a i|Tg (Z9 i)=>d i|Tg (Tg (Z9 i))=>b i|Tg (Tg (Tg _))=>c
def PX (p:kd)(a:AW B)(b:S):Sa aC.af (J (.fF p Z1) ((aM p).aq a b [] [])) (Z7 (cq p) ((aM p).aq a b b [])) (2*b.Ao+2):=by have h:=ck.eI N (aM p) (.fF p Z1) (.fF p Zd) (cq p) rfl rfl a b [];rw[Sj]at h;exact⟨⟨_,h⟩,Zf⟩
def hQ:Za (B×G):=(St fun i:Z 11=>(gQ (Cs i),G.Bu (.E1 i)))++(St fun i:Z 5=>(iq (Dt i),G.Bu (.aw i)))
lemma FW:a9.kL N .halt hQ:=by repeat' constructor
end nn
namespace oM
open a7 (aQ)
open bf (J)
open nn (B iu fH gW G kd aC U cq An pd aM iq lg cV)
open e5 (bj)
open d2 (AU)
local instance:Z0 B:=aC.kDecidableEq
local instance:Z0 fH:=cN.aC.kDecidableEq
def bZ (a b:H):=dJ (dz a) (dy b)
def b8 (a b:H):=eH (dz a) (dy b)
abbrev Bt (p:G)(x:AW B)(q:G)(y:AW B)(Ap:H):=Sa aC.af (J p x) (Z7 q y) Ap
def Ae (p:kd)(b:AW B)(w:S)(g:b (An p)=w)(i:b (pd p)=[])(f:b cV=[]):Bt (.fF p false) b (cq p) (Sb b (pd p) w) (2*w.Ao+2):=by
 let z:=aM p;have a:z.aq b w [] []=b:=by
  funext j;by_cases s:j=z.Bb;·subst j;simp[show b z.Bb=w from g]
  by_cases d:j=z.Bg;·subst j;simp[show b z.Bg=[]from i]
  by_cases h:j=z.B0;·subst j;simp[show b z.B0=[]from f]
  exact bf.lN z b _ _ _ s d h
 have e:z.aq b w w []=Sb b z.Bg w:=by
  conv_rhs=>rw[<-a]
  simp
 have c:=nn.PX p b w;change Bt _ (z.aq b w [] []) _ (z.aq b w w []) _ at c;rw[a,e]at c;exact c
lemma MY (ok:AW iu)(Ap:AW fH)(Sc:AW gW)(i:fH)(w:S):Sb (U ok Ap Sc []) (iq i) w=U ok (Sb Ap i w) Sc []:=by
  change Sb (U ok Ap Sc []) (Tg (Z9 i)) w=U ok (Sb Ap i w) Sc [];funext q;rcases q with p|j|o|u;·rfl
  · by_cases h:j=i;·subst j;simp[U]
    ·simp[U,Sb,h]
  ·rfl
  ·rfl
lemma MX (ok:AW iu)(Ap:AW fH)(Sc:AW gW)(i:gW)(w:S):Sb (U ok Ap Sc []) (lg i) w=U ok Ap (Sb Sc i w) []:=by
  change Sb (U ok Ap Sc []) (Tg (Tg (Z9 i))) w=U ok Ap (Sb Sc i w) [];funext q;rcases q with p|j|o|u;·rfl
  ·rfl
  · by_cases h:o=i;·subst o;simp[U]
    ·simp[U,Sb,h]
  ·rfl
def tJ (p:kd)(i:fH)(j:pd p=iq i)(ok:AW iu)(Ap:AW fH)(Sc:AW gW)(w:S)(b:U ok Ap Sc [] (An p)=w)(c:Ap i=[]):Bt (.fF p false) (U ok Ap Sc []) (cq p) (U ok (Sb Ap i w) Sc []) (2*w.Ao+2):=by have a:=Ae p (U ok Ap Sc []) w b (by rw[j];exact c) rfl;rw[j,MY]at a;exact a
def wO (p:kd)(i:gW)(j:pd p=lg i)(ok:AW iu)(Ap:AW fH)(Sc:AW gW)(w:S)(b:U ok Ap Sc [] (An p)=w)(c:Sc i=[]):Bt (.fF p false) (U ok Ap Sc []) (cq p) (U ok Ap (Sb Sc i w) []) (2*w.Ao+2):=by have a:=Ae p (U ok Ap Sc []) w b (by rw[j];exact c) rfl;rw[j,MX]at a;exact a
lemma Pr{n:H}(A:bx n)(k t:H):Sb (Sb (Sb (Sb (fun _:fH=>[]) cN.gD (W n)) cN.kp (aS A)) cN.iR (W k)) cN.j2 (W t)=cN.U A k t []:=by
 funext q;rcases q with (s|e)|u;·cases s<;>rfl
 ·cases e<;>rfl
 ·rfl
lemma L4 (n:H)(b a:S):Sb (Sb (Sb (fun _:gW=>[]) dn.kJ b) dn.xP a) dn.gD (W n)=dn.rB n b a:=by funext q;cases q<;>rfl
def PP (a b:H){n:H}(c:bx n):let ok:=(AU a b c).stk
  let A:=eL.gT ⟨n,c⟩
  let k:=bZ a b
  let t:=b8 a b
  Bt (.fF .bD Z1) (U ok (fun _=>[]) (fun _=>[]) []) (.aw .ep) (U ok (cN.U A k t []) (fun _=>[]) []) (2*n^2+2*n+2*k+2*t+8):=by let ok:=(AU a b c).stk;let A:=eL.gT ⟨n,c⟩;let k:=bZ a b;let t:=b8 a b;let Sc:=fun _:gW=>([]:S);let z:=fun _:fH=>([]:S);let q₁:=Sb z cN.gD (W n);let q₂:=Sb q₁ cN.kp (aS A);let q₃:=Sb q₂ cN.iR (W k);have s₁:=tJ .bD _ rfl ok z Sc (W n) rfl rfl;have s₂:=tJ .eM _ rfl ok q₁ Sc (aS A) rfl rfl;have s₃:=tJ .bZ _ rfl ok q₂ Sc (W k) rfl rfl;have s₄:=tJ .b8 _ rfl ok q₃ Sc (W t) rfl rfl;have d:Sb q₃ cN.j2 (W t)=cN.U A k t []:=Pr A k t;rw[d]at s₄;apply b9 (bj (bj (bj s₁ s₂) s₃) s₄);simp only[W,Sn,bX.rN];omega
def PO (a b:H){n:H}(d:bx n)(c:S):let ok:=(AU a b d).stk
  let A:=eL.gT ⟨n,d⟩
  let Ap:=cN.U A (bZ a b) (b8 a b) c
  let e:=V (bV.iB ⟨n,d⟩)
  Bt (.fF .aw Z1) (U ok Ap (fun _=>[]) []) (.aO dn.aH) (U ok Ap (dn.rB n c e) []) (2*c.Ao+2*n^2+2*n+6):=by let ok:=(AU a b d).stk;let A:=eL.gT ⟨n,d⟩;let Ap:=cN.U A (bZ a b) (b8 a b) c;let e:=V (bV.iB ⟨n,d⟩);let z:=fun _:gW=>([]:S);let q₁:=Sb z dn.kJ c;let q₂:=Sb q₁ dn.xP e;have s₁:=wO .aw _ rfl ok Ap z c rfl rfl;have s₂:=wO .i6 _ rfl ok Ap q₁ e rfl rfl;have s₃:=wO .pn _ rfl ok Ap q₂ (W n) rfl rfl;have f:Sb q₂ dn.gD (W n)=dn.rB n c e:=L4 n c e;rw[f]at s₃;apply b9 (bj (bj s₁ s₂) s₃);have g:e.Ao<=n^2:=b0.eC (bV.jS ⟨n,d⟩);simp only[W,Sn];omega
end oM
namespace nm
open a7 (aQ)
open bf (J)
open nn
open d2 (AU)
open oJ (dT bD rW)
open a9 (ba g0 Cp)
def yP:Za fH:=[cN.gD,cN.kp,cN.iR,cN.j2,cN.kJ]
lemma dm:hQ.M Tf=dT.M gQ++yP.M iq:=rfl
lemma Lx{p:iu}(a:p∈dT):gQ p∈hQ.M Tf:=by rw[dm];exact List.mem_append_left _ (List.mem_map.mpr ⟨p,a,rfl⟩)
lemma Ly{p:fH}(a:p∈yP):iq p∈hQ.M Tf:=by rw[dm];exact List.mem_append_right _ (List.mem_map.mpr ⟨p,a,rfl⟩)
lemma Cf (j:gW⊕Unit):(Tg (Tg j):B)∉hQ.M Tf:=by rw[dm];intro h;rcases List.mem_append.mp h with h|h<;>obtain⟨i,_,eq⟩:=List.mem_map.mp h<;>cases eq
def aW{n:H}(a b:H)(c A:bx n)(k t:H)(d e:S):=U (AU a b c).stk (cN.U A k t d) (dn.x7 e) []
lemma FU{n:H}(a b:H)(c A:bx n)(k t:H)(d e:S):(⟨Zs,Z1,g0 hQ (aW a b c A k t d e)⟩:aC.Cfg)=haltList aC e:=by
  congr 1;funext j;rw[a9.oW];rcases j with p|p
  · split;·rfl
    ·rename_i h;exact oJ.Mc a b c p (fun hp=>h (Lx hp))
  rcases p with p|p
  · split;·rfl
    ·rename_i h;apply cN.wt A k t d p<;>intro f<;>subst p<;>exact h (Ly (by simp[yP]))
  rcases p with p|u;·rw[if_neg (Cf (Z9 p))];cases p<;>rfl
  ·cases u;rw[if_neg (Cf (Tg ()))];rfl
lemma EW{K L:Type}(b:Za (K×L))(a:AW K):a9.bH b a=((b.M Tf).M fun i=>(a i).Ao).H0+b.Ao:=by induction b with|nil=>rfl|cons p cB ih=>change (a p.1).Ao+1+a9.bH cB a=_;simp only[ih,SG,Tr,Sl];omega
def jr{n:H}(a b:H)(c:bx n)(k t:H)(d:S):=bD (AU a b c).stk+n+n^2+k+t+d.Ao+17
lemma wy{n:H}(a b:H)(c A:bx n)(k t:H)(d f:S):a9.bH hQ (aW a b c A k t d f)+1=jr a b c k t d:=by
 rw[EW,dm,TO,Vm];have e:((dT.M gQ).M (fun j=>(aW a b c A k t d f j).Ao)).H0=bD (AU a b c).stk:=by rw[Td];rfl
 rw[e];change _+((W n).Ao+((bX.aS A).Ao+((W k).Ao+((W t).Ao+(d.Ao+0)))))+16+1=_;simp only[W,Sn,bX.rN,jr];omega
def kU{n:H}(a b:H)(c A:bx n)(k t:H)(d e:S):Sa aC.af (J (.Bu (.E1 0)) (aW a b c A k t d e)) (Y (haltList aC e)) (jr a b c k t d):=by have h:=Cp N .halt hQ FW rfl (aW a b c A k t d e);rw[wy,FU]at h;exact h
def bF (n a b k t c:H):=4*n^2+2*n+rW a b+n+n^2+k+t+c+17
lemma PI{n:H}(a b:H)(c:bx n)(k t:H)(d:S):jr a b c k t d<=bF n a b k t d.Ao:=by have h:=oJ.OV a b c;unfold jr bF;omega
end nm
namespace s0
open a7 (aQ)
open bf (J)
open nn
open d2 (AU)
open oM (bZ b8)
lemma eA (s:S):Zn aC s=J (iD d2.aC.main) (U (Zn d2.aC s).stk (fun _=>[]) (fun _=>[]) []):=by classical
  change (⟨Y aC.main,Z1,(Zn aC s).stk⟩:aC.Cfg)=⟨Y aC.main,Z1,U (Zn d2.aC s).stk (fun _=>[]) (fun _=>[]) []⟩;congr 1;funext j;rcases j with p|p|p|u
  · by_cases h:p=eo.nY;·subst p;simp[Zn,U,aC,gQ,d2.aC];rfl
    ·simp[Zn,U,aC,gQ,d2.aC,h]
  ·rfl
  ·rfl
  ·rfl
noncomputable def MM (a b:H){n:H}(c:bx n):Sa aC.af (initList aC (bX.aE a b c)) (Z7 (.fF .bD false) (U (AU a b c).stk (fun _=>[]) (fun _=>[]) [])) (d2.gR a b c):=by
 have d (q:vS)(hq:q≠d2.I):N (iD q)=cm.bd gQ iD (d2.N q):=by simp only[iD,Zt hq,N]
 have h:=cm.BR gQ iD d2.N N d2.aC.main d2.I rfl d Z1 Z1 (Zn d2.aC (bX.aE a b c)).stk (AU a b c).stk (U (Zn d2.aC (bX.aE a b c)).stk (fun _=>[]) (fun _=>[]) []) (U (AU a b c).stk (fun _=>[]) (fun _=>[]) []) (fun _=>rfl) (fun _=>rfl) (by intro j hj;rcases j with p|p|p|u;exact Ui (hj p rfl);rfl;rfl;rfl) (d2.sy a b c);rw[eA];exact h
noncomputable def Ps{n k:H}[Zj k](A:bx n)(t:H)(ok:AW iu):Sa aC.af (J (.aw .ep) (U ok (cN.U A k t []) (fun _=>[]) [])) (Z7 (.fF .aw false) (U ok (cN.U A k t (cC (cN.aw (k:=k) A t))) (fun _=>[]) [])) (cN.bH n k t):=by
 have a (q:vZ)(hq:q≠.I):N (sL q)=cm.bd iq sL (cN.N q):=by simp only[sL,Zt hq,N]
 exact cN.Fk iq sL N a A t _ _ (fun _=>rfl) (fun _=>rfl) (by intro j hj;rcases j with p|p|p|u;rfl;exact Ui (hj p rfl);rfl;rfl)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments in def L9 (a:Tolerance)(g:Input)(ok:AW iu)(Ap:AW fH):let b:=cC (eL.qT a.1.num.natAbs a.1.den g)
  let e:=bJ.V (bV.iB g)
  let d:=(eL.mX a g).ah encodeNatural
  Sa aC.af (J (.aO dn.aH) (U ok Ap (dn.rB g.1 b e) [])) (Z7 (.Bu (.E1 0)) (U ok Ap (dn.x7 d) [])) (dn.mN g.1):=by
 have c (q:vQ)(hq:q≠.I):N (rU q)=cm.bd lg rU (dn.N q):=by simp only[rU,Zt hq,N]
 exact cm.BR lg rU dn.N N dn.aH .I rfl c Z1 Z1 _ _ _ _ (fun _=>rfl) (fun _=>rfl) (by intro j hj;rcases j with p|p|p|u;rfl;rfl;exact Ui (hj p rfl);rfl) (zA.Gn a g)
end s0
namespace zz
open a7 (aQ)
open nn (aC U)
open oM (bZ b8)
open e5 (bj)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
def gR (a b:H)(g:Input):=let n:=g.1
 let k:=bZ a b
 let t:=b8 a b
 let c:=cC (eL.qT a b g)
 d2.gR a b g.2+(2*n^2+2*n+2*k+2*t+8)+cN.bH n k t+(2*c.Ao+2*n^2+2*n+6)+dn.mN n+nm.jr a b g.2 k t c
noncomputable def BR (c:Tolerance)(g:Input):TM2OutputsInTime aC (encodeInput c g) (Y ((eL.mX c g).ah encodeNatural)) (gR c.1.num.natAbs c.1.den g):=by let a:=c.1.num.natAbs;let b:=c.1.den;let k:=bZ a b;let t:=b8 a b;let A:=eL.gT g;let ok:=(d2.AU a b g.2).stk;let d:=cC (eL.qT a b g);let Ap:=cN.U A k t d;let e:=(eL.mX c g).ah encodeNatural;letI:Zj k:=⟨by simp[k,bZ,jv.dJ]⟩;have s₁:=s0.MM a b g.2;have s₂:=oM.PP a b g.2;have s₃:=s0.Ps (k:=k) A t ok;have s₄:=oM.PO a b g.2 d;have s₅:=s0.L9 c g ok Ap;have s₆:=nm.kU a b g.2 A k t d e;exact bj (bj (bj (bj (bj s₁ s₂) s₃) s₄) s₅) s₆
end zz
namespace zy
open a7 (aQ)
open nn (aC U)
open oM (bZ b8)
open e5 (bj)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open zz (gR BR)
set_option synthInstance.maxSize 4096 in def rf (n a b:H):=let k:=bZ a b
 let t:=b8 a b
 (2*n^2+2*n+2*k+2*t+8)+(2*(n+2)^4+2*n^2+2*n+6)+dn.mN n+nm.bF n a b k t ((n+2)^4)
set_option synthInstance.maxSize 4096 in noncomputable def tV (a b:H):Cr:=let x:=TA (R:=H)
 dn.dt+9*x^2+7*x+3*(x+2)^4+SW (oJ.rW a b+3*bZ a b+3*b8 a b+31)
set_option synthInstance.maxSize 4096 in lemma HV (a b n:H):(tV a b).eval n=rf n a b:=by simp only[tV,Tc,TF,Uv,Polynomial.eval_ofNat,TR,TQ,dn.k4];unfold rf nm.bF;ring
set_option synthInstance.maxSize 4096 in noncomputable def dt (a b:H):Cr:=d2.dt a b+cN.dt (bZ a b) (b8 a b)+tV a b
set_option synthInstance.maxSize 4096 in lemma lG (a b:H)(g:Input):gR a b g<=(dt a b).eval (bX.aE a b g.2).Ao:=by
 let n:=g.1;let k:=bZ a b;let t:=b8 a b;let aj:=(bX.aE a b g.2).Ao;let c:=cC (eL.qT a b g);have h:c.Ao<=(n+2)^4:=b0.A6 _ _;have e:=nm.PI a b g.2 k t c;have l:gR a b g<=d2.gR a b g.2+cN.bH n k t+rf n a b:=by unfold gR rf nm.bF at*;dsimp only[n,k,t,c]at*;omega
 have f:n<=aj:=bX.y2 a b g.2;have d:=d2.lG a b g.2;have j:cN.bH n k t<=(cN.dt k t).eval aj:=by rw[<-cN.k4];exact bX.w8 _ f
 have i:rf n a b<=(tV a b).eval aj:=by rw[<-HV];exact bX.w8 _ f
 unfold dt;simp only[Tc];exact l.trans (SJ (SJ d j) i)
set_option synthInstance.maxSize 4096 in noncomputable def L3 (a:Tolerance)(g:Input):TM2OutputsInTime aC (encodeInput a g) (Y ((eL.mX a g).ah encodeNatural)) ((dt a.1.num.natAbs a.1.den).eval (encodeInput a g).Ao):=b9 (BR a g) (lG a.1.num.natAbs a.1.den g)
set_option synthInstance.maxSize 4096 in def Gr:TM2ComputableAux Γ' Γ':=⟨aC,Sq _,Sq _⟩
set_option synthInstance.maxSize 4096 in lemma solution:∃(aC:Turing.TM2ComputableAux Tw Tw)(oR:Tolerance->Input->Bq),∀ε:Tolerance,∃bF:Cr,∀aY:Input,let b:=encodeInput ε aY
     let a:=(oR ε aY).ah encodeNatural
     Nonempty (Turing.TM2OutputsInTime aC.tm (b.M aC.inputAlphabet.symm) (Y (a.M aC.outputAlphabet.symm)) (bF.eval b.Ao))∧(IsTournament aY->∃cZ:Be aY.1,oR ε aY=St (fun v:Z aY.1=>(cZ v).1)∧∀optimumCandidate:Be aY.1,(cost aY.2 cZ:ℚ)<=(1+ε.1)*cost aY.2 optimumCandidate):=by
  refine⟨Gr,eL.mX,fun ε=>⟨dt ε.1.num.natAbs ε.1.den,fun g=>?_⟩⟩;constructor;·change Nonempty (TM2OutputsInTime aC ((encodeInput ε g).M id) (Y (((eL.mX ε g).ah encodeNatural).M id)) _);simpa only[List.map_id]using Nonempty.intro (L3 ε g)
  ·exact eL.L2 ε g
end zy
theorem OMA.solution:type_of%@OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.main:=zy.solution
